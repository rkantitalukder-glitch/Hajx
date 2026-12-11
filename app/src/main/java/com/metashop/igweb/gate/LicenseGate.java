package com.metashop.igweb.gate;

import android.app.Activity;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.Context;
import android.graphics.Outline;
import android.graphics.Typeface;
import android.graphics.drawable.GradientDrawable;
import android.graphics.drawable.StateListDrawable;
import android.os.Build;
import android.os.Handler;
import android.os.Looper;
import android.provider.Settings;
import android.util.Base64;
import android.view.Gravity;
import android.view.View;
import android.view.ViewGroup;
import android.view.ViewOutlineProvider;
import android.view.Window;
import android.widget.Button;
import android.widget.FrameLayout;
import android.widget.ImageView;
import android.widget.LinearLayout;
import android.widget.ProgressBar;
import android.widget.ScrollView;
import android.widget.TextView;
import androidx.core.graphics.Insets;
import androidx.core.view.ViewCompat;
import androidx.core.view.WindowCompat;
import androidx.core.view.WindowInsetsCompat;
import androidx.core.view.WindowInsetsControllerCompat;

import android.widget.Toast;

import com.example.R;

import org.json.JSONObject;

import java.io.ByteArrayOutputStream;
import java.io.InputStream;
import java.lang.ref.WeakReference;
import java.net.HttpURLConnection;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.text.SimpleDateFormat;
import java.util.Arrays;
import java.util.Date;
import java.util.Locale;

/**
 * LicenseGate - strict HWID approval lock + force-update gate for Instagram Pro.
 *
 * - Fail-closed: the app stays locked unless the device HWID is found live in
 *   Userkey.txt on GitHub. No approval flag is ever persisted locally.
 * - Force update: while Update.json exists with updateEnabled=true, the whole app
 *   is locked behind an update screen that cannot be dismissed.
 * - Fetch order: GitHub Contents API first, raw.githubusercontent.com fallback
 *   with cache-busting (?t=timestamp) and Cache-Control: no-cache.
 */
public final class LicenseGate implements View.OnClickListener {

    // ------------------------------------------------------------------ config

    private static final String OWNER = "milon77777778-code";
    private static final String REPO  = "IN-SHA-ALLAH";
    private static final String BRANCH = "main";

    private static final String API_USERKEY =
            "https://api.github.com/repos/" + OWNER + "/" + REPO + "/contents/Userkey.txt?ref=" + BRANCH;
    private static final String RAW_USERKEY =
            "https://raw.githubusercontent.com/" + OWNER + "/" + REPO + "/" + BRANCH + "/Userkey.txt";
    private static final String BLOB_USERKEY =
            "https://github.com/" + OWNER + "/" + REPO + "/blob/" + BRANCH + "/Userkey.txt";
    private static final String API_UPDATE =
            "https://api.github.com/repos/" + OWNER + "/" + REPO + "/contents/Update.json?ref=" + BRANCH;
    private static final String RAW_UPDATE =
            "https://raw.githubusercontent.com/" + OWNER + "/" + REPO + "/" + BRANCH + "/Update.json";

    private static final long TICK_MS = 60000L;            // periodic update re-check
    private static final int  LICENSE_EVERY_TICKS = 5;     // license re-verify every 5th tick (5 min)
    private static final long API_BLOCK_MS = 60000L;       // retry api.github.com after 60s
    private static final long RESUME_THROTTLE_MS = 90000L; // avoid re-checking on every photo-picker resume

    // ------------------------------------------------------------------ colors

    private static final int C_BG        = 0xFF070910;
    private static final int C_CARD      = 0xFF0F131F;
    private static final int C_CARD_ST   = 0xFF1F293D;
    private static final int C_INNER     = 0xFF0B0E18;
    private static final int C_INNER_ST  = 0xFF1E293B;
    private static final int C_TEXT2     = 0xFF9DB0D6;
    private static final int C_TEXT3     = 0xFF6E82AC;
    private static final int C_ACCENT    = 0xFF2DD4BF;
    private static final int C_ACCENT_PR = 0xFF1FA392;
    private static final int C_ACCENT_TX = 0xFF062A24;
    private static final int C_OUTLINE   = 0xFF2C3B63;
    private static final int C_BTN_FILL  = 0xFF15203C;
    private static final int C_BTN_FILL_P= 0xFF1D2A4C;
    private static final int C_AMBER     = 0xFFFBBF24;
    private static final int C_RED       = 0xFFF87171;
    private static final int C_DIVIDER   = 0xFF1D2A4A;
    private static final int C_HWID_TX   = 0xFF5EEAD4;
    private static final int C_PILL_BG   = 0xFF18233F;
    private static final int C_CHIP_BG   = 0xFF331C22;
    private static final int C_CHIP_ST   = 0xFF7F1D1D;
    private static final int C_CHIP_TX   = 0xFFFCA5A5;

    // ------------------------------------------------------------------ state

    private static final int LS_CHECKING = 0, LS_DENIED = 1, LS_ERROR = 2;
    private static final int UP_CLEARED = 0, UP_ACTIVE = 1, UP_UNKNOWN = 2;
    private static final int R_ERROR = 0, R_OK = 1, R_MISSING = 2;

    private static final Object LOCK_OBJ = new Object();

    private static WeakReference<Activity> activity;
    private static Handler main;
    private static Runnable periodic;
    private static boolean attached;
    private static volatile boolean inFlight;
    private static volatile boolean verified;      // RAM only - never persisted
    private static volatile boolean updateActive;
    private static volatile int licenseState = LS_CHECKING;
    private static volatile int consecutiveDenials = 0;
    private static volatile long apiBlockedUntil;
    private static volatile long lastCheckAt;
    private static volatile long lastVerifiedAt;
    private static volatile String lastVerifiedHwid = "";
    private static String hwid = "";
    private static UpdateInfo currentUpdate;

    // ui refs
    private static FrameLayout root;
    private static LinearLayout lockPanel, updatePanel;
    private static View dot;
    private static ProgressBar spinner;
    private static TextView statusText, detail, hwidView, footer;
    private static TextView updTitle, updVersion, updMessage, updUpdated;
    private static Button copyBtn, verifyBtn, checkAgainBtn;
    private static long lastBackToast;

    private LicenseGate() {}

    // ================================================================ public API

    /** Called from MainActivity.onCreate right after buildUi(). */
    public static void attach(final Activity a) {
        if (a == null) return;
        if (attached && activity != null && activity.get() == a) return;
        detach();
        activity = new WeakReference<Activity>(a);
        main = new Handler(Looper.getMainLooper());
        if (hwid == null || hwid.length() == 0) hwid = computeHwid(a);
        boolean keepVerified = hwid.equals(lastVerifiedHwid)
                && lastVerifiedAt > 0L
                && (System.currentTimeMillis() - lastVerifiedAt) < 30 * 60000L;
        verified = keepVerified;
        consecutiveDenials = 0;
        updateActive = false;
        currentUpdate = null;
        licenseState = LS_CHECKING;
        buildUi(a);
        attached = true;
        try {
            Window w = a.getWindow();
            if (w != null) {
                WindowCompat.setDecorFitsSystemWindows(w, false);
                WindowInsetsControllerCompat ctrl = WindowCompat.getInsetsController(w, w.getDecorView());
                if (ctrl != null) {
                    ctrl.setAppearanceLightStatusBars(false);
                    ctrl.setAppearanceLightNavigationBars(false);
                }
            }
        } catch (Throwable ignored) {}
        applyUi();
        periodic = new Periodic();
        main.postDelayed(periodic, TICK_MS);
        runCheck(true, !keepVerified);
    }

    /** Called from MainActivity.onResume. */
    public static void onResume(final Activity a) {
        if (!attached) { attach(a); return; }
        if (verified && !updateActive && lastCheckAt > 0L
                && (System.currentTimeMillis() - lastCheckAt) < RESUME_THROTTLE_MS) {
            return;
        }
        runCheck(true, !verified);
    }

    /**
     * Called from MainActivity.onBackPressed.
     * Returns true when the gate consumed the back press (app must stay locked).
     */
    public static boolean onBack(final Activity a) {
        if (!attached) return false;
        if (updateActive) {
            backToast(a, "Update required - the app stays locked until the admin removes the update");
            return true;
        }
        if (!verified) {
            backToast(a, "Device not approved yet - send your HWID to the admin");
            return true;
        }
        return false;
    }

    /** Called from MainActivity.onDestroy. */
    public static void detach() {
        if (main != null) main.removeCallbacksAndMessages(null);
        attached = false;
        verified = false;
        inFlight = false;
        periodic = null;
        activity = null;
        root = null;
        lockPanel = null;
        updatePanel = null;
        dot = null;
        spinner = null;
        statusText = null;
        detail = null;
        hwidView = null;
        footer = null;
        updTitle = null;
        updVersion = null;
        updMessage = null;
        updUpdated = null;
        copyBtn = null;
        verifyBtn = null;
        checkAgainBtn = null;
        currentUpdate = null;
    }

    private static void backToast(final Activity a, final String msg) {
        long now = System.currentTimeMillis();
        if (now - lastBackToast < 2500L) return;
        lastBackToast = now;
        try { Toast.makeText(a, msg, Toast.LENGTH_SHORT).show(); } catch (Throwable ignored) {}
    }

    // ================================================================ HWID

    /** Permanent device HWID: SHA-256(ANDROID_ID + device info) -> XXXX-XXXX-XXXX-XXXX-XXXX */
    static String computeHwid(final Context ctx) {
        String aid = null;
        try {
            aid = Settings.Secure.getString(ctx.getContentResolver(), Settings.Secure.ANDROID_ID);
        } catch (Throwable ignored) {}
        if (aid == null) aid = "";
        String raw = "MetaShopPro.IG|" + safe(Build.MANUFACTURER) + "|" + safe(Build.MODEL)
                + "|" + safe(Build.DEVICE) + "|" + safe(Build.BOARD) + "|" + aid;
        try {
            MessageDigest md = MessageDigest.getInstance("SHA-256");
            byte[] d = md.digest(raw.getBytes(StandardCharsets.UTF_8));
            char[] hex = new char[d.length * 2];
            for (int i = 0; i < d.length; i++) {
                int v = d[i] & 0xFF;
                hex[i * 2] = HEX_CHARS[v >>> 4];
                hex[i * 2 + 1] = HEX_CHARS[v & 0x0F];
            }
            StringBuilder sb = new StringBuilder(24);
            for (int i = 0; i < 20; i++) {
                if (i > 0 && i % 4 == 0) sb.append('-');
                sb.append(hex[i]);
            }
            Arrays.fill(hex, '\0'); // clear temp buffer
            Arrays.fill(d, (byte) 0);
            return sb.toString();
        } catch (Throwable t) {
            return "0000-0000-0000-0000-0000";
        }
    }

    private static final char[] HEX_CHARS = {
            '0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'
    };

    private static String safe(String s) { return s == null ? "" : s.trim(); }

    /** Flexible line-by-line / token match of the device HWID against Userkey.txt content. */
    static boolean matchHwid(final String fileText, final String deviceHwid) {
        if (fileText == null || deviceHwid == null || deviceHwid.length() == 0) return false;
        final String targetUpper = deviceHwid.trim().toUpperCase(Locale.ROOT);
        final String targetCompact = targetUpper.replace("-", "");
        final String targetSpaced = targetUpper.replace('-', ' ');
        String[] lines = fileText.split("\\r\\n|\\r|\\n");
        for (int i = 0; i < lines.length; i++) {
            String t = lines[i];
            if (t == null) continue;
            if (t.length() > 0 && t.charAt(0) == '\uFEFF') t = t.substring(1); // strip BOM
            t = t.trim();
            if (t.length() == 0) continue;
            final String low = t.toLowerCase(Locale.ROOT);
            if (low.startsWith("//") || low.startsWith("revoked") || low.startsWith("blocked")
                    || low.startsWith("disabled") || low.startsWith("ban")) {
                continue;
            }
            if (t.equalsIgnoreCase(targetUpper)) return true;
            final String upper = t.toUpperCase(Locale.ROOT);
            if (containsHexToken(upper, targetUpper)) return true;
            if (targetCompact.length() >= 16 && containsHexToken(upper, targetCompact)) return true;
            if (!targetSpaced.equals(targetUpper) && containsHexToken(upper, targetSpaced)) return true;
        }
        return false;
    }

    private static boolean containsHexToken(final String lineUpper, final String tokenUpper) {
        int idx = 0;
        while (idx <= lineUpper.length() - tokenUpper.length()) {
            int hit = lineUpper.indexOf(tokenUpper, idx);
            if (hit < 0) return false;
            boolean leftOk = (hit == 0) || !isHexChar(lineUpper.charAt(hit - 1));
            int end = hit + tokenUpper.length();
            boolean rightOk = (end == lineUpper.length()) || !isHexChar(lineUpper.charAt(end));
            if (leftOk && rightOk) return true;
            idx = hit + 1;
        }
        return false;
    }

    private static boolean isHexChar(final char ch) {
        return (ch >= '0' && ch <= '9') || (ch >= 'A' && ch <= 'F') || (ch >= 'a' && ch <= 'f');
    }

    // ================================================================ networking

    private static final class HttpResult { int code = -1; String body; }
    private static final class Fetch { int status = R_ERROR; String text; }
    private static final class UpdateInfo {
        String version = "", title = "Update Required",
                message = "", updatedAt = "";
    }

    /** Fetch a repo file: Contents API, raw.githubusercontent.com, and live GitHub blob JSON fallback. */
    static Fetch fetchFile(final String apiUrl, final String rawUrl,
                           final String blobUrl, final String requireHwid) {
        final Fetch out = new Fetch();
        boolean haveOk = false;
        String bestText = null;
        boolean sawMissing = false;

        if (apiUrl != null && System.currentTimeMillis() >= apiBlockedUntil) {
            final String apiBust = apiUrl + (apiUrl.indexOf('?') >= 0 ? "&" : "?")
                    + "_cb=" + System.currentTimeMillis();
            final HttpResult r = http(apiBust, "application/vnd.github+json");
            if (r.code == 403 || r.code == 429) {
                apiBlockedUntil = System.currentTimeMillis() + API_BLOCK_MS;
            } else if (r.code == 200) {
                String decoded = decodeContentsApi(r.body);
                if (decoded != null) {
                    if (requireHwid == null || matchHwid(decoded, requireHwid)) {
                        out.status = R_OK;
                        out.text = decoded;
                        return out;
                    }
                    haveOk = true;
                    bestText = decoded;
                }
            } else if (r.code == 404) {
                sawMissing = true;
                if (requireHwid == null) {
                    out.status = R_MISSING;
                    return out;
                }
            }
        }

        final long now = System.currentTimeMillis();
        final String bust = rawUrl + (rawUrl.indexOf('?') >= 0 ? "&" : "?")
                + "t=" + now + "&r=" + System.nanoTime();
        final HttpResult r2 = http(bust, null);
        if (r2.code == 200 && r2.body != null) {
            if (requireHwid == null || matchHwid(r2.body, requireHwid)) {
                out.status = R_OK;
                out.text = r2.body;
                return out;
            }
            haveOk = true;
            bestText = r2.body;
        } else if (r2.code == 404) {
            sawMissing = true;
        }

        // If raw/API returned cached pre-approval text or failed, query GitHub's live blob JSON endpoint
        if (blobUrl != null && (!haveOk || requireHwid != null)) {
            final String blobBust = blobUrl + (blobUrl.indexOf('?') >= 0 ? "&" : "?")
                    + "_cb=" + System.currentTimeMillis();
            final HttpResult r3 = http(blobBust, "application/json");
            if (r3.code == 200 && r3.body != null) {
                final String blobText = decodeBlobJson(r3.body);
                if (blobText != null) {
                    out.status = R_OK;
                    out.text = blobText;
                    return out;
                }
            } else if (r3.code == 404) {
                sawMissing = true;
            }
        }

        if (haveOk) {
            out.status = R_OK;
            out.text = bestText;
            return out;
        }
        if (sawMissing) {
            out.status = R_MISSING;
            return out;
        }
        out.status = R_ERROR;
        return out;
    }

    /** Decode the GitHub web blob JSON payload ({"payload":{"blob":{"rawLines":[...]}}}). */
    private static String decodeBlobJson(final String body) {
        if (body == null) return null;
        final String trimmed = body.trim();
        if (!trimmed.startsWith("{")) return null;
        try {
            final JSONObject rootObj = new JSONObject(trimmed);
            final JSONObject payload = rootObj.optJSONObject("payload");
            final JSONObject blob = payload != null ? payload.optJSONObject("blob") : null;
            if (blob == null) return null;
            final org.json.JSONArray lines = blob.optJSONArray("rawLines");
            if (lines != null) {
                final StringBuilder sb = new StringBuilder();
                for (int i = 0; i < lines.length(); i++) {
                    if (i > 0) sb.append('\n');
                    sb.append(lines.optString(i, ""));
                }
                return sb.toString();
            }
            if (blob.has("rawText") && !blob.isNull("rawText")) {
                return blob.optString("rawText", "");
            }
            return null;
        } catch (Throwable ignored) {
            return null;
        }
    }

    /** Decode the GitHub Contents API envelope ({"content": "<base64>", "encoding": "base64"}). */
    private static String decodeContentsApi(final String body) {
        if (body == null) return null;
        try {
            final JSONObject o = new JSONObject(body);
            final String enc = o.optString("encoding", "");
            final String content = o.optString("content", "");
            if (!"base64".equals(enc) || content.length() == 0) return null;
            final StringBuilder sb = new StringBuilder(content.length());
            for (int i = 0; i < content.length(); i++) {
                final char ch = content.charAt(i);
                if (ch == '\n' || ch == '\r' || ch == ' ' || ch == '\t') continue;
                sb.append(ch);
            }
            final String b64 = sb.toString();
            sb.setLength(0); // clear temp buffer
            final byte[] bin = Base64.decode(b64, Base64.DEFAULT);
            if (bin == null || bin.length == 0) return null;
            final String result = new String(bin, StandardCharsets.UTF_8);
            Arrays.fill(bin, (byte) 0);
            return result;
        } catch (Throwable t) {
            return null;
        }
    }

    private static HttpResult http(final String urlStr, final String acceptHeader) {
        final HttpResult r = new HttpResult();
        HttpURLConnection c = null;
        try {
            final URL u = new URL(urlStr);
            c = (HttpURLConnection) u.openConnection();
            c.setRequestMethod("GET");
            c.setConnectTimeout(10000);
            c.setReadTimeout(15000);
            c.setInstanceFollowRedirects(true);
            c.setUseCaches(false);
            c.setRequestProperty("User-Agent", "InstagramPro/8.4 (Android)");
            c.setRequestProperty("Cache-Control", "no-cache, no-store, max-age=0");
            c.setRequestProperty("Pragma", "no-cache");
            if (acceptHeader != null) c.setRequestProperty("Accept", acceptHeader);
            r.code = c.getResponseCode();
            if (r.code == 200) {
                final InputStream in = c.getInputStream();
                r.body = readStream(in, 4194304);
                try { in.close(); } catch (Throwable ignored) {}
            }
        } catch (Throwable t) {
            r.code = -1;
            r.body = null;
        } finally {
            if (c != null) { try { c.disconnect(); } catch (Throwable ignored) {} }
        }
        return r;
    }

    private static String readStream(final InputStream in, final int cap) throws Exception {
        final ByteArrayOutputStream bos = new ByteArrayOutputStream(4096);
        final byte[] buf = new byte[4096];
        int n, total = 0;
        while ((n = in.read(buf)) > 0) {
            total += n;
            if (total > cap) { Arrays.fill(buf, (byte) 0); bos.reset(); throw new Exception("too large"); }
            bos.write(buf, 0, n);
        }
        final byte[] all = bos.toByteArray();
        final String s = new String(all, StandardCharsets.UTF_8);
        Arrays.fill(buf, (byte) 0);   // clear temp buffers where possible
        Arrays.fill(all, (byte) 0);
        bos.reset();
        return s;
    }

    // ================================================================ check flow

    private static final class CheckTask implements Runnable {
        final boolean withLicense;
        final boolean forceFresh;
        CheckTask(final boolean b, final boolean f) { withLicense = b; forceFresh = f; }
        public void run() {
            int upRes;
            UpdateInfo info = null;
            final Fetch f = fetchFile(forceFresh ? API_UPDATE : null, RAW_UPDATE, null, null);
            if (f.status == R_OK) {
                JSONObject o = null;
                try { o = new JSONObject(f.text); } catch (Throwable ignored) {}
                if (o != null) {
                    if (o.optBoolean("updateEnabled", false)) {
                        final UpdateInfo ui = new UpdateInfo();
                        ui.version = o.optString("version", "");
                        ui.title = o.optString("title", "Update Required");
                        ui.message = o.optString("message",
                                "A new version is available. Please contact the admin to get the latest version.");
                        ui.updatedAt = o.optString("updatedAt", "");
                        info = ui;
                        upRes = UP_ACTIVE;
                    } else {
                        upRes = UP_CLEARED;
                    }
                } else {
                    upRes = UP_UNKNOWN; // malformed json: keep current state
                }
            } else if (f.status == R_MISSING) {
                upRes = UP_CLEARED;    // admin removed Update.json
            } else {
                upRes = UP_UNKNOWN;
            }

            Boolean approved = null;
            boolean fetchOk = false;
            if (withLicense) {
                final Fetch lk = fetchFile(API_USERKEY, RAW_USERKEY, BLOB_USERKEY, hwid);
                if (lk.status == R_OK) {
                    approved = Boolean.valueOf(matchHwid(lk.text, hwid));
                    fetchOk = true;
                } else if (lk.status == R_MISSING) {
                    approved = Boolean.FALSE; // key file removed: nobody is approved
                    fetchOk = true;
                } else {
                    approved = Boolean.FALSE; // offline / error
                    fetchOk = false;
                }
            }
            final int fu = upRes;
            final UpdateInfo fi = info;
            final Boolean fa = approved;
            final boolean ff = fetchOk;
            final Handler h = main;
            if (h != null) {
                h.post(new Runnable() {
                    public void run() {
                        inFlight = false;
                        applyResults(fu, fi, fa, ff);
                    }
                });
            } else {
                inFlight = false;
            }
        }
    }

    private static void runCheck(final boolean withLicense, final boolean forceFresh) {
        if (!attached) return;
        if (activity == null || activity.get() == null) return;
        if (forceFresh) {
            apiBlockedUntil = 0L;
        }
        synchronized (LOCK_OBJ) {
            if (inFlight) return;
            inFlight = true;
        }
        if (withLicense && !verified) licenseState = LS_CHECKING;
        setChecking(withLicense);
        final Thread t = new Thread(new CheckTask(withLicense, forceFresh), "IGP-Gate-Check");
        t.setDaemon(true);
        t.start();
    }

    private static void setChecking(final boolean affectsLicense) {
        final Handler h = main;
        if (h == null) return;
        h.post(new Runnable() {
            public void run() {
                if (!attached || root == null) return;
                if (affectsLicense && !verified) licenseState = LS_CHECKING;
                applyUi();
            }
        });
    }

    private static void applyResults(final int upRes, final UpdateInfo info,
                                     final Boolean approved, final boolean fetchOk) {
        if (!attached) return;
        final Activity a = activity == null ? null : activity.get();
        if (a == null || a.isFinishing()) return;

        if (upRes == UP_ACTIVE) {
            updateActive = true;
            currentUpdate = info;
        } else if (upRes == UP_CLEARED) {
            updateActive = false;
            currentUpdate = null;
        }
        // UP_UNKNOWN: network error -> keep current update state

        if (approved != null) {
            if (approved.booleanValue()) {
                consecutiveDenials = 0;
                lastVerifiedAt = System.currentTimeMillis();
                lastVerifiedHwid = hwid;
                if (!verified) {
                    verified = true;
                    try {
                        Toast.makeText(a, "Access granted - device approved", Toast.LENGTH_LONG).show();
                    } catch (Throwable ignored) {}
                }
            } else if (!fetchOk) {
                // Transient network / rate-limit error: do NOT kick out an already-verified session
                if (!verified) {
                    licenseState = LS_ERROR;
                }
            } else {
                // Server returned Userkey.txt without this HWID
                if (verified) {
                    consecutiveDenials++;
                    if (consecutiveDenials >= 2) {
                        verified = false;
                        lastVerifiedAt = 0L;
                        lastVerifiedHwid = "";
                        licenseState = LS_DENIED;
                    }
                } else {
                    verified = false;
                    licenseState = LS_DENIED;
                }
            }
        }
        lastCheckAt = System.currentTimeMillis();
        applyUi();
    }

    private static final class Periodic implements Runnable {
        int tick = 0;
        public void run() {
            if (!attached) return;
            tick++;
            final boolean full = (tick % LICENSE_EVERY_TICKS == 0);
            runCheck(full, false);
            if (main != null && periodic == this) {
                main.removeCallbacks(this);
                main.postDelayed(this, TICK_MS);
            }
        }
    }

    // ================================================================ ui state

    private static void applyUi() {
        if (!attached || root == null) return;
        final boolean gateVisible = updateActive || !verified;
        root.setVisibility(gateVisible ? View.VISIBLE : View.GONE);
        lockPanel.setVisibility(updateActive ? View.GONE : View.VISIBLE);
        updatePanel.setVisibility(updateActive ? View.VISIBLE : View.GONE);

        if (updateActive) {
            setPill(C_RED, "UPDATE REQUIRED", false);
            final UpdateInfo u = currentUpdate;
            if (u != null) {
                updTitle.setText(u.title == null || u.title.length() == 0 ? "Update Required" : u.title);
                final String v = (u.version == null || u.version.length() == 0)
                        ? "NEW VERSION" : "VERSION " + u.version;
                updVersion.setText(v);
                updMessage.setText(u.message == null || u.message.length() == 0
                        ? "A new version is available. Please contact the admin to get the latest version."
                        : u.message);
                if (u.updatedAt != null && u.updatedAt.length() > 0) {
                    updUpdated.setText("Updated: " + u.updatedAt);
                    updUpdated.setVisibility(View.VISIBLE);
                } else {
                    updUpdated.setVisibility(View.GONE);
                }
            }
            if (verifyBtn != null) {
                verifyBtn.setEnabled(!inFlight);
                verifyBtn.setAlpha(inFlight ? 0.55f : 1f);
            }
            if (checkAgainBtn != null) {
                checkAgainBtn.setEnabled(!inFlight);
                checkAgainBtn.setAlpha(inFlight ? 0.55f : 1f);
            }
        } else if (!verified) {
            if (licenseState == LS_CHECKING) {
                setPill(C_AMBER, "VERIFYING ACCESS", true);
                detail.setText("Contacting GitHub for live verification...");
            } else if (licenseState == LS_ERROR) {
                setPill(C_RED, "CONNECTION FAILED", false);
                detail.setText("Could not reach GitHub. Check your internet connection, then tap VERIFY ACCESS.");
            } else {
                setPill(C_RED, "ACCESS DENIED - HWID NOT APPROVED", false);
                detail.setText("This HWID is not approved yet. Copy it and send it to the admin, then tap VERIFY ACCESS.");
            }
            if (verifyBtn != null) {
                verifyBtn.setEnabled(!inFlight);
                verifyBtn.setAlpha(inFlight ? 0.55f : 1f);
            }
        }
        if (footer != null) {
            if (lastCheckAt > 0L) {
                final String t = new SimpleDateFormat("HH:mm:ss", Locale.US).format(new Date(lastCheckAt));
                footer.setText("Last check: " + t + "  |  Live verification via GitHub");
            } else {
                footer.setText("Verifying live via GitHub...");
            }
        }
    }

    private static void setPill(final int color, final String text, final boolean spin) {
        if (dot == null || statusText == null || spinner == null) return;
        final Object bg = dot.getBackground();
        if (bg instanceof GradientDrawable) {
            ((GradientDrawable) bg).setColor(color);
            dot.invalidate();
        }
        statusText.setText(text);
        spinner.setVisibility(spin ? View.VISIBLE : View.GONE);
        dot.setVisibility(spin ? View.GONE : View.VISIBLE);
    }

    // ================================================================ clicks

    public void onClick(final View v) {
        final Activity a = activity == null ? null : activity.get();
        if (a == null) return;
        if (v == copyBtn) {
            copyHwid(a);
        } else if (v == verifyBtn || v == checkAgainBtn) {
            runCheck(true, true);
        }
    }

    private static void copyHwid(final Activity a) {
        try {
            final ClipboardManager cm =
                    (ClipboardManager) a.getSystemService(Context.CLIPBOARD_SERVICE);
            if (cm != null) {
                cm.setPrimaryClip(ClipData.newPlainText("HWID", hwid));
            }
            Toast.makeText(a, "HWID copied to clipboard", Toast.LENGTH_SHORT).show();
            if (copyBtn != null) {
                copyBtn.setText("HWID COPIED");
                final Button b = copyBtn;
                if (main != null) main.postDelayed(new Runnable() {
                    public void run() { if (b != null) b.setText("COPY HWID"); }
                }, 1400L);
            }
        } catch (Throwable t) {
            Toast.makeText(a, "Copy failed - note it down manually: " + hwid, Toast.LENGTH_LONG).show();
        }
    }

    // ================================================================ ui build

    private static int dp(final Context c, final float v) {
        return (int) (v * c.getResources().getDisplayMetrics().density + 0.5f);
    }

    private static GradientDrawable roundRect(final Context c, final int fill, final int stroke,
                                              final int strokeDp, final float radiusDp) {
        final GradientDrawable g = new GradientDrawable();
        g.setShape(GradientDrawable.RECTANGLE);
        g.setColor(fill);
        g.setCornerRadius(dp(c, radiusDp));
        if (strokeDp > 0 && stroke != 0) g.setStroke(dp(c, strokeDp), stroke);
        return g;
    }

    private static StateListDrawable pressable(final Context c, final int normal, final int pressed,
                                               final int stroke, final float radiusDp) {
        final StateListDrawable s = new StateListDrawable();
        s.addState(new int[]{ android.R.attr.state_pressed },
                roundRect(c, pressed, stroke, stroke > 0 ? 1 : 0, radiusDp));
        s.addState(new int[]{ -android.R.attr.state_enabled },
                roundRect(c, normal, 0xC0243055, 1, radiusDp));
        s.addState(new int[0], roundRect(c, normal, stroke, stroke > 0 ? 1 : 0, radiusDp));
        return s;
    }

    private static TextView text(final Context c, final String s, final float sp, final int color,
                                 final boolean bold, final String family) {
        final TextView t = new TextView(c);
        t.setText(s);
        t.setTextSize(sp);
        t.setTextColor(color);
        if (family != null) {
            t.setTypeface(Typeface.create(family, bold ? Typeface.BOLD : Typeface.NORMAL));
        } else {
            t.setTypeface(bold ? Typeface.DEFAULT_BOLD : Typeface.DEFAULT);
        }
        return t;
    }

    private static View gap(final Context c, final int hDp) {
        final View v = new View(c);
        v.setLayoutParams(new LinearLayout.LayoutParams(1, dp(c, hDp)));
        return v;
    }

    private static Button makeButton(final Context c, final String label, final int bg,
                                     final int bgPressed, final int stroke, final int textColor,
                                     final int hDp, final float sp, final float letterSpacing) {
        final Button b = new Button(c);
        b.setText(label);
        b.setAllCaps(false);
        b.setTextSize(sp);
        b.setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL));
        b.setTextColor(textColor);
        b.setLetterSpacing(letterSpacing);
        b.setBackground(pressable(c, bg, bgPressed, stroke, 13f));
        b.setPadding(0, 0, 0, 0);
        b.setMinHeight(0);
        b.setMinimumHeight(0);
        b.setStateListAnimator(null);
        final LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(c, hDp));
        b.setLayoutParams(lp);
        return b;
    }

    private static void buildUi(final Activity a) {
        final Context c = a;

        root = new FrameLayout(c);
        root.setLayoutParams(new ViewGroup.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        root.setBackgroundColor(C_BG);
        root.setClickable(true);
        root.setFocusable(true);

        final ScrollView scroll = new ScrollView(c);
        scroll.setFillViewport(true);
        scroll.setVerticalScrollBarEnabled(false);
        root.addView(scroll, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        final LinearLayout inner = new LinearLayout(c);
        inner.setOrientation(LinearLayout.VERTICAL);
        inner.setGravity(Gravity.CENTER);
        final int padH = dp(c, 16);
        final int padTop = dp(c, 24);
        final int padBottom = dp(c, 32);
        inner.setPadding(padH, padTop, padH, padBottom);
        ViewCompat.setOnApplyWindowInsetsListener(inner, new androidx.core.view.OnApplyWindowInsetsListener() {
            @Override
            public WindowInsetsCompat onApplyWindowInsets(View v, WindowInsetsCompat windowInsets) {
                Insets bars = windowInsets.getInsets(
                        WindowInsetsCompat.Type.systemBars()
                                | WindowInsetsCompat.Type.displayCutout()
                                | WindowInsetsCompat.Type.ime());
                v.setPadding(padH + bars.left, padTop + bars.top, padH + bars.right, padBottom + bars.bottom);
                return windowInsets;
            }
        });
        scroll.addView(inner, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        final LinearLayout card = new LinearLayout(c);
        card.setOrientation(LinearLayout.VERTICAL);
        card.setBackground(roundRect(c, C_CARD, C_CARD_ST, 1, 24f));
        card.setPadding(dp(c, 24), dp(c, 24), dp(c, 24), dp(c, 22));
        card.setElevation(dp(c, 6));
        final int maxCardW = dp(c, 560);
        final LinearLayout.LayoutParams clp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT);
        card.setLayoutParams(clp);
        inner.addOnLayoutChangeListener(new View.OnLayoutChangeListener() {
            @Override
            public void onLayoutChange(View v, int l, int t, int r, int b, int ol, int ot, int or, int ob) {
                int avail = (r - l) - v.getPaddingLeft() - v.getPaddingRight();
                int targetW = (avail > 0) ? Math.min(avail, maxCardW) : ViewGroup.LayoutParams.MATCH_PARENT;
                ViewGroup.LayoutParams lp = card.getLayoutParams();
                if (lp != null && lp.width != targetW) {
                    lp.width = targetW;
                    card.setLayoutParams(lp);
                }
            }
        });
        inner.addView(card);
        ViewCompat.requestApplyInsets(inner);

        // ---- brand row
        final LinearLayout brand = new LinearLayout(c);
        brand.setOrientation(LinearLayout.HORIZONTAL);
        brand.setGravity(Gravity.CENTER_VERTICAL);
        final ImageView logoImg = new ImageView(c);
        logoImg.setImageResource(R.drawable.ic_igpro_logo_1796907889518);
        logoImg.setScaleType(ImageView.ScaleType.CENTER_CROP);
        logoImg.setContentDescription("Instagram Pro Logo");
        logoImg.setOutlineProvider(new ViewOutlineProvider() {
            @Override
            public void getOutline(View view, Outline outline) {
                outline.setRoundRect(0, 0, view.getWidth(), view.getHeight(), dp(c, 12));
            }
        });
        logoImg.setClipToOutline(true);
        brand.addView(logoImg, new LinearLayout.LayoutParams(dp(c, 44), dp(c, 44)));
        final LinearLayout brandCol = new LinearLayout(c);
        brandCol.setOrientation(LinearLayout.VERTICAL);
        brandCol.setPadding(dp(c, 12), 0, 0, 0);
        final TextView appT = text(c, "Instagram Pro", 18, 0xFFEAF1FF, true, "sans-serif-medium");
        brandCol.addView(appT);
        final TextView appS = text(c, "License Gateway", 12, 0xFF8FA3CC, false, null);
        brandCol.addView(appS);
        brand.addView(brandCol, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        card.addView(brand);

        card.addView(gap(c, 16));

        // ---- status pill
        final LinearLayout pill = new LinearLayout(c);
        pill.setOrientation(LinearLayout.HORIZONTAL);
        pill.setGravity(Gravity.CENTER_VERTICAL);
        pill.setBackground(roundRect(c, C_PILL_BG, C_INNER_ST, 1, 999f));
        pill.setPadding(dp(c, 12), dp(c, 7), dp(c, 12), dp(c, 7));

        spinner = new ProgressBar(c, null, android.R.attr.progressBarStyleSmall);
        spinner.setLayoutParams(new LinearLayout.LayoutParams(dp(c, 14), dp(c, 14)));
        try { spinner.getIndeterminateDrawable().setTint(C_AMBER); } catch (Throwable ignored) {}
        spinner.setVisibility(View.GONE);
        pill.addView(spinner);

        dot = new View(c);
        final GradientDrawable dotBg = new GradientDrawable();
        dotBg.setShape(GradientDrawable.OVAL);
        dotBg.setColor(C_AMBER);
        dot.setBackground(dotBg);
        final LinearLayout.LayoutParams dl = new LinearLayout.LayoutParams(dp(c, 8), dp(c, 8));
        pill.addView(dot, dl);

        statusText = text(c, "VERIFYING ACCESS", 11.5f, 0xFFC9D7F5, true, "sans-serif-medium");
        statusText.setLetterSpacing(0.06f);
        statusText.setPadding(dp(c, 9), 0, 0, 0);
        pill.addView(statusText);
        card.addView(pill);

        card.addView(gap(c, 18));

        // ================================================= lock panel
        lockPanel = new LinearLayout(c);
        lockPanel.setOrientation(LinearLayout.VERTICAL);
        card.addView(lockPanel, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        final TextView title = text(c, "Device Verification Required", 21, 0xFFF2F6FF, true, "sans-serif-medium");
        title.setLineSpacing(dp(c, 2), 1f);
        lockPanel.addView(title);
        lockPanel.addView(gap(c, 8));

        final TextView body = text(c,
                "This app runs on approved devices only. Copy your device HWID below and send it to the admin to get access.",
                14, C_TEXT2, false, null);
        body.setLineSpacing(dp(c, 3), 1f);
        lockPanel.addView(body);
        lockPanel.addView(gap(c, 18));

        final LinearLayout hwidCard = new LinearLayout(c);
        hwidCard.setOrientation(LinearLayout.VERTICAL);
        hwidCard.setBackground(roundRect(c, C_INNER, C_INNER_ST, 1, 16f));
        hwidCard.setPadding(dp(c, 16), dp(c, 14), dp(c, 16), dp(c, 14));
        lockPanel.addView(hwidCard, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        final TextView hwidL = text(c, "YOUR DEVICE HWID", 10.5f, 0xFF7C90BC, true, "sans-serif-medium");
        hwidL.setLetterSpacing(0.12f);
        hwidCard.addView(hwidL);
        hwidCard.addView(gap(c, 7));

        hwidView = new TextView(c);
        hwidView.setText(hwid);
        hwidView.setTextSize(16.5f);
        hwidView.setTextColor(C_HWID_TX);
        hwidView.setTypeface(Typeface.MONOSPACE, Typeface.BOLD);
        hwidView.setLetterSpacing(0.03f);
        hwidCard.addView(hwidView);

        lockPanel.addView(gap(c, 12));

        final LicenseGate listener = new LicenseGate();

        copyBtn = makeButton(c, "COPY HWID", C_BTN_FILL, C_BTN_FILL_P, C_OUTLINE, 0xFFD7E2FA, 46, 12.5f, 0.08f);
        copyBtn.setOnClickListener(listener);
        lockPanel.addView(copyBtn);

        lockPanel.addView(gap(c, 14));

        verifyBtn = makeButton(c, "VERIFY ACCESS", C_ACCENT, C_ACCENT_PR, 0, C_ACCENT_TX, 52, 14f, 0.09f);
        verifyBtn.setOnClickListener(listener);
        lockPanel.addView(verifyBtn);

        lockPanel.addView(gap(c, 16));
        final View div = new View(c);
        div.setBackgroundColor(C_DIVIDER);
        lockPanel.addView(div, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, Math.max(1, dp(c, 1))));

        lockPanel.addView(gap(c, 12));

        detail = text(c, "Contacting GitHub for live verification...", 12.5f, 0xFF93A7CF, false, null);
        detail.setLineSpacing(dp(c, 2), 1f);
        lockPanel.addView(detail);

        // ================================================= update panel
        updatePanel = new LinearLayout(c);
        updatePanel.setOrientation(LinearLayout.VERTICAL);
        updatePanel.setVisibility(View.GONE);
        card.addView(updatePanel, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        updTitle = text(c, "Update Required", 21, 0xFFF2F6FF, true, "sans-serif-medium");
        updTitle.setLineSpacing(dp(c, 2), 1f);
        updatePanel.addView(updTitle);
        updatePanel.addView(gap(c, 10));

        updVersion = new TextView(c);
        updVersion.setText("NEW VERSION");
        updVersion.setTextSize(10.5f);
        updVersion.setTextColor(C_CHIP_TX);
        updVersion.setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL));
        updVersion.setLetterSpacing(0.1f);
        updVersion.setBackground(roundRect(c, C_CHIP_BG, C_CHIP_ST, 1, 999f));
        updVersion.setPadding(dp(c, 12), dp(c, 6), dp(c, 12), dp(c, 6));
        updatePanel.addView(updVersion, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        updatePanel.addView(gap(c, 14));

        updMessage = text(c, "A new version is available. Please contact the admin to get the latest version.",
                14.5f, 0xFFC4D2EE, false, null);
        updMessage.setLineSpacing(dp(c, 3), 1f);
        updatePanel.addView(updMessage);

        updUpdated = text(c, "", 11, 0xFF7C90BC, false, null);
        updUpdated.setPadding(0, dp(c, 8), 0, 0);
        updatePanel.addView(updUpdated);

        updatePanel.addView(gap(c, 18));

        checkAgainBtn = makeButton(c, "CHECK AGAIN", C_ACCENT, C_ACCENT_PR, 0, C_ACCENT_TX, 52, 14f, 0.08f);
        checkAgainBtn.setOnClickListener(listener);
        updatePanel.addView(checkAgainBtn);

        updatePanel.addView(gap(c, 14));

        final TextView updNote = text(c,
                "This update is mandatory. The app stays locked until the admin removes the update.",
                11.5f, 0xFF8093BC, false, null);
        updNote.setLineSpacing(dp(c, 2), 1f);
        updNote.setTypeface(Typeface.create(Typeface.DEFAULT, Typeface.ITALIC));
        updatePanel.addView(updNote);

        card.addView(gap(c, 16));

        footer = text(c, "Waiting for first check...", 10.5f, C_TEXT3, false, null);
        footer.setGravity(Gravity.CENTER);
        card.addView(footer);

        a.addContentView(root, new ViewGroup.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
    }

    // ================================================================ embedded protected assets

    /**
     * Protected asset store: the app's JS payloads live here as encrypted
     * (gzip + xor + base64) strings compiled INTO this dex, so nothing
     * extractable remains in the APK assets folder.
     */
    // @EMBED-BEGIN
    private static final byte[] EK = { (byte) 0x7D, (byte) 0x4E, (byte) 0x91, (byte) 0xC3, (byte) 0xA2, (byte) 0xF8, (byte) 0x0B, (byte) 0x56, (byte) 0xE3, (byte) 0x1D, (byte) 0x7C, (byte) 0x94, (byte) 0xAF, (byte) 0x2B, (byte) 0x60, (byte) 0x18 };

    private static final String[] E_NAMES = {
            "ext/content.js",
            "ext/chrome_shim.js",
            "ext/fp_inject.js",
            "ext/fp_data.js",
            "ext/fp_bridge.js",
    };

    private static final String[][] E_BLOB_CHUNKS = {
            {
            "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"
            },
            {
            "YsWZw6L4C1bhHsmNdEW70IgTzvJzO5ka98c1FI2KChzL4osdF9RKxFBAZDqfCScKHtxSzYszogEjY7jqzpTEf1NqFvT5kdF2a95P82FWrtU64QB4w8wv3Yf++2J4L53j8nFApjZcc5uTlVoYDXSp6vYB56vhax/7YDDNr6cKV7i02AB0K7NotMo39MfuVfTgY8+OnCtjVSziLFEgzBPuET7o1oog2pH0exu9oopDh19jk0hRIp2ogaSAe1i76h7fISOy9FeRj9YpDgyiGSKQUeShN4W9RjKk+ie1fCNN8yubNfoBbQQeZLyAJRw+X6u6AwkwDEQb4r8mbY1fXxzYcPlqVGOddRxnQJb7G5byRL1x4VhWPVwvdM8cmE8Ux7BvFDpSQaOOPNKwLHht8/H117UCT9zOiL9wfVTrywoh8phWjg0rcUaUFQwkHChLjdP3tPkVHOBH9FjbizjO/pvC2HmKcv1eACAKUR5uOXwmHKYE3aCCu3PQLRtmC1OWiuj0wy7hYSF4eyBD5ZNfo1ep2HpIxIhGFHfLvtfClSgBjrUCKbuC2DAD/mgev34MFhJplyABiiI4NbFcMiXl4nlo2ehRAYJYkG3K5wK5B6ThkBY5cyLWRfOZzHmW6UnLH2ByXOEtDq+EiSh9kNN5t5jkEOEwmObEHAom2/szq1401l9jMgbre8A7q/UOxv6XEFmZne5TYqQC19YD+YJbdnp6GMZXlboWzr5N/xPN9CvVw3mkZyxhmToNTofLeHLFIWq3RSmuHXJwEwonH/S3IHq/sz1LRE8bACHdVoH/GsqS9pSTXFMHY7mJH/mf4ehOaWYVt5FcSZyuygRVUf6STrlLkM384cqrOOOS8Dogrr1+5dO9S7xaiEwbFys+tenlyHHtmeUg9iKIZJxVuSsuP1KrCZuaXvcpwVlJHklrTT4Rid9G/A1SattnTgJ4PKiGZXUyUfhTgvDaRkg+fZcFtMcELp8f/KwTSIo31v0OkSwZ",
            "WqRwT3RUptjH6HlUcHyZqYdCW6zbIyIjRIgvMpq77k7kYu+GjZfUc1/hh2RtsBKZoQ3RIvfdokUNjemqluKcpz7dSVS1FHbIr0BWUQqN8Du6gLm2WpOrHMeY02IydDXjfgFs7Qt5EDysCUqjRAVev7FC75LadSxOSoZHTNjGNyJF21ipQ9xB/8n2456ZkDvQwhpH3Y9q4kEkZLOG8R61lJjDGT/v+Z0tWTkezfLpWNU8nLmCzoS6bCp5u8kxi26J9aougKUT3dBeV7DsEqYvz9QcgEcfu0iXTyTbVkE3e7MtfD94+iU29LlS7BLVkYzklvVVfCy9zMDFsijDKdmTzq1Ev8Tm5l/U3DHxKV5xBtQ5tO/mxM+LVf2yiP/Wps7B7ss+AaOK5k4ZE0s8RKuYd/OEiIrDpU+WJfX2yOYpxVdX/fxnUALiYEUIjRChFmSfKBGYlevbxUQP7LbV2nGoXkQiMrNzfeot/ipC+PBX8YiZzCeyBWzYlY7um5sRMfiW/c6XFZUsUc2dbVUXqfsf9647gdujhHsrBa/0qpzlnN13cPOPAPpce/fAxqzZ4NxykteL3DxiqzB4w7reKaSy8IdtuJ9blEMHFPn8PpCTvFOUZqyVhqZvqFaPbAv9oTBpEFITbG5c+YoIuG1thMiyu4wX2yovr6XJjJyhMSmf7lpjpTyp0Q4sEMWynrQWBZHXpTK7DwbULVqms9fXYThiY3x46tbWdF04ZKmW4YpHcvra3wZkqspC0ZOR3umSCQ2DnDn08NAlGRtortLflVLxLvQqLrIGgmNYKi4HKIZsRrgF/dMd0j0rSp5MVIGg4M2dEyw2DEX7JztGaCzr7C+DTE4p/iNCichULJEMh4nOiBUN0p83X7jMDNiwypQnUPZdOQOTpM3TdRNdRWySnGbJvqkGbCbxWIsggFPHEBNct84FjsrrJCg/+4NLoVdbwKXPru8slAYx2ML8FeGKtl+zcuI4Z5I0yiWELIag2uZp",
            "WG5CUrffleUN/1klI6HExGbVVPVAoMr1v8KIUf/VoZRwjZhvChtOJxPCiA72NUGN3Zmp6CqREajCoQxsoSIUzZ3e38uFQwcs9sRLdSZdA0p32NI18qANlsZNfmNI5zjH9AalwxmN+PfqK9oygU3W1J4Gm/hZW3ArKnqYH+0klPLVjqsPPtxC5jb3N4tLY6Yx/lmk5wC5b2C/uxwONPvpKlOAJp2hzMQVIZ89GCMI7Huea60+U9sEm2F6ukr3uOLWS16dXqA0qFkjG9Nv2Q9+seiXbH2+d6ZBvjDwg+NV3G+2ukQJdPEhpjpUoFlyovUEGPMQvhgCb5bsb5RTT6OC3uRAxsgz/XxR82HPnoDXDCXUVt6/64I2IFsRd+7bAgItsyfBqEo4QHK6+fi/1U7cIlj656OPZ6VUctSlqusnOeU7XsXkNiXTOgUm/WA3sqReWocElcXKPFHcodaPkxPGWtGy7z/2n2m/elSlATUqEMrf1sgGI/WzHQNiA/mu258/yW6eD/MdCmeeApEATOL5YmCTkVhC0NwEHTaNhSbhy90kNPfnsvZcznBA+GsnGbfivAc/Lryu+7uYpVcIz1PTW7j8o6eyi+XdeHSthqfWxSZ3V1bCmjNI/e/KtTl07IFfnaVH2xZgcxZaGvnsOlpjyjnKI6NxUZ9zcYzDZT9hRA6DrcPLtrTCqoMGz0FZLfatGuLMxFT7/8O4rpiQMMMUy9hP3eQP47tI8lvdS2ZLM14DnGQ1wCdXdekXsNif1yFWNKnOyyDETsiYosp1OeWoccx4t/AnPv2310n8yxnFLMUFVviwabuNLKsp8Go6DaUit3kipkKYCQkLM12rbYDLre8Pe7RyIWTnXZLI8R7n0Ut2cFwygk1FhHT9EUjjHQ=="
            },
            {
            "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"
            },
            {
            "YsWZw6L4C1bhHpHpxFC7INO+Zjq34jStDccbhuhcqdWzuODt1CrP2MSrr09bT3VD9JtpUVfdRmww7qfLLw8oUuudTfk/JWzt2Cx4Fo8j4hg1H0MctEvTzi66NftRnK0HA2YP7GRFcmT6Brl9yxlPAcKz8dsfMXNg1GsKT6i2w84U+Uv13M7VVT0tdhlmzAQg8XgtccvsVHEA45hHY0MWFLZiClik2HchMKWNST163aJniD4gEXtv6AIkPU1epoLZI+nge8T0mJ07tbspZGKpwGMCtmDaO3mqUZSDp3X6GSwwCgQBeE9lYBsjsRJwjLnSCidH9h23uIAUdKpqkeZax9oXZjiWE/bfmXaQYoB/uW+X9YEBGbuDEDdWumdmR9BxkcF2MnL4jyc3K6IU44z2b2cy2vxUBIZpg2MDF2n2j8GFszw8L51mTGTUBOXM9+TmlPlkpG0oUygsvdGbP4Ywcq92SxmdJLZ10FQmF2YTvizLFcxAYVB7fd+oBT+bKQnhAZ26mMczwMGTh2Ah7mtqufCHyPGmcbYLKBA1yHBfq07TJAmVlHXh7tyAWOls2TCgQJVmXyUTI3shILrxChHcP9Zt6V+YrkGy30TeZNYtaITOo8m1cpKRjTgSYzdPigOMrjC6eqOXGkxO9Jh1ra+vflmPMkRG3JWYg3DN9SrOwARD1Rz/MbjVya69nD2ZIBndvPO8Zr91bd0S2KqAXbkYopwOpT60LuhpIvoWTl60DaiRHXqa3rQbUoLEjgvkm4DMAPTx9Yz6dya4eLNq7KbpFLqwQno/MvhPLW508JC0s2H/DmS11zsOfWVbMU/dVkcQ0CmCD12LxiEMJLhlMUb2gzIG4GfiYFZqPJ0l298X+pbRyRo3jsbMo3zUm5Dg+aQv8UOpGj2dg9SE1fbR+dGYbZmd0kBRxNEmfXAu72AKsDtPnHZanTe8yO+Dvy3O/95zFcI8qtbldMGH/2U3fYKZvJWjlduh2GeNojjUzHBe",
            "hXiXZZYke3TCKn1Eggg+GZjOM5ZJAv+kqy974o0LaNScIat8C4NMS4YLEyEl2l+zTP/mYtRcEF5zwFP8QEv95B0GQPZedCaB+YzpC+IkGal0yIljVj+ciTYqJZmXzbmUrssqRt6L4udl5tqQy49ExuoFE3Nv5VpbUKFL9umrj9yu9webYj9/P9R9mFeri9KcpKPWv11OByU8ywD3lerExMjh1ZXaAtWhr6sY8cFqBt0C5vk/dnpeFHS8ffoPefsWO0pkchZFIJ+QpJzf6RRY300tC3ihc+5fV6/Q8S5H6TSmzL3LcaX7DpSWoI8kjEIpp7HpjXaxNsZlaXlSS79QRdPiPMFVarqklhhAxo6tq9+CIIMqJSDbaYyzkaTQWi2/r4uccg/VKXOZpxAi8JlxqO28QcH2sOJu3f6tK7D3uXtKcdAZCvhlv/BtRLT/soRwmmnEZxyUzwdz4ZXpmmDmzAkv8KdkyJTpQQpOBsr9Ntsf09VrQjveisjxKl5zC6aVoYUBzdYwrxfvTd2HE3HhlfVf4TG6oCwBDws/kot3W1pfxvKdWBEzVSwfWZenQ8rgRPpJJ49cKMd1dVlrvzfhm5oIbOFsA8YLwlRm0lcEWE/hMiJb+QYSanRrOiASe7Aeufj/scvw4hPzcSciaSlJStVBQiOM3Hc4DnUactAzXtPl6WYeZSC1vipI9MvwcE0beketm+ERKX63Ol7GUozwk+LWiST2asifojyE/ok5snINiBWbl0r8dVafiZ4Y6RACyz0A48sRdVO6fbowlTtAgLb65JAmmgiXuAI8e5cvBUQ3a9CURJ8Njj4J3IaWoa6aFTQW0N52OB9Y6wVk1k5WX92+128ob3R3/jwPVyp/aMBbo88UNXS0XVHdsbA5R1pdNU7mpUQlC5L4AlbkCCkMr/w2ySRCRvx1Vp+Jzrlu3nxthdOCtWbujq7QjaPCSz7+zm0+99/aaI3BBk2OiYfKA3870JRWiw0+pTJWkq1u",
            "BL3MbkSfO57sDGG6qUvHCAM0SI2xSSvlpdFGWLGHYDjY3QStsjQkDAuSlFEIoKhgru/W8mMQX/y3qt5Hcvu8hJWsrnMYldIeFH8ijf27cO8X9VqMqIjrdtNS0W62cEDIwIEKkzbjSyHwV834h6i5cdV8OfA/+UGGaLocf+hAMEP0LArulM3uXbgE+IIDgjt/VEF0X8fZiWYePCOzxlvPYWlwVeDHBHfqNzRYfHqeWkFPZBVL5ujdrjjKvr+H4ITc+cCJWosc0zXwuv0wCMaTABD+R/Vde/jEC7EwDk/y1d2UkLaysOBkqU6yXc2+sssB7MGLG60BnIOdzQuri2A7GXRzN9FF6wMy+zKzmDWGNrFIkesgMvcZMDZzMxk1doe+h8ODDtqIvI0vozcKTDZXjUcVGoiPnxJXLebPvRglfzR5PE3iE1HkWD8bvPHPF0s+gjLgrwtm9y2V0Qe4DJW0UodduwzNVP7LCOYY4p453dctcdsc4Ab5tPm4t4OAlxE5Iat4pgsCIKnJr0taXK43VQfxQXAGAdFPAKWu7rDAWfwYZTBb66At4MoHHNTtQ29gJI8bbVluV37RtOq/W1Ztc082IUMSS1WrVcMfCq2HaLvxnkgcYVIClE0UAhEudxGjZjAXRhYw5SziQ2NKShYqPdpj7qsEBi9z+d38gNk98yHQB/wI1pvpiBxdvhEN/4Qck+uWI+ea6p6Tt7LUlHSGebP77HJjnwVqT2vWgWzU6GOgkhV+MR89y7i/MO1kx97Uy532FUiblN0/LxoYCZ/rMkSQWp0W+hdI+/6YsCsN7NdwT3lhR9smB2ozOaS1LI7hhVTpieIrdYjkyvKIOy2KInEz7cUzmyk1vlu9Tu3saFkXJIljYlgFbmucM8XJG6ZHAkioyegwaK8lNBJ9IqVgIfVsIkh1hSFT6ZYLfdI+mJ7h1B15xvv2Rtz9DhJTf2/89E0guJDKlfkD3HsbqJzuQkqoqFkyz4tCQBgiVKx8",
            "AVGY+yDdSm73ovppU5F1qfI/736tFGjmaVkwYWbTsQFXBE3z3ooxIdPS6p6raKScuFilNrmc1BrzKTDReoLjhfJQ9bnjHTZ5WBQ2VY7I4Wj+Ho17IiJ3ukULmbJ/EZG1xN7nHky+L8f06FcR+Xzh1HBY50pLEmYm0usTdhlrs2uaEP0kdUtOFMJBfjl7VDZQ2Twl+S44EFyFZle1BgCm1NeuwHA6N6laYJaN+t5dpOg+GRM4SgERe9N1SGOXOeN3JEHMToC+W/SjjHErTR7ulkjbdB31pPNM7PZQbtnPRikVva1OZK5LWDBlnM2Wwi1xSV3Dzkp0Jt1QkhTW8qypgbxCb2vh0pFj3Go0+h4XS3ypUP7YWEw+JrsK7qvI/L01o/PGjcyo8+dIQLi1RE9itAY16yRUyWCDBqv6tX+DAJf6QROtYu2sGnNrJNOB4PF3WjPp9TNu27eW9nO1xrfaoy4L3UYK/FBLC9Zvqp67i8goZJ5WJbik9DrOKf4h6IlXp85IRg1uVh5inwg/vbAbQFHWBco2qbiYM1AFuFyVtQnUtguMbZjny6EFvdCLCb8wTOgQBJyq9cgsCsqsU3235q/skxrqhTuHYe6xcFxBWOtdvwA1V7jVX5xQV0IcTm5wB51CrOBudlH1GBEmH82VYQ+5m2ZAb1eAiwe1eFedvR5rZU4oQw321f2tEMc1GSXUsebVCWqU4Xp0Tr0AUP5qKkLjn0TkdwWtxgfXkOVmIy71VEyUHjB1Yt5zEqX1vZooLcB2PRUcEMt7G3ZSJn4hTX42ZyAXHS1v88ZyF4XGJrsj1b5TRIQRhyPKqtyBrIvkp4Y9K5E+tDJ7ZE2Jwmoo+cMKRwxgLX8KVr5Y3UZGuPODxMaPXXfmTrNipMU6UONVcGnBuK49zQ2SBMvF5WsSiiaGNYNoCVcaJoHX0z+Qt9hrMC5D91c7srRG6RVdEogrgTqwXeSm1di4z2da5QKv59lqppY1kFAhTtZfDkcd",
            "4aE8aFWdL6e5hzcciPm50uWLJmHionHbta2jwMjq0fF6rzm82KxAR58mVa6baU/l7eCuHKrfK5p4GvNS2PnRw/Mc2I80Eyl7agsP6iSm3ydnL2B62PQYFnDpJbx5akdf6xlTpsZsrmOsD8Ncz2ogx/DR7gSGeln2i1Bv0T0UH741+S+okhLmOnxXVlApvWeClF578NcV92JhudYKHy5wTu8wt/uc+AjY+DPxmveOzt1PV/vL7vcl0tPuJY8CVGW9NrVqHMd+lBPiYI17eu7Xdgz9ch4aSFttOB046B5VyBLsax4jRil8vFgEvcc/klbpO0uuwxljPssDi4qCmoBu41So99Ta2vW16nZ8dJihVnlCFreuH8A0x0fmxTYpm0bA/qDcOriPprrT5wpr4OScNVkXXPHF+GXU5R4kLL98edobiNrpvapJEtOU5L52Q2QjqU/VLJX/J6KEGC6Js5balqC7B7zouT1Q7j4NnIb/t/6pqMY7rUIAYMzrzJu3geo52JABPZw46rxILUii/0czh0wH1R8hVbFUqIQh/O6l3gW0ci+H5rR/fhf8ATZAgsdsPWM0vvhS1kyzfJAsRcAVItSc/xrokcBjR9D5+ygX7i9tBpRa9v8jSNmHmUmv5w+7sw8EnkSvwRxQxySf+Xi/yeA9Eevfm8JY8G7BY4G5UANQCNH55PsxrONsYfesamQT6VSXvqlBZFKjBHEL/AgjkaJGKWe7c/Eczw0l8mG5zpq20UjRNjnUfFKO8PioE0JmcwFQPYfsbCVEFj9mEpJTao7BWHx2QdgbKs+LFTQtIUzLBgq/5cD2CiBdVhIS7Q78vUkoSzsWNERw2l1XhOVYZaxOf7EuhnGwFxjUwDeOr1ptxUF2en9P5C3P+3sHFQv+5UtVQXx/DXLd2lCQsT+6GuZXKe91k/kCVRUijpfUoc1tsuRtxV1LjeXA89WKoiQG8MAoNMXps94w1zalSeKKsciG6IiD5tj8sTxVaTyT",
            "zMH/sTwNEjFXzedjTMka01BPTm8wXtEWCfjJE1Jbe+Kj0leItS1lzzQ3MSMDatuZIbUR6UVwhlLVaS6901iabvlmOXksih55MRxoQzqrFwGtL3tN8QQzsNTvsw80tnWtqP9JxNbOD6reGiglDzHFcksBVrgF20QUAxs4ck54vo3Q2xaBvC+kIQVzvzQ0AfWF3oYVxnR49aVIEj/wk8G4RqQHSCUCAwaabovkX8TAKa9wsztciYnMy+rtFpuFyO38EVQDJEKWvQgIdMYP0V6i0umDOIuRerM5ylM925FpRDFhCkG3lYRlCiEE3zg50iUifFQhGSGW69DudKKvOLy3qmFf1xXU3Q8CQKO2Vwl1wngjHaMcrZMtqCWafpoEQ4fzAsYHn/25LmsCAnk6OIvCsCxAFspecfcbrArNRusOoiM8Peft8lcrgFcRl1zBUMfqSBLViA1DIKukaHwie3WPQwYlWlv8tA31usw01Z3MI5sFB8xwlojrhDpPP0p9smLahzPpd6c4smEoSPZwsBODUEJW8hhJ1qpeaRDpC42rRuRQVzetZJevk4Y5/aCDAxnxKto0b9nivokeaorHkRQRs6bvJ0aywOBHpDuNuAxHqoBGlsIcE7CPgylrfcb7Z434b6t5GcaQnubXOZOggbAD5EQgKT7HZguCGbwVAbsZgYOpq80ZxoYfL4QLt3GwY+t4W1DumzsXTrqiCM1Gs6mTxpVL6RHxG+jYqLvcTRF0SHsBzOfIeXTmv0dJCMc70sLyyymoHb9A0jqAs3x+TlKy+bk6bJ3LFiftTjjWQfkvoLcIzOcU5ZaGWyDKfJ6xl+K0Nl9fu+xFisskelHMJ0eqrIZQwk0Wge2udgEWJriXOXBVRSM51hMOowsYwWsx7vqrfgUxGW50JYDwHlYMqJtmA1Hnx9tf9s4gYCx0rjIn+jbVDWEHdn6l4w9QnR7TUc4XltLHXUmJrWkx/nh7s/RVfBlq8cif91Ih0szX7ps+",
            "LN0qV5s8BcCJ5tY/qf7cjcJj/eXy/Ys8ZvNgqFkesoNyoE81EgZQTwtLZHJ5xh+4vI3CRQnsvl7EuTUaSB9XGOLaZTaW7TZ1gDlynQM2s+PRbwusBmbrnCqEaKpYwP72FLvQQqD55++r/2jwbZ4xTysp58QsxlnrJ2vjGO5O/xoZzFQhijdfxI5r0A6ml6TLTDR6urFxoCFqj8mJjpGUvGcj+1OuEKhIuitX8GfD0U5k/IDg696p+dZNk0g9MosWj4lgsdaAFT1sy7ocNcLew71wy3D5xhAOq2LA4vvBCqCoGw8+bB0dSzFIKcwrCdH/bzg531GltZM7gd6qtUOyd2X5UPSPEDmUSCvrPnTGs0gq1eWZ8o05FnfflhAFBVFVooQhpIgZtLbx9na7/85VF6sgmM7NmgC2XYJ6eBnXPWRWrSz2wpxyM410AWO5hMP/J9IWJ7ADapbJvuAifHuTNYZeIorsDEXQS4PS+PnOB7f0SqNzktpSue4Psr7XOLHyPlSGM2QBDhYhqxyZHqWJwRo9Oh4XjIenqwENEXTgt7LS/LIdAPmuXBa9YvJ/XtA3tzVbUodEIQLe6/MeNgBy1tpMTcVDh/jQ4rNxd3TmgJM14DqCYjT9jq6Xer1a4fUFYKgW3wCd2RQV7xBqN2HPUomDTtgICIWgq3FkbNXYecIA1DI56g0/ij+FY6rxjkAJ7NyaE7OG/AKLQTHDawfSTaD4zej+jQEgrAS4ImkcATdg1d8r0plwfKXjRIxZXMAOFfx80oko9YfdIiU6XR+kylL9YnauJFzH6c5IZeBeQVE6bg9t951FTz/XNLAcpJWTEBEWhtGTfZn3pnzIP8uQGMCHDinsFHSd12ZgtZWLPao6OuFNV3asNAIqYBp8xjxCpJUGYovK3NUE1WY1tVUl480oieqiNpGSArN7rC0gwSfOKCnuovYfktvuDQNMGYp3YpXbVFR8b9800eEphcrS4arb+120B6nj52PnfO5l",
            "VsUP9gr20dTugiMraMbJZPXDNS+uAIuAqzQKeqO7aDxSUMc8i0RgJ9hu1C/o7FReJhE5bYtx7hWokM8eBQlOjvdjaDwJ2qIZLA2AweVcYBTMwRT8S5LC0iKED3FeCYYKXfBg3u9839g/XIiLKpg6jnpTggKmRjM/vGgqC/a0taQxU+H6L9CdcCJTDVU5/nRPSsfW8dN1w4k41rEz1K95B8VEIsIKA6pQPA8vNmKw1ixGzSP7CVjGzWqsPvRCyFvu34M3eGZUrRWks+/ZcdVH6phEWB6b3P6j4NRPnsQmXA5lFYGNcpIrLvmNV3+E00tymN+yOBgDLA6lra931RDkTCGP65z6m+qdcpFhjSKDGuGJwX2yg1ZwIcGQdfmxC13c9smpbEt0w6shPbmHYN1f4YMzruULEQ/ZfsCMy9U0nt0E5cBlLTR+eyEJSUr9Pg8T3xjYvVrdVi4xWZVmLRzVBn3Rpdm8W+f5embEKdoc5ezH6yPVCezxDQ5EJbaGYOCo6V5EwCBENwhuOY3czVV0ooODlixR0/tIAB3GOaB8ERndDbt5JldnQHXMq+JSsruZb8tO8svxiaO4hCKURXG57pg45VhBlogMNdklhoI41hbOIk35CoqZdU3DiFzm2GNP80L+Wb5y4wFvks2Kd045pRFq6HYwSgZW6lYfaAo1KcMBQjicq+JgX2I24RXDVgNLENWjlQkY6/V0FENovBw9zrrLAmjBrvI+eNitKWKQLGYL5O9rrPyoavjENKtzGidKjcn/oV/Jp27Amq658cAabr5FYpMJ7GGMIbHvS2JB9hbq9yfFhLBj+m234DPRV2uhWirvYx9DfAWECm078Xydx6RMzylZmRUUDpB7mpgpc7L8tYcMXRTPYQr4IIT2wFubqkJAjoHN5SN9ta4+YejGOZkbRpvQIlC0MQ+PnWSudVzq/gPIDXFPFdzWtB71CK/jKoxXGdbsdWqrKRDrVY+Tv5SbaYoUJQwyCEPt5D2m",
            "itno9qHG/8McR/qhbFmBJ3LmwowqjfxZlFNH+/THHRSSRQxA/UD4RFyAaqNwSKLLyLb8dizh9UFf05kZYIsN93S4c4MosJIanQKlcFiwLSYnaO657RQc35ARHiBqc+u/UAJKDs0K5jgWhckTSZkG+BxGZxTAh2agNNSoSMbaSk6kTaRWoQCA0oZVAUOjbLfps6BYPVQW4iBWTkGoBYDn8+uhLakVr9I99EAIZaNfdHDMh1qDeWtTGWKTeI//RiuY40pK1tTWXtZCGRERGj7NtXVSk2gE75tadVaeQK0sWGQlNXvP+q3nz5RR+O/iqlW7AsvFNbjnLLFgoWUKkt/KBxM7vRifVg3tpM3SeS9yfE/WuMq1wyEwkbYSzwItxvr4sdWvfGJLS8aXyAWBYBIOgsFEqtu7jE8jMJr+CYWEjoK6A04mh54LcwLTpwCRtBiOEtvz7lHpTKsNaLTbhZdswsuFaZwyV32oi3SGhf3wo3tcpHCPLAsv0sQnZFAxaIJsBegVVKT88q5nBrttHa2HxDL9TiMePrYYifXaLmV7mTm0gvALsvcuZ8vdT6qz2WkPK0Zj1j+9WxN1m9K4ouYfbzDTtRQxbJUYG54IbGTRHnqmUG62UtkVqpZe8uPSVY1oB+ZpU7sBw39281IP8ySI9qx2h0wpX2zFCNcFhPVZhkwvfTZ6aWaU6qQKk30CfHUj25DyKb8XLHJPp5fMSoKLi7SLof6jAJDEkrV4gOYbNIj7qh4SKVPBnAMInLQaqYUcsLypPVyl8uZ3ni1qallx7etlWqXb+O8HhgZqYPmOrIpc2MBWewl27W/k0tytBmfRRuJB9d8jJuUntaxtqhpwrTHhXRGKODNa4BZSUj0z2NDdhYkDFpjv/ioz75Rn2ptbMcy7YGOAzg/xHnON+3CoxZhCoeShdABOX9o3hvuyZDaSTKMjzYPDfId4Pl7wRTAHM4AzYhPFUtoEzid31xnvwEqDqhJ7yD3cWP739Z0w",
            "eMUAraN9OOPcH4c5azNsQxzpDnKnPcg86KMcLNYpsT/O+xYfhxLnpFEsGpSKYp7hu2JA/i/tDOHtyeK38nbG+esu5782EBVr4nMgAuELEBt8C4+G6b86hhSPeSzwcoAnd8cTJBY7uG76XYAg/JWcSoIDwCrvyBY4xhaNdjrD1Dr2cMHw1E5N1q3FSGWf5J3FL97XqzS1+/Xd+OQE140X/85By6KxV2+KTYYLXMpZQkHW2+CH5fE8t+W6zLa5b0S/QfKn/C5WkDwhDdUx5Dm28LEglwlIFQml0qyBK+NWQ6BWwsqz4L8JYlShdMYbYffQi5YuQGxTtpaKSI8OgL+m69m1ZNzulSZl1toxqp59nzLHwsINfDvXxp/ZVPPo9VmDsf7RmB25nuVOtThxryFMZ7O1FdRdLXtKEMCg0ovRZF256RHr5wXKNaPXrPC53+XEBIJAB3MymkJ07VUErhT0VbkRYSv5Xzeo/ORRqoum4pQ7mLBDfxjW+Iav9swIzFl3S4hQPd+o5ANYZBwRBhPHuQ2FYAVBmA12baWbx/PSWDQN33IGdq0bmrHA911Oz5yxkWS9CwmmxyBmMYd1OGmGUBX4wHrxVf8znIgmNHsyCVeuEik+hEKjnxE4hlqBpDa2vcvEdvD6ItyCzE6JUdM0SfzJ558Lj0VzgD57cAWrdNmRnBj2ZikS/UHADQl+H/TaPcFPfMvwVB/aJopzySbM1lqCs+zeNL2Q0PjnKcW0DXG69J/iIQDbrr2rzSbXM37ugqZguF1xu4AVIzswxxpJ7FkzjegOIHyYcixWrsI4krSUNnrdcH6v5Nfhvrz9UqAFmbnSMriyYaEdoQA4Zz/INjoNm4/JNMpudsF6GJneR/sAwx2Tp61iKPc0X93l2kxTubFgUfQeWlo83kXsEOpw/T3IyGN2VU8b7GK29u5JtY9E+LHZBBxrjnUp1ZK68ySKTlgF+TxYaEvRN1oP+F55oruCrBfd7EHdiLm1LrGL",
            "cw2375B1yV6pUZc+OSxdPJaBCfx591ImtiTB5AGmJROZspU+4qBKqm3TiO9wy72W0wAwtvi9k1aNnrgzbkrZLfiKFHsaP4fm+EOb3E1zq2KPp9nMUwbwxARibNr2ozz52ELqTS4jj+QVqXQmlHop5qfCG9gjw1ogJaf9Vaxo6mctknU1h8fAXuSfwAs9J7IyxMYIaqfEh4CPmbAFZWjkwzFM8p8kCbjf5bOT9GrchDlOcKUmWgV/f1PeIBTAozXuPPgNeN0rHD2/usvkJGgQy6k/7DAnmFnauDB7mwMKN3f/ZO1bRlfOh/VroriFwBmhH3E8GjHWWSNTiw/3tkyfO3dOW+dLm33CDnuohSDYlB4Sd4+W63u+RHOrbdpTR3+D9HoTFURUDeBW5SU4kDED64gOprOVfAsNV/TF4wwvfYv8E3lMMPGNeTyK+NT4GSrIm+9Z1cq4ww6VOBZYQKaHWwVbraMY4cNSszY9lwqmpkycTXBEeoehehj6hOV3XuGg/OaPmZRDAxDkyhWKtB7qzaFKWbQUjvYi/DC7UVUqNJhLkwZYN3WOgChgfqGKABBV/dgSagQhkOMagbVaVzsEyHx5lj/Fzz7c5rFVxFKCKlVuTxgB2EJRsjSibCOL5+UV4B14wJh+mZdN44BHEGNMaJYlSHUEdZLztEXS7VEWZ/M2Yv22HWA6hvo+AcrtaQGMWsi5eLSknxHfdq0HjL1HaDOuys7FRXqHMaoxyQ5n1HDyG2Or9mCCTxYhzQlWT/HjibzXgroTZh+Z/tCnI8yH5mbPNHi0IqsZuOFz+/qy3j9KTW+WriC/XQYKgu14ELYk739z1brK0+7s4STe1Y656M834LcmVHplbpxQB8wkM+60/iX379cy0YOgPSW1UtBafpzkSvtOk2MN/RC0ZFba22mQWNLOuyxAbowUCX8DMEwynhshIVXHrjSyYZccRQJReg2b4L8ubXGRBH4sK76YvuHFDkx2u88axotbfjyf",
            "zWT7iPwBsaG5Oma+dq8G55Faxpi6CAoCsNiad+3umhKK7SnQ5ck6EqTVOKmJ7VOAFOgyZ9EknDokq2Ly0Yc6BFf8g/N6p61Qmc3vWONlbS4A04QTvhkTNVFhyOjqORaLgSAMeqJnQjAdOQ5RROqBaODIHT1DNrUXoydex0ZufOxRv7Gaq6UViAv+LOrFTjn2WxjeVKQIYO7x1gGjJZcd5EAqs8v7b3abMNMBYUdxhJEEpMxvrd0RhOufH/2U195xjBqAbbgKmnX367L9pFliSLiPyZS4aTuGKwPJdDKT23tg48ioBNaL2TZQSbB/S5zCOUfLB5aVetJUupBzU7kYLJ/BkkzMsnTgBkN3ZPz72pR6vOSp+xf4jdTsOMk1ZUWxv12qiLqePVLyPC3GuoxMct+tWd5Q3oCjTAzxJtR3XVBlBjkKA8ppfN+aYX8AYA/mq6y3fijJ2hKWdOEm/A0yEoBNsSdHKXfxqXjHdBMglAUPgsNYyuhHV5/yHT96tMDkUi7KLVN6+xh8TLsO5jRVJbv+yHgBkzptp1XC8Xe+VV0coDbWXv/BTftcA66FteLEIlgVVPColq1p8E3hZKHD/9rprZGHPkazKdMEjb02UJnXY5fplwneCAmDAVG74YrvU6I3aZdLW2Ff7w4jg1HSLqxaLWTs7hmOt4m3VApbHIjk1Kj6CJIj9yEIj+UtQjd5D+SVC2UpeYVhGr6h6+vIdQ4gT1iDlEi3u9KU9f+UZQQ7ZJDMPPiF3Jw7xVmVsn8ooAhzZdhaQ4MJSRVaoP24I+zYS3yRvyUCX9K5cl1iXpNDd4eiKa9qwwmtfXkljweD8tC0PHMuFZ013H/KKm5k63y8/sNKFv84HSESYv0KYAyXby6zs6tcVQN+q+CKzg0eokBZS5KxQhbdrPtLu5CGc/fba8/S11O5t1ySwWtzcLzkOGyuSMVnYhWwy/fpspHdhmGA9xvZfYFVxXHgJqwhvhSie2Wa5fndE2Q+9ZPr",
            "v++1k6ng+PZQ2l0fNXYZKohqnUHLG4YLammWG74iGCixZrCeaBrX9hYodPP/f4d7M+82QZ6jr9mzLqOhdAAhvL4X6nTUSUbd6QGC83aBSZK0gdSK4lCigRxvihlh4KDrbZvrNrhoBqWtdApdsY4zU0ULh+2SZk4elRRLfquLOu4u31r9a4A348EVXJvq1XYFhCxhZ74qT9BfDFVkS+ie7hyyT6JmJMIdqr1poWL0exj1JBnKVg+Gp3r+f6G0L45X+s5E9zqGmBJ730Y+tsk4PwNg8bXcDtNXH1junS5AProngl46NORpe7EwUUZV/ylWLgob88OVtDhbPPpY0CnMZY9Xz35p1a7WnOD/FELKpM8QpGpaCCTBhcSwia8yAbq8l9EUTr74pFTF55LbZfk49slZ/32asMhlmyU6Elpu9KDkAWSfYyXvSYbCnT+Dj/bhsAO1pFPYCYV1cQLgXoZ46VBCQYBdiLZoZd+m+Y2sCDzoUHmP7Qikvq3cIeq+g3+0OxHKFULJiPstpxx2feYVAFTZwSGtXJlk0/8BCgXjhLxAGICNDO+pAHCpztKAXhS3LHoaoHjncv7xNq2C5zWTRQE7AF3lCMZytcGJ5kA/x3kSeZwIetascjgzvV6ET6dCeAdNLRc0m9BbmR0Cwb40DYP06M1UY5hEDU52j9Au27J1KEH3Muj4YGsTsEWnZ4RngbPklBinBiqfM9Z1PesfTW+CTSnP6VOAxNB5T0t/4vz8fru1vkl6ec6ooihbwLUXvv2Xxa6kYmle1CDq0zY7BZ/iQyTJYXorayk9GYdjV/Xq7qGk1+gYFuSl/R3ogpwnXAa9fLoh+1N4sowwW51/mdVGBgzz7JtPlBy5/f10cLo182lAgakXMzyorE5FGEVaW2dzZ9x7Xgf/ebnxsvcDGqXY7mWQczweZvYJzOjnPQ8RMeW1etUYRmGvHHTzjKhn5omNB94suzqtVXpBbNKeZE+y3iryNwsUuohOok+W",
            "t2Lpe33+I6Z3XgZAiCKnqGqLjzoj1xerhc4MMoSE0RT6TF2SmS6L5WY8mghghGLitKmN4dThPrGDQpg6OxtaAezJ7papdWMv1cxX4VXkhQfTNz+aLdSh343bZrh8ALkbTDYmhYyuLTg1unsR4x0m1krhsJDZr9E676P26u4htO9cARKJRl9Ksj8pHvSAPHQhFEEcwa6xUgCI5X1j0/4KpZWQtN7Ug7gcvsehMEl7+suBazUEBoWhjP8aiJzhmNwx84vTKi8AeGu5e0djTdcCU1i+vqxEoVFB+C9z7S7K6axOfgunQAsnqmeGwb7amSVU5JbtGXt2gXUN27/lGQlBQEgqDjq7cYXa+BGj180FQdoHErmSBOfNrfq0EyN+L3QScK1ME3KPYoi2N83AfV0ehvigvmmqf2jMd5uZrXSzlmZXq4gn57sBFL3EA3i8GNPFNF7IX7us3kwSAv5WAmrzvG9Uq25v6lElVHt9MGtqpmw0qy8YVHdwwdyg2SfPiUT0MRrIegrTKJx20c0RHTt1O0TkFZ7fQfOnrtj1O4Nbrm6gjej5aPzHwiMhkuGu48f+Yu/8yUj3WtWaTytxqt47NWgXWS43E8K9Wx+HUtSw07iTLzf/SG47xbkQuVunxsfQbPezN3/2+wdJ4QNSuCxylqel1C/Vdr4cBO4tFBtTnR6tXtTjy5x39IuFiFzsOtasmWOl9HJ2BIigxfDYqsVjlh0hQFtAG1X6XDJT7OVkxFJY3avpFafK7Zi5Cv4P3RrNaAD9PChIT/Qf5wjtaR3+V59pH0mm3HixRoukPLQ/JBbBbJLiHi0y9p5diKtb6TFT4gRuvqpl5dE5LCfshqAsk4gP30AlYVNXyb6FinfeD2WIv8xIb4tDjgq/39DH8jvx3QYO2mM9ypuZB8ifSY/3+DaTb0cWpfJVZMZQLJVnEYyyhuG+XLmmsvgp23FQ+IltOYjfasTHMO8EpRjT3Ik5IbH28LVVDRO/gGOWzRvk",
            "BeBHXAYfBnwtPvblv6gj073fw9x6IFqJM1IZbkgCd4YOA9WqUxtVllhjAYK84lYpAO/KVTT75oUVBfCrju/XK3vwsO5kRQ2sw/HgF2XDGvgd7cQx0wPdn4TV5xfk8A8cRpGBKxIuuxqbqNjB4oIp+ur2Ysw9nVfFNFFPrXYetUXvVfbBeS3ewBjz96KAvONtaaoijROPrg2DABRW/tqYG8a2azlQgATilrQ8pU2AMiKOpphznpMTJKCGBdJb/cv36H6zxeinUDytEaXSQ/E7ImN9OGkcH39Pzl92FyiXGdQqdzU/dkk4744QwlK8Anbb6gphoOUw0aCKiko6w746ScPl2smvtHtSWU8Urf1iniykDcFMeFxIf+kQgPvqOuLGqRROOT1D4JW48FQF7jOMiXGl5DwS3yQYjjAp3gwRwt0kgve0v1MloEImuH+lCCt1MQEzyC4dky8GBRKniF+q4a7eUHwf/3f6ZtFgKrLyVASTndVT9Ux2/BUfJRi0KIKAzCzQg7wq6ENt+VqGjyrmFlOjsVMZc8VCPTszXDhvPIWkpinYJLIjtC+9/TGlrZRV9DiFc5Cqfmpt6oeOSTAsCrZHTZ0o3BNs1cpInnhvyTbayd9b16eV2LlLWIsZchZ5PNKx7rmB2LmJSEdYDVJyPfRUQ7xOcz2E0zqpqpuyRNRhrwzWd/a4+5XK5BcMkC50nsRrRxnRN85zZvqkuY9yUSPnuV2VtygAdzW+rjmstNSoMk+JKmmzw/Xrf16rZErdD4PVDYjxZmvVcmZgjxIP8WSH5JPyatq9DPNcwaKXPlV6YznMFt4hVgMynM/ViSQKFu8QkX4q+vdVjTEsEgJppNleUGSVPQpjSeXufWSZIpBNLD/4O9LmJSzjMllOwlZ1/n+de/xHEuP0kKeqACVqqk9L5MkI0E9QtdROYoz29bdVjoes16dmsBKycRzPqT/cOLdh7znFrU8q4FUbg1ZWkp1+J6AbkH0pOuZlVtA4",
            "DiXmkxTAJYIwgeKK1DrzJBgs6QWBdAqkcDdIMd54nDfQP/0ZYifx5dh/MNovEoMCSN1aSk2EeFMaB1yS4QCcSehppV0HdgQ1bt7bpHx8Mx4dwm0eAI8rYzqWZD0FbvQ3yIlMjNDCh/vt8VNBiSb0ju15+m0M8mipSNTXhvxMHffV5qGgs4g5M1CzrHvgtwiBXMaO0zxdK0s1sa7gMnxvT6HmxL/A/6N3QGEud/0KgWZ6J0X9IsAbaHiH8HwAxOR+NSkK2IoxmtExl7+V23GhDrOjfmVXMjgTJX9D9OqyX7kpAjWp9CdaGuMVBNnlq3Gp1marU7jU8yF/sKB9Dm7dJYHwp+EM5/WZJMwCvzZ/cij/NTLinpAHbv6jWKtRiNn0AgmFqp64+iArbV451X4AFgxYlloVIoEvZ/hdAwUYf9kKrExjofIRDHPB8yK5wrNEYVeZxk+aTU9VWbLCabbYfyL/uPd6Mb5CzieKl7TIzsgMbI8l8yRa6Zub5u705iOErf6NovYRZrYtQNTL2q196A/QBfjAMCG3LHFKrcqEJ+f5VrfXLAA66vfB5Aj8o9ODl3Zwr6nMe0b2Z5ghE3FazTANUEZSKhieq0LQaxxjHJa6gb4CUaJKayLofPdldlwnUp9odXPZamsF0uaN+G4qMtuljuwde2szlQI1Iu1hUK5b+B35qDdQKxTdKxM4DMxlTQ294oFhtkVPLkzyNZQ6DXJ9g74WErkAQ0v3/capQHP7HJWmrcAPtOkpJbt/BsroQxXsNx7xfcY3Z3e4i7AEn0jHLWTsL4hJDhoU5YGAD5n/bRnGR5BoBn9mcPjsN60SpyTOJObgvhJj5mXevEciGjUWVoWZpK9LjNNCzTlvGaTo3Y6EoxUpwuXNGqD3wtMnVXCKh8QwLp3o8/MUVMTPESugZbc8+TymGx9eV9FxTapytaINpmt2bANs4PAaoaJgWlAQLodLnDZDU2kRp9EYvwu8wb3yDcQ2wEGc0tm0",
            "MReOJDU7dM2+iSjrUJAN6kGw6Zb0gfz4Kg4L2FdBqmDlbd4sG1R/teWjKF7Xq7/fd7lhPn7byjYGgCc8XfIKDAKj+vRTnR5ncOxkD/nUxUnpYMYAQQBCOQj/gWhbykBoYWVKvF1HkEmdx4DhWRQlmDdR77n70rUqEvaQs9kHic/wke7ux11oRCtu7gZYYGm63qt2u/JRDNNvNY0ktqaQYDh/VMptCRdCUxY3fGnPTJlYDBjNREXciBJ6tCOPhnnCVkucNiTNSCkCwHviN2RViEPSYg+jC2K3kTQkRga59+qgxV3/BRtzeMH7Sy88uoqIay0Ei9Y0bpM9zUtI7WGpvqDD6zx+V2dCDJyw6zx9mrQvpHWIbEMWJT2N6qrLbMnf162KaK2XYz9khZ9GkqHUW7OPY6+8texl36gncHyDoHeXvcZXQ2jvhQEcxQbJrBeIv3p1Z06tgtDFiEa/D/l+0V67dAW+RHnHEd7zpiriKRlfwkT/pdjHIpcA1mkW/rmbKzu4xNqcuaQLgV8BB04nL+7m+IJG36jGuYlCuMqQU3m2l8sIb3jlnJzztupB4R32tzLHJ5/TuUiWv/hKPgANS9lx4wJbLWeRvFftwrEEsYrguvxj9u6oi1Dk7ueNPnp9kt4CTIXsmP2ZISWnTbC+aKzBlPXfth6ZI3KLQM7+VDX773RkvBCP+J2lJ+PV6IQiG3LIOBp7x9aRkqtLKQJsom9Dv9ZzKdTzIP751hm6rn/AX1CpPHTpmZslbuObEoZrVJXP7TNuoHrWaAjqIaLqdBEw6tbtNm4LtZFlXjc2sTbNI+K9/kOXmnlMzzz+vTAEwGiuRQbP8md60iWe/U8n5E6JXRSvS+e3im7kXxld/IxWEPzjRsWZlIov27MOP1OTkXWSCEKL8RMShT07c8gvE/UYowjP4K6V6wIpdGN1ksdPdrOAHNM78ekFksY6Il5GP2GFD0zARzASRcL3PT6URnXfxTEtN7ld4Jx9ugnS",
            "rydmN/7+jhHej5DySHpXh2iDpGG0KWfKWNiVUS/3C7X5Vy5dT5OtK8BsD7wG5X2UKHKAB8mHE3z49OUMxstb3lNuka9qlw8x871W5U9uasdcHZGclcb+kbKNb4mIC03nbZbaa5TvbdSG2j/a1WxXqcV9Sy6p/cWp3tXajIhVRuaS9epxZGD7yDauwDBE9/ehAf5cbsTjvfvB4MQlojfMsoQWEBbDU7Apg1OR4yW1NkIqJCEfAPGUqUHeVgIOuOT7bKcTErgQAJJU4c1zJ0CEV6HJcjc38kfZoObJsT1EMieholV7uY0MHria4Dmt038bgsn7yzW7+2bNh5NGWYhGDG9oO+X7AQOfod+/mYditrBwHctkWGD4dhS6KgnserAUg4MS/oh/WMOV+9eI58p1T3zpOUjvFya6egmTvP2ZUcG5reXlwWBmajfAioKP+Eu0H+Fwvs47KAyUj+4XMbV+WxgOiGCKjz8Mf/dmctcm8wQfTV9qRGkwPFcIi0ZX17bVkgMMuNK/UaLrbZX09xJpdgyzn9svP9FtQuZPZJN46c/d9ZksjUL2yS55jxTN8oMwKjRb7d0zUqMGbQ5Psmf8p9TUooK9Hmpwssfy7l3u9AJm4HGdXjnBrO8WOx4ocJVfnrGXxRn19sDCT7zo32l+MStwhas7ZAm8Mm6I035IclLi8RS0a+QhxYGjYeDQSNq52tLDm6kunAn64h+05mN7OL8tlRMGhEhpDsuhU0cwluSEXhG2MKtXe3hs1iKqCOHCN7St9+fDE5Io1/B1+8/G4+D44qy5FCSvPdvBRk36tZ/X7uqRBbf9zuoEb+9rF2aVkY+iFjZ9NgAWsTTspdWd9JCE3aJphVOYpIXbQf+01DJ77cU5qOorBRP+dM+rgyxE8AGBwCmjUjfXz1iVLh//nsrZmJOi/ZdqVsop0HtZE9iOY3365QDhkCa5rdph45YZa+TSYg/cEIR1pN7A+4rrchG7nfd/Igi48pttRoa/",
            "QcjGEOsgvR9JSYdt7E3aW5T1eUHLLy1FMXOsE3TpO+flsv33q32V2s8ntuP/cXhiRNoGwaSxeN/fsiGnD69u72q4rbP/TsbHgkZCQsvBaZFfeoKsSpf1+5tgi0fiHK0oVKsbcCmOW6pX2ujqM02Eo6MmK0kc93F8wxnUcs+Z15ZuXO0av/NA9JdOLLUQ+d6sJKwRFyvkGZ2RTAYdFne44JPLaxncCyz1ebiGkeZw26dcYWzxWfsMmt8PP6NtmcAZ91flXXJn7vVKZQGGQ0foZp13NFz2tzVjPcFpw4t6nyR1h/8u1+Nmfnx/P0Ge+PTTjIpyO9vzATRqcd4fQtbIH4ydNuFLll5P56FC04xBG3+6mi/e5ogc8S6Qh8600An0FZk/6AzezAaZ5BcuQgcpr4vI63Wb+wdJMPPF2/btdyHuqfLE5B0ZmKYHxn8Rb/Zn3KbSrgLyyvhYMnml7Jabffr26v1hwT1YZAzxk7xjHwlWeVZTQWb+6y7ZhxagwBf9KfAp59R/yR/wpTHqVq9AZ2OW2KHnPRvo2e/+jSXkBymAy7FXYn7imtuw58l5INGYVl/G+1aPD/JY28mqgIPH6yn77gsDaS+N2En5lwNo3bxMU7muTZWMBRAMDWcgrfSmltBomTuimfCWtMV5ylLZMg7zDDbaHlHG8TiHSfWjIJglg+VKzkydRQEcrSak/9zFUEd0PTraqHrAV9sWzTTApFvOYs5p8I6Pgqd7AqV5jTYwp7TatXQxeFlwpsWQpFnPO697JjTWu/kFy0Bvhkd7nDD4591RGD7E6PGZtByP8YPBhU7J7Ta+Oma/kaKexsOPyfKRypraaX6VECeFtOuCJin/bbY5ubG7cwr2NfL5pV+i3pFIhZoMPswmIPwXWV0LogQqae/m7aVIflNYWGZgrueWr7HKca9cKtB1+XAS1Vi8eN3rdvsKUusPkjZ6gWNPbDAUGu8nLlOoa+UTR6Axmr4z0ZXi+5CBhhVn3hRe",
            "tijGIy6R0oRJC0P84xDaMoXvRzZP6Xf7qi3nGUBDBsa76kLU1NliCYHB4pHt072iz2Mu1t7DwgbAVRYkTzLWsRynSrMTdryrTbCh8X51uj9USdIoLNKMvLqvhhkAKFBT+G1K7H3IDL3d9u9usgEuJ9BKAW4qDVLvS5sB34OO3ZCCgjf0hVuq8S5yDgwD6newjw8vzySmFYmuV6WryNabMJx8TOgsbYQrDFciF+fg7Cc7OXxF1aXbshiXK7mdyxA7QK11bexm7YUxwTDujkjD0gL/QIPZ4/CKMCMFM0jdcDe6F6gFgi6u85PlR72/fwQgIqfXuKReccyImhe09GrMhySK4bgFDayEfNwkUXy/KlfCGzVY5GdTK6+ZPzL43jdNSxEz8qGCNPdyIRAqXZrzNJND+97w8cwsTS28VyxeUyFdQEROM37VSQnqETHLCH1Y/ye0MZhjo/ZeD4KYm0yRoTKblkkSfu3cus/TVtvoof4U/1DbzqEPYYKbRG5gX+ztMs1i3ri5x8lPW2iQBM5HqftDxsZBPtjzjrHGItNm+dRxz1yUUOayPG5c2vfuzBJiAmxQp921SrzPxLyOC+LmdeifbYlIwW3zoUnuTzi18DXo++oM64mMdK/46xpEUO9UThrkJNUltougPQjnd4KPZxwcvm2XP+BChDAda+r3cPz7WEYV9rtS7H1inUGCXP/XDse6eQieZeeUkYgP9EJ87PEd0lrWXcEEjZQ5wUCt2YnafHe5U6Vawk46uLN1rLiokaTqIg2vnle3ANs89UvoayqHGEsW34WbY/3HC0AuP2QatiVlB4cTj6xpUVNYGmpqHLX4NS8mzHWK4dePd8A1ro4ApGPxjBoNwY5zpjhUWprZffoWUltnGpYwJ1K/DLE+ZjrVXtWX7xiNHBXSir3bCKdhhcGBnrQ2jXA/3tdDI4rteXjdazHb1MOxvBlC3Wv8RGcjKJJFJjC1SztutwidH/QBfE6WMV1i2q5WkoS3",
            "Cyvg6bts+uuP/alhVlaMJfscIfIxlXH6f8KiJmxfZm74lBynxN4TLsHhbek1TbVvL5Vp9mrIVQFX4z53mTQjrqbT36ADfz6/YulwiaaI4sf5w23qOtAIlW0leN3TnvgOwNagoeFEQBNeHzk/xZd/5Leu1Qerx0kDO+R81QWX0d8OhIiaY/k9It9s3TksZF3I2RoxI12DVGVKwYx4xAMwnUSzec6UX63WKT2tQwvb2FRIKQaF4IHdxh9UZK17fzKbL0wVKhKP/YwzLvekbB4sATqOhV26FBGERBBc1oZPp6QtQ/fWKnEafvfDAHv4gnkcyMG3qIvuzRKcokKRfpG73bZSOeU9P1L/RGfX5g2LlMHBD77cjoiRbXnw40tx17bwHRpCzSwE3d1aHnVwTQCStKozQe+rrN2xaEwCw8dNTiIEriYY6EZRfPJ9hxAV58XjOLyIBR7flj1s5h5TB5ftsATXVpUbRpnJ/j3n/aq7ILVLYnw+i6DmQXvAatakDBpwXTzbp/aBVtSAYtf/J7SrbSWS6eFutOyPqMpcFjARZ3h8iSbG9REXyUPsY3xzAmyg+oiw2ppZWJTPYqT2nWBoaVpVmqcgbeRn7MlMVG6eODasfHlqSn8Xj9bhOV57j5QZQPA9MMHn9Ne8l7LFn7y6RD/g3bR0BIHgQPj7NSsHf3FRKCBZ5WwUY7EC7kXmhn/9p/vKEG76S0pPJj/avO6DFyt0vO7fKAmUL38kIURMafG5fDo/ZMO+p0agw7RM7FRidjbUs0j2FCrk2YoudJGmI1lOkcBKCBYhCgJGp+MijCef47hpLtKhN9jsKXKniZZpu+pLDS3WbUdjznnUZN+9ce3LjGuuoBuSObeUwqI="
            },
            {
            "YsWZw6L4C1bhHvEF4kCjKHHIfj63Eq4nQ+VAgpUzxfTNwwRurj4TkNtXH9xDS1v1N9Vu/ZmxNFTa8W7PZQA5997mJ8t04SIKd1FasAS+EEpWbqDfhfhJfQj9H2dZ1ZisH4E67Pq4X/QA0Zouzb6xdApZu8KMXV47EKitDYNbw0fEGjUpAFYu1i+dMG+zty5ow50LBMIo3hDGsKwN7HRiqOpkRLg4slAnxO+pmjoIau/N4jwQx+9M2narHs1qxyGRFUDWi19Iue5k7gfZs1ytA23vgN+55z2XYtXxuj7RFp4S34eZUnplh3LyZ5SQWEAeEEIaRNxOhceWwd0zTNShdGvA0JbQidVfXrnBRLtcMvgHBpmFgnbCLcTcPAgjc7By5D0kBjYKPytyy93W7KMIiwtATeMdiRmQ6DTkulOxO+cs9TF9whhj7kkT/lbwzHmUtOdOFoXXYepxdamK6xOf1xwKrAdyPM8pHB00wCfyuhp9Tg=="
            }
    };
    // @EMBED-END

    private static java.util.HashMap<String, String> embedMap;

    /** Returns the decrypted text of an embedded asset, or null when unknown. */
    public static String getAsset(final String name) {
        if (name == null) return null;
        try {
            ensureEmbedMap();
            return embedMap.get(name);
        } catch (Throwable t) {
            return null;
        }
    }

    /** Returns the decrypted bytes of an embedded asset, or null when unknown. */
    public static byte[] getAssetBytes(final String name) {
        final String s = getAsset(name);
        if (s == null) return null;
        return s.getBytes(StandardCharsets.UTF_8);
    }

    private static void ensureEmbedMap() {
        if (embedMap != null) return;
        synchronized (LOCK_OBJ) {
            if (embedMap != null) return;
            final java.util.HashMap<String, String> m = new java.util.HashMap<String, String>();
            if (E_NAMES != null && E_BLOB_CHUNKS != null) {
                for (int i = 0; i < E_NAMES.length && i < E_BLOB_CHUNKS.length; i++) {
                    try {
                        final StringBuilder sb = new StringBuilder();
                        for (final String chunk : E_BLOB_CHUNKS[i]) {
                            sb.append(chunk);
                        }
                        final byte[] enc = Base64.decode(sb.toString(), Base64.DEFAULT);
                        for (int j = 0; j < enc.length; j++) {
                            enc[j] = (byte) (enc[j] ^ EK[j % EK.length]);
                        }
                        final java.io.ByteArrayInputStream bis = new java.io.ByteArrayInputStream(enc);
                        final java.util.zip.GZIPInputStream gz = new java.util.zip.GZIPInputStream(bis);
                        final ByteArrayOutputStream bos = new ByteArrayOutputStream(8192);
                        final byte[] buf = new byte[8192];
                        int n;
                        while ((n = gz.read(buf)) > 0) bos.write(buf, 0, n);
                        try { gz.close(); } catch (Throwable ignored) {}
                        try { bis.close(); } catch (Throwable ignored) {}
                        m.put(E_NAMES[i], new String(bos.toByteArray(), StandardCharsets.UTF_8));
                        Arrays.fill(enc, (byte) 0);   // clear temp buffers
                        Arrays.fill(buf, (byte) 0);
                        bos.reset();
                    } catch (Throwable ignored) {}
                }
            }
            embedMap = m;
        }
    }
}
