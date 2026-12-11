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
            "YsWZw6L4C1bhHpApdlh0X8Nmbf3dvYW4f4yEmM3achYRchCu3j7Up/XbQqdI2JgqqJM0LfCvXOOIdK1mjikptHtI6gUiydN2wA0ckL2A8Cg5kofkbNu333oKDfGuHaznjbMHDwhUrlN97AEvnjW0jSYr96ZcDq5lF1CdkzF+bCIitlTsGIJJ8ftF0rcVveiXAm/VEtcES/qc8pHjeNWLonCxJy2dPBGHui5/9yx0EfNmpA94Awk3orcwI+tKxtcuwbF/2HJUU6c/h6V5KmUA2aL8iIPbr6zT7oqfK4R8XccgOVte6RjO/By2l8r00J4DkiPJPHwi/IAiPUSTjhVq1a0SvP1aiCJrNRCje9yWsnKsl1jmUurMJCm2ORvO0EaPZC9xfcBjjaF1pE1ce5eDoUDY/H3xiQhhsOTa9XZEW/fnK1rM7jePQeZDVH+ktbv/5pDqDpg0o+WFcOjHX2a7NHsoeM6hH9o/2a/A8FX+oLXCpwcPZoNBMCA35nsXhf0A24G9b5Vlmb9ObvAWMlfVB2VQLSKfO6ToTTDCujgpvXhy/qeQFVZvU4ggs/43jtWoamUpEdN7vIpdwmbaZs0xK4AQOAPINFw6SEUBBrnxuKqHe2k8eNg73HYrgWGp8o7z/mjFpIRWYdslvw9HRZj9xw5DrpvNYkXgCUirpdwsHMGRP6wwV6Jy67TRkiukyKEDonvw7ik24gvQ7eZ7VMJ2aH4ujkFXeVpgkHaqQU93BlIifZIfHq/j1gboJIu5QTYIWXjQFcHf81SVQ6FO/eJMvUsGenUcEEqLmdZVDkbBF1VigPO1I97FcFikzkMEvQGjmIKaqNcjByaaHTs2zZQKzZan09ic0LeCkJHmIrxRiafm0ESgB1+Oez0p4EQfmj1GhHWRs1YBwW9e9x8TeGAeFOeuG8UDB63Zw/0hR4cepefHbOnTU8pI2C3ZgXP8mjog3CNaIuHHez1RX2MuzbGhA+uN9JMWcetwL1lofVXr",
            "oRExyghhGUMwX6sqwbT0yZzUShKS/Y9MLyb3SsWKMxf87aabKdHI2682oFoGH2slYGCwbmXfQ2B2VIVBz+gcgKsrAJn/W+k8kcGHNt0ELlcnr5BYnNjzutxR+XOF5AbrrpHzDMn+9tJ1q4hl50sSSuMfThJ2ugxPTz3Gx7GrwQuHzdijR1HGxaVzzcSIH9loQ1DzlaytVW9pH3Sr+lA1vOjngQFgMgTd99s35og7O1e7etaWtbxTJ0bfjPp/dE5EhxhDqu+xXeD+gK+yMHvEmGL1+LqNzgGelYrkA5IR0NX04A0Er9UrxVDLm8raMcV4dkNDDjW0O+xyhRdgZCoEzfdnl3+Xew9lskJmntNEaeVd1AHSwt6zKO9KC+Un64P3yjpjyhju9XN9NZfKBJ5+SvBfPtZBeG8Ac2ISCbo75tzuNzgySSOB+O1Hvi1d6U2gLWJAHguNO4NjdVbgFhTBQCboJ7P0YKZj0QW08r3ZU04vBVrD7njJeJs6X0CEdFWEeS22IL+aAEZgsYjy0IJAkRBCnaMzrdga/gHYQqxbkd8f11VtRWvVo/X9r671SyflN8/QsSaNoyj3m1RCMuAe17di3fPN0tZrj7coA6zHl5qu1liTEDgkI2wsTAUMNDlfY7bJDTHEGcJweuxV9RkyX5kPYAw9mqHs/D34sMtD2Emx6qr2etw0ByxDHXyF5gQQUOXdZY/llpzscxmZd3vvbAs7sdc3zcmD5mO5xFcd2io+0pPKbZMd6VaMHf83/H1B1qoMqYMa3o25b06ZqlVMUybH5rpMcw39n+6A3wbDJBSe8p6KIV45/J6CQdvhD1HzbbPQO7SUevi56h7JqSR1PZ9e2QQr/hGWEBNQto/L8pwMg989uL5lUPMbSPXFKnQ4qAKncStKyG557tSQIkM8EKRPSGRAZV0AhqzA4ZkVJL4XdF6OisLGdBextALX+yZf5iRY5XjOGmlg/8Cxt+cCuYytj1cNa570kCghiW/P",
            "wjCoceldhgOI2+R15N163Il5D3j7vr9/rcyQ6ujnJFHN37WSNZ7ojkjwYAktFvOfxnL90Y4kBGFMODfrqXmpf1dGn5AGLASVXRLoLm1H97FyFZAeG5kbZkBh3xsuZPHBIKQ2RXAAQnBIce1EB90VB+9Os3IViSapsY/pJckCmNptvMBl/fEt4V5O85iuYrAW6o8gGbG0PhQyrXsJ1h+fee1EdwrxcQjzAS0qH+baH5kabPb0IGR5SeLMPL6VAFiVDnY3EtKH3Gk3HRNiUDNxE+9+m8ZsVqf1HJLe9iJuszh/+m+K2jOZe8JoNf33SYzAkphCy9tsSpfuU1dfkQddSkc4T7FqDxKJVmxN6FHwZsUuMXriMG05t9mIER2+QGllUG+djvbwtOxy/LKy5hAjhnBo+I9nptI3h36jlvOIStfD4YxMrD6LRa01QDjSseXafyaMAG0Neq+xZ7FsWlwbliRY+cS8ezPsBbblSs/n+XiUKCQGz29BLQ341FDXfStzBXmKJbyIf9HijzVSE1zqliStn+1Qi/SlpNbKr57Cz3duKFrKUWBT8jQP3ZvRHaCBcuRfg67xYR+RQBhqqaojI4KztMqza45vXmiKAf0KjCXPFXE3MHlvZwRqQLkNsJ9vrT2SPJvOvhArW0a/0FPY2tvjtfPt8dqepScgkBNOIqTHNbqZOZGAvjZBjhkTkxTUDJ+2T6YHgeHh3CQJzYtRz4n1aSUOl254/AR08AQzB0EDiHjSVHjUNE0nU6mY7NOyE/5g0iE6LD5UF9QqYMQcX9+pRcBG3HHWn/hoUziJ/HTS4GmGI/tHMC6e3PyEgt8DWctAYCJT+XdA/fOlQZ1GbF7/M/JrXMpIwQhn9c1IksYqBa/bYqIRDiga3DTGnZmBtOYy+YSpDp0XuvcZQ66534CWRE5f2Af8h7CcJR/dhYRU2SbwjZu6/R9SoEYVuRsnw04KImsBVkFLuPg4OGm21aq1taSZWg+coCuCiOmY",
            "g4c0VAAZirn6W9G3xNHq+T2ZOercqZLEXTeULucjnczUD/JVasS2jXVIfQQNWXMhdoVWmZybQiLNcsDh96Xf4YPxV9RL6II7wXNQTQTBdIqaYlYeNeSn5kScalF2x4jwXDtdDs40mhjns0e/qs24wFXL9FydD0fZ9fwzk7Q35RycvASfMecxRoUiZPvpiRvJLygEVnUgi0yKwRKnioa/v2do73PaFLKGLkv3iA+rC1cKY6/1HL0fNtm71sX8+ptXfDTRYZgsy8x0/hQTcQsSNbf1Ow5qYrbhc6TEpwN7WOkHT3DTEgsVuT+bFmtvn3Iz/4PSC1f//oAmAfj5Lh5BTvUgXxwp4Y2JqpGSdrQJksDW8dlhgYk9wKy974/G/uAgPERMKM/D3C+IKaLL1ksZ528dQsknjMOJ3obY9TQpK0KN1zJFYhBfb1C4ItPdb6ZK378Xom9jEdhPc948MEmfhdHufIOrKZ3Ze0h9wgvALfvTcXxutKJ/zMuMH6es2Tb4e8qhynNnEyKxbG+3sXnpw5bn/izvkfUmgB63+7UjL4u6gYcik7vcaqBGNqq3YemrtKL1bl3sVhR+u/Zsl66ofFyZhvvrNVTZ8MrARNIm38OZtygMLwZvtltsQe3Aur7MyPnF4G0D+/PF13G1qJeKJIbTbiV6XumD2SO9/IOK3+cOVKSGQB66EUJyEFtY9VdoFm9qiZDOCU6c3iP9kV/zzEhe/EmFPtXD1xyGej5Lndo3u5l14krW+ngGR3WcCL9DAH0gmki1xpkkX4wVABEMn7F1GO4D2036jPOyLKE38Z4YGlrA4UGO3U5blGpuEJxhrSPxUVFYHfFLbGGRV4ViKcN9mmccg/NNcWajNBWMHCxBfyeF5vfXcDr56qIIRNZ27NK+bP0Hbd92x7mo1LOcxXE7KkDvvKskLRl/3la+TSLCbLSDIR6hSWHFvVJwE2S9RiyhQFrGAqEkpm2Pqw4wNGWiPwQLIufoTjI5b1Xy",
            "gmzxmtP1KgipGb6cTO8gVpHhEoOHO8h5ZF6tuUcdu1m2ubnCAnORxI9s3q67qmKuzkJJ76MP/s4QyvNdJf+vIWSNF1TYhokolw4k16/8yJ343Y2zcJms9ZRPN/MAUmpWifcrOBXUdKyWFg84gFRiqf3Ek/l3NK8aq7iMAKkmiVu9zs3oDJZ8OAv7kaMWg/oX/SIlKyH/fkWe1FwTvLafs9/ohGP8SB8hgBdo8O3cEanS7txPRtS8oz3Nry1vjAhzE+Olqywd1oK6PKs00qXO8Eb0VyOuJI1qQTdvDNgt1YNs70PsSjm3uV53N7sf/By4Fs+2mm6QluDMN3KdN+OcpWlJd4x222CfvTPanrkk2JLh7ouiesYHxSJ7YVDNlen2E/eNLtnbaLPA0fTIQ9Pq+h3ATm9TU/LgVXhvDdCyZYl5EyT1/NC9X0IxFqGgoPQlyEs48RAOkRhp4FGBfoxmOmU8jrtC0/qWyAsDHaPorQTfPwyqE/72IlZ2Fym6hZDg/JKTElEin/dA7+rRYyDz3AeeiXFWuDntDgAXoszEGFtTqgVpfBSL8wjGOg6A++/J/3W4v1dy7wJw9Q9taccGYr1nzZP/vU/ww+N4m4fz63MeH1T5Nz49Lu86QDCJfmZD35YKFfTZ352YcTTMX3mwXfe54eiWP9zsH5PRoX65EEXCYo8T2Ut/YGUkZlt0ncQ+TUGJOHmqnuB1la2jils8+Q9NObsSQ/slfDph08Y51JZOMrtej1sL6N4qiKZ1yWdQgcE/ai9K8YBarTIcVdzNiDs+/M3RhiaIcfCjbfwFj18qgkCYkMuY4hVyJ/VOUnQ+u6zNs7WUPffowX7uMkxi6AXvhkDziAnK2V2K0zeyC6n1AzHPtDslA/yrde+82XcqAcajIVsWnWHS0m7wfs2+d1znJHNVHBWQrf+vyW+vXztlZlvS/siemA7NmO7oU28WG9IyIFcUdxhXF6QlJXheuOLBw+ZakT9lsfJ25Z7y",
            "3xHEC/SepqeiYhR12IT031q0sImVb7VmiQUy2gnY2a+oGOtNaMkrJJC31RefTq6r6mHTeM+ePzV7Q1Qc1rVB9qAyZEgzTk5CufmU5lIQKY9zEJVlWn4f2ZldRnK6+J7jfi6NWCITSpcWwlpabBADa8nLrm9TPVPumJCsb8UxmbU/BuRT9dCsNE4NOI4pXcOTaWx3333SWeZAjsLf4Z9o7avEZhY3xm0IXPxZshW9eLnld7ZRNob5DyURdqvqeVMIrEw7CFWLixaj0xwBHirXxbY0Kk8do8smTg/yAQbeyVjnUGnVJNcuQYANZhmtcEARbFws3xOgFXGSmqsqdLD/NydDSMcoqeiW/0dsG/ado3Vd+CFLs6ocQQXWXX4UVlL6UzM4PMxdXGBld/zKuTqBVVGjG3tMNfobjfA+6ss9gAECpJXl5XPPrOuBYGBX+P405aZJCFeHlHcMp76LRc0NsuQ4QdyPfeC7zN6wA/+9fORcaHTleF3lVx/206gcd0hhfcnDLNHBYJyfHLRPDkLNMlx7HpSUHh0zOLGh0PZOueR9O5so3extV/9rxliCngHW+eTcqDqoEmlcjeR0hea01e72Wah7K9yWtZdXDKTA4nBqhw/3TgIlKekncFY4008/gdLbzggfCreDoBdbXRtu5Ew6zqbnTUzTvJIaXVYS7uUiVL1k469+W4WSgdhY9EAF3MA8u63nVrT5j5PIEGX6bZQcno64SpEOACcfbsy0X6QDC6QVgdXYXFcFX3hlJ/NurQmgBoW1BeQADtkSOexniWpT2ydgHdWPYFWV8TG65PtdJBjVZpA6Sw3tIvJLNWhKjy948GpweZdsJ8ZwUYq0EG9WBeckfV3UCZEXKTU+RQ+NMlvtgi/AY2uUykUsg2lYuUuEiRT+g0nPeVXHLBL/+eFfud+8PutGdoyDnxNSrhiMPAdhjz8gyvyDoMBKFBecWKGlxVg91aO+Sw0FXK36TeLCvbS80tkysZP3pooS",
            "t8VxMC5wONKU2x3HfjSftRNzplqTlOJN34C6ChzA4ST0xrA0JpfKQjTE5gaWbG4eEkM39ezjlG51rQYbPNsALoahw+vzxAeiu6MZcfAWFHU8iGCGwtuDCbp/2iJGdAazg9Q/eLlfn6MLgneYgyu6JjKslYfZ4rcnACsgQCP4B0lsx/dXnfsUMlBOtTOhLvidRytg75FoMnGw1SB776ghHkqz/oxnSDyXYuXgsxUie0uvNvkgH+hO+9eXzeTh/GYNcVLhxuLrahXsUXTtAOoMDqlAwh8504Ccqe2Oxesdo/QcJdiDWjsqN06c5A5S4NCWnhJ7esSrE3OugcpnGe/2vTbEG8cqes6xI9D0QOQgG6wOKuq2nGP1Yjo2GHgfY/SOSLOgHRLwpFSkFlTYsXdVzpbQYvIuigksSppVxXrTEcnrpWTD1IlQRmTcsafYdIQUGlTvOaOIh5LR2S0H5GbvA/s4lPQM6HjkWreunAPSkGeAPr7ZtNhT03xjH4R7lwlyaEGRjsFFalbjCWbmheUeaDku6w+wa+MPfYSYGMvkYOIc/4wVf3x94HklYwEUnY2haR8hCzE3A5Z3P9Rmkeo+MabXhIdqyQ4qjxEDqB623GS6pw5SP7L5IgIFI0+3+hP7rVvE5mEhoxSndJzzx7mnf1QGEDmPZZl5GNSN7QilQiO9Vg68tn6DgBihhtWF5Tme4EQ/ZwvKk4W11IbPWWDueDklfaumaQHoEpe2McArpW+QmAKiYPEOcCzfS8lwpMSWXv3gPr13BlTUmYVkr1kUlqAlEGA34Yav9eDsy3cegk3NGaeIk5YVazYn/pGSKmc2i2eVE4SNFg82b8Jm7sBUF9vbZFmiQ1R/CmBq9RdZizvqF4zZFruOcpF6A/Xvhhy0H5ZfueABh4mfzmBYnQpw6ibj3fDmQx5i/d44kLDe2l4j/IstMTzGlNV9LB/Qy1qaTe0numWuxFqHffQZrInjNvyP4y4xekotRY+h/O8g",
            "u5Q9w+hRUeUaXcBlbljD+NSfcqU+zWjw/kKFcQgtxoI7dWqSaceRne4dsatoWIKBv1CyUFIsFngRMf4yUUJ4jabU+YlFvYv42dbZwjAO0vPFUyk/IsPpJfXGLm5U4r36iGxoGbACaAqCDVJTXHwDqxy2ySfWphmiEsxU/csDoxRmOFUoFZvPRGJGCTWa0d9iQpwfhHIJ/HPYsDQqps7rVcPuGyR9nXWuwOcGo4B6q2CHempC4FMoy4qNMQI+ZYYDYJhxVqiAYhAjtzdAmXP2D/kb1Atm0R5+x9iUytPcc2I3zhI5/oeIuo/r984FXrL8C5jgbkBo9h9bbvKcDKNOeIsQYm45z6FGEqqBT/VF1smQyXJjvd9MklX8kMNOQT34iBFn/H5mB0l4gaLg1xJrHuVxDJqeHKNwHLm0NgJ3yiCFYqfDLvuLIlkw0meS9wFX3B6jjrQ0uJ2jSipkw4uJ0CWG5aIbiQc0h2e4PH2mrFk+G9Dk2K1+73Ucv4KaOYRl9bZCt9+4CvpuIi2mKnK9kdfNpncSZ40Fxbhf6Vyt8ynoogp0SZjm+8LYOppOUhbKr6R6Xok7EctT37vVLAqC2G4sWulmRZOj8IoPNl99h9nuh3ONBej7AXN+KOScGawUX+lieQlANq7w8QUuoADfr+Hpm3RDT2boSI3RInpnC2v/gSC5hmsWDzKjamGITIDCxKs9mVzfXVNNR0Dq+2Y6O8xKc2+B4TvSYYT83JrHw7Mqzk35s4ZnPnLAiGflo81KXscvvqX42xksI7ZZ+tycli3YXfn9dqfK2fAuzycKy8Ulysr60tDkH9KSSYSm/lo3ZzeDnDiuvSQjAoRKrqTsAswExG8C/LkrHVZVJC7CBH8WFCYDKekS9nIUMwXumGw1IIl7xNCjcRX12AXID+ssJusOV0rcDDiTO9x9lVhcSvA/SGzSa9nEIrlsI4egw/OTBWS4CQxJvQmlJaAN2lY5BVXgo+zurfUaZDQMnYKd",
            "6XWgw5FbE4YEmAu7aqjwPNoxGPBwhcHzX5Vw9ZQGB1tavjue7cWeLnAPUgZ0mBbvbTm+QDQzJ4qJ3Sv1y/5L+WsM54cCExF+rF/Karr5a+kOaUALuZjbW4mZ89FmJ0i4uYmpWf55S3ylHq2kPKGBr+KHg0ptQDi4iX9f/IYHOEIZwoYhFMV7bh85l5oKMAjIinIym+d2PQthhrnL7Ri3jaqG4sA1KRq2nCmF91OtcHiQ9XoVgHP0jRTDAJeu/zogVUQtkJ3CIv1Kg/LsCRmZNuJiHiLH1CsVE+QKC1ylhxrQXqWclwWpMTb8BOP+VIDyFEMMiNx7+Bm7ka/U5M/gWEqPTEttoLcNXQQTKXNTDTPOadNdJwAPQiFf/RbjC3iXQrJzHins+bP89YP7yZiAAiMHH8DmgFMJj4UxjTcof9Dbxr93v5ZWZN4JQ7VYzQWR+s5dQlq83yad9fPZlJk0ZJ33J3oEe+nh98HxibBtJYYs/E1Nrdtyi4y9B3gTgLNrDYySFCvC+fXVj0IsPkIEWEZuMkoUvt6hZPf+/fjZ92H10AZ2qmHj+6Pb586CZfjl4mwYlbKB+PS72NhKpW6epLm6X2m3s5k39ckYdXmT1uXHXSlnbAETcx5YcEstUWpq+2cJ1gImOuijOu1toSCJy1GLN5zGOXuHTTN6E3o/knlMh17QEmA/e2Xyw1sMXKbT6ikEf8Xwnb6xi9TXEqQGi+UENbrpd9s4ucV88oqsLfiH0RPoclBo1bm/5v+lTmC7JXqY0gzutKpGhx3IteZCkozuRZpio7ZQg7B8ZLTch9XI4S52Djf+uvF8B2Cab692cR/U3K42klZ9SGT+Evqm0jKal4pTBD78risTGz1PbwVhqe14Tj9jacFg80zgo0eIvz3b6/v0laZ1W1hm6TlfDn6ooV1AJ8cAzgrXxiKwyikjC0iVEKSSkP9cfa5T2fdizdd/h0LaL/85S7rVt3nzXgCYSraQ00JXHLiUlvMf",
            "DRwXH5izFvhXA8sprZSfmzoGGBrRmdqzO3Y5V3yRq2JRPOmyeJATwr2mcJyoe/jorrH6sRHEwup3dMd4catnMZkW87e3NEfPqeUFm8LdsWLhA2tl4Y6OBxb2FxDTPf9yEsUcc8u21Y+8jOZw1r9NNWkA5fMhLFJs79t2DriFfhcsFsFqmsDnAxqJJ8i0ZcdOucmDxzjSBB/+qXDONho7x/7IFSD7CJAL3C7Al1PMpkDm63ds96WErkzYswCsIGjZCrqUyAxda9UwBsIO62tA5mdNcIK9KbOsh/aOKikNRwC/wTTBkwv09MVebiFpqKEeIZkse+yitqj+pRcXXIXO4/KH0xcUxcH4jaqbyULHV4ovRqBrj5boOTHFKOz4wS321ppbGMWPGfb4RlFcQAiDG1Ag3n7AwuArfeMyqcZEnhuOlpJ0l+oeNFE+QdVFOxi3xU0OM4BHAODJOkuKrfjivsAJURxcBFLKOGSK0frPw7Z2tS6XyLLfA5H+xEm/CNL0Vawk16noncwzPP7Q1qODsqsGRuXv+poUbr2XPWv4ltGLpbp5WE+wwq2Ku5ryEyx+Jhu0LKggsmIMJisN8JLJF9EaAc5Hi8JtRmLL6AGVgmarCRWNmPQR+GNO5JHnlXhAya6NBf4vocgts0X49R7+q8Y90eNT3RtaZ5TfIVPcQaLp/94qmBvCAPXm7YyEiPsmGB1z9hRWCGFhNfcX6sXcro/anfC677k2gU38dIk+BddCplhE12Zt6GNUyH3oRBjDk3FwfMSFbzoeVFhOcr/6k/NeaOgTDkDvC5PqCNLJpUzunDNmcUeVleHISfRzlTvlfOk/lfkN7sB375++fCvIDeT5Kim3WZLFsGLQTPETcPN6Nnfp47TINBrTWE6/Gh9wJ50usD4yGStUD9tVAp936CSzH+ukJja92+yLlOVb9eyQh04AlHVaFv8YyyMWHcXu3SMIAhKA18/j5eO2oAj1AQ5GTgu+36cL7Xey8cOt",
            "R2ktzU8lqbUd+QTohkZLm3qxQvAONdw9VgJqPaN61xgJ4FCWfW7apKWQfFCjHeG+ySovFqmEPsv27pfLgdipWyFEkI81M7qarifTnp/5lLgrnlpml0SNjiK/irdpNwN8F4l8DdpgYQ8y0MmpLuJCjPfpzXHqfMgAFSl7MGUPZ01fTZZ6nfIKFMPnak0m0WJPwud8ykP7eB5eNGTb5mN1IgmXNEyhPMJbRmHUZilQAacEdQu8Wn4B32ST0EwSWdGhTRP2t7LSS15K+SGKQ3tMhEOSY8z21/1HNpvfUmZC5cKiiLIY/U59arv4M9awkL27hasEVJCOXV56zny0F8H1B9wMDpDEXfYk7KTM0TKcxYf4yxkHag18tlyLaLgn+MVFklhHptmRsh/EZDHKJwCqkiu6prkDZST85TfwvjyAiJ6HF2LN7rp6O35xCJ/y9PHDBsjVoayj4uSsObSqZdqx18+EsfVf+yl+dh47YauxKE8gurNrukl3hQw0FonQKg7wwS9alpHVito9w7UrjXnsix9He6z5ccn7lcoyYZFgEpApNtkiCjKW13PE6jcHMWjX+PLhYr7013VQV7LHfsljYq6x7cTlVaiMbZ/joWthSWiWamX/3QWtFnsruJENEbEKvFzWxqRocTQUw0g0FeXh+Rw8Bl+SIlLq0mswyaO+oG6UcI4UH5PEP6PtqDSVERfz4PV5UsGmQy8bR+bo0DWC7sVdgnfGsavGnQY9doWixefyyzgk37ZKw3Q9Fjk+pQlpee67m8qATnnWg/j7aKpadViOxfqLOGm4/yQxKZgKgCrawrYsyc2ndASIWeFNXI05tPsB6qu7SsByjPeAlMkchrVlagCanDxo9nlOwYOBJ3cYXCD5eFLlP3Ts9zkf66w5QJvLJuaVajZ7JNV7hK7vci0IL8eDXV/R/F/+zXjhGvpd4bz8PLSggp2+7PgNheeokBzZfRM8461Q13gB1NIxijWQ2oUXyXiciseOC03z",
            "8lNVVQry+rPuWr3glkn7gWNImhRgpzKAnj1bBjwF7FOTVXrkb2ZOcWkuXhiCr0IWj9eUiw55nb4scs0eDFgvEiAz0KSk+0BUrTBSE9bZXYcAoBVynOWdcGlGIQRzNyi+32TfeoCHrIOe/F8a2tf+kkItW1u3lvr11yFcD4yZ3SVHZlJcJ/cAP389Q9s7aw9jE1PIIPsnJvbjvcOEMII+4g5fbc/lH3rBcY9shIl7W8LBVTxaX2453pCyr99zW+sRld81DrGZC0DZ3gPoDAc5m39Q2pl80Q4Opbmlv+SVlkdLs+x7YGFilDT1X0Flhx1d3AXMJfrAG0bNa6FytEh1/0oKH6YEE8B5l/7lKlFja0Ourkmhfs8/jc2Di/XY2OS5HSTxNGhxoMYzDnaS/zin61zb4WkoOIjOKrFh/utY2DtP0ai6wlZaXTK2YR9dFruKKD+htiwbN58gSbd014Twf5S96nsiBYesGqnuqum4iZV7KaauB50D3/mBoSffZt8FI+AHosKoP1iaeJECYzzhnCmmBWv9GIrHecxa60658qj14DBHAh0h52Co4j7e12qqncd7J8DHL/qMF9JBjbpIiKrRix3g5GdMYyiuSo8hRJNLxwtzvKgQ3XlYobFVJWJTf44D9FF0jqhFD9QiJKhLTTFRUr1rv9XUbV93AKOUtF3PyORW4lwMlxVsC5d2LACX+pMrX7UQiLMQciJoDYQvnAFWt7q5Q2xEMuVoy0joph/DtBvIqs6pgo9PTpwBkU+mWXdJaquevixlwRNcBjchG2XixPNmxsc7kI3jd97ss8jbhatb/0hhj1br6lbU/LVQQs3zhs+q+ipxH4arElYKFkiFnwEW8w/9RRerWsyGyOb18LdrIpo1wkIXRtd49aSFGDUh0+BMep26TLuphpZHU0Ccfx24/G3xlsoI3xG4ajvko9lnY/3uadEYzp4Rvk+/KezpUo2n5HWvi60nr22sf593dMiXGYz/xMMzihGo",
            "4wDN8VnBjK8KOF2NkqW5xSg5IbYGscurnhZuG2TpAmXpibd8QyOwWCqLDK7uUCu3V3gKwAw73hsXTJlEKbhPGvDwzc+PBmDMu24DxKsqiR52WfU0UffhkOmhw4ChaRpZXkqgLg0kHuWrSkHcWZkzcJazHmmXuzCLykklrNGNAIT0VQHokhyZPYBJtQo8QcIZBTtTUUL5BNy9oJbkIiQTz/zFSatXIjEK+qiWPLCPW3IgC438UxGdwYzL6bfCI6j5lfZo0QkRK0uhleg+WTE2XdjbY8iTWg/faGy5l7MoGqGVQdo2rGyPRaVJhJdY0T2CypW8/wEGe46OPDESr2UjkNfXLlRNfSk2GLekSBbflvIzzmS0I5uIGS3/ue2uW1qZN4Ko+2tELhD93DBk+2/+EzDuCF0/R40YMwxk2ukP+xFRtbu4+d8ORpZaCwGXwQVK6Vcw28gJfSvZHlm9+lQ7UpTBHjHJ86laneX8CM7l2ld6eqmF7Jnc2HcFBw2n7wd2ptdY2KfpYL3Nv9NpvNWQE7NQr9WmSZREOJJRwWhiqh/zDIsZptCOzE1DqzD7E4kFNQWBLniRMBAGzxeyfsbLaM931MGygFd2mJgw5U67An/T1w792SMoQiYZoE+E54ZI9RW/Q+1wS3XgOxtlQ9kwCaE8/Y9NUzhC/GtULlhTKnRJY4TEjmTLaY4uk9hzHApBdlkXPngYOIqrkYs1+DuRGlW6CU1ccPezf4v699eYpaOunR2ytHrNBSudxDZ0iepiYF0q/1pmr1ozc52IBJWQJBvNkqH815qB9flvUZobIFoYBMAzdtrD3F2h8qWaHqqZy4lNDkU4A5kSR1tMsTAtQPXdijoWuqtMAXdQ1JHiMxzTY+PwLJKMFFzPgmp06VdI4GXBd2E9YN3OXSJkIrOWa9gmDfOIGsdDfOAeHbtASPUsA+MJ7UMdX5Izn5k+/LNo4tGUy+Dqo92kxYBM6JtXqwhohOmlcrMn2lZCMGp8",
            "KcGaZmx1kz29oMBFm2TM9xomBI+xkDaEc4v0Q/7M6pZ/yvk88AoVlnkjo2jZyter5onnjWKSP4iq77VvKZlFw4SZrpOx2cGMHzewA5/TGYEHVx3I4cThMFyh8mQfhG1/7XDM0zHqAYji2YTP/BztllXO2eycQCbS4ZulvhY+mR8M6OMDSPqne5zJ042TPV2I5ECPDk8AoFwd457qV9BdSHaZYG6H/LPTFfL5qpjUbIaC6fWrImxO6zga47XHGqsT4GBxTvWSfpo8iAPmAu6gMbYftG48PQiaM+TRPcGbxLGjSpBZIALNquoQ9P/mD1H4Gkx5o27qXdO42HSTF2jtXBtUWrHEn6uz4oB1Q6nB+ow4mqMFiCGBU50oxnCivam7SzsXj6233mWtMFLF5+Y8QGJMHh2f/EX3xclxVL/TdHlrPHj9osAAicF5El8d0ApxVLo1IMgKw43FpRNTuje4/EV4Iz+jhucGizh1hlRS6ir9TokJZnqPWr6VYZalik9P+BbLth8M3rklRYQ8I/D2904twKW/dhjGTJn+YDb2snn5+GgdXhKM+vaAQE0RIDEheMR1oUzvSeVHb5WOUhYe9tynQaGW6H5Ej1onYtI4Y31O3zA5djZP3Jj1EL7qbNyFRLWG2OfuMQURmi/VKvmWz/J7cG84mkI0R8Gz2D0/RQPkWDzGjb2ZUVSsPn6w5bx25Sgbim0uPPuZ2rTL/Mfe7q3xDWLHn6lI4VWPRIvOUfU/yKyWH64erZWQGRKex/H3oKNTIducsFVzt8lSi52r1lBGsZArpyVbZPGJ5bt+vnEmnVKXaplXlA78yJ8ExNT7Iasz7SkfeUOLipS9/WuQqYWVMIFJnuQR2WBV2ea+C9Xml6vFSBjxpKFrmTb17LB3aW7WzlINiihFAwOTJUOMCxOfAPbq/RK5bQo2DxBIznFn62YXSRSsg9SUK8r8QZIhRU0lt6mZUQkKufQMR08HTqs6msuxtw1LuX22eKwb",
            "3ak+zMZO3+tD1HoXOG701FIxbGh4BP4LC4yyWCzxwHTem20tF6AG/RD2Xtsc898XApwz38kofj4kU1MpewFI7zn1331aaKOi5wpvbEQ6WpUGjqswt/BsorP0YRfDAPuaaRCv9AffFi5XRM1WRk2eCo2a/Q2JNIPpZ5k4Int+R++guN1+TM0K+/EsAEN63spyL2PI1o2X0aUuIQ6FP22/Y6aUTJcPKBHsBylxYbeZrqN/CFvHCT0XFqRu+bhimHqmCd/bb2CvJVfJ2VyjCPV4oPFFAsYrg/WwiqXj29VdQSiEDDfX4gnZl8CHOkbST13DkrWKM+WzE3GFqERlBNBF8bC4hPZ5m/ypBEbAYFGcR18DnwKB/MZRscMTLULvg5OmqD8Kgvw9bocO0gHO0Wal82xVLd9toejXLeGeOj9JGs0C66kh5XtbBaNuUdpztqr52aLPjmL4dnPJ5EKtt+QCGnNHlXUOGlbX2Yzb2mJWg4twsYZ2tnI/qNxQS3pwDqBRXERDWTwcyi0rJLMwXXbuuImSW3Sxbv6guKsWQBkOzK1Ntzzp3rkfNYC+rvq9knWmAO0MX8qQ7QpNAfGWfsoyTTPuaAZCsa/MJKlmuEWJyBXi8oH3UuS9ZVbqcVgtuRd1jOSWFv9onz8qmk+QL1KvP0FtQnb4TIlkXykKOEtxazmarnp1tTWgq5eWkMXDof7PfeMral+tmegNRYvpelknHHmHO9ciAWs02S0bqfr/UnaQqI+Zb2EcoScbhJJfDPdt664j0vFcBniHWiF+qcx422dyjCSMtmCux08BTNzzNLv728uH8pu3KromWiAwjadTKR2x/AJGUDkpjAwp/aWDw0ziSTriztimr+zhmq6OPqnmpNSbIoTRUdFL3+NR7XUVjquJMup2MdC/VdF6KV+hUmojIdOWYRMJG/02eCkMjBH4M1fRY3XR+IudQsIiaNqmdzSbcY6DfJ2XQ7UMq5PvFNGeBW9OLCHi9ASaNg2U",
            "lMNzBakjKRYwQAwo/CzWAlgRPGILcW6bmbdtAVNhkZVZ/WmlKQoIPAE+7nwMmEF47aJ9nprd+B3UIcSFdZwowiqRz3ULAz+noC5DD4nCrBNVhKE793tQ0Hg6gRhA4++Oc7qCmLjyz9/TyQMbNpSOcBPyNeEHK6rNezR8S2ZwfN4oyx6VDzJt3p/By0FxlhXSdboCx6w5HPSK4qYa4Aw403iGGgrcOK6+xAWme2A3LT3q/Da2Ci77l+TajU2Xx6MH3HxBXlknqjHfkqjLpxYbfDgCnKqLVCcl1CU6KP/EQjztvdLfQkQcIUPstQK2mRLPLucM6sODnqZjChcNfkVGYngXJ5OQQd0gi1dJBME7ju4q1VTlmpmKT4m5U+1ZFF4aIIMpljZL9sYKb53PCFRi6Nn/CCjCYYkIb8WDK6vKO1/8EG10XxpOMS8HjVFiN3k/74+SCPYlE3GPD6LkKLgF7LHSL0vL2xKpeivNq3VHR2Er4YtImNPXJwQ1cDF4OQBTks7LBp9R/2XxrnI/v2SQ4KKzNq9Q6SH3pl40g7+g9VJRRGcWHOZ6zyR3g3p0L2mptjKaxs8hb7Np9VvPZUNxTYJJ7yU6nwSQoy4tQ5fu8/alSPUrvH8lZdBCaMAhr1+MFjHAXDuKuHMjxkemZu1zUOEbc3Lgd/+7o/FV9lpeMjuqN3NcnToZTQ8fyaNhAr+f5iqXe/XWdqjGyrRFcGdjldGGD5kYgCJTakhudcqiBIo7wi2qOTFtbbaGFB41DKgE+ntqymsCZOc6DPtAYgUWutqKpUQzMuoXHo4v2xAbLSyLaru7NblLTFAS2zT8Pp1FcCvGTYB36+TKBJG7pzyI0G9QLWFi9z9eP576oARU/V2SSIy3NuJGE9x4FzlKrNNPnzdJ5qocmoIlDsuwHWh4twsaGEXdiwqgnjc/8bR5jdXV2BjQvQEzHJ8x+6bwZytNMkwpiS0qnp3dpFKBW6u6nCRY9D0jYarvcE9L/Yue",
            "FRP/60K9+h+/5PQhfqg7qe95/eyI/AIrJhe40LYBfbufL0ODfHCn+MFoHbAfaiJmYnuo3ksGzc5Lk8no81joSJ++TQsXTNNBC/kz8oAb2uNbfMT5mYPuWLqK3ACpztaJ28B/5YsfDZ4Veoc5XvBjNN5r2CmvOHk+7Akj8P2cPZkbOuowVp8j1hqZlE/Sp7rwwgURNlqGTCITLaFwRmSGH7PfGSVWBMtAXc8rc6jshp/7qBbNsh0wria+7VuxNphMgTNO1LAbNkw+4Z9wodoIx3NmNf5eiem0IDBHirEx9zXD0a99UhGUQFXwBeRBCSlJMqDIexzjlBkwG0Ms3cqhlZBHseL3ppcrWDDQ9AAnLTdrkZMY6kiSbLeMwoimxjcCq2ZklbxYOkrEqY9h8yJ4XJuOD1oFIkFWxQezWnpERdkpj5EXC5GxJOOKKQPijxpTcOoQ8xq1fPGkhsbmhC6vFOUBSVgJINkWfsH6AN0AbxwXDp5ENLA+EAEXclZUl5D+zeq298KgYMvJ7ptBb4mxMAV0bRBi3OR+nL9ABKZ0tey/vmCTJk1bdecWsqvpgtQg3VbWwOVMvGpy3q27AWuqm1mJcDS2cneFmb4K1EsR4JYWCoQkSIx1bA/let3Gj2WWbmOhU3A0v1fEHTcajiZdIEBxZa6Z5UZIc6QOZr6gH43naJqVtA7l6ZRkO49KJ+mP786VhsiuJ4qH98R4Zxlyx98aRzc3XNzaz8gAhjCKnJRyV6yvFur/dWhP6SU9ctJAjg+zf+qg0mIJYW2H3WPcYE3pIZRaLscXDkRLZIjawYLDxpeFf7K3ZPXvrRn07dq4Yf+OSFn4GgWPBtrl2pL+ZDqXGXTpsNxcz5ujWP+7uLVpjDU+dLBgciJq3izjm9w0UHFyJHGMonTKxpmIVXN7O5qg9AfAc8CbkclWyAOyZK9uwiTSMLH5rNmGx2S8oMss87v7iaECWLOyFH2AznhyK9QRykzFd3bAIGEuqcu1",
            "rulMpNQ+t8dGnxtOqB+1FSoyZDXNbE4qJIGNRVlXSAL65jrvyPerw7M3IqsmM+eUCGIYunASf7Nv4KFcDXesv2UpBFJHKs0Qjxcj1ZA3H166iaHvyrCOG+32mu4soAHv55b8AtbOEnVl74QJMZiI5LjScGQDLy+tziPOdl5PE9EGc/9X3BALSMedJtGUcGJHBk5tfuQskhgKHEKapXu1IreyfSTf8peY82HklJR9nKsO8Q6r2mgSiGpNlV8kkjOWCyswQc4O1GH65B7jqpFJsE7bmaqRhQv0D1Zz4FnHgmO2GLIvUQ+wEJwbGzsJt+6RgBhpyGg5LSlmaSw5hxVndEIacgE9cUdTdMxNI3wU5C9HGEi96tMh+z1ozFU6K1haikJwAZ5iN+dRLsOlxKTkLdfwRc7nvLCTrENWz3T3M2OccTSWsq08QLZd3hyOoBkCVXVRSK6FSC4CVMCa6WFRaibUugct9h6gqK9C0uxKsBFXJwkj70tyBMlbo9DHXbM0wNaoY54Elcc36QDyI0QTNR3ltO1SFLyVNt/r5jdWViCHrqBxq+PZxjOv5iMD54IsQmGjdYT/c0YNws+6lO5H163m19TQ+PhJyI8ShzdFcvVTXeLP707KpW7N1gBVXr6Px4MBPAKVTqIWYQ8svhlT/JbRHPSCeqBlMZLgVmnZbJoHPhNQQK8CeYPIaZWULsjfOT0JCjLwTcK29xdF0N1mKN0BW9uxQu/MIE2NJXABhY29FOnKOwTmbtF8yPUqoVZNl4Axv6bTd4KmRx4ztQ9t/IIcQEKAtimWT8e63yVRRLU73GxHfgNbQRq4Zu+iqUcT5M7MmUoambXKL3wNzwPJ7IAftPNJVVc2pQ/x1m0l1W7xsq8blFbgr6jk+NmvBpjnjcXUdAUszL6CQHX4pBhBDO3XfZw8kaW8IC+TZxjqT/Oc2HR60YN5KIgqZaIE7NURgyN/inQnPINokQ0S47GNXpchldAFoTvjiEK8F1me",
            "90iANHSB0og7tMFcKnNKmAgeSrG0nvvb7Fq48ZhVJwZl71403B/S8pRIBm6FnK8AWVf+TfDQKelcbftGwzBFr5Ec7EKJDSG1gEjlGD61uytfwdninpN4IOdO4OcuQ5UgtR/9SFodim3/vvQyiRrkMYMOJqb0kGZ9Pt32wLFFQ2Ds7E1RL1gJG3KOkF+4VR5SGnYAbHn9Kfp+4mh/tshP8lkrvdp2P4puQ7qKuezBULfnc1si0F/OAaO4kRZar6U2fBFBcXpgrwIHXlU+kU6jmJLoAOEH4YCXcYCG3rmUt5TsRi6S/1mAhk+tFdUa6JT72KutDrLupLmOfJnqCxyhFFKbzgR7OOW8RBopjNmQgyYnIRDBFIrAs9nxJ5ud7qvn0NDTgEC3RgxqGpsSta4bXJla14DgtnpqGqAR17ynCd28SsECGrRHpu98TvuN8jMhluQNivvMasrLhUVBHg2fIGDMRjdts+1TGjaI55Eak6ovKVoVioCdDK3Irioa1ntXPaJ8yfHwJi5D47S9GNSxY2ljMmiCpCQ48SzrqBf1gX2LBEklEZkWRjgNDxbDFy7UWZZVDhLazVXa+K4+FinpTf4d8JmpoqXvXH1qPj+1Y4QItQaa6aac5x1tWUbmCfQMzmLDbXdJoXA4W6dx3e7MkaNQeuUzRiK5ot9Ss3fPVXn55Ki3vJTL9t8SZm9Fu99eVeMr/q/kVP43DhM1EOT6McSdQmvChnR+fkIHZRRlp014tlXXfA1Cd4S0+AtE8wszaEn/bqUPM8eUQoeiunDq4eEM4qIEvQGuE9ymmReHTPs5gGGTX2eVZs+zsPIQ2772VIg9HyVUKW1n9252YNEu1uS8lF0anM+6o5C1sk+fv0i3h/JI1/MdpJvNjwtUBZ4BigjEMX1dDyeHxtMWDt4AljnxY/AIXesBenqj+v/W2RQO8dp+6uxOZPr7En/2LjJy/f07jNO8w185Kjd8tG5G8QI4UN1PoczuQZEl2VJx",
            "XeE6Ql9rGz/X6cQoKXRCfKShZGSKLOJOY/w7d/I3lf1q3G5K+4tnrxf+7dN1cDVGlELl8SjSZsSdknliyfES2N5cynpv6jX644UbqRafSqJG49M8k0Ca7OYlucW+FbOslyM7qS6I7ngaq+wn0syxjA57HhDjogAzi5LHRbLDKibo0stCNGL8hICm/6+nDG3X6cW0pFmBb/Z34hRMOGB0g1oIGRYy2s+jfLWWm8uJ9JSgqXdlEwPEYFQrkorDqILuvGOYo5tFRfVqOAuVsQi0quDzOzL71EJ06ztzHciiCP3qE2hdi6Kihoz/I67C8XmtjkrglP8C7OEFdR1JIW99B2fZitbGGOa2yNCL1M5G+L+STvn6AjPVDMLDDlOoeDIPBD1mLPhmHWYy61yOrJkga5T0H0/RIegmc1uiUgs3UnDpmTIqlxKP7eO2PdsEa3DQCO/4nVdzNXKRwPqKMMWM/+QFOzmpnvrB01nd/1EINvZdJDKqkFsyugPvmxmvumdcA3w71uJBX/H69yPyak0rYbcis6JQyP76FwKWdLtxFnNKRupwTqqQ21fkzEkD7aq/RzTcnplOLPyERyR73flBd2o48U7kGeXk/ZOubblPZ0idj+Iog5378zBNepcVF2aKW0Rh8SZDcYjAhYNMDvpB9Ab14vw9QQrploGH6h9b7zkv/SISdfl+CD+L8XcCriVYALJ7VvzCxGQlD38RtBaWVo/Cq6FnBd2ff5hW47UHgT9w8sLfrnRQRDJJWeT9mP/JxY14wFOYq8y8RV3yOyV6N3m+K3DnVihaDgL76gp8fYGYRZ9Dp1KNeOdAiuMpXoI2YQwqqlECfs0lpQsXiGBY/8Ob9dkMDFAo44mXIIg8sAXei7cx2ZhjnZdPKyqI/OPRVWjRKH2m57PXI8hOyFsoq9esyPNOolKc4MxoU6a1s0PquyxuxDNBfbGo/MBQ63Fj0ABza5QCEToX4v2inFX+CCIaPgtCuU5qV8CcHM8J",
            "q8BKLvYYGFl+kyIv6enq7FCMoHbL52+FRWWWC73FGYqSSW38k9lZowfTtQZ+sB85x18185aZaSONPPVQsw7/TC8/3h8cOBdusRCAJ2NNjvKfvlhAzHK/KaD9mrZVygmex0fN2h0EtizOdyZlBk6LVWG9FHd1hpHDAtzLQMkkRDZLEqV7WdXYR/EHs2B1+W/as9ELBL8gm1bwrXIW47ohCfGCiJmu832/kzHvMWNxtqHMc73Usmg/1XLTD9weyjQibhCgKlTagn6MPu3sZyGTdkdnkz9OUAe2UrLoNB83ZIr8Pop5cRw/WazNjBjHaQXm6sFabQszeG+7cbXz70KsEANPCPxvZMiHZ43zompXy/w2Ua1bOUdBJzt0KeMy9gNMtz8l0L0VxfjtgNunYvGggAA6YfhvJ6pe1JE5ipemp//1bY+xA8suyTLUillKPNhdiDVQu4AY8m6AVmxjJqmiAqwq0Eype7QsGJ1/smmQK52hlM68FI5KxjHwICnrz1b24xXIM/33dPVNmdPcW6njQbLlsdLEj4ovrp8HGX0n9/RIx4/3wIpENhgDZ3EDJAkpaKJxSHa67M3uPS6TGoYKOMGbqxWdX+iXVY+a5zJAB+H01iWBn5IziSuRucDRilwyrkAiPdXWor/GofwauSOFaD9mjEX4dMh4SRrY1DCHbn59sWo7QXJtu6XakV/N8+03EahufmXTIkpZvBBKLoB9shAeEKn/OEw2GhQRGonlzMFOY6cmAoHsx9vvcBvfvmp17l5WMAgKWS3y7CVy9qAnbAEsksYiUjEKSH86C7rfYws10pyVnVhete1FckgzMKU1/KxD+ExeODnrSoeBfJ9cslZcBPbrmUkck4FfnSDLfF9j49V8F++AZCEttzV9Yu3FUhgfvj6eNSrpXEI2AQxwSf6HLcJoN/gHRwvbHO2bc6oA5R2YKm8eHzn07jpLBdrXJ3TVDS6advX4faWxraiIKKaNioPmSe6z1CZx+zxf",
            "ReVDFnPupLoOIHV/Ad+WmgxhpiHbcOEtpoSJYmX6mh6BRMlDKCtb80Ydb7zLZK42tN+3pF+zDTZkPRBctE9SEPIWPMU8ff0XJ2ob3aKaZMU6iEsj1c5yHSmBNIXRsbXFq27VPotEZ3BJSi9QkuI+rz71XzjbI6D2rkRG8ujnqhkNY4Q7eJG3+00yViB6a4H6KwTgPClKxwHlzFaeP27NZLehd0HcDxg/mynvb5tGwtvz04Jfphq9CTHZFTeXUz1aagYL36iSNl2Oakwen9ky1bkMg7s+S81U6aIsYPKb4R10wGtWH0z5FFqDjI+gFjpZFgwqKEV8eEBq7IkjnByekKlne8IUCQWTue2I1iylHQqjHpxpy7DDixwlzqyz58v14OBSa2T0+ygh5r+OmMZgkFtmZulUDq5kb+5vqtzfwq4IDpbSH25bKz/LrtTVneIX3Z6XzEUXKU61VHFh/6Sc7BdxF25wSVkKbdH2Y69HE9kGVCNy6Wde0jwvGNy/nkQAARnz+IxzthK3MzMVkQk0DpuihArFDfN4RiKaO14rMVSLaq5ZvWyN8SiMbSPU2Dyg8tgsXVyYpmKnO1Gx1cZ1MTKiR41bfaKwp6sA00UKscF632DkISsSrjSOBr3XmvanmqJAW1Zpv75g1kXMRTh3JfFAUn5JoGA6YxVuO+5W5AVAdNNCSJTOvdHh3DNiQGWw3KkO4bzN2eqmQAEclVeniHSpn9a/dWxUv69YOFzV6AgYR9o5sc13Wgh5B8TMHhZxdGna4L9kCnOI29OSCKWpY3wr3CgJe1vMl54KaojKZpJCEGGXNHgMgDy8xgLDzHFcV7VnHyUBGHrvlP+muXOeKR9f3rBWW4dbVc0TKJ3wm34aUE2aYsqH9LEswRTciVVT4tLAv1YgfufnfUbm7C+T0tmutUgNUPUAoQwcHuD3wSrtcjxYuf3KmTIpOlEuHNBSWYRAdOw3Jb8GIdQwR8RjyDR+DMxJWAUXzWHrNHir",
            "q3ABfE5OCQZTj9XXLCMPqfgRu/WuKYdv9Txgq3QDxt63X3+OcntH1tGFaV+pbkhMDDRds4o4CzhTpfUV8684PnZN1SOD5izmKcqKLND5q5CEcXRinmrQ7cYLTZS7fthmlbLrHE5OCgeDEykM6eltzY4jZVf6nw40K9F7M/FcG7jWDTzD5UzVRtDoFastsgKS3F82zIF4+oByF+EKgeT3CpdIfwdnyILhhp8TiqlZ9pqqvLoxtvUnvY1ByzTqf/6SxEz/3xMStxJ/ShpU98SjudehloNaWuLIttRMDlyr+hZRRbKkuNq0/eMuFMU+BvlchM5xZN7m/we8IBvBo7XVb8sH8Nf+ksKo6tnDQKjwIbZCOdKfZrbrMd12doXhtu8xJiy3MSNj+mlCA9lwYggE3tYLI3moGYbnU2/UcNp0zWRqWoJUUbRonUfnMVgeHjq4OtFjnOWLwZKm6lUQ1E7MDnYUzWIjuAcBjgdSdN554+9xWYBKuZxthm6vHR6vrJX8sFkgcwv9eYUPe6AZq+lQRDBC0l7rsXjSPHtgvb3fvsZh+Plz+Kwnty1Fn3tSc8+au8eq63xLJzskl1tjT/AmSJunT0ES95Ctulcxpw0VoeFWkSFMaMBbYIQffiE5iNelSyOZ7OPXndUxVa0vdy2VEUsvFRitObHfZxObZUU5CXOUO88dOHB/Z99761w1aSaVUtC3EQseifVmUy8Om2ZRifctEfBZNQCk9V6X03wKOPBmiENoXzuIrmc38iATgCRDu+5Dr2KXWwquUCfQO7dk2hGIlx37NaesnSGnIMg++/INeSh71yEt0fq6UyssiuXHhwBMZzTE1MAIyIQa35orCVThmqNbzKOj3HvkL9J7EunkFmidYocdwIbFH8FRNjCWJ60zEKG5PYjeTQr9zWjoHHafgzS7JN1IwvcrTMImolXTVetlZSrTlw6s7HrIO9s3dKKsjqoQ5EzR4q8SzpKF/gSlOqqdukn4GAVYfr4C",
            "6b3A6CdajnhEGXmjMyoNDN/fqfP11SaIDQqicqy5zfYz2fWYN3r6JBwwuK3ScvTlLF5uUAQdOHHAcnRybasVRr3N6IePfRysXVqHCYAUdMUoLJydKOh65C9y+zx9M9tMX9JExkeqBiU7JMgOMVaN4yzfUxdC7QcYmo7qI+MJLmAB1ErBYsuTFNFzQSdoFDHBQSqGBpNrchDZtjbmy9wA7JHYd7CnXTkQCabZNKaBGnckV9enL6syUpSzzOU/HyM5rkTCIHS9OeKi6L+QLdF1MYnOznAxOKwb7dvqKJscsFa1d560lXvYiCdN4b0Qhj244jOQyaotC8LfXcdL4399MK85WKv6vkiWc9vDYqYcHmBiPUXf5Ltbr4x9MRNYAGgTF2FZ0dv8DfdGW9xYTMj0MPnbtN3xFG6OmYcmiupQkiryIXReO2G5Y1w5rpNkaAEGf5CQDjBql42/HJEPp28oUI65Wo0UfpDpBzkUpUXDS0PvTrs/NIG5THjhBvEvDl2/A9+rqHZ501IJW30GP5HZTytnBY2mCoNDaVc6ceE3tc0001lSobe3o1seADbAhtdqwl4m3ahULg08sgOndRjKw0sP5iv+jgkQfxi23aycLgUIEAGbwWeyH3IaTpwsE/4ubJvzABPKtkgW8PzilZvkzeRFb0ULsuZxZwBYsXEFKI417vRNa6ahxFOrXkLgfj+9z64PQoJo6TvXyHgEFehlkkrHghVemgP7GwXQATJQGMIJqelLdhPUiCezL8eqjIvUzen/rFaWQhn/vQZio+qA6uQ87OrAy7RdDaBCyN5FrADRvC+ysx+PSG4cISUlAsXRj175YpXL8DSUajdLzSmFk9hxHQsDbbLHSw4hi31fKnPcz3WBPRNwTCZbYTa/le22Kbc5rabzDBwVlNj3eYhTdosTt+BAQ0ZiVHnkrc5eqwYTdbngHgeJwlOHc7/RfXUm0yKHkD1G5r/FuLLaUfhxFBKGDPLCR8y4FFwAPtQ8",
            "AO+TT6bBxHEhzQBrcibgcOkf8ky0LlHXJKKTrzU4yoLUhSwkAt8KkMj6Y+hcBu+Mfcfs1oEI9JXuoMvmJ+ZutJC6yJImeJiksn3zLCcIfA4mWfvteEXTzradH8EU4nKt4cHTAGS0bfr0Xz7EGW0LV7Ns9xdJXmagzN572her6YDRmICPpVwBOgPSsBTcUZFcScOeHY6YunpAO/EXhmVISgzSuYiNUrqF2w3rGltox8dOXdH2oIDYf665TXfbfYXOZKhbaUqHgGJFHf4d+tQdHlvl1SapK5ikZkh8BnUfAnccGXuXIjm4B/Te6K//xoToI+2tjUidtV93P6xDEs0tqqflkOOxsB/Al4aphkWqUHtU9Wiy41GvwcdHqDiFzTCaQP77JUDJ+DSpdiPwepE4A7D6tm7z4GvbocE9E72i5FoxLAzWaPVCbAdY7Na0FpFi62B8TGux76jHWArzJxZ79iGJgbUBcgWVi2qMACWDXJ3TOQ1Jxbg7p2e82zB0BIX/7GqHwiRFgpCvejHSBUsqse5uAAXyIIm2AkVelrq7URNGr09cWQawK+ceclqgW4wxX8ehwGw7OEH8AKRqR4CpB7p52oyeYdhQGZNhLFju2ffaee4M86C4Q9xRId+qwxmlUT00pTq3zJsJljmbSagFfnd9xqDCsN8XBHvlVUvL/NvYOxDRZ0ytyp+ATnVzITwYKOUumUd52rvLkMyMyR7VMsJFSvJGkOTiLzPmqzE0bf1biZOlL1saMz3OUoXkbSOEM4QDVO4d+lwCSZaABgdFANlU4rdYSmJsuhAM+n0/w4wosFvm+/TfZjcSwDfFLnRvyfN8w6QFi8UCGlbrpe0zEB6Try3QWWJduRwwZEnetmi0J+zULRE9tsqwHdlIeKnyHyvb1pi0biXScBHqEouz2HNP+bV5lh+7IFu2zuyOOxHnx0mPpt98JxegW8d5FSHS6P3VqGsCzqp+tKEs/5rIl0535lVHk5HthBELraXV",
            "7j8rhb9Rmx16z6xFZb8xb22z1hbkvsq2RcSPC+1R2oEvsFgjBqKGr0CM1cy0KWyMWTE1GKRpYZn/Kr3W4DbjGfYsmGe4/ZDhVpekXg+DHPOmiWGsLZ7MsD6fe+xWxbmNcRWI4j2LOmwjR816xB68XnA82UCnP2568RYoSFn4NuXEeKFyw/amcv70D0kQwSa7LxOG7vNs54IwkQswoQhtY0NC+TcVqJZHIx+3ohfC1lUR3lq3ZwtRMCMlJTp4yypvuj9925FpMio5J7pMaO5hwkRiUEre6bKFP0glUNXm61Ex3cCMmVyz4Jk02tqslnv414sOOUPSj8isRbQnDbEDHqA4iGAYlXFJ4UUPxTNcMz+nVkQPDRfGXMIM18Ttgnk4j+u0lyAazQnRODDfs+ssEk4KgRsFx0oa5psjDd39ynWoYdnDWUwnFJyZRF62tz7vZMs82JHePeczzW46A/tL252TogbeDCU/LAOrZMQahbWciZ42lnT8BnUsXFGeB93apChE8eQwpghX0R0+BoygFEyPLDLRGduyuhsJZecNvpztoWGLc4LuYRdfAHdpuawYtNkIK1vch+ufri3bV/CVJqxwHqocVTvggdvTc0AZ6YLEQasdykW7LVe6ci5BqWW6YG5aKSQnF6pMALOsFubJiinmV3cyFSLuW3VChdX0aiXuBie0JIVouFjgTRwj9h5cJwcEZbG8ivKtg4U6YSzGfRY/HGWoU6kqmhSJBgQeq/uSXtbKFNOB4qkhqH/ABkqIiTKr7k6Fl54tG4dvf9iLp0C96XlYTcrc8ygl0W0PPISbPscxyW7zALwjOixNKB/oTilgv7EDCEE82ePM+sUhnmydCun/w8uNfKzQVkh64TTSCq5jTl6cngJWubUXsBl+evVjO9QuTAy8Tr6E5E025AAEOsABcIONXNC+8/NSOHL2mY/nKj7vdJsJoeY2X4MbtcF6WvNuO9lMNcQ9HmV+w1BQsZehX6CorQ5m80o2",
            "mJEoaH+uTTREZl/1ZUJQbxahIMmP2d29jVMRgKEFOmxVqinGWVukyE2j/Wi6ZdyUCK34UL3a0O0PQtBdJKZmIXho5q77Vc9mK+ymPiu169GwSA1OtC7A+BjtnDtTHOWVPcQNFUb4iscYTIsa8EyyDDcyRXbPwyPj+b/inenNdDu3na5BV5rDzA5tFvz7SFlBk/6wzNnhXMl+8se/94Bw0lnPdAwrM7FJ33Ppp4beY7k0ENFPVXJUaQKFGvyZgUV2zjaNXZyNt1A8uCG0qlHXZ4SSeXPnQcE4ESHiv4q82C4obm9hg+LbleMVxEXuoeuTt7N74ff+eGaGXUMkr3QLBj9fLMo2YMBcoWn8le1Qz6CuQ5cS18Wn5JzqG4Vgrts12WdgDWDp6Xk6cqD7FLwUb/w/AQO+Tc8nltcXLXxekue/6iTcTxP/8r5hisaCFUapi2TuwrC3EKxNBeKuHtYjfgozh/esz2DcbetRKJP+F/wtjxEsP0y8wEuuPYmi2o4wtgs3kEeYIcMN7IJxQV+pvPY1bRlNSnJeV1AqDPBbtXbImXZPa6JYZStS03zynhX+zJpLcamLXDdCQVoIPmVtlFQpQtOYKrgb9Tx1gD8POeQn0YjNzMGZ/cFodtd5fGWa8wDNQDMxGcmC4cFXJJQmslgNPlbEQj2/eyo9FrrM1/26pvzSVYHZAgq8iFd5NSxQrcVwt9ICUIyxfTqC6S3sF34YU9m8Af7d88mEc+yySaQEEYhZCuPsVeLWiD5ovR6g6p3QbceIHke5fzrRLsCVeXW9lBtH9SiGVm9xMe0LUY1PjQTsO2v7Gt+eeYhB0pZ5+Cp+vE3IW8C1CJUPrVUYFCjZMiPo8bK2Yb6aWuqMETT+T2h+nTjbNz0owGNcF9fCNzLCOXxqZHOI93sw64Hs5ExZXdMdI3dTIcyXTbde+WPlw97SliMpolgAXoebrqou/1lJ+L7+XrKdoqzKhUMpgEQs7rn6+j+eMGkcnIZb",
            "BmVWZqSnk0chcs9ur9jxcI3vTO08CRoCu8IFc2jO/+Pmk3jtLlz9/rvm4axIIGuvRVYKexIHU8GoceF0cNLpHw23vixCNwEr6oryxN1vSSHsR1Zw8uqRNEM0hwoUCHBEYby16Hn8eAdIZSWCY30UVAurMyLnVSxUofNf3yHPzucx2efgp/vO2UCsrZvtn4HZJ887ZygrspnpCmujXHJNjzW2GVtwHmQfmZC7vkpMQdfoFRGn02+QuO/dpCVg9YIP5Hq/ciFGX0pmzlNdzJ5fA7YbvaiabWnecKioOrsVmuItN5Oac2nTlZ8dnYQPmw5aCkqUb85EzDesKVe+vN5kCkpr17XkQa2sT13N7k14zRGRwWBQbzXxwm+z1hTKr4jqyxqJ5nzyyyUFsXLcXL77zAkVZMCRmMn4PMECVG3sW5Ht2RNNQl/UW1LnAhnAQMaKWTobSzt2HfwConMIN+VP3FNHgJFW0tYEWGXYDn15Yu2Y8IM0Pxkp4WdR6BPvEUIE3TglIPy77F72YKpQE3XOohQCwquDqGPNh8g+boe+ujMXbAcll6F/g63IdWa7Emyt9vwZhTXBFe5LebRMpYPiYOe8Ytot1kBfkTEy8E6O0VEUJd1cGhdHMNy8iXrBKW6WOp4I/91m7myX5nKyVEW7N3PtgJ4JTVYUprzzvi1j1b8//fup0tntjmMIhUkI8HP4wCbme+860sRG2Sx4d8r6S/34JRgQwXPaIchU5rU8u7I7dHUOo4o0AZYKFBmoEbZAfy9vG0ug50mudOubDNKf3vfWEezVJN1HVw2J6zkqJmy54+cw6fXHi1JOZfjH+zGT/XTxJTdo/dIIDIVKeQdNAZie4Q3A/GXOrEmUVEie6ikpRCU5XlFqBgW1h/cFNKnadV5247b6yuAZmLXA31vy4S6Flm2UIv7n/spwhZVRAz+TiqqeMPw7F5CL5lbJ06mliXxvfWB8crHjWw/oNa8dxy0U/9wXduqBmkC1FhTM",
            "J3ph/NZNbZaxoc1sBmNvJ8peZp8yegWSltRbxSOx7gYhPn8Nqhb4c+cAplcklkjtXQgIyktjQ24UKFNQgGpq2A5o/RUuNBKadlaPyxdqASa8Gt4cjPPDU+PQ6VIEPRWajdQ7UbIsotp2fE3jDZMtiKdcenFCwjV8xYXAZlacOrLfCmFOHF/iF5T8S2i2iULlrBlQ7jF7RYfl/0gymfvZZGaeZ30WdEb7zwKzneyUsKVwAnIaX/x8YwnaLyJfKWJ6qLpT3k099Tg1CyfwSI2wz2tTy9wdiVgsINLQk+mnr1N7TvUYDYMRST9tvNU+cuNA5mQ3s5Z5scOfKtay6s4mu7IBGbnhq3TfMwU1m/ZhiQJ7KVGh/TdnVTbchQaaazqdtw3PwHkPTXQk2tHqLKut8bFPvVydsufq7pyfibGiD9y0+zKIZET1AxciAB8mEasIKsH/7s+FVrnPHJB2cPEKSXCK1Mnnh6iKV8Sh1qVC2cT2WD043Yku0X7RDm7pMyfNrzfnXv2JBQas/Bmry7ppX7yJb7Bl0XH9i8ZjtGZxMUQqJfwD6VIU3TdCieZ8sK2Pa08XPNMxqexkdxjx0CQ4QCpz7dj6uq5bfOmRFp372cjb577tdg4SqjqK+OLGCgyraFRFW3V5qTTAqZMmM/CW9yqd+BXiSYkZaRVU46YWWwDHxYvMcQg4XNl6kTETjYpSJRR2uIbecVJhiqyQEONKNHzLVaf4oyP65/wYwTnYKVTWPPf0dqee3Uk3kBnQ0Hqdwc9u02BqIx7FxZmH+hbq7mgXQsbdpVJRRwRAwfBL2EUDRTbqzo8FA8ye0xyeTjJnqS4/tS/J5LfZ2t53JHGnU5/BOF22YU9CvkLS9tP9MTZXm/EG4bOKx7wOKJibCEJ2co3VtR4AxOg8mYWoIH1Lzj+Aj65lEUlQbWrMyyCeOc6HBo3U4yvH3H58NzRKaW8WDGI8RH8NWmAxWm5AgPqZI4jsY4WaSybCYeeROO/W",
            "KUOL3puf4gug4V7hbqfUpXEUwTdlQYPYUv5cX+A/Qj58XXwBWdMfwJT37HJn3a8PFQsd4btlYiRfTVv0Zm3uu8TOLNreaUwgv2Sg2ETEqg2djxQXpue7eNGQLEgf2pxyV08GKjMBxBPC1IH0glmv25iZvyszXGk0tyrjxAO8wc4aaXjQ4C6Ljr49cQaJ9XJdx9GZEX5ylyt2bXpIoqfR6IfGfFUxCj1BJxoWgtdR77bFOawZDhgr+fSb4ZGwySTvTQ+oHTOQuQ2A+vGtL1awzDieN4/xT7lxbxuPkB8JdbtdetG7sLI7YTw2W0+q6mWxv/2y1wzZ8zfpnt46cG9jvlwHQF/vQssq0VjFLgXw2ztop0yLTchUgVBBVtery8dH+w+4uqh4sgYFoJUi3DbIthloMwZt+OKhGy2E4EIPW1SxGjR0uu86sFNEND2i4MMuewtnBvpkSrH12BE8IzPGSld7QJV4HqsatXcYFgYLXSVVGhhScoWs9/Nw4QmX+CHcdLYfOIdOSSmvjbaI8fU/6heootJIAOq3+SX6T+fQAH+/2va8Vg3t1OlkuZ4FRBBzBgSJw0M1W8pbmrLVuC14zuOgRFUk7z7i3nDt0rATpdU6lg7gRNTtZ8sbjiJjLN/S8PmxSQ6QuplvPASkb7KgLFAoO2GQagrK5bVG7CUcrjSCjv/H/Q5lrD9liqZt1PMSZNQDKXpVwTOJ5uoVj8/ehvSUl4GGDy7T45kOfumNcJeLngh3+vEQdqdr48tz5fSaIJkXYHlWniUlRkRb90KYHTAnAjvm0RuWFrQfTAMk9J/K4ar7/Dn+iTf95lxkajWTERpge3UpOW696hfdkrNBnaHg/kU7y4HkivcKnWygmpa7160pG52euKXpFs9WhKmOd/nh8XYwDJkQj1weC3iRJZq32mivgmWU2Cw6hQZDayKtZPu7EmQYPw9FZ7Tj+sgmsyP7ogjNHh42Y0GOBMgs9pnUUMewYbt4cWCotQj5",
            "+n10fTbLGTgad7+tieaTh9NK/mQxgDvxtVnWGeyYXy7ikN+lfPcAaqZLjBYY0OBdLmciqrwGLA7F13hw9ugD16ucECxAUFzsasM0Q5NCMCqkuOo70aHFQgpW264tt2fdAIAK0LH983uXpm6CIRA1A6T78qzR9akJeAPiy+p8Us3LFWRZzh/km4duugAMtsYWTbPfRPkBGyNPSgl38Ax3XlG7bH7usHIdEJGY6KmpHn0Y3hVLWOsUT0EndOYcvn0+EesA0SQKwk6z6L8HcwO+T98CyIZG8tu7ZBF9EuZ/mQ3ogRvkNUEI6+pEzJppkiViEnmoIRdr1RoebrhMsLqZV6SwKqNb8Yc7OjwtQ1g/Fx3ivHq9NTQU2sBKgbEQDM6rMrBNDdKBLse6eR8CqVwjfu5zXiXeN9Uv4Xcw3/VoGKsvLA7B4xHEW9EAnsWUgZWGRSblVkL23syPUfNiNlZe85m9BwECWzEh9gmp1A489CpuaCxhqSgpX6lBE34yJV10fzR3K2NnEDK3fSzDDzbl3rBlLn6TW5sX4AHRP9eeBFUrRDykyO77LAEe3LaniE0z6w6RTseIh+y70xYPQGmN6ADeuqc0gD1941oHI68kvS11c7zE0VQaPIvhigI3H5S4WDvEe5dou8d6PwpiPytMIaJAsdhjNVoes4YEa/6KoNyC/vFyqnjDUuj9EdsANeGpQAa1hehmVUl4li+/a2heZunnFosR6v8LaEKF5gO2cwB/Y/TolEG48VhdjqIKNtu1QvkVSt+PMrkI48iUuPjX1TN2w6JX2kiZOl89S3BMn0dNA7HDizM5kTMjbJ3sk7SSN7Mqxx6UOt4KGxuOJQTDgWgVNBcXvQ6+5s8wTqXkM9eRDIZcvIDa8k/pMT4n04mq6SljLPMQm9OUPNfWWk7jE9jiroQKQ2jHHTTidP1B/BLG5nUt0VHlVdQz7SUXjOaqk5SdFr9p8p3m4nMFXOi9iWi1nc7qJ20B6+kM1MoX",
            "Jc9WsOPlYZesZiMdbMO3PpuSVtThyO9/fZv3Bj+N9S9Q3psgX/ao1k3uqq7L2N3LL+ihoqvK/0Ru2rcBj0jee53QQJSpjmKmqSz0bztrcUUfjuYK+hJbl0LHFsb1NRUo1OzP45LUQE04ZYaJiAz2yg1TY9073LOCnaDKGXAzd1E1Kk3UzH749ZBUDc7ywfb8+BhXVYvj06CqWUTDW2mONPpvA9zb4zWtW8ALNEMwZUeMzecP+tOEiySQ4Z1ZMBP4uQPtToNak2YZ2DD9hWxVxw7diBoHEzUEaU2Et3O6Wm/R/YW1ucVSOQ5XlFsQkA7Kn8zSS0AypJwdttuTcL0jI44hw+nbd7vVveUQtUDM/sR4s0n+7SVDTaNDlx4FOuZB9FxufHgeqYx9MbLTBmadFYQZw+euD6742pDPWg5KDd6WMsocuBr/GmZyR5YdI88OspRJbcsj0r0UhnAjb7S7gtZO2tBO17/z7t4eg3UXu8EFY5ehL6Vp9CH397ukjsdgvJIze3kv5579k49v07C07zh2zpgvGtxOLhj3DofyVplaUYqh2ITK4eo3F+BzRxWEKtekr7Ftnhct3aPTAwziGHYmtZ5uT9E6yD72Z4WPMlD5zgDKolOfkZC3fdfFz87i9ymoOBeDvI9kpc2ZCSnY0YNOosaai1FHw6jmYqPIC8auXDGp8XO8v8ImCdGrlO0caqYH3LKcXIJUusa0rS9ecOgxPJHkzaZ4Ve7Fxf86LAf6x3nzXcijatQd9tUR4k3t0b+AejrhNCJcmsaMGtRu3p0v9IJMEMWHlqWCBJlpAT01uW6cNdg3jRW15Y/sZPFSNCs0SkXlL2ht6v6CLTGeDcClJR/xikmBvnAHa+dy8E+9Nzv66OdRwlxpa6d0qvhkmOdk0FAXt9qlzPxDUOG3LHrBVmnTfhnY+cbibdM9Udo7kPu3Imdl0zQC45bLSgsLiJuTRZDgo7YU3gJO9EDoBeQ0aOoinhcR1uavZwYc",
            "KFJihEe7pk+yDIMZcvDvkSlwxeswFY8clMczrXyx0oCagOiPD5DhjDc17rJvyWp7VeZGVG2+ZcKwqaP5t27so3s1WX/bbD2iBXotvVBmxxC4kpoSxsAEfvXkFovLya9c5AJl2uB5UMRY++o4ywtvHP+ROxMxgx9OX7GguGfV2HXfAZSrLV3QuGgR66deoTQk8y8bu4ltdtGQsZNG9hIFk+wts9mA2U2M2WYiXBuzGjqwLSIkxDeppOy21IH+lMiPxmbD6pDXeJLuUReygmevC+yC+NEat6mhDuD1kDS8ye8KlqrlAHea/oqfEGxdWAEGL2QvQNgTMyMH4ZyRYgeZs7QJtn2wd7Wtv8dYa99Rl5sOTWZMrDwWBnWZSTOhF3jD5Fi9IqM26JSGYTR2CborrgFE0I5tytZn0seWevUl8by4VnHXiZ66zON9mlKVO9G9KSLZXuGuC3P50PFW7J0uNa/eS7aaZXt5yqFJWeJgRBEt6OQONI69ThCsCQZ0kxHcuib4/XKVHmBycPEOMUSVa78vTDPuPj5UMewkyXdcx6+2Fh22bRC4HNQaoSqJKETqF2FWrFOBY1gyFdAQ4dTKOPCf3d8R9ofkIPSrzgiXZuJV7m1UgSWde1a5zEj7hAlAI4ulrpllXnMFc2+FuuyINuMBzhoPqQxrw5LwNZdcgpzdlorg8w5UU9OTOWUF5Cp1QMuiEI3RsFhDwrzcQfaFIPp0bmkMi19l5SK6oBnesrXWfCkoBvTz7Hj06jyi9ClRtoqmVBg7vtMNiZDQSFyDOEbEYIa3w1QbGcGLI6MEHGpobfPkzBwcMf2TA2pf06Vf3g4YL1ncStari+qvCLI7uN7PxooIMLJ6WVwZWEEIlSohjJw3fmeXB751tMg6+sExeehSMtIsFhSoOitBPjLzA4rAVra4lhg/n04HozhupBGHaRVCKkuiBbFpOHzHt0TNYHrt2QWbASLyT3i6KpvUKvj11MMq9d3whiAzA+sZ",
            "StQRQKbQb8EuADSXyJhJg2/a5ZegSkcuwnqqdWVempZzXly/XNlus0NCj7x/kZNp+d2mbMJIQcoyXLMiEP6nRKLsnGwYEFOxv/CZID8xphyDHJ22m2K+kuJy8+jvvd5v3W0hTv3LVsTV1NOhdFe9cfo9vA8dUBW9ccrLK6vFcmRDeVRa5vgPTdrGG6r4D2hI4c9lL2AAq436gzpMyC++Wj7zeQwfNxxhz4Kh2qhzfgNydwhaB9c7bPbCbUlW4HSc7mozacDxE9Bzg1TVUBOLzbLgbjtEEh+J0Mjbpkj3z6rJvAqPDjLhyhOZ7MaLtMialysV1FEOEJr7VLX53vLvTx6HlttBrOpP5MAmN8OZjcW2nEma5+mOkn5/YjtKocr/BPRu/pj+Z/5CHqZzYiXVs1a1fGeNkwYaWEqqzoyVNFrgpB9reZBrxGJCOK0/AUvuE3UgdsDy3w6SueY3yAuKyRbzT4LB5qTVnreFWpi9YRuqCxctxxPWOvK9B6iNg6IgUdJkwBVudTFnunE/Xz2tQ1/MZNADGrOc04oIBV6H3L0s5AjJHeeTtve4V1H7BJc/5/HZ0gbXeATbMSuOcgkkSp7b1hWPwWHh4qL10xEH8DIffVVgQ2vFDftcd7b0nUMKMbSb62gT40IHj6OGZuyd12r+th2fpiPjeT4JzRfJTNrw5H1+BIvfpSBO7922cLZhsXTmVC3HcFzTed6HJLTwIwueMdlI+Ungfoufr8Oq3AMAmrm5as43cKg2t8gTbIaW7rI7nGAvUzYvGQVb3u8nF6aBmb//53OY9O7QFGJ3tE/tZi9Zr+6ohvjrPQKXD+03s/7E39KTNvDQ+ZqxfGSSKBf4F9BmyeOrf5JfxaL/Kr+FCdKMqLb2TtNKbIsHrwlOGsCl+XQiPb8VWPzLwMiHe6r/dskvjX7hf6bmawc5yDKqk88dB3I9Ya7kHA+rtSSg5k+7cn5ZZU5x/KOIJQctP1vqT3hADDoMDbLn8CQF",
            "dSdJCw8yd2zQpijAdpZQ+UYyqmKNx3P+BxugohSXoc6epIrnopAm9mVpltFe8tP876EGfkRWnYMi8wlS+g14487YNhwKmZ9Lp+M4W68W/33eXG9Y9cW7KIOuWXh0tu68BXk00T4quyaaTunB20hVb25UopdRswO/NYtFybjqiBRznk5G6MZ4sB2E7G085NL2wW+NA04dZfzvvs94yGHF87wKzT/aEyvk3ite6ArgIuPHFNkk5L6Yc54qsEg7ZPoi5FhNhq6xA6n2fogn0iqN3ptNd3n9THzKe4gIX/9af+UDg1CL/l8sCOacKzdqFVM7MPvuBNxdvqLWy8IvySLrQo8UBAeTkAYObYclW99jtBiq8aWng+luMO0HVkpoYnt7LdStA3s9Kxla8PVrfZEGUByoi2kWOkgPAS9ybfvuXy66l4HRYklc+m7xtajZhW8NVcRuWKUHr6vDIPIf2RfyV849Daj+grXOOLuroAB9T3zB6/8j/BeaEcwkmwuSeqTDiDWxpe971DJfAKvzmdWvHUfLKiREgh9sLjHOjx78WE6tQ3v9igELmjwy9WbJSWIwiGxQIsW0IquZ4S2/vYMuNaKWDTQJYfkBPQXu1QPzGiQbkXpkkjUQjwLn1tUDW8x2CQR9HHaPI4klmnzURvgSv/cEeysRRp5ZdnVEzDLNpJpTXzcD+LBrgfjrtBakn2uJ11cNPxqt2N1XD/mdgpkR41+pXlGsBaXuI5eis5HoemUfJDcX0RelLwrXC94eHiVGGMTv2wGeqEjltVITo11HLHaZwHjbr1olsrrhm2Ccmr5HilP0nQOM2+B/q5kDJGgyOEkvPgTQHVn71xIR09oCRjQLfnZ6X4KHjfiDZSvFQ/wc4aabRQ0tEyXM4ZVh3Hjccubgg/7rBS7PkG7eqVP6TEV9+p7qU2U9c+x4lOUnA6Am+asl7/O3KnSI01IxG/tNod3Besl3XlxRyK0u51bEC/ClQS3mUlD4rav8pXOB",
            "QSpxt4/WYnrLF9qzFFLPIjKZaWtQoQQZZcz95bHrvRUwlXBT8MmTR+g6Pvq+4ZFlKlaXiQY7eTIrw3rq+yqoCXzAlYplcPWAYHzscgfyvckg6Db2OCR8MocrGwBHOwnCtTdLCSqvfCOlmCYf77bSmXtKnRsaoeXTctufeT6Tj5GPp7hM0MFuli8IBdudwYMso0W8PqyF+60fCHBv1POIPTdUnUcOdt+4X+fIrP/ViAbi9JcjTqeoji9fFP9iIu9Qhia/N0BzcyWik5YE1l8TEVP0Yu+++2dWIgX+YBCq8lpmRHEMPYm5be0eksZ0o1AC551Q0/NeuDok4HcxmeXra5ehQj0WsRPEeXYbDabE9mlThbxh7hh5cRqwYJcHef4hgpono8V5QUb6sL0pBYaPxj8YldB8Fhz99DY7jiW03bOzsoE7Ph/gD4VcropHD73eaJtJBCYxKgqdkm+3d92KMVKSoGgcu4kAmNB95y3x+oh1UsdhEL9i0U6eHmuGlTLA/OOQIJIZ+0PUror7Xnqpkdy5vx3SlVKh71vl7jF8Il6s95TrbhnR8XDglTMa/eHkJm8laPCDdzlr0eFF14LYpdvurbfrjff37UupA3ykF9fC2GcHhssoIwjmIuw42N3C+MEoNDH3mBZxnowm+3SVMVkV4r+zHtd0w8Dx0c3W46/e89dN30EZ+uUIY748AW+JRxQefawdaoM54mDSK3UiUkCpJ+gBas9ZUPtZuE9fEdRdAuOByFfoYp3g69sEwPJJcsPs0SX5Z1k82/Z1K+mnYmZIr+ZPCorjXUaiUPGj+hXJzYYf+w7uWh9OnBvn3dtevEy13hde+aqZprjb2ecWKa7T6DF/mtFNww3pOQKULrurMg+N9UcGmqX0V/IcU5gnYj6RFRxGkxGDxbX7qDe86r1ltGan36QA0ApdPlu4NKDw+9qUDRD79JOjqXL5D3t4vUbV21w6CDRlXa4Yckj2xVKNogTjPnt32sAoyw6T",
            "s2MzpaJlsmhxaoMQPjvzYun7k8upUlgGvmuELzDye4IKaZrP2nTcDYoOuI2vx8tt+8RmpAw3zpsQUI7P7WZXlxmNs1mPEjaLFTeAr6MyNQ6LTJHsmxpWRUKx8xCDseVs4j8AT5QFVy9nVCyb8fnD+Y2jfL7gNFoTuhcyYUHThiGkeefFG4u1lBlFhVR1+6s7mboEaCeBOxwldRS8EIQqG80N0m2q/6xWnn8rNBps+x4vUfhQ4yxWQdxwKNKI8MgGnAX/H8+s8wpPHUTR0py52h0BVpW0HvwXfnkTfed8VKdPpbKHJ+BuCwUth9gQ8VYjmY5IF8Y6AgRayqLnD5S4edsIpUShpGKq51Q4uRkc1vqwt8svSaE4m/5Y8LeKnhPQdCF4EiOtnWImsLfMAjl8elzn+XMPp6mRFNlu/IH5lsOyzYeBi187+QzqNzR3P2RXLExHRluV4FswhfXcSjJQOJXTkmEeuZfOLrkPSgGmqGPe0RSLhrVWS2xJqzkNiQQ8D1Hy3zZSQIhZA/Ssvh9/gEOuVv0Cns6nsLk1dmh/Mja9HlIzOTygscRYA/J4oHTJSMHiae/INQxK91WhoIkepfk4gQ4DatweuMOpbSGIB4b5jNpPnlzHW+tBmXMyzqQcYcahJaAlYuQt90+WQE6NMspBxNwk6VQvsT35SkCwGd9m2GOArIM7+VWnzvlQwJZyYwev/K0SXRth/w/5RReG6M9BeQ/HXzY2U9I17p2dOcNPXYq6ikKkkAOsXcYxukdBkPxsQPapb2Wo4K/xtLQnYbPfzFKU6Mh4SNcUCBjamwGe9Ozl2iZ6fGakfiEh0WDMl9tF4/Owrrgq2ecbKfNW5ldh0+Pz0FnlKGAvEgoGIujehIXbQ3JydCz2yuQ3TFrYccoS2rXdg7ychK1Q3oQ0L671MNh7Tf3JcLhr0oHoj/zGkKu/BABkq2Ra08M7UfzBIrTeUYNRS/2FQJG7AxyguV2cTfQjXkZ800zbS1k+",
            "LAfXnhgcrhKV7BSyqpKOZO9fJQB5+M1e48OEVsDyBUb5pRfJkTUCErtoRBUAhsMiEGLHPrp8NmUNKvdYYzuOoit7jfFrww1roXRumGOnYnJwhUazxLugfsQ9xBbdVaS6BT0BgwZMh8ogFpaptcmlu5WUTIgAVE05anB9fAu8s2V3BppTtVOlNrT+Qp3qg0u9d05tJy49SYvJm6J+XSGG0xY+ck6chGN1EiksuuvPDaApT5JUFrepwTInzJGJZQqP/2FWvpMKmeWQhT4vJS2fRufUI4q5CttXWZ5CUs7CYXHNwuH4GeAgM94ar7xIWPtArKcGJ6LmU2MkGXP6EVNB6zN6zRt3n6TqmUKaKHZQVxjCmHTcH2AbDyJDer3KEesrdyby4lzYfg1Uv97Z8I654WozYo0kbljGQztMtfqjg8cmcs152hXZrpqP4dt5jzm02IcEd4FSvWjWVpjYcAlJERPQhnCTZKtuL2Y9vk/W8rlQfJ2VaK4gSc1FzEsmUbF7Y1mTzpTQcyVmd9USmypA010vnoDrY+lQxgn5WNXXb4hKX7+Viy5Khm7akdcp0bw+2kamat4q10AabG2ajGHXkrwFOv6vFhU+/VVaIOSRdBBdYLXEX1Xi/mRnUCAjrCYevnjdiuCgXXfS7yKgXaxDNh86OlSG7SVZy3mvbRbMvyysog6vaN7kv0iAqBw43dcSFCOvyvu4ebP7W+EJs/S5sydHoSrnvHNd1KBDQcBYe1q7nNk52tJp4f9rwF5Bv93XBKVLzq/Kp1BE97Htb5XMJpyAt+1t8rFwjGSLf+oss3W+pjhl6UAVBVwAqr3Ze0xVmQrg3Ktw8T86YKJC4+zhJtjGHfJ4Qtn+f5WYuZBHiqyNBX9A6Y7iWK0CRcp5qWbt6aK2/bG+O37pPlkXYpjpjZHtQMYyp4E8d96hO4YUkeuaBGGHlsYxBVPybMjG0ChmU8C5KwvfwWnxl+4djl58yML0z3JKpJ9j43dAUe7L",
            "ySRE9kQuznA9Rr3L52QAm2Iqhrdaykktg5ceyKvtn8Yr612YZQ/my8Nwpo8HYdLf9YnibAm9pkzmJ9NFMe7YweqEPCyyaSLTwt+jM/MUIzp7bUP9N1UrabVb5oTSFFeUBLysZ77Z3paPISCi4sEb5eqpbAss/5IS6GjXJzEagniQDVAmZHFXWO0ILcHIClInIIysYIpSYVFZgUNqCh2up6nUSfpLTtQC2JCWrSdCFe0VZN6mlmA/yWZLs5yraE+NuD6vFM5+tdlja1p8M2U90RmZoPY6pxsBuR4EVK7BXtTzfKZais3v552arHCJZZKNY+tcbL3chG7ppwd+QeJGlEDWiKoUKsLF2SdOmCf8TeZpjMr1or3KMT/Jml2XcBA5aDQJo/rYlS4yOq3fyJnJtU7NIzPVHIiAPti1X6pdppy7Dn7BzJUW5lvxa1AsxPxa8tXZOzytBvVWrT8eYB34aUmX0/K+Z9S8l7CiJZZrcRQ505iUapvCDTkcCNYq89IjpLGoJqsn8OT1fu8NW6rgNY7EgkhSZnUf5TXH0bTi2xYg+sr8CzeLvOOiMLk2tflR/5bFdYUzrnyN1BhrI3YpW62aLN2gw+vwpUR4gFhbIWRQAwLFIB0BAvDXysn0gWLaJvdb7m3dPdeDe2Ppd7hDMTqRSqzP2/njLPDXNC6MSnQMXe1d/kbGL0yWPBS1dmXD0e1mzoZG5lzrJd2BmNPh1xFPX4QVGAhwCzrve/k/41sFfYiX1N3iMx2wyM2r//pqc0eXZKEHIujNPMZAUtvPrUBNjSM5WbsNUXac9nr+s/rh8IRkVqJ3/shwxHI59oqERXopbHdxezwA9+YzUlGlt9QEUfuGLYzl2S3gZDDElR2NJwsHkUBX0uwWa+29IahH4i/aQ0Qvr2MMv+B4kJjz0k87VQEEg7DWyBZRrT0QeRv4hjxeuRlp+8jK7HfEqluyPp7y3RPZCGmu/9vMmpEh6TIa9vUbKaaPiIxWZBQD",
            "JfnKzX+Pj6+a92Cbb0jAbOAmrm2SycW4GOH0zmS867EJxHOJM08FplvPSEp+vrBifJre9IZfd+tWRKnY9NJEI2PdbMwtmCnXpk5l2bLCnIMEFu1ClHqWiqtCOXz3dpYEHrlbxoSgs5k2u4Sd+NotdXICGlRLwODRvRZYbFHUbGMpDZhF7zqp7Ks7lOwnSNp9G7ER0B8eEPE37LHqeHlgmZBr7VpO7LrWmFjfSxbiDLDdxyhf7onerrWN2R9nbN7ROydOnxOSfnW301+5WVOzbVMST7hwBukfSYsSq3fd25h/fkAPHxgxz+ZV5KGvfl18MXMsterl9Se55nzbSYzUKVnwKDr/5ctZ8m8JpXZpC0XzqvgQ4Bb5//RTeJmWYVoWLBYXCL+ATbQ/71y95a3qIDwV4DF1JZdBjN7ccXSWTnasiAELM+xjaFjIw+m0YxESjCmykuvjYqBEg6lLcJ0zPk4jm36vgP1+atiGu6ytC5RlmRNKbc/esNBtYrVwr2Tpaas65KZlenkbgah3+WiF/rnyF5GFBIM/wtOOxwYggRyBfH9ib9uC7wLaMeGK9lwZCbK5g+wyOT+GZn7S3evkhm0OYo3OlsrN7Oil4w/taabPEJdifUDzJmq1JrGorD26+N0o268zhws/NIxzWnq0y1EbCD1d/zMNitDn522OdK7NsqR0bwFdfyAnL6pde28TXfsSiBPzGtGG/ftg00G9NeBRyxfprt8nLOIwiQv21wTBaWth4ScIt3gP/eGER21TPvlSSmiQTWcT1B5JAeXHztguwwVlVmqgYHGPOQc8ipV3+MmAstGPAeGXapcjm0obK3sw5zPbuHX2faO5LgB9PdjY4/syBZz2NtDXPo/HFvIRpNn7sPmDuUOJedtN46w1Gtt0iwXG1wk/SzofKZ5WYgjDY9uRunKkKFCFQGelRaOc4BegDYGz3Mnl6gJJmfpREj/nO85QcgkWz0I6mEHolCnZx5RUAvkNS3bZs5aD",
            "ka1zhjpl5aCuEXtPFhgcd52/KGeqpfo53CPT1zeLNBqyh4eEXKwZp40UrxZI+5I47PR5oCgITBHCx7wQ6VKrN23nkjXuyx6ibBSc/Dg83OlTC5t0oQVv4eHlJi3+l0su/+2lye3PP/21mtIAwS8Q9wRPLDn2q+ZKRCYAvtwDwl6t/A5Fl1WvMTn6JmoyjSoZ1Oe4I8Lv4pE6RODxA5YjwGZEdXl9X9eiGbkruv+V9Ym4aTIK+qQee4wo5c0ZWZVlfvSxayKtt80+D+Q/ZlGqxWMFokmxrttG9KLyJvPijRtvkqfP3L+FR/kqOde1XJAOJAfBoaR7gszoglx1+/rvf4Lps15JeOXjfy7STWEyD8KzVwaVGQacuXdwwHdByRsGxwQ4gBGxMFA+dhYVN+9qSiggsr4kN6as80qBDtt2CPND5XgY87YarKv5TNI3rFcPrt0yM3wz7Z0P/ppfUaY2w4SfLXTsR/wJFSZ7o/WGGzcmxSCFUmUqrEQCh7+o71AfVcfxUHqo7V+6fC7yZPn+veyHHr73iOL2NjPWubR0VxcnSYoFM+RP+S4UAWEyzR5vnDgps94I7YC29sdSzyzIRokIIxwG0/mLspNFb0cJBfEr5YmQ0ezX66jxhXuq4MuzkM6CFXYPgylLLEVCci3V5lScnnfLF+RPnhRhCnB9HtbqQi4rILmj8cx+hkYFDqQu+7mtKd1YyiPs5fj/8fP1b4tVUEk5Rse/9j8KrM20B0n3lFln0IM0Lz6BnAMOwehMpB8T0/Mc8oLIYfax65IDfYMtxPA3sp+UsCmeQ1hA3wr64CgZRupYCCgnjoW6Ya3AIc0Rn9Uf1C7qIN05nAAaSiYrnTZg99jEIuKfUUvhioVvLgmL40ayTui2vFgFHaBiu8Aj8i66Zbn9oLMhYkYrZSRBfkAkzw5g//Z8CBwiQo3KVVCKhKbbhCZ+JwrIFoEhxM6lGBdRMk8gXwP2xjFX0RZVW/9MpRuIX2dvuAoF",
            "/pyeKunqBi/7vee0H7XlPQ54n/2CPGGprhTqkD5ivzLuJ2XYEBFWDBi8GUzl2ceA8AmSEHxkqVwClGezYzbsGy2YwQQlPjZp0wGHDXxSbBN3Yf72HsLCMixzdgOWxVtV5UKsnLkliYMtJ1bANpt+HclI3P2pP8r/b4LdAa6bb82pcTlxHlEW94gHhjGLQ8Lc9ZrQestdrpa+h9mt+xexAyf0hpdDKJJbtIbx7KQNvok/umOGebh5TGicm0fp4zAuXGrhY3x3SUobX4FgLRK+qzu6UWaR0CU9soV8S9kOgd/+Ps0OBWwkIDnGd2pw1ntEkX+kIadJJMVV3oMtpxDji60hyTQnO53CmJFK5HAEfviUAd3QAxkuVRd6Nm0h9gZKaKNK4/i+txCojmyvibwBqIeQebjzd4yav2Zvk/UHCEVqVsTvtPOUATO+lVkcDo3arj63tvWZY/1XD1B62ONimmi0VEf5BT2SKeA4PkUfPhPQtqfJ6o7uQSreGihwZ2jKOPL11uzpNmpetg6DzRe1XtDHtmpvKsf69KLRmAPuioPFL2D9Ce/2haqDCWUM3FbitmVD22JrQtKNIRdg6BqvkaeDhNDSIqMIC3s1nUOujngO2vXsjk/AnRHh9SBdwjcj4p93xMkPhMWlSB4PBE6FyjOWOmH27Sys2nEgwQ91ResJWOsThtstiZ38TQgHljA//m4T4HhSiHQzzW7+iIwoeVUP5mDC8YwaC8M2czXXqGoROlx5nXDe14QGBrmt/ATkzUSPIDjT0F6f7/7vIfDeCOMz9Jp2kjymZcUUE0GlQ3QOIVQUGntBqWTUH4CR1Zdv6iYv41kyMj9t7WCuVJtCH+QQIT2q3gM9RsEuViROZbsBfzEW9767PkuxfyHzJmY7EM7VWXjOQsYZESBBusqX4X9KPUzz7Wj9mI+aB/Imt1yUSa91BLcWNBbRxG0yRhxTdP5nkzxVxmosGhrx8oqhsvIrNr7iw/RMk9mJBllk",
            "YLkEMOos2M47+eIn+xLLddK4J9ffH04QnzLjVrASNya+h36TX5gLs6UdkIfIkcgzuTl2sE3C4SGOV90Gugxo6U3giXnpuZcNiBkvyCK7OukGk3DvSbFKcSN/I4ctbk7O2vDQErWwsJj+5WP6nBO7bP63MYSUKHIzUtQQHXanP26IP7UZX9VLVoZm3GfxQMZNg8IMcCv6eEdGWn1kP5DvXDSTvyUVlzM3mxBMpE3Zv0SQUEj/sulY/GK2TZ9mZyGWwY7+idpxGYVvnu0+QXi5xJweILqmJt0GX2RCQ2C3HQG59wJ/Krgx7rHHXiN4yYh8c1hHPggczw28tFKPSv7FRknoAuW6Vw8GJPhTaAuc+ApPfB/k4szg2S+77/zkcW5FRl/Uzy9YD4Qe41KdsWUerYkwFyqdc04aeYH1ky2ev0ngJF+f4gEn3U0U6l9qM/4ph0QShKPIwyoGmJg3zCc2BvwlftJMZ0CgNnBSX5tj5F2wN8ELVAeATBfpua5lV4ickHoYV12jc+sxxyR/WTE5ZJOM1Fk/EQYKhsUvB+GhH/EkiESX8i2ns0TuqUoScLp13G4I1Bw6U6LQP2Iq/etS0df7UzJIxhege+QEAW8cTaRjtzudxmuISupSd5tqbagNJ4Ia5MeJ7OciIwzkohcaZOi/fpZUPraeARqMTv3W5fyGOkN+T54kpSzVkd0ZAd6j7AH1z4RKgIzoQK53FmUNwu8BktC0c7PGAOfBLikQuXcJviAGc6N8UyGfjKvQA15uTs5gtJ7/mWUvT3b8jt0Y4CX6hHHSF/pMWDpMamUksawFgtyfRMbh8RjEQHB6EGmMZKHr+yvFxSlR2sUv7cSYcIupmeoR3WBHwN54ZQRMdjS/oujCmiz/4vboagTSc/ucO+B/SeenUGSd6orwsvzrkuIsLC46ndO9Bu6XzAPybHIg9c8WJ1UHuWnv8zo8IO1Ykp2CzSyxNVNn8cA1rl/WsN50nfM4A4GE6pRJeqm4",
            "/4uDML9v/tVM8T32eN288PufkPM64EqTFBg/O4hhKPDnSQTETm4P+g9cFjLhG++AsZrcVEYF3VF9ZyB5AP5KqcFRAHWWdzGhR0gBKPBp77W4/RHAz1hDwo1VXs5r5NvnfrlosNhbDzllMwp905+1A5fFwpILNMIPTTqewtIv3nNKDlj93+IHrXQIThsdaH3Vb52TjlaDhhH8336QYhqqLLKnO4km8BqtYiQZACvTsCm2zQmPybnUPjWlz23mmve9atcfA0YrweNmucvEbQk0HQU4Zf2vJvK1fCOv/w6swZMc5dAU2ly6Q3O2q6XgIGjPGMoRPrWfe017JxGrAeFjwakSGa4SMseyUG5bCu5qV2czcbuJi4+OaioFTo2SO3lnv2+INtFVG0/9d6LAR1ItKlf52gdIW64PADaZG0Jgy0ErfzQUf++aP3oUU2dyipxzYZTPVZ+z1s2mHlQyYaEJw8DIj4YUyw4MyvM7TrTxErQqYzHytaVykoYD1oQZoVxLOFWOnRkQVP5n+lgmy4nBsIl5IoAWEzvxqdi6AeKBMPooobgQnlls4Ff+66uKPvJaCdr6lebvap7r2pUI/o4bD9Zq14MBdEX6fSA1l8+itaaaJt1dqYpR+Da0rPP8ZJikO9+YeLum6J9Snh6+Etq/l+qTRIksiAwlaxmy15VfeGiXBopHySh0MOhH3nRr8IHUe112/cjXxZznp5ywQ6SwZasVQLqjhav/X6e053pavYaKuXrDBwpHVSeMm7lNO/AE+RiYM/GeUwOjaHGQHkjIi0ZVuTvNWPvt9BXb7Oe73hJqF3DwG+JZhvk1Er2cHu54kIis9H/dNUxJjKTiyDfssCbpHEJK964rWrnGzsK7Gn5g8ZJ8TX43+qXjOEJu/NQvqFI7QNPqtxKeJT7FOstS9Q2mqVoO4EIuRKQRQnprKbAneqtDlg7VafK7sNG9QdDgDe+pRy+deSIRjOhKoNfO+3u/kB9rQrK6heujn5oI",
            "/DAHkzvs2gFhtH4gSs4AckGhZ32x+tzh+x2RWu9+9GjyMii2dAJ6umZ7TwW/qIWr6wh00IpmQdMQ/WDMwpAj7yRLKegjo1r62gEInmunrnfH/m4rJo9ujbiOkH4IIvGM0nLoHG3ptKlZoFUGonm5HyaUL5HQNvc/v7v1GcW+M4og0N735IFH4riMJIH/EDateUoFx/pg9s7HcJhg5UeKjMgWI6f3qZ83vrH+qQOUfzAxaXGRyIDqkdwQoGirUi8DSTnGxBb+F8hQ5eCeVxfZlbAR+EsIayUE9fHZjtYjwD20/4dk77mFYbYBkycPbiiicFI93099K0RbP3wO7AgjF53fPqilXUWtZXKYDEHrsYXivHYxYNDgRXh5lz6NZME+dNotQKD7QbZ1Zjldv85da/wJnt319K8AczuWR1B/M1R+A735/tu2Uqr8Sc5tj2xntZiOOM0IzheHU3/gR4obGtJcwhq+2eze1PhOULcj5J8psJbqTTqMBbS4WHP2QhvSitZVo/VFfcYfknAO4MHwSk6TEzuVzVbEeFRy1VekgE80wSv4OkCXCHM9QiV1qttPBavSKQy5E16LRiiRmw2ZuG5RfWSXrU1U3gyGlp+XQT4TzVhWbKlqz347HY1nzqDT9L2pJDIfIEnSPJbXhO7wvjdHeVjGnywiLeUWyOIcvApiivdKmlPZYJL1Gm2Qv8L65PvQk0mHz6QZTP0wgeD1OqRPUAeVvYojqaYyDtuJxHWWOatBqFvBGEpUFsjNmpqVuTaACkRQvc1IXiQ4ZvO4nbKyBHwKevYUsu3WM3IpagDQTyyAUrhIHyewRQxc6qRFi+ZdtobU69kHDIcPhK1EG6q4FEj1VnQ2gDFMVMoFzHPun/e3LKTaOkjzGsgeb38x/Ll6MF3kzETq91bkeWnrFIbO6FoFzXPil1vdDAmhcbp6OlpzZkJUKqKeVhuGirgJJ3ptrsn3dLiuSvPSF4zY999urhU0SDfDtqcETG5R",
            "pvXH0PmPZgo8iWsrX7F91METjFBqmcwo/QjWeMouwoFeJWm0zzGkeL+TTVjSFCUBLdYoq3Osi63rd2Dr6TfkkKNfVx5oryroFfbscSXoS/LUSJtyl4zOM+WxYWBbrQ/7I4A9eOP/JI16c4GPUy0F81C1Et+SF6mnkO6wFSZVzIe5JBD7kXE6/ruVyxBjuqZQG1PcFsSr99dvBkK0vQxl2qh35H9A8c+wO6qSM/mm2RfylfSpk5NXo+B0thYZjldyHoNjHGNWTFORZNQ2nsi05JbPJmaErnE/0iys6ficpnWYML7LNdryF+t2TRp2m0oDUmSRMhOAtkqxY9kM5IyLqho3q/S4JIOhdBateTd/3M0imierkaGqJDd9hkJynQykSst2rXSfWs2qRt4rIItpJl5MB3o/6Tq9iamcFzcmC/QXOokXexM+VQvyv2P66BWktjD2EbTKl1FeAdx0xtCChQf1o+DW8Kdk4MkeSt2BpD7uZakzQK62rzmN35a3qf2reO5RRR/VeDDbu4ivMlWXdTiHL5vV4qkGDkw2lPFcAOStoOFrn4AhroK8Z5T9kT08oO1FeBbexl3Kp8XjENda7NluIEg2d9uUAgKa27pkpx2hP4Vrxe71e8Yfa7YlFSCiATaiiIbD/4mcDSnl78Zx7bTUSncjVZuOz7g/q7pbBAgeAkhmeTFldfriWLTgHbncHMkgoEZA+vpIO/qAvkZ0U6375EQnKbGWrMmh6WBeOZNMqwAo3xR9GhyA2cCHGfvAiUEXa0RS+PMdWRYUa7/6miRSwRUM+cWC2ZUE1Y6Qg6S2/J/8ik9nLMr2BDpj0x8T5pfow6hWvJJY8kAY1dVWUTGp+rGkpzfPnQhkV1xfBjWq58fWtyl6ftwhht0Fa/q6c+FZGL7n+RM3WiA1FJZxvb3oihjG0J61irdVEiva4zhRHazOs1Pf6CaHknhan6HnBHE6nSvgFAukFKpoR2XL5CvLL683XUSOHNMITzWk",
            "Sc+ycrrIxY+AWS1VvMxls3jLz7yVHBDGg0BlEHvbkfv/PZuuMtmYeDSz7I99TbcDqY8pWqaVDdYgvul+vYDfl5l08IL71GBM+3vUUj0wjHEoE8JyT0i5noINM/7eHV2qTjRi+i50tQq8hkzWFBKn5BMO6A8lPzYgk+HnJtJxiGF0MTskLds/qJ7+Z7y7j+FMJw7JpPxXBPEmbPYhL5gqJ0CcD37TrRsYlUVWl/NZ5visXmpfGF7KaotGAnrR0epdNRwvatk6GzhINh73ZMzf64Jg+5TMN8FS2LRc44ELUt/7OfzBD6qTUIgggem/F0PMI8odCYAvHb0GgQJSD9G7Zwblvw77AUZ9s0GyVlAM3Bmb2jH4fjHoiOQtCV/RHDQPJYPmdo0CWk7PQoCxclPBlGrrI+Sm/I3foLzCTj+USHojg3cnHEksi/SbanWWJlmnfwJ7q5olSCwbsV6j/tU9cZYceFWbVecHz28vJ2cAQULnIbb6VFSKdXzb9FedJhMcN0anGOMjO4ksh1q/+6diAtqxgwP3J+iRYthV68MvQCaL1DI2B3dlO2+MyQAp/jiVbJJBhflJEhWsRCisWVOeZ+kAudQwVuCx6L2f+91ykRjl/ZcuwaXVNfQO/WiSsN3WorZuLYEqVqKlAPOP/QBQr4NVeQDRcuUzcvZ0j5rMPWOR2gqmg8ZOsY1s2JwzAcTf2Lkz36nOc+rW0j+7viHjgzf4zGPsf5uDwsyqL8l5uynplf491F0X5VLBfGExF6NWj5HWsGd23ap0O5iR4/ILJWshtMfDfvAbtojJgSqXpauzo6WbN/+bTcBuI3ennhFyrksPBaNqHB4VEEz+wjEoGKXI2d7QUCgXprHqsahGHosWu7pPaXp7AkK7KFoSFXf9nwI1DGeauFPFeTmqPCf6KJe200qRAJUueEMVuYQv0BKVnCd7bEIXfcewbrHWk+5mh2pqc5Gsq0WZLh4XHJ7uE/54WXtOxXPifih+jCQQ",
            "yzrGneawTogzIPMLmtBeepvVNDckolI1+4Q/rJ675wWmGGMqEWrgc8kXwcyWNcBZozUketRvvSZyG9Tt/MisSl+qXsLDRJvpeR4iSnVicyp6xwfIvDk8K5qrKShhYGw8r0LkVM5HDSGqMZamqph6qFirlXfF5qp0STfdZKIpWeGIjqPJtmHr/OzV4RzgpB03lD0DIXyNF6KyOfpWvt8NVa3PbRoqoHxAvuWScPjcEDZ1ThB9BxuOsb7vXiRCb/5/dojwP4vquMDSKljaSOIxKLy2NOOFAOeeWL0QlxjkdQf8llv2DgRo5udnqptO7O4yr+MSJJdxfo0JDEYtC5utAU9OJ2y8VQN0P5epmhkDuo15NuDOCxQaacEvnlSXFngjKph/zTn1t8K17Ts1b3nMt0hwI2EAfNIHcnfePQcDas2pTLRYvghXIza6fVvcGS31UeBdnO6qQXObEEN/j/TFI8zjdPUNtgzBIp3ANc11nTC9pxqtQFbjBm5qFSoewU6xRAzclP2pid5yausl9NtMkH4YCsZN/iLBPF/I7Rf0/HnLXsa8lXwSyBd9v1J5tifYWrGPyjY631IQzlcTQclMcxc5EHbeQICmvlchzsf+t10t75ED0M7Jq21+tw+rvizf95FE9N+kVt0XFPMwA7WTHL5r+8Fs+Ddb3fVz/1tbk9/+FjJ561ihp79w2TalZc8tvMXVN9X7lql2usN1EfHKzgXN8ggrwOMwJznoB6Gq2q8TOhmWuYFO8K/orHr4SoUl58O6vCcy9sU+PSkK1pz5WEdWf9CvtAyYcQ4J3vKLjn0SE+MHaj7svFfMwckCY5vkEOk8k25tpemRDyBB4q4WAgeGG4h6UB73aBnRneqFOKZAyUjewTnhxR45uZELCqiYmEEM9KBHdIEO3QHieLbbMv7T5wF4brsEguyr3Gyes1V0KgfRNksluURXJXyQkLvxy94W1dDRwgtVk690snixmjVSLu3n8kDpGfiyF6Hb",
            "Ri2+aeTlRcoJPusIFt4x0Mz+JZIEucFTk2uYrzjDxH5Oq9ly2jaum0osLu6GWiuuaU+Kf2GWRz9/ypVeM4uD2fSVZLbej1jZCjzfhunMwscAZtLy/iYji2w/JUOYism1eiRbGyRGC8yGBIV/80zw8Y3ZO5LeSuHWSZhz6/YsH7NnvFLp7cudQzf3LJnChhRCTIX1MhPwgh1G+DtXj3AxxTRYvu/3UYk4W3ch9IlRwGVYvaWou1+kA27Y1SGx+Da4s+qK9cuRccVkVOo9pekSuVUPSSIS9hLJ1eMRKkffFOVACShZ1L8IzKYpBDxDI9lO5ksP/XvjwuuEzUwAFeFRpiT35I7P3udpfxH7L4hJIuJ+nDkhuTE62p69pkbLWOaPI9Pg4PL4XuI6J9ncPb+vXH5QMNkP/yk+vYUJ1s+DwfBrY2tW66DEG05x2Ay/fba+2mT4OEo0iEvj/jAgNat81zEf8vLFhxwTHYmCkASXBPkYcvyNNZR3ibVt9XZRaKG9BI1L5qiGi9iNGATry4lsdRQqh2CrzUTPz01/4wlA8YBlzmBA+Hn9EcVHTNR0I2j+apI7omJx/9ZoqyPWBKMuXDyRwV704WH3Ke1sTyTlAjwASx9yVmhir33fr6XKNB+V+8/jtwYqDPxuLfZNbQzLFjc/rZS3WlYBRlKnVM/4ehfRMATJkx7cJ9biKZLEWwhSvNuv4giS/FPBTRbrnMEPI+cyc2+i6qff+HYeqwruOJSn5V1tNchy2N0lr9/Af3TlPzbRMsi98Prsw3vZ1DsVOc+2kZsaUrr/O8XYwtsHmfWeKzIEv2v9eSB1ad9SChDjOnSVnq1FXHcbV2jLJc9rLNJYW+Vf5N8Iw+qeuMSf/u3LUdRM3tc17+oxuX+QCxnAE3G6w3Y1mDfNixJLwULvWpB3t9OpymsyLJgM2og+lfvSBIMSD2+5WZPEvBxy5O10hcXbZm5ePEvDuPfu3mBWjN25joWPQ3bVOvs5zfry",
            "doKPW6TH3R0Okrqtd6wzlrI6j3YHpzFuIvivIuZGKc40yyYe+3b07qmeirvuMRgKdv4m9FOVGx9aQG7tqrz0QVpock7NafVxyLx3EDZj83x8RXicZkH1AI+85MIBNyHXNchpEcU1CK07oDSeK3ZLu283KN47dvzRoyKW12mbA387Tbb7JZYnpK7CY84O9eqKuyRDxY+E+/4bgJ8O3IC+ReM/MhF9/V47yPsO8NsLkFIRoMq7VA0hvtDVNXFoPP4N9rYRP0rUFf+nflBUbcBDvmymaqZ69FWSwdwtoK54w3eZDS/BB8i1PyX+PwzWUpBffs40YVPTI7rgtvq0y9z18yccBlBN+VeDmbIqvCgCVts06EoFGQ1UtvQ7QFilXxrqFqgoHk9M8lUpA9wtzW4xz8qPHTPOgQ9iX31rqBMSp/0bMtiy+/xT81Gm3hWcIs46Pt5hfvQS9W3fxuyhN/0+guVnuucDWgt2DbzXv2EHewC8BWBpdSUKJwQIp3ofKIFeJ6GYihKtM65y8zsIwFo+jPEMqys+JYMFNVMhcujzhcYiyKRAx3g4bbsm+b+oDIqwxSm1veB1HEBjP30HCk4ksYtNNrnlclO5IlaLPrKSo40YINE1YtOVwDmzljtXfjTKXBGum2sPmxV2sHg71022f65b3Uk9VV5Zuj/q18mcKQFakGhqKDOsDuW7HGGLYrD13eWM9c4/e0O8KfQps0OVHFsz0DtZOlGPZCn38ULM19yWj6+gn7iecSu5RPKialKQ12eGoIb8Jnf0V/ztm7uHxqeMge0x6jXweagMpsvrXMWN576q5qzd+nSIXuBTaF5EycIyr0ac4KPbRVXr96uCrZePKbT2/z4Hx+8T7CsAU2h8EMnN72xrDGgnt6Wm7Vjdd/cDv1YTxtOrrx601LgIae3kZDuYAFxX/61EJZn22dOPR4wO4E1NBumxEQoynQgCZ1J1zfY5vT1vN64RCNma1CFH9HFQFRNJVFAQnTxd",
            "iKt8RXFW+z31h/lJy575yd/pUZSzMiD7HpN0ndhVo6S0QZrXlM3G22kEhor45YtLfGkg+gKtI6xLG6T+doKvBl7ThcApoSPEjn0e77I3gIOQBJxOhdv2Jb5HBhwDsmiStfBmgFzRE98zHIhu4FXY6RFLM0A36az0drh/rB5XC8sX5jwUecIUeGMEhehB4SwOoD3VbIGoUjPriJ+UIpQ6xRAOe5yCan0hiHEu9P54jGo+c88qtSGL7Elu0sxqS/fXD4uGtxSvTpFI175nBp2DQfczTOazlHjcc9HxLVZmQzHTNTMOch/wZ/XUXkwWTVF5HQ5XQNeXZfpIof169m/yKslsoEFj05cJ0lLn/s9WOuxW84CdZ84kkAjV62Ci17jp6viv1fTYLjQfd6+gwH6rFlDtRUI4X/IJ2JjJOLJ7sgjLuj5yGC8FMnuQY/fe3vDmJvkaiX0bQO+M/YG0ZbYfpcOHU5+YurRygB8RXU9MCHrcAMtiKEgU9TqxHew3kmFMT74W5u1BALoUA6Fj9CFYTq+rYhaC5TPyOWDBygvrAqXoLUPEZMhhoUhj7enoXKUOt2oU/TjFd1f4q3zSoBugiYxSCb0W9pvvkli1VtdQwNYeQjyUb7YuqUPSR8tJPyA+BwFGstf/eLGFmBsL5GE1cIj55KDpieAJk5Pj7tNfGW7bOzFKDV+wQC6kh5RD+sGsCjUi2U5rnlCYIu5RrqDdD+ps+gc+XzNPQaj6/wGlNyY2/fQ+S82EMbZReaBYGvL1Tq2Oo8hW8xaTTBUbNCL2ekTgFwS2AQGiDs7slEFwn6P4zQnaDJrHJS06FIStar3HakC9ZsP9ZKFFCM6YAHr7ryCcFgdI4nmqV8Rqwlv67SuNUIqtSohJ31tYXBt5+NZkNeRPfdTvML120G2yrYeWhXdnqJ+xbGNZzFJjgERV4YJnAeYZGdhykAEcVixGJ9HNc6sSKi9NgWvywN1D+zyfdMVmFLxWRClSd2TT/FE0",
            "Dpb0G/Mhnl6GAWGzVbxRi+p/P1tKVBnr3dO9l8r+stuJ5R+r74EuhSZJlewaWffS8eeus8Gf28/g0pSm0PbUVZtjDcxxFLGt/wqkjNaKTQkh/aTOIb/5bNpLI54ePCXWxLzCavLBkZNxJVCDyazkm4ruX7XTg/nUsby/vFNNDwBEsBfEJ9uNHJUBgHMa0qhzr5JpQoBgIM7lgnA827DGdEfOHfrF/RZHnKSPItqxT9TCrbKkLabWkbGAFSnIVNU7JR7RKbQ5QCksZr0Wt44dkVP9E4hvr+JwSeqGWhXcNEGQ3pB+M7aTLSN8suc2XfpBc+7iP0wtpitiTXIx+Kia557N7/7vodS70bimkcYJXqdaEc/BD0PGYE1Pq+4JRw/oyump6cP8QOGypslZL5+Cz6sSvFnz7MFg6K2O83KbaS4OxESoS2rtBUfV1rnJydjcn6SwX6767HUT9f1w94dhz0v6V+rtIr78ajIjE5WOfQJohiERkLaVQ810RCIfOk89Sgv/MtPQ8MhKG/zlZL4h0vF8ZxjNCteMHkcEGERBnbBpfbEzgQAFL21k2T56w01IixQY3JrvPZfxL0lYp8ooT0wNpQjqGGVu50KhdWjricxZXSnGFPDODwMlYbMM91gJ6n3U8HehJqUKJ15v01cVMw2eoEr2pndCIxTpPpnTGyW2V8J2fNATAzU6C9XrQeKEt/yKaqGqKZre8fe9ZwBgNnNNw3nlakVYJOZbR//qIy9iFkTNOtFuzVnQYNluuPXy6gZSTaEDSnhPIKObtmKpNXLHlqfmZlI2ZP/4qN9NbTQURjKD4xUUY9zq0WW80enEEYbV39tV50vlK3U1oJLDVtrKKbGg+zYTC6IdZwuGQXzDEtNI2asXvHNn+Du3j8vnG5lNeuayhDJWnGbHA4VdDIW67DV6ztyXGGBQ/QwghDMB19imwaIvYKL71rea+BiCDA6o+w9ipUEjNTXsGhuUSYjYS7OuksHqkHJFlcAW",
            "Uj3aAtvNEz3Y1nuWtMgBKShbEfZrtdFmIrX62qJ6TF7iWfG14E9dxj9NrR/JMuXojukmc4p2a9VKRKXs5RIH+l+efmBxKNd7iGlO69yvCPpowom1OssYNE99H2wjfcbhUpRUgYOilXAg2cBgbzf8ZNXt2eddwMFUep7PY23eCJ+2AnWraZe5Ea0GGH8F7CkgcUXElljLq8Vq0ZQkLvpOiP7fCeMSOa5xnwOVzn+IRjShNCJkT+iwiHBEHZtELKaUonzZc5fBv97qelORlEnHoxGUm2i9gMZyr6ju+piRnoqAuohJT83KbR/wiIomVrrWpvR6s8pwxZmIIqkK6Oj/uU0B34IA8Q62OQngxWSOrkJPpp3vuX3YOOLfzC0SgB8R7sjLuz7qw04WCD9NWe7dF7DClLziuPTF/VzsbNEOEwJUg5GuL1FVg3qFk1Qb1/s8mny5NtReZpKq67VMpjvbnU9nGcJ6o8N6uSNOy5WS8rvPBgdddPZNQNRBYe8vyIc3XG/6x0vUgh8hNSoEIyjW0t3N25iSHuQvIE4GK5citBf5F5DpmEqijxteHznutM8PQ2GAVrRNUrqr7C+q+7/vDR4FKla4NDc70jWjST7jJphRZLSQrgLazDiyZqdARp7v8zHdd7mw0Awzg3RPbikcLWYA6lvuBY7kfMlP0S+VxUWN2zsHh2P+k7YFeIwMWsajso9LQ+rCNgkb9MntU4jQTBZqOiDk7nWVsYW4z7MNEchqU7J+fuN0USvgP2YpySwslUXHir2xQeFtTkqA4Wuz8hfIvq8pIyQGdjIZOA0Vibq2nlpacD/pSFCaeLr/Eah6e2nCNfqfW528CjwW3IVzr6hIwLHAOv2zSdWXSCXik/iyS73HhbwMYOUFdEZJUpSbL3yuSqlRtDXHujoNbAOUx4ichsFKqAu9biKeUboOiTpzy4EjZLNOvJsflT5qb51esjBSim8HQwlnW2BU3u82s3k4FFiDDnBCKeoJMdJ2",
            "oDHVEbfucnz19VMt6ZFsJzvaJ5pYmpH8WHd9VwkfiJl7/0RYDvVwnqMLslvEKViuL5aGJfVnR2cr+mDsFf+ectrNNPsAgxBomZiZscUb9fQzOptxqLYQEfcL62AaC8i+dDOc6qlV8EbnYkgNgOhBd5yPbtjv4n8jSiXTV+IJG5n/l0QTmc74D9GzFMDLY5yH/uX8hnVrV7gmzW9GzCNZuLTcqOo4kto9j+vh0XcB8d2IQL64MoWv2UfJ+M7QzaKl1ecrTK3gmKjFTb951P9/NeuwaYwOk6UGe9dcdcnZYJKyDZP6BMfeF1w9/TscLgwgWWcGJA9B5TrnhFxLiEUjro8hziGkDfwfNVlwAh87WuhB3bgGMjZA+T6uLfdfaTLPkdWaAP7WDVQTaJI7kG/UbP5LOat4Vz+SdIEpa2eZYhB1GepFVxz6MPrNI1u7MDecoPIcxphAfoK7FlWbNaqttKkAjzXzJ2F1opxWwkPe1K7SODn2KiEOF9jzkusGnXf+LfovAWfRct0SAvo4R0uJNO3N+Qa/MiFDYRawHHR9oyZ3LRWOevcIbzxwpfwfALElFDh6UBmutorVOvZNnLRRWUGI/iBgXq/auPT2ZqxI5TTv0scsh1dsmAzkMYUfbxq+lVAoIVSAE0nkBRHmZfry5nkfXsfBys+gIAzHbzvQKjwH9mgIuOCwxF2j4ojsNSDUiT06RIx653k4iTJt4FBpnWSuhyWUA19S6HbjZUuqTEVzrJ/2rwls9L/hPgnKkBYY7IyB+683QGiTp8q5ZYrF5K0PR3fEgCoHPtQz6sHDsZwYaP4g89p/QWiBLFKi4KNqO+KEevt9X/zPdMPAQ1IYtk6uNztWbPfBBr2b/yNDNpy751O9Og0C36KQZ2XJgnFpWpeJxmbKK7w5aGcL8iKs+eZezC+qAMm8Ktu2TkGDkDnqU/SeFIC7Fc77UTZrMwP+sQ8mbxKe8VSrEYISM0r1J1mM6wOa5Rt5I/Eyth4x",
            "WC6Z+YmCEzkdF6eH659Ut4Wi7qoyOq2t9vijlnnBobfsw9P1UyWRlMyO1RuU/DLeQhMGYJqFICA+2ulwTUULeL7CvXMrh7BgTanWm8EjjZAwlryUDsSojJF46wL8MqdpmZ/LeUEExVYSN4dMNVI6ScCkVwxvZ7mN5uCltCqp89NEIRSUDuTY4jp60mNfDCzpxEkaQCiuY7D23kxNEDamz4zR/Yq6cUdmejpl0XyGBdqhG8ru5Q68g24Smd8cGoLvwGDOd92OXmwyZlL8/x6ZAVPACYKNm+GfnJd1ubuNBb5QNMav28ppmFfTeHOTKfgsQTXySNRbIPySFixXbo8NFTEro/ohXRmMM0EY1Cj+ZPbDQXzZiqg0yXIoc85EHxp7+hczp6EeOfY6nDZAs4uz3uj06mHIsEagzaRlXJaP9setPIzVLsIqFH8s7M9+6vZqXaAlFZ+w1A5HD0QiI89u2WBP/1pvdvzJW0d19APkc5eltGVwj+z1O71rPj8sMbDd6/awObj6WseN9EnF9W65lxdElfKPhmVbcXevecsAuL5Mj5+T3brTPR9I2cnf+FuIdgiVY76dkLoKnIPyeGF6P2j7JR3++iksB/VR9IZKLPACU8WUE5mSnmteV1D+thctHLaccrac7GWrSI837ifw18nl7TzwMCJqBhWCL9PncfZ3O5933YSa9WWAqEkfCMkIdIiRoKUwoRnDoeexJPqqcbjmre6/pKPfDDarGyhTjCRk7g4Cyd1HWEIYUZNLkATm3mLazbMA4RVKJcoVue2Up6TI0j2J0Z096xmmTFdaU7XeP3uxS0vMbwZiSjGLbKgZDoqK9/gdQIwxg3o9i7D35rZScnwaSfUpy6xRVqC95Q6JZr/KFoxv/wozcyubBUy4ijmB2L57url47QLn/9zvOPNqm1Fvjo3wA+MjpPZj5fYJXnvP+CA/BPJKA3UxycyMffVlII5G280ieAq1r3GiHeelpncKFV6fKgo2sEfV",
            "9oTbMNnP2bXc0d7x4+ttcy+HcsXBmA7WmjdYUc+QCGkuki2J8p3U8uIhYI5FySC0/D9tulbkcCa+TBPHufyIu8lmdKtuoENWd6TF8MH+jP/FnRIipoTaN4919wF/4Ssqn7b9hDxtIh4+m++EB+G/8vG7g+WrZ8cYi/8Sg2fnUEpUCJitbkFyZtrr9F6GeSAISdwiBkjOEQy8Y9P7vCPwibx4itq5Rr5aX1OIM2+KQV/UCnqJT4reeduAo5gehFJ0fCM3Mj1QJ2ZfBXUWUhYFz2Ojypmfsmkm79WwZHISp5ajCyy86IdRPdcYfnssx4Z2QHCV5FVZTNK/N51sToyAF+PV2+0tZ7c/MAMXtu8RHDYKCsbhxlRCcUrk5s6BwE6atnvI7ZaGSYvxhpncefaVfeliLY3Fs780S4CZ/AQGpQsIzBuwClguj9KFaVVDbLxFqOs6lCzkS4Ve5XyLj//ezQf6NsH/xjp6pWfSwcNRVr61erI6YAqQR07fLnlqqViYFeZIf+Lz837HYQO7ji4lfGSaImlbRdKKJ5BcH0GdbsXMts4nJwkZyAgyRFLflFu66zNVpenMHi0OznxDYc87tOPVHGUIQumOaCUg52YBunXZisrx/K2GjVnsTfqBBMMpFxNfFH/u3Y8zZZKvTCoHHbzs1UNsT8ElxLJdCnFd3PYsfJ25dkDGqPi1KewYQ3Xy+hxmHbU9PyjPevj4EcUPi5zoxNFP+x6k/AF7wjKLj2VG73MaQJylCc3dScOYmg2UoJ+7a0USroYNzMZpnpStRc2NCgSC3yEKN/q1SnF+IGSYEVBIZxTY8l/flECqIdQ7dX+21sfQ131wnUZQgAna00v7Z25NnUJEVoI3V+ioCkYGm799Lg0UBJYbZof06W1y2DUeuFm8X1pwWH6cpT3F4H7dotRfk+v9zZDsk7lBtoogl4g+DyHjc8Gk7Ek86TI6R8o9iNk+PhV8KevCJRTYAZHMYnEsuuCwl+DO7uld",
            "CCP3iLlWlfH9fwL1b5ma8JtURXEh8KRPVL6m6QrAMsTWEXOwiSYQVgc12R7hGbq+FvceOcAcDUMyjGLC81Bcbh0d1+FxrSc3fMPwTv4yWVt7ivWLGq+GEgrDmOQwtyTxPip8KzjPocBKIt+j+YOtKGe2r/2kq3Em4iv4p+qlB5b6BwP1S9/XQR4ZETuRJTaOWPQVDt05BeoHaUG3GX7kLv/lJykNiGkIUVtAP8ZhWppHcFthVmQJIEO9lGWLjE6H96o3dfxincHyRcIxtcLoBxtwDzq8vpaRnotKXXbPSJ/mHe8BwivzPnFa5TGrLKut9iE4MNIgP0BGAKDKOkAKdNdKFmi0BvWp+HO2rXdvYhg="
            },
            {
            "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"
            },
            {
            "YsWZw6L4C1bhHqGpxFy7Ls+RYug6JNXEOdfOeJOxKvOwPwx7U85FKoA6FTtMXkkJ7xbC5+mqdXISYsOnLCxhCOmq/LlUZJCguzlMjKMt44F8fpE+5zG35Mn/DXGgxL0TW8Xln2eh4VP+8o+pYDAHcSQ3dvDNPzBQS2lmsHYTJJCjYrpolmQ4uSgKs2OUlkpj6BMgoY3UUob6t87l1uPK6FhO6vgyEBrkfgCzG44c/A6c8qYNRMZpb3zoJI46NIJya7as8B37CxASVETyDAfbcFQj9fSoN4rydZ9WP/bIyAQg+cRkUFDipycWkteWq9tHTu5y1g6iH/9npfZHh5CKheKBWr+dx0MphP720ZW/expH7bvVrvmhtGXntdTXUxzsHl/WkHTpcuTMW7PNlq2ydzvGOfTHLZD9F7W05vl/V4AqiuhWt/pEgRAIWkqDcm/fjqMm34PMMMsnzjmFITk2v886oKQ2rpi3KrdfoiZ4RrMLG0kWqIHVM3sxpFQcMLjNPeAbe2AiDYjHUTa3BA2lidQdruNkUscNNven713EzR+PcQ+6PZfkf/oiAuXTV57r9hEQdpwN3i/rvpQGMmQSB0xqPTGEwe/waDll9hbmLXdK95us6NckjmcIIpZP9egCmKOOujFAC+qG+2nNukn3/zh4GND0gl4uIiFKDa883WBDKcDPWzHGHLrd8j3BWfZVZxLVgnrdiaEQYuqkV5LYEyiuSpH2fFytO4Up/K1oBrDpYJjf++Ydc2gVo6sg9Nz2rPWR3YigT/bDvF1mFpxoI/vSgVTHFludw/sEsYRgCMpMRujLpm+nbEvFQARS/JVcuDS+6MOgKlzX+93qs9hzhc/0zqcBP+oupd6kNshBsXtN3oYpUt5h6vH0YEAPsKhKZ9M0UA7gOE54CikCEKS5TeNbxBNznE113DN5NAGlPHV0va164/UMAuKv4evH1tEGs1RGTycwnn743gTZBDXdWxzbsdz83AcprxzFG09m",
            "tCCFYOLeT+cAAD8Bz5ApO0gjT0g2q2uOFQrps0CsXAaJowLXClHEWhdB75vdtCSItClddtsYzP1NIle1JHTMrsD8ARc0yiy14leI3Lh4YslEElO7cLPJCSY0hkHs1FZ8EUywOCd1PQ525eJdvECPK+pOPWKdLFnI11PppvGCfpksT7x5GHk3sUFkr1hcAH/KwjpCrFxrxj0uPqNOlXSHlM+DwrkoR87Smjq3vw7x+CbMmVDcDUWrkRoFxwCYfrnrVN5Ie8Hy9pdAJPYLvPnyaUzJqIsr7a5gcU+kAQyAzy3dKTeOOnsOQHK8mfgewLqnqc8tOMEa6iGExWkIf3v7wFo2ByncKHRWMJbQRfAaBBsBHyw3obpvVoXvBRc+NV8mVTpuJ3EINaYX4wgPUEINJ+VdYGm9j/v8LaPfkzz8/nc6SQYjCx0rVGB2kdVWbhOiIF3ei85nfnuCqkUp6lwItLkVt6o43O03KPwggo+LbhIchPGAsrW7dxLxISKzqjKkoizfDy1Y5N+4dLhRG20tkU2X2mLaDOmMA6pQRxTUAlBhcsRWuy+tGey51hDBEAr4Ch7UkeykrJZlRxa7iZ6Z5E4BTASw+y833eRkEJ39OLJp8k8TLSFQ3z3oK+s9N+OZi/1Pa6pZmYqXXX/y9yQxjsgW+Aqv/ENoqfruKFYmhDMVJ2uO7cJtDZp2aiGC9PyXHcShwurzeFIL29831llXQ/a9kQXt1+SiFQOJk1hGnSmvHy9mVkig3yC9VmfUJnVTNm/PcC+7u4cHVOZ+ox/8iq1EX18Qpg5gXyFflS+WQwG26JJLkJ4JbMBdDEds3zJTnB93TSzaez9h3u2gJ5dd/dCstmpKD/Bq1ohkELWyfwiOo3pnKm0OBu4fRzqFt1amGkeON5Imly3tHJyLgFA9j12GoW7s7eWJ7ja2+8ApepfrxFPoi8VP+P4y1JHegzhLycid/4WPGijS9kjW5+CjmXOoNoM74L0hLliga3Xm",
            "+K4ResFW4scBxx/eB9RBurNXHq7M/3DeoeDTPLLd/9XxTr4mQ7wo+8gmFBdmQ+jKtclg7KNS6sc4P+hdkxPS8qOvwIDeKZTLZ6SbROuQ4IbFwkfp4fKb9vWsyWKZ75SwdAwpGnaQNCr+71gzGNlQi+kcuN5XVZRbBVPDh+61WnWFluvLl6f/kibPCsLzaz7UFGcqFRlXgoGongkW8ntAnySWTHrGG4GoLq0vcjpVLJQzMGW/KbKdPr6UxNYdj3IaSAuzg8Kp/SkJySCQ1Yta0jMJWjDRWDMHnkH8Ld3IyNiUTclc7/49zRHQlZLPBwRbbu+WypFkeR8JzY3zK3wE2PwPgjxGBlCHpcn1K3JpNZQjek5qhXIZ8TnOp29Ql1ZViItGJHydxY3CzCOz9kjBjKlQ6Rtbbj2AAcAmQU+knGddz5DNfGkDf3Hmu+cppQBtK+M8GNc/Rmio0gaDs/ZuFsjpldiGBvsN42Mj7RVRQZKz+a0AeqvxK/1zGfDIRr/R3rLDul7bg+OVAZgZ4zVeSscaYrtfMvYrSUKu/ZOd1DPTgsoF9CezRizLOjw1Fe17guFKg/ZkKS2xqnYYnN3FM4ZUo5IPK6fDyIgzWmvOwQI+eqaHWUqv4ebn7FtZ8WfiXJ3DRsmQIK8F6GDv2bQ9DK+xvDPW9NM+IZY/jjOtf/Z/qyxAq+5nWkxreCHc9+1aw7Dr8Kf3x3rzdyCLS9r7keiJb5InNeb/Ppgfrn+cHkSdrRoFL51S+zJY/SI2eFUcxHaPeWKwyKA8pQiBI8tTzUILwSa4eH3/4sbhHf55NrGlSwEc/xTReiExWpepXaoIQ2ewzDVsFuhLDhcssMt0HhxGJmISV8cOzlebd/trUqV9U462nGAs6IopbdlVb8nzP+OJbniSiuRCspNA3Taeve7EAQbt9Dv7zT4hfqN5k2sHopA0UwdGAI31C/cDjP8MAdOGiG2ke6A0vnxDdqZyvv6JQXg1OsZgAZvFLA8Y",
            "v89kv2iFGHwshDxcS0v1Tmb/fUW9MgoPaVIlQwz51LPOtiaX1xTbJI/iUHZSA2IbhEKU5yZYoOhhSJ8mpnm6HwrOF6ZLPGYaWXoWkPTouUGkf4dpyzyQtHV0cfC3xe69HRdF9BnosCnTt1kY5+FtS3vf4/9MCbZDSzEAcUG8xkBL1wYicEp70eAgpsF6as2vWMXZ/DB9NKEN9Sw4cnSMoQrCQweUXaOtatFlXb4aA+ZhT1A72wNFjgE261cB8UzMaIdRuHen4aIvvhMTcJmLSeJUU0XXeBwt8bkh3aiAN+BZgwn+rgboiQSkBiXkaiBrcBnaEyTMbEYoRGQoMr2yFKnAXefAferS/vF9FfNmdAa5D2o2/QmxZZoVQG1+l/O5HwLHgGPIlzcPVkpV+CHJZz4akcVNW97fOnv29Vljc8mVOvboHaFeh27awG/Y4XEp/4QMqRuzrPiof2kIgUbhgRx5xlpkqvRs62OmbczUbrBysSuVNeL/k3FfsHJkyGUG41pLCftYps/g11rHuE085jLCeoDSbwRgktGYyJnULpKtMgz3k2BnGcuKJg3U85IZETKmis/Rwc2ok03QAN2rLXX88s9OBjyI0RUj5ID2FEi3+jIAU6+LBPi5O6U75MJ5WGLOW+5YZp+RDmMMth6/xvKsOmRZ5+V8IW3rBmiCchlV68ZYKPKDH4celm6ZL/RAjJHAihzoUI5j3tmfD+KsQ35Trz3heIvY14LSuR29QUoq9f6iwJKOvZMYK+KnqmXfTUiv75aPHFS0b+K4cIm7S1TO2wFz1jF50eCtxRpVkcX8D08x6yhbSkcI8BmGzxhFszhDqpITGHRrFceDOsjePaNc95LEkQWUIOUjaz/mNEuFfihkXoYS4Qsxz14KnmaAT8q7LhDuOU6xhM7oWJYO78qCG9mh53BZmDeNIXoC/tMZyc7M/2sVFHDmjSwleEB/HPrLSuDxCcDD1+yRZEayKRzU/r+AS0S94VByVEAJ",
            "hGtudw8JTi1nwBBnfjzIsSfQDujOuuRkvbmpcOcxrxQFYMYapuntfmQPQsZSUsGE4lOGcR3q9ia6Ib9XmZ78oI1pgbA7Jp545QziCFwuvlw+QX+Xsh6n2H+IRrexYKPWdpwCZp4spiIQguEGZftIpkocGTjyCip1pETPArH9pOBPk2s31pcU9ddPPay0w/O1jzvz8n5e1fUHxvdvRRJxiMrHYHz58TSculLERdr+WCLllfaDTlN2HCgtqp/2TcH8tuseh7YYnx11NXCIwV5V07Ie5e533s5+jDbXTFUifpGpgrXMJUG5uQo70bCtX7JcVtOGR5Ons2tEkm+Q8dShqQhRzez8p70ZTMJBUGU/fCfnexSh/iOrcW/rGe3DSY1bagp+Q+EyYuChoeBqpua5V7fDw3slyFAFOhIsIVHXuzfce/egrfRzFEx6ee7G/R2uDMrU+KHoCs6+43GvrPJxlQjqYuMTlBmMQcFCo0mRnEYUdeOK3dHdn/Ii3fTJmeFdry5q28i+e81lx7NrJrUhJrCoxqMSRijggJS7soGz6zwhajqBDe/tQR/YtBKDAjaNrDzrfDQPeezOlxN823e9O+2aK7vMCLKdDAMunMYLqHrlwE0qKeoce+jVwGLi7Mwbl+Mkf0HU6r9mr/WgPL0qblT/EcAObWZo4ZPyj6n0wASDPB+0HuNMAGlT5TDnvQgkY9B0Ih5qXsc0+V3Wj9SG363hPTM3sER5OG4g9OjuzkQ43EtDikuAEtd+d2LJVH4O8pWJ6rym5l6Y2H7r6sfCQACEX27l5EaVxer8mUJr0+VBf3Hb+2bJEs1JzCbZeidif1pmNxAnXApjNGjW/Jax7rbQJL7d02vXzHMrs2jwAVK59YoGV9wrj4/mAV5VU4bz674Exa01fOuJsrr+ccb9VuTpLgOmcYYo0HvewB06bMw2Jd62QZHOeIa4GdgpZ10xccZb0rW0sF8H7ERd7HOg4bdrk7nAFMkdK0afJ161",
            "83nZFpIoA0mYoMfdUmiacEO6q2hyMI5SZpZSav60n1YqS/r5M7ml9b8WwTKwhLcL7L5C5sQe7xZgtT+prl0lPUblQCkzCJC9JPygSVH+5V8+7CrAXW47qeh3CYjGKShuzfzK1eP8mJ463bj6f2sX0EMBz84jNIv8M4sKHwWc4a11e4akJsn1LgxtxPhTp8scW8GcRx1+hfjBKaoeCc43EZLtC/Ct8uIi3JuPqppN3Z51g00hwzJVX4LlLqRCbvECdBxixy9YyYzNsTtVTDF3wq7zMkI/BfWGt6ydwk0wRNps8S3Mq9fHqCgzM4WmbXDKKP7WJdOjRbqCuIggwlaMKfssx2vgsEDIUgasoCNyLrX6W5mfTfEPIilDdYu4651O+HbMr1XeWQNM1I5s++DvU7XlNc/BdcRe3fWQ8HpD569HgXVxZBzSzLf5GHKc8u6J2G1Fk/oT7BdTHsJRSSsFr/vt9Lvr9aYk25NVgOkFeWs2udvSzp3pqZAFFYBD9x7EGc15vyt/lcfYnho7D3IB0dxTCX16hQndmU5jwwUWaras6+morXTunscm8eHztIg2P9Ka42ID31IAZePKhO5fGT1xO5fQNHsJ6w4eEikAFfwfr8G5obhaZ+t+zv4ZbWB65jPKQn6LcEtSl6lx9TAOWPwvm1AqFFsadaQf7TlDG9te8EvelKlQhw29Mvhv1ziNvZAFsBiYApoVnrZsBHbP209R9lwLkP8ntFkIk/jv/OGvgggr7XJIb92xXvje7wWpLYnNW4DSb019lBDdlyriLkTiNFEHoU8HxH7x+gNGFHAmITNksb4h/bipF0OnFGE0xkryQhJZDcQv8l5Hi1jbbbNhgxEWLV2zZk7rVE1upQEHEPrfs4GPFBMgEQ6L4OH75kPvm7UMqrCfIrFwEGWox2U4lWxPQi5ve0h3y91gh4B2W+1whBOXVthVS7LEX4xWOpwE7xV2a4ZmMLrCObuw0R9z2p3JWq6XX32k2pNy",
            "ZcU8nxl10x35giSuCMSTOLBw1LiM6J1rgokfo6Ixmex9wyCfKWzCPOZcwtt7X83YATi/wT32b/sE9IsXQAbpMcoQVmmauc+7g+1TUNwz/Qaw7071poE4k2D8wFE9nBf4FgAi43rjhb/E+vS/H2OM5kDj8Xo+ZQt4gAI3Qgw5zchDIrhdcgy+ijln25Xdnbowhv50PSDy4GJgX6iovSYJEOYrbgL7UtR3gGF3tZyTlgv8ZIXFptk2Fq4dA0LDZvY//6Nu+YgrEqifXcZBlyXQpahtYxg0Pvz13GwiMM9HySnt1Iskybms8gvwKLHDVvYjO9gMydnXJgIDNRZrN2xsTZTi7/L9YH+JLTvb/N8vhcBJXI2Klh4okoccSrgGCfH9SQBzTS8tVkL/wWOV8pVpZnmeynM/4A3UNa3bwX/m5NU0F0maxbd1hR2PWcpHAGrkp4wVqH0IybjMnLHp1Q3bxCajhK0lG7GQlc5d3QVnyWJ46fHhjCNvUnR1f+eGg4n2XpAQQ48BCoc1X++HsHwb3pSwH/P2kCgx7k48Bq9fniBqTwVWfhTa1xnJKC9e8r1rZyU/fFElXoGHf8ShJIuaqX5oc2aqWnn4Ltfw+27XykwqsbR3FbC7bMcJJ3W2v0NQ4+FTZEH3hn28mLAw0xwbJ4LegEEHMpT5DPDTkFiOwcM2sGI+gq9A6KfT7Sql/mzTBeeuAA/JmxUM1fmfOjKUaFOUoxj1608J6j6K8E4BE+n8n17m2D09lO6UhLr5aJ6PLXJI/iJUPHZqd+f9T5KVJaBfClyy/5Z6Ywq1EPvVP7QGbACtOem2tRstpRIpachPxY3933s2DVkGHGakAioztzH+STKGZ+l1Theju+mGtJmpmQgDnssioYjvU2qVxi9PBUscP+ZzlJmqgvbZcVv58NJTqyXX4joJbTWyCU9WeT+K4aQSCqD+AYkThc+7mFYyt69rovUYjz3z8rPLVSjt//l2T1rVRMKKJ8kJYRRU",
            "6XGO545tiY1SuzX8Wp9hIhAH6P5/HLgwuyOn3IvZXf+ISrZbRDkoLCUX5ckKlkhl9Pp0U+fc2Lz0H/GXfeVNAbr2FwJZwvsHMe/ErxMMi6c/mE9kTmvuySqHXclOj2E/5iuKRm2fuBGyBvVWpUmbCCBtvFDbZFxx58l1WCtjG2cKxnxSc/J65U9pImTdcSNHd6MZOUzm0kwycsDwgj+KfIzUufldOII1CHYskYKden4VK0EM81QBGrhvX6znReMZsX8eeyMYsEsANNcuXH6rn//EkdNz70ef63DbFb520K60TM1IYNYxy/4B9yMLtiu/nSTw7Sax6lGaXqaPfp4FCMq1PKAVAU2lkjb117riHPUevsdJMr6rrOzfRQDwCRL4a4y/MFWAK9+3pOEVHF2XRnCIIbxY1C4WKg7IRYp2A5x+tH/10ab96OHDcP8LNhs9CuWzMTefkVQfS2dTpT4obfZfh6H6ygYo1yKwAhuWXpBbeAWld/XMSJ7WCjVx1fjrZE2kWcn01qnrgGmFF7kMiTxxliClSxGhmEYq3fUoqhTJvnnr4f5r4jluxDZ2QSeEiJ5ooX8skgvI0bEHP+1JIlNqPdUh95htptnAdwLt1QbNb5E8/Fj+PJGVTjO+Q5pYHXzQwXnEWKfZ6Y9B6vT3gc3vr8h/VSxpHKHzRgDJ2pbx/WMvsVX3k/YXhKpLQ3LRrYLXqyyYi+0LKQitZqjKGsYVcChUeMb06iFV2/8+rSbkYAQ5BowJciZVLvxURLaYE95UIbe6LKGk+yFbHI8at9y9SsQXPCNQeHTkAFOzVTrFYL/krptR+0j3UWxC7mWki8ZOKHI3f91frq+huz80sDkUh8BnpenP6ix+zaKcQWrSGC9p+HIJAuarlOBOKU/N7ztr7DZhr3JKAuyj7XdBzg7xlfoAkln7LAZmsMF3KOXclKVFYoC1xi6U6uFY22ZJxhOJeVF+XcJcTdsyZIQlzOU0Hc0C8UoqdoHBhxMc",
            "x+Mz+JD/g/ekkgbKOdngFuNjTrcqyIEyyyV7Rr1LEENUMi2DgJEPOLCRb4mTx7ncFeiYZ8QaQeqVxcY2emPNEUvcRmd4qYp1IL2D+nozcQ3BTLKKAs7ZSqt0Ps5k/LCk5b7n/v+CmwBq9tiqCdyQlnFCrhslkWAOVjkXU0RKaoNY2b25MVuFeo4g8A8p5C/uHDqpE67jIa1O3fpKpgS5Rui82ZWjTheotOiaLOlENKeJRi26cdqdIBo3wX68RqDIZGSrpFMaMRkBbCAJ08EwsSNLHTv9qECKPLVCmTRjpGbsVUDoaOzDUkertyDLTeE9+7g0VT7jFFxfhk920o24fosVUeiiJm8gTLZkbB8vkhj4TiT1nllKLGV07lAhMnUPBdC4MyOOzvOL7k959vS8q0x8RMJecI52vRZ+BIb3tTkymYZeLhGhkdm7FVGU574QVHz0EBhrWJ7nzlh1HFollr9tTa/cG0hWWVmtkqkhPycG3AlCYoTgyqjPVcwTRFwFFlxAyzjvG3SVTnC9Q8zOurdbp3WE8iJwICg+l8a67WLA7eF5RqawfL8y1md5dvyiomJ7yyHrKJOFgGa5WhOxTihSy4idniplKFjyA2ya6K/ZMqISR7jIiufJ1vzJWeM5j1U2HP8SdhFIcMmZBt6UV3GWaaWQWfDmG6A2IVW2khjLAbFYvnxoCOaomBq5FeDycJibKMwlXPM/fI8evKaILZN2oLsC8Ci9r/wZVbHn8ZUVUN3jXYbEWuh2WvVMpKI64X0rTQCBY1gqGAK4hu7Bj31WfQ+TLc4FKT0yqlPVsbu6dIpkWxo2Warc4S9QcuTRRdVePkPyFxnPAROVqACY/tnxitaONbe2B62f6VCD3tAkpTS5SCHuzi6GG6gSIORcrUU+xG046iMjyun3uv9tv+Bx/oIfRSW4DmuY+WEzvpm/jYWUfllvVopgIvEXdp/2kGVG11q8bdx4iSq2thEw5LWhpJ/85oqaIe6MFhLl",
            "guobYXCN7MithKhzLnOv06iHuR9RfE2AUBlXSQ1KYGWG2IK+j6zPz4p/OqQu/5U0jZ40Uv5bjUMWyzR0OljtIiHC8w84zoHw1mfqcqJb/6ZLJEvH1KMe80pdH/C0+3OKEKffPtmk4cVJgmiXjH6vBO0MwJ1Um8mLWhzPL7DFjHp5pMJUGmNu/HZ8UhiDD3rkxyVBuesZZSDEFpzg8sj0db1r6xrlTFOuDIRUAv9iV0Scca3XvneY+ZDVrWQ67jEEl0zruCrxUpMGwfZO9yU/VxMwpQVVWVCr6AP7NfKUd/hWDcSbRLKfpH4EtZKnQvn3zQUrBYEwGDXbsVFq5V79d5eX9kfvpGZZPOOPzjZ6YulUfXR8SpU5nAgOJ1a1j8oU0Oif1qTN9/OkFCAbjH/7AbG0fiVlDTpfPBPO/+zZJV8bMjZBBrl9JKFFoexX+mguRcLaRx0KgfQRtVF9U1T0WxiF1i3qZ/TrrdDrjEXe7t8bDL33JC0LtS7bctsT9xeT+SezvIr/QkXckIp5jYqvnhat+O83tI+IqO3ASyo+dHXzs/bp89Ohj28bbVauwgF01IV0WszMFzJU/Qieh+5C80/eRnQQPuyLFFDSlFKC4EAX6Zcd92iWP+3wxHPTZW950jpwXX47RiVgOTDeU+lmaEGs/069N3zntqDtkxxys3VYvkJ2LIHSTa5WzFrwgc+jM97GQwvhUFbTvsGzZoTscO8x2QWm9makhoFN9PhdG+BBkq1TmUbxALZfOXL8QQl5mL7SO/lP3B5T1EOXQu9es33LegxVAuOArG1/bEruO+p8A9IBuJuwJvOwXib/L7lFuFDE/JHvqryomkWqsUcOawOGE+p4SQNVaG0OQMI3+s8gzV9JDNbQGku993JAhBqQyCppK37uHTzMbUWk9GMC3Gp3EjFaQ2eRwmqafhhkEIfgGoyI789wRnJSH9qndABE3M/xC2RuTCKseuMmO26JJjxvzFf6nvXq8xNpZsDF",
            "snuMol6yf5xUKsOHiG1jxLk+zplZro7OkLB4CJZ5oVzcQB3uni7rz1GIH+XbwLF3z3oA1CC1FnC0CuWsVLJ+JVrs65DFlz+U3Wa7NvD+ojPqBMNiBZIux0GRRbm8ZUbESolnLgcY7i/yv7CvTJLn1TfsP9qMdsoDSgIZqP1DAw0tb67mNfDRxN354GhdvYGl1y9fGxFLavEb/k6s5va87zoU7vzwyOgEc93ybK+LyE/jzdIE/KZeTQLhijposTuAOCaZoAT3ZLKxEPXuuio1sngCgvmeKAPCoU18YOz+eCFOCfeVKcOHDjck4p6llsKgFocdJniZ9jJ8PLxa1j3DqX98/87WPd+JGDJbOZxcZaRzpMuoJ9qQHfZ9YHA2sTlGx2G4AB6mB3QuyVVVOVrdx0EQr98kGWUjtXC7bQlQENU8kXGL4iXohUWiz6t7LefvzXRvjBsZ47YzlmZhkDL0wxBWkwGmM6pD/aH6u4ynZIezJWybtjr0ITdPauQb8qKbUpW9NMY1kaKRE48JTmUZ0b2fkyqdoI02+L9XBExHzG40XGUT3vO9eCoh8Gbqad37Rb3ZqR8PFLsq+xa7ndbauwHYoBfjQ282xwD6NRqqckq3YbLi4Kl+xwUHEciiRwHm9UU8+2AUnSrdD/027FILMxcjUiegdHqr5QgVKprtsXIb4N+8J4pig537qwzLjD7SXLsHIbZY2AedtPlE+ROiVwWavrbJehx31ojhycTcj/BleSgS0dVa1DfuIb8crw1kfO0OhhJSrTSlXlLSN550GwX+J1eXGvEOrfeUajrnnW/oJH/mzbN5Mq0SVR1troqamdsWGX63ySbDblLTfprb26Hdb2RAjt4vHnm0pt+TlDaCdqj8evEl4MH6v9VOInluL2x711Q06SCCCtqJ9A2OTpk6obnOzVLcjrtpZqncc3sWtm7ix8EUjAaaZGLzy1kYLDswQsKiDQ0uGyonkvEHXp1CCuHFA/+jcnvdxTwo",
            "WWUsmmgb08Zz13CyzCLhzfw3IpEjBUsJRCcIXmV5zHkzm99ehj/rU/RmQXue9Ih0szMetCLRuyBb8DvE+0gWZqP7whQN9rLo35dQ26BAyVVi7LT0X5pUkAJ9L/PN/OgKSOfYFz6Y7PHgInZLDKpr9M6stcFngAjW4pDKm1d7E187ea+gqNKv510I8MskQvYSjF1lYUReCRVNuhlSc0XlIuydbcKqMg7IZqTCfnrLYSPTG0iLudoEkGkXLdNpkrnVnjaMEeATZGPXMkmKKmEFrm5v7fQ2SMNtuAbXGHsUUvtz/K13FUf0wnQWuKjAPL/PXvmVdk7eHp6Zni3tTgA7Wmt49juJhSjtOCbcwloFgMOuLK5vYB6IRp75ktvTLA9FAfmkFMujxS38SeAqUVfM79KHy2CTum4CnP0pE1nhWAP09bZJmIGCYDSz1mRVr5mRz0GCfQfngqcApjW22eeXwYZM9f0Pav1WrOSxr/3Ly84jjYItNhbqVS3K4Se7FRLjWWzqMAJiBL6C7pIUFUtzjx4RuLgrnuC6vDxsj0IF8q0OpJ4oRa5f0gbp+NuZIXzeZVGDbDu4r+oX/bZ41HVrkCnGM32Rw9KQhEo4lLJBpmhEGuC4S+YTyZs6kpOs+bNPSs6FUYhZTyayItUIqaw0JidCmc7nsB5/DqkM0yNE+PwygTA3k0Bax5PrzraQE4XabUJrlIaqvlVwCSyBZQq66mf9upHcbyRrtgu6OKC4TY69yH+V9wmQniV7RTVg3dvCGdig38GA9nuGbzXlfge2JmouWuSC7YVucDiB70U2EjhKkaZRRqCVmBz4H8BgisB644Uf9HsH6+USCBYWeXgT782mv5x1LeRwGhcsYO/kpzbnFP3GatmGZP0GWO08v4YA+kkZWyKJwQ0pLdpNlj/52CTPiuaWirAYju8H5AAV9GsJBlYjL2SuS7CJgRJQLYmtCsFUR5PFN223qpcsIfit8SlsFuQFLz0UIUJjNQsk",
            "kNoZ8gHaTfG4bLfu27eTwZVGolLHhtSTnOOyCFeRa5kdjz10w7ItWsLj895VSvjW1pqrIkuUfKYHF8R6/kbwve+nKQXMBL6c1XnPr9mHNgVER6cem0xwdw/a35YUb8ot8PfkwQ8IFCAtUZP4dZ+lZJek9MKNpvSxTqSiXy3BoDC6yYlUQwTbtMdAeyXsvrakPO1y4E+81QZL7INVz3tAYE5ta/s0ptOBGXoFvJhqdGiIyNFIidbU1Pyl5qWYvQJe3U3C7VlCja6PgG+0+DNkxboPqid7NLNjiaVrp902pgQ8JbjREjC0UYHF/JjdabTz3cCKp1BX8s2Gbk/NUwU4aOFkdDaRxURA760j1zhcY5AXc2JRdZyAtsuMS+otb1IgYqbM+trqEwVMvvq5uvpcpXA9NYLp/bVIEOaYAJBjce2tmEgz8Jim5pc0y7fj4qaA5xMv7nRqieRC1fLaj7OFVuM="
            },
            {
            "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"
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
