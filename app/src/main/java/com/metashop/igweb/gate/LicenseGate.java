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
            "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",
            "9AdKl6v23Fsf4IOU+czeWXIPk8M="
            },
            {
            "YsWZw6L4C1bh4tHNREW7IGuwfmTCBWhyVrPuIm+L9S9VXFbQBuvMEA9pC4XLJjq6EHsDawMcM8tvnAUc1ukdikDy2WHMSYCPQXVWZl93X4Z2PWXZG5NNFdFSqurHVCvIArFtyP++Qty0Efv8bQOaPyQyZAq0VWLEQUjMtdksQfx7ekjzUM56P68huZHeBaiXb5GyM0HjeoWoMlwyKp1s30wvWTeKsVsSsAmvtHePZHWAhjKY+cq7Ohfn1GcnsgLAktZajkZeNdvzbQWSZu1GGURnYh52EMhhxCM/s7a0sWwPiO2s5wCV6af716ekGvJ2JZp+61ARZyqQZ00IUBGcL2F601HASJSQEIWtbUzs/HXvHBeURjJEBPEM6pRe9h2ulPWlecc5C+2I38WMLVbO9a8p9elt991uuQyzMCREshy0joQIPhH4+HyyQmQq2uKjszCxHLGGAasSGqzMPUMp2fbMg8stA/u1/G20muefKs+Nt3eOhPxudA0DnHtSFvecX/xsSYNwBVQlxPoGEABr6NhOjsf2xZrdEGgNvVQlcrLJOW9+C+zid8C9UpqjgO9utYs4eOTeClBYQYI6S+51UXzM2vyCe/+fLzl1reUNN4ycYzm5xNPCQccoyYSElCksfScwbJ41FiphozBTeF3sQT9K3Hzm6jik6yngZgi0mBembR596WxlKtLgYocVR7gjRE/hk7OoCCuNPQxmV8yCMHAOTdfi5qYaDhkjk4MzwecZFueJDRCd5uIb4aEqkvmavmW/Gi0vP3TlSs3Ma7qnsJIbx8Z1tLOuyYW2jwtSbjnyap7qL7/fxYOvyZHOXqou2RmrU7sZA38Zw+q4CQ+SEGYI6dKyt3n6TRdBA5djKmS03YqvnoqAyy94QMpZLWtHZBiS7nXJI8Wgybm+kA922pHlCAYililWgYT1v7gsvB2PKu/zLUnJLP7j5RtktfX+69K2oXGT+88TpZKbbMM1VKsY48iuu2EBWGbrZaqK7c/zzd2CXDTFflw5DNhPFgN6",
            "KWHKtfcNKAMTl0c+M/oSNYq3oRmmuZgTcqcIsosS94Q2cR7cq3uZV30O10ho8jKDlAsgWl3Kksl80zIhs3u/rB6R7Pu16ZesSBX/Gsukw8SJR42Wa4fuYuKYLM2vvypu7hPDEaA0KW4BJNQFZ8pC7UYSgvUzYcr6mlR2XJ0mgKb4bN74T9w5UZ5zpFpb4M5ZJHPmvrvVogCoti3/rcZt2bwOZdpQiGAW6TRLkdHgx+2dKiPHG63j8GJEER1thX/EaLczzcz169GC0ajZpxwh8iIPjLVI0b/CkhcgIcpEZZ7qXanM9Y1eaSJvgxlfHKoEmGmqJ/0kOJEuySM1CKtg/YnBY5hEI53sI2i1q3TA4V5bGM+JWeKmDDC0AQpzN02faz9sOOuUj6uD37RGgHHCOspUO6ldJZ/jAdBn2mZGhOfLbybKw+kFCSlHLmhut6zlA158eA7+2eLzEUtEtF9uxJHG/458/KKsGPwbP0eJPYaXxIdJUdC8HdU+DRTySX7FgEkuPl8A5vEYvikbuEdbEX2pd7KtRXDx27cE3AlE8OGTtom9Loix4HQc2Vi71AWIoyaZ0tt1NSgZeSXtR/8MbN8yNHn233zLi5RhWTyrer919lgEIuZ5QQaRWM54ZjpRBLs1NOHVeT1AsUkzk1QZNwiCy9iIkQDKhprJChcFZTFPdV6b6o12q/k4BHThGOTXRbzhVtZ/A2aLjXmIQ9J8yvZ59c+wd+cNiNpHk58Q5I2z5pU6bHd6hBo5WAlWCuFbmCfI1YM4hu3TfO+b8hYUtDgkxmcOXIdv61Nh5mL7uiPMKO5ZpDOMwLJPa2QnKFlkjD9EfB2XScw7DMRGKFBgBkIScYwSIghoQ8TzKPLOW6ckHSma4GGV6sOUtNRR2VtAYxZHQsIoPAy9D4arp6vm8ApkuWMz6qtxwPEFTYeEY3xkF/x+d0o1UjfDc3bimYYkZ/p4q5jJI/qDheq/3rnqM5zGY1vL9hKlFfs2Q4Ct9LQWZkKSGK62/Ki+mBxQ0I7l",
            "OnUfleQlkQEZFjOBh9nJu49I5aVB/ElXNhS/PnYPxeqTn2FJ9v5O/+APKdyQepdGMyhx+9R2hdKh1G27NfL80uBu9hDc7QtfF3dfBouJXA3DQgKWl+H7LfrvHZRZn5vdwoRmKBGgoOmS7X/RLiUN6SAY2tEwX5+3AZyRcWF1aqdkgd+kYQHypgj4HJzCYwM3YsVg6b3wOFWJsmRuT3++nUNWyxgH50oJyKvOkhaK/N4rINnmjzwuPLZEtmLjrFMoG7R6r55hhJAE3hrvE5kheY41XZ3nRX0bXl4pgdG07N8qgws9naSkyKZvgKASu1WBigyxzSo86zybZ08rE7P/RuKBPkRdYoJxV80aoCq9NFYii7KWAQnknSUqlWwRdqfvhjuNjCQvV5NI7Llx2lhgJpGZcIAZ9hRYE86xBHDruWhJ156EBW9+dlctA3LARFDARfuoZH61v5gqENPZadiucAJaWflBPUEz3Xw6OdWsNleX4gZvNAYmRTi4c8noKdVTBZ97+X9987NnvlnwDSZDRUPK5U4M/dAQtEoHQwYcgQ3elMow6CnCv30MAVwAOfF9qN6LMYW5Rv5/fBDBIMbcFH7d/Y+fRB7HEbZxHVkQ4GYaKeCXXPf6+kKM446vKw=="
            },
            {
            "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"
            },
            {
            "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"
            },
            {
            "YsWZw6L4C1bh4vEF4kCjKHHIfj63Eq4nQ+VAgpUzxfTNwwRurj4TkNtXH9xDS1v1N9Vu/ZmxNFTa8W7PZQA5997mJ8t04SIKd1FasAS+EEpWbqDfhfhJfQj9H2dZ1ZisH4E67Pq4X/QA0Zouzb6xdApZu8KMXV47EKitDYNbw0fEGjUpAFYu1i+dMG+zty5ow50LBMIo3hDGsKwN7HRiqOpkRLg4slAnxO+pmjoIau/N4jwQx+9M2narHs1qxyGRFUDWi19Iue5k7gfZs1ytA23vgN+55z2XYtXxuj7RFp4S34eZUnplh3LyZ5SQWEAeEEIaRNxOhceWwd0zTNShdGvA0JbQidVfXrnBRLtcMvgHBpmFgnbCLcTcPAgjc7By5D0kBjYKPytyy93W7KMIiwtATeMdiRmQ6DTkulOxO+cs9TF9whhj7kkT/lbwzHmUtOdOFoXXYepxdamK6xOf1xwKrAdyPM8pHB00wCfyuhp9Tg=="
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
