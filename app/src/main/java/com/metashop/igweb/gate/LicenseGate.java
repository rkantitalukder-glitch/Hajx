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
            },
            {
            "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",
            },
            {
            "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",
            },
            {
            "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",
            },
            {
            "YsWZw6L4C1bh4vEF4kCjKHHIfj63Eq4nQ+VAgpUzxfTNwwRurj4TkNtXH9xDS1v1N9Vu/ZmxNFTa8W7PZQA5997mJ8t04SIKd1FasAS+EEpWbqDfhfhJfQj9H2dZ1ZisH4E67Pq4X/QA0Zouzb6xdApZu8KMXV47EKitDYNbw0fEGjUpAFYu1i+dMG+zty5ow50LBMIo3hDGsKwN7HRiqOpkRLg4slAnxO+pmjoIau/N4jwQx+9M2narHs1qxyGRFUDWi19Iue5k7gfZs1ytA23vgN+55z2XYtXxuj7RFp4S34eZUnplh3LyZ5SQWEAeEEIaRNxOhceWwd0zTNShdGvA0JbQidVfXrnBRLtcMvgHBpmFgnbCLcTcPAgjc7By5D0kBjYKPytyy93W7KMIiwtATeMdiRmQ6DTkulOxO+cs9TF9whhj7kkT/lbwzHmUtOdOFoXXYepxdamK6xOf1xwKrAdyPM8pHB00wCfyuhp9Tg==",
            },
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
