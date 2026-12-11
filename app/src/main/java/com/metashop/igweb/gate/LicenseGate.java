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
            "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"
            },
            {
            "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"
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
