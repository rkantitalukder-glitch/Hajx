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
