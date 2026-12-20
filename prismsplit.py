#!/usr/bin/env python3
"""A glass prism on a concrete bench splitting a white beam into a ray-traced rainbow, in the terminal
(truecolor half blocks, no dependencies).

Run:       python3 prismsplit.py [--spread 1-10] [--reduced-motion]
Snapshot:  python3 prismsplit.py --at 3 [--seed N] [same options]   (one plain-text frame)
Checks:    python3 prismsplit.py --selftest | --dump FRAMES

Keys:  Left/Right turn the prism · Up/Down aim the light · +/- spread · M reduced motion · Space pause · Q/Esc quit
Mouse: move to aim the light, drag to turn the prism (the page's pointer handlers).

The PAGE section below is a line-for-line port of the three.js page (ThreeJS/ThreeJSPrismSplit/index.html): the
optics block (cross2 .. tileRepeat), resize(), the pointer and Spread handlers, putSeg(), putGlow(), lightUp() and the
animation loop, plus the three.js r170 methods they call (Quaternion.setFromAxisAngle, Matrix4.compose, Matrix4.lookAt,
Quaternion.setFromRotationMatrix). checks/js-twin.mjs runs the page's own code next to --dump and compares every value.
"""
import argparse
import base64
import json
import math
import os
import re
import select
import shutil
import signal
import struct
import sys
import time
import zlib
from decimal import ROUND_HALF_UP, Decimal
from itertools import repeat
from operator import add, mul

try:
    import termios
    import tty
except ImportError:  # non-POSIX: run without keyboard or mouse controls
    termios = tty = None

M32 = 0xFFFFFFFF
SEED = 20261220
CONTROL = False      # --selftest-control: Snell's law with the indices swapped, so the self-checks must fail


def imul(a, b):
    """Math.imul on uint32 inputs, returned as uint32 (the same low 32 bits)."""
    return (a * b) & M32


def mulberry32(seed):
    """The seeded random the twin check installs as the page's Math.random; it also writes the input script."""
    a = seed & M32

    def rng():
        nonlocal a
        a = (a + 0x6D2B79F5) & M32
        t = a
        t = imul(t ^ (t >> 15), t | 1)
        t = (t ^ (t + imul(t ^ (t >> 7), t | 61))) & M32
        return ((t ^ (t >> 14)) & M32) / 4294967296
    return rng


# ================================ PAGE (port of index.html) ================================
# Numbers are read off the page; the line numbers are index.html's. The optics need no pinned maths: nothing here is
# chaotic (no contacts, no feedback between frames except the eased angle and aim), so a last-bit difference between
# CPython's libm and V8 stays a last-bit difference. The twin check measures that: max relative difference ~1e-15.

DEG2RAD = math.pi / 180                      # THREE.MathUtils.DEG2RAD
RAD2DEG = 180 / math.pi                      # THREE.MathUtils.RAD2DEG
CAM_Z = 12                                   # l.223
FOV = 32                                     # l.224  PerspectiveCamera(32, 1, 0.1, 80)
BENCH_TILE = 8                               # l.230
RAYS = 40                                    # l.282
MAX_SEGS = 1 + RAYS * 6                      # l.330
SPREAD_MIN, SPREAD_MAX, SPREAD_STEP, SPREAD_DEFAULT = 1, 10, 0.5, 4   # l.69  <input type="range" min max step value>
ENV_ROTATION_X = math.pi / 2                 # l.203  scene.environmentRotation.x
ENV_INTENSITY = 0.06                         # l.204  scene.environmentIntensity
BG_COLOR = 0x030306                          # l.194  scene.background


def js_round(x):
    """Math.round: the nearest integer, halves toward +infinity."""
    r = math.floor(x)
    return r + 1 if x - r >= 0.5 else r


def to_fixed(x, digits):
    """Number.prototype.toFixed: exact decimal value of the double, halves away from zero."""
    q = Decimal(1).scaleb(-digits)
    s = format(Decimal(x).quantize(q, rounding=ROUND_HALF_UP), "f")
    return s


def clamp(value, lo, hi):
    """THREE.MathUtils.clamp."""
    return max(lo, min(hi, value))


def deg_to_rad(degrees):
    return degrees * DEG2RAD


def rad_to_deg(radians):
    return radians * RAD2DEG


# ---------- optics:start .. optics:end (l.88-178) ----------
def cross2(a, b):
    return a["x"] * b["y"] - a["y"] * b["x"]


def dot2(a, b):
    return a["x"] * b["x"] + a["y"] * b["y"]


def add2(a, b, s=1):
    return {"x": a["x"] + b["x"] * s, "y": a["y"] + b["y"] * s}


def norm2(a):
    ln = math.hypot(a["x"], a["y"]) or 1
    return {"x": a["x"] / ln, "y": a["y"] / ln}


def prism_verts(c, s, angle):
    """Equilateral triangle, counter-clockwise, centred on c, side s, turned by angle (radians)."""
    r = s / math.sqrt(3)
    out = []
    for k in (0, 1, 2):
        a = angle + math.pi / 2 + k * (2 * math.pi / 3)
        out.append({"x": c["x"] + math.cos(a) * r, "y": c["y"] + math.sin(a) * r})
    return out


def hit_edges(o, d, v):
    """Nearest edge hit of a ray (o, d) against the triangle; edge i runs from v[i] to v[i+1]."""
    best = None
    for i in range(3):
        a = v[i]
        e = {"x": v[(i + 1) % 3]["x"] - a["x"], "y": v[(i + 1) % 3]["y"] - a["y"]}
        den = cross2(d, e)
        if abs(den) < 1e-12:
            continue
        ao = {"x": a["x"] - o["x"], "y": a["y"] - o["y"]}
        t = cross2(ao, e) / den
        u = cross2(ao, d) / den
        if t > 1e-6 and u >= 0 and u <= 1 and (not best or t < best["t"]):
            best = {"t": t, "i": i}
    return best


def outward_normal(v, i):
    a, b = v[i], v[(i + 1) % 3]
    return norm2({"x": b["y"] - a["y"], "y": -(b["x"] - a["x"])})   # CCW polygon: right-hand normal points out


def refract(d, n, n1, n2):
    """Snell's law. Returns the new direction, or None on total internal reflection."""
    if CONTROL:
        n1, n2 = n2, n1
    nn = n if dot2(d, n) < 0 else {"x": -n["x"], "y": -n["y"]}
    eta = n1 / n2
    cosi = -dot2(nn, d)
    k = 1 - eta * eta * (1 - cosi * cosi)
    if k < 0:
        return None
    return norm2(add2({"x": d["x"] * eta, "y": d["y"] * eta}, nn, eta * cosi - math.sqrt(k)))


def reflect(d, n):
    return add2(d, n, -2 * dot2(d, n))


def ior_for(nm, spread):
    """Cauchy's equation for crown glass; spread exaggerates dispersion so the fan is wide enough to see."""
    return 1.5 + (0.0042 * spread) / math.pow(nm / 1000, 2)


def to_box(o, d, box):
    """Distance along (o, d) to the edge of a box."""
    tx = (box["x1"] - o["x"]) / d["x"] if d["x"] > 0 else (box["x0"] - o["x"]) / d["x"] if d["x"] < 0 else math.inf
    ty = (box["y1"] - o["y"]) / d["y"] if d["y"] > 0 else (box["y0"] - o["y"]) / d["y"] if d["y"] < 0 else math.inf
    return max(0, min(tx, ty))


def trace(src, direction, v, n, box):
    """Trace one wavelength: into the prism, bounce inside on total internal reflection, out to the box edge."""
    segs = []
    h = hit_edges(src, direction, v)
    if not h:
        return {"miss": True, "segs": [[src, add2(src, direction, to_box(src, direction, box))]]}
    o = add2(src, direction, h["t"])
    entry = o
    d = refract(direction, outward_normal(v, h["i"]), 1, n)
    if not d:
        return {"miss": True, "segs": []}
    for _bounce in range(4):
        hi = hit_edges(o, d, v)
        if not hi:
            break
        p = add2(o, d, hi["t"])
        segs.append([o, p])
        nrm = outward_normal(v, hi["i"])
        out = refract(d, nrm, n, 1)
        o = p
        if out:
            segs.append([p, add2(p, out, to_box(p, out, box))])
            return {"entry": entry, "segs": segs, "exitDir": out}
        d = reflect(d, nrm)
    return {"entry": entry, "segs": segs, "exitDir": None}


def wavelength_rgb(nm):
    """Visible wavelength to linear-ish RGB (after Dan Bruton), with intensity falling off at both ends."""
    r = g = b = 0
    if nm < 440:
        r = -(nm - 440) / 60
        b = 1
    elif nm < 490:
        g = (nm - 440) / 50
        b = 1
    elif nm < 510:
        g = 1
        b = -(nm - 510) / 20
    elif nm < 580:
        r = (nm - 510) / 70
        g = 1
    elif nm < 645:
        r = 1
        g = -(nm - 645) / 65
    else:
        r = 1
    f = 0.3 + 0.7 * (nm - 380) / 40 if nm < 420 else 0.3 + 0.7 * (780 - nm) / 80 if nm > 700 else 1
    return [r * f, g * f, b * f]


def bench_z(side):
    """The prism stands on the bench: its back face (half the extrude depth plus the bevel) touches the concrete."""
    return -(side * 0.45 + side * 0.02) - 0.005


def tile_repeat(w, h, tile):
    """Repeat a square photo of tile units over a w x h plane centred on the origin (texture coord = world / tile + 0.5)."""
    rx, ry = w / tile, h / tile
    return {"rx": rx, "ry": ry, "ox": 0.5 - rx / 2, "oy": 0.5 - ry / 2}
# ---------- optics:end ----------


# l.401-404: the 40 wavelengths, their colours, and the colour sum used to normalise the white back.
WAVES = [400 + (300 * i) / (RAYS - 1) for i in range(RAYS)]
WAVE_RGB = [wavelength_rgb(w) for w in WAVES]
RGB_SUM = [0, 0, 0]
for _c in WAVE_RGB:                                   # reduce((s, c) => [s[0] + c[0], ...]), in order: no sum()
    RGB_SUM = [RGB_SUM[0] + _c[0], RGB_SUM[1] + _c[1], RGB_SUM[2] + _c[2]]


# ---------- three.js r170 methods the page calls each frame ----------
def quat_from_axis_angle(ax, ay, az, angle):
    """Quaternion.setFromAxisAngle: (x, y, z, w)."""
    half = angle / 2
    s = math.sin(half)
    return (ax * s, ay * s, az * s, math.cos(half))


def compose(px, py, pz, q, sx, sy, sz):
    """Matrix4.compose(position, quaternion, scale): the 16 column-major elements."""
    x, y, z, w = q
    x2, y2, z2 = x + x, y + y, z + z
    xx, xy, xz = x * x2, x * y2, x * z2
    yy, yz, zz = y * y2, y * z2, z * z2
    wx, wy, wz = w * x2, w * y2, w * z2
    return [(1 - (yy + zz)) * sx, (xy + wz) * sx, (xz - wy) * sx, 0,
            (xy - wz) * sy, (1 - (xx + zz)) * sy, (yz + wx) * sy, 0,
            (xz + wy) * sz, (yz - wx) * sz, (1 - (xx + yy)) * sz, 0,
            px, py, pz, 1]


def _v3_normalize(x, y, z):
    """Vector3.normalize: divideScalar(length || 1), which multiplies by 1 / length."""
    ln = math.sqrt(x * x + y * y + z * z) or 1
    s = 1 / ln
    return x * s, y * s, z * s


def look_at_quaternion(ex, ey, ez, tx, ty, tz):
    """Object3D.lookAt for a camera (up = 0, 1, 0): Matrix4.lookAt(eye, target, up), then
    Quaternion.setFromRotationMatrix. Returns the quaternion (x, y, z, w)."""
    zx, zy, zz = ex - tx, ey - ty, ez - tz
    if zx * zx + zy * zy + zz * zz == 0:
        zz = 1
    zx, zy, zz = _v3_normalize(zx, zy, zz)
    ux, uy, uz = 0, 1, 0
    xx, xy, xz = uy * zz - uz * zy, uz * zx - ux * zz, ux * zy - uy * zx
    if xx * xx + xy * xy + xz * xz == 0:            # up and z parallel (the page's camera never gets here)
        zz += 0.0001
        zx, zy, zz = _v3_normalize(zx, zy, zz)
        xx, xy, xz = uy * zz - uz * zy, uz * zx - ux * zz, ux * zy - uy * zx
    xx, xy, xz = _v3_normalize(xx, xy, xz)
    yx, yy, yz = zy * xz - zz * xy, zz * xx - zx * xz, zx * xy - zy * xx
    m11, m12, m13 = xx, yx, zx
    m21, m22, m23 = xy, yy, zy
    m31, m32, m33 = xz, yz, zz
    trace_ = m11 + m22 + m33
    if trace_ > 0:
        s = 0.5 / math.sqrt(trace_ + 1.0)
        return ((m32 - m23) * s, (m13 - m31) * s, (m21 - m12) * s, 0.25 / s)
    if m11 > m22 and m11 > m33:
        s = 2.0 * math.sqrt(1.0 + m11 - m22 - m33)
        return (0.25 * s, (m12 + m21) / s, (m13 + m31) / s, (m32 - m23) / s)
    if m22 > m33:
        s = 2.0 * math.sqrt(1.0 + m22 - m11 - m33)
        return ((m12 + m21) / s, 0.25 * s, (m23 + m32) / s, (m13 - m31) / s)
    s = 2.0 * math.sqrt(1.0 + m33 - m11 - m22)
    return ((m13 + m31) / s, (m23 + m32) / s, 0.25 * s, (m21 - m12) / s)


class Page:
    """The page's module state and its functions, in the page's order of calls. The window is w x h pixels."""

    def __init__(self, w, h, still=False):
        self.inner_w, self.inner_h = w, h
        self.still = still                                   # reduceMotion.matches (l.191)
        self.cam_aspect = 1
        self.cam_pos = [0, 0, CAM_Z]                         # l.225
        self.cam_quat = (0, 0, 0, 1)
        self.view = {"w": 1, "h": 1}                         # l.426
        self.side, self.beam_w = 1, 0.05                     # l.427
        self.box = {"x0": 0, "x1": 0, "y0": 0, "y1": 0}      # l.428
        self.bench_z, self.bench_scale, self.rep, self.wash_z = 0, (1, 1, 1), tile_repeat(1, 1, BENCH_TILE), 0
        self.prism_side = None
        self.resize(w, h)                                    # l.454
        self.aim_y, self.aim_target = 0, 0                   # l.457
        self.angle, self.angle_target = 0, 0                 # l.458
        self.dragging, self.last_x, self.last_touch = False, 0, -1e9   # l.459
        self.spread = SPREAD_DEFAULT                         # l.487  Number(spreadInput.value)
        self.segs, self.glows = [], []                       # beams / glows instance data: (16 elements, r, g, b)
        self.prism_pos, self.prism_rot = (0, 0, 0), 0
        self.readout = "prism 0\u00b0 \u00b7 spread 400\u2013700 nm"   # l.64, until the first frame
        self.t = 0                                           # l.554
        self.u_time = 0

    # l.429 resize()
    def resize(self, w, h):
        self.inner_w, self.inner_h = w, h
        self.cam_aspect = w / h
        vh = 2 * math.tan(deg_to_rad(FOV / 2)) * CAM_Z
        self.view = {"w": vh * self.cam_aspect, "h": vh}
        self.side = min(self.view["w"] * 0.26, self.view["h"] * 0.42)
        self.beam_w = self.side * 0.07
        bz = bench_z(self.side)
        bh = 2 * math.tan(deg_to_rad(FOV / 2)) * (CAM_Z - bz)
        self.bench_z = bz
        self.bench_scale = (bh * self.cam_aspect * 1.15, bh * 1.15, 1)
        self.rep = tile_repeat(self.bench_scale[0], self.bench_scale[1], BENCH_TILE)
        self.wash_z = bz + 0.003
        self.box = {"x0": -self.view["w"] * 0.52, "x1": self.view["w"] * 0.52,
                    "y0": -self.view["h"] * 0.52, "y1": self.view["h"] * 0.52}
        self.prism_side = self.side                          # buildPrism(side): the renderer builds the solid

    # l.461 the pointermove handler (aim:start .. aim:end)
    def pointer_move(self, client_x, client_y, pointer_type, now):
        self.last_touch = now
        if self.dragging:
            self.angle_target += ((client_x - self.last_x) / self.inner_w) * math.pi * 1.4
            self.last_x = client_x
        if not self.dragging or pointer_type != "mouse":
            self.aim_target = clamp(0.5 - client_y / self.inner_h, -0.4, 0.4)

    # l.477 pointerdown
    def pointer_down(self, client_x):
        self.dragging = True
        self.last_x = client_x

    # l.481 endDrag (pointerup, pointercancel)
    def end_drag(self):
        self.dragging = False

    # l.488 the Spread input
    def set_spread(self, value):
        self.spread = value

    # l.495 putSeg
    def put_seg(self, a, b, rgb, k, width):
        dx, dy = b["x"] - a["x"], b["y"] - a["y"]
        ln = math.hypot(dx, dy)
        if ln < 1e-5 or len(self.segs) >= MAX_SEGS:
            return
        q = quat_from_axis_angle(0, 0, 1, math.atan2(dy, dx))
        self.segs.append((compose(a["x"], a["y"], 0, q, ln, width, 1), rgb[0] * k, rgb[1] * k, rgb[2] * k))

    # l.504 putGlow
    def put_glow(self, p, rgb, k, size):
        if len(self.glows) >= RAYS + 1:
            return
        self.glows.append((compose(p["x"], p["y"], 0.01, (0, 0, 0, 1), size, size, 1), rgb[0] * k, rgb[1] * k, rgb[2] * k))

    # l.511 lightUp
    def light_up(self):
        self.segs, self.glows = [], []
        view, side, spread = self.view, self.side, self.spread
        center = {"x": -view["w"] * 0.06, "y": 0}
        v = prism_verts(center, side, self.angle)
        target = {"x": v[0]["x"] + (v[1]["x"] - v[0]["x"]) * 0.55, "y": v[0]["y"] + (v[1]["y"] - v[0]["y"]) * 0.55}
        beam_angle = deg_to_rad(21.7) + self.aim_y * 0.9
        direction = {"x": math.cos(beam_angle), "y": math.sin(beam_angle)}
        back = (target["x"] - self.box["x0"]) / direction["x"]
        src = {"x": target["x"] - direction["x"] * back, "y": target["y"] - direction["y"] * back}
        self.put_glow(src, [1, 1, 1], 1.4, self.beam_w * 9)
        entry = None
        for i in range(RAYS):
            res = trace(src, direction, v, ior_for(WAVES[i], spread), self.box)
            rgb = WAVE_RGB[i]
            if res.get("miss"):
                if i == 0 and len(res["segs"]):
                    self.put_seg(res["segs"][0][0], res["segs"][0][1], [1, 1, 1], 1.2, self.beam_w)
                continue
            entry = res["entry"]
            # Each colour carries 1/sum of the white, so all of them inside the glass add back to white.
            k_in = 1.1 / max(RGB_SUM[0], RGB_SUM[1], RGB_SUM[2])
            segs = res["segs"]
            for j, s in enumerate(segs):
                out = j == len(segs) - 1 and res["exitDir"]
                self.put_seg(s[0], s[1], rgb, k_in * 7 if out else k_in * 1.6, self.beam_w * 1.6 if out else self.beam_w)
                if out:
                    self.put_glow(s[1], rgb, k_in * 6, self.beam_w * 10)
        if entry:
            self.put_seg(src, entry, [1, 1, 1], 1.25, self.beam_w)
        self.prism_pos = (center["x"], center["y"], 0)
        self.prism_rot = self.angle
        self.readout = "prism %d\u00b0 \u00b7 light %s\u00b0 \u00b7 n %s\u2013%s" % (
            js_round(math.fmod(rad_to_deg(self.angle), 360)), to_fixed(rad_to_deg(beam_angle), 0),
            to_fixed(ior_for(700, spread), 3), to_fixed(ior_for(400, spread), 3))
        return v, src, direction

    # l.555 the animation loop body, minus composer.render(); delta is clock.getDelta(), now is performance.now()
    def frame(self, delta, now):
        dt = min(delta, 0.05)
        still = self.still
        if not still:
            self.t += dt
        # Idle for 5 s: the prism rocks gently on its own so the fan keeps sweeping.
        if not still and not self.dragging and now - self.last_touch > 5000:
            self.angle_target = math.sin(self.t * 0.25) * 0.22
        ease = 1 if still else 1 - math.exp(-dt * 7)
        self.angle += (self.angle_target - self.angle) * ease
        self.aim_y += (self.aim_target - self.aim_y) * ease
        self.u_time = self.t
        # A slow sway shows the prism is a solid, not a flat triangle.
        self.cam_pos[0] = math.sin(self.t * 0.13) * 0.6
        self.cam_pos[1] = 0.35 + math.sin(self.t * 0.09) * 0.25
        self.cam_quat = look_at_quaternion(self.cam_pos[0], self.cam_pos[1], self.cam_pos[2], 0, 0, 0)
        return self.light_up()
# ============================================ END PAGE ============================================


# ================================ the seeded input script (twin check, --at --seed) ================================
SCRIPT_W, SCRIPT_H = 1280, 720          # the window the script's pointer coordinates are in
QUIET = (300, 640)                      # frames with no input (about 8 s), so the 5 s idle rocking starts
CLOCK0 = 1000                           # performance.now() at the first frame, ms


def make_script(seed, frames):
    """Per frame: (delta, events). Events: ("move", x, y, type), ("down", x), ("up",), ("spread", v),
    ("resize", w, h), ("still", on). The same rng calls in the same order as checks/js-twin.mjs makeScript()."""
    rnd = mulberry32(seed)
    out = []
    for n in range(1, frames + 1):
        delta = 1 / 60 + rnd() * (1 / 60)
        if n % 97 == 0:
            delta = 0.09                  # a slow frame: the loop caps dt at 0.05
        evs = []
        if not QUIET[0] <= n < QUIET[1]:
            r = rnd()
            if r < 0.3:
                x = math.floor(rnd() * SCRIPT_W)
                y = math.floor(rnd() * SCRIPT_H)
                evs.append(("move", x, y, "mouse" if rnd() < 0.8 else "touch"))
            elif r < 0.36:
                evs.append(("down", math.floor(rnd() * SCRIPT_W)))
            elif r < 0.42:
                evs.append(("up",))
            elif r < 0.46:
                evs.append(("spread", SPREAD_MIN + math.floor(rnd() * 19) * SPREAD_STEP))
            elif r < 0.47:
                w = 400 + math.floor(rnd() * 1600)
                h = 300 + math.floor(rnd() * 900)
                evs.append(("resize", w, h))
            elif r < 0.48:
                evs.append(("still", rnd() < 0.5))
        out.append((delta, evs))
    return out


def apply_event(pg, ev, now):
    kind = ev[0]
    if kind == "move":
        pg.pointer_move(ev[1], ev[2], ev[3], now)
    elif kind == "down":
        pg.pointer_down(ev[1])
    elif kind == "up":
        pg.end_drag()
    elif kind == "spread":
        pg.set_spread(ev[1])
    elif kind == "resize":
        pg.resize(ev[1], ev[2])
    elif kind == "still":
        pg.still = ev[1]


def page_state(pg, n):
    """One frame of the page's state, as js-twin.mjs reads it off the page."""
    return {
        "n": n, "t": pg.t, "uTime": pg.u_time, "angle": pg.angle, "angleTarget": pg.angle_target, "aimY": pg.aim_y,
        "aimTarget": pg.aim_target, "dragging": pg.dragging, "lastX": pg.last_x, "lastTouch": pg.last_touch,
        "spread": pg.spread, "cam": list(pg.cam_pos), "quat": list(pg.cam_quat), "view": [pg.view["w"], pg.view["h"]],
        "side": pg.side, "beamW": pg.beam_w, "box": [pg.box["x0"], pg.box["x1"], pg.box["y0"], pg.box["y1"]],
        "bench": [pg.bench_z, pg.bench_scale[0], pg.bench_scale[1], pg.bench_scale[2]],
        "rep": [pg.rep["rx"], pg.rep["ry"], pg.rep["ox"], pg.rep["oy"]], "washZ": pg.wash_z, "prismSide": pg.prism_side,
        "prism": [pg.prism_pos[0], pg.prism_pos[1], pg.prism_pos[2], pg.prism_rot],
        "segs": [list(m) + [r, g, b] for m, r, g, b in pg.segs],
        "glows": [list(m) + [r, g, b] for m, r, g, b in pg.glows],
        "readout": pg.readout,
    }


def dump(frames, seed):
    """JSON lines: the constants, the script, then the page state after every frame of the seeded script."""
    out = [json.dumps({"waves": WAVES, "waveRGB": WAVE_RGB, "rgbSum": RGB_SUM})]
    script = make_script(seed, frames)
    out.append(json.dumps({"script": [[d, [list(e) for e in evs]] for d, evs in script]}))
    pg = Page(SCRIPT_W, SCRIPT_H)
    now = CLOCK0
    for n, (delta, evs) in enumerate(script, 1):
        now += delta * 1000
        for ev in evs:
            apply_event(pg, ev, now)
        pg.frame(delta, now)
        out.append(json.dumps(page_state(pg, n)))
    return out


# ================================ STUDIO (the page's textures, baked) ================================
# Python cannot decode JPEG, so the room and the bench travel baked into this file (STUDIO DATA at the end), made by
#   python3 prismsplit.py --bake ../../ThreeJS/ThreeJSPrismSplit/textures/studio_small_03_1k.hdr.b64.txt DIFF.bmp NOR.bmp
# where the two BMPs come from the page's concrete photos with macOS sips (any 24-bit BMP converter will do):
#   sips -s format bmp -z 128 128 brushed_concrete_diff_2k.jpg --out DIFF.bmp     (and the same for nor_gl_1k.jpg)
# ENV_DATA: the page's 1024 x 512 HDR (it decodes the same base64 text, l.205-213) box-filtered to 128 x 64, RGBE.
# ALBEDO_DATA: the 2k colour photo at 128 x 128, sRGB bytes. NORMAL_DATA: the 1k OpenGL normal map at 128 x 128, x and y.
ENV_W, ENV_H = 128, 64
TEX_N = 128


def decode_hdr(raw):
    """Radiance .hdr with new-style RLE scanlines (what RGBELoader reads) to (W, H, RGBE bytes, rows top to bottom)."""
    end = raw.index(b"\n\n") + 2
    nl = raw.index(b"\n", end)
    dims = raw[end:nl].split()
    if len(dims) != 4 or dims[0] != b"-Y" or dims[2] != b"+X":
        raise ValueError("unsupported HDR orientation %r" % raw[end:nl])
    H, W = int(dims[1]), int(dims[3])
    pos, data = nl + 1, bytearray(W * H * 4)
    for y in range(H):
        if raw[pos] != 2 or raw[pos + 1] != 2 or ((raw[pos + 2] << 8) | raw[pos + 3]) != W:
            raise ValueError("scanline %d is not new-style RLE" % y)
        pos += 4
        for c in range(4):
            x, base = 0, y * W * 4 + c
            while x < W:
                n = raw[pos]
                pos += 1
                if n > 128:
                    n -= 128
                    data[base + x * 4:base + (x + n) * 4:4] = bytes([raw[pos]]) * n
                    pos += 1
                else:
                    data[base + x * 4:base + (x + n) * 4:4] = raw[pos:pos + n]
                    pos += n
                x += n
    return W, H, data


def rgbe_float(r, g, b, e):
    """RGBELoader's decode: byte * 2^(e - 128) / 255."""
    if e == 0:
        return 0.0, 0.0, 0.0
    s = math.pow(2.0, e - 128.0) / 255.0
    return r * s, g * s, b * s


def float_rgbe(r, g, b):
    m = max(r, g, b)
    if m < 1e-30:
        return (0, 0, 0, 0)
    e = math.frexp(m)[1]                       # m / 2^e in [0.5, 1), so every byte stays <= 255
    s = 255 / math.pow(2.0, e)
    return (min(255, int(r * s + 0.5)), min(255, int(g * s + 0.5)), min(255, int(b * s + 0.5)), e + 128)


def pack(data, filter_width, row_bytes):
    """PNG's Sub filter (each byte minus the one filter_width before it in the row), zlib, base64, 100-char lines."""
    out = bytearray(len(data))
    for i in range(len(data)):
        out[i] = (data[i] - data[i - filter_width]) & 255 if i % row_bytes >= filter_width else data[i]
    text = base64.b64encode(zlib.compress(bytes(out), 9)).decode()
    return "\n".join(text[i:i + 100] for i in range(0, len(text), 100))


def unpack(text, filter_width, row_bytes):
    data = bytearray(zlib.decompress(base64.b64decode("".join(text.split()))))
    for i in range(len(data)):
        if i % row_bytes >= filter_width:
            data[i] = (data[i] + data[i - filter_width]) & 255
    return data


def read_bmp(path):
    """An uncompressed 24- or 32-bit BMP: (W, H, [(r, g, b) rows top to bottom])."""
    raw = open(path, "rb").read()
    if raw[:2] != b"BM":
        raise ValueError("%s is not a BMP" % path)
    off, = struct.unpack_from("<I", raw, 10)
    W, H, _planes, bpp, comp = struct.unpack_from("<iiHHI", raw, 18)
    if bpp not in (24, 32) or comp not in (0, 3):
        raise ValueError("%s: %d-bit, compression %d; want an uncompressed 24- or 32-bit BMP" % (path, bpp, comp))
    step = bpp // 8
    stride = (W * step + 3) & ~3
    rows = []
    for r in range(abs(H)):
        y = r if H < 0 else abs(H) - 1 - r                # negative height: stored top-down
        o = off + y * stride
        rows.append([(raw[o + x * step + 2], raw[o + x * step + 1], raw[o + x * step]) for x in range(W)])
    return W, abs(H), rows


def bake(hdr_b64_path, diff_bmp, nor_bmp):
    raw = base64.b64decode("".join(open(hdr_b64_path, encoding="ascii").read().split()))
    W, H, data = decode_hdr(raw)
    env = bytearray()
    bx, by = W // ENV_W, H // ENV_H
    for ey in range(ENV_H):
        for ex in range(ENV_W):
            acc = [0.0, 0.0, 0.0]
            for y in range(ey * by, ey * by + by):
                for x in range(ex * bx, ex * bx + bx):
                    o = (y * W + x) * 4
                    p = rgbe_float(data[o], data[o + 1], data[o + 2], data[o + 3])
                    acc[0] += p[0]
                    acc[1] += p[1]
                    acc[2] += p[2]
            env += bytes(float_rgbe(*(v / (bx * by) for v in acc)))
    textures = []
    for path, keep in ((diff_bmp, 3), (nor_bmp, 2)):
        w, h, rows = read_bmp(path)
        if (w, h) != (TEX_N, TEX_N):
            raise ValueError("%s is %dx%d; make it %dx%d" % (path, w, h, TEX_N, TEX_N))
        textures.append(bytes(c for row in rows for px in row for c in px[:keep]))
    return ('ENV_DATA = """\n%s\n"""\nALBEDO_DATA = """\n%s\n"""\nNORMAL_DATA = """\n%s\n"""\n'
            % (pack(env, 4, ENV_W * 4), pack(textures[0], 3, TEX_N * 3), pack(textures[1], 2, TEX_N * 2)))


def srgb_to_linear(c):
    return c / 12.92 if c <= 0.04045 else math.pow((c + 0.055) / 1.055, 2.4)


def hex_linear(h):
    return tuple(srgb_to_linear(((h >> s) & 255) / 255) for s in (16, 8, 0))


def env_from_world(wx, wy, wz):
    """A world direction to the photo's frame. three.js r170 turns the lookup by makeRotationFromEuler of
    scene.environmentRotation with its signs flipped (WebGLMaterials: 'accommodate left-handed frame'; a PMREM is not a
    cube texture, so no second flip): Rx(-pi/2), (x, y, z) -> (x, z, -y). World +z (toward the camera) is the ceiling."""
    c, s = math.cos(-ENV_ROTATION_X), math.sin(-ENV_ROTATION_X)
    return wx, c * wy - s * wz, s * wy + c * wz


class Studio:
    """The baked room and bench, decoded once."""

    def __init__(self):
        env = unpack(ENV_DATA, 4, ENV_W * 4)
        self.env = [rgbe_float(*env[i:i + 4]) for i in range(0, len(env), 4)]
        self.env_r = [p[0] for p in self.env]
        self.env_g = [p[1] for p in self.env]
        self.env_b = [p[2] for p in self.env]
        self.sh = self.project_sh()
        alb = unpack(ALBEDO_DATA, 3, TEX_N * 3)
        nor = unpack(NORMAL_DATA, 2, TEX_N * 2)
        n = TEX_N * TEX_N
        self.alb = [[srgb_to_linear(alb[i * 3 + c] / 255) for i in range(n)] for c in range(3)]
        # The bench is MeshStandardMaterial, roughness 1, lit by scene.environment alone (environmentIntensity 0.06):
        # diffuse = albedo x (cosine-weighted radiance around the normal) x 0.06. The normal map is tangent-space
        # OpenGL (green up); the plane's tangent is +x and its bitangent +y, so the map's x, y are world x, y.
        lit = [[0.0] * n for _ in range(3)]
        for i in range(n):
            nx, ny = nor[i * 2] / 255 * 2 - 1, nor[i * 2 + 1] / 255 * 2 - 1
            nz = math.sqrt(max(0.0, 1 - nx * nx - ny * ny))
            e = self.irradiance(nx, ny, nz)
            for c in range(3):
                lit[c][i] = self.alb[c][i] * e[c] * ENV_INTENSITY
        self.lit = lit

    def project_sh(self):
        """Order-2 spherical harmonics of the room's radiance, in world directions."""
        sh = [[0.0] * 9 for _ in range(3)]
        for ey in range(ENV_H):
            lat = math.pi / 2 - (ey + 0.5) / ENV_H * math.pi
            dw = math.cos(lat) * (2 * math.pi / ENV_W) * (math.pi / ENV_H)
            for ex in range(ENV_W):
                phi = ((ex + 0.5) / ENV_W - 0.5) * 2 * math.pi
                d = (math.cos(lat) * math.cos(phi), math.sin(lat), math.cos(lat) * math.sin(phi))   # photo frame
                x, y, z = d[0], -d[2], d[1]                                                        # world frame
                basis = sh_basis(x, y, z)
                L = self.env[ey * ENV_W + ex]
                for c in range(3):
                    row = sh[c]
                    for k in range(9):
                        row[k] += L[c] * basis[k] * dw
        return sh

    def irradiance(self, x, y, z):
        """Cosine-weighted mean radiance around world normal (x, y, z): E(n) / pi, from the SH (Ramamoorthi-Hanrahan)."""
        basis = sh_basis(x, y, z)
        out = []
        for c in range(3):
            row = self.sh[c]
            e = math.pi * row[0] * basis[0]
            e += (2 * math.pi / 3) * (row[1] * basis[1] + row[2] * basis[2] + row[3] * basis[3])
            e += (math.pi / 4) * (row[4] * basis[4] + row[5] * basis[5] + row[6] * basis[6] + row[7] * basis[7] + row[8] * basis[8])
            out.append(max(0.0, e) / math.pi)
        return out

    def radiance(self, wx, wy, wz):
        """The room's radiance in a world direction (nearest texel of the 128 x 64 map, equirectUv after the turn)."""
        x, y, z = env_from_world(wx, wy, wz)
        u = math.atan2(z, x) * (1 / (2 * math.pi)) + 0.5
        v = math.asin(max(-1.0, min(1.0, y))) * (1 / math.pi) + 0.5
        k = min(ENV_H - 1, int((1 - v) * ENV_H)) * ENV_W + int(u * ENV_W) % ENV_W
        return self.env_r[k], self.env_g[k], self.env_b[k]


def sh_basis(x, y, z):
    return (0.282095, 0.488603 * y, 0.488603 * z, 0.488603 * x, 1.092548 * x * y, 1.092548 * y * z,
            0.315392 * (3 * z * z - 1), 1.092548 * x * z, 0.546274 * (x * x - y * y))


# ================================ RENDER ================================
# An approximation of the page's three.js r170 picture, built from the page's numbers: the camera (l.223-225, the sway
# in the loop), the bench (l.244-249, resize), the prism (l.255-279), the beam, wash and glow shaders (l.283-399), the
# bloom (l.421) and the tone mapping (l.189-190). What a terminal pixel cannot show is said where it is dropped.
TAN_HALF = math.tan(deg_to_rad(FOV / 2))
BG_LIN = hex_linear(BG_COLOR)
IOR, THICKNESS = 1.5, 1.2                     # l.256 prismMat: ior, thickness (transmission 1, color white)
PRISM_ROUGH, CC_ROUGH = 0.04, 0.03            # l.256-257 roughness, clearcoatRoughness (clearcoat 1)
PRISM_F0 = ((IOR - 1) / (IOR + 1)) ** 2       # specularIntensity 1, specularColor white: F0 = 0.04
EXTRUDE, BEVEL_T, BEVEL_S = 0.9, 0.02, 0.015  # l.273-274 depth, bevelThickness, bevelSize (x side)
EDGE_OPACITY = 0.32                           # l.267 edgeMat: white, additive, opacity 0.32
EDGE_COVER = 0.2                              # the page's line is 1 device pixel wide, ~1/14 of a terminal pixel
                                              # at 120 x 40: drawn a full pixel wide at 0.2 x the opacity so it reads
EXPOSURE = 1.0                                # l.190 toneMappingExposure, ACES filmic (OutputPass)
BLOOM_STRENGTH, BLOOM_RADIUS, BLOOM_THRESHOLD = 0.85, 0.55, 0.18   # l.421 UnrealBloomPass(res, 0.85, 0.55, 0.18)
# UnrealBloomPass internals: 5 mips, mip i at 1/2^(i+1) size blurred with a kernel of radius k and sigma k/3 texels,
# mixed with bloomFactors lerped toward 1.2 - f by the radius, x 3 x strength. Read from three.js r184's
# UnrealBloomPass.js (the only copy on this machine; the page's r170 file is not vendored in its repo).
BLOOM_KERNELS = (6, 10, 14, 18, 22)
BLOOM_FACTORS = (1.0, 0.8, 0.6, 0.4, 0.2)
BLOOM_SMOOTH = 0.01                           # LuminosityHighPassShader smoothWidth
REF_H = 1080                                  # assumed drawing-buffer height of the page, to size the bloom


def smoothstep(e0, e1, x):
    t = (x - e0) / (e1 - e0)
    t = 0.0 if t < 0 else 1.0 if t > 1 else t
    return t * t * (3 - 2 * t)


def bloom_levels():
    """(sigma in drawing-buffer pixels after each mip's blur, weight) for the 5 mips. Each mip blurs the one before,
    so the sigmas add in quadrature; the weight is 3 x strength x lerpBloomFactor x the kernel's 2D energy."""
    out, acc = [], 0.0
    for i, (k, f) in enumerate(zip(BLOOM_KERNELS, BLOOM_FACTORS)):
        sigma = k / 3
        coef = [0.39894 * math.exp(-0.5 * x * x / (sigma * sigma)) / sigma for x in range(k)]
        energy = coef[0]
        for c in coef[1:]:
            energy += 2 * c
        texel = 2 ** (i + 1)
        acc = math.sqrt(acc * acc + (sigma * texel) ** 2)
        out.append((acc, 3 * BLOOM_STRENGTH * (f + (1.2 - f - f) * BLOOM_RADIUS) * energy * energy))
    return out


BLOOM = bloom_levels()


def aces_grey(v):
    """three.js r170 ACESFilmicToneMapping on a grey input, then sRGB: one channel's display value 0..1."""
    v = v * EXPOSURE / 0.6
    a = (0.59719 + 0.35458 + 0.04823) * v      # ACESInputMat rows sum to 1 along grey
    a = (a * (a + 0.0245786) - 0.000090537) / (a * (0.983729 * a + 0.4329510) + 0.238081)
    a = (1.60475 - 0.53108 - 0.07367) * a
    a = 0.0 if a < 0 else 1.0 if a > 1 else a
    return a * 12.92 if a <= 0.0031308 else 1.055 * math.pow(a, 1 / 2.4) - 0.055


LUT_SCALE = 1024                               # the tone curve, indexed by sqrt(linear) x LUT_SCALE (to 16.0 linear)
LUT = [int(aces_grey((i / LUT_SCALE) ** 2) * 255 + 0.5) for i in range(4 * LUT_SCALE + 1)]
LUT_N = len(LUT)


def dfg_approx(dot_nv, roughness):
    """r170 DFGApprox: the (scale, bias) of the split-sum environment BRDF."""
    r0, r1, r2, r3 = roughness * -1 + 1, roughness * -0.0275 + 0.0425, roughness * -0.572 + 1.04, roughness * 0.022 - 0.04
    a004 = min(r0 * r0, math.pow(2, -9.28 * dot_nv)) * r0 + r1
    return -1.04 * a004 + r2, 1.04 * a004 + r3


def f_schlick(f0, f90, dot_vh):
    fresnel = math.pow(2, (-5.55473 * dot_vh - 6.98316) * dot_vh)
    return f0 * (1.0 - fresnel) + f90 * fresnel


_FRESNEL = {}


def fresnel_terms(dot_nv):
    """EnvironmentBRDF of the glass (F0 0.04, roughness 0.04), of the clear coat (roughness 0.03), and the clear coat's
    F_Schlick, cached on dot(n, v) to 1/1024."""
    key = int(dot_nv * 1024)
    out = _FRESNEL.get(key)
    if out is None:
        d = key / 1024
        fa, fb = dfg_approx(d, PRISM_ROUGH)
        ca, cb = dfg_approx(d, CC_ROUGH)
        out = _FRESNEL[key] = (PRISM_F0 * fa + fb, PRISM_F0 * ca + cb, f_schlick(PRISM_F0, 1.0, d))
    return out


class View:
    """Everything that depends only on the picture size: cols x rows render pixels, stride 1 or 2 terminal columns."""

    def __init__(self, W, cell_rows, stride=1):
        self.W, self.cell_rows, self.stride = W, cell_rows, stride
        self.PW, self.rows = W, cell_rows * 2
        self.cols = (W + stride - 1) // stride
        self.n = self.cols * self.rows
        self.aspect = self.PW / self.rows            # the page's window: PW x rows square pixels
        self.sx = [((i + 0.5) / self.cols * 2 - 1) * TAN_HALF * self.aspect for i in range(self.cols)]
        self.sy = [(1 - (j + 0.5) / self.rows * 2) * TAN_HALF for j in range(self.rows)]
        self.gw, self.gh = (self.cols + 3) // 4, (self.rows + 3) // 4       # the bloom grid: 4 x 4 render pixels
        self.cell = [(j >> 2) * self.gw + (i >> 2) for j in range(self.rows) for i in range(self.cols)]
        # Bloom grid -> full resolution: per column the two grid columns and the weight, per row the same.
        self.up_x = [self._lerp_index((i + 0.5) / 4 - 0.5, self.gw) for i in range(self.cols)]
        self.up_y = [self._lerp_index((j + 0.5) / 4 - 0.5, self.gh) for j in range(self.rows)]
        # Each mip's blur: on the grid made f times coarser so the kernel stays a few cells wide (x is narrower by the
        # stride), and the in-place part (mips under 1.2 pixels).
        self.blur, self.local = [], 0.0
        for sigma, weight in BLOOM:
            s = sigma * self.rows / REF_H
            if s < 1.2:
                self.local += weight
                continue
            f = 1
            while s / (4 * f) > 1.5 and (self.gh + f - 1) // f > 3:
                f *= 2
            self.blur.append((f, s / (4 * f) / stride, s / (4 * f), weight))

    @staticmethod
    def _lerp_index(g, n):
        g = min(max(g, 0.0), n - 1.0)
        g0 = min(int(g), n - 2) if n > 1 else 0
        return g0, (g - g0) if n > 1 else 0.0


class Cam:
    """The page's camera after the frame: position and lookAt quaternion, as the basis the rays use."""

    def __init__(self, page, view):
        self.c = tuple(page.cam_pos)
        m = compose(0, 0, 0, page.cam_quat, 1, 1, 1)
        self.x, self.y, self.z = (m[0], m[1], m[2]), (m[4], m[5], m[6]), (m[8], m[9], m[10])
        self.kx = view.cols / (2 * TAN_HALF * view.aspect)
        self.ky = view.rows / (2 * TAN_HALF)
        self.view = view

    def project(self, px, py, pz):
        """World point -> (column, row, depth) in render pixels (pixel i spans i..i+1)."""
        vx, vy, vz = px - self.c[0], py - self.c[1], pz - self.c[2]
        x, y, z = self.x, self.y, self.z
        depth = -(vx * z[0] + vy * z[1] + vz * z[2])
        xc = vx * x[0] + vy * x[1] + vz * x[2]
        yc = vx * y[0] + vy * y[1] + vz * y[2]
        return (self.view.cols / 2 + xc / depth * self.kx, self.view.rows / 2 - yc / depth * self.ky, depth)

    def ray(self, i, j):
        sx, sy = self.view.sx[i], self.view.sy[j]
        x, y, z = self.x, self.y, self.z
        return (-z[0] + x[0] * sx + y[0] * sy, -z[1] + x[1] * sx + y[1] * sy, -z[2] + x[2] * sx + y[2] * sy)


class Renderer:
    """Per-size buffers and the camera-dependent caches; render() draws one frame of the page's state."""

    def __init__(self, view, studio):
        self.view, self.studio = view, studio
        self.cache_cam, self.cache_bz = None, None
        self.frame_no = 0
        self.hashes = {}
        self.tables = {}
        n = view.n
        self.dust = [1.0] * n
        self.i3 = [float(i) for i in range(view.cols) for _ in range(3)]

    # ---- the bench (and the z = 0 plane the beams lie in), per pixel; rebuilt when the camera moves 1/4 pixel ----
    def build_cache(self, cam, page):
        v, st = self.view, self.studio
        n = v.n
        lit_r, lit_g, lit_b = st.lit
        alb_r, alb_g, alb_b = st.alb
        br, bg, bb = [0.0] * n, [0.0] * n, [0.0] * n
        ar, ag, ab = [0.0] * n, [0.0] * n, [0.0] * n
        x0, y0 = [0.0] * n, [0.0] * n
        cx, cy, cz = cam.c
        bz = page.bench_z
        half_x, half_y = page.bench_scale[0] / 2, page.bench_scale[1] / 2
        N = TEX_N
        k = 0
        for j in range(v.rows):
            for i in range(v.cols):
                dx, dy, dz = cam.ray(i, j)
                t0 = -cz / dz
                x0[k] = cx + t0 * dx
                y0[k] = cy + t0 * dy
                t = (bz - cz) / dz
                wx, wy = cx + t * dx, cy + t * dy
                if abs(wx) <= half_x and abs(wy) <= half_y:
                    # texture coordinate = world / BENCH_TILE + 0.5 (tileRepeat), repeat-wrapped; v runs up the photo
                    u = (wx / BENCH_TILE + 0.5) % 1.0
                    vv = (wy / BENCH_TILE + 0.5) % 1.0
                    texel = min(N - 1, int((1 - vv) * N)) * N + min(N - 1, int(u * N))
                    br[k], bg[k], bb[k] = lit_r[texel], lit_g[texel], lit_b[texel]
                    ar[k], ag[k], ab[k] = alb_r[texel], alb_g[texel], alb_b[texel]
                else:
                    br[k], bg[k], bb[k] = BG_LIN
                k += 1
        self.bench = (br, bg, bb)
        self.alb = (ar, ag, ab)
        self.x0, self.y0 = x0, y0
        self.cache_cam, self.cache_bz = cam.c, bz
        self.refresh_dust(page.u_time, range(v.rows))

    def cache_stale(self, cam, page):
        if self.cache_cam is None or self.cache_bz != page.bench_z:
            return True
        moved = math.sqrt(sum((a - b) ** 2 for a, b in zip(cam.c, self.cache_cam)))
        return moved * self.view.rows / (2 * TAN_HALF * CAM_Z) > 0.25

    # ---- dust in the air (the beam shader's value noise), refreshed a sixteenth of the rows per frame: it drifts
    #      0.15 and 0.05 noise cells a second, about 0.01 pixel a frame ----
    def refresh_dust(self, t, rows):
        v = self.view
        hashes = self.hashes
        ox, oy = t * 0.15, t * 0.05
        x0, y0, dust = self.x0, self.y0, self.dust
        for j in rows:
            for k in range(j * v.cols, (j + 1) * v.cols):
                px, py = x0[k] * 5.0 + ox, y0[k] * 5.0 + oy
                ix, iy = math.floor(px), math.floor(py)
                fx, fy = px - ix, py - iy
                ux, uy = fx * fx * (3.0 - 2.0 * fx), fy * fy * (3.0 - 2.0 * fy)
                h = []
                for key in ((ix, iy), (ix + 1, iy), (ix, iy + 1), (ix + 1, iy + 1)):
                    val = hashes.get(key)
                    if val is None:
                        s = math.sin(key[0] * 127.1 + key[1] * 311.7) * 43758.5453
                        val = hashes[key] = s - math.floor(s)
                    h.append(val)
                a = h[0] + (h[1] - h[0]) * ux
                b = h[2] + (h[3] - h[2]) * ux
                dust[k] = 0.7 + 0.5 * (a + (b - a) * uy)
        if len(hashes) > 200000:
            hashes.clear()

    # ---- the prism: an extruded triangle, its walls pushed out by the bevel size, caps at depth/2 + bevel ----
    def prism_planes(self, page):
        side = page.prism_side
        center = {"x": page.prism_pos[0], "y": page.prism_pos[1]}
        v = prism_verts(center, side, page.prism_rot)
        h = side * EXTRUDE / 2
        cap = h + side * BEVEL_T
        planes = []
        for i in range(3):
            nrm = outward_normal(v, i)
            planes.append((nrm["x"], nrm["y"], 0.0, nrm["x"] * v[i]["x"] + nrm["y"] * v[i]["y"] + side * BEVEL_S))
        planes.append((0.0, 0.0, 1.0, cap))
        planes.append((0.0, 0.0, -1.0, cap))
        # corners: the walls' (mitred) corners, 2 x bevel size out from each vertex along the centre-vertex line
        corners = []
        for p in v:
            dx, dy = p["x"] - center["x"], p["y"] - center["y"]
            ln = math.hypot(dx, dy)
            corners.append((p["x"] + dx / ln * 2 * side * BEVEL_S, p["y"] + dy / ln * 2 * side * BEVEL_S))
        return v, planes, corners, h, cap

    def draw_prism(self, cam, page, base, add3):
        v = self.view
        st = self.studio
        verts, planes, corners, h, cap = self.prism_planes(page)
        pts = [cam.project(x, y, z) for x, y in corners for z in (cap, -cap)]
        i0 = max(0, int(min(p[0] for p in pts)) - 1)
        i1 = min(v.cols - 1, int(max(p[0] for p in pts)) + 1)
        j0 = max(0, int(min(p[1] for p in pts)) - 1)
        j1 = min(v.rows - 1, int(max(p[1] for p in pts)) + 1)
        cx, cy, cz = cam.c
        X, Y, Z = cam.x, cam.y, cam.z
        pl = []
        for nx, ny, nz, d in planes:
            pl.append((nx * X[0] + ny * X[1] + nz * X[2], nx * Y[0] + ny * Y[1] + nz * Y[2],
                       -(nx * Z[0] + ny * Z[1] + nz * Z[2]), d - (nx * cx + ny * cy + nz * cz)))
        depth = {}
        br, bg, bb = base
        bench_r, bench_g, bench_b = self.bench
        sxs, sys_ = v.sx, v.sy
        for j in range(j0, j1 + 1):
            sy = sys_[j]
            for i in range(i0, i1 + 1):
                sx = sxs[i]
                tin, tout, face = 0.0, 1e30, -1
                for f, (a, b, c, num) in enumerate(pl):
                    den = a * sx + b * sy + c
                    if den < 0:
                        t = num / den
                        if t > tin:
                            tin, face = t, f
                    elif den > 0:
                        t = num / den
                        if t < tout:
                            tout = t
                    elif num < 0:
                        tout = -1.0
                if face < 0 or tin > tout:
                    continue
                k = j * v.cols + i
                depth[k] = tin
                # Shade: three.js r170 MeshPhysicalMaterial with transmission 1 and clearcoat 1, lit by the room.
                dx, dy, dz = cam.ray(i, j)
                ln = math.sqrt(dx * dx + dy * dy + dz * dz)
                dx, dy, dz = dx / ln, dy / ln, dz / ln
                nx, ny, nz = planes[face][:3]
                dn = dx * nx + dy * ny + dz * nz
                dot_nv = min(1.0, max(0.0, -dn))
                px, py, pz = cx + tin * ln * dx, cy + tin * ln * dy, cz + tin * ln * dz
                rx, ry, rz = dx - 2 * dn * nx, dy - 2 * dn * ny, dz - 2 * dn * nz
                lr, lg, lb = st.radiance(rx, ry, rz)
                f_spec, f_cc_env, f_cc = fresnel_terms(dot_nv)
                # transmission: refract the view ray (GLSL refract, eta 1 / ior), step `thickness` along it and read
                # the opaque scene (the bench) where that point lands on screen.
                eta = 1 / IOR
                kk = 1 - eta * eta * (1 - dn * dn)
                if kk > 0:
                    s = eta * dn + math.sqrt(kk)
                    tx, ty, tz = eta * dx - s * nx, eta * dy - s * ny, eta * dz - s * nz
                    q = cam.project(px + tx * THICKNESS, py + ty * THICKNESS, pz + tz * THICKNESS)
                    qi = min(v.cols - 1, max(0, int(q[0])))
                    qj = min(v.rows - 1, max(0, int(q[1])))
                    m = qj * v.cols + qi
                    trr, trg, trb = bench_r[m], bench_g[m], bench_b[m]
                else:
                    trr = trg = trb = 0.0
                keep = 1 - f_cc
                spec = f_spec * ENV_INTENSITY
                cc = f_cc_env * ENV_INTENSITY
                br[k] = (trr * (1 - f_spec) + lr * spec) * keep + lr * cc
                bg[k] = (trg * (1 - f_spec) + lg * spec) * keep + lg * cc
                bb[k] = (trb * (1 - f_spec) + lb * spec) * keep + lb * cc
        self.draw_edges(cam, verts, corners, h, cap, depth, add3)

    def draw_edges(self, cam, verts, corners, h, cap, depth, add3):
        """The edge lines (EdgesGeometry at 30 degrees, additive white 0.32, depth-tested against the glass): the cap
        outlines, the wall rims and the three corner edges. Which bevel rings the 30 degree test keeps is not modelled."""
        v = self.view
        lines = []
        tri = [(p["x"], p["y"]) for p in verts]
        for z, ring in ((cap, tri), (h, corners), (-h, corners), (-cap, tri)):
            for i in range(3):
                a, b = ring[i], ring[(i + 1) % 3]
                lines.append(((a[0], a[1], z), (b[0], b[1], z)))
        for c in corners:
            lines.append(((c[0], c[1], h), (c[0], c[1], -h)))
        seen = set()
        val = EDGE_OPACITY * EDGE_COVER
        for a, b in lines:
            pa, pb = cam.project(*a), cam.project(*b)
            steps = max(1, int(math.hypot(pb[0] - pa[0], pb[1] - pa[1]) * 2))
            for s in range(steps + 1):
                f = s / steps
                x, y = pa[0] + (pb[0] - pa[0]) * f, pa[1] + (pb[1] - pa[1]) * f
                if not (0 <= x < v.cols and 0 <= y < v.rows):
                    continue
                k = int(y) * v.cols + int(x)
                if k in seen:
                    continue
                dz = depth.get(k)
                if dz is not None and pa[2] + (pb[2] - pa[2]) * f > dz + 0.05:
                    continue                              # behind the glass's own front face
                seen.add(k)
                add3[3 * k] += val
                add3[3 * k + 1] += val
                add3[3 * k + 2] += val

    # ---- strips: one per beam segment, drawn twice (the beam at z = 0, the wash on the bench) ----
    def profile(self, kind, hw):
        """The strip's across-profile on |a| (a = -1..1 edge to edge), box-filtered over one pixel so a 2-pixel-wide
        strip still shows its core. kind 0: the beam (core + haze), kind 1: the wash line."""
        key = (kind, int(hw * 16))
        tab = self.tables.get(key)
        if tab is None:
            da = 1 / max(hw, 1e-3)
            amax = 1 + da / 2
            size = int(amax * 64) + 2
            tab = []
            for s in range(size):
                a = s / 64
                acc = 0.0
                for q in range(8):
                    x = a - da / 2 + da * (q + 0.5) / 8
                    if abs(x) <= 1:
                        acc += (math.exp(-x * x * 9.0) + math.exp(-x * x * 1.6) * 0.35) if kind == 0 else math.exp(-x * x * 6.0)
                tab.append(acc / 8)
            off = len(tab) - 1
            self.tables[key] = tab = (tab[:0:-1] + tab, amax, off)      # two-sided: index a x 64 + off
        return tab

    def draw_strip(self, cam, m, z, kind, cr, cg, cb, buf):
        """One instance of the strip shader: buf is an interleaved RGB buffer (3 x cols x rows)."""
        v = self.view
        ln = math.hypot(m[0], m[1])
        width = math.hypot(m[4], m[5])
        ax, ay = m[12], m[13]
        pa, pb = cam.project(ax, ay, z), cam.project(ax + m[0], ay + m[1], z)
        mid = (pa[2] + pb[2]) / 2
        hw = width / 2 * cam.ky / mid                       # half width in rows (square pixels)
        st = v.stride
        ex, ey = (pb[0] - pa[0]) * st, pb[1] - pa[1]
        lpx = math.hypot(ex, ey)
        if lpx < 1e-6 or ln < 1e-9:
            return
        ux, uy = ex / lpx, ey / lpx
        tab, amax, off = self.profile(kind, hw)
        look = tab.__getitem__
        reach = hw * amax
        ys = (pa[1] - abs(ux) * reach, pa[1] + abs(ux) * reach, pb[1] - abs(ux) * reach, pb[1] + abs(ux) * reach)
        j0 = max(0, int(math.floor(min(ys) - 0.5)))
        j1 = min(v.rows - 1, int(math.ceil(max(ys) + 0.5)))
        cols = v.cols
        # a(i, j) = across / hw and u(i, j) = along / length are linear in the column i and the row j:
        ka, ja = -uy * st / hw, ux / hw
        a00 = (-(0.5 - pa[0]) * st * uy + (0.5 - pa[1]) * ux) / hw
        ku, ju = ux * st / lpx, uy / lpx
        u00 = ((0.5 - pa[0]) * st * ux + (0.5 - pa[1]) * uy) / lpx
        # ... so each limit (|a| <= amax, 0 <= u <= 1) bounds i by a line in j: i >= c + d j or i <= c + d j.
        lows, highs, fixed = [], [], []
        for c0, kc, jc, mn, mx in ((a00, ka, ja, -amax, amax), (u00, ku, ju, 0.0, 1.0)):
            if abs(kc) < 1e-12:
                fixed.append((c0, jc, mn, mx))
                continue
            e1, e2 = ((mn - c0) / kc, -jc / kc), ((mx - c0) / kc, -jc / kc)
            if kc < 0:
                e1, e2 = e2, e1
            lows.append(e1)
            highs.append(e2)
        (l1, dl1), (l2, dl2) = (lows + [(0.0, 0.0), (0.0, 0.0)])[:2]
        (h1, dh1), (h2, dh2) = (highs + [(cols - 1.0, 0.0), (cols - 1.0, 0.0)])[:2]
        ka64, i3 = ka * 64, self.i3
        col3 = [cr, cg, cb] * cols
        last = cols - 1
        c64 = off + 0.5
        for j in range(j0, j1 + 1):
            if fixed and any(not mn <= c0 + j * jc <= mx for c0, jc, mn, mx in fixed):
                continue
            lo = l1 + j * dl1
            x = l2 + j * dl2
            if x > lo:
                lo = x
            hi = h1 + j * dh1
            x = h2 + j * dh2
            if x < hi:
                hi = x
            if hi < lo or hi < 0 or lo > last:
                continue
            if lo < 0:
                i0 = 0
            else:
                i0 = int(lo)
                if i0 < lo:
                    i0 += 1
            i1 = last if hi > last else int(hi)
            if i1 < i0:
                continue
            # profile values along the span, in C: tab[int(a(i) x 64 + off + 0.5)], each value three times (R, G, B)
            vals = map(look, map(int, map(add, map(mul, i3[3 * i0:3 * i1 + 3], repeat(ka64)), repeat((a00 + j * ja) * 64 + c64))))
            # the shader's ends (smoothstep in over u < 0.015, out over u > 0.97): only the pixels there
            u0 = u00 + j * ju
            ua, ub = u0 + i0 * ku, u0 + i1 * ku
            if ua > ub:
                ua, ub = ub, ua
            if ua < 0.015 or ub > 0.97:
                vals = list(vals)
                for i in range(i0, i1 + 1):
                    u = u0 + i * ku
                    if u < 0.015 or u > 0.97:
                        f = smoothstep(0.0, 0.015, u) * smoothstep(1.0, 0.97, u)
                        q = 3 * (i - i0)
                        vals[q] *= f
                        vals[q + 1] *= f
                        vals[q + 2] *= f
            s0 = 3 * (j * cols + i0)
            s1 = s0 + 3 * (i1 - i0 + 1)
            buf[s0:s1] = map(add, buf[s0:s1], map(mul, vals, col3[:s1 - s0]))

    def draw_glow(self, cam, m, cr, cg, cb, buf):
        """One instance of the glow shader, exp(-4 r^2) on its square (interleaved RGB buffer)."""
        v = self.view
        size = m[0]
        px, py, depth = cam.project(m[12], m[13], m[14])
        rr = size / 2 * cam.ky / depth                       # quad half-size in rows
        rc = rr / v.stride                                   # and in columns
        i0, i1 = max(0, int(math.ceil(px - rc - 0.5))), min(v.cols - 1, int(math.floor(px + rc - 0.5)))
        j0, j1 = max(0, int(math.ceil(py - rr - 0.5))), min(v.rows - 1, int(math.floor(py + rr - 0.5)))
        if i1 < i0 or j1 < j0:
            return
        gx = []
        for i in range(i0, i1 + 1):
            w = math.exp(-4 * ((i + 0.5 - px) / rc) ** 2)
            gx += (w * cr, w * cg, w * cb)
        for j in range(j0, j1 + 1):
            w = math.exp(-4 * ((j + 0.5 - py) / rr) ** 2)
            s, e = 3 * (j * v.cols + i0), 3 * (j * v.cols + i1 + 1)
            buf[s:e] = map(add, buf[s:e], map(mul, gx, repeat(w)))

    # ---- bloom: the bright pass, blurred on a 4 x 4 grid at each mip's width, plus the narrow mips in place ----
    def bloom(self, R, G, B):
        """Adds the narrow mips to R, G, B in place; returns the wide mips as one interleaved RGB grid (or None)."""
        v = self.view
        gw, gh = v.gw, v.gh
        lum = list(map(add, map(add, map(mul, R, repeat(0.2126729)), map(mul, G, repeat(0.7151522))),
                       map(mul, B, repeat(0.0721750))))
        lo, hi = BLOOM_THRESHOLD, BLOOM_THRESHOLD + BLOOM_SMOOTH
        hot = [k for k, val in enumerate(lum) if val > lo]
        if not hot:
            return None
        grid = [0.0] * (3 * gw * gh)
        cell = v.cell
        local = v.local
        inv = 1 / 16
        for k in hot:
            val = lum[k]
            a = 1.0 if val >= hi else smoothstep(lo, hi, val)
            hr, hg, hb = R[k] * a, G[k] * a, B[k] * a
            c = cell[k] * 3
            grid[c] += hr * inv
            grid[c + 1] += hg * inv
            grid[c + 2] += hb * inv
            R[k] += hr * local
            G[k] += hg * local
            B[k] += hb * local
        acc = [0.0] * (3 * gw * gh)
        coarse = {1: (grid, gw, gh)}
        for f, sx, sy, weight in v.blur:
            g = 1
            while g < f:                                 # each coarser grid from the one before it
                if 2 * g not in coarse:
                    coarse[2 * g] = down2(*coarse[g])
                g *= 2
            g, w, h = coarse[f]
            bl = blur_rgb(g, w, h, sx, sy)
            if f > 1:
                bl = up_rgb(bl, w, h, gw, gh, f)
            acc = list(map(add, acc, map(mul, bl, repeat(weight))))
        return acc

    def render(self, page, cam=None):
        """One frame: linear HDR buffers -> bloom -> ACES -> sRGB bytes (r8, g8, b8), cols x rows."""
        v = self.view
        cam = cam or Cam(page, v)
        if self.cache_stale(cam, page):
            self.build_cache(cam, page)
        else:
            self.refresh_dust(page.u_time, range(self.frame_no % 16, v.rows, 16))
        self.frame_no += 1
        n = v.n
        base = (self.bench[0][:], self.bench[1][:], self.bench[2][:])
        add3, wash3, beam3 = [0.0] * (3 * n), [0.0] * (3 * n), [0.0] * (3 * n)
        self.draw_prism(cam, page, base, add3)
        for m, r, g, b in page.segs:
            self.draw_strip(cam, m, page.wash_z, 1, r * 5.0, g * 5.0, b * 5.0, wash3)
            self.draw_strip(cam, m, 0.0, 0, r, g, b, beam3)
        for m, r, g, b in page.glows:
            self.draw_glow(cam, m, r, g, b, add3)
        add_buf = (add3[0::3], add3[1::3], add3[2::3])
        wash = (wash3[0::3], wash3[1::3], wash3[2::3])
        beam = (beam3[0::3], beam3[1::3], beam3[2::3])
        self.last_beam = beam
        dust = self.dust
        ar, ag, ab = self.alb
        R = list(map(add, map(add, base[0], add_buf[0]), map(add, map(mul, wash[0], ar), map(mul, beam[0], dust))))
        G = list(map(add, map(add, base[1], add_buf[1]), map(add, map(mul, wash[1], ag), map(mul, beam[1], dust))))
        B = list(map(add, map(add, base[2], add_buf[2]), map(add, map(mul, wash[2], ab), map(mul, beam[2], dust))))
        glow = self.bloom(R, G, B)
        if glow:
            R, G, B = (list(map(add, ch, self.upsample(glow[c::3]))) for c, ch in enumerate((R, G, B)))
        return tuple([LUT[k] if k < LUT_N else 255 for k in map(int, map(mul, map(math.sqrt, ch), repeat(LUT_SCALE)))]
                     for ch in (R, G, B))

    def upsample(self, grid):
        """Bilinear, the bloom grid back to cols x rows."""
        v = self.view
        gw = v.gw
        rows = []
        for gj in range(v.gh):
            row = grid[gj * gw:(gj + 1) * gw] + [0.0]
            rows.append([row[x0] + (row[x0 + 1] - row[x0]) * w for x0, w in v.up_x])
        rows.append(rows[-1])
        out = []
        for y0, w in v.up_y:
            a, b = rows[y0], rows[y0 + 1]
            out.extend(map(add, map(mul, a, repeat(1 - w)), map(mul, b, repeat(w))))
        return out


def gauss(sigma):
    r = max(1, int(math.ceil(sigma * 3)))
    w = [math.exp(-0.5 * (k / sigma) ** 2) for k in range(-r, r + 1)]
    s = 0.0
    for x in w:
        s += x
    return r, [x / s for x in w]


def blur_rgb(grid, w, h, sx, sy):
    """Separable Gaussian on an interleaved RGB grid, clamp to edge (the blur passes sample a clamped target)."""
    r, wx = gauss(sx)
    rows = []
    w3 = 3 * w
    for j in range(h):
        row = grid[j * w3:(j + 1) * w3]
        pad = row[:3] * r + row + row[-3:] * r
        acc = [0.0] * w3
        for q, wt in enumerate(wx):
            acc = list(map(add, acc, map(mul, pad[3 * q:3 * q + w3], repeat(wt))))
        rows.append(acc)
    r, wy = gauss(sy)
    out = []
    for j in range(h):
        acc = [0.0] * w3
        for q, wt in enumerate(wy):
            acc = list(map(add, acc, map(mul, rows[min(h - 1, max(0, j + q - r))], repeat(wt))))
        out.extend(acc)
    return out


def down2(grid, w, h):
    """Half the size, 2 x 2 box average (the next mip down)."""
    w2, h2 = (w + 1) // 2, (h + 1) // 2
    out = [0.0] * (3 * w2 * h2)
    for j in range(h2):
        j0, j1 = 2 * j, min(h - 1, 2 * j + 1)
        for i in range(w2):
            i0, i1 = 2 * i, min(w - 1, 2 * i + 1)
            o = 3 * (j * w2 + i)
            for c in range(3):
                out[o + c] = 0.25 * (grid[3 * (j0 * w + i0) + c] + grid[3 * (j0 * w + i1) + c] +
                                     grid[3 * (j1 * w + i0) + c] + grid[3 * (j1 * w + i1) + c])
    return out, w2, h2


def up_rgb(grid, w, h, W, H, f):
    """Bilinear, a grid f times coarser back to W x H cells."""
    xs = [View._lerp_index((i + 0.5) / f - 0.5, w) for i in range(W)]
    out = []
    for j in range(H):
        y0, wy = View._lerp_index((j + 0.5) / f - 0.5, h)
        y1 = min(h - 1, y0 + 1)
        for x0, wx in xs:
            x1 = min(w - 1, x0 + 1)
            for c in range(3):
                a = grid[3 * (y0 * w + x0) + c] + (grid[3 * (y0 * w + x1) + c] - grid[3 * (y0 * w + x0) + c]) * wx
                b = grid[3 * (y1 * w + x0) + c] + (grid[3 * (y1 * w + x1) + c] - grid[3 * (y1 * w + x0) + c]) * wx
                out.append(a + (b - a) * wy)
    return out


# ================================ terminal output ================================
RAMP = " .,:-~=+*vxo%#&W@"
HUD_BG, HUD_FG = (3, 3, 6), (233, 231, 242)          # the page's --room and --ink (l.14-15)
STATUS_ROWS = 2
MIN_W, MIN_H = 40, 16
FPS_CAP = 30


def to_ansi(view, frame, lines):
    r8, g8, b8 = frame
    cols, st = view.cols, view.stride
    out = ["\x1b[H\x1b[48;2;%d;%d;%dm\x1b[38;2;%d;%d;%dm" % (HUD_BG + HUD_FG)]
    for s in lines:
        out.append(s + "\r\n")
    for k in range(view.cell_rows):
        a, b = 2 * k * cols, (2 * k + 1) * cols
        last = None
        for x in range(view.W):
            i = x // st
            cell = (r8[a + i], g8[a + i], b8[a + i], r8[b + i], g8[b + i], b8[b + i])
            if cell == last:
                out.append("\u2580")
            else:
                out.append("\x1b[38;2;%d;%d;%d;48;2;%d;%d;%dm\u2580" % cell)
                last = cell
        if k < view.cell_rows - 1:
            out.append("\r\n")
    return "".join(out)


def to_text(view, frame):
    r8, g8, b8 = frame
    cols, st, n = view.cols, view.stride, len(RAMP) - 1
    rows = []
    for k in range(view.cell_rows):
        a, b = 2 * k * cols, (2 * k + 1) * cols
        s = []
        for x in range(view.W):
            i = x // st
            m = (max(r8[a + i], g8[a + i], b8[a + i]) + max(r8[b + i], g8[b + i], b8[b + i])) / 510
            s.append(RAMP[min(n, int(m * n + 0.5))])
        rows.append("".join(s).rstrip())
    return rows


def status_lines(page, t, W, paused, fps, stride):
    spread = ("%g" % page.spread)
    head = "prism split \u00b7 %s \u00b7 spread %s\u00d7%s" % (page.readout, spread, " \u00b7 reduced motion" if page.still else "")
    extra = "t %.1fs%s%s%s \u00b7 mouse: move aims, drag turns \u00b7 \u2190\u2192 turn \u00b7 \u2191\u2193 aim \u00b7 +/- spread \u00b7 M motion \u00b7 Space \u00b7 Q" % (
        t, " \u00b7 %.0f fps" % fps if fps else "", " \u00b7 half width" if stride == 2 else "", " \u00b7 paused" if paused else "")
    return [(" " + x)[:W].ljust(W) for x in (head, extra)]


# ================================ checks ================================
SOFTBOX_PAGE = (-0.1165, 0.6626, -0.7399)     # the page's checks/hdr-check.mjs: the brightest 0.05% of the 1k HDR


def selftest():
    ok = True

    def report(name, passed, detail):
        nonlocal ok
        ok = ok and passed
        print("%s  %s: %s" % ("PASS" if passed else "FAIL", name, detail))

    def ang(d):
        return math.degrees(math.atan2(d["y"], d["x"]))

    # 1. Snell's law (the page's own contract, AGENTS.md): 30 deg from air into n = 1.5 gives 19.47 deg.
    th = math.radians(30)
    out = refract({"x": math.sin(th), "y": -math.cos(th)}, {"x": 0, "y": 1}, 1, 1.5)
    got = math.degrees(math.asin(out["x"])) if out else float("nan")
    want = math.degrees(math.asin(math.sin(th) / 1.5))
    report("refract(): 30 deg into n 1.5", out is not None and abs(got - want) < 1e-12 and round(got, 2) == 19.47,
           "%.6f deg, Snell %.6f deg" % (got, want))

    # 2. Total internal reflection inside n = 1.5: 50 deg returns None, 40 deg (under the 41.81 deg critical angle) passes.
    tir = refract({"x": math.sin(math.radians(50)), "y": math.cos(math.radians(50))}, {"x": 0, "y": 1}, 1.5, 1)
    ok40 = refract({"x": math.sin(math.radians(40)), "y": math.cos(math.radians(40))}, {"x": 0, "y": 1}, 1.5, 1)
    report("refract(): total internal reflection", tir is None and ok40 is not None and abs(math.asin(ok40["x"]) - math.asin(1.5 * math.sin(math.radians(40)))) < 1e-12,
           "50 deg inside n 1.5 -> %s, 40 deg -> %.4f deg out (critical %.2f deg)" % (
               tir, math.degrees(math.asin(ok40["x"])) if ok40 else float("nan"), math.degrees(math.asin(1 / 1.5))))

    # 3. Minimum deviation through the 60 deg prism: in at i = asin(n sin 30), the ray inside runs parallel to the base
    #    and the deviation is 2 asin(n sin 30) - 60 deg (37.18 deg at n = 1.5).
    box = {"x0": -50, "x1": 50, "y0": -50, "y1": 50}
    v = prism_verts({"x": 0, "y": 0}, 2, 0)
    nrm = outward_normal(v, 0)
    i_min = math.asin(1.5 * math.sin(math.radians(30)))
    a_in = math.atan2(-nrm["y"], -nrm["x"]) + i_min                    # rotate the inward normal by i toward the apex
    d_in = {"x": math.cos(a_in), "y": math.sin(a_in)}
    hit = {"x": (v[0]["x"] + v[1]["x"]) / 2, "y": (v[0]["y"] + v[1]["y"]) / 2}
    res = trace(add2(hit, d_in, -5), d_in, v, 1.5, box)
    inside = res["segs"][0] if not res.get("miss") else None
    dev = math.degrees(math.acos(max(-1.0, min(1.0, dot2(d_in, res["exitDir"]))))) if res.get("exitDir") else float("nan")
    want = math.degrees(2 * i_min) - 60
    flat = abs(inside[1]["y"] - inside[0]["y"]) if inside else 1.0
    report("trace(): minimum deviation, n 1.5", abs(dev - want) < 1e-9 and flat < 1e-12,
           "deviation %.9f deg, 2 asin(0.75) - 60 = %.9f deg, inside ray rises %.1e" % (dev, want, flat))

    # 4. The page's default pose (prism 0 deg, beam 21.7 deg): violet leaves steeper than red, so there is a fan.
    pg = Page(SCRIPT_W, SCRIPT_H)
    pg.light_up()
    exits = [s for s in pg.segs if abs(math.hypot(s[0][4], s[0][5]) - pg.beam_w * 1.6) < 1e-12]
    none = ([1.0] + [0.0] * 15, 0, 0, 0)
    first, last = (exits[0], exits[-1]) if exits else (none, none)       # 400 nm and 700 nm, in WAVES order
    a_v, a_r = math.degrees(math.atan2(first[0][1], first[0][0])), math.degrees(math.atan2(last[0][1], last[0][0]))
    report("default pose: a fan, violet steeper", len(exits) == RAYS and a_v < a_r,
           "%d exit beams, 400 nm at %.3f deg, 700 nm at %.3f deg (fan %.3f deg)" % (len(exits), a_v, a_r, a_r - a_v))

    # 5. prismVerts: equilateral, centred, counter-clockwise; every outward normal points away from the centre.
    worst = 0.0
    ccw = True
    for s_, a_ in ((1, 0), (2.5, 0.7), (0.3, -2.1)):
        c = {"x": 0.4, "y": -1.2}
        vv = prism_verts(c, s_, a_)
        for i in range(3):
            p, q = vv[i], vv[(i + 1) % 3]
            worst = max(worst, abs(math.hypot(q["x"] - p["x"], q["y"] - p["y"]) - s_))
            nn = outward_normal(vv, i)
            if dot2(nn, {"x": (p["x"] + q["x"]) / 2 - c["x"], "y": (p["y"] + q["y"]) / 2 - c["y"]}) <= 0:
                ccw = False
        cx = (vv[0]["x"] + vv[1]["x"] + vv[2]["x"]) / 3 - c["x"]
        cy = (vv[0]["y"] + vv[1]["y"] + vv[2]["y"]) / 3 - c["y"]
        worst = max(worst, abs(cx), abs(cy))
        if cross2({"x": vv[1]["x"] - vv[0]["x"], "y": vv[1]["y"] - vv[0]["y"]}, {"x": vv[2]["x"] - vv[0]["x"], "y": vv[2]["y"] - vv[0]["y"]}) <= 0:
            ccw = False
    report("prismVerts(): equilateral, centred, CCW", worst < 1e-12 and ccw, "side and centre error %.1e over 3 cases" % worst)

    # 6. Wavelength colours and the Cauchy index, by hand: 400 nm (0.4333, 0, 0.65), 550 nm (4/7, 1, 0), 700 nm (1, 0, 0);
    #    n(400 nm, spread 1) = 1.5 + 0.0042 / 0.16 = 1.52625.
    cases = [(400, [(40 / 60) * 0.65, 0, 0.65]), (550, [40 / 70, 1, 0]), (700, [1, 0, 0]), (780, [0.3, 0, 0])]
    err = max(abs(a - b) for nm, want in cases for a, b in zip(wavelength_rgb(nm), want))
    err = max(err, abs(ior_for(400, 1) - 1.52625), abs(ior_for(700, 4) - (1.5 + 0.0168 / 0.49)))
    report("wavelengthRGB() and iorFor()", err < 1e-12, "max error %.1e (n 400 nm %.5f, 700 nm at 4x %.6f)" % (err, ior_for(400, 1), ior_for(700, 4)))

    # 7. The pointer handlers (the page's aim-check contract): mouse hover aims, mouse drag turns only, touch drag does
    #    both, and the aim stays in -0.4..0.4.
    pg = Page(1000, 500)
    pg.pointer_move(100, 125, "mouse", 0)
    hover = pg.aim_target
    pg.pointer_down(100)
    pg.pointer_move(350, 400, "mouse", 0)
    turn, aim_kept = pg.angle_target, pg.aim_target
    pg.end_drag()
    pg.pointer_down(350)
    pg.pointer_move(100, 0, "touch", 0)
    both = (pg.angle_target, pg.aim_target)
    pg.end_drag()
    pg.pointer_move(0, 9999, "pen", 0)
    good = (abs(hover - 0.25) < 1e-15 and abs(turn - 0.25 * math.pi * 1.4) < 1e-15 and aim_kept == hover
            and abs(both[0]) < 1e-15 and both[1] == 0.4 and pg.aim_target == -0.4)
    report("pointer handlers", good, "hover aim %.2f, drag turn %.4f rad (aim kept %.2f), touch back to %.1e with aim %.1f, clamp %.1f" % (
        hover, turn, aim_kept, both[0], both[1], pg.aim_target))

    # 8. The loop: idle 5 s after the last pointer move, the prism rocks with sin(0.25 t) x 0.22; before that it holds.
    pg = Page(1000, 500)
    now = CLOCK0
    pg.pointer_move(500, 250, "mouse", now)
    held = []
    for n in range(300):                       # 10 s at 1/30 s
        now += 1000 / 30
        pg.frame(1 / 30, now)
        held.append(pg.angle_target)
    early = all(a == 0 for a in held[:149])    # 4.97 s: still the target the pointer left
    late = abs(pg.angle_target - math.sin(pg.t * 0.25) * 0.22) < 1e-15 and pg.angle_target != 0
    ease = 1 - math.exp(-(1 / 30) * 7)
    report("loop: idle rocking after 5 s", early and late and abs(pg.t - 10) < 1e-9,
           "held for %d frames, then target %.6f = sin(0.25 t) x 0.22 at t %.3f; ease per frame %.6f" % (
               sum(1 for a in held if a == 0), pg.angle_target, pg.t, ease))

    # 9. The camera: lookAt's quaternion turns -z onto the direction from the swaying camera to the origin.
    worst = 0.0
    for t_ in (0.0, 3.3, 17.0, 61.5):
        pg.t = t_ - 1 / 30
        pg.frame(1 / 30, 1e12)
        m = compose(0, 0, 0, pg.cam_quat, 1, 1, 1)
        cx, cy, cz = pg.cam_pos
        dx, dy, dz = _v3_normalize(-cx, -cy, -cz)
        worst = max(worst, abs(-m[8] - dx), abs(-m[9] - dy), abs(-m[10] - dz), abs(m[1]))      # no roll: x axis level
        worst = max(worst, abs(cx - math.sin(t_ * 0.13) * 0.6), abs(cy - (0.35 + math.sin(t_ * 0.09) * 0.25)))
    report("camera sway and lookAt", worst < 1e-12, "max error %.1e over 4 times" % worst)

    # 10. putSeg: the instance matrix takes the unit strip (0..1 along x) onto the segment, width on its y axis.
    pg = Page(1000, 500)
    pg.put_seg({"x": -1, "y": 0.5}, {"x": 2, "y": -3.5}, [1, 0.5, 0.25], 2, 0.3)
    m, r, g, b = pg.segs[0]
    end = (m[0] + m[12], m[1] + m[13])
    wid = math.hypot(m[4], m[5])
    err = max(abs(end[0] - 2), abs(end[1] + 3.5), abs(m[12] + 1), abs(m[13] - 0.5), abs(wid - 0.3), abs(m[0] * m[4] + m[1] * m[5]))
    report("putSeg(): compose maps the strip onto the segment", err < 1e-12 and (r, g, b) == (2, 1, 0.5),
           "max error %.1e, colour %s" % (err, (r, g, b)))

    # 11. The bench photo keeps its size: with tileRepeat, plane uv x repeat + offset = world / BENCH_TILE + 0.5.
    worst = 0.0
    for w, h in ((1280, 720), (390, 844), (120, 76)):
        pg = Page(w, h)
        sx, sy = pg.bench_scale[0], pg.bench_scale[1]
        for fx in (-0.5, -0.13, 0.0, 0.37, 0.5):
            x, y = fx * sx, fx * sy * 0.7
            u = (x / sx + 0.5) * pg.rep["rx"] + pg.rep["ox"]
            vv = (y / sy + 0.5) * pg.rep["ry"] + pg.rep["oy"]
            worst = max(worst, abs(u - (x / BENCH_TILE + 0.5)), abs(vv - (y / BENCH_TILE + 0.5)))
    report("tileRepeat(): texture coordinate = world / tile + 0.5", worst < 1e-12, "max error %.1e over 3 window shapes" % worst)

    # 12. The baked room: its brightest 0.05% sits where the page's hdr-check.mjs found the softbox in the full HDR, and
    #     the environment turn puts that softbox above the bench, toward the top of the screen.
    st = Studio()
    lum = [0.2126 * r + 0.7152 * g + 0.0722 * b for r, g, b in st.env]
    cut = sorted(lum)[int(len(lum) * 0.9995)]
    sx = sy = sz = 0.0
    for k, val in enumerate(lum):
        if val < cut:
            continue
        y, x = divmod(k, ENV_W)
        u, vv = (x + 0.5) / ENV_W, 1 - (y + 0.5) / ENV_H
        phi, lat = (u - 0.5) * 2 * math.pi, (vv - 0.5) * math.pi
        sx += math.cos(lat) * math.cos(phi)
        sy += math.sin(lat)
        sz += math.cos(lat) * math.sin(phi)
    d = _v3_normalize(sx, sy, sz)
    off = math.degrees(math.acos(min(1.0, sum(a * b for a, b in zip(d, SOFTBOX_PAGE)) / math.sqrt(sum(a * a for a in SOFTBOX_PAGE)))))
    world = (d[0], -d[2], d[1])
    back = env_from_world(*world)
    err = max(abs(a - b) for a, b in zip(back, d))
    report("baked room: softbox where the page found it", off < 1.5 and world[1] > 0.5 and world[2] > 0.5 and err < 1e-12,
           "(%.4f, %.4f, %.4f), %.2f deg from (%.4f, %.4f, %.4f); world (%.2f, %.2f, %.2f)" % (d + (off,) + SOFTBOX_PAGE + world))

    # 13. The picture: at the default pose the beam layer reaches the right edge with red above violet (violet bends
    #     more), the bench stays dark, and the frame has the size asked for.
    view = View(120, 38)
    pg = Page(view.PW, view.rows)
    pg.frame(1 / 30, CLOCK0)
    rd = Renderer(view, st)
    r8, g8, b8 = rd.render(pg)
    br, _bg, bb = rd.last_beam
    wr = wb = sr = sb = 0.0
    for j in range(view.rows):
        for i in range(view.cols - 12, view.cols):
            k = j * view.cols + i
            wr += br[k] * j
            sr += br[k]
            wb += bb[k] * j
            sb += bb[k]
    red_row = wr / sr if sr else float("nan")
    blue_row = wb / sb if sb else float("nan")
    top_left = [max(r8[k], g8[k], b8[k]) for k in range(6 * view.cols) if k % view.cols < 12]
    report("render: fan order on screen, dark bench", len(r8) == view.n == 120 * 76 and red_row < blue_row and max(top_left) < 90,
           "beam light at the right edge: red centred on row %.1f, blue on row %.1f (rows count down); top-left max %d of 255" % (
               red_row, blue_row, max(top_left)))

    # 14. Keys: Home, End, F-keys, Shift+arrows and a sequence split across two reads never read as Esc; arrows,
    #     letters and mouse reports come through.
    global _pending, _pending_at
    rfd, wfd = os.pipe()
    got = []
    try:
        for chunk in (b"\x1b[H\x1bOH\x1bOP\x1b[11~\x1b[1;2A\x1b[Ax", b"\x1b[1", b"5~q\x1b[<35;10;5M\x1b[<0;10;5m"):
            os.write(wfd, chunk)
            got += read_keys(rfd)
        os.write(wfd, b"\x1b")
        got += read_keys(rfd)
        time.sleep(ESC_WAIT + 0.05)
        got += read_keys(rfd)
    finally:
        os.close(rfd)
        os.close(wfd)
        _pending, _pending_at = "", 0.0
    want = ["up", "x", "q", ("mouse", 35, 10, 5, True), ("mouse", 0, 10, 5, False), "esc"]
    report("read_keys(): special keys never quit", got == want, "%r" % (got,))

    # 15. js_round and toFixed (the readout): halves go up in Math.round, away from zero in toFixed, on the exact double.
    cases = [js_round(2.5) == 3, js_round(-2.5) == -2, js_round(0.49999999999999994) == 0, js_round(-0.4) == 0,
             to_fixed(1.005, 2) == "1.00", to_fixed(2.5, 0) == "3", to_fixed(1.5345, 3) == "1.534", to_fixed(21.7, 0) == "22"]
    report("Math.round and toFixed", all(cases), "%d of %d cases" % (sum(cases), len(cases)))
    return 0 if ok else 1


# ================================ terminal input ================================
MOUSE_ON = "\x1b[?1000h\x1b[?1003h\x1b[?1006h"      # SGR reports for clicks and pointer motion (the page's pointermove)
MOUSE_OFF = "\x1b[?1003l\x1b[?1000l\x1b[?1006l"
MOUSE_RE = re.compile(r"\x1b\[<(\d+);(\d+);(\d+)([Mm])")
ESC_PREFIX_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*|O)")      # a sequence cut off mid-way
CSI_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*[@-~]|O.)")          # any complete CSI or SS3 key sequence
ARROWS = {"A": "up", "B": "down", "C": "right", "D": "left"}
ESC_WAIT = 0.25                    # how long a cut-off sequence may wait for its end before it is dropped
TURN_KEY = 1 / 40                  # Left/Right: a drag of 1/40 of the window, the page's drag rule (pi x 1.4 x dx / width)
AIM_KEY = 0.05                     # Up/Down: the aim target moves by 0.05 of the window height (kept in -0.4..0.4)
_pending, _pending_at = "", 0.0    # unfinished escape sequence carried over to later reads, and when it began


def read_keys(fd):
    """Keys pressed since the last frame (case kept; arrows as "up", "down", "left", "right"), plus
    ("mouse", b, x, y, down) for SGR mouse events."""
    global _pending, _pending_at
    fresh = ""
    while select.select([fd], [], [], 0)[0]:
        chunk = os.read(fd, 64)
        if not chunk:
            break
        fresh += chunk.decode(errors="ignore")
    now = time.monotonic()
    carried = _pending
    data, _pending = carried + fresh, ""
    keys, i = [], 0
    while i < len(data):
        if data[i] == "\x1b":
            if data[i + 1:i + 2] in ("[", "O") and data[i + 2:i + 3] in ("A", "B", "C", "D") and data[i + 2:i + 3]:
                keys.append(ARROWS[data[i + 2]])         # plain arrows; Shift/Ctrl+arrows carry a ;2 and fall to CSI_RE
                i += 3
                continue
            m = MOUSE_RE.match(data, i)
            if m:
                keys.append(("mouse", int(m[1]), int(m[2]), int(m[3]), m[4] == "M"))
                i = m.end()
                continue
            if ESC_PREFIX_RE.fullmatch(data, i):   # cut off mid-sequence: wait for the rest over the next reads,
                since = _pending_at if carried and i == 0 else now
                if now - since < ESC_WAIT:          # and drop it if it never comes: never read it as Esc
                    _pending, _pending_at = data[i:], since
                break
            if data.startswith("\x1b[<", i):   # malformed mouse report: skip it, never treat it as Esc
                i += 3
                continue
            m = CSI_RE.match(data, i)          # Home, End, PageUp, F-keys, Shift+arrows...: ignore, don't quit
            if m:
                i = m.end()
                continue
            keys.append("esc")
        else:
            keys.append(data[i])
        i += 1
    return keys


def handle_key(pg, k, now):
    """Apply one key to the page; True if it quits. Keys stand in for the page's pointer and Spread slider."""
    if k in ("q", "Q", "esc"):
        return True
    if k in ("left", "right"):                 # a short drag, through the page's own pointer handlers
        x0 = pg.inner_w / 2
        pg.pointer_down(x0)
        pg.pointer_move(x0 + pg.inner_w * TURN_KEY * (1 if k == "right" else -1), pg.inner_h / 2, "mouse", now)
        pg.end_drag()
    elif k in ("up", "down"):                  # a hover at the height that aims the light one step up or down
        aim = clamp(pg.aim_target + (AIM_KEY if k == "up" else -AIM_KEY), -0.4, 0.4)
        pg.pointer_move(pg.last_x, (0.5 - aim) * pg.inner_h, "keyboard", now)
    elif k in ("+", "=", "-", "_"):            # the Spread range input, one step
        v = pg.spread + (SPREAD_STEP if k in ("+", "=") else -SPREAD_STEP)
        pg.set_spread(min(SPREAD_MAX, max(SPREAD_MIN, v)))
    elif k in ("m", "M"):                      # prefers-reduced-motion on / off
        pg.still = not pg.still
    return False


def live(args):
    # Everything is built before the terminal changes, so nothing here can strand it.
    studio = Studio()
    W0, rows0 = scene_size()
    view0 = View(max(W0, 1), max(rows0, 1))
    pg = make_page(args, view0)
    out = sys.stdout
    fd = sys.stdin.fileno()
    old = None
    if termios and sys.stdin.isatty():
        old = termios.tcgetattr(fd)

    def enter():
        if old:
            tty.setcbreak(fd)
        out.write("\x1b[?1049h\x1b[?25l\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG + (MOUSE_ON if old else ""))
        out.flush()

    def leave():
        if old:
            termios.tcsetattr(fd, termios.TCSADRAIN, old)
        out.write((MOUSE_OFF if old else "") + "\x1b[0m\x1b[2J\x1b[?25h\x1b[?1049l")
        out.flush()

    redraw, suspend = [False], [False]

    def on_suspend(signum, frame):            # Ctrl+Z: only note it; the loop suspends between frames
        suspend[0] = True

    def do_suspend():                         # give the shell a clean terminal, take it back on fg
        suspend[0] = False
        leave()
        signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        os.kill(os.getpid(), signal.SIGTSTP)  # stops here until the shell resumes us
        signal.signal(signal.SIGTSTP, on_suspend)
        enter()
        redraw[0] = True

    if old and hasattr(signal, "SIGTSTP"):
        signal.signal(signal.SIGTSTP, on_suspend)
    enter()
    view, rd, size, paused, stride = None, None, None, False, 1
    fps, slow, quick, frames, acc = 0.0, 0, 0, 0, 0.0
    t0 = time.monotonic()
    last = t0
    try:
        while True:
            if suspend[0]:
                do_suspend()
            now = time.monotonic()
            dt, last = now - last, now
            now_ms = CLOCK0 + (now - t0) * 1000           # performance.now()
            W, rows = scene_size()
            if (W, rows) != size or redraw[0] or (view and view.stride != stride):
                size, redraw[0] = (W, rows), False
                out.write("\x1b[0m\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG)
                view = View(W, rows, stride) if W >= MIN_W and rows >= MIN_H - STATUS_ROWS else None
                if view:
                    rd = Renderer(view, studio)
                    pg.resize(view.PW, view.rows)          # the page's window resize handler
                last = time.monotonic()                    # building the tables is not scene time
            for k in read_keys(fd) if old else []:
                if isinstance(k, tuple):
                    _, b, x, y, down = k
                    if not view or b & 64:                 # the wheel does nothing on the page
                        continue
                    cx = min(view.PW, max(0.0, x - 0.5))                     # clientX, clientY in the page's window
                    cy = min(view.rows, max(0.0, (y - 1 - STATUS_ROWS + 0.5) * 2))
                    if b & 32:
                        pg.pointer_move(cx, cy, "mouse", now_ms)
                    elif down and b & 3 == 0:
                        pg.pointer_down(cx)
                    elif not down:
                        pg.end_drag()
                    continue
                if k == " ":
                    paused = not paused
                elif handle_key(pg, k, now_ms):
                    return 0
            if not view:
                out.write("\x1b[H\x1b[38;2;255;255;255mMake the terminal at least %dx%d." % (MIN_W, MIN_H))
                out.flush()
                time.sleep(0.3)
                continue
            if paused:
                pg.light_up()                              # Spread and aim keys still show while paused
            else:
                pg.frame(dt, now_ms)
            frame = rd.render(pg)
            out.write(to_ansi(view, frame, status_lines(pg, pg.t, W, paused, fps, stride)))
            out.flush()
            spent = time.monotonic() - now
            frames += 1
            acc += max(spent, 1 / FPS_CAP)
            if acc >= 0.5:
                fps, frames, acc = frames / acc, 0, 0.0
                # Below 12 fps the picture is drawn at half width; above 22 it goes back.
                slow = slow + 1 if fps < 12 else 0
                quick = quick + 1 if fps > 22 else 0
                if stride == 1 and slow >= 2:
                    stride, slow = 2, 0
                elif stride == 2 and quick >= 4:
                    stride, quick = 1, 0
            time.sleep(max(0.0, 1 / FPS_CAP - spent))
    except KeyboardInterrupt:
        return 0
    finally:
        if old and hasattr(signal, "SIGTSTP"):
            signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        leave()


# ================================ main ================================
def parse_args(argv):
    ap = argparse.ArgumentParser(description="A glass prism on a concrete bench splitting a white beam into a rainbow, "
                                             "in the terminal.")
    ap.add_argument("--at", type=float, metavar="T", help="print one plain-text frame at T seconds and exit")
    ap.add_argument("--spread", type=float, default=SPREAD_DEFAULT, metavar="X",
                    help="the page's Spread slider, %g to %g in steps of %g (default %g)" % (SPREAD_MIN, SPREAD_MAX, SPREAD_STEP, SPREAD_DEFAULT))
    ap.add_argument("--reduced-motion", action="store_true", help="as prefers-reduced-motion: no rocking, no sway, no dust drift")
    ap.add_argument("--seed", type=int, help="--at and --dump: replay the seeded pointer session (the twin check's, seed %d)" % SEED)
    ap.add_argument("--dump", type=int, metavar="FRAMES", help="print the page logic as JSON lines for FRAMES frames")
    ap.add_argument("--selftest", action="store_true", help="run the self-checks (exit 0 pass, 1 fail)")
    ap.add_argument("--selftest-control", action="store_true", help="self-checks with Snell's law broken: must exit 1")
    ap.add_argument("--bench", type=int, metavar="FRAMES", help=argparse.SUPPRESS)
    ap.add_argument("--bake", nargs=3, metavar=("HDR_B64", "DIFF_BMP", "NOR_BMP"), help=argparse.SUPPRESS)
    args = ap.parse_args(argv)
    k = (args.spread - SPREAD_MIN) / SPREAD_STEP
    if not SPREAD_MIN <= args.spread <= SPREAD_MAX or abs(k - round(k)) > 1e-9:
        ap.error("--spread must be %g to %g in steps of %g" % (SPREAD_MIN, SPREAD_MAX, SPREAD_STEP))
    return args


def scene_size():
    W, H = shutil.get_terminal_size((100, 40))
    return W, H - STATUS_ROWS


def write_safely(text):
    try:
        sys.stdout.write(text)
        sys.stdout.flush()
    except BrokenPipeError:
        devnull = os.open(os.devnull, os.O_WRONLY)
        os.dup2(devnull, sys.stdout.fileno())


def make_page(args, view):
    pg = Page(view.PW, view.rows, still=args.reduced_motion)
    pg.set_spread(args.spread)
    return pg


def run_to(pg, T, seed):
    """Step the page from load to T seconds: 1/30 s frames and no input, or the seeded session's frames and events."""
    now, t = CLOCK0, 0.0
    script = make_script(seed, 100000) if seed is not None else None
    n = 0
    while t + 1e-9 < T:
        if script:
            delta, evs = script[n]
            delta = min(delta, T - t)
            n += 1
        else:
            delta, evs = min(1 / 30, T - t), []
        now += delta * 1000
        for ev in evs:
            if ev[0] == "resize":
                continue                    # the terminal decides the size
            if ev[0] in ("move", "down"):   # the script's pointer is in a 1280 x 720 window: scale it to this one
                ev = (ev[0], ev[1] * pg.inner_w / SCRIPT_W) + ((ev[2] * pg.inner_h / SCRIPT_H, ev[3]) if ev[0] == "move" else ())
            apply_event(pg, ev, now)
        pg.frame(delta, now)
        t += delta
    if t == 0:
        pg.frame(0, now)
    return t


def bench(frames, args):
    W, rows = scene_size()
    studio = Studio()
    for stride in (1, 2):
        t0 = time.perf_counter()
        view = View(W, rows, stride)
        rd = Renderer(view, studio)
        pg = make_page(args, view)
        run_to(pg, 8.0, args.seed)
        rd.render(pg)
        build = time.perf_counter() - t0
        tim = {"page": 0.0, "render": 0.0, "encode": 0.0}
        t0 = time.perf_counter()
        now = CLOCK0 + 8000
        for _ in range(frames):
            a = time.perf_counter()
            now += 1000 / 30
            pg.frame(1 / 30, now)
            b = time.perf_counter()
            frame = rd.render(pg)
            c = time.perf_counter()
            to_ansi(view, frame, status_lines(pg, pg.t, W, False, 0, stride))
            d = time.perf_counter()
            for key, val in zip(tim, (b - a, c - b, d - c)):
                tim[key] += val
        total = time.perf_counter() - t0
        print("%dx%d stride %d: %.1f fps (%s ms per frame; %d beams, %d glows; first frame and tables %.0f ms)" % (
            W, rows + STATUS_ROWS, stride, frames / total, ", ".join("%s %.1f" % (k, v / frames * 1000) for k, v in tim.items()),
            len(pg.segs), len(pg.glows), build * 1000))


def main():
    args = parse_args(sys.argv[1:])
    global CONTROL
    if args.selftest or args.selftest_control:
        if args.selftest_control:
            CONTROL = True
            print("control run: refract() swaps n1 and n2 (Snell's law inverted), the checks must fail")
        return selftest()
    if args.bake:
        write_safely(bake(*args.bake))
        return 0
    if args.dump is not None:
        write_safely("\n".join(dump(args.dump, SEED if args.seed is None else args.seed)) + "\n")
        return 0
    if args.bench:
        bench(args.bench, args)
        return 0
    if args.at is not None:
        W, rows = scene_size()
        if W < MIN_W or rows < MIN_H - STATUS_ROWS:
            print("Make the terminal at least %dx%d." % (MIN_W, MIN_H))
            return 0
        view = View(W, rows)
        pg = make_page(args, view)
        t = run_to(pg, max(0.0, args.at), args.seed)
        frame = Renderer(view, Studio()).render(pg)
        text = [s.rstrip() for s in status_lines(pg, t, W, False, 0, 1)] + to_text(view, frame)
        write_safely("\n".join(text) + "\n")
        return 0
    return live(args)


# ================================ STUDIO DATA ================================
# Generated by --bake (see the STUDIO section): the page's textures/studio_small_03_1k.hdr.b64.txt (Poly Haven
# "Studio Small 03", CC0) and textures/brushed_concrete_diff_2k.jpg, brushed_concrete_nor_gl_1k.jpg (Poly Haven
# "Brushed Concrete", CC0). PNG Sub filter, zlib, base64.
ENV_DATA = """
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
0zLsju/+BSpfzus=
"""
ALBEDO_DATA = """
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
54JmWyT1yrGmg5jk/wPomh7b
"""
NORMAL_DATA = """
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
jvSeng9mqDhmvFPGbXs2Xx3qjjSfS7Pxooa4OAJ8xZzpUjTTKWuOHEuPhXI9JA8np1NrSgnmf05Om9TbWSem9hLKsJayQm81oJYZ
ZUknWv0dnJiLwoil93tln0O9XrQb19uGwSl45onhO+XZ6Ql0J/5OBikzPMqnS1m6Yg5hcKbRmXqt77iVC0laA11HqKf6K294766T
ms07wT7f8QLOVL7Olnd8gj2giNjOZLAVShiraUb82aiFogi0eg1Q6tOp+X0+kd/fg6uZm5jX6e/+PjfM3iMLqNyveG/I5NucVZ0o
mvNbvS6UBQ2VS5HvKnx3xLrmU0x/Jxx1l8U1MniGfSeG5Xxs1wKu6EdA/Ydvc8hth94BPwetuw8S8X7+eb3ltRXX5DPDbXorVo53
EGgOgWoV628sQLwTFqPFkTA/x/Ygh7o8j6fxjBhpYBfcmpMSMShFKjmOasR9/3rO+e1bZNmhNyMLgaN5RA8ifOBW9Z51vTlPCsyw
rs9/986sfNfplJq6VrBIi4cTi8ml6NOnigCxsJ2Yd1TypX3UtJGY0a66w8Xdt7nMYZ4QH06X6vmsKb7vY/j7F6dOneM6zWzHu4j7
ejyOI+udgXxhkN655RFy6D3iUoED3S/vFtC77KVbVE1C7ySQtuPjp9bZaezoNuDEb9UI9H4wVo7MtKo0KFnv8uKcSVd7XXhpxmxF
5FcxEwlh0U7KfIAnfRzneeS7xjG5xC1oBp7t6XM0aQ1YylO5A3k42ZOUAN6p5U5AOXPhfIZzhK7FGSfXd9/vyMn5/wEG/Ox0
"""


if __name__ == "__main__":
    sys.exit(main())
