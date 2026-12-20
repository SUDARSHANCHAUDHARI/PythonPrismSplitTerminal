# PythonPrismSplitTerminal

**Web version:** https://prismsplit.three.sudarshantechlabs.com

![License: MIT](https://img.shields.io/badge/license-MIT-green) ![Python 3](https://img.shields.io/badge/python-3-blue) ![Terminal](https://img.shields.io/badge/platform-terminal-lightgrey)

> A glass prism on a concrete bench in a dark studio, splitting a white beam into a ray-traced rainbow, drawn in the terminal with 24-bit colour upper half blocks (two square pixels per cell).

PythonPrismSplitTerminal is the terminal version of the ThreeJS PrismSplit. One beam of white light crosses a photographed concrete bench, enters a glass prism and fans out into the spectrum. Every frame, 40 wavelengths from 400 to 700 nm are traced through the prism with Snell's law, a wavelength-dependent refractive index and total internal reflection. Move the mouse to change the beam's angle, drag to turn the prism, and widen the fan with the Spread keys. It is a single Python file with no dependencies.

## Overview

`prismsplit.py` runs the same scene logic as the three.js page, ported line for line from its twin, [ThreeJSPrismSplit](https://github.com/SUDARSHANCHAUDHARI/ThreeJSPrismSplit): the optics block (`cross2` to `tileRepeat`, lines 88-178), the 40 wavelengths and their colour sum (lines 401-404), `resize` (lines 429-452), the pointer handlers and the Spread input (lines 457-488), `putSeg`, `putGlow` and `lightUp` (lines 495-551), and the animation loop (lines 555-571). It also ports the three.js r170 methods those call, with the same operation order: `Quaternion.setFromAxisAngle`, `Matrix4.compose`, `Matrix4.lookAt` and `Quaternion.setFromRotationMatrix`. The page draws no random numbers. The twin check drives both sides with one seeded pointer session (mulberry32, seed 20261220) and compares every frame.

Each terminal cell is an upper half block `▀` with its own top and bottom colour, so every cell holds two square pixels and the frame reads as a small picture rather than letters. The room and the bench are the page's own textures, baked into the file: the 1024 x 512 studio HDR box-filtered to 128 x 64 (RGBE), and the concrete colour and normal photos at 128 x 128.

## Features

- Real 2D ray optics, ported: Snell's law at each face, total internal reflection with up to 4 bounces, and Cauchy's equation n = 1.5 + 0.0042 x spread / λ² (line 129).
- 40 wavelengths from 400 to 700 nm (lines 282, 401), coloured after Dan Bruton (lines 159-169). Inside the prism each carries 1.1 / max(colour sum) of the white, so together they add back up to white (line 533).
- The beam aims 55% along the prism's left face at 21.7° + aim x 0.9 rad (lines 517-518), about the minimum-deviation angle for this glass.
- Strips as on the page: the white beam at 1.25, inside the glass at kIn x 1.6, out of the glass at kIn x 7 and 1.6 x the width, a glow of kIn x 6 where each colour reaches the edge, and a white glow of 1.4 at the source (lines 522-540).
- The beam shader: core e^(-9a²) + 0.35 e^(-1.6a²) across the strip, drifting dust 0.7 + 0.5 x value noise, soft ends (lines 308-314). The wash on the bench: e^(-6a²) x the concrete's colour x 5 (lines 361-365). The glows: e^(-4r²) (line 389).
- Camera: 32° vertical field of view at z = 12 (lines 223-225), swaying x = 0.6 sin(0.13 t), y = 0.35 + 0.25 sin(0.09 t) and looking at the origin (lines 566-568).
- Prism side min(0.26 x view width, 0.42 x view height), beam width 0.07 x side (lines 440-441). Extruded 0.9 x side deep with a bevel of 0.02 / 0.015 x side (lines 273-274). It stands on the bench at `benchZ(side)` (line 171).
- Idle for 5 s and the prism rocks on its own: sin(0.25 t) x 0.22 (line 560). Every frame eases angle and aim by 1 - e^(-7 dt), with dt capped at 0.05 s (lines 556-563).
- Spread 1 to 10 in steps of 0.5, default 4 (line 69). The page's live readout (prism angle, beam angle, index range, line 550) is the first status line.
- Glass: `MeshPhysicalMaterial` with transmission 1, thickness 1.2, IOR 1.5, roughness 0.04, clearcoat 1 at roughness 0.03 (lines 255-257). Faint white edge lines at opacity 0.32 (line 267).
- Light: the Poly Haven "Studio Small 03" HDR at environment intensity 0.06, turned by π/2 so its ceiling faces the camera (lines 203-204). Bloom 0.85 / 0.55 / 0.18 (line 421), ACES filmic at exposure 1 (lines 189-190).
- Reduced motion: `--reduced-motion` or `M`, as the page's `prefers-reduced-motion`. The dust, the rocking and the camera sway stop.
- Follows the terminal size and rebuilds its tables on resize, down to a 40 × 16 minimum. The frame loop is capped at 30 fps, and drops to half width if it falls under 12 fps.
- A snapshot mode (`--at`) that prints one plain-text frame and exits, with the size settable through `COLUMNS` and `LINES`.

## Usage

```sh
git clone https://github.com/SUDARSHANCHAUDHARI/PythonPrismSplitTerminal.git
cd PythonPrismSplitTerminal
python3 prismsplit.py
```

The picture fills the terminal and follows it when you resize the window. Quit with `Q`, `Esc` or `Ctrl-C`; the terminal is restored on the way out. Tip: shrink the terminal font (`Cmd -`) for more detail.

## Keys

- mouse move: aims the light (the page's hover)
- mouse drag: turns the prism (the page's drag); the wheel does nothing
- `Left` / `Right`: turn the prism, a drag of 1/40 of the window through the page's own handlers (0.11 rad)
- `Up` / `Down`: aim the light 0.05 of the window up or down, kept in -0.4..0.4 as on the page
- `+` / `-` (also `=` / `_`): Spread +/- 0.5, kept in 1..10
- `M`: reduced motion on / off
- `Space`: pause / resume
- `Q` or `Esc`: quit

## Options

- `--spread X`: the page's Spread slider, 1 to 10 in steps of 0.5 (default 4).
- `--reduced-motion`: as the page under `prefers-reduced-motion`.
- `--at T` runs the page from load to T seconds in 1/30 s frames with no input and prints one plain-text frame: 2 status lines plus the picture as an ASCII ramp, no escape codes.
  ```sh
  python3 prismsplit.py --at 3
  ```
- `--seed N`: with `--at` or `--dump`, replays the seeded pointer session the twin check uses (moves, drags, touches, Spread changes, reduced motion on and off, an idle stretch) instead of no input.
- The frame size follows the terminal. Set `COLUMNS` and `LINES` to pick a size, for example `COLUMNS=120 LINES=40 python3 prismsplit.py --at 3`. The smallest size is 40 × 16.
- `--selftest`, `--selftest-control`, `--dump FRAMES` (JSON lines for the twin).
- Hidden: `--bench N`, and `--bake HDR_B64 DIFF_BMP NOR_BMP` (regenerates the embedded studio data from the page's textures; the STUDIO section in the file says how to make the two BMPs).

## Requirements

- Python 3, standard library only. Nothing to install.
- A terminal with truecolor (24-bit) support, such as iTerm2, Kitty, WezTerm, Ghostty or Windows Terminal.
- The keys and mouse need a POSIX terminal (macOS or Linux). Elsewhere the scene runs without them.

## How It Works

- **Scene logic.** The page's optics block, `resize`, pointer handlers, Spread input, `putSeg`, `putGlow`, `lightUp` and loop body are ported line for line. `checks/js-twin.mjs` runs the page's own code next to them for 900 frames of the seeded session and compares 2,595,915 values: the largest difference is 1.0e-13. Nothing here is chaotic (no contacts, no bounce physics), so the port calls Python's own `math` functions and no pinned maths are needed.
- **Bench.** Each pixel's ray meets the bench plane at `benchZ(side)`. Texture coordinate = world / 8 + 0.5 (`tileRepeat`), and the concrete is lit only by the room. Its colour × the cosine-weighted radiance around its normal-mapped normal (order-2 spherical harmonics of the HDR) × 0.06. The normal and colour photos are 128 x 128 here: the bench is about 11 pixels per unit at 120 x 40, so the 8-unit tile needs no more.
- **Glass.** The prism is the extruded triangle, its walls pushed out by the bevel size. Each pixel's ray is clipped against its five planes. Where it hits: the bench seen through the glass (the view ray refracted at IOR 1.5, stepped 1.2 units, and read off the screen, as r170's transmission does) × (1 − Fresnel). On top of that, the room reflected in the base and clear-coat layers (r170's `DFGApprox`, `F_Schlick`). The edge lines are depth-tested against the glass. The rounded bevel's facets are not modelled, so the softbox's thin highlight along them does not show.
- **Light.** Each beam segment is drawn from the matrix and colour the page hands to `setMatrixAt` / `setColorAt`. The strips are box-filtered across one pixel so a 2-pixel-wide beam keeps its core. The dust noise is refreshed a sixteenth of the rows per frame: it drifts about 0.01 pixel a frame.
- **Bloom and tone.** The bright pass (luminance over 0.18) is blurred at each mip's width on grids of 4 x 4 pixels and coarser, then added back. The mip sizes and weights come from three.js r184's `UnrealBloomPass` (the r170 file is not on this machine), scaled from a 1080-pixel-high canvas. Then ACES filmic and sRGB, through a per-channel curve that is exact on greys.
- **Speed.** Uncapped, on an M4 Pro: 32.8 fps at 120 × 40 and 56.4 fps at half width; 13.2 fps at 200 × 60 (24.6 at half width). The live program is capped at 30 fps.

## Checks

```sh
python3 -B prismsplit.py --selftest            # exit 0, 15 PASS lines, under 1 s
python3 -B prismsplit.py --selftest-control    # exit 1: refract() swaps n1 and n2
node checks/js-twin.mjs                        # exit 0, about 2 s
node checks/js-twin.mjs --control              # exit 1: the page's Spread starts at 4 + 1e-6
```

`checks/js-twin.mjs` needs the twin checked out at `../../ThreeJS/ThreeJSPrismSplit`, with three.js r170 in its `checks/vendor/` (that repo's AGENTS.md says how to fetch it), and Node 18 or newer.

## Tech Stack

- **Language**: Python 3, standard library only — no `pip install`, no `requirements.txt`
- **Rendering**: 24-bit ANSI escape codes, one upper half block `▀` per cell with separate top and bottom colours
- **Input**: `termios` and `tty` for cbreak-mode keys and SGR mouse reports, both optional — without them (Windows) the scene runs without keys
- **Maths**: 2D ray optics with Snell's law, total internal reflection and Cauchy dispersion, ray-plane glass with Fresnel and screen-space transmission, spherical-harmonic irradiance, Gaussian bloom, ACES tone mapping, ported or matched to the three.js twin
- **Build**: none

## License

MIT © 2026 Sudarshan Kishor Chaudhari (SudarshanTechLabs) — see [LICENSE](LICENSE).

The studio HDR and the concrete photos baked into `prismsplit.py` are from [Poly Haven](https://polyhaven.com/) under CC0.

---

## About

I'm Sudarshan Kishor Chaudhari, a Senior Quality Engineer, Test Automation specialist, and AI systems builder based in Bangkok, Thailand.

I have 13+ years of experience in software quality engineering, working across SaaS, fintech, gaming, web, mobile, cloud, and digital signage platforms. My background combines hands-on test automation with QA leadership, test strategy, CI/CD, release quality, production investigation, and cross-platform validation.

Alongside my professional QA career, I run [SudarshanTechLabs](https://sudarshantechlabs.com/), my independent engineering and product lab where I design, build, test, and ship software across Android, web, AI, cybersecurity, developer tooling, and cross-platform applications.

### What I work on

- ⚙️ **Quality Engineering & Test Automation** — Playwright, Selenium, Cypress, Appium, API testing, automation frameworks, end-to-end testing, CI/CD, release gates, GitHub Actions, risk-based testing, and production validation
- 🤖 **AI Systems & Automation** — AI agents, multi-agent orchestration, MCP servers, AI-assisted QA, prompt tooling, developer workflows, automation systems, and Claude Code plugins
- 📱 **Mobile & Cross-Platform Applications** — Android applications built with Kotlin and Jetpack Compose, Google Play releases, automated build and publishing pipelines, and cross-platform development spanning iOS, web, Windows, and macOS
- 🌐 **Web Applications & Platforms** — Full-stack applications using Next.js, TypeScript, Firebase, Cloudflare, REST APIs, and modern web infrastructure
- 🛠️ **Developer Tooling & CLI Engineering** — Rust, Python, TypeScript, CLI utilities, multi-repository tooling, build automation, release tooling, and engineering productivity systems
- 🛡️ **Cybersecurity & Observability** — Threat detection, log analysis, security auditing, vulnerability assessment, monitoring, and security-focused developer tools
- 📺 **Digital Signage & Device Platforms** — Content validation, playback testing, device compatibility, production investigation, monitoring, and QA across diverse hardware and operating-system environments

My work sits at the intersection of quality engineering, automation, AI, and software development. I approach products with a QA mindset from the beginning: understanding failure modes, designing for testability, automating repetitive work, and building release confidence into the engineering process.

Through SudarshanTechLabs, I also build products and tools from idea to production, covering architecture, development, testing, CI/CD, automation, monitoring, and ongoing maintenance.

🌐 [sudarshantechlabs.com](https://sudarshantechlabs.com/) · 💼 [LinkedIn](https://linkedin.com/in/sudarshan-chaudhari) · 🐙 [GitHub](https://github.com/SUDARSHANCHAUDHARI) · ✉️ [sunny.sudarshan@gmail.com](mailto:sunny.sudarshan@gmail.com)
