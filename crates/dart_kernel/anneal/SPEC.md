# DART-PSM v1.2 Kernel Formal Verification Specification & Attestation (Google Anneal Profile v1)

This document records the formal specification, proof architecture, and final machine-checked verification attestation for `crates/dart_kernel` (v1.2) using **Google Anneal** (`cargo-anneal v0.2.0-alpha.19`, Lean 4.35.0 MIR verification, **Profile v1 — Scalar Profile**).

---

## 1. Verification Attestation Summary (`receipt.json`)

| Field | Verified Value |
| :--- | :--- |
| **Verdict** | **`[OK] CRATE VERIFIED`** (`status: "crate_verified"`, **36/36** required crate bodies — all **8/8** public functions + 28 const/generated items) |
| **Receipt Schema** | Receipt v3 (`schema_version: 3`, `scope: { "kind": "crate" }`) |
| **Taint & Spec Warnings** | `taint_reasons: []`, `spec_warnings: []`, **0 `sorry`** (`sorryDeclarations: []`) |
| **Containment** | `linux_bwrap` (**ExecSeal Tier 1**, WSL2 Ubuntu-24.04) |
| **Toolchain** | `cargo-anneal v0.2.0-alpha.19`, Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), target `x86_64-unknown-linux-gnu` |
| **Independent Replay Kernel** | `con-ron` (`replay: true`, `exactType: true`, **4,664** replayed kernel declarations, **15.9 s** audit) |
| **Axioms** | `[Classical.choice, Quot.sound, propext]` (standard Lean 4 core axioms only; no `sorryAx` or custom axioms) |
| **Verification Timing** | `470 ms` Rust MIR capture, `165,617 ms` proof elaboration & independent audit (`166,147 ms` total) |
| **Verified Source (`src/lib.rs`) SHA-256** | `27f4b47a14363388db4b941a565c88576ebc64ae3ca154bc767313d1e4e46290` (bit-exact match with Windows workspace `crates/dart_kernel/src/lib.rs`) |
| **Request Digest (`request.json`)** | `ca126e8c24d6083e62b2de463d5e7ca748f7dedaa73238f620aafff169cfed25` |
| **Capture Digest** | `1942a075122252a9eb5b472727e794e0bbd11bcd59fb4d58d3c4a6d4055c82d2` |
| **Spec Manifest Digest (`Spec.lean`)** | `96f30ce57ba35ea82d10b29fbd472e3c19b6d07a6cd159af92d9b42627c56175` |
| **Model Manifest Digest** | `b177c9e8b7f5a15bf7cbaa4dc18253e27f3b8486a2b2a48f87cae434517f1977` |

> **Scope Caveat (Stage 0 Alpha):** Anneal `v0.2.0-alpha.19` operates over experimental pointer-free MIR semantics with 4 documented Stage-0 TCB assumptions (pinned compiler capture, pointer-free MIR semantics, admitted Lean kernel/foundation, intact environment).

---

## 2. Anneal Profile v1 Compliance Checklist

| Requirement | Status in `crates/dart_kernel` (v1.2) |
| :--- | :--- |
| Zero normal/build Cargo dependencies | Verified (`crates/dart_kernel/Cargo.toml` has empty `[dependencies]`) |
| `#![no_std]` compatible (no heap/OS) | Verified (`#![cfg_attr(not(test), no_std)]`) |
| Pointer-free primitive scalar types only (`u64`, `u8`, `bool`) | Verified (zero `enum`s, `struct`s, tuples, references, slices, `Option`/`Result`, or `f32`/`f64`) |
| Zero `TerminatorKind::Call` in MIR | Verified (internal expressions expanded via `macro_rules!`) |
| Loop-free MIR (exact bounded symbolic execution) | Verified (4-step unrolled Padé `[2/2]` binary reduction + 2-step closed-form TBTT phase alignment) |

---

## 3. Verified Functions and Machine-Checked Contracts (`Spec.lean`)

All 8 public functions are verified **unconditionally across the full `u64`/`u8`/`bool` input domain** (`bodyReturns`: `SatisfiesPost`, `¬ Diverges`, and `Behavior` matching the exact unbounded-`Nat` mathematical model — implying complete absence of integer overflow, subtraction underflow, shift overflow, division/remainder by zero, and panics):

### 3.1 `body_0` — `compute_t_rem_proj(t_now_us: u64, ref_offset_us: u64, bi_us: u64) -> u64`
- **Proof module:** `Proof/F0_TRemProj.lean` (`verified_body_0`, `spec_t_rem_proj`)
- **Proven invariants (all `u64`):**
  1. **Zero-BI Guard:** `bi_us = 0 → ret = 0`
  2. **Range:** `bi_us > 0 → 1 ≤ ret ∧ ret ≤ bi_us`
  3. **Exact TBTT Congruence:** `bi_us > 0 → (t_now_us + ref_offset_us + ret) % bi_us = 0`

### 3.2 `body_1` — `compute_w_tbtt_q16(t_rem_proj_us: u64, bi_us: u64) -> u64`
- **Proof module:** `Proof/F0_TRemProj.lean` (`verified_body_1`, `spec_w_tbtt`)
- **Proven invariants (all `u64`):**
  1. **Bi-Beacon Risk Range:** `16_384 ≤ ret ∧ ret ≤ 65_536` (`[0.25, 1.00]` in Q16)
  2. **Monotonicity:** `∀ r₁ r₂ bi, r₁ ≤ r₂ → wTbttModel r₁ bi ≤ wTbttModel r₂ bi`

### 3.3 `body_2` — `ln_q16_approx(x_q16: u64) -> u64`
- **Proof module:** `Proof/F4_LnQ16.lean` (`verified_body_2`, `spec_ln_q16`)
- **Proven invariants (all `u64`):**
  1. **Zero Floor:** `x_q16 ≤ 65_536 → ret = 0`
  2. **Upper Bound:** `ret ≤ 16 * 45_426` (`726_816`)
  3. **Global Monotonicity:** `∀ x₁ x₂ : Nat, x₁ ≤ x₂ → lnQ16Model x₁ ≤ lnQ16Model x₂` (proven across all 16 octave transitions via exact Padé `[2/2]` fractional monotonicity)

### 3.4 `body_3` — `compute_tail_time_with_weight_us(is_ul_wait, is_one_sigma, mu_us, sigma_us, beta_q10, kappa_us, w_q16, t_min_us, t_max_us) -> u64`
- **Proof module:** `Proof/F5_TailWeight.lean` (`verified_body_3`, `spec_tail_time_with_weight`)
- **Proven invariants (all `bool`/`u64`):**
  1. **Safety Envelope:** `min(t_min_us, t_max_us) ≤ ret ∧ ret ≤ max(t_min_us, t_max_us)`
  2. **Three-Axis Monotonicity:** Non-decreasing independently in `beta_q10`, `kappa_us`, and `w_q16`

### 3.5 `body_4` — `compute_tail_time_us(is_ul_wait, is_one_sigma, t_now_us, mu_us, sigma_us, beta_q10, kappa_us, bi_us, t_min_us, t_max_us) -> u64`
- **Proof modules:** `Proof/F6a_Step2.lean` (`bb76..bb157`) + `Proof/F6_TailTime.lean` (`bb0..bb75`, `verified_body_4`, `spec_tail_time`) — 158 basic blocks, 381 MIR locals
- **Proven invariants (all `bool`/`u64`):**
  1. **Exact 2-Step TBTT Phase Alignment:** Matches `tailTimeModel` (nominal sleep instant under geometric-mean weight `W_GEOM_Q16 = 38271` → projected `T_rem_proj` → dynamic `w_tbtt` → final Tail Time) with zero UB
  2. **Safety Envelope:** `min(t_min_us, t_max_us) ≤ ret ∧ ret ≤ max(t_min_us, t_max_us)`

### 3.6 `body_5` — `update_beta_miad(beta_q10: u64, tim_set: bool, beta_min_q10: u64, beta_max_q10: u64) -> u64`
- **Proof module:** `Proof/F2_Miad.lean` (`verified_body_5`, `spec_update_beta`)
- **Proven invariants (all `u64`/`bool`):**
  1. **Invariant Bounds:** `lo ≤ ret ∧ ret ≤ hi` (with `lo = min(beta_min, 100_000)`, `hi = max(lo, min(beta_max, 100_000))`)
  2. **MIAD Directionality:** For `lo ≤ beta ≤ hi`:
     - `tim_set = true → beta ≤ ret ∧ (beta < hi → beta < ret)` (strict progress when below ceiling)
     - `tim_set = false → ret ≤ beta` (monotonic decay)

### 3.7 `body_6` — `next_phase_on_ul(state_tag: u8, pkt_len_bytes: u64, t_now_us: u64, has_last_dl: bool, t_last_dl_us: u64, l_th_bytes: u64, w_ack_us: u64) -> u8`
- **Proof module:** `Proof/F3_NextPhase.lean` (`verified_body_6`, `spec_next_phase`)
- **Proven invariants (all `u8`/`u64`/`bool`, including `t_now_us < t_last_dl_us`):**
  1. **DNS / TCP SYN Liveness:** `(state ∈ {DOZE, BEACON_POLL}) ∧ (¬has_last_dl ∨ t_now < t_last_dl ∨ t_now - t_last_dl > w_ack) → ACTION_ENTER_CAM_UL_WAIT`
  2. **Immediate Post-DL Pure ACK Filtering:** `(state ∈ {DOZE, BEACON_POLL}) ∧ pkt_len ≤ l_th ∧ has_last_dl ∧ t_now ≥ t_last_dl ∧ t_now - t_last_dl ≤ w_ack → ACTION_STAY_DOZE_PM1`
  3. **In-CAM Pure ACK Non-Reset:** `(state ∈ {CAM_UL_WAIT, CAM_DL_BURST}) ∧ pkt_len ≤ l_th → ACTION_KEEP_CAM_STATE`
  4. **In-CAM Active Uplink Refresh:** `(state ∈ {CAM_UL_WAIT, CAM_DL_BURST}) ∧ pkt_len > l_th → ACTION_ENTER_CAM_UL_WAIT`

### 3.8 `body_7` — `should_defer_sleep_to_beacon(t_exp_us: u64, bi_us: u64, t_be_us: u64) -> bool`
- **Proof module:** `Proof/F1_Defer.lean` (`verified_body_7`, `spec_should_defer`)
- **Proven invariants (all `u64`):**
  1. **Zero-BI Safety:** `bi_us = 0 → ret = false`
  2. **Exact Break-Even Guard Equivalence:** `bi_us > 0 → (ret = true ↔ bi_us - (t_exp_us % bi_us) ≤ t_be_us)`

---

## 4. Artifact Inventory (`crates/dart_kernel/anneal/`)

- `request.json` — Anneal whole-crate verification manifest (`scope: crate`, 11 Lean modules)
- `Spec.lean` — Mathematical models and formal contracts (`Spec.specs`)
- `Proof.lean` — Top-level whole-crate theorem (`Proof.verify : Expected.claim`)
- `Proof/MirExec.lean` — Reusable computational MIR symbolic execution & diamond-rebinding soundness library (chunked `initDSlotsLoop` and `runStmts` combinators)
- `Proof/F0_TRemProj.lean` — Proofs for `body_0` and `body_1`
- `Proof/F1_Defer.lean` — Proof for `body_7`
- `Proof/F2_Miad.lean` — Proof for `body_5`
- `Proof/F3_NextPhase.lean` — Proof for `body_6`
- `Proof/F4_LnQ16.lean` — Proof for `body_2` (incl. full Padé `[2/2]` global monotonicity)
- `Proof/F5_TailWeight.lean` — Proof for `body_3` (incl. 3-axis monotonicity)
- `Proof/F6a_Step2.lean`, `Proof/F6_TailTime.lean` — Split proof for `body_4` (158 BBs, 381 locals)
- `receipt.json` — Final untainted Receipt v3 attestation (`[OK] CRATE VERIFIED`, 36/36 bodies)
