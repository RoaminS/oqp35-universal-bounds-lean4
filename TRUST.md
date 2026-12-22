# Trusted Computing Base & Audit Boundaries (`OQP35Universal`)

## 1. Pinned Toolchain, Self-Contained Challenge & O9 Mirror
- **Lean toolchain:** `leanprover/lean4:v4.36.0` (`lean-toolchain`)
- **Mathlib commit:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json`)
- **Module layout:** 100 % Lean 4.36 `module` P1 system (27 `.lean` files totaling 2,996 lines: self-contained `Challenge.lean` 243 lines importing **only `Mathlib`** with 10 intentional `sorry` stubs as the comparator audit contract, plus 26 checked proof, definition, and witness modules totaling 2,753 lines with `0` `sorry`, `0` `native_decide`, and `0` proof warnings).
- **Rule O9 (byte-for-byte definition mirror):** All 24 declarations (`Config` through `ExistsAME` from `google-deepmind/formal-conjectures/FormalConjectures/OpenQuantumProblems/35.lean`, Apache-2.0, plus 11 shared auxiliary definitions) match byte-for-byte between `Challenge.lean` (SHA-256 `b901a8d4c2b96e18934af0a3b983666441a2326c43b2ee4e1b47cbdb76654fe5`) and `OQP35Universal/Defs.lean` (SHA-256 `bdbee04da747729f005cf2dd032d77ae5dd5b47a7c99e286451c93bd29d0169a`). `Solution.lean` has no import path to `Challenge.lean`.
- **Single proof-irrelevant term-mode adjustment in `combineFirst`:** Upstream `OpenQuantumProblems/35.lean` proves the `Fin (n - m)` bound inside `combineFirst` with `by have him : m ≤ i.1 := Nat.le_of_not_gt hi; omega`. In Lean `v4.36.0`, `omega` emits a module-qualified private proof constant (`_private.<Module>.0...`) that causes `lake comparator` to reject separate elaborations of `Challenge.lean` and `Defs.lean`. Replacing that `Prop`-valued proof term by `(fun _ => Nat.sub_lt_sub_right (Nat.le_of_not_gt hi) i.2) hm` preserves the exact binder `(hm : m ≤ n)`, is definitionally identical to upstream `35.lean` by proof irrelevance, removes all warnings (`0` warnings in `Defs.lean`), and keeps `Challenge.lean` 100 % self-contained (`public import Mathlib` only).
- **Audit bundle parity:** All 31 Lean project files at repository root match byte-for-byte the verified audit bundle (`20261222-151023_lean_build`, `workspace_bundle.tar.gz` SHA-256 `5786a06b2a53835daa5d32f1412f14aa76906a1d87392676e027619f8c48d34b`).

## 2. Kernel, Axiom & Comparator Verification Status
- **Full build, axiom & comparator audit (`2026-12-22`, `20261222-151023_lean_build`, `202.13 s`):**
  - `lake_build_rc = 0` (`0` warnings in all 26 proof/definition/witness modules; the 10 compiler warnings come exclusively from the 10 intentional `sorry` stubs in `Challenge.lean`).
  - `audit_check_rc = 0` (`bad_axioms = {}`, `forbidden_hits = []`, `29/29` audited declarations — the 10 comparator targets, 6 core support lemmas `rank_ge_of_purity_le` and `Shadow.*`, and 13 non-vacuity/sanity witnesses including `bell_isAME`, `exists_ame_2_2`, `not_exists_ame_qubits_8_10_11_12`, and `born_third` — depend exclusively on `[propext, Classical.choice, Quot.sound]`).
  - `comparator_rc = 0` (`audit/comparator.log`: `"Lean default kernel accepts the solution. Your solution is okay!"`).
- **Sandbox reserve (important):** The remote Colab container lacked `bwrap` (user-namespace sandboxing), so `lake comparator` ran with `--inadvisably-no-sandbox`. Independent sandboxed verification (`bwrap` + `con-ron` + `nanoda`) is deferred to Palomar Registry CI or any local Linux host with `bwrap`.

## 3. Exact Mathematical & Non-Vacuity Boundaries
1. **Open existence questions remain open:** Both `ExistsAME 11 3` and `ExistsAME 11 6` (as well as the other open OQP 35 parameter pairs) remain **open**. Implications `IsAME ψ → P ψ` establish unconditional necessary conditions without claiming existence or attainability at those open parameter pairs.
2. **Concrete non-vacuity witnesses (`OQP35Universal/NonVacuity.lean` & `Bell.lean`):**
   - `bell_isAME` / `exists_ame_2_2` prove concretely that `OpenQuantumProblem35.IsAME` is non-vacuous.
   - `not_exists_ame_qubits_8_10_11_12` applies `T5–T8` at `p = 1` to certify the four classical qubit non-existence theorems `¬ ExistsAME {8, 10, 11, 12} 2`.
   - `uniform_five`, `uniform_point`, `saturation_moments`, `flat_bits_{8,10,11,12}`, `flat_joint6`, and `flat_joint2` verify non-vacuity of the underlying 5-uniform distribution and mixed-state shadow relaxations; they do not assert AME realization at open parameters.
3. **Exact partitions in `T9` and `T10`:**
   - `T9` bounds the purity (`≤ 101/420`) and Schmidt rank (`≥ 5`) across the fixed partition separating `(10 qubits × 1 full 6-level 11th site)` from the `10` qutrits; it does not claim Schmidt rank `≥ 5` between all `11` qutrits and all `11` qubits.
   - `T10` rescales the trit-conditioned 11-qubit state by `3` (matching the exact Born probability `1/3` audited separately in `born_third`) and proves `trace = 1`, purity `≤ 1/2`, and rank `≥ 2` for every `s : Fin 3`.

## 4. Non-Kernel Scripts & Internal Review Disclosure
- `deliverable/verify_oqp35_universal.py` (exact `fractions.Fraction` verification of all 10 dual/polynomial identities, O9 mirror & Mathlib-only import checks, pinned SHA-256 digests, and 14 guarded checks) and `deliverable/check_classical_distributions.py` (explicit 729-word 5-uniform and 243-word 4-uniform classical ternary linear codes) are non-kernel diagnostic tools; they neither replace Lean nor assert existence of an AME state.
- `docs/REVIEW_OQP35_UNIVERSAL.md` documents an internal review by **two isolated read-only automated AI review sessions directed by the human author** (conducted on the shared-import v2 tree prior to the proof-irrelevant `combineFirst` term-mode packaging adjustment documented above); it is **not** an external human peer review.
