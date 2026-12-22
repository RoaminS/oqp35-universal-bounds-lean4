# Universal Support, Purity, and Inter-Register Schmidt Rank Bounds on Open Quantum Problem 35 (AME States) in Lean 4

Machine-checked **Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`)** formalization certifying **10 unconditional (ansatz-free) comparator theorems** (`T1–T10`, namespace `OpenQuantumProblem35`) on **Open Quantum Problem 35** (existence and structure of Absolutely Maximally Entangled states $\mathrm{AME}(n, d)$), built directly over the **13 definitions** of `google-deepmind/formal-conjectures` (`FormalConjectures/OpenQuantumProblems/35.lean`, Apache-2.0).

**Open problem status:** All 10 theorems are universal necessary conditions on `OpenQuantumProblem35.IsAME` (zero affine, symmetry, or phase ansatz). Both `ExistsAME 11 3` and `ExistsAME 11 6` (along with the remaining open OQP 35 cases) remain **open**; no existence claim at open parameter pairs is asserted.

- **License:** Apache-2.0 (`LICENSE`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (100 % Lean 4.36 `module` P1 system, 27 `.lean` files, 2,996 lines total: self-contained `Challenge.lean` 243 lines importing **only `Mathlib`** + 26 checked proof, definition, and witness modules totaling 2,753 lines)
- **Audit result:** `lake_build_rc = 0`, `audit_check_rc = 0`, `comparator_rc = 0` (`audit/lean_audit_result.json` & `audit/comparator.log`, `20261222-151023_lean_build`, `202.13 s`), `0` warnings in all 26 proof/definition/witness modules, `0` `sorry` outside `Challenge.lean` (which holds the 10 deliberate comparator `sorry` stubs), `0` `native_decide`, all **29/29** audited declarations strictly on `[propext, Classical.choice, Quot.sound]` (zero custom axioms).
- **Non-vacuity & corollaries:** 13 axiom-checked witnesses in `OQP35Universal/NonVacuity.lean` & `Bell.lean` (including concrete `bell_isAME` / `exists_ame_2_2`, the 4 classical qubit non-existence corollaries `not_exists_ame_qubits_8_10_11_12` from `T5–T8` at `p = 1`, `born_third`, and concrete tests of the underlying 5-uniform distribution and mixed-state shadow relaxations) plus 6 core support lemmas.
- **Trusted Computing Base & Reserves:** See [`TRUST.md`](TRUST.md) (including the O9 byte-for-byte mirror hashes, the proof-irrelevant `combineFirst` term-mode adjustment keeping `Challenge.lean` Mathlib-only, and the Colab `--inadvisably-no-sandbox` reserve pending sandboxed Palomar verification).

---

## Certified Statements (10/10 Comparator-Checked Declarations)

All 10 declarations live in namespace `OpenQuantumProblem35` (`Challenge.lean` / `Solution.lean` / `comparator.json`), with all 24 shared definitions mirrored byte-for-byte between self-contained `Challenge.lean` (`public import Mathlib` only) and `OQP35Universal/Defs.lean`. **Declarations `T1–T3` use exclusively the upstream definitions of `FormalConjectures/OpenQuantumProblems/35.lean` with zero auxiliary definitions.**

| # | Declaration (`OpenQuantumProblem35.*`) | Universal Necessary Condition (Zero Ansatz) |
|---:|---|---|
| 1 | `ame_11_3_point_prob_le` | **$\mathrm{AME}(11, 3)$ point ceiling (0 bespoke defs):** Every computational-basis probability satisfies $\|\psi(z)\|^2 \le \frac{1}{729}$. |
| 2 | `ame_11_3_support_ge_729` | **$\mathrm{AME}(11, 3)$ support floor (0 bespoke defs):** Every $\mathrm{AME}(11, 3)$ state has support cardinality at least `729`. |
| 3 | `ame_11_3_support_gap_729_761` | **$\mathrm{AME}(11, 3)$ support gap (0 bespoke defs):** No $\mathrm{AME}(11, 3)$ state can have support size in `{730, …, 760}`: either $|\operatorname{supp}(\psi)| = 729$ or $|\operatorname{supp}(\psi)| \ge 761$ (depth-5 integer marginal deficit splitting). |
| 4 | `ame_11_3_saturation_shell_masses` | **$\mathrm{AME}(11, 3)$ saturation enumerator:** Around any saturated word $z$ with $\|\psi(z)\|^2 = \frac{1}{729}$, the nontrivial Hamming shells have exact masses $(132, 132, 330, 110, 24)/729$ at distances $5, 6, 8, 9, 11$, and all other positive distances have mass $0$. |
| 5 | `ame_composite_binary_purity_and_rank_8` | **$\mathrm{AME}(8, 2p)$ ($\forall p \ge 1$):** Binary-register reduced density matrix purity $\le \frac{3}{16}$ and inter-register Schmidt rank $\ge 6$ across $(\mathbb{C}^2)^{\otimes 8} \mid (\mathbb{C}^p)^{\otimes 8}$. |
| 6 | `ame_composite_binary_purity_and_rank_10` | **$\mathrm{AME}(10, 2p)$ ($\forall p \ge 1$):** Binary-register purity $\le \frac{1}{4}$ and inter-register Schmidt rank $\ge 4$. |
| 7 | `ame_composite_binary_purity_and_rank_11` | **$\mathrm{AME}(11, 2p)$ ($\forall p \ge 1$):** Binary-register purity $\le \frac{1}{2}$ and inter-register Schmidt rank $\ge 2$. |
| 8 | `ame_composite_binary_purity_and_rank_12` | **$\mathrm{AME}(12, 2p)$ ($\forall p \ge 1$):** Binary-register purity $\le \frac{5}{64}$ and inter-register Schmidt rank $\ge 13$. |
| 9 | `ame_11_6_ten_qutrit_purity_and_rank` | **$\mathrm{AME}(11, 6)$ 10-qutrit split:** Across $(10\text{ qubits} \times 1\text{ full quhex}) \mid (10\text{ qutrits})$, reduced purity $\le \frac{101}{420}$ and Schmidt rank $\ge 5$. |
| 10 | `ame_11_6_conditioned_trit_purity_and_rank` | **$\mathrm{AME}(11, 6)$ conditioned trit slice:** For every trit outcome $s \in \mathrm{Fin}\;3$ on site 11 (exact Born probability $\frac{1}{3}$), the rescaled 11-qubit state has trace $1$, purity $\le \frac{1}{2}$, and rank $\ge 2$. |

*(Bonus corollary in `OQP35Universal/NonVacuity.lean`: setting `p = 1` in `T5–T8` immediately proves `not_exists_ame_qubits_8_10_11_12 : ¬ ExistsAME 8 2 ∧ ¬ ExistsAME 10 2 ∧ ¬ ExistsAME 11 2 ∧ ¬ ExistsAME 12 2`.)*

---

## Local Verification & Reproduction

### 1. Lean 4.36.0 Build & Comparator Check
```bash
lake build Challenge Solution
# Requires the Palomar comparator CLI installed in your environment:
lake comparator --config comparator.json
```
See `audit/lean_audit_result.json` and `audit/comparator.log` (`0 / 0 / 0`, `20261222-151023_lean_build`; Colab ran with `--inadvisably-no-sandbox` due to missing `bwrap` — sandboxed `bwrap + con-ron + nanoda` verification runs on Palomar or any Linux host with `bwrap`).

### 2. Standalone Exact-Rational & Classical Code Checks (Python)
From the repository root (Python 3 standard library only, zero external packages required):
```bash
python3 -IB deliverable/verify_oqp35_universal.py
python3 -IB deliverable/check_classical_distributions.py
```
Expected result: `10/10` exact rational polynomial/Krawtchouk/shadow identities verified, `24/24` O9 byte-for-byte mirror and `Mathlib`-only `Challenge.lean` checks passed, `14/14` guarded checks passed, and explicit 729-word (strength 5) & 243-word (strength 4) ternary linear code projections verified.

---

## Repository Layout

- `Challenge.lean`, `Solution.lean`, `OQP35Universal.lean`, `OQP35Universal/*.lean` — Lean 4.36.0 `module` P1 formalization (`27` files, `2,996` lines; `Challenge.lean` imports `Mathlib` only and mirrors `OQP35Universal/Defs.lean` byte-for-byte; `NonVacuity.lean` & `Bell.lean` hold the 13 witnesses).
- `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — Palomar-ready build and audit configuration.
- `TRUST.md` — Trusted Computing Base, pinned hashes, `combineFirst` term-mode note, `bwrap` sandbox reserve, and explicit open-problem/partition scope boundaries.
- `audit/` — audit trace (`lean_audit_result.json`), comparator output (`comparator.log`), and repository SHA-256 seal (`SHA256SUMS_repo.txt`).
- `deliverable/` — standalone pure-Python exact-rational verifier (`verify_oqp35_universal.py`) and classical linear code witness checker (`check_classical_distributions.py`).
- `docs/` — mathematical proof overview (`PROOF_OQP35_UNIVERSAL.md`), verification report (`ASTRA_REPORT_v2.md`), and internal review by two isolated read-only automated AI review sessions directed by the human author (`REVIEW_OQP35_UNIVERSAL.md`, no external human peer review).
- `CITATION.cff`, `.zenodo.json`, `codemeta.json`, `LICENSE` — Apache-2.0 citation & archival metadata.
