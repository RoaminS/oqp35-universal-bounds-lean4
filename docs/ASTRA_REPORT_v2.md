# Mission 32 — OQP 35 universal bounds, v2

**The ten-theorem comparison passed for the separate v2 shared-import project.** The original v1 project retains its 0/0/1 result. The cold job `20261222-140825_lean_build` returned **0/0/0** for Lake, axiom checks and the comparator. All ten results are implications from the frozen `IsAME` definition. Both **`ExistsAME 11 3` and `ExistsAME 11 6` remain open**. No affine, symmetry, phase or support ansatz is assumed.

## What changed

The two copies of `combineFirst` in v1 elaborated with different module-qualified private names. The v2 challenge imports `OQP35Universal.Defs` directly. Only the challenge file differs among the 31 project files. All ten statements, the original 24 shared declarations, every proof, the full comparator configuration, the toolchain and the dependency pins are unchanged. The v1 challenge can be reconstructed byte for byte from the v2 inputs. The [comparison note](SHARED_IMPORT.md) gives the checks and the scope of the result. This v2 contract is a local revision created for this audit. It has no separate external approval.

## Results

| Target | Necessary condition | Main source |
|---|---|---|
| T1 | Every point probability is at most 1/729 | TernarySupport |
| T2 | At least 729 nonzero amplitudes | TernarySupport |
| T3 | Exactly 729 or at least 761 nonzero amplitudes | TernarySupport |
| T4 | Around a point of probability 1/729, shells 5, 6, 8, 9 and 11 have masses (132,132,330,110,24)/729. All other positive distances have zero mass. | TernarySupport |
| T5 | 8 parties, binary purity ≤ 3/16 and split rank ≥ 6 | Composite, C049 |
| T6 | 10 parties, binary purity ≤ 1/4 and split rank ≥ 4 | Composite, C050 |
| T7 | 11 parties, binary purity ≤ 1/2 and split rank ≥ 2 | Composite, C051 |
| T8 | 12 parties, binary purity ≤ 5/64 and split rank ≥ 13 | Composite, C052 |
| T9 | Retained ten bits and the full last site have purity ≤ 101/420. The split rank is ≥ 5. | QuhexBounds, J120 |
| T10 | Each last-site trit has probability 1/3. The rescaled conditional state has trace 1, purity ≤ 1/2 and split rank ≥ 2. | Conditioned, QuhexBounds, J047 |

T5–T8 hold for every positive integer p and local dimension 2p. T9 and T10 use the fixed decompositions for dimension six in the challenge. T9 is stated on the register complementary to the ten trits. T10's raw probability is separately audited as `born_third`.

## Proof design

The proof uses the corrected binomial coefficients (0,40,−80,120,−144,120). Moment zero is needed to recover the mass at distance eleven. The Hermitian basis is orthonormal in the ordinary real Hilbert–Schmidt structure and includes the identity divided by √d. Scaling by √d gives the normalized convention in the mission. The product construction uses exact sums of squares. A separate theorem handles general PSD matrices on finite products using a positive square root. See [the proof note](PROOF_OQP35_UNIVERSAL.md).

The ten signatures were matched textually and compared by Lean. The original O9 check verifies the 24 mirrored declarations in the v1 snapshot. In v2 the two sides import a single compiled copy. The code of the 13 original declarations through `ExistsAME` was found in the [upstream source](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/35.lean). The individual declarations were checked against the retrieved main branch, without pinning a separate upstream commit. The remaining 11 declarations are shared task definitions.

## Verification record

- Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Full `Solution` and sealed comparator, `force_clean_cache=true`, no target override, project cache hit false. A new Colab VM downloaded Mathlib cache files and rebuilt the project modules.
- 29 distinct axiom inspections, including the ten comparator targets, the witness suite and supporting lemmas. Every set is contained in `[propext, Classical.choice, Quot.sound]`. The saved evidence is in [the canonical audit](../colab_logs/lean_audit_result.json) and [the final gate](../logs/final_gate.json).
- 31 files in the local Lean project and Colab bundle agree byte for byte. The bundle hash is `c523498b7b148902ae8c8ffe6eff52e6ee23f533c01607439fbb1b9505504eec`. All 68 regular archive entries agree with disk. The eight v1 hashes and eight separate v2 baseline hashes match. No proof module warnings, custom axioms, placeholders or prohibited tactics. Challenge-only placeholders are intentional.
- The comparator used `--inadvisably-no-sandbox` because Colab lacked `bwrap`. Verification in a sandbox remains outstanding.
- The v2 CPU high-memory allocation consumed 0.01 CU. The MCP recorded 0.2 CU cumulatively across both revisions. The stop call followed the cold audit and the status check found zero active assignments. The preflight recorded 6.19 GiB free and no active assignments. During the remote comparison local free space fell below the 5.5 GiB startup threshold. No further VM was started. No local Lean installation or publication.
- [Automated review](REVIEW_OQP35_UNIVERSAL.md) records two isolated read-only sessions. The formal witness for Bell is concrete. The four qubit exclusions follow from p=1. The six identity-over-dimension tests, uniform distribution and moment profile concern the underlying relaxations. They do not prove existence or attainability at the open parameters.

The [comparator log](../logs/comparator.log) records the fallback and the final acceptance by the default Lean kernel. The [trust statement](../TRUST.md) lists the limits of this result.

## Recheck from the run root

```sh
python3 -I -B scripts/preflight_oqp35_universal.py
python3 -I -B scripts/check_bridge.py
python3 -I -B scripts/check_classical_distributions.py
python3 -I -B scripts/check_final_gate.py
LC_ALL=C LANG=C shasum -a 256 -c logs/SHA256_oqp35_universal.txt
```

These commands check the recorded evidence and do not allocate a VM. To reproduce the remote audit, use the Lean Colab MCP with the same run name, no partial targets, the import and axiom names in the saved job configuration and a forced clean cache. Check disk, budget and zero assignments first and stop the managed session on exit. The final reports and checks created after submission of the job are recorded in the local hash manifest. This run authorizes no release or submission.
