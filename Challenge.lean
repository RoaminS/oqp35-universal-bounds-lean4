module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

open scoped BigOperators Matrix

namespace OpenQuantumProblem35

/-!
# Verbatim Definitions from `google-deepmind/formal-conjectures` for Open Quantum Problem 35

Reproduced verbatim from `FormalConjectures/OpenQuantumProblems/35.lean` (Apache-2.0).
DO NOT modify these definitions.
-/

/-- A computational-basis configuration of $n$ parties with local dimension $d$. -/
abbrev Config (n d : ℕ) := Fin n → Fin d

/-- A state vector in the computational basis, viewed as a finite-dimensional Hilbert space. -/
abbrev StateVector (n d : ℕ) := EuclideanSpace ℂ (Config n d)

/-- Build a state vector from its computational-basis amplitudes. -/
abbrev mkStateVector {n d : ℕ} (ψ : Config n d → ℂ) : StateVector n d :=
  WithLp.toLp 2 ψ

/-- A state vector can be evaluated on a computational-basis configuration to read its amplitude. -/
instance {n d : ℕ} : CoeFun (StateVector n d) (fun _ => Config n d → ℂ) where
  coe ψ := ψ.ofLp

/-- A state vector is normalized if it has $L^2$ norm $1$. -/
def IsNormalized {n d : ℕ} (ψ : StateVector n d) : Prop :=
  ‖ψ‖ = 1

/-- Permute the parties of a configuration. -/
def permuteConfig {n d : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n d) : Config n d :=
  fun i => x (π i)

/-- Permute the parties of a state vector. -/
def permuteState {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) : StateVector n d :=
  mkStateVector fun x => ψ (permuteConfig π x)

/--
Merge a configuration on the first $m$ parties and a configuration on the remaining $n-m$
parties into a configuration on all $n$ parties.
-/
def combineFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) : Config n d :=
  fun i =>
    if hi : i.1 < m then
      x ⟨i.1, hi⟩
    else
      y ⟨i.1 - m, (fun _ => Nat.sub_lt_sub_right (Nat.le_of_not_gt hi) i.2) hm⟩

/--
The reduced density matrix obtained by tracing out the last $n-m$ parties.
-/
noncomputable def reducedDensityFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) :
    Matrix (Config m d) (Config m d) ℂ :=
  fun x y =>
    ∑ z : Config (n - m) d,
      ψ (combineFirst (n := n) (d := d) m hm x z) *
        star (ψ (combineFirst (n := n) (d := d) m hm y z))

/-- The maximally mixed state on $m$ parties. -/
noncomputable def maximallyMixed (m d : ℕ) :
    Matrix (Config m d) (Config m d) ℂ :=
  ((Fintype.card (Config m d) : ℂ)⁻¹) •
    (1 : Matrix (Config m d) (Config m d) ℂ)

/-- A state has maximally mixed reduction on the first $m$ parties. -/
def HasMaximallyMixedFirstReduction {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (ψ : StateVector n d) : Prop :=
  reducedDensityFirst (n := n) (d := d) m hm ψ = maximallyMixed m d

/-- A state $\psi$ is absolutely maximally entangled. -/
def IsAME {n d : ℕ} (ψ : StateVector n d) : Prop :=
  IsNormalized ψ ∧
    ∀ π : Equiv.Perm (Fin n),
      HasMaximallyMixedFirstReduction (n := n) (d := d)
        (n / 2) (Nat.div_le_self n 2) (permuteState π ψ)

/-- Existence of an $\mathrm{AME}(n,d)$ state. -/
def ExistsAME (n d : ℕ) : Prop :=
  ∃ ψ : StateVector n d, IsAME (n := n) (d := d) ψ

/-!
## Shared Auxiliary Definitions (Rule O9 — verbatim mirror between `Challenge.lean` and `OQP35Universal/Defs.lean`)
-/

/-- Hamming distance between two $n$-party configurations. -/
def hammingDist {n d : ℕ} (x y : Config n d) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Total computational-basis probability mass at Hamming distance `k` from `z`. -/
noncomputable def shellMass {n d : ℕ} (ψ : StateVector n d) (z : Config n d) (k : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Config n d => hammingDist x z = k), ‖ψ x‖ ^ 2

/-- Combine an $n$-qubit configuration and an $n$-qudit ($p$-level) configuration into an $n$-party
configuration of local dimension `2 * p`. -/
def combineRegisters {n p : ℕ} (x : Config n 2) (y : Config n p) : Config n (2 * p) :=
  fun i => finProdFinEquiv (x i, y i)

/-- Matricization of an $n$-party state of local dimension `2 * p` across the binary (`Fin 2`)
and `p`-ary (`Fin p`) registers. -/
def binaryRegisterMatrix {n p : ℕ} (ψ : StateVector n (2 * p)) :
    Matrix (Config n 2) (Config n p) ℂ :=
  fun x y => ψ (combineRegisters x y)

/-- Reduced density matrix on the $n$-qubit register obtained by tracing out the $p$-ary register. -/
noncomputable def binaryRegisterReduced {n p : ℕ} (ψ : StateVector n (2 * p)) :
    Matrix (Config n 2) (Config n 2) ℂ :=
  binaryRegisterMatrix ψ * (binaryRegisterMatrix ψ).conjTranspose

/-- Combine 10 qubits, 1 full 6-level 11th site, and 10 qutrits into an 11-party quhex configuration. -/
def combineTenQutrit (b : Config 10 2) (w : Fin 6) (t : Config 10 3) : Config 11 6 :=
  fun i =>
    if hi : i.1 < 10 then
      finProdFinEquiv (b ⟨i.1, hi⟩, t ⟨i.1, hi⟩)
    else
      w

/-- Matricization of an 11-party quhex state separating (10 qubits × 1 full quhex) from 10 qutrits. -/
def tenQutritMatrix (ψ : StateVector 11 6) :
    Matrix (Config 10 2 × Fin 6) (Config 10 3) ℂ :=
  fun p t => ψ (combineTenQutrit p.1 p.2 t)

/-- Reduced density matrix on (10 qubits × 1 full quhex) obtained by tracing out the 10 qutrits. -/
noncomputable def tenQutritReduced (ψ : StateVector 11 6) :
    Matrix (Config 10 2 × Fin 6) (Config 10 2 × Fin 6) ℂ :=
  tenQutritMatrix ψ * (tenQutritMatrix ψ).conjTranspose

/-- Combine 11 qubits, 10 qutrits, and a fixed trit outcome `s : Fin 3` on the 11th site. -/
def combineConditionedTrit (b : Config 11 2) (t : Config 10 3) (s : Fin 3) : Config 11 6 :=
  fun i =>
    if hi : i.1 < 10 then
      finProdFinEquiv (b i, t ⟨i.1, hi⟩)
    else
      finProdFinEquiv (b i, s)

/-- Unnormalized matricization of an 11-party quhex state conditioned on trit outcome `s` at site 11. -/
def conditionedBinaryMatrix (ψ : StateVector 11 6) (s : Fin 3) :
    Matrix (Config 11 2) (Config 10 3) ℂ :=
  fun b t => ψ (combineConditionedTrit b t s)

/-- Rescaled 11-qubit reduced density matrix conditioned on trit outcome `s` at site 11
(rescaled by 3, the inverse of the exact Born probability `1/3` for any `AME(11, 6)` state). -/
noncomputable def conditionedBinaryReduced (ψ : StateVector 11 6) (s : Fin 3) :
    Matrix (Config 11 2) (Config 11 2) ℂ :=
  (3 : ℂ) • (conditionedBinaryMatrix ψ s * (conditionedBinaryMatrix ψ s).conjTranspose)

/-!
## Sealed Comparator Targets (10 Universal Necessary Conditions on Open Quantum Problem 35)

Note: For open parameter pairs such as `(11, 3)` and `(11, 6)`, `ExistsAME` remains an open
problem; universal implications `IsAME ψ → P ψ` establish unconditional necessary conditions
without asserting existence of an AME state for those parameters.
-/

/-- T1: Universal pointwise probability ceiling for `AME(11, 3)` — every computational-basis
probability of any `AME(11, 3)` state is at most `1 / 729` (no affine or symmetry hypothesis). -/
theorem ame_11_3_point_prob_le (ψ : StateVector 11 3) (hψ : IsAME ψ) (z : Config 11 3) :
    ‖ψ z‖ ^ 2 ≤ (1 : ℝ) / 729 := by
  sorry

/-- T2: Universal minimum support size for `AME(11, 3)` — every `AME(11, 3)` state has at least
`729` nonzero amplitudes in the computational basis (no affine or symmetry hypothesis). -/
theorem ame_11_3_support_ge_729 (ψ : StateVector 11 3) (hψ : IsAME ψ) :
    729 ≤ (Finset.univ.filter fun x : Config 11 3 => ψ x ≠ 0).card := by
  sorry

/-- T3: Universal support-size gap for `AME(11, 3)` — no `AME(11, 3)` state can have support
cardinality strictly between `729` and `761` (every `AME(11, 3)` state has support size either
`729` or at least `761`, proved via depth-5 integer marginal deficit splitting). -/
theorem ame_11_3_support_gap_729_761 (ψ : StateVector 11 3) (hψ : IsAME ψ) :
    (Finset.univ.filter fun x : Config 11 3 => ψ x ≠ 0).card = 729 ∨
      761 ≤ (Finset.univ.filter fun x : Config 11 3 => ψ x ≠ 0).card := by
  sorry

/-- T4: Universal saturation distance enumerator for `AME(11, 3)` — around any saturated word `z`
attaining `‖ψ z‖² = 1/729`, the five nontrivial Hamming shells have exact masses
`(132, 132, 330, 110, 24) / 729` at distances `5, 6, 8, 9, 11`, and all other nonzero shells vanish. -/
theorem ame_11_3_saturation_shell_masses (ψ : StateVector 11 3) (hψ : IsAME ψ) (z : Config 11 3)
    (hSat : ‖ψ z‖ ^ 2 = (1 : ℝ) / 729) :
    shellMass ψ z 5 = (132 : ℝ) / 729 ∧
    shellMass ψ z 6 = (132 : ℝ) / 729 ∧
    shellMass ψ z 8 = (330 : ℝ) / 729 ∧
    shellMass ψ z 9 = (110 : ℝ) / 729 ∧
    shellMass ψ z 11 = (24 : ℝ) / 729 ∧
    (∀ k : ℕ, k ≠ 0 → k ≠ 5 → k ≠ 6 → k ≠ 8 → k ≠ 9 → k ≠ 11 → shellMass ψ z k = 0) := by
  sorry

/-- T5: Universal binary-register purity bound (`≤ 3/16`) and inter-register Schmidt rank floor
(`≥ 6`) for every composite `AME(8, 2p)` state (`p ≥ 1`). -/
theorem ame_composite_binary_purity_and_rank_8 (p : ℕ) (hp : 0 < p)
    (ψ : StateVector 8 (2 * p)) (hψ : IsAME ψ) :
    (binaryRegisterReduced ψ * binaryRegisterReduced ψ).trace.re ≤ (3 : ℝ) / 16 ∧
      6 ≤ (binaryRegisterMatrix ψ).rank := by
  sorry

/-- T6: Universal binary-register purity bound (`≤ 1/4`) and inter-register Schmidt rank floor
(`≥ 4`) for every composite `AME(10, 2p)` state (`p ≥ 1`). -/
theorem ame_composite_binary_purity_and_rank_10 (p : ℕ) (hp : 0 < p)
    (ψ : StateVector 10 (2 * p)) (hψ : IsAME ψ) :
    (binaryRegisterReduced ψ * binaryRegisterReduced ψ).trace.re ≤ (1 : ℝ) / 4 ∧
      4 ≤ (binaryRegisterMatrix ψ).rank := by
  sorry

/-- T7: Universal binary-register purity bound (`≤ 1/2`) and inter-register Schmidt rank floor
(`≥ 2`) for every composite `AME(11, 2p)` state (`p ≥ 1`). -/
theorem ame_composite_binary_purity_and_rank_11 (p : ℕ) (hp : 0 < p)
    (ψ : StateVector 11 (2 * p)) (hψ : IsAME ψ) :
    (binaryRegisterReduced ψ * binaryRegisterReduced ψ).trace.re ≤ (1 : ℝ) / 2 ∧
      2 ≤ (binaryRegisterMatrix ψ).rank := by
  sorry

/-- T8: Universal binary-register purity bound (`≤ 5/64`) and inter-register Schmidt rank floor
(`≥ 13`) for every composite `AME(12, 2p)` state (`p ≥ 1`). -/
theorem ame_composite_binary_purity_and_rank_12 (p : ℕ) (hp : 0 < p)
    (ψ : StateVector 12 (2 * p)) (hψ : IsAME ψ) :
    (binaryRegisterReduced ψ * binaryRegisterReduced ψ).trace.re ≤ (5 : ℝ) / 64 ∧
      13 ≤ (binaryRegisterMatrix ψ).rank := by
  sorry

/-- T9: Universal 10-qutrit marginal purity bound (`≤ 101/420`) and Schmidt rank floor (`≥ 5`)
across the partition `(10 qubits × 1 full quhex) | (10 qutrits)` for every `AME(11, 6)` state. -/
theorem ame_11_6_ten_qutrit_purity_and_rank (ψ : StateVector 11 6) (hψ : IsAME ψ) :
    (tenQutritReduced ψ * tenQutritReduced ψ).trace.re ≤ (101 : ℝ) / 420 ∧
      5 ≤ (tenQutritMatrix ψ).rank := by
  sorry

/-- T10: Universal conditioned-trit purity bound (`≤ 1/2`) and rank floor (`≥ 2`) for every
`AME(11, 6)` state and every trit measurement outcome `s : Fin 3` on the 11th site. -/
theorem ame_11_6_conditioned_trit_purity_and_rank (ψ : StateVector 11 6) (hψ : IsAME ψ)
    (s : Fin 3) :
    (conditionedBinaryReduced ψ s).trace = 1 ∧
      (conditionedBinaryReduced ψ s * conditionedBinaryReduced ψ s).trace.re ≤ (1 : ℝ) / 2 ∧
      2 ≤ (conditionedBinaryMatrix ψ s).rank := by
  sorry

end OpenQuantumProblem35
