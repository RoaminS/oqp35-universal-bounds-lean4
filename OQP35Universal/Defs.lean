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

end OpenQuantumProblem35
