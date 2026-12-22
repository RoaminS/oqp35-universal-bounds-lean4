module
public import OQP35Universal.BinaryShadow
public import OQP35Universal.CompositeRank

@[expose] public section
open scoped Matrix
namespace OpenQuantumProblem35
open Shadow

theorem composite_result {n p : ℕ} (hp : 0 < p) (ψ : StateVector n (2*p)) (h : IsAME ψ)
    (b : ℝ) (r : ℕ)
    (dual : ∀ P, Dual.Feasible n 1 P → ∑ j ∈ Finset.range (n+1), P j ≤ (2:ℝ)^n * b)
    (floor : ∀ k : ℕ, 1 ≤ (k:ℝ) * b → r ≤ k) :
    (binaryRegisterReduced ψ * binaryRegisterReduced ψ).trace.re ≤ b ∧
    r ≤ (binaryRegisterMatrix ψ).rank := by
  have hu : UniformBits (binaryRegisterReduced ψ) := bit_expectation h hp
  have hh := dual _ (feasible (binaryRegisterMatrix ψ) hu)
  rw [sectors_total] at hh
  have ht := le_of_mul_le_mul_left hh (by positivity)
  exact ⟨ht, floor _ (rank_ge_of_purity_le _ _ (bit_trace hu) ht)⟩

theorem ame_composite_binary_purity_and_rank_8 (p : ℕ) (hp : 0 < p)
    (ψ : StateVector 8 (2 * p)) (hψ : IsAME ψ) :
    (binaryRegisterReduced ψ * binaryRegisterReduced ψ).trace.re ≤ (3 : ℝ) / 16 ∧
      6 ≤ (binaryRegisterMatrix ψ).rank := by
  refine composite_result hp ψ hψ _ _ (fun P h => ?_) ?_
  · simpa only [show (2:ℝ)^8 = 256 by norm_num] using Dual.boundC049 P h
  · intro k hk
    by_contra! hh
    have hu : (k : ℝ) ≤ 5 := by exact_mod_cast (show k ≤ 5 by omega)
    linarith

theorem ame_composite_binary_purity_and_rank_10 (p : ℕ) (hp : 0 < p)
    (ψ : StateVector 10 (2 * p)) (hψ : IsAME ψ) :
    (binaryRegisterReduced ψ * binaryRegisterReduced ψ).trace.re ≤ (1 : ℝ) / 4 ∧
      4 ≤ (binaryRegisterMatrix ψ).rank := by
  refine composite_result hp ψ hψ _ _ (fun P h => ?_) ?_
  · simpa only [show (2:ℝ)^10 = 1024 by norm_num] using Dual.boundC050 P h
  · intro k hk
    by_contra! hh
    have hu : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
    linarith

theorem ame_composite_binary_purity_and_rank_11 (p : ℕ) (hp : 0 < p)
    (ψ : StateVector 11 (2 * p)) (hψ : IsAME ψ) :
    (binaryRegisterReduced ψ * binaryRegisterReduced ψ).trace.re ≤ (1 : ℝ) / 2 ∧
      2 ≤ (binaryRegisterMatrix ψ).rank := by
  refine composite_result hp ψ hψ _ _ (fun P h => ?_) ?_
  · simpa only [show (2:ℝ)^11 = 2048 by norm_num] using Dual.boundC051 P h
  · intro k hk
    by_contra! hh
    have hu : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    linarith

theorem ame_composite_binary_purity_and_rank_12 (p : ℕ) (hp : 0 < p)
    (ψ : StateVector 12 (2 * p)) (hψ : IsAME ψ) :
    (binaryRegisterReduced ψ * binaryRegisterReduced ψ).trace.re ≤ (5 : ℝ) / 64 ∧
      13 ≤ (binaryRegisterMatrix ψ).rank := by
  refine composite_result hp ψ hψ _ _ (fun P h => ?_) ?_
  · simpa only [show (2:ℝ)^12 = 4096 by norm_num] using Dual.boundC052 P h
  · intro k hk
    by_contra! hh
    have hu : (k : ℝ) ≤ 12 := by exact_mod_cast (show k ≤ 12 by omega)
    linarith

end OpenQuantumProblem35
