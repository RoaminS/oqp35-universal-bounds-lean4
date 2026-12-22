module
public import OQP35Universal.Composite

@[expose] public section
open Matrix Finset
open scoped Matrix
namespace OpenQuantumProblem35
open Shadow
noncomputable section

def flat {X : Type} [DecidableEq X] (N : ℕ) : Matrix X X ℂ :=
  (N : ℂ)⁻¹ • (1 : Matrix X X ℂ)

theorem flat_factor (X : Type) [DecidableEq X] [Fintype X] (N : ℕ) :
    ∃ M : Matrix X X ℂ, M * Mᴴ = flat N := by
  refine ⟨(((Real.sqrt N : ℝ) : ℂ)⁻¹ • (1 : Matrix X X ℂ)), ?_⟩
  have he : ((Real.sqrt N : ℝ) : ℂ)^2 = N := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ))
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp [flat,← sq,he]

theorem flat_bits (n : ℕ) : UniformBits (n := n) (flat (2^n)) := by
  intro A s hs ho
  simp only [evalBit,flat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.prod_sum, ← mul_sum]
  push_cast
  rw [mul_comm _ ((2 : ℂ)^n), ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

theorem flat_bound (n : ℕ) (b : ℝ)
    (dual : ∀ P, Dual.Feasible n 1 P → ∑ j ∈ range (n+1), P j ≤ (2:ℝ)^n * b) :
    let Q : BitQ n := flat (2^n)
    (Q * Q).trace.re ≤ b := by
  obtain ⟨M,hm⟩ := flat_factor (Config n 2) (2^n)
  have hu := flat_bits n
  rw [← hm] at hu
  have he := dual _ (feasible M hu)
  rw [sectors_total, hm] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem flat_bits_8 :
    let Q : BitQ 8 := flat (2^8)
    (Q * Q).trace.re ≤ 3/16 := by
  apply flat_bound
  intro P h
  simpa only [show (2 : ℝ)^8 = 256 by norm_num] using Dual.boundC049 P h

theorem flat_bits_10 :
    let Q : BitQ 10 := flat (2^10)
    (Q * Q).trace.re ≤ 1/4 := by
  apply flat_bound
  intro P h
  simpa only [show (2 : ℝ)^10 = 1024 by norm_num] using Dual.boundC050 P h

theorem flat_bits_11 :
    let Q : BitQ 11 := flat (2^11)
    (Q * Q).trace.re ≤ 1/2 := by
  apply flat_bound
  intro P h
  simpa only [show (2 : ℝ)^11 = 2048 by norm_num] using Dual.boundC051 P h

theorem flat_bits_12 :
    let Q : BitQ 12 := flat (2^12)
    (Q * Q).trace.re ≤ 5/64 := by
  apply flat_bound
  intro P h
  simpa only [show (2 : ℝ)^12 = 4096 by norm_num] using Dual.boundC052 P h

theorem one_column {n : ℕ} (ψ : StateVector n (2*1)) :
    (binaryRegisterMatrix ψ).rank ≤ 1 := by
  simpa [Config] using Matrix.rank_le_card_width (binaryRegisterMatrix ψ)

theorem not_exists_ame_qubits_8_10_11_12 :
    ¬ ExistsAME 8 2 ∧ ¬ ExistsAME 10 2 ∧ ¬ ExistsAME 11 2 ∧ ¬ ExistsAME 12 2 := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨ψ,h⟩
    exact (by decide : ¬ (6 ≤ 1))
      ((ame_composite_binary_purity_and_rank_8 1 (by decide) ψ h).2.trans (one_column ψ))
  · rintro ⟨ψ,h⟩
    exact (by decide : ¬ (4 ≤ 1))
      ((ame_composite_binary_purity_and_rank_10 1 (by decide) ψ h).2.trans (one_column ψ))
  · rintro ⟨ψ,h⟩
    exact (by decide : ¬ (2 ≤ 1))
      ((ame_composite_binary_purity_and_rank_11 1 (by decide) ψ h).2.trans (one_column ψ))
  · rintro ⟨ψ,h⟩
    exact (by decide : ¬ (13 ≤ 1))
      ((ame_composite_binary_purity_and_rank_12 1 (by decide) ψ h).2.trans (one_column ψ))

end
end OpenQuantumProblem35
