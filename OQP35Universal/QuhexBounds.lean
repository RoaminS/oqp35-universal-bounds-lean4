module
public import OQP35Universal.Conditioned
public import OQP35Universal.CompositeRank

@[expose] public section
open Matrix
open scoped Matrix
namespace OpenQuantumProblem35
open Shadow

theorem mixed6 {Y : Type} [Fintype Y] (M : Matrix (Joint 10 6) Y ℂ)
    (hu : JointUniform (M * Mᴴ)) :
    ((M * Mᴴ) * (M * Mᴴ)).trace.re ≤ 101 / 420 := by
  have hh := Dual.boundJ120 _ (joint_feasible (by decide) M hu)
  have he := (joint_total (M * Mᴴ)).symm.trans_le hh
  norm_num at he
  linarith

theorem mixed2 {Y : Type} [Fintype Y] (M : Matrix (Joint 10 2) Y ℂ)
    (hu : JointUniform (M * Mᴴ)) :
    ((M * Mᴴ) * (M * Mᴴ)).trace.re ≤ 1 / 2 := by
  have hh := Dual.boundJ047 _ (joint_feasible (by decide) M hu)
  have he := (joint_total (M * Mᴴ)).symm.trans_le hh
  norm_num at he
  linarith

theorem ame_11_6_ten_qutrit_purity_and_rank (ψ : StateVector 11 6) (hψ : IsAME ψ) :
    (tenQutritReduced ψ * tenQutritReduced ψ).trace.re ≤ (101 : ℝ) / 420 ∧
      5 ≤ (tenQutritMatrix ψ).rank := by
  have hp := mixed6 (tenQutritMatrix ψ) (joint6 hψ)
  refine ⟨hp, ?_⟩
  have hh := rank_ge_of_purity_le (tenQutritMatrix ψ) _ (joint_trace (joint6 hψ)) hp
  by_contra! h
  have hu : ((tenQutritMatrix ψ).rank : ℝ) ≤ 4 := by
    exact_mod_cast (show (tenQutritMatrix ψ).rank ≤ 4 by omega)
  linarith

theorem scaled_factor {X Y : Type} [Fintype Y] (M : Matrix X Y ℂ) :
    (((Real.sqrt 3 : ℝ) : ℂ) • M) * (((Real.sqrt 3 : ℝ) : ℂ) • M)ᴴ =
      (3 : ℂ) • (M * Mᴴ) := by
  have hc : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp [← sq,hc]

theorem ame_11_6_conditioned_trit_purity_and_rank (ψ : StateVector 11 6) (hψ : IsAME ψ)
    (s : Fin 3) :
    (conditionedBinaryReduced ψ s).trace = 1 ∧
      (conditionedBinaryReduced ψ s * conditionedBinaryReduced ψ s).trace.re ≤ (1 : ℝ) / 2 ∧
      2 ≤ (conditionedBinaryMatrix ψ s).rank := by
  let M := conditionedBinaryMatrix ψ s
  let R : Matrix (Joint 10 2) (Config 10 3) ℂ := fun x y => M (appendBit x) y
  have hf : (((Real.sqrt 3 : ℝ) : ℂ) • R) * (((Real.sqrt 3 : ℝ) : ℂ) • R)ᴴ = conditionQ ψ s := by
    rw [scaled_factor]
    rfl
  have hu := joint2 hψ s
  rw [← hf] at hu
  have hp := mixed2 _ hu
  rw [hf, ← condition_square] at hp
  have ht := condition_trace hψ s
  refine ⟨ht,hp,?_⟩
  let V := ((Real.sqrt 3 : ℝ) : ℂ) • M
  have hV : V * Vᴴ = conditionedBinaryReduced ψ s := scaled_factor M
  rw [← hV] at hp ht
  have hh := rank_ge_of_purity_le V _ ht hp
  have hr : V.rank ≤ M.rank := by
    have he : V = (((Real.sqrt 3 : ℝ) : ℂ) • (1 : Matrix (Config 11 2) (Config 11 2) ℂ)) * M := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [he]
    exact rank_mul_le_right ..
  change 2 ≤ M.rank
  by_contra! h
  have hk : (V.rank : ℝ) ≤ 1 := by exact_mod_cast (show V.rank ≤ 1 by omega)
  linarith

end OpenQuantumProblem35
