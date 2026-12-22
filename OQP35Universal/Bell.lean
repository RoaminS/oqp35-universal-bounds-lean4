module
public import OQP35Universal.Defs

@[expose] public section
open Finset
namespace OpenQuantumProblem35

noncomputable def bell2 : StateVector 2 2 :=
  mkStateVector fun x => if x 0 = x 1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

theorem bell_perm (π : Equiv.Perm (Fin 2)) : permuteState π bell2 = bell2 := by
  ext x
  have he : x (π 0) = x (π 1) ↔ x 0 = x 1 := by
    have hn : π 0 ≠ π 1 := π.injective.ne (by decide)
    generalize π 0 = i, π 1 = j at *
    fin_cases i <;> fin_cases j <;> first | contradiction | exact Iff.rfl | exact eq_comm
  simp [permuteState, bell2, mkStateVector, permuteConfig, he]

def bitPair : Fin 2 × Fin 2 ≃ Config 2 2 where
  toFun p := ![p.1, p.2]
  invFun x := (x 0, x 1)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

@[simp] theorem bitPair_apply (i j : Fin 2) : bitPair (i,j) = ![i,j] := rfl

theorem bell_isAME : IsAME bell2 := by
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hc : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hr
  constructor
  · have hh : ‖bell2‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp bitPair, Fintype.sum_prod_type]
      norm_num [Fin.sum_univ_two, bell2, mkStateVector, inv_pow, hr,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    unfold IsNormalized
    nlinarith [norm_nonneg bell2]
  · intro π
    rw [bell_perm]
    change reducedDensityFirst 1 (by decide) bell2 = maximallyMixed 1 2
    ext x y : 1
    let e : Fin 2 ≃ Config 1 2 := (Equiv.funUnique (Fin 1) (Fin 2)).symm
    have eq : x = y ↔ x 0 = y 0 := by
      constructor
      · exact fun h => congrFun h 0
      · intro h
        funext i
        fin_cases i
        exact h
    change (∑ z : Config 1 2, bell2 (combineFirst 1 (by decide) x z) *
      star (bell2 (combineFirst 1 (by decide) y z))) = _
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    simp [bell2, mkStateVector, combineFirst, e, Equiv.funUnique, maximallyMixed,
      Matrix.one_apply, eq, Config]
    generalize x 0 = i, y 0 = j
    fin_cases i <;> fin_cases j <;> norm_num [← mul_inv, ← sq, hc]

theorem exists_ame_2_2 : ExistsAME 2 2 := ⟨bell2, bell_isAME⟩
end OpenQuantumProblem35
