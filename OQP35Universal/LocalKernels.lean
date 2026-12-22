module
public import OQP35Universal.HermitianBasis
public import OQP35Universal.ShadowPurity

@[expose] public section
open Finset
namespace OpenQuantumProblem35.Shadow
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def ident : Kernel X := fun x y z w => if x = y ∧ z = w then 1 else 0
def exchange : Kernel X := fun x y z w => if x = w ∧ y = z then 1 else 0
def active : Kernel X := fun x y z w =>
  (Fintype.card X : ℂ) * exchange x y z w - ident x y z w

omit [Fintype X] in
theorem ident_gram : Gram (ident (X := X)) := by
  refine ⟨Unit, inferInstance, fun _ x y => if x = y then 1 else 0, ?_⟩
  intro x y z w
  by_cases hw : z = w
  · simp [ident, hw]
  · simp [ident, hw, Ne.symm hw]

theorem active_gram [Nonempty X] : Gram (active (X := X)) := by
  classical
  obtain ⟨I, inst, b, j, hj⟩ := basis_eye X
  let F (i : I) (x y : X) := (‖eye X‖ : ℂ) * (b i).val (x,y)
  refine ⟨I, inst, fun i x y => if i = j then 0 else F i x y, ?_⟩
  intro x y z w
  have he (a c : X) : F j a c = if a = c then 1 else 0 := by
    have hh : (‖eye X‖ : ℂ) ≠ 0 := by exact_mod_cast (eye_pos X).ne'
    unfold F
    rw [hj]
    change (‖eye X‖ : ℂ) * (‖eye X‖⁻¹ • (eye X).val (a,c)) = _
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
    rfl
  have hs : ∑ i, F i x y * star (F i w z) = (Fintype.card X : ℂ) * exchange x y z w := by
    have hsq : (‖eye X‖ : ℂ)^2 = Fintype.card X := by exact_mod_cast eye_sq X
    have hterm (i : I) : F i x y * star (F i w z) =
        (‖eye X‖ : ℂ)^2 * ((b i).val (x,y) * star ((b i).val (w,z))) := by
      unfold F
      rw [star_mul, show star (‖eye X‖ : ℂ) = _ from Complex.conj_ofReal _]
      ring
    simp_rw [hterm]
    rw [← mul_sum, completeness b, hsq]
    simp [exchange]
  have heq (i : I) :
      (if i = j then 0 else F i x y) * star (if i = j then 0 else F i w z) =
        F i x y * star (F i w z) - (if i = j then F j x y * star (F j w z) else 0) := by
    by_cases h : i = j <;> simp [h]
  simp_rw [heq]
  rw [sum_sub_distrib, hs, sum_ite_eq']
  by_cases h : z = w
  · simp [he, h, active, ident]
  · simp [he, h, Ne.symm h, active, ident]

def pm (ε : ℂ) : Kernel X := fun x y z w => ident x y z w + ε * exchange x y z w

theorem swap_gram (ε : ℂ) (hs : ε^2 = 1) (hr : star ε = ε) :
    Gram (X := X) (fun x y z w => pm ε x w y z) := by
  let E (p : X × X) (x y : X) : ℂ := if p = (x,y) then 1 else 0
  let T (p : X × X) (x y : X) := E p x y + ε * E p y x
  let c : ℂ := (Real.sqrt 2 : ℝ)⁻¹
  have hc : c * star c = 1 / 2 := by
    have hh : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    simp [c, ← sq, hh]
  refine ⟨X × X, inferInstance, fun p x y => c * T p x y, ?_⟩
  intro x y z w
  have ht (p : X × X) (i j : X) : star (T p i j) = T p i j := by
    unfold T
    rw [star_add, star_mul, hr]
    simp [E, apply_ite (star : ℂ → ℂ)]
  have he (p : X × X) : c * T p x y * star (c * T p w z) =
      (1/2 : ℂ) * (E p x y * T p w z + ε * (E p y x * T p w z)) := by
    rw [star_mul, ht, ← hc]
    unfold T
    ring
  simp_rw [he]
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  simp only [E, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  simp only [T, E, Prod.mk.injEq, pm, ident, exchange]
  split_ifs <;> grind

end
end OpenQuantumProblem35.Shadow
