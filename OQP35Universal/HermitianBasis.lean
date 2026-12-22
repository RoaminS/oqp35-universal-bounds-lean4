module
public import OQP35Universal.Defs

@[expose] public section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace OpenQuantumProblem35.Shadow

noncomputable section
variable (X : Type) [Fintype X] [DecidableEq X]

abbrev Rows := EuclideanSpace ℂ (X × X)

def Herm : Submodule ℝ (Rows X) where
  carrier := {A | ∀ x y, star (A (x,y)) = A (y,x)}
  zero_mem' := by simp
  add_mem' := by
    intro A B ha hb x y
    change ∀ x y, star (A (x,y)) = A (y,x) at ha
    change ∀ x y, star (B (x,y)) = B (y,x) at hb
    simp [ha, hb]
  smul_mem' := by
    intro r A ha x y
    change ∀ x y, star (A (x,y)) = A (y,x) at ha
    simp [ha, Complex.real_smul]

def eye : Herm X :=
  ⟨WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0, by
    intro x y
    by_cases h : x = y <;> simp [h, Ne.symm]⟩

theorem eye_sq : ‖eye X‖ ^ 2 = (Fintype.card X : ℝ) := by
  change ‖(eye X).val‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp [eye, apply_ite]

variable [Nonempty X]
def unitEye : Herm X := ‖eye X‖⁻¹ • eye X

theorem eye_pos : 0 < ‖eye X‖ := by
  have hh : (0 : ℝ) < Fintype.card X := by positivity
  nlinarith [eye_sq X, norm_nonneg (eye X)]

theorem norm_unitEye : ‖unitEye X‖ = 1 := by
  rw [unitEye, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (eye_pos X).ne']


theorem basis_eye :
    ∃ (I : Type) (_inst : Fintype I) (b : OrthonormalBasis I ℝ (Herm X)) (i : I),
      b i = unitEye X := by
  let s : Set (Herm X) := {unitEye X}
  have ho : Orthonormal ℝ (fun x : s => (x.val : Herm X)) := by
    constructor
    · intro x
      change ‖x.val‖ = 1
      rw [show x.val = unitEye X from x.property, norm_unitEye]
    · intro i j hij
      exact False.elim (hij (Subtype.ext ((show i.val = unitEye X from i.property).trans
        (show j.val = unitEye X from j.property).symm)))
  obtain ⟨u,b,hu,hb⟩ := ho.exists_orthonormalBasis_extension
  refine ⟨↥u, inferInstance, b, ⟨unitEye X,hu (Set.mem_singleton _)⟩, ?_⟩
  rw [hb]

variable {X}
def reflRow (x y : X) (c : ℂ) : Herm X :=
  ⟨WithLp.toLp 2 fun p => (if p = (x,y) then c else 0) +
    (if p = (y,x) then star c else 0), by
      intro i j
      simp only [star_add, Prod.mk.injEq]
      rw [apply_ite (star : ℂ → ℂ), apply_ite (star : ℂ → ℂ), star_star, star_zero, add_comm]
      simp only [and_comm]⟩


omit [Nonempty X]
theorem inner_reflRow (A : Herm X) (x y : X) (c : ℂ) :
    ⟪A, reflRow x y c⟫_ℝ = 2 * (star (A.val (x,y)) * c).re := by
  change ⟪A.val, (reflRow x y c).val⟫_ℝ = _
  rw [PiLp.inner_apply]
  simp_rw [real_inner_eq_re_inner ℂ]
  have ha : star (A.val (x,y)) = A.val (y,x) := A.property x y
  simp only [reflRow, RCLike.inner_apply, add_mul, ite_mul, zero_mul, RCLike.re_to_complex,
    Complex.add_re, apply_ite Complex.re, Complex.zero_re, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [← ha]
  simp [Complex.mul_re]
  ring


variable {I : Type} [Fintype I]

theorem expansion (b : OrthonormalBasis I ℝ (Herm X)) (x y z w : X) (c : ℂ) :
    ∑ i, (2 * (star ((b i).val (x,y)) * c).re : ℝ) • (b i).val (z,w) =
      (if (z,w) = (x,y) then c else 0) +
      (if (z,w) = (y,x) then star c else 0) := by
  let f : Herm X →ₗ[ℝ] ℂ :=
    { toFun := fun A => A.val (z,w)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he := congrArg f (b.sum_repr (reflRow x y c))
  simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply, inner_reflRow] at he
  exact he

theorem completeness (b : OrthonormalBasis I ℝ (Herm X)) (x y z w : X) :
    ∑ i, (b i).val (x,y) * star ((b i).val (w,z)) =
      (if (x,y) = (w,z) then 1 else 0) := by
  have h := expansion b w z x y 1
  have g := expansion b w z x y Complex.I
  have he : ∀ a d : ℂ, a * star d =
      ((2 * (star d * 1).re : ℝ) • a -
        Complex.I * ((2 * (star d * Complex.I).re : ℝ) • a)) / 2 := by
    intro a d
    apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  simp_rw [he, ← sum_div, sum_sub_distrib, ← mul_sum, h, g]
  split_ifs <;> simp

end
end OpenQuantumProblem35.Shadow
