module
public import OQP35Universal.Defs

@[expose] public section
open Finset Matrix
open scoped Matrix
namespace OpenQuantumProblem35.Shadow

noncomputable section

abbrev Kernel (X : Type) := X → X → X → X → ℂ

variable {X Y : Type} [Fintype X] [Fintype Y]

def value (Q : Matrix X X ℂ) (K : Kernel X) : ℂ :=
  ∑ x, ∑ y, ∑ z, ∑ w, Q x y * Q z w * K x y z w

def Gram (K : Kernel X) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (F : I → X → X → ℂ),
    ∀ x y z w, K x y z w = ∑ i, F i x y * star (F i w z)

def twist (K : Kernel X) : Kernel X := fun x y z w => K x w z y
def swapTwist (K : Kernel X) : Kernel X := fun x y z w => K x z w y

theorem gram_eval (Q : Matrix X X ℂ) (h : Q.IsHermitian) (K : Kernel X)
    (hg : Gram K) : 0 ≤ (value Q K).re := by
  obtain ⟨I, inst, F, hf⟩ := hg
  let a := fun i => ∑ x, ∑ y, Q x y * F i x y
  have he : value Q K = ∑ i, a i * star (a i) := by
    simp only [value, hf, a, star_sum, star_mul, mul_sum, sum_mul]
    conv_lhs =>
      arg 2; ext x; arg 2; ext y; arg 2; ext z; rw [sum_comm]
    conv_lhs =>
      arg 2; ext x; arg 2; ext y; rw [sum_comm]
    conv_lhs =>
      arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => arg 2; ext x; arg 2; ext y; rw [sum_comm]
    conv_lhs => arg 2; ext x; rw [sum_comm]
    conv_lhs => rw [sum_comm]
    conv_lhs => arg 2; ext w; arg 2; ext x; rw [sum_comm]
    conv_lhs => arg 2; ext w; rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun z _ =>
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show star (Q w z) = Q z w from congrFun (congrFun h z) w]
    ring
  rw [he, Complex.re_sum]
  exact sum_nonneg fun i _ => by simp [Complex.mul_conj, Complex.normSq_nonneg]

theorem gram_prod {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Type}
    [∀ i, Fintype (D i)] (K : ∀ i, Kernel (D i)) (h : ∀ i, Gram (K i)) :
    Gram (X := ∀ i, D i) (fun x y z w => ∏ i, K i (x i) (y i) (z i) (w i)) := by
  choose I inst F hf using h
  let : ∀ i, Fintype (I i) := inst
  refine ⟨∀ i, I i, inferInstance, fun a x y => ∏ i, F i (a i) (x i) (y i), ?_⟩
  intro x y z w
  simp only [hf, Fintype.prod_sum, star_prod, prod_mul_distrib]

omit [Fintype X] [Fintype Y] in
theorem gram_pair (K : Kernel X) (L : Kernel Y)
    (hk : Gram K) (hl : Gram L) :
    Gram (X := X × Y) (fun x y z w => K x.1 y.1 z.1 w.1 * L x.2 y.2 z.2 w.2) := by
  obtain ⟨I, inst, F, hf⟩ := hk
  obtain ⟨J, inst', G, hg⟩ := hl
  refine ⟨I × J, inferInstance, fun a x y => F a.1 x.1 y.1 * G a.2 x.2 y.2, ?_⟩
  intro x y z w
  simp only [hf, hg, Fintype.sum_prod_type, mul_sum, sum_mul, star_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring


theorem twist_nonneg (M : Matrix X Y ℂ) (K : Kernel X) (hg : Gram K) :
    0 ≤ (value (M * Mᴴ) (twist K)).re := by
  obtain ⟨I, inst, F, hf⟩ := hg
  let A := fun i a b => ∑ x, ∑ w, M x a * star (M w b) * F i x w
  have he : value (M * Mᴴ) (twist K) =
      ∑ i, ∑ a, ∑ b, A i a b * star (A i a b) := by
    simp only [value, twist, hf, A, Matrix.mul_apply, conjTranspose_apply, star_sum,
      star_mul, star_star, mul_sum, sum_mul]
    conv_lhs => arg 2; ext x; arg 2; ext y; arg 2; ext z; rw [sum_comm]
    conv_lhs => arg 2; ext x; arg 2; ext y; rw [sum_comm]
    conv_lhs => arg 2; ext x; rw [sum_comm]
    conv_lhs => rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext x; arg 2; ext y; arg 2; ext z; arg 2; ext w; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext x; arg 2; ext y; arg 2; ext z; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext x; arg 2; ext y; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext x; rw [sum_comm]
    conv_lhs => arg 2; ext i; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext x; arg 2; ext y; arg 2; ext z; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext x; arg 2; ext y; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext x; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext b; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext b; arg 2; ext y; rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    refine sum_congr rfl fun a _ => ?_
    refine sum_congr rfl fun b _ => ?_
    refine sum_congr rfl fun y _ => ?_
    refine sum_congr rfl fun z _ => ?_
    refine sum_congr rfl fun x _ => ?_
    refine sum_congr rfl fun w _ => ?_
    ring
  simp only [he, Complex.re_sum]
  exact sum_nonneg fun i _ => sum_nonneg fun a _ => sum_nonneg fun b _ =>
    by simp [Complex.mul_conj, Complex.normSq_nonneg]


theorem swapTwist_nonneg (M : Matrix X Y ℂ) (K : Kernel X) (hg : Gram K) :
    0 ≤ (value (M * Mᴴ) (swapTwist K)).re := by
  obtain ⟨I, inst, F, hf⟩ := hg
  let A := fun i a b => ∑ x, ∑ w, M x a * M w b * F i x w
  have he : value (M * Mᴴ) (swapTwist K) =
      ∑ i, ∑ a, ∑ b, A i a b * star (A i a b) := by
    simp only [value, swapTwist, hf, A, Matrix.mul_apply, conjTranspose_apply, star_sum,
      star_mul, mul_sum, sum_mul]
    conv_lhs => arg 2; ext x; arg 2; ext y; arg 2; ext z; rw [sum_comm]
    conv_lhs => arg 2; ext x; arg 2; ext y; rw [sum_comm]
    conv_lhs => arg 2; ext x; rw [sum_comm]
    conv_lhs => rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext x; arg 2; ext y; arg 2; ext z; arg 2; ext w; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext x; arg 2; ext y; arg 2; ext z; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext x; arg 2; ext y; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext x; rw [sum_comm]
    conv_lhs => arg 2; ext i; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext x; arg 2; ext y; arg 2; ext z; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext x; arg 2; ext y; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext x; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext b; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext b; arg 2; ext y; arg 2; ext x; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext b; arg 2; ext y; rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    refine sum_congr rfl fun a _ => ?_
    refine sum_congr rfl fun b _ => ?_
    refine sum_congr rfl fun y _ => ?_
    refine sum_congr rfl fun w _ => ?_
    refine sum_congr rfl fun x _ => ?_
    refine sum_congr rfl fun z _ => ?_
    ring
  simp only [he, Complex.re_sum]
  exact sum_nonneg fun i _ => sum_nonneg fun a _ => sum_nonneg fun b _ =>
    by simp [Complex.mul_conj, Complex.normSq_nonneg]

end
end OpenQuantumProblem35.Shadow
