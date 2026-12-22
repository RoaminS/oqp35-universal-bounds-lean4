module
public import OQP35Universal.Krawtchouk

@[expose] public section
open Finset
namespace OpenQuantumProblem35.Dual
noncomputable section

variable {n : ℕ}

def weight (g : Bool) (t s : Finset (Fin n)) : ℤ :=
  (if g then (-1)^s.card else 1) * ((-1)^(t ∩ s).card * 3^(t.card - (t ∩ s).card))

theorem weight_sum (g : Bool) (s : Finset (Fin n)) (i : ℕ) :
    ∑ t ∈ powersetCard i univ, weight g t s =
    (if g then (-1 : ℤ)^s.card else 1) * kr n i s.card := by
  rw [← binary_row, mul_sum]
  exact sum_congr rfl fun t ht => by rw [weight, (mem_powersetCard.mp ht).2]

theorem expand (A B : Fin n → ℂ) (g : Bool) (t : Finset (Fin n)) :
    ∏ j, ((if j ∈ t then (3 : ℂ) else 1) * A j +
      (if g then (-1 : ℂ) else 1) * (if j ∈ t then (-1 : ℂ) else 1) * B j) =
    ∑ s ∈ univ.powerset, (weight g t s : ℂ) *
      ∏ j, (if j ∈ s then B j else A j) := by
  simp_rw [add_comm ((if _ then (3 : ℂ) else 1) * _)]
  rw [prod_add]
  refine sum_congr rfl fun s _ => ?_
  have h1 : (∏ j ∈ s, if j ∈ t then (-1 : ℂ) else 1) = (-1 : ℂ)^(t ∩ s).card := by
    rw [← prod_filter, prod_const]
    have he : s.filter (fun j => j ∈ t) = t ∩ s := by ext; simp [and_comm]
    rw [he]
  have h2 : (∏ j ∈ univ \ s, if j ∈ t then (3 : ℂ) else 1) =
      (3 : ℂ)^(t.card - (t ∩ s).card) := by
    rw [← prod_filter, prod_const]
    have he : (univ \ s).filter (fun j => j ∈ t) = t \ s := by ext; simp [and_comm]
    rw [he, show (t \ s).card = t.card - (t ∩ s).card by
      have := card_sdiff_add_card_inter t s
      omega]
  have hf : (∏ j, (if j ∈ s then B j else A j)) =
      (∏ j ∈ s, B j) * ∏ j ∈ univ \ s, A j := by
    conv_lhs => rw [← sdiff_union_of_subset (subset_univ s), prod_union sdiff_disjoint, mul_comm]
    exact congrArg₂ (· * ·) (prod_congr rfl fun j hj => by simp [hj])
      (prod_congr rfl fun j hj => by simp [(mem_sdiff.mp hj).2])
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, h1, h2, hf]
  unfold weight
  cases g <;> simp only [Bool.false_eq_true, ↓reduceIte, one_pow, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat] <;> ring

end
end OpenQuantumProblem35.Dual
