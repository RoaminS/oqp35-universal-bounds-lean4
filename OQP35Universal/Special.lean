module
public import OQP35Universal.Tensor
@[expose] public section
open Finset Matrix
open scoped Matrix
namespace OpenQuantumProblem35.Shadow
noncomputable section

variable {l : ℕ}

def lastP (j : ℕ) : Kernel (Fin l) := if j = 0 then ident else active

def lastW (g : Bool) (i : ℕ) : Kernel (Fin l) := fun x y z w =>
  (Dual.extra l g i 0 : ℂ) * lastP 0 x y z w +
  (Dual.extra l g i 1 : ℂ) * lastP 1 x y z w

theorem scale_gram {X : Type} (m : ℕ) (K : Kernel X) (h : Gram K) :
    Gram (X := X) (fun x y z w => (m : ℂ) * K x y z w) := by
  obtain ⟨I, inst, F, hf⟩ := h
  refine ⟨Fin m × I, inferInstance, fun p => F p.2, fun x y z w => ?_⟩
  simp [hf, Fintype.sum_prod_type]

theorem lastM [NeZero l] (i : ℕ) : Gram (twist (lastW (l := l) false i)) := by
  have he : twist (lastW (l := l) false i) = fun a b c d => (l : ℂ) * lastP i a b c d := by
    funext a b c d
    have e : ident a d c b = exchange a b c d := by simp [ident,exchange,eq_comm]
    have f : exchange a d c b = ident a b c d := by simp [ident,exchange,eq_comm]
    by_cases h : i = 0 <;> simp [twist, lastW, Dual.extra, lastP, active, h, e, f]; ring
  rw [he]
  apply scale_gram
  unfold lastP
  split
  · exact ident_gram
  · exact active_gram

theorem lastG (i : ℕ) : Gram (untwist (lastW (l := l) true i)) := by
  let ε : ℂ := if i = 0 then -1 else 1
  have he : untwist (lastW (l := l) true i) = fun a b c d =>
      (l : ℂ) * pm ε a d b c := by
    funext a b c d
    by_cases h : i = 0 <;> simp [untwist, lastW, Dual.extra, lastP, active, h, pm, ε] <;> ring
  rw [he]
  exact scale_gram _ _ (swap_gram ε (by unfold ε; split <;> norm_num)
    (by unfold ε; split <;> simp))

def joinK {X Y : Type} (K : Kernel X) (L : Kernel Y) : Kernel (X × Y) :=
  fun x y z w => K x.1 y.1 z.1 w.1 * L x.2 y.2 z.2 w.2

abbrev Joint (n l : ℕ) := Config n 2 × Fin l
abbrev JointQ (n l : ℕ) := Matrix (Joint n l) (Joint n l) ℂ

variable {n : ℕ}

def jointP (Q : JointQ n l) (s : Finset (Fin n)) (j : ℕ) :=
  (value Q (joinK (bits (localP s)) (lastP j))).re

def jointS (Q : JointQ n l) (j : ℕ) :=
  ∑ s ∈ powersetCard (j/2) univ, jointP Q s (j%2)

theorem splitRange (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (m * 2), f i = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      Nat.mul_comm 2 m, add_assoc]


theorem val_add {X : Type} [Fintype X] (Q : Matrix X X ℂ) (A B : Kernel X)
    (a b : ℤ) :
    (value Q (fun x y z w => (a : ℂ) * A x y z w + (b : ℂ) * B x y z w)).re =
    (a : ℝ) * (value Q A).re + (b : ℝ) * (value Q B).re := by
  let L : Bool → Kernel X := fun j => if j then B else A
  let c : Bool → ℤ := fun j => if j then b else a
  have he := value_lin univ Q (fun x y z w =>
    (a : ℂ) * A x y z w + (b : ℂ) * B x y z w) L c
    (by intro x y z w; simp [L,c,add_comm])
  simpa [L,c,add_comm] using he

theorem joint_transform (Q : JointQ n l) (g : Bool) (t : Finset (Fin n)) (r : ℕ) :
    (value Q (joinK (bits (localW g t)) (lastW g r))).re =
      ∑ s ∈ univ.powerset, (Dual.weight g t s : ℝ) *
      ((Dual.extra l g r 0 : ℝ) * jointP Q s 0 + (Dual.extra l g r 1 : ℝ) * jointP Q s 1) := by
  have h := value_lin (univ : Finset (Fin n)).powerset Q
    (joinK (bits (localW g t)) (lastW g r))
    (fun s => joinK (bits (localP s)) (lastW g r)) (Dual.weight g t)
    (by
      intro x y z w
      simp only [joinK, bit_expand, sum_mul, mul_assoc])
  rw [h]
  refine sum_congr rfl fun s _ => congrArg (fun a : ℝ => (Dual.weight g t s : ℝ) * a) ?_
  unfold jointP
  rw [← val_add]
  congr 2
  funext x y z w
  unfold joinK lastW
  ring

variable {Y : Type} [Fintype Y]

theorem joint_row [NeZero l] (hl : l ≠ 1) (M : Matrix (Joint n l) Y ℂ)
    (g : Bool) (i : ℕ) :
    0 ≤ ∑ j ∈ range ((n+1)*2), (Dual.row n l g i j : ℝ) * jointS (M * Mᴴ) j := by
  let Q := M * Mᴴ
  have hn (t : Finset (Fin n)) :
      0 ≤ (value Q (joinK (bits (localW g t)) (lastW g (i%2)))).re := by
    cases g
    · exact twist_nonneg M _ (gram_pair _ _ (gram_prod (fun j => twist (localW false t j))
        (localM_gram t)) (lastM (i%2)))
    · exact swapTwist_nonneg M _ (gram_pair _ _ (gram_prod (fun j => untwist (localW true t j))
        (localG_gram t)) (lastG (i%2)))
  have he := sum_nonneg (s := powersetCard (i/2) univ) (fun t _ => hn t)
  simp_rw [joint_transform] at he
  rw [sum_comm, sum_powerset, card_univ, Fintype.card_fin] at he
  rw [splitRange]
  apply he.trans_eq
  refine sum_congr rfl fun j _ => ?_
  have h1 : (2*j+1)/2 = j := by omega
  have h2 : (2*j+1)%2 = 1 := by omega
  simp only [jointS, h1, h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_mod_right, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_mul, ← Int.cast_sum, Dual.weight_sum, (mem_powersetCard.mp hs).2]
  simp [Dual.row, hl, h1, h2, Q]
  split <;> ring

end
end OpenQuantumProblem35.Shadow
