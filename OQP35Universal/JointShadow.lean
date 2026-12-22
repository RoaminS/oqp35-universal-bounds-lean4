module
public import OQP35Universal.Special
public import OQP35Universal.BinaryShadow

@[expose] public section
open Finset Matrix
open scoped Matrix
namespace OpenQuantumProblem35.Shadow
noncomputable section

variable {n l : ℕ}

def jointEval (Q : JointQ n l) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin l) (Fin l) ℂ) : ℂ :=
  ∑ x, ∑ y, Q x y * ((∏ i, A i (x.1 i) (y.1 i)) * B x.2 y.2)

def JointUniform (Q : JointQ n l) : Prop :=
  ∀ (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin l) (Fin l) ℂ)
    (s : Finset (Fin n)), s.card ≤ 4 → (∀ i ∉ s, A i = 1) →
    jointEval Q A B * ((2 : ℂ)^n * l) = (∏ i, (A i).trace) * B.trace

theorem joint_trace [NeZero l] {Q : JointQ n l} (hu : JointUniform Q) : Q.trace = 1 := by
  have he := hu (fun _ => 1) 1 ∅ (by simp) (by simp)
  have heq (x y : Joint n l) :
      (∏ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x.1 i) (y.1 i)) *
        (1 : Matrix (Fin l) (Fin l) ℂ) x.2 y.2 = if x = y then 1 else 0 := by
    obtain ⟨a,b⟩ := x
    obtain ⟨c,d⟩ := y
    by_cases h : a = c
    · subst c
      simp [Matrix.one_apply]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [prod_eq_zero (mem_univ i) (by simp [hi])]
      simp [h]
  simp only [jointEval, heq] at he
  simp [mul_ite, Matrix.trace_one] at he
  apply mul_right_cancel₀ (show (2 : ℂ)^n * l ≠ 0 from
    mul_ne_zero (by norm_num) (by exact_mod_cast NeZero.ne l))
  rw [one_mul]
  exact he

theorem local_active_trace (z w : Fin l) :
    (∑ x : Fin l, active x x z w) = 0 := by
  simp only [active, exchange, ident, sum_sub_distrib, ← mul_sum, ite_and]
  by_cases h : z = w <;> simp [h,eq_comm]

theorem joint_low [NeZero l] {Q : JointQ n l} (hu : JointUniform Q)
    (s : Finset (Fin n)) (hs : s.card ≤ 4) (j : ℕ) (hne : s.Nonempty ∨ j ≠ 0) :
    jointP Q s j = 0 := by
  have aux (z w : Joint n l) :
      ∑ x, ∑ y, Q x y * Q z w * joinK (bits (localP s)) (lastP j) x y z w = 0 := by
    let A : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
      fun i x y => if i ∈ s then active x y (z.1 i) (w.1 i) else (1 : Matrix _ _ ℂ) x y
    let B : Matrix (Fin l) (Fin l) ℂ := fun a b => lastP j a b z.2 w.2
    have hh := hu A B s hs (by intro i hi; ext; simp [A,hi])
    have htr : (∏ i, (A i).trace) * B.trace = 0 := by
      rcases hne with ⟨k,hk⟩|hj
      · apply mul_eq_zero_of_left
        apply prod_eq_zero (mem_univ k)
        simp [A,hk, Matrix.trace, Matrix.diag, local_active_trace]
      · simp [B,lastP,hj, Matrix.trace, Matrix.diag, local_active_trace]
    rw [htr] at hh
    have h0 := (mul_eq_zero.mp hh).resolve_right (mul_ne_zero (by norm_num) (by exact_mod_cast NeZero.ne l))
    by_cases hw : ∀ i ∉ s, z.1 i = w.1 i
    · rw [← mul_zero (Q z w), ← h0]
      simp only [jointEval, mul_sum, bits, joinK]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      have he : (∏ i, localP s i (x.1 i) (y.1 i) (z.1 i) (w.1 i)) =
          ∏ i, A i (x.1 i) (y.1 i) := by
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ s
        · simp [localP,A,hi]
        · simp [localP,A,hi,ident,hw i hi,Matrix.one_apply]
      rw [he, mul_comm (Q x y), mul_assoc]
    · push Not at hw
      obtain ⟨i,hi,hzw⟩ := hw
      refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => mul_eq_zero_of_right _ ?_
      unfold joinK bits
      rw [prod_eq_zero (mem_univ i) (by simp [localP,hi,ident,hzw]), zero_mul]
  unfold jointP value
  suffices (∑ x, ∑ y, ∑ z, ∑ w, Q x y * Q z w *
      joinK (bits (localP s)) (lastP j) x y z w) = 0 by rw [this, Complex.zero_re]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  conv_lhs => rw [sum_comm]
  conv_lhs => arg 2; ext z; arg 2; ext x; rw [sum_comm]
  conv_lhs => arg 2; ext z; rw [sum_comm]
  simp [aux]


theorem bit_ident (x y z w : Config n 2) :
    bits (localP ∅) x y z w = (if x = y ∧ z = w then 1 else 0) := by
  simp only [bits,localP,notMem_empty,↓reduceIte,ident]
  by_cases h : x = y ∧ z = w
  · simp [h.1,h.2]
  · simp only [h, ↓reduceIte]
    obtain ⟨i,hi⟩ : ∃ i, ¬ (x i = y i ∧ z i = w i) := by
      by_contra! hh
      exact h ⟨funext (fun i => (hh i).1), funext (fun i => (hh i).2)⟩
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem joint_empty (Q : JointQ n l) : jointP Q ∅ 0 = (Q.trace * Q.trace).re := by
  have he (x y z w : Joint n l) :
      joinK (bits (localP ∅)) (lastP 0) x y z w =
        if x = y ∧ z = w then 1 else 0 := by
    simp only [joinK, bit_ident, lastP, ↓reduceIte,ident, Prod.ext_iff]
    split_ifs <;> simp <;> tauto
  simp only [jointP,value,he]
  simp [ite_and, mul_ite, Matrix.trace, mul_sum, mul_comm]

theorem joint_total (Q : JointQ n l) :
    ∑ j ∈ range ((n+1)*2), jointS Q j = (2^n * l : ℝ) * (Q * Q).trace.re := by
  let L := fun (s : Finset (Fin n)) (k : ℕ) => joinK (bits (localP s)) (lastP (l := l) k)
  have he (x y z w : Joint n l) :
      ((2^n * l : ℝ) : ℂ) * (if x = w ∧ y = z then 1 else 0) =
      ∑ s ∈ univ.powerset, ((1 : ℤ) : ℂ) *
        (((1 : ℤ) : ℂ) * L s 0 x y z w + ((1 : ℤ) : ℂ) * L s 1 x y z w) := by
    simp only [Int.cast_one,one_mul,L,joinK,← mul_add,← sum_mul,bit_sum]
    simp only [lastP, Nat.one_ne_zero, ↓reduceIte,active,add_sub_cancel, Fintype.card_fin,
      exchange, Prod.ext_iff,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    split_ifs <;> simp_all
  have hh := value_lin (univ : Finset (Fin n)).powerset Q
    (fun x y z w => ((2^n * l : ℝ) : ℂ) * (if x = w ∧ y = z then 1 else 0))
    (fun s x y z w => ((1 : ℤ) : ℂ) * L s 0 x y z w +
      ((1 : ℤ) : ℂ) * L s 1 x y z w) (fun _ => 1) he
  simp_rw [val_add] at hh
  rw [sum_powerset] at hh
  simp only [Int.cast_one, one_mul, card_univ, Fintype.card_fin, sum_add_distrib] at hh
  rw [splitRange]
  have h1 (j : ℕ) : (2*j+1)/2 = j := by omega
  have h2 (j : ℕ) : (2*j+1)%2 = 1 := by omega
  simp only [jointS,jointP,h1,h2,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_mod_right,sum_add_distrib]
  unfold L at hh
  rw [← hh]
  simp only [value,ite_and,mul_ite,mul_zero,mul_one,sum_ite_eq, mem_univ,
    ite_true, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← sum_mul]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

theorem joint_feasible {Y : Type} [Fintype Y] [NeZero l] (hl : l ≠ 1)
    (M : Matrix (Joint n l) Y ℂ) (hu : JointUniform (M * Mᴴ)) :
    Dual.Feasible n l (jointS (M * Mᴴ)) := by
  refine ⟨?_, ?_, ?_, by simpa [hl] using joint_row hl M⟩
  · simp [jointS, joint_empty, joint_trace hu]
  · intro j
    refine sum_nonneg fun s _ => gram_eval _ (isHermitian_mul_conjTranspose_self M) _ ?_
    apply gram_pair
    · apply gram_prod
      intro i
      unfold localP
      split
      · exact active_gram
      · exact ident_gram
    · unfold lastP
      split
      · exact ident_gram
      · exact active_gram
  · intro j hj hj'
    simp only [hl, ↓reduceIte] at hj'
    refine sum_eq_zero fun s hs => joint_low hu s ?_ _ ?_
    · rw [(mem_powersetCard.mp hs).2]
      omega
    · rw [← card_pos,(mem_powersetCard.mp hs).2]
      omega

end
end OpenQuantumProblem35.Shadow
