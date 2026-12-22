module
public import OQP35Universal.Tensor
public import OQP35Universal.BinaryLift

@[expose] public section
open Finset Matrix
open scoped Matrix
namespace OpenQuantumProblem35.Shadow
noncomputable section
variable {n : ℕ} {Y : Type} [Fintype Y]

abbrev BitQ (n : ℕ) := Matrix (Config n 2) (Config n 2) ℂ

def UniformBits (Q : BitQ n) : Prop :=
  ∀ (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (s : Finset (Fin n)), s.card ≤ n / 2 →
    (∀ i ∉ s, A i = 1) → evalBit Q A * (2 : ℂ)^n = ∏ i, (A i).trace

def P (Q : BitQ n) (s : Finset (Fin n)) := (value Q (bits (localP s))).re

def sectors (Q : BitQ n) (j : ℕ) := ∑ s ∈ powersetCard j univ, P Q s

theorem bit_trace {Q : BitQ n} (hu : UniformBits Q) : Q.trace = 1 := by
  have he := hu (fun _ => 1) ∅ (by simp) (by simp)
  have heq (x y : Config n 2) : ∏ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i) =
      if x = y then 1 else 0 := by
    by_cases h : x = y
    · subst y
      simp
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      simp only [h, ↓reduceIte]
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp only [evalBit, heq] at he
  simp [mul_ite, Matrix.trace_one] at he
  exact he

theorem P_empty (Q : BitQ n) :
    P Q ∅ = (Q.trace * Q.trace).re := by
  have he (x y z w : Config n 2) :
      bits (localP ∅) x y z w = (if x = y ∧ z = w then 1 else 0) := by
    simp only [bits,localP,notMem_empty,↓reduceIte,ident]
    by_cases h : x = y ∧ z = w
    · simp [h.1,h.2]
    · simp only [h, ↓reduceIte]
      obtain ⟨i,hi⟩ : ∃ i, ¬ (x i = y i ∧ z i = w i) := by
        by_contra! hh
        exact h ⟨funext (fun i => (hh i).1), funext (fun i => (hh i).2)⟩
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp only [P,value,he]
  simp [ite_and, mul_ite, Matrix.trace, mul_sum, mul_comm]

theorem P_zero {Q : BitQ n} (hu : UniformBits Q) (s : Finset (Fin n))
    (hs : s.card ≤ n / 2) (hne : s.Nonempty) : P Q s = 0 := by
  have aux (z w : Config n 2) :
      ∑ x, ∑ y, Q x y * Q z w * bits (localP s) x y z w = 0 := by
    let A : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
      fun i x y => if i ∈ s then active x y (z i) (w i) else (1 : Matrix _ _ ℂ) x y
    have hh := hu A s hs (by intro i hi; ext; simp [A,hi])
    obtain ⟨j,hj⟩ := hne
    have htr : (A j).trace = 0 := by
      simp [A,hj,Matrix.trace,Matrix.diag, Fin.sum_univ_two, active, ident, exchange]
      generalize z j = a, w j = b
      fin_cases a <;> fin_cases b <;> norm_num
    rw [prod_eq_zero (mem_univ j) htr] at hh
    have h0 := (mul_eq_zero.mp hh).resolve_right (by norm_num)
    by_cases hw : ∀ i ∉ s, z i = w i
    · rw [← mul_zero (Q z w), ← h0]
      simp only [evalBit, mul_sum, bits]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [mul_comm (Q x y), mul_assoc]
      congr 2
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · simp [localP, A, hi]
      · simp [localP, A, hi, ident, hw i hi, Matrix.one_apply]
    · push Not at hw
      obtain ⟨i,hi,hzw⟩ := hw
      refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => mul_eq_zero_of_right _ ?_
      exact prod_eq_zero (mem_univ i) (by simp [localP,hi,ident,hzw])
  unfold P value
  suffices (∑ x, ∑ y, ∑ z, ∑ w, Q x y * Q z w * bits (localP s) x y z w) = 0 by
    rw [this, Complex.zero_re]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  conv_lhs => rw [sum_comm]
  conv_lhs => arg 2; ext z; arg 2; ext x; rw [sum_comm]
  conv_lhs => arg 2; ext z; rw [sum_comm]
  simp [aux]

theorem bit_sum (x y z w : Config n 2) :
      ∑ s ∈ (univ : Finset (Fin n)).powerset, bits (localP s) x y z w =
        (2 : ℂ)^n * (if x = w ∧ y = z then 1 else 0) := by
    let A (i : Fin n) := ident (x i) (y i) (z i) (w i)
    let B (i : Fin n) := active (x i) (y i) (z i) (w i)
    have h := Dual.expand A B false ∅
    have hw (s : Finset (Fin n)) : Dual.weight false ∅ s = 1 := by simp [Dual.weight]
    simp only [hw, Int.cast_one, notMem_empty, Bool.false_eq_true, ↓reduceIte, one_mul] at h
    have hh (i : Fin n) : A i + B i = 2 * exchange (x i) (y i) (z i) (w i) := by
      simp [A,B,active]
    simp_rw [hh, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h
    refine Eq.trans ?_ (Eq.trans h.symm ?_)
    · refine sum_congr rfl fun s _ => ?_
      unfold bits
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s <;> simp [A,B,localP,hi]
    by_cases hxy : x = w ∧ y = z
    · simp [exchange,hxy.1,hxy.2]
    · obtain ⟨i,hi⟩ : ∃ i, ¬ (x i = w i ∧ y i = z i) := by
        by_contra! hh'
        exact hxy ⟨funext (fun i => (hh' i).1), funext (fun i => (hh' i).2)⟩
      rw [prod_eq_zero (mem_univ i) (by simp [exchange,hi])]
      simp [hxy]

theorem sectors_total (Q : BitQ n) :
    ∑ j ∈ range (n+1), sectors Q j = 2^n * (Q * Q).trace.re := by
  have he := @bit_sum n
  have hl := value_lin (univ : Finset (Fin n)).powerset Q
    (fun x y z w => (2 : ℂ)^n * (if x = w ∧ y = z then 1 else 0))
    (fun s => bits (localP s)) (fun _ => 1) (by simpa using fun x y z w => (he x y z w).symm)
  rw [sum_powerset] at hl
  simp only [Int.cast_one, one_mul, card_univ, Fintype.card_fin] at hl
  unfold sectors P
  rw [← hl]
  have hh : (2 : ℂ)^n = ((2 : ℝ)^n : ℝ) := by simp
  simp [value, ite_and, mul_ite, Matrix.trace, Matrix.mul_apply, ← sum_mul]
  rw [hh, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]


theorem row_nonneg (M : Matrix (Config n 2) Y ℂ) (g : Bool) (i : ℕ) :
    0 ≤ ∑ j ∈ range (n+1), (Dual.row n 1 g i j : ℝ) * sectors (M * Mᴴ) j := by
  let Q := M * Mᴴ
  have hn (t : Finset (Fin n)) :
      0 ≤ (value Q (bits (localW g t))).re := by
    cases g
    · exact twist_nonneg M _ (gram_prod (fun j => twist (localW false t j)) (localM_gram t))
    · exact swapTwist_nonneg M _ (gram_prod (fun j => untwist (localW true t j)) (localG_gram t))
  have hl (t : Finset (Fin n)) := value_lin univ.powerset Q (bits (localW g t))
    (fun s => bits (localP s)) (Dual.weight g t) (bit_expand g t)
  have he := sum_nonneg (s := powersetCard i univ) (fun t _ => hn t)
  simp_rw [hl] at he
  rw [sum_comm, sum_powerset, card_univ, Fintype.card_fin] at he
  apply he.trans_eq
  refine sum_congr rfl fun j _ => ?_
  rw [sectors, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_mul, ← Int.cast_sum, Dual.weight_sum, (mem_powersetCard.mp hs).2]
  simp [Dual.row, P, Q]

theorem feasible (M : Matrix (Config n 2) Y ℂ) (hu : UniformBits (M * Mᴴ)) :
    Dual.Feasible n 1 (sectors (M * Mᴴ)) := by
  refine ⟨?_, ?_, ?_, by simpa using row_nonneg M⟩
  · simp [sectors, P_empty, bit_trace hu]
  · intro j
    refine sum_nonneg fun s _ => gram_eval _ (isHermitian_mul_conjTranspose_self M) _ ?_
    apply gram_prod
    intro i
    unfold localP
    split
    · exact active_gram
    · exact ident_gram
  · intro j hj hj'
    change j < n / 2 + 1 at hj'
    refine sum_eq_zero fun s hs => P_zero hu s ?_ ?_
    · rw [(mem_powersetCard.mp hs).2]
      omega
    · rw [← card_pos,(mem_powersetCard.mp hs).2]
      exact hj

end
end OpenQuantumProblem35.Shadow
