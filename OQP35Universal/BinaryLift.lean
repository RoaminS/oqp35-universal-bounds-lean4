module
public import OQP35Universal.LocalObservables

@[expose] public section
open Finset Matrix
open scoped Matrix
namespace OpenQuantumProblem35
noncomputable section
variable {n p : ℕ}

def registers : Config n 2 × Config n p ≃ Config n (2 * p) where
  toFun x := combineRegisters x.1 x.2
  invFun x := (fun i => (finProdFinEquiv.symm (x i)).1, fun i => (finProdFinEquiv.symm (x i)).2)
  left_inv := by
    rintro ⟨x,y⟩
    simp [combineRegisters]
  right_inv := by
    intro x
    funext i
    exact finProdFinEquiv.apply_symm_apply (x i)

def liftBit (p : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2*p)) (Fin (2*p)) ℂ :=
  fun x y => A (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
    (if (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm y).2 then 1 else 0)

theorem lift_one : liftBit p 1 = 1 := by
  ext i j : 1
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp [liftBit, Matrix.one_apply, ite_and, mul_ite]
  split_ifs <;> rfl

theorem lift_trace (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (liftBit p A).trace = (p : ℂ) * A.trace := by
  simp only [Matrix.trace, diag_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, mul_sum]
  simp [liftBit]

def evalBit (Q : Matrix (Config n 2) (Config n 2) ℂ)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :=
  ∑ x, ∑ y, Q x y * ∏ i, A i (x i) (y i)

theorem observe_bits (ψ : StateVector n (2*p)) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    observe ψ (fun i => liftBit p (A i)) = evalBit (binaryRegisterReduced ψ) A := by
  unfold observe evalBit
  rw [← Equiv.sum_comp registers, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have h (u : Config n p) :
      ∑ y, ψ (registers (x,u)) * star (ψ y) *
          ∏ i, liftBit p (A i) (registers (x,u) i) (y i) =
      ∑ y, ψ (combineRegisters x u) * star (ψ (combineRegisters y u)) *
          ∏ i, A i (x i) (y i) := by
    rw [← Equiv.sum_comp registers, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · simp [registers, liftBit, combineRegisters]
    · intro v _ hv
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
      apply mul_eq_zero_of_right
      exact prod_eq_zero (mem_univ i) (by simp [registers, liftBit, combineRegisters, Ne.symm hi])
  simp_rw [h]
  rw [sum_comm]
  simp [binaryRegisterReduced, Matrix.mul_apply, binaryRegisterMatrix, sum_mul]

theorem bit_expectation {ψ : StateVector n (2*p)} (h : IsAME ψ) (hp : 0 < p)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (s : Finset (Fin n)) (hs : s.card ≤ n / 2)
    (ho : ∀ i ∉ s, A i = 1) :
    evalBit (binaryRegisterReduced ψ) A * (2 : ℂ)^n = ∏ i, (A i).trace := by
  have he := local_expectation h (by omega) (fun i => liftBit p (A i)) s hs
    (by intro i hi; rw [ho i hi, lift_one])
  rw [observe_bits] at he
  simp only [lift_trace, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat, mul_pow] at he
  apply mul_right_cancel₀ (show (p : ℂ)^n ≠ 0 from pow_ne_zero _ (by exact_mod_cast hp.ne'))
  rw [mul_assoc, he, mul_comm]

end
end OpenQuantumProblem35
