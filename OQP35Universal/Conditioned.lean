module
public import OQP35Universal.QuhexLift
public import OQP35Universal.JointShadow

@[expose] public section
open Finset Matrix
open scoped Matrix
namespace OpenQuantumProblem35
open Shadow
noncomputable section

def appendBit : Joint 10 2 ≃ Config 11 2 where
  toFun p := Fin.lastCases p.2 p.1
  invFun x := (fun i => x i.castSucc, x (Fin.last 10))
  left_inv := by
    rintro ⟨x,y⟩
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  right_inv := by
    intro x
    funext i
    refine Fin.lastCases ?_ (fun _ => ?_) i <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]

def tritSlice (s : Fin 3) (a : Fin 2) := finProdFinEquiv (a,s)

def conditionQ (ψ : StateVector 11 6) (s : Fin 3) : JointQ 10 2 :=
  fun x y => conditionedBinaryReduced ψ s (appendBit x) (appendBit y)

theorem slice_entry (ψ : StateVector 11 6) (s : Fin 3) (x y : Joint 10 2) :
    conditionQ ψ s x y = 3 * tenQutritReduced ψ
      (x.1,tritSlice s x.2) (y.1,tritSlice s y.2) := by
  have he (a : Joint 10 2) (t : Config 10 3) :
      combineConditionedTrit (appendBit a) t s = combineTenQutrit a.1 (tritSlice s a.2) t := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [combineConditionedTrit,combineTenQutrit,appendBit,tritSlice]
      rfl
    · simp [combineConditionedTrit,combineTenQutrit,appendBit,j.isLt]
  simp [conditionQ,conditionedBinaryReduced,tenQutritReduced,Matrix.mul_apply,
    conditionedBinaryMatrix,tenQutritMatrix,he]

def sliceObs (s : Fin 3) (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j => ∑ a, ∑ b, if i = tritSlice s a ∧ j = tritSlice s b then B a b else 0

theorem slice_trace (s : Fin 3) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (sliceObs s B).trace = B.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,sliceObs]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have hinj : Function.Injective (tritSlice s) :=
    fun a b he => congrArg Prod.fst (finProdFinEquiv.injective he)
  simp only [ite_and, sum_ite_eq', mem_univ, ite_true, hinj.eq_iff, sum_ite_eq]

theorem joint6 {ψ : StateVector 11 6} (h : IsAME ψ) :
    JointUniform (tenQutritReduced ψ) := by
  intro A B s hs ho
  have hh := pack_ame h A B s hs ho
  rw [pack_eval] at hh
  exact hh

theorem joint2 {ψ : StateVector 11 6} (h : IsAME ψ) (s : Fin 3) :
    JointUniform (conditionQ ψ s) := by
  intro A B u hu ho
  have hh := joint6 h A (sliceObs s B) u hu ho
  rw [slice_trace] at hh
  have he : jointEval (conditionQ ψ s) A B =
      3 * jointEval (tenQutritReduced ψ) A (sliceObs s B) := by
    simp only [jointEval,slice_entry,Fintype.sum_prod_type,sliceObs,mul_sum]
    conv_lhs => arg 2; ext x; rw [sum_comm]
    conv_rhs => arg 2; ext x; rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    conv_rhs => arg 2; ext a; rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp [ite_and,mul_ite,mul_assoc,sum_add_distrib]
  rw [he, ← hh]
  push_cast
  ring

theorem condition_trace {ψ : StateVector 11 6} (h : IsAME ψ) (s : Fin 3) :
    (conditionedBinaryReduced ψ s).trace = 1 := by
  rw [← joint_trace (joint2 h s)]
  exact (Equiv.sum_comp appendBit (fun i => conditionedBinaryReduced ψ s i i)).symm

theorem born_third {ψ : StateVector 11 6} (h : IsAME ψ) (s : Fin 3) :
    (conditionedBinaryMatrix ψ s * (conditionedBinaryMatrix ψ s)ᴴ).trace = 1/3 := by
  have ht := condition_trace h s
  rw [conditionedBinaryReduced, Matrix.trace_smul, smul_eq_mul] at ht
  linear_combination ht / 3

theorem condition_square (ψ : StateVector 11 6) (s : Fin 3) :
    (conditionedBinaryReduced ψ s * conditionedBinaryReduced ψ s).trace =
      (conditionQ ψ s * conditionQ ψ s).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp appendBit]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp appendBit]
  rfl

end
end OpenQuantumProblem35
