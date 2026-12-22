module
public import OQP35Universal.BinaryLift
public import OQP35Universal.Special

@[expose] public section
open Finset Matrix
open scoped Matrix
namespace OpenQuantumProblem35
open Shadow
noncomputable section

def pack : Joint 10 6 × Config 10 3 ≃ Config 11 6 where
  toFun p := combineTenQutrit p.1.1 p.1.2 p.2
  invFun x := ((fun i => ((finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin 6).symm (x i.castSucc)).1, x (Fin.last 10)),
    fun i => ((finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin 6).symm (x i.castSucc)).2)
  left_inv := by
    rintro ⟨⟨b,w⟩,t⟩
    simp [combineTenQutrit]
  right_inv := by
    intro x
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [combineTenQutrit]
    · simp only [combineTenQutrit, Fin.val_castSucc, j.isLt, ↓reduceDIte]
      exact (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin 6).apply_symm_apply _

def packObs (A : Fin 10 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin 6) (Fin 6) ℂ) : Fin 11 → Matrix (Fin 6) (Fin 6) ℂ :=
  Fin.lastCases B (fun i => liftBit 3 (A i))

theorem pack_eval (ψ : StateVector 11 6)
    (A : Fin 10 → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 6) (Fin 6) ℂ) :
    observe ψ (packObs A B) =
    ∑ x, ∑ y, tenQutritReduced ψ x y * ((∏ i, A i (x.1 i) (y.1 i)) * B x.2 y.2) := by
  have he (x y : Joint 10 6) (t u : Config 10 3) :
      ∏ i, packObs A B i (pack (x,t) i) (pack (y,u) i) =
      if t = u then (∏ i, A i (x.1 i) (y.1 i)) * B x.2 y.2 else 0 := by
    rw [Fin.prod_univ_castSucc, show packObs A B (Fin.last 10) = B by simp only [packObs, Fin.lastCases_last]]
    have hb (i : Fin 10) :
        packObs A B i.castSucc (pack (x,t) i.castSucc) (pack (y,u) i.castSucc) =
        A i (x.1 i) (y.1 i) * (if t i = u i then 1 else 0) := by
      simp [packObs, pack, combineTenQutrit, liftBit, i.isLt]
    simp_rw [hb]
    by_cases h : t = u
    · subst u
      simp [pack,combineTenQutrit]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [prod_eq_zero (mem_univ i) (by simp [hi])]
      simp [h]
  unfold observe
  rw [← Equiv.sum_comp pack, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have hw (t : Config 10 3) :
      (∑ y, ψ (pack (x,t)) * star (ψ y) * ∏ i, packObs A B i (pack (x,t) i) (y i)) =
      ∑ y, ψ (pack (x,t)) * star (ψ (pack (y,t))) *
        ((∏ i, A i (x.1 i) (y.1 i)) * B x.2 y.2) := by
    rw [← Equiv.sum_comp pack, Fintype.sum_prod_type]
    simp [he,mul_ite]
  simp_rw [hw]
  rw [sum_comm]
  simp [tenQutritReduced, Matrix.mul_apply, tenQutritMatrix, sum_mul, pack]

theorem pack_ame {ψ : StateVector 11 6} (h : IsAME ψ)
    (A : Fin 10 → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 6) (Fin 6) ℂ)
    (s : Finset (Fin 10)) (hs : s.card ≤ 4) (ho : ∀ i ∉ s, A i = 1) :
    observe ψ (packObs A B) * ((2 : ℂ)^10 * 6) = (∏ i, (A i).trace) * B.trace := by
  let S := insert (Fin.last 10) (s.image Fin.castSucc)
  have hc : S.card ≤ 11/2 := by
    exact (card_insert_le ..).trans ((Nat.succ_le_succ (card_image_le.trans hs)))
  have hi (i : Fin 11) (hi : i ∉ S) : packObs A B i = 1 := by
    revert hi
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [S]
    · intro hj
      have hn : j ∉ s := fun hj' => hj (mem_insert_of_mem (mem_image_of_mem _ hj'))
      simp [packObs,ho j hn,lift_one]
  have he := local_expectation h (by decide) _ S hc hi
  rw [Fin.prod_univ_castSucc] at he
  have htr (i : Fin 10) : (packObs A B i.castSucc).trace = (3:ℂ) * (A i).trace := by
    simpa [packObs] using (lift_trace (p := 3) (A i))
  rw [show packObs A B (Fin.last 10) = B by simp only [packObs, Fin.lastCases_last]] at he
  simp only [htr,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Nat.cast_ofNat] at he
  linear_combination (1/59049 : ℂ) * he

end
end OpenQuantumProblem35
