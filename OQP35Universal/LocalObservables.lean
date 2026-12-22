module
public import OQP35Universal.Marginals

@[expose] public section
open Finset
namespace OpenQuantumProblem35
noncomputable section

variable {n d : ℕ}

def observe (ψ : StateVector n d) (O : Fin n → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∑ x, ∑ y, ψ x * star (ψ y) * ∏ i, O i (x i) (y i)

theorem local_expectation {ψ : StateVector n d} (h : IsAME ψ) (hd : 0 < d)
    (O : Fin n → Matrix (Fin d) (Fin d) ℂ) (s : Finset (Fin n)) (hs : s.card ≤ n / 2)
    (ho : ∀ i ∉ s, O i = 1) :
    observe ψ O * (d : ℂ)^n = ∏ i, (O i).trace := by
  obtain ⟨π, hπ⟩ := placeSubset s hs (Nat.div_le_self n 2)
  let m := n / 2
  let e := joinEquiv (d := d) (Nat.div_le_self n 2) π
  let dummy : Config (n-m) d := fun _ => ⟨0,hd⟩
  let K := fun (a b : Config m d) =>
    ∏ i, O i (e (a,dummy) i) (e (b,dummy) i)
  have hk (a b : Config m d) (u v : Config (n-m) d) :
      ∏ i, O i (e (a,u) i) (e (b,v) i) =
        if u = v then K a b else 0 := by
    by_cases huv : u = v
    · subst v
      simp only [↓reduceIte]
      unfold K
      refine prod_congr rfl fun i _ => ?_
      change O i (combineFirst (n / 2) (Nat.div_le_self n 2) a u (π i))
        (combineFirst (n / 2) (Nat.div_le_self n 2) b u (π i)) =
        O i (combineFirst (n / 2) (Nat.div_le_self n 2) a dummy (π i))
          (combineFirst (n / 2) (Nat.div_le_self n 2) b dummy (π i))
      by_cases hi : (π i).val < n / 2
      · simp [combineFirst, hi]
      · rw [ho i (fun h => hi (hπ i h))]
        rw [Matrix.one_apply, Matrix.one_apply]
        simp [combineFirst, hi]
    · simp only [huv, ↓reduceIte]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp huv
      let i := π.symm ⟨j.val + m, by omega⟩
      have hi : (π i).val = j.val + m := by simp [i]
      have hn : i ∉ s := by
        intro hh
        have := hπ i hh
        omega
      apply prod_eq_zero (mem_univ i)
      rw [ho i hn, Matrix.one_apply]
      change (if combineFirst (n / 2) (Nat.div_le_self n 2) a u (π i) =
        combineFirst (n / 2) (Nat.div_le_self n 2) b v (π i) then (1 : ℂ) else 0) = 0
      simp only [combineFirst, hi]
      simp [m, hj, Nat.not_lt_of_ge (Nat.le_add_left _ _)]

  have he : observe ψ O = ∑ a, ((d : ℂ)^m)⁻¹ * K a a := by
    unfold observe
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    have hw (u : Config (n-m) d) : (∑ y, ψ (e (a,u)) * star (ψ y) *
        ∏ i, O i (e (a,u) i) (y i)) =
        ∑ b, ψ (e (a,u)) * star (ψ (e (b,u))) * K a b := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp [hk, mul_ite]
    simp_rw [hw]
    rw [sum_comm]
    have hr (b : Config m d) : (∑ u, ψ (e (a,u)) * star (ψ (e (b,u)))) =
        ((d : ℂ)^m)⁻¹ * (if a = b then 1 else 0) := by
      have hh := congrArg (fun M => (M a b : ℂ))
        (show reducedDensityFirst _ (Nat.div_le_self n 2) (permuteState π ψ) =
          maximallyMixed _ _ from h.2 π)
      simpa [e, joinEquiv, permuteState, mkStateVector, reducedDensityFirst,
        maximallyMixed, Matrix.one_apply, Config, m] using hh
    simp only [← sum_mul, hr]
    simp [mul_ite, ite_mul]
  have ht : ∏ i, (O i).trace = ∑ a, (d : ℂ)^(n-m) * K a a := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.prod_sum, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp [hk, Config, m]
  rw [he, ht, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have hh : (d : ℂ)^n = (d : ℂ)^m * (d : ℂ)^(n-m) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self n 2)]
  rw [hh]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

end
end OpenQuantumProblem35
