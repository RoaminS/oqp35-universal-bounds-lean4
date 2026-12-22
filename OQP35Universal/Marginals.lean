module
public import OQP35Universal.Defs

@[expose] public section
open Finset
namespace OpenQuantumProblem35

noncomputable section

variable {n m d : ℕ}

def joinEquiv (hm : m ≤ n) (π : Equiv.Perm (Fin n)) :
    Config m d × Config (n - m) d ≃ Config n d where
  toFun p := permuteConfig π (combineFirst m hm p.1 p.2)
  invFun x := (fun i => x (π.symm ⟨i.val, by omega⟩),
    fun i => x (π.symm ⟨i.val + m, by omega⟩))
  left_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · funext i
      simp [permuteConfig, combineFirst, i.isLt]
    · funext i
      simp [permuteConfig, combineFirst, Nat.not_lt_of_ge (Nat.le_add_left _ _)]
  right_inv := by
    intro x
    funext i
    simp only [permuteConfig, combineFirst]
    split
    · simp
    · rename_i h
      simp [Nat.sub_add_cancel (le_of_not_gt h)]

theorem placeSubset (s : Finset (Fin n)) (hs : s.card ≤ m) (hm : m ≤ n) :
    ∃ π : Equiv.Perm (Fin n), ∀ i ∈ s, (π i).val < m := by
  obtain ⟨t, hst, _, ht⟩ := exists_subsuperset_card_eq (subset_univ s) hs
    (by simpa using hm)
  let u := univ.filter (fun i : Fin n => i.val < m)
  have hu : u.card = m := by
    have he : u = univ.image (Fin.castLE hm) := by
      ext i
      simp only [u, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        exact ⟨⟨i.val, h⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact a.isLt
    rw [he, card_image_of_injective _ (Fin.castLE_injective hm)]
    simp
  let e : (↥t) ≃ (↥u) := Fintype.equivOfCardEq (by simp [ht, hu])
  let f : {i // i ∉ t} ≃ {i // i ∉ u} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, ht, hu])
  let π := (Equiv.sumCompl (fun i => i ∈ t)).symm.trans
    ((Equiv.sumCongr e f).trans (Equiv.sumCompl (fun i => i ∈ u)))
  refine ⟨π, fun i hi => ?_⟩
  have heq : π i = (e ⟨i, hst hi⟩).val := by
    change π ((Equiv.sumCompl (fun i => i ∈ t)) (.inl ⟨i, hst hi⟩)) = _
    simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [heq]
  exact (mem_filter.mp (e ⟨i, hst hi⟩).property).2

def cyl (s : Finset (Fin n)) (z : Config n d) : Finset (Config n d) :=
  univ.filter fun x => ∀ i ∈ s, x i = z i

@[simp] theorem mem_cyl {s : Finset (Fin n)} {x z : Config n d} :
    x ∈ cyl s z ↔ ∀ i ∈ s, x i = z i := by simp [cyl]

theorem full_cyl {ψ : StateVector n d} (h : IsAME ψ) (s : Finset (Fin n))
    (hs : s.card = n / 2) (z : Config n d) :
    ∑ x ∈ cyl s z, ‖ψ x‖ ^ 2 = 1 / (d : ℝ) ^ s.card := by
  obtain ⟨π, hπ⟩ := placeSubset s hs.le (Nat.div_le_self n 2)
  let e := joinEquiv (d := d) (Nat.div_le_self n 2) π
  let a := (e.symm z).1
  have back (j : Fin (n / 2)) : π.symm (Fin.castLE (Nat.div_le_self n 2) j) ∈ s := by
    have eq : s.image π = univ.image (Fin.castLE (Nat.div_le_self n 2)) := by
      apply eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
        exact mem_image.mpr ⟨⟨_, hπ k hk⟩, mem_univ _, rfl⟩
      · rw [card_image_of_injective _ π.injective, hs]
        exact (card_image_le.trans (by simp))
    have hj : Fin.castLE (Nat.div_le_self n 2) j ∈ s.image π := by
      rw [eq]
      exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨k, hk, he⟩ := mem_image.mp hj
    exact (π.symm_apply_eq.mpr he.symm).symm ▸ hk
  have mem (x : Config n d) : x ∈ cyl s z ↔ (e.symm x).1 = a := by
    rw [mem_cyl]
    constructor
    · intro hx
      exact funext fun j => hx _ (back j)
    · intro hx i hi
      have hh := congrFun hx ⟨_, hπ i hi⟩
      change x (π.symm (π i)) = z (π.symm (π i)) at hh
      simpa using hh
  have diag := congrArg (fun M => (M a a : ℂ))
    (show reducedDensityFirst _ (Nat.div_le_self n 2) (permuteState π ψ) =
      maximallyMixed _ _ from h.2 π)
  calc
    _ = ∑ y : Config (n - n / 2) d, ‖ψ (e (a, y))‖ ^ 2 := by
      symm
      refine sum_bij' (fun y _ => e (a, y)) (fun x _ => (e.symm x).2)
        (fun y _ => (mem _).mpr (by simp)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · simp
      · intro x hx
        rw [← (mem x).mp hx, Prod.mk.eta, e.apply_symm_apply]
    _ = _ := by
      rw [hs]
      apply Complex.ofReal_injective
      simpa [reducedDensityFirst, maximallyMixed, Matrix.smul_apply,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Fintype.card_fun, Config,
        one_div, e, joinEquiv, permuteState, mkStateVector] using diag


theorem ame_cyl {ψ : StateVector n d} (h : IsAME ψ) (hd : 0 < d)
    (s : Finset (Fin n)) (hs : s.card ≤ n / 2) (z : Config n d) :
    ∑ x ∈ cyl s z, ‖ψ x‖ ^ 2 = 1 / (d : ℝ) ^ s.card := by
  by_cases he : s.card = n / 2
  · exact full_cyl h s he z
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ s := by
    by_contra! hh
    have hu := eq_univ_of_forall hh
    rw [hu, card_univ, Fintype.card_fin] at hs he
    omega
  have hc := card_insert_of_notMem hi
  rw [← sum_fiberwise (cyl s z) (fun x => x i) (fun x => ‖ψ x‖ ^ 2)]
  have heq (b : Fin d) : (cyl s z).filter (fun x => x i = b) =
      cyl (insert i s) (Function.update z i b) := by
    ext x
    simp only [mem_filter, mem_cyl, forall_mem_insert, Function.update_self]
    rw [and_comm]
    refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
  simp_rw [heq, ame_cyl h hd (insert i s) (by omega), hc]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
  field_simp
termination_by n / 2 - s.card
decreasing_by omega

end
end OpenQuantumProblem35
