module
public import OQP35Universal.Marginals

@[expose] public section
open Finset
namespace OpenQuantumProblem35
noncomputable section

abbrev Word := Config 11 3

theorem dist_le (x z : Word) : hammingDist x z ≤ 11 := by
  simpa [hammingDist] using (card_filter_le (s := (univ : Finset (Fin 11))) (p := fun i => x i ≠ z i))

theorem dist_zero (x z : Word) : hammingDist x z = 0 ↔ x = z := by
  simp [hammingDist, filter_eq_empty_iff, funext_iff]

def FiveUniform (p : Word → ℝ) : Prop :=
  ∀ s : Finset (Fin 11), s.card ≤ 5 → ∀ z, ∑ x ∈ cyl s z, p x = 1 / (3 : ℝ) ^ s.card

theorem ame_five {ψ : StateVector 11 3} (h : IsAME ψ) :
    FiveUniform (fun x => ‖ψ x‖ ^ 2) := by
  intro s hs z
  simpa using ame_cyl h (by decide) s hs z

theorem moment (p : Word → ℝ) (hp : FiveUniform p) (z : Word) (j : ℕ) (hj : j ≤ 5) :
    ∑ k ∈ range 12, (∑ x ∈ univ.filter (fun x => hammingDist x z = k), p x) *
      (Nat.choose (11-k) j : ℝ) = Nat.choose 11 j / (3 : ℝ)^j := by
  let S := powersetCard j (univ : Finset (Fin 11))
  have count (x : Word) :
      (S.filter fun s => x ∈ cyl s z).card = Nat.choose (11 - hammingDist x z) j := by
    let eqs := univ.filter (fun i => x i = z i)
    have hc : eqs.card = 11 - hammingDist x z := by
      have hh := card_filter_add_card_filter_not (s := univ) (fun i => x i = z i)
      simp only [card_univ, Fintype.card_fin] at hh
      simp only [eqs, hammingDist, ne_eq]
      omega
    have hh : S.filter (fun s => x ∈ cyl s z) = powersetCard j eqs := by
      ext s
      simp [S, eqs, mem_powersetCard, subset_iff, and_comm]
    rw [hh, card_powersetCard, hc]
  calc
    _ = ∑ x, p x * (Nat.choose (11 - hammingDist x z) j : ℝ) := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := range 12)
        (g := fun x => hammingDist x z) (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (dist_le x z)))]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = ∑ s ∈ S, ∑ x ∈ cyl s z, p x := by
      simp_rw [← count, cyl, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      simp only [mem_filter, mem_univ, true_and]
    _ = _ := by
      have hv (s) (hs : s ∈ S) : ∑ x ∈ cyl s z, p x = 1 / (3 : ℝ)^j := by
        have h := (mem_powersetCard.mp hs).2
        rw [hp s (h ▸ hj) z, h]
      rw [sum_congr rfl hv, sum_const, nsmul_eq_mul]
      simp [S, card_powersetCard, div_eq_mul_inv]


def Moments (a : ℕ → ℝ) : Prop :=
  ∀ j ≤ 5, ∑ k ∈ range 12, a k * (Nat.choose (11-k) j : ℝ) =
    Nat.choose 11 j / (3 : ℝ)^j

set_option maxHeartbeats 1500000 in
theorem shell_identity (a : ℕ → ℝ) (h : Moments a) :
    23760 * a 0 + 11200 * a 1 + 4536 * a 2 + 1440 * a 3 + 280 * a 4 +
      16 * a 7 + 40 * a 10 = 880 / 27 := by
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  have e4 := h 4 (by decide)
  have e5 := h 5 (by decide)
  norm_num [sum_range_succ, Nat.choose] at e1 e2 e3 e4 e5
  linear_combination 40 * e1 - 80 * e2 + 120 * e3 - 144 * e4 + 120 * e5

theorem point_of_moments (a : ℕ → ℝ) (h : Moments a) (hn : ∀ i, 0 ≤ a i) :
    a 0 ≤ 1 / 729 := by
  linarith only [shell_identity a h, hn 1, hn 2, hn 3, hn 4, hn 7, hn 10]

theorem shell_zero (ψ : StateVector 11 3) (z : Word) : shellMass ψ z 0 = ‖ψ z‖ ^ 2 := by
  simp [shellMass, dist_zero, sum_filter]

theorem shell_nonneg (ψ : StateVector 11 3) (z : Word) (k : ℕ) :
    0 ≤ shellMass ψ z k := sum_nonneg fun _ _ => sq_nonneg _

theorem shell_moments {ψ : StateVector 11 3} (h : IsAME ψ) (z : Word) :
    Moments (shellMass ψ z) := fun j hj => moment _ (ame_five h) z j hj

theorem ame_11_3_point_prob_le (ψ : StateVector 11 3) (hψ : IsAME ψ) (z : Config 11 3) :
    ‖ψ z‖ ^ 2 ≤ (1 : ℝ) / 729 := by
  rw [← shell_zero]
  exact point_of_moments _ (shell_moments hψ z) (shell_nonneg ψ z)

set_option maxHeartbeats 2000000 in
theorem sat_values (a : ℕ → ℝ) (h : Moments a) (hn : ∀ i, 0 ≤ a i)
    (hs : a 0 = 1 / 729) :
    a 5 = 132 / 729 ∧ a 6 = 132 / 729 ∧ a 8 = 330 / 729 ∧ a 9 = 110 / 729 ∧
    a 11 = 24 / 729 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 7 = 0 ∧ a 10 = 0 := by
  have hz : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 7 = 0 ∧ a 10 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [shell_identity a h, hs, hn 1, hn 2, hn 3, hn 4, hn 7, hn 10]
  have e0 := h 0 (by decide)
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  have e4 := h 4 (by decide)
  obtain ⟨h1,h2,h3,h4,h7,h10⟩ := hz
  norm_num [sum_range_succ, Nat.choose, hs, h1, h2, h3, h4, h7, h10] at e0 e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_, ?_, h1,h2,h3,h4,h7,h10⟩ <;>
    linarith only [e0, e1, e2, e3, e4]

theorem ame_11_3_saturation_shell_masses (ψ : StateVector 11 3) (hψ : IsAME ψ) (z : Config 11 3)
    (hSat : ‖ψ z‖ ^ 2 = (1 : ℝ) / 729) :
    shellMass ψ z 5 = (132 : ℝ) / 729 ∧
    shellMass ψ z 6 = (132 : ℝ) / 729 ∧
    shellMass ψ z 8 = (330 : ℝ) / 729 ∧
    shellMass ψ z 9 = (110 : ℝ) / 729 ∧
    shellMass ψ z 11 = (24 : ℝ) / 729 ∧
    (∀ k : ℕ, k ≠ 0 → k ≠ 5 → k ≠ 6 → k ≠ 8 → k ≠ 9 → k ≠ 11 → shellMass ψ z k = 0) := by
  obtain ⟨a,b,c,d,e,h1,h2,h3,h4,h7,h10⟩ :=
    sat_values _ (shell_moments hψ z) (shell_nonneg ψ z) ((shell_zero ψ z).trans hSat)
  refine ⟨a,b,c,d,e,fun k n0 n5 n6 n8 n9 n11 => ?_⟩
  by_cases hk : k ≤ 11
  · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 7 ∨ k = 10 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · unfold shellMass
    exact sum_eq_zero fun x hx => False.elim
      (hk ((mem_filter.mp hx).2 ▸ dist_le x z))


def deficit (ψ : StateVector 11 3) (x : Word) : ℝ :=
  (if ψ x ≠ 0 then 1 else 0) - 729 * ‖ψ x‖ ^ 2

theorem def_bounds {ψ : StateVector 11 3} (h : IsAME ψ) (x : Word) :
    0 ≤ deficit ψ x ∧ deficit ψ x < 1 := by
  by_cases hx : ψ x = 0
  · simp [deficit, hx]
  have he : deficit ψ x = 1 - 729 * ‖ψ x‖ ^ 2 := by simp [deficit, hx]
  rw [he]
  have hp := pow_pos (norm_pos_iff.mpr hx) 2
  constructor <;> linarith [ame_11_3_point_prob_le ψ h x]

theorem def_sum {ψ : StateVector 11 3} (h : IsAME ψ) (s : Finset (Fin 11))
    (hs : s.card ≤ 5) (z : Word) :
    ∑ x ∈ cyl s z, deficit ψ x =
    (((cyl s z).filter (fun x => ψ x ≠ 0)).card : ℝ) - 3 ^ (6 - s.card) := by
  simp only [deficit, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    ← mul_sum, ame_five h s hs z]
  generalize s.card = k at hs ⊢
  interval_cases k <;> norm_num

theorem def_total {ψ : StateVector 11 3} (h : IsAME ψ) :
    ∑ x, deficit ψ x = ((univ.filter fun x => ψ x ≠ 0).card : ℝ) - 729 := by
  simpa [cyl, show (3 : ℝ)^6 = 729 by norm_num] using def_sum h ∅ (by simp) (fun _ => 0)

theorem ame_11_3_support_ge_729 (ψ : StateVector 11 3) (hψ : IsAME ψ) :
    729 ≤ (Finset.univ.filter fun x : Config 11 3 => ψ x ≠ 0).card := by
  have hh : 0 ≤ ∑ x, deficit ψ x := sum_nonneg fun x _ => (def_bounds hψ x).1
  rw [def_total hψ] at hh
  exact_mod_cast sub_nonneg.mp hh

theorem cyl_pair {n d : ℕ} (s : Finset (Fin n)) (w z : Config n d)
    (hw : w ∈ cyl s z) (i : Fin n) (hi : w i ≠ z i) :
    Disjoint (cyl (insert i s) w) (cyl (insert i s) z) ∧
    cyl (insert i s) w ∪ cyl (insert i s) z ⊆ cyl s z := by
  constructor
  · apply disjoint_left.mpr
    intro x hx hy
    rw [mem_cyl] at hx hy
    exact hi ((hx i (mem_insert_self i s)).symm.trans (hy i (mem_insert_self i s)))
  · intro x hx
    rw [mem_union, mem_cyl, mem_cyl] at hx
    rw [mem_cyl] at hw ⊢
    intro j hj
    have hm : j ∈ insert i s := mem_insert.mpr (.inr hj)
    exact hx.elim (fun ha => (ha j hm).trans (hw j hj)) (fun hb => hb j hm)

theorem def_one {ψ : StateVector 11 3} (h : IsAME ψ) (s : Finset (Fin 11))
    (hs : s.card ≤ 5) (z : Word) (hz : 0 < deficit ψ z) :
    1 ≤ ∑ x ∈ cyl s z, deficit ψ x := by
  have hv := sum_pos' (s := cyl s z) (fun x _ => (def_bounds h x).1) ⟨z, by simp, hz⟩
  rw [def_sum h s hs] at hv ⊢
  have ha : 3 ^ (6 - s.card) < ((cyl s z).filter (fun x => ψ x ≠ 0)).card := by
    exact_mod_cast sub_pos.mp hv
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast ha

theorem split_lower {n d : ℕ} (f : Config n d → ℝ)
    (bounds : ∀ x, 0 ≤ f x ∧ f x < 1)
    (one_le : ∀ s : Finset (Fin n), s.card ≤ 5 → ∀ z, 0 < f z →
      1 ≤ ∑ x ∈ cyl s z, f x)
    (k : ℕ) (s : Finset (Fin n)) (hs : s.card + k ≤ 5) (z : Config n d)
    (hz : 0 < f z) : (2 : ℝ)^k ≤ ∑ x ∈ cyl s z, f x := by
  have hn := fun x => (bounds x).1
  induction k generalizing s z with
  | zero =>
    rw [pow_zero]
    exact one_le s (by omega) z hz
  | succ k ih =>
    have one := one_le s (by omega) z hz
    obtain ⟨w, hw, hwz, hwpos⟩ : ∃ w ∈ cyl s z, w ≠ z ∧ 0 < f w := by
      by_contra! hh
      have he : ∑ x ∈ cyl s z, f x = f z := by
        apply sum_eq_single_of_mem z (by simp)
        exact fun x hx hne => le_antisymm (hh x hx hne) (hn x)
      exact (bounds z).2.not_ge (he ▸ one)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hwz
    have hu : i ∉ s := fun his => hi (mem_cyl.mp hw i his)
    have hc : (insert i s).card + k ≤ 5 := by rw [card_insert_of_notMem hu]; omega
    obtain ⟨hd,hsub⟩ := cyl_pair s w z hw i hi
    rw [pow_succ, mul_two]
    refine le_trans (add_le_add (ih _ hc w hwpos) (ih _ hc z hz)) ?_
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hn x

theorem ame_11_3_support_gap_729_761 (ψ : StateVector 11 3) (hψ : IsAME ψ) :
    (Finset.univ.filter fun x : Config 11 3 => ψ x ≠ 0).card = 729 ∨
      761 ≤ (Finset.univ.filter fun x : Config 11 3 => ψ x ≠ 0).card := by
  by_cases he : ∃ z, 0 < deficit ψ z
  · obtain ⟨z,hz⟩ := he
    have hh := split_lower _ (def_bounds hψ) (def_one hψ) 5 ∅ (by simp) z hz
    simp only [show cyl ∅ z = univ by simp [cyl], def_total hψ] at hh
    right
    have ht : (761 : ℝ) ≤ ((univ.filter fun x => ψ x ≠ 0).card : ℝ) := by linarith
    exact_mod_cast ht
  · push Not at he
    have ht : ∑ x, deficit ψ x = 0 := sum_eq_zero fun x _ =>
      le_antisymm (he x) (def_bounds hψ x).1
    rw [def_total hψ] at ht
    left
    exact_mod_cast sub_eq_zero.mp ht

end
end OpenQuantumProblem35
