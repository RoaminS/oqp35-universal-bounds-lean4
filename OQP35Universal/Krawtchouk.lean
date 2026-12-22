module
public import OQP35Universal.Dual

@[expose] public section
open Finset
namespace OpenQuantumProblem35.Dual

theorem kr_sum (n i j : ℕ) :
    kr n i j = ∑ k ∈ range (i+1), term n i j k := by
  suffices ∀ m, partialK n i j m = ∑ k ∈ range (m+1), term n i j k from this i
  intro m
  induction m with
  | zero => simp [partialK]
  | succ m ih => rw [partialK, sum_range_succ, ih]

variable {n : ℕ}

theorem count_inter (s : Finset (Fin n)) (i k : ℕ) (hk : k ≤ i) :
    ((powersetCard i univ).filter (fun t => (t ∩ s).card = k)).card =
    s.card.choose k * (n - s.card).choose (i-k) := by
  let A := powersetCard k s
  let B := powersetCard (i-k) (univ \ s)
  have hc : (A ×ˢ B).card = s.card.choose k * (n - s.card).choose (i-k) := by
    simp [A,B,card_powersetCard, card_sdiff_of_subset]
  rw [← hc]
  refine card_bij' (fun t _ => (t ∩ s, t \ s)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    have hh := (mem_powersetCard.mp ht).2
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, he⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _), by
        change (t \ s).card = i - k
        have := card_sdiff_add_card_inter t s
        omega⟩⟩
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨has,hac⟩ := mem_powersetCard.mp ha
    obtain ⟨hbs,hbc⟩ := mem_powersetCard.mp hb
    have hd : Disjoint a b := disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (hbs hy)).2 (has hx)
    have he : (a ∪ b) ∩ s = a := by
      ext x
      simp only [mem_inter, mem_union]
      exact ⟨fun h => h.1.elim id (fun hb => ((mem_sdiff.mp (hbs hb)).2 h.2).elim),
        fun h => ⟨.inl h, has h⟩⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_union_of_disjoint hd, hac, hbc]; omega⟩, by change ((a ∪ b) ∩ s).card = k; rw [he]; exact hac⟩
  · intro t _
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have has := (mem_powersetCard.mp ha).1
    have hbs := (mem_powersetCard.mp hb).1
    apply Prod.ext <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff]
    · exact ⟨fun h => h.1.elim id (fun hb => ((mem_sdiff.mp (hbs hb)).2 h.2).elim),
        fun h => ⟨.inl h, has h⟩⟩
    · exact ⟨fun h => h.1.elim (fun ha => (h.2 (has ha)).elim) id,
        fun h => ⟨.inr h, (mem_sdiff.mp (hbs h)).2⟩⟩

theorem binary_row (s : Finset (Fin n)) (i : ℕ) :
    ∑ t ∈ powersetCard i univ,
      (-1 : ℤ)^(t ∩ s).card * 3^(i-(t ∩ s).card) = kr n i s.card := by
  rw [kr_sum, ← sum_fiberwise_of_maps_to (s := powersetCard i univ) (t := range (i+1))
    (g := fun t => (t ∩ s).card) (by
      intro t ht
      apply mem_range.mpr
      have hh := (mem_powersetCard.mp ht).2
      have := card_le_card (inter_subset_left (s₁ := t) (s₂ := s))
      omega)]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_congr rfl (g := fun _ => (-1 : ℤ)^k * 3^(i-k))
    (fun t ht => by rw [(mem_filter.mp ht).2]), sum_const, nsmul_eq_mul,
    count_inter s i k (Nat.le_of_lt_succ (mem_range.mp hk))]
  unfold term
  push_cast
  ring

end OpenQuantumProblem35.Dual
