module
public import OQP35Universal.Defs

@[expose] public section
open Matrix Finset
open scoped Matrix ComplexOrder
namespace OpenQuantumProblem35

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem rank_trace_bound (A : Matrix ι ι ℂ) (ha : A.IsHermitian) (ht : A.trace = 1) :
    1 ≤ (A.rank : ℝ) * (A * A).trace.re := by
  let v := ha.eigenvalues
  let D := diagonal (fun i => (v i : ℂ))
  let U := ha.eigenvectorUnitary
  have he : A = U.val * D * star U.val := ha.spectral_theorem
  have hu : star U.val * U.val = 1 := U.property.1
  have ht' : ∑ i, v i = 1 := by
    simpa [v, Complex.re_sum] using congrArg Complex.re
      (ha.trace_eq_sum_eigenvalues.symm.trans ht)
  have he' : (A * A).trace.re = ∑ i, v i ^ 2 := by
    rw [he, mul_assoc, ← mul_assoc (star U.val), ← mul_assoc (star U.val), hu,
      one_mul, trace_mul_comm, ← mul_assoc, mul_assoc D (star U.val), hu, mul_one]
    simp [D, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum, sq]
  have hr : D.rank ≤ A.rank := by
    have hh : D = star U.val * A * U.val := by
      rw [he, ← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
    rw [hh]
    exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
  let s := univ.filter (fun i => v i ≠ 0)
  have hc : s.card ≤ A.rank := by
    have h' : Fintype.card ι ≤ A.rank + Fintype.card {i // v i = 0} := by
      simpa [D, rank_diagonal] using hr
    rw [Fintype.card_subtype] at h'
    have hcard := card_filter_add_card_filter_not (s := univ) (fun i => v i = 0)
    rw [card_univ] at hcard
    simp only [s, ne_eq]
    omega
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) v
  have hsum : ∑ i ∈ s, v i = 1 := by
    rw [← ht']
    apply sum_subset (subset_univ _)
    intro i hi hh
    by_contra hn
    exact hh (mem_filter.mpr ⟨hi, hn⟩)
  simp only [one_mul, hsum, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  rw [he']
  exact cs.trans (mul_le_mul (by exact_mod_cast hc)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

theorem rank_ge_of_purity_le (M : Matrix ι κ ℂ) (B : ℝ)
    (ht : (M * Mᴴ).trace = 1) (hp : ((M * Mᴴ) * (M * Mᴴ)).trace.re ≤ B) :
    1 ≤ (M.rank : ℝ) * B := by
  have hh := rank_trace_bound _ (isHermitian_mul_conjTranspose_self M) ht
  have hr : 0 < ((M * Mᴴ).rank : ℝ) := by
    by_contra! hz
    have he := le_antisymm hz (by positivity)
    rw [he, zero_mul] at hh
    norm_num at hh
  have hn := nonneg_of_mul_nonneg_right (le_trans zero_le_one hh) hr
  exact hh.trans (mul_le_mul (by exact_mod_cast rank_mul_le_left M Mᴴ) hp hn (by positivity))

end OpenQuantumProblem35
