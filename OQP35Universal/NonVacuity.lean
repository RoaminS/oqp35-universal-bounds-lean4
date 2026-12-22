module
public import OQP35Universal.TernarySupport
public import OQP35Universal.Bell
public import OQP35Universal.MixedWitness
public import OQP35Universal.QuhexBounds

@[expose] public section
open Finset
namespace OpenQuantumProblem35

theorem uniform_five : FiveUniform (fun _ => 1 / (3 : ℝ)^11) := by
  intro s hs z
  let f (i : Fin 11) (b : Fin 3) : ℝ := if i ∈ s → b = z i then 1 / 3 else 0
  have prod (x : Word) : ∏ i, f i (x i) =
      if x ∈ cyl s z then 1 / (3 : ℝ)^11 else 0 := by
    by_cases h : x ∈ cyl s z
    · have eq (i) : f i (x i) = 1 / 3 := by
        unfold f
        split
        · rfl
        · exact False.elim (‹¬ (i ∈ s → x i = z i)› (mem_cyl.mp h i))
      simp [h, eq]
    · simp only [h, ↓reduceIte]
      rw [mem_cyl] at h
      push Not at h
      obtain ⟨i, hi, hx⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [f, hi, hx])
  have sm (i) : ∑ b, f i b = if i ∈ s then 1 / 3 else 1 := by
    by_cases hi : i ∈ s
    · simp [f, hi]
    · norm_num [f, hi]
  have e := Fintype.prod_sum f
  simp_rw [prod, sm] at e
  rw [← sum_filter, ← prod_filter] at e
  simpa [cyl] using e.symm

theorem uniform_point (z : Word) : (1 : ℝ) / 3^11 ≤ 1 / 729 := by
  let a := fun k => ∑ _x ∈ univ.filter (fun x => hammingDist x z = k), (1 : ℝ)/3^11
  have hm : Moments a := fun j hj => moment _ uniform_five z j hj
  have hh := point_of_moments a hm (fun _ => sum_nonneg fun _ _ => by positivity)
  have hu : univ.filter (fun x => hammingDist x z = 0) = {z} := by ext; simp [dist_zero]
  simpa [a, hu] using hh

noncomputable def shellVector (k : ℕ) : ℝ :=
  (if k = 0 then 1 else if k = 5 ∨ k = 6 then 132 else if k = 8 then 330
    else if k = 9 then 110 else if k = 11 then 24 else 0) / 729

set_option maxHeartbeats 1000000 in
theorem saturation_moments : Moments shellVector := by
  intro j hj
  interval_cases j <;> norm_num [sum_range_succ, Nat.choose, shellVector]


open Shadow
open scoped Matrix

theorem flat_joint (n l : ℕ) [NeZero l] :
    JointUniform (n := n) (l := l) (flat (2^n*l)) := by
  intro A B s hs ho
  simp only [jointEval,flat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.prod_sum, ← mul_sum, Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul]
  push_cast
  have hn : (2 : ℂ)^n * l ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast NeZero.ne l)
  rw [mul_comm _ ((2 : ℂ)^n * l), ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

theorem flat_joint6 :
    let Q : JointQ 10 6 := flat (2^10*6)
    (Q * Q).trace.re ≤ 101 / 420 := by
  obtain ⟨M,hm⟩ := flat_factor (Joint 10 6) (2^10*6)
  have hu := flat_joint 10 6
  rw [← hm] at hu
  have h := mixed6 M hu
  rw [hm] at h
  exact h

theorem flat_joint2 :
    let Q : JointQ 10 2 := flat (2^10*2)
    (Q * Q).trace.re ≤ 1 / 2 := by
  obtain ⟨M,hm⟩ := flat_factor (Joint 10 2) (2^10*2)
  have hu := flat_joint 10 2
  rw [← hm] at hu
  have h := mixed2 M hu
  rw [hm] at h
  exact h

end OpenQuantumProblem35
