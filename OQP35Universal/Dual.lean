module
public import OQP35Universal.Defs

@[expose] public section
open Finset
namespace OpenQuantumProblem35.Dual

def term (n i j k : ℕ) : ℤ :=
  (-1)^k * 3^(i-k) * (Nat.choose j k : ℤ) * (Nat.choose (n-j) (i-k) : ℤ)

def partialK (n i j : ℕ) : ℕ → ℤ
  | 0 => term n i j 0
  | k+1 => partialK n i j k + term n i j (k+1)

def kr (n i j : ℕ) : ℤ := partialK n i j i

def extra (l : ℕ) (g : Bool) (i j : ℕ) : ℤ :=
  if g then
    if i = 0 then (if j = 0 then (l : ℤ) - 1 else -1)
    else (if j = 0 then (l : ℤ) + 1 else 1)
  else if i = 0 then 1 else (if j = 0 then (l : ℤ)^2 - 1 else -1)

def row (n l : ℕ) (g : Bool) (i j : ℕ) : ℤ :=
  let w := if l = 1 then 1 else 2
  (if g then (-1 : ℤ)^(j/w) else 1) * kr n (i/w) (j/w) *
    (if l = 1 then 1 else extra l g (i%2) (j%2))

def Feasible (n l : ℕ) (P : ℕ → ℝ) : Prop :=
  P 0 = 1 ∧ (∀ j, 0 ≤ P j) ∧
  (∀ j, 0 < j → j < (if l = 1 then n/2+1 else 10) → P j = 0) ∧
  ∀ (g : Bool) (i : ℕ), 0 ≤ ∑ j ∈ range ((n+1)*(if l = 1 then 1 else 2)),
    (row n l g i j : ℝ) * P j

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

theorem certC049 (j : ℕ) (hj : j < 9) (hc : j = 0 ∨ 5 ≤ j) :
    3 * row 8 1 false 1 j +
    1 * row 8 1 false 2 j +
    4 * row 8 1 true 0 j +
    2 * row 8 1 true 1 j ≤
      (if j = 0 then 384 else 0) - 8 := by
  interval_cases j <;> first | omega | decide

theorem boundC049 (P : ℕ → ℝ) (h : Feasible 8 1 P) :
    (∑ j ∈ range 9, P j) ≤ 256 * (3/16 : ℝ) := by
  obtain ⟨h0, hn, hz, hr⟩ := h
  have hc : ∀ j ∈ range 9,
      ((3 * row 8 1 false 1 j +
    1 * row 8 1 false 2 j +
    4 * row 8 1 true 0 j +
    2 * row 8 1 true 1 j : ℤ) : ℝ) * P j ≤
        ((if j = 0 then 384 else 0) - 8) * P j := by
    intro j hj
    by_cases hw : j = 0 ∨ 5 ≤ j
    · apply mul_le_mul_of_nonneg_right _ (hn j)
      exact_mod_cast certC049 j (mem_range.mp hj) hw
    · rw [hz j (by omega) (by change j < 5; omega), mul_zero, mul_zero]
  have hs := sum_le_sum hc
  push_cast at hs
  simp only [add_mul, mul_assoc, sub_mul, ite_mul, zero_mul, one_mul, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_range, h0] at hs
  norm_num at hs
  have r10 := hr false 1
  change 0 ≤ ∑ j ∈ range 9, (↑(row 8 1 false 1 j) : ℝ) * P j at r10
  have r11 := hr false 2
  change 0 ≤ ∑ j ∈ range 9, (↑(row 8 1 false 2 j) : ℝ) * P j at r11
  have r18 := hr true 0
  change 0 ≤ ∑ j ∈ range 9, (↑(row 8 1 true 0 j) : ℝ) * P j at r18
  have r19 := hr true 1
  change 0 ≤ ∑ j ∈ range 9, (↑(row 8 1 true 1 j) : ℝ) * P j at r19
  linarith only [hs, r10, r11, r18, r19]

theorem certC050 (j : ℕ) (hj : j < 11) (hc : j = 0 ∨ 6 ≤ j) :
    72 * row 10 1 false 1 j +
    28 * row 10 1 false 2 j +
    6 * row 10 1 false 3 j +
    8 * row 10 1 true 2 j +
    3 * row 10 1 true 3 j ≤
      (if j = 0 then 46080 else 0) - 180 := by
  interval_cases j <;> first | omega | decide

theorem boundC050 (P : ℕ → ℝ) (h : Feasible 10 1 P) :
    (∑ j ∈ range 11, P j) ≤ 1024 * (1/4 : ℝ) := by
  obtain ⟨h0, hn, hz, hr⟩ := h
  have hc : ∀ j ∈ range 11,
      ((72 * row 10 1 false 1 j +
    28 * row 10 1 false 2 j +
    6 * row 10 1 false 3 j +
    8 * row 10 1 true 2 j +
    3 * row 10 1 true 3 j : ℤ) : ℝ) * P j ≤
        ((if j = 0 then 46080 else 0) - 180) * P j := by
    intro j hj
    by_cases hw : j = 0 ∨ 6 ≤ j
    · apply mul_le_mul_of_nonneg_right _ (hn j)
      exact_mod_cast certC050 j (mem_range.mp hj) hw
    · rw [hz j (by omega) (by change j < 6; omega), mul_zero, mul_zero]
  have hs := sum_le_sum hc
  push_cast at hs
  simp only [add_mul, mul_assoc, sub_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_range, h0] at hs
  norm_num at hs
  have r12 := hr false 1
  change 0 ≤ ∑ j ∈ range 11, (↑(row 10 1 false 1 j) : ℝ) * P j at r12
  have r13 := hr false 2
  change 0 ≤ ∑ j ∈ range 11, (↑(row 10 1 false 2 j) : ℝ) * P j at r13
  have r14 := hr false 3
  change 0 ≤ ∑ j ∈ range 11, (↑(row 10 1 false 3 j) : ℝ) * P j at r14
  have r24 := hr true 2
  change 0 ≤ ∑ j ∈ range 11, (↑(row 10 1 true 2 j) : ℝ) * P j at r24
  have r25 := hr true 3
  change 0 ≤ ∑ j ∈ range 11, (↑(row 10 1 true 3 j) : ℝ) * P j at r25
  linarith only [hs, r12, r13, r14, r24, r25]

theorem certC051 (j : ℕ) (hj : j < 12) (hc : j = 0 ∨ 6 ≤ j) :
    120 * row 11 1 false 1 j +
    182 * row 11 1 false 2 j +
    74 * row 11 1 true 2 j +
    24 * row 11 1 true 3 j +
    29 * row 11 1 true 4 j ≤
      (if j = 0 then 1013760 else 0) - 990 := by
  interval_cases j <;> first | omega | decide

theorem boundC051 (P : ℕ → ℝ) (h : Feasible 11 1 P) :
    (∑ j ∈ range 12, P j) ≤ 2048 * (1/2 : ℝ) := by
  obtain ⟨h0, hn, hz, hr⟩ := h
  have hc : ∀ j ∈ range 12,
      ((120 * row 11 1 false 1 j +
    182 * row 11 1 false 2 j +
    74 * row 11 1 true 2 j +
    24 * row 11 1 true 3 j +
    29 * row 11 1 true 4 j : ℤ) : ℝ) * P j ≤
        ((if j = 0 then 1013760 else 0) - 990) * P j := by
    intro j hj
    by_cases hw : j = 0 ∨ 6 ≤ j
    · apply mul_le_mul_of_nonneg_right _ (hn j)
      exact_mod_cast certC051 j (mem_range.mp hj) hw
    · rw [hz j (by omega) (by change j < 6; omega), mul_zero, mul_zero]
  have hs := sum_le_sum hc
  push_cast at hs
  simp only [add_mul, mul_assoc, sub_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_range, h0] at hs
  norm_num at hs
  have r13 := hr false 1
  change 0 ≤ ∑ j ∈ range 12, (↑(row 11 1 false 1 j) : ℝ) * P j at r13
  have r14 := hr false 2
  change 0 ≤ ∑ j ∈ range 12, (↑(row 11 1 false 2 j) : ℝ) * P j at r14
  have r26 := hr true 2
  change 0 ≤ ∑ j ∈ range 12, (↑(row 11 1 true 2 j) : ℝ) * P j at r26
  have r27 := hr true 3
  change 0 ≤ ∑ j ∈ range 12, (↑(row 11 1 true 3 j) : ℝ) * P j at r27
  have r28 := hr true 4
  change 0 ≤ ∑ j ∈ range 12, (↑(row 11 1 true 4 j) : ℝ) * P j at r28
  linarith only [hs, r13, r14, r26, r27, r28]

theorem certC052 (j : ℕ) (hj : j < 13) (hc : j = 0 ∨ 7 ≤ j) :
    13 * row 12 1 false 1 j +
    4 * row 12 1 false 2 j +
    1 * row 12 1 false 3 j +
    20 * row 12 1 true 0 j +
    6 * row 12 1 true 1 j +
    2 * row 12 1 true 2 j ≤
      (if j = 0 then 10240 else 0) - 32 := by
  interval_cases j <;> first | omega | decide

theorem boundC052 (P : ℕ → ℝ) (h : Feasible 12 1 P) :
    (∑ j ∈ range 13, P j) ≤ 4096 * (5/64 : ℝ) := by
  obtain ⟨h0, hn, hz, hr⟩ := h
  have hc : ∀ j ∈ range 13,
      ((13 * row 12 1 false 1 j +
    4 * row 12 1 false 2 j +
    1 * row 12 1 false 3 j +
    20 * row 12 1 true 0 j +
    6 * row 12 1 true 1 j +
    2 * row 12 1 true 2 j : ℤ) : ℝ) * P j ≤
        ((if j = 0 then 10240 else 0) - 32) * P j := by
    intro j hj
    by_cases hw : j = 0 ∨ 7 ≤ j
    · apply mul_le_mul_of_nonneg_right _ (hn j)
      exact_mod_cast certC052 j (mem_range.mp hj) hw
    · rw [hz j (by omega) (by change j < 7; omega), mul_zero, mul_zero]
  have hs := sum_le_sum hc
  push_cast at hs
  simp only [add_mul, mul_assoc, sub_mul, ite_mul, zero_mul, one_mul, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_range, h0] at hs
  norm_num at hs
  have r14 := hr false 1
  change 0 ≤ ∑ j ∈ range 13, (↑(row 12 1 false 1 j) : ℝ) * P j at r14
  have r15 := hr false 2
  change 0 ≤ ∑ j ∈ range 13, (↑(row 12 1 false 2 j) : ℝ) * P j at r15
  have r16 := hr false 3
  change 0 ≤ ∑ j ∈ range 13, (↑(row 12 1 false 3 j) : ℝ) * P j at r16
  have r26 := hr true 0
  change 0 ≤ ∑ j ∈ range 13, (↑(row 12 1 true 0 j) : ℝ) * P j at r26
  have r27 := hr true 1
  change 0 ≤ ∑ j ∈ range 13, (↑(row 12 1 true 1 j) : ℝ) * P j at r27
  have r28 := hr true 2
  change 0 ≤ ∑ j ∈ range 13, (↑(row 12 1 true 2 j) : ℝ) * P j at r28
  linarith only [hs, r14, r15, r16, r26, r27, r28]

theorem certJ120 (j : ℕ) (hj : j < 22) (hc : j = 0 ∨ 10 ≤ j) :
    64512 * (if j = 10 then (1 : ℤ) else 0) +
    27648 * (if j = 20 then (1 : ℤ) else 0) +
    3432 * row 10 6 false 2 j +
    1384 * row 10 6 false 4 j +
    16 * row 10 6 false 5 j +
    654 * row 10 6 false 6 j +
    138 * row 10 6 false 8 j +
    96 * row 10 6 true 0 j +
    1416 * row 10 6 true 1 j +
    936 * row 10 6 true 3 j +
    264 * row 10 6 true 5 j +
    108 * row 10 6 true 6 j ≤
      (if j = 0 then 8067072 else 0) - 5460 := by
  interval_cases j <;> first | omega | decide

theorem boundJ120 (P : ℕ → ℝ) (h : Feasible 10 6 P) :
    (∑ j ∈ range 22, P j) ≤ 6144 * (101/420 : ℝ) := by
  obtain ⟨h0, hn, hz, hr⟩ := h
  have hc : ∀ j ∈ range 22,
      ((64512 * (if j = 10 then (1 : ℤ) else 0) +
    27648 * (if j = 20 then (1 : ℤ) else 0) +
    3432 * row 10 6 false 2 j +
    1384 * row 10 6 false 4 j +
    16 * row 10 6 false 5 j +
    654 * row 10 6 false 6 j +
    138 * row 10 6 false 8 j +
    96 * row 10 6 true 0 j +
    1416 * row 10 6 true 1 j +
    936 * row 10 6 true 3 j +
    264 * row 10 6 true 5 j +
    108 * row 10 6 true 6 j : ℤ) : ℝ) * P j ≤
        ((if j = 0 then 8067072 else 0) - 5460) * P j := by
    intro j hj
    by_cases hw : j = 0 ∨ 10 ≤ j
    · apply mul_le_mul_of_nonneg_right _ (hn j)
      exact_mod_cast certJ120 j (mem_range.mp hj) hw
    · rw [hz j (by omega) (by change j < 10; omega), mul_zero, mul_zero]
  have hs := sum_le_sum hc
  push_cast at hs
  simp only [add_mul, mul_assoc, sub_mul, ite_mul, zero_mul, one_mul, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_range, h0] at hs
  norm_num at hs
  have r10 := hn 10
  have r20 := hn 20
  have r24 := hr false 2
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 6 false 2 j) : ℝ) * P j at r24
  have r26 := hr false 4
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 6 false 4 j) : ℝ) * P j at r26
  have r27 := hr false 5
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 6 false 5 j) : ℝ) * P j at r27
  have r28 := hr false 6
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 6 false 6 j) : ℝ) * P j at r28
  have r30 := hr false 8
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 6 false 8 j) : ℝ) * P j at r30
  have r44 := hr true 0
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 6 true 0 j) : ℝ) * P j at r44
  have r45 := hr true 1
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 6 true 1 j) : ℝ) * P j at r45
  have r47 := hr true 3
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 6 true 3 j) : ℝ) * P j at r47
  have r49 := hr true 5
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 6 true 5 j) : ℝ) * P j at r49
  have r50 := hr true 6
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 6 true 6 j) : ℝ) * P j at r50
  linarith only [hs, r10, r20, r24, r26, r27, r28, r30, r44, r45, r47, r49, r50]

theorem certJ047 (j : ℕ) (hj : j < 22) (hc : j = 0 ∨ 10 ≤ j) :
    648 * row 10 2 false 2 j +
    152 * row 10 2 false 3 j +
    504 * row 10 2 false 4 j +
    74 * row 10 2 false 6 j +
    1260 * row 10 2 true 1 j +
    608 * row 10 2 true 3 j +
    52 * row 10 2 true 4 j +
    252 * row 10 2 true 5 j +
    25 * row 10 2 true 6 j +
    89 * row 10 2 true 7 j +
    38 * row 10 2 true 8 j ≤
      (if j = 0 then 2457600 else 0) - 2400 := by
  interval_cases j <;> first | omega | decide

theorem boundJ047 (P : ℕ → ℝ) (h : Feasible 10 2 P) :
    (∑ j ∈ range 22, P j) ≤ 2048 * (1/2 : ℝ) := by
  obtain ⟨h0, hn, hz, hr⟩ := h
  have hc : ∀ j ∈ range 22,
      ((648 * row 10 2 false 2 j +
    152 * row 10 2 false 3 j +
    504 * row 10 2 false 4 j +
    74 * row 10 2 false 6 j +
    1260 * row 10 2 true 1 j +
    608 * row 10 2 true 3 j +
    52 * row 10 2 true 4 j +
    252 * row 10 2 true 5 j +
    25 * row 10 2 true 6 j +
    89 * row 10 2 true 7 j +
    38 * row 10 2 true 8 j : ℤ) : ℝ) * P j ≤
        ((if j = 0 then 2457600 else 0) - 2400) * P j := by
    intro j hj
    by_cases hw : j = 0 ∨ 10 ≤ j
    · apply mul_le_mul_of_nonneg_right _ (hn j)
      exact_mod_cast certJ047 j (mem_range.mp hj) hw
    · rw [hz j (by omega) (by change j < 10; omega), mul_zero, mul_zero]
  have hs := sum_le_sum hc
  push_cast at hs
  simp only [add_mul, mul_assoc, sub_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_range, h0] at hs
  norm_num at hs
  have r24 := hr false 2
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 2 false 2 j) : ℝ) * P j at r24
  have r25 := hr false 3
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 2 false 3 j) : ℝ) * P j at r25
  have r26 := hr false 4
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 2 false 4 j) : ℝ) * P j at r26
  have r28 := hr false 6
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 2 false 6 j) : ℝ) * P j at r28
  have r45 := hr true 1
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 2 true 1 j) : ℝ) * P j at r45
  have r47 := hr true 3
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 2 true 3 j) : ℝ) * P j at r47
  have r48 := hr true 4
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 2 true 4 j) : ℝ) * P j at r48
  have r49 := hr true 5
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 2 true 5 j) : ℝ) * P j at r49
  have r50 := hr true 6
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 2 true 6 j) : ℝ) * P j at r50
  have r51 := hr true 7
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 2 true 7 j) : ℝ) * P j at r51
  have r52 := hr true 8
  change 0 ≤ ∑ j ∈ range 22, (↑(row 10 2 true 8 j) : ℝ) * P j at r52
  linarith only [hs, r24, r25, r26, r28, r45, r47, r48, r49, r50, r51, r52]

end OpenQuantumProblem35.Dual
