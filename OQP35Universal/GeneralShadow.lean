module
public import OQP35Universal.Special

@[expose] public section
open Finset Matrix
open scoped Matrix MatrixOrder ComplexOrder
namespace OpenQuantumProblem35.Shadow

/-- Completeness in the unscaled Hilbert–Schmidt convention.
Multiplying both basis factors by √d multiplies this twirl by d. -/
theorem twirl {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
    (b : OrthonormalBasis I ℝ (Herm X)) (H : Matrix X X ℂ) (x y : X) :
    (∑ i, ∑ j, ∑ k, (b i).val (x,j) * H j k * (b i).val (k,y)) =
    if x = y then H.trace else 0 := by
  have he (j k : X) :
      ∑ i, (b i).val (x,j) * H j k * (b i).val (k,y) =
      (if (x,j) = (y,k) then 1 else 0) * H j k := by
    rw [← completeness b, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [show star ((b i).val (y,k)) = (b i).val (k,y) from (b i).property y k]
    ring
  rw [sum_comm]
  conv_lhs => arg 2; ext j; rw [sum_comm]
  simp_rw [he]
  by_cases h : x = y <;> simp [h, Matrix.trace]

/-- Every positive semidefinite matrix satisfies both transforms, with arbitrary
local dimensions and a separately chosen row at each site. -/
theorem psd_transforms {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    [∀ i, NeZero (d i)] (Q : Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ)
    (hQ : Q.PosSemidef) (r : ι → ℕ) (g : Bool) :
    0 ≤ (value Q (fun x y z w => ∏ i, lastW g (r i) (x i) (y i) (z i) (w i))).re := by
  have hs : (CFC.sqrt Q)ᴴ = CFC.sqrt Q :=
    (show (CFC.sqrt Q).PosSemidef from (CFC.sqrt_nonneg Q).posSemidef).isHermitian
  have he : CFC.sqrt Q * (CFC.sqrt Q)ᴴ = Q := by
    rw [hs, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  rw [← he]
  cases g
  · exact twist_nonneg (CFC.sqrt Q) _
      (gram_prod (D := fun i => Fin (d i)) (fun i => twist (lastW false (r i)))
        (fun i => lastM (r i)))
  · exact swapTwist_nonneg (CFC.sqrt Q) _
      (gram_prod (D := fun i => Fin (d i)) (fun i => untwist (lastW true (r i)))
        (fun i => lastG (r i)))

end OpenQuantumProblem35.Shadow
