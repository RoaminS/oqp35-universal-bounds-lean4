module
public import OQP35Universal.Sector
public import OQP35Universal.LocalKernels

@[expose] public section
open Finset Matrix
open scoped Matrix
namespace OpenQuantumProblem35.Shadow
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem value_lin {I : Type} (s : Finset I) (Q : Matrix X X ℂ)
    (K : Kernel X) (L : I → Kernel X) (a : I → ℤ)
    (h : ∀ x y z w, K x y z w = ∑ i ∈ s, (a i : ℂ) * L i x y z w) :
    (value Q K).re = ∑ i ∈ s, (a i : ℝ) * (value Q (L i)).re := by
  have he : value Q K = ∑ i ∈ s, (a i : ℂ) * value Q (L i) := by
    simp only [value, h, mul_sum]
    conv_lhs =>
      arg 2; ext x; arg 2; ext y; arg 2; ext z; rw [sum_comm]
    conv_lhs =>
      arg 2; ext x; arg 2; ext y; rw [sum_comm]
    conv_lhs =>
      arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    ring
  simp [he, Complex.re_sum, Complex.mul_re]

variable {n : ℕ}

def bits (L : Fin n → Kernel (Fin 2)) : Kernel (Config n 2) :=
  fun x y z w => ∏ i, L i (x i) (y i) (z i) (w i)

def localP (s : Finset (Fin n)) (i : Fin n) : Kernel (Fin 2) :=
  if i ∈ s then active else ident

def localW (g : Bool) (t : Finset (Fin n)) (i : Fin n) : Kernel (Fin 2) :=
  fun x y z w => (if i ∈ t then (3 : ℂ) else 1) * ident x y z w +
     (if g then (-1 : ℂ) else 1) * (if i ∈ t then (-1 : ℂ) else 1) * active x y z w

theorem bit_expand (g : Bool) (t : Finset (Fin n)) (x y z w : Config n 2) :
    bits (localW g t) x y z w = ∑ s ∈ univ.powerset, (Dual.weight g t s : ℂ) *
      bits (localP s) x y z w := by
  unfold bits localW
  rw [Dual.expand]
  exact sum_congr rfl fun s _ => congrArg (fun a => (Dual.weight g t s : ℂ) * a)
    (prod_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [localP, h])


theorem localM_gram (t : Finset (Fin n)) (i : Fin n) :
    Gram (twist (localW false t i)) := by
  let L : Kernel (Fin 2) := if i ∈ t then active else ident
  have he : twist (localW false t i) = fun a b c d => 2 * L a b c d := by
    funext a b c d
    have e : ident a d c b = exchange a b c d := by simp [ident,exchange,eq_comm]
    have f : exchange a d c b = ident a b c d := by simp [ident,exchange,eq_comm]
    by_cases h : i ∈ t <;>
      simp only [twist, localW, active, L, h, ↓reduceIte, e, f, Fintype.card_fin,
        Nat.cast_ofNat, Bool.false_eq_true] <;> ring
  have hg : Gram L := by
    unfold L
    split
    · exact active_gram
    · exact ident_gram
  obtain ⟨I, inst, F, hf⟩ := hg
  rw [he]
  refine ⟨Fin 2 × I, inferInstance, fun p => F p.2, fun x y z w => ?_⟩
  simp [hf, Fintype.sum_prod_type]

def untwist (K : Kernel X) : Kernel X := fun x y z w => K x w y z

theorem localG_gram (t : Finset (Fin n)) (i : Fin n) :
    Gram (untwist (localW true t i)) := by
  let ε : ℂ := if i ∈ t then 1 else -1
  have he : untwist (localW true t i) = fun a b c d =>
      2 * pm ε a d b c := by
    funext a b c d
    by_cases h : i ∈ t <;>
      simp [untwist, localW, active, ε, h, pm] <;> ring
  have hg := swap_gram (X := Fin 2) ε (by unfold ε; split <;> norm_num)
    (by unfold ε; split <;> simp)
  obtain ⟨I, inst, F, hf⟩ := hg
  rw [he]
  refine ⟨Fin 2 × I, inferInstance, fun p => F p.2, fun x y z w => ?_⟩
  simp [hf, Fintype.sum_prod_type]

end
end OpenQuantumProblem35.Shadow
