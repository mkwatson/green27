/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.M4High
public import Staircase.M4Padding

@[expose] public section

open Finset Real Green27.Walk
namespace Green27.M4
noncomputable section
variable {ι α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

variable {r : ℕ}
def mass (p : Law α) (b : Fin r → α) (s : Finset (Fin r)) := ∏ i ∈ s, p.p (b i)

def agree (a : ι → Fin r → α) (s : Finset (Fin r)) (b : Fin r → α) (w : ι) :=
  ∀ i ∈ s, a w i = b i

instance (a : ι → Fin r → α) (s : Finset (Fin r)) (b : Fin r → α) :
    DecidablePred (agree a s b) := fun w => by unfold agree; infer_instance

omit [DecidableEq α] in
lemma mass_pos (p : Law α) (b : Fin r → α) (s : Finset (Fin r)) : 0 < mass p b s :=
  prod_pos fun _ _ => p.positive _

lemma hit_product (p : Law α) (a : ι → Fin r → α) (s : Finset (Fin r))
    (b : Fin r → α) (w : ι) :
    ∏ i ∈ s, p.hit (a w i) (b i) = if agree a s b w then (mass p b s)⁻¹ else 0 := by
  split
  next h =>
    rw [mass, ← prod_inv_distrib]
    exact prod_congr rfl fun i hi => by simp [Law.hit, h i hi]
  next h =>
    unfold agree at h
    push Not at h
    obtain ⟨i, hi, he⟩ := h
    exact prod_eq_zero hi (by simp [Law.hit, he])

variable [Fintype ι] [Nonempty ι]

/-- A uniform row count, in the normalization used for (12), directly
supplies the hypothesis on one side of the generalized walk. -/
lemma slots_of_counts (p : Law α) (a : ι → Fin r → α) (I : Finset (Fin r))
    {k : ℕ} {C : ℝ}
    (h : ∀ s ⊆ I, ∀ b, ((univ.filter (agree a s b)).card:ℝ) ≤
        Fintype.card ι * (C * (k:ℝ)^s.card) * mass p b s) :
    Many.OnSlots (flat ι) p a I k C := by
  intro s hs b
  simp only [Law.mean, flat, hit_product, mul_ite, mul_zero, ← sum_filter,
    sum_const, nsmul_eq_mul]
  have hm := mass_pos p b s
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  field_simp
  linarith only [h s hs b]

end
end Green27.M4
