/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Stability.Inverse

@[expose] public section

/-!
# Ternary relations in a translated sumset

## Main results

* `Shape.ternary` transfers the relations from the labels to the lifted base.
* `TernaryModel.core` extracts a progression-free subset by deleting midpoints.
* `ternary_inverse` approximates the set by two sumsets with a common translation.
-/

namespace Green27.Referee

open Finset Half Tableaux Real Filter Lift
open scoped Classical Pointwise

noncomputable section

section transport

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {C V B Y A : Finset G} {a t : G} {L : ℕ}

/-- Three points of `W`, at least one different from `x`, sum to `3 • x` up to an error of cost
at most `7 * L`. -/
def Ternary (W B : Finset G) (L : ℕ) (x : G) :=
  ∃ u ∈ W, ∃ v ∈ W, ∃ w ∈ W, u ≠ x ∧ Cost B (7 * L) (3 • x - (u + v + w))

/-- Separation ensures that lifting a ternary rule preserves its nontriviality. -/
lemma transfer {f : G → G} (err : ∀ y, Cost B L (f y - (a + y)))
    (sep : ∀ x ∈ Y, ∀ y ∈ V, x ≠ y → ¬ Cost B (2 * L) (x - y))
    (rule : ∀ x ∈ Y, Rule V B 3 L x) (x : G) (hx : x ∈ Y) :
    Ternary (V.image f) B L (f x) := by
  obtain ⟨u, hu, nu, z, hz, h⟩ := rule x hx
  change z ∈ (2 : ℕ) • V at hz
  rw [two_nsmul] at hz
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.mp hz
  refine ⟨_, mem_image_of_mem f hu, _, mem_image_of_mem f hv, _, mem_image_of_mem f hw, ?_, ?_⟩
  · intro eq
    apply sep x hx u hu nu.symm
    rw [two_mul]
    have d := (err u).minus (err x)
    rw [eq] at d
    convert d using 1
    abel
  have d := (h.plus (((err x).plus (err x)).plus (err x))).minus
    (((err u).plus (err v)).plus (err w))
  rw [show 7 * L = L + (L + L + L) + (L + L + L) by omega]
  convert d using 1
  abel

/-- Each lost sum uses at least one of the discarded points. -/
lemma removed_pairs (incl : C ⊆ V) :
    (square V t \ square C t).card ≤ (V.card - C.card) * V.card := by
  have diff : square V t \ square C t ⊆ ((V \ C) + V).image (fun x => x + t) := by
    intro x hx
    obtain ⟨h, n⟩ := mem_sdiff.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hy
    by_cases cu : u ∈ C
    · have cv : v ∉ C := fun g => n (mem_image_of_mem _ (add_mem_add cu g))
      exact mem_image.mpr ⟨_, add_mem_add (mem_sdiff.mpr ⟨hv, cv⟩) hu, by rw [add_comm v u]⟩
    exact mem_image.mpr ⟨_, add_mem_add (mem_sdiff.mpr ⟨hu, cu⟩) hv, rfl⟩
  rw [← card_sdiff_of_subset incl]
  exact (card_le_card diff).trans (card_image_le.trans card_add_le)

private lemma sdiff_triangle {α : Type*} [DecidableEq α] (S U V : Finset α) :
    (S \ V).card ≤ (S \ U).card + (U \ V).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨h, n⟩ := mem_sdiff.mp hx
  by_cases mem : x ∈ U
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem, n⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨h, mem⟩)

lemma shrink (incl : C ⊆ V) :
    distance A (square C t) ≤ distance A (square V t) + (V.card - C.card) * V.card := by
  have sub : square C t ⊆ square V t := image_mono (fun x => x + t) (add_subset_add incl incl)
  have bound := removed_pairs (t := t) incl
  have d := card_le_card (sdiff_subset_sdiff sub (Subset.refl A))
  have part : (A \ square C t).card ≤ (A \ square V t).card + (square V t \ square C t).card :=
    sdiff_triangle A (square V t) (square C t)
  unfold distance
  omega

lemma enlargement (incl : C ⊆ V) :
    distance A (square V t) ≤ distance A (square C t) + (V.card - C.card) * V.card := by
  have sub : square C t ⊆ square V t := image_mono (fun x => x + t) (add_subset_add incl incl)
  have bound := removed_pairs (t := t) incl
  have d := card_le_card (sdiff_subset_sdiff (Subset.refl A) sub)
  have part := sdiff_triangle (square V t) (square C t) A
  unfold distance
  omega

end transport

/-- Two bases `X ⊆ W` with a common translation. The smaller base lies in `A`, and each of its
points admits a ternary relation in `W` with the same error set. -/
def TernaryModel {p : ℕ} (A : Finset (ZMod p)) (δ : ℝ) : Prop :=
  ∃ W X B : Finset (ZMod p), ∃ t : ZMod p, ∃ L k : ℕ,
    X ⊆ W ∧ X ⊆ A ∧ (1 - 520 * δ) * T p ≤ X.card ∧ (W.card : ℝ) ≤ (1 + 3 * δ) * T p ∧
    (distance A (square W t) : ℝ) ≤ 3200 * δ * T p ^ 2 ∧
    (distance A (square X t) : ℝ) ≤ 2080 * δ * T p ^ 2 ∧
    (∀ x ∈ X, Ternary W B L x) ∧ ((midpoints W).card : ℝ) ≤ 12 * δ * T p ∧
    T p ≤ 2 * (k : ℝ) ∧
    log (((k * L) • signed B).card : ℝ) ≤ 2 * δ * log p

/-- Enlarging the base to the image of all labels gives ternary relations in the enlarged set. -/
theorem Shape.ternary {p : ℕ} {A : Finset (ZMod p)} {δ : ℝ} (h : Shape A δ)
    (hd : 0 < δ) (tiny : δ ≤ 1 / 1000) : TernaryModel A δ := by
  obtain ⟨C, ca, t, V, Y, B, a, _, L, k, lc, _, sub, vs, _, d, _,
    ⟨f, fy, err, mp⟩, rule, sep, kl, logc⟩ := h
  let W := V.image f
  have cw : C ⊆ W := fy.trans (image_mono f sub)
  have ws : (W.card : ℝ) ≤ (1 + 3 * δ) * T p := (Nat.cast_le.mpr card_image_le).trans vs
  refine ⟨W, C, B, t, L, k, cw, ca, lc, ws, ?_, d, ?_, mp, kl, logc⟩
  · have tp : 0 ≤ T p := div_nonneg (log_natCast_nonneg p) (log_nonneg (by norm_num))
    have extra : (W.card : ℝ) - C.card ≤ 523 * δ * T p := by linarith only [ws, lc]
    have wt : (W.card : ℝ) ≤ 2 * T p := by
      linarith only [ws, tp, mul_le_mul_of_nonneg_right tiny tp]
    have d' := Nat.cast_le (α := ℝ) |>.mpr (enlargement (A := A) (t := t) cw)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (card_le_card cw)] at d'
    linarith only [d, d', mul_le_mul extra wt (Nat.cast_nonneg _) (by positivity),
      mul_nonneg hd.le (sq_nonneg (T p))]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp (fy hx)
  exact transfer err sep rule y hy

/-- After deleting the midpoints of `W` from `X`, each surviving double has a unique
representation even in `W`. -/
theorem TernaryModel.core {p : ℕ} {A : Finset (ZMod p)} {δ : ℝ} (h : TernaryModel A δ)
    (hd : 0 < δ) (tiny : δ ≤ 1 / 1000) :
    ∃ C ⊆ A, ∃ W B : Finset (ZMod p), ∃ t : ZMod p, ∃ L k : ℕ,
      C ⊆ W ∧ (1 - 532 * δ) * T p ≤ C.card ∧ (W.card : ℝ) ≤ (1 + 3 * δ) * T p ∧
      (distance A (square C t) : ℝ) ≤ 2104 * δ * T p ^ 2 ∧
      (∀ x ∈ C, ∀ u ∈ W, ∀ v ∈ W, x + x = u + v → u = x ∧ v = x) ∧
      (∀ x ∈ C, Ternary W B L x) ∧ T p ≤ 2 * (k : ℝ) ∧
      log (((k * L) • signed B).card : ℝ) ≤ 2 * δ * log p := by
  obtain ⟨W, X, B, t, L, k, xw, xa, lc, ws, _, dist, tern, mp, kl, logc⟩ := h
  let C := X \ midpoints W
  have cx : C ⊆ X := sdiff_subset
  have missing : (X.card : ℝ) - C.card ≤ 12 * δ * T p := by
    have dif : X.card ≤ C.card + (midpoints W).card := card_le_card_sdiff_add_card
    have g : (X.card : ℝ) ≤ C.card + (midpoints W).card := by exact_mod_cast dif
    linarith only [g, mp]
  refine ⟨C, cx.trans xa, W, B, t, L, k, cx.trans xw, ?_, ws, ?_, ?_,
    fun x hx => tern x (cx hx), kl, logc⟩
  · linarith only [lc, missing]
  · have tp : 0 ≤ T p := div_nonneg (log_natCast_nonneg p) (log_nonneg (by norm_num))
    have xt : (X.card : ℝ) ≤ 2 * T p := (Nat.cast_le.mpr (card_le_card xw)).trans (ws.trans
      (mul_le_mul_of_nonneg_right (by linarith) tp))
    have h := Nat.cast_le (α := ℝ) |>.mpr (shrink (A := A) (t := t) cx)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (card_le_card cx)] at h
    linarith only [h, dist, mul_le_mul missing xt (Nat.cast_nonneg _) (by positivity)]
  intro x hx u hu v hv eq
  have e : u = x := Classical.byContradiction fun n =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨xw (cx hx), u, hu, v, hv, n, eq⟩)
  exact ⟨e, add_left_cancel (e ▸ eq.symm : x + v = x + x)⟩

/-- For sufficiently large primes, every admissible set below the size cutoff admits a ternary
model. -/
theorem ternary_inverse (δ : ℝ) (hd : 0 < δ) (tiny : δ ≤ 1 / 1000) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, ∀ A : Finset (ZMod p), 2 ≤ A.card →
      HasNoUniqueRepresentation A → (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2 → TernaryModel A δ := by
  filter_upwards [inverse δ hd tiny] with p h
  exact fun A size ok near => (h A size ok near).ternary hd tiny

end
end Green27.Referee
