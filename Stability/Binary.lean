/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Stability.Density

@[expose] public section

/-!
# Binary replacements and three-term progressions

## Main results

* `binary_transfer` bounds the number of midpoints in a lifted base by counting binary rules.
* `Profile.binary` bounds the number of such rules by the saving in digit cost.
-/

namespace Green27.Referee

open Finset Half Cover Real
open scoped Classical Pointwise

noncomputable section

/-- Points of `W` that are midpoints of a nonconstant three-term progression in `W`. -/
def midpoints {G : Type*} [AddCommGroup G] [DecidableEq G] (W : Finset G) :=
  W.filter fun x => ∃ u ∈ W, ∃ v ∈ W, u ≠ x ∧ x + x = u + v

/-- Each midpoint of the image has a preimage admitting a binary replacement. -/
lemma binary_transfer {G : Type*} [AddCommGroup G] [DecidableEq G]
    {V B : Finset G} {L e : ℕ} {f : G → G} {a : G}
    (le : 4 * e ≤ L) (err : ∀ y, Cost B e (f y - (a + y))) :
    (midpoints (V.image f)).card ≤ (V.filter (Rule V B 2 L)).card := by
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro z hz
  obtain ⟨iz, u, iu, v, iv, ne, eq⟩ := mem_filter.mp hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp iz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp iu
  obtain ⟨w, hw, rfl⟩ := mem_image.mp iv
  refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, pair_of_change hy hw ?_
    (.inl fun h => ne (congrArg f h))⟩, rfl⟩
  have g := ((err y).plus (err w)).minus ((err x).plus (err x))
  rw [← add_sub_add_comm, ← add_sub_add_comm, eq] at g
  convert g.up Subset.rfl (show e + e + (e + e) ≤ L by omega) using 1
  abel

variable {p : ℕ} {A : Finset (ZMod p)} {δ : ℝ}

private lemma binary_cost {G : Type*} [DecidableEq G] {U V : Finset G} (sub : U ⊆ V) :
    let rad := fun x => if x ∈ U then 2 else (3 : ℕ)
    log (∏ x ∈ V, rad x : ℕ) ≤ V.card * log 3 - U.card * log 3 / 3 := by
  intro rad
  have prod : (∏ x ∈ V, rad x) = 2 ^ U.card * 3 ^ (V \ U).card := by
    rw [← prod_sdiff sub]
    rw [prod_congr (s₁ := V \ U) (g := fun _ => (3 : ℕ)) rfl
      (fun x hx => ite_eq_right (mem_sdiff.mp hx).2)]
    rw [prod_congr (s₁ := U) (g := fun _ => (2 : ℕ)) rfl
      (fun x hx => ite_eq_left hx)]
    rw [prod_const, prod_const, mul_comm]
  rw [prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      log_mul (by positivity) (by positivity), log_pow, log_pow,
      card_sdiff_of_subset sub,
      Nat.cast_sub (card_le_card sub)]
  linarith only [mul_le_mul_of_nonneg_left three_log_two_le (Nat.cast_nonneg (α := ℝ) U.card)]

set_option maxRecDepth 4096 in
/-- Replacing a ternary digit by a binary one saves `log 3 - log 2`. The bound on the total
saving limits the number of binary rules. -/
lemma Profile.binary (H : Profile p A δ) (hp : p.Prime) (ne : A.Nonempty) (nus : NoUniqueSums A)
    (near : (1 - δ) * Profile.scale A.card ≤ log p / log 3)
    (rules : ∀ a ∈ H.Y, Rule H.V H.B 3 (outer H.r) a)
    (le : H.V.card * log 3 ≤ price A H.V H.Y H.m H.t) :
    ((H.V.filter (Rule H.V H.B 2 (outer H.r))).card : ℝ) ≤ 6 * δ * Profile.scale A.card := by
  let U := H.V.filter (Rule H.V H.B 2 (outer H.r))
  let rad (x : ZMod p) := if x ∈ U then 2 else (3 : ℕ)
  let R := H.V \ H.Y
  have good : H.V \ R ⊆ H.Y := by
    simp [R]
  have ass : Assignment A H.V H.Y H.B H.V R rad (outer H.r) := by
    refine ⟨Subset.rfl, good, H.tests.zero, mem_sdiff.mpr
      ⟨H.tests.zero, fun h => H.tests.nz _ h rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨v, hv, g⟩ := H.cover a ha
      exact ⟨v, hv, g.up H.tests.pb (by have := H.tests.le; unfold outer; omega)⟩
    · intro x; unfold rad; split <;> decide
    · intro x; unfold rad; split <;> decide
    intro x hx
    unfold rad
    split
    · rename_i h; exact (mem_filter.mp h).2
    exact rules x (good hx)
  have l := binary_cost (show U ⊆ H.V from filter_subset _ _)
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have paid := H.paid hp ne nus ass
    (by apply le_trans _ (Nat.le_add_right _ _); unfold R overhead; omega)
    l (le_trans (sub_le_self _ (by positivity)) le)
  have top : H.V.card * log 3 + log H.auxCount ≤ (1 + δ) * Profile.scale A.card * log 3 :=
    (add_le_add le le_rfl).trans H.limit
  have low := (le_div_iff₀ l3).mp near
  change (U.card : ℝ) ≤ _
  apply (mul_le_mul_iff_left₀ l3).mp
  linarith only [top, paid, low]

end
end Green27.Referee
