/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import HFold.Referee
import HFold.EdgeCount

@[expose] public section

/-!
# Singleton fibres of the sum map

## Main results

* `incidence` bounds the total size of fibres over uniquely represented pairs.
* `almost_clean` bounds the number of pairs that fail uniqueness or have a nonsingleton fibre.
-/

namespace Green27.Referee.Lift

open Finset Half Cover Slots
open scoped Classical Pointwise

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B S : Finset G} {m e r u : ℕ}

/-- Ordered pairs in `Y × Y` satisfying `R`. -/
def table (Y : Finset G) (R : G → G → Prop) :=
  (Y ×ˢ Y).filter (fun i => R i.1 i.2)

/-- Entries of row `a` in `Y` where `R` fails. -/
def bad (Y : Finset G) (R : G → G → Prop) (a : G) :=
  Y.filter fun b => ¬ R a b

omit [AddCommGroup G] [DecidableEq G] in
lemma count (Y : Finset G) (R : G → G → Prop) :
    (table Y R).card + ∑ a ∈ Y, (bad Y R a).card = Y.card ^ 2 := by
  have h : (table Y R).card = ∑ a ∈ Y, (Y.filter (R a)).card := by
    simp only [table, card_filter, sum_product]
  rw [h, ← sum_add_distrib]
  simp only [bad, card_filter_add_card_filter_not, sum_const, smul_eq_mul, sq]

omit [AddCommGroup G] [DecidableEq G] in
lemma average (ne : Y.Nonempty) {R : G → G → Prop}
    (h : ∑ a ∈ Y, (bad Y R a).card ≤ Y.card * u) :
    ∃ a ∈ Y, (bad Y R a).card ≤ u := by
  obtain ⟨a, ha, lo⟩ := Y.exists_min_image (fun x => (bad Y R x).card) ne
  refine ⟨a, ha, le_of_mul_le_mul_left ?_ (card_pos.mpr ne)⟩
  calc
    _ = ∑ _ ∈ Y, (bad Y R a).card := by simp
    _ ≤ _ := (sum_le_sum lo).trans h

/-- Each point of `S` belongs to at most two of the indicated fibres, one for each ordering. -/
lemma incidence (H : Tests A V Y P D Q B e r m) (T : Finset (G × G))
    (inside : ∀ i ∈ T, i.1 ∈ Y ∧ i.2 ∈ Y ∧ Unique V Q r i.1 i.2)
    (sub : ∀ i ∈ T, fibre A P e (i.1 + i.2) ⊆ S) :
    ∑ i ∈ T, (fibre A P e (i.1 + i.2)).card ≤ 2 * S.card := by
  let F (z : G × G) := fibre A P e (z.1 + z.2)
  have upper (w : G) : (T.filter fun z => w ∈ F z).card ≤ 2 := by
    by_cases h : (T.filter fun z => w ∈ F z).Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨⟨x, y⟩, hz⟩ := h
    obtain ⟨hxy, hf⟩ := mem_filter.mp hz
    have hg : Unique V Q r x y := (inside _ hxy).2.2
    apply le_trans _ (card_le_two (a := (x, y)) (b := (y, x)))
    apply card_le_card
    rintro ⟨u, v⟩ hu
    obtain ⟨hh', hf'⟩ := mem_filter.mp hu
    obtain ⟨hu, hv, _⟩ := inside _ hh'
    have h1 : Cost P e (w - (x + y)) := (mem_filter.mp hf).2
    have h2 : Cost P e (w - (u + v)) := (mem_filter.mp hf').2
    have eq : Cost Q (nextRad r) (x + y - (u + v)) := by
      have le := H.le
      convert (h2.minus h1).up H.pq (show e + e ≤ nextRad r by unfold nextRad; omega) using 1
      abel
    rcases hg u (H.good hu) v (H.good hv) eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  calc
    _ = ∑ z ∈ T, ∑ w ∈ S, if w ∈ F z then 1 else 0 := by
      apply sum_congr rfl
      intro z hz
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub _ hz)]
    _ = ∑ w ∈ S, (T.filter fun z => w ∈ F z).card := by rw [sum_comm]; simp only [card_filter]
    _ ≤ ∑ _w ∈ S, 2 := sum_le_sum fun _ _ => upper _
    _ = _ := by simp [mul_comm]

/-- The pair is unique up to the allowed error, and its sum has exactly one lift to `A`. -/
def Clean (A V P Q : Finset G) (e r : ℕ) (a b : G) :=
  Unique V Q r a b ∧ (fibre A P e (a + b)).card = 1

/-- If each row misses at most `u` neighbours, at most `7 * u * Y.card` ordered pairs fail the
clean pair test. -/
theorem almost_clean (H : Tests A V Y P D Q B e r m)
    (size : 2 * A.card ≤ (Y.card + u) ^ 2) (small : u ≤ Y.card)
    (deg : ∀ a ∈ Y, Y.card ≤ (neighbors A P Y e a).card + u)
    (w : width m ≤ u) :
    ∑ a ∈ Y, (bad Y (Clean A V P Q e r) a).card ≤ Y.card * (7 * u) := by
  let U := (Y ×ˢ Y).filter fun i => ¬ Unique V Q r i.1 i.2
  let T := graph A P Y e \ U
  let R := Clean A V P Q e r
  have cu : U.card ≤ Y.card * u := by
    have eq : U.card = ∑ a ∈ Y, (Y.filter fun b => ¬ Unique V Q r a b).card := by
      simp only [U, card_filter, sum_product]
    rw [eq, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun _ ha => (H.few ha).trans w)
  have g : Y.card ^ 2 ≤ (graph A P Y e).card + Y.card * u := by
    rw [graph_size, sq, ← smul_eq_mul, ← sum_const, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum deg
  have ct : Y.card ^ 2 ≤ T.card + 2 * (Y.card * u) := by
    have bound : (graph A P Y e).card ≤ T.card + U.card := card_le_card_sdiff_add_card
    omega
  have inside (i) (hi : i ∈ T) : i.1 ∈ Y ∧ i.2 ∈ Y ∧ Unique V Q r i.1 i.2 := by
    have prod := (mem_filter.mp (mem_sdiff.mp hi).1).1
    obtain ⟨ha, hb⟩ := mem_product.mp prod
    exact ⟨ha, hb, Classical.byContradiction fun no =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨prod, no⟩)⟩
  have pay := incidence (S := A) H T inside (fun _ _ => filter_subset _ _)
  have lower : 2 * T.card ≤ 2 * A.card + (table Y R).card := by
    have one : ∑ i ∈ T, (if i ∈ table Y R then 1 else 0 : ℕ) ≤ (table Y R).card := by
      rw [← card_filter]
      exact card_le_card (fun i hi => (mem_filter.mp hi).2)
    apply le_trans _ (Nat.add_le_add pay one)
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨ha, hb, hg⟩ := inside i hi
    have pos : 0 < (fibre A P e (i.1 + i.2)).card :=
      card_pos.mpr (mem_filter.mp (mem_sdiff.mp hi).1).2
    by_cases eq : (fibre A P e (i.1 + i.2)).card = 1
    · rw [ite_eq_left (show i ∈ table Y R from mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hg, eq⟩)]
      omega
    omega
  have c := count Y R
  change ∑ a ∈ Y, (bad Y R a).card ≤ _
  nlinarith only [lower, c, ct, size, Nat.mul_le_mul_right u small]

end
end Green27.Referee.Lift
