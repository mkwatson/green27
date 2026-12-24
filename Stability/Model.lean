/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Stability.Fibres
import HFold.Probe
import Stability.Pairings

@[expose] public section

/-!
# Lifting a row of singleton fibres to a translated sumset

## Main results

* `anchors` chooses a related pair whose two rows have few exceptions.
* `lift` constructs a subset of `A` whose translated sumset covers most of `A`.
-/

namespace Green27.Referee.Lift

open Finset Half Cover Slots
open scoped Classical Pointwise

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B : Finset G} {m e r u : ℕ}

omit [AddCommGroup G] [DecidableEq G] in
lemma table_iff {R : G → G → Prop} {i : G × G} :
    i ∈ table Y R ↔ i ∈ Y ×ˢ Y ∧ R i.1 i.2 := mem_filter

omit [AddCommGroup G] [DecidableEq G] in
lemma bad_iff {R : G → G → Prop} {a b : G} :
    b ∈ bad Y R a ↔ b ∈ Y ∧ ¬ R a b := mem_filter

omit [AddCommGroup G] [DecidableEq G] in
/-- Choose a related pair by averaging first over `Y`, then over the neighbours of the first
point. -/
lemma anchors (ne : Y.Nonempty) {R : G → G → Prop} (small : 14 * u ≤ Y.card)
    (h : ∑ a ∈ Y, (bad Y R a).card ≤ Y.card * (7 * u)) :
    ∃ a ∈ Y, ∃ b ∈ Y, R a b ∧ (bad Y R a).card ≤ 7 * u ∧ (bad Y R b).card ≤ 14 * u := by
  obtain ⟨a, ha, la⟩ := average ne h
  let L := Y.filter (R a)
  have split : L.card + (bad Y R a).card = Y.card := card_filter_add_card_filter_not _
  have pos : 0 < L.card := by have := card_pos.mpr ne; omega
  obtain ⟨b, hb, minim⟩ := L.exists_min_image (fun x => (bad Y R x).card) (card_pos.mp pos)
  refine ⟨a, ha, b, (mem_filter.mp hb).1, (mem_filter.mp hb).2, la,
    le_of_mul_le_mul_left ?_ pos⟩
  calc
    _ = ∑ _ ∈ L, (bad Y R b).card := by simp
    _ ≤ ∑ x ∈ L, (bad Y R x).card := sum_le_sum minim
    _ ≤ ∑ x ∈ Y, (bad Y R x).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := h.trans (by
      nlinarith only [Nat.mul_le_mul_right u (show Y.card ≤ 2 * L.card by omega)])

omit [AddCommGroup G] [DecidableEq G] in
/-- Count exceptions after imposing both anchor rows and excluding the pairs specified by `f` in
either order. -/
lemma remaining {R : G → G → Prop}
    (h : ∑ a ∈ Y, (bad Y R a).card ≤ Y.card * (7 * u))
    {a b : G} (la : (bad Y R a).card ≤ 7 * u) (lb : (bad Y R b).card ≤ 14 * u)
    (f : G → Finset G) (sf : ∀ y ∈ Y, (f y).card ≤ u) :
    let L := fun y z => R y z ∧ R a y ∧ R a z ∧ R b y ∧ R b z ∧ z ∉ f y ∧ y ∉ f z
    ∑ y ∈ Y, (bad Y L y).card ≤ Y.card * (51 * u) := by
  intro L
  let T := bad Y R a ∪ bad Y R b
  let E := Y.biUnion fun y => ({y} : Finset G) ×ˢ f y
  let J := Y.biUnion fun y => f y ×ˢ ({y} : Finset G)
  have e : E.card ≤ Y.card * u :=
    card_biUnion_le_card_mul _ _ _ fun y hy => by simpa using sf y hy
  have j : J.card ≤ Y.card * u :=
    card_biUnion_le_card_mul _ _ _ fun y hy => by simpa using sf y hy
  have t : T.card ≤ 21 * u := by
    have := (card_union_le _ _).trans (Nat.add_le_add la lb)
    unfold T
    omega
  have bound : (table Y R).card ≤ (table Y L).card +
      ((T.card * Y.card + Y.card * T.card) + (Y.card * u + Y.card * u)) := by
    have sub : table Y R ⊆ table Y L ∪ (((T ×ˢ Y) ∪ (Y ×ˢ T)) ∪ (E ∪ J)) := by
      rintro ⟨y, z⟩ hz
      obtain ⟨pair, v⟩ := mem_filter.mp hz
      obtain ⟨iy, iz⟩ := mem_product.mp pair
      by_cases o : (y, z) ∈ ((T ×ˢ Y) ∪ (Y ×ˢ T)) ∪ (E ∪ J)
      · exact mem_union_right _ o
      have yT : y ∉ T := fun g => o (mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨g, iz⟩)))
      have zT : z ∉ T := fun g => o (mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨iy, g⟩)))
      refine mem_union_left _ (table_iff.mpr ⟨pair, v, ?_, ?_, ?_, ?_, ?_, ?_⟩)
      · exact Classical.byContradiction fun g => yT (mem_union_left _ (mem_filter.mpr ⟨iy, g⟩))
      · exact Classical.byContradiction fun g => zT (mem_union_left _ (mem_filter.mpr ⟨iz, g⟩))
      · exact Classical.byContradiction fun g => yT (mem_union_right _ (mem_filter.mpr ⟨iy, g⟩))
      · exact Classical.byContradiction fun g => zT (mem_union_right _ (mem_filter.mpr ⟨iz, g⟩))
      · exact fun g => o (mem_union_right _ (mem_union_left _ (mem_biUnion.mpr
          ⟨_, iy, mem_product.mpr ⟨mem_singleton_self _, g⟩⟩)))
      exact fun g => o (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
        ⟨_, iz, mem_product.mpr ⟨g, mem_singleton_self _⟩⟩)))
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    refine Nat.add_le_add le_rfl ?_
    apply (card_union_le _ _).trans
    exact Nat.add_le_add ((card_union_le _ _).trans (by rw [card_product, card_product]))
      ((card_union_le _ _).trans (Nat.add_le_add e j))
  nlinarith only [count Y R, count Y L, bound, h, Nat.mul_le_mul_right Y.card t]

/-- The translate of `C + C` by `t`. -/
def square (C : Finset G) (t : G) := (C + C).image (fun x => x + t)

/-- There are at most as many sums as unordered pairs, including doubles. -/
lemma triangular {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    2 * (A + A).card ≤ A.card * (A.card + 1) := by
  let total : Sym2 G → G := Sym2.lift ⟨fun u v => u + v, add_comm⟩
  have cover : A + A ⊆ A.sym2.image total := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    exact mem_image.mpr ⟨s(u, v), mk_mem_sym2_iff.mpr ⟨hu, hv⟩, rfl⟩
  calc
    2 * (A + A).card ≤ 2 * A.sym2.card :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_image_le)
    _ = 2 * (A.card + 1).choose 2 := by rw [card_sym2]
    _ ≤ A.card * (A.card + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (A.card + 1)]
      exact Nat.mul_div_le _ _

private lemma lift_row {F : G → G} (hF : Selects A P e F) (a : G) :
    ∃ f : G → G, ((Y.filter (Clean A V P Q e r a)).image fun y => F (a + y)) ⊆ Y.image f ∧
      ∀ y, Cost P e (f y - (a + y)) := by
  let R := Clean A V P Q e r
  let f (y : G) := if R a y then F (a + y) else a + y
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, gy, rfl⟩ := mem_image.mp hx
    obtain ⟨hy, ry⟩ := mem_filter.mp gy
    exact mem_image.mpr ⟨y, hy, by unfold f; rw [ite_eq_left ry]⟩
  intro y
  unfold f
  split
  · rename_i ry
    have pos : 0 < (fibre A P e (a + y)).card := by rw [ry.2]; decide
    exact (mem_filter.mp ((hF _).2 (card_pos.mp pos))).2
  rw [sub_self]
  exact Cost.zero _ _

/-- Lift one row of clean pairs to a subset `C` of `A`. The pairing identities give a single
translate of `C + C` with large intersection with `A`. -/
lemma lift (H : Tests A V Y P D Q B e r m) (ne : A.Nonempty) (yn : Y.Nonempty)
    (nus : NoUniqueSums A) (cv : Covers A (V + V) P e)
    (size : 2 * A.card ≤ (Y.card + u) ^ 2) (small : 14 * u ≤ Y.card)
    (deg : ∀ a ∈ Y, Y.card ≤ (neighbors A P Y e a).card + u)
    (w : width m ≤ u) (miss : misses m ≤ u) :
    ∃ C ⊆ A, ∃ a ∈ Y, ∃ t : G, C.card ≤ Y.card ∧
      (∃ f : G → G, C ⊆ Y.image f ∧ ∀ y, Cost P e (f y - (a + y))) ∧
      Y.card ^ 2 ≤ 2 * (A ∩ square C t).card + Y.card * (102 * u) := by
  obtain ⟨F, hF⟩ := select ne P e
  let R := Clean A V P Q e r
  have h := almost_clean H size (by omega) deg w
  obtain ⟨a, ha, b, hb, ab, la, lb⟩ := anchors yn small h
  obtain ⟨f, sf, g⟩ := H.typical (target_pair (H.good ha) (H.good hb))
    (H.unique_far ha hb ab.1)
  let L := fun y z => R y z ∧ R a y ∧ R a z ∧ R b y ∧ R b z ∧ z ∉ f y ∧ y ∉ f z
  have low : ∑ y ∈ Y, (bad Y L y).card ≤ Y.card * (51 * u) :=
    remaining h la lb f (fun y hy => (sf y hy).trans miss)
  obtain ⟨c, hc, sc⟩ := average yn low
  -- The row indexed by c fixes the same translation for all remaining pairs.
  let t := F (b + c) - F (a + c) - F (a + b)
  let C := (Y.filter (R a)).image fun y => F (a + y)
  have mem {y} (hy : y ∈ Y) (r : R a y) : F (a + y) ∈ C :=
    mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, r⟩, rfl⟩
  refine ⟨C, ?_, a, ha, t, card_image_le.trans (card_filter_le _ _), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact (hF _).1
  · exact lift_row hF a
  let T := table Y L \ (Y ×ˢ bad Y L c)
  have step (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) (l : L y z) :
      F (y + z) + F (a + b) = F (a + y) + F (b + z) ∧
      F (a + y) + F (b + z) = F (b + y) + F (a + z) := by
    obtain ⟨yz, ay, az, by', bz, o, o'⟩ := l
    obtain ⟨neq, typ⟩ := g y hy z hz o o'
    exact pairings H nus cv hF ab ay az by' bz yz neq typ
  have inside (i) (hi : i ∈ T) : i.1 ∈ Y ∧ i.2 ∈ Y ∧ Unique V Q r i.1 i.2 := by
    obtain ⟨hp, hl⟩ := table_iff.mp (mem_sdiff.mp hi).1
    exact ⟨(mem_product.mp hp).1, (mem_product.mp hp).2, hl.1.1⟩
  have pay : T.card ≤ 2 * (A ∩ square C t).card := by
    have sub (i) (hi : i ∈ T) : fibre A P e (i.1 + i.2) ⊆ A ∩ square C t := by
      obtain ⟨hy, hz, _⟩ := inside i hi
      have l : L i.1 i.2 := (table_iff.mp (mem_sdiff.mp hi).1).2
      have l' : L c i.2 := Classical.byContradiction fun no =>
        (mem_sdiff.mp hi).2 (mem_product.mpr ⟨hy, bad_iff.mpr ⟨hz, no⟩⟩)
      rw [singleton hF l.1.2, singleton_subset_iff]
      refine mem_inter.mpr ⟨(hF _).1, mem_image.mpr
        ⟨_, add_mem_add (mem hy l.2.1) (mem hz l.2.2.1), ?_⟩⟩
      unfold t
      calc
        _ = F (a + i.1) + (F (b + c) + F (a + i.2) - F (a + c)) - F (a + b) := by abel
        _ = _ := by rw [← (step _ hc _ hz l').2, add_sub_cancel_left,
          ← (step _ hy _ hz l).1, add_sub_cancel_right]
    apply le_trans _ (incidence H T inside sub)
    calc
      _ = ∑ _ ∈ T, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => le_of_eq
        (show L i.1 i.2 from (table_iff.mp (mem_sdiff.mp hi).1).2).1.2.symm
  have gone : (table Y L).card ≤ T.card + Y.card * (bad Y L c).card := by
    rw [← card_product]
    exact card_le_card_sdiff_add_card
  nlinarith only [count Y L, low, pay, gone, Nat.mul_le_mul_left Y.card sc]

end
end Green27.Referee.Lift
