/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Cut

@[expose] public section

/-! Counting the two directions of the cut and the internal edges separately.
The bounds retain every missing incidence as an explicit error. -/
namespace Green27.Referee
open Finset Half Cover Slots
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I N T W S U : Finset G} {m e r t k : ℕ} {a b x y z l : G}

lemma Cut.charge4 (C : Cut A V Y P Q I N e r m) {b : ℕ} (h : b ≤ I.card) :
    N.card*(N.card+b) ≤ (graph A P Y e).card := by
  have c := card_le_card (union_subset C.side C.inside)
  rw [card_union_of_disjoint C.dis.symm] at c
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (le_trans (Nat.add_le_add_left h _) c)).trans (graph_lower C.lo)

lemma Cut.charge6 (C : Cut A V Y P Q I N e r m)
    (dense : (N ×ˢ N \ graph A P Y e).card ≤ N.card*t + N.card*t)
    {b : ℕ} (h : b ≤ I.card) :
    N.card^2 + 2*N.card*b ≤ (graph A P Y e).card +
      (N.card*t+N.card*t)+2*(I.card*threshold m) := by
  let D := (N ×ˢ N) ∩ graph A P Y e
  let L := cross A P I N e
  let R := cross A P N I e
  have ds : D ⊆ graph A P Y e := inter_subset_right
  have cross_sub {U W : Finset G} (u : U ⊆ Y) (w : W ⊆ Y) :
      cross A P U W e ⊆ graph A P Y e := by
    intro p hp
    exact mem_filter.mpr ⟨product_subset_product u w (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have bound := card_le_card (union_subset (union_subset ds (cross_sub C.inside C.side))
    (cross_sub C.side C.inside))
  have dl : Disjoint D L := by
    apply disjoint_left.mpr
    intro p hd hl
    exact disjoint_left.mp C.dis (mem_product.mp (mem_filter.mp hl).1).1
      (mem_product.mp (mem_inter.mp hd).1).1
  have dr : Disjoint (D ∪ L) R := by
    apply disjoint_left.mpr
    intro p hp hr
    apply disjoint_left.mp C.dis (mem_product.mp (mem_filter.mp hr).1).2
    rcases mem_union.mp hp with d|l
    · exact (mem_product.mp (mem_inter.mp d).1).2
    exact (mem_product.mp (mem_filter.mp l).1).2
  change ((D ∪ L) ∪ R).card ≤ _ at bound
  rw [card_union_of_disjoint dr, card_union_of_disjoint dl] at bound
  have dn : N.card^2 ≤ D.card+(N.card*t+N.card*t) := by
    have dd : N ×ˢ N ⊆ D ∪ ((N ×ˢ N) \ graph A P Y e) := by
      intro p hp
      by_cases f : p ∈ graph A P Y e
      · exact mem_union_left _ (mem_inter.mpr ⟨hp, f⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hp, f⟩)
    rw [sq, ← card_product]
    exact (card_le_card dd).trans ((card_union_le _ _).trans (Nat.add_le_add_left dense _))
  have f := gap_bound C.few
  have l := gap_count A P I N e
  have g := gap_count A P N I e
  rw [gap_symm A P N I, mul_comm N.card] at g
  have bc := Nat.mul_le_mul_right N.card h
  change L.card + _ = _ at l
  change R.card + _ = _ at g
  rw [mul_assoc 2, mul_comm N.card b]
  omega

lemma Cut.size (C : Cut A V Y P Q I N e r m) :
    (V \ I).card ≤ N.card + width m + (V \ Y).card := by
  have sub : V \ I ⊆ N ∪ (Y \ (N ∪ I)) ∪ (V \ Y) := by
    intro z hz
    simp only [mem_sdiff, mem_union] at *
    tauto
  apply le_trans (card_le_card sub)
  exact (card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_left C.lost _)) _)

def heavy (A V P B I N : Finset G) (e r k : ℕ) :=
  (core A P I N e k).filter fun a => ¬Rule (V \ I) B 2 (outer r) a

lemma Cut.enough (_C : Cut A V Y P Q I N e r m) (hi : budget m (threshold m)+k < I.card)
    (ha : a ∈ core A P I N e k) : budget m (threshold m) < (neighbors A P I e a).card := by
  have f := (mem_filter.mp ha).2
  rw [card_sdiff_of_subset (show neighbors A P I e a ⊆ I from filter_subset _ _)] at f
  omega

/-- All expensive letters have distinct images in I. If a sextuple is
needed, a single such image witnesses the stronger density bound. -/
lemma Tests.heavy (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (C : Cut A V Y P Q I N e r m) (hi : budget m (threshold m)+k < I.card)
    (far : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ¬Cost B (outer r) (2 • (u-v))) :
    let E := heavy A V P B I N e r k
    E.card ≤ I.card ∧ E.card ≤ N.card ∧
    (E.Nonempty → (extra V Q I r).card ≤ budget m (threshold m) + k) ∧
    ((∀ a ∈ E, Rule (extended V Q I r) B 4 (outer r) a) ∨
      (N.card^2 + 2*N.card*E.card ≤ (graph A P Y e).card +
       (N.card*(misses m+threshold m) + N.card*(misses m+threshold m)) +
        2*(I.card*threshold m) ∧
       ∀ a ∈ E, Rule (extended V Q I r) B 6 (outer r) a)) := by
  intro E
  have en : E ⊆ N := (filter_subset _ _).trans (filter_subset _ _)
  have need (a) (ha : a ∈ E) := H.need ex (C.side (en ha)) C.inside C.thin
    (C.enough hi (mem_filter.mp ha).1) (mem_filter.mp ha).2
  choose! l lmem leq using fun a ha => (need a ha).1
  have inj : Set.InjOn l E := fun a ha b hb eq => H.double_inj (C.side (en ha))
    (C.side (en hb)) far (leq a ha) (by rw [eq]; exact leq b hb)
  have ce : E.card ≤ I.card := card_le_card_of_injOn l lmem inj
  refine ⟨ce, card_le_card en, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    exact (need a ha).2.trans (Nat.add_le_add_left (mem_filter.mp (mem_filter.mp ha).1).2 _)
  have either (a) (ha : a ∈ E) := H.longer ex C.inside (lmem a ha) (leq a ha)
    (lt_of_lt_of_le C.large (C.lo _ (C.inside (lmem a ha)))) N C.side
    (show (N \ neighbors A P Y e (l a)).card ≤ threshold m from
      (card_le_card (sdiff_subset_sdiff (Subset.refl N)
        (filter_subset_filter _ C.side))).trans (C.few _ (lmem _ ha)))
  by_cases all : ∀ a ∈ E, Rule (extended V Q I r) B 4 (outer r) a
  · exact .inl all
  push Not at all
  obtain ⟨a, ha, no⟩ := all
  right
  refine ⟨C.charge6 ((either a ha).resolve_left no).2 ce, fun x hx => ?_⟩
  rcases either x hx with h|h
  · have w : x ∈ extended V Q I r := mem_union_left _
      (mem_sdiff.mpr ⟨H.good (C.side (en hx)), disjoint_right.mp C.dis (en hx)⟩)
    exact (h.succ w (by decide)).succ w (by decide)
  exact h.1

end
end Green27.Referee
