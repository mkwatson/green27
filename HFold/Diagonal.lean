/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Probe
public import HFold.EdgeCount

@[expose] public section

/-! In the absence of a binary rule, most pairs of neighbors are
occupied and one loop supplies a ternary rule. -/
namespace Green27.Referee
open Finset Half Cover Slots
open scoped Classical Pointwise
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I W S U T : Finset G} {m e r t : ℕ} {a b x y z : G}

omit [AddCommGroup G] in
lemma exceptional {E : Finset (G × G)} (f : G → Finset G)
    (sub : E ⊆ U ×ˢ T) (cu : ∀ y ∈ U, (f y).card ≤ t)
    (ct : ∀ z ∈ T, (f z).card ≤ t)
    (bad : ∀ y z, (y, z) ∈ E → z ∈ f y ∨ y ∈ f z) :
    E.card ≤ U.card*t + T.card*t := by
  let L := U.biUnion fun y => ({y} : Finset G) ×ˢ f y
  let R := T.biUnion fun z => f z ×ˢ ({z} : Finset G)
  have hL : L.card ≤ U.card*t :=
    card_biUnion_le_card_mul _ _ _ fun y hy => by simpa using cu y hy
  have hR : R.card ≤ T.card*t :=
    card_biUnion_le_card_mul _ _ _ fun z hz => by simpa using ct z hz
  apply le_trans _ ((card_union_le L R).trans (Nat.add_le_add hL hR))
  apply card_le_card
  rintro ⟨y, z⟩ h
  obtain ⟨hy, hz⟩ := mem_product.mp (sub h)
  rcases bad y z h with l|r
  · exact mem_union_left _ (mem_biUnion.mpr ⟨y, hy, mem_product.mpr ⟨mem_singleton_self _, l⟩⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨z, hz, mem_product.mpr ⟨r, mem_singleton_self _⟩⟩)

lemma Tests.diagonal (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (ay : a ∈ Y) (large : 2*misses m < (neighbors A P Y e a).card)
    (no : ¬Rule V Q 2 (near r) a) :
    Rule V Q 3 (near r) a ∧
    ∃ f : G → Finset G, (∀ y ∈ Y, (f y).card ≤ misses m) ∧
      ∀ y ∈ neighbors A P Y e a, ∀ z ∈ neighbors A P Y e a,
        z ∉ f y → y ∉ f z → occupied A P e (y+z) := by
  have av := H.good ay
  have far : Avoid Q (near r) V (a+a) :=
    fun y hy eq => no (pair_of_near H.zero (H.nz _ ay) hy eq)
  obtain ⟨f, cf, h⟩ := H.typical (target_pair av av) far
  have sub : neighbors A P Y e a ⊆ Y := filter_subset _ _
  have get (y) (hy : y ∈ neighbors A P Y e a) (z) (hz : z ∈ neighbors A P Y e a)
      (o : z ∉ f y) (o' : y ∉ f z) :
      occupied A P e (a+a) ∧ occupied A P e (y+z) := by
    obtain ⟨ne, typ⟩ := h y (sub hy) z (sub hz) o o'
    rcases Slots.diagonal ex (mem_filter.mp hy).2 (mem_filter.mp hz).2 ne
      (Typical.down typ H.le) with ok|⟨i, hi, j, hj, g, changed, _⟩
    · exact ok
    exact (no (pair_of_change hi hj (g.up H.pq
      (H.le.trans (by unfold near; omega))) changed)).elim
  obtain ⟨_, _, _, _, occ, _⟩ := rectangle f f (fun i hi => cf i (sub hi))
    (fun i hi => cf i (sub hi)) large large get
  exact ⟨H.loop ex ay occ (by unfold misses at large; omega), f, cf,
    fun y hy z hz o o' => (get y hy z hz o o').2⟩

lemma Tests.triple (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (ay : a ∈ Y) (large : 2*misses m < (neighbors A P Y e a).card) :
    Rule V Q 3 (near r) a := by
  by_cases h : Rule V Q 2 (near r) a
  · exact h.succ (H.good ay) (by decide)
  exact (H.diagonal ex ay large h).1

/-- The same exceptional function can be restricted to any chosen subset.
In particular one vertex with no binary rule suffices for the stronger
six-letter count. -/
lemma Tests.density (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (ay : a ∈ Y) (large : 2*misses m < (neighbors A P Y e a).card)
    (no : ¬Rule V Q 2 (near r) a) (U : Finset G) (uy : U ⊆ Y)
    (few : (U \ neighbors A P Y e a).card ≤ t) :
    (U ×ˢ U \ graph A P Y e).card ≤ U.card*(misses m+t) + U.card*(misses m+t) := by
  obtain ⟨_, f, cf, h⟩ := H.diagonal ex ay large no
  let F y := f y ∪ (U \ neighbors A P Y e a)
  have cF (y) (hy : y ∈ U) : (F y).card ≤ misses m+t :=
    (card_union_le _ _).trans (Nat.add_le_add (cf _ (uy hy)) few)
  apply exceptional F sdiff_subset cF cF
  intro y z bad
  obtain ⟨hy, hz⟩ := mem_product.mp (mem_sdiff.mp bad).1
  by_contra! avoid
  have ym : y ∈ neighbors A P Y e a := Classical.byContradiction fun n =>
    avoid.2 (mem_union_right _ (mem_sdiff.mpr ⟨hy, n⟩))
  have zm : z ∈ neighbors A P Y e a := Classical.byContradiction fun n =>
    avoid.1 (mem_union_right _ (mem_sdiff.mpr ⟨hz, n⟩))
  exact (mem_sdiff.mp bad).2 (mem_filter.mpr ⟨mem_product.mpr ⟨uy hy, uy hz⟩,
    h _ ym _ zm (fun h => avoid.1 (mem_union_left _ h)) (fun h => avoid.2 (mem_union_left _ h))⟩)

end
end Green27.Referee
