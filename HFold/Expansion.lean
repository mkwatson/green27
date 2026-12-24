/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Sparse
public import HFold.Diagonal

@[expose] public section

/-! If even one letter needs a longer rule, expand the whole alphabet.
The set of additional letters is bounded by counting the missing neighbors
of that one letter. -/
namespace Green27.Referee
open Finset Half Cover Slots
open scoped Classical Pointwise
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I W S U T : Finset G} {m e r t k : ℕ} {a b x y z l : G}

def extra (V Q I : Finset G) (r : ℕ) := I.filter (Hard V Q I r)
def extended (V Q I : Finset G) (r : ℕ) := (V \ I) ∪ extra V Q I r

lemma Tests.unfold_all (H : Tests A V Y P D Q B e r m) (sub : I ⊆ Y) :
    Covers V ((extended V Q I r)+(extended V Q I r)) Q (nextRad r) := by
  have zz : 0 ∈ extended V Q I r :=
    mem_union_left _ (mem_sdiff.mpr ⟨H.zero, fun h => H.nz _ (sub h) rfl⟩)
  intro z hz
  by_cases he : z ∈ extended V Q I r
  · exact ⟨_, add_mem_add he zz, by simp [Cost.zero]⟩
  have zi : z ∈ I := Classical.byContradiction fun n =>
    he (mem_union_left _ (mem_sdiff.mpr ⟨hz, n⟩))
  have h : ¬Hard V Q I r z := fun hz => he (mem_union_right _ (mem_filter.mpr ⟨zi, hz⟩))
  unfold Hard at h
  push Not at h
  obtain ⟨i, hi, j, hj, f⟩ := h
  exact ⟨_, add_mem_add (mem_union_left _ hi) (mem_union_left _ hj), f⟩

lemma Tests.need (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (ay : a ∈ Y) (sub : I ⊆ Y) (thin : ∀ i ∈ I, (neighbors A P I e i).card ≤ t)
    (big : budget m t < (neighbors A P I e a).card)
    (bad : ¬Rule (V \ I) B 2 (outer r) a) :
    (∃ l ∈ I, Cost Q (near r) (a+a-l)) ∧
    (extra V Q I r).card ≤ budget m t + (I \ neighbors A P I e a).card := by
  have zz : 0 ∈ V \ I := mem_sdiff.mpr ⟨H.zero, fun h => H.nz _ (sub h) rfl⟩
  constructor
  · have n : ¬Avoid Q (near r) V (a+a) := fun avoid => bad
      (H.sparse ex ay sub thin (filter_subset _ _) big (fun _ h => (mem_filter.mp h).2)
        (fun _ _ => .inr avoid))
    unfold Avoid at n
    push Not at n
    obtain ⟨l, lv, f⟩ := n
    exact ⟨l, Classical.byContradiction (fun no => bad (pair_of_near zz (H.nz _ ay)
      (mem_sdiff.mpr ⟨lv, no⟩) (f.up H.qb (by unfold near outer; omega)))), f⟩
  let S := extra V Q I r ∩ neighbors A P I e a
  have size : S.card ≤ budget m t := le_of_not_gt fun hi =>
    bad (H.sparse ex ay sub thin (inter_subset_left.trans (filter_subset _ _)) hi
      (fun _ h => (mem_filter.mp (mem_inter.mp h).2).2)
      (fun _ h => .inl (mem_filter.mp (mem_inter.mp h).1).2))
  have c : extra V Q I r ⊆ S ∪ (I \ neighbors A P I e a) := by
    intro z hz
    by_cases h : z ∈ neighbors A P I e a
    · exact mem_union_left _ (mem_inter.mpr ⟨hz, h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hz).1, h⟩)
  exact (card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add_right size _))

lemma Tests.longer (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (sub : I ⊆ Y) (li : l ∈ I) (f : Cost Q (near r) (a+a-l))
    (large : 2*misses m < (neighbors A P Y e l).card)
    (U : Finset G) (uy : U ⊆ Y) (few : (U \ neighbors A P Y e l).card ≤ t) :
    Rule (extended V Q I r) B 4 (outer r) a ∨
    (Rule (extended V Q I r) B 6 (outer r) a ∧
      (U ×ˢ U \ graph A P Y e).card ≤ U.card*(misses m+t) + U.card*(misses m+t)) := by
  have le : near r ≤ nextRad r := by unfold nextRad; omega
  have iso := (H.iso l (sub li)).down H.qb
    (show nextRad r + nextRad r ≤ outer r by unfold nextRad near outer; omega)
  have cv := H.unfold_all sub
  by_cases b : Rule V Q 2 (near r) l
  · have e4 : Rule (extended V Q I r) Q (2*2) ((2+1+2)*nextRad r) a :=
      Mixed.expand_double (k := 2) (by decide) cv (f.up Subset.rfl le) iso (b.raise Subset.rfl le)
    exact .inl (e4.raise H.qb (by unfold nextRad near outer; omega))
  have h3 := H.triple ex (sub li) large
  have e6 : Rule (extended V Q I r) Q (2*3) ((3+1+3)*nextRad r) a :=
    Mixed.expand_double (k := 3) (by decide) cv (f.up Subset.rfl le) iso (h3.raise Subset.rfl le)
  exact .inr ⟨e6.raise H.qb (by unfold nextRad near outer; omega),
    H.density ex (sub li) large b U uy few⟩

lemma Tests.double_inj (H : Tests A V Y P D Q B e r m) (ya : a ∈ Y) (yb : b ∈ Y)
    (far : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ¬Cost B (outer r) (2 • (u-v)))
    (ea : Cost Q (near r) (a+a-l)) (eb : Cost Q (near r) (b+b-l)) : a=b := by
  by_contra ne
  apply far _ ya _ yb ne
  rw [two_nsmul]
  convert (ea.minus eb).up H.qb (show near r+near r ≤ outer r by unfold near outer; omega) using 1
  abel

end
end Green27.Referee
