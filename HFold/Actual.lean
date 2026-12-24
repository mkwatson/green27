/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Diagonal

@[expose] public section

/-! Each test output must be an occupied name at the original radius.
The second projection excludes the test name in both positions. -/
namespace Green27.Referee
open Finset Half Cover Slots Tableaux
open scoped Classical Pointwise
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I J W S U T : Finset G} {m e r t k : ℕ} {a b x y z : G}

def Rows (A V P : Finset G) (e r : ℕ) :=
  ∀ x ∈ A, ∀ t, occupied A P e t →
    ∃ u ∈ V, ∃ v ∈ V, u ≠ t ∧ v ≠ t ∧ Cost P r (x+t-(u+v)) ∧
      occupied A P e u ∧ occupied A P e v

lemma rows [Finite G] (nus : NoUniqueSums A) (h : Covers A V P e) (hk : 0 < k)
    (le : Net.reach A.card * e ≤ r)
    (small : ((k+k) • ((2*A.card+1) • (e • signed P))).card <
      Relative.lower (Nat.card G).minFac k) :
    Rows A V P e r := by
  let E := e • signed P
  have h0 : 0 ∈ E := Cost.zero _ _
  have hn : -E = E := by unfold E; rw [← neg_nsmul, Color.symm]
  let S := V.filter (occupied A P e)
  have hs (a) (ha : a ∈ A) : ∃ b ∈ S, a-b ∈ E := by
    obtain ⟨b, hb, f⟩ := h _ ha
    exact ⟨b, mem_filter.mpr ⟨hb, _, mem_filter.mpr ⟨ha, f⟩⟩, f⟩
  intro x hx t ht
  obtain ⟨l, hl, st⟩ := Net.closed h0 hx
  have ex : HasExit A (Net.ball A E x l) (Net.ball A E t 1) := by
    by_contra no
    have ne : (Net.ball A E t 1).Nonempty := by
      obtain ⟨a, ha⟩ := ht
      exact ⟨a, mem_filter.mpr ⟨(mem_filter.mp ha).1,
          by rw [one_nsmul]; exact (mem_filter.mp ha).2⟩⟩
    have cv (y : G) (j : ℕ) (hj : j ≤ 2*A.card+1) :
        Net.ball A E y j ⊆ {y}+((2*A.card+1) • E) :=
      fun a ha => mem_add.mpr ⟨_, mem_singleton_self _, _,
        (mem_filter.mp (Net.enlarge h0 hj ha)).2, by abel⟩
    apply small.not_ge (Relative.rectangle hk (zero_mem_nsmul h0)
      ⟨_, Net.center h0 hx _⟩ ne (cv x l (by omega)) (cv t 1 (by omega)) ?_)
    intro u hu v hv
    obtain ⟨a, ha, b, hb, eq, diff⟩ := nus _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1
    have ins := Classical.byContradiction fun hn => no ⟨u, hu, v, hv, a, ha, b, hb, eq, hn⟩
    rcases ins with ⟨aa, bb⟩|⟨aa, bb⟩
    · exact ⟨a, aa, b, bb, eq, fun h' => diff (.inl ⟨h', add_left_cancel (by rwa [← h'] at eq)⟩)⟩
    have eq' := eq.trans (add_comm _ _)
    exact ⟨b, aa, a, bb, eq', fun h' => diff (.inr ⟨h', add_left_cancel (by rwa [← h'] at eq')⟩)⟩
  obtain ⟨u, hu, v, hv, nu, nv, f⟩ := Net.row h0 hn hs hl st ex
  have g : Cost P (Net.reach A.card * e) (x+t-(u+v)) := by
    unfold Cost; rw [mul_comm, mul_nsmul]; exact f
  exact ⟨u, (mem_filter.mp hu).1, v, (mem_filter.mp hv).1, nu, nv, g.up Subset.rfl le,
    (mem_filter.mp hu).2, (mem_filter.mp hv).2⟩

lemma actual (row : Rows A (V+V) P e r) (hx : x ∈ A)
    (occ : occupied A P e (y+z)) (ne : y ≠ z) (typ : Slots.Typical V P r x y z) :
    ∃ i ∈ V, ∃ j ∈ V, Cost P r (x-(i+j)) ∧ occupied A P e (y+i) ∧ occupied A P e (z+j) := by
  obtain ⟨u, hu, v, hv, nu, nv, eq, ou, ov⟩ := row _ hx _ occ
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_add.mp hu
  obtain ⟨k, hk, l, hl, rfl⟩ := mem_add.mp hv
  exact crossed typ ne hi hj hk hl (by rwa [add_assoc x y z]) ou ov nu nv

/-- For a fixed x, trim only test endpoints adjacent to a possible forbidden
partner. This avoids any assumption on the degrees of exceptional letters. -/
lemma Tests.trim (H : Tests A V Y P D Q B e r m) (row : Rows A (V+V) P e r)
    (hx : x ∈ A) (far : Avoid B (outer r) V x)
    (sub : I ⊆ Y) (subj : J ⊆ Y) (uy : U ⊆ Y) (ty : T ⊆ Y)
    (hu : ∀ i ∈ I, (neighbors A P U e i).card ≤ t)
    (ht : ∀ i ∈ J, (neighbors A P T e i).card ≤ t)
    {L : Finset (G × G)} (ss : L ⊆ U ×ˢ T) (adj : ∀ y z, (y, z) ∈ L → occupied A P e (y+z))
    (big : U.card*(misses m+(2*m+1)*t)+T.card*(misses m+(2*m+1)*t) < L.card) :
    ∃ i ∈ V \ I, ∃ j ∈ V \ J, Cost B (outer r) (x-(i+j)) := by
  have hxt : x ∈ targets A V := mem_union_left _ hx
  obtain ⟨f, sz, h⟩ := H.typical hxt (fun i hi eq =>
    far i hi (eq.up H.qb (by unfold near outer; omega)))
  obtain ⟨F, _, cf, list⟩ := H.list hxt (fun eq => far _ H.zero (by rwa [sub_zero]))
  let M (C S : Finset G) := (F ∩ C).biUnion (neighbors A P S e)
  have small (C S) (hs : ∀ i ∈ C, (neighbors A P S e i).card ≤ t) :
      (M C S).card ≤ (2*m+1)*t :=
    (card_biUnion_le_card_mul _ _ _ (fun i hi => hs _ (mem_inter.mp hi).2)).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans cf))
  let Z := U.biUnion (fun y => ({y} : Finset G) ×ˢ (f y ∪ M J T))
  let Z' := T.biUnion (fun z => (f z ∪ M I U) ×ˢ ({z} : Finset G))
  have bound (C S) (hs : ∀ i ∈ C, (neighbors A P S e i).card ≤ t)
      (x) (hy : x ∈ Y) : (f x ∪ M C S).card ≤ misses m + (2*m+1)*t :=
    (card_union_le _ _).trans (Nat.add_le_add (sz _ hy) (small C S hs))
  have c : (Z ∪ Z').card < L.card := lt_of_le_of_lt ((card_union_le _ _).trans
    (Nat.add_le_add (card_biUnion_le_card_mul _ _ _ (fun y hy =>
        by simpa only [card_product, card_singleton, one_mul] using bound J T ht y (uy hy)))
      (card_biUnion_le_card_mul _ _ _ (fun z hz =>
          by simpa only [card_product, card_singleton, mul_one] using bound I U hu z (ty hz))))) big
  obtain ⟨⟨y, z⟩, g, o⟩ := exists_mem_notMem_of_card_lt_card c
  obtain ⟨hy, hz⟩ := mem_product.mp (ss g)
  have avoid : z ∉ f y ∪ M J T := fun h => o (mem_union_left _
    (mem_biUnion.mpr ⟨y, hy, mem_product.mpr ⟨mem_singleton_self _, h⟩⟩))
  have avoid' : y ∉ f z ∪ M I U := fun h => o (mem_union_right _
    (mem_biUnion.mpr ⟨z, hz, mem_product.mpr ⟨h, mem_singleton_self _⟩⟩))
  obtain ⟨ne, typ⟩ := h y (uy hy) z (ty hz) (fun h => avoid (mem_union_left _ h))
    (fun h => avoid' (mem_union_left _ h))
  obtain ⟨i, hi, j, hj, eq, oi, oj⟩ := actual row hx (adj _ _ g) ne typ
  have b := eq.up H.pq (show r ≤ nextRad r by unfold nextRad; omega)
  have ni : i ∉ I := fun ii => avoid' (mem_union_right _ (mem_biUnion.mpr
    ⟨i, mem_inter.mpr ⟨list _ (sub ii) _ hj b, ii⟩, mem_filter.mpr ⟨hy, by rwa [add_comm]⟩⟩))
  have nj : j ∉ J := fun ji => avoid (mem_union_right _ (mem_biUnion.mpr
    ⟨j, mem_inter.mpr ⟨list _ (subj ji) _ hi (by rwa [add_comm j i]), ji⟩,
      mem_filter.mpr ⟨hz, by rwa [add_comm]⟩⟩))
  exact ⟨i, mem_sdiff.mpr ⟨hi, ni⟩, j, mem_sdiff.mpr ⟨hj, nj⟩,
    eq.up H.pb (by unfold outer; omega)⟩

end
end Green27.Referee
