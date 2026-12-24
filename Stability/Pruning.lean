/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import SpotProgram.Statement

@[expose] public section

/-!
# Deleting points from a minimum set

## Main results

* `deletion` finds a sum with a unique surviving representation.
* `prune` gives a necessary condition for extending a partial set to a minimum set.
* `tight` finds a sum with exactly two representations, one using a prescribed point.
-/

namespace Green27.Pruning

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A P U D : Finset G} {x : G}

/-- The unordered pairs {a, b} and {c, d} agree, including multiplicities. -/
def Same (a b c d : G) := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Every representation of `u + v` in `B` agrees with the pair `u, v` up to order. -/
def Only (B : Finset G) (u v : G) :=
  ∀ i ∈ B, ∀ j ∈ B, i + j = u + v → Same u v i j

/-- Deleting a nonempty proper subset leaves a uniquely represented sum. A second representation
in the original set uses a deleted point. -/
theorem deletion (n : NoUniqueSums A) (m : A.card = minimum G)
    (da : D ⊆ A) (ne : D.Nonempty) (left : (A \ D).Nonempty) :
    ∃ x ∈ D, ∃ y ∈ A, ∃ u ∈ A \ D, ∃ v ∈ A \ D,
      x + y = u + v ∧ Only (A \ D) u v := by
  have ss : A \ D ⊂ A := by
    obtain ⟨a, ha⟩ := ne
    exact ⟨sdiff_subset, fun f => (mem_sdiff.mp (f (da ha))).2 ha⟩
  have fail : ¬ NoUniqueSums (A \ D) := by
    intro h
    obtain ⟨a, ha⟩ := left
    obtain ⟨b, hb, c, hc, _, d⟩ := h a ha a ha
    have sz : 2 ≤ (A \ D).card := by
      by_cases e : a = b
      · exact one_lt_card.mpr ⟨a, ha, c, hc, fun f => d (.inl ⟨e, f⟩)⟩
      exact one_lt_card.mpr ⟨a, ha, b, hb, e⟩
    have le : minimum G ≤ (A \ D).card := Nat.sInf_le ⟨A \ D, rfl, sz, h⟩
    exact (card_lt_card ss).not_ge (m.trans_le le)
  unfold NoUniqueSums at fail
  push Not at fail
  obtain ⟨u, hu, v, hv, h⟩ := fail
  have unique : Only (A \ D) u v :=
    fun i hi j hj eq => h i hi j hj eq.symm
  obtain ⟨x, hx, y, hy, eq, no⟩ := n _ (mem_sdiff.mp hu).1 _ (mem_sdiff.mp hv).1
  by_cases xd : x ∈ D
  · exact ⟨_, xd, _, hy, _, hu, _, hv, eq.symm, unique⟩
  by_cases yd : y ∈ D
  · exact ⟨_, yd, _, hx, _, hu, _, hv, (add_comm _ _).trans eq.symm, unique⟩
  exact (no (unique _ (mem_sdiff.mpr ⟨hx, xd⟩) _ (mem_sdiff.mpr ⟨hy, yd⟩) eq.symm)).elim

/-- A candidate for the two representations in `deletion`, using at most `slots` new points from
`U` and satisfying the constraint `compatible`. -/
def Possible (P U D : Finset G) (slots : ℕ) (compatible : Finset G → Prop) :=
  ∃ x ∈ D, ∃ y ∈ U, ∃ u ∈ U \ D, ∃ v ∈ U \ D, x + y = u + v ∧
    Only (P \ D) u v ∧
    (({y, u, v} : Finset G) \ P).card ≤ slots ∧ compatible (insert y (insert u (insert v P)))

/-- If a minimum set extends `P` inside `U`, every nonempty proper deletion from `P` passes the
test `Possible`. -/
theorem prune (n : NoUniqueSums A) (m : A.card = minimum G)
    (pa : P ⊆ A) (au : A ⊆ U) (dp : D ⊆ P) (ne : D.Nonempty)
    (left : (P \ D).Nonempty) {slots : ℕ} (room : A.card ≤ P.card + slots)
    {compatible : Finset G → Prop} (ok : ∀ B ⊆ A, compatible B) :
    Possible P U D slots compatible := by
  have p : P \ D ⊆ A \ D := sdiff_subset_sdiff pa Subset.rfl
  have a : A \ D ⊆ U \ D := sdiff_subset_sdiff au Subset.rfl
  obtain ⟨x, hx, y, hy, u, hu, v, hv, eq, h⟩ := deletion n m (dp.trans pa) ne (left.mono p)
  have ua := (mem_sdiff.mp hu).1
  have va := (mem_sdiff.mp hv).1
  have sub : ({y, u, v} : Finset G) ⊆ A :=
    insert_subset hy (insert_subset ua (singleton_subset_iff.mpr va))
  refine ⟨x, hx, y, au hy, u, a hu, v, a hv, eq, fun i hi j hj => h i (p hi) j (p hj), ?_,
    ok _ (insert_subset hy (insert_subset ua (insert_subset va pa)))⟩
  apply (card_le_card (sdiff_subset_sdiff sub (Subset.refl P))).trans
  rw [card_sdiff_of_subset pa]
  omega

/-- Each point of a minimum set occurs in a sum with exactly two unordered representations. The
other representation avoids the point. -/
theorem tight (n : NoUniqueSums A) (m : A.card = minimum G) (hx : x ∈ A) :
    ∃ y ∈ A, ∃ u ∈ A, ∃ v ∈ A, x + y = u + v ∧ x ≠ u ∧ x ≠ v ∧
      ∀ i ∈ A, ∀ j ∈ A, i + j = x + y → Same x y i j ∨ Same u v i j := by
  obtain ⟨b, hb, c, _, eq, no⟩ := n x hx x hx
  have nb : b ≠ x := by
    intro e
    subst b
    exact no (.inl ⟨rfl, add_left_cancel eq⟩)
  have left : (A \ {x}).Nonempty :=
    ⟨b, mem_sdiff.mpr ⟨hb, by simpa using nb⟩⟩
  obtain ⟨a, ha, y, hy, u, hu, v, hv, h, g⟩ := deletion n m (singleton_subset_iff.mpr hx)
    (singleton_nonempty x) left
  obtain rfl := mem_singleton.mp ha
  obtain ⟨iu, nu⟩ := mem_sdiff.mp hu
  obtain ⟨iv, nv⟩ := mem_sdiff.mp hv
  refine ⟨y, hy, u, iu, v, iv, h, fun e => nu (mem_singleton.mpr e.symm),
    fun e => nv (mem_singleton.mpr e.symm), ?_⟩
  intro i hi j hj f
  by_cases e : i = a
  · subst i
    exact .inl (.inl ⟨rfl, (add_left_cancel f).symm⟩)
  by_cases d : j = a
  · subst j
    rw [add_comm i] at f
    exact .inl (.inr ⟨rfl, (add_left_cancel f).symm⟩)
  exact .inr (g i (mem_sdiff.mpr ⟨hi, by simpa using e⟩) j
    (mem_sdiff.mpr ⟨hj, by simpa using d⟩) (f.trans h))

end Green27.Pruning
