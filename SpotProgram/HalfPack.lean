/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.Bridge
public import SpotProgram.HankelBound
public import SpotProgram.Statement

/-! Sparse representatives for a sumset. All radii count signed summands. -/
@[expose] public section

namespace Green27.Half
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {B C P Q S : Finset G} {x y : G} {r s t D : ℕ}

def Cost (P : Finset G) (r : ℕ) (x : G) : Prop := x ∈ r • signed P

lemma Cost.zero (P : Finset G) (r : ℕ) : Cost P r 0 := zero_mem_nsmul (Color.signed_zero P)
lemma unit (h : x ∈ P) : Cost P 1 x := by simpa [Cost] using Color.mem_signed h
lemma Cost.up (h : Cost P r x) (hp : P ⊆ Q) (hr : r ≤ s := by omega) : Cost Q s x :=
  nsmul_subset_nsmul (Radius.signed_mono hp) (Color.signed_zero Q) hr h
lemma Cost.plus (h : Cost P r x) (g : Cost P s y) : Cost P (r+s) (x+y) := Net.add_error h g
lemma Cost.minus (h : Cost P r x) (g : Cost P s y) : Cost P (r+s) (x-y) :=
  Net.sub_error (Color.symm P) h g
lemma Cost.rev (h : Cost P r (x-y)) : Cost P r (y-x) := by
  simpa only [zero_sub, neg_sub, zero_add] using (Cost.zero P 0).minus h

def Near (B P : Finset G) (r : ℕ) (d : G) :=
  B.filter fun y => ∃ z ∈ B, z ≠ y ∧ Cost P r (y-z-d)

/-- Throw away at least half the vertices incident with a shift. -/
lemma step (B P : Finset G) (r : ℕ) (d : G) :
    ∃ S ⊆ B, 2*S.card+(Near B P r d).card ≤ 2*B.card ∧
      ∀ y ∈ B, ∃ z ∈ S, Cost (insert d P) (2*(r+1)) (y-z) := by
  let E := (r+1) • signed (insert d P)
  have h0 : 0 ∈ E := Cost.zero _ _
  have hn : -E = E := by rw [← neg_nsmul, Color.symm]
  obtain ⟨J, ha, hj⟩ := separated_net B (2 • E) (zero_mem_nsmul h0)
    (by rw [← neg_nsmul, hn])
  let S : Finset G := J.image Subtype.val
  have hs : S ⊆ B := image_subset_iff.mpr fun j _ => j.property
  let f := fun y => B.filter fun z => y-z ∈ E
  have hd : (S : Set G).PairwiseDisjoint f := by
    intro x hx y hy hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    apply disjoint_left.mpr
    intro z hz hz'
    apply hne
    apply congrArg Subtype.val
    apply ha i hi j hj
    have h := neg_mem_neg (mem_filter.mp hz').2
    rw [hn] at h
    rw [two_nsmul, show i.val-j.val = (i.val-z) + -(j.val-z) by abel]
    exact add_mem_add (mem_filter.mp hz).2 h
  refine ⟨S, hs, cluster_count f hd (fun _ _ => filter_subset _ _) (filter_subset _ _) ?_, ?_⟩
  · intro y hy
    have hyf : y ∈ f y := mem_filter.mpr ⟨hs hy, by simpa using h0⟩
    by_cases h : y ∈ Near B P r d
    · obtain ⟨z, hz, hne, he⟩ := (mem_filter.mp h).2
      have he' : y-z ∈ E := by
        simpa only [Cost, E, sub_add_cancel] using
          (he.up (subset_insert _ _) le_rfl).plus (unit (mem_insert_self d P))
      have : 1 < (f y).card := one_lt_card.mpr ⟨z, mem_filter.mpr ⟨hz, he'⟩, y, hyf, hne⟩
      omega
    · have := card_pos.mpr (show (f y).Nonempty from ⟨_, hyf⟩)
      have := card_pos.mpr (show (f y \ Near B P r d).Nonempty from ⟨y, mem_sdiff.mpr ⟨hyf, h⟩⟩)
      omega
  · intro y hy
    obtain ⟨j, hj', he⟩ := hj ⟨y, hy⟩
    refine ⟨j, mem_image_of_mem _ hj', ?_⟩
    rw [Cost, Nat.mul_comm, mul_nsmul]
    exact he

end
end Green27.Half
