/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.BridgeCover

@[expose] public section

/-! The cover and the product estimate use the same two alphabets. -/
namespace Green27.Referee.Positions
open Finset Half Slots Tableaux
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {X V A T P D Q : Finset G} {m r e h q : ℕ} {a b c x y z u v : G}
  {f : G → Bool → G}

def err (V : Finset G) (m : ℕ) := V.card*misses m+V.card*misses m

lemma Chart.miss (H : Chart A X V T P D Q e r f) (hx : x ∈ A)
    (four : ∀ y ∈ V, Matches V P D r m 4 (x+y)) (two : Matches V D Q (2*r+5) m 2 x) :
    (T.filter fun a => x ∉ ((nbr X D r f (f a true)+nbr X D r f (f a false)) ∪ V) +
      (outer r • signed Q)).card ≤ err V m := by
  by_cases far : Avoid Q (near r) V x
  · obtain ⟨U, L, su, sl, test⟩ := force_both H.zero H.dq four two far
    let C (y) := U ∪ L y ∪ {y}
    have sc (y) (hy : y ∈ V) : (C y).card ≤ misses m :=
      (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add su (sl y hy))) (card_singleton y).le)
    obtain ⟨F, cf, tf⟩ := H.exceptions true C sc
    obtain ⟨J, cj, tj⟩ := H.exceptions false C sc
    apply le_trans _ ((card_union_le F J).trans (Nat.add_le_add cf cj))
    apply card_le_card
    intro a ha
    obtain ⟨at', no⟩ := mem_filter.mp ha
    by_contra bad
    have l := tf _ at' (fun f => bad (mem_union_left _ f))
    have u := tj _ at' (fun g => bad (mem_union_right _ g))
    apply no
    apply add_subset_add (subset_union_left) (Subset.rfl)
    apply H.success at' hx (l _ (mem_union_right _ (mem_singleton_self _)))
    apply test _ (H.mem a (H.tx at') _) _ (H.mem a (H.tx at') _)
    · exact fun z hz => u z (mem_union_left _ (mem_union_left _ hz))
    · exact fun z hz => l z (mem_union_left _ (mem_union_left _ hz))
    · exact fun z hz eq => l z (mem_union_left _ (mem_union_right _ hz))
        (eq.up H.dq (by omega))
    exact fun z hz eq => u z (mem_union_left _ (mem_union_right _ hz))
      (eq.up H.dq (by omega))
  unfold Avoid at far
  push Not at far
  obtain ⟨i, hi, eq⟩ := far
  apply le_trans _ (Nat.zero_le _)
  apply le_of_eq
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro a ha
  exact (mem_filter.mp ha).2 (mem_add.mpr ⟨_, mem_union_right _ hi, _,
    eq.up Subset.rfl (show near r ≤ outer r by unfold near outer; omega), by abel⟩)

theorem Chart.cover (H : Chart A X V T P D Q e r f)
    (joint : ∀ x ∈ A, (∀ y ∈ V, Matches V P D r m 4 (x+y)) ∧ Matches V D Q (2*r+5) m 2 x)
    (hn : 0 < X.card) (mass : 3*X.card ≤ 4*T.card)
    (enough : A.card*(err V m)^q * (2*(Nat.log 2 (16*X.card)+1))^q < X.card^q) :
    ∃ W ⊆ V, ∃ Z ⊆ V, 0 ∈ W ∧ W ⊆ Z ∧
      W.card*Z.card ≤ (2*q+1)*(3*q+1)*(16*X.card) ∧
      A ⊆ ((W+Z) ∪ V) + (outer r • signed Q) := by
  let U (a) := nbr X D r f (f a true)
  let J (a) := nbr X D r f (f a false)
  let L (a) := if (U a).card ≤ (J a).card then U a else J a
  let R (a) := if (U a).card ≤ (J a).card then J a else U a
  apply Stars.cover V _ H.zero L R hn mass _ _ _ _ enough
  · intro a ha
    unfold L R
    split
    · exact ⟨H.positive (H.tx ha) _, by assumption⟩
    exact ⟨H.positive (H.tx ha) _, le_of_not_ge (by assumption)⟩
  · intro a _
    unfold L R
    split <;> exact ⟨H.inside _, H.inside _⟩
  · apply le_trans _ H.volume
    apply sum_le_sum
    intro a _
    change _ ≤ (U a).card*(J a).card
    unfold L R
    split
    · exact le_rfl
    exact (mul_comm _ _).le
  intro x hx
  apply le_trans _ (H.miss hx (joint x hx).1 (joint x hx).2)
  apply card_le_card
  intro a ha
  have eq : L a + R a = U a + J a := by unfold L R; split; rfl; exact add_comm _ _
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1, fun g =>
    (mem_filter.mp ha).2 (by rw [eq]; exact g)⟩

end
end Green27.Referee.Positions
