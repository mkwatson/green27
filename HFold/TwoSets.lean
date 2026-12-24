/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Stages

@[expose] public section

/-! Reducing the number of letters in a square cover. The alternative
at small cardinality is a cover by at most b names, ready for compression. -/
namespace Green27.Referee
open Finset Half Slots Tableaux Cover Positions
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A Z W S T P Q U X V : Finset G} {m r e q n j c d b k : ℕ}

lemma replace_names (cv : Covers A (U ∪ V) P e) :
    ∃ S ⊆ A, S.card ≤ V.card ∧ Covers A (U ∪ S) P (e+e) := by
  let L := V.filter (occupied A P e)
  have chooseRep (v) (hv : v ∈ L) : ∃ x ∈ A, Cost P e (x-v) := by
    obtain ⟨x, hx⟩ := (mem_filter.mp hv).2
    exact ⟨x, mem_filter.mp hx⟩
  choose! f fa ff using chooseRep
  refine ⟨L.image f, image_subset_iff.mpr fa, card_image_le.trans (card_filter_le _ _), ?_⟩
  intro a ha
  obtain ⟨x, hx, g⟩ := cv _ ha
  rcases mem_union.mp hx with h|h
  · exact ⟨_, mem_union_left _ h, g.up Subset.rfl⟩
  have xl : x ∈ L := mem_filter.mpr ⟨h, a, mem_filter.mpr ⟨ha, g⟩⟩
  exact ⟨_, mem_union_right _ (mem_image_of_mem f xl), by simpa using g.minus (ff _ xl)⟩

lemma pair_of_cover (cv : Covers A (V+V) P e) :
    ∃ f : G → Bool → G, (∀ a ∈ A, ∀ i, f a i ∈ V) ∧
      ∀ a ∈ A, Cost P e (a-(f a true + f a false)) := by
  have h (a) (ha : a ∈ A) : ∃ u ∈ V, ∃ v ∈ V, Cost P e (a-(u+v)) := by
    obtain ⟨x, hx, g⟩ := cv _ ha
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    exact ⟨u, hu, v, hv, g⟩
  choose! u hu v hv g using h
  exact ⟨fun a i => if i then u a else v a, fun a ha i => by
    cases i; exact hv _ ha; exact hu _ ha, g⟩

def Hit (A S V P : Finset G) (e j c q b : ℕ) :=
  ∃ X Q : Finset G, ∃ r : ℕ, Stage S P e A.card (10*(q*(4*c))) j X Q r ∧
    Covers A X Q r ∧
    (X.card ≤ b ∨ ∃ B : Finset G, Q ⊆ B ∧ B.card ≤ Q.card+10*(q*(4*c)) ∧
      ∃ W ⊆ V, ∃ Z ⊆ V, 0 ∈ W ∧ W ⊆ Z ∧
      W.card*Z.card ≤ 13*19*(16*X.card) ∧
      Covers A ((W+Z) ∪ V) B (outer (level A.card r)))

lemma asCover (h : A ⊆ V + (r • signed P)) : Covers A V P r := by
  intro x hx
  obtain ⟨a, ha, u, hu, eq⟩ := mem_add.mp (h hx)
  exact ⟨a, ha, by rw [← eq, add_sub_cancel_left]; exact hu⟩

set_option maxRecDepth 8192 in
theorem two_sets [Finite G] (nus : NoUniqueSums A) (sa : S ⊆ A)
    (cv : Covers A S P e) (seed : Covers A (V+V) P e) (z : 0 ∈ V)
    (hc : V.card ≤ c*d) (pc : 0 < c) (pd : 0 < d)
    (h4 : (A + V - 4 • V).card*d^5 < 4^q) (h2 : (A - 4 • V).card*d^5 < 4^q)
    (shrink : 7^j*S.card ≤ 8^j*b) (hk : 0 < k)
    (safe : ∀ Q : Finset G, Q.card ≤ P.card+j*(10*(q*(4*c))) → ∀ r, r+1 ≤ rate A.card^j*(e+1) →
      Safe A Q r k)
    (enough : ∀ t : ℕ, b < t → t ≤ S.card →
      A.card*(err V (5*d^5))^6 * (2*(Nat.log 2 (16*t)+1))^6 < t^6) :
    Hit A S V P e j c q b := by
  apply iterate A ∅ S P e (10*(q*(4*c))) j b (by simpa using cv) shrink
  · intro X Q r st f sz
    exact ⟨X, Q, r, st, by simpa using f, .inl sz⟩
  intro X Q r st f sz
  have cf : Covers A X Q r := by simpa using f
  have xa := st.1.trans sa
  obtain ⟨D, B, qd, db, cb, match4⟩ := joint V A Q (level A.card r) z hc pc pd h4 h2
  rcases pack_or_isolate X B (outer (level A.card r)) with ⟨T, tx, mass, iso⟩|⟨T, tx, cut, small⟩
  · left
    have le := st.2.2.1
    obtain ⟨g, mem, ass⟩ := pair_of_cover seed
    have row := rows nus cf hk (Nat.le_sub_of_add_le (levels A.card r).1)
      (safe _ st.2.2.2.1 _ st.2.2.2.2)
    have chart : Chart A X V T Q D B r (level A.card r) g :=
      ⟨z, tx, xa, qd, db, (levels _ _).2.1, row, iso, fun a ha => mem a (xa ha),
        fun a ha => (ass a (xa ha)).up st.2.1 le⟩
    obtain ⟨W, wv, Z, zv, z', wz, mul, cover⟩ := chart.cover match4 (Nat.zero_lt_of_lt sz)
      mass (enough X.card sz (card_le_card st.1))
    exact ⟨X, Q, r, st, cf, .inr ⟨B, qd.trans db, cb, W, wv, Z, zv, z', wz, mul, asCover cover⟩⟩
  right
  refine ⟨T, tx, B, qd.trans db, cb, cut, combine f (qd.trans db) ?_⟩
  simpa using small

end
end Green27.Referee
