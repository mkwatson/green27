/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Singles

@[expose] public section

/-! A round of packing and absorption, with explicit factors. The error
used for the last projection stays at its input value throughout a round. -/
namespace Green27.Referee
open Finset Half Slots Tableaux Cover
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A Z W S T P Q U : Finset G} {m r e q : ℕ} {a b c x y z u v : G}

lemma test_few (H : Matches (Z ∪ S) P Q r m q x)
    (ts : T ⊆ S) (iso : ∀ y ∈ T, Isolated S Q (outer r) y) :
    ∃ F : Finset G, F.card ≤ (2*m+1)^q ∧ ∀ y ∈ T, y ∉ F → StepTest Z S P Q r q x y := by
  obtain ⟨L, sz, h⟩ := H
  refine ⟨T.filter fun y => ¬Avoid Q (2*r+5) L y, (excluded L ts
    (fun y hy => (iso _ hy).down Subset.rfl (by unfold outer; omega))).trans sz, ?_⟩
  intro y hy good w hw sub f
  exact (h y (mem_union_right _ (ts hy)) w hw sub f).resolve_left
    (fun ⟨i, hi, e⟩ => good (mem_filter.mpr ⟨hy, fun no => no _ hi e⟩))

def freeCount (m : ℕ) := (2*m+1)^2+(2*m+1)^3+(2*m+1)^4

lemma absorb (z : 0 ∈ W) (wz : W ⊆ Z) (pq : P ⊆ Q) (sa : S ⊆ A)
    (row : Rows A ((W+Z) ∪ S) P e r)
    (test : ∀ x ∈ S, ∀ q ≤ 4, Matches (Z ∪ S) P Q r m q x)
    (ts : T ⊆ S) (iso : ∀ y ∈ T, Isolated S Q (outer r) y) :
    (T.filter (Avoid Q (outer r) (W+Z))).card ≤ freeCount m := by
  by_cases ne : (T.filter (Avoid Q (outer r) (W+Z))).Nonempty
  · obtain ⟨x, hx⟩ := ne
    obtain ⟨xt, far⟩ := mem_filter.mp hx
    obtain ⟨I, si, h2⟩ := test_few (test x (ts xt) 2 (by decide)) ts iso
    obtain ⟨J, sj, h3⟩ := test_few (test x (ts xt) 3 (by decide)) ts iso
    obtain ⟨K, sk, h4⟩ := test_few (test x (ts xt) 4 (by decide)) ts iso
    apply le_trans _ ((card_union_le (I ∪ J) K).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add si sj)) sk))
    apply card_le_card
    intro y hy
    by_contra no
    obtain ⟨yt, fy⟩ := mem_filter.mp hy
    have H : Outside W Z S P Q r x y := ⟨z, wz, pq, far, fy, iso _ yt⟩
    have t := h3 y yt (fun h => no (mem_union_left _ (mem_union_right _ h)))
    obtain ⟨u, hu, v, hv, nu, nv, g, _, _⟩ := row x (sa (ts xt)) y (present (sa (ts yt)))
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · exact H.four (h4 y yt (fun h => no (mem_union_right _ h))) hu hv g
    · exact H.three t hu hv nv g
    · exact H.three t hv hu nu (by rwa [add_comm v u])
    exact H.two (h2 y yt (fun h => no (mem_union_left _ (mem_union_left _ h)))) hu hv nu nv g
  exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)).le.trans (Nat.zero_le _)

lemma pack_or_isolate (S Q : Finset G) (r : ℕ) :
    (∃ T ⊆ S, 3*S.card ≤ 4*T.card ∧ ∀ y ∈ T, Isolated S Q r y) ∨
    (∃ U ⊆ S, 8*U.card ≤ 7*S.card ∧ Covers S U Q (2*r)) := by
  let F := r • signed Q
  let B := S.filter (Relative.paired S F)
  have bs : B ⊆ S := filter_subset _ _
  by_cases many : 3*S.card ≤ 4*(S \ B).card
  · refine .inl ⟨S \ B, sdiff_subset, many, fun y hy i hi f => ?_⟩
    exact Classical.byContradiction fun h => (mem_sdiff.mp hy).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, i, hi, Ne.symm h, f⟩)
  obtain ⟨U, us, sz, cov⟩ := Relative.packing S (F := F) (Cost.zero _ _)
    (by unfold F; rw [← neg_nsmul, Color.symm])
  change 2*U.card + B.card ≤ _ at sz
  rw [card_sdiff_of_subset bs] at many
  refine .inr ⟨U, us, by omega, fun a ha => ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp (cov ha)
  refine ⟨u, hu, ?_⟩
  rw [add_sub_cancel_left]
  unfold Cost
  rw [mul_comm, mul_nsmul]
  exact hv

lemma combine (cv : Covers A (U ∪ S) P e) (pq : P ⊆ Q)
    (g : Covers S (U ∪ T) Q r) :
    Covers A (U ∪ T) Q (e+r) := by
  intro a ha
  obtain ⟨b, hb, f⟩ := cv _ ha
  rcases mem_union.mp hb with hu|hs
  · exact ⟨_, mem_union_left _ hu, f.up pq⟩
  obtain ⟨c, hc, h⟩ := g b hs
  exact ⟨_, hc, by simpa using (f.up pq le_rfl).plus h⟩

set_option maxRecDepth 8192 in
lemma shrink_singles (cv : Covers A ((W+Z) ∪ S) P e) (z : 0 ∈ W) (wz : W ⊆ Z)
    (pq : P ⊆ Q) (sa : S ⊆ A) (row : Rows A ((W+Z) ∪ S) P e r)
    (test : ∀ x ∈ S, ∀ q ≤ 4, Matches (Z ∪ S) P Q r m q x)
    (size : 2*freeCount m ≤ S.card) {L : ℕ} (enough : 2*outer r ≤ L) :
    ∃ U ⊆ S, 8*U.card ≤ 7*S.card ∧ Covers A ((W+Z) ∪ U) Q (e+L) := by
  rcases pack_or_isolate S Q (outer r) with ⟨T, ts, sz, iso⟩|⟨U, us, sz, c⟩
  · let F := T.filter (Avoid Q (outer r) (W+Z))
    have cf : F.card ≤ freeCount m := absorb z wz pq sa row test ts iso
    have fs : F ⊆ S := (filter_subset _ _).trans ts
    refine ⟨(S \ T) ∪ F, union_subset sdiff_subset fs, ?_, combine (r := L) cv pq ?_⟩
    · have le := card_union_le (S \ T) F
      rw [card_sdiff_of_subset ts] at le
      omega
    intro x hx
    by_cases drop : x ∈ (S \ T) ∪ F
    · exact ⟨x, mem_union_right _ drop, by rw [sub_self]; exact Cost.zero _ _⟩
    have time : x ∈ T := Classical.byContradiction fun h =>
      drop (mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩))
    have h : ¬Avoid Q (outer r) (W+Z) x := fun h =>
      drop (mem_union_right _ (mem_filter.mpr ⟨time, h⟩))
    unfold Avoid at h
    push Not at h
    obtain ⟨i, hi, f⟩ := h
    exact ⟨_, mem_union_left _ hi, f.up Subset.rfl (by omega)⟩
  refine ⟨U, us, sz, combine (r := L) cv pq ?_⟩
  intro x hx
  obtain ⟨i, hi, f⟩ := c _ hx
  exact ⟨_, mem_union_right _ hi, f.up Subset.rfl enough⟩

end
end Green27.Referee
