/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Second.Lower.ReduceSeed

@[expose] public section

/-!
# Descent with a common denominator

`ScaledFits.step` clears the denominators in a new cover after packing.
Theorem `ScaledFits.profile` iterates the step by induction on the size budget.
-/

namespace Green27.Referee.Parameters

open Finset Half Slots Tableaux Cover
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {p : ℕ} {A V W Z S U P Q B Y D : Finset (ZMod p)} {e i r : ℕ}
  {ε : ℝ} {C : Parameters}

lemma ScaledFits.dense (H : C.ScaledFits p A.card ε) (pr : p.Prime) (ne : A.Nonempty)
    (nus : NoUniqueSums A) (room : C.room i P.card e) (time : i + 1 < 2 * C.rounds + 4)
    (cv : Covers A (V + V) P e) (z : 0 ∈ V) (sz : V.card ≤ C.cap)
    (ys : Y ⊆ V) (vy : (V \ Y).card ≤ C.bad) :
    Y.card * densityFloor C.m C.weakLimit < (graph A P Y e).card := by
  obtain ⟨X, cx, f⟩ := thin_cover cv vy
  have cv' : Covers A (∅ ∪ X) P e := by simpa using f
  obtain ⟨S, sa, x, g⟩ := replace_names cv'
  have big := (H.reduce pr ne nus time room cv z (sz.trans H.under) sa (by simpa using g)).1
  apply lt_of_not_ge
  intro sm
  exact big.not_ge (x.trans (cx.trans (Nat.add_le_add
    (sm.trans (Nat.mul_le_mul_right _ ((card_le_card ys).trans sz))) (Nat.mul_le_mul_left _ sz))))

lemma ScaledFits.finish (H : C.ScaledFits p A.card ε) (pr : p.Prime) (room : C.room i P.card e)
    (cv : Covers A (V + V) P e) (size : V.card ≤ C.cap)
    (marks : B.card ≤ P.card + C.testCost)
    (tests : Tests A V Y P D Q B e (level A.card e) C.m)
    (far : Far V Y B (outer (level A.card e)) C.h)
    (few : (V \ Y).card ≤ C.bad + C.weakLimit) (ne : Y.Nonempty)
    (deg : ∀ a ∈ Y, loss C.m < (neighbors A P Y e a).card) :
    Nonempty (Profile p A ε) := by
  have : Fact p.Prime := ⟨pr⟩
  rw [card_sdiff_of_subset tests.good] at few
  obtain ⟨j, w, q, hw, sv, ctr, a, b⟩ := H.account _ _ _ _ _ _ room size
      (card_le_card tests.good) few marks
  have safe := H.safety pr room
  unfold Safe at safe
  rw [Nat.card_zmod, pr.minFac_eq] at safe
  have tiny := (Mixed.ways_bound P le_rfl _).trans_lt (H.tiny _ _ _ room)
  refine ⟨⟨V, Y, P, D, Q, B, e, level A.card e, C.m, C.t, C.h,
      C.k, j, w, q, cv, tests, ne, deg, far,
    (Nat.le_add_right _ _).trans (levels _ _).1, tiny, safe, H.depth, H.order, hw, sv, ctr, ?_, ?_⟩⟩
  · unfold totalPrice price overhead
    rw [card_sdiff_of_subset tests.good]
    exact a
  unfold totalPrice price overhead
  rw [card_sdiff_of_subset tests.good]
  exact b

lemma ScaledFits.prepare (H : C.ScaledFits p A.card ε) (P : Finset (ZMod p)) (e : ℕ)
    (zero : 0 ∈ V) (sv : V.card ≤ C.cap) :
    ∃ D Q B : Finset (ZMod p), P ⊆ B ∧ B.card ≤ P.card + C.testCost ∧
      ∀ Y ⊆ V, (∀ a ∈ Y, a ≠ 0) → (∀ a ∈ Y, Isolated V B (outer (level A.card e)) a) →
        Tests A V Y P D Q B e (level A.card e) C.m := by
  have t : (targets A V).card ≤ A.card + C.cap * C.cap :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_add_le.trans (Nat.mul_le_mul sv sv)) _)
  have nt : (V ∪ -targets A V).card ≤ C.cap + (A.card + C.cap * C.cap) :=
    (card_union_le _ _).trans (by rw [card_neg]; exact Nat.add_le_add sv t)
  have vv : (V ∪ -V).card ≤ C.cap + C.cap :=
    (card_union_le _ _).trans (by rw [card_neg]; exact Nat.add_le_add sv sv)
  obtain ⟨D, Q, B, pd, dq, qb, len, f⟩ := Referee.prepare A V P (levels A.card e).2.1 zero
    ((sv.trans H.under).trans ((Nat.le_add_right _ _).trans H.slots)) H.blocks H.positive
    (Parameters.card H.graph4 (card_add_le.trans (Nat.mul_le_mul t sv)) sv)
    (Parameters.card H.graph2 t sv) (Parameters.card H.graph1 nt vv)
  exact ⟨D, Q, B, (pd.trans dq).trans qb, len, f⟩

set_option maxRecDepth 8192 in
lemma ScaledFits.step (H : C.ScaledFits p A.card ε) (pr : p.Prime) (ne : A.Nonempty)
    (nus : NoUniqueSums A) (room : C.room i P.card e) (time : i + 1 < 2 * C.rounds + 4)
    (cv : Covers A (V + V) P e) (z : 0 ∈ V) (sz : V.card ≤ C.cap) :
    Nonempty (Profile p A ε) ∨
      ∃ W : Finset (ZMod p), 0 ∈ W ∧ W.card + C.save < V.card ∧
        ∃ j ≤ i + 2, ∃ Q : Finset (ZMod p), ∃ r : ℕ, C.room j Q.card r ∧ Covers A (W + W) Q r := by
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨D, Q, B, pb, l, test⟩ := H.prepare P e z sz
  rcases packing_far (zmod_minFac pr) H.denom pb cv (level A.card e) C.save with
    ⟨Y, yv, few, nz, iso, far⟩ | ⟨U, u, cut, _, cov⟩
  · have T := test _ yv nz iso
    have ex := exchanges (zmod_minFac pr) nus cv ((Mixed.ways_bound P le_rfl _).trans_lt (H.tiny _ _ _ room))
    have row := rows nus cv H.order ((Nat.le_add_right _ _).trans
        (levels A.card e).1) (H.safety pr room)
    obtain ⟨I, iy, clean, high⟩ := T.prune ex row (H.dense pr ne nus room time cv z sz yv few)
    by_cases small : I.card ≤ C.weakLimit
    · left
      apply H.finish pr room cv sz l (T.restrict (show Y \ I ⊆ Y from sdiff_subset))
        (fun x hx => far x (mem_sdiff.mp hx).1) _ (high small).1 (high small).2
      have count := card_sdiff_add_card_eq_card iy
      rw [card_sdiff_of_subset (sdiff_subset.trans yv)]
      rw [card_sdiff_of_subset yv] at few
      unfold bad at *
      omega
    right
    have w : 0 ∈ V \ I := mem_sdiff.mpr ⟨z, fun f => nz _ (iy f) rfl⟩
    have size := sz.trans H.under
    have stage := H.advance _ _ _ _ _ (by omega) room (.tests l)
    obtain ⟨W, sub, ct, R, r, rr, cov⟩ := H.remove pr nus stage time clean w Subset.rfl
      ((card_le_card sdiff_subset).trans size) size
    refine ⟨W, sub w, ?_, i + 2, le_rfl, R, r, rr, fun x hx => ?_⟩
    · have := card_sdiff_add_card_eq_card (iy.trans yv)
      unfold weakLimit at small
      omega
    obtain ⟨a, ha, g⟩ := cov x hx
    exact ⟨a, add_subset_add sub Subset.rfl ha, g⟩
  refine .inr ⟨U, u, cut, i + 1, by omega, scaled B C.h, _, H.advance _ _ _ _ _
      (by omega) room (.divide l card_image_le), ?_⟩
  intro x hx
  obtain ⟨z, hz, ee⟩ := cov x hx
  exact ⟨z, hz, clear_cost pr H.denom ee⟩

/-- The rescaled descent produces a profile at the prescribed precision. -/
theorem ScaledFits.profile (H : C.ScaledFits p A.card ε) (pr : p.Prime)
    (ne : A.Nonempty) (nus : NoUniqueSums A) : Nonempty (Profile p A ε) := by
  have go (j i : ℕ) (time : i + 2 * j ≤ 2 * C.rounds + 2) (V P : Finset (ZMod p)) (r : ℕ)
      (room : C.room i P.card r) (cv : Covers A (V + V) P r) (z : 0 ∈ V)
      (sv : V.card ≤ C.cap) (bound : V.card ≤ j * (C.save + 1)) : Nonempty (Profile p A ε) := by
    induction j generalizing i V P r with
    | zero =>
      have := card_pos.mpr (show V.Nonempty from ⟨_, z⟩)
      rw [zero_mul] at bound
      omega
    | succ j ih =>
      rcases H.step pr ne nus room (by omega) cv z sv with done' | ⟨W, w, cut, l, hl, Q, e, s, h⟩
      · exact done'
      rw [Nat.succ_mul] at bound
      exact ih l (by omega) W Q e s h w (by omega) (by omega)
  let _ : NeZero p := ⟨pr.ne_zero⟩
  obtain ⟨B, P, _, size, marks, _, _, cv⟩ := Catch.bit_cover (zmod_minFac pr) nus H.large
    (fun Q h => (Mixed.ways_bound Q le_rfl _).trans_lt (H.tiny _ _ _ (H.initial _ h)))
  have z : 0 ∈ insert 0 B := mem_insert_self _ _
  have seed : Covers A (insert 0 B + insert 0 B) P (2 ^ (6 * (Catch.bits A.card) ^ 4)) := by
    intro x hx
    obtain ⟨v, hv, g⟩ := cv _ hx
    exact ⟨v, add_subset_add (subset_insert _ _) (subset_insert _ _) hv, g⟩
  have f : Covers A A P (2 ^ (6 * (Catch.bits A.card) ^ 4) + 2 ^ (6 * (Catch.bits A.card) ^ 4)) :=
    fun x hx => ⟨x, hx, by rw [sub_self]; exact Cost.zero _ _⟩
  obtain ⟨V, v, sv, Q, r, room, h⟩ := (H.reduce pr ne nus (by omega) (H.initial _ marks) seed z
    ((card_insert_le _ _).trans (H.seedSize _ size)) Subset.rfl f).2
  exact go C.rounds 2 (by omega) V Q r room h v sv (sv.trans H.steps)

end
end Green27.Referee.Parameters
