/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Second.Lower.Parameters

@[expose] public section

/-!
# Reducing the initial cover

`ScaledFits.reduce` bounds the new alphabet and rules out a sparse graph
using the two-set cover with the rescaled reserves.
-/

namespace Green27.Referee.Parameters

open Finset Half Slots Tableaux Cover
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {p : ℕ} {A V W Z S U P Q : Finset (ZMod p)} {e i r : ℕ}
  {ε : ℝ} {C : Parameters}

lemma ScaledFits.safety [NeZero p] (H : C.ScaledFits p A.card ε) (pr : p.Prime)
    (room : C.room i P.card e) : Safe A P e C.k := by
  have : Fact p.Prime := ⟨pr⟩
  unfold Safe
  rw [Nat.card_zmod, pr.minFac_eq]
  have mul (u v : ℕ) (J : Finset (ZMod p)) : u • (v • J) = (u * v) • J :=
    (mul_smul u v J).symm
  rw [mul, mul]
  rw [mul_assoc]
  exact (Mixed.ways_bound P le_rfl _).trans_lt (H.safe _ _ _ room)

/-- Both uses of absorption start with singles which need not be points of A. -/
lemma ScaledFits.remove (H : C.ScaledFits p A.card ε) (pr : p.Prime) (nus : NoUniqueSums A)
    (room : C.room i P.card e) (time : i < 2 * C.rounds + 4)
    (cv : Covers A ((W + Z) ∪ V) P e) (z : 0 ∈ W) (wz : W ⊆ Z)
    (sz : Z.card ≤ C.seed) (sv : V.card ≤ C.seed) :
    ∃ T : Finset (ZMod p), Z ⊆ T ∧ T.card ≤ Z.card + C.singles ∧
      ∃ Q : Finset (ZMod p), ∃ r : ℕ, C.room (i + 1) Q.card r ∧ Covers A (W + T) Q r := by
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨S, sa, small, f⟩ := replace_names cv
  have css := small.trans sv
  have sub := (card_union_le Z S).trans (Nat.add_le_add sz css)
  have iter := (Nat.mul_le_mul_left (7 ^ C.j) (card_le_card sa)).trans H.few
  obtain ⟨U, us, su, Q, r, st, g⟩ := absorb_all nus sa f z wz (sub.trans H.slots) H.blocks
    H.positive (Parameters.card H.single css sub) iter H.absorb H.order
    (fun Q h r hl => H.safety pr (H.advance _ _ _ _ _ time room (.singles h hl)))
  exact ⟨Z ∪ U, subset_union_left, (card_union_le _ _).trans (Nat.add_le_add_left su _),
    Q, r, H.advance _ _ _ _ _ time room (.singles st.2.2.2.1 st.2.2.2.2), g⟩

lemma ScaledFits.short (H : C.ScaledFits p A.card ε) (pr : p.Prime) (ne : A.Nonempty)
    (nus : NoUniqueSums A) (room : C.room i P.card e)
    (cv : Covers A V P e) (sv : V.card ≤ C.small) : False := by
  have g : Exclude p C.k P.card e V.card (∅ : Finset (ZMod p)).card :=
    H.compress _ _ _ _ room sv
  let _ : NeZero p := ⟨pr.ne_zero⟩
  apply g.false_of_cover (zmod_minFac pr) ne nus H.order
  intro x hx
  obtain ⟨v, hv, f⟩ := cv _ hx
  exact mem_add.mpr ⟨_, hv, _, add_mem_add (Color.signed_zero _) f, by abel⟩

lemma ScaledFits.reduce (H : C.ScaledFits p A.card ε) (pr : p.Prime) (ne : A.Nonempty)
    (nus : NoUniqueSums A) (time : i + 1 < 2 * C.rounds + 4) (room : C.room i P.card e)
    (seed : Covers A (V + V) P e) (zero : 0 ∈ V) (size : V.card ≤ C.seed)
    (sa : S ⊆ A) (f : Covers A S P (e + e)) :
    C.thin < S.card ∧
    ∃ T : Finset (ZMod p), 0 ∈ T ∧ T.card ≤ C.cap ∧
      ∃ Q : Finset (ZMod p), ∃ r : ℕ, C.room (i + 2) Q.card r ∧ Covers A (T + T) Q r := by
  have : Fact p.Prime := ⟨pr⟩
  have pow := (Nat.mul_le_mul_left (7 ^ C.j) (card_le_card sa)).trans H.many
  have seed' : Covers A (V + V) P (e + e) := by
    intro a ha
    obtain ⟨x, hx, g⟩ := seed _ ha
    exact ⟨x, hx, g.up Subset.rfl⟩
  have sz : V.card ≤ C.c * C.d := size.trans ((Nat.le_add_right _ _).trans H.slots)
  obtain ⟨X, Q, r, st, cv, ok⟩ := two_sets nus sa f seed' zero sz H.blocks H.positive
    (Parameters.card H.pair4 (card_add_le.trans (Nat.mul_le_mul_left _ size)) size)
    (Parameters.card H.pair2 le_rfl size) pow H.order
    (fun Q h r hl => H.safety pr (H.advance _ _ _ _ _ (by omega) room (.pack h hl)))
    (fun x b u => H.select _ _ size b (u.trans (card_le_card sa)))
  rcases ok with small | ⟨B, _, szB, W, wv, Z, zv, z, wz, mul, cover⟩
  · exact (H.short pr ne nus
      (H.advance _ _ _ _ _ (by omega) room (.pack st.2.2.2.1 st.2.2.2.2)) cv small).elim
  have rb := H.advance _ _ _ _ _ (by omega) room (.pair st.2.2.2.1 st.2.2.2.2 szB)
  have zv' := (card_le_card zv).trans size
  obtain ⟨T, zt, ct, D, l, rd, f'⟩ := H.remove pr nus rb time cover z wz zv' size
  have wt := wz.trans zt
  have prod : W.card * T.card ≤ 13 * 19 * (16 * X.card) + C.seed * C.singles := by
    have t := Nat.mul_le_mul_left W.card ct
    rw [mul_add] at t
    exact t.trans (Nat.add_le_add mul (Nat.mul_le_mul_right _ ((card_le_card wv).trans size)))
  have avoid (bad : X.card ≤ C.thin ∨ C.cap < T.card) : False := by
    have g := H.product _ _ _ _ _ _ rd (ct.trans (Nat.add_le_add_right zv' _))
      (card_le_card wt) (card_le_card (st.1.trans sa)) prod bad
    apply g.false_of_cover (zmod_minFac pr) ne nus H.order
    intro x hx
    obtain ⟨a, ha, h⟩ := f' _ hx
    obtain ⟨w, hw, t, ht, rfl⟩ := mem_add.mp ha
    exact mem_add.mpr ⟨t, ht, _, add_mem_add (Color.mem_signed hw) h, by abel⟩
  have xs := card_le_card st.1
  refine ⟨lt_of_not_ge (fun h => avoid (.inl (xs.trans h))), T, wt z,
    le_of_not_gt (fun h => avoid (.inr h)), D, l, rd, ?_⟩
  intro x hx
  obtain ⟨a, ha, h⟩ := f' _ hx
  exact ⟨a, add_subset_add wt Subset.rfl ha, h⟩

end
end Green27.Referee.Parameters
