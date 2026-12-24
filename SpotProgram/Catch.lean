/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.Bridge

@[expose] public section

namespace Green27.Catch
open Finset
open scoped Classical
noncomputable section

variable {α β γ ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {I : Finset ι} {E : Finset α} {S : Finset β} {N H D C d q : ℕ}

omit [DecidableEq α] in
lemma restrict_count {f : α → β} (h : ∀ x, (E.filter fun e => f e = x).card ≤ D)
    (T : Finset β) : (E.filter fun e => f e ∈ T).card ≤ T.card * D := by
  rw [← sum_card_fiberwise_eq_card_filter]
  simpa using sum_le_card_nsmul T (fun x => (E.filter fun e => f e = x).card) D
    (fun x _ => h x)

def reach (E : Finset α) (f : α → β) (g : α → γ) (P : Finset β) :=
  (E.filter (fun e => f e ∈ P)).image g

omit [DecidableEq α] in
lemma reach_mono {f : α → β} {g : α → γ} {P Q : Finset β} (h : P ⊆ Q) :
    reach E f g P ⊆ reach E f g Q :=
  image_mono _ (by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, h (mem_filter.mp hx).2⟩)

structure Row (E : Finset α) (f : α → β) (g : α → γ) (S : Finset β)
    (H D N : ℕ) : Prop where
  size : N ≤ E.card
  into : ∀ e ∈ E, f e ∈ S
  left : ∀ x, (E.filter fun e => f e = x).card ≤ H
  right : ∀ x, (E.filter fun e => g e = x).card ≤ D
  inj : ∀ a ∈ E, ∀ b ∈ E, f a = f b → g a = g b → a = b

private lemma gain [Nonempty ↥S] {f : α → β} {g : α → γ} (h : Row E f g S H D N)
    (hd : 2*d*D ≤ N) (hc : 2*S.card ≤ C*N) (P : Finset ↥S)
    (bad : (reach E f g (P.image Subtype.val)).card < d) :
    Fintype.card ↥S ≤ C * ∑ v : ↥S,
      (min (d+H) (reach E f g ((insert v P).image Subtype.val)).card -
       min (d+H) (reach E f g (P.image Subtype.val)).card) := by
  let T := reach E f g (P.image Subtype.val)
  let F := E.filter fun e => g e ∉ T
  have half : N ≤ 2*F.card := by
    have le := (restrict_count h.right T).trans (Nat.mul_le_mul_right _ bad.le)
    have eq := card_filter_add_card_filter_not (s := E) (fun e => g e ∈ T)
    have := h.size
    rw [mul_assoc] at hd
    unfold F
    omega
  rw [Fintype.card_coe]
  apply le_trans (b := C*F.card)
  · have := hc.trans (Nat.mul_le_mul_left C half)
    rw [mul_left_comm] at this
    omega
  apply Nat.mul_le_mul_left
  let label : α → ↥S := fun a => if he : a ∈ E then ⟨f a, h.into a he⟩
    else Classical.arbitrary ↥S
  have eq : ∑ v, (F.filter fun e => label e = v).card = F.card := by
    rw [sum_card_fiberwise_eq_card_filter]; simp
  rw [← eq]
  apply sum_le_sum
  intro v _
  let A := F.filter fun e => label e = v
  let B := reach E f g ((insert v P).image Subtype.val)
  have mem (a) (ha : a ∈ A) : a ∈ E ∧ f a = v.val ∧ g a ∉ T := by
    obtain ⟨ha, hl⟩ := mem_filter.mp ha
    obtain ⟨he, hg⟩ := mem_filter.mp ha
    exact ⟨he, by simpa [label, he] using congrArg Subtype.val hl, hg⟩
  have size : A.card ≤ H := (card_le_card (show A ⊆ E.filter (fun a => f a = v.val) from
    fun a ha => mem_filter.mpr ⟨(mem a ha).1, (mem a ha).2.1⟩)).trans (h.left _)
  have extra : A.card ≤ (B \ T).card := by
    apply card_le_card_of_injOn g
    · intro a ha
      obtain ⟨he, hv, hn⟩ := mem a ha
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨a, mem_filter.mpr
        ⟨he, mem_image.mpr ⟨v, mem_insert_self _ _, hv.symm⟩⟩, rfl⟩, hn⟩
    · intro a ha b hb eq
      exact h.inj a (mem a ha).1 b (mem b hb).1 ((mem a ha).2.1.trans (mem b hb).2.1.symm) eq
  have sub : T ⊆ B := reach_mono (image_mono _ (subset_insert _ _))
  rw [card_sdiff_of_subset sub] at extra
  change T.card < d at bad
  change A.card ≤ min (d+H) B.card - min (d+H) T.card
  omega

lemma select {E : ι → Finset α} {f : ι → α → β} {g : ι → α → γ}
    (ne : S.Nonempty) (h : ∀ i ∈ I, Row (E i) (f i) (g i) S H D N)
    (hd : 2*d*D ≤ N) (hc : 2*S.card ≤ C*N) (hq : I.card < 2^q) :
    ∃ P ⊆ S, P.card ≤ q*(2*C*(d+H)) ∧ ∀ i ∈ I, d ≤ (reach (E i) (f i) (g i) P).card := by
  let : Nonempty ↥S := ne.to_subtype
  induction q generalizing I with
  | zero =>
    have e : I = ∅ := card_eq_zero.mp (by simpa using hq)
    exact ⟨∅, empty_subset _, by simp, by simp [e]⟩
  | succ q ih =>
    let R := fun i (P : Finset ↥S) => reach (E i) (f i) (g i) (P.image Subtype.val)
    obtain ⟨P, hp, J, hj, large, hp'⟩ := Color.select (I := I) (C := C) (b := d+H) 2
      (fun i P => min (d+H) (R i P).card) (fun i P => d ≤ (R i P).card)
      (fun _ _ _ => min_le_left _ _)
      (fun _ _ _ _ => min_le_min le_rfl (card_le_card (reach_mono
          (image_mono _ (subset_insert _ _)))))
      (fun i hi P hn => gain (h i hi) hd hc P (lt_of_not_ge hn))
    have small : (I \ J).card < 2^q := by
      have := card_sdiff_add_card_eq_card hj
      rw [pow_succ] at hq
      omega
    obtain ⟨Q, hq', sq, hit⟩ := ih (fun i hi => h i (mem_sdiff.mp hi).1) small
    refine ⟨Q ∪ P.image Subtype.val, union_subset hq' (image_subset_iff.mpr fun j _ => j.property),
      (card_union_le _ _).trans ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add sq (card_image_le.trans hp)
    intro i hi
    by_cases ij : i ∈ J
    · exact (hp' i ij).trans (card_le_card (reach_mono subset_union_right))
    exact (hit i (mem_sdiff.mpr ⟨hi, ij⟩)).trans (card_le_card (reach_mono subset_union_left))

omit [DecidableEq α] in
lemma thin (f : α → β) (into : ∀ e ∈ E, f e ∈ S) (hs : S.card ≤ q*H) :
    ∃ P ⊆ S, P.card ≤ H ∧ E.card ≤ q*(E.filter fun e => f e ∈ P).card := by
  induction q generalizing S E with
  | zero =>
    have h : S = ∅ := card_eq_zero.mp (by simpa using hs)
    have z : E = ∅ := eq_empty_of_forall_notMem fun e he => by simpa [h] using into e he
    exact ⟨∅, empty_subset _, by simp, by simp [z]⟩
  | succ q ih =>
    by_cases small : S.card ≤ H
    · exact ⟨S, Subset.rfl, small,
        by rw [filter_true_of_mem into]; exact Nat.le_mul_of_pos_left _ (by omega)⟩
    obtain ⟨P, hp, cp⟩ := exists_subset_card_eq (le_of_not_ge small)
    let F := E.filter fun e => f e ∉ P
    have ss : (S \ P).card ≤ q*H := by
      rw [card_sdiff_of_subset hp]
      rw [Nat.succ_mul] at hs
      omega
    obtain ⟨Q, hq, cq, b⟩ := ih (E := F) (fun a ha => mem_sdiff.mpr
      ⟨into a (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩) ss
    have le := b.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
      (show F ⊆ E from filter_subset _ _))))
    have eq : (E.filter fun e => f e ∈ P).card + F.card = E.card :=
      card_filter_add_card_filter_not _
    by_cases h : (E.filter fun e => f e ∈ Q).card ≤ (E.filter fun e => f e ∈ P).card
    · have := le.trans (Nat.mul_le_mul_left _ h)
      exact ⟨P, hp, cp.le, by rw [Nat.succ_mul]; omega⟩
    exact ⟨Q, hq.trans sdiff_subset, cq, by rw [Nat.succ_mul]; omega⟩

lemma hit {T : Finset γ} {R : ι → Finset γ} (ne : T.Nonempty)
    (into : ∀ i ∈ I, R i ⊆ T) (size : ∀ i ∈ I, T.card ≤ C*(R i).card)
    (hq : I.card < 2^q) :
    ∃ Q ⊆ T, Q.card ≤ q*(4*C) ∧ ∀ i ∈ I, ∃ x ∈ R i, x ∈ Q := by
  let : Nonempty ↥T := ne.to_subtype
  let V := fun i => univ.filter fun x : ↥T => x.val ∈ R i
  have b (i) (hi : i ∈ I) : Fintype.card ↥T ≤ C*(V i).card := by
    rw [Fintype.card_coe]
    apply (size i hi).trans
    apply Nat.mul_le_mul_left
    apply le_trans _ (card_image_le (s := V i) (f := Subtype.val))
    exact card_le_card fun x hx => mem_image.mpr ⟨⟨x, into i hi hx⟩, mem_filter.mpr
      ⟨mem_univ _, hx⟩, rfl⟩
  obtain ⟨Q, cq, h⟩ := Spot.Blueprint.hit_every V b (hq.trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _))
  refine ⟨Q.image Subtype.val, ?_, card_image_le.trans cq, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact a.prop
  intro i hi
  obtain ⟨a, ha, ht⟩ := h i hi
  exact ⟨a.val, (mem_filter.mp ht).2, mem_image_of_mem _ ha⟩

theorem both {E : ι → Finset α} {f : ι → α → β} {g : ι → α → γ} {T : Finset γ} {B : ℕ}
    (ne : S.Nonempty) (nt : T.Nonempty)
    (h : ∀ i ∈ I, Row (E i) (f i) (g i) S H D N)
    (ht : ∀ i ∈ I, ∀ e ∈ E i, g i e ∈ T)
    (hd : 2*d*D ≤ N) (hc : 2*S.card ≤ C*N) (hb : T.card ≤ B*d) (hq : I.card < 2^q) :
    ∃ P ⊆ S, ∃ Q ⊆ T, P.card ≤ q*(2*C*(d+H)) ∧ Q.card ≤ q*(4*B) ∧
      ∀ i ∈ I, ∃ e ∈ E i, f i e ∈ P ∧ g i e ∈ Q := by
  obtain ⟨P, ps, cp, hp⟩ := select ne h hd hc hq
  obtain ⟨Q, qt, cq, hq⟩ := hit (R := fun i => reach (E i) (f i) (g i) P) nt
    (fun i hi x hx => by
      obtain ⟨e, he, rfl⟩ := mem_image.mp hx
      exact ht i hi e (mem_filter.mp he).1)
    (fun i hi => hb.trans (Nat.mul_le_mul_left _ (hp i hi))) hq
  refine ⟨P, ps, Q, qt, cp, cq, fun i hi => ?_⟩
  obtain ⟨x, hx, hq'⟩ := hq i hi
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, hq'⟩

end
end Green27.Catch
