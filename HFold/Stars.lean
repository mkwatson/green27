/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic

/-! A bounded number of tests with comparable smaller neighborhoods
suffice for a two-alphabet cover. No independence hypothesis on tests
is needed. -/
@[expose] public section

namespace Green27.Stars
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G ι α : Type*} [DecidableEq G] {T : Finset ι} {A : Finset G} {b n q : ℕ}

private lemma as_sum (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ a ∈ S, if p a then (1:ℕ) else 0 := by
  rw [← sum_filter]
  simp

omit [DecidableEq G] in
theorem select (good : G → ι → Prop) [∀ x, DecidablePred (good x)]
    (miss : ∀ x ∈ A, (T.filter fun t => ¬good x t).card ≤ b)
    (enough : A.card*b^q < T.card^q) :
    ∃ S ⊆ T, S.card ≤ q ∧ ∀ x ∈ A, ∃ t ∈ S, good x t := by
  induction q generalizing A with
  | zero =>
    simp only [pow_zero, mul_one] at enough
    rw [card_eq_zero.mp (by omega : A.card = 0)]
    exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ q ih =>
    have tn : T.Nonempty := by
      by_contra! z
      simp [z] at enough
    let B (t) := A.filter fun x => ¬good x t
    obtain ⟨i, hi, small⟩ := T.exists_min_image (fun t => (B t).card) tn
    have count : T.card*(B i).card ≤ A.card*b := calc
      _ = ∑ _t ∈ T, (B i).card := by simp
      _ ≤ ∑ t ∈ T, (B t).card := sum_le_sum small
      _ = ∑ x ∈ A, (T.filter fun t => ¬good x t).card := by
        simp only [B, as_sum]
        rw [sum_comm]
      _ ≤ ∑ _x ∈ A, b := sum_le_sum miss
      _ = _ := by simp
    have eq : (B i).card*b^q < T.card^q := by
      suffices h : T.card*((B i).card*b^q) < T.card*T.card^q from Nat.lt_of_mul_lt_mul_left h
      rw [← mul_assoc]
      apply lt_of_le_of_lt (Nat.mul_le_mul_right _ count)
      simpa only [pow_succ', mul_assoc] using enough
    obtain ⟨S, sub, sz, cover⟩ := ih (A := B i) (fun _ hx => miss _ (mem_filter.mp hx).1) eq
    refine ⟨insert i S, insert_subset hi sub, (card_insert_le _ _).trans (by omega), fun x hx => ?_⟩
    by_cases h : good x i
    · exact ⟨_, mem_insert_self _ _, h⟩
    obtain ⟨t, ht, hg⟩ := cover _ (mem_filter.mpr ⟨hx, h⟩)
    exact ⟨_, mem_insert_of_mem ht, hg⟩

/-- The two input positions of a name may each be used. The uniqueness
condition is exactly the separation of the test sums. -/
lemma volume [DecidableEq α] (B : Finset α) (f : α → G) (L R : ι → Finset α)
    (sub : ∀ t ∈ T, L t ⊆ B ∧ R t ⊆ B)
    (unique : ∀ t ∈ T, ∀ s ∈ T, ∀ a ∈ L t, ∀ b ∈ R t, a ∈ L s → b ∈ R s → t=s) :
    ∑ t ∈ T, ((L t).image f).card*((R t).image f).card ≤ B.card^2 := by
  let U t := L t ×ˢ R t
  have dis : (T : Set ι).PairwiseDisjoint U := by
    intro t ht s hs ne
    apply disjoint_left.mpr
    rintro ⟨a, b⟩ h g
    exact ne (unique _ ht _ hs _ (mem_product.mp h).1 _ (mem_product.mp h).2
      (mem_product.mp g).1 (mem_product.mp g).2)
  calc
    _ ≤ ∑ t ∈ T, (U t).card := sum_le_sum fun t _ => by
      rw [show (U t).card = (L t).card*(R t).card by simp [U]]
      exact Nat.mul_le_mul card_image_le card_image_le
    _ = (T.biUnion U).card := (card_biUnion dis).symm
    _ ≤ (B ×ˢ B).card := card_le_card (biUnion_subset.mpr fun t ht =>
      product_subset_product (sub _ ht).1 (sub _ ht).2)
    _ = _ := by rw [card_product, sq]

omit [DecidableEq G] in
lemma bin (L R : ι → Finset G) (hn : 0 < n) (mass : 3*n ≤ 4*T.card)
    (width : ∀ t ∈ T, 0 < (L t).card ∧ (L t).card ≤ (R t).card)
    (budget : ∑ t ∈ T, (L t).card*(R t).card ≤ 4*n^2) :
    ∃ S ⊆ T, ∃ D : ℕ, 0 < D ∧ n ≤ 2*(Nat.log 2 (16*n)+1)*S.card ∧
      D*D ≤ 16*n ∧ ∀ t ∈ S, (L t).card ≤ 2*D ∧ D*(R t).card ≤ 16*n := by
  let f t := (L t).card*(R t).card
  let U := T.filter fun t => f t ≤ 16*n
  have ut : U ⊆ T := filter_subset _ _
  have small : (T \ U).card * (16*n) ≤ 4*n^2 := calc
    _ = ∑ _t ∈ T \ U, 16*n := by simp
    _ ≤ ∑ t ∈ T \ U, f t := sum_le_sum fun t ht => by
      obtain ⟨ht, nm⟩ := mem_sdiff.mp ht
      exact le_of_not_ge fun h => nm (mem_filter.mpr ⟨ht, h⟩)
    _ ≤ ∑ t ∈ T, f t := sum_le_sum_of_subset sdiff_subset
    _ ≤ _ := budget
  have big : n ≤ 2*U.card := by
    have c : 4*(T \ U).card ≤ n := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 4*n)
      nlinarith only [small]
    have := card_sdiff_add_card_eq_card ut
    omega
  let g t := Nat.log 2 (L t).card
  let J := Nat.log 2 (16*n)+1
  let B i := U.filter fun t => g t=i
  obtain ⟨i, hi, large⟩ := (range J).exists_max_image (fun j => (B j).card)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have cells : U.card ≤ J*(B i).card := calc
    _ = ∑ j ∈ range J, (B j).card := by
      unfold B
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      symm
      apply filter_true_of_mem
      intro t ht
      obtain ⟨pos, lr⟩ := width _ (ut ht)
      have le : (L t).card ≤ 16*n :=
        (Nat.le_mul_of_pos_right _ (pos.trans_le lr)).trans (mem_filter.mp ht).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right le))
    _ ≤ ∑ _j ∈ range J, (B i).card := sum_le_sum large
    _ = _ := by simp
  have sz : n ≤ 2*J*(B i).card := by rw [mul_assoc]; omega
  have good (t) (ht : t ∈ B i) :
      (2:ℕ)^i*2^i ≤ 16*n ∧ (L t).card ≤ 2*2^i ∧ 2^i*(R t).card ≤ 16*n := by
    obtain ⟨tu, eq⟩ := mem_filter.mp ht
    obtain ⟨pos, lr⟩ := width _ (ut tu)
    rw [← eq]
    have lo : 2^(g t) ≤ (L t).card := Nat.pow_log_le_self _ pos.ne'
    have high : (L t).card ≤ 2*2^(g t) := by
      rw [← pow_succ']
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    have le := (Nat.mul_le_mul_right (R t).card lo).trans (mem_filter.mp tu).2
    exact ⟨(Nat.mul_le_mul_left _ (lo.trans lr)).trans le, high, le⟩
  have ne : (B i).Nonempty := card_pos.mp (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at sz
    omega)
  obtain ⟨a, ha⟩ := ne
  exact ⟨B i, (filter_subset _ _).trans ut, 2^i, by positivity,
      sz, (good a ha).1, fun t ht => (good t ht).2⟩

/-- A product bound for the two selected alphabets. In the application
q=6, n is the number of representative names, and b bounds the missed
tests per point. -/
theorem cover [AddCommGroup G] (V E : Finset G) (zero : 0 ∈ V)
    (L R : ι → Finset G) (hn : 0 < n) (mass : 3*n ≤ 4*T.card)
    (width : ∀ t ∈ T, 0 < (L t).card ∧ (L t).card ≤ (R t).card)
    (sub : ∀ t ∈ T, L t ⊆ V ∧ R t ⊆ V)
    (budget : ∑ t ∈ T, (L t).card*(R t).card ≤ 4*n^2)
    (miss : ∀ x ∈ A, (T.filter fun t => x ∉ ((L t + R t) ∪ V) + E).card ≤ b)
    (enough : A.card*b^q * (2*(Nat.log 2 (16*n)+1))^q < n^q) :
    ∃ W ⊆ V, ∃ Z ⊆ V, 0 ∈ W ∧ W ⊆ Z ∧
      W.card*Z.card ≤ (2*q+1)*(3*q+1)*(16*n) ∧ A ⊆ ((W+Z) ∪ V)+E := by
  obtain ⟨J, jt, D, dp, js, ds, lim⟩ := bin L R hn mass width budget
  have ok : A.card*b^q < J.card^q := by
    have l := enough.trans_le (Nat.pow_le_pow_left js q)
    rw [mul_pow _ J.card, mul_comm ((2*(Nat.log 2 (16*n)+1))^q)] at l
    exact Nat.lt_of_mul_lt_mul_right l
  obtain ⟨S, sj, sz, h⟩ := select (A := A) (T := J)
    (fun x t => x ∈ ((L t + R t) ∪ V)+E)
    (fun x hx => by
      apply le_trans _ (miss x hx)
      apply card_le_card
      intro t ht
      exact mem_filter.mpr ⟨jt (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩) ok
  let W := insert 0 (S.biUnion L)
  let Z := W ∪ S.biUnion R
  have wv : W ⊆ V := insert_subset zero (biUnion_subset.mpr fun t ht => (sub _ (jt (sj ht))).1)
  have wz : W ⊆ Z := subset_union_left
  refine ⟨W, wv, Z, union_subset wv (biUnion_subset.mpr fun t ht => (sub _ (jt (sj ht))).2),
    mem_insert_self _ _, wz, ?_, fun x hx => ?_⟩
  · have sw : W.card ≤ (2*q+1)*D := by
      have u := (card_biUnion_le_card_mul S L (2*D) fun t ht => (lim t (sj ht)).1).trans
        (Nat.mul_le_mul_right _ sz)
      exact (card_insert_le _ _).trans (by nlinarith only [u, dp])
    have sr : (S.biUnion R).card ≤ q*(16*n/D) :=
      (card_biUnion_le_card_mul S R (16*n/D) fun t ht =>
        (Nat.le_div_iff_mul_le dp).mpr (by rw [mul_comm]; exact (lim t (sj ht)).2)).trans
        (Nat.mul_le_mul_right _ sz)
    have z : D*Z.card ≤ (3*q+1)*(16*n) := calc
      _ ≤ D*((2*q+1)*D+q*(16*n/D)) :=
        Nat.mul_le_mul_left D ((card_union_le _ _).trans (Nat.add_le_add sw sr))
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (2*q+1) ds,
        Nat.mul_le_mul_left q (Nat.mul_div_le (16*n) D)]
    apply (Nat.mul_le_mul_right _ sw).trans
    rw [mul_assoc, mul_assoc (2*q+1) (3*q+1)]
    exact Nat.mul_le_mul_left _ z
  obtain ⟨t, ht, hit⟩ := h x hx
  have lw : L t ⊆ W := fun _ h' => mem_insert_of_mem (mem_biUnion.mpr ⟨t, ht, h'⟩)
  have rz : R t ⊆ Z := fun _ h' => mem_union_right _ (mem_biUnion.mpr ⟨t, ht, h'⟩)
  exact add_subset_add (union_subset_union (add_subset_add lw rz)
      (Subset.refl V)) (Subset.refl E) hit

end
end Green27.Stars
