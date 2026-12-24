/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.TwoRows

/-! Frequent outputs in the two consecutive representations. -/
@[expose] public section

namespace Green27.Catch
open Finset Half
open scoped Pointwise Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option exponentiation.threshold 500

variable {α β : Type*} [DecidableEq β] {E : Finset α} {D : ℕ}

def popular (E : Finset α) (f : α → β) (D : ℕ) :=
  (E.image f).filter fun b => D ≤ (E.filter fun e => f e = b).card

lemma size_pop (E : Finset α) (f : α → β) (D : ℕ) :
    (popular E f D).card * D ≤ E.card := by
  let S := popular E f D
  calc
    _ = ∑ _ ∈ S, D := by simp [S]
    _ ≤ ∑ b ∈ S, (E.filter fun e => f e = b).card :=
      sum_le_sum fun b hb => (mem_filter.mp hb).2
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _

lemma low {f : α → β} {T : Finset α} (h : T ⊆ E)
    (out : ∀ a ∈ T, f a ∉ popular E f D) (v : β) :
    (T.filter fun e => f e = v).card ≤ D := by
  by_contra! bad
  obtain ⟨a, hmem⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) bad)
  obtain ⟨ha, rfl⟩ := mem_filter.mp hmem
  exact out a ha (mem_filter.mpr ⟨mem_image_of_mem _ (h ha),
    bad.le.trans (card_le_card (filter_subset_filter _ h))⟩)

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {Z Y V P W : Finset G} {k t r : ℕ} {x : G} {u v : G → G} {w s : G → G → G}

lemma boost (ht : 1000 ≤ t) {a i c : ℕ} (hc : c ≤ 1000) :
    c*(a*t^i) ≤ a*t^(i+1) :=
  (Nat.mul_le_mul_right _ (hc.trans ht)).trans_eq (by ring)

lemma Board.enough (h : Board V P Y r k t) : 1000*(k^2*t^198) ≤ Y.card :=
  (boost h.big le_rfl).trans h.many

lemma Board.first (h : Board V P Y r k t) (bad : ¬Pool P Y r k t) (hx : x ∈ V) :
    ∃ (u v : G → G) (Z : Finset G), Z ⊆ Y ∧ 10*(k^2*t^198) ≤ Z.card ∧
      (∀ y ∈ Z, Pair V P r x y (u y) (v y)) ∧
      (∀ b, (Z.filter fun y => v y = b).card ≤ k*t^74) := by
  obtain ⟨a, b, eq⟩ := h.row hx
  have ht := h.big
  have tp : 1 ≤ t := by omega
  have kp := h.pos
  let F := fun f : G → G => popular Y f (k*t^74)
  have small (f) : (F f).card ≤ t^32*(k*t^94) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k*t^74 by positivity)
    exact (size_pop Y f _).trans ((card_le_card h.sub).trans (h.upper.trans_eq (by ring)))
  let R := fun f : G → G => Y.filter (fun y => f y ∉ F f)
  by_cases hb : 10*(k^2*t^198) ≤ (R b).card
  · exact ⟨a, b, _, filter_subset _ _, hb, fun y hy => eq y (mem_filter.mp hy).1,
      low (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)⟩
  by_cases ha : 10*(k^2*t^198) ≤ (R a).card
  · exact ⟨b, a, _, filter_subset _ _, ha, fun y hy => (eq y (mem_filter.mp hy).1).swap,
      low (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)⟩
  exfalso
  let T := Y \ (R a ∪ R b)
  have large : k^2*t^198 ≤ T.card := by
    have := h.enough
    have := card_union_le (R a) (R b)
    have := card_sdiff_add_card_eq_card (show R a ∪ R b ⊆ Y from
      union_subset (filter_subset _ _) (filter_subset _ _))
    unfold T
    omega
  have good (y) (hy : y ∈ T) : a y ∈ F a ∧ b y ∈ F b := by
    obtain ⟨hy, no⟩ := mem_sdiff.mp hy
    constructor
    · exact Classical.byContradiction fun n => no (mem_union_left _ (mem_filter.mpr ⟨hy, n⟩))
    · exact Classical.byContradiction fun n => no (mem_union_right _ (mem_filter.mpr ⟨hy, n⟩))
  obtain ⟨U, _, cu, lu⟩ := thin (E := T) a (fun y hy => (good y hy).1) (small a)
  obtain ⟨B, _, cb, lb⟩ := thin (E := T.filter fun y => a y ∈ U) b
    (fun y hy => (good y (mem_filter.mp hy).1).2) (small b)
  let D := insert x (U ∪ B)
  have cd : D.card ≤ k*t^95 := by
    have e : 3*(k*t^94) ≤ k*t^95 := boost (a := k) (i := 94) ht (show 3 ≤ 1000 by decide)
    have e' : k*t^95 ≤ k*t^95 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))
    have : 0 < k*t^94 := by positivity
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega))
  apply bad
  refine ⟨D, cd, ((T.filter fun y => a y ∈ U).filter fun y => b y ∈ B),
      (filter_subset _ _).trans ((filter_subset _ _).trans
    (show T ⊆ Y from sdiff_subset)), ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < t^32*t^32 by positivity)
    simp only [mul_assoc (t^32) (t^32)]
    apply le_trans _ ((large.trans lu).trans (Nat.mul_le_mul_left _ lb))
    rw [show t^32*(t^32*(k^2*t^115))=k^2*t^179 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))
  intro y hy
  obtain ⟨hy, hb⟩ := mem_filter.mp hy
  obtain ⟨hy, ha⟩ := mem_filter.mp hy
  have m₁ : a y ∈ P ∪ D := mem_union_right _ (mem_insert_of_mem (mem_union_left _ ha))
  have m₂ : b y ∈ P ∪ D := mem_union_right _ (mem_insert_of_mem (mem_union_right _ hb))
  have m₃ : x ∈ P ∪ D := mem_union_right _ (mem_insert_self _ _)
  have e := ((eq y (mem_sdiff.mp hy).1).eq.up (Q := P ∪ D) subset_union_left le_rfl).plus
    (((unit m₁).plus (unit m₂)).minus (unit m₃))
  rwa [show x+y-(a y+b y)+(a y+b y-x)=y by abel] at e

structure Chain (V P Y Z : Finset G) (r : ℕ) (x : G)
    (u v : G → G) (w s : G → G → G) : Prop where
  sub : Z ⊆ Y
  first : ∀ y ∈ Z, Pair V P r x y (u y) (v y)
  next : ∀ y ∈ Z, ∀ z ∈ Y, Pair V P r (u y) z (w y z) (s y z)

lemma Chain.swap (c : Chain V P Y Z r x u v w s) : Chain V P Y Z r x u v s w :=
  ⟨c.sub, c.first, fun y hy z hz => (c.next y hy z hz).swap⟩

lemma Board.joint (h : Board V P Y r k t) (c : Chain V P Y Z r x u v w s)
    (z) (hz : z ∈ Y) (a b : G) :
    (Z.filter fun y => w y z = a ∧ s y z = b).card ≤ k*t^108 := by
  apply le_trans _ (h.few (a+b-(x+z)))
  apply card_le_card
  intro y hm
  obtain ⟨hy, rfl, rfl⟩ := mem_filter.mp hm
  have f := c.first y hy
  have e := f.eq.plus (c.next y hy z hz).eq
  rw [show x+y-(u y+v y)+(u y+z-(w y z+s y z)) =
      y-v y-(w y z+s y z-(x+z)) by abel] at e
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨h.sub (c.sub hy), v y,
      f.right, f.nr, e.up Subset.rfl⟩, c.sub hy⟩

def packed (Z Y W : Finset G) (w s : G → G → G) (k t : ℕ) :=
  Y.filter fun z => ∃ b, k*t^131 ≤ (Z.filter fun y => w y z ∈ W ∧ s y z = b).card

theorem Board.packed_small (h : Board V P Y r k t) (c : Chain V P Y Z r x u v w s)
    (small : W.card ≤ k*t^111) : (packed Z Y W w s k t).card ≤ k^2*t^198 := by
  have ht := h.big
  have tp : 1 ≤ t := by omega
  have kp := h.pos
  let I := packed Z Y W w s k t
  by_cases wn : W.Nonempty
  case neg =>
    have e : I = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨_, b, hb⟩ := mem_filter.mp hz
      have : 0 < k*t^131 := by positivity
      simp [not_nonempty_iff_eq_empty.mp wn] at hb
      omega
    rw [show packed Z Y W w s k t = ∅ from e, card_empty]; omega
  choose! b hb using fun z (hz : z ∈ I) => (mem_filter.mp hz).2
  let E := fun z => Z.filter fun y => w y z ∈ W ∧ s y z = b z
  have rows (z) (hz : z ∈ I) :
      Row (E z) id (fun y => w y z) V 1 (k*t^108) (k*t^131) := by
    refine ⟨hb z hz, fun y hy => h.sub (c.sub (mem_filter.mp hy).1), ?_, ?_, fun _ _ _ _ e _ => e⟩
    · exact fun a => card_le_one.mpr fun _ h₁ _ h₂ =>
        (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
    intro a
    apply le_trans _ (h.joint c z (mem_filter.mp hz).1 a (b z))
    apply card_le_card
    intro y hy
    obtain ⟨hy, e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1, e, (mem_filter.mp hy).2.2⟩
  have hd : 2*t^21*(k*t^108) ≤ k*t^131 := by
    rw [show 2*t^21*(k*t^108)=2*(k*t^129) by ring]
    exact (boost ht (by decide)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide)))
  have hc : 2*V.card ≤ 2*(k*t^69)*(k*t^131) :=
    (Nat.mul_le_mul_left _ h.upper).trans_eq (by ring)
  have hw : W.card ≤ k*t^90*t^21 := small.trans_eq (by ring)
  obtain ⟨U, _, B, _, cu, cb, hit⟩ := both (h.ne.mono h.sub) wn rows
    (fun _ _ _ hy => (mem_filter.mp hy).2.1) hd hc hw
    ((card_filter_le _ _).trans_lt ((card_le_card h.sub).trans_lt h.log))
  let D := U.image u ∪ B
  have bound : D.card ≤ k*t^92 := by
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (card_image_le.trans cu) cb).trans
    have g : 1 ≤ t^21 := one_le_pow₀ tp
    calc
      _ ≤ t*(2*(2*(k*t^69))*(t^21+t^21))+t*(4*(k*t^90)) := by gcongr
      _ = 12*(k*t^91) := by ring
      _ ≤ k*t^92 := boost ht (by decide)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))
  apply le_trans _ (h.quiet D bound)
  apply card_le_card
  intro z hz
  obtain ⟨y, hy, hu, hw⟩ := hit z hz
  have zy := (mem_filter.mp hz).1
  have a := c.next y (mem_filter.mp hy).1 z zy
  have b₁ : u y ∈ P ∪ D := mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hu))
  have b₂ : w y z ∈ P ∪ D := mem_union_right _ (mem_union_right _ hw)
  refine mem_filter.mpr ⟨h.sub zy, _, a.right, a.nr, ?_⟩
  rw [sub_zero, show z-s y z = (u y+z-(w y z+s y z))+(w y z-u y) by abel]
  exact ((a.eq.up subset_union_left le_rfl).plus ((unit b₂).minus (unit b₁))).up Subset.rfl

def heavy (Z Y W : Finset G) (w : G → G → G) (k t : ℕ) :=
  Y.filter fun z => k^2*t^198 ≤ (Z.filter fun y => w y z ∈ W).card

theorem Board.heavy_small (h : Board V P Y r k t) (c : Chain V P Y Z r x u v w s)
    (bad : ¬Pool P Y r k t) (small : W.card ≤ k*t^111) :
    (heavy Z Y W w k t).card ≤ 2*(k^2*t^198) := by
  have ht := h.big
  have tp : 1 ≤ t := by omega
  have kp := h.pos
  let I := heavy Z Y W w k t \ packed Z Y W w s k t
  have sub : I ⊆ Y := sdiff_subset.trans (filter_subset _ _)
  by_contra! many
  have large : k^2*t^198 ≤ I.card := by
    have le := h.packed_small c small
    have sum : (heavy Z Y W w k t).card ≤ I.card +
        (packed Z Y W w s k t).card := card_le_card_sdiff_add_card
    omega
  let E := fun z => Z.filter fun y => w y z ∈ W
  have rows (z) (hz : z ∈ I) :
      Row (E z) id (fun y => s y z) V 1 (k*t^131) (k^2*t^198) := by
    refine ⟨(mem_filter.mp (mem_sdiff.mp hz).1).2, fun y hy => h.sub (c.sub (mem_filter.mp hy).1),
      fun a => card_le_one.mpr fun _ h₁ _ h₂ =>
        (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm, ?_, fun _ _ _ _ e _ => e⟩
    intro b
    by_contra! hi
    apply (mem_sdiff.mp hz).2
    exact mem_filter.mpr ⟨sub hz, b, by simpa only [E, filter_filter] using hi.le⟩
  have hd : 2*(k*t^66)*(k*t^131) ≤ k^2*t^198 := by
    rw [show 2*(k*t^66)*(k*t^131)=2*(k^2*t^197) by ring]
    exact boost ht (by decide)
  have hc : 2*V.card ≤ 2*t^2*(k^2*t^198) :=
    (Nat.mul_le_mul_left _ h.upper).trans_eq (by ring)
  have hv : V.card ≤ k*t^134*(k*t^66) := h.upper.trans_eq (by ring)
  have ne := h.ne.mono h.sub
  obtain ⟨U, _, B, _, cu, cb, hit⟩ := both ne ne rows
    (fun z hz y hy => (c.next y (mem_filter.mp hy).1 z (sub hz)).right) hd hc hv
    ((card_le_card (sub.trans h.sub)).trans_lt h.log)
  choose! f hf fu fb using hit
  have lowU : U.card ≤ k*t^94 := by
    have g : 1 ≤ k*t^66 := Nat.mul_pos kp (one_le_pow₀ tp)
    calc
      _ ≤ t*(2*(2*t^2)*(k*t^66+1)) := cu
      _ ≤ t*(2*(2*t^2)*(k*t^66+k*t^66)) := by gcongr
      _ = 8*(k*t^69) := by ring
      _ ≤ k*t^70 := boost ht (by decide)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))
  have lowB : B.card ≤ t^42*(k*t^94) := by
    apply cb.trans
    rw [show t*(4*(k*t^134))=4*(k*t^135) by ring]
    exact (boost ht (by decide)).trans_eq (by ring)
  have lowW : W.card ≤ t^17*(k*t^94) := small.trans_eq (by ring)
  obtain ⟨T, _, ct, lt⟩ := thin (E := I) (fun z => s (f z) z) fb lowB
  obtain ⟨R, _, cr, lr⟩ := thin (E := I.filter fun z => s (f z) z ∈ T) (fun z => w (f z) z)
    (fun z hz => (mem_filter.mp (hf z (mem_filter.mp hz).1)).2) lowW
  let D := (U.image u ∪ T) ∪ R
  have bound : D.card ≤ k*t^95 := by
    have le := boost (a := k) (i := 94) ht (show 3 ≤ 1000 by decide)
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans lowU) ct)) cr).trans
    rw [← two_mul, show 2*(k*t^94)+k*t^94=3*(k*t^94) by ring]
    exact le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide)))
  apply bad
  refine ⟨D, bound, ((I.filter fun z => s (f z) z ∈ T).filter fun z => w (f z) z ∈ R),
      (filter_subset _ _).trans ((filter_subset _ _).trans sub), ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < t^42*t^17 by positivity)
    simp only [mul_assoc (t^42) (t^17)]
    apply le_trans _ ((large.trans lt).trans (Nat.mul_le_mul_left _ lr))
    rw [show t^42*(t^17*(k^2*t^115))=k^2*t^174 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))
  intro z hz
  obtain ⟨hz, hw⟩ := mem_filter.mp hz
  obtain ⟨hz, hs⟩ := mem_filter.mp hz
  have hu : u (f z) ∈ P ∪ D := mem_union_right _
    (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (fu z hz))))
  have hm : w (f z) z ∈ P ∪ D := mem_union_right _ (mem_union_right _ hw)
  have hn : s (f z) z ∈ P ∪ D := mem_union_right _ (mem_union_left _ (mem_union_right _ hs))
  have eq := (c.next (f z) (mem_filter.mp (hf z hz)).1 z (sub hz)).eq
  have e := (eq.up (Q := P ∪ D) subset_union_left le_rfl).plus
    (((unit hm).plus (unit hn)).minus (unit hu))
  rwa [show u (f z)+z-(w (f z) z+s (f z) z)+(w (f z) z+s (f z) z-u (f z))=z by abel] at e

end
end Green27.Catch
