/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.Repeated
/-! If no large pool exists, the two substitutions have small joint fibres. -/
@[expose] public section

namespace Green27.Catch
open Finset Half
open scoped Pointwise Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
set_option exponentiation.threshold 600

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {Z Y V P W : Finset G} {k t r : ℕ} {x : G} {u v : G → G} {w s : G → G → G}

def common (Z Y : Finset G) (w : G → G → G) (k t : ℕ) :=
  popular (Z ×ˢ Y) (Function.uncurry w) (k^3*t^289)

def side (Z Y : Finset G) (w s : G → G → G) (k t : ℕ) :=
  (Z ×ˢ Y).filter fun p => w p.1 p.2 ∉ common Z Y w k t ∧ s p.1 p.2 ∉ common Z Y s k t ∧
    s p.1 p.2 ∉ popular Z (fun y => s y p.2) (k^2*t^182)

lemma Board.side_large (h : Board V P Y r k t) (c : Chain V P Y Z r x u v w s)
    (size : 10*(k^2*t^198) ≤ Z.card) (bad : ¬Pool P Y r k t) :
    k^4*t^396 ≤ (side Z Y w s k t).card ∨ k^4*t^396 ≤ (side Z Y s w k t).card := by
  have ht := h.big
  have tp : 1 ≤ t := by omega
  have kp := h.pos
  have zy := (card_le_card (c.sub.trans h.sub)).trans h.upper
  have small (f : G → G → G) : (common Z Y f k t).card ≤ k*t^111 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k^3*t^289 by positivity)
    apply (size_pop _ _ _).trans
    rw [card_product]
    exact (Nat.mul_le_mul zy ((card_le_card h.sub).trans h.upper)).trans_eq (by ring)
  let F := fun f => heavy Z Y (common Z Y f k t) f k t
  let I := Y \ (F w ∪ F s)
  have large : k^2*t^198 ≤ I.card := by
    have l : Y.card ≤ I.card + (F w ∪ F s).card := card_le_card_sdiff_add_card
    have b := (card_union_le (F w) (F s)).trans
      (Nat.add_le_add (h.heavy_small c bad (small w)) (h.heavy_small c.swap bad (small s)))
    have := h.enough
    omega
  let L := side Z Y w s k t
  let R := side Z Y s w k t
  have row (z) (hz : z ∈ I) :
      2*(k^2*t^198) ≤ ((L ∪ R).filter fun p => p.2 = z).card := by
    obtain ⟨zy', out⟩ := mem_sdiff.mp hz
    let A := fun f : G → G → G => Z.filter fun y => f y z ∈ common Z Y f k t
    let T := fun f : G → G → G => popular Z (fun y => f y z) (k^2*t^182)
    have count (f) : (T f).card ≤ t^18 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < k^2*t^182 by positivity)
      exact (size_pop _ _ _).trans (zy.trans_eq (by ring))
    let B := Z.filter fun y => (w y z, s y z) ∈ T w ×ˢ T s
    have bc : B.card ≤ k^2*t^198 := by
      have dd (p : G × G) : (Z.filter fun y => (w y z, s y z) = p).card ≤ k*t^108 := by
        rcases p with ⟨a, b⟩
        simpa only [Prod.mk.injEq] using h.joint c z zy' a b
      apply (restrict_count dd (T w ×ˢ T s)).trans
      rw [card_product]
      calc
        _ ≤ t^18*t^18*(k*t^108) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (count w) (count s))
        _ = k*t^144 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
            (Nat.pow_le_pow_right tp (by decide))
    have aw : (A w).card < k^2*t^198 := lt_of_not_ge fun hi =>
      out (mem_union_left _ (mem_filter.mpr ⟨zy', hi⟩))
    have as' : (A s).card < k^2*t^198 := lt_of_not_ge fun hi =>
      out (mem_union_right _ (mem_filter.mpr ⟨zy', hi⟩))
    let D := A w ∪ A s ∪ B
    have cd := (card_union_le (A w ∪ A s) B).trans
      (Nat.add_le_add_right (card_union_le (A w) (A s)) _)
    have a : Z.card ≤ (Z \ D).card + D.card := card_le_card_sdiff_add_card
    have b : 2*(k^2*t^198) ≤ (Z \ D).card := by unfold D at *; omega
    apply b.trans
    apply card_le_card_of_injOn (fun y => (y, z))
    · intro y hy
      obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
      have ow : w y z ∉ common Z Y w k t := fun e =>
        hn (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy, e⟩)))
      have os : s y z ∉ common Z Y s k t := fun e =>
        hn (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy, e⟩)))
      refine mem_filter.mpr ⟨?_, rfl⟩
      by_cases e : s y z ∈ T s
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hy, zy'⟩, os, ow, fun a =>
          hn (mem_union_right _ (mem_filter.mpr ⟨hy, mem_product.mpr ⟨a, e⟩⟩))⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hy, zy'⟩, ow, os, e⟩)
    · exact fun _ _ _ _ e => congrArg Prod.fst e
  have bound : 2*(k^4*t^396) ≤ L.card+R.card := by
    calc
      _ = k^2*t^198 * (2*(k^2*t^198)) := by ring
      _ ≤ I.card * (2*(k^2*t^198)) := Nat.mul_le_mul_right _ large
      _ = ∑ _ ∈ I, 2*(k^2*t^198) := by simp
      _ ≤ ∑ z ∈ I, ((L ∪ R).filter fun p => p.2 = z).card := sum_le_sum row
      _ ≤ (L ∪ R).card := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
      _ ≤ _ := card_union_le _ _
  change k^4*t^396 ≤ L.card ∨ k^4*t^396 ≤ R.card
  omega

structure Sample (V P : Finset G) (r k t : ℕ) (x : G) (E : Finset (G × G))
    (v : G → G) (w s : G → G → G) : Prop where
  many : k^4*t^396 ≤ E.card
  sub : E ⊆ V ×ˢ V
  words : ∀ p ∈ E, v p.1 ∈ V ∧ w p.1 p.2 ∈ V ∧ s p.1 p.2 ∈ V ∧
    Cost P (8*r) (x-((v p.1+w p.1 p.2)-(p.1+p.2-s p.1 p.2)))
  vl : ∀ a, (E.filter fun p => v p.1 = a).card ≤ k^3*t^289
  wl : ∀ a, (E.filter fun p => w p.1 p.2 = a).card ≤ k^3*t^289
  sl : ∀ a, (E.filter fun p => s p.1 p.2 = a).card ≤ k^3*t^289
  vw : ∀ a b, (E.filter fun p => v p.1 = a ∧ w p.1 p.2 = b).card ≤ k^2*t^182
  ys : ∀ a b, (E.filter fun p => p.1 = a ∧ s p.1 p.2 = b).card ≤ k*t^108
  zs : ∀ a b, (E.filter fun p => p.2 = a ∧ s p.1 p.2 = b).card ≤ k^2*t^182

lemma Board.of_side (h : Board V P Y r k t) (c : Chain V P Y Z r x u v w s)
    (vl : ∀ a, (Z.filter fun y => v y = a).card ≤ k*t^74)
    (size : k^4*t^396 ≤ (side Z Y w s k t).card) :
    Sample V P r k t x (side Z Y w s k t) v w s := by
  let E := side Z Y w s k t
  have sub : E ⊆ Z ×ˢ Y := filter_subset _ _
  have first (p) (hp : p ∈ E) := (mem_product.mp (sub hp)).1
  have second (p) (hp : p ∈ E) := (mem_product.mp (sub hp)).2
  refine ⟨size, sub.trans (product_subset_product (c.sub.trans h.sub) h.sub), ?_, ?_,
    low (f := Function.uncurry w) sub (fun _ hp => (mem_filter.mp hp).2.1),
    low (f := Function.uncurry s) sub (fun _ hp => (mem_filter.mp hp).2.2.1), ?_, ?_, ?_⟩
  · rintro ⟨y, z⟩ hp
    have a := c.first y (first _ hp)
    have b := c.next y (first _ hp) z (second _ hp)
    refine ⟨a.right, b.left, b.right, ?_⟩
    have e := a.eq.plus b.eq
    dsimp
    rw [show x-((v y+w y z)-(y+z-s y z))=x+y-(u y+v y)+(u y+z-(w y z+s y z)) by abel]
    exact e.up Subset.rfl
  · intro a
    apply le_trans (b := ((Z.filter fun y => v y = a) ×ˢ Y).card)
    · exact card_le_card fun p hp => mem_product.mpr
        ⟨mem_filter.mpr ⟨first p (mem_filter.mp hp).1,
            (mem_filter.mp hp).2⟩, second p (mem_filter.mp hp).1⟩
    rw [card_product]
    have tp : 1 ≤ t := by have := h.big; omega
    exact (Nat.mul_le_mul (vl a) ((card_le_card h.sub).trans h.upper)).trans
      ((show k*t^74*(k^2*t^200)=k^3*t^274 by ring).le.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))))
  · intro a b
    let T := E.filter fun p => v p.1 = a ∧ w p.1 p.2 = b
    let R := Z.filter fun y => v y = a
    have into : ∀ p ∈ T, p.1 ∈ R := fun p hp => mem_filter.mpr
      ⟨first p (mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
    have bound (y) (hy : y ∈ R) : (T.filter fun p => p.1 = y).card ≤ k*t^108 := by
      apply le_trans _ (h.degree (c.next y (mem_filter.mp hy).1) b)
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨y', z⟩ hm
        obtain ⟨hp, rfl⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨second _ (mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
      · exact fun _ h₁ _ h₂ e => Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) e
    change T.card ≤ _
    rw [card_eq_sum_card_fiberwise into]
    apply le_trans (sum_le_card_nsmul _ _ _ bound)
    rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (vl a)).trans_eq (by ring)
  · intro a b
    by_cases ha : a ∈ Z
    · apply le_trans _ (h.degree (fun z hz => (c.next a ha z hz).swap) b)
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨y, z⟩ hm
        obtain ⟨hp, rfl, e⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨second _ hp, e⟩
      · exact fun _ h₁ _ h₂ e => Prod.ext ((mem_filter.mp h₁).2.1.trans
          (mem_filter.mp h₂).2.1.symm) e
    apply le_trans (b := 0) _ (Nat.zero_le _)
    apply le_of_eq
    rw [card_eq_zero]
    exact eq_empty_of_forall_notMem fun p hp => ha
        ((mem_filter.mp hp).2.1 ▸ first _ (mem_filter.mp hp).1)
  intro a b
  let R := Z.filter fun y => s y a ∉ popular Z (fun y => s y a) (k^2*t^182)
  have le : (R.filter fun y => s y a = b).card ≤ k^2*t^182 :=
    low (f := fun y => s y a) (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2) b
  apply le_trans _ le
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨y, z⟩ hm
    obtain ⟨hp, rfl, e⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨first _ hp, (mem_filter.mp hp).2.2.2⟩, e⟩
  · exact fun _ h₁ _ h₂ e => Prod.ext e ((mem_filter.mp h₁).2.1.trans (mem_filter.mp h₂).2.1.symm)

theorem Board.sample (h : Board V P Y r k t) (bad : ¬Pool P Y r k t) (hx : x ∈ V) :
    ∃ E v w s, Sample V P r k t x E v w s := by
  obtain ⟨u, v, Z, sub, large, e, vl⟩ := h.first bad hx
  choose! w s next using fun y hy => h.row (e y hy).left
  have c : Chain V P Y Z r x u v w s := ⟨sub, e, next⟩
  rcases h.side_large c large bad with d|d
  · exact ⟨_, _, _, _, h.of_side c vl d⟩
  exact ⟨_, _, _, _, h.of_side c.swap vl d⟩

end
end Green27.Catch
