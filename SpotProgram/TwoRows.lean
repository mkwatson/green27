/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.Catch
public import SpotProgram.CoverFibres

/-! Projected NUS rows and simultaneous selection of both outputs. -/
@[expose] public section

namespace Green27.Catch
open Finset Half Tableaux Cover
open scoped Pointwise Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A Y V P Q : Finset G} {k t r p : ℕ} {x y : G}

def Quiet (V P : Finset G) (r k t : ℕ) :=
  ∀ Q : Finset G, Q.card ≤ k*t^92 →
    (Near V (P ∪ Q) (12*r+10) 0).card ≤ k^2*t^198

structure Board (V P Y : Finset G) (r k t : ℕ) : Prop where
  big : 1000 ≤ t
  pos : 1 ≤ k
  upper : V.card ≤ k^2*t^200
  many : k^2*t^199 ≤ Y.card
  log : V.card < 2^t
  sub : Y ⊆ V
  quiet : Quiet V P r k t
  apart : ∀ y ∈ Y, ∀ z ∈ V, Cost P (8*r) (y-z) → y=z
  few : ∀ d, (Near V P (8*r) d ∩ Y).card ≤ k*t^108
  exit : ∀ x ∈ V, ∀ y ∈ Y, ∃ u v, u ∈ V ∧ v ∈ V ∧ u ≠ y ∧ v ≠ y ∧
    Cost P (4*r) (x+y-(u+v))

lemma clean [Fintype G] (ht : 1000 ≤ t) (hk : 1 ≤ k)
    (lower : 2*(k^2*t^199) ≤ V.card) (size : V.card ≤ k^2*t^200)
    (lg : V.card < 2^t) (st : Quiet V P r k t)
    (ex : ∀ x ∈ V, ∀ y ∈ V, ∃ u v, u ∈ V ∧ v ∈ V ∧ u ≠ y ∧ v ≠ y ∧
      Cost P (4*r) (x+y-(u+v))) :
    ∃ Y, Board V P Y r k t := by
  have tp : 1 ≤ t := by omega
  have kp : 0 < k := hk
  let F := fun M : Finset G => M.biUnion (Near V P (8*r))
  have sub (M) : F M ⊆ V := biUnion_subset.mpr (fun _ _ => filter_subset _ _)
  obtain ⟨M, _, hm, hu⟩ := select_budget univ (fun M => (F M).card) (k*t^108) 1
  rw [one_mul] at hm
  have small : M.card ≤ k*t^92 := Nat.le_of_mul_le_mul_left
    (hm.trans ((card_le_card (sub M)).trans (size.trans_eq (by ring)))) (by positivity)
  let Z := Near V (P ∪ M) (12*r+10) 0
  have bound : Z.card ≤ k^2*t^198 := st M
    small
  have inc : F M ⊆ Z := by
    intro y hy
    obtain ⟨d, hd, h⟩ := mem_biUnion.mp hy
    obtain ⟨yv, a, av, ne, e⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨yv, a, av, ne, ?_⟩
    rw [sub_zero, ← sub_add_cancel (y-a) d]
    exact ((e.up (Q := P ∪ M) subset_union_left le_rfl).plus
      (unit (mem_union_right _ hd))).up Subset.rfl
  let Y := V \ Z
  have apart (y) (hy : y ∈ Y) (z) (hz : z ∈ V) (he : Cost P (8*r) (y-z)) : y=z := by
    by_contra ne
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, z, hz, Ne.symm ne, by
      rw [sub_zero]; exact he.up subset_union_left⟩)
  refine ⟨Y, ht, hk, size, ?_, lg, sdiff_subset, st, apart, ?_, ?_⟩
  · have sum := card_sdiff_add_card_eq_card (show Z ⊆ V from filter_subset _ _)
    have := bound.trans (Nat.mul_le_mul_left (k^2)
        (Nat.pow_le_pow_right tp (show 198 ≤ 199 by decide)))
    unfold Y
    omega
  · intro w
    have h := hu {w} (subset_univ _)
    have le : F M ⊆ F (M ∪ {w}) := by
      intro y hy
      obtain ⟨d, hd, e⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨d, mem_union_left _ hd, e⟩
    rw [one_mul, card_singleton, mul_one, ← card_sdiff_of_subset le] at h
    apply le_trans _ h
    apply card_le_card
    intro z hz
    obtain ⟨zw, zv⟩ := mem_inter.mp hz
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, mem_union_right _ (mem_singleton_self _), zw⟩,
      fun bad => (mem_sdiff.mp zv).2 (inc bad)⟩
  exact fun x hx y hy => ex x hx y (mem_sdiff.mp hy).1

def Pool (P Y : Finset G) (r k t : ℕ) :=
  ∃ Q : Finset G, Q.card ≤ k*t^95 ∧
    ∃ Z ⊆ Y, k^2*t^115 ≤ Z.card ∧ ∀ z ∈ Z, Cost (P ∪ Q) (4*r+3) z

structure Pair (V P : Finset G) (r : ℕ) (x y a b : G) : Prop where
  left : a ∈ V
  right : b ∈ V
  nl : a ≠ y
  nr : b ≠ y
  eq : Cost P (4*r) (x+y-(a+b))

lemma Pair.swap {a b : G} (h : Pair V P r x y a b) : Pair V P r x y b a :=
  ⟨h.right, h.left, h.nr, h.nl, by rw [add_comm b]; exact h.eq⟩

variable {u v : G → G}

lemma Board.ne (h : Board V P Y r k t) : Y.Nonempty := by
  have : 0 < k := h.pos
  have : 0 < t := by have := h.big; omega
  exact card_pos.mp (lt_of_lt_of_le (by positivity) h.many)

lemma Board.row (h : Board V P Y r k t) (hx : x ∈ V) :
    ∃ u v : G → G, ∀ y ∈ Y, Pair V P r x y (u y) (v y) := by
  choose! u v hu hv nu nv e using h.exit x hx
  exact ⟨u, v, fun y hy => ⟨hu y hy, hv y hy, nu y hy, nv y hy, e y hy⟩⟩

lemma Board.degree (h : Board V P Y r k t)
    (e : ∀ y ∈ Y, Pair V P r x y (u y) (v y)) (a : G) :
    (Y.filter fun y => u y = a).card ≤ k*t^108 := by
  apply le_trans _ (h.few (a-x))
  apply card_le_card
  intro y hmem
  obtain ⟨hy, rfl⟩ := mem_filter.mp hmem
  have b := e y hy
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨h.sub hy, v y, b.right, b.nr, by
    rw [show y-v y-(u y-x) = x+y-(u y+v y) by abel]
    exact b.eq.up Subset.rfl⟩, hy⟩

theorem Board.cover (h : Board V P Y r k t) (pool : Pool P Y r k t) :
    ∃ Q B : Finset G, Q.card ≤ k*t^95 ∧ B.card ≤ k*t^197 ∧
      Covers V (B+B) (P ∪ Q) (8*r+3) := by
  obtain ⟨Q, cq, Z, zy, sz, cost⟩ := pool
  choose! a b e using fun x (hx : x ∈ V) => h.row hx
  have rows (x) (hx : x ∈ V) :
      Row Z (a x) (b x) V (k*t^108) (k*t^108) (k^2*t^115) := by
    refine ⟨sz, fun y hy => (e x hx y (zy hy)).left, ?_, ?_, ?_⟩
    · exact fun u => (card_le_card (filter_subset_filter _ zy)).trans (h.degree (e x hx) u)
    · exact fun u => (card_le_card (filter_subset_filter _ zy)).trans
        (h.degree (u := b x) (v := a x) (fun y hy => (e x hx y hy).swap) u)
    intro y hy z hz ha hb
    have eq := (e x hx y (zy hy)).eq.minus (e x hx z (zy hz)).eq
    rw [ha, hb, show x+y-(a x z+b x z)-(x+z-(a x z+b x z))=y-z by abel] at eq
    exact h.apart y (zy hy) z (h.sub (zy hz)) (eq.up Subset.rfl)
  have ht := h.big
  have tp : 1 ≤ t := by omega
  have ne := h.ne.mono h.sub
  have hd : 2*(k*t^6)*(k*t^108) ≤ k^2*t^115 := by
    calc
      _ ≤ t*(k*t^6)*(k*t^108) := by gcongr; omega
      _ = _ := by ring
  have hc : 2*V.card ≤ (2*t^85)*(k^2*t^115) :=
    (Nat.mul_le_mul_left _ h.upper).trans_eq (by ring)
  have hb : V.card ≤ k*t^194*(k*t^6) := h.upper.trans_eq (by ring)
  obtain ⟨U, _, W, _, cu, cw, hit⟩ := both (I := V) (E := fun _ => Z) (f := a) (g :=
      b) ne ne rows (fun x hx y hy => (e x hx y (zy hy)).right)
    hd hc hb h.log
  refine ⟨Q, U ∪ W, cq, (card_union_le _ _).trans ((Nat.add_le_add cu cw).trans ?_), ?_⟩
  · have le : k*t^6 ≤ k*t^108 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))
    calc
      _ ≤ t*(2*(2*t^85)*(k*t^108+k*t^108)) + t*(4*(k*t^194)) := by gcongr
      _ = 8*(k*t^194)+4*(k*t^195) := by ring
      _ ≤ 12*(k*t^195) := by
        have := Nat.mul_le_mul_left k (Nat.pow_le_pow_right tp (show 194 ≤ 195 by decide))
        omega
      _ ≤ t*(k*t^195) := Nat.mul_le_mul_right _ (by omega)
      _ = k*t^196 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))
  intro x hx
  obtain ⟨y, hy, ha, hb⟩ := hit x hx
  refine ⟨_, add_mem_add (mem_union_left _ ha) (mem_union_right _ hb), ?_⟩
  rw [show x-(a x y+b x y)= (x+y-(a x y+b x y))-y by abel]
  exact (((e x hx y (zy hy)).eq.up subset_union_left le_rfl).minus (cost y hy)).up Subset.rfl

end
end Green27.Catch
