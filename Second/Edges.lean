/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Digits

@[expose] public section

/-!
# Recovering a pair of edges

`rectangle` excludes the second matching of two sources with two targets.
Theorem `recover` determines a pair of disjoint edges up to order.
-/

namespace Green27.Second.Cycle

open HFold (quotient lowerDigit)
open Finset
open scoped Pointwise Classical
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {N p i j : ℕ} {e f : Edge} {u v : Pair} (P : Plan N)

/-- Starting index of the chord ending at `i`. -/
def back (P : Plan N) (i : ℕ) := if P.a < i then i - P.a else i + N - P.a

/-- Edges of the cyclic shift by the chosen gap. -/
def chords (P : Plan N) : Finset Edge := (Icc 1 N).image (fun i => (i, endpoint P i))

/-- Edges from zero to the negative path. -/
def minus (P : Plan N) : Finset Edge := (Icc 1 P.k).image (fun i => (0, P.negativeIndex i))

/-- Edges from the positive path to zero. -/
def plus (P : Plan N) : Finset Edge := (Icc 1 P.l).image (fun i => (P.positiveIndex i, 0))

/-- All edges incident to zero. -/
def extra (P : Plan N) := minus P ∪ plus P

/-- Chords and both paths, without the central interval. -/
def edges (P : Plan N) := chords P ∪ extra P

lemma endprops (lo : 1 ≤ i) (hi : i ≤ N) :
    1 ≤ endpoint P i ∧ endpoint P i ≤ N ∧ endpoint P i ≠ i ∧ back P (endpoint P i) = i := by
  have := P.large
  have := P.width
  unfold back endpoint
  split_ifs <;> omega

lemma mono_y {i j : ℕ} (g : i < j) : P.negativeIndex i < P.negativeIndex j := by
  have t := Nat.mul_le_mul_right P.a (Nat.add_le_add g.le (min_le_min g.le (le_refl P.d)))
  unfold Plan.negativeIndex
  omega

lemma mono_w {i j : ℕ} (g : i < j) : P.positiveIndex i < P.positiveIndex j := by
  have t := Nat.mul_le_mul_right P.a (min_le_min g.le (le_refl P.e))
  have m := Nat.mul_le_mul_left (j - i) (show 2 ≤ P.a by have := P.width; omega)
  rw [mul_two, Nat.sub_mul j i P.a] at m
  have h := Nat.mul_le_mul_right P.a g.le
  have t0 : i ≤ i * P.a := Nat.le_mul_of_pos_right _ (by have := P.width; omega)
  unfold Plan.positiveIndex
  rw [Nat.add_mul, Nat.add_mul]
  omega

lemma aux_count : (extra P).card = P.a := by
  have di : Disjoint (minus P) (plus P) := by
    apply disjoint_left.mpr
    intro z h k
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    obtain ⟨j, hj, e⟩ := mem_image.mp k
    have r := congrArg Prod.fst e
    change P.positiveIndex j = 0 at r
    have := (P.positive_bounds (mem_Icc.mp hj).2).1
    have := (mem_Icc.mp hj).1
    omega
  have y : (minus P).card = P.k := by
    unfold minus
    rw [card_image_of_injective, Nat.card_Icc, Nat.add_sub_cancel]
    exact fun i j e => (show StrictMono P.negativeIndex from fun _ _ h => mono_y P h).injective
      (congrArg Prod.snd e)
  have w : (plus P).card = P.l := by
    unfold plus
    rw [card_image_of_injective, Nat.card_Icc, Nat.add_sub_cancel]
    exact fun i j e => (show StrictMono P.positiveIndex from fun _ _ h => mono_w P h).injective
      (congrArg Prod.fst e)
  rw [extra, card_union_of_disjoint di, y, w, P.count]

lemma aux_zero (h : e ∈ extra P) : e.1 = 0 ∨ e.2 = 0 := by
  rcases mem_union.mp h with v | v <;> obtain ⟨_, _, rfl⟩ := mem_image.mp v
  · exact .inl rfl
  exact .inr rfl

lemma is_extra (h : e ∈ edges P) (z : e.1 = 0 ∨ e.2 = 0) : e ∈ extra P := by
  rcases mem_union.mp h with v | v
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp v
    obtain ⟨l, u⟩ := mem_Icc.mp hi
    have := (endprops P l u).1
    dsimp at z; omega
  exact v

lemma edge_count : (edges P).card = N + P.a := by
  have di : Disjoint (chords P) (extra P) := by
    apply disjoint_left.mpr
    intro e f h
    have z := aux_zero P h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp f
    obtain ⟨l, u⟩ := mem_Icc.mp hi
    have := (endprops P l u).1
    dsimp at z; omega
  rw [edges, card_union_of_disjoint di, aux_count, chords,
    card_image_of_injective _ (fun i j e => congrArg Prod.fst e), Nat.card_Icc, Nat.add_sub_cancel]

lemma edge_info (h : e ∈ edges P) :
    bounded N e ∧ e.1 ≠ e.2 ∧
    (e.1 ≠ 0 → e.2 ≠ 0 → e.2 = endpoint P e.1 ∧ e.1 = back P e.2) := by
  unfold bounded
  rcases mem_union.mp h with v | v
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp v
    obtain ⟨l, t⟩ := mem_Icc.mp hi
    obtain ⟨_, le, n, b⟩ := endprops P l t
    exact ⟨⟨t, le⟩, n.symm, fun _ _ => ⟨rfl, b.symm⟩⟩
  rcases mem_union.mp v with g | g <;> obtain ⟨i, hi, rfl⟩ := mem_image.mp g <;>
    obtain ⟨l, t⟩ := mem_Icc.mp hi
  · have b := P.negative_bounds t
    dsimp; omega
  have b := P.positive_bounds t
  dsimp; omega

lemma inside (p : ℕ) (h : e ∈ edges P) : (value P p e : ZMod p) ∈ P.seed p := by
  rcases mem_union.mp h with v | v
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp v
    obtain ⟨l, t⟩ := mem_Icc.mp hi
    have y := (endprops P l t).1
    simp only [value, ite_eq_right (show ¬(i = 0 ∨ endpoint P i = 0) by omega)]
    exact P.chord_mem l t
  rcases mem_union.mp v with g | g <;> obtain ⟨i, hi, rfl⟩ := mem_image.mp g <;>
    obtain ⟨l, t⟩ := mem_Icc.mp hi
  · simpa [value, lowerDigit, quotient] using P.negative_mem (p := p) l t
  simpa [value, quotient] using P.positive_mem (p := p) l t

lemma rectangle {a b c d : ℕ} (ne : a ≠ c) (nd : b ≠ d)
    (ab : (a, b) ∈ edges P) (ad : (a, d) ∈ edges P)
    (cb : (c, b) ∈ edges P) (cd : (c, d) ∈ edges P) : False := by
  have get (x y : ℕ) (h : (x, y) ∈ edges P) :
      x ≠ y ∧ (x ≠ 0 → y ≠ 0 → y = endpoint P x ∧ x = back P y) := (edge_info P h).2
  have f := get a b ab
  have g := get a d ad
  have j := get c b cb
  have k := get c d cd
  grind

/-- Ordered pairs of edges with four distinct endpoints. -/
noncomputable def proper (P : Plan N) := (edges P ×ˢ edges P).filter clean

/-- The residue of a proper pair determines the two edges up to order. -/
lemma recover (lo : 27 ≤ quotient p N) (h : u ∈ proper P) (k : v ∈ proper P)
    (eq : (total P p u : ZMod p) = total P p v) : v = u ∨ v = u.swap := by
  obtain ⟨h, c⟩ := mem_filter.mp h
  obtain ⟨k, d⟩ := mem_filter.mp k
  obtain ⟨h1, h2⟩ := mem_product.mp h
  obtain ⟨k1, k2⟩ := mem_product.mp k
  have a := (edge_info P h1).1
  have b := (edge_info P h2).1
  have f := (edge_info P k1).1
  have g := (edge_info P k2).1
  have same := identify P lo ⟨a, b⟩ ⟨f, g⟩ eq
  have s := same_two c.1 d.1 a.1 b.1 f.1 g.1 (fun j l r => by
    rw [← digit_pos c, ← digit_pos d, decode c d same l r])
  have t := same_two c.2.1 d.2.1 a.2 b.2 f.2 g.2 (fun j l r => by
    rw [← digit_neg c, ← digit_neg d, decode c d same l r])
  rcases u with ⟨⟨a, b⟩, ⟨e, f⟩⟩
  rcases v with ⟨⟨r, s'⟩, ⟨t', z⟩⟩
  dsimp at s t h1 h2 k1 k2
  rcases s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl rfl
  · exact (rectangle P c.1 c.2.1 h1 k1 k2 h2).elim
  · exact (rectangle P c.1 c.2.1 h1 k2 k1 h2).elim
  exact .inr rfl

end Green27.Second.Cycle
