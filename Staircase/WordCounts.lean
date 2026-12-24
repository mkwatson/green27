/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.Triples
public import SpotProgram.SparseSample

@[expose] public section

open Finset Green27.Walk
open scoped Pointwise Classical
namespace Green27.Catch
open M4 Half
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
set_option exponentiation.threshold 700

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {V P Y : Finset G} {E : Finset (G × G)} {k t r : ℕ}
  {x : G} {v : G → G} {w s : G → G → G}

lemma Sample.counts (a : Sample V P r k t x E v w s) (h : Board V P Y r k t) :
    Three (E ×ˢ V) (fun p => p.1.1) (fun p => p.1.2) (fun p => s p.1.1 p.1.2) k t ∧
    Three (E ×ˢ V) (fun p => v p.1.1) (fun p => w p.1.1 p.1.2) Prod.snd k t := by
  have ht : 1 ≤ t := by have := h.big; omega
  have hk := h.pos
  have one : 1 ≤ k^2*t^182 := Nat.mul_pos (one_le_pow₀ hk) (one_le_pow₀ ht)
  have up : V.card ≤ k^3*t^289 := h.upper.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right hk (by decide)) (Nat.pow_le_pow_right ht (by decide)))
  have singular (f : G × G → G) (d : ∀ b, (E.filter fun p => f p=b).card ≤ k^3*t^289) :
      One (E ×ˢ V) (fun p => f p.1) k t := by
    intro b
    apply le_trans (b := ((E.filter fun p => f p=b) ×ˢ V).card)
    · exact card_le_card (by
        intro p hp
        obtain ⟨hp, he⟩ := mem_filter.mp hp
        obtain ⟨he', hv⟩ := mem_product.mp hp
        exact mem_product.mpr ⟨mem_filter.mpr ⟨he', he⟩, hv⟩)
    rw [card_product]
    exact (Nat.mul_le_mul (d b) h.upper).trans_eq (by ring)
  have pair (f g : G × G → G) (d : ∀ b c, (E.filter fun p => f p=b ∧ g p=c).card ≤ k^2*t^182) :
      Two (E ×ˢ V) (fun p => f p.1) (fun p => g p.1) k t := by
    intro b c
    apply le_trans (b := ((E.filter fun p => f p=b ∧ g p=c) ×ˢ V).card)
    · apply card_le_card
      intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      obtain ⟨he', hv⟩ := mem_product.mp hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨he', he⟩, hv⟩
    rw [card_product]
    exact (Nat.mul_le_mul (d b c) h.upper).trans_eq (by ring)
  have pad (f : G × G → G) (d : ∀ b, (E.filter fun p => f p=b).card ≤ k^3*t^289) :
      Two (E ×ˢ V) (fun p => f p.1) Prod.snd k t := by
    intro b c
    apply le_trans _ ((d b).trans (Nat.mul_le_mul (Nat.pow_le_pow_right hk (by decide))
      (Nat.pow_le_pow_right ht (by decide))))
    apply card_le_card_of_injOn Prod.fst
    · exact fun p hp => mem_filter.mpr ⟨(mem_product.mp
        (mem_filter.mp hp).1).1, (mem_filter.mp hp).2.1⟩
    exact fun _ ha _ hb e => Prod.ext e ((mem_filter.mp ha).2.2.trans (mem_filter.mp hb).2.2.symm)
  constructor
  · refine ⟨singular Prod.fst ?_, singular Prod.snd ?_, singular (Function.uncurry s) a.sl,
      pair Prod.fst Prod.snd ?_, pair Prod.fst (Function.uncurry s) ?_,
      pair Prod.snd (Function.uncurry s) a.zs, ?_⟩
    · intro b
      apply le_trans _ up
      apply card_le_card_of_injOn Prod.snd
      · exact fun _ hp => (mem_product.mp (a.sub (mem_filter.mp hp).1)).2
      exact fun _ ha _ hb e => Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
    · intro b
      apply le_trans _ up
      apply card_le_card_of_injOn Prod.fst
      · exact fun _ hp => (mem_product.mp (a.sub (mem_filter.mp hp).1)).1
      exact fun _ ha _ hb e => Prod.ext e ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    · exact fun _ _ => (card_le_one.mpr fun _ ha _ hb =>
        Prod.ext ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm)
          ((mem_filter.mp ha).2.2.trans (mem_filter.mp hb).2.2.symm)).trans one
    · exact fun b c => (a.ys b c).trans (Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
        (Nat.pow_le_pow_right ht (by decide)))
    intro b c d
    apply le_trans _ h.upper
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2
    exact fun _ ha _ hb e => Prod.ext
      (Prod.ext ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm)
        ((mem_filter.mp ha).2.2.1.trans (mem_filter.mp hb).2.2.1.symm)) e
  refine ⟨singular (fun p => v p.1) a.vl, singular (Function.uncurry w) a.wl, ?_,
    pair (fun p => v p.1) (Function.uncurry w) a.vw,
    pad (fun p => v p.1) a.vl, pad (Function.uncurry w) a.wl, ?_⟩
  · intro b
    have ce : E.card ≤ k^4*t^400 := by
      apply (card_le_card a.sub).trans
      rw [card_product]
      exact (Nat.mul_le_mul h.upper h.upper).trans_eq (by ring)
    apply le_trans _ (ce.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hk (by decide))
      (Nat.pow_le_pow_right ht (by decide))))
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1
    exact fun _ ha _ hb e => Prod.ext e ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  intro b c d
  apply le_trans _ ((a.vw b c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide))))
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ hp => mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,
      (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.1⟩
  exact fun _ ha _ hb e => Prod.ext e ((mem_filter.mp ha).2.2.2.trans (mem_filter.mp hb).2.2.2.symm)

omit [AddCommGroup G] in
lemma Three.replace {δ : Type*} {F : Finset δ} {a b c a' b' c' : δ → G}
    (h : Three F a b c k t) (eq : ∀ p ∈ F, a' p = a p ∧ b' p = b p ∧ c' p = c p) :
    Three F a' b' c' k t := by
  have e₁ (p) (hp : p ∈ F) := (eq p hp).1
  have e₂ (p) (hp : p ∈ F) := (eq p hp).2.1
  have e₃ (p) (hp : p ∈ F) := (eq p hp).2.2
  constructor
  · intro x
    apply le_trans _ (h.a x)
    apply card_le_card
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, by rwa [← e₁ p hp]⟩
  · intro x
    apply le_trans _ (h.b x)
    apply card_le_card
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, by rwa [← e₂ p hp]⟩
  · intro x
    apply le_trans _ (h.c x)
    apply card_le_card
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, by rwa [← e₃ p hp]⟩
  · intro x y
    apply le_trans _ (h.ab x y)
    apply card_le_card
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, by rwa [← e₁ p hp, ← e₂ p hp]⟩
  · intro x y
    apply le_trans _ (h.ac x y)
    apply card_le_card
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, by rwa [← e₁ p hp, ← e₃ p hp]⟩
  · intro x y
    apply le_trans _ (h.bc x y)
    apply card_le_card
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, by rwa [← e₂ p hp, ← e₃ p hp]⟩
  intro x y z
  apply le_trans _ (h.abc x y z)
  apply card_le_card
  intro p hp
  obtain ⟨hp, hp'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp, by rwa [← e₁ p hp, ← e₂ p hp, ← e₃ p hp]⟩

def read (V : Finset G) (a : Fin 3 × ↥V) : G :=
  if a.1 = 0 then a.2.val else if a.1 = 1 then -a.2.val else 0

def word {α : Type*} (a b c : α) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

lemma Sample.rows [Nonempty ↥V] (a : Sample V P r k t x E v w s) (h : Board V P Y r k t) :
    Many.Rows ↥(E ×ˢ V) (flat (Fin 3 × ↥V)) (read V) 3 (k*t^94) 27 (ball (8*r) P) x := by
  have ht : 1 ≤ t := by have := h.big; omega
  have hk := h.pos
  have cap : Fintype.card (Fin 3 × ↥V) ≤ 3*(k^2*t^200) := by
    simpa using Nat.mul_le_mul_left 3 h.upper
  have size : k^6*t^595 ≤ (E ×ˢ V).card := by
    rw [card_product]
    exact le_trans (by ring_nf; exact le_rfl) (Nat.mul_le_mul a.many
        (h.many.trans (card_le_card h.sub)))
  have : Nonempty ↥(E ×ˢ V) := (card_pos.mp (lt_of_lt_of_le (by positivity) size)).to_subtype
  let get := fun y : G => if hy : y ∈ V then (⟨y, hy⟩ : ↥V) else Classical.arbitrary ↥V
  have gv (y) (hy : y ∈ V) : (get y).val = y := by simp [get, hy]
  let A := fun p : (G × G) × G =>
    word ((0:Fin 3), get p.1.1) (0, get p.1.2) (1, get (s p.1.1 p.1.2))
  let B := fun p : (G × G) × G =>
    word ((0:Fin 3), get (v p.1.1)) (0, get (w p.1.1 p.1.2)) (2, get p.2)
  let π := fun u : Fin 3 × ↥V => u.2.val
  obtain ⟨ca, cb⟩ := a.counts h
  have ex (p) (hp : p ∈ E ×ˢ V) := a.words p.1 (mem_product.mp hp).1
  have qa := three_spread (F := E ×ˢ V) π A hk ht cap size (ca.replace (by
    intro p hp
    obtain ⟨y, z⟩ := mem_product.mp (a.sub (mem_product.mp hp).1)
    exact ⟨gv _ y, gv _ z, gv _ (ex p hp).2.2.1⟩))
  have qb := three_spread (F := E ×ˢ V) π B hk ht cap size (cb.replace (by
    intro p hp
    exact ⟨gv _ (ex p hp).1, gv _ (ex p hp).2.1, gv _ (mem_product.mp hp).2⟩))
  refine ⟨_, _, _, qa, qb, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨y, z⟩ := mem_product.mp (a.sub (mem_product.mp hp).1)
  obtain ⟨hv, hw, hs, e⟩ := ex p hp
  have all : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  simp [all, A, B, word, read, gv _ y, gv _ z, gv _ hv, gv _ hw, gv _ hs, ← sub_eq_add_neg]

  rw [← add_sub_assoc]
  exact e

theorem Board.basis (h : Board V P Y r k t) (bad : ¬Pool P Y r k t) :
    ∃ B ⊆ V, B.card ≤ 300000*t*(k*t^94) ∧
      ∀ d ∈ V, Cost (P ∪ B) (2*V.card*(8*r+1)) d := by
  have ht : 1 ≤ t := by have := h.big; omega
  have hk := h.pos
  have : Nonempty ↥V := (h.ne.mono h.sub).to_subtype
  have : NeZero (k*t^94) := ⟨by positivity⟩
  choose! S a b c sample using fun x (hx : x ∈ V) => h.sample bad hx
  apply M4.Trail.basis3 (ω := fun x => ↥(S x ×ˢ V)) (read V) V P ht
  · simpa using Nat.mul_le_mul_left 3 h.log.le
  exact fun x hx => (sample x hx).rows h

end
end Green27.Catch
