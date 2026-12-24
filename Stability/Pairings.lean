/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Stability.Fibres

@[expose] public section

/-!
# Equal sums from the three pairings of four labels

## Main results

* `force` gives a second representation among the three pairings.
* `pairings` shows that all three pairings have the same sum after lifting.
-/

namespace Green27.Referee.Lift

open Finset Half Cover Slots
open scoped Classical Pointwise

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B : Finset G} {m e r : ℕ} {a b x y z : G} {F : G → G}

/-- The map `F` takes values in `A` and chooses a representative of each nonempty fibre. -/
def Selects (A P : Finset G) (e : ℕ) (F : G → G) :=
  ∀ x, F x ∈ A ∧ (occupied A P e x → F x ∈ fibre A P e x)

lemma select (ne : A.Nonempty) (P : Finset G) (e : ℕ) :
    ∃ F, Selects A P e F := by
  have h (x : G) : ∃ t ∈ A, occupied A P e x → t ∈ fibre A P e x := by
    by_cases h : occupied A P e x
    · obtain ⟨t, ht⟩ := h
      exact ⟨t, (mem_filter.mp ht).1, fun _ => ht⟩
    obtain ⟨a, ha⟩ := ne
    exact ⟨a, ha, fun u => (h u).elim⟩
  choose F hF using h
  exact ⟨F, hF⟩

lemma singleton (f : Selects A P e F) (one : (fibre A P e x).card = 1) :
    fibre A P e x = {F x} := by
  have mem := (f x).2 (card_pos.mp (by omega))
  obtain ⟨a, ha⟩ := card_eq_one.mp one
  rw [ha] at mem
  rw [ha, mem_singleton.mp mem]

/-- Two distinct unordered representations of the same sum. -/
def Different (x y u v : G) := x + y = u + v ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))

/-- For a typical quadruple with clean pairs, an alternative representation in `A` comes from
one of the three pairings. -/
lemma force (H : Tests A V Y P D Q B e r m) (nus : NoUniqueSums A)
    (cv : Covers A (V + V) P e) (f : Selects A P e F)
    (ab : Clean A V P Q e r a b) (ay : Clean A V P Q e r a y)
    (az : Clean A V P Q e r a z) (by' : Clean A V P Q e r b y)
    (bz : Clean A V P Q e r b z) (yz : Clean A V P Q e r y z)
    (ne : y ≠ z) (typ : Typical V P r (a + b) y z)
    {s t : G} (eq : a + b + y + z = s + t) (hs : (fibre A P e s).card = 1)
    (ht : (fibre A P e t).card = 1) :
    Different (F s) (F t) (F (y + z)) (F (a + b)) ∨
    Different (F s) (F t) (F (a + y)) (F (b + z)) ∨
    Different (F s) (F t) (F (b + y)) (F (a + z)) := by
  obtain ⟨c, hc, d, hd, g, n⟩ := nus _ (f s).1 _ (f t).1
  obtain ⟨u, hu, eu⟩ := cv _ hc
  obtain ⟨v, hv, ev⟩ := cv _ hd
  have xs : Cost P e (F s - s) := (mem_filter.mp ((f s).2 (card_pos.mp (by omega)))).2
  have xt : Cost P e (F t - t) := (mem_filter.mp ((f t).2 (card_pos.mp (by omega)))).2
  have E : Cost P r (a + b + y + z - (u + v)) := by
    have h := ((eu.plus ev).minus (xs.plus xt)).up (Subset.refl P)
      (show e + e + (e + e) ≤ r by have := H.le; omega)
    rw [eq]
    convert h using 1
    rw [← add_sub_add_comm, ← add_sub_add_comm, ← g]
    abel
  let good (l k : G) := ∃ i ∈ fibre A P e l, ∃ j ∈ fibre A P e k,
    Different (F s) (F t) i j
  have swap (l k) (h : good l k) : good k l := by
    obtain ⟨i, hi, j, hj, h, n⟩ := h
    exact ⟨j, hj, i, hi, h.trans (add_comm _ _), by tauto⟩
  have init : good u v := ⟨c, mem_filter.mpr ⟨hc, eu⟩, d, mem_filter.mpr ⟨hd, ev⟩, g, n⟩
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_add.mp hu
  obtain ⟨k, hk, l, hl, rfl⟩ := mem_add.mp hv
  obtain ⟨w, hw, q, hq, sm, out⟩ := regroup good swap typ ne hi hj hk hl E init
  have finish {i j : G} (h : good i j) (li : (fibre A P e i).card = 1)
      (lj : (fibre A P e j).card = 1) : Different (F s) (F t) (F i) (F j) := by
    unfold good at h
    simpa only [singleton f li, singleton f lj, mem_singleton, exists_eq_left] using h
  rcases ab.1 w hw q hq (sm.up H.pq (by unfold nextRad; omega)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases out with h | h
    · exact .inl (finish h yz.2 ab.2)
    rw [add_comm y a, add_comm z b] at h
    exact .inr (.inl (finish h ay.2 bz.2))
  rcases out with h | h
  · rw [add_comm b a] at h
    exact .inl (finish h yz.2 ab.2)
  rw [add_comm y b, add_comm z a] at h
  exact .inr (.inr (finish h by'.2 az.2))

omit [DecidableEq G] in
lemma three {a b c d e f : G}
    (x : Different a b a b ∨ Different a b c d ∨ Different a b e f)
    (y : Different c d a b ∨ Different c d c d ∨ Different c d e f)
    (z : Different e f a b ∨ Different e f c d ∨ Different e f e f) :
    a + b = c + d ∧ c + d = e + f := by
  unfold Different at *
  grind

/-- When all six pairs are clean, the three ways to pair a typical quadruple give equal sums of
representatives. -/
theorem pairings (H : Tests A V Y P D Q B e r m) (nus : NoUniqueSums A)
    (cv : Covers A (V + V) P e) (f : Selects A P e F)
    (ab : Clean A V P Q e r a b) (ay : Clean A V P Q e r a y)
    (az : Clean A V P Q e r a z) (by' : Clean A V P Q e r b y)
    (bz : Clean A V P Q e r b z) (yz : Clean A V P Q e r y z)
    (ne : y ≠ z) (typ : Typical V P r (a + b) y z) :
    F (y + z) + F (a + b) = F (a + y) + F (b + z) ∧
    F (a + y) + F (b + z) = F (b + y) + F (a + z) := by
  exact three
    (force H nus cv f ab ay az by' bz yz ne typ (s := y + z) (t := a + b) (by abel) yz.2 ab.2)
    (force H nus cv f ab ay az by' bz yz ne typ (s := a + y) (t := b + z) (by abel) ay.2 bz.2)
    (force H nus cv f ab ay az by' bz yz ne typ (s := b + y) (t := a + z) (by abel) by'.2 az.2)

end
end Green27.Referee.Lift
