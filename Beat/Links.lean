module

public import Beat.Letters

@[expose] public section

/-!
# Connecting the two ends of the interval

In the positive direction each pair of steps replaces x by 2x+1 or 2x+2.
Working backwards, this is binary division of x+1. The negative direction
only uses the first front letter and its negative.
-/

namespace Green27.Beat.Orbit

open HFold (quotient)
open Second Finset
open scoped Pointwise

set_option Elab.async false
set_option maxHeartbeats 1200000

variable {p m x y z k : ℕ} {S : Finset (ZMod p)} {O : Orbit m}

lemma start_back (O : Orbit m) (p : ℕ) : O.back p 0 = radius p m := by
  rw [back, O.izero, ite_eq_left rfl, radius]

namespace Space

variable (H : O.Space S)
include H

lemma front_link (lo : 1 ≤ y) (hi : y ≤ m+1) (l : y ≤ z) (r : z ≤ y+1)
    (mem : (O.back p z : ZMod p) ∈ S) : Good S (O.front p y : ZMod p) := by
  have hm := H.hm
  have ne : O.I y ≠ 0 := fun e => (by
    have := O.inj y 0 (by omega) (by omega) (e.trans O.izero.symm)
    omega)
  have d : 0 ≤ O.back p y - 3 * O.front p y ∧ O.back p y - 3 * O.front p y ≤ 2 := by
    rw [back, ite_eq_right ne, front]
    exact digit _ _
  rcases (show z = y ∨ z = y+1 by omega) with rfl | rfl
  · exact H.lone _ _ mem (by omega) (by omega)
  have e : nxt m y = y+1 := by rw [nxt, ite_eq_right (by omega)]
  apply H.pair _ _ _ mem (H.b_mem (x := y) (by omega)) <;> rw [B, e] <;> omega

lemma back_link (hi : x ≤ 2*m) (yh : y ≤ m+1) (l : O.G x ≤ y) (r : y ≤ O.G x + 1)
    (mem : (O.front p y : ZMod p) ∈ S) : Good S (O.back p x : ZMod p) := by
  have hm := H.hm
  have d := O.back_step p hi
  rcases (show y = O.G x ∨ y = O.G x + 1 by omega) with rfl | rfl
  · exact H.lone _ _ mem (by omega) (by omega)
  have e : nxt m (O.G x) = O.G x + 1 := by rw [nxt, ite_eq_right (by omega)]
  have g := O.adjust p (O.G x)
  apply H.pair _ _ _ mem (H.a_mem (x := O.G x) (by omega)) <;> rw [A, e] <;> omega

lemma root_plus : Good S (O.front p 0 : ZMod p) := by
  have d := digit p 0
  rw [zero_add] at d
  have b : (quotient p 0 : ZMod p) ∈ S := by
    simpa [quotient] using H.interval (z := 0) (by omega) (by omega)
  apply H.lone _ _ b <;> rw [front, O.izero, mul_zero, zero_add] <;> omega

lemma root_minus : Good S ((-O.front p 0 : ℤ) : ZMod p) := by
  have d := digit p 0
  rw [zero_add] at d
  have b : ((-quotient p 0 : ℤ) : ZMod p) ∈ S := by
    simpa [quotient] using H.interval (z := 0) (by omega) (by omega)
  apply H.lone _ _ b <;> rw [front, O.izero, mul_zero, zero_add] <;> omega

lemma negative (mem : ((-O.front p 0 : ℤ) : ZMod p) ∈ S) :
    Good S ((-radius p m : ℤ) : ZMod p) := by
  have hm := H.hm
  have d := O.back_step p (show 0 ≤ 2*m by omega)
  have u : O.G 0 = 1 := by rw [O.left _ (by omega), O.tzero]
  have v : nxt m 0 = 1 := by rw [nxt, ite_eq_right (by omega)]
  rw [u, start_back] at d
  have r := O.adjust p 0
  apply H.pair _ _ _ mem (H.a_mem (x := 0) (by omega)) <;> rw [A, v] <;> omega

lemma terminal (mem : (O.front p 0 : ZMod p) ∈ S) :
    Good S (O.back p (m+1) : ZMod p) := by
  have hm := H.hm
  have u : O.G (m+1) = 0 := by
    simpa only [Nat.add_zero, Nat.mul_zero, zero_add, O.tzero, Nat.sub_self] using
      O.right 0 (by omega)
  exact H.back_link (by omega) (by omega) (by omega) (by omega) mem

end Space

/-- At most two new letters per binary step. All substitutions persist
when the ambient seed grows. -/
lemma route (O : Orbit m) (p : ℕ) (hm : 4 ≤ m) (hz : z ≤ m+1)
    (hk : z+1 < 2^(k+1)) :
    ∃ L : Finset (ZMod p), L.card ≤ 2*k ∧
      ∀ S : Finset (ZMod p), O.Space S → L ⊆ S → (O.back p z : ZMod p) ∈ S →
        Good S (O.back p z : ZMod p) →
        Good S (O.back p 0 : ZMod p) ∧ ∀ v ∈ L, Good S v := by
  induction k generalizing z with
  | zero =>
    have e : z = 0 := by norm_num at hk; omega
    subst z
    exact ⟨∅, by simp, fun _ _ _ _ g => ⟨g, by simp⟩⟩
  | succ k ih =>
    by_cases zero : z = 0
    · subst z
      exact ⟨∅, by simp, fun _ _ _ _ g => ⟨g, by simp⟩⟩
    let x := (z-1)/2
    have s : 2*x+1 ≤ z ∧ z ≤ 2*x+2 := by unfold x; omega
    have b : x ≤ m := by omega
    have r : x+1 < 2^(k+1) := by
      rw [pow_succ _ (k+1)] at hk
      omega
    have g := O.left x b
    have t := O.tle x
    let y := max 1 (max (O.G x) (z-1))
    have a : 1 ≤ y ∧ y ≤ m+1 ∧ y ≤ z ∧ z ≤ y+1 ∧ O.G x ≤ y ∧ y ≤ O.G x+1 := by
      unfold y; omega
    obtain ⟨L, cost, use⟩ := ih (z := x) (by omega) r
    let D : Finset (ZMod p) := {(O.back p x : ZMod p), (O.front p y : ZMod p)}
    have c : D.card ≤ 2 := card_le_two
    refine ⟨L ∪ D, (card_union_le _ _).trans (by omega), ?_⟩
    intro S H sub v _
    have b1 : (O.back p x : ZMod p) ∈ S := sub (mem_union_right _ (mem_insert_self _ _))
    have b2 : (O.front p y : ZMod p) ∈ S := sub (mem_union_right _
      (mem_insert_of_mem (mem_singleton_self _)))
    have f := H.front_link (y := y) (by omega) (by omega) (by omega) (by omega) v
    have h := H.back_link (x := x) (by omega) (by omega) (by omega) (by omega) b2
    obtain ⟨main, rest⟩ := use S H (subset_union_left.trans sub) b1 h
    refine ⟨main, ?_⟩
    intro u hu
    rcases mem_union.mp hu with l | d
    · exact rest u l
    simp only [D, mem_insert, mem_singleton] at d
    rcases d with rfl | rfl
    · exact h
    · exact f

end Green27.Beat.Orbit
