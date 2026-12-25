module

public import Beat.Columns

@[expose] public section

/-!
# Substitutions for the two columns

A witness for the front column always has a free slot for a small digit.
A three-edge witness for the back column uses only front letters. If those
letters happen to coincide, the front substitution already suffices.
-/

namespace Green27.Beat

open HFold (quotient)
open Second Finset
open scoped Pointwise

set_option Elab.async false
set_option maxHeartbeats 1200000

lemma Good.mono {p : ℕ} {S U : Finset (ZMod p)} {x : ZMod p}
    (h : Good S x) (s : S ⊆ U) : Good U x := by
  obtain ⟨u, a, v, b, w, c, d⟩ := h
  exact ⟨u, s a, v, s b, w, s c, d⟩

namespace Orbit

variable {p m x i : ℕ} {S U : Finset (ZMod p)} {O : Orbit m}

def radius (p m : ℕ) := quotient p (size m)

/-- The interval and both columns, before paths are added. -/
def core (O : Orbit m) (p : ℕ) : Finset (ZMod p) :=
  ((Icc (-9 : ℤ) 9).image (Int.cast : ℤ → ZMod p)) ∪
  ((range (2*m+1)).image fun i => (O.A p i : ZMod p)) ∪
  ((range (2*m+1)).image fun i => (O.B p i : ZMod p))

structure Space (O : Orbit m) (S : Finset (ZMod p)) : Prop where
  hp : 1 < p
  hm : 4 ≤ m
  high : (radius p m : ZMod p) ∈ S
  low : ((-radius p m : ℤ) : ZMod p) ∈ S
  inc : O.core p ⊆ S

def digits (p : ℕ) := (Icc (-9 : ℤ) 9).image (Int.cast : ℤ → ZMod p)

def uses (S : Finset (ZMod p)) (x : ZMod p) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, u ∈ digits p ∧ x+x+x = u+v+w ∧ ¬(u=x ∧ v=x ∧ w=x)

lemma uses.good {x : ZMod p} (h : uses S x) : Good S x := by
  obtain ⟨u, a, v, b, w, c, _, e⟩ := h
  exact ⟨u, a, v, b, w, c, e⟩

namespace Space

variable (H : O.Space S)
include H

lemma bigger (s : S ⊆ U) : O.Space U := ⟨H.hp, H.hm, s H.high, s H.low, H.inc.trans s⟩

lemma interval {z : ℤ} (l : -9 ≤ z) (h : z ≤ 9) :
    (z : ZMod p) ∈ S :=
  H.inc (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_, mem_Icc.mpr ⟨l,h⟩, rfl⟩)))

lemma a_mem (hx : x ≤ 2*m) : (O.A p x : ZMod p) ∈ S :=
  H.inc (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_, mem_range.mpr (by omega), rfl⟩)))

lemma b_mem (hx : x ≤ 2*m) : (O.B p x : ZMod p) ∈ S :=
  H.inc (mem_union_right _ (mem_image.mpr ⟨_, mem_range.mpr (by omega), rfl⟩))

lemma middle_digit {z : ℤ} (lo : -9 < z) (hi : z < 9) :
    uses S (z : ZMod p) := by
  have hp := H.hp
  exact ⟨((z+1 : ℤ) : ZMod p), H.interval (by omega) (by omega),
    ((z-1 : ℤ) : ZMod p), H.interval (by omega) (by omega),
    z, H.interval lo.le hi.le, mem_image.mpr ⟨z+1, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩,
    by push_cast; abel,
    fun e => HFold.cast_ne (a := z+1) (b := z) (by omega) (by omega) (by omega) e.1⟩

lemma pair_digit (z u v : ℤ) (hu : (u : ZMod p) ∈ S) (hv : (v : ZMod p) ∈ S)
    (l : -9 < 3*z-(u+v)) (h : 3*z-(u+v) < 9) : uses S (z : ZMod p) := by
  let w := 3*z-(u+v)
  by_cases eq : (w : ZMod p) = z
  · rw [← eq]
    exact H.middle_digit l h
  refine ⟨w, H.interval l.le h.le, u, hu, v, hv, mem_image.mpr ⟨w, mem_Icc.mpr ⟨l.le, h.le⟩,
    rfl⟩, ?_, fun e => eq e.1⟩
  have e : z+z+z = w+u+v := by unfold w; omega
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) e

lemma lone_digit (z u : ℤ) (hu : (u : ZMod p) ∈ S)
    (l : -8 ≤ 3*z-u) (h : 3*z-u ≤ 8) : uses S (z : ZMod p) := by
  exact H.pair_digit _ _ 0 hu (H.interval (by omega) (by omega)) (by omega) (by omega)

lemma a_digit (hx : x ≤ 2*m) : uses S (O.A p x : ZMod p) := by
  let y := nxt m x
  have l := digit p (2 * O.I x)
  have h := digit p (2 * O.I y)
  have b := O.adjust p x
  have u := H.b_mem hx
  change ((O.back p x - O.back p y : ℤ) : ZMod p) ∈ S at u
  change uses S ((O.front p x - O.front p y + O.adj p x : ℤ) : ZMod p)
  have z : quotient p 0 = p := by simp [quotient]
  unfold front
  by_cases e : O.I x = 0
  · have t : quotient p (2 * O.I x) = p := by rw [e, mul_zero, z]
    by_cases f : O.I y = 0
    · have v : quotient p (2 * O.I y) = p := by rw [f, mul_zero, z]
      apply H.lone_digit _ _ u <;> unfold back <;> rw [ite_eq_left e, ite_eq_left f] <;> omega
    have v : ((O.back p x - O.back p y + p : ℤ) : ZMod p) ∈ S := by simpa using u
    apply H.pair_digit _ _ _ v H.low <;> unfold back radius <;>
      rw [ite_eq_left e, ite_eq_right f] <;> omega
  by_cases f : O.I y = 0
  · have t : quotient p (2 * O.I y) = p := by rw [f, mul_zero, z]
    have v : ((O.back p x - O.back p y - p : ℤ) : ZMod p) ∈ S := by simpa using u
    apply H.pair_digit _ _ _ v H.high <;> unfold back radius <;>
      rw [ite_eq_right e, ite_eq_left f] <;> omega
  apply H.lone_digit _ _ u <;> unfold back <;> rw [ite_eq_right e, ite_eq_right f] <;> omega

lemma middle {z : ℤ} (lo : -9 < z) (hi : z < 9) : Good S (z : ZMod p) :=
  (H.middle_digit lo hi).good

lemma pair (z u v : ℤ) (hu : (u : ZMod p) ∈ S) (hv : (v : ZMod p) ∈ S)
    (l : -9 < 3*z-(u+v)) (h : 3*z-(u+v) < 9) : Good S (z : ZMod p) :=
  (H.pair_digit z u v hu hv l h).good

lemma lone (z u : ℤ) (hu : (u : ZMod p) ∈ S)
    (l : -8 ≤ 3*z-u) (h : 3*z-u ≤ 8) : Good S (z : ZMod p) :=
  (H.lone_digit z u hu l h).good

lemma a_good (hx : x ≤ 2*m) : Good S (O.A p x : ZMod p) :=
  (H.a_digit hx).good

lemma three {i j k : ℕ} (hi : i ≤ 2*m) (hj : j ≤ 2*m) (hk : k ≤ 2*m)
    (e : 3 * O.B p x = O.A p i + O.A p j + O.A p k) : Good S (O.B p x : ZMod p) := by
  by_cases c : (O.A p i : ZMod p) = O.B p x
  · rw [← c]; exact H.a_good hi
  refine ⟨_, H.a_mem hi, _, H.a_mem hj, _, H.a_mem hk, ?_, fun g => c g.1⟩
  have eq : O.B p x + O.B p x + O.B p x = O.A p i + O.A p j + O.A p k := by omega
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) eq

lemma b_good (hx : x ≤ 2*m) : Good S (O.B p x : ZMod p) := by
  have g : O.G x ≤ 2*m := by have := O.glt x (by omega); omega
  have u := O.error_bound p hx
  unfold err at u
  have a := O.adjust p (O.G x)
  rcases O.cases_step H.hm hx with e | e | ⟨j, hj, eq, l, h⟩ | ⟨eq, l, h⟩
  · rw [e] at u
    apply H.lone _ _ (H.a_mem g) <;> unfold A <;> omega
  · rw [e] at u
    have v := O.adjust p (nxt m (O.G x))
    apply H.pair _ _ _ (H.a_mem g) (H.a_mem (next_le g)) <;> unfold A <;> omega
  · exact H.three (i := 2*j) (j := 2*j+1) (k := 2*j+2) (by omega)
      (by omega) (by omega) (O.triple p hj eq l h)
  · subst x
    exact H.three (i := 2*m-1) (j := 2*m) (k := 0) (by omega) le_rfl
      (by omega) (O.wrap p H.hm l h)

end Space

end Orbit
end Green27.Beat
