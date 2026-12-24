/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Parameters
public import Second.Lower.Clearing

@[expose] public section

/-!
# Numerical conditions for the rescaled descent

`ScaledFits` uses the published parameters with a new rule for division.
The `divide` case of `ScaledMove` leaves the number of marks unchanged or smaller.
-/

namespace Green27.Referee

open Finset Half Slots Tableaux Cover Real
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

namespace Parameters

variable (C : Parameters)

/-- A move uses one unit of the reserve for marks and radius. -/
inductive ScaledMove (C : Parameters) (n u e : ℕ) : ℕ → ℕ → Prop
  | singles {v r} : v ≤ u + C.j * C.singleCost →
      r + 1 ≤ rate n ^ C.j * (e + e + 1) → ScaledMove C n u e v r
  | pack {v r} : v ≤ u + C.j * C.jointCost →
      r + 1 ≤ rate n ^ C.j * (e + e + 1) → ScaledMove C n u e v r
  | pair {v r w} : v ≤ u + C.j * C.jointCost → r + 1 ≤ rate n ^ C.j * (e + e + 1) →
      w ≤ v + C.jointCost → ScaledMove C n u e w (outer (level n r))
  | tests {v} : v ≤ u + C.testCost → ScaledMove C n u e v (outer (level n e))
  | divide {v w} : v ≤ u + C.testCost → w ≤ v →
      ScaledMove C n u e w ((e + 2 * (2 * reserve (level n e) C.h)) * common C.h)

/-- Conditions ensuring that every step of the rescaled descent is affordable. -/
structure ScaledFits (p n : ℕ) (ε : ℝ) : Prop where
  large : 2 ^ 4096 ≤ n
  order : 0 < C.k
  blocks : 0 < C.c
  positive : 0 < C.d
  depth : 0 < C.h
  denom : 6 ^ C.h < p
  seedSize : ∀ a : ℕ, a ^ 2 ≤ 16 * n * (Catch.bits n) ^ 200 → a + 1 ≤ C.seed
  initial : ∀ u : ℕ, (u * (Catch.bits n) ^ 5) ^ 2 ≤ 600008 ^ 2 * n →
    C.room 0 u (2 ^ (6 * (Catch.bits n) ^ 4))
  advance : ∀ i u e v r : ℕ, i < 2 * C.rounds + 4 → C.room i u e →
    C.ScaledMove n u e v r → C.room (i + 1) v r
  tiny : ∀ i u e : ℕ, C.room i u e → Mixed.ways u ((1 + n) * e) < p
  safe : ∀ i u e : ℕ, C.room i u e →
    Mixed.ways u ((C.k + C.k) * ((2 * n + 1) * e)) < Relative.lower p C.k
  under : C.cap ≤ C.seed
  slots : C.seed + C.seed ≤ C.c * C.d
  pair4 : C.rowOK (n * C.seed) C.seed
  pair2 : C.rowOK n C.seed
  single : C.rowOK C.seed (C.seed + C.seed)
  graph4 : C.rowOK ((n + C.cap * C.cap) * C.cap) C.cap
  graph2 : C.rowOK (n + C.cap * C.cap) C.cap
  graph1 : C.rowOK (C.cap + (n + C.cap * C.cap)) (C.cap + C.cap)
  many : 7 ^ C.j * n ≤ 8 ^ C.j * C.small
  few : 7 ^ C.j * n ≤ 8 ^ C.j * C.singles
  absorb : 2 * freeCount C.m ≤ C.singles
  select : ∀ v x : ℕ, v ≤ C.seed → C.small < x → x ≤ n →
    n * (v * misses C.m + v * misses C.m) ^ 6 * (2 * (Nat.log 2 (16 * x) + 1)) ^ 6 < x ^ 6
  compress : ∀ i u e z : ℕ, C.room i u e → z ≤ C.small → Exclude p C.k u e z 0
  product : ∀ i u e z w x : ℕ, C.room i u e → z ≤ C.seed + C.singles → w ≤ z →
    x ≤ n → w * z ≤ 13 * 19 * (16 * x) + C.seed * C.singles →
    x ≤ C.thin ∨ C.cap < z → Exclude p C.k u e z w
  steps : C.cap ≤ C.rounds * (C.save + 1)
  account : ∀ i u e v y a : ℕ, C.room i u e → v ≤ C.cap → y ≤ v →
    v - y ≤ C.bad + C.weakLimit → a ≤ u + C.testCost →
    ∃ j w q : ℕ, 0 < w ∧ v ≤ w ^ 2 ∧ 9 ^ j * v ≤ 16 ^ j * q ∧
      let val := expense n v y a C.m (outer (level n e)) C.t C.h C.k j w q
      val < log ((C.k + C.k).choose C.k) ∧ val ≤ (1 + ε) * √(2 * (n : ℝ)) * log 3
end Parameters

end
end Green27.Referee
