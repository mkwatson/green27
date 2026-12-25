/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.Statement
public import Mathlib.GroupTheory.Solvable

@[expose] public section
namespace Green27.Groups
open Real
noncomputable section

def q (G : Type*) := (Nat.card G).minFac

/-- One threshold for all groups, irrespective of exponent and rank. -/
def AbelianLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (G : Type*) [AddCommGroup G] [Finite G],
    N ≤ q G →
    (1/2-ε)*(log (q G)/log 3)^2 ≤ (Green27.minimum G : ℝ) ∧
    (Green27.minimum G : ℝ) ≤ (1/2+ε)*(log (q G)/log 3)^2

/-- The odd component of a group with just one factor of two. -/
def TwiceOddLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (G : Type*) [AddCommGroup G] [Finite G],
    Nat.card G % 4 = 2 → N ≤ (Nat.card G / 2).minFac →
    let t := log ((Nat.card G / 2).minFac)/log 2
    (2-ε)*t ≤ (Green27.minimum G : ℝ) ∧ (Green27.minimum G : ℝ) ≤ (2+ε)*t

/-- By cancellation, changing the left entry changes the ordered pair. -/
def Repeated {G : Type*} [Group G] (A B : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∃ c ∈ A, ∃ d ∈ B, a*b = c*d ∧ a ≠ c

def orderedMin (G : Type*) [Group G] : ℕ :=
  sInf {n : ℕ | ∃ A : Finset G, A.card = n ∧ 2 ≤ n ∧ Repeated A A}

def InvolutionLaw : Prop :=
  ∀ (G : Type*) [Group G] [Finite G], 1 < Nat.card G →
    (orderedMin G = 2 ↔ 2 ∣ Nat.card G)

def ProductUpper : Prop :=
  ∀ (G : Type*) [Group G] [Finite G], 1 < Nat.card G →
    orderedMin G ≤ 2 * Nat.log 2 (q G) + 1

def SolvableLower : Prop :=
  ∀ (G : Type*) [Group G] [Finite G] [Group.IsSolvable G],
    ∀ A B : Finset G, A.Nonempty → B.Nonempty → Repeated A B →
    log (q G) ≤ 3 * (max A.card B.card : ℕ)

/-- The output is allowed to have two different alphabets even when A = B. -/
def RectangleReduction.{u} : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G],
    ∀ A B : Finset G, A.Nonempty → B.Nonempty → Repeated A B →
    ∃ (H : Type u) (_ : CommGroup H) (_ : Finite H) (U V : Finset H),
      Nat.card H ∣ Nat.card G ∧ U.Nonempty ∧ V.Nonempty ∧ Repeated U V ∧
        U.card ≤ A.card ∧ V.card ≤ B.card

def BinomialLaw : Prop :=
  ∀ (G : Type*) [Group G] [Finite G] [Group.IsSolvable G],
    ∀ A B : Finset G, A.Nonempty → B.Nonempty → Repeated A B →
    q G ≤ (A.card+B.card).choose A.card

def OrderedLower : Prop :=
  ∀ (G : Type*) [Group G] [Finite G], 1 < Nat.card G →
    (¬ 2 ∣ Nat.card G → Group.IsSolvable G) → q G ≤ 2^(2*orderedMin G)

end
end Green27.Groups
