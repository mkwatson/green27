/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import FormalConjecturesForMathlib.Combinatorics.Basic
public import HFold.HalfSharp
public import HFold.Certificate
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace Green27.Fidelity
open Asymptotics Filter Real Finset
open scoped Pointwise Classical
noncomputable section

def m (p : ℕ) : ℝ :=
  sInf { (A.card : ℝ) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) }

def primesAtTop : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

def answer (p : ℕ) : ℝ := (1/2)*(log p/log 3)^2

theorem same_pairs {G : Type*} [AddCommGroup G] (A : Finset G) :
    HasNoUniqueRepresentation A ↔ NoUniqueSums A := by
  rw [HasNoUniqueRepresentation, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx y hy
    by_contra! bad
    apply h (x+y)
    refine ⟨(x, y), hx, hy, rfl, fun a ha b hb e => ?_⟩
    rcases bad a ha b hb e.symm with ⟨u, v⟩|⟨u, v⟩
    · exact .inl ⟨u.symm, v.symm⟩
    exact .inr ⟨v.symm, u.symm⟩
  rintro h _ ⟨⟨x, y⟩, hx, hy, rfl, unique⟩
  obtain ⟨a, ha, b, hb, e, no⟩ := h x hx y hy
  rcases unique a ha b hb e.symm with ⟨u, v⟩|⟨u, v⟩
  · exact no (.inl ⟨u.symm, v.symm⟩)
  exact no (.inr ⟨v.symm, u.symm⟩)

theorem same_minimum {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    m p = (Green27.natMin p : ℝ) := by
  obtain ⟨A, hc, hm, ha⟩ := prime_minimum p hp h3
  have ea : 2 ≤ A.card := by omega
  have hn := (same_pairs A).mpr ha
  rw [← hc]
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨B, _, _, rfl⟩; positivity⟩ ⟨A, ea, hn, rfl⟩
  refine le_csInf ⟨_, A, ea, hn, rfl⟩ ?_
  rintro _ ⟨B, hb, h, rfl⟩
  rw [hc]
  exact Nat.cast_le.mpr (show Green27.natMin p ≤ B.card from
    Nat.sInf_le ⟨B, rfl, hb, (same_pairs B).mp h⟩)

end
end Green27.Fidelity
