/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from Green’s Problem 27 at 5f2098d. The imports and attributes
have changed, the answer is filled in and unrelated statements are omitted.
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import FormalConjecturesForMathlib.Combinatorics.Basic

@[expose] public section

open Asymptotics Filter

namespace Green27

/--
This is Bedert’s $m(p)$: the size of the smallest set $A \subset \mathbb{Z} / p\mathbb{Z}$ (with
at least two elements) for which no element in the sumset $A + A$ has a unique representation.
-/
noncomputable def m (p : ℕ) : ℝ :=
  (sInf { (A.card) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) } : ℝ)

/-- `atTop` restricted to prime numbers. -/
def primesAtTop : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

noncomputable def green_27.equivalent.answer : ℕ → ℝ :=
  fun p ↦ (1 / 2) * (Real.log p / Real.log 3) ^ 2

/--
What is the size of the smallest set $A \subset \mathbb{Z} / p\mathbb{Z}$
(with at least two elements) for which no element in the sumset $A + A$ has a unique
representation?
-/
theorem green_27.equivalent :
  green_27.equivalent.answer ~[primesAtTop] m := by
  sorry

end Green27
