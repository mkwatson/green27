/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Descent
public import SpotProgram.PrimeLower

@[expose] public section

/-! Everything in the remaining sufficient hypothesis is scalar arithmetic.
In particular it quantifies over neither finite sets nor minimizers. -/
namespace Green27.Referee
open Finset Half Slots Tableaux Cover Real Filter Asymptotics
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem finite_lower {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G] {p : ℕ} (hp : (Nat.card G).minFac = p) {A : Finset G}
    (size : 2 ≤ A.card) (ok : HasNoUniqueRepresentation A)
    {ε : ℝ} (he : 0 < ε) {C : Parameters} (H : C.Fits p A.card ε) :
    (1/2-ε)*(log p/log 3)^2 ≤ (A.card:ℝ) := by
  obtain ⟨h⟩ := H.profile hp (card_pos.mp (by omega)) ((Fidelity.same_pairs _).mp ok)
  exact h.lower hp he size ok

def Arithmetic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop,
    ∀ n : ℕ, Color.primeLowerConstant * (log p)^2 ≤ n → (n:ℝ) ≤ (log p/log 3)^2 →
      ∃ C : Parameters, C.Fits p n ε

end
end Green27.Referee
