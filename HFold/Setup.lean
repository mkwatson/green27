/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Referee

@[expose] public section

/-! Three passes of matching, all before choosing the isolated subset.
The signed alphabet is needed only on the last pass. -/
namespace Green27.Referee
open Finset Half Cover Slots
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I W S : Finset G} {m e r c d q n : ℕ} {a b x y z : G}

lemma restrict (h : Matches W P Q r m n x) (sub : V ⊆ W) :
    Matches V P Q r m n x := by
  obtain ⟨X, sz, f⟩ := h
  exact ⟨X, sz, fun y hy s hs sv eq => f _ (sub hy) s hs (fun i hi => sub (sv i hi)) eq⟩

theorem prepare (A V P : Finset G) (le : 4*e ≤ r) (zero : 0 ∈ V)
    (hc : V.card ≤ c*d) (pc : 0 < c) (pd : 0 < d)
    (h4 : (targets A V + V - 4 • V).card*d^5 < 4^q)
    (h2 : (targets A V - 4 • V).card*d^5 < 4^q)
    (h1 : ((V ∪ -targets A V) - 4 • (V ∪ -V)).card*d^5 < 4^q) :
    ∃ D Q B : Finset G, P ⊆ D ∧ D ⊆ Q ∧ Q ⊆ B ∧ B.card ≤ P.card + 80*(q*c) ∧
      ∀ Y ⊆ V, (∀ a ∈ Y, a ≠ 0) → (∀ a ∈ Y, Isolated V B (outer r) a) →
        Tests A V Y P D Q B e r (5*d^5) := by
  obtain ⟨D, Q, pd', dq, cq, h⟩ := joint V (targets A V) P r zero hc pc pd h4 h2
  have c' : (V ∪ -V).card ≤ (c+c)*d := (card_union_le _ _).trans
    (by rw [card_neg, add_mul]; exact Nat.add_le_add hc hc)
  obtain ⟨E, sz, last⟩ := matching (V ∪ -V) (V ∪ -targets A V) Q (nextRad r)
    (mem_union_left _ zero) c' (by omega) pd h1
  refine ⟨D, Q, Q ∪ E, pd', dq, subset_union_left, (card_union_le _ _).trans
    ((Nat.add_le_add cq sz).trans_eq (by ring)), fun Y sub nz iso =>
    ⟨zero, sub, nz, pd', dq, subset_union_left, le, iso, fun x hx => (h x hx).1,
    fun x hx => (h x hx).2, ?_, ?_⟩⟩
  · exact fun a ha => restrict (last _ (mem_union_left _ ha) 2 (by decide)) subset_union_left
  exact fun x hx => last _ (mem_union_right _ (neg_mem_neg hx)) 1 (by decide)

end
end Green27.Referee
