/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Slots

/-! Two varying inputs. First force both to occur among the four output
positions. Then, if they cannot be grouped together, identify the two
opposite entries. -/
@[expose] public section

namespace Green27.Slots
open Finset Half Tableaux
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {V H P D Q X : Finset G} {m r q c d : ℕ} {x y z a b u v : G}

def Avoid (Q : Finset G) (t : ℕ) (X : Finset G) (y : G) :=
  ∀ x ∈ X, ¬Cost Q t (y-x)

omit [DecidableEq G] in
lemma pad (zero : (0:G) ∈ V) {w : Multiset G} (le : w.card ≤ 2)
    (sub : ∀ a ∈ w, a ∈ V) : ∃ a ∈ V, ∃ b ∈ V, w.sum = a+b := by
  interval_cases h : w.card
  · rw [Multiset.card_eq_zero.mp h]
    exact ⟨_, zero, _, zero, by simp⟩
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h
    exact ⟨a, sub a (by simp), _, zero, by simp⟩
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h
  exact ⟨a, sub a (by simp), b, sub b (by simp), by simp⟩

lemma two (ext : P ⊆ Q) (test : Matches V P Q r m 2 x) :
    ∃ X : Finset G, X.card ≤ (2*m+1)^2 ∧
      ∀ y ∈ V, Avoid Q (2*r+5) X y → ∀ a ∈ V, ∀ b ∈ V, Cost P r (x+y-(a+b)) →
        Cost Q (2*r+5) x ∨
        (Cost Q (2*r+5) (y-a) ∧ Cost Q (3*r+5) (x-b)) ∨
        (Cost Q (2*r+5) (y-b) ∧ Cost Q (3*r+5) (x-a)) := by
  obtain ⟨X, sz, h⟩ := test
  refine ⟨X, sz, fun y hy free a ha b hb e => ?_⟩
  have sub : ∀ t ∈ ({a, b} : Multiset G), t ∈ V := by simp [ha, hb]
  rcases h y hy {a, b} (by simp) sub (by simpa using e) with ⟨_, tu, tc⟩|⟨i, hi, ci⟩|⟨w, _, le, ew⟩
  · exact (free _ tu tc).elim
  · simp at hi
    rcases hi with rfl|rfl
    · refine .inr (.inl ⟨ci, ?_⟩)
      have t := (e.up ext le_rfl).minus ci
      rw [show x+y-(i+b)-(y-i)=x-b by abel] at t
      exact t.up Subset.rfl
    refine .inr (.inr ⟨ci, ?_⟩)
    have t := (e.up ext le_rfl).minus ci
    rw [show x+y-(a+i)-(y-i)=x-a by abel] at t
    exact t.up Subset.rfl
  left
  rwa [Multiset.card_eq_zero.mp (show w.card=0 by omega), Multiset.sum_zero, sub_zero] at ew

def Occurs (Q : Finset G) (t : ℕ) (s : Multiset G) (y : G) :=
  ∃ a ∈ s, Cost Q t (y-a)

/-- The two exception lists have different roles. X is independent of the
other letter, while Y can depend on the first one. -/
theorem force_both (zero : (0:G) ∈ V) (ext : D ⊆ Q)
    (t4 : ∀ y ∈ V, Matches V P D r m 4 (x+y))
    (t2 : Matches V D Q (2*r+5) m 2 x)
    (far : Avoid Q (3*(2*r+5)+5) V x) :
    ∃ X : Finset G, ∃ Y : G → Finset G, X.card ≤ (2*m+1)^2 ∧
      (∀ y ∈ V, (Y y).card ≤ (2*m+1)^4) ∧
      ∀ y ∈ V, ∀ z ∈ V, Avoid Q (2*(2*r+5)+5) X y → Avoid Q (2*(2*r+5)+5) X z →
        Avoid D (2*r+5) (Y y) z → Avoid D (2*r+5) (Y z) y →
        ∀ s : Multiset G, s.card = 4 → (∀ a ∈ s, a ∈ V) → Cost P r (x+y+z-s.sum) →
          Occurs D (2*r+5) s y ∧ Occurs D (2*r+5) s z := by
  obtain ⟨X, hx, check⟩ := two ext t2
  unfold Matches at t4
  choose! Y hy match4 using t4
  have one (y) (yv : y ∈ V) (z) (zv : z ∈ V)
      (ey : Avoid Q (2*(2*r+5)+5) X y) (ez : Avoid D (2*r+5) (Y y) z)
      (s : Multiset G) (sz : s.card=4) (sv : ∀ a ∈ s, a ∈ V) (e : Cost P r (x+y+z-s.sum)) :
      Occurs D (2*r+5) s z := by
    rcases match4 y yv z zv s sz sv e with ⟨_, ht, et⟩|ok|⟨w, ws, wl, ew⟩
    · exact (ez _ ht et).elim
    · exact ok
    obtain ⟨a, ha, b, hb, eq⟩ := pad zero (by omega : w.card ≤ 2)
      (fun u hu => sv _ (Multiset.mem_of_le ws hu))
    rw [eq] at ew
    rcases check y yv ey a ha b hb ew with e0|⟨_, eb⟩|⟨_, ea⟩
    · exact (far 0 zero (by rw [sub_zero]; exact e0.up Subset.rfl)).elim
    · exact (far b hb eb).elim
    exact (far a ha ea).elim
  refine ⟨X, Y, hx, hy, fun y yv z zv ey ez fy fz s sz sv e => ?_⟩
  exact ⟨one z zv y yv ez fz s sz sv (by rwa [add_right_comm x z y]),
    one y yv z zv ey fy s sz sv e⟩

/-- The entries of a representation of an admissible sum are determined
even if the competing letters come from outside the isolated set. -/
def Isolated (V Q : Finset G) (t : ℕ) (x : G) :=
  ∀ a ∈ V, Cost Q t (x-a) → x=a

lemma admissible (zero : (0:G) ∈ V) (ext : P ⊆ Q) (test : Matches V P Q r m 2 x)
    (ix : Isolated V Q (3*r+5) x) (nz : x ≠ 0) :
    ∃ X : Finset G, X.card ≤ (2*m+1)^2 ∧
      ∀ y ∈ V, Avoid Q (2*r+5) X y → Isolated V Q (3*r+5) y →
        ∀ a ∈ V, ∀ b ∈ V, Cost P r (x+y-(a+b)) →
          (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  obtain ⟨X, hX, h⟩ := two ext test
  refine ⟨X, hX, fun y hy free iy a ha b hb e => ?_⟩
  rcases h _ hy free _ ha _ hb e with h0|⟨ea, eb⟩|⟨eb, ea⟩
  · exact (nz (ix _ zero (by rw [sub_zero]; exact h0.up Subset.rfl))).elim
  · exact .inr ⟨ix _ hb eb, iy _ ha (ea.up Subset.rfl)⟩
  exact .inl ⟨ix _ ha ea, iy _ hb (eb.up Subset.rfl)⟩

/-- Run both rounds of tests with their common mark budgets. -/
theorem joint (V H P : Finset G) (r : ℕ) (z : (0:G) ∈ V)
    (hc : V.card ≤ c*d) (pc : 0 < c) (pd : 0 < d)
    (hq : (H + V - 4 • V).card*d^5 < 4^q) (hs : (H - 4 • V).card*d^5 < 4^q) :
    ∃ D Q : Finset G, P ⊆ D ∧ D ⊆ Q ∧ Q.card ≤ P.card+10*(q*(4*c)) ∧
      ∀ x ∈ H, (∀ y ∈ V, Matches V P D r (5*d^5) 4 (x+y)) ∧
        Matches V D Q (2*r+5) (5*d^5) 2 x := by
  obtain ⟨U, su, f⟩ := matching V (H+V) P r z hc pc pd hq
  obtain ⟨B, sb, g⟩ := matching V H (P ∪ U) (2*r+5) z hc pc pd hs
  exact ⟨_, _, subset_union_left, subset_union_left, (card_union_le _ _).trans
    ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega)),
    fun x hx => ⟨fun y hy => f _ (add_mem_add hx hy) _ le_rfl, g _ hx _ (by decide)⟩⟩

end
end Green27.Slots
