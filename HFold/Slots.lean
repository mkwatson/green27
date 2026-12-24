/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Supports

/-! In a short additive relation the input letter recurs, a submultiset of
actual output entries accounts for the shift, or the input is exceptional.
The same marks work for every shift in the given family. -/
@[expose] public section

namespace Green27.Slots
open Finset Tableaux Half
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {V H P D : Finset G} {m r q c d : ℕ} {h : G}

def relation (V P : Finset G) (r : ℕ) (h : G) (S : Finset G) :=
  ∃ y ∈ V, ∃ s : Multiset G, s.card ≤ 4 ∧ (∀ a ∈ s, a ∈ V) ∧
    Cost P r (h+y-s.sum) ∧ S = insert y s.toFinset

lemma sum_cost {s : Multiset G} (sub : ∀ x ∈ s, x ∈ D) : Cost D s.card s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using Cost.zero D 0
  | @cons a s ih =>
    rw [Multiset.card_cons, Multiset.sum_cons, add_comm a]
    exact (ih (fun x hx => sub _ (Multiset.mem_cons_of_mem hx))).plus
      (unit (sub a (Multiset.mem_cons_self _ _)))

def split (V P D : Finset G) (r m : ℕ) (h : G) :=
  Cost (P ∪ D) (r+5) h ∨ ∃ T ⊆ V, T.card ≤ m ∧
    ∀ y ∈ V, ∀ s : Multiset G, s.card ≤ 4 → (∀ a ∈ s, a ∈ V) →
      Cost P r (h+y-s.sum) → y ∈ T ∨ ∃ a ∈ s, a ∈ T

lemma prepare (V H P : Finset G) (r : ℕ) (hc : V.card ≤ c*d)
    (pc : 0 < c) (pd : 0 < d) (hq : H.card*d^5 < 4^q) :
    ∃ D : Finset G, D.card ≤ 5*(q*(4*c)) ∧ ∀ h ∈ H, split V P D r (5*d^5) h := by
  obtain ⟨D, sz, good⟩ := supports V H (relation V P r) hc pc pd hq
  refine ⟨D, sz, fun h hh => ?_⟩
  rcases good h hh with ⟨S, sub, y, _, s, le, _, e, rfl⟩|⟨T, ct, hit⟩
  · left
    have hy : y ∈ D := sub (mem_insert_self _ _)
    have hs : ∀ a ∈ s, a ∈ D :=
      fun a ha => sub (mem_insert_of_mem (Multiset.mem_toFinset.mpr ha))
    have t := (e.up (show P ⊆ P ∪ D from subset_union_left) le_rfl).plus
      (((sum_cost hs).minus (unit hy)).up (show D ⊆ P ∪ D from subset_union_right)
          (show s.card+1 ≤ 5 by omega))
    rwa [show h+y-s.sum+(s.sum-y)=h by abel] at t
  right
  refine ⟨T ∩ V, inter_subset_right, (card_le_card inter_subset_left).trans ct, ?_⟩
  intro y hy s le sub e
  have sv : insert y s.toFinset ⊆ V :=
    insert_subset hy (fun _ ha => sub _ (Multiset.mem_toFinset.mp ha))
  have size : (insert y s.toFinset).card ≤ 5 :=
    (card_insert_le _ _).trans (by have := Multiset.toFinset_card_le s; omega)
  have n := hit _ sv (insert_nonempty _ _) size ⟨y, hy, s, le, sub, e, rfl⟩
  obtain ⟨a, ha, at'⟩ := not_disjoint_iff.mp n
  have mem := mem_inter.mpr ⟨at', sv ha⟩
  rcases mem_insert.mp ha with rfl|ha
  · exact .inl mem
  exact .inr ⟨_, Multiset.mem_toFinset.mp ha, mem⟩

def Matches (V P Q : Finset G) (r m n : ℕ) (h : G) :=
  ∃ X : Finset G, X.card ≤ (2*m+1)^n ∧
    ∀ y ∈ V, ∀ s : Multiset G, s.card = n → (∀ a ∈ s, a ∈ V) →
      Cost P r (h+y-s.sum) →
      (∃ x ∈ X, Cost Q (2*r+5) (y-x)) ∨
      (∃ a ∈ s, Cost Q (2*r+5) (y-a)) ∨
      (∃ w ≤ s, w.card+2 ≤ n ∧ Cost Q (2*r+5) (h-w.sum))

lemma tree (z : (0:G) ∈ V)
    (cases : ∀ u ∈ H - 4 • V, split V P D r m u)
    {n : ℕ} (le : n ≤ 4) (hh : h ∈ H - (4-n) • V) :
    Matches V P (P ∪ D) r m n h := by
  induction n generalizing h with
  | zero =>
    refine ⟨{-h}, by simp, fun y hy s hc hs e => .inl ⟨_, mem_singleton_self _, ?_⟩⟩
    have t := e.up (show P ⊆ P ∪ D from subset_union_left) (show r ≤ 2*r+5 by omega)
    rw [Multiset.card_eq_zero.mp hc, Multiset.sum_zero, sub_zero] at t
    rwa [sub_neg_eq_add, add_comm y h]
  | succ n ih =>
    have hh' := sub_subset_sub (Subset.refl H)
      (nsmul_subset_nsmul (Subset.refl V) z (show 4-(n+1) ≤ 4 by omega)) hh
    rcases cases _ hh' with low|⟨T, tv, sz, hit⟩
    · refine ⟨∅, by simp, fun y hy s hc hs e => .inr ?_⟩
      by_cases hn : n=0
      · subst n
        obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc
        refine .inl ⟨a, by simp, ?_⟩
        have t := (e.up (show P ⊆ P ∪ D from subset_union_left) le_rfl).minus low
        rw [Multiset.sum_singleton, show h+y-a-h=y-a by abel] at t
        exact t.up Subset.rfl
      exact .inr ⟨0, Multiset.zero_le _, by simp; omega,
          by simpa using (low.up Subset.rfl (show r+5 ≤ 2*r+5 by omega))⟩
    have step (a) (ha : a ∈ T) : Matches V P (P ∪ D) r m n (h-a) := by
      apply ih (by omega)
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hh
      have mem := add_mem_add hv (tv ha)
      rw [← succ_nsmul, show 4-(n+1)+1=4-n by omega] at mem
      exact mem_sub.mpr ⟨_, hu, _, mem, by abel⟩
    unfold Matches at step
    choose! X size use using step
    refine ⟨T ∪ T.biUnion X, (card_union_le _ _).trans ?_, ?_⟩
    · have h := card_biUnion_le_card_mul T X _ size
      have p : 1 ≤ (2*m+1)^n := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [pow_succ]
      nlinarith only [h, sz, Nat.mul_le_mul_right ((2*m+1)^n) sz,
        Nat.mul_le_mul_left m p, p]
    intro y hy s hc hs e
    rcases hit y hy s (by omega) hs e with yt|⟨a, ha, at'⟩
    · exact .inl ⟨y, mem_union_left _ yt, by rw [sub_self]; exact Cost.zero _ _⟩
    obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.card_cons] at hc
    rw [Multiset.sum_cons, show h+y-(a+b.sum)=h-a+y-b.sum by abel] at e
    rcases use a at' y hy b (by omega) (fun t ht => hs _ (Multiset.mem_cons_of_mem ht)) e with
      ⟨x, hx, xl⟩|⟨x, hx, xl⟩|⟨w, wb, wl, we⟩
    · exact .inl ⟨_, mem_union_right _ (mem_biUnion.mpr ⟨_, at', hx⟩), xl⟩
    · exact .inr (.inl ⟨_, Multiset.mem_cons_of_mem hx, xl⟩)
    exact .inr (.inr ⟨a ::ₘ w, Multiset.cons_le_cons _ wb, by rw [Multiset.card_cons]; omega,
      by rwa [Multiset.sum_cons, show h-(a+w.sum)=h-a-w.sum by abel]⟩)

/-- Uniform conclusion for all short rows. Even in the last branch the
submultiset consists of actual output positions, including multiplicities. -/
theorem matching (V H P : Finset G) (r : ℕ) (z : (0:G) ∈ V)
    (hc : V.card ≤ c*d) (pc : 0 < c) (pd : 0 < d) (hq : (H - 4 • V).card*d^5 < 4^q) :
    ∃ D : Finset G, D.card ≤ 5*(q*(4*c)) ∧
      ∀ h ∈ H, ∀ n ≤ 4, Matches V P (P ∪ D) r (5*d^5) n h := by
  obtain ⟨D, sz, test⟩ := prepare V _ P r hc pc pd hq
  refine ⟨D, sz, fun h hh n le => tree z test le ?_⟩
  simpa using sub_mem_sub hh (zero_mem_nsmul (n := 4-n) z)

end
end Green27.Slots
