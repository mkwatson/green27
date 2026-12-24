/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Positions

@[expose] public section

/-! Passing from a square cover to a pair of alphabets. The exceptional
sets may depend on one letter. Only the test names need to be isolated. -/
namespace Green27.Referee.Positions
open Finset Half Slots Tableaux
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {X V A T P D Q : Finset G} {m r e h : ℕ} {a b c x y z u v : G}
  {f : G → Bool → G}

lemma Chart.exceptions (H : Chart A X V T P D Q e r f) (s : Bool)
    (L : G → Finset G) (sz : ∀ y ∈ V, (L y).card ≤ h) :
    ∃ F : Finset G, F.card ≤ V.card*h ∧ ∀ a ∈ T, a ∉ F →
      Avoid Q (2*(2*r+5)+5) (L (f a s)) (f a (!s)) := by
  let C (y z : G) := T.filter fun a => f a s = y ∧ Cost Q (2*(2*r+5)+5) (f a (!s)-z)
  have tiny (y z) : (C y z).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨at', ay, ea⟩ := mem_filter.mp ha
    obtain ⟨bt, by', eb⟩ := mem_filter.mp hb
    apply H.identify at' (H.tx bt) s s
    rw [ay, by', add_sub_add_left_eq_sub]
    have g := ea.minus eb
    rw [sub_sub_sub_cancel_right] at g
    exact g.up Subset.rfl (by have := H.small; unfold outer; omega)
  refine ⟨V.biUnion fun y => (L y).biUnion (C y), ?_, fun a ha no z hz bad => no ?_⟩
  · apply card_biUnion_le_card_mul
    intro y hy
    exact (card_biUnion_le_card_mul _ _ 1 (fun i _ => tiny y i)).trans
      (by rw [mul_one]; exact sz y hy)
  exact mem_biUnion.mpr ⟨_, H.mem _ (H.tx ha) s, mem_biUnion.mpr
    ⟨_, hz, mem_filter.mpr ⟨ha, rfl, bad⟩⟩⟩

def entries (f : G → Bool → G) (u v : G) : Multiset G :=
  {f u true, f u false, f v true, f v false}

lemma locate (g : Occurs D h (entries f u v) y) :
    (∃ s, Cost D h (y-f u s)) ∨ (∃ s, Cost D h (y-f v s)) := by
  obtain ⟨a, ha, eq⟩ := g
  simp [entries] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact .inl ⟨true, eq⟩
  · exact .inl ⟨false, eq⟩
  · exact .inr ⟨true, eq⟩
  exact .inr ⟨false, eq⟩

lemma Chart.split (H : Chart A X V T P D Q e r f) (ha : a ∈ T)
    (hu : u ∈ X) (nu : u ≠ a)
    (apart : ¬Cost Q (2*(2*r+5)+5) (f a false-f a true))
    (g : ∃ s, Cost D (2*r+5) (f a true-f u s))
    (j : ∃ s, Cost D (2*r+5) (f a false-f u s)) : False := by
  obtain ⟨s, gs⟩ := g
  obtain ⟨t, jt⟩ := j
  by_cases st : s=t
  · subst t
    have eq := jt.minus gs
    rw [sub_sub_sub_cancel_right] at eq
    exact apart (eq.up H.dq (by omega))
  have ts : t = !s := by cases s <;> cases t <;> first | rfl | exact (st rfl).elim
  subst t
  have eq := gs.plus jt
  rw [← add_sub_add_comm] at eq
  exact nu (H.identify ha hu true s (eq.up H.dq (by have := H.small; unfold outer; omega))).symm

lemma Chart.opposite (H : Chart A X V T P D Q e r f) (hu : u ∈ X) (hv : v ∈ X)
    (g : ∃ s, Cost D (2*r+5) (y-f u s))
    (j : ∃ s, Cost D (2*r+5) (z-f v s))
    (a : Cost P r (x+y+z-((f u true+f u false)+(f v true+f v false)))) :
    x ∈ (nbr X D r f y + nbr X D r f z) + (outer r • signed Q) := by
  obtain ⟨s, gs⟩ := g
  obtain ⟨t, jt⟩ := j
  have mem (i) (hi : i ∈ X) (b : Bool) (w) (c : Cost D (2*r+5) (w-f i b)) :
      f i (!b) ∈ nbr X D r f w :=
    mem_image.mpr ⟨(i, b), mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_univ _⟩, c⟩, rfl⟩
  have val (i : G) (b : Bool) : f i true+f i false=f i b+f i (!b) := by
    cases b <;> simp [add_comm]
  rw [val u s, val v t] at a
  have eq := (a.up H.pd le_rfl).minus (gs.plus jt)
  rw [show x+y+z-(f u s+f u (!s)+(f v t+f v (!t)))-(y-f u s+(z-f v t)) =
    x-(f u (!s)+f v (!t)) by abel] at eq
  exact mem_add.mpr ⟨_, add_mem_add (mem _ hu _ _ gs) (mem _ hv _ _ jt), _,
    eq.up H.dq (show r+(2*r+5+(2*r+5)) ≤ outer r by unfold outer; omega), by abel⟩

lemma Chart.success (H : Chart A X V T P D Q e r f) (ha : a ∈ T) (hx : x ∈ A)
    (apart : ¬Cost Q (2*(2*r+5)+5) (f a false-f a true))
    (typ : ∀ s : Multiset G, s.card = 4 → (∀ i ∈ s, i ∈ V) →
      Cost P r (x+f a true+f a false-s.sum) →
      Occurs D (2*r+5) s (f a true) ∧ Occurs D (2*r+5) s (f a false)) :
    x ∈ (nbr X D r f (f a true) + nbr X D r f (f a false)) + (outer r • signed Q) := by
  obtain ⟨u, hu, v, hv, nu, nv, eq, _, _⟩ :=
    H.rows _ hx a ⟨a, mem_filter.mpr ⟨H.xa (H.tx ha), by rw [sub_self]; exact Cost.zero _ _⟩⟩
  have g := ((eq.minus (H.assign a (H.tx ha))).plus (H.assign u hu)).plus (H.assign v hv)
  rw [show x+a-(u+v)-(a-(f a true+f a false))+(u-(f u true+f u false))+
    (v-(f v true+f v false)) =
    x+f a true+f a false-((f u true+f u false)+(f v true+f v false)) by abel] at g
  have gg := g.up (Subset.rfl : P ⊆ P) (show r-3*e+e+e+e ≤ r by have := H.small; omega)
  obtain ⟨j, k⟩ := typ (entries f u v) (by simp [entries]) (by
    simp [entries, H.mem u hu, H.mem v hv]) (by simpa [entries, add_assoc] using gg)
  rcases locate j with j|j <;> rcases locate k with k|k
  · exact (H.split ha hu nu apart j k).elim
  · exact H.opposite hu hv j k gg
  · exact H.opposite hv hu j k (by rwa [add_comm (f v true + f v false)])
  exact (H.split ha hv nv apart j k).elim

end
end Green27.Referee.Positions
