/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Actual
public import HFold.Stars

@[expose] public section

/-! Reduction from a cover by X names to two alphabets. Only the test
sums are separated. Individual letters can have large clusters. -/
namespace Green27.Referee.Positions
open Finset Half Slots Tableaux
open scoped Classical Pointwise
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 550000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {X V A T P D Q : Finset G} {m r e : ℕ} {a b c x y z : G}
  {f : G → Bool → G}

def pos (X D : Finset G) (r : ℕ) (f : G → Bool → G) (y : G) :=
  (X ×ˢ (univ : Finset Bool)).filter fun p => Cost D (2*r+5) (y-f p.1 p.2)

def opp (f : G → Bool → G) (p : G × Bool) := f p.1 (!p.2)

def nbr (X D : Finset G) (r : ℕ) (f : G → Bool → G) (y : G) :=
  (pos X D r f y).image (opp f)

structure Chart (A X V T P D Q : Finset G) (e r : ℕ) (f : G → Bool → G) : Prop where
  zero : 0 ∈ V
  tx : T ⊆ X
  xa : X ⊆ A
  pd : P ⊆ D
  dq : D ⊆ Q
  small : 4*e ≤ r
  rows : Rows A X P e (r-3*e)
  iso : ∀ a ∈ T, Isolated X Q (outer r) a
  mem : ∀ a ∈ X, ∀ b, f a b ∈ V
  assign : ∀ a ∈ X, Cost P e (a-(f a true + f a false))

lemma Chart.pq (H : Chart A X V T P D Q e r f) : P ⊆ Q := H.pd.trans H.dq

lemma Chart.val (H : Chart A X V T P D Q e r f) (h : a ∈ X) (s : Bool) :
    Cost P e (a-(f a s+f a (!s))) := by
  cases s
  · simpa [add_comm] using H.assign a h
  exact H.assign a h

lemma Chart.inside (H : Chart A X V T P D Q e r f) (y : G) :
    nbr X D r f y ⊆ V := by
  rintro _ h
  obtain ⟨⟨u, s⟩, mem, rfl⟩ := mem_image.mp h
  exact H.mem u (mem_product.mp (mem_filter.mp mem).1).1 _

lemma Chart.positive (_H : Chart A X V T P D Q e r f) (ha : a ∈ X) (s : Bool) :
    0 < (nbr X D r f (f a s)).card := by
  apply card_pos.mpr
  refine ⟨_, mem_image_of_mem (opp f) (show (a, s) ∈ pos X D r f (f a s) from ?_)⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_univ _⟩, by simp [Cost.zero]⟩

lemma Chart.identify (H : Chart A X V T P D Q e r f) (ha : a ∈ T) (hb : b ∈ X)
    (s t : Bool) (g : Cost Q (outer r-e-e) ((f a s+f a (!s))-(f b t+f b (!t)))) :
    a=b := by
  have le := H.small
  have j := ((H.val (H.tx ha) s).up H.pq le_rfl).plus g
  have v := j.minus ((H.val hb t).up H.pq le_rfl)
  rw [show a-(f a s+f a (!s))+((f a s+f a (!s))-(f b t+f b (!t)))-
      (b-(f b t+f b (!t)))=a-b by abel] at v
  exact H.iso _ ha _ hb (v.up Subset.rfl (by unfold outer; omega))

lemma Chart.volume (H : Chart A X V T P D Q e r f) :
    ∑ a ∈ T, (nbr X D r f (f a true)).card*(nbr X D r f (f a false)).card ≤ 4*X.card^2 := by
  let B := X ×ˢ (univ : Finset Bool)
  have count : B.card^2 = 4*X.card^2 := by simp [B]; ring
  rw [← count]
  apply Stars.volume B (opp f) (fun a => pos X D r f (f a true))
    (fun a => pos X D r f (f a false)) (fun _ _ => ⟨filter_subset _ _, filter_subset _ _⟩)
  intro a ha b hb i hi j hj it jt
  have le := H.small
  apply H.identify ha (H.tx hb) true true
  have l : Cost D (2*r+5) (f a true-f i.1 i.2) := (mem_filter.mp hi).2
  have u : Cost D (2*r+5) (f a false-f j.1 j.2) := (mem_filter.mp hj).2
  have v : Cost D (2*r+5) (f b true-f i.1 i.2) := (mem_filter.mp it).2
  have w : Cost D (2*r+5) (f b false-f j.1 j.2) := (mem_filter.mp jt).2
  have g := (l.minus v).plus (u.minus w)
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← add_sub_add_comm] at g
  exact g.up H.dq (by unfold outer; omega)

end
end Green27.Referee.Positions
