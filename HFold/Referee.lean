/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Doubles
public import HFold.Stars
public import HFold.Certificate

@[expose] public section

/-! Finite tests for the graph of occupied names. The graph uses radius e.
The matching tests start at r ≥ 4e. Enlargements change the tests only. -/
namespace Green27.Referee
open Finset Half Cover Slots
open scoped Classical Pointwise
noncomputable section
set_option maxRecDepth 4096

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I W S : Finset G} {m e r t : ℕ} {a b x y z l : G}

def near (r : ℕ) := 3*(2*r+5)+5
def nextRad (r : ℕ) := r+near r
def outer (r : ℕ) := 200*(r+1)
def targets (A V : Finset G) := A ∪ (V+V)
def width (m : ℕ) := (2*m+1)^2
def misses (m : ℕ) := width m + (2*m+1)^4 + 1

structure Tests (A V Y P D Q B : Finset G) (e r m : ℕ) : Prop where
  zero : 0 ∈ V
  good : Y ⊆ V
  nz : ∀ a ∈ Y, a ≠ 0
  pd : P ⊆ D
  dq : D ⊆ Q
  qb : Q ⊆ B
  le : 4*e ≤ r
  iso : ∀ a ∈ Y, Isolated V B (outer r) a
  four : ∀ x ∈ targets A V, ∀ y ∈ V, Matches V P D r m 4 (x+y)
  two : ∀ x ∈ targets A V, Matches V D Q (2*r+5) m 2 x
  pairs : ∀ a ∈ V, Matches V Q B (nextRad r) m 2 a
  one : ∀ x ∈ targets A V, Matches (V ∪ -V) Q B (nextRad r) m 1 (-x)

lemma Tests.pq (H : Tests A V Y P D Q B e r m) : P ⊆ Q := H.pd.trans H.dq
lemma Tests.pb (H : Tests A V Y P D Q B e r m) : P ⊆ B := H.pq.trans H.qb

lemma single (H : Matches V P Q t m 1 x) :
    ∃ F : Finset G, F.card ≤ 2*m+1 ∧
      ∀ y ∈ V, Avoid Q (2*t+5) F y → ∀ i ∈ V, Cost P t (x+y-i) →
        Cost Q (2*t+5) (y-i) := by
  obtain ⟨F, hf, h⟩ := H
  refine ⟨F, by simpa using hf, fun y hy out i hi f => ?_⟩
  rcases h y hy {i} (by simp) (by simpa) (by simpa using f) with
    ⟨z, hz, bad⟩|⟨a, ha, g⟩|⟨w, _, hw, _⟩
  · exact (out z hz bad).elim
  · simpa using (show a=i from by simpa using ha) ▸ g
  omega

lemma Tests.letter (H : Tests A V Y P D Q B e r m) (ha : a ∈ V) :
    a ∈ targets A V := mem_union_right _ (by simpa using add_mem_add ha H.zero)

lemma target_pair (ha : a ∈ V) (hb : b ∈ V) : a+b ∈ targets A V :=
  mem_union_right _ (add_mem_add ha hb)

/-- A one-entry test on the signed alphabet bounds the entire set of good
first coordinates of representations. No matching on the pairs is needed. -/
lemma Tests.list (H : Tests A V Y P D Q B e r m)
    (hx : x ∈ targets A V) (far : ¬Cost B (outer r) x) :
    ∃ F ⊆ Y, F.card ≤ 2*m+1 ∧
      ∀ a ∈ Y, ∀ b ∈ V, Cost Q (nextRad r) (x-(a+b)) → a ∈ F := by
  obtain ⟨F, sz, h⟩ := single (H.one _ hx)
  let f := fun a => ¬Avoid B (2*nextRad r+5) F a
  have bound : 2*nextRad r+5+(2*nextRad r+5) ≤ outer r := by
    unfold nextRad near outer; omega
  refine ⟨Y.filter f, filter_subset _ _,
    (excluded F H.good (fun a ha => (H.iso a ha).down Subset.rfl bound)).trans sz, ?_⟩
  intro a ha b hb eq
  refine mem_filter.mpr ⟨ha, fun out => far ?_⟩
  change Avoid B (2*nextRad r+5) F a at out
  have q := h a (mem_union_left _ (H.good ha)) out (-b)
    (mem_union_right _ (neg_mem_neg hb)) (by rw [show -x+a- -b = a+b-x by abel]; exact eq.rev)
  have g := (eq.up H.qb le_rfl).plus q
  rw [show x-(a+b)+(a- -b)=x by abel] at g
  exact g.up Subset.rfl (by unfold nextRad near outer; omega)

/-- For each fixed nonzero good i there are few good z near i+V. -/
lemma Tests.summands (H : Tests A V Y P D Q B e r m)
    (ha : a ∈ Y) :
    ∃ F : Finset G, F.card ≤ 2*m+1 ∧
      ∀ z ∈ Y, ∀ b ∈ V, Cost Q (nextRad r) (z-(a+b)) → z ∈ F := by
  obtain ⟨F, sz, h⟩ := single (H.one a (H.letter (H.good ha)))
  have bound : 2*nextRad r+5+(2*nextRad r+5) ≤ outer r := by
    unfold nextRad near outer; omega
  refine ⟨_, (excluded F H.good (fun i hi => (H.iso i hi).down Subset.rfl bound)).trans sz, ?_⟩
  intro z hz b hb eq
  refine mem_filter.mpr ⟨hz, fun out => H.nz a ha (H.iso a ha 0 H.zero ?_)⟩
  change Avoid B (2*nextRad r+5) F z at out
  have q := h z (mem_union_left _ (H.good hz)) out b (mem_union_left _ hb)
    (by rw [show -a+z-b=z-(a+b) by abel]; exact eq)
  have g := q.minus (eq.up H.qb le_rfl)
  rw [show z-b-(z-(a+b))=a-0 by abel] at g
  exact g.up Subset.rfl (by unfold nextRad near outer; omega)

def Unique (V Q : Finset G) (r : ℕ) (a b : G) :=
  ∀ i ∈ V, ∀ j ∈ V, Cost Q (nextRad r) (a+b-(i+j)) →
    (a=i ∧ b=j) ∨ (a=j ∧ b=i)

lemma Tests.few (H : Tests A V Y P D Q B e r m) (ha : a ∈ Y) :
    (Y.filter fun b => ¬Unique V Q r a b).card ≤ width m := by
  have lo : 3*nextRad r+5 ≤ outer r := by unfold nextRad near outer; omega
  have hi : 2*nextRad r+5+(2*nextRad r+5) ≤ outer r := by
    unfold nextRad near outer; omega
  obtain ⟨F, sz, h⟩ := admissible H.zero H.qb (H.pairs a (H.good ha))
    ((H.iso a ha).down Subset.rfl lo) (H.nz _ ha)
  apply le_trans _ ((excluded F H.good
    (fun i hi' => (H.iso i hi').down Subset.rfl hi)).trans sz)
  apply card_le_card
  intro b hb
  obtain ⟨hy, bad⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hy, fun ok => bad (h b (H.good hy) ok ((H.iso b hy).down Subset.rfl lo))⟩

lemma Tests.unique_far (H : Tests A V Y P D Q B e r m)
    (ha : a ∈ Y) (hb : b ∈ Y) (uq : Unique V Q r a b) :
    Avoid Q (near r) V (a+b) := by
  intro i hi f
  have up := f.up (Subset.refl Q) (show near r ≤ nextRad r by unfold nextRad; omega)
  rcases uq i hi 0 H.zero (by rwa [add_zero]) with h|h
  · exact H.nz b hb h.2
  exact H.nz a ha h.1

def Rule (W B : Finset G) (k t : ℕ) (u : G) :=
  ∃ y ∈ W, y ≠ u ∧ Arrow W B k t u y

lemma pair_of_near (zero : 0 ∈ W) (nz : a ≠ 0) (hy : y ∈ W)
    (f : Cost P r (a+a-y)) : Rule W P 2 r a := by
  refine ⟨0, zero, nz.symm, y, by simpa, ?_⟩
  simpa [two_nsmul] using f

lemma pair_of_change (hi : x ∈ W) (hj : y ∈ W)
    (f : Cost P r (a+a-(x+y))) (ne : x ≠ a ∨ y ≠ a) : Rule W P 2 r a := by
  rcases ne with h|h
  · exact ⟨_, hi, h, y, by simpa, by simpa [two_nsmul] using f⟩
  exact ⟨_, hj, h, x, by simpa, by simpa [two_nsmul, add_comm y x] using f⟩

lemma Rule.raise (h : Rule W P m t a) (sub : P ⊆ B) (le : t ≤ r) : Rule W B m r a := by
  obtain ⟨y, hy, n, v, hv, f⟩ := h
  exact ⟨y, hy, n, v, hv, f.up sub le⟩

lemma Rule.succ (h : Rule W P m t a) (ha : a ∈ W) (pos : 0 < m) :
    Rule W P (m+1) t a := by
  obtain ⟨y, hy, n, v, hv, f⟩ := h
  have g := add_mem_add hv ha
  rw [← succ_nsmul, Nat.sub_add_cancel pos] at g
  refine ⟨y, hy, n, v+a, by simpa using g, ?_⟩
  rw [succ_nsmul]
  convert f using 1
  abel

end
end Green27.Referee
