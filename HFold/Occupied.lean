/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Crossing
public import SpotProgram.CoverFibres

@[expose] public section

/-! Transfer an actual exit to the graph of occupied sums. An admissible
nonedge forces crossed edges. A diagonal either changes or forces both
the loop and the edge between the two test letters. -/
namespace Green27.Slots
open Finset Half Cover
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V P D : Finset G} {r t : ℕ} {x y z a b : G}

def Typical (V P : Finset G) (r : ℕ) (x y z : G) :=
  ∀ s : Multiset G, s.card = 4 → (∀ i ∈ s, i ∈ V) → Cost P r (x+y+z-s.sum) →
    y ∈ s ∧ z ∈ s

theorem typical_of_occurs (iy : Isolated V D t y) (iz : Isolated V D t z)
    (h : ∀ s : Multiset G, s.card = 4 → (∀ i ∈ s, i ∈ V) → Cost P r (x+y+z-s.sum) →
       Occurs D t s y ∧ Occurs D t s z) : Typical V P r x y z := by
  intro s hs sv e
  obtain ⟨⟨i, hi, ei⟩, ⟨j, hj, ej⟩⟩ := h _ hs sv e
  exact ⟨(iy i (sv _ hi) ei).symm ▸ hi, (iz j (sv _ hj) ej).symm ▸ hj⟩

lemma regroup (good : G → G → Prop) (swap : ∀ i j, good i j → good j i)
    (typ : Typical V P r x y z) (ne : y ≠ z)
    {i j k l : G} (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V) (hl : l ∈ V)
    (e : Cost P r (x+y+z-(i+j+(k+l)))) (ok : good (i+j) (k+l)) :
    ∃ u ∈ V, ∃ v ∈ V, Cost P r (x-(u+v)) ∧
      (good (y+z) (u+v) ∨ good (y+u) (z+v)) := by
  have h := typ {i, j, k, l} (by simp) (by simp [hi, hj, hk, hl])
    (by simpa [add_assoc] using e)
  simp at h
  have step (u v w : G) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
      (mem : z=u ∨ z=v ∨ z=w) (g : good (y+u) (v+w))
      (f : Cost P r (x+y+z-(y+u+(v+w)))) :
      ∃ u ∈ V, ∃ v ∈ V, Cost P r (x-(u+v)) ∧
        (good (y+z) (u+v) ∨ good (y+u) (z+v)) := by
    rcases mem with h|h|h
    · subst u
      exact ⟨_, hv, _, hw, by convert f using 1; abel, .inl g⟩
    · subst v
      exact ⟨_, hu, _, hw, by convert f using 1; abel, .inr g⟩
    subst w
    exact ⟨_, hu, _, hv, by convert f using 1; abel, .inr (by rwa [add_comm z v])⟩
  obtain ⟨hy, hz⟩ := h
  rcases hy with h|h|h|h
  · subst i
    exact step j k l hj hk hl (by grind) ok e
  · subst j
    exact step i k l hi hk hl (by grind) (by rwa [add_comm y i]) (by rwa [add_comm y i])
  · subst k
    exact step l i j hl hi hj (by grind) (swap _ _ ok) (by convert e using 1; abel)
  subst l
  exact step k i j hk hi hj (by grind) (by rw [add_comm y k]; exact swap _ _ ok)
    (by convert e using 1; abel)

def Changed (A P : Finset G) (r : ℕ) (s t u v : G) :=
  occupied A P r u ∧ occupied A P r v ∧ ¬ ((u=s ∧ v=t) ∨ (u=t ∧ v=s))

lemma exchange (ex : Exchanges A V P r) (hy : occupied A P r (a+y))
    (hz : occupied A P r (b+z)) (ne : y ≠ z) (typ : Typical V P (4*r) (a+b) y z) :
    ∃ u ∈ V, ∃ v ∈ V, Cost P (4*r) (a+b-(u+v)) ∧
      (Changed A P r (a+y) (b+z) (y+z) (u+v) ∨
       Changed A P r (a+y) (b+z) (y+u) (z+v)) := by
  obtain ⟨i, hi, j, hj, k, hk, l, hl, e, ok⟩ := ex _ _ hy hz
  apply regroup (Changed A P r (a+y) (b+z)) _ typ ne hi hj hk hl _ ok
  · rintro u v ⟨hu, hv, h⟩
    exact ⟨hv, hu, by tauto⟩
  rwa [show a+b+y+z=a+y+(b+z) by abel]

theorem nonedge (ex : Exchanges A V P r) (hy : occupied A P r (a+y))
    (hz : occupied A P r (b+z)) (ne : y ≠ z) (typ : Typical V P (4*r) (a+b) y z)
    (missing : ¬occupied A P r (a+b))
    (unique : ∀ i ∈ V, ∀ j ∈ V, Cost P (4*r) (a+b-(i+j)) →
      (a=i ∧ b=j) ∨ (a=j ∧ b=i)) :
    occupied A P r (a+z) ∧ occupied A P r (b+y) := by
  obtain ⟨u, hu, v, hv, e, h⟩ := exchange ex hy hz ne typ
  rcases unique u hu v hv e with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · rcases h with h|h
    · exact (missing h.2.1).elim
    exact (h.2.2 (.inl ⟨add_comm _ _, add_comm _ _⟩)).elim
  rcases h with h|h
  · exact (missing (by rw [add_comm]; exact h.2.1)).elim
  exact ⟨by rw [add_comm]; exact h.2.1, by rw [add_comm]; exact h.1⟩

theorem diagonal (ex : Exchanges A V P r) (hy : occupied A P r (a+y))
    (hz : occupied A P r (a+z)) (ne : y ≠ z) (typ : Typical V P (4*r) (a+a) y z) :
    (occupied A P r (a+a) ∧ occupied A P r (y+z)) ∨
      ∃ u ∈ V, ∃ v ∈ V, Cost P (4*r) (a+a-(u+v)) ∧
        (u ≠ a ∨ v ≠ a) ∧
        ((occupied A P r (y+u) ∧ occupied A P r (z+v)) ∨ occupied A P r (y+z)) := by
  obtain ⟨u, hu, v, hv, e, h⟩ := exchange ex hy hz ne typ
  by_cases orig : u=a ∧ v=a
  · obtain ⟨rfl, rfl⟩ := orig
    rcases h with h|h
    · exact .inl ⟨h.2.1, h.1⟩
    exact (h.2.2 (.inl ⟨add_comm _ _, add_comm _ _⟩)).elim
  refine .inr ⟨_, hu, _, hv, e, by tauto, ?_⟩
  exact h.elim (fun h => .inr h.1) (fun h => .inl ⟨h.1, h.2.1⟩)

/-- An actual point against an edge. Excluding the test name on *both*
outputs is what forces the two incidences in the conclusion. -/
theorem crossed (typ : Typical V P t x y z) (ne : y ≠ z)
    {i j k l : G} (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V) (hl : l ∈ V)
    (e : Cost P t (x+y+z-(i+j+(k+l))))
    (u : occupied A P r (i+j)) (v : occupied A P r (k+l))
    (un : i+j ≠ y+z) (vn : k+l ≠ y+z) :
    ∃ a ∈ V, ∃ b ∈ V, Cost P t (x-(a+b)) ∧
      occupied A P r (y+a) ∧ occupied A P r (z+b) := by
  let good := fun w g => occupied A P r w ∧ occupied A P r g ∧ w ≠ y+z ∧ g ≠ y+z
  have swap : ∀ w g, good w g → good g w :=
    fun w g h => ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  obtain ⟨a, ha, b, hb, f, h⟩ := regroup good swap typ ne hi hj hk hl e ⟨u, v, un, vn⟩
  rcases h with h|h
  · exact (h.2.2.1 rfl).elim
  exact ⟨_, ha, _, hb, f, h.1, h.2.1⟩

variable {U T Q : Finset G} {m : ℕ}

/-- Each exceptional ball contains at most one of the separated tests.
The exceptional centers themselves need not be letters. -/
lemma excluded (X : Finset G) (sub : T ⊆ V)
    (iso : ∀ y ∈ T, Isolated V D (t+t) y) :
    (T.filter fun y => ¬Avoid D t X y).card ≤ X.card := by
  let B := T.filter fun y => ¬Avoid D t X y
  have f (y) (hy : y ∈ B) : ∃ a ∈ X, Cost D t (y-a) := by
    have h := (mem_filter.mp hy).2
    unfold Avoid at h
    push Not at h
    exact h
  choose! a ha h using f
  apply card_le_card_of_injOn a ha
  intro y hy z hz eq
  apply iso y (mem_filter.mp hy).1 z (sub (mem_filter.mp hz).1)
  have e := (h y hy).minus (h z hz)
  rwa [eq, sub_sub_sub_cancel_right] at e

omit [AddCommGroup G] in
lemma rectangle {p : G → G → Prop} (f g : G → Finset G)
    (hf : ∀ y ∈ U, (f y).card ≤ m) (hg : ∀ z ∈ T, (g z).card ≤ m)
    (hu : 2*m < U.card) (ht : 2*m < T.card)
    (force : ∀ y ∈ U, ∀ z ∈ T, z ∉ f y → y ∉ g z → p y z) :
    ∃ y ∈ U, ∃ z ∈ T, p y z := by
  let L := U.biUnion fun y => ({y} : Finset G) ×ˢ f y
  let R := T.biUnion fun z => g z ×ˢ ({z} : Finset G)
  have hL : L.card ≤ U.card*m :=
    card_biUnion_le_card_mul _ _ _ fun y hy => by simpa using hf y hy
  have hR : R.card ≤ T.card*m :=
    card_biUnion_le_card_mul _ _ _ fun z hz => by simpa using hg z hz
  have lt : (L ∪ R).card < (U ×ˢ T).card := by
    rw [card_product]
    have uh : 0 < U.card := by omega
    have th : 0 < T.card := by omega
    apply lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add hL hR))
    nlinarith only [Nat.mul_lt_mul_of_pos_left hu th, Nat.mul_lt_mul_of_pos_left ht uh]
  obtain ⟨⟨y, z⟩, mem, nmem⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨uy, tz⟩ := mem_product.mp mem
  exact ⟨_, uy, _, tz, force _ uy _ tz
    (fun h => nmem (mem_union_left _ (mem_biUnion.mpr
      ⟨_, uy, mem_product.mpr ⟨mem_singleton_self _, h⟩⟩)))
    (fun h => nmem (mem_union_right _ (mem_biUnion.mpr
      ⟨_, tz, mem_product.mpr ⟨h, mem_singleton_self _⟩⟩)))⟩

lemma Isolated.down {s : ℕ} (h : Isolated V Q r x) (sub : D ⊆ Q) (le : s ≤ r) :
    Isolated V D s x := fun _ ha e => h _ ha (Cost.up e sub le)

def threshold (m : ℕ) := (2*m+1)^2 + 2*((2*m+1)^4+1)
def scale (r : ℕ) := 2*(2*(2*r+5)+5)

theorem test_rectangle (zero : (0:G) ∈ V) (ext : D ⊆ Q)
    (t4 : ∀ y ∈ V, Matches V P D r m 4 (x+y))
    (t2 : Matches V D Q (2*r+5) m 2 x)
    (far : Avoid Q (3*(2*r+5)+5) V x)
    (uv : U ⊆ V) (tv : T ⊆ V)
    (iu : ∀ y ∈ U, Isolated V Q (scale r) y)
    (it : ∀ z ∈ T, Isolated V Q (scale r) z)
    (hu : threshold m < U.card) (ht : threshold m < T.card) :
    ∃ y ∈ U, ∃ z ∈ T, y ≠ z ∧ Typical V P r x y z := by
  obtain ⟨X, Y, hx, hy, force⟩ := force_both zero ext t4 t2 far
  let B (S : Finset G) := S.filter (Avoid Q (2*(2*r+5)+5) X)
  let F (S : Finset G) (a : G) := insert a (S.filter fun y => ¬Avoid D (2*r+5) (Y a) y)
  have le1 : 2*(2*r+5)+5 + (2*(2*r+5)+5) ≤ scale r := by unfold scale; omega
  have le2 : 2*r+5+(2*r+5) ≤ scale r := by unfold scale; omega
  have le3 : 2*r+5 ≤ scale r := by unfold scale; omega
  have trim (S) (sv : S ⊆ V) (iso : ∀ y ∈ S, Isolated V Q (scale r) y)
      (hs : threshold m < S.card) : 2*((2*m+1)^4+1) < (B S).card := by
    have le := excluded (D := Q) (t := 2*(2*r+5)+5) X sv
      (fun y h => (iso y h).down Subset.rfl le1)
    have eq := card_filter_add_card_filter_not (s := S) (Avoid Q (2*(2*r+5)+5) X)
    unfold B
    unfold threshold at hs
    omega
  have cost (S) (sv : S ⊆ V) (iso : ∀ y ∈ S, Isolated V Q (scale r) y)
      (a) (av : a ∈ V) : (F S a).card ≤ (2*m+1)^4+1 := by
    have le := excluded (D := D) (t := 2*r+5) (Y a) sv
      (fun y h => (iso y h).down ext le2)
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (le.trans (hy _ av)) _)
  have ok (y) (yb : y ∈ B U) (z) (zb : z ∈ B T)
      (lf : z ∉ F T y) (rt : y ∉ F U z) : y ≠ z ∧ Typical V P r x y z := by
    obtain ⟨yu, ey⟩ := mem_filter.mp yb
    obtain ⟨zt, ez⟩ := mem_filter.mp zb
    have fy : Avoid D (2*r+5) (Y y) z := Classical.byContradiction fun n =>
      lf (mem_insert_of_mem (mem_filter.mpr ⟨zt, n⟩))
    have fz : Avoid D (2*r+5) (Y z) y := Classical.byContradiction fun n =>
      rt (mem_insert_of_mem (mem_filter.mpr ⟨yu, n⟩))
    refine ⟨fun e => lf (mem_insert.mpr (.inl e.symm)), typical_of_occurs ?_ ?_
      (force _ (uv yu) _ (tv zt) ey ez fy fz)⟩
    · exact (iu y yu).down ext le3
    exact (it z zt).down ext le3
  obtain ⟨y, h, z, g, e⟩ := rectangle (F T) (F U)
    (fun y h => cost _ tv it y (uv (mem_filter.mp h).1))
    (fun z h => cost _ uv iu z (tv (mem_filter.mp h).1))
    (trim U uv iu hu) (trim T tv it ht) ok
  exact ⟨_, (mem_filter.mp h).1, _, (mem_filter.mp g).1, e⟩

def neighbors (A P Y : Finset G) (r : ℕ) (a : G) :=
  Y.filter fun y => occupied A P r (a+y)

/-- Quantitative one-sided neighborhood estimate. Applying this in both
orders bounds the symmetric difference. -/
theorem neighbors_diff {Y : Finset G} (ex : Exchanges A V P r)
    (zero : (0:G) ∈ V) (ext : D ⊆ Q)
    (t4 : ∀ y ∈ V, Matches V P D (4*r) m 4 (a+b+y))
    (t2 : Matches V D Q (2*(4*r)+5) m 2 (a+b))
    (far : Avoid Q (3*(2*(4*r)+5)+5) V (a+b))
    (yv : Y ⊆ V) (iso : ∀ y ∈ Y, Isolated V Q (scale (4*r)) y)
    (missing : ¬occupied A P r (a+b))
    (unique : ∀ i ∈ V, ∀ j ∈ V, Cost P (4*r) (a+b-(i+j)) →
      (a=i ∧ b=j) ∨ (a=j ∧ b=i))
    (ht : threshold m < (neighbors A P Y r b).card) :
    (neighbors A P Y r a \ neighbors A P Y r b).card ≤ threshold m := by
  by_contra! hu
  have us : neighbors A P Y r a \ neighbors A P Y r b ⊆ Y :=
    sdiff_subset.trans (filter_subset _ _)
  have ts : neighbors A P Y r b ⊆ Y := filter_subset _ _
  obtain ⟨y, hy, z, hz, ne, typ⟩ := test_rectangle zero ext t4 t2 far
    (us.trans yv) (ts.trans yv) (fun _ h => iso _ (us h)) (fun _ h => iso _ (ts h)) hu ht
  have ha := (mem_filter.mp (mem_sdiff.mp hy).1).2
  have hb := (mem_filter.mp hz).2
  have e := nonedge ex ha hb ne typ missing unique
  exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨us hy, e.2⟩)

end
end Green27.Slots
