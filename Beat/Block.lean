module

public import Beat.Index

@[expose] public section

/-!
# Joining blocks

A partial seed supplies both signs of the quotient at its current position.
Only the five small digits may still need substitutions. The block step uses
the current two signs and supplies both signs at the next position.
-/

namespace Green27.Beat

open HFold (quotient)
open Second Finset
open scoped Pointwise

set_option Elab.async false
set_option maxHeartbeats 1000000

variable {p a b i j : ℕ} {S U : Finset (ZMod p)}

def tiny (p : ℕ) := (Icc (-2 : ℤ) 2).image (Int.cast : ℤ → ZMod p)

lemma small {z : ℤ} (lo : -2 ≤ z) (hi : z ≤ 2) : (z : ZMod p) ∈ tiny p :=
  mem_image.mpr ⟨_, mem_Icc.mpr ⟨lo, hi⟩, rfl⟩

def Good (S : Finset (ZMod p)) (x : ZMod p) :=
  ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, x + x + x = u + v + w ∧ ¬ (u = x ∧ v = x ∧ w = x)

def Ready (S : Finset (ZMod p)) (x : ZMod p) := x ∈ tiny p ∨ Good S x

structure Ends (S : Finset (ZMod p)) (b : ℕ) : Prop where
  digits : tiny p ⊆ S
  top : (quotient p b : ZMod p) ∈ S
  bot : ((-quotient p b : ℤ) : ZMod p) ∈ S

structure Reach (S : Finset (ZMod p)) (b : ℕ) : Prop extends Ends S b where
  ready : ∀ x ∈ S, Ready S x

lemma Ready.mono {x : ZMod p} (h : Ready S x) (sub : S ⊆ U) : Ready U x := by
  rcases h with h | ⟨u, hu, v, hv, w, hw, e⟩
  · exact .inl h
  exact .inr ⟨u, sub hu, v, sub hv, w, sub hw, e⟩

lemma patch (hs : tiny p ⊆ S) (x u v : ℤ) (hu : (u : ZMod p) ∈ S)
    (hv : (v : ZMod p) ∈ S) (lo : -2 ≤ 3*x - (u+v)) (hi : 3*x - (u+v) ≤ 2) :
    Ready S (x : ZMod p) := by
  by_cases c : (x : ZMod p) ∈ tiny p
  · exact .inl c
  let w := 3*x - (u+v)
  have m : (w : ZMod p) ∈ tiny p := small lo hi
  refine .inr ⟨u, hu, v, hv, w, hs m, ?_, fun h => c (h.2.2 ▸ m)⟩
  have e : x+x+x = u+v+w := by unfold w; omega
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) e

/-- Local quotient, measured from the top of a block. -/
def Q (p b i : ℕ) := quotient p (b+i)

lemma drop (p b i : ℕ) : 0 ≤ Q p b i - 3 * Q p b (i+1) ∧
    Q p b i - 3 * Q p b (i+1) ≤ 2 := by
  simpa only [Q, Nat.add_assoc] using digit p (b+i)

lemma up (hs : tiny p ⊆ S) (h : (Q p b i : ZMod p) ∈ S) :
    Ready S (Q p b (i+1) : ZMod p) := by
  have := drop p b i
  exact patch hs _ _ 0 h (hs (small (by decide) (by decide))) (by omega) (by omega)

lemma down (hs : tiny p ⊆ S) (h : ((-Q p b i : ℤ) : ZMod p) ∈ S) :
    Ready S ((-Q p b (i+1) : ℤ) : ZMod p) := by
  have := drop p b i
  exact patch hs _ _ 0 h (hs (small (by decide) (by decide))) (by omega) (by omega)

def chord (p b a i : ℕ) := Q p b i - Q p b (jump a i)

/-- The four sets of indices are the main block, a short initial run of each
sign, a final positive run and the sparse negative path. -/
def block (p b a : ℕ) : Finset (ZMod p) :=
  ((Icc 1 (span a)).image fun i => (chord p b a i : ZMod p)) ∪
  ((Icc 1 (2*a)).image fun i => (Q p b i : ZMod p)) ∪
  ((Icc 1 (2*a)).image fun i => ((-Q p b i : ℤ) : ZMod p)) ∪
  ((Icc (span a - 3*a + 3) (span a)).image fun i => (Q p b i : ZMod p)) ∪
  ((Icc 1 a).image fun t => ((-Q p b (rail a t) : ℤ) : ZMod p))

lemma block_size (p b a : ℕ) : (block p b a).card ≤ span a + 8*a := by
  unfold block
  apply (card_union_le _ _).trans
  apply le_trans (Nat.add_le_add (card_union_le _ _) card_image_le)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (card_union_le _ _) card_image_le) le_rfl)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (card_union_le _ _) card_image_le) le_rfl) le_rfl)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add card_image_le card_image_le) le_rfl) le_rfl) le_rfl)
  simp only [Nat.card_Icc]
  omega

section

variable (R : Ends S b) (B : block p b a ⊆ S)

include B in
lemma edge (lo : 1 ≤ i) (hi : i ≤ span a) : (chord p b a i : ZMod p) ∈ S :=
  B (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_image.mpr ⟨_, mem_Icc.mpr ⟨lo, hi⟩, rfl⟩)))))

include R B in
lemma pos (hi : i ≤ 2*a) : (Q p b i : ZMod p) ∈ S := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact R.top
  exact B (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨_, mem_Icc.mpr ⟨h, hi⟩, rfl⟩)))))

include R B in
lemma neg (hi : i ≤ 2*a) : ((-Q p b i : ℤ) : ZMod p) ∈ S := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact R.bot
  exact B (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨_, mem_Icc.mpr ⟨h, hi⟩, rfl⟩))))

include B in
lemma tail (lo : span a - 3*a + 3 ≤ i) (hi : i ≤ span a) : (Q p b i : ZMod p) ∈ S :=
  B (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_, mem_Icc.mpr ⟨lo, hi⟩, rfl⟩)))

include B in
lemma path (lo : 1 ≤ i) (hi : i ≤ a) : ((-Q p b (rail a i) : ℤ) : ZMod p) ∈ S :=
  B (mem_union_right _ (mem_image.mpr ⟨_, mem_Icc.mpr ⟨lo, hi⟩, rfl⟩))

include R B

lemma chord_ready (ha : 3 ≤ a) (lo : 1 ≤ i) (hi : i ≤ span a) :
    Ready S (chord p b a i : ZMod p) := by
  have length := long ha
  have d := drop p b 0
  rw [zero_add] at d
  by_cases e : i = 1
  · subst i
    have g := drop p b (2*a)
    apply patch R.digits _ _ _ (pos R B (i := 0) (by omega)) (neg R B (i := 2*a) le_rfl) <;>
      rw [chord, first ha] <;> omega
  by_cases f : jump a i = 1
  · have g := drop p b (span a - 2*a)
    have eq := last ha lo f
    apply patch R.digits _ _ _ (tail B (i := span a - 2*a) (by omega) (by omega))
      (neg R B (i := 0) (by omega)) <;> rw [chord, f, eq] <;> omega
  have h := bounds ha lo hi
  obtain ⟨j, rfl⟩ := (show ∃ k, i = k+1 from Nat.exists_eq_succ_of_ne_zero (by omega))
  have jl : 1 ≤ j := by omega
  have jh : j < span a := by omega
  have c := bounds ha jl jh.le
  have de := double_jump ha jl jh (by omega)
  have dig := drop p b j
  have g := drop p b (jump a (jump a j))
  rw [de] at g
  apply patch R.digits _ _ _ (edge B jl jh.le) (edge B c.1 c.2) <;> unfold chord <;> omega

lemma tail_ready (ha : 3 ≤ a) (lo : span a - 3*a + 3 ≤ i) (hi : i ≤ span a) :
    Ready S (Q p b i : ZMod p) := by
  have length := long ha
  obtain ⟨j, rfl⟩ := (show ∃ k, i = k+1 from Nat.exists_eq_succ_of_ne_zero (by omega))
  by_cases h : span a - 3*a + 3 ≤ j
  · exact up R.digits (tail B h (by omega))
  have e := turn ha (j := j) (by omega)
  have d := drop p b j
  apply patch R.digits _ _ _ (edge B (i := j) (by omega) (by omega))
    (pos R B (i := a+2) (by omega)) <;> rw [chord, e] <;> omega

lemma path_ready (ha : 3 ≤ a) (lo : 1 ≤ i) (hi : i ≤ a) :
    Ready S ((-Q p b (rail a i) : ℤ) : ZMod p) := by
  by_cases one : i = 1
  · rw [one, rail_start]
    exact down R.digits (neg R B (i := 0) (by omega))
  obtain ⟨t, rfl⟩ := (show ∃ k, i = k+1 from Nat.exists_eq_succ_of_ne_zero (by omega))
  have tl : 1 ≤ t := by omega
  have te : t < a := hi
  have h := rail_bound ha tl te.le
  have d := drop p b (jump a (rail a t))
  rw [rail_step ha tl te] at d
  apply patch R.digits _ _ _ (path B tl te.le) (edge B h.1 h.2) <;> unfold chord <;> omega

lemma complete (ha : 3 ≤ a) {x : ZMod p} (hx : x ∈ block p b a) : Ready S x := by
  simp only [block, mem_union, mem_image, mem_Icc] at hx
  rcases hx with (((⟨i, ⟨u, v⟩, rfl⟩ | ⟨i, ⟨u, v⟩, rfl⟩) | ⟨i, ⟨u, v⟩, rfl⟩) |
    ⟨i, ⟨u, v⟩, rfl⟩) | ⟨i, ⟨u, v⟩, rfl⟩
  · exact chord_ready R B ha u v
  · obtain ⟨j, rfl⟩ := (show ∃ k, i = k+1 from Nat.exists_eq_succ_of_ne_zero (by omega))
    exact up R.digits (pos R B (by omega))
  · obtain ⟨j, rfl⟩ := (show ∃ k, i = k+1 from Nat.exists_eq_succ_of_ne_zero (by omega))
    exact down R.digits (neg R B (by omega))
  · exact tail_ready R B ha u v
  · exact path_ready R B ha u v

end

/-- One block extends any partial seed by span a places. -/
theorem extend (R : Reach S b) (ha : 3 ≤ a) :
    Reach (S ∪ block p b a) (b + span a) := by
  have sub : S ⊆ S ∪ block p b a := subset_union_left
  have B : block p b a ⊆ S ∪ block p b a := subset_union_right
  have E : Ends (S ∪ block p b a) b :=
    ⟨R.digits.trans sub, sub R.top, sub R.bot⟩
  have hn := long ha
  have up' := tail B (i := span a) (by omega) le_rfl
  have dn' := path B (i := a) (by omega) le_rfl
  rw [rail_end ha] at dn'
  refine ⟨⟨E.digits, up', dn'⟩, ?_⟩
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (R.ready _ h).mono sub
  exact complete E B ha h

end Green27.Beat
