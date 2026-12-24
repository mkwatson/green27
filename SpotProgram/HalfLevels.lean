/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.HalfRoute

/-! Cutting the distances modulo d bounds the number of substitutions
without giving every letter its own free coefficient. -/
@[expose] public section

namespace Green27.Half
open Finset
open scoped Pointwise Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {P V : Finset G} {a : G} {k L d : ℕ}

private def path (E : G → G → Prop) (V : Finset G) (a : G) : ℕ → G → Prop
  | 0, x => x = a ∨ x = 0
  | n+1, x => ∃ y ∈ V, E x y ∧ path E V a n y

private lemma distances (E : G → G → Prop)
    (he : ∀ U ⊆ V, U.Nonempty → a ∉ U → 0 ∉ U → ∃ z ∈ U, ∃ b ∈ V, b ∉ U ∧ E z b) :
    ∃ f : G → ℕ, ∀ x ∈ V, x ≠ a → x ≠ 0 → ∃ y ∈ V, E x y ∧ f x = f y + 1 := by
  let H (x : G) (n : ℕ) := path E V a n x
  have ha (x : G) (hx : x ∈ V) : ∃ n, H x n := by
    let U := V.filter fun z => ¬ ∃ n, H z n
    by_contra bad
    have h₁ : a ∉ U := fun h => (mem_filter.mp h).2 ⟨0, by simp [H, path]⟩
    have h₂ : 0 ∉ U := fun h => (mem_filter.mp h).2 ⟨0, by simp [H, path]⟩
    obtain ⟨z, hz, b, hb, hn, e⟩ := he U (filter_subset _ _) ⟨x, mem_filter.mpr ⟨hx, bad⟩⟩ h₁ h₂
    have : ∃ n, H b n := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hb, h⟩)
    obtain ⟨n, h⟩ := this
    exact (mem_filter.mp hz).2 ⟨n+1, by unfold H; rw [path]; exact ⟨b, hb, e, h⟩⟩
  let f := fun x => if h : x ∈ V then Nat.find (ha x h) else 0
  have hf (x) (hx : x ∈ V) : H x (f x) := by
    rw [show f x = Nat.find (ha x hx) by simp [f, hx]]
    exact Nat.find_spec (ha x hx)
  have hm (x) (hx : x ∈ V) {n} (hn : H x n) : f x ≤ n := by
    rw [show f x = Nat.find (ha x hx) by simp [f, hx]]
    exact Nat.find_min' (ha x hx) hn
  refine ⟨f, fun x hx n₁ n₂ => ?_⟩
  have h := hf x hx
  cases e : f x with
  | zero => simp [e, H, path, n₁, n₂] at h
  | succ n =>
    unfold H at h
    rw [e, path] at h
    obtain ⟨y, hy, ex, ey⟩ := h
    have h₁ := hm y hy (n := n) ey
    have h₂ := hm x hx (n := f y+1) (by unfold H; rw [path]; exact ⟨y, hy, ex, hf y hy⟩)
    exact ⟨y, hy, ex, by omega⟩

theorem cut_levels_base {base : ℕ} (E : G → G → Prop) (hd : 0 < d) (hk : k < base)
    (he : ∀ U ⊆ V, U.Nonempty → a ∉ U → 0 ∉ U →
      ∃ z ∈ U, ∃ b ∈ V, b ∉ U ∧ E z b) :
    ∃ R : Finset G, a ∈ R ∧ 0 ∈ R ∧ d*R.card ≤ V.card+2*d ∧ ∃ w : G → ℕ, (∀ x, w x ≤ base^d) ∧
      ∀ x ∈ V, x ∉ R → ∃ y ∈ V, E x y ∧ k*w x < w y := by
  obtain ⟨f, hf⟩ := distances _ he
  let g := fun x => f x % d
  let B := fun j => V.filter fun x => g x = j
  obtain ⟨j, hj, hm⟩ := (range d).exists_min_image (fun i =>
      (B i).card) (nonempty_range_iff.mpr hd.ne')
  have hj' := mem_range.mp hj
  have hb : d*(B j).card ≤ V.card := calc
    _ = ∑ _i ∈ range d, (B j).card := by simp
    _ ≤ ∑ i ∈ range d, (B i).card := sum_le_sum hm
    _ ≤ V.card := by unfold B; rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
  let e := fun x => if g x < j then g x+d-j else g x-j
  have lt (x) : e x < d := by
    have : g x < d := Nat.mod_lt _ hd
    unfold e
    split <;> omega
  let w := fun x => base^(d-e x)
  refine ⟨insert a (insert 0 (B j)), by simp, by simp, ?_, w,
    fun x => Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _), ?_⟩
  · have := Nat.mul_le_mul_left d ((card_insert_le a _).trans
      (Nat.add_le_add_right (card_insert_le 0 (B j)) _))
    simp only [Nat.mul_add, mul_one] at this
    omega
  intro x hx hn
  simp only [mem_insert, B, mem_filter, hx, true_and, not_or] at hn
  obtain ⟨y, hy, h, eq⟩ := hf x hx hn.1 hn.2.1
  have eg : g x = (g y+1)%d := by unfold g; rw [eq, Nat.mod_add_mod]
  have hstep : e x = e y+1 := by
    have hy' : g y < d := Nat.mod_lt _ hd
    have ex : g x ≠ j := hn.2.2
    by_cases hu : g y+1 < d
    · rw [Nat.mod_eq_of_lt hu] at eg
      unfold e
      split <;> split <;> omega
    · rw [show g y+1 = d by omega, Nat.mod_self] at eg
      unfold e
      split <;> split <;> omega
  refine ⟨y, hy, h, ?_⟩
  have hbpos : 0 < base := by omega
  unfold w
  have := lt x
  rw [show d-e y = d-e x+1 by omega, pow_succ']
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

theorem cut_levels (E : G → G → Prop) (hd : 0 < d) (hk : k ≤ 4)
    (he : ∀ U ⊆ V, U.Nonempty → a ∉ U → 0 ∉ U →
      ∃ z ∈ U, ∃ b ∈ V, b ∉ U ∧ E z b) :
    ∃ R : Finset G, a ∈ R ∧ 0 ∈ R ∧ d*R.card ≤ V.card+2*d ∧ ∃ w : G → ℕ, (∀ x, w x ≤ 5^d) ∧
      ∀ x ∈ V, x ∉ R → ∃ y ∈ V, E x y ∧ k*w x < w y :=
  cut_levels_base E hd (by omega) he

/-- At most two original roots plus one light residue class of distances.
One replacement gains at least one unit in total weight. -/
theorem levels (hd : 0 < d) (hk : k ≤ 4)
    (he : ∀ U ⊆ V, U.Nonempty → a ∉ U → 0 ∉ U →
      ∃ z ∈ U, ∃ b ∈ V, b ∉ U ∧ Arrow V P k L z b) :
    ∃ R : Finset G, d*R.card ≤ V.card+2*d ∧ ∃ w : G → ℕ, (∀ x, w x ≤ 5^d) ∧
      ∀ x ∈ V, x ∉ R → ∃ y ∈ V, Arrow V P k L x y ∧ k*w x < w y := by
  obtain ⟨R, _, _, hr, h⟩ := cut_levels _ hd hk he
  exact ⟨R, hr, h⟩

end
end Green27.Half
