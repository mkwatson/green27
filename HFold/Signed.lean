/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Mixed

/-! A fixed translation complements the negative digits, so only a single
box of digits is charged for a signed sumset. -/
@[expose] public section

namespace Green27.Mixed
open Finset Half Extremal Tableaux
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {V P R : Finset G} {d L n : ℕ} {k : G → ℕ}

def box (V : Finset G) (k : G → ℕ) : Finset G :=
  univ.image fun f : (a : V) → Fin (k a.val) =>
    valOn V (fun x => if hx : x ∈ V then (f ⟨x, hx⟩).val else 0)

lemma box_mem {f : G → ℕ} (h : ∀ a ∈ V, f a < k a) :
    valOn V f ∈ box V k := by
  refine mem_image.mpr ⟨fun a => ⟨f a, h a a.property⟩, mem_univ _, ?_⟩
  exact sum_congr rfl fun a ha => by simp [ha]

lemma box_card (V : Finset G) (k : G → ℕ) : (box V k).card ≤ ∏ a ∈ V, k a := by
  unfold box
  apply card_image_le.trans
  rw [card_univ, Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact le_of_eq (prod_attach V k)

lemma complement (zero : (0:G) ∈ V) (hi : ∀ x, k x ≤ 6)
    {f : G → ℕ} (hf : ∀ a ∈ V, f a < k a) :
    valOn V (fun a => k a-1) - valOn V f ∈ (6*V.card) • V := by
  simp only [valOn, ← sum_sub_distrib]
  suffices ∀ U ⊆ V, ∑ a ∈ U, ((k a-1) • a - f a • a) ∈ (6*U.card) • V from
    this _ Subset.rfl
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    intro sub
    obtain ⟨av, uv⟩ := insert_subset_iff.mp sub
    have eq : (k a-1) • a - f a • a = (k a-1-f a) • a := by
      apply sub_eq_iff_eq_add.mpr
      rw [← add_smul, Nat.sub_add_cancel (by have := hf a av; omega)]
    rw [sum_insert ha, card_insert_of_notMem ha, mul_add, mul_one, add_comm (6*U.card),
      add_nsmul, eq]
    refine add_mem_add ?_ (ih uv)
    apply nsmul_subset_nsmul (Subset.refl V) zero (show k a-1-f a ≤ 6 by have := hi a; omega)
    exact nsmul_mem_nsmul av

lemma positive_digits (lo : ∀ x, 0 < k x) (w : G → ℕ) (hw : ∀ x, w x ≤ 7^d)
    (rules : ∀ x ∈ V, x ∉ R → ∃ y ∈ V, Arrow V P (k x) L x y ∧ k x*w x < w y)
    {a : G} (ha : a ∈ n • V) :
    ∃ f : G → ℕ, (∀ x ∈ V, f x < k x) ∧ ∃ r ∈ n • signed R,
      Cost P (n*7^d*L) (a-(valOn V f + r)) := by
  obtain ⟨s, hs, rfl, sub⟩ := letters ha
  obtain ⟨u, hu, gu, cap, cost⟩ := normal_mixed lo w hw rules (n*7^d) s sub hs (by omega)
  obtain ⟨v, le, free, mem⟩ := Thinning.separate R u
  rw [hu] at mem
  have count (x) (hx : x ∈ V) : v.count x < k x := by
    by_cases h : x ∈ R
    · rw [Multiset.count_eq_zero.mpr (fun hv => free _ hv h)]
      exact lo _
    exact lt_of_le_of_lt (Multiset.le_iff_count.mp le x) (cap x h)
  have eq : v.sum = valOn V (fun z => v.count z) := by
    have l : v.sum = ∑ z ∈ v.toFinset, v.count z • z := by
      simpa using (Finset.sum_multiset_map_count v (fun z => z))
    rw [l]
    exact sum_subset (fun z hz => gu z (Multiset.mem_of_le le (Multiset.mem_toFinset.mp hz)))
      fun z _ hz => by simp [Multiset.count_eq_zero.mpr (fun h => hz (Multiset.mem_toFinset.mpr h))]
  have subR : insert 0 R ⊆ signed R := insert_subset
      (Color.signed_zero _) (fun _ => Color.mem_signed)
  refine ⟨_, count, _, nsmul_subset_nsmul_left subR mem, ?_⟩
  rwa [← eq, add_sub_cancel]

lemma signed_digits (zero : (0:G) ∈ V) (lo : ∀ x, 0 < k x) (hi : ∀ x, k x ≤ 6)
    (w : G → ℕ) (hw : ∀ x, w x ≤ 7^d)
    (rules : ∀ x ∈ V, x ∉ R → ∃ y ∈ V, Arrow V P (k x) L x y ∧ k x*w x < w y)
    (n : ℕ) :
    let t := n + 6*V.card + n
    (n • signed V).card ≤ (∏ a ∈ V, k a) * (t • signed R).card *
      ((t*7^d*L) • signed P).card := by
  intro t
  have sub : signed V ⊆ V-V := Color.signed_sub
    (fun x hx => by simpa using sub_mem_sub hx zero) zero
  let T := valOn V (fun a => k a-1)
  have incl : n • signed V + {T} ⊆ box V k + t • signed R + (t*7^d*L) • signed P := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    obtain rfl := mem_singleton.mp hv
    have h := nsmul_subset_nsmul_left sub hu
    rw [nsmul_sub] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp h
    obtain ⟨f, hf, r, hr, e⟩ := positive_digits lo w hw rules hb
    have pos := add_mem_add ha (complement zero hi hf)
    rw [← add_nsmul] at pos
    obtain ⟨g, hg, s, hs, c⟩ := positive_digits lo w hw rules pos
    have rt : Cost R t (s-r) := Net.sub_error (Color.symm R) hs hr
    have er := c.minus e
    rw [← add_mul, ← add_mul] at er
    refine mem_add.mpr ⟨_, add_mem_add (box_mem hg) rt, _, er, ?_⟩
    unfold T
    abel
  rw [← card_add_singleton (n • signed V) T]
  exact (card_le_card incl).trans (card_add_le.trans
    (Nat.mul_le_mul_right _ (card_add_le.trans (Nat.mul_le_mul_right _ (box_card V k)))))

/-- Quantitative form of the signed growth estimate for mixed radices.
Only the individual changed moves and small multiple separation are assumed. -/
theorem signed_growth (zero : (0:G) ∈ V) (zr : (0:G) ∈ R)
    (lo : ∀ x, 0 < k x) (hi : ∀ x, k x ≤ 6) (hd : 0 < d)
    (move : ∀ x ∈ V \ R, ∃ y, y ≠ x ∧ Links k V P L x y)
    (far : ∀ x ∈ V \ R, ∀ a ∈ V, x ≠ a → ∀ j : ℕ, 0 < j → j ≤ 6^d →
      ¬ Cost P (2*(6^d*7^d*L)) (j • (x-a))) :
    ∃ B : Finset G, d*B.card ≤ 2*V.card+d*(R.card+2) ∧
      ∀ n : ℕ, let t := n+6*V.card+n
               (n • signed V).card ≤ (∏ a ∈ V, k a)*(t • signed B).card*
                 ((t*7^d*L) • signed P).card := by
  obtain ⟨B, sz, w, hw, rules⟩ := powers hi hd zero (trap_size lo hi hd zr move far)
  exact ⟨B, sz, signed_digits zero lo hi w hw rules⟩

end
end Green27.Mixed
