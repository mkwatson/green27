/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.HalfLevels
public import SpotProgram.Cube

/-! Normal forms with a controlled error budget. No uniqueness of
normal forms is required. -/
@[expose] public section

namespace Green27.Half
open Finset Tableaux Extremal
open scoped Pointwise Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {P V R D : Finset G} {k L n d r : ℕ} {x : G}

lemma letters (h : x ∈ n • V) :
    ∃ s : Multiset G, s.card = n ∧ s.sum = x ∧ ∀ z ∈ s, z ∈ V := by
  obtain ⟨f, hf⟩ := mem_nsmul.mp h
  refine ⟨↑(List.ofFn fun i => (f i).val), by simp, by simpa using hf, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hz)
  exact hi ▸ (f i).property

def weight (w : G → ℕ) (s : Multiset G) := (s.map w).sum

lemma normal_mixed {k : G → ℕ} {T : ℕ} (hk : ∀ x, 0 < k x) (w : G → ℕ) (hw : ∀ x, w x ≤ T)
    (rule : ∀ x ∈ V, x ∉ R → ∃ y ∈ V, Arrow V P (k x) L x y ∧ k x*w x < w y)
    (j : ℕ) (s : Multiset G) (hs : ∀ z ∈ s, z ∈ V) (hc : s.card = n)
    (budget : n*T ≤ weight w s + j) :
    ∃ u : Multiset G, u.card = n ∧ (∀ z ∈ u, z ∈ V) ∧
      (∀ z, z ∉ R → u.count z < k z) ∧ Cost P (j*L) (s.sum-u.sum) := by
  induction j using Nat.strong_induction_on generalizing s with
  | h j ih =>
    by_cases done : ∀ z, z ∉ R → s.count z < k z
    · exact ⟨s, hc, hs, done, by rw [sub_self]; exact Cost.zero _ _⟩
    push Not at done
    obtain ⟨x, nx, many⟩ := done
    have hx := hs x (Multiset.count_pos.mp ((hk x).trans_le many))
    obtain ⟨y, hy, ⟨v, hv, he⟩, gain⟩ := rule x hx nx
    obtain ⟨b, hb, rfl, sub⟩ := letters hv
    have le : Multiset.replicate (k x) x ≤ s := by
      apply Multiset.le_iff_count.mpr
      intro a
      rw [Multiset.count_replicate]
      split
      · subst a; exact many
      exact Nat.zero_le _
    obtain ⟨c, rfl⟩ := exists_add_of_le le
    let u := (y ::ₘ b) + c
    have hu : ∀ z ∈ u, z ∈ V := by
      intro z hz
      rcases Multiset.mem_add.mp hz with hz|hz
      · rcases Multiset.mem_cons.mp hz with rfl|hz
        · exact hy
        exact sub _ hz
      exact hs _ (Multiset.mem_add.mpr (.inr hz))
    have hpos := hk x
    have hcu : u.card = n := by
      simp only [Multiset.card_add, Multiset.card_replicate] at hc
      simp only [u, Multiset.card_add, Multiset.card_cons, hb]
      omega
    have up : weight w u ≤ n*T := by
      have h := Multiset.sum_le_card_nsmul (u.map w) (T) (by
        intro a ha
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp ha
        exact hw _)
      rwa [Multiset.card_map, hcu, smul_eq_mul] at h
    have inc : weight w (Multiset.replicate (k x) x+c) < weight w u := by
      simp only [weight, u, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, smul_eq_mul, Multiset.map_cons, Multiset.sum_cons]
      omega
    obtain ⟨v, hv, hv', cap, cost⟩ := ih (j-1) (by omega) u hu hcu (by omega)
    refine ⟨v, hv, hv', cap, ?_⟩
    have eq : (Multiset.replicate (k x) x+c).sum-v.sum =
        k x • x-(y+b.sum)+(u.sum-v.sum) := by
      simp only [u, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_cons]
      abel
    rw [eq, show j*L=L+(j-1)*L by rw [add_comm L, ← Nat.succ_mul, show (j-1).succ = j by omega]]
    exact he.plus cost

lemma normal (hk : 0 < k) (w : G → ℕ) (hw : ∀ x, w x ≤ 5^d)
    (rule : ∀ x ∈ V, x ∉ R → ∃ y ∈ V, Arrow V P k L x y ∧ k*w x < w y)
    (j : ℕ) (s : Multiset G) (hs : ∀ z ∈ s, z ∈ V) (hc : s.card = n)
    (budget : n*5^d ≤ weight w s + j) :
    ∃ u : Multiset G, u.card = n ∧ (∀ z ∈ u, z ∈ V) ∧
      (∀ z, z ∉ R → u.count z < k) ∧ Cost P (j*L) (s.sum-u.sum) :=
  normal_mixed (k := fun _ => k) (fun _ => hk) w hw rule j s hs hc budget

theorem digit_image (hk : 0 < k) (w : G → ℕ) (hw : ∀ x, w x ≤ 5^d)
    (rule : ∀ x ∈ V, x ∉ R → ∃ y ∈ V, Arrow V P k L x y ∧ k*w x < w y)
    (h : Covers D V P r) (n : ℕ) :
    (n • D).card ≤ (cube V k).card * (n+1)^R.card *
      ((n*r + n*5^d*L) • signed P).card := by
  let F := n • D
  let A := (n*r + n*5^d*L) • signed P
  have norm (x : F) : ∃ u : Multiset G, u.card = n ∧ (∀ z ∈ u, z ∈ V) ∧
      (∀ z, z ∉ R → u.count z < k) ∧ x.val-u.sum ∈ A := by
    obtain ⟨a, ha, ea⟩ := project h x.property
    obtain ⟨b, hb, rfl, sub⟩ := letters ha
    obtain ⟨u, hu, gu, cap, cost⟩ := normal hk w hw rule (n*5^d) b sub hb (by omega)
    refine ⟨u, hu, gu, cap, ?_⟩
    rw [← sub_add_sub_cancel x.val b.sum u.sum]
    exact ea.plus cost
  choose u hu gu cap cost using norm
  let rem (x : F) (z : G) := (u x).count z % k
  let low (x : F) : cube V k := ⟨valOn V (rem x), in_cube (fun _ _ => Nat.mod_lt _ hk)⟩
  let high := fun (x : F) (i : R) => (⟨(u x).count i.val,
    Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans_eq (hu x))⟩ : Fin (n+1))
  let code : F → (cube V k × (R → Fin (n+1))) × A :=
    fun x => ((low x, high x), ⟨_, cost x⟩)
  have inj : Function.Injective code := by
    intro x y eq
    have lo : low x = low y := (Prod.mk.inj (Prod.mk.inj eq).1).1
    have hi : high x = high y := (Prod.mk.inj (Prod.mk.inj eq).1).2
    have total (x : F) : (u x).sum = valOn V (fun z => (u x).count z) := by
      have id : (u x).sum = ∑ a ∈ (u x).toFinset, (u x).count a • a := by
        simpa using (Finset.sum_multiset_map_count (u x) (fun a => a))
      rw [id, valOn]
      exact sum_subset (fun z hz => gu x z (Multiset.mem_toFinset.mp hz)) fun a _ ha => by
        simp [Multiset.count_eq_zero.mpr (fun h => ha (Multiset.mem_toFinset.mpr h))]
    have same : (u x).sum = (u y).sum := by
      have h : (u x).sum - (low x).val = (u y).sum - (low y).val := by
        rw [total, total]
        unfold low
        simp only [valOn, ← sum_sub_distrib]
        apply sum_congr rfl
        intro z _
        by_cases hz : z ∈ R
        · have he : (u x).count z = (u y).count z := congrArg Fin.val (congrFun hi ⟨z, hz⟩)
          simp only [rem, he]
        simp only [rem, Nat.mod_eq_of_lt (cap x z hz), Nat.mod_eq_of_lt (cap y z hz), sub_self]
      rw [lo] at h
      exact sub_left_inj.mp h
    have e : x.val-(u x).sum = y.val-(u y).sum := congrArg Subtype.val (Prod.mk.inj eq).2
    rw [same] at e
    exact Subtype.ext (sub_left_inj.mp e)
  simpa only [F, A, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective code inj

theorem digit_count (hk : 0 < k) (w : G → ℕ) (hw : ∀ x, w x ≤ 5^d)
    (rule : ∀ x ∈ V, x ∉ R → ∃ y ∈ V, Arrow V P k L x y ∧ k*w x < w y)
    (h : Covers D V P r) (n : ℕ) :
    (n • D).card ≤ k^V.card * (n+1)^R.card *
      ((n*r + n*5^d*L) • signed P).card := by
  refine (digit_image hk w hw rule h n).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (cube_bound V k))

end
end Green27.Half
