/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Signed
public import SpotProgram.RadiusStep

/-! Compression relative to an arbitrary symmetric set. The extra letters
are paid for once, independently of the size of the original error set. -/
@[expose] public section

namespace Green27.Relative
open Finset Tableaux Radius
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A R F S P : Finset G} {k j r q : ℕ}

def paired (R F : Finset G) (x : G) := ∃ y ∈ R, y ≠ x ∧ x-y ∈ F

lemma packing (R : Finset G) (h0 : 0 ∈ F) (hn : -F = F) :
    ∃ S ⊆ R, 2*S.card + (R.filter (paired R F)).card ≤ 2*R.card ∧
      R ⊆ S + 2 • F := by
  obtain ⟨J, ha, hj⟩ := separated_net R (2 • F) (zero_mem_nsmul h0)
    (by rw [← neg_nsmul, hn])
  let S := J.image Subtype.val
  have hs : S ⊆ R := image_subset_iff.mpr fun j _ => j.property
  let f := fun y => R.filter fun z => y-z ∈ F
  have hd : (S : Set G).PairwiseDisjoint f := by
    intro x hx y hy hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj', rfl⟩ := mem_image.mp hy
    apply disjoint_left.mpr
    intro z hz hz'
    apply hne
    apply congrArg Subtype.val
    apply ha i hi j hj'
    have h := neg_mem_neg (mem_filter.mp hz').2
    rw [hn] at h
    rw [two_nsmul, show i.val-j.val = (i.val-z) + -(j.val-z) by abel]
    exact add_mem_add (mem_filter.mp hz).2 h
  refine ⟨S, hs, cluster_count f hd (fun _ _ => filter_subset _ _) (filter_subset _ _) ?_, ?_⟩
  · intro y hy
    have hyf : y ∈ f y := mem_filter.mpr ⟨hs hy, by simpa using h0⟩
    by_cases h : y ∈ R.filter (paired R F)
    · obtain ⟨z, hz, hne, he⟩ := (mem_filter.mp h).2
      have : 1 < (f y).card := one_lt_card.mpr ⟨z, mem_filter.mpr ⟨hz, he⟩, y, hyf, hne⟩
      omega
    · have := card_pos.mpr (show (f y).Nonempty from ⟨_, hyf⟩)
      have := card_pos.mpr (show (f y \ R.filter (paired R F)).Nonempty from
        ⟨y, mem_sdiff.mpr ⟨hyf, h⟩⟩)
      omega
  intro y hy
  obtain ⟨i, hi, e⟩ := hj ⟨y, hy⟩
  exact mem_add.mpr ⟨i, mem_image_of_mem _ hi, _, e, by simp⟩

def slice (A F : Finset G) (u : G) := A.filter fun a => a-u ∈ F

lemma pin {i j : G} (neg : -F = F) (cov : A ⊆ R + F)
    (ni : ¬paired R (4 • F) i) (nj : ¬paired R (4 • F) j)
    (ex : HasExit A (slice A F i) (slice A F j)) :
    ∃ b ∈ R, ∀ P : Finset G, b ∈ P →
      (i ∈ P → paired R (links F P) j) ∧ (j ∈ P → paired R (links F P) i) := by
  obtain ⟨u, hu, v, hv, x, hx, y, hy, e, out⟩ := ex
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_add.mp (cov hx)
  obtain ⟨b, hb, d, hd, rfl⟩ := mem_add.mp (cov hy)
  have eq : i+j-(a+b) ∈ 4 • F := by
    rw [show (4:ℕ)=2+2 by decide, add_nsmul, two_nsmul]
    have ul : -(u-i) ∈ F := neg ▸ neg_mem_neg (mem_filter.mp hu).2
    have vl : -(v-j) ∈ F := neg ▸ neg_mem_neg (mem_filter.mp hv).2
    convert add_mem_add (add_mem_add hc hd) (add_mem_add ul vl) using 1
    calc
      _ = i+j-(a+b)-(u+v)+(a+c+(b+d)) := by rw [e]; abel
      _ = _ := by abel
  have ai : a ≠ i := by
    rintro rfl
    have bj : b ≠ j := by
      rintro rfl
      exact out (.inl ⟨mem_filter.mpr ⟨hx, by simpa⟩, mem_filter.mpr ⟨hy, by simpa⟩⟩)
    exact nj ⟨b, hb, bj, by rwa [add_sub_add_left_eq_sub] at eq⟩
  have aj : a ≠ j := by
    rintro rfl
    have bi : b ≠ i := by
      rintro rfl
      exact out (.inr ⟨mem_filter.mpr ⟨hy, by simpa⟩, mem_filter.mpr ⟨hx, by simpa⟩⟩)
    exact ni ⟨b, hb, bi, by rwa [add_comm i a, add_sub_add_left_eq_sub] at eq⟩
  refine ⟨b, hb, fun P hp => ⟨fun hi => ⟨a, ha, aj, ?_⟩, fun hj => ⟨a, ha, ai, ?_⟩⟩⟩
  · unfold links
    convert add_mem_add eq (marked hp hi) using 1
    abel
  unfold links
  convert add_mem_add eq (marked hp hj) using 1
  abel

lemma shrink (zero : 0 ∈ F) (neg : -F = F) (cov : A ⊆ R + F)
    (hr : 0 < r) (sz : R.card ≤ r^2)
    (ex : ∀ i ∈ R, ∀ j ∈ R, HasExit A (slice A F i) (slice A F j)) :
    ∃ P : Finset G, P.card ≤ 2048*r ∧ ∃ S ⊆ R, 16*S.card ≤ 9*R.card ∧
      A ⊆ S + 9 • (F + signed P) := by
  let B := R.filter fun x => ¬paired R (4 • F) x
  have bs : B ⊆ R := filter_subset _ _
  let paid := fun (P : Finset G) => paired R (links F P)
  have mono : ∀ ⦃P Q : Finset G⦄, P ⊆ Q → ∀ x, paid P x → paid Q x := by
    rintro P Q sub x ⟨y, hy, ne, e⟩
    exact ⟨y, hy, ne, add_subset_add (Subset.refl _)
      (nsmul_subset_nsmul_left (signed_mono sub)) e⟩
  obtain ⟨P, _, hp, X, xs, szx, hx⟩ := score_pins R B r hr sz bs paid mono
    (fun i hi => ⟨B, Subset.rfl, by omega, fun j hj => pin neg cov
      (mem_filter.mp hi).2 (mem_filter.mp hj).2 (ex _ (bs hi) _ (bs hj))⟩)
  obtain ⟨S, hs, ss, hc⟩ := packing R (links_zero zero P) (links_sym neg P)
  have sub : R \ (R.filter (paid P)) ⊆ B \ X := by
    intro x hx'
    obtain ⟨xr, xn⟩ := mem_sdiff.mp hx'
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨xr, ?_⟩, fun h => xn (mem_filter.mpr ⟨xr, hx x h⟩)⟩
    rintro ⟨y, hy, ne, e⟩
    exact xn (mem_filter.mpr ⟨xr, y, hy, ne, links_basic e P⟩)
  have le := card_le_card sub
  rw [card_sdiff_of_subset (filter_subset _ _), card_sdiff_of_subset xs] at le
  have := card_le_card bs
  change 2*S.card + (R.filter (paid P)).card ≤ 2*R.card at ss
  refine ⟨P, hp, S, hs, by omega, cov.trans ((add_subset_add hc (Subset.refl F)).trans ?_)⟩
  rw [add_assoc]
  apply add_subset_add (Subset.refl _)
  rw [links, nsmul_add, ← mul_nsmul, ← mul_nsmul, add_right_comm,
      show (2*4:ℕ)=8 by decide, ← succ_nsmul, nsmul_add]
  exact add_subset_add (Subset.refl _) (nsmul_subset_nsmul (Subset.refl _)
    (Color.signed_zero _) (by decide))

def lower (p k : ℕ) := min p ((k+k).choose k)

lemma rectangle [Finite G] (hk : 0 < k) (zero : 0 ∈ F)
    {U T : Finset G} {u t : G} (un : U.Nonempty) (tn : T.Nonempty)
    (us : U ⊆ {u}+F) (ts : T ⊆ {t}+F) (cl : Hankel.Closed U T) :
    lower (Nat.card G).minFac k ≤ ((k+k) • F).card := by
  have ucv := nsmul_subset_nsmul_left (n := k) us
  have tcv := nsmul_subset_nsmul_left (n := k) ts
  rw [nsmul_add, nsmul_singleton] at ucv tcv
  by_cases sm : (k • U).card < (k+k).choose k
  · apply (min_le_left _ _).trans ((Hankel.orbit_order un tn cl hk sm).trans
      ((card_le_card (add_subset_add ucv tcv)).trans ?_))
    rw [add_add_add_comm, ← add_nsmul]
    simp
  apply (min_le_right _ _).trans ((le_of_not_gt sm).trans ((card_le_card ucv).trans ?_))
  rw [card_singleton_add]
  exact card_le_card (nsmul_subset_nsmul (Subset.refl _) zero (by omega))

lemma exit [Finite G] (hk : 0 < k) (zero : 0 ∈ F) (nus : NoUniqueSums A)
    (small : ((k+k) • F).card < lower (Nat.card G).minFac k)
    {u t : G} (hu : (slice A F u).Nonempty) (ht : (slice A F t).Nonempty) :
    HasExit A (slice A F u) (slice A F t) := by
  have sub (v : G) : slice A F v ⊆ {v}+F := fun x hx =>
    mem_add.mpr ⟨_, mem_singleton_self _, _, (mem_filter.mp hx).2, by abel⟩
  by_contra no
  apply small.not_ge (rectangle hk zero hu ht (sub u) (sub t) ?_)
  intro x hx y hy
  obtain ⟨a, ha, b, hb, e, ne⟩ := nus x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have inside := Classical.byContradiction fun hn => no ⟨x, hx, y, hy, a, ha, b, hb, e, hn⟩
  rcases inside with ⟨su, tv⟩|⟨sv, tu⟩
  · exact ⟨a, su, b, tv, e, fun z => ne (.inl ⟨z, add_left_cancel (by rwa [← z] at e)⟩)⟩
  have e' := e.trans (add_comm _ _)
  exact ⟨b, sv, a, tu, e', fun z => ne (.inr ⟨z, add_left_cancel (by rwa [← z] at e')⟩)⟩

/-- After j rounds the binomial or orbit lower bound is witnessed using
only q residual names, plus the stated budget of marks. -/
theorem compress [Finite G] (ne : A.Nonempty) (nus : NoUniqueSums A)
    (hk : 0 < k) (hr : 0 < r) (zero : 0 ∈ F) (neg : -F = F)
    (cov : A ⊆ R + F) (sz : R.card ≤ r^2) (target : 9^j*R.card ≤ 16^j*q) :
    ∃ D : Finset G, D.card ≤ j*(2048*r)+q ∧
      lower (Nat.card G).minFac k ≤ (((k+k)*10^j) • (F + signed D)).card := by
  induction j generalizing F R with
  | zero =>
    simp only [pow_zero, one_mul] at target
    refine ⟨R, by simpa, ?_⟩
    rw [pow_zero, mul_one]
    have sub : A ⊆ {(0:G)}+(F+signed R) := by
      rw [singleton_zero, zero_add, add_comm F]
      exact cov.trans (add_subset_add (fun _ => Color.mem_signed) (Subset.refl _))
    apply rectangle hk (by simpa using add_mem_add zero (Color.signed_zero R)) ne ne sub sub
    intro x hx y hy
    obtain ⟨a, ha, b, hb, e, ne'⟩ := nus x hx y hy
    exact ⟨a, ha, b, hb, e, fun z => ne' (.inl ⟨z, add_left_cancel (by rwa [← z] at e)⟩)⟩
  | succ j ih =>
    by_cases sm : ((k+k) • F).card < lower (Nat.card G).minFac k
    case neg =>
      refine ⟨∅, by simp, (le_of_not_gt sm).trans (card_le_card ?_)⟩
      exact nsmul_subset_nsmul (subset_add_left _ (Color.signed_zero _))
        (by simpa using add_mem_add zero (Color.signed_zero (∅ : Finset G)))
        (Nat.le_mul_of_pos_right _ (by positivity))
    let T := R.filter fun x => (slice A F x).Nonempty
    have tc : T.card ≤ R.card := card_filter_le _ _
    have cv : A ⊆ T + F := by
      intro a ha
      obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.mp (cov ha)
      exact add_mem_add (mem_filter.mpr ⟨hb, _, mem_filter.mpr ⟨ha, by simpa⟩⟩) hc
    obtain ⟨P, hp, S, st, sh, hS⟩ := shrink zero neg cv hr (tc.trans sz)
      (fun _ hx _ hy => exit hk zero nus sm (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    have szS := (card_le_card st).trans (tc.trans sz)
    have hq : 9^j*S.card ≤ 16^j*q := by
      rw [pow_succ, pow_succ] at target
      have h := Nat.mul_le_mul_left (9^j) (sh.trans (Nat.mul_le_mul_left 9 tc))
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16)
      nlinarith only [h, target]
    obtain ⟨D, hs, le⟩ := ih (zero_mem_nsmul
        (by simpa using add_mem_add zero (Color.signed_zero P)))
      (by rw [← neg_nsmul, neg_add, neg, Color.symm]) hS szS hq
    refine ⟨P ∪ D, (card_union_le _ _).trans (by rw [Nat.succ_mul]; omega),
      le.trans (card_le_card ?_)⟩
    rw [show (k+k)*10^(j+1)=10*((k+k)*10^j) by ring,
      mul_nsmul (F + signed (P ∪ D)) 10 ((k+k)*10^j), show (10:ℕ) • (F + signed (P ∪ D)) =
        9 • (F + signed (P ∪ D)) + (F + signed (P ∪ D)) from succ_nsmul _ 9]
    apply nsmul_subset_nsmul_left
    exact add_subset_add
      (nsmul_subset_nsmul_left (add_subset_add (Subset.refl _) (signed_mono subset_union_left)))
      ((signed_mono subset_union_right).trans (subset_add_right _ zero))

end
end Green27.Relative
