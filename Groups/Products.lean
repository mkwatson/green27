/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.Basic
public import SpotProgram.HankelBound
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace Green27.Groups
open Finset Real
open scoped Classical Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G]

lemma product_attained (h : 1 < Nat.card G) :
    ∃ A : Finset G, A.card = orderedMin G ∧ 2 ≤ A.card ∧ Repeated A A := by
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, ← card_univ] at h
  have rep : Repeated (univ : Finset G) univ := by
    intro x hx y _
    obtain ⟨a, _, b, _, ab⟩ := one_lt_card.mp h
    obtain ⟨c, hc⟩ : ∃ c : G, x ≠ c := by
      by_cases t : x = a
      · exact ⟨b, t.symm ▸ ab⟩
      exact ⟨a, t⟩
    exact ⟨c, mem_univ _, c⁻¹*(x*y), mem_univ _, by simp, hc⟩
  obtain ⟨A, eq, sz, ok⟩ := Nat.sInf_mem (s := {n : ℕ | ∃ A : Finset G,
    A.card = n ∧ 2 ≤ n ∧ Repeated A A}) ⟨_, univ, rfl, h, rep⟩
  exact ⟨A, eq, eq.symm ▸ sz, ok⟩

omit [Finite G] in
lemma product_min_le {A : Finset G} (sz : 2 ≤ A.card) (ok : Repeated A A) :
    orderedMin G ≤ A.card := Nat.sInf_le ⟨A, rfl, sz, ok⟩

theorem involution : InvolutionLaw := by
  intro G _ _ h
  obtain ⟨A, eq, sz, ok⟩ := product_attained h
  constructor
  · intro m
    obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp (eq.trans m)
    obtain ⟨c, hc, d, hd, e, ne⟩ := ok a (by simp) a (by simp)
    have nd : a ≠ d := fun t => ne (mul_right_cancel (e.trans (by rw [t])))
    simp only [mem_insert, mem_singleton] at hc hd
    have cb := hc.resolve_left ne.symm
    have db := hd.resolve_left nd.symm
    by_contra odd
    have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm
    apply ab
    exact cop.pow_left_bijective.injective (by simpa [sq, cb, db] using e)
  intro dvd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 dvd
  obtain ⟨gg, gn⟩ := orderOf_eq_prime_iff.mp hg
  rw [sq] at gg
  have c : ({1,g} : Finset G).card = 2 := by simp [Ne.symm gn]
  refine le_antisymm ((product_min_le c.ge ?_).trans_eq c) (by omega)
  intro a ha b hb
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with e | e <;> rcases hb with t | t <;> subst a <;> subst b
  · exact ⟨g, by simp, g, by simp, by simp [gg], gn.symm⟩
  · exact ⟨g, by simp, 1, by simp, by simp, gn.symm⟩
  · exact ⟨1, by simp, g, by simp, by simp, gn⟩
  · exact ⟨1, by simp, 1, by simp, by simp [gg], gn⟩

theorem even_order (dvd : 2 ∣ Nat.card G) : orderedMin G = 2 :=
  (involution G (Nat.le_of_dvd Nat.card_pos dvd)).mpr dvd

theorem dihedral (n : ℕ) [NeZero n] : orderedMin (DihedralGroup n) = 2 :=
  even_order (by rw [DihedralGroup.nat_card]; exact dvd_mul_right _ _)

theorem symmetric (n : ℕ) (h : 2 ≤ n) : orderedMin (Equiv.Perm (Fin n)) = 2 :=
  even_order (by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    exact Nat.dvd_factorial (by decide) h)

/-- This parameter records exactly the external input needed for the simple group corollary. -/
theorem simple [IsSimpleGroup G] (nc : ¬ ∀ x y : G, x*y=y*x)
    (odd_order : ¬ 2 ∣ Nat.card G → Group.IsSolvable G) : orderedMin G = 2 := by
  apply even_order
  exact Classical.byContradiction fun h =>
    nc (IsSimpleGroup.comm_iff_isSolvable.mpr (odd_order h))

lemma Repeated.large {A B : Finset G} (rep : Repeated A B) (ha : A.Nonempty)
    (hb : B.Nonempty) : 1 < Nat.card G := by
  obtain ⟨a, h⟩ := ha
  obtain ⟨b, k⟩ := hb
  obtain ⟨c, hc, _, _, _, ne⟩ := rep a h b k
  exact Finite.one_lt_card_iff_nontrivial.mpr ⟨a,c,ne⟩

/-- A uniquely represented projected product forces a smaller rectangle in the kernel.
The two translations go on the outside of the product, so no conjugation occurs. -/
lemma descend {H : Type*} [Group H] (f : G →* H) {A B : Finset G}
    (rep : Repeated A B) (bad : ¬ Repeated (A.image f) (B.image f)) :
    ∃ U V : Finset f.ker, U.Nonempty ∧ V.Nonempty ∧ Repeated U V ∧
      U.card ≤ A.card ∧ V.card ≤ B.card := by
  unfold Repeated at bad
  push Not at bad
  obtain ⟨u, hu, v, hv, uniq⟩ := bad
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
  let _ := Fintype.ofFinite f.ker
  let U := univ.filter fun x : f.ker => a*x.val ∈ A
  let V := univ.filter fun y : f.ker => y.val*b ∈ B
  refine ⟨U, V, ⟨1, by simp [U, ha]⟩, ⟨1, by simp [V, hb]⟩, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨c, hc, d, hd, eq, ne⟩ := rep _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
    have fx : f x.val = 1 := x.property
    have fy : f y.val = 1 := y.property
    have e : f a * f b = f c * f d := by simpa [map_mul, fx, fy] using congrArg f eq
    have ac := uniq _ (mem_image_of_mem f hc) _ (mem_image_of_mem f hd) e
    have bd : f b = f d := mul_left_cancel (e.trans (by rw [ac]))
    let z : f.ker := ⟨a⁻¹*c, by simp [MonoidHom.mem_ker, ac]⟩
    let w : f.ker := ⟨d*b⁻¹, by simp [MonoidHom.mem_ker, bd]⟩
    have az : a*z.val = c := by simp [z]
    have wb : w.val*b = d := by simp [w]
    refine ⟨z, mem_filter.mpr ⟨mem_univ _, by rwa [az]⟩,
      w, mem_filter.mpr ⟨mem_univ _, by rwa [wb]⟩, ?_, fun h => ne (by rw [h, az])⟩
    apply Subtype.ext
    change x.val * y.val = z.val * w.val
    rw [← az, ← wb] at eq
    simp only [mul_assoc, mul_right_inj] at eq
    exact mul_right_cancel (by simpa only [mul_assoc] using eq)
  · exact card_le_card_of_injOn (fun x : f.ker => a*x.val)
      (fun _ hx => (mem_filter.mp hx).2)
      (fun _ _ _ _ e => Subtype.ext (mul_left_cancel e))
  exact card_le_card_of_injOn (fun y : f.ker => y.val*b)
    (fun _ hy => (mem_filter.mp hy).2)
    (fun _ _ _ _ e => Subtype.ext (mul_right_cancel e))

theorem rectangle_reduction.{u} : RectangleReduction.{u} := by
  suffices ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G], Nat.card G ≤ n →
      ∀ A B : Finset G, A.Nonempty → B.Nonempty → Repeated A B →
      ∃ (H : Type u) (_ : CommGroup H) (_ : Finite H) (U V : Finset H),
        Nat.card H ∣ Nat.card G ∧ U.Nonempty ∧ V.Nonempty ∧ Repeated U V ∧
          U.card ≤ A.card ∧ V.card ≤ B.card from fun G _ _ _ => this _ G le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ hn A B ha hb rep
    let _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (rep.large ha hb)
    let f : G →* Abelianization G := Abelianization.of
    let _ : Finite (Abelianization G) := by unfold Abelianization; infer_instance
    by_cases test : Repeated (A.image f) (B.image f)
    · have dv : Nat.card (Abelianization G) ∣ Nat.card G :=
        (commutator G).card_quotient_dvd_card
      exact ⟨_,inferInstance,inferInstance,_,_,dv,ha.image f,hb.image f,test,
        card_image_le,card_image_le⟩
    obtain ⟨U,V,hu,hv,ok,ca,cb⟩ := descend f rep test
    have lt : f.ker < ⊤ := by
      rw [show f.ker = commutator G from Abelianization.ker_of G]
      exact Group.IsSolvable.commutator_lt_top_of_nontrivial G
    have smaller := (Subgroup.card_lt_of_lt lt).trans_le ((Subgroup.card_le_card_group _).trans hn)
    obtain ⟨H,inst,fin,X,Y,dv,nx,ny,h,ax,ay⟩ := ih _ smaller f.ker le_rfl U V hu hv ok
    exact ⟨H,inst,fin,X,Y,dv.trans f.ker.card_subgroup_dvd_card,nx,ny,h,ax.trans ca,ay.trans cb⟩

/-- Every long sum in a minimal rectangle can begin with the same left letter.
Deleting that letter leaves the entire orbit in a sum of the right side. -/
lemma right_alphabet {H : Type*} [AddCommGroup H] [Finite H] {B C : Finset H}
    (hB : B.Nonempty) (hC : C.Nonempty) (h : Hankel.Closed B C)
    {a b : ℕ} (ba : B.card ≤ a) (cb : C.card ≤ b) : q H ≤ (a+b).choose a := by
  let family : Set (Finset H) :=
    {U | U ⊆ B ∧ U.Nonempty ∧ ∃ V ⊆ C, V.Nonempty ∧ Hankel.Closed U V}
  obtain ⟨U, ⟨hUB, hU, V, hVC, hV, hUV⟩, hmin⟩ :=
    Finset.isWellFounded_ssubset.has_min family ⟨B, Subset.rfl, hB, C, Subset.rfl, hC, h⟩
  have mn : Hankel.Minimal U V := ⟨hUV, fun X hX hx Y hY hy hxy =>
    hmin X ⟨hX.1.trans hUB, hx, Y, hY.trans hVC, hy, hxy⟩ hX⟩
  obtain ⟨w,hw⟩ := hU
  have row : (1 • U).card < (1+a).choose 1 := by
    rw [one_nsmul, Nat.choose_one_right]
    have := (card_le_card hUB).trans ba
    omega
  have low := Hankel.orbit_order ⟨_,hw⟩ hV hUV (by decide : 0 < 1) row
  have strip : 1 • U + a • V ⊆ {w} + a • V := by
    intro z hz
    have t := Hankel.saturate mn hw (by decide : 0 < 1) row _ hz
    simp only [Nat.sub_self,zero_nsmul,zero_add] at t
    exact mem_add.mpr ⟨w,mem_singleton_self _,z-w,t,by abel⟩
  have size := low.trans (card_le_card strip)
  rw [card_singleton_add] at size
  have := (card_le_card hVC).trans cb
  exact size.trans ((card_nsmul_le_choose V a).trans (Nat.choose_le_choose _ (by omega)))

theorem solvable_binomial : BinomialLaw := by
  intro G _ _ _ A B ha hb rep
  obtain ⟨H,comm,fin,U,V,dv,hu,hv,r,ca,cb⟩ := rectangle_reduction G A B ha hb rep
  have le : q G ≤ q H := Nat.minFac_le_of_dvd (Nat.minFac_prime (r.large hu hv).ne').two_le
    ((Nat.minFac_dvd _).trans dv)
  let f : H → Additive H := Additive.ofMul
  have cl : Hankel.Closed (U.image f) (V.image f) := by
    intro x hx y hy
    obtain ⟨a, h, rfl⟩ := mem_image.mp hx
    obtain ⟨b, k, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc, d, hd, e, ne⟩ := r a h b k
    exact ⟨_, mem_image_of_mem f hc, _, mem_image_of_mem f hd, congrArg f e,
      fun t => ne (congrArg Additive.toMul t)⟩
  have bound := right_alphabet (hu.image f) (hv.image f) cl
    (card_image_le.trans ca) (card_image_le.trans cb)
  unfold q at bound
  rw [Nat.card_congr Additive.toMul] at bound
  exact le.trans bound

theorem ordered_lower : OrderedLower := by
  intro G _ _ h ft
  by_cases e : 2 ∣ Nat.card G
  · rw [even_order e]
    exact (Nat.minFac_le_of_dvd (by decide) e).trans (by decide)
  let _ := ft e
  obtain ⟨A,eq,sz,rep⟩ := product_attained h
  have ne := card_pos.mp (show 0 < A.card by omega)
  simpa only [eq,two_mul] using
    (solvable_binomial G A A ne ne rep).trans (Nat.choose_le_two_pow _ _)

theorem solvable : SolvableLower := by
  intro G _ _ _ A B ha hb rep
  have ineq := (solvable_binomial G A B ha hb rep).trans (Nat.choose_le_two_pow _ _)
  have l := log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _)) (Nat.cast_le.mpr ineq)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_add] at l
  have a : (A.card:ℝ) ≤ (max A.card B.card : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
  have b : (B.card:ℝ) ≤ (max A.card B.card : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
  unfold q at *
  linarith only [a,b,l, Nat.cast_nonneg (α := ℝ) A.card,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (show 0 ≤ (A.card:ℝ)+B.card by positivity)]

theorem solvable_min [Group.IsSolvable G] (h : 1 < Nat.card G) :
    log (q G) ≤ 3 * (orderedMin G : ℝ) := by
  obtain ⟨A, eq, sz, rep⟩ := product_attained h
  have ne := card_pos.mp (show 0 < A.card by omega)
  simpa [eq] using solvable G A A ne ne rep

end
end Green27.Groups
