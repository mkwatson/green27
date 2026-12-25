/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.Local
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Exact reduction to the largest cyclic subgroup when the other primes are large. -/
@[expose] public section
namespace Green27.Groups
open Finset Real Filter
open scoped Classical Pointwise
noncomputable section

def CyclicLaw : Prop :=
  ∃ N : ℕ, ∀ (G : Type*) [AddCommGroup G] [Finite G] (e s : ℕ),
    Nat.card G = e*s → e.Coprime s → e ∣ AddMonoid.exponent G → N ≤ s.minFac →
      Green27.minimum G = natMin (AddMonoid.exponent G)

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G]

lemma cyclic_embedding {m : ℕ} {x : H} (h : addOrderOf x = m) [Finite H] :
    ∃ f : ZMod m →+ H, Function.Injective f := by
  let K := AddSubgroup.zmultiples x
  have c : Nat.card K = m := (Nat.card_zmultiples _).trans h
  rw [←c]
  let f := zmodAddCyclicAddEquiv (G := K) inferInstance
  exact ⟨K.subtype.comp f.toAddMonoidHom, K.subtype_injective.comp f.injective⟩

lemma cyclic_separator {x : G} (nx : x ≠ 0) :
    ∃ f : G →+ ZMod (AddMonoid.exponent G), f x ≠ 0 := by
  obtain ⟨ι,fi,n,_,⟨b⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let D := b.trans (DirectSum.addEquivProd _)
  obtain ⟨i,hi⟩ : ∃ i, D x i ≠ 0 := by
    by_contra! h
    exact nx (D.injective (by rw [map_zero]; exact funext h))
  let E := AddMonoid.exponent G
  let proj : G →+ ZMod (n i) := (Pi.evalAddMonoidHom _ i).comp D.toAddMonoidHom
  have dv : n i ∣ E := by
    have h : E • (1 : ZMod (n i)) = 0 := by
      let a : (i : ι) → ZMod (n i) := fun i => 1
      have q := congrArg proj (AddMonoid.exponent_nsmul_eq_zero (D.symm a))
      rw [map_nsmul, map_zero] at q
      have ta : proj (D.symm a) = 1 := by
        change D (D.symm a) i = 1
        rw [D.apply_symm_apply]
      rwa [ta] at q
    simpa only [ZMod.addOrderOf_one] using addOrderOf_dvd_of_nsmul_eq_zero h
  have ep : E ≠ 0 := NeZero.ne _
  let z : Multiplicative (ZMod E) := .ofAdd 1
  have oz : orderOf z = E := ZMod.addOrderOf_one E
  have ord : addOrderOf ((E / n i) • (1 : ZMod E)) = n i := by
    have h := orderOf_pow_orderOf_div (x := z) (by rwa [oz]) (show n i ∣ orderOf z by rwa [oz])
    rw [oz] at h
    exact h
  obtain ⟨f,hf⟩ := cyclic_embedding ord
  exact ⟨f.comp proj,fun h => hi (hf (h.trans (map_zero f).symm))⟩

/-- The initial map is faithful on the e-torsion. Multiplication by s lands
in the maximal cyclic subgroup because its index divides s. -/
lemma initial_map {e s : ℕ} (order : Nat.card G = e*s)
    (cop : e.Coprime s) (dv : e ∣ AddMonoid.exponent G) :
    ∃ f : G →+ ZMod (AddMonoid.exponent G), ∀ x, x ≠ 0 → e • x = 0 → f x ≠ 0 := by
  obtain ⟨a,ha⟩ := AddMonoid.exists_addOrderOf_eq_exponent (G:=G) .of_finite
  let K := AddSubgroup.zmultiples a
  have c : Nat.card K = AddMonoid.exponent G := (Nat.card_zmultiples _).trans ha
  have ds : Nat.card (G ⧸ K) ∣ s := by
    have ep : 0 < e := Nat.pos_of_mul_pos_right (order ▸ Nat.card_pos (α := G))
    apply Nat.dvd_of_mul_dvd_mul_right ep
    rw [mul_comm s,←order,K.card_eq_card_quotient_mul_card_addSubgroup]
    exact Nat.mul_dvd_mul_left _ (by rwa [c])
  have mem (x : G) : s • x ∈ K := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    let proj := QuotientAddGroup.mk' K
    change proj (s • x) = 0
    rw [map_nsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_natCard _).trans ds)
  let j := (s • AddMonoidHom.id G).codRestrict K mem
  obtain ⟨u⟩ : Nonempty (ZMod (AddMonoid.exponent G) ≃+ K) := by
    rw [←c]
    exact ⟨zmodAddCyclicAddEquiv inferInstance⟩
  refine ⟨u.symm.toAddMonoidHom.comp j,fun x nx hx eq => ?_⟩
  have h : j x = 0 := u.symm.injective (eq.trans (map_zero u.symm).symm)
  have sx : s • x = 0 := congrArg K.subtype h
  have d := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hx)
    (addOrderOf_dvd_of_nsmul_eq_zero sx)
  rw [cop.gcd_eq_one] at d
  exact nx (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one d))

omit [Finite G] in
/-- Along a line in the group of homomorphisms, each old difference
can forbid at most one of the first p coefficients. -/
lemma avoid [Finite H] {s : ℕ} (D : Finset G) (small : D.card < s.minFac)
    (f g : G →+ H) (period : ∀ x, s • g x = 0) :
    ∃ j : ℕ, ∀ x ∈ D, (f x ≠ 0 ∨ g x ≠ 0) → (f + j • g) x ≠ 0 := by
  let bad (x : G) := (range s.minFac).filter fun j =>
    (f x ≠ 0 ∨ g x ≠ 0) ∧ f x + j • g x = 0
  have card (x : G) (_ : x ∈ D) : (bad x).card ≤ 1 := by
    have up {i j : ℕ} (hi : i ∈ bad x) (hj : j ∈ bad x) (le : i ≤ j) : i = j := by
      obtain ⟨_,nz,u⟩ := mem_filter.mp hi
      obtain ⟨h,_,v⟩ := mem_filter.mp hj
      have ng : g x ≠ 0 := by
        intro z
        simp [z] at u
        exact nz.elim (fun n => n u) (fun n => n z)
      have t : (j-i) • g x = 0 := by
        apply add_right_cancel (b := i • g x)
        rw [← add_nsmul,Nat.sub_add_cancel le,zero_add]
        exact add_left_cancel (v.trans u.symm)
      have large : s.minFac ≤ addOrderOf (g x) := by
        have w : addOrderOf (g x) ≠ 1 := fun h => ng (AddMonoid.addOrderOf_eq_one_iff.mp h)
        apply Nat.minFac_le_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero (period x))
        have := addOrderOf_pos (g x)
        omega
      have q := mem_range.mp h
      have := Nat.eq_zero_of_dvd_of_lt (addOrderOf_dvd_of_nsmul_eq_zero t)
        ((Nat.sub_le _ _).trans_lt (q.trans_le large))
      omega
    exact card_le_one.mpr fun i hi j hj => (le_total i j).elim (up hi hj) (fun h => (up hj hi h).symm)
  have l : (D.biUnion bad).card < (range s.minFac).card := by
    rw [card_range]
    exact (card_biUnion_le_card_mul _ _ 1 card).trans_lt (by simpa using small)
  obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card l
  refine ⟨j, fun x hx nx e => nj (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hj,nx,?_⟩⟩)⟩
  simpa only [AddMonoidHom.add_apply,AddMonoidHom.nsmul_apply] using e

lemma separate_many {e s : ℕ} (order : Nat.card G = e*s)
    (cop : e.Coprime s) (dv : e ∣ AddMonoid.exponent G)
    (D : Finset G) (small : D.card < s.minFac) :
    ∃ f : G →+ ZMod (AddMonoid.exponent G),
      ∀ x, x ≠ 0 → (e • x = 0 ∨ x ∈ D) → f x ≠ 0 := by
  induction D using Finset.induction_on with
  | empty =>
    obtain ⟨f,hf⟩ := initial_map order cop dv
    exact ⟨_, fun x hx h => hf x hx (h.resolve_right (notMem_empty _))⟩
  | @insert x D xD ih =>
    obtain ⟨f,hf⟩ := ih ((card_le_card (subset_insert x D)).trans_lt small)
    by_cases trivial : e • x = 0
    · refine ⟨f,fun y ny h => hf _ ny ?_⟩
      rcases h with h|h
      · exact .inl h
      rcases mem_insert.mp h with rfl|t
      · exact .inl trivial
      exact .inr t
    obtain ⟨u,hu⟩ := cyclic_separator trivial
    let g := e • u
    have per (y : G) : s • g y = 0 := by
      rw [show g y = e • u y from AddMonoidHom.nsmul_apply _ _ _, ←mul_nsmul,←order,
        ←map_nsmul,addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard y),map_zero]
    obtain ⟨j,hj⟩ := avoid _ small f g per
    refine ⟨f + j • g,fun y ny h => ?_⟩
    rcases h with z|m
    · have gy : g y = 0 := by
        rw [show g y = e • u y from AddMonoidHom.nsmul_apply _ _ _,←map_nsmul,z,map_zero]
      simpa only [AddMonoidHom.add_apply,AddMonoidHom.nsmul_apply,gy,smul_zero,add_zero]
        using (show f y ≠ 0 from hf y ny (.inl z))
    apply hj y m
    rcases mem_insert.mp m with rfl|t
    · exact .inr (by rw [map_nsmul] at hu; exact hu)
    exact .inl (hf _ ny (.inr t))

theorem cyclic_small {e s : ℕ} (order : Nat.card G = e*s)
    (cop : e.Coprime s) (dv : e ∣ AddMonoid.exponent G)
    (big : 3 ≤ Nat.card G) (small : (Green27.minimum G)^2 < s.minFac) :
    Green27.minimum G = natMin (AddMonoid.exponent G) := by
  obtain ⟨A,ac,sz,ok⟩ := attained G big
  have l : (A-A).card < s.minFac := card_sub_le.trans_lt (by rwa [ac,←sq])
  obtain ⟨f,hf⟩ := separate_many order cop dv (A-A) l
  have inj : Set.InjOn f A := by
    intro x hx y hy eq
    by_contra ne
    exact hf (x-y) (sub_ne_zero.mpr ne) (.inr (sub_mem_sub hx hy)) (by rw [map_sub,eq,sub_self])
  have nus : NoUniqueSums (A.image f) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,d,hd,eq,n⟩ := ok a ha b hb
    refine ⟨_,mem_image_of_mem f hc,_,mem_image_of_mem f hd,by rw [←map_add,←map_add,eq],?_⟩
    rintro (⟨u,v⟩|⟨u,v⟩)
    · exact n (.inl ⟨inj ha hc u,inj hb hd v⟩)
    exact n (.inr ⟨inj ha hd u,inj hb hc v⟩)
  have sc := card_image_of_injOn inj
  have large : 3 ≤ Nat.card (ZMod (AddMonoid.exponent G)) := by
    by_contra! h
    exact no_witness h (by rw [sc]; exact sz) nus
  obtain ⟨B,bc,bs,w⟩ := attained _ large
  obtain ⟨a,ha⟩ := AddMonoid.exists_addOrderOf_eq_exponent (G:=G) .of_finite
  obtain ⟨g,hg⟩ := cyclic_embedding ha
  obtain ⟨U,uc,un⟩ := transfer g hg w
  exact le_antisymm ((min_le (by omega) un).trans_eq (uc.trans bc))
    ((min_le (by rw [sc]; exact sz) nus).trans_eq (sc.trans ac))

lemma fourth_small : ∀ᶠ p : ℕ in atTop, ((log p/log 3)^2)^2 < (p:ℝ) := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (Referee.Dyadic.exponential 2 5))
  filter_upwards [eventually_ge_atTop (2^T)] with p hp
  let t := Nat.log 2 p
  have pos : 0 < p := (show 0 < 2^T by positivity).trans_le hp
  obtain ⟨lt,up⟩ := ht t (Nat.le_log_of_pow_le (by decide) hp)
  have hi : log p / log 3 ≤ (↑(2*t):ℝ) := by
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<3))).mpr
    have a : p ≤ 3^(2*t) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
        (Nat.pow_le_pow_right (by decide) (show t+1 ≤ 2*t by omega)))
    have u := log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr a)
    rwa [Nat.cast_pow,Nat.cast_ofNat,log_pow] at u
  have small : (2*t)^4 < p := (Nat.pow_lt_pow_right (by omega : 1 < 2*t)
    (by decide : 4 < 5)).trans_le (up.trans (Nat.pow_log_le_self 2 pos.ne'))
  rw [←pow_mul]
  exact (pow_le_pow_left₀ (div_nonneg (log_natCast_nonneg _) (log_nonneg (by norm_num))) hi
    4).trans_lt (by exact_mod_cast small)

theorem cyclic : CyclicLaw := by
  have ub := Referee.minimum_upper (1/2) (by norm_num)
  rw [Fidelity.primesAtTop,eventually_inf_principal] at ub
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((eventually_ge_atTop 3).and (ub.and fourth_small))
  refine ⟨N,?_⟩
  intro G _ _ e s order cop dv large
  obtain ⟨p3,hu,small⟩ := hn _ large
  have ps := Nat.minFac_dvd s
  have pr := Nat.minFac_prime (show s ≠ 1 from fun t => by simp [t] at p3)
  have pg : s.minFac ∣ Nat.card G := ps.trans (by rw [order]; exact dvd_mul_left _ _)
  have big := p3.trans (Nat.le_of_dvd Nat.card_pos pg)
  apply cyclic_small order cop dv big
  have top := hu pr
  rw [Fidelity.same_minimum pr p3,show (1/2:ℝ)+1/2=1 by norm_num,one_mul] at top
  have u := (Nat.cast_le (α:=ℝ) |>.mpr (subgroup_upper G pr p3 pg)).trans top
  exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) u 2).trans_lt small

/-- A single cutoff handles both growing regimes. -/
theorem cyclic_form :
    ∃ N : ℕ, ∀ (G : Type*) [AddCommGroup G] [Finite G],
      (N ≤ q G ∨ Nat.card G % 4 = 2 ∧ N ≤ (Nat.card G / 2).minFac) →
        Green27.minimum G = natMin (AddMonoid.exponent G) := by
  obtain ⟨N,h⟩ := cyclic
  refine ⟨N,?_⟩
  intro G _ _ good
  rcases good with u | ⟨even,u⟩
  · exact h G 1 (Nat.card G) (one_mul _).symm (Nat.coprime_one_left _) (one_dvd _) u
  obtain ⟨a,ha⟩ := exists_prime_addOrderOf_dvd_card' 2 (by omega : 2 ∣ Nat.card G)
  exact h G 2 (Nat.card G / 2) (by omega)
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    (by rw [←ha]; exact AddMonoid.addOrder_dvd_exponent _) u

/-- In particular the threshold in this equality is uniform in the rank. -/
theorem elementary :
    ∃ N : ℕ, ∀ (p : ℕ), p.Prime → N ≤ p →
      ∀ (G : Type*) [AddCommGroup G] [Finite G] [Nontrivial G],
        (∀ x : G, p • x = 0) → Green27.minimum G = natMin p := by
  obtain ⟨N,h⟩ := cyclic_form
  refine ⟨N,?_⟩
  intro p hp np G _ _ _ kill
  have big : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have pr := leastPrime G big
  let _ : Fact (q G).Prime := ⟨pr⟩
  obtain ⟨a,ha⟩ := exists_prime_addOrderOf_dvd_card' (q G) (Nat.minFac_dvd _)
  have exp : AddMonoid.exponent G = p :=
    Eq.symm <| (hp.dvd_iff_eq (AddMonoid.one_lt_exponent (G:=G)).ne').mp
      (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr kill)
  have eq : q G = p := Eq.symm <| (hp.dvd_iff_eq pr.ne_one).mp (by
    rw [←ha]
    exact addOrderOf_dvd_of_nsmul_eq_zero (kill a))
  exact (h G (.inl (by rwa [eq]))).trans (congrArg natMin exp)

end
end Green27.Groups
