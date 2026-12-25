/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.Estimate

@[expose] public section
namespace Green27.Groups
open Finset Filter Real Referee Referee.Dyadic
open scoped Classical
noncomputable section

lemma shift {G : Type*} [AddCommGroup G] {A : Finset G} (ha : A.Nonempty)
    (ok : NoUniqueSums A) :
    ∃ T : Finset G, 0 ∈ T ∧ T.card = A.card ∧ NoUniqueSums T := by
  obtain ⟨x,hx⟩ := ha
  let f (a : G) := a-x
  have inj : Function.Injective f := fun _ _ e => sub_left_inj.mp e
  refine ⟨_,mem_image.mpr ⟨x,hx,show f x = 0 from sub_self _⟩,
    card_image_of_injective _ inj,?_⟩
  intro a h b k
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp k
  obtain ⟨y,hy,z,hz,e,n⟩ := ok u hu v hv
  exact ⟨_,mem_image_of_mem f hy,_,mem_image_of_mem f hz,
    by unfold f; rw [←add_sub_add_comm,e,add_sub_add_comm],by simpa only [inj.eq_iff] using n⟩

namespace Packing

lemma bit_estimate {a n p : ℕ} (ha : 1 ≤ a) (hn : B a ≤ n) (hp : 0 < p)
    (err : errorCount (B a) n ≤ 2^(n/B a))
    (h : let b := n/B a+1
         p ≤ 2^(n/2+5*b) * Mixed.ways (7*b) (10*n) * errorCount (B a) n * errorCount (B a) n) :
    bits p ≤ (n:ℝ)/2 + (140*a:ℝ)*n/(B a:ℝ) := by
  let d := B a
  let b := n/d + 1
  have bound := h.trans (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (root_count a n)) err) err)
  rw [←pow_add,←pow_add,←pow_add] at bound
  have l := bits_of_pow hp bound
  have up : n/2+5*b+(a+3)*(15*b)+n/d+n/d ≤ n/2+140*a*(n/d) := by
    have j : 1 ≤ n/d := (Nat.le_div_iff_mul_le (bp a)).mpr (by simpa using hn)
    have q := Nat.mul_le_mul_right (n/d) ha
    have r := Nat.mul_le_mul_left a j
    unfold b
    nlinarith only [j,q,r]
  apply l.trans ((Nat.cast_le.mpr up).trans ?_)
  push_cast
  have half : (↑(n/2):ℝ) ≤ (n:ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact_mod_cast Nat.div_mul_le_self n 2
  have div : (↑(n/d):ℝ) ≤ (n:ℝ)/d := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr (bp a))).mpr
    exact_mod_cast Nat.div_mul_le_self n d
  rw [mul_div_assoc]
  exact add_le_add half (mul_le_mul_of_nonneg_left div (by positivity))

lemma conclude {ε T : ℝ} {a n : ℕ} (he : 0 < ε) (ht : 0 ≤ T)
    (tiny : 600000*(a:ℝ) ≤ ε*(B a:ℝ))
    (up : T ≤ (n:ℝ)/2 + (140*a:ℝ)*n/(B a:ℝ)) : (2-ε)*T ≤ n := by
  by_cases le : T ≤ (n:ℝ)/2
  · nlinarith only [le,mul_nonneg he.le ht]
  have c : (140*a:ℝ)*n/(B a:ℝ) ≤ ε*n/4 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (bp a))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α:=ℝ) n),
      Nat.cast_nonneg (α:=ℝ) (a*n),show (0:ℝ) ≤ (a:ℝ)*n by positivity]
  nlinarith only [up,c,mul_le_mul_of_nonneg_left (not_le.mp le).le he.le]

end Packing

theorem binary_lower_all (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (G : Type*) [AddCommGroup G] [Finite G],
      2 ∣ Nat.card G → N ≤ (Nat.card G / 2).minFac →
      ∀ A : Finset G, 2 ≤ A.card → NoUniqueSums A →
      (2-ε)*bits (Nat.card G / 2).minFac ≤ (A.card:ℝ) := by
  obtain ⟨a,ha,_,tiny⟩ := accuracy he
  obtain ⟨M,err⟩ := eventually_atTop.mp ((eventually_ge_atTop (B a)).and
    (Packing.error_small (B a) (bp a)))
  refine ⟨max (6^(B a)+1) (2^M+1),?_⟩
  intro G _ _ even big A size ok
  obtain ⟨K,c,cov⟩ := double_cover G even
  let _ : DecidableEq (G ⧸ K) := fun x y => Classical.propDecidable (x=y)
  rw [←c] at big ⊢
  obtain ⟨T,z,tc,ht⟩ := shift (card_pos.mp (by omega)) ok
  have hv := binary_lower ((show T.Nonempty from ⟨_,z⟩).image _) (cov.project ht)
  have nlarge : M ≤ T.card := by
    by_contra! low
    have l : q (G ⧸ K) ≤ 2^M := hv.trans
      (Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (card_image_le.trans low.le)))
    unfold q at l
    omega
  obtain ⟨dn,cheap⟩ := err _ nlarge
  have count := Packing.count ht z cov (bp a)
    (show 6^(B a) < q (G ⧸ K) by unfold q; omega)
  rw [←tc]
  exact Packing.conclude he (bits_nonneg _) tiny
    (Packing.bit_estimate (by omega) dn (Nat.minFac_pos _) cheap count)

theorem twice_odd : TwiceOddLaw := by
  intro ε he
  obtain ⟨L,lo⟩ := binary_lower_all ε he
  obtain ⟨U,hi⟩ := binary_upper ε he
  refine ⟨max 3 (max L U),?_⟩
  intro G _ _ mod big
  have even : 2 ∣ Nat.card G := by omega
  have h : 3 ≤ Nat.card G := by
    have hp := Nat.card_pos (α:=G)
    have pos : 0 < Nat.card G / 2 := by omega
    have l := Nat.le_of_dvd pos (Nat.minFac_dvd _)
    omega
  obtain ⟨A,eq,sz,nus⟩ := attained G h
  have bound := lo G even (by omega) A sz nus
  rw [eq] at bound
  exact ⟨bound,hi G even (by omega)⟩

end
end Green27.Groups
