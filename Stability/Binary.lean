/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Stability.Density

@[expose] public section

/-! Even in the dense branch, every binary replacement saves log(3/2).
This bounds the number of nontrivial midpoints in the actual base. -/
namespace Green27.Referee
open Finset Half Cover Slots Real
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def midpoints {G : Type*} [AddCommGroup G] [DecidableEq G] (W : Finset G) :=
  W.filter fun x => ∃ u ∈ W, ∃ v ∈ W, u ≠ x ∧ x+x=u+v

lemma binary_transfer {G : Type*} [AddCommGroup G] [DecidableEq G]
    {V B : Finset G} {L e : ℕ} {f : G → G} {a : G}
    (le : 4*e ≤ L) (err : ∀ y, Cost B e (f y-(a+y))) :
    (midpoints (V.image f)).card ≤ (V.filter (Rule V B 2 L)).card := by
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro z hz
  obtain ⟨iz,u,iu,v,iv,ne,eq⟩ := mem_filter.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp iz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp iu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp iv
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,pair_of_change hy hw ?_
    (.inl fun h => ne (congrArg f h))⟩,rfl⟩
  have g := ((err y).plus (err w)).minus ((err x).plus (err x))
  rw [← add_sub_add_comm, ← add_sub_add_comm, eq] at g
  convert g.up Subset.rfl (show e+e+(e+e) ≤ L by omega) using 1
  abel

variable {p : ℕ} {A : Finset (ZMod p)} {δ : ℝ}

lemma Profile.binary (H : Profile A δ) (hp : p.Prime) (ne : A.Nonempty) (nus : NoUniqueSums A)
    (near : (1-δ)*Profile.scale A.card ≤ log p/log 3)
    (rules : ∀ a ∈ H.Y, Rule H.V H.B 3 (outer H.r) a)
    (le : H.V.card*log 3 ≤ price A H.V H.Y H.m H.t) :
    ((H.V.filter (Rule H.V H.B 2 (outer H.r))).card:ℝ) ≤ 6*δ*Profile.scale A.card := by
  let U := H.V.filter (Rule H.V H.B 2 (outer H.r))
  let rad (x : ZMod p) := if x ∈ U then 2 else (3:ℕ)
  let R := H.V \ H.Y
  have good : H.V \ R ⊆ H.Y := by
    intro a ha
    exact Classical.byContradiction fun n => (mem_sdiff.mp ha).2
      (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,n⟩)
  have ass : Assignment A H.V H.Y H.B H.V R rad (outer H.r) := by
    refine ⟨Subset.rfl,good,H.tests.zero,mem_sdiff.mpr
      ⟨H.tests.zero,fun h => H.tests.nz _ h rfl⟩,?_,?_,?_,?_⟩
    · intro a ha
      obtain ⟨v,hv,g⟩ := H.cover a ha
      exact ⟨v,hv,g.up H.tests.pb (by have := H.tests.le; unfold outer; omega)⟩
    · intro x; unfold rad; split <;> decide
    · intro x; unfold rad; split <;> decide
    intro x hx
    unfold rad
    split
    · rename_i h; exact (mem_filter.mp h).2
    exact rules x (good hx)
  have prod : (∏ x ∈ H.V, rad x) = 2^U.card*3^(H.V \ U).card := by
    rw [← prod_sdiff (show U ⊆ H.V from filter_subset _ _)]
    rw [prod_congr (s₁ := H.V \ U) (g := fun _ => (3:ℕ)) rfl
      (fun x hx => ite_eq_right (mem_sdiff.mp hx).2)]
    rw [prod_congr (s₁ := U) (g := fun _ => (2:ℕ)) rfl
      (fun x hx => ite_eq_left hx)]
    rw [prod_const, prod_const, mul_comm]
  have rat : 3*log 2 ≤ 2*log 3 := by
    have g := log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
    rw [log_pow, log_pow] at g
    norm_num at g
    exact g
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have l : log (∏ x ∈ H.V, rad x : ℕ) ≤ H.V.card*log 3 - U.card*log 3/3 := by
    rw [prod,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
      log_mul (by positivity) (by positivity),log_pow,log_pow,
      card_sdiff_of_subset (show U ⊆ H.V from filter_subset _ _),
      Nat.cast_sub (card_le_card (show U ⊆ H.V from filter_subset _ _))]
    linarith only [mul_le_mul_of_nonneg_left rat (Nat.cast_nonneg (α := ℝ) U.card)]
  have paid := H.paid hp ne nus ass
    (by apply le_trans _ (Nat.le_add_right _ _); unfold R overhead; omega)
    l (le_trans (sub_le_self _ (by positivity)) le)
  have top : H.V.card*log 3 + log H.auxCount ≤ (1+δ)*Profile.scale A.card*log 3 :=
    (add_le_add le le_rfl).trans H.limit
  have low := (le_div_iff₀ l3).mp near
  change (U.card:ℝ) ≤ _
  apply (mul_le_mul_iff_left₀ l3).mp
  linarith only [top,paid,low]

end
end Green27.Referee
