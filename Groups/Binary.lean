/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.Products
public import HFold.Bound

@[expose] public section
namespace Green27.Groups
open Finset Real
open scoped Classical Pointwise
noncomputable section

def Balanced {G : Type*} [AddGroup G] (S : Finset G) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x+x = y+z ∧ x ≠ y

lemma balanced_le {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (dv : p ∣ Nat.card G)
    {S : Finset (ZMod p)} (ne : S.Nonempty) (bal : Balanced S) :
    orderedMin G ≤ S.card := by
  have dvd : p ∣ Nat.card (Additive G) := by rwa [Nat.card_congr Additive.toMul]
  obtain ⟨f, hf⟩ := prime_embedding (Additive G) hp dvd
  let g := fun x => (f x).toMul
  have inj : Function.Injective g := Additive.toMul.injective.comp hf
  have hom (x y) : g (x+y) = g x * g y := congrArg Additive.toMul (map_add f x y)
  have c := card_image_of_injective S inj
  obtain ⟨x, hx⟩ := ne
  obtain ⟨y, hy, _, _, _, xy⟩ := bal x hx
  have sz : 1 < S.card := one_lt_card.mpr ⟨_, hx, _, hy, xy⟩
  apply le_trans _ c.le
  apply product_min_le (by omega)
  intro a ha b hb
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
  by_cases e : u = v
  · subst v
    obtain ⟨s, hs, t, ht, h, n⟩ := bal u hu
    exact ⟨_, mem_image_of_mem g hs, _, mem_image_of_mem g ht, by rw [← hom, ← hom, h],
      fun eq => n (inj eq)⟩
  exact ⟨_, mem_image_of_mem g hv, _, mem_image_of_mem g hu,
    by rw [← hom, ← hom, add_comm], fun eq => e (inj eq)⟩

namespace Binary
variable {p N k i : ℕ}

def Q (p i : ℕ) : ℤ := (p / 2^i : ℕ)

lemma bit (p i : ℕ) : 0 ≤ Q p i - 2 * Q p (i+1) ∧ Q p i - 2 * Q p (i+1) ≤ 1 := by
  have h := Nat.mod_lt (p / 2^i) (by decide : 0 < 2)
  have e := Nat.mod_add_div (p / 2^i) 2
  simp only [Q, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

lemma mono (p : ℕ) {i j : ℕ} (h : i ≤ j) : Q p j ≤ Q p i := by
  unfold Q
  exact_mod_cast Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    (by positivity : 0 < (2:ℕ)^i) (a := p)

@[simp] lemma start (p : ℕ) : Q p 0 = p := by simp [Q]

lemma endpoints (hp : 2 ≤ p) : Q p (Nat.log 2 p) = 1 := by
  have h := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
  have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  rw [pow_succ, mul_comm] at h'
  have a := Nat.div_pos h (by positivity)
  have b := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^Nat.log 2 p)).mpr h'
  unfold Q
  omega

def mid (S : Finset (ZMod p)) (x : ZMod p) :=
  ∃ y ∈ S, ∃ z ∈ S, x+x = y+z ∧ x ≠ y

lemma replace {S : Finset (ZMod p)} {x y z : ℤ} (hy : (y : ZMod p) ∈ S)
    (hz : (z : ZMod p) ∈ S) (eq : 2*x = y+z) (ne : x ≠ y)
    (l : x-y < p) (u : y-x < p) : mid S (x : ZMod p) := by
  exact ⟨_, hy, _, hz, by rw [← two_mul]; simpa using congrArg (fun n : ℤ => (n : ZMod p)) eq, HFold.cast_ne ne l u⟩

/-- Signed binary prefixes. -/
theorem short (hp : 2 ≤ p) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ Balanced S ∧ S.card ≤ 2 * Nat.log 2 p + 1 := by
  let L := Nat.log 2 p
  let T := (range L).image fun i => (Q p (i+1) : ZMod p)
  let S := insert 0 (T ∪ -T)
  have z : (0 : ZMod p) ∈ S := mem_insert_self _ _
  have neg {x : ZMod p} (h : x ∈ S) : -x ∈ S := by
    rcases mem_insert.mp h with rfl|h
    · simpa using z
    rcases mem_union.mp h with a|a
    · exact mem_insert_of_mem (mem_union_right _ (neg_mem_neg a))
    exact mem_insert_of_mem (mem_union_left _ (by simpa using neg_mem_neg a))
  have inS {i : ℕ} (le : i ≤ L) : (Q p i : ZMod p) ∈ S := by
    cases i with
    | zero => simpa using z
    | succ j => exact mem_insert_of_mem (mem_union_left _
        (mem_image_of_mem _ (mem_range.mpr (by omega))))
  have one : ((1:ℤ) : ZMod p) ∈ S := by rw [← endpoints hp]; exact inS le_rfl
  have unit : ((-1:ℤ) : ZMod p) ∈ S := by rw [Int.cast_neg]; exact neg one
  have good (x) (h : x ∈ T) : mid S x := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    have le := mem_range.mp hi
    have l : 1 ≤ Q p (i+1) := (endpoints hp).symm.le.trans (mono p le)
    have u := (mono p (Nat.zero_le i)).trans_eq (start p)
    have t := bit p i
    have d : ((2*Q p (i+1) - Q p i : ℤ) : ZMod p) ∈ S := by
      rcases show 2*Q p (i+1)-Q p i = -1 ∨ 2*Q p (i+1)-Q p i = 0 by omega with e|e
      · rwa [e]
      simpa [e] using z
    exact replace (inS le.le) d (by omega) (by omega) (by omega) (by omega)
  refine ⟨S, ⟨_,z⟩, ?_, ?_⟩
  · intro x hx
    change mid S x
    rcases mem_insert.mp hx with rfl|h
    · have u := replace (x := 0) one unit (by decide) (by decide) (by omega) (by omega)
      simpa [mid] using u
    rcases mem_union.mp h with a|a
    · exact good _ a
    obtain ⟨u, hu, rfl⟩ := mem_neg.mp a
    obtain ⟨y, hy, w, hw, e, ne⟩ := good _ hu
    exact ⟨_, neg hy, _, neg hw, by rw [← neg_add, ← neg_add, e], fun v => ne (neg_injective v)⟩
  have ct : T.card ≤ L := card_image_le.trans_eq (card_range _)
  exact (card_insert_le _ _).trans (by have := card_union_le T (-T); rw [card_neg] at this; omega)

/-- The offset is twice a prefix so the long jump needs no rounding digit. -/
def X (p k i : ℕ) := Q p i - 2*Q p (i+k)
def Y (p i : ℕ) := -Q p i
def Z (p i : ℕ) := -2*Q p i

def seed (p N k : ℕ) : Finset (ZMod p) :=
  ((range (N+1)).image fun i => (X p k i : ZMod p)) ∪
  ((range (k+1)).image fun i => (Z p i : ZMod p)) ∪
  ((range k).image fun i => (Y p i : ZMod p)) ∪
  ((range (N/k+1)).image fun j => (Y p (N%k + j*k) : ZMod p)) ∪
  ((Icc (Y p N) (X p k N)).image fun i : ℤ => (i : ZMod p))

lemma endQ (hp : 0 < p) (hn : Nat.log 2 p = N+4) : 16 ≤ Q p N ∧ Q p N ≤ 31 := by
  have l : 16 * 2^N ≤ p := by simpa [hn, pow_add, mul_comm] using Nat.pow_log_le_self 2 hp.ne'
  have h : p < 32 * 2^N := by
    rw [mul_comm, show 32 = 2^5 by decide, ← pow_add, show N+5=Nat.log 2 p+1 by omega]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have lo := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^N)).mpr l
  have hi := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^N)).mpr h
  unfold Q
  omega

lemma endX (hk : 2 ≤ k) (h : 16 ≤ Q p N ∧ Q p N ≤ 31) :
    8 ≤ X p k N ∧ X p k N ≤ 31 := by
  have m := mono p (show N+1+1 ≤ N+k by omega)
  have := bit p N
  have := bit p (N+1)
  have pos : 0 ≤ Q p (N+k) := Int.natCast_nonneg _
  unfold X
  omega

lemma seed_card (hk : 2 ≤ k) (h : 16 ≤ Q p N ∧ Q p N ≤ 31) :
    (seed p N k).card ≤ N + 2*k + N/k + 66 := by
  have := endX hk h
  have length : (Icc (Y p N) (X p k N)).card ≤ 63 := by rw [Int.card_Icc]; unfold Y; omega
  unfold seed
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
        card_image_le)) card_image_le)) card_image_le).trans ?_)
  simp only [card_range]
  omega

lemma seed_balanced (hp : 16 ≤ p) (hk : 2 ≤ k)
    (en : 16 ≤ Q p N ∧ Q p N ≤ 31) : Balanced (seed p N k) := by
  let S := seed p N k
  have ex := endX hk en
  have en' : -31 ≤ Y p N ∧ Y p N ≤ -16 := by unfold Y; omega
  have ix {i : ℕ} (h : i ≤ N) : (X p k i : ZMod p) ∈ S :=
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_image_of_mem _ (mem_range.mpr (by omega))))))
  have iz {i : ℕ} (h : i ≤ k) : (Z p i : ZMod p) ∈ S :=
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ (mem_range.mpr (by omega))))))
  have iy {i : ℕ} (h : i < k) : (Y p i : ZMod p) ∈ S :=
    mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ (mem_range.mpr h))))
  have ij {j : ℕ} (h : j ≤ N/k) : (Y p (N%k+j*k) : ZMod p) ∈ S :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega))))
  have ir {a : ℤ} (l : Y p N ≤ a) (h : a ≤ X p k N) : (a : ZMod p) ∈ S :=
    mem_union_right _ (mem_image_of_mem _ (mem_Icc.mpr ⟨l,h⟩))
  have inside {x : ℤ} (l : Y p N < x) (h : x < X p k N) : mid S (x : ZMod p) :=
    replace (ir (a := x-1) (by omega) (by omega)) (ir (a := x+1) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega)
  have digit {x a : ℤ} (ha : (a : ZMod p) ∈ S) (lo : -2 ≤ 2*x-a) (hi : 2*x-a ≤ 2) :
      mid S (x : ZMod p) := by
    let d := 2*x-a
    by_cases e : (x : ZMod p) = (d : ZMod p)
    · rw [e]; exact inside (by unfold d; omega) (by unfold d; omega)
    exact ⟨_,ir (a := d) (by unfold d; omega) (by unfold d; omega),_,ha,
      by unfold d; push_cast; ring,e⟩
  have zero : mid S 0 := by simpa using inside (x := 0) (by omega) (by omega)
  have gz (j : ℕ) (l : j ≤ k) : mid S (Z p j : ZMod p) := by
    cases j with
    | zero => simpa [Z] using zero
    | succ j =>
      have := bit p j
      exact digit (iz (i := j) (by omega)) (by unfold Z; omega) (by unfold Z; omega)
  have gx (i : ℕ) (l : i ≤ N) : mid S (X p k i : ZMod p) := by
    cases i with
    | zero => simpa [X,Z] using gz k le_rfl
    | succ i =>
      have a := bit p i
      have b := bit p (i+k)
      apply digit (ix (i := i) (by omega)) <;> unfold X <;>
        rw [show i+1+k=i+k+1 by omega] <;> omega
  have gy (j : ℕ) (l : j < k) : mid S (Y p j : ZMod p) := by
    cases j with
    | zero => simpa [Y] using zero
    | succ j =>
      have := bit p j
      exact digit (iy (i := j) (by omega)) (by unfold Y; omega) (by unfold Y; omega)
  have gj (j : ℕ) (l : j ≤ N/k) : mid S (Y p (N%k+j*k) : ZMod p) := by
    cases j with
    | zero => simpa using gy (N%k) (Nat.mod_lt _ (by omega))
    | succ j =>
      let i := N%k+j*k
      have step : N%k+j.succ*k = i+k := by unfold i; rw [Nat.succ_mul, add_assoc]
      have hi : i+k ≤ N := by
        rw [← step]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right k l) _).trans_eq (Nat.mod_add_div' N k)
      have a := en.1.trans (mono p hi)
      have b := (mono p (Nat.zero_le i)).trans_eq (start p)
      have u := (mono p (show i+1 ≤ i+k by omega)).trans (le_refl _)
      have v := bit p i
      rw [step]
      exact replace (ij (j := j) (by omega)) (ix (i := i) (by omega))
        (by unfold X Y i; ring) (by change -Q p (i+k) ≠ -Q p i; omega)
        (by change -Q p (i+k) - -Q p i < p; omega)
        (by change -Q p i - -Q p (i+k) < p; omega)
  intro x hx
  change x ∈ S at hx
  rcases mem_union.mp hx with h|h
  · rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
          exact gx _ (Nat.le_of_lt_succ (mem_range.mp hi))
        obtain ⟨j, hj, rfl⟩ := mem_image.mp h
        exact gz _ (Nat.le_of_lt_succ (mem_range.mp hj))
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact gy _ (mem_range.mp hj)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact gj _ (Nat.le_of_lt_succ (mem_range.mp hj))
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  obtain ⟨l,u⟩ := mem_Icc.mp ha
  rcases l.eq_or_lt with e|lo
  · rw [← e]
    simpa [Nat.mod_add_div',mid,S] using gj (N/k) le_rfl
  rcases u.eq_or_lt with e|up
  · rw [e]; exact gx _ le_rfl
  exact inside lo up

end Binary

theorem product_upper : ProductUpper := by
  intro G _ _ h
  have prime := leastPrime G h
  obtain ⟨S, ne, bal, sz⟩ := Binary.short prime.two_le
  exact (balanced_le (G := G) prime (Nat.minFac_dvd _) ne bal).trans sz

end
end Green27.Groups
