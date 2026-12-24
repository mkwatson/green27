/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Entropy

@[expose] public section

namespace Green27.Referee.Dyadic
open Finset Slots Real Filter
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
variable {a b i t x y r s p n l z w u e : ℕ}

def len (l t : ℕ) := (order t+order t)*10^count l

lemma length (h : 1 ≤ l) (t : ℕ) : U (len l t) (200*t+4500*l) :=
  (((ub (200*t+205)).add (ub (200*t+205))).mul ((show U 10 4 by decide).pow (1000*l))).weaken

lemma contract (_lt : l ≤ t) (hz : U z (200*t+200*l)) :
    9^count l*z ≤ 16^count l * part t l := by
  have s : z ≤ B (500*l)*part t l := by unfold part; rw [← ba]; exact hz.weaken
  have le : 9^count l*B (500*l) ≤ 16^count l := by
    rw [count, show 1000*l=2*(500*l) by omega, pow_mul 9 2, pow_mul 16 2, B, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have g := Nat.mul_le_mul_left (9^count l) s
  rw [← mul_assoc] at g
  exact g.trans (Nat.mul_le_mul_right _ le)

lemma Scale.pins (H : Scale a t n p) (al : a ≤ l) (lt : l ≤ t) :
    U (Mixed.ways (count l*(2048*widthPin t)+part t l) (len l t)) (fee l t) := by
  have lp := H.ap.trans_le al
  have tl := H.t0
  have small : count l*(2048*widthPin t) ≤ part t l :=
    ((H.lin (x := 1000*l) (by omega)).mul ((show U 2048 11 by decide).mul (ub (195*t)))).weaken
  exact ways_short lp lt (by omega) ((length lp t).weaken)

lemma Scale.exclude (H : Scale a t n p) (g : room a t i u e)
    (al : a ≤ l) (lt : l ≤ t) (wsmall : w ≤ part t l)
    (hz : U z (200*t+200*l)) (zs : z ≤ size t) :
    Exclude p (order t) u e z w := by
  have lp := H.ap.trans_le al
  obtain ⟨hi, mark, rad⟩ := g
  change U (e+1) (expn a t i) at rad
  have tl := H.tiny i
  have L := length lp t
  have h := ways_short (x := w) lp lt (by omega) (L.weaken (by omega : 200*t+4500*l ≤ 200*t+5000*l))
  have c := H.marks_light (by omega : i ≤ 2*rounds a+5) mark
    (L.mul (rad.pre (Nat.le_succ _)) |>.weaken)
  refine ⟨count l, widthPin t, part t l, bp _, ?_, contract lt hz, ?_⟩
  · unfold widthPin
    rw [sq, ← ba]
    exact (show U z (390*t) from zs).weaken
  have b := (h.mul c).mul (H.pins al lt)
  have f : part t a ≤ fee a t := Nat.le_mul_of_pos_left _ (by have := H.ap; omega)
  have cheap := H.cheap (le_refl a) H.at'
  have fl := fee_mono H.ap al lt
  exact b.le.trans_lt ((bl (by omega : fee l t+part t a+fee l t < unit t)).trans H.lower_bound)

lemma Scale.compress (H : Scale a t n p) (g : room a t i u e) (zs : z ≤ size t) :
    Exclude p (order t) u e z 0 :=
  H.exclude g H.at' le_rfl (Nat.zero_le _) ((show U z (390*t) from zs).weaken) zs

lemma Scale.imbalance (H : Scale a t n p) (wz : w ≤ z)
    (xn : x ≤ n) (prod : w*z ≤ 13*19*(16*x)+seed t*singles t)
    (alt : x ≤ (plan a t).thin ∨ Dyadic.cap a t < z) :
    w ≤ part t a ∧ U (w*z) (400*t+420) := by
  have h := H.tall
  have k := H.accuracy
  have num := show U (13*19) 8 by decide
  have m := (ub (201*t)).mul (ub (160*t))
  have nx := ((ub _).pre H.hi.le).pre xn
  have g : U (w*z) (400*t+420) :=
    ((num.mul ((show U 16 4 by decide).mul nx)).add m).pre prod |>.weaken
  refine ⟨?_, g⟩
  rcases alt with alt|alt
  · have f := ((num.mul ((show U 16 4 by decide).mul (H.density.pre alt))).add m).pre prod
    exact U.square ((Nat.pow_two w).le.trans ((Nat.mul_le_mul_left w wz).trans f.le)) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (bp (200*t+4*a))
  have j := Nat.mul_le_mul_left w alt.le
  unfold part
  rw [← ba]
  exact (g.pre j).weaken

lemma Scale.product (H : Scale a t n p) (g : room a t i u e)
    (zs : z ≤ seed t+singles t) (wz : w ≤ z)
    (xn : x ≤ n) (prod : w*z ≤ 13*19*(16*x)+seed t*singles t)
    (alt : x ≤ (plan a t).thin ∨ Dyadic.cap a t < z) :
    Exclude p (order t) u e z w := by
  have tt := H.t0
  have k := H.accuracy
  have zbound : U z (202*t) := (((ub (201*t)).add (ub (160*t))).pre zs).weaken
  have ⟨small, pair⟩ := H.imbalance wz xn prod alt
  let L := (Finset.range (t+1)).filter fun l => w ≤ part t l
  have am : a ∈ L := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr H.at'), small⟩
  have ne : L.Nonempty := ⟨_, am⟩
  let l := L.max' ne
  have al : a ≤ l := le_max' _ _ am
  have lm : l ∈ L := max'_mem _ _
  have lt : l ≤ t := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp lm).1)
  apply H.exclude g al lt (mem_filter.mp lm).2 _ zbound.weaken
  by_cases eq : l=t
  · exact zbound.weaken
  have bigger : part t (l+1) ≤ w := le_of_not_ge fun h => by
    have lm' : l+1 ∈ L := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
    have bad : l+1 ≤ l := le_max' _ _ lm'
    omega
  apply Nat.le_of_mul_le_mul_left _ (bp (200*t-(l+1)))
  rw [← ba]
  exact (pair.pre (Nat.mul_le_mul_right z bigger)).weaken

end
end Green27.Referee.Dyadic
