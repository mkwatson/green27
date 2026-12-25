/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Price
public import HFold.Fidelity
public import Staircase.BitCover

@[expose] public section

/-! A lower-bound reduction against the official pair predicate. The input
contains a square cover and isolated test letters, with no substitutions,
distinguished side of the cut or numerical digit hypothesis. -/
namespace Green27.Referee
open Finset Half Cover Slots Tableaux Real
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I N T W S U R : Finset G} {m e r t k d : ℕ} {rad : G → ℕ}

def Far (V Y B : Finset G) (L d : ℕ) :=
  ∀ x ∈ Y, ∀ a ∈ V, x ≠ a → ∀ j : ℕ, 0 < j → j ≤ 6^d →
    ¬ Cost B (2*(6^d*7^d*L)) (j • (x-a))

def chargeWays (v b u L d k j w q : ℕ) :=
  let len := (k+k)*10^j
  let total := len+6*v+len
  let roots := (2*v+d*(u+2))/d
  let pins := j*(2048*w)+q
  Mixed.ways roots total * Mixed.ways b (total*7^d*L) *
    Mixed.ways b (len*L) * Mixed.ways pins len

def totalPrice (A V Y B : Finset G) (m r t d k j w q : ℕ) :=
  price A V Y m t +
  log (chargeWays V.card B.card (overhead V Y m t + Y.card*threshold m/(t+1))
    (outer r) d k j w q)

lemma ways_mono {a b s t : ℕ} (hab : a ≤ b) (hst : s ≤ t) :
    Mixed.ways a s ≤ Mixed.ways b t := by
  unfold Mixed.ways
  apply (Nat.choose_le_choose s (show 2*a+1+s ≤ 2*b+1+s by omega)).trans
  conv_lhs => rw [← Nat.choose_symm_add]
  conv_rhs => rw [← Nat.choose_symm_add]
  exact Nat.choose_le_choose _ (by omega)

lemma ways_pos (v n : ℕ) : 0 < Mixed.ways v n := Nat.choose_pos (by omega)

lemma Assignment.data (F : Assignment A V Y B W R rad r)
    (far : Far V Y B r d) (hd : 0 < d)
    {j w q : ℕ} (hk : 0 < k) (hw : 0 < w) (size : V.card ≤ w^2)
    (contract : 9^j*V.card ≤ 16^j*q) :
    (Mixed.Data.mk V W R B rad d r k j w q).Valid A := by
  refine ⟨?_, F.zero, F.root, F.lo, F.hi, hd, ?_, ?_, hk, hw, size, contract⟩
  · intro x hx
    obtain ⟨a, ha, h⟩ := F.cover _ hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp ha
    exact mem_add.mpr ⟨_, hv, _, add_mem_add (Color.mem_signed hu) h, by abel⟩
  · intro x hx
    obtain ⟨y, hy, ne, f⟩ := F.rules _ hx
    exact ⟨y, ne, hy, f⟩
  exact fun _ hx _ ha => far _ (F.good hx) _ (F.sub ha)

lemma Assignment.log_bound (F : Assignment A V Y B W R rad r)
    (d k j w q u : ℕ) (cr : R.card ≤ u) (p : ℝ) (hp : log (∏ x ∈ W, rad x : ℕ) ≤ p) :
    log (Mixed.Data.mk V W R B rad d r k j w q).bound ≤
      p + log (chargeWays V.card B.card u r d k j w q) := by
  have s := card_le_card F.sub
  let Z := ∏ x ∈ W, rad x
  have zp : 0 < Z := prod_pos (fun x _ => F.lo x)
  have mult : (Mixed.Data.mk V W R B rad d r k j w q).bound ≤
      Z * chargeWays V.card B.card u r d k j w q := by
    simp only [Mixed.Data.bound, Mixed.Data.length, Mixed.Data.roots,
        Mixed.Data.total, Mixed.Data.pins,
      chargeWays, Z, ← mul_assoc]
    refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul le_rfl (ways_mono (Nat.div_le_div_right ?_) ?_))
      (ways_mono le_rfl ?_)) le_rfl) le_rfl
    · exact Nat.add_le_add (Nat.mul_le_mul_left _ s)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right cr _))
    · omega
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have wp : 0 < chargeWays V.card B.card u r d k j w q := by
    unfold chargeWays
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (ways_pos _ _) (ways_pos _ _))
      (ways_pos _ _)) (ways_pos _ _)
  have bp : 0 < (Mixed.Data.mk V W R B rad d r k j w q).bound :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos zp (ways_pos _ _)) (ways_pos _ _))
      (ways_pos _ _)) (ways_pos _ _)
  apply (log_le_log (Nat.cast_pos.mpr bp) (Nat.cast_le.mpr mult)).trans
  rw [Nat.cast_mul, log_mul (Nat.cast_pos.mpr zp).ne' (Nat.cast_pos.mpr wp).ne']
  exact add_le_add hp le_rfl

theorem Tests.certificate (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (row : Rows A (V+V) P e r) (cv : Covers A (V+V) P e)
    (ne : Y.Nonempty) (deg : ∀ a ∈ Y, loss m < (neighbors A P Y e a).card)
    (far : Far V Y B (outer r) d) (hd : 0 < d)
    {j w q : ℕ} (hk : 0 < k) (hw : 0 < w) (size : V.card ≤ w^2)
    (contract : 9^j*V.card ≤ 16^j*q) (t : ℕ) :
    ∃ C : Mixed.Data G, C.Valid A ∧ C.k = k ∧
      log C.bound ≤ totalPrice A V Y B m r t d k j w q := by
  have ff (a) (ha : a ∈ Y) (b) (hb : b ∈ Y) (ne : a ≠ b) :
      ¬Cost B (outer r) (2 • (a-b)) := by
    have p : 2 ≤ 6^d := le_trans (by decide : 2 ≤ (6:ℕ)^1) (Nat.pow_le_pow_right (by decide) hd)
    exact fun f => far _ ha _ (H.good hb) ne _ (by decide) p (f.up Subset.rfl (by
      have h : 0 < (6:ℕ)^d*7^d := by positivity
      have := Nat.le_mul_of_pos_left (outer r) h
      omega))
  obtain ⟨W, R, rad, F, cr, p⟩ := H.allocate ex row cv ne deg ff t
  exact ⟨_, F.data far hd hk hw size contract, rfl, F.log_bound _ _ _ _ _ _ cr _ p⟩

end
end Green27.Referee

namespace Green27.Referee
open Finset Half Cover Slots Tableaux Real Filter Asymptotics
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

lemma zmod_minFac {p : ℕ} (hp : p.Prime) : (Nat.card (ZMod p)).minFac = p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_zmod, hp.minFac_eq]

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]

/-- A finite sufficient condition on a cover. All the quantities in the
numerical tests are specified before choosing any substitution or radix. -/
structure Profile (p : ℕ) (A : Finset G) (ε : ℝ) where
  V : Finset G
  Y : Finset G
  P : Finset G
  D : Finset G
  Q : Finset G
  B : Finset G
  e : ℕ
  r : ℕ
  m : ℕ
  t : ℕ
  d : ℕ
  k : ℕ
  j : ℕ
  w : ℕ
  q : ℕ
  cover : Covers A (V+V) P e
  tests : Tests A V Y P D Q B e r m
  nonempty : Y.Nonempty
  degree : ∀ a ∈ Y, loss m < (neighbors A P Y e a).card
  separation : Far V Y B (outer r) d
  enough : Net.reach A.card * e ≤ r
  tiny : (((1+A.card)*e) • signed P).card < p
  small : ((k+k) • ((2*A.card+1) • (e • signed P))).card < Relative.lower p k
  depth : 0 < d
  order : 0 < k
  width : 0 < w
  size : V.card ≤ w^2
  contract : 9^j*V.card ≤ 16^j*q
  binomial : totalPrice A V Y B m r t d k j w q < log ((k+k).choose k)
  limit : totalPrice A V Y B m r t d k j w q ≤ (1+ε)*√(2*(A.card:ℝ))*log 3

variable {p : ℕ} {A : Finset G} {ε : ℝ}

theorem Profile.certify (H : Profile p A ε) (hp : (Nat.card G).minFac = p) (nus : NoUniqueSums A) :
    ∃ C : Mixed.Data G, C.Valid A ∧ C.Efficient ε A.card := by
  have rows' := rows nus H.cover H.order H.enough (by
    rw [hp]
    exact H.small)
  have ex := exchanges hp nus H.cover H.tiny
  obtain ⟨C, c, hk, price⟩ := H.tests.certificate ex rows' H.cover H.nonempty H.degree
    H.separation H.depth H.order H.width H.size H.contract H.t
  refine ⟨C, c, ?_, price.trans H.limit⟩
  rw [hk]
  by_contra! bad
  have pos : 0 < (H.k+H.k).choose H.k := Nat.choose_pos (by omega)
  exact (price.trans_lt H.binomial).not_ge (log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr bad))

theorem Profile.lower (H : Profile p A ε) (hp : (Nat.card G).minFac = p) (positive : 0 < ε)
    (size : 2 ≤ A.card) (ok : HasNoUniqueRepresentation A) :
    (1/2-ε)*(log p/log 3)^2 ≤ (A.card:ℝ) := by
  have nus := (Fidelity.same_pairs A).mp ok
  obtain ⟨C, v, h⟩ := H.certify hp nus
  exact Mixed.Data.lower hp (card_pos.mp (by omega)) nus C v positive h

end
end Green27.Referee
