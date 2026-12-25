/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Separate

@[expose] public section

/-! Pure numerical conditions for the finite reduction. No field elements,
subsets, representation counts or assignment data occur in the conditions. -/
namespace Green27.Referee
open Finset Half Slots Tableaux Cover Real
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

/-- Compression contradicts a cover with z free letters, w signed letters
and u marks at radius e. The compression parameters may depend on z, w. -/
def Exclude (p k u e z w : ℕ) :=
  ∃ j a q : ℕ, 0 < a ∧ z ≤ a^2 ∧ 9^j*z ≤ 16^j*q ∧
    let len := (k+k)*10^j
    Mixed.ways w len * Mixed.ways u (len*e) * Mixed.ways (j*(2048*a)+q) len <
      Relative.lower p k

def expense (n v y u m L t h k j w q : ℕ) : ℝ :=
  let root := width m + (v-y) + (loss m+t)
  let edges := 2*n + y*width m +
    (y*(misses m+threshold m) + y*(misses m+threshold m)) + 2*(y*threshold m)
  (√(edges:ℝ)+(root:ℝ))*log 3 +
    log (chargeWays v u (root + y*threshold m/(t+1)) L h k j w q)

structure Parameters where
  c : ℕ
  d : ℕ
  q : ℕ
  k : ℕ
  j : ℕ
  h : ℕ
  t : ℕ
  seed : ℕ
  cap : ℕ
  singles : ℕ
  small : ℕ
  save : ℕ
  rounds : ℕ
  room : ℕ → ℕ → ℕ → Prop

namespace Parameters
variable (C : Parameters)
def m := 5*C.d^5
def bad := 2*C.save+3
def weakLimit := C.save+C.singles
def thin := C.cap*densityFloor C.m C.weakLimit + C.bad*C.cap
def jointCost := 10*(C.q*(4*C.c))
def singleCost := 5*(C.q*(4*C.c))
def testCost := 80*(C.q*C.c)
def rowOK (a v : ℕ) := a*v^4*C.d^5 < 4^C.q

/-- A move uses one unit of the reserve for marks and radius. -/
inductive Move (C : Parameters) (n u e : ℕ) : ℕ → ℕ → Prop
  | singles {v r} : v ≤ u+C.j*C.singleCost → r+1 ≤ rate n^C.j*(e+e+1) → Move C n u e v r
  | pack {v r} : v ≤ u+C.j*C.jointCost → r+1 ≤ rate n^C.j*(e+e+1) → Move C n u e v r
  | pair {v r w} : v ≤ u+C.j*C.jointCost → r+1 ≤ rate n^C.j*(e+e+1) →
      w ≤ v+C.jointCost → Move C n u e w (outer (level n r))
  | tests {v} : v ≤ u+C.testCost → Move C n u e v (outer (level n e))
  | divide {v w} : v ≤ u+C.testCost → w ≤ (6^C.h+1)*v →
      Move C n u e w (e+2*(2*reserve (level n e) C.h))

structure Fits (p n : ℕ) (ε : ℝ) : Prop where
  large : 2^4096 ≤ n
  order : 0 < C.k
  blocks : 0 < C.c
  positive : 0 < C.d
  depth : 0 < C.h
  denom : 6^C.h < p
  seedSize : ∀ a : ℕ, a^2 ≤ 16*n*(Catch.bits n)^200 → a+1 ≤ C.seed
  initial : ∀ u : ℕ, (u*(Catch.bits n)^5)^2 ≤ 600008^2*n →
    C.room 0 u (2^(6*(Catch.bits n)^4))
  advance : ∀ i u e v r : ℕ, i < 2*C.rounds+4 → C.room i u e →
    C.Move n u e v r → C.room (i+1) v r
  tiny : ∀ i u e : ℕ, C.room i u e → Mixed.ways u ((1+n)*e) < p
  safe : ∀ i u e : ℕ, C.room i u e →
    Mixed.ways u ((C.k+C.k)*((2*n+1)*e)) < Relative.lower p C.k
  under : C.cap ≤ C.seed
  slots : C.seed+C.seed ≤ C.c*C.d
  pair4 : C.rowOK (n*C.seed) C.seed
  pair2 : C.rowOK n C.seed
  single : C.rowOK C.seed (C.seed+C.seed)
  graph4 : C.rowOK ((n+C.cap*C.cap)*C.cap) C.cap
  graph2 : C.rowOK (n+C.cap*C.cap) C.cap
  graph1 : C.rowOK (C.cap+(n+C.cap*C.cap)) (C.cap+C.cap)
  many : 7^C.j*n ≤ 8^C.j*C.small
  few : 7^C.j*n ≤ 8^C.j*C.singles
  absorb : 2*freeCount C.m ≤ C.singles
  select : ∀ v x : ℕ, v ≤ C.seed → C.small < x → x ≤ n →
    n*(v*misses C.m+v*misses C.m)^6 * (2*(Nat.log 2 (16*x)+1))^6 < x^6
  compress : ∀ i u e z : ℕ, C.room i u e → z ≤ C.small → Exclude p C.k u e z 0
  product : ∀ i u e z w x : ℕ, C.room i u e → z ≤ C.seed+C.singles → w ≤ z →
    x ≤ n → w*z ≤ 13*19*(16*x)+C.seed*C.singles →
    x ≤ C.thin ∨ C.cap < z → Exclude p C.k u e z w
  steps : C.cap ≤ C.rounds*(C.save+1)
  account : ∀ i u e v y a : ℕ, C.room i u e → v ≤ C.cap → y ≤ v →
    v-y ≤ C.bad+C.weakLimit → a ≤ u+C.testCost →
    ∃ j w q : ℕ, 0 < w ∧ v ≤ w^2 ∧ 9^j*v ≤ 16^j*q ∧
      let val := expense n v y a C.m (outer (level n e)) C.t C.h C.k j w q
      val < log ((C.k+C.k).choose C.k) ∧ val ≤ (1+ε)*√(2*(n:ℝ))*log 3
end Parameters

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
variable {p : ℕ} {A V W P : Finset G} {e k : ℕ}

lemma Exclude.false_of_cover (h : Exclude p k P.card e V.card W.card)
    (pr : (Nat.card G).minFac = p) (ne : A.Nonempty) (nus : NoUniqueSums A) (hk : 0 < k)
    (cv : A ⊆ V + (signed W + (e • signed P))) : False := by
  obtain ⟨j, a, q, ha, hv, t, s⟩ := h
  have z : 0 ∈ signed W + (e • signed P) := by
    simpa using add_mem_add (Color.signed_zero W) (Cost.zero P e)
  have sym : -(signed W + (e • signed P)) = signed W + (e • signed P) := by
    rw [neg_add, ← neg_nsmul, Color.symm, Color.symm]
  obtain ⟨D, cD, lo⟩ := Relative.compress ne nus hk ha z sym cv hv t
  rw [pr, nsmul_add, nsmul_add, ← mul_nsmul, mul_comm e] at lo
  apply s.not_ge
  exact lo.trans (card_add_le.trans (Nat.mul_le_mul (card_add_le.trans (Nat.mul_le_mul
    (Mixed.ways_bound W le_rfl _) (Mixed.ways_bound P le_rfl _))) (Mixed.ways_bound D cD _)))

omit [Finite G] in
lemma four_card (V : Finset G) : (4 • V).card ≤ V.card^4 := by
  have h (j : ℕ) : (j • V).card ≤ V.card^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [succ_nsmul, pow_succ]
      exact card_add_le.trans (Nat.mul_le_mul_right _ ih)
  exact h 4

omit [Finite G] in
lemma Parameters.card {C : Parameters} {U J : Finset G} {n v : ℕ}
    (s : C.rowOK n v) (hu : U.card ≤ n) (hj : J.card ≤ v) :
    (U - 4 • J).card*C.d^5 < 4^C.q :=
  (Nat.mul_le_mul_right _ (card_sub_le.trans (Nat.mul_le_mul hu
    ((four_card _).trans (Nat.pow_le_pow_left hj _))))).trans_lt s

end
end Green27.Referee
