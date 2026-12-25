module
public import Sign.Reduction
import all Beat.Savings

@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real Filter
open scoped Classical Pointwise Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

variable {p n k : ℕ} {ε : ℝ}

/-- The least size of a nontrivial weakly ternary-balanced alphabet. -/
def seedMin (p : ℕ) := sInf {n : ℕ | ∃ S : Finset (ZMod p), S.card = n ∧
    2 ≤ S.card ∧ Second.IsTernaryBalanced S}

def excess (p : ℕ) : ℝ := (seedMin p : ℝ) - T p

lemma seed_le {S : Finset (ZMod p)} (two : 2 ≤ S.card) (bal : Second.IsTernaryBalanced S) :
    seedMin p ≤ S.card := Nat.sInf_le ⟨_,rfl,two,bal⟩

lemma optimal (hp : p.Prime) (big : 20 ≤ Nat.log 3 p) :
    ∃ S : Finset (ZMod p), S.card = seedMin p ∧ 2 ≤ S.card ∧ Second.IsTernaryBalanced S ∧
      S.card+1 ≤ Nat.log 3 p+24+2*Nat.log 2 (Nat.log 3 p) := by
  obtain ⟨S,t,b,k⟩ := Orbit.short_seed hp.one_lt big
  have r := seed_le t b
  have m : ∃ Q : Finset (ZMod p), Q.card = seedMin p ∧ 2 ≤ Q.card ∧ Second.IsTernaryBalanced Q :=
    Nat.sInf_mem (show {n : ℕ | ∃ Q : Finset (ZMod p), Q.card = n ∧
      2 ≤ Q.card ∧ Second.IsTernaryBalanced Q}.Nonempty from ⟨_,_,rfl,t,b⟩)
  obtain ⟨Q,e,f,g⟩ := m
  exact ⟨Q,e,f,g,by omega⟩

def poly (k : ℕ) := 4*k+114
def loss (k : ℕ) := 240000*(poly k)*Savings.q (poly k) k 4

lemma loss_bounds (h : 10 ≤ k) :
    (2*k+24)^2 ≤ loss k ∧ loss k ≤ (1000000*k)^7 := by
  have b : poly k + 1 ≤ 1000000*k := by unfold poly; omega
  have m : 240000 ≤ 1000000*k := by omega
  have z : 1 ≤ (1000000*k)^4 := Nat.one_le_pow _ _ (by omega)
  unfold loss Savings.q
  constructor
  · have t := Nat.mul_le_mul_left (poly k+1) z
    have u := Nat.mul_le_mul (show 2*k+24 ≤ 240000*poly k by unfold poly; omega)
      (show 2*k+24 ≤ (poly k+1)*(1000000*k)^4 by unfold poly at *; omega)
    simpa only [sq] using u
  rw [show 7=2+(1+4) by rfl,pow_add,pow_add,pow_one,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul m (by omega)) (Nat.mul_le_mul_right _ b)

lemma cheap (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (loss k:ℝ) ≤ ε*2^k := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 7
    (show (1:ℝ)<2 by norm_num)).const_mul ((1000000:ℝ)^7)
  filter_upwards [eventually_ge_atTop 10,lim.eventually (gt_mem_nhds
    (show (1000000:ℝ)^7*0 < ε by simpa))] with j h g
  change (1000000:ℝ)^7*((j:ℝ)^7/2^j) < ε at g
  rw [← mul_div_assoc, ← mul_pow, div_lt_iff₀ (by positivity)] at g
  exact le_trans (by exact_mod_cast (loss_bounds h).2) g.le

lemma upper_by_seed (hp : p.Prime) (big : 20 ≤ Nat.log 3 p)
    (ke : k=Nat.log 2 (Nat.log 3 p)) (hk : 10 ≤ k) :
    1 ≤ excess p ∧ Fidelity.m p - T p^2/2 ≤ (excess p+1/2)*T p + loss k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S,e,t,b,u⟩ := optimal hp big
  have a := seed_long t b
  rw [← ke] at u
  have l : (S.card : ℝ)+1 ≤ (Nat.log 3 p:ℝ)+24+2*k := by exact_mod_cast u
  have z := Beat.log_le p
  have m : natMin p ≤ (S+S).card :=
    Nat.sInf_le ⟨_,rfl,t.trans card_le_card_add_self,
      b.add_self (by have := Nat.log_le_self 3 p; omega)⟩
  have d : 2*(natMin p:ℝ) ≤ (S.card:ℝ)*(S.card+1) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 m).trans (Lift.triangular S)
  have r : (2*(k:ℝ)+24)^2 ≤ loss k := by exact_mod_cast (loss_bounds hk).1
  have g : (S.card:ℝ)-T p+1 ≤ 2*k+24 := by linarith
  have q := pow_le_pow_left₀ (by linarith only [a]) g 2
  rw [Fidelity.same_minimum hp (by have := Nat.log_le_self 3 p; omega)]
  unfold excess
  rw [← e]
  exact ⟨by linarith,by nlinarith only [a,r,q,d,Nat.cast_nonneg (α := ℝ) (loss k)]⟩

lemma lower_by_seed (hp : p.Prime) (big : 20 ≤ Nat.log 3 p)
    (ke : k=Nat.log 2 (Nat.log 3 p)) (hk : 10 ≤ k) (eh : ε ≤ 1/2)
    {A S : Finset (ZMod p)} {t : ZMod p} (m : Fidelity.m p = (A.card:ℝ))
    (h : Model A ε S t) :
    (excess p-5/2-ε)*T p ≤ Fidelity.m p - T p^2/2 + loss k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨two,_,root,_,om,long,⟨Q,sub,bal,sz⟩,_,rough⟩ := h
  have tp : 0 < T p := lt_of_lt_of_le (by exact_mod_cast (show 0 < Nat.log 3 p by omega))
    (Beat.log_le p)
  have upper := Beat.logarithmic hp big
  rw [m,← ke] at upper
  have lim : (S.card:ℝ)-T p ≤ 4*k+112 := by
    apply le_of_mul_le_mul_right _ tp
    have e := mul_le_mul_of_nonneg_right eh tp.le
    have z : T p/2 ≤ T p-ε*T p := by linarith only [e]
    nlinarith only [upper,rough,e,mul_le_mul_of_nonneg_left z (show 0 ≤ (S.card:ℝ)-T p by
      linarith only [long])]
  have len : S.card ≤ Nat.log 3 p + poly k := by
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold poly; push_cast
    linarith only [lim,(log_sandwich hp).2]
  obtain ⟨u,full⟩ := root.full two
  have eq : (translate S u).card = S.card :=
    card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
  have lev : Nat.log 3 p < 2^(k+1) := by rw [ke]; exact Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨X,_,small,loc⟩ := Savings.full_sparse (a := poly k) full hk (by rw [eq]; exact len)
    (lev.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  let B := translate (translate A t) (u+u)
  have g := credit (k := X.card) full
    (fun x hx => card_le_card (Savings.collisions x hx loc)) B
  rw [eq] at g
  have bc : (B.card:ℝ) ≤ A.card := Nat.cast_le.mpr (card_image_le.trans card_image_le)
  have f : ((missing (translate S u) B).card:ℝ) ≤ ε*T p :=
    (Nat.cast_le.mpr (pullback S (translate A t) u)).trans om
  have err : ((S.card:ℝ)-T p)*(240000*X.card) ≤ loss k := by
    have l : (S.card:ℝ)-T p ≤ poly k := by unfold poly; push_cast; linarith
    have v : (X.card:ℝ) ≤ Savings.q (poly k) k 4 := by exact_mod_cast (show
      X.card ≤ Savings.q (poly k) k 4 by omega)
    rw [loss]
    push_cast
    rw [mul_left_comm, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left l (by norm_num)) v (by positivity) (by positivity)
  have le : (seedMin p : ℝ) ≤ S.card+3 := by
    exact_mod_cast (seed_le (two.trans (card_le_card sub)) bal).trans sz
  rw [m,excess]
  nlinarith only [g,err,bc,f,mul_le_mul_of_nonneg_right le tp.le]

/-- For an unbalanced alphabet, the rotor bound pays for all three
extra letters with an arbitrarily small fraction of its excess. -/
lemma Model.relative {A S : Finset (ZMod p)} {t : ZMod p}
    (h : Model A ε S t) (hp : p.Prime) (he : 0 < ε) (small : ε ≤ 1/4)
    (cost : 3 ≤ ε*n) (big : 2*3^(n+3) ≤ Nat.log 3 p) :
    (1-4*ε)*(excess p+1/2)*T p ≤ (A.card:ℝ) - T p^2/2 := by
  obtain ⟨two,_,_,_,_,l,⟨Q,sub,bal,sz⟩,dich,rough⟩ := h
  have one : 1 ≤ (S.card:ℝ)-T p := by linarith only [l]
  have diff : excess p ≤ ((S.card:ℝ)-T p) + ε*(S.card-T p) := by
    unfold excess
    rcases dich with q|c
    · have k : (seedMin p:ℝ) ≤ S.card := by exact_mod_cast seed_le two q
      nlinarith only [k,mul_le_mul_of_nonneg_left one he.le,he]
    have b : 2*3^(n+3) ≤ S.card := by
      apply big.trans
      exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [l,Beat.log_le p])
    have z := price_length hp b c
    have le : (seedMin p:ℝ) ≤ S.card+3 := by
      exact_mod_cast (seed_le (two.trans (card_le_card sub)) bal).trans sz
    nlinarith only [le,cost,mul_le_mul_of_nonneg_left z he.le]
  have g : (1-4*ε)*(excess p+1/2) ≤ ((S.card:ℝ)-T p)*(1-ε)+1/2-ε := by
    have k := mul_le_mul_of_nonneg_left diff (show 0 ≤ 1-4*ε by linarith)
    have b := mul_le_mul_of_nonneg_left one he.le
    have h0 := mul_le_mul_of_nonneg_left one (sq_nonneg ε)
    linarith only [k,b,h0,he,sq_nonneg ε]
  have tp : 0 ≤ T p := (Nat.cast_nonneg _).trans (Beat.log_le p)
  linarith only [rough,mul_le_mul_of_nonneg_right g tp]

end
end Green27.Sign
