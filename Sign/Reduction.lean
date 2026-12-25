module
public import Sign.Density
public import Sign.Precision
@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real Filter
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {p k l K : ℕ} {δ ε : ℝ}

/-- All but one letter have a ternary rule after adjoining a single root.
There is at most one point outside the square. Only uniquely represented
omissions are charged in this statement. -/
def Model (A : Finset (ZMod p)) (ε : ℝ) (S : Finset (ZMod p)) (t : ZMod p) : Prop :=
  2 ≤ S.card ∧ S.card ≤ Nat.log 3 p + Nat.log 3 p / 2^144 ∧ Root S ∧
    (translate A t \ (S+S)).card ≤ 1 ∧
    ((omitted S (translate A t)).card : ℝ) ≤ ε*T p ∧
    T p+1 ≤ S.card ∧
    (∃ Q, S ⊆ Q ∧ Second.IsTernaryBalanced Q ∧ Q.card ≤ S.card+3) ∧
    (Second.IsTernaryBalanced S ∨ S.card*p ≤ 2*3^(S.card+3)) ∧
    T p^2/2 + T p/2 + ((S.card:ℝ)-T p)*(T p-ε*T p) ≤ (A.card:ℝ)+ε*T p

lemma model_finite (hp : p.Prime) (pp : 3 < p) (he : 0 < ε)
    (hK : 2000000 ≤ K) (high : 2^144 ≤ K) (ke : 240000 ≤ ε*K)
    (hk : budget K ≤ 2^k) (hl : 2*2^l ≤ K) (large : 8*2^k ≤ Nat.log 3 p)
    (fine : Threshold (budget K) k) (coarse : Threshold 64 l)
    (hd : 0 < δ) (acc : 100000*δ*(2:ℝ)^k*2^k ≤ 1)
    {A X : Finset (ZMod p)} (ok : NoUniqueSums A) {t : ZMod p}
    (xl : (1 - 520 * δ) * T p ≤ X.card) (xu : (X.card : ℝ) ≤ (1 + 3 * δ) * T p)
    (err : (distance A (Lift.square X t) : ℝ) ≤ 2080 * δ * T p ^ 2)
    (loss : (1 - 527 * δ) * log p ≤ log (cube X 3).card) :
    ∃ S t, Model A ε S t := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,e,d⟩ := precision hp rfl large hd acc xl xu err loss
  obtain ⟨W,C,E,H,sz⟩ := choose_frame (move_ok ok t) hK hk hl large fine coarse x y e d
  have lo : 2 ≤ W.card := by
    have := H.ne
    have := H.big
    have := card_le_card H.sub
    omega
  have hi := Nat.div_le_div_left (a := Nat.log 3 p) high (by positivity)
  have q := (H.residual (triple_inj pp)).1
  rw [H.err] at q
  obtain ⟨long,extra,dich⟩ := H.length pp
  let a := Nat.log 3 p / K
  have cost : (omitted W (translate A t)).card ≤ 1322*a :=
    (H.omitted_le (triple_inj pp)).trans (by have h : 10 ≤ a := H.ne; omega)
  have u : (K:ℝ)*a ≤ T p :=
    le_trans (by exact_mod_cast Nat.mul_div_le (Nat.log 3 p) K) (Beat.log_le p)
  have z : ((omitted W (translate A t)).card:ℝ) ≤ 1322*(a:ℝ) := by exact_mod_cast cost
  have r : 240000*(a:ℝ) ≤ ε*T p := (mul_le_mul_of_nonneg_right ke (Nat.cast_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left u he.le)
  have m : 1322*(a:ℝ) ≤ ε*T p := by linarith only [r, Nat.cast_nonneg (α := ℝ) a]
  refine ⟨W,t,lo,sz.trans (Nat.add_le_add_left hi _),H.root pp,q,z.trans m,long,extra,dich,?_⟩
  have f := H.credit pp
  have s : ((A.image fun x => x-t).card:ℝ) ≤ A.card := Nat.cast_le.mpr card_image_le
  apply le_trans _ (f.trans (add_le_add s m))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left r _) (by linarith only [long]))

/-- A fixed relative window suffices for any prescribed linear error in
the count of unique omissions. -/
theorem reduction (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in Fidelity.primesAtTop, ∀ A : Finset (ZMod p),
      2 ≤ A.card → NoUniqueSums A → (A.card:ℝ) ≤ (1/2+δ)*T p^2 → ∃ S t, Model A ε S t := by
  obtain ⟨l,_,_,coarse⟩ := sparse_param 64 (by decide)
  obtain ⟨M,m⟩ := exists_nat_gt (240000/ε)
  let K := M+2000000+2^144+2*2^l
  have hi : 2^144 ≤ K := by unfold K; omega
  have hK : 2000000 ≤ K := by unfold K; omega
  have hl : 2*2^l ≤ K := by unfold K; omega
  have ke : 240000 ≤ ε*K := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (m.le.trans (Nat.cast_le.mpr (show M ≤ K by unfold K; omega)))
  have nn : budget K ≠ 0 := by
    have : 0 < K := by omega
    unfold budget
    positivity
  obtain ⟨k,_,mk,fine⟩ := sparse_param (budget K) nn
  have hk : budget K ≤ 2^k := mk.trans (Nat.lt_two_pow_self).le
  let δ := (1:ℝ)/(100000*2^k*2^k)
  have hd : 0 < δ := by unfold δ; positivity
  have acc : 100000*δ*(2:ℝ)^k*2^k = 1 := by unfold δ; field_simp
  have u : δ ≤ 1/1000 := by
    have l : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have s := le_mul_of_one_le_right (show 0 ≤ 100000*δ by positivity) l
    have t := le_mul_of_one_le_right (show 0 ≤ 100000*δ*2^k by positivity) l
    linarith only [s,t,acc]
  refine ⟨δ,hd,?_⟩
  have inv := digit_inverse δ hd u
  rw [Fidelity.primesAtTop, eventually_inf_principal] at inv ⊢
  filter_upwards [inv,eventually_ge_atTop 4,eventually_ge_atTop (3^(8*2^k))]
    with p i pp big hp
  intro A sz ok cap
  obtain ⟨X,t,x,y,e,d⟩ := i hp A sz ((Fidelity.same_pairs A).mpr ok) cap
  exact model_finite hp pp he hK hi ke hk hl (Nat.le_log_of_pow_le (by decide) big)
    fine coarse hd acc.le ok x y e d

theorem Model.lower {A S : Finset (ZMod p)} {t : ZMod p} (h : Model A ε S t)
    (hp : p.Prime) (big : 2^144 ≤ Nat.log 3 p) :
    (1/2-ε)*T p ≤ (A.card:ℝ) - T p^2/2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨two,sz,root,_,om,_⟩ := h
  have a := root.lower two big sz (translate A t)
  have l : ((translate A t).card:ℝ) ≤ A.card := Nat.cast_le.mpr card_image_le
  linarith only [a,l,om]

theorem Model.strong {A S : Finset (ZMod p)} {t : ZMod p} (h : Model A ε S t)
    (u : ε ≤ 1) :
    (3/2-2*ε)*T p ≤ (A.card:ℝ) - T p^2/2 := by
  obtain ⟨_,_,_,_,_,long,_,_,low⟩ := h
  have tp : 0 ≤ T p := (Nat.cast_nonneg _).trans (Beat.log_le p)
  have k : 0 ≤ T p-ε*T p := sub_nonneg.mpr (mul_le_of_le_one_left tp u)
  have f : (1:ℝ) ≤ (S.card:ℝ)-T p := by linarith
  nlinarith only [low,mul_le_mul_of_nonneg_right f k]

end
end Green27.Sign
