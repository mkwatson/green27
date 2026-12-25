module
public import Sign.Extract
@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real Filter
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {G : Type*} [CommRing G] [DecidableEq G]
  {A W P C E : Finset G} {a : ℕ} {e c d u v x y z t : G}

variable {k l K n b q : ℕ}

/-- The coarse bound is used only once, after the shifts have been found. -/
def Threshold (M k : ℕ) : Prop :=
  ∀ (H : Type) [AddCommGroup H] [DecidableEq H] (n : ℕ) (V : Finset H),
    2^k ≤ n → V.card ≤ 2*n →
    V.card * log 3 - log (cube V 3).card ≤ 4*((n:ℝ)/2^k) → Sparse V (n/M) (n/2^k)

def budget (K : ℕ) := 1000*K*K

lemma parameters (hK : 2000000 ≤ K) (hk : budget K ≤ 2^k)
    (hl : 2*2^l ≤ K) (large : 8*2^k ≤ n) :
    let a := n / K
    let b := n / 2^k
    let q := n / budget K
    8 ≤ b ∧ b ≤ q ∧ 10*q ≤ a ∧ 2000000*a ≤ n ∧ 100*q*n ≤ a*a ∧
      a+1 ≤ n / 2^l ∧ l ≤ k := by
  intro a b q
  have pos : 0 < K := by omega
  have bb : 8 ≤ b := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^k)).mpr large
  have bq : b ≤ q := Nat.div_le_div_left hk (by unfold budget; positivity)
  have base : 10*K ≤ budget K := by
    unfold budget
    nlinarith
  have ka : K*a ≤ n := Nat.mul_div_le n K
  have qa : 10*q ≤ a := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ base).trans (Nat.mul_div_le n (budget K))
  have hi : n ≤ 2*K*a := by
    have one : a+1 ≤ 2*a := by omega
    have n' : n < K*(a+1) := Nat.lt_mul_div_succ n pos
    nlinarith only [n',Nat.mul_le_mul_left K one]
  have cost : 100*q*n ≤ a*a := by
    have qn : (1000*K*K)*q ≤ n := Nat.mul_div_le n (budget K)
    apply le_of_mul_le_mul_left _ (show 0<K*K by positivity)
    nlinarith only [Nat.mul_le_mul_right n qn,Nat.mul_le_mul hi hi,
      Nat.zero_le (K*K*(a*a))]
  refine ⟨bb,bq,qa,(Nat.mul_le_mul_right _ hK).trans ka,cost,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by positivity : 0<2^l)).mpr
    have hlower := Nat.mul_le_mul_right a hl
    have u := Nat.mul_le_mul_left (2^l) (show a+1 ≤ 2*a by omega)
    nlinarith only [hlower,u,ka]
  · by_contra! bad
    have := pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) bad
    omega

lemma robust (V : Finset G) (l : ℕ) (t : k ≥ l)
    (big : 2^k ≤ n) (bound : V.card ≤ 2*n)
    (loss : V.card * log 3 - log (cube V 3).card ≤ 4*((n:ℝ)/2^k)) :
    2^l ≤ n ∧ V.card ≤ 2*n ∧ V.card * log 3 - log (cube V 3).card ≤ 4*((n:ℝ)/2^l) := by
  refine ⟨(Nat.pow_le_pow_right (by decide) t).trans big,bound,loss.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg n)
    (by positivity) (pow_le_pow_right₀ (by norm_num) t)) (by norm_num)

lemma choose_frame {H : Type} [CommRing H] [DecidableEq H] {X F : Finset H}
    (ok : NoUniqueSums F) (hK : 2000000 ≤ K) (hk : budget K ≤ 2^k)
    (hl : 2*2^l ≤ K) (large : 8*2^k ≤ n)
    (fine : Threshold (budget K) k) (coarse : Threshold 64 l)
    (xl : n ≤ X.card + n/2^k) (xu : X.card ≤ n+n/2^k)
    (err : distance F (X+X) ≤ (n/2^k)*(n/2^k))
    (loss : X.card * log 3 - log (cube X 3).card ≤ (n/2^k : ℕ)) :
    ∃ W C E, Frame F W C E (n/K) ∧ W.card ≤ n+n/K := by
  let b := n/2^k
  obtain ⟨bs,bq,qa,an,cost,wide,kl⟩ := parameters hK hk hl large
  have sp (Y : Finset H) (sub : X ⊆ Y) (sz : Y.card ≤ X.card+b) :
      Sparse Y (n/budget K) 8 ∧ Sparse Y (n/64) (n/K+1) := by
    have lim : Y.card ≤ 2*n := by unfold b at sz; omega
    have y : (Y.card:ℝ) ≤ X.card + (b:ℝ) := by exact_mod_cast sz
    have lo := Green27.log_mono (cube_mono sub (by decide : 0 < 3))
    have b' : (b:ℝ) ≤ (n:ℝ) / 2^k := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self n (2^k)
    have l3 : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
    have h3 : 0 < log 3 := log_pos (by norm_num)
    have ls : Y.card * log 3 - log (cube Y 3).card ≤ 4*((n:ℝ)/2^k) := by
      change X.card * log 3 - log (cube X 3).card ≤ (b:ℝ) at loss
      nlinarith only [loss,lo,b',mul_le_mul_of_nonneg_right y h3.le,
        mul_le_mul_of_nonneg_left l3 (Nat.cast_nonneg (α := ℝ) b),Nat.cast_nonneg (α := ℝ) b]
    have bn : 2^k ≤ n := by omega
    obtain ⟨u,v,w⟩ := robust Y l kl bn lim ls
    exact ⟨(fine H n Y bn lim ls).shrink Subset.rfl le_rfl bs,
      (coarse H n Y u v w).shrink Subset.rfl le_rfl wide⟩
  obtain ⟨W,C,E,h,w⟩ := extract_frame ok xl xu err bs bq qa an cost sp
  exact ⟨W,C,E,h,by omega⟩

end
end Green27.Sign
