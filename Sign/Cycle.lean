module
public import Beat
@[expose] public section
namespace Green27.Sign
open Beat Finset Referee Real Filter
open scoped Pointwise Classical
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1300000

variable {p n : ℕ}

/-- A short orbit of multiplication by -3 is already balanced. -/
theorem cycle_bound (hp : p.Prime) (large : 3 < p) (hn : 0 < n)
    (per : (-3 : ZMod p)^n = 1) :
    2 * (Fidelity.m p) ≤ (n:ℝ)*(n+1) := by
  have : Fact p.Prime := ⟨hp⟩
  let r : ZMod p := -3
  let S := (range n).image (fun j => r^j)
  have one : (1 : ZMod p) ∈ S :=
    mem_image.mpr ⟨0,mem_range.mpr hn,pow_zero r⟩
  have step (x) (hx : x ∈ S) : r*x ∈ S := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← pow_succ']
    rcases (Nat.succ_le_of_lt (mem_range.mp hi)).eq_or_lt with h|h
    · rw [show i+1=n from h,show r^n=1 from per]; exact one
    exact mem_image.mpr ⟨_,mem_range.mpr h,rfl⟩
  have diff : r ≠ 1 := by
    intro eq
    have z : (4 : ZMod p) = 0 := by unfold r at eq; linear_combination -eq
    have d := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using z)
    have lt : 4 < p := by
      have : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
      omega
    exact Nat.not_dvd_of_pos_of_lt (by decide) lt d
  have two : 2 ≤ S.card := one_lt_card.mpr
    ⟨r,by simpa using step 1 one,1,one,diff⟩
  have nz : r ≠ 0 := by
    intro h
    apply zero_ne_one (α := ZMod p)
    change r^n = 1 at per
    rwa [h,zero_pow hn.ne'] at per
  have bal : Second.IsTernaryBalanced S := by
    intro x hx
    refine ⟨_,step x hx,_,step x hx,_,step _ (step x hx),?_,?_⟩
    · unfold r; ring
    intro h
    have x0 : x ≠ 0 := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact pow_ne_zero _ nz
    exact diff (mul_right_cancel₀ x0 (h.1.trans (one_mul _).symm))
  have m : natMin p ≤ (S+S).card :=
    Nat.sInf_le ⟨_,rfl,two.trans card_le_card_add_self,bal.add_self large⟩
  have k : S.card ≤ n := card_image_le.trans (card_range _).le
  rw [Fidelity.same_minimum hp large.le]
  exact_mod_cast ((Nat.mul_le_mul_left 2 m).trans (Lift.triangular S)).trans
    (Nat.mul_le_mul k (Nat.add_le_add_right k 1))

/-- Exponents of prime repunits in base -3. This definition needs no
assertion about the infinitude of these primes. -/
def Repunit (p : ℕ) : Prop := ∃ n : ℕ, Odd n ∧ 4*p = 3^n+1

lemma repunit_le (hp : p.Prime) (large : 3 < p) (h : Repunit p) :
    2*Fidelity.m p ≤ (T p + log 4/log 3)*(T p + log 4/log 3 + 1) := by
  obtain ⟨n,odd,eq⟩ := h
  have e : (0 : ZMod p) = (3 : ZMod p)^n+1 := by
    have k := congrArg (fun x : ℕ => (x : ZMod p)) eq
    simpa using k
  have per : (-3 : ZMod p)^n = 1 := by
    rw [odd.neg_pow]
    linear_combination e
  have k := cycle_bound hp large odd.pos per
  have pos : 0 < log 3 := log_pos (by norm_num)
  have le : (n:ℝ) ≤ T p + log 4/log 3 := by
    have pn : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    have f : (3:ℝ)^n ≤ p*4 := by
      exact_mod_cast (by omega : 3^n ≤ p*4)
    have b := log_le_log (by positivity) f
    rw [log_pow,log_mul pn.ne' (by norm_num)] at b
    rwa [T,← add_div,le_div_iff₀ pos]
  apply k.trans
  exact mul_le_mul le (add_le_add_left le _) (by positivity) ((Nat.cast_nonneg _).trans le)

theorem cycle_linear (hp : p.Prime) (h : Repunit p) (large : 6 ≤ T p) :
    Fidelity.m p - T p^2/2 ≤ 3*T p := by
  have l : 3 < p := by
    by_contra! b
    have k := log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr b : (p:ℝ) ≤ ↑(3:ℕ))
    norm_num at k
    have t : T p ≤ 1 := (div_le_one (log_pos (by norm_num : (1:ℝ)<3))).mpr k
    linarith
  have pos : 0 < log 3 := log_pos (by norm_num)
  have z : 0 ≤ log 4 / log 3 := div_nonneg (log_nonneg (by norm_num)) pos.le
  have u : log 4 / log 3 ≤ 2 := by
    rw [div_le_iff₀ pos]
    have k := log_le_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ) ≤ 3^2)
    rw [log_pow] at k
    norm_num at k
    exact k
  have b := repunit_le hp l h
  nlinarith only [b,large,mul_le_mul_of_nonneg_left u (show 0 ≤ T p by linarith),
    pow_le_pow_left₀ z u 2,u]

end
end Green27.Sign
