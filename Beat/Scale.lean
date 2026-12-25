module

public import Beat.Block

@[expose] public section

/-!
# Covering any number of ternary places

The ratio of successive block lengths is at most three from width three
onwards. Use at most two blocks of each width, with at most twenty single
steps at the beginning. The two final quotients close the five small digits.
-/

namespace Green27.Beat

open HFold (quotient)
open Second Finset
open scoped Pointwise

set_option Elab.async false
set_option maxHeartbeats 1000000

variable {p a b n : ℕ} {S : Finset (ZMod p)}

lemma start (p : ℕ) : Reach (tiny p) 0 := by
  have z : ((0 : ℤ) : ZMod p) ∈ tiny p := small (by decide) (by decide)
  exact ⟨⟨Subset.rfl, by simpa [quotient] using z, by simpa [quotient] using z⟩,
    fun _ hx => .inl hx⟩

lemma step (R : Reach S b) : ∃ U : Finset (ZMod p), Reach U (b+1) ∧ U.card ≤ S.card + 2 := by
  let L : Finset (ZMod p) := {(Q p b 1 : ZMod p), ((-Q p b 1 : ℤ) : ZMod p)}
  have s : S ⊆ S ∪ L := subset_union_left
  refine ⟨S ∪ L, ⟨⟨R.digits.trans s, mem_union_right _ (mem_insert_self _ _),
    mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))⟩, ?_⟩,
    (card_union_le _ _).trans (Nat.add_le_add_left card_le_two _)⟩
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (R.ready _ h).mono s
  simp only [L, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · exact (up R.digits (i := 0) (b := b) R.top).mono s
  · exact (down R.digits (i := 0) (b := b) R.bot).mono s

lemma singles (p n : ℕ) : ∃ S : Finset (ZMod p), Reach S n ∧ S.card ≤ 5 + 2*n := by
  induction n with
  | zero =>
    exact ⟨_, start p, card_image_le.trans (by rw [Int.card_Icc]; decide)⟩
  | succ i ih =>
    obtain ⟨S, h, c⟩ := ih
    obtain ⟨U, r, d⟩ := step h
    exact ⟨_, r, by omega⟩

lemma ratio (ha : 3 ≤ a) : span (a+1) ≤ 3 * span a := by
  have h : 8 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have e : span a + a = a * 2 ^ a := by
    rw [span, ← Nat.mul_succ, show Nat.succ (2^a-1) = 2^a by omega]
  have f : span (a+1) + (a+1) = (a+1) * (2^a*2) := by
    rw [span, ← Nat.mul_succ, pow_succ, show Nat.succ (2^a*2-1) = 2^a*2 by omega]
  nlinarith only [e, f, ha, h]

def Cost (p n k : ℕ) := ∃ S : Finset (ZMod p), Reach S n ∧ S.card ≤ n + k

lemma pay (c : Cost p n b) (ha : 3 ≤ a) : Cost p (n + span a) (b + 8*a) := by
  obtain ⟨S, h, v⟩ := c
  refine ⟨_, extend h ha, (card_union_le _ _).trans ?_⟩
  have := block_size p n a
  omega

/-- The block overhead is at most quadratic in the largest width. -/
theorem cover (p : ℕ) (ha : 3 ≤ a) (hn : n < span a) : Cost p n (8 * a^2) := by
  induction a, ha using Nat.le_induction generalizing n with
  | base =>
    obtain ⟨S, r, c⟩ := singles p n
    have e : span 3 = 21 := by decide
    exact ⟨S, r, by omega⟩
  | succ a ha ih =>
    have h := ratio ha
    have diff : 8 * (a+1)^2 = 8 * a^2 + 16*a + 8 := by ring
    by_cases lo : n < span a
    · obtain ⟨S, r, c⟩ := ih lo
      exact ⟨S, r, by omega⟩
    by_cases m : n < 2 * span a
    · have one := pay (ih (n := n - span a) (by omega)) ha
      rw [Nat.sub_add_cancel (show span a ≤ n by omega)] at one
      obtain ⟨S, r, c⟩ := one
      exact ⟨S, r, by omega⟩
    have two := pay (pay (ih (n := n - 2 * span a) (by omega)) ha) ha
    rw [show n - 2 * span a + span a + span a = n by omega] at two
    obtain ⟨S, r, c⟩ := two
    exact ⟨S, r, by omega⟩

lemma end_range (hn : Nat.log 3 p = n+1) (hp : 1 < p) :
    3 ≤ quotient p n ∧ quotient p n ≤ 8 := by
  have low : 3 * 3^n ≤ p := by
    simpa only [hn, pow_succ, mul_comm] using Nat.pow_log_le_self 3 (by omega : p ≠ 0)
  have high : p < 9 * 3^n := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
    rw [hn, show (n+1).succ = n+2 by omega, pow_add, mul_comm] at h
    exact h
  have l := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^n)).mpr low
  have u := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^n)).mpr high
  unfold quotient
  omega

lemma replace (x u v w : ℤ) (hu : (u : ZMod p) ∈ S) (hv : (v : ZMod p) ∈ S)
    (hw : (w : ZMod p) ∈ S) (ne : (u : ZMod p) ≠ x) (eq : 3*x = u+v+w) :
    Good S (x : ZMod p) := by
  have e : x+x+x = u+v+w := by omega
  exact ⟨u, hu, v, hv, w, hw, by exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) e,
    fun h => ne h.1⟩

lemma finish (R : Reach S n) (hn : Nat.log 3 p = n+1) (hp : 3 < p) :
    IsTernaryBalanced S := by
  have : Fact (1 < p) := ⟨by omega⟩
  have ⟨l, u⟩ := end_range hn (by omega)
  have tiny' (z : ℤ) (a : -2 ≤ z) (b : z ≤ 2) : (z : ZMod p) ∈ S := R.digits (small a b)
  intro x hx
  rcases R.ready _ hx with h | h
  · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    obtain ⟨lo, hi⟩ := mem_Icc.mp hz
    let v := (6 - quotient p n) / 2
    have ev : -1 ≤ v ∧ v ≤ 1 := by unfold v; omega
    by_cases left : z = -2
    · subst z
      exact replace (-2) (-v) (-quotient p n) (-6+v+quotient p n)
        (tiny' _ (by omega) (by omega)) R.bot
        (tiny' _ (by unfold v; omega) (by unfold v; omega))
        (HFold.cast_ne (by omega) (by omega) (by omega)) (by omega)
    by_cases right : z = 2
    · subst z
      exact replace 2 v (quotient p n) (6-v-quotient p n)
        (tiny' _ (by omega) (by omega)) R.top
        (tiny' _ (by unfold v; omega) (by unfold v; omega))
        (HFold.cast_ne (by omega) (by omega) (by omega)) (by omega)
    exact replace z (z+1) (z-1) z (tiny' _ (by omega) (by omega))
      (tiny' _ (by omega) (by omega)) (tiny' _ lo hi)
      (HFold.cast_ne (by omega) (by omega) (by omega)) (by omega)
  exact h

def width (p : ℕ) := Nat.log 2 (Nat.log 3 p) + 3

lemma fits (p : ℕ) : Nat.log 3 p < span (width p) := by
  let k := Nat.log 2 (Nat.log 3 p)
  have small : Nat.log 3 p < 2 ^ (k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have gap : 2 ^ (k+1) < 2 ^ (width p) :=
    pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (show k+1 < k+3 by omega)
  have f : 2 ^ (width p) - 1 ≤ span (width p) :=
    Nat.le_mul_of_pos_left _ (by unfold width; omega)
  omega

/-- For every modulus greater than three there is a balanced seed with
quadratic logarithmic overhead in the digit count. -/
theorem seed_bound (hp : 3 < p) :
    ∃ S : Finset (ZMod p), 2 ≤ S.card ∧ IsTernaryBalanced S ∧
      S.card + 1 ≤ Nat.log 3 p + 8 * (width p)^2 := by
  have : Fact (1 < p) := ⟨by omega⟩
  have large : 1 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) (by simpa using hp.le)
  let n := Nat.log 3 p - 1
  have hn : Nat.log 3 p = n+1 := by unfold n; omega
  obtain ⟨S, r, c⟩ := cover p (a := width p) (by unfold width; omega)
    (n := n) (by have := fits p; omega)
  have two : 2 ≤ S.card := one_lt_card.mpr
    ⟨((0 : ℤ) : ZMod p), r.digits (small (by decide) (by decide)),
      ((1 : ℤ) : ZMod p), r.digits (small (by decide) (by decide)), by simp⟩
  exact ⟨S, two, finish r hn hp, by omega⟩

end Green27.Beat
