module

public import Second.Seed

@[expose] public section

/-!
# Doubling the stride

A block of width a has 2^a - 1 rows. The columns are the residue classes
modulo a. A jump stays in its column, so two jumps have twice the stride.
The next column has that same doubled stride, even across the seam.
-/

namespace Green27.Beat

set_option Elab.async false
set_option maxHeartbeats 1200000

def span (a : ℕ) := a * (2 ^ a - 1)

def stride (a i : ℕ) := a * 2 ^ (i % a)

/-- Representatives are 1 through span a, inclusive. -/
def jump (a i : ℕ) :=
  if i + stride a i ≤ span a then i + stride a i else i + stride a i - span a

variable {a i t : ℕ}

lemma long (ha : 3 ≤ a) : 7 * a ≤ span a := by
  have h : 8 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  rw [span, mul_comm 7]
  exact Nat.mul_le_mul_left _ (by omega)

lemma step_bound (ha : 3 ≤ a) (i : ℕ) : stride a i ≤ span a := by
  exact Nat.mul_le_mul_left a (Nat.le_pred_of_lt (pow_lt_pow_right₀
    (show 1 < (2 : ℕ) by decide) (Nat.mod_lt i (by omega : 0 < a))))

lemma bounds (ha : 3 ≤ a) (hi : 1 ≤ i) (he : i ≤ span a) :
    1 ≤ jump a i ∧ jump a i ≤ span a := by
  have := step_bound ha i
  unfold jump
  split <;> omega

lemma same (_ha : 3 ≤ a) (i : ℕ) : jump a i % a = i % a := by
  have s : (i + stride a i) % a = i % a := by
    rw [stride, Nat.add_mul_mod_self_left]
  rw [jump]
  split
  · exact s
  · rename_i h
    have e := Nat.sub_add_cancel (show span a ≤ i + stride a i by omega)
    rw [← e] at s
    exact (Nat.add_mul_mod_self_left _ a (2 ^ a - 1)).symm.trans s

lemma twice (ha : 3 ≤ a) (i : ℕ) :
    stride a (i+1) = 2 * stride a i ∨
    stride a (i+1) + span a = 2 * stride a i := by
  have h := Nat.mod_lt i (by omega : 0 < a)
  have e : (i + 1) % a = (i % a + 1) % a := by rw [Nat.mod_add_mod]
  unfold stride
  rw [e]
  by_cases top : i % a + 1 = a
  · right
    have pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    rw [top, Nat.mod_self, pow_zero, span, Nat.mul_sub, mul_one]
    have h' := Nat.mul_le_mul_left a pos
    rw [mul_one] at h'
    have eq : a * 2 ^ a = 2 * (a * 2 ^ (i % a)) := by
      calc
        a * 2 ^ a = a * 2 ^ (i % a + 1) := by rw [top]
        _ = _ := by rw [pow_succ]; ring
    omega
  left
  rw [Nat.mod_eq_of_lt (show i % a + 1 < a by omega), pow_succ]
  ring

/-- Away from the two wrap cases the shifted edge splits into two edges. -/
lemma double_jump (ha : 3 ≤ a) (hi : 1 ≤ i) (he : i < span a)
    (hj : 1 < jump a (i+1)) : jump a (jump a i) + 1 = jump a (i+1) := by
  have g : stride a (jump a i) = stride a i := by rw [stride, same ha, stride]
  have b := bounds ha hi he.le
  have c := bounds ha b.1 b.2
  have d := bounds ha (show 1 ≤ i + 1 by omega) he
  have h := twice ha i
  have reduce (x : ℕ) : jump a x = x + stride a x ∨
      jump a x + span a = x + stride a x := by unfold jump; split <;> omega
  have u := reduce i
  have v := reduce (jump a i)
  have w := reduce (i+1)
  omega

lemma first (ha : 3 ≤ a) : jump a 1 = 2 * a + 1 := by
  have h := long ha
  rw [jump, stride, Nat.mod_eq_of_lt (show 1 < a by omega), pow_one, mul_comm a 2]
  split <;> omega

lemma last (ha : 3 ≤ a) (hi : 1 ≤ i) (h : jump a i = 1) :
    i = span a - 2 * a + 1 := by
  have g := same ha i
  rw [h, Nat.mod_eq_of_lt (show 1 < a by omega)] at g
  rw [jump, stride, ← g, pow_one] at h
  split at h <;> omega

/-- A single jump sends the bottom of the short positive run back to the top. -/
lemma turn (ha : 3 ≤ a) {j : ℕ} (hj : j + 3*a = span a + 2) :
    jump a j = a + 2 := by
  have m : j % a = 2 := by
    have e : j + 3 * a = 2 + a * (2 ^ a - 1) := by rw [hj, span, add_comm]
    have f := congrArg (· % a) e
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show 2 < a by omega)] at f
    exact f
  rw [jump, stride, m, show 2 ^ 2 = 4 by rfl]
  split <;> omega

/-- Indices of the negative letters. -/
def rail (a t : ℕ) := (2 ^ t - 2) * a + t

lemma rail_start (a : ℕ) : rail a 1 = 1 := by simp [rail]

lemma rail_end (ha : 3 ≤ a) : rail a a = span a := by
  have h : 8 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  rw [rail, span, mul_comm a, ← Nat.succ_mul, show Nat.succ (2 ^ a - 2) = 2 ^ a - 1 by omega]

lemma rail_bound (ha : 3 ≤ a) (ht : 1 ≤ t) (le : t ≤ a) :
    1 ≤ rail a t ∧ rail a t ≤ span a := by
  have h := Nat.mul_le_mul_right a (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) le) 2)
  rw [← rail_end ha]
  unfold rail
  omega

lemma rail_step (ha : 3 ≤ a) (ht : 1 ≤ t) (lt : t < a) :
    jump a (rail a t) + 1 = rail a (t+1) := by
  have b := (rail_bound ha (by omega : 1 ≤ t + 1) lt).2
  have m : rail a t % a = t := by
    rw [rail, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
  have e : rail a t + stride a (rail a t) + 1 = rail a (t+1) := by
    have h : 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    rw [stride, m, rail, rail, pow_succ, show 2 ^ t * 2 - 2 = 2 ^ t - 2 + 2 ^ t by omega,
      Nat.add_mul]
    ring
  rw [jump, ite_eq_left (by omega)]
  exact e

end Green27.Beat
