module

public import Beat.Order
public import Beat.Block

@[expose] public section

/-!
# Two columns of quotient differences

At row x the two positions are consecutive, except at row zero. The row
preceding a back position is G(x) in the front column. A step along the
cycle of rows then spans one, two or three consecutive front differences.
On a triple step all three slots are needed, so the middle difference
absorbs the rounding error.
-/

namespace Green27.Beat.Orbit

open HFold (quotient)
open Second Finset
open scoped Pointwise

set_option Elab.async false
set_option maxHeartbeats 1500000

variable {p m x j : ℕ} (O : Orbit m)

def size (m : ℕ) := 4*m + 2

def nxt (m i : ℕ) := if i = 2*m then 0 else i+1

lemma next_le (h : x ≤ 2*m) : nxt m x ≤ 2*m := by unfold nxt; split <;> omega

def front (p x : ℕ) := quotient p (2 * O.I x + 1)

def back (p x : ℕ) := quotient p (if O.I x = 0 then size m else 2 * O.I x)

def B (p x : ℕ) := O.back p x - O.back p (nxt m x)

def err (p x : ℕ) :=
  3 * O.B p x - (O.front p (O.G x) - O.front p (O.G (nxt m x)))

/-- The two possible triple steps over the same three front rows are
mutually exclusive. The bit gives the row whose step can use all three. -/
def assign (j : ℕ) := if O.t j = 0 then j else m+1+j

def adj (p i : ℕ) :=
  if i = 2*m then O.err p (2*m)
  else if i % 2 = 1 ∧ i < 2*m-1 then O.err p (O.assign (i/2))
  else (0 : ℤ)

def A (p x : ℕ) := O.front p x - O.front p (nxt m x) + O.adj p x

lemma back_step (p : ℕ) (hx : x ≤ 2*m) :
    0 ≤ O.front p (O.G x) - 3 * O.back p x ∧
    O.front p (O.G x) - 3 * O.back p x ≤ 2 := by
  have s : (if O.I x = 0 then size m else 2 * O.I x) = 2 * O.I (O.G x) + 1 + 1 := by
    rw [O.step x (by omega)]
    unfold size
    split <;> omega
  unfold back front
  rw [s]
  exact digit _ _

lemma error_bound (p : ℕ) (hx : x ≤ 2*m) : -2 ≤ O.err p x ∧ O.err p x ≤ 2 := by
  have u := O.back_step p hx
  have v := O.back_step p (next_le hx)
  unfold err B
  omega

lemma adjust (p i : ℕ) : -2 ≤ O.adj p i ∧ O.adj p i ≤ 2 := by
  unfold adj
  split
  · exact O.error_bound p le_rfl
  split
  · rename_i h
    apply O.error_bound
    unfold assign
    split <;> omega
  omega

lemma even_adj (p : ℕ) (hj : j < m) : O.adj p (2*j) = 0 := by
  unfold adj
  split_ifs <;> omega

lemma odd_adj (p : ℕ) (hj : j+1 < m) : O.adj p (2*j+1) = O.err p (O.assign j) := by
  rw [adj, ite_eq_right (by omega), ite_eq_left (by omega), show (2*j+1)/2 = j by omega]

lemma penult (p : ℕ) (hm : 4 ≤ m) : O.adj p (2*m-1) = 0 := by
  unfold adj
  split_ifs <;> omega

/-- The only long steps start at 2j for a change of bit, or at the
penultimate row. The other steps use at most two edges. -/
theorem cases_step (hm : 4 ≤ m) (hx : x ≤ 2*m) :
    O.G (nxt m x) = nxt m (O.G x) ∨
    O.G (nxt m x) = nxt m (nxt m (O.G x)) ∨
    (∃ j, j+1 < m ∧ x = O.assign j ∧ O.G x = 2*j ∧ O.G (nxt m x) = 2*j+3) ∨
    (x = 2*m ∧ O.G x = 2*m-1 ∧ O.G (nxt m x) = 1) := by
  by_cases lt : x < m
  · have h := O.tle x
    have k := O.tle (x+1)
    have u := O.left x lt.le
    have v : O.G (nxt m x) = 2*(x+1) + O.t (x+1) := by
      rw [nxt, ite_eq_right (by omega), O.left _ lt]
    rcases (show x + 1 ≤ m from lt).eq_or_lt with e | lt'
    · have b : O.t x = 0 := by rw [show x = m-1 by omega, O.tpenult]
      have c : O.t (x+1) = 0 := by rw [show x+1 = m by omega, O.tlast]
      right; left
      unfold nxt at *
      split_ifs at * <;> omega
    by_cases long : O.t x = 0 ∧ O.t (x+1) = 1
    · exact .inr (.inr (.inl ⟨x, lt', by rw [assign, ite_eq_left long.1], by omega, by omega⟩))
    have f : O.G (nxt m x) = nxt m (O.G x) ∨ O.G (nxt m x) = nxt m (nxt m (O.G x)) := by
      unfold nxt at *
      split_ifs at * <;> omega
    exact f.imp_right Or.inl
  by_cases eq : x = m
  · subst x
    left
    rw [nxt, ite_eq_right (by omega), O.left _ le_rfl, O.tlast, add_zero,
      nxt, ite_eq_left rfl]
    simpa only [Nat.add_zero, Nat.mul_zero, zero_add, O.tzero, Nat.sub_self] using
      O.right 0 (by omega)
  by_cases e : x = 2*m
  · right; right; right
    subst x
    have h := O.right (m-1) (by omega)
    rw [show m+1+(m-1) = 2*m by omega, O.tpenult] at h
    refine ⟨rfl, by omega, ?_⟩
    rw [nxt, ite_eq_left rfl, O.left _ (by omega), O.tzero]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ x by omega)
  have jh : j+1 < m := by omega
  have h := O.tle j
  have k := O.tle (j+1)
  have u := O.right j (by omega)
  have v : O.G (nxt m (m+1+j)) = 2*(j+1)+1 - O.t (j+1) := by
    rw [nxt, ite_eq_right (by omega), Nat.add_assoc (m+1) j 1, O.right _ jh]
  by_cases long : O.t j = 1 ∧ O.t (j+1) = 0
  · exact .inr (.inr (.inl ⟨j, jh, by rw [assign, ite_eq_right (by omega)], by omega, by omega⟩))
  have f : O.G (nxt m (m+1+j)) = nxt m (O.G (m+1+j)) ∨
      O.G (nxt m (m+1+j)) = nxt m (nxt m (O.G (m+1+j))) := by
    unfold nxt at *
    split_ifs at * <;> omega
  exact f.imp_right Or.inl

lemma triple (p : ℕ) (hj : j+1 < m) (eq : x = O.assign j)
    (g : O.G x = 2*j) (k : O.G (nxt m x) = 2*j+3) :
    3 * O.B p x = O.A p (2*j) + O.A p (2*j+1) + O.A p (2*j+2) := by
  have c := O.even_adj p (show j+1 < m from hj)
  rw [show 2 * (j+1) = 2*j+2 by omega] at c
  have f : O.adj p (2*j+1) = O.err p x := (O.odd_adj p hj).trans (by rw [eq])
  have a : nxt m (2*j) = 2*j+1 := by rw [nxt, ite_eq_right (by omega)]
  have b : nxt m (2*j+1) = 2*j+2 := by rw [nxt, ite_eq_right (by omega)]
  have d : nxt m (2*j+2) = 2*j+3 := by rw [nxt, ite_eq_right (by omega)]
  unfold A
  rw [a, b, d, c, O.even_adj p (by omega), f, err, g, k]
  omega

lemma wrap (p : ℕ) (hm : 4 ≤ m) (g : O.G (2*m) = 2*m-1) (k : O.G (nxt m (2*m)) = 1) :
    3 * O.B p (2*m) = O.A p (2*m-1) + O.A p (2*m) + O.A p 0 := by
  have a : nxt m (2*m-1) = 2*m := by unfold nxt; split <;> omega
  have b : nxt m (2*m) = 0 := by rw [nxt, ite_eq_left rfl]
  have d : nxt m 0 = 1 := by rw [nxt, ite_eq_right (by omega)]
  have c : O.adj p 0 = 0 := O.even_adj p (show 0 < m by omega)
  have f : O.adj p (2*m) = O.err p (2*m) := by rw [adj, ite_eq_left rfl]
  unfold A
  rw [a, b, d, O.penult p hm, c, f, err, g, k]
  omega

end Green27.Beat.Orbit
