/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Jump

@[expose] public section

/-!
# Choosing the two paths on a cycle

`choose` finds a plan using at most the square root of the cycle length plus
a fourth-root error in the total number of path steps.
-/

namespace Green27.Second.Cycle

set_option Elab.async false
set_option maxHeartbeats 1500000

/-- Spacing, lengths and double-step counts of two paths ending at index `N`. -/
structure Plan (N : ℕ) where
  a : ℕ
  k : ℕ
  l : ℕ
  d : ℕ
  e : ℕ
  width : 5 ≤ a
  large : 2 * a + 1 < N
  count : k + l = a
  y : (k + d) * a + k = N
  w : (l + e) * a = N + l
  dpos : 1 ≤ d
  epos : 1 ≤ e
  dk : d ≤ k
  el : e ≤ l
  disjoint : d + e ≤ a

variable {N n : ℕ}

/-- At fixed a+u, the first product whose corrected value does not
exceed N brackets N on both sides. -/
lemma bracket (hn : 400 ≤ n) (low : n ^ 2 ≤ N) (high : N < (n + 1) ^ 2) :
    ∃ a u : ℕ, n ≤ a ∧ a ≤ n + 3 * Nat.sqrt n + 2 ∧ 5 * a ≤ 6 * n ∧ 4 * n ≤ 5 * u ∧
      2 * (u * a) + u ≤ 2 * N ∧ 2 * N + (u + 1) ≤ 2 * ((u + 1) * a) := by
  let m := Nat.sqrt n
  have lo : m ^ 2 ≤ n := Nat.sqrt_le' _
  have hi : n < (m + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have m20 : 20 ≤ m := Nat.le_sqrt.mpr hn
  have le : 5 * (3 * m + 2) ≤ n := by nlinarith
  let P (h : ℕ) := 2 * ((n + 4 - h) * (n + h)) + (n + 4 - h) ≤ 2 * N
  have top : P (3 * m + 2) := by
    unfold P
    have id : (n + 4 - (3 * m + 2)) + (3 * m + 2) = n + 4 := by omega
    have h := congrArg (· * (n + (3 * m + 2))) id
    nlinarith
  have ex : ∃ h, P h := ⟨_, top⟩
  let h := Nat.find ex
  have ok : P h := Nat.find_spec ex
  have upper : h ≤ 3 * m + 2 := Nat.find_min' ex top
  have pos : 0 < h := by
    by_contra! b
    rw [Nat.eq_zero_of_le_zero b] at ok
    unfold P at ok
    simp only [Nat.sub_zero, Nat.add_zero] at ok
    nlinarith
  let a := n + h
  let u := n + 4 - h
  have pr : ¬ P (h - 1) := Nat.find_min ex (by change h - 1 < h; omega)
  unfold P at pr
  rw [show n + 4 - (h - 1) = u + 1 by unfold u; omega,
      show n + (h - 1) = a - 1 by unfold a; omega] at pr
  have id : (u + 1) * (a - 1) + (u + 1) = (u + 1) * a := by
    rw [← Nat.mul_succ, show (a - 1).succ = a by unfold a; omega]
  exact ⟨a, u, by unfold a; omega, by change a ≤ n + 3 * m + 2; unfold a; omega,
    by unfold a; omega, by unfold u; omega, ok, by omega⟩

/-- A plan with a fourth-root error in the total number of path steps. -/
theorem choose (big : 400 ≤ Nat.sqrt N) :
    ∃ P : Plan N, P.a ≤ Nat.sqrt N + 3 * Nat.sqrt (Nat.sqrt N) + 2 := by
  let n := Nat.sqrt N
  have low : n ^ 2 ≤ N := Nat.sqrt_le' _
  have high : N < (n + 1) ^ 2 := Nat.lt_succ_sqrt' _
  obtain ⟨a, u, na, small, up, bot, y, w⟩ := bracket big low high
  rw [Nat.succ_mul u a] at w
  let k := N - u * a
  let l := a - k
  have h : 400 ≤ n := big
  have g : 3 * n ≤ N := by nlinarith
  have key : u * a + k = N := by unfold k; omega
  have yl : u ≤ 2 * k := by omega
  have sum : k + l = a := by unfold l; omega
  have wl : u + 1 ≤ 2 * l := by omega
  let d := u - k
  let e := u + 1 - l
  have kd : k + d = u := by unfold d; omega
  have je : l + e = u + 1 := by unfold e; omega
  exact ⟨⟨a, k, l, d, e, by omega, by omega, sum, by rw [kd, key], by rw [je, Nat.succ_mul]; omega,
    by omega, by omega, by omega, by omega, by omega⟩, small⟩

end Green27.Second.Cycle
