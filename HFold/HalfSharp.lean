/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Bound
public import SpotProgram.ColorFinish

@[expose] public section

/-! The ternary upper bound obtained from the one-class construction. -/
namespace Green27.Half
open Finset Real HFold
open scoped Pointwise

/-- Li's construction, specialized to one class in the supplied upper bound. -/
theorem square_upper (p : ℕ) (hp : 81 ≤ p) :
    ∃ C : Finset (ZMod p), C.Nonempty ∧ NoUniqueSums (C+C) ∧
      ((C+C).card:ℝ) ≤ (1/2)*(log p/log 3)^2 + 1002*(log p/log 3)*√(log p/log 3) := by
  have hl : 4 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) (show 3^4 ≤ p by omega)
  let N := Nat.log 3 p-2
  have hn : Nat.log 3 p = N+2 := by unfold N; omega
  let k := Nat.sqrt N + 1
  have hpos : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
  have hk : 2 ≤ k := by unfold k; omega
  let C := part p N k 1 0
  have he : bigA p N k 1 = C+C := by
    ext x
    simp [bigA, C]
  have hc := bigA_card_ge (show 0 < 1 by decide) hn (by omega) hk
  have hw := bigA_noUniqueSumsH (show 0 < 1 by decide) hn (by omega) hk
  have hb := bigA_card 1 hn (by omega) hk
  rw [he] at hc hw hb
  have hne : C.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (C+C).card)
    obtain ⟨a, ha, _⟩ := mem_add.mp hx
    exact ⟨a, ha⟩
  refine ⟨C, hne, (noUniqueSumsH_two_iff _).mp hw, ?_⟩
  let T := log p / log 3
  have ht : (Nat.log 3 p : ℝ) ≤ T := by
    simpa only [Nat.cast_ofNat, logb, T] using Real.natLog_le_logb p 3
  have hT : 4 ≤ T := le_trans (by exact_mod_cast hl) ht
  have hN : (N:ℝ) ≤ T := le_trans (by exact_mod_cast (show N ≤ Nat.log 3 p by omega)) ht
  have hq : N/k ≤ Nat.sqrt N := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < k by omega)).mpr (Nat.lt_succ_sqrt N)
    omega
  have hroot : (Nat.sqrt N : ℝ) ≤ √T :=
    le_sqrt_of_sq_le (le_trans (by exact_mod_cast Nat.sqrt_le' N) hN)
  let M := k+(N/k+1)+53+(N/1+1)
  have hM : (M:ℝ) ≤ T + 2*√T + 56 := by
    have eq : M ≤ N + 2*Nat.sqrt N + 56 := by
      have hke : k = Nat.sqrt N + 1 := rfl
      unfold M
      rw [Nat.div_one]
      omega
    have e := Nat.cast_le (α := ℝ) |>.mpr eq
    push_cast at e
    linarith
  have low : 2*((C+C).card:ℝ) ≤ (M:ℝ)*(M+1) := by
    rw [one_mul] at hb
    exact_mod_cast hb
  have hi := mul_le_mul hM (add_le_add_left hM 1) (by positivity)
      (by linarith only [hT, sqrt_nonneg T])
  have h1 : 2 ≤ √T := le_sqrt_of_sq_le (by linarith only [hT])
  have h2 := sq_sqrt (show 0 ≤ T by linarith only [hT])
  have h3 : 2*√T ≤ T := by nlinarith only [h1, h2]
  have h4 : 2*T ≤ T*√T := by nlinarith only [h1, hT]
  change _ ≤ 1/2*T^2+1002*T*√T
  linarith only [low, hi, h1, h2, h3, h4, hT]

end Green27.Half
