/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Occupied
public import HFold.Mixed

@[expose] public section

/-! If twice a letter is identified with a good letter of the other
alphabet, a substitution for that letter expands to one of twice the
length. The changed entry survives by separation. -/
namespace Green27.Mixed
open Finset Half Slots
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {V W P : Finset G} {r k : ℕ} {w l : G}

theorem expand_double (pos : 0 < k) (cv : Covers V (W+W) P r)
    (eq : Cost P r (w+w-l)) (iso : Isolated V P (r+r) l)
    (rule : ∃ y ∈ V, y ≠ l ∧ Arrow V P k r l y) :
    ∃ a ∈ W, a ≠ w ∧ Arrow W P (2*k) ((k+1+k)*r) w a := by
  obtain ⟨y, hy, ne, v, hv, e⟩ := rule
  obtain ⟨z, hz, f⟩ := cv y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
  have pair : ∃ a ∈ W, ∃ b ∈ W, a ≠ w ∧ Cost P r (y-(a+b)) := by
    by_cases an : a=w
    · subst a
      have bn : b ≠ w := by
        rintro rfl
        apply ne
        symm
        apply iso _ hy
        convert eq.rev.minus f using 1
        abel
      exact ⟨_, hb, _, ha, bn, by rwa [add_comm b w]⟩
    exact ⟨_, ha, _, hb, an, f⟩
  obtain ⟨i, hi, j, hj, ni, ei⟩ := pair
  obtain ⟨u, hu, eu⟩ := project cv hv
  rw [← two_nsmul, ← mul_nsmul] at hu
  have rest : j+u ∈ (2*k-1) • W := by
    rw [add_comm, show 2*k-1=2*(k-1)+1 by omega, succ_nsmul]
    exact add_mem_add hu hj
  have ec : Cost P (k*r) (k • (w+w-l)) := by
    unfold Cost
    rw [mul_comm, mul_nsmul]
    exact nsmul_mem_nsmul eq
  refine ⟨_, hi, ni, j+u, rest, ?_⟩
  have t := (ec.plus e).plus (ei.plus eu)
  rw [show k*r+r+(r+(k-1)*r)=(k+1+k)*r by
    rw [show r+(k-1)*r=k*r by rw [add_comm, ← Nat.succ_mul, show (k-1).succ=k by omega]]
    ring] at t
  convert t using 1
  rw [mul_nsmul, two_nsmul, smul_sub, smul_add]
  abel

end Green27.Mixed
