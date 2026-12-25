module

public import Second.Seed

@[expose] public section

namespace Green27.Beat

/-- A single cycle on the odd number 2m+1 of rows. I gives a row's position
in reverse cycle order. A bit t j interchanges the images 2j and 2j+1. -/
structure Orbit (m : ℕ) where
  G : ℕ → ℕ
  t : ℕ → ℕ
  I : ℕ → ℕ
  tzero : t 0 = 1
  tlast : t m = 0
  tpenult : t (m-1) = 0
  tle : ∀ j, t j ≤ 1
  left : ∀ j, j ≤ m → G j = 2*j + t j
  right : ∀ j, j < m → G (m+1+j) = 2*j+1 - t j
  glt : ∀ i, i < 2*m+1 → G i < 2*m+1
  ilt : ∀ i, i < 2*m+1 → I i < 2*m+1
  izero : I 0 = 0
  step : ∀ i, i < 2*m+1 → I (G i) = if I i = 0 then 2*m else I i - 1
  inj : ∀ i j, i < 2*m+1 → j < 2*m+1 → I i = I j → i = j
  onto : ∀ j, j < 2*m+1 → ∃ i, i < 2*m+1 ∧ I i = j

end Green27.Beat
