/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Costing

@[expose] public section

namespace Green27.Referee.Dyadic
open Finset Slots Real Filter
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
variable {a b i t x y r s p n l z w u e : ℕ}

theorem Scale.fits {ε : ℝ} (H : Scale a t n p) (he : 0 < ε)
    (tiny : 600000*(a:ℝ) ≤ ε*(B a:ℝ)) :
    (plan a t).Fits p n ε where
  large := (bm (by have := H.t0; omega : 4096 ≤ 400*t)).trans H.lo
  order := bp _
  blocks := bp _
  positive := bp _
  depth := bp _
  denom := H.denom
  seedSize := fun _ => H.seedSize
  initial := fun _ => H.start
  advance := fun _ _ _ _ _ => H.advance
  tiny := fun _ _ _ g => (H.safe g).2
  safe := fun _ _ _ g => (H.safe g).1
  under := H.cap
  slots := slots t
  pair4 := H.row ((H.nu.mul (ub (201*t))).weaken) (ub (201*t)).weaken
  pair2 := H.row H.nu.weaken (ub (201*t)).weaken
  single := H.row (ub (201*t)).weaken (((ub (201*t)).add (ub (201*t))).weaken
    (by have := H.t0; omega))
  graph4 := H.row (((H.nu.add (H.cap.mul H.cap)).mul H.cap).weaken
    (by have := H.t0; omega)) H.cap.weaken
  graph2 := H.row ((H.nu.add (H.cap.mul H.cap)).weaken (by have := H.t0; omega)) H.cap.weaken
  graph1 := H.row ((H.cap.add (H.nu.add (H.cap.mul H.cap))).weaken (by have := H.t0; omega))
    ((H.cap.add H.cap).weaken (by have := H.t0; omega))
  many := H.few.trans (Nat.mul_le_mul_left _ (bm (by omega : 160*t ≤ 390*t)))
  few := H.few
  absorb := H.absorb
  select := fun _ _ => H.select
  compress := fun _ _ _ _ => H.compress
  product := fun _ _ _ _ _ _ => H.product
  steps := H.steps
  account := by
    intro i u e v y b g hv hy lost hb
    have estimate := H.cost g hv hy lost hb
    have s := H.cap.pre hv
    refine ⟨count a, widthPin t, part t a, bp _, ?_,
        contract H.at' ?_, estimate.trans_lt H.cost_binom,
      estimate.trans (H.cost_small tiny he)⟩
    · unfold widthPin
      rw [sq, ← ba]
      exact s.weaken
    exact (show U v (200*t+4*a) from hv).weaken

end
end Green27.Referee.Dyadic
