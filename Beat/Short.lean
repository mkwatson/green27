module

public import Beat.Links
public import Beat.Orbit

@[expose] public section

/-!
# A logarithmic number of extra seed letters

The block has length 4m+2. Up to three extra ternary places suffice to
reach a quotient between 9 and 26. Both signs of this quotient close the
fixed interval from -9 through 9.
-/

namespace Green27.Beat.Orbit

open HFold (quotient)
open Second Finset
open scoped Pointwise

set_option Elab.async false
set_option maxHeartbeats 1500000

variable {p n m k r : ℕ} {S : Finset (ZMod p)} {O : Orbit m}

def ends (p m r : ℕ) : Finset (ZMod p) :=
  ((range (r+1)).image fun j => (quotient p (size m + j) : ZMod p)) ∪
  ((range (r+1)).image fun j => ((-quotient p (size m + j) : ℤ) : ZMod p))

def roots (O : Orbit m) (p : ℕ) : Finset (ZMod p) :=
  {(O.front p 0 : ZMod p), ((-O.front p 0 : ℤ) : ZMod p), (O.back p (m+1) : ZMod p)}

lemma core_size (O : Orbit m) (p : ℕ) : (O.core p).card ≤ size m + 19 := by
  have i : ((Icc (-9 : ℤ) 9).image (Int.cast : ℤ → ZMod p)).card ≤ 19 :=
    card_image_le.trans (by rw [Int.card_Icc]; decide)
  unfold core
  apply (card_union_le _ _).trans
  apply le_trans (Nat.add_le_add (card_union_le _ _) card_image_le)
  apply le_trans (Nat.add_le_add (Nat.add_le_add i card_image_le) le_rfl)
  rw [card_range, size]
  omega

lemma ends_size (p m r : ℕ) : (ends p m r).card ≤ 2 * (r+1) := by
  unfold ends
  apply (card_union_le _ _).trans
  apply le_trans (Nat.add_le_add card_image_le card_image_le)
  rw [card_range]; omega

lemma root_size (O : Orbit m) (p : ℕ) : (O.roots p).card ≤ 3 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)

lemma positive_end (e : ends p m r ⊆ S) {j : ℕ} (h : j ≤ r) :
    (quotient p (size m + j) : ZMod p) ∈ S :=
  e (mem_union_left _ (mem_image.mpr ⟨_, mem_range.mpr (by omega), rfl⟩))

lemma negative_end (e : ends p m r ⊆ S) {j : ℕ} (h : j ≤ r) :
    ((-quotient p (size m + j) : ℤ) : ZMod p) ∈ S :=
  e (mem_union_right _ (mem_image.mpr ⟨_, mem_range.mpr (by omega), rfl⟩))

lemma last_bounds (h : Nat.log 3 p = n+2) (hp : 1 < p) :
    9 ≤ quotient p n ∧ quotient p n ≤ 26 := by
  have low : 9 * 3^n ≤ p := by
    have a := Nat.pow_log_le_self 3 (by omega : p ≠ 0)
    rw [h, pow_add, mul_comm] at a
    exact a
  have high : p < 27 * 3^n := by
    have b := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
    rw [h, show (n+2).succ = n+3 by omega, pow_add, mul_comm] at b
    exact b
  have l := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^n)).mpr low
  have u := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^n)).mpr high
  unfold quotient
  omega

lemma every_end (H : O.Space S) (e : ends p m r ⊆ S)
    (l : Good S ((-radius p m : ℤ) : ZMod p)) (h : Good S (radius p m : ZMod p)) :
    ∀ v ∈ ends p m r, Good S v := by
  intro v hv
  simp only [ends, mem_union, mem_image, mem_range] at hv
  rcases hv with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · cases j with
    | zero => exact h
    | succ j =>
      have d := digit p (size m+j)
      apply H.lone _ _ (positive_end e (j := j) (by omega)) <;>
        rw [← Nat.add_assoc] <;> omega
  · cases j with
    | zero => exact l
    | succ j =>
      have d := digit p (size m+j)
      apply H.lone _ _ (negative_end e (j := j) (by omega)) <;>
        rw [← Nat.add_assoc] <;> omega

lemma closes (H : O.Space S) (e : ends p m r ⊆ S)
    (h : ∀ v ∈ ends p m r, Good S v) (hn : Nat.log 3 p = size m + r + 2) :
    ∀ v ∈ O.core p, Good S v := by
  have ⟨l,u⟩ := last_bounds hn H.hp
  intro v hv
  simp only [core, mem_union, mem_image, mem_range, mem_Icc] at hv
  rcases hv with (⟨z, ⟨lo, hi⟩, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · by_cases bot : z = -9
    · subst z
      rcases l.eq_or_lt with b | b
      · rw [b]; exact h _ (negative_end Subset.rfl (m := m) le_rfl)
      exact H.pair _ _ (-9) (negative_end e le_rfl) (H.interval (by decide) (by decide))
        (by omega) (by omega)
    by_cases top : z = 9
    · subst z
      rcases l.eq_or_lt with b | b
      · rw [b]; exact h _ (positive_end Subset.rfl (m := m) le_rfl)
      exact H.pair _ _ 9 (positive_end e le_rfl) (H.interval (by decide) (by decide))
        (by omega) (by omega)
    exact H.middle (by omega) (by omega)
  · exact H.a_good (by omega)
  · exact H.b_good (by omega)

theorem assemble (O : Orbit m) (hp : 1 < p) (hm : 4 ≤ m)
    (hn : Nat.log 3 p = size m + r + 2) (hk : m+2 < 2^(k+1)) :
    ∃ S : Finset (ZMod p), 2 ≤ S.card ∧ IsTernaryBalanced S ∧
      S.card ≤ Nat.log 3 p + r + 22 + 2*k ∧ O.Space S ∧
      (S \ O.core p).card ≤ 5 + 2*r + 2*k := by
  obtain ⟨L, c, path⟩ := O.route p hm (z := m+1) le_rfl hk
  let S := O.core p ∪ ends p m r ∪ O.roots p ∪ L
  have core_in : O.core p ⊆ S :=
    subset_union_left.trans (subset_union_left.trans subset_union_left)
  have e : ends p m r ⊆ S :=
    subset_union_right.trans (subset_union_left.trans subset_union_left)
  have f : O.roots p ⊆ S := subset_union_right.trans subset_union_left
  have g : L ⊆ S := subset_union_right
  have H : O.Space S :=
    ⟨hp, hm, positive_end e (j := 0) (by omega), negative_end e (j := 0) (by omega), core_in⟩
  have pos : (O.front p 0 : ZMod p) ∈ S := f (by simp [roots])
  have neg : ((-O.front p 0 : ℤ) : ZMod p) ∈ S := f (by simp [roots])
  have stop : (O.back p (m+1) : ZMod p) ∈ S := f (by simp [roots])
  have t := H.terminal pos
  obtain ⟨p0, links⟩ := path S H g stop t
  rw [start_back] at p0
  have last := every_end H e (H.negative neg) p0
  have : Fact (1 < p) := ⟨hp⟩
  have two : 2 ≤ S.card := one_lt_card.mpr
    ⟨((0 : ℤ) : ZMod p), H.interval (by decide) (by decide), ((1 : ℤ) : ZMod p),
      H.interval (by decide) (by decide), by simp⟩
  refine ⟨S, two, ?_, ?_, H, ?_⟩
  · intro x hx
    simp only [S, mem_union] at hx
    rcases hx with ((u | u) | u) | u
    · exact closes H e last hn x u
    · exact last x u
    · simp only [roots, mem_insert, mem_singleton] at u
      rcases u with rfl | rfl | rfl
      · exact H.root_plus
      · exact H.root_minus
      · exact t
    · exact links x u
  · unfold S
    apply (card_union_le _ _).trans
    apply le_trans (Nat.add_le_add (card_union_le _ _) c)
    apply le_trans (Nat.add_le_add (Nat.add_le_add (card_union_le _ _) (O.root_size p)) le_rfl)
    have := O.core_size p
    have := ends_size p m r
    omega

  · have sub : S \ O.core p ⊆ (ends p m r ∪ O.roots p ∪ L) := by
      intro x hx
      simp only [S, mem_sdiff, mem_union] at hx ⊢
      rcases hx with ⟨((h | h) | h) | h, miss⟩
      · exact (miss h).elim
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    apply le_trans (Nat.add_le_add (card_union_le _ _) c)
    have := O.root_size p
    have := ends_size p m r
    omega

/-- A two-column layout allows eleven fixed auxiliary letters and two
more per binary digit. -/
def Layout (O : Orbit m) (S : Finset (ZMod p)) :=
  O.Space S ∧ size m ≤ Nat.log 3 p ∧
  (S \ O.core p).card ≤ 11 + 2 * Nat.log 2 (Nat.log 3 p)

theorem with_layout (hp : 1 < p) (big : 20 ≤ Nat.log 3 p) :
    ∃ S : Finset (ZMod p), 2 ≤ S.card ∧ IsTernaryBalanced S ∧
      S.card + 1 ≤ Nat.log 3 p + 24 + 2 * Nat.log 2 (Nat.log 3 p) ∧
      ∃ m, ∃ O : Orbit m, O.Layout S := by
  let m := (Nat.log 3 p - 4)/4
  let r := Nat.log 3 p - (size m + 2)
  have hm : 4 ≤ m := by unfold m; omega
  have hn : Nat.log 3 p = size m + r + 2 := by unfold r size m; omega
  have hr : r ≤ 3 := by unfold r size m; omega
  obtain ⟨O⟩ := orbit_exists m hm
  let k := Nat.log 2 (m+2)
  obtain ⟨S, two, bal, c, H, extra⟩ := O.assemble hp hm hn (k := k) (Nat.lt_pow_succ_log_self (by decide) _)
  have small : k+1 ≤ Nat.log 2 (Nat.log 3 p) := by
    apply Nat.le_log_of_pow_le (by decide)
    have g : 2 ^ k ≤ m+2 := Nat.pow_log_le_self 2 (by omega : m+2 ≠ 0)
    rw [pow_succ]
    unfold size at hn
    omega
  exact ⟨S, two, bal, by omega, m, O, H, by omega, by omega⟩

/-- A logarithmic overhead in the number of ternary digits. -/
theorem short_seed (hp : 1 < p) (big : 20 ≤ Nat.log 3 p) :
    ∃ S : Finset (ZMod p), 2 ≤ S.card ∧ IsTernaryBalanced S ∧
      S.card + 1 ≤ Nat.log 3 p + 24 + 2 * Nat.log 2 (Nat.log 3 p) := by
  obtain ⟨S, two, bal, c, _⟩ := with_layout hp big
  exact ⟨S, two, bal, c⟩

end Green27.Beat.Orbit
