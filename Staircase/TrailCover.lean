/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.WalkBasis
public import SpotProgram.ColorPath

@[expose] public section

/-! A colored trail gives the encoding used to cover a separated
family of directions with uniform planted-list states. -/

open Finset Real Green27.Walk
open scoped Pointwise

namespace Green27.M4.Trail
noncomputable section

variable {Ω G : Type*} [Fintype Ω] [Nonempty Ω] [AddCommGroup G] [DecidableEq G]
  {pstate : Law Ω} {S : Ω → G} {F B : Finset G} {ρ : ℝ} {L : ℕ}

abbrev Colour := Bool × Bool
abbrev Word (B : Finset G) := ↥B → Colour

def paint (w : Word B) (d : G) : Colour :=
  if h : d ∈ B then w ⟨d, h⟩ else (false, false)

omit [AddCommGroup G] in
private lemma popular (w : Word B) :
    ∃ z : Colour, B.card ≤ 4 * (B.filter (fun d => paint w d = z)).card := by
  let s (z : Colour) := (B.filter (fun d => paint w d = z)).card
  obtain ⟨z, _, hz⟩ := univ.exists_max_image s univ_nonempty
  refine ⟨z, ?_⟩
  have h : ∀ d ∈ B, paint w d ∈ univ := fun _ _ => mem_univ _
  calc
    B.card = ∑ i : Colour, s i := card_eq_sum_card_fiberwise h
    _ ≤ ∑ _i : Colour, s z := sum_le_sum hz
    _ = 4 * s z := by simp [Colour]

structure Record (S : Ω → G) (F : Finset G) (ρ : ℝ) (w : Word B) where
  x : Ω
  y : Ω
  z : Colour
  P : Finset G
  N : Finset G
  pos : P ⊆ B
  neg : N ⊆ B
  mono : ∀ d ∈ P ∪ N, paint w d = z
  dis : Disjoint P N
  pay : ρ * B.card ≤ 16 * (P.card:ℝ)
  err : ((∑ d ∈ P, d) - (∑ d ∈ N, d)) - (S y - S x) ∈ ball B.card F

private def stateWeight (S : Ω → G) (a : G) : ℕ :=
  (univ.filter fun x => S x = a).card

omit [Nonempty Ω] [AddCommGroup G] in
private lemma stateWeight_sum (S : Ω → G) (A : Finset G) :
    (univ.filter fun x => S x ∈ A).card = ∑ a ∈ A, stateWeight S a := by
  have hmap : ∀ x ∈ univ.filter (fun x => S x ∈ A), S x ∈ A :=
    fun _ hx => (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro a ha
  unfold stateWeight
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun he => ⟨by rwa [he], he⟩⟩

private lemma weightedSupply_of_flow (hπ : ∀ x, pstate.p x = (Fintype.card Ω : ℝ)⁻¹) {d : G}
    (T : Flow pstate S (↑F) d ρ) :
    Color.WeightedSupply (univ.image S) (signed F) (stateWeight S)
      ⌈ρ * (Fintype.card Ω : ℝ)⌉₊ d := by
  classical
  intro A hA
  let A' := univ.filter fun x => S x ∈ A
  have htouch (x y : Ω) (h : 0 < T.b x y) : x ∈ A' ∨ y ∈ A' := by
    have hx : S x ∈ univ.image S := mem_image_of_mem _ (mem_univ x)
    have hy : S y ∈ univ.image S := mem_image_of_mem _ (mem_univ y)
    have he : Color.Edge (signed F) d (S x) (S y) := .inr (mem_signed (T.support x y h))
    exact (hA _ hx _ hy he).imp (fun hx => mem_filter.mpr ⟨mem_univ x, hx⟩)
      (fun hy => mem_filter.mpr ⟨mem_univ y, hy⟩)
  have hpoint (x y : Ω) :
      T.b x y ≤ (if x ∈ A' then T.b x y else 0) + (if y ∈ A' then T.b x y else 0) := by
    by_cases hx : x ∈ A' <;> by_cases hy : y ∈ A'
    · simpa [hx, hy] using (le_add_of_nonneg_right (T.nonneg x y) :
        T.b x y ≤ T.b x y + T.b x y)
    · simp [hx, hy]
    · simp [hx, hy]
    · have hz : T.b x y = 0 :=
        le_antisymm (le_of_not_gt fun h => (htouch x y h).elim hx hy) (T.nonneg x y)
      simp [hz]
  have hfilter (a : Ω → Ω → ℝ) :
      (∑ x, ∑ y, if x ∈ A' then a x y else 0) = ∑ x ∈ A', ∑ y, a x y := by
    calc
      _ = ∑ x, if x ∈ A' then (∑ y, a x y) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ A' <;> simp [hx]
      _ = _ := by rw [← sum_filter]; simp
  have hcap : ρ ≤ ∑ x ∈ A', pstate.p x := by
    calc
      ρ ≤ ∑ x, ∑ y, T.b x y := T.mass
      _ ≤ ∑ x, ∑ y, ((if x ∈ A' then T.b x y else 0) + (if y ∈ A' then T.b x y else 0)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => hpoint x y
      _ = ∑ x ∈ A', ((∑ y, T.b x y) + ∑ y, T.b y x) := by
        simp only [sum_add_distrib]
        rw [hfilter T.b,
          sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset Ω)),
          hfilter (fun x y => T.b y x)]
      _ ≤ ∑ x ∈ A', pstate.p x := sum_le_sum fun x _ => T.cap x
  simp only [hπ, sum_const, nsmul_eq_mul] at hcap
  have hmul := mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_assoc, inv_mul_cancel₀ hcard, mul_one] at hmul
  exact (Nat.ceil_le.mpr hmul).trans_eq (stateWeight_sum S A)

private lemma trail_trace (hρ : 0 < ρ)
    (hπ : ∀ x, pstate.p x = (Fintype.card Ω : ℝ)⁻¹)
    (hf : ∀ d ∈ B, Nonempty (Flow pstate S (↑F) d ρ)) (U : Finset G) (hUB : U ⊆ B) :
    ∃ (x y : Ω) (P N : Finset G), P ⊆ U ∧ N ⊆ U ∧ Disjoint P N ∧
      ρ * U.card ≤ 4 * (P.card : ℝ) ∧
      ((∑ d ∈ P, d) - (∑ d ∈ N, d)) - (S y - S x) ∈ ball U.card F := by
  classical
  by_cases hU : U.Nonempty
  · let c := ⌊ρ * (U.card : ℝ) / 2⌋₊
    let d := ⌈ρ * (Fintype.card Ω : ℝ)⌉₊
    let V := univ.image S
    have hweight : (∑ a ∈ V, stateWeight S a) = Fintype.card Ω := by
      rw [← stateWeight_sum]

      rw [filter_true_of_mem (fun x _ => mem_image_of_mem S (mem_univ x)), card_univ]
    have hP : -signed F = signed F := by
      ext a
      constructor
      · intro ha
        obtain ⟨x, hx, rfl⟩ := mem_neg.mp ha
        exact neg_signed hx
      · intro ha
        simpa using neg_mem_neg (neg_signed ha)
    have hs (a : G) (ha : a ∈ U) : Color.WeightedSupply V (signed F) (stateWeight S) d a :=
      (hf a (hUB ha)).elim (weightedSupply_of_flow hπ)
    have hc : (c : ℝ) ≤ ρ * (U.card : ℝ) / 2 := Nat.floor_le (by positivity)
    have hcu : (c : ℝ) < ρ * (U.card : ℝ) := by
      have hpos := mul_pos hρ (Nat.cast_pos.mpr (card_pos.mpr hU) : 0 < (U.card : ℝ))
      linarith
    have hd : ρ * (Fintype.card Ω : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
    have hbudget : c * (∑ a ∈ V, stateWeight S a) < U.card * d := by
      rw [hweight]
      have h₁ := mul_lt_mul_of_pos_right hcu
        (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card Ω : ℝ))
      have h₂ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) U.card)
      have ht : (c : ℝ) * (Fintype.card Ω : ℝ) < (U.card : ℝ) * (d : ℝ) :=
        h₁.trans_le (by convert h₂ using 1; ring)
      exact_mod_cast ht
    obtain ⟨T, hT, hcard, N, hN, hNcard, b, hb, e, he, heq⟩ :=
      Color.one_trail (x := id) hP hs hbudget
    obtain ⟨valy, hy, valx, hx, rfl⟩ := mem_sub.mp hb
    obtain ⟨y, _, rfl⟩ := mem_image.mp hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hx
    let P := T \ N
    have hcount : T.card ≤ 2 * P.card := by
      have h := card_sdiff_add_card_eq_card hN
      change (T \ N).card + N.card = T.card at h
      dsimp [P]
      omega
    refine ⟨x, y, P, N, sdiff_subset.trans hT, hN.trans hT, ?_, ?_, ?_⟩
    · exact disjoint_left.mpr (fun _ h hn => (mem_sdiff.mp h).2 hn)
    · have hf : ρ * (U.card : ℝ) / 2 < (c : ℝ) + 1 := Nat.lt_floor_add_one _
      have hTc : (T.card : ℝ) = (c : ℝ) + 1 := by exact_mod_cast hcard
      have hcount' : (T.card : ℝ) ≤ 2 * (P.card : ℝ) := by exact_mod_cast hcount
      linarith
    · have heq' : ((∑ a ∈ P, a) - (∑ a ∈ N, a)) - (S y - S x) = e := by
        dsimp [P]
        rw [sum_sdiff_eq_sub hN]
        change (∑ a ∈ T, a) = S y - S x + e + 2 • (∑ a ∈ N, a) at heq
        rw [heq]
        abel
      rw [heq']
      exact ball_mono (card_le_card hT) he
  · obtain ⟨x⟩ := ‹Nonempty Ω›
    rw [not_nonempty_iff_eq_empty.mp hU]
    exact ⟨x, x, ∅, ∅, subset_rfl, subset_rfl, by simp, by simp,
      by simpa using zero_ball 0 F⟩

private lemma record_exists (hr : 0 < ρ)
    (hπ : ∀ x, pstate.p x = (Fintype.card Ω : ℝ)⁻¹)
    (hf : ∀ d ∈ B, Nonempty (Flow pstate S (↑F) d ρ)) (w : Word B) :
    Nonempty (Record S F ρ w) := by
  obtain ⟨z, hz⟩ := popular w
  let U := B.filter (fun d => paint w d = z)
  have hu : U ⊆ B := filter_subset _ _
  obtain ⟨x, y, P, N, hp, hn, hd, hpay, herr⟩ := trail_trace hr hπ hf U hu
  refine ⟨⟨x, y, z, P, N, hp.trans hu, hn.trans hu, ?_, hd, ?_, ball_mono (card_le_card hu) herr⟩⟩
  · intro d h
    exact (mem_filter.mp (union_subset hp hn h)).2
  · have hb : (B.card:ℝ) ≤ 4 * U.card := by exact_mod_cast hz
    linarith [mul_le_mul_of_nonneg_left hb hr.le]

variable {w v : Word B}

def Record.put (a : Record S F ρ w) (bits : ↥a.P → Bool) : Word B :=
  fun d => if h : d.val ∈ a.P then (true, bits ⟨d.val, h⟩)
    else if d.val ∈ a.N then (false, false) else w d

omit [Fintype Ω] [Nonempty Ω] in
private lemma no_cross {a : Record S F ρ w} {b : Record S F ρ v}
    {i : ↥a.P → Bool} {j : ↥b.P → Bool} (he : a.put i = b.put j) :
    Disjoint a.P b.N := by
  refine disjoint_left.mpr ?_
  intro d hd hn
  have hn' := disjoint_left.mp b.dis.symm hn
  have ht := congrFun he ⟨d, a.pos hd⟩
  simp [Record.put, hd, hn, hn'] at ht

omit [Fintype Ω] [Nonempty Ω] in
private lemma decode_word (hs : Separated B F L) (hl : B.card + B.card ≤ L)
    {a : Record S F ρ w} {b : Record S F ρ v}
    {i : ↥a.P → Bool} {j : ↥b.P → Bool}
    (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z)
    (he : a.put i = b.put j) : w = v := by
  have heq : a.P ∪ b.N = b.P ∪ a.N := by
    apply hs _ (union_subset a.pos b.neg) _ (union_subset b.pos a.neg)
    rw [sum_union (no_cross he), sum_union (no_cross he.symm)]
    have ha := a.err
    rw [hx, hy] at ha
    convert ball_mono hl (ball_sub ha b.err) using 1; abel
  have hp : a.P = b.P := by
    ext d
    have h := Finset.ext_iff.mp heq d
    simp only [mem_union] at h
    exact ⟨fun hd => (h.mp (.inl hd)).resolve_right (disjoint_left.mp a.dis hd),
      fun hd => (h.mpr (.inl hd)).resolve_right (disjoint_left.mp b.dis hd)⟩
  have hn : a.N = b.N := by
    ext d
    have h := Finset.ext_iff.mp heq d
    simp only [mem_union] at h
    exact ⟨fun hd => (h.mpr (.inr hd)).resolve_left (disjoint_left.mp a.dis.symm hd),
      fun hd => (h.mp (.inr hd)).resolve_left (disjoint_left.mp b.dis.symm hd)⟩
  funext d
  by_cases hm : d.val ∈ a.P ∪ a.N
  · have hm' : d.val ∈ b.P ∪ b.N := by rwa [← hp, ← hn]
    have hh := (a.mono _ hm).trans (hz.trans (b.mono _ hm').symm)
    simpa [paint, d.property] using hh
  · have hP : d.val ∉ a.P := fun h => hm (mem_union_left _ h)
    have hN : d.val ∉ a.N := fun h => hm (mem_union_right _ h)
    have hP' : d.val ∉ b.P := by rwa [← hp]
    have hN' : d.val ∉ b.N := by rwa [← hn]
    simpa [Record.put, hP, hN, hP', hN'] using congrFun he d

omit [Fintype Ω] [Nonempty Ω] in
private lemma Record.put_injective (a : Record S F ρ w) : Function.Injective a.put := by
  intro i j he
  funext d
  simpa [Record.put, d.property] using congrFun he ⟨d.val, a.pos d.property⟩

/-- A separated family of directions admits a record with one bit per
positive color of a fresh trail. -/
theorem trail_separated_count (hs : Separated B F L) (hl : B.card + B.card ≤ L)
    (hr : 0 < ρ) (hπ : ∀ x, pstate.p x = (Fintype.card Ω : ℝ)⁻¹)
    (hf : ∀ d ∈ B, Nonempty (Flow pstate S (↑F) d ρ)) :
    ∃ q : ℕ, ρ * B.card ≤ 16 * (q:ℝ) ∧ 2^q ≤ (Fintype.card Ω)^2 * 4 := by
  classical
  let a (w : Word B) := Classical.choice (record_exists hr hπ hf w)
  obtain ⟨u, _, hu⟩ := univ.exists_min_image (fun w => (a w).P.card) univ_nonempty
  let q := (a u).P.card
  refine ⟨q, (a u).pay, ?_⟩
  have hi (w : Word B) : Nonempty ((Fin q → Bool) ↪ (↥(a w).P → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by simp) (hu w (mem_univ _))
  let e (w : Word B) := Classical.choice (hi w)
  let f : Word B × (Fin q → Bool) → (Ω × Ω × Colour) × Word B := fun t =>
    (((a t.1).x, (a t.1).y, (a t.1).z), (a t.1).put (e t.1 t.2))
  have hinj : Function.Injective f := by
    rintro ⟨w, i⟩ ⟨v, j⟩ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨⟨hx, hy, hz⟩, he⟩ := he
    have hw : w = v := decode_word hs hl hx hy hz he
    subst v
    have h := (e w).injective ((a w).put_injective he)
    rw [h]
  have hc := Fintype.card_le_of_injective f hinj
  have bits : Fintype.card (Fin q → Bool) = 2^q := by simp
  have extra : Fintype.card (Ω × Ω × Colour) = (Fintype.card Ω)^2 * 4 := by
    simp [Colour, pow_two, mul_assoc]
  rw [Fintype.card_prod, Fintype.card_prod, bits, extra, mul_comm (Fintype.card (Word B))] at hc
  exact Nat.le_of_mul_le_mul_right hc Fintype.card_pos

end
end Green27.M4.Trail
