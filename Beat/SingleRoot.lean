/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Beat.Relations
public import Stability.Inverse

@[expose] public section

/-!
# A linear remainder for a square with one extra root

Rooting at zero loses all pairs through the root. The remaining letters
still supply every residue by ternary digits. Pair collisions decrease
the size of this digit image. The loss pays for deleting colliding sums
when each vertex has few partners in such collisions.
-/

namespace Green27.Beat
open Finset Half Extremal Tableaux Real Referee
open scoped Pointwise Classical
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {W : Finset G}

/-- Every nonempty set of letters has a ternary replacement leaving it.
The root 0 need not itself have a replacement. -/
def Rooted (W : Finset G) : Prop :=
  0 ∉ W ∧ ∀ S ⊆ W, S.Nonempty →
    ∃ x ∈ S, ∃ y ∈ insert 0 W, y ∉ S ∧
      ∃ z ∈ insert 0 W, ∃ t ∈ insert 0 W, x+x+x=y+z+t

private lemma root_weights (h : Rooted W) (S : Finset G) (sub : S ⊆ W)
    (R : G → ℕ) (m : ℕ) (cap : ∀ x, 0 < R x ∧ R x ≤ m)
    (old : ∀ x ∈ W \ S, ∃ y ∈ insert 0 W, y ∉ S ∧
      Arrow (insert 0 W) ∅ 3 0 x y ∧ 3 * R x < R y) :
    ∃ (T : ℕ) (w : G → ℕ), (∀ x, w x ≤ T) ∧
      ∀ x ∈ W, ∃ y ∈ insert 0 W, Arrow (insert 0 W) ∅ 3 0 x y ∧ 3 * w x < w y := by
  induction S using Finset.strongInductionOn generalizing R m with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · refine ⟨m, R, fun x => (cap x).2, fun x hx => ?_⟩
      obtain ⟨y, mem, _, ar, gt⟩ := old x (by simpa)
      exact ⟨y, mem, ar, gt⟩
    obtain ⟨x, xs, y, yv, ny, z, zv, t, tv, eq⟩ := h.2 S sub ne
    let r (u : G) := if u = x then 1 else 4 * R u
    apply ih (S.erase x) (erase_ssubset xs) ((erase_subset _ _).trans sub) r (4*m)
    · intro u
      have := cap u
      unfold r
      split <;> omega
    intro u hu
    obtain ⟨uw, no⟩ := mem_sdiff.mp hu
    by_cases ux : u = x
    · subst u
      have yx : y ≠ x := fun e => ny (e.symm ▸ xs)
      refine ⟨y, yv, fun hy => ny (erase_subset _ _ hy), ⟨z+t, ?_, ?_⟩, ?_⟩
      · change z+t ∈ (2 : ℕ) • insert 0 W
        rw [two_nsmul]
        exact add_mem_add zv tv
      · rw [show (3 : ℕ) • x = y + (z+t) by rw [← add_assoc, ← eq]; abel, sub_self]
        exact Cost.zero _ _
      · simp only [r, ite_eq_left rfl, ite_eq_right yx]
        have := (cap y).1
        omega
    have nu : u ∉ S := fun us => no (mem_erase.mpr ⟨ux,us⟩)
    obtain ⟨v, vv, nv, ar, gt⟩ := old u (mem_sdiff.mpr ⟨uw, nu⟩)
    have vx : v ≠ x := fun e => nv (e.symm ▸ xs)
    refine ⟨v, vv, fun hv => nv (erase_subset _ _ hv), ar, ?_⟩
    simp only [r, ite_eq_right vx, ite_eq_right ux]
    omega

/-- Ternary digits on the nonroot letters alone cover the field. -/
theorem rooted_cube {p : ℕ} [Fact p.Prime] {W : Finset (ZMod p)}
    (h : Rooted W) (ne : W.Nonempty) : cube W 3 = univ := by
  obtain ⟨x, hx⟩ := ne
  have nz : x ≠ 0 := fun e => h.1 (e ▸ hx)
  obtain ⟨m, w, hw, moves⟩ := root_weights h W Subset.rfl
    (fun _ => 1) 1 (by simp) (by simp)
  have rule : ∀ x ∈ insert 0 W, x ∉ ({0} : Finset (ZMod p)) →
      ∃ y ∈ insert 0 W, Arrow (insert 0 W) ∅ 3 0 x y ∧ 3*w x < w y := by
    intro a ha no
    exact moves a ((mem_insert.mp ha).resolve_left (by simpa using no))
  apply eq_univ_of_forall
  intro a
  let n := (a/x).val
  let b := Multiset.replicate n x
  have sum : b.sum = a := by
    rw [show b.sum = n • x from Multiset.sum_replicate .., nsmul_eq_mul]
    unfold n
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ nz]
  have inside : ∀ z ∈ b, z ∈ insert 0 W := fun z hz =>
    mem_insert_of_mem ((Multiset.eq_of_mem_replicate hz).symm ▸ hx)
  obtain ⟨u, _, cover, cap, err⟩ := normal_mixed (k := fun _ => 3)
    (fun _ => by decide) w hw rule (n*m) b inside (show b.card = n from Multiset.card_replicate ..)
    (by omega)
  have same : a = u.sum := by
    rw [Cost, mul_zero, zero_smul, mem_zero, sum, sub_eq_zero] at err
    exact err
  have ez := Cover.centered u cover 0
  rw [smul_zero, sub_zero, sum_insert h.1, sub_self, smul_zero, zero_add] at ez
  rw [same, ez]
  simp only [sub_zero]
  exact in_cube (f := fun z => u.count z) fun z hz => cap z (by
    intro bad
    exact h.1 ((mem_singleton.mp bad) ▸ hz))

/-- The value of an unordered pair. -/
def value : Sym2 G → G := Sym2.lift ⟨fun x y => x + y, add_comm⟩

/-- Partners producing a sum with at least two decompositions inside W. -/
def partners (W : Finset G) (x : G) :=
  W.filter fun y => ∃ q ∈ W.sym2, value q = x+y ∧ q ≠ s(x,y)

/-- Values uniquely represented in W and omitted from A. -/
def missing (W A : Finset G) :=
  (W.sym2.image value).filter fun z => z ∉ A ∧
    ∀ q ∈ W.sym2, ∀ r ∈ W.sym2, value q = z → value r = z → q = r

private lemma clash_of_pair {P : Finset G} {x y u v : G}
    (hx : x ∈ P) (hy : y ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (ne : s(x,y) ≠ s(u,v)) (e : x+y=u+v) : Clash P ∅ 0 := by
  let f (a b c : G) := (if c = a then 1 else 0) + (if c = b then 1 else (0 : ℕ))
  have cap (a b c : G) : f a b c < 3 := by unfold f; split <;> split <;> decide
  have read {a b} (ha : a ∈ P) (hb : b ∈ P) : valOn P (f a b) = a+b := by
    simp [valOn, f, add_smul, sum_add_distrib, ite_smul, ha, hb]
  have xu : x ≠ u := by
    rintro rfl
    obtain rfl := add_left_cancel e
    contradiction
  have xv : x ≠ v := by
    rintro rfl
    rw [add_comm u x] at e
    obtain rfl := add_left_cancel e
    exact ne (Sym2.eq_swap ..)
  refine ⟨f x y, f u v, fun z _ => cap _ _ z, fun z _ => cap _ _ z,
    ⟨x, hx, ?_⟩, ?_⟩
  · simp [f, xu, xv]
  rw [read hx hy, read hu hv, e, sub_self]
  exact Cost.zero _ _

private lemma remaining_pairs {M : Finset G} {k : ℕ}
    (clear : ∀ B ⊆ W \ M, B.card ≤ 8 → ¬ Clash B ∅ 0)
    (few : ∀ x ∈ M, (partners W x).card ≤ k) (A : Finset G) :
    W.sym2.card ≤ A.card + (missing W A).card + 2*(M.card*k) := by
  let B := M.biUnion fun x => (partners W x).image fun y => s(x,y)
  have small : B.card ≤ M.card*k := card_biUnion_le_card_mul _ _ _
    fun x hx => card_image_le.trans (few _ hx)
  have hit {q r : Sym2 G} (hq : q ∈ W.sym2) (hr : r ∈ W.sym2)
      (ne : q ≠ r) (e : value q = value r) : q ∈ B ∨ r ∈ B := by
    induction q using Sym2.inductionOn with
    | _ x y =>
      induction r using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.mp hq
        obtain ⟨hu, hv⟩ := mk_mem_sym2_iff.mp hr
        change x+y=u+v at e
        have detect {a b i j : G} (ha : a ∈ M) (hb : b ∈ W)
            (mem : s(i,j) ∈ W.sym2) (neq : s(i,j) ≠ s(a,b)) (eq : i+j = a+b) :
            s(a,b) ∈ B :=
          mem_biUnion.mpr ⟨a, ha, mem_image_of_mem _
            (show b ∈ partners W a from mem_filter.mpr ⟨hb, _, mem, eq, neq⟩)⟩
        by_cases xm : x ∈ M
        · exact .inl (detect xm hy hr ne.symm e.symm)
        by_cases ym : y ∈ M
        · left
          rw [Sym2.eq_swap]
          exact detect ym hx hr (fun h => ne.symm (h.trans Sym2.eq_swap)) (e.symm.trans (add_comm _ _))
        by_cases um : u ∈ M
        · exact .inr (detect um hv hq ne e)
        by_cases vm : v ∈ M
        · right
          rw [Sym2.eq_swap]
          exact detect vm hu hq (fun h => ne (h.trans Sym2.eq_swap)) (e.trans (add_comm _ _))
        let S : Finset G := {x,y,u,v}
        have sub : S ⊆ W \ M :=
          insert_subset (mem_sdiff.mpr ⟨hx,xm⟩) (insert_subset (mem_sdiff.mpr ⟨hy,ym⟩)
            (insert_subset (mem_sdiff.mpr ⟨hu,um⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv,vm⟩))))
        have sz : S.card ≤ 8 := by
          have := card_insert_le x ({y,u,v} : Finset G)
          have := card_insert_le y ({u,v} : Finset G)
          have := card_le_two (a := u) (b := v)
          unfold S
          omega
        exact (clear S sub sz (clash_of_pair (by simp [S]) (by simp [S]) (by simp [S])
          (by simp [S]) ne e)).elim
  let R := W.sym2 \ B
  have inj : Set.InjOn (value (G := G)) (R : Set (Sym2 G)) := by
    intro q hq r hr eq
    obtain ⟨qw, nb⟩ := mem_sdiff.mp hq
    obtain ⟨rw', nr⟩ := mem_sdiff.mp hr
    by_contra neq
    exact (hit qw rw' neq eq).elim nb nr
  have sub : R.image value ⊆ A ∪ missing W A ∪ B.image value := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    obtain ⟨qw, nb⟩ := mem_sdiff.mp hq
    by_cases a : value q ∈ A
    · exact mem_union_left _ (mem_union_left _ a)
    by_cases b : value q ∈ B.image value
    · exact mem_union_right _ b
    have uniq {r} (hr : r ∈ W.sym2) (e : value r = value q) : r = q := by
      by_contra neq
      exact b (mem_image.mpr ⟨_, (hit hr qw neq e).resolve_right nb, e⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ qw,
      a, fun _ hr _ hs er es => (uniq hr er).trans (uniq hs es).symm⟩))
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le))
  rw [card_image_of_injOn inj] at bound
  have out : W.sym2.card ≤ R.card+B.card := card_le_card_sdiff_add_card
  omega

/-- A linear lower remainder after charging only uniquely represented missing sums.
A remains arbitrary. Ternary digits on the alphabet must cover the field. -/
theorem cube_lower {p : ℕ} [Fact p.Prime] {W A : Finset (ZMod p)}
    (full : cube W 3 = univ) {k : ℕ}
    (few : ∀ x ∈ W, (partners W x).card ≤ k) (small : 240000 * (k : ℝ) ≤ T p) :
    T p ^ 2 / 2 + T p / 2 ≤ (A.card : ℝ) + (missing W A).card := by
  obtain ⟨M, sub, clear, Q, cov, saved⟩ := match_clashes W ∅ 0
  have pos : 0 < log 3 := log_pos (by norm_num)
  have low := Green27.log_mono cov
  rw [full, card_univ, ZMod.card, mul_zero, zero_smul, add_zero] at low
  have eq : T p * log 3 = log p := div_mul_cancel₀ _ pos.ne'
  have ge : T p ≤ W.card := by
    apply (mul_le_mul_iff_left₀ pos).mp
    linarith only [eq, low, saved, Nat.cast_nonneg (α := ℝ) M.card]
  have bound : (M.card : ℝ) ≤ 120000*((W.card : ℝ) - T p) := by
    have up := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith only [low, saved, eq, mul_le_mul_of_nonneg_left up (sub_nonneg.mpr ge)]
  have charge : 4*(M.card:ℝ)*k ≤ 2*((W.card : ℝ) - T p)*T p := by
    linarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left small (sub_nonneg.mpr ge)]
  have count := remaining_pairs clear (fun x hx => few x (sub hx)) A
  have even : 2 ∣ (W.card+1)*W.card := by
    rcases (show 2 ∣ W.card ∨ 2 ∣ W.card+1 by omega) with e|e
    · exact dvd_mul_of_dvd_right e _
    exact dvd_mul_of_dvd_left e _
  have count' : (W.card+1)*W.card ≤
      2*(A.card+(missing W A).card+2*(M.card*k)) := by
    have twice := Nat.mul_le_mul_left 2 count
    rwa [card_sym2, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel' even] at twice
  have u := Nat.cast_le (α := ℝ) |>.mpr count'
  push_cast at u
  nlinarith only [u, charge, sq_nonneg ((W.card : ℝ)-T p), ge]

/-- The single-root form uses no digit coverage assumption. -/
theorem rooted_lower {p : ℕ} [Fact p.Prime] {W A : Finset (ZMod p)}
    (h : Rooted W) (ne : W.Nonempty) {k : ℕ}
    (few : ∀ x ∈ W, (partners W x).card ≤ k) (small : 240000 * (k : ℝ) ≤ T p) :
    T p ^ 2 / 2 + T p / 2 ≤ (A.card : ℝ) + (missing W A).card :=
  cube_lower (rooted_cube h ne) few small

end
end Green27.Beat
