module

public import Beat.Shift
public import Beat.Rotors
public import HFold.Unrestricted

@[expose] public section

/-!
# Collision savings for short balanced seeds

Four rounds of the digit count put every letter in a repeated unordered
sum into a small exceptional set. For seeds in the size range of the
two-column construction the square has at least s²/2 distinct elements.
The rotor count then prices the use of a common digit alphabet directly
in the size of the square.
-/

namespace Green27.Beat.Savings

open Extremal Tableaux Referee Real Filter Finset
open scoped Pointwise Classical
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1500000

variable {p a k i n b : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma active_pair {x y u v : G} (ne : s(x,y) ≠ s(u,v)) (e : x+y = u+v) :
    Active {x,y,u,v} ∅ 0 := by
  let f (a b c : G) := (if c = a then 1 else 0) + (if c = b then 1 else (0 : ℕ))
  let P : Finset G := {x,y,u,v}
  have cap (a b c : G) : f a b c < 3 := by unfold f; split <;> split <;> decide
  have read {a b} (ha : a ∈ P) (hb : b ∈ P) : valOn P (f a b) = a+b := by
    simp [valOn, f, add_smul, sum_add_distrib, ite_smul, ha, hb]
  have a : x ≠ u := by rintro rfl; obtain rfl := add_left_cancel e; contradiction
  have b : x ≠ v := by
    rintro rfl
    rw [add_comm u x] at e
    obtain rfl := add_left_cancel e
    exact ne (Sym2.eq_swap ..)
  have c : y ≠ u := by
    rintro rfl
    rw [add_comm x y] at e
    obtain rfl := add_left_cancel e
    exact ne (Sym2.eq_swap ..)
  have d : y ≠ v := by rintro rfl; obtain rfl := add_right_cancel e; contradiction
  refine ⟨f x y, f u v, fun z _ => cap _ _ z, fun z _ => cap _ _ z, ?_, ?_⟩
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    unfold f
    split_ifs <;> grind
  change Green27.Half.Cost ∅ 0 (valOn P (f x y) - valOn P (f u v))
  rw [read (a := x) (b := y) (by simp [P]) (by simp [P]),
    read (a := u) (b := v) (by simp [P]) (by simp [P]), e, sub_self]
  exact Green27.Half.Cost.zero _ _

private lemma count {W X : Finset G}
    (loc : ∀ V ⊆ W, V.card ≤ 4 → Active V ∅ 0 → V ⊆ X) :
    W.card * (W.card+1) ≤ 2*(W+W).card + 2*X.card^2 := by
  let R := W.sym2 \ X.sym2
  have inj : Set.InjOn (value (G := G)) (R : Set (Sym2 G)) := by
    intro q hq r hr eq
    obtain ⟨qw, qx⟩ := mem_sdiff.mp hq
    obtain ⟨rw', _⟩ := mem_sdiff.mp hr
    clear hq hr
    induction q using Sym2.inductionOn with
    | _ x y =>
      induction r using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.mp qw
        obtain ⟨hu, hv⟩ := mk_mem_sym2_iff.mp rw'
        by_contra ne
        have sub : ({x,y,u,v} : Finset G) ⊆ W :=
          insert_subset hx (insert_subset hy (insert_subset hu (singleton_subset_iff.mpr hv)))
        have card : ({x,y,u,v} : Finset G).card ≤ 4 := by
          have := card_insert_le x ({y,u,v} : Finset G)
          have := card_insert_le y ({u,v} : Finset G)
          have := card_le_two (a := u) (b := v)
          omega
        have out := loc _ sub card (active_pair ne eq)
        exact qx (mk_mem_sym2_iff.mpr ⟨out (by simp), out (by simp)⟩)
  have sub : R.image value ⊆ W+W := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    induction q using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨a,b⟩ := mk_mem_sym2_iff.mp (mem_sdiff.mp hq).1
      exact add_mem_add a b
  have z : R.card ≤ (W+W).card := (card_image_of_injOn inj).ge.trans (card_le_card sub)
  have r : W.sym2.card ≤ R.card + X.sym2.card := card_le_card_sdiff_add_card
  have e : 2 ∣ (W.card+1)*W.card := by
    rcases (show 2 ∣ W.card ∨ 2 ∣ W.card+1 by omega) with h|h
    · exact dvd_mul_of_dvd_right h _
    exact dvd_mul_of_dvd_left h _
  have h := Nat.mul_le_mul_left 2 r
  rw [card_sym2, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel' e,
    Nat.mul_add, card_sym2, Nat.choose_two_right, Nat.add_sub_cancel] at h
  have u := Nat.mul_div_le ((X.card+1)*X.card) 2
  rcases Nat.eq_zero_or_pos X.card with t|t
  · rw [t] at h ⊢; norm_num at h ⊢; nlinarith only [h,z]
  nlinarith only [h,z,u,t]

/-- A budget for the translated relation alphabets. -/
def q (a k i : ℕ) := (a+1) * (1000000*k)^i

private lemma ways {r : ℕ} (hk : 10 ≤ k) (hb : 1 ≤ b)
    (hn : n ≤ 4*(2^k*b)) (hr : r ≤ 512) :
    log (Mixed.ways b (n*r)) ≤ 9*(b:ℝ)*k := by
  have f : 2*b+1+n*r ≤ Dyadic.B (k+12)*(2*b+1) := by
    have g := Nat.mul_le_mul_left n hr
    have v : b ≤ 2^k*b := Nat.le_mul_of_pos_left _ (by positivity)
    apply le_trans _ (Nat.mul_le_mul_left (Dyadic.B (k+12)) (show b ≤ 2*b+1 by omega))
    rw [Dyadic.B, pow_add, mul_right_comm]
    omega
  have bound : Mixed.ways b (n*r) ≤ 2^((k+12+2)*(2*b+1)) := by
    unfold Mixed.ways
    rw [← Nat.choose_symm_add]
    exact Dyadic.choose_bound f
  have le := log_le_log (Nat.cast_pos.mpr (ways_pos b (n*r))) (Nat.cast_le.mpr bound)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at le
  push_cast at le
  have u : (2:ℝ)*b+1 ≤ 3*b := by
    have : (1:ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have v : (k:ℝ)+12+2 ≤ 3*k := by
    have : (10:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply le.trans
  have g := mul_le_mul v u (by positivity) (by positivity)
  nlinarith only [g, mul_le_mul_of_nonneg_left l
    (show 0 ≤ ((k:ℝ)+12+2)*(2*(b:ℝ)+1) by positivity)]

/-- A small deficit in the logarithm of the digit image controls the
entire union of supports, uniformly in the auxiliary alphabet. -/
theorem sparse {W P : Finset G} {r d : ℕ} (hk : 10 ≤ k) (depth : d ≤ 8) (rad : r ≤ 256)
    (alphabet : P.card ≤ a+1) (sz : W.card ≤ 4*(2^k*(a+1)))
    (loss : W.card * log 3 - log (cube W 3).card ≤ 4*((a:ℝ)+1)) :
    ∃ X ⊆ W, X.card + (a+1) ≤ q a k d ∧ ∀ V ⊆ W, V.card ≤ d → Active V P r → V ⊆ X := by
  have z : q a k 0 = a+1 := by simp [q]
  rw [← z] at alphabet ⊢
  apply relation_cover W P d r (q a k) depth alphabet
  intro i hi
  have low : a+1 ≤ q a k i := Nat.le_mul_of_pos_right _ (by positivity)
  have n := sz.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (2^k) low))
  have w := ways (b := q a k i) (r := r+32*i) hk (by omega) n (by omega)
  have le : (a:ℝ)+1 ≤ q a k i := by exact_mod_cast low
  have g : q a k (i+1) = q a k i * (1000000*k) := by rw [q, pow_succ, ← Nat.mul_assoc, q]
  rw [g]
  push_cast
  have h : 10 ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith only [loss, le, w, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (q a k i)),
    Nat.cast_nonneg (α := ℝ) (q a k i)]

/-- Fix the requested denominator M first. The threshold k is independent
of the group, the letters and the auxiliary alphabet. -/
theorem uniform (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → ∀ W : Finset G, W.card ≤ 2*n →
      W.card * log 3 - log (cube W 3).card ≤ 4*((n:ℝ) / 2^k) →
      ∀ P : Finset G, P.card ≤ n / 2^k →
      ∃ X ⊆ W, M*X.card ≤ n ∧ ∀ V ⊆ W, V.card ≤ 8 → Active V P 256 → V ⊆ X := by
  filter_upwards [eventually_ge_atTop 10, eventually_ge_atTop M, Dyadic.exponential 1000000 9]
    with k hk large cap
  intro n big W size loss P small
  let a := n / 2^k
  have bound : a * 2^k ≤ n := Nat.div_mul_le_self _ _
  have pos : 1 ≤ a := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^k)).mpr (by simpa)
  have next : n ≤ 2^k*(a+1) := (Nat.lt_mul_div_succ n (by positivity : 0 < 2^k)).le
  have up : (n:ℝ) / 2^k ≤ (a:ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast next
  obtain ⟨X,sub,ct,loc⟩ := sparse (a := a) (W := W) (P := P) (r := 256) (d := 8) hk
    (by decide) le_rfl (by unfold a; omega) (by omega) (loss.trans (by linarith only [up]))
  refine ⟨X,sub,?_,loc⟩
  have cheap : 2*M*(1000000*k)^8 ≤ 2^k := by
    apply le_trans _ cap
    rw [pow_succ (1000000*k) 8, mul_comm ((1000000*k)^8)]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    M*X.card ≤ M*q a k 8 := Nat.mul_le_mul_left _ (by omega)
    _ ≤ M*(2*a*(1000000*k)^8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = a*(2*M*(1000000*k)^8) := by ring
    _ ≤ n := (Nat.mul_le_mul_left a cheap).trans bound

private lemma full_sparse [Fact p.Prime] {W : Finset (ZMod p)} (full : cube W 3 = univ)
    (hk : 10 ≤ k) (sz : W.card ≤ Nat.log 3 p + a) (lev : Nat.log 3 p < 2^(k+1)*(a+1)) :
    ∃ X ⊆ W, X.card + (a+1) ≤ q a k 4 ∧ ∀ V ⊆ W, V.card ≤ 4 → Active V ∅ 0 → V ⊆ X := by
  apply sparse hk (by decide) (by decide) (by simp)
  · have e : a+1 ≤ 2^k*(a+1) := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ, mul_right_comm] at lev
    omega
  rw [full, card_univ, ZMod.card]
  have logL : (Nat.log 3 p : ℝ) ≤ T p := by
    simpa only [Nat.cast_ofNat, logb, T] using natLog_le_logb p 3
  have l : 0 < log 3 := log_pos (by norm_num)
  have u : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have le : (W.card : ℝ) ≤ T p + a :=
    le_trans (by exact_mod_cast sz) (add_le_add_left logL _)
  have eq : T p * log 3 = log p := div_mul_cancel₀ _ l.ne'
  linarith only [mul_le_mul_of_nonneg_right le l.le, eq,
    mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) a), Nat.cast_nonneg (α := ℝ) a]

/-- No more than the displayed number of unordered pairs can be lost
to collisions, even when the substitutions are entirely arbitrary. -/
lemma full_count [Fact p.Prime] {W : Finset (ZMod p)} (full : cube W 3 = univ)
    (hk : 10 ≤ k) (sz : W.card ≤ Nat.log 3 p + a) (lev : Nat.log 3 p < 2^(k+1)) :
    W.card * (W.card+1) ≤ 2*(W+W).card + 2*(q a k 4)^2 := by
  obtain ⟨X, _, size, loc⟩ := full_sparse full hk sz
    (lev.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  exact (count loc).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show X.card ≤ q a k 4 by omega) 2)) _)

private lemma collisions {W X : Finset G} (x : G) (hx : x ∈ W)
    (loc : ∀ V ⊆ W, V.card ≤ 4 → Active V ∅ 0 → V ⊆ X) : partners W x ⊆ X := by
  intro y hy
  obtain ⟨yw, q, qw, e, ne⟩ := mem_filter.mp hy
  clear hy
  induction q using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨hu,hv⟩ := mk_mem_sym2_iff.mp qw
    have sub : ({x,y,u,v} : Finset G) ⊆ W :=
      insert_subset hx (insert_subset yw (insert_subset hu (singleton_subset_iff.mpr hv)))
    have card : ({x,y,u,v} : Finset G).card ≤ 4 := by
      have := card_insert_le x ({y,u,v} : Finset G)
      have := card_insert_le y ({u,v} : Finset G)
      have := card_le_two (a := u) (b := v)
      omega
    exact loc _ sub card (active_pair ne.symm e.symm) (by simp)

private lemma constants (L : ℕ) (h : 2^144 ≤ L) :
    L < 2^(144+1)*(L/2^144+1) ∧ 240000*q (L/2^144) 144 4 ≤ L := by
  unfold q
  norm_num
  omega

/-- A full ternary digit image and a fixed fractional size allowance suffice.
The number of collision partners no longer appears as a hypothesis. -/
theorem full_linear [Fact p.Prime] {W : Finset (ZMod p)} (full : cube W 3 = univ)
    (big : 2^144 ≤ Nat.log 3 p)
    (sz : W.card ≤ Nat.log 3 p + Nat.log 3 p / 2^144) (A : Finset (ZMod p)) :
    T p ^ 2 / 2 + T p / 2 ≤ (A.card : ℝ) + (missing W A).card := by
  obtain ⟨lev,cheap⟩ := constants _ big
  obtain ⟨X,_,small,loc⟩ := full_sparse full (by decide : 10 ≤ 144) sz lev
  apply cube_lower full (k := X.card) (fun x hx => card_le_card (collisions x hx loc))
  have h : 240000 * X.card ≤ Nat.log 3 p :=
    (Nat.mul_le_mul_left 240000 (by omega : X.card ≤ q (Nat.log 3 p / 2^144) 144 4)).trans cheap
  have logL : (Nat.log 3 p : ℝ) ≤ T p := by
    simpa only [Nat.cast_ofNat, logb, T] using natLog_le_logb p 3
  exact le_trans (by exact_mod_cast h) logL

/-- A single exception to ternary balance is allowed. The exceptional root
can be internal or external. Each missing sum costs at most one. -/
theorem one_exception [Fact p.Prime] {S : Finset (ZMod p)} {r : ZMod p}
    (two : 2 ≤ S.card) (moves : ∀ x ∈ S, x ≠ r → Good (insert r S) x)
    (big : 2^144 ≤ Nat.log 3 p)
    (sz : S.card ≤ Nat.log 3 p + Nat.log 3 p / 2^144) (A : Finset (ZMod p)) (t : ZMod p) :
    T p ^ 2 / 2 + T p / 2 ≤ (A.card : ℝ) + (((S+S).image (fun x => x+t)) \ A).card := by
  have ne : (S.erase r).Nonempty := by
    by_cases h : r ∈ S
    · rw [← card_pos, card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; exact card_pos.mp (by omega)
  have step : ∀ x ∈ S.erase r, Good (insert r (S.erase r)) x := by
    intro x hx
    obtain ⟨neq,mem⟩ := mem_erase.mp hx
    have e : insert r (S.erase r) = insert r S := by
      by_cases h : r ∈ S
      · rw [insert_erase h, insert_eq_of_mem h]
      rw [erase_eq_of_notMem h]
    rw [e]
    exact moves x mem neq
  obtain ⟨u,full⟩ := translated_cube ne (notMem_erase _ _) step
  let W := ((S.erase r).erase u).image fun x => x-u
  have sub : (S.erase r).erase u ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have le : W.card ≤ S.card := card_image_le.trans (card_le_card sub)
  let B := A.image fun x => x-t-u-u
  have h := full_linear full big (le.trans sz) B
  let Y := ((S+S).image (fun x => x+t)) \ A
  have miss : missing W B ⊆ Y.image (fun x => x-t-u-u) := by
    intro z hz
    simp only [missing, mem_filter] at hz
    obtain ⟨img,no,_⟩ := hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp img
    clear img
    induction q using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha,hb⟩ := mk_mem_sym2_iff.mp hq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      have eq : x+y+t-t-u-u = value s(x-u,y-u) := by
        change x+y+t-t-u-u = x-u+(y-u)
        abel
      have yes : x+y+t ∈ (S+S).image (fun x => x+t) :=
        mem_image.mpr ⟨_, add_mem_add (sub hx) (sub hy), rfl⟩
      exact mem_image.mpr ⟨_, mem_sdiff.mpr ⟨yes, fun hit =>
        no (mem_image.mpr ⟨_, hit, eq⟩)⟩, eq⟩
  have bm : B.card ≤ A.card := card_image_le
  have ym : (missing W B).card ≤ Y.card := (card_le_card miss).trans card_image_le
  exact h.trans (add_le_add (Nat.cast_le.mpr bm) (Nat.cast_le.mpr ym))

private lemma translate [Fact p.Prime] {S : Finset (ZMod p)}
    (two : 2 ≤ S.card) (bal : Second.IsTernaryBalanced S) :
    ∃ W : Finset (ZMod p), cube W 3 = univ ∧ W.card = S.card ∧
      (W+W).card ≤ (S+S).card := by
  obtain ⟨r, hr, t, ht, ne⟩ := one_lt_card.mp two
  have moves : ∀ x ∈ S.erase r, Good (insert r (S.erase r)) x := by
    rw [insert_erase hr]
    exact fun x hx => bal _ (erase_subset _ _ hx)
  obtain ⟨u, f⟩ := translated_cube (W := S.erase r)
    ⟨t, mem_erase.mpr ⟨ne.symm,ht⟩⟩ (notMem_erase _ _) moves
  let h := fun x : ZMod p => x-u
  refine ⟨S.image h, ?_, card_image_of_injective _ (fun x y e => by unfold h at e; exact sub_left_inj.mp e), ?_⟩
  · have sub : (S.erase r).erase u ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    apply eq_univ_of_forall
    intro x
    apply cube_mono (image_mono h sub) (by decide)
    rw [f]; exact mem_univ x
  · refine (card_le_card (t := (S+S).image (fun x => x-u-u)) ?_).trans card_image_le
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_, add_mem_add hc hd, by unfold h; abel⟩

/-- If the seed is short, the number of lost pair sums is smaller than
half the number of seed letters. -/
theorem little_loss [Fact p.Prime] {S : Finset (ZMod p)}
    (two : 2 ≤ S.card) (bal : Second.IsTernaryBalanced S)
    (hk : 10 ≤ k) (cap : 2 * (q a k 4)^2 ≤ 2^k)
    (sz : S.card ≤ Nat.log 3 p + a) (lo : 2^k ≤ Nat.log 3 p) (lev : Nat.log 3 p < 2^(k+1)) :
    S.card ^ 2 ≤ 2 * (S+S).card := by
  obtain ⟨W, full, c, s⟩ := translate two bal
  have b := full_count full hk (c ▸ sz : W.card ≤ Nat.log 3 p + a) lev
  have lim := cube_bound W 3
  rw [full, card_univ, ZMod.card] at lim
  have g : Nat.log 3 p ≤ W.card := by
    by_contra! bad
    have z := Nat.pow_log_le_self 3 (Fact.out : p.Prime).ne_zero
    exact (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) bad).not_ge (z.trans lim)
  rw [c] at b g
  rw [Nat.mul_add, Nat.mul_one, ← sq] at b
  omega

/-- A short seed pays at least T log₃(|D|/|B|) beyond T²/2 in the actual
sumset whenever the indicated substitutions are possible. -/
theorem price [Fact p.Prime] {S D B : Finset (ZMod p)}
    (two : 2 ≤ S.card) (bal : Second.IsTernaryBalanced S)
    (sq : S.card ^ 2 ≤ 2 * (S+S).card)
    (dn : D.Nonempty) (sub : D ⊆ S)
    (hit : ∀ x ∈ D, ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      u ∈ B ∧ x+x+x = u+v+w ∧ ¬(u=x ∧ v=x ∧ w=x)) :
    T p ^ 2 / 2 + T p * ((log D.card - log B.card) / log 3) ≤ ((S+S).card : ℝ) := by
  have pp := (Fact.out : p.Prime).pos
  have sm := Rotors.shared_digits S D B (card_pos.mp (by omega)) bal sub hit
  have d := card_pos.mpr dn
  have b : 0 < B.card := by
    obtain ⟨x,hx⟩ := dn
    obtain ⟨u, _, _, _, _, _, ub, _⟩ := hit x hx
    exact card_pos.mpr ⟨u, ub⟩
  have c := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos d pp)) (Nat.cast_le.mpr sm)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity)
    (by positivity), log_mul (by positivity) (by positivity), log_pow] at c
  have l : 0 < log 3 := log_pos (by norm_num)
  have a : T p + (log D.card - log B.card) / log 3 ≤ S.card := by
    rw [T, ← add_div, div_le_iff₀ l]
    linarith only [c]
  have f : 0 ≤ T p := div_nonneg (log_nonneg (by exact_mod_cast pp)) l.le
  have n : (S.card : ℝ) ^ 2 ≤ 2 * (S+S).card := by exact_mod_cast sq
  nlinarith only [n, mul_le_mul_of_nonneg_left a f, sq_nonneg ((S.card:ℝ)-T p)]

lemma ready (hk : 10 ≤ k) (cost : (2000000*k)^12 ≤ 2^k) :
    2 * (q (8 * (k+3)^2) k 4)^2 ≤ 2^k := by
  have u : 8*(k+3)^2+1 ≤ (1000000*k)^2 := by nlinarith
  have e : q (8*(k+3)^2) k 4 ≤ (1000000*k)^6 := by
    rw [q, show 6 = 2+4 by rfl, pow_add]
    exact Nat.mul_le_mul_right _ u
  apply le_trans _ cost
  rw [show 2000000*k = 2*(1000000*k) by ring, mul_pow]
  apply Nat.mul_le_mul (by decide : 2 ≤ 2^12)
  simpa only [← pow_mul] using Nat.pow_le_pow_left e 2

/-- Every sufficiently large prime, uniformly over seeds up to the size
bound of the first construction. No assumptions on their representations
other than weak ternary balance. -/
theorem eventually :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, ∀ S : Finset (ZMod p),
      2 ≤ S.card → Second.IsTernaryBalanced S →
      S.card ≤ Nat.log 3 p + 8 * (Nat.log 2 (Nat.log 3 p)+3)^2 →
      S.card^2 ≤ 2 * (S+S).card := by
  have grows : Tendsto (fun p : ℕ => Nat.log 2 (Nat.log 3 p)) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (3 ^ (2 ^ b))] with v h
    exact Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) h)
  rw [Fidelity.primesAtTop, eventually_inf_principal]
  filter_upwards [tendsto_atTop.mp grows 10, grows.eventually (Dyadic.exponential 2000000 12),
    eventually_ge_atTop 4] with v hk cap big hv
  have : Fact v.Prime := ⟨hv⟩
  have l : 1 ≤ Nat.log 3 v := Nat.le_log_of_pow_le (by decide) (by simpa using
    (show 3 ≤ v by omega))
  intro S two bal sz
  exact little_loss two bal hk (ready hk cap) sz
    (Nat.pow_log_le_self 2 (by omega)) (Nat.lt_pow_succ_log_self (by decide) _)

end
end Green27.Beat.Savings
