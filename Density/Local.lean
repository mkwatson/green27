module
public import Density.Flow

@[expose] public section
/-!
# Local comparison by deleting boundary rows
-/
namespace Green27.Term.Walk
open Matrix Finset
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V] (w : Walk V)
variable {A R : Finset V} {i j x y : V}

lemma Fle (hy : y ∈ A) (x : V) : w.F A y x ≤ 1 :=
  (single_le_sum (f := fun i => w.F A i x) (fun _ h => w.F_nn h x) hy).trans_eq
    (w.F_sum ⟨y,hy⟩ x)

lemma Kle (hy : y ∈ A) (x : V) : w.K A y x ≤ 1 :=
  (single_le_sum (f := fun i => w.K A i x) (fun _ h => w.K_nn h x) hy).trans_eq
    (w.K_sum ⟨y,hy⟩ x)

/-- Comparing two boundary problems by their values on the union. -/
lemma err (ne : R.Nonempty) (hy : y ∈ A) (off : ∀ i ∈ A, i ∉ R) (x : V) :
    |w.K A y x - ∑ z ∈ R, w.F R z x * w.F A y z| ≤
      ∑ z ∈ A, w.av (w.H R z) x := by
  let u := w.F A y
  let v := fun i => ∑ z ∈ R, w.F R z i * u z
  let b := fun i => ∑ z ∈ A, w.H R z i
  have vn (i) : 0 ≤ v i := sum_nonneg fun z h => mul_nonneg (w.F_nn h i) (w.F_nn hy z)
  have vl (i) : v i ≤ 1 := by
    rw [← w.F_sum ne i]
    exact sum_le_sum fun z h => mul_le_of_le_one_right (w.F_nn h _) (w.Fle hy _)
  have hv (i) (m : i ∉ R) : v i = w.av v i := by
    unfold v
    rw [w.av_sum R (fun j z => w.F R j z * u j)]
    apply sum_congr rfl
    intro j hj
    rw [w.F_off hj m]
    unfold K av
    ring
  have hb (i) (m : i ∉ R) (n : i ∉ A) : b i = w.av b i := by
    unfold b
    rw [w.av_sum A (w.H R)]
    exact sum_congr rfl fun j hj => w.Hhar m (by rintro rfl; contradiction)
  have aux (s : ℝ) (hs : s = 1 ∨ s = -1) (i) : s * (u i - v i) ≤ b i := by
    apply w.compare (fun j => s * (u j - v j)) b (ne.mono (subset_union_left (s₂ := A)))
    · intro j hj
      rcases mem_union.mp hj with h|h
      · have e : v j = u j := by simp [v,w.F_on h,ite_mul,h]
        rw [e,sub_self,mul_zero]
        exact sum_nonneg fun _ _ => w.Hnn _ _
      have z : 1 ≤ b j := by
        exact (w.Hself (R := R) j).symm.le.trans
          (single_le_sum (f := fun k => w.H R k j) (fun _ _ => w.Hnn _ _) h)
      have a : 0 ≤ u j := w.F_nn hy _
      have c : u j ≤ 1 := w.Fle hy _
      rcases hs with rfl|rfl <;> linarith [vn j,vl j]
    intro j hj
    obtain ⟨m,n⟩ := not_or.mp (mt mem_union.mpr hj)
    have hu : u j = w.av u j := w.F_off hy n
    rw [hb j m n,sub_self]
    conv_lhs => lhs; rw [hu,hv j m]
    unfold av
    exact le_of_eq (by ring)
  have res (s : ℝ) (hs : s = 1 ∨ s = -1) :
      s * (w.av u x - v x) ≤ ∑ z ∈ A, w.av (w.H R z) x := by
    have e : s * (w.av u x - w.av v x) ≤ w.av b x := by
      unfold av
      linarith [aux s hs (w.f x),aux s hs (w.g x),aux s hs (w.h x)]
    unfold b at e
    rw [w.av_sum A (w.H R)] at e
    by_cases m : x ∈ R
    · have a : x ∉ A := fun h => off x h m
      have c : v x = u x := by simp [v,w.F_on m,ite_mul,m]
      have d : u x = w.av u x := w.F_off hy a
      rw [c,← d,sub_self,mul_zero]
      apply sum_nonneg
      intro z _
      exact w.K_nn (mem_insert_self z R) x
    rw [hv x m]
    exact e
  change |w.av u x - v x| ≤ _
  exact abs_le.mpr ⟨by linarith [res (-1) (Or.inr rfl)],by simpa using res 1 (Or.inl rfl)⟩

def distR (R : Finset V) (x y : V) := ∑ z ∈ R, |w.F R z x - w.F R z y|

lemma tri (R : Finset V) (x y z : V) : w.distR R x z ≤ w.distR R x y + w.distR R y z := by
  unfold distR
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

lemma sym (R : Finset V) (x y : V) : w.distR R x y = w.distR R y x :=
  sum_congr rfl fun _ _ => abs_sub_comm _ _

lemma self (R : Finset V) (x : V) : w.distR R x x = 0 := by simp [distR]

lemma near (ne : R.Nonempty) (hy : y ∈ A) (off : ∀ i ∈ A, i ∉ R)
    {t : ℝ} (rare : ∀ i ∈ A, ∀ j ∈ A, w.av (w.H R j) i ≤ t)
    (hi : i ∈ A) (hj : j ∈ A) :
    w.K A y i ≤ w.K A y j + w.distR R i j + 2 * A.card * t := by
  have b (x) (hx : x ∈ A) :
      |w.K A y x - ∑ z ∈ R, w.F R z x * w.F A y z| ≤ (A.card:ℝ)*t := by
    refine (w.err ne hy off x).trans ?_
    simpa [nsmul_eq_mul] using sum_le_card_nsmul A
      (fun z => w.av (w.H R z) x) t (rare x hx)
  have e : (∑ z ∈ R, w.F R z i * w.F A y z) - (∑ z ∈ R, w.F R z j * w.F A y z)
      ≤ w.distR R i j := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro z _
    rw [← sub_mul]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (w.F_nn hy z)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (w.Fle hy z))
  linarith [(abs_le.mp (b i hi)).2,(abs_le.mp (b j hj)).1]

lemma cost (ne : A.Nonempty) {a e : ℝ} (he : 0 ≤ e)
    (lo : ∀ x, a ≤ w.q x)
    (close : ∀ B ⊆ A, ∀ x ∈ B, ∀ y ∈ B, w.K B y x ≤ w.K B y y + e) :
    (A.card:ℝ) * (a - (A.card:ℝ)*e) ≤ w.D A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨x,hx⟩ := ne
    by_cases s : A = {x}
    · subst A; simp only [card_singleton,Nat.cast_one,one_mul]; exact (sub_le_self _ he).trans (lo x)
    obtain ⟨z,hz,t⟩ := A.exists_max_image (fun y => w.K A y x) ⟨x,hx⟩
    have c : 1 ≤ (A.card:ℝ) * (w.K A z z + e) := by
      rw [← w.K_sum ⟨x,hx⟩ x]
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul A (fun y => w.K A y x)
        (w.K A z z + e) (fun y hy => (t y hy).trans (close A Subset.rfl x hx z hz))
    have big : 1 < A.card := by
      by_contra! small
      have eq := card_le_one.mp small
      exact s (eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => eq y hy x hx⟩)
    have pos : 1 < (A.card:ℝ) := by exact_mod_cast big
    have l := ih _ (erase_ssubset hz) (card_pos.mp (by rw [card_erase_of_mem hz]; omega))
      (fun B h => close B (h.trans (erase_subset _ _)))
    rw [w.drop hz,card_erase_of_mem hz,Nat.cast_sub (by omega),Nat.cast_one] at l
    obtain ⟨d,u⟩ := w.rangeD (show A.Nonempty from ⟨x,hx⟩)
    have v := mul_le_mul_of_nonneg_left c d.le
    have y := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) A.card)
    have k := mul_le_mul_of_nonneg_left u (show 0 ≤ (A.card:ℝ)*e by positivity)
    have j : (2:ℝ) ≤ A.card := by exact_mod_cast big
    apply le_of_mul_le_mul_left _ (sub_pos.mpr pos)
    linarith only [v,y,k,mul_nonneg (sub_nonneg.mpr j) (show 0 ≤ (A.card:ℝ)*e by positivity)]

/-- Among M nearby vertices, one pair communicates before hitting R. -/
theorem pair (ne : R.Nonempty) {a h r : ℝ} {m : ℕ} (_ha : 0 < a) (hh : 0 < h)
    (hr : 0 < r) (large : 2 < (m:ℝ)*a) (small : (m:ℝ)*(r+2*m*h) ≤ a/2)
    (lo : ∀ x, a ≤ w.q x) (few : ∀ x ∉ R, w.ret R x < h)
    (size : A.card = m) (off : ∀ i ∈ A, i ∉ R)
    (diam : ∀ i ∈ A, ∀ j ∈ A, w.distR R i j ≤ r) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ h ≤ w.H R y x := by
  by_contra! no
  have n : A.Nonempty := card_pos.mp (by rw [size]; by_contra! b; simp [Nat.eq_zero_of_le_zero b] at large; linarith)
  have c : ∀ B ⊆ A, ∀ x ∈ B, ∀ y ∈ B, w.K B y x ≤ w.K B y y + (r+2*m*h) := by
    intro B sub x hx y hy
    have v (i) (hi : i ∈ B) (j) (hj : j ∈ B) : w.av (w.H R j) i ≤ h := by
      by_cases e : i = j
      · subst j; exact (few i (off i (sub hi))).le
      rw [← w.Hhar (off i (sub hi)) e]
      exact (no i (sub hi) j (sub hj) e).le
    have t : (B.card:ℝ) ≤ m := by exact_mod_cast (card_le_card sub).trans_eq size
    linarith [w.near ne hy (fun i hi => off i (sub hi)) v hx hy,
      diam x (sub hx) y (sub hy),mul_le_mul_of_nonneg_right t hh.le]
  have v := (w.cost n (by positivity) lo c).trans (w.rangeD n).2
  rw [size] at v
  nlinarith only [large,v,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) m)]

end
end Green27.Term.Walk
