module

public import Beat.Order

@[expose] public section

/-!
# Joining the cycles of doubling

At the minimum r of each nonzero cycle of doubling modulo 2m+1,
interchange the two outputs r-1 and r. The minima are odd, so these
transpositions are disjoint. The cycle meeting r-1 has smaller minimum.
To prove the new permutation is transitive, take the largest r where
an invariant predicate distinguishes the two outputs. Going round the
old cycle of r shows that they must agree.
-/

namespace Green27.Beat

set_option Elab.async false
set_option maxHeartbeats 1000000

open Finset
open scoped Classical

noncomputable section

private def walk (f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => f (walk f x n)

private lemma walk_add (f : ℕ → ℕ) (x k t : ℕ) :
    walk f x (k+t) = walk f (walk f x k) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, walk, walk, ih]

private lemma front (f : ℕ → ℕ) (x t : ℕ) : walk f x (t+1) = walk f (f x) t := by
  rw [Nat.add_comm, walk_add]
  rfl

private lemma stays {f : ℕ → ℕ} {h : ℕ} (hf : ∀ i, i < h → f i < h)
    {x : ℕ} (hx : x < h) (n : ℕ) : walk f x n < h := by
  induction n with
  | zero => exact hx
  | succ n ih => exact hf _ ih

private lemma walk_inj {f : ℕ → ℕ} {h : ℕ} (hf : ∀ i, i < h → f i < h)
    (inj : ∀ i j, i < h → j < h → f i = f j → i = j)
    {x y : ℕ} (hx : x < h) (hy : y < h) (n : ℕ)
    (e : walk f x n = walk f y n) : x = y := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (inj _ _ (stays hf hx n) (stays hf hy n) e)

private lemma returns {f : ℕ → ℕ} {h : ℕ} (hf : ∀ i, i < h → f i < h)
    (inj : ∀ i j, i < h → j < h → f i = f j → i = j)
    {x : ℕ} (hx : x < h) : ∃ n, 0 < n ∧ n ≤ h ∧ walk f x n = x := by
  obtain ⟨i, hi, j, hj, ne, eq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (s := range (h+1)) (t := range h)
      (f := walk f x) (by simp) (fun n _ => mem_range.mpr (stays hf hx n))
  rw [mem_range] at hi hj
  have go (a b : ℕ) (lt : a < b) (le : b ≤ h) (e : walk f x a = walk f x b) :
      ∃ n, 0 < n ∧ n ≤ h ∧ walk f x n = x := by
    refine ⟨b-a, by omega, by omega, ?_⟩
    apply walk_inj hf inj (stays hf hx (b-a)) hx a
    rw [← walk_add, Nat.sub_add_cancel lt.le]
    exact e.symm
  rcases lt_or_gt_of_ne ne with l | l
  · exact go i j l (by omega) eq
  · exact go j i l (by omega) eq.symm

private def dbl (m i : ℕ) := if i ≤ m then 2*i else 2*i - (2*m+1)

private lemma dbl_lt (m i : ℕ) (hi : i < 2*m+1) : dbl m i < 2*m+1 := by
  unfold dbl
  split <;> omega

private lemma dbl_inj (m i j : ℕ) (_hi : i < 2*m+1) (_hj : j < 2*m+1)
    (e : dbl m i = dbl m j) : i = j := by
  unfold dbl at e
  split at e <;> split at e <;> omega

private def leader (m r : ℕ) : Prop :=
  0 < r ∧ r < 2*m+1 ∧ ∀ n, r ≤ walk (dbl m) r n

private lemma lead_bounds {m r : ℕ} (hr : leader m r) : r ≤ m ∧ r % 2 = 1 := by
  obtain ⟨n, hn, _, e⟩ := returns (dbl_lt m) (dbl_inj m) hr.2.1
  have b : r ≤ dbl m r := hr.2.2 1
  have c := hr.2.2 (n-1)
  have a := hr.1
  have upper := hr.2.1
  rw [show n = n-1+1 by omega, walk] at e
  rw [dbl] at b e
  split at b <;> split at e <;> omega

private lemma lead_one {m : ℕ} (hm : 4 ≤ m) : leader m 1 := by
  refine ⟨by decide, by omega, ?_⟩
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [walk, dbl]
    split <;> omega

private def exchange (m x : ℕ) :=
  if leader m x then x-1 else if leader m (x+1) then x+1 else x

private lemma ex_down {m x : ℕ} (hx : leader m x) : exchange m x = x-1 := by
  exact ite_eq_left hx

private lemma ex_up {m x : ℕ} (hx : leader m (x+1)) : exchange m x = x+1 := by
  have no : ¬leader m x := by
    intro h
    have := lead_bounds h
    have := lead_bounds hx
    omega
  rw [exchange, ite_eq_right no, ite_eq_left hx]

private lemma ex_lt (m x : ℕ) (hx : x < 2*m+1) : exchange m x < 2*m+1 := by
  unfold exchange
  split
  · omega
  split
  · rename_i h
    exact h.2.1
  · exact hx

private lemma ex_twice (m x : ℕ) : exchange m (exchange m x) = x := by
  by_cases h : leader m x
  · have e := Nat.sub_add_cancel h.1
    rw [ex_down h, ex_up (show leader m (x-1+1) by rwa [e]), e]
  by_cases k : leader m (x+1)
  · rw [ex_up k, ex_down k, Nat.add_sub_cancel]
  have e : exchange m x = x := by rw [exchange, ite_eq_right h, ite_eq_right k]
  rw [e, e]

private def nextRow (m i : ℕ) := exchange m (dbl m i)

private lemma next_lt (m i : ℕ) (hi : i < 2*m+1) : nextRow m i < 2*m+1 :=
  ex_lt m _ (dbl_lt m i hi)

private lemma next_inj (m i j : ℕ) (hi : i < 2*m+1) (hj : j < 2*m+1)
    (e : nextRow m i = nextRow m j) : i = j := by
  apply dbl_inj m i j hi hj
  unfold nextRow at e
  have := congrArg (exchange m) e
  rwa [ex_twice, ex_twice] at this

/-- An invariant predicate cannot distinguish any of the interchanged pairs. -/
private lemma pairs (m : ℕ) (P : ℕ → Prop)
    (inv : ∀ x, x < 2*m+1 → (P (nextRow m x) ↔ P x)) :
    ∀ r, leader m r → (P r ↔ P (r-1)) := by
  intro x hx
  by_contra bad
  let S := (range (2*m+1)).filter fun r => leader m r ∧ ¬(P r ↔ P (r-1))
  have ne : S.Nonempty := ⟨x, mem_filter.mpr ⟨mem_range.mpr hx.2.1, hx, bad⟩⟩
  let r := S.max' ne
  have mem : r ∈ S := S.max'_mem ne
  obtain ⟨hr, hb⟩ := (mem_filter.mp mem).2
  have higher (z : ℕ) (hz : r < z) (hzl : leader m z) : P z ↔ P (z-1) := by
    by_contra diff
    have h : z ∈ S := mem_filter.mpr ⟨mem_range.mpr hzl.2.1, hzl, diff⟩
    exact (not_le_of_gt hz) (le_max' S z h)
  have keep (z : ℕ) (hz : r < z) : P (exchange m z) ↔ P z := by
    unfold exchange
    split
    · rename_i l
      exact (higher z hz l).symm
    split
    · rename_i l
      exact higher (z+1) (by omega) l
    · exact Iff.rfl
  have along (n : ℕ) : P (walk (dbl m) r n) ↔ P r := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih =>
      rcases (hr.2.2 (n+1)).eq_or_lt with e | l
      · exact iff_of_eq (congrArg P e.symm)
      exact (keep _ l).symm.trans ((inv _ (stays (dbl_lt m) hr.2.1 n)).trans ih)
  obtain ⟨n, hn, _, e⟩ := returns (dbl_lt m) (dbl_inj m) hr.2.1
  have final := (inv _ (stays (dbl_lt m) hr.2.1 (n-1))).trans (along (n-1))
  rw [show n = n-1+1 by omega, walk] at e
  rw [nextRow, e, ex_down hr] at final
  exact hb final.symm

private lemma connected (m : ℕ) (P : ℕ → Prop) (zero : P 0)
    (inv : ∀ x, x < 2*m+1 → (P (nextRow m x) ↔ P x)) :
    ∀ r, r < 2*m+1 → P r := by
  have exchange_inv (x : ℕ) : P (exchange m x) ↔ P x := by
    unfold exchange
    split
    · rename_i l
      exact (pairs m P inv x l).symm
    split
    · rename_i l
      exact pairs m P inv (x+1) l
    · exact Iff.rfl
  have forward (x : ℕ) (hx : x < 2*m+1) : P (dbl m x) ↔ P x :=
    (exchange_inv _).symm.trans (inv x hx)
  intro x hx
  by_contra bad
  have ex : ∃ r, r < 2*m+1 ∧ ¬P r := ⟨x, hx, bad⟩
  let y := Nat.find ex
  have hy : y < 2*m+1 ∧ ¬P y := Nat.find_spec ex
  have py : 0 < y := by
    by_contra h
    exact hy.2 (by rwa [show y = 0 by omega])
  have along (n : ℕ) : ¬P (walk (dbl m) y n) := by
    induction n with
    | zero => exact hy.2
    | succ n ih => exact fun h => ih ((forward _ (stays (dbl_lt m) hy.1 n)).mp h)
  have lead : leader m y := ⟨py, hy.1, fun n =>
    Nat.find_min' ex ⟨stays (dbl_lt m) hy.1 n, along n⟩⟩
  have lower : ¬P (y-1) := fun h => hy.2 ((pairs m P inv y lead).mpr h)
  have l : y ≤ y-1 := Nat.find_min' ex ⟨by omega, lower⟩
  omega

private lemma reachable (m : ℕ) : ∀ i, i < 2*m+1 → ∃ n, walk (nextRow m) i n = 0 := by
  apply connected m (fun i => ∃ n, walk (nextRow m) i n = 0) ⟨0, rfl⟩
  intro x hx
  constructor
  · rintro ⟨n,e⟩
    exact ⟨n+1, (front _ _ _).trans e⟩
  · rintro ⟨n,e⟩
    obtain ⟨k, hk, _, eq⟩ := returns (next_lt m) (next_inj m) hx
    refine ⟨k+n-1, ?_⟩
    rw [← front, Nat.sub_add_cancel (by omega : 1 ≤ k+n), walk_add, eq]
    exact e

private def bit (m j : ℕ) : ℕ := if leader m (2*j+1) then 1 else 0

private lemma bit_zero {m : ℕ} (hm : 4 ≤ m) : bit m 0 = 1 :=
  ite_eq_left (lead_one hm)

private lemma bit_off {m j : ℕ} (h : m < 2*j+1) : bit m j = 0 :=
  ite_eq_right (fun g => not_le_of_gt h (lead_bounds g).1)

private lemma row_left (m j : ℕ) (hj : j ≤ m) :
    nextRow m j = 2*j + bit m j := by
  have no : ¬leader m (2*j) := by
    intro e
    have := lead_bounds e
    omega
  rw [nextRow, dbl, ite_eq_left hj, exchange, ite_eq_right no, bit]
  split <;> omega

private lemma row_right (m j : ℕ) (_hj : j < m) :
    nextRow m (m+1+j) = 2*j+1 - bit m j := by
  have no : ¬leader m (2*j+1+1) := by
    intro e
    have := lead_bounds e
    omega
  rw [nextRow, dbl, ite_eq_right (show ¬m+1+j ≤ m by omega),
    show 2*(m+1+j)-(2*m+1) = 2*j+1 by omega, exchange, ite_eq_right no, bit]
  split <;> omega

theorem orbit_exists (m : ℕ) (hm : 4 ≤ m) : Nonempty (Orbit m) := by
  let f := nextRow m
  let I := fun i => if hi : i < 2*m+1 then Nat.find (reachable m i hi) else 0
  have spec (i : ℕ) (hi : i < 2*m+1) : walk f i (I i) = 0 := by
    dsimp only [I]
    rw [dite_eq_left hi]
    exact Nat.find_spec (reachable m i hi)
  have minimal (i : ℕ) (hi : i < 2*m+1) (n : ℕ) (e : walk f i n = 0) : I i ≤ n := by
    dsimp only [I]
    rw [dite_eq_left hi]
    exact Nat.find_min' (reachable m i hi) e
  have iz : I 0 = 0 := Nat.eq_zero_of_le_zero (minimal 0 (by omega) 0 rfl)
  have ilt (i : ℕ) (hi : i < 2*m+1) : I i < 2*m+1 := by
    obtain ⟨n, hn, le, e⟩ := returns (next_lt m) (next_inj m) hi
    by_contra! bad
    have eq := spec i hi
    have b : n + (I i - n) = I i := by omega
    have t : walk f i (I i - n) = 0 := by
      have w : walk f i (n + (I i - n)) = 0 := by rw [b]; exact eq
      rw [walk_add, e] at w
      exact w
    have := minimal i hi _ t
    omega
  have inj (i j : ℕ) (hi : i < 2*m+1) (hj : j < 2*m+1) (eq : I i = I j) : i = j := by
    apply walk_inj (next_lt m) (next_inj m) hi hj (I i)
    exact (spec i hi).trans (by rw [eq]; exact (spec j hj).symm)
  have onto (j : ℕ) (hj : j < 2*m+1) : ∃ i, i < 2*m+1 ∧ I i = j := by
    have e : (range (2*m+1)).image I = range (2*m+1) := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact mem_range.mpr (ilt x (mem_range.mp hx))
      · exact (card_image_of_injOn (f := I) (s := range (2*m+1))
          (fun i hi j hj e => inj i j (mem_range.mp hi) (mem_range.mp hj) e)).ge
    have h : j ∈ (range (2*m+1)).image I := by rw [e]; exact mem_range.mpr hj
    simpa only [mem_image, mem_range] using h
  have step (i : ℕ) (hi : i < 2*m+1) (hn : I i ≠ 0) : I (f i) = I i - 1 := by
    have b : I i ≤ I (f i) + 1 :=
      minimal i hi _ ((front _ _ _).trans (spec _ (next_lt m i hi)))
    have e : walk f (f i) (I i - 1) = 0 := by
      rw [← front, Nat.sub_add_cancel (by omega : 1 ≤ I i)]
      exact spec i hi
    have c : I (f i) ≤ I i - 1 := minimal (f i) (next_lt m i hi) _ e
    omega
  refine ⟨⟨f, bit m, I, bit_zero hm, bit_off (by omega), bit_off (by omega),
    ?_, row_left m, row_right m, next_lt m, ilt, iz, ?_, inj, onto⟩⟩
  · intro j
    unfold bit
    split <;> decide
  · intro i hi
    split
    · rename_i hz
      have b : I (f i) < 2*m+1 := ilt _ (next_lt m i hi)
      by_contra bad
      obtain ⟨j,hj,eq⟩ := onto (I (f i)+1) (by omega)
      have e := step j hj (by omega)
      have ji : j = i := next_inj m _ _ hj hi
        (inj _ _ (next_lt m j hj) (next_lt m i hi) (by change I (f j) = I (f i); omega))
      rw [ji, hz] at eq
      omega
    · rename_i hn
      exact step i hi hn

end

end Green27.Beat
