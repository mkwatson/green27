/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Referee

@[expose] public section

/-! An exceptional row bound works even when the fixed input is near a letter.
The alternative to two recurring entries is a reappearing good neighbour
and an entry representing the shift. -/
namespace Green27.Referee
open Finset Half Cover Slots
open scoped Classical Pointwise
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I W S : Finset G} {m e r t : ℕ} {a b x y z l : G}

/-- A repeated actual entry, including all its possible positions. -/
def Probe (V P Q : Finset G) (r : ℕ) (x y z : G) :=
  ∀ s : Multiset G, s.card = 4 → (∀ a ∈ s, a ∈ V) → Cost P r (x+y+z-s.sum) →
    z ∈ s ∨ Cost Q (near r) x ∨
      (y ∈ s ∧ ∃ l ∈ V, Cost Q (near r) (x-l) ∧ (l ≠ 0 → l ∈ s))

lemma Tests.probe (H : Tests A V Y P D Q B e r m) (hx : x ∈ targets A V) :
    ∃ f : G → Finset G, (∀ y ∈ Y, (f y).card ≤ misses m) ∧
      ∀ y ∈ Y, ∀ z ∈ Y, z ∉ f y → y ∉ f z → y ≠ z ∧ Probe V P Q r x y z := by
  obtain ⟨F, sz, h⟩ := Slots.two H.dq (H.two x hx)
  have h4 := H.four x hx
  unfold Matches at h4
  choose! L size test using h4
  let C := Y.filter fun y => ¬Avoid Q (2*(2*r+5)+5) F y
  let U y := Y.filter fun z => ¬Avoid D (2*r+5) (L y) z
  let f y := insert y (C ∪ U y)
  have sC : C.card ≤ width m :=
    (excluded F H.good fun a ha => (H.iso a ha).down H.qb (by unfold outer; omega)).trans sz
  have sU (y) (hy : y ∈ Y) : (U y).card ≤ (2*m+1)^4 :=
    (excluded (L y) H.good fun a ha =>
      (H.iso a ha).down (H.dq.trans H.qb) (by unfold outer; omega)).trans (size _ (H.good hy))
  refine ⟨f, fun y hy => (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add sC (sU y hy))) _),
    fun y hy z hz out out' => ⟨fun h => out (h ▸ mem_insert_self _ _), ?_⟩⟩
  intro s hs sub eq
  have ev : Avoid Q (2*(2*r+5)+5) F y := Classical.byContradiction
    fun hn => out' (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hy, hn⟩)))
  rcases test y (H.good hy) z (H.good hz) s hs sub eq with
    ⟨i, hi, ei⟩|⟨i, hi, ci⟩|⟨w, ws, wl, ew⟩
  · exact (out (mem_insert_of_mem (mem_union_right _
      (mem_filter.mpr ⟨hz, fun g => g i hi ei⟩)))).elim
  · exact .inl (by rwa [(H.iso _ hz _ (sub _ hi)
      (ci.up (H.dq.trans H.qb) (by unfold outer; omega)))])
  right
  have pad' : ∃ a ∈ V, ∃ b ∈ V, w.sum = a+b ∧ (a ≠ 0 → a ∈ s) ∧ (b ≠ 0 → b ∈ s) := by
    have bound : w.card ≤ 2 := by omega
    interval_cases hh : w.card
    · rw [Multiset.card_eq_zero.mp hh]
      exact ⟨_, H.zero, _, H.zero, by simp⟩
    · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.mp hh
      have hi : i ∈ s := Multiset.mem_of_le ws (by simp)
      exact ⟨i, sub _ hi, _, H.zero, by simp [hi]⟩
    obtain ⟨i, j, rfl⟩ := Multiset.card_eq_two.mp hh
    have hi : i ∈ s := Multiset.mem_of_le ws (by simp)
    have hj : j ∈ s := Multiset.mem_of_le ws (by simp)
    exact ⟨_, sub _ hi, _, sub _ hj, by simp [hi, hj]⟩
  obtain ⟨a, ha, b, hb, eq, aa, bb⟩ := pad'
  rw [eq] at ew
  rcases h y (H.good hy) ev _ ha _ hb ew with zero|⟨i, j⟩|⟨i, j⟩
  · exact .inl (zero.up Subset.rfl (by unfold near; omega))
  · have e := H.iso y hy a ha (i.up H.qb (by unfold outer; omega))
    exact .inr ⟨e.symm ▸ aa (e ▸ H.nz _ hy), _, hb, j, bb⟩
  · have e := H.iso y hy b hb (i.up H.qb (by unfold outer; omega))
    exact .inr ⟨e.symm ▸ bb (e ▸ H.nz _ hy), _, ha, j, aa⟩

lemma Tests.typical (H : Tests A V Y P D Q B e r m) (hx : x ∈ targets A V)
    (far : Avoid Q (near r) V x) :
    ∃ f : G → Finset G, (∀ y ∈ Y, (f y).card ≤ misses m) ∧
      ∀ y ∈ Y, ∀ z ∈ Y, z ∉ f y → y ∉ f z → y ≠ z ∧ Typical V P r x y z := by
  obtain ⟨f, c, h⟩ := H.probe hx
  have get (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) (o : z ∉ f y) (o' : y ∉ f z)
      (s : Multiset G) (hs : s.card = 4) (sub : ∀ a ∈ s, a ∈ V)
      (eq : Cost P r (x+y+z-s.sum)) : z ∈ s := by
    rcases (h y hy z hz o o').2 s hs sub eq with g|g|⟨_, i, hi, u, _⟩
    · exact g
    · exact (far _ H.zero (by rwa [sub_zero])).elim
    exact (far i hi u).elim
  refine ⟨_, c, fun y hy z hz o o' =>
    ⟨(h y hy z hz o o').1, fun s hs sub eq => ⟨?_, get _ hy _ hz o o' s hs sub eq⟩⟩⟩
  exact get _ hz _ hy o' o s hs sub (by rwa [add_right_comm])

lemma Typical.down (h : Slots.Typical V P r x y z) (le : t ≤ r) :
    Slots.Typical V P t x y z :=
  fun s hs sub eq => h s hs sub (eq.up Subset.rfl le)

/-- A changed rule follows from a short representation of 3a. -/
lemma short3 (zero : 0 ∈ V) (ne : a ≠ 0) (hx : x ∈ V) (hy : y ∈ V)
    (f : Cost Q t (a+a+a-(x+y))) : Rule V Q 3 t a := by
  refine ⟨_, zero, ne.symm, x+y, ?_, ?_⟩
  · change x+y ∈ (2:ℕ) • V
    rw [two_nsmul]
    exact add_mem_add hx hy
  rw [show (3:ℕ) • a = a+a+a by rw [show (3:ℕ)=2+1 by rfl, succ_nsmul, two_nsmul], zero_add]
  exact f

lemma change3 (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (f : Cost Q t (a+a+a-(x+y+z))) (n : ¬(x=a ∧ y=a ∧ z=a)) : Rule V Q 3 t a := by
  have step (i j k : G) (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V)
      (ne : i ≠ a) (eq : x+y+z=i+(j+k)) : Rule V Q 3 t a := by
    refine ⟨_, hi, ne, j+k, ?_, ?_⟩
    · change j+k ∈ (2:ℕ) • V
      rw [two_nsmul]
      exact add_mem_add hj hk
    rwa [show (3:ℕ) • a=a+a+a by rw [show (3:ℕ)=2+1 by rfl, succ_nsmul, two_nsmul], ← eq]
  by_cases p : x=a
  · by_cases q : y=a
    · exact step _ _ _ hz hx hy (fun r => n ⟨p, q, r⟩) (by abel)
    exact step _ _ _ hy hx hz q (by abel)
  exact step _ _ _ hx hy hz p (by abel)

lemma Tests.loop (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (ha : a ∈ Y) (occ : occupied A P e (a+a))
    (big : (2*m+1)^4 < (neighbors A P Y e a).card) :
    Rule V Q 3 (near r) a := by
  have av := H.good ha
  obtain ⟨F, sz, match4⟩ := H.four _ (target_pair av av) _ av
  have sub : neighbors A P Y e a ⊆ Y := filter_subset _ _
  have few := (excluded (t := 2*r+5) F (sub.trans H.good)
    (fun i hi => (H.iso _ (sub hi)).down (H.dq.trans H.qb) (by unfold outer; omega))).trans sz
  obtain ⟨y, hy, yo⟩ := exists_mem_notMem_of_card_lt_card (few.trans_lt big)
  have free : Avoid D (2*r+5) F y :=
    Classical.byContradiction fun h => yo (mem_filter.mpr ⟨hy, h⟩)
  obtain ⟨i, hi, j, hj, k, hk, l, hl, eq, _, _, ne⟩ := ex _ _ occ (mem_filter.mp hy).2
  have f : Cost P r (a+a+a+y-(i+j+(k+l))) := by
    rw [add_assoc (a+a) a y]
    exact eq.up Subset.rfl H.le
  have use := match4 y (H.good (sub hy)) {i, j, k, l} (by simp) (by simp [hi, hj, hk, hl])
    (by simpa [add_assoc] using f)
  have solve (u v w : G) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
      (g : i+j+(k+l) = y+(u+v+w))
      (ng : u=a → v=a → w=a → False) : Rule V Q 3 (near r) a := by
    apply change3 hu hv hw _ (by tauto)
    convert f.up H.pq (show r ≤ near r by unfold near; omega) using 1
    rw [g]; abel
  rcases use with ⟨u, hu, ef⟩|⟨u, hu, ef⟩|⟨w, ws, wl, ew⟩
  · exact (free u hu ef).elim
  · have yu := H.iso y (sub hy) u (by simp at hu; grind)
      (ef.up (H.dq.trans H.qb) (by unfold outer; omega))
    subst u
    simp at hu
    rcases hu with h|h|h|h
    · subst i
      exact solve _ _ _ hj hk hl (by abel)
          (by rintro rfl rfl rfl; exact ne (.inr ⟨add_comm _ _, rfl⟩))
    · subst j
      exact solve _ _ _ hi hk hl (by abel) (by rintro rfl rfl rfl; exact ne (.inr ⟨rfl, rfl⟩))
    · subst k
      exact solve _ _ _ hi hj hl (by abel)
          (by rintro rfl rfl rfl; exact ne (.inl ⟨rfl, add_comm _ _⟩))
    subst l
    exact solve _ _ _ hi hj hk (by abel) (by rintro rfl rfl rfl; exact ne (.inl ⟨rfl, rfl⟩))
  obtain ⟨u, hu, v, hv, h⟩ := Slots.pad H.zero (by omega : w.card ≤ 2)
    (fun i hi' => by have := Multiset.mem_of_le ws hi'; simp at this; grind)
  rw [h] at ew
  exact short3 H.zero (H.nz a ha) hu hv (ew.up H.dq (by unfold near; omega))

end
end Green27.Referee
