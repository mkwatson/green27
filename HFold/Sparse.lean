/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Probe
public import HFold.EdgeCount

@[expose] public section

/-! The branch where the minimum-degree vertex has many non-neighbors.
All bounds are in counts of letters, including the loss in the missing-entry test. -/
namespace Green27.Referee
open Finset Half Cover Slots
open scoped Classical Pointwise
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 550000
set_option Elab.async false
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I W S : Finset G} {m e r t : ℕ} {a b x y z l : G}

-- Version of Slots.regroup requiring membership only for the given outputs.
lemma entries (good : G → G → Prop) (swap : ∀ i j, good i j → good j i)
    (ne : y ≠ z)
    {i j k l : G} (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V) (hl : l ∈ V)
    (h : y ∈ ({i, j, k, l} : Multiset G) ∧ z ∈ ({i, j, k, l} : Multiset G))
    (e : Cost P r (x+y+z-(i+j+(k+l)))) (ok : good (i+j) (k+l)) :
    ∃ u ∈ V, ∃ v ∈ V, Cost P r (x-(u+v)) ∧
      (good (y+z) (u+v) ∨ good (y+u) (z+v)) := by
  simp at h
  have step (u v w : G) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
      (mem : z=u ∨ z=v ∨ z=w) (g : good (y+u) (v+w))
      (f : Cost P r (x+y+z-(y+u+(v+w)))) :
      ∃ u ∈ V, ∃ v ∈ V, Cost P r (x-(u+v)) ∧
        (good (y+z) (u+v) ∨ good (y+u) (z+v)) := by
    rcases mem with h|h|h
    · subst u
      exact ⟨_, hv, _, hw, by convert f using 1; abel, .inl g⟩
    · subst v
      exact ⟨_, hu, _, hw, by convert f using 1; abel, .inr g⟩
    subst w
    exact ⟨_, hu, _, hv, by convert f using 1; abel, .inr (by rwa [add_comm z v])⟩
  obtain ⟨hy, hz⟩ := h
  rcases hy with h|h|h|h
  · subst i
    exact step j k l hj hk hl (by grind) ok e
  · subst j
    exact step i k l hi hk hl (by grind) (by rwa [add_comm y i]) (by rwa [add_comm y i])
  · subst k
    exact step l i j hl hi hj (by grind) (swap _ _ ok) (by convert e using 1; abel)
  subst l
  exact step k i j hk hi hj (by grind) (by rw [add_comm y k]; exact swap _ _ ok)
    (by convert e using 1; abel)

def skip (A P I : Finset G) (e : ℕ) (F : Finset G) :=
  F ∪ (F ∩ I).biUnion (neighbors A P I e)

lemma skip_bound {F : Finset G} (thin : ∀ i ∈ I, (neighbors A P I e i).card ≤ t) :
    (skip A P I e F).card ≤ F.card*(t+1) := by
  have u := card_biUnion_le_card_mul (F ∩ I) (neighbors A P I e) t
    (fun i hi => thin _ (mem_inter.mp hi).2)
  apply (card_union_le _ _).trans
  rw [Nat.mul_succ, add_comm (F.card*t)]
  exact Nat.add_le_add_left (u.trans (Nat.mul_le_mul_right _ (card_le_card inter_subset_left))) _

lemma clear {F : Finset G} (avoid : y ∉ skip A P I e F) (hy : y ∈ I)
    (ha : a ∈ F) (ha' : a ∈ I) : ¬occupied A P e (y+a) :=
  fun h => avoid (mem_union_right _ (mem_biUnion.mpr
    ⟨a, mem_inter.mpr ⟨ha, ha'⟩, mem_filter.mpr ⟨hy, by rwa [add_comm]⟩⟩))

def Hard (V Q I : Finset G) (r : ℕ) (z : G) :=
  ∀ i ∈ V \ I, ∀ j ∈ V \ I, ¬Cost Q (nextRad r) (z-(i+j))

/-- S is any set of test neighbors in I. Outside the small exceptional
neighborhoods, a missing entry forces a reduction of that entry to W+W. -/
def cost (m t : ℕ) := misses m + t + (t+t)*(2*m+1)
def budget (m t : ℕ) := (2*m+2)*(t+1) + 2*cost m t

lemma Tests.missing (H : Tests A V Y P D Q B e r m) (_ay : a ∈ Y)
    (sub : I ⊆ Y) (hy : y ∈ I) (_hz : z ∈ I)
    (pr : Probe V P Q r (a+a) y z) (nz : ¬Cost Q (near r) (a+a))
    (hard : Hard V Q I r z ∨ Avoid Q (near r) V (a+a))
    {F : Finset G}
    (incl : ∀ l ∈ V, Cost Q (near r) (a+a-l) → l ∈ I ∧ l ∈ F)
    (cl : y ∉ skip A P I e F)
    (un : ∀ i ∈ I, (occupied A P e (y+i) ∨ ∃ l ∈ I ∩ F, occupied A P e (l+i)) →
      ∀ j ∈ V, ¬Cost Q (nextRad r) (z-(i+j)))
    {i j k u : G} (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V) (hu : u ∈ V)
    (eq : Cost P r (a+a+y+z-(i+j+(k+u)))) (o : occupied A P e (i+j))
    (o' : occupied A P e (k+u)) : z ∈ ({i, j, k, u} : Multiset G) := by
  rcases pr {i, j, k, u} (by simp) (by simp [hi, hj, hk, hu]) (by simpa [add_assoc] using eq)
    with h|h|⟨mem, l, lv, el, ml⟩
  · exact h
  · exact (nz h).elim
  have red := hard.resolve_right fun f => f _ lv el
  obtain ⟨li, lf⟩ := incl l lv el
  have ne : y ≠ l := fun eq => cl (mem_union_left _ (eq.symm ▸ lf))
  have lo := ml (H.nz l (sub li))
  let good := fun s t => occupied A P e s ∧ occupied A P e t
  have eq' : Cost P r (a+a-l+z+y+l-(i+j+(k+u))) := by
    rwa [show a+a-l+z+y+l=a+a+y+z by abel]
  obtain ⟨b, hb, c, hc, eg, g⟩ := entries good (fun _ _ h => h.symm) ne hi hj hk hu
    ⟨mem, lo⟩ eq' ⟨o, o'⟩
  exfalso
  have occ := g.resolve_left (fun h => clear cl hy lf li h.1)
  have f : Cost Q (nextRad r) (z-(b+c)) := by
    have tmp := (eg.up H.pq le_rfl).minus el
    rwa [show a+a-l+z-(b+c)-(a+a-l)=z-(b+c) by abel] at tmp
  have bn : b ∉ I := fun bi => un _ bi (.inl occ.1) _ hc f
  have cn : c ∉ I := fun ci => un _ ci (.inr ⟨l, mem_inter.mpr ⟨li, lf⟩, occ.2⟩) _ hb
    (by rwa [add_comm c b])
  exact red _ (mem_sdiff.mpr ⟨hb, bn⟩) _ (mem_sdiff.mpr ⟨hc, cn⟩) f

lemma Tests.sparse (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (ay : a ∈ Y) (sub : I ⊆ Y) (thin : ∀ i ∈ I, (neighbors A P I e i).card ≤ t)
    (si : S ⊆ I) (big : budget m t < S.card)
    (adj : ∀ y ∈ S, occupied A P e (a+y))
    (hard : ∀ z ∈ S, Hard V Q I r z ∨ Avoid Q (near r) V (a+a)) :
    Rule (V \ I) B 2 (outer r) a := by
  have av := H.good ay
  have ax : a+a ∈ targets A V := target_pair av av
  have zero : 0 ∈ V \ I := mem_sdiff.mpr ⟨H.zero, fun h => H.nz _ (sub h) rfl⟩
  by_contra bad
  have nz : ¬Cost B (outer r) (a+a) := fun f =>
    bad (pair_of_near zero (H.nz a ay) zero (by rwa [sub_zero]))
  have nz' : ¬Cost Q (near r) (a+a) :=
    fun f => nz (f.up H.qb (by unfold near outer; omega))
  let F := V.filter fun l => Cost Q (near r) (a+a-l)
  have incl (l) (hl : l ∈ V) (f : Cost Q (near r) (a+a-l)) : l ∈ I ∧ l ∈ F := by
    refine ⟨Classical.byContradiction fun no => bad ?_, mem_filter.mpr ⟨hl, f⟩⟩
    exact pair_of_near zero (H.nz a ay) (mem_sdiff.mpr ⟨hl, no⟩)
      (f.up H.qb (by unfold near outer; omega))
  have sz : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨iv, fi⟩ := mem_filter.mp hi
    obtain ⟨jv, fj⟩ := mem_filter.mp hj
    have eq := fj.minus fi
    rw [sub_sub_sub_cancel_left] at eq
    exact H.iso _ (sub (incl _ iv fi).1) _ jv (eq.up H.qb (by unfold outer near; omega))
  obtain ⟨L, _, lc, list⟩ := H.list ax nz
  obtain ⟨f, cf, probe⟩ := H.probe ax
  have sp (u) (hu : u ∈ I) := H.summands (sub hu)
  choose! T ct force using sp
  let M := (I ∩ F).biUnion (neighbors A P I e)
  let Z (y) := neighbors A P I e y ∪ M
  let R (y) := (f y ∪ neighbors A P I e y) ∪ (Z y).biUnion T
  have mz : M.card ≤ t := by
    apply (card_biUnion_le_card_mul (I ∩ F) (neighbors A P I e) t
      (fun i hi => thin _ (mem_inter.mp hi).1)).trans
    simpa using Nat.mul_le_mul_right t ((card_le_card inter_subset_right).trans
      (show F.card ≤ 1 from sz) : (I ∩ F).card ≤ 1)
  have size (y) (hy : y ∈ I) : (R y).card ≤ cost m t := by
    have zy : Z y ⊆ I := union_subset (filter_subset _ _) (biUnion_subset.mpr
      (fun _ _ => filter_subset _ _))
    have cz : (Z y).card ≤ t+t := (card_union_le _ _).trans (Nat.add_le_add (thin _ hy) mz)
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (cf _ (sub hy)) (thin _ hy))) ?_)
    exact (card_biUnion_le_card_mul (Z y) T (2*m+1) (fun i hi => ct i (zy hi))).trans
      (Nat.mul_le_mul_right _ cz)
  let E := skip A P I e (F ∪ L)
  have ce : E.card ≤ (2*m+2)*(t+1) := (skip_bound thin).trans (Nat.mul_le_mul_right _
    ((card_union_le _ _).trans (by omega)))
  have large : 2*cost m t < (S \ E).card := by
    have := card_le_card (show S ⊆ (S \ E) ∪ E from by
      intro i hi; by_cases h : i ∈ E
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi, h⟩))
    have := card_union_le (S \ E) E
    unfold budget at big
    omega
  have ok (y) (hy : y ∈ S \ E) : y ∈ I := si (mem_sdiff.mp hy).1
  have no (y) (hy : y ∈ S \ E) : y ∉ skip A P I e F := by
    intro h
    apply (mem_sdiff.mp hy).2
    rcases mem_union.mp h with a|b
    · exact mem_union_left _ (mem_union_left _ a)
    obtain ⟨i, hi, eq⟩ := mem_biUnion.mp b
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hi).1, (mem_inter.mp hi).2⟩, eq⟩)
  have chk (y) (hy : y ∈ S \ E) (z) (hz : z ∈ S \ E) (avoid : z ∉ R y) (flip : y ∉ R z)
      {i j k u : G} (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V) (hu : u ∈ V)
      (eq : Cost P r (a+a+y+z-(i+j+(k+u)))) (o : occupied A P e (i+j))
      (o' : occupied A P e (k+u)) : y ≠ z ∧ z ∈ ({i, j, k, u} : Multiset G) := by
    have pr := probe y (sub (ok _ hy)) z (sub (ok _ hz))
      (fun h => avoid (mem_union_left _ (mem_union_left _ h)))
      (fun h => flip (mem_union_left _ (mem_union_left _ h)))
    refine ⟨pr.1, H.missing ay sub (ok _ hy) (ok _ hz) pr.2 nz' (hard _ (mem_sdiff.mp hz).1)
      incl (no _ hy) ?_ hi hj hk hu eq o o'⟩
    intro b bi occ c cv fbc
    have zb : b ∈ Z y := by
      rcases occ with h|⟨l, hl, ol⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨bi, h⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨l, hl, mem_filter.mpr ⟨bi, ol⟩⟩)
    exact avoid (mem_union_right _ (mem_biUnion.mpr ⟨b, zb, force _ bi _ (sub (ok _ hz)) _ cv fbc⟩))
  apply bad
  obtain ⟨_, _, _, _, res⟩ := rectangle (p := fun _ _ => Rule (V \ I) B 2 (outer r) a) R R
    (fun _ h => size _ (ok _ h)) (fun _ h => size _ (ok _ h)) large large (by
      intro y hy z hz avoid flip
      obtain ⟨i, hi, j, hj, k, hk, u, hu, g, o, o', ne⟩ :=
        ex _ _ (adj _ (mem_sdiff.mp hy).1) (adj _ (mem_sdiff.mp hz).1)
      have eq : Cost P r (a+a+y+z-(i+j+(k+u))) := by
        rw [show a+a+y+z=a+y+(a+z) by abel]; exact g.up Subset.rfl H.le
      have yz := chk _ hy _ hz avoid flip hi hj hk hu eq o o'
      have zy := chk _ hz _ hy flip avoid hi hj hk hu (by rwa [add_right_comm]) o o'
      obtain ⟨b, hb, c, hc, fbc, cross⟩ := entries (Changed A P e (a+y) (a+z))
        (by
          rintro s t ⟨s', t', h⟩
          exact ⟨t', s', fun c => h (c.elim (fun c => .inr c.symm)
              (fun c => .inl c.symm))⟩) yz.1 hi hj hk hu
        ⟨zy.2, yz.2⟩ eq ⟨o, o', ne⟩
      have out := cross.resolve_left fun h => avoid (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨ok _ hz, h.1⟩)))
      have f := fbc.up H.pq (show r ≤ nextRad r by unfold nextRad; omega)
      have bn : b ∉ I := fun bi => clear (mem_sdiff.mp hy).2 (ok _ hy)
        (mem_union_right _ (list _ (sub bi) _ hc f)) bi out.1
      have cn : c ∉ I := fun ci => clear (mem_sdiff.mp hz).2 (ok _ hz)
        (mem_union_right _ (list _ (sub ci) _ hb (by rwa [add_comm c b]))) ci out.2.1
      exact pair_of_change (mem_sdiff.mpr ⟨hb, bn⟩) (mem_sdiff.mpr ⟨hc, cn⟩)
        (fbc.up H.pb (by unfold outer; omega)) (by
          by_contra! q
          exact out.2.2 (.inl ⟨by rw [q.1, add_comm], by rw [q.2, add_comm]⟩)))
  exact res

end
end Green27.Referee
