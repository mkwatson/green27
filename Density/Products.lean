module
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Set.Countable
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Countable closure of products which dissipate energy on both sides

Averaging matrix rows or columns decreases the sum of squares strictly
unless the matrix stays unchanged. Only continuity, compactness and this
two-sided property are needed.
-/
namespace Green27.Term
open Set
open scoped Pointwise Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000

variable {X : Type*} [Monoid X] [TopologicalSpace X] [T2Space X] [ContinuousMul X]

def products (F : Finset X) : Set X := closure (Submonoid.closure (F : Set X) : Set X)

def Dissipates (E : X → ℝ) (g : X) : Prop :=
  (∀ x, E (g*x) < E x ∨ g*x=x) ∧ (∀ x, E (x*g) < E x ∨ x*g=x)

private lemma drops {E : X → ℝ} (c : Continuous E) {F : Finset X}
    (d : ∀ g ∈ F, Dissipates E g) {a : X} (ha : a ∈ products F) :
    Dissipates E a := by
  have step (op : X → X → X) (law : ∀ g b x, op (g*b) x = op g (op b x) ∨
      op (g*b) x = op b (op g x)) (unit : ∀ x, op 1 x = x)
      (ct : ∀ x, Continuous (fun y => op y x))
      (de : ∀ g ∈ F, ∀ x, E (op g x) < E x ∨ op g x = x)
      (x : X) : E (op a x) < E x ∨ op a x = x := by
    let A := F.filter (fun g => op g x ≠ x)
    have le (g) (hg : g ∈ Submonoid.closure (F : Set X)) (z : X) :
        E (op g z) ≤ E z := by
      induction hg using Submonoid.closure_induction generalizing z with
      | mem g h =>
        rcases de g h z with h|h
        · exact h.le
        rw [h]
      | one => rw [unit]
      | mul g b _ _ u v =>
        rcases law g b z with h|h <;> rw [h]
        · exact (u _).trans (v _)
        exact (v _).trans (u _)
    let B (i : X) := {y | E (op y x) ≤ E (op i x)}
    let U := {y | op y x = x} ∪ ⋃ i ∈ A, B i
    have cl : IsClosed U := (isClosed_eq (ct x) continuous_const).union
      (isClosed_biUnion_finset (fun i _ => isClosed_le (c.comp (ct x)) continuous_const))
    have prod (g b : X) (hg : g ∈ Submonoid.closure (F : Set X)) (u : g ∈ U)
        (v : b ∈ U) {w : X} (eq : op w x = op g (op b x)) : w ∈ U := by
      rcases v with h|h
      · change op b x = x at h
        rw [h] at eq
        rcases u with l|l
        · exact Or.inl (eq.trans l)
        obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp l
        exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,show E (op w x) ≤ _ by rw [eq]; exact m⟩)
      obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp h
      exact Or.inr (mem_iUnion₂.mpr
        ⟨i,hi,show E (op w x) ≤ _ by rw [eq]; exact (le g hg _).trans m⟩)
    have sub : (Submonoid.closure (F : Set X) : Set X) ⊆ U := by
      intro g hg
      change g ∈ Submonoid.closure (F : Set X) at hg
      induction hg using Submonoid.closure_induction with
      | mem g h =>
        by_cases b : op g x = x
        · exact Or.inl b
        exact Or.inr (mem_iUnion₂.mpr ⟨g,Finset.mem_filter.mpr ⟨h,b⟩,le_refl (E (op g x))⟩)
      | one => exact Or.inl (unit _)
      | mul g b hg hb u v =>
        rcases law g b x with q|q
        · exact prod g b hg u v q
        exact prod b g hb v u q
    rcases closure_minimal sub cl ha with l|l
    · exact Or.inr l
    obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp l
    obtain ⟨fi,ni⟩ := Finset.mem_filter.mp hi
    exact Or.inl (lt_of_le_of_lt m ((de i fi x).resolve_right ni))
  exact ⟨step (· * ·) (fun g b x => Or.inl (mul_assoc _ _ _)) one_mul
      (fun _ => continuous_id.mul continuous_const) (fun i h => (d i h).1),
    step (fun g x => x*g) (fun g b x => Or.inr (mul_assoc _ _ _).symm) mul_one
      (fun _ => continuous_const.mul continuous_id) (fun i h => (d i h).2)⟩

omit [T2Space X] [ContinuousMul X] in
private lemma compact_smaller {F : Finset X} (c : IsCompact (products F))
    {G : Finset X} (h : G ⊆ F) : IsCompact (products G) :=
  c.of_isClosed_subset isClosed_closure
    (closure_mono (show (Submonoid.closure (G : Set X) : Set X) ⊆
        (Submonoid.closure (F : Set X) : Set X) from
      Submonoid.closure_mono (show (G:Set X) ⊆ (F:Set X) from h)))

private lemma split_at {F : Finset X} (compact : IsCompact (products F)) (g : X) :
    products F ⊆ products (F.erase g) ∪ products (F.erase g) * {g} * products F := by
  let B := Submonoid.closure (F.erase g : Set X)
  have h := compact_smaller compact (Finset.erase_subset g F)
  apply closure_minimal _ (h.isClosed.union ((h.mul isCompact_singleton).mul compact).isClosed)
  intro x hx
  change x ∈ Submonoid.closure (F : Set X) at hx
  have sp : x ∈ B ∨ ∃ u ∈ B, ∃ v ∈ Submonoid.closure (F : Set X), u*g*v=x := by
    induction hx using Submonoid.closure_induction_left with
    | one => exact Or.inl B.one_mem
    | mul_left z hz v hv ih =>
      by_cases n : z=g
      · exact Or.inr ⟨1,B.one_mem,v,hv,by rw [one_mul,n]⟩
      have m : z ∈ B := Submonoid.subset_closure (Finset.mem_erase.mpr ⟨n,hz⟩)
      rcases ih with a|⟨u,a,w,b,e⟩
      · exact Or.inl (B.mul_mem m a)
      exact Or.inr ⟨z*u,B.mul_mem m a,w,b,by rw [← e,mul_assoc z u g,mul_assoc]⟩
  rcases sp with a|⟨u,a,v,b,e⟩
  · exact Or.inl (subset_closure a)
  exact Or.inr (mem_mul.mpr ⟨u*g,mul_mem_mul (subset_closure a)
    (mem_singleton g),v,subset_closure b,e⟩)

/-- For a finite alphabet, compactness plus strict dissipation on the
left and right implies countability of the whole closed product set. -/
theorem countable_products (F : Finset X) (E : X → ℝ) (ce : Continuous E)
    (d : ∀ g ∈ F, Dissipates E g) (compact : IsCompact (products F)) :
    (products F).Countable := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    let A : Set X := (F : Set X) ∪ ⋃ i ∈ F, products (F.erase i)
    have ca : A.Countable := F.countable_toSet.union
      (F.countable_toSet.biUnion (fun i hi => ih _ (Finset.erase_ssubset hi)
        (fun g m => d g (Finset.erase_subset _ _ m))
        (compact_smaller compact (Finset.erase_subset _ _))))
    let B := Submonoid.closure A
    have cb : (B:Set X).Countable := by
      have : Countable A := ca.to_subtype
      apply (Set.countable_range (fun l : List A => (l.map Subtype.val).prod)).mono
      intro x hx
      change x ∈ Submonoid.closure A at hx
      induction hx using Submonoid.closure_induction_left with
      | one => exact ⟨[],rfl⟩
      | mul_left g hg y _ ih =>
        obtain ⟨l,rfl⟩ := ih
        exact ⟨⟨g,hg⟩::l,rfl⟩
    let R := closure (products F \ (B:Set X))
    have small : R ⊆ products F := closure_minimal sdiff_subset isClosed_closure
    have rc := compact.of_isClosed_subset isClosed_closure small
    by_cases sub : products F ⊆ (B:Set X)
    · exact cb.mono sub
    obtain ⟨z,hz,zn⟩ := Set.not_subset.mp sub
    have nonempty : R.Nonempty := ⟨z,subset_closure (show z ∈ products F \ (B:Set X) from ⟨hz,zn⟩)⟩
    obtain ⟨x,hx,top⟩ := rc.exists_isMaxOn nonempty ce.continuousOn
    have fixed (g : X) (hg : g ∈ F) : g*x = x := by
      let C := products (F.erase g)
      have sc : C ⊆ (B:Set X) := fun y hy => Submonoid.subset_closure
        (show y ∈ A from Or.inr (mem_iUnion₂.mpr ⟨g,hg,hy⟩))
      have cm := compact_smaller compact (Finset.erase_subset g F)
      have inc : R ⊆ C * {g} * R := by
        apply closure_minimal _ (((cm.mul isCompact_singleton).mul rc).isClosed)
        rintro y ⟨hy,ny⟩
        rcases split_at compact g hy with h|h
        · exact (ny (sc h)).elim
        obtain ⟨w,hw,v,hv,e⟩ := mem_mul.mp h
        obtain ⟨u,hu,g',hg',eq⟩ := mem_mul.mp hw
        have hgg := mem_singleton_iff.mp hg'; subst g'
        have nv : v ∉ B := by
          intro b
          apply ny
          rw [← e, ← eq]
          exact B.mul_mem (B.mul_mem (sc hu) (Submonoid.subset_closure (Or.inl hg))) b
        exact mem_mul.mpr ⟨_,hw,v,subset_closure (show v ∈ products F \ (B:Set X) from ⟨hv,nv⟩),e⟩
      obtain ⟨w,hw,y,hy,e⟩ := mem_mul.mp (inc hx)
      obtain ⟨u,hu,g',hg',eq⟩ := mem_mul.mp hw
      have hgg := mem_singleton_iff.mp hg'; subst g'
      rw [← eq,mul_assoc] at e
      have a := (drops ce (F := F.erase g) (fun j m => d _ (Finset.erase_subset _ _ m)) hu).1 (g*y)
      have b := (d g hg).1 y
      have t : E y ≤ E x := top hy
      rw [← e] at t
      rcases a with l|l
      · rcases b with k|k
        · exact ((k.trans_le t).not_ge l.le).elim
        rw [k] at l t
        exact (l.not_ge t).elim
      rw [l] at t e
      have m := b.resolve_left (not_lt.mpr t)
      rwa [← e,m]
    have fix (y : X) (hy : y ∈ products F) : y*x=x := by
      apply closure_minimal (s := (Submonoid.closure (F:Set X):Set X))
        (t := {a | a*x=x}) _ (isClosed_eq (continuous_id.mul continuous_const)
          continuous_const) hy
      intro a ha
      change a ∈ Submonoid.closure (F:Set X) at ha
      change a*x=x
      induction ha using Submonoid.closure_induction_left with
      | one => exact one_mul _
      | mul_left b hb u _ h => rw [mul_assoc,h,fixed b hb]
    apply (cb.union (countable_singleton x)).mono
    intro y hy
    by_cases b : y ∈ B
    · exact Or.inl b
    have r : y ∈ R := subset_closure (show y ∈ products F \ (B:Set X) from ⟨hy,b⟩)
    have a := (drops ce d (small hx)).2 y
    rw [fix y hy] at a
    exact Or.inr (mem_singleton_iff.mpr (a.resolve_left (not_lt.mpr (top r))).symm)

end
end Green27.Term
