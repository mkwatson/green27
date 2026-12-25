module

public import Second.Seed
public import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

/-!
# Counting substitutions that share a small alphabet

Give each letter three outgoing edges, one for each summand in its chosen
substitution. A chip turns a rotor to the next edge and moves along it.
The rotor score minus the chip position is conserved in the field.

In each score class a minimal invariant set visits every vertex of a
fixed terminal component and uses every edge. The move is injective there.
This counts the incoming traffic at the prescribed alphabet.
-/

namespace Green27.Beat.Rotors

set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open Finset
open scoped Classical

noncomputable section

private def Closed {V : Type} (f : V → Fin 3 → V) (U : Finset V) :=
  ∀ x ∈ U, ∀ j, f x j ∈ U

private def Core {V : Type} (f : V → Fin 3 → V) (U : Finset V) :=
  U.Nonempty ∧ Closed f U ∧
    ∀ T ⊆ U, T.Nonempty → Closed f T → U ⊆ T

private lemma extract {V : Type} [Fintype V] (f : V → Fin 3 → V) (Q : V → Prop)
    (ex : ∃ x, Q x) (keep : ∀ x, Q x → ∀ j, Q (f x j)) :
    ∃ U, Core f U ∧ ∀ x ∈ U, Q x := by
  let F := (univ : Finset (Finset V)).filter fun U =>
    U.Nonempty ∧ Closed f U ∧ ∀ x ∈ U, Q x
  have ne : F.Nonempty := by
    obtain ⟨x, hx⟩ := ex
    refine ⟨univ.filter Q, mem_filter.mpr ⟨mem_univ _,
      ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩, ?_, fun _ h => (mem_filter.mp h).2⟩⟩
    exact fun _ h j => mem_filter.mpr ⟨mem_univ _, keep _ (mem_filter.mp h).2 j⟩
  obtain ⟨U, hu, low⟩ := F.exists_min_image card ne
  obtain ⟨a,b,c⟩ := (mem_filter.mp hu).2
  refine ⟨U, ⟨a,b,?_⟩, c⟩
  intro T sub tn tc
  have ht : T ∈ F := mem_filter.mpr ⟨mem_univ _, tn, tc, fun x hx => c x (sub hx)⟩
  exact (eq_of_subset_of_card_le sub (low T ht)).symm.subset

private def rot (j : Fin 3) : Fin 3 :=
  if j = 0 then 1 else if j = 1 then 2 else 0

private lemma choices : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
private lemma rot_onto : ∀ j k : Fin 3, k = rot j ∨ k = rot (rot j) ∨ k = rot (rot (rot j)) :=
  by decide

variable {p : ℕ} [Fact p.Prime]

private def move (A : ZMod p → Fin 3 → ZMod p) (s : ZMod p × (ZMod p → Fin 3)) :
    ZMod p × (ZMod p → Fin 3) :=
  (A s.1 (rot (s.2 s.1)), Function.update s.2 s.1 (rot (s.2 s.1)))

private def flow (A : ZMod p → Fin 3 → ZMod p) (s : ZMod p × (ZMod p → Fin 3)) (_ : Fin 3) := move A s

private def Valid (U : Finset (ZMod p)) (s : ZMod p × (ZMod p → Fin 3)) :=
  s.1 ∈ U ∧ ∀ y ∉ U, s.2 y = 0

private def mark (A : ZMod p → Fin 3 → ZMod p) (x : ZMod p) (k : Fin 3) :=
  if k = 0 then 0 else if k = 1 then A x 1 - x else x - A x 0

private def score (A : ZMod p → Fin 3 → ZMod p) (s : ZMod p × (ZMod p → Fin 3)) :=
  (∑ x, mark A x (s.2 x)) - s.1

private def Balanced (A : ZMod p → Fin 3 → ZMod p) := ∀ x, x+x+x = A x 0 + A x 1 + A x 2

variable {A : ZMod p → Fin 3 → ZMod p} {U : Finset (ZMod p)} {C : Finset (ZMod p × (ZMod p → Fin 3))}

private lemma turn (h : Balanced A) (x : ZMod p) (j : Fin 3) :
    mark A x (rot j) - mark A x j = A x (rot j) - x := by
  rcases choices j with rfl | rfl | rfl
  · simp [mark, rot]
  · have e := h x
    norm_num [mark, rot]
    linear_combination e
  · simp [mark, rot]

private lemma preserved (h : Balanced A) (s : ZMod p × (ZMod p → Fin 3)) : score A (move A s) = score A s := by
  have d : (∑ x, mark A x ((move A s).2 x)) - (∑ x, mark A x (s.2 x)) =
      (move A s).1 - s.1 := by
    rw [← sum_sub_distrib, sum_eq_single s.1]
    · simp only [move, Function.update_self]
      exact turn h _ _
    · intro x _ hx
      simp only [move, Function.update_of_ne hx, sub_self]
    · simp
  unfold score
  linear_combination d

omit [Fact p.Prime] in
private lemma move_valid (hu : Core A U) {s : ZMod p × (ZMod p → Fin 3)} (hs : Valid U s) :
    Valid U (move A s) := by
  refine ⟨hu.2.1 s.1 hs.1 _, ?_⟩
  intro y hy
  have ne : y ≠ s.1 := fun e => hy (e.symm ▸ hs.1)
  simp only [move, Function.update_of_ne ne, hs.2 _ hy]

private lemma move_inj (hc : Core (flow A) C) : Set.InjOn (move A) C := by
  have sub : C.image (move A) ⊆ C := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact hc.2.1 _ hs 0
  have eq : C.image (move A) = C := by
    refine Subset.antisymm sub (hc.2.2 _ sub (hc.1.image _) ?_)
    intro t ht _
    exact mem_image_of_mem (move A) (sub ht)
  exact card_image_iff.mp (congrArg card eq)

omit [Fact p.Prime] in
/-- Whenever the chip visits a vertex in a minimal invariant set,
all three outgoing edges are taken there. -/
private lemma use_all (hc : Core (flow A) C) {x : ZMod p} (hx : x ∈ C.image Prod.fst)
    (j : Fin 3) : ∃ s ∈ C, s.1 = x ∧ rot (s.2 x) = j := by
  obtain ⟨t,ht,et⟩ := mem_image.mp hx
  let seen := fun k => ∃ s ∈ C, s.2 x = k
  have get (k : Fin 3) (hk : seen k) : ∃ s ∈ C, s.1 = x ∧ s.2 x = k := by
    by_contra bad
    let T := C.filter fun s => s.2 x = k
    obtain ⟨u,hu,eu⟩ := hk
    have tn : T.Nonempty := ⟨u, mem_filter.mpr ⟨hu,eu⟩⟩
    have tc : Closed (flow A) T := by
      intro s hs l
      obtain ⟨a,b⟩ := mem_filter.mp hs
      have ne : x ≠ s.1 := fun e => bad ⟨s,a,e.symm,b⟩
      refine mem_filter.mpr ⟨hc.2.1 s a l, ?_⟩
      simp only [flow, move, Function.update_of_ne ne, b]
    have tt := hc.2.2 T (filter_subset _ _) tn tc ht
    exact bad ⟨t,ht,et,(mem_filter.mp tt).2⟩
  have advance (k : Fin 3) (hk : seen k) : seen (rot k) := by
    obtain ⟨s,hs,e,v⟩ := get k hk
    refine ⟨move A s, hc.2.1 s hs 0, ?_⟩
    simp only [move, e, Function.update_self, v]
  have hit (k : Fin 3) (hk : seen k) : ∃ s ∈ C, s.1 = x ∧ rot (s.2 x) = rot k := by
    obtain ⟨s,hs,e,v⟩ := get k hk
    exact ⟨s,hs,e,congrArg rot v⟩
  have a : seen (t.2 x) := ⟨t,ht,rfl⟩
  rcases rot_onto (t.2 x) j with rfl | rfl | rfl
  · exact hit _ a
  · exact hit _ (advance _ a)
  · exact hit _ (advance _ (advance _ a))

omit [Fact p.Prime] in
private lemma visits (hu : Core A U) (hc : Core (flow A) C) (valid : ∀ s ∈ C, Valid U s) :
    U ⊆ C.image Prod.fst := by
  apply hu.2.2 _ (image_subset_iff.mpr fun s hs => (valid s hs).1) (hc.1.image _)
  intro x hx j
  obtain ⟨s,hs,e,v⟩ := use_all hc hx j
  refine mem_image.mpr ⟨move A s,hc.2.1 s hs 0,?_⟩
  simp only [move,e,v]

private def Attains (A : ZMod p → Fin 3 → ZMod p) (U : Finset (ZMod p)) (b : ZMod p) :=
  ∃ s, Valid U s ∧ score A s = b

private lemma recurrent (hu : Core A U) (h : Balanced A) {b : ZMod p}
    (ex : Attains A U b) :
    ∃ C, Core (flow A) C ∧ ∀ s ∈ C, Valid U s ∧ score A s = b := by
  apply extract _ _ ex
  exact fun _ hs _ => ⟨move_valid hu hs.1, (preserved h _).trans hs.2⟩

/-- Changing only the chip translates the score by a nonzero field element. -/
private lemma levels (hu : Core A U) (h : Balanced A)
    (diff : ∀ x ∈ U, ∃ j, A x j ≠ x) (b : ZMod p) : Attains A U b := by
  obtain ⟨x,hx⟩ := hu.1
  obtain ⟨j,ne⟩ := diff x hx
  let y := A x j
  have hy : y ∈ U := hu.2.1 _ hx j
  have d : x - y ≠ 0 := sub_ne_zero.mpr ne.symm
  let z := score A (x, fun _ => 0)
  have run (k : ℕ) : Attains A U (z + k • (x-y)) := by
    induction k with
    | zero => rw [zero_smul,add_zero]; exact ⟨(x, fun _ => 0), ⟨hx,fun _ _ => rfl⟩, rfl⟩
    | succ k ih =>
      obtain ⟨C,hc,ok⟩ := recurrent hu h ih
      have reach := visits hu hc (fun s hs => (ok s hs).1) hx
      obtain ⟨s,hs,e⟩ := mem_image.mp reach
      refine ⟨(y,s.2), ⟨hy,(ok s hs).1.2⟩, ?_⟩
      rw [succ_nsmul, ← add_assoc, ← (ok s hs).2]
      simp only [score,e]
      abel
  have eq : z + ((b-z)/(x-y)).val • (x-y) = b := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ d]
    abel
  exact eq ▸ run ((b-z)/(x-y)).val

/-- Choose one recurrent class for each possible score. Moving from a
selected source into the alphabet encodes the source and score by the new
chip position and the rotor settings restricted to U. -/
private lemma count_core (hu : Core A U) (h : Balanced A)
    (diff : ∀ x ∈ U, ∃ j, A x j ≠ x)
    (D B : Finset (ZMod p)) (sub : D ⊆ U)
    (cover : ∀ x ∈ D, ∃ j, A x j ∈ B) :
    D.card * p ≤ B.card * 3 ^ U.card := by
  have ex (b : ZMod p) := recurrent hu h (levels hu h diff b)
  choose C hc ok using ex
  have pick (z : D × ZMod p) :
      ∃ s ∈ C z.2, s.1 = z.1.val ∧ (move A s).1 ∈ B := by
    obtain ⟨j,hj⟩ := cover z.1.val z.1.property
    have mem := visits hu (hc z.2) (fun s hs => (ok z.2 s hs).1) (sub z.1.property)
    obtain ⟨s,hs,e,v⟩ := use_all (hc z.2) mem j
    refine ⟨s,hs,e,?_⟩
    simpa only [move,e,v] using hj
  choose u mem whereAt dest using pick
  let t := fun z => move A (u z)
  have tm (z : D × ZMod p) : t z ∈ C z.2 := (hc z.2).2.1 _ (mem z) 0
  let code : D × ZMod p → B × (U → Fin 3) :=
    fun z => (⟨(t z).1, dest z⟩, fun a => (t z).2 a.val)
  have inj : Function.Injective code := by
    intro z w eq
    have same : t z = t w := by
      apply Prod.ext
      · exact congrArg (fun a => a.1.val) eq
      funext y
      by_cases hy : y ∈ U
      · exact congrArg (fun a => a.2 ⟨y,hy⟩) eq
      rw [(ok _ _ (tm z)).1.2 _ hy,(ok _ _ (tm w)).1.2 _ hy]
    have snd : z.2 = w.2 := (ok _ _ (tm z)).2.symm.trans
      ((congrArg (score A) same).trans (ok _ _ (tm w)).2)
    have prior : u z = u w := move_inj (hc z.2) (mem z) (by rw [snd]; exact mem w) same
    exact Prod.ext (Subtype.ext ((whereAt z).symm.trans
      ((congrArg Prod.fst prior).trans (whereAt w)))) snd
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    ZMod.card] using Fintype.card_le_of_injective code inj

private lemma stretch (b k : ℕ) (hb : 1 ≤ b) : b+k ≤ b * 3^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    omega

/-- Restrict to a minimal closed component. Each discarded source costs at
most one more copy of the rotor bound for that component. -/
private lemma countRows (h : Balanced A) (S D B : Finset (ZMod p)) (ne : S.Nonempty)
    (cl : Closed A S) (diff : ∀ x ∈ S, ∃ j, A x j ≠ x)
    (sub : D ⊆ S) (cover : ∀ x ∈ D, ∃ j, A x j ∈ B) :
    D.card * p ≤ B.card * 3 ^ S.card := by
  rcases D.eq_empty_or_nonempty with rfl | dn
  · simp
  obtain ⟨x,hx⟩ := dn
  obtain ⟨j,hj⟩ := cover x hx
  have pos : 1 ≤ B.card := card_pos.mpr ⟨_,hj⟩
  obtain ⟨U,hu,us⟩ := extract A (· ∈ S) ne cl
  have su : U ⊆ S := fun _ hx => us _ hx
  have dd : ∀ x ∈ U, ∃ j, A x j ≠ x := fun x h => diff x (su h)
  obtain ⟨u,um⟩ := hu.1
  have basic : p ≤ 3^U.card := by
    have e := count_core hu h dd {u} {A u 0} (singleton_subset_iff.mpr um)
      (by intro v hv; obtain rfl := mem_singleton.mp hv; exact ⟨0,mem_singleton_self _⟩)
    simpa using e
  have inner := count_core hu h dd (D ∩ U) B inter_subset_right
    (fun _ h => cover _ (mem_inter.mp h).1)
  let k := (S \ U).card
  have outer : (D \ U).card ≤ k := card_le_card
    (fun _ hx => mem_sdiff.mpr ⟨sub (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)
  have total : U.card + k = S.card := by
    rw [add_comm]
    exact card_sdiff_add_card_eq_card su
  have decomp : D.card ≤ (D ∩ U).card + k := by
    have e := card_sdiff_add_card_inter D U
    omega
  calc
    D.card * p ≤ ((D ∩ U).card + k) * p := Nat.mul_le_mul_right _ decomp
    _ ≤ (B.card + k) * 3^U.card := by
      rw [add_mul,add_mul]
      exact Nat.add_le_add inner (Nat.mul_le_mul_left k basic)
    _ ≤ (B.card * 3^k) * 3^U.card := Nat.mul_le_mul_right _ (stretch _ _ pos)
    _ = B.card * 3^S.card := by rw [Nat.mul_assoc, ← pow_add, add_comm k, total]

/-- If every letter of D admits a substitution involving the alphabet B,
then the seed has enough excess ternary capacity to pay for |D|/|B|. -/
public theorem shared_digits (S D B : Finset (ZMod p)) (ne : S.Nonempty)
    (bal : Second.IsTernaryBalanced S) (sub : D ⊆ S)
    (hit : ∀ x ∈ D, ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      u ∈ B ∧ x+x+x = u+v+w ∧ ¬(u=x ∧ v=x ∧ w=x)) :
    D.card * p ≤ B.card * 3 ^ S.card := by
  have pick (x : ZMod p) : ∃ f : Fin 3 → ZMod p,
      x+x+x = f 0+f 1+f 2 ∧ (x ∈ S → ∀ j, f j ∈ S) ∧
      (x ∈ S → ∃ j, f j ≠ x) ∧ (x ∈ D → f 0 ∈ B) := by
    by_cases hx : x ∈ S
    · have triple : ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, (x ∈ D → u ∈ B) ∧
          x+x+x = u+v+w ∧ ¬(u=x ∧ v=x ∧ w=x) := by
        by_cases hd : x ∈ D
        · obtain ⟨u,a,v,b,w,c,d,e,f⟩ := hit x hd
          exact ⟨u,a,v,b,w,c,fun _ => d,e,f⟩
        obtain ⟨u,a,v,b,w,c,e,f⟩ := bal x hx
        exact ⟨u,a,v,b,w,c,fun h => (hd h).elim,e,f⟩
      obtain ⟨u,a,v,b,w,c,d,e,f⟩ := triple
      let g := fun j : Fin 3 => if j = 0 then u else if j = 1 then v else w
      refine ⟨g,e,?_,?_,d⟩
      · intro _ j
        rcases choices j with rfl | rfl | rfl
        · exact a
        · exact b
        · exact c
      · intro _
        by_contra! all
        exact f ⟨all 0, all 1, all 2⟩
    exact ⟨fun _ => x, rfl, fun h => (hx h).elim, fun h => (hx h).elim,
      fun h => (hx (sub h)).elim⟩
  choose A hA using pick
  exact countRows (A := A) (fun x => (hA x).1) S D B ne
    (fun x hx => (hA x).2.1 hx) (fun x hx => (hA x).2.2.1 hx) sub
    (fun x hx => ⟨0,(hA x).2.2.2 hx⟩)

end

end Green27.Beat.Rotors
