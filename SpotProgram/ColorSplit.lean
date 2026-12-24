/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.ColorRows

@[expose] public section

/-!
# Edges from expansion or a common set of partners

Test both coordinates together against every small subset of the alphabet.
A failed test in a single row encodes a common pool of partners.
-/
namespace Green27.Color
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {L : Type*}
  [DecidableEq L] [Fintype L] {x : L → G} {E : Finset G} {d H : ℕ}
  {R Y I : Finset L} {T : Table L} {i : L}

def DegreeLe (T : Table L) (i : L) (Y : Finset L) (H : ℕ) : Prop :=
  ∀ u, (Y.filter fun y => ∃ c, T i y c = u).card ≤ H

def Usable (I : Finset L) (T : Table L) (i : L) (H : ℕ) : Prop :=
  ∃ Y ⊆ I.erase i, 16*((I.erase i).card - Y.card) ≤ I.card ∧ DegreeLe T i Y H

omit [Fintype L] in
lemma DegreeLe.mono {U : Finset L} (h : DegreeLe T i Y H) (hu : U ⊆ Y) :
    DegreeLe T i U H :=
  fun u => (card_le_card (filter_subset_filter _ hu)).trans (h u)

omit [Fintype L] in
def orient (T : Table L) (i : L) (c : Bool) (Y : Finset L) : Row L :=
  ⟨Y, fun y => T i y (!c), fun y => T i y c⟩

omit [Fintype L] [DecidableEq G] in
theorem orient_equation (ht : TableBounds I x T E) (hi : i ∈ I) {c : Bool}
    (hy : Y ⊆ I.erase i) :
    ∀ y ∈ (orient T i c Y).Y,
      x i + x y - (x ((orient T i c Y).u y) + x ((orient T i c Y).v y)) ∈ E := by
  intro y h
  have he := ht.equation _ hi y (hy h)
  cases c
  · exact he
  · simpa [orient, add_comm (x (T i y true)) (x (T i y false))] using he

/-- Look in both directions. A source contributes once even at a double. -/
def around (T : Table L) (i : L) (Y S : Finset L) : Finset L :=
  (orient T i true Y).reached S ∪ (orient T i false Y).reached S

omit [Fintype L] in
lemma around_mem {S : Finset L} {y : L} (hy : y ∈ Y) (c : Bool)
    (hu : T i y (!c) ∈ S) : T i y c ∈ around T i Y S := by
  cases c
  · exact mem_union_right _ (Row.mem_reached.mpr ⟨y, hy, hu, rfl⟩)
  · exact mem_union_left _ (Row.mem_reached.mpr ⟨y, hy, hu, rfl⟩)

omit [Fintype L] in
lemma around_grow (T : Table L) (i : L) (Y S : Finset L) (v : L) :
    around T i Y S ⊆ around T i Y (insert v S) :=
  union_subset_union (Row.grow _ _ _) (Row.grow _ _ _)

omit [Fintype L] [DecidableEq G] in
/-- Charge each partner to one of its outputs. At a fixed charged output
all the opposite outputs are different, by separation of the inputs. -/
lemma pay (ht : TableBounds I x T E) (hi : i ∈ I) (hy : Y ⊆ I.erase i)
    (hb : DegreeLe T i Y H) {W S : Finset L} (hw : W ⊆ Y) (gain : L → ℕ)
    (hg : ∀ u, H ≤ gain u ∨
      (around T i Y (insert u S)).card - (around T i Y S).card ≤ gain u)
    (hc : ∀ y ∈ W, ∃ c, T i y c ∉ around T i Y S ∨ H ≤ gain (T i y (!c))) :
    ∀ U : Finset L, (∀ y ∈ W, ∀ c, T i y c ∈ U) → W.card ≤ ∑ u ∈ U, gain u := by
  choose! c h using hc
  let a y := T i y (!(c y))
  let b y := T i y (c y)
  have he (y : L) : output x T i y = x (a y) + x (b y) := by
    unfold a b output
    cases c y <;> simp [add_comm]
  intro U hu
  have hh : ∑ u ∈ U, (W.filter fun y => a y = u).card = W.card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun y h => hu y h _)]
  rw [← hh]
  apply sum_le_sum
  intro u _
  by_cases hlarge : H ≤ gain u
  · refine (card_le_card ?_).trans ((hb u).trans hlarge)
    intro y hy'
    obtain ⟨hy', h'⟩ := mem_filter.mp hy'
    exact mem_filter.mpr ⟨hw hy', _, h'⟩
  have hle := (hg u).resolve_left hlarge
  rw [← card_sdiff_of_subset (around_grow T i Y S u)] at hle
  apply le_trans _ hle
  apply card_le_card_of_injOn b
  · intro y hy'
    obtain ⟨hy', h'⟩ := mem_filter.mp hy'
    have hsmall : ¬ H ≤ gain (a y) := by rw [h']; exact hlarge
    exact mem_sdiff.mpr ⟨around_mem (hw hy') (c y) (mem_insert.mpr (.inl h')),
      (h y hy').resolve_right hsmall⟩
  intro y hy' z hz' e
  obtain ⟨hy', h1⟩ := mem_filter.mp hy'
  obtain ⟨hz', h2⟩ := mem_filter.mp hz'
  apply ht.unique i hi (hy (hw hy')) (hy (hw hz'))
  rw [he y, he z, h1, h2, e]

omit [DecidableEq G] in
/-- First give 16/31 of the rows either an internal edge or many
reachable labels, then hit the latter labels on 31/32 of these rows. -/
theorem capture [Nonempty L] {ι : Type u} [DecidableEq ι] {F : Finset ι} {j : ι → L}
    {U : ι → Finset L} (ht : TableBounds I x T E)
    (hM : 10*Fintype.card L ≤ 11*I.card) (hs : 16384*I.card ≤ H^2) (hH : 16384 ≤ H)
    (hf : ∀ a ∈ F, j a ∈ I ∧ U a ⊆ I.erase (j a) ∧
      2*I.card ≤ 5*(U a).card ∧ DegreeLe T (j a) (U a) H) :
    ∃ S : Finset L, 4*S.card ≤ 15*H ∧ ∃ J ⊆ F, F.card ≤ 2*J.card ∧
      ∀ a ∈ J, ∃ y ∈ U a, T (j a) y true ∈ S ∧ T (j a) y false ∈ S := by
  let D := H/24 + 1
  let near := fun a S => around T (j a) (U a) S
  let good := fun a (S : Finset L) => ∃ v ∈ S, v ∈ near a S
  let score := fun a S => if good a S then H+D else min (H+D) (near a S).card
  have bound (a) (_ : a ∈ F) (S) : score a S ≤ H+D := by unfold score; split <;> omega
  have mono (a) (_ : a ∈ F) (S) (v) : score a S ≤ score a (insert v S) := by
    have hm : near a S ⊆ near a (insert v S) := around_grow _ _ _ _ _
    have h : good a S → good a (insert v S) := by
      rintro ⟨u, hu, hn⟩
      exact ⟨u, mem_insert_of_mem hu, hm hn⟩
    have := card_le_card hm
    unfold score
    split_ifs <;> grind
  let ready := fun a S => good a S ∨ D ≤ (near a S).card
  have low (a) (_ : a ∈ F) (S) (no : ¬ready a S) : score a S ≤ D := by
    have h := not_or.mp no
    rw [show score a S = min (H+D) (near a S).card from ite_eq_right h.1]
    exact (min_le_right _ _).trans (le_of_not_ge h.2)
  have step (a) (ha : a ∈ F) (S) (no : ¬ready a S) :
      Fintype.card L ≤ 3 * ∑ v, (score a (insert v S)-score a S) := by
    obtain ⟨hn, hlt⟩ := not_or.mp no
    let g := fun v => score a (insert v S)-score a S
    let V := near a S
    have hit (v) (hv : v ∈ V) : score a (insert v S) = H+D :=
      ite_eq_left (show good a (insert v S) from ⟨v, mem_insert_self _ _, around_grow _ _ _ _ _ hv⟩)
    have h0 : score a S = min (H+D) V.card := ite_eq_right hn
    obtain ⟨hj, hU, hc, hb⟩ := hf _ ha
    have hsmall : V.card < D := lt_of_not_ge hlt
    have big (v) (hv : v ∈ V) : H ≤ g v := by unfold g; rw [hit v hv, h0]; omega
    have hm (v) : H ≤ g v ∨
        (around T (j a) (U a) (insert v S)).card - V.card ≤ g v := by
      unfold g
      rw [h0]
      change _ ∨ (near a (insert v S)).card - _ ≤ _
      unfold score
      split <;> omega
    have hx (y) (_ : y ∈ U a) : ∃ c, T (j a) y c ∉ V ∨ H ≤ g (T (j a) y (!c)) := by
      by_cases h : T (j a) y true ∈ V
      · exact ⟨false, .inr (big _ h)⟩
      exact ⟨true, .inl h⟩
    have hpay := pay ht hj hU hb (Subset.refl _) g hm hx univ (fun _ _ _ => mem_univ _)
    change _ ≤ 3*∑ v, g v
    omega
  obtain ⟨S, hS, J, hJ, hc, hh⟩ := quota (H := H) (C := 3) (M := 7*H/2) (a := 16) (b := 31) (r := D)
    (by omega) (by decide) (by unfold D; omega) score ready bound low mono step
  let C := H/512+1
  have big : Fintype.card L ≤ C*D := by
    have h₁ : H ≤ 512*C := (Nat.lt_mul_div_succ _ (by decide : 0 < 512)).le
    have h₂ : H ≤ 24*D := (Nat.lt_mul_div_succ _ (by decide : 0 < 24)).le
    have h₃ := Nat.mul_le_mul h₁ h₂
    rw [show 512*C*(24*D) = 12288*(C*D) by ring] at h₃
    rw [sq] at hs
    omega
  let enough := fun a (Z : Finset L) => good a S ∨ ∃ v ∈ Z, v ∈ near a S
  let val := fun a Z => if enough a Z then 1 else 0
  have gain (a) (ha : a ∈ J) Z (no : ¬enough a Z) :
      Fintype.card L ≤ C * ∑ v, (val a (insert v Z)-val a Z) := by
    apply big.trans
    apply Nat.mul_le_mul_left
    have d := (hh a ha).resolve_left (not_or.mp no).1
    apply d.trans
    rw [show (near a S).card = ∑ v, if v ∈ near a S then 1 else 0 by simp]
    apply sum_le_sum
    intro v _
    split
    · rename_i hv
      have e : enough a (insert v Z) := .inr ⟨v, mem_insert_self _ _, hv⟩
      simp [val, no, e]
    exact Nat.zero_le _
  have mon (a) (_ : a ∈ J) Z v : val a Z ≤ val a (insert v Z) := by
    have h : enough a Z → enough a (insert v Z) :=
      Or.imp id (fun ⟨w, hw, hn⟩ => ⟨w, mem_insert_of_mem hw, hn⟩)
    unfold val
    split_ifs <;> grind
  obtain ⟨Z, hZ, K, hK, hc', hh'⟩ := select 32 val enough
    (b := 1) (fun _ _ _ => by unfold val; split <;> omega) mon gain
  have size : 4*(S ∪ Z).card ≤ 15*H := by
    have := card_union_le S Z
    unfold C at hZ
    omega
  refine ⟨S ∪ Z, size, K, hK.trans hJ, by omega, ?_⟩
  intro a ha
  have h : ∃ v ∈ S ∪ Z, v ∈ near a S := (hh' a ha).elim
    (fun ⟨v, hv, g⟩ => ⟨v, mem_union_left _ hv, g⟩) (fun ⟨v, hv, g⟩ => ⟨v, mem_union_right _ hv, g⟩)
  obtain ⟨v, hv, hv'⟩ := h
  rcases mem_union.mp hv' with h|h
  · obtain ⟨y, hy, hu, rfl⟩ := Row.mem_reached.mp h
    exact ⟨y, hy, hv, mem_union_left _ hu⟩
  · obtain ⟨y, hy, hu, rfl⟩ := Row.mem_reached.mp h
    exact ⟨y, hy, mem_union_left _ hu, hv⟩

/-- Either each row expands in one direction or one row encodes many partners. -/
theorem supply_rows [Nonempty L] (ht : TableBounds I x T E)
    (he : -E = E) (hz : 0 ∈ E) (inj : Function.Injective x)
    (hr : R ⊆ I) (hM : 10*Fintype.card L ≤ 11*I.card)
    (hn : 128 ≤ I.card) (hs : 16384*I.card ≤ H^2)
    (ha : ∀ i ∈ R, Usable I T i H) (hd' : 24*d ≤ H) (hH : 16384 ≤ H) :
    Covers (points x) (signed (R.image x)) (2 • E) d (2*(4*H)) := by
  apply Selectable.offers _ (by rw [← neg_nsmul, he]) (zero_mem_nsmul hz)
  unfold Usable at ha
  choose! Y hy hmiss hb using ha
  have hlen (i) (hi : i ∈ R) : I.card ≤ (Y i).card + (I.card/16+1) := by
    have := hmiss i hi
    have := card_erase_add_one (hr hi)
    omega
  by_cases wide : ∀ i ∈ R, ∀ V : Finset L, V.card < 4*d →
      11*I.card ≤ 30*((Y i).filter fun y => ¬(T i y true ∈ V ∧ T i y false ∈ V)).card
  · intro ι _ F j hj
    let near := fun a S => around T (j a) (Y (j a)) S
    let score := fun a S => min (4*d+H) (near a S).card
    let good := fun a S => 4*d ≤ (near a S).card
    have bound (a) (_ : a ∈ F) (S) : score a S ≤ 4*d+H := min_le_left _ _
    have mono (a) (_ : a ∈ F) (S) (v) : score a S ≤ score a (insert v S) :=
      min_le_min le_rfl (card_le_card (around_grow _ _ _ _ _))
    have step (a) (ha : a ∈ F) (S) (hn : ¬ good a S) :
        Fintype.card L ≤ 3 * ∑ v, (score a (insert v S)-score a S) := by
      have hj' := hj _ ha
      let V := near a S
      let W := (Y (j a)).filter fun y => ¬(T (j a) y true ∈ V ∧ T (j a) y false ∈ V)
      let g := fun v => score a (insert v S) - score a S
      have hv : V.card < 4*d := lt_of_not_ge hn
      have hm (v) : H ≤ g v ∨ (near a (insert v S)).card - V.card ≤ g v := by
        change H ≤ min (4*d+H) (near a (insert v S)).card - min (4*d+H) V.card ∨
          _ ≤ min (4*d+H) (near a (insert v S)).card - min (4*d+H) V.card
        omega
      have hx (y) (hh : y ∈ W) : ∃ c, T (j a) y c ∉ V ∨ H ≤ g (T (j a) y (!c)) := by
        by_cases h : T (j a) y true ∈ V
        · exact ⟨false, .inl fun h' => (mem_filter.mp hh).2 ⟨h, h'⟩⟩
        exact ⟨true, .inl h⟩
      have hpay := pay ht (hr hj') (hy _ hj') (hb _ hj') (filter_subset _ _) g hm hx
        univ (fun _ _ _ => mem_univ _)
      change W.card ≤ ∑ v, g v at hpay
      have hw : 11*I.card ≤ 30*W.card := wide _ hj' V hv
      change _ ≤ 3*∑ v, g v
      omega
    have bad (a) (_ : a ∈ F) S (no : ¬good a S) : score a S ≤ 4*d :=
      (min_le_right _ _).trans (le_of_not_ge no)
    obtain ⟨S, hs, J, hJ, hcJ, hhJ⟩ := quota (a := 1) (b :=
        2) (H := H) (r := 4*d) (M := 4*H) (C := 3)
      (by omega) (by decide) (by omega) score good
      (fun a ha S => (bound a ha S).trans_eq (Nat.add_comm _ _)) bad mono step
    refine ⟨S, by omega, J, hJ, by omega, ?_⟩
    intro a h
    have hsub : E ⊆ 2 • E := by rw [two_nsmul]; exact subset_add_left _ hz
    have hi := hj _ (hJ h)
    have hh : 4*d ≤ (around T (j a) (Y (j a)) S).card := hhJ _ h
    have hdir : ∃ c, 2*d ≤ ((orient T (j a) c (Y (j a))).reached S).card := by
      unfold around at hh
      have := hh.trans (card_union_le _ _)
      by_contra! he
      have := he true
      have := he false
      omega
    obtain ⟨c, hc⟩ := hdir
    left
    apply Row.supply _ inj _ hc
    exact fun y hy' => hsub (orient_equation (c := c) ht (hr hi) (hy _ hi) y hy')
  push Not at wide
  obtain ⟨i, hi, P, hp, hp'⟩ := wide
  let V := (Y i).filter fun y => T i y true ∈ P ∧ T i y false ∈ P
  have hV : 12*I.card ≤ 25*V.card := by
    have h : V.card + ((Y i).filter fun y => ¬(T i y true ∈ P ∧ T i y false ∈ P)).card =
        (Y i).card := card_filter_add_card_filter_not (s := Y i)
            (fun y => T i y true ∈ P ∧ T i y false ∈ P)
    push Not at h
    have := hlen _ hi
    omega
  intro ι _ F j hj
  let U := fun a => V ∩ Y (j a)
  have hU (a : ι) (hh : a ∈ F) : j a ∈ I ∧ U a ⊆ I.erase (j a) ∧
      2*I.card ≤ 5*(U a).card ∧ DegreeLe T (j a) (U a) H := by
    have ha := hj _ hh
    refine ⟨hr ha, inter_subset_right.trans (hy _ ha), ?_, (hb _ ha).mono inter_subset_right⟩
    have h : V ∪ Y (j a) ⊆ I := union_subset
      ((filter_subset _ _).trans ((hy _ hi).trans (erase_subset _ _)))
      ((hy _ ha).trans (erase_subset _ _))
    have := card_le_card h
    have := card_union_add_card_inter V (Y (j a))
    have := hlen _ ha
    unfold U
    omega
  obtain ⟨S, hS, J, hJ, hc, hh⟩ := capture ht hM hs hH hU
  refine ⟨insert i (S ∪ P), ?_, J, hJ, hc, ?_⟩
  · have := card_insert_le i (S ∪ P)
    have := card_union_le S P
    omega
  intro a h
  obtain ⟨y, hy', hu, hv⟩ := hh a h
  obtain ⟨hyV, hyJ⟩ := mem_inter.mp hy'
  obtain ⟨hyi, hyP, hyQ⟩ := mem_filter.mp hyV
  have ha := hj _ (hJ h)
  right
  exact pool_supply (ht.equation _ (hr ha) y (hy _ ha hyJ))
    (ht.equation _ (hr hi) y (hy _ hi hyi)) he
    (mem_insert_of_mem (mem_union_left _ hu)) (mem_insert_of_mem (mem_union_left _ hv))
    (mem_insert_self _ _) (mem_insert_of_mem (mem_union_right _ hyP))
    (mem_insert_of_mem (mem_union_right _ hyQ))

end
end Green27.Color
