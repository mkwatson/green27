/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.ThinDigits

/-! A small closed class of ternary substitutions gives a short relation
between two of its vertices. The denominator depends only on the class size. -/
@[expose] public section

namespace Green27.Cover
open Finset Half Extremal Tableaux
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {U V P R : Finset G} {x a : G} {d L : ℕ}

lemma centered (s : Multiset G) (hs : ∀ z ∈ s, z ∈ U) (a : G) :
    s.sum - s.card • a = ∑ z ∈ U, s.count z • (z-a) := by
  have sub : s.toFinset ⊆ U := fun z hz => hs _ (Multiset.mem_toFinset.mp hz)
  rw [← sum_subset sub (f := fun z => s.count z • (z-a)) (fun z _ hn =>
    by simp [Multiset.count_eq_zero.mpr (fun h => hn (Multiset.mem_toFinset.mpr h))])]
  rw [← Finset.sum_multiset_map_count s (fun z => z-a)]
  clear sub hs
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons,
        Multiset.sum_cons, ← ih, succ_nsmul]
    abel

/-- With just one root in U, a fixed length admits at most 3^|U|
normal forms modulo the errors. Apply this to an arithmetic progression. -/
lemma denominator (hd : 0 < d) (small : U.card < d) (nz : 0 ∉ U)
    (ha : a ∈ U) (hx : x ∈ U)
    (esc : ∀ W ⊆ U, W.Nonempty → a ∉ W → 0 ∉ W →
      ∃ z ∈ W, ∃ b ∈ U, b ∉ W ∧ Arrow U P 3 L z b) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 3^d ∧ Cost P (2*(3^d*5^d*L)) (j • (x-a)) := by
  obtain ⟨R, ar, zr, size, w, hw, rules⟩ := cut_levels _ hd (by decide : 3 ≤ 4) esc
  have sr : R.card ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left d (show 3 ≤ R.card by omega)
    omega
  have inside (z) (hz : z ∈ U) (ne : z ≠ a) : z ∉ R := by
    intro hr
    have az : a ≠ 0 := by rintro rfl; contradiction
    have zz : z ≠ 0 := by rintro rfl; contradiction
    have sub : ({z, a, 0} : Finset G) ⊆ R := insert_subset hr
        (insert_subset ar (singleton_subset_iff.mpr zr))
    have h := (card_le_card sub).trans sr
    simp [ne, zz, az] at h
  let N := 3^d
  let T := N*5^d*L
  have make (i : Fin (N+1)) :
      ∃ s : Multiset G, s.card=N ∧ (∀ z ∈ s, z ∈ U) ∧
      (∀ z ∈ U, z ≠ a → s.count z < 3) ∧
      Cost P T (i.val • (x-a)-(s.sum-N • a)) := by
    let m := Multiset.replicate i.val x + Multiset.replicate (N-i.val) a
    have le : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
    have sz : m.card=N := by simp [m, Nat.add_sub_of_le le]
    have sub : ∀ z ∈ m, z ∈ U := by
      intro z hz
      rcases Multiset.mem_add.mp hz with h|h
      · exact (Multiset.eq_of_mem_replicate h).symm ▸ hx
      · exact (Multiset.eq_of_mem_replicate h).symm ▸ ha
    obtain ⟨s, hc, hs, cap, e⟩ := normal (by decide : 0 < 3) w hw rules (N*5^d) m sub sz (by omega)
    refine ⟨s, hc, hs, fun z hz ne => cap z (inside z hz ne), ?_⟩
    rw [show i.val • (x-a)-(s.sum-N • a)=m.sum-s.sum by
      simp only [m, Multiset.sum_add, Multiset.sum_replicate, smul_sub]
      nth_rw 1 [show N • a = i.val • a + (N-i.val) • a by rw [← add_smul, Nat.add_sub_of_le le]]
      abel]
    exact e
  choose s hc hs cap e using make
  let f (i : Fin (N+1)) (z : U) : Fin 3 :=
    ⟨(s i).count z.val % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) small.le))
  have same : (s i).sum-N • a = (s j).sum-N • a := by
    have u (b) := centered _ (hs b) a
    simp only [hc] at u
    rw [u, u]
    apply sum_congr rfl
    intro z hz
    by_cases h : z=a
    · simp [h]
    have eq' := congrArg Fin.val (congrFun eq ⟨z, hz⟩)
    simp only [f, Nat.mod_eq_of_lt (cap i z hz h), Nat.mod_eq_of_lt (cap j z hz h)] at eq'
    rw [eq']
  have diff := (e i).minus (e j)
  rw [same, sub_sub_sub_cancel_right] at diff
  have decr (l k : ℕ) (le : k ≤ l) : (l-k) • (x-a) = l • (x-a) - k • (x-a) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← add_smul, Nat.sub_add_cancel le]
  rw [two_mul]
  rcases lt_or_gt_of_ne ne with h|h
  · have lt : i.val < j.val := h
    refine ⟨j.val-i.val, by omega, show j.val-i.val ≤ N by omega, ?_⟩
    rw [decr _ _ lt.le]
    exact diff.rev
  have lt : j.val < i.val := h
  refine ⟨i.val-j.val, by omega, show i.val-j.val ≤ N by omega, ?_⟩
  rw [decr _ _ lt.le]
  exact diff

/-- A trap is closed under every output of every available rule. -/
def Trap (E : G → G → Prop) (U : Finset G) :=
  ∀ x ∈ U, ∀ y, E x y → y ∈ U

omit [AddCommGroup G] in
lemma trap_roots (E : G → G → Prop) (V : Finset G)
    (big : ∀ U ⊆ V, U.Nonempty → Trap E U → d ≤ U.card) :
    ∃ B : Finset G, d*B.card ≤ V.card ∧
      ∀ U ⊆ V, U.Nonempty → Trap E U → ∃ a ∈ U, a ∈ B := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    let F := V.powerset.filter fun U => U.Nonempty ∧ Trap E U
    by_cases ok : F.Nonempty
    case neg =>
      exact ⟨∅, by simp, fun U hu ne ht => (ok ⟨U,
          mem_filter.mpr ⟨mem_powerset.mpr hu, ne, ht⟩⟩).elim⟩
    obtain ⟨U, hu, minimal⟩ := F.exists_min_image card ok
    obtain ⟨u, ne, ct⟩ := mem_filter.mp hu
    have uv := mem_powerset.mp u
    obtain ⟨a, ha⟩ := ne
    have lt : V \ U ⊂ V := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨a, uv ha, fun h => (mem_sdiff.mp h).2 ha⟩
    obtain ⟨B, hb, hit⟩ := ih _ lt (fun W h => big W (h.trans sdiff_subset))
    refine ⟨insert a B, ?_, fun W hw wn wt => ?_⟩
    · have h := Nat.mul_le_mul_left d (card_insert_le a B)
      rw [mul_add, mul_one] at h
      have := big U uv ⟨a, ha⟩ ct
      have := card_sdiff_add_card_eq_card uv
      omega
    by_cases hn : (U ∩ W).Nonempty
    · have i : Trap E (U ∩ W) := fun x hx y hy => mem_inter.mpr
        ⟨ct x (mem_inter.mp hx).1 y hy, wt x (mem_inter.mp hx).2 y hy⟩
      have l := minimal (U ∩ W) (mem_filter.mpr
        ⟨mem_powerset.mpr (inter_subset_left.trans uv), hn, i⟩)
      have eq := eq_of_subset_of_card_le inter_subset_left l
      exact ⟨a, (mem_inter.mp (show a ∈ U ∩ W by rwa [eq])).2, mem_insert_self _ _⟩
    have sub : W ⊆ V \ U := fun x hx => mem_sdiff.mpr
      ⟨hw hx, fun h => hn ⟨x, mem_inter.mpr ⟨h, hx⟩⟩⟩
    obtain ⟨b, bw, bb⟩ := hit W sub wn wt
    exact ⟨b, bw, mem_insert_of_mem bb⟩

def Links (V P : Finset G) (L : ℕ) (x y : G) := y ∈ V ∧ Arrow V P 3 L x y

lemma powers (hd : 0 < d) (zero : (0:G) ∈ V)
    (big : ∀ U ⊆ V \ R, U.Nonempty → Trap (Links V P L) U → d ≤ U.card) :
    ∃ B : Finset G, d*B.card ≤ 2*V.card + d*(R.card+2) ∧
    ∃ w : G → ℕ, (∀ x, w x ≤ 5^d) ∧
      ∀ x ∈ V, x ∉ B → ∃ y ∈ V, Arrow V P 3 L x y ∧ 3*w x < w y := by
  obtain ⟨B, hb, hit⟩ := trap_roots _ _ big
  let E := fun x y => (x ∈ B ∪ R ∧ y=0) ∨ Arrow V P 3 L x y
  have leave : ∀ U ⊆ V, U.Nonempty → (0:G) ∉ U → 0 ∉ U →
      ∃ z ∈ U, ∃ b ∈ V, b ∉ U ∧ E z b := by
    intro U sub un nz _
    by_contra! no
    have out (x) (hx : x ∈ U) : x ∉ B ∪ R := fun h => no _ hx _ zero nz (.inl ⟨h, rfl⟩)
    have ct : Trap (Links V P L) U := fun x hx y h => Classical.byContradiction fun ny =>
      no _ hx _ h.1 ny (.inr h.2)
    obtain ⟨a, ha, h⟩ := hit U (fun x hx => mem_sdiff.mpr
      ⟨sub hx, fun h => out _ hx (mem_union_right _ h)⟩) un ct
    exact out _ ha (mem_union_left _ h)
  obtain ⟨F, _, _, sz, w, hw, steps⟩ := cut_levels E hd (by decide : 3 ≤ 4) leave
  refine ⟨F ∪ (B ∪ R), ?_, w, hw, fun x hx no => ?_⟩
  · have h := Nat.mul_le_mul_left d ((card_union_le F (B ∪ R)).trans
      (Nat.add_le_add_left (card_union_le B R) _))
    simp only [mul_add] at h ⊢
    have := hb.trans (card_le_card (show V \ R ⊆ V from sdiff_subset))
    omega
  obtain ⟨y, hy, e, up⟩ := steps x hx (fun h => no (mem_union_left _ h))
  exact ⟨y, hy, e.resolve_left (fun h => no (mem_union_right _ h.1)), up⟩

lemma restrict_rule (ct : Trap (Links V P L) U) (xU : x ∈ U)
    (link : Links V P L x a) : Arrow U P 3 L x a := by
  obtain ⟨ha, w, hw, err⟩ := link
  unfold Arrow
  rw [show 3-1 = 2 by decide, two_nsmul] at hw ⊢
  obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.mp hw
  have step (b c) (hb : b ∈ V) (hc : c ∈ V)
      (e : Cost P L (3 • x - (b+(a+c)))) : b ∈ U :=
    ct x xU b ⟨hb, a+c, by rw [show 3-1 = 2 by decide, two_nsmul]; exact add_mem_add ha hc, e⟩
  exact ⟨_, add_mem_add (step b c hb hc (by rwa [show b+(a+c)=a+(b+c) by abel]))
    (step c b hc hb (by rwa [show c+(a+b)=a+(b+c) by abel])), err⟩

lemma trap_size (hd : 0 < d) (zr : (0:G) ∈ R)
    (move : ∀ x ∈ V \ R, ∃ y, y ≠ x ∧ Links V P L x y)
    (far : ∀ x ∈ V \ R, ∀ a ∈ V, x ≠ a → ∀ j : ℕ, 0 < j → j ≤ 3^d →
      ¬ Cost P (2*(3^d*5^d*L)) (j • (x-a)))
    (U) (hu : U ⊆ V \ R) (un : U.Nonempty) (ct : Trap (Links V P L) U) : d ≤ U.card := by
  let E := Links V P L
  let F := U.powerset.filter fun W => W.Nonempty ∧ Trap E W
  obtain ⟨W, hw, hm⟩ := F.exists_min_image card
    ⟨U, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, un, ct⟩⟩
  obtain ⟨sw, ⟨x, hx⟩, wc⟩ := mem_filter.mp hw
  have wu := mem_powerset.mp sw
  have xv := hu (wu hx)
  obtain ⟨a, ne, h⟩ := move x xv
  have ha := wc x hx a h
  apply le_trans _ (card_le_card wu)
  by_contra! sm
  have nz : 0 ∉ W := fun h => (mem_sdiff.mp (hu (wu h))).2 zr
  apply False.elim
  have esc : ∀ J ⊆ W, J.Nonempty → a ∉ J → (0:G) ∉ J →
      ∃ z ∈ J, ∃ b ∈ W, b ∉ J ∧ Arrow W P 3 L z b := by
    intro J sub jn aj _
    by_contra! no
    have jc : Trap E J := fun z hz b l => Classical.byContradiction fun n =>
      no z hz b (wc _ (sub hz) _ l) n (restrict_rule wc (sub hz) l)
    have le := hm J (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans wu), jn, jc⟩)
    exact aj (eq_of_subset_of_card_le sub le ▸ ha)
  obtain ⟨j, hj, b, e⟩ := denominator hd sm nz ha hx esc
  exact far _ xv _ h.1 ne.symm _ hj b e

end
end Green27.Cover

namespace Green27.Cover
open Finset Half Tableaux
open scoped Classical Pointwise
noncomputable section
variable {p d L : ℕ} [Fact p.Prime] {P : Finset (ZMod p)}

def fractions (P : Finset (ZMod p)) (k : ℕ) :=
  (range (k+1)).biUnion fun j => P.image (fun x => x / (j : ZMod p))

lemma fractions_bound (P : Finset (ZMod p)) (k : ℕ) :
    (fractions P k).card ≤ (k+1)*P.card := by
  unfold fractions
  simpa only [card_range] using card_biUnion_le_card_mul (range (k+1))
    (fun j => P.image (fun x => x / (j:ZMod p))) P.card (fun _ _ => card_image_le)

private lemma divide_cost (x : ZMod p) (j k : ℕ) (le : j ≤ k)
    (h : Cost P L x) : Cost (fractions P k) L (x / (j : ZMod p)) := by
  have step {z} (hz : z ∈ P) : z / (j:ZMod p) ∈ fractions P k :=
    mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_image_of_mem _ hz⟩
  unfold Cost at *
  induction L generalizing x with
  | zero =>
    rw [zero_smul, mem_zero] at h
    simp [h]
  | succ l ih =>
    rw [succ_nsmul] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp h
    rw [add_div]
    apply add_mem_add (ih a ha)
    rcases mem_insert.mp hb with rfl|h
    · rw [zero_div]; exact Color.signed_zero _
    rcases mem_union.mp h with m|m
    · exact Color.mem_signed (step m)
    obtain ⟨v, hv, rfl⟩ := mem_neg.mp m
    rw [neg_div]
    exact mem_insert_of_mem (mem_union_right _ (neg_mem_neg (step hv)))

lemma fraction_near {x a : ZMod p} (hp : 3^d < p) {j : ℕ} (pos : 0 < j) (le : j ≤ 3^d)
    (e : Cost P L (j • (x-a))) : Cost (fractions P (3^d)) L (x-a) := by
  have nz : (j : ZMod p) ≠ 0 := by
    intro h
    have := ZMod.val_natCast_of_lt (le.trans_lt hp)
    rw [h, ZMod.val_zero] at this
    omega
  have h := divide_cost _ j _ le e
  rwa [nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ nz] at h

end
end Green27.Cover
