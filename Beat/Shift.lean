/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Beat.SingleRoot
public import Beat.Block

@[expose] public section

/-!
# One shift suffices

Two different points without a ternary rule force every common shift
outside the square. A single generic record then forces the same shift
on a strict majority of the records. The majority intersects the records
covering any prescribed target.
-/

namespace Green27.Beat
open Finset Extremal
open scoped Pointwise Classical
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1100000

variable {p : ℕ} [Fact p.Prime] {W J : Finset (ZMod p)}
  {t c : ZMod p → ZMod p} {a b : ZMod p}

def Supplies (W : Finset (ZMod p)) (s x : ZMod p) :=
  ∃ v ∈ W, x+x+x=s+v

/-- The two short-relation exclusions needed at a single input letter. -/
def ClearInput (W Z : Finset (ZMod p)) (d : ZMod p) :=
  (∀ s ∈ Z, ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, d+s=x+y+z →
    x=d ∨ y=d ∨ z=d ∨ (x=y ∧ y=z)) ∧
  (∀ s ∈ Z, ∀ t ∈ Z, ∀ v ∈ W, d+s=v+t → v=d)

private lemma outside_shift (na : ¬ Good W a) (nb : ¬ Good W b) (diff : a ≠ b)
    {s : ZMod p} (ha : Supplies W s a) (hb : Supplies W s b) : s ∉ W+W := by
  intro h
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp h
  obtain ⟨u, hu, eu⟩ := ha
  obtain ⟨v, hv, ev⟩ := hb
  have xa : x = a := by
    by_contra n
    exact na ⟨x, hx, y, hy, u, hu, eu, fun h => n h.1⟩
  have xb : x = b := by
    by_contra n
    exact nb ⟨x, hx, y, hy, v, hv, ev, fun h => n h.1⟩
  exact diff (xa.symm.trans xb)

/-- J indexes the common records of two distinct targets. A record j has
output j and input c j, with 3j = c j + t j. Every target lacking a ternary
rule must be covered on a strict majority of J. -/
theorem common_shift (hp : 3 < p) (na : ¬ Good W a) (nb : ¬ Good W b)
    (diff : a ≠ b) (common : ∀ j ∈ J, Supplies W (t j) a ∧ Supplies W (t j) b)
    (records : ∀ j ∈ J, j ∈ W ∧ j+j+j=c j+t j)
    (major : ∀ x ∈ W, ¬ Good W x →
      J.card < 2 * (J.filter fun j => Supplies W (t j) x).card)
    (clear : ∃ j ∈ J, ClearInput W (J.image t) (c j)) :
    ∃ i ∈ J, t i ∉ W+W ∧ ∀ x ∈ W, ¬ Good W x → Supplies W (t i) x := by
  obtain ⟨i, hi, reg, sep⟩ := clear
  have ti := mem_image_of_mem t hi
  have out := outside_shift na nb diff (common i hi).1 (common i hi).2
  obtain ⟨iw, ei⟩ := records i hi
  have no : ¬ Good W i := by
    rintro ⟨x, hx, y, hy, z, hz, eq, alt⟩
    have e := ei.symm.trans eq
    rcases reg _ ti _ hx _ hy _ hz e with h|h|h|⟨h₁,h₂⟩
    · subst x
      rw [add_assoc] at e
      exact out ((add_left_cancel e).symm ▸ add_mem_add hy hz)
    · subst y
      rw [add_comm x, add_assoc] at e
      exact out ((add_left_cancel e).symm ▸ add_mem_add hx hz)
    · subst z
      rw [add_comm (x+y)] at e
      exact out ((add_left_cancel e).symm ▸ add_mem_add hx hy)
    subst x
    subst y
    have n3 : (3 : ZMod p) ≠ 0 := by
      intro h
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hp
        ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h))
    have zi : z=i := mul_left_cancel₀ n3 (by linear_combination -eq)
    exact alt ⟨zi, zi, zi⟩
  refine ⟨i, hi, out, fun x hx nx => ?_⟩
  let F (y : ZMod p) := J.filter fun j => Supplies W (t j) y
  have ai : J.card < 2*(F i).card := major i iw no
  have ax : J.card < 2*(F x).card := major x hx nx
  have u : (F i ∪ F x).card ≤ J.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h : (F i ∩ F x).Nonempty := card_pos.mp (by
    have := card_union_add_card_inter (F i) (F x)
    omega)
  obtain ⟨j, hj⟩ := h
  obtain ⟨mi, mx⟩ := mem_inter.mp hj
  obtain ⟨jj, v, hv, eq⟩ := mem_filter.mp mi
  have e : c i + t i = v + t j := ei.symm.trans (eq.trans (add_comm _ _))
  have ve := sep _ ti _ (mem_image_of_mem t jj) _ hv e
  rw [ve] at e
  rw [add_left_cancel e]
  exact (mem_filter.mp mx).2

/-- A shift covering all unbalanced points gives actual ternary rules
after adjoining its half. -/
theorem add_half (hp : 2 < p) {s : ZMod p} (out : s ∉ W+W)
    (cover : ∀ x ∈ W, ¬ Good W x → Supplies W s x) :
    ∃ r ∉ W, ∀ x ∈ W, Good (insert r W) x := by
  have n2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
  let r := s / 2
  have eq : r+r = s := (two_mul r).symm.trans (mul_div_cancel₀ s n2)
  have nr : r ∉ W := fun h => out (eq ▸ add_mem_add h h)
  refine ⟨r, nr, fun x hx => ?_⟩
  by_cases g : Good W x
  · obtain ⟨u, hu, v, hv, w, hw, e⟩ := g
    exact ⟨_, mem_insert_of_mem hu, _, mem_insert_of_mem hv, _, mem_insert_of_mem hw, e⟩
  obtain ⟨v, hv, e⟩ := cover x hx g
  exact ⟨_, mem_insert_self _ _, _, mem_insert_self _ _, _, mem_insert_of_mem hv,
    by rw [eq, e], fun h => nr (h.1.symm ▸ hx)⟩

private lemma translate_root {r : ZMod p} (nr : r ∉ W)
    (moves : ∀ x ∈ W, Good (insert r W) x)
    (esc : ∀ S ⊆ W, S.Nonempty → ¬ (∀ x ∈ S, Good S x)) :
    Rooted (W.image fun x => x-r) := by
  have out : 0 ∉ W.image (fun x => x-r) := by
    intro h
    obtain ⟨x, hx, eq⟩ := mem_image.mp h
    exact nr ((sub_eq_zero.mp eq) ▸ hx)
  refine ⟨out, fun S sub ne => ?_⟩
  let Y := W.filter fun x => x-r ∈ S
  have yn : Y.Nonempty := by
    obtain ⟨z,hz⟩ := ne
    obtain ⟨x,hx,eq⟩ := mem_image.mp (sub hz)
    exact ⟨x,mem_filter.mpr ⟨hx,eq.symm ▸ hz⟩⟩
  have fail := esc Y (filter_subset _ _) yn
  push Not at fail
  obtain ⟨x, hx, no⟩ := fail
  obtain ⟨xw, xs⟩ := mem_filter.mp hx
  obtain ⟨a, ha, b, hb, c, hc, e, alt⟩ := moves x xw
  have lift (z) (hz : z ∈ insert r W) : z-r ∈ insert 0 (W.image fun y => y-r) := by
    rcases mem_insert.mp hz with rfl|h
    · simp
    exact mem_insert_of_mem (mem_image_of_mem _ h)
  have recover {z} (hz : z ∈ insert r W) (h : z-r ∈ S) : z ∈ Y := by
    refine mem_filter.mpr ⟨(mem_insert.mp hz).resolve_left ?_, h⟩
    intro eq
    rw [eq, sub_self] at h
    exact out (sub h)
  have some : a-r ∉ S ∨ b-r ∉ S ∨ c-r ∉ S := by
    by_contra! bad
    exact no ⟨a, recover ha bad.1, b, recover hb bad.2.1, c, recover hc bad.2.2, e, alt⟩
  refine ⟨x-r, xs, ?_⟩
  rcases some with h|h|h
  · exact ⟨_, lift a ha, h, _, lift b hb, _, lift c hc, by linear_combination e⟩
  · exact ⟨_, lift b hb, h, _, lift a ha, _, lift c hc, by linear_combination e⟩
  exact ⟨_, lift c hc, h, _, lift a ha, _, lift b hb, by linear_combination e⟩

/-- The chosen root may fail to be reachable. In that case a minimal
closed class provides another root, and its digit sums still suffice. -/
theorem translated_cube (ne : W.Nonempty) {r : ZMod p} (nr : r ∉ W)
    (moves : ∀ x ∈ W, Good (insert r W) x) :
    ∃ a : ZMod p, cube ((W.erase a).image fun x => x-a) 3 = univ := by
  let F := W.powerset.filter fun S => S.Nonempty ∧ ∀ x ∈ S, Good S x
  by_cases h : F.Nonempty
  case neg =>
    have miss : ∀ S ⊆ W, S.Nonempty → ¬ (∀ x ∈ S, Good S x) :=
      fun S sub sn ok => h ⟨S,mem_filter.mpr ⟨mem_powerset.mpr sub,sn,ok⟩⟩
    refine ⟨r, ?_⟩
    rw [erase_eq_of_notMem nr]
    exact rooted_cube (translate_root nr moves miss) (ne.image _)
  obtain ⟨S,hs,least⟩ := F.exists_min_image card h
  obtain ⟨sw, ⟨a,ha⟩, ok⟩ := mem_filter.mp hs
  have both : (S.erase a).Nonempty := by
    obtain ⟨u, hu, v, hv, w, hw, _, diff⟩ := ok a ha
    by_contra empty
    have eq (x) (hx : x ∈ S) : x = a :=
      Classical.byContradiction fun n => empty ⟨_,mem_erase.mpr ⟨n,hx⟩⟩
    exact diff ⟨eq _ hu, eq _ hv, eq _ hw⟩
  have localMoves : ∀ x ∈ S.erase a, Good (insert a (S.erase a)) x := by
    rw [insert_erase ha]
    exact fun x hx => ok x (erase_subset _ _ hx)
  have miss : ∀ Y ⊆ S.erase a, Y.Nonempty → ¬ (∀ x ∈ Y, Good Y x) := by
    intro Y sub yn active
    have yw := sub.trans ((erase_subset _ _).trans (mem_powerset.mp sw))
    have low := least Y (mem_filter.mpr ⟨mem_powerset.mpr yw,yn,active⟩)
    exact (card_lt_card (erase_ssubset ha)).not_ge (low.trans (card_le_card sub))
  have full := rooted_cube (translate_root (show a ∉ S.erase a from fun h => (mem_erase.mp h).1 rfl) localMoves miss) (both.image _)
  have sub : S.erase a ⊆ W.erase a := fun x hx =>
    mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_powerset.mp sw (mem_erase.mp hx).2⟩
  refine ⟨a, eq_univ_of_forall fun x => ?_⟩
  apply cube_mono (image_mono (fun y : ZMod p => y-a) sub) (by decide)
  rw [full]
  exact mem_univ x

end
end Green27.Beat
