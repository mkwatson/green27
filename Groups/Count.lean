/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.Packing

@[expose] public section
namespace Green27.Groups.Packing
open Finset Half Tableaux Relative Radius Referee
open scoped Pointwise Classical
noncomputable section
set_option maxHeartbeats 900000
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite H]
  {S V P D : Finset H} {n d b r e : ℕ}

/-- Projected balance gives an approximate binary substitution. If every
alternative remained in a single slice, that slice itself would be balanced. -/
lemma move (bal : Balanced S) (sub : V ⊆ S) (cv : Covers S V P e) (sn : S.card ≤ n)
    (small : Mixed.ways P.card ((1+n)*e) < q H) {x : H} (hx : x ∈ V) :
    ∃ y, y ≠ x ∧ Mixed.Links (fun _ => 2) V P (4*e) x y := by
  let U := S.filter (fun a => Cost P e (a-x))
  have ne : U.Nonempty := ⟨x,mem_filter.mpr ⟨sub hx,by rw [sub_self]; exact Cost.zero _ _⟩⟩
  have no : ¬Balanced U := by
    intro h
    have l := h.orbit ne ((card_filter_le _ _).trans sn)
    have c : U ⊆ {x} + (e • signed P) := fun u hu =>
      mem_add.mpr ⟨x,mem_singleton_self _,u-x,(mem_filter.mp hu).2,by abel⟩
    have low := l.trans (card_le_card (nsmul_subset_nsmul_left c))
    rw [nsmul_add,nsmul_singleton,card_singleton_add,←mul_nsmul,mul_comm e] at low
    exact small.not_ge (low.trans (Mixed.ways_bound _ le_rfl _))
  by_contra! bad
  apply no
  intro a ha
  obtain ⟨sa,ca⟩ := mem_filter.mp ha
  obtain ⟨u,hu,v,hv,eq,diff⟩ := bal a sa
  obtain ⟨y,hy,cy⟩ := cv u hu
  obtain ⟨z,hz,cz⟩ := cv v hv
  have cost : Cost P (4*e) ((2:ℕ) • x-(y+z)) := by
    have c : Cost P e (a-x) := ca
    rw [two_nsmul, show x+x-(y+z)=(u-y+(v-z))-(a-x+(a-x)) by
      rw [←add_sub_add_comm u,←add_sub_add_comm a,eq]; abel,show 4*e=e+e+(e+e) by omega]
    exact (cy.plus cz).minus (c.plus c)
  have yx : y=x := Classical.byContradiction fun m => bad y m
    ⟨hy,z,by simpa using hz,cost⟩
  have zx : z=x := Classical.byContradiction fun m => bad z m
    ⟨hz,y,by simpa using hy,by rwa [add_comm z y]⟩
  exact ⟨u,mem_filter.mpr ⟨hu,yx ▸ cy⟩,v,mem_filter.mpr ⟨hv,zx ▸ cz⟩,eq,diff⟩

lemma growth (zero : (0:H) ∈ V) (bal : Balanced S) (sub : V ⊆ S)
    (cv : Covers S V P e) (sn : S.card ≤ n) (st : Stable V P d r e b)
    (hd : 0 < d) (den : 6^d < q H) (small : Mixed.ways P.card ((1+n)*e) < q H) :
    ∃ u : ℕ, d*u ≤ 2*V.card+d*(2*b+5) ∧
      let t := (1+n)+6*V.card+(1+n)
      q H ≤ 2^V.card * Mixed.ways u t * Mixed.ways P.card (t*7^d*(4*e)) *
        Mixed.ways P.card ((1+n)*e) := by
  let L := 4*e
  let M := 8*(6^d*7^d)*e
  let D := divisions P d
  let R := insert 0 (V.filter (paired V (M • signed D)))
  have len : D.card ≤ (6^d+1)*P.card := by
    unfold D divisions
    exact (card_biUnion_le_card_mul _ _ P.card (fun _ _ => card_image_le)).trans_eq
      (by rw [card_range])
  have bound : R.card ≤ 2*b+3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (st _ (len.trans (Nat.le_add_right _ _))) _)
  have far : ∀ x ∈ V \ R, ∀ a ∈ V, x ≠ a → ∀ j : ℕ, 0 < j → j ≤ 6^d →
      ¬ Cost P (2*(6^d*7^d*L)) (j • (x-a)) := by
    intro x hx a ha ne j jp jl c
    have g := div_cost c jl
    rw [undo_apply j (Nat.coprime_of_lt_minFac jp.ne' (jl.trans_lt den)),
      show 2*(6^d*7^d*L) = M by unfold M L; ring] at g
    exact (mem_sdiff.mp hx).2 (mem_insert_of_mem (mem_filter.mpr
      ⟨(mem_sdiff.mp hx).1,a,ha,ne.symm,g⟩))
  obtain ⟨B,bc,free⟩ := Mixed.signed_growth (k := fun _ => 2) zero
    (show (0:H) ∈ R from mem_insert_self _ _) (fun _ => by decide) (fun _ => by decide)
    hd (fun x hx => move bal sub cv sn small (mem_sdiff.mp hx).1) far
  refine ⟨B.card,bc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega)) _),?_⟩
  intro t
  have l := bal.orbit ⟨_,sub zero⟩ sn
  have c : S ⊆ signed V + (e • signed P) := by
    intro a ha
    obtain ⟨x,hx,h⟩ := cv _ ha
    exact mem_add.mpr ⟨x,Color.mem_signed hx,a-x,h,by abel⟩
  have low := l.trans (card_le_card (nsmul_subset_nsmul_left c))
  rw [nsmul_add,←mul_nsmul,mul_comm e] at low
  have h := free (1+n)
  simp only [prod_const] at h
  exact low.trans (card_add_le.trans (Nat.mul_le_mul
    (h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Mixed.ways_bound B le_rfl _))
      (Mixed.ways_bound P le_rfl _))) (Mixed.ways_bound P le_rfl _)))

def errorLetters (d n : ℕ) := budget d * (2048*(Nat.sqrt n+1))
def errorLength (d n : ℕ) := 10*n * 7^d * (4*budget d)
def errorCount (d n : ℕ) := Mixed.ways (errorLetters d n) (errorLength d n)

/-- The bound separates the binary digits, the roots and two small error terms. -/
theorem count {A : Finset G} {f : G →+ H} (ok : NoUniqueSums A) (z : 0 ∈ A)
    (cov : TwoSheet f) (hd : 0 < d) (den : 6^d < q H) :
    let n := A.card
    let b := n/d+1
    q H ≤ 2^(n/2+5*b) * Mixed.ways (7*b) (10*n) * errorCount d n * errorCount d n := by
  intro n b
  have pos : 1 ≤ n := card_pos.mpr ⟨_,z⟩
  let r := Nat.sqrt n+1
  let S := A.image f
  have sz : S.card ≤ n := card_image_le
  have zero : (0:H) ∈ S := mem_image.mpr ⟨0,z,map_zero _⟩
  obtain ⟨V,P,e,sub,vz,ep,el,pc,cv,st⟩ := compress (r:=r) zero sz d hd
  have vn := (card_le_card sub).trans sz
  have half' := half ok sub cv st ep (Nat.succ_pos _)
    (vn.trans (by simpa [sq,r] using (Nat.lt_succ_sqrt n).le))
  have v : V.card ≤ n/2+5*b := by change 2*V.card ≤ n+10*b at half'; omega
  have cheap : Mixed.ways P.card ((1+n)*e) ≤ errorCount d n := by
    apply ways_mono pc
    unfold errorLength
    apply Nat.mul_le_mul
    · exact le_trans (by omega : 1+n ≤ 10*n) (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  by_cases sm : Mixed.ways P.card ((1+n)*e) < q H
  · obtain ⟨u,cu,low⟩ := growth vz (cov.project ok) sub cv sz st hd den sm
    have us : u ≤ 7*b := by
      have h := (Nat.div_lt_iff_lt_mul hd).mp (show n/d < b from Nat.lt_succ_self _)
      apply Nat.le_of_mul_le_mul_left _ hd
      unfold b at *
      nlinarith only [cu,h,vn,Nat.zero_le (d*(n/d))]
    have t : (1+n)+6*V.card+(1+n) ≤ 10*n := by omega
    exact low.trans (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) v) (ways_mono us t))
      (ways_mono pc (Nat.mul_le_mul (Nat.mul_le_mul_right _ t) (Nat.mul_le_mul_left 4 el)))) cheap)
  have wp : 0 < errorCount d n := ways_pos _ _
  exact ((le_of_not_gt sm).trans cheap).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by positivity) (ways_pos _ _)) wp))

end
end Green27.Groups.Packing
