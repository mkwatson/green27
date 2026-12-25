module
public import Sign.Root
@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable {p a : ℕ} [Fact p.Prime] {A W C E L : Finset (ZMod p)}
  {t i c r : ZMod p} {f : ZMod p → ZMod p}

/-- The two ways a single offset might replace almost every triple,
in the absence of a residual point. -/
def Mode (A W : Finset (ZMod p)) (t : ZMod p) (f : ZMod p → ZMod p) :=
  (t ∉ W+W ∧ ∀ c, f c=c) ∨
    ∃ r ∈ W, ¬ Good W r ∧ r+r ∉ A ∧ t=r+r ∧ ∀ c, f c=r

def responses (C W : Finset (ZMod p)) (t : ZMod p) (f : ZMod p → ZMod p) (x : ZMod p) :=
  C.filter fun c => ∃ y ∈ W, t+c+f c=triple x+y ∧ c ≠ y

lemma Mode.mem (h : Mode A W t f) (hc : c ∈ W) : f c ∈ W := by
  rcases h with ⟨_,e⟩|⟨r,hr,_,_,_,e⟩ <;> rw [e] <;> assumption

lemma Mode.low {u v x y : ZMod p} (h : Mode A W t f)
    (hu : u ∈ W) (hv : v ∈ W) (hx : x ∈ W) (hy : y ∈ W) (hc : c ∈ W)
    (ac : u+v ∈ A) (bc : x+y ∈ A)
    (reg : Regular W {t,f 0} c) (eq : t+c+f c=u+v+(x+y)) : high4 u v x y := by
  by_contra k
  rcases h with ⟨out,e⟩|⟨r,hr,nr,miss,rfl,e⟩
  · have h := reg [u,v,x,y] [c,c] (.inl (by simp)) (by simp [hu,hv,hx,hy]) (by simp [hc])
      (capFour k) (cap2 _ _) (stamp (by
        apply mem_insert.mpr; left; rw [e] at eq; simp; linear_combination -eq))
    simp only [occ] at h
    have m : (c=u ∧ c=v) ∨ (c=u ∧ c=x) ∨ (c=u ∧ c=y) ∨
        (c=v ∧ c=x) ∨ (c=v ∧ c=y) ∨ (c=x ∧ c=y) := by
      split_ifs at h <;> first | omega | tauto
    rw [e] at eq
    apply out
    rcases m with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
    · exact mem_add.mpr ⟨_,hx,_,hy,by linear_combination -eq+i+j⟩
    · exact mem_add.mpr ⟨_,hv,_,hy,by linear_combination -eq+i+j⟩
    · exact mem_add.mpr ⟨_,hv,_,hx,by linear_combination -eq+i+j⟩
    · exact mem_add.mpr ⟨_,hu,_,hy,by linear_combination -eq+i+j⟩
    · exact mem_add.mpr ⟨_,hu,_,hx,by linear_combination -eq+i+j⟩
    · exact mem_add.mpr ⟨_,hu,_,hv,by linear_combination -eq+i+j⟩
  have rel : triple r+c=u+v+(x+y) := by rw [e] at eq; unfold triple; linear_combination eq
  have n := original nr hu hv hx hy rel (by
    rintro (⟨a,_⟩|⟨b,_⟩)
    · exact miss (a.symm ▸ ac)
    exact miss (b.symm ▸ bc))
  have z := reg [u,v,x,y] [c] (.inl (by simp)) (by simp [hu,hv,hx,hy]) (by simp [hc])
    (capFour k) (by intro i; simp [occ]; split <;> decide) (by
      have m := (Half.unit (mem_insert_self (r+r) ({f 0} : Finset (ZMod p)))).plus
        (Half.unit (mem_insert_of_mem (mem_singleton_self (f 0))))
      convert m.up Subset.rfl (show 1+1 ≤ 256 by decide) using 1
      rw [e] at eq; simp [e]; linear_combination -eq)
  push Not at n
  simp [occ,n.1,n.2.1,n.2.2.1,n.2.2.2] at z

namespace Frame
variable (H : Frame A W C E a)
include H

lemma responses_le (mode : Mode A W t f) (x : ZMod p) :
    (responses C W t f x).card ≤ 3 := by
  let S := responses C W t f x
  change S.card ≤ 3
  rcases S.eq_empty_or_nonempty with e|⟨c,hc⟩
  · simp [e]
  obtain ⟨cc,y,hy,eq,cy⟩ := mem_filter.mp hc
  have test (d) (hd : d ∈ S \ {c,y}) : t+d+f d=triple x+c := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hd
    obtain ⟨dc,v,hv,e,_⟩ := mem_filter.mp m
    have cd : c ≠ d := fun z => n (mem_insert.mpr (.inl z.symm))
    have dy : d ≠ y := fun z => n (mem_insert.mpr (.inr (mem_singleton.mpr z)))
    suffices c=v by rwa [this]
    by_contra cv
    rcases mode with ⟨_,k⟩|⟨r,_,_,_,_,k⟩
    · rw [k] at e eq
      have z := H.reg _ cc [c,c,v] [d,d,y] (.inl (by simp)) (by simp [H.sub cc,hv])
        (by simp [H.sub dc,hy]) (cap3 (by tauto)) (cap3 (by tauto))
        (plain (by simp; linear_combination eq-e))
      simp [occ,cv,cd,cy] at z
    rw [k] at e eq
    exact (H.sid cc hv (H.sub dc) hy (by linear_combination eq-e)).elim
      (fun z => cd z.1) (fun z => cy z.1)
  have one : (S \ {c,y}).card ≤ 1 := by
    apply atMost
    intro d hd b hb
    have e := (test _ hd).trans (test _ hb).symm
    rcases mode with ⟨_,k⟩|⟨r,_,_,_,_,k⟩
    · rw [k,k] at e
      have q := H.sid (mem_filter.mp (sdiff_subset hd : d ∈ S)).1
        (H.sub (mem_filter.mp (sdiff_subset hd : d ∈ S)).1)
        (H.sub (mem_filter.mp (sdiff_subset hb : b ∈ S)).1)
        (H.sub (mem_filter.mp (sdiff_subset hb : b ∈ S)).1) (by linear_combination e)
      exact q.elim And.left And.left
    rw [k,k] at e
    exact add_left_cancel (add_right_cancel e)
  have := card_le_two (a := c) (b := y)
  have := remove S {c,y}
  omega

lemma force (hp : 3 < p) (empty : E=∅) (mode : Mode A W t f)
    (li : ∀ j ∈ L, triple j-t ∈ C)
    (hc : c ∈ C) (eq : triple i=t+c) (reg : Regular W {t,f 0} c)
    (ai : i+i ∈ A) (ci : i+f c ∈ A) :
    c ∈ (W \ L).biUnion (responses C W t f) := by
  obtain ⟨u,hu,v,hv,k,n⟩ := H.ok _ ai _ ci
  obtain ⟨x,hx,y,hy,rfl⟩ := (H.dec hu).resolve_right (by simp [empty])
  obtain ⟨z,hz,w,hw,rfl⟩ := (H.dec hv).resolve_right (by simp [empty])
  have e : t+c+f c=x+y+(z+w) := by unfold triple at eq; linear_combination k-eq
  obtain ⟨j,hj,m,hm,q,b⟩ := high_out hx hy hz hw
    (mode.low hx hy hz hw (H.sub hc) hu hv reg e)
  have rel := e.trans q
  have dbl : j+j ∈ A := b.elim (fun h => h.1 ▸ hu) (fun h => h.1 ▸ hv)
  have no : c ≠ m := by
    intro h
    rcases mode with ⟨_,g⟩|⟨r,_,_,miss,er,g⟩
    · have same : j=i := triple_inj hp (by rw [g] at rel; linear_combination -eq+h-rel)
      rw [← h,same,← g c] at b
      exact n (by grind)
    have same : j=r := triple_inj hp (by
      rw [er,g] at rel; unfold triple at *; linear_combination -rel+h)
    exact miss (same ▸ dbl)
  have jl : j ∉ L := by
    intro h
    have u := H.sid hc (mode.mem (H.sub hc)) (H.sub (li j h)) hm
      (by linear_combination rel)
    have ce := u.elim And.left (fun z => (no z.1).elim)
    have fj := u.elim And.right (fun z => (no z.1).elim)
    have same : j=i := triple_inj hp (by linear_combination -eq-ce)
    rw [same,← fj] at b
    exact n (by grind)
  exact mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hj,jl⟩,mem_filter.mpr ⟨hc,m,hm,rel,no⟩⟩
end Frame
end
end Green27.Sign
