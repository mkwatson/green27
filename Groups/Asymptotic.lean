/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.DoubleCover

@[expose] public section
namespace Green27.Groups
open Real Finset Filter
open scoped Classical
noncomputable section

def bits (p : ℕ) := log p/log 2

lemma bits_nonneg (p : ℕ) : 0 ≤ bits p :=
  div_nonneg (log_natCast_nonneg _) (log_nonneg (by norm_num))

lemma bits_large (t : ℝ) : ∃ N : ℕ, ∀ p : ℕ, N ≤ p → t ≤ bits p := by
  obtain ⟨N,h⟩ := exists_nat_gt (exp (t * log 2))
  refine ⟨N, fun p hp => (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr ?_⟩
  simpa using log_le_log (exp_pos _) (h.le.trans (Nat.cast_le.mpr hp))

lemma bits_of_pow {p n : ℕ} (hp : 0 < p) (e : p ≤ 2^n) : bits p ≤ n := by
  have h := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr e)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
  exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr h

lemma binary_seed (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → ∃ S : Finset (ZMod p),
      S.Nonempty ∧ Balanced S ∧ (S.card:ℝ) ≤ (1+ε)*bits p := by
  obtain ⟨k, h⟩ := exists_nat_gt (max (2:ℝ) (2/ε))
  have hk : 2 ≤ k := by exact_mod_cast ((le_max_left _ _).trans h.le : (2:ℝ) ≤ k)
  have ke := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt h)
  obtain ⟨m, hm⟩ := bits_large (2*(2*k+66)/ε)
  refine ⟨max 16 m,fun p hp => ?_⟩
  have pr : 16 ≤ p := by omega
  have l : 4 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  let n := Nat.log 2 p - 4
  have en := Binary.endQ (by omega : 0 < p) (by unfold n; omega : Nat.log 2 p = n+4)
  have sn : (Binary.seed p n k).Nonempty := by
    unfold Binary.seed
    exact (((nonempty_range_iff.mpr (Nat.succ_ne_zero n)).image _).inl.inl.inl.inl)
  refine ⟨_,sn,Binary.seed_balanced pr hk en,(Nat.cast_le.mpr (Binary.seed_card hk en)).trans ?_⟩
  have a : (n:ℝ) ≤ bits p := by
    have le : (Nat.log 2 p:ℝ) ≤ bits p := by
      simpa only [Nat.cast_ofNat,logb,bits] using Real.natLog_le_logb p 2
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans le
  have b : (↑(n/k):ℝ)*k ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
  have c := (div_le_iff₀ he).mp (hm p (by omega))
  have d : 2*(↑(n/k):ℝ) ≤ bits p*ε := by
    nlinarith only [mul_le_mul_of_nonneg_right (b.trans a) he.le,
      mul_le_mul_of_nonneg_right ke.le (Nat.cast_nonneg (α:=ℝ) (n/k))]
  push_cast
  linarith only [a,c,d]

theorem ordered_upper_asymptotic (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (G : Type*) [Group G] [Finite G], N ≤ q G →
      (orderedMin G:ℝ) ≤ (1+ε)*bits (q G) := by
  obtain ⟨N,h⟩ := binary_seed ε he
  refine ⟨max N 2,?_⟩
  intro G _ _ large
  have dv : q G ∣ Nat.card G := Nat.minFac_dvd _
  have pr := leastPrime G ((show 2 ≤ q G by omega).trans (Nat.le_of_dvd Nat.card_pos dv))
  obtain ⟨S,ne,bal,le⟩ := h (q G) (by omega)
  exact (Nat.cast_le.mpr (balanced_le (G := G) pr dv ne bal)).trans le

theorem nilpotent_law (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G], N ≤ q G →
      bits (q G) + 1 ≤ (orderedMin G:ℝ) ∧ (orderedMin G:ℝ) ≤ (1+ε)*bits (q G) := by
  obtain ⟨N,h⟩ := ordered_upper_asymptotic ε he
  refine ⟨max N 2,?_⟩
  intro G _ _ _ large
  have big := (show 2 ≤ q G by omega).trans (Nat.le_of_dvd Nat.card_pos (Nat.minFac_dvd _))
  obtain ⟨A,e,sz,_⟩ := product_attained big
  have lower := bits_of_pow (Nat.minFac_pos _) (nilpotent_min G big)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at lower
  exact ⟨by unfold q; linarith, h G (by omega)⟩

theorem binary_upper (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (G : Type*) [AddCommGroup G] [Finite G],
      2 ∣ Nat.card G → N ≤ (Nat.card G / 2).minFac →
      (Green27.minimum G:ℝ) ≤ (2+ε)*bits (Nat.card G / 2).minFac := by
  obtain ⟨N,h⟩ := binary_seed (ε/2) (by positivity)
  refine ⟨max N 2,?_⟩
  intro G _ _ even large
  obtain ⟨K,order,cover⟩ := double_cover G even
  rw [←order] at large ⊢
  let H := G ⧸ K
  have dv : q H ∣ Nat.card H := Nat.minFac_dvd _
  change max N 2 ≤ q H at large
  have pr := leastPrime H ((show 2 ≤ q H by omega).trans (Nat.le_of_dvd Nat.card_pos dv))
  obtain ⟨f,hf⟩ := prime_embedding H pr dv
  obtain ⟨S,ne,bal,le⟩ := h (q H) (by omega)
  have good : Balanced (S.image f) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,z,hz,eq,n⟩ := bal _ ha
    exact ⟨_,mem_image_of_mem f hy,_,mem_image_of_mem f hz,by rw [←map_add,←map_add,eq],
      fun e => n (hf e)⟩
  have u := cover.lift (ne.image f) good
  rw [card_image_of_injective _ hf] at u
  change _ ≤ (2+ε)*bits (q H)
  apply (Nat.cast_le.mpr u).trans
  push_cast
  linarith only [le]

end
end Green27.Groups
