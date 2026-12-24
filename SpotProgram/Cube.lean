/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.HalfPack
public import Mathlib.Tactic

/-! Count actual digit sums. A collision on a block lets us discard one
word modulo the alphabet of errors, even when the error is nonzero. -/
@[expose] public section

namespace Green27.Extremal
open Finset Real Tableaux Half
open scoped Pointwise Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {S B C P : Finset G} {k r : ℕ} {x : G}

def valOn (S : Finset G) (f : G → ℕ) := ∑ a ∈ S, f a • a

def readWord (S : Finset G) (k : ℕ) (f : S → Fin k) :=
  valOn S fun a => if h : a ∈ S then (f ⟨a, h⟩).val else 0

def cube (S : Finset G) (k : ℕ) := univ.image (readWord S k)

def word (S : Finset G) (f : G → ℕ) (h : ∀ a ∈ S, f a < k) : S → Fin k :=
  fun i => ⟨f i.val, h _ i.property⟩

lemma read_word {f : G → ℕ} (h : ∀ a ∈ S, f a < k) :
    readWord S k (word S f h) = valOn S f := by
  unfold readWord valOn
  exact sum_congr rfl fun i hi => by simp [hi, word]

lemma in_cube {f : G → ℕ} (h : ∀ a ∈ S, f a < k) : valOn S f ∈ cube S k :=
  mem_image.mpr ⟨_, mem_univ _, read_word h⟩

lemma cube_iff : x ∈ cube S k ↔ ∃ f : G → ℕ, (∀ a ∈ S, f a < k) ∧ valOn S f = x := by
  constructor
  · intro h
    obtain ⟨w, _, rfl⟩ := mem_image.mp h
    refine ⟨fun a => if h : a ∈ S then (w ⟨a, h⟩).val else 0, ?_, rfl⟩
    intro a ha
    simp [ha]
  · rintro ⟨f, h, rfl⟩
    exact in_cube h

lemma cube_pos (S : Finset G) (hk : 0 < k) : 0 < (cube S k).card :=
  card_pos.mpr ⟨_, in_cube (S := S) (f := fun _ => 0) fun _ _ => hk⟩

lemma cube_bound (S : Finset G) (k : ℕ) : (cube S k).card ≤ k^S.card := by
  simpa [cube] using (card_image_le (f := readWord S k) (s := univ))

lemma cube_log (S : Finset G) (hk : 0 < k) : log (cube S k).card ≤ S.card*log k := by
  have := log_le_log (Nat.cast_pos.mpr (cube_pos S hk)) (Nat.cast_le.mpr (cube_bound S k))
  rwa [Nat.cast_pow, log_pow] at this

lemma split_cube (h : B ⊆ C) (k : ℕ) : cube C k ⊆ cube B k + cube (C \ B) k := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := cube_iff.mp hx
  exact mem_add.mpr ⟨_, in_cube (S := B) (fun _ ha => hf _ (h ha)), _,
    in_cube (S := C \ B) (fun _ ha => hf _ (sdiff_subset ha)),
    by unfold valOn; rw [add_comm, sum_sdiff h]⟩

lemma cube_mono (h : B ⊆ C) (hk : 0 < k) : cube B k ⊆ cube C k := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := cube_iff.mp hx
  let g (a : G) := if a ∈ B then f a else 0
  refine cube_iff.mpr ⟨g, fun a _ => by unfold g; split; exact hf _ (by assumption); exact hk, ?_⟩
  unfold valOn
  rw [← sum_subset h (f := fun a => g a • a) (fun a _ h => by simp [g, h])]
  exact sum_congr rfl (fun a ha => by simp [g, ha])

lemma cube_zero (C : Finset G) (k : ℕ) : cube (insert 0 C) k ⊆ cube C k := by
  by_cases hz : (0:G) ∈ C
  · simp [hz]
  intro x hx
  obtain ⟨f, hf, rfl⟩ := cube_iff.mp hx
  exact cube_iff.mpr ⟨f, fun _ h => hf _ (mem_insert_of_mem h), by simp [valOn, hz]⟩

def Clash (B P : Finset G) (r : ℕ) : Prop :=
  ∃ f g : G → ℕ, (∀ a ∈ B, f a < 3) ∧ (∀ a ∈ B, g a < 3) ∧
    (∃ a ∈ B, f a ≠ g a) ∧ Cost P r (valOn B f - valOn B g)

lemma prune (h : Clash B P r) (hb : B.card ≤ 8) :
    ∃ Q : Finset G, cube B 3 ⊆ Q + r • signed P ∧
      log Q.card + B.card/60000 ≤ B.card * log 3 := by
  obtain ⟨f, g, hf, hg, ⟨a, ha, ne⟩, e⟩ := h
  let u := word B f hf
  let v := word B g hg
  have uv : v ≠ u := fun eq => ne (congrArg Fin.val (congrFun eq.symm ⟨a, ha⟩))
  let L := (univ : Finset (B → Fin 3)).erase u
  have hv : v ∈ L := mem_erase.mpr ⟨uv, mem_univ _⟩
  let Q := L.image (readWord B 3)
  refine ⟨Q, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    by_cases he : w = u
    · subst w
      exact mem_add.mpr ⟨_, mem_image_of_mem _ hv, _, e, by simp [u, v, read_word]⟩
    exact mem_add.mpr ⟨_, mem_image_of_mem _ (show w ∈ L from mem_erase.mpr ⟨he, mem_univ _⟩),
      _, Cost.zero _ _, add_zero _⟩
  have pos : 0 < (Q.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_image_of_mem _ hv⟩)
  have size : Q.card + 1 ≤ 3^B.card := by
    have hh := card_erase_add_one (mem_univ u)
    exact (Nat.add_le_add_right (show Q.card ≤ L.card from card_image_le) 1).trans_eq
      (hh.trans (by simp))
  have hq : (Q.card:ℝ)+1 ≤ 3^B.card := by exact_mod_cast size
  have lim : (3:ℝ)^B.card ≤ 6561 := (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 3) hb).trans (by norm_num)
  have hlog := log_le_sub_one_of_pos (div_pos pos (show (0:ℝ) < 3^B.card by positivity))
  rw [log_div pos.ne' (by positivity), log_pow] at hlog
  have rat : (Q.card:ℝ) / 3^B.card ≤ 1 - 1/6561 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [lim, hq]
  have b : (B.card:ℝ) ≤ 8 := by exact_mod_cast hb
  linarith only [b, hlog, rat]

end
end Green27.Extremal
