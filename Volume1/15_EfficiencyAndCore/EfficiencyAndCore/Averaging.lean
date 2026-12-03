/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.ClassicalDemand.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Finite averaging for strictly convex preferences

Four selected proofs copied from MWG Chapter 18 `EqualTreatment.lean`,
commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.
They support Kreps Proposition 15.10 without extra monotonicity assumptions.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.ConsumerChoice Kreps.EfficiencyAndCore.ClassicalDemand
  Kreps.EfficiencyAndCore.PreferenceProperties

variable {L : ℕ}

/-- With strictly convex preferences on `ℝ^L₊` the upper contour set `{y ≥ 0 : y ≿ x}` is
convex. -/
theorem convex_upper_of_strictlyConvex {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hsc : PrefStrictlyConvex (nonnegOrthant L) r) {x : Fin L → ℝ}
    (hx : x ∈ nonnegOrthant L) : Convex ℝ {y | y ∈ nonnegOrthant L ∧ r y x} := by
  intro y hy z hz a b ha hb hab
  refine ⟨convex_nonnegOrthant L hy.1 hz.1 ha hb hab, ?_⟩
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · by_cases hyz : y = z
      · subst hyz
        rw [← add_smul, hab, one_smul]
        exact hy.2
      · have hb1 : b = 1 - a := by linarith
        subst hb1
        exact (hsc x hx y hy.1 z hz.1 hy.2 hz.2 hyz a ha' (by linarith)).1
    · subst hb'
      have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hy.2
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hz.2

/-- A worst element: for a rational preference, finitely many bundles have a worst one. -/
theorem exists_worst {κ : Type*} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn (nonnegOrthant L) r) (s : Finset κ) (hs : s.Nonempty)
    (f : κ → Fin L → ℝ) (hf : ∀ k ∈ s, f k ∈ nonnegOrthant L) :
    ∃ k ∈ s, ∀ j ∈ s, r (f j) (f k) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, Finset.mem_singleton_self a, fun j hj => ?_⟩
    rw [Finset.mem_singleton] at hj
    subst hj
    have ha := hf j (Finset.mem_singleton_self j)
    exact (hr.1 _ ha _ ha).elim id id
  | cons a s ha hs ih =>
    have hf' : ∀ k ∈ s, f k ∈ nonnegOrthant L := fun k hk => hf k (Finset.mem_cons_of_mem hk)
    obtain ⟨k, hk, hkw⟩ := ih hf'
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfk := hf' k hk
    rcases hr.1 (f k) hfk (f a) hfa with h | h
    · refine ⟨a, Finset.mem_cons_self a s, fun j hj => ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hj
      · exact (hr.1 _ hfa _ hfa).elim id id
      · exact hr.2 _ (hf' j hj) _ hfk _ hfa (hkw j hj) h
    · refine ⟨k, Finset.mem_cons_of_mem hk, fun j hj => ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hj
      · exact h
      · exact hkw j hj

/-- The average of finitely many bundles each weakly preferred to `w` is weakly preferred to `w`
(strictly convex, hence convex, preferences). -/
theorem avg_pref {κ : Type*} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hsc : PrefStrictlyConvex (nonnegOrthant L) r) {w : Fin L → ℝ}
    (hw : w ∈ nonnegOrthant L) (s : Finset κ) (hs : s.Nonempty) (f : κ → Fin L → ℝ)
    (hf : ∀ k ∈ s, f k ∈ nonnegOrthant L ∧ r (f k) w) :
    (s.card : ℝ)⁻¹ • ∑ k ∈ s, f k ∈ nonnegOrthant L ∧
      r ((s.card : ℝ)⁻¹ • ∑ k ∈ s, f k) w := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have := (convex_upper_of_strictlyConvex hsc hw).sum_mem (t := s) (w := fun _ => (s.card : ℝ)⁻¹)
    (z := f) (fun _ _ => inv_nonneg.mpr hc.le) (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']) hf
  rwa [← Finset.smul_sum] at this

/-- **Section 18.B** (MWG, p. 656, (18.B.1)). If finitely many bundles are weakly preferred to `w`
and two of them differ, their average is strictly preferred to `w` (strict convexity). -/
theorem avg_strict {κ : Type*} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hsc : PrefStrictlyConvex (nonnegOrthant L) r) {w : Fin L → ℝ}
    (hw : w ∈ nonnegOrthant L) (s : Finset κ) (f : κ → Fin L → ℝ)
    (hf : ∀ k ∈ s, f k ∈ nonnegOrthant L ∧ r (f k) w) {a b : κ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : f a ≠ f b) : Strict r ((s.card : ℝ)⁻¹ • ∑ k ∈ s, f k) w := by
  classical
  set c := (s.card : ℝ)⁻¹ • ∑ k ∈ s, f k with hcdef
  -- a member different from the average
  obtain ⟨k₀, hk₀, hne⟩ : ∃ k₀ ∈ s, f k₀ ≠ c := by
    by_contra hall
    push Not at hall
    exact hab ((hall a ha).trans (hall b hb).symm)
  have hab' : a ≠ b := fun h => hab (h ▸ rfl)
  set s' := s.erase k₀ with hs'
  have hs'ne : s'.Nonempty := by
    by_cases hk : k₀ = a
    · exact ⟨b, Finset.mem_erase.mpr ⟨fun h => hab' (hk.symm.trans h.symm), hb⟩⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨fun h => hk h.symm, ha⟩⟩
  have hm : (0 : ℝ) < s'.card := by exact_mod_cast hs'ne.card_pos
  have hcard : (s.card : ℝ) = s'.card + 1 := by
    have := Finset.card_erase_add_one hk₀
    rw [hs']
    exact_mod_cast this.symm
  set d := (s'.card : ℝ)⁻¹ • ∑ k ∈ s', f k with hd
  obtain ⟨hdX, hdR⟩ := avg_pref hsc hw s' hs'ne f fun k hk => hf k (Finset.mem_of_mem_erase hk)
  have hcd : c = (s.card : ℝ)⁻¹ • f k₀ + (1 - (s.card : ℝ)⁻¹) • d := by
    rw [hcdef, hd, ← Finset.add_sum_erase s f hk₀, smul_add, smul_smul, ← hs']
    congr 2
    rw [hcard]
    field_simp
    ring
  have hfd : f k₀ ≠ d := by
    intro h
    apply hne
    rw [hcd, ← h, ← add_smul, add_sub_cancel, one_smul]
  have hn2 : (1 : ℝ) < s.card := by rw [hcard]; linarith
  rw [hcd]
  exact hsc w hw (f k₀) (hf k₀ hk₀).1 d hdX (hf k₀ hk₀).2 hdR hfd _ (by positivity)
    (inv_lt_one_of_one_lt₀ hn2)

end Kreps.EfficiencyAndCore
