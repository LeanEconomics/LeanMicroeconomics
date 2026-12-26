/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.Databases
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Databases with real weights, and a theorem of the alternative

Tools for Theorem 10 (Gilboa, p. 243) when the set of observations may be infinite. A database is
seen as a finitely supported vector with real coordinates; nonnegative real vectors are limits of
rescaled databases; and finitely many functions on the set of observations either have positive
sums over one database, or have a nonnegative combination that is nowhere positive.
-/

namespace Gilboa.CaseBased

variable {X : Type*}

/-- A database as a vector of real numbers. -/
noncomputable def realVec (I : Database X) : X →₀ ℝ :=
  I.mapRange (fun n : ℕ => (n : ℝ)) Nat.cast_zero

/-- The sum of a function over a vector of real weights, as a linear functional. -/
noncomputable def realTotal (t : X → ℝ) : (X →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ t

@[simp] theorem realVec_apply (I : Database X) (x : X) : realVec I x = I x := rfl

/-- The linear functional extends the sum over a database. -/
@[simp] theorem realTotal_realVec (t : X → ℝ) (I : Database X) :
    realTotal t (realVec I) = total t I := by
  rw [realTotal, Finsupp.linearCombination_apply, realVec, Finsupp.sum_mapRange_index (by simp)]
  rfl

/-- The value of the linear functional as a finite sum. -/
theorem realTotal_apply (t : X → ℝ) (w : X →₀ ℝ) :
    realTotal t w = ∑ x ∈ w.support, w x * t x := by
  rw [realTotal, Finsupp.linearCombination_apply]
  rfl

@[simp] theorem realTotal_single (t : X → ℝ) (x : X) (c : ℝ) :
    realTotal t (Finsupp.single x c) = c * t x := by
  simp [realTotal]

/-- The vectors of databases have nonnegative coordinates. -/
theorem realVec_nonneg (I : Database X) (x : X) : 0 ≤ realVec I x := by simp

/-- Every linear functional on real weight vectors is a sum of a function. -/
theorem realTotal_of_linear (g : (X →₀ ℝ) →ₗ[ℝ] ℝ) :
    g = realTotal fun x => g (Finsupp.single x 1) := by
  refine Finsupp.lhom_ext fun x c => ?_
  rw [realTotal_single, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Rounding down a multiple of a weight vector gives a database. -/
noncomputable def floorVec (N : ℕ) (w : X →₀ ℝ) : Database X :=
  w.mapRange (fun c : ℝ => ⌊c * N⌋₊) (by simp)

/-- Rescaled databases approximate every vector of nonnegative weights. -/
theorem floorVec_tendsto (t : X → ℝ) {w : X →₀ ℝ} (hw : ∀ x, 0 ≤ w x) :
    Filter.Tendsto (fun N : ℕ => total t (floorVec N w) / N) Filter.atTop
      (nhds (realTotal t w)) := by
  have h1 : ∀ N : ℕ, total t (floorVec N w) / N =
      ∑ x ∈ w.support, ((⌊w x * N⌋₊ : ℝ) / N) * t x := by
    intro N
    rw [total, floorVec, Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [h1, realTotal_apply]
  refine tendsto_finsetSum _ fun x _ => Filter.Tendsto.mul_const _ ?_
  exact (tendsto_nat_floor_mul_div_atTop (hw x)).comp tendsto_natCast_atTop_atTop

/-- Finitely many strict inequalities that hold at nonnegative real weights hold at a database. -/
theorem exists_database_pos {ι : Type*} [Finite ι] (t : ι → X → ℝ) {w : X →₀ ℝ}
    (hw : ∀ x, 0 ≤ w x) (h : ∀ i, 0 < realTotal (t i) w) :
    ∃ I : Database X, ∀ i, 0 < total (t i) I := by
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, ∀ i, 0 < total (t i) (floorVec N w) / N :=
    Filter.eventually_all.mpr fun i => (floorVec_tendsto (t i) hw).eventually_const_lt (h i)
  obtain ⟨N, hN, hN0⟩ := (h1.and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨floorVec N w, fun i => ?_⟩
  have h2 : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  exact (div_pos_iff_of_pos_right h2).mp (hN i)

/-- **Alternative for databases**: finitely many functions on an arbitrary set of observations
either all have a positive sum over some database, or some nonnegative and nonzero combination of
them is nowhere positive. -/
theorem database_alternative {ι : Type*} [Fintype ι] (g : ι → X → ℝ)
    (h : ¬ ∃ I : Database X, ∀ i, 0 < total (g i) I) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧ ∀ x, ∑ i, c i * g i x ≤ 0 := by
  classical
  let O : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ioi 0
  let K : Set (ι → ℝ) := {y | ∃ w : X →₀ ℝ, (∀ x, 0 ≤ w x) ∧ ∀ i, y i = realTotal (g i) w}
  have hO : Convex ℝ O := convex_pi fun _ _ => convex_Ioi 0
  have hOo : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  have hK : Convex ℝ K := by
    rintro y ⟨w, hw, hy⟩ z ⟨u, hu, hz⟩ a b ha hb _
    refine ⟨a • w + b • u, fun x => ?_, fun i => ?_⟩
    · simpa using add_nonneg (mul_nonneg ha (hw x)) (mul_nonneg hb (hu x))
    · simp [hy i, hz i]
  have hd : Disjoint O K := by
    rw [Set.disjoint_left]
    rintro y hy ⟨w, hw, hyw⟩
    exact h (exists_database_pos g hw fun i => hyw i ▸ hy i (Set.mem_univ i))
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_open hO hOo hK hd
  have hu : u ≤ 0 := by
    have h1 := hf2 0 ⟨0, fun _ => le_rfl, fun i => by simp⟩
    simpa using h1
  have hfsum : ∀ y : ι → ℝ, f y = ∑ i, y i * f (Pi.single i 1) := by
    intro y
    have h1 := f.toLinearMap.pi_apply_eq_sum_univ y
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have hneg : ∀ y ∈ O, f y < 0 := fun y hy => (hf1 y hy).trans_le hu
  have hone : f 1 < 0 := hneg 1 fun i _ => by simp
  have hle : ∀ i, f (Pi.single i 1) ≤ 0 := by
    intro i
    by_contra hc
    push Not at hc
    set e := f (Pi.single i 1) with he
    have h1 : f (Pi.single i 1 + (e / (-f 1)) • (1 : ι → ℝ)) < 0 := by
      refine hneg _ fun j _ => ?_
      have h2 : 0 < e / (-f 1) := div_pos hc (by linarith)
      have h3 : (0 : ℝ) ≤ (Pi.single i 1 : ι → ℝ) j := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      simpa using add_pos_of_nonneg_of_pos h3 h2
    rw [map_add, map_smul, smul_eq_mul, ← he] at h1
    have h4 : e / (-f 1) * f 1 = -e := by rw [div_neg, neg_mul, div_mul_cancel₀ _ hone.ne]
    linarith
  have hKnn : ∀ y ∈ K, 0 ≤ f y := by
    rintro y ⟨w, hw, hy⟩
    by_contra hc
    push Not at hc
    have h1 := hf2 ((u / f y + 1) • y) ⟨(u / f y + 1) • w, fun x => ?_, fun i => ?_⟩
    · rw [map_smul, smul_eq_mul, add_mul, div_mul_cancel₀ _ hc.ne] at h1
      linarith
    · have h2 : 0 ≤ u / f y := div_nonneg_of_nonpos hu hc.le
      simpa using mul_nonneg (by linarith) (hw x)
    · simp [hy i]
  refine ⟨fun i => -f (Pi.single i 1), fun i => neg_nonneg.mpr (hle i), ?_, fun x => ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : f 1 = 0 := by
      rw [hfsum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := hc i
      have := hle i
      rw [show f (Pi.single i 1) = 0 by linarith, mul_zero]
    linarith
  · have h1 := hKnn (fun i => g i x) ⟨Finsupp.single x 1, fun z => ?_, fun i => by simp⟩
    · rw [hfsum] at h1
      have h2 : ∑ i, -f (Pi.single i 1) * g i x = -∑ i, g i x * f (Pi.single i 1) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
      linarith
    · rw [Finsupp.single_apply]
      split_ifs <;> norm_num

end Gilboa.CaseBased
