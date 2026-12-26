import CEFoundations.IntegerAlternative
import ChoicePreferenceUtility.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Data.List.FinRange
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Databases, case-based rankings and their axioms

Gilboa, pp. 241-243. A database is a counter vector: a function from the set of observations to the
natural numbers with a finite sum, that is, with finite support. A family of rankings assigns to
every database a relation on the set of alternatives. The module defines the axioms A1 to A4, the
representation (27) by a matrix, and diversified matrices, and shows that every matrix gives
rankings that satisfy A1, A2 and A3. Neither the set of alternatives nor the set of observations is
assumed to be finite.
-/

namespace Gilboa.CaseBased

variable {A X : Type*}

/-- **Databases** (Gilboa, p. 241): counter vectors with finitely many observations. -/
abbrev Database (X : Type*) := X →₀ ℕ

/-- A family of rankings of the alternatives, one for each database. -/
abbrev RankingFamily (A X : Type*) := Database X → A → A → Prop

/-- The asymmetric part of the ranking given a database. -/
abbrev StrictAt (r : RankingFamily A X) (I : Database X) (a b : A) : Prop :=
  Kreps.ChoicePreferenceUtility.Strict (r I) a b

/-- **A1 Order** (Gilboa, p. 242): every ranking is complete and transitive. -/
def OrderAxiom (r : RankingFamily A X) : Prop :=
  ∀ I, Kreps.ChoicePreferenceUtility.Rational (r I)

/-- **A2 Combination** (Gilboa, p. 242), with its weak and its strict part. -/
def CombinationAxiom (r : RankingFamily A X) : Prop :=
  ∀ I J a b, (r I a b → r J a b → r (I + J) a b) ∧
    (StrictAt r I a b → r J a b → StrictAt r (I + J) a b)

/-- **A3 Archimedean Axiom** (Gilboa, p. 243). -/
def ArchimedeanAxiom (r : RankingFamily A X) : Prop :=
  ∀ I J a b, StrictAt r I a b → ∃ l : ℕ, 0 < l ∧ StrictAt r (l • I + J) a b

/-- **A4 Diversity** (Gilboa, p. 243). Every list of four distinct alternatives is the strict
ranking given some database; with fewer than four alternatives, every strict ordering of all of
them is. -/
def DiversityAxiom (r : RankingFamily A X) : Prop :=
  (∀ a b c d : A, [a, b, c, d].Nodup →
    ∃ I, StrictAt r I a b ∧ StrictAt r I b c ∧ StrictAt r I c d) ∧
  (ENat.card A < 4 → ∀ s : A → A → Prop, IsStrictTotalOrder A s →
    ∃ I, ∀ a b, StrictAt r I a b ↔ s a b)

/-- **Diversified matrix** (Gilboa, p. 242): no row is dominated by an affine combination of three
(or fewer) other rows. -/
def Diversified (v : A → X → ℝ) : Prop :=
  ¬ ∃ (a b c d : A) (l m t : ℝ), b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ l + m + t = 1 ∧
    ∀ x, v a x ≤ l * v b x + m * v c x + t * v d x

/-- The sum of a function over a database, counting repetitions. -/
noncomputable def total (t : X → ℝ) (I : Database X) : ℝ := I.sum fun x n => (n : ℝ) * t x

/-- **Representation (27)** (Gilboa, p. 243): alternatives are ranked by the sum of their row of
the matrix over the database. -/
def RepresentsRankings (v : A → X → ℝ) (r : RankingFamily A X) : Prop :=
  ∀ I a b, r I a b ↔ total (v b) I ≤ total (v a) I

/-- The family of rankings that a matrix induces through (27). -/
def matrixRanking (v : A → X → ℝ) : RankingFamily A X :=
  fun I a b => total (v b) I ≤ total (v a) I

/-- Counter vectors with a finite sum are exactly those with finite support, so that the databases
of the book are the finitely supported functions. -/
theorem claim_19_1_finite_sum_iff (I : X → ℕ) :
    (∑' x, (I x : ENNReal)) ≠ ⊤ ↔ I.support.Finite := by
  constructor
  · intro h
    have h1 := ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero
    refine h1.subset fun x hx => ?_
    have h2 : 1 ≤ I x := Nat.one_le_iff_ne_zero.mpr hx
    change (1 : ENNReal) ≤ (I x : ENNReal)
    exact_mod_cast h2
  · intro h
    rw [tsum_eq_sum (s := h.toFinset) fun x hx => by simpa using hx]
    exact ENNReal.sum_ne_top.mpr fun x _ => ENNReal.natCast_ne_top _

/-- The sum over the empty database is zero. -/
@[simp] theorem total_zero (t : X → ℝ) : total t 0 = 0 := by simp [total]

/-- The sum over a union of databases is the sum of the sums. -/
@[simp] theorem total_add (t : X → ℝ) (I J : Database X) :
    total t (I + J) = total t I + total t J := by
  classical
  exact Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)

/-- The sum over a replicated database. -/
@[simp] theorem total_nsmul (t : X → ℝ) (k : ℕ) (I : Database X) :
    total t (k • I) = k * total t I := by
  induction k with
  | zero => simp
  | succ n ih => rw [succ_nsmul, total_add, ih]; push_cast; ring

/-- The sum over a database with one type of observation. -/
@[simp] theorem total_single (t : X → ℝ) (x : X) (n : ℕ) :
    total t (Finsupp.single x n) = n * t x := by
  simp [total]

/-- The sum over a database is linear in the function: subtraction. -/
theorem total_sub_fun (s t : X → ℝ) (I : Database X) :
    total (fun x => s x - t x) I = total s I - total t I := by
  simp [total, Finsupp.sum, mul_sub]

/-- The sum over a database is linear in the function: addition. -/
theorem total_add_fun (s t : X → ℝ) (I : Database X) :
    total (fun x => s x + t x) I = total s I + total t I := by
  simp [total, Finsupp.sum, mul_add, Finset.sum_add_distrib]

/-- The sum over a database is linear in the function: multiples. -/
theorem total_const_mul (l : ℝ) (t : X → ℝ) (I : Database X) :
    total (fun x => l * t x) I = l * total t I := by
  simp only [total, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The sum over a database is monotone in the function. -/
theorem total_mono {s t : X → ℝ} (h : ∀ x, s x ≤ t x) (I : Database X) :
    total s I ≤ total t I :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (Nat.cast_nonneg _)

/-- With finitely many types of observations the sum is over all of them, as in (27). -/
theorem total_eq_sum [Fintype X] (t : X → ℝ) (I : Database X) :
    total t I = ∑ x, (I x : ℝ) * t x :=
  Finsupp.sum_fintype _ _ (by simp)

/-- Strict ranking under a representing matrix. -/
theorem strictAt_iff {v : A → X → ℝ} {r : RankingFamily A X} (h : RepresentsRankings v r)
    (I : Database X) (a b : A) : StrictAt r I a b ↔ total (v b) I < total (v a) I := by
  change r I a b ∧ ¬ r I b a ↔ _
  rw [h, h, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- A matrix represents the rankings that it induces. -/
theorem represents_matrixRanking (v : A → X → ℝ) : RepresentsRankings v (matrixRanking v) :=
  fun _ _ _ => Iff.rfl

/-- (27) implies **A1**. -/
theorem claim_19_1_order {v : A → X → ℝ} {r : RankingFamily A X} (h : RepresentsRankings v r) :
    OrderAxiom r := by
  refine fun I => ⟨fun a b => ?_, fun a b c h1 h2 => ?_⟩
  · rw [h, h]
    exact le_total _ _
  · rw [h] at *
    exact h2.trans h1

/-- (27) implies **A2**. -/
theorem claim_19_1_combination {v : A → X → ℝ} {r : RankingFamily A X}
    (h : RepresentsRankings v r) : CombinationAxiom r := by
  refine fun I J a b => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [h] at *
    simpa using add_le_add h1 h2
  · rw [strictAt_iff h] at *
    rw [h] at h2
    simpa using add_lt_add_of_lt_of_le h1 h2

/-- (27) implies **A3**. -/
theorem claim_19_1_archimedean {v : A → X → ℝ} {r : RankingFamily A X}
    (h : RepresentsRankings v r) : ArchimedeanAxiom r := by
  intro I J a b h1
  rw [strictAt_iff h] at h1
  have h2 : 0 < total (v a) I - total (v b) I := sub_pos.mpr h1
  obtain ⟨n, hn⟩ := exists_nat_gt ((total (v b) J - total (v a) J) /
    (total (v a) I - total (v b) I))
  refine ⟨n + 1, n.succ_pos, ?_⟩
  rw [strictAt_iff h]
  rw [div_lt_iff₀ h2] at hn
  simp only [total_add, total_nsmul]
  push_cast
  nlinarith

/-- Under Combination it makes no difference to the Archimedean axiom whether zero replications
are allowed. -/
theorem archimedean_iff_allow_zero {r : RankingFamily A X} (hc : CombinationAxiom r) :
    ArchimedeanAxiom r ↔
      ∀ I J a b, StrictAt r I a b → ∃ l : ℕ, StrictAt r (l • I + J) a b := by
  refine ⟨fun h I J a b h1 => ?_, fun h I J a b h1 => ?_⟩
  · obtain ⟨l, _, hl⟩ := h I J a b h1
    exact ⟨l, hl⟩
  · obtain ⟨l, hl⟩ := h I J a b h1
    refine ⟨l + 1, l.succ_pos, ?_⟩
    have h2 := (hc I (l • I + J) a b).2 h1 hl.1
    rwa [show (l + 1) • I + J = I + (l • I + J) by rw [succ_nsmul]; abel]

/-- The counter vector of a finite sequence of observations. -/
noncomputable def countVector (l : List X) : Database X :=
  (l.map fun x => Finsupp.single x 1).sum

/-- The counter vector records how often each observation appears. -/
theorem countVector_apply [DecidableEq X] (l : List X) (x : X) :
    countVector l x = l.count x := by
  induction l with
  | nil => simp [countVector]
  | cons y l ih =>
    have h : countVector (y :: l) = Finsupp.single y 1 + countVector l := by simp [countVector]
    rw [h, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply, add_comm]
    simp

/-- **Union of databases** (Gilboa, p. 242): the union of two disjoint sets of observations is
represented by the sum of the counter vectors. -/
theorem claim_19_1_union (l m : List X) :
    countVector (l ++ m) = countVector l + countVector m := by
  simp [countVector]

/-- The sum over the counter vector of a sequence is the sum over the sequence. -/
theorem total_countVector (t : X → ℝ) (l : List X) :
    total t (countVector l) = (l.map t).sum := by
  induction l with
  | nil => simp [countVector]
  | cons y l ih =>
    have h : countVector (y :: l) = Finsupp.single y 1 + countVector l := by simp [countVector]
    rw [h, total_add, ih, total_single]
    simp

/-- Every database is the counter vector of a sequence. -/
theorem countVector_surjective : Function.Surjective (countVector (X := X)) := by
  classical
  intro I
  refine ⟨I.toMultiset.toList, Finsupp.ext fun x => ?_⟩
  rw [countVector_apply, ← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Diversity of rankings and diversified matrices

Gilboa, pp. 242-243. The Diversity axiom A4 distinguishes sets with at least four alternatives from
smaller ones. It is equivalent to one condition: every list of at most four distinct alternatives
is ranked strictly in its order by some database. For rankings that are represented by a matrix as
in (27), A4 holds exactly when the matrix is diversified. The step from the matrix to the databases
needs a theorem of the alternative over a possibly infinite set of observations.
-/

namespace Gilboa.CaseBased

variable {A X : Type*} {r : RankingFamily A X}

/-- Every list of at most four distinct alternatives is ranked strictly in its order by some
database. -/
def ListDiversity (r : RankingFamily A X) : Prop :=
  ∀ l : List A, l.Nodup → l.length ≤ 4 → ∃ I, l.Pairwise (StrictAt r I)

/-- Strict rankings are transitive. -/
theorem strictAt_trans (h1 : OrderAxiom r) {I : Database X} {a b c : A}
    (hab : StrictAt r I a b) (hbc : StrictAt r I b c) : StrictAt r I a c :=
  ⟨(h1 I).2 _ _ _ hab.1 hbc.1, fun h => hab.2 ((h1 I).2 _ _ _ hbc.1 h)⟩

/-- With at least four alternatives, a list with fewer than four entries misses one. -/
theorem diversity_exists_notMem (h : ¬ ENat.card A < 4) (l : List A) (hl : l.length < 4) :
    ∃ a, a ∉ l := by
  classical
  by_contra hc
  push Not at hc
  refine h ?_
  have : Fintype A := ⟨l.toFinset, fun a => List.mem_toFinset.mpr (hc a)⟩
  have h1 : Fintype.card A ≤ l.length := by
    rw [← Finset.card_univ, show (Finset.univ : Finset A) = l.toFinset by ext a; simp [hc a]]
    exact l.toFinset_card_le
  rw [ENat.card_eq_coe_fintype_card]
  exact_mod_cast h1.trans_lt hl

/-- With at least four alternatives, a list of at most four distinct ones extends to one of
four. -/
theorem diversity_extend (h : ¬ ENat.card A < 4) (k : ℕ) :
    ∀ l : List A, l.Nodup → l.length + k = 4 → ∃ m, (l ++ m).Nodup ∧ (l ++ m).length = 4 := by
  induction k with
  | zero => exact fun l hl h4 => ⟨[], by simpa using hl, by simpa using h4⟩
  | succ k ih =>
    intro l hl h4
    obtain ⟨a, ha⟩ := diversity_exists_notMem h l (by omega)
    obtain ⟨m, hm1, hm2⟩ := ih (l ++ [a]) (by
      rw [List.nodup_append]
      exact ⟨hl, by simp, by
        rintro x hx y hy rfl
        exact ha (List.mem_singleton.mp hy ▸ hx)⟩)
      (by simp; omega)
    exact ⟨a :: m, by simpa using hm1, by simpa using hm2⟩

/-- **A4** gives a database for every list of at most four distinct alternatives. -/
theorem listDiversity_of_diversity (h1 : OrderAxiom r) (h4 : DiversityAxiom r) :
    ListDiversity r := by
  classical
  intro l hl hlen
  by_cases hA : ENat.card A < 4
  · have hfin : Finite A := by
      rw [← ENat.card_lt_top]
      exact hA.trans (ENat.natCast_lt_top 4)
    obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin A
    let s : A → A → Prop := fun a b =>
      l.idxOf a < l.idxOf b ∨ (l.idxOf a = l.idxOf b ∧ f a < f b)
    have hs : IsStrictTotalOrder A s :=
      { irrefl := fun a h => by
          rcases h with h | h
          · exact lt_irrefl _ h
          · exact lt_irrefl _ h.2
        trans := fun a b c h h' => by
          rcases h with h | h <;> rcases h' with h' | h'
          · exact Or.inl (h.trans h')
          · exact Or.inl (h'.1 ▸ h)
          · exact Or.inl (h.1 ▸ h')
          · exact Or.inr ⟨h.1.trans h'.1, h.2.trans h'.2⟩
        trichotomous := fun a b h h' => by
          simp only [s, not_or, not_and, not_lt] at h h'
          have h2 : l.idxOf a = l.idxOf b := le_antisymm h'.1 h.1
          exact f.injective (le_antisymm (h'.2 h2.symm) (h.2 h2)) }
    obtain ⟨I, hI⟩ := h4.2 hA s hs
    refine ⟨I, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hI]
    left
    rwa [hl.idxOf_getElem, hl.idxOf_getElem]
  · obtain ⟨m, hm1, hm2⟩ := diversity_extend hA (4 - l.length) l hl (by omega)
    obtain ⟨a, b, c, d, he⟩ := List.length_eq_four.mp hm2
    rw [he] at hm1
    obtain ⟨I, hab, hbc, hcd⟩ := h4.1 a b c d hm1
    have h5 : (l ++ m).Pairwise (StrictAt r I) := by
      have hac := strictAt_trans h1 hab hbc
      have hbd := strictAt_trans h1 hbc hcd
      have had := strictAt_trans h1 hab hbd
      rw [he]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      exact ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
    exact ⟨I, (List.pairwise_append.mp h5).1⟩

/-- The list form gives back **A4**. -/
theorem diversity_of_listDiversity (h : ListDiversity r) : DiversityAxiom r := by
  classical
  refine ⟨fun a b c d hl => ?_, fun hA s hs => ?_⟩
  · obtain ⟨I, hI⟩ := h _ hl le_rfl
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hI
    exact ⟨I, hI.1.1, hI.2.1.1, hI.2.2.1⟩
  · have hfin : Finite A := by
      rw [← ENat.card_lt_top]
      exact hA.trans (ENat.natCast_lt_top 4)
    have := Fintype.ofFinite A
    let := linearOrderOfSTO s
    let l := (Finset.univ : Finset A).sort (· ≤ ·)
    have hlt : l.Pairwise s := (Finset.univ : Finset A).sortedLT_sort.pairwise
    have hmem : ∀ a, a ∈ l := fun a => by simp [l]
    have hlen : l.length ≤ 4 := by
      rw [Finset.length_sort, Finset.card_univ]
      rw [ENat.card_eq_coe_fintype_card] at hA
      exact le_of_lt (by exact_mod_cast hA)
    obtain ⟨I, hI⟩ := h l (Finset.sort_nodup _ _) hlen
    have key : ∀ a b, s a b → StrictAt r I a b := by
      intro a b hab
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem a)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hmem b)
      rcases lt_trichotomy i j with hij | hij | hij
      · exact List.pairwise_iff_getElem.mp hI i j hi hj hij
      · subst hij
        exact absurd hab (hs.irrefl _)
      · exact absurd (hs.trans _ _ _ hab (List.pairwise_iff_getElem.mp hlt j i hj hi hij))
          (hs.irrefl _)
    refine ⟨I, fun a b => ⟨fun hab => ?_, key a b⟩⟩
    by_contra hn
    by_cases hba : s b a
    · exact hab.2 (key b a hba).1
    · have hEq := hs.trichotomous a b hn hba
      subst hEq
      exact hab.2 hab.1

/-- Given a base alternative and at most three others, some database places any chosen ones of them
above the base and the rest below it. -/
theorem diversity_sign_pattern (h : ListDiversity r) (S : Finset A) (hS : S.card ≤ 3) {e : A}
    (he : e ∉ S) (p : A → Prop) :
    ∃ I, (∀ x ∈ S, p x → StrictAt r I x e) ∧ ∀ x ∈ S, ¬ p x → StrictAt r I e x := by
  classical
  let l := (S.filter p).toList ++ e :: (S.filter fun x => ¬ p x).toList
  have hl : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, List.nodup_cons.mpr ⟨by simp [he], Finset.nodup_toList _⟩, ?_⟩
    rintro x hx y hy rfl
    simp only [Finset.mem_toList, Finset.mem_filter, List.mem_cons] at hx hy
    rcases hy with rfl | hy
    · exact he hx.1
    · exact hy.2 hx.2
  have hlen : l.length ≤ 4 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S) p
    simp only [l, List.length_append, List.length_cons, Finset.length_toList]
    omega
  obtain ⟨I, hI⟩ := h l hl hlen
  rw [List.pairwise_append] at hI
  refine ⟨I, fun x hx hp => ?_, fun x hx hp => ?_⟩
  · exact hI.2.2 x (by simp [hx, hp]) e (by simp)
  · exact (List.pairwise_cons.mp hI.2.1).1 x (by simp [hx, hp])

/-- A matrix that represents diverse rankings is diversified. -/
theorem diversified_of_listDiversity {v : A → X → ℝ} (hv : RepresentsRankings v r)
    (h : ListDiversity r) : Diversified v := by
  classical
  rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, hsum, hle⟩
  let S : Finset A := {b, c, d}
  let W : A → ℝ := fun x =>
    (if x = b then l else 0) + (if x = c then m else 0) + (if x = d then t else 0)
  have hW : ∀ y : A → ℝ, ∑ x ∈ S, W x * y x = l * y b + m * y c + t * y d := by
    intro y
    simp [W, S, add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq']
  obtain ⟨I, hI1, hI2⟩ := diversity_sign_pattern h S Finset.card_le_three (e := a)
    (by simp [S, hb.symm, hc.symm, hd.symm]) fun x => W x ≤ 0
  have h1 := total_mono hle I
  have h2 : total (fun x => l * v b x + m * v c x + t * v d x) I =
      l * total (v b) I + m * total (v c) I + t * total (v d) I := by
    rw [total_add_fun (fun x => l * v b x + m * v c x), total_add_fun, total_const_mul,
      total_const_mul, total_const_mul]
  rw [h2] at h1
  have h3 := hW fun x => total (v x) I - total (v a) I
  have h4 : ∑ x ∈ S, W x * (total (v x) I - total (v a) I) < ∑ x ∈ S, (0 : ℝ) := by
    have hterm : ∀ x ∈ S, 0 < W x → total (v x) I < total (v a) I := fun x hx hx' =>
      (strictAt_iff hv I a x).mp (hI2 x hx (not_le.mpr hx'))
    refine Finset.sum_lt_sum (fun x hx => ?_) ?_
    · by_cases hx' : W x ≤ 0
      · have := (strictAt_iff hv I x a).mp (hI1 x hx hx')
        exact mul_nonpos_of_nonpos_of_nonneg hx' (by linarith)
      · have := hterm x hx (not_le.mp hx')
        exact mul_nonpos_of_nonneg_of_nonpos (not_le.mp hx').le (by linarith)
    · by_contra hcon
      push Not at hcon
      have h5 : ∑ x ∈ S, W x * 1 ≤ 0 := Finset.sum_nonpos fun x hx => by
        by_contra hx'
        rw [mul_one, not_le] at hx'
        have h6 := hterm x hx hx'
        have h7 := hcon x hx
        nlinarith
      rw [hW fun _ => 1] at h5
      linarith
  rw [h3, Finset.sum_const_zero] at h4
  have h5 : l * total (v a) I + m * total (v a) I + t * total (v a) I = total (v a) I := by
    rw [← add_mul, ← add_mul, hsum, one_mul]
  linarith

/-- No row of a diversified matrix is dominated by another row. -/
theorem diversified_two {v : A → X → ℝ} (h : Diversified v) {a b : A} (hb : b ≠ a) :
    ¬ ∀ x, v a x ≤ v b x := fun hle =>
  h ⟨a, b, b, b, 1, 0, 0, hb, hb, hb, by norm_num, fun x => by simpa using hle x⟩

/-- The rankings of a diversified matrix are diverse. -/
theorem listDiversity_of_diversified {v : A → X → ℝ} (hv : RepresentsRankings v r)
    (h : Diversified v) : ListDiversity r := by
  intro l hl hlen
  match l, hl, hlen with
  | [], _, _ => exact ⟨0, by simp⟩
  | [a], _, _ => exact ⟨0, by simp⟩
  | [a, b], hl, _ =>
    have hab : b ≠ a := fun h => (List.nodup_cons.mp hl).1 (by simp [h])
    by_contra hc
    obtain ⟨k, _, ⟨i, hi⟩, hk⟩ := database_alternative (fun _ : Fin 1 => fun x => v a x - v b x)
      (by
        rintro ⟨I, hI⟩
        refine hc ⟨I, ?_⟩
        have h1 := hI 0
        rw [total_sub_fun] at h1
        simpa using (strictAt_iff hv I a b).mpr (by linarith))
    refine diversified_two h hab fun x => ?_
    have h1 := hk x
    rw [Fin.sum_univ_one] at h1
    rw [Subsingleton.elim i 0] at hi
    by_contra h2
    push Not at h2
    linarith [mul_pos hi (sub_pos.mpr h2)]
  | [a, b, c], hl, _ =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hl
    obtain ⟨⟨hab, hac⟩, hbc⟩ := hl
    by_contra hc
    obtain ⟨k, hk0, ⟨i, hi⟩, hk⟩ := database_alternative
      (![fun x => v a x - v b x, fun x => v b x - v c x] : Fin 2 → X → ℝ) (by
        rintro ⟨I, hI⟩
        have h1 := hI 0
        have h2 := hI 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, total_sub_fun] at h1 h2
        refine hc ⟨I, ?_⟩
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
          and_true, strictAt_iff hv]
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hk
    rcases (hk0 0).lt_or_eq with h0 | h0
    · refine h ⟨a, b, c, c, 1 - k 1 / k 0, k 1 / k 0, 0, Ne.symm hab, Ne.symm hac,
        Ne.symm hac, by ring,
        fun x => ?_⟩
      have h1 := hk x
      have h2 : v a x - ((1 - k 1 / k 0) * v b x + k 1 / k 0 * v c x + 0 * v c x) =
          (k 0 * (v a x - v b x) + k 1 * (v b x - v c x)) / k 0 := by field_simp; ring
      have h3 := div_nonpos_of_nonpos_of_nonneg h1 h0.le
      linarith
    · have hk1 : 0 < k 1 := by
        fin_cases i
        · exact absurd hi (by simp [← h0])
        · exact hi
      refine diversified_two h (Ne.symm hbc) fun x => ?_
      have h1 := hk x
      rw [← h0] at h1
      by_contra h2
      push Not at h2
      linarith [mul_pos hk1 (sub_pos.mpr h2)]
  | [a, b, c, d], hl, _ =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hl
    obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hl
    by_contra hc
    obtain ⟨k, hk0, ⟨i, hi⟩, hk⟩ := database_alternative
      (![fun x => v a x - v b x, fun x => v b x - v c x, fun x => v c x - v d x] :
        Fin 3 → X → ℝ) (by
        rintro ⟨I, hI⟩
        have h1 := hI 0
        have h2 := hI 1
        have h3 := hI 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          total_sub_fun] at h1 h2 h3
        refine hc ⟨I, ?_⟩
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
          and_true, strictAt_iff hv]
        exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hk
    rcases (hk0 0).lt_or_eq with h0 | h0
    · refine h ⟨a, b, c, d, 1 - k 1 / k 0, k 1 / k 0 - k 2 / k 0, k 2 / k 0, Ne.symm hab,
        Ne.symm hac, Ne.symm had, by ring, fun x => ?_⟩
      have h1 := hk x
      have h2 : v a x - ((1 - k 1 / k 0) * v b x + (k 1 / k 0 - k 2 / k 0) * v c x +
          k 2 / k 0 * v d x) = (k 0 * (v a x - v b x) + k 1 * (v b x - v c x) +
            k 2 * (v c x - v d x)) / k 0 := by field_simp; ring
      have h3 := div_nonpos_of_nonpos_of_nonneg h1 h0.le
      linarith
    · rcases (hk0 1).lt_or_eq with h0' | h0'
      · refine h ⟨b, c, d, d, 1 - k 2 / k 1, k 2 / k 1, 0, Ne.symm hbc, Ne.symm hbd, Ne.symm hbd,
          by ring, fun x => ?_⟩
        have h1 := hk x
        rw [← h0] at h1
        have h2 : v b x - ((1 - k 2 / k 1) * v c x + k 2 / k 1 * v d x + 0 * v d x) =
            (0 * (v a x - v b x) + k 1 * (v b x - v c x) + k 2 * (v c x - v d x)) / k 1 := by
          field_simp; ring
        have h3 := div_nonpos_of_nonpos_of_nonneg h1 h0'.le
        linarith
      · have hk1 : 0 < k 2 := by
          fin_cases i
          · exact absurd hi (by simp [← h0])
          · exact absurd hi (by simp [← h0'])
          · exact hi
        refine diversified_two h (Ne.symm hcd) fun x => ?_
        have h1 := hk x
        rw [← h0, ← h0'] at h1
        by_contra h2
        push Not at h2
        linarith [mul_pos hk1 (sub_pos.mpr h2)]
  | _ :: _ :: _ :: _ :: _ :: _, _, hlen =>
    simp only [List.length_cons] at hlen
    omega

/-- **Diversity and diversified matrices** (Gilboa, pp. 242-243): for rankings that are represented
by a matrix as in (27), A4 holds if and only if the matrix is diversified. -/
theorem claim_19_1_diversity_iff {v : A → X → ℝ} (hv : RepresentsRankings v r) :
    DiversityAxiom r ↔ Diversified v :=
  ⟨fun h => diversified_of_listDiversity hv (listDiversity_of_diversity (claim_19_1_order hv) h),
    fun h => diversity_of_listDiversity (listDiversity_of_diversified hv h)⟩

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# One pair of alternatives: a linear functional on databases

First step of the proof of Theorem 10 (Gilboa, p. 243). For two alternatives that are ranked
strictly in one direction by some database and strictly in the other direction by another, the
axioms A1 to A3 give a function on the set of observations whose sum over a database is nonnegative
exactly when the first alternative is ranked weakly above the second. The function is unique up to
multiplication by a positive number. The set of observations may be infinite.
-/

namespace Gilboa.CaseBased

variable {A X : Type*} {r : RankingFamily A X}

/-- A function on observations represents the ranking of one pair of alternatives. -/
def RepresentsPair (t : X → ℝ) (r : RankingFamily A X) (a b : A) : Prop :=
  ∀ I, (r I a b ↔ 0 ≤ total t I) ∧ (r I b a ↔ total t I ≤ 0)

/-- What is not weakly ranked is strictly ranked the other way. -/
theorem strictAt_of_not (h1 : OrderAxiom r) {I : Database X} {a b : A} (h : ¬ r I a b) :
    StrictAt r I b a :=
  ⟨((h1 I).1 a b).resolve_left h, h⟩

/-- The empty database ranks a pair as indifferent if some database ranks it strictly. -/
theorem pair_zero (h1 : OrderAxiom r) (h3 : ArchimedeanAxiom r) {a b : A} {E : Database X}
    (hE : StrictAt r E a b) : r 0 a b := by
  by_contra h
  obtain ⟨l, _, hl⟩ := h3 0 E b a (strictAt_of_not h1 h)
  rw [smul_zero, zero_add] at hl
  exact hl.2 hE.1

/-- Replication preserves a weak ranking. -/
theorem pair_nsmul (h2 : CombinationAxiom r) {a b : A} (h0 : r 0 a b) {I : Database X}
    (hI : r I a b) (k : ℕ) : r (k • I) a b := by
  induction k with
  | zero => simpa using h0
  | succ n ih => rw [succ_nsmul]; exact (h2 _ _ a b).1 ih hI

/-- Replication preserves a strict ranking. -/
theorem pair_nsmul_strict (h2 : CombinationAxiom r) {a b : A} (h0 : r 0 a b) {I : Database X}
    (hI : StrictAt r I a b) {k : ℕ} (hk : 0 < k) : StrictAt r (k • I) a b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add, succ_nsmul, add_comm]
  exact (h2 _ _ a b).2 hI (pair_nsmul h2 h0 hI.1 n)

/-- Finite unions preserve a weak ranking. -/
theorem pair_sum (h2 : CombinationAxiom r) {a b : A} (h0 : r 0 a b) {ι : Type*} (s : Finset ι)
    (I : ι → Database X) (hI : ∀ i ∈ s, r (I i) a b) : r (∑ i ∈ s, I i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h2 _ _ a b).1 (hI i (Finset.mem_insert_self _ _))
      (ih fun j hj => hI j (Finset.mem_insert_of_mem hj))

/-- No nonnegative real combination can balance the databases that favour `a` weakly, among them
one that favours `a` strictly, against databases that favour `b` weakly. -/
theorem pair_no_relation (h2 : CombinationAxiom r) {a b : A} (h0 : r 0 a b)
    (h0' : r 0 b a) {E : Database X} (hE : StrictAt r E a b) {n : ℕ} (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (I : Fin n → Database X) (e : Fin n → Bool)
    (hI : ∀ i, if e i then r (I i) a b else r (I i) b a) {t : ℝ} (ht : 0 < t) :
    ¬ ∀ x, ∑ i, c i * ((if e i then 1 else -1) * (I i x : ℝ)) + t * (E x : ℝ) = 0 := by
  classical
  intro hrel
  let S : Finset X := E.support ∪ Finset.univ.biUnion fun i => (I i).support
  let B : Option (Fin n) → ↥S → ℚ := fun o k =>
    o.elim (E k : ℚ) fun i => (if e i then 1 else -1) * (I i k : ℚ)
  have h1 : ¬ ∃ θ : ↥S → ℝ, (∀ o, ¬ (o = none) → 0 ≤ (fun k => (B o k : ℝ)) ⬝ᵥ θ) ∧
      ∀ o, o = none → 0 < (fun k => (B o k : ℝ)) ⬝ᵥ θ := by
    rintro ⟨θ, hθ1, hθ2⟩
    have h3 : ∑ i, c i * ((fun k => (B (some i) k : ℝ)) ⬝ᵥ θ) +
        t * ((fun k => (B none k : ℝ)) ⬝ᵥ θ) = 0 := by
      have h4 : ∑ k : ↥S, (∑ i, c i * ((if e i then 1 else -1) * (I i k : ℝ)) +
          t * (E k : ℝ)) * θ k = 0 := Finset.sum_eq_zero fun k _ => by rw [hrel k, zero_mul]
      rw [← h4]
      simp only [dotProduct, Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        simp only [B, Option.elim]
        split_ifs <;> push_cast <;> ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [B, Option.elim]
        push_cast
        ring
    have h5 : 0 ≤ ∑ i, c i * ((fun k => (B (some i) k : ℝ)) ⬝ᵥ θ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hθ1 _ (by simp))
    have h6 := mul_pos ht (hθ2 none rfl)
    linarith
  rw [CE.Foundations.integer_marked ℝ B, not_not] at h1
  obtain ⟨z, hz, o, rfl, ho⟩ := h1
  let P : Database X := ∑ i, z (some i) • if e i then I i else 0
  let N : Database X := ∑ i, z (some i) • if e i then 0 else I i
  have hP : r P a b := pair_sum h2 h0 _ _ fun i _ => pair_nsmul h2 h0 (by
    have := hI i
    split_ifs with h
    · simpa only [h, ↓reduceIte] using this
    · exact h0) _
  have hN : r N b a := pair_sum h2 h0' _ _ fun i _ => pair_nsmul h2 h0' (by
    have := hI i
    split_ifs with h
    · exact h0'
    · simpa [h] using this) _
  have hs := (h2 _ _ a b).2 (pair_nsmul_strict h2 h0 hE ho) hP
  have heq : z none • E + P = N := by
    ext x
    by_cases hx : x ∈ S
    · have h3 := hz ⟨x, hx⟩
      rw [Fintype.sum_option] at h3
      have h4 : ((z none • E + P : Database X) x : ℚ) - (N x : ℚ) = 0 := by
        rw [← h3]
        simp only [P, N, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
          smul_eq_mul, B, Option.elim]
        push_cast
        rw [add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      exact_mod_cast sub_eq_zero.mp h4
    · simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
        not_exists, Finsupp.notMem_support_iff] at hx
      simp only [P, N, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, hx.1,
        smul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [hx.2 i]
  rw [heq] at hs
  exact hs.2 hN

/-- **One pair of alternatives.** Under A1, A2 and A3 a pair that is ranked strictly in each
direction by some database is represented by a sum over the observations. -/
theorem pair_exists (h1 : OrderAxiom r) (h2 : CombinationAxiom r) (h3 : ArchimedeanAxiom r)
    {a b : A} {E F : Database X} (hE : StrictAt r E a b) (hF : StrictAt r F b a) :
    ∃ t : X → ℝ, RepresentsPair t r a b := by
  classical
  have h0 := pair_zero h1 h3 hE
  have h0' := pair_zero h1 h3 hF
  let G : Set (X →₀ ℝ) :=
    {w | ∃ (I : Database X) (e : Bool), (if e then r I a b else r I b a) ∧
      w = (if e then (1 : ℝ) else -1) • realVec I}
  let C : PointedCone ℝ (X →₀ ℝ) := Submodule.span _ G
  have hG1 : ∀ I, r I a b → realVec I ∈ C := fun I hI =>
    Submodule.subset_span ⟨I, true, by simpa using hI, by simp⟩
  have hG2 : ∀ I, r I b a → -realVec I ∈ C := fun I hI =>
    Submodule.subset_span ⟨I, false, by simpa using hI, by simp⟩
  have hsm : ∀ (c : ℝ), 0 ≤ c → ∀ w ∈ C, c • w ∈ C := fun c hc w hw =>
    C.smul_mem hc hw
  have hadd : ∀ I J : Database X, realVec (I + J) = realVec I + realVec J := by
    intro I J; ext x; simp
  have hnsmul : ∀ (k : ℕ) (I : Database X), realVec (k • I) = (k : ℝ) • realVec I := by
    intro k I; ext x; simp
  have hEne : realVec E ≠ 0 := by
    intro h
    have hE0 : E = 0 := by
      ext x
      have h4 := DFunLike.congr_fun h x
      rw [realVec_apply] at h4
      simpa using h4
    exact hE.2 (hE0 ▸ h0')
  -- no negative multiple of `E` lies in the cone
  have hkey : ∀ t : ℝ, t • realVec E ∈ C → 0 ≤ t := by
    intro t ht
    by_contra hneg
    push Not at hneg
    obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp ht
    choose I e hI hw using fun i => (g i).2
    refine pair_no_relation h2 h0 h0' hE (fun i => (c i : ℝ)) (fun i => (c i).2) I e hI
      (t := -t) (by linarith) fun x => ?_
    have h4 := DFunLike.congr_fun hg x
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, hw, realVec_apply, smul_eq_mul] at h4
    have h5 : ∑ i, (c i : ℝ) * ((if e i then 1 else -1) * (I i x : ℝ)) = t * (E x : ℝ) := by
      rw [← h4]
      rfl
    rw [h5]
    ring
  -- adding a multiple of `E` moves every vector into the cone
  have hdense : ∀ y : X →₀ ℝ, ∃ t : ℝ, t • realVec E + y ∈ C := by
    obtain ⟨m, _, hm⟩ := id (h3 E F a b hE)
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add y z hy hz =>
      obtain ⟨s, hs⟩ := hy
      obtain ⟨t, ht⟩ := hz
      refine ⟨s + t, ?_⟩
      convert C.add_mem hs ht using 1
      module
    | single x c =>
      have hsing : Finsupp.single x c = c • realVec (Finsupp.single x 1) := by
        ext z
        by_cases hz : x = z
        · subst hz; simp
        · simp [hz]
      rcases le_total 0 c with hc | hc
      · obtain ⟨l, _, hl⟩ := h3 E (Finsupp.single x 1) a b hE
        refine ⟨c * l, ?_⟩
        convert hsm c hc _ (hG1 _ hl.1) using 1
        rw [hadd, hnsmul, hsing]
        module
      · obtain ⟨l, _, hl⟩ := h3 F (Finsupp.single x 1) b a hF
        refine ⟨(-c) * (l * m), ?_⟩
        convert hsm (-c) (by linarith) _ (C.add_mem (hG2 _ hl.1)
          (hsm (l : ℝ) (Nat.cast_nonneg _) _ (hG1 _ hm.1))) using 1
        rw [hadd, hnsmul, hadd, hnsmul, hsing]
        module
  let f : (X →₀ ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton (realVec E) 1 hEne
  obtain ⟨g, hg1, hg2⟩ := riesz_extension C f (by
      rintro ⟨x, hx⟩ hxC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have h4 := hkey t hxC
      rw [LinearPMap.mkSpanSingleton'_apply]
      simpa using h4) (by
      intro y
      obtain ⟨t, ht⟩ := hdense y
      exact ⟨⟨t • realVec E, Submodule.mem_span_singleton.2 ⟨t, rfl⟩⟩, ht⟩)
  have hgE : g (realVec E) = 1 :=
    (hg1 ⟨realVec E, Submodule.mem_span_singleton_self _⟩).trans
      (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)
  let t : X → ℝ := fun x => g (Finsupp.single x 1)
  have htot : ∀ I, total t I = g (realVec I) := fun I => by
    rw [← realTotal_realVec, ← realTotal_of_linear g]
  have hE1 : total t E = 1 := by rw [htot, hgE]
  have hw1 : ∀ I, r I a b → 0 ≤ total t I := fun I hI => by
    rw [htot]; exact hg2 _ (hG1 I hI)
  have hw2 : ∀ I, r I b a → total t I ≤ 0 := fun I hI => by
    have h4 := hg2 _ (hG2 I hI)
    rw [map_neg] at h4
    rw [htot]
    linarith
  have hF1 : total t F < 0 := by
    obtain ⟨l, hl0, hl⟩ := h3 F E b a hF
    have h4 := hw2 _ hl.1
    rw [total_add, total_nsmul, hE1] at h4
    have h5 : (0 : ℝ) < l := Nat.cast_pos.mpr hl0
    nlinarith
  have hs1 : ∀ I, StrictAt r I a b → 0 < total t I := fun I hI => by
    obtain ⟨l, hl0, hl⟩ := h3 I F a b hI
    have h4 := hw1 _ hl.1
    rw [total_add, total_nsmul] at h4
    have h5 : (0 : ℝ) < l := Nat.cast_pos.mpr hl0
    nlinarith
  have hs2 : ∀ I, StrictAt r I b a → total t I < 0 := fun I hI => by
    obtain ⟨l, hl0, hl⟩ := h3 I E b a hI
    have h4 := hw2 _ hl.1
    rw [total_add, total_nsmul, hE1] at h4
    have h5 : (0 : ℝ) < l := Nat.cast_pos.mpr hl0
    nlinarith
  refine ⟨t, fun I => ⟨⟨hw1 I, fun h => ?_⟩, ⟨hw2 I, fun h => ?_⟩⟩⟩
  · by_contra hn
    linarith [hs2 I (strictAt_of_not h1 hn)]
  · by_contra hn
    linarith [hs1 I (strictAt_of_not h1 hn)]

/-- A strict ranking under a function that represents the pair. -/
theorem pair_strict {t : X → ℝ} {a b : A} (ht : RepresentsPair t r a b) (I : Database X) :
    StrictAt r I a b ↔ 0 < total t I := by
  change r I a b ∧ ¬ r I b a ↔ _
  rw [(ht I).1, (ht I).2, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- Reversing the pair changes the sign. -/
theorem pair_neg {t : X → ℝ} {a b : A} (ht : RepresentsPair t r a b) :
    RepresentsPair (fun x => -t x) r b a := by
  intro I
  have h : total (fun x => -t x) I = -total t I := by
    simpa using total_const_mul (-1) t I
  rw [h, neg_nonneg, neg_nonpos]
  exact ⟨(ht I).2, (ht I).1⟩

/-- Positive multiples represent the same pair. -/
theorem pair_smul {t : X → ℝ} {a b : A} (ht : RepresentsPair t r a b) {l : ℝ} (hl : 0 < l) :
    RepresentsPair (fun x => l * t x) r a b := by
  intro I
  have h := ht I
  rw [total_const_mul, mul_nonneg_iff_of_pos_left hl]
  refine ⟨h.1, h.2.trans ⟨fun h1 => by nlinarith, fun h1 => ?_⟩⟩
  by_contra hc
  push Not at hc
  linarith [mul_pos hl hc]

/-- Two functions with the same sign on every database, and with a positive and a negative sum
somewhere, are positive multiples of each other. -/
theorem total_sign_unique {s t : X → ℝ}
    (h : ∀ I : Database X, 0 ≤ total s I ↔ 0 ≤ total t I) {E F : Database X}
    (hE : 0 < total s E) (hE' : 0 < total t E) (hF : total s F < 0) :
    ∃ l : ℝ, 0 < l ∧ ∀ x, t x = l * s x := by
  -- databases with a negative sum have equal normalised sums
  have key : ∀ I, total s I < 0 → total s I * total t E = total t I * total s E := by
    have hone : ∀ (p q : X → ℝ), (∀ I : Database X, 0 ≤ total p I ↔ 0 ≤ total q I) →
        0 < total p E → 0 < total q E → ∀ I, total p I < 0 →
          ¬ total p I * total q E < total q I * total p E := by
      intro p q hpq hpE hqE I hpI hlt
      have hqI : total q I < 0 := by
        by_contra hc
        push Not at hc
        linarith [(hpq I).mpr hc]
      have h1 : (-total q I) / total q E < (-total p I) / total p E := by
        rw [div_lt_div_iff₀ hqE hpE]
        linarith
      obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn h1
      have hq0 : (0 : ℝ) < q' := lt_trans (div_pos (by linarith) hqE) hq1
      have hq0' : 0 < q' := by exact_mod_cast hq0
      have hden : (0 : ℝ) < q'.den := Nat.cast_pos.mpr q'.den_pos
      have hnum : (q' : ℝ) = (q'.num.toNat : ℝ) / q'.den := by
        have h2 : ((q'.num.toNat : ℤ) : ℝ) = (q'.num : ℝ) := by
          rw [Int.toNat_of_nonneg (Rat.num_pos.mpr hq0').le]
        have h3 : (q'.num.toNat : ℝ) = (q'.num : ℝ) := by exact_mod_cast h2
        rw [h3]
        exact_mod_cast (Rat.num_div_den q').symm
      rw [hnum] at hq1 hq2
      rw [div_lt_div_iff₀ hqE hden] at hq1
      rw [div_lt_div_iff₀ hden hpE] at hq2
      have h4 := hpq (q'.num.toNat • E + q'.den • I)
      simp only [total_add, total_nsmul] at h4
      have h5 := h4.mpr (by linarith)
      linarith
    intro I hI
    refine le_antisymm (not_lt.mp ?_) (not_lt.mp (hone s t h hE hE' I hI))
    intro hlt
    have hI' : total t I < 0 := by
      by_contra hc
      push Not at hc
      linarith [(h I).mpr hc]
    exact hone t s (fun I => (h I).symm) hE' hE I hI' hlt
  have hall : ∀ I, total s I * total t E = total t I * total s E := by
    intro I
    obtain ⟨n, hn⟩ := exists_nat_gt (total s I / (-total s F))
    rw [div_lt_iff₀ (by linarith)] at hn
    have h1 := key (I + n • F) (by simp only [total_add, total_nsmul]; linarith)
    have h2 := key F hF
    simp only [total_add, total_nsmul] at h1
    linear_combination h1 - (n : ℝ) * h2
  refine ⟨total t E / total s E, div_pos hE' hE, fun x => ?_⟩
  have h1 := hall (Finsupp.single x 1)
  simp only [total_single, Nat.cast_one, one_mul] at h1
  field_simp
  linarith

/-- **One pair of alternatives: uniqueness.** Two functions that represent the same pair, ranked
strictly in each direction by some database, are positive multiples of each other. -/
theorem pair_unique {s t : X → ℝ} {a b : A} (hs : RepresentsPair s r a b)
    (ht : RepresentsPair t r a b) {E F : Database X} (hE : StrictAt r E a b)
    (hF : StrictAt r F b a) : ∃ l : ℝ, 0 < l ∧ ∀ x, t x = l * s x := by
  refine total_sign_unique (fun I => (hs I).1.symm.trans (ht I).1) ((pair_strict hs E).mp hE)
    ((pair_strict ht E).mp hE) (F := F) ?_
  by_contra hc
  push Not at hc
  exact hF.2 ((hs F).1.mpr hc)

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 10: rankings by sums over cases

Gilboa, p. 243 (Gilboa and Schmeidler, 2001). A family of rankings, one for each database,
satisfies Order, Combination, the Archimedean axiom and Diversity if and only if it is represented
by a diversified matrix through (27), and the matrix is unique up to a positive scalar and a matrix
with identical rows. The set of alternatives and the set of observations are arbitrary.

The proof first represents every pair of alternatives by a function on observations. For three
alternatives, Diversity makes the function of the outer pair a positive combination of the
functions of the two inner pairs. The scales are then fixed relative to two alternatives; for any
two others, the linear independence that four-element Diversity gives makes the scales agree.
-/

namespace Gilboa.CaseBased

variable {A X : Type*} {r : RankingFamily A X}

/-- A sign condition on databases passes to all nonnegative real weights. -/
theorem triple_real_nonneg {p q s : X → ℝ} {E : Database X} (hp : 0 < total p E)
    (hq : 0 < total q E) (h : ∀ I : Database X, 0 < total p I → 0 < total q I → 0 ≤ total s I)
    {w : X →₀ ℝ} (hw : ∀ x, 0 ≤ w x) (hpw : 0 ≤ realTotal p w) (hqw : 0 ≤ realTotal q w) :
    0 ≤ realTotal s w := by
  have h1 : ∀ d : ℝ, 0 < d → 0 ≤ realTotal s w + d * total s E := by
    intro d hd
    have hnn : ∀ x, 0 ≤ (w + d • realVec E) x := fun x => by
      simpa using add_nonneg (hw x) (mul_nonneg hd.le (Nat.cast_nonneg (E x)))
    have hval : ∀ t : X → ℝ, realTotal t (w + d • realVec E) = realTotal t w + d * total t E := by
      intro t; simp
    have hp' : 0 < realTotal p (w + d • realVec E) := by
      rw [hval]; exact add_pos_of_nonneg_of_pos hpw (mul_pos hd hp)
    have hq' : 0 < realTotal q (w + d • realVec E) := by
      rw [hval]; exact add_pos_of_nonneg_of_pos hqw (mul_pos hd hq)
    rw [← hval]
    refine ge_of_tendsto (floorVec_tendsto s hnn) ?_
    filter_upwards [(floorVec_tendsto p hnn).eventually_const_lt hp',
      (floorVec_tendsto q hnn).eventually_const_lt hq', Filter.eventually_gt_atTop 0]
      with N hNp hNq hN
    have h2 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact div_nonneg (h _ ((div_pos_iff_of_pos_right h2).mp hNp)
      ((div_pos_iff_of_pos_right h2).mp hNq)) h2.le
  by_contra hc
  push Not at hc
  have h2 : 0 < -realTotal s w / (2 * (|total s E| + 1)) :=
    div_pos (by linarith) (by positivity)
  have h3 := h1 _ h2
  have h4 : -realTotal s w / (2 * (|total s E| + 1)) * total s E ≤ -realTotal s w / 2 := by
    have h5 : -realTotal s w / (2 * (|total s E| + 1)) * (|total s E| + 1) =
        -realTotal s w / 2 := by
      have : |total s E| + 1 ≠ 0 := by positivity
      field_simp
    rw [← h5]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (total s E)]) h2.le
  linarith

/-- If databases realise all four sign patterns of two functions, nonnegative real weights realise
all pairs of values. -/
theorem triple_real_surjective {p q : X → ℝ} {I₁ I₂ I₃ I₄ : Database X}
    (h1 : 0 < total p I₁ ∧ 0 < total q I₁) (h2 : 0 < total p I₂ ∧ total q I₂ < 0)
    (h3 : total p I₃ < 0 ∧ 0 < total q I₃) (h4 : total p I₄ < 0 ∧ total q I₄ < 0) (a b : ℝ) :
    ∃ w : X →₀ ℝ, (∀ x, 0 ≤ w x) ∧ realTotal p w = a ∧ realTotal q w = b := by
  have hcomb : ∀ (I J : Database X) (c d : ℝ), 0 ≤ c → 0 ≤ d →
      ∃ w : X →₀ ℝ, (∀ x, 0 ≤ w x) ∧ realTotal p w = c * total p I + d * total p J ∧
        realTotal q w = c * total q I + d * total q J := by
    intro I J c d hc hd
    refine ⟨c • realVec I + d • realVec J, fun x => ?_, by simp, by simp⟩
    simpa using add_nonneg (mul_nonneg hc (Nat.cast_nonneg (I x)))
      (mul_nonneg hd (Nat.cast_nonneg (J x)))
  have hscale : ∀ (w : X →₀ ℝ), (∀ x, 0 ≤ w x) → ∀ c : ℝ, 0 ≤ c → ∀ x, 0 ≤ (c • w) x := by
    intro w hw c hc x
    simpa using mul_nonneg hc (hw x)
  have hfirst : ∃ w : X →₀ ℝ, (∀ x, 0 ≤ w x) ∧ realTotal p w = a ∧ realTotal q w = 0 := by
    obtain ⟨w, hw, hw1, hw2⟩ := hcomb I₁ I₂ (-total q I₂) (total q I₁) (by linarith) h1.2.le
    obtain ⟨u, hu, hu1, hu2⟩ := hcomb I₃ I₄ (-total q I₄) (total q I₃) (by linarith) h3.2.le
    have hwp : 0 < realTotal p w := by
      rw [hw1]
      exact add_pos (mul_pos (by linarith) h1.1) (mul_pos h1.2 h2.1)
    have hup : realTotal p u < 0 := by
      rw [hu1]
      exact add_neg (mul_neg_of_pos_of_neg (by linarith) h3.1) (mul_neg_of_pos_of_neg h3.2 h4.1)
    rcases le_total 0 a with ha | ha
    · refine ⟨(a / realTotal p w) • w, hscale w hw _ (div_nonneg ha hwp.le), ?_, ?_⟩
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hwp.ne']
      · rw [map_smul, hw2, smul_eq_mul]; ring
    · refine ⟨(a / realTotal p u) • u, hscale u hu _ (div_nonneg_of_nonpos ha hup.le), ?_, ?_⟩
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hup.ne]
      · rw [map_smul, hu2, smul_eq_mul]; ring
  have hsecond : ∃ w : X →₀ ℝ, (∀ x, 0 ≤ w x) ∧ realTotal p w = 0 ∧ realTotal q w = b := by
    obtain ⟨w, hw, hw1, hw2⟩ := hcomb I₁ I₃ (-total p I₃) (total p I₁) (by linarith) h1.1.le
    obtain ⟨u, hu, hu1, hu2⟩ := hcomb I₂ I₄ (-total p I₄) (total p I₂) (by linarith) h2.1.le
    have hwp : 0 < realTotal q w := by
      rw [hw2]
      exact add_pos (mul_pos (by linarith) h1.2) (mul_pos h1.1 h3.2)
    have hup : realTotal q u < 0 := by
      rw [hu2]
      exact add_neg (mul_neg_of_pos_of_neg (by linarith) h2.2) (mul_neg_of_pos_of_neg h2.1 h4.2)
    rcases le_total 0 b with ha | ha
    · refine ⟨(b / realTotal q w) • w, hscale w hw _ (div_nonneg ha hwp.le), ?_, ?_⟩
      · rw [map_smul, hw1, smul_eq_mul]; ring
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hwp.ne']
    · refine ⟨(b / realTotal q u) • u, hscale u hu _ (div_nonneg_of_nonpos ha hup.le), ?_, ?_⟩
      · rw [map_smul, hu1, smul_eq_mul]; ring
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hup.ne]
  obtain ⟨w, hw, hw1, hw2⟩ := hfirst
  obtain ⟨u, hu, hu1, hu2⟩ := hsecond
  exact ⟨w + u, fun x => add_nonneg (hw x) (hu x), by simp [hw1, hu1], by simp [hw2, hu2]⟩

/-- Three functions on observations: if two of them realise all sign patterns, and the third has
the sign of the first two whenever these agree, it is a combination of them with positive
coefficients. -/
theorem triple_combination {p q s : X → ℝ}
    (hpos : ∀ I : Database X, 0 < total p I → 0 < total q I → 0 ≤ total s I)
    (hneg : ∀ I : Database X, total p I < 0 → total q I < 0 → total s I ≤ 0)
    {I₁ I₂ I₃ I₄ J₁ J₂ : Database X}
    (h1 : 0 < total p I₁ ∧ 0 < total q I₁) (h2 : 0 < total p I₂ ∧ total q I₂ < 0)
    (h3 : total p I₃ < 0 ∧ 0 < total q I₃) (h4 : total p I₄ < 0 ∧ total q I₄ < 0)
    (h5 : 0 < total s J₁ ∧ total q J₁ < 0) (h6 : 0 < total s J₂ ∧ total p J₂ < 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x, s x = a * p x + b * q x := by
  have hpos' : ∀ w : X →₀ ℝ, (∀ x, 0 ≤ w x) → 0 ≤ realTotal p w → 0 ≤ realTotal q w →
      0 ≤ realTotal s w := fun w hw => triple_real_nonneg h1.1 h1.2 hpos hw
  have hminus : ∀ (t : X → ℝ) (I : Database X), total (fun x => -t x) I = -total t I := by
    intro t I; simpa using total_const_mul (-1) t I
  have hrminus : ∀ (t : X → ℝ) (w : X →₀ ℝ),
      realTotal (fun x => -t x) w = -realTotal t w := by
    intro t w; simp [realTotal_apply]
  have hneg' : ∀ w : X →₀ ℝ, (∀ x, 0 ≤ w x) → realTotal p w ≤ 0 → realTotal q w ≤ 0 →
      realTotal s w ≤ 0 := by
    intro w hw hp hq
    have h7 := triple_real_nonneg (p := fun x => -p x) (q := fun x => -q x) (s := fun x => -s x)
      (E := I₄) (by rw [hminus]; linarith) (by rw [hminus]; linarith) (fun I hI hI' => by
        rw [hminus] at *
        linarith [hneg I (by linarith) (by linarith)]) hw (by rw [hrminus]; linarith)
        (by rw [hrminus]; linarith)
    rw [hrminus] at h7
    linarith
  have hsurj := triple_real_surjective h1 h2 h3 h4
  -- the third functional vanishes where the first two do
  have hzero : ∀ w : X →₀ ℝ, realTotal p w = 0 → realTotal q w = 0 → realTotal s w = 0 := by
    intro w hp hq
    let u : X →₀ ℝ := w.mapRange (fun c : ℝ => |c|) abs_zero
    have hu : ∀ x, u x = |w x| := fun x => rfl
    obtain ⟨z, hz, hz1, hz2⟩ := hsurj (-realTotal p u) (-realTotal q u)
    have h7 : ∀ x, 0 ≤ (u + z) x := fun x => add_nonneg (by rw [hu]; exact abs_nonneg _) (hz x)
    have h8 : ∀ x, 0 ≤ (w + (u + z)) x := fun x => by
      have := neg_abs_le (w x)
      have := hz x
      simp only [Finsupp.add_apply, hu]
      linarith
    have h9 : realTotal p (u + z) = 0 := by rw [map_add, hz1]; ring
    have h10 : realTotal q (u + z) = 0 := by rw [map_add, hz2]; ring
    have h11 : realTotal s (u + z) = 0 :=
      le_antisymm (hneg' _ h7 h9.le h10.le) (hpos' _ h7 h9.ge h10.ge)
    have h12 : realTotal p (w + (u + z)) = 0 := by rw [map_add, hp, h9, add_zero]
    have h13 : realTotal q (w + (u + z)) = 0 := by rw [map_add, hq, h10, add_zero]
    have h14 : realTotal s (w + (u + z)) = 0 :=
      le_antisymm (hneg' _ h8 h12.le h13.le) (hpos' _ h8 h12.ge h13.ge)
    rwa [map_add, h11, add_zero] at h14
  obtain ⟨w, hw, hw1, hw2⟩ := hsurj 1 0
  obtain ⟨u, hu, hu1, hu2⟩ := hsurj 0 1
  have hlin : ∀ x, s x = realTotal s w * p x + realTotal s u * q x := by
    intro x
    have h7 := hzero (Finsupp.single x 1 - p x • w - q x • u) (by simp [hw1, hu1])
      (by simp [hw2, hu2])
    simp only [map_sub, map_smul, realTotal_single, smul_eq_mul, one_mul] at h7
    linarith
  have htot : ∀ I, total s I = realTotal s w * total p I + realTotal s u * total q I := by
    intro I
    rw [show s = fun x => realTotal s w * p x + realTotal s u * q x from funext hlin,
      total_add_fun (fun x => _ * p x), total_const_mul, total_const_mul,
      ← show s = fun x => realTotal s w * p x + realTotal s u * q x from funext hlin]
  have ha : 0 ≤ realTotal s w := hpos' w hw (by rw [hw1]; norm_num) hw2.ge
  have hb : 0 ≤ realTotal s u := hpos' u hu hu1.ge (by rw [hu2]; norm_num)
  refine ⟨_, _, ha.lt_of_ne fun h => ?_, hb.lt_of_ne fun h => ?_, hlin⟩
  · have h7 := htot J₁
    rw [← h, zero_mul, zero_add] at h7
    linarith [mul_nonpos_of_nonneg_of_nonpos hb h5.2.le, h5.1]
  · have h7 := htot J₂
    rw [← h, zero_mul, add_zero] at h7
    linarith [mul_nonpos_of_nonneg_of_nonpos ha h6.2.le, h6.1]

/-- A strict ranking in the reverse direction under a function that represents the pair. -/
theorem pair_strict_rev {t : X → ℝ} {a b : A} (ht : RepresentsPair t r a b) (I : Database X) :
    StrictAt r I b a ↔ total t I < 0 := by
  change r I b a ∧ ¬ r I a b ↔ _
  rw [(ht I).1, (ht I).2, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- **Three alternatives.** The function of the outer pair is a positive combination of the
functions of the inner pairs. -/
theorem triple_pairs (h1 : OrderAxiom r) (h4 : ListDiversity r) {a b c : A} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) {p q s : X → ℝ} (hp : RepresentsPair p r a b)
    (hq : RepresentsPair q r b c) (hs : RepresentsPair s r a c) :
    ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ ∀ x, s x = l * p x + m * q x := by
  have hlist : ∀ x y z : A, x ≠ y → y ≠ z → x ≠ z →
      ∃ I, StrictAt r I x y ∧ StrictAt r I y z ∧ StrictAt r I x z := by
    intro x y z hxy hyz hxz
    obtain ⟨I, hI⟩ := h4 [x, y, z] (by simp [hxy, hyz, hxz]) (by simp)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hI
    exact ⟨I, hI.1.1, hI.2.1, hI.1.2⟩
  obtain ⟨I₁, h11, h12, _⟩ := hlist a b c hab hbc hac
  obtain ⟨I₂, h21, h22, h23⟩ := hlist a c b hac hbc.symm hab
  obtain ⟨I₃, h31, h32, h33⟩ := hlist b a c hab.symm hac hbc
  obtain ⟨I₄, h41, h42, _⟩ := hlist c b a hbc.symm hab.symm hac.symm
  refine triple_combination (fun I hI hI' => ?_) (fun I hI hI' => ?_)
    ⟨(pair_strict hp I₁).mp h11, (pair_strict hq I₁).mp h12⟩
    ⟨(pair_strict hp I₂).mp h23, (pair_strict_rev hq I₂).mp h22⟩
    ⟨(pair_strict_rev hp I₃).mp h31, (pair_strict hq I₃).mp h33⟩
    ⟨(pair_strict_rev hp I₄).mp h42, (pair_strict_rev hq I₄).mp h41⟩
    (J₁ := I₂) (J₂ := I₃)
    ⟨(pair_strict hs I₂).mp h21, (pair_strict_rev hq I₂).mp h22⟩
    ⟨(pair_strict hs I₃).mp h32, (pair_strict_rev hp I₃).mp h31⟩
  · exact (hs I).1.mp ((h1 I).2 _ _ _ ((hp I).1.mpr hI.le) ((hq I).1.mpr hI'.le))
  · exact (hs I).2.mp ((h1 I).2 _ _ _ ((hq I).2.mpr hI'.le) ((hp I).2.mpr hI.le))

/-- **Independence.** Functions that represent the comparisons of at most three alternatives with
a common further one are linearly independent. -/
theorem pairs_independent (h4 : ListDiversity r) (S : Finset A) (hS : S.card ≤ 3) {e : A}
    (he : e ∉ S) {t : A → X → ℝ} (ht : ∀ a ∈ S, RepresentsPair (t a) r a e) {c : A → ℝ}
    (h : ∀ x, ∑ a ∈ S, c a * t a x = 0) : ∀ a ∈ S, c a = 0 := by
  classical
  obtain ⟨I, hI1, hI2⟩ := diversity_sign_pattern h4 S hS he fun a => 0 ≤ c a
  have h1 : ∑ a ∈ S, c a * total (t a) I = 0 := by
    have h2 : ∑ a ∈ S, c a * total (t a) I = total (fun x => ∑ a ∈ S, c a * t a x) I := by
      simp only [total, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
    rw [h2]
    simp [h, total]
  have hnn : ∀ a ∈ S, 0 ≤ c a * total (t a) I := by
    intro a ha
    by_cases hc : 0 ≤ c a
    · exact mul_nonneg hc ((pair_strict (ht a ha) I).mp (hI1 a ha hc)).le
    · exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp hc).le
        ((pair_strict_rev (ht a ha) I).mp (hI2 a ha hc)).le
  intro a ha
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h1 a ha
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h4
  · by_cases hc : 0 ≤ c a
    · exact absurd h4 ((pair_strict (ht a ha) I).mp (hI1 a ha hc)).ne'
    · exact absurd h4 ((pair_strict_rev (ht a ha) I).mp (hI2 a ha hc)).ne

/-- **Theorem 10, existence**: A1 to A3 and the list form of Diversity give a matrix that
represents the rankings. -/
theorem representation_exists (h1 : OrderAxiom r) (h2 : CombinationAxiom r)
    (h3 : ArchimedeanAxiom r) (h4 : ListDiversity r) : ∃ v, RepresentsRankings v r := by
  classical
  by_cases hsub : Subsingleton A
  · refine ⟨fun _ _ => 0, fun I a b => ?_⟩
    rw [Subsingleton.elim a b]
    simpa using Kreps.ChoicePreferenceUtility.complete_refl (h1 I).1 b
  rw [not_subsingleton_iff_nontrivial] at hsub
  obtain ⟨o, e, hoe⟩ := exists_pair_ne A
  have hstrict : ∀ a b : A, a ≠ b → ∃ I, StrictAt r I a b := by
    intro a b hab
    obtain ⟨I, hI⟩ := h4 [a, b] (by simp [hab]) (by simp)
    exact ⟨I, by simpa using hI⟩
  have hpair : ∀ a b : A, a ≠ b → ∃ t, RepresentsPair t r a b := by
    intro a b hab
    obtain ⟨E, hE⟩ := hstrict a b hab
    obtain ⟨F, hF⟩ := hstrict b a hab.symm
    exact pair_exists h1 h2 h3 hE hF
  obtain ⟨q, hq⟩ := hpair e o hoe.symm
  -- scales fixed relative to `o` and `e`
  have hscale : ∀ a, ∃ s : X → ℝ, (a ≠ o → RepresentsPair s r a o) ∧
      (a ≠ e → RepresentsPair (fun x => s x - q x) r a e) ∧ (a = o → s = fun _ => 0) ∧
        (a = e → s = q) := by
    intro a
    by_cases hao : a = o
    · subst hao
      refine ⟨fun _ => 0, fun h => absurd rfl h, fun _ => ?_, fun _ => rfl,
        fun h => absurd h hoe⟩
      simpa using pair_neg hq
    by_cases hae : a = e
    · subst hae
      exact ⟨q, fun _ => hq, fun h => absurd rfl h, fun h => absurd h hao, fun _ => rfl⟩
    obtain ⟨p, hp⟩ := hpair a e hae
    obtain ⟨s, hs⟩ := hpair a o hao
    obtain ⟨l, m, hl, hm, hlm⟩ := triple_pairs h1 h4 hae hoe.symm hao hp hq hs
    refine ⟨fun x => m⁻¹ * s x, fun _ => pair_smul hs (inv_pos.mpr hm), fun _ => ?_,
      fun h => absurd h hao, fun h => absurd h hae⟩
    have h5 : (fun x => m⁻¹ * s x - q x) = fun x => (m⁻¹ * l) * p x := by
      funext x
      rw [hlm x]
      field_simp
      ring
    rw [h5]
    exact pair_smul hp (mul_pos (inv_pos.mpr hm) hl)
  choose v hvo hve hv0 hvq using hscale
  have hall : ∀ a b, a ≠ b → RepresentsPair (fun x => v a x - v b x) r a b := by
    intro a b hab
    by_cases hbo : b = o
    · subst hbo
      simpa [hv0 b rfl] using hvo a hab
    by_cases hao : a = o
    · subst hao
      simpa [hv0 a rfl] using pair_neg (hvo b hbo)
    by_cases hbe : b = e
    · subst hbe
      simpa [hvq b rfl] using hve a hab
    by_cases hae : a = e
    · subst hae
      simpa [hvq a rfl] using pair_neg (hve b hbe)
    obtain ⟨t, ht⟩ := hpair a b hab
    obtain ⟨l, m, hl, hm, hlm⟩ :=
      triple_pairs h1 h4 hao (Ne.symm hbo) hab (hvo a hao) (pair_neg (hvo b hbo)) ht
    obtain ⟨l', m', hl', hm', hlm'⟩ :=
      triple_pairs h1 h4 hae (Ne.symm hbe) hab (hve a hae) (pair_neg (hve b hbe)) ht
    let S : Finset A := {a, b, o}
    let c : A → ℝ := fun y => if y = a then l' - l else if y = b then m - m' else l - m
    have hsum : ∀ g : A → ℝ, ∑ y ∈ S, c y * g y =
        (l' - l) * g a + ((m - m') * g b + (l - m) * g o) := by
      intro g
      rw [Finset.sum_insert (by simp [hab, hao]), Finset.sum_insert (by simp [hbo]),
        Finset.sum_singleton]
      simp [c, hab.symm, Ne.symm hao, Ne.symm hbo]
    have hind := pairs_independent h4 S Finset.card_le_three (e := e)
      (by simp [S, Ne.symm hae, Ne.symm hbe, hoe.symm]) (t := fun y x => v y x - q x)
      (fun y hy => hve y (by
        rintro rfl
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with h | h | h
        · exact hae h.symm
        · exact hbe h.symm
        · exact hoe h.symm)) (c := c) (fun x => by
        rw [hsum fun y => v y x - q x, hv0 o rfl]
        have h5 := hlm x
        have h6 := hlm' x
        linarith)
    have h5 := hind b (by simp [S])
    have h6 := hind o (by simp [S])
    simp only [c, hab.symm, Ne.symm hao, Ne.symm hbo, ↓reduceIte] at h5 h6
    have h7 : (fun x => v a x - v b x) = fun x => l⁻¹ * t x := by
      funext x
      rw [hlm x, show m = l by linarith]
      field_simp
      ring
    rw [h7]
    exact pair_smul ht (inv_pos.mpr hl)
  refine ⟨v, fun I a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    simpa using Kreps.ChoicePreferenceUtility.complete_refl (h1 I).1 a
  · rw [(hall a b hab I).1, total_sub_fun, sub_nonneg]

/-- **Theorem 10** (Gilboa, p. 243; Gilboa and Schmeidler, 2001). The rankings satisfy A1 to A4 if
and only if a diversified matrix represents them by sums over the database, as in (27). Both the
set of alternatives and the set of observations may be infinite. -/
theorem theorem_10 (r : RankingFamily A X) :
    (OrderAxiom r ∧ CombinationAxiom r ∧ ArchimedeanAxiom r ∧ DiversityAxiom r) ↔
      ∃ v : A → X → ℝ, Diversified v ∧ RepresentsRankings v r := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨v, hv⟩ := representation_exists h1 h2 h3 (listDiversity_of_diversity h1 h4)
    exact ⟨v, (claim_19_1_diversity_iff hv).mp h4, hv⟩
  · rintro ⟨v, hd, hv⟩
    exact ⟨claim_19_1_order hv, claim_19_1_combination hv, claim_19_1_archimedean hv,
      (claim_19_1_diversity_iff hv).mpr hd⟩

/-- **Theorem 10, uniqueness** (Gilboa, p. 243). When the matrix `v` represents rankings that
satisfy the axioms, a matrix `u` represents them too if and only if `u` is a positive multiple of
`v` plus a matrix with identical rows. -/
theorem theorem_10_unique {v : A → X → ℝ} (hv : RepresentsRankings v r) (h4 : DiversityAxiom r)
    (u : A → X → ℝ) :
    RepresentsRankings u r ↔
      ∃ (l : ℝ) (β : X → ℝ), 0 < l ∧ ∀ a x, u a x = l * v a x + β x := by
  classical
  constructor
  · intro hu
    have hl := listDiversity_of_diversity (claim_19_1_order hv) h4
    by_cases hsub : Subsingleton A
    · rcases isEmpty_or_nonempty A with he | ⟨⟨a⟩⟩
      · exact ⟨1, fun _ => 0, one_pos, fun a => isEmptyElim a⟩
      · refine ⟨1, fun x => u a x - v a x, one_pos, fun b x => ?_⟩
        rw [Subsingleton.elim b a]
        ring
    rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨o, e, hoe⟩ := exists_pair_ne A
    have hrep : ∀ w : A → X → ℝ, RepresentsRankings w r → ∀ a b,
        RepresentsPair (fun x => w a x - w b x) r a b := by
      intro w hw a b I
      rw [hw, hw, total_sub_fun, sub_nonneg, sub_nonpos]
      exact ⟨Iff.rfl, Iff.rfl⟩
    have hprop : ∀ a b, a ≠ b → ∃ l : ℝ, 0 < l ∧
        ∀ x, u a x - u b x = l * (v a x - v b x) := by
      intro a b hab
      obtain ⟨E, hE⟩ := hl [a, b] (by simp [hab]) (by simp)
      obtain ⟨F, hF⟩ := hl [b, a] (by simp [hab.symm]) (by simp)
      exact pair_unique (hrep v hv a b) (hrep u hu a b) (E := E) (F := F) (by simpa using hE)
        (by simpa using hF)
    obtain ⟨l, hl0, hle⟩ := hprop e o hoe.symm
    refine ⟨l, fun x => u o x - l * v o x, hl0, fun a x => ?_⟩
    by_cases hao : a = o
    · subst hao; ring
    by_cases hae : a = e
    · subst hae; linarith [hle x]
    obtain ⟨m, _, hm⟩ := hprop a o hao
    obtain ⟨n, _, hn⟩ := hprop a e hae
    let c : A → ℝ := fun y => if y = a then m - n else n - l
    have hsum : ∀ g : A → ℝ, ∑ y ∈ ({a, e} : Finset A), c y * g y =
        (m - n) * g a + (n - l) * g e := by
      intro g
      rw [Finset.sum_insert (by simp [hae]), Finset.sum_singleton]
      simp [c, Ne.symm hae]
    have hind := pairs_independent hl {a, e} (Finset.card_le_two.trans (by norm_num)) (e := o)
      (by simp [Ne.symm hao, hoe]) (t := fun y x => v y x - v o x) (fun y _ => hrep v hv y o)
      (c := c) (fun z => by
        rw [hsum fun y => v y z - v o z]
        linarith [hle z, hm z, hn z])
    have h5 := hind a (by simp)
    have h6 := hind e (by simp)
    simp only [c, Ne.symm hae, ↓reduceIte] at h5 h6
    have h7 := hm x
    rw [show m = l by linarith] at h7
    linarith
  · rintro ⟨l, β, hl, hu⟩ I a b
    have h5 : ∀ a, total (u a) I = l * total (v a) I + total β I := by
      intro a
      rw [show u a = fun x => l * v a x + β x from funext (hu a),
        total_add_fun (fun x => l * v a x), total_const_mul]
    rw [hv, h5, h5]
    constructor
    · intro h
      nlinarith [mul_le_mul_of_nonneg_left h hl.le]
    · intro h
      exact le_of_mul_le_mul_left (by linarith) hl

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 10 needs Diversity

Gilboa, p. 243, says that the richness condition A4 is there by mathematical necessity. The module
gives a family of rankings of four alternatives, with two types of observations, that satisfies
Order, Combination and the Archimedean axiom but is not represented by any matrix through (27). Each
pair of alternatives is compared by a threshold for the ratio of the two counts. A matrix would
make the six thresholds satisfy an equation, and the ones chosen here do not.
-/

namespace Gilboa.CaseBased

/-- The signs of the thresholds. -/
def thresholdSign : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, 1; -1, 0, 1, 1; -1, -1, 0, 1; -1, -1, -1, 0]

/-- The thresholds for the ratio of the two counts. -/
def thresholdValue : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 2, 3; -1, 0, 4, 5; -2, -4, 0, 7; -3, -5, -7, 0]

/-- The margin of one alternative over another. -/
def thresholdMargin (I : Database (Fin 2)) (a b : Fin 4) : ℤ :=
  thresholdValue a b * I 1 - thresholdSign a b * I 0

/-- The threshold rankings: a nonnegative margin. -/
def thresholdRanking : RankingFamily (Fin 4) (Fin 2) := fun I a b => 0 ≤ thresholdMargin I a b

/-- The margin changes sign when the pair is reversed. -/
theorem thresholdMargin_symm (I : Database (Fin 2)) (a b : Fin 4) :
    thresholdMargin I b a = -thresholdMargin I a b := by
  have h1 : ∀ a b, thresholdValue b a = -thresholdValue a b := by decide
  have h2 : ∀ a b, thresholdSign b a = -thresholdSign a b := by decide
  rw [thresholdMargin, thresholdMargin, h1 a b, h2 a b]
  ring

/-- The margin is additive over databases. -/
theorem thresholdMargin_add (I J : Database (Fin 2)) (a b : Fin 4) :
    thresholdMargin (I + J) a b = thresholdMargin I a b + thresholdMargin J a b := by
  simp only [thresholdMargin, Finsupp.add_apply]
  push_cast
  ring

/-- The margin of a replicated database. -/
theorem thresholdMargin_nsmul (k : ℕ) (I : Database (Fin 2)) (a b : Fin 4) :
    thresholdMargin (k • I) a b = k * thresholdMargin I a b := by
  simp only [thresholdMargin, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- A strict threshold ranking is a positive margin. -/
theorem thresholdRanking_strict (I : Database (Fin 2)) (a b : Fin 4) :
    StrictAt thresholdRanking I a b ↔ 0 < thresholdMargin I a b := by
  change 0 ≤ thresholdMargin I a b ∧ ¬ 0 ≤ thresholdMargin I b a ↔ _
  rw [thresholdMargin_symm I a b]
  omega

/-- The threshold rankings are complete and transitive. -/
theorem thresholdRanking_order : OrderAxiom thresholdRanking := by
  refine fun I => ⟨fun a b => ?_, fun a b c h1 h2 => ?_⟩
  · change 0 ≤ thresholdMargin I a b ∨ 0 ≤ thresholdMargin I b a
    rw [thresholdMargin_symm I a b]
    omega
  · change 0 ≤ thresholdMargin I a c
    change 0 ≤ thresholdMargin I a b at h1
    change 0 ≤ thresholdMargin I b c at h2
    have h3 : (0 : ℤ) ≤ I 0 := Int.natCast_nonneg _
    have h4 : (0 : ℤ) ≤ I 1 := Int.natCast_nonneg _
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [thresholdMargin, thresholdValue, thresholdSign] at h1 h2 ⊢ <;> omega

/-- The threshold rankings satisfy Combination. -/
theorem thresholdRanking_combination : CombinationAxiom thresholdRanking := by
  refine fun I J a b => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · change 0 ≤ thresholdMargin (I + J) a b
    rw [thresholdMargin_add]
    exact add_nonneg h1 h2
  · rw [thresholdRanking_strict] at *
    rw [thresholdMargin_add]
    exact add_pos_of_pos_of_nonneg h1 h2

/-- The threshold rankings satisfy the Archimedean axiom. -/
theorem thresholdRanking_archimedean : ArchimedeanAxiom thresholdRanking := by
  intro I J a b h
  rw [thresholdRanking_strict] at h
  refine ⟨(thresholdMargin J a b).natAbs + 1, Nat.succ_pos _, ?_⟩
  rw [thresholdRanking_strict, thresholdMargin_add, thresholdMargin_nsmul]
  push_cast
  have h1 := neg_abs_le (thresholdMargin J a b)
  have h2 := abs_nonneg (thresholdMargin J a b)
  nlinarith

/-- **Diversity cannot be dropped** (Gilboa, p. 243). With four alternatives, rankings can satisfy
A1, A2 and A3 without being represented by any matrix, diversified or not. -/
theorem claim_19_1_diversity_needed :
    OrderAxiom thresholdRanking ∧ CombinationAxiom thresholdRanking ∧
      ArchimedeanAxiom thresholdRanking ∧ ¬ ∃ v, RepresentsRankings v thresholdRanking := by
  refine ⟨thresholdRanking_order, thresholdRanking_combination, thresholdRanking_archimedean, ?_⟩
  rintro ⟨v, hv⟩
  let D : ℕ → Database (Fin 2) := fun n => Finsupp.single 0 n + Finsupp.single 1 1
  have h0 : ∀ n, D n 0 = n := fun n => by simp [D]
  have h1 : ∀ n, D n 1 = 1 := fun n => by simp [D]
  have htot : ∀ a n, total (v a) (D n) = n * v a 0 + v a 1 := fun a n => by simp [D]
  have heq : ∀ a b (n : ℕ), thresholdMargin (D n) a b = 0 →
      n * v a 0 + v a 1 = n * v b 0 + v b 1 := by
    intro a b n h
    have h2 := (hv (D n) a b).mp h.ge
    have h3 := (hv (D n) b a).mp (by
      change 0 ≤ thresholdMargin (D n) b a
      rw [thresholdMargin_symm, h, neg_zero])
    rw [htot, htot] at h2 h3
    exact le_antisymm h3 h2
  have e01 := heq 0 1 1 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have e02 := heq 0 2 2 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have e03 := heq 0 3 3 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have e12 := heq 1 2 4 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have e13 := heq 1 3 5 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have e23 := heq 2 3 7 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have hs : StrictAt thresholdRanking (D 0) 0 1 := by
    rw [thresholdRanking_strict]
    simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign]
  rw [strictAt_iff hv, htot, htot] at hs
  push_cast at *
  linarith

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Empirical frequencies, kernel classification and maximum likelihood

Gilboa, section 19.2 (pp. 244-246), Examples A, C and D. Each technique ranks alternatives by a sum
over the cases, as in (27). Ranking by empirical frequency satisfies all four axioms for every set
of outcomes. Kernel classification does so exactly when the similarity to the new point is not
identically zero. Maximum likelihood satisfies A1 to A3 when all densities are positive; it need
not satisfy A4 (see `KernelEstimation` for the mean of a normal distribution), and without
positivity A2 and A3 can fail as well.
-/

namespace Gilboa.CaseBased

variable {A X Z : Type*}

/-- The matrix of **Example A** (Gilboa, p. 244): the indicator that the observation is the
alternative. -/
def frequencyMatrix [DecidableEq X] (a x : X) : ℝ := if x = a then 1 else 0

/-- The relative frequency of an outcome in a database. -/
noncomputable def relativeFrequency (I : Database X) (a : X) : ℝ :=
  (I a : ℝ) / I.sum fun _ n => (n : ℝ)

/-- The sum of the indicators over a database is the number of occurrences. -/
theorem total_frequencyMatrix [DecidableEq X] (I : Database X) (a : X) :
    total (frequencyMatrix a) I = I a := by
  rw [total, Finsupp.sum_eq_single a]
  · simp [frequencyMatrix]
  · intro x _ hx
    simp [frequencyMatrix, hx]
  · simp

/-- **Example A** (Gilboa, p. 244): ranking the outcomes by relative frequency is the special
case of (27) with the indicator matrix. -/
theorem claim_19_2_empirical_frequency [DecidableEq X] :
    RepresentsRankings frequencyMatrix
      fun (I : Database X) a b => relativeFrequency I b ≤ relativeFrequency I a := by
  intro I a b
  rw [total_frequencyMatrix, total_frequencyMatrix]
  rcases (show 0 ≤ I.sum fun _ n => (n : ℝ) from
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _).lt_or_eq with h | h
  · exact div_le_div_iff_of_pos_right h
  · have h0 : ∀ x, (I x : ℝ) = 0 := by
      intro x
      by_cases hx : x ∈ I.support
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _).mp h.symm x hx
      · simpa using hx
    simp [relativeFrequency, h0]

/-- The indicator matrix is diversified. -/
theorem frequencyMatrix_diversified [DecidableEq X] :
    Diversified (frequencyMatrix : X → X → ℝ) := by
  rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, _, h⟩
  have h1 := h a
  simp only [frequencyMatrix, hb.symm, hc.symm, hd.symm, ↓reduceIte, mul_zero, add_zero] at h1
  linarith

/-- Ranking by relative frequency satisfies A1 to A4, for every set of outcomes. -/
theorem claim_19_2_empirical_frequency_axioms (X : Type*) :
    let r : RankingFamily X X := fun I a b => relativeFrequency I b ≤ relativeFrequency I a
    OrderAxiom r ∧ CombinationAxiom r ∧ ArchimedeanAxiom r ∧ DiversityAxiom r := by
  classical
  exact (theorem_10 _).mpr
    ⟨frequencyMatrix, frequencyMatrix_diversified, claim_19_2_empirical_frequency⟩

/-- **Kernel classification**, Example C (Gilboa, p. 245): the index of a class for a new point is
the total similarity of the new point to the examples of that class. -/
def classIndex [DecidableEq A] (s : Z → Z → ℝ) (w : Z) (l : List (Z × A)) (a : A) : ℝ :=
  ((l.filter fun e => e.2 = a).map fun e => s w e.1).sum

/-- The matrix of Example C (Gilboa, p. 246). -/
def classMatrix [DecidableEq A] (s : Z → Z → ℝ) (w : Z) (a : A) (e : Z × A) : ℝ :=
  s w e.1 * if e.2 = a then 1 else 0

/-- **Example C** (Gilboa, p. 246): the class index is the sum of the matrix over the examples, so
that (27) becomes kernel classification. -/
theorem claim_19_2_kernel_classification [DecidableEq A] (s : Z → Z → ℝ) (w : Z)
    (l : List (Z × A)) (a : A) :
    classIndex s w l a = total (classMatrix s w a) (countVector l) := by
  rw [total_countVector]
  induction l with
  | nil => simp [classIndex]
  | cons e l ih =>
    rw [classIndex] at ih
    by_cases h : e.2 = a <;> simp [classIndex, classMatrix, h, ih]

/-- The chosen class is one that is ranked weakly above every other class. -/
theorem claim_19_2_classification_argmax [DecidableEq A] (s : Z → Z → ℝ) (w : Z)
    (l : List (Z × A)) (a : A) :
    (∀ b, classIndex s w l b ≤ classIndex s w l a) ↔
      ∀ b, matrixRanking (classMatrix s w) (countVector l) a b := by
  simp only [claim_19_2_kernel_classification]
  rfl

/-- **Example C and Diversity.** With at least two classes and a nonnegative similarity, the
matrix of kernel classification is diversified, so that A1 to A4 hold, exactly when the new point
has a positive similarity to some point. -/
theorem claim_19_2_classification_diversity [DecidableEq A] [Nontrivial A] {s : Z → Z → ℝ}
    (hs : ∀ w z, 0 ≤ s w z) (w : Z) :
    DiversityAxiom (matrixRanking (classMatrix (A := A) s w)) ↔ ∃ z, 0 < s w z := by
  rw [claim_19_1_diversity_iff (represents_matrixRanking _)]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    refine diversified_two h hab.symm fun e => ?_
    have h1 : s w e.1 = 0 := le_antisymm (hc _) (hs _ _)
    simp [classMatrix, h1]
  · rintro ⟨z, hz⟩ ⟨a, b, c, d, l, m, t, hb, hc, hd, _, h⟩
    have h1 := h (z, a)
    simp only [classMatrix, hb.symm, hc.symm, hd.symm, ↓reduceIte, mul_zero, add_zero,
      mul_one] at h1
    linarith

/-- The likelihood of a parameter given a database (Gilboa, p. 246). -/
noncomputable def likelihood (f : X → A → ℝ) (I : Database X) (a : A) : ℝ :=
  I.prod fun x n => f x a ^ n

/-- Maximum likelihood extended to a ranking of all parameters (Gilboa, p. 246). -/
def likelihoodRanking (f : X → A → ℝ) : RankingFamily A X :=
  fun I a b => likelihood f I b ≤ likelihood f I a

/-- The likelihood of a sample is the product of the densities of its elements. -/
theorem likelihood_countVector (f : X → A → ℝ) (l : List X) (a : A) :
    likelihood f (countVector l) a = (l.map fun x => f x a).prod := by
  classical
  induction l with
  | nil => simp [likelihood, countVector]
  | cons y l ih =>
    have h : countVector (y :: l) = Finsupp.single y 1 + countVector l := by simp [countVector]
    rw [h, likelihood, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), pow_one, List.map_cons, List.prod_cons, ← ih]
    rfl

/-- **Example D** (Gilboa, p. 246): with positive densities the likelihood ranking is the special
case of (27) with the logarithm of the density. Positivity is needed; see
`claim_19_2_likelihood_zero_density`. -/
theorem claim_19_2_maximum_likelihood {f : X → A → ℝ} (hf : ∀ x a, 0 < f x a) :
    RepresentsRankings (fun a x => Real.log (f x a)) (likelihoodRanking f) := by
  have hpos : ∀ I a, 0 < likelihood f I a := fun I a =>
    Finset.prod_pos fun x _ => pow_pos (hf x a) _
  have hlog : ∀ I a, Real.log (likelihood f I a) = total (fun x => Real.log (f x a)) I := by
    intro I a
    rw [likelihood, Finsupp.prod, Real.log_prod fun x _ => (pow_pos (hf x a) _).ne']
    exact Finset.sum_congr rfl fun x _ => Real.log_pow _ _
  intro I a b
  rw [← hlog, ← hlog, Real.log_le_log_iff (hpos I b) (hpos I a)]
  rfl

/-- With positive densities the likelihood ranking satisfies A1, A2 and A3. -/
theorem claim_19_2_likelihood_axioms {f : X → A → ℝ} (hf : ∀ x a, 0 < f x a) :
    OrderAxiom (likelihoodRanking f) ∧ CombinationAxiom (likelihoodRanking f) ∧
      ArchimedeanAxiom (likelihoodRanking f) :=
  ⟨claim_19_1_order (claim_19_2_maximum_likelihood hf),
    claim_19_1_combination (claim_19_2_maximum_likelihood hf),
    claim_19_1_archimedean (claim_19_2_maximum_likelihood hf)⟩

/-- A statistical model on `n` outcomes with `n` parameters: under parameter `a` the outcome `a` is
twice as likely as each other outcome. -/
noncomputable def peakedModel (n : ℕ) (x a : Fin n) : ℝ :=
  (if x = a then 2 else 1) / (n + 1)

/-- The peaked model consists of probability distributions with positive weights. -/
theorem peakedModel_distribution (n : ℕ) (a : Fin n) :
    (∀ x, 0 < peakedModel n x a) ∧ ∑ x, peakedModel n x a = 1 := by
  have h0 : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun x => div_pos (by split_ifs <;> norm_num) h0, ?_⟩
  have h1 : ∀ x : Fin n, peakedModel n x a = ((if x = a then 1 else 0) + 1) / (n + 1) := by
    intro x
    rw [peakedModel]
    split_ifs <;> norm_num
  simp only [h1, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [add_comm, div_self h0.ne']

/-- For the peaked model maximum likelihood satisfies all four axioms. -/
theorem claim_19_2_likelihood_diverse (n : ℕ) :
    OrderAxiom (likelihoodRanking (peakedModel n)) ∧
      CombinationAxiom (likelihoodRanking (peakedModel n)) ∧
      ArchimedeanAxiom (likelihoodRanking (peakedModel n)) ∧
      DiversityAxiom (likelihoodRanking (peakedModel n)) := by
  have hf : ∀ x a, 0 < peakedModel n x a := fun x a => (peakedModel_distribution n a).1 x
  refine (theorem_10 _).mpr ⟨_, ?_, claim_19_2_maximum_likelihood hf⟩
  rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, hsum, h⟩
  have h1 := h a
  have h0 : (0 : ℝ) < n + 1 := by positivity
  simp only [peakedModel, hb.symm, hc.symm, hd.symm, ↓reduceIte] at h1
  rw [← add_mul, ← add_mul, hsum, one_mul] at h1
  exact absurd h1 (not_le.mpr (Real.log_lt_log (by positivity)
    (div_lt_div_of_pos_right (by norm_num) h0)))

/-- A model with three outcomes and two parameters, in which each parameter excludes an outcome
that the other one allows. -/
noncomputable def excludingModel (x : Fin 3) (a : Bool) : ℝ :=
  if a then ![2 / 3, 1 / 3, 0] x else ![1 / 3, 0, 2 / 3] x

/-- The excluding model consists of probability distributions. -/
theorem excludingModel_distribution (a : Bool) :
    (∀ x, 0 ≤ excludingModel x a) ∧ ∑ x, excludingModel x a = 1 := by
  refine ⟨fun x => ?_, ?_⟩
  · cases a <;> fin_cases x <;> norm_num [excludingModel]
  · cases a <;> norm_num [excludingModel, Fin.sum_univ_three]

/-- **Example D fails when a density vanishes** (Gilboa, pp. 243 and 246). If one observation can
exclude a parameter, maximum likelihood violates the strict part of Combination and the
Archimedean axiom, so no matrix represents it through (27). -/
theorem claim_19_2_likelihood_zero_density :
    ¬ CombinationAxiom (likelihoodRanking excludingModel) ∧
      ¬ ArchimedeanAxiom (likelihoodRanking excludingModel) ∧
        ¬ ∃ v, RepresentsRankings v (likelihoodRanking excludingModel) := by
  have hval : ∀ (l : List (Fin 3)) (a : Bool),
      likelihood excludingModel (countVector l) a = (l.map fun x => excludingModel x a).prod :=
    fun l a => likelihood_countVector _ l a
  have hstrict : StrictAt (likelihoodRanking excludingModel) (countVector [0]) true false := by
    refine ⟨?_, ?_⟩
    · change likelihood _ _ _ ≤ likelihood _ _ _
      rw [hval, hval]
      norm_num [excludingModel]
    · change ¬ likelihood _ _ _ ≤ likelihood _ _ _
      rw [hval, hval]
      norm_num [excludingModel]
  have h2 : ¬ CombinationAxiom (likelihoodRanking excludingModel) := by
    intro h
    have h1 := (h (countVector [0]) (countVector [1, 2]) true false).2 hstrict (by
      change likelihood _ _ _ ≤ likelihood _ _ _
      rw [hval, hval]
      norm_num [excludingModel])
    refine h1.2 ?_
    change likelihood _ _ _ ≤ likelihood _ _ _
    rw [← claim_19_1_union, hval, hval]
    norm_num [excludingModel]
  refine ⟨h2, fun h => ?_, fun ⟨v, hv⟩ => h2 (claim_19_1_combination hv)⟩
  obtain ⟨l, _, hl⟩ := h (countVector [0]) (countVector [2]) true false hstrict
  refine hl.2 ?_
  have h3 : l • countVector [(0 : Fin 3)] = countVector (List.replicate l 0) := by
    simp [countVector]
  change likelihood _ _ _ ≤ likelihood _ _ _
  rw [h3, ← claim_19_1_union, hval, hval]
  have h5 : ((List.replicate l (0 : Fin 3) ++ [2]).map
      fun x => excludingModel x true).prod = 0 := by
    simp [excludingModel]
  rw [h5]
  refine List.prod_nonneg fun y hy => ?_
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  exact (excludingModel_distribution false).1 x

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Kernel estimation, and the mean of a normal distribution

Gilboa, section 19.2 (pp. 244-246), Example B and one case of Example D. Ranking real numbers by an
estimated kernel density is the special case (27) for every kernel, so A1, A2 and A3 hold. The text
says that all the axioms can be verified. Diversity can fail: it does for a kernel that ignores the
data. It holds for a kernel that is continuous in the data, integrates to one over the data as well
and has no row that is an affine combination of three others; the Gaussian kernel is of this kind.
Maximum likelihood for the mean of a normal distribution with known variance violates Diversity,
because the logarithm of the likelihood is a concave function of the mean.
-/

namespace Gilboa.CaseBased

/-- A **kernel** (Gilboa, pp. 244-245): a nonnegative function of the data point and the value that
is a density in the value. -/
structure IsKernel (k : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ z x, 0 ≤ k z x
  integrable : ∀ z, MeasureTheory.Integrable (k z)
  integral_one : ∀ z, ∫ x, k z x = 1

/-- The **kernel density estimate** (Gilboa, p. 245) from a sample. -/
noncomputable def kernelDensity (k : ℝ → ℝ → ℝ) (l : List ℝ) (x : ℝ) : ℝ :=
  1 / (l.length : ℝ) * (l.map fun z => k z x).sum

/-- The estimate from a nonempty sample is itself a density. -/
theorem claim_19_2_kernel_density {k : ℝ → ℝ → ℝ} (hk : IsKernel k) {l : List ℝ} (hl : l ≠ []) :
    (∀ x, 0 ≤ kernelDensity k l x) ∧ ∫ x, kernelDensity k l x = 1 := by
  have hint : ∀ m : List ℝ, MeasureTheory.Integrable (fun x => (m.map fun z => k z x).sum) ∧
      ∫ x, (m.map fun z => k z x).sum = m.length := by
    intro m
    induction m with
    | nil => simp
    | cons z m ih =>
      simp only [List.map_cons, List.sum_cons]
      refine ⟨(hk.integrable z).add ih.1, ?_⟩
      rw [MeasureTheory.integral_add (hk.integrable z) ih.1, hk.integral_one, ih.2,
        List.length_cons]
      push_cast
      ring
  refine ⟨fun x => mul_nonneg (by positivity) (List.sum_nonneg ?_), ?_⟩
  · intro y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact hk.nonneg z x
  · have h1 : (l.length : ℝ) ≠ 0 := by simpa using hl
    simp only [kernelDensity]
    rw [MeasureTheory.integral_const_mul, (hint l).2, one_div_mul_cancel h1]

/-- **Example B** (Gilboa, p. 245): ranking values by the estimated density is the special case
of (27) with the kernel as matrix. -/
theorem claim_19_2_kernel_estimation (k : ℝ → ℝ → ℝ) (l : List ℝ) (hl : l ≠ []) (x y : ℝ) :
    kernelDensity k l y ≤ kernelDensity k l x ↔
      matrixRanking (fun a z => k z a) (countVector l) x y := by
  have h1 : 0 < 1 / (l.length : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (List.length_pos_iff.mpr hl))
  rw [kernelDensity, kernelDensity, mul_le_mul_iff_right₀ h1]
  change _ ↔ total _ _ ≤ total _ _
  rw [total_countVector, total_countVector]

/-- Kernel estimation satisfies A1, A2 and A3 for every kernel. -/
theorem claim_19_2_kernel_axioms (k : ℝ → ℝ → ℝ) :
    OrderAxiom (matrixRanking fun a z => k z a) ∧
      CombinationAxiom (matrixRanking fun a z => k z a) ∧
        ArchimedeanAxiom (matrixRanking fun a z => k z a) :=
  ⟨claim_19_1_order (represents_matrixRanking _),
    claim_19_1_combination (represents_matrixRanking _),
    claim_19_1_archimedean (represents_matrixRanking _)⟩

/-- The normal density as a kernel that ignores the data point. -/
noncomputable def blindKernel (_ x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x

/-- The kernel that ignores the data is a kernel. -/
theorem blindKernel_isKernel : IsKernel blindKernel where
  nonneg := fun _ x => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x
  integrable := fun _ => ProbabilityTheory.integrable_gaussianPDFReal 0 1
  integral_one := fun _ => ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- **Correction to Example B** (Gilboa, p. 245). The text says that the rankings of kernel
estimation satisfy the axioms. Diversity fails for a kernel that ignores the data. -/
theorem claim_19_2_kernel_axioms_printed_false :
    ¬ ∀ k, IsKernel k → DiversityAxiom (matrixRanking fun a z => k z a) := by
  intro h
  have h1 := (claim_19_1_diversity_iff (represents_matrixRanking _)).mp (h _ blindKernel_isKernel)
  rcases le_total (ProbabilityTheory.gaussianPDFReal 0 1 0)
    (ProbabilityTheory.gaussianPDFReal 0 1 1) with h2 | h2
  · exact diversified_two h1 (a := (0 : ℝ)) (b := 1) (by norm_num) fun _ => h2
  · exact diversified_two h1 (a := (1 : ℝ)) (b := 0) (by norm_num) fun _ => h2

/-- **When kernel estimation is diverse.** Suppose that the kernel also integrates to one over the
data point, as a function of the distance does, is continuous in the data point, and that no row
is an affine combination of three others. Then all four axioms hold. -/
theorem claim_19_2_kernel_diversity {k : ℝ → ℝ → ℝ}
    (hcont : ∀ x, Continuous fun z => k z x)
    (hint : ∀ x, MeasureTheory.Integrable fun z => k z x) (hone : ∀ x, ∫ z, k z x = 1)
    (hind : ∀ a b c d : ℝ, b ≠ a → c ≠ a → d ≠ a → ∀ l m t : ℝ, l + m + t = 1 →
      ¬ ∀ z, k z a = l * k z b + m * k z c + t * k z d) :
    let r : RankingFamily ℝ ℝ := matrixRanking fun a z => k z a
    OrderAxiom r ∧ CombinationAxiom r ∧ ArchimedeanAxiom r ∧ DiversityAxiom r := by
  refine (theorem_10 _).mpr ⟨_, ?_, represents_matrixRanking _⟩
  rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, hsum, h⟩
  let g : ℝ → ℝ := fun z => l * k z b + m * k z c + t * k z d - k z a
  have hg0 : ∀ z, 0 ≤ g z := fun z => sub_nonneg.mpr (h z)
  have hi1 := (hint b).const_mul l
  have hi2 := (hint c).const_mul m
  have hi3 := (hint d).const_mul t
  have hgi : MeasureTheory.Integrable g := ((hi1.add hi2).add hi3).sub (hint a)
  have hgc : Continuous g := by
    have := hcont a
    have := hcont b
    have := hcont c
    have := hcont d
    fun_prop
  have hgz : ∫ z, g z = 0 := by
    have h1 : ∫ z, g z = l * (∫ z, k z b) + m * (∫ z, k z c) + t * (∫ z, k z d) -
        ∫ z, k z a := by
      have e1 : ∫ z, (l * k z b + m * k z c) = _ := MeasureTheory.integral_add hi1 hi2
      have e2 : ∫ z, (l * k z b + m * k z c + t * k z d) =
          (∫ z, (l * k z b + m * k z c)) + ∫ z, t * k z d :=
        MeasureTheory.integral_add (hi1.add hi2) hi3
      have e3 : ∫ z, g z = (∫ z, (l * k z b + m * k z c + t * k z d)) - ∫ z, k z a :=
        MeasureTheory.integral_sub ((hi1.add hi2).add hi3) (hint a)
      rw [e3, e2, e1, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    rw [h1, hone, hone, hone, hone]
    linarith
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg hg0 hgi).mp hgz
  have hzero : g = 0 := (Continuous.ae_eq_iff_eq MeasureTheory.volume hgc continuous_zero).mp hae
  refine hind a b c d hb hc hd l m t hsum fun z => ?_
  have h2 := congrFun hzero z
  simp only [g, Pi.zero_apply] at h2
  linarith

/-- The **Gaussian kernel** with a given variance. -/
noncomputable def gaussianKernel (s : NNReal) (z x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal z s x

/-- The Gaussian kernel is a kernel. -/
theorem gaussianKernel_isKernel {s : NNReal} (hs : s ≠ 0) : IsKernel (gaussianKernel s) where
  nonneg := fun z x => ProbabilityTheory.gaussianPDFReal_nonneg z s x
  integrable := fun z => ProbabilityTheory.integrable_gaussianPDFReal z s
  integral_one := fun z => ProbabilityTheory.integral_gaussianPDFReal_eq_one z hs

/-- The Gaussian kernel is symmetric in the data point and the value. -/
theorem gaussianKernel_symm (s : NNReal) (z x : ℝ) :
    gaussianKernel s z x = gaussianKernel s x z := by
  simp only [gaussianKernel, ProbabilityTheory.gaussianPDFReal]
  rw [show (x - z) ^ 2 = (z - x) ^ 2 by ring]

/-- An exponential function is not a combination of three exponential functions with other
rates. -/
theorem exp_not_combination {a b c d : ℝ} (hb : b ≠ a) (hc : c ≠ a) (hd : d ≠ a) (l m t : ℝ) :
    ¬ ∀ z : ℝ, Real.exp (a * z) =
      l * Real.exp (b * z) + m * Real.exp (c * z) + t * Real.exp (d * z) := by
  intro h
  let e : ℝ → (Multiplicative ℝ →* ℝ) := fun y =>
    { toFun := fun z => Real.exp (y * z.toAdd)
      map_one' := by simp
      map_mul' := fun z w => by simp [mul_add, Real.exp_add] }
  have he : ∀ y z : ℝ, e y (Multiplicative.ofAdd z) = Real.exp (y * z) := fun _ _ => rfl
  have hinj : Function.Injective e := by
    intro y w hyw
    have h1 := DFunLike.congr_fun hyw (Multiplicative.ofAdd 1)
    rw [he, he, mul_one, mul_one] at h1
    exact Real.exp_injective h1
  have hli := (linearIndependent_monoidHom (Multiplicative ℝ) ℝ).comp e hinj
  have hn := hli.notMem_span_image (s := {b, c, d}) (x := a) (by
    simp [hb.symm, hc.symm, hd.symm])
  refine hn ?_
  have h2 : (((fun f : Multiplicative ℝ →* ℝ => (f : Multiplicative ℝ → ℝ)) ∘ e) a) =
      l • (((fun f : Multiplicative ℝ →* ℝ => (f : Multiplicative ℝ → ℝ)) ∘ e) b) +
      m • (((fun f : Multiplicative ℝ →* ℝ => (f : Multiplicative ℝ → ℝ)) ∘ e) c) +
      t • (((fun f : Multiplicative ℝ →* ℝ => (f : Multiplicative ℝ → ℝ)) ∘ e) d) := by
    funext z
    exact h z.toAdd
  rw [h2]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, by simp, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, by simp, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, by simp, rfl⟩)

/-- The Gaussian kernel as a product of an exponential function of the data point and factors that
separate the data point from the value. -/
theorem gaussianKernel_factor (s : NNReal) (z x : ℝ) :
    gaussianKernel s z x = ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-z ^ 2 / (2 * s))) *
      (Real.exp (-x ^ 2 / (2 * s)) * Real.exp (x / s * z)) := by
  have h : Real.exp (-(x - z) ^ 2 / (2 * s)) = Real.exp (-z ^ 2 / (2 * s)) *
      (Real.exp (-x ^ 2 / (2 * s)) * Real.exp (x / s * z)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    by_cases hs : (s : ℝ) = 0
    · simp [hs]
    · field_simp
      ring
  rw [gaussianKernel, ProbabilityTheory.gaussianPDFReal, h]
  ring

/-- **Example B with a Gaussian kernel** (Gilboa, p. 245): all four axioms hold. -/
theorem claim_19_2_gaussian_kernel {s : NNReal} (hs : s ≠ 0) :
    let r : RankingFamily ℝ ℝ := matrixRanking fun a z => gaussianKernel s z a
    OrderAxiom r ∧ CombinationAxiom r ∧ ArchimedeanAxiom r ∧ DiversityAxiom r := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hk := gaussianKernel_isKernel hs
  have hsw : ∀ x, (fun z => gaussianKernel s z x) = gaussianKernel s x :=
    fun x => funext fun z => gaussianKernel_symm s z x
  refine claim_19_2_kernel_diversity (fun x => ?_) (fun x => ?_) (fun x => ?_) ?_
  · simp only [gaussianKernel_factor]
    fun_prop
  · rw [hsw]; exact hk.integrable x
  · rw [hsw]; exact hk.integral_one x
  · intro a b c d hb hc hd l m t _ h
    have hdiv : ∀ {y : ℝ}, y ≠ a → y / s ≠ a / s := fun hy h1 =>
      hy ((div_left_inj' hs'.ne').mp h1)
    refine exp_not_combination (hdiv hb) (hdiv hc) (hdiv hd)
      (l * Real.exp (-b ^ 2 / (2 * s)) / Real.exp (-a ^ 2 / (2 * s)))
      (m * Real.exp (-c ^ 2 / (2 * s)) / Real.exp (-a ^ 2 / (2 * s)))
      (t * Real.exp (-d ^ 2 / (2 * s)) / Real.exp (-a ^ 2 / (2 * s))) fun z => ?_
    have h1 := h z
    simp only [gaussianKernel_factor] at h1
    have h2 : 0 < (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-z ^ 2 / (2 * s)) := by positivity
    have h3 : Real.exp (-a ^ 2 / (2 * s)) * Real.exp (a / s * z) =
        l * (Real.exp (-b ^ 2 / (2 * s)) * Real.exp (b / s * z)) +
        m * (Real.exp (-c ^ 2 / (2 * s)) * Real.exp (c / s * z)) +
        t * (Real.exp (-d ^ 2 / (2 * s)) * Real.exp (d / s * z)) :=
      mul_left_cancel₀ h2.ne' (by linear_combination h1)
    have h4 := (Real.exp_pos (-a ^ 2 / (2 * s))).ne'
    refine mul_left_cancel₀ h4 (h3.trans ?_)
    generalize Real.exp (-a ^ 2 / (2 * s)) = u at h4 ⊢
    field_simp

/-- **Correction to Example D** (Gilboa, pp. 246-247). For the mean of a normal distribution with
known variance, maximum likelihood is represented by (27), and A1, A2 and A3 hold, but Diversity
fails: a mean between two others is never the strictly worst of the three. The text says that the
four techniques satisfy the axioms. -/
theorem claim_19_2_likelihood_axioms_printed_false {s : NNReal} (hs : s ≠ 0) :
    let f : ℝ → ℝ → ℝ := fun x a => ProbabilityTheory.gaussianPDFReal a s x
    RepresentsRankings (fun a x => Real.log (f x a)) (likelihoodRanking f) ∧
      ¬ DiversityAxiom (likelihoodRanking f) := by
  intro f
  have hf : ∀ x a, 0 < f x a := fun x a => ProbabilityTheory.gaussianPDFReal_pos a s x hs
  have hrep := claim_19_2_maximum_likelihood hf
  refine ⟨hrep, fun h => ?_⟩
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  obtain ⟨I, h1, h2, _⟩ := h.1 0 2 1 3 (by norm_num)
  rw [strictAt_iff hrep] at h1 h2
  have hlog : ∀ x a, Real.log (f x a) =
      Real.log (Real.sqrt (2 * Real.pi * s))⁻¹ + -(x - a) ^ 2 / (2 * s) := by
    intro x a
    have h3 : (Real.sqrt (2 * Real.pi * s))⁻¹ ≠ 0 := by positivity
    simp only [f, ProbabilityTheory.gaussianPDFReal]
    rw [Real.log_mul h3 (Real.exp_pos _).ne', Real.log_exp]
  have h4 := total_mono (s := fun x => Real.log (f x 0) + Real.log (f x 2))
    (t := fun x => 2 * Real.log (f x 1)) (fun x => by
      rw [hlog, hlog, hlog]
      have h5 : -(x - 0) ^ 2 / (2 * (s : ℝ)) + -(x - 2) ^ 2 / (2 * s) =
          2 * (-(x - 1) ^ 2 / (2 * s)) - 1 / s := by
        field_simp
        ring
      have h6 : 0 < 1 / (s : ℝ) := by positivity
      linarith) I
  rw [total_add_fun, total_const_mul] at h4
  linarith

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Classification from cases, and violations of Combination

Gilboa, sections 19.3 and 19.4 (pp. 247-250). For a prediction with two outcomes, from past cases
with the same two outcomes, Theorem 10 gives a sum over the cases. The text concludes that the
prediction compares the total similarity of the cases with one outcome to that of the cases with
the other. This needs more than the axioms: exchanging the two outcomes in all cases must reverse
the ranking. The module proves the conclusion with this added condition and shows that it fails
without it. It then gives examples for the two classes of violations of Combination: a reasoner who
learns the similarity function from the data, and one who looks for a trend.
-/

namespace Gilboa.CaseBased

variable {Z : Type*}

/-- Exchange the outcome of a case. -/
def swapOutcome (e : Z × Bool) : Z × Bool := (e.1, !e.2)

/-- Total similarity of the cases in a database that have a given outcome. -/
noncomputable def outcomeWeight (s : Z → ℝ) (y : Bool) (I : Database (Z × Bool)) : ℝ :=
  total (fun e => if e.2 = y then s e.1 else 0) I

/-- **The physician's prediction** (Gilboa, p. 248). The two alternatives are the two outcomes and a
case is a patient with an outcome. If the rankings satisfy A1 to A4, exchanging the outcomes of all
cases reverses the ranking, and a single case never speaks against its own outcome, then there is a
similarity function such that an outcome is at least as likely as the other one exactly when the
past cases with this outcome have at least the total similarity of the cases with the other. -/
theorem claim_19_3_physician {r : RankingFamily Bool (Z × Bool)} (h1 : OrderAxiom r)
    (h2 : CombinationAxiom r) (h3 : ArchimedeanAxiom r) (h4 : DiversityAxiom r)
    (hswap : ∀ I a b, r I a b ↔ r (I.mapDomain swapOutcome) (!a) (!b))
    (hown : ∀ z, r (Finsupp.single (z, true) 1) true false) :
    ∃ s : Z → ℝ, (∀ z, 0 ≤ s z) ∧
      ∀ I a b, r I a b ↔ outcomeWeight s b I ≤ outcomeWeight s a I := by
  have hl := listDiversity_of_diversity h1 h4
  obtain ⟨E, hE⟩ := hl [true, false] (by simp) (by simp)
  obtain ⟨F, hF⟩ := hl [false, true] (by simp) (by simp)
  have hE' : StrictAt r E true false := by simpa using hE
  have hF' : StrictAt r F false true := by simpa using hF
  obtain ⟨t, ht⟩ := pair_exists h1 h2 h3 hE' hF'
  have hmap : ∀ I : Database (Z × Bool),
      total t (I.mapDomain swapOutcome) = total (fun e => t (swapOutcome e)) I := fun I =>
    Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)
  have ht' : RepresentsPair (fun e => t (swapOutcome e)) r false true := by
    intro I
    rw [← hmap, hswap I false true, hswap I true false]
    exact ht _
  obtain ⟨l, hl0, hlt⟩ := pair_unique (pair_neg ht') ht hE' hF'
  have hinv : ∀ e : Z × Bool, swapOutcome (swapOutcome e) = e := fun e => by simp [swapOutcome]
  have hl1 : l = 1 := by
    have hne : ∃ e, t e ≠ 0 := by
      by_contra hc
      push Not at hc
      have h5 := (pair_strict ht E).mp hE'
      simp [total, hc] at h5
    obtain ⟨e, he⟩ := hne
    have h5 := hlt e
    have h6 := hlt (swapOutcome e)
    rw [hinv] at h6
    have h7 : (l * l - 1) * t e = 0 := by
      rw [h6] at h5
      linarith
    have h8 := (mul_eq_zero.mp h7).resolve_right he
    nlinarith
  have hanti : ∀ z, t (z, false) = -t (z, true) := by
    intro z
    have h5 := hlt (z, false)
    rw [hl1] at h5
    simpa [swapOutcome] using h5
  have hdiff : ∀ I, outcomeWeight (fun z => t (z, true)) true I -
      outcomeWeight (fun z => t (z, true)) false I = total t I := by
    intro I
    rw [outcomeWeight, outcomeWeight, ← total_sub_fun]
    congr 1
    funext e
    obtain ⟨z, y⟩ := e
    cases y <;> simp [hanti]
  refine ⟨fun z => t (z, true), fun z => ?_, fun I a b => ?_⟩
  · simpa using (ht _).1.mp (hown z)
  · have hrefl : ∀ c, r I c c := Kreps.ChoicePreferenceUtility.complete_refl (h1 I).1
    have h5 := hdiff I
    cases a <;> cases b
    · simpa using hrefl false
    · rw [(ht I).2]
      constructor <;> intro h <;> linarith
    · rw [(ht I).1]
      constructor <;> intro h <;> linarith
    · simpa using hrefl true

/-- The conditions of `claim_19_3_physician` hold for the rankings by the number of cases with each
outcome. -/
theorem claim_19_3_physician_instance :
    ∃ r : RankingFamily Bool (Unit × Bool), OrderAxiom r ∧ CombinationAxiom r ∧
      ArchimedeanAxiom r ∧ DiversityAxiom r ∧
      (∀ I a b, r I a b ↔ r (I.mapDomain swapOutcome) (!a) (!b)) ∧
        ∀ z, r (Finsupp.single (z, true) 1) true false := by
  let v : Bool → Unit × Bool → ℝ := fun a e => if e.2 = a then 1 else 0
  have hd : Diversified v := by
    rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, _, h⟩
    have h1 := h ((), a)
    simp only [v, hb.symm, hc.symm, hd.symm, ↓reduceIte, mul_zero, add_zero] at h1
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := (theorem_10 (matrixRanking v)).mpr
    ⟨v, hd, represents_matrixRanking v⟩
  have hmap : ∀ (I : Database (Unit × Bool)) a,
      total (v (!a)) (I.mapDomain swapOutcome) = total (v a) I := by
    intro I a
    rw [total, Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [v, swapOutcome]
  refine ⟨matrixRanking v, h1, h2, h3, h4, fun I a b => ?_, fun z => ?_⟩
  · change _ ↔ total _ _ ≤ total _ _
    rw [hmap, hmap]
    rfl
  · change total _ _ ≤ total _ _
    simp [v]

/-- **The axioms alone do not give a similarity function** (Gilboa, p. 248). When a case with a bad
outcome counts twice as much as a case with a good one, A1 to A4 hold, but no function of the
patient alone gives the ranking by total similarity. -/
theorem claim_19_3_physician_needs_symmetry :
    ∃ r : RankingFamily Bool (Unit × Bool), OrderAxiom r ∧ CombinationAxiom r ∧
      ArchimedeanAxiom r ∧ DiversityAxiom r ∧
        ¬ ∃ s : Unit → ℝ, ∀ I a b, r I a b ↔ outcomeWeight s b I ≤ outcomeWeight s a I := by
  let v : Bool → Unit × Bool → ℝ := fun a e => if e.2 = a then (if a then 1 else 2) else 0
  have hd : Diversified v := by
    rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, _, h⟩
    have h1 := h ((), a)
    simp only [v, hb.symm, hc.symm, hd.symm, ↓reduceIte, mul_zero, add_zero] at h1
    cases a <;> norm_num at h1
  obtain ⟨h1, h2, h3, h4⟩ := (theorem_10 (matrixRanking v)).mpr
    ⟨v, hd, represents_matrixRanking v⟩
  refine ⟨matrixRanking v, h1, h2, h3, h4, ?_⟩
  rintro ⟨s, hs⟩
  have h5 := (hs (Finsupp.single ((), true) 1 + Finsupp.single ((), false) 1) true false).mpr
    (by simp [outcomeWeight])
  change total _ _ ≤ total _ _ at h5
  norm_num [v] at h5

/-- The co-movement of the two coordinates in a database of points: the sample covariance times
the square of the number of points. -/
noncomputable def trendIndex (I : Database (ℝ × ℝ)) : ℝ :=
  total (fun _ => 1) I * total (fun e => e.1 * e.2) I -
    total (fun e => e.1) I * total (fun e => e.2) I

/-- The rankings of a reasoner who looks for a trend: a rising trend (`true`) is at least as likely
as a falling one when the co-movement is not negative, and conversely. -/
def trendRanking : RankingFamily Bool (ℝ × ℝ) :=
  fun I a b =>
    (if b then trendIndex I else -trendIndex I) ≤ if a then trendIndex I else -trendIndex I

/-- **Trends violate Combination** (Gilboa, p. 249). Every single observation leaves the two trends
equally likely, but two observations together can show a rising trend. The rankings satisfy A1 and
violate Combination. -/
theorem claim_19_4_trend :
    OrderAxiom trendRanking ∧
      (∀ (e : ℝ × ℝ) (n : ℕ) (a b : Bool), trendRanking (Finsupp.single e n) a b) ∧
      StrictAt trendRanking (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1) true false ∧
        ¬ CombinationAxiom trendRanking := by
  have hsingle : ∀ (e : ℝ × ℝ) (n : ℕ), trendIndex (Finsupp.single e n) = 0 := by
    intro e n
    simp only [trendIndex, total_single]
    ring
  have hone : ∀ (e : ℝ × ℝ) (n : ℕ) (a b : Bool), trendRanking (Finsupp.single e n) a b := by
    intro e n a b
    simp [trendRanking, hsingle]
  have htwo : trendIndex (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1) = 1 := by
    simp only [trendIndex, total_add, total_single]
    norm_num
  have hstrict : StrictAt trendRanking (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1)
      true false := by
    constructor
    · simp only [trendRanking, htwo]; norm_num
    · simp only [trendRanking, htwo]; norm_num
  exact ⟨fun I => ⟨fun a b => le_total _ _, fun a b c h h' => h'.trans h⟩, hone, hstrict,
    fun h => hstrict.2 ((h _ _ false true).1 (hone _ _ _ _) (hone _ _ _ _))⟩

/-- A case with two binary features and a binary outcome. -/
abbrev FeatureCase := Bool × Bool × Bool

/-- One of the two features of a case. -/
def caseFeature (j : Bool) (e : FeatureCase) : Bool := if j then e.1 else e.2.1

/-- How often a feature agrees with the outcome in a database. -/
noncomputable def featureFit (j : Bool) (I : Database FeatureCase) : ℝ :=
  total (fun e => if caseFeature j e = e.2.2 then 1 else 0) I

/-- The number of cases with an outcome among those that share a feature with a new case that has
both features. -/
noncomputable def featureVotes (j y : Bool) (I : Database FeatureCase) : ℝ :=
  total (fun e => if caseFeature j e = true ∧ e.2.2 = y then 1 else 0) I

/-- The feature that a reasoner learns from a database: the first one, unless the second one fits
strictly better. -/
noncomputable def learnedFeature (I : Database FeatureCase) : Bool :=
  open Classical in if featureFit false I ≤ featureFit true I then true else false

/-- The rankings of the two outcomes by a similarity function that is itself learned from the
database (second-order induction). -/
def learnedRanking : RankingFamily Bool FeatureCase :=
  fun I a b => featureVotes (learnedFeature I) b I ≤ featureVotes (learnedFeature I) a I

/-- With a fixed feature the rankings satisfy Combination. -/
theorem claim_19_4_fixed_similarity (j : Bool) :
    CombinationAxiom fun I a b => featureVotes j b I ≤ featureVotes j a I :=
  claim_19_1_combination (v := fun y e => if caseFeature j e = true ∧ e.2.2 = y then 1 else 0)
    fun _ _ _ => Iff.rfl

/-- The first database of the example. -/
noncomputable def learnedFirst : Database FeatureCase :=
  Finsupp.single (true, false, true) 1 + Finsupp.single (false, true, false) 3

/-- The second database of the example. -/
noncomputable def learnedSecond : Database FeatureCase :=
  Finsupp.single (true, false, false) 2 + Finsupp.single (false, true, true) 1

/-- The features learned in the example: the first one from the first database and from the union,
the second one from the second database. -/
theorem learnedFeature_values : learnedFeature learnedFirst = true ∧
    learnedFeature learnedSecond = false ∧
      learnedFeature (learnedFirst + learnedSecond) = true := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [learnedFeature, featureFit, learnedFirst, learnedSecond, caseFeature]

/-- **Learning the similarity function violates Combination** (Gilboa, p. 249). Each of the two
databases makes the outcome `true` strictly more likely, but their union makes it strictly less
likely, because the union is read with the feature learned from the first database. -/
theorem claim_19_4_learned_similarity :
    OrderAxiom learnedRanking ∧ StrictAt learnedRanking learnedFirst true false ∧
      StrictAt learnedRanking learnedSecond true false ∧
        StrictAt learnedRanking (learnedFirst + learnedSecond) false true ∧
          ¬ CombinationAxiom learnedRanking := by
  obtain ⟨h1, h2, h3⟩ := learnedFeature_values
  have s1 : StrictAt learnedRanking learnedFirst true false := by
    constructor <;> simp only [learnedRanking, h1] <;>
      norm_num [featureVotes, learnedFirst, caseFeature]
  have s2 : StrictAt learnedRanking learnedSecond true false := by
    constructor <;> simp only [learnedRanking, h2] <;>
      norm_num [featureVotes, learnedSecond, caseFeature]
  have s3 : StrictAt learnedRanking (learnedFirst + learnedSecond) false true := by
    constructor <;> simp only [learnedRanking, h3] <;>
      norm_num [featureVotes, learnedFirst, learnedSecond, caseFeature]
  exact ⟨fun I => ⟨fun a b => le_total _ _, fun a b c h h' => h'.trans h⟩, s1, s2, s3,
    fun h => s3.2 ((h _ _ _ _).1 s1.1 s2.1)⟩

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Weights from betweenness

The core of the proof of Theorem 11 (Gilboa, p. 255). Let a function from a commutative semigroup to
a real vector space send every sum to a point strictly between the images of the two terms (or to
their common image). If the images do not all lie on one line, there are additive positive weights
such that the image of a sum is the weighted average of the images, and the weights are unique up to
a positive factor.

The ratio of the weights of two elements is read off from the position of the image of their sum.
For three elements whose images are not on one line, computing the image of the total sum in three
ways gives both the product rule for the ratios and their additivity. No continuity, no
approximation and no finiteness is used.
-/

namespace Gilboa.CaseBased

variable {M E : Type*} [AddCommSemigroup M] [AddCommGroup E] [Module ℝ E]

/-- The image of every sum lies strictly between the images of its terms. -/
def BetweenMap (p : M → E) : Prop :=
  ∀ x y, ∃ l : ℝ, 0 < l ∧ l < 1 ∧ p (x + y) = l • p x + (1 - l) • p y

/-- `c` is a ratio of the weight of `x` to the weight of `y`. -/
def RatioOf (p : M → E) (x y : M) (c : ℝ) : Prop :=
  0 < c ∧ (c + 1) • p (x + y) = c • p x + p y

/-- The images of three elements are not on one line. -/
def OffLine (p : M → E) (x y z : M) : Prop :=
  ∀ s t : ℝ, s • (p x - p z) + t • (p y - p z) = 0 → s = 0 ∧ t = 0

/-- Weights that turn sums into weighted averages. -/
structure IsWeight (p : M → E) (w : M → ℝ) : Prop where
  pos : ∀ x, 0 < w x
  add : ∀ x y, w (x + y) = w x + w y
  avg : ∀ x y, w (x + y) • p (x + y) = w x • p x + w y • p y

/-- Every pair has a ratio. -/
theorem ratio_exists {p : M → E} (hp : BetweenMap p) (x y : M) : ∃ c, RatioOf p x y c := by
  obtain ⟨l, h0, h1, h⟩ := hp x y
  have h2 : 0 < 1 - l := by linarith
  refine ⟨l / (1 - l), div_pos h0 h2, ?_⟩
  have h3 : l / (1 - l) + 1 = (1 - l)⁻¹ := by field_simp; ring
  rw [h3, h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h2.ne', one_smul, div_eq_inv_mul]

/-- The ratio is unique when the images differ. -/
theorem ratio_unique {p : M → E} {x y : M} (hxy : p x ≠ p y) {c d : ℝ} (hc : RatioOf p x y c)
    (hd : RatioOf p x y d) : c = d := by
  have h : (c - d) • (p x - p y) = 0 := by
    linear_combination (norm := module) (c + 1) • hd.2 - (d + 1) • hc.2
  rcases smul_eq_zero.mp h with h | h
  · linarith
  · exact absurd (sub_eq_zero.mp h) hxy

/-- Exchanging the elements inverts the ratio. -/
theorem ratio_symm {p : M → E} {x y : M} {c : ℝ} (hc : RatioOf p x y c) :
    RatioOf p y x c⁻¹ := by
  refine ⟨inv_pos.mpr hc.1, ?_⟩
  have h0 := hc.1.ne'
  have h := congrArg (fun v => c⁻¹ • v) hc.2
  simp only [smul_smul, smul_add, inv_mul_cancel₀ h0, one_smul] at h
  rw [add_comm y x, add_comm (c⁻¹ • p y), ← h]
  congr 1
  field_simp
  ring

omit [AddCommSemigroup M] in
/-- Points that are not on one line are distinct. -/
theorem OffLine.ne {p : M → E} {x y z : M} (h : OffLine p x y z) :
    p x ≠ p y ∧ p x ≠ p z ∧ p y ≠ p z := by
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · have := (h 1 (-1) (by rw [h1]; module)).1
    norm_num at this
  · have := (h 1 0 (by rw [h1]; module)).1
    norm_num at this
  · have := (h 0 1 (by rw [h1]; module)).2
    norm_num at this

omit [AddCommSemigroup M] in
/-- Not being on one line does not depend on the order: exchange of the last two. -/
theorem OffLine.swap {p : M → E} {x y z : M} (h : OffLine p x y z) : OffLine p x z y := by
  intro s t hst
  have h1 := h s (-s - t) (by linear_combination (norm := module) hst)
  exact ⟨h1.1, by linarith [h1.1, h1.2]⟩

omit [AddCommSemigroup M] in
/-- Not being on one line does not depend on the order: exchange of the first two. -/
theorem OffLine.comm {p : M → E} {x y z : M} (h : OffLine p x y z) : OffLine p y x z := by
  intro s t hst
  have h1 := h t s (by rw [add_comm]; exact hst)
  exact ⟨h1.2, h1.1⟩

omit [AddCommSemigroup M] in
/-- Outside a line: if the images do not all lie on one line, then for two elements with different
images there is a third whose image is off the line through them. -/
theorem offLine_exists {p : M → E} (hp : ¬ Collinear ℝ (Set.range p)) {x y : M}
    (hxy : p x ≠ p y) : ∃ z, OffLine p x y z := by
  by_contra hc
  refine hp ?_
  rw [collinear_iff_of_mem (Set.mem_range_self x)]
  refine ⟨p y - p x, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 : ¬ OffLine p x y z := fun h => hc ⟨z, h⟩
  simp only [OffLine, not_forall] at h1
  obtain ⟨s, t, hst, hne⟩ := h1
  have h2 : s + t ≠ 0 := by
    intro h
    have h3 : s • (p x - p y) = 0 := by
      have ht : t = -s := by linarith
      rw [ht] at hst
      linear_combination (norm := module) hst
    rcases smul_eq_zero.mp h3 with h4 | h4
    · exact hne ⟨h4, by linarith⟩
    · exact hxy (sub_eq_zero.mp h4)
  refine ⟨t / (s + t), ?_⟩
  have h3 : (s + t) • (p z - p x - (t / (s + t)) • (p y - p x)) = 0 := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ h2]
    linear_combination (norm := module) -hst
  have h4 := (smul_eq_zero.mp h3).resolve_left h2
  rw [vadd_eq_add]
  linear_combination (norm := module) h4

/-- **Product and sum rules.** For three elements whose images are not on one line, the ratios
multiply, and the ratio of a sum is the sum of the ratios. -/
theorem ratio_rules {p : M → E} (hp : BetweenMap p) {x y z : M} (h : OffLine p x y z)
    {c d e f : ℝ} (hc : RatioOf p x y c) (hd : RatioOf p y z d) (he : RatioOf p x z e)
    (hf : RatioOf p (x + y) z f) : e = c * d ∧ f = e + d := by
  obtain ⟨g, hg⟩ := ratio_exists hp x (y + z)
  obtain ⟨k, hk⟩ := ratio_exists hp (x + z) y
  have hg2 := hg.2
  have hk2 := hk.2
  rw [← add_assoc] at hg2
  rw [show x + z + y = x + y + z by rw [add_assoc, add_comm z y, ← add_assoc]] at hk2
  have hc0 := hc.1
  have hd0 := hd.1
  have he0 := he.1
  have hf0 := hf.1
  have hg0 := hg.1
  have hk0 := hk.1
  -- the image of the total sum, computed in three ways
  have h1 : ((f + 1) * (c + 1)) • (p (x + y + z) - p z) =
      (f * c) • (p x - p z) + f • (p y - p z) := by
    linear_combination (norm := module) (c + 1) • hf.2 + f • hc.2
  have h2 : ((g + 1) * (d + 1)) • (p (x + y + z) - p z) =
      ((d + 1) * g) • (p x - p z) + d • (p y - p z) := by
    linear_combination (norm := module) (d + 1) • hg2 + hd.2
  have h3 : ((k + 1) * (e + 1)) • (p (x + y + z) - p z) =
      (k * e) • (p x - p z) + (e + 1) • (p y - p z) := by
    linear_combination (norm := module) (e + 1) • hk2 + k • he.2
  have hF : (0 : ℝ) < (f + 1) * (c + 1) := by positivity
  set a := f * c / ((f + 1) * (c + 1)) with ha
  set b := f / ((f + 1) * (c + 1)) with hb
  have ha' : (f + 1) * (c + 1) * a = f * c := by rw [ha]; field_simp
  have hb' : (f + 1) * (c + 1) * b = f := by rw [hb]; field_simp
  have hq : p (x + y + z) - p z = a • (p x - p z) + b • (p y - p z) := by
    have h4 : ((f + 1) * (c + 1)) •
        (p (x + y + z) - p z - (a • (p x - p z) + b • (p y - p z))) = 0 := by
      rw [smul_sub, h1, smul_add, smul_smul, smul_smul, ha', hb', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_left hF.ne')
  rw [hq] at h2 h3
  have h5 := h ((g + 1) * (d + 1) * a - (d + 1) * g) ((g + 1) * (d + 1) * b - d)
    (by linear_combination (norm := module) h2)
  have h6 := h ((k + 1) * (e + 1) * a - k * e) ((k + 1) * (e + 1) * b - (e + 1))
    (by linear_combination (norm := module) h3)
  obtain ⟨h51, h52⟩ := h5
  obtain ⟨h61, h62⟩ := h6
  -- the remaining weight
  have r1 : (f + 1) * (1 - a - b) = 1 := by
    have : (c + 1) * ((f + 1) * (1 - a - b) - 1) = 0 := by linear_combination -ha' - hb'
    linarith [(mul_eq_zero.mp this).resolve_left (by positivity)]
  have hpos : 0 < 1 - a - b := by
    by_contra hc
    push Not at hc
    nlinarith
  have r2 : (g + 1) * (d + 1) * (1 - a - b) = 1 := by linear_combination -h51 - h52
  have r3 : (k + 1) * (e + 1) * (1 - a - b) = k := by linear_combination -h61 - h62
  have hbd : b = d * (1 - a - b) := by
    have : (g + 1) * (d + 1) * (b - d * (1 - a - b)) = 0 := by linear_combination h52 - d * r2
    linarith [(mul_eq_zero.mp this).resolve_left (by positivity)]
  have hae : a = e * (1 - a - b) := by
    have : (k + 1) * (e + 1) * (a - e * (1 - a - b)) = 0 := by linear_combination h61 - e * r3
    linarith [(mul_eq_zero.mp this).resolve_left (by positivity)]
  have hac : a = c * b := by
    have : (f + 1) * (c + 1) * (a - c * b) = 0 := by linear_combination ha' - c * hb'
    linarith [(mul_eq_zero.mp this).resolve_left (by positivity)]
  constructor
  · refine mul_right_cancel₀ hpos.ne' ?_
    linear_combination -hae + hac + c * hbd
  · refine mul_right_cancel₀ hpos.ne' ?_
    linear_combination r1 + hae + hbd

/-- The product rule for any three elements with distinct images. -/
theorem ratio_mul {p : M → E} (hp : BetweenMap p) (hn : ¬ Collinear ℝ (Set.range p)) {x y z : M}
    (hxy : p x ≠ p y) (hyz : p y ≠ p z) (hxz : p x ≠ p z) {c d e : ℝ}
    (hc : RatioOf p x y c) (hd : RatioOf p y z d) (he : RatioOf p x z e) : e = c * d := by
  obtain ⟨u, hu⟩ := offLine_exists hn hxz
  by_cases h : OffLine p x y z
  · obtain ⟨f, hf⟩ := ratio_exists hp (x + y) z
    exact (ratio_rules hp h hc hd he hf).1
  -- all three are on one line; use a fourth element off it
  have hmid : ∃ m : ℝ, p y = p x + m • (p z - p x) := by
    by_contra hcon
    refine h fun s t hst => ?_
    by_cases ht : t = 0
    · subst ht
      have h1 : s • (p x - p z) = 0 := by linear_combination (norm := module) hst
      exact ⟨(smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hxz), rfl⟩
    · refine absurd ⟨(s + t) / t, ?_⟩ hcon
      have h1 : t • (p y - p x - ((s + t) / t) • (p z - p x)) = 0 := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ ht]
        linear_combination (norm := module) hst
      have h2 := (smul_eq_zero.mp h1).resolve_left ht
      linear_combination (norm := module) h2
  obtain ⟨m, hm⟩ := hmid
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hxy (by rw [hm]; module)
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact hyz (by rw [hm]; module)
  have hxu : OffLine p x y u := by
    intro s t hst
    rw [hm] at hst
    have h1 := hu (s + t * (1 - m)) (t * m) (by linear_combination (norm := module) hst)
    have ht : t = 0 := (mul_eq_zero.mp h1.2).resolve_right hm0
    exact ⟨by rw [ht] at h1; linarith [h1.1], ht⟩
  have hyu : OffLine p y z u := by
    intro s t hst
    rw [hm] at hst
    have h1 := hu (s * (1 - m)) (s * m + t) (by linear_combination (norm := module) hst)
    have hs : s = 0 := (mul_eq_zero.mp h1.1).resolve_right (sub_ne_zero.mpr (Ne.symm hm1))
    exact ⟨hs, by rw [hs] at h1; linarith [h1.2]⟩
  obtain ⟨a, ha⟩ := ratio_exists hp x u
  obtain ⟨b, hb⟩ := ratio_exists hp y u
  obtain ⟨g, hg⟩ := ratio_exists hp z u
  obtain ⟨f, hf⟩ := ratio_exists hp (x + y) u
  obtain ⟨f', hf'⟩ := ratio_exists hp (y + z) u
  obtain ⟨f'', hf''⟩ := ratio_exists hp (x + z) u
  have r1 := (ratio_rules hp hxu hc hb ha hf).1
  have r2 := (ratio_rules hp hyu hd hg hb hf').1
  have r3 := (ratio_rules hp hu he hg ha hf'').1
  refine mul_right_cancel₀ hg.1.ne' ?_
  rw [← r3, r1, r2]
  ring

/-- Positive numbers whose quotients are the ratios. -/
theorem weight_exists {p : M → E} (hp : BetweenMap p) (hn : ¬ Collinear ℝ (Set.range p)) :
    ∃ w : M → ℝ, (∀ x, 0 < w x) ∧ ∀ x y, p x ≠ p y → RatioOf p x y (w x / w y) := by
  classical
  choose q hq using ratio_exists hp
  have hne : ∃ o a, p o ≠ p a := by
    by_contra hc
    push Not at hc
    refine hn ?_
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hM : Nonempty M
    · obtain ⟨m⟩ := hM
      refine ⟨p m, 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact ⟨0, by simp [hc x m]⟩
    · refine ⟨0, 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact absurd ⟨x⟩ hM
  obtain ⟨o, a, hoa⟩ := hne
  have hmul : ∀ x y z, p x ≠ p y → p y ≠ p z → p x ≠ p z → q x z = q x y * q y z :=
    fun x y z h1 h2 h3 => ratio_mul hp hn h1 h2 h3 (hq _ _) (hq _ _) (hq _ _)
  have hinv : ∀ x y, p x ≠ p y → q y x = (q x y)⁻¹ := fun x y h =>
    ratio_unique h.symm (hq _ _) (ratio_symm (hq x y))
  -- the product along a path that returns to the image of the start
  have hpath : ∀ x b d, p x = p o → p b ≠ p o → p d ≠ p o → p b ≠ p d →
      q x b * q b o = q x d * q d o := by
    intro x b d hx hb hd hbd
    rw [hmul x d b (by rw [hx]; exact hd.symm) hbd.symm (by rw [hx]; exact hb.symm),
      hmul d b o hbd.symm hb hd]
    ring
  have hpath' : ∀ x b d, p x = p o → p b ≠ p o → p d ≠ p o →
      q x b * q b o = q x d * q d o := by
    intro x b d hx hb hd
    by_cases hbd : p b = p d
    · obtain ⟨t, ht⟩ := offLine_exists hn hb
      have h1 := ht.ne
      rw [hpath x b t hx hb h1.2.2.symm h1.2.1,
        hpath x t d hx h1.2.2.symm hd (by rw [← hbd]; exact h1.2.1.symm)]
    · exact hpath x b d hx hb hd hbd
  let w : M → ℝ := fun x => if p x = p o then q x a * q a o else q x o
  have hw0 : ∀ x, 0 < w x := by
    intro x
    simp only [w]
    split_ifs
    · exact mul_pos (hq _ _).1 (hq _ _).1
    · exact (hq _ _).1
  have hstart : ∀ x y, p x = p o → p y ≠ p o → q x y = w x / w y := by
    intro x y hx hy
    simp only [w, hx, hy, ↓reduceIte]
    rw [hpath' x a y hx hoa.symm hy, mul_div_cancel_right₀ _ (hq _ _).1.ne']
  refine ⟨w, hw0, fun x y hxy => ?_⟩
  suffices h : q x y = w x / w y by rw [← h]; exact hq x y
  by_cases hx : p x = p o
  · exact hstart x y hx (fun hy => hxy (hx.trans hy.symm))
  · by_cases hy : p y = p o
    · rw [hinv y x hxy.symm, hstart y x hy hx, inv_div]
    · simp only [w, hx, hy, ↓reduceIte]
      rw [hmul x y o hxy hy hx, mul_div_cancel_right₀ _ (hq _ _).1.ne']

/-- **Weights exist.** A map that sends sums strictly between the images of the terms, and whose
images are not all on one line, is a weighted average with additive positive weights. -/
theorem isWeight_exists {p : M → E} (hp : BetweenMap p) (hn : ¬ Collinear ℝ (Set.range p)) :
    ∃ w, IsWeight p w := by
  obtain ⟨w, hw0, hw⟩ := weight_exists hp hn
  have hsame : ∀ x y, p x = p y → p (x + y) = p x := by
    intro x y h
    obtain ⟨l, _, _, hl⟩ := hp x y
    rw [hl, ← h]
    module
  have hadd1 : ∀ x y, p x ≠ p y → w (x + y) = w x + w y := by
    intro x y hxy
    obtain ⟨z, hz⟩ := offLine_exists hn hxy
    have h1 := hz.ne
    obtain ⟨l, hl0, hl1, hl⟩ := hp x y
    have h2 : p (x + y) ≠ p z := by
      intro h
      have h3 := hz l (1 - l) (by rw [← h, hl]; module)
      linarith [h3.1]
    have h4 := (ratio_rules hp hz (hw x y hxy) (hw y z h1.2.2) (hw x z h1.2.1)
      (hw (x + y) z h2)).2
    have h5 := (hw0 z).ne'
    field_simp at h4
    linarith
  have hadd : ∀ x y, w (x + y) = w x + w y := by
    intro x y
    by_cases hxy : p x = p y
    · obtain ⟨z, hz⟩ : ∃ z, p x ≠ p z := by
        by_contra hc
        push Not at hc
        refine hn ?_
        rw [collinear_iff_of_mem (Set.mem_range_self x)]
        refine ⟨0, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ⟨0, by simp [hc z]⟩
      obtain ⟨l, hl0, hl1, hl⟩ := hp y z
      have h1 : p x ≠ p (y + z) := by
        intro h
        have h2 : (1 - l) • (p x - p z) = 0 := by
          rw [hl, ← hxy] at h
          linear_combination (norm := module) h
        rcases smul_eq_zero.mp h2 with h3 | h3
        · linarith
        · exact hz (sub_eq_zero.mp h3)
      have h2 := hadd1 x (y + z) h1
      have h3 := hadd1 y z (by rw [← hxy]; exact hz)
      have h4 := hadd1 (x + y) z (by rw [hsame x y hxy]; exact hz)
      rw [← add_assoc] at h2
      linarith
    · exact hadd1 x y hxy
  refine ⟨w, hw0, hadd, fun x y => ?_⟩
  by_cases hxy : p x = p y
  · rw [hadd, hsame x y hxy, ← hxy]
    module
  · have h1 := congrArg (fun v => w y • v) (hw x y hxy).2
    have h2 := (hw0 y).ne'
    simp only [smul_smul, smul_add] at h1
    rw [mul_div_cancel₀ _ h2, show w y * (w x / w y + 1) = w x + w y by field_simp] at h1
    rw [hadd, h1]

/-- The quotients of any weights are the ratios. -/
theorem IsWeight.ratio {p : M → E} {w : M → ℝ} (h : IsWeight p w) (x y : M) :
    RatioOf p x y (w x / w y) := by
  refine ⟨div_pos (h.pos x) (h.pos y), ?_⟩
  have h1 := congrArg (fun v => (w y)⁻¹ • v) (h.avg x y)
  have h2 := (h.pos y).ne'
  simp only [smul_smul, smul_add, h.add, inv_mul_cancel₀ h2, one_smul] at h1
  rw [div_eq_inv_mul, ← h1]
  congr 1
  field_simp

/-- **Weights are unique** up to a positive factor, as soon as the images are not all equal. -/
theorem isWeight_unique {p : M → E} {w w' : M → ℝ} (h : IsWeight p w) (h' : IsWeight p w')
    {o a : M} (hoa : p o ≠ p a) : ∃ l : ℝ, 0 < l ∧ ∀ x, w' x = l * w x := by
  have key : ∀ x y, p x ≠ p y → w' x * w y = w x * w' y := by
    intro x y hxy
    have h1 := ratio_unique hxy (h.ratio x y) (h'.ratio x y)
    rw [div_eq_div_iff (h.pos y).ne' (h'.pos y).ne'] at h1
    linarith
  have ho := (h.pos o).ne'
  refine ⟨w' o / w o, div_pos (h'.pos o) (h.pos o), fun x => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff ho]
  by_cases hx : p x = p o
  · have h1 := key x a (by rw [hx]; exact hoa)
    have h2 := key o a hoa
    refine mul_right_cancel₀ (h.pos a).ne' ?_
    have h3 : w' a * (w x * w o) = w' a * (w o * w x) := by ring
    linear_combination w o * h1 - w x * h2
  · linear_combination key x o hx

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 11: similarity-weighted probabilities

Gilboa, pp. 253-256 (Billot, Gilboa, Samet and Schmeidler, 2005). A function that assigns a
probability vector to every nonempty finite sequence of cases satisfies Invariance and
Concatenation, and its values are not collinear, if and only if it is a similarity-weighted average
of probability vectors attached to the single cases, and these are not collinear. The vectors are
unique, and the similarity weights are unique up to a positive factor. The set of cases is
arbitrary.

The proof works in any real vector space. This also gives the extension to a general measurable
state space (p. 255), and the version in which beliefs are only given for databases with at least a
fixed number of cases (p. 256).
-/

namespace Gilboa.CaseBased

variable {C T E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}

/-- Finite sequences of at least `N` cases. For `N = 1` these are the databases of Gilboa,
p. 253. -/
abbrev CaseSeq (N : ℕ) (C : Type*) := {l : List C // N ≤ l.length}

/-- The sequence with given entries. -/
def seqOf {r : ℕ} (hr : N ≤ r) (D : Fin r → C) : CaseSeq N C := ⟨List.ofFn D, by simpa using hr⟩

/-- **Concatenation** of two databases (Gilboa, p. 253). -/
def concatSeq (D D' : CaseSeq N C) : CaseSeq N C :=
  ⟨D.1 ++ D'.1, by rw [List.length_append]; exact D.2.trans (Nat.le_add_right _ _)⟩

/-- **Invariance** (Gilboa, p. 254): beliefs do not change when the database is permuted. -/
def Invariance (p : CaseSeq N C → T) : Prop :=
  ∀ (r : ℕ) (hr : N ≤ r) (D : Fin r → C) (e : Equiv.Perm (Fin r)),
    p (seqOf hr D) = p (seqOf hr (D ∘ e))

/-- **Concatenation axiom** (Gilboa, p. 254): the belief given the concatenation of two databases
lies strictly between the beliefs given each of them. -/
def Concatenation (p : CaseSeq N C → E) : Prop :=
  ∀ D D', ∃ l : ℝ, 0 < l ∧ l < 1 ∧ p (concatSeq D D') = l • p D + (1 - l) • p D'

/-- The similarity-weighted average of vectors attached to the cases, the right-hand side of (∗)
in Theorem 11. -/
noncomputable def similarityAverage (s : C → ℝ) (q : C → E) (l : List C) : E :=
  (l.map s).sum⁻¹ • (l.map fun c => s c • q c).sum

/-- Invariance in terms of the permutation relation on lists. -/
theorem invariance_iff_perm (p : CaseSeq N C → T) :
    Invariance p ↔ ∀ D D' : CaseSeq N C, D.1.Perm D'.1 → p D = p D' := by
  classical
  constructor
  · rintro h ⟨l, hl⟩ ⟨l', hl'⟩ hperm
    have hperm : l.Perm l' := hperm
    have hlen : l.length = l'.length := hperm.length_eq
    let e : Fin l.length → Fin l.length := fun i => hperm.symm.idxBij (Fin.cast hlen i)
    have hinj : Function.Injective e := fun i j hij =>
      Fin.cast_injective hlen (hperm.symm.idxBij_injective hij)
    let e' : Equiv.Perm (Fin l.length) :=
      Equiv.ofBijective e (Finite.injective_iff_bijective.mp hinj)
    have h1 := h l.length hl l.get e'
    have h2 : seqOf hl l.get = ⟨l, hl⟩ := Subtype.ext (List.ofFn_get l)
    have h3 : seqOf hl (l.get ∘ e') = ⟨l', hl'⟩ := by
      refine Subtype.ext (List.ext_getElem (by simp [seqOf, hlen]) fun i h4 h5 => ?_)
      simp only [seqOf, List.getElem_ofFn, Function.comp_apply, List.get_eq_getElem]
      exact hperm.symm.getElem_idxBij_eq_getElem ⟨i, h5⟩
    rwa [h2, h3] at h1
  · intro h r hr D e
    exact (h _ _ (Equiv.Perm.ofFn_comp_perm e D)).symm

/-- Finite multisets of at least `N` cases, a semigroup under union. -/
def longMultisets (N : ℕ) (C : Type*) : AddSubsemigroup (Multiset C) where
  carrier := {m | N ≤ m.card}
  add_mem' := fun {a b} ha _ => by
    change N ≤ (a + b).card
    rw [Multiset.card_add]
    exact le_trans ha (Nat.le_add_right _ _)

/-- A function of databases as a function of multisets of cases. -/
noncomputable def seqMap (p : CaseSeq N C → T) (m : longMultisets N C) : T :=
  p ⟨m.1.toList, by rw [Multiset.length_toList]; exact m.2⟩

/-- The multiset of the cases of a database. -/
def seqMultiset (D : CaseSeq N C) : longMultisets N C := ⟨(D.1 : Multiset C), D.2⟩

/-- Under Invariance the belief depends on the multiset of cases only. -/
theorem seqMap_seqMultiset {p : CaseSeq N C → T} (h : Invariance p) (D : CaseSeq N C) :
    seqMap p (seqMultiset D) = p D :=
  (invariance_iff_perm p).mp h _ _ (Multiset.coe_eq_coe.mp (Multiset.coe_toList _))

/-- Invariance and Concatenation give a map with betweenness on multisets. -/
theorem seqMap_between {p : CaseSeq N C → E} (h : Invariance p) (hc : Concatenation p) :
    BetweenMap (seqMap p) := by
  intro x y
  obtain ⟨l, h0, h1, h2⟩ := hc
    ⟨x.1.toList, by rw [Multiset.length_toList]; exact x.2⟩
    ⟨y.1.toList, by rw [Multiset.length_toList]; exact y.2⟩
  refine ⟨l, h0, h1, ?_⟩
  rw [seqMap, seqMap, seqMap, ← h2]
  refine (invariance_iff_perm p).mp h _ _ (Multiset.coe_eq_coe.mp ?_)
  change ((x + y).1.toList : Multiset C) = ((x.1.toList ++ y.1.toList : List C) : Multiset C)
  rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList, Multiset.coe_toList]
  rfl

/-- The constant database with `N` copies of one case. -/
def repeatSeq (N : ℕ) (c : C) : CaseSeq N C := ⟨List.replicate N c, by simp⟩

/-- **Existence part of Theorem 11**, in a vector space and for databases of at least `N` cases. The
vector attached to a case is the belief given `N` copies of it. -/
theorem similarity_exists (hN : 1 ≤ N) {p : CaseSeq N C → E} (h : Invariance p)
    (hc : Concatenation p) (hn : ¬ Collinear ℝ (Set.range p)) :
    ∃ s : C → ℝ, (∀ c, 0 < s c) ∧
      ∀ D, p D = similarityAverage s (fun c => p (repeatSeq N c)) D.1 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn' : ¬ Collinear ℝ (Set.range (seqMap p)) := fun h1 => hn (h1.subset (by
    rintro _ ⟨D, rfl⟩
    exact ⟨seqMultiset D, seqMap_seqMultiset h D⟩))
  obtain ⟨w, hw⟩ := isWeight_exists (seqMap_between h hc) hn'
  let one : C → longMultisets N C := fun c => seqMultiset (repeatSeq N c)
  have hone : ∀ c, seqMap p (one c) = p (repeatSeq N c) := fun c => seqMap_seqMultiset h _
  let s : C → ℝ := fun c => w (one c) / N
  have hs : ∀ c, w (one c) = N * s c := fun c => by simp only [s]; field_simp
  have key : ∀ l : List C, l ≠ [] → ∀ x : longMultisets N C, x.1 = N • (l : Multiset C) →
      w x = N * (l.map s).sum ∧
        w x • seqMap p x = (N : ℝ) • (l.map fun c => s c • p (repeatSeq N c)).sum := by
    intro l
    induction l with
    | nil => exact fun h1 => absurd rfl h1
    | cons c l ih =>
      intro _ x hx
      have hc1 : (one c).1 = N • ({c} : Multiset C) := by
        rw [Multiset.nsmul_singleton]
        rfl
      by_cases hl : l = []
      · subst hl
        have h1 : x = one c := Subtype.ext (by rw [hx, hc1]; rfl)
        rw [h1, hone, hs]
        simp [mul_smul]
      · let y : longMultisets N C := ⟨N • (l : Multiset C), by
          change N ≤ Multiset.card _
          rw [Multiset.card_nsmul, Multiset.coe_card]
          exact Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr hl)⟩
        have h1 : x = one c + y := Subtype.ext (by
          change x.1 = (one c).1 + N • (l : Multiset C)
          rw [hx, hc1, ← nsmul_add, Multiset.singleton_add]
          rfl)
        obtain ⟨h2, h3⟩ := ih hl y rfl
        rw [h1]
        refine ⟨?_, ?_⟩
        · rw [hw.add, h2, hs, List.map_cons, List.sum_cons]
          ring
        · rw [hw.avg, h3, hs, hone, List.map_cons, List.sum_cons, smul_add, mul_smul]
  have hmul : ∀ (d : longMultisets N C) (k : ℕ) (x : longMultisets N C), x.1 = (k + 1) • d.1 →
      w x = (k + 1) * w d ∧ w x • seqMap p x = ((k : ℝ) + 1) • w d • seqMap p d := by
    intro d k
    induction k with
    | zero =>
      intro x hx
      have h1 : x = d := Subtype.ext (by simpa using hx)
      rw [h1]
      simp
    | succ k ih =>
      intro x hx
      let y : longMultisets N C := ⟨(k + 1) • d.1, by
        change N ≤ Multiset.card _
        rw [Multiset.card_nsmul]
        exact le_trans d.2 (Nat.le_mul_of_pos_left _ k.succ_pos)⟩
      obtain ⟨h2, h3⟩ := ih y rfl
      have h1 : x = y + d := Subtype.ext (by rw [hx, succ_nsmul]; rfl)
      rw [h1]
      refine ⟨?_, ?_⟩
      · rw [hw.add, h2]; push_cast; ring
      · rw [hw.avg, h3]; push_cast; module
  refine ⟨s, fun c => div_pos (hw.pos _) hN0, fun D => ?_⟩
  have hD : D.1 ≠ [] := by
    intro h1
    have h2 := D.2
    rw [h1, List.length_nil] at h2
    omega
  let d := seqMultiset D
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  let x : longMultisets (k + 1) C := ⟨(k + 1) • d.1, by
    change k + 1 ≤ Multiset.card _
    rw [Multiset.card_nsmul]
    exact le_trans d.2 (Nat.le_mul_of_pos_left _ k.succ_pos)⟩
  obtain ⟨h1, h2⟩ := key D.1 hD x rfl
  obtain ⟨h3, h4⟩ := hmul d k x rfl
  have h5 : w d = (D.1.map s).sum := by
    refine mul_left_cancel₀ hN0.ne' ?_
    rw [← h1, h3]
    push_cast
    ring
  have h6 : w d • seqMap p d = (D.1.map fun c => s c • p (repeatSeq (k + 1) c)).sum := by
    have h7 : ((k + 1 : ℕ) : ℝ) • (w d • seqMap p d -
        (D.1.map fun c => s c • p (repeatSeq (k + 1) c)).sum) = 0 := by
      rw [smul_sub, ← h2, h4]
      push_cast
      exact sub_self _
    exact sub_eq_zero.mp ((smul_eq_zero.mp h7).resolve_left hN0.ne')
  rw [similarityAverage, ← h6, ← h5, smul_smul, inv_mul_cancel₀ (hw.pos d).ne', one_smul]
  exact (seqMap_seqMultiset h D).symm

/-- A sum of positive weights over a nonempty list is positive. -/
theorem similarity_sum_pos {s : C → ℝ} (hs : ∀ c, 0 < s c) {l : List C} (hl : l ≠ []) :
    0 < (l.map s).sum := by
  refine List.sum_pos _ (fun x hx => ?_) (by simpa using hl)
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  exact hs c

/-- A database of at least one case is not empty. -/
theorem caseSeq_ne_nil (hN : 1 ≤ N) (D : CaseSeq N C) : D.1 ≠ [] := fun h => by
  have h2 := D.2
  rw [h, List.length_nil] at h2
  omega

/-- The similarity-weighted average for a constant database is the vector of its case. In
particular `p̂(c)` is also the belief given any number of replications of `c` (Gilboa, p. 256). -/
theorem claim_20_3_replications {s : C → ℝ} (hs : ∀ c, 0 < s c) (q : C → E) {k : ℕ}
    (hk : 1 ≤ k) (c : C) : similarityAverage s q (List.replicate k c) = q c := by
  have h1 : (k : ℝ) * s c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hs c).ne'
  simp only [similarityAverage, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ h1,
    one_smul]

/-- Similarity-weighted averages satisfy Invariance. -/
theorem similarity_invariance {p : CaseSeq N C → E} {s : C → ℝ} {q : C → E}
    (h : ∀ D, p D = similarityAverage s q D.1) : Invariance p := by
  rw [invariance_iff_perm]
  intro D D' hperm
  rw [h, h, similarityAverage, similarityAverage, (hperm.map s).sum_eq, (hperm.map _).sum_eq]

/-- Similarity-weighted averages satisfy Concatenation. -/
theorem similarity_concatenation (hN : 1 ≤ N) {p : CaseSeq N C → E} {s : C → ℝ} {q : C → E}
    (hs : ∀ c, 0 < s c) (h : ∀ D, p D = similarityAverage s q D.1) : Concatenation p := by
  intro D D'
  have h1 := similarity_sum_pos hs (caseSeq_ne_nil hN D)
  have h2 := similarity_sum_pos hs (caseSeq_ne_nil hN D')
  have h3 := add_pos h1 h2
  refine ⟨(D.1.map s).sum / ((D.1.map s).sum + (D'.1.map s).sum), div_pos h1 h3,
    (div_lt_one h3).mpr (by linarith), ?_⟩
  rw [h, h, h]
  simp only [similarityAverage, concatSeq, List.map_append, List.sum_append]
  rw [smul_smul, smul_smul, smul_add]
  congr 2
  · field_simp
  · field_simp
    ring

/-- If the vectors of the cases are on one line, so are all similarity-weighted averages. -/
theorem similarity_collinear (hN : 1 ≤ N) {p : CaseSeq N C → E} {s : C → ℝ} {q : C → E}
    (hs : ∀ c, 0 < s c) (h : ∀ D, p D = similarityAverage s q D.1)
    (hq : Collinear ℝ (Set.range q)) : Collinear ℝ (Set.range p) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hq ⊢
  obtain ⟨o, v, hv⟩ := hq
  choose! t ht using fun c => hv (q c) (Set.mem_range_self c)
  refine ⟨o, v, ?_⟩
  rintro _ ⟨D, rfl⟩
  refine ⟨(D.1.map s).sum⁻¹ * (D.1.map fun c => s c * t c).sum, ?_⟩
  have h1 : ∀ l : List C, (l.map fun c => s c • q c).sum =
      (l.map fun c => s c * t c).sum • v + (l.map s).sum • o := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [ht c, vadd_eq_add]
      module
  rw [h, similarityAverage, h1, vadd_eq_add, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ (similarity_sum_pos hs (caseSeq_ne_nil hN D)).ne', one_smul]

/-- **Theorem 11 in general form.** Beliefs may take values in any set `T` that is embedded in a
real vector space, for instance probability vectors or probability measures, and may be given only
for databases with at least `N` cases, where `N` is positive. -/
theorem theorem_11_general (hN : 1 ≤ N) {i : T → E} (hi : Function.Injective i)
    (p : CaseSeq N C → T) :
    (Invariance p ∧ Concatenation (fun D => i (p D)) ∧
      ¬ Collinear ℝ (Set.range fun D => i (p D))) ↔
      ∃ (q : C → T) (s : C → ℝ), ¬ Collinear ℝ (Set.range fun c => i (q c)) ∧ (∀ c, 0 < s c) ∧
        ∀ D, i (p D) = similarityAverage s (fun c => i (q c)) D.1 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1' : Invariance fun D => i (p D) := fun r hr D e => congrArg i (h1 r hr D e)
    obtain ⟨s, hs, h4⟩ := similarity_exists hN h1' h2 h3
    exact ⟨fun c => p (repeatSeq N c), s, fun h5 => h3 (similarity_collinear hN hs h4 h5), hs, h4⟩
  · rintro ⟨q, s, h1, hs, h2⟩
    refine ⟨fun r hr D e => hi (similarity_invariance h2 r hr D e),
      similarity_concatenation hN hs h2, fun h3 => h1 (h3.subset ?_)⟩
    rintro _ ⟨c, rfl⟩
    refine ⟨repeatSeq N c, ?_⟩
    change i (p (repeatSeq N c)) = i (q c)
    rw [h2]
    exact claim_20_3_replications hs _ hN c

/-- **Uniqueness in Theorem 11, general form.** If the vectors of the cases are not all equal, they
are determined by the beliefs, and the weights are determined up to a positive factor. -/
theorem theorem_11_general_unique (hN : 1 ≤ N) {i : T → E} (hi : Function.Injective i)
    {p : CaseSeq N C → T} {q : C → T} {s : C → ℝ} (hs : ∀ c, 0 < s c)
    (h : ∀ D, i (p D) = similarityAverage s (fun c => i (q c)) D.1)
    (hq : ∃ c d, q c ≠ q d) (q' : C → T) (s' : C → ℝ) :
    ((∀ c, 0 < s' c) ∧ ∀ D, i (p D) = similarityAverage s' (fun c => i (q' c)) D.1) ↔
      q' = q ∧ ∃ l : ℝ, 0 < l ∧ ∀ c, s' c = l * s c := by
  constructor
  · rintro ⟨hs', h'⟩
    have hrep : ∀ {u : C → ℝ} {g : C → T}, (∀ c, 0 < u c) →
        (∀ D, i (p D) = similarityAverage u (fun c => i (g c)) D.1) →
        ∀ c, i (p (repeatSeq N c)) = i (g c) := fun hu hg c => by
      rw [hg]
      exact claim_20_3_replications hu _ hN c
    have hqq : q' = q := funext fun c => hi ((hrep hs' h' c).symm.trans (hrep hs h c))
    refine ⟨hqq, ?_⟩
    have hinv : Invariance fun D => i (p D) := similarity_invariance h
    have hweight : ∀ {u : C → ℝ} {g : C → T}, (∀ c, 0 < u c) →
        (∀ D, i (p D) = similarityAverage u (fun c => i (g c)) D.1) →
        IsWeight (seqMap fun D => i (p D)) fun m => (m.1.map u).sum := by
      intro u g hu hg
      have hsum : ∀ m : longMultisets N C, (m.1.map u).sum = (m.1.toList.map u).sum := by
        intro m
        conv_lhs => rw [← Multiset.coe_toList m.1]
        rw [Multiset.map_coe, Multiset.sum_coe]
      have hsum' : ∀ m : longMultisets N C,
          (m.1.map fun c => u c • i (g c)).sum = (m.1.toList.map fun c => u c • i (g c)).sum := by
        intro m
        conv_lhs => rw [← Multiset.coe_toList m.1]
        rw [Multiset.map_coe, Multiset.sum_coe]
      have hpos : ∀ m : longMultisets N C, 0 < (m.1.map u).sum := by
        intro m
        rw [hsum]
        exact similarity_sum_pos hu (caseSeq_ne_nil hN
          ⟨m.1.toList, by rw [Multiset.length_toList]; exact m.2⟩)
      have hval : ∀ m : longMultisets N C, (m.1.map u).sum • seqMap (fun D => i (p D)) m =
          (m.1.map fun c => u c • i (g c)).sum := by
        intro m
        rw [seqMap, hg, similarityAverage, ← hsum, ← hsum', smul_smul,
          mul_inv_cancel₀ (hpos m).ne', one_smul]
      refine ⟨hpos, fun x y => ?_, fun x y => ?_⟩
      · change ((x.1 + y.1).map u).sum = _
        rw [Multiset.map_add, Multiset.sum_add]
      · rw [hval, hval, hval]
        change ((x.1 + y.1).map _).sum = _
        rw [Multiset.map_add, Multiset.sum_add]
    obtain ⟨c, d, hcd⟩ := hq
    have hsingle : ∀ c, seqMap (fun D => i (p D)) (seqMultiset (repeatSeq N c)) = i (q c) :=
      fun c => (seqMap_seqMultiset hinv _).trans (hrep hs h c)
    obtain ⟨l, hl, hll⟩ := isWeight_unique (hweight hs h) (hweight hs' h')
      (o := seqMultiset (repeatSeq N c)) (a := seqMultiset (repeatSeq N d)) (by
        rw [hsingle, hsingle]
        exact fun h1 => hcd (hi h1))
    refine ⟨l, hl, fun c => ?_⟩
    have h1 := hll (seqMultiset (repeatSeq N c))
    have h2 : ∀ u : C → ℝ, ((seqMultiset (repeatSeq N c)).1.map u).sum = N * u c := by
      intro u
      change (((List.replicate N c : List C) : Multiset C).map u).sum = _
      rw [Multiset.map_coe, Multiset.sum_coe, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul]
    rw [h2, h2] at h1
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine mul_left_cancel₀ hN0.ne' ?_
    linarith
  · rintro ⟨rfl, l, hl, hll⟩
    refine ⟨fun c => by rw [hll]; exact mul_pos hl (hs c), fun D => ?_⟩
    have h1 : (D.1.map s').sum = l * (D.1.map s).sum := by
      rw [show s' = fun c => l * s c from funext hll, List.sum_map_mul_left]
    have h2 : (D.1.map fun c => s' c • i (q' c)).sum =
        l • (D.1.map fun c => s c • i (q' c)).sum := by
      simp only [hll, mul_smul]
      rw [List.smul_sum, List.map_map]
      rfl
    rw [h, similarityAverage, similarityAverage, h1, h2, smul_smul, mul_inv, mul_comm l⁻¹,
      mul_assoc, inv_mul_cancel₀ hl.ne', mul_one]

variable {W : Type*} [Fintype W]

/-- Probability vectors on a finite set of states, the set `Δ(Ω)` of Gilboa, p. 254. -/
abbrev ProbVector (W : Type*) [Fintype W] := {x : W → ℝ // (∀ w, 0 ≤ x w) ∧ ∑ w, x w = 1}

/-- A similarity-weighted average of vectors, coordinate by coordinate. -/
theorem similarityAverage_apply {V : Type*} (s : C → ℝ) (q : C → V → ℝ) (l : List C) (v : V) :
    similarityAverage s q l v = (l.map fun c => s c * q c v).sum / (l.map s).sum := by
  have h1 : ∀ l : List C, (l.map fun c => s c • q c).sum v = (l.map fun c => s c * q c v).sum := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih => simp [ih]
  rw [similarityAverage, Pi.smul_apply, h1, smul_eq_mul, div_eq_inv_mul]

/-- **Theorem 11** (Gilboa, p. 255; Billot, Gilboa, Samet and Schmeidler, 2005). Beliefs about a
finite set of states, given for every nonempty finite sequence of cases, satisfy Invariance and
Concatenation and are not all collinear if and only if formula (∗) holds: they are averages of
probability vectors of the single cases, which are not all collinear, weighted by positive
similarities. The set of cases is arbitrary. -/
theorem theorem_11 (p : CaseSeq 1 C → ProbVector W) :
    (Invariance p ∧ Concatenation (fun D => (p D : W → ℝ)) ∧
      ¬ Collinear ℝ (Set.range fun D => (p D : W → ℝ))) ↔
      ∃ (q : C → ProbVector W) (s : C → ℝ),
        ¬ Collinear ℝ (Set.range fun c => (q c : W → ℝ)) ∧ (∀ c, 0 < s c) ∧
        ∀ (D : CaseSeq 1 C) (v : W), (p D : W → ℝ) v =
          (D.1.map fun c => s c * (q c : W → ℝ) v).sum / (D.1.map s).sum := by
  rw [theorem_11_general le_rfl (i := fun x : ProbVector W => (x : W → ℝ))
    Subtype.val_injective p]
  simp only [funext_iff, similarityAverage_apply]

/-- **Uniqueness in Theorem 11** (Gilboa, p. 255). The probability vectors of the cases are unique,
and the similarity function is unique up to multiplication by a positive number. -/
theorem theorem_11_unique {p : CaseSeq 1 C → ProbVector W} {q : C → ProbVector W} {s : C → ℝ}
    (hq : ¬ Collinear ℝ (Set.range fun c => (q c : W → ℝ))) (hs : ∀ c, 0 < s c)
    (h : ∀ (D : CaseSeq 1 C) (v : W), (p D : W → ℝ) v =
      (D.1.map fun c => s c * (q c : W → ℝ) v).sum / (D.1.map s).sum)
    (q' : C → ProbVector W) (s' : C → ℝ) :
    ((∀ c, 0 < s' c) ∧ ∀ (D : CaseSeq 1 C) (v : W), (p D : W → ℝ) v =
      (D.1.map fun c => s' c * (q' c : W → ℝ) v).sum / (D.1.map s').sum) ↔
      q' = q ∧ ∃ l : ℝ, 0 < l ∧ ∀ c, s' c = l * s c := by
  rw [← theorem_11_general_unique le_rfl (i := fun x : ProbVector W => (x : W → ℝ))
    Subtype.val_injective hs (fun D => funext fun v => by rw [h, similarityAverage_apply])
    ?_ q' s']
  · simp only [funext_iff, similarityAverage_apply]
  · by_contra hc
    push Not at hc
    refine hq ?_
    rcases isEmpty_or_nonempty C with he | ⟨⟨c⟩⟩
    · rw [Set.range_eq_empty]
      exact collinear_empty ℝ _
    · refine (collinear_singleton ℝ (q c : W → ℝ)).subset ?_
      rintro _ ⟨d, rfl⟩
      simp [hc d c]

/-- **Theorem 11 for a general measurable state space** (Gilboa, p. 255). The same equivalence for
beliefs that are probability measures; the combinations are taken on every measurable set. -/
theorem claim_20_3_measurable_states {S : Type*} [MeasurableSpace S]
    (p : CaseSeq 1 C → MeasureTheory.ProbabilityMeasure S) :
    let i : MeasureTheory.ProbabilityMeasure S → {B : Set S // MeasurableSet B} → ℝ :=
      fun m B => (m : MeasureTheory.Measure S).real B.1
    (Invariance p ∧ Concatenation (fun D => i (p D)) ∧
      ¬ Collinear ℝ (Set.range fun D => i (p D))) ↔
      ∃ (q : C → MeasureTheory.ProbabilityMeasure S) (s : C → ℝ),
        ¬ Collinear ℝ (Set.range fun c => i (q c)) ∧ (∀ c, 0 < s c) ∧
        ∀ (D : CaseSeq 1 C) (B : Set S), MeasurableSet B →
          (p D : MeasureTheory.Measure S).real B =
            (D.1.map fun c => s c * (q c : MeasureTheory.Measure S).real B).sum /
              (D.1.map s).sum := by
  intro i
  have hi : Function.Injective i := by
    intro m m' h
    refine MeasureTheory.ProbabilityMeasure.toMeasure_injective
      (MeasureTheory.Measure.ext fun B hB => ?_)
    have h1 : (m : MeasureTheory.Measure S).real B = (m' : MeasureTheory.Measure S).real B :=
      congrFun h ⟨B, hB⟩
    exact (MeasureTheory.measureReal_eq_measureReal_iff (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_ne_top _ _)).mp h1
  rw [theorem_11_general le_rfl hi p]
  simp only [funext_iff, similarityAverage_apply, Subtype.forall, i]

/-- **Theorem 11 for databases with many cases** (Gilboa, p. 256). Beliefs that are only given for
databases with at least `N` cases still have the form (∗), and the vector of a case is the belief
given `N` replications of it. -/
theorem claim_20_3_many_cases (hN : 1 ≤ N) (p : CaseSeq N C → ProbVector W)
    (h1 : Invariance p) (h2 : Concatenation (fun D => (p D : W → ℝ)))
    (h3 : ¬ Collinear ℝ (Set.range fun D => (p D : W → ℝ))) :
    ∃ s : C → ℝ, (∀ c, 0 < s c) ∧ ∀ (D : CaseSeq N C) (v : W), (p D : W → ℝ) v =
      (D.1.map fun c => s c * (p (repeatSeq N c) : W → ℝ) v).sum / (D.1.map s).sum := by
  obtain ⟨s, hs, h⟩ := similarity_exists hN (p := fun D => (p D : W → ℝ))
    (fun r hr D e => congrArg _ (h1 r hr D e)) h2 h3
  exact ⟨s, hs, fun D v => by rw [← similarityAverage_apply, ← h]⟩

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Concatenation axiom, and why Theorem 11 asks for three states

Gilboa, pp. 253-255. The Concatenation axiom is equivalent to a condition on choices by expected
payoff: for every two acts, a weak preference given each of two databases is kept given their
concatenation, and is strict if one of the two is. Beliefs that are not collinear need at least
three states. With two states Invariance and Concatenation do not give formula (∗). Every function
of ordered databases becomes invariant when the position in time is recorded in the cases.
-/

namespace Gilboa.CaseBased

variable {C W : Type*} [Fintype W] {N : ℕ}

/-- Expected payoff of an act. -/
def expectedPayoff (x : ProbVector W) (a : W → ℝ) : ℝ := ∑ w, x.1 w * a w

/-- Expected payoff of a difference of acts. -/
theorem expectedPayoff_sub (x : ProbVector W) (a b : W → ℝ) :
    expectedPayoff x (fun w => a w - b w) = expectedPayoff x a - expectedPayoff x b := by
  simp [expectedPayoff, mul_sub]

/-- Expected payoff of an affine function of an indicator. -/
theorem expectedPayoff_indicator [DecidableEq W] (x : ProbVector W) (v : W) (k c : ℝ) :
    expectedPayoff x (fun w => k * (if w = v then 1 else 0) + c) = k * x.1 v + c := by
  simp only [expectedPayoff, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, x.2.2, one_mul]
  congr 1
  rw [Finset.sum_eq_single v (by intro w _ hw; simp [hw]) (by simp)]
  simp only [↓reduceIte]
  ring

/-- Preferences by expected payoff are preserved from two beliefs to a third one, with strictness
if one of the two is strict. -/
def PreservesPreference (x y z : ProbVector W) : Prop :=
  ∀ a b : W → ℝ, expectedPayoff x b ≤ expectedPayoff x a →
    expectedPayoff y b ≤ expectedPayoff y a →
      expectedPayoff z b ≤ expectedPayoff z a ∧
        ((expectedPayoff x b < expectedPayoff x a ∨ expectedPayoff y b < expectedPayoff y a) →
          expectedPayoff z b < expectedPayoff z a)

/-- **The separation argument** (Gilboa, p. 255). A belief lies strictly between two others if and
only if it preserves their common preferences for every payoff matrix. -/
theorem claim_20_3_separation (x y z : ProbVector W) :
    PreservesPreference x y z ↔
      ∃ l : ℝ, 0 < l ∧ l < 1 ∧ z.1 = l • x.1 + (1 - l) • y.1 := by
  classical
  constructor
  · intro h
    have h1 : ∀ a : W → ℝ, 0 ≤ expectedPayoff x a → 0 ≤ expectedPayoff y a →
        0 ≤ expectedPayoff z a ∧ ((0 < expectedPayoff x a ∨ 0 < expectedPayoff y a) →
          0 < expectedPayoff z a) := by
      intro a hx hy
      have h0 : ∀ u : ProbVector W, expectedPayoff u (fun _ => 0) = 0 := fun u => by
        simp [expectedPayoff]
      have h2 := h a (fun _ => 0) (by rwa [h0]) (by rwa [h0])
      simpa only [h0] using h2
    by_cases hxy : x = y
    · subst hxy
      refine ⟨1 / 2, by norm_num, by norm_num, funext fun v => ?_⟩
      have h2 := (h1 (fun w => 1 * (if w = v then 1 else 0) + -x.1 v)
        (by rw [expectedPayoff_indicator]; linarith)
        (by rw [expectedPayoff_indicator]; linarith)).1
      have h3 := (h1 (fun w => (-1) * (if w = v then 1 else 0) + x.1 v)
        (by rw [expectedPayoff_indicator]; linarith)
        (by rw [expectedPayoff_indicator]; linarith)).1
      rw [expectedPayoff_indicator] at h2 h3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · obtain ⟨v, hv⟩ : ∃ v, x.1 v ≠ y.1 v := by
        by_contra hc
        push Not at hc
        exact hxy (Subtype.ext (funext hc))
      have hd : x.1 v - y.1 v ≠ 0 := sub_ne_zero.mpr hv
      let l := (z.1 v - y.1 v) / (x.1 v - y.1 v)
      have hl : l * (x.1 v - y.1 v) = z.1 v - y.1 v := div_mul_cancel₀ _ hd
      have hl0 : 0 < l := by
        have h2 := (h1 (fun w => (x.1 v - y.1 v)⁻¹ * (if w = v then 1 else 0) +
          -(x.1 v - y.1 v)⁻¹ * y.1 v)
          (by rw [expectedPayoff_indicator]
              have : (x.1 v - y.1 v)⁻¹ * x.1 v + -(x.1 v - y.1 v)⁻¹ * y.1 v = 1 := by
                field_simp
                ring
              linarith)
          (by rw [expectedPayoff_indicator]; linarith)).2 (Or.inl (by
            rw [expectedPayoff_indicator]
            have : (x.1 v - y.1 v)⁻¹ * x.1 v + -(x.1 v - y.1 v)⁻¹ * y.1 v = 1 := by
              field_simp
              ring
            linarith))
        rw [expectedPayoff_indicator] at h2
        have h3 : l = (x.1 v - y.1 v)⁻¹ * z.1 v + -(x.1 v - y.1 v)⁻¹ * y.1 v := by
          simp only [l]
          field_simp
          ring
        rwa [h3]
      have hl1 : l < 1 := by
        have hone : (x.1 v - y.1 v)⁻¹ * (x.1 v - y.1 v) = 1 := inv_mul_cancel₀ hd
        have h2 := (h1 (fun w => -(x.1 v - y.1 v)⁻¹ * (if w = v then 1 else 0) +
          (x.1 v - y.1 v)⁻¹ * x.1 v)
          (by rw [expectedPayoff_indicator]; linarith)
          (by rw [expectedPayoff_indicator]; linarith)).2 (Or.inr (by
            rw [expectedPayoff_indicator]; linarith))
        rw [expectedPayoff_indicator] at h2
        have h3 : l = (x.1 v - y.1 v)⁻¹ * (z.1 v - y.1 v) := div_eq_inv_mul _ _
        rw [h3]
        linarith
      refine ⟨l, hl0, hl1, funext fun u => ?_⟩
      -- an act with zero expected payoff under both beliefs
      let k := (x.1 u - y.1 u) / (x.1 v - y.1 v)
      have hk : k * (x.1 v - y.1 v) = x.1 u - y.1 u := div_mul_cancel₀ _ hd
      let g : W → ℝ := fun w => (1 * (if w = u then 1 else 0) + (-y.1 u + k * y.1 v)) -
        (k * (if w = v then 1 else 0) + 0)
      have hg : ∀ t : ProbVector W, expectedPayoff t g =
          t.1 u - y.1 u - k * (t.1 v - y.1 v) := by
        intro t
        simp only [g]
        rw [expectedPayoff_sub, expectedPayoff_indicator, expectedPayoff_indicator]
        ring
      have hneg : ∀ t : ProbVector W, expectedPayoff t (fun w => -g w) = -expectedPayoff t g := by
        intro t
        simp [expectedPayoff]
      have h2 := (h1 g (by rw [hg]; linarith) (by rw [hg]; linarith)).1
      have h3 := (h1 (fun w => -g w) (by rw [hneg, hg]; linarith) (by rw [hneg, hg]; linarith)).1
      rw [hneg] at h3
      rw [hg] at h2 h3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h4 : k * (z.1 v - y.1 v) = l * (x.1 u - y.1 u) := by
        rw [← hl, ← hk]
        ring
      linarith
  · rintro ⟨l, hl0, hl1, hz⟩ a b hx hy
    have h1 : ∀ c, expectedPayoff z c = l * expectedPayoff x c + (1 - l) * expectedPayoff y c := by
      intro c
      simp only [expectedPayoff, hz, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : 0 < 1 - l := by linarith
    rw [h1, h1]
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left hx hl0.le) (mul_le_mul_of_nonneg_left hy h2.le),
      fun h => ?_⟩
    rcases h with h | h
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hl0)
        (mul_le_mul_of_nonneg_left hy h2.le)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx hl0.le)
        (mul_lt_mul_of_pos_left h h2)

/-- **The behavioural form of Concatenation** (Gilboa, p. 255). The axiom holds if and only if, for
every payoff matrix, a preference given each of two databases is kept given their
concatenation. -/
theorem claim_20_3_concatenation_behavioural (p : CaseSeq N C → ProbVector W) :
    Concatenation (fun D => (p D : W → ℝ)) ↔
      ∀ D D', PreservesPreference (p D) (p D') (p (concatSeq D D')) := by
  simp only [claim_20_3_separation]
  rfl

/-- Beliefs that are not collinear need at least three states of nature, so the assumption `n ≥ 3`
of Gilboa, p. 253, is implied. -/
theorem claim_20_3_three_states {V : Type*} {q : V → ProbVector W}
    (h : ¬ Collinear ℝ (Set.range fun c => (q c : W → ℝ))) : 3 ≤ Fintype.card W := by
  classical
  by_contra hc
  refine h ?_
  rcases isEmpty_or_nonempty W with he | ⟨⟨a⟩⟩
  · exact (collinear_singleton ℝ (0 : W → ℝ)).subset fun x _ => Subsingleton.elim _ _
  by_cases hb : ∃ b, b ≠ a
  · obtain ⟨b, hb⟩ := hb
    have hall : ∀ w, w = a ∨ w = b := by
      intro w
      by_contra hw
      push Not at hw
      have h1 : ({a, b, w} : Finset W).card = 3 :=
        Finset.card_eq_three.mpr ⟨a, b, w, hb.symm, hw.1.symm, hw.2.symm, rfl⟩
      exact hc (h1 ▸ Finset.card_le_univ _)
    have huniv : (Finset.univ : Finset W) = {a, b} := by
      ext w
      simpa using hall w
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨fun w => if w = a then 0 else 1, fun w => if w = a then 1 else -1, ?_⟩
    rintro _ ⟨c, rfl⟩
    refine ⟨(q c).1 a, funext fun w => ?_⟩
    have h1 := (q c).2.2
    have h2 : ∀ f : W → ℝ, ∑ w, f w = f a + f b := fun f => by
      rw [huniv, Finset.sum_pair hb.symm]
    rw [h2] at h1
    rcases hall w with rfl | rfl
    · simp
    · simp only [hb, ↓reduceIte, vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  · push Not at hb
    refine (collinear_singleton ℝ (fun _ : W => (1 : ℝ))).subset ?_
    rintro _ ⟨c, rfl⟩
    refine funext fun w => ?_
    have h1 := (q c).2.2
    rw [Fintype.sum_eq_single w fun u hu => absurd ((hb u).trans (hb w).symm) hu] at h1
    exact h1

/-- The share of `true` in a sequence. -/
noncomputable def trueShare (l : List Bool) : ℝ := (l.count true : ℝ) / l.length

/-- The share lies between zero and one. -/
theorem trueShare_mem (l : List Bool) : 0 ≤ trueShare l ∧ trueShare l ≤ 1 :=
  ⟨by unfold trueShare; positivity,
    div_le_one_of_le₀ (Nat.cast_le.mpr List.count_le_length) (Nat.cast_nonneg _)⟩

/-- Beliefs about two states: the square of the share of `true`. -/
noncomputable def squareBelief (D : CaseSeq 1 Bool) : ProbVector (Fin 2) :=
  ⟨![trueShare D.1 ^ 2, 1 - trueShare D.1 ^ 2], by
    have h1 := trueShare_mem D.1
    have h2 : trueShare D.1 ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
    refine ⟨fun w => ?_, by simp⟩
    fin_cases w
    · exact sq_nonneg _
    · simpa using h2⟩

/-- **Two states are not enough** (Gilboa, p. 253, where `n ≥ 3`). With two states Invariance and
Concatenation can hold for beliefs that are not of the form (∗). -/
theorem claim_20_3_two_states_fail :
    Invariance squareBelief ∧ Concatenation (fun D => (squareBelief D : Fin 2 → ℝ)) ∧
      ¬ ∃ (q : Bool → ProbVector (Fin 2)) (s : Bool → ℝ), (∀ c, 0 < s c) ∧
        ∀ (D : CaseSeq 1 Bool) (v : Fin 2), (squareBelief D : Fin 2 → ℝ) v =
          (D.1.map fun c => s c * (q c : Fin 2 → ℝ) v).sum / (D.1.map s).sum := by
  refine ⟨?_, ?_, ?_⟩
  · rw [invariance_iff_perm]
    intro D D' h
    refine Subtype.ext ?_
    simp only [squareBelief, trueShare, h.count_eq, h.length_eq]
  · intro D D'
    set x := trueShare D.1 with hx
    set y := trueShare D'.1 with hy
    have hx0 := trueShare_mem D.1
    have hy0 := trueShare_mem D'.1
    rw [← hx] at hx0
    rw [← hy] at hy0
    have hn : (0 : ℝ) < D.1.length := Nat.cast_pos.mpr D.2
    have hm : (0 : ℝ) < D'.1.length := Nat.cast_pos.mpr D'.2
    set t : ℝ := D.1.length / (D.1.length + D'.1.length) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hz : trueShare (concatSeq D D').1 = t * x + (1 - t) * y := by
      simp only [hx, hy, ht, trueShare, concatSeq, List.count_append, List.length_append]
      push_cast
      field_simp
      ring
    -- the square of a point strictly between two numbers lies strictly between the squares
    obtain ⟨l, hl0, hl1, hl⟩ : ∃ l : ℝ, 0 < l ∧ l < 1 ∧
        (t * x + (1 - t) * y) ^ 2 = l * x ^ 2 + (1 - l) * y ^ 2 := by
      by_cases hxy : x = y
      · exact ⟨1 / 2, by norm_num, by norm_num, by rw [hxy]; ring⟩
      · have hs : 0 < x + y := by
          rcases lt_or_gt_of_ne hxy with h | h <;> linarith [hx0.1, hy0.1]
        have h3 : 0 < t * x + (1 - t) * y + y := by
          rcases lt_or_gt_of_ne hxy with h | h
          · nlinarith [mul_nonneg ht0.le hx0.1, mul_nonneg (sub_nonneg.mpr ht1.le) hy0.1]
          · nlinarith [mul_pos ht0 (lt_of_le_of_lt hy0.1 h),
              mul_nonneg (sub_nonneg.mpr ht1.le) hy0.1]
        have h4 : 0 < t * x + (1 - t) * y + x := by
          rcases lt_or_gt_of_ne hxy with h | h
          · nlinarith [mul_nonneg ht0.le hx0.1,
              mul_pos (sub_pos.mpr ht1) (lt_of_le_of_lt hx0.1 h)]
          · nlinarith [mul_nonneg ht0.le hx0.1, mul_nonneg (sub_nonneg.mpr ht1.le) hy0.1]
        refine ⟨t * (t * x + (1 - t) * y + y) / (x + y), by positivity, ?_, ?_⟩
        · rw [div_lt_one hs]
          nlinarith [mul_pos (sub_pos.mpr ht1) h4]
        · field_simp
          ring
    refine ⟨l, hl0, hl1, funext fun v => ?_⟩
    simp only [squareBelief, hz, ← hx, ← hy]
    fin_cases v
    · simpa using hl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [hl]
      ring
  · rintro ⟨q, s, hs, h⟩
    have h1 := h ⟨[true], by simp⟩ 0
    have h2 := h ⟨[false], by simp⟩ 0
    have h3 := h ⟨[true, false], by simp⟩ 0
    have h4 := h ⟨[true, true, false], by simp⟩ 0
    have ht := hs true
    have hf := hs false
    norm_num [squareBelief, trueShare] at h1 h2 h3 h4
    rw [mul_div_cancel_left₀ _ ht.ne'] at h1
    rw [mul_div_cancel_left₀ _ hf.ne'] at h2
    rw [← h1] at h3 h4
    generalize (q false).1 0 = y at h2 h3 h4
    subst h2
    field_simp at h3 h4
    linarith

/-- Attach to every case its position in the sequence. -/
def timeStamp (D : CaseSeq N C) : CaseSeq N (C × ℕ) := ⟨D.1.zipIdx, by simpa using D.2⟩

/-- **Invariance can always be obtained** by making time one of the variables of a case (Gilboa,
p. 254): every function of ordered databases is an invariant function of the databases in which
the position of each case is recorded. -/
theorem claim_20_3_time_stamp {T : Type*} (p : CaseSeq N C → T) :
    ∃ p' : CaseSeq N (C × ℕ) → T, Invariance p' ∧ ∀ D, p' (timeStamp D) = p D := by
  classical
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · have hD : ∀ D : CaseSeq N (C × ℕ), False := fun D =>
      hT.elim (p ⟨D.1.map Prod.fst, by simpa using D.2⟩)
    exact ⟨fun D => (hD D).elim, fun r hr D => (hD (seqOf hr D)).elim,
      fun D => (hT.elim (p D))⟩
  have hinj : ∀ D D' : CaseSeq N C, ((timeStamp D).1 : Multiset (C × ℕ)) = (timeStamp D').1 →
      D = D' := by
    intro D D' h
    refine Subtype.ext (List.ext_getElem? fun i => Option.ext fun c => ?_)
    have h1 : ((c, i) ∈ D.1.zipIdx) ↔ ((c, i) ∈ D'.1.zipIdx) := (Multiset.coe_eq_coe.mp h).mem_iff
    rwa [List.mem_zipIdx_iff_getElem?, List.mem_zipIdx_iff_getElem?] at h1
  let F : Multiset (C × ℕ) → T := fun m =>
    if h : ∃ D : CaseSeq N C, ((timeStamp D).1 : Multiset (C × ℕ)) = m then p h.choose else t₀
  refine ⟨fun D => F D.1, ?_, fun D => ?_⟩
  · rw [invariance_iff_perm]
    intro D D' h
    exact congrArg F (Multiset.coe_eq_coe.mpr h)
  · have h : ∃ D' : CaseSeq N C, ((timeStamp D').1 : Multiset (C × ℕ)) = (timeStamp D).1 :=
      ⟨D, rfl⟩
    change F _ = _
    simp only [F, h, ↓reduceDIte]
    exact congrArg p (hinj _ _ h.choose_spec)

/-- Every choice of positive similarities and of probability vectors for the cases gives beliefs of
the form (∗). -/
theorem similarity_beliefs_exist {s : C → ℝ} (hs : ∀ c, 0 < s c) (q : C → ProbVector W) :
    ∃ p : CaseSeq 1 C → ProbVector W, ∀ (D : CaseSeq 1 C) (v : W), (p D : W → ℝ) v =
      (D.1.map fun c => s c * (q c : W → ℝ) v).sum / (D.1.map s).sum := by
  have hterm : ∀ (l : List C) (v : W), 0 ≤ (l.map fun c => s c * (q c).1 v).sum := by
    intro l v
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (hs c).le ((q c).2.1 v)
  have hsum : ∀ l : List C, ∑ v, (l.map fun c => s c * (q c).1 v).sum = (l.map s).sum := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, ← Finset.mul_sum,
        (q c).2.2, mul_one]
  refine ⟨fun D => ⟨fun v => (D.1.map fun c => s c * (q c).1 v).sum / (D.1.map s).sum, fun v =>
    div_nonneg (hterm _ _) (similarity_sum_pos hs (caseSeq_ne_nil le_rfl D)).le, ?_⟩,
      fun D v => rfl⟩
  rw [← Finset.sum_div, hsum]
  exact div_self (similarity_sum_pos hs (caseSeq_ne_nil le_rfl D)).ne'

/-- The conditions of Theorem 11 can be met: three cases that each point to one of three states,
with similarities one, two and three. -/
theorem theorem_11_instance :
    ∃ p : CaseSeq 1 (Fin 3) → ProbVector (Fin 3), Invariance p ∧
      Concatenation (fun D => (p D : Fin 3 → ℝ)) ∧
        ¬ Collinear ℝ (Set.range fun D => (p D : Fin 3 → ℝ)) := by
  let q : Fin 3 → ProbVector (Fin 3) := fun c =>
    ⟨fun v => if v = c then 1 else 0, fun v => by dsimp only; split_ifs <;> norm_num, by simp⟩
  let s : Fin 3 → ℝ := fun c => (c : ℝ) + 1
  have hs : ∀ c, 0 < s c := fun c => by positivity
  obtain ⟨p, hp⟩ := similarity_beliefs_exist hs q
  refine ⟨p, (theorem_11 p).mpr ⟨q, s, fun h => ?_, hs, hp⟩⟩
  rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))] at h
  obtain ⟨d, hd⟩ := h
  obtain ⟨a, ha⟩ := hd _ (Set.mem_range_self 1)
  obtain ⟨b, hb⟩ := hd _ (Set.mem_range_self 2)
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  have h3 := congrFun hb 1
  have h4 := congrFun hb 2
  have e1 : a * d 1 = 1 := by simpa [q] using h1.symm
  have e2 : a * d 2 = 0 := by simpa [q] using h2.symm
  have e3 : b * d 1 = 0 := by simpa [q] using h3.symm
  have e4 : b * d 2 = 1 := by simpa [q] using h4.symm
  have e5 : (a * d 1) * (b * d 2) = (a * d 2) * (b * d 1) := by ring
  rw [e1, e2, e3, e4] at e5
  norm_num at e5

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Similarity-weighted frequencies and perspective

Gilboa, sections 20.1 to 20.3 (pp. 251-257). Formula (28) weights past successes by similarity. It
is the relative frequency for a constant similarity function and the conditional relative frequency
for the indicator of equality. For cases that consist of characteristics and an outcome, two
further axioms turn formula (∗) of Theorem 11 into (28). The last part makes the remarks on
projective geometry precise: formula (∗) maps segments onto segments, and it is the radial
projection onto the simplex of a simple average.
-/

namespace Gilboa.CaseBased

variable {Z W : Type*}

/-- **Similarity-weighted empirical frequency**, formula (28) (Gilboa, p. 252): the predicted
probability of a success for a new case with characteristics `z`. -/
noncomputable def similarityFrequency {n : ℕ} (s : Z → Z → ℝ) (x : Fin n → Z) (y : Fin n → ℝ)
    (z : Z) : ℝ :=
  (∑ i, s (x i) z * y i) / ∑ i, s (x i) z

/-- With a positive similarity function and at least one case, (28) is a probability. -/
theorem claim_20_1_probability {n : ℕ} (hn : 0 < n) {s : Z → Z → ℝ} (hs : ∀ x z, 0 < s x z)
    (x : Fin n → Z) {y : Fin n → ℝ} (hy : ∀ i, y i = 0 ∨ y i = 1) (z : Z) :
    0 ≤ similarityFrequency s x y z ∧ similarityFrequency s x y z ≤ 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h1 : 0 < ∑ i, s (x i) z := Finset.sum_pos (fun i _ => hs _ _) hne
  have h2 : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun i => by rcases hy i with h | h <;> rw [h] <;> norm_num
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hs _ _).le (h2 i).1) h1.le, ?_⟩
  rw [similarityFrequency, div_le_one h1]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hs _ _).le (h2 i).2

/-- **Constant similarity** (Gilboa, p. 252): formula (28) is the relative frequency of successes
in the whole database. -/
theorem claim_20_2_constant {n : ℕ} {c : ℝ} (hc : c ≠ 0) (x : Fin n → Z) {y : Fin n → ℝ}
    (hy : ∀ i, y i = 0 ∨ y i = 1) (z : Z) :
    similarityFrequency (fun _ _ => c) x y z =
      ((Finset.univ.filter fun i => y i = 1).card : ℝ) / n := by
  have h1 : ∑ i, y i = ((Finset.univ.filter fun i => y i = 1).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hy i with h | h <;> simp [h]
  simp only [similarityFrequency, ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm (n : ℝ) c, mul_div_mul_left _ _ hc]

/-- **Indicator similarity** (Gilboa, p. 252): formula (28) is the relative frequency of successes
among the cases with the same characteristics. If there is no such case, both sides are quotients
with denominator zero. -/
theorem claim_20_2_indicator [DecidableEq Z] {n : ℕ} (x : Fin n → Z) {y : Fin n → ℝ}
    (hy : ∀ i, y i = 0 ∨ y i = 1) (z : Z) :
    similarityFrequency (fun a b => if a = b then 1 else 0) x y z =
      ((Finset.univ.filter fun i => x i = z ∧ y i = 1).card : ℝ) /
        ((Finset.univ.filter fun i => x i = z).card : ℝ) := by
  have h1 : ∑ i, (if x i = z then (1 : ℝ) else 0) * y i =
      ((Finset.univ.filter fun i => x i = z ∧ y i = 1).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x i = z <;> rcases hy i with h | h <;> simp [h, hx]
  have h2 : ∑ i, (if x i = z then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun i => x i = z).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [similarityFrequency, h1, h2]

/-- The vertices of a simplex with at least three states are not collinear. -/
theorem vertices_not_collinear [Fintype W] [DecidableEq W] (hW : 3 ≤ Fintype.card W) :
    ¬ Collinear ℝ (Set.range fun v : W => fun w : W => if w = v then (1 : ℝ) else 0) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hW
  intro h
  rw [collinear_iff_of_mem (Set.mem_range_self a)] at h
  obtain ⟨d, hd⟩ := h
  obtain ⟨k, hk⟩ := hd _ (Set.mem_range_self b)
  obtain ⟨m, hm⟩ := hd _ (Set.mem_range_self c)
  have e1 : k * d b = 1 := by simpa [hab.symm] using (congrFun hk b).symm
  have e2 : k * d c = 0 := by simpa [hac.symm, hbc.symm] using (congrFun hk c).symm
  have e3 : m * d b = 0 := by simpa [hab.symm, hbc] using (congrFun hm b).symm
  have e4 : m * d c = 1 := by simpa [hac.symm] using (congrFun hm c).symm
  have e5 : (k * d b) * (m * d c) = (k * d c) * (m * d b) := by ring
  rw [e1, e2, e3, e4] at e5
  norm_num at e5

/-- **From formula (∗) to formula (28)** (Gilboa, p. 256). A case consists of characteristics and an
outcome. Add to the conditions of Theorem 11 that a single case gives probability one to its own
outcome, and that two cases with the same characteristics and different outcomes count equally.
Together they hold if and only if beliefs are similarity-weighted frequencies, with a similarity
that depends on the characteristics only. -/
theorem claim_20_3_similarity_frequencies [Fintype W] [DecidableEq W] [Nonempty Z]
    (hW : 3 ≤ Fintype.card W) (p : CaseSeq 1 (Z × W) → ProbVector W) :
    (Invariance p ∧ Concatenation (fun D => (p D : W → ℝ)) ∧
      ¬ Collinear ℝ (Set.range fun D => (p D : W → ℝ)) ∧
      (∀ (c : Z × W) (w : W), (p ⟨[c], by simp⟩ : W → ℝ) w = if w = c.2 then 1 else 0) ∧
      ∀ (x : Z) (v w : W), v ≠ w → (p ⟨[(x, v), (x, w)], by simp⟩ : W → ℝ) v = 1 / 2) ↔
      ∃ s : Z → ℝ, (∀ x, 0 < s x) ∧ ∀ (D : CaseSeq 1 (Z × W)) (w : W), (p D : W → ℝ) w =
        (D.1.map fun c => s c.1 * if w = c.2 then 1 else 0).sum /
          (D.1.map fun c => s c.1).sum := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨q, s, _, hs, h⟩ := (theorem_11 p).mp ⟨h1, h2, h3⟩
    have hq : ∀ c w, (q c).1 w = if w = c.2 then 1 else 0 := by
      intro c w
      rw [← h4 c w, h]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [mul_div_cancel_left₀ _ (hs c).ne']
    have hpair : ∀ x v w, s (x, v) = s (x, w) := by
      intro x v w
      by_cases hvw : v = w
      · rw [hvw]
      · have h6 := h5 x v w hvw
        rw [h] at h6
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hq,
          hvw, ↓reduceIte, mul_one, mul_zero] at h6
        have h7 := add_pos (hs (x, v)) (hs (x, w))
        rw [div_eq_div_iff h7.ne' (by norm_num)] at h6
        linarith
    have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    refine ⟨fun x => s (x, v₀), fun x => hs _, fun D w => ?_⟩
    rw [h]
    simp only [hq]
    have h8 : ∀ c : Z × W, s c = s (c.1, v₀) := fun c => hpair c.1 c.2 v₀
    rw [List.map_congr_left fun c _ => by rw [h8 c], List.map_congr_left fun c _ => h8 c]
  · rintro ⟨s, hs, h⟩
    let q : Z × W → ProbVector W := fun c =>
      ⟨fun w => if w = c.2 then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, by simp⟩
    obtain ⟨h1, h2, h3⟩ := (theorem_11 p).mpr ⟨q, fun c => s c.1, fun hc => by
      refine vertices_not_collinear hW (hc.subset ?_)
      rintro _ ⟨v, rfl⟩
      exact ⟨(Classical.arbitrary Z, v), rfl⟩, fun c => hs _, h⟩
    refine ⟨h1, h2, h3, fun c w => ?_, fun x v w hvw => ?_⟩
    · rw [h]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [mul_div_cancel_left₀ _ (hs _).ne']
    · rw [h]
      have h6 := (hs x).ne'
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hvw,
        ↓reduceIte, mul_one, mul_zero]
      field_simp
      norm_num

/-- Beliefs with the properties of `claim_20_3_similarity_frequencies` exist for every positive
similarity function on the characteristics. -/
theorem claim_20_3_similarity_frequencies_instance [Fintype W] [DecidableEq W] {s : Z → ℝ}
    (hs : ∀ x, 0 < s x) :
    ∃ p : CaseSeq 1 (Z × W) → ProbVector W, ∀ (D : CaseSeq 1 (Z × W)) (w : W),
      (p D : W → ℝ) w = (D.1.map fun c => s c.1 * if w = c.2 then 1 else 0).sum /
        (D.1.map fun c => s c.1).sum :=
  similarity_beliefs_exist (s := fun c : Z × W => s c.1) (fun c => hs c.1) fun c =>
    ⟨fun w => if w = c.2 then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, by simp⟩

/-- For two outcomes coded by zero and one, the similarity-weighted frequencies of the previous
theorem are formula (28). -/
theorem claim_20_3_formula_28 {n : ℕ} (s : Z → Z → ℝ) (z : Z) (x : Fin n → Z) (y : Fin n → Bool) :
    ((List.ofFn fun i => (x i, y i)).map fun c => s c.1 z * if true = c.2 then 1 else 0).sum /
        ((List.ofFn fun i => (x i, y i)).map fun c => s c.1 z).sum =
      similarityFrequency s x (fun i => if y i = true then 1 else 0) z := by
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, similarityFrequency, eq_comm]

/-- **Segments go to segments** (Gilboa, p. 256). A map that divides a linear map by a positive
linear functional sends the segment between two points onto the segment between their images. -/
theorem claim_20_3_projective {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] (L : V →ₗ[ℝ] ℝ) (F : V →ₗ[ℝ] E) {x y : V} (hx : 0 < L x) (hy : 0 < L y) :
    (fun v => (L v)⁻¹ • F v) '' segment ℝ x y =
      segment ℝ ((L x)⁻¹ • F x) ((L y)⁻¹ • F y) := by
  ext e
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    have h1 : 0 < a * L x + b * L y := by
      rcases ha.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
      · rw [← h, zero_mul, zero_add]
        exact mul_pos (by linarith) hy
    refine ⟨a * L x / (a * L x + b * L y), b * L y / (a * L x + b * L y),
      div_nonneg (mul_nonneg ha hx.le) h1.le, div_nonneg (mul_nonneg hb hy.le) h1.le, ?_, ?_⟩
    · rw [← add_div, div_self h1.ne']
    · simp only [map_add, map_smul, smul_eq_mul, smul_add, smul_smul]
      congr 2
      · field_simp
      · field_simp
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : 0 < a / L x + b / L y := by
      rcases ha.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (div_pos h hx) (div_nonneg hb hy.le)
      · rw [← h, zero_div, zero_add]
        exact div_pos (by linarith) hy
    refine ⟨(a / L x / (a / L x + b / L y)) • x + (b / L y / (a / L x + b / L y)) • y,
      ⟨_, _, div_nonneg (div_nonneg ha hx.le) h1.le, div_nonneg (div_nonneg hb hy.le) h1.le, ?_,
        rfl⟩, ?_⟩
    · rw [← add_div, div_self h1.ne']
    · have h2 : L ((a / L x / (a / L x + b / L y)) • x + (b / L y / (a / L x + b / L y)) • y) =
          (a / L x + b / L y)⁻¹ := by
        simp only [map_add, map_smul, smul_eq_mul]
        have h3 : a / L x / (a / L x + b / L y) * L x + b / L y / (a / L x + b / L y) * L y =
            (a + b) / (a / L x + b / L y) := by
          field_simp
        rw [h3, hab, one_div]
      change (L _)⁻¹ • F _ = _
      rw [h2, inv_inv]
      simp only [map_add, map_smul, smul_add, smul_smul]
      rw [mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ h1.ne', div_eq_mul_inv, div_eq_mul_inv]

/-- The belief given real weights on the cases, which extends formula (∗) to the convex set of
weighted databases. -/
noncomputable def weightedBelief {C E : Type*} [AddCommGroup E] [Module ℝ E] (s : C → ℝ)
    (q : C → E) (w : C →₀ ℝ) : E :=
  (Finsupp.linearCombination ℝ s w)⁻¹ • Finsupp.linearCombination ℝ (fun c => s c • q c) w

/-- Formula (∗) is the belief given the number of occurrences of each case. -/
theorem weightedBelief_database {C E : Type*} [AddCommGroup E] [Module ℝ E] (s : C → ℝ)
    (q : C → E) (l : List C) :
    weightedBelief s q (l.map fun c => Finsupp.single c (1 : ℝ)).sum = similarityAverage s q l := by
  simp only [weightedBelief, similarityAverage, map_list_sum, List.map_map, Function.comp_def,
    Finsupp.linearCombination_single, one_smul]

/-- **Formula (∗) is a projective map** (Gilboa, p. 256): it sends the segment between two weighted
databases onto the segment between the beliefs given each of them. -/
theorem claim_20_3_segments {C E : Type*} [AddCommGroup E] [Module ℝ E] {s : C → ℝ}
    (hs : ∀ c, 0 < s c) (q : C → E) {w u : C →₀ ℝ} (hw : ∀ c, 0 ≤ w c) (hw0 : w ≠ 0)
    (hu : ∀ c, 0 ≤ u c) (hu0 : u ≠ 0) :
    weightedBelief s q '' segment ℝ w u =
      segment ℝ (weightedBelief s q w) (weightedBelief s q u) := by
  have hpos : ∀ w : C →₀ ℝ, (∀ c, 0 ≤ w c) → w ≠ 0 → 0 < Finsupp.linearCombination ℝ s w := by
    intro w hw h0
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_pos (fun c hc => ?_) (Finsupp.support_nonempty_iff.mpr h0)
    exact mul_pos ((hw c).lt_of_ne (Finsupp.mem_support_iff.mp hc).symm) (hs c)
  exact claim_20_3_projective _ _ (hpos w hw hw0) (hpos u hu hu0)

/-- Projection of a vector from the origin onto the hyperplane that contains the simplex. -/
noncomputable def radialProjection [Fintype W] (x : W → ℝ) : W → ℝ := (∑ w, x w)⁻¹ • x

/-- **Frequencies viewed in perspective** (Gilboa, pp. 256-257). Stretch the vector of each case by
its similarity. Seen from the origin, each stretched vector appears at the vector of its case, and
the simple average of the stretched vectors appears at the similarity-weighted average. -/
theorem claim_20_3_perspective [Fintype W] {C : Type*} {s : C → ℝ} (hs : ∀ c, 0 < s c)
    (q : C → ProbVector W) {l : List C} (hl : l ≠ []) :
    (∀ c, radialProjection (s c • (q c).1) = (q c).1) ∧
      radialProjection ((1 / (l.length : ℝ)) • (l.map fun c => s c • (q c).1).sum) =
        similarityAverage s (fun c => (q c).1) l := by
  constructor
  · intro c
    have h1 : ∑ w, (s c • (q c).1) w = s c := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (q c).2.2, mul_one]
    rw [radialProjection, h1, smul_smul, inv_mul_cancel₀ (hs c).ne', one_smul]
  · have h1 : ∀ l : List C, ∑ w, (l.map fun c => s c • (q c).1).sum w = (l.map s).sum := by
      intro l
      induction l with
      | nil => simp
      | cons c l ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, Finset.sum_add_distrib, ih,
          Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (q c).2.2, mul_one]
    have h2 : (0 : ℝ) < 1 / l.length :=
      one_div_pos.mpr (Nat.cast_pos.mpr (List.length_pos_iff.mpr hl))
    have h3 : ∑ w, ((1 / (l.length : ℝ)) • (l.map fun c => s c • (q c).1).sum) w =
        1 / (l.length : ℝ) * (l.map s).sum := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1]
    rw [radialProjection, h3, smul_smul, similarityAverage, mul_inv, mul_right_comm,
      inv_mul_cancel₀ h2.ne', one_mul]

end Gilboa.CaseBased

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Empirical similarity

Gilboa, section 20.4 (pp. 257-259). The empirical similarity is the member of a parametrised family
of similarity functions that gives the best predictions of each case in the database from the
others. The text says that the minimising vector of weights is well defined. For its own example,
the exponential of a weighted Euclidean distance, a minimiser over all nonnegative weights need not
exist; it exists over every nonempty compact set of weights. The module also shows that prediction
with a similarity function learned from the data violates the Concatenation axiom.
-/

namespace Gilboa.CaseBased

/-- The weighted Euclidean distance (Gilboa, p. 258). -/
noncomputable def weightedDistance {m : ℕ} (w : Fin m → ℝ) (x x' : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ j, w j * (x j - x' j) ^ 2)

/-- The similarity function with weights `w` (Gilboa, p. 258). -/
noncomputable def exponentialSimilarity {m : ℕ} (w : Fin m → ℝ) (x x' : Fin m → ℝ) : ℝ :=
  Real.exp (-weightedDistance w x x')

/-- The prediction of one case in the database from the other cases (Gilboa, p. 258). -/
noncomputable def leaveOneOut {n m : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → ℝ) (w : Fin m → ℝ)
    (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, exponentialSimilarity w (x j) (x i) * y j) /
    ∑ j ∈ Finset.univ.erase i, exponentialSimilarity w (x j) (x i)

/-- The sum of squared errors of these predictions (Gilboa, p. 258). -/
noncomputable def similaritySSE {n m : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → ℝ)
    (w : Fin m → ℝ) : ℝ :=
  ∑ i, (y i - leaveOneOut x y w i) ^ 2

/-- With at least two cases the sum of squared errors is a continuous function of the weights. -/
theorem similaritySSE_continuous {n m : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin m → ℝ) (y : Fin n → ℝ) :
    Continuous (similaritySSE x y) := by
  have h1 : ∀ i j, Continuous fun w : Fin m → ℝ => exponentialSimilarity w (x j) (x i) := by
    intro i j
    unfold exponentialSimilarity weightedDistance
    fun_prop
  refine continuous_finsetSum _ fun i _ => (continuous_const.sub (Continuous.div ?_ ?_ ?_)).pow 2
  · exact continuous_finsetSum _ fun j _ => (h1 i j).mul continuous_const
  · exact continuous_finsetSum _ fun j _ => h1 i j
  · intro w
    refine (Finset.sum_pos (fun j _ => Real.exp_pos _) ?_).ne'
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega

/-- **The empirical similarity exists on compact sets of weights.** With at least two cases the sum
of squared errors has a minimiser over every nonempty compact set, for instance over all weights
between zero and a fixed bound. -/
theorem claim_20_4_minimizer_compact {n m : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin m → ℝ)
    (y : Fin n → ℝ) {K : Set (Fin m → ℝ)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ w ∈ K, ∀ u ∈ K, similaritySSE x y w ≤ similaritySSE x y u := by
  obtain ⟨w, hw, h⟩ := hK.exists_isMinOn hne (similaritySSE_continuous hn x y).continuousOn
  exact ⟨w, hw, fun u hu => h hu⟩

/-- Four cases with one characteristic: two copies of each of two points. -/
def twinPoints (i : Fin 4) (_ : Fin 1) : ℝ := ![0, 0, 1, 1] i

/-- The outcome of each case equals its characteristic. -/
def twinOutcomes (i : Fin 4) : ℝ := ![0, 0, 1, 1] i

/-- The sum of squared errors in the example with twins. -/
theorem twin_sse (w : Fin 1 → ℝ) : similaritySSE twinPoints twinOutcomes w =
    4 * (2 * Real.exp (-Real.sqrt (w 0)) / (1 + 2 * Real.exp (-Real.sqrt (w 0)))) ^ 2 := by
  have hs : ∀ i j : Fin 4, exponentialSimilarity w (twinPoints j) (twinPoints i) =
      if twinPoints j 0 = twinPoints i 0 then 1 else Real.exp (-Real.sqrt (w 0)) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [exponentialSimilarity, weightedDistance, twinPoints]
  have he : ∀ i : Fin 4, ∀ f : Fin 4 → ℝ,
      ∑ j ∈ Finset.univ.erase i, f j = (∑ j, f j) - f i := by
    intro i f
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)]
    ring
  have h0 := Real.exp_pos (-Real.sqrt (w 0))
  set e := Real.exp (-Real.sqrt (w 0)) with hedef
  have h1 : 1 + 2 * e ≠ 0 := by positivity
  simp only [similaritySSE, leaveOneOut, he, hs, Fin.sum_univ_four, twinPoints, twinOutcomes,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  rw [show 2 + e + e - 1 = 1 + 2 * e by ring, show e + e + 1 = 1 + 2 * e by ring]
  field_simp
  ring

/-- **A best similarity function need not exist** (Gilboa, p. 258). In the example with twins a
larger weight always gives smaller errors, so no vector of nonnegative weights minimises the sum
of squared errors. -/
theorem claim_20_4_minimizer_printed_false :
    ¬ ∃ w : Fin 1 → ℝ, (∀ j, 0 ≤ w j) ∧
      ∀ u : Fin 1 → ℝ, (∀ j, 0 ≤ u j) →
        similaritySSE twinPoints twinOutcomes w ≤ similaritySSE twinPoints twinOutcomes u := by
  rintro ⟨w, hw, h⟩
  have h1 := h (fun j => w j + 1) fun j => by linarith [hw j]
  rw [twin_sse, twin_sse] at h1
  have h2 : Real.exp (-Real.sqrt (w 0 + 1)) < Real.exp (-Real.sqrt (w 0)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg (Real.sqrt_lt_sqrt (hw 0) (by linarith)))
  have h3 := Real.exp_pos (-Real.sqrt (w 0 + 1))
  set a := Real.exp (-Real.sqrt (w 0))
  set b := Real.exp (-Real.sqrt (w 0 + 1))
  have h4 : 2 * b / (1 + 2 * b) < 2 * a / (1 + 2 * a) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h5 : 0 ≤ 2 * b / (1 + 2 * b) := by positivity
  nlinarith [mul_self_lt_mul_self h5 h4]

/-- The predicted probability of the outcome `true` for a new case, with the feature learned from
the database as in `learnedRanking`. -/
noncomputable def learnedProbability (I : Database FeatureCase) : ℝ :=
  featureVotes (learnedFeature I) true I /
    (featureVotes (learnedFeature I) true I + featureVotes (learnedFeature I) false I)

/-- **Learning the similarity function violates Concatenation** (Gilboa, p. 259). Two databases
each give probability one to an outcome, and their union gives it probability one third, which is
not between the two. -/
theorem claim_20_4_learned_similarity :
    learnedProbability learnedFirst = 1 ∧ learnedProbability learnedSecond = 1 ∧
      learnedProbability (learnedFirst + learnedSecond) = 1 / 3 ∧
        ¬ ∃ l : ℝ, 0 < l ∧ l < 1 ∧ learnedProbability (learnedFirst + learnedSecond) =
          l * learnedProbability learnedFirst + (1 - l) * learnedProbability learnedSecond := by
  obtain ⟨h1, h2, h3⟩ := learnedFeature_values
  have e1 : learnedProbability learnedFirst = 1 := by
    rw [learnedProbability, h1]
    norm_num [featureVotes, learnedFirst, caseFeature]
  have e2 : learnedProbability learnedSecond = 1 := by
    rw [learnedProbability, h2]
    norm_num [featureVotes, learnedSecond, caseFeature]
  have e3 : learnedProbability (learnedFirst + learnedSecond) = 1 / 3 := by
    rw [learnedProbability, h3]
    norm_num [featureVotes, learnedFirst, learnedSecond, caseFeature]
  refine ⟨e1, e2, e3, ?_⟩
  rintro ⟨l, _, _, h⟩
  rw [e1, e2, e3] at h
  linarith

end Gilboa.CaseBased

set_option linter.style.longLine false
#print axioms Gilboa.CaseBased.Database
#print axioms Gilboa.CaseBased.RankingFamily
#print axioms Gilboa.CaseBased.StrictAt
#print axioms Gilboa.CaseBased.OrderAxiom
#print axioms Gilboa.CaseBased.CombinationAxiom
#print axioms Gilboa.CaseBased.ArchimedeanAxiom
#print axioms Gilboa.CaseBased.DiversityAxiom
#print axioms Gilboa.CaseBased.Diversified
#print axioms Gilboa.CaseBased.total
#print axioms Gilboa.CaseBased.RepresentsRankings
#print axioms Gilboa.CaseBased.matrixRanking
#print axioms Gilboa.CaseBased.claim_19_1_finite_sum_iff
#print axioms Gilboa.CaseBased.total_zero
#print axioms Gilboa.CaseBased.total_add
#print axioms Gilboa.CaseBased.total_nsmul
#print axioms Gilboa.CaseBased.total_single
#print axioms Gilboa.CaseBased.total_sub_fun
#print axioms Gilboa.CaseBased.total_add_fun
#print axioms Gilboa.CaseBased.total_const_mul
#print axioms Gilboa.CaseBased.total_mono
#print axioms Gilboa.CaseBased.total_eq_sum
#print axioms Gilboa.CaseBased.strictAt_iff
#print axioms Gilboa.CaseBased.represents_matrixRanking
#print axioms Gilboa.CaseBased.claim_19_1_order
#print axioms Gilboa.CaseBased.claim_19_1_combination
#print axioms Gilboa.CaseBased.claim_19_1_archimedean
#print axioms Gilboa.CaseBased.archimedean_iff_allow_zero
#print axioms Gilboa.CaseBased.countVector
#print axioms Gilboa.CaseBased.countVector_apply
#print axioms Gilboa.CaseBased.claim_19_1_union
#print axioms Gilboa.CaseBased.total_countVector
#print axioms Gilboa.CaseBased.countVector_surjective
#print axioms Gilboa.CaseBased.realVec
#print axioms Gilboa.CaseBased.realTotal
#print axioms Gilboa.CaseBased.realVec_apply
#print axioms Gilboa.CaseBased.realTotal_realVec
#print axioms Gilboa.CaseBased.realTotal_apply
#print axioms Gilboa.CaseBased.realTotal_single
#print axioms Gilboa.CaseBased.realVec_nonneg
#print axioms Gilboa.CaseBased.realTotal_of_linear
#print axioms Gilboa.CaseBased.floorVec
#print axioms Gilboa.CaseBased.floorVec_tendsto
#print axioms Gilboa.CaseBased.exists_database_pos
#print axioms Gilboa.CaseBased.database_alternative
#print axioms Gilboa.CaseBased.ListDiversity
#print axioms Gilboa.CaseBased.strictAt_trans
#print axioms Gilboa.CaseBased.diversity_exists_notMem
#print axioms Gilboa.CaseBased.diversity_extend
#print axioms Gilboa.CaseBased.listDiversity_of_diversity
#print axioms Gilboa.CaseBased.diversity_of_listDiversity
#print axioms Gilboa.CaseBased.diversity_sign_pattern
#print axioms Gilboa.CaseBased.diversified_of_listDiversity
#print axioms Gilboa.CaseBased.diversified_two
#print axioms Gilboa.CaseBased.listDiversity_of_diversified
#print axioms Gilboa.CaseBased.claim_19_1_diversity_iff
#print axioms Gilboa.CaseBased.RepresentsPair
#print axioms Gilboa.CaseBased.strictAt_of_not
#print axioms Gilboa.CaseBased.pair_zero
#print axioms Gilboa.CaseBased.pair_nsmul
#print axioms Gilboa.CaseBased.pair_nsmul_strict
#print axioms Gilboa.CaseBased.pair_sum
#print axioms Gilboa.CaseBased.pair_no_relation
#print axioms Gilboa.CaseBased.pair_exists
#print axioms Gilboa.CaseBased.pair_strict
#print axioms Gilboa.CaseBased.pair_neg
#print axioms Gilboa.CaseBased.pair_smul
#print axioms Gilboa.CaseBased.total_sign_unique
#print axioms Gilboa.CaseBased.pair_unique
#print axioms Gilboa.CaseBased.triple_real_nonneg
#print axioms Gilboa.CaseBased.triple_real_surjective
#print axioms Gilboa.CaseBased.triple_combination
#print axioms Gilboa.CaseBased.pair_strict_rev
#print axioms Gilboa.CaseBased.triple_pairs
#print axioms Gilboa.CaseBased.pairs_independent
#print axioms Gilboa.CaseBased.representation_exists
#print axioms Gilboa.CaseBased.theorem_10
#print axioms Gilboa.CaseBased.theorem_10_unique
#print axioms Gilboa.CaseBased.thresholdSign
#print axioms Gilboa.CaseBased.thresholdValue
#print axioms Gilboa.CaseBased.thresholdMargin
#print axioms Gilboa.CaseBased.thresholdRanking
#print axioms Gilboa.CaseBased.thresholdMargin_symm
#print axioms Gilboa.CaseBased.thresholdMargin_add
#print axioms Gilboa.CaseBased.thresholdMargin_nsmul
#print axioms Gilboa.CaseBased.thresholdRanking_strict
#print axioms Gilboa.CaseBased.thresholdRanking_order
#print axioms Gilboa.CaseBased.thresholdRanking_combination
#print axioms Gilboa.CaseBased.thresholdRanking_archimedean
#print axioms Gilboa.CaseBased.claim_19_1_diversity_needed
#print axioms Gilboa.CaseBased.frequencyMatrix
#print axioms Gilboa.CaseBased.relativeFrequency
#print axioms Gilboa.CaseBased.total_frequencyMatrix
#print axioms Gilboa.CaseBased.claim_19_2_empirical_frequency
#print axioms Gilboa.CaseBased.frequencyMatrix_diversified
#print axioms Gilboa.CaseBased.claim_19_2_empirical_frequency_axioms
#print axioms Gilboa.CaseBased.classIndex
#print axioms Gilboa.CaseBased.classMatrix
#print axioms Gilboa.CaseBased.claim_19_2_kernel_classification
#print axioms Gilboa.CaseBased.claim_19_2_classification_argmax
#print axioms Gilboa.CaseBased.claim_19_2_classification_diversity
#print axioms Gilboa.CaseBased.likelihood
#print axioms Gilboa.CaseBased.likelihoodRanking
#print axioms Gilboa.CaseBased.likelihood_countVector
#print axioms Gilboa.CaseBased.claim_19_2_maximum_likelihood
#print axioms Gilboa.CaseBased.claim_19_2_likelihood_axioms
#print axioms Gilboa.CaseBased.peakedModel
#print axioms Gilboa.CaseBased.peakedModel_distribution
#print axioms Gilboa.CaseBased.claim_19_2_likelihood_diverse
#print axioms Gilboa.CaseBased.excludingModel
#print axioms Gilboa.CaseBased.excludingModel_distribution
#print axioms Gilboa.CaseBased.claim_19_2_likelihood_zero_density
#print axioms Gilboa.CaseBased.IsKernel
#print axioms Gilboa.CaseBased.IsKernel.mk
#print axioms Gilboa.CaseBased.IsKernel.nonneg
#print axioms Gilboa.CaseBased.IsKernel.integrable
#print axioms Gilboa.CaseBased.IsKernel.integral_one
#print axioms Gilboa.CaseBased.kernelDensity
#print axioms Gilboa.CaseBased.claim_19_2_kernel_density
#print axioms Gilboa.CaseBased.claim_19_2_kernel_estimation
#print axioms Gilboa.CaseBased.claim_19_2_kernel_axioms
#print axioms Gilboa.CaseBased.blindKernel
#print axioms Gilboa.CaseBased.blindKernel_isKernel
#print axioms Gilboa.CaseBased.claim_19_2_kernel_axioms_printed_false
#print axioms Gilboa.CaseBased.claim_19_2_kernel_diversity
#print axioms Gilboa.CaseBased.gaussianKernel
#print axioms Gilboa.CaseBased.gaussianKernel_isKernel
#print axioms Gilboa.CaseBased.gaussianKernel_symm
#print axioms Gilboa.CaseBased.exp_not_combination
#print axioms Gilboa.CaseBased.gaussianKernel_factor
#print axioms Gilboa.CaseBased.claim_19_2_gaussian_kernel
#print axioms Gilboa.CaseBased.claim_19_2_likelihood_axioms_printed_false
#print axioms Gilboa.CaseBased.swapOutcome
#print axioms Gilboa.CaseBased.outcomeWeight
#print axioms Gilboa.CaseBased.claim_19_3_physician
#print axioms Gilboa.CaseBased.claim_19_3_physician_instance
#print axioms Gilboa.CaseBased.claim_19_3_physician_needs_symmetry
#print axioms Gilboa.CaseBased.trendIndex
#print axioms Gilboa.CaseBased.trendRanking
#print axioms Gilboa.CaseBased.claim_19_4_trend
#print axioms Gilboa.CaseBased.FeatureCase
#print axioms Gilboa.CaseBased.caseFeature
#print axioms Gilboa.CaseBased.featureFit
#print axioms Gilboa.CaseBased.featureVotes
#print axioms Gilboa.CaseBased.learnedFeature
#print axioms Gilboa.CaseBased.learnedRanking
#print axioms Gilboa.CaseBased.claim_19_4_fixed_similarity
#print axioms Gilboa.CaseBased.learnedFirst
#print axioms Gilboa.CaseBased.learnedSecond
#print axioms Gilboa.CaseBased.learnedFeature_values
#print axioms Gilboa.CaseBased.claim_19_4_learned_similarity
#print axioms Gilboa.CaseBased.BetweenMap
#print axioms Gilboa.CaseBased.RatioOf
#print axioms Gilboa.CaseBased.OffLine
#print axioms Gilboa.CaseBased.IsWeight
#print axioms Gilboa.CaseBased.IsWeight.mk
#print axioms Gilboa.CaseBased.IsWeight.pos
#print axioms Gilboa.CaseBased.IsWeight.add
#print axioms Gilboa.CaseBased.IsWeight.avg
#print axioms Gilboa.CaseBased.ratio_exists
#print axioms Gilboa.CaseBased.ratio_unique
#print axioms Gilboa.CaseBased.ratio_symm
#print axioms Gilboa.CaseBased.OffLine.ne
#print axioms Gilboa.CaseBased.OffLine.swap
#print axioms Gilboa.CaseBased.OffLine.comm
#print axioms Gilboa.CaseBased.offLine_exists
#print axioms Gilboa.CaseBased.ratio_rules
#print axioms Gilboa.CaseBased.ratio_mul
#print axioms Gilboa.CaseBased.weight_exists
#print axioms Gilboa.CaseBased.isWeight_exists
#print axioms Gilboa.CaseBased.IsWeight.ratio
#print axioms Gilboa.CaseBased.isWeight_unique
#print axioms Gilboa.CaseBased.CaseSeq
#print axioms Gilboa.CaseBased.seqOf
#print axioms Gilboa.CaseBased.concatSeq
#print axioms Gilboa.CaseBased.Invariance
#print axioms Gilboa.CaseBased.Concatenation
#print axioms Gilboa.CaseBased.similarityAverage
#print axioms Gilboa.CaseBased.invariance_iff_perm
#print axioms Gilboa.CaseBased.longMultisets
#print axioms Gilboa.CaseBased.seqMap
#print axioms Gilboa.CaseBased.seqMultiset
#print axioms Gilboa.CaseBased.seqMap_seqMultiset
#print axioms Gilboa.CaseBased.seqMap_between
#print axioms Gilboa.CaseBased.repeatSeq
#print axioms Gilboa.CaseBased.similarity_exists
#print axioms Gilboa.CaseBased.similarity_sum_pos
#print axioms Gilboa.CaseBased.caseSeq_ne_nil
#print axioms Gilboa.CaseBased.claim_20_3_replications
#print axioms Gilboa.CaseBased.similarity_invariance
#print axioms Gilboa.CaseBased.similarity_concatenation
#print axioms Gilboa.CaseBased.similarity_collinear
#print axioms Gilboa.CaseBased.theorem_11_general
#print axioms Gilboa.CaseBased.theorem_11_general_unique
#print axioms Gilboa.CaseBased.ProbVector
#print axioms Gilboa.CaseBased.similarityAverage_apply
#print axioms Gilboa.CaseBased.theorem_11
#print axioms Gilboa.CaseBased.theorem_11_unique
#print axioms Gilboa.CaseBased.claim_20_3_measurable_states
#print axioms Gilboa.CaseBased.claim_20_3_many_cases
#print axioms Gilboa.CaseBased.expectedPayoff
#print axioms Gilboa.CaseBased.expectedPayoff_sub
#print axioms Gilboa.CaseBased.expectedPayoff_indicator
#print axioms Gilboa.CaseBased.PreservesPreference
#print axioms Gilboa.CaseBased.claim_20_3_separation
#print axioms Gilboa.CaseBased.claim_20_3_concatenation_behavioural
#print axioms Gilboa.CaseBased.claim_20_3_three_states
#print axioms Gilboa.CaseBased.trueShare
#print axioms Gilboa.CaseBased.trueShare_mem
#print axioms Gilboa.CaseBased.squareBelief
#print axioms Gilboa.CaseBased.claim_20_3_two_states_fail
#print axioms Gilboa.CaseBased.timeStamp
#print axioms Gilboa.CaseBased.claim_20_3_time_stamp
#print axioms Gilboa.CaseBased.similarity_beliefs_exist
#print axioms Gilboa.CaseBased.theorem_11_instance
#print axioms Gilboa.CaseBased.similarityFrequency
#print axioms Gilboa.CaseBased.claim_20_1_probability
#print axioms Gilboa.CaseBased.claim_20_2_constant
#print axioms Gilboa.CaseBased.claim_20_2_indicator
#print axioms Gilboa.CaseBased.vertices_not_collinear
#print axioms Gilboa.CaseBased.claim_20_3_similarity_frequencies
#print axioms Gilboa.CaseBased.claim_20_3_similarity_frequencies_instance
#print axioms Gilboa.CaseBased.claim_20_3_formula_28
#print axioms Gilboa.CaseBased.claim_20_3_projective
#print axioms Gilboa.CaseBased.weightedBelief
#print axioms Gilboa.CaseBased.weightedBelief_database
#print axioms Gilboa.CaseBased.claim_20_3_segments
#print axioms Gilboa.CaseBased.radialProjection
#print axioms Gilboa.CaseBased.claim_20_3_perspective
#print axioms Gilboa.CaseBased.weightedDistance
#print axioms Gilboa.CaseBased.exponentialSimilarity
#print axioms Gilboa.CaseBased.leaveOneOut
#print axioms Gilboa.CaseBased.similaritySSE
#print axioms Gilboa.CaseBased.similaritySSE_continuous
#print axioms Gilboa.CaseBased.claim_20_4_minimizer_compact
#print axioms Gilboa.CaseBased.twinPoints
#print axioms Gilboa.CaseBased.twinOutcomes
#print axioms Gilboa.CaseBased.twin_sse
#print axioms Gilboa.CaseBased.claim_20_4_minimizer_printed_false
#print axioms Gilboa.CaseBased.learnedProbability
#print axioms Gilboa.CaseBased.claim_20_4_learned_similarity
