/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.LinearAlternative
import CEDemandProduction.CostMinimization
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Profit maximization

Chambers and Echenique, *Revealed Preference Theory*, §6.2 (pp. 87-90): production datasets,
rationalization by a production set, Theorem 6.4, Corollary 6.5, the lower and upper production
sets with Theorem 6.6, constant returns to scale with Theorem 6.7, and Remark 6.8.

The numbered results are stated for any set of observations, finite or not, which is the content of
Remark 6.8. The book's closed production set is the convex and comprehensive hull of the observed
vectors. That hull is closed for finitely many observations, `claim_6_2_hull_closed`, but not in
general, `remark_6_8_lower_not_closed`; the upper production set is closed in every case and is
used in the proofs.
-/

namespace CE.DemandProduction

open CE.Foundations

/-- A **production dataset** (Chambers-Echenique, p. 87): net production vectors `y k`, negative
entries being inputs, and strictly positive prices `p k`. -/
structure ProductionData (κ ι : Type*) where
  /-- the observed net production vectors -/
  y : κ → ι → ℝ
  /-- the observed prices -/
  p : κ → ι → ℝ
  price_pos : ∀ k i, 0 < p k i

/-- `Y` exhibits **constant returns to scale**, p. 90. -/
def ConstantReturns {ι : Type*} (Y : Set (ι → ℝ)) : Prop :=
  ∀ y ∈ Y, ∀ c : ℝ, 0 ≤ c → c • y ∈ Y

/-! ### The convex and comprehensive hull -/

/-- The **convex and comprehensive hull** of a set of production vectors, p. 88. "Comprehensive" is
Mathlib's `IsLowerSet`. -/
def comprehensiveHull {ι : Type*} (S : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | ∃ w ∈ convexHull ℝ S, y ≤ w}

/-- The hull is the smallest convex and comprehensive set containing `S`, footnote 1, p. 88. -/
theorem claim_6_2_hull_least {ι : Type*} (S : Set (ι → ℝ)) :
    IsLeast {Y | Convex ℝ Y ∧ IsLowerSet Y ∧ S ⊆ Y} (comprehensiveHull S) := by
  refine ⟨⟨?_, ?_, fun y hy => ⟨y, subset_convexHull ℝ S hy, le_rfl⟩⟩, ?_⟩
  · rintro x ⟨u, hu, hxu⟩ y ⟨w, hw, hyw⟩ a b ha hb hab
    exact ⟨a • u + b • w, convex_convexHull ℝ S hu hw ha hb hab,
      add_le_add (smul_le_smul_of_nonneg_left hxu ha) (smul_le_smul_of_nonneg_left hyw hb)⟩
  · rintro x y hyx ⟨w, hw, hxw⟩
    exact ⟨w, hw, hyx.trans hxw⟩
  · rintro Y ⟨h1, h2, h3⟩ y ⟨w, hw, hyw⟩
    exact h2 hyw (convexHull_min h3 h1 hw)

/-- The hull of finitely many vectors consists of the vectors below a convex combination of them,
the "easy set-theoretic argument" of p. 88. -/
theorem claim_6_2_hull_mem_iff {κ ι : Type*} [Fintype κ] (v : κ → ι → ℝ) (y : ι → ℝ) :
    y ∈ comprehensiveHull (Set.range v) ↔
      ∃ w : κ → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ y ≤ ∑ k, w k • v k := by
  classical
  constructor
  · rintro ⟨z, hz, hyz⟩
    have hsub : convexHull ℝ (Set.range v) ⊆
        {z | ∃ w : κ → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ z = ∑ k, w k • v k} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨k, rfl⟩
        refine ⟨Pi.single k 1, fun j => ?_, by simp, ?_⟩
        · by_cases h : j = k
          · subst h
            simp
          · simp [h]
        · rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
          simp
      · rintro _ ⟨u, hu, hu1, rfl⟩ _ ⟨w, hw, hw1, rfl⟩ a b ha hb hab
        refine ⟨fun k => a * u k + b * w k, fun k => add_nonneg (mul_nonneg ha (hu k))
          (mul_nonneg hb (hw k)), ?_, ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu1, hw1, mul_one,
            mul_one, hab]
        · simp only [Finset.smul_sum, add_smul, Finset.sum_add_distrib, smul_smul]
    obtain ⟨w, h1, h2, rfl⟩ := hsub hz
    exact ⟨w, h1, h2, hyz⟩
  · rintro ⟨w, h1, h2, h3⟩
    exact ⟨_, (convex_convexHull ℝ _).sum_mem (fun k _ => h1 k) h2
      fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩, h3⟩

open scoped Pointwise in
/-- The hull of finitely many vectors is closed, p. 88. -/
theorem claim_6_2_hull_closed {ι : Type*} [Finite ι] {S : Set (ι → ℝ)} (hS : S.Finite) :
    IsClosed (comprehensiveHull S) := by
  have h : comprehensiveHull S = convexHull ℝ S + Set.Iic 0 := by
    ext y
    constructor
    · rintro ⟨w, hw, hyw⟩
      exact ⟨w, hw, y - w, sub_nonpos.2 hyw, by simp⟩
    · rintro ⟨w, hw, z, hz, rfl⟩
      exact ⟨w, hw, add_le_of_nonpos_right hz⟩
  rw [h]
  exact isClosed_Iic.add_left_of_isCompact (hS.isCompact_convexHull ℝ)

namespace ProductionData

variable {κ ι : Type*} [Fintype ι]

/-- The production set `Y` **rationalizes** the dataset (p. 87): every observed vector is feasible
and maximizes profit over `Y` at its own prices. -/
def Rationalizes (Y : Set (ι → ℝ)) (D : ProductionData κ ι) : Prop :=
  (∀ k, D.y k ∈ Y) ∧ ∀ k, ∀ y ∈ Y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.y k

/-- The dataset is **rationalizable**, p. 87. -/
def Rationalizable (D : ProductionData κ ι) : Prop := ∃ Y, D.Rationalizes Y

/-- The **weak axiom of production**, or of profit maximization, p. 88. -/
def ProfitAxiom (D : ProductionData κ ι) : Prop :=
  ∀ j k, D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k

/-- The **lower production set**, p. 88. -/
def lowerProduction (D : ProductionData κ ι) : Set (ι → ℝ) := comprehensiveHull (Set.range D.y)

/-- The **upper production set**, p. 89. -/
def upperProduction (D : ProductionData κ ι) : Set (ι → ℝ) :=
  {y | ∀ j, D.p j ⬝ᵥ y ≤ D.p j ⬝ᵥ D.y j}

/-- The observations selected by `e`. -/
def comp {κ' : Type*} (D : ProductionData κ ι) (e : κ' → κ) : ProductionData κ' ι where
  y := D.y ∘ e
  p := D.p ∘ e
  price_pos := fun _ => D.price_pos _

variable {D : ProductionData κ ι}

/-- Half-spaces `p · y ≤ c` with `p ≫ 0` are closed, convex and comprehensive, and so are their
intersections. -/
theorem halfspaces_spec {p : κ → ι → ℝ} (hp : ∀ k i, 0 < p k i) (c : κ → ℝ) :
    IsClosed {y | ∀ k, p k ⬝ᵥ y ≤ c k} ∧ Convex ℝ {y | ∀ k, p k ⬝ᵥ y ≤ c k} ∧
      IsLowerSet {y | ∀ k, p k ⬝ᵥ y ≤ c k} := by
  refine ⟨?_, fun x hx y hy a b ha hb hab k => ?_, fun x y hyx hx k =>
    (cost_dot_le (hp k) hyx).trans (hx k)⟩
  · simp only [Set.ofPred_forall, dotProduct]
    exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc a * (p k ⬝ᵥ x) + b * (p k ⬝ᵥ y) ≤ a * c k + b * c k :=
          add_le_add (mul_le_mul_of_nonneg_left (hx k) ha) (mul_le_mul_of_nonneg_left (hy k) hb)
      _ = c k := by rw [← add_mul, hab, one_mul]

theorem upperProduction_spec (D : ProductionData κ ι) :
    IsClosed D.upperProduction ∧ Convex ℝ D.upperProduction ∧ IsLowerSet D.upperProduction :=
  halfspaces_spec D.price_pos _

/-- `Y` rationalizes the data iff it contains the observed vectors and lies in the upper production
set. No property of `Y` is needed. -/
theorem rationalizes_iff {Y : Set (ι → ℝ)} :
    D.Rationalizes Y ↔ (∀ k, D.y k ∈ Y) ∧ Y ⊆ D.upperProduction :=
  and_congr_right fun _ => ⟨fun h y hy k => h k y hy, fun h k _ hy => h hy k⟩

theorem Rationalizes.profitAxiom {Y : Set (ι → ℝ)} (h : D.Rationalizes Y) : D.ProfitAxiom :=
  fun j k => h.2 k _ (h.1 j)

/-- Under the weak axiom the upper production set rationalizes the data. -/
theorem ProfitAxiom.upper (h : D.ProfitAxiom) : D.Rationalizes D.upperProduction :=
  rationalizes_iff.2 ⟨fun j k => h j k, subset_rfl⟩

/-- **Theorem 6.4** (Chambers-Echenique, p. 87), for any number of observations. The following are
equivalent: (I) the weak axiom of production; (II) the data are rationalizable; (III) they are
rationalizable by a closed, convex and comprehensive production set. -/
theorem theorem_6_4 (D : ProductionData κ ι) :
    [∀ j k, D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k,
      D.Rationalizable,
      ∃ Y, IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧ D.Rationalizes Y].TFAE := by
  tfae_have 1 → 3 := fun h =>
    let ⟨h1, h2, h3⟩ := D.upperProduction_spec
    ⟨_, h1, h2, h3, ProfitAxiom.upper h⟩
  tfae_have 3 → 2 := fun ⟨Y, _, _, _, h⟩ => ⟨Y, h⟩
  tfae_have 2 → 1 := fun ⟨_, h⟩ => h.profitAxiom
  tfae_finish

theorem rationalizable_iff : D.Rationalizable ↔ D.ProfitAxiom :=
  ⟨fun ⟨_, h⟩ => h.profitAxiom, fun h => ⟨_, h.upper⟩⟩

/-- The production set in the book's proof of Theorem 6.4: under the weak axiom the convex and
comprehensive hull of the observed vectors, and of any further points of the upper production set,
rationalizes the data. -/
theorem claim_6_2_hull_rationalizes {S : Set (ι → ℝ)} (h : ∀ k, D.y k ∈ S)
    (hS : S ⊆ D.upperProduction) : D.Rationalizes (comprehensiveHull S) := by
  obtain ⟨-, h2, h3⟩ := D.upperProduction_spec
  exact rationalizes_iff.2 ⟨fun k => (claim_6_2_hull_least S).1.2.2 (h k),
    (claim_6_2_hull_least S).2 ⟨h2, h3, hS⟩⟩

/-- The lower production set is one of the rationalizing sets of Theorem 6.6, and it is closed for
finitely many observations. -/
theorem claim_6_2_lower_rationalizes (h : D.ProfitAxiom) :
    D.Rationalizes D.lowerProduction ∧ (Finite κ → IsClosed D.lowerProduction) := by
  refine ⟨claim_6_2_hull_rationalizes (fun k => ⟨k, rfl⟩) ?_, fun _ =>
    claim_6_2_hull_closed (Set.finite_range D.y)⟩
  rintro _ ⟨j, rfl⟩ k
  exact h j k

/-- **Corollary 6.5** (Chambers-Echenique, p. 88), for any number of observations. The following
are equivalent: (I) profits are nonnegative and the weak axiom of production holds; (II) the data
are rationalizable by a production set containing `0`; (III) by a closed, convex and comprehensive
one containing `0`. -/
theorem corollary_6_5 (D : ProductionData κ ι) :
    [∀ j k, 0 ≤ D.p k ⬝ᵥ D.y k ∧ D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k,
      ∃ Y, 0 ∈ Y ∧ D.Rationalizes Y,
      ∃ Y, IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧ 0 ∈ Y ∧ D.Rationalizes Y].TFAE := by
  tfae_have 1 → 3 := fun h =>
    let ⟨h1, h2, h3⟩ := D.upperProduction_spec
    ⟨_, h1, h2, h3, fun k => by rw [dotProduct_zero]; exact (h k k).1,
      ProfitAxiom.upper fun j k => (h j k).2⟩
  tfae_have 3 → 2 := fun ⟨Y, _, _, _, h⟩ => ⟨Y, h⟩
  tfae_have 2 → 1 := fun ⟨Y, h0, h⟩ j k =>
    ⟨by simpa using h.2 k 0 h0, h.profitAxiom j k⟩
  tfae_finish

/-- The book's proof of Corollary 6.5: the hull of the data and the origin has the required
properties for finitely many observations. -/
theorem corollary_6_5_hull [Finite κ]
    (h : ∀ j k, 0 ≤ D.p k ⬝ᵥ D.y k ∧ D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k) :
    IsClosed (comprehensiveHull (insert 0 (Set.range D.y))) ∧
      0 ∈ comprehensiveHull (insert 0 (Set.range D.y)) ∧
      D.Rationalizes (comprehensiveHull (insert 0 (Set.range D.y))) := by
  refine ⟨claim_6_2_hull_closed ((Set.finite_range D.y).insert 0),
    (claim_6_2_hull_least _).1.2.2 (Set.mem_insert _ _),
    claim_6_2_hull_rationalizes (fun k => Set.mem_insert_of_mem _ ⟨k, rfl⟩) ?_⟩
  rintro _ (rfl | ⟨j, rfl⟩) k
  · rw [dotProduct_zero]
    exact (h k k).1
  · exact (h j k).2

/-- The proof as printed takes the convex hull of the data and the origin, which need not be
comprehensive. -/
theorem corollary_6_5_hull_printed_false : ∃ D : ProductionData (Fin 1) (Fin 1),
    (∀ j k, 0 ≤ D.p k ⬝ᵥ D.y k ∧ D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k) ∧
      ¬ IsLowerSet (convexHull ℝ (insert 0 (Set.range D.y))) := by
  refine ⟨⟨fun _ => 0, fun _ _ => 1, fun _ _ => one_pos⟩, fun _ _ => by simp, fun h => ?_⟩
  have h1 : (insert 0 (Set.range fun _ : Fin 1 => (0 : Fin 1 → ℝ))) = {0} := by
    ext
    simp
  simp only [h1, convexHull_singleton] at h
  have h2 : (fun _ => -1 : Fin 1 → ℝ) ∈ ({0} : Set (Fin 1 → ℝ)) :=
    h (a := 0) (fun _ => by simp) rfl
  have := congrFun (Set.mem_singleton_iff.1 h2) 0
  norm_num at this

/-- **The weak axiom of production is a binary condition** (p. 88): the data are rationalizable iff
every pair of observations is. -/
theorem claim_6_2_pairs (D : ProductionData κ ι) :
    D.Rationalizable ↔ ∀ e : Fin 2 → κ, (D.comp e).Rationalizable := by
  simp only [rationalizable_iff]
  exact ⟨fun h e j k => h _ _, fun h j k => h ![j, k] 0 1⟩

/-! ### Lower and upper production sets -/

/-- **Theorem 6.6** (Chambers-Echenique, p. 89), for any number of observations: a convex and
comprehensive set rationalizes the data iff it lies between the lower and the upper production
set. -/
theorem theorem_6_6 (D : ProductionData κ ι) {Y : Set (ι → ℝ)} (h1 : Convex ℝ Y)
    (h2 : IsLowerSet Y) :
    D.Rationalizes Y ↔ D.lowerProduction ⊆ Y ∧ Y ⊆ D.upperProduction := by
  rw [rationalizes_iff]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h k => ?_⟩
  · refine (claim_6_2_hull_least _).2 ⟨h1, h2, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact h k
  · exact h ((claim_6_2_hull_least _).1.2.2 ⟨k, rfl⟩)

/-- The bounds are consistent exactly for rationalizable data. -/
theorem claim_6_2_lower_subset_upper (D : ProductionData κ ι) :
    D.lowerProduction ⊆ D.upperProduction ↔ D.Rationalizable := by
  obtain ⟨-, h2, h3⟩ := D.upperProduction_spec
  rw [rationalizable_iff]
  exact ⟨fun h => ((theorem_6_6 D h2 h3).2 ⟨h, subset_rfl⟩).profitAxiom,
    fun h => ((theorem_6_6 D h2 h3).1 h.upper).1⟩

/-! ### Constant returns to scale -/

/-- **Theorem 6.7** (Chambers-Echenique, p. 90), for any number of observations. The following are
equivalent: (I) profits are zero and the weak axiom of production holds; (II) the data are
rationalizable by a production set with constant returns to scale; (III) by a closed, convex and
comprehensive one with constant returns to scale. -/
theorem theorem_6_7 (D : ProductionData κ ι) :
    [∀ j k, 0 = D.p k ⬝ᵥ D.y k ∧ D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k,
      ∃ Y, ConstantReturns Y ∧ D.Rationalizes Y,
      ∃ Y, IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧ ConstantReturns Y ∧
        D.Rationalizes Y].TFAE := by
  tfae_have 1 → 3 := fun h => by
    obtain ⟨h1, h2, h3⟩ := D.upperProduction_spec
    refine ⟨_, h1, h2, h3, fun y hy c hc k => ?_, ProfitAxiom.upper fun j k => (h j k).2⟩
    have := hy k
    rw [← (h k k).1] at this ⊢
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc this
  tfae_have 3 → 2 := fun ⟨Y, _, _, _, h⟩ => ⟨Y, h⟩
  tfae_have 2 → 1 := fun ⟨Y, hc, h⟩ j k => by
    have h0 := h.2 k _ (hc _ (h.1 k) 0 le_rfl)
    have h2 := h.2 k _ (hc _ (h.1 k) 2 zero_le_two)
    rw [dotProduct_smul, smul_eq_mul] at h0 h2
    exact ⟨by linarith, h.profitAxiom j k⟩
  tfae_finish

/-- Zero profit is the only additional implication of constant returns to scale, p. 90. -/
theorem claim_6_2_constant_returns (D : ProductionData κ ι) :
    (∃ Y, ConstantReturns Y ∧ D.Rationalizes Y) ↔
      D.Rationalizable ∧ ∀ k, D.p k ⬝ᵥ D.y k = 0 := by
  have h12 := (theorem_6_7 D).out 1 2
  rw [← h12, rationalizable_iff]
  exact ⟨fun h => ⟨fun j k => (h j k).2, fun k => (h k k).1.symm⟩,
    fun h j k => ⟨(h.2 k).symm, h.1 j k⟩⟩

/-- **The production set in the proof of Theorem 6.7** (p. 90): for finitely many observations the
vectors below a nonnegative combination of the observed ones form a closed, convex and
comprehensive set with constant returns to scale; it is the smallest convex and comprehensive set
with constant returns that contains the data; and under (I) it rationalizes them. -/
theorem claim_6_2_cone [Fintype κ] [Nonempty κ] (D : ProductionData κ ι) :
    IsClosed {y | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ y ≤ ∑ k, c k • D.y k} ∧
      IsLeast {Y | Convex ℝ Y ∧ IsLowerSet Y ∧ ConstantReturns Y ∧ ∀ k, D.y k ∈ Y}
        {y | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ y ≤ ∑ k, c k • D.y k} ∧
      ((∀ j k, 0 = D.p k ⬝ᵥ D.y k ∧ D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k) →
        D.Rationalizes {y | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ y ≤ ∑ k, c k • D.y k}) := by
  classical
  set C := {y : ι → ℝ | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ y ≤ ∑ k, c k • D.y k} with hC
  have hmem : ∀ k, D.y k ∈ C := fun k => by
    refine ⟨Pi.single k 1, fun j => ?_, ?_⟩
    · by_cases h : j = k
      · subst h
        simp
      · simp [h]
    · rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
      simp
  have hleast : IsLeast {Y | Convex ℝ Y ∧ IsLowerSet Y ∧ ConstantReturns Y ∧ ∀ k, D.y k ∈ Y}
      C := by
    refine ⟨⟨?_, ?_, ?_, hmem⟩, ?_⟩
    · rintro x ⟨u, hu, hxu⟩ y ⟨w, hw, hyw⟩ a b ha hb -
      refine ⟨fun k => a * u k + b * w k, fun k => add_nonneg (mul_nonneg ha (hu k))
        (mul_nonneg hb (hw k)), ?_⟩
      simp only [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum]
      exact add_le_add (smul_le_smul_of_nonneg_left hxu ha) (smul_le_smul_of_nonneg_left hyw hb)
    · rintro x y hyx ⟨c, hc, hx⟩
      exact ⟨c, hc, hyx.trans hx⟩
    · rintro y ⟨c, hc, hy⟩ a ha
      refine ⟨fun k => a * c k, fun k => mul_nonneg ha (hc k), ?_⟩
      simp only [← smul_smul, ← Finset.smul_sum]
      exact smul_le_smul_of_nonneg_left hy ha
    · rintro Y ⟨h1, h2, h3, h4⟩ y ⟨c, hc, hy⟩
      refine h2 hy ?_
      obtain ⟨k₀⟩ := ‹Nonempty κ›
      have h0 : (0 : ι → ℝ) ∈ Y := by simpa using h3 _ (h4 k₀) 0 le_rfl
      have hadd : ∀ x ∈ Y, ∀ z ∈ Y, x + z ∈ Y := fun x hx z hz => by
        have := h3 _ (h1 hx hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)) 2 zero_le_two
        convert this using 1
        module
      exact Finset.sum_induction _ (· ∈ Y) (fun x z hx hz => hadd x hx z hz) h0
        fun k _ => h3 _ (h4 k) _ (hc k)
  refine ⟨?_, hleast, fun h => rationalizes_iff.2 ⟨hmem, ?_⟩⟩
  · have key : C = ⋂ θ ∈ {θ : ι → ℝ | (∀ i, 0 ≤ θ i) ∧ ∀ k, θ ⬝ᵥ D.y k ≤ 0},
        {y | θ ⬝ᵥ y ≤ 0} := by
      ext y
      simp only [Set.mem_iInter]
      constructor
      · rintro ⟨c, hc, hy⟩ θ ⟨h1, h2⟩
        have h3 : θ ⬝ᵥ y ≤ θ ⬝ᵥ ∑ k, c k • D.y k :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i) (h1 i)
        refine h3.trans ?_
        rw [dotProduct_sum]
        refine Finset.sum_nonpos fun k _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hc k) (h2 k)
      · intro h
        obtain ⟨η, hη, hb⟩ := (farkas_rows (Sum.elim D.y fun i => -Pi.single i (1 : ℝ)) y).1
          fun θ hθ => by
            have := h (-θ) ⟨fun i => by simpa using hθ (Sum.inr i), fun k => by
              rw [neg_dotProduct, dotProduct_comm]
              simpa using hθ (Sum.inl k)⟩
            have h2 : -θ ⬝ᵥ y ≤ 0 := this
            rw [neg_dotProduct, dotProduct_comm] at h2
            linarith
        refine ⟨fun k => η (Sum.inl k), fun k => hη _, fun i => ?_⟩
        have h1 := hb i
        have h2 := hη (Sum.inr i)
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg,
          Finset.sum_neg_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    rw [key]
    refine isClosed_biInter fun θ _ => ?_
    change IsClosed {y : ι → ℝ | ∑ i, θ i * y i ≤ 0}
    exact isClosed_le (by fun_prop) continuous_const
  · rintro y ⟨c, hc, hy⟩ k
    refine (cost_dot_le (D.price_pos k) hy).trans ?_
    rw [dotProduct_sum, ← (h k k).1]
    refine Finset.sum_nonpos fun j _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    have := (h j k).2
    rw [← (h k k).1] at this
    exact mul_nonpos_of_nonneg_of_nonpos (hc j) this

/-! ### Examples -/

/-- Observations on the curve `z = - t ^ 2`: the vector `(t, - t ^ 2)` at prices `(2 t, 1)`. -/
def parabola {κ : Type*} (t : κ → ℝ) (ht : ∀ k, 0 < t k) : ProductionData κ (Fin 2) where
  y := fun k => ![t k, -t k ^ 2]
  p := fun k => ![2 * t k, 1]
  price_pos := fun k i => by
    fin_cases i
    · exact mul_pos two_pos (ht k)
    · exact one_pos

theorem parabola_profitAxiom {κ : Type*} (t : κ → ℝ) (ht : ∀ k, 0 < t k) :
    (parabola t ht).ProfitAxiom := fun j k => by
  simp only [parabola, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (t j - t k)]

/-- **Figures 6.1 and 6.2** (p. 89): a rationalizable dataset with three observations in two goods
for which the lower production set is strictly smaller than the upper one. The point
`(3 / 2, - 2)` is a corner of the upper set. -/
theorem figure_6_2 : ∃ D : ProductionData (Fin 3) (Fin 2), Function.Injective D.y ∧
    Function.Injective D.p ∧ D.Rationalizable ∧ D.lowerProduction ⊂ D.upperProduction := by
  have ht : ∀ k : Fin 3, (0 : ℝ) < (k : ℕ) + 1 := fun k => by positivity
  have hinj : ∀ j k : Fin 3, ((j : ℕ) : ℝ) + 1 = (k : ℕ) + 1 → j = k := fun j k h => by
    rw [add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  have hr := rationalizable_iff.2 (parabola_profitAxiom (fun k : Fin 3 => ((k : ℕ) : ℝ) + 1) ht)
  refine ⟨parabola (fun k => ((k : ℕ) : ℝ) + 1) ht, fun j k h => hinj j k ?_,
    fun j k h => hinj j k ?_, hr, (claim_6_2_lower_subset_upper _).2 hr, fun h => ?_⟩
  · simpa [parabola] using congrFun h 0
  · simpa [parabola] using congrFun h 0
  · have h1 : ![3 / 2, -2] ∈
        (parabola (fun k : Fin 3 => ((k : ℕ) : ℝ) + 1) ht).upperProduction := by
      intro k
      fin_cases k <;>
        norm_num [parabola, dotProduct, Fin.sum_univ_two]
    obtain ⟨w, hw, hw1, hle⟩ := (claim_6_2_hull_mem_iff _ _).1 (h h1)
    have e0 := hle 0
    have e1 := hle 1
    simp only [parabola, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at e0 e1 hw1
    nlinarith [hw 0, hw 1, hw 2]

/-- **Remark 6.8 and closedness** (p. 90). With infinitely many observations the lower production
set, which the book's proof of Theorem 6.4 uses, need not be closed, although the data are
rationalizable. The theorem itself survives, with the upper production set. -/
theorem remark_6_8_lower_not_closed : ∃ D : ProductionData ℕ (Fin 2),
    D.Rationalizable ∧ ¬ IsClosed D.lowerProduction := by
  have h1 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : ∀ n : ℕ, 0 < 1 - 1 / ((n : ℝ) + 1) / 2 := fun n => by linarith [(h1 n).2]
  refine ⟨parabola _ ht, rationalizable_iff.2 (parabola_profitAxiom _ _), fun hc => ?_⟩
  have hsub : (parabola _ ht).lowerProduction ⊆ {y | y 0 < 1} := by
    refine (claim_6_2_hull_least _).2 ⟨fun x hx y hy a b ha hb hab => ?_,
      fun x y hyx hx => (hyx 0).trans_lt hx, ?_⟩
    · have hx' : x 0 < 1 := hx
      have hy' : y 0 < 1 := hy
      change a * x 0 + b * y 0 < 1
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab
        subst hab
        linarith
      · nlinarith
    · rintro _ ⟨n, rfl⟩
      change 1 - 1 / ((n : ℝ) + 1) / 2 < 1
      linarith [(h1 n).1]
  have hlim : Filter.Tendsto (parabola _ ht).y Filter.atTop (nhds ![1, -1]) := by
    have h0 : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) / 2) Filter.atTop (nhds 1) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2 |>.const_sub 1
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact h0
    · simpa [parabola] using (h0.pow 2).neg
  have hlt : (![1, -1] : Fin 2 → ℝ) 0 < 1 := hsub (hc.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n => (claim_6_2_hull_least _).1.2.2 ⟨n, rfl⟩))
  exact lt_irrefl _ hlt

/-- An instance of Theorem 6.7 with different observations: `(1, -1)` at prices `(1, 1)` and
`(-2, 1)` at prices `(1, 2)`. -/
theorem theorem_6_7_instance : ∃ D : ProductionData (Fin 2) (Fin 2), Function.Injective D.y ∧
    ∃ Y, ConstantReturns Y ∧ D.Rationalizes Y := by
  let D : ProductionData (Fin 2) (Fin 2) :=
    { y := ![![1, -1], ![-2, 1]], p := ![![1, 1], ![1, 2]]
      price_pos := fun k i => by fin_cases k <;> fin_cases i <;> simp }
  have h12 := (theorem_6_7 D).out 1 2
  refine ⟨D, fun j k h => ?_, h12.1 fun j k => ?_⟩
  · have := congrFun h 1
    fin_cases j <;> fin_cases k <;> first | rfl | exact absurd this (by norm_num [D])
  · fin_cases j <;> fin_cases k <;> norm_num [D, dotProduct, Fin.sum_univ_two]

end ProductionData

end CE.DemandProduction
