/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.GrossComplements

/-!
# Efficiency indices: Afriat and Varian

Chambers and Echenique, *Revealed Preference Theory*, Sections 5.1.1 and 5.1.2 (pp. 72-73).

Observation `k` with its expenditure deflated by `θ k` is revealed preferred to the bundles that
cost at most `θ k * (p k · x k)`. Afriat's index AEI is the supremum of the common factors
`e ∈ [0, 1]` for which the pair of deflated relations is acyclic. Varian's index VEI is the least
distance to `(1, …, 1)` of the vectors `θ ∈ [0, 1]^K` for which it is acyclic.

What is proved: the pair is acyclic for `e = 0` and, for finite data, for all small `e > 0`; the
factors with acyclic relations form an interval; `AEI = 1` if GARP holds; for two observations
that violate WARP both indices are given by the larger of the two cost ratios; and
`1 - AEI ≤ VEI ≤ √K (1 - AEI)`.

Two points are not in the text. The supremum need not be attained, and `AEI = 1` (or `VEI = 0`) does
not imply GARP (`claim_5_1_1_one_not_garp`).
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} [Fintype ι]

/-- The deflated revealed preference relation `R_θ` (pp. 72-73). -/
def DeflatedRevealed (D : Dataset κ (Orthant ι)) (θ : κ → ℝ) (x y : ι → ℝ) : Prop :=
  ∃ k, x = D.x k ∧ D.p k ⬝ᵥ y ≤ θ k * D.p k ⬝ᵥ D.x k

/-- The deflated strict revealed preference relation `P_θ` (pp. 72-73). -/
def DeflatedStrict (D : Dataset κ (Orthant ι)) (θ : κ → ℝ) (x y : ι → ℝ) : Prop :=
  ∃ k, x = D.x k ∧ D.p k ⬝ᵥ y < θ k * D.p k ⬝ᵥ D.x k

/-- The pair `⟨R_θ, P_θ⟩` is acyclic: the data deflated by `θ` satisfy GARP. -/
def DeflatedGARP (D : Dataset κ (Orthant ι)) (θ : κ → ℝ) : Prop :=
  AcyclicPair (DeflatedRevealed D θ) (DeflatedStrict D θ)

/-- The common factors in `[0, 1]` for which the deflated relations are acyclic. -/
def efficientFactors (D : Dataset κ (Orthant ι)) : Set ℝ :=
  {e | 0 ≤ e ∧ e ≤ 1 ∧ DeflatedGARP D fun _ => e}

/-- **Afriat's efficiency index** (p. 72). -/
noncomputable def afriatIndex (D : Dataset κ (Orthant ι)) : ℝ := sSup (efficientFactors D)

/-- The Euclidean distance of `θ` from the vector of ones. -/
noncomputable def deflationDistance [Fintype κ] (θ : κ → ℝ) : ℝ := √(∑ k, (1 - θ k) ^ 2)

/-- The distances of the vectors `θ ∈ [0, 1]^K` for which the deflated relations are acyclic. -/
def efficientDistances [Fintype κ] (D : Dataset κ (Orthant ι)) : Set ℝ :=
  {r | ∃ θ : κ → ℝ, (∀ k, 0 ≤ θ k ∧ θ k ≤ 1) ∧ DeflatedGARP D θ ∧ r = deflationDistance θ}

/-- **Varian's efficiency index** (p. 73). -/
noncomputable def varianIndex [Fintype κ] (D : Dataset κ (Orthant ι)) : ℝ :=
  sInf (efficientDistances D)

/-! ### Basic properties of the deflated relations -/

/-- Expenditures are nonnegative. -/
theorem efficiency_cost_nonneg (D : Dataset κ (Orthant ι)) (k l : κ) : 0 ≤ D.p k ⬝ᵥ D.x l :=
  Finset.sum_nonneg fun i _ => mul_nonneg (D.price_pos k i).le (D.mem l i)

/-- The deflated relations as a condition on the matrix of costs. -/
theorem deflatedGARP_iff_matrix (D : Dataset κ (Orthant ι)) (θ : κ → ℝ) :
    DeflatedGARP D θ ↔
      MatrixGARP fun k l => D.p k ⬝ᵥ D.x l - θ k * D.p k ⬝ᵥ D.x k := by
  constructor
  · intro h k l hkl hlk
    refine h (D.x k) (D.x l) (ReflTransGen.lift D.x (fun a b hab => ?_) _ _ hkl)
      ⟨l, rfl, sub_neg.1 hlk⟩
    exact ⟨a, rfl, sub_nonpos.1 hab⟩
  · rintro h x y hxy ⟨l, hl, hs⟩
    have key : ∃ k, x = D.x k ∧
        ReflTransGen (fun k l => D.p k ⬝ᵥ D.x l - θ k * D.p k ⬝ᵥ D.x k ≤ 0) k l := by
      clear hs
      induction hxy using ReflTransGen.head_induction_on with
      | refl => exact ⟨l, hl, ReflTransGen.refl⟩
      | head hab _ ih =>
        obtain ⟨b, hb, hbl⟩ := ih
        obtain ⟨a, ha, hc⟩ := hab
        rw [hb] at hc
        exact ⟨a, ha, ReflTransGen.head (sub_nonpos.2 hc) hbl⟩
    obtain ⟨k, rfl, hkl⟩ := key
    exact h k l hkl (sub_neg.2 hs)

/-- Without deflation the condition is GARP. -/
theorem deflatedGARP_one (D : Dataset κ (Orthant ι)) :
    (DeflatedGARP D fun _ => 1) ↔ D.GARP := by
  have h1 : (DeflatedRevealed D fun _ => 1) = D.Revealed := by
    funext x y
    simp only [DeflatedRevealed, Dataset.Revealed, one_mul]
  have h2 : (DeflatedStrict D fun _ => 1) = D.StrictlyRevealed := by
    funext x y
    simp only [DeflatedStrict, Dataset.StrictlyRevealed, one_mul]
  rw [DeflatedGARP, h1, h2, Dataset.GARP]

/-- More deflation keeps the relations acyclic. -/
theorem DeflatedGARP.anti {D : Dataset κ (Orthant ι)} {θ η : κ → ℝ} (h : DeflatedGARP D θ)
    (hle : ∀ k, η k ≤ θ k) : DeflatedGARP D η :=
  AcyclicPair.of_extends h ⟨fun _ _ ⟨k, hk, hy⟩ => ⟨k, hk, hy.trans
      (mul_le_mul_of_nonneg_right (hle k) (efficiency_cost_nonneg D k k))⟩,
    fun _ _ ⟨k, hk, hy⟩ => ⟨k, hk, hy.trans_le
      (mul_le_mul_of_nonneg_right (hle k) (efficiency_cost_nonneg D k k))⟩⟩

/-- With complete deflation the relations are acyclic; in particular the set `Θ` of p. 73 is not
empty. -/
theorem claim_5_1_2_theta_nonempty (D : Dataset κ (Orthant ι)) : DeflatedGARP D fun _ => 0 := by
  rw [deflatedGARP_iff_matrix]
  intro k l _ hlk
  have := efficiency_cost_nonneg D l k
  linarith

/-- **For small `e` the pair `⟨R_e, P_e⟩` is acyclic** (Chambers-Echenique, p. 72), for finite
data. -/
theorem claim_5_1_1_small [Finite κ] (D : Dataset κ (Orthant ι)) :
    ∃ e₀, 0 < e₀ ∧ e₀ ≤ 1 ∧ ∀ e ≤ e₀, DeflatedGARP D fun _ => e := by
  have hev : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ k l,
      0 < D.p k ⬝ᵥ D.x l → e * D.p k ⬝ᵥ D.x k < D.p k ⬝ᵥ D.x l := by
    refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun l => ?_
    by_cases h : 0 < D.p k ⬝ᵥ D.x l
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      have hc : Continuous fun e : ℝ => e * D.p k ⬝ᵥ D.x k := by fun_prop
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simpa using h))] with e he _
      exact he
    · exact Filter.Eventually.of_forall fun e he => absurd he h
  obtain ⟨e, ⟨he, he1⟩, he0⟩ := ((hev.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (gt_mem_nhds (zero_lt_one' ℝ)))).and self_mem_nhdsWithin).exists
  refine ⟨e, he0, he1.le, fun e' he' => DeflatedGARP.anti (θ := fun _ => e) ?_ fun _ => he'⟩
  rw [deflatedGARP_iff_matrix]
  -- every comparison is with the zero bundle
  have hstep : ∀ k l, D.p k ⬝ᵥ D.x l - e * D.p k ⬝ᵥ D.x k ≤ 0 → D.x l = 0 := by
    intro k l h
    by_contra hne
    have h1 := strong_dot_lt (D.price_pos k) (lt_of_le_of_ne (D.mem l) (Ne.symm hne))
    rw [dotProduct_zero] at h1
    linarith [he k l h1]
  intro k l hkl hlk
  have hk := hstep l k hlk.le
  have hl : D.x l = 0 := by
    rcases ReflTransGen.cases_tail hkl with h | ⟨c, _, h⟩
    · rw [h, hk]
    · exact hstep c l h
  simp only [hk, hl, dotProduct_zero, mul_zero, sub_zero] at hlk
  exact hlk.false

/-! ### Afriat's index -/

theorem efficientFactors_zero (D : Dataset κ (Orthant ι)) : (0 : ℝ) ∈ efficientFactors D :=
  ⟨le_rfl, zero_le_one, claim_5_1_2_theta_nonempty D⟩

theorem efficientFactors_bddAbove (D : Dataset κ (Orthant ι)) : BddAbove (efficientFactors D) :=
  ⟨1, fun _ h => h.2.1⟩

/-- The index is in `[0, 1]`. -/
theorem afriatIndex_mem (D : Dataset κ (Orthant ι)) : 0 ≤ afriatIndex D ∧ afriatIndex D ≤ 1 :=
  ⟨le_csSup (efficientFactors_bddAbove D) (efficientFactors_zero D),
    csSup_le ⟨0, efficientFactors_zero D⟩ fun _ h => h.2.1⟩

/-- For finite data the index is positive. -/
theorem afriatIndex_pos [Finite κ] (D : Dataset κ (Orthant ι)) : 0 < afriatIndex D := by
  obtain ⟨e, h0, h1, h⟩ := claim_5_1_1_small D
  exact h0.trans_le (le_csSup (efficientFactors_bddAbove D) ⟨h0.le, h1, h e le_rfl⟩)

/-- **The factors with acyclic relations form an interval**: every factor below the index gives
acyclic relations, no factor above it does. -/
theorem claim_5_1_1_interval (D : Dataset κ (Orthant ι)) :
    Set.Ico 0 (afriatIndex D) ⊆ efficientFactors D ∧
      efficientFactors D ⊆ Set.Icc 0 (afriatIndex D) := by
  constructor
  · rintro e ⟨h0, h1⟩
    obtain ⟨f, hf, hef⟩ := exists_lt_of_lt_csSup ⟨0, efficientFactors_zero D⟩ h1
    exact ⟨h0, hef.le.trans hf.2.1, hf.2.2.anti fun _ => hef.le⟩
  · exact fun e he => ⟨he.1, le_csSup (efficientFactors_bddAbove D) he⟩

/-- GARP gives the index one. -/
theorem claim_5_1_1_garp_one {D : Dataset κ (Orthant ι)} (h : D.GARP) : afriatIndex D = 1 :=
  le_antisymm (afriatIndex_mem D).2 (le_csSup (efficientFactors_bddAbove D)
    ⟨zero_le_one, le_rfl, (deflatedGARP_one D).2 h⟩)

/-- The index is one iff every proper deflation gives acyclic relations. -/
theorem claim_5_1_1_eq_one_iff (D : Dataset κ (Orthant ι)) :
    afriatIndex D = 1 ↔ ∀ e, 0 ≤ e → e < 1 → DeflatedGARP D fun _ => e := by
  constructor
  · intro h e h0 h1
    exact ((claim_5_1_1_interval D).1 ⟨h0, h ▸ h1⟩).2.2
  · intro h
    refine le_antisymm (afriatIndex_mem D).2 (le_of_forall_lt fun e he => ?_)
    obtain ⟨f, hf1, hf2⟩ := exists_between (max_lt he zero_lt_one)
    exact ((le_max_left _ _).trans_lt hf1).trans_le (le_csSup (efficientFactors_bddAbove D)
      ⟨(le_max_right _ _).trans hf1.le, hf2.le, h f ((le_max_right _ _).trans hf1.le) hf2⟩)

/-! ### Varian's index -/

theorem deflationDistance_nonneg [Fintype κ] (θ : κ → ℝ) : 0 ≤ deflationDistance θ :=
  Real.sqrt_nonneg _

theorem efficientDistances_bddBelow [Fintype κ] (D : Dataset κ (Orthant ι)) :
    BddBelow (efficientDistances D) := ⟨0, by
  rintro _ ⟨θ, -, -, rfl⟩
  exact deflationDistance_nonneg θ⟩

/-- The distance of a constant vector. -/
theorem deflationDistance_const [Fintype κ] {e : ℝ} (he : e ≤ 1) :
    deflationDistance (fun _ : κ => e) = √(Fintype.card κ) * (1 - e) := by
  rw [deflationDistance, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (sub_nonneg.2 he)]

/-- Every coordinate is at most the distance away from one. -/
theorem deflationDistance_coord [Fintype κ] (θ : κ → ℝ) (k : κ) :
    1 - θ k ≤ deflationDistance θ :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => (1 - θ k) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k))

/-- **Varian's index is well defined**: the infimum is over a nonempty set of nonnegative
numbers, and it lies between 0 and `√K`. -/
theorem claim_5_1_2_well_defined [Fintype κ] (D : Dataset κ (Orthant ι)) :
    (efficientDistances D).Nonempty ∧ 0 ≤ varianIndex D ∧
      varianIndex D ≤ √(Fintype.card κ) := by
  have h0 : √(Fintype.card κ) ∈ efficientDistances D :=
    ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, claim_5_1_2_theta_nonempty D, by
      rw [deflationDistance_const zero_le_one, sub_zero, mul_one]⟩
  refine ⟨⟨_, h0⟩, le_csInf ⟨_, h0⟩ ?_, csInf_le (efficientDistances_bddBelow D) h0⟩
  rintro _ ⟨θ, -, -, rfl⟩
  exact deflationDistance_nonneg θ

/-- GARP gives the index zero. -/
theorem claim_5_1_2_garp_zero [Fintype κ] {D : Dataset κ (Orthant ι)} (h : D.GARP) :
    varianIndex D = 0 := by
  refine le_antisymm (csInf_le (efficientDistances_bddBelow D)
    ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, (deflatedGARP_one D).2 h, ?_⟩)
    (claim_5_1_2_well_defined D).2.1
  rw [deflationDistance_const le_rfl, sub_self, mul_zero]

/-- **The two indices are equivalent up to a factor**: `1 - AEI ≤ VEI ≤ √K (1 - AEI)`. -/
theorem claim_5_1_2_compare [Fintype κ] [Nonempty κ] (D : Dataset κ (Orthant ι)) :
    1 - afriatIndex D ≤ varianIndex D ∧
      varianIndex D ≤ √(Fintype.card κ) * (1 - afriatIndex D) := by
  constructor
  · refine le_csInf (claim_5_1_2_well_defined D).1 ?_
    rintro _ ⟨θ, hθ, h, rfl⟩
    obtain ⟨k, hk⟩ := Finite.exists_min θ
    have h1 : θ k ≤ afriatIndex D := le_csSup (efficientFactors_bddAbove D)
      ⟨(hθ k).1, (hθ k).2, h.anti hk⟩
    linarith [deflationDistance_coord θ k]
  · have h1 : ∀ e ∈ efficientFactors D, varianIndex D ≤ √(Fintype.card κ) * (1 - e) := by
      intro e he
      exact csInf_le (efficientDistances_bddBelow D)
        ⟨fun _ => e, fun _ => ⟨he.1, he.2.1⟩, he.2.2, (deflationDistance_const he.2.1).symm⟩
    have hK : 0 < √(Fintype.card κ : ℝ) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    have h2 : afriatIndex D ≤ 1 - varianIndex D / √(Fintype.card κ) := by
      refine csSup_le ⟨0, efficientFactors_zero D⟩ fun e he => ?_
      have := (div_le_iff₀' hK).2 (h1 e he)
      linarith
    rw [← div_le_iff₀' hK]
    linarith

/-- Varian's index is zero iff Afriat's index is one. -/
theorem claim_5_1_2_zero_iff [Fintype κ] [Nonempty κ] (D : Dataset κ (Orthant ι)) :
    varianIndex D = 0 ↔ afriatIndex D = 1 := by
  obtain ⟨h1, h2⟩ := claim_5_1_2_compare D
  constructor
  · intro h
    linarith [(afriatIndex_mem D).2]
  · intro h
    rw [h, sub_self, mul_zero] at h2
    exact le_antisymm h2 (claim_5_1_2_well_defined D).2.1

/-! ### Two observations -/

/-- GARP for a matrix with two rows. -/
theorem matrixGARP_bool (a : Bool → Bool → ℝ) (h : ∀ k, 0 ≤ a k k) :
    MatrixGARP a ↔ ∀ k, a k (!k) ≤ 0 → ¬ a (!k) k < 0 := by
  constructor
  · exact fun hG k h1 h2 => hG k (!k) (ReflTransGen.single h1) h2
  · intro hG k l hkl hlk
    by_cases hne : k = l
    · subst hne
      exact hlk.not_ge (h k)
    · have h1 : k ≠ l → a k l ≤ 0 := by
        clear hlk hne
        induction hkl using ReflTransGen.head_induction_on with
        | refl => exact fun h => absurd rfl h
        | @head b c hbc _ ih =>
          intro hbl
          by_cases hcl : c = l
          · exact hcl ▸ hbc
          · have : c = b := by revert hbl hcl; cases b <;> cases c <;> cases l <;> simp
            exact this ▸ ih hcl
      have hl : l = !k := by revert hne; cases k <;> cases l <;> simp
      subst hl
      exact hG k (h1 hne) hlk

/-- The cost of the other bundle relative to the expenditure of observation `k`. -/
noncomputable def costRatio (D : Dataset Bool (Orthant ι)) (k : Bool) : ℝ :=
  D.p k ⬝ᵥ D.x (!k) / D.p k ⬝ᵥ D.x k

/-- Deflated relations of two observations with positive expenditures. -/
theorem deflatedGARP_two (D : Dataset Bool (Orthant ι)) (hm : ∀ k, 0 < D.p k ⬝ᵥ D.x k)
    {θ : Bool → ℝ} (hθ : ∀ k, θ k ≤ 1) :
    DeflatedGARP D θ ↔ ∀ k, costRatio D k ≤ θ k → ¬ costRatio D (!k) < θ (!k) := by
  rw [deflatedGARP_iff_matrix, matrixGARP_bool]
  · refine forall_congr' fun k => ?_
    have h1 : D.p k ⬝ᵥ D.x (!k) - θ k * D.p k ⬝ᵥ D.x k ≤ 0 ↔ costRatio D k ≤ θ k := by
      rw [sub_nonpos, costRatio, div_le_iff₀ (hm k)]
    have h2 : D.p (!k) ⬝ᵥ D.x k - θ (!k) * D.p (!k) ⬝ᵥ D.x (!k) < 0 ↔
        costRatio D (!k) < θ (!k) := by
      rw [sub_neg, costRatio, div_lt_iff₀ (hm (!k)), Bool.not_not]
    rw [h1, h2]
  · intro k
    have := mul_le_mul_of_nonneg_right (hθ k) (hm k).le
    linarith

/-- **AEI of two observations**: if both cost ratios are at most one, that is if each bundle is
affordable at the other prices, the index is the larger ratio. The cycle breaks at its weakest
link (p. 73). -/
theorem claim_5_1_1_two (D : Dataset Bool (Orthant ι)) (hm : ∀ k, 0 < D.p k ⬝ᵥ D.x k)
    (h : ∀ k, costRatio D k ≤ 1) :
    afriatIndex D = max (costRatio D false) (costRatio D true) := by
  have h0 : ∀ k, 0 ≤ costRatio D k := fun k => div_nonneg (efficiency_cost_nonneg D _ _) (hm k).le
  have hbelow : ∀ e, 0 ≤ e → e < max (costRatio D false) (costRatio D true) →
      e ∈ efficientFactors D := by
    intro e he0 he
    have he1 : e ≤ 1 := he.le.trans (max_le (h _) (h _))
    refine ⟨he0, he1, (deflatedGARP_two D hm fun _ => he1).2 fun k h1 h2 => ?_⟩
    refine he.not_ge ?_
    cases k
    exacts [max_le h1 h2.le, max_le h2.le h1]
  refine le_antisymm (csSup_le ⟨0, efficientFactors_zero D⟩ fun e he => ?_)
    (le_of_forall_lt fun e he => ?_)
  · by_contra hlt
    rw [not_le, max_lt_iff] at hlt
    exact (deflatedGARP_two D hm fun _ => he.2.1).1 he.2.2 false hlt.1.le hlt.2
  · by_cases h1 : 0 ≤ e
    · obtain ⟨f, hf1, hf2⟩ := exists_between he
      exact hf1.trans_le (le_csSup (efficientFactors_bddAbove D) (hbelow f (h1.trans hf1.le) hf2))
    · exact (not_le.1 h1).trans_le (afriatIndex_mem D).1

/-- **VEI of two observations**: under the same hypothesis it is one minus the larger ratio, the
distance to the nearest break of the cycle. -/
theorem claim_5_1_2_two (D : Dataset Bool (Orthant ι)) (hm : ∀ k, 0 < D.p k ⬝ᵥ D.x k)
    (h : ∀ k, costRatio D k ≤ 1) :
    varianIndex D = 1 - max (costRatio D false) (costRatio D true) := by
  have h0 : ∀ k, 0 ≤ costRatio D k := fun k => div_nonneg (efficiency_cost_nonneg D _ _) (hm k).le
  refine le_antisymm ?_ ?_
  · -- deflate only the observation with the larger ratio, by a little more than the ratio
    have key : ∀ k, costRatio D (!k) ≤ costRatio D k → varianIndex D ≤ 1 - costRatio D k := by
      intro k hk
      by_cases hz : costRatio D k = 0
      · -- then the other bundle is zero, which has no positive expenditure
        exfalso
        have h1 := (div_eq_zero_iff.1 hz).resolve_right (hm k).ne'
        have h2 : D.x (!k) = 0 := by
          by_contra hne
          have := strong_dot_lt (D.price_pos k) (lt_of_le_of_ne (D.mem (!k)) (Ne.symm hne))
          rw [dotProduct_zero, h1] at this
          exact this.false
        have h3 := hm (!k)
        rw [h2, dotProduct_zero] at h3
        exact h3.false
      have hpos := lt_of_le_of_ne (h0 k) (Ne.symm hz)
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      let f := max 0 (costRatio D k - δ)
      have hf1 : f < costRatio D k := max_lt hpos (by linarith)
      have hf0 : 0 ≤ f := le_max_left _ _
      have hfδ : costRatio D k - δ ≤ f := le_max_right _ _
      let θ : Bool → ℝ := fun l => if l = k then f else 1
      have hθk : θ k = f := by simp [θ]
      have hθn : θ (!k) = 1 := by simp [θ]
      have hθ : ∀ l, 0 ≤ θ l ∧ θ l ≤ 1 := by
        intro l
        simp only [θ]
        split_ifs
        exacts [⟨hf0, hf1.le.trans (h k)⟩, ⟨zero_le_one, le_rfl⟩]
      have h1 : DeflatedGARP D θ := by
        refine (deflatedGARP_two D hm fun l => (hθ l).2).2 fun l h1 h2 => ?_
        have : l = k ∨ l = !k := by cases l <;> cases k <;> simp
        rcases this with rfl | rfl
        · rw [hθk] at h1
          exact hf1.not_ge h1
        · rw [Bool.not_not, hθk] at h2
          exact hf1.not_gt h2
      have h2 : deflationDistance θ = 1 - f := by
        have : ∑ l, (1 - θ l) ^ 2 = (1 - f) ^ 2 := by
          rw [Fintype.sum_bool]
          cases k <;> simp [θ]
        rw [deflationDistance, this, Real.sqrt_sq]
        linarith [h k]
      refine (csInf_le (efficientDistances_bddBelow D) ⟨θ, hθ, h1, h2.symm⟩).trans ?_
      linarith
    rcases le_total (costRatio D false) (costRatio D true) with hle | hle
    · rw [max_eq_right hle]
      exact key true hle
    · rw [max_eq_left hle]
      exact key false hle
  · refine le_csInf (claim_5_1_2_well_defined D).1 ?_
    rintro _ ⟨θ, hθ, hG, rfl⟩
    have h1 := (deflatedGARP_two D hm fun k => (hθ k).2).1 hG false
    have c0 := deflationDistance_coord θ false
    have c1 := deflationDistance_coord θ true
    have m0 := le_max_left (costRatio D false) (costRatio D true)
    have m1 := le_max_right (costRatio D false) (costRatio D true)
    by_cases h2 : costRatio D false ≤ θ false
    · have := not_lt.1 (h1 h2)
      simp only [Bool.not_false] at this
      linarith
    · linarith

/-! ### The figures, and an index of one without GARP -/

/-- Two bundles bought at prices `(1, 2)` and `(2, 1)`. -/
def crossingData (x y : Fin 2 → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1, 2] ![2, 1] x y (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) hx hy

/-- Both indices for two bundles at the prices `(1, 2)` and `(2, 1)` with incomes 12. -/
theorem crossing_indices {a b c d r s : ℝ} (hx : (0 : Fin 2 → ℝ) ≤ ![a, b])
    (hy : (0 : Fin 2 → ℝ) ≤ ![c, d]) (h1 : a + 2 * b = 12) (h2 : 2 * c + d = 12)
    (h3 : c + 2 * d = 12 * r) (h4 : 2 * a + b = 12 * s) (hr : r ≤ 1) (hs : s ≤ 1) :
    afriatIndex (crossingData ![a, b] ![c, d] hx hy) = max r s ∧
      varianIndex (crossingData ![a, b] ![c, d] hx hy) = 1 - max r s := by
  have e1 : costRatio (crossingData ![a, b] ![c, d] hx hy) false = r := by
    simp only [costRatio, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
    norm_num
    rw [h1, h3]
    ring
  have e2 : costRatio (crossingData ![a, b] ![c, d] hx hy) true = s := by
    simp only [costRatio, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
    norm_num
    rw [h2, h4]
    ring
  have hm : ∀ k, 0 < (crossingData ![a, b] ![c, d] hx hy).p k ⬝ᵥ
      (crossingData ![a, b] ![c, d] hx hy).x k := by
    intro k
    cases k <;> simp only [crossingData, grossPair, dotProduct, Fin.sum_univ_two] <;> norm_num
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hle : ∀ k, costRatio (crossingData ![a, b] ![c, d] hx hy) k ≤ 1 := by
    intro k
    cases k
    exacts [e1 ▸ hr, e2 ▸ hs]
  rw [claim_5_1_1_two _ hm hle, claim_5_1_2_two _ hm hle, e1, e2]
  exact ⟨rfl, rfl⟩

/-- Nonnegativity of explicit bundles. -/
theorem efficiency_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (0 : Fin 2 → ℝ) ≤ ![a, b] := by
  intro i
  fin_cases i
  exacts [ha, hb]

/-- **Figure 5.1** (Chambers-Echenique, p. 72), with numbers: prices `(1, 2)`, `(2, 1)`, incomes 12.
The bundles `(3, 9/2)`, `(9/2, 3)` violate GARP with index `7/8`; the bundles `(1, 11/2)`,
`(11/2, 1)` further away from the crossing of the budget lines have index `5/8`: the violation is
more severe. -/
theorem claim_5_1_1_figure_5_1 :
    afriatIndex (crossingData ![3, 9 / 2] ![9 / 2, 3]
      (efficiency_nonneg (by norm_num) (by norm_num))
      (efficiency_nonneg (by norm_num) (by norm_num))) = 7 / 8 ∧
    afriatIndex (crossingData ![1, 11 / 2] ![11 / 2, 1]
      (efficiency_nonneg (by norm_num) (by norm_num))
      (efficiency_nonneg (by norm_num) (by norm_num))) = 5 / 8 := by
  constructor
  · rw [(crossing_indices (r := 7 / 8) (s := 7 / 8) _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1, max_self]
  · rw [(crossing_indices (r := 5 / 8) (s := 5 / 8) _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1, max_self]

/-- The data `{(x, p), (x', p')}` of Figure 5.2, with numbers: `x = (2, 5)`, `x' = (9/2, 3)`. -/
noncomputable def figure_5_2_x : Dataset Bool (Orthant (Fin 2)) :=
  crossingData ![2, 5] ![9 / 2, 3] (efficiency_nonneg (by norm_num) (by norm_num))
    (efficiency_nonneg (by norm_num) (by norm_num))

/-- The data `{(z, p), (x', p')}` of Figure 5.2, with numbers: `z = (1, 11/2)`, `x' = (9/2, 3)`. -/
noncomputable def figure_5_2_z : Dataset Bool (Orthant (Fin 2)) :=
  crossingData ![1, 11 / 2] ![9 / 2, 3] (efficiency_nonneg (by norm_num) (by norm_num))
    (efficiency_nonneg (by norm_num) (by norm_num))

/-- **Figure 5.2** (Chambers-Echenique, p. 73): AEI is the same for the two violations, and so is
VEI. The index is the factor at which `x'` is on the deflated budget line of the other
observation. -/
theorem claim_5_1_3_figure_5_2_indices :
    (afriatIndex figure_5_2_x = 7 / 8 ∧ afriatIndex figure_5_2_z = 7 / 8) ∧
      varianIndex figure_5_2_x = 1 / 8 ∧ varianIndex figure_5_2_z = 1 / 8 := by
  have h1 := crossing_indices (a := 2) (b := 5) (c := 9 / 2) (d := 3) (r := 7 / 8) (s := 3 / 4)
    (efficiency_nonneg (by norm_num) (by norm_num)) (efficiency_nonneg (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := crossing_indices (a := 1) (b := 11 / 2) (c := 9 / 2) (d := 3) (r := 7 / 8)
    (s := 5 / 8) (efficiency_nonneg (by norm_num) (by norm_num))
    (efficiency_nonneg (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [max_eq_left (by norm_num)] at h1 h2
  refine ⟨⟨h1.1, h2.1⟩, h1.2.trans (by norm_num), h2.2.trans (by norm_num)⟩

/-- The data `x = (0, 6)` at prices `(1, 2)` and `x' = (4, 4)` at prices `(2, 1)`: `x'` is on the
budget line of `x`. -/
noncomputable def boundaryViolation : Dataset Bool (Orthant (Fin 2)) :=
  crossingData ![0, 6] ![4, 4] (efficiency_nonneg le_rfl (by norm_num))
    (efficiency_nonneg (by norm_num) (by norm_num))

/-- **An index of one does not mean GARP.** The data violate WARP, but AEI is one and VEI is zero:
after any deflation the violation disappears. The suprema and infima in the definitions are not
attained. -/
theorem claim_5_1_1_one_not_garp : ¬ boundaryViolation.WARP ∧ ¬ boundaryViolation.GARP ∧
    afriatIndex boundaryViolation = 1 ∧ varianIndex boundaryViolation = 0 ∧
    afriatIndex boundaryViolation ∉ efficientFactors boundaryViolation ∧
    varianIndex boundaryViolation ∉ efficientDistances boundaryViolation := by
  have hW : ¬ boundaryViolation.WARP := by
    intro h
    refine h false true ?_ ?_ <;>
      norm_num [boundaryViolation, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  have hG : ¬ boundaryViolation.GARP := fun h => hW h.warp
  have h1 := crossing_indices (a := 0) (b := 6) (c := 4) (d := 4) (r := 1) (s := 1 / 2)
    (efficiency_nonneg le_rfl (by norm_num)) (efficiency_nonneg (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [max_eq_left (by norm_num), sub_self] at h1
  have h2 : afriatIndex boundaryViolation = 1 := h1.1
  have h3 : varianIndex boundaryViolation = 0 := h1.2
  refine ⟨hW, hG, h2, h3, ?_, ?_⟩
  · rw [h2]
    exact fun h => hG ((deflatedGARP_one _).1 h.2.2)
  · rw [h3]
    rintro ⟨θ, hθ, h, hd⟩
    refine hG ((deflatedGARP_one _).1 ?_)
    have : θ = fun _ => 1 := by
      funext k
      have := deflationDistance_coord θ k
      linarith [(hθ k).2]
    rwa [this] at h

end CE.DemandProduction
