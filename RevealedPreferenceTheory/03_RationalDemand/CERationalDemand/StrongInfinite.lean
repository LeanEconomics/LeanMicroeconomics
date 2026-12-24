/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.PartialObservation
import ChoicePreferenceUtility.CountableUtility
import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Infinite datasets

Chambers and Echenique, *Revealed Preference Theory*, §3.4, p. 56, on the paper of Reny (2014).

* `claim_3_4_reny`: a dataset with any number of observations satisfies GARP iff some quasiconcave
  and weakly increasing utility gives each observed bundle at least the utility of every bundle in
  its budget, and strictly more than every bundle that costs less.
* `claim_3_4_infinite_not_concave`: a countable dataset for two goods that satisfies GARP but is not
  weakly rationalized by any concave and locally nonsatiated utility.

The utility in the first result is a weighted sum over the bundles `r` with rational coordinates of
the indicators of nested convex sets.
-/

namespace CE.RationalDemand

open CE.Foundations
open Relation (ReflTransGen)

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The bundles that are not below the budget of any observation ranked with `j` or lower, and above
the budget of every observation ranked strictly lower. `B` ranks the bundles. -/
def strongUpper (D : Dataset κ X) (B : (ι → ℝ) → (ι → ℝ) → Prop) (j : κ) : Set (ι → ℝ) :=
  {z | ∀ l, (B (D.x j) (D.x l) → D.p l ⬝ᵥ D.x l ≤ D.p l ⬝ᵥ z) ∧
    (StrictPart B (D.x j) (D.x l) → D.p l ⬝ᵥ D.x l < D.p l ⬝ᵥ z)}

theorem strongUpper_convex (D : Dataset κ X) (B : (ι → ℝ) → (ι → ℝ) → Prop) (j : κ) :
    Convex ℝ (strongUpper D B j) := by
  intro y hy z hz a b ha hb hab l
  obtain rfl : b = 1 - a := by linarith
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  · have h1 := mul_le_mul_of_nonneg_left ((hy l).1 h) ha
    have h2 := mul_le_mul_of_nonneg_left ((hz l).1 h) hb
    linarith
  · have h1 := (hy l).2 h
    have h2 := (hz l).2 h
    rcases ha.eq_or_lt with rfl | ha
    · linarith
    · have h3 := mul_lt_mul_of_pos_left h1 ha
      have h4 := mul_le_mul_of_nonneg_left h2.le hb
      linarith

theorem strongUpper_upward (D : Dataset κ X) (B : (ι → ℝ) → (ι → ℝ) → Prop) (j : κ)
    {y z : ι → ℝ} (hy : y ∈ strongUpper D B j) (hyz : y ≤ z) : z ∈ strongUpper D B j := fun l =>
  ⟨fun h => ((hy l).1 h).trans (strong_dot_le (D.price_pos l) hyz),
    fun h => ((hy l).2 h).trans_le (strong_dot_le (D.price_pos l) hyz)⟩

theorem strongUpper_antitone (D : Dataset κ X) {B : (ι → ℝ) → (ι → ℝ) → Prop}
    (hB : IsPreference B) {i j : κ} (hij : B (D.x i) (D.x j)) :
    strongUpper D B i ⊆ strongUpper D B j := fun _ hz l =>
  ⟨fun h => (hz l).1 (hB.trans _ _ _ hij h), fun h => (hz l).2 (hB.trans.weak_strict hij h)⟩

/-- Sufficiency in Reny's theorem, with a utility on all of `ℝⁿ`. -/
theorem strong_reny_sufficiency (D : Dataset κ X) (h : D.GARP) :
    ∃ u : (ι → ℝ) → ℝ, QuasiconcaveOn ℝ Set.univ u ∧ Monotone u ∧
      (∀ k y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → u y ≤ u (D.x k)) ∧
      ∀ k y, D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k → u y < u (D.x k) := by
  obtain ⟨B, hB, hw, hs⟩ := (theorem_1_5 D.garp_isOrderPair).2 h
  have hnest : ∀ i j, strongUpper D B i ⊆ strongUpper D B j ∨
      strongUpper D B j ⊆ strongUpper D B i := fun i j =>
    (hB.complete (D.x i) (D.x j)).imp (strongUpper_antitone D hB) (strongUpper_antitone D hB)
  have hself : ∀ k, D.x k ∈ strongUpper D B k := fun k l =>
    ⟨fun hl => not_lt.1 fun hlt => (hs _ _ ⟨l, rfl, hlt⟩).2 hl,
      fun hl => not_le.1 fun hle => hl.2 (hw _ _ ⟨l, rfl, hle⟩)⟩
  have hbud : ∀ k j y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ∈ strongUpper D B j →
      D.x k ∈ strongUpper D B j := by
    intro k j y hy hyj
    have hkj : B (D.x k) (D.x j) := by
      by_contra hn
      exact absurd hy (not_le.2 ((hyj k).2 (hB.complete.strictPart_iff.2 hn)))
    exact strongUpper_antitone D hB hkj (hself k)
  let Q := ι → ℚ
  let r : Q → ι → ℝ := fun q i => (q i : ℝ)
  let W : Q → Set (ι → ℝ) := fun q => {z | ∃ j, r q ∉ strongUpper D B j ∧ z ∈ strongUpper D B j}
  have hWup : ∀ q y z, y ≤ z → y ∈ W q → z ∈ W q := fun q y z hyz ⟨j, h1, h2⟩ =>
    ⟨j, h1, strongUpper_upward D B j h2 hyz⟩
  have hWconv : ∀ q, Convex ℝ (W q) := by
    rintro q y ⟨i, h1, h2⟩ z ⟨j, h3, h4⟩ a b ha hb hab
    rcases hnest i j with hij | hij
    · exact ⟨j, h3, strongUpper_convex D B j (hij h2) h4 ha hb hab⟩
    · exact ⟨i, h1, strongUpper_convex D B i h2 (hij h4) ha hb hab⟩
  have hWnest : ∀ y z, (∀ q, y ∈ W q → z ∈ W q) ∨ ∀ q, z ∈ W q → y ∈ W q := by
    intro y z
    by_contra hn
    rw [not_or, not_forall, not_forall] at hn
    obtain ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ := hn
    rw [Classical.not_imp] at hq hq'
    obtain ⟨⟨i, h1, h2⟩, h3⟩ := hq
    obtain ⟨⟨j, h4, h5⟩, h6⟩ := hq'
    rcases hnest i j with hij | hij
    · exact h6 ⟨j, h4, hij h2⟩
    · exact h3 ⟨i, h1, hij h5⟩
  obtain ⟨w, hw0, hsum⟩ := Kreps.ChoicePreferenceUtility.exists_positive_summable Q
  let u : (ι → ℝ) → ℝ := fun z => ∑' q, Set.indicator {q | z ∈ W q} w q
  have hle : ∀ y z, (∀ q, y ∈ W q → z ∈ W q) → u y ≤ u z := fun y z hyz =>
    Summable.tsum_le_tsum (fun q => Set.indicator_le_indicator_of_subset
      (fun q hq => hyz q hq) (fun q => (hw0 q).le) q) (hsum.indicator _) (hsum.indicator _)
  refine ⟨u, ?_, fun y z hyz => hle y z fun q => hWup q y z hyz,
    fun k y hy => hle _ _ fun q ⟨j, h1, h2⟩ => ⟨j, h1, hbud k j y hy h2⟩, fun k y hy => ?_⟩
  · rw [quasiconcaveOn_iff_min_le, and_iff_right convex_univ]
    intro y _ z _ a b ha hb hab
    rcases hWnest y z with hyz | hyz
    · exact (min_le_left _ _).trans (hle _ _ fun q hq => hWconv q hq (hyz q hq) ha hb hab)
    · exact (min_le_right _ _).trans (hle _ _ fun q hq => hWconv q (hyz q hq) hq ha hb hab)
  · have hc : Continuous fun v : ι → ℝ => D.p k ⬝ᵥ v :=
      Continuous.dotProduct continuous_const continuous_id
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) y hy
    have hq : ∀ i, ∃ q : ℚ, y i < q ∧ (q : ℝ) < y i + ε := fun i =>
      exists_rat_btwn (by linarith)
    choose q hq1 hq2 using hq
    have hrk : D.p k ⬝ᵥ r q < D.p k ⬝ᵥ D.x k := by
      refine hball ((dist_pi_lt_iff hε).2 fun i => ?_)
      rw [Real.dist_eq, abs_lt]
      constructor <;> simp only [r] <;> linarith [hq1 i, hq2 i]
    have h1 : r q ∉ strongUpper D B k := fun hr =>
      absurd hrk (not_lt.2 ((hr k).1 (hB.refl _)))
    have h2 : D.x k ∈ W q := ⟨k, h1, hself k⟩
    have h3 : y ∉ W q := fun ⟨j, h4, h5⟩ =>
      h4 (strongUpper_upward D B j h5 fun i => (hq1 i).le)
    refine Summable.tsum_lt_tsum (i := q) (fun q' => Set.indicator_le_indicator_of_subset
      (show {q | y ∈ W q} ⊆ {q | D.x k ∈ W q} from
        fun q'' ⟨j, h4, h5⟩ => ⟨j, h4, hbud k j y hy.le h5⟩) (fun q => (hw0 q).le) q') ?_
      (hsum.indicator _) (hsum.indicator _)
    rw [Set.indicator_of_notMem (by exact h3), Set.indicator_of_mem (by exact h2)]
    exact hw0 q

/-- **Reny's theorem**, p. 56: for a dataset of any cardinality, GARP is necessary and sufficient
for a quasiconcave rationalization. The rationalization is weakly increasing and gives an observed
bundle strictly more utility than every bundle that costs less; without the last property every
dataset would be rationalized by a constant. -/
theorem claim_3_4_reny (hX : Convex ℝ X) (D : Dataset κ X) :
    (∃ u : (ι → ℝ) → ℝ, QuasiconcaveOn ℝ X u ∧ MonotoneOn u X ∧ D.UtilityRationalizes u ∧
      ∀ k, ∀ y ∈ X, D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k → u y < u (D.x k)) ↔ D.GARP := by
  constructor
  · rintro ⟨u, -, -, h1, h2⟩
    have hu := represents_self (fun y : X => u y)
    rintro x y hxy ⟨k, rfl, hk⟩
    obtain ⟨hx, hle⟩ := strong_chain (D := D) hu.isPreference
      (fun k y hy => h1 k y y.2 hy) hxy (D.mem k)
    exact absurd (h2 k x hx hk) (not_lt.2 hle)
  · intro h
    obtain ⟨u, h1, h2, h3, h4⟩ := strong_reny_sufficiency D h
    refine ⟨u, fun c => ?_, h2.monotoneOn X, fun k y _ => h3 k y, fun k y _ => h4 k y⟩
    have h5 := (h1 c).inter hX
    convert h5 using 1
    ext z
    simp [and_comm]

/-! ### An infinite dataset without a concave rationalization -/

/-- A decreasing sequence with limit one: `1 + a / 4 ^ j` at `2 j` and `1 + b / 4 ^ j` at
`2 j + 1`. -/
noncomputable def strongLevel (a b : ℝ) (i : ℕ) : ℝ :=
  1 + (if i % 2 = 0 then a else b) / 4 ^ (i / 2)

theorem strongLevel_even (a b : ℝ) (j : ℕ) : strongLevel a b (2 * j) = 1 + a / 4 ^ j := by
  simp [strongLevel]

theorem strongLevel_odd (a b : ℝ) (j : ℕ) : strongLevel a b (2 * j + 1) = 1 + b / 4 ^ j := by
  have h1 : (2 * j + 1) % 2 = 1 := by lia
  have h2 : (2 * j + 1) / 2 = j := by lia
  simp [strongLevel, h1, h2]

theorem strongLevel_gt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    1 < strongLevel a b i := by
  rw [strongLevel]
  split_ifs
  · have := div_pos ha (pow_pos (by norm_num : (0 : ℝ) < 4) (i / 2))
    linarith
  · have := div_pos hb (pow_pos (by norm_num : (0 : ℝ) < 4) (i / 2))
    linarith

theorem strongLevel_strictAnti {a b : ℝ} (hab : b < a) (hb : a < 4 * b) :
    StrictAnti (strongLevel a b) := by
  refine strictAnti_nat_of_succ_lt fun i => ?_
  have h4 : ∀ j : ℕ, (0 : ℝ) < 4 ^ j := fun j => pow_pos (by norm_num) j
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [strongLevel_odd, strongLevel_even]
    have := div_lt_div_of_pos_right hab (h4 j)
    linarith
  · have h1 : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
    rw [h1, strongLevel_odd, strongLevel_even]
    have h2 : a / 4 ^ (j + 1) = a / 4 / 4 ^ j := by
      rw [pow_succ]
      have := (h4 j).ne'
      field_simp
    have := div_lt_div_of_pos_right (show a / 4 < b by linarith) (h4 j)
    rw [h2]
    linarith

/-- For every `i` the two corners of the budget line with intercepts `α i` and `β i` are demanded.
The lines shrink to the line with intercepts one, and the gaps between consecutive lines grow by the
factor two at one of the two axes, alternately. -/
noncomputable def strongLinesData : Dataset (ℕ × Bool) (Set.Ici (0 : Fin 2 → ℝ)) where
  x k := if k.2 then ![strongLevel 4 3 k.1, 0] else ![0, strongLevel (3 / 2) (1 / 2) k.1]
  p k := ![(strongLevel 4 3 k.1)⁻¹, (strongLevel (3 / 2) (1 / 2) k.1)⁻¹]
  mem k := by
    have h1 := strongLevel_gt_one (a := 4) (b := 3) (by norm_num) (by norm_num) k.1
    have h2 := strongLevel_gt_one (a := 3 / 2) (b := 1 / 2) (by norm_num) (by norm_num) k.1
    refine Set.mem_Ici.2 fun i => ?_
    split_ifs <;> fin_cases i
    · exact (zero_lt_one.trans h1).le
    · exact le_refl (0 : ℝ)
    · exact le_refl (0 : ℝ)
    · exact (zero_lt_one.trans h2).le
  price_pos k i := by
    have h1 := strongLevel_gt_one (a := 4) (b := 3) (by norm_num) (by norm_num) k.1
    have h2 := strongLevel_gt_one (a := 3 / 2) (b := 1 / 2) (by norm_num) (by norm_num) k.1
    fin_cases i
    · exact inv_pos.2 (zero_lt_one.trans h1)
    · exact inv_pos.2 (zero_lt_one.trans h2)

/-- Three points on a line and a concave function: if the lower gap is twice the upper one, so is,
at least, the difference of the values. -/
theorem strong_concave_gap {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {a b c : ℝ} (hc : 0 ≤ c)
    (hgap : b - c = 2 * (a - b)) (hab : b < a) : 2 * (f a - f b) ≤ f b - f c := by
  have h := hf.2 (Set.mem_Ici.2 (by linarith : 0 ≤ a)) (Set.mem_Ici.2 hc)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  have h1 : (2 / 3 : ℝ) • a + (1 / 3 : ℝ) • c = b := by
    rw [smul_eq_mul, smul_eq_mul]
    linarith
  rw [h1, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- **An infinite dataset may satisfy GARP without having a concave rationalization**, p. 56. By
`claim_3_4_reny` the data do have a quasiconcave one. -/
theorem claim_3_4_infinite_not_concave :
    ∃ D : Dataset (ℕ × Bool) (Set.Ici (0 : Fin 2 → ℝ)), D.GARP ∧
      ¬ ∃ u : (Fin 2 → ℝ) → ℝ, ConcaveOn ℝ (Set.Ici 0) u ∧ D.UtilityRationalizes u ∧
        ∀ x ∈ Set.Ici (0 : Fin 2 → ℝ), ∀ ε > 0, ∃ y ∈ Set.Ici (0 : Fin 2 → ℝ),
          dist x y < ε ∧ u x < u y := by
  let α : ℕ → ℝ := strongLevel 4 3
  let β : ℕ → ℝ := strongLevel (3 / 2) (1 / 2)
  have hα1 : ∀ i, 1 < α i := strongLevel_gt_one (by norm_num) (by norm_num)
  have hβ1 : ∀ i, 1 < β i := strongLevel_gt_one (by norm_num) (by norm_num)
  have hα0 : ∀ i, 0 < α i := fun i => zero_lt_one.trans (hα1 i)
  have hβ0 : ∀ i, 0 < β i := fun i => zero_lt_one.trans (hβ1 i)
  have hα : StrictAnti α := strongLevel_strictAnti (by norm_num) (by norm_num)
  have hβ : StrictAnti β := strongLevel_strictAnti (by norm_num) (by norm_num)
  have hp : ∀ k y, strongLinesData.p k ⬝ᵥ y = (α k.1)⁻¹ * y 0 + (β k.1)⁻¹ * y 1 := fun k y => by
    simp [strongLinesData, dotProduct, Fin.sum_univ_two, α, β]
  have hx1 : ∀ i, strongLinesData.x (i, true) = ![α i, 0] := fun i => rfl
  have hx2 : ∀ i, strongLinesData.x (i, false) = ![0, β i] := fun i => rfl
  have hself : ∀ k, strongLinesData.p k ⬝ᵥ strongLinesData.x k = 1 := by
    rintro ⟨i, _ | _⟩
    · rw [hp, hx2]
      simp [(hβ0 i).ne']
    · rw [hp, hx1]
      simp [(hα0 i).ne']
  have hcost : ∀ k l, (strongLinesData.p k ⬝ᵥ strongLinesData.x l ≤ 1 → k.1 ≤ l.1) ∧
      (strongLinesData.p k ⬝ᵥ strongLinesData.x l < 1 ↔ k.1 < l.1) := by
    rintro k ⟨j, _ | _⟩
    · rw [hp, hx2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
      rw [inv_mul_le_one₀ (hβ0 _), inv_mul_lt_one₀ (hβ0 _), hβ.le_iff_ge, hβ.lt_iff_gt]
      exact ⟨id, Iff.rfl⟩
    · rw [hp, hx1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      rw [inv_mul_le_one₀ (hα0 _), inv_mul_lt_one₀ (hα0 _), hα.le_iff_ge, hα.lt_iff_gt]
      exact ⟨id, Iff.rfl⟩
  refine ⟨strongLinesData, ?_, ?_⟩
  · rintro x y hxy ⟨k, rfl, hk⟩
    have key : ∃ j, x = strongLinesData.x j ∧ j.1 ≤ k.1 := by
      clear hk
      induction hxy using ReflTransGen.head_induction_on with
      | refl => exact ⟨k, rfl, le_rfl⟩
      | head hac _ ih =>
        obtain ⟨i, rfl, hi⟩ := hac
        obtain ⟨j, rfl, hj⟩ := ih
        rw [hself] at hi
        exact ⟨i, rfl, ((hcost i j).1 hi).trans hj⟩
    obtain ⟨j, rfl, hj⟩ := key
    rw [hself] at hk
    exact absurd ((hcost k j).2.1 hk) (not_lt.2 hj)
  · rintro ⟨u, hconc, hr, hL⟩
    have hstrict : ∀ k, ∀ y ∈ Set.Ici (0 : Fin 2 → ℝ), strongLinesData.p k ⬝ᵥ y < 1 →
        u y < u (strongLinesData.x k) := by
      intro k y hy hlt
      have hc : Continuous fun v : Fin 2 → ℝ => strongLinesData.p k ⬝ᵥ v :=
        Continuous.dotProduct continuous_const continuous_id
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) y hlt
      obtain ⟨z, hz, hyz, huz⟩ := hL y hy ε hε
      have h1 : strongLinesData.p k ⬝ᵥ z < 1 := hb (by rwa [Metric.mem_ball, dist_comm])
      exact huz.trans_le (hr k z hz (by rw [hself]; exact h1.le))
    let f : ℕ → ℝ := fun i => u ![α i, 0]
    have hf : ∀ i, f i = u ![0, β i] := by
      intro i
      refine le_antisymm ?_ ?_
      · refine hr (i, false) _ (strongLinesData.mem (i, true)) ?_
        rw [hself]
        exact (hself (i, true)).le
      · refine hr (i, true) _ (strongLinesData.mem (i, false)) ?_
        rw [hself]
        exact (hself (i, false)).le
    have hdec : ∀ i, f (i + 1) < f i := fun i =>
      hstrict (i, true) _ (strongLinesData.mem (i + 1, true))
        ((hcost (i, true) (i + 1, true)).2.2 (Nat.lt_succ_self i))
    have hanti : ∀ i, f i ≤ f 0 := fun i =>
      (strictAnti_nat_of_succ_lt hdec).antitone (Nat.zero_le i)
    have hlow : ∀ i, u ![1, 0] ≤ f i := by
      intro i
      refine hr (i, true) _ (Set.mem_Ici.2 fun j => by fin_cases j <;> norm_num) ?_
      rw [hself, hp]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      exact inv_le_one_of_one_le₀ (hα1 i).le
    have hc1 : ConcaveOn ℝ (Set.Ici 0) fun t : ℝ => u ![t, 0] := by
      refine ⟨convex_Ici 0, fun s hs t ht a b ha hb hab => ?_⟩
      have h := hconc.2 (x := ![s, 0]) (Set.mem_Ici.2 fun j => by
        fin_cases j
        · exact hs
        · exact le_refl (0 : ℝ)) (y := ![t, 0]) (Set.mem_Ici.2 fun j => by
        fin_cases j
        · exact ht
        · exact le_refl (0 : ℝ)) ha hb hab
      convert h using 2
      ext j
      fin_cases j <;> simp
    have hc2 : ConcaveOn ℝ (Set.Ici 0) fun t : ℝ => u ![0, t] := by
      refine ⟨convex_Ici 0, fun s hs t ht a b ha hb hab => ?_⟩
      have h := hconc.2 (x := ![0, s]) (Set.mem_Ici.2 fun j => by
        fin_cases j
        · exact le_refl (0 : ℝ)
        · exact hs) (y := ![0, t]) (Set.mem_Ici.2 fun j => by
        fin_cases j
        · exact le_refl (0 : ℝ)
        · exact ht) ha hb hab
      convert h using 2
      ext j
      fin_cases j <;> simp
    have hdouble : ∀ i, 2 * (f i - f (i + 1)) ≤ f (i + 1) - f (i + 2) := by
      intro i
      have h4 : ∀ j : ℕ, (0 : ℝ) < 4 ^ j := fun j => pow_pos (by norm_num) j
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · refine strong_concave_gap hc1 (hα0 _).le ?_ (hα (Nat.lt_succ_self _))
        have h1 : 2 * j + 2 = 2 * (j + 1) := by ring
        rw [h1]
        simp only [α]
        rw [strongLevel_even, strongLevel_odd, strongLevel_even, pow_succ]
        have := (h4 j).ne'
        field_simp
        ring
      · rw [hf, hf, hf]
        refine strong_concave_gap hc2 (hβ0 _).le ?_ (hβ (Nat.lt_succ_self _))
        have h1 : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
        have h2 : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by ring
        rw [h1, h2]
        simp only [β]
        rw [strongLevel_odd, strongLevel_even, strongLevel_odd, pow_succ]
        have := (h4 j).ne'
        field_simp
        ring
    have hgrow : ∀ n : ℕ, 2 ^ n * (f 0 - f 1) ≤ f n - f (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := hdouble n
        rw [pow_succ]
        linarith
    have h0 : 0 < f 0 - f 1 := sub_pos.2 (hdec 0)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((f 0 - u ![1, 0]) / (f 0 - f 1))
      (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ h0] at hn
    linarith [hgrow n, hanti n, hlow (n + 1)]

end CE.RationalDemand
