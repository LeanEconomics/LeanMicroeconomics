/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.PublicGoods

/-!
# The pivot mechanism and the impossibility of the first best

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.3.4 (pp. 50-54), and the
public goods part of Problem (b) (p. 75).

* `pivotMechanism` (Definition 3.8), `lemma_3_6`, `lemma_3_7`, `lemma_3_8`; `equation_3_24`.
* `groves_expost`: a mechanism with the first best rule in which the payment of each agent is
  `q*(θ) (c - ∑_{j ≠ i} θ_j)` plus any function of the other agents' types makes truth telling a
  dominant strategy (the remark on VCG mechanisms, p. 52).
* `proposition_3_7`: a first best mechanism that is incentive compatible and individually rational
  exists iff `∑ lo_i ≥ c` or `∑ hi_i ≤ c`. `proposition_3_7_ae` excludes also mechanisms that are
  first best with probability one only and balance the budget ex ante.
* `problem_3_b_public_IC_IR` and its variants: the first best rule can be combined with any
  two of incentive compatibility, individual rationality and ex post budget balance.

**Repair of the proof of Lemma 3.8** (p. 54). The printed argument for a strict deficit relies on
types `θ_i > lo_i` of the agents who are not pivotal. There need not be any: with two agents,
uniform types on `[0, 1]` and `c = 3/2`, everybody is pivotal whenever the good is produced
(`lemma_3_8_all_pivotal`). The deficit is strict whenever `∑ θ_i > c` and `θ_i > lo_i` for all `i`
(`pivot_deficit`), and this event has positive probability.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Sums over the other agents -/

/-- The sum of the other agents' types, `∑_{j ≠ i} θ_j`. -/
def othersSum (θ : ι → ℝ) (i : ι) : ℝ := ∑ j ∈ Finset.univ.erase i, θ j

theorem add_othersSum (θ : ι → ℝ) (i : ι) : θ i + othersSum θ i = ∑ j, θ j :=
  Finset.add_sum_erase _ _ (Finset.mem_univ i)

theorem othersSum_update (θ : ι → ℝ) (i : ι) (z : ℝ) :
    othersSum (Function.update θ i z) i = othersSum θ i :=
  Finset.sum_congr rfl fun _ hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _

theorem sum_update_eq (θ : ι → ℝ) (i : ι) (z : ℝ) :
    ∑ j, Function.update θ i z j = z + othersSum θ i := by
  rw [← add_othersSum _ i, othersSum_update, Function.update_self]

theorem measurable_othersSum (i : ι) : Measurable fun θ : ι → ℝ => othersSum θ i :=
  Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j

theorem othersSum_bounded (D : ι → TypeDensity) (i : ι) :
    ∃ B, ∀ θ, IsProfile D θ → |othersSum θ i| ≤ B := by
  refine ⟨∑ j ∈ Finset.univ.erase i, (|(D j).lo| + |(D j).hi|), fun θ hθ => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => MWG.MechanismDesign.re_abs_le_of_mem (hθ j))

/-- The first best rule after a report `z` of agent `i`. -/
theorem firstBestRule_update (c : ℝ) (θ : ι → ℝ) (i : ι) (z : ℝ) :
    firstBestRule c (Function.update θ i z) = if c ≤ z + othersSum θ i then 1 else 0 := by
  split_ifs with h
  · exact firstBestRule_of_le (by rwa [sum_update_eq])
  · exact firstBestRule_of_lt (by rw [sum_update_eq]; exact not_le.1 h)

theorem measurable_firstBestRule_update (c : ℝ) (i : ι) (z : ℝ) :
    Measurable fun θ : ι → ℝ => firstBestRule c (Function.update θ i z) := by
  have hm : Measurable (firstBestRule (ι := ι) c) :=
    measurable_one.indicator (measurableSet_le measurable_const
      (Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j))
  exact hm.comp ((measurable_replace i).comp measurable_prodMk_left)

/-- The social surplus at the first best: `q*(z, θ_{-i}) (z + ∑_{j ≠ i} θ_j - c)` is the positive
part of the bracket. -/
theorem firstBestRule_update_mul (c : ℝ) (θ : ι → ℝ) (i : ι) (z : ℝ) :
    firstBestRule c (Function.update θ i z) * (z + othersSum θ i - c) =
      max (z + othersSum θ i - c) 0 := by
  rw [firstBestRule_update]
  split_ifs with h
  · rw [one_mul, max_eq_left (by linarith)]
  · rw [zero_mul, max_eq_right (by linarith)]

/-! ### The pivot mechanism -/

/-- **Definition 3.8** (Börgers, p. 51): the pivot mechanism,
`t_i(θ) = lo_i q*(lo_i, θ_{-i}) + (q*(θ) - q*(lo_i, θ_{-i})) (c - ∑_{j ≠ i} θ_j)`. -/
noncomputable def pivotMechanism (D : ι → TypeDensity) (c : ℝ) : PublicMechanism ι where
  q := firstBestRule c
  t θ i := (D i).lo * firstBestRule c (Function.update θ i (D i).lo) +
    (firstBestRule c θ - firstBestRule c (Function.update θ i (D i).lo)) * (c - othersSum θ i)

/-- The remark on VCG mechanisms (Börgers, p. 52): if the payment of agent `i` is the term
`q*(θ) (c - ∑_{j ≠ i} θ_j)`, which aligns her interest with social welfare, plus a term `h i θ` that
does not depend on her report, then truth telling is optimal whatever the others' types are. -/
theorem groves_expost (c : ℝ) {h : ι → (ι → ℝ) → ℝ}
    (hh : ∀ i θ z, h i (Function.update θ i z) = h i θ) (i : ι) (y : ι → ℝ) (x z : ℝ) :
    x * firstBestRule c (Function.update y i z) -
        (firstBestRule c (Function.update y i z) * (c - othersSum (Function.update y i z) i) +
          h i (Function.update y i z)) ≤
      x * firstBestRule c (Function.update y i x) -
        (firstBestRule c (Function.update y i x) * (c - othersSum (Function.update y i x) i) +
          h i (Function.update y i x)) := by
  rw [hh, hh, othersSum_update, othersSum_update]
  have h1 := firstBestRule_update_mul c y i x
  have h2 : firstBestRule c (Function.update y i z) * (x + othersSum y i - c) ≤
      max (x + othersSum y i - c) 0 := by
    rw [firstBestRule_update]
    split_ifs
    · rw [one_mul]; exact le_max_left _ _
    · rw [zero_mul]; exact le_max_right _ _
  linarith

/-- The payoff of type `x` of agent `i` in the pivot mechanism when she tells the truth: the part of
the social surplus that is due to the difference between `x` and the lowest type. -/
theorem pivot_payoff (D : ι → TypeDensity) (c : ℝ) (y : ι → ℝ) (i : ι) (x : ℝ) :
    x * (pivotMechanism D c).q (Function.update y i x) -
        (pivotMechanism D c).t (Function.update y i x) i =
      max (x + othersSum y i - c) 0 - max ((D i).lo + othersSum y i - c) 0 := by
  rw [← firstBestRule_update_mul c y i x, ← firstBestRule_update_mul c y i (D i).lo]
  simp only [pivotMechanism, Function.update_idem, othersSum_update]
  ring

theorem pivot_dominant (D : ι → TypeDensity) (c : ℝ) (y : ι → ℝ) (i : ι) (x z : ℝ) :
    x * (pivotMechanism D c).q (Function.update y i z) -
        (pivotMechanism D c).t (Function.update y i z) i ≤
      x * (pivotMechanism D c).q (Function.update y i x) -
        (pivotMechanism D c).t (Function.update y i x) i := by
  have := groves_expost c (h := fun i θ => firstBestRule c (Function.update θ i (D i).lo) *
    ((D i).lo - (c - othersSum θ i)))
    (fun i θ z => by simp only [Function.update_idem, othersSum_update]) i y x z
  simp only [pivotMechanism]
  linarith

theorem pivot_admissible (D : ι → TypeDensity) (c : ℝ) :
    (pivotMechanism D c).toDirect.IsAdmissible D := by
  have hq := (firstBestRule_isDecisionRule D c).1
  have h01 : ∀ θ : ι → ℝ, |firstBestRule c θ| ≤ 1 := fun θ => by
    rcases le_or_gt c (∑ i, θ i) with h | h
    · rw [firstBestRule_of_le h, abs_one]
    · rw [firstBestRule_of_lt h, abs_zero]; exact zero_le_one
  refine admissible_of_bounded hq.isAdmissibleRule (fun i => ?_) fun i => ?_
  · have h1 := measurable_firstBestRule_update c i (D i).lo
    exact (h1.const_mul _).add ((hq.measurable.sub h1).mul
      ((measurable_othersSum i).const_sub c))
  · obtain ⟨B, hB⟩ := othersSum_bounded D i
    refine ⟨|(D i).lo| * 1 + (1 + 1) * (|c| + B), fun θ hθ => ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h01 _) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (h01 _) (h01 _)))
        ((abs_sub _ _).trans (add_le_add le_rfl (hB θ hθ))) (abs_nonneg _) (by norm_num)

/-- **Lemma 3.6** (Börgers, p. 51). The pivot mechanism is incentive compatible and individually
rational. Moreover truth telling is a dominant strategy, no type ever gets a negative utility, and
the lowest types have expected utility zero. -/
theorem lemma_3_6 (D : ι → TypeDensity) (c : ℝ) :
    (pivotMechanism D c).IsImplementable D ∧
      (∀ i y x z, x * (pivotMechanism D c).q (Function.update y i z) -
          (pivotMechanism D c).t (Function.update y i z) i ≤
        x * (pivotMechanism D c).q (Function.update y i x) -
          (pivotMechanism D c).t (Function.update y i x) i) ∧
      (∀ θ, IsProfile D θ → ∀ i, 0 ≤
        θ i * (pivotMechanism D c).q θ - (pivotMechanism D c).t θ i) ∧
      ∀ i, (pivotMechanism D c).toDirect.U D i (D i).lo = 0 := by
  have hA := pivot_admissible D c
  have h1 : ∀ θ, IsProfile D θ → ∀ i, 0 ≤
      θ i * (pivotMechanism D c).q θ - (pivotMechanism D c).t θ i := fun θ hθ i => by
    have := pivot_payoff D c θ i (θ i)
    rw [Function.update_eq_self] at this
    rw [this]
    exact sub_nonneg.2 (max_le_max_right 0 (by linarith [(hθ i).1]))
  refine ⟨⟨(firstBestRule_isDecisionRule D c).1, hA,
    isIC_of_expost hA fun i y _ x _ z _ => pivot_dominant D c y i x z,
    isIR_of_expost hA h1⟩, fun i y x z => pivot_dominant D c y i x z, h1, fun i => ?_⟩
  have h2 := DirectMechanism.expectedUtility_eq hA (D i).lo (lo_mem (D i))
  change (D i).lo * _ - _ = _
  rw [← h2]
  have h3 : ∀ y, (D i).lo * (pivotMechanism D c).toDirect.q (Function.update y i (D i).lo) i -
      (pivotMechanism D c).toDirect.t (Function.update y i (D i).lo) i = 0 := fun y => by
    have := pivot_payoff D c y i (D i).lo
    rw [sub_self] at this
    exact this
  simp only [DirectMechanism.expectedUtility, h3, integral_zero]

/-- **Lemma 3.7** (Börgers, p. 52). No incentive compatible, individually rational mechanism that
implements the first best rule has a larger expected budget surplus than the pivot mechanism. It is
enough that the rule is first best with probability one. -/
theorem lemma_3_7 {D : ι → TypeDensity} {c : ℝ} {M : PublicMechanism ι} (hM : M.IsImplementable D)
    (hq : ∀ᵐ θ ∂prior D, M.q θ = firstBestRule c θ) :
    M.profit D c ≤ (pivotMechanism D c).profit D c := by
  obtain ⟨h1, -, -, h2⟩ := lemma_3_6 D c
  have h3 := PublicMechanism.equation_3_20 (c := c) h1.rule h1.admissible h1.isIC
  simp only [h2, Finset.sum_const_zero, sub_zero] at h3
  refine (PublicMechanism.profit_le hM).trans_eq ?_
  rw [h3]
  refine integral_congr_ae ?_
  filter_upwards [hq] with θ hθ
  rw [hθ]; rfl

/-- The payments in the pivot mechanism when the good is produced: a pivotal agent, whose lowest
type would lead to no production, pays `c - ∑_{j ≠ i} θ_j`; the others pay `lo_i`. -/
theorem pivot_payment_of_le (D : ι → TypeDensity) {c : ℝ} {θ : ι → ℝ} (h : c ≤ ∑ i, θ i) (i : ι) :
    (pivotMechanism D c).t θ i =
      if (D i).lo + othersSum θ i < c then c - othersSum θ i else (D i).lo := by
  simp only [pivotMechanism, firstBestRule_of_le h, firstBestRule_update]
  by_cases h1 : (D i).lo + othersSum θ i < c
  · simp [h1, not_le.2 h1]
  · simp [h1, not_lt.1 h1]

/-- If the good is not produced nobody pays (Börgers, p. 53). -/
theorem pivot_payment_of_lt (D : ι → TypeDensity) {c : ℝ} {θ : ι → ℝ} (hθ : IsProfile D θ)
    (h : ∑ i, θ i < c) (i : ι) : (pivotMechanism D c).t θ i = 0 := by
  have h1 : ¬c ≤ (D i).lo + othersSum θ i := by
    have := add_othersSum θ i
    have := (hθ i).1
    linarith
  simp [pivotMechanism, firstBestRule_of_lt h, firstBestRule_update, h1]

/-- **(3.24)** (Börgers, p. 53). If the good is produced and `P` is the set of the pivotal agents,
the payments add up to `|P| c - (|P| - 1) ∑ θ_j - ∑_{i ∉ P} (θ_i - lo_i)`. -/
theorem equation_3_24 (D : ι → TypeDensity) {c : ℝ} {θ : ι → ℝ} (h : c ≤ ∑ i, θ i)
    {P : Finset ι} (hP : ∀ i, i ∈ P ↔ (D i).lo + othersSum θ i < c) :
    ∑ i, (pivotMechanism D c).t θ i =
      P.card * c - (P.card - 1) * ∑ j, θ j - ∑ i ∈ Pᶜ, (θ i - (D i).lo) := by
  have h1 : ∑ i ∈ P, (pivotMechanism D c).t θ i = ∑ i ∈ P, (c - ∑ j, θ j + θ i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pivot_payment_of_le D h, ← add_othersSum θ i]
    simp only [(hP i).1 hi, ↓reduceIte]
    ring
  have h2 : ∑ i ∈ Pᶜ, (pivotMechanism D c).t θ i = ∑ i ∈ Pᶜ, (D i).lo := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pivot_payment_of_le D h]
    simp only [mt (hP i).2 (Finset.mem_compl.1 hi), ↓reduceIte]
  have h3 := Finset.sum_add_sum_compl P θ
  rw [← Finset.sum_add_sum_compl P, h1, h2, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_sub_distrib, nsmul_eq_mul, ← h3]
  ring

/-- The ex post deficit of the pivot mechanism (Börgers, pp. 53-54). If `∑ lo_i < c` the payments
never exceed the cost. They are smaller than the cost whenever `∑ θ_i > c` and every type is above
the lowest one. The second part repairs the proof of Lemma 3.8. -/
theorem pivot_deficit [Nontrivial ι] {D : ι → TypeDensity} {c : ℝ} (hc : ∑ i, (D i).lo < c)
    {θ : ι → ℝ} (hθ : IsProfile D θ) :
    ∑ i, (pivotMechanism D c).t θ i ≤ c * (pivotMechanism D c).q θ ∧
      (c < ∑ i, θ i → (∀ i, (D i).lo < θ i) →
        ∑ i, (pivotMechanism D c).t θ i < c * (pivotMechanism D c).q θ) := by
  rcases lt_or_ge (∑ i, θ i) c with h | h
  · refine ⟨?_, fun h' => absurd h h'.not_gt⟩
    have : (pivotMechanism D c).q θ = 0 := firstBestRule_of_lt h
    simp [pivot_payment_of_lt D hθ h, this]
  have hq : (pivotMechanism D c).q θ = 1 := firstBestRule_of_le h
  rw [hq, mul_one]
  set e := ∑ i, θ i - c
  have he : 0 ≤ e := sub_nonneg.2 h
  have ht : ∀ i, (pivotMechanism D c).t θ i = θ i - min (θ i - (D i).lo) e := fun i => by
    have h1 := add_othersSum θ i
    rw [pivot_payment_of_le D h]
    split_ifs with h2
    · rw [min_eq_right (by simp only [e]; linarith)]; simp only [e]; linarith
    · rw [min_eq_left (by simp only [e]; linarith)]; linarith
  have hsum : ∑ i, (pivotMechanism D c).t θ i = c + e - ∑ i, min (θ i - (D i).lo) e := by
    simp only [ht, Finset.sum_sub_distrib, e]; ring
  have hm : ∀ i ∈ Finset.univ, 0 ≤ min (θ i - (D i).lo) e := fun i _ =>
    le_min (sub_nonneg.2 (hθ i).1) he
  rw [hsum]
  by_cases hbig : ∃ i, e ≤ θ i - (D i).lo
  · obtain ⟨i, hi⟩ := hbig
    have h1 := Finset.single_le_sum hm (Finset.mem_univ i)
    rw [min_eq_right hi] at h1
    refine ⟨by linarith, fun h2 h3 => ?_⟩
    obtain ⟨j, hj⟩ := exists_ne i
    have h4 : e + min (θ j - (D j).lo) e ≤ ∑ i, min (θ i - (D i).lo) e := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
        fun k hk _ => hm k hk
      rwa [Finset.sum_pair hj.symm, min_eq_right hi] at this
    have h5 : 0 < min (θ j - (D j).lo) e := lt_min (sub_pos.2 (h3 j)) (sub_pos.2 h2)
    linarith
  · have h1 : ∑ i, min (θ i - (D i).lo) e = ∑ i, θ i - ∑ i, (D i).lo := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => min_eq_left (not_le.1 fun h => hbig ⟨i, h⟩).le
    have h2 : c + e = ∑ i, θ i := by simp only [e]; ring
    rw [h1, h2]
    exact ⟨by linarith, fun _ _ => by linarith⟩

/-- The gap in the printed proof of Lemma 3.8 (Börgers, p. 54): with two agents, types in `[0, 1]`
and `c = 3/2`, whenever the good is produced both agents are pivotal, so that no agent `i ∉ P` with
`θ_i > lo_i` exists, on whom the printed argument relies. -/
theorem lemma_3_8_all_pivotal {θ : Fin 2 → ℝ}
    (hθ : IsProfile (fun _ => MWG.MechanismDesign.uniform01) θ) (i : Fin 2) :
    MWG.MechanismDesign.uniform01.lo + othersSum θ i < 3 / 2 := by
  have h0 : MWG.MechanismDesign.uniform01.lo = 0 := rfl
  have h1 : ∀ j, θ j ≤ 1 := fun j => (hθ j).2
  have h2 := add_othersSum θ i
  rw [Fin.sum_univ_two] at h2
  have := h1 0
  have := h1 1
  fin_cases i <;> simp at h2 ⊢ <;> linarith

/-! ### Events of positive probability -/

omit [DecidableEq ι] in
/-- Every number in `[∑ lo_i, ∑ hi_i)` is the sum of types `lo_i ≤ r_i < hi_i`. -/
theorem exists_types_with_sum (D : ι → TypeDensity) {v : ℝ} (h1 : ∑ i, (D i).lo ≤ v)
    (h2 : v < ∑ i, (D i).hi) : ∃ r : ι → ℝ, (∀ i, (D i).lo ≤ r i ∧ r i < (D i).hi) ∧
      ∑ i, r i = v := by
  set L := ∑ i, (D i).lo
  set H := ∑ i, (D i).hi
  have hd : 0 < H - L := by linarith
  set s := (H - v) / (H - L)
  have hs0 : 0 < s := div_pos (by linarith) hd
  have hs1 : s ≤ 1 := (div_le_one hd).2 (by linarith)
  refine ⟨fun i => (D i).hi - s * ((D i).hi - (D i).lo), fun i => ?_, ?_⟩
  · have := sub_pos.2 (D i).lo_lt_hi
    exact ⟨by nlinarith, by linarith [mul_pos hs0 this]⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    change H - (H - v) / (H - L) * (H - L) = v
    rw [div_mul_cancel₀ _ hd.ne']
    ring

omit [DecidableEq ι] in
/-- With positive probability every type is above a given `r_i < hi_i`. -/
theorem prior_above_pos (D : ι → TypeDensity) {r : ι → ℝ}
    (hr : ∀ i, (D i).lo ≤ r i ∧ r i < (D i).hi) :
    0 < prior D (Set.univ.pi fun i => Set.Ioo (r i) (D i).hi) := by
  have := fun j => (D j).isProbabilityMeasure
  rw [prior, Measure.pi_pi]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    ((D i).measure_Ioo_pos (hr i).1 (hr i).2 le_rfl).ne')

/-- **Lemma 3.8** (Börgers, p. 53). If `∑ lo_i < c < ∑ hi_i`, the expected budget surplus of the
pivot mechanism is negative. -/
theorem lemma_3_8 [Nontrivial ι] {D : ι → TypeDensity} {c : ℝ} (h1 : ∑ i, (D i).lo < c)
    (h2 : c < ∑ i, (D i).hi) : (pivotMechanism D c).profit D c < 0 := by
  have hA := pivot_admissible D c
  have hs : Integrable (fun θ => ∑ i, (pivotMechanism D c).t θ i) (prior D) :=
    integrable_finsetSum _ fun i _ => hA.integrable_t i
  have hq := ((firstBestRule_isDecisionRule D c).1.integrable).const_mul c
  have hle : ∀ᵐ θ ∂prior D,
      ∑ i, (pivotMechanism D c).t θ i ≤ c * (pivotMechanism D c).q θ := by
    filter_upwards [ae_isProfile D] with θ hθ using (pivot_deficit h1 hθ).1
  have e : (pivotMechanism D c).toDirect.revenue D =
      ∫ θ, ∑ i, (pivotMechanism D c).t θ i ∂prior D := (integral_sum_payments hA).symm
  rw [PublicMechanism.profit, e, sub_neg]
  refine lt_of_le_of_ne (integral_mono_ae hs hq hle) fun h3 => ?_
  have h4 := (integral_eq_iff_of_ae_le hs hq hle).1 h3
  obtain ⟨r, hr, hrs⟩ := exists_types_with_sum D h1.le h2
  refine (prior_above_pos D hr).ne' (measure_mono_null (fun θ hθ => ?_) (ae_iff.1 h4))
  have h5 : ∀ i, r i < θ i ∧ θ i < (D i).hi := fun i => hθ i (Set.mem_univ i)
  have h6 : IsProfile D θ := fun i => ⟨(hr i).1.trans (h5 i).1.le, (h5 i).2.le⟩
  refine ((pivot_deficit h1 h6).2 ?_ fun i => (hr i).1.trans_lt (h5 i).1).ne
  rw [← hrs]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => (h5 i).1

omit [DecidableEq ι] in
/-- The first best rule violates the constraint (3.30) in the nontrivial case. -/
theorem firstBest_virtual_neg [Nontrivial ι] {D : ι → TypeDensity} {c : ℝ}
    (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi) :
    ∫ θ, firstBestRule c θ * virtualSurplus D c θ ∂prior D < 0 := by
  classical
  obtain ⟨h3, -, -, h4⟩ := lemma_3_6 D c
  have h5 := PublicMechanism.equation_3_20 (c := c) h3.rule h3.admissible h3.isIC
  simp only [h4, Finset.sum_const_zero, sub_zero] at h5
  have := lemma_3_8 h1 h2
  rw [h5] at this
  exact this

/-! ### Proposition 3.7 -/

/-- **Proposition 3.7, impossibility** (Börgers, p. 50). If `∑ lo_i < c < ∑ hi_i`, no incentive
compatible, individually rational and ex ante budget balanced mechanism has a decision rule that is
first best with probability one. -/
theorem proposition_3_7_ae [Nontrivial ι] {D : ι → TypeDensity} {c : ℝ}
    (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi) {M : PublicMechanism ι}
    (hM : M.IsFeasible D c) : ¬∀ᵐ θ ∂prior D, M.q θ = firstBestRule c θ := fun hq => by
  have h3 := (PublicMechanism.isExAnteBalanced_iff_profit hM.implementable.admissible).1
    hM.balanced
  have h4 := lemma_3_7 hM.implementable hq
  have h5 := lemma_3_8 h1 h2
  linarith

/-- The first trivial case (Börgers, p. 51): if `∑ lo_i ≥ c`, the good is always produced and agent
`i` pays a fixed share of the cost, `c/N` if all lowest types are equal. -/
theorem proposition_3_7_always [Nonempty ι] {D : ι → TypeDensity} {c : ℝ}
    (h : c ≤ ∑ i, (D i).lo) :
    ∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.IsImplementable D ∧
      (∀ θ, M.q θ = 1) ∧
      ∀ θ i, M.t θ i = (D i).lo - (∑ j, (D j).lo - c) / Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set p : ι → ℝ := fun i => (D i).lo - (∑ j, (D j).lo - c) / Fintype.card ι
  have hp : ∀ i, p i ≤ (D i).lo := fun i =>
    sub_le_self _ (div_nonneg (sub_nonneg.2 h) hN.le)
  have hr : IsDecisionRule D fun _ : ι → ℝ => (1 : ℝ) :=
    ⟨measurable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  have hA : (PublicMechanism.toDirect ⟨fun _ => 1, fun _ => p⟩).IsAdmissible D :=
    admissible_of_bounded hr.isAdmissibleRule (fun _ => measurable_const)
      fun i => ⟨|p i|, fun _ _ => le_rfl⟩
  refine ⟨⟨fun _ => 1, fun _ => p⟩, fun θ hθ => ?_, ⟨hr, hA,
    isIC_of_expost hA fun _ _ _ _ _ _ _ => le_rfl,
    isIR_of_expost hA fun θ hθ i => ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
  · have h1 : firstBestRule c θ = 1 :=
      firstBestRule_of_le (h.trans (Finset.sum_le_sum fun i _ => (hθ i).1))
    rw [h1]
    refine ⟨rfl, ?_⟩
    simp only [p, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN.ne']
    ring
  · change 0 ≤ θ i * 1 - p i
    linarith [hp i, (hθ i).1]

/-- The second trivial case (Börgers, p. 51): if `∑ hi_i ≤ c`, the good is produced with probability
zero and with probability one nobody pays anything. (If `∑ hi_i = c`, rule (3.21) produces the good
when all agents have the highest type; they pay their valuations then.) -/
theorem proposition_3_7_never [Nontrivial ι] {D : ι → TypeDensity} {c : ℝ}
    (h : ∑ i, (D i).hi ≤ c) :
    ∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.IsImplementable D ∧
      ∀ᵐ θ ∂prior D, M.q θ = 0 ∧ ∀ i, M.t θ i = 0 := by
  have := isProbabilityMeasure_prior D
  have hr := (firstBestRule_isDecisionRule D c).1
  have hA : (PublicMechanism.toDirect ⟨firstBestRule c, fun θ i => θ i * firstBestRule c θ⟩
      ).IsAdmissible D := by
    refine admissible_of_bounded hr.isAdmissibleRule
      (fun i => (measurable_pi_apply i).mul hr.measurable)
      fun i => ⟨(|(D i).lo| + |(D i).hi|) * 1, fun θ hθ => ?_⟩
    change |θ i * firstBestRule c θ| ≤ _
    rw [abs_mul]
    refine mul_le_mul (MWG.MechanismDesign.re_abs_le_of_mem (hθ i)) ?_ (abs_nonneg _)
      (by positivity)
    have := hr.mem_Icc θ hθ
    rw [abs_of_nonneg this.1]; exact this.2
  have hzero : ∀ (i : ι), ∀ z ∈ Set.Icc (D i).lo (D i).hi, ∀ᵐ y ∂prior D,
      firstBestRule c (Function.update y i z) = 0 := fun i z hz => by
    obtain ⟨j, hj⟩ := exists_ne i
    filter_upwards [ae_isProfile D, ae_type_ne D j (g := fun _ => (D j).hi) measurable_const
      fun _ _ => rfl] with y hy hyj
    refine firstBestRule_of_lt ((Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      ).trans_le h)
    · exact (isProfile_update hy hz k).2
    · rw [Function.update_of_ne hj]
      exact lt_of_le_of_ne (hy j).2 hyj
  refine ⟨⟨firstBestRule c, fun θ i => θ i * firstBestRule c θ⟩, fun θ hθ => ⟨rfl, ?_⟩,
    ⟨hr, hA, ?_, isIR_of_expost hA fun θ _ i => ?_⟩, ?_⟩
  · change ∑ i, θ i * firstBestRule c θ = _
    rw [← Finset.sum_mul]
    rcases lt_or_ge (∑ i, θ i) c with h1 | h1
    · rw [firstBestRule_of_lt h1]; simp
    · rw [le_antisymm ((Finset.sum_le_sum fun i _ => (hθ i).2).trans h) h1]
  · rw [DirectMechanism.isIC_iff_equilibrium hA]
    have h0 : ∀ i, ∀ x, ∀ z ∈ Set.Icc (D i).lo (D i).hi, (PublicMechanism.toDirect
        ⟨firstBestRule c, fun θ i => θ i * firstBestRule c θ⟩).expectedUtility D i x z = 0 :=
      fun i x z hz => by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hzero i z hz] with y hy
        simp [PublicMechanism.toDirect, hy]
    intro i x hx z hz
    rw [h0 i x z hz, h0 i x x hx]
  · change 0 ≤ θ i * firstBestRule c θ - θ i * firstBestRule c θ
    rw [sub_self]
  · obtain ⟨i, -⟩ := exists_pair_ne ι
    have hm : MeasurableSet {θ : ι → ℝ | firstBestRule c θ = 0} :=
      measurableSet_eq_fun hr.measurable measurable_const
    have := (ae_prior_iff_interim D i hm).2 (by
      filter_upwards [ae_type_mem (D i)] with z hz using hzero i z hz)
    filter_upwards [this] with θ hθ
    have hθ : firstBestRule c θ = 0 := hθ
    exact ⟨hθ, fun i => mul_eq_zero_of_right (θ i) hθ⟩

/-- **Proposition 3.7** (Börgers, p. 50). An incentive compatible and individually rational first
best mechanism exists iff `∑ lo_i ≥ c` or `∑ hi_i ≤ c`. -/
theorem proposition_3_7 [Nontrivial ι] (D : ι → TypeDensity) (c : ℝ) :
    (∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.IsImplementable D) ↔
      c ≤ ∑ i, (D i).lo ∨ ∑ i, (D i).hi ≤ c := by
  constructor
  · rintro ⟨M, hM, hI⟩
    by_contra! h
    refine proposition_3_7_ae h.1 h.2 (M := M) ⟨hI, ?_⟩ ?_
    · refine claim_3_3_expost_imp_exante hI.admissible (hI.rule.integrable.const_mul c)
        fun θ hθ => ?_
      obtain ⟨h1, h2⟩ := hM θ hθ
      change c * M.q θ ≤ ∑ i, M.t θ i
      rw [h1, h2]
    · filter_upwards [ae_isProfile D] with θ hθ using (hM θ hθ).1
  · rintro (h | h)
    · obtain ⟨M, h1, h2, -⟩ := proposition_3_7_always h
      exact ⟨M, h1, h2⟩
    · obtain ⟨M, h1, h2, -⟩ := proposition_3_7_never h
      exact ⟨M, h1, h2⟩

/-- **Proposition 3.7** in the notation of the book: all agents have the type interval `[lo, hi]`,
and the condition is `N lo ≥ c` or `N hi ≤ c`. -/
theorem proposition_3_7_common [Nontrivial ι] (D : ι → TypeDensity) (c lo hi : ℝ)
    (hlo : ∀ i, (D i).lo = lo) (hhi : ∀ i, (D i).hi = hi) :
    (∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.IsImplementable D) ↔
      c ≤ Fintype.card ι * lo ∨ Fintype.card ι * hi ≤ c := by
  rw [proposition_3_7]
  simp only [hlo, hhi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Problem (b): two of the three properties -/

/-- **Problem (b), public good** (Börgers, p. 75), incentive compatibility and individual
rationality: the pivot mechanism, whatever the cost is. -/
theorem problem_3_b_public_IC_IR (D : ι → TypeDensity) (c : ℝ) :
    ∃ M : PublicMechanism ι, M.q = firstBestRule c ∧ M.IsImplementable D :=
  ⟨pivotMechanism D c, rfl, (lemma_3_6 D c).1⟩

/-- **Problem (b), public good** (Börgers, p. 75), incentive compatibility and ex post budget
balance: the payments of a VCG mechanism are shifted by constants until it has no expected deficit,
and then Proposition 3.6 is applied. (That this is possible without individual rationality is a
result of d'Aspremont and Gérard-Varet, 1979, mentioned on p. 73.) -/
theorem problem_3_b_public_IC_BB [Nontrivial ι] (D : ι → TypeDensity) (c : ℝ) :
    ∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.q = firstBestRule c ∧
      M.toDirect.IsAdmissible D ∧ M.toDirect.IsIC D := by
  obtain ⟨h1, -⟩ := lemma_3_6 D c
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set I := ∫ θ, firstBestRule c θ * virtualSurplus D c θ ∂prior D
  obtain ⟨M, h2, h3, h4, -, -, h5⟩ := exists_balanced_mechanism (c := c) h1.rule
    (fun i => DirectMechanism.lemma_3_1 h1.isIC i) (u := fun _ => I / Fintype.card ι) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne']; rfl)
  exact ⟨M, fun θ _ => ⟨by rw [h2]; rfl, h5 θ⟩, h2, h3, h4⟩

/-- **Problem (b), public good** (Börgers, p. 75), individual rationality and ex post budget
balance: when the good is produced everybody pays her valuation minus an equal share of the social
surplus. No type vector gives any agent a negative utility. -/
theorem problem_3_b_public_IR_BB [Nonempty ι] (D : ι → TypeDensity) (c : ℝ) :
    ∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.q = firstBestRule c ∧
      M.toDirect.IsAdmissible D ∧ M.toDirect.IsIR D ∧
      ∀ θ i, 0 ≤ θ i * M.q θ - M.t θ i := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hr := (firstBestRule_isDecisionRule D c).1
  set M : PublicMechanism ι := ⟨firstBestRule c,
    fun θ i => firstBestRule c θ * (θ i - socialSurplus c θ / Fintype.card ι)⟩ with hMdef
  have hA : M.toDirect.IsAdmissible D := by
    refine admissible_of_bounded hr.isAdmissibleRule (fun i => hr.measurable.mul
      ((measurable_pi_apply i).sub ((measurable_socialSurplus c).div_const _))) fun i => ?_
    refine ⟨1 * (|(D i).lo| + |(D i).hi| +
      ((∑ j, (|(D j).lo| + |(D j).hi|)) + |c|) / Fintype.card ι), fun θ hθ => ?_⟩
    change |firstBestRule c θ * (θ i - socialSurplus c θ / Fintype.card ι)| ≤ _
    rw [abs_mul]
    have h01 := hr.mem_Icc θ hθ
    refine mul_le_mul (by rw [abs_of_nonneg h01.1]; exact h01.2) ?_ (abs_nonneg _) zero_le_one
    refine (abs_sub _ _).trans
      (add_le_add (MWG.MechanismDesign.re_abs_le_of_mem (hθ i)) ?_)
    rw [abs_div, abs_of_pos hN]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) hN.le
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => MWG.MechanismDesign.re_abs_le_of_mem (hθ j))
  have h0 : ∀ θ i, 0 ≤ θ i * M.q θ - M.t θ i := fun θ i => by
    have e : θ i * M.q θ - M.t θ i =
        firstBestRule c θ * (socialSurplus c θ / Fintype.card ι) := by
      simp only [hMdef]; ring
    rw [e]
    rcases lt_or_ge (∑ i, θ i) c with h | h
    · rw [firstBestRule_of_lt h, zero_mul]
    · rw [firstBestRule_of_le h, one_mul]
      exact div_nonneg (sub_nonneg.2 h) hN.le
  refine ⟨M, fun θ _ => ⟨rfl, ?_⟩, rfl, hA, isIR_of_expost hA fun θ _ i => h0 θ i, h0⟩
  change ∑ i, firstBestRule c θ * (θ i - socialSurplus c θ / Fintype.card ι) = _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hN.ne', socialSurplus, sub_sub_cancel, mul_comm]

end Borgers.BayesianExamples
