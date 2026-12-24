/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEquilibriumExistence.CutoffStrategies
import KrishnaExtensions.AsymmetricAuctions
import KrishnaFoundations.DistributionExamples

/-!
# The first-price auction with discrete bids

Krishna, *Auction Theory*, Appendix G, pp. 299-302. The bidders have independent private values with
any laws `μ_j`, and only the bids `b^t = (t / T) ω`, `t = 0, …, T`, are allowed.

* `bidLevel ω T t = b^t`, `gridBids ω T = B^T`, `IsDiscreteEq`: a Bayesian-Nash equilibrium when
  all bids, including those of a deviating bidder, are restricted to a set `B`.
* The book's `H_i(b)` is `winChance 0 μ β i b`, the probability of winning with the bid `b`.
  `equation_G_1` is its formula. In the book's formula the number `k` of other bidders who make the
  same bid is a random variable outside of the probability. The second term is a sum over the values
  of `k`, and no fixed number `k` would do (`equation_G_1_printed_false`).
* `bestBids`: the set `BR_i(x)` of (G.2).
* `lemma_G_1`: higher values have higher best responses, provided that the lowest bid `0` wins with
  positive probability. Without this condition the lemma is false (`lemma_G_1_printed_false`): if
  the bids `0` and `b¹` never win, both are best responses at all low values. The same condition is
  needed for best responses to be nondecreasing (`claim_G_e`, `claim_G_e_printed_false`).
* `equation_G_4`: a nondecreasing strategy is represented by its cutoffs, and the bids at the
  cutoffs do not affect any winning probability (`claim_G_d`). The bid at a cutoff is one of
  the two neighbouring bids only if no cutoffs coincide there (`claim_G_cutoff`).
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.Extensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Allowed bids -/

/-- Krishna, p. 300: the bid `b^t = (t / T) ω`. -/
noncomputable def bidLevel (ω : ℝ) (T t : ℕ) : ℝ := t / T * ω

/-- Krishna, p. 300: the finite set `B^T` of allowed bids. -/
def gridBids (ω : ℝ) (T : ℕ) : Set ℝ := {b | ∃ t ≤ T, b = bidLevel ω T t}

theorem bidLevel_zero (ω : ℝ) (T : ℕ) : bidLevel ω T 0 = 0 := by simp [bidLevel]

theorem bidLevel_mono {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) : Monotone (bidLevel ω T) := fun s t h => by
  unfold bidLevel
  have : (s : ℝ) ≤ t := by exact_mod_cast h
  gcongr

theorem bidLevel_strictMono {ω : ℝ} (hω : 0 < ω) {T : ℕ} (hT : 0 < T) :
    StrictMono (bidLevel ω T) := fun s t h => by
  unfold bidLevel
  have : (s : ℝ) < t := by exact_mod_cast h
  have : (0 : ℝ) < T := by exact_mod_cast hT
  gcongr

theorem bidLevel_nonneg {ω : ℝ} (hω : 0 ≤ ω) (T t : ℕ) : 0 ≤ bidLevel ω T t := by
  unfold bidLevel; positivity

theorem zero_mem_gridBids (ω : ℝ) (T : ℕ) : 0 ∈ gridBids ω T :=
  ⟨0, Nat.zero_le _, (bidLevel_zero ω T).symm⟩

theorem gridBids_nonneg {ω : ℝ} (hω : 0 ≤ ω) {T : ℕ} {b : ℝ} (hb : b ∈ gridBids ω T) : 0 ≤ b := by
  obtain ⟨t, -, rfl⟩ := hb
  exact bidLevel_nonneg hω T t

/-- The grid has a bid in every interval of length `ω / T` in `[0, ω]`. -/
theorem exists_gridBid {ω : ℝ} (hω : 0 < ω) {T : ℕ} (hT : 0 < T) {b : ℝ} (hb : b ∈ Set.Icc 0 ω) :
    ∃ c ∈ gridBids ω T, b ≤ c ∧ c ≤ b + ω / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h0 : 0 ≤ b / ω * T := by have := hb.1; positivity
  refine ⟨bidLevel ω T ⌈b / ω * T⌉₊, ⟨_, ?_, rfl⟩, ?_, ?_⟩
  · rw [Nat.ceil_le]
    have : b / ω ≤ 1 := (div_le_one hω).2 hb.2
    nlinarith
  · have h1 := Nat.le_ceil (b / ω * T)
    calc b = b / ω * T / T * ω := by field_simp
      _ ≤ _ := by unfold bidLevel; gcongr
  · have h1 := (Nat.ceil_lt_add_one h0).le
    calc bidLevel ω T ⌈b / ω * T⌉₊ ≤ (b / ω * T + 1) / T * ω := by unfold bidLevel; gcongr
      _ = b + ω / T := by field_simp

/-! ### The probability of winning -/

/-- A higher bid wins with a higher probability, whatever the others bid. -/
theorem winProb_update_mono (a : ι → ℝ) (i : ι) :
    Monotone fun b => winProb 0 (Function.update a i b) i := by
  intro b c hbc
  rcases hbc.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_cases h : i ∈ winners 0 (Function.update a i b)
  · obtain ⟨h0, h1⟩ := mem_winners.1 h
    rw [Function.update_self] at h0
    have h2 : winProb 0 (Function.update a i c) i = 1 := by
      refine winProb_of_forall_lt (by rw [Function.update_self]; exact h0.trans hbc) fun j hj => ?_
      have := h1 j
      rw [Function.update_self, Function.update_of_ne hj] at this
      rw [Function.update_self, Function.update_of_ne hj]
      exact this.trans_lt hlt
    simp only [h2]
    exact winProb_le_one _ _ _
  · simp only [winProb_of_notMem h]
    exact winProb_nonneg _ _ _

variable {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {β : ι → ℝ → ℝ}

theorem integrable_winProb (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) (b : ℝ) :
    Integrable (fun y : ι → ℝ => winProb 0 (Function.update (fun j => β j (y j)) i b) i)
      (Measure.pi μ) :=
  Integrable.of_bound ((measurable_winProb _ i).comp_aemeasurable
    (aemeasurable_bids hβ i b)).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
      exact winProb_le_one _ _ _)

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem winChance_nonneg (i : ι) (b : ℝ) : 0 ≤ winChance 0 μ β i b :=
  integral_nonneg fun _ => winProb_nonneg _ _ _

theorem winChance_le_one (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) (b : ℝ) :
    winChance 0 μ β i b ≤ 1 := by
  have h := integral_mono (integrable_winProb hβ i b) (integrable_const (1 : ℝ))
    fun _ => winProb_le_one _ _ _
  simpa [winChance] using h

/-- **p. 300** (Krishna): the probability `H_i` of winning is a nondecreasing function of the bid,
for any strategies of the others and any laws of the values, ties included. -/
theorem claim_G_b (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) :
    Monotone (winChance 0 μ β i) := fun _ _ hbc =>
  integral_mono (integrable_winProb hβ i _) (integrable_winProb hβ i _) fun _ =>
    winProb_update_mono _ i hbc

/-- Changing the strategies with probability zero does not change the chances of winning. -/
theorem winChance_congr {β' : ι → ℝ → ℝ} (h : ∀ j, ∀ᵐ t ∂(μ j), β j t = β' j t) (i : ι)
    (b : ℝ) : winChance 0 μ β i b = winChance 0 μ β' i b := by
  have hall : ∀ᵐ y ∂(Measure.pi μ), ∀ j, β j (y j) = β' j (y j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (h j)
  refine integral_congr_ae (hall.mono fun y hy => ?_)
  simp only [hy]

/-- The number of other bidders who bid exactly `c`: the book's `k` (p. 300). -/
noncomputable def rivalsAt (a : ι → ℝ) (i : ι) (c : ℝ) : ℕ :=
  (Finset.univ.filter fun j => j ≠ i ∧ a j = c).card

theorem winProb_eq_inv_rivalsAt [Nontrivial ι] {a : ι → ℝ} {i : ι} {c : ℝ} (hc : 0 ≤ c)
    (h : highestRival a i = c) :
    winProb 0 (Function.update a i c) i = 1 / ((rivalsAt a i c : ℝ) + 1) := by
  have hle : ∀ j, j ≠ i → a j ≤ c := (highestRival_le_iff a i c).1 h.le
  have hw : winners 0 (Function.update a i c) =
      insert i (Finset.univ.filter fun j => j ≠ i ∧ a j = c) := by
    ext j
    rw [mem_winners, Finset.mem_insert, Finset.mem_filter]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, hc, true_and, true_or, iff_true]
      intro k
      by_cases hk : k = j
      · rw [hk, Function.update_self]
      · rw [Function.update_of_ne hk]; exact hle k hk
    · simp only [hj, Function.update_of_ne hj, false_or, Finset.mem_univ, true_and,
        not_false_eq_true, ne_eq]
      constructor
      · intro h1
        have := h1.2 i
        rw [Function.update_self] at this
        exact le_antisymm (hle j hj) this
      · intro h1
        refine ⟨h1 ▸ hc, fun k => ?_⟩
        by_cases hk : k = i
        · rw [hk, Function.update_self, h1]
        · rw [Function.update_of_ne hk, h1]; exact hle k hk
  rw [winProb_of_mem (by rw [hw]; exact Finset.mem_insert_self _ _), hw,
    Finset.card_insert_of_notMem (by simp), rivalsAt, one_div]
  push_cast
  rfl

theorem rivalsAt_mem [Nontrivial ι] {a : ι → ℝ} {i : ι} {c : ℝ} (h : highestRival a i = c) :
    rivalsAt a i c ∈ Finset.Icc 1 (Fintype.card ι - 1) := by
  rw [Finset.mem_Icc]
  constructor
  · obtain ⟨j, hj, h1⟩ := exists_highestRival_eq a i
    exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj, h1 ▸ h⟩⟩
  · have h1 : (Finset.univ.filter fun j => j ≠ i ∧ a j = c) ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hj).2.1, Finset.mem_univ j⟩
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h2

theorem measurable_rivalsAt (i : ι) (c : ℝ) : Measurable fun a : ι → ℝ => rivalsAt a i c := by
  have : (fun a : ι → ℝ => rivalsAt a i c) =
      fun a => ∑ j, if j ≠ i ∧ a j = c then 1 else 0 := by
    funext a; simp [rivalsAt]
  rw [this]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  by_cases hj : j = i
  · simp [hj]
  · simpa [hj] using measurableSet_eq_fun (measurable_pi_apply j) measurable_const

omit [DecidableEq ι] in
/-- The vector of bids is a measurable function of the values. -/
theorem aemeasurable_allBids (hβ : ∀ j, AEMeasurable (β j) (μ j)) :
    AEMeasurable (fun y : ι → ℝ => (fun j => β j (y j) : ι → ℝ)) (Measure.pi μ) :=
  aemeasurable_pi_iff.2 fun j =>
    (hβ j).comp_quasiMeasurePreserving (measurePreserving_eval μ j).quasiMeasurePreserving

/-- **(G.1)** (Krishna, p. 300): the probability that bidder `i` wins with the bid `b^t`, if the
others make bids in `B^T`. He wins for sure if the highest competing bid is at most `b^{t-1}`, and
with probability `1 / (k + 1)` if it is `b^t` and exactly `k` others bid `b^t`. The number `k` is
random, so the second term is a sum over its values `1, …, N - 1`. For `t = 0` the bid
`b^{-1} = -ω / T` stands for a bid that nobody makes. -/
theorem equation_G_1 [Nontrivial ι] {ω : ℝ} (hω : 0 < ω) {T : ℕ} (hT : 0 < T)
    (hβ : ∀ j, AEMeasurable (β j) (μ j)) (hB : ∀ j, ∀ᵐ x ∂(μ j), β j x ∈ gridBids ω T)
    (i : ι) (t : ℕ) :
    winChance 0 μ β i (bidLevel ω T t) =
      (Measure.pi μ).real
          {y | highestRival (fun j => β j (y j)) i ≤ ((t : ℝ) - 1) / T * ω} +
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι - 1), 1 / ((k : ℝ) + 1) *
          (Measure.pi μ).real {y | highestRival (fun j => β j (y j)) i = bidLevel ω T t ∧
            rivalsAt (fun j => β j (y j)) i (bidLevel ω T t) = k} := by
  set c := bidLevel ω T t with hc
  have hc0 : 0 ≤ c := bidLevel_nonneg hω.le T t
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hbids := aemeasurable_allBids hβ
  set P : Set (ι → ℝ) := {y | highestRival (fun j => β j (y j)) i ≤ ((t : ℝ) - 1) / T * ω}
  set Q : ℕ → Set (ι → ℝ) := fun k => {y | highestRival (fun j => β j (y j)) i = c ∧
    rivalsAt (fun j => β j (y j)) i c = k} with hQ
  have hP : NullMeasurableSet P (Measure.pi μ) :=
    hbids.nullMeasurableSet_preimage (s := {a | highestRival a i ≤ ((t : ℝ) - 1) / T * ω})
      (measurableSet_le (measurable_highestRival i) measurable_const)
  have hQm : ∀ k, NullMeasurableSet (Q k) (Measure.pi μ) := fun k =>
    hbids.nullMeasurableSet_preimage (s := {a | highestRival a i = c ∧ rivalsAt a i c = k})
      ((measurableSet_eq_fun (measurable_highestRival i) measurable_const).inter
        (measurableSet_eq_fun (measurable_rivalsAt i c) measurable_const))
  have hae : (fun y : ι → ℝ => winProb 0 (Function.update (fun j => β j (y j)) i c) i) =ᵐ[
      Measure.pi μ] fun y => P.indicator (fun _ => (1 : ℝ)) y +
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι - 1),
          (Q k).indicator (fun _ => 1 / ((k : ℝ) + 1)) y := by
    have hall : ∀ᵐ y ∂(Measure.pi μ), ∀ j, β j (y j) ∈ gridBids ω T :=
      ae_all_iff.2 fun j => ae_pi_of_ae (hB j)
    filter_upwards [hall] with y hy
    set a : ι → ℝ := fun j => β j (y j) with ha
    obtain ⟨j₀, hj₀, hj₀'⟩ := exists_highestRival_eq a i
    obtain ⟨s, -, hs⟩ := hy j₀
    have hs' : highestRival a i = bidLevel ω T s := hj₀'.trans hs
    have hsmall : highestRival a i ≤ ((t : ℝ) - 1) / T * ω ↔ s < t := by
      rw [hs', bidLevel, mul_le_mul_iff_left₀ hω, div_le_div_iff_of_pos_right hT',
        le_sub_iff_add_le]
      exact_mod_cast Nat.succ_le_iff
    have hQi : ∀ k, y ∈ Q k ↔ highestRival a i = c ∧ rivalsAt a i c = k := fun k => Iff.rfl
    have hPi : y ∈ P ↔ s < t := hsmall
    simp only [Set.indicator_apply, hPi, hQi]
    rcases lt_trichotomy s t with h | h | h
    · have h1 : highestRival a i < c := by rw [hs']; exact bidLevel_strictMono hω hT h
      rw [winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => by
        rw [Function.update_self, Function.update_of_ne hj]
        exact (highestRival_lt_iff a i c).1 h1 j hj]
      simp [h, h1.ne]
    · have h1 : highestRival a i = c := by rw [hs', h]
      rw [winProb_eq_inv_rivalsAt hc0 h1]
      simp only [h, lt_irrefl, ite_false, h1, true_and, zero_add]
      rw [Finset.sum_ite_eq, ite_eq_left (rivalsAt_mem h1)]
    · have h1 : c < highestRival a i := by rw [hs']; exact bidLevel_strictMono hω hT h
      rw [winProb_of_lt (j := j₀) (by
        rw [Function.update_self, Function.update_of_ne hj₀, ← hj₀']; exact h1)]
      simp [not_lt.2 h.le, h1.ne']
  have hint : ∀ k ∈ Finset.Icc 1 (Fintype.card ι - 1),
      Integrable ((Q k).indicator fun _ => 1 / ((k : ℝ) + 1)) (Measure.pi μ) := fun k _ =>
    (integrable_const _).indicator₀ (hQm k)
  unfold winChance
  rw [integral_congr_ae hae, integral_add ((integrable_const _).indicator₀ hP)
    (integrable_finsetSum _ hint), integral_finsetSum _ hint, integral_indicator₀ hP,
    setIntegral_const, smul_eq_mul, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator₀ (hQm k), setIntegral_const, smul_eq_mul, mul_comm]

/-- **(G.1) is false if `k` is read as a number** (Krishna, p. 300). Three bidders have values
distributed uniformly on `[0, 1]`, and the bids `0` and `1` are allowed. Everybody bids `0` for
values up to `1/2` and `1` for higher values. Then the bid `1` wins with probability `7/12`, and
there is no `k` for which this is `1/4 + 3/4 × 1 / (k + 1)`. -/
theorem equation_G_1_printed_false :
    ∃ (D : ValueDist) (β : Fin 3 → ℝ → ℝ), (∀ j x, β j x ∈ gridBids 1 1) ∧ ∀ k : ℕ,
      winChance 0 (fun _ => D.law) β 0 (bidLevel 1 1 1) ≠
        (Measure.pi fun _ : Fin 3 => D.law).real
            {y | highestRival (fun j => β j (y j)) 0 ≤ bidLevel 1 1 0} +
          1 / ((k : ℝ) + 1) * (Measure.pi fun _ : Fin 3 => D.law).real
            {y | highestRival (fun j => β j (y j)) 0 = bidLevel 1 1 1} := by
  set D := ValueDist.uniformDist 1 one_pos with hD
  have hprob := D.isProbabilityMeasure_law
  set γ : ℝ → ℝ := fun x => if x ≤ 1 / 2 then 0 else 1 with hγ
  have hγm : Monotone γ := fun x y hxy => by
    simp only [hγ]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | linarith
  have e0 : bidLevel 1 1 0 = 0 := bidLevel_zero 1 1
  have e1 : bidLevel 1 1 1 = 1 := by norm_num [bidLevel]
  have hgrid : ∀ x, γ x ∈ gridBids 1 1 := fun x => by
    by_cases h : x ≤ 1 / 2
    · exact ⟨0, by norm_num, by rw [e0]; exact ite_eq_left h⟩
    · exact ⟨1, le_rfl, by rw [e1]; exact ite_eq_right h⟩
  refine ⟨D, fun _ => γ, fun _ => hgrid, fun k => ?_⟩
  set P := Measure.pi fun _ : Fin 3 => D.law with hP
  have hL : D.law.real (Set.Iic (1 / 2)) = 1 / 2 := by
    rw [← D.F_eq_measureReal, hD, ValueDist.uniformDist_F one_pos ⟨by norm_num, by norm_num⟩]
    norm_num
  have hR : D.law.real (Set.Iic (1 / 2))ᶜ = 1 / 2 := by
    rw [probReal_compl_eq_one_sub measurableSet_Iic, hL]; norm_num
  have hbox : ∀ B : Set ℝ, P.real (Set.univ.pi fun j : Fin 3 => if j = 0 then Set.univ else B) =
      D.law.real B * D.law.real B := fun B => by
    rw [hP, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_three]
    simp [measureReal_def]
  have hlow : ∀ x, γ x ≤ 0 ↔ x ∈ Set.Iic (1 / 2 : ℝ) := fun x => by
    by_cases h : x ≤ 1 / 2
    · simp only [hγ, h, ite_true, le_refl, Set.mem_Iic]
    · simp only [hγ, h, ite_false, Set.mem_Iic, iff_false, not_le, zero_lt_one]
  have hhigh : ∀ x, γ x = 1 ↔ x ∈ (Set.Iic (1 / 2 : ℝ))ᶜ := fun x => by
    by_cases h : x ≤ 1 / 2
    · simp only [hγ, h, ite_true, Set.mem_compl_iff, Set.mem_Iic, not_true, iff_false]
      exact zero_ne_one
    · simp only [hγ, h, ite_false, Set.mem_compl_iff, Set.mem_Iic, not_false_eq_true]
  have h01 : ∀ y : Fin 3 → ℝ, highestRival (fun j => γ (y j)) 0 = 1 ↔
      ¬ highestRival (fun j => γ (y j)) 0 ≤ 0 := fun y => by
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq (fun j => γ (y j)) 0
    rw [hj, hlow, hhigh]
    rfl
  have hA : {y : Fin 3 → ℝ | highestRival (fun j => γ (y j)) 0 ≤ 0} =
      Set.univ.pi fun j : Fin 3 => if j = 0 then Set.univ else Set.Iic (1 / 2) := by
    ext y
    simp only [Set.mem_ofPred_eq, highestRival_le_iff, Set.mem_univ_pi, hlow]
    refine forall_congr' fun j => ?_
    by_cases hj : j = 0 <;> simp [hj]
  have hAm : MeasurableSet (Set.univ.pi fun j : Fin 3 =>
      if j = 0 then Set.univ else Set.Iic (1 / 2 : ℝ)) := MeasurableSet.univ_pi fun j => by
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_Iic
  have hBm : MeasurableSet (Set.univ.pi fun j : Fin 3 =>
      if j = 0 then Set.univ else (Set.Iic (1 / 2 : ℝ))ᶜ) := MeasurableSet.univ_pi fun j => by
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_Iic.compl
  have pA : P.real {y | highestRival (fun j => γ (y j)) 0 ≤ 0} = 1 / 4 := by
    rw [hA, hbox, hL]; norm_num
  have pB : P.real {y | highestRival (fun j => γ (y j)) 0 = 1} = 3 / 4 := by
    have : {y : Fin 3 → ℝ | highestRival (fun j => γ (y j)) 0 = 1} =
        {y | highestRival (fun j => γ (y j)) 0 ≤ 0}ᶜ := by ext y; exact h01 y
    rw [this, hA, probReal_compl_eq_one_sub hAm, ← hA, pA]
    norm_num
  have hC : {y : Fin 3 → ℝ | highestRival (fun j => γ (y j)) 0 = 1 ∧
      rivalsAt (fun j => γ (y j)) 0 1 = 2} =
      Set.univ.pi fun j : Fin 3 => if j = 0 then Set.univ else (Set.Iic (1 / 2))ᶜ := by
    ext y
    have hcard : (Finset.univ.erase (0 : Fin 3)).card = 2 := by simp
    have hsub : (Finset.univ.filter fun j : Fin 3 => j ≠ 0 ∧ γ (y j) = 1) ⊆
        Finset.univ.erase 0 := fun j hj =>
      Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hj).2.1, Finset.mem_univ j⟩
    constructor
    · rintro ⟨-, h2⟩ j -
      have h3 := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact h2.ge)
      by_cases hj : j = 0
      · simp [hj]
      · have : j ∈ Finset.univ.erase (0 : Fin 3) := Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩
        rw [← h3, Finset.mem_filter] at this
        simp only [hj, ite_false]
        exact (hhigh _).1 this.2.2
    · intro h
      have h1 : ∀ j : Fin 3, j ≠ 0 → γ (y j) = 1 := fun j hj => (hhigh _).2 (by
        have := h j (Set.mem_univ j)
        simpa only [hj, ite_false] using this)
      refine ⟨?_, ?_⟩
      · obtain ⟨j, hj, hj'⟩ := exists_highestRival_eq (fun j => γ (y j)) 0
        rw [hj']
        exact h1 j hj
      · have h3 : (Finset.univ.filter fun j : Fin 3 => j ≠ 0 ∧ γ (y j) = 1) =
            Finset.univ.erase 0 := hsub.antisymm fun j hj =>
          Finset.mem_filter.2 ⟨Finset.mem_univ j, Finset.ne_of_mem_erase hj,
            h1 j (Finset.ne_of_mem_erase hj)⟩
        exact (congrArg Finset.card h3).trans hcard
  have pC : P.real {y | highestRival (fun j => γ (y j)) 0 = 1 ∧
      rivalsAt (fun j => γ (y j)) 0 1 = 2} = 1 / 4 := by
    rw [hC, hbox, hR]; norm_num
  have pD : P.real {y | highestRival (fun j => γ (y j)) 0 = 1 ∧
      rivalsAt (fun j => γ (y j)) 0 1 = 1} = 1 / 2 := by
    have hun : {y : Fin 3 → ℝ | highestRival (fun j => γ (y j)) 0 = 1} =
        {y | highestRival (fun j => γ (y j)) 0 = 1 ∧ rivalsAt (fun j => γ (y j)) 0 1 = 1} ∪
        {y | highestRival (fun j => γ (y j)) 0 = 1 ∧ rivalsAt (fun j => γ (y j)) 0 1 = 2} := by
      ext y
      constructor
      · intro hy
        have h2 := rivalsAt_mem (i := (0 : Fin 3)) hy
        rw [Finset.mem_Icc, Fintype.card_fin] at h2
        rcases (show rivalsAt (fun j => γ (y j)) 0 1 = 1 ∨ rivalsAt (fun j => γ (y j)) 0 1 = 2 by
          omega) with h3 | h3
        · exact Or.inl ⟨hy, h3⟩
        · exact Or.inr ⟨hy, h3⟩
      · rintro (hy | hy) <;> exact hy.1
    have hd : Disjoint
        {y : Fin 3 → ℝ | highestRival (fun j => γ (y j)) 0 = 1 ∧
          rivalsAt (fun j => γ (y j)) 0 1 = 1}
        {y | highestRival (fun j => γ (y j)) 0 = 1 ∧ rivalsAt (fun j => γ (y j)) 0 1 = 2} :=
      Set.disjoint_left.2 fun y h1 h2 => by
        have := h1.2.symm.trans h2.2
        omega
    have h3 := measureReal_union (μ := P) hd (by rw [hC]; exact hBm)
    rw [← hun, pB, pC] at h3
    linarith
  have hH : winChance 0 (fun _ : Fin 3 => D.law) (fun _ => γ) 0 (bidLevel 1 1 1) = 7 / 12 := by
    rw [equation_G_1 one_pos one_pos (fun _ => hγm.measurable.aemeasurable)
      (fun _ => Eventually.of_forall hgrid) 0 1]
    have hI : Finset.Icc 1 (Fintype.card (Fin 3) - 1) = {1, 2} := by decide
    have hz : (((1 : ℕ) : ℝ) - 1) / ((1 : ℕ) : ℝ) * 1 = 0 := by norm_num
    rw [hI, Finset.sum_pair (by norm_num), hz, e1, pA, pD, pC]
    norm_num
  rw [hH, e0, e1, pA, pB]
  intro h
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  field_simp at h
  have h' : 4 * k = 5 := by
    have : (4 : ℝ) * k = 5 := by linarith
    exact_mod_cast this
  omega

/-! ### Best responses -/

/-- **(G.2)** (Krishna, p. 300): the set `BR_i(x)` of best responses to the strategies `β_j`,
`j ≠ i`, at the value `x`, if the bids are restricted to `B`. -/
def bestBids (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (B : Set ℝ) (x : ℝ) : Set ℝ :=
  {b | b ∈ B ∧ ∀ c ∈ B, winChance 0 μ β i c * (x - c) ≤ winChance 0 μ β i b * (x - b)}

/-- **Equilibrium with restricted bids** (Krishna, pp. 300-301): the values are independent with
laws `μ_i`, all bids must lie in `B`, and at every value `x ∈ S_i` the bid `β_i(x)` is optimal among
the allowed bids when the others follow `β_j`. -/
def IsDiscreteEq (A : Format ι) (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (S : ι → Set ℝ) (B : Set ℝ) (β : ι → ℝ → ℝ) : Prop :=
  ∀ i, ∀ x ∈ S i, β i x ∈ B ∧ ∀ b ∈ B,
    (A.game (SignalStructure.indep μ)).interim β i x b ≤
      (A.game (SignalStructure.indep μ)).interim β i x (β i x)

/-- If all bids are allowed, this is the equilibrium of §4.3. -/
theorem isDiscreteEq_univ {A : Format ι} {S : ι → Set ℝ} :
    IsDiscreteEq A μ S Set.univ β ↔ IsAsymmetricEq A μ S β := by
  constructor
  · intro h i x hx b
    exact (h i x hx).2 b (Set.mem_univ b)
  · intro h i x hx
    exact ⟨Set.mem_univ _, fun b _ => h i x hx b⟩

/-- In the first-price auction an equilibrium consists of best responses in the sense of (G.2). -/
theorem isDiscreteEq_iff (hβ : ∀ j, AEMeasurable (β j) (μ j)) {S : ι → Set ℝ} {B : Set ℝ} :
    IsDiscreteEq (firstPrice ι 0) μ S B β ↔ ∀ i, ∀ x ∈ S i, β i x ∈ bestBids μ β i B x := by
  have h : ∀ i x b, ((firstPrice ι 0).game (SignalStructure.indep μ)).interim β i x b =
      winChance 0 μ β i b * (x - b) := fun i x b => by
    rw [Format.interim_eq_interimPayoff (firstPrice_isMeasurable 0) hβ, firstPrice_interimPayoff]
  simp only [IsDiscreteEq, bestBids, h, Set.mem_ofPred_eq]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **(G.3)** (Krishna, p. 301): optimality of `b'` at `x'`, rearranged. -/
theorem equation_G_3 {i : ι} {B : Set ℝ} {x' b' : ℝ} (hb' : b' ∈ B) :
    b' ∈ bestBids μ β i B x' ↔ ∀ b ∈ B,
      winChance 0 μ β i b' * b' - winChance 0 μ β i b * b ≤
        (winChance 0 μ β i b' - winChance 0 μ β i b) * x' := by
  constructor
  · intro h b hb
    linarith [h.2 b hb]
  · intro h
    exact ⟨hb', fun b hb => by linarith [h b hb]⟩

/-- **p. 301** (Krishna): a bid below a best response wins with a strictly lower probability. This
needs a positive chance of winning. -/
theorem claim_G_c (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {B : Set ℝ}
    (hpos : ∀ b ∈ B, 0 < winChance 0 μ β i b) {x' b' b : ℝ} (hb' : b' ∈ bestBids μ β i B x')
    (hb : b ∈ B) (hlt : b < b') : winChance 0 μ β i b < winChance 0 μ β i b' := by
  refine lt_of_le_of_ne (claim_G_b hβ i hlt.le) fun he => ?_
  have h1 := hb'.2 b hb
  rw [he] at h1
  nlinarith [hpos b' hb'.1]

/-- Higher values have higher best responses, if a positive profit is possible at the higher
value. -/
theorem bestBids_le (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {B : Set ℝ} {x' x'' b' b'' : ℝ}
    (hx : x' < x'') (hb' : b' ∈ bestBids μ β i B x') (hb'' : b'' ∈ bestBids μ β i B x'')
    (hpos : 0 < winChance 0 μ β i b'' * (x'' - b'')) : b' ≤ b'' := by
  by_contra! hlt
  have h1 := hb'.2 b'' hb''.1
  have h2 := hb''.2 b' hb'.1
  have h3 := claim_G_b hβ i hlt.le
  have h4 : winChance 0 μ β i b' = winChance 0 μ β i b'' := by nlinarith
  rw [h4] at h1
  have h5 : 0 < winChance 0 μ β i b'' := by
    refine lt_of_le_of_ne (winChance_nonneg i b'') fun h => ?_
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos
  nlinarith

/-- **Lemma G.1** (Krishna, p. 301), corrected: if every allowed bid wins with positive probability,
then for `0 < x' < x''` every best response at `x''` is at least as large as every best response at
`x'`, that is, `min BR(x'') ≥ max BR(x')`. The smallest allowed bid is `0`; the condition is
`H_i(0) > 0`. -/
theorem lemma_G_1 (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {ω : ℝ} {T : ℕ}
    (hpos : 0 < winChance 0 μ β i 0) {x' x'' : ℝ} (hx' : 0 < x') (hx : x' < x'') :
    ∀ b' ∈ bestBids μ β i (gridBids ω T) x', ∀ b'' ∈ bestBids μ β i (gridBids ω T) x'',
      b' ≤ b'' := by
  intro b' hb' b'' hb''
  refine bestBids_le hβ hx hb' hb'' ?_
  have h1 := hb''.2 0 (zero_mem_gridBids ω T)
  have h2 : 0 < winChance 0 μ β i 0 * (x'' - 0) := by
    rw [sub_zero]; exact mul_pos hpos (hx'.trans hx)
  exact h2.trans_le h1

/-- **Lemma G.1 is false as printed** (Krishna, p. 301), which has no condition on `β_{-i}`. Two
bidders have values distributed uniformly on `[0, 1]`, the allowed bids are `0`, `1/2` and `1`, and
the other bidder always bids `1`. Then `0` and `1/2` never win, `1/2` is a best response at the
value `1/4`, and `0` is a best response at the value `1/2`. -/
theorem lemma_G_1_printed_false :
    ∃ (D : ValueDist) (β : Fin 2 → ℝ → ℝ), (∀ j, Monotone (β j)) ∧
      (∀ j x, β j x ∈ gridBids 1 2) ∧ ∃ b' ∈ bestBids (fun _ => D.law) β 0 (gridBids 1 2) (1 / 4),
        ∃ b'' ∈ bestBids (fun _ => D.law) β 0 (gridBids 1 2) (1 / 2), b'' < b' := by
  refine ⟨ValueDist.uniformDist 1 one_pos, fun _ _ => 1, fun _ => monotone_const, fun _ _ =>
    ⟨2, le_rfl, by norm_num [bidLevel]⟩, 1 / 2, ?_, 0, ?_, by norm_num⟩
  all_goals
    have := (ValueDist.uniformDist 1 one_pos).isProbabilityMeasure_law
    have hw : ∀ b : ℝ, 0 ≤ b → winChance 0 (fun _ : Fin 2 => (ValueDist.uniformDist 1 one_pos).law)
        (fun _ _ => 1) 0 b = if 1 < b then 1 else if 1 = b then 1 / 2 else 0 := fun b hb => by
      rw [winChance_two (fun _ => aemeasurable_const) 0 hb]
      rcases lt_trichotomy 1 b with h | h | h
      · simp [h, h.ne]
      · simp [← h]
      · simp [not_lt.2 h.le, h.ne']
  · refine ⟨⟨1, by norm_num, by norm_num [bidLevel]⟩, ?_⟩
    rintro c ⟨t, ht, rfl⟩
    rw [hw _ (bidLevel_nonneg zero_le_one 2 t), hw _ (by norm_num)]
    interval_cases t <;> norm_num [bidLevel]
  · refine ⟨⟨0, by norm_num, by norm_num [bidLevel]⟩, ?_⟩
    rintro c ⟨t, ht, rfl⟩
    rw [hw _ (bidLevel_nonneg zero_le_one 2 t), hw _ (by norm_num)]
    interval_cases t <;> norm_num [bidLevel]

/-- **p. 301** (Krishna): a strategy that is a best response at all values is nondecreasing. The
condition is that of `lemma_G_1`. -/
theorem claim_G_e (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {ω : ℝ} (hω : 0 ≤ ω)
    {T : ℕ} (hpos : 0 < winChance 0 μ β i 0) {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x)
    (h : ∀ x ∈ S, β i x ∈ bestBids μ β i (gridBids ω T) x) : MonotoneOn (β i) S := by
  intro x hx y hy hxy
  rcases (hS x hx).eq_or_lt with h0 | h0
  · have h1 := (h x hx).2 0 (zero_mem_gridBids ω T)
    have h2 := hpos.trans_le (claim_G_b hβ i (gridBids_nonneg hω (h x hx).1))
    rw [← h0] at h1 h2 ⊢
    have h3 : β i 0 ≤ 0 := by nlinarith
    exact h3.trans (gridBids_nonneg hω (h y hy).1)
  · rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact lemma_G_1 hβ hpos h0 hlt _ (h x hx) _ (h y hy)

/-- **The monotonicity of best responses is false as printed** (Krishna, p. 301), without a positive
chance of winning. In the example of `lemma_G_1_printed_false` the bidder who bids `1/2` at the
value `1/4` and `0` at all other values makes a best response at every value. -/
theorem claim_G_e_printed_false :
    ∃ (D : ValueDist) (β : Fin 2 → ℝ → ℝ), D.ω = ((1 : ℝ) : EReal) ∧
      (∀ x, β 0 x ∈ gridBids 1 2) ∧ (∀ x, β 1 x ∈ gridBids 1 2) ∧
      (∀ x ∈ Set.Icc 0 1, β 0 x ∈ bestBids (fun _ => D.law) β 0 (gridBids 1 2) x) ∧
      ¬ MonotoneOn (β 0) (Set.Icc 0 1) := by
  set β : Fin 2 → ℝ → ℝ := ![fun x => if x = 1 / 4 then 1 / 2 else 0, fun _ => 1] with hβ
  have hm : ∀ j, Measurable (β j) := fun j => by
    fin_cases j
    · exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
    · exact measurable_const
  have hprob := (ValueDist.uniformDist 1 one_pos).isProbabilityMeasure_law
  have h0 : (0 : ℝ) ∈ gridBids 1 2 := zero_mem_gridBids 1 2
  have h1 : (1 / 2 : ℝ) ∈ gridBids 1 2 := ⟨1, by norm_num, by norm_num [bidLevel]⟩
  have hy1 : ∀ x, x = 1 / 4 → β 0 x = 1 / 2 := fun x hx => ite_eq_left hx
  have hy0 : ∀ x, ¬ x = 1 / 4 → β 0 x = 0 := fun x hx => ite_eq_right hx
  have hg : ∀ x, β 0 x ∈ gridBids 1 2 := fun x => by
    by_cases hx : x = 1 / 4
    · exact (hy1 x hx).symm ▸ h1
    · exact (hy0 x hx).symm ▸ h0
  have hw : ∀ b : ℝ, 0 ≤ b → winChance 0 (fun _ : Fin 2 => (ValueDist.uniformDist 1 one_pos).law)
      β 0 b = if 1 < b then 1 else if 1 = b then 1 / 2 else 0 := fun b hb => by
    rw [winChance_two (fun j => (hm j).aemeasurable) 0 hb]
    have hr : β (rival 0) = fun _ => 1 := rfl
    rw [hr]
    rcases lt_trichotomy 1 b with h | h | h
    · simp [h, h.ne]
    · simp [← h]
    · simp [not_lt.2 h.le, h.ne']
  refine ⟨ValueDist.uniformDist 1 one_pos, β, rfl, hg, fun x => ⟨2, le_rfl, ?_⟩,
    fun x hx => ⟨hg x, ?_⟩, fun hmono => ?_⟩
  · norm_num [bidLevel, hβ]
  · have hz : winChance 0 (fun _ : Fin 2 => (ValueDist.uniformDist 1 one_pos).law) β 0 (β 0 x) *
        (x - β 0 x) = 0 := by
      have hv : β 0 x = 1 / 2 ∨ β 0 x = 0 := by
        by_cases hx : x = 1 / 4
        · exact Or.inl (hy1 x hx)
        · exact Or.inr (hy0 x hx)
      rcases hv with hv | hv <;> rw [hv, hw _ (by norm_num)] <;> norm_num
    rw [hz]
    rintro c ⟨t, ht, rfl⟩
    rw [hw _ (bidLevel_nonneg zero_le_one 2 t)]
    interval_cases t <;> norm_num [bidLevel]
    linarith [hx.2]
  · have := hmono (a := 1 / 4) (b := 1 / 2) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num)
    norm_num [hβ] at this

/-! ### Representation by cutoffs -/

/-- Krishna, pp. 301-302: the step function `α ↔ β` that belongs to a vector of cutoffs. At a
cutoff the lower bid is made. -/
noncomputable def stepBid (ω : ℝ) (T : ℕ) (α : Fin T → ℝ) (x : ℝ) : ℝ :=
  bidLevel ω T (bidIndex α x)

/-- Krishna, p. 301: `α ↔ β`, that is, (G.4) holds: `β(x) = b^t` for `α^t < x < α^{t+1}`. -/
def Represents (ω : ℝ) (T : ℕ) (w : ℝ) (α : Fin T → ℝ) (β : ℝ → ℝ) : Prop :=
  α ∈ cutoffs T w ∧ ∀ t ≤ T, ∀ x ∈ Set.Ioo (cutoffAt w α t) (cutoffAt w α (t + 1)),
    β x = bidLevel ω T t

theorem stepBid_mem (ω : ℝ) (T : ℕ) (α : Fin T → ℝ) (x : ℝ) : stepBid ω T α x ∈ gridBids ω T :=
  ⟨_, bidIndex_le α x, rfl⟩

theorem stepBid_mono {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) (α : Fin T → ℝ) : Monotone (stepBid ω T α) :=
  (bidLevel_mono hω T).comp (bidIndex_mono α)

theorem represents_stepBid (ω : ℝ) {T : ℕ} {w : ℝ} {α : Fin T → ℝ} (hα : α ∈ cutoffs T w) :
    Represents ω T w α (stepBid ω T α) :=
  ⟨hα, fun t ht x hx => by rw [stepBid, bidIndex_eq_of_mem hα ht hx.1 hx.2]⟩

/-- **(G.4)** (Krishna, p. 301): every nondecreasing strategy with bids in `B^T`, in particular
every nondecreasing best response, is a step function that is represented by a vector of cutoffs. -/
theorem equation_G_4 {ω : ℝ} (hω : 0 < ω) {T : ℕ} (hT : 0 < T) {w : ℝ} (hw : 0 ≤ w) {β : ℝ → ℝ}
    (hβ : MonotoneOn β (Set.Icc 0 w)) (hB : ∀ x ∈ Set.Icc 0 w, β x ∈ gridBids ω T) :
    ∃ α, Represents ω T w α β := by
  classical
  choose! g hgT hg using hB
  have hgm : MonotoneOn g (Set.Icc 0 w) := fun x hx y hy hxy => by
    have := hβ hx hy hxy
    rw [hg x hx, hg y hy] at this
    exact (bidLevel_strictMono hω hT).le_iff_le.1 this
  obtain ⟨α, hα, h⟩ := exists_cutoffs hw hgm hgT
  refine ⟨α, hα, fun t ht x hx => ?_⟩
  have hidx := bidIndex_eq_of_mem hα ht hx.1 hx.2
  have h0 : ∀ s, cutoffAt w α s ∈ Set.Icc 0 w := fun s => by
    unfold cutoffAt
    split_ifs
    · exact ⟨le_rfl, hw⟩
    · exact hα.2 _
    · exact ⟨hw, le_rfl⟩
  have hxw : x ∈ Set.Icc 0 w := ⟨(h0 t).1.trans hx.1.le, hx.2.le.trans (h0 (t + 1)).2⟩
  have hr : x ∉ Set.range α := by
    rintro ⟨s, rfl⟩
    rcases lt_or_ge (s : ℕ) t with hs | hs
    · have h1 := (lt_bidIndex_iff hα.1 (α s) s).1 (by rw [hidx]; exact hs)
      exact lt_irrefl _ h1
    · have h1 := cutoffAt_succ w α ⟨t, hs.trans_lt s.2⟩
      have h2 := hx.2
      rw [h1] at h2
      exact absurd (hα.1 (show (⟨t, hs.trans_lt s.2⟩ : Fin T) ≤ s from hs)) (not_le.2 h2)
  rw [hg x hxw, ← h x hxw hr, hidx]

/-- Two strategies with the same cutoffs differ at most at the cutoffs and at the ends. -/
theorem Represents.eq_stepBid {ω : ℝ} {T : ℕ} {w : ℝ} {α : Fin T → ℝ} {β : ℝ → ℝ}
    (h : Represents ω T w α β) {x : ℝ} (hx : x ∈ Set.Ioo 0 w) (hr : x ∉ Set.range α) :
    β x = stepBid ω T α x :=
  h.2 _ (bidIndex_le α x) x (mem_Ioo_cutoffAt h.1 hx hr)

/-- **p. 301** (Krishna): the bids at the cutoffs do not affect the chances of winning, and hence
the expected payoffs, if the values have no atoms: they depend only on the vectors `α_j`. -/
theorem claim_G_d {ω : ℝ} {T : ℕ} {w : ι → ℝ} (hatom : ∀ j x, μ j {x} = 0)
    (hmem : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Set.Ioc 0 (w j)) {α : ι → Fin T → ℝ}
    (h : ∀ j, Represents ω T (w j) (α j) (β j)) (i : ι) (b : ℝ) :
    winChance 0 μ β i b = winChance 0 μ (fun j => stepBid ω T (α j)) i b := by
  refine winChance_congr (fun j => ?_) i b
  have h1 : ∀ᵐ x ∂(μ j), x ∉ Set.range (α j) := by
    have : ∀ᵐ x ∂(μ j), ∀ t, x ≠ α j t :=
      ae_all_iff.2 fun t => measure_eq_zero_iff_ae_notMem.1 (hatom j (α j t))
    exact this.mono fun x hx ⟨t, ht⟩ => hx t ht.symm
  have h2 : ∀ᵐ x ∂(μ j), x ≠ w j := measure_eq_zero_iff_ae_notMem.1 (hatom j (w j))
  filter_upwards [hmem j, h1, h2] with x hx hx1 hx2
  exact (h j).eq_stepBid ⟨hx.1, lt_of_le_of_ne hx.2 hx2⟩ hx1

/-- **p. 301** (Krishna): at a cutoff that differs from the neighbouring ones the bid is one of the
two neighbouring bids. -/
theorem claim_G_cutoff {ω : ℝ} (hω : 0 < ω) {T : ℕ} (hT : 0 < T) {w : ℝ} {α : Fin T → ℝ}
    {β : ℝ → ℝ} (h : Represents ω T w α β) (hβ : MonotoneOn β (Set.Icc 0 w))
    (hB : ∀ x ∈ Set.Icc 0 w, β x ∈ gridBids ω T) {t : ℕ} (ht : t + 1 ≤ T)
    (h1 : cutoffAt w α t < cutoffAt w α (t + 1))
    (h2 : cutoffAt w α (t + 1) < cutoffAt w α (t + 2)) :
    β (cutoffAt w α (t + 1)) = bidLevel ω T t ∨
      β (cutoffAt w α (t + 1)) = bidLevel ω T (t + 1) := by
  have hc : ∀ x ∈ Set.Icc 0 w, ∀ s, cutoffAt w α s ∈ Set.Icc 0 w := fun x hx s => by
    unfold cutoffAt
    split_ifs
    · exact ⟨le_rfl, hx.1.trans hx.2⟩
    · exact h.1.2 _
    · exact ⟨hx.1.trans hx.2, le_rfl⟩
  have hI := hc _ (h.1.2 ⟨t, ht⟩)
  obtain ⟨y, hy1, hy2⟩ := exists_between h1
  obtain ⟨z, hz1, hz2⟩ := exists_between h2
  have hyI : y ∈ Set.Icc 0 w := ⟨(hI t).1.trans hy1.le, hy2.le.trans (hI _).2⟩
  have hzI : z ∈ Set.Icc 0 w := ⟨(hI (t + 1)).1.trans hz1.le, hz2.le.trans (hI _).2⟩
  have k1 := hβ hyI (hI (t + 1)) hy2.le
  have k2 := hβ (hI (t + 1)) hzI hz1.le
  rw [h.2 t (by omega) y ⟨hy1, hy2⟩] at k1
  rw [h.2 (t + 1) ht z ⟨hz1, hz2⟩] at k2
  obtain ⟨s, -, hs⟩ := hB _ (hI (t + 1))
  rw [hs] at k1 k2 ⊢
  have k3 := (bidLevel_strictMono hω hT).le_iff_le.1 k1
  have k4 := (bidLevel_strictMono hω hT).le_iff_le.1 k2
  rcases (show s = t ∨ s = t + 1 by omega) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **False as printed** (Krishna, p. 301): the bid at the cutoff `α^t` need not be `b^{t-1}` or
`b^t`. If a bid is never made, two cutoffs coincide, and there the bid can jump by more than one
step. In the example the allowed bids are `0`, `1/2` and `1`, and `α¹ = α² = 1/2`, but
`β(α¹) = b²`. -/
theorem claim_G_cutoff_printed_false :
    ∃ (α : Fin 2 → ℝ) (β : ℝ → ℝ), Represents 1 2 1 α β ∧ Monotone β ∧
      (∀ x, β x ∈ gridBids 1 2) ∧ β (cutoffAt 1 α 1) ≠ bidLevel 1 2 0 ∧
      β (cutoffAt 1 α 1) ≠ bidLevel 1 2 1 := by
  have e0 : bidLevel 1 2 0 = 0 := bidLevel_zero 1 2
  have e1 : bidLevel 1 2 1 = 1 / 2 := by norm_num [bidLevel]
  have e2 : bidLevel 1 2 2 = 1 := by norm_num [bidLevel]
  have c0 : cutoffAt 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 = 0 := cutoffAt_zero _ _
  have c1 : cutoffAt 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 = 1 / 2 := cutoffAt_succ 1 _ (0 : Fin 2)
  have c2 : cutoffAt 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) 2 = 1 / 2 := cutoffAt_succ 1 _ (1 : Fin 2)
  have c3 : cutoffAt 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) 3 = 1 := cutoffAt_last _ _
  refine ⟨fun _ => 1 / 2, fun x => if x < 1 / 2 then 0 else 1,
    ⟨⟨monotone_const, fun _ => ⟨by norm_num, by norm_num⟩⟩, fun t ht x hx => ?_⟩,
    fun x y hxy => ?_, fun x => ?_, ?_, ?_⟩
  · interval_cases t
    · rw [c0, c1] at hx
      rw [e0]; simp only [hx.2, ite_true]
    · rw [c1, c2] at hx
      exact absurd (hx.1.trans hx.2) (lt_irrefl _)
    · rw [c2, c3] at hx
      rw [e2]; simp only [not_lt.2 hx.1.le, ite_false]
  · dsimp only
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | linarith
  · by_cases h : x < 1 / 2
    · exact ⟨0, by norm_num, by rw [e0]; simp only [h, ite_true]⟩
    · exact ⟨2, le_rfl, by rw [e2]; simp only [h, ite_false]⟩
  · rw [c1, e0]; norm_num
  · rw [c1, e1]; norm_num

end Krishna.EquilibriumExistence
