/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.CompromiseModel

/-!
# The first best is not incentive-compatible in the compromise problem

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 8.4 (p. 152) and Problem
8.6(e) (p. 154). The book cites Börgers and Postl for the impossibility result and gives no proof.

* `claim_8_4_impossibility`: no Bayesian incentive-compatible mechanism picks the compromise with
  probability 1 when `θ₁ + θ₂ ≥ 1` and with probability 0 otherwise, for any density that is
  positive on `[0, 1]`, and even if the rule is only required up to probability zero.
* `claim_8_4_impossibility_welfare`: every Bayesian incentive-compatible mechanism has an expected
  sum of utilities strictly below the first-best value.
* `problem_8_e`: the special case in which `a` and `c` have equal probability when the compromise is
  not chosen. `problem_8_e_high`, `problem_8_e_low`: every type in `(1/2, 1)` gains by reporting 1
  and every type in `(0, 1/2)` by reporting 0.

**Proof of the impossibility.** By incentive compatibility the utility `U(θ)` of an agent satisfies
`U(1) - U(θ) = ∫ Q` over `[θ, 1]`, where `Q` is the interim probability of the compromise. For the
first best, `Q(r)` is the probability that the other type `s` is at least `1 - r`, so the integral
is the expected value of `min (1 - θ) s`. Moreover `U(1) ≥ 1`, because type 1 is indifferent between
`a` and the compromise and gets the latter for sure by reporting a type close to 1. Adding the two
agents' expected utilities, they need at least `1 + E|θ₁ + θ₂ - 1|`, while the first best generates
only `1 + E max(θ₁ + θ₂ - 1, 0)`.
-/

namespace Borgers.VotingInterdependence

open MeasureTheory

variable (F : CompromiseTypes)

/-- For a type `s` of the other agent, the length of the set of reports in `[θ, 1]` for which the
first best is the compromise. -/
theorem firstBest_length {θ s : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ r in Set.Ioc θ 1, firstBestB r s = min (1 - θ) s := by
  have e : (fun r => firstBestB r s) = (Set.Ici (1 - s)).indicator 1 := by
    funext r
    unfold firstBestB
    by_cases h : 1 ≤ r + s
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 (by linarith))]; simp [h]
    · rw [Set.indicator_of_notMem fun h' => h (by linarith [Set.mem_Ici.1 h'])]; simp [h]
  rw [e, integral_indicator_one measurableSet_Ici, measureReal_restrict_apply measurableSet_Ici]
  rcases le_or_gt (1 - s) θ with h | h
  · have : Set.Ici (1 - s) ∩ Set.Ioc θ 1 = Set.Ioc θ 1 :=
      Set.inter_eq_right.2 fun r hr => h.trans hr.1.le
    rw [this, Real.volume_real_Ioc_of_le hθ.2, min_eq_left (by linarith)]
  · have : Set.Ici (1 - s) ∩ Set.Ioc θ 1 = Set.Icc (1 - s) 1 := by
      ext r
      exact ⟨fun hr => ⟨hr.1, hr.2.2⟩, fun hr => ⟨hr.1, h.trans_le hr.1, hr.2⟩⟩
    rw [this, Real.volume_real_Icc_of_le (by linarith [hs.1]), min_eq_right (by linarith)]
    ring

/-- The integral over `[θ, 1]` of the first-best interim probability of the compromise. -/
theorem firstBest_interim_integral {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ r in Set.Ioc θ 1, (∫ s, firstBestB r s ∂F.law) = ∫ s, min (1 - θ) s ∂F.law := by
  have := F.isProbabilityMeasure
  have hint : Integrable (Function.uncurry firstBestB)
      ((volume.restrict (Set.Ioc θ 1)).prod F.law) :=
    Integrable.of_bound measurable_firstBestB.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_le]
        have := firstBestB_mem p.1 p.2
        exact ⟨by simp only [Function.uncurry]; linarith, this.2⟩)
  rw [integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [F.ae_mem] with s hs
  exact firstBest_length hθ hs

/-- The compromise is picked as in the first best, up to probability zero. -/
def ImplementsFirstBest (M : CompromiseMechanism) : Prop :=
  ∀ᵐ p ∂F.law.prod F.law, M.qb p.1 p.2 = firstBestB p.1 p.2

variable {F}

theorem ImplementsFirstBest.swap {M : CompromiseMechanism} (h : ImplementsFirstBest F M) :
    ImplementsFirstBest F M.swap := by
  have := F.isProbabilityMeasure
  have h1 := (Measure.measurePreserving_swap (μ := F.law) (ν := F.law)).quasiMeasurePreserving.ae h
  filter_upwards [h1] with p hp
  rw [firstBestB_comm]
  exact hp

/-- The envelope formula for agent 1, with the interim probability of the compromise in the first
best. -/
theorem utilityOne_envelope {M : CompromiseMechanism}
    (hic : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      utilityOne F M θ r ≤ utilityOne F M θ θ)
    (hfb : ImplementsFirstBest F M) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    utilityOne F M 1 1 - utilityOne F M θ θ = ∫ s, min (1 - θ) s ∂F.law := by
  have := F.isProbabilityMeasure
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlin : MWG.MechanismDesign.LinearIC (fun r => ∫ s, M.qb r s ∂F.law)
      (fun r => ∫ s, M.qa r s ∂F.law) 0 1 := fun θ hθ r hr => by
    have := hic θ hθ r hr
    rwa [utilityOne_eq F M hr, utilityOne_eq F M hθ] at this
  obtain ⟨hmono, henv⟩ := MWG.MechanismDesign.linearIC_iff.1 hlin
  have hii : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun r => ∫ s, M.qb r s ∂F.law) volume x y := fun x hx y hy =>
    (hmono.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [utilityOne_eq F M h1, utilityOne_eq F M hθ, henv 1 h1, henv θ hθ, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hii 0 h0 1 h1) (hii 0 h0 θ hθ),
    intervalIntegral.integral_of_le hθ.2, ← firstBest_interim_integral F hθ]
  refine integral_congr_ae ?_
  have h2 : ∀ᵐ r ∂F.law, (∫ s, M.qb r s ∂F.law) = ∫ s, firstBestB r s ∂F.law :=
    (Measure.ae_ae_of_ae_prod hfb).mono fun r hr => integral_congr_ae hr
  have hsub : Set.Ioc θ 1 ⊆ Set.Icc 0 1 := fun r hr => ⟨hθ.1.trans hr.1.le, hr.2⟩
  exact ae_restrict_of_ae_restrict_of_subset hsub (F.restrict_ac.ae_le h2)

/-- A type 1 agent gets utility at least 1 in the first best. -/
theorem utilityOne_top {M : CompromiseMechanism}
    (hic : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      utilityOne F M θ r ≤ utilityOne F M θ θ)
    (hfb : ImplementsFirstBest F M) : 1 ≤ utilityOne F M 1 1 := by
  have := F.isProbabilityMeasure
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- compare type 1 with type `1 - δ`, where `δ = 1 / (n + 1)`
  have hstep : ∀ n : ℕ, ∫ s, min 1 (((n : ℝ) + 1) * s) ∂F.law ≤ utilityOne F M 1 1 := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set δ : ℝ := ((n : ℝ) + 1)⁻¹ with hδ
    have hδ0 : 0 < δ := inv_pos.2 hn
    have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hθ : 1 - δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h2 := utilityOne_envelope hic hfb hθ
    -- the utility of type `1 - δ` is at least `(1 - δ)` times that of type 1
    have h3 := hic (1 - δ) hθ 1 h1
    rw [utilityOne_eq F M h1] at h3
    have h4 := utilityOne_eq F M (θ := 1) h1
    have h5 : 0 ≤ ∫ s, M.qa 1 s ∂F.law := integral_nonneg_of_ae
      (F.ae_mem.mono fun s hs => M.qa_nonneg 1 h1 s hs)
    have h6 : ∫ s, min (1 - (1 - δ)) s ∂F.law ≤ δ * utilityOne F M 1 1 := by
      rw [← h2]
      nlinarith
    have h7 : ∫ s, min 1 (((n : ℝ) + 1) * s) ∂F.law =
        ((n : ℝ) + 1) * ∫ s, min (1 - (1 - δ)) s ∂F.law := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      dsimp only
      rw [mul_min_of_nonneg _ _ hn.le, sub_sub_cancel, hδ, mul_inv_cancel₀ hn.ne']
    rw [h7]
    calc ((n : ℝ) + 1) * ∫ s, min (1 - (1 - δ)) s ∂F.law
        ≤ ((n : ℝ) + 1) * (δ * utilityOne F M 1 1) := mul_le_mul_of_nonneg_left h6 hn.le
      _ = utilityOne F M 1 1 := by rw [← mul_assoc, hδ, mul_inv_cancel₀ hn.ne', one_mul]
  have hlim : Filter.Tendsto (fun n : ℕ => ∫ s, min 1 (((n : ℝ) + 1) * s) ∂F.law) Filter.atTop
      (nhds (∫ _, (1 : ℝ) ∂F.law)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (measurable_const.min (measurable_const.mul measurable_id)).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [F.ae_mem] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity) hs.1))]
      exact min_le_left _ _
    · have h0 : ∀ᵐ s ∂F.law, s ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (F.law_singleton 0)
      filter_upwards [F.ae_mem, h0] with s hs hs0
      have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / s)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      refine (min_eq_left ?_).symm
      have h2 : 1 / s < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
        linarith
      exact ((div_lt_iff₀ hpos).1 h2).le
  rw [integral_const, probReal_univ, one_smul] at hlim
  exact le_of_tendsto' hlim hstep

/-- The utility that incentive compatibility guarantees to agent 1 in the first best. -/
theorem utilityOne_lower {M : CompromiseMechanism}
    (hic : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      utilityOne F M θ r ≤ utilityOne F M θ θ)
    (hfb : ImplementsFirstBest F M) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∫ s, min (1 - θ) s ∂F.law ≤ utilityOne F M θ θ := by
  have h1 := utilityOne_envelope hic hfb hθ
  have h2 := utilityOne_top hic hfb
  linarith

theorem integrable_min : Integrable (fun p : ℝ × ℝ => min (1 - p.1) p.2) (F.law.prod F.law) := by
  refine F.integrable_prod ((measurable_const.sub measurable_fst).min measurable_snd) 1
    fun x hx y hy => ?_
  rw [abs_of_nonneg (le_min (by linarith [hx.2]) hy.1)]
  exact (min_le_right _ _).trans hy.2

/-- The lower bound for the expected utility of agent 1. -/
theorem integral_utilityOne_lower {M : CompromiseMechanism}
    (hic : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      utilityOne F M θ r ≤ utilityOne F M θ θ)
    (hfb : ImplementsFirstBest F M) :
    1 - ∫ p : ℝ × ℝ, min (1 - p.1) p.2 ∂F.law.prod F.law ≤ ∫ θ, utilityOne F M θ θ ∂F.law := by
  have := F.isProbabilityMeasure
  have hi := (integrable_min (F := F)).integral_prod_left
  have e : 1 - ∫ p : ℝ × ℝ, min (1 - p.1) p.2 ∂F.law.prod F.law =
      ∫ θ, (1 - ∫ s, min (1 - θ) s ∂F.law) ∂F.law := by
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
      integral_prod _ integrable_min]
  rw [e]
  refine integral_mono_ae ((integrable_const _).sub hi)
    (integrable_welfareOne F M).integral_prod_left ?_
  filter_upwards [F.ae_mem] with θ hθ
  exact utilityOne_lower hic hfb hθ

/-- **The impossibility result of Börgers and Postl** (Börgers, p. 152). For every density that is
positive on `[0, 1]`, no Bayesian incentive-compatible mechanism implements the first best: none
picks the compromise with probability 1 if `θ₁ + θ₂ ≥ 1` and with probability 0 otherwise, not even
up to a set of type pairs of probability zero. -/
theorem claim_8_4_impossibility (F : CompromiseTypes) (M : CompromiseMechanism)
    (hic : IsBIC F M) : ¬ ImplementsFirstBest F M := by
  intro hfb
  have := F.isProbabilityMeasure
  -- the expected utilities the two agents must get
  have h1 := integral_utilityOne_lower hic.1 hfb
  have h2 := integral_utilityOne_lower (M := M.swap) hic.2 hfb.swap
  -- the expected utility there is
  have h3 : ∫ θ, utilityOne F M θ θ ∂F.law + ∫ θ, utilityOne F M.swap θ θ ∂F.law =
      ∫ p : ℝ × ℝ, (1 + (p.1 + p.2 - 1) * M.qb p.1 p.2) ∂F.law.prod F.law := expectedWelfare_eq F M
  have hs : ∫ p : ℝ × ℝ, min (1 - p.2) p.1 ∂F.law.prod F.law =
      ∫ p : ℝ × ℝ, min (1 - p.1) p.2 ∂F.law.prod F.law :=
    integral_prod_swap fun p : ℝ × ℝ => min (1 - p.1) p.2
  have hsi : Integrable (fun p : ℝ × ℝ => min (1 - p.2) p.1) (F.law.prod F.law) :=
    (integrable_min (F := F)).swap
  have hW : Integrable (fun p : ℝ × ℝ => 1 + (p.1 + p.2 - 1) * M.qb p.1 p.2)
      (F.law.prod F.law) := by
    refine ((integrable_welfareOne F M).add (integrable_welfareTwo F M)).congr ?_
    filter_upwards [F.ae_mem_prod] with p hp
    exact claim_8_4_welfare (M.sum_one _ hp.1 _ hp.2)
  -- the difference is `max (1 - θ₁ - θ₂) 0` and has a nonpositive expected value
  let D : ℝ × ℝ → ℝ := fun p => 2 - min (1 - p.1) p.2 - min (1 - p.2) p.1 -
    (1 + (p.1 + p.2 - 1) * M.qb p.1 p.2)
  have hDi : Integrable D (F.law.prod F.law) :=
    (((integrable_const _).sub integrable_min).sub hsi).sub hW
  have hDint : ∫ p, D p ∂F.law.prod F.law ≤ 0 := by
    have : ∫ p, D p ∂F.law.prod F.law = 2 - ∫ p : ℝ × ℝ, min (1 - p.1) p.2 ∂F.law.prod F.law -
        ∫ p : ℝ × ℝ, min (1 - p.2) p.1 ∂F.law.prod F.law -
        ∫ p : ℝ × ℝ, (1 + (p.1 + p.2 - 1) * M.qb p.1 p.2) ∂F.law.prod F.law := by
      have hc : Integrable (fun _ : ℝ × ℝ => (2 : ℝ)) (F.law.prod F.law) := integrable_const _
      have hm := hc.sub (integrable_min (F := F))
      have e1 := integral_sub (hm.sub hsi) hW
      have e2 := integral_sub hm hsi
      have e3 := integral_sub hc (integrable_min (F := F))
      simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul] at e1 e2 e3
      rw [← e3, ← e2, ← e1]
    rw [this, hs]
    linarith
  have hDval : ∀ᵐ p ∂F.law.prod F.law, D p = max (1 - p.1 - p.2) 0 := by
    filter_upwards [hfb] with p hp
    simp only [D, hp, firstBestB]
    split_ifs with h
    · rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · push Not at h
      rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hD0 : 0 ≤ᵐ[F.law.prod F.law] D := hDval.mono fun p hp => by
    rw [hp]; exact le_max_right _ _
  have hDz := (integral_eq_zero_iff_of_nonneg_ae hD0 hDi).1
    (le_antisymm hDint (integral_nonneg_of_ae hD0))
  -- so `θ₁ + θ₂ ≥ 1` with probability one, but both types are below 1/2 with positive probability
  have hnull : F.law.prod F.law (Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 (1 / 2)) = 0 := by
    refine measure_mono_null (fun p hp => ?_) (ae_iff.1 (hDz.and hDval))
    rintro ⟨h4, h5⟩
    have h6 := le_max_left (1 - p.1 - p.2) 0
    rw [← h5, h4] at h6
    have h7 := hp.1.2
    have h8 := hp.2.2
    simp only [Pi.zero_apply] at h6
    linarith
  rw [Measure.prod_prod] at hnull
  have hpos := F.law_Ioo_pos (x := 0) (y := 1 / 2) le_rfl (by norm_num) (by norm_num)
  exact (mul_eq_zero.1 hnull).elim hpos.ne' hpos.ne'

/-- **The impossibility result in terms of welfare** (Börgers, p. 152). The expected sum of the
utilities of any Bayesian incentive-compatible mechanism is strictly below the first-best value. -/
theorem claim_8_4_impossibility_welfare (F : CompromiseTypes) (M : CompromiseMechanism)
    (hic : IsBIC F M) : expectedWelfare F M < firstBestWelfare F := by
  obtain ⟨h1, h2⟩ := claim_8_4_first_best F M
  exact lt_of_le_of_ne h1 fun h => claim_8_4_impossibility F M hic (h2.1 h)

/-- The rule of Problem 8.6(e): the compromise whenever `θ₁ + θ₂ ≥ 1`, and otherwise `a` or `c` with
equal probability. -/
noncomputable def equalSplitMechanism : CompromiseMechanism where
  qa := fun x y => (1 - firstBestB x y) / 2
  qb := firstBestB
  qc := fun x y => (1 - firstBestB x y) / 2
  measurable_qa := by
    have h : Measurable fun p : ℝ × ℝ => (1 - Function.uncurry firstBestB p) / 2 :=
      (measurable_const.sub measurable_firstBestB).div_const 2
    exact h
  measurable_qb := measurable_firstBestB
  measurable_qc := by
    have h : Measurable fun p : ℝ × ℝ => (1 - Function.uncurry firstBestB p) / 2 :=
      (measurable_const.sub measurable_firstBestB).div_const 2
    exact h
  qa_nonneg := fun x _ y _ => by linarith [(firstBestB_mem x y).2]
  qb_nonneg := fun x _ y _ => (firstBestB_mem x y).1
  qc_nonneg := fun x _ y _ => by linarith [(firstBestB_mem x y).2]
  sum_one := fun x _ y _ => by ring

/-- In the rule of Problem 8.6(e), the expected utility of type `θ` with report `r` is
`1/2 + (θ - 1/2) G(r)`, where `G(r)` is the probability that the compromise is chosen. -/
theorem equalSplit_utility (F : CompromiseTypes) (θ r : ℝ) :
    utilityOne F equalSplitMechanism θ r =
      1 / 2 + (θ - 1 / 2) * F.law.real {s | 1 ≤ r + s} := by
  have := F.isProbabilityMeasure
  have hm : MeasurableSet {s : ℝ | 1 ≤ r + s} :=
    measurableSet_le measurable_const (measurable_const.add measurable_id)
  have e : ∀ s, equalSplitMechanism.qa r s + θ * equalSplitMechanism.qb r s =
      1 / 2 + (θ - 1 / 2) * ({s | 1 ≤ r + s} : Set ℝ).indicator 1 s := by
    intro s
    simp only [equalSplitMechanism, firstBestB, Set.indicator_apply, Set.mem_ofPred_eq,
      Pi.one_apply]
    split_ifs <;> ring
  have hi : Integrable (({s | 1 ≤ r + s} : Set ℝ).indicator (1 : ℝ → ℝ)) F.law :=
    (integrable_const (1 : ℝ)).indicator hm
  unfold utilityOne
  simp only [e]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_indicator_one hm]

/-- For a report `r < 1` the compromise is not certain. -/
theorem compromise_prob_lt (F : CompromiseTypes) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    F.law.real {s | 1 ≤ r + s} < 1 := by
  have := F.isProbabilityMeasure
  have hm : MeasurableSet {s : ℝ | 1 ≤ r + s} :=
    measurableSet_le measurable_const (measurable_const.add measurable_id)
  have h1 := probReal_add_probReal_compl (μ := F.law) hm
  have h2 : 0 < F.law.real {s | 1 ≤ r + s}ᶜ := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    refine ((F.law_Ioo_pos (x := 0) (y := 1 - r) le_rfl (by linarith) (by linarith)).trans_le
      (measure_mono fun s hs => ?_)).ne'
    have := hs.2
    exact fun h => by have h' : 1 ≤ r + s := h; linarith
  linarith

/-- For a report `r > 0` the compromise has positive probability. -/
theorem compromise_prob_pos (F : CompromiseTypes) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) :
    0 < F.law.real {s | 1 ≤ r + s} := by
  have := F.isProbabilityMeasure
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  refine ((F.law_Ioo_pos (x := 1 - r) (y := 1) (by linarith) (by linarith) le_rfl).trans_le
    (measure_mono fun s hs => ?_)).ne'
  have := hs.1
  change 1 ≤ r + s
  linarith

/-- **Problem 8.6(e)** (Börgers, p. 154), high types. In the rule that picks the compromise when it
is efficient, and `a` or `c` with equal probability otherwise, every type in `(1/2, 1)` gains by
reporting 1. -/
theorem problem_8_e_high (F : CompromiseTypes) {θ : ℝ} (h : 1 / 2 < θ) (h1 : θ < 1) :
    utilityOne F equalSplitMechanism θ θ < utilityOne F equalSplitMechanism θ 1 := by
  have := F.isProbabilityMeasure
  rw [equalSplit_utility, equalSplit_utility]
  have hone : F.law.real {s : ℝ | 1 ≤ 1 + s} = 1 := by
    have : F.law {s : ℝ | 1 ≤ 1 + s} = 1 := by
      refine (measure_congr (Filter.eventuallyEqSet_univ.2 ?_)).trans measure_univ
      exact F.ae_mem.mono fun s hs => by
        linarith [hs.1]
    rw [measureReal_def, this, ENNReal.toReal_one]
  rw [hone]
  have := compromise_prob_lt F (by linarith) h1
  nlinarith

/-- **Problem 8.6(e)** (Börgers, p. 154), low types: every type in `(0, 1/2)` gains by reporting
0. -/
theorem problem_8_e_low (F : CompromiseTypes) {θ : ℝ} (h0 : 0 < θ) (h : θ < 1 / 2) :
    utilityOne F equalSplitMechanism θ θ < utilityOne F equalSplitMechanism θ 0 := by
  rw [equalSplit_utility, equalSplit_utility]
  have hzero : F.law.real {s : ℝ | 1 ≤ 0 + s} = 0 := by
    have : F.law {s : ℝ | 1 ≤ 0 + s} = 0 := by
      have h2 : ∀ᵐ s ∂F.law, s ≠ 1 := measure_eq_zero_iff_ae_notMem.1 (F.law_singleton 1)
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [F.ae_mem, h2] with s hs hs1 hs2
      have : 1 ≤ 0 + s := hs2
      exact hs1 (le_antisymm hs.2 (by linarith))
    rw [measureReal_def, this, ENNReal.toReal_zero]
  rw [hzero]
  have := compromise_prob_pos F h0 (by linarith)
  nlinarith

/-- **Problem 8.6(e)** (Börgers, p. 154). The rule that picks the compromise whenever it is
efficient, and otherwise `a` and `c` with equal probability, is not Bayesian incentive-compatible,
for any density that is positive on `[0, 1]`. -/
theorem problem_8_e (F : CompromiseTypes) : ¬ IsBIC F equalSplitMechanism := fun h =>
  (problem_8_e_high F (θ := 3 / 4) (by norm_num) (by norm_num)).not_ge
    (h.1 (3 / 4) ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩)

end Borgers.VotingInterdependence
