/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRationalInattention.MutualInformationChoice

/-!
# Examples 6.1 and 6.2

Strzalecki, *Stochastic Choice Theory*, pp. 83-86.

* `example_6_1`: with two equally likely states and the payoffs of Table 6.1, an agent who can buy
  information at a fixed cost between 1 and 26 violates Regularity.
* `example_6_1_partial_learning`: for a general cost function it is not enough that the cost of
  learning the state is higher than 1, as the book says: partial information can be cheaper.
* `example_6_2`: the benefit of a binary experiment, which depends on the prior.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory BayesianChoice
open scoped ENNReal

variable {S X : Type*} [Fintype S]

/-! ### Information that does not change the belief -/

/-- If an experiment does not change the belief, then its messages are independent of the state. -/
theorem eq_messageProb_of_pointLaw {M : Type*} [Fintype M] {p : beliefSet S} {β : S → M → ℝ}
    (hβ : IsExperiment β) (h : experimentLaw p β hβ = pointLaw p) {s : S}
    (hs : 0 < (p : S → ℝ) s) (m : M) : β s m = messageProb (p : S → ℝ) β m := by
  have hc : ContinuousOn (fun q : S → ℝ => (q s - (p : S → ℝ) s) ^ 2) (beliefSet S) :=
    (((continuous_apply s).sub continuous_const).pow 2).continuousOn
  have h1 := expect_experimentLaw p hβ hc
  rw [h, expect_pointLaw p hc, sub_self, zero_pow two_ne_zero, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_nonneg ((messageProb_mem p hβ).1 m)
      (sq_nonneg _)] at h1
  have h2 := messageProb_mul_posterior p.2.1 (fun s => (hβ s).1 m) s
  rcases mul_eq_zero.1 (h1 m (Finset.mem_univ m)) with h3 | h3
  · rw [h3, zero_mul] at h2
    rw [h3]
    exact (mul_eq_zero.1 h2.symm).resolve_left hs.ne'
  · rw [sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3), mul_comm] at h2
    exact (mul_left_cancel₀ hs.ne' h2).symm

/-- A linear bound on a function bounds its expectation. -/
theorem expect_le_of_linear (μ : Law S) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S))
    (a : S → ℝ) (hb : ∀ q ∈ beliefSet S, φ q ≤ ∑ s, q s * a s) :
    expect μ φ ≤ ∑ s, barycenter μ s * a s := by
  rw [← expect_linear μ a]
  exact expect_mono μ h (continuousOn_finsetSum _ fun s _ =>
    (continuousOn_coord s).mul continuousOn_const) hb

/-! ### Example 6.1 -/

/-- The payoffs of Table 6.1 (Strzalecki, p. 84). The alternatives `x`, `y`, `z` are `0`, `1`, `2`
and the states `s₁`, `s₂` are `0`, `1`. -/
def table61 : Fin 3 → Fin 2 → ℝ := ![![50, 50], ![40, 52], ![100, 0]]

/-- **A fixed cost of learning**: all information that changes the belief costs `k`. -/
noncomputable def fixedCost (k : ℝ) : CostFunction S := fun μ =>
  if upsCost squareSum μ = 0 then 0 else ENNReal.ofReal k

theorem isUPS_squareSum : IsUPS (upsCost (squareSum (S := S))) :=
  isUPS_upsCost convexOn_squareSum continuous_squareSum.continuousOn

theorem fixedCost_monotone (k : ℝ) : BlackwellMonotone (fixedCost (S := S) k) := by
  intro μ ν h
  have h1 := isUPS_squareSum.isPS.properties.2.1 μ ν h
  by_cases h2 : upsCost squareSum μ = 0
  · rw [h2] at h1
    rw [fixedCost, fixedCost, ite_eq_left h2, ite_eq_left (le_antisymm h1 bot_le)]
  · rw [fixedCost, fixedCost, ite_eq_right h2]
    split_ifs
    · exact bot_le
    · exact le_rfl

theorem fixedCost_pointLaw (k : ℝ) (p : beliefSet S) : fixedCost k (pointLaw p) = 0 :=
  ite_eq_left (isUPS_squareSum.isPS.properties.2.2.1 p)

theorem fixedCost_ne_top (k : ℝ) (μ : Law S) : fixedCost k μ ≠ ⊤ := by
  rw [fixedCost]
  split_ifs
  · exact ENNReal.zero_ne_top
  · exact ENNReal.ofReal_ne_top

theorem toReal_fixedCost {k : ℝ} (hk : 0 ≤ k) {μ : Law S} (h : upsCost squareSum μ ≠ 0) :
    (fixedCost k μ).toReal = k := by
  rw [fixedCost, ite_eq_right h, ENNReal.toReal_ofReal hk]

theorem toReal_fixedCost_le {k : ℝ} (hk : 0 ≤ k) (μ : Law S) : (fixedCost k μ).toReal ≤ k := by
  by_cases h : upsCost squareSum μ = 0
  · rwa [fixedCost, ite_eq_left h, ENNReal.toReal_zero]
  · exact (toReal_fixedCost hk h).le

/-- The menu `{x, y}` of Example 6.1. -/
def menuXY : Finset (Fin 3) := {0, 1}

theorem menuXY_nonempty : menuXY.Nonempty := ⟨0, by decide⟩

theorem sum_menuXY (g : menuXY → ℝ) :
    ∑ x, g x = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := by
  have h : (Finset.univ : Finset menuXY) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [h, Finset.sum_pair (by decide)]

theorem sum_menuXYZ (g : ↥(Finset.univ : Finset (Fin 3)) → ℝ) :
    ∑ x, g x = g ⟨0, Finset.mem_univ _⟩ + g ⟨1, Finset.mem_univ _⟩ + g ⟨2, Finset.mem_univ _⟩ := by
  refine (Finset.sum_coe_sort Finset.univ fun z => g ⟨z, Finset.mem_univ z⟩).trans ?_
  rw [Fin.sum_univ_three]

theorem belief_two {q : Fin 2 → ℝ} (hq : q ∈ beliefSet (Fin 2)) :
    0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 = 1 - q 1 := by
  have h := hq.2
  rw [Fin.sum_univ_two] at h
  exact ⟨hq.1 0, hq.1 1, by linarith⟩

/-- On `{x, y}` full information gives `51`, and no information gives more. -/
theorem informedValue_xy_le {μ : Law (Fin 2)} (h : barycenter μ = halfBelief) :
    informedValue table61 menuXY menuXY_nonempty μ ≤ 51 := by
  refine (expect_le_of_linear μ (continuous_menuValue _ _ _).continuousOn ![50, 52]
    fun q hq => Finset.sup'_le _ _ fun x hx => ?_).trans (le_of_eq ?_)
  · obtain ⟨h0, h1, h2⟩ := belief_two hq
    have : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
    rcases this with rfl | rfl <;> simp [expectedUtility, table61, Fin.sum_univ_two] <;> linarith
  · rw [h]
    simp [halfBelief, Fin.sum_univ_two]
    norm_num

/-- On `{x, y, z}` full information gives `76`, and no information gives more. -/
theorem informedValue_xyz_le {μ : Law (Fin 2)} (h : barycenter μ = halfBelief) :
    informedValue table61 Finset.univ Finset.univ_nonempty μ ≤ 76 := by
  refine (expect_le_of_linear μ (continuous_menuValue _ _ _).continuousOn ![100, 52]
    fun q hq => Finset.sup'_le _ _ fun x _ => ?_).trans (le_of_eq ?_)
  · obtain ⟨h0, h1, h2⟩ := belief_two hq
    fin_cases x <;> simp [expectedUtility, table61, Fin.sum_univ_two] <;> linarith
  · rw [h]
    simp [halfBelief, Fin.sum_univ_two]
    norm_num

theorem menuValue_xy : menuValue table61 menuXY menuXY_nonempty (halfBelief : Fin 2 → ℝ) = 50 := by
  refine le_antisymm (Finset.sup'_le _ _ fun x hx => ?_) ?_
  · have : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
    rcases this with rfl | rfl <;>
      simp [expectedUtility, table61, halfBelief, Fin.sum_univ_two] <;> norm_num
  · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (by decide : (0 : Fin 3) ∈ menuXY))
    simp [expectedUtility, table61, halfBelief, Fin.sum_univ_two]
    norm_num

theorem menuValue_xyz :
    menuValue table61 Finset.univ Finset.univ_nonempty (halfBelief : Fin 2 → ℝ) = 50 := by
  refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
  · fin_cases x <;> simp [expectedUtility, table61, halfBelief, Fin.sum_univ_two] <;> norm_num
  · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 3)))
    simp [expectedUtility, table61, halfBelief, Fin.sum_univ_two]
    norm_num

/-- The agent who always chooses `x`. -/
def alwaysX (_ : Fin 2) (x : Fin 3) : ℝ := if x = 0 then 1 else 0

/-- The agent who learns the state and then chooses `z` in `s₁` and `y` in `s₂`. -/
def learnState (s : Fin 2) (x : Fin 3) : ℝ :=
  if s = 0 then (if x = 2 then 1 else 0) else (if x = 1 then 1 else 0)

theorem isExperiment_alwaysX : IsExperiment (recommendation menuXY alwaysX) := fun s =>
  ⟨fun x => by rw [recommendation, alwaysX]; split_ifs <;> norm_num, by
    rw [sum_menuXY]
    simp [recommendation, alwaysX]⟩

theorem isExperiment_learnState : IsExperiment (recommendation Finset.univ learnState) := fun s =>
  ⟨fun x => by rw [recommendation, learnState]; split_ifs <;> norm_num, by
    rw [sum_menuXYZ]
    fin_cases s <;> simp [recommendation, learnState]⟩

/-- **Example 6.1** (Strzalecki, pp. 83-84): the two states are equally likely, the payoffs are
those of Table 6.1 and learning has a fixed cost `k` with `1 < k < 26`. Then optimal choices exist
on both menus; on `{x, y}` the agent never chooses `y`, and on `{x, y, z}` the agent chooses `z` in
the state `s₁` and `y` in the state `s₂`. So the probability of `y` increases from zero to one half
when `z` is added, and from zero to one in the state `s₂`: Regularity is violated. -/
theorem example_6_1 {k : ℝ} (h1 : 1 < k) (h2 : k < 26) :
    (∃ r, ActiveMenuRep (fixedCost k) halfBelief table61 menuXY menuXY_nonempty r) ∧
    (∃ r, ActiveMenuRep (fixedCost k) halfBelief table61 Finset.univ Finset.univ_nonempty r) ∧
    (∀ r, ActiveMenuRep (fixedCost k) halfBelief table61 menuXY menuXY_nonempty r →
      (∀ s, r s 1 = 0) ∧ messageProb (halfBelief : Fin 2 → ℝ) r 1 = 0) ∧
    ∀ r, ActiveMenuRep (fixedCost k) halfBelief table61 Finset.univ Finset.univ_nonempty r →
      r 0 2 = 1 ∧ r 1 1 = 1 ∧ messageProb (halfBelief : Fin 2 → ℝ) r 1 = 1 / 2 ∧
        messageProb (halfBelief : Fin 2 → ℝ) r 2 = 1 / 2 := by
  have hk : 0 ≤ k := by linarith
  have hhalf : ∀ s, (halfBelief : Fin 2 → ℝ) s = 1 / 2 := fun _ => rfl
  have hval : ∀ (A : Finset (Fin 3)) (hA : A.Nonempty) (μ : Law (Fin 2)),
      netValue (informedValue table61 A hA μ) (fixedCost k μ) =
        ((informedValue table61 A hA μ - (fixedCost k μ).toReal : ℝ) : EReal) := fun A hA μ =>
    netValue_of_ne_top _ (fixedCost_ne_top k μ)
  -- on `{x, y}` information is not worth its cost
  have bxy : ∀ μ : Law (Fin 2), barycenter μ = halfBelief →
      informedValue table61 menuXY menuXY_nonempty μ - (fixedCost k μ).toReal ≤ 50 ∧
        (50 ≤ informedValue table61 menuXY menuXY_nonempty μ - (fixedCost k μ).toReal →
          μ = pointLaw halfBelief) := by
    intro μ hμ
    by_cases h : upsCost squareSum μ = 0
    · have h3 := eq_pointLaw_of_upsCost hμ h
      refine ⟨?_, fun _ => h3⟩
      rw [h3, informedValue_pointLaw, menuValue_xy, fixedCost_pointLaw, ENNReal.toReal_zero,
        sub_zero]
    · have h3 := informedValue_xy_le hμ
      rw [toReal_fixedCost hk h]
      exact ⟨by linarith, fun h4 => by linarith⟩
  have bxyz : ∀ μ : Law (Fin 2), barycenter μ = halfBelief →
      informedValue table61 Finset.univ Finset.univ_nonempty μ - (fixedCost k μ).toReal ≤
        76 - k := by
    intro μ hμ
    by_cases h : upsCost squareSum μ = 0
    · rw [eq_pointLaw_of_upsCost hμ h, informedValue_pointLaw, menuValue_xyz, fixedCost_pointLaw,
        ENNReal.toReal_zero]
      linarith
    · have h3 := informedValue_xyz_le hμ
      rw [toReal_fixedCost hk h]
      linarith
  have hpt : netValue (informedValue table61 menuXY menuXY_nonempty (pointLaw halfBelief))
      (fixedCost k (pointLaw halfBelief)) = ((50 : ℝ) : EReal) := by
    rw [informedValue_pointLaw, menuValue_xy, fixedCost_pointLaw, netValue_zero]
  -- the values of the two rules
  have ox : Obedience (halfBelief : Fin 2 → ℝ) table61 menuXY alwaysX := by
    rw [obedience_iff_joint halfBelief.2.1 _ fun s x hx => (isExperiment_alwaysX s).1 ⟨x, hx⟩]
    intro x hx y hy
    have hx' : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
    have hy' : y = 0 ∨ y = 1 := by simpa [menuXY] using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      simp [alwaysX, table61, halfBelief, Fin.sum_univ_two]
    norm_num
  have oz : Obedience (halfBelief : Fin 2 → ℝ) table61 Finset.univ learnState := by
    rw [obedience_iff_joint halfBelief.2.1 _
      fun s x hx => (isExperiment_learnState s).1 ⟨x, hx⟩]
    intro x _ y _
    fin_cases x <;> fin_cases y <;>
      simp [learnState, table61, halfBelief, Fin.sum_univ_two] <;> norm_num
  have vz : informedValue table61 Finset.univ Finset.univ_nonempty (experimentLaw halfBelief
      (recommendation Finset.univ learnState) isExperiment_learnState) = 76 := by
    rw [← (recommendedValue_eq_iff table61 Finset.univ_nonempty isExperiment_learnState).2 oz,
      recommendedValue_eq, sum_menuXYZ]
    simp [learnState, table61, halfBelief, Fin.sum_univ_two]
    norm_num
  have lx : experimentLaw halfBelief (recommendation menuXY alwaysX) isExperiment_alwaysX =
      pointLaw halfBelief := by
    refine eq_pointLaw_of_upsCost (barycenter_experimentLaw _ _) ?_
    rw [upsCost, barycenter_experimentLaw,
      expect_experimentLaw _ _ continuous_squareSum.continuousOn, sum_menuXY]
    have e0 : messageProb (halfBelief : Fin 2 → ℝ) (recommendation menuXY alwaysX)
        ⟨0, by decide⟩ = 1 := by
      simp [messageProb, recommendation, alwaysX, halfBelief]
    have e1 : messageProb (halfBelief : Fin 2 → ℝ) (recommendation menuXY alwaysX)
        ⟨1, by decide⟩ = 0 := by
      simp [messageProb, recommendation, alwaysX]
    have e2 : posterior (halfBelief : Fin 2 → ℝ) (recommendation menuXY alwaysX)
        ⟨0, by decide⟩ = halfBelief := by
      funext s
      rw [posterior_eq_div (e0.trans_ne one_ne_zero), e0]
      simp [recommendation, alwaysX]
    rw [e0, e1, e2]
    simp
  refine ⟨⟨alwaysX, activeMenuRep_of_recommendation fullSupport_halfBelief isExperiment_alwaysX ox
    ⟨barycenter_experimentLaw _ _, fun ν hν => ?_⟩⟩, ⟨learnState, activeMenuRep_of_recommendation
      fullSupport_halfBelief isExperiment_learnState oz ⟨barycenter_experimentLaw _ _,
        fun ν hν => ?_⟩⟩, fun r hr => ?_, fun r hr => ?_⟩
  · rw [lx, hpt, hval, EReal.coe_le_coe_iff]
    exact (bxy ν hν).1
  · rw [hval, hval, EReal.coe_le_coe_iff, vz]
    exact (bxyz ν hν).trans (sub_le_sub_left (toReal_fixedCost_le hk _) _)
  · obtain ⟨he, ho, hopt⟩ := claim_6_2_optimal_experiment_is_choice (fixedCost_monotone k) hr
    have h3 := hopt.2 _ (barycenter_pointLaw halfBelief)
    rw [hpt, hval, EReal.coe_le_coe_iff] at h3
    have h4 := (bxy _ (barycenter_experimentLaw _ he)).2 h3
    have h5 : ∀ s, r s 1 = messageProb (halfBelief : Fin 2 → ℝ) r 1 := fun s =>
      eq_messageProb_of_pointLaw he h4 (fullSupport_halfBelief s) ⟨1, by decide⟩
    have h6 := (obedience_iff_joint halfBelief.2.1 _ fun s x hx => (he s).1 ⟨x, hx⟩).1 ho 1
      (by decide) 0 (by decide)
    have h7 : 0 ≤ messageProb (halfBelief : Fin 2 → ℝ) r 1 :=
      (messageProb_mem halfBelief he).1 ⟨1, by decide⟩
    simp only [Fin.sum_univ_two, h5, hhalf, table61] at h6
    simp at h6
    have h8 : messageProb (halfBelief : Fin 2 → ℝ) r 1 = 0 := by linarith
    exact ⟨fun s => (h5 s).trans h8, h8⟩
  · obtain ⟨he, ho, hopt⟩ := claim_6_2_optimal_experiment_is_choice (fixedCost_monotone k) hr
    have h3 := hopt.2 _ (barycenter_experimentLaw halfBelief isExperiment_learnState)
    rw [hval, hval, EReal.coe_le_coe_iff, vz] at h3
    have h4 := toReal_fixedCost_le hk
      (experimentLaw halfBelief (recommendation Finset.univ learnState) isExperiment_learnState)
    have h5 : 76 ≤ informedValue table61 Finset.univ Finset.univ_nonempty
        (experimentLaw halfBelief (recommendation Finset.univ r) he) := by
      by_cases h : upsCost squareSum
          (experimentLaw halfBelief (recommendation Finset.univ r) he) = 0
      · rw [eq_pointLaw_of_upsCost (barycenter_experimentLaw _ _) h, informedValue_pointLaw,
          menuValue_xyz, fixedCost_pointLaw, ENNReal.toReal_zero] at h3
        linarith
      · rw [toReal_fixedCost hk h] at h3
        linarith
    rw [← (recommendedValue_eq_iff table61 Finset.univ_nonempty he).2 ho, recommendedValue_eq,
      sum_menuXYZ] at h5
    simp only [Fin.sum_univ_two, hhalf, table61] at h5
    simp at h5
    have p0 := he 0
    have p1 := he 1
    have s0 := p0.2
    have s1 := p1.2
    rw [sum_menuXYZ] at s0 s1
    simp only [recommendation] at s0 s1
    have n00 : 0 ≤ r 0 0 := p0.1 ⟨0, Finset.mem_univ _⟩
    have n01 : 0 ≤ r 0 1 := p0.1 ⟨1, Finset.mem_univ _⟩
    have n10 : 0 ≤ r 1 0 := p1.1 ⟨0, Finset.mem_univ _⟩
    have n12 : 0 ≤ r 1 2 := p1.1 ⟨2, Finset.mem_univ _⟩
    have r02 : r 0 2 = 1 := by linarith
    have r11 : r 1 1 = 1 := by linarith
    have r01 : r 0 1 = 0 := by linarith
    have r12 : r 1 2 = 0 := by linarith
    refine ⟨r02, r11, ?_, ?_⟩
    · rw [messageProb_eq, Fin.sum_univ_two, hhalf, hhalf, r01, r11]
      norm_num
    · rw [messageProb_eq, Fin.sum_univ_two, hhalf, hhalf, r02, r12]
      norm_num

/-! ### Partial learning in Example 6.1 -/

/-- A convex function that is positive only near the certainty of `s₂`. -/
noncomputable def lateKink (q : Fin 2 → ℝ) : ℝ := max (36 * q 1 - 33) 0

theorem continuous_lateKink : Continuous lateKink :=
  ((continuous_const.mul (continuous_apply 1)).sub continuous_const).max continuous_const

theorem isUPS_lateKink : IsUPS (upsCost lateKink) := by
  refine isUPS_upsCost ⟨convex_beliefSet _, fun x _ y _ a b ha hb hab => ?_⟩
    continuous_lateKink.continuousOn
  simp only [lateKink, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
    (mul_nonneg hb (le_max_right _ _)))
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (36 * x 1 - 33) 0) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (36 * y 1 - 33) 0) hb
  nlinarith

/-- **A cost of learning the state above 1 is not enough in Example 6.1** (Strzalecki, p. 83): there
is a UPS cost function, so finite, Blackwell-monotone and normalized, for which learning the state
costs `3/2`, but the optimal choices from `{x, y}` exist and have a positive probability of `y`. The
agent buys partial information, which is free here. -/
theorem example_6_1_partial_learning : ∃ c : CostFunction (Fin 2), IsUPS c ∧
    c (fullLaw halfBelief) = ENNReal.ofReal (3 / 2) ∧
    (∃ r, ActiveMenuRep c halfBelief table61 menuXY menuXY_nonempty r) ∧
    ∀ r, ActiveMenuRep c halfBelief table61 menuXY menuXY_nonempty r →
      0 < messageProb (halfBelief : Fin 2 → ℝ) r 1 := by
  have hhalf : ∀ s, (halfBelief : Fin 2 → ℝ) s = 1 / 2 := fun _ => rfl
  have hL0 : lateKink (halfBelief : Fin 2 → ℝ) = 0 := by
    rw [lateKink, hhalf]
    exact max_eq_right (by norm_num)
  have hval : ∀ μ : Law (Fin 2), barycenter μ = halfBelief →
      netValue (informedValue table61 menuXY menuXY_nonempty μ) (upsCost lateKink μ) =
        ((expect μ (fun q => menuValue table61 menuXY menuXY_nonempty q - lateKink q) : ℝ) :
          EReal) := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := (isUPS_lateKink).isPS.properties.1 μ |> fun h => And.intro h h
    rw [netValue_of_ne_top _ h1, expect_sub μ (continuous_menuValue _ _ _).continuousOn
      continuous_lateKink.continuousOn, upsCost, hμ, hL0, sub_zero, ENNReal.toReal_ofReal]
    · rfl
    · exact integral_nonneg fun q => le_max_right _ _
  -- the partially revealing rule
  let r₀ : Fin 2 → Fin 3 → ℝ := ![![10 / 11, 1 / 11, 0], ![0, 1, 0]]
  have he : IsExperiment (recommendation menuXY r₀) := fun s => by
    refine ⟨fun x => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := x
      have : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
      fin_cases s <;> rcases this with rfl | rfl <;> simp [recommendation, r₀]
      norm_num
    · rw [sum_menuXY]
      fin_cases s <;> simp [recommendation, r₀]
      norm_num
  have m0 : messageProb (halfBelief : Fin 2 → ℝ) (recommendation menuXY r₀) ⟨0, by decide⟩ =
      5 / 11 := by
    simp [messageProb, recommendation, r₀, halfBelief, Fin.sum_univ_two]
    norm_num
  have m1 : messageProb (halfBelief : Fin 2 → ℝ) (recommendation menuXY r₀) ⟨1, by decide⟩ =
      6 / 11 := by
    simp [messageProb, recommendation, r₀, halfBelief, Fin.sum_univ_two]
    norm_num
  have q0 : posterior (halfBelief : Fin 2 → ℝ) (recommendation menuXY r₀) ⟨0, by decide⟩ 1 = 0 := by
    rw [posterior_eq_div (by rw [m0]; norm_num), m0]
    simp [recommendation, r₀]
  have q1 : posterior (halfBelief : Fin 2 → ℝ) (recommendation menuXY r₀) ⟨1, by decide⟩ 1 =
      11 / 12 := by
    rw [posterior_eq_div (by rw [m1]; norm_num), m1]
    simp [recommendation, r₀, halfBelief]
    norm_num
  have ho : Obedience (halfBelief : Fin 2 → ℝ) table61 menuXY r₀ := by
    rw [obedience_iff_joint halfBelief.2.1 _ fun s x hx => (he s).1 ⟨x, hx⟩]
    intro x hx y hy
    have hx' : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
    have hy' : y = 0 ∨ y = 1 := by simpa [menuXY] using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      simp [r₀, table61, halfBelief, Fin.sum_univ_two] <;> norm_num
  have hv : informedValue table61 menuXY menuXY_nonempty (experimentLaw halfBelief
      (recommendation menuXY r₀) he) = 50 + 6 / 11 := by
    rw [← (recommendedValue_eq_iff table61 menuXY_nonempty he).2 ho, recommendedValue_eq,
      sum_menuXY]
    simp [r₀, table61, halfBelief, Fin.sum_univ_two]
    norm_num
  have hnet : expect (experimentLaw halfBelief (recommendation menuXY r₀) he)
      (fun q => menuValue table61 menuXY menuXY_nonempty q - lateKink q) = 50 + 6 / 11 := by
    rw [expect_sub _ (continuous_menuValue _ _ _).continuousOn continuous_lateKink.continuousOn,
      expect_experimentLaw _ _ continuous_lateKink.continuousOn, sum_menuXY, m0, m1, lateKink,
      lateKink, q0, q1]
    change informedValue _ _ _ _ - _ = _
    rw [hv]
    norm_num
  have hbound : ∀ ν : Law (Fin 2), barycenter ν = halfBelief →
      expect ν (fun q => menuValue table61 menuXY menuXY_nonempty q - lateKink q) ≤
        50 + 6 / 11 := by
    intro ν hν
    refine (expect_le_of_linear ν ((continuous_menuValue _ _ _).sub
      continuous_lateKink).continuousOn ![50, 50 + 12 / 11] fun q hq => ?_).trans (le_of_eq ?_)
    · obtain ⟨h0, h1, h2⟩ := belief_two hq
      change menuValue table61 menuXY menuXY_nonempty q - lateKink q ≤ _
      rw [sub_le_iff_le_add]
      refine Finset.sup'_le _ _ fun x hx => ?_
      have hx' : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
      have h3 : 36 * q 1 - 33 ≤ lateKink q := le_max_left _ _
      have h4 : 0 ≤ lateKink q := le_max_right _ _
      rcases hx' with rfl | rfl <;>
        simp [expectedUtility, table61, Fin.sum_univ_two] <;> linarith
    · rw [hν]
      simp [halfBelief, Fin.sum_univ_two]
      norm_num
  refine ⟨upsCost lateKink, isUPS_lateKink, ?_, ⟨r₀, activeMenuRep_of_recommendation
    fullSupport_halfBelief he ho ⟨barycenter_experimentLaw _ _, fun ν hν => ?_⟩⟩, fun r hr => ?_⟩
  · rw [upsCost, barycenter_fullLaw, hL0, expect_fullLaw _ continuous_lateKink.continuousOn]
    congr 1
    simp [lateKink, certainty, halfBelief, Fin.sum_univ_two]
    norm_num
  · rw [hval ν hν, hval _ (barycenter_experimentLaw _ _), EReal.coe_le_coe_iff, hnet]
    exact hbound ν hν
  · obtain ⟨he', ho', hopt⟩ := claim_6_2_optimal_experiment_is_choice
      isUPS_lateKink.isPS.properties.2.1 hr
    have h3 := hopt.2 _ (barycenter_experimentLaw halfBelief he)
    rw [hval _ (barycenter_experimentLaw _ _), hval _ (barycenter_experimentLaw _ _),
      EReal.coe_le_coe_iff, hnet] at h3
    have h4 : expect (experimentLaw halfBelief (recommendation menuXY r) he')
        (fun q => menuValue table61 menuXY menuXY_nonempty q - lateKink q) ≤
          informedValue table61 menuXY menuXY_nonempty
            (experimentLaw halfBelief (recommendation menuXY r) he') :=
      expect_mono _ ((continuous_menuValue _ _ _).sub continuous_lateKink).continuousOn
        (continuous_menuValue _ _ _).continuousOn fun q _ => sub_le_self _ (le_max_right _ _)
    replace h4 := h3.trans h4
    rw [← (recommendedValue_eq_iff table61 menuXY_nonempty he').2 ho', recommendedValue_eq,
      sum_menuXY] at h4
    simp only [Fin.sum_univ_two, hhalf, table61] at h4
    simp at h4
    have s0 := (he' 0).2
    have s1 := (he' 1).2
    rw [sum_menuXY] at s0 s1
    simp only [recommendation] at s0 s1
    have n01 : 0 ≤ r 0 1 := (he' 0).1 ⟨1, by decide⟩
    rw [messageProb_eq, Fin.sum_univ_two, hhalf, hhalf]
    linarith

/-! ### Example 6.2 -/

/-- The interim utility of Example 6.2 (Strzalecki, p. 86, Figure 6.1): the agent wants to match the
state, so `v^A(q) = max (q, 1 - q)`. -/
theorem example_6_2_interim_utility {q : Fin 2 → ℝ} (hq : q ∈ beliefSet (Fin 2)) :
    menuValue match2 Finset.univ Finset.univ_nonempty q = max (q 1) (1 - q 1) := by
  obtain ⟨h0, h1, h2⟩ := belief_two hq
  have e : ∀ x, expectedUtility match2 q x = q x := fun x => by
    simp [expectedUtility, match2]
  refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) (max_le ?_ ?_)
  · rw [e]
    fin_cases x
    · exact h2.le.trans (le_max_right _ _)
    · exact le_max_left _ _
  · rw [← e 1]
    exact Finset.le_sup' _ (Finset.mem_univ _)
  · rw [← h2, ← e 0]
    exact Finset.le_sup' _ (Finset.mem_univ _)

/-- The binary experiment that is correct with the probability `1/2 + ε`. -/
noncomputable def binaryExperiment (ε : ℝ) (s m : Fin 2) : ℝ :=
  if m = s then 1 / 2 + ε else 1 / 2 - ε

theorem isExperiment_binary {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    IsExperiment (binaryExperiment ε) := fun s => by
  refine ⟨fun m => ?_, ?_⟩
  · rw [binaryExperiment]
    split_ifs <;> linarith
  · fin_cases s <;> simp [binaryExperiment, Fin.sum_univ_two] <;> norm_num

/-- **Example 6.2** (Strzalecki, p. 86): the agent wants to match one of two states. The binary
experiment is almost uninformative if `ε` is small. Its benefit is `ε > 0` for the prior `1/2`. For
other priors it is zero exactly if the distance of the prior to `1/2` is at least `ε`; so it is zero
if the prior is close enough to zero or one. -/
theorem example_6_2 {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    (experimentValue match2 Finset.univ Finset.univ_nonempty (halfBelief : Fin 2 → ℝ)
      (binaryExperiment ε) -
        menuValue match2 Finset.univ Finset.univ_nonempty (halfBelief : Fin 2 → ℝ) = ε) ∧
    ∀ p : beliefSet (Fin 2), (experimentValue match2 Finset.univ Finset.univ_nonempty
      (p : Fin 2 → ℝ) (binaryExperiment ε) -
        menuValue match2 Finset.univ Finset.univ_nonempty (p : Fin 2 → ℝ) = 0 ↔
          ε ≤ |(p : Fin 2 → ℝ) 1 - 1 / 2|) := by
  have hE := isExperiment_binary h0.le h1
  have key : ∀ p : beliefSet (Fin 2), experimentValue match2 Finset.univ Finset.univ_nonempty
      (p : Fin 2 → ℝ) (binaryExperiment ε) =
        max ((1 - (p : Fin 2 → ℝ) 1) * (1 / 2 + ε)) ((p : Fin 2 → ℝ) 1 * (1 / 2 - ε)) +
          max ((1 - (p : Fin 2 → ℝ) 1) * (1 / 2 - ε)) ((p : Fin 2 → ℝ) 1 * (1 / 2 + ε)) := by
    intro p
    obtain ⟨-, -, h2⟩ := belief_two p.2
    have h3 : ∀ m, messageProb (p : Fin 2 → ℝ) (binaryExperiment ε) m *
        menuValue match2 Finset.univ Finset.univ_nonempty
          (posterior (p : Fin 2 → ℝ) (binaryExperiment ε) m) =
            max ((p : Fin 2 → ℝ) 0 * binaryExperiment ε 0 m)
              ((p : Fin 2 → ℝ) 1 * binaryExperiment ε 1 m) := by
      intro m
      rw [messageProb_mul_menuValue p.2.1 fun s => (hE s).1 m]
      have e : ∀ x, ∑ s, (p : Fin 2 → ℝ) s * binaryExperiment ε s m * match2 x s =
          (p : Fin 2 → ℝ) x * binaryExperiment ε x m := fun x => by
        simp [match2]
      refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) (max_le ?_ ?_)
      · rw [e]
        fin_cases x
        · exact le_max_left _ _
        · exact le_max_right _ _
      · rw [← e 0]
        exact Finset.le_sup' (fun x => ∑ s, (p : Fin 2 → ℝ) s * binaryExperiment ε s m *
          match2 x s) (Finset.mem_univ 0)
      · rw [← e 1]
        exact Finset.le_sup' (fun x => ∑ s, (p : Fin 2 → ℝ) s * binaryExperiment ε s m *
          match2 x s) (Finset.mem_univ 1)
    rw [experimentValue, Fin.sum_univ_two, h3, h3, h2]
    simp [binaryExperiment]
  constructor
  · rw [key, example_6_2_interim_utility halfBelief.2]
    have e : (halfBelief : Fin 2 → ℝ) 1 = 1 / 2 := rfl
    rw [e, max_eq_left (by nlinarith), max_eq_right (by nlinarith), max_eq_left (by norm_num)]
    ring
  · intro p
    obtain ⟨h2, h3, h4⟩ := belief_two p.2
    rw [key, example_6_2_interim_utility p.2]
    set t := (p : Fin 2 → ℝ) 1
    have h5 : 0 ≤ 1 - t := h4 ▸ h2
    rcases le_total t (1 / 2) with h6 | h6
    · rw [max_eq_left (by nlinarith : t * (1 / 2 - ε) ≤ (1 - t) * (1 / 2 + ε)),
        max_eq_right (by linarith : t ≤ 1 - t), abs_of_nonpos (by linarith)]
      constructor
      · intro h7
        have h8 := le_max_right ((1 - t) * (1 / 2 - ε)) (t * (1 / 2 + ε))
        linarith
      · intro h7
        rw [max_eq_left (by linarith)]
        ring
    · rw [max_eq_right (by nlinarith : (1 - t) * (1 / 2 - ε) ≤ t * (1 / 2 + ε)),
        max_eq_left (by linarith : 1 - t ≤ t), abs_of_nonneg (by linarith)]
      constructor
      · intro h7
        have h8 := le_max_left ((1 - t) * (1 / 2 + ε)) (t * (1 / 2 - ε))
        linarith
      · intro h7
        rw [max_eq_right (by linarith)]
        ring

/-- **There is no demand for information on a linear region of `v^A`** (Strzalecki, p. 86,
footnote 3): if one alternative is optimal after every message, then the benefit is zero. -/
theorem claim_6_2_no_benefit {M : Type*} [Fintype M] (v : X → S → ℝ) {A : Finset X}
    (hA : A.Nonempty) (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β) {x : X} (hx : x ∈ A)
    (h : ∀ m, 0 < messageProb (p : S → ℝ) β m → ∀ y ∈ A,
      expectedUtility v (posterior (p : S → ℝ) β m) y ≤
        expectedUtility v (posterior (p : S → ℝ) β m) x) :
    experimentValue v A hA (p : S → ℝ) β = menuValue v A hA (p : S → ℝ) := by
  have hc : ContinuousOn (fun q : S → ℝ => ∑ s, q s * v x s) (beliefSet S) :=
    continuousOn_finsetSum _ fun s _ => (continuousOn_coord s).mul continuousOn_const
  have h1 : experimentValue v A hA (p : S → ℝ) β = expectedUtility v (p : S → ℝ) x := by
    have h2 := expect_experimentLaw p hβ hc
    rw [expect_linear, barycenter_experimentLaw] at h2
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h2.symm
    rcases ((messageProb_mem p hβ).1 m).eq_or_lt with h3 | h3
    · rw [← h3, zero_mul, zero_mul]
    · rw [← (expectedUtility_eq_menuValue_iff v hx _).2 (h m h3)]
      rfl
  refine le_antisymm (h1.trans_le (Finset.le_sup' _ hx)) ?_
  have h2 := claim_6_2_benefit_nonneg v A hA (experimentLaw p β hβ)
  rwa [barycenter_experimentLaw, claim_6_2_value_forms] at h2

end Strzalecki.RationalInattention
