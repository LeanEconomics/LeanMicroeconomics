/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.ExPostIncentives
import BorgersVotingInterdependence.InterdependentInstances

/-!
# Ex post incentive compatibility in the linear model

Sections 9.1, 9.3 and 9.4 of Börgers, *An Introduction to the Theory of Mechanism Design*
(pp. 156 and 162-163).

* `claim_9_4_dictator`, `claim_9_4_dictator_not_expost`: the rule on pp. 162-163 which lets agent
  `i` choose the alternative that maximizes his expected utility given his own signal, without
  transfers, is not ex post incentive-compatible, unless his choice is the same for all signals.
* `claim_9_4_linear_implementable` and `claim_9_4_linear_nonconstant`: in the model of Section 9.3
  the utility is a sum of functions of the signals of the single agents. For such utilities there
  are always ex post incentive-compatible mechanisms, with transfers, whose decision rule is not
  constant. The finding quoted on p. 162, that for generic utility functions only constant rules can
  be implemented, therefore refers to a class of utility functions which is larger than the linear
  model; the linear model is an exception.
* `claim_9_1_one_dimension`: the role of the dimension of the signals (p. 156). With two
  alternatives and one-dimensional signals the first best rule is ex post implementable if and only
  if for every agent the weight of his signal in his own relative utility and its weight in relative
  welfare do not have opposite signs (single crossing).
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

variable {I A : Type*} [Fintype I] [DecidableEq I]

/-- In the linear model of Section 9.3 every decision rule which maximizes the sum over the agents
of the utilities from the own signals, plus a constant for each alternative, is part of an ex post
incentive-compatible mechanism. The transfers charge each agent for the utility which he has from
the signals of the others. -/
theorem claim_9_4_linear_implementable (α : I → A → I → ℝ) (κ : A → ℝ) {q : (I → A → ℝ) → A}
    (hq : ∀ θ k, ∑ i, α i k i * θ i k + κ k ≤ ∑ i, α i (q θ) i * θ i (q θ) + κ (q θ)) :
    ∃ t, IsExPostIC (Θ := fun _ => A → ℝ) (interdependentValue α) q t := by
  refine ⟨fun i r => ∑ j ∈ Finset.univ.erase i, α j (q r) i * r j (q r) -
    ∑ j ∈ Finset.univ.erase i, α j (q r) j * r j (q r) - κ (q r), fun i θ y => ?_⟩
  have key : ∀ y : A → ℝ, expostPayoff (Θ := fun _ => A → ℝ) (interdependentValue α) q
      (fun i r => ∑ j ∈ Finset.univ.erase i, α j (q r) i * r j (q r) -
        ∑ j ∈ Finset.univ.erase i, α j (q r) j * r j (q r) - κ (q r)) i θ (update θ i y) =
      ∑ j, α j (q (update θ i y)) j * θ j (q (update θ i y)) + κ (q (update θ i y)) := by
    intro y
    have e : ∀ (k : A) (m : I → I), ∑ j ∈ Finset.univ.erase i, α j k (m j) * update θ i y j k =
        ∑ j ∈ Finset.univ.erase i, α j k (m j) * θ j k := fun k m =>
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    unfold expostPayoff interdependentValue
    beta_reduce
    rw [e _ fun _ => i, e _ fun j => j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (a := i) _ (fun j => α j (q (update θ i y)) j *
        θ j (q (update θ i y))) (Finset.mem_univ i)]
    ring
  have h1 := key y
  have h2 := key (θ i)
  rw [update_eq_self] at h2
  rw [h1, h2]
  exact hq θ _

/-- **The linear model is an exception to the result on constant rules** (Börgers, p. 162). In the
model of Section 9.3, whatever the weights are, as long as the signal of some agent about `a`
matters for himself, there is an ex post incentive-compatible mechanism whose rule chooses `a` for
some and `b` for other profiles of signals in the interior of the cube. -/
theorem claim_9_4_linear_nonconstant [Finite A] (α : I → A → I → ℝ) {i : I} {a b : A}
    (hab : a ≠ b) (ha : α i a i ≠ 0) :
    ∃ q t, IsExPostIC (Θ := fun _ => A → ℝ) (interdependentValue α) q t ∧
      ∃ θ θ' : I → A → ℝ, (∀ j k, θ j k ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ j k, θ' j k ∈ Set.Ioo (0 : ℝ) 1) ∧ q θ = a ∧ q θ' = b := by
  classical
  have := Fintype.ofFinite A
  have : Nonempty A := ⟨a⟩
  let v : A → (I → A → ℝ) → ℝ := fun k θ => ∑ j, α j k j * θ j k
  let M : ℝ := ∑ k, ∑ j, |α j k j|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hv : ∀ k (θ : I → A → ℝ), (∀ j k, θ j k ∈ Set.Ioo (0 : ℝ) 1) → |v k θ| ≤ M := by
    intro k θ hθ
    calc |v k θ| ≤ ∑ j, |α j k j * θ j k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |α j k j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_pos (hθ j k).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hθ j k).2.le
      _ ≤ M := Finset.single_le_sum (f := fun k => ∑ j, |α j k j|)
        (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k)
  -- the constants make `a` and `b` equally good at the centre of the cube, the others are worse
  let c : I → A → ℝ := fun _ _ => 1 / 2
  have hc : ∀ j k, c j k ∈ Set.Ioo (0 : ℝ) 1 := fun _ _ => ⟨by norm_num [c], by norm_num [c]⟩
  let κ : A → ℝ := fun k => if k = a then -v a c else if k = b then -v b c else -4 * M - 1
  choose q hq using fun θ : I → A → ℝ => Finite.exists_max fun k => v k θ + κ k
  obtain ⟨t, ht⟩ := claim_9_4_linear_implementable α κ (q := q) hq
  have hva : |v a c| ≤ M := hv a c hc
  have hκa : κ a = -v a c := by simp [κ]
  have hκb : κ b = -v b c := by simp [κ, hab.symm]
  have hκ : ∀ k, k ≠ a → k ≠ b → κ k = -4 * M - 1 := fun k h1 h2 => by simp [κ, h1, h2]
  -- move the signal of agent `i` about `a`
  let θ : ℝ → I → A → ℝ := fun e => update c i (update (c i) a (1 / 2 + e))
  have hθ : ∀ e : ℝ, |e| < 1 / 2 → ∀ j k, θ e j k ∈ Set.Ioo (0 : ℝ) 1 := by
    intro e he j k
    rw [abs_lt] at he
    simp only [θ]
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      rcases eq_or_ne k a with rfl | hk
      · rw [update_self]
        constructor <;> linarith
      · rw [update_of_ne hk]
        exact hc j k
    · rw [update_of_ne hj]
      exact hc j k
  have hva' : ∀ e, v a (θ e) = v a c + α i a i * e := by
    intro e
    simp only [v, θ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (a := i) _ (fun j => α j a j * c j a) (Finset.mem_univ i),
      update_self, update_self]
    have : ∑ j ∈ Finset.univ.erase i, α j a j * update c i (update (c i) a (1 / 2 + e)) j a =
        ∑ j ∈ Finset.univ.erase i, α j a j * c j a :=
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]
    simp only [c]
    ring
  have hvk : ∀ e k, k ≠ a → v k (θ e) = v k c := by
    intro e k hk
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [θ]
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_of_ne hk]
    · rw [update_of_ne hj]
  have hother : ∀ e, |e| < 1 / 2 → ∀ k, k ≠ a → k ≠ b →
      v k (θ e) + κ k < v b (θ e) + κ b := by
    intro e he k h1 h2
    rw [hκ k h1 h2, hκb, hvk e b hab.symm]
    have := hv k (θ e) (hθ e he)
    rw [abs_le] at this
    linarith [this.2]
  have hchoice : ∀ e, |e| < 1 / 2 → (0 < α i a i * e → q (θ e) = a) ∧
      (α i a i * e < 0 → q (θ e) = b) := by
    intro e he
    have h1 := hq (θ e) a
    have h2 := hq (θ e) b
    constructor
    · intro hpos
      by_contra hne
      by_cases hb : q (θ e) = b
      · rw [hb, hκa, hκb, hva', hvk e b hab.symm] at h1
        linarith
      · linarith [hother e he _ hne hb]
    · intro hneg
      by_contra hne
      by_cases hb : q (θ e) = a
      · rw [hb, hκa, hκb, hva', hvk e b hab.symm] at h2
        linarith
      · linarith [hother e he _ hb hne]
  have h4 : |(1 / 4 : ℝ)| < 1 / 2 := by norm_num [abs_of_pos]
  have h4' : |(-(1 / 4) : ℝ)| < 1 / 2 := by rwa [abs_neg]
  rcases ha.lt_or_gt with h | h
  · exact ⟨q, t, ht, θ (-(1 / 4)), θ (1 / 4), hθ _ h4', hθ _ h4,
      (hchoice _ h4').1 (by linarith), (hchoice _ h4).2 (by linarith)⟩
  · exact ⟨q, t, ht, θ (1 / 4), θ (-(1 / 4)), hθ _ h4, hθ _ h4',
      (hchoice _ h4).1 (by linarith), (hchoice _ h4').2 (by linarith)⟩

/-- **Dictatorial rules are not ex post incentive-compatible** (Börgers, pp. 162-163). Agent `i`
picks the alternative `c x` that maximizes his expected utility given his signal `x`, without
transfers. Suppose that the signals of some other agent matter for him, with weights that are not
zero, and that his choice is not the same for all signals. Then there are signals `θ` of all agents
for which he regrets his choice: he gains by the report of another signal `y`. -/
theorem claim_9_4_dictator [Fintype A] {μ : I → Measure (A → ℝ)} (hμ : IsInterdependentPrior μ)
    {α : I → A → I → ℝ} {i j : I} (hij : j ≠ i) (hα : ∀ k, α j k i ≠ 0) {c : (A → ℝ) → A}
    (hc : ∀ x ∈ interdependentCube A, ∀ k,
      ∫ θ, interdependentValue α i k (update θ i x) ∂Measure.pi μ ≤
        ∫ θ, interdependentValue α i (c x) (update θ i x) ∂Measure.pi μ)
    (hne : ∃ x ∈ interdependentCube A, ∃ x' ∈ interdependentCube A, c x ≠ c x') :
    ∃ θ, IsInterdependentProfile θ ∧ ∃ y ∈ interdependentCube A,
      interdependentValue α i (c (θ i)) θ < interdependentValue α i (c y) θ := by
  classical
  have := hμ.prob
  let m : A → ℝ := fun k => ∫ θ, interdependentOthers α i k θ ∂Measure.pi μ
  have hoi : ∀ k, Integrable (interdependentOthers α i k) (Measure.pi μ) := by
    intro k
    refine Integrable.of_bound (interdependentOthers_measurable α i k).aestronglyMeasurable
      (∑ j ∈ Finset.univ.erase i, |α j k i|) ?_
    filter_upwards [interdependentProfile_ae hμ.ae_mem] with θ hθ
    exact interdependentOthers_abs_le α i k hθ
  have hint : ∀ x k, ∫ θ, interdependentValue α i k (update θ i x) ∂Measure.pi μ =
      α i k i * x k + m k := by
    intro x k
    simp only [interdependentValue_update]
    rw [integral_add (integrable_const _) (hoi k)]
    simp [m]
  simp only [hint] at hc
  -- a signal at which the choice changes in every neighbourhood
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ interdependentCube A,
      ¬ ∀ᶠ y in nhdsWithin x (interdependentCube A), c y = c x := by
    by_contra hcon
    have hcon' : ∀ x ∈ interdependentCube A,
        ∀ᶠ y in nhdsWithin x (interdependentCube A), c y = c x := fun x hx => by
      by_contra h
      exact hcon ⟨x, hx, h⟩
    obtain ⟨x, hx, x', hx', hxx⟩ := hne
    let g : (A → ℝ) → ℝ := fun y => if c y = c x then 1 else 0
    have hg : ContinuousOn g (interdependentCube A) := fun y hy =>
      (continuousWithinAt_const (b := g y)).congr_of_eventuallyEq
        ((hcon' y hy).mono fun z hz => by simp only [g, hz]) rfl
    have h1 := interdependentCube_convex.isPreconnected.constant_of_mapsTo
      (T := ({0, 1} : Set ℝ)) (Set.toFinite _).isDiscrete hg (fun y _ => by
        simp only [g]
        split_ifs <;> simp) hx hx'
    simp only [g, ↓reduceIte, hxx.symm] at h1
    exact one_ne_zero h1
  -- one other alternative is chosen arbitrarily close to it, and is equally good at `x`
  obtain ⟨b, hb, hbf⟩ : ∃ b, b ≠ c x ∧
      ∃ᶠ y in nhdsWithin x (interdependentCube A), c y = b := by
    by_contra hcon
    refine hxc ?_
    have h1 : ∀ b, ∀ᶠ y in nhdsWithin x (interdependentCube A), b ≠ c x → c y ≠ b := by
      intro b
      by_cases hb : b = c x
      · exact Filter.Eventually.of_forall fun _ h => absurd hb h
      · have h2 : ¬ ∃ᶠ y in nhdsWithin x (interdependentCube A), c y = b :=
          fun h => hcon ⟨b, hb, h⟩
        exact (Filter.not_frequently.1 h2).mono fun _ h _ => h
    filter_upwards [Filter.eventually_all.2 h1] with y hy
    by_contra h
    exact hy (c y) h rfl
  have hbx : α i (c x) i * x (c x) + m (c x) ≤ α i b i * x b + m b := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ∀ᶠ y in nhdsWithin x (interdependentCube A),
        α i b i * y b + m b < α i (c x) i * y (c x) + m (c x) := by
      refine Filter.Tendsto.eventually_lt ?_ ?_ hlt
      · exact (((continuous_const.mul (continuous_apply b)).add
          continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
      · exact (((continuous_const.mul (continuous_apply (c x))).add
          continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
    obtain ⟨y, hyb, hy1, hy⟩ := (hbf.and_eventually (h1.and self_mem_nhdsWithin)).exists
    have h2 := hc y hy (c x)
    rw [hyb] at h2
    linarith
  obtain ⟨y, hyb, hy⟩ := (hbf.and_eventually self_mem_nhdsWithin).exists
  -- signals of the others which are better for `b`, relative to `c x`, than expected
  let R : (I → A → ℝ) → ℝ := fun θ =>
    interdependentOthers α i b θ - interdependentOthers α i (c x) θ
  have hRc : Continuous R := by
    refine Continuous.sub ?_ ?_ <;>
      exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply _).comp (continuous_apply j))
  obtain ⟨θ, hθ, hRθ⟩ : ∃ θ, IsInterdependentProfile θ ∧ m b - m (c x) < R θ := by
    by_contra hcon
    have hle : ∀ θ, IsInterdependentProfile θ → R θ ≤ m b - m (c x) := fun θ hθ =>
      not_lt.1 fun h => hcon ⟨θ, hθ, h⟩
    have hRi : Integrable R (Measure.pi μ) := (hoi b).sub (hoi (c x))
    have hz : ∫ θ, (m b - m (c x) - R θ) ∂Measure.pi μ = 0 := by
      rw [integral_sub (integrable_const _) hRi, integral_sub (hoi b) (hoi (c x))]
      simp [m]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [interdependentProfile_ae hμ.ae_mem] with θ hθ
      exact sub_nonneg.2 (hle θ hθ)) ((integrable_const _).sub hRi)).1 hz
    -- by continuity `R` is constant in the interior of the cube
    have hconst : ∀ ω : I → A → ℝ, (∀ l k, ω l k ∈ Set.Ioo (0 : ℝ) 1) → R ω = m b - m (c x) := by
      intro ω hω
      by_contra hneω
      have hO : IsOpen {θ | R θ ≠ m b - m (c x)} := isOpen_ne_fun hRc continuous_const
      obtain ⟨U, hU, hUS⟩ := isOpen_pi_iff'.1 hO ω hneω
      have hpos : 0 < Measure.pi μ (Set.univ.pi U) := by
        rw [Measure.pi_pi]
        exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun l _ =>
          (hμ.pos l (hU l).1 (hU l).2 (hω l)).ne')
      have hnull : Measure.pi μ (Set.univ.pi U) = 0 :=
        measure_eq_zero_iff_ae_notMem.2 (hae.mono fun θ h h' => hUS h' (by
          have h3 : m b - m (c x) - R θ = 0 := h
          linarith))
      exact hpos.ne' hnull
    let ω : ℝ → I → A → ℝ := fun e => update (fun _ _ => 1 / 2) j (update (fun _ => 1 / 2) b e)
    have hω : ∀ e ∈ Set.Ioo (0 : ℝ) 1, ∀ l k, ω e l k ∈ Set.Ioo (0 : ℝ) 1 := by
      intro e he l k
      have h2 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      simp only [ω]
      rcases eq_or_ne l j with rfl | hl
      · rw [update_self]
        rcases eq_or_ne k b with rfl | hk
        · rwa [update_self]
        · rw [update_of_ne hk]
          exact h2
      · rw [update_of_ne hl]
        exact h2
    have hRω : ∀ e, R (ω e) = α j b i * e + R (ω 0) := by
      intro e
      have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩
      have e1 : ∀ e k, interdependentOthers α i k (ω e) =
          α j k i * update (fun _ => (1 / 2 : ℝ)) b e k +
            ∑ l ∈ (Finset.univ.erase i).erase j, α l k i * (1 / 2) := by
        intro e k
        unfold interdependentOthers
        rw [← Finset.add_sum_erase _ _ hmem]
        simp only [ω]
        rw [update_self]
        congr 1
        exact Finset.sum_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]
      simp only [R, e1, update_self, update_of_ne hb.symm]
      ring
    have h1 := hconst _ (hω (1 / 4) ⟨by norm_num, by norm_num⟩)
    have h2 := hconst _ (hω (3 / 4) ⟨by norm_num, by norm_num⟩)
    rw [hRω] at h1 h2
    exact hα b (by linarith)
  refine ⟨update θ i x, interdependentProfile_update hθ i hx, y, hy, ?_⟩
  rw [update_self, hyb, interdependentValue_update, interdependentValue_update]
  simp only [R] at hRθ
  linarith

omit [Fintype I] in
/-- In a mechanism without transfers whose decision depends on the signal of agent `i` only, the
other agents cannot affect the decision, and truth-telling is optimal for them (Börgers, p. 163). -/
theorem claim_9_4_dictator_others {O : Type*} {Θ : I → Type*} (u : I → O → (∀ j, Θ j) → ℝ)
    (i : I) (c : Θ i → O) {j : I} (hij : j ≠ i) (θ : ∀ j, Θ j) (y : Θ j) :
    expostPayoff u (fun θ => c (θ i)) (fun _ _ => 0) j θ (update θ j y) =
      expostPayoff u (fun θ => c (θ i)) (fun _ _ => 0) j θ θ := by
  unfold expostPayoff
  beta_reduce
  rw [update_of_ne hij.symm]

/-- Under the assumptions of `claim_9_4_dictator` the direct mechanism in which agent `i` picks the
best alternative given his own signal, without transfers, is not ex post incentive-compatible
(Börgers, pp. 162-163). -/
theorem claim_9_4_dictator_not_expost [Fintype A] {μ : I → Measure (A → ℝ)}
    (hμ : IsInterdependentPrior μ) {α : I → A → I → ℝ} {i j : I} (hij : j ≠ i)
    (hα : ∀ k, α j k i ≠ 0) {c : (A → ℝ) → A}
    (hc : ∀ x ∈ interdependentCube A, ∀ k,
      ∫ θ, interdependentValue α i k (update θ i x) ∂Measure.pi μ ≤
        ∫ θ, interdependentValue α i (c x) (update θ i x) ∂Measure.pi μ)
    (hne : ∃ x ∈ interdependentCube A, ∃ x' ∈ interdependentCube A, c x ≠ c x') :
    ¬ IsExPostIC (Θ := fun _ : I => interdependentCube A)
      (fun l k θ => interdependentValue α l k fun j => (θ j).1) (fun θ => c (θ i).1)
      fun _ _ => 0 := by
  intro h
  obtain ⟨θ, hθ, y, hy, hlt⟩ := claim_9_4_dictator hμ hij hα hc hne
  have h1 := h i (fun j => ⟨θ j, hθ j⟩) ⟨y, hy⟩
  unfold expostPayoff at h1
  simp only [update_self, sub_zero] at h1
  exact absurd hlt (not_lt.2 h1)

/-- An instance of `claim_9_4_dictator`: two agents, two alternatives, uniformly distributed
signals, all weights equal to one. The dictator chooses the first alternative if his signal about it
is larger, and the second one otherwise. -/
theorem claim_9_4_dictator_instance :
    ∃ θ : Fin 2 → Fin 2 → ℝ, IsInterdependentProfile θ ∧ ∃ y ∈ interdependentCube (Fin 2),
      interdependentValue (fun _ _ _ => 1) 0 (if θ 0 1 ≤ θ 0 0 then 0 else 1) θ <
        interdependentValue (fun _ _ _ => 1) 0 (if y 1 ≤ y 0 then 0 else 1) θ := by
  have hμ := interdependentUniform_prior (Fin 2) (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine claim_9_4_dictator hμ (α := fun _ _ _ => 1) (i := 0) (j := 1) (by decide)
    (fun _ => one_ne_zero) (c := fun x => if x 1 ≤ x 0 then 0 else 1) (fun x _ k => ?_)
    ⟨fun k => if k = 0 then 1 else 0, fun k => ?_, fun k => if k = 0 then 0 else 1, fun k => ?_, ?_⟩
  · -- the expected utilities from the signal of the other agent are the same for both alternatives
    have e : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have hoi : ∀ k : Fin 2, Integrable (fun θ : Fin 2 → Fin 2 → ℝ => θ 1 k)
        (Measure.pi fun _ : Fin 2 => interdependentUniform (Fin 2)) := by
      intro k
      refine Integrable.of_bound (interdependentSignal_measurable 1 k).aestronglyMeasurable 1 ?_
      filter_upwards [interdependentProfile_ae hμ.ae_mem] with θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (hθ 1 k).1]
      exact (hθ 1 k).2
    have hswap : ∫ θ : Fin 2 → Fin 2 → ℝ, θ 1 0
          ∂Measure.pi (fun _ : Fin 2 => interdependentUniform (Fin 2)) =
        ∫ θ : Fin 2 → Fin 2 → ℝ, θ 1 1
          ∂Measure.pi (fun _ : Fin 2 => interdependentUniform (Fin 2)) := by
      have h1 : ∀ k : Fin 2, ∫ θ : Fin 2 → Fin 2 → ℝ, θ 1 k
          ∂Measure.pi (fun _ : Fin 2 => interdependentUniform (Fin 2)) =
            ∫ s, s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        intro k
        have h3 := integral_map (μ := Measure.pi fun _ : Fin 2 => interdependentUniform (Fin 2))
          (φ := fun θ : Fin 2 → Fin 2 → ℝ => θ 1) (measurable_pi_apply 1).aemeasurable
          (f := fun y : Fin 2 → ℝ => y k) (measurable_pi_apply k).aestronglyMeasurable
        have h4 := integral_map
          (μ := Measure.pi fun _ : Fin 2 => volume.restrict (Set.Icc (0 : ℝ) 1))
          (φ := fun y : Fin 2 → ℝ => y k) (measurable_pi_apply k).aemeasurable
          (f := fun s : ℝ => s) measurable_id.aestronglyMeasurable
        rw [(measurePreserving_eval _ 1).map_eq] at h3
        rw [(measurePreserving_eval _ k).map_eq] at h4
        rw [← h3, interdependentUniform_eq_pi, ← h4]
      rw [h1, h1]
    have hval : ∀ k : Fin 2, ∫ θ, interdependentValue (fun _ _ _ => (1 : ℝ)) (0 : Fin 2) k
        (update θ 0 x) ∂Measure.pi (fun _ : Fin 2 => interdependentUniform (Fin 2)) =
          x k + ∫ θ : Fin 2 → Fin 2 → ℝ, θ 1 1
            ∂Measure.pi (fun _ : Fin 2 => interdependentUniform (Fin 2)) := by
      intro k
      simp only [interdependentValue_update, interdependentOthers, e, Finset.sum_singleton, one_mul]
      rw [integral_add (integrable_const _) (hoi k)]
      fin_cases k
      · simp [hswap]
      · simp
    rw [hval, hval]
    refine add_le_add ?_ le_rfl
    split_ifs with h <;> fin_cases k
    · exact le_rfl
    · exact h
    · exact (not_le.1 h).le
    · exact le_rfl
  · fin_cases k <;> constructor <;> norm_num
  · fin_cases k <;> constructor <;> norm_num
  · norm_num

/-- **The role of the dimension of the signals** (Börgers, p. 156). Two alternatives, and every
agent `j` observes a one-dimensional signal `x j`; the utility of agent `i` from `a` minus that
from `b` is `∑ j, β j i * x j + κ i`. The rule which chooses `a` if and only if the sum of these
differences is positive is ex post implementable if and only if for every agent `i` the weight
`β i i` of his signal for himself and its weight `∑ j, β i j` in welfare do not have opposite
signs. -/
theorem claim_9_1_one_dimension (β : I → I → ℝ) (κ : I → ℝ) :
    (∃ t, IsExPostIC (O := Prop) (Θ := fun _ => ℝ)
      (fun i o x => open Classical in if o then ∑ j, β j i * x j + κ i else 0)
      (fun x => 0 < ∑ i, (∑ j, β j i * x j + κ i)) t) ↔ ∀ i, 0 ≤ β i i * ∑ j, β i j := by
  classical
  have hW : ∀ x : I → ℝ, ∑ i, (∑ j, β j i * x j + κ i) =
      ∑ j, (∑ i, β j i) * x j + ∑ i, κ i := by
    intro x
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  have hsplit : ∀ (w x : I → ℝ) (i : I) (y : ℝ), ∑ j, w j * update x i y j =
      w i * y + ∑ j ∈ Finset.univ.erase i, w j * x j := by
    intro w x i y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [hW]
  constructor
  · rintro ⟨t, ht⟩ i
    by_contra hneg
    rw [not_le] at hneg
    have hs : (∑ j, β i j) ≠ 0 := fun h => by rw [h, mul_zero] at hneg; exact lt_irrefl _ hneg
    -- two signals of agent `i`, for one of which `a` is chosen
    let s := ∑ j, β i j
    let K := ∑ i, κ i
    let y₁ := (1 - K) / s
    let y₀ := (-1 - K) / s
    have e : ∀ y : ℝ, ∑ j, (∑ i, β j i) * update (fun _ : I => (0 : ℝ)) i y j + ∑ i, κ i =
        s * y + K := by
      intro y
      rw [hsplit]
      simp [s, K]
    have e1 : 0 < ∑ j, (∑ i, β j i) * update (fun _ : I => (0 : ℝ)) i y₁ j + ∑ i, κ i := by
      rw [e, mul_div_cancel₀ _ hs]
      linarith
    have e0 : ¬ 0 < ∑ j, (∑ i, β j i) * update (fun _ : I => (0 : ℝ)) i y₀ j + ∑ i, κ i := by
      rw [e, mul_div_cancel₀ _ hs]
      linarith
    have h1 := ht i (update (fun _ => 0) i y₁) y₀
    have h0 := ht i (update (fun _ => 0) i y₀) y₁
    rw [update_idem] at h1 h0
    unfold expostPayoff at h1 h0
    simp only [e1, e0, ↓reduceIte] at h1 h0
    rw [hsplit (fun j => β j i)] at h1 h0
    have h2 : β i i * (y₁ - y₀) * s ^ 2 = 2 * (β i i * s) := by
      simp only [y₁, y₀]
      field_simp
      ring
    have h3 : 0 ≤ β i i * (y₁ - y₀) := by linarith
    have h4 : 0 ≤ β i i * (y₁ - y₀) * s ^ 2 := mul_nonneg h3 (sq_nonneg _)
    rw [h2] at h4
    linarith
  · intro h
    -- the price of `a` for agent `i` is his relative utility at the pivotal own signal
    let p : I → (I → ℝ) → ℝ := fun i x =>
      β i i * (-(∑ j ∈ Finset.univ.erase i, (∑ l, β j l) * x j + ∑ l, κ l) / ∑ l, β i l) +
        ∑ j ∈ Finset.univ.erase i, β j i * x j + κ i
    let p' : I → (I → ℝ) → ℝ := fun i x => if ∑ l, β i l = 0 then 0 else p i x
    have hp : ∀ i x y, p' i (update x i y) = p' i x := by
      intro i x y
      have e1 : ∀ w : I → ℝ, ∑ j ∈ Finset.univ.erase i, w j * update x i y j =
          ∑ j ∈ Finset.univ.erase i, w j * x j := fun w =>
        Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [p', p, e1]
    refine ⟨fun i x => if 0 < ∑ j, (∑ l, β j l) * x j + ∑ l, κ l then p' i x else 0,
      fun i x y => ?_⟩
    unfold expostPayoff
    simp only [hp]
    by_cases hs : ∑ l, β i l = 0
    · -- the signal of agent `i` does not affect the decision
      have e1 : ∑ j, (∑ l, β j l) * update x i y j = ∑ j, (∑ l, β j l) * x j := by
        rw [hsplit, ← Finset.add_sum_erase (a := i) _ (fun j => (∑ l, β j l) * x j)
          (Finset.mem_univ i), hs, zero_mul, zero_mul]
      simp only [e1, le_refl]
    · have hv : ∑ j, β j i * x j + κ i - p' i x =
          β i i * (∑ j, (∑ l, β j l) * x j + ∑ l, κ l) / ∑ l, β i l := by
        simp only [p', hs, ↓reduceIte, p]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (a := i) _ (fun j => (∑ l, β j l) * x j) (Finset.mem_univ i)]
        field_simp
        ring
      have hsign : 0 ≤ β i i / ∑ l, β i l := by
        rcases lt_or_gt_of_ne hs with h' | h'
        · exact div_nonneg_of_nonpos (by nlinarith [h i]) h'.le
        · exact div_nonneg (by nlinarith [h i]) h'.le
      have hv' : ∑ j, β j i * x j + κ i - p' i x =
          β i i / (∑ l, β i l) * (∑ j, (∑ l, β j l) * x j + ∑ l, κ l) := by
        rw [hv]
        ring
      split_ifs with h1 h2 h2
      · exact le_rfl
      · rw [hv', sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hsign (not_lt.1 h2)
      · rw [hv', sub_zero]
        exact mul_nonneg hsign h2.le
      · exact le_rfl

end Borgers.VotingInterdependence
