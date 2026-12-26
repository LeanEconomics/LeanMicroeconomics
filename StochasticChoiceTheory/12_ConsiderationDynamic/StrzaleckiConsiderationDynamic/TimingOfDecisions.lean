/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.Real
import StrzaleckiConsiderationDynamic.UniformShocks

/-!
# Consequences of the i.i.d. assumption: option value and the timing of decisions

Strzalecki, *Stochastic Choice Theory*, Section 12.6 (pp. 162-165), on decision trees without
observable attributes.

* **Proposition 12.5** needs a positive discount factor and shocks with full support:
  `proposition_12_5_delta_zero_false` and `proposition_12_5_bounded_false` show that it fails
  otherwise. The larger variance also makes the choice probabilities differ less from one half; the
  proof shows that the total effect always favours the smaller menu.
* **Proposition 12.6** needs a positive discount factor, and shocks with unbounded support for the
  bounds and full support for the strict comparison. "Modulo ties" means that the two alternatives
  have different payoffs; if they have the same payoff, then the probability does not depend on the
  scale (`proposition_12_6_ties`).
* The shocks need not have mean zero. The formula on p. 165 omits the expected shock at the choice
  of the menu, which is the same for mean zero (`claim_12_6_early_max`).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility

universe u

variable {Z : Type u} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-! ### The option value for normal shocks -/

theorem integral_id_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2) = 1 / (2 * b) := by
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) two_pos (by norm_num) hb
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.rpow_one, Real.rpow_two]
  rw [h2, h1, show -((1 : ℝ) + 1) / 2 = -1 by norm_num, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    Real.Gamma_one, Real.rpow_neg_one]
  field_simp

/-- The difference of two independent standard normal shocks is normal with variance two. -/
theorem gaussian_diff : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ => p.1 - p.2) = gaussianReal 0 2 := by
  have h1 : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have h2 := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := 1)
  rw [add_zero, one_add_one_eq_two] at h2
  have h3 : (gaussianReal 0 1).prod (gaussianReal 0 1) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map id fun x : ℝ => -x) := by
    have h4 := Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1) measurable_id
      (measurable_neg (G := ℝ))
    rw [Measure.map_id] at h4
    refine Eq.trans ?_ h4
    exact congrArg _ h1.symm
  rw [← h2, Measure.conv]
  conv_rhs => rw [h3]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- The expected maximum of two independent standard normal variables is `1/√π`. -/
theorem gain_gaussian : gain (gaussianReal 0 1) 0 = 1 / Real.sqrt Real.pi := by
  have hm : Measurable fun x : ℝ => max x 0 := by fun_prop
  have hd : Measurable fun p : ℝ × ℝ => p.1 - p.2 := by fun_prop
  have h1 : gain (gaussianReal 0 1) 0 = ∫ x, max x 0 ∂gaussianReal 0 2 := by
    rw [← gaussian_diff, integral_map hd.aemeasurable hm.aestronglyMeasurable, gain]
    simp only [zero_add]
  have h2 : ∀ x : ℝ, gaussianPDFReal 0 2 x • max x 0 = (Set.Ioi (0 : ℝ)).indicator
      (fun x => (Real.sqrt (4 * Real.pi))⁻¹ * (x * Real.exp (-(1 / 4) * x ^ 2))) x := by
    intro x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hx), max_eq_left hx.le, gaussianPDFReal, smul_eq_mul,
        sub_zero]
      have h3 : ((2 : NNReal) : ℝ) = 2 := rfl
      rw [h3, show 2 * Real.pi * 2 = 4 * Real.pi by ring,
        show -x ^ 2 / (2 * 2) = -(1 / 4) * x ^ 2 by ring]
      ring
    · rw [Set.indicator_of_notMem (by simpa using hx), max_eq_right (not_lt.1 hx), smul_zero]
  have h4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  rw [h1, integral_gaussianReal_eq_integral_smul (by norm_num), integral_congr_ae
    (Filter.Eventually.of_forall h2), integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_id_mul_exp_neg_mul_sq (by norm_num), h4]
  have h5 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp
  norm_num

/-- **The option value of a second alternative increases with the variance of the shocks**
(Strzalecki, p. 163): for normal shocks with mean zero and standard deviation `c` and payoffs zero,
the expected utility is zero for a menu with one alternative and `c / √π` for a menu with two. -/
theorem claim_12_6_normal_option_value {X : Type u} [DecidableEq X] {x y : X} (hxy : x ≠ y) {c : ℝ}
    (hc : 0 < c) :
    socialSurplus (iidShocks (gaussianReal 0 (Real.toNNReal (c ^ 2))) X) (fun e x => 0 + e x)
        ⟨{x}, Finset.singleton_nonempty x⟩ = 0 ∧
      socialSurplus (iidShocks (gaussianReal 0 (Real.toNNReal (c ^ 2))) X) (fun e x => 0 + e x)
        ⟨{x, y}, Finset.insert_nonempty x _⟩ = c / Real.sqrt Real.pi := by
  have hv : Real.toNNReal (c ^ 2) ≠ 0 := (Real.toNNReal_pos.2 (pow_pos hc 2)).ne'
  have hi : Integrable id (gaussianReal 0 (Real.toNNReal (c ^ 2))) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h1 : gaussianReal 0 (Real.toNNReal (c ^ 2)) = (gaussianReal 0 1).map fun t => c * t := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact Real.toNNReal_of_nonneg (sq_nonneg c)
  have h2 := surplus_single hi (fun _ : X => (0 : ℝ)) x
  have h3 := surplus_pair hi (fun _ : X => (0 : ℝ)) hxy
  rw [integral_id_gaussianReal, add_zero] at h2
  rw [integral_id_gaussianReal, add_zero, zero_add, sub_zero] at h3
  refine ⟨h2, h3.trans ?_⟩
  rw [h1, gain_scaled hc, zero_div, gain_gaussian, mul_one_div]

/-! ### Proposition 12.5 -/

/-- The menu with the single payoff `z`. -/
def oneMenu {X : Type u} (z : X) : Menu X := ⟨{z}, Finset.singleton_nonempty z⟩

open Classical in
/-- The menu with the two payoffs `z` and `z'`. -/
noncomputable def twoMenu {X : Type u} (z z' : X) : Menu X :=
  ⟨{z, z'}, Finset.insert_nonempty z _⟩

theorem mem_oneMenu {X : Type u} {z x : X} : x ∈ (oneMenu z).1 ↔ x = z := Finset.mem_singleton

theorem mem_twoMenu {X : Type u} {z z' x : X} : x ∈ (twoMenu z z').1 ↔ x = z ∨ x = z' := by
  simp [twoMenu]

/-- The expected utility of a menu with two alternatives. -/
theorem surplus_twoMenu {X : Type u} (hν : Integrable id ν) (w : X → ℝ) {x y : X} (hxy : x ≠ y) :
    socialSurplus (iidShocks ν X) (fun e x => w x + e x) (twoMenu x y) =
      w y + ∫ t, t ∂ν + gain ν (w x - w y) := by
  classical
  refine Eq.trans ?_ (surplus_pair hν w hxy)
  congr 1

theorem act_oneMenu_ne {z₁ z z' : Z} (hz : z ≠ z') :
    act (n := 0) z₁ (oneMenu z) ≠ act (n := 0) z₁ (twoMenu z' z) := by
  intro he
  have h1 : z' ∈ (oneMenu z).1 := by
    have h2 : oneMenu z = twoMenu z' z := (act_injective he).2
    rw [h2]
    exact mem_twoMenu.2 (Or.inl rfl)
  exact hz (mem_oneMenu.1 h1).symm

/-- The probability of the smaller menu, for shocks that are multiplied by `c`. -/
theorem smaller_menu_prob [DecidableEq (Node Z 1)] (hν : Integrable id ν) {v : ℕ → Z → ℝ} {δ c : ℝ}
    (hc : 0 < c) {ρ : ∀ n, SCF (Node Z n)} (h : IIDRep (ν.map fun t => c * t) v δ ρ) {z₁ z z' : Z}
    (hz : z ≠ z') :
    (ρ 1).P {act (n := 0) z₁ (oneMenu z), act (n := 0) z₁ (twoMenu z' z)}
        (act (n := 0) z₁ (oneMenu z)) =
      diffProb ν (-(δ * gain ν ((v 0 z' - v 0 z) / c))) := by
  have hi := integrable_scaled hν c
  rw [choice_pair (h 1) (act_oneMenu_ne hz), treeValue_act, treeValue_act, diffProb_scaled hc]
  have h1 := surplus_single (X := Node Z 0) hi (treeValue v δ
    (fun n => iidShocks (ν.map fun t => c * t) (Node Z n)) 0) z
  have h2 := surplus_twoMenu (X := Node Z 0) hi (treeValue v δ
    (fun n => iidShocks (ν.map fun t => c * t) (Node Z n)) 0) (x := z') (y := z) hz.symm
  have h3 : ∀ a b m g : ℝ, (a + δ * (b + m) - (a + δ * (b + m + c * g))) / c = -(δ * g) := by
    intro a b m g
    field_simp
    ring
  rw [gain_scaled hc] at h2
  refine congrArg (diffProb ν) (Eq.trans ?_
    (h3 (v 1 z₁) (v 0 z) (∫ t, t ∂ν.map fun t => c * t) (gain ν ((v 0 z' - v 0 z) / c))))
  exact congrArg₂ (fun s t => (v 1 z₁ + δ * s - (v 1 z₁ + δ * t)) / c) h1 h2

/-- **Proposition 12.5** (Strzalecki, p. 163; Frick, Iijima and Strzalecki, 2019). There are two
periods and i.i.d. shocks with full support, multiplied by `c`. In the last period the menu is
either `{z}` or `{z, z'}`, where the payoff of `z'` is higher. If the discount factor is positive,
then the probability of choosing the smaller menu strictly increases in `c`. -/
theorem proposition_12_5 [DecidableEq (Node Z 1)] (hν : Integrable id ν) (hf : FullSupport ν)
    {v : ℕ → Z → ℝ} {δ : ℝ} (hδ : 0 < δ) {ρ : ℝ → ∀ n, SCF (Node Z n)}
    (h : ∀ c : ℝ, 0 < c → IIDRep (ν.map fun t => c * t) v δ (ρ c)) (z₁ : Z) {z z' : Z}
    (hz : v 0 z < v 0 z') :
    StrictMonoOn (fun c => (ρ c 1).P {act (n := 0) z₁ (oneMenu z), act (n := 0) z₁ (twoMenu z' z)}
      (act (n := 0) z₁ (oneMenu z))) (Set.Ioi 0) := by
  intro c hc c' hc' hcc
  have hne : z ≠ z' := fun he => hz.ne (congrArg (v 0) he)
  simp only
  rw [smaller_menu_prob hν hc (h c hc) hne, smaller_menu_prob hν hc' (h c' hc') hne]
  refine hf.diffProb_strictMono (neg_lt_neg (mul_lt_mul_of_pos_left ?_ hδ))
  exact gain_strictMono hν hf (div_lt_div_of_pos_left (sub_pos.2 hz) hc hcc)

/-- **Proposition 12.5 fails for the discount factor zero**: then the probability is one half for
every scale of the shocks. -/
theorem proposition_12_5_delta_zero_false [DecidableEq (Node Z 1)] {v : ℕ → Z → ℝ} {c : ℝ}
    {ρ : ∀ n, SCF (Node Z n)} (h : IIDRep (ν.map fun t => c * t) v 0 ρ) {z₁ z z' : Z}
    (hz : z ≠ z') :
    (ρ 1).P {act (n := 0) z₁ (oneMenu z), act (n := 0) z₁ (twoMenu z' z)}
      (act (n := 0) z₁ (oneMenu z)) = 1 / 2 := by
  have hne := act_oneMenu_ne (z₁ := z₁) hz
  have h1 := choice_pair (h 1) hne
  have h2 := choice_pair (h 1) hne.symm
  have h3 := (ρ 1).pair_add hne
  rw [Finset.pair_comm] at h2
  simp only [treeValue_act, zero_mul, sub_self] at h1 h2
  linarith

/-- **Proposition 12.5 fails for shocks with bounded support**: for uniform shocks on `[0, 1]` and
payoffs zero and ten the smaller menu is chosen with probability zero for the scales one and two of
the shocks. -/
theorem proposition_12_5_bounded_false :
    letI := isProbabilityMeasure_uniformLaw
    ∃ (v : ℕ → Bool → ℝ) (ρ : ℝ → ∀ n, SCF (Node Bool n)), v 0 false < v 0 true ∧
      (∀ c : ℝ, 0 < c → IIDRep (uniformLaw.map fun t => c * t) v 1 (ρ c)) ∧
      ∀ _ : DecidableEq (Node Bool 1), ∀ c : ℝ, c = 1 ∨ c = 2 →
        (ρ c 1).P {act (n := 0) false (oneMenu false), act (n := 0) false (twoMenu true false)}
          (act (n := 0) false (oneMenu false)) = 0 := by
  classical
  have h0 := isProbabilityMeasure_uniformLaw
  have ha := nullSingletonClass_uniformLaw
  let v : ℕ → Bool → ℝ := fun _ b => if b then 10 else 0
  have hex : ∀ c : ℝ, ∃ ρ : ∀ n, SCF (Node Bool n),
      0 < c → IIDRep (uniformLaw.map fun t => c * t) v 1 ρ := by
    intro c
    by_cases hc : 0 < c
    · have hb : NullSingletonClass (uniformLaw.map fun t => c * t) := by
        refine ⟨fun s => ?_⟩
        rw [Measure.map_apply (measurable_const_mul c) (measurableSet_singleton s)]
        have h1 : (fun t => c * t) ⁻¹' {s} = {s / c} := by
          ext t
          simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_div_iff hc.ne', mul_comm c]
        rw [h1]
        exact measure_singleton _
      obtain ⟨ρ, hρ⟩ := exists_iidRep (uniformLaw.map fun t => c * t) v 1
      exact ⟨ρ, fun _ => hρ⟩
    · obtain ⟨ρ, -⟩ := exists_iidRep uniformLaw v 1
      exact ⟨ρ, fun hc' => absurd hc' hc⟩
  choose ρ hρ using hex
  refine ⟨v, ρ, by simp [v], hρ, fun _ c hc => ?_⟩
  have hc0 : 0 < c := by
    rcases hc with rfl | rfl
    · exact one_pos
    · exact two_pos
  have hd : 5 ≤ (v 0 true - v 0 false) / c := by
    rcases hc with rfl | rfl <;> norm_num [v]
  rw [smaller_menu_prob integrable_uniformLaw hc0 (hρ c hc0) Bool.false_ne_true,
    gain_uniform_of_one_le (by linarith)]
  exact diffProb_uniform_of_lt (by linarith)

/-! ### Proposition 12.6 -/

/-- Packing early: in period 2 the agent chooses between the menus `{g}` and `{r}` (Strzalecki,
p. 164). Here `z₁` and `z₂` are the payoffs before the trip. -/
noncomputable def early (z₁ z₂ g r : Z) : Node Z 2 :=
  act z₁ (twoMenu (act (n := 0) z₂ (oneMenu g)) (act (n := 0) z₂ (oneMenu r)))

/-- Packing late: in period 2 the only menu is `{g, r}` (Strzalecki, p. 164). -/
noncomputable def late (z₁ z₂ g r : Z) : Node Z 2 :=
  act z₁ (oneMenu (act (n := 0) z₂ (twoMenu g r)))

theorem act_oneMenu_injective {z₂ g r : Z} (hgr : g ≠ r) :
    act (n := 0) z₂ (oneMenu g) ≠ act (n := 0) z₂ (oneMenu r) := by
  intro he
  have h1 : g ∈ (oneMenu r).1 := by
    have h2 : oneMenu g = oneMenu r := (act_injective he).2
    rw [← h2]
    exact mem_oneMenu.2 rfl
  exact hgr (mem_oneMenu.1 h1)

theorem early_ne_late {z₁ z₂ g r : Z} (hgr : g ≠ r) :
    early z₁ z₂ g r ≠ late z₁ z₂ g r := by
  intro he
  have h1 : act (n := 0) z₂ (oneMenu g) ∈ (oneMenu (act (n := 0) z₂ (twoMenu g r))).1 := by
    have h2 : twoMenu (act (n := 0) z₂ (oneMenu g)) (act (n := 0) z₂ (oneMenu r)) =
      oneMenu (act (n := 0) z₂ (twoMenu g r)) := (act_injective he).2
    rw [← h2]
    exact mem_twoMenu.2 (Or.inl rfl)
  have h3 := act_oneMenu_ne (z₁ := z₂) hgr
  have h4 := mem_oneMenu.1 h1
  have h5 : oneMenu g = twoMenu g r := (act_injective h4).2
  have h6 : r ∈ (oneMenu g).1 := by
    rw [h5]
    exact mem_twoMenu.2 (Or.inr rfl)
  exact hgr (mem_oneMenu.1 h6).symm

/-- **The utilities of packing early and late.** The first two periods have the payoffs `z₁`, `z₂`;
`m` is the mean of a shock and `d` the difference of the payoffs of the two objects. -/
theorem early_late_value (hν : Integrable id ν) (v : ℕ → Z → ℝ) (δ : ℝ)
    (z₁ z₂ : Z) {g r : Z} (hgr : g ≠ r) :
    treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (early z₁ z₂ g r) =
        v 2 z₁ + δ * (v 1 z₂ + δ * (v 0 r + ∫ t, t ∂ν) + ∫ t, t ∂ν +
          gain ν (δ * (v 0 g - v 0 r))) ∧
      treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (late z₁ z₂ g r) =
        v 2 z₁ + δ * (v 1 z₂ + δ * (v 0 r + ∫ t, t ∂ν + gain ν (v 0 g - v 0 r)) + ∫ t, t ∂ν) := by
  have h1 : ∀ x : Z, treeValue v δ (fun n => iidShocks ν (Node Z n)) 1
      (act (n := 0) z₂ (oneMenu x)) = v 1 z₂ + δ * (v 0 x + ∫ t, t ∂ν) := fun x =>
    congrArg (fun s => v 1 z₂ + δ * s) (surplus_single (X := Node Z 0) hν
      (treeValue v δ (fun n => iidShocks ν (Node Z n)) 0) x)
  have h2 : treeValue v δ (fun n => iidShocks ν (Node Z n)) 1
      (act (n := 0) z₂ (twoMenu g r)) =
        v 1 z₂ + δ * (v 0 r + ∫ t, t ∂ν + gain ν (v 0 g - v 0 r)) :=
    congrArg (fun s => v 1 z₂ + δ * s) (surplus_twoMenu (X := Node Z 0) hν
      (treeValue v δ (fun n => iidShocks ν (Node Z n)) 0) (x := g) (y := r) hgr)
  constructor
  · rw [early, treeValue_act, surplus_twoMenu hν _ (act_oneMenu_injective hgr), h1, h1]
    congr 4
    ring
  · rw [late, treeValue_act, oneMenu, surplus_single hν, h2]

/-- The probability of packing early, for shocks that are multiplied by `c`. -/
theorem early_prob [DecidableEq (Node Z 2)] (hν : Integrable id ν)
    {v : ℕ → Z → ℝ} {δ c : ℝ} (hc : 0 < c) {ρ : ∀ n, SCF (Node Z n)}
    (h : IIDRep (ν.map fun t => c * t) v δ ρ) {z₁ z₂ g r : Z} (hgr : g ≠ r) :
    (ρ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) =
      diffProb ν (δ * (gain ν (δ * ((v 0 g - v 0 r) / c)) -
        δ * gain ν ((v 0 g - v 0 r) / c))) := by
  obtain ⟨h1, h2⟩ := early_late_value (integrable_scaled hν c) v δ z₁ z₂ hgr
  rw [choice_pair (h 2) (early_ne_late hgr), h1, h2, diffProb_scaled hc, gain_scaled hc,
    gain_scaled hc]
  congr 1
  rw [mul_div_assoc]
  field_simp
  ring

/-- **Early decisions bring the largest shock forward** (Strzalecki, p. 165): for a discount factor
below one the discounted option value is smaller. -/
theorem gain_discount_pos (hν : Integrable id ν) (hu : UnboundedSupport ν) {δ : ℝ}
    (h1 : δ < 1) (d : ℝ) : 0 < gain ν (δ * d) - δ * gain ν d := by
  have key : ∀ d : ℝ, d ≤ 0 → 0 < gain ν (δ * d) - δ * gain ν d := by
    intro d hd
    have h2 : gain ν d ≤ gain ν (δ * d) := gain_mono hν (by
      linarith [mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.2 h1.le)])
    have h3 := mul_lt_mul_of_pos_right h1 (gain_pos hν hu d)
    linarith
  rcases le_total d 0 with hd | hd
  · exact key d hd
  · have h2 := key (-d) (neg_nonpos.2 hd)
    rw [mul_neg, gain_neg hν, gain_neg hν] at h2
    linarith

/-- With full support the effect becomes strictly smaller if the payoffs differ more. -/
theorem gain_discount_strictAnti (hν : Integrable id ν) (hf : FullSupport ν) {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ < 1) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    gain ν (δ * t) - δ * gain ν t < gain ν (δ * s) - δ * gain ν s := by
  have hc := gain_strictConvexOn hν hf
  have ht : 0 < t := hs.trans hst
  have e1 : δ * s < δ * t := mul_lt_mul_of_pos_left hst h0
  have e2 : δ * s < s := mul_lt_of_lt_one_left hs h1
  have e3 : δ * t < t := mul_lt_of_lt_one_left ht h1
  have h2 := hc.secant_strict_mono (Set.mem_univ (δ * s)) (Set.mem_univ (δ * t)) (Set.mem_univ t)
    e1.ne' (e1.trans e3).ne' e3
  have h3 := hc.secant_strict_mono (Set.mem_univ t) (Set.mem_univ (δ * s)) (Set.mem_univ s)
    (e1.trans e3).ne hst.ne e2
  have h4 : (gain ν (δ * s) - gain ν t) / (δ * s - t) =
      (gain ν t - gain ν (δ * s)) / (t - δ * s) := by
    rw [← neg_sub (gain ν t), ← neg_sub t, neg_div_neg_eq]
  have h5 : (gain ν s - gain ν t) / (s - t) = (gain ν t - gain ν s) / (t - s) := by
    rw [← neg_sub (gain ν t), ← neg_sub t, neg_div_neg_eq]
  rw [h4, h5] at h3
  have h6 := h2.trans h3
  rw [← mul_sub, div_lt_div_iff₀ (mul_pos h0 (sub_pos.2 hst)) (sub_pos.2 hst)] at h6
  have h7 : 0 < t - s := sub_pos.2 hst
  have h8 : gain ν (δ * t) - gain ν (δ * s) < δ * (gain ν t - gain ν s) := by
    refine lt_of_mul_lt_mul_right (a := t - s) ?_ h7.le
    linarith
  linarith

/-- **Proposition 12.6, the i.i.d. agent decides early** (Strzalecki, p. 165; Fudenberg and
Strzalecki, 2015; Frick, Iijima and Strzalecki, 2019): for shocks with a mean and unbounded support,
and a discount factor strictly between zero and one, the probability of packing early is strictly
between one half and one. -/
theorem proposition_12_6 [DecidableEq (Node Z 2)] (hν : Integrable id ν)
    (hu : UnboundedSupport ν) {v : ℕ → Z → ℝ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    {ρ : ∀ n, SCF (Node Z n)} (h : IIDRep ν v δ ρ) (z₁ z₂ : Z) {g r : Z} (hgr : g ≠ r) :
    1 / 2 < (ρ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) ∧
      (ρ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) < 1 := by
  have hne := early_ne_late (z₁ := z₁) (z₂ := z₂) hgr
  obtain ⟨e1, e2⟩ := early_late_value hν v δ z₁ z₂ hgr
  constructor
  · refine (half_lt_choice_pair (h 2) hne).2 ?_
    rw [e1, e2]
    have h2 := mul_pos h0 (gain_discount_pos hν hu h1 (v 0 g - v 0 r))
    linarith
  · have h2 := (ρ 2).pair_add hne
    have h3 := choice_pair (h 2) hne.symm
    have h4 := hu.diffProb_pos (treeValue v δ (fun n => iidShocks ν (Node Z n)) 2
      (late z₁ z₂ g r) - treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (early z₁ z₂ g r))
    rw [← h3, Finset.pair_comm] at h4
    linarith

/-- **Proposition 12.6, larger shocks lead to earlier decisions** (Strzalecki, p. 165; Frick, Iijima
and Strzalecki, 2019): if the payoffs of the two objects differ and the shocks have full support,
then the probability of packing early strictly increases in the scale `c` of the shocks. -/
theorem proposition_12_6_scale [DecidableEq (Node Z 2)]
    (hν : Integrable id ν) (hf : FullSupport ν) {v : ℕ → Z → ℝ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    {ρ : ℝ → ∀ n, SCF (Node Z n)}
    (h : ∀ c : ℝ, 0 < c → IIDRep (ν.map fun t => c * t) v δ (ρ c)) (z₁ z₂ : Z) {g r : Z}
    (hgr : v 0 g ≠ v 0 r) :
    StrictMonoOn (fun c => (ρ c 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r))
      (Set.Ioi 0) := by
  intro c hc c' hc' hcc
  have hne : g ≠ r := fun he => hgr (congrArg (v 0) he)
  simp only
  rw [early_prob hν hc (h c hc) hne, early_prob hν hc' (h c' hc') hne]
  refine hf.diffProb_strictMono (mul_lt_mul_of_pos_left ?_ h0)
  have key : ∀ d : ℝ, 0 < d → gain ν (δ * (d / c)) - δ * gain ν (d / c) <
      gain ν (δ * (d / c')) - δ * gain ν (d / c') := fun d hd =>
    gain_discount_strictAnti hν hf h0 h1 (div_pos hd hc') (div_lt_div_of_pos_left hd hc hcc)
  rcases lt_or_gt_of_ne (sub_ne_zero.2 hgr) with hd | hd
  · have h2 := key _ (neg_pos.2 hd)
    rw [neg_div, neg_div, mul_neg, mul_neg, gain_neg hν, gain_neg hν, gain_neg hν,
      gain_neg hν] at h2
    linarith
  · exact key _ hd

/-- **Ties in Proposition 12.6** (Strzalecki, p. 165): if the two objects have the same payoff, then
the probability of packing early does not depend on the scale of the shocks. -/
theorem proposition_12_6_ties [DecidableEq (Node Z 2)]
    (hν : Integrable id ν) {v : ℕ → Z → ℝ} {δ c : ℝ} (hc : 0 < c) {ρ : ∀ n, SCF (Node Z n)}
    (h : IIDRep (ν.map fun t => c * t) v δ ρ) {z₁ z₂ g r : Z} (hgr : g ≠ r)
    (hv : v 0 g = v 0 r) :
    (ρ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) =
      diffProb ν (δ * ((1 - δ) * gain ν 0)) := by
  rw [early_prob hν hc h hgr, hv, sub_self, zero_div, mul_zero]
  congr 1
  ring

/-- **Proposition 12.6 fails for the discount factor zero** (and one half is also the probability
for the discount factor one). -/
theorem proposition_12_6_boundary [DecidableEq (Node Z 2)]
    (hν : Integrable id ν) {v : ℕ → Z → ℝ} {δ : ℝ} (hδ : δ = 0 ∨ δ = 1) {ρ : ∀ n, SCF (Node Z n)}
    (h : IIDRep ν v δ ρ) (z₁ z₂ : Z) {g r : Z} (hgr : g ≠ r) :
    (ρ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) = 1 / 2 := by
  have hne := early_ne_late (z₁ := z₁) (z₂ := z₂) hgr
  obtain ⟨e1, e2⟩ := early_late_value hν v δ z₁ z₂ hgr
  have h1 := choice_pair (h 2) hne
  have h2 := choice_pair (h 2) hne.symm
  have h3 := (ρ 2).pair_add hne
  have h4 : treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (early z₁ z₂ g r) =
      treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (late z₁ z₂ g r) := by
    rw [e1, e2]
    rcases hδ with rfl | rfl
    · ring
    · simp only [one_mul]
      ring
  rw [Finset.pair_comm] at h2
  rw [h4, sub_self] at h1 h2
  linarith

/-- **Proposition 12.6 fails for shocks with bounded support**: for uniform shocks on `[0, 1]`, the
discount factor one half, and payoffs zero and ten, the probability of packing early is one half. -/
theorem proposition_12_6_bounded_false :
    letI := isProbabilityMeasure_uniformLaw
    ∃ (v : ℕ → Bool → ℝ) (ρ : ∀ n, SCF (Node Bool n)), IIDRep uniformLaw v (1 / 2) ρ ∧
      ∀ _ : DecidableEq (Node Bool 2),
        (ρ 2).P {early false false true false, late false false true false}
          (early false false true false) = 1 / 2 := by
  have h0 := isProbabilityMeasure_uniformLaw
  have ha := nullSingletonClass_uniformLaw
  let v : ℕ → Bool → ℝ := fun _ b => if b then 10 else 0
  obtain ⟨ρ, hρ⟩ := exists_iidRep uniformLaw v (1 / 2)
  refine ⟨v, ρ, hρ, fun _ => ?_⟩
  have hgr : true ≠ false := Bool.false_ne_true.symm
  have hne := early_ne_late (z₁ := false) (z₂ := false) hgr
  obtain ⟨e1, e2⟩ := early_late_value integrable_uniformLaw v (1 / 2) false false hgr
  have h1 := choice_pair (hρ 2) hne
  have h2 := choice_pair (hρ 2) hne.symm
  have h3 := (ρ 2).pair_add hne
  have hd : v 0 true - v 0 false = 10 := by norm_num [v]
  rw [hd] at e1 e2
  rw [gain_uniform_of_one_le (by norm_num)] at e1 e2
  rw [Finset.pair_comm] at h2
  rw [e1, e2] at h1 h2
  ring_nf at h1 h2 h3 ⊢
  linarith

/-- **The computation on p. 165** (Strzalecki): if both objects have the payoff `v`, the payoffs
before the trip are zero, and the shocks have mean zero, then late packing has the value
`δ² v + δ² E max(ε(g), ε(r))` and early packing the value `δ² v + δ E max(ε(g), ε(r))`, which is at
least as large. -/
theorem claim_12_6_early_max (hν : Integrable id ν)
    (hm : ∫ t, t ∂ν = 0) {v : ℕ → Z → ℝ} {δ a : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {z₁ z₂ g r : Z}
    (hgr : g ≠ r) (hz₁ : v 2 z₁ = 0) (hz₂ : v 1 z₂ = 0) (hg : v 0 g = a) (hr : v 0 r = a) :
    let M := socialSurplus (iidShocks ν Z) (fun e x => 0 + e x) (twoMenu g r)
    treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (late z₁ z₂ g r) = δ ^ 2 * a + δ ^ 2 * M ∧
      treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (early z₁ z₂ g r) = δ ^ 2 * a + δ * M ∧
      δ ^ 2 * a + δ ^ 2 * M ≤ δ ^ 2 * a + δ * M := by
  obtain ⟨e1, e2⟩ := early_late_value hν v δ z₁ z₂ hgr
  have h2 : socialSurplus (iidShocks ν Z) (fun e x => 0 + e x) (twoMenu g r) = gain ν 0 := by
    refine (surplus_twoMenu hν (fun _ => 0) hgr).trans ?_
    rw [hm, sub_self]
    ring
  intro M
  have h3 : 0 ≤ M := by
    simp only [M, h2]
    exact gain_nonneg ν 0
  refine ⟨?_, ?_, ?_⟩
  · rw [e2, hz₁, hz₂, hg, hr, hm, sub_self]
    simp only [M, h2]
    ring
  · rw [e1, hz₁, hz₂, hg, hr, hm, sub_self, mul_zero]
    simp only [M, h2]
    ring
  · have h4 : δ ^ 2 ≤ δ := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h4 h3]

/-- **The agent of Chapter 8 decides late** (Strzalecki, pp. 164-165): if the utilities `g`, `r` of
the two objects are random and the agent learns `m₁` in period 1 and `m₂` in period 2, then the
value of choosing with the full information is at least as large as the value of choosing in period
2. This holds by the conditional Jensen inequality. -/
theorem claim_12_6_late_preferred {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω} (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    {g r : Ω → ℝ} (hg : Integrable g P) (hr : Integrable r P) :
    P[fun ω => max ((P[g|m₂]) ω) ((P[r|m₂]) ω)|m₁] ≤ᵐ[P] P[fun ω => max (g ω) (r ω)|m₁] := by
  have hM : Integrable (fun ω => max (g ω) (r ω)) P := hg.sup hr
  have h1 : P[g|m₂] ≤ᵐ[P] P[fun ω => max (g ω) (r ω)|m₂] :=
    condExp_mono hg hM (Filter.Eventually.of_forall fun ω => le_max_left _ _)
  have h2 : P[r|m₂] ≤ᵐ[P] P[fun ω => max (g ω) (r ω)|m₂] :=
    condExp_mono hr hM (Filter.Eventually.of_forall fun ω => le_max_right _ _)
  have h3 : (fun ω => max ((P[g|m₂]) ω) ((P[r|m₂]) ω)) ≤ᵐ[P]
      P[fun ω => max (g ω) (r ω)|m₂] := by
    filter_upwards [h1, h2] with ω h4 h5
    exact max_le h4 h5
  exact (condExp_mono (integrable_condExp.sup integrable_condExp) integrable_condExp h3).trans
    (condExp_condExp_of_le h₁₂ h₂).le

/-- **The agent of Chapter 8 is indifferent if the forecast is perfect** (Strzalecki, p. 165): if
the utilities are known in period 2, then the two values are equal. -/
theorem claim_12_6_perfect_forecast {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω} (h₂ : m₂ ≤ m₀)
    {g r : Ω → ℝ} (hg : Integrable g P) (hr : Integrable r P) (hg' : StronglyMeasurable[m₂] g)
    (hr' : StronglyMeasurable[m₂] r) :
    P[fun ω => max ((P[g|m₂]) ω) ((P[r|m₂]) ω)|m₁] = P[fun ω => max (g ω) (r ω)|m₁] := by
  rw [condExp_of_stronglyMeasurable h₂ hg' hg, condExp_of_stronglyMeasurable h₂ hr' hr]

/-! ### Permanent unobserved heterogeneity -/

/-- The average of a measurable function with values strictly between `a` and `b` is strictly
between `a` and `b`. -/
theorem average_mem_Ioo {Θ : Type*} [MeasurableSpace Θ] (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    {f : Θ → ℝ} (hf : Measurable f) {a b : ℝ} (h : ∀ θ, a < f θ ∧ f θ < b) :
    a < ∫ θ, f θ ∂π₀ ∧ ∫ θ, f θ ∂π₀ < b := by
  have hi : Integrable f π₀ := by
    refine Integrable.mono' (integrable_const (max |a| |b|)) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => ?_)
    exact abs_le_max_abs_abs (h θ).1.le (h θ).2.le
  have hu : π₀ Set.univ ≠ 0 := by
    rw [measure_univ]
    exact one_ne_zero
  have key : ∀ g : Θ → ℝ, Integrable g π₀ → (∀ θ, 0 < g θ) → 0 < ∫ θ, g θ ∂π₀ := by
    intro g hg hpos
    refine (integral_pos_iff_support_of_nonneg (fun θ => (hpos θ).le) hg).2 ?_
    have h1 : Function.support g = Set.univ := Set.eq_univ_of_forall fun θ => (hpos θ).ne'
    rw [h1]
    exact hu.bot_lt
  have h1 := key (fun θ => f θ - a) (hi.sub (integrable_const a)) fun θ => sub_pos.2 (h θ).1
  have h2 := key (fun θ => b - f θ) ((integrable_const b).sub hi) fun θ => sub_pos.2 (h θ).2
  rw [integral_sub hi (integrable_const a), integral_const, probReal_univ, one_smul] at h1
  rw [integral_sub (integrable_const b) hi, integral_const, probReal_univ, one_smul] at h2
  exact ⟨sub_pos.1 h1, sub_pos.1 h2⟩

/-- **Mixtures inherit Weak Preference for Flexibility** (Strzalecki, p. 163): the axiom holds if
every type `θ` of the agent satisfies it, where the type is permanent and not observed. -/
theorem claim_12_6_mixture_flexibility {Θ : Type*} [MeasurableSpace Θ] (π₀ : Measure Θ)
    [IsProbabilityMeasure π₀] {ρ : Θ → ∀ n, SCF (Node Z n)} {τ : ∀ n, SCF (Node Z n)}
    (hm : ∀ n A x, Measurable fun θ => (ρ θ n).P A x)
    (hτ : ∀ n A x, (τ n).P A x = ∫ θ, (ρ θ n).P A x ∂π₀)
    (h : ∀ θ, WeakPreferenceForFlexibility (ρ θ)) : WeakPreferenceForFlexibility τ := by
  intro n z A B hAB C hC
  rw [hτ]
  exact average_mem_Ioo π₀ (hm _ _ _) fun θ => h θ n z A B hAB C hC

/-- **Mixtures inherit the effects of the scale of the shocks** (Strzalecki, p. 163): let `f θ c` be
a choice probability of type `θ` if the shocks are multiplied by `c`. If it strictly increases in
`c` for all types, as in Propositions 12.5 and 12.6, then so does the choice probability of the
mixture. -/
theorem claim_12_6_mixture_scale {Θ : Type*} [MeasurableSpace Θ] (π₀ : Measure Θ)
    [IsProbabilityMeasure π₀] {f : Θ → ℝ → ℝ} (hm : ∀ c, Measurable fun θ => f θ c)
    (h01 : ∀ θ c, 0 ≤ f θ c ∧ f θ c ≤ 1) (h : ∀ θ, StrictMonoOn (f θ) (Set.Ioi 0)) :
    StrictMonoOn (fun c => ∫ θ, f θ c ∂π₀) (Set.Ioi 0) := by
  intro c hc c' hc' hcc
  have hi : ∀ c, Integrable (fun θ => f θ c) π₀ := fun c =>
    Integrable.mono' (integrable_const 1) (hm c).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h01 θ c).1]
        exact (h01 θ c).2)
  have hd : Measurable fun θ => f θ c' - f θ c := (hm c').sub (hm c)
  have h1 := average_mem_Ioo π₀ hd (a := 0) (b := 2) fun θ =>
    ⟨sub_pos.2 (h θ hc hc' hcc), by linarith [(h01 θ c).1, (h01 θ c').2]⟩
  have h2 := h1.1
  rw [integral_sub (hi c') (hi c)] at h2
  exact sub_pos.1 h2

/-- **Mixtures inherit the preference for early decisions** (Strzalecki, p. 163): Proposition 12.6
holds if every type has an i.i.d. representation; payoffs, discount factors and the distributions of
the shocks may depend on the type. -/
theorem claim_12_6_mixture_early [DecidableEq (Node Z 2)] {Θ : Type*}
    [MeasurableSpace Θ] (π₀ : Measure Θ) [IsProbabilityMeasure π₀] {κ : Θ → Measure ℝ}
    [∀ θ, IsProbabilityMeasure (κ θ)] (hκ : ∀ θ, Integrable id (κ θ))
    (hu : ∀ θ, UnboundedSupport (κ θ)) {v : Θ → ℕ → Z → ℝ} {δ : Θ → ℝ}
    (hδ : ∀ θ, 0 < δ θ ∧ δ θ < 1) {ρ : Θ → ∀ n, SCF (Node Z n)} {τ : ∀ n, SCF (Node Z n)}
    (h : ∀ θ, IIDRep (κ θ) (v θ) (δ θ) (ρ θ)) (hm : ∀ n A x, Measurable fun θ => (ρ θ n).P A x)
    (hτ : ∀ n A x, (τ n).P A x = ∫ θ, (ρ θ n).P A x ∂π₀) (z₁ z₂ : Z) {g r : Z} (hgr : g ≠ r) :
    1 / 2 < (τ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) ∧
      (τ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) < 1 := by
  rw [hτ]
  exact average_mem_Ioo π₀ (hm _ _ _) fun θ =>
    proposition_12_6 (hκ θ) (hu θ) (hδ θ).1 (hδ θ).2 (h θ) z₁ z₂ hgr

end Strzalecki.ConsiderationDynamic
