/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.InterdependentPrimitives

/-!
# When the first condition of Proposition 9.1 can hold

Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 159-160). The first
condition of Proposition 9.1 says that for every first best rule the interim probabilities are
differentiable and have partial derivatives which are not zero, for all agents, alternatives and
signals of the closed cube.

* `claim_9_3_condition_single_agent`: with one agent the condition holds for no weights.
* `claim_9_3_condition_two_agents`: with two agents and bounded densities it holds for no weights,
  for any number (at least two) of alternatives. At one corner of the cube of one of the agents some
  alternative is chosen with probability zero, and this probability is of second order close to the
  corner.

Hence the condition as printed needs at least three agents, for which it can be satisfied
(`proposition_9_1_instance_three`), and the local version `proposition_9_1_local` or the version
`proposition_9_1_primitive` is needed for two agents.
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

variable {I A : Type*} [Fintype A] [Fintype I] [DecidableEq I]

/-- The first condition of Proposition 9.1 (Börgers, p. 159): the interim probabilities of every
first best rule are differentiable, with partial derivatives that are never zero. -/
def InterdependentCondition [DecidableEq A] (μ : I → Measure (A → ℝ)) (α : I → A → I → ℝ) : Prop :=
  ∀ q, IsInterdependentRule q → IsInterdependentFirstBest α q → ∀ (i : I) (a : A),
    DifferentiableOn ℝ (fun x => interdependentProb μ q i x a) (interdependentCube A) ∧
      ∀ b, ∀ x ∈ interdependentCube A, fderivWithin ℝ (fun x => interdependentProb μ q i x a)
        (interdependentCube A) x (Pi.single b 1) ≠ 0

/-- With a single agent the first condition of Proposition 9.1 fails for all weights: the interim
probabilities of a deterministic first best rule are zero or one, so that they are constant if they
are continuous. -/
theorem claim_9_3_condition_single_agent [DecidableEq A] [Nonempty A] [Subsingleton I] (i : I)
    (μ : I → Measure (A → ℝ)) [∀ i, IsProbabilityMeasure (μ i)] (α : I → A → I → ℝ) :
    ¬ InterdependentCondition μ α := by
  intro h
  obtain ⟨q, hq, hf, hdet⟩ := exists_interdependentFirstBest α
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨hd, hne⟩ := h q hq hf i a
  have hval : ∀ x, interdependentProb μ q i x a = q (fun _ => x) a := by
    intro x
    have e : ∀ θ : I → A → ℝ, update θ i x = fun _ => x := by
      intro θ
      funext j
      rw [Subsingleton.elim j i, update_self]
    simp only [interdependentProb, e]
    simp
  have h0 : (0 : A → ℝ) ∈ interdependentCube A := fun k => ⟨le_rfl, zero_le_one⟩
  have hconst : ∀ x ∈ interdependentCube A,
      interdependentProb μ q i x a = interdependentProb μ q i 0 a := by
    intro x hx
    refine interdependentCube_convex.isPreconnected.constant_of_mapsTo
      (T := ({0, 1} : Set ℝ)) (Set.toFinite _).isDiscrete hd.continuousOn (fun y _ => ?_) hx h0
    change interdependentProb μ q i y a ∈ ({0, 1} : Set ℝ)
    rw [hval]
    exact hdet _ a
  refine hne a 0 h0 ?_
  rw [fderivWithin_congr hconst rfl, fderivWithin_const_apply]
  rfl

/-- One of two agents, at a corner of his cube. If the range of welfare differences which come from
agent `j` is not larger than what agent `i` can produce, then at the corner the probability of `b`
is zero and has the derivative zero in direction `a`. -/
theorem interdependent_corner [DecidableEq A] {μ : I → Measure (A → ℝ)}
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q)
    (hf : IsInterdependentFirstBest α q) {i j : I} (hij : j ≠ i) (hI : ∀ m, m = i ∨ m = j)
    {M : ℝ} (hM : ∀ s : Set (A → ℝ), (μ j).real s ≤ M * volume.real s) {a b : A} (hab : a ≠ b)
    (hja : interdependentWeight α j a ≠ 0) (hjb : interdependentWeight α j b ≠ 0)
    (hgap : max 0 (interdependentWeight α j b) - min 0 (interdependentWeight α j a) ≤
      max 0 (interdependentWeight α i a) - min 0 (interdependentWeight α i b)) :
    ∃ x ∈ interdependentCube A, ∀ L : (A → ℝ) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun y => interdependentProb μ q i y b) L (interdependentCube A) x →
        L (Pi.single a 1) = 0 := by
  let s := interdependentWeight α
  -- the corner at which `a` is as good as possible and `b` as bad as possible
  let x₀ : A → ℝ := fun k => if k = a then (if 0 < s i a then 1 else 0) else
    if k = b then (if 0 < s i b then 0 else 1) else 0
  have hx₀ : x₀ ∈ interdependentCube A := by
    intro k
    simp only [x₀]
    split_ifs <;> constructor <;> norm_num
  have hsa : s i a * x₀ a = max 0 (s i a) := by
    simp only [x₀, ↓reduceIte]
    split_ifs with h
    · rw [mul_one, max_eq_right h.le]
    · rw [mul_zero, max_eq_left (not_lt.1 h)]
  have hsb : s i b * x₀ b = min 0 (s i b) := by
    simp only [x₀, hab.symm, ↓reduceIte]
    split_ifs with h
    · rw [mul_zero, min_eq_left h.le]
    · rw [mul_one, min_eq_right (not_lt.1 h)]
  refine ⟨x₀, hx₀, fun L hL => ?_⟩
  -- the corner of the cube of agent `j` which is the most favourable one for `b`
  let eb : ℝ := if 0 < s j b then 1 else 0
  let ea : ℝ := if 0 < s j a then 0 else 1
  have hja' : 0 < |s j a| := abs_pos.2 hja
  have hjb' : 0 < |s j b| := abs_pos.2 hjb
  let K : ℝ := |s i a| / |s j a| + |s i a| / |s j b|
  have hK0 : 0 ≤ K := by positivity
  have hdist : ∀ y ∈ interdependentCube A, ∀ h : ℝ, 0 ≤ h →
      s i a * x₀ a - |s i a| * h + s j a * y a ≤ s i b * x₀ b + s j b * y b →
        |y a - ea| ≤ K * h ∧ |y b - eb| ≤ K * h := by
    intro y hy h hh hle
    have e1 : s j a * y a - min 0 (s j a) = |s j a| * |y a - ea| := by
      simp only [ea]
      have h1 := hy a
      split_ifs with h0
      · rw [min_eq_left h0.le, abs_of_pos h0, sub_zero, sub_zero, abs_of_nonneg h1.1]
      · rw [min_eq_right (not_lt.1 h0), abs_of_nonpos (not_lt.1 h0),
          abs_of_nonpos (by linarith [h1.2])]
        ring
    have e2 : max 0 (s j b) - s j b * y b = |s j b| * |y b - eb| := by
      simp only [eb]
      have h1 := hy b
      split_ifs with h0
      · rw [max_eq_right h0.le, abs_of_pos h0, abs_of_nonpos (by linarith [h1.2])]
        ring
      · rw [max_eq_left (not_lt.1 h0), abs_of_nonpos (not_lt.1 h0), sub_zero,
          abs_of_nonneg h1.1]
        ring
    have hgap' : max 0 (s j b) - min 0 (s j a) ≤ max 0 (s i a) - min 0 (s i b) := hgap
    rw [hsa, hsb] at hle
    have e3 : |s j a| * |y a - ea| + |s j b| * |y b - eb| ≤ |s i a| * h := by
      rw [← e1, ← e2]
      linarith
    have n1 : 0 ≤ |s j a| * |y a - ea| := by positivity
    have n2 : 0 ≤ |s j b| * |y b - eb| := by positivity
    have n3 : 0 ≤ |s i a| / |s j a| * h := by positivity
    have n4 : 0 ≤ |s i a| / |s j b| * h := by positivity
    constructor
    · have : |y a - ea| ≤ |s i a| / |s j a| * h := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hja']
        linarith
      simp only [K, add_mul]
      linarith
    · have : |y b - eb| ≤ |s i a| / |s j b| * h := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hjb']
        linarith
      simp only [K, add_mul]
      linarith
  -- the probability of `b` close to the corner
  have hQ : ∀ (x : A → ℝ), x ∈ interdependentCube A → ∀ h : ℝ, 0 ≤ h →
      s i a * x₀ a - |s i a| * h ≤ s i a * x a → x b = x₀ b →
        0 ≤ interdependentProb μ q i x b ∧
          interdependentProb μ q i x b ≤ M * (2 * (K * h)) ^ 2 := by
    intro x hx h hh hxa hxb
    let E : Set (A → ℝ) := Set.univ.pi fun k =>
      if k = a then Set.Icc (ea - K * h) (ea + K * h) else
        if k = b then Set.Icc (eb - K * h) (eb + K * h) else Set.Icc 0 1
    have hE : MeasurableSet E := MeasurableSet.univ_pi fun k => by
      split_ifs <;> exact measurableSet_Icc
    have hvol : volume.real E = (2 * (K * h)) ^ 2 := by
      have hKh : 0 ≤ K * h := mul_nonneg hK0 hh
      rw [measureReal_def, volume_pi_pi, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.prod_eq_one]
      · simp only [↓reduceIte, hab.symm, Real.volume_Icc]
        rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
        ring
      · intro k hk
        have h1 := Finset.ne_of_mem_erase hk
        have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [h1, h2]
    have hmem : ∀ θ, IsInterdependentProfile θ → 0 < q (update θ i x) b → θ j ∈ E := by
      intro θ hθ hpos
      have h1 := hf _ (interdependentProfile_update hθ i hx) b hpos a
      have hW : ∀ k, interdependentWelfare α k (update θ i x) = s i k * x k + s j k * θ j k := by
        intro k
        rw [interdependentWelfare_eq]
        have e : (Finset.univ : Finset I) = {i, j} := by
          ext m
          simpa using hI m
        rw [e, Finset.sum_pair hij.symm, update_self, update_of_ne hij]
      rw [hW, hW, hxb] at h1
      obtain ⟨h2, h3⟩ := hdist (θ j) (hθ j) h hh (by linarith)
      rw [abs_le] at h2 h3
      refine Set.mem_univ_pi.2 fun k => ?_
      split_ifs with hka hkb
      · rw [hka]
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · rw [hkb]
        exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
      · exact hθ j k
    constructor
    · refine integral_nonneg_of_ae ?_
      filter_upwards [interdependentProfile_ae hμ] with θ hθ
      exact hq.nonneg _ (interdependentProfile_update hθ i hx) b
    · have hpre : MeasurableSet ((fun θ : I → A → ℝ => θ j) ⁻¹' E) := measurable_pi_apply j hE
      calc interdependentProb μ q i x b
          ≤ ∫ θ, ((fun θ : I → A → ℝ => θ j) ⁻¹' E).indicator 1 θ ∂Measure.pi μ := by
            refine integral_mono_ae (interdependentProb_integrable hμ hq i hx b)
              ((integrable_const (1 : ℝ)).indicator hpre) ?_
            filter_upwards [interdependentProfile_ae hμ] with θ hθ
            have hθ' := interdependentProfile_update hθ i hx
            by_cases hθE : θ ∈ (fun θ : I → A → ℝ => θ j) ⁻¹' E
            · rw [Set.indicator_of_mem hθE]
              exact hq.le_one hθ' b
            · rw [Set.indicator_of_notMem hθE]
              exact not_lt.1 fun h' => hθE (hmem θ hθ h')
        _ = (μ j).real E := by
            rw [integral_indicator_one hpre, measureReal_def, measureReal_def,
              (measurePreserving_eval μ j).measure_preimage hE.nullMeasurableSet]
        _ ≤ M * (2 * (K * h)) ^ 2 := (hM E).trans_eq (by rw [hvol])
  -- the derivative in direction `a`
  by_contra hD
  have hD' : 0 < |L (Pi.single a 1)| := abs_pos.2 hD
  have h1 := (Asymptotics.isLittleO_iff.1 (hasFDerivWithinAt_iff_isLittleO.1 hL))
    (show 0 < |L (Pi.single a 1)| / 2 by positivity)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at h1
  obtain ⟨δ, hδ, h1⟩ := h1
  have hM0 : 0 ≤ M := by
    have h2 := (measureReal_nonneg (μ := μ j) (s := interdependentCube A)).trans (hM _)
    have h3 : volume.real (interdependentCube A) = 1 := by
      rw [interdependentCube_eq_pi, measureReal_def, volume_pi_pi]
      simp
    rwa [h3, mul_one] at h2
  let B : ℝ := M * (2 * K) ^ 2
  have hB : 0 ≤ B := by positivity
  let h : ℝ := min (min (δ / 2) 1) (|L (Pi.single a 1)| / (4 * (B + 1)))
  have hh : 0 < h := by positivity
  have hhδ : h < δ := by
    have : h ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hh1 : h ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hhB : B * h < |L (Pi.single a 1)| / 2 := by
    have h2 : h ≤ |L (Pi.single a 1)| / (4 * (B + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  let σ : ℝ := if 0 < s i a then -1 else 1
  have hσ : |σ| = 1 := by
    simp only [σ]
    split_ifs <;> simp
  let x := update x₀ a (x₀ a + σ * h)
  have hx : x ∈ interdependentCube A := by
    refine interdependentCube_update hx₀ a ?_
    simp only [x₀, σ, ↓reduceIte]
    split_ifs <;> constructor <;> linarith
  have hsub : x - x₀ = (σ * h) • (Pi.single a 1 : A → ℝ) := by
    funext k
    rcases eq_or_ne k a with rfl | hk
    · simp [x]
    · simp [x, hk]
  have hnorm : ‖x - x₀‖ = h := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hh, Pi.norm_single,
      norm_one, mul_one]
  have h2 := h1 ⟨by rw [Metric.mem_ball, dist_eq_norm, hnorm]; exact hhδ, hx⟩
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at h2
  rw [hnorm, hsub, map_smul, smul_eq_mul] at h2
  have h3 := hQ x₀ hx₀ 0 le_rfl (by linarith) rfl
  have h4 := hQ x hx h hh.le (by
    simp only [x, update_self]
    have : s i a * (σ * h) = -(|s i a| * h) := by
      simp only [σ]
      split_ifs with h0
      · rw [abs_of_pos h0]
        ring
      · rw [abs_of_nonpos (not_lt.1 h0)]
        ring
    linarith) (update_of_ne hab.symm _ _)
  have h5 : interdependentProb μ q i x₀ b = 0 := by
    refine le_antisymm (h3.2.trans_eq ?_) h3.1
    ring
  rw [h5, sub_zero] at h2
  have h6 : |σ * h * L (Pi.single a 1)| = h * |L (Pi.single a 1)| := by
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hh]
  have h7 : |σ * h * L (Pi.single a 1)| ≤ |L (Pi.single a 1)| / 2 * h + B * h * h := by
    have e : σ * h * L (Pi.single a 1) = interdependentProb μ q i x b -
        (interdependentProb μ q i x b - σ * h * L (Pi.single a 1)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h4.1]
    have h8 : M * (2 * (K * h)) ^ 2 = B * h * h := by ring
    linarith [h4.2]
  rw [h6] at h7
  nlinarith

/-- **With two agents the first condition of Proposition 9.1 cannot hold** (Börgers, p. 159) if the
signals have bounded densities and there are at least two alternatives: whatever the weights are,
for one of the agents there are a type and two alternatives for which a partial derivative is zero,
or some interim probability is not differentiable. -/
theorem claim_9_3_condition_two_agents [DecidableEq A] [Nontrivial A] {μ : I → Measure (A → ℝ)}
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {M : ℝ} (hM : ∀ i, ∀ s : Set (A → ℝ), (μ i).real s ≤ M * volume.real s)
    (hI : Fintype.card I = 2) (α : I → A → I → ℝ) : ¬ InterdependentCondition μ α := by
  intro h
  obtain ⟨q, hq, hf, -⟩ := exists_interdependentFirstBest α
  have hne := interdependentWeight_ne_zero hμ h hq hf
  obtain ⟨i, j, hij, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hI)
  have hI1 : ∀ m, m = i ∨ m = j := fun m => by
    have := Finset.mem_univ m
    rw [huniv] at this
    simpa using this
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  rcases le_total (max 0 (interdependentWeight α j b) - min 0 (interdependentWeight α j a))
    (max 0 (interdependentWeight α i a) - min 0 (interdependentWeight α i b)) with hg | hg
  · obtain ⟨x, hx, hL⟩ := interdependent_corner hμ hq hf hij.symm hI1 (hM j) hab
      (hne j a) (hne j b) hg
    exact (h q hq hf i b).2 a x hx (hL _ ((h q hq hf i b).1 x hx).hasFDerivWithinAt)
  · obtain ⟨x, hx, hL⟩ := interdependent_corner hμ hq hf hij (fun m => (hI1 m).symm) (hM i)
      hab.symm (hne i b) (hne i a) hg
    exact (h q hq hf j a).2 b x hx (hL _ ((h q hq hf j a).1 x hx).hasFDerivWithinAt)

end Borgers.VotingInterdependence
