/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiStochasticRisk.TieBreakers

/-!
# Improper random expected utility

Strzalecki, *Stochastic Choice Theory*, Section 4.4 (pp. 55-56): random expected utilities that
give positive probability to ties.

* Footnote 7: with uniform tie-breaking, Linearity holds, and Extremeness holds iff there are no
  ties (`claim_4_4_uniform_linearity`, `claim_4_4_uniform_extremeness_iff`).
* `claim_4_4_countably_additive_tie`: countably additive random expected utilities with a
  countably additive tie-breaker are a special case of Theorem 4.19 (ii).
* `claim_4_4_separating_menu`: the separating menus of Ahn and Sarver. The book speaks of the
  utilities in the support of `μ`; they have to be nonconstant and no two of them may represent the
  same preference, as is the case for normalized utilities.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory RandomUtility

universe u

variable {Z : Type u} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Lottery Z → ℝ}
  {ρ : SCF (Lottery Z)}

/-! ### Uniform tie-breaking -/

/-- **Uniform tie-breaking satisfies Linearity** (Strzalecki, p. 55, footnote 7). -/
theorem claim_4_4_uniform_linearity (h : UniformTieRep P U ρ) (hU : ∀ᵐ ω ∂P, IsEUFunction (U ω)) :
    Linearity ρ := by
  classical
  intro a h0 h1 A p hp r
  have hr := Finset.mem_singleton_self r
  rw [h.prob_eq A p hp, h.prob_eq _ _ (mix_mem_mixMenus a hp hr)]
  refine integral_congr_ae ?_
  filter_upwards [hU] with ω hω
  obtain ⟨u, hu⟩ := hω
  have h2 : maximizers (U ω) (mixMenus a A {r}) =
      (maximizers (U ω) A).image fun q => mix a q r := by
    rw [hu, maximizers_mixMenus h0 h1, maximizers_singleton]
    ext q
    simp [mem_mixMenus]
  have h3 : ((maximizers (U ω) A).image fun q => mix a q r).card = (maximizers (U ω) A).card :=
    Finset.card_image_of_injective _ fun q q' h => mix_left_injective h0 h
  have h4 : mix a p r ∈ (maximizers (U ω) A).image (fun q => mix a q r) ↔
      p ∈ maximizers (U ω) A := by
    constructor
    · intro h
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h
      rwa [← mix_left_injective h0 e]
    · exact fun h => Finset.mem_image_of_mem _ h
  simp only [uniformChoice, h2, h3, h4]

/-- The midpoint of two different lotteries is not an extreme point of the menu of the three. -/
theorem midpoint_not_extreme [DecidableEq (Lottery Z)] {p q : Lottery Z} (hpq : p ≠ q) :
    ¬ IsExtremeIn {p, q, mix CE.StochasticChoice.half p q} (mix CE.StochasticChoice.half p q) := by
  have hc : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
  have hp : p ≠ mix CE.StochasticChoice.half p q := fun e => hpq (by
    refine lottery_ext fun z => ?_
    have := congrArg (fun r : Lottery Z => r.weights z) e
    simp only [mix_weights, hc] at this
    linarith)
  have hq : q ≠ mix CE.StochasticChoice.half p q := fun e => hpq (by
    refine lottery_ext fun z => ?_
    have := congrArg (fun r : Lottery Z => r.weights z) e
    simp only [mix_weights, hc] at this
    linarith)
  intro h
  refine h.2 ?_
  have e : (mix CE.StochasticChoice.half p q).weights =
      (1 / 2 : ℝ) • p.weights + (1 / 2 : ℝ) • q.weights := by
    ext z
    rw [mix_weights, hc, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [e]
  have hmem : ∀ s : Lottery Z, s ∈ ({p, q, mix CE.StochasticChoice.half p q} : Finset (Lottery Z)) →
      s ≠ mix CE.StochasticChoice.half p q → s.weights ∈ (fun q : Lottery Z => q.weights) ''
        {r : Lottery Z | r ∈ ({p, q, mix CE.StochasticChoice.half p q} : Finset (Lottery Z)) ∧
          r ≠ mix CE.StochasticChoice.half p q} := fun s h1 h2 => ⟨s, ⟨h1, h2⟩, rfl⟩
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (hmem p (by simp) hp))
    (subset_convexHull ℝ _ (hmem q (by simp) hq)) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform tie-breaking violates Extremeness if there are ties** (Strzalecki, p. 55, footnote 7,
"why?"): if the random expected utility is indifferent between two different lotteries with positive
probability, then their midpoint is chosen with positive probability from the menu of the three.
Hence Extremeness holds iff the random expected utility is proper. -/
theorem claim_4_4_uniform_extremeness_iff (h : UniformTieRep P U ρ)
    (hU : ∀ᵐ ω ∂P, IsEUFunction (U ω)) : Extremeness ρ ↔ IsProper P U := by
  classical
  have := h.isProb
  constructor
  · intro he
    refine isProper_iff.2 fun p q hpq => ?_
    let r := mix CE.StochasticChoice.half p q
    let A : Finset (Lottery Z) := {p, q, r}
    have hr : r ∈ A := by simp [A]
    have h1 := (extremeness_iff ρ).1 he A r hr (midpoint_not_extreme hpq)
    rw [h.prob_eq A r hr, integral_eq_zero_iff_of_nonneg (fun ω => uniformChoice_nonneg _ _ _)
      (integrable_uniformChoice h.measurable A r)] at h1
    filter_upwards [h1, hU] with ω hω hu heq
    obtain ⟨u, hu⟩ := hu
    have h2 : r ∈ maximizers (U ω) A := by
      refine mem_maximizers.2 ⟨hr, fun s hs => ?_⟩
      have h3 : U ω r = U ω p := by
        have hc : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
        rw [hu] at heq ⊢
        rw [EU_mix, ← heq, hc]
        ring
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact h3.ge
      · rw [h3, heq]
      · exact le_rfl
    have h4 : uniformChoice (U ω) A r = 0 := hω
    rw [uniformChoice, ite_eq_left h2, inv_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at h4
    rw [h4] at h2
    exact absurd h2 (Finset.notMem_empty _)
  · intro hp
    have hru := ruRep_scfOfProper P U h.measurable hp
    have e : ρ = scfOfProper P U h.measurable hp := SCF.ext_of_mem fun A p hpA => by
      rw [h.prob_eq A p hpA, hru.uniformTieRep.prob_eq A p hpA]
    rw [e]
    exact (REURep.mk hru hU).extremeness

/-- An improper random expected utility exists as soon as there are two prizes: total indifference.
With uniform tie-breaking it satisfies Linearity and violates Extremeness. -/
theorem claim_4_4_uniform_instance [Nontrivial Z] :
    ∃ (ρ : SCF (Lottery Z)) (U : Unit → Lottery Z → ℝ), UniformTieRep (Measure.dirac ()) U ρ ∧
      (∀ ω, IsEUFunction (U ω)) ∧ Linearity ρ ∧ ¬ Extremeness ρ := by
  have hm : Measurable fun (_ : Unit) => EU (fun _ : Z => (0 : ℝ)) := measurable_const
  obtain ⟨ρ, h⟩ := claim_1_6_uniform_well_defined (Measure.dirac ()) hm
  have hU : ∀ᵐ ω ∂(Measure.dirac ()), IsEUFunction ((fun (_ : Unit) =>
      EU (fun _ : Z => (0 : ℝ))) ω) := Filter.Eventually.of_forall fun _ => ⟨_, rfl⟩
  refine ⟨ρ, _, h, fun _ => ⟨_, rfl⟩, claim_4_4_uniform_linearity h hU, fun he => ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  have h1 := isProper_iff.1 ((claim_4_4_uniform_extremeness_iff h hU).1 he) _ _
    (pointMass_injective.ne hxy)
  rw [ae_dirac_eq] at h1
  exact h1 (by simp only [EU_const])

/-! ### Countably additive tie-breakers -/

/-- **Countably additive tie-breakers** (Strzalecki, p. 55): a random expected utility with a
tie-breaker in the sense of Section 1.6, where both are countably additive, is a special case of a
finitely additive random expected utility with a tie-breaker. -/
theorem claim_4_4_countably_additive_tie {Ψ : Type*} [MeasurableSpace Ψ]
    {Q : Measure Ψ} {W : Ψ → Lottery Z → ℝ} (h : TieBreakerRep P Q U W ρ)
    (hU : ∀ᵐ ω ∂P, IsEUFunction (U ω)) (hW : ∀ᵐ ψ ∂Q, IsEUFunction (W ψ)) :
    ∃ m t, FinAddTieBreakerRep m t ρ := by
  classical
  have := h.isProb
  have := h.isProb_tie
  let v : Ω → Z → ℝ := fun ω z => U ω (pointMass z)
  let w : Ψ → Z → ℝ := fun ψ z => W ψ (pointMass z)
  have hv : Measurable v := measurable_pi_iff.2 fun z => measurable_pi_iff.1 h.measurable _
  have hw : Measurable w := measurable_pi_iff.2 fun z => measurable_pi_iff.1 h.measurable_tie _
  have aux : ∀ V : Lottery Z → ℝ, IsEUFunction V → V = EU fun z => V (pointMass z) := by
    rintro _ ⟨u, rfl⟩
    congr 1
    funext z
    exact (EU_pointMass u z).symm
  refine ⟨(P.map v).real, (Q.map w).real, isFinAddProb_of_measure _, isFinAddProb_of_measure _,
    fun p q hpq => ?_, fun A p hp => ?_⟩
  · rw [map_measureReal_apply hw (measurableSet_of_mem_algebra (tieSet_mem p q)), measureReal_def,
      ENNReal.toReal_eq_zero_iff]
    refine Or.inl (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [isProper_iff.1 h.proper p q hpq, hW] with ψ h1 h2 h3
    refine h1 ?_
    rw [aux _ h2]
    exact h3
  · rw [h.prob_eq A p hp, real_tieEvent h.measurable h.measurable_tie]
    have h1 : ∀ᵐ ω ∂P, Q.real {ψ | (ω, ψ) ∈ tieEvent U W A p} =
        ∑ B ∈ A.powerset with p ∈ B, ({ω | maximizers (EU (v ω)) A = B} : Set Ω).indicator
          (fun _ => (Q.map w).real (bernoulliEvent B p)) ω := by
      filter_upwards [hU] with ω hω
      have e : maximizers (U ω) A = maximizers (EU (v ω)) A := by rw [aux _ hω]
      have h2 : ∀ B, ({ω | maximizers (EU (v ω)) A = B} : Set Ω).indicator
          (fun _ => (Q.map w).real (bernoulliEvent B p)) ω =
            if maximizers (EU (v ω)) A = B then (Q.map w).real (bernoulliEvent B p) else 0 :=
        fun B => Set.indicator_apply _ _ _
      simp only [h2]
      rw [Finset.sum_ite_eq]
      split_ifs with h3
      · have hpM := (Finset.mem_filter.1 h3).2
        rw [map_measureReal_apply hw (measurableSet_bernoulliEvent _ p)]
        refine measureReal_congr ?_
        filter_upwards [hW] with ψ hψ
        refine propext ?_
        change (p ∈ maximizers (U ω) A ∧ ∀ q ∈ maximizers (U ω) A, W ψ q ≤ W ψ p) ↔
          ∀ q ∈ maximizers (EU (v ω)) A, EU (w ψ) q ≤ EU (w ψ) p
        rw [e, aux _ hψ]
        exact ⟨fun h => h.2, fun h => ⟨hpM, h⟩⟩
      · have hpM : p ∉ maximizers (EU (v ω)) A := fun h' => h3 (Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 fun q hq => (mem_maximizers.1 hq).1, h'⟩)
        have h4 : {ψ | (ω, ψ) ∈ tieEvent U W A p} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ψ hψ => hpM (e ▸ hψ.1)
        rw [h4, measureReal_empty]
    have hS : ∀ B, MeasurableSet {ω | maximizers (EU (v ω)) A = B} := fun B =>
      hv (measurableSet_of_mem_algebra (maximizers_event_mem (Z := Z) (A := A) (B := B)))
    rw [integral_congr_ae h1, integral_finsetSum _ fun B _ =>
      (integrable_const _).indicator (hS B)]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [integral_indicator_const _ (hS B), smul_eq_mul, map_measureReal_apply hv
      (measurableSet_of_mem_algebra maximizers_event_mem)]
    rfl

/-! ### Separating menus -/

/-- **Separating menus** (Strzalecki, p. 56; Ahn and Sarver, 2013): for finitely many nonconstant
Bernoulli utilities `u i`, no two of which represent the same preference, there are lotteries `p i`
such that `p i` is the unique best element of the menu `{p j : j}` for the utility `u i`. -/
theorem claim_4_4_separating_menu [Finite Z] {ι : Type*} [Finite ι] (u : ι → Z → ℝ)
    (h1 : ∀ i, ∃ x y, u i x ≠ u i y)
    (h2 : ∀ i j, i ≠ j → ¬ ∃ k > 0, ∃ c, ∀ z, u i z = k * u j z + c) :
    ∃ p : ι → Lottery Z, ∀ i j, j ≠ i → EU (u i) (p j) < EU (u i) (p i) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  have := Fintype.ofFinite Z
  have hZ : Nonempty Z := ⟨(h1 i₀).choose⟩
  have hn : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- centred utilities and their norms
  let b : ι → ℝ := fun i => (∑ z, u i z) / Fintype.card Z
  let v : ι → Z → ℝ := fun i z => u i z - b i
  have hv : ∀ i, ∑ z, v i z = 0 := fun i => by
    simp only [v, b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hN : ∀ i, 0 < ∑ z, v i z ^ 2 := fun i => by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun z _ => sq_nonneg _) fun e => ?_
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (v i z)).1 e.symm
    obtain ⟨x, y, hxy⟩ := h1 i
    have hx := pow_eq_zero_iff two_ne_zero |>.1 (h3 x (Finset.mem_univ x))
    have hy := pow_eq_zero_iff two_ne_zero |>.1 (h3 y (Finset.mem_univ y))
    exact hxy (by simp only [v] at hx hy; linarith)
  let n : ι → ℝ := fun i => √(∑ z, v i z ^ 2)
  have hn0 : ∀ i, 0 < n i := fun i => Real.sqrt_pos.2 (hN i)
  have hn2 : ∀ i, ∑ z, v i z ^ 2 = n i ^ 2 := fun i => (Real.sq_sqrt (hN i).le).symm
  let w : ι → Z → ℝ := fun i z => (n i)⁻¹ * v i z
  have hw : ∀ i, ∑ z, w i z = 0 := fun i => by
    simp only [w, ← Finset.mul_sum, hv, mul_zero]
  have hw2 : ∀ i, ∑ z, w i z ^ 2 = 1 := fun i => by
    simp only [w, mul_pow, ← Finset.mul_sum, hn2]
    rw [← mul_pow, inv_mul_cancel₀ (hn0 i).ne', one_pow]
  obtain ⟨p, q, t, ht, hp⟩ := exists_directions hw
  refine ⟨p, fun i j hji => ?_⟩
  -- the utility gain over the common lottery
  have hEU : ∀ k, EU (u i) (p k) = EU (u i) q + t * (n i * ∑ z, w i z * w k z) := by
    intro k
    have h3 : ∑ z, u i z * w k z = n i * ∑ z, w i z * w k z := by
      have h4 : ∀ z, u i z * w k z = n i * (w i z * w k z) + b i * w k z := fun z => by
        have h5 : n i * w i z = u i z - b i := by
          simp only [w]
          rw [← mul_assoc, mul_inv_cancel₀ (hn0 i).ne', one_mul]
        linear_combination -(w k z) * h5
      rw [Finset.sum_congr rfl fun z _ => h4 z, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hw, mul_zero, add_zero]
    rw [← h3, EU_eq_fintype, EU_eq_fintype, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := hp k z
    have h5 : (p k).weights z = q.weights z + t * w k z := by linarith
    rw [h5]
    ring
  have hself : ∑ z, w i z * w i z = 1 := by
    rw [← hw2 i]
    exact Finset.sum_congr rfl fun z _ => (sq _).symm
  -- the scalar product of two different unit vectors is less than one
  have hlt : ∑ z, w i z * w j z < 1 := by
    have h3 : ∑ z, (w i z - w j z) ^ 2 = 2 - 2 * ∑ z, w i z * w j z := by
      have h4 : ∀ z, (w i z - w j z) ^ 2 = w i z ^ 2 + w j z ^ 2 - 2 * (w i z * w j z) :=
        fun z => by ring
      rw [Finset.sum_congr rfl fun z _ => h4 z, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hw2, hw2, ← Finset.mul_sum]
      norm_num
    have h4 : 0 ≤ ∑ z, (w i z - w j z) ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
    refine lt_of_le_of_ne (by linarith) fun e => h2 i j hji.symm ?_
    rw [e] at h3
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (w i z - w j z)).1
      (h3.trans (by norm_num))
    refine ⟨n i * (n j)⁻¹, mul_pos (hn0 i) (inv_pos.2 (hn0 j)), b i - n i * (n j)⁻¹ * b j,
      fun z => ?_⟩
    have h6 : w i z = w j z := by
      have := pow_eq_zero_iff two_ne_zero |>.1 (h5 z (Finset.mem_univ z))
      linarith
    have h7 : v i z = n i * w i z := by
      simp only [w]
      rw [← mul_assoc, mul_inv_cancel₀ (hn0 i).ne', one_mul]
    have h8 : u i z = v i z + b i := by simp [v]
    rw [h8, h7, h6]
    simp only [w, v]
    ring
  rw [hEU, hEU, hself]
  have h3 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt (hn0 i)) ht
  linarith

open Classical in
/-- **A separating menu reveals the probability of each utility** (Strzalecki, p. 56): if the
utility `u i` has probability `c i`, then `ρ(p i, {p j : j}) = c i`, whatever the tie-breaker is. -/
theorem claim_4_4_separating_probability [Finite Z] {ι : Type*} [Fintype ι]
    {u : ι → Z → ℝ} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    {t : Set (Z → ℝ) → ℝ} (h : FinAddTieBreakerRep
      (Measure.sum fun i => ENNReal.ofReal (c i) • Measure.dirac (u i)).real t ρ)
    {p : ι → Lottery Z} (hp : ∀ i j, j ≠ i → EU (u i) (p j) < EU (u i) (p i)) (i : ι) :
    ρ.P (Finset.univ.image p) (p i) = c i := by
  let A : Finset (Lottery Z) := Finset.univ.image p
  have hA : ∀ j, p j ∈ A := fun j => Finset.mem_image_of_mem p (Finset.mem_univ j)
  have hinj : Function.Injective p := fun j k e => by
    by_contra hjk
    have := hp j k (Ne.symm hjk)
    rw [e] at this
    exact lt_irrefl _ this
  have hmax : ∀ j, maximizers (EU (u j)) A = {p j} := fun j => by
    ext q
    rw [mem_maximizers, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hq'⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
      by_contra hne
      exact absurd (hq' _ (hA j)) (not_le.2 (hp j k fun e => hne (by rw [e])))
    · rintro rfl
      refine ⟨hA j, fun q hq => ?_⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
      by_cases hk : k = j
      · rw [hk]
      · exact (hp j k hk).le
  have hm : ∀ B, (Measure.sum fun i => ENNReal.ofReal (c i) • Measure.dirac (u i)).real
      {v | maximizers (EU v) A = B} = ∑ j, if {p j} = B then c j else 0 := by
    intro B
    have hS := measurableSet_of_mem_algebra (maximizers_event_mem (Z := Z) (A := A) (B := B))
    rw [measureReal_def, Measure.sum_apply _ hS, tsum_fintype]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ hS, Set.indicator_apply,
      Set.mem_ofPred_eq, hmax, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [ENNReal.toReal_sum fun j _ => by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact ENNReal.toReal_ofReal (hc j)
    · rfl
  have ht : t (bernoulliEvent {p i} (p i)) = 1 := by
    have e : bernoulliEvent {p i} (p i) = Set.univ := Set.eq_univ_of_forall fun v q hq => by
      rw [Finset.mem_singleton.1 hq]
    rw [e, h.tie_prob.univ]
  rw [h.prob_eq A _ (hA i), Finset.sum_eq_single_of_mem {p i} (by simp [hA]) fun B hB hne => ?_, hm,
    ht, mul_one, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_]
  · simp
  · rw [ite_eq_right]
    exact fun e => hj (hinj (Finset.singleton_injective e))
  · rw [hm, Finset.sum_eq_zero fun j _ => ?_, zero_mul]
    rw [ite_eq_right]
    rintro rfl
    have h3 := Finset.mem_singleton.1 (Finset.mem_filter.1 hB).2
    exact hne (by rw [h3])

end Strzalecki.StochasticRisk
