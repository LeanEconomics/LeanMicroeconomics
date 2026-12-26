/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEquilibriumExistence.CutoffEquilibria
import KrishnaEquilibriumExistence.DiscreteBids
import KrishnaExtensions.AsymmetricRegularity
import KrishnaExtensions.RiskAversion

/-!
# Equilibrium with discrete bids

Krishna, *Auction Theory*, Appendix G, pp. 300-303. If all bids must lie in the finite set `B^T`,
the first-price auction with asymmetric independent private values has an equilibrium in
nondecreasing strategies.

* `claim_G_g`, `claim_G_h`: the best-response correspondence of a bidder, in terms of cutoffs, has
  convex values and a closed graph.
* `proposition_G_1`: Proposition G.1. In the general form `claim_G_o` the values have any laws
  without atoms, and the bidders maximize the expectation of a common concave utility of their
  profit.
* `IsValueLaw ν w`: a law without atoms on `(0, w]` under which arbitrarily low values are possible.
* `discreteEq_winChance_zero_pos`: in *every* equilibrium with discrete bids, the bid `0` wins with
  positive probability. So the condition of the corrected Lemma G.1 holds in equilibrium, and every
  equilibrium is nondecreasing (`proposition_G_1_nondecreasing`), with bids below the values
  (`discreteEq_bounds`).
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.Extensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Laws of the values -/

/-- A law of values on `(0, w]` without atoms, under which values below any `ε > 0` have positive
probability. No density is needed. -/
structure IsValueLaw (ν : Measure ℝ) (w : ℝ) : Prop where
  atomless : ∀ x, ν {x} = 0
  mem : ∀ᵐ x ∂ν, x ∈ Set.Ioc 0 w
  low : ∀ ε, 0 < ε → ν (Set.Ioo 0 ε) ≠ 0

/-- The distributions of Appendix A with a finite highest value have such laws. -/
theorem isValueLaw_law {D : ValueDist} {w : ℝ} (hw : D.ω = (w : EReal)) : IsValueLaw D.law w := by
  have := D.isProbabilityMeasure_law
  have hatom := D.noAtoms_law
  have hw0 : 0 < w := by have := D.ω_pos; rw [hw] at this; exact_mod_cast this
  refine ⟨fun x => measure_singleton x, ?_, fun ε hε h0 => ?_⟩
  · filter_upwards [D.ae_mem_openSupport] with x hx
    rw [hw, openSupport_coe] at hx
    exact ⟨hx.1, hx.2.le⟩
  · obtain ⟨x, hx, hx'⟩ := exists_mem_Ioo_of_ae hw (measure_eq_zero_iff_ae_notMem.1 h0) le_rfl
      (lt_min hε hw0) (min_le_right _ _)
    exact hx' ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩

/-- An event of positive probability contains a value with any property that holds almost surely. -/
theorem exists_mem_of_ae {ν : Measure ℝ} {p : ℝ → Prop} (h : ∀ᵐ x ∂ν, p x) {s : Set ℝ}
    (hs : ν s ≠ 0) : ∃ x ∈ s, p x := by
  by_contra! hn
  exact hs (measure_mono_null (fun x hx => hn x hx) (ae_iff.1 h))

/-! ### The best-response correspondence -/

variable {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {β : ι → ℝ → ℝ}

/-- The expected utility of bidder `i` with value `x` from the bid `b^t` if the others use the step
functions with cutoffs `α_j`. For risk-neutral bidders `u(z) = z`. -/
noncomputable def cutoffPayoff (μ : ι → Measure ℝ) (u : ℝ → ℝ) (ω : ℝ) (T : ℕ)
    (α : ι → Fin T → ℝ) (i : ι) (t : ℕ) (x : ℝ) : ℝ :=
  winChance 0 μ (fun j => stepBid ω T (α j)) i (bidLevel ω T t) * u (x - bidLevel ω T t)

theorem aemeasurable_stepBid {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) (α : Fin T → ℝ) (ν : Measure ℝ) :
    AEMeasurable (stepBid ω T α) ν := (stepBid_mono hω T α).measurable.aemeasurable

/-- **p. 302** (Krishna): `H_i^n → H_i` at every bid. The chances of winning are continuous
functions of the cutoffs of the others if the values have no atoms. -/
theorem tendsto_winChance_stepBid (hatom : ∀ j x, μ j {x} = 0) {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ)
    (α : ι → Fin T → ℝ) (i : ι) (b : ℝ) :
    Tendsto (fun α' : ι → Fin T → ℝ => winChance 0 μ (fun j => stepBid ω T (α' j)) i b) (𝓝 α)
      (𝓝 (winChance 0 μ (fun j => stepBid ω T (α j)) i b)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun α' =>
      (integrable_winProb (fun j => aemeasurable_stepBid hω T (α' j) _) i b).1)
    (Eventually.of_forall fun α' => Eventually.of_forall fun y => ?_) (integrable_const _) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
    exact winProb_le_one _ _ _
  · have h1 : ∀ᵐ y ∂(Measure.pi μ), ∀ j, y j ∉ Set.range (α j) := by
      refine ae_all_iff.2 fun j => ?_
      have : ∀ᵐ x ∂(μ j), ∀ t, x ≠ α j t :=
        ae_all_iff.2 fun t => measure_eq_zero_iff_ae_notMem.1 (hatom j (α j t))
      have h2 : ∀ᵐ x ∂(μ j), x ∉ Set.range (α j) := this.mono fun x hx ⟨t, ht⟩ => hx t ht.symm
      exact ae_pi_of_ae h2
    filter_upwards [h1] with y hy
    refine tendsto_nhds_of_eventually_eq ?_
    have h2 : ∀ᶠ α' : ι → Fin T → ℝ in 𝓝 α, ∀ j, bidIndex (α' j) (y j) = bidIndex (α j) (y j) :=
      eventually_all.2 fun j => ((continuous_apply j).tendsto α).eventually
        (eventually_bidIndex_eq (α j) (hy j))
    filter_upwards [h2] with α' hα'
    simp only [stepBid, hα']

/-- The increments of a concave function decrease. -/
theorem concave_increment {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {s t h : ℝ} (hst : s ≤ t)
    (hh : 0 ≤ h) : u (t + h) - u t ≤ u (s + h) - u s := by
  rcases hh.eq_or_lt with rfl | hh
  · simp
  have hd : 0 < t + h - s := by linarith
  have ha : 0 ≤ h / (t + h - s) := by positivity
  have hb : 0 ≤ (t - s) / (t + h - s) := div_nonneg (sub_nonneg.2 hst) hd.le
  have hab : (t - s) / (t + h - s) + h / (t + h - s) = 1 := by field_simp; ring
  have h1 := hu.2 (Set.mem_univ s) (Set.mem_univ (t + h)) hb ha hab
  have h2 := hu.2 (Set.mem_univ s) (Set.mem_univ (t + h)) ha hb (by rw [add_comm]; exact hab)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (t - s) / (t + h - s) * s + h / (t + h - s) * (t + h) = s + h := by field_simp; ring
  have e2 : h / (t + h - s) * s + (t - s) / (t + h - s) * (t + h) = t := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 : ((t - s) / (t + h - s) + h / (t + h - s)) * (u s + u (t + h)) = u s + u (t + h) := by
    rw [hab, one_mul]
  linarith

theorem continuous_of_concave {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) : Continuous u :=
  continuousOn_univ.1 (hu.continuousOn isOpen_univ)

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem continuous_cutoffPayoff {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) (ω : ℝ) (T : ℕ)
    (α : ι → Fin T → ℝ) (i : ι) (t : ℕ) : Continuous (cutoffPayoff μ u ω T α i t) :=
  continuous_const.mul ((continuous_of_concave hu).comp (continuous_id.sub continuous_const))

/-- The gain from a higher bid does not decrease with the value. This is the monotonicity behind
Lemma G.1. It holds without any condition on the chances of winning, and it holds for every concave
utility function. -/
theorem cutoffPayoff_differences {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) (hm : Monotone u)
    {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) (α : ι → Fin T → ℝ) (i : ι) (t : ℕ) :
    Monotone fun x => cutoffPayoff μ u ω T α i (t + 1) x - cutoffPayoff μ u ω T α i t x := by
  intro x y hxy
  have hβ : ∀ j, AEMeasurable (stepBid ω T (α j)) (μ j) := fun j => aemeasurable_stepBid hω T _ _
  set H := winChance 0 μ (fun j => stepBid ω T (α j)) i with hH
  have h1 : bidLevel ω T t ≤ bidLevel ω T (t + 1) := bidLevel_mono hω T (Nat.le_succ t)
  have h2 : H (bidLevel ω T t) ≤ H (bidLevel ω T (t + 1)) := claim_G_b hβ i h1
  have h3 := concave_increment hu (s := x - bidLevel ω T (t + 1)) (t := x - bidLevel ω T t)
    (h := y - x) (by linarith) (by linarith)
  have h4 : u (x - bidLevel ω T t) ≤ u (y - bidLevel ω T t) := hm (by linarith)
  have h5 := winChance_nonneg (μ := μ) (β := fun j => stepBid ω T (α j)) i (bidLevel ω T t)
  rw [show x - bidLevel ω T t + (y - x) = y - bidLevel ω T t by ring,
    show x - bidLevel ω T (t + 1) + (y - x) = y - bidLevel ω T (t + 1) by ring] at h3
  simp only [cutoffPayoff, ← hH]
  have h6 : H (bidLevel ω T t) * (u (y - bidLevel ω T t) - u (x - bidLevel ω T t)) ≤
      H (bidLevel ω T (t + 1)) * (u (y - bidLevel ω T (t + 1)) - u (x - bidLevel ω T (t + 1))) :=
    mul_le_mul h2 h3 (by linarith) (h5.trans h2)
  linarith

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **p. 302** (Krishna): if a bid is a best response at two values, it is one at all values in
between. -/
theorem claim_G_f (i : ι) (B : Set ℝ) (b : ℝ) : Convex ℝ {x | b ∈ bestBids μ β i B x} := by
  intro x hx y hy p q hp hq hpq
  refine ⟨hx.1, fun c hc => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hx.2 c hc) hp
  have h2 := mul_le_mul_of_nonneg_left (hy.2 c hc) hq
  obtain rfl : p = 1 - q := by linarith
  simp only [smul_eq_mul]
  linarith

/-- **p. 302** (Krishna): the set `Γ_i(α_{-i})` of the best responses of bidder `i`, as vectors of
cutoffs, is convex. No condition on the chances of winning is needed. -/
theorem claim_G_g {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) {w : ℝ} (hw : 0 ≤ w) (α : ι → Fin T → ℝ) (i : ι) :
    Convex ℝ {a | IsCutoffReply T w (cutoffPayoff μ (fun z => z) ω T α i) a} :=
  convex_isCutoffReply (continuous_cutoffPayoff (concaveOn_id convex_univ) ω T α i) hw
    fun t _ => (cutoffPayoff_differences (concaveOn_id convex_univ) monotone_id hω T α i
      t).monotoneOn _

/-- **p. 302** (Krishna): the best-response correspondence `Γ_i` has a closed graph: if
`(α_i^n, α_{-i}^n) → (α_i, α_{-i})` and `α_i^n ∈ Γ_i(α_{-i}^n)` for all `n`, then
`α_i ∈ Γ_i(α_{-i})`. -/
theorem claim_G_h (hatom : ∀ j x, μ j {x} = 0) {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) {w : ℝ} (i : ι)
    {α : ι → Fin T → ℝ} {αn : ℕ → ι → Fin T → ℝ} (hlim : Tendsto αn atTop (𝓝 α))
    (h : ∀ n, IsCutoffReply T w (cutoffPayoff μ (fun z => z) ω T (αn n) i) (αn n i)) :
    IsCutoffReply T w (cutoffPayoff μ (fun z => z) ω T α i) (α i) :=
  IsCutoffReply.of_tendsto (continuous_cutoffPayoff (concaveOn_id convex_univ) ω T α i)
    (fun _ _ _ _ => ((tendsto_winChance_stepBid hatom hω T α i _).comp hlim).mul_const _)
    (((continuous_apply i).tendsto α).comp hlim) (Eventually.of_forall h)

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **`α ↔ β`** (Krishna, p. 302): the vectors in `Γ_i(α_{-i})` are exactly the cutoffs of
strategies that are best responses at every value in `(0, w]`. -/
theorem isCutoffReply_iff_bestBids {ω : ℝ} {T : ℕ} {w : ℝ} (α : ι → Fin T → ℝ) (i : ι)
    (a : Fin T → ℝ) :
    IsCutoffReply T w (cutoffPayoff μ (fun z => z) ω T α i) a ↔ a ∈ cutoffs T w ∧
      ∀ x ∈ Set.Ioc 0 w,
        stepBid ω T a x ∈ bestBids μ (fun j => stepBid ω T (α j)) i (gridBids ω T) x := by
  refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
  constructor
  · intro h
    refine ⟨stepBid_mem ω T a x, ?_⟩
    rintro c ⟨t, ht, rfl⟩
    exact h t ht
  · intro h t ht
    exact h.2 _ ⟨t, ht, rfl⟩

/-! ### Proposition G.1 -/

/-- **Existence of an equilibrium with discrete bids**, for all laws of the values without atoms and
for every concave, nondecreasing utility function `u` of the profit with `u(0) = 0`. This includes
risk-averse bidders, one of the cases mentioned in the **Notes on Appendix G** (Krishna, p. 304).
The utility function is concave on the whole line, so that `u'(0)` is finite. -/
theorem claim_G_o (hatom : ∀ j x, μ j {x} = 0) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) (hm : Monotone u)
    (h0 : u 0 = 0) :
    ∃ β : ι → ℝ → ℝ, (∀ i, Monotone (β i)) ∧ (∀ i x, β i x ∈ gridBids ω T) ∧
      ∀ i, ∀ x ∈ Set.Icc 0 (w i), ∀ b ∈ gridBids ω T,
        (utilityGame (firstPrice ι 0) u (SignalStructure.indep μ)).interim β i x b ≤
          (utilityGame (firstPrice ι 0) u (SignalStructure.indep μ)).interim β i x (β i x) := by
  obtain ⟨α, hα, h⟩ := exists_cutoff_equilibrium_of_differences (T := T) hw
    (U := cutoffPayoff μ u ω T) (fun α i t => continuous_cutoffPayoff hu ω T α i t)
    (fun α _ i t _ x _ => ((tendsto_winChance_stepBid hatom hω T α i _).mono_left
      nhdsWithin_le_nhds).mul_const _)
    fun α _ i t _ => (cutoffPayoff_differences hu hm hω T α i t).monotoneOn _
  refine ⟨fun i => stepBid ω T (α i), fun i => stepBid_mono hω T _, fun i => stepBid_mem ω T _, ?_⟩
  have hβ : ∀ j, AEMeasurable (stepBid ω T (α j)) (μ j) := fun j => aemeasurable_stepBid hω T _ _
  rintro i x hx b ⟨t, ht, rfl⟩
  rw [interim_eq_interimUtility (firstPrice_isMeasurable 0) hm.measurable hβ,
    interim_eq_interimUtility (firstPrice_isMeasurable 0) hm.measurable hβ,
    firstPrice_interimUtility h0, firstPrice_interimUtility h0]
  beta_reduce
  rcases hx.1.eq_or_lt with hx0 | hx0
  · have h1 : stepBid ω T (α i) x = 0 := by
      rw [stepBid, bidIndex_eq_zero (hα i (Set.mem_univ i)) hx0.ge, bidLevel_zero]
    rw [h1, ← hx0, sub_zero, h0, mul_zero, zero_sub]
    refine mul_nonpos_of_nonneg_of_nonpos (winChance_nonneg i _) ?_
    rw [← h0]
    exact hm (neg_nonpos.2 (bidLevel_nonneg hω T t))
  · exact (h i).2 x ⟨hx0, hx.2⟩ t ht

/-- **Proposition G.1**, for laws of the values without atoms: if all bids must lie in `B^T`, the
first-price auction has an equilibrium in nondecreasing strategies. -/
theorem proposition_G_1_general (hatom : ∀ j x, μ j {x} = 0) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) :
    ∃ β : ι → ℝ → ℝ, (∀ i, Monotone (β i)) ∧ (∀ i x, β i x ∈ gridBids ω T) ∧
      IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω T) β := by
  obtain ⟨β, h1, h2, h3⟩ := claim_G_o hatom hw hω T (concaveOn_id convex_univ)
    monotone_id rfl
  exact ⟨β, h1, h2, fun i x hx => ⟨h2 i x, h3 i x hx⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The highest values are positive. -/
theorem highestValue_pos {D : ι → ValueDist} {w : ι → ℝ} (hw : ∀ i, (D i).ω = (w i : EReal))
    (i : ι) : 0 < w i := by
  have := (D i).ω_pos
  rw [hw] at this
  exact_mod_cast this

/-- **Proposition G.1** (Krishna, p. 303). There are `N` bidders whose independent values have the
distributions `F_i` with densities on `[0, ω_i]`, and `ω = max_i ω_i`. If all bids must lie in the
set `B^T`, there is an equilibrium of the first-price auction in which all bidders follow
nondecreasing strategies. -/
theorem proposition_G_1 [Nonempty ι] {D : ι → ValueDist} {w : ι → ℝ}
    (hw : ∀ i, (D i).ω = (w i : EReal)) (T : ℕ) :
    ∃ β : ι → ℝ → ℝ, (∀ i, Monotone (β i)) ∧
      @IsDiscreteEq ι _ _ (firstPrice ι 0) (fun i => (D i).law)
        (fun i => (D i).isProbabilityMeasure_law) (fun i => closedSupport (D i).ω)
        (gridBids (Finset.univ.sup' Finset.univ_nonempty w) T) β := by
  have hp : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  have hω : 0 ≤ Finset.univ.sup' Finset.univ_nonempty w :=
    (highestValue_pos hw (Classical.arbitrary ι)).le.trans
      (Finset.le_sup' w (Finset.mem_univ (Classical.arbitrary ι)))
  obtain ⟨β, h1, -, h3⟩ := proposition_G_1_general (μ := fun i => (D i).law)
    (fun j => (isValueLaw_law (hw j)).atomless) (fun i => (highestValue_pos hw i).le) hω T
  refine ⟨β, h1, ?_⟩
  simpa only [hw, closedSupport_coe] using h3

/-! ### Every equilibrium with discrete bids is nondecreasing -/

/-- A bid wins with positive probability if every other bidder bids no more with positive
probability. -/
theorem winChance_pos (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, j ≠ i → μ j {x | β j x ≤ b} ≠ 0) : 0 < winChance 0 μ β i b := by
  refine lt_of_le_of_ne (winChance_nonneg i b) fun he => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => winProb_nonneg _ _ _)
    (integrable_winProb hβ i b)).1 he.symm
  have h2 : Measure.pi μ (Set.univ.pi fun j => if j = i then Set.univ else {x | β j x ≤ b}) ≠
      0 := by
    rw [Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    by_cases hj : j = i
    · simp [hj]
    · simpa [hj] using h j hj
  refine h2 (measure_mono_null (fun y hy => ?_) (ae_iff.1 h1))
  have h3 : i ∈ winners 0 (Function.update (fun j => β j (y j)) i b) := by
    refine mem_winners.2 ⟨by rwa [Function.update_self], fun j => ?_⟩
    rw [Function.update_self]
    by_cases hj : j = i
    · rw [hj, Function.update_self]
    · rw [Function.update_of_ne hj]
      have := hy j (Set.mem_univ j)
      simpa [hj] using this
  exact (winProb_pos_iff.2 h3).ne'

variable {w : ι → ℝ} {ω : ℝ} {T : ℕ}

/-- **The lowest bid wins with positive probability in every equilibrium** with discrete bids. If
all bids of some bidder were at least `m > 0`, take the bidder with the highest such `m`. When his
value is below `m` he bids more than his value and wins with positive probability. -/
theorem discreteEq_winChance_zero_pos (hμ : ∀ i, IsValueLaw (μ i) (w i)) (hω : 0 ≤ ω)
    (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (h : IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω T) β) (i : ι) :
    0 < winChance 0 μ β i 0 := by
  have hbest := (isDiscreteEq_iff hβ).1 h
  have hgrid : ∀ j, ∀ᵐ x ∂(μ j), β j x ∈ gridBids ω T := fun j =>
    (hμ j).mem.mono fun x hx => (hbest j x ⟨hx.1.le, hx.2⟩).1
  have hlow : ∀ j, ∃ m, μ j {x | β j x ≤ m} ≠ 0 ∧ ∀ᵐ x ∂(μ j), m ≤ β j x := by
    intro j
    classical
    have hex : ∃ t, μ j {x | β j x ≤ bidLevel ω T t} ≠ 0 := by
      refine ⟨T, fun h0 => ?_⟩
      obtain ⟨x, hx1, t, ht, hx2⟩ := ((measure_eq_zero_iff_ae_notMem.1 h0).and (hgrid j)).exists
      exact hx1 (hx2.trans_le (bidLevel_mono hω T ht))
    refine ⟨_, Nat.find_spec hex, ?_⟩
    have h1 : ∀ᵐ x ∂(μ j), ∀ s, s < Nat.find hex → ¬ β j x ≤ bidLevel ω T s := by
      rw [ae_all_iff]
      intro s
      by_cases hs : s < Nat.find hex
      · have := not_not.1 (Nat.find_min hex hs)
        exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x h2 => absurd h2 hs
    filter_upwards [h1, hgrid j] with x hx ⟨t, _, ht⟩
    rw [ht] at hx ⊢
    exact bidLevel_mono hω T (not_lt.1 fun h2 => hx t h2 le_rfl)
  choose m hm1 hm2 using hlow
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_max m
  have hk0 : m k ≤ 0 := by
    by_contra! hpos
    obtain ⟨x, hx, hxw, hxm⟩ := exists_mem_of_ae ((hμ k).mem.and (hm2 k)) ((hμ k).low _ hpos)
    have h1 : 0 < winChance 0 μ β k (β k x) := by
      refine winChance_pos hβ (hpos.le.trans hxm) fun j _ h0 => hm1 j ?_
      exact measure_mono_null (fun y (hy : β j y ≤ m j) => hy.trans ((hk j).trans hxm)) h0
    have h2 := (hbest k x ⟨hxw.1.le, hxw.2⟩).2 0 (zero_mem_gridBids ω T)
    have h3 := winChance_nonneg (μ := μ) (β := β) k 0
    have h4 : x < β k x := hx.2.trans_le hxm
    have h5 := hx.1
    nlinarith [mul_nonneg h3 h5.le, mul_pos h1 (sub_pos.2 h4)]
  refine winChance_pos hβ le_rfl fun j _ h0 => hm1 j ?_
  exact measure_mono_null (fun y (hy : β j y ≤ m j) => hy.trans ((hk j).trans hk0)) h0

/-- **Every equilibrium with discrete bids is nondecreasing.** The condition of the corrected
Lemma G.1 holds automatically in equilibrium. -/
theorem proposition_G_1_nondecreasing (hμ : ∀ i, IsValueLaw (μ i) (w i)) (hω : 0 ≤ ω)
    (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (h : IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω T) β) (i : ι) :
    MonotoneOn (β i) (Set.Icc 0 (w i)) :=
  claim_G_e hβ hω (discreteEq_winChance_zero_pos hμ hω hβ h i) (fun _ hx => hx.1)
    ((isDiscreteEq_iff hβ).1 h i)

/-- In an equilibrium with discrete bids nobody bids more than his value. -/
theorem discreteEq_bounds (hμ : ∀ i, IsValueLaw (μ i) (w i)) (hω : 0 ≤ ω)
    (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (h : IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω T) β) {i : ι}
    {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) : 0 ≤ β i x ∧ β i x ≤ x := by
  have h1 := (isDiscreteEq_iff hβ).1 h i x hx
  have h0 := gridBids_nonneg hω h1.1
  have h2 := discreteEq_winChance_zero_pos hμ hω hβ h i
  have h3 := h2.trans_le (claim_G_b hβ i h0)
  have h4 := h1.2 0 (zero_mem_gridBids ω T)
  refine ⟨h0, ?_⟩
  by_contra! hn
  nlinarith [mul_nonneg h2.le hx.1, mul_pos h3 (sub_pos.2 hn)]

end Krishna.EquilibriumExistence
