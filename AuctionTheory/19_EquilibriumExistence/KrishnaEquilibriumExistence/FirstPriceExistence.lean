/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEquilibriumExistence.LimitEquilibrium
import KrishnaExtensions.AsymmetricInverseBids

/-!
# Existence of equilibrium in asymmetric first-price auctions

Krishna, *Auction Theory*, Appendix G, pp. 299-304: the results of the two steps together.

* `claim_G_a`: payoffs are discontinuous in the bids, the difficulty described on p. 299.
* `firstPrice_equilibrium_exists_general`: an equilibrium of the first-price auction with any number
  of bidders whose values are independent with any laws without atoms, possibly on different
  intervals `[0, ω_i]`, if values close to `0` are possible for everybody. The bid `β_i(x)` is
  optimal at every `x ∈ [0, ω_i]` against every real bid.
* `firstPrice_equilibrium_exists`: for the distributions of the book, with strictly increasing
  strategies; `firstPrice_equilibrium_exists_two`: for two bidders, in the terms of Chapter 4, so
  that Propositions 4.4 and 4.5 are not about an empty set of equilibria.
* `equation_G_5`, `claim_G_p`, `claim_G_q`: the differential equations (4.18) as necessary
  conditions, their singularity at `b = 0`, and a solution of the boundary value problem.
* Examples: power distributions, and three bidders with uniform values on different intervals.
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.Extensions

/-! ### Discontinuous payoffs -/

/-- **p. 299** (Krishna): the payoffs in a first-price auction are discontinuous in the bids. If
bidder 1 bids `b₁`, his payoff is zero if `b₂ > b₁` and half of `x - b₁` if `b₂ = b₁`. -/
theorem claim_G_a {b₁ x : ℝ} (hb : 0 ≤ b₁) (hx : x ≠ b₁) :
    (∀ b₂, b₁ < b₂ → (firstPrice (Fin 2) 0).payoff ![b₁, b₂] 0 x = 0) ∧
      (firstPrice (Fin 2) 0).payoff ![b₁, b₁] 0 x = 1 / 2 * (x - b₁) ∧
      ¬ ContinuousAt (fun b₂ => (firstPrice (Fin 2) 0).payoff ![b₁, b₂] 0 x) b₁ := by
  have hpay : ∀ b₂, (firstPrice (Fin 2) 0).payoff ![b₁, b₂] 0 x =
      pairWin 0 b₁ b₂ * (x - b₁) := fun b₂ => by
    rw [firstPrice_payoff, winProb_eq_pairWin]; simp
  have h1 : ∀ b₂, b₁ < b₂ → (firstPrice (Fin 2) 0).payoff ![b₁, b₂] 0 x = 0 := fun b₂ h => by
    rw [hpay, pairWin_of_lt h, zero_mul]
  have h2 : (firstPrice (Fin 2) 0).payoff ![b₁, b₁] 0 x = 1 / 2 * (x - b₁) := by
    rw [hpay, pairWin_self hb]
  refine ⟨h1, h2, fun hc => hx ?_⟩
  have h3 : Tendsto (fun b₂ => (firstPrice (Fin 2) 0).payoff ![b₁, b₂] 0 x) (𝓝[>] b₁) (𝓝 0) :=
    tendsto_nhds_of_eventually_eq (by
      filter_upwards [self_mem_nhdsWithin] with b₂ hb₂ using h1 b₂ hb₂)
  have h4 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) h3
  simp only [h2] at h4
  linarith

/-! ### Existence -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Existence of equilibrium with unrestricted bids**, for all laws of the values without atoms on
`[0, w_i]` under which values close to `0` have positive probability. The strategies are
nondecreasing, nobody with a positive value bids his value or more, and no rival makes any bid with
positive probability. They are the limit of equilibria with discrete bids. -/
theorem firstPrice_equilibrium_exists_general {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {w : ι → ℝ} (hμ : ∀ i, IsValueLaw (μ i) (w i)) :
    ∃ (ω : ℝ) (T : ℕ → ℕ) (βn : ℕ → ι → ℝ → ℝ) (β : ι → ℝ → ℝ), IsGridLimit μ w ω T βn β ∧
      (∀ i, MonotoneOn (β i) (Set.Icc 0 (w i))) ∧
      (∀ i, ∀ x ∈ Set.Icc 0 (w i), 0 ≤ β i x ∧ β i x ≤ x) ∧
      (∀ i, ∀ x ∈ Set.Ioc 0 (w i), β i x < x) ∧
      (∀ i j, j ≠ i → ∀ b, μ j {x | β j x = b} = 0) ∧
      IsAsymmetricEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) β := by
  have hw : ∀ i, 0 < w i := fun i => (hμ i).width_pos
  set ω := ∑ i, w i with hω
  have hω0 : 0 ≤ ω := Finset.sum_nonneg fun i _ => (hw i).le
  have hle : ∀ i, w i ≤ ω := fun i =>
    Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)
  have hex : ∀ n : ℕ, ∃ β : ι → ℝ → ℝ, (∀ i, Monotone (β i)) ∧ (∀ i x, β i x ∈ gridBids ω n) ∧
      IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω n) β := fun n =>
    proposition_G_1_general (fun j => (hμ j).atomless) (fun i => (hw i).le) hω0 n
  choose βn hm _ heq using hex
  obtain ⟨φ, -, β, h⟩ := claim_G_i (T := fun n => n) hμ hle
    (fun n j => (hm n j).measurable.aemeasurable) heq tendsto_id
  exact ⟨ω, _, _, β, h, h.monotoneOn, fun i x hx => h.bounds hx, fun i x hx => (h.profit_pos hx).2,
    fun i j hij b => h.no_atoms hij.symm b, claim_G_m h⟩

/-- Every interval of values has positive probability under a distribution of Appendix A. -/
theorem law_Ioo_ne_zero {D : ValueDist} {w : ℝ} (hw : D.ω = (w : EReal)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ w) : D.law (Set.Ioo a b) ≠ 0 := fun h0 => by
  obtain ⟨x, hx, hx'⟩ :=
    exists_mem_Ioo_of_ae hw (measure_eq_zero_iff_ae_notMem.1 h0) ha hab hb
  exact hx' hx

/-- **Existence of equilibrium in asymmetric first-price auctions** (Krishna, pp. 299, 303). There
are `N ≥ 2` bidders, whose values are independent with distributions `F_i` on `[0, ω_i]`. The
distributions and the `ω_i` can all be different, and the only regularity is that of Appendix A: a
density that is continuous and positive on `(0, ω_i)`. Then the auction with unrestricted bids has
an equilibrium in strictly increasing strategies with `β_i(0) = 0` and `0 < β_i(x) < x` for
`x > 0`. -/
theorem firstPrice_equilibrium_exists [Nontrivial ι] {D : ι → ValueDist} {w : ι → ℝ}
    (hw : ∀ i, (D i).ω = (w i : EReal)) :
    ∃ β : ι → ℝ → ℝ, (∀ i, StrictMonoOn (β i) (closedSupport (D i).ω)) ∧ (∀ i, β i 0 = 0) ∧
      (∀ i, ∀ x ∈ Set.Ioc 0 (w i), 0 < β i x ∧ β i x < x) ∧
      @IsAsymmetricEq ι _ _ (firstPrice ι 0) (fun i => (D i).law)
        (fun i => (D i).isProbabilityMeasure_law) (fun i => closedSupport (D i).ω) β := by
  have hp : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  obtain ⟨ω, T, βn, β, h, -, h2, h3, -, h5⟩ :=
    firstPrice_equilibrium_exists_general (μ := fun i => (D i).law) fun i => isValueLaw_law (hw i)
  have hs : ∀ i, StrictMonoOn (β i) (Set.Icc 0 (w i)) := fun i =>
    claim_G_l h i fun a b ha hab hb => law_Ioo_ne_zero (hw i) ha hab hb
  have h0 : ∀ i, (0 : ℝ) ∈ Set.Icc 0 (w i) := fun i => ⟨le_rfl, (highestValue_pos hw i).le⟩
  have hz : ∀ i, β i 0 = 0 := fun i => le_antisymm (h2 i 0 (h0 i)).2 (h2 i 0 (h0 i)).1
  refine ⟨β, fun i => ?_, hz, fun i x hx => ⟨?_, h3 i x hx⟩, ?_⟩
  · simpa only [hw, closedSupport_coe] using hs i
  · have := hs i (h0 i) ⟨hx.1.le, hx.2⟩ hx.1
    rwa [hz i] at this
  · simpa only [hw, closedSupport_coe] using h5

/-- **Existence with two bidders**, for the equilibrium notion `IsFirstPriceEq` of §4.3. By the
results of Chapter 4 the strategies are also continuous. -/
theorem firstPrice_equilibrium_exists_two {D : Fin 2 → ValueDist} {w : Fin 2 → ℝ}
    (hw : ∀ i, (D i).ω = (w i : EReal)) :
    ∃ β : Fin 2 → ℝ → ℝ, IsFirstPriceEq D β ∧ (∀ i, AEMeasurable (β i) (D i).law) ∧
      ∀ i, β i 0 = 0 ∧ StrictMonoOn (β i) (Set.Icc 0 (w i)) ∧
        ContinuousOn (β i) (Set.Icc 0 (w i)) := by
  obtain ⟨β, h1, h2, -, h4⟩ := firstPrice_equilibrium_exists hw
  have hm : ∀ i, AEMeasurable (β i) (D i).law := fun i =>
    aemeasurable_of_monotoneOn (h1 i).monotoneOn
  exact ⟨β, h4, hm, fun i => firstPriceEq_closed hw hm h4 i (h2 i).ge⟩

/-- **p. 303** (Krishna), for two bidders: the convergence of the equilibria with discrete bids to
`β*` is uniform on all of `[0, ω_i]`, because the limiting strategies are continuous. -/
theorem claim_G_j_two {D : Fin 2 → ValueDist} {w : Fin 2 → ℝ}
    [∀ i, IsProbabilityMeasure (D i).law] (hw : ∀ i, (D i).ω = (w i : EReal)) {ω : ℝ}
    {T : ℕ → ℕ} {βn : ℕ → Fin 2 → ℝ → ℝ} {β : Fin 2 → ℝ → ℝ}
    (h : IsGridLimit (fun i => (D i).law) w ω T βn β) (i : Fin 2) :
    TendstoUniformlyOn (fun n => βn n i) (β i) atTop (Set.Icc 0 (w i)) := by
  have h1 : IsFirstPriceEq D β := by
    have := claim_G_m h
    unfold IsFirstPriceEq
    simpa only [hw, closedSupport_coe] using this
  have h0 : 0 ≤ β i 0 := (h.bounds ⟨le_rfl, (highestValue_pos hw i).le⟩).1
  exact uniform_of_continuousOn (fun n => proposition_G_1_nondecreasing h.law (h.omega_pos i).le
    (h.meas n) (h.eq n) i) (h.monotoneOn i)
    (firstPriceEq_closed hw h.aemeasurable h1 i h0).2.2 (h.lim i)

/-! ### The differential equations -/

/-- **(G.5)** (Krishna, p. 304): in every equilibrium with two bidders the inverse bidding
strategies satisfy `φ_j'(b) = F_j(φ_j(b)) / f_j(φ_j(b)) × 1 / (φ_i(b) - b)` for all bids `b` between
`0` and the highest bid. The differentiability of `φ_j` is a conclusion. -/
theorem equation_G_5 {D : Fin 2 → ValueDist} {β : Fin 2 → ℝ → ℝ} {w : Fin 2 → ℝ}
    {φ : Fin 2 → ℝ → ℝ} (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β i (w i))) :
    HasDerivAt (φ j) ((D j).F (φ j b) / (D j).f (φ j b) * (1 / (φ i b - b))) b :=
  equation_4_18 hw hβ h hφ hij hb

/-- **p. 304** (Krishna): at `b = 0`, where the boundary condition `φ_i(0) = 0` holds, the
right-hand side of (G.5) has the form `0 / 0`. -/
theorem claim_G_p (D : Fin 2 → ValueDist) {φ : Fin 2 → ℝ → ℝ} (h0 : ∀ i, φ i 0 = 0)
    (i j : Fin 2) : (D j).F (φ j 0) = 0 ∧ (D j).f (φ j 0) * (φ i 0 - 0) = 0 := by
  rw [h0, h0, sub_zero, mul_zero]
  exact ⟨(D j).F_zero, rfl⟩

/-- **p. 304** (Krishna): these difficulties can be overcome. The system (G.5) has a solution
with the boundary conditions `φ_i(0) = 0`, continuous and strictly increasing on `[0, b̄]`, and with
`φ_i(b̄) = ω_i` at a common highest bid `b̄`. The proof uses the existence of an equilibrium,
not the theory of differential equations. -/
theorem claim_G_q {D : Fin 2 → ValueDist} {w : Fin 2 → ℝ} (hw : ∀ i, (D i).ω = (w i : EReal)) :
    ∃ (φ : Fin 2 → ℝ → ℝ) (top : ℝ), 0 < top ∧
      (∀ i, φ i 0 = 0 ∧ φ i top = w i ∧ StrictMonoOn (φ i) (Set.Icc 0 top) ∧
        ContinuousOn (φ i) (Set.Icc 0 top)) ∧
      ∀ i j, j ≠ i → ∀ b ∈ Set.Ioo 0 top,
        b < φ i b ∧
        HasDerivAt (φ j) ((D j).F (φ j b) / (D j).f (φ j b) * (1 / (φ i b - b))) b := by
  obtain ⟨β, h, hβ, -⟩ := firstPrice_equilibrium_exists_two hw
  obtain ⟨ψ, hψ⟩ := firstPriceEq_exists_inverse hw hβ h
  have hw0 : ∀ i, w i ∈ Set.Ioc 0 (w i) := fun i => ⟨highestValue_pos hw i, le_rfl⟩
  have htop : ∀ i, β i (w i) = β 0 (w 0) := fun i => equation_4_16 hw hβ h i 0
  set φ : Fin 2 → ℝ → ℝ := fun i b => if b ≤ 0 then 0 else ψ i b with hφd
  have hφ0 : ∀ i, φ i 0 = 0 := fun i => by simp [hφd]
  have hφpos : ∀ i b, 0 < b → φ i b = ψ i b := fun i b hb => by simp [hφd, not_le.2 hb]
  have hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x := fun i x hx => by
    rw [hφpos i _ (firstPriceEq_bid_pos hw hβ h i hx)]
    exact hψ i x hx
  have hpos : 0 < β 0 (w 0) := firstPriceEq_bid_pos hw hβ h 0 (hw0 0)
  refine ⟨φ, β 0 (w 0), hpos, fun i => ⟨hφ0 i, ?_, ?_, ?_⟩, fun i j hij b hb => ⟨?_, ?_⟩⟩
  · rw [← htop i]
    exact hφ i _ (hw0 i)
  · have h1 := firstPriceEq_inverse_strictMonoOn hw hβ h hφ i
    rw [htop i] at h1
    intro b hb c hc hbc
    have hc0 : c ∈ Set.Ioc 0 (β 0 (w 0)) := ⟨hb.1.trans_lt hbc, hc.2⟩
    rcases hb.1.eq_or_lt with h2 | h2
    · rw [← h2, hφ0]
      exact (firstPriceEq_inverse_mem hw hβ h hφ i (htop i ▸ hc0)).1.1
    · exact h1 ⟨h2, hb.2⟩ hc0 hbc
  · have h1 := firstPriceEq_inverse_continuousOn hw hβ h hφ i
    rw [htop i] at h1
    intro b hb
    rcases hb.1.eq_or_lt with h2 | h2
    · subst h2
      have h3 := firstPriceEq_inverse_tendsto_zero hw hβ h hφ i
      have h4 : ContinuousWithinAt (φ i) (Set.Ioi 0) 0 := by
        rw [ContinuousWithinAt, hφ0]; exact h3
      exact (continuousWithinAt_Ioi_iff_Ici.1 h4).mono Set.Icc_subset_Ici_self
    · have h3 : ContinuousWithinAt (φ i) (Set.Ioc 0 (β 0 (w 0))) b := h1 b ⟨h2, hb.2⟩
      refine h3.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h2)]
        with c hc hc' using ⟨hc', hc.2⟩
  · exact firstPriceEq_lt_inverse hw hβ h hφ i (by rw [htop i]; exact ⟨hb.1, hb.2.le⟩)
  · exact equation_G_5 hw hβ h hφ hij (by rw [htop i]; exact hb)

/-! ### Examples -/

/-- Two bidders with values on `[0, 1]` distributed according to `x` and `x²`: the auction has an
equilibrium in strictly increasing, continuous strategies. The two distributions differ. -/
theorem firstPrice_example_power :
    (ValueDist.powerDist 1 one_pos).F (1 / 2) ≠ (ValueDist.powerDist 2 two_pos).F (1 / 2) ∧
      ∃ β : Fin 2 → ℝ → ℝ,
        IsFirstPriceEq ![ValueDist.powerDist 1 one_pos, ValueDist.powerDist 2 two_pos] β ∧
          ∀ i, StrictMonoOn (β i) (Set.Icc 0 1) ∧ ContinuousOn (β i) (Set.Icc 0 1) := by
  constructor
  · rw [ValueDist.powerDist_F one_pos ⟨by norm_num, by norm_num⟩,
      ValueDist.powerDist_F two_pos ⟨by norm_num, by norm_num⟩]
    norm_num
  · obtain ⟨β, h, -, h2⟩ := firstPrice_equilibrium_exists_two
      (D := ![ValueDist.powerDist 1 one_pos, ValueDist.powerDist 2 two_pos]) (w := fun _ => 1)
      (fun i => by fin_cases i <;> rfl)
    exact ⟨β, h, fun i => (h2 i).2⟩

/-- The hypotheses `IsGridLimit` of the results on limits can be met: with the two distributions of
`firstPrice_example_power` there is a convergent sequence of equilibria with discrete bids. -/
theorem isGridLimit_example :
    ∃ (ω : ℝ) (T : ℕ → ℕ) (βn : ℕ → Fin 2 → ℝ → ℝ) (β : Fin 2 → ℝ → ℝ),
      @IsGridLimit (Fin 2) _ _
        (fun i => (![ValueDist.powerDist 1 one_pos, ValueDist.powerDist 2 two_pos] i).law)
        (fun _ => ValueDist.isProbabilityMeasure_law _) (fun _ => 1) ω T βn β := by
  have hp : ∀ i : Fin 2, IsProbabilityMeasure
      (![ValueDist.powerDist 1 one_pos, ValueDist.powerDist 2 two_pos] i).law :=
    fun _ => ValueDist.isProbabilityMeasure_law _
  obtain ⟨ω, T, βn, β, h, -⟩ := firstPrice_equilibrium_exists_general
    (μ := fun i : Fin 2 =>
      (![ValueDist.powerDist 1 one_pos, ValueDist.powerDist 2 two_pos] i).law) (w := fun _ => 1)
    fun i => isValueLaw_law (by fin_cases i <;> rfl)
  exact ⟨ω, T, βn, β, h⟩

/-- Three bidders with values distributed uniformly on `[0, 1]`, `[0, 2]` and `[0, 3]`: the auction
has an equilibrium in strictly increasing strategies. -/
theorem firstPrice_example_uniform :
    ∃ β : Fin 3 → ℝ → ℝ, (∀ i : Fin 3, StrictMonoOn (β i) (Set.Icc 0 ((i : ℕ) + 1 : ℝ))) ∧
      @IsAsymmetricEq (Fin 3) _ _ (firstPrice (Fin 3) 0)
        (fun i => (ValueDist.uniformDist ((i : ℕ) + 1 : ℝ) (by positivity)).law)
        (fun _ => ValueDist.isProbabilityMeasure_law _)
        (fun i => Set.Icc 0 ((i : ℕ) + 1 : ℝ)) β := by
  obtain ⟨β, h1, -, -, h4⟩ := firstPrice_equilibrium_exists
    (D := fun i : Fin 3 => ValueDist.uniformDist ((i : ℕ) + 1 : ℝ) (by positivity))
    (w := fun i => ((i : ℕ) + 1 : ℝ)) fun _ => rfl
  simp only [ValueDist.uniformDist_ω, closedSupport_coe] at h1 h4
  exact ⟨β, h1, h4⟩

end Krishna.EquilibriumExistence
