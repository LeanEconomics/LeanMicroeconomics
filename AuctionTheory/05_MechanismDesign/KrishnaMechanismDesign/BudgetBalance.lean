/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.EfficientMechanisms

/-!
# Budget balance: the AGV mechanism

Krishna, *Auction Theory*, §5.3.2 (pp. 77-79).

* `agv E Q`: the Arrow-d'Aspremont-Gérard-Varet mechanism, (5.23). `agv_balanced`: the payments add
  up to zero at every profile. `agv_isIC`: it is incentive compatible.
* `proposition_5_6`: an efficient, incentive compatible and individually rational mechanism that
  balances the budget exists iff the VCG mechanism has a nonnegative expected surplus.
  `proposition_5_6_general` is the version for feasible sets with negative quantities, where the
  VCG mechanism is based on the types with the lowest payoff instead of the lowest types.

"Results in an expected surplus" means that the expected surplus is nonnegative, as in the proof in
the text. The payments of the mechanisms are assumed to have finite expectations. The equation
`agv_balanced` also holds for a single agent, for whom `1 / (N - 1)` is read as `0`.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected welfare of the others, `E[W_{-i}(z, X_{-i})]`, when agent `i` reports `z`. -/
noncomputable def expOthers (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (i : ι) (z : ℝ) : ℝ :=
  ∫ y, welfareOthers Q i (Function.update y i z) ∂E.prior

/-- **(5.23)** (Krishna, p. 77): the AGV or "expected externality" mechanism. The payments are
`M_i^A(x) = (N - 1)⁻¹ ∑_{j ≠ i} E[W_{-j}(x_j, X_{-j})] - E[W_{-i}(x_i, X_{-i})]`. -/
noncomputable def agv (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) : DirectMechanism ι where
  Q := Q
  M x i := ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, expOthers E Q j (x j) -
    expOthers E Q i (x i)

variable {E : Env ι} {A : Set (ι → ℝ)} {Q : (ι → ℝ) → ι → ℝ}

/-- **p. 77** (Krishna): the AGV mechanism balances the budget at every profile. -/
theorem agv_balanced (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    ∑ i, (agv E Q).M x i = 0 := by
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, expOthers E Q j (x j) =
      ∑ j, expOthers E Q j (x j) - expOthers E Q i (x i) := fun i =>
    eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))
  simp only [agv, h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  by_cases hN : (Fintype.card ι : ℝ) - 1 = 0
  · have hc : Fintype.card ι = 1 := by
      have : (Fintype.card ι : ℝ) = 1 := by linarith
      exact_mod_cast this
    have hs : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 hc.le
    have h0 : ∀ i z, expOthers E Q i z = 0 := fun i z => by
      have : (Finset.univ.erase i : Finset ι) = ∅ := by
        ext j; simp [Subsingleton.elim j i]
      simp [expOthers, welfareOthers, this]
    simp [h0]
  · field_simp
    ring

theorem expOthers_integrable (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) (i : ι) : Integrable (expOthers E Q i) (E.μ i) :=
  (E.integral_update i (h := welfareOthers Q i) (integrable_finsetSum _ fun j _ =>
    integrable_alloc_mul hE (fun i => (hQ.meas i).aestronglyMeasurable) (hQ.bdd hA) j)).1

theorem expOthers_integrable_prior (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) (j : ι) :
    Integrable (fun x : ι → ℝ => expOthers E Q j (x j)) E.prior := by
  have := E.prob
  exact (measurePreserving_eval E.μ j).integrable_comp_of_integrable
    (expOthers_integrable hE hA hQ j)

/-- The constant `c_i^A` of p. 78, `(N - 1)⁻¹ ∑_{j ≠ i} E[W_{-j}(X)]`. -/
noncomputable def agvConst (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (i : ι) : ℝ :=
  ∫ y, ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, expOthers E Q j (y j) ∂E.prior

theorem agv_M_update (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (y : ι → ℝ) (i : ι) (z : ℝ) :
    (agv E Q).M (Function.update y i z) i =
      ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, expOthers E Q j (y j) -
        expOthers E Q i z := by
  simp only [agv, Function.update_self]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The payments of the AGV mechanism have finite expectations. -/
theorem agv_M_integrable (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    (i : ι) : Integrable (fun x => (agv E Q).M x i) E.prior :=
  ((integrable_finsetSum _ fun j _ => expOthers_integrable_prior hE hA hQ j).const_mul _).sub
    (expOthers_integrable_prior hE hA hQ i)

theorem agv_isRegular (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q) :
    (agv E Q).IsRegular E := by
  have := E.isProbabilityMeasure_prior
  refine ⟨fun i z hz => integrable_alloc_update hA hQ hz, fun i z _ => ?_⟩
  simp only [agv_M_update]
  exact ((integrable_finsetSum _ fun j _ => expOthers_integrable_prior hE hA hQ j).const_mul
    _).sub (integrable_const _)

/-- **p. 77** (Krishna): the expected payoff from the report `z` at the value `x` in the AGV
mechanism is `E[Q_i(z, X_{-i}) x + W_{-i}(z, X_{-i})]` minus a constant. -/
theorem agv_interimPayoff (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {i : ι} (x : ℝ) {z : ℝ} (hz : z ∈ E.X i) :
    (agv E Q).interimPayoff E i x z =
      ∫ y, (Q (Function.update y i z) i * x + welfareOthers Q i (Function.update y i z)) ∂E.prior -
        agvConst E Q i := by
  have := E.isProbabilityMeasure_prior
  have h1 := (integrable_alloc_update hA hQ hz).mul_const x
  have h2 : Integrable (fun y : ι → ℝ => ((Fintype.card ι : ℝ) - 1)⁻¹ *
      ∑ j ∈ Finset.univ.erase i, expOthers E Q j (y j)) E.prior :=
    (integrable_finsetSum _ fun j _ => expOthers_integrable_prior hE hA hQ j).const_mul _
  rw [DirectMechanism.interimPayoff]
  simp only [agv_M_update]
  have h3 : (agv E Q).Q = Q := rfl
  have h4 : Integrable (fun y : ι → ℝ => ((Fintype.card ι : ℝ) - 1)⁻¹ *
      ∑ j ∈ Finset.univ.erase i, expOthers E Q j (y j) - expOthers E Q i z) E.prior :=
    h2.sub (integrable_const _)
  rw [h3, integral_sub h1 h4, integral_sub h2 (integrable_const _),
    integral_add h1 (integrable_welfareOthers_update hE hA hQ hz)]
  simp only [integral_const, probReal_univ, one_smul]
  rw [agvConst, expOthers]
  ring

/-- **p. 77** (Krishna): the AGV mechanism is incentive compatible, and
`U_i^A(x) = E[W(x, X_{-i})] - c_i^A` (p. 78). -/
theorem agv_isIC (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q) :
    (agv E Q).IsIC E ∧
      ∀ i, ∀ x ∈ E.X i, (agv E Q).payoff E i x = expWelfare E Q i x - agvConst E Q i := by
  have hU : ∀ i, ∀ x ∈ E.X i, (agv E Q).payoff E i x = expWelfare E Q i x - agvConst E Q i :=
    fun i x hx => by
      rw [DirectMechanism.payoff, agv_interimPayoff hE hA hQ x hx, expWelfare]
      congr 2
      funext y
      rw [welfare_eq_add Q i, Function.update_self]
  refine ⟨fun i x hx z hz => ?_, hU⟩
  rw [hU i x hx, agv_interimPayoff hE hA hQ x hz]
  refine sub_le_sub_right (integral_mono_ae (((integrable_alloc_update hA hQ hz).mul_const x).add
    (integrable_welfareOthers_update hE hA hQ hz)) (integrable_welfare_update hE hA hQ hx) ?_) _
  filter_upwards [E.ae_isProfile] with y hy
  have h := hQ.opt _ (Env.isProfile_update hy hx) _ (hQ.mem _ (Env.isProfile_update hy hz))
  rwa [sum_update_eq] at h

/-- The expected surplus of the VCG mechanism is the expectation of the sum of its payments. -/
theorem vcgAt_revenue (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {s : ι → ℝ} (hs : E.IsProfile s) :
    (∀ i, Integrable (fun x => (vcgAt s Q).M x i) E.prior) ∧
      (vcgAt s Q).revenue E = ∫ x, ∑ i, (vcgAt s Q).M x i ∂E.prior := by
  have h : ∀ i, Integrable (fun x => (vcgAt s Q).M x i) E.prior := fun i =>
    (integrable_welfare_update hE hA hQ (hs i)).sub (integrable_finsetSum _ fun j _ =>
      integrable_alloc_mul hE (fun i => (hQ.meas i).aestronglyMeasurable) (hQ.bdd hA) j)
  exact ⟨h, DirectMechanism.revenue_eq_integral_sum h⟩

/-- **p. 78** (Krishna): an efficient and incentive compatible mechanism has the payoffs
`U_i(x) = E[W(x, X_{-i})] - c_i`, and its expected surplus is `∑ c_i` plus a number that does not
depend on the mechanism. -/
theorem efficient_revenue (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {K : DirectMechanism ι} (hK : K.IsRegular E) (hKe : IsEfficientRule E A K.Q)
    (hIC : K.IsIC E) {c : ι → ℝ}
    (hc : ∀ i, ∀ x ∈ E.X i, K.payoff E i x = expWelfare E Q i x - c i) :
    K.revenue E = ∫ x, welfare Q x ∂E.prior - ∑ i, ∫ z, expWelfare E Q i z ∂(E.μ i) + ∑ i, c i := by
  have := E.prob
  rw [(revenue_eq_welfare hE hK (fun i => (hKe.meas i).aestronglyMeasurable)
    (hKe.bdd hA) hIC).2]
  have h1 : ∫ x, welfare K.Q x ∂E.prior = ∫ x, welfare Q x ∂E.prior :=
    integral_congr_ae (E.ae_isProfile.mono fun x hx => welfare_congr hKe hQ hx)
  have h2 : ∀ i, ∫ z, K.payoff E i z ∂(E.μ i) = ∫ z, expWelfare E Q i z ∂(E.μ i) - c i :=
    fun i => by
      rw [integral_congr_ae ((E.carried i).mono fun x hx => hc i x hx),
        integral_sub (integrable_expWelfare hE hA hQ i).1 (integrable_const _)]
      simp
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib]
  ring

/-- The properties asked for in Proposition 5.6 (Krishna, p. 77): the mechanism is efficient,
incentive compatible and individually rational, and it balances the budget at every profile of
values. The payments have finite expectations. -/
structure IsBalancedMechanism (E : Env ι) (A : Set (ι → ℝ)) (K : DirectMechanism ι) : Prop where
  regular : K.IsRegular E
  payInt : ∀ i, Integrable (fun x => K.M x i) E.prior
  efficient : IsEfficientRule E A K.Q
  ic : K.IsIC E
  ir : K.IsIR E
  balanced : ∀ x, E.IsProfile x → ∑ i, K.M x i = 0

/-- **Proposition 5.6** (Krishna, p. 77) for arbitrary bounded feasible sets. The VCG mechanism is
based on types `s_i` at which `E[W(s_i, X_{-i})]` is lowest. -/
theorem proposition_5_6_general [Nonempty ι] (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) {s : ι → ℝ} (hs : E.IsProfile s)
    (hmin : ∀ i, ∀ x ∈ E.X i, expWelfare E Q i (s i) ≤ expWelfare E Q i x) :
    (∃ K, IsBalancedMechanism E A K) ↔ 0 ≤ (vcgAt s Q).revenue E := by
  have hV := efficient_revenue (K := vcgAt s Q) hE hA hQ (vcgAt_isRegular hE hA hQ hs) hQ
    (vcgAt_isIC hE hA hQ hs) (c := fun i => expWelfare E Q i (s i))
    fun i x hx => vcgAt_payoff hE hA hQ hs hx
  constructor
  · rintro ⟨K, hK⟩
    have h1 := fun i x (hx : x ∈ E.X i) =>
      efficient_payoff_eq hE hA hK.regular hK.ic hK.efficient (hs i) hx
    have h2 := efficient_revenue hE hA hQ hK.regular hK.efficient hK.ic
      (c := fun i => expWelfare E Q i (s i) - K.payoff E i (s i)) fun i x hx => by
        rw [h1 i x hx, expWelfare_congr hK.efficient hQ hx,
          expWelfare_congr hK.efficient hQ (hs i)]
        ring
    have h3 : K.revenue E = 0 := by
      rw [DirectMechanism.revenue_eq_integral_sum hK.payInt]
      exact integral_eq_zero_of_ae (E.ae_isProfile.mono fun x hx => hK.balanced x hx)
    have h4 : ∑ i, (expWelfare E Q i (s i) - K.payoff E i (s i)) ≤
        ∑ i, expWelfare E Q i (s i) :=
      Finset.sum_le_sum fun i _ => sub_le_self _ (hK.ir i _ (hs i))
    linarith
  · intro h0
    obtain ⟨hAic, hAU⟩ := agv_isIC hE hA hQ
    have hAreg := agv_isRegular hE hA hQ
    have hArev := efficient_revenue (K := agv E Q) hE hA hQ hAreg hQ hAic hAU
    have hA0 : (agv E Q).revenue E = 0 := by
      rw [DirectMechanism.revenue_eq_integral_sum (agv_M_integrable hE hA hQ)]
      simp only [agv_balanced, integral_zero]
    have h524 : ∑ i, agvConst E Q i ≤ ∑ i, expWelfare E Q i (s i) := by linarith
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    set d₀ : ι → ℝ := fun i => agvConst E Q i - expWelfare E Q i (s i) with hd₀
    set d : ι → ℝ := fun i => if i = i₀ then -∑ j ∈ Finset.univ.erase i₀, d₀ j else d₀ i with hd
    have hdsum : ∑ i, d i = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h1 : ∑ i ∈ Finset.univ.erase i₀, d i = ∑ i ∈ Finset.univ.erase i₀, d₀ i :=
        Finset.sum_congr rfl fun i hi => by
          simp only [hd, Finset.ne_of_mem_erase hi, ↓reduceIte]
      rw [h1]
      simp [hd]
    have hdge : ∀ i, d₀ i ≤ d i := fun i => by
      by_cases hi : i = i₀
      · subst hi
        have h1 : ∑ j, d₀ j ≤ 0 := by
          rw [hd₀, Finset.sum_sub_distrib]; linarith
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
        simp only [hd, ↓reduceIte]
        linarith
      · simp only [hd, hi, ↓reduceIte, le_refl]
    let K : DirectMechanism ι := ⟨Q, fun x i => (agv E Q).M x i - d i⟩
    have := E.isProbabilityMeasure_prior
    have hKreg : K.IsRegular E := ⟨hAreg.allocInt, fun i z hz =>
      (hAreg.payInt i z hz).sub (integrable_const _)⟩
    have hKp : ∀ i x, ∀ z ∈ E.X i, K.interimPayoff E i x z =
        (agv E Q).interimPayoff E i x z + d i := fun i x z hz => by
      rw [DirectMechanism.equation_5_3 hKreg x hz, DirectMechanism.equation_5_3 hAreg x hz]
      have h1 : K.m E i z = (agv E Q).m E i z - d i := by
        change ∫ y, ((agv E Q).M (Function.update y i z) i - d i) ∂E.prior = _
        rw [integral_sub (hAreg.payInt i z hz) (integrable_const _)]
        simp [DirectMechanism.m]
      rw [h1]
      change (agv E Q).q E i z * x - _ = _
      ring
    refine ⟨K, hKreg, fun i => (agv_M_integrable hE hA hQ i).sub (integrable_const _), hQ,
      fun i x hx z hz => ?_, fun i x hx => ?_, fun x _ => ?_⟩
    · rw [DirectMechanism.payoff, hKp i x z hz, hKp i x x hx]
      exact add_le_add_left (hAic i x hx z hz) _
    · rw [DirectMechanism.payoff, hKp i x x hx]
      have h1 := hAU i x hx
      rw [DirectMechanism.payoff] at h1
      have h2 := hdge i
      have h3 := hmin i x hx
      simp only [hd₀] at h2
      linarith
    · change ∑ i, ((agv E Q).M x i - d i) = 0
      rw [Finset.sum_sub_distrib, agv_balanced, hdsum, sub_zero]

/-- **Proposition 5.6** (Krishna, p. 77): there is an efficient, incentive compatible and
individually rational mechanism that balances the budget iff the VCG mechanism has a nonnegative
expected surplus, `E[∑ M_i^V(X)] ≥ 0`. This holds for the sale of an object and for every other
feasible set with quantities in `[0, 1]`; the values may be negative. -/
theorem proposition_5_6 [Nonempty ι] (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hN : NonnegAlloc A) (hQ : IsEfficientRule E A Q) :
    (∃ K, IsBalancedMechanism E A K) ↔ 0 ≤ ∫ x, ∑ i, (vcg E Q).M x i ∂E.prior := by
  have hs : E.IsProfile E.lo := E.lo_mem
  rw [proposition_5_6_general hE hA hQ hs fun i x hx =>
    expWelfare_monotoneOn hE hA hN hQ i (E.lo_mem i) hx (E.lo_le hx),
    (vcgAt_revenue hE hA hQ hs).2]
  rfl

end Krishna.MechanismDesign
