/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.CoaseAppendix
import TIOMonopoly.LeasingSelling
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Closing the open items of Chapter 1

Tirole, §1.1.1.3 (p. 68), Exercise 1.9 with its Answers (pp. 85, 90), §1.5.2.3 with
footnotes 38-39 (p. 84), and the Appendix (pp. 91-92).

* Commodity taxation, sufficiency: `concave_max_of_hasDerivAt_zero`, `claim_1_1_1_3_b_suff`
  (under concavity of the taxed profit, the tax `t = D(pᶜ)/D'(pᶜ)` makes `pᶜ − t` optimal, so
  it induces the competitive consumer price), `claim_1_1_1_3_b_iff` (the complete
  characterisation), `claim_1_1_1_3_b_unique` (with strict concavity the induced consumer price
  is exactly `pᶜ`), `claim_1_1_1_3_b_suff_instance`.
* No haggling for any distribution (Answers to Exercise 1.9, p. 90): `commitPartialD_eq`
  (summation by parts for a general demand `D`) and `exercise_1_9_no_haggling`: under
  commitment, with any bounded demand `D` (the mass of valuations above `b`) and a static
  monopoly price `pᵐ`, no bounded price path earns more than `pᵐD(pᵐ)`, which the constant path
  `pᵐ` earns; `exercise_1_9_no_haggling_instance`.
* Appendix, no-gap case: `claim_1_app_prices_vanish` (along every equilibrium with `β`
  nondecreasing and `β(p) > p`, prices and cut-offs tend to `0`); `coaseEq_nogap_slow` and
  `claim_1_app_nogap_counterexample`: the appendix's assumptions (`IsCoaseEquilibrium`, `β`
  strictly increasing, `β(p) > p`, `F(0) = 0`, `F > 0` on `(0, ∞)`) do NOT imply that the first
  price tends to `0` as `Δ → 0`.
* Footnote 38, two periods (§1.5.2.1's model): non-anonymous leasing. `naLease_lessee_opt`,
  `naLease_newcomer_opt`, `naLease_cutoff` and `footnote_1_38`: the non-anonymous leasing profit
  equals the selling profit `Πˢ` exactly.

Departures: docs/corrections.md, corrections 14, 16, 17, 18.
-/

namespace TIO.Monopoly

/-! ### Commodity taxation: sufficiency (§1.1.1.3) -/

/-- A concave function with zero derivative at a point of a convex set is maximised there. -/
theorem concave_max_of_hasDerivAt_zero {f : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hfc : ConcaveOn ℝ S f) (hx : x ∈ S) (hd : HasDerivAt f 0 x) : ∀ y ∈ S, f y ≤ f x := by
  intro y hy
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have h := hfc.slope_le_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    linarith
  · exact le_rfl
  · have h := hfc.le_slope_of_hasDerivAt hy hx hxy hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    linarith

/-- A strictly concave function with zero derivative at a point of a convex set is maximised
there, uniquely. -/
theorem strictConcave_max_of_hasDerivAt_zero {f : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hfc : StrictConcaveOn ℝ S f) (hx : x ∈ S) (hd : HasDerivAt f 0 x) :
    ∀ y ∈ S, y ≠ x → f y < f x := by
  intro y hy hne
  rcases lt_or_gt_of_ne hne with hxy | hxy
  · have h := hfc.lt_slope_of_hasDerivAt hy hx hxy hd
    rw [slope_def_field, lt_div_iff₀ (by linarith)] at h
    linarith
  · have h := hfc.slope_lt_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, div_lt_iff₀ (by linarith)] at h
    linarith

/-- The derivative of the taxed profit at the producer price `pᶜ − t` when
`t = D(pᶜ)/D'(pᶜ)` and `pᶜ = C'(D(pᶜ))` is zero. -/
theorem taxedProfit_deriv_zero {D C : ℝ → ℝ} {pc D' C' : ℝ} (hD : HasDerivAt D D' pc)
    (hC : HasDerivAt C C' (D pc)) (hcomp : pc = C') (hD' : D' < 0) :
    HasDerivAt (taxedProfit D C (D pc / D')) 0 (pc - D pc / D') := by
  set t := D pc / D' with ht
  have hpt : pc - t + t = pc := by ring
  have hDt : HasDerivAt (fun x => D (x + t)) D' (pc - t) := by
    have := (hpt ▸ hD).comp_add_const (pc - t) t
    simpa using this
  have hCt : HasDerivAt C C' (D (pc - t + t)) := by rw [hpt]; exact hC
  have htD : t * D' = D pc := by rw [ht, div_mul_cancel₀ _ hD'.ne]
  clear_value t
  have h := ((hasDerivAt_id (pc - t)).mul hDt).sub (hCt.comp (pc - t) hDt)
  simp only [id, one_mul] at h
  refine h.congr_deriv ?_
  rw [hpt, ← hcomp]
  linear_combination -htD

/-- **Claim** (Tirole, §1.1.1.3, p. 68), sufficiency. Let `pᶜ > 0` be the competitive price,
`pᶜ = C'(D(pᶜ))`, with `D(pᶜ) > 0` and `D'(pᶜ) < 0`, and set `t = D(pᶜ)/D'(pᶜ) < 0`. If the
taxed profit `x ↦ xD(x + t) − C(D(x + t))` is concave on `(0, ∞)` (the second-order condition
Tirole sets aside in footnote 9), then the producer price `pᶜ − t > 0` is optimal and the
consumer price is `pᶜ`: the subsidy restores the competitive price. -/
theorem claim_1_1_1_3_b_suff {D C : ℝ → ℝ} {pc D' C' : ℝ} (hpc : 0 < pc)
    (hD : HasDerivAt D D' pc) (hC : HasDerivAt C C' (D pc)) (hcomp : pc = C') (hD' : D' < 0)
    (hpos : 0 < D pc) (hconc : ConcaveOn ℝ (Set.Ioi 0) (taxedProfit D C (D pc / D'))) :
    0 < pc - D pc / D' ∧ pc - D pc / D' + D pc / D' = pc ∧
      ∀ x, 0 < x → taxedProfit D C (D pc / D') x ≤
        taxedProfit D C (D pc / D') (pc - D pc / D') := by
  have ht : D pc / D' < 0 := div_neg_of_pos_of_neg hpos hD'
  have hp : 0 < pc - D pc / D' := by linarith
  refine ⟨hp, by ring, fun x hx => ?_⟩
  exact concave_max_of_hasDerivAt_zero hconc hp (taxedProfit_deriv_zero hD hC hcomp hD') x hx

/-- **Claim** (Tirole, §1.1.1.3, p. 68), the complete characterisation. Under the second-order
condition (the taxed profit concave on `(0, ∞)`), the tax `t` induces the competitive consumer
price `pᶜ` (some optimal producer price `p > 0` has `p + t = pᶜ`) if and only if
`t = D(pᶜ)/D'(pᶜ)`. -/
theorem claim_1_1_1_3_b_iff {D C : ℝ → ℝ} {t pc D' C' : ℝ} (hpc : 0 < pc)
    (hD : HasDerivAt D D' pc) (hC : HasDerivAt C C' (D pc)) (hcomp : pc = C') (hD' : D' < 0)
    (hpos : 0 < D pc) (hconc : ConcaveOn ℝ (Set.Ioi 0) (taxedProfit D C t)) :
    (∃ p, 0 < p ∧ (∀ x, 0 < x → taxedProfit D C t x ≤ taxedProfit D C t p) ∧ p + t = pc) ↔
      t = D pc / D' := by
  constructor
  · rintro ⟨p, hp, hopt, hsum⟩
    exact (claim_1_1_1_3_b hp hpc hopt hsum hD hC hcomp hD' hpos).1
  · intro ht
    subst ht
    obtain ⟨hp, hsum, hopt⟩ := claim_1_1_1_3_b_suff hpc hD hC hcomp hD' hpos hconc
    exact ⟨_, hp, hopt, hsum⟩

/-- **Claim** (Tirole, §1.1.1.3, p. 68), uniqueness. If the taxed profit under
`t = D(pᶜ)/D'(pᶜ)` is strictly concave on `(0, ∞)`, every optimal producer price equals
`pᶜ − t`: the tax induces exactly the competitive consumer price. -/
theorem claim_1_1_1_3_b_unique {D C : ℝ → ℝ} {pc D' C' p : ℝ} (hpc : 0 < pc)
    (hD : HasDerivAt D D' pc) (hC : HasDerivAt C C' (D pc)) (hcomp : pc = C') (hD' : D' < 0)
    (hpos : 0 < D pc) (hconc : StrictConcaveOn ℝ (Set.Ioi 0) (taxedProfit D C (D pc / D')))
    (hp : 0 < p) (hopt : ∀ x, 0 < x → taxedProfit D C (D pc / D') x ≤
      taxedProfit D C (D pc / D') p) : p + D pc / D' = pc := by
  obtain ⟨hp0, -, -⟩ := claim_1_1_1_3_b_suff hpc hD hC hcomp hD' hpos hconc.concaveOn
  by_contra hne
  have hne' : p ≠ pc - D pc / D' := fun h => hne (by rw [h]; ring)
  have := strictConcave_max_of_hasDerivAt_zero hconc hp0
    (taxedProfit_deriv_zero hD hC hcomp hD') p hp hne'
  linarith [hopt _ hp0]

/-- An instance of `claim_1_1_1_3_b_suff`, `claim_1_1_1_3_b_iff` and `claim_1_1_1_3_b_unique`:
`D(p) = 1 − p`, `C(q) = q/2`, `pᶜ = 1/2`, `t = −1/2`; the taxed profit
`x(3/2 − x) − (3/2 − x)/2` is strictly concave. -/
theorem claim_1_1_1_3_b_suff_instance :
    HasDerivAt (fun y : ℝ => 1 - y) (-1) (1 / 2) ∧
      HasDerivAt (fun q : ℝ => q / 2) (1 / 2) ((fun y : ℝ => 1 - y) (1 / 2)) ∧
      (0 : ℝ) < (fun y : ℝ => 1 - y) (1 / 2) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) (taxedProfit (fun y => 1 - y) (fun q => q / 2)
        ((fun y : ℝ => 1 - y) (1 / 2) / (-1))) := by
  refine ⟨?_, ?_, by norm_num, convex_Ioi 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
  · simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
  · simpa using (hasDerivAt_id ((fun y : ℝ => 1 - y) (1 / 2))).div_const 2
  · unfold taxedProfit
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hxy' : 0 < (x - y) ^ 2 := by positivity
    nlinarith [mul_pos (mul_pos ha hb) hxy']

/-! ### No haggling for any distribution (Answers to Exercise 1.9, p. 90) -/

/-- The committed revenue up to date `N` with a general demand `D` (`D(b)` = mass of
valuations above `b`): `∑_{t<N} δᵗ pₜ [D(bₜ₊₁) − D(bₜ)]`, cut-offs from
`(bₜ₊₁ − pₜ) = δ(bₜ₊₁ − pₜ₊₁)`. -/
noncomputable def commitPartialD (δ V : ℝ) (D : ℝ → ℝ) (p : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, δ ^ t * p t *
    (D (commitCutoff δ V p (t + 1)) - D (commitCutoff δ V p t))

/-- Summation by parts for a general demand:
`∑_{t<N} δᵗpₜ[D(bₜ₊₁) − D(bₜ)] = (1 − δ)∑_{s<N} δˢ bₛ₊₁[D(bₛ₊₁) − D(b₀)] +
δᴺpₙ[D(bₙ) − D(b₀)]`. -/
theorem commitPartialD_eq {δ V : ℝ} (D : ℝ → ℝ) (hδ : δ < 1) (p : ℕ → ℝ) (N : ℕ) :
    commitPartialD δ V D p N =
      (1 - δ) * ∑ s ∈ Finset.range N, δ ^ s * commitCutoff δ V p (s + 1) *
        (D (commitCutoff δ V p (s + 1)) - D V) +
        δ ^ N * p N * (D (commitCutoff δ V p N) - D V) := by
  have h1 : (1 - δ) ≠ 0 := by linarith
  induction N with
  | zero => simp [commitPartialD, commitCutoff]
  | succ n ih =>
    unfold commitPartialD at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hb : (1 - δ) * commitCutoff δ V p (n + 1) = p n - δ * p (n + 1) := by
      simp only [commitCutoff]; field_simp
    linear_combination (-(δ ^ n * (D (commitCutoff δ V p (n + 1)) - D V))) * hb

/-- **No haggling** (Tirole, Answers to Exercise 1.9, p. 90: "holds for any distribution of
valuations, not only for the uniform one"; Stokey 1979). Under commitment, let `D` be any
bounded demand (`D(b)` the mass of valuations above `b`, `D(V) = 0` at the top valuation `V`)
and `pᵐ` a static monopoly price (`bD(b) ≤ pᵐD(pᵐ)` for all `b`). Every bounded price path whose
revenue series converges earns at most `pᵐD(pᵐ)`, and the constant path `pₜ = pᵐ` earns
exactly `pᵐD(pᵐ)`: the commitment optimum is a single price. -/
theorem exercise_1_9_no_haggling {δ V M K pm R : ℝ} {D : ℝ → ℝ} {p : ℕ → ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (hM : ∀ t, |p t| ≤ M) (hK : ∀ b, |D b| ≤ K) (hV : D V = 0)
    (hmon : ∀ b, b * D b ≤ pm * D pm)
    (hR : HasSum (fun t => δ ^ t * p t *
      (D (commitCutoff δ V p (t + 1)) - D (commitCutoff δ V p t))) R) :
    R ≤ pm * D pm ∧
      HasSum (fun t => δ ^ t * (fun _ => pm) t * (D (commitCutoff δ V (fun _ => pm) (t + 1)) -
        D (commitCutoff δ V (fun _ => pm) t))) (pm * D pm) := by
  have hne : (1 - δ) ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · have hlim : Filter.Tendsto (commitPartialD δ V D p) Filter.atTop (nhds R) :=
      hR.tendsto_sum_nat
    have hbound : ∀ N, commitPartialD δ V D p N ≤
        pm * D pm * (1 - δ ^ N) + δ ^ N * (p N * (D (commitCutoff δ V p N) - D V)) := by
      intro N
      rw [commitPartialD_eq D h1]
      have hs : ∑ s ∈ Finset.range N, δ ^ s * commitCutoff δ V p (s + 1) *
          (D (commitCutoff δ V p (s + 1)) - D V) ≤
            ∑ s ∈ Finset.range N, δ ^ s * (pm * D pm) := by
        apply Finset.sum_le_sum
        intro s _
        rw [hV, sub_zero, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hmon _) (pow_nonneg h0 s)
      have hgeo : (1 - δ) * ∑ s ∈ Finset.range N, δ ^ s * (pm * D pm) =
          pm * D pm * (1 - δ ^ N) := by
        rw [← Finset.sum_mul, geom_sum_eq (by linarith : δ ≠ 1)]
        have hne2 : δ - 1 ≠ 0 := by linarith
        field_simp
        ring
      have := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ 1 - δ)
      rw [hgeo] at this
      linarith
    have hrem : Filter.Tendsto (fun N => δ ^ N * (p N * (D (commitCutoff δ V p N) - D V)))
        Filter.atTop (nhds 0) := by
      have hgeo := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (M * (2 * K))
      rw [zero_mul] at hgeo
      apply squeeze_zero_norm _ hgeo
      intro N
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 N), abs_mul]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 N)
      apply mul_le_mul (hM N) _ (abs_nonneg _) (le_trans (abs_nonneg _) (hM 0))
      calc |D (commitCutoff δ V p N) - D V| ≤ |D (commitCutoff δ V p N)| + |D V| := abs_sub _ _
        _ ≤ 2 * K := by linarith [hK (commitCutoff δ V p N), hK V]
    have hup : Filter.Tendsto (fun N => pm * D pm * (1 - δ ^ N) +
        δ ^ N * (p N * (D (commitCutoff δ V p N) - D V))) Filter.atTop (nhds (pm * D pm)) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_sub 1).const_mul (pm * D pm)
      have := this.add hrem
      simpa using this
    exact le_of_tendsto_of_tendsto' hlim hup hbound
  · have hterm : ∀ t, δ ^ t * (fun _ => pm) t * (D (commitCutoff δ V (fun _ => pm) (t + 1)) -
        D (commitCutoff δ V (fun _ => pm) t)) = if t = 0 then pm * D pm else 0 := by
      have hc : (pm - δ * pm) / (1 - δ) = pm := by field_simp
      intro t
      cases t with
      | zero => simp only [commitCutoff, pow_zero, ↓reduceIte, hc, hV]; ring
      | succ n => simp only [commitCutoff, Nat.succ_ne_zero, ↓reduceIte, hc]; ring
    rw [show (fun t => δ ^ t * (fun _ => pm) t * (D (commitCutoff δ V (fun _ => pm) (t + 1)) -
        D (commitCutoff δ V (fun _ => pm) t))) = fun t => if t = 0 then pm * D pm else 0 from
        funext hterm]
    exact hasSum_ite_eq 0 (pm * D pm)

/-- An instance of `exercise_1_9_no_haggling`'s hypotheses: valuations uniform on `[0, 1]`,
`D(b) = clamp01 (1 − b)`, top valuation `V = 1`, monopoly price `pᵐ = 1/2`. -/
theorem exercise_1_9_no_haggling_instance :
    (∀ b, |clamp01 (1 - b)| ≤ 1) ∧ clamp01 (1 - 1) = 0 ∧
      ∀ b, b * clamp01 (1 - b) ≤ 1 / 2 * clamp01 (1 - 1 / 2) := by
  refine ⟨fun b => ?_, clamp01_of_le_zero (by norm_num), fun b => ?_⟩
  · rw [abs_of_nonneg (clamp01_nonneg _)]; exact clamp01_le_one _
  · rw [clamp01_of_mem (x := 1 - 1 / 2) (by norm_num) (by norm_num)]
    rcases le_or_gt b 0 with hb | hb
    · have := mul_nonpos_of_nonpos_of_nonneg hb (clamp01_nonneg (1 - b))
      linarith
    · rcases le_or_gt 1 b with hb1 | hb1
      · rw [clamp01_of_le_zero (x := 1 - b) (by linarith)]; norm_num
      · rw [clamp01_of_mem (by linarith) (by linarith)]
        nlinarith [sq_nonneg (b - 1 / 2)]

/-! ### The appendix in the no-gap case -/

/-- **Claim** (Tirole, Appendix, p. 92, no-gap case). Along every stationary equilibrium in
which `β` is nondecreasing and `β(p) > p` for `p > 0` (the appendix's assumptions on the buyers'
rule), prices and cut-offs tend to `0` (the marginal cost) as `t → ∞`, for each fixed `δ < 1`.
-/
theorem claim_1_app_prices_vanish {F β W : ℝ → ℝ} {δ B : ℝ} {p b : ℕ → ℝ}
    (E : IsCoaseEquilibrium F β W δ B p b) (h1 : δ < 1) (hβ : Monotone β)
    (hβp : ∀ q, 0 < q → q < β q) :
    Filter.Tendsto p Filter.atTop (nhds 0) ∧ Filter.Tendsto b Filter.atTop (nhds 0) := by
  have hpa : Antitone p := coase_price_anti E h1
  have hp0 : ∀ t, 0 ≤ p t := E.p_nonneg
  have hb0 : ∀ t, 0 ≤ b t := fun t => by
    have h := E.b_anti (Nat.le_succ t)
    rw [E.next t] at h
    linarith [E.β_ge _ (hp0 t), hp0 t]
  have hpl := tendsto_atTop_ciInf hpa ⟨0, by rintro _ ⟨t, rfl⟩; exact hp0 t⟩
  have hbl := tendsto_atTop_ciInf E.b_anti ⟨0, by rintro _ ⟨t, rfl⟩; exact hb0 t⟩
  set P := ⨅ t, p t with hP
  set Kb := ⨅ t, b t with hKb
  have hpl1 : Filter.Tendsto (fun t => p (t + 1)) Filter.atTop (nhds P) :=
    hpl.comp (Filter.tendsto_add_atTop_nat 1)
  have hbl1 : Filter.Tendsto (fun t => b (t + 1)) Filter.atTop (nhds Kb) :=
    hbl.comp (Filter.tendsto_add_atTop_nat 1)
  have hlim1 : Filter.Tendsto (fun t => p t - p (t + 1)) Filter.atTop (nhds (P - P)) :=
    hpl.sub hpl1
  have hlim2 : Filter.Tendsto (fun t => p t - p (t + 1)) Filter.atTop
      (nhds ((1 - δ) * (Kb - P))) := by
    have := (hbl1.sub hpl1).const_mul (1 - δ)
    refine this.congr (fun t => ?_)
    exact (eq_A6 (E.indiff t)).symm
  have heq := tendsto_nhds_unique hlim1 hlim2
  have hKP : Kb = P := by
    have h1' : (1 - δ) ≠ 0 := by linarith
    have : (1 - δ) * (Kb - P) = 0 := by rw [← heq]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h1'
    · linarith
  have hP0 : 0 ≤ P := ge_of_tendsto hpl (Filter.Eventually.of_forall hp0)
  have hPz : P = 0 := by
    by_contra hne
    have hPpos : 0 < P := lt_of_le_of_ne hP0 (Ne.symm hne)
    have hle : β P ≤ Kb := by
      refine ge_of_tendsto hbl1 (Filter.Eventually.of_forall (fun t => ?_))
      rw [E.next t]
      exact hβ (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact hp0 s⟩ t)
    linarith [hβp P hPpos]
  rw [hPz] at hpl
  rw [hKP, hPz] at hbl
  exact ⟨hpl, hbl⟩

/-- The valuation distribution of the no-gap counterexample: half the buyers uniform on
`[0, 1]`, half with valuation `2`. -/
noncomputable def ngF (x : ℝ) : ℝ := clamp01 x / 2 + if 2 ≤ x then 1 / 2 else 0

/-- The buyers' rule of the no-gap counterexample (`K ≥ 2`, `p₀ = 1 − 1/K`): at `q ≤ 0`
everyone with valuation above `q` buys; at `0 < q ≤ p₀` only valuations above `1 + q` buy; above
`p₀` only valuations above `2 + (q − p₀)`. -/
noncomputable def ngBeta (K : ℕ) (q : ℝ) : ℝ :=
  if q ≤ 0 then q else if q ≤ 1 - 1 / (K : ℝ) then 1 + q else 2 + (q - (1 - 1 / (K : ℝ)))

/-- The prices of the counterexample: `pₜ = max(0, (K − 1 − t)/K)`, falling by `1/K` per period
from `1 − 1/K` to `0`. -/
noncomputable def ngPrice (K t : ℕ) : ℝ := max 0 (((K : ℝ) - 1 - t) / K)

/-- The cut-offs of the counterexample: `b₀ = 2`, `bₜ = 2 − t/K` for `0 < t < K`, `0` after. -/
noncomputable def ngCut (K t : ℕ) : ℝ := if t = 0 then 2 else if t < K then 2 - (t : ℝ) / K else 0

/-- The seller's value in the counterexample: `p₀/2` once the valuation-`2` buyers remain. -/
noncomputable def ngW (K : ℕ) (x : ℝ) : ℝ := if 2 ≤ x then (1 - 1 / (K : ℝ)) / 2 else 0

theorem ngF_low {x : ℝ} (h : x ≤ 0) : ngF x = 0 := by
  have h2 : ¬ (2 ≤ x) := by linarith
  unfold ngF; rw [clamp01_of_le_zero h]; simp only [h2, ↓reduceIte]; ring

theorem ngF_mid {x : ℝ} (h1 : 1 ≤ x) (h2 : x < 2) : ngF x = 1 / 2 := by
  have h3 : ¬ (2 ≤ x) := by linarith
  unfold ngF; rw [clamp01_of_one_le h1]; simp only [h3, ↓reduceIte]; ring

theorem ngF_high {x : ℝ} (h : 2 ≤ x) : ngF x = 1 := by
  unfold ngF; rw [clamp01_of_one_le (by linarith)]; simp only [h, ↓reduceIte]; ring

theorem ngF_le_half {x : ℝ} (h : x < 2) : ngF x ≤ 1 / 2 := by
  have h2 : ¬ (2 ≤ x) := by linarith
  unfold ngF; simp only [h2, ↓reduceIte]; linarith [clamp01_le_one x]

theorem ngPrice_of_lt {K t : ℕ} (hK : 0 < K) (ht : t < K) :
    ngPrice K t = ((K : ℝ) - 1 - t) / K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have : (t : ℝ) + 1 ≤ K := by exact_mod_cast ht
  unfold ngPrice
  exact max_eq_right (div_nonneg (by linarith) hKr.le)

theorem ngPrice_of_ge {K t : ℕ} (hK : 0 < K) (ht : K ≤ t + 1) : ngPrice K t = 0 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have : (K : ℝ) ≤ t + 1 := by exact_mod_cast ht
  unfold ngPrice
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hKr.le)

/-- **Counterexample** (Tirole, Appendix, pp. 91-92, no-gap case). For every `K ≥ 2` and
`δ = K/(K + 1)`, valuations half uniform on `[0, 1]` and half equal to `2` (`F(0) = 0`,
`F(b) > 0` for `b > 0`), the buyers' rule `ngBeta` (strictly increasing, `β(p) > p` for
`p > 0`), prices `max(0, (K − 1 − t)/K)` and value `ngW` form a stationary equilibrium in the
sense of `IsCoaseEquilibrium`, whose first price is `1 − 1/K ≥ 1/2`. -/
theorem coaseEq_nogap_slow {K : ℕ} (hK : 2 ≤ K) :
    IsCoaseEquilibrium ngF (ngBeta K) (ngW K) ((K : ℝ) / (K + 1)) 2 (ngPrice K) (ngCut K) ∧
      StrictMono (ngBeta K) ∧ (∀ q, 0 < q → q < ngBeta K q) ∧ ngF 0 = 0 ∧
      (∀ x, 0 < x → 0 < ngF x) ∧ 1 / 2 ≤ ngPrice K 0 := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : 0 < K := by omega
  have hKpos : (0 : ℝ) < K := by linarith
  set p0 : ℝ := 1 - 1 / (K : ℝ) with hp0
  have hinv : 0 < 1 / (K : ℝ) ∧ 1 / (K : ℝ) ≤ 1 / 2 := ⟨by positivity, by
    rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith⟩
  have hp0lo : 1 / 2 ≤ p0 := by linarith [hinv.2]
  have hp0hi : p0 < 1 := by linarith [hinv.1]
  have hδ0 : (0 : ℝ) ≤ (K : ℝ) / (K + 1) := by positivity
  have hδ1 : (K : ℝ) / (K + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hW0 : ∀ x, 0 ≤ ngW K x := fun x => by unfold ngW; split_ifs <;> linarith
  have hWlow : ∀ x, x < 2 → ngW K x = 0 := fun x hx => by
    have h2 : ¬ (2 ≤ x) := by linarith
    unfold ngW; simp only [h2, ↓reduceIte]
  have hp00 : ngPrice K 0 = p0 := by
    rw [ngPrice_of_lt hK0 hK0, hp0]; field_simp; ring
  have hcut_lt : ∀ t : ℕ, 0 < t → t < K → ngCut K t = 2 - (t : ℝ) / K := fun t h0 hlt => by
    have h1 : t ≠ 0 := by omega
    unfold ngCut; simp only [h1, hlt, ↓reduceIte]
  have hcut_ge : ∀ t : ℕ, K ≤ t → ngCut K t = 0 := fun t h => by
    have h1 : t ≠ 0 := by omega
    have h2 : ¬ t < K := by omega
    unfold ngCut; simp only [h1, h2, ↓reduceIte]
  have hcut_mid : ∀ t : ℕ, 0 < t → t < K → 1 < ngCut K t ∧ ngCut K t < 2 := fun t h0 hlt => by
    rw [hcut_lt t h0 hlt]
    have h1 : (1 : ℝ) ≤ t := by exact_mod_cast h0
    have h2 : (t : ℝ) + 1 ≤ K := by exact_mod_cast hlt
    constructor
    · have : (t : ℝ) / K < 1 := by rw [div_lt_one hKpos]; linarith
      linarith
    · have : 0 < (t : ℝ) / K := by positivity
      linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ngF_low le_rfl, ?_, ?_⟩
  · -- F monotone
    intro x y hxy
    unfold ngF
    have := clamp01_mono hxy
    split_ifs with h1 h2 <;> linarith
  · intro x; unfold ngF; have := clamp01_nonneg x; split_ifs <;> linarith
  · intro x; unfold ngF; have := clamp01_le_one x; split_ifs <;> linarith
  · -- Bellman
    intro x q hq
    unfold ngBeta at hq ⊢
    split_ifs at hq ⊢ with h1 h2
    · rw [ngF_low h1, hWlow q (by linarith)]
      have : 0 ≤ ngF x := by unfold ngF; have := clamp01_nonneg x; split_ifs <;> linarith
      nlinarith [hW0 x]
    · push Not at h1
      rw [ngF_mid (x := 1 + q) (by linarith) (by linarith), hWlow (1 + q) (by linarith)]
      rcases le_or_gt 2 x with hx | hx
      · rw [ngF_high hx]; unfold ngW; simp only [hx, ↓reduceIte]; nlinarith
      · rw [hWlow x hx]; nlinarith [ngF_le_half hx]
    · push Not at h1 h2
      have hx : 2 ≤ x := by linarith
      have hβ2 : 2 ≤ 2 + (q - (1 - 1 / (K : ℝ))) := by linarith
      rw [ngF_high hx, ngF_high hβ2]
      unfold ngW; simp only [hx, hβ2, ↓reduceIte]
      nlinarith
  · -- the path attains W
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hb1 := hcut_mid 1 one_pos (by omega)
      rw [show ngCut K 0 = 2 by simp [ngCut], ngF_high le_rfl,
        ngF_mid hb1.1.le hb1.2, hWlow _ hb1.2, hp00]
      unfold ngW; simp only [le_refl, ↓reduceIte]; ring
    · have hbt : ngCut K t < 2 := by
        rcases lt_or_ge t K with h | h
        · exact (hcut_mid t ht h).2
        · rw [hcut_ge t h]; norm_num
      have hbt1 : ngCut K (t + 1) < 2 := by
        rcases lt_or_ge (t + 1) K with h | h
        · exact (hcut_mid (t + 1) (by omega) h).2
        · rw [hcut_ge (t + 1) h]; norm_num
      rw [hWlow _ hbt, hWlow _ hbt1]
      rcases lt_or_ge (t + 1) K with h | h
      · have m1 := hcut_mid t ht (by omega)
        have m2 := hcut_mid (t + 1) (by omega) h
        rw [ngF_mid m1.1.le m1.2, ngF_mid m2.1.le m2.2]; ring
      · rw [ngPrice_of_ge hK0 h]; ring
  · -- next
    intro t
    rcases lt_or_ge (t + 1) K with h | h
    · rw [hcut_lt (t + 1) (by omega) h, ngPrice_of_lt hK0 (by omega)]
      have hpos : 0 < ((K : ℝ) - 1 - t) / K := by
        have : (t : ℝ) + 1 < K := by exact_mod_cast h
        exact div_pos (by linarith) hKpos
      have hle : ((K : ℝ) - 1 - t) / K ≤ 1 - 1 / (K : ℝ) := by
        rw [div_le_iff₀ hKpos]; field_simp; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
      have hn : ¬ (((K : ℝ) - 1 - t) / K ≤ 0) := by linarith
      unfold ngBeta
      simp only [hn, hle, ↓reduceIte]
      push_cast
      field_simp
      ring
    · rw [hcut_ge (t + 1) h, ngPrice_of_ge hK0 h]
      simp [ngBeta]
  · -- (A4)
    intro t
    rcases lt_or_ge (t + 1) K with h | h
    · rw [hcut_lt (t + 1) (by omega) h, ngPrice_of_lt hK0 (by omega),
        ngPrice_of_lt hK0 (by omega)]
      push_cast
      field_simp
      ring
    · rw [hcut_ge (t + 1) h, ngPrice_of_ge hK0 h, ngPrice_of_ge hK0 (by omega)]
      ring
  · -- cut-offs fall
    apply antitone_nat_of_succ_le
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [show ngCut K 0 = 2 by simp [ngCut]]
      exact (hcut_mid 1 one_pos (by omega)).2.le
    · rcases lt_or_ge (t + 1) K with h | h
      · rw [hcut_lt (t + 1) (by omega) h, hcut_lt t ht (by omega)]
        push_cast
        have : (0 : ℝ) < 1 / K := hinv.1
        rw [add_div]
        linarith
      · rw [hcut_ge (t + 1) h]
        rcases lt_or_ge t K with h' | h'
        · exact (zero_lt_one.trans (hcut_mid t ht h').1).le
        · rw [hcut_ge t h']
  · intro x y hxy; unfold ngW; split_ifs with h1 h2 <;> linarith
  · intro t; exact le_max_left _ _
  · intro t
    unfold ngCut
    split_ifs
    · exact le_rfl
    · have : 0 ≤ (t : ℝ) / K := by positivity
      linarith
    · norm_num
  · intro q hq
    unfold ngBeta
    split_ifs <;> linarith
  · -- strictly increasing
    intro x y hxy
    unfold ngBeta
    split_ifs <;> linarith
  · intro q hq
    unfold ngBeta
    split_ifs <;> linarith
  · intro x hx
    unfold ngF
    have : 0 < clamp01 x := by
      unfold clamp01
      exact lt_max_of_lt_right (lt_min hx one_pos)
    split_ifs <;> linarith
  · rw [hp00]; exact hp0lo

/-- **Correction** (Tirole, Appendix, p. 92: "The end of the 'proof' of the Coase conjecture is
then routine"), no-gap case. The appendix's assumptions do not imply that the first price tends
to `0`: for every `r > 0` it is false that for each `η > 0` all stationary equilibria (in the
sense of `IsCoaseEquilibrium`, with `β` strictly increasing, `β(p) > p` for `p > 0`, `F(0) = 0`
and `F(b) > 0` for `b > 0`, valuations in `[0, 2]`) with period length `Δ` small enough have
`p₀ ≤ η`. Missing is the buyers' optimality after every price, off the equilibrium path, used by
Gul, Sonnenschein and Wilson. -/
theorem claim_1_app_nogap_counterexample {r : ℝ} (hr : 0 < r) :
    ¬ ∀ η > 0, ∃ Δ₀ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ → ∀ (F β W : ℝ → ℝ) (p b : ℕ → ℝ),
      IsCoaseEquilibrium F β W (Real.exp (-(r * Δ))) 2 p b → StrictMono β →
      (∀ q, 0 < q → q < β q) → F 0 = 0 → (∀ x, 0 < x → 0 < F x) → p 0 ≤ η := by
  intro h
  obtain ⟨Δ₀, hΔ₀, hall⟩ := h (1 / 4) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 + 1 / (r * Δ₀))
  have hrΔ : 0 < r * Δ₀ := mul_pos hr hΔ₀
  have hKr : (2 : ℝ) < K := by
    have : 0 < 1 / (r * Δ₀) := by positivity
    linarith
  have hK2 : 2 ≤ K := by exact_mod_cast hKr.le
  have hKpos : (0 : ℝ) < K := by linarith
  have hq : 1 < ((K : ℝ) + 1) / K := by rw [one_lt_div hKpos]; linarith
  set Δ := Real.log (((K : ℝ) + 1) / K) / r with hΔ
  have hlog : 0 < Real.log (((K : ℝ) + 1) / K) := Real.log_pos hq
  have hΔpos : 0 < Δ := div_pos hlog hr
  have hΔlt : Δ < Δ₀ := by
    rw [hΔ, div_lt_iff₀ hr]
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < ((K : ℝ) + 1) / K)
    have h2 : ((K : ℝ) + 1) / K - 1 = 1 / K := by field_simp; ring
    have h3 : 1 / (K : ℝ) < r * Δ₀ := by
      rw [div_lt_iff₀ hKpos]
      have : 1 / (r * Δ₀) < K := by linarith
      rw [div_lt_iff₀ hrΔ] at this
      linarith
    linarith
  have hδ : Real.exp (-(r * Δ)) = (K : ℝ) / (K + 1) := by
    rw [hΔ, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log (by linarith)]
    field_simp
  obtain ⟨E, hmono, hgt, hF0, hFpos, hp0⟩ := coaseEq_nogap_slow hK2
  have := hall Δ hΔpos hΔlt ngF (ngBeta K) (ngW K) (ngPrice K) (ngCut K) (hδ ▸ E) hmono hgt
    hF0 hFpos
  linarith

/-! ### Footnote 38: non-anonymous leasing in two periods (§1.5.2.1's model) -/

/-- Period 2, past lessees (valuations in `[v, 1]`): the optimal revenue from renting to them,
`v(1 − v)` if `v ≥ 1/2` (rent `v`, all of them rent) and `1/4` otherwise (rent `1/2`). -/
noncomputable def naLesseeValue (v : ℝ) : ℝ := if 1 / 2 ≤ v then v * (1 - v) else 1 / 4

/-- Period 2, the rent charged to past lessees: `max(v, 1/2)`. -/
noncomputable def naLesseeRent (v : ℝ) : ℝ := max v (1 / 2)

/-- Period 1, the rent at which the cut-off consumer is `v`: `a₁ = v(1 − δ/2)`. -/
noncomputable def naFirstRent (δ v : ℝ) : ℝ := v * (1 - δ / 2)

/-- The non-anonymous leasing profit with first-period cut-off `v`:
`a₁(1 − v) + δ[lessee revenue + v²/4]` (past lessees and newcomers priced separately). -/
noncomputable def naLeaseProfit (δ v : ℝ) : ℝ :=
  naFirstRent δ v * (1 - v) + δ * (naLesseeValue v + v ^ 2 / 4)

/-- A consumer with per-period valuation `w` who leases in period 1 (and is then identified as a
past lessee): `(w − a₁) + δ max(0, w − max(v, 1/2))`. -/
noncomputable def naLeaseSurplus (δ v w : ℝ) : ℝ :=
  (w - naFirstRent δ v) + δ * max 0 (w - naLesseeRent v)

/-- A consumer who waits and rents in period 2 as a newcomer at `v/2`: `δ max(0, w − v/2)`. -/
noncomputable def naWaitSurplus (δ v w : ℝ) : ℝ := δ * max 0 (w - v / 2)

/-- **Footnote 38** (Tirole, p. 84), period 2 with past lessees. Facing the consumers with
valuations in `[v, 1]` (`v ≤ 1`), any rent `r ≥ 0` earns `r(1 − max(r, v))` at most
`naLesseeValue v`, attained at `naLesseeRent v`. -/
theorem naLease_lessee_opt {v : ℝ} (hv1 : v ≤ 1) :
    (∀ r, 0 ≤ r → r * (1 - max r v) ≤ naLesseeValue v) ∧
      naLesseeRent v * (1 - max (naLesseeRent v) v) = naLesseeValue v := by
  unfold naLesseeValue naLesseeRent
  by_cases hv : 1 / 2 ≤ v
  · simp only [hv, ↓reduceIte, max_eq_left hv, max_self]
    refine ⟨fun r hr => ?_, trivial⟩
    rcases le_or_gt r v with hrv | hrv
    · rw [max_eq_right hrv]; nlinarith
    · rw [max_eq_left hrv.le]; nlinarith
  · push Not at hv
    simp only [show ¬ (1 / 2 ≤ v) by linarith, ↓reduceIte, max_eq_right hv.le,
      max_eq_left hv.le]
    refine ⟨fun r hr => ?_, by norm_num⟩
    have := le_max_left r v
    nlinarith [sq_nonneg (r - 1 / 2)]

/-- **Footnote 38** (Tirole, p. 84), period 2 with newcomers (valuations in `[0, v]`): any rent
earns `r(v − r) ≤ v²/4`, attained at `v/2`. -/
theorem naLease_newcomer_opt (v : ℝ) :
    (∀ r, r * (v - r) ≤ v ^ 2 / 4) ∧ v / 2 * (v - v / 2) = v ^ 2 / 4 :=
  ⟨fun r => by nlinarith [sq_nonneg (r - v / 2)], by ring⟩

/-- **Footnote 38** (Tirole, p. 84), period 1. With period-2 rents `max(v, 1/2)` to past lessees
and `v/2` to newcomers and the first-period rent `a₁ = v(1 − δ/2)`, exactly the consumers with
valuation at least `v` lease in period 1: they weakly prefer leasing, those below strictly
prefer waiting, and `v` is indifferent. -/
theorem naLease_cutoff {δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hv0 : 0 < v) :
    (∀ w, v ≤ w → naWaitSurplus δ v w ≤ naLeaseSurplus δ v w) ∧
      (∀ w, w < v → naLeaseSurplus δ v w < naWaitSurplus δ v w) ∧
      naLeaseSurplus δ v v = naWaitSurplus δ v v := by
  unfold naWaitSurplus naLeaseSurplus naFirstRent naLesseeRent
  refine ⟨fun w hw => ?_, fun w hw => ?_, ?_⟩
  · rw [max_eq_right (by linarith : 0 ≤ w - v / 2)]
    have := le_max_left 0 (w - max v (1 / 2))
    nlinarith
  · rw [max_eq_left (by linarith [le_max_left v (1 / 2)] : w - max v (1 / 2) ≤ 0)]
    rcases le_or_gt (v / 2) w with hw2 | hw2
    · rw [max_eq_right (by linarith : 0 ≤ w - v / 2)]
      nlinarith
    · rw [max_eq_left (by linarith : w - v / 2 ≤ 0)]
      nlinarith
  · rw [max_eq_left (by linarith [le_max_left v (1 / 2)] : v - max v (1 / 2) ≤ 0),
      max_eq_right (by linarith : 0 ≤ v - v / 2)]
    ring

/-- With cut-off `v ≥ 1/2`, the non-anonymous leasing profit equals the selling profit with the
same first-period output `1 − v` (Tirole, p. 82, `sellProfit`). -/
theorem naLeaseProfit_eq_sell {δ v : ℝ} (hv : 1 / 2 ≤ v) :
    naLeaseProfit δ v = sellProfit δ (1 - v) := by
  unfold naLeaseProfit naFirstRent naLesseeValue sellProfit
  simp only [hv, ↓reduceIte]
  ring

/-- **Footnote 38** (Tirole, p. 84: "in the absence of buyer anonymity the monopolist does even
worse when leasing than when selling: `Πˡ < Πˢ`"), two periods. In §1.5.2.1's model
(per-period valuations uniform on `[0, 1]`, `0 < δ ≤ 1`), the non-anonymous leasing profit is at
most the selling profit `Πˢ` for every first-period cut-off, and equals it at the cut-off
`(2 + δ)/(4 + δ)`: the best non-anonymous leasing profit is exactly `Πˢ`. In two periods the
strict inequality fails (correction 18); it is Hart and Tirole's longer-horizon result. -/
theorem footnote_1_38 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ v, 0 ≤ v → v ≤ 1 → naLeaseProfit δ v ≤ sellProfit δ (2 / (4 + δ))) ∧
      naLeaseProfit δ ((2 + δ) / (4 + δ)) = sellProfit δ (2 / (4 + δ)) := by
  have hmax := (claim_1_5_2_1_d hδ0).1
  have h4 : 0 < 4 + δ := by linarith
  refine ⟨fun v hv0 hv1 => ?_, ?_⟩
  · by_cases hv : 1 / 2 ≤ v
    · rw [naLeaseProfit_eq_sell hv]; exact hmax _
    · push Not at hv
      refine le_trans ?_ (hmax (1 / 2))
      unfold naLeaseProfit naFirstRent naLesseeValue sellProfit
      simp only [show ¬ (1 / 2 ≤ v) by linarith, ↓reduceIte]
      have h1 : 0 ≤ (1 - δ / 2) * (1 / 2 - v) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have h2 : 0 ≤ δ * (1 / 16 - v ^ 2 / 4) := mul_nonneg hδ0.le (by nlinarith)
      nlinarith
  · have hv : 1 / 2 ≤ (2 + δ) / (4 + δ) := by
      rw [div_le_div_iff₀ (by norm_num) h4]; linarith
    rw [naLeaseProfit_eq_sell hv]
    congr 1
    field_simp
    ring

end TIO.Monopoly
