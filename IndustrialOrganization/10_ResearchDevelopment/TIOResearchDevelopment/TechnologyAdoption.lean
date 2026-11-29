/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOResearchDevelopment.ValueOfInnovation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strategic adoption of new technologies

Tirole, §10.5 (pp. 401-404): §10.5.1 Imitation-Deterring Innovation: Preemption and Diffusion,
§10.5.2 Quick Imitation and Delayed Joint Adoption, Figure 10.1, footnotes 31-37, Exercises 10.7
and 10.8 and their Answers (pp. 417-418).

* **§10.5.1 (continuous time).** The leader's payoff `L(t) = [V − C(t)]e^{−rt}` (`taLeader`),
  bridged to Ch 8's present values and to §10.1's nondrastic Bertrand innovator
  (`claim_10_5_model`: `V = (c̄ − c̲)D(c̄)/r`; imitation never pays by the Bertrand paradox of
  Ch 5). Existence and uniqueness of the preemption date `t^c` with `V = C(t^c)`
  (`claim_10_5_a`), the shape of Figure 10.1 (`figure_10_1`), vulnerability of any later date to
  preemption and rent equalisation only at `t^c` (`claim_10_5_b`), Posner's two postulates
  (`claim_10_5_c`), the proprietary date `t^m` with the first-order condition
  `r(V − C(t^m)) = |C'(t^m)|` as the unique global maximiser (`claim_10_5_d`), and
  `V > C(t^m)`, `t^m > t^c` (`claim_10_5_e`). Cost hypotheses `TaCost` (`C' < 0`, `C'` strictly
  increasing and continuous) with the instance `C(t) = C₀e^{−at}` (`ta_exp_cost`,
  `figure_10_1_instance`, with closed forms for `t^c` and `t^m`).
* **§10.5.2 (discrete time).** The adoption game with flow `Π` (`P`), leader bonus `a`, follower
  loss `b` (Tirole: `a = b = 1`), discount factor `1/(1 + r)` and payoffs as discounted sums
  (`taPay`); subgame perfection of stationary Markov profiles (`TaSymSPE`). Immediate reaction
  (`claim_10_5_f`), the Pareto-inferior preemptive equilibrium (`claim_10_5_g`), the
  Pareto-superior delayed-adoption equilibrium and the necessity of `C > 1` (`claim_10_5_h`),
  footnote 36 (commitment: adopting at date 0 is strictly dominant and the unique equilibrium),
  and the proprietary benchmark (`claim_10_5_i`).
* **Exercise 10.7.** Vertical quality bonuses in Ch 7's linear city (`taQProfit₁`, `taQProfit₂`,
  bridged to Ch 7's `lcgProfit`), unique Nash equilibria with 0, 1, 2 adopters on the whole
  region `Δs̄/3 < t`, industry profit `t + (Δs̄)²/(9t)` with one adopter (the Answer's
  `(Δs̄)²/3t` is a misprint, `answer_10_7_printed_false`), the exact follower incentive and a
  counterexample to its positivity under the printed assumption, the late-adoption equilibria
  under the precise conditions, and instantaneous proprietary adoption.
* **Exercise 10.8.** (i) the efficiency effect; (ii) the follower dates and the faster second
  (`exercise_10_8_ii`, strict only if `Π₁ᵈ > 0`); (v) an incumbent whose profit does not depend
  on its own adoption never adopts. (iv) Leader/follower payoffs up to `T₂ᶠ` (`ta8L₁`, `ta8F₁`,
  `ta8L₂`, `ta8F₂`) and the decomposition of the gap between the two firms' gains from leading
  (`exercise_10_8_iv_gap`): as printed (iv) is false, the entrant preempts when `Π₁ᵈ > 0` and
  the efficiency effect binds (`exercise_10_8_iv_entrant_first`, `exercise_10_8_iv_printed_false`);
  with `Π₁ᵈ = 0` and a strict efficiency effect the incumbent preempts at the entrant's
  indifference date (`exercise_10_8_iv`, `exercise_10_8_iv_instance`).

Departures (see the corrections file): `V = (c̄ − c̲)/r` normalises `D(c̄) = 1`; the existence of
`t^c` needs `C(T) < V` for some `T`; the continuous-time equilibrium (fn 35) is not formalised;
in §10.5.2 deviations are summarised by adoption dates (against a Markov rival with deterministic
play this is all a pure strategy determines); in Exercise 10.7 the Answer's sum is corrected,
`C < Δs̄(1 + r)/3r` is only a first-order condition for following, and the delayed-adoption
equilibrium needs `C` above the leader's one-period gain; Exercise 10.8 (iv) is corrected as
above (preemption dates as first indifference dates `Lᵢ = Fᵢ` on `[0, T₂ᶠ]`).
-/

namespace TIO.ResearchDevelopment

open TIO.EntryAccommodationExit

/-! ### §10.5.1 The leader's payoff (Figure 10.1, p. 402) -/

/-- The leader's payoff `L(t) = [V − C(t)]e^{−rt}` of Figure 10.1 (Tirole, p. 402): adoption at
`t` at cost `C(t)` of an innovation worth `V` (in date-`t` money) when the rival never imitates. -/
noncomputable def taLeader (r V : ℝ) (C : ℝ → ℝ) (t : ℝ) : ℝ := (V - C t) * Real.exp (-r * t)

/-- `φ(t) = −C'(t) − r(V − C(t))`, so that `L'(t) = φ(t)e^{−rt}` (Tirole, p. 403). -/
def taPhi (r V : ℝ) (C C' : ℝ → ℝ) (t : ℝ) : ℝ := -C' t - r * (V - C t)

/-- Tirole's adoption-cost hypotheses on the dates `t ≥ 0` (p. 402): `C` has derivative `C'`,
`C' < 0`, and `C'' > 0` in the form "`C'` strictly increasing" (with `C'` continuous). -/
structure TaCost (C C' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ t, 0 ≤ t → HasDerivAt C (C' t) t
  neg : ∀ t, 0 ≤ t → C' t < 0
  mono : StrictMonoOn C' (Set.Ici 0)
  cont : ContinuousOn C' (Set.Ici 0)

theorem ta_cost_cont {C C' : ℝ → ℝ} (h : TaCost C C') : ContinuousOn C (Set.Ici 0) :=
  fun t ht => (h.hasDeriv t ht).continuousAt.continuousWithinAt

theorem ta_cost_anti {C C' : ℝ → ℝ} (h : TaCost C C') : StrictAntiOn C (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) (ta_cost_cont h)
  intro x hx
  rw [interior_Ici] at hx
  rw [(h.hasDeriv x (le_of_lt hx)).deriv]
  exact h.neg x (le_of_lt hx)

theorem ta_leader_hasDerivAt {r V : ℝ} {C : ℝ → ℝ} {c' t : ℝ} (h : HasDerivAt C c' t) :
    HasDerivAt (taLeader r V C) ((-c' - r * (V - C t)) * Real.exp (-r * t)) t := by
  have h1 : HasDerivAt (fun s => -r * s) (-r) t := by
    simpa using (hasDerivAt_id t).const_mul (-r)
  have h2 := ((hasDerivAt_const t V).sub h).mul h1.exp
  change HasDerivAt (fun s => (V - C s) * Real.exp (-r * s)) _ t
  convert h2 using 1
  simp only [Pi.sub_apply]
  ring

theorem ta_phi_anti {r V : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r) :
    StrictAntiOn (taPhi r V C C') (Set.Ici 0) := by
  intro x hx y hy hxy
  have h1 := h.mono hx hy hxy
  have h2 := ta_cost_anti h hx hy hxy
  unfold taPhi
  nlinarith

theorem ta_phi_cont {r V : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') :
    ContinuousOn (taPhi r V C C') (Set.Ici 0) := by
  unfold taPhi
  exact h.cont.neg.sub (continuousOn_const.mul (continuousOn_const.sub (ta_cost_cont h)))

/-- A root `t^m ≥ 0` of `φ` is the strict global maximiser of `L` on the dates `t ≥ 0`: `L`
strictly increases on `[0, t^m]` and strictly decreases on `[t^m, ∞)`. -/
theorem ta_max_of_root {r V : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r) {tm : ℝ}
    (htm : 0 ≤ tm) (hroot : taPhi r V C C' tm = 0) :
    ∀ t, 0 ≤ t → t ≠ tm → taLeader r V C t < taLeader r V C tm := by
  have hcont : ContinuousOn (taLeader r V C) (Set.Ici 0) := fun t ht =>
    (ta_leader_hasDerivAt (r := r) (V := V) (h.hasDeriv t ht)).continuousAt.continuousWithinAt
  have hup : StrictMonoOn (taLeader r V C) (Set.Icc 0 tm) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 tm) (hcont.mono Set.Icc_subset_Ici_self)
    intro x hx
    rw [interior_Icc] at hx
    rw [(ta_leader_hasDerivAt (r := r) (V := V) (h.hasDeriv x hx.1.le)).deriv]
    have : 0 < taPhi r V C C' x := by
      rw [← hroot]
      exact ta_phi_anti h hr (Set.mem_Ici.2 hx.1.le) (Set.mem_Ici.2 htm) hx.2
    exact mul_pos this (Real.exp_pos _)
  have hdown : StrictAntiOn (taLeader r V C) (Set.Ici tm) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici tm) (hcont.mono (Set.Ici_subset_Ici.2 htm))
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := htm.trans (le_of_lt hx)
    rw [(ta_leader_hasDerivAt (r := r) (V := V) (h.hasDeriv x hx0)).deriv]
    have : taPhi r V C C' x < 0 := by
      rw [← hroot]
      exact ta_phi_anti h hr (Set.mem_Ici.2 htm) (Set.mem_Ici.2 hx0) hx
    exact mul_neg_of_neg_of_pos this (Real.exp_pos _)
  intro t ht hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hup ⟨ht, hlt.le⟩ ⟨htm, le_rfl⟩ hlt
  · exact hdown (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hgt.le) hgt

/-! ### §10.5.1 The model and the preemption date (pp. 402-403) -/

open TIO.ShortRunPriceCompetition in
/-- **Model** (Tirole, §10.5.1, p. 402). Homogeneous-good Bertrand duopoly, unit cost `c̄`;
adoption lowers the adopter's cost to `c̲ < c̄`; the innovation is nondrastic (`c̄ ≤ pᵐ(c̲)`).
The sole adopter charges `c̄` and earns `(c̄ − c̲)D(c̄)` per unit of time (§10.1's `Πᶜ`), so
`V = Vᶜ = (c̄ − c̲)D(c̄)/r` and the leader's payoff from adopting at `t` is the present value of
that flow from `t` on minus the discounted cost, `L(t) = [V − C(t)]e^{−rt}` (Figure 10.1). Imitation
never occurs: once both have adopted, the unique Bertrand equilibrium at the common cost `c̲` is
`p₁ = p₂ = c̲` with zero profit (Ch 5's Bertrand paradox), so imitating at any date at a positive
cost gives a negative payoff, below the follower's `F = 0`. -/
theorem claim_10_5_model {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} (hT : IsTiroleDemand D)
    {cl ch : ℝ} (hnd : ch ≤ pm cl) (hDl : 0 < D cl) (C : ℝ → ℝ) :
    viCompProfit D pm cl ch = (ch - cl) * D ch ∧
      viValueComp r D pm cl ch = (ch - cl) * D ch / r ∧
      (∀ t, pvTail r t (viCompProfit D pm cl ch) - C t * Real.exp (-r * t) =
        taLeader r (viValueComp r D pm cl ch) C t) ∧
      (∀ p₁ p₂, IsBertrandEqm D cl cl p₁ p₂ ↔ p₁ = cl ∧ p₂ = cl) ∧
      MWG.MarketPower.mbProfit D cl cl cl = 0 ∧
      ∀ s, 0 < C s → pvTail r s (MWG.MarketPower.mbProfit D cl cl cl) -
        C s * Real.exp (-r * s) < 0 := by
  have hc : viCompProfit D pm cl ch = (ch - cl) * D ch := by
    rw [viCompProfit, viCompPrice, min_eq_left hnd]
  obtain ⟨b1, b2, b3⟩ := bertrand_paradox hT hDl
  refine ⟨hc, by rw [viValueComp, hc], fun t => ?_, fun p₁ p₂ => ⟨b2 p₁ p₂, ?_⟩, b3,
    fun s hs => ?_⟩
  · rw [pvTail_eq hr, taLeader, viValueComp]
    field_simp
  · rintro ⟨rfl, rfl⟩; exact b1
  · rw [b3, pvTail_eq hr, zero_mul, zero_div, zero_sub, neg_neg_iff_pos]
    exact mul_pos hs (Real.exp_pos _)

/-- **Claim** (Tirole, §10.5.1, p. 402). The equilibrium date of adoption `t^c` is given by
`V = C(t^c)`. Precise version: if `C` is continuous and strictly decreasing on the dates
`t ≥ 0`, `C(0) > V` ("no firm wants to adopt at date 0") and `C(T) < V` at some date `T` (a
hypothesis the text leaves implicit), then `t^c` exists, is positive and is unique. -/
theorem claim_10_5_a {C : ℝ → ℝ} {V : ℝ} (hc : ContinuousOn C (Set.Ici 0))
    (hanti : StrictAntiOn C (Set.Ici 0)) (h0 : V < C 0) {T : ℝ} (hT : 0 ≤ T) (hTV : C T < V) :
    ∃ tc, 0 < tc ∧ C tc = V ∧ ∀ s, 0 ≤ s → C s = V → s = tc := by
  have hmem : V ∈ Set.Ioo (C T) (C 0) := ⟨hTV, h0⟩
  obtain ⟨tc, htc, heq⟩ := intermediate_value_Ioo' hT (hc.mono Set.Icc_subset_Ici_self) hmem
  exact ⟨tc, htc.1, heq, fun s hs hsV =>
    hanti.injOn (Set.mem_Ici.2 hs) (Set.mem_Ici.2 htc.1.le) (hsV.trans heq.symm)⟩

/-- **Figure 10.1** (Tirole, p. 402). With `C` strictly decreasing and nonnegative on `t ≥ 0`
and `C(t^c) = V`: the leader's payoff `L` is negative before `t^c`, zero at `t^c`, positive
after it, and tends to `0` (from above) as `t → ∞`; the follower's payoff is `F = 0`. (The
maximum at `t^m` is `claim_10_5_d`.) -/
theorem figure_10_1 {r V : ℝ} {C : ℝ → ℝ} (hr : 0 < r) (hanti : StrictAntiOn C (Set.Ici 0))
    (hnn : ∀ t, 0 ≤ t → 0 ≤ C t) {tc : ℝ} (htc : 0 ≤ tc) (hV : C tc = V) :
    (∀ t, 0 ≤ t → t < tc → taLeader r V C t < 0) ∧ taLeader r V C tc = 0 ∧
      (∀ t, tc < t → 0 < taLeader r V C t) ∧
      Filter.Tendsto (taLeader r V C) Filter.atTop (nhds 0) := by
  refine ⟨fun t ht hlt => ?_, by rw [taLeader, hV, sub_self, zero_mul], fun t hlt => ?_, ?_⟩
  · have := hanti (Set.mem_Ici.2 ht) (Set.mem_Ici.2 htc) hlt
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  · have := hanti (Set.mem_Ici.2 htc) (Set.mem_Ici.2 (htc.trans hlt.le)) hlt
    exact mul_pos (by linarith) (Real.exp_pos _)
  · have he : Filter.Tendsto (fun t => Real.exp (-r * t)) Filter.atTop (nhds 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop hr Filter.tendsto_id)
      refine this.congr (fun t => ?_)
      simp [Function.comp, neg_mul]
    have hK : Filter.Tendsto (fun t => (|V| + C 0) * Real.exp (-r * t)) Filter.atTop
        (nhds 0) := by
      simpa using he.const_mul (|V| + C 0)
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    have hC0 : C t ≤ C 0 := hanti.antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    have hCt := hnn t ht
    rw [taLeader, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have : |V - C t| ≤ |V| + C 0 := by
      calc |V - C t| ≤ |V| + |C t| := abs_sub _ _
        _ ≤ |V| + C 0 := by rw [abs_of_nonneg hCt]; linarith
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

/-- **Claim** (Tirole, §10.5.1, pp. 402-403; Dasgupta-Stiglitz). If firm 1 plans to adopt at
`t̄ > t^c`, firm 2 does better adopting slightly earlier: every date `s ∈ (t^c, t̄]` gives it
`L(s) > 0 = F(t̄)`, so any proposed equilibrium date `t̄ > t^c` is vulnerable to preemption. A
date `t̄ < t^c` gives the adopter `L(t̄) < 0`, less than never adopting. Hence `t^c` is the only
date at which the leader's payoff equals the follower's (`L(t) = F(t) = 0` iff `t = t^c`). -/
theorem claim_10_5_b {r V : ℝ} {C : ℝ → ℝ} (hanti : StrictAntiOn C (Set.Ici 0)) {tc : ℝ}
    (htc : 0 ≤ tc) (hV : C tc = V) :
    (∀ tbar, tc < tbar → ∀ s, tc < s → s ≤ tbar → 0 < taLeader r V C s) ∧
      (∀ tbar, 0 ≤ tbar → tbar < tc → taLeader r V C tbar < 0) ∧
      ∀ t, 0 ≤ t → (taLeader r V C t = 0 ↔ t = tc) := by
  refine ⟨fun _ _ s hs _ => ?_, fun t ht hlt => ?_, fun t ht => ⟨fun h0 => ?_, ?_⟩⟩
  · have := hanti (Set.mem_Ici.2 htc) (Set.mem_Ici.2 (htc.trans hs.le)) hs
    exact mul_pos (by linarith) (Real.exp_pos _)
  · have := hanti (Set.mem_Ici.2 ht) (Set.mem_Ici.2 htc) hlt
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  · rw [taLeader] at h0
    have hv : V - C t = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h (Real.exp_pos _).ne'
    exact hanti.injOn (Set.mem_Ici.2 ht) (Set.mem_Ici.2 htc) (by linarith)
  · rintro rfl; rw [taLeader, hV, sub_self, zero_mul]

/-- **Claim, Posner's postulates** (Tirole, §10.5.1, p. 403). At the preemption date `t^c`
(`C(t^c) = Vᶜ`, nondrastic innovation): (1) the monopoly rent is totally dissipated, the first
adopter's discounted adoption cost equals the discounted subsequent monopoly profit,
`C(t^c)e^{−rt^c} = ∫_{t^c}^∞ Πᶜe^{−rs}ds`, so its net payoff is `L(t^c) = 0`; (2) the dissipation
is socially wasteful: the consumer price stays `c̄`, so consumers gain nothing and the net social
gain of the innovation is the leader's net payoff, `0`. -/
theorem claim_10_5_c {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} {cl ch : ℝ} (hnd : ch ≤ pm cl)
    {C : ℝ → ℝ} {tc : ℝ} (hV : C tc = viValueComp r D pm cl ch) :
    C tc * Real.exp (-r * tc) = pvTail r tc (viCompProfit D pm cl ch) ∧
      taLeader r (viValueComp r D pm cl ch) C tc = 0 ∧ viCompPrice pm cl ch = ch := by
  refine ⟨?_, by rw [taLeader, hV, sub_self, zero_mul], min_eq_left hnd⟩
  rw [pvTail_eq hr, hV, viValueComp]
  ring

/-- **Remark** (Tirole, §10.5.1, p. 403). "The second postulate would not be satisfied if the
innovation were drastic": then the sole adopter's price `pᵐ(c̲)` is below `c̄`, so consumers
gain. -/
theorem claim_10_5_c_drastic {pm : ℝ → ℝ} {cl ch : ℝ} (hd : pm cl < ch) :
    viCompPrice pm cl ch = pm cl ∧ viCompPrice pm cl ch < ch := by
  rw [viCompPrice, min_eq_right hd.le]
  exact ⟨rfl, hd⟩

/-- **Claim** (Tirole, §10.5.1, p. 403). A proprietary technology is adopted at the date `t^m`
maximising `[V − C(t)]e^{−rt}`, characterised by the first-order condition
`r(V − C(t^m)) = |C'(t^m)|`. Precise version: under `TaCost` with `C(0) > V`, and
`|C'(T)| < r(V − C(T))` at some date `T` (the cost eventually low and flat), `t^m > 0` exists, is
the unique root of the first-order condition, and is the strict global maximiser over `t ≥ 0`. -/
theorem claim_10_5_d {r V : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r) (h0 : V < C 0)
    {T : ℝ} (hT : 0 ≤ T) (hTφ : |C' T| < r * (V - C T)) :
    ∃ tm, 0 < tm ∧ r * (V - C tm) = |C' tm| ∧
      (∀ t, 0 ≤ t → t ≠ tm → taLeader r V C t < taLeader r V C tm) ∧
      ∀ s, 0 ≤ s → r * (V - C s) = |C' s| → s = tm := by
  have habs : ∀ s, 0 ≤ s → |C' s| = -C' s := fun s hs => abs_of_neg (h.neg s hs)
  have hφ0 : 0 < taPhi r V C C' 0 := by
    have := h.neg 0 le_rfl
    unfold taPhi; nlinarith
  have hφT : taPhi r V C C' T < 0 := by
    rw [habs T hT] at hTφ; unfold taPhi; linarith
  have hmem : (0 : ℝ) ∈ Set.Ioo (taPhi r V C C' T) (taPhi r V C C' 0) := ⟨hφT, hφ0⟩
  obtain ⟨tm, htm, hroot⟩ :=
    intermediate_value_Ioo' hT ((ta_phi_cont h).mono Set.Icc_subset_Ici_self) hmem
  have hfoc : ∀ s, 0 ≤ s → (r * (V - C s) = |C' s| ↔ taPhi r V C C' s = 0) := by
    intro s hs; rw [habs s hs]; unfold taPhi; constructor <;> intro h <;> linarith
  refine ⟨tm, htm.1, (hfoc tm htm.1.le).2 hroot, ta_max_of_root h hr htm.1.le hroot,
    fun s hs hsf => ?_⟩
  exact (ta_phi_anti h hr).injOn (Set.mem_Ici.2 hs) (Set.mem_Ici.2 htm.1.le)
    (((hfoc s hs).1 hsf).trans hroot.symm)

/-- **Claim** (Tirole, §10.5.1, p. 403). At `t^m`, `V > C(t^m)` (since `|C'(t^m)| > 0`), which
implies `t^m > t^c`: *the innovation is adopted later when it is proprietary.* -/
theorem claim_10_5_e {r V : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r) {tm tc : ℝ}
    (htm : 0 ≤ tm) (hfoc : r * (V - C tm) = |C' tm|) (htc : 0 ≤ tc) (hV : C tc = V) :
    C tm < V ∧ tc < tm := by
  have hpos : 0 < |C' tm| := abs_pos.2 (h.neg tm htm).ne
  have hlt : C tm < V := by
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨hlt, ?_⟩
  by_contra hcon
  push Not at hcon
  have := (ta_cost_anti h).antitoneOn (Set.mem_Ici.2 htm) (Set.mem_Ici.2 htc) hcon
  linarith

/-- The exponential adoption cost `C(t) = C₀e^{−at}` satisfies `TaCost`. -/
theorem ta_exp_cost {C0 a : ℝ} (hC0 : 0 < C0) (ha : 0 < a) :
    TaCost (fun t => C0 * Real.exp (-a * t)) (fun t => -a * C0 * Real.exp (-a * t)) := by
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun x _ y _ hxy => ?_, ?_⟩
  · have h1 : HasDerivAt (fun s => -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    convert h1.exp.const_mul C0 using 1
    ring
  · have : 0 < a * C0 * Real.exp (-a * t) := by positivity
    linarith
  · have he : Real.exp (-a * y) < Real.exp (-a * x) := Real.exp_lt_exp.2 (by nlinarith)
    have : a * C0 * Real.exp (-a * y) < a * C0 * Real.exp (-a * x) :=
      mul_lt_mul_of_pos_left he (by positivity)
    linarith
  · exact (by fun_prop : Continuous fun t => -a * C0 * Real.exp (-a * t)).continuousOn

/-- **Figure 10.1, an instance** (Tirole, pp. 402-403). With `C(t) = C₀e^{−at}`,
`0 < V < C₀`, `a, r > 0`: `t^c = ln(C₀/V)/a > 0`, `t^m = ln((a + r)C₀/(rV))/a` satisfies the
first-order condition, is the strict global maximiser of `L`, and `t^c < t^m`. -/
theorem figure_10_1_instance {C0 V a r : ℝ} (hV : 0 < V) (hVC : V < C0) (ha : 0 < a)
    (hr : 0 < r) :
    let C : ℝ → ℝ := fun t => C0 * Real.exp (-a * t)
    let C' : ℝ → ℝ := fun t => -a * C0 * Real.exp (-a * t)
    let tc := Real.log (C0 / V) / a
    let tm := Real.log ((a + r) * C0 / (r * V)) / a
    C tc = V ∧ 0 < tc ∧ r * (V - C tm) = |C' tm| ∧ tc < tm ∧
      ∀ t, 0 ≤ t → t ≠ tm → taLeader r V C t < taLeader r V C tm := by
  intro C C' tc tm
  have hC0 : 0 < C0 := hV.trans hVC
  have hcost := ta_exp_cost hC0 ha
  have hX : 0 < (a + r) * C0 / (r * V) := by positivity
  have hexp : ∀ x, 0 < x → Real.exp (-a * (Real.log x / a)) = x⁻¹ := by
    intro x hx
    rw [show -a * (Real.log x / a) = -Real.log x by field_simp, Real.exp_neg, Real.exp_log hx]
  have htcV : C tc = V := by
    change C0 * Real.exp (-a * (Real.log (C0 / V) / a)) = V
    rw [hexp _ (div_pos hC0 hV)]; field_simp
  have htc : 0 < tc := div_pos (Real.log_pos ((one_lt_div hV).2 hVC)) ha
  have htm0 : 0 < tm := by
    refine div_pos (Real.log_pos ?_) ha
    rw [one_lt_div (by positivity)]
    nlinarith
  have hEm : Real.exp (-a * tm) = r * V / ((a + r) * C0) := by
    change Real.exp (-a * (Real.log ((a + r) * C0 / (r * V)) / a)) = _
    rw [hexp _ hX, inv_div]
  have hroot : taPhi r V C C' tm = 0 := by
    change -(-a * C0 * Real.exp (-a * tm)) - r * (V - C0 * Real.exp (-a * tm)) = 0
    rw [hEm]; field_simp; ring
  have hfoc : r * (V - C tm) = |C' tm| := by
    rw [abs_of_neg (hcost.neg tm htm0.le)]
    unfold taPhi at hroot; linarith
  exact ⟨htcV, htc, hfoc, (claim_10_5_e hcost hr htm0.le hfoc htc.le htcV).2,
    ta_max_of_root hcost hr htm0.le hroot⟩

/-! ### §10.5.2 The discrete-time adoption game (pp. 403-404) -/

/-- The discount factor `δ = 1/(1 + r)` for the per-period interest rate `r`. -/
noncomputable def taDelta (r : ℝ) : ℝ := 1 / (1 + r)

/-- Indicator that a firm with adoption date `s` (`none`: never) has adopted by date `k`. -/
noncomputable def taInd (s : Option ℕ) (k : ℕ) : ℝ := s.elim 0 (fun n => if n ≤ k then 1 else 0)

/-- The discount weight `δˢ` of an adoption date `s` (`0` for never). -/
noncomputable def taW (δ : ℝ) (s : Option ℕ) : ℝ := s.elim 0 (fun n => δ ^ n)

/-- Firm `i`'s flow profit at date `k` when it adopts at `sᵢ` and its rival at `sⱼ`: `Π` if
neither or both have adopted, `Π + a` if only `i` has, `Π − b` if only the rival has (Tirole,
p. 403: `a = b = 1`). -/
noncomputable def taFlow (P a b : ℝ) (si sj : Option ℕ) (k : ℕ) : ℝ :=
  P + a * (taInd si k * (1 - taInd sj k)) - b * (taInd sj k * (1 - taInd si k))

/-- Firm `i`'s payoff `∑ₖ δᵏ(flow at k) − Cδ^{sᵢ}`, flows counted from date `0` (so a constant
flow `Π` is worth `((1 + r)/r)Π`) and the adoption cost `C` paid at the adoption date. -/
noncomputable def taPay (δ P a b C : ℝ) (si sj : Option ℕ) : ℝ :=
  ∑' k, δ ^ k * taFlow P a b si sj k - C * taW δ si

theorem ta_delta_pos {r : ℝ} (hr : 0 < r) : 0 < taDelta r := by
  unfold taDelta; positivity

theorem ta_delta_lt_one {r : ℝ} (hr : 0 < r) : taDelta r < 1 := by
  unfold taDelta; rw [div_lt_one (by linarith)]; linarith

theorem ta_div_one_sub {r : ℝ} (hr : 0 < r) (x : ℝ) :
    x / (1 - taDelta r) = x * (1 + r) / r := by
  unfold taDelta
  have h1 : (1 + r) ≠ 0 := by positivity
  rw [one_sub_div h1, add_sub_cancel_left]
  field_simp

theorem taInd_none (k : ℕ) : taInd none k = 0 := rfl

theorem taInd_some (n k : ℕ) : taInd (some n) k = if n ≤ k then 1 else 0 := rfl

theorem taInd_nonneg (s : Option ℕ) (k : ℕ) : 0 ≤ taInd s k := by
  cases s with
  | none => exact le_rfl
  | some n => rw [taInd_some]; split_ifs <;> norm_num

theorem taInd_le_one (s : Option ℕ) (k : ℕ) : taInd s k ≤ 1 := by
  cases s with
  | none => rw [taInd_none]; norm_num
  | some n => rw [taInd_some]; split_ifs <;> norm_num

theorem ta_summable_ind {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (s : Option ℕ) :
    Summable fun k => δ ^ k * taInd s k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg h0 k) (taInd_nonneg s k))
    (fun k => ?_) (summable_geometric_of_lt_one h0 h1)
  calc δ ^ k * taInd s k ≤ δ ^ k * 1 :=
        mul_le_mul_of_nonneg_left (taInd_le_one s k) (pow_nonneg h0 k)
    _ = δ ^ k := mul_one _

/-- `∑ₖ δᵏ·1[s ≤ k] = δˢ/(1 − δ)`. -/
theorem ta_tsum_ind {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (s : Option ℕ) :
    ∑' k, δ ^ k * taInd s k = taW δ s / (1 - δ) := by
  cases s with
  | none => simp [taInd_none, taW]
  | some n =>
    have hs := ta_summable_ind h0 h1 (some n)
    rw [← hs.sum_add_tsum_nat_add n]
    have hz : ∑ i ∈ Finset.range n, δ ^ i * taInd (some n) i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have : ¬ n ≤ i := by have := Finset.mem_range.1 hi; omega
      simp [taInd_some, this]
    have hsh : ∀ i, δ ^ (i + n) * taInd (some n) (i + n) = δ ^ n * δ ^ i := by
      intro i
      have h : n ≤ i + n := by omega
      simp only [taInd_some, h, ↓reduceIte, pow_add]
      ring
    rw [hz, zero_add, tsum_congr hsh, tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
    simp [taW, div_eq_mul_inv]

theorem ta_tsum_geom {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (x : ℝ) :
    ∑' k : ℕ, x * δ ^ k = x / (1 - δ) := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv]

theorem taW_some_zero (δ : ℝ) : taW δ (some 0) = 1 := by simp [taW]

/-- `δˢ < 1` for every date other than `0` (including never). -/
theorem taW_lt_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {s : Option ℕ} (hs : s ≠ some 0) :
    taW δ s < 1 := by
  cases s with
  | none => simp [taW]
  | some n =>
    have hn : n ≠ 0 := fun h => hs (by rw [h])
    exact pow_lt_one₀ h0 h1 hn

/-- **Payoff, rival already adopted** (the follower's subgame): adopting at `s` gives
`(Π − b)/(1 − δ) + δˢ(b/(1 − δ) − C)`. -/
theorem ta_pay_follow {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a b C : ℝ) (s : Option ℕ) :
    taPay δ P a b C s (some 0) = (P - b) / (1 - δ) + taW δ s * (b / (1 - δ) - C) := by
  have hfl : ∀ k, δ ^ k * taFlow P a b s (some 0) k =
      (P - b) * δ ^ k + b * (δ ^ k * taInd s k) := by
    intro k
    simp only [taFlow, taInd_some, Nat.zero_le, ↓reduceIte]
    ring
  have hA := (summable_geometric_of_lt_one h0 h1).mul_left (P - b)
  have hB := (ta_summable_ind h0 h1 s).mul_left b
  rw [taPay, tsum_congr hfl, hA.tsum_add hB, ta_tsum_geom h0 h1, tsum_mul_left,
    ta_tsum_ind h0 h1]
  ring

/-- **Payoff, rival never adopts** (proprietary benchmark): `Π/(1 − δ) + δˢ(a/(1 − δ) − C)`. -/
theorem ta_pay_sole {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a b C : ℝ) (s : Option ℕ) :
    taPay δ P a b C s none = P / (1 - δ) + taW δ s * (a / (1 - δ) - C) := by
  have hfl : ∀ k, δ ^ k * taFlow P a b s none k = P * δ ^ k + a * (δ ^ k * taInd s k) := by
    intro k
    rw [taFlow, taInd_none]
    ring
  have hA := (summable_geometric_of_lt_one h0 h1).mul_left P
  have hB := (ta_summable_ind h0 h1 s).mul_left a
  rw [taPay, tsum_congr hfl, hA.tsum_add hB, ta_tsum_geom h0 h1, tsum_mul_left,
    ta_tsum_ind h0 h1]
  ring

/-- **Payoff, immediate imitation**: adopting at `n` when the rival adopts at `n + 1` gives
`Π/(1 − δ) + δⁿ(a − C)`. -/
theorem ta_pay_imitated {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a b C : ℝ) (n : ℕ) :
    taPay δ P a b C (some n) (some (n + 1)) = P / (1 - δ) + δ ^ n * (a - C) := by
  have hfl : ∀ k, δ ^ k * taFlow P a b (some n) (some (n + 1)) k =
      P * δ ^ k + (if k = n then a * δ ^ n else 0) := by
    intro k
    rw [taFlow, taInd_some, taInd_some]
    rcases lt_trichotomy k n with hk | hk | hk
    · have e1 : ¬ n ≤ k := by omega
      have e2 : ¬ n + 1 ≤ k := by omega
      have e3 : k ≠ n := by omega
      simp only [e1, e2, e3, ↓reduceIte]; ring
    · subst hk
      have e2 : ¬ k + 1 ≤ k := by omega
      simp only [le_refl, e2, ↓reduceIte]; ring
    · have e1 : n ≤ k := by omega
      have e2 : n + 1 ≤ k := by omega
      have e3 : k ≠ n := by omega
      simp only [e1, e2, e3, ↓reduceIte]; ring
  have hA := (summable_geometric_of_lt_one h0 h1).mul_left P
  have hB : Summable fun k : ℕ => if k = n then a * δ ^ n else 0 :=
    (hasSum_ite_eq n (a * δ ^ n)).summable
  rw [taPay, tsum_congr hfl, hA.tsum_add hB, ta_tsum_geom h0 h1, tsum_ite_eq]
  simp only [taW, Option.elim]
  ring

/-- **Payoff, nobody adopts**: `Π/(1 − δ)`. -/
theorem ta_pay_never {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a b C : ℝ) :
    taPay δ P a b C none none = P / (1 - δ) := by
  rw [ta_pay_sole h0 h1]; simp [taW]

/-- **Payoff, symmetric gains** (`a = b`): `Π/(1 − δ) + a(δ^{sᵢ} − δ^{sⱼ})/(1 − δ) − Cδ^{sᵢ}`. -/
theorem ta_pay_sym {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a C : ℝ) (si sj : Option ℕ) :
    taPay δ P a a C si sj =
      P / (1 - δ) + a * (taW δ si - taW δ sj) / (1 - δ) - C * taW δ si := by
  have hfl : ∀ k, δ ^ k * taFlow P a a si sj k =
      P * δ ^ k + a * (δ ^ k * taInd si k) - a * (δ ^ k * taInd sj k) := by
    intro k; rw [taFlow]; ring
  have hA := (summable_geometric_of_lt_one h0 h1).mul_left P
  have hB := (ta_summable_ind h0 h1 si).mul_left a
  have hC := (ta_summable_ind h0 h1 sj).mul_left a
  rw [taPay, tsum_congr hfl, (hA.add hB).tsum_sub hC, hA.tsum_add hB, ta_tsum_geom h0 h1,
    tsum_mul_left, tsum_mul_left, ta_tsum_ind h0 h1, ta_tsum_ind h0 h1]
  ring

/-- In the follower's subgame, adopting at once is the unique optimum iff
`C < b/(1 − δ)`; it is an optimum (weakly) whenever `C ≤ b/(1 − δ)`. -/
theorem ta_follow_opt {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a b C : ℝ)
    (hC : C < b / (1 - δ)) (s : Option ℕ) (hs : s ≠ some 0) :
    taPay δ P a b C s (some 0) < taPay δ P a b C (some 0) (some 0) := by
  rw [ta_pay_follow h0 h1, ta_pay_follow h0 h1, taW_some_zero]
  have := taW_lt_one h0 h1 hs
  nlinarith

/-! #### Stationary Markov profiles and subgame perfection -/

/-- The rival's adoption date, in a subgame that starts with neither firm adopted, when it uses
the stationary rule `ρ` (`ρ x = true`: adopt now, given whether the other firm has adopted
before; Tirole p. 403) and firm `i` adopts at `s`: `0` if `ρ false`, else `s + 1` if `ρ true`
(it observes `i`'s adoption one period later), else never. -/
noncomputable def taResp (ρ : Bool → Bool) (s : Option ℕ) : Option ℕ :=
  if ρ false then some 0 else if ρ true then s.map (· + 1) else none

/-- A firm's adoption date under `ρ` in a subgame starting with neither adopted, when both use
`ρ`. -/
noncomputable def taOwn (ρ : Bool → Bool) : Option ℕ := if ρ false then some 0 else none

/-- A firm's adoption date under `ρ` in a subgame where the rival has already adopted. -/
noncomputable def taFollowDate (ρ : Bool → Bool) : Option ℕ := if ρ true then some 0 else none

/-- **Subgame perfection** (Tirole, p. 403, "perfect equilibria") of the symmetric stationary
Markov profile in which both firms use `ρ`. Up to the firms' names there are two kinds of
subgames with a decision left (the others are trivial or symmetric): the rival has already
adopted, or neither has. Against a Markov rival, play is deterministic and depends only on
`i`'s own adoption date, so a deviation by `i` (any pure strategy) is summarised by the date `s`
at which it adopts in the subgame; the profile is subgame perfect iff no date `s` beats the
prescribed one in either kind of subgame. Payoffs are discounted to the start of the subgame. -/
def TaSymSPE (δ P a b C : ℝ) (ρ : Bool → Bool) : Prop :=
  (∀ s, taPay δ P a b C s (some 0) ≤ taPay δ P a b C (taFollowDate ρ) (some 0)) ∧
    ∀ s, taPay δ P a b C s (taResp ρ s) ≤ taPay δ P a b C (taOwn ρ) (taResp ρ (taOwn ρ))

/-- The preemptive rule: adopt at every date (if not yet adopted), whatever the rival did. -/
def taPreempt : Bool → Bool := fun _ => true

/-- The delayed-adoption rule: adopt only if the rival has adopted before. -/
def taDelay : Bool → Bool := fun x => x

/-- The preemptive profile is subgame perfect when `C < b(1 + r)/r`; each firm adopts at date
`0` and earns `((1 + r)/r)Π − C`. -/
theorem ta_preempt_spe {r : ℝ} (hr : 0 < r) (P a b C : ℝ) (hC : C < b * (1 + r) / r) :
    TaSymSPE (taDelta r) P a b C taPreempt ∧ taOwn taPreempt = some 0 ∧
      taPay (taDelta r) P a b C (some 0) (taResp taPreempt (some 0)) =
        (1 + r) / r * P - C := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  have hC' : C < b / (1 - taDelta r) := by rw [ta_div_one_sub hr]; exact hC
  have hresp : ∀ s, taResp taPreempt s = some 0 := fun s => by simp [taResp, taPreempt]
  have hown : taOwn taPreempt = some 0 := by simp [taOwn, taPreempt]
  have hfd : taFollowDate taPreempt = some 0 := by simp [taFollowDate, taPreempt]
  have hopt : ∀ s, taPay (taDelta r) P a b C s (some 0) ≤
      taPay (taDelta r) P a b C (some 0) (some 0) := fun s => by
    by_cases hs : s = some 0
    · rw [hs]
    · exact (ta_follow_opt h0 h1 P a b C hC' s hs).le
  refine ⟨⟨fun s => by rw [hfd]; exact hopt s, fun s => by rw [hresp, hown, hresp]; exact hopt s⟩,
    hown, ?_⟩
  rw [hresp, ta_pay_follow h0 h1, taW_some_zero, ta_div_one_sub hr, ta_div_one_sub hr]
  field_simp
  ring

/-- The delayed-adoption profile is subgame perfect when `a < C < b(1 + r)/r`; nobody ever
adopts and each firm earns `((1 + r)/r)Π`. -/
theorem ta_delay_spe {r : ℝ} (hr : 0 < r) (P a b C : ℝ) (ha : a < C)
    (hC : C < b * (1 + r) / r) :
    TaSymSPE (taDelta r) P a b C taDelay ∧ taOwn taDelay = none ∧
      taPay (taDelta r) P a b C none (taResp taDelay none) = (1 + r) / r * P := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  have hC' : C < b / (1 - taDelta r) := by rw [ta_div_one_sub hr]; exact hC
  have hresp : ∀ s, taResp taDelay s = s.map (· + 1) := fun s => by simp [taResp, taDelay]
  have hown : taOwn taDelay = none := by simp [taOwn, taDelay]
  have hfd : taFollowDate taDelay = some 0 := by simp [taFollowDate, taDelay]
  have hnever : taPay (taDelta r) P a b C none none = (1 + r) / r * P := by
    rw [ta_pay_never h0 h1, ta_div_one_sub hr]; ring
  refine ⟨⟨fun s => ?_, fun s => ?_⟩, hown, by rw [hresp]; exact hnever⟩
  · rw [hfd]
    by_cases hs : s = some 0
    · rw [hs]
    · exact (ta_follow_opt h0 h1 P a b C hC' s hs).le
  · rw [hown, hresp, hresp]
    cases s with
    | none => exact le_rfl
    | some n =>
      simp only [Option.map_some, Option.map_none]
      rw [ta_pay_imitated h0 h1, ta_pay_never h0 h1]
      have : 0 ≤ taDelta r ^ n := pow_nonneg h0 n
      nlinarith

/-- The delayed-adoption profile is not subgame perfect when `C < a`: adopting at once pays. -/
theorem ta_delay_not_spe {r : ℝ} (hr : 0 < r) (P a b C : ℝ) (hC : C < a) :
    ¬ TaSymSPE (taDelta r) P a b C taDelay := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  rintro ⟨-, h2⟩
  have := h2 (some 0)
  simp only [taResp, taOwn, taDelay, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    Option.map_none] at this
  rw [ta_pay_imitated h0 h1, ta_pay_never h0 h1, pow_zero] at this
  linarith

/-- **Claim** (Tirole, §10.5.2, p. 403). Reaction is always immediate: once the rival has
adopted, adopting at the next date is the follower's unique optimum, because the flow profit
from adoption, `1`, exceeds the interest on the adoption cost, `Cr/(1 + r)`, i.e.
`C < (1 + r)/r`. -/
theorem claim_10_5_f {r : ℝ} (hr : 0 < r) (P C : ℝ) :
    (C * r / (1 + r) < 1 ↔ C < (1 + r) / r) ∧
      (C < (1 + r) / r → ∀ s, s ≠ some 0 →
        taPay (taDelta r) P 1 1 C s (some 0) < taPay (taDelta r) P 1 1 C (some 0) (some 0)) := by
  have h1r : 0 < 1 + r := by linarith
  refine ⟨?_, fun hC s hs => ?_⟩
  · rw [div_lt_one h1r, lt_div_iff₀ hr]
  · exact ta_follow_opt (ta_delta_pos hr).le (ta_delta_lt_one hr) P 1 1 C
      (by rw [ta_div_one_sub hr, one_mul]; linarith) s hs

/-- **Claim, the Pareto-inferior (preemptive) equilibrium** (Tirole, §10.5.2, p. 403). With
`1 < C < (1 + r)/r`: each firm adopting at every date (whatever its rival did) is a perfect
equilibrium; each firm adopts at date `0` with payoff `((1 + r)/r)Π − C < ((1 + r)/r)Π`, so the
firms are made worse off by the innovation ("super" rent dissipation). -/
theorem claim_10_5_g {r : ℝ} (hr : 0 < r) (P C : ℝ) (hC1 : 1 < C) (hC : C < (1 + r) / r) :
    TaSymSPE (taDelta r) P 1 1 C taPreempt ∧ taOwn taPreempt = some 0 ∧
      taPay (taDelta r) P 1 1 C (some 0) (taResp taPreempt (some 0)) = (1 + r) / r * P - C ∧
      (1 + r) / r * P - C < (1 + r) / r * P := by
  obtain ⟨h1, h2, h3⟩ := ta_preempt_spe hr P 1 1 C (by rw [one_mul]; exact hC)
  exact ⟨h1, h2, h3, by linarith⟩

/-- **Claim, the Pareto-superior (delayed-adoption) equilibrium** (Tirole, §10.5.2, p. 403).
With `1 < C < (1 + r)/r`: each firm adopting only if its rival adopted before is a perfect
equilibrium; adoption never takes place and each firm earns `((1 + r)/r)Π` (no super rent
dissipation), more than in the preemptive equilibrium. "This is an equilibrium because
`C > 1`": with `C < 1` it is not. -/
theorem claim_10_5_h {r : ℝ} (hr : 0 < r) (P C : ℝ) (hC1 : 1 < C) (hC : C < (1 + r) / r) :
    TaSymSPE (taDelta r) P 1 1 C taDelay ∧ taOwn taDelay = none ∧
      taPay (taDelta r) P 1 1 C none (taResp taDelay none) = (1 + r) / r * P ∧
      taPay (taDelta r) P 1 1 C (some 0) (taResp taPreempt (some 0)) <
        taPay (taDelta r) P 1 1 C none (taResp taDelay none) ∧
      (C < 1 → ¬ TaSymSPE (taDelta r) P 1 1 C taDelay) := by
  obtain ⟨h1, h2, h3⟩ := ta_delay_spe hr P 1 1 C hC1 (by rw [one_mul]; exact hC)
  obtain ⟨-, -, h4⟩ := ta_preempt_spe hr P 1 1 C (by rw [one_mul]; exact hC)
  exact ⟨h1, h2, h3, by rw [h3, h4]; linarith, fun h => ta_delay_not_spe hr P 1 1 C h⟩

open TIO.ShortRunPriceCompetition in
/-- **Footnote 36** (Tirole, pp. 403-404). If the firms committed at date `0` to adoption dates
(or never observed each other's), each firm's payoff depends only on the two dates; with
`C < (1 + r)/r`, adopting at date `0` is a strictly dominant strategy (the extra flow profit
exceeds the interest saved by delaying), so the unique equilibrium is the preemptive outcome. -/
theorem footnote_10_36 {r : ℝ} (hr : 0 < r) (P C : ℝ) (hC : C < (1 + r) / r) :
    (∀ sj si, si ≠ some 0 →
      taPay (taDelta r) P 1 1 C si sj < taPay (taDelta r) P 1 1 C (some 0) sj) ∧
      ∀ si sj, IsNashPair (taPay (taDelta r) P 1 1 C) (taPay (taDelta r) P 1 1 C) si sj ↔
        si = some 0 ∧ sj = some 0 := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  have hK : 0 < 1 / (1 - taDelta r) - C := by rw [ta_div_one_sub hr, one_mul]; linarith
  have hdom : ∀ sj si, si ≠ some 0 →
      taPay (taDelta r) P 1 1 C si sj < taPay (taDelta r) P 1 1 C (some 0) sj := by
    intro sj si hs
    rw [ta_pay_sym h0 h1, ta_pay_sym h0 h1, taW_some_zero]
    have hw := taW_lt_one h0 h1 hs
    have e : ∀ w, P / (1 - taDelta r) + 1 * (w - taW (taDelta r) sj) / (1 - taDelta r) - C * w =
        P / (1 - taDelta r) - taW (taDelta r) sj / (1 - taDelta r) +
          w * (1 / (1 - taDelta r) - C) := fun w => by ring
    rw [e, e]
    nlinarith
  have hweak : ∀ sj si, taPay (taDelta r) P 1 1 C si sj ≤
      taPay (taDelta r) P 1 1 C (some 0) sj := fun sj si => by
    by_cases hs : si = some 0
    · rw [hs]
    · exact (hdom sj si hs).le
  refine ⟨hdom, fun si sj => ⟨fun ⟨n1, n2⟩ => ⟨?_, ?_⟩, ?_⟩⟩
  · by_contra hs; exact absurd (n1 (some 0)) (not_le.2 (hdom sj si hs))
  · by_contra hs; exact absurd (n2 (some 0)) (not_le.2 (hdom si sj hs))
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun b => hweak _ b, fun b => hweak _ b⟩

/-- **Claim** (Tirole, §10.5.2, p. 404). In the example a proprietary innovation (the rival can
never adopt) is adopted immediately: with `C < (1 + r)/r`, adopting at date `0` is the unique
optimum of the sole adopter. The duopoly, coordinating on the delayed-adoption equilibrium,
never adopts, so it adopts more slowly than a proprietor would. -/
theorem claim_10_5_i {r : ℝ} (hr : 0 < r) (P C : ℝ) (hC : C < (1 + r) / r) :
    (∀ s, s ≠ some 0 →
      taPay (taDelta r) P 1 1 C s none < taPay (taDelta r) P 1 1 C (some 0) none) ∧
      taOwn taDelay = none := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  refine ⟨fun s hs => ?_, by simp [taOwn, taDelay]⟩
  rw [ta_pay_sole h0 h1, ta_pay_sole h0 h1, taW_some_zero]
  have hK : 0 < 1 / (1 - taDelta r) - C := by rw [ta_div_one_sub hr, one_mul]; linarith
  have := taW_lt_one h0 h1 hs
  nlinarith

/-! ### Exercise 10.7: a product innovation in the linear city (p. 404, Answer pp. 417-418) -/

open TIO.ProductDifferentiation in
/-- In an equilibrium of Ch 7's covered-market price game (`lcgProfit`) in which both firms have
room (`p_b + K_a − c > 0` and `p_a + K_b − c > 0`), firm `a`'s price is its interior best
response `(p_b + K_a + c)/2`. -/
theorem ta_eqm_br {T Ka Kb c pa pb : ℝ} (hT : 0 < T) (hsum : Ka + Kb = 2 * T)
    (hua : 0 < pb + Ka - c) (hub : 0 < pa + Kb - c)
    (ha : ∀ x, lcgProfit T Ka c x pb ≤ lcgProfit T Ka c pa pb)
    (hb : ∀ x, lcgProfit T Kb c x pa ≤ lcgProfit T Kb c pb pa) : pa = (pb + Ka + c) / 2 := by
  have hPb : 0 < lcgProfit T Kb c pb pa := (lcg_pos hT hub).trans_le (hb _)
  have hDb : pb + Ka - 2 * T < pa := by
    by_contra hle
    push Not at hle
    rw [lcg_high hT (by linarith)] at hPb
    exact lt_irrefl _ hPb
  rcases le_or_gt (pb + Ka - c) (4 * T) with h4 | h4
  · by_contra hne
    linarith [(lcg_br_interior hT hua.le h4).2.2 hua pa hne, ha ((pb + Ka + c) / 2)]
  · exact absurd (ha (pb + Ka - 2 * T))
      (not_le.2 ((lcg_br_high hT h4).2 pa (by intro h; linarith)))

open TIO.ProductDifferentiation TIO.ShortRunPriceCompetition in
/-- **The covered-market price game with an asymmetric advantage.** Ch 7's `lcg_nash_iff`
extended from `K₁, K₂ > 0` to `K₁ > 0`, `K₂ > −2T` (`K₁ + K₂ = 2T`): the unique Nash
equilibrium is `p₁ = c + (2K₁ + K₂)/3`, `p₂ = c + (K₁ + 2K₂)/3`. -/
theorem ta_lcg_nash_iff {T K₁ K₂ c : ℝ} (hT : 0 < T) (hK₁ : 0 < K₁) (hK₂ : -(2 * T) < K₂)
    (hsum : K₁ + K₂ = 2 * T) (p₁ p₂ : ℝ) :
    IsNashPair (lcgProfit T K₁ c) (lcgProfit T K₂ c) p₁ p₂ ↔
      p₁ = c + (2 * K₁ + K₂) / 3 ∧ p₂ = c + (K₁ + 2 * K₂) / 3 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hu1 := lcg_eqm_u_pos hT hK₁ hsum h1 h2
    have hu2 : 0 < p₁ + K₂ - c := by
      rcases le_or_gt (p₂ + K₁ - c) (4 * T) with h4 | h4
      · have hp1 : p₁ = (p₂ + K₁ + c) / 2 := by
          by_contra hne
          linarith [(lcg_br_interior hT hu1.le h4).2.2 hu1 p₁ hne, h1 ((p₂ + K₁ + c) / 2)]
        by_contra hle
        push Not at hle
        rw [hp1] at hle
        have hD : 0 < clamp01 ((p₁ + K₂ - p₂) / (2 * T)) :=
          clamp01_pos (div_pos (by rw [hp1]; linarith) (by positivity))
        have hneg : lcgProfit T K₂ c p₂ p₁ < 0 := mul_neg_of_neg_of_pos (by linarith) hD
        have := h2 c
        rw [lcg_at_cost] at this
        linarith
      · have hp1 : p₁ = p₂ + K₁ - 2 * T := by
          by_contra hne
          exact absurd (h1 (p₂ + K₁ - 2 * T)) (not_le.2 ((lcg_br_high hT h4).2 p₁ hne))
        rw [hp1]; linarith
    have e1 := ta_eqm_br hT hsum hu1 hu2 h1 h2
    have e2 := ta_eqm_br hT (by linarith) hu2 hu1 h2 h1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have h := (lcg_br_interior (K := K₁) (c := c) (q := c + (K₁ + 2 * K₂) / 3) hT
        (by linarith) (by linarith)).2.1 x
      rwa [show (c + (K₁ + 2 * K₂) / 3 + K₁ + c) / 2 = c + (2 * K₁ + K₂) / 3 by ring] at h
    · have h := (lcg_br_interior (K := K₂) (c := c) (q := c + (2 * K₁ + K₂) / 3) hT
        (by linarith) (by linarith)).2.1 x
      rwa [show (c + (2 * K₁ + K₂) / 3 + K₂ + c) / 2 = c + (K₁ + 2 * K₂) / 3 by ring] at h

open TIO.ProductDifferentiation in
/-- Firm 1's profit in Exercise 10.7 (Tirole, p. 404): firms at the two extremes of the city,
linear transport cost `t`, unit cost `c`, covered market, and quality bonuses `q₁`, `q₂` (`Δs̄` for
an adopter, `0` otherwise). A consumer at `x` buys from firm 1 iff
`(s̄ + q₁) − p₁ − tx ≥ (s̄ + q₂) − p₂ − t(1 − x)`, i.e. iff the generalized cost with the
quality-adjusted price `p₁ − q₁` is lowest at firm 1. -/
noncomputable def taQProfit₁ (t c q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  (p₁ - c) * coveredDemand (linCost t (p₁ - q₁) 0) (linCost t (p₂ - q₂) 1)

open TIO.ProductDifferentiation in
/-- Firm 2's profit in Exercise 10.7 (own price first). -/
noncomputable def taQProfit₂ (t c q₁ q₂ p₂ p₁ : ℝ) : ℝ :=
  (p₂ - c) * coveredDemand (linCost t (p₂ - q₂) 1) (linCost t (p₁ - q₁) 0)

open TIO.ProductDifferentiation in
/-- Linear costs, stores at the extremes: the covered-market demands are
`clamp((Q − P + t)/2t)` and `clamp((P − Q + t)/2t)` (from Ch 7). -/
theorem ta_lin_demand {t : ℝ} (ht : 0 < t) (P Q : ℝ) :
    coveredDemand (linCost t P 0) (linCost t Q 1) = clamp01 ((Q - P + t) / (2 * t)) ∧
      coveredDemand (linCost t Q 1) (linCost t P 0) = clamp01 ((P - Q + t) / (2 * t)) := by
  obtain ⟨e1, e2⟩ := claim_7_1_a_remark t P Q
  have d1 := lc_demand₁ ht (a := 0) (b := 0) (by norm_num) P Q
  have d2 := lc_demand₂ ht (a := 0) (b := 0) (by norm_num) P Q
  rw [sub_zero] at d1 d2
  rw [e1, e2, d1, d2, lc_xq_zero ht]
  refine ⟨rfl, ?_⟩
  congr 1
  field_simp
  ring

open TIO.ProductDifferentiation in
/-- **Answer 10.7, the demands** (Tirole, p. 417): with quality bonuses the profits are Ch 7's
covered-market profits with `K₁ = t + q₁ − q₂`, `K₂ = t + q₂ − q₁`; in particular, with only
firm 1 adopted, `D₁ = (t + Δs̄ + p₂ − p₁)/2t` and `D₂ = (t − Δs̄ + p₁ − p₂)/2t` (clamped). -/
theorem answer_10_7_demand {t : ℝ} (ht : 0 < t) (c q₁ q₂ : ℝ) :
    taQProfit₁ t c q₁ q₂ = lcgProfit t (t + q₁ - q₂) c ∧
      taQProfit₂ t c q₁ q₂ = lcgProfit t (t + q₂ - q₁) c := by
  refine ⟨funext fun p₁ => funext fun p₂ => ?_, funext fun p₂ => funext fun p₁ => ?_⟩
  · rw [taQProfit₁, (ta_lin_demand ht (p₁ - q₁) (p₂ - q₂)).1, lcgProfit]
    congr 2
    ring
  · rw [taQProfit₂, (ta_lin_demand ht (p₁ - q₁) (p₂ - q₂)).2, lcgProfit]
    congr 2
    ring

open TIO.ShortRunPriceCompetition in
/-- **Exercise 10.7, the price equilibria** (Tirole, p. 404; Answer p. 417). On the whole region
`0 ≤ Δs̄`, `Δs̄/3 < t`: with no adopter or two adopters the unique Nash equilibrium is Ch 7's
`p₁ = p₂ = c + t`; with only firm 1 adopted it is `p₁ = c + t + Δs̄/3`, `p₂ = c + t − Δs̄/3`. -/
theorem exercise_10_7_eqm {t c Δ : ℝ} (ht : 0 < t) (hΔ0 : 0 ≤ Δ) (hΔ : Δ / 3 < t) :
    (∀ p₁ p₂, IsNashPair (taQProfit₁ t c 0 0) (taQProfit₂ t c 0 0) p₁ p₂ ↔
      p₁ = c + t ∧ p₂ = c + t) ∧
      (∀ p₁ p₂, IsNashPair (taQProfit₁ t c Δ Δ) (taQProfit₂ t c Δ Δ) p₁ p₂ ↔
        p₁ = c + t ∧ p₂ = c + t) ∧
      ∀ p₁ p₂, IsNashPair (taQProfit₁ t c Δ 0) (taQProfit₂ t c Δ 0) p₁ p₂ ↔
        p₁ = c + t + Δ / 3 ∧ p₂ = c + t - Δ / 3 := by
  refine ⟨fun p₁ p₂ => ?_, fun p₁ p₂ => ?_, fun p₁ p₂ => ?_⟩
  · rw [(answer_10_7_demand ht c 0 0).1, (answer_10_7_demand ht c 0 0).2,
      ta_lcg_nash_iff ht (by linarith) (by linarith) (by ring)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [(answer_10_7_demand ht c Δ Δ).1, (answer_10_7_demand ht c Δ Δ).2,
      ta_lcg_nash_iff ht (by linarith) (by linarith) (by ring)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [(answer_10_7_demand ht c Δ 0).1, (answer_10_7_demand ht c Δ 0).2,
      ta_lcg_nash_iff ht (by linarith) (by linarith) (by ring)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

open TIO.ProductDifferentiation in
/-- **Exercise 10.7, the equilibrium profits** (Tirole, p. 404; Answer p. 417): `t/2` each with
no adopter or two adopters (as in Ch 7); `Π¹ = (t + Δs̄/3)²/2t` and `Π² = (t − Δs̄/3)²/2t`
with only firm 1 adopted. -/
theorem exercise_10_7_profits {t c Δ : ℝ} (ht : 0 < t) (hΔ0 : 0 ≤ Δ) (hΔ : Δ / 3 < t) :
    taQProfit₁ t c 0 0 (c + t) (c + t) = t / 2 ∧ taQProfit₂ t c 0 0 (c + t) (c + t) = t / 2 ∧
      taQProfit₁ t c Δ Δ (c + t) (c + t) = t / 2 ∧ taQProfit₂ t c Δ Δ (c + t) (c + t) = t / 2 ∧
      taQProfit₁ t c Δ 0 (c + t + Δ / 3) (c + t - Δ / 3) = (t + Δ / 3) ^ 2 / (2 * t) ∧
      taQProfit₂ t c Δ 0 (c + t - Δ / 3) (c + t + Δ / 3) = (t - Δ / 3) ^ 2 / (2 * t) := by
  have e00 := answer_10_7_demand ht c 0 0
  have eΔΔ := answer_10_7_demand ht c Δ Δ
  have eΔ0 := answer_10_7_demand ht c Δ 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e00.1, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring
  · rw [e00.2, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring
  · rw [eΔΔ.1, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring
  · rw [eΔΔ.2, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring
  · rw [eΔ0.1, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring
  · rw [eΔ0.2, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring

/-- **Exercise 10.7, industry profit** (Tirole, p. 404). Industry flow profit is `t` with no
adopter or two adopters and `t + (Δs̄)²/9t` with one: it is independent of the number of
adopters up to a term of second order in `Δs̄`. -/
theorem exercise_10_7 {t c Δ : ℝ} (ht : 0 < t) (hΔ0 : 0 ≤ Δ) (hΔ : Δ / 3 < t) :
    taQProfit₁ t c 0 0 (c + t) (c + t) + taQProfit₂ t c 0 0 (c + t) (c + t) = t ∧
      taQProfit₁ t c Δ Δ (c + t) (c + t) + taQProfit₂ t c Δ Δ (c + t) (c + t) = t ∧
      taQProfit₁ t c Δ 0 (c + t + Δ / 3) (c + t - Δ / 3) +
        taQProfit₂ t c Δ 0 (c + t - Δ / 3) (c + t + Δ / 3) = t + Δ ^ 2 / (9 * t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exercise_10_7_profits (c := c) ht hΔ0 hΔ
  refine ⟨by rw [h1, h2]; ring, by rw [h3, h4]; ring, ?_⟩
  rw [h5, h6]; field_simp; ring

/-- **Answer 10.7, misprint** (Tirole, p. 417). The Answer prints `Π¹ + Π² = t + (Δs̄)²/3t`; the
true sum is `t + (Δs̄)²/9t` (`exercise_10_7`). At `t = Δs̄ = 1`, `c = 0` the printed value
`4/3` is wrong (the sum is `10/9`). -/
theorem answer_10_7_printed_false :
    taQProfit₁ 1 0 1 0 (0 + 1 + 1 / 3) (0 + 1 - 1 / 3) +
      taQProfit₂ 1 0 1 0 (0 + 1 - 1 / 3) (0 + 1 + 1 / 3) ≠ 1 + 1 ^ 2 / (3 * 1) := by
  rw [(exercise_10_7 (t := 1) (c := 0) (Δ := 1) one_pos zero_le_one (by norm_num)).2.2]
  norm_num

/-- The location model's one-period gain of the sole adopter, `a = Π¹ − t/2`. -/
noncomputable def taGainLead (t Δ : ℝ) : ℝ := Δ / 3 + Δ ^ 2 / (18 * t)

/-- The location model's one-period loss of the preempted firm, `b = t/2 − Π²`. -/
noncomputable def taLossFollow (t Δ : ℝ) : ℝ := Δ / 3 - Δ ^ 2 / (18 * t)

/-- **Exercise 10.7, the flows** (Tirole, p. 404). The location model is §10.5.2's adoption
game with `Π = t/2`, leader gain `a = Δs̄/3 + (Δs̄)²/18t` and follower loss
`b = Δs̄/3 − (Δs̄)²/18t`: the game's flows in each adoption state are the equilibrium profits of
`exercise_10_7_profits`. To first order `a = b = Δs̄/3` (Tirole's "1"); the second-order terms
differ. -/
theorem exercise_10_7_flows {t Δ : ℝ} (ht : 0 < t) (k : ℕ) :
    taFlow (t / 2) (taGainLead t Δ) (taLossFollow t Δ) none none k = t / 2 ∧
      taFlow (t / 2) (taGainLead t Δ) (taLossFollow t Δ) (some 0) (some 0) k = t / 2 ∧
      taFlow (t / 2) (taGainLead t Δ) (taLossFollow t Δ) (some 0) none k =
        (t + Δ / 3) ^ 2 / (2 * t) ∧
      taFlow (t / 2) (taGainLead t Δ) (taLossFollow t Δ) none (some 0) k =
        (t - Δ / 3) ^ 2 / (2 * t) := by
  have h1 : taInd (some 0) k = 1 := by simp [taInd_some]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [taFlow, taInd_none, h1, taGainLead, taLossFollow] <;> field_simp <;> ring

/-- **Answer 10.7, the follower's incentive** (Tirole, p. 417). In the follower's subgame of
the location model, following at once rather than never raises the follower's payoff by exactly
`((1 + r)/r)(t/2 − (t − Δs̄/3)²/2t) − C = ((1 + r)/r)(Δs̄/3 − (Δs̄)²/18t) − C`, which is
`≃ ((1 + r)/r)Δs̄/3 − C` only to first order. -/
theorem answer_10_7_follow {t Δ r : ℝ} (ht : 0 < t) (hr : 0 < r) (C : ℝ) :
    taPay (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C (some 0) (some 0) -
        taPay (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C none (some 0) =
        (1 + r) / r * (t / 2 - (t - Δ / 3) ^ 2 / (2 * t)) - C ∧
      (1 + r) / r * (t / 2 - (t - Δ / 3) ^ 2 / (2 * t)) - C =
        (1 + r) / r * (Δ / 3 - Δ ^ 2 / (18 * t)) - C := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  refine ⟨?_, by field_simp; ring⟩
  rw [ta_pay_follow h0 h1, ta_pay_follow h0 h1, taW_some_zero, ta_div_one_sub hr,
    ta_div_one_sub hr]
  simp only [taW, Option.elim, taLossFollow]
  field_simp
  ring

/-- **Answer 10.7, the printed sufficient condition fails** (Tirole, pp. 404, 417). "On the
assumption made in the exercise [`Δs̄/3 < t`, `C < Δs̄(1 + r)/3r`], this increase is positive"
is true only to first order: at `t = Δs̄ = r = 1`, `C = 3/5` both assumptions hold but the
follower's exact incentive is `5/9 − 3/5 < 0`, so the follower never follows. -/
theorem answer_10_7_follow_printed_false :
    (1 : ℝ) / 3 < 1 ∧ (3 / 5 : ℝ) < 1 * (1 + 1) / (3 * 1) ∧
      (1 + 1) / 1 * (1 / 3 - 1 ^ 2 / (18 * 1)) - 3 / 5 < (0 : ℝ) ∧
      ∀ s, s ≠ some 0 →
        taPay (taDelta 1) (1 / 2) (taGainLead 1 1) (taLossFollow 1 1) (3 / 5) (some 0) (some 0) <
          taPay (taDelta 1) (1 / 2) (taGainLead 1 1) (taLossFollow 1 1) (3 / 5) s (some 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun s hs => ?_⟩
  have h0 := (ta_delta_pos one_pos).le
  have h1 := ta_delta_lt_one one_pos
  rw [ta_pay_follow h0 h1, ta_pay_follow h0 h1, taW_some_zero]
  simp only [ta_div_one_sub one_pos]
  have hw := taW_lt_one h0 h1 hs
  have hK : taLossFollow 1 1 * (1 + 1) / 1 - 3 / 5 < 0 := by norm_num [taLossFollow]
  nlinarith

/-- **Exercise 10.7, the late-adoption paradigm** (Tirole, p. 404), precise version. In the
location model's adoption game, the preemptive profile is subgame perfect when
`C < b(1 + r)/r`; the delayed-joint-adoption profile is subgame perfect when
`a < C < b(1 + r)/r` and is not when `C < a` (`a`, `b` as in `exercise_10_7_flows`). -/
theorem exercise_10_7_paradigm {t Δ r C : ℝ} (hr : 0 < r) :
    (C < taLossFollow t Δ * (1 + r) / r →
      TaSymSPE (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C taPreempt) ∧
      (taGainLead t Δ < C → C < taLossFollow t Δ * (1 + r) / r →
        TaSymSPE (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C taDelay) ∧
      (C < taGainLead t Δ →
        ¬ TaSymSPE (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C taDelay) :=
  ⟨fun h => (ta_preempt_spe hr _ _ _ _ h).1, fun ha h => (ta_delay_spe hr _ _ _ _ ha h).1,
    fun h => ta_delay_not_spe hr _ _ _ _ h⟩

/-- **Exercise 10.7, instances.** At `t = Δs̄ = r = 1` (so `Δs̄/3 < t`): with `C = 1/2` the
exercise's assumption holds and the delayed-adoption profile is subgame perfect; with
`C = 1/10` the exercise's assumption also holds but the delayed-adoption profile is not subgame
perfect (`C` is below the leader's one-period gain `7/18`, a condition the exercise omits). -/
theorem exercise_10_7_paradigm_instance :
    (1 / 2 : ℝ) < 1 * (1 + 1) / (3 * 1) ∧
      TaSymSPE (taDelta 1) (1 / 2) (taGainLead 1 1) (taLossFollow 1 1) (1 / 2) taDelay ∧
      (1 / 10 : ℝ) < 1 * (1 + 1) / (3 * 1) ∧
      ¬ TaSymSPE (taDelta 1) (1 / 2) (taGainLead 1 1) (taLossFollow 1 1) (1 / 10) taDelay := by
  refine ⟨by norm_num, (exercise_10_7_paradigm one_pos).2.1 (by norm_num [taGainLead])
    (by norm_num [taLossFollow]), by norm_num,
    (exercise_10_7_paradigm one_pos).2.2 (by norm_num [taGainLead])⟩

/-- **Exercise 10.7, proprietary innovation** (Tirole, p. 404). If only one firm could adopt,
then under the exercise's assumption `C < Δs̄(1 + r)/3r` (with `Δs̄ > 0`) adopting at date `0` is
the unique optimum: the innovation would be adopted instantaneously. -/
theorem exercise_10_7_proprietary {t Δ r C : ℝ} (ht : 0 < t) (hΔ : 0 < Δ) (hr : 0 < r)
    (hC : C < Δ * (1 + r) / (3 * r)) (s : Option ℕ) (hs : s ≠ some 0) :
    taPay (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C s none <
      taPay (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C (some 0) none := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  rw [ta_pay_sole h0 h1, ta_pay_sole h0 h1, taW_some_zero]
  simp only [ta_div_one_sub hr]
  have hK : 0 < taGainLead t Δ * (1 + r) / r - C := by
    have e : taGainLead t Δ * (1 + r) / r = Δ * (1 + r) / (3 * r) +
        Δ ^ 2 / (18 * t) * (1 + r) / r := by
      unfold taGainLead; field_simp
    have : 0 < Δ ^ 2 / (18 * t) * (1 + r) / r := by positivity
    linarith
  have := taW_lt_one h0 h1 hs
  nlinarith

/-! ### Exercise 10.8: incumbent and entrant (p. 404, Answer p. 418) -/

/-- **Exercise 10.8 (i)** (Tirole, p. 404; Answer p. 418). `Π₁ᵈ + Π₂ᵈ ≤ Π₁ᵐ` is the efficiency
effect (§10.1.4's (10.1), `EfficiencyEffect`): the incumbent's flow gain from adopting first
rather than being preempted, `Π₁ᵐ − Π₁ᵈ`, is at least the entrant's, `Π₂ᵈ − 0`. The other
assumptions say that each firm's follower gain is positive (`Πᵈ − Π₁ᵈ > 0`, `Πᵈ − 0 > 0` when
`Π₁ᵈ ≥ 0`) and that the entrant loses when the incumbent follows (`Πᵈ < Π₂ᵈ`); that the new
technology is superior to the incumbent's initial one is an interpretation (verbal). -/
theorem exercise_10_8_i {Pm1 Pd1 Pd2 Pd : ℝ} (h1 : Pd1 < Pd) (h2 : Pd < Pd2) :
    (EfficiencyEffect Pm1 Pd1 Pd2 ↔ Pd2 - 0 ≤ Pm1 - Pd1) ∧ 0 < Pd - Pd1 ∧
      (0 ≤ Pd1 → 0 < Pd - 0) ∧ Pd - Pd2 < 0 := by
  refine ⟨?_, by linarith, fun h => by linarith, by linarith⟩
  unfold EfficiencyEffect; constructor <;> intro h <;> linarith

/-- The follower's payoff (Tirole, p. 404): after the leader adopts at `t`, a follower earning
`pre` before and `Πᵈ` after its own adoption at `T ≥ t` gets the present value of `pre` from `t`
on plus `L(T) = [(Πᵈ − pre)/r − C(T)]e^{−rT}`, the leader-type payoff of Figure 10.1 with
`V = (Πᵈ − pre)/r`; its optimal following date maximises that `L`. -/
theorem ta_follower_pay {r : ℝ} (hr : 0 < r) (pre Pd : ℝ) (C : ℝ → ℝ) (t T : ℝ) :
    pvFlow r t T pre + pvTail r T Pd - C T * Real.exp (-r * T) =
      pvTail r t pre + taLeader r ((Pd - pre) / r) C T := by
  rw [pvFlow_eq hr.ne', pvTail_eq hr, pvTail_eq hr, taLeader]
  field_simp
  ring

/-- **Exercise 10.8 (ii)** (Tirole, p. 404; Answer p. 418). The optimal following dates solve
`rC(T₁ᶠ) + |C'(T₁ᶠ)| = Πᵈ − Π₁ᵈ` (incumbent) and `rC(T₂ᶠ) + |C'(T₂ᶠ)| = Πᵈ` (entrant); each is the
strict global maximiser of the follower's gain (`ta_follower_pay`). The entrant is a "faster
second": `T₂ᶠ < T₁ᶠ` when `Π₁ᵈ > 0` (the incumbent already makes a profit before adopting), and
`T₂ᶠ ≤ T₁ᶠ` when `Π₁ᵈ ≥ 0`. Existence of the dates is `claim_10_5_d` with `V = (Πᵈ − pre)/r`. -/
theorem exercise_10_8_ii {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {Pd Pd1 T1 T2 : ℝ} (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) :
    (∀ T, 0 ≤ T → T ≠ T1 →
      taLeader r ((Pd - Pd1) / r) C T < taLeader r ((Pd - Pd1) / r) C T1) ∧
      (∀ T, 0 ≤ T → T ≠ T2 → taLeader r ((Pd - 0) / r) C T < taLeader r ((Pd - 0) / r) C T2) ∧
      (0 < Pd1 → T2 < T1) ∧ (0 ≤ Pd1 → T2 ≤ T1) := by
  have habs : ∀ s, 0 ≤ s → |C' s| = -C' s := fun s hs => abs_of_neg (h.neg s hs)
  have hφ : ∀ g T, 0 ≤ T → taPhi r (g / r) C C' T = r * C T + |C' T| - g := by
    intro g T hT
    rw [habs T hT, taPhi]
    field_simp
    ring
  have r1 : taPhi r ((Pd - Pd1) / r) C C' T1 = 0 := by rw [hφ _ _ hT1, h1]; ring
  have r2 : taPhi r ((Pd - 0) / r) C C' T2 = 0 := by rw [hφ _ _ hT2, h2]; ring
  have r21 : taPhi r ((Pd - 0) / r) C C' T1 = -Pd1 := by rw [hφ _ _ hT1, h1]; ring
  have key : ∀ T, 0 ≤ T → taPhi r ((Pd - 0) / r) C C' T ≤ taPhi r ((Pd - 0) / r) C C' T1 →
      T1 ≤ T := by
    intro T hT hle
    by_contra hlt
    push Not at hlt
    have := ta_phi_anti (V := (Pd - 0) / r) h hr (Set.mem_Ici.2 hT) (Set.mem_Ici.2 hT1) hlt
    linarith
  refine ⟨ta_max_of_root h hr hT1 r1, ta_max_of_root h hr hT2 r2, fun hP => ?_, fun hP => ?_⟩
  · rcases lt_or_ge T2 T1 with hlt | hge
    · exact hlt
    · rcases hge.lt_or_eq with hlt | heq
      · have := ta_phi_anti (V := (Pd - 0) / r) h hr (Set.mem_Ici.2 hT1) (Set.mem_Ici.2 hT2) hlt
        linarith
      · rw [heq] at r21; linarith
  · by_contra hlt
    push Not at hlt
    have := ta_phi_anti (V := (Pd - 0) / r) h hr (Set.mem_Ici.2 hT1) (Set.mem_Ici.2 hT2) hlt
    linarith

/-- **Exercise 10.8 (ii), strictness needs `Π₁ᵈ > 0`.** If `Π₁ᵈ = 0` the two following
conditions coincide and the incumbent follows at the same date as the entrant. -/
theorem exercise_10_8_ii_weak {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {Pd T1 T2 : ℝ} (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - 0) (h2 : r * C T2 + |C' T2| = Pd) : T1 = T2 := by
  have hle := (exercise_10_8_ii h hr hT1 hT2 h1 h2).2.2.2 le_rfl
  have hge := (exercise_10_8_ii h hr hT2 hT1 (by rw [h2]; ring) (by rw [h1]; ring)).2.2.2 le_rfl
  linarith

/-- **Exercise 10.8 (ii), an instance.** With `C(t) = e^{−t}`, `r = 1`, `Πᵈ = 1`, `Π₁ᵈ = 1/2`
the following conditions hold at `T₁ᶠ = ln 4` and `T₂ᶠ = ln 2 < ln 4`. -/
theorem exercise_10_8_ii_instance :
    TaCost (fun t => 1 * Real.exp (-1 * t)) (fun t => -1 * 1 * Real.exp (-1 * t)) ∧
      1 * (1 * Real.exp (-1 * Real.log 4)) + |-1 * 1 * Real.exp (-1 * Real.log 4)| = 1 - 1 / 2 ∧
      1 * (1 * Real.exp (-1 * Real.log 2)) + |-1 * 1 * Real.exp (-1 * Real.log 2)| = 1 ∧
      Real.log 2 < Real.log 4 := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  refine ⟨ta_exp_cost one_pos one_pos, ?_, ?_, Real.log_lt_log (by norm_num) (by norm_num)⟩
  · rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  · rw [e 2 (by norm_num)]; norm_num [abs_of_neg]

/-! #### Exercise 10.8 (iv): leader and follower payoffs before `T₂ᶠ` -/

/-- The incumbent's leader payoff (Tirole, Exercise 10.8, p. 404): it earns `Π₀ᵐ` up to its
adoption date `t`, `Π₁ᵐ` until the entrant follows at `T₂ᶠ ≥ t`, and `Πᵈ` thereafter, and pays
`C(t)` at `t` (all discounted to date `0`). -/
noncomputable def ta8L₁ (r P0m P1m Pd : ℝ) (C : ℝ → ℝ) (T2 t : ℝ) : ℝ :=
  pvFlow r 0 t P0m + pvFlow r t T2 P1m + pvTail r T2 Pd - C t * Real.exp (-r * t)

/-- The incumbent's follower payoff when the entrant adopts at `t ≤ T₁ᶠ`: `Π₀ᵐ` up to `t`,
`Π₁ᵈ` until it follows at `T₁ᶠ`, `Πᵈ` thereafter, minus the discounted cost `C(T₁ᶠ)`. -/
noncomputable def ta8F₁ (r P0m Pd1 Pd : ℝ) (C : ℝ → ℝ) (T1 t : ℝ) : ℝ :=
  pvFlow r 0 t P0m + pvFlow r t T1 Pd1 + pvTail r T1 Pd - C T1 * Real.exp (-r * T1)

/-- The entrant's leader payoff: `0` up to `t`, `Π₂ᵈ` until the incumbent follows at `T₁ᶠ`,
`Πᵈ` thereafter, minus `C(t)` at `t`. -/
noncomputable def ta8L₂ (r Pd2 Pd : ℝ) (C : ℝ → ℝ) (T1 t : ℝ) : ℝ :=
  pvFlow r t T1 Pd2 + pvTail r T1 Pd - C t * Real.exp (-r * t)

/-- The entrant's follower payoff when the incumbent adopts at any `t ≤ T₂ᶠ`: `0` up to `T₂ᶠ`,
then `Πᵈ`, minus `C(T₂ᶠ)` (independent of `t`). -/
noncomputable def ta8F₂ (r Pd : ℝ) (C : ℝ → ℝ) (T2 : ℝ) : ℝ :=
  pvTail r T2 Pd - C T2 * Real.exp (-r * T2)

theorem ta8_phi1_eq {r : ℝ} (hr : 0 < r) (P0m P1m Pd1 Pd : ℝ) (C : ℝ → ℝ) (T1 T2 t : ℝ) :
    ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t =
      P1m * (Real.exp (-r * t) - Real.exp (-r * T2)) / r + Pd * Real.exp (-r * T2) / r -
        C t * Real.exp (-r * t) - (Pd1 * (Real.exp (-r * t) - Real.exp (-r * T1)) / r +
          Pd * Real.exp (-r * T1) / r - C T1 * Real.exp (-r * T1)) := by
  unfold ta8L₁ ta8F₁
  simp only [pvFlow_eq hr.ne', pvTail_eq hr]
  ring

theorem ta8_phi2_eq {r : ℝ} (hr : 0 < r) (Pd2 Pd : ℝ) (C : ℝ → ℝ) (T1 T2 t : ℝ) :
    ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2 =
      Pd2 * (Real.exp (-r * t) - Real.exp (-r * T1)) / r + Pd * Real.exp (-r * T1) / r -
        C t * Real.exp (-r * t) - (Pd * Real.exp (-r * T2) / r - C T2 * Real.exp (-r * T2)) := by
  unfold ta8L₂ ta8F₂
  rw [pvFlow_eq hr.ne', pvTail_eq hr, pvTail_eq hr]

theorem ta8_phi1_cont {r : ℝ} (hr : 0 < r) {C C' : ℝ → ℝ} (h : TaCost C C')
    (P0m P1m Pd1 Pd T1 T2 : ℝ) :
    ContinuousOn (fun t => ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t)
      (Set.Ici 0) := by
  simp only [ta8_phi1_eq hr]
  have he : Continuous fun t : ℝ => Real.exp (-r * t) := by fun_prop
  exact ((((continuousOn_const.mul (he.continuousOn.sub continuousOn_const)).div_const r).add
    continuousOn_const).sub ((ta_cost_cont h).mul he.continuousOn)).sub
    ((((continuousOn_const.mul (he.continuousOn.sub continuousOn_const)).div_const r).add
    continuousOn_const).sub continuousOn_const)

theorem ta8_phi2_cont {r : ℝ} (hr : 0 < r) {C C' : ℝ → ℝ} (h : TaCost C C')
    (Pd2 Pd T1 T2 : ℝ) :
    ContinuousOn (fun t => ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2) (Set.Ici 0) := by
  simp only [ta8_phi2_eq hr]
  have he : Continuous fun t : ℝ => Real.exp (-r * t) := by fun_prop
  exact ((((continuousOn_const.mul (he.continuousOn.sub continuousOn_const)).div_const r).add
    continuousOn_const).sub ((ta_cost_cont h).mul he.continuousOn)).sub continuousOn_const

/-- A function continuous on `t ≥ 0`, negative at `0` and positive at `s > 0` vanishes strictly
between `0` and `s`. -/
theorem ta8_ivt {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (h0 : f 0 < 0) {s : ℝ}
    (hs : 0 ≤ s) (hfs : 0 < f s) : ∃ t, 0 < t ∧ t < s ∧ f t = 0 := by
  obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo hs (hf.mono Set.Icc_subset_Ici_self)
    (Set.mem_Ioo.2 ⟨h0, hfs⟩)
  exact ⟨t, ht.1, ht.2, hft⟩

/-- **Exercise 10.8 (iv), the decomposition** (Tirole, p. 404; Answer p. 418). Up to `T₂ᶠ`, the
incumbent's gain from leading exceeds the entrant's by
`(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(e^{−rt} − e^{−rT₂ᶠ})/r − Δ`, with `Δ = [G₁(T₁ᶠ) − G₁(T₂ᶠ)] +
(Π₂ᵈ − Πᵈ)(e^{−rT₂ᶠ} − e^{−rT₁ᶠ})/r`, where `G₁` is the incumbent's follower gain
(`ta_follower_pay`, maximised at `T₁ᶠ`). The efficiency effect makes the first term `≥ 0`;
`Δ ≥ 0` always, and `Δ > 0` when `Π₁ᵈ > 0` (then `T₂ᶠ < T₁ᶠ`, Exercise 10.8 (ii)). -/
theorem exercise_10_8_iv_gap {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) :
    (∀ t, (ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t) -
        (ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2) =
      (P1m - Pd1 - Pd2) * (Real.exp (-r * t) - Real.exp (-r * T2)) / r -
        ((taLeader r ((Pd - Pd1) / r) C T1 - taLeader r ((Pd - Pd1) / r) C T2) +
          (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r)) ∧
      (0 ≤ Pd1 → 0 ≤ (taLeader r ((Pd - Pd1) / r) C T1 - taLeader r ((Pd - Pd1) / r) C T2) +
          (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r) ∧
      (0 < Pd1 → 0 < (taLeader r ((Pd - Pd1) / r) C T1 - taLeader r ((Pd - Pd1) / r) C T2) +
          (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r) := by
  have hii := exercise_10_8_ii h hr hT1 hT2 h1 h2
  have hG : taLeader r ((Pd - Pd1) / r) C T2 ≤ taLeader r ((Pd - Pd1) / r) C T1 := by
    rcases eq_or_ne T2 T1 with he | hne
    · rw [he]
    · exact (hii.1 T2 hT2 hne).le
  refine ⟨fun t => ?_, fun hP => ?_, fun hP => ?_⟩
  · rw [ta8_phi1_eq hr, ta8_phi2_eq hr, taLeader, taLeader]
    field_simp
    ring
  · have hle := hii.2.2.2 hP
    have : Real.exp (-r * T1) ≤ Real.exp (-r * T2) := Real.exp_le_exp.2 (by nlinarith)
    have : 0 ≤ (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hr.le
    linarith
  · have hlt := hii.2.2.1 hP
    have : Real.exp (-r * T1) < Real.exp (-r * T2) := pp_exp_lt hr hlt
    have : 0 < (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r :=
      div_pos (mul_pos (by linarith) (by linarith)) hr
    linarith

/-- **Exercise 10.8 (iv) as printed is false** (Tirole, p. 404; Answer p. 418): under the
stated assumptions with `Π₁ᵈ > 0` and the efficiency effect binding (`Π₁ᵈ + Π₂ᵈ = Π₁ᵐ`), the
entrant's gain from leading strictly exceeds the incumbent's at every date (`Δ > 0` in
`exercise_10_8_iv_gap`); at `T₂ᶠ` the entrant strictly gains from leading; and if no firm
wants to adopt at date `0`, then at every date `s ≤ T₂ᶠ` at which the incumbent would be
willing to lead, the entrant has already reached its own indifference date `t ∈ (0, s)`
(`L₂(t) = F₂(t)`): the entrant, not the incumbent, preempts. -/
theorem exercise_10_8_iv_entrant_first {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd1 : 0 < Pd1) (hd2 : Pd < Pd2) (hbind : Pd1 + Pd2 = P1m)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) :
    (∀ t, ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t <
        ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2) ∧
      ta8F₂ r Pd C T2 < ta8L₂ r Pd2 Pd C T1 T2 ∧
      (ta8L₂ r Pd2 Pd C T1 0 < ta8F₂ r Pd C T2 →
        ∀ s, 0 ≤ s → s ≤ T2 → ta8F₁ r P0m Pd1 Pd C T1 s ≤ ta8L₁ r P0m P1m Pd C T2 s →
          ∃ t, 0 < t ∧ t < s ∧ ta8L₂ r Pd2 Pd C T1 t = ta8F₂ r Pd C T2) := by
  obtain ⟨hgap, -, hpos⟩ := exercise_10_8_iv_gap (P0m := P0m) (P1m := P1m) h hr hd2 hT1 hT2 h1 h2
  have hlt : ∀ t, ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t <
      ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2 := by
    intro t
    have e := hgap t
    have := hpos hd1
    have hz : P1m - Pd1 - Pd2 = 0 := by linarith
    rw [hz, zero_mul, zero_div] at e
    linarith
  have hT : T2 < T1 := (exercise_10_8_ii h hr hT1 hT2 h1 h2).2.2.1 hd1
  have hF2 : ta8F₂ r Pd C T2 < ta8L₂ r Pd2 Pd C T1 T2 := by
    have e := ta8_phi2_eq hr Pd2 Pd C T1 T2 T2
    have : Real.exp (-r * T1) < Real.exp (-r * T2) := pp_exp_lt hr hT
    have : 0 < (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r :=
      div_pos (mul_pos (by linarith) (by linarith)) hr
    have e2 : Pd2 * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r + Pd * Real.exp (-r * T1) / r -
        C T2 * Real.exp (-r * T2) - (Pd * Real.exp (-r * T2) / r - C T2 * Real.exp (-r * T2)) =
        (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r := by ring
    linarith
  refine ⟨hlt, hF2, fun h0 s hs _ hws => ?_⟩
  have hs2 := hlt s
  exact ta8_ivt (f := fun t => ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2)
    (ta8_phi2_cont hr h Pd2 Pd T1 T2) (by linarith) hs (by linarith)
    |>.imp fun t ht => ⟨ht.1, ht.2.1, by linarith [ht.2.2]⟩

/-- **Exercise 10.8 (iv), the printed claim fails on an instance.** `r = 1`,
`C(t) = 4e^{−t}` (decreasing, convex, `TaCost`), `Π₀ᵐ = 1 < Π₁ᵐ = 4`, `Π₁ᵈ = 1 < Πᵈ = 2 <
Π₂ᵈ = 3`, `Π₁ᵈ + Π₂ᵈ = Π₁ᵐ` (the efficiency effect holds with equality): the following dates
are `T₁ᶠ = ln 8`, `T₂ᶠ = ln 4`; neither firm wants to adopt at date `0`; and the conclusions of
`exercise_10_8_iv_entrant_first` hold, so the entrant preempts the incumbent. -/
theorem exercise_10_8_iv_printed_false :
    TaCost (fun t => 4 * Real.exp (-1 * t)) (fun t => -1 * 4 * Real.exp (-1 * t)) ∧
      (1 : ℝ) < 4 ∧ (1 : ℝ) + 3 ≤ 4 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧
      1 * (4 * Real.exp (-1 * Real.log 8)) + |-1 * 4 * Real.exp (-1 * Real.log 8)| = 2 - 1 ∧
      1 * (4 * Real.exp (-1 * Real.log 4)) + |-1 * 4 * Real.exp (-1 * Real.log 4)| = 2 ∧
      ta8L₁ 1 1 4 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) 0 <
        ta8F₁ 1 1 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) 0 ∧
      ta8L₂ 1 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) 0 <
        ta8F₂ 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) ∧
      (∀ t, ta8L₁ 1 1 4 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) t -
          ta8F₁ 1 1 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) t <
        ta8L₂ 1 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) t -
          ta8F₂ 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4)) ∧
      ∀ s, 0 ≤ s → s ≤ Real.log 4 →
        ta8F₁ 1 1 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) s ≤
          ta8L₁ 1 1 4 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) s →
        ∃ t, 0 < t ∧ t < s ∧ ta8L₂ 1 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) t =
          ta8F₂ 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  have hC := ta_exp_cost (C0 := 4) (a := 1) (by norm_num) one_pos
  have h1 : 1 * (4 * Real.exp (-1 * Real.log 8)) + |-1 * 4 * Real.exp (-1 * Real.log 8)| =
      2 - 1 := by rw [e 8 (by norm_num)]; norm_num [abs_of_neg]
  have h2 : 1 * (4 * Real.exp (-1 * Real.log 4)) + |-1 * 4 * Real.exp (-1 * Real.log 4)| = 2 := by
    rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hm := exercise_10_8_iv_entrant_first (P0m := 1) hC one_pos one_pos
    (by norm_num : (2 : ℝ) < 3) (by norm_num : (1 : ℝ) + 3 = 4) hl8 hl4 h1 h2
  have h0L1 : ta8L₁ 1 1 4 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) 0 <
      ta8F₁ 1 1 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) 0 := by
    have := ta8_phi1_eq one_pos 1 4 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8)
      (Real.log 4) 0
    simp only [neg_mul, one_mul, mul_zero, Real.exp_zero] at this
    rw [← neg_one_mul (Real.log 8), ← neg_one_mul (Real.log 4), e 8 (by norm_num),
      e 4 (by norm_num)] at this
    norm_num at this
    simp only [neg_mul, one_mul]
    linarith
  have h0L2 : ta8L₂ 1 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) 0 <
      ta8F₂ 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) := by
    have := ta8_phi2_eq one_pos 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8)
      (Real.log 4) 0
    simp only [neg_mul, one_mul, mul_zero, Real.exp_zero] at this
    rw [← neg_one_mul (Real.log 8), ← neg_one_mul (Real.log 4), e 8 (by norm_num),
      e 4 (by norm_num)] at this
    norm_num at this
    simp only [neg_mul, one_mul]
    linarith
  exact ⟨hC, by norm_num, by norm_num, by norm_num, by norm_num, h1, h2, h0L1, h0L2, hm.1,
    hm.2.2 h0L2⟩

/-- **Exercise 10.8 (iv), corrected** (Tirole, p. 404; Answer p. 418). If the incumbent earns
nothing when preempted (`Π₁ᵈ = 0`, so `T₁ᶠ = T₂ᶠ` by `exercise_10_8_ii_weak`) and the efficiency
effect is strict (`Π₂ᵈ < Π₁ᵐ`), then at every date `t < T₂ᶠ` at which the entrant would be
willing to lead (`L₂(t) ≥ F₂`), the incumbent strictly gains from leading (`L₁(t) > F₁(t)`). In
particular at the entrant's indifference date `t₂ < T₂ᶠ` (`L₂(t₂) = F₂`, the Answer's "`T₂`") the
incumbent strictly prefers to adopt, and if no firm wants to adopt at date `0` the incumbent's
own indifference date `t₁ ∈ (0, t₂)` comes first: the incumbent preempts the entrant. -/
theorem exercise_10_8_iv {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (heff : 0 + Pd2 < P1m)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - 0) (h2 : r * C T2 + |C' T2| = Pd) :
    T1 = T2 ∧
      (∀ t, 0 ≤ t → t < T2 → ta8F₂ r Pd C T2 ≤ ta8L₂ r Pd2 Pd C T1 t →
        ta8F₁ r P0m 0 Pd C T1 t < ta8L₁ r P0m P1m Pd C T2 t) ∧
      (ta8L₁ r P0m P1m Pd C T2 0 < ta8F₁ r P0m 0 Pd C T1 0 →
        ∀ t₂, 0 ≤ t₂ → t₂ < T2 → ta8L₂ r Pd2 Pd C T1 t₂ = ta8F₂ r Pd C T2 →
          ∃ t₁, 0 < t₁ ∧ t₁ < t₂ ∧ ta8L₁ r P0m P1m Pd C T2 t₁ = ta8F₁ r P0m 0 Pd C T1 t₁) := by
  have hTT : T1 = T2 := exercise_10_8_ii_weak h hr hT1 hT2 h1 h2
  obtain ⟨hgap, -, -⟩ := exercise_10_8_iv_gap (P0m := P0m) (P1m := P1m) h hr hd2 hT1 hT2 h1 h2
  have hlead : ∀ t, 0 ≤ t → t < T2 → ta8F₂ r Pd C T2 ≤ ta8L₂ r Pd2 Pd C T1 t →
      ta8F₁ r P0m 0 Pd C T1 t < ta8L₁ r P0m P1m Pd C T2 t := by
    intro t _ ht hw
    have e := hgap t
    rw [hTT] at e
    simp only [sub_self, mul_zero, zero_div, add_zero, sub_zero] at e
    have : Real.exp (-r * T2) < Real.exp (-r * t) := pp_exp_lt hr ht
    have : 0 < (P1m - Pd2) * (Real.exp (-r * t) - Real.exp (-r * T2)) / r :=
      div_pos (mul_pos (by linarith) (by linarith)) hr
    rw [hTT] at hw ⊢
    linarith
  refine ⟨hTT, hlead, fun h0 t₂ ht₂ hlt heq => ?_⟩
  have hp := hlead t₂ ht₂ hlt heq.ge
  exact ta8_ivt (f := fun t => ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m 0 Pd C T1 t)
    (ta8_phi1_cont hr h P0m P1m 0 Pd T1 T2) (by linarith) ht₂
    (by linarith) |>.imp fun t ht => ⟨ht.1, ht.2.1, by linarith [ht.2.2]⟩

/-- **Exercise 10.8 (iv), corrected: an instance.** `r = 1`, `C(t) = 4e^{−t}`, `Π₀ᵐ = 1`,
`Π₁ᵐ = 4`, `Π₁ᵈ = 0 < Πᵈ = 2 < Π₂ᵈ = 3` (strict efficiency effect `0 + 3 < 4`): both following
dates are `ln 4`, neither firm wants to adopt at date `0`, and the hypotheses of
`exercise_10_8_iv` hold. -/
theorem exercise_10_8_iv_instance :
    TaCost (fun t => 4 * Real.exp (-1 * t)) (fun t => -1 * 4 * Real.exp (-1 * t)) ∧
      (2 : ℝ) < 3 ∧ (0 : ℝ) + 3 < 4 ∧ (0 : ℝ) < 2 ∧
      1 * (4 * Real.exp (-1 * Real.log 4)) + |-1 * 4 * Real.exp (-1 * Real.log 4)| = 2 - 0 ∧
      ta8L₁ 1 1 4 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) 0 <
        ta8F₁ 1 1 0 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) 0 ∧
      ta8L₂ 1 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) 0 <
        ta8F₂ 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  refine ⟨ta_exp_cost (by norm_num) one_pos, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  · have := ta8_phi1_eq one_pos 1 4 0 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4)
      (Real.log 4) 0
    simp only [neg_mul, one_mul, mul_zero, Real.exp_zero] at this
    rw [← neg_one_mul (Real.log 4), e 4 (by norm_num)] at this
    norm_num at this
    simp only [neg_mul, one_mul]
    linarith
  · have := ta8_phi2_eq one_pos 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4)
      (Real.log 4) 0
    simp only [neg_mul, one_mul, mul_zero, Real.exp_zero] at this
    rw [← neg_one_mul (Real.log 4), e 4 (by norm_num)] at this
    norm_num at this
    simp only [neg_mul, one_mul]
    linarith

/-- Whether a firm with adoption date `a` (`none`: never) has adopted by date `s`. -/
noncomputable def taAdoptedR (a : Option ℝ) (s : ℝ) : Bool :=
  a.elim false (fun x => decide (x ≤ s))

/-- The incumbent's payoff in continuous time when it adopts at `a` and the entrant at `e`:
`∫₀^∞ fl(adopted?, entrant adopted?)e^{−rs}ds − C(a)e^{−ra}`. -/
noncomputable def taIncPay (r : ℝ) (fl : Bool → Bool → ℝ) (C : ℝ → ℝ) (a e : Option ℝ) : ℝ :=
  (∫ s in Set.Ioi 0, fl (taAdoptedR a s) (taAdoptedR e s) * Real.exp (-r * s)) -
    a.elim 0 (fun x => C x * Real.exp (-r * x))

/-- **Exercise 10.8 (v)** (Tirole, p. 404; Answer p. 418). An alternative specification with
adoption by the entrant first: if the new technology only lets the incumbent produce at its old
cost, the incumbent's flow profit does not depend on its own adoption (`fl true = fl false`),
so adopting at any date `x ≥ 0` strictly lowers its payoff, whatever the entrant does: only the
entrant (whose follower gain is `Πᵈ > 0`) ever adopts. -/
theorem exercise_10_8_v {r : ℝ} {fl : Bool → Bool → ℝ} {C : ℝ → ℝ}
    (hfl : ∀ y, fl true y = fl false y) (hC : ∀ x, 0 ≤ x → 0 < C x) {x : ℝ} (hx : 0 ≤ x)
    (e : Option ℝ) : taIncPay r fl C (some x) e < taIncPay r fl C none e := by
  have hint : ∀ s, fl (taAdoptedR (some x) s) (taAdoptedR e s) =
      fl (taAdoptedR none s) (taAdoptedR e s) := by
    intro s
    change fl (decide (x ≤ s)) _ = fl false _
    rcases Bool.eq_false_or_eq_true (decide (x ≤ s)) with hd | hd <;> rw [hd]
    exact hfl _
  unfold taIncPay
  simp only [hint, Option.elim]
  have := mul_pos (hC x hx) (Real.exp_pos (-r * x))
  linarith

end TIO.ResearchDevelopment
