/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGAdverseSelection.Refinements
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Milgrom-Roberts model of limit pricing

Tirole, §9.4 introduction and §9.4.1 (pp. 367-371), equations (9.8)-(9.13), Figure 9.2,
footnotes 24-32.

* **Model (p. 368).** `LPModel`: types `true` (low cost, `L`, probability `x`) and `false`
  (high cost, `H`); first-period monopoly profit `M t p₁`, monopoly prices `pm t`, second-period
  duopoly profits `D1 t`, `D2 t`, discount factor `δ`. The incumbent's total payoff is
  `pay t p₁ enter = M t p₁ + δ (D1 t or M t (pm t))`; the entrant enters iff its expected
  profit `x' D2 L + (1 − x') D2 H` under the posterior `x'` is positive. `IsLPPBE` is the pure
  perfect Bayesian equilibrium (Bayes' rule on path, arbitrary beliefs off path), and
  `isLPPBE_iff_isPBE` proves that it is exactly MWG's `SignalingGame.IsPBE` (Appendix A to
  Chapter 13) for the signalling game `lpGame` when `0 < x < 1`. `LPModel.Hyp` collects Tirole's
  assumptions (strict concavity, continuity, single crossing, (9.8), `Mᵗ > Dᵗ`).
* **Separating equilibria.** Necessity: the high type charges `p_m^H` and is entered on, the low
  type's price satisfies (9.9) and (9.10) (`claim_9_4_d`, `eq_9_9`, `eq_9_10`). Sufficiency: every
  price satisfying (9.9)-(9.10) supports a separating PBE with off-path belief `x' = 0`
  (`claim_9_4_k`), with global deviation checks. (9.11) holds iff the full-information prices are
  not an equilibrium (`eq_9_11`).
* **The interval (§9.4.1.1).** Single crossing (`claim_9_4_f`, from `(p − c)Dᵐ(p)` with falling
  demand), the curves cross at most once (`claim_9_4_g`), the envelope computation of
  `d[M₁(c₁) − D₁(c₁)]/dc₁` (`claim_9_4_h`) and its sign (`claim_9_4_i`); existence of
  `p̿₁ < p̄₁ < p_m^L` with `[p̿₁, p̄₁]` = the separating prices below `p_m^L` (`claim_9_4_e`,
  `figure_9_2`); `p̄₁` is the low type's preferred separating price (`claim_9_4_j`).
* **Refinement (§9.4.1.2).** Prices below `p̄₁` are strictly dominated for the high type in the
  sense of MWG (13.AA.1) (`claim_9_4_l`); with MWG's reasonable beliefs the only separating PBE
  has `p₁ᴸ = p̄₁` (`claim_9_4_m`), and that one exists (`claim_9_4_m_exists`). Conclusions 1-3
  (`claim_9_4_n`, `claim_9_4_o`, `claim_9_4_p`) and footnote 31 (`footnote_9_31`).
* **Pooling (§9.4.1.3).** Every pooling PBE deters entry and so satisfies the weak form of (9.12),
  (9.10) and (9.13) (`eq_9_12`, `claim_9_4_q`, `claim_9_4_r`, `eq_9_13`); an interval around
  `p_m^L` satisfies (9.10) and (9.13) (`claim_9_4_s`); each such price is a pooling PBE price
  (`claim_9_4_t`); pooling at `p_m^L` and Conclusions 1'-3' (`claim_9_4_u`,
  `claim_9_4_u_welfare`).
* **Footnote 32 (p. 371).** With MWG's intuitive criterion (13.AA.4), a pooling PBE violates it iff
  the pooling price exceeds `p_m^L` (`footnote_9_32`); so it eliminates some pooling equilibria
  (`footnote_9_32_some`: in `lpEx`, pooling at `p_m^L` survives, pooling at `p_m^H` does not) and,
  when (9.11) fails strictly, all of them (`footnote_9_32_all`, `footnote_9_32_all_instance`).
* **Instances.** Linear demand `1 − p`, costs `0` and `1/5`, `δ = 1` (`lpEx`): all hypotheses
  hold, the separating prices are exactly `[1/4, 2/5]` and pooling at `1/2` is an equilibrium for
  `x = 3/4`.

Departures (see the corrections file): (9.9)-(9.10) can also hold at prices above `p_m^H`, so
the separating prices are `[p̿₁, p̄₁]` only below `p_m^L` (`lp_sep_above_counter`: an instance
satisfying all of Tirole's assumptions with a separating PBE at `9/10 > p_m^H`; the refinement
still selects `p̄₁`); the existence of `p̿₁` needs a price where the low type's loss reaches
`δ(M^L − D^L)` (`Interval.low`); "(9.12) violated" is proved in its weak form (every pooling PBE
has `x D₂ᴸ + (1 − x) D₂ᴴ ≤ 0`); the envelope formula is proved at differentiable optimisers
satisfying first-order conditions; welfare uses a consumer surplus with derivative `−Dᵐ`.
-/

namespace TIO.InformationStrategicBehavior

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames MWG.AdverseSelection

/-- **Model** (Tirole, §9.4.1, p. 368). The two-type limit-pricing game. Type `true` is the
low-cost incumbent (`L`), `false` the high-cost one (`H`). `M t p` is type `t`'s first-period
monopoly profit at price `p`, `pm t` its monopoly price, `D1 t` and `D2 t` the incumbent's and
the entrant's second-period duopoly profits (`D2` possibly net of entry costs), `δ` the common
discount factor. -/
structure LPModel where
  /-- `M_1^t(p₁)`. -/
  M : Bool → ℝ → ℝ
  /-- `p_m^t`. -/
  pm : Bool → ℝ
  /-- `D_1^t`. -/
  D1 : Bool → ℝ
  /-- `D_2^t`. -/
  D2 : Bool → ℝ
  /-- `δ`. -/
  δ : ℝ

namespace LPModel

variable (m : LPModel)

/-- `M_1^t ≡ M_1^t(p_m^t)` (Tirole, p. 368). -/
def Mm (t : Bool) : ℝ := m.M t (m.pm t)

/-- The incumbent's total payoff when type `t` charges `p` and the entrant enters (`true`) or
stays out (`false`). -/
def pay (t : Bool) (p : ℝ) (enter : Bool) : ℝ :=
  m.M t p + m.δ * (if enter then m.D1 t else m.Mm t)

/-- The entrant's expected profit from entering when it puts probability `ν` on low cost. -/
def entProfit (ν : ℝ) : ℝ := ν * m.D2 true + (1 - ν) * m.D2 false

/-- The first-period loss `M_1^t − M_1^t(p)` of type `t` (the curves of Figure 9.2). -/
def loss (t : Bool) (p : ℝ) : ℝ := m.Mm t - m.M t p

/-- The gain `δ(M_1^t − D_1^t)` of type `t` from deterring entry. -/
def gain (t : Bool) : ℝ := m.δ * (m.Mm t - m.D1 t)

/-- **Perfect Bayesian equilibrium** (Tirole, §9.4.1, p. 369). Pure strategies: prices `s t`,
entry decisions `e p` and posteriors `μ p` (probability of low cost). (i) Each type's price is
optimal given the entry rule; (ii) Bayes' rule on the equilibrium path (prior `x`); (iii) beliefs
are probabilities and entry is a best response to them. -/
def IsLPPBE (x : ℝ) (s : Bool → ℝ) (e : ℝ → Bool) (μ : ℝ → ℝ) : Prop :=
  (∀ t p, m.pay t p (e p) ≤ m.pay t (s t) (e (s t))) ∧
    (∀ p, s true = p → s false = p → μ p = x) ∧
    (∀ p, s true = p → s false ≠ p → μ p = 1) ∧
    (∀ p, s false = p → s true ≠ p → μ p = 0) ∧
    ∀ p, 0 ≤ μ p ∧ μ p ≤ 1 ∧ (e p = true → 0 ≤ m.entProfit (μ p)) ∧
      (e p = false → m.entProfit (μ p) ≤ 0)

/-- **Separating / pooling** (Tirole, p. 369): the first-period price depends / does not depend
on the type. -/
def IsSeparating (s : Bool → ℝ) : Prop := s true ≠ s false

/-- See `IsSeparating`. -/
def IsPooling (s : Bool → ℝ) : Prop := s true = s false

/-- Tirole's standing assumptions (pp. 368-369): `δ > 0`; `M_1^t` strictly concave, continuous,
maximised at `p_m^t`; `p_m^L < p_m^H`; single crossing; (9.8); `M_1^t > D_1^t`. -/
structure Hyp (m : LPModel) : Prop where
  δ_pos : 0 < m.δ
  conc : ∀ t, StrictConcaveOn ℝ Set.univ (m.M t)
  cont : ∀ t, Continuous (m.M t)
  max : ∀ t p, m.M t p ≤ m.Mm t
  pm_lt : m.pm true < m.pm false
  sc : StrictMono fun p => m.M false p - m.M true p
  d2L : m.D2 true < 0
  d2H : 0 < m.D2 false
  mono : ∀ t, m.D1 t < m.Mm t

/-- The further assumptions of §9.4.1.1 used for the interval `[p̿₁, p̄₁]`: the low type
benefits more from monopoly (`claim_9_4_i`), (9.11), and the low type's first-period loss reaches
`δ(M^L − D^L)` at some price below `p_m^L`. -/
structure Interval (m : LPModel) : Prop where
  hyp : m.Hyp
  gain_lt : m.gain false < m.gain true
  eq911 : m.loss false (m.pm true) < m.gain false
  low : ∃ p₀ ≤ m.pm true, m.gain true ≤ m.loss true p₀

end LPModel

open LPModel

/-! ### Strictly concave functions -/

/-- A strictly concave function maximised at `q` is strictly below its maximum elsewhere. -/
theorem lp_lt_max {f : ℝ → ℝ} {q p : ℝ} (hf : StrictConcaveOn ℝ Set.univ f)
    (hq : ∀ y, f y ≤ f q) (hne : p ≠ q) : f p < f q := by
  have h := hf.2 (Set.mem_univ p) (Set.mem_univ q) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have := hq (1 / 2 * p + 1 / 2 * q)
  linarith

/-- A strictly concave function maximised at `q` is strictly increasing on `(−∞, q]`. -/
theorem lp_strictMonoOn_Iic {f : ℝ → ℝ} {q : ℝ} (hf : StrictConcaveOn ℝ Set.univ f)
    (hq : ∀ y, f y ≤ f q) : StrictMonoOn f (Set.Iic q) := by
  intro a _ b hb hab
  rcases eq_or_lt_of_le (Set.mem_Iic.1 hb) with rfl | hbq
  · exact lp_lt_max hf hq hab.ne
  · have hqa : 0 < q - a := by linarith
    have ht0 : 0 < (q - b) / (q - a) := div_pos (by linarith) hqa
    have ht1 : 0 < 1 - (q - b) / (q - a) := by
      rw [sub_pos, div_lt_one hqa]; linarith
    have h := hf.2 (Set.mem_univ a) (Set.mem_univ q) (hab.trans hbq).ne ht0 ht1 (by ring)
    have hb' : (q - b) / (q - a) * a + (1 - (q - b) / (q - a)) * q = b := by
      field_simp; ring
    simp only [smul_eq_mul, hb'] at h
    have := hq a
    nlinarith [mul_nonneg ht1.le (sub_nonneg.2 this)]

/-- A strictly concave function maximised at `q` is strictly decreasing on `[q, ∞)`. -/
theorem lp_strictAntiOn_Ici {f : ℝ → ℝ} {q : ℝ} (hf : StrictConcaveOn ℝ Set.univ f)
    (hq : ∀ y, f y ≤ f q) : StrictAntiOn f (Set.Ici q) := by
  intro a ha b _ hab
  rcases eq_or_lt_of_le (Set.mem_Ici.1 ha) with rfl | hqa
  · exact lp_lt_max hf hq hab.ne'
  · have hbq : 0 < b - q := by linarith
    have ht0 : 0 < (b - a) / (b - q) := div_pos (by linarith) hbq
    have ht1 : 0 < 1 - (b - a) / (b - q) := by
      rw [sub_pos, div_lt_one hbq]; linarith
    have h := hf.2 (Set.mem_univ q) (Set.mem_univ b) (hqa.trans hab).ne ht0 ht1 (by ring)
    have ha' : (b - a) / (b - q) * q + (1 - (b - a) / (b - q)) * b = a := by
      field_simp; ring
    simp only [smul_eq_mul, ha'] at h
    have := hq b
    nlinarith [mul_nonneg ht0.le (sub_nonneg.2 this)]

namespace LPModel

variable {m : LPModel}

theorem Hyp.loss_nonneg (h : m.Hyp) (t : Bool) (p : ℝ) : 0 ≤ m.loss t p := by
  unfold loss; linarith [h.max t p]

theorem Hyp.loss_self (t : Bool) : m.loss t (m.pm t) = 0 := by
  unfold loss Mm; ring

theorem Hyp.loss_pos (h : m.Hyp) {t : Bool} {p : ℝ} (hp : p ≠ m.pm t) : 0 < m.loss t p := by
  unfold loss Mm; linarith [lp_lt_max (h.conc t) (h.max t) hp]

theorem Hyp.lossAnti (h : m.Hyp) (t : Bool) : StrictAntiOn (m.loss t) (Set.Iic (m.pm t)) :=
  fun _ ha _ hb hab => by
    unfold loss; linarith [lp_strictMonoOn_Iic (h.conc t) (h.max t) ha hb hab]

theorem Hyp.lossMono (h : m.Hyp) (t : Bool) : StrictMonoOn (m.loss t) (Set.Ici (m.pm t)) :=
  fun _ ha _ hb hab => by
    unfold loss; linarith [lp_strictAntiOn_Ici (h.conc t) (h.max t) ha hb hab]

theorem Hyp.gain_pos (h : m.Hyp) (t : Bool) : 0 < m.gain t :=
  mul_pos h.δ_pos (by linarith [h.mono t])

theorem Hyp.continuous_loss (h : m.Hyp) (t : Bool) : Continuous (m.loss t) :=
  continuous_const.sub (h.cont t)

/-- The worst case for the incumbent is entry: `M t p + δ D1 t ≤ pay t p b`. -/
theorem Hyp.pay_ge (h : m.Hyp) (t : Bool) (p : ℝ) (b : Bool) :
    m.M t p + m.δ * m.D1 t ≤ m.pay t p b := by
  have := mul_le_mul_of_nonneg_left (h.mono t).le h.δ_pos.le
  unfold pay
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · simp only [↓reduceIte, le_refl]

/-- The best case for the incumbent is no entry: `pay t p b ≤ M t p + δ Mᵗ`. -/
theorem Hyp.pay_le (h : m.Hyp) (t : Bool) (p : ℝ) (b : Bool) :
    m.pay t p b ≤ m.M t p + m.δ * m.Mm t := by
  have := mul_le_mul_of_nonneg_left (h.mono t).le h.δ_pos.le
  unfold pay
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, le_refl]
  · simp only [↓reduceIte]; linarith

theorem entProfit_one : m.entProfit 1 = m.D2 true := by unfold entProfit; ring

theorem entProfit_zero : m.entProfit 0 = m.D2 false := by unfold entProfit; ring

/-- In a PBE, the entrant stays out after a price at which it is sure the cost is low. -/
theorem IsLPPBE.stay_of_one {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ} (h : m.Hyp)
    (hp : m.IsLPPBE x s e μ) {p : ℝ} (hμ : μ p = 1) : e p = false := by
  cases he : e p
  · rfl
  · have := (hp.2.2.2.2 p).2.2.1 he
    rw [hμ, entProfit_one] at this
    linarith [h.d2L]

/-- In a PBE, the entrant enters after a price at which it is sure the cost is high. -/
theorem IsLPPBE.enter_of_zero {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ} (h : m.Hyp)
    (hp : m.IsLPPBE x s e μ) {p : ℝ} (hμ : μ p = 0) : e p = true := by
  cases he : e p
  · have := (hp.2.2.2.2 p).2.2.2 he
    rw [hμ, entProfit_zero] at this
    linarith [h.d2H]
  · rfl

end LPModel

/-! ### The model: (9.8), footnote 26, the two kinds of equilibria -/

/-- **(9.8)** (Tirole, §9.4.1, p. 368). Under symmetric information the entrant enters iff the
incumbent's cost is high: entering is strictly profitable against the high type and strictly
unprofitable against the low type. -/
theorem eq_9_8 {m : LPModel} (h : m.Hyp) : m.entProfit 1 < 0 ∧ 0 < m.entProfit 0 := by
  rw [LPModel.entProfit_one, LPModel.entProfit_zero]; exact ⟨h.d2L, h.d2H⟩

/-- **Footnote 26** (Tirole, p. 368) and the comparative statics of Chapter 1 quoted on p. 368.
With `M_1^t(p₁) = (p₁ − c_1^t)Dᵐ(p₁)`, strictly decreasing demand differentiable at the monopoly
prices with negative slope, and `c^L < c^H`, the monopoly prices (maximisers) satisfy
`p_m^L < p_m^H`. -/
theorem footnote_9_26 {Dm : ℝ → ℝ} {cL cH pL pH dL dH : ℝ} (hc : cL < cH)
    (hD : StrictAnti Dm) (hdL : HasDerivAt Dm dL pL) (hdH : HasDerivAt Dm dH pH) (hdL0 : dL < 0)
    (hmL : ∀ p, (p - cL) * Dm p ≤ (pL - cL) * Dm pL)
    (hmH : ∀ p, (p - cH) * Dm p ≤ (pH - cH) * Dm pH) : pL < pH := by
  have hw : pL ≤ pH := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hmL pH
    have h2 := hmH pL
    have h3 := hD hlt
    nlinarith
  rcases eq_or_lt_of_le hw with heq | hlt
  · exfalso
    subst heq
    have dL' : HasDerivAt (fun p => (p - cL) * Dm p) (1 * Dm pL + (pL - cL) * dL) pL :=
      ((hasDerivAt_id pL).sub_const cL).mul hdL
    have dH' : HasDerivAt (fun p => (p - cH) * Dm p) (1 * Dm pL + (pL - cH) * dL) pL :=
      ((hasDerivAt_id pL).sub_const cH).mul hdL
    have hL0 : 1 * Dm pL + (pL - cL) * dL = 0 :=
      (IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmL) dL')
    have hH0 : 1 * Dm pL + (pL - cH) * dL = 0 :=
      (IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmH) dH')
    nlinarith
  · exact hlt

namespace LPModel

variable {m : LPModel} {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ}

/-- **Claim** (Tirole, §9.4.1, p. 369). In a separating equilibrium the price fully reveals the
cost (posterior `1` after the low type's price, `0` after the high type's); in a pooling
equilibrium the posterior equals the prior `x`. -/
theorem claim_9_4_c (hp : m.IsLPPBE x s e μ) :
    (IsSeparating s → μ (s true) = 1 ∧ μ (s false) = 0) ∧
      (IsPooling s → μ (s true) = x) := by
  refine ⟨fun hs => ⟨hp.2.2.1 _ rfl hs.symm, hp.2.2.2.1 _ rfl hs⟩, fun hs => hp.2.1 _ rfl hs.symm⟩

/-- **Claim** (Tirole, §9.4.1, p. 369). Necessary conditions for a separating PBE: the high type
charges `p_m^H` and induces entry, the low type deters entry, and the low type's price satisfies
(9.9) and (9.10). -/
theorem claim_9_4_d (h : m.Hyp) (hp : m.IsLPPBE x s e μ) (hs : IsSeparating s) :
    s false = m.pm false ∧ e (s false) = true ∧ e (s true) = false ∧
      m.gain false ≤ m.loss false (s true) ∧ m.loss true (s true) ≤ m.gain true := by
  obtain ⟨h1, h0⟩ := claim_9_4_c hp
  have eH := hp.enter_of_zero h (h1 hs).2
  have eL := hp.stay_of_one h (h1 hs).1
  have hH := hp.1 false (m.pm false)
  have hL := hp.1 true (m.pm true)
  have hdevH := hp.1 false (s true)
  have gH := h.pay_ge false (m.pm false) (e (m.pm false))
  have gL := h.pay_ge true (m.pm true) (e (m.pm true))
  rw [eH] at hH hdevH
  rw [eL] at hL hdevH
  have pH : m.pay false (s false) true = m.M false (s false) + m.δ * m.D1 false := by
    simp [pay]
  have pL : m.pay true (s true) false = m.M true (s true) + m.δ * m.Mm true := by simp [pay]
  have pD : m.pay false (s true) false = m.M false (s true) + m.δ * m.Mm false := by simp [pay]
  rw [pH] at hH hdevH
  rw [pL] at hL
  rw [pD] at hdevH
  refine ⟨?_, eH, eL, ?_, ?_⟩
  · by_contra hne
    have := lp_lt_max (h.conc false) (h.max false) hne
    have hMm : m.Mm false = m.M false (m.pm false) := rfl
    linarith
  · unfold loss gain; nlinarith [h.max false (s false)]
  · have hMm : m.Mm true = m.M true (m.pm true) := rfl
    unfold loss gain; linarith

end LPModel

open LPModel

/-- **(9.9)** (Tirole, §9.4.1, p. 369). In a separating PBE the high type does not want to mimic
the low type: `M^H − M^H(p₁ᴸ) ≥ δ(M^H − D^H)`. -/
theorem eq_9_9 {m : LPModel} {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ} (h : m.Hyp)
    (hp : m.IsLPPBE x s e μ) (hs : IsSeparating s) :
    m.Mm false - m.M false (s true) ≥ m.δ * (m.Mm false - m.D1 false) :=
  (claim_9_4_d h hp hs).2.2.2.1

/-- **(9.10)** (Tirole, §9.4.1, p. 369). In a separating PBE the low type prefers its price to
its monopoly price followed (at worst) by entry: `M^L − M^L(p₁ᴸ) ≤ δ(M^L − D^L)`. -/
theorem eq_9_10 {m : LPModel} {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ} (h : m.Hyp)
    (hp : m.IsLPPBE x s e μ) (hs : IsSeparating s) :
    m.Mm true - m.M true (s true) ≤ m.δ * (m.Mm true - m.D1 true) :=
  (claim_9_4_d h hp hs).2.2.2.2

namespace LPModel

variable {m : LPModel}

/-- The separating profile of §9.4.1.2: low type `pL`, high type `p_m^H`. -/
def sepStrat (pL : ℝ) : Bool → ℝ := fun t => if t then pL else m.pm false

/-- Beliefs of §9.4.1.2: low cost after `pL`, high cost (`x' = 0`) after every other price. -/
noncomputable def sepBel (pL : ℝ) : ℝ → ℝ := fun p => if p = pL then 1 else 0

/-- Entry after every price except `pL`. -/
noncomputable def sepEntry (pL : ℝ) : ℝ → Bool := fun p => if p = pL then false else true

/-- **Claim** (Tirole, §9.4.1.2, p. 370). The necessary conditions are sufficient: if `p₁ᴸ`
satisfies (9.9) and (9.10), then the high type charging `p_m^H`, the low type charging `p₁ᴸ`, the
off-path belief `x' = 0` and entry iff `p₁ ≠ p₁ᴸ` form a separating PBE, for every prior `x`.
All deviations to every real price are checked. -/
theorem claim_9_4_k (h : m.Hyp) {pL : ℝ} (h99 : m.gain false ≤ m.loss false pL)
    (h910 : m.loss true pL ≤ m.gain true) (x : ℝ) :
    m.IsLPPBE x (m.sepStrat pL) (sepEntry pL) (sepBel pL) ∧ IsSeparating (m.sepStrat pL) := by
  have hne : m.pm false ≠ pL := by
    intro heq
    have := h.gain_pos false
    rw [← heq, Hyp.loss_self] at h99
    linarith
  have hst : m.sepStrat pL true = pL := rfl
  have hsf : m.sepStrat pL false = m.pm false := rfl
  have eL : sepEntry pL pL = false := by simp [sepEntry]
  have eH : sepEntry pL (m.pm false) = true := by simp [sepEntry, hne]
  refine ⟨⟨fun t p => ?_, fun p h1 h2 => ?_, fun p h1 _ => ?_, fun p h1 h2 => ?_,
    fun p => ?_⟩, ?_⟩
  · by_cases hp : p = pL
    · subst hp
      cases t
      · rw [hsf, eH, eL]
        simp only [pay, ↓reduceIte, Bool.false_eq_true]
        unfold loss gain at h99; unfold Mm at h99 ⊢; linarith
      · rw [hst]
    · have he : sepEntry pL p = true := by simp [sepEntry, hp]
      rw [he]
      cases t
      · rw [hsf, eH]
        simp only [pay, ↓reduceIte]
        have := h.max false p
        have hMm : m.Mm false = m.M false (m.pm false) := rfl
        linarith
      · rw [hst, eL]
        simp only [pay, ↓reduceIte, Bool.false_eq_true]
        unfold loss gain at h910
        have := h.max true p
        unfold Mm at h910 this ⊢
        nlinarith [h.max true p]
  · rw [hst] at h1; rw [hsf] at h2; exact absurd (h2.trans h1.symm) hne
  · rw [hst] at h1; simp [sepBel, ← h1]
  · rw [hsf] at h1; rw [hst] at h2; simp [sepBel, ← h1, hne]
  · by_cases hp : p = pL
    · simp only [sepBel, sepEntry, hp, ↓reduceIte, zero_le_one, le_refl, Bool.false_eq_true,
        false_imp_iff, entProfit_one, true_and, forall_const]
      exact h.d2L.le
    · simp only [sepBel, sepEntry, hp, ↓reduceIte, le_refl, zero_le_one, entProfit_zero,
        forall_const, Bool.true_eq_false, false_imp_iff, and_true, true_and]
      exact h.d2H.le
  · exact fun heq => hne heq.symm

end LPModel

open LPModel

/-- **(9.11)** (Tirole, §9.4.1, p. 369). Under the standing assumptions, (9.11),
`M^H − M^H(p_m^L) < δ(M^H − D^H)`, holds iff there is no separating PBE in which each type
charges its full-information monopoly price. -/
theorem eq_9_11 {m : LPModel} (h : m.Hyp) (x : ℝ) :
    m.Mm false - m.M false (m.pm true) < m.δ * (m.Mm false - m.D1 false) ↔
      ¬ ∃ e μ, m.IsLPPBE x m.pm e μ := by
  constructor
  · rintro h11 ⟨e, μ, hp⟩
    have := (claim_9_4_d h hp h.pm_lt.ne).2.2.2.1
    unfold loss gain at this
    linarith
  · intro hno
    by_contra h11
    rw [not_lt] at h11
    have h910 : m.loss true (m.pm true) ≤ m.gain true := by
      rw [Hyp.loss_self]; exact (h.gain_pos true).le
    have hk := (claim_9_4_k h (pL := m.pm true) h11 h910 x).1
    have hs : m.sepStrat (m.pm true) = m.pm := by
      funext t; cases t <;> rfl
    rw [hs] at hk
    exact hno ⟨_, _, hk⟩

/-! ### Bridge to MWG's signalling games (Appendix A to Chapter 13) -/

/-- The limit-pricing game as an MWG `SignalingGame`: the incumbent's type is `Bool`, its action
a price in `ℝ`, the single responder (`Unit`) chooses to enter (`true`) or not; the entrant's
payoff is `D2 θ` after entry and `0` otherwise. -/
def lpGame (m : LPModel) : SignalingGame Bool ℝ Unit (fun _ => Bool) where
  u1 a s θ := m.pay θ a (s ())
  u _ _ s θ := if s () then m.D2 θ else 0

/-- The prior: low cost with probability `x`. -/
def lpPrior (x : ℝ) : Bool → ℝ := fun θ => if θ then x else 1 - x

/-- Beliefs `μ p` on low cost as an MWG belief system. -/
def lpBel (μ : ℝ → ℝ) : ℝ → Bool → ℝ := fun a θ => if θ then μ a else 1 - μ a

/-- The entrant's response is an MWG Nash equilibrium of the response game iff it is a best
response to the posterior. -/
theorem lp_nash_iff (m : LPModel) (μ : ℝ → ℝ) (a : ℝ) (b : Bool) :
    IsNashEquilibrium ((lpGame m).responseGame a (lpBel μ a)) (fun _ => b) ↔
      (b = true → 0 ≤ m.entProfit (μ a)) ∧ (b = false → m.entProfit (μ a) ≤ 0) := by
  have key : ∀ c : Bool, ((lpGame m).responseGame a (lpBel μ a)).payoff ()
      (Function.update (fun _ => b) () c) = if c then m.entProfit (μ a) else 0 := by
    intro c
    cases c <;> simp [SignalingGame.responseGame, lpGame, lpBel, entProfit]
  have key' : ((lpGame m).responseGame a (lpBel μ a)).payoff () (fun _ => b) =
      if b then m.entProfit (μ a) else 0 := by
    have : (fun _ : Unit => b) = Function.update (fun _ => b) () b := by
      funext u; simp
    rw [this, key]
  unfold IsNashEquilibrium
  constructor
  · intro hN
    have h1 := hN () true
    have h0 := hN () false
    rw [key, key'] at h1 h0
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact ⟨fun h => (by cases h), fun _ => h1⟩
    · simp only [↓reduceIte, Bool.false_eq_true] at h0
      exact ⟨fun _ => h0, fun h => (by cases h)⟩
  · rintro ⟨hT, hF⟩ i c
    cases i
    rw [key, key']
    cases b <;> cases c <;> simp_all

/-- **Bridge** (Tirole, p. 369; MWG, Appendix A to Chapter 13, p. 468). For a nondegenerate prior
`0 < x < 1`, Tirole's perfect Bayesian equilibrium of the limit-pricing game is exactly MWG's
pure-strategy PBE `SignalingGame.IsPBE` of `lpGame`. -/
theorem isLPPBE_iff_isPBE (m : LPModel) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (s : Bool → ℝ)
    (e : ℝ → Bool) (μ : ℝ → ℝ) :
    m.IsLPPBE x s e μ ↔ (lpGame m).IsPBE (lpPrior x) s (fun a _ => e a) (lpBel μ) := by
  have hsum : ∀ a, ∑ θ' ∈ Finset.univ.filter (fun θ' => s θ' = a), lpPrior x θ' =
      (if s true = a then x else 0) + (if s false = a then 1 - x else 0) := by
    intro a
    rw [Finset.sum_filter, Fintype.sum_bool]
    simp [lpPrior]
  have hbel : ∀ a, SignalingGame.IsBeliefOn Set.univ (lpBel μ a) ↔ 0 ≤ μ a ∧ μ a ≤ 1 := by
    intro a
    simp only [SignalingGame.IsBeliefOn, lpBel, Fintype.sum_bool, Set.mem_univ, implies_true,
      and_true, ↓reduceIte, Bool.false_eq_true, Bool.forall_bool]
    constructor
    · rintro ⟨⟨h0, h1⟩, _⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h0, h1⟩; exact ⟨⟨by linarith, h0⟩, by ring⟩
  constructor
  · rintro ⟨hi, hpool, hL, hH, hb⟩
    refine ⟨fun θ a => hi θ a, fun a θ _ => ?_, fun a => ⟨(hbel a).2 ⟨(hb a).1, (hb a).2.1⟩,
      (lp_nash_iff m μ a (e a)).2 (hb a).2.2⟩⟩
    rw [hsum]
    by_cases h1 : s true = a <;> by_cases h2 : s false = a
    · have hμ := hpool a h1 h2; cases θ <;> simp [lpBel, lpPrior, h1, h2, hμ]
    · have hμ := hL a h1 h2; cases θ <;> simp [lpBel, lpPrior, h1, h2, hμ]
    · have hμ := hH a h2 h1; cases θ <;> simp [lpBel, lpPrior, h1, h2, hμ]
    · cases θ <;> simp [h1, h2]
  · rintro ⟨hi, hbayes, hresp⟩
    refine ⟨fun t p => hi t p, fun p h1 h2 => ?_, fun p h1 h2 => ?_, fun p h1 h2 => ?_,
      fun p => ?_⟩
    · have := hbayes p true ⟨true, h1⟩
      rw [hsum] at this
      simpa [lpBel, lpPrior, h1, h2] using this
    · have := hbayes p true ⟨true, h1⟩
      rw [hsum] at this
      simp only [lpBel, lpPrior, h1, h2, ↓reduceIte, add_zero] at this
      field_simp at this
      exact this
    · have := hbayes p true ⟨false, h1⟩
      rw [hsum] at this
      simp only [lpBel, h1, h2, ↓reduceIte, zero_add] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by linarith)
    · obtain ⟨hB, hN⟩ := hresp p
      exact ⟨((hbel p).1 hB).1, ((hbel p).1 hB).2, (lp_nash_iff m μ p (e p)).1 hN⟩

/-! ### §9.4.1.1: the interval of separating prices -/

/-- **Claim** (Tirole, §9.4.1.1, p. 369): the sorting (single-crossing) condition. With
`M_1^t(p₁) = (p₁ − c_1^t)Dᵐ(p₁)` and `dDᵐ/dp₁ < 0`, the cross partial
`∂²[(p₁ − c₁)Dᵐ(p₁)]/∂p₁∂c₁` equals `−dDᵐ/dp₁ > 0`, and
`∂[M_1^H(p₁) − M_1^L(p₁)]/∂p₁ = (c^L − c^H) dDᵐ/dp₁ > 0`. -/
theorem claim_9_4_f {Dm : ℝ → ℝ} {cL cH p d : ℝ} (hc : cL < cH) (hD : HasDerivAt Dm d p)
    (hd : d < 0) :
    (∀ c, HasDerivAt (fun c' => Dm p + (p - c') * d) (-d) c) ∧ 0 < -d ∧
      HasDerivAt (fun q => (q - cH) * Dm q - (q - cL) * Dm q) ((cL - cH) * d) p ∧
      0 < (cL - cH) * d := by
  refine ⟨fun c => ?_, by linarith, ?_, mul_pos_of_neg_of_neg (by linarith) hd⟩
  · have := ((hasDerivAt_id' c).const_sub p).mul_const d
    have h2 := this.const_add (Dm p)
    convert h2 using 1; ring
  · have hfun : (fun q => (q - cH) * Dm q - (q - cL) * Dm q) = fun q => (cL - cH) * Dm q := by
      funext q; ring
    rw [hfun]
    exact hD.const_mul _

/-- **Claim** (Tirole, §9.4.1.1, p. 369), global form: with strictly decreasing demand and
`c^L < c^H`, `M_1^H − M_1^L` is strictly increasing (the `sc` field of `LPModel.Hyp`). -/
theorem claim_9_4_f_strictMono {Dm : ℝ → ℝ} {cL cH : ℝ} (hc : cL < cH) (hD : StrictAnti Dm) :
    StrictMono fun q => (q - cH) * Dm q - (q - cL) * Dm q := by
  intro a b hab
  have := hD hab
  simp only
  nlinarith

/-- **Claim** (Tirole, §9.4.1.1, p. 369). The curves `y = M^L − M^L(p₁ᴸ)` and
`y = M^H − M^H(p₁ᴸ)` cross at most once. -/
theorem claim_9_4_g {m : LPModel} (h : m.Hyp) {p q : ℝ} (hp : m.loss true p = m.loss false p)
    (hq : m.loss true q = m.loss false q) : p = q := by
  apply h.sc.injective
  simp only [loss] at hp hq ⊢
  linarith

/-- Below `p_m^L` the low type's loss is below the high type's, strictly below `p_m^L`. -/
theorem lp_loss_le {m : LPModel} (h : m.Hyp) {p : ℝ} (hp : p < m.pm true) :
    m.loss true p < m.loss false p := by
  have h1 := h.sc hp
  have h2 := h.loss_nonneg false (m.pm true)
  simp only [loss, Mm] at h2 ⊢
  simp only at h1
  linarith

/-- **Claim** (Tirole, §9.4.1, p. 369, derived in §9.4.1.1, pp. 369-370). Under the assumptions
`Interval` (including (9.11) and `M^L − D^L > M^H − D^H`), there are prices `p̿₁ < p̄₁ < p_m^L`
with `M^L − M^L(p̿₁) = δ(M^L − D^L)` and `M^H − M^H(p̄₁) = δ(M^H − D^H)` such that a price
`p₁ ≤ p_m^L` satisfies (9.9) and (9.10) iff `p₁ ∈ [p̿₁, p̄₁]`. -/
theorem claim_9_4_e {m : LPModel} (hI : m.Interval) :
    ∃ pbb pbar, pbb < pbar ∧ pbar < m.pm true ∧ m.loss true pbb = m.gain true ∧
      m.loss false pbar = m.gain false ∧ ∀ p ≤ m.pm true,
        (m.gain false ≤ m.loss false p ∧ m.loss true p ≤ m.gain true ↔ pbb ≤ p ∧ p ≤ pbar) := by
  have h := hI.hyp
  obtain ⟨p₀, hp₀, hlow⟩ := hI.low
  have hle₀ : m.loss true p₀ ≤ m.loss false p₀ := by
    rcases eq_or_lt_of_le hp₀ with heq | hlt
    · rw [heq, Hyp.loss_self]; exact h.loss_nonneg _ _
    · exact (lp_loss_le h hlt).le
  have hg := hI.gain_lt
  have h911 := hI.eq911
  obtain ⟨pbar, ⟨hb1, hb2⟩, hbv⟩ := intermediate_value_Icc' hp₀
    (h.continuous_loss false).continuousOn ⟨h911.le, by linarith⟩
  obtain ⟨pbb, ⟨hc1, hc2⟩, hcv⟩ := intermediate_value_Icc' hp₀
    (h.continuous_loss true).continuousOn ⟨by rw [Hyp.loss_self]; exact (h.gain_pos true).le,
      hlow⟩
  have hbar : pbar < m.pm true := by
    rcases eq_or_lt_of_le hb2 with heq | hlt
    · rw [heq] at hbv; linarith
    · exact hlt
  have hpmH : m.pm true ≤ m.pm false := h.pm_lt.le
  have hbb : pbb < pbar := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := lp_loss_le h hbar
    have h2 := (h.lossAnti true).antitoneOn (Set.mem_Iic.2 hbar.le) (Set.mem_Iic.2 hc2) hle
    linarith
  refine ⟨pbb, pbar, hbb, hbar, hcv, hbv, fun p hp => ?_⟩
  rw [← hbv, ← hcv, (h.lossAnti false).le_iff_ge (Set.mem_Iic.2 (hbar.le.trans hpmH))
    (Set.mem_Iic.2 (hp.trans hpmH)), (h.lossAnti true).le_iff_ge (Set.mem_Iic.2 hp)
    (Set.mem_Iic.2 hc2)]
  exact and_comm

/-- The low type's first-period profit at any price satisfying (9.9), other than `p̄₁`, is
strictly below its profit at `p̄₁`. -/
theorem lp_low_lt_pbar {m : LPModel} (h : m.Hyp) {pbar p : ℝ} (hpbar : pbar < m.pm true)
    (hbar : m.loss false pbar = m.gain false) (h99 : m.gain false ≤ m.loss false p)
    (hne : p ≠ pbar) : m.M true p < m.M true pbar := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lp_strictMonoOn_Iic (h.conc true) (h.max true)
      (Set.mem_Iic.2 (hlt.trans hpbar).le) (Set.mem_Iic.2 hpbar.le) hlt
  · have hpH : m.pm false < p := by
      by_contra hle
      rw [not_lt] at hle
      have := (h.lossAnti false) (Set.mem_Iic.2 (hpbar.trans h.pm_lt).le) (Set.mem_Iic.2 hle) hgt
      linarith
    have hsc := h.sc hgt
    simp only [loss] at hbar h99
    simp only at hsc
    linarith

/-- **Claim** (Tirole, §9.4.1.1, p. 370). `p̄₁` is the least-cost separating price: among all
prices satisfying (9.9) the low type's first-period profit is highest at `p̄₁`, uniquely. -/
theorem claim_9_4_j {m : LPModel} (h : m.Hyp) {pbar : ℝ} (hpbar : pbar < m.pm true)
    (hbar : m.loss false pbar = m.gain false) :
    m.gain false ≤ m.loss false pbar ∧ ∀ p, m.gain false ≤ m.loss false p → p ≠ pbar →
      m.M true p < m.M true pbar :=
  ⟨hbar.ge, fun _ h99 hne => lp_low_lt_pbar h hpbar hbar h99 hne⟩

/-- **Figure 9.2** (Tirole, p. 370). The two U-shaped loss curves have minimum `0` at `p_m^L` and
`p_m^H`; the horizontal lines satisfy `δ(M^L − D^L) > δ(M^H − D^H) > 0`; and
`p̿₁ < p̄₁ < p_m^L < p_m^H`, where the low type's curve meets the upper line at `p̿₁` and the
high type's curve meets the lower line at `p̄₁`. -/
theorem figure_9_2 {m : LPModel} (hI : m.Interval) :
    (∀ t p, 0 ≤ m.loss t p) ∧ (∀ t, m.loss t (m.pm t) = 0) ∧
      0 < m.gain false ∧ m.gain false < m.gain true ∧
      ∃ pbb pbar, pbb < pbar ∧ pbar < m.pm true ∧ m.pm true < m.pm false ∧
        m.loss true pbb = m.gain true ∧ m.loss false pbar = m.gain false := by
  obtain ⟨pbb, pbar, h1, h2, h3, h4, _⟩ := claim_9_4_e hI
  exact ⟨hI.hyp.loss_nonneg, fun _ => Hyp.loss_self _, hI.hyp.gain_pos false, hI.gain_lt,
    pbb, pbar, h1, h2, hI.hyp.pm_lt, h3, h4⟩

/-- **Claim** (Tirole, §9.4.1.1, pp. 369-370): the envelope computation. Let
`M₁(c) = (pᵐ(c) − c)Dᵐ(pᵐ(c))` and `D₁(c) = (p₁ᵈ(c) − c)D₁(p₁ᵈ(c), p₂ᵈ(c))`, with
differentiable optimisers satisfying the first-order conditions
`Dᵐ + (pᵐ − c)Dᵐ' = 0` and `D₁ + (p₁ᵈ − c)∂D₁/∂p₁ = 0`. Then
`d[M₁ − D₁]/dc = −Dᵐ(pᵐ) + D₁(p₁ᵈ, p₂ᵈ) − (p₁ᵈ − c)(∂D₁/∂p₂)(∂p₂ᵈ/∂c)`. -/
theorem claim_9_4_h {Dm : ℝ → ℝ} {D1 : ℝ × ℝ → ℝ} {pm p1 p2 : ℝ → ℝ}
    {c dm pm' p1' p2' a b : ℝ} (hDm : HasDerivAt Dm dm (pm c)) (hpm : HasDerivAt pm pm' c)
    (hD1 : HasFDerivAt D1 (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p1 c, p2 c))
    (hp1 : HasDerivAt p1 p1' c) (hp2 : HasDerivAt p2 p2' c)
    (focM : Dm (pm c) + (pm c - c) * dm = 0) (focD : D1 (p1 c, p2 c) + (p1 c - c) * a = 0) :
    HasDerivAt (fun c => (pm c - c) * Dm (pm c) - (p1 c - c) * D1 (p1 c, p2 c))
      (-Dm (pm c) + D1 (p1 c, p2 c) - (p1 c - c) * b * p2') c := by
  have hM := (hpm.sub (hasDerivAt_id' c)).mul (hDm.comp c hpm)
  have hcomp := hD1.comp_hasDerivAt c (hp1.prodMk hp2)
  have hD := (hp1.sub (hasDerivAt_id' c)).mul hcomp
  have := hM.sub hD
  refine this.congr_deriv ?_
  simp only [Function.comp_apply, Pi.sub_apply]
  simp
  linear_combination pm' * focM - p1' * focD

/-- **Claim** (Tirole, §9.4.1.1, p. 370). If on `[c^L, c^H]` the derivative of `M₁ − D₁` has the
form `−Dᵐ(pᵐ) + D₁(p₁ᵈ, p₂ᵈ) − T` with the third term `T ≥ 0` (presumably, since `p₁ᵈ − c₁ > 0`,
`∂D₁/∂p₂ > 0`, `∂p₂ᵈ/∂c₁ > 0`), monopoly demand at least duopoly demand, and one of the two
strict at each cost, then `M₁ − D₁` strictly decreases in `c₁`, so
`M^L − D^L > M^H − D^H`. -/
theorem claim_9_4_i {g X Y T : ℝ → ℝ} {cL cH : ℝ} (hc : cL < cH)
    (hg : ∀ c ∈ Set.Icc cL cH, HasDerivAt g (-X c + Y c - T c) c)
    (hXY : ∀ c ∈ Set.Icc cL cH, Y c ≤ X c) (hT : ∀ c ∈ Set.Icc cL cH, 0 ≤ T c)
    (hstrict : ∀ c ∈ Set.Icc cL cH, Y c < X c ∨ 0 < T c) : g cH < g cL := by
  have hanti : StrictAntiOn g (Set.Icc cL cH) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc cL cH)
      (fun c hc' => (hg c hc').continuousAt.continuousWithinAt)
    intro c hc'
    rw [interior_Icc] at hc'
    have hm := Set.Ioo_subset_Icc_self hc'
    rw [(hg c hm).deriv]
    rcases hstrict c hm with h1 | h1 <;> linarith [hXY c hm, hT c hm]
  exact hanti (Set.left_mem_Icc.2 hc.le) (Set.right_mem_Icc.2 hc.le) hc

/-- An instance of the hypotheses of `claim_9_4_h`/`claim_9_4_i`: demand `1 − p`, a
market-sharing duopoly `D₁(p₁, p₂) = (1 − p₁)/2` (so the third term vanishes),
`M₁(c) − D₁(c) = (1 − c)²/8`, strictly decreasing on `[0, 1/2]`. -/
theorem claim_9_4_i_instance :
    (fun c : ℝ => (1 - c) ^ 2 / 8) (1 / 2) < (fun c : ℝ => (1 - c) ^ 2 / 8) 0 := by
  refine claim_9_4_i (g := fun c : ℝ => (1 - c) ^ 2 / 8) (X := fun c => (1 - c) / 2)
    (Y := fun c => (1 - c) / 4) (T := fun _ => 0) (cL := 0) (cH := 1 / 2)
    (by norm_num) (fun c _ => ?_) (fun c hc => ?_) (fun _ _ => le_refl _) (fun c hc => ?_)
  · have := ((hasDerivAt_id' c).const_sub 1).pow 2 |>.div_const 8
    convert this using 1; simp; ring
  · linarith [hc.2]
  · left; linarith [hc.2]

/-! ### §9.4.1.2: the reasonable separating equilibrium and its properties -/

/-- MWG's strict domination (13.AA.1) in `lpGame`: price `p` is strictly dominated for type `t`
iff its best case (no entry) is worse than the worst case (entry) at `p_m^t`. -/
theorem lp_dominatedFor_iff {m : LPModel} (h : m.Hyp) (p : ℝ) (t : Bool) :
    (lpGame m).DominatedFor (fun _ => Set.univ) p t ↔
      m.M t p + m.δ * m.Mm t < m.Mm t + m.δ * m.D1 t := by
  have hMm : m.Mm t = m.M t (m.pm t) := rfl
  constructor
  · rintro ⟨a', ha'⟩
    have := ha' (fun _ => false) trivial (fun _ => true) trivial
    simp only [lpGame, pay, Bool.false_eq_true, ↓reduceIte] at this
    linarith [h.max t a']
  · intro hlt
    refine ⟨m.pm t, fun s _ s' _ => ?_⟩
    change m.pay t p (s ()) < m.pay t (m.pm t) (s' ())
    linarith [h.pay_le t p (s ()), h.pay_ge t (m.pm t) (s' ())]

/-- **Claim** (Tirole, §9.4.1.2, p. 370). A price `p₁ < p̄₁` is dominated for the high type:
`M^H + δD^H > M^H(p₁) + δM^H`, i.e. strictly dominated by `p_m^H` in the sense of MWG
(13.AA.1). -/
theorem claim_9_4_l {m : LPModel} (h : m.Hyp) {pbar p : ℝ} (hpbar : pbar ≤ m.pm false)
    (hbar : m.loss false pbar = m.gain false) (hp : p < pbar) :
    m.Mm false + m.δ * m.D1 false > m.M false p + m.δ * m.Mm false ∧
      (lpGame m).DominatedFor (fun _ => Set.univ) p false := by
  have hl := (h.lossAnti false) (Set.mem_Iic.2 (hp.le.trans hpbar)) (Set.mem_Iic.2 hpbar) hp
  have key : m.M false p + m.δ * m.Mm false < m.Mm false + m.δ * m.D1 false := by
    simp only [loss, gain] at hl hbar; nlinarith
  exact ⟨key, (lp_dominatedFor_iff h p false).2 key⟩

/-- **Claim** (Tirole, §9.4.1.2, pp. 370-371). Uniqueness of the reasonable separating equilibrium:
in any separating PBE whose beliefs are reasonable in MWG's sense (positive weight only on types
for which the price is not strictly dominated, `SignalingGame.ReasonableBeliefs` relative to
`typesUndominated`), the high type charges `p_m^H` and the low type charges exactly `p̄₁`. -/
theorem claim_9_4_m {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} {pbar : ℝ} (hpbar : pbar < m.pm true) (hbar : m.loss false pbar = m.gain false)
    (hp : m.IsLPPBE x s e μ) (hs : IsSeparating s)
    (hr : SignalingGame.ReasonableBeliefs (lpGame m).typesUndominated (lpBel μ)) :
    s true = pbar ∧ s false = m.pm false := by
  obtain ⟨hsH, _, eL, h99, h910⟩ := claim_9_4_d h hp hs
  refine ⟨?_, hsH⟩
  by_contra hne
  have hlt := lp_low_lt_pbar h hpbar hbar h99 hne
  have hU : IsOpen {p | m.M true (s true) < m.M true p} := isOpen_lt continuous_const (h.cont true)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU pbar hlt
  have hmem : pbar - ε / 2 ∈ Metric.ball pbar ε := by
    rw [Metric.mem_ball, Real.dist_eq, show pbar - ε / 2 - pbar = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]
    linarith
  have hp' : m.M true (s true) < m.M true (pbar - ε / 2) := hball hmem
  have hp'lt : pbar - ε / 2 < pbar := by linarith
  have hdomH := (claim_9_4_l h (hpbar.trans h.pm_lt).le hbar hp'lt).2
  have hT : true ∈ (lpGame m).typesUndominated (pbar - ε / 2) := by
    change ¬ _
    rw [lp_dominatedFor_iff h]
    simp only [loss, gain] at h910
    intro hc
    linarith
  have hμ1 : μ (pbar - ε / 2) = 1 := by
    by_contra hne1
    have hle := (hp.2.2.2.2 (pbar - ε / 2)).2.1
    have hpos : 0 < lpBel μ (pbar - ε / 2) false := by
      simp only [lpBel, Bool.false_eq_true, ↓reduceIte]
      exact sub_pos.2 (lt_of_le_of_ne hle hne1)
    exact hr _ ⟨true, hT⟩ false hpos hdomH
  have he' := hp.stay_of_one h hμ1
  have hdev := hp.1 true (pbar - ε / 2)
  rw [he', eL] at hdev
  simp only [pay, Bool.false_eq_true, ↓reduceIte] at hdev
  linarith

namespace LPModel

/-- The beliefs supporting the reasonable separating equilibrium: low cost after `p̄₁` and after
every price that is strictly dominated for the high type, high cost otherwise. -/
noncomputable def reasBel (m : LPModel) (pbar : ℝ) : ℝ → ℝ :=
  fun p => if p = pbar ∨ m.gain false < m.loss false p then 1 else 0

/-- Entry iff the belief `reasBel` puts weight on high cost. -/
noncomputable def reasEntry (m : LPModel) (pbar : ℝ) : ℝ → Bool :=
  fun p => if p = pbar ∨ m.gain false < m.loss false p then false else true

end LPModel

/-- **Claim** (Tirole, §9.4.1.2, pp. 370-371). Existence of the reasonable separating equilibrium:
the high type at `p_m^H`, the low type at `p̄₁`, beliefs `reasBel` form a separating PBE whose
beliefs are reasonable in MWG's sense. -/
theorem claim_9_4_m_exists {m : LPModel} (h : m.Hyp) {pbar : ℝ} (hpbar : pbar < m.pm true)
    (hbar : m.loss false pbar = m.gain false) (h910 : m.loss true pbar ≤ m.gain true) (x : ℝ) :
    m.IsLPPBE x (m.sepStrat pbar) (m.reasEntry pbar) (m.reasBel pbar) ∧
      IsSeparating (m.sepStrat pbar) ∧
      SignalingGame.ReasonableBeliefs (lpGame m).typesUndominated (lpBel (m.reasBel pbar)) := by
  have hne : m.pm false ≠ pbar := (hpbar.trans h.pm_lt).ne'
  have hCH : ¬ (m.pm false = pbar ∨ m.gain false < m.loss false (m.pm false)) := by
    rw [Hyp.loss_self]
    rintro (h1 | h1)
    · exact hne h1
    · linarith [h.gain_pos false]
  have hst : m.sepStrat pbar true = pbar := rfl
  have hsf : m.sepStrat pbar false = m.pm false := rfl
  have eL : m.reasEntry pbar pbar = false := by simp [reasEntry]
  have eH : m.reasEntry pbar (m.pm false) = true := by
    simp only [reasEntry, hCH, ↓reduceIte]
  have hMmT : m.Mm true = m.M true (m.pm true) := rfl
  have hMmF : m.Mm false = m.M false (m.pm false) := rfl
  refine ⟨⟨fun t p => ?_, fun p h1 h2 => ?_, fun p h1 _ => ?_, fun p h1 _ => ?_,
    fun p => ?_⟩, fun heq => hne heq.symm, fun a hT θ hpos => ?_⟩
  · by_cases hC : p = pbar ∨ m.gain false < m.loss false p
    · have he : m.reasEntry pbar p = false := by simp only [reasEntry, hC, ↓reduceIte]
      rw [he]
      cases t
      · rw [hsf, eH]
        simp only [pay, Bool.false_eq_true, ↓reduceIte]
        rcases hC with rfl | hC
        · simp only [loss, gain] at hbar; linarith
        · simp only [loss, gain] at hC; linarith
      · rw [hst, eL]
        simp only [pay, Bool.false_eq_true, ↓reduceIte]
        by_cases hpb : p = pbar
        · rw [hpb]
        · have hgl : m.gain false ≤ m.loss false p := by
            rcases hC with h1 | h1
            · exact absurd h1 hpb
            · exact h1.le
          linarith [lp_low_lt_pbar h hpbar hbar hgl hpb]
    · have he : m.reasEntry pbar p = true := by simp only [reasEntry, hC, ↓reduceIte]
      rw [he]
      cases t
      · rw [hsf, eH]
        simp only [pay, ↓reduceIte]
        linarith [h.max false p]
      · rw [hst, eL]
        simp only [pay, Bool.false_eq_true, ↓reduceIte]
        simp only [loss, gain] at h910
        nlinarith [h.max true p]
  · rw [hst] at h1; rw [hsf] at h2; exact absurd (h2.trans h1.symm) hne
  · rw [hst] at h1; simp [reasBel, ← h1]
  · rw [hsf] at h1; rw [← h1]; simp only [reasBel, hCH, ↓reduceIte]
  · by_cases hC : p = pbar ∨ m.gain false < m.loss false p
    · simp only [reasBel, reasEntry, hC, ↓reduceIte, zero_le_one, le_refl, Bool.false_eq_true,
        false_imp_iff, entProfit_one, true_and, forall_const]
      exact h.d2L.le
    · simp only [reasBel, reasEntry, hC, ↓reduceIte, le_refl, zero_le_one, entProfit_zero,
        forall_const, Bool.true_eq_false, false_imp_iff, and_true, true_and]
      exact h.d2H.le
  · by_cases hC : a = pbar ∨ m.gain false < m.loss false a
    · have hθ : θ = true := by
        cases θ
        · simp [lpBel, reasBel, hC] at hpos
        · rfl
      subst hθ
      rcases hC with rfl | hC
      · change ¬ _
        rw [lp_dominatedFor_iff h]
        simp only [loss, gain] at h910
        intro hc; linarith
      · obtain ⟨θ0, hθ0⟩ := hT
        cases θ0
        · exfalso
          apply hθ0
          rw [lp_dominatedFor_iff h]
          simp only [loss, gain] at hC
          linarith
        · exact hθ0
    · have hθ : θ = false := by
        cases θ
        · rfl
        · simp [lpBel, reasBel, hC] at hpos
      subst hθ
      change ¬ _
      rw [lp_dominatedFor_iff h]
      rw [not_or, not_lt] at hC
      simp only [loss, gain] at hC
      intro hc; linarith [hC.2]

/-- **Claim** (Tirole, §9.4.1.2, p. 371), Conclusion 1: in a separating PBE the entrant is not
fooled; entry occurs exactly when it would under symmetric information (iff `D₂ᵗ > 0`). -/
theorem claim_9_4_n {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsSeparating s) (t : Bool) :
    e (s t) = true ↔ 0 < m.D2 t := by
  obtain ⟨_, eH, eL, _, _⟩ := claim_9_4_d h hp hs
  cases t
  · simp [eH, h.d2H]
  · simp only [eL, Bool.false_eq_true, false_iff, not_lt]; exact h.d2L.le

/-- **Claim** (Tirole, §9.4.1.2, p. 371), Conclusion 2: under (9.11) the low type engages in limit
pricing in every separating PBE: it does not charge `p_m^L` and sacrifices first-period profit
(in the reasonable one it charges `p̄₁ < p_m^L`, `claim_9_4_e`). -/
theorem claim_9_4_o {m : LPModel} (h : m.Hyp) (h911 : m.loss false (m.pm true) < m.gain false)
    {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ)
    (hs : IsSeparating s) : s true ≠ m.pm true ∧ m.M true (s true) < m.Mm true := by
  have h99 := (claim_9_4_d h hp hs).2.2.2.1
  have hne : s true ≠ m.pm true := by
    intro heq; rw [heq] at h99; linarith
  exact ⟨hne, lp_lt_max (h.conc true) (h.max true) hne⟩

/-- First-period total surplus `W(p) = CS(p) + (p − c)Dᵐ(p)` with `CS' = −Dᵐ` and decreasing
demand is strictly decreasing in the price on `[c, ∞)`: `W'(p) = (p − c)Dᵐ'(p)`. -/
theorem lp_welfare_strictAntiOn {CS Dm Dm' : ℝ → ℝ} (c : ℝ)
    (hCS : ∀ p, HasDerivAt CS (-Dm p) p) (hD : ∀ p, HasDerivAt Dm (Dm' p) p)
    (hneg : ∀ p, Dm' p < 0) : StrictAntiOn (fun p => CS p + (p - c) * Dm p) (Set.Ici c) := by
  have hW : ∀ p, HasDerivAt (fun p => CS p + (p - c) * Dm p) ((p - c) * Dm' p) p := by
    intro p
    have := (hCS p).add (((hasDerivAt_id' p).sub_const c).mul (hD p))
    exact this.congr_deriv (by ring)
  apply strictAntiOn_of_deriv_neg (convex_Ici c)
    (fun p _ => (hW p).continuousAt.continuousWithinAt)
  intro p hp
  rw [interior_Ici] at hp
  rw [(hW p).deriv]
  exact mul_neg_of_pos_of_neg (sub_pos.2 hp) (hneg p)

/-- **Claim** (Tirole, §9.4.1.2, p. 371), Conclusion 3: first-period welfare is higher than
under symmetric information when the low type charges `p̄₁ ∈ [c^L, p_m^L)` instead of `p_m^L`
(the high type's price and, by Conclusion 1, entry are unchanged). -/
theorem claim_9_4_p {CS Dm Dm' : ℝ → ℝ} {cL pbar pmL : ℝ}
    (hCS : ∀ p, HasDerivAt CS (-Dm p) p) (hD : ∀ p, HasDerivAt Dm (Dm' p) p)
    (hneg : ∀ p, Dm' p < 0) (hc : cL ≤ pbar) (hlt : pbar < pmL) :
    CS pmL + (pmL - cL) * Dm pmL < CS pbar + (pbar - cL) * Dm pbar :=
  lp_welfare_strictAntiOn cL hCS hD hneg (Set.mem_Ici.2 hc) (Set.mem_Ici.2 (hc.trans hlt.le)) hlt

/-- **Footnote 31** (Tirole, p. 370). If the entrant knows the cost is low (`x = 1`), it never
enters and the low type's unique optimal price is its monopoly price `p_m^L`; for `x < 1`, under
(9.11), the low type never charges `p_m^L` in a separating PBE (`claim_9_4_o`). -/
theorem footnote_9_31 {m : LPModel} (h : m.Hyp) :
    m.entProfit 1 < 0 ∧ (∀ p, m.pay true p false ≤ m.pay true (m.pm true) false) ∧
      ∀ p, m.pay true p false = m.pay true (m.pm true) false → p = m.pm true := by
  refine ⟨(eq_9_8 h).1, fun p => ?_, fun p hp => ?_⟩
  · have hMm : m.Mm true = m.M true (m.pm true) := rfl
    simp only [pay, Bool.false_eq_true, ↓reduceIte]; linarith [h.max true p]
  · by_contra hne
    have := lp_lt_max (h.conc true) (h.max true) hne
    simp only [pay, Bool.false_eq_true, ↓reduceIte] at hp
    linarith

/-- **Footnote 28** (Tirole, p. 369). Lowering the price from `p'` to `p < p'` costs the low type
strictly less first-period profit than the high type (single crossing): a cost of `$1` imposed
on the high type by a price cut costs the low type less than `$1`. -/
theorem footnote_9_28 {m : LPModel} (h : m.Hyp) {p p' : ℝ} (hpp : p < p') :
    m.M true p' - m.M true p < m.M false p' - m.M false p := by
  have := h.sc hpp
  simp only at this
  linarith

/-! ### §9.4.1.3: pooling equilibria -/

namespace LPModel

/-- Pooling beliefs: the prior `x` after the pooling price `p`, high cost (`x' = 0`) elsewhere. -/
noncomputable def poolBel (x p : ℝ) : ℝ → ℝ := fun q => if q = p then x else 0

/-- Entry after every price except the pooling price. -/
noncomputable def poolEntry (p : ℝ) : ℝ → Bool := fun q => if q = p then false else true

end LPModel

/-- In every pooling PBE the entrant stays out at the pooling price. -/
theorem lp_pool_stay {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) : e (s true) = false := by
  cases he : e (s true)
  · rfl
  · exfalso
    have he' : e (s false) = true := by rw [← hs]; exact he
    by_cases hpL : s true = m.pm true
    · have hneH : s false ≠ m.pm false := by
        rw [← hs, hpL]; exact h.pm_lt.ne
      have h1 := hp.1 false (m.pm false)
      have h2 := h.pay_ge false (m.pm false) (e (m.pm false))
      have h3 := lp_lt_max (h.conc false) (h.max false) hneH
      rw [he', show m.pay false (s false) true = m.M false (s false) + m.δ * m.D1 false by
        simp [pay]] at h1
      linarith
    · have h1 := hp.1 true (m.pm true)
      have h2 := h.pay_ge true (m.pm true) (e (m.pm true))
      have h3 := lp_lt_max (h.conc true) (h.max true) hpL
      rw [he, show m.pay true (s true) true = m.M true (s true) + m.δ * m.D1 true by
        simp [pay]] at h1
      linarith

/-- **(9.12)** (Tirole, §9.4.1.3, p. 371), weak form: in every pooling PBE the pooling price
deters entry, so `x D₂ᴸ + (1 − x)D₂ᴴ ≤ 0`. -/
theorem eq_9_12 {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) :
    x * m.D2 true + (1 - x) * m.D2 false ≤ 0 := by
  have hμ := (claim_9_4_c hp).2 hs
  have := (hp.2.2.2.2 (s true)).2.2.2 (lp_pool_stay h hp hs)
  rw [hμ] at this
  exact this

/-- **Claim** (Tirole, §9.4.1.3, p. 371). If (9.12) is violated strictly, there is no pooling
PBE. -/
theorem claim_9_4_q {m : LPModel} (h : m.Hyp) {x : ℝ}
    (h912 : 0 < x * m.D2 true + (1 - x) * m.D2 false) :
    ¬ ∃ s e μ, m.IsLPPBE x s e μ ∧ IsPooling s := by
  rintro ⟨s, e, μ, hp, hs⟩
  linarith [eq_9_12 h hp hs]

/-- **Claim** (Tirole, §9.4.1.3, p. 371). Necessary conditions for a pooling price `p₁`: neither
type wants to deviate to its monopoly price, i.e. `p₁` satisfies (9.10) and (9.13). -/
theorem claim_9_4_r {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) :
    m.loss true (s true) ≤ m.gain true ∧ m.loss false (s true) ≤ m.gain false := by
  have he := lp_pool_stay h hp hs
  have he' : e (s false) = false := by rw [← hs]; exact he
  have h1 := hp.1 true (m.pm true)
  have h2 := hp.1 false (m.pm false)
  have g1 := h.pay_ge true (m.pm true) (e (m.pm true))
  have g2 := h.pay_ge false (m.pm false) (e (m.pm false))
  rw [he, show m.pay true (s true) false = m.M true (s true) + m.δ * m.Mm true by
    simp [pay]] at h1
  rw [he', ← hs, show m.pay false (s true) false = m.M false (s true) + m.δ * m.Mm false by
    simp [pay]] at h2
  have hMmT : m.Mm true = m.M true (m.pm true) := rfl
  have hMmF : m.Mm false = m.M false (m.pm false) := rfl
  simp only [loss, gain]
  constructor <;> linarith

/-- **(9.13)** (Tirole, §9.4.1.3, p. 371). At a pooling price `M^H − M^H(p₁) ≤ δ(M^H − D^H)`. -/
theorem eq_9_13 {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) :
    m.Mm false - m.M false (s true) ≤ m.δ * (m.Mm false - m.D1 false) :=
  (claim_9_4_r h hp hs).2

/-- **Claim** (Tirole, §9.4.1.3, p. 371). By (9.11) there is an interval of prices around
`p_m^L` satisfying (9.10) and (9.13). -/
theorem claim_9_4_s {m : LPModel} (h : m.Hyp) (h911 : m.loss false (m.pm true) < m.gain false) :
    ∃ ε > 0, ∀ p, |p - m.pm true| < ε →
      m.loss true p ≤ m.gain true ∧ m.loss false p ≤ m.gain false := by
  have hU : IsOpen ({p | m.loss true p < m.gain true} ∩ {p | m.loss false p < m.gain false}) :=
    (isOpen_lt (h.continuous_loss true) continuous_const).inter
      (isOpen_lt (h.continuous_loss false) continuous_const)
  have hmem : m.pm true ∈ {p | m.loss true p < m.gain true} ∩ {p | m.loss false p < m.gain false}
      := ⟨by
        change m.loss true (m.pm true) < m.gain true
        rw [Hyp.loss_self]; exact h.gain_pos true, h911⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hmem
  refine ⟨ε, hε, fun p hp => ?_⟩
  have := hball (show p ∈ Metric.ball (m.pm true) ε by rw [Metric.mem_ball, Real.dist_eq]; exact hp)
  exact ⟨this.1.le, this.2.le⟩

/-- **Claim** (Tirole, §9.4.1.3, p. 371). If `x D₂ᴸ + (1 − x)D₂ᴴ ≤ 0` (in particular under (9.12))
and `p₁` satisfies (9.10) and (9.13), then both types charging `p₁`, the prior after `p₁`, the
belief `x' = 0` (entry) after every other price form a pooling PBE. -/
theorem claim_9_4_t {m : LPModel} (h : m.Hyp) {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h912 : x * m.D2 true + (1 - x) * m.D2 false ≤ 0) (h910 : m.loss true p ≤ m.gain true)
    (h913 : m.loss false p ≤ m.gain false) :
    m.IsLPPBE x (fun _ => p) (poolEntry p) (poolBel x p) ∧ IsPooling (fun _ : Bool => p) := by
  have hl : ∀ t, m.loss t p ≤ m.gain t := by intro t; cases t; exacts [h913, h910]
  have eP : poolEntry p p = false := by simp [poolEntry]
  refine ⟨⟨fun t q => ?_, fun q h1 _ => ?_, fun q h1 h2 => ?_, fun q h1 h2 => ?_,
    fun q => ?_⟩, rfl⟩
  · by_cases hq : q = p
    · rw [hq]
    · have he : poolEntry p q = true := by simp [poolEntry, hq]
      simp only
      rw [he, eP]
      simp only [pay, Bool.false_eq_true, ↓reduceIte]
      have := hl t
      have hm := h.max t q
      simp only [loss, gain] at this
      nlinarith
  · simp [poolBel, ← h1]
  · exact absurd h1 h2
  · exact absurd h1 h2
  · by_cases hq : q = p
    · simp only [poolBel, poolEntry, hq, ↓reduceIte, Bool.false_eq_true, false_imp_iff,
        true_and, forall_const]
      exact ⟨hx0, hx1, h912⟩
    · simp only [poolBel, poolEntry, hq, ↓reduceIte, le_refl, zero_le_one, entProfit_zero,
        forall_const, Bool.true_eq_false, false_imp_iff, and_true, true_and]
      exact h.d2H.le

/-- **Claim** (Tirole, §9.4.1.3, p. 371): pooling at `p_m^L`. Under (9.11) and (9.12) both types
charging `p_m^L` is a pooling PBE. Conclusion 1': the price reveals nothing (posterior = prior)
and entry is always deterred, whereas under symmetric information the high type is entered on;
Conclusion 2': the low type charges its monopoly price, the high type limit-prices
(`p_m^L < p_m^H`). -/
theorem claim_9_4_u {m : LPModel} (h : m.Hyp) (h911 : m.loss false (m.pm true) < m.gain false)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h912 : x * m.D2 true + (1 - x) * m.D2 false < 0) :
    m.IsLPPBE x (fun _ => m.pm true) (poolEntry (m.pm true)) (poolBel x (m.pm true)) ∧
      poolBel x (m.pm true) (m.pm true) = x ∧
      (∀ t, poolEntry (m.pm true) ((fun _ : Bool => m.pm true) t) = false) ∧ 0 < m.D2 false ∧
      m.pm true < m.pm false := by
  refine ⟨(claim_9_4_t h hx0 hx1 h912.le ?_ h911.le).1, by simp [poolBel],
    fun _ => by simp [poolEntry], h.d2H, h.pm_lt⟩
  rw [Hyp.loss_self]; exact (h.gain_pos true).le

/-- **Claim** (Tirole, §9.4.1.3, p. 371), Conclusion 3': in the pooling equilibrium at `p_m^L`
first-period welfare rises when the high type lowers its price from `p_m^H` to `p_m^L`
(when `c^H ≤ p_m^L`); the loss from less entry in period 2 is verbal. -/
theorem claim_9_4_u_welfare {CS Dm Dm' : ℝ → ℝ} {cH pmL pmH : ℝ}
    (hCS : ∀ p, HasDerivAt CS (-Dm p) p) (hD : ∀ p, HasDerivAt Dm (Dm' p) p)
    (hneg : ∀ p, Dm' p < 0) (hc : cH ≤ pmL) (hlt : pmL < pmH) :
    CS pmH + (pmH - cH) * Dm pmH < CS pmL + (pmL - cH) * Dm pmL :=
  lp_welfare_strictAntiOn cH hCS hD hneg (Set.mem_Ici.2 hc) (Set.mem_Ici.2 (hc.trans hlt.le)) hlt

/-! ### Concrete instances: linear demand -/

/-- Marginal costs of the instance: `c^L = 0`, `c^H = 1/5`. -/
noncomputable def lpExCost (t : Bool) : ℝ := if t then 0 else 1 / 5

/-- The linear-demand instance: `Dᵐ(p) = 1 − p`, `M_1^t(p) = (p − cᵗ)(1 − p)` (footnote 26),
`p_m^t = (1 + cᵗ)/2`, `D_1^L = dL`, `D_1^H = 3/25`, `D_2^L = −1`, `D_2^H = 1`, `δ = 1`. -/
noncomputable def lpExModel (dL : ℝ) : LPModel where
  M t p := (p - lpExCost t) * (1 - p)
  pm t := (1 + lpExCost t) / 2
  D1 t := if t then dL else 3 / 25
  D2 t := if t then -1 else 1
  δ := 1

/-- `(p − c)(1 − p)` is strictly concave. -/
theorem lpEx_strictConcave (c : ℝ) : StrictConcaveOn ℝ Set.univ fun p : ℝ => (p - c) * (1 - p) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hxy' : 0 < (x - y) ^ 2 := by positivity
  nlinarith [mul_pos (mul_pos ha hb) hxy']

theorem lpEx_loss (dL : ℝ) (t : Bool) (p : ℝ) :
    (lpExModel dL).loss t p = (p - (1 + lpExCost t) / 2) ^ 2 := by
  simp only [LPModel.loss, LPModel.Mm, lpExModel]; ring

theorem lpEx_hyp {dL : ℝ} (hd : dL < 1 / 4) : (lpExModel dL).Hyp where
  δ_pos := by simp [lpExModel]
  conc t := lpEx_strictConcave (lpExCost t)
  cont t := by simp only [lpExModel]; fun_prop
  max t p := by
    have := lpEx_loss dL t p
    simp only [LPModel.loss] at this
    nlinarith [sq_nonneg (p - (1 + lpExCost t) / 2)]
  pm_lt := by simp [lpExModel, lpExCost]; norm_num
  sc := by
    intro a b hab
    simp only [lpExModel, lpExCost, Bool.false_eq_true, ↓reduceIte]
    nlinarith
  d2L := by simp [lpExModel]
  d2H := by simp [lpExModel]
  mono t := by
    cases t <;> simp [LPModel.Mm, lpExModel, lpExCost] <;> norm_num
    linarith

/-- The instance with `D_1^L = 3/16`: `δ(M^L − D^L) = 1/16`, `δ(M^H − D^H) = 1/25`. -/
noncomputable def lpEx : LPModel := lpExModel (3 / 16)

theorem lpEx_gain : lpEx.gain true = 1 / 16 ∧ lpEx.gain false = 1 / 25 := by
  simp [lpEx, LPModel.gain, LPModel.Mm, lpExModel, lpExCost]; norm_num

/-- All assumptions of §9.4.1.1 hold in `lpEx`. -/
theorem lpEx_interval : lpEx.Interval where
  hyp := lpEx_hyp (by norm_num)
  gain_lt := by rw [lpEx_gain.1, lpEx_gain.2]; norm_num
  eq911 := by
    rw [lpEx_gain.2, lpEx, lpEx_loss]; simp [lpExModel, lpExCost]; norm_num
  low := ⟨1 / 4, by simp [lpEx, lpExModel, lpExCost]; norm_num, by
    rw [lpEx_gain.1, lpEx, lpEx_loss]; simp [lpExCost]; norm_num⟩

/-- In `lpEx` the separating prices of the low type ((9.9) and (9.10)) are exactly
`[p̿₁, p̄₁] = [1/4, 2/5]`, with `p_m^L = 1/2`, `p_m^H = 3/5`. -/
theorem lpEx_sepSet (p : ℝ) :
    lpEx.gain false ≤ lpEx.loss false p ∧ lpEx.loss true p ≤ lpEx.gain true ↔
      1 / 4 ≤ p ∧ p ≤ 2 / 5 := by
  rw [lpEx_gain.1, lpEx_gain.2, lpEx, lpEx_loss, lpEx_loss]
  simp only [lpExCost, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨h1, h2⟩
    have hlo : 1 / 4 ≤ p := by nlinarith
    have hhi : p ≤ 3 / 4 := by nlinarith
    refine ⟨hlo, ?_⟩
    by_contra hc
    rw [not_le] at hc
    nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

/-- The pbar and p-double-bar of `lpEx`: `M^H − M^H(2/5) = 1/25` and `M^L − M^L(1/4) = 1/16`, and
the reasonable separating equilibrium (low type `2/5`, high type `3/5`) exists. -/
theorem lpEx_reasonable (x : ℝ) :
    lpEx.loss false (2 / 5) = lpEx.gain false ∧ lpEx.loss true (1 / 4) = lpEx.gain true ∧
      lpEx.IsLPPBE x (lpEx.sepStrat (2 / 5)) (lpEx.reasEntry (2 / 5)) (lpEx.reasBel (2 / 5)) := by
  have h1 : lpEx.loss false (2 / 5) = lpEx.gain false := by
    rw [lpEx_gain.2, lpEx, lpEx_loss]; simp [lpExCost]; norm_num
  refine ⟨h1, by rw [lpEx_gain.1, lpEx, lpEx_loss]; simp [lpExCost]; norm_num,
    (claim_9_4_m_exists (lpEx_interval.hyp) (by simp [lpEx, lpExModel, lpExCost]; norm_num) h1
      ((lpEx_sepSet (2 / 5)).2 (by norm_num)).2 x).1⟩

/-- Pooling at `p_m^L = 1/2` in `lpEx` with prior `x = 3/4` (so (9.12): `−3/4 + 1/4 < 0`). -/
theorem lpEx_pooling :
    lpEx.IsLPPBE (3 / 4) (fun _ => lpEx.pm true) (poolEntry (lpEx.pm true))
      (poolBel (3 / 4) (lpEx.pm true)) :=
  (claim_9_4_u lpEx_interval.hyp lpEx_interval.eq911 (by norm_num) (by norm_num)
    (by simp [lpEx, lpExModel]; norm_num)).1

/-- **Correction** to (Tirole, p. 369): (9.9)-(9.10) need not define only the interval
`[p̿₁, p̄₁]`. In `lpExModel 0` (all assumptions of `Interval` hold, `[p̿₁, p̄₁] = [0, 2/5]`) the
price `9/10 > p_m^H = 3/5` also satisfies (9.9) and (9.10) and supports a separating PBE. -/
theorem lp_sep_above_counter :
    (lpExModel 0).Interval ∧ (lpExModel 0).pm false < 9 / 10 ∧
      (lpExModel 0).gain false ≤ (lpExModel 0).loss false (9 / 10) ∧
      (lpExModel 0).loss true (9 / 10) ≤ (lpExModel 0).gain true ∧
      (lpExModel 0).IsLPPBE (1 / 2) ((lpExModel 0).sepStrat (9 / 10)) (sepEntry (9 / 10))
        (sepBel (9 / 10)) := by
  have hg : (lpExModel 0).gain true = 1 / 4 ∧ (lpExModel 0).gain false = 1 / 25 := by
    simp [LPModel.gain, LPModel.Mm, lpExModel, lpExCost]; norm_num
  have h99 : (lpExModel 0).gain false ≤ (lpExModel 0).loss false (9 / 10) := by
    rw [hg.2, lpEx_loss]; simp [lpExCost]; norm_num
  have h910 : (lpExModel 0).loss true (9 / 10) ≤ (lpExModel 0).gain true := by
    rw [hg.1, lpEx_loss]; simp [lpExCost]; norm_num
  have hI : (lpExModel 0).Interval :=
    { hyp := lpEx_hyp (by norm_num)
      gain_lt := by rw [hg.1, hg.2]; norm_num
      eq911 := by rw [hg.2, lpEx_loss]; simp [lpExModel, lpExCost]; norm_num
      low := ⟨0, by simp [lpExModel, lpExCost], by
        rw [hg.1, lpEx_loss]; simp [lpExCost]; norm_num⟩ }
  exact ⟨hI, by simp [lpExModel, lpExCost]; norm_num, h99, h910,
    (claim_9_4_k hI.hyp h99 h910 _).1⟩

/-- The welfare hypotheses hold for linear demand: `CS(p) = (1 − p)²/2`, `Dᵐ(p) = 1 − p`. In
`lpEx`, first-period welfare is higher at `p̄₁ = 2/5` than at `p_m^L = 1/2` for the low type
(Conclusion 3) and at `p_m^L = 1/2` than at `p_m^H = 3/5` for the high type (Conclusion 3'). -/
theorem lpEx_welfare :
    (1 - 1 / 2 : ℝ) ^ 2 / 2 + (1 / 2 - 0) * (1 - 1 / 2) <
        (1 - 2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 - 0) * (1 - 2 / 5) ∧
      (1 - 3 / 5 : ℝ) ^ 2 / 2 + (3 / 5 - 1 / 5) * (1 - 3 / 5) <
        (1 - 1 / 2 : ℝ) ^ 2 / 2 + (1 / 2 - 1 / 5) * (1 - 1 / 2) := by
  have hCS : ∀ p : ℝ, HasDerivAt (fun p => (1 - p) ^ 2 / 2) (-(1 - p)) p := by
    intro p
    have := (((hasDerivAt_id' p).const_sub 1).pow 2).div_const 2
    convert this using 1; simp; ring
  have hD : ∀ p : ℝ, HasDerivAt (fun p => 1 - p) (-1) p := by
    intro p
    have := (hasDerivAt_id' p).const_sub 1
    convert this using 1
  exact ⟨claim_9_4_p (CS := fun p => (1 - p) ^ 2 / 2) (Dm := fun p => 1 - p) hCS hD
      (fun _ => by norm_num) (by norm_num) (by norm_num),
    claim_9_4_u_welfare (CS := fun p => (1 - p) ^ 2 / 2) (Dm := fun p => 1 - p) hCS hD
      (fun _ => by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Footnote 32: the intuitive criterion and pooling equilibria -/

/-- A strictly concave function maximised at `q` takes arbitrarily low values to the left of any
`b < q`. -/
theorem lp_exists_lt_left {f : ℝ → ℝ} {q b : ℝ} (hf : StrictConcaveOn ℝ Set.univ f)
    (hq : ∀ y, f y ≤ f q) (hb : b < q) (c : ℝ) : ∃ a < b, f a < c := by
  have hfb := lp_lt_max hf hq hb.ne
  set sl := (f q - f b) / (q - b) with hsl
  have hsl0 : 0 < sl := div_pos (by linarith) (by linarith)
  set t := (|f b - c| + 1) / sl with ht
  have ht0 : 0 < t := div_pos (by positivity) hsl0
  have hts : t * sl = |f b - c| + 1 := by rw [ht]; field_simp
  refine ⟨b - t, by linarith, ?_⟩
  have h := hf.concaveOn.slope_anti_adjacent (Set.mem_univ (b - t)) (Set.mem_univ q)
    (by linarith : b - t < b) hb
  rw [← hsl, show b - (b - t) = t by ring, le_div_iff₀ ht0] at h
  have := le_abs_self (f b - c)
  nlinarith

/-- In `lpGame`, after any price, "no entry" is an equilibrium response to beliefs concentrated
on a set containing the low type. -/
theorem lp_noEntry_mem {m : LPModel} (h : m.Hyp) (a : ℝ) {T : Set Bool} (hT : true ∈ T) :
    (fun _ : Unit => false) ∈ (lpGame m).eqResponses T a := by
  refine ⟨lpBel (fun _ => 1) a, ⟨fun θ => ?_, ?_, fun θ hθ => ?_⟩,
    (lp_nash_iff m _ a false).2 ⟨fun hc => absurd hc (by simp), fun _ => ?_⟩⟩
  · cases θ <;> simp [lpBel]
  · simp [lpBel]
  · cases θ
    · simp [lpBel] at hθ
    · exact hT
  · rw [entProfit_one]; exact h.d2L.le

/-- In `lpGame`, after any price, "entry" is an equilibrium response to beliefs concentrated on a
set containing the high type. -/
theorem lp_entry_mem {m : LPModel} (h : m.Hyp) (a : ℝ) {T : Set Bool} (hT : false ∈ T) :
    (fun _ : Unit => true) ∈ (lpGame m).eqResponses T a := by
  refine ⟨lpBel (fun _ => 0) a, ⟨fun θ => ?_, ?_, fun θ hθ => ?_⟩,
    (lp_nash_iff m _ a true).2 ⟨fun _ => ?_, fun hc => absurd hc (by simp)⟩⟩
  · cases θ <;> simp [lpBel]
  · simp [lpBel]
  · cases θ
    · exact hT
    · simp [lpBel] at hθ
  · rw [entProfit_zero]; exact h.d2H.le

/-- In `lpGame`, the only equilibrium response to beliefs concentrated on the low type is "no
entry". -/
theorem lp_eqResponses_low {m : LPModel} (h : m.Hyp) {a : ℝ} {σ : Unit → Bool}
    (hσ : σ ∈ (lpGame m).eqResponses {true} a) : σ () = false := by
  obtain ⟨ν, hν, hN⟩ := hσ
  obtain ⟨h1, h0⟩ := SignalingGame.two_types_singleton hν
  have hνeq : ν = lpBel (fun _ => 1) a := by
    funext θ
    cases θ
    · simpa [lpBel] using h0
    · simpa [lpBel] using h1
  have hσeq : σ = fun _ => σ () := by funext u; cases u; rfl
  rw [hνeq, hσeq] at hN
  have := ((lp_nash_iff m _ a (σ ())).1 hN).1
  cases hb : σ ()
  · rfl
  · have := this hb
    rw [entProfit_one] at this
    linarith [h.d2L]

/-- In `lpGame`, a price `a` is equilibrium dominated for type `θ` (MWG (13.AA.3)) iff even
without entry it gives `θ` less than its equilibrium payoff. -/
theorem lp_eqDominated_iff {m : LPModel} (h : m.Hyp) (uS : Bool → ℝ) (a : ℝ) (θ : Bool) :
    (lpGame m).EqDominated uS a θ ↔ m.pay θ a false < uS θ := by
  constructor
  · intro hd
    exact hd _ (lp_noEntry_mem h a (Set.mem_univ true))
  · intro hlt σ _
    have h1 := h.pay_le θ a (σ ())
    have h2 : m.pay θ a false = m.M θ a + m.δ * m.Mm θ := by simp [pay]
    change m.pay θ a (σ ()) < uS θ
    linarith

/-- If the pooling price is above `p_m^L`, some price gives the low type more and the high type
less first-period profit. -/
theorem lp_pool_deviation {m : LPModel} (h : m.Hyp) {p : ℝ} (hz : m.pm true < p) :
    ∃ a, m.M true p < m.M true a ∧ m.M false a < m.M false p := by
  by_cases hpH : p ≤ m.pm false
  · refine ⟨(m.pm true + p) / 2, ?_, ?_⟩
    · exact lp_strictAntiOn_Ici (h.conc true) (h.max true)
        (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 hz.le) (by linarith)
    · exact lp_strictMonoOn_Iic (h.conc false) (h.max false)
        (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hpH) (by linarith)
  · rw [not_le] at hpH
    obtain ⟨y, hy, hyv⟩ := lp_exists_lt_left (h.conc false) (h.max false) h.pm_lt (m.M false p)
    obtain ⟨r, ⟨hr1, hr2⟩, hrv⟩ := intermediate_value_Icc (hy.trans h.pm_lt).le
      (h.cont false).continuousOn (show m.M false p ∈ Set.Icc (m.M false y)
        (m.M false (m.pm false)) from ⟨hyv.le, h.max false p⟩)
    have hrp : r < p := hr2.trans_lt hpH
    have hsc := h.sc hrp
    simp only at hsc
    have hLr : m.M true p < m.M true r := by linarith
    have hU : IsOpen {q | m.M true p < m.M true q} := isOpen_lt continuous_const (h.cont true)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU r hLr
    have hmem : r - ε / 2 ∈ Metric.ball r ε := by
      rw [Metric.mem_ball, Real.dist_eq, show r - ε / 2 - r = -(ε / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    refine ⟨r - ε / 2, hball hmem, ?_⟩
    rw [← hrv]
    exact lp_strictMonoOn_Iic (h.conc false) (h.max false)
      (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hr2) (by linarith)

/-- **Footnote 32** (Tirole, p. 371). Restrictions on beliefs can eliminate some (or possibly
all) pooling equilibria; one way is the Cho-Kreps intuitive criterion. Precise version, with the
intuitive criterion of MWG (13.AA.4) (`SignalingGame.ViolatesIC`) for the signalling game
`lpGame` (`isLPPBE_iff_isPBE`): a pooling PBE violates the intuitive criterion iff its pooling
price exceeds the low type's monopoly price `p_m^L`. -/
theorem footnote_9_32 {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) :
    (lpGame m).ViolatesIC ((lpGame m).eqPayoff s (fun a _ => e a)) ↔ m.pm true < s true := by
  set uS := (lpGame m).eqPayoff s (fun a _ => e a) with huS
  have he := lp_pool_stay h hp hs
  have hu : ∀ θ, uS θ = m.M θ (s true) + m.δ * m.Mm θ := by
    intro θ
    cases θ
    · change m.pay false (s false) (e (s false)) = _
      rw [← hs, he]; simp [pay]
    · change m.pay true (s true) (e (s true)) = _
      rw [he]; simp [pay]
  have hpf : ∀ θ q, m.pay θ q false = m.M θ q + m.δ * m.Mm θ := by intro θ q; simp [pay]
  have hpt : ∀ θ q, m.pay θ q true = m.M θ q + m.δ * m.D1 θ := by intro θ q; simp [pay]
  have hr := claim_9_4_r h hp hs
  constructor
  · rintro ⟨θ, a, hv⟩
    by_contra hle
    rw [not_lt] at hle
    by_cases hg : m.M θ a ≤ m.M θ (s true)
    · have hne : (SignalingGame.icTypes (lpGame m) uS a).Nonempty := by
        unfold SignalingGame.icTypes
        split_ifs with hne
        · exact hne
        · exact ⟨true, trivial⟩
      obtain ⟨θ0, hθ0⟩ := hne
      have key : ∀ b : Bool, uS θ < m.pay θ a b → False := by
        intro b hb
        have := h.pay_le θ a b
        rw [hu θ] at hb
        linarith
      cases θ0
      · exact key true (hv _ (lp_entry_mem h a hθ0))
      · exact key false (hv _ (lp_noEntry_mem h a hθ0))
    · rw [not_le] at hg
      have hH : m.M false (s true) ≤ m.M false a := by
        cases θ
        · exact hg.le
        · have hpa : s true < a := by
            by_contra hc
            rw [not_lt] at hc
            have := (lp_strictMonoOn_Iic (h.conc true) (h.max true)).monotoneOn
              (Set.mem_Iic.2 (hc.trans hle)) (Set.mem_Iic.2 hle) hc
            linarith
          have := h.sc hpa
          simp only at this
          linarith
      have hF : false ∈ (lpGame m).typesNotEqDominated uS a := by
        change ¬ _
        rw [lp_eqDominated_iff h, hpf, hu]
        linarith
      have hic : SignalingGame.icTypes (lpGame m) uS a = (lpGame m).typesNotEqDominated uS a := by
        have hne : ((lpGame m).typesNotEqDominated uS a).Nonempty := ⟨false, hF⟩
        unfold SignalingGame.icTypes
        simp only [hne, ↓reduceIte]
      have hv' := hv _ (lp_entry_mem h a (hic ▸ hF))
      change uS θ < m.pay θ a true at hv'
      rw [hu, hpt] at hv'
      have hrθ : m.loss θ (s true) ≤ m.gain θ := by cases θ; exacts [hr.2, hr.1]
      have := h.max θ a
      simp only [loss, gain] at hrθ
      nlinarith [h.δ_pos]
  · intro hz
    obtain ⟨a, hL, hH⟩ := lp_pool_deviation h hz
    have hT : (lpGame m).typesNotEqDominated uS a = {true} := by
      ext θ
      cases θ
      · simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false, not_not,
          SignalingGame.typesNotEqDominated, Set.mem_ofPred_eq]
        rw [lp_eqDominated_iff h, hpf, hu]
        linarith
      · simp only [Set.mem_singleton_iff, iff_true, SignalingGame.typesNotEqDominated,
          Set.mem_ofPred_eq]
        rw [lp_eqDominated_iff h, hpf, hu]
        linarith
    have hic : SignalingGame.icTypes (lpGame m) uS a = {true} := by
      unfold SignalingGame.icTypes
      rw [hT]
      simp only [Set.singleton_nonempty, ↓reduceIte]
    refine ⟨true, a, fun σ hσ => ?_⟩
    rw [hic] at hσ
    change uS true < m.pay true a (σ ())
    rw [lp_eqResponses_low h hσ, hpf, hu]
    linarith

/-- **Footnote 32** (Tirole, p. 371), "possibly all": if (9.11) fails strictly
(`M^H − M^H(p_m^L) > δ(M^H − D^H)`), every pooling PBE violates the intuitive criterion, so it
eliminates all pooling equilibria. -/
theorem footnote_9_32_all {m : LPModel} (h : m.Hyp)
    (h911 : m.gain false < m.loss false (m.pm true)) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) :
    (lpGame m).ViolatesIC ((lpGame m).eqPayoff s (fun a _ => e a)) := by
  rw [footnote_9_32 h hp hs]
  by_contra hle
  rw [not_lt] at hle
  have h913 := (claim_9_4_r h hp hs).2
  have := (h.lossAnti false).antitoneOn (Set.mem_Iic.2 (hle.trans h.pm_lt.le))
    (Set.mem_Iic.2 h.pm_lt.le) hle
  linarith

/-- **Footnote 32** (Tirole, p. 371), instance of "some": in `lpEx` with prior `x = 3/4`,
pooling at `p_m^L = 1/2` is a PBE that passes the intuitive criterion, while pooling at
`p_m^H = 3/5` is a PBE that violates it. -/
theorem footnote_9_32_some :
    lpEx.IsLPPBE (3 / 4) (fun _ => lpEx.pm true) (poolEntry (lpEx.pm true))
        (poolBel (3 / 4) (lpEx.pm true)) ∧
      ¬ (lpGame lpEx).ViolatesIC ((lpGame lpEx).eqPayoff (fun _ => lpEx.pm true)
        (fun a _ => poolEntry (lpEx.pm true) a)) ∧
      lpEx.IsLPPBE (3 / 4) (fun _ => 3 / 5) (poolEntry (3 / 5)) (poolBel (3 / 4) (3 / 5)) ∧
      (lpGame lpEx).ViolatesIC ((lpGame lpEx).eqPayoff (fun _ => 3 / 5)
        (fun a _ => poolEntry (3 / 5) a)) := by
  have h := lpEx_interval.hyp
  have hpool : lpEx.IsLPPBE (3 / 4) (fun _ => 3 / 5) (poolEntry (3 / 5))
      (poolBel (3 / 4) (3 / 5)) :=
    (claim_9_4_t h (by norm_num) (by norm_num) (by simp [lpEx, lpExModel]; norm_num)
      (by rw [lpEx_gain.1, lpEx, lpEx_loss]; simp [lpExCost]; norm_num)
      (by rw [lpEx_gain.2, lpEx, lpEx_loss]; simp [lpExCost]; norm_num)).1
  refine ⟨lpEx_pooling, ?_, hpool, ?_⟩
  · rw [footnote_9_32 h lpEx_pooling rfl]
    exact lt_irrefl _
  · rw [footnote_9_32 h hpool rfl]
    simp [lpEx, lpExModel, lpExCost]; norm_num

/-- The instance `lpEx` with `D_1^H = 31/200` instead of `3/25`: `δ(M^H − D^H) = 1/200`, so
(9.11) fails. -/
noncomputable def lpEx2 : LPModel :=
  { lpExModel (3 / 16) with D1 := fun t => if t then 3 / 16 else 31 / 200 }

theorem lpEx2_hyp : lpEx2.Hyp where
  δ_pos := (lpEx_hyp (dL := 3 / 16) (by norm_num)).δ_pos
  conc := (lpEx_hyp (dL := 3 / 16) (by norm_num)).conc
  cont := (lpEx_hyp (dL := 3 / 16) (by norm_num)).cont
  max := (lpEx_hyp (dL := 3 / 16) (by norm_num)).max
  pm_lt := (lpEx_hyp (dL := 3 / 16) (by norm_num)).pm_lt
  sc := (lpEx_hyp (dL := 3 / 16) (by norm_num)).sc
  d2L := (lpEx_hyp (dL := 3 / 16) (by norm_num)).d2L
  d2H := (lpEx_hyp (dL := 3 / 16) (by norm_num)).d2H
  mono t := by
    cases t <;> simp [LPModel.Mm, lpEx2, lpExModel, lpExCost] <;> norm_num

/-- **Footnote 32** (Tirole, p. 371), instance of "possibly all": in `lpEx2` (all standing
assumptions hold, (9.11) fails strictly) pooling at `3/5` is a PBE for `x = 3/4`, and every
pooling PBE, for every prior, violates the intuitive criterion. -/
theorem footnote_9_32_all_instance :
    lpEx2.Hyp ∧ lpEx2.gain false < lpEx2.loss false (lpEx2.pm true) ∧
      lpEx2.IsLPPBE (3 / 4) (fun _ => 3 / 5) (poolEntry (3 / 5)) (poolBel (3 / 4) (3 / 5)) ∧
      ∀ x s e μ, lpEx2.IsLPPBE x s e μ → IsPooling s →
        (lpGame lpEx2).ViolatesIC ((lpGame lpEx2).eqPayoff s (fun a _ => e a)) := by
  have h := lpEx2_hyp
  have hl : ∀ t p, lpEx2.loss t p = (p - (1 + lpExCost t) / 2) ^ 2 := lpEx_loss (3 / 16)
  have hg : lpEx2.gain true = 1 / 16 ∧ lpEx2.gain false = 1 / 200 := by
    simp [LPModel.gain, LPModel.Mm, lpEx2, lpExModel, lpExCost]; norm_num
  have h911 : lpEx2.gain false < lpEx2.loss false (lpEx2.pm true) := by
    rw [hg.2, hl]; simp [lpEx2, lpExModel, lpExCost]; norm_num
  refine ⟨h, h911, (claim_9_4_t h (by norm_num) (by norm_num)
    (by simp [lpEx2, lpExModel]; norm_num) (by rw [hg.1, hl]; simp [lpExCost]; norm_num)
    (by rw [hg.2, hl]; simp [lpExCost]; norm_num)).1, fun x s e μ hp hs =>
    footnote_9_32_all h h911 hp hs⟩

end TIO.InformationStrategicBehavior
