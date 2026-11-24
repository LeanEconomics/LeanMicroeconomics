/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.KrepsScheinkman
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The rationing rule, the timing, and the simultaneous quantity–price game

Tirole, *The Theory of Industrial Organization*, §5.7.2.3-§5.7.2.5, pp. 232-234, and the Answer
to Exercise 5.9 (p. 236).

* §5.7.2.3 (Davidson–Deneckere). `claim_5_7_ad`: firm 2's Cournot first-order condition
  `P'(2q**)q** + P(2q**) − c − c₀ = 0`. `claim_5_7_ae`: with capacity sunk, firm 2's profit
  `(p − c)D(p|p**)` has right derivative `A = D(p**|p**) + (p** − c)D'(p**|p**)` at `p**`.
  `claim_5_7_af`: efficient rationing yields the lowest residual demand (any allocation of
  firm 1's units leaves at least `D(p₂) − q₁` willing buyers). `claim_5_7_ag`: a residual demand
  above the efficient one has right slope `≥ D'(p**)`, so `D'(p**|p**) > D'(p**)` is "slightly
  stronger". `claim_5_7_ah`: `D'(p**) = 1/P'(2q**)`. `claim_5_7_ai`: `A > c₀/P'(2q**)`.
  `claim_5_7_aj`: with `c₀ = 0`, `A > 0` and firm 2 strictly gains by raising its price above
  `p**`: the Cournot outcome is not an equilibrium of the two-stage game. `claim_5_7_ak`: the
  general condition `A > 0 ⟺ (p** − c)(D'(p**|p**) − 1/P') > −c₀/P'`. `dd_instance`: linear
  demand with proportional rationing satisfies every hypothesis.
* §5.7.2.4 (Gertner). The simultaneous quantity–price game (`gSales`, `gProfit`, `IsGertnerNE`)
  for any rationing rule in the class `GertnerRule` (residual demand between the efficient one
  and the demand left unserved at the lower price; ties split without exceeding demand), which
  contains efficient (`gertnerRule_eff`) and proportional (`gertnerRule_prop`) rationing.
  `claim_5_7_al`: no pure-strategy equilibrium when `c > 0`; `claim_5_7_al_c_zero`: with
  `c = 0` there is one (Tirole's "the firms would lose money" needs `c > 0`).
  `claim_5_7_am`: in the equilibrium of Exercise 5.9 the expected price exceeds `c`;
  `claim_5_7_an`: the lower-price firm earns a positive profit, the higher-price one a negative
  profit.
* Exercise 5.9. Mixed strategies in which each firm draws its price from `μᵢ` and produces
  `D(p)` at price `p` (`IsGertnerMixedEqm`). `exercise_5_9_i`: in every such equilibrium both
  firms earn zero (for every rule in `GertnerRule`); `exercise_5_9_ii`: if the rival produces to
  meet demand at its price and has no atom at `p`, producing `D(p)` (or `0`) is optimal at `p`;
  `exercise_5_9_iii`: `F(p) = 1 − c/p` on `[c, p̄)`, `F(p̄) = 1` (`gtMeasure`) is a symmetric
  equilibrium, and `exercise_5_9_iii_rationing`: payoffs against it do not depend on the
  rationing rule.

Departures: the two-stage claim of §5.7.2.3 is proved as "firm 2 has a profitable price
deviation at the Cournot capacities and prices"; the no-pure-equilibrium claim needs `c > 0`
(counterexample at `c = 0`); Exercise 5.9 is proved for strategies that produce `D(p)` at the
price charged (the class of parts (ii)-(iii)), against all pure deviations `(q, p)`; the
equilibrium of (iii) has an atom `c/p̄` at `p̄`, so it is not "continuous" as (ii) supposes.
Gertner's uniqueness of the mixed equilibrium and footnote 36 (decreasing returns) are cited.
-/

namespace TIO.ShortRunPriceCompetition

open MeasureTheory Filter Topology

/-! ### §5.7.2.3 Discussion of the rationing rule (pp. 232-233) -/

/-- **Claim** (Tirole, §5.7.2.3, p. 232), firm 2's Cournot first-order condition. If `q** > 0`
maximises `q[P(q + q**) − c − c₀]` over `q ≥ 0` and `P` has derivative `P'` at `2q**`, then
`P'(q₁ + q₂)q₂ + P(q₁ + q₂) − c − c₀ = 0` at `q₁ = q₂ = q**`. -/
theorem claim_5_7_ad {P : ℝ → ℝ} {P' c c₀ qs : ℝ} (hqs : 0 < qs)
    (hmax : ∀ q, 0 ≤ q → q * (P (q + qs) - c - c₀) ≤ qs * (P (qs + qs) - c - c₀))
    (hP : HasDerivAt P P' (qs + qs)) : P' * qs + P (qs + qs) - c - c₀ = 0 := by
  have hd : HasDerivAt (fun q => q * (P (q + qs) - c - c₀))
      (1 * (P (qs + qs) - c - c₀) + qs * P') qs :=
    (hasDerivAt_id qs).mul (((HasDerivAt.comp_add_const qs qs hP).sub_const c).sub_const c₀)
  have hloc : IsLocalMax (fun q => q * (P (q + qs) - c - c₀)) qs :=
    Filter.eventually_of_mem (Ici_mem_nhds hqs) fun q hq => hmax q hq
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- Tirole's `A = D(p**|p**) + (p** − c)D'(p**|p**)` (p. 232), for a residual demand `R` with
right derivative `R'` at `p**`. -/
def ddA (R : ℝ → ℝ) (ps c R' : ℝ) : ℝ := R ps + (ps - c) * R'

/-- **Claim** (Tirole, §5.7.2.3, p. 232). With the capacity cost sunk, firm 2's profit from a
price `p ≥ p**` (residual demand `R(p) = D(p|p**)`) is `(p − c)R(p)`; its right derivative at
`p**` is `A`: the increase in profit from a slight price increase is proportional to `A`. -/
theorem claim_5_7_ae {R : ℝ → ℝ} {R' ps c : ℝ} (hR : HasDerivWithinAt R R' (Set.Ici ps) ps) :
    HasDerivWithinAt (fun p => (p - c) * R p) (ddA R ps c R') (Set.Ici ps) ps := by
  have h : HasDerivWithinAt (fun p => (p - c) * R p) (1 * R ps + (ps - c) * R') (Set.Ici ps)
      ps := (((hasDerivAt_id' ps).sub_const c).hasDerivWithinAt).mul hR
  convert h using 1
  unfold ddA
  ring

/-- **Claim** (Tirole, §5.7.2.3, p. 232): "efficient rationing yields the lowest residual-demand
curve". With unit-demand consumers (valuations `v`), whichever set `A` of consumers firm 1
serves, the unserved consumers willing to pay `p₂` number at least `max{D(p₂) − q̄₁, 0}`
(`q̄₁ = #A`), with equality for the efficient allocation (`claim_5_3_b_resid`); proportional
rationing is also above it (`claim_5_3_e`). -/
theorem claim_5_7_af {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (A : Finset ι)
    (p₂ : ℝ) :
    effResid (unitDemand v) A.card p₂ ≤
      (((Finset.univ.filter fun k => p₂ ≤ v k) \ A).card : ℝ) := by
  unfold effResid unitDemand
  have h := Finset.le_card_sdiff A (Finset.univ.filter fun k => p₂ ≤ v k)
  have h' : ((((Finset.univ.filter fun k => p₂ ≤ v k).card - A.card : ℕ)) : ℝ) ≤
      (((Finset.univ.filter fun k => p₂ ≤ v k) \ A).card : ℝ) := by exact_mod_cast h
  rw [rr_natCast_sub] at h'
  exact h'

/-- **Claim** (Tirole, §5.7.2.3, p. 232). If the residual demand exceeds the efficient-rationing
one just above `p**` (`D(p₂|p**) > D(p₂) − q**`) and the two agree at `p**`, the right slope of
the residual demand is at least `D'(p**)`: so the assumption `D'(p**|p**) > D'(p**)` is only
"slightly stronger". -/
theorem claim_5_7_ag {R D : ℝ → ℝ} {R' D' ps qs : ℝ}
    (hR : HasDerivWithinAt R R' (Set.Ici ps) ps) (hD : HasDerivAt D D' ps)
    (h0 : R ps = D ps - qs) (habove : ∀ᶠ p in 𝓝[>] ps, D p - qs < R p) : D' ≤ R' := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1
    (hR.mono Set.Ioi_subset_Ici_self)
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1
    (hD.hasDerivWithinAt (s := Set.Ioi ps))
  refine le_of_tendsto_of_tendsto h2 h1 ?_
  filter_upwards [habove, self_mem_nhdsWithin] with p hp hpp
  have hpp : ps < p := hpp
  rw [slope_def_field, slope_def_field]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **Claim** (Tirole, §5.7.2.3, p. 232): `D'(p**) = 1/P'(2q**)`. If `D(P(Q)) = Q` near
`Q = 2q**`, `P` has derivative `P'` at `2q**` and `D` has derivative `D'` at `P(2q**)`, then
`D' = 1/P'`. -/
theorem claim_5_7_ah {P D : ℝ → ℝ} {P' D' Q : ℝ} (hP : HasDerivAt P P' Q)
    (hD : HasDerivAt D D' (P Q)) (hinv : ∀ᶠ x in 𝓝 Q, D (P x) = x) : D' = 1 / P' := by
  have h1 : HasDerivAt (fun x => D (P x)) (D' * P') Q := hD.comp Q hP
  have h2 : HasDerivAt (fun x => D (P x)) 1 Q :=
    (hasDerivAt_id Q).congr_of_eventuallyEq (by simpa [Filter.EventuallyEq, eq_comm] using hinv)
  have h3 : D' * P' = 1 := h1.unique h2
  have hP0 : P' ≠ 0 := by
    rintro rfl
    simp at h3
  field_simp
  exact h3

/-- **Claim** (Tirole, §5.7.2.3, p. 232). Using the Cournot first-order condition
`P'q** + p** − c − c₀ = 0` (`P' = P'(2q**) < 0`, `q** > 0`, `c₀ ≥ 0`), `D(p**|p**) = q**` and
the stronger assumption `D'(p**|p**) > 1/P'(2q**)`: `A > c₀/P'(2q**)`. -/
theorem claim_5_7_ai {R : ℝ → ℝ} {R' P' ps qs c c₀ : ℝ} (hP' : P' < 0) (hqs : 0 < qs)
    (hc₀ : 0 ≤ c₀) (hfoc : P' * qs + ps - c - c₀ = 0) (hR0 : R ps = qs) (hR' : 1 / P' < R') :
    c₀ / P' < ddA R ps c R' := by
  unfold ddA
  have hpc : 0 < ps - c := by nlinarith
  have e : c₀ / P' = qs + (ps - c) * (1 / P') := by
    have hP0 : P' ≠ 0 := hP'.ne
    rw [show ps - c = c₀ - P' * qs by linarith]
    field_simp
    ring
  rw [e, hR0]
  nlinarith [mul_lt_mul_of_pos_left hR' hpc]

/-- A positive `A` gives firm 2 a profitable upward price deviation at `p** > c`: with capacity
`q** > 0` sunk, some `p > p**` earns `(p − c)min{q**, D(p|p**)} > (p** − c)q**`. -/
theorem dd_deviation {R : ℝ → ℝ} {R' ps qs c : ℝ} (hR : HasDerivWithinAt R R' (Set.Ici ps) ps)
    (hR0 : R ps = qs) (hqs : 0 < qs) (hpc : c < ps) (hA : 0 < ddA R ps c R') :
    ∃ p, ps < p ∧ (ps - c) * qs < (p - c) * min qs (R p) := by
  have hf := rr_eventually_gt (claim_5_7_ae (c := c) hR) hA
  obtain ⟨p, hp, hpp⟩ := (hf.and self_mem_nhdsWithin).exists
  have hpp : ps < p := hpp
  refine ⟨p, hpp, ?_⟩
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ p - c)]
  rw [hR0] at hp
  exact lt_min (mul_lt_mul_of_pos_right (by linarith) hqs) hp

/-- **Claim** (Tirole, §5.7.2.3, p. 233), Davidson–Deneckere. Suppose `c₀ = 0`. Then `A > 0`,
so firm 2 has an incentive to raise its price above the market-clearing price `p**` at the
Cournot capacities: some `p > p**` earns strictly more than `(p** − c)q**`. Hence the Cournot
outcome (capacities `q**`, prices `p**`) is not an equilibrium of the two-stage game. -/
theorem claim_5_7_aj {R : ℝ → ℝ} {R' P' ps qs c : ℝ} (hP' : P' < 0) (hqs : 0 < qs)
    (hfoc : P' * qs + ps - c - 0 = 0) (hR : HasDerivWithinAt R R' (Set.Ici ps) ps)
    (hR0 : R ps = qs) (hR' : 1 / P' < R') :
    0 < ddA R ps c R' ∧ ∃ p, ps < p ∧ (ps - c) * qs < (p - c) * min qs (R p) := by
  have hA : 0 < ddA R ps c R' := by
    have := claim_5_7_ai hP' hqs le_rfl hfoc hR0 hR'
    rwa [zero_div] at this
  exact ⟨hA, dd_deviation hR hR0 hqs (by nlinarith) hA⟩

/-- **Claim** (Tirole, §5.7.2.3, p. 233), "more generally, the same holds if `c₀` is small and
the residual-demand curve is sufficiently above the one obtained for the efficient rationing
rule". Given the first-order condition, `A = c₀/P' + (p** − c)(D'(p**|p**) − 1/P')`, so
`A > 0` (and firm 2 gains by raising its price, `dd_deviation`) iff
`(p** − c)(D'(p**|p**) − 1/P') > −c₀/P'`. -/
theorem claim_5_7_ak {R : ℝ → ℝ} {R' P' ps qs c c₀ : ℝ} (hP' : P' < 0)
    (hfoc : P' * qs + ps - c - c₀ = 0) (hR0 : R ps = qs) :
    ddA R ps c R' = c₀ / P' + (ps - c) * (R' - 1 / P') ∧
      (0 < ddA R ps c R' ↔ -(c₀ / P') < (ps - c) * (R' - 1 / P')) := by
  have e : ddA R ps c R' = c₀ / P' + (ps - c) * (R' - 1 / P') := by
    unfold ddA
    rw [hR0]
    have hP0 : P' ≠ 0 := hP'.ne
    field_simp
    linarith
  refine ⟨e, ?_⟩
  rw [e]
  constructor <;> intro h <;> linarith

/-- The Davidson–Deneckere hypotheses are consistent: linear demand `D(p) = 1 − p`
(`P(Q) = 1 − Q`, `P' = −1`), `c = c₀ = 0`, Cournot capacities `q** = 1/3`, `p** = 1/3`, and
proportional rationing `D(p|p**) = D(p)(D(p**) − q**)/D(p**) = (1 − p)/2`. Then `q**` maximises
`q[P(q + q**)]`, the first-order condition holds, the residual demand exceeds the efficient one
just above `p**`, `D'(p**|p**) = −1/2 > −1 = 1/P'`, and `A = 1/6 > 0`. -/
theorem dd_instance :
    let D : ℝ → ℝ := fun p => 1 - p
    let R : ℝ → ℝ := propResid D (1 / 3) (1 / 3)
    (∀ q : ℝ, 0 ≤ q → q * ((1 - (q + 1 / 3)) - 0 - 0) ≤ 1 / 3 * ((1 - (1 / 3 + 1 / 3)) - 0 - 0)) ∧
      (-1 : ℝ) * (1 / 3) + 1 / 3 - 0 - 0 = 0 ∧ R (1 / 3) = 1 / 3 ∧
      HasDerivWithinAt R (-1 / 2) (Set.Ici (1 / 3)) (1 / 3) ∧
      (∀ p, 1 / 3 < p → D p - 1 / 3 < R p) ∧ 1 / (-1 : ℝ) < -1 / 2 ∧
      ddA R (1 / 3) 0 (-1 / 2) = 1 / 6 := by
  intro D R
  have hR : ∀ p, R p = (1 - p) / 2 := by
    intro p
    change (1 - p) * (((1 - 1 / 3) - 1 / 3) / (1 - 1 / 3)) = _
    ring
  refine ⟨fun q _ => by nlinarith [sq_nonneg (q - 1 / 3)], by norm_num, by rw [hR]; norm_num,
    ?_, fun p hp => by rw [hR]; change 1 - p - 1 / 3 < _; linarith, by norm_num, ?_⟩
  · have : HasDerivAt (fun p : ℝ => (1 - p) / 2) (-1 / 2) (1 / 3) := by
      convert ((hasDerivAt_id (1 / 3 : ℝ)).const_sub 1).div_const 2 using 1
      norm_num
    exact (this.congr_of_eventuallyEq (Filter.Eventually.of_forall hR)).hasDerivWithinAt
  · unfold ddA
    rw [hR]
    norm_num

/-! ### §5.7.2.4 The simultaneous quantity–price game (Gertner, p. 233) -/

/-- The rationing rules allowed in the simultaneous quantity–price game. `res pₗ s pₕ` is the
residual demand at the higher price `pₕ` when the lower-price firm (price `pₗ`) sells `s`; it is
at least the efficient one, `max{D(pₕ) − s, 0}` ("efficient rationing yields the lowest
residual-demand curve", p. 232) and at most the demand left unserved at `pₗ`. `tie p qᵢ qⱼ` is
firm `i`'s sales at a common price: between `0` and its output, with total sales at most
`D(p)`. -/
structure GertnerRule (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) : Prop where
  resid_ge : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → max (D ph - s) 0 ≤ res pl s ph
  resid_le : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ max (D pl - s) 0
  tie_nonneg : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → 0 ≤ tie p qi qj
  tie_le : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ qi
  tie_sum : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj + tie p qj qi ≤ D p

/-- Sales of firm `i` choosing quantity `qᵢ` and price `a` when the rival chooses `(qⱼ, b)`
(Tirole, §5.7.2.4, p. 233): the lower-price firm sells `min{qᵢ, D(a)}`; the higher-price firm
sells at most its output out of the residual demand left by the rival's sales. -/
noncomputable def gSales (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (qi a qj b : ℝ) : ℝ :=
  if a < b then min qi (D a) else if b < a then min qi (res b (min qj (D b)) a) else tie a qi qj

/-- Profit in the quantity–price game: production costs `c qᵢ` are paid whether or not the
output is sold. -/
noncomputable def gProfit (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c qi a qj b : ℝ) : ℝ :=
  a * gSales D res tie qi a qj b - c * qi

/-- A pure-strategy equilibrium `((q₁, p₁), (q₂, p₂))` of the simultaneous quantity–price game:
outputs are nonnegative and no firm gains by any deviation `(q, p)` with `q ≥ 0`. -/
def IsGertnerNE (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c q1 p1 q2 p2 : ℝ) : Prop :=
  0 ≤ q1 ∧ 0 ≤ q2 ∧
    (∀ q p, 0 ≤ q → gProfit D res tie c q p q2 p2 ≤ gProfit D res tie c q1 p1 q2 p2) ∧
    ∀ q p, 0 ≤ q → gProfit D res tie c q p q1 p1 ≤ gProfit D res tie c q2 p2 q1 p1

variable {D : ℝ → ℝ} {res tie : ℝ → ℝ → ℝ → ℝ}

theorem gSales_lt {qi a qj b : ℝ} (h : a < b) : gSales D res tie qi a qj b = min qi (D a) := by
  simp only [gSales, h, ↓reduceIte]

theorem gSales_gt {qi a qj b : ℝ} (h : b < a) :
    gSales D res tie qi a qj b = min qi (res b (min qj (D b)) a) := by
  simp only [gSales, not_lt.2 h.le, h, ↓reduceIte]

theorem gSales_eq {qi a qj : ℝ} : gSales D res tie qi a qj a = tie a qi qj := by
  simp only [gSales, lt_irrefl, ↓reduceIte]

/-- Sales are between `0` and the firm's output. -/
theorem gSales_bounds (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {qi a qj b : ℝ}
    (hqi : 0 ≤ qi) (hqj : 0 ≤ qj) :
    0 ≤ gSales D res tie qi a qj b ∧ gSales D res tie qi a qj b ≤ qi := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [gSales_lt h]
    exact ⟨le_min hqi (hnn a), min_le_left _ _⟩
  · rw [gSales_eq]
    exact ⟨R.tie_nonneg a qi qj hqi hqj, R.tie_le a qi qj hqi hqj⟩
  · rw [gSales_gt h]
    have h1 := R.resid_ge b (min qj (D b)) a h (le_min hqj (hnn b)) (min_le_right _ _)
    exact ⟨le_min hqi ((le_max_right _ _).trans h1), min_le_left _ _⟩

/-- Producing nothing earns exactly zero. -/
theorem gProfit_zero (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c a qj b : ℝ}
    (hqj : 0 ≤ qj) : gProfit D res tie c 0 a qj b = 0 := by
  obtain ⟨h1, h2⟩ := gSales_bounds (a := a) (b := b) R hnn le_rfl hqj
  unfold gProfit
  rw [le_antisymm h2 h1]
  ring

/-- Profit is at most the margin times sales (unsold output is a pure cost). -/
theorem gProfit_le (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c qi a qj b : ℝ}
    (hc : 0 ≤ c) (hqi : 0 ≤ qi) (hqj : 0 ≤ qj) :
    gProfit D res tie c qi a qj b ≤ (a - c) * gSales D res tie qi a qj b := by
  obtain ⟨h1, h2⟩ := gSales_bounds (a := a) (b := b) R hnn hqi hqj
  unfold gProfit
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

/-- Undercutting and producing the whole demand `D(a)` earns `(a − c)D(a)`. -/
theorem gProfit_undercut {c a qj b : ℝ} (h : a < b) :
    gProfit D res tie c (D a) a qj b = (a - c) * D a := by
  unfold gProfit
  rw [gSales_lt h, min_self]
  ring

/-- Against a rival producing nothing, charging `a` above the rival and producing `D(a)` earns
`(a − c)D(a)`: the residual demand is the whole demand. -/
theorem gProfit_vs_zero (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c a b : ℝ}
    (h : b < a) : gProfit D res tie c (D a) a 0 b = (a - c) * D a := by
  have h0 : min 0 (D b) = 0 := min_eq_left (hnn b)
  have h1 := R.resid_ge b 0 a h le_rfl (hnn b)
  rw [sub_zero, max_eq_left (hnn a)] at h1
  unfold gProfit
  rw [gSales_gt h, h0, min_eq_left h1]
  ring

/-- A firm with a nonnegative profit at a price below `c > 0` produces nothing. -/
theorem g_zero_q {a c q s : ℝ} (hac : a < c) (hc : 0 < c) (hs0 : 0 ≤ s) (hsq : s ≤ q)
    (h : 0 ≤ a * s - c * q) : q = 0 := by
  by_contra hq
  have hq' : 0 < q := lt_of_le_of_ne (hs0.trans hsq) (Ne.symm hq)
  rcases le_or_gt 0 a with ha | ha
  · nlinarith [mul_le_mul_of_nonneg_left hsq ha]
  · nlinarith [mul_nonneg (neg_nonneg.2 ha.le) hs0]

/-- Continuity: above `c`, there are prices arbitrarily close to `c` with demand above any
level `L < D(c)`. -/
theorem g_exists_near (hcont : Continuous D) {L c x : ℝ} (hL : L < D c) (hx : c < x) :
    ∃ p, c < p ∧ p < x ∧ L < D p := by
  have h1 : ∀ᶠ p in 𝓝[>] c, L < D p :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds hL))
  obtain ⟨p, hp, hp1, hp2⟩ := (h1.and (Ioo_mem_nhdsGT hx)).exists
  exact ⟨p, hp1, hp2, hp⟩

/-- No pure equilibrium with different prices (the Bertrand–Edgeworth step of p. 233). -/
theorem g_no_ne_lt (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p)
    {c : ℝ} (hc : 0 < c) (hDc : 0 < D c) {qi pi qj pj : ℝ} (hqi : 0 ≤ qi) (hqj : 0 ≤ qj)
    (hi : ∀ q p, 0 ≤ q → gProfit D res tie c q p qj pj ≤ gProfit D res tie c qi pi qj pj)
    (hj : ∀ q p, 0 ≤ q → gProfit D res tie c q p qi pi ≤ gProfit D res tie c qj pj qi pi)
    (hlt : pi < pj) : False := by
  have hsi : gSales D res tie qi pi qj pj = min qi (D pi) := gSales_lt hlt
  rcases lt_or_ge c pi with hcp | hcp
  · -- `pᵢ > c`: firm `j` could undercut, so it sells; then firm `i` left demand unserved.
    obtain ⟨p', hp1, hp2, hp3⟩ := g_exists_near hcont hDc hcp
    have hPj : 0 < gProfit D res tie c qj pj qi pi := by
      have := hj (D p') p' (hnn p')
      rw [gProfit_undercut hp2] at this
      nlinarith [mul_pos (sub_pos.2 hp1) hp3]
    set s := min qi (D pi) with hs
    have hsj : 0 < gSales D res tie qj pj qi pi := by
      by_contra hneg
      have h0 : gSales D res tie qj pj qi pi = 0 :=
        le_antisymm (not_lt.1 hneg) (gSales_bounds R hnn hqj hqi).1
      unfold gProfit at hPj
      rw [h0] at hPj
      nlinarith
    rw [gSales_gt hlt, ← hs] at hsj
    have hr : 0 < res pi s pj := lt_of_lt_of_le hsj (min_le_right _ _)
    have hr2 := R.resid_le pi s pj hlt (le_min hqi (hnn pi)) (min_le_right _ _)
    have hsD : s < D pi := by
      by_contra h'
      rw [max_eq_right (by linarith)] at hr2
      linarith
    have hqD : qi < D pi := by
      rcases min_lt_iff.1 (hs ▸ hsD) with h | h
      · exact h
      · exact absurd h (lt_irrefl _)
    have hdev := hi (D pi) pi (hnn pi)
    rw [gProfit_undercut hlt] at hdev
    have hseq : s = qi := by rw [hs]; exact min_eq_left hqD.le
    unfold gProfit at hdev
    rw [hsi, hseq] at hdev
    nlinarith [mul_lt_mul_of_pos_left hqD (sub_pos.2 hcp)]
  · have hPi : gProfit D res tie c qi pi qj pj ≤ 0 := by
      have := gProfit_le (a := pi) (b := pj) R hnn hc.le hqi hqj
      nlinarith [(gSales_bounds (a := pi) (b := pj) R hnn hqi hqj).1]
    rcases lt_or_ge c pj with hcj | hcj
    · obtain ⟨p', hp1, hp2, hp3⟩ := g_exists_near hcont hDc hcj
      have := hi (D p') p' (hnn p')
      rw [gProfit_undercut hp2] at this
      nlinarith [mul_pos (sub_pos.2 hp1) hp3]
    · have hpic : pi < c := lt_of_lt_of_le hlt hcj
      have h0 := hi 0 pi le_rfl
      rw [gProfit_zero R hnn hqj] at h0
      have hb := gSales_bounds (a := pi) (b := pj) R hnn hqi hqj
      have hq0 : qi = 0 := g_zero_q hpic hc hb.1 hb.2 h0
      subst hq0
      have hPj : gProfit D res tie c qj pj 0 pi ≤ 0 := by
        have := gProfit_le (a := pj) (b := pi) R hnn hc.le hqj le_rfl
        nlinarith [(gSales_bounds (a := pj) (b := pi) R hnn hqj le_rfl).1]
      obtain ⟨p', hp1, -, hp3⟩ := g_exists_near hcont hDc (lt_add_one c)
      have := hj (D p') p' (hnn p')
      rw [gProfit_vs_zero R hnn (by linarith)] at this
      nlinarith [mul_pos (sub_pos.2 hp1) hp3]

/-- At a common price `c`, the other firm raising its price slightly faces the residual demand
`D(p') − sⱼ` left by a rival producing `sⱼ ≤ D(c)`. -/
theorem g_tie_dev (R : GertnerRule D res tie) {c p' qj : ℝ} (hcp : c < p') (hqj : 0 ≤ qj)
    (hqjD : qj ≤ D c) (hlt : qj < D p') :
    gProfit D res tie c (D p' - qj) p' qj c = (p' - c) * (D p' - qj) := by
  have h1 := R.resid_ge c qj p' hcp hqj hqjD
  rw [max_eq_left (by linarith)] at h1
  unfold gProfit
  rw [gSales_gt hcp, min_eq_left hqjD, min_eq_left h1]
  ring

/-- No pure equilibrium with a common price (p. 233): above `c` a firm undercuts; at `c` at
least one firm supplies less than `D(c)` and the other raises its price. -/
theorem g_no_ne_eq (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p)
    {c : ℝ} (hc : 0 < c) (hDc : 0 < D c) {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (h1 : ∀ q p', 0 ≤ q → gProfit D res tie c q p' q2 p ≤ gProfit D res tie c q1 p q2 p)
    (h2 : ∀ q p', 0 ≤ q → gProfit D res tie c q p' q1 p ≤ gProfit D res tie c q2 p q1 p) :
    False := by
  have e1 : gProfit D res tie c q1 p q2 p = p * tie p q1 q2 - c * q1 := by
    unfold gProfit; rw [gSales_eq]
  have e2 : gProfit D res tie c q2 p q1 p = p * tie p q2 q1 - c * q2 := by
    unfold gProfit; rw [gSales_eq]
  have t1 := R.tie_nonneg p q1 q2 hq1 hq2
  have t2 := R.tie_nonneg p q2 q1 hq2 hq1
  have u1 := R.tie_le p q1 q2 hq1 hq2
  have u2 := R.tie_le p q2 q1 hq2 hq1
  have hsum := R.tie_sum p q1 q2 hq1 hq2
  have z1 := h1 0 p le_rfl
  have z2 := h2 0 p le_rfl
  rw [gProfit_zero R hnn hq2] at z1
  rw [gProfit_zero R hnn hq1] at z2
  rcases lt_trichotomy c p with hcp | rfl | hpc
  · have hlim : Tendsto (fun x => (x - c) * D x) (𝓝[<] p) (𝓝 ((p - c) * D p)) :=
      (((continuous_id.sub continuous_const).mul hcont).tendsto p).mono_left nhdsWithin_le_nhds
    have b1 : (p - c) * D p ≤ gProfit D res tie c q1 p q2 p := by
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have := h1 (D x) x (hnn x)
      rwa [gProfit_undercut hx] at this
    obtain ⟨p', hp1, hp2, hp3⟩ := g_exists_near hcont hDc hcp
    have b2 := h2 (D p') p' (hnn p')
    rw [gProfit_undercut hp2] at b2
    rw [e1] at b1
    rw [e2] at b2
    nlinarith [mul_pos (sub_pos.2 hp1) hp3, mul_le_mul_of_nonneg_left u1 hc.le,
      mul_le_mul_of_nonneg_left u2 hc.le, mul_le_mul_of_nonneg_left hsum (sub_pos.2 hcp).le]
  · have hs1 : q1 = tie c q1 q2 := by rw [e1] at z1; nlinarith
    have hs2 : q2 = tie c q2 q1 := by rw [e2] at z2; nlinarith
    rcases lt_or_ge q2 (D c) with hlt | hge
    · obtain ⟨p', hp1, -, hp3⟩ := g_exists_near hcont hlt (lt_add_one c)
      have := h1 (D p' - q2) p' (by linarith)
      rw [g_tie_dev R hp1 hq2 hlt.le hp3, e1] at this
      nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 hp3)]
    · have hlt : q1 < D c := by linarith
      obtain ⟨p', hp1, -, hp3⟩ := g_exists_near hcont hlt (lt_add_one c)
      have := h2 (D p' - q1) p' (by linarith)
      rw [g_tie_dev R hp1 hq1 hlt.le hp3, e2] at this
      nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 hp3)]
  · have hq20 : q2 = 0 := g_zero_q hpc hc t2 u2 (by rw [← e2]; exact z2)
    subst hq20
    obtain ⟨p', hp1, -, hp3⟩ := g_exists_near hcont hDc (lt_add_one c)
    have := h1 (D p') p' (hnn p')
    rw [gProfit_vs_zero R hnn (by linarith), e1] at this
    nlinarith [mul_pos (sub_pos.2 hp1) hp3, mul_le_mul_of_nonneg_left u1 hc.le,
      mul_nonneg (sub_nonneg.2 hpc.le) t1]

/-- **Claim** (Tirole, §5.7.2.4, p. 233), Gertner: "no pure-strategy equilibrium exists" in the
simultaneous quantity–price game with constant marginal cost `c > 0`, for any rationing rule in
`GertnerRule`, when demand is continuous, nonnegative and `D(c) > 0`. -/
theorem claim_5_7_al (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p)
    {c : ℝ} (hc : 0 < c) (hDc : 0 < D c) (q1 p1 q2 p2 : ℝ) :
    ¬ IsGertnerNE D res tie c q1 p1 q2 p2 := by
  rintro ⟨hq1, hq2, h1, h2⟩
  rcases lt_trichotomy p1 p2 with h | rfl | h
  · exact g_no_ne_lt R hcont hnn hc hDc hq1 hq2 h1 h2 h
  · exact g_no_ne_eq R hcont hnn hc hDc hq1 hq2 h1 h2
  · exact g_no_ne_lt R hcont hnn hc hDc hq2 hq1 h2 h1 h

/-- Efficient rationing as a residual-demand rule. -/
noncomputable def gEffRes (D : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun _ s ph => max (D ph - s) 0

/-- Equal sharing of demand at a common price (each firm sells at most its output). -/
noncomputable def gHalfTie (D : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun p qi _ => min qi (D p / 2)

/-- Efficient rationing with equal sharing at ties is in `GertnerRule`. -/
theorem gertnerRule_eff (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) :
    GertnerRule D (gEffRes D) (gHalfTie D) where
  resid_ge _ _ _ _ _ _ := le_rfl
  resid_le pl s ph h _ _ := max_le_max (by linarith [hanti h.le]) le_rfl
  tie_nonneg p _ _ hqi _ := le_min hqi (by linarith [hnn p])
  tie_le _ _ _ _ _ := min_le_left _ _
  tie_sum p qi qj _ _ := by
    unfold gHalfTie
    linarith [min_le_right qi (D p / 2), min_le_right qj (D p / 2)]

/-- Proportional rationing (`propResid`) with equal sharing at ties is in `GertnerRule`. -/
theorem gertnerRule_prop (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) :
    GertnerRule D (fun pl s ph => propResid D pl s ph) (gHalfTie D) where
  resid_ge pl s ph h hs hsD := by
    rcases (hnn pl).lt_or_eq with hD | hD
    · exact (claim_5_3_e hanti hnn h.le hD hs hsD).1
    · have hs0 : s = 0 := le_antisymm (hD ▸ hsD) hs
      have hph : D ph = 0 := le_antisymm (hD ▸ hanti h.le) (hnn ph)
      simp [propResid, hs0, hph]
  resid_le pl s ph h hs hsD := by
    rcases (hnn pl).lt_or_eq with hD | hD
    · unfold propResid
      have ht : 0 ≤ (D pl - s) / D pl := div_nonneg (by linarith) hD.le
      have e : D pl * ((D pl - s) / D pl) = D pl - s := by field_simp
      have := mul_le_mul_of_nonneg_right (hanti h.le) ht
      exact le_max_of_le_left (by linarith)
    · simp [propResid, ← hD]
  tie_nonneg p _ _ hqi _ := le_min hqi (by linarith [hnn p])
  tie_le _ _ _ _ _ := min_le_left _ _
  tie_sum p qi qj _ _ := by
    unfold gHalfTie
    linarith [min_le_right qi (D p / 2), min_le_right qj (D p / 2)]

/-- The demand `D(p) = max{1 − p, 0}` used in the examples. -/
noncomputable def gLinD (p : ℝ) : ℝ := max (1 - p) 0

theorem gLinD_anti : Antitone gLinD := fun _ _ h => max_le_max (by linarith) le_rfl

theorem gLinD_nonneg (p : ℝ) : 0 ≤ gLinD p := le_max_right _ _

/-- **Claim** (Tirole, §5.7.2.4, p. 233), the role of `c > 0`. Tirole's step "at least one firm
would supply strictly less than `D(c)` (otherwise, the firms would lose money)" needs `c > 0`:
with `c = 0`, `D(p) = max{1 − p, 0}` and efficient rationing, both firms charging `0` and
producing `D(0) = 1` is a pure-strategy equilibrium. -/
theorem claim_5_7_al_c_zero : IsGertnerNE gLinD (gEffRes gLinD) (gHalfTie gLinD) 0 1 0 1 0 := by
  have R := gertnerRule_eff gLinD_anti gLinD_nonneg
  have hv : gProfit gLinD (gEffRes gLinD) (gHalfTie gLinD) 0 1 0 1 0 = 0 := by
    unfold gProfit; ring
  have key : ∀ q p, 0 ≤ q → gProfit gLinD (gEffRes gLinD) (gHalfTie gLinD) 0 q p 1 0 ≤ 0 := by
    intro q p hq
    rcases lt_trichotomy p 0 with h | rfl | h
    · unfold gProfit
      rw [gSales_lt h]
      nlinarith [le_min hq (gLinD_nonneg p)]
    · unfold gProfit; ring_nf; exact le_rfl
    · unfold gProfit
      rw [gSales_gt h]
      have h1 : min 1 (gLinD 0) = 1 := by unfold gLinD; norm_num
      have h2 : gEffRes gLinD 0 1 p = 0 := by
        unfold gEffRes gLinD
        exact max_eq_right (by rw [sub_nonpos]; exact max_le (by linarith) zero_le_one)
      rw [h1, h2, min_eq_right hq]
      ring_nf
      exact le_rfl
  refine ⟨zero_le_one, zero_le_one, fun q p hq => ?_, fun q p hq => ?_⟩ <;>
    · rw [hv]; exact key q p hq

/-! ### Exercise 5.9: mixed strategies in the quantity–price game (pp. 233, 236) -/

/-- Expected profit of the pure choice `(q, p)` when the rival draws its price `p'` from `μ` and
produces `Q(p')` at that price. -/
noncomputable def gExpProfit (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (μ : Measure ℝ)
    (Q : ℝ → ℝ) (q p : ℝ) : ℝ :=
  p * ∫ p', gSales D res tie q p (Q p') p' ∂μ - c * q

/-- The expected profit against a rival that produces `D(p')` at its price `p'`: the firm sells
`min{q, D(p)}` when the rival's price is higher, the tie quantity when it is equal, and nothing
when the rival undercuts (the rival then serves everyone willing to pay `p`). -/
noncomputable def gPay (D : ℝ → ℝ) (tie : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (μ : Measure ℝ) (q p : ℝ) : ℝ :=
  p * (μ.real (Set.Ioi p) * min q (D p) + μ.real {p} * tie p q (D p)) - c * q

/-- Exercise 5.9 (ii), the key step: if the rival produces `D(p')` at its price `p'`, consumers
are never rationed by it, so the expected profit is `gPay`, whatever the residual-demand rule. -/
theorem gExpProfit_eq (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (μ : Measure ℝ)
    [IsFiniteMeasure μ] {c q p : ℝ} (hq : 0 ≤ q) :
    gExpProfit D res tie c μ D q p = gPay D tie c μ q p := by
  have hfun : (fun p' => gSales D res tie q p (D p') p') = fun p' =>
      (Set.Ioi p).indicator (fun _ => min q (D p)) p' +
        ({p} : Set ℝ).indicator (fun _ => tie p q (D p)) p' := by
    funext p'
    rcases lt_trichotomy p p' with h | rfl | h
    · rw [gSales_lt h, Set.indicator_of_mem (Set.mem_Ioi.2 h),
        Set.indicator_of_notMem (by simp [h.ne']), add_zero]
    · rw [gSales_eq, Set.indicator_of_notMem (by simp),
        Set.indicator_of_mem (Set.mem_singleton p), zero_add]
    · have h1 := R.resid_le p' (D p') p h (hnn p') le_rfl
      have h2 := R.resid_ge p' (D p') p h (hnn p') le_rfl
      rw [sub_self, max_self] at h1
      have h0 : res p' (D p') p = 0 := le_antisymm h1 ((le_max_right _ _).trans h2)
      rw [gSales_gt h, min_self, h0, min_eq_right hq, Set.indicator_of_notMem (by simp [h.le]),
        Set.indicator_of_notMem (by simp [h.ne]), add_zero]
  unfold gExpProfit gPay
  rw [hfun, integral_add, integral_indicator_const _ measurableSet_Ioi,
    integral_indicator_const _ (measurableSet_singleton p)]
  · simp only [smul_eq_mul]
  · exact (integrable_const _).indicator measurableSet_Ioi
  · exact (integrable_const _).indicator (measurableSet_singleton p)

/-- A mixed-strategy equilibrium of the quantity–price game in the class of Exercise 5.9 (ii):
firm `i` draws its price from `μᵢ` and produces `D(p)` at price `p`. No pure deviation `(q, p)`
earns more than the value `Vᵢ`, and almost every price drawn earns exactly `Vᵢ`. -/
def IsGertnerMixedEqm (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (μ1 μ2 : Measure ℝ)
    (V1 V2 : ℝ) : Prop :=
  IsProbabilityMeasure μ1 ∧ IsProbabilityMeasure μ2 ∧
    (∀ q p, 0 ≤ q → gExpProfit D res tie c μ2 D q p ≤ V1) ∧
    (∀ᵐ p ∂μ1, gExpProfit D res tie c μ2 D (D p) p = V1) ∧
    (∀ q p, 0 ≤ q → gExpProfit D res tie c μ1 D q p ≤ V2) ∧
    ∀ᵐ p ∂μ2, gExpProfit D res tie c μ1 D (D p) p = V2

theorem gPay_zero (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (μ : Measure ℝ)
    {c p : ℝ} : gPay D tie c μ 0 p = 0 := by
  have h1 := R.tie_nonneg p 0 (D p) le_rfl (hnn p)
  have h2 := R.tie_le p 0 (D p) le_rfl (hnn p)
  unfold gPay
  rw [le_antisymm h2 h1, min_eq_left (hnn p)]
  ring

/-- The payoff of `(D(p), p)` is at most `(p·Pr{p' ≥ p} − c)D(p)` for `p ≥ 0`. -/
theorem gPay_le_H (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c p : ℝ} (hp : 0 ≤ p) :
    gPay D tie c μ (D p) p ≤ (p * μ.real (Set.Ici p) - c) * D p := by
  have t := R.tie_le p (D p) (D p) (hnn p) (hnn p)
  have w2 : 0 ≤ μ.real {p} := measureReal_nonneg
  have hI := ks_real_Ici μ p
  unfold gPay
  rw [min_self, hI]
  nlinarith [mul_le_mul_of_nonneg_left t (mul_nonneg hp w2)]

/-- A positive payoff from `(D(p), p)` needs `p > c`, `D(p) > 0` and `p·Pr{p' ≥ p} > c`. -/
theorem gPay_pos (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c p : ℝ} (hc : 0 < c) (h : 0 < gPay D tie c μ (D p) p) :
    c < p ∧ 0 < D p ∧ c < p * μ.real (Set.Ici p) := by
  have t0 := R.tie_nonneg p (D p) (D p) (hnn p) (hnn p)
  have w1 : 0 ≤ μ.real (Set.Ioi p) := measureReal_nonneg
  have w2 : 0 ≤ μ.real {p} := measureReal_nonneg
  have hD := hnn p
  have hp : 0 < p := by
    by_contra hp
    unfold gPay at h
    rw [min_self] at h
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hp))
      (add_nonneg (mul_nonneg w1 hD) (mul_nonneg w2 t0))]
  have hle := gPay_le_H R hnn μ (c := c) hp.le
  have hH : μ.real (Set.Ici p) ≤ 1 := measureReal_le_one
  have hDp : 0 < D p := by
    rcases hD.lt_or_eq with h' | h'
    · exact h'
    · have : (p * μ.real (Set.Ici p) - c) * D p = 0 := by rw [← h']; ring
      linarith
  have hpH : c < p * μ.real (Set.Ici p) := by
    by_contra h'
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h')) hDp.le]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hH hp.le], hDp, hpH⟩

/-- Against a rival that never charges `p'` or less, `(D(p'), p')` earns `(p' − c)D(p')`. -/
theorem gPay_undercut (μ : Measure ℝ) [IsProbabilityMeasure μ] {c p' : ℝ}
    (h : μ (Set.Iic p') = 0) : gPay D tie c μ (D p') p' = (p' - c) * D p' := by
  have h1 : μ.real {p'} = 0 := (measureReal_eq_zero_iff).2
    (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) h)
  have h2 : μ.real (Set.Iio p') = 0 := (measureReal_eq_zero_iff).2
    (measure_mono_null Set.Iio_subset_Iic_self h)
  have hs := ks_real_sum μ p'
  unfold gPay
  rw [h1, show μ.real (Set.Ioi p') = 1 by linarith, min_self]
  ring

/-- If a property holds `μ`-almost everywhere and `μ(s) ≠ 0`, it holds at some point of `s`. -/
theorem g9_exists_of_ae {μ : Measure ℝ} {P : ℝ → Prop} (h : ∀ᵐ p ∂μ, P p) {s : Set ℝ}
    (hs : μ s ≠ 0) : ∃ p ∈ s, P p := by
  by_contra hne
  push Not at hne
  exact hs (measure_mono_null (fun p hp => hne p hp) (ae_iff.1 h))

/-- Exercise 5.9 (i), the lowest prices: if firm 1 earns `V₁ > 0`, firm 2 earns a positive
profit (it can undercut firm 1's lowest price, or else firm 1's lowest prices are close to `c`
and earn almost nothing). -/
theorem g9_bottom (R : GertnerRule D res tie) (hcont : Continuous D) (hanti : Antitone D)
    (hnn : ∀ p, 0 ≤ D p) {c : ℝ} (hc : 0 < c) (hDc : 0 < D c) {μ1 μ2 : Measure ℝ}
    [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2] {V1 V2 : ℝ}
    (hle2 : ∀ q p, 0 ≤ q → gPay D tie c μ1 q p ≤ V2)
    (hae1 : ∀ᵐ p ∂μ1, gPay D tie c μ2 (D p) p = V1) (hV1 : 0 < V1) : 0 < V2 := by
  by_cases hA : ∃ p', c < p' ∧ 0 < D p' ∧ μ1 (Set.Iic p') = 0
  · obtain ⟨p', h1, h2, h3⟩ := hA
    have := hle2 (D p') p' (hnn p')
    rw [gPay_undercut μ1 h3] at this
    nlinarith [mul_pos (sub_pos.2 h1) h2]
  · push Not at hA
    have hx : c < c + V1 / D c := by have := div_pos hV1 hDc; linarith
    obtain ⟨p', hp1, hp2, hp3⟩ := g_exists_near hcont hDc hx
    obtain ⟨p, hp, hpv⟩ := g9_exists_of_ae hae1 (hA p' hp1 hp3)
    have hp : p ≤ p' := hp
    obtain ⟨hcp, -, -⟩ := gPay_pos R hnn μ2 hc (hpv ▸ hV1)
    have hle := gPay_le_H R hnn μ2 (c := c) (by linarith : (0 : ℝ) ≤ p)
    have hH : μ2.real (Set.Ici p) ≤ 1 := measureReal_le_one
    have hDp : D p ≤ D c := hanti hcp.le
    have hq : (p' - c) * D c < V1 := by
      have := (lt_div_iff₀ hDc).1 (by linarith : p' - c < V1 / D c)
      linarith
    rw [hpv] at hle
    nlinarith [mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ p), hnn p,
      mul_le_mul (by linarith : p - c ≤ p' - c) hDp (hnn p) (by linarith)]

/-- The top of the support: `u = sup{p : Pr{p' ≥ p} > 0}`; every `p < u` has
`Pr{p' ≥ p} > 0` and `Pr{p' > u} = 0`. If the firm earns `V > 0` and `D(p̄) = 0`, then
`c ≤ u` (and `u` is finite). -/
theorem g9_top_facts (R : GertnerRule D res tie) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p)
    {c pb : ℝ} (hc : 0 < c) (hpb : D pb = 0) {μ μ' : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {V : ℝ} (hae : ∀ᵐ p ∂μ, gPay D tie c μ' (D p) p = V)
    (hV : 0 < V) :
    ∃ u, c ≤ u ∧ (∀ p, p < u → 0 < μ.real (Set.Ici p)) ∧ μ (Set.Ioi u) = 0 := by
  set S := {p | 0 < μ.real (Set.Ici p)} with hS
  have hgood : ∀ᵐ p ∂μ, c < p ∧ 0 < D p := by
    filter_upwards [hae] with p hp
    have := gPay_pos R hnn μ' hc (hp ▸ hV)
    exact ⟨this.1, this.2.1⟩
  have hcS : c ∈ S := by
    have h0 : μ (Set.Iic c) = 0 := by
      refine measure_mono_null (fun p hp => ?_) (ae_iff.1 hgood)
      exact fun h => absurd h.1 (not_lt.2 hp)
    have hs := ks_real_sum μ c
    have h1 : μ.real {c} = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) h0)
    have h2 : μ.real (Set.Iio c) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null Set.Iio_subset_Iic_self h0)
    change 0 < μ.real (Set.Ici c)
    rw [ks_real_Ici]
    linarith
  have hbdd : BddAbove S := by
    refine ⟨pb, fun p hp => ?_⟩
    by_contra hlt
    have h0 : μ (Set.Ici p) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hgood)
      intro h
      have : D x ≤ D pb := hanti ((not_le.1 hlt).le.trans hx)
      linarith [h.2]
    have : μ.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2 h0
    change 0 < μ.real (Set.Ici p) at hp
    linarith
  refine ⟨sSup S, le_csSup hbdd hcS, fun p hp => ?_, ?_⟩
  · obtain ⟨a, ha, hpa⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hp
    exact lt_of_lt_of_le ha (measureReal_mono (Set.Ici_subset_Ici.2 hpa.le))
  · rw [ks_Ioi_iUnion]
    refine measure_iUnion_null fun n => ?_
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : sSup S + 1 / ((n : ℝ) + 1) ∉ S := fun h => by
      have := le_csSup hbdd h
      linarith
    have h0 : μ.real (Set.Ici (sSup S + 1 / ((n : ℝ) + 1))) = 0 :=
      le_antisymm (not_lt.1 hnot) measureReal_nonneg
    exact measure_mono_null Set.Ioi_subset_Ici_self ((measureReal_eq_zero_iff).1 h0)

theorem g9_Ici_iInter (u : ℝ) : ⋂ n : ℕ, Set.Ici (u - 1 / ((n : ℝ) + 1)) = Set.Ici u := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Ici]
  constructor
  · intro h
    by_contra hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hx))
    linarith [h n]
  · intro h n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- Exercise 5.9 (i), the highest prices: if both firms earn positive profits and firm 1's
support reaches at least as high (`u`) as firm 2's, there is a contradiction. Either firm 2 has
no atom at `u` (then firm 1's prices near `u` almost never sell), or both have atoms at `u` with
`D(u) > 0` (then a firm gains by undercutting `u` slightly). -/
theorem g9_top (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p) {c : ℝ}
    (hc : 0 < c) {μ1 μ2 : Measure ℝ} [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2]
    {V1 V2 u : ℝ} (hle1 : ∀ q p, 0 ≤ q → gPay D tie c μ2 q p ≤ V1)
    (hae1 : ∀ᵐ p ∂μ1, gPay D tie c μ2 (D p) p = V1)
    (hae2 : ∀ᵐ p ∂μ2, gPay D tie c μ1 (D p) p = V2) (hV1 : 0 < V1) (hV2 : 0 < V2)
    (hcu : c ≤ u) (hu1 : ∀ p, p < u → 0 < μ1.real (Set.Ici p)) (hu1' : μ1 (Set.Ioi u) = 0)
    (hu2 : μ2 (Set.Ioi u) = 0) : False := by
  have hu : 0 < u := by linarith
  have hIoi2 : μ2.real (Set.Ioi u) = 0 := (measureReal_eq_zero_iff).2 hu2
  rcases (measureReal_nonneg : 0 ≤ μ2.real {u}).lt_or_eq with hm | hm
  · -- both firms have an atom at `u`
    have hpay2 : gPay D tie c μ1 (D u) u = V2 := by
      obtain ⟨p, hp, hpv⟩ := g9_exists_of_ae hae2 (s := {u})
        (fun h => by rw [measureReal_def, h, ENNReal.toReal_zero] at hm; exact lt_irrefl _ hm)
      rw [Set.mem_singleton_iff.1 hp] at hpv
      exact hpv
    obtain ⟨-, hDu, hH⟩ := gPay_pos R hnn μ1 hc (hpay2 ▸ hV2)
    have hm1 : 0 < μ1.real {u} := by
      have := ks_real_Ici μ1 u
      rw [(measureReal_eq_zero_iff).2 hu1', add_zero] at this
      rw [← this]
      by_contra h0
      nlinarith [measureReal_nonneg (μ := μ1) (s := Set.Ici u)]
    have hpay1 : gPay D tie c μ2 (D u) u = V1 := by
      obtain ⟨p, hp, hpv⟩ := g9_exists_of_ae hae1 (s := {u})
        (fun h => by rw [measureReal_def, h, ENNReal.toReal_zero] at hm1; exact lt_irrefl _ hm1)
      rw [Set.mem_singleton_iff.1 hp] at hpv
      exact hpv
    set m := μ2.real {u} with hmdef
    set t := tie u (D u) (D u) with ht
    have hts := R.tie_sum u (D u) (D u) (hnn u) (hnn u)
    have hV : V1 = u * m * t - c * D u := by
      rw [← hpay1]
      unfold gPay
      rw [hIoi2]
      ring
    have hlim : Tendsto (fun x => (x * m - c) * D x) (𝓝[<] u) (𝓝 ((u * m - c) * D u)) :=
      ((((continuous_id.mul continuous_const).sub continuous_const).mul hcont).tendsto u).mono_left
        nhdsWithin_le_nhds
    have hgt : V1 < (u * m - c) * D u := by
      rw [hV]
      nlinarith [mul_pos (mul_pos hu hm) hDu]
    have hev : ∀ᶠ x in 𝓝[<] u, V1 < (x * m - c) * D x ∧ 0 < x :=
      (hlim.eventually (lt_mem_nhds hgt)).and
        (nhdsWithin_le_nhds (lt_mem_nhds hu))
    obtain ⟨x, ⟨hx1, hx0⟩, hxu⟩ := (hev.and self_mem_nhdsWithin).exists
    have hxu : x < u := hxu
    have hdev := hle1 (D x) x (hnn x)
    have hmx : m ≤ μ2.real (Set.Ioi x) :=
      measureReal_mono (Set.singleton_subset_iff.2 (Set.mem_Ioi.2 hxu))
    have t0 := R.tie_nonneg x (D x) (D x) (hnn x) (hnn x)
    unfold gPay at hdev
    rw [min_self] at hdev
    nlinarith [mul_le_mul_of_nonneg_left hmx (mul_nonneg hx0.le (hnn x)),
      mul_nonneg (mul_nonneg hx0.le (measureReal_nonneg (μ := μ2) (s := {x}))) t0]
  · -- firm 2 has no atom at `u`: firm 1's prices near `u` sell with small probability
    have hIci : μ2 (Set.Ici u) = 0 := by
      rw [← Set.Ioi_insert, Set.insert_eq]
      exact measure_union_null ((measureReal_eq_zero_iff).1 hm.symm) hu2
    have hT := tendsto_measure_iInter_atTop (μ := μ2)
      (s := fun n : ℕ => Set.Ici (u - 1 / ((n : ℝ) + 1)))
      (fun n => measurableSet_Ici.nullMeasurableSet)
      (fun n k hnk => Set.Ici_subset_Ici.2 (by
        have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
        linarith)) ⟨0, measure_ne_top _ _⟩
    rw [g9_Ici_iInter, hIci] at hT
    have hcu' : 0 < c / u := div_pos hc hu
    obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hcu'))).exists
    set p0 := u - 1 / ((n : ℝ) + 1) with hp0
    have hn' : μ2.real (Set.Ici p0) < c / u := ENNReal.toReal_lt_of_lt_ofReal hn
    have hp0u : p0 < u := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hnull : μ1 (Set.Ici p0) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae1)
      intro hxv
      have hx : p0 ≤ x := hx
      obtain ⟨hcx, -, hH⟩ := gPay_pos R hnn μ2 hc (hxv ▸ hV1)
      rcases le_or_gt x u with hxu | hxu
      · have h1 : μ2.real (Set.Ici x) ≤ μ2.real (Set.Ici p0) :=
          measureReal_mono (Set.Ici_subset_Ici.2 hx)
        have h2 : u * μ2.real (Set.Ici p0) < c := by
          rwa [lt_div_iff₀ hu, mul_comm] at hn'
        nlinarith [mul_le_mul hxu h1 measureReal_nonneg hu.le]
      · have h0 : μ2.real (Set.Ici x) = 0 := (measureReal_eq_zero_iff).2
          (measure_mono_null (Set.Ici_subset_Ioi.2 hxu) hu2)
        rw [h0, mul_zero] at hH
        linarith
    have := hu1 p0 hp0u
    rw [(measureReal_eq_zero_iff).2 hnull] at this
    exact lt_irrefl _ this

/-- **Exercise 5.9 (i)** (Tirole, pp. 233, 236). In the simultaneous quantity–price game with
constant marginal cost `c > 0`, continuous nonincreasing demand with `D(c) > 0` and a choke
price `D(p̄) = 0`, for any rationing rule in `GertnerRule`: in every mixed-strategy equilibrium
in which each firm produces `D(p)` at the price `p` it charges, both firms make zero profit. -/
theorem exercise_5_9_i (R : GertnerRule D res tie) (hcont : Continuous D) (hanti : Antitone D)
    (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c) (hDc : 0 < D c) (hpb : D pb = 0)
    {μ1 μ2 : Measure ℝ} {V1 V2 : ℝ} (E : IsGertnerMixedEqm D res tie c μ1 μ2 V1 V2) :
    V1 = 0 ∧ V2 = 0 := by
  obtain ⟨hP1, hP2, hle1', hae1', hle2', hae2'⟩ := E
  have hle1 : ∀ q p, 0 ≤ q → gPay D tie c μ2 q p ≤ V1 := fun q p hq => by
    rw [← gExpProfit_eq R hnn μ2 hq]; exact hle1' q p hq
  have hle2 : ∀ q p, 0 ≤ q → gPay D tie c μ1 q p ≤ V2 := fun q p hq => by
    rw [← gExpProfit_eq R hnn μ1 hq]; exact hle2' q p hq
  have hae1 : ∀ᵐ p ∂μ1, gPay D tie c μ2 (D p) p = V1 := by
    filter_upwards [hae1'] with p hp
    rw [← gExpProfit_eq R hnn μ2 (hnn p)]; exact hp
  have hae2 : ∀ᵐ p ∂μ2, gPay D tie c μ1 (D p) p = V2 := by
    filter_upwards [hae2'] with p hp
    rw [← gExpProfit_eq R hnn μ1 (hnn p)]; exact hp
  have h01 : 0 ≤ V1 := by have := hle1 0 0 le_rfl; rwa [gPay_zero R hnn] at this
  have h02 : 0 ≤ V2 := by have := hle2 0 0 le_rfl; rwa [gPay_zero R hnn] at this
  have both : 0 < V1 → 0 < V2 → False := by
    intro hV1 hV2
    obtain ⟨u1, hc1, hu1, hu1'⟩ := g9_top_facts R hanti hnn hc hpb hae1 hV1
    obtain ⟨u2, hc2, hu2, hu2'⟩ := g9_top_facts R hanti hnn hc hpb hae2 hV2
    rcases le_total u2 u1 with h | h
    · exact g9_top R hcont hnn hc hle1 hae1 hae2 hV1 hV2 hc1 hu1 hu1'
        (measure_mono_null (Set.Ioi_subset_Ioi h) hu2')
    · exact g9_top R hcont hnn hc hle2 hae2 hae1 hV2 hV1 hc2 hu2 hu2'
        (measure_mono_null (Set.Ioi_subset_Ioi h) hu1')
  rcases h01.lt_or_eq with hV1 | hV1
  · exact absurd (both hV1 (g9_bottom R hcont hanti hnn hc hDc hle2 hae1 hV1)) id
  · rcases h02.lt_or_eq with hV2 | hV2
    · exact absurd (both (g9_bottom R hcont hanti hnn hc hDc hle1 hae2 hV2) hV2) id
    · exact ⟨hV1.symm, hV2.symm⟩

/-- **Exercise 5.9 (ii)** (Tirole, pp. 233, 236). Suppose the rival draws its price from `μ`
with no atom at `p` (a continuous distribution `F`, `1 − F(p) = Pr{p' > p}`) and produces to
meet demand at its price. Then charging `p` and producing `q` earns `{[1 − F(p)]p − c}q` for
`0 ≤ q ≤ D(p)` and `[1 − F(p)]pD(p) − cq` for `q > D(p)`, whatever the rationing rule; hence
the optimal quantity at price `p` is `D(p)` (or zero). -/
theorem exercise_5_9_ii (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c p : ℝ} (hc : 0 ≤ c) (hat : μ {p} = 0) :
    (∀ q, 0 ≤ q → q ≤ D p →
      gExpProfit D res tie c μ D q p = (μ.real (Set.Ioi p) * p - c) * q) ∧
    (∀ q, D p < q → gExpProfit D res tie c μ D q p = μ.real (Set.Ioi p) * p * D p - c * q) ∧
    ∀ q, 0 ≤ q → gExpProfit D res tie c μ D q p ≤
      max (gExpProfit D res tie c μ D 0 p) (gExpProfit D res tie c μ D (D p) p) := by
  have h0 : μ.real {p} = 0 := (measureReal_eq_zero_iff).2 hat
  have e : ∀ q, 0 ≤ q → gExpProfit D res tie c μ D q p =
      μ.real (Set.Ioi p) * p * min q (D p) - c * q := by
    intro q hq
    rw [gExpProfit_eq R hnn μ hq]
    unfold gPay
    rw [h0]
    ring
  have hlow : ∀ q, 0 ≤ q → q ≤ D p →
      gExpProfit D res tie c μ D q p = (μ.real (Set.Ioi p) * p - c) * q := by
    intro q hq hqD
    rw [e q hq, min_eq_left hqD]
    ring
  have hhigh : ∀ q, D p < q →
      gExpProfit D res tie c μ D q p = μ.real (Set.Ioi p) * p * D p - c * q := by
    intro q hq
    rw [e q ((hnn p).trans hq.le), min_eq_right hq.le]
  refine ⟨hlow, hhigh, fun q hq => ?_⟩
  rw [hlow 0 le_rfl (hnn p), hlow (D p) (hnn p) le_rfl, mul_zero]
  rcases le_or_gt q (D p) with hqD | hqD
  · rw [hlow q hq hqD]
    rcases le_total 0 (μ.real (Set.Ioi p) * p - c) with hk | hk
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hqD hk)
    · exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg hk hq)
  · rw [hhigh q hqD]
    refine le_max_of_le_right ?_
    nlinarith [mul_le_mul_of_nonneg_left hqD.le hc]

/-- The equilibrium price distribution of Exercise 5.9 (iii): `F(p) = 1 − c/p` for
`c ≤ p < p̄`, `0` below `c`, and `F(p̄) = 1` (written `1 − c/max{p, c}` below `p̄`). -/
noncomputable def gtCdf (c pb p : ℝ) : ℝ := if p < pb then 1 - c / max p c else 1

theorem gtCdf_of_lt {c pb p : ℝ} (h : p < pb) : gtCdf c pb p = 1 - c / max p c := by
  simp only [gtCdf, h, ↓reduceIte]

theorem gtCdf_of_ge {c pb p : ℝ} (h : pb ≤ p) : gtCdf c pb p = 1 := by
  simp only [gtCdf, not_lt.2 h, ↓reduceIte]

/-- Tirole's formula: `F(p) = 1 − c/p` on `[c, p̄)`, `F = 0` below `c`, `F(p̄) = 1`. -/
theorem gtCdf_formula {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    (∀ p, c ≤ p → p < pb → gtCdf c pb p = 1 - c / p) ∧ (∀ p, p < c → gtCdf c pb p = 0) ∧
      gtCdf c pb pb = 1 := by
  refine ⟨fun p h1 h2 => by rw [gtCdf_of_lt h2, max_eq_left h1], fun p h => ?_,
    gtCdf_of_ge le_rfl⟩
  rw [gtCdf_of_lt (by linarith), max_eq_right h.le, div_self hc.ne']
  ring

theorem gt_cont_below {c : ℝ} (hc : 0 < c) : Continuous fun p : ℝ => 1 - c / max p c :=
  continuous_const.sub (continuous_const.div (continuous_id.max continuous_const)
    fun p => (lt_of_lt_of_le hc (le_max_right p c)).ne')

theorem gtCdf_le_one {c pb : ℝ} (hc : 0 < c) (p : ℝ) : gtCdf c pb p ≤ 1 := by
  unfold gtCdf
  split_ifs
  · have : 0 ≤ c / max p c := div_nonneg hc.le (hc.le.trans (le_max_right p c))
    linarith
  · exact le_rfl

theorem gtCdf_mono {c pb : ℝ} (hc : 0 < c) : Monotone (gtCdf c pb) := by
  intro x y hxy
  rcases lt_or_ge y pb with hy | hy
  · rw [gtCdf_of_lt (lt_of_le_of_lt hxy hy), gtCdf_of_lt hy]
    have hm : max x c ≤ max y c := max_le_max hxy le_rfl
    have : c / max y c ≤ c / max x c :=
      div_le_div_of_nonneg_left hc.le (lt_of_lt_of_le hc (le_max_right x c)) hm
    linarith
  · rw [gtCdf_of_ge hy]
    exact gtCdf_le_one hc x

theorem gtCdf_contAt {c pb p : ℝ} (hc : 0 < c) (hp : p ≠ pb) : ContinuousAt (gtCdf c pb) p := by
  rcases lt_or_gt_of_ne hp with h | h
  · refine ((gt_cont_below hc).continuousAt (x := p)).congr ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [gtCdf_of_lt hx]
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    rw [gtCdf_of_ge (le_of_lt hx)]

theorem gtCdf_rc {c pb : ℝ} (hc : 0 < c) (x : ℝ) :
    ContinuousWithinAt (gtCdf c pb) (Set.Ici x) x := by
  by_cases hx : x = pb
  · subst hx
    exact (continuousWithinAt_const (b := (1 : ℝ))).congr
      (fun y hy => gtCdf_of_ge hy) (gtCdf_of_ge le_rfl)
  · exact (gtCdf_contAt hc hx).continuousWithinAt

/-- `F` as a Stieltjes function. -/
noncomputable def gtF {c pb : ℝ} (hc : 0 < c) : StieltjesFunction ℝ :=
  ⟨gtCdf c pb, gtCdf_mono hc, gtCdf_rc hc⟩

theorem gtF_bot {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    Tendsto (gtF (pb := pb) hc) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot c] with p hp
  exact ((gtCdf_formula hc hcp).2.1 p hp).symm

theorem gtF_top {c pb : ℝ} (hc : 0 < c) : Tendsto (gtF (pb := pb) hc) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop pb] with p hp
  exact (gtCdf_of_ge hp).symm

/-- The equilibrium mixed strategy of Exercise 5.9 (iii): the price distribution with cdf `F`. -/
noncomputable def gtMeasure {c pb : ℝ} (hc : 0 < c) : Measure ℝ := (gtF (pb := pb) hc).measure

theorem gt_prob {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    IsProbabilityMeasure (gtMeasure (pb := pb) hc) :=
  (gtF hc).isProbabilityMeasure (gtF_bot hc hcp) (gtF_top hc)

theorem gt_Ioi {c pb : ℝ} (hc : 0 < c) (p : ℝ) :
    (gtMeasure (pb := pb) hc).real (Set.Ioi p) = 1 - gtCdf c pb p := by
  have e : (gtMeasure (pb := pb) hc) (Set.Ioi p) = ENNReal.ofReal (1 - gtCdf c pb p) :=
    (gtF hc).measure_Ioi (gtF_top hc) p
  rw [measureReal_def, e, ENNReal.toReal_ofReal (by linarith [gtCdf_le_one (pb := pb) hc p])]

theorem gt_single_ne {c pb p : ℝ} (hc : 0 < c) (hp : p ≠ pb) :
    (gtMeasure (pb := pb) hc) {p} = 0 := by
  have hl : Function.leftLim (gtF (pb := pb) hc) p = gtF (pb := pb) hc p :=
    leftLim_eq_of_tendsto ((gtCdf_contAt hc hp).tendsto.mono_left nhdsWithin_le_nhds)
  change (gtF hc).measure {p} = 0
  rw [(gtF hc).measure_singleton p, hl, sub_self, ENNReal.ofReal_zero]

/-- The atom `c/p̄` at `p̄`. -/
theorem gt_single_pb {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    (gtMeasure (pb := pb) hc).real {pb} = c / pb := by
  have hlim : Tendsto (gtF (pb := pb) hc) (𝓝[<] pb) (𝓝 (1 - c / pb)) := by
    have h1 := ((gt_cont_below hc).tendsto pb).mono_left (nhdsWithin_le_nhds (s := Set.Iio pb))
    rw [max_eq_left hcp.le] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (gtCdf_of_lt hx).symm
  have hl : Function.leftLim (gtF (pb := pb) hc) pb = 1 - c / pb := leftLim_eq_of_tendsto hlim
  have hv : gtF (pb := pb) hc pb = 1 := gtCdf_of_ge le_rfl
  have hpos : 0 ≤ c / pb := div_nonneg hc.le (by linarith)
  rw [measureReal_def]
  change ((gtF hc).measure {pb}).toReal = _
  rw [(gtF hc).measure_singleton pb, hl, hv, sub_sub_cancel, ENNReal.toReal_ofReal hpos]

/-- The payoff of any `(q, p)` against `F` (the rival producing `D` at its price), for any
rule in `GertnerRule`: `p(1 − F(p))min{q, D(p)} − cq` away from `p̄`, and `−cq` at `p̄`. -/
theorem gt_pay {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) (R : GertnerRule D res tie)
    (hnn : ∀ p, 0 ≤ D p) (hpb : D pb = 0) {q p : ℝ} (hq : 0 ≤ q) :
    gPay D tie c (gtMeasure (pb := pb) hc) q p =
      p * ((1 - gtCdf c pb p) * min q (D p)) - c * q := by
  have hP := gt_prob hc hcp
  unfold gPay
  rw [gt_Ioi]
  by_cases hp : p = pb
  · subst hp
    have t0 := R.tie_nonneg p q (D p) hq (hnn p)
    have t1 := R.tie_nonneg p (D p) q (hnn p) hq
    have ts := R.tie_sum p q (D p) hq (hnn p)
    rw [hpb] at t0 t1 ts
    rw [hpb, show tie p q 0 = 0 by linarith]
    ring
  · rw [(measureReal_eq_zero_iff).2 (gt_single_ne hc hp)]
    ring

/-- Under `F`, no `(q, p)` earns a positive expected profit, and every price in `[c, p̄]`
with output `D(p)` earns exactly zero. -/
theorem gt_pay_le {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) (R : GertnerRule D res tie)
    (hnn : ∀ p, 0 ≤ D p) (hpb : D pb = 0) {q p : ℝ} (hq : 0 ≤ q) :
    gPay D tie c (gtMeasure (pb := pb) hc) q p ≤ 0 := by
  rw [gt_pay hc hcp R hnn hpb hq]
  have hm0 : 0 ≤ min q (D p) := le_min hq (hnn p)
  have hmq : min q (D p) ≤ q := min_le_left _ _
  rcases lt_or_ge p pb with hp | hp
  · rw [gtCdf_of_lt hp]
    rcases lt_or_ge p c with hpc | hpc
    · rw [max_eq_right hpc.le, div_self hc.ne', sub_self, sub_zero, one_mul]
      rcases le_or_gt 0 p with h0 | h0
      · nlinarith [mul_le_mul_of_nonneg_left hmq h0]
      · nlinarith [mul_nonneg (neg_nonneg.2 h0.le) hm0]
    · rw [max_eq_left hpc, sub_sub_cancel]
      have hp0 : p ≠ 0 := by linarith
      rw [show p * (c / p * min q (D p)) = c * min q (D p) by field_simp]
      nlinarith [mul_le_mul_of_nonneg_left hmq hc.le]
  · rw [gtCdf_of_ge hp, sub_self, zero_mul, mul_zero, zero_sub]
    nlinarith

theorem gt_pay_supp {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) (R : GertnerRule D res tie)
    (hnn : ∀ p, 0 ≤ D p) (hpb : D pb = 0) {p : ℝ} (h1 : c ≤ p) (h2 : p ≤ pb) :
    gPay D tie c (gtMeasure (pb := pb) hc) (D p) p = 0 := by
  rcases h2.lt_or_eq with h2 | rfl
  · rw [gt_pay hc hcp R hnn hpb (hnn p), gtCdf_of_lt h2, max_eq_left h1, sub_sub_cancel,
      min_self]
    have hp0 : p ≠ 0 := by linarith
    field_simp
    ring
  · rw [hpb]
    exact gPay_zero R hnn _

/-- Under `F` the price lies in `[c, p̄]` almost surely. -/
theorem gt_ae_supp {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    ∀ᵐ p ∂(gtMeasure (pb := pb) hc), c ≤ p ∧ p ≤ pb := by
  have hP := gt_prob hc hcp
  have hs := ks_real_sum (gtMeasure (pb := pb) hc) c
  rw [gt_Ioi, (gtCdf_formula hc hcp).1 c le_rfl hcp, div_self hc.ne',
    (measureReal_eq_zero_iff).2 (gt_single_ne hc hcp.ne)] at hs
  have hlow : (gtMeasure (pb := pb) hc) (Set.Iio c) = 0 :=
    (measureReal_eq_zero_iff).1 (by linarith)
  have hhigh : (gtMeasure (pb := pb) hc) (Set.Ioi pb) = 0 := by
    have := gt_Ioi (pb := pb) hc pb
    rw [gtCdf_of_ge le_rfl, sub_self] at this
    exact (measureReal_eq_zero_iff).1 this
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_union_null hlow hhigh)
  have hp' : ¬(c ≤ p ∧ p ≤ pb) := hp
  rcases not_and_or.1 hp' with h | h
  · exact Or.inl (not_le.1 h)
  · exact Or.inr (not_le.1 h)

/-- **Exercise 5.9 (iii)** (Tirole, pp. 233, 236). With `0 < c < p̄` and `D(p̄) = 0`, both firms
drawing their prices from `F(p) = 1 − c/p` on `[c, p̄)`, `F(p̄) = 1` (`gtMeasure`), and producing
`D(p)` at price `p`, is a symmetric mixed-strategy equilibrium with zero profits, for any
rationing rule in `GertnerRule`: `{[1 − F(p)]p − c}D(p) = 0` on `[c, p̄)`, no `(q, p)` earns more
than zero, and each firm plays an atom `c/p̄ > 0` at `p̄`. -/
theorem exercise_5_9_iii (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ}
    (hc : 0 < c) (hcp : c < pb) (hpb : D pb = 0) :
    IsGertnerMixedEqm D res tie c (gtMeasure (pb := pb) hc) (gtMeasure (pb := pb) hc) 0 0 ∧
      (∀ p, c ≤ p → p < pb → ((1 - gtCdf c pb p) * p - c) * D p = 0) ∧
      (gtMeasure (pb := pb) hc).real {pb} = c / pb ∧ 0 < c / pb := by
  have hP := gt_prob hc hcp
  have hle : ∀ q p, 0 ≤ q → gExpProfit D res tie c (gtMeasure (pb := pb) hc) D q p ≤ 0 :=
    fun q p hq => by rw [gExpProfit_eq R hnn _ hq]; exact gt_pay_le hc hcp R hnn hpb hq
  have hae : ∀ᵐ p ∂(gtMeasure (pb := pb) hc),
      gExpProfit D res tie c (gtMeasure (pb := pb) hc) D (D p) p = 0 := by
    filter_upwards [gt_ae_supp hc hcp] with p hp
    rw [gExpProfit_eq R hnn _ (hnn p)]
    exact gt_pay_supp hc hcp R hnn hpb hp.1 hp.2
  refine ⟨⟨hP, hP, hle, hae, hle, hae⟩, fun p h1 h2 => ?_, gt_single_pb hc hcp,
    div_pos hc (by linarith)⟩
  rw [(gtCdf_formula hc hcp).1 p h1 h2, sub_sub_cancel]
  have hp0 : p ≠ 0 := by linarith
  field_simp
  ring

/-- **Exercise 5.9 (iii)**, "do these results depend on the rationing rule?" (Tirole, p. 233):
no. Against `F` (the rival producing to meet demand at its price), the expected profit of every
`(q, p)` is the same for any two rules in `GertnerRule`: a firm that is undercut sells nothing,
because the rival serves everyone willing to pay its price, and the only common price with
positive probability is `p̄`, where demand is zero. -/
theorem exercise_5_9_iii_rationing {res' tie' : ℝ → ℝ → ℝ → ℝ} (R : GertnerRule D res tie)
    (R' : GertnerRule D res' tie') (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c)
    (hcp : c < pb) (hpb : D pb = 0) {q p : ℝ} (hq : 0 ≤ q) :
    gExpProfit D res tie c (gtMeasure (pb := pb) hc) D q p =
      gExpProfit D res' tie' c (gtMeasure (pb := pb) hc) D q p := by
  have hP := gt_prob hc hcp
  rw [gExpProfit_eq R hnn _ hq, gExpProfit_eq R' hnn _ hq, gt_pay hc hcp R hnn hpb hq,
    gt_pay hc hcp R' hnn hpb hq]

/-- **Claim** (Tirole, §5.7.2.4, p. 233), "the expected price exceeds the competitive price
`c`", for the equilibrium of Exercise 5.9 (iii): `∫ p dF(p) > c`. (Gertner's uniqueness of the
mixed equilibrium is cited, not formalised.) -/
theorem claim_5_7_am {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    c < ∫ p, p ∂(gtMeasure (pb := pb) hc) := by
  have hP := gt_prob hc hcp
  have hsupp := gt_ae_supp hc hcp
  have hint : Integrable (fun p : ℝ => p) (gtMeasure (pb := pb) hc) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable pb ?_
    filter_upwards [hsupp] with p hp
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hp.1, hp.2]
  have hpos : 0 < ∫ p, (p - c) ∂(gtMeasure (pb := pb) hc) := by
    have hint2 : Integrable (fun p : ℝ => p - c) (gtMeasure (pb := pb) hc) :=
      hint.sub (integrable_const c)
    rw [integral_pos_iff_support_of_nonneg_ae _ hint2]
    · have hsub : ({pb} : Set ℝ) ⊆ Function.support fun p => p - c := by
        intro x hx
        rw [Set.mem_singleton_iff.1 hx, Function.mem_support]
        exact sub_ne_zero.2 hcp.ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      have h1 := gt_single_pb hc hcp
      rw [measureReal_def] at h1
      have h2 : 0 < c / pb := div_pos hc (by linarith)
      rw [← h1] at h2
      exact ENNReal.toReal_pos_iff.1 h2 |>.1
    · filter_upwards [hsupp] with p hp
      exact sub_nonneg.2 hp.1
  rw [integral_sub hint (integrable_const c), integral_const, probReal_univ, one_smul] at hpos
  linarith

/-- **Claim** (Tirole, §5.7.2.4, p. 233): when both firms produce to meet demand at their own
prices `c < p₁ < p₂` (with `D(p₂) > 0`), the firm with the lower price supplies the whole market
and makes a positive profit, and the firm with the higher price makes a negative profit (it
produces and does not sell). -/
theorem claim_5_7_an (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c p1 p2 : ℝ}
    (hc : 0 < c) (hc1 : c < p1) (h12 : p1 < p2) (hD1 : 0 < D p1) (hD2 : 0 < D p2) :
    0 < gProfit D res tie c (D p1) p1 (D p2) p2 ∧
      gProfit D res tie c (D p2) p2 (D p1) p1 = -(c * D p2) ∧
      gProfit D res tie c (D p2) p2 (D p1) p1 < 0 := by
  have h1 := R.resid_le p1 (D p1) p2 h12 (hnn p1) le_rfl
  have h2 := R.resid_ge p1 (D p1) p2 h12 (hnn p1) le_rfl
  rw [sub_self, max_self] at h1
  have h0 : res p1 (D p1) p2 = 0 := le_antisymm h1 ((le_max_right _ _).trans h2)
  have e : gProfit D res tie c (D p2) p2 (D p1) p1 = -(c * D p2) := by
    unfold gProfit
    rw [gSales_gt h12, min_self, h0, min_eq_right (hnn p2)]
    ring
  refine ⟨?_, e, ?_⟩
  · rw [gProfit_undercut h12]
    exact mul_pos (sub_pos.2 hc1) hD1
  · rw [e]
    nlinarith [mul_pos hc hD2]

end TIO.ShortRunPriceCompetition
