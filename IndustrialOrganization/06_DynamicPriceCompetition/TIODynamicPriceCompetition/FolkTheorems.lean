/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.Supergame
import MWGMarketPower.CournotFolk

/-!
# Folk theorems (Tirole, §6.7.3, pp. 268-270)

The constituent game is MWG's stage game `g : I → ((i : I) → A i) → ℝ` with bounded payoffs
(Tirole: finite pure-strategy sets); the repeated game, its discounted payoff
`Vⁱ = ∑ δᵗΠⁱ(a(t))` (`osValue`), the average payoff `vⁱ = (1 − δ)Vⁱ`, perfect equilibrium
(`IsRepeatedSPNE`), the reservation utility `Πⁱ* = min max Πⁱ` (`minimaxValue`), and Nash
threats (`nashReversion`) are MWG's (Ch 12, Appendix A).

§6.7.3.1:
* `claim_6_7_m`: no player gets less than `Πⁱ*` in the constituent game (by best-responding)
  or on average in any perfect equilibrium of the repeated game (MWG's `minimax_le_spne_value`);
* `claim_6_7_n`: reservation profits are `0` in the Bertrand game (`sg_minimax`) and in a
  Cournot game (`p(Q) = max(4 − Q, 0)`, `c = 1`, quantities in `[0, 3]`: rivals flood the
  market);
* `claim_6_7_o`: in the Bertrand duopoly every pair of NONNEGATIVE profits with sum at most
  `Πᵐ` is the payoff of a pair of independent mixed strategies (each firm randomises between
  `pᵐ` and a price above the choke price);
* `claim_6_7_p` (Friedman 1971, pure `a`, as in the book's proof), `footnote_6_50`,
  `claim_6_7_p_loss` (the loss `(vⁱ − Πⁱᴺ)(δ + δ² + ⋯)` exceeds any bound for `δ` near 1);
* `claim_6_7_q`, `figure_6_5`: Bertrand: Nash = reservation = `0`, all individually rational
  feasible payoffs are equilibrium payoffs for `δ` near `1`; Cournot: the Nash payoff `1`
  exceeds the reservation value `0`, and every payoff pair above `(1, 1)` with sum at most
  `Πᵐ = 9/4` is an equilibrium payoff enforced by Nash punishments for `δ` near `1`; all pure
  Cournot payoffs have sum at most `9/4`.

§6.7.3.2: `figure_6_6`, `claim_6_7_s`: the coordination game has the two pure Nash equilibria
`(U, L)`, `(D, R)`; repeated three times without discounting, playing `(D, L)` first and then
`(U, L)` twice after compliance, `(D, R)` twice after a deviation, is subgame perfect (MWG's
`IsFiniteRepeatedSPNE`), since `5 + 1 + 1 < 0 + 5 + 5`.

§6.7.3.3: `claim_6_7_v` (the arithmetic of the sketch with the remaining horizon),
`claim_6_7_v_game` (the `n`-player game: crazy rivals play `ftCrazy`, Nash reversion to `aᴺ`;
against all-crazy rivals a deviation with `R + 1` periods left loses at least
`(vⁱ − Πⁱᴺ)R − G`, so with a bounded gain in the other event it is not optimal for `R ≥ T₀`;
an example is `claim_6_7_v_game_instance`) and `claim_6_7_v_average`; the two-player instance with
sequential rationality is `claim_6_5_e` (`Reputation.lean`).

Departures (docs/corrections.md): strategies and the reservation utility are pure (Tirole uses
mixed strategies); `claim_6_7_o` needs nonnegative profits; `claim_6_7_p` is for pure `a` (as
in the book's proof) and reads `δ ≥ δ₀` with `δ < 1`; the Cournot region of Figure 6.5 is
sustained by Nash punishments of finite length (MWG's `proposition_12_AA_5`), feasibility via
public randomisation over pure profiles; the loss in §6.7.3.3 is over the remaining periods,
not `T`.
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower MWG.DynamicGames Function Filter Topology

/-! ### §6.7.3.1 Infinitely repeated games of complete information -/

/-- Individual rationality (Tirole, p. 268): `Πⁱ > Πⁱ*` for every player. -/
def IsFtIndivRational {I : Type*} [DecidableEq I] {A : I → Type*}
    (g : I → ((i : I) → A i) → ℝ) (v : I → ℝ) : Prop :=
  ∀ i, minimaxValue g i < v i

/-- Feasibility by a (pure) action profile (Tirole, p. 268): `Πⁱ = Πⁱ(a)` for every player. -/
def IsFtFeasible {I : Type*} {A : I → Type*} (g : I → ((i : I) → A i) → ℝ) (v : I → ℝ) :
    Prop :=
  ∃ a : (i : I) → A i, ∀ i, v i = g i a

/-- **Claim** (Tirole, §6.7.3.1, p. 268). Player `i` cannot get less than his reservation
utility `Πⁱ* = min_{a₋ᵢ} max_{aᵢ} Πⁱ`: anticipating any `a₋ᵢ`, his best reply yields at least
`Πⁱ*`; and in every perfect equilibrium of the repeated game his average payoff (from any
history) is at least `Πⁱ*` (MWG's `minimax_le_spne_value`). -/
theorem claim_6_7_m {I : Type*} [DecidableEq I] {A : I → Type*}
    {g : I → ((i : I) → A i) → ℝ} {M : ℝ} (hg : ∀ i x, |g i x| ≤ M) (i : I) :
    (∀ x : (i : I) → A i, minimaxValue g i ≤ bestReplyValue g i x) ∧
    ∀ δ, 0 ≤ δ → δ < 1 → ∀ σ : OSProfile A, IsRepeatedSPNE g δ σ → ∀ h : OSHist A,
      minimaxValue g i ≤ (1 - δ) * osValue (stageU g) δ σ h i :=
  ⟨fun x => ciInf_le ⟨-M, fun _ ⟨y, hy⟩ => hy ▸ bestReplyValue_ge hg i y⟩ x,
    fun _ hδ0 hδ1 _ hσ h => minimax_le_spne_value hδ0 hδ1 hg hσ i h⟩

/-- The Cournot constituent game used for §6.7.3: inverse demand `p(Q) = max(4 − Q, 0)`, unit
cost `1`, quantities in `[0, 3]` (MWG's `cfG`, `pLin4`). -/
noncomputable abbrev ftCournot : Fin 2 → (Fin 2 → Set.Icc (0 : ℝ) 3) → ℝ := cfG pLin4 1 3

theorem ftCournot_bound (i : Fin 2) (q : Fin 2 → Set.Icc (0 : ℝ) 3) : |ftCournot i q| ≤ 9 := by
  have h0 := (q 0).2
  have h1 := (q 1).2
  have hi := (q i).2
  simp only [Set.mem_Icc] at h0 h1 hi
  have hp0 : 0 ≤ pLin4 ((q 0 : ℝ) + q 1) := le_max_right _ _
  have hp4 : pLin4 ((q 0 : ℝ) + q 1) ≤ 4 := max_le (by linarith) (by norm_num)
  unfold ftCournot cfG
  rw [abs_le]
  constructor <;> nlinarith

/-- Flooding: a rival producing `3` drives the price to at most the unit cost. -/
theorem ftCournot_flood (i : Fin 2) (a : Set.Icc (0 : ℝ) 3) :
    ftCournot i (update (fun _ => (⟨3, by norm_num⟩ : Set.Icc (0 : ℝ) 3)) i a) ≤ 0 := by
  unfold ftCournot cfG
  rw [cfG_update_sum, cfG_update_own]
  have ha := a.2
  simp only [Set.mem_Icc] at ha
  have : pLin4 ((a : ℝ) + 3) ≤ 1 := max_le (by linarith) (by norm_num)
  nlinarith

/-- The reservation profit in the Cournot game `ftCournot` is `0`. -/
theorem ftCournot_minimax (i : Fin 2) : minimaxValue ftCournot i = 0 := by
  have hbdd : BddBelow (Set.range fun q : Fin 2 → Set.Icc (0 : ℝ) 3 =>
      bestReplyValue ftCournot i q) :=
    ⟨-9, fun _ ⟨q, hq⟩ => hq ▸ bestReplyValue_ge ftCournot_bound i q⟩
  have hne : Nonempty (Set.Icc (0 : ℝ) 3) := ⟨⟨0, by norm_num⟩⟩
  apply le_antisymm
  · exact (ciInf_le hbdd (fun _ => ⟨3, by norm_num⟩)).trans
      (ciSup_le fun a => ftCournot_flood i a)
  · refine le_ciInf fun q => ?_
    have := le_bestReplyValue ftCournot_bound i q ⟨0, by norm_num⟩
    refine le_trans (le_of_eq ?_) this
    simp [ftCournot, cfG]

/-- **Claim** (Tirole, §6.7.3.1, p. 268). Reservation profits are zero: in the Bertrand price
game (rivals pricing at marginal cost; `sg_minimax`) and in the Cournot quantity game (rivals
flooding the market). Firms cannot be forced to make negative profits. -/
theorem claim_6_7_n {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hpbar : 0 ≤ pbar) (i : Fin 2) :
    minimaxValue (bertrandStage (ι := Fin 2) x c) i = 0 ∧ minimaxValue ftCournot i = 0 :=
  ⟨sg_minimax hx c hpbar i, ftCournot_minimax i⟩

/-- The expected profit of firm `i` when the two firms randomise independently, firm `j`
charging `pᵐ` with probability `y j` and `p'` otherwise. -/
noncomputable def ftMixPay (x : ℝ → ℝ) (c pm p' : SgPrice) (y : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  y 0 * y 1 * bertrandStage x c i ![pm, pm] + y 0 * (1 - y 1) * bertrandStage x c i ![pm, p'] +
    (1 - y 0) * y 1 * bertrandStage x c i ![p', pm] +
    (1 - y 0) * (1 - y 1) * bertrandStage x c i ![p', p']

/-- Solving the two bilinear equations of `claim_6_7_o`. -/
theorem ft_mix_solve {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w ≤ 1) :
    ∃ y₀ y₁ : ℝ, 0 ≤ y₀ ∧ y₀ ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ 1 ∧ y₀ * (1 - y₁ / 2) = u ∧
      y₁ * (1 - y₀ / 2) = w := by
  set d := u - w with hd
  set D := 4 * (1 - u - w) + d ^ 2 with hD
  have hD0 : 0 ≤ D := by nlinarith
  set r := Real.sqrt D with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg D
  have hr2 : r ^ 2 = D := Real.sq_sqrt hD0
  refine ⟨(2 + d - r) / 2, (2 - d - r) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- **Claim** (Tirole, §6.7.3.1, p. 268), precise version. In the Bertrand duopoly with
`Πᵐ = Π(pᵐ) > 0`, every pair of profits `(Π¹, Π²)` with `Π¹, Π² ≥ 0` and `Π¹ + Π² ≤ Πᵐ` is
feasible with independent mixed strategies: firm `j` charges `pᵐ` with probability `y_j` and a
price `p'` above the choke price (and above `pᵐ`) otherwise; firm 1 then earns
`Πᵐ y₁(1 − y₂/2)` and firm 2 `Πᵐ y₂(1 − y₁/2)`. (Nonnegativity is needed: profits are never
negative, `claim_6_3_f`.) -/
theorem claim_6_7_o {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpos : 0 < saIndustryProfit x c pm) {v : Fin 2 → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hsum : v 0 + v 1 ≤ saIndustryProfit x c pm) :
    ∃ (p' : SgPrice) (y : Fin 2 → ℝ), (pm : ℝ) < p' ∧ pbar ≤ p' ∧ (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
      ∀ i, ftMixPay x c pm p' y i = v i := by
  set S := saIndustryProfit x c pm with hS
  have hpm0 : (0 : ℝ) ≤ pm := pm.2
  set p' : SgPrice := ⟨max ((pm : ℝ) + 1) pbar, le_trans
    (show (0 : ℝ) ≤ pm + 1 by linarith) (le_max_left _ _)⟩ with hp'
  have hlt : (pm : ℝ) < p' := by
    change (pm : ℝ) < max ((pm : ℝ) + 1) pbar
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hge : pbar ≤ (p' : ℝ) := le_max_right _ _
  obtain ⟨hA0, hA1, hB0, hB1⟩ := sg_stage_lead x c pm p' hlt
  have hcc : ∀ i (q : SgPrice), bertrandStage x c i ![q, q] = saIndustryProfit x c q / 2 := by
    intro i q
    rw [← sg_stage_const x c q i]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hzero : saIndustryProfit x c p' = 0 := by
    simp [saIndustryProfit, hx.zero _ hge]
  obtain ⟨y₀, y₁, h0, h1, h2, h3, e0, e1⟩ := ft_mix_solve (div_nonneg (hv 0) hpos.le)
    (div_nonneg (hv 1) hpos.le) (by rw [← add_div, div_le_one hpos]; exact hsum)
  refine ⟨p', ![y₀, y₁], hlt, hge, fun j => ?_, fun i => ?_⟩
  · fin_cases j
    · exact ⟨h0, h1⟩
    · exact ⟨h2, h3⟩
  fin_cases i
  · simp only [ftMixPay, hcc, hA0, hB0, hzero, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have : v 0 = S * (v 0 / S) := by field_simp
    rw [this, ← e0]
    ring
  · simp only [ftMixPay, hcc, hA1, hB1, hzero, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have : v 1 = S * (v 1 / S) := by field_simp
    rw [this, ← e1]
    ring

/-- **Footnote 50** (Tirole, p. 268). `aᴺ` is a Nash equilibrium of the constituent game:
`Πⁱ(aᵢᴺ, a₋ᵢᴺ) ≥ Πⁱ(aᵢ, a₋ᵢᴺ)` for all `i` and `aᵢ ∈ Aᵢ` (MWG's `IsStageNash`). -/
theorem footnote_6_50 {I : Type*} [DecidableEq I] {A : I → Type*}
    (g : I → ((i : I) → A i) → ℝ) (aN : (i : I) → A i) :
    IsStageNash g aN ↔ ∀ i (a : A i), g i (update aN i a) ≤ g i aN :=
  Iff.rfl

/-- **Claim: Friedman's folk theorem** (Tirole, §6.7.3.1, pp. 268-269; Friedman 1971). Let `aᴺ`
be a Nash equilibrium of the constituent game (finitely many players, bounded payoffs) and `a` a
pure profile with `vⁱ = Πⁱ(a) > Πⁱᴺ = Πⁱ(aᴺ)` for all `i`. There is `δ₀ < 1` such that for
every `δ ∈ [δ₀, 1)` the Nash-threat strategies (play `aᵢ` as long as everyone has, `aᵢᴺ`
forever after a deviation) are a perfect equilibrium with average payoffs
`(1 − δ)Vⁱ = vⁱ` (MWG's `proposition_12_AA_3`). -/
theorem claim_6_7_p {I : Type*} [Finite I] [Nonempty I] [DecidableEq I] {A : I → Type*}
    {g : I → ((i : I) → A i) → ℝ} {M : ℝ} (hg : ∀ i x, |g i x| ≤ M) {aN a : (i : I) → A i}
    (haN : IsStageNash g aN) (hgt : ∀ i, g i aN < g i a) :
    ∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → δ < 1 →
      IsRepeatedSPNE g δ (nashReversion (fun _ => a) aN) ∧
      ∀ i, (1 - δ) * osValue (stageU g) δ (nashReversion (fun _ => a) aN) [] i = g i a := by
  obtain ⟨δ₁, hδ₁, H⟩ := proposition_12_AA_3 hg haN hgt
  refine ⟨max ((δ₁ + 1) / 2) 0, max_lt (by linarith) one_pos, fun δ hδ hδ1 => ?_⟩
  have h1 : (δ₁ + 1) / 2 ≤ δ := le_trans (le_max_left _ _) hδ
  have h0 : 0 ≤ δ := le_trans (le_max_right _ _) hδ
  refine ⟨H δ (by linarith) hδ1 h0, fun i => ?_⟩
  rw [osValue_nashReversion h0 hδ1 hg]
  have := nashReversionValue_on g δ (fun _ => a) aN i 0
  simp only [pathHist] at this
  rw [this, pathValue_const g h0 hδ1]
  have : (1 - δ) ≠ 0 := by linarith
  field_simp

/-- **Claim** (Tirole, §6.7.3.1, p. 269). The gain from deviating is bounded while the loss
`(vⁱ − Πⁱᴺ)(δ + δ² + ⋯) = (vⁱ − Πⁱᴺ)δ/(1 − δ)` tends to infinity as `δ → 1`: it exceeds any
bound `B` for all `δ` close to `1`. -/
theorem claim_6_7_p_loss {k : ℝ} (hk : 0 < k) :
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 → k * ∑' t : ℕ, δ ^ (t + 1) = k * (δ / (1 - δ))) ∧
    ∀ B : ℝ, ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → B < k * (δ / (1 - δ)) := by
  refine ⟨fun δ h0 h1 => ?_, fun B => ?_⟩
  · congr 1
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, div_eq_inv_mul]
  · set B' := |B| + 1 with hB'
    have hB'0 : 0 < B' := by positivity
    refine ⟨B' / (k + B'), (div_lt_one (by linarith)).2 (by linarith), fun δ hδ hδ1 => ?_⟩
    have h1δ : 0 < 1 - δ := by linarith
    rw [div_lt_iff₀ (by linarith)] at hδ
    rw [mul_div_assoc', lt_div_iff₀ h1δ]
    have : B ≤ |B| := le_abs_self B
    nlinarith

/-- The Cournot equilibrium of `ftCournot`: `q₁ = q₂ = 1`. -/
noncomputable def ftCournotNash : Fin 2 → Set.Icc (0 : ℝ) 3 := fun _ => ⟨1, by norm_num⟩

theorem ftCournotNash_pay (i : Fin 2) : ftCournot i ftCournotNash = 1 := by
  simp [ftCournot, cfG, ftCournotNash, pLin4]
  norm_num

theorem ftCournotNash_nash : IsStageNash ftCournot ftCournotNash := by
  intro i a
  rw [ftCournotNash_pay]
  unfold ftCournot cfG ftCournotNash
  rw [cfG_update_sum, cfG_update_own]
  have ha := a.2
  simp only [Set.mem_Icc] at ha
  have : pLin4 ((a : ℝ) + 1) = 3 - a := by
    simp only [pLin4]
    rw [max_eq_left (by linarith)]
    ring
  rw [this]
  nlinarith [sq_nonneg ((a : ℝ) - 1)]

/-- **Claim** (Tirole, §6.7.3.1, p. 269). Bertrand with identical marginal costs: the Nash
equilibrium of the constituent game (both at `c`) gives zero profits, which are the reservation
payoffs; hence every individually rational feasible pair (`Πⁱ > 0`, `Π¹ + Π² ≤ Πᵐ`) is an
equilibrium (average) payoff for `δ` close to `1` (`claim_6_3_e`). Cournot: the Nash payoffs
`(1, 1)` exceed the reservation values `0`. -/
theorem claim_6_7_q {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hpos : 0 < saIndustryProfit x c pm) :
    (IsStageNash (bertrandStage (ι := Fin 2) x c) (constPrice (Fin 2) c) ∧
      ∀ i, bertrandStage x c i (constPrice (Fin 2) c) = 0 ∧
        minimaxValue (bertrandStage (ι := Fin 2) x c) i = 0) ∧
    (∀ v : Fin 2 → ℝ, (∀ i, 0 < v i) → v 0 + v 1 ≤ saIndustryProfit x c pm →
      ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : SgProfile (Fin 2),
        IsSgPerfect x c δ σ ∧ ∀ i, (1 - δ) * sgValue x c δ σ [] i = v i) ∧
    (IsStageNash ftCournot ftCournotNash ∧
      ∀ i, minimaxValue ftCournot i < ftCournot i ftCournotNash) := by
  refine ⟨⟨bertrandStage_nash hx c (by simp), fun i => ⟨?_, sg_minimax hx c hpbar i⟩⟩,
    fun v hv hsum => claim_6_3_e hx c pm hpbar hpos hv hsum,
    ftCournotNash_nash, fun i => ?_⟩
  · rw [sg_stage_const, saIndustryProfit_self, zero_div]
  · rw [(claim_6_7_n hx c hpbar i).2, ftCournotNash_pay]
    norm_num

/-- The Cournot monopoly profit: industry profit `(p(Q) − 1)Q ≤ 9/4` for every pure profile. -/
theorem ftCournot_sum_le (q : Fin 2 → Set.Icc (0 : ℝ) 3) :
    ftCournot 0 q + ftCournot 1 q ≤ 9 / 4 := by
  unfold ftCournot cfG
  have h0 := (q 0).2
  have h1 := (q 1).2
  simp only [Set.mem_Icc] at h0 h1
  rw [← mul_add]
  set Q := (q 0 : ℝ) + q 1
  rcases le_total Q 4 with hQ | hQ
  · have : pLin4 Q = 4 - Q := max_eq_left (by linarith)
    rw [this]
    nlinarith [sq_nonneg (Q - 3 / 2)]
  · have : pLin4 Q = 0 := max_eq_right (by linarith)
    rw [this]
    nlinarith

/-- **Figure 6.5** (Tirole, p. 269), Nash threats. Bertrand: every pair with `Πⁱ > 0`
(the Nash and reservation payoffs) and `Π¹ + Π² ≤ Πᵐ`, the whole triangle, is an equilibrium
payoff for `δ` close to `1` (`claim_6_3_e`). Cournot (`ftCournot`, `Πᵐ = 9/4`): every pure
profile has `Π¹ + Π² ≤ 9/4`, and every pair with `Πⁱ > 1` (the Cournot payoffs) and
`Π¹ + Π² ≤ 9/4` is the average payoff of a perfect equilibrium for `δ` close to `1` in which
deviations are punished by reverting to the Cournot equilibrium (MWG's
`proposition_12_AA_5` with the Nash profile as punishment). -/
theorem figure_6_5 :
    (∀ q, ftCournot 0 q + ftCournot 1 q ≤ 9 / 4) ∧
    ∀ v : Fin 2 → ℝ, (∀ i, 1 < v i) → v 0 + v 1 ≤ 9 / 4 →
      ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : OSProfile fun _ : Fin 2 => Set.Icc (0 : ℝ) 3,
        IsRepeatedSPNE ftCournot δ σ ∧
          ∀ i, (1 - δ) * osValue (stageU ftCournot) δ σ [] i = v i := by
  refine ⟨ftCournot_sum_le, fun v hv hsum => ?_⟩
  set qm : Set.Icc (0 : ℝ) 3 := ⟨3 / 2, by norm_num⟩
  set q0 : Set.Icc (0 : ℝ) 3 := ⟨0, by norm_num⟩
  have hA0 : ftCournot 0 ![qm, q0] = 9 / 4 := by
    simp [ftCournot, cfG, pLin4, qm, q0]; norm_num
  have hA1 : ftCournot 1 ![qm, q0] = 0 := by simp [ftCournot, cfG, q0]
  have hB0 : ftCournot 0 ![q0, qm] = 0 := by simp [ftCournot, cfG, q0]
  have hB1 : ftCournot 1 ![q0, qm] = 9 / 4 := by
    simp [ftCournot, cfG, pLin4, qm, q0]; norm_num
  have hC : ∀ i, ftCournot i (fun _ => q0) = 0 := fun i => by simp [ftCournot, cfG, q0]
  have hmm : ∀ i (b : Set.Icc (0 : ℝ) 3), ftCournot i (update ftCournotNash i b) ≤ 1 :=
    fun i b => (ftCournotNash_nash i b).trans (ftCournotNash_pay i).le
  rcases lt_or_eq_of_le hsum with hlt | heq
  · obtain ⟨δ₀, hδ₀, H⟩ := proposition_12_AA_5 (n := 2) ftCournot_bound ftCournotNash
      (fun _ => 1) hmm ![![qm, q0], ![q0, qm], fun _ => q0]
      ![v 0 / (9 / 4), v 1 / (9 / 4), 1 - v 0 / (9 / 4) - v 1 / (9 / 4)]
      (fun l => by
        fin_cases l
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          have := hv 0; positivity
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
          have := hv 1; positivity
        · simp only [Fin.reduceFinMk, Matrix.cons_val]
          linarith)
      (by simp [Fin.sum_univ_three]) v
      (fun i => by
        fin_cases i
        · simp [Fin.sum_univ_three, hA0, hB0, hC]
        · simp [Fin.sum_univ_three, hA1, hB1, hC])
      hv
    exact ⟨δ₀, hδ₀, H⟩
  · obtain ⟨δ₀, hδ₀, H⟩ := proposition_12_AA_5 (n := 1) ftCournot_bound ftCournotNash
      (fun _ => 1) hmm ![![qm, q0], ![q0, qm]] ![v 0 / (9 / 4), v 1 / (9 / 4)]
      (fun l => by
        fin_cases l
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          have := hv 0; positivity
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have := hv 1; positivity)
      (by simp [Fin.sum_univ_two]; linarith) v
      (fun i => by
        fin_cases i
        · simp [Fin.sum_univ_two, hA0, hB0]
        · simp [Fin.sum_univ_two, hA1, hB1])
      hv
    exact ⟨δ₀, hδ₀, H⟩

/-- The definitions on an instance: in `ftCournot`, the joint-monopoly payoff `(9/8, 9/8)`
(both firms produce `3/4`) is feasible and individually rational (it exceeds the reservation
values `0`), and it exceeds the Cournot payoffs `(1, 1)`, so Nash threats sustain it
(`claim_6_7_p`). -/
theorem ft_instance :
    IsFtFeasible ftCournot (fun _ => 9 / 8) ∧ IsFtIndivRational ftCournot (fun _ => 9 / 8) ∧
      ∀ i, ftCournot i ftCournotNash < 9 / 8 := by
  refine ⟨⟨fun _ => ⟨3 / 4, by norm_num⟩, fun i => ?_⟩, fun i => ?_, fun i => ?_⟩
  · simp [ftCournot, cfG, pLin4]; norm_num
  · rw [ftCournot_minimax i]; norm_num
  · rw [ftCournotNash_pay]; norm_num

/-! ### §6.7.3.2 Finitely repeated games with multiple stage equilibria (Figure 6.6) -/

/-- The coordination game of Figure 6.6 (p. 270): player 1 chooses `U` (`true`) or `D`,
player 2 `L` (`true`) or `R`; `(U,L) ↦ (5,5)`, `(D,R) ↦ (1,1)`, otherwise `(0,0)`. -/
def ftCoord (_ : Fin 2) (x : Fin 2 → Bool) : ℝ :=
  if x 0 = x 1 then (if x 0 then 5 else 1) else 0

/-- **Figure 6.6** (Tirole, p. 270): the payoff matrix. -/
theorem figure_6_6 :
    (ftCoord 0 ![true, true], ftCoord 1 ![true, true]) = (5, 5) ∧
    (ftCoord 0 ![true, false], ftCoord 1 ![true, false]) = (0, 0) ∧
    (ftCoord 0 ![false, true], ftCoord 1 ![false, true]) = (0, 0) ∧
    (ftCoord 0 ![false, false], ftCoord 1 ![false, false]) = (1, 1) := by
  simp [ftCoord]

theorem ftCoord_le (i : Fin 2) (x : Fin 2 → Bool) : ftCoord i x ≤ 5 := by
  unfold ftCoord; split_ifs <;> norm_num

/-- The first-period profile `(D, L)`. -/
def ftDL : Fin 2 → Bool := ![false, true]

/-- The strategies of p. 270: `(D, L)` in the first period; afterwards `(U, L)` if the first
period was `(D, L)` and `(D, R)` otherwise. (Histories list the most recent profile first.) -/
def ftSigma : OSProfile fun _ : Fin 2 => Bool := fun i h =>
  match h.getLast? with
  | none => decide (i = 1)
  | some y => decide (y = ftDL)

theorem ftCoord_nash_const (b : Bool) : IsStageNash ftCoord fun _ => b := by
  intro i a
  fin_cases i <;> cases a <;> cases b <;> simp [ftCoord, update]

theorem ftSigma_play {h : OSHist fun _ : Fin 2 => Bool} {y : Fin 2 → Bool}
    (hy : h.getLast? = some y) : osPlay ftSigma h = fun _ => decide (y = ftDL) := by
  funext i
  simp [osPlay, ftSigma, hy]

theorem ftSigma_cont (i : Fin 2) (τ : OSHist (fun _ : Fin 2 => Bool) → Bool) (y : Fin 2 → Bool) :
    ∀ k (h : OSHist fun _ : Fin 2 => Bool), h.getLast? = some y →
      fhValue ftCoord 1 (update ftSigma i τ) k h i ≤ k * ftCoord i (fun _ => decide (y = ftDL)) ∧
      fhValue ftCoord 1 ftSigma k h i = k * ftCoord i (fun _ => decide (y = ftDL)) := by
  intro k
  induction k with
  | zero => intro _ _; simp [fhValue]
  | succ k ih =>
    intro h hy
    have hcons : ∀ z, (z :: h).getLast? = some y := fun z => by
      rw [List.getLast?_cons, hy]; rfl
    have hnash := ftCoord_nash_const (decide (y = ftDL)) i (τ h)
    simp only [fhValue, osPlay_update, ftSigma_play hy]
    refine ⟨?_, ?_⟩
    · have := (ih _ (hcons (update (fun _ => decide (y = ftDL)) i (τ h)))).1
      push_cast
      linarith
    · rw [(ih _ (hcons _)).2]
      push_cast
      ring

/-- **Claim** (Tirole, §6.7.3.2, pp. 269-270). The coordination game has exactly the two pure
Nash equilibria `(U, L)` and `(D, R)`. Repeated three times without discounting, the strategies
`ftSigma` (`(D, L)` first; then `(U, L)` twice after compliance, `(D, R)` twice after a
deviation) are a subgame-perfect equilibrium in which `(D, L)`, which is not a stage
equilibrium and gives both players `0`, is played in the first period; the total payoff is
`0 + 5 + 5 = 10`, and a first-period deviation yields at most `5 + 1 + 1 < 10`. -/
theorem claim_6_7_s :
    (∀ q, IsStageNash ftCoord q ↔ q = (fun _ => true) ∨ q = fun _ => false) ∧
    IsFiniteRepeatedSPNE ftCoord 1 3 ftSigma ∧ osPlay ftSigma [] = ftDL ∧
    ¬ IsStageNash ftCoord ftDL ∧ (∀ i, ftCoord i ftDL = 0) ∧
    (∀ i, fhValue ftCoord 1 ftSigma 3 [] i = 10) ∧ (5 + 1 + 1 : ℝ) < 0 + 5 + 5 := by
  have hplay0 : osPlay ftSigma [] = ftDL := by
    funext i; fin_cases i <;> rfl
  have hDL : ∀ i, ftCoord i ftDL = 0 := fun i => by simp [ftCoord, ftDL]
  have hval : ∀ i, fhValue ftCoord 1 ftSigma 3 [] i = 10 := by
    intro i
    have e : fhValue ftCoord 1 ftSigma 3 [] i = ftCoord i (osPlay ftSigma []) +
        1 * fhValue ftCoord 1 ftSigma 2 [osPlay ftSigma []] i := rfl
    rw [e, hplay0, hDL, (ftSigma_cont i (ftSigma i) ftDL 2 [ftDL] rfl).2]
    simp [ftCoord]
    norm_num
  refine ⟨fun q => ⟨fun hq => ?_, fun hq => ?_⟩, ?_, hplay0, fun h => ?_, hDL, hval,
    by norm_num⟩
  · have h0 := hq 0 (q 1)
    have h1 := hq 1 (q 0)
    cases hq0 : q 0 <;> cases hq1 : q 1
    · right; funext j; fin_cases j <;> simp [hq0, hq1]
    · exfalso
      simp [ftCoord, update, hq0, hq1] at h0
      linarith
    · exfalso
      simp [ftCoord, update, hq0, hq1] at h0
      linarith
    · left; funext j; fin_cases j <;> simp [hq0, hq1]
  · rcases hq with rfl | rfl
    · exact ftCoord_nash_const true
    · exact ftCoord_nash_const false
  · intro h hh i τ
    rcases hlast : h.getLast? with _ | y
    · have hnil : h = [] := List.getLast?_eq_none_iff.1 hlast
      subst hnil
      simp only [List.length_nil, Nat.sub_zero]
      rw [hval]
      have e : fhValue ftCoord 1 (update ftSigma i τ) 3 [] i =
          ftCoord i (osPlay (update ftSigma i τ) []) +
            1 * fhValue ftCoord 1 (update ftSigma i τ) 2 [osPlay (update ftSigma i τ) []] i := rfl
      rw [e, osPlay_update, hplay0]
      set y := update ftDL i (τ []) with hy
      have hc := (ftSigma_cont i τ y 2 [y] rfl).1
      by_cases hyDL : y = ftDL
      · rw [hyDL] at hc ⊢
        rw [hDL]
        simp [ftCoord] at hc
        linarith
      · simp only [hyDL, decide_false] at hc
        have h5 := ftCoord_le i y
        simp [ftCoord] at hc
        linarith
    · exact (ftSigma_cont i τ y _ h hlast).1.trans (ftSigma_cont i τ y _ h hlast).2.symm.le
  · have := h 0 true
    simp [ftCoord, ftDL, update] at this
    linarith

/-! ### §6.7.3.3 Finitely repeated games of incomplete information -/

/-- **Claim** (Tirole, §6.7.3.3, p. 270), the arithmetic of the sketch. With `n` players, a
deviation gain bounded by `G`, and `vⁱ > Πⁱᴺ`, the expected loss of cooperation with crazy
rivals (all `n − 1` crazy with probability `αⁿ⁻¹`) over the `R` remaining periods,
`αⁿ⁻¹(vⁱ − Πⁱᴺ)R`, exceeds `G` as soon as `R ≥ T₀` (with `δ = 1`). (The book writes the loss
with the horizon `T`; it is the remaining horizon that matters.) The two-player game of §6.5.1
is `claim_6_5_e`. -/
theorem claim_6_7_v {α v vN G : ℝ} (hα : 0 < α) (hv : vN < v) (n : ℕ) :
    ∃ T₀ : ℕ, ∀ R : ℕ, T₀ ≤ R → G < α ^ (n - 1) * (v - vN) * R := by
  have hk : 0 < α ^ (n - 1) * (v - vN) := mul_pos (pow_pos hα _) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (G / (α ^ (n - 1) * (v - vN)))
  refine ⟨N, fun R hR => ?_⟩
  have hR' : (N : ℝ) ≤ R := by exact_mod_cast hR
  rw [div_lt_iff₀ hk] at hN
  nlinarith

/-- The crazy profile of §6.7.3.3 (Tirole, p. 270): play `a` as long as everybody has played
`a`, and the stage Nash equilibrium `aᴺ` after any deviation (MWG's Nash reversion with the
constant path `a`). -/
noncomputable def ftCrazy {I : Type*} [DecidableEq I] {A : I → Type*}
    (a aN : (i : I) → A i) : OSProfile A :=
  nashReversion (fun _ => a) aN

/-- Against crazy rivals, complying for `R` periods from a history of full compliance earns
`R·vⁱ` (`δ = 1`). -/
theorem ftCrazy_comply {I : Type*} [DecidableEq I] {A : I → Type*}
    (g : I → ((i : I) → A i) → ℝ) (a aN : (i : I) → A i) (i : I) (R : ℕ) :
    ∀ t, fhValue g 1 (ftCrazy a aN) R (pathHist (fun _ => a) t) i = R * g i a := by
  induction R with
  | zero => intro t; simp [fhValue]
  | succ R ih =>
    intro t
    have hp : osPlay (ftCrazy a aN) (pathHist (fun _ => a) t) = a :=
      osPlay_nashReversion_on (Q := fun _ => a) t
    rw [fhValue, hp, pathHist_succ_eq (fun _ => a) t, ih (t + 1)]
    push_cast; ring

/-- After a deviation, crazy rivals play `aᴺ` forever, so player `i` earns at most `Πⁱᴺ` per
period (`aᴺ` is a stage Nash equilibrium), whatever he does. -/
theorem ftCrazy_off {I : Type*} [DecidableEq I] {A : I → Type*}
    {g : I → ((i : I) → A i) → ℝ} {a aN : (i : I) → A i} (hN : IsStageNash g aN) (i : I)
    (τ : OSHist A → A i) (R : ℕ) :
    ∀ h : OSHist A, h ≠ pathHist (fun _ => a) h.length →
      fhValue g 1 (update (ftCrazy a aN) i τ) R h i ≤ R * g i aN := by
  induction R with
  | zero => intro h _; simp [fhValue]
  | succ R ih =>
    intro h hh
    have hp : osPlay (update (ftCrazy a aN) i τ) h = update aN i (τ h) := by
      rw [osPlay_update, ftCrazy, osPlay_nashReversion_off hh]
    rw [fhValue, hp]
    have h1 := hN i (τ h)
    have h2 := ih _ (not_pathHist_cons hh (update aN i (τ h)))
    push_cast; linarith

/-- **Claim** (Tirole, §6.7.3.3, p. 270), the sketch for `n` players, made precise. Each of the
`n − 1` rivals of player `i` is crazy (plays `ftCrazy a aᴺ`) with probability `α`, independently,
so all are crazy with probability `αⁿ⁻¹`; `aᴺ` is a stage Nash equilibrium with `Πⁱᴺ < vⁱ`,
and a one-period deviation from `a` gains at most `G`. At a history of full compliance with
`R + 1` periods left, against all-crazy rivals a strategy that deviates now earns at most
`vⁱ + G + RΠⁱᴺ`, against `(R + 1)vⁱ` from complying: a loss of at least `(vⁱ − Πⁱᴺ)R − G`
(the book's `(vⁱ − Πⁱᴺ)T` with `T` read as the remaining periods after the deviation). Hence,
if in the complementary event (some rival sane, probability `1 − αⁿ⁻¹`) the deviation gains at
most a bounded `B` (the book's "bounded gain"), there is `T₀` such that deviating is strictly
worse whenever `R ≥ T₀`. -/
theorem claim_6_7_v_game {I : Type*} [DecidableEq I] [Fintype I] {A : I → Type*}
    {g : I → ((i : I) → A i) → ℝ} {a aN : (i : I) → A i} (hN : IsStageNash g aN) {i : I}
    (hv : g i aN < g i a) {G : ℝ} (hG : ∀ b, g i (update a i b) ≤ g i a + G) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (B : ℝ) :
    ∃ T₀ : ℕ, ∀ R t : ℕ, T₀ ≤ R → ∀ τ : OSHist A → A i, τ (pathHist (fun _ => a) t) ≠ a i →
      fhValue g 1 (update (ftCrazy a aN) i τ) (R + 1) (pathHist (fun _ => a) t) i ≤
        g i a + G + R * g i aN ∧
      fhValue g 1 (ftCrazy a aN) (R + 1) (pathHist (fun _ => a) t) i = (R + 1) * g i a ∧
      ∀ Ydev Ycomp : ℝ, Ydev ≤ Ycomp + B →
        α ^ (Fintype.card I - 1) *
            fhValue g 1 (update (ftCrazy a aN) i τ) (R + 1) (pathHist (fun _ => a) t) i +
          (1 - α ^ (Fintype.card I - 1)) * Ydev <
        α ^ (Fintype.card I - 1) * fhValue g 1 (ftCrazy a aN) (R + 1) (pathHist (fun _ => a) t) i +
          (1 - α ^ (Fintype.card I - 1)) * Ycomp := by
  set p := α ^ (Fintype.card I - 1) with hpdef
  have hp0 : 0 < p := pow_pos hα0 _
  have hp1 : p ≤ 1 := pow_le_one₀ hα0.le hα1
  obtain ⟨T₀, hT₀⟩ := claim_6_7_v (G := p * G + |B|) hα0 hv (Fintype.card I)
  refine ⟨T₀, fun R t hR τ hdev => ?_⟩
  have hdevb : fhValue g 1 (update (ftCrazy a aN) i τ) (R + 1) (pathHist (fun _ => a) t) i ≤
      g i a + G + R * g i aN := by
    have hp : osPlay (update (ftCrazy a aN) i τ) (pathHist (fun _ => a) t) =
        update a i (τ (pathHist (fun _ => a) t)) := by
      rw [osPlay_update, ftCrazy, osPlay_nashReversion_on (Q := fun _ => a) t]
    rw [fhValue, hp]
    have h1 := hG (τ (pathHist (fun _ => a) t))
    have h2 := ftCrazy_off hN i τ R _ (update_cons_off (Q := fun _ => a) (t := t) hdev)
    linarith
  have hcomp := ftCrazy_comply g a aN i (R + 1) t
  push_cast at hcomp
  refine ⟨hdevb, hcomp, fun Ydev Ycomp hY => ?_⟩
  have hk := hT₀ R hR
  rw [← hpdef] at hk
  have hk' : p * G + |B| < p * ((g i a - g i aN) * R) := by linarith
  have h1 : p * (fhValue g 1 (update (ftCrazy a aN) i τ) (R + 1) (pathHist (fun _ => a) t) i -
      fhValue g 1 (ftCrazy a aN) (R + 1) (pathHist (fun _ => a) t) i) ≤
      p * (G - (g i a - g i aN) * R) := by
    apply mul_le_mul_of_nonneg_left _ hp0.le
    rw [hcomp]; linarith
  have h2 : (1 - p) * (Ydev - Ycomp) ≤ (1 - p) * B :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (1 - p) * B ≤ |B| := by
    have := le_abs_self B
    have := abs_nonneg B
    nlinarith
  nlinarith

/-- **Claim** (Tirole, §6.7.3.3, p. 270), the hypotheses of `claim_6_7_v_game` have an instance:
in the coordination game of Figure 6.6, `aᴺ = (D, R)` is a stage Nash equilibrium with
`Πⁱᴺ = 1 < 5 = vⁱ` for `a = (U, L)`, and deviating from `(U, L)` gains at most `G = 0`. -/
theorem claim_6_7_v_game_instance (i : Fin 2) :
    IsStageNash ftCoord (fun _ => false) ∧ ftCoord i (fun _ => false) < ftCoord i (fun _ => true) ∧
    ∀ b, ftCoord i (update (fun _ => true) i b) ≤ ftCoord i (fun _ => true) + 0 :=
  ⟨ftCoord_nash_const false, by simp [ftCoord], fun b => by
    rw [add_zero]; exact ftCoord_nash_const true i b⟩

/-- **Claim** (Tirole, §6.7.3.3, p. 270). If collusion on `a` (payoff `vⁱ`) lasts for all but
`T₀` of the `T + 1` periods and payoffs in the other periods are at least `w`, the average
payoff `((T + 1 − T₀)vⁱ + T₀w)/(T + 1)` tends to `vⁱ` as `T → ∞`. -/
theorem claim_6_7_v_average (v w : ℝ) (T₀ : ℕ) :
    Tendsto (fun T : ℕ => (((T + 1 : ℝ) - T₀) * v + T₀ * w) / (T + 1)) atTop (𝓝 v) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat ((T₀ : ℝ) * (w - v))).comp
    (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_const_nhds (x := v)).add h
  rw [add_zero] at h2
  refine h2.congr fun T => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have : (T : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end TIO.DynamicPriceCompetition
