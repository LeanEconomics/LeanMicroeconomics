/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOEntryAccommodationExit.ReviewExercises
import TIOEntryAccommodationExit.Preemption

/-!
# Review Exercises 30 (iii), 32 and 33 (i), (iii) made precise

Tirole, Review Exercises 30, 32 and 33 (pp. 468–469). The book asks for arguments only; each is
made precise in a small model (choices recorded in the corrections file).

* Exercise 30 (iii): the model of `ReviewExercises` (`rx30Profit`, `rx30Cost`, `rx30I`) with a
  fixed entry cost `f`. Price stages are replaced by their unique equilibrium values
  (`rx30_duo_unique`, `rx30_mono_opt`); without the entrant, its price sits at the choke level
  where its demand vanishes (`rx30Mono`). Two timings: entry before the (observed) investment
  (`IsRx30EntryFirstSPE`, `review_exercise_30_iii_entry_first`) and investment observed before
  entry (`IsRx30InvestFirstSPE`, `review_exercise_30_iii_invest_first`). For
  `2/9 < f ≤ 8/25` the timing decides: entry and no investment in the first, investment and
  deterred entry in the second (`review_exercise_30_iii_timing`).
* Exercise 32 (no demand given): inverse demand `P = 10 − Q`, Cournot after entry; technology
  A (fixed cost `12`, marginal cost `0`) or B (`0`, `2`); entrant marginal cost `2`, fixed cost
  `f₂` (`IsRx32SPE`). (i) The technology depends on `f₂`: B for `f₂ ≤ 4`, A for
  `4 < f₂ ≤ 64/9`, B for `f₂ > 64/9` (`review_exercise_32_i`); (ii) without an entrant firm 1
  chooses B (`review_exercise_32_ii`); (iii) Spence–Dixit: in the deterrence region firm 1
  sinks a higher fixed cost to commit to a lower marginal cost, which it would choose neither as
  an unthreatened monopolist nor when accommodating (`review_exercise_32_iii`).
* Exercise 33 (i): with `P = 1 − Q`, an Areeda–Turner predatory price that drives out an
  inefficient rival raises total surplus, during the price war and after monopoly recoupment
  (`review_exercise_33_i`); with an equally efficient rival recoupment lowers it
  (`review_exercise_33_i_efficient_rival`).
* Exercise 33 (iii): an output increase on entry is neither sufficient (`P = 1 − Q`, Bertrand
  with a less efficient entrant: every post-entry equilibrium raises the incumbent's output, at a
  price not below its marginal cost) nor necessary (an incumbent that maintains its output on
  entry while its price falls below marginal cost, sacrificing profit) for predation under the
  Areeda–Turner test (`review_exercise_33_iii`).
-/

namespace TIO.EntryAccommodationExit

/-! ## Exercise 30 (iii) -/

/-- Review Exercise 30: firm 1's profit `(p − c)(3 − 3p)/2` when the entrant is absent. Its
price is taken at the choke level `(1 + p)/2` at which its demand `1 − 2p₂ + p` vanishes, which
leaves firm 1 the demand `(3 − 3p)/2` (`rx30_mono_eq`). -/
noncomputable def rx30Mono (c p : ℝ) : ℝ := (p - c) * (3 - 3 * p) / 2

/-- Bridge for `rx30Mono`: at firm 2's choke price `(1 + p)/2` firm 2's demand is `0` and firm
1's duopoly profit is its monopoly profit. -/
theorem rx30_mono_eq (c p : ℝ) :
    1 - 2 * ((1 + p) / 2) + p = 0 ∧ rx30Profit c p ((1 + p) / 2) = rx30Mono c p := by
  constructor
  · ring
  · unfold rx30Profit rx30Mono; ring

/-- The monopoly price is `(1 + c)/2`, a global maximum, with profit `3(1 − c)²/8`. -/
theorem rx30_mono_opt (c p : ℝ) :
    rx30Mono c p ≤ rx30Mono c ((1 + c) / 2) ∧ rx30Mono c ((1 + c) / 2) = 3 * (1 - c) ^ 2 / 8 := by
  unfold rx30Mono
  constructor
  · nlinarith [sq_nonneg (p - (1 + c) / 2)]
  · ring

/-- The duopoly price equilibrium after investment decision `i`: `(1/3, 1/3)` if firm 1
invested, `(3/5, 2/5)` otherwise. -/
noncomputable def rx30DuoP (i : Bool) : ℝ × ℝ := if i then (1 / 3, 1 / 3) else (3 / 5, 2 / 5)

/-- The duopoly price game after investment decision `i` has exactly one Nash equilibrium,
`rx30DuoP i`. -/
theorem rx30_duo_unique (i : Bool) (p₁ p₂ : ℝ) :
    ShortRunPriceCompetition.IsNashPair (rx30Profit (rx30Cost i)) (rx30Profit 0) p₁ p₂ ↔
      (p₁, p₂) = rx30DuoP i := by
  rw [rx30_nash_iff]
  cases i <;> simp only [rx30DuoP, rx30Cost, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] <;>
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Firm 1's duopoly profit (gross of the outlay) after investment decision `i`. -/
noncomputable def rx30Duo₁ (i : Bool) : ℝ :=
  rx30Profit (rx30Cost i) (rx30DuoP i).1 (rx30DuoP i).2

/-- The entrant's duopoly profit (gross of the entry cost) after investment decision `i`. -/
noncomputable def rx30Duo₂ (i : Bool) : ℝ := rx30Profit 0 (rx30DuoP i).2 (rx30DuoP i).1

/-- Firm 1's monopoly profit (gross of the outlay) after investment decision `i`. -/
noncomputable def rx30Mon (i : Bool) : ℝ := rx30Mono (rx30Cost i) ((1 + rx30Cost i) / 2)

/-- Firm 1's payoff after investment decision `i` and entry decision `e`, net of the outlay. -/
noncomputable def rx30V₁ (i e : Bool) : ℝ := (if e then rx30Duo₁ i else rx30Mon i) - rx30I i

/-- The continuation values: duopoly `1/50` and `2/9` for firm 1, `8/25` and `2/9` for the
entrant; monopoly `3/32` and `3/8`; net payoffs `1/50`, `31/1800` (duopoly) and `3/32`,
`17/100` (monopoly) without and with the investment. -/
theorem rx30_values :
    rx30Duo₁ false = 1 / 50 ∧ rx30Duo₁ true = 2 / 9 ∧ rx30Duo₂ false = 8 / 25 ∧
      rx30Duo₂ true = 2 / 9 ∧ rx30Mon false = 3 / 32 ∧ rx30Mon true = 3 / 8 ∧
      rx30V₁ false true = 1 / 50 ∧ rx30V₁ true true = 31 / 1800 ∧
      rx30V₁ false false = 3 / 32 ∧ rx30V₁ true false = 17 / 100 := by
  norm_num [rx30V₁, rx30Duo₁, rx30Duo₂, rx30Mon, rx30DuoP, rx30Cost, rx30I, rx30Mono, rx30Profit]

/-- **Entry before the investment** (Review Exercise 30 (iii)): the entrant decides `e`, paying
`f` if it enters; firm 1 observes `e` and chooses its investment `inv e`; prices follow at
their equilibrium values. Firm 1's choice is optimal after each entry decision, and the entrant
enters iff its duopoly profit covers `f` (ties: enter). -/
def IsRx30EntryFirstSPE (f : ℝ) (e : Bool) (inv : Bool → Bool) : Prop :=
  (∀ e' i, rx30V₁ i e' ≤ rx30V₁ (inv e') e') ∧ (e = true ↔ f ≤ rx30Duo₂ (inv true))

/-- **Investment observed before entry** (Review Exercise 30 (iii)): firm 1 chooses `inv`; the
entrant observes it and enters (`ent i`) iff its duopoly profit covers `f` (ties: enter); firm 1
chooses `inv` anticipating `ent`. -/
def IsRx30InvestFirstSPE (f : ℝ) (inv : Bool) (ent : Bool → Bool) : Prop :=
  (∀ i, ent i = true ↔ f ≤ rx30Duo₂ i) ∧ ∀ i, rx30V₁ i (ent i) ≤ rx30V₁ inv (ent inv)

/-- **Review Exercise 30 (iii), entry decided first** (Tirole, p. 468). After entry firm 1 does
not invest (`1/50 > 31/1800`), so the entrant faces the soft incumbent and earns `8/25`;
without entry firm 1 invests (`17/100 > 3/32`). The unique perfect equilibrium has entry iff
`f ≤ 8/25`; the investment cannot deter. -/
theorem review_exercise_30_iii_entry_first (f : ℝ) :
    (f ≤ 8 / 25 → ∀ e inv, IsRx30EntryFirstSPE f e inv ↔
      e = true ∧ inv true = false ∧ inv false = true) ∧
      (8 / 25 < f → ∀ e inv, IsRx30EntryFirstSPE f e inv ↔
        e = false ∧ inv true = false ∧ inv false = true) := by
  obtain ⟨-, -, d1, -, -, -, v1, v2, v3, v4⟩ := rx30_values
  have hopt : ∀ inv : Bool → Bool, (∀ e' i, rx30V₁ i e' ≤ rx30V₁ (inv e') e') ↔
      inv true = false ∧ inv false = true := by
    intro inv
    constructor
    · intro h
      constructor
      · cases hT : inv true
        · rfl
        · have := h true false; rw [hT, v1, v2] at this; norm_num at this
      · cases hF : inv false
        · have := h false true; rw [hF, v3, v4] at this; norm_num at this
        · rfl
    · rintro ⟨hT, hF⟩ e' i
      cases e' <;> cases i <;> simp only [hT, hF, v1, v2, v3, v4] <;> norm_num
  refine ⟨fun hf e inv => ?_, fun hf e inv => ?_⟩
  · rw [IsRx30EntryFirstSPE, hopt]
    constructor
    · rintro ⟨⟨hT, hF⟩, he⟩
      rw [hT, d1] at he
      exact ⟨he.2 hf, hT, hF⟩
    · rintro ⟨rfl, hT, hF⟩
      refine ⟨⟨hT, hF⟩, ?_⟩
      rw [hT, d1]
      exact ⟨fun _ => hf, fun _ => rfl⟩
  · rw [IsRx30EntryFirstSPE, hopt]
    constructor
    · rintro ⟨⟨hT, hF⟩, he⟩
      rw [hT, d1] at he
      refine ⟨?_, hT, hF⟩
      cases e
      · rfl
      · exact absurd (he.1 rfl) (not_le.2 hf)
    · rintro ⟨rfl, hT, hF⟩
      refine ⟨⟨hT, hF⟩, ?_⟩
      rw [hT, d1]
      exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (not_le.2 hf)⟩

/-- **Review Exercise 30 (iii), investment observed before entry** (Tirole, p. 468). The
investment lowers the entrant's profit from `8/25` to `2/9`. The unique perfect equilibrium:
for `f ≤ 2/9` entry occurs anyway and firm 1 does not invest (`1/50 > 31/1800`); for
`2/9 < f ≤ 8/25` firm 1 invests and deters entry (top dog: `17/100 > 1/50`); for `f > 8/25`
entry is blockaded and firm 1 invests (`17/100 > 3/32`). -/
theorem review_exercise_30_iii_invest_first (f : ℝ) :
    (f ≤ 2 / 9 → ∀ inv ent, IsRx30InvestFirstSPE f inv ent ↔
      inv = false ∧ ent true = true ∧ ent false = true) ∧
      (2 / 9 < f → f ≤ 8 / 25 → ∀ inv ent, IsRx30InvestFirstSPE f inv ent ↔
        inv = true ∧ ent true = false ∧ ent false = true) ∧
      (8 / 25 < f → ∀ inv ent, IsRx30InvestFirstSPE f inv ent ↔
        inv = true ∧ ent true = false ∧ ent false = false) := by
  obtain ⟨-, -, d1, d2, -, -, v1, v2, v3, v4⟩ := rx30_values
  have hent : ∀ ent : Bool → Bool, (∀ i, ent i = true ↔ f ≤ rx30Duo₂ i) ↔
      (ent true = true ↔ f ≤ 2 / 9) ∧ (ent false = true ↔ f ≤ 8 / 25) := by
    intro ent
    constructor
    · intro h; rw [← d2, ← d1]; exact ⟨h true, h false⟩
    · rintro ⟨hT, hF⟩ i; cases i
      · rw [d1]; exact hF
      · rw [d2]; exact hT
  have hb : ∀ b : Bool, b = false ↔ ¬ b = true := by intro b; cases b <;> simp
  refine ⟨fun hf inv ent => ?_, fun hf1 hf2 inv ent => ?_, fun hf inv ent => ?_⟩
  · rw [IsRx30InvestFirstSPE, hent]
    have hT : f ≤ 2 / 9 := hf
    have hF : f ≤ 8 / 25 := by linarith
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT := eT.2 hT
      have aF := eF.2 hF
      refine ⟨?_, aT, aF⟩
      cases inv
      · rfl
      · have := h false; rw [aT, aF, v1, v2] at this; norm_num at this
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun _ => hT, fun _ => aT⟩, ⟨fun _ => hF, fun _ => aF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aF]
      · rw [aT, aF, v1, v2]; norm_num
  · rw [IsRx30InvestFirstSPE, hent]
    have hF : f ≤ 8 / 25 := hf2
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT : ent true = false := (hb _).2 fun h' => absurd (eT.1 h') (not_le.2 hf1)
      have aF := eF.2 hF
      refine ⟨?_, aT, aF⟩
      cases inv
      · have := h true; rw [aT, aF, v1, v4] at this; norm_num at this
      · rfl
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun h' => by rw [aT] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' (not_le.2 hf1)⟩, ⟨fun _ => hF, fun _ => aF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aT, aF, v1, v4]; norm_num
      · rw [aT]
  · rw [IsRx30InvestFirstSPE, hent]
    have hT : ¬ f ≤ 2 / 9 := by intro h; linarith
    have hF : ¬ f ≤ 8 / 25 := not_le.2 hf
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT : ent true = false := (hb _).2 fun h' => hT (eT.1 h')
      have aF : ent false = false := (hb _).2 fun h' => hF (eF.1 h')
      refine ⟨?_, aT, aF⟩
      cases inv
      · have := h true; rw [aT, aF, v3, v4] at this; norm_num at this
      · rfl
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun h' => by rw [aT] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' hT⟩, ⟨fun h' => by rw [aF] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' hF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aT, aF, v3, v4]; norm_num
      · rw [aT]

/-- **Review Exercise 30 (iii), the timing matters** (Tirole, p. 468). For a fixed entry cost
`2/9 < f ≤ 8/25`: if entry is decided before the investment, the entrant enters and firm 1 does
not invest (an investment made after entry only softens nothing and costs `I`); if the
investment is observed before entry, firm 1 invests and the entrant stays out. Without a
fixed cost (`f = 0`) entry occurs in both timings and firm 1 does not invest, as in (i). -/
theorem review_exercise_30_iii_timing {f : ℝ} (hf1 : 2 / 9 < f) (hf2 : f ≤ 8 / 25) :
    (∀ e inv, IsRx30EntryFirstSPE f e inv → e = true ∧ inv true = false) ∧
      (∀ inv ent, IsRx30InvestFirstSPE f inv ent → inv = true ∧ ent true = false) ∧
      (∀ e inv, IsRx30EntryFirstSPE 0 e inv → e = true ∧ inv true = false) ∧
      ∀ inv ent, IsRx30InvestFirstSPE 0 inv ent → inv = false ∧ ent false = true := by
  refine ⟨fun e inv h => ?_, fun inv ent h => ?_, fun e inv h => ?_, fun inv ent h => ?_⟩
  · obtain ⟨h1, h2, -⟩ := ((review_exercise_30_iii_entry_first f).1 hf2 e inv).1 h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := ((review_exercise_30_iii_invest_first f).2.1 hf1 hf2 inv ent).1 h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := ((review_exercise_30_iii_entry_first 0).1 (by norm_num) e inv).1 h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, -, h3⟩ := ((review_exercise_30_iii_invest_first 0).1 (by norm_num) inv ent).1 h
    exact ⟨h1, h3⟩

/-! ## Exercise 32 -/

/-- Review Exercise 32: firm 1's marginal cost with technology `i` (`true` = A: `0`;
`false` = B: `2`). -/
noncomputable def rx32c (i : Bool) : ℝ := if i then 0 else 2

/-- Firm 1's fixed cost with technology `i` (A: `12`; B: `0`). -/
noncomputable def rx32F (i : Bool) : ℝ := if i then 12 else 0

/-- Firm 1's Cournot output against the entrant (marginal cost `2`), `P = 10 − Q`. -/
noncomputable def rx32q₁ (i : Bool) : ℝ := (10 - 2 * rx32c i + 2) / 3

/-- The entrant's Cournot output. -/
noncomputable def rx32q₂ (i : Bool) : ℝ := (10 - 2 * 2 + rx32c i) / 3

open TIO.ShortRunPriceCompetition in
/-- Firm 1's Cournot duopoly profit (gross of its fixed cost) with technology `i`. -/
noncomputable def rx32Duo₁ (i : Bool) : ℝ :=
  courProfit (fun Q => 10 - Q) (fun q => rx32c i * q) (rx32q₁ i) (rx32q₂ i)

open TIO.ShortRunPriceCompetition in
/-- The entrant's Cournot duopoly profit (gross of its fixed cost `f₂`). -/
noncomputable def rx32Duo₂ (i : Bool) : ℝ :=
  courProfit (fun Q => 10 - Q) (fun q => 2 * q) (rx32q₂ i) (rx32q₁ i)

open TIO.ShortRunPriceCompetition in
/-- Firm 1's monopoly profit (gross of its fixed cost) with technology `i`, at the output
`(10 − cᵢ)/2`. -/
noncomputable def rx32Mon (i : Bool) : ℝ :=
  courProfit (fun Q => 10 - Q) (fun q => rx32c i * q) ((10 - rx32c i) / 2) 0

/-- Firm 1's payoff with technology `i` and entry decision `e`, net of its fixed cost. -/
noncomputable def rx32V₁ (i e : Bool) : ℝ := (if e then rx32Duo₁ i else rx32Mon i) - rx32F i

open TIO.ShortRunPriceCompetition in
/-- The model's price stages: `(rx32q₁ i, rx32q₂ i)` is a Cournot equilibrium after entry
(`pp_cournot_lin`) and `(10 − cᵢ)/2` is the monopoly output (global maximum) without entry. The
values: duopoly `16`, `64/9` for firm 1 (A, B), `4`, `64/9` for the entrant; monopoly `25`,
`16`; net payoffs `4`, `64/9` (duopoly) and `13`, `16` (monopoly). -/
theorem rx32_values :
    (∀ i, IsCourEqm (fun Q => 10 - Q) (fun q => rx32c i * q) (fun q => 2 * q)
      (rx32q₁ i) (rx32q₂ i)) ∧
      (∀ i q, courProfit (fun Q => 10 - Q) (fun q => rx32c i * q) q 0 ≤ rx32Mon i) ∧
      rx32Duo₁ true = 16 ∧ rx32Duo₁ false = 64 / 9 ∧ rx32Duo₂ true = 4 ∧
      rx32Duo₂ false = 64 / 9 ∧ rx32Mon true = 25 ∧ rx32Mon false = 16 ∧
      rx32V₁ true true = 4 ∧ rx32V₁ false true = 64 / 9 ∧ rx32V₁ true false = 13 ∧
      rx32V₁ false false = 16 := by
  refine ⟨fun i => ?_, fun i q => ?_, ?_⟩
  · have h0 : 0 ≤ rx32c i := by cases i <;> norm_num [rx32c]
    have h2 : rx32c i ≤ 2 := by cases i <;> norm_num [rx32c]
    exact (pp_cournot_lin (a := 10) (c₁ := rx32c i) (c₂ := 2) (by linarith) (by linarith)).1
  · unfold rx32Mon courProfit
    nlinarith [sq_nonneg (q - (10 - rx32c i) / 2)]
  · norm_num [rx32V₁, rx32Duo₁, rx32Duo₂, rx32Mon, rx32q₁, rx32q₂, rx32c, rx32F, courProfit]

/-- **Subgame-perfect equilibrium of Review Exercise 32**: firm 1 chooses technology `τ`; the
entrant observes it and enters (`ent i`) iff its Cournot profit covers `f₂` (ties: enter); firm 1
chooses `τ` anticipating `ent`. -/
def IsRx32SPE (f₂ : ℝ) (τ : Bool) (ent : Bool → Bool) : Prop :=
  (∀ i, ent i = true ↔ f₂ ≤ rx32Duo₂ i) ∧ ∀ i, rx32V₁ i (ent i) ≤ rx32V₁ τ (ent τ)

/-- **Review Exercise 32 (i)** (Tirole, p. 469): the entrant's fixed cost `f₂` determines
firm 1's technology. In the unique subgame-perfect equilibrium: for `f₂ ≤ 4` entry occurs
whatever firm 1 does and it picks B (`64/9 > 4`); for `4 < f₂ ≤ 64/9` technology A deters
entry and firm 1 picks it (`13 > 64/9`); for `f₂ > 64/9` entry is blockaded and firm 1 picks
B (`16 > 13`). -/
theorem review_exercise_32_i (f₂ : ℝ) :
    (f₂ ≤ 4 → ∀ τ ent, IsRx32SPE f₂ τ ent ↔ τ = false ∧ ent true = true ∧ ent false = true) ∧
      (4 < f₂ → f₂ ≤ 64 / 9 → ∀ τ ent, IsRx32SPE f₂ τ ent ↔
        τ = true ∧ ent true = false ∧ ent false = true) ∧
      (64 / 9 < f₂ → ∀ τ ent, IsRx32SPE f₂ τ ent ↔
        τ = false ∧ ent true = false ∧ ent false = false) := by
  obtain ⟨-, -, -, -, d1, d2, -, -, v1, v2, v3, v4⟩ := rx32_values
  have hent : ∀ ent : Bool → Bool, (∀ i, ent i = true ↔ f₂ ≤ rx32Duo₂ i) ↔
      (ent true = true ↔ f₂ ≤ 4) ∧ (ent false = true ↔ f₂ ≤ 64 / 9) := by
    intro ent
    constructor
    · intro h; rw [← d1, ← d2]; exact ⟨h true, h false⟩
    · rintro ⟨hT, hF⟩ i; cases i
      · rw [d2]; exact hF
      · rw [d1]; exact hT
  have hb : ∀ b : Bool, b = false ↔ ¬ b = true := by intro b; cases b <;> simp
  refine ⟨fun hf τ ent => ?_, fun hf1 hf2 τ ent => ?_, fun hf τ ent => ?_⟩
  · rw [IsRx32SPE, hent]
    have hF : f₂ ≤ 64 / 9 := by linarith
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT := eT.2 hf
      have aF := eF.2 hF
      refine ⟨?_, aT, aF⟩
      cases τ
      · rfl
      · have := h false; rw [aT, aF, v1, v2] at this; norm_num at this
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun _ => hf, fun _ => aT⟩, ⟨fun _ => hF, fun _ => aF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aF]
      · rw [aT, aF, v1, v2]; norm_num
  · rw [IsRx32SPE, hent]
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT : ent true = false := (hb _).2 fun h' => absurd (eT.1 h') (not_le.2 hf1)
      have aF := eF.2 hf2
      refine ⟨?_, aT, aF⟩
      cases τ
      · have := h true; rw [aT, aF, v2, v3] at this; norm_num at this
      · rfl
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun h' => by rw [aT] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' (not_le.2 hf1)⟩, ⟨fun _ => hf2, fun _ => aF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aT, aF, v2, v3]; norm_num
      · rw [aT]
  · rw [IsRx32SPE, hent]
    have hT : ¬ f₂ ≤ 4 := by intro h; linarith
    have hF : ¬ f₂ ≤ 64 / 9 := not_le.2 hf
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT : ent true = false := (hb _).2 fun h' => hT (eT.1 h')
      have aF : ent false = false := (hb _).2 fun h' => hF (eF.1 h')
      refine ⟨?_, aT, aF⟩
      cases τ
      · rfl
      · have := h false; rw [aT, aF, v3, v4] at this; norm_num at this
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun h' => by rw [aT] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' hT⟩, ⟨fun h' => by rw [aF] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' hF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aF]
      · rw [aT, aF, v3, v4]; norm_num

/-- **Review Exercise 32 (ii)** (Tirole, p. 469): not facing entry, firm 1 strictly prefers
technology B (`16 > 13`); with `4 < f₂ ≤ 64/9` it adopts A, a different technology. -/
theorem review_exercise_32_ii :
    (∀ i, rx32V₁ i false ≤ rx32V₁ false false) ∧ rx32V₁ true false < rx32V₁ false false ∧
      ∀ f₂, 4 < f₂ → f₂ ≤ 64 / 9 → ∀ τ ent, IsRx32SPE f₂ τ ent → τ ≠ false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, v3, v4⟩ := rx32_values
  refine ⟨fun i => ?_, by rw [v3, v4]; norm_num, fun f₂ hf1 hf2 τ ent h => ?_⟩
  · cases i
    · exact le_rfl
    · rw [v3, v4]; norm_num
  · rw [((((review_exercise_32_i f₂).2.1 hf1 hf2) τ ent).1 h).1]
    decide

/-- **Review Exercise 32 (iii)** (Tirole, p. 469), relation to Spence and Dixit. In the
deterrence region `4 < f₂ ≤ 64/9` firm 1 adopts A, which has the higher fixed cost and the lower
marginal cost: like Dixit's sunk capacity, the sunk outlay commits it to a low marginal cost and
a high output (`5` rather than `4` as a monopolist), which lowers the entrant's post-entry
profit (`4 < 64/9`: A makes firm 1 tough). The choice is purely strategic: A is worse for an
unthreatened monopolist (`13 < 16`) and worse when entry is accommodated (`4 < 64/9`), and it
pays only because it deters (`13 > 64/9`). -/
theorem review_exercise_32_iii {f₂ : ℝ} (hf1 : 4 < f₂) (hf2 : f₂ ≤ 64 / 9) :
    (∀ τ ent, IsRx32SPE f₂ τ ent → τ = true ∧ ent true = false) ∧
      rx32F false < rx32F true ∧ rx32c true < rx32c false ∧
      (10 - rx32c false) / 2 < (10 - rx32c true) / 2 ∧
      rx32Duo₂ true < f₂ ∧ f₂ ≤ rx32Duo₂ false ∧
      rx32V₁ true false < rx32V₁ false false ∧ rx32V₁ true true < rx32V₁ false true ∧
      rx32V₁ false true < rx32V₁ true false := by
  obtain ⟨-, -, -, -, d1, d2, -, -, v1, v2, v3, v4⟩ := rx32_values
  refine ⟨fun τ ent h => ?_, by norm_num [rx32F], by norm_num [rx32c], by norm_num [rx32c],
    by rw [d1]; exact hf1, by rw [d2]; exact hf2, by rw [v3, v4]; norm_num,
    by rw [v1, v2]; norm_num, by rw [v2, v3]; norm_num⟩
  obtain ⟨h1, h2, -⟩ := (((review_exercise_32_i f₂).2.1 hf1 hf2) τ ent).1 h
  exact ⟨h1, h2⟩

/-! ## Exercise 33 (i) -/

/-- Review Exercise 33: total surplus with inverse demand `P = 1 − Q` when firm 1 (unit cost
`c₁`) produces `q₁` and the rival (unit cost `c₂`) `q₂`: gross consumer value
`Q − Q²/2` of `Q = q₁ + q₂` minus production costs. -/
noncomputable def rx33W (c₁ c₂ q₁ q₂ : ℝ) : ℝ := (q₁ + q₂) - (q₁ + q₂) ^ 2 / 2 - c₁ * q₁ - c₂ * q₂

/-- **Review Exercise 33 (i)** (Tirole, p. 469): predation can raise welfare. Demand `1 − p`;
the near-monopolist has unit cost `1/4`, the small rival unit cost `1/2` and capacity `1/10`.
Accommodating, the near-monopolist's best price above the rival's cost is `23/40` (output
`13/40`, rival `1/10`). It instead charges `1/5`: below its own marginal cost (predatory under
the Areeda–Turner test) and below the rival's cost, so the rival loses money and exits. Total
surplus is higher during the price war (`7/25`) and still higher after the rival has gone and
the incumbent recoups at the monopoly price `5/8` (`27/128`), than under accommodation
(`651/3200`): driving out a less efficient rival saves its production cost. -/
theorem review_exercise_33_i :
    (∀ p : ℝ, 1 / 2 ≤ p →
      (p - 1 / 4) * (1 - p - 1 / 10) ≤ (23 / 40 - 1 / 4) * (1 - 23 / 40 - 1 / 10)) ∧
      (1 : ℝ) / 2 ≤ 23 / 40 ∧ 1 - 23 / 40 - 1 / 10 = (13 : ℝ) / 40 ∧
      IsPredatoryAT (1 / 5) (1 / 4) ∧ (1 / 5 - 1 / 2) * (1 / 10 : ℝ) < 0 ∧
      (∀ p : ℝ, (p - 1 / 4) * (1 - p) ≤ (5 / 8 - 1 / 4) * (1 - 5 / 8 : ℝ)) ∧
      rx33W (1 / 4) (1 / 2) (13 / 40) (1 / 10) = 651 / 3200 ∧
      rx33W (1 / 4) (1 / 2) (4 / 5) 0 = 7 / 25 ∧ rx33W (1 / 4) (1 / 2) (3 / 8) 0 = 27 / 128 ∧
      rx33W (1 / 4) (1 / 2) (13 / 40) (1 / 10) < rx33W (1 / 4) (1 / 2) (4 / 5) 0 ∧
      rx33W (1 / 4) (1 / 2) (13 / 40) (1 / 10) < rx33W (1 / 4) (1 / 2) (3 / 8) 0 := by
  refine ⟨fun p _ => by nlinarith [sq_nonneg (p - 23 / 40)], by norm_num, by norm_num,
    by unfold IsPredatoryAT; norm_num, by norm_num, fun p => by nlinarith [sq_nonneg (p - 5 / 8)],
    by norm_num [rx33W], by norm_num [rx33W], by norm_num [rx33W], by norm_num [rx33W],
    by norm_num [rx33W]⟩

/-- **Review Exercise 33 (i), when welfare falls**: with an equally efficient rival (unit cost
`1/4`), the same accommodation (`13/40` and `1/10` at price `23/40`) has total surplus
`731/3200`, more than the `27/128` after the rival's exit and monopoly recoupment. Predation
raises welfare when it eliminates an inefficient rival, not in general. -/
theorem review_exercise_33_i_efficient_rival :
    rx33W (1 / 4) (1 / 4) (13 / 40) (1 / 10) = 731 / 3200 ∧
      rx33W (1 / 4) (1 / 4) (3 / 8) 0 < rx33W (1 / 4) (1 / 4) (13 / 40) (1 / 10) := by
  constructor <;> norm_num [rx33W]

/-! ## Exercise 33 (iii) -/

open MWG.SimultaneousMoveGames MWG.MarketPower TIO.ShortRunPriceCompetition in
/-- **Review Exercise 33 (iii)** (Tirole, p. 469): "guilty iff output increases on entry" fails
both ways, with predation judged by the Areeda–Turner test.

Output up, no predation: demand `max(0, 1 − p)`, incumbent unit cost `1/4`, monopoly price
`5/8` (output `3/8`). A less efficient entrant (unit cost `1/2`) arrives; in Bertrand
competition with ties to the low-cost firm the equilibria are exactly `p₁ = p₂ ∈ [1/4, 1/2]`
(`exercise_12_C_4a_tieRule`), so in every one the incumbent's output `1 − p₁ ≥ 1/2` exceeds
`3/8` while its price is not below its marginal cost.

Predation, output not up: inverse demand `1 − Q`, incumbent unit cost `1/4` producing its
monopoly output `3/8`; an entrant produces `1/2`. If the incumbent maintains `3/8`, the price
`1/8` is below its marginal cost (predatory), yet its output has not increased; it sacrifices
profit (`−3/64` against `1/64` at its best response `1/8`). -/
theorem review_exercise_33_iii :
    (∀ p, (p - 1 / 4) * bcLinDemand 1 p ≤ (5 / 8 - 1 / 4) * bcLinDemand 1 (5 / 8)) ∧
      bcLinDemand 1 (5 / 8) = 3 / 8 ∧
      (∀ p₁ p₂, IsNashEquilibrium (bcGame ℝ (bcTieProfit₁ (bcLinDemand 1) (1 / 4))
          (bcTieProfit₂ (bcLinDemand 1) (1 / 2))) ![p₁, p₂] ↔
        p₁ = p₂ ∧ 1 / 4 ≤ p₁ ∧ p₁ ≤ 1 / 2) ∧
      (∀ p₁ p₂, IsNashEquilibrium (bcGame ℝ (bcTieProfit₁ (bcLinDemand 1) (1 / 4))
          (bcTieProfit₂ (bcLinDemand 1) (1 / 2))) ![p₁, p₂] →
        bcLinDemand 1 (5 / 8) < bcLinDemand 1 p₁ ∧ ¬ IsPredatoryAT p₁ (1 / 4)) ∧
      (∀ q, courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) q 0 ≤
        courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) (3 / 8) 0) ∧
      1 - (3 / 8 + 1 / 2 : ℝ) = 1 / 8 ∧ IsPredatoryAT (1 / 8) (1 / 4) ∧
      ¬ ((3 : ℝ) / 8 < 3 / 8) ∧
      (∀ q, courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) q (1 / 2) ≤
        courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) (1 / 8) (1 / 2)) ∧
      courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) (3 / 8) (1 / 2) = -3 / 64 ∧
      courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) (1 / 8) (1 / 2) = 1 / 64 := by
  have hd : ∀ p, p ≤ 1 → bcLinDemand 1 p = 1 - p := fun p hp => by
    unfold bcLinDemand; exact max_eq_right (by linarith)
  have hmono : StrictMonoOn (fun p => (p - 1 / 4) * bcLinDemand 1 p) (Set.Icc (1 / 4) (5 / 8)) := by
    intro a ha b hb hab
    simp only
    rw [hd a (by linarith [ha.2]), hd b (by linarith [hb.2])]
    nlinarith [mul_pos (sub_pos.2 hab) (show (0 : ℝ) < 5 / 4 - a - b by linarith [ha.2, hb.2])]
  obtain ⟨hchar, -, -⟩ := exercise_12_C_4a_tieRule (bcLinDemand_isBertrand 1)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1 / 2)
    (by rw [hd _ (by norm_num)]; norm_num) (by norm_num : (1 : ℝ) / 2 < 5 / 8) hmono
  refine ⟨fun p => ?_, by rw [hd _ (by norm_num)]; norm_num, hchar, fun p₁ p₂ h => ?_,
    fun q => ?_, by norm_num, by unfold IsPredatoryAT; norm_num, by norm_num, fun q => ?_,
    by norm_num [courProfit], by norm_num [courProfit]⟩
  · rw [hd (5 / 8) (by norm_num)]
    rcases le_or_gt p 1 with hp | hp
    · rw [hd p hp]; nlinarith [sq_nonneg (p - 5 / 8)]
    · unfold bcLinDemand; rw [max_eq_left (by linarith)]; norm_num
  · obtain ⟨-, h1, h2⟩ := (hchar p₁ p₂).1 h
    rw [hd _ (by norm_num), hd _ (by linarith)]
    unfold IsPredatoryAT
    constructor <;> [linarith; exact not_lt.2 h1]
  · unfold courProfit; nlinarith [sq_nonneg (q - 3 / 8)]
  · unfold courProfit; nlinarith [sq_nonneg (q - 1 / 8)]

end TIO.EntryAccommodationExit
