/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.SingleAgent
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Selling procedures and the revelation principle for one buyer

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (pp. 8-10).

The seller commits to a game and to her own strategy in it; each terminal history carries a
probability distribution over `{0, 1} × ℝ` (does the buyer get the good, what does he pay). The
buyer then faces a decision problem.

* `Lottery`: a distribution on `Bool × ℝ` with integrable payment. `Lottery.utility_eq`: the
  expected utility of type `θ` is `θ` times the probability of getting the good minus the expected
  payment, so only these two numbers matter.
* `SellingProcedure S`: the reduced form of a mechanism in which the buyer has the strategy set `S`.
* `SellingProcedure.randomise`: the buyer may also randomise over his strategies.
* `DynamicProcedure`: a game tree with finitely many stages, a chance move (which includes the
  seller's randomisation), observed signals and actions; `DynamicProcedure.toProcedure` is its
  reduced form.
* `proposition_2_1`: the revelation principle for every selling procedure and every set of types;
  `proposition_2_1_randomised` and `proposition_2_1_dynamic` for the last two constructions.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The outcome attached to a terminal history (Börgers, p. 8): a probability distribution over
`{0, 1} × ℝ`. The first component says whether the buyer gets the good, the second is his payment,
which has to be integrable for expected utility to exist. -/
structure Lottery where
  law : Measure (Bool × ℝ)
  prob : IsProbabilityMeasure law
  integrable_pay : Integrable (fun z : Bool × ℝ => z.2) law

namespace Lottery

/-- The probability that the buyer gets the good. -/
noncomputable def win (L : Lottery) : ℝ := L.law.real {z | z.1 = true}

/-- The expected payment. -/
noncomputable def pay (L : Lottery) : ℝ := ∫ z, z.2 ∂L.law

theorem win_mem (L : Lottery) : L.win ∈ Set.Icc (0 : ℝ) 1 := by
  have := L.prob
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Börgers, pp. 6 and 9: with utility `θ - p` from buying at the price `p` and `-p` from paying `p`
without getting the good, the expected utility from a lottery depends on the probability of getting
the good and on the expected payment only. -/
theorem utility_eq (L : Lottery) (θ : ℝ) :
    ∫ z, ((if z.1 = true then θ else 0) - z.2) ∂L.law = θ * L.win - L.pay := by
  have := L.prob
  have hs : MeasurableSet {z : Bool × ℝ | z.1 = true} := measurable_fst (measurableSet_singleton _)
  have e : (fun z : Bool × ℝ => if z.1 = true then θ else 0) =
      {z : Bool × ℝ | z.1 = true}.indicator fun _ => θ := by
    funext z
    by_cases h : z.1 = true <;> simp [h]
  have hi : Integrable (fun z : Bool × ℝ => if z.1 = true then θ else 0) L.law := by
    rw [e]
    exact (integrable_const θ).indicator hs
  rw [integral_sub hi L.integrable_pay, e, integral_indicator_const _ hs, smul_eq_mul, mul_comm]
  rfl

/-- The sure outcome: the good is transferred iff `b`, and the payment is `p`. -/
noncomputable def sure (b : Bool) (p : ℝ) : Lottery where
  law := Measure.dirac (b, p)
  prob := inferInstance
  integrable_pay := integrable_dirac (by simp)

theorem sure_win (b : Bool) (p : ℝ) : (sure b p).win = if b = true then 1 else 0 := by
  have hs : MeasurableSet {z : Bool × ℝ | z.1 = true} := measurable_fst (measurableSet_singleton _)
  cases b <;> simp [win, sure, measureReal_def, Measure.dirac_apply' _ hs]

theorem sure_pay (b : Bool) (p : ℝ) : (sure b p).pay = p := by simp [pay, sure]

end Lottery

/-- The reduced form of a mechanism (Börgers, pp. 8-9). The seller has committed to a game and to
her strategy; `S` is the set of the buyer's strategies, `win s` the probability that he gets the
good and `pay s` his expected payment if he plays `s`. -/
structure SellingProcedure (S : Type*) where
  win : S → ℝ
  pay : S → ℝ
  win_mem : ∀ s, win s ∈ Set.Icc (0 : ℝ) 1

namespace SellingProcedure

variable {S : Type*} (P : SellingProcedure S)

/-- The reduced form of a game whose strategies lead to lotteries over outcomes. -/
noncomputable def ofLotteries (L : S → Lottery) : SellingProcedure S where
  win s := (L s).win
  pay s := (L s).pay
  win_mem s := (L s).win_mem

/-- The expected utility of type `θ` from the strategy `s`. -/
def payoff (θ : ℝ) (s : S) : ℝ := θ * P.win s - P.pay s

/-- The strategy `s` maximises the expected utility of type `θ`. -/
def IsBest (θ : ℝ) (s : S) : Prop := ∀ s', P.payoff θ s' ≤ P.payoff θ s

/-- The buyer's randomised strategies: probability measures on `S` for which the probability of
getting the good and the expected payment exist. -/
abbrev Mixed [MeasurableSpace S] : Type _ :=
  {m : Measure S // IsProbabilityMeasure m ∧ Integrable P.win m ∧ Integrable P.pay m}

/-- The procedure in which the buyer may randomise over the strategies of `P`. -/
noncomputable def randomise [MeasurableSpace S] : SellingProcedure P.Mixed where
  win m := ∫ s, P.win s ∂m.1
  pay m := ∫ s, P.pay s ∂m.1
  win_mem m := by
    have := m.2.1
    refine ⟨integral_nonneg fun s => (P.win_mem s).1, ?_⟩
    have := integral_mono m.2.2.1 (integrable_const (1 : ℝ)) fun s => (P.win_mem s).2
    simpa using this

/-- Randomisation does not help the buyer: a best pure strategy is as good as any randomised
strategy. -/
theorem IsBest.randomise_le [MeasurableSpace S] {P : SellingProcedure S} {θ : ℝ} {s : S}
    (h : P.IsBest θ s) (m : P.Mixed) : P.randomise.payoff θ m ≤ P.payoff θ s := by
  have := m.2.1
  have h1 : P.randomise.payoff θ m = ∫ s', P.payoff θ s' ∂m.1 := by
    unfold payoff randomise
    rw [integral_sub (m.2.2.1.const_mul θ) m.2.2.2, integral_const_mul]
  rw [h1]
  have h2 : Integrable (fun s' => P.payoff θ s') m.1 := (m.2.2.1.const_mul θ).sub m.2.2.2
  refine (integral_mono h2 (integrable_const (P.payoff θ s)) h).trans ?_
  simp

end SellingProcedure

/-- A direct mechanism as a selling procedure: the buyer's strategies are the reports in `T`. -/
def DirectMechanism.procedure (K : DirectMechanism) {T : Set ℝ} (hK : K.IsUnitAlloc T) :
    SellingProcedure T where
  win r := K.q r
  pay r := K.t r
  win_mem r := hK r r.2

/-- **Definition 2.2** (Börgers, pp. 10-11): incentive compatibility says that telling the truth is
an optimal strategy in the direct mechanism, for every type. -/
theorem DirectMechanism.isIC_iff_isBest {K : DirectMechanism} {T : Set ℝ} (hK : K.IsUnitAlloc T) :
    K.IsIC T ↔ ∀ θ (hθ : θ ∈ T), (K.procedure hK).IsBest θ ⟨θ, hθ⟩ :=
  ⟨fun h θ hθ r => h θ hθ r r.2, fun h θ hθ r hr => h θ hθ ⟨r, hr⟩⟩

/-- **Proposition 2.1 (Revelation Principle)** (Börgers, pp. 9-10). For every mechanism and every
optimal strategy `σ` of the buyer there is a direct mechanism in which telling the truth is optimal
for every type, and in which every type gets the good with the same probability and makes the same
expected payment as under `σ`. The set `T` of types is arbitrary. -/
theorem proposition_2_1 {S : Type*} (P : SellingProcedure S) (T : Set ℝ) (σ : ℝ → S)
    (hσ : ∀ θ ∈ T, P.IsBest θ (σ θ)) :
    ∃ (K : DirectMechanism) (hK : K.IsUnitAlloc T),
      (∀ θ (hθ : θ ∈ T), (K.procedure hK).IsBest θ ⟨θ, hθ⟩) ∧
        ∀ θ ∈ T, K.q θ = P.win (σ θ) ∧ K.t θ = P.pay (σ θ) :=
  ⟨⟨fun θ => P.win (σ θ), fun θ => P.pay (σ θ)⟩, fun θ _ => P.win_mem (σ θ),
    fun θ hθ r => hσ θ hθ (σ r), fun _ _ => ⟨rfl, rfl⟩⟩

/-- **Proposition 2.1 with randomising buyers** (Börgers, pp. 9-10). The optimal strategy `σ` may be
a randomisation for every type; `q` and `t` are the probability of getting the good and the
expected payment under it. -/
theorem proposition_2_1_randomised {S : Type*} [MeasurableSpace S] (P : SellingProcedure S)
    (T : Set ℝ) (σ : ℝ → P.Mixed) (hσ : ∀ θ ∈ T, P.randomise.IsBest θ (σ θ)) :
    ∃ (K : DirectMechanism) (hK : K.IsUnitAlloc T),
      (∀ θ (hθ : θ ∈ T), (K.procedure hK).IsBest θ ⟨θ, hθ⟩) ∧
        ∀ θ ∈ T, K.q θ = ∫ s, P.win s ∂(σ θ).1 ∧ K.t θ = ∫ s, P.pay s ∂(σ θ).1 :=
  proposition_2_1 P.randomise T σ hσ

/-! ### Games with several stages -/

/-- A game tree with `horizon` stages after the seller has committed to her strategy (Börgers,
pp. 8-9). A chance move `ω` with law `P` collects all moves of nature and all randomisation by the
seller. A history is the list of past signals and actions. At each stage the buyer observes a
signal, which depends on the history and on `ω`, and chooses an action. Each terminal history
carries a lottery over outcomes. -/
structure DynamicProcedure (Ω X A : Type*) [MeasurableSpace Ω] where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  horizon : ℕ
  signal : List (X × A) → Ω → X
  outcome : List (X × A) → Ω → Lottery

namespace DynamicProcedure

variable {Ω X A : Type*} [MeasurableSpace Ω] (G : DynamicProcedure Ω X A)

/-- The history after `n` stages when the buyer plays `s` and chance chooses `ω`. A strategy selects
an action for every history and every current signal. -/
def history (s : List (X × A) → X → A) (ω : Ω) : ℕ → List (X × A)
  | 0 => []
  | n + 1 => history s ω n ++
      [(G.signal (history s ω n) ω, s (history s ω n) (G.signal (history s ω n) ω))]

/-- The lottery reached by the strategy `s` when chance chooses `ω`. -/
def reached (s : List (X × A) → X → A) (ω : Ω) : Lottery :=
  G.outcome (G.history s ω G.horizon) ω

/-- The strategies of the buyer for which his expected utility exists. -/
abbrev Strategy : Type _ :=
  {s : List (X × A) → X → A // AEStronglyMeasurable (fun ω => (G.reached s ω).win) G.P ∧
    Integrable (fun ω => (G.reached s ω).pay) G.P}

/-- The reduced form of the game: the probability of getting the good and the expected payment as
functions of the buyer's strategy. -/
noncomputable def toProcedure : SellingProcedure G.Strategy where
  win s := ∫ ω, (G.reached s.1 ω).win ∂G.P
  pay s := ∫ ω, (G.reached s.1 ω).pay ∂G.P
  win_mem s := by
    have := G.prob
    have hi : Integrable (fun ω => (G.reached s.1 ω).win) G.P :=
      Integrable.of_bound s.2.1 1 (Filter.Eventually.of_forall fun ω => by
        have := (G.reached s.1 ω).win_mem
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]
        exact this.2)
    refine ⟨integral_nonneg fun ω => (G.reached s.1 ω).win_mem.1, ?_⟩
    have := integral_mono hi (integrable_const (1 : ℝ)) fun ω => (G.reached s.1 ω).win_mem.2
    simpa using this

end DynamicProcedure

/-- **Proposition 2.1 for games with several stages** (Börgers, pp. 9-10). -/
theorem proposition_2_1_dynamic {Ω X A : Type*} [MeasurableSpace Ω] (G : DynamicProcedure Ω X A)
    (T : Set ℝ) (σ : ℝ → G.Strategy) (hσ : ∀ θ ∈ T, G.toProcedure.IsBest θ (σ θ)) :
    ∃ (K : DirectMechanism) (hK : K.IsUnitAlloc T),
      (∀ θ (hθ : θ ∈ T), (K.procedure hK).IsBest θ ⟨θ, hθ⟩) ∧
        ∀ θ ∈ T, K.q θ = ∫ ω, (G.reached (σ θ).1 ω).win ∂G.P ∧
          K.t θ = ∫ ω, (G.reached (σ θ).1 ω).pay ∂G.P :=
  proposition_2_1 G.toProcedure T σ hσ

/-- **Lemma 2.3 for indirect mechanisms** (Börgers, p. 13). Two mechanisms which, once the buyer
optimises, lead to the same `q` and the same utility of the lowest type give every type the same
expected utility. -/
theorem claim_2_2_payoff_equivalence_indirect {S₁ S₂ : Type*} (P₁ : SellingProcedure S₁)
    (P₂ : SellingProcedure S₂) {lo hi : ℝ} {σ₁ : ℝ → S₁} {σ₂ : ℝ → S₂}
    (h₁ : ∀ θ ∈ Set.Icc lo hi, P₁.IsBest θ (σ₁ θ)) (h₂ : ∀ θ ∈ Set.Icc lo hi, P₂.IsBest θ (σ₂ θ))
    (hq : ∀ θ ∈ Set.Icc lo hi, P₁.win (σ₁ θ) = P₂.win (σ₂ θ))
    (hu : P₁.payoff lo (σ₁ lo) = P₂.payoff lo (σ₂ lo)) :
    ∀ θ ∈ Set.Icc lo hi, P₁.payoff θ (σ₁ θ) = P₂.payoff θ (σ₂ θ) :=
  claim_2_2_same_payoffs (K₁ := ⟨fun θ => P₁.win (σ₁ θ), fun θ => P₁.pay (σ₁ θ)⟩)
    (K₂ := ⟨fun θ => P₂.win (σ₂ θ), fun θ => P₂.pay (σ₂ θ)⟩)
    (fun θ hθ r _ => h₁ θ hθ (σ₁ r)) (fun θ hθ r _ => h₂ θ hθ (σ₂ r)) hq hu

/-- **Lemma 2.4 for indirect mechanisms** (Börgers, p. 13). Two mechanisms which, once the buyer
optimises, lead to the same `q` and the same expected payment of the lowest type lead to the same
expected payment of every type, and so to the same expected revenue for every distribution `m` of
types on `[lo, hi]`. -/
theorem claim_2_2_revenue_equivalence_indirect {S₁ S₂ : Type*} (P₁ : SellingProcedure S₁)
    (P₂ : SellingProcedure S₂) {lo hi : ℝ} {σ₁ : ℝ → S₁} {σ₂ : ℝ → S₂}
    (h₁ : ∀ θ ∈ Set.Icc lo hi, P₁.IsBest θ (σ₁ θ)) (h₂ : ∀ θ ∈ Set.Icc lo hi, P₂.IsBest θ (σ₂ θ))
    (hq : ∀ θ ∈ Set.Icc lo hi, P₁.win (σ₁ θ) = P₂.win (σ₂ θ))
    (ht : P₁.pay (σ₁ lo) = P₂.pay (σ₂ lo)) :
    (∀ θ ∈ Set.Icc lo hi, P₁.pay (σ₁ θ) = P₂.pay (σ₂ θ)) ∧
      ∀ m : Measure ℝ, m (Set.Icc lo hi)ᶜ = 0 →
        ∫ θ, P₁.pay (σ₁ θ) ∂m = ∫ θ, P₂.pay (σ₂ θ) ∂m := by
  have h : ∀ θ ∈ Set.Icc lo hi, P₁.pay (σ₁ θ) = P₂.pay (σ₂ θ) :=
    claim_2_2_same_payments (K₁ := ⟨fun θ => P₁.win (σ₁ θ), fun θ => P₁.pay (σ₁ θ)⟩)
      (K₂ := ⟨fun θ => P₂.win (σ₂ θ), fun θ => P₂.pay (σ₂ θ)⟩)
      (fun θ hθ r _ => h₁ θ hθ (σ₁ r)) (fun θ hθ r _ => h₂ θ hθ (σ₂ r)) hq ht
  refine ⟨h, fun m hm => integral_congr_ae ?_⟩
  filter_upwards [mem_ae_iff.2 hm] with θ hθ using h θ hθ

/-- Börgers, p. 9: without a participation constraint the seller could take any amount `x` from the
buyer, with a game in which he has a single choice, which is then optimal. For `x > 0` every type
ends up with negative utility. -/
theorem claim_2_2_no_participation (x : ℝ) : ∃ P : SellingProcedure Unit,
    (∀ θ, P.IsBest θ ()) ∧ P.win () = 0 ∧ P.pay () = x ∧ (0 < x → ∀ θ, P.payoff θ () < 0) :=
  ⟨⟨fun _ => 0, fun _ => x, fun _ => by simp⟩, fun _ _ => le_rfl, rfl, rfl,
    fun hx θ => by simpa [SellingProcedure.payoff] using hx⟩

end Borgers.Screening
