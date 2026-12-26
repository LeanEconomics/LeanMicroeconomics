import KrishnaMechanismDesign.RevelationPrinciple
import KrishnaEnglishEfficiency.Valuations
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import KrishnaEnglishEfficiency.SecondPriceAuction
import KrishnaEnglishEfficiency.ValuationExamples
import Mathlib.Analysis.Calculus.Deriv.Slope
import KrishnaEnglishEfficiency.BreakEvenStrategies
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mechanisms with interdependent values and the revelation principle

Krishna, *Auction Theory*, Chapter 10, pp. 145-147.

A mechanism is `Krishna.MechanismDesign.Mechanism B` of Chapter 5: an allocation rule and a payment
rule for arbitrary message sets `B i`. Here buyer `i` has a signal in an arbitrary set `X i`, and
his value `v i x` depends on all signals. A direct mechanism is a `Mechanism X`.

* `outcomePayoff`: a buyer's expected payoff (over the draw of the winner) at given messages and
  signals.
* `IsExPostEq`: at every profile of signals no message does better than the strategy's.
  `mechanismGame` is the game of incomplete information of Appendix F, for any joint distribution
  of the signals, and `isExPostEq_iff_noRegret` relates the two.
* `EfficientRule`: the object is always sold, and only to buyers with a maximal value;
  `efficientRule_iff_welfare` shows that this means maximal total value.
* `revelation_bayesian` and `revelation_exPost`: the revelation principle (pp. 145 and 147).
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} {X B : ι → Type*}

/-- The expected payoff of buyer `i` when the messages are `b` and the signals are `x`: he gets the
object, worth `v_i(x)` to him, with probability `alloc b i`, and pays `pay b i` in expectation. -/
def outcomePayoff (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (i : ι) (b : ∀ j, B j)
    (x : ∀ j, X j) : ℝ :=
  Γ.alloc b i * v i x - Γ.pay b i

/-- The direct mechanism that computes the messages `β(x)` for the buyers (Krishna, p. 145): it asks
for the signals and has the outcomes of the original mechanism. -/
def directOf (Γ : Mechanism B) (β : ∀ i, X i → B i) : Mechanism X where
  alloc x := Γ.alloc (playAt β x)
  pay x := Γ.pay (playAt β x)

/-- The truthful strategies in a direct mechanism. -/
def truthful (X : ι → Type*) : ∀ i, X i → X i := fun _ x => x

theorem playAt_truthful (x : ∀ j, X j) : playAt (truthful X) x = x := rfl

/-- The set `Δ` of probability distributions over the buyers (Krishna, p. 145). -/
def lotteries (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {a | (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1}

/-- **Efficient allocation rule**. At every profile of signals `Q(x)` is a probability distribution
over the buyers (an element of `Δ`), and only buyers whose value is maximal have a chance to get
the object. -/
def EfficientRule [Fintype ι] (v : ι → (∀ j, X j) → ℝ) (Q : (∀ j, X j) → ι → ℝ) : Prop :=
  ∀ x, Q x ∈ lotteries ι ∧ ∀ i, 0 < Q x i → ∀ k, v k x ≤ v i x

/-- Under an efficient rule a buyer whose value exceeds all others gets the object for sure. -/
theorem EfficientRule.eq_one [Fintype ι] {v : ι → (∀ j, X j) → ℝ} {Q : (∀ j, X j) → ι → ℝ}
    (h : EfficientRule v Q) {x : ∀ j, X j} {i : ι} (hi : ∀ k, k ≠ i → v k x < v i x) :
    Q x i = 1 := by
  rw [← (h x).1.2]
  refine (Finset.sum_eq_single i (fun k _ hk => ?_) fun hn => absurd (Finset.mem_univ i) hn).symm
  by_contra hne
  have := (h x).2 k (lt_of_le_of_ne ((h x).1.1 k) (Ne.symm hne)) i
  exact absurd (hi k hk) (not_lt.2 this)

/-- No buyer gets the object with a probability above one. -/
theorem EfficientRule.le_one [Fintype ι] {v : ι → (∀ j, X j) → ℝ} {Q : (∀ j, X j) → ι → ℝ}
    (h : EfficientRule v Q) (x : ∀ j, X j) (i : ι) : Q x i ≤ 1 :=
  (h x).1.2 ▸ Finset.single_le_sum (fun k _ => (h x).1.1 k) (Finset.mem_univ i)

/-- Under an efficient rule a buyer whose value is below another one does not get the object. -/
theorem EfficientRule.eq_zero [Fintype ι] {v : ι → (∀ j, X j) → ℝ} {Q : (∀ j, X j) → ι → ℝ}
    (h : EfficientRule v Q) {x : ∀ j, X j} {i k : ι} (hk : v i x < v k x) : Q x i = 0 := by
  by_contra hne
  exact absurd ((h x).2 i (lt_of_le_of_ne ((h x).1.1 i) (Ne.symm hne)) k) (not_le.2 hk)

/-- A rule with values in `Δ` is efficient if and only if at every profile the expected value of the
object to the buyer who gets it is as high as under any other distribution over the buyers. -/
theorem efficientRule_iff_welfare [Fintype ι] {v : ι → (∀ j, X j) → ℝ}
    {Q : (∀ j, X j) → ι → ℝ} (hQ : ∀ x, Q x ∈ lotteries ι) :
    EfficientRule v Q ↔ ∀ x, ∀ a ∈ lotteries ι, ∑ i, a i * v i x ≤ ∑ i, Q x i * v i x := by
  classical
  constructor
  · intro h x a ha
    have hne : ∃ i, 0 < Q x i := by
      by_contra hc
      push Not at hc
      have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hc i
      rw [(hQ x).2] at this
      linarith
    obtain ⟨m, hm⟩ := hne
    have hmax := (h x).2 m hm
    have h1 : ∀ i, Q x i * v i x = Q x i * v m x := by
      intro i
      rcases ((hQ x).1 i).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · rw [le_antisymm (hmax i) ((h x).2 i h0 m)]
    calc ∑ i, a i * v i x ≤ ∑ i, a i * v m x :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax i) (ha.1 i)
      _ = ∑ i, Q x i * v i x := by
          rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, ← Finset.sum_mul, ha.2,
            (hQ x).2]
  · intro h x
    refine ⟨hQ x, fun i hi k => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hik : i ≠ k := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    -- move the probability of `i` to `k`
    have hs : ∀ g : ι → ℝ, ∑ j, (Q x j + (if j = k then Q x i else 0) -
        if j = i then Q x i else 0) * g j = ∑ j, Q x j * g j + Q x i * g k - Q x i * g i := by
      intro g
      simp [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmem : (fun j => Q x j + (if j = k then Q x i else 0) - if j = i then Q x i else 0) ∈
        lotteries ι := by
      constructor
      · intro j
        have h0 := (hQ x).1 j
        by_cases h1 : j = i
        · subst h1; simp [hik]
        · by_cases h2 : j = k
          · subst h2; simp only [h1, ↓reduceIte]; linarith
          · simp only [h1, h2, ↓reduceIte]; linarith
      · have := hs fun _ => 1
        simp only [mul_one] at this
        rw [this, (hQ x).2]; ring
    have := h x _ hmem
    rw [hs] at this
    nlinarith

variable [DecidableEq ι]

/-- **Ex post equilibrium** of a mechanism (Krishna, p. 147): at every profile of signals, even if
the buyers knew all signals, no buyer gains from another message while the others follow `β`. -/
def IsExPostEq (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i) : Prop :=
  ∀ x i, ∀ b : B i, outcomePayoff Γ v i (Function.update (playAt β x) i b) x ≤
    outcomePayoff Γ v i (playAt β x) x

omit [DecidableEq ι] in
/-- Truth-telling in the direct mechanism has the payoffs of the original equilibrium. -/
theorem directOf_payoff (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i) (i : ι)
    (z x : ∀ j, X j) :
    outcomePayoff (directOf Γ β) v i z x = outcomePayoff Γ v i (playAt β z) x := rfl

/-- Reporting `z` to the direct mechanism is sending the message `β_i(z)`. -/
theorem playAt_update_signal (β : ∀ i, X i → B i) (x : ∀ j, X j) (i : ι) (z : X i) :
    playAt β (Function.update x i z) = Function.update (playAt β x) i (β i z) := by
  funext j
  by_cases h : j = i
  · subst h; simp [playAt]
  · simp [playAt, h]

/-- **The revelation principle for ex post equilibria** (Krishna, p. 147). If `β` is an ex post
equilibrium of a mechanism, then truth-telling is an ex post equilibrium of the direct mechanism
with the same outcomes. -/
theorem revelation_exPost {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (h : IsExPostEq Γ v β) :
    ∃ K : Mechanism X, IsExPostEq K v (truthful X) ∧
      ∀ x, K.alloc x = Γ.alloc (playAt β x) ∧ K.pay x = Γ.pay (playAt β x) := by
  refine ⟨directOf Γ β, fun x i z => ?_, fun x => ⟨rfl, rfl⟩⟩
  rw [playAt_truthful, directOf_payoff, directOf_payoff, playAt_update_signal]
  exact h x i (β i z)

/-! ### The game of incomplete information -/

variable [∀ i, MeasurableSpace (X i)]

/-- A mechanism as a game of incomplete information (Appendix F) when the signals have the joint
distribution and the conditional distributions `S`. The signals may be correlated in any way; in
particular they may be affiliated. -/
def mechanismGame (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (S : SignalStructure X) :
    IncompleteGame B X where
  signals := S
  payoff i b x := outcomePayoff Γ v i b x

/-- **The revelation principle** (Krishna, p. 145): Proposition 5.1 for interdependent values and
signals with any joint distribution. For every equilibrium `β` of a mechanism there is a direct
mechanism in which (1) truth-telling is an equilibrium and (2) the outcome at every profile of
signals is that of `β`. Interim payoffs also agree. -/
theorem revelation_bayesian {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {S : SignalStructure X}
    {β : ∀ i, X i → B i} (h : (mechanismGame Γ v S).IsBNE β) :
    ∃ K : Mechanism X, (mechanismGame K v S).IsBNE (truthful X) ∧
      (∀ x, K.alloc x = Γ.alloc (playAt β x) ∧ K.pay x = Γ.pay (playAt β x)) ∧
      ∀ i t, (mechanismGame K v S).interim (truthful X) i t t =
        (mechanismGame Γ v S).interim β i t (β i t) := by
  have key : ∀ i t z, (mechanismGame (directOf Γ β) v S).interim (truthful X) i t z =
      (mechanismGame Γ v S).interim β i t (β i z) := by
    intro i t z
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change outcomePayoff (directOf Γ β) v i (Function.update (playAt (truthful X) x) i z) x =
      outcomePayoff Γ v i (Function.update (playAt β x) i (β i z)) x
    rw [playAt_truthful, directOf_payoff, playAt_update_signal]
  refine ⟨directOf Γ β, fun i t z => ?_, fun x => ⟨rfl, rfl⟩, fun i t => key i t t⟩
  rw [key]
  exact (h i t (β i z)).trans (key i t t).ge

/-- An ex post equilibrium is a strategy profile without regret in the sense of Appendix F, whatever
the distribution of the signals. -/
theorem isExPostEq_iff_noRegret (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i)
    (S : SignalStructure X) : IsExPostEq Γ v β ↔ (mechanismGame Γ v S).NoRegret β :=
  ⟨fun h i x b => h x i b, fun h x i b => h i x b⟩

/-- An ex post equilibrium is a Bayesian-Nash equilibrium for every distribution of the signals for
which interim payoffs exist. -/
theorem IsExPostEq.isExPost {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (h : IsExPostEq Γ v β) (S : SignalStructure X)
    (hint : (mechanismGame Γ v S).InterimIntegrable β) : (mechanismGame Γ v S).IsExPost β :=
  ((isExPostEq_iff_noRegret Γ v β S).1 h).isExPost hint

/-- With private values, truth-telling is an ex post equilibrium of a direct mechanism only if it is
optimal whatever the others report. -/
theorem IsExPostEq.isAlwaysOptimal {K : Mechanism X} {v : ι → (∀ j, X j) → ℝ}
    (hv : ∀ i x y, x i = y i → v i x = v i y) (h : IsExPostEq K v (truthful X))
    (S : SignalStructure X) (i : ι) :
    (mechanismGame K v S).IsAlwaysOptimal i (truthful X i) := by
  intro x a b
  have h1 := h (Function.update a i (x i)) i b
  rw [playAt_truthful, Function.update_idem] at h1
  have h2 : v i (Function.update a i (x i)) = v i x := hv i _ _ (by simp)
  simp only [outcomePayoff, h2] at h1
  exact h1

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 10.1: no efficient mechanism

Krishna, *Auction Theory*, pp. 146-147. Buyer 1's signal lies in `[0, 2]`, and the values are
`v_1 = x_1`, `v_2 = x_1^2`. (Buyers 1 and 2 are `0` and `1` here.) Buyer 2's signal `x_2 ∈ [0, w]`
is irrelevant for both values; the case `w = 0`, that is `ω 1 = 0`, is the book's
constant signal.

* `example_10_1`: no mechanism, with any message sets and any treatment of ties, has an efficient
  ex post equilibrium.
* `example_10_1_bayesian`: with a constant signal of buyer 2 there is no efficient Bayesian-Nash
  equilibrium either; `example_10_1_independent` extends this to signals of buyer 2 about which
  buyer 1's beliefs do not depend on `x_1`.
* `example_10_1_correlated`: the book assumes a constant signal "without loss". For Bayesian-Nash
  equilibria this does lose something: if buyer 2 knows buyer 1's signal, there is an efficient
  mechanism.
-/

namespace Krishna.InterdependentMechanisms

open MeasureTheory Krishna.Foundations Krishna.MechanismDesign

/-- The signal sets `[0, ω_1]` and `[0, ω_2]`. In Example 10.1 `ω_1 = 2`. -/
abbrev exampleSignal (ω : Fin 2 → ℝ) (i : Fin 2) : Type := Set.Icc (0 : ℝ) (ω i)

/-- The values of Example 10.1 as functions of real signals: `v_1 = x_1` and `v_2 = x_1^2`. -/
def exampleValue (i : Fin 2) (x : Fin 2 → ℝ) : ℝ := if i = 0 then x 0 else x 0 ^ 2

/-- The values of Example 10.1 on the signal sets. -/
def exampleValueOn (ω : Fin 2 → ℝ) (i : Fin 2) (x : ∀ j, exampleSignal ω j) : ℝ :=
  exampleValue i fun j => (x j : ℝ)

/-- The partial derivatives of the values of Example 10.1. -/
def exampleDeriv (i j : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if j = 0 then (if i = 0 then 1 else 2 * x 0) else 0

/-- `exampleDeriv` consists of the partial derivatives of the values. -/
theorem exampleDeriv_spec (i j : Fin 2) (x : Fin 2 → ℝ) :
    HasDerivAt (fun t => exampleValue i (Function.update x j t)) (exampleDeriv i j x) (x j) := by
  fin_cases i <;> fin_cases j
  · simpa [exampleValue, exampleDeriv] using hasDerivAt_id' (x 0)
  · simpa [exampleValue, exampleDeriv] using hasDerivAt_const (x 1) (x 0)
  · simpa [exampleValue, exampleDeriv] using hasDerivAt_pow 2 (x 0)
  · simpa [exampleValue, exampleDeriv] using hasDerivAt_const (x 1) (x 0 ^ 2)

/-- **Example 10.1** (Krishna, p. 146): the values do not satisfy the single crossing condition. At
`x_1 = 1` they are equal, but `∂v_1/∂x_1 < ∂v_2/∂x_1`. -/
theorem example_10_1_not_singleCrossing {ω : Fin 2 → ℝ} (hω : ω 0 = 2)
    (hω' : 0 ≤ ω 1) :
    ¬ EnglishEfficiency.SingleCrossingOn (Set.Icc 0 ω) exampleValue exampleDeriv := by
  intro h
  have := h 1 0 (by decide) ![1, 0] (by
    constructor <;> intro i <;> fin_cases i <;> simp [hω, hω']) (fun k => by
      fin_cases k <;> simp [exampleValue]) (fun k => by fin_cases k <;> simp [exampleValue])
  simp [exampleDeriv] at this

/-- **Example 10.1** (Krishna, p. 146): buyer 1 has the higher value at positive signals `x_1` if
and only if `x_1 < 1`. (At `x_1 = 0` both values are `0`.) -/
theorem example_10_1_values {x : Fin 2 → ℝ} (h0 : 0 < x 0) :
    (exampleValue 1 x < exampleValue 0 x ↔ x 0 < 1) ∧
      (exampleValue 0 x < exampleValue 1 x ↔ 1 < x 0) := by
  simp only [exampleValue, one_ne_zero, ↓reduceIte]
  constructor <;> constructor <;> intro h <;> nlinarith

/-- The profile with the signals `s` and `t`. -/
def exampleProfile {ω : Fin 2 → ℝ} (s : exampleSignal ω 0) (t : exampleSignal ω 1) :
    ∀ j, exampleSignal ω j :=
  Fin.cons (α := exampleSignal ω) s (Fin.cons (α := fun j : Fin 1 => exampleSignal ω j.succ) t
    fun k => k.elim0)

theorem exampleProfile_zero {ω : Fin 2 → ℝ} (s : exampleSignal ω 0) (t : exampleSignal ω 1) :
    exampleProfile s t 0 = s := rfl

theorem exampleProfile_one {ω : Fin 2 → ℝ} (s : exampleSignal ω 0) (t : exampleSignal ω 1) :
    exampleProfile s t 1 = t := rfl

/-- In an efficient rule buyer 1 gets the object for sure at `0 < x_1 < 1` and never at
`x_1 > 1`. -/
theorem example_10_1_alloc {ω : Fin 2 → ℝ} {Q : (∀ j, exampleSignal ω j) → Fin 2 → ℝ}
    (h : EfficientRule (exampleValueOn ω) Q) (x : ∀ j, exampleSignal ω j)
    (h0 : 0 < (x 0 : ℝ)) :
    ((x 0 : ℝ) < 1 → Q x 0 = 1) ∧ (1 < (x 0 : ℝ) → Q x 0 = 0) := by
  have hv := example_10_1_values (x := fun j => (x j : ℝ)) h0
  refine ⟨fun h1 => h.eq_one fun k hk => ?_, fun h1 => h.eq_zero (k := 1) (hv.2.2 h1)⟩
  fin_cases k
  · exact absurd rfl hk
  · exact hv.1.2 h1

/-- A message of buyer 1 that some signal sends leads to the profile with that signal. -/
theorem example_10_1_update {ω : Fin 2 → ℝ} {B : Fin 2 → Type*} (β : ∀ i, exampleSignal ω i → B i)
    (x : ∀ j, exampleSignal ω j) (s : exampleSignal ω 0) :
    Function.update (playAt β x) 0 (β 0 s) = playAt β (exampleProfile s (x 1)) := by
  funext j
  fin_cases j <;> rfl

/-- The incentive constraints of Example 10.1 (Krishna, pp. 146-147) contradict each other: `m_y`
and `m_z` are the payments of the signals `y = 1/2` and `z = 3/2`. -/
theorem example_10_1_constraints {ω : Fin 2 → ℝ} (hω : ω 0 = 2)
    {B : Fin 2 → Type*} {Γ : Mechanism B}
    {β : ∀ i, exampleSignal ω i → B i}
    (he : EfficientRule (exampleValueOn ω) fun x => Γ.alloc (playAt β x)) :
    ∃ y z : exampleSignal ω 0, (y : ℝ) < z ∧ ∀ x : ∀ j, exampleSignal ω j,
      outcomePayoff Γ (exampleValueOn ω) 0 (Function.update (playAt β x) 0 (β 0 y)) x =
          (x 0 : ℝ) - Γ.pay (playAt β (exampleProfile y (x 1))) 0 ∧
        outcomePayoff Γ (exampleValueOn ω) 0 (Function.update (playAt β x) 0 (β 0 z)) x =
          0 - Γ.pay (playAt β (exampleProfile z (x 1))) 0 := by
  have hy : (1 / 2 : ℝ) ∈ Set.Icc 0 (ω 0) := by rw [hω]; constructor <;> norm_num
  have hz : (3 / 2 : ℝ) ∈ Set.Icc 0 (ω 0) := by rw [hω]; constructor <;> norm_num
  refine ⟨⟨1 / 2, hy⟩, ⟨3 / 2, hz⟩, by norm_num, fun x => ⟨?_, ?_⟩⟩
  · have := (example_10_1_alloc he (exampleProfile ⟨1 / 2, hy⟩ (x 1))
      (by rw [exampleProfile_zero]; norm_num)).1 (by rw [exampleProfile_zero]; norm_num)
    rw [outcomePayoff, example_10_1_update, this, one_mul]
    rfl
  · have := (example_10_1_alloc he (exampleProfile ⟨3 / 2, hz⟩ (x 1))
      (by rw [exampleProfile_zero]; norm_num)).2 (by rw [exampleProfile_zero]; norm_num)
    rw [outcomePayoff, example_10_1_update, this, zero_mul]

/-- **Example 10.1** (Krishna, p. 146). There is no mechanism that allocates the object efficiently
in an ex post equilibrium: whatever the message sets, the payments, the strategies and the treatment
of the tie at `x_1 = 1`. -/
theorem example_10_1 {ω : Fin 2 → ℝ} (hω : ω 0 = 2) (hω' : 0 ≤ ω 1) {B : Fin 2 → Type*}
    (Γ : Mechanism B)
    (β : ∀ i, exampleSignal ω i → B i) :
    ¬ (IsExPostEq Γ (exampleValueOn ω) β ∧
      EfficientRule (exampleValueOn ω) fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  obtain ⟨y, z, hyz, hc⟩ := example_10_1_constraints hω he
  let t : exampleSignal ω 1 := ⟨0, le_rfl, hω'⟩
  have h1 := h (exampleProfile y t) 0 (β 0 z)
  have h2 := h (exampleProfile z t) 0 (β 0 y)
  rw [← playAt_update_self β 0 (exampleProfile y t), exampleProfile_zero, Function.update_idem,
    (hc _).1, (hc _).2] at h1
  rw [← playAt_update_self β 0 (exampleProfile z t), exampleProfile_zero, Function.update_idem,
    (hc _).1, (hc _).2] at h2
  simp only [exampleProfile_zero, exampleProfile_one] at h1 h2
  linarith

/-- **Example 10.1 for Bayesian-Nash equilibria**, when buyer 1's beliefs about the signal of
buyer 2 do not depend on `x_1` (in particular if the signals are independent). No mechanism has an
efficient equilibrium with measurable payments and finite interim payoffs. -/
theorem example_10_1_independent {ω : Fin 2 → ℝ} (hω : ω 0 = 2) {B : Fin 2 → Type*}
    (Γ : Mechanism B) (β : ∀ i, exampleSignal ω i → B i) (S : SignalStructure (exampleSignal ω))
    (hS : ∀ s s', (S.post 0 s).map (fun x => x 1) = (S.post 0 s').map fun x => x 1)
    (hpay : ∀ s, Measurable fun t => Γ.pay (playAt β (exampleProfile (ω := ω) s t)) 0)
    (hint : (mechanismGame Γ (exampleValueOn ω) S).InterimIntegrable β) :
    ¬ ((mechanismGame Γ (exampleValueOn ω) S).IsBNE β ∧
      EfficientRule (exampleValueOn ω) fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  obtain ⟨y, z, hyz, hc⟩ := example_10_1_constraints hω he
  have hm : Measurable fun x : ∀ j, exampleSignal ω j => x 1 := measurable_pi_apply 1
  -- the interim payoff from the message of a signal `s'`
  have key : ∀ (s s' : exampleSignal ω 0) (c : ℝ),
      (∀ x : ∀ j, exampleSignal ω j, x 0 = s →
        outcomePayoff Γ (exampleValueOn ω) 0 (Function.update (playAt β x) 0 (β 0 s')) x =
          c - Γ.pay (playAt β (exampleProfile s' (x 1))) 0) →
      (mechanismGame Γ (exampleValueOn ω) S).interim β 0 s (β 0 s') =
        c - ∫ t, Γ.pay (playAt β (exampleProfile s' t)) 0 ∂((S.post 0 s).map fun x => x 1) := by
    intro s s' c hx
    have := (S.post_spec 0).markov
    have hae : (mechanismGame Γ (exampleValueOn ω) S).devPayoff β 0 (β 0 s') =ᵐ[S.post 0 s]
        fun x => c - Γ.pay (playAt β (exampleProfile s' (x 1))) 0 := by
      filter_upwards [(S.post_spec 0).own s] with x hx0
      exact hx x hx0
    have hi := (hint 0 s (β 0 s')).congr hae
    have hi' : Integrable (fun x : ∀ j, exampleSignal ω j =>
        Γ.pay (playAt β (exampleProfile s' (x 1))) 0) (S.post 0 s) :=
      ((integrable_const (μ := S.post 0 s) c).sub hi).congr
        (.of_forall fun x => sub_sub_cancel c _)
    refine (integral_congr_ae hae).trans ?_
    change ∫ x, (c - Γ.pay (playAt β (exampleProfile s' (x 1))) 0) ∂(S.post 0 s) = _
    rw [integral_sub (integrable_const c) hi', integral_const, probReal_univ, one_smul,
      integral_map hm.aemeasurable (hpay s').aestronglyMeasurable]
  have h1 := h 0 y (β 0 z)
  have h2 := h 0 z (β 0 y)
  rw [key y z 0 fun x _ => (hc x).2, key y y y fun x hx => by rw [(hc x).1, hx]] at h1
  rw [key z y z fun x hx => by rw [(hc x).1, hx], key z z 0 fun x _ => (hc x).2, hS z y] at h2
  linarith

/-- **Example 10.1 for Bayesian-Nash equilibria** (Krishna, p. 146), with the constant signal of the
book for buyer 2: no mechanism has an efficient equilibrium. -/
theorem example_10_1_bayesian {ω : Fin 2 → ℝ} (hω : ω 0 = 2) (hω' : ω 1 = 0)
    {B : Fin 2 → Type*} (Γ : Mechanism B)
    (β : ∀ i, exampleSignal ω i → B i) (S : SignalStructure (exampleSignal ω)) :
    ¬ ((mechanismGame Γ (exampleValueOn ω) S).IsBNE β ∧
      EfficientRule (exampleValueOn ω) fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  obtain ⟨y, z, hyz, hc⟩ := example_10_1_constraints hω he
  let t : exampleSignal ω 1 := ⟨0, le_rfl, hω'.ge⟩
  have ht : ∀ x : ∀ j, exampleSignal ω j, x 1 = t := fun x =>
    Subtype.ext (le_antisymm ((x 1).2.2.trans hω'.le) (x 1).2.1)
  have key : ∀ (s : exampleSignal ω 0) (b : B 0) (c : ℝ),
      (∀ x : ∀ j, exampleSignal ω j, x 0 = s →
        outcomePayoff Γ (exampleValueOn ω) 0 (Function.update (playAt β x) 0 b) x = c) →
      (mechanismGame Γ (exampleValueOn ω) S).interim β 0 s b = c := by
    intro s b c hx
    have := (S.post_spec 0).markov
    refine (integral_congr_ae (g := fun _ => c) ?_).trans ?_
    · filter_upwards [(S.post_spec 0).own s] with x hx0
      exact hx x hx0
    · rw [integral_const]
      change (S.post 0 s).real _ • c = c
      rw [probReal_univ, one_smul]
  have h1 := h 0 y (β 0 z)
  have h2 := h 0 z (β 0 y)
  rw [key y _ _ fun x _ => by rw [(hc x).2, ht x],
    key y _ _ fun x hx => by rw [(hc x).1, ht x, hx]] at h1
  rw [key z _ _ fun x hx => by rw [(hc x).1, ht x, hx],
    key z _ _ fun x _ => by rw [(hc x).2, ht x]] at h2
  linarith

/-! ### Correlated signals -/

/-- The bounds of the signals when both lie in `[0, 2]`. -/
abbrev sameBounds : Fin 2 → ℝ := fun _ => 2

/-- The profile in which both buyers have the signal of buyer `i`. -/
def commonProfile (i : Fin 2) (t : exampleSignal sameBounds i) (j : Fin 2) :
    exampleSignal sameBounds j :=
  ⟨t, t.2.1, t.2.2⟩

theorem measurable_commonProfile (i : Fin 2) : Measurable (commonProfile i) :=
  measurable_pi_iff.2 fun _ => measurable_subtype_coe.subtype_mk

/-- Signals drawn from `μ` and equal for both buyers. -/
noncomputable def commonSignals (μ : Measure (Set.Icc (0 : ℝ) 2)) [IsProbabilityMeasure μ] :
    SignalStructure (exampleSignal sameBounds) where
  prior := μ.map (commonProfile 0)
  prior_prob := (Measure.isProbabilityMeasure_map_iff
    (measurable_commonProfile 0).aemeasurable).2 ‹_›
  post i := ProbabilityTheory.Kernel.deterministic (commonProfile i) (measurable_commonProfile i)
  post_spec i := by
    refine ⟨inferInstance, fun t => ?_, ?_⟩
    · rw [ProbabilityTheory.Kernel.deterministic_apply]
      exact (ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)).2 rfl
    · have h := Measure.deterministic_comp_eq_map (measurable_commonProfile i)
        (μ := (μ.map (commonProfile 0)).map fun x => x i)
      refine h.trans ?_
      rw [Measure.map_map (measurable_commonProfile i) (measurable_pi_apply i),
        Measure.map_map ((measurable_commonProfile i).comp (measurable_pi_apply i))
          (measurable_commonProfile 0)]
      rfl

open Classical in
/-- The mechanism that allocates by the report of buyer 1 and fines both buyers if their reports
differ. -/
noncomputable def finesMechanism : Mechanism (exampleSignal sameBounds) where
  alloc b i := if ((b 0 : ℝ) ≤ 1 ↔ i = 0) then 1 else 0
  pay b _ := if (b 0 : ℝ) = b 1 then 0 else 100

/-- **The constant signal of buyer 2 in Example 10.1 is not without loss** for Bayesian-Nash
equilibria (Krishna, p. 146: "there is no loss in supposing that it is a constant"). If buyer 2
knows buyer 1's signal, then for every distribution of that signal there is a mechanism with an
efficient equilibrium, although no value depends on buyer 2's signal. -/
theorem example_10_1_correlated (μ : Measure (Set.Icc (0 : ℝ) 2)) [IsProbabilityMeasure μ] :
    (mechanismGame finesMechanism (exampleValueOn sameBounds) (commonSignals μ)).IsBNE
        (truthful (exampleSignal sameBounds)) ∧
      EfficientRule (exampleValueOn sameBounds) finesMechanism.alloc := by
  constructor
  · intro i t b
    have hi : ∀ b,
        (mechanismGame finesMechanism (exampleValueOn sameBounds) (commonSignals μ)).interim
        (truthful (exampleSignal sameBounds)) i t b =
          outcomePayoff finesMechanism (exampleValueOn sameBounds) i
          (Function.update (commonProfile i t) i b) (commonProfile i t) := by
      intro b
      exact integral_dirac _ _
    have h0 := t.2.1
    have h2 : (t : ℝ) ≤ 2 := t.2.2
    have hself : Function.update (commonProfile i t) i t = commonProfile i t :=
      Function.update_eq_self i (commonProfile i t)
    have hv : 0 ≤ exampleValueOn sameBounds i (commonProfile i t) ∧
        exampleValueOn sameBounds i (commonProfile i t) ≤ 4 := by
      change 0 ≤ (if i = 0 then (t : ℝ) else (t : ℝ) ^ 2) ∧
        (if i = 0 then (t : ℝ) else (t : ℝ) ^ 2) ≤ 4
      split_ifs <;> constructor <;> nlinarith
    rw [hi, hi]
    change _ ≤ outcomePayoff finesMechanism (exampleValueOn sameBounds) i
      (Function.update (commonProfile i t) i t) _
    rw [hself]
    have ha : ∀ b, 0 ≤ finesMechanism.alloc b i ∧ finesMechanism.alloc b i ≤ 1 := by
      intro b
      simp only [finesMechanism]
      split_ifs <;> norm_num
    have hr : 0 ≤ outcomePayoff finesMechanism (exampleValueOn sameBounds) i (commonProfile i t)
        (commonProfile i t) := by
      have : finesMechanism.pay (commonProfile i t) i = 0 := by
        simp [finesMechanism, commonProfile]
      rw [outcomePayoff, this, sub_zero]
      exact mul_nonneg (ha _).1 hv.1
    by_cases hb : (b : ℝ) = t
    · have : b = t := Subtype.ext hb
      rw [this, hself]
    · refine le_trans ?_ hr
      have : finesMechanism.pay (Function.update (commonProfile i t) i b) i = 100 := by
        fin_cases i
        · simp only [finesMechanism]
          simp only [Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
            Function.update_of_ne, ite_eq_right_iff]
          exact fun h => absurd h hb
        · simp only [finesMechanism]
          simp only [Fin.mk_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
            Function.update_of_ne, ite_eq_right_iff]
          exact fun h => absurd h.symm hb
      rw [outcomePayoff, this]
      have := ha (Function.update (commonProfile i t) i b)
      nlinarith
  · intro x
    have h0 := (x 0).2.1
    have e0 : exampleValueOn sameBounds 0 x = x 0 := rfl
    have e1 : exampleValueOn sameBounds 1 x = (x 0 : ℝ) ^ 2 := rfl
    by_cases h : (x 0 : ℝ) ≤ 1
    · refine ⟨⟨fun i => ?_, ?_⟩, fun i hi k => ?_⟩
      · simp only [finesMechanism]; split_ifs <;> norm_num
      · simp [finesMechanism, h]
      · have : i = 0 := by
          by_contra hne
          simp [finesMechanism, h, hne] at hi
        subst this
        fin_cases k
        · exact le_rfl
        · change exampleValueOn sameBounds 1 x ≤ exampleValueOn sameBounds 0 x
          rw [e0, e1]; nlinarith
    · refine ⟨⟨fun i => ?_, ?_⟩, fun i hi k => ?_⟩
      · simp only [finesMechanism]; split_ifs <;> norm_num
      · simp [finesMechanism, h]
      · have : i = 1 := by
          by_contra hne
          have : i = 0 := by omega
          simp [finesMechanism, h, this] at hi
        subst this
        rw [not_le] at h
        fin_cases k
        · change exampleValueOn sameBounds 0 x ≤ exampleValueOn sameBounds 1 x
          rw [e0, e1]; nlinarith
        · exact le_rfl

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Prices equal to the value at the smallest winning signal

Krishna, *Auction Theory*, pp. 148-151. The common part of the generalized VCG mechanism with
continuous and with discrete signals.

* `thresholdMechanism v Q`: the allocation rule is `Q`, and a buyer who gets the object pays his
  value at the smallest signal with which he would have a chance to get it, given the signals of the
  others (`pivotalSignal`).
* `threshold_exPost`: truth-telling is an ex post equilibrium, with nonnegative payoffs, if a buyer
  who has a chance to win gets the object *for sure* when his signal is higher.
* `equalShare`: the efficient rule (10.2), which gives the object to each buyer with the highest
  value with equal probability, and `efficientRule_equalShare`.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} {X : ι → Type*} [DecidableEq ι] [∀ i, LinearOrder (X i)]

open Classical in
/-- **The signal `y_i(x_{-i})`** (Krishna, p. 148): the smallest signal with which buyer `i` has a
chance to get the object, given the signals of the others. If there is none, the value does not
matter, because then `i` never gets the object; it is `x_i` by convention. -/
noncomputable def pivotalSignal (Q : (∀ j, X j) → ι → ℝ) (i : ι) (x : ∀ j, X j) : X i :=
  if h : ∃ y, IsLeast {z | 0 < Q (Function.update x i z) i} y then h.choose else x i

/-- Allocate by `Q`, and let a buyer who gets the object pay his value at the smallest winning
signal. -/
noncomputable def thresholdMechanism (v : ι → (∀ j, X j) → ℝ) (Q : (∀ j, X j) → ι → ℝ) :
    Mechanism X where
  alloc := Q
  pay x i := Q x i * v i (Function.update x i (pivotalSignal Q i x))

theorem pivotalSignal_eq {Q : (∀ j, X j) → ι → ℝ} {i : ι} {x : ∀ j, X j} {y : X i}
    (h : IsLeast {z | 0 < Q (Function.update x i z) i} y) : pivotalSignal Q i x = y := by
  have he : ∃ y, IsLeast {z | 0 < Q (Function.update x i z) i} y := ⟨y, h⟩
  simp only [pivotalSignal, he, ↓reduceDIte]
  exact he.choose_spec.unique h

/-- The smallest winning signal does not depend on the buyer's own report, and so neither does the
price (Krishna, p. 149). -/
theorem pivotalSignal_update {Q : (∀ j, X j) → ι → ℝ} {i : ι} {x : ∀ j, X j} {y z : X i}
    (h : IsLeast {z | 0 < Q (Function.update x i z) i} y) :
    pivotalSignal Q i (Function.update x i z) = y :=
  pivotalSignal_eq (by simpa only [Function.update_idem] using h)

/-- The rule `Q` has *sharp thresholds*: `Q` consists of probabilities; the
signals with which a buyer has a chance to win have a smallest element if there are any; and with
any higher signal he wins for sure. -/
structure SharpThresholds (Q : (∀ j, X j) → ι → ℝ) : Prop where
  nonneg : ∀ x i, 0 ≤ Q x i
  le_one : ∀ x i, Q x i ≤ 1
  least : ∀ x i, 0 < Q x i → ∃ y, IsLeast {z | 0 < Q (Function.update x i z) i} y
  raise : ∀ x i z, 0 < Q x i → x i < z → Q (Function.update x i z) i = 1

/-- **The payoff from the report `z`** when the signals are `x` is `Q_i(z, x_{-i})` times the
difference between the value `v_i(x)` and a price that does not depend on the report. -/
theorem threshold_payoff {v : ι → (∀ j, X j) → ℝ} {Q : (∀ j, X j) → ι → ℝ} {x : ∀ j, X j} {i : ι}
    {y : X i} (h : IsLeast {z | 0 < Q (Function.update x i z) i} y) (z : X i) :
    outcomePayoff (thresholdMechanism v Q) v i (Function.update x i z) x =
      Q (Function.update x i z) i * (v i x - v i (Function.update x i y)) := by
  simp only [outcomePayoff, thresholdMechanism, pivotalSignal_update h, Function.update_idem]
  ring

/-- If a buyer cannot win whatever he reports, all his reports give him zero. -/
theorem threshold_payoff_zero {v : ι → (∀ j, X j) → ℝ} {Q : (∀ j, X j) → ι → ℝ} {b x : ∀ j, X j}
    {i : ι} (h : Q b i = 0) : outcomePayoff (thresholdMechanism v Q) v i b x = 0 := by
  simp only [outcomePayoff, thresholdMechanism, h, zero_mul, sub_zero]

/-- **Truth-telling is an ex post equilibrium** of the threshold mechanism, and no buyer ever has a
negative payoff, if values are nondecreasing in the buyers' own signals and `Q` has sharp
thresholds. This is the argument for Proposition 10.1 (Krishna, pp. 149-150). -/
theorem threshold_exPost {v : ι → (∀ j, X j) → ℝ} {Q : (∀ j, X j) → ι → ℝ}
    (hv : ∀ x i, Monotone fun z => v i (Function.update x i z)) (hQ : SharpThresholds Q) :
    IsExPostEq (thresholdMechanism v Q) v (truthful X) ∧
      ∀ x i, 0 ≤ outcomePayoff (thresholdMechanism v Q) v i x x := by
  have hself : ∀ (x : ∀ j, X j) i, Function.update x i (x i) = x := fun x i =>
    Function.update_eq_self i x
  have hle : ∀ x i {z z' : X i}, 0 < Q (Function.update x i z) i → z < z' →
      Q (Function.update x i z') i = 1 := by
    intro x i z z' h hz
    have := hQ.raise (Function.update x i z) i z' h (by simpa using hz)
    rwa [Function.update_idem] at this
  -- compare any report `z` with the truth
  have key : ∀ x i, (∀ z : X i, outcomePayoff (thresholdMechanism v Q) v i (Function.update x i z) x
      ≤ outcomePayoff (thresholdMechanism v Q) v i x x) ∧
        0 ≤ outcomePayoff (thresholdMechanism v Q) v i x x := by
    intro x i
    by_cases hex : ∃ z, 0 < Q (Function.update x i z) i
    · obtain ⟨z₀, hz₀⟩ := hex
      obtain ⟨y, hy⟩ : ∃ y, IsLeast {z | 0 < Q (Function.update x i z) i} y := by
        simpa only [Function.update_idem] using hQ.least _ i hz₀
      have htrue := threshold_payoff (v := v) hy (x i)
      rw [hself] at htrue
      have hmono := hv x i
      rcases lt_trichotomy (x i) y with hlt | heq | hgt
      · -- the true signal is too low to win
        have h0 : Q x i = 0 := by
          by_contra hne
          have : 0 < Q x i := lt_of_le_of_ne (hQ.nonneg x i) (Ne.symm hne)
          rw [← hself x i] at this
          exact absurd (hy.2 this) (not_le.2 hlt)
        rw [htrue, h0, zero_mul]
        refine ⟨fun z => ?_, le_rfl⟩
        rw [threshold_payoff hy]
        have h1 := hmono hlt.le
        simp only [hself] at h1
        exact mul_nonpos_of_nonneg_of_nonpos (hQ.nonneg _ i) (by linarith)
      · have h0 : v i x - v i (Function.update x i y) = 0 := by rw [← heq, hself, sub_self]
        rw [htrue, h0, mul_zero]
        exact ⟨fun z => by rw [threshold_payoff hy, h0, mul_zero], le_rfl⟩
      · have h1 : Q x i = 1 := by
          have := hle x i hy.1 hgt
          rwa [hself] at this
        have h2 := hmono hgt.le
        simp only [hself] at h2
        rw [htrue, h1, one_mul]
        refine ⟨fun z => ?_, by linarith⟩
        rw [threshold_payoff hy]
        have h3 := hQ.le_one (Function.update x i z) i
        nlinarith
    · push Not at hex
      have h0 : ∀ z, Q (Function.update x i z) i = 0 := fun z =>
        le_antisymm (hex z) (hQ.nonneg _ i)
      have h1 := h0 (x i)
      rw [hself] at h1
      rw [threshold_payoff_zero h1]
      exact ⟨fun z => (threshold_payoff_zero (h0 z)).le, le_rfl⟩
  refine ⟨fun x i z => ?_, fun x i => (key x i).2⟩
  rw [playAt_truthful]
  exact (key x i).1 z

/-! ### Equal division among the buyers with the highest value -/

variable [Fintype ι]

omit [DecidableEq ι] [∀ i, LinearOrder (X i)] in
open Classical in
/-- **(10.2)** (Krishna, p. 148): each buyer whose value is the highest at the reported signals gets
the object with the same probability. -/
noncomputable def equalShare (v : ι → (∀ j, X j) → ℝ) (x : ∀ j, X j) (i : ι) : ℝ :=
  if ∀ k, v k x ≤ v i x then ((EnglishEfficiency.highBidders fun k => v k x).card : ℝ)⁻¹ else 0

omit [DecidableEq ι] [∀ i, LinearOrder (X i)] in
/-- A buyer has a chance to get the object if and only if his value is maximal. -/
theorem equalShare_pos_iff {v : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j} {i : ι} :
    0 < equalShare v x i ↔ ∀ k, v k x ≤ v i x := by
  unfold equalShare
  split_ifs with h
  · refine iff_of_true ?_ h
    have : 0 < (EnglishEfficiency.highBidders fun k => v k x).card :=
      Finset.card_pos.2 ⟨i, EnglishEfficiency.mem_highBidders.2 h⟩
    positivity
  · exact iff_of_false (lt_irrefl _) h

omit [DecidableEq ι] [∀ i, LinearOrder (X i)] in
/-- Equal division among the buyers with the highest value is an efficient rule. -/
theorem efficientRule_equalShare [Nonempty ι] (v : ι → (∀ j, X j) → ℝ) :
    EfficientRule v (equalShare v) := by
  classical
  intro x
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => equalShare_pos_iff.1 hi⟩
  · unfold equalShare
    split_ifs
    · positivity
    · exact le_rfl
  · obtain ⟨m, hm⟩ := Finite.exists_max fun k => v k x
    have hc : ((EnglishEfficiency.highBidders fun k => v k x).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 ⟨m, EnglishEfficiency.mem_highBidders.2 hm⟩).ne'
    have : ∀ i, equalShare v x i = if i ∈ EnglishEfficiency.highBidders fun k => v k x then
        ((EnglishEfficiency.highBidders fun k => v k x).card : ℝ)⁻¹ else 0 := fun i => by
      simp only [equalShare, EnglishEfficiency.mem_highBidders]
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

omit [DecidableEq ι] [∀ i, LinearOrder (X i)] in
/-- **(10.2)** (Krishna, p. 148): `Q*_i(x)` is `1` if `v_i(x)` exceeds all other values and `0` if
it is below another one; otherwise `i` shares equally with the others who have the highest
value. -/
theorem equation_10_2 (v : ι → (∀ j, X j) → ℝ) (x : ∀ j, X j) (i : ι) :
    ((∀ k, k ≠ i → v k x < v i x) → equalShare v x i = 1) ∧
      ((∃ k, v i x < v k x) → equalShare v x i = 0) ∧
      ((∀ k, v k x ≤ v i x) → equalShare v x i =
        1 / (Finset.univ.filter fun k => v k x = v i x).card) := by
  have : Nonempty ι := ⟨i⟩
  refine ⟨(efficientRule_equalShare v).eq_one,
    fun ⟨k, hk⟩ => (efficientRule_equalShare v).eq_zero hk, fun h => ?_⟩
  have he : (EnglishEfficiency.highBidders fun k => v k x) =
      Finset.univ.filter fun k => v k x = v i x := by
    ext k
    rw [EnglishEfficiency.mem_highBidders, Finset.mem_filter]
    exact ⟨fun hk => ⟨Finset.mem_univ k, le_antisymm (h k) (hk i)⟩, fun hk l => hk.2 ▸ h l⟩
  rw [equalShare, he, one_div]
  simp only [h, implies_true, ↓reduceIte]

/-- Equal division has sharp thresholds if a buyer with the highest value has the only highest value
when his signal is higher, and the signals with which his value is highest have a smallest
element. -/
theorem sharpThresholds_equalShare [Nonempty ι] {v : ι → (∀ j, X j) → ℝ}
    (hraise : ∀ x i z, (∀ k, v k x ≤ v i x) → x i < z → ∀ k, k ≠ i →
      v k (Function.update x i z) < v i (Function.update x i z))
    (hleast : ∀ x i, (∀ k, v k x ≤ v i x) →
      ∃ y, IsLeast {z | ∀ k, v k (Function.update x i z) ≤ v i (Function.update x i z)} y) :
    SharpThresholds (equalShare v) where
  nonneg x i := (efficientRule_equalShare v x).1.1 i
  le_one x i := (efficientRule_equalShare v).le_one x i
  least x i h := by simpa only [equalShare_pos_iff] using hleast x i (equalShare_pos_iff.1 h)
  raise x i z h hz := (efficientRule_equalShare v).eq_one (hraise x i z (equalShare_pos_iff.1 h) hz)

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The generalized VCG mechanism

Krishna, *Auction Theory*, Section 10.1, pp. 148-150. Values are the interdependent valuations of
Chapter 9 (`Valuations`), with signals in `[0, ω_i]`.

* `generalizedVCG V`: the mechanism `(Q*, M*)` of (10.2) and (10.3); `equation_10_3` identifies the
  payment with the printed formula, in which `y_i(x_{-i})` is an infimum.
* `proposition_10_1`: under the single crossing condition, truth-telling is an efficient ex post
  equilibrium. The condition is about ties of the highest values only, and the maximum may change
  hands along the way; `singleCrossing_raise` of Chapter 9 deals with that.
* `claim_10_price` and `claim_10_price_printed_false`: the winner pays `v_j(y_i(x_{-i}), x_{-i})`
  for some other buyer `j` if `y_i(x_{-i}) > 0`, but not always if `y_i(x_{-i}) = 0`.
* `claim_10_second_highest`: paying the second-highest value at the reports is not incentive
  compatible. `claim_10_report_threshold`: a step in the proof of Proposition 10.1 that is not
  literally true. `claim_10_not_anonymous`: the mechanism is neither anonymous nor detail free.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-- The signals `[0, ω_i]` of buyer `i`. -/
abbrev SignalOf (V : Valuations ι) (i : ι) : Type := Set.Icc (0 : ℝ) (V.ω i)

/-- The values as functions of the profiles of signals. -/
def valueOf (V : Valuations ι) (i : ι) (x : ∀ j, SignalOf V j) : ℝ := V.v i fun j => (x j : ℝ)

/-- A profile of signals lies in the box `∏ [0, ω_i]`. -/
theorem signal_mem_box (V : Valuations ι) (x : ∀ j, SignalOf V j) :
    (fun j => (x j : ℝ)) ∈ V.box := ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩

variable [DecidableEq ι]

omit [Fintype ι] in
theorem coe_update {ω : ι → ℝ} (x : ∀ j, Set.Icc (0 : ℝ) (ω j)) (i : ι)
    (z : Set.Icc (0 : ℝ) (ω i)) :
    (fun j => ((Function.update x i z j : Set.Icc (0 : ℝ) (ω j)) : ℝ)) =
      Function.update (fun j => (x j : ℝ)) i z := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem valueOf_update (V : Valuations ι) (k : ι) (x : ∀ j, SignalOf V j) (i : ι)
    (z : SignalOf V i) : valueOf V k (Function.update x i z) =
      V.v k (Function.update (fun j => (x j : ℝ)) i z) := by
  rw [valueOf, coe_update]

/-- **The generalized VCG mechanism** `(Q*, M*)` (Krishna, (10.2) and (10.3), p. 148). The object
goes to a buyer with the highest value at the reported signals, with equal probability if there are
several. The winner pays his value at the smallest signal with which his value would still be the
highest, given the reports of the others. Nobody else pays. -/
noncomputable def generalizedVCG (V : Valuations ι) : Mechanism (SignalOf V) :=
  thresholdMechanism (valueOf V) (equalShare (valueOf V))

/-- A buyer's value is increasing in his own signal. -/
theorem valueOf_strictMono (V : Valuations ι) (x : ∀ j, SignalOf V j) (i : ι) :
    StrictMono fun z => valueOf V i (Function.update x i z) := by
  intro z z' h
  have hx := signal_mem_box V x
  have hz : (z : ℝ) < z' := h
  simp only [valueOf_update]
  refine V.v_strict i (Valuations.update_mem_Icc hx z.2) (Valuations.update_mem_Icc hx z'.2)
    (fun k => ?_) (by simpa using hz)
  by_cases hk : k = i
  · subst hk; simpa using hz.le
  · simp [hk]

/-- Values depend continuously on one signal. -/
theorem valueOf_continuous (V : Valuations ι) (x : ∀ j, SignalOf V j) (i k : ι) :
    Continuous fun z : SignalOf V i => valueOf V k (Function.update x i z) := by
  simp only [valueOf_update]
  have h1 : Continuous fun z : SignalOf V i => Function.update (fun j => (x j : ℝ)) i (z : ℝ) :=
    continuous_const.update i continuous_subtype_val
  exact continuousOn_univ.1 ((V.v_cont k).comp h1.continuousOn fun z _ =>
    Valuations.update_mem_Icc (signal_mem_box V x) z.2)

/-- If buyer `i` can have the highest value, there is a smallest signal with which he does. -/
theorem exists_least_top (V : Valuations ι) (x : ∀ j, SignalOf V j) (i : ι)
    (h : ∃ z : SignalOf V i, ∀ k,
      valueOf V k (Function.update x i z) ≤ valueOf V i (Function.update x i z)) :
    ∃ y, IsLeast {z : SignalOf V i | ∀ k,
      valueOf V k (Function.update x i z) ≤ valueOf V i (Function.update x i z)} y := by
  refine IsCompact.exists_isLeast ?_ h
  refine IsClosed.isCompact ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun k =>
    isClosed_le (valueOf_continuous V x i k) (valueOf_continuous V x i i)

/-- **A buyer with a maximal value has the only maximal value when his signal alone is higher.**
This global form of the crossing condition is what the mechanism needs; the single crossing
condition implies it (`crossesOnce_of_singleCrossing`). -/
def CrossesOnce (V : Valuations ι) : Prop :=
  ∀ x ∈ V.box, ∀ j, IsMaximal V.v x j → ∀ t, x j < t → t ≤ V.ω j → ∀ i, i ≠ j →
    V.v i (Function.update x j t) < V.v j (Function.update x j t)

/-- The single crossing condition of derivatives gives the global condition, also when the identity
of the others with the highest value changes along the way. -/
theorem crossesOnce_of_singleCrossing {V : Valuations ι} (hV : V.SingleCrossing) :
    CrossesOnce V := fun _ hx _ hj _ ht ht' _ hij =>
  Valuations.singleCrossing_raise hV hx hj ht ht' hij

/-- Under the global crossing condition the rule (10.2) has sharp thresholds. -/
theorem sharpThresholds_of_crossesOnce [Nonempty ι] {V : Valuations ι}
    (hV : CrossesOnce V) : SharpThresholds (equalShare (valueOf V)) := by
  refine sharpThresholds_equalShare (fun x i z h hz k hk => ?_) fun x i h => ?_
  · rw [valueOf_update, valueOf_update]
    exact hV _ (signal_mem_box V x) i (fun l => h l) z hz z.2.2 k hk
  · exact exists_least_top V x i ⟨x i, by simpa only [Function.update_eq_self] using h⟩

/-- Truth-telling is an efficient ex post equilibrium of the generalized VCG mechanism under the
global crossing condition. -/
theorem proposition_10_1_crossesOnce [Nonempty ι] {V : Valuations ι} (hV : CrossesOnce V) :
    IsExPostEq (generalizedVCG V) (valueOf V) (truthful (SignalOf V)) ∧
      EfficientRule (valueOf V) (generalizedVCG V).alloc :=
  ⟨(threshold_exPost (fun x i => (valueOf_strictMono V x i).monotone)
    (sharpThresholds_of_crossesOnce hV)).1, efficientRule_equalShare _⟩

/-- **Proposition 10.1** (Krishna, p. 149). If the valuations satisfy the single crossing condition,
truth-telling is an efficient ex post equilibrium of the generalized VCG mechanism. -/
theorem proposition_10_1 [Nonempty ι] {V : Valuations ι} (hV : V.SingleCrossing) :
    IsExPostEq (generalizedVCG V) (valueOf V) (truthful (SignalOf V)) ∧
      EfficientRule (valueOf V) (generalizedVCG V).alloc :=
  proposition_10_1_crossesOnce (crossesOnce_of_singleCrossing hV)

/-- In the truth-telling equilibrium no buyer ever has a negative payoff (Krishna, p. 149). -/
theorem proposition_10_1_nonneg [Nonempty ι] {V : Valuations ι} (hV : V.SingleCrossing)
    (x : ∀ j, SignalOf V j) (i : ι) :
    0 ≤ outcomePayoff (generalizedVCG V) (valueOf V) i x x :=
  (threshold_exPost (fun x i => (valueOf_strictMono V x i).monotone)
    (sharpThresholds_of_crossesOnce (crossesOnce_of_singleCrossing hV))).2 x i

/-- **Proposition 10.1 as a statement about games of incomplete information**: truth-telling is an
ex post equilibrium in the sense of Appendix F for every joint distribution of the signals for which
interim payoffs exist. -/
theorem proposition_10_1_game [Nonempty ι] {V : Valuations ι} (hV : V.SingleCrossing)
    (S : SignalStructure (SignalOf V))
    (hint : (mechanismGame (generalizedVCG V) (valueOf V) S).InterimIntegrable
      (truthful (SignalOf V))) :
    (mechanismGame (generalizedVCG V) (valueOf V) S).IsExPost (truthful (SignalOf V)) :=
  (proposition_10_1 hV).1.isExPost S hint

/-! ### The price -/

/-- The printed set in the definition of `y_i(x_{-i})`: the signals `z_i` in `[0, ω_i]` at which
the value of buyer `i` is at least as high as all others. -/
def topSignals (V : Valuations ι) (i : ι) (x : ι → ℝ) : Set ℝ :=
  {z | z ∈ Set.Icc 0 (V.ω i) ∧
    ∀ j, j ≠ i → V.v j (Function.update x i z) ≤ V.v i (Function.update x i z)}

/-- The smallest winning signal of the mechanism is the infimum in the definition of
`y_i(x_{-i})`, if buyer `i` can have the highest value at all; the infimum is attained. -/
theorem pivotalSignal_isLeast (V : Valuations ι) (x : ∀ j, SignalOf V j) (i : ι)
    (h : (topSignals V i fun j => (x j : ℝ)).Nonempty) :
    IsLeast (topSignals V i fun j => (x j : ℝ))
      (pivotalSignal (equalShare (valueOf V)) i x : ℝ) := by
  have hiff : ∀ z : SignalOf V i, (∀ k,
      valueOf V k (Function.update x i z) ≤ valueOf V i (Function.update x i z)) ↔
        (z : ℝ) ∈ topSignals V i fun j => (x j : ℝ) := by
    intro z
    simp only [valueOf_update]
    refine ⟨fun h => ⟨z.2, fun j _ => h j⟩, fun h k => ?_⟩
    by_cases hk : k = i
    · rw [hk]
    · exact h.2 k hk
  obtain ⟨z, hz⟩ := h
  obtain ⟨y, hy⟩ := exists_least_top V x i ⟨⟨z, hz.1⟩, (hiff _).2 hz⟩
  rw [pivotalSignal_eq (by simpa only [equalShare_pos_iff] using hy)]
  exact ⟨(hiff y).1 hy.1, fun z hz => hy.2 ((hiff ⟨z, hz.1⟩).2 hz)⟩

/-- **(10.3)** (Krishna, p. 148): the winner pays `v_i(y_i(x_{-i}), x_{-i})`, where `y_i(x_{-i})` is
the infimum of the signals `z_i` with `v_i(z_i, x_{-i}) ≥ max_{j ≠ i} v_j(z_i, x_{-i})`. The
expected payment at the reports `x` is this price times the probability of getting the object. -/
theorem equation_10_3 (V : Valuations ι) (x : ∀ j, SignalOf V j) (i : ι) :
    (generalizedVCG V).pay x i = (generalizedVCG V).alloc x i *
      V.v i (Function.update (fun j => (x j : ℝ)) i
        (sInf (topSignals V i fun j => (x j : ℝ)))) := by
  change equalShare (valueOf V) x i * _ = equalShare (valueOf V) x i * _
  by_cases h : ∀ k, valueOf V k x ≤ valueOf V i x
  · have hne : (topSignals V i fun j => (x j : ℝ)).Nonempty :=
      ⟨x i, (x i).2, fun j _ => by rw [Function.update_eq_self]; exact h j⟩
    rw [valueOf_update, (pivotalSignal_isLeast V x i hne).csInf_eq]
  · have h0 : equalShare (valueOf V) x i = 0 :=
      le_antisymm (not_lt.1 fun hp => h (equalShare_pos_iff.1 hp))
        (have : Nonempty ι := ⟨i⟩; (efficientRule_equalShare (valueOf V) x).1.1 i)
    rw [h0, zero_mul, zero_mul]

/-- **The price is another buyer's value** (Krishna, p. 149): if `y_i(x_{-i}) > 0`, then
`v_i(y_i(x_{-i}), x_{-i}) = v_j(y_i(x_{-i}), x_{-i})` for a buyer `j ≠ i`, and this is
the highest of the others' values. -/
theorem claim_10_price (V : Valuations ι) (x : ι → ℝ) (hx : x ∈ V.box) (i : ι) {y : ℝ}
    (hy : IsLeast (topSignals V i x) y) (h0 : 0 < y) :
    ∃ j, j ≠ i ∧ V.v j (Function.update x i y) = V.v i (Function.update x i y) := by
  have hyI := hy.1.1
  let S : Set ℝ := ⋃ j ∈ {j | j ≠ i}, {z ∈ Set.Icc 0 (V.ω i) |
    V.v i (Function.update x i z) ≤ V.v j (Function.update x i z)}
  have hc : ∀ k, ContinuousOn (fun z => V.v k (Function.update x i z)) (Set.Icc 0 (V.ω i)) :=
    fun k => (V.v_cont k).comp (Continuous.continuousOn (f := Function.update x i)
      (continuous_const.update i continuous_id)) fun z hz => Valuations.update_mem_Icc hx hz
  have hS : IsClosed S := (Set.toFinite _).isClosed_biUnion fun j _ =>
    isClosed_Icc.isClosed_le (hc i) (hc j)
  have hsub : Set.Ico 0 y ⊆ S := by
    intro z hz
    have hzI : z ∈ Set.Icc 0 (V.ω i) := ⟨hz.1, hz.2.le.trans hyI.2⟩
    by_contra hn
    refine absurd (hy.2 (show z ∈ topSignals V i x from ⟨hzI, fun j hj => ?_⟩)) (not_le.2 hz.2)
    by_contra hlt
    exact hn (Set.mem_biUnion (show j ∈ {j | j ≠ i} from hj) ⟨hzI, (not_le.1 hlt).le⟩)
  have hmem : y ∈ S := by
    have := closure_mono hsub
    rw [closure_Ico h0.ne, hS.closure_eq] at this
    exact this ⟨h0.le, le_rfl⟩
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 hmem
  exact ⟨j, hj, le_antisymm (hy.1.2 j hj) h.2⟩

omit [DecidableEq ι] in
/-- Linear valuations satisfy the single crossing condition if every signal has the largest
coefficient in the value of its owner. -/
theorem linear_singleCrossing {a : ι → ι → ℝ} {ω : ι → ℝ} {hω : ∀ i, 0 < ω i}
    {h0 : ∀ i j, 0 ≤ a i j} {h1 : ∀ i, 0 < a i i} (h : ∀ i j, i ≠ j → a i j < a j j) :
    (Valuations.linear a ω hω h0 h1).SingleCrossing := fun i j hij _ _ _ _ => h i j hij

/-- Three buyers, `v_1 = x_1 + 0.9 x_2 + 0.9 x_3`, `v_2 = x_2`, `v_3 = x_3`, with signals in
`[0, 1]`. -/
noncomputable def zeroThresholdValues : Valuations (Fin 3) :=
  Valuations.linear (fun i j => if i = j then 1 else if i = 0 then 9 / 10 else 0) (fun _ => 1)
    (fun _ => one_pos) (fun i j => by split_ifs <;> norm_num) fun i => by norm_num

/-- **The price need not be another buyer's value** if `y_i(x_{-i}) = 0` (Krishna, p. 149, where the
winner is said to pay `v_j(y_i(x_{-i}), x_{-i})`). The single crossing condition holds in the
example. At the signals `(0, 1, 1)` buyer 1 has the only highest value, `9/5`, with his lowest
signal. The mechanism asks him to pay all of it, while the others' values are `1`. -/
theorem claim_10_price_printed_false : zeroThresholdValues.SingleCrossing ∧
    ∃ x : ∀ j, SignalOf zeroThresholdValues j,
      (generalizedVCG zeroThresholdValues).alloc x 0 = 1 ∧
      (generalizedVCG zeroThresholdValues).pay x 0 = 9 / 5 ∧
      IsLeast (topSignals zeroThresholdValues 0 fun j => (x j : ℝ)) 0 ∧
      ∀ j, j ≠ 0 → zeroThresholdValues.v j (Function.update (fun j => (x j : ℝ)) 0 0) = 1 := by
  refine ⟨linear_singleCrossing fun i j hij => by
    simp only [hij, ↓reduceIte]; split_ifs <;> norm_num,
    fun j => if j = 0 then ⟨0, le_rfl, zero_le_one⟩ else ⟨1, zero_le_one, le_rfl⟩, ?_⟩
  set x : ∀ j, SignalOf zeroThresholdValues j :=
    fun j => if j = 0 then ⟨0, le_rfl, zero_le_one⟩ else ⟨1, zero_le_one, le_rfl⟩ with hx
  have hv : ∀ (i : Fin 3) (z : Fin 3 → ℝ), zeroThresholdValues.v i z =
      if i = 0 then z 0 + 9 / 10 * z 1 + 9 / 10 * z 2 else z i := by
    intro i z
    change ∑ j, (if i = j then (1 : ℝ) else if i = 0 then 9 / 10 else 0) * z j = _
    fin_cases i <;> simp [Fin.sum_univ_three]
  have hx0 : (fun j => (x j : ℝ)) = fun j => if j = 0 then 0 else 1 := by
    funext j
    by_cases h : j = 0 <;> simp [hx, h]
  have hu : Function.update (fun j => (x j : ℝ)) 0 0 = fun j => if j = 0 then 0 else 1 := by
    rw [hx0]
    exact Function.update_eq_self_iff.2 (by simp)
  have hl : IsLeast (topSignals zeroThresholdValues 0 fun j => (x j : ℝ)) 0 := by
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, fun j hj => ?_⟩, fun z hz => hz.1.1⟩
    rw [hu, hv, hv]
    simp [hj]
    norm_num
  have ha : (generalizedVCG zeroThresholdValues).alloc x 0 = 1 := by
    refine (equation_10_2 _ x 0).1 fun k hk => ?_
    rw [valueOf, valueOf, hx0, hv, hv]
    simp [hk]
    norm_num
  refine ⟨ha, ?_, hl, fun j hj => ?_⟩
  · rw [equation_10_3, ha, hl.csInf_eq, hu, hv]
    simp
    norm_num
  · rw [hu, hv]
    simp [hj]

/-! ### Remarks -/

/-- Two buyers with the values `v_1 = x_1 + b x_2`, `v_2 = b x_1 + x_2` and signals in `[0, 1]`. -/
def symmetricLinear (b : ℝ) (hb : 0 ≤ b) : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = j then 1 else b) (fun _ => 1)
    (fun _ => one_pos) (fun i j => by split_ifs <;> linarith) fun i => by norm_num

theorem symmetricLinear_v (b : ℝ) (hb : 0 ≤ b) (x : Fin 2 → ℝ) :
    (symmetricLinear b hb).v 0 x = x 0 + b * x 1 ∧
      (symmetricLinear b hb).v 1 x = b * x 0 + x 1 := by
  constructor
  · change ∑ j, (if (0 : Fin 2) = j then (1 : ℝ) else b) * x j = _
    simp [Fin.sum_univ_two]
  · change ∑ j, (if (1 : Fin 2) = j then (1 : ℝ) else b) * x j = _
    simp [Fin.sum_univ_two]

theorem symmetricLinear_singleCrossing (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) :
    (symmetricLinear b hb).SingleCrossing :=
  linear_singleCrossing fun i j hij => by simpa only [hij, ↓reduceIte] using hb1

/-- The efficient rule with the *second-highest value at the reported signals* as the price. -/
noncomputable def secondHighestValue (V : Valuations ι) : Mechanism (SignalOf V) where
  alloc := equalShare (valueOf V)
  pay x i := equalShare (valueOf V) x i * rivalBid (fun k => valueOf V k x) i

/-- A profile of two signals. -/
def pairOf (V : Valuations (Fin 2)) (s : SignalOf V 0) (t : SignalOf V 1) : ∀ j, SignalOf V j :=
  Fin.cons (α := SignalOf V) s
    (Fin.cons (α := fun j : Fin 1 => SignalOf V j.succ) t fun k => k.elim0)

theorem pairOf_update (V : Valuations (Fin 2)) (s s' : SignalOf V 0) (t : SignalOf V 1) :
    Function.update (pairOf V s t) 0 s' = pairOf V s' t := by
  funext j
  fin_cases j <;> rfl

/-- **Why the winner does not pay the second-highest value** (Krishna, pp. 148-149): he would gain
by reporting a lower signal, which lowers the price. With `v_1 = x_1 + x_2 / 2` and
`v_2 = x_1 / 2 + x_2` truth-telling is not an ex post equilibrium of that mechanism, although the
single crossing condition holds. -/
theorem claim_10_second_highest :
    (symmetricLinear (1 / 2) (by norm_num)).SingleCrossing ∧
      ¬ IsExPostEq (secondHighestValue (symmetricLinear (1 / 2) (by norm_num)))
        (valueOf (symmetricLinear (1 / 2) (by norm_num))) (truthful _) := by
  refine ⟨symmetricLinear_singleCrossing _ _ (by norm_num), fun h => ?_⟩
  set V := symmetricLinear (1 / 2) (by norm_num) with hV
  have hv := symmetricLinear_v (1 / 2) (by norm_num)
  rw [← hV] at hv
  let s : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → SignalOf V 0 := fun r hr => ⟨r, hr⟩
  let t : SignalOf V 1 := ⟨1 / 2, by norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩
  -- buyer 1 wins with any report `r > 1/2`, at the price `r / 2 + 1 / 2`
  have key : ∀ (r r' : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hr' : r' ∈ Set.Icc (0 : ℝ) 1),
      1 / 2 < r' → outcomePayoff (secondHighestValue V) (valueOf V) 0 (pairOf V (s r' hr') t)
        (pairOf V (s r hr) t) = r + 1 / 4 - (r' / 2 + 1 / 2) := by
    intro r r' hr hr' h1
    have v0 : ∀ (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1),
        valueOf V 0 (pairOf V (s r hr) t) = r + 1 / 4 := fun r hr =>
      ((hv _).1).trans (by change r + 1 / 2 * (1 / 2) = _; ring)
    have v1 : valueOf V 1 (pairOf V (s r' hr') t) = r' / 2 + 1 / 2 :=
      ((hv _).2).trans (by change 1 / 2 * r' + 1 / 2 = _; ring)
    have ha : equalShare (valueOf V) (pairOf V (s r' hr') t) 0 = 1 := by
      refine (equation_10_2 _ _ 0).1 fun k hk => ?_
      have : k = 1 := by omega
      rw [this, v0, v1]
      linarith
    simp only [outcomePayoff, secondHighestValue, ha]
    rw [rivalBid_two (by simp) _ (show (1 : Fin 2) ≠ 0 by decide), v0, v1]
    ring
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m2 : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := h (pairOf V (s 1 m1) t) 0 (s (3 / 4) m2)
  rw [playAt_truthful, pairOf_update, key _ _ m1 m2 (by norm_num),
    key _ _ m1 m1 (by norm_num)] at h1
  norm_num at h1

/-- **A step in the proof of Proposition 10.1** (Krishna, p. 149). For a buyer `i` who should win
it is said that a report `z_i ≤ y_i(x_{-i})` gives him no surplus. At `z_i = y_i(x_{-i})` there is a
tie, and he gets the object with positive probability at a price below his value. With private
values `v_i = x_i`, the signals `(1, 1/2)` and the report `1/2 = y_1(x_2)` buyer 1's payoff is
`1/4`. (It is not above his payoff from the truth, `1/2`, so the proposition is not affected.) -/
theorem claim_10_report_threshold :
    ∃ x : ∀ j, SignalOf (symmetricLinear 0 le_rfl) j, ∃ z : SignalOf (symmetricLinear 0 le_rfl) 0,
      IsLeast (topSignals (symmetricLinear 0 le_rfl) 0 fun j => (x j : ℝ)) z ∧
      outcomePayoff (generalizedVCG (symmetricLinear 0 le_rfl)) (valueOf _) 0
        (Function.update x 0 z) x = 1 / 4 ∧
      outcomePayoff (generalizedVCG (symmetricLinear 0 le_rfl)) (valueOf _) 0 x x = 1 / 2 := by
  set V := symmetricLinear 0 le_rfl with hV
  have hv := symmetricLinear_v 0 le_rfl
  rw [← hV] at hv
  simp only [zero_mul, add_zero, zero_add] at hv
  let s : SignalOf V 0 := ⟨1, zero_le_one, le_rfl⟩
  let z : SignalOf V 0 := ⟨1 / 2, by norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩
  let t : SignalOf V 1 := ⟨1 / 2, by norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩
  have hu : ∀ r : ℝ, Function.update (fun j => (pairOf V s t j : ℝ)) 0 r = ![r, 1 / 2] := by
    intro r
    funext j
    fin_cases j <;> rfl
  have hl : IsLeast (topSignals V 0 fun j => (pairOf V s t j : ℝ)) z := by
    refine ⟨⟨z.2, fun j hj => ?_⟩, fun r hr => ?_⟩
    · have : j = 1 := by omega
      rw [this, hu, (hv _).1, (hv _).2]
      change (1 / 2 : ℝ) ≤ 1 / 2
      exact le_rfl
    · have := hr.2 1 (by decide)
      rw [hu, (hv _).1, (hv _).2] at this
      exact this
  have hl' : IsLeast {r | 0 < equalShare (valueOf V) (Function.update (pairOf V s t) 0 r) 0} z := by
    simp only [equalShare_pos_iff, valueOf_update, hu, Fin.forall_fin_two, (hv _).1, (hv _).2]
    refine ⟨⟨le_rfl, le_rfl⟩, fun r hr => hr.2⟩
  refine ⟨pairOf V s t, z, hl, ?_, ?_⟩
  · have e := threshold_payoff (v := valueOf V) hl' z
    rw [generalizedVCG, e, (equation_10_2 _ _ 0).2.2]
    · have hf : (Finset.univ.filter fun k => valueOf V k (Function.update (pairOf V s t) 0 z) =
          valueOf V 0 (Function.update (pairOf V s t) 0 z)) = Finset.univ := by
        refine Finset.filter_true_of_mem fun k _ => ?_
        rw [valueOf_update, valueOf_update, hu]
        fin_cases k
        · rfl
        · exact ((hv ![(z : ℝ), 1 / 2]).2).trans (hv ![(z : ℝ), 1 / 2]).1.symm
      rw [hf, valueOf_update, hu, (hv _).1]
      have : valueOf V 0 (pairOf V s t) = 1 := (hv _).1
      rw [this]
      simp
      norm_num
    · simp only [valueOf_update, hu, Fin.forall_fin_two, (hv _).1, (hv _).2]
      exact ⟨le_rfl, le_rfl⟩
  · have e := threshold_payoff (v := valueOf V) hl' s
    rw [pairOf_update] at e
    rw [generalizedVCG, e, (equation_10_2 _ _ 0).1 fun k hk => ?_]
    · rw [valueOf_update, hu, (hv _).1]
      have : valueOf V 0 (pairOf V s t) = 1 := (hv _).1
      rw [this]
      simp
      norm_num
    · have : k = 1 := by omega
      rw [this]
      refine ((hv _).2).trans_lt (lt_of_lt_of_eq ?_ (hv _).1.symm)
      change (1 / 2 : ℝ) < 1
      norm_num

/-- Two buyers with the values `v_1 = 2 x_1`, `v_2 = x_2` and signals in `[0, 1]`. -/
def doubledFirst : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = j then (if i = 0 then 2 else 1) else 0) (fun _ => 1)
    (fun _ => one_pos) (fun i j => by split_ifs <;> norm_num) fun i => by
      simp only [↓reduceIte]; split_ifs <;> norm_num

/-- **The mechanism is neither anonymous nor detail free** (Krishna, p. 150). When both buyers
report the signal `1`, the object goes to buyer 1 for sure if `v_1 = 2 x_1` and `v_2 = x_2`: the
same report is treated differently. With `v_1 = x_1` and `v_2 = x_2` each buyer gets it with
probability `1/2` at the same reports: the rules depend on the valuation functions. -/
theorem claim_10_not_anonymous :
    (generalizedVCG doubledFirst).alloc (fun _ => ⟨1, zero_le_one, le_rfl⟩) 0 = 1 ∧
      (generalizedVCG doubledFirst).alloc (fun _ => ⟨1, zero_le_one, le_rfl⟩) 1 = 0 ∧
      ∀ i, (generalizedVCG (symmetricLinear 0 le_rfl)).alloc
        (fun _ => ⟨1, zero_le_one, le_rfl⟩) i = 1 / 2 := by
  have hv : ∀ x : Fin 2 → ℝ, doubledFirst.v 0 x = 2 * x 0 ∧ doubledFirst.v 1 x = x 1 := by
    intro x
    constructor
    · change ∑ j, (if (0 : Fin 2) = j then (if (0 : Fin 2) = 0 then (2 : ℝ) else 1) else 0) *
        x j = _
      simp
    · change ∑ j, (if (1 : Fin 2) = j then (if (1 : Fin 2) = 0 then (2 : ℝ) else 1) else 0) *
        x j = _
      simp
  have hlt : valueOf doubledFirst 1 (fun _ => ⟨1, zero_le_one, le_rfl⟩) <
      valueOf doubledFirst 0 (fun _ => ⟨1, zero_le_one, le_rfl⟩) := by
    rw [valueOf, valueOf, (hv _).1, (hv _).2]
    norm_num
  refine ⟨(equation_10_2 _ _ 0).1 fun k hk => ?_, (equation_10_2 _ _ 1).2.1 ⟨0, hlt⟩, fun i => ?_⟩
  · have : k = 1 := by omega
    rw [this]; exact hlt
  · have h1 : ∀ i, valueOf (symmetricLinear 0 le_rfl) i
        (fun _ => ⟨1, zero_le_one, le_rfl⟩) = 1 := by
      intro i
      have := symmetricLinear_v 0 le_rfl fun _ => 1
      fin_cases i
      · exact this.1.trans (by simp)
      · exact this.2.trans (by simp)
    refine ((equation_10_2 _ _ i).2.2 fun k => by rw [h1, h1]).trans ?_
    simp [h1]

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Is the single crossing condition necessary?

Krishna, *Auction Theory*, pp. 147-148. The section argues that an efficient mechanism with an ex
post equilibrium exists only if the single crossing condition holds.

* `equation_10_1`: the argument itself, for every mechanism and every ex post equilibrium. If buyer
  `i` is pivotal, his value where he should win is at least his value where he should lose.
  `claim_10_monotone`: an increase of his signal cannot make him lose.
* `claim_10_weak_crossing`: what follows for derivatives. At a tie of exactly two buyers, `i` and
  `j`, inside the range of `x_j`, `∂v_j/∂x_j ≥ ∂v_i/∂x_j`.
* The printed conclusion, a strict inequality at every tie at the top, does not follow.
  `claim_10_necessary_printed_false`: the derivatives can be equal at a tie.
  `claim_10_vacuous_printed_false`: a buyer who never has the only highest value can violate even
  the weak inequality at the boundary, and `claim_10_three_way_printed_false`: also in the interior,
  at a tie of three buyers.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **Pivotal buyers** (Krishna, p. 147): given the signals of the others, `i` has the only highest
value with the signal `y`, and somebody else has a higher value with the signal `z`. -/
def IsPivotal {X : ι → Type*} (v : ι → (∀ j, X j) → ℝ) (i : ι) (x : ∀ j, X j) (y z : X i) : Prop :=
  (∀ k, k ≠ i → v k (Function.update x i y) < v i (Function.update x i y)) ∧
    ∃ k, v i (Function.update x i z) < v k (Function.update x i z)

/-- **(10.1)** (Krishna, p. 147). Let `β` be an efficient ex post equilibrium of any mechanism, and
let `i` be pivotal at `x_{-i}` with the signals `y` and `z`. Then
`v_i(y, x_{-i}) ≥ M_i(y, x_{-i}) - M_i(z, x_{-i}) ≥ v_i(z, x_{-i})`, where `M` are the equilibrium
payments. -/
theorem equation_10_1 {X B : ι → Type*} {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ}
    {β : ∀ i, X i → B i} (h : IsExPostEq Γ v β)
    (he : EfficientRule v fun x => Γ.alloc (playAt β x)) {i : ι} {x : ∀ j, X j} {y z : X i}
    (hp : IsPivotal v i x y z) :
    v i (Function.update x i z) ≤ Γ.pay (playAt β (Function.update x i y)) i -
        Γ.pay (playAt β (Function.update x i z)) i ∧
      Γ.pay (playAt β (Function.update x i y)) i - Γ.pay (playAt β (Function.update x i z)) i ≤
        v i (Function.update x i y) := by
  have hy : Γ.alloc (playAt β (Function.update x i y)) i = 1 := he.eq_one hp.1
  have hz : Γ.alloc (playAt β (Function.update x i z)) i = 0 := he.eq_zero hp.2.choose_spec
  have h1 := h (Function.update x i y) i (β i z)
  have h2 := h (Function.update x i z) i (β i y)
  rw [← playAt_update_signal, Function.update_idem] at h1 h2
  simp only [outcomePayoff, hy, hz] at h1 h2
  constructor <;> linarith

/-- **Efficient ex post equilibria are monotone** (Krishna, p. 147): if `i` is pivotal with the
signals `y` and `z`, then `y > z`. An increase in his signal cannot make him lose. -/
theorem claim_10_monotone {B : ι → Type*} {V : Valuations ι} {Γ : Mechanism B}
    {β : ∀ i, SignalOf V i → B i} (h : IsExPostEq Γ (valueOf V) β)
    (he : EfficientRule (valueOf V) fun x => Γ.alloc (playAt β x)) {i : ι}
    {x : ∀ j, SignalOf V j} {y z : SignalOf V i} (hp : IsPivotal (valueOf V) i x y z) : z < y := by
  have h1 := equation_10_1 h he hp
  have hle := (valueOf_strictMono V x i).le_iff_le.1 (h1.1.trans h1.2)
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨k, hk⟩ := hp.2
  rw [heq] at hk
  by_cases hki : k = i
  · rw [hki] at hk; exact lt_irrefl _ hk
  · exact absurd (hp.1 k hki) (not_lt.2 hk.le)

/-- **What efficiency implies for the derivatives** (Krishna, pp. 147-148). Suppose some mechanism
has an efficient ex post equilibrium. If the values of `i` and `j` are equal at `x` and higher than
all others, and `x_j` is neither `0` nor `ω_j`, then `∂v_i/∂x_j ≤ ∂v_j/∂x_j` at `x`. The book states
a strict inequality at all ties for the highest value; see the counterexamples below. -/
theorem claim_10_weak_crossing {B : ι → Type*} {V : Valuations ι} {Γ : Mechanism B}
    {β : ∀ i, SignalOf V i → B i} (h : IsExPostEq Γ (valueOf V) β)
    (he : EfficientRule (valueOf V) fun x => Γ.alloc (playAt β x)) {i j : ι}
    {x : ι → ℝ} (hx : x ∈ V.box) (h0 : 0 < x j) (h1 : x j < V.ω j) (htie : V.v i x = V.v j x)
    (hothers : ∀ k, k ≠ i → k ≠ j → V.v k x < V.v j x) : V.dv i j x ≤ V.dv j j x := by
  by_contra hlt
  rw [not_le] at hlt
  have hI : Set.Icc 0 (V.ω j) ∈ nhds (x j) := Icc_mem_nhds h0 h1
  set g : ℝ → ℝ := fun t => V.v j (Function.update x j t) - V.v i (Function.update x j t) with hg
  have hder : HasDerivAt g (V.dv j j x - V.dv i j x) (x j) :=
    ((V.equation_9_2 j j hx).sub (V.equation_9_2 i j hx)).hasDerivAt hI
  have hg0 : g (x j) = 0 := by simp [hg, htie]
  -- the difference `v_j - v_i` is decreasing at `x_j`
  have hslope : ∀ᶠ t in nhdsWithin (x j) {x j}ᶜ, slope g (x j) t < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hder).eventually_lt_const (sub_neg.2 hlt)
  have hcont : ∀ k, ContinuousAt (fun t => V.v k (Function.update x j t)) (x j) := fun k =>
    ((V.equation_9_2 k j hx).hasDerivAt hI).continuousAt
  have hoth : ∀ᶠ t in nhds (x j), ∀ k, k ≠ i → k ≠ j →
      V.v k (Function.update x j t) < V.v j (Function.update x j t) := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : k ≠ i ∧ k ≠ j
    · have := (hcont k).eventually_lt (hcont j) (by simpa using hothers k hk.1 hk.2)
      exact this.mono fun t ht _ _ => ht
    · exact Filter.Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ hk
  have hleft := (hslope.filter_mono (nhdsWithin_mono (x j) (show Set.Iio (x j) ⊆ {x j}ᶜ from
    fun t ht => ne_of_lt ht))).and
    (nhdsWithin_le_nhds (s := Set.Iio (x j)) (hoth.and hI))
  have hright := (hslope.filter_mono (nhdsWithin_mono (x j) (show Set.Ioi (x j) ⊆ {x j}ᶜ from
    fun t ht => ne_of_gt ht))).and
    (nhdsWithin_le_nhds (s := Set.Ioi (x j)) hI)
  obtain ⟨a, ⟨ha, ha1, ha2⟩, haj⟩ := (hleft.and (self_mem_nhdsWithin (s := Set.Iio (x j)))).exists
  obtain ⟨b, ⟨hb, hb1⟩, hbj⟩ := (hright.and (self_mem_nhdsWithin (s := Set.Ioi (x j)))).exists
  have haj : a < x j := haj
  have hbj : x j < b := hbj
  rw [slope_def_field, hg0, sub_zero] at ha hb
  have hga : 0 < g a := by
    rcases div_neg_iff.1 ha with h | h
    · exact h.1
    · linarith
  have hgb : g b < 0 := by
    rcases div_neg_iff.1 hb with h | h
    · linarith
    · exact h.1
  let X : ∀ k, SignalOf V k := fun k => ⟨x k, hx.1 k, hx.2 k⟩
  have hp : IsPivotal (valueOf V) j X ⟨a, ha2⟩ ⟨b, hb1⟩ := by
    refine ⟨fun k hk => ?_, i, ?_⟩
    · rw [valueOf_update, valueOf_update]
      by_cases hki : k = i
      · rw [hki]; exact sub_pos.1 hga
      · exact ha1 k hki hk
    · rw [valueOf_update, valueOf_update]
      exact sub_neg.1 hgb
  exact absurd (claim_10_monotone h he hp) (not_lt.2 (haj.trans hbj).le)

/-! ### Counterexamples to the printed conclusion -/

/-- Two buyers with `v_1 = 3 x_1` and `v_2 = 3 x_1 - (x_1 - 1)^3 - 1 + x_2`, and signals in `[0, 2]`
and `[0, 1]`. The difference `v_1 - v_2 = (x_1 - 1)^3 + 1 - x_2` is increasing in `x_1`, but its
derivative is zero at `x_1 = 1`. -/
noncomputable def tangentValues : Valuations (Fin 2) where
  ω := ![2, 1]
  ω_pos i := by fin_cases i <;> simp
  v i x := if i = 0 then 3 * x 0 else 3 * x 0 - (x 0 - 1) ^ 3 - 1 + x 1
  dv i j x := if i = 0 then (if j = 0 then 3 else 0) else
    if j = 0 then 3 - 3 * (x 0 - 1) ^ 2 else 1
  hasFDeriv i x _ := by
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
    have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
    refine HasFDerivAt.hasFDerivWithinAt ?_
    fin_cases i
    · refine (h0.const_mul 3).congr_fderiv ?_
      ext v
      simp
    · refine ((((h0.const_mul 3).sub ((h0.sub_const 1).pow 3)).sub_const 1).add h1).congr_fderiv ?_
      ext v
      simp
      ring
  dv_cont i j := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte] <;> fun_prop
  v_zero i := by fin_cases i <;> simp; norm_num
  dv_nonneg i j x hx := by
    have h0 := hx.1 0
    have h1 := hx.2 0
    simp only [Pi.zero_apply, Matrix.cons_val_zero] at h0 h1
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte] <;> nlinarith
  dv_own_pos i x _ := by fin_cases i <;> simp

/-- **The single crossing condition is not necessary: tangencies** (Krishna, pp. 147-148). For the
values `tangentValues`, truth-telling is an efficient ex post equilibrium of the generalized VCG
mechanism, but at `x = (1, 1)` both values are `3` and `∂v_1/∂x_1 = ∂v_2/∂x_1 = 3`. -/
theorem claim_10_necessary_printed_false :
    ¬ tangentValues.SingleCrossing ∧
      IsExPostEq (generalizedVCG tangentValues) (valueOf tangentValues)
        (truthful (SignalOf tangentValues)) ∧
      EfficientRule (valueOf tangentValues) (generalizedVCG tangentValues).alloc := by
  have v0 : ∀ x : Fin 2 → ℝ, tangentValues.v 0 x = 3 * x 0 := fun _ => rfl
  have v1 : ∀ x : Fin 2 → ℝ, tangentValues.v 1 x = 3 * x 0 - (x 0 - 1) ^ 3 - 1 + x 1 :=
    fun _ => rfl
  refine ⟨fun h => ?_, proposition_10_1_crossesOnce ?_⟩
  · have hx : (![1, 1] : Fin 2 → ℝ) ∈ tangentValues.box := by
      constructor <;> intro i <;> fin_cases i <;> simp [tangentValues]
    have := h 1 0 (by decide) _ hx (fun k => ?_) fun k => ?_
    · simp [tangentValues] at this
    all_goals fin_cases k <;> simp [tangentValues]
  · intro x _ j hj t ht _ i hij
    have h0 := hj 0
    have h1 := hj 1
    fin_cases j <;> fin_cases i <;>
      simp only [Fin.mk_one, Fin.zero_eta, ne_eq, not_true_eq_false] at hij ht ⊢
    · rw [v0, v1]
      simp only [Fin.zero_eta, v0, v1] at h1
      have : (x 0 - 1) ^ 3 < (t - 1) ^ 3 := Odd.strictMono_pow (by decide) (by linarith)
      simp
      linarith
    · rw [v0, v1]
      simp only [Fin.mk_one, v0, v1] at h0
      simp
      linarith

/-- Two buyers with `v_1 = x_1` and `v_2 = 2 x_1 + x_2`, and signals in `[0, 1]`. -/
def alwaysSecond : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = 0 then (if j = 0 then 1 else 0) else if j = 0 then 2 else 1)
    (fun _ => 1) (fun _ => one_pos) (fun i j => by split_ifs <;> norm_num)
    fun i => by fin_cases i <;> simp

/-- **The condition does not hold vacuously for a buyer who never wins** (Krishna, p. 147). With
`v_1 = x_1` and `v_2 = 2 x_1 + x_2` it is always efficient to give the object to buyer 2, and doing
so for free is a mechanism in which truth-telling is an efficient ex post equilibrium. But at
`x = 0` both values are equal and maximal, and `∂v_1/∂x_1 = 1 < 2 = ∂v_2/∂x_1`, so that even the
weak form of the single crossing condition fails. -/
theorem claim_10_vacuous_printed_false :
    (∃ x ∈ alwaysSecond.box, IsMaximal alwaysSecond.v x 0 ∧ IsMaximal alwaysSecond.v x 1 ∧
      alwaysSecond.dv 0 0 x < alwaysSecond.dv 1 0 x) ∧
    ∃ K : Mechanism (SignalOf alwaysSecond),
      IsExPostEq K (valueOf alwaysSecond) (truthful (SignalOf alwaysSecond)) ∧
        EfficientRule (valueOf alwaysSecond) K.alloc := by
  have hv : ∀ x : Fin 2 → ℝ, alwaysSecond.v 0 x = x 0 ∧ alwaysSecond.v 1 x = 2 * x 0 + x 1 := by
    intro x
    constructor
    · simp [alwaysSecond, Valuations.linear]
    · simp [alwaysSecond, Valuations.linear, Fin.sum_univ_two]
  refine ⟨⟨0, alwaysSecond.zero_mem, fun k => ?_, fun k => ?_, ?_⟩,
    ⟨fun _ i => if i = 1 then 1 else 0, fun _ _ => 0⟩, fun x i b => le_rfl, fun x => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [alwaysSecond.v_zero, alwaysSecond.v_zero]
  · rw [alwaysSecond.v_zero, alwaysSecond.v_zero]
  · change (1 : ℝ) < 2; norm_num
  · intro i; simp only; split_ifs <;> norm_num
  · simp
  · intro i hi k
    have : i = 1 := by by_contra h; simp [h] at hi
    rw [this]
    have h0 := (x 0).2.1
    have h1 := (x 1).2.1
    rw [valueOf, valueOf, (hv _).2]
    fin_cases k
    · refine (hv _).1.trans_le ?_
      linarith
    · exact (hv _).2.le

/-- Three buyers with `v_1 = x_1 + 2 x_3`, `v_2 = x_2 + x_3` and `v_3 = (v_1 + v_2) / 2`, and
signals in `[0, 2]`. -/
noncomputable def averagedThird : Valuations (Fin 3) :=
  Valuations.linear ![![1, 0, 2], ![0, 1, 1], ![1 / 2, 1 / 2, 3 / 2]] (fun _ => 2)
    (fun _ => two_pos) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff])
    fun i => by fin_cases i <;> simp

/-- **Violations in the interior with three buyers** (Krishna, pp. 147-148). With
`v_1 = x_1 + 2 x_3`, `v_2 = x_2 + x_3` and `v_3 = (v_1 + v_2) / 2`, some mechanism has truth-telling
as an efficient ex post equilibrium. At `x = (1/2, 1, 1/2)`, where no signal is extreme, all three
values are equal, but `∂v_3/∂x_3 = 3/2 < 2 = ∂v_1/∂x_3`. -/
theorem claim_10_three_way_printed_false :
    (∃ x ∈ averagedThird.box, (∀ j, 0 < x j ∧ x j < averagedThird.ω j) ∧
      (∀ j, IsMaximal averagedThird.v x j) ∧ averagedThird.dv 2 2 x < averagedThird.dv 0 2 x) ∧
    ∃ K : Mechanism (SignalOf averagedThird),
      IsExPostEq K (valueOf averagedThird) (truthful (SignalOf averagedThird)) ∧
        EfficientRule (valueOf averagedThird) K.alloc := by
  classical
  have hv : ∀ x : Fin 3 → ℝ, averagedThird.v 0 x = x 0 + 2 * x 2 ∧
      averagedThird.v 1 x = x 1 + x 2 ∧
      averagedThird.v 2 x = (x 0 + x 1 + 3 * x 2) / 2 := by
    intro x
    refine ⟨?_, ?_, ?_⟩ <;> simp [averagedThird, Valuations.linear, Fin.sum_univ_three]
    ring
  refine ⟨⟨![1 / 2, 1, 1 / 2], ⟨fun i => ?_, fun i => ?_⟩, fun j => ?_, fun j k => ?_, ?_⟩,
    ⟨fun x i => if (x 1 : ℝ) ≤ x 0 + x 2 then (if i = 0 then 1 else 0) else if i = 1 then 1 else 0,
      fun x i => if (x 1 : ℝ) ≤ x 0 + x 2 then
        (if i = 0 then max 0 ((x 1 : ℝ) - x 2) + 2 * x 2 else 0) else
        if i = 1 then (x 0 : ℝ) + 2 * x 2 else 0⟩, fun x i b => ?_,
    fun x => ⟨⟨fun i => ?_, ?_⟩, ?_⟩⟩
  · fin_cases i <;> simp
  · change _ ≤ (2 : ℝ); fin_cases i <;> norm_num
  · change _ ∧ _ < (2 : ℝ); fin_cases j <;> norm_num
  · have e0 := (hv ![1 / 2, 1, 1 / 2]).1
    have e1 := (hv ![1 / 2, 1, 1 / 2]).2.1
    have e2 := (hv ![1 / 2, 1, 1 / 2]).2.2
    simp at e0 e1 e2
    fin_cases j <;> fin_cases k <;> simp [e0, e1, e2] <;> norm_num
  · change (3 / 2 : ℝ) < 2; norm_num
  · have h0 := (b).2.1
    have e0 : valueOf averagedThird 0 x = x 0 + 2 * x 2 := (hv _).1
    have e1 : valueOf averagedThird 1 x = x 1 + x 2 := (hv _).2.1
    have h0 := (x 0).2.1
    have h1 := (x 1).2.1
    rw [playAt_truthful]
    fin_cases i
    · simp only [Fin.zero_eta, outcomePayoff, e0, Function.update_self, ne_eq,
        one_ne_zero, zero_ne_one, not_false_eq_true, Function.update_of_ne, ↓reduceIte,
        (by decide : (2 : Fin 3) ≠ 0)]
      rcases max_cases (0 : ℝ) ((x 1 : ℝ) - x 2) with hm | hm <;> split_ifs <;> linarith
    · simp only [Fin.mk_one, outcomePayoff, e1, Function.update_self, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true, Function.update_of_ne, ↓reduceIte,
        (by decide : (2 : Fin 3) ≠ 1)]
      split_ifs <;> linarith
    · simp [outcomePayoff]
  · simp only; split_ifs <;> norm_num
  · simp only; split_ifs <;> simp
  · intro i hi k
    have e0 : valueOf averagedThird 0 x = x 0 + 2 * x 2 := (hv _).1
    have e1 : valueOf averagedThird 1 x = x 1 + x 2 := (hv _).2.1
    have e2 : valueOf averagedThird 2 x = (x 0 + x 1 + 3 * x 2) / 2 := (hv _).2.2
    simp only at hi
    split_ifs at hi with hc h0 h1
    · rw [h0]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2] <;> linarith
    · exact absurd hi (lt_irrefl _)
    · rw [h1]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2] <;> linarith
    · exact absurd hi (lt_irrefl _)

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The generalized VCG mechanism, the second-price auction and the English auction

Krishna, *Auction Theory*, p. 150.

* `claim_10_private_second_price`: with private values the generalized VCG mechanism is the
  second-price auction in which everybody bids his value. `claim_10_private_dominant`:
  truth-telling is then optimal whatever the others report.
* `claim_10_two_buyers`: with two buyers the mechanism has the allocation, the price and the payoffs
  of the efficient equilibrium of the English auction in Proposition 9.1.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Private values -/

omit [DecidableEq ι] in
/-- Equal division is the allocation of a standard auction in which the bids are the values. -/
theorem equalShare_eq_winProb {X : ι → Type*} {v : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (h0 : ∀ i, 0 ≤ v i x) (i : ι) :
    equalShare v x i = PrivateValues.winProb 0 (fun k => v k x) i := by
  have hw : PrivateValues.winners 0 (fun k => v k x) = highBidders fun k => v k x := by
    ext k
    rw [PrivateValues.mem_winners, mem_highBidders]
    exact and_iff_right (h0 k)
  by_cases h : ∀ k, v k x ≤ v i x
  · rw [PrivateValues.winProb_of_mem (by rw [hw]; exact mem_highBidders.2 h), hw, equalShare]
    simp only [h, implies_true, ↓reduceIte]
  · rw [PrivateValues.winProb_of_notMem (by rw [hw]; exact fun h' => h (mem_highBidders.1 h')),
      equalShare]
    simp only [h, ↓reduceIte]

/-- **With private values the generalized VCG mechanism is the second-price auction** (Krishna,
p. 150). If `v_i(x) = u_i(x_i)`, the allocation and the payments at the reports `x` are those of the
second-price auction in which every buyer bids `u_i(x_i)`. -/
theorem claim_10_private_second_price [Nontrivial ι] {V : Valuations ι} {u : ι → ℝ → ℝ}
    (hu : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i)) (x : ∀ j, SignalOf V j) (i : ι) :
    (generalizedVCG V).alloc x i = PrivateValues.winProb 0 (fun k => u k (x k)) i ∧
      (generalizedVCG V).pay x i =
        (PrivateValues.secondPrice ι 0).payment (fun k => u k (x k)) i := by
  have hx := signal_mem_box V x
  have hb : (fun k => u k (x k)) = fun k => valueOf V k x := funext fun k => (hu k _ hx).symm
  have h0 : ∀ k, 0 ≤ valueOf V k x := fun k => V.v_nonneg k hx
  rw [hb]
  have ha := equalShare_eq_winProb h0 i
  refine ⟨ha, ?_⟩
  rw [equation_10_3, PrivateValues.secondPrice_payment]
  change equalShare (valueOf V) x i * _ = _
  rw [ha]
  by_cases hw : ∀ k, valueOf V k x ≤ valueOf V i x
  swap
  · have : PrivateValues.winProb 0 (fun k => valueOf V k x) i = 0 := by
      rw [← ha]
      exact le_antisymm (not_lt.1 fun hp => hw (equalShare_pos_iff.1 hp))
        ((efficientRule_equalShare (valueOf V) x).1.1 i)
    rw [this, zero_mul, zero_mul]
  congr 1
  have hne : (topSignals V i fun j => (x j : ℝ)).Nonempty :=
    ⟨x i, (x i).2, fun j _ => by rw [Function.update_eq_self]; exact hw j⟩
  have hl := pivotalSignal_isLeast V x i hne
  rw [hl.csInf_eq]
  set y : ℝ := (pivotalSignal (equalShare (valueOf V)) i x : ℝ)
  have hyb := Valuations.update_mem_Icc hx hl.1.1
  -- the others' values do not depend on `x_i`
  have hj : ∀ j, j ≠ i → V.v j (Function.update (fun j => (x j : ℝ)) i y) = valueOf V j x := by
    intro j hj
    rw [hu j _ hyb, Function.update_of_ne hj, ← hu j _ hx]
    rfl
  have hle : PrivateValues.highestRival (fun k => valueOf V k x) i ≤
      V.v i (Function.update (fun j => (x j : ℝ)) i y) :=
    (PrivateValues.highestRival_le_iff _ i _).2 fun j hne => (hj j hne).ge.trans (hl.1.2 j hne)
  obtain ⟨m, hm, hm'⟩ := PrivateValues.exists_highestRival_eq (fun k => valueOf V k x) i
  rw [max_eq_right (hm' ▸ h0 m)]
  refine le_antisymm ?_ hle
  rcases hl.1.1.1.eq_or_lt with h | h
  · have : V.v i (Function.update (fun j => (x j : ℝ)) i y) = 0 := by
      rw [hu i _ hyb, Function.update_self, ← V.v_zero i, hu i 0 V.zero_mem, ← h]
      rfl
    rw [this, hm']
    exact h0 m
  · obtain ⟨j, hne, he⟩ := claim_10_price V _ hx i hl h
    rw [← he, hj j hne]
    exact PrivateValues.le_highestRival (fun k => valueOf V k x) hne

/-- **With private values truth-telling is optimal in the generalized VCG mechanism whatever the
others report** (Krishna, p. 150), in the sense of dominance used in Chapter 2. -/
theorem claim_10_private_dominant [Nonempty ι] {V : Valuations ι} {u : ι → ℝ → ℝ}
    (hu : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i)) (S : SignalStructure (SignalOf V)) (i : ι) :
    (mechanismGame (generalizedVCG V) (valueOf V) S).IsAlwaysOptimal i
      (truthful (SignalOf V) i) :=
  have hV := averageCrossing_singleCrossing (private_averageCrossing V hu)
  (proposition_10_1 hV).1.isAlwaysOptimal (fun i x y h => by
    rw [valueOf, valueOf, hu i _ (signal_mem_box V x), hu i _ (signal_mem_box V y), h]) S i

/-! ### Two buyers -/

/-- Two buyers, `i` and `j`. If `j` leaves the English auction first, at the price `p`, then `p` is
the common value of both at the signals `(y, x_j)`, where `y = y_i(x_j)` is the smallest signal with
which `i` has the highest value. -/
theorem two_buyers_core (h2 : Fintype.card ι = 2) {V : Valuations ι} (hV : V.SingleCrossing)
    {x : ι → ℝ} (hx : x ∈ V.box) {i j : ι} (hij : j ≠ i)
    (hle : exitTime V V.ω j (x j) ≤ exitTime V V.ω i (x i)) :
    ∃ y, IsLeast (topSignals V i x) y ∧ y ≤ x i ∧
      (exitTime V V.ω j (x j) < exitTime V V.ω i (x i) → y < x i) ∧
      V.v i (Function.update x i y) = exitTime V V.ω j (x j) ∧
      V.v j (Function.update x i y) = exitTime V V.ω j (x j) := by
  have H := averageCrossing_hasBreakEvenPaths ((averageCrossing_iff_singleCrossing h2).2 hV)
  have hω := V.omega_mem
  have htwo : ∀ k, k = i ∨ k = j := by
    intro k
    by_contra h
    rw [not_or] at h
    have h3 : ({k, i, j} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair hij.symm]
    have := Finset.card_le_univ ({k, i, j} : Finset ι)
    omega
  have hp0 := exitTime_nonneg (V := V) (c := V.ω) j (x j)
  set p := exitTime V V.ω j (x j)
  have hj : breakEvenPath V V.ω p j = x j := breakEvenPath_exitTime H hω (hx.1 j) (hx.2 j)
  have hprof : breakEvenPath V V.ω p = Function.update x i (breakEvenPath V V.ω p i) := by
    funext k
    rcases htwo k with rfl | rfl
    · rw [Function.update_self]
    · rw [Function.update_of_ne hij, hj]
  have hvi := v_eq_of_le_exitTime H hω (hx.2 i) hp0 hle
  have hvj : V.v j (breakEvenPath V V.ω p) = p := v_exitTime H hω (hx.2 j)
  have hmem := breakEvenPath_mem H hω hp0
  have hyx : breakEvenPath V V.ω p i ≤ x i := by
    have := breakEvenPath_mono H hω hp0 hle i
    rwa [breakEvenPath_exitTime H hω (hx.1 i) (hx.2 i)] at this
  refine ⟨breakEvenPath V V.ω p i, ⟨⟨⟨hmem.1 i, hmem.2 i⟩, fun k hk => ?_⟩, fun z hz => ?_⟩, hyx,
    fun h => (lt_exitTime_iff H hω (hx.2 i) hp0).1 h, by rw [← hprof, hvi], by rw [← hprof, hvj]⟩
  · rw [(htwo k).resolve_left hk, ← hprof, hvi, hvj]
  · by_contra hlt
    rw [not_le] at hlt
    have hmax : IsMaximal V.v (Function.update x i z) i := by
      intro k
      rcases htwo k with rfl | rfl
      · exact le_rfl
      · exact hz.2 _ hij
    have := Valuations.singleCrossing_raise hV (Valuations.update_mem_Icc hx hz.1) hmax
      (by simpa using hlt) (hmem.2 i) hij
    rw [Function.update_idem, ← hprof, hvi, hvj] at this
    exact lt_irrefl _ this

/-- **With two buyers the generalized VCG mechanism is the direct mechanism of the English auction**
(Krishna, p. 150). Let the bidders in the English auction follow the efficient ex post equilibrium
of Proposition 9.1 (`breakEvenStrategy`). At every profile `x` of signals, the bidders who may get
the object in the auction are those with positive probability in the mechanism, with the same
probabilities; the auction price is the price `v_i(y_i(x_{-i}), x_{-i})` of (10.3); and payoffs
agree. -/
theorem claim_10_two_buyers (h2 : Fintype.card ι = 2) {V : Valuations ι} (hV : V.SingleCrossing) :
    (IsExPostEquilibrium V (breakEvenStrategy V) ∧ IsEfficient V (breakEvenStrategy V)) ∧
    ∀ (x : ∀ j, SignalOf V j) (i : ι),
      (generalizedVCG V).alloc x i =
          (if i ∈ winners (plansAt (breakEvenStrategy V) fun j => (x j : ℝ)) then
            ((winners (plansAt (breakEvenStrategy V) fun j => (x j : ℝ))).card : ℝ)⁻¹ else 0) ∧
        (i ∈ winners (plansAt (breakEvenStrategy V) fun j => (x j : ℝ)) →
          salePrice (plansAt (breakEvenStrategy V) fun j => (x j : ℝ)) =
            V.v i (Function.update (fun j => (x j : ℝ)) i
              (sInf (topSignals V i fun j => (x j : ℝ))))) ∧
        outcomePayoff (generalizedVCG V) (valueOf V) i x x =
          englishPayoff V (fun j => (x j : ℝ))
            (plansAt (breakEvenStrategy V) fun j => (x j : ℝ)) i := by
  have hA := (averageCrossing_iff_singleCrossing h2).2 hV
  have H := averageCrossing_hasBreakEvenPaths hA
  refine ⟨proposition_9_2_strategy hA, fun x i => ?_⟩
  have hx := signal_mem_box V x
  set xr : ι → ℝ := fun j => (x j : ℝ) with hxr
  obtain ⟨hw, hprice⟩ := twoBidder_outcome h2 (plansAt (breakEvenStrategy V) xr)
  have hbid : planBid (plansAt (breakEvenStrategy V) xr) = fun k => exitTime V V.ω k (xr k) := by
    funext k
    have : inferredCaps V Finset.univ 0 = V.ω := inferredCaps_eq H V.omega_mem (fun _ _ => rfl)
      fun k hk => absurd (Finset.mem_univ k) hk
    rw [planBid, plansAt, breakEvenStrategy, this]
    exact max_eq_left (exitTime_nonneg k _)
  have htwo : ∀ i : ι, ∃ j, j ≠ i ∧ ∀ k, k = i ∨ k = j := by
    intro i
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    refine ⟨j, hj, fun k => ?_⟩
    by_contra h
    rw [not_or] at h
    have h3 : ({k, i, j} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair hj.symm]
    have := Finset.card_le_univ ({k, i, j} : Finset ι)
    omega
  -- a bidder who may stay longest has the highest value, and conversely
  have hupper : ∀ i j, j ≠ i → exitTime V V.ω j (xr j) ≤ exitTime V V.ω i (xr i) →
      V.v j xr ≤ V.v i xr ∧
        (exitTime V V.ω j (xr j) < exitTime V V.ω i (xr i) → V.v j xr < V.v i xr) := by
    intro i j hij hle
    obtain ⟨y, hy, hyx, hylt, hvi, hvj⟩ := two_buyers_core h2 hV hx hij hle
    have hstrict : y < xr i → V.v j xr < V.v i xr := by
      intro hlt
      have hmax : IsMaximal V.v (Function.update xr i y) i := by
        intro k
        by_cases hk : k = i
        · rw [hk]
        · exact hy.1.2 k hk
      have := Valuations.singleCrossing_raise hV (Valuations.update_mem_Icc hx hy.1.1) hmax
        (by simpa using hlt) (hx.2 i) hij
      rwa [Function.update_idem, Function.update_eq_self] at this
    refine ⟨?_, fun h => hstrict (hylt h)⟩
    rcases hyx.eq_or_lt with h | h
    · rw [h, Function.update_eq_self] at hvi hvj
      rw [hvi, hvj]
    · exact (hstrict h).le
  have hset : highBidders (planBid (plansAt (breakEvenStrategy V) xr)) =
      highBidders fun k => valueOf V k x := by
    ext i
    rw [mem_highBidders, mem_highBidders, hbid]
    obtain ⟨j, hij, hk⟩ := htwo i
    constructor
    · intro h k
      rcases hk k with rfl | rfl
      · exact le_rfl
      · exact (hupper i k hij (h k)).1
    · intro h k
      rcases hk k with rfl | rfl
      · exact le_rfl
      · by_contra hlt
        exact absurd (h k) (not_le.2 ((hupper k i hij.symm (not_le.1 hlt).le).2 (not_le.1 hlt)))
  have ha : (generalizedVCG V).alloc x i =
      if i ∈ winners (plansAt (breakEvenStrategy V) xr) then
        ((winners (plansAt (breakEvenStrategy V) xr)).card : ℝ)⁻¹ else 0 := by
    rw [hw, hset]
    simp only [mem_highBidders]
    rfl
  have hp : i ∈ winners (plansAt (breakEvenStrategy V) xr) →
      salePrice (plansAt (breakEvenStrategy V) xr) =
        V.v i (Function.update xr i (sInf (topSignals V i xr))) := by
    intro hi
    obtain ⟨j, hij, -⟩ := htwo i
    rw [hprice i hi, rivalBid_two h2 _ hij, hbid]
    rw [hw, mem_highBidders, hbid] at hi
    obtain ⟨y, hy, -, -, hvi, -⟩ := two_buyers_core h2 hV hx hij (hi j)
    rw [hy.csInf_eq, hvi]
  refine ⟨ha, hp, ?_⟩
  rw [outcomePayoff, equation_10_3, ha, englishPayoff]
  split_ifs with hi
  · rw [hp hi, valueOf]
    ring
  · ring

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The generalized VCG mechanism with discrete signals

Krishna, *Auction Theory*, p. 151. Buyer `i` has one of the signals `0, Δ, ..., (t_i - 1) Δ`; they
are numbered by `Fin (t i)`.

* `DiscreteValuations`: the assumptions on the values; `SingleCrossing` is (10.4).
* The book says that truth-telling is an ex post equilibrium of the generalized VCG mechanism also
  with discrete signals. Under (10.4) this fails (`claim_10_discrete_printed_false`): two buyers can
  have the same highest value at consecutive signals of one of them, who then gains by reporting a
  higher signal, because this breaks the tie in his favour and leaves the price unchanged.
* `claim_10_discrete_strict`: it is true if a buyer with a maximal value has the only maximal value
  one step higher (`StrictCrossing`), as is implied by the condition for continuous signals.
* `claim_10_discrete`: under (10.4) as printed it is true if ties are broken by a fixed priority
  order (`priorityVCG`). The allocation is still efficient. This is the version used for
  Proposition 10.2.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} [DecidableEq ι]

/-- **Discrete signals and values** (Krishna, p. 151). `t i` is the number of signals of buyer `i`.
Values are nonnegative, `v_i(0) = 0`, `v_i` is nondecreasing in every signal and increasing in the
buyer's own signal; `z` is the signal after `x_j`. -/
structure DiscreteValuations (ι : Type*) [DecidableEq ι] where
  t : ι → ℕ
  v : ι → (∀ j, Fin (t j)) → ℝ
  nonneg : ∀ i x, 0 ≤ v i x
  v_zero : ∀ i x, (∀ j, (x j : ℕ) = 0) → v i x = 0
  mono : ∀ i j x (z : Fin (t j)), (z : ℕ) = x j + 1 → v i x ≤ v i (Function.update x j z)
  strict : ∀ i x (z : Fin (t i)), (z : ℕ) = x i + 1 → v i x < v i (Function.update x i z)

namespace DiscreteValuations

variable (W : DiscreteValuations ι)

/-- The signals of buyer `i`. -/
abbrev Signal (i : ι) : Type := Fin (W.t i)

/-- **The discrete single crossing condition (10.4)** (Krishna, p. 151). If the value of `i` is at
least that of `j`, this remains true after a one-step increase of the signal of `i`; and if it is
higher, it remains higher. -/
def SingleCrossing : Prop :=
  ∀ i j, j ≠ i → ∀ x (z : Fin (W.t i)), (z : ℕ) = x i + 1 →
    (W.v j x ≤ W.v i x → W.v j (Function.update x i z) ≤ W.v i (Function.update x i z)) ∧
      (W.v j x < W.v i x → W.v j (Function.update x i z) < W.v i (Function.update x i z))

/-- A stronger condition: if the value of `i` is at least that of `j`, it is higher than that of `j`
after a one-step increase of the signal of `i`. -/
def StrictCrossing : Prop :=
  ∀ i j, j ≠ i → ∀ x (z : Fin (W.t i)), (z : ℕ) = x i + 1 →
    W.v j x ≤ W.v i x → W.v j (Function.update x i z) < W.v i (Function.update x i z)

variable {W}

theorem StrictCrossing.singleCrossing (h : W.StrictCrossing) : W.SingleCrossing :=
  fun i j hij x z hz => ⟨fun h1 => (h i j hij x z hz h1).le, fun h1 => h i j hij x z hz h1.le⟩

end DiscreteValuations

omit [DecidableEq ι] in
/-- A property that passes from each signal to the next holds at all higher signals. -/
theorem signal_induction {n : ℕ} {P : Fin n → Prop} {s : Fin n} (hs : P s)
    (hstep : ∀ z z' : Fin n, (z' : ℕ) = z + 1 → P z → P z') {z : Fin n} (hz : s ≤ z) : P z := by
  obtain ⟨m, hm⟩ := z
  induction m, (show (s : ℕ) ≤ m from hz) using Nat.le_induction with
  | base => exact hs
  | succ k hk ih => exact hstep ⟨k, by omega⟩ _ rfl (ih (by omega) hk)

/-- A property that passes from each signal of buyer `i` to the next, and the profile one step
higher. -/
theorem signal_raise {t : ι → ℕ} {P : (∀ j, Fin (t j)) → Prop} {i : ι}
    (hstep : ∀ x (z : Fin (t i)), (z : ℕ) = x i + 1 → P x → P (Function.update x i z))
    {x : ∀ j, Fin (t j)} (hx : P x) {z : Fin (t i)} (hz : x i ≤ z) : P (Function.update x i z) := by
  refine signal_induction (P := fun z => P (Function.update x i z)) (s := x i)
    (by simpa using hx) (fun z z' h hP => ?_) hz
  have := hstep (Function.update x i z) z' (by simpa using h) hP
  rwa [Function.update_idem] at this

/-- Values are increasing in the own signal, whatever the distance. -/
theorem discrete_monotone (W : DiscreteValuations ι) (x : ∀ j, W.Signal j) (i : ι) :
    StrictMono fun z => W.v i (Function.update x i z) := by
  intro s z hz
  have h1 : (s : ℕ) + 1 ≤ z := hz
  have hs : (s : ℕ) + 1 < W.t i := lt_of_le_of_lt h1 z.2
  refine signal_induction
    (P := fun z => W.v i (Function.update x i s) < W.v i (Function.update x i z))
    (s := ⟨s + 1, hs⟩) ?_ (fun z z' h hP => hP.trans ?_) h1
  · simpa using W.strict i (Function.update x i s) ⟨s + 1, hs⟩ (by simp)
  · simpa using W.strict i (Function.update x i z) z' (by simpa using h)

/-- Winning signals have a smallest element, because there are finitely many signals. -/
theorem discrete_least {n : ℕ} {S : Set (Fin n)} (h : S.Nonempty) : ∃ y, IsLeast S y :=
  IsCompact.exists_isLeast (Set.toFinite S).isCompact h

variable [Fintype ι]

/-- **The generalized VCG mechanism with discrete signals** (Krishna, p. 151), with ties broken as
in (10.2): each buyer with the highest value has the same chance. -/
noncomputable def discreteVCG (W : DiscreteValuations ι) : Mechanism W.Signal :=
  thresholdMechanism W.v (equalShare W.v)

/-- **Discrete signals with strict crossing**: truth-telling is an efficient ex post equilibrium of
the generalized VCG mechanism with equal division of ties, and payoffs are nonnegative. -/
theorem claim_10_discrete_strict [Nonempty ι] {W : DiscreteValuations ι} (hW : W.StrictCrossing) :
    (IsExPostEq (discreteVCG W) W.v (truthful W.Signal) ∧
      ∀ x i, 0 ≤ outcomePayoff (discreteVCG W) W.v i x x) ∧
      EfficientRule W.v (discreteVCG W).alloc := by
  refine ⟨threshold_exPost (fun x i => (discrete_monotone W x i).monotone)
    (sharpThresholds_equalShare (fun x i z h hz k hk => ?_) fun x i h =>
      discrete_least ⟨x i, by simpa using h⟩), efficientRule_equalShare _⟩
  -- one step makes the inequality strict, and further steps keep it strict
  have h1 : (x i : ℕ) + 1 ≤ z := hz
  have hs : (x i : ℕ) + 1 < W.t i := lt_of_le_of_lt h1 z.2
  refine signal_induction
    (P := fun z => W.v k (Function.update x i z) < W.v i (Function.update x i z))
    (s := ⟨x i + 1, hs⟩) (hW i k hk x _ rfl (h k)) (fun z z' hz' hP => ?_) h1
  simpa using hW i k hk (Function.update x i z) z' (by simpa using hz') hP.le

/-! ### Priority among tied buyers -/

open Classical in
/-- The efficient rule that gives the object to the buyer with the lowest rank `r` among those with
the highest value. -/
noncomputable def priorityShare {ι : Type*} {X : ι → Type*} (r : ι → ℕ) (v : ι → (∀ j, X j) → ℝ)
    (x : ∀ j, X j) (i : ι) : ℝ :=
  if ∀ k, v k x ≤ v i x ∧ (v k x = v i x → r i ≤ r k) then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
/-- A buyer gets the object under the priority rule if and only if his value is maximal and nobody
with the same value has a lower rank. -/
theorem priorityShare_eq_one {X : ι → Type*} {r : ι → ℕ} {v : ι → (∀ j, X j) → ℝ}
    {x : ∀ j, X j} {i : ι} (h : ∀ k, v k x ≤ v i x ∧ (v k x = v i x → r i ≤ r k)) :
    priorityShare r v x i = 1 := by
  unfold priorityShare
  split_ifs
  rfl

omit [DecidableEq ι] [Fintype ι] in
theorem priorityShare_pos_iff {X : ι → Type*} {r : ι → ℕ} {v : ι → (∀ j, X j) → ℝ}
    {x : ∀ j, X j} {i : ι} :
    0 < priorityShare r v x i ↔ ∀ k, v k x ≤ v i x ∧ (v k x = v i x → r i ≤ r k) := by
  unfold priorityShare
  split_ifs with h
  · exact iff_of_true one_pos h
  · exact iff_of_false (lt_irrefl _) h

omit [DecidableEq ι] in
/-- The priority rule is efficient if no two buyers have the same rank. -/
theorem efficientRule_priorityShare [Nonempty ι] {X : ι → Type*} {r : ι → ℕ}
    (hr : Function.Injective r) (v : ι → (∀ j, X j) → ℝ) : EfficientRule v (priorityShare r v) := by
  classical
  intro x
  obtain ⟨m, hm⟩ := Finite.exists_max fun k => v k x
  obtain ⟨w, hw, hwm⟩ := (Finset.univ.filter fun k => v k x = v m x).exists_min_image r
    ⟨m, by simp⟩
  have hwx : v w x = v m x := (Finset.mem_filter.1 hw).2
  have hwin : ∀ k, v k x ≤ v w x ∧ (v k x = v w x → r w ≤ r k) := fun k =>
    ⟨hwx ▸ hm k, fun h => hwm k (Finset.mem_filter.2 ⟨Finset.mem_univ k, h.trans hwx⟩)⟩
  have huniq : ∀ i, (∀ k, v k x ≤ v i x ∧ (v k x = v i x → r i ≤ r k)) → i = w := by
    intro i hi
    have he := le_antisymm (hi w).1 (hwin i).1
    exact hr (le_antisymm ((hi w).2 he) ((hwin i).2 he.symm))
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi k => (priorityShare_pos_iff.1 hi k).1⟩
  · unfold priorityShare; split_ifs <;> norm_num
  · rw [Finset.sum_eq_single w (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ w) h]
    · exact priorityShare_eq_one hwin
    · exact le_antisymm (not_lt.1 fun h => hk (huniq k (priorityShare_pos_iff.1 h)))
        (by unfold priorityShare; split_ifs <;> norm_num)

/-- **The generalized VCG mechanism with priorities**: the object goes to a buyer with the highest
value, the one with the lowest rank if there are several, and he pays his value at the smallest
signal with which he would get it. -/
noncomputable def priorityVCG (r : ι → ℕ) (W : DiscreteValuations ι) : Mechanism W.Signal :=
  thresholdMechanism W.v (priorityShare r W.v)

/-- **Discrete signals** (Krishna, p. 151). Under the discrete single crossing condition (10.4)
truth-telling is an efficient ex post equilibrium of the generalized VCG mechanism with priorities,
and payoffs are nonnegative. -/
theorem claim_10_discrete [Nonempty ι] {W : DiscreteValuations ι} (hW : W.SingleCrossing)
    {r : ι → ℕ} (hr : Function.Injective r) :
    (IsExPostEq (priorityVCG r W) W.v (truthful W.Signal) ∧
      ∀ x i, 0 ≤ outcomePayoff (priorityVCG r W) W.v i x x) ∧
      EfficientRule W.v (priorityVCG r W).alloc := by
  have he := efficientRule_priorityShare hr W.v
  refine ⟨threshold_exPost (fun x i => (discrete_monotone W x i).monotone)
    ⟨fun x i => (he x).1.1 i, he.le_one, fun x i h => discrete_least ⟨x i, by simpa using h⟩,
      fun x i z h hz => ?_⟩, he⟩
  have hstep := signal_raise
    (P := fun x => ∀ k, W.v k x ≤ W.v i x ∧ (W.v k x = W.v i x → r i ≤ r k)) (i := i)
    (fun x z hz hP k => ?_) (priorityShare_pos_iff.1 h) hz.le
  · exact priorityShare_eq_one hstep
  · by_cases hk : k = i
    · rw [hk]; exact ⟨le_rfl, fun _ => le_rfl⟩
    · obtain ⟨h1, h2⟩ := hW i k hk x z hz
      refine ⟨h1 (hP k).1, fun heq => ?_⟩
      rcases (hP k).1.lt_or_eq with hlt | h3
      · exact absurd heq (h2 hlt).ne
      · exact (hP k).2 h3

/-! ### Equal division of ties under (10.4) -/

/-- Two buyers with three signals each and the values `v_1 = x_1` and `v_2 = min(x_1, 1) + x_2`. -/
def tiedValues : DiscreteValuations (Fin 2) where
  t _ := 3
  v i x := if i = 0 then ((x 0 : ℕ) : ℝ) else ((min (x 0 : ℕ) 1 + (x 1 : ℕ) : ℕ) : ℝ)
  nonneg i x := by split_ifs <;> positivity
  v_zero i x h := by simp [h]
  mono i j x z hz := by
    have h2 : (z : ℕ) < 3 := z.2
    fin_cases i <;> fin_cases j <;> simp [hz]
  strict i x z hz := by
    fin_cases i <;> simp [hz]

theorem tiedValues_v (x : ∀ j, tiedValues.Signal j) : tiedValues.v 0 x = ((x 0 : ℕ) : ℝ) ∧
    tiedValues.v 1 x = ((min (x 0 : ℕ) 1 + (x 1 : ℕ) : ℕ) : ℝ) := ⟨rfl, rfl⟩

theorem tiedValues_singleCrossing : tiedValues.SingleCrossing := by
  have key : ∀ i j x (z : tiedValues.Signal i), j ≠ i → (z : ℕ) = x i + 1 → i = 0 →
      (tiedValues.v j x ≤ tiedValues.v i x →
        tiedValues.v j (Function.update x i z) ≤ tiedValues.v i (Function.update x i z)) ∧
      (tiedValues.v j x < tiedValues.v i x →
        tiedValues.v j (Function.update x i z) < tiedValues.v i (Function.update x i z)) := by
    rintro i j x z hij hz rfl
    have hj : j = 1 := by omega
    subst hj
    simp only [(tiedValues_v _).1, (tiedValues_v _).2, Function.update_self, ne_eq, hij,
      not_false_eq_true, Function.update_of_ne, hz]
    norm_cast
    omega
  have key' : ∀ i j x (z : tiedValues.Signal i), j ≠ i → (z : ℕ) = x i + 1 → i = 1 →
      (tiedValues.v j x ≤ tiedValues.v i x →
        tiedValues.v j (Function.update x i z) ≤ tiedValues.v i (Function.update x i z)) ∧
      (tiedValues.v j x < tiedValues.v i x →
        tiedValues.v j (Function.update x i z) < tiedValues.v i (Function.update x i z)) := by
    rintro i j x z hij hz rfl
    have hj : j = 0 := by omega
    subst hj
    simp only [(tiedValues_v _).1, (tiedValues_v _).2, Function.update_self, ne_eq, hij,
      not_false_eq_true, Function.update_of_ne, hz]
    norm_cast
    omega
  intro i j hij x z hz
  rcases (by omega : i = 0 ∨ i = 1) with hi | hi
  · exact key i j x z hij hz hi
  · exact key' i j x z hij hz hi

/-- **The claim for discrete signals is false as printed** (Krishna, p. 151, "the same is true when
they are discrete variables"). The values `tiedValues` satisfy the discrete single crossing
condition (10.4). At the signals `(1, 0)` both values are `1`. If buyer 1 tells the truth, he gets
the object with probability `1/2` at the price `v_1(0, 0) = 0`. If he reports the signal `2`, he
gets it for sure at the same price. -/
theorem claim_10_discrete_printed_false : tiedValues.SingleCrossing ∧
    ¬ IsExPostEq (discreteVCG tiedValues) tiedValues.v (truthful tiedValues.Signal) := by
  refine ⟨tiedValues_singleCrossing, fun h => ?_⟩
  let s : ∀ j n, n < 3 → tiedValues.Signal j := fun j n hn => ⟨n, hn⟩
  let b : ∀ j, tiedValues.Signal j := fun j => s j 0 (by norm_num)
  have e0 : ∀ z : tiedValues.Signal 0,
      tiedValues.v 0 (Function.update b 0 z) = ((z : ℕ) : ℝ) := fun z => rfl
  have e1 : ∀ z : tiedValues.Signal 0,
      tiedValues.v 1 (Function.update b 0 z) = ((min (z : ℕ) 1 : ℕ) : ℝ) := fun z => rfl
  have hle : ∀ z : tiedValues.Signal 0, (z : ℕ) ≤ 1 → ∀ k, tiedValues.v k (Function.update b 0 z) =
      tiedValues.v 0 (Function.update b 0 z) := by
    intro z hz k
    rcases (by omega : k = 0 ∨ k = 1) with hk | hk
    · rw [hk]
    · rw [hk, e0, e1, min_eq_left hz]
  set x := Function.update b 0 (s 0 1 (by norm_num)) with hx
  have hu : ∀ z, Function.update x 0 z = Function.update b 0 z :=
    fun z => Function.update_idem _ _ _
  have hl : IsLeast {z | 0 < equalShare tiedValues.v (Function.update x 0 z) 0}
      (s 0 0 (by norm_num)) := by
    refine ⟨equalShare_pos_iff.2 fun k => ?_, fun z _ => Nat.zero_le _⟩
    rw [hu, hle _ (Nat.zero_le 1)]
  have t1 := threshold_payoff (v := tiedValues.v) hl (s 0 1 (by norm_num))
  have t2 := threshold_payoff (v := tiedValues.v) hl (s 0 2 (by norm_num))
  have s1 : equalShare tiedValues.v x 0 = 1 / 2 := by
    refine ((equation_10_2 _ _ 0).2.2 fun k => (hle _ le_rfl k).le).trans ?_
    rw [Finset.filter_true_of_mem fun k _ => hle _ le_rfl k]
    simp
  have s2 : equalShare tiedValues.v (Function.update x 0 (s 0 2 (by norm_num))) 0 = 1 := by
    refine (equation_10_2 _ _ 0).1 fun k hk => ?_
    have : k = 1 := by omega
    rw [this, hu, e0, e1]
    change ((min 2 1 : ℕ) : ℝ) < ((2 : ℕ) : ℝ)
    norm_num
  have h1 := h x 0 (s 0 2 (by norm_num))
  rw [playAt_truthful, discreteVCG, t2, s2] at h1
  rw [show Function.update x 0 (s 0 1 (by norm_num)) = x from hu _, s1] at t1
  have v1 : tiedValues.v 0 x = 1 := (e0 _).trans (by simp [s])
  have v0 : tiedValues.v 0 (Function.update x 0 (s 0 0 (by norm_num))) = 0 := by
    rw [hu, e0]; simp [s]
  rw [t1, v1, v0] at h1
  norm_num at h1

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Correlated discrete signals: beliefs, interim payoffs and revenue

Krishna, *Auction Theory*, Section 10.2, pp. 151-152. Each buyer has finitely many signals.

* `SignalLaw`: the joint distribution of the signals; `marginal` and `beliefs`, the matrix `Π_i` of
  the conditional probabilities `π(x_{-i} | x_i)`.
* `interimPayoff` and `IsBayesEq`: expected payoffs given the own signal, and Bayesian-Nash
  equilibrium of any mechanism.
* `revenue_add_payoffs`: revenue and expected payoffs add up to the expected value of the object to
  the buyer who gets it. `revenue_le_surplus`: no feasible and individually rational mechanism earns
  more than the expected highest value; `extraction_consequences` describes the case of equality.
* `exists_lottery`: if `Π_i` has full row rank, every vector is of the form `Π_i c`.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X B : ι → Type*} [∀ i, Fintype (X i)]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
variable (X) in
/-- The profiles `x_{-i}` of the signals of the buyers other than `i`. -/
abbrev OthersSignals (i : ι) : Type _ := ∀ j : {j // j ≠ i}, X j

/-- The profile `(x_i, x_{-i})`. -/
def glue (i : ι) (s : X i) (y : OthersSignals X i) : ∀ j, X j := (Equiv.piSplitAt i X).symm (s, y)

omit [Fintype ι] [∀ i, Fintype (X i)] in
@[simp]
theorem glue_self (i : ι) (s : X i) (y : OthersSignals X i) : glue i s y i = s := by
  simp [glue]

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem glue_ne (i : ι) (s : X i) (y : OthersSignals X i) (j : {j // j ≠ i}) :
    glue i s y j = y j := by
  simp [glue, j.2]

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem glue_eta (i : ι) (x : ∀ j, X j) : glue i (x i) (fun j => x j) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · exact glue_ne i _ _ ⟨j, h⟩

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem glue_update (i : ι) (s z : X i) (y : OthersSignals X i) :
    Function.update (glue i s y) i z = glue i z y := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h, glue_ne i s y ⟨j, h⟩, glue_ne i z y ⟨j, h⟩]

/-- Sums over all profiles, one buyer's signal at a time. -/
theorem sum_glue (i : ι) (f : (∀ j, X j) → ℝ) :
    ∑ x, f x = ∑ s, ∑ y : OthersSignals X i, f (glue i s y) := by
  rw [← Fintype.sum_prod_type' fun s y => f (glue i s y)]
  exact (Equiv.sum_comp (Equiv.piSplitAt i X).symm f).symm

/-- The profile of the signals `a` and `b` of two buyers. -/
def pairUp {X : Fin 2 → Type*} (a : X 0) (b : X 1) : ∀ j, X j := (piFinTwoEquiv X).symm (a, b)

theorem pairUp_zero {X : Fin 2 → Type*} (a : X 0) (b : X 1) : pairUp a b 0 = a := rfl

theorem pairUp_one {X : Fin 2 → Type*} (a : X 0) (b : X 1) : pairUp a b 1 = b := rfl

/-- Sums over the profiles of two buyers. -/
theorem sum_pairUp {X : Fin 2 → Type*} [∀ i, Fintype (X i)] (f : (∀ j, X j) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, f (pairUp a b) := by
  rw [← Fintype.sum_prod_type' fun a b => f (pairUp a b)]
  exact (Equiv.sum_comp (piFinTwoEquiv X).symm f).symm

omit [∀ i, Fintype (X i)] in
variable (X) in
/-- **The joint distribution of the signals** (Krishna, p. 151). The signals may be correlated. -/
structure SignalLaw [∀ i, Fintype (X i)] where
  p : (∀ j, X j) → ℝ
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

variable (P : SignalLaw X)

/-- The probability that buyer `i` has the signal `s`. -/
def SignalLaw.marginal (i : ι) (s : X i) : ℝ := ∑ y : OthersSignals X i, P.p (glue i s y)

/-- **The matrix of beliefs** `Π_i` (Krishna, p. 152): the row of the signal `s` consists of the
conditional probabilities `π(x_{-i} | s)`. If `s` has probability zero, the row is zero. -/
noncomputable def SignalLaw.beliefs (i : ι) : Matrix (X i) (OthersSignals X i) ℝ :=
  Matrix.of fun s y => P.p (glue i s y) / P.marginal i s

variable {P}

theorem SignalLaw.marginal_nonneg (i : ι) (s : X i) : 0 ≤ P.marginal i s :=
  Finset.sum_nonneg fun _ _ => P.nonneg _

theorem SignalLaw.p_le_marginal (i : ι) (x : ∀ j, X j) : P.p x ≤ P.marginal i (x i) := by
  have := Finset.single_le_sum (f := fun y : OthersSignals X i => P.p (glue i (x i) y))
    (fun _ _ => P.nonneg _) (Finset.mem_univ fun j : {j // j ≠ i} => x j)
  rwa [glue_eta] at this

theorem SignalLaw.beliefs_nonneg (i : ι) (s : X i) (y : OthersSignals X i) :
    0 ≤ P.beliefs i s y := div_nonneg (P.nonneg _) (P.marginal_nonneg i s)

/-- The joint probability is the marginal probability times the conditional one. -/
theorem SignalLaw.marginal_mul_beliefs (i : ι) (s : X i) (y : OthersSignals X i) :
    P.marginal i s * P.beliefs i s y = P.p (glue i s y) := by
  by_cases h : P.marginal i s = 0
  · have := P.p_le_marginal i (glue i s y)
    rw [glue_self, h] at this
    rw [h, zero_mul]
    exact le_antisymm (P.nonneg _) this
  · exact mul_div_cancel₀ _ h

/-- Each row of `Π_i` adds up to one. -/
theorem SignalLaw.sum_beliefs {i : ι} {s : X i} (h : P.marginal i s ≠ 0) :
    ∑ y, P.beliefs i s y = 1 := by
  change ∑ y, P.p (glue i s y) / P.marginal i s = 1
  rw [← Finset.sum_div]
  exact div_self h

/-! ### Payoffs and equilibrium -/

variable (P)

/-- The expected payoff of buyer `i` with the signal `s` who sends the message `b`, when the others
follow the strategies `β`. -/
noncomputable def interimPayoff (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i)
    (i : ι) (s : X i) (b : B i) : ℝ :=
  ∑ y, P.beliefs i s y *
    outcomePayoff Γ v i (Function.update (playAt β (glue i s y)) i b) (glue i s y)

/-- **Bayesian-Nash equilibrium** of a mechanism: no buyer has a better message at any signal. For
truthful strategies in a direct mechanism this is incentive compatibility. -/
def IsBayesEq (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i) : Prop :=
  ∀ i s b, interimPayoff P Γ v β i s b ≤ interimPayoff P Γ v β i s (β i s)

/-- The seller's expected revenue. -/
def revenue (Γ : Mechanism B) (β : ∀ i, X i → B i) : ℝ := ∑ x, P.p x * ∑ i, Γ.pay (playAt β x) i

/-- The expected highest value: the largest total surplus. -/
noncomputable def surplus (v : ι → (∀ j, X j) → ℝ) : ℝ := ∑ x, P.p x * ⨆ i, v i x

variable {P}

/-- The expected payoff from the prescribed message. -/
theorem interimPayoff_self (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i)
    (i : ι) (s : X i) : interimPayoff P Γ v β i s (β i s) =
      ∑ y, P.beliefs i s y * outcomePayoff Γ v i (playAt β (glue i s y)) (glue i s y) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← playAt_update_signal, glue_update]

/-- An ex post equilibrium is a Bayesian-Nash equilibrium whatever the distribution of the
signals. -/
theorem IsExPostEq.isBayesEq {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (h : IsExPostEq Γ v β) (P : SignalLaw X) : IsBayesEq P Γ v β := by
  intro i s b
  rw [interimPayoff_self]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h (glue i s y) i b) (P.beliefs_nonneg i s y)

/-- Expected payoffs before the signals are known. -/
theorem sum_marginal_payoff (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i)
    (i : ι) : ∑ s, P.marginal i s * interimPayoff P Γ v β i s (β i s) =
      ∑ x, P.p x * outcomePayoff Γ v i (playAt β x) x := by
  rw [sum_glue i]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [interimPayoff_self, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, P.marginal_mul_beliefs]

/-- **Revenue and payoffs share the value of the object**: revenue plus all expected payoffs is the
expected value of the object to the buyer who gets it. -/
theorem revenue_add_payoffs (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i) :
    revenue P Γ β + ∑ i, ∑ s, P.marginal i s * interimPayoff P Γ v β i s (β i s) =
      ∑ x, P.p x * ∑ i, Γ.alloc (playAt β x) i * v i x := by
  simp only [sum_marginal_payoff]
  rw [Finset.sum_comm, revenue, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [outcomePayoff]
  ring

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- The value of the object to the buyer who gets it is at most the highest value, if the object is
allocated with total probability at most one and values are nonnegative. -/
theorem alloc_value_le {v : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j} (hv : ∀ i, 0 ≤ v i x)
    {a : ι → ℝ} (ha : a ∈ saleAlloc ι) : ∑ i, a i * v i x ≤ ⨆ i, v i x := by
  have hle : ∀ i, v i x ≤ ⨆ i, v i x := fun i =>
    le_ciSup (Finite.bddAbove_range fun i => v i x) i
  have h0 : 0 ≤ ⨆ i, v i x := Real.iSup_nonneg hv
  calc ∑ i, a i * v i x ≤ ∑ i, a i * ⨆ i, v i x :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (ha.1 i)
    _ = (∑ i, a i) * ⨆ i, v i x := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ⨆ i, v i x := mul_le_mul_of_nonneg_right ha.2 h0
    _ = ⨆ i, v i x := one_mul _

/-- **The best possible outcome for the seller** (Krishna, p. 151): no mechanism in which the buyers
participate voluntarily, whatever its messages and its strategies, has a higher expected revenue
than the expected highest value. The seller may keep the object. -/
theorem revenue_le_surplus {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (hv : ∀ i x, 0 ≤ v i x) (hf : ∀ b, Γ.alloc b ∈ saleAlloc ι)
    (hir : ∀ i s, 0 ≤ interimPayoff P Γ v β i s (β i s)) : revenue P Γ β ≤ surplus P v := by
  have h1 := revenue_add_payoffs (P := P) Γ v β
  have h2 : 0 ≤ ∑ i, ∑ s, P.marginal i s * interimPayoff P Γ v β i s (β i s) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (P.marginal_nonneg i s) (hir i s)
  have h3 : ∑ x, P.p x * ∑ i, Γ.alloc (playAt β x) i * v i x ≤ surplus P v :=
    Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (alloc_value_le (fun i => hv i x) (hf _)) (P.nonneg x)
  linarith

/-- **Full extraction** means that expected payoffs are zero and the allocation is efficient: if the
revenue is the expected highest value, then at every signal of positive probability the expected
payoff is zero, and at every profile of positive probability the value of the object to the buyer
who gets it is the highest value. -/
theorem extraction_consequences {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (hv : ∀ i x, 0 ≤ v i x) (hf : ∀ b, Γ.alloc b ∈ saleAlloc ι)
    (hir : ∀ i s, 0 ≤ interimPayoff P Γ v β i s (β i s)) (h : revenue P Γ β = surplus P v) :
    (∀ i s, 0 < P.marginal i s → interimPayoff P Γ v β i s (β i s) = 0) ∧
      ∀ x, 0 < P.p x → ∑ i, Γ.alloc (playAt β x) i * v i x = ⨆ i, v i x := by
  have h1 := revenue_add_payoffs (P := P) Γ v β
  have hn : ∀ i ∈ Finset.univ, 0 ≤ ∑ s, P.marginal i s * interimPayoff P Γ v β i s (β i s) :=
    fun i _ => Finset.sum_nonneg fun s _ => mul_nonneg (P.marginal_nonneg i s) (hir i s)
  have hle : ∀ x ∈ Finset.univ, P.p x * ∑ i, Γ.alloc (playAt β x) i * v i x ≤
      P.p x * ⨆ i, v i x := fun x _ =>
    mul_le_mul_of_nonneg_left (alloc_value_le (fun i => hv i x) (hf _)) (P.nonneg x)
  have h2 := Finset.sum_nonneg hn
  have h3 := Finset.sum_le_sum hle
  rw [h, surplus] at h1
  constructor
  · intro i s hs
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 (by linarith) i (Finset.mem_univ i)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
      mul_nonneg (P.marginal_nonneg i s) (hir i s)).1 h4 s (Finset.mem_univ s)
    exact (mul_eq_zero.1 h5).resolve_left hs.ne'
  · intro x hx
    have h4 := (Finset.sum_eq_sum_iff_of_le hle).1 (by linarith) x (Finset.mem_univ x)
    exact mul_left_cancel₀ hx.ne' h4

/-- Conversely, if the allocation is efficient and all expected payoffs are zero, the revenue is the
expected highest value. -/
theorem revenue_eq_surplus {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (he : EfficientRule v fun x => Γ.alloc (playAt β x))
    (h0 : ∀ i s, interimPayoff P Γ v β i s (β i s) = 0) : revenue P Γ β = surplus P v := by
  have h1 := revenue_add_payoffs (P := P) Γ v β
  simp only [h0, mul_zero, Finset.sum_const_zero, add_zero] at h1
  rw [h1, surplus]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have hx := he x
  have h2 : ∀ i, Γ.alloc (playAt β x) i * v i x = Γ.alloc (playAt β x) i * ⨆ i, v i x := by
    intro i
    rcases (hx.1.1 i).eq_or_lt with h | h
    · simp only at h
      rw [← h, zero_mul, zero_mul]
    · have : Nonempty ι := ⟨i⟩
      rw [le_antisymm (le_ciSup (Finite.bddAbove_range fun i => v i x) i) (ciSup_le (hx.2 i h))]
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul, hx.1.2, one_mul]

/-! ### Full rank -/

/-- **Full row rank** (Krishna, p. 152): if the rank of `Π_i` is the number `t_i` of signals of
buyer `i`, then for every vector `u` there is `c` with `Π_i c = u`. -/
theorem exists_lottery {i : ι} (h : (P.beliefs i).rank = Fintype.card (X i)) (u : X i → ℝ) :
    ∃ c : OthersSignals X i → ℝ, ∀ s, ∑ y, P.beliefs i s y * c y = u s := by
  have htop : (P.beliefs i).mulVecLin.range = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Module.finrank_fintype_fun_eq_card, ← h]
    rfl
  obtain ⟨c, hc⟩ := LinearMap.range_eq_top.1 htop u
  exact ⟨c, fun s => congrFun hc s⟩

/-- If `Π_i` has full row rank, all signals of buyer `i` have positive probability. -/
theorem marginal_pos_of_rank {i : ι} (h : (P.beliefs i).rank = Fintype.card (X i)) (s : X i) :
    0 < P.marginal i s := by
  obtain ⟨c, hc⟩ := exists_lottery h fun _ => 1
  refine lt_of_le_of_ne (P.marginal_nonneg i s) fun h0 => ?_
  have h1 := hc s
  have h2 : ∀ y, P.beliefs i s y = 0 := fun y => by
    change P.p (glue i s y) / P.marginal i s = 0
    rw [← h0, div_zero]
  simp [h2] at h1

/-- Full row rank requires that buyer `i` has at most as many signals as there are profiles of the
others' signals, `t_i ≤ ∏_{j ≠ i} t_j`. -/
theorem card_le_of_rank {i : ι} (h : (P.beliefs i).rank = Fintype.card (X i)) :
    Fintype.card (X i) ≤ ∏ j : {j // j ≠ i}, Fintype.card (X j) := by
  classical
  rw [← h, ← Fintype.card_pi]
  exact Matrix.rank_le_card_width _

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Full surplus extraction

Krishna, *Auction Theory*, Section 10.2, pp. 151-153.

* `withLottery K c`: the mechanism `K` with the additional payments `c_i(x_{-i})`. This keeps
  truth-telling an ex post equilibrium (`withLottery_exPost`) and lowers the expected payoffs by
  `Π_i c_i` (`withLottery_payoff`).
* `cremer_mcLean`: whenever the matrices of beliefs have full row rank, *every* direct mechanism in
  which truth-telling is an ex post equilibrium can be changed in this way so that all expected
  payoffs are zero.
* `proposition_10_2`: Proposition 10.2, from the generalized VCG mechanism with priorities.
  `proposition_10_2_optimal`: its revenue is the expected highest value, which no feasible and
  individually rational mechanism exceeds. `proposition_10_2_strict`: with the generalized VCG
  mechanism as printed, under the stronger crossing condition that it needs.
* `claim_10_private_extraction`: with private values the optimal mechanism is the second-price
  auction with the payments `c_i(x_{-i})` added, and truth-telling is optimal whatever the others
  report. `claim_10_private_price` and `claim_10_private_price_printed_false` compare the payment
  (10.3) with that of the second-price auction.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  {P : SignalLaw X}

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- **The Crémer-McLean payments** (Krishna, p. 152): buyer `i` pays `c_i(x_{-i})` in addition to
his payment in the mechanism `K`. -/
def withLottery (K : Mechanism X) (c : ∀ i, OthersSignals X i → ℝ) : Mechanism X where
  alloc := K.alloc
  pay x i := K.pay x i + c i fun j => x j

omit [Fintype ι] [∀ i, Fintype (X i)] in
/-- Truth-telling remains an ex post equilibrium, because the additional payment does not depend on
the buyer's own report (Krishna, pp. 152-153). -/
theorem withLottery_exPost {K : Mechanism X} {v : ι → (∀ j, X j) → ℝ}
    (h : IsExPostEq K v (truthful X)) (c : ∀ i, OthersSignals X i → ℝ) :
    IsExPostEq (withLottery K c) v (truthful X) := by
  intro x i z
  have h1 := h x i z
  have h2 : (fun j : {j // j ≠ i} => Function.update x i z j) = fun j : {j // j ≠ i} => x j :=
    funext fun j => Function.update_of_ne j.2 _ _
  rw [playAt_truthful] at h1 ⊢
  simp only [outcomePayoff, withLottery] at h1 ⊢
  rw [h2]
  linarith

/-- The lottery `c_i` lowers the expected payoff with the signal `s` by its expected value given
`s`. -/
theorem withLottery_payoff (K : Mechanism X) (v : ι → (∀ j, X j) → ℝ)
    (c : ∀ i, OthersSignals X i → ℝ) (i : ι) (s : X i) :
    interimPayoff P (withLottery K c) v (truthful X) i s s =
      interimPayoff P K v (truthful X) i s s - ∑ y, P.beliefs i s y * c i y := by
  have h1 := interimPayoff_self (P := P) (withLottery K c) v (truthful X) i s
  have h2 := interimPayoff_self (P := P) K v (truthful X) i s
  simp only [truthful] at h1 h2
  refine h1.trans ?_
  refine Eq.trans ?_ (congrArg (· - _) h2.symm)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h3 : (fun j : {j // j ≠ i} => glue i s y j) = y := funext fun j => glue_ne i s y j
  have h4 : (withLottery K c).pay (playAt (truthful X) (glue i s y)) i =
      K.pay (playAt (truthful X) (glue i s y)) i + c i y :=
    congrArg (fun z => K.pay (playAt (truthful X) (glue i s y)) i + c i z) h3
  rw [outcomePayoff, h4, outcomePayoff]
  simp only [withLottery]
  ring

/-- **The construction of Crémer and McLean** (Krishna, pp. 152-153). Let truth-telling be an ex
post equilibrium of the direct mechanism `K`, for any values, and let every matrix of beliefs have
full row rank. Then there are payments `c_i(x_{-i})` that make every expected payoff zero and keep
truth-telling an ex post equilibrium. -/
theorem cremer_mcLean {K : Mechanism X} {v : ι → (∀ j, X j) → ℝ}
    (h : IsExPostEq K v (truthful X))
    (hrank : ∀ i, (P.beliefs i).rank = Fintype.card (X i)) :
    ∃ c : ∀ i, OthersSignals X i → ℝ, IsExPostEq (withLottery K c) v (truthful X) ∧
      ∀ i s, interimPayoff P (withLottery K c) v (truthful X) i s s = 0 := by
  choose c hc using fun i =>
    exists_lottery (hrank i) fun s => interimPayoff P K v (truthful X) i s s
  exact ⟨c, withLottery_exPost h c, fun i s => by rw [withLottery_payoff, hc, sub_self]⟩

/-- Some order of the buyers, used to break ties. -/
noncomputable def buyerRank (ι : Type*) [Fintype ι] (i : ι) : ℕ := Fintype.equivFin ι i

omit [DecidableEq ι] in
theorem buyerRank_injective : Function.Injective (buyerRank ι) :=
  Fin.val_injective.comp (Fintype.equivFin ι).injective

/-- **Proposition 10.2** (Krishna, p. 152). Suppose signals are discrete, the values satisfy the
single crossing condition (10.4), and every matrix of beliefs `Π_i` has full row rank `t_i`. Then
there is a direct mechanism in which truth-telling is an ex post equilibrium, the allocation is
efficient, and the expected payoff of every buyer is zero at every signal. It is the generalized VCG
mechanism with the additional payments `c_i(x_{-i})`, where ties are broken by priority, not at
random: see `claim_10_discrete_printed_false`. -/
theorem proposition_10_2 [Nonempty ι] {W : DiscreteValuations ι} (hW : W.SingleCrossing)
    {P : SignalLaw W.Signal} (hrank : ∀ i, (P.beliefs i).rank = W.t i) :
    ∃ c : ∀ i, OthersSignals W.Signal i → ℝ,
      IsExPostEq (withLottery (priorityVCG (buyerRank ι) W) c) W.v (truthful W.Signal) ∧
      EfficientRule W.v (withLottery (priorityVCG (buyerRank ι) W) c).alloc ∧
      ∀ i s, interimPayoff P (withLottery (priorityVCG (buyerRank ι) W) c) W.v
        (truthful W.Signal) i s s = 0 := by
  have h := claim_10_discrete hW (buyerRank_injective (ι := ι))
  obtain ⟨c, h1, h2⟩ := cremer_mcLean (P := P) h.1.1 fun i => by rw [hrank, Fintype.card_fin]
  exact ⟨c, h1, h.2, h2⟩

/-- **Proposition 10.2 with equal division of ties**: under the stronger condition that a buyer with
a maximal value has the only maximal value one step higher, the mechanism `(Q*, M^C)` of the book
does it. -/
theorem proposition_10_2_strict [Nonempty ι] {W : DiscreteValuations ι} (hW : W.StrictCrossing)
    {P : SignalLaw W.Signal} (hrank : ∀ i, (P.beliefs i).rank = W.t i) :
    ∃ c : ∀ i, OthersSignals W.Signal i → ℝ,
      IsExPostEq (withLottery (discreteVCG W) c) W.v (truthful W.Signal) ∧
      EfficientRule W.v (withLottery (discreteVCG W) c).alloc ∧
      ∀ i s, interimPayoff P (withLottery (discreteVCG W) c) W.v (truthful W.Signal) i s s = 0 := by
  have h := claim_10_discrete_strict hW
  obtain ⟨c, h1, h2⟩ := cremer_mcLean (P := P) h.1.1 fun i => by rw [hrank, Fintype.card_fin]
  exact ⟨c, h1, h.2, h2⟩

/-- **The mechanism of Proposition 10.2 is optimal** (Krishna, p. 151). Its revenue is the expected
highest value, and no mechanism with feasible allocations earns more in strategies that give no
buyer a negative expected payoff at any signal. -/
theorem proposition_10_2_optimal [Nonempty ι] {W : DiscreteValuations ι} (hW : W.SingleCrossing)
    {P : SignalLaw W.Signal} (hrank : ∀ i, (P.beliefs i).rank = W.t i) :
    ∃ K : Mechanism W.Signal, IsExPostEq K W.v (truthful W.Signal) ∧
      revenue P K (truthful W.Signal) = surplus P W.v ∧
      ∀ (B : ι → Type*) (Γ : Mechanism B) (β : ∀ i, W.Signal i → B i),
        (∀ b, Γ.alloc b ∈ saleAlloc ι) → (∀ i s, 0 ≤ interimPayoff P Γ W.v β i s (β i s)) →
          revenue P Γ β ≤ revenue P K (truthful W.Signal) := by
  obtain ⟨c, h1, h2, h3⟩ := proposition_10_2 hW hrank
  have h4 := revenue_eq_surplus (P := P) (β := truthful W.Signal) h2 h3
  exact ⟨_, h1, h4, fun B Γ β hf hir => h4 ▸ revenue_le_surplus W.nonneg hf hir⟩

/-! ### Private values -/

omit [∀ i, Fintype (X i)] in
/-- The second-price auction as a direct mechanism, when buyer `i` with the signal `s` bids his
value `u_i(s)`. -/
noncomputable def secondPriceOf (u : ∀ i, X i → ℝ) : Mechanism X where
  alloc x i := PrivateValues.winProb 0 (fun k => u k (x k)) i
  pay x i := (PrivateValues.secondPrice ι 0).payment (fun k => u k (x k)) i

/-- **Full extraction with private values** (Krishna, p. 153). If `v_i(x) = u_i(x_i) ≥ 0` and the
matrices of beliefs have full row rank, there are payments `c_i(x_{-i})` such that the second-price
auction with these payments added extracts all surplus. Truth-telling is optimal in it whatever the
others report (`a` are the reports, `x_i` the signal of `i`, and `z` another report). -/
theorem claim_10_private_extraction [Nontrivial ι] {u : ∀ i, X i → ℝ} (h0 : ∀ i s, 0 ≤ u i s)
    (hrank : ∀ i, (P.beliefs i).rank = Fintype.card (X i)) :
    ∃ c : ∀ i, OthersSignals X i → ℝ,
      (∀ (a x : ∀ j, X j) i z,
        outcomePayoff (withLottery (secondPriceOf u) c) (fun i x => u i (x i)) i
            (Function.update a i z) x ≤
          outcomePayoff (withLottery (secondPriceOf u) c) (fun i x => u i (x i)) i
            (Function.update a i (x i)) x) ∧
      EfficientRule (fun i x => u i (x i)) (withLottery (secondPriceOf u) c).alloc ∧
      ∀ i s, interimPayoff P (withLottery (secondPriceOf u) c) (fun i x => u i (x i))
        (truthful X) i s s = 0 := by
  have hbid : ∀ (a : ∀ j, X j) i z, (fun k => u k (Function.update a i z k)) =
      Function.update (fun k => u k (a k)) i (u i z) := by
    intro a i z
    funext k
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  have hK : IsExPostEq (secondPriceOf u) (fun i x => u i (x i)) (truthful X) := by
    intro x i z
    rw [playAt_truthful]
    have h := PrivateValues.secondPrice_payoff_le_self 0 (fun k => u k (x k)) i (u i (x i)) (u i z)
    rw [PrivateValues.Format.payoff_eq, PrivateValues.Format.payoff_eq, ← hbid, ← hbid,
      Function.update_eq_self] at h
    exact h
  obtain ⟨c, h1, h2⟩ := cremer_mcLean (P := P) hK hrank
  refine ⟨c, fun a x i z => ?_, fun x => ⟨⟨fun i => PrivateValues.winProb_nonneg _ _ i, ?_⟩,
    fun i hi k => ?_⟩, h2⟩
  · have h3 := h1 (Function.update a i (x i)) i z
    rw [playAt_truthful, Function.update_idem] at h3
    simpa only [outcomePayoff, Function.update_self] using h3
  · exact PrivateValues.sum_winProb ⟨Classical.arbitrary ι, h0 _ _⟩
  · exact (PrivateValues.mem_winners.1 (PrivateValues.winProb_pos_iff.1 hi)).2 k

/-- **The payment (10.3) with private values** (Krishna, p. 153): if values are the signals
themselves, `v_i(x) = Δ x_i`, the generalized VCG mechanism has the payments of the second-price
auction. -/
theorem claim_10_private_price [Nontrivial ι] {W : DiscreteValuations ι} {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ i x, W.v i x = δ * (x i : ℕ)) (x : ∀ j, W.Signal j) (i : ι) :
    (discreteVCG W).pay x i =
      (PrivateValues.secondPrice ι 0).payment (fun k => δ * ((x k : ℕ) : ℝ)) i := by
  classical
  have h0 : ∀ k, 0 ≤ W.v k x := fun k => W.nonneg k x
  have hb : (fun k => W.v k x) = fun k => δ * ((x k : ℕ) : ℝ) := funext fun k => hv k x
  have ha := equalShare_eq_winProb h0 i
  rw [hb] at ha
  rw [PrivateValues.secondPrice_payment, ← ha]
  change equalShare W.v x i * W.v i _ = _
  by_cases hw : ∀ k, W.v k x ≤ W.v i x
  swap
  · have : equalShare W.v x i = 0 :=
      le_antisymm (not_lt.1 fun hp => hw (equalShare_pos_iff.1 hp))
        ((efficientRule_equalShare W.v x).1.1 i)
    rw [this, zero_mul, zero_mul]
  congr 1
  obtain ⟨m, hm, hm'⟩ :=
    PrivateValues.exists_highestRival_eq (fun k => δ * ((x k : ℕ) : ℝ)) i
  have hmi : (x m : ℕ) ≤ x i := by
    have := hw m
    rw [hv, hv] at this
    exact_mod_cast le_of_mul_le_mul_left this hδ
  -- the smallest winning report of `i` is the highest signal among the others
  have hl : IsLeast {z | 0 < equalShare W.v (Function.update x i z) i}
      (⟨x m, hmi.trans_lt (x i).2⟩ : Fin (W.t i)) := by
    constructor
    · refine equalShare_pos_iff.2 fun k => ?_
      rw [hv, hv, Function.update_self]
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self]
      · rw [Function.update_of_ne hk]
        have := PrivateValues.le_highestRival (fun k => δ * ((x k : ℕ) : ℝ)) hk
        rw [hm'] at this
        exact le_of_mul_le_mul_left this hδ
    · intro z hz
      have := equalShare_pos_iff.1 hz m
      rw [hv, hv, Function.update_self, Function.update_of_ne hm] at this
      have h1 := le_of_mul_le_mul_left this hδ
      exact_mod_cast h1
  rw [pivotalSignal_eq hl, hv, Function.update_self, hm', max_eq_right (by positivity)]

/-- Two buyers with private values: buyer 1 has the value `0` or `2`, buyer 2 has `0` or `1`. -/
def unevenPrivate : DiscreteValuations (Fin 2) where
  t _ := 2
  v i x := if i = 0 then 2 * ((x 0 : ℕ) : ℝ) else ((x 1 : ℕ) : ℝ)
  nonneg i x := by split_ifs <;> positivity
  v_zero i x h := by simp [h]
  mono i j x z hz := by
    fin_cases i <;> fin_cases j <;> simp [hz]
  strict i x z hz := by
    fin_cases i <;> simp [hz]

/-- **The payment (10.3) need not be the second price when private values are discrete** (compare
Krishna, p. 153, "the VCG mechanism (also a second-price auction)"). In `unevenPrivate` the values
at the signals `(1, 1)` are `2` and `1`. In the second-price auction buyer 1 pays `1`. In the
generalized VCG mechanism he pays his own value at the smallest signal with which he wins, `2`. -/
theorem claim_10_private_price_printed_false :
    (∀ i x y, x i = y i → unevenPrivate.v i x = unevenPrivate.v i y) ∧
    ∃ x, (discreteVCG unevenPrivate).pay x 0 = 2 ∧
      (PrivateValues.secondPrice (Fin 2) 0).payment (fun k => unevenPrivate.v k x) 0 = 1 := by
  classical
  refine ⟨fun i x y h => ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · change 2 * ((x 0 : ℕ) : ℝ) = 2 * ((y 0 : ℕ) : ℝ)
      rw [h]
    · change ((x 1 : ℕ) : ℝ) = ((y 1 : ℕ) : ℝ)
      rw [h]
  let x : ∀ j, unevenPrivate.Signal j := fun j => (⟨1, Nat.one_lt_two⟩ : Fin 2)
  have e0 : ∀ z, unevenPrivate.v 0 (Function.update x 0 z) = 2 * ((z : ℕ) : ℝ) := fun z => rfl
  have e1 : ∀ z, unevenPrivate.v 1 (Function.update x 0 z) = 1 := fun z =>
    show ((1 : ℕ) : ℝ) = 1 from Nat.cast_one
  have hx : Function.update x 0 (x 0) = x := Function.update_eq_self _ _
  have v0 : unevenPrivate.v 0 x = 2 := by
    rw [← hx, e0]; simp [x]
  have v1 : unevenPrivate.v 1 x = 1 := by rw [← hx, e1]
  have hs : equalShare unevenPrivate.v x 0 = 1 := by
    refine (equation_10_2 _ _ 0).1 fun k hk => ?_
    rw [show k = 1 by omega, v0, v1]
    norm_num
  have hl : IsLeast {z | 0 < equalShare unevenPrivate.v (Function.update x 0 z) 0} (x 0) := by
    refine ⟨by change 0 < equalShare _ _ _; rw [hx, hs]; exact one_pos, fun z hz => ?_⟩
    have := equalShare_pos_iff.1 hz 1
    rw [e0, e1] at this
    have h1 : (z : ℕ) ≠ 0 := fun h => by rw [h] at this; norm_num at this
    exact Nat.one_le_iff_ne_zero.2 h1
  refine ⟨x, ?_, ?_⟩
  · change equalShare unevenPrivate.v x 0 * unevenPrivate.v 0 _ = 2
    rw [hs, pivotalSignal_eq hl, hx, v0, one_mul]
  · obtain ⟨m, hm, hm'⟩ :=
      PrivateValues.exists_highestRival_eq (fun k => unevenPrivate.v k x) 0
    rw [PrivateValues.secondPrice_payment, ← equalShare_eq_winProb
      (fun k => unevenPrivate.nonneg k x), hs, hm', show m = 1 by omega, v1]
    norm_num

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# How much correlation full extraction needs

Krishna, *Auction Theory*, p. 153.

* `information_rent`: if two signals of a buyer lead to the same beliefs about the others, the
  higher type has an expected payoff at least that of the lower type plus the expected difference
  of the values when the lower one wins.
* `no_extraction_of_equal_beliefs`: therefore no mechanism extracts all surplus.
* `independent_beliefs`, `independent_rank`, `independent_no_extraction`: independent signals. All
  rows of `Π_i` are equal, its rank is one, and extraction fails.
* `rank_two_signals`, `claim_10_two_signals`: if every buyer has two signals, the slightest
  dependence is enough: with two buyers, both matrices have full rank if and only if the signals are
  not independent.
* `claim_10_slightest_correlation_printed_false`: with three signals it is not. Signals are
  correlated and values satisfy (10.4), but every mechanism earns less than the expected highest
  value.
* `full_rank_columns_false`: "full rank" in Proposition 10.2 must mean `t_i`, the number of
  rows, not the largest rank that the size of the matrix allows.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X B : ι → Type*} [∀ i, Fintype (X i)]
  {P : SignalLaw X}

/-- **Information rents.** Let the signals `s` and `z` of buyer `i` give the same beliefs. In a
Bayesian-Nash equilibrium the expected payoff at `z` is at least the expected payoff at `s` plus the
expected value of the difference `v_i(z, x_{-i}) - v_i(s, x_{-i})` times the probability that `s`
gets the object. -/
theorem information_rent {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (h : IsBayesEq P Γ v β) {i : ι} {s z : X i} (hb : P.beliefs i s = P.beliefs i z) :
    interimPayoff P Γ v β i s (β i s) + ∑ y, P.beliefs i s y *
        (Γ.alloc (playAt β (glue i s y)) i * (v i (glue i z y) - v i (glue i s y))) ≤
      interimPayoff P Γ v β i z (β i z) := by
  refine le_trans (le_of_eq ?_) (h i z (β i s))
  rw [interimPayoff_self, interimPayoff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : Function.update (playAt β (glue i z y)) i (β i s) = playAt β (glue i s y) := by
    rw [← playAt_update_signal, glue_update]
  rw [this, hb, outcomePayoff, outcomePayoff]
  ring

/-- **Extraction fails when two signals give the same beliefs.** Suppose that buyer `i` has the same
beliefs with `s` and `z`, that `z` is never worse than `s`, and that at some `(s, y)` of positive
probability buyer `i` has the only highest value and `z` is better than `s`. Then every mechanism
with feasible allocations and with a Bayesian-Nash equilibrium in which no expected payoff is
negative earns less than the expected highest value. -/
theorem no_extraction_of_equal_beliefs {v : ι → (∀ j, X j) → ℝ} (hv : ∀ i x, 0 ≤ v i x) {i : ι}
    {s z : X i} (hb : P.beliefs i s = P.beliefs i z) (hz : 0 < P.marginal i z)
    (hle : ∀ y, v i (glue i s y) ≤ v i (glue i z y)) {y : OthersSignals X i}
    (hy : 0 < P.p (glue i s y)) (hlt : v i (glue i s y) < v i (glue i z y))
    (hmax : ∀ j, j ≠ i → v j (glue i s y) < v i (glue i s y)) (hpos : 0 < v i (glue i s y))
    {Γ : Mechanism B} {β : ∀ i, X i → B i} (hf : ∀ b, Γ.alloc b ∈ saleAlloc ι)
    (h : IsBayesEq P Γ v β) (hir : ∀ i s, 0 ≤ interimPayoff P Γ v β i s (β i s)) :
    revenue P Γ β < surplus P v := by
  refine lt_of_le_of_ne (revenue_le_surplus hv hf hir) fun he => ?_
  obtain ⟨h0, h1⟩ := extraction_consequences hv hf hir he
  have hr := information_rent h hb
  rw [h0 i z hz] at hr
  set a := Γ.alloc (playAt β (glue i s y))
  have ha : a ∈ saleAlloc ι := hf _
  have hs := h1 _ hy
  have hsup : ⨆ j, v j (glue i s y) = v i (glue i s y) := by
    have : Nonempty ι := ⟨i⟩
    refine le_antisymm (ciSup_le fun j => ?_)
      (le_ciSup (Finite.bddAbove_range fun j => v j (glue i s y)) i)
    by_cases hj : j = i
    · rw [hj]
    · exact (hmax j hj).le
  have hai : 0 < a i := by
    refine lt_of_le_of_ne (ha.1 i) fun h2 => ?_
    rw [hsup] at hs
    -- if `i` gets nothing, the object goes to buyers with lower values, or to nobody
    have h3 : ∀ j ∈ Finset.univ, a j * v j (glue i s y) ≤ a j * v i (glue i s y) := by
      intro j _
      by_cases hj : j = i
      · rw [hj]
      · exact mul_le_mul_of_nonneg_left (hmax j hj).le (ha.1 j)
    have h4 := Finset.sum_le_sum h3
    rw [hs, ← Finset.sum_mul] at h4
    have h5 : ∑ j, a j = 1 := le_antisymm ha.2 (by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.1 hc) hpos
      linarith)
    have h6 : ∀ j ∈ Finset.univ, a j * v j (glue i s y) = a j * v i (glue i s y) :=
      (Finset.sum_eq_sum_iff_of_le h3).1 (by rw [hs, ← Finset.sum_mul, h5, one_mul])
    have h7 : ∀ j, a j = 0 := by
      intro j
      by_cases hj : j = i
      · rw [hj, ← h2]
      · by_contra hc
        exact (hmax j hj).ne (mul_left_cancel₀ hc (h6 j (Finset.mem_univ j)))
    simp [h7] at h5
  have hbel : 0 < P.beliefs i s y :=
    div_pos hy (hy.trans_le (by simpa using P.p_le_marginal i (glue i s y)))
  have h8 : 0 < ∑ y, P.beliefs i s y * (Γ.alloc (playAt β (glue i s y)) i *
      (v i (glue i z y) - v i (glue i s y))) :=
    Finset.sum_pos' (fun y _ => mul_nonneg (P.beliefs_nonneg i s y)
      (mul_nonneg ((hf _).1 i) (sub_nonneg.2 (hle y))))
      ⟨y, Finset.mem_univ y, mul_pos hbel (mul_pos hai (sub_pos.2 hlt))⟩
  linarith [hir i s]

/-- With beliefs that are the same at two signals, `Π_i` does not have full row rank. -/
theorem rank_ne_of_equal_beliefs {i : ι} {s z : X i} (hsz : s ≠ z)
    (hb : P.beliefs i s = P.beliefs i z) : (P.beliefs i).rank ≠ Fintype.card (X i) := by
  classical
  intro h
  obtain ⟨c, hc⟩ := exists_lottery h fun t => if t = s then 1 else 0
  have h1 := hc s
  have h2 := hc z
  rw [← hb, h1] at h2
  simp [hsz.symm] at h2

/-! ### Independent signals -/

variable (P) in
/-- The signals are independent: the joint probabilities are the products of the marginal ones. -/
def SignalLaw.Independent : Prop := ∀ x, P.p x = ∏ i, P.marginal i (x i)

/-- **Independent signals give the same beliefs at every signal**, the product of the marginal
probabilities of the others' signals. -/
theorem independent_beliefs (h : P.Independent) {i : ι} {s : X i} (hs : 0 < P.marginal i s)
    (y : OthersSignals X i) : P.beliefs i s y = ∏ j : {j // j ≠ i}, P.marginal j (y j) := by
  refine mul_left_cancel₀ hs.ne' ?_
  rw [P.marginal_mul_beliefs, h, Fintype.prod_eq_mul_prod_subtype_ne _ i, glue_self]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [glue_ne]

/-- The rank of `Π_i` is at least one. -/
theorem one_le_rank {i : ι} {s : X i} (hs : 0 < P.marginal i s) : 1 ≤ (P.beliefs i).rank := by
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have h1 : (P.beliefs i).mulVecLin.range = ⊥ := Submodule.finrank_eq_zero.1 h0
  have h2 : (P.beliefs i).mulVecLin (fun _ => 1) = 0 := by
    rw [LinearMap.range_eq_bot.1 h1, LinearMap.zero_apply]
  have h3 : ∑ y, P.beliefs i s y * 1 = 0 := congrFun h2 s
  simp only [mul_one, P.sum_beliefs hs.ne'] at h3
  exact one_ne_zero h3

/-- **With independent signals the rank of `Π_i` is one** (Krishna, p. 153: "all rows of the matrix
are identical and hence it is of rank one"). -/
theorem independent_rank (h : P.Independent) (i : ι) [Nonempty (X i)]
    (hpos : ∀ s, 0 < P.marginal i s) : (P.beliefs i).rank = 1 := by
  have he : P.beliefs i = Matrix.vecMulVec (fun _ => 1)
      fun y : OthersSignals X i => ∏ j : {j // j ≠ i}, P.marginal j (y j) := by
    ext s y
    rw [independent_beliefs h (hpos s), Matrix.vecMulVec_apply, one_mul]
  exact le_antisymm (he ▸ Matrix.rank_vecMulVec_le _ _)
    (one_le_rank (hpos (Classical.arbitrary (X i))))

/-- **With independent signals extraction fails** (Krishna, p. 153: "the seller would be unable to
extract all the surplus"). Every mechanism with a Bayesian-Nash equilibrium in which no expected
payoff is negative earns less than the expected highest value, if some buyer `i` has signals `s` and
`z` such that `z` is never worse than `s`, and at some `(s, y)` of positive probability `i` has the
only highest value and `z` is better. -/
theorem independent_no_extraction (hP : P.Independent) {v : ι → (∀ j, X j) → ℝ}
    (hv : ∀ i x, 0 ≤ v i x) {i : ι} {s z : X i} (hz : 0 < P.marginal i z)
    (hle : ∀ y, v i (glue i s y) ≤ v i (glue i z y)) {y : OthersSignals X i}
    (hy : 0 < P.p (glue i s y)) (hlt : v i (glue i s y) < v i (glue i z y))
    (hmax : ∀ j, j ≠ i → v j (glue i s y) < v i (glue i s y)) (hpos : 0 < v i (glue i s y))
    {Γ : Mechanism B} {β : ∀ i, X i → B i} (hf : ∀ b, Γ.alloc b ∈ saleAlloc ι)
    (h : IsBayesEq P Γ v β) (hir : ∀ i s, 0 ≤ interimPayoff P Γ v β i s (β i s)) :
    revenue P Γ β < surplus P v := by
  have hs : 0 < P.marginal i s := hy.trans_le (by simpa using P.p_le_marginal i (glue i s y))
  exact no_extraction_of_equal_beliefs hv
    (funext fun y => by rw [independent_beliefs hP hs, independent_beliefs hP hz])
    hz hle hy hlt hmax hpos hf h hir

/-! ### Two signals -/

/-- **A buyer with two signals**: `Π_i` has full row rank if and only if the two signals give
different beliefs. -/
theorem rank_two_signals {i : ι} (h2 : Fintype.card (X i) = 2) {s z : X i} (hsz : s ≠ z)
    (hs : 0 < P.marginal i s) (hz : 0 < P.marginal i z) :
    (P.beliefs i).rank = Fintype.card (X i) ↔ P.beliefs i s ≠ P.beliefs i z := by
  classical
  refine ⟨fun h hb => rank_ne_of_equal_beliefs hsz hb h, fun hb => ?_⟩
  have huniv : (Finset.univ : Finset (X i)) = {s, z} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, h2, Finset.card_pair hsz])).symm
  refine LinearIndependent.rank_matrix (Fintype.linearIndependent_iff.2 fun g hg => ?_)
  rw [huniv, Finset.sum_pair hsz] at hg
  have hg' : ∀ y, g s * P.beliefs i s y + g z * P.beliefs i z y = 0 := fun y => congrFun hg y
  have h1 : g s + g z = 0 := by
    have := Finset.sum_eq_zero fun y (_ : y ∈ Finset.univ) => hg' y
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_beliefs hs.ne',
      P.sum_beliefs hz.ne', mul_one, mul_one] at this
  have h3 : g s = 0 := by
    by_contra h0
    refine hb (funext fun y => ?_)
    have h4 := hg' y
    rw [show g z = -g s by linarith] at h4
    exact mul_left_cancel₀ h0 (by linarith)
  intro t
  have ht : t ∈ ({s, z} : Finset (X i)) := huniv ▸ Finset.mem_univ t
  rcases Finset.mem_insert.1 ht with rfl | ht
  · exact h3
  · rw [Finset.mem_singleton.1 ht]; linarith

/-- The marginal probability as a sum over all profiles. -/
theorem marginal_eq_sum [∀ i, DecidableEq (X i)] (i : ι) (s : X i) :
    P.marginal i s = ∑ x, if x i = s then P.p x else 0 := by
  rw [sum_glue i]
  simp only [glue_self]
  rw [Finset.sum_eq_single s]
  · simp [SignalLaw.marginal]
  · intro t _ ht
    simp [ht]
  · simp

/-- **Two buyers with two signals each** (compare Krishna, p. 153, "even the slightest degree of
correlation"). If all signals have positive probability, both matrices of beliefs have full row rank
if and only if the signals are not independent. -/
theorem claim_10_two_signals {X : Fin 2 → Type*} [∀ i, Fintype (X i)] {P : SignalLaw X}
    (h2 : ∀ i, Fintype.card (X i) = 2) (hpos : ∀ i s, 0 < P.marginal i s) :
    (∀ i, (P.beliefs i).rank = Fintype.card (X i)) ↔ ¬ P.Independent := by
  classical
  constructor
  · intro h hP
    have : Nonempty (X 0) := Fintype.card_pos_iff.1 (by rw [h2]; norm_num)
    have h1 := independent_rank hP 0 (hpos 0)
    rw [h 0, h2] at h1
    norm_num at h1
  · intro hP i
    obtain ⟨s, z, hsz⟩ := Fintype.exists_pair_of_one_lt_card (α := X i) (by rw [h2]; norm_num)
    refine (rank_two_signals (h2 i) hsz (hpos i s) (hpos i z)).2 fun hb => hP fun x => ?_
    -- equal rows make the joint probabilities products
    have hall : ∀ t t', P.beliefs i t = P.beliefs i t' := by
      have huniv : (Finset.univ : Finset (X i)) = {s, z} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_univ, h2, Finset.card_pair hsz])).symm
      have hm : ∀ t, P.beliefs i t = P.beliefs i s := by
        intro t
        have ht : t ∈ ({s, z} : Finset (X i)) := huniv ▸ Finset.mem_univ t
        rcases Finset.mem_insert.1 ht with rfl | ht
        · rfl
        · rw [Finset.mem_singleton.1 ht, hb]
      exact fun t t' => (hm t).trans (hm t').symm
    obtain ⟨j, hij, hj⟩ : ∃ j : Fin 2, j ≠ i ∧ ∀ k, k = i ∨ k = j := by
      refine ⟨1 - i, ?_, fun k => ?_⟩ <;> omega
    set y : OthersSignals X i := fun k => x k with hy
    have hx : glue i (x i) y = x := glue_eta i x
    have hmj : P.marginal j (x j) = P.beliefs i (x i) y := by
      rw [marginal_eq_sum, sum_glue i]
      have h3 : ∀ t, (∑ y', if glue i t y' j = x j then P.p (glue i t y') else 0) =
          P.marginal i t * P.beliefs i (x i) y := by
        intro t
        rw [Finset.sum_eq_single y]
        · rw [show glue i t y j = x j from glue_ne i t y ⟨j, hij⟩, ite_eq_left rfl, hall (x i) t,
            P.marginal_mul_beliefs]
        · intro y' _ hne
          refine ite_eq_right fun he => hne (funext fun k => ?_)
          obtain ⟨k, hk⟩ := k
          obtain rfl := (hj k).resolve_left hk
          exact (glue_ne i t y' ⟨k, hk⟩).symm.trans he
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun t _ => h3 t, ← Finset.sum_mul]
      have h4 : ∑ t, P.marginal i t = 1 := by
        rw [← P.total, sum_glue i]
        rfl
      rw [h4, one_mul]
    have huniv : (Finset.univ : Finset (Fin 2)) = {i, j} := by
      ext k
      simpa using hj k
    rw [huniv, Finset.prod_pair hij.symm, hmj, P.marginal_mul_beliefs, hx]

/-! ### Two counterexamples -/

/-- Private values equal to the signals `0, 1, ..., t i - 1`. -/
def gridValues (t : ι → ℕ) : DiscreteValuations ι where
  t := t
  v i x := ((x i : ℕ) : ℝ)
  nonneg i x := Nat.cast_nonneg _
  v_zero i x h := by rw [h i, Nat.cast_zero]
  mono i j x z hz := by
    by_cases h : i = j
    · subst h
      rw [Function.update_self, hz]
      push_cast
      linarith
    · rw [Function.update_of_ne h]
  strict i x z hz := by
    rw [Function.update_self, hz]
    push_cast
    linarith

omit [Fintype ι] in
theorem gridValues_strictCrossing (t : ι → ℕ) : (gridValues t).StrictCrossing := by
  intro i j hij x z hz h
  change ((x j : ℕ) : ℝ) ≤ ((x i : ℕ) : ℝ) at h
  change ((Function.update x i z j : ℕ) : ℝ) < ((Function.update x i z i : ℕ) : ℝ)
  rw [Function.update_self, Function.update_of_ne hij, hz]
  push_cast
  linarith

omit [Fintype ι] in
theorem gridValues_glue_self (t : ι → ℕ) (i : ι) (s : (gridValues t).Signal i) (y) :
    (gridValues t).v i (glue i s y) = ((s : ℕ) : ℝ) := by
  change ((glue i s y i : ℕ) : ℝ) = _
  rw [glue_self]

omit [Fintype ι] in
theorem gridValues_glue_ne (t : ι → ℕ) (i : ι) (s : (gridValues t).Signal i) (y)
    (j : {j // j ≠ i}) : (gridValues t).v j (glue i s y) = ((y j : ℕ) : ℝ) := by
  change ((glue i s y j : ℕ) : ℝ) = _
  rw [glue_ne]

/-- Two buyers with three signals each. The pair `(0, 0)` has probability `1/5`, every other pair
`1/10`. -/
noncomputable def lumpLaw : SignalLaw (gridValues fun _ : Fin 2 => 3).Signal where
  p x := if (x 0 : ℕ) = 0 ∧ (x 1 : ℕ) = 0 then 1 / 5 else 1 / 10
  nonneg x := by split_ifs <;> norm_num
  total := by
    rw [sum_pairUp]
    simp only [pairUp_zero, pairUp_one]
    change ∑ a : Fin 3, ∑ b : Fin 3,
      (if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then (1 / 5 : ℝ) else 1 / 10) = 1
    simp only [Fin.sum_univ_three]
    norm_num

theorem lumpLaw_pos (x) : 0 < lumpLaw.p x := by
  unfold lumpLaw
  dsimp only
  split_ifs <;> norm_num

/-- **"Even the slightest degree of correlation" is not enough in general** (Krishna, p. 153). In
`lumpLaw` all signals have positive probability and the signals of the two buyers are correlated.
Values are private, equal to the signals, and satisfy the single crossing condition (10.4), also in
its strict form. But the signals `1` and `2` give buyer 1 the same beliefs, and no mechanism with an
equilibrium in which no expected payoff is negative earns the expected highest value. -/
theorem claim_10_slightest_correlation_printed_false :
    ¬ lumpLaw.Independent ∧ (gridValues fun _ : Fin 2 => 3).StrictCrossing ∧
      ∀ (B : Fin 2 → Type*) (Γ : Mechanism B) (β : ∀ i, Fin 3 → B i),
        (∀ b, Γ.alloc b ∈ saleAlloc (Fin 2)) →
        IsBayesEq lumpLaw Γ (gridValues fun _ : Fin 2 => 3).v β →
        (∀ i s, 0 ≤ interimPayoff lumpLaw Γ (gridValues fun _ : Fin 2 => 3).v β i s (β i s)) →
        revenue lumpLaw Γ β < surplus lumpLaw (gridValues fun _ : Fin 2 => 3).v := by
  refine ⟨fun h => ?_, gridValues_strictCrossing _, fun B Γ β hf h hir => ?_⟩
  · -- for independent signals `p(0,0) p(1,1) = p(0,1) p(1,0)`
    let x : Fin 3 → Fin 3 → ∀ j, (gridValues fun _ : Fin 2 => 3).Signal j :=
      fun a b => (![a, b] : Fin 2 → Fin 3)
    have hx : ∀ a b, lumpLaw.p (x a b) = lumpLaw.marginal 0 a * lumpLaw.marginal 1 b := by
      intro a b
      rw [h, Fin.prod_univ_two]
      rfl
    have h1 : lumpLaw.p (x 0 0) * lumpLaw.p (x 1 1) = lumpLaw.p (x 0 1) * lumpLaw.p (x 1 0) := by
      rw [hx, hx, hx, hx]; ring
    norm_num [lumpLaw, x] at h1
  · let W := gridValues fun _ : Fin 2 => 3
    let s1 : W.Signal 0 := (1 : Fin 3)
    let s2 : W.Signal 0 := (2 : Fin 3)
    let y0 : OthersSignals W.Signal 0 := fun _ => (0 : Fin 3)
    have hp : ∀ (s : W.Signal 0) y, (s : ℕ) ≠ 0 → lumpLaw.p (glue 0 s y) = 1 / 10 := by
      intro s y hs
      refine ite_eq_right fun h => hs ?_
      rw [← h.1, glue_self]
    have hm : ∀ s : W.Signal 0, 0 < lumpLaw.marginal 0 s := fun s =>
      Finset.sum_pos (fun y _ => lumpLaw_pos _) ⟨y0, Finset.mem_univ _⟩
    refine no_extraction_of_equal_beliefs (i := 0) (s := s1) (z := s2) (y := y0) W.nonneg ?_
      (hm _) (fun y => ?_) (lumpLaw_pos _) ?_ (fun j hj => ?_) ?_ hf h hir
    · funext y
      change lumpLaw.p _ / ∑ y, lumpLaw.p _ = lumpLaw.p _ / ∑ y, lumpLaw.p _
      rw [hp s1 y one_ne_zero, hp s2 y two_ne_zero,
        Finset.sum_congr rfl fun y _ => hp s1 y one_ne_zero,
        Finset.sum_congr rfl fun y _ => hp s2 y two_ne_zero]
    · rw [gridValues_glue_self, gridValues_glue_self]
      norm_num [s1, s2]
    · rw [gridValues_glue_self, gridValues_glue_self]
      norm_num [s1, s2]
    · rw [gridValues_glue_self, gridValues_glue_ne _ 0 _ _ ⟨j, hj⟩]
      norm_num [s1, y0]
    · rw [gridValues_glue_self]
      norm_num [s1]

/-- The numbers of signals in `loneLaw`: three for buyer 1 and one for buyer 2. -/
def loneCount (i : Fin 2) : ℕ := if i = 0 then 3 else 1

/-- Buyer 1 has three equally likely signals and buyer 2 always has the same signal. -/
noncomputable def loneLaw : SignalLaw (gridValues loneCount).Signal where
  p _ := 1 / 3
  nonneg _ := by norm_num
  total := by
    rw [sum_pairUp]
    change ∑ _a : Fin 3, ∑ _b : Fin 1, (1 / 3 : ℝ) = 1
    norm_num

/-- The signals in `loneLaw` are independent, so that `independent_no_extraction` also applies to
it. -/
theorem loneLaw_independent : loneLaw.Independent := by
  intro x
  have c0 : Fintype.card (OthersSignals (gridValues loneCount).Signal 0) = 1 := by
    rw [Fintype.card_pi]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Fintype.card_fin]
    exact ite_eq_right j.2
  have c1 : Fintype.card (OthersSignals (gridValues loneCount).Signal 1) = 3 := by
    rw [Fintype.card_pi, Finset.prod_eq_single (⟨0, by norm_num⟩ : {j : Fin 2 // j ≠ 1})]
    · rw [Fintype.card_fin]; rfl
    · exact fun j _ hj => absurd (Subtype.ext (show (j : Fin 2) = 0 by have := j.2; omega)) hj
    · exact fun h => absurd (Finset.mem_univ _) h
  have m : ∀ i s, loneLaw.marginal i s =
      Fintype.card (OthersSignals (gridValues loneCount).Signal i) * (1 / 3) := by
    intro i s
    change ∑ _y : OthersSignals (gridValues loneCount).Signal i, (1 / 3 : ℝ) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fin.prod_univ_two, m, m, c0, c1]
  change (1 / 3 : ℝ) = _
  norm_num

/-- **"Full rank" must mean full row rank** (Krishna, p. 152). In `loneLaw` both matrices of beliefs
have the largest rank that their sizes allow, the smaller of the numbers of rows and columns. The
single crossing condition holds. But the rank of `Π_1` is one and not `t_1 = 3`, and no mechanism
with an equilibrium in which no expected payoff is negative earns the expected highest value. -/
theorem full_rank_columns_false :
    (∀ i, (loneLaw.beliefs i).rank = min (loneCount i)
      (Fintype.card (OthersSignals (gridValues loneCount).Signal i))) ∧
    (gridValues loneCount).StrictCrossing ∧
      ∀ (B : Fin 2 → Type*) (Γ : Mechanism B) (β : ∀ i, (gridValues loneCount).Signal i → B i),
        (∀ b, Γ.alloc b ∈ saleAlloc (Fin 2)) →
        IsBayesEq loneLaw Γ (gridValues loneCount).v β →
        (∀ i s, 0 ≤ interimPayoff loneLaw Γ (gridValues loneCount).v β i s (β i s)) →
        revenue loneLaw Γ β < surplus loneLaw (gridValues loneCount).v := by
  let W := gridValues loneCount
  let s0 : ∀ i, W.Signal i := fun i => (⟨0, by
    unfold loneCount
    split_ifs <;> norm_num⟩ : Fin (loneCount i))
  have hm : ∀ i (s : W.Signal i), 0 < loneLaw.marginal i s := fun i s =>
    Finset.sum_pos (fun _ _ => by change (0 : ℝ) < 1 / 3; norm_num)
      ⟨fun j => s0 j, Finset.mem_univ _⟩
  refine ⟨fun i => ?_, gridValues_strictCrossing _, fun B Γ β hf h hir => ?_⟩
  · have h1 := one_le_rank (hm i (s0 i))
    have h2 : min (loneCount i) (Fintype.card (OthersSignals W.Signal i)) ≤ 1 := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · refine (min_le_right _ _).trans (le_of_eq ?_)
        rw [Fintype.card_pi]
        refine Finset.prod_eq_one fun j _ => ?_
        rw [Fintype.card_fin]
        exact ite_eq_right j.2
      · exact min_le_left _ _
    have h3 : (loneLaw.beliefs i).rank ≤
        min (loneCount i) (Fintype.card (OthersSignals W.Signal i)) :=
      le_min ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin _))
        (Matrix.rank_le_card_width _)
    exact le_antisymm h3 (h2.trans h1)
  · let s1 : W.Signal 0 := (1 : Fin 3)
    let s2 : W.Signal 0 := (2 : Fin 3)
    let y0 : OthersSignals W.Signal 0 := fun j => s0 j
    refine no_extraction_of_equal_beliefs (i := 0) (s := s1) (z := s2) (y := y0) W.nonneg rfl
      (hm _ _) (fun y => ?_) (by change (0 : ℝ) < 1 / 3; norm_num) ?_ (fun j hj => ?_) ?_ hf h hir
    · rw [gridValues_glue_self, gridValues_glue_self]
      norm_num [s1, s2]
    · rw [gridValues_glue_self, gridValues_glue_self]
      norm_num [s1, s2]
    · rw [gridValues_glue_self, gridValues_glue_ne _ 0 _ _ ⟨j, hj⟩]
      norm_num [s1, y0, s0]
    · rw [gridValues_glue_self]
      norm_num [s1]

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Full extraction in Bayesian-Nash equilibrium

Krishna, *Auction Theory*, chapter notes to Chapter 10, p. 154: Crémer and McLean (1988) extract the
surplus in Bayesian-Nash equilibrium. The condition on beliefs is weaker than full rank, and the
single crossing condition is not needed.

* `ConvexlyIndependent`: no row of `Π_i` is an average of the other rows.
  `convexlyIndependent_of_rank`: full row rank implies this.
* `exists_penalty`: a payment `c(x_{-i})` that is zero on average for one signal and positive on
  average for the others.
* `cremer_mcLean_bayesian`: every allocation rule can be carried out in a Bayesian-Nash equilibrium
  with zero expected payoffs. `cremer_mcLean_bayesian_revenue`: with an efficient rule the seller
  earns the expected highest value.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  {P : SignalLaw X}

variable (P) in
/-- No row of the matrix `Π_i` is a convex combination of the other rows. -/
def ConvexlyIndependent (i : ι) : Prop :=
  ∀ s, P.beliefs i s ∉ convexHull ℝ (P.beliefs i '' {z | z ≠ s})

/-- Full row rank implies that no row is a convex combination of the others. -/
theorem convexlyIndependent_of_rank {i : ι} (h : (P.beliefs i).rank = Fintype.card (X i)) :
    ConvexlyIndependent P i := by
  classical
  intro s hs
  obtain ⟨c, hc⟩ := exists_lottery h fun t => if t = s then 1 else 0
  let f : (OthersSignals X i → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ c
  have hf : ∀ g, f g = ∑ y, g y * c y := fun g => rfl
  have hsub : convexHull ℝ (P.beliefs i '' {z | z ≠ s}) ⊆ {g | f g = 0} := by
    refine convexHull_min ?_ (convex_hyperplane f.isLinear 0)
    rintro _ ⟨z, hz, rfl⟩
    change f _ = 0
    rw [hf, hc]
    exact ite_eq_right hz
  have h1 : f (P.beliefs i s) = 0 := hsub hs
  rw [hf, hc, ite_eq_left rfl] at h1
  exact one_ne_zero h1

/-- **A payment that punishes false reports of `s`.** If the row of `s` is not a convex combination
of the other rows, there are payments `c(x_{-i})` with expected value zero for a buyer with the
signal `s` and positive expected value for every other signal. -/
theorem exists_penalty {i : ι} (hpos : ∀ s, 0 < P.marginal i s) (h : ConvexlyIndependent P i)
    (s : X i) : ∃ c : OthersSignals X i → ℝ, ∑ y, P.beliefs i s y * c y = 0 ∧
      ∀ z, z ≠ s → 0 < ∑ y, P.beliefs i z y * c y := by
  classical
  have hfin : (P.beliefs i '' {z | z ≠ s}).Finite := (Set.toFinite _).image _
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed (h s)
  let e : OthersSignals X i → ℝ := fun y => f fun y' => if y = y' then 1 else 0
  have hf : ∀ g : OthersSignals X i → ℝ, f g = ∑ y, g y * e y := fun g =>
    f.toLinearMap.pi_apply_eq_sum_univ g
  have hsum : ∀ z, ∑ y, P.beliefs i z y * (e y - f (P.beliefs i s)) =
      f (P.beliefs i z) - f (P.beliefs i s) := by
    intro z
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_beliefs (hpos z).ne', one_mul, ← hf]
  refine ⟨fun y => e y - f (P.beliefs i s), by rw [hsum, sub_self], fun z hz => ?_⟩
  rw [hsum]
  linarith [h2 _ (subset_convexHull ℝ _ ⟨z, hz, rfl⟩)]

/-- **Crémer and McLean (1988)** (see Krishna, p. 154). Let all signals have positive probability,
and let no row of any matrix of beliefs be a convex combination of the other rows. Then for all
values `v` and every allocation rule `Q` there is a direct mechanism with allocation `Q` in which
truth-telling is a Bayesian-Nash equilibrium and all expected payoffs are zero. -/
theorem cremer_mcLean_bayesian (hpos : ∀ i s, 0 < P.marginal i s)
    (h : ∀ i, ConvexlyIndependent P i) (v : ι → (∀ j, X j) → ℝ) (Q : (∀ j, X j) → ι → ℝ) :
    ∃ K : Mechanism X, K.alloc = Q ∧ IsBayesEq P K v (truthful X) ∧
      ∀ i s, interimPayoff P K v (truthful X) i s s = 0 := by
  classical
  choose c hc0 hc using fun i => exists_penalty (hpos i) (h i)
  -- the expected value of the object to `i` with the signal `s` who reports `z`
  let A : ∀ i, X i → X i → ℝ := fun i s z => ∑ y, P.beliefs i s y *
    (Q (glue i z y) i * v i (glue i s y))
  let gap : ∀ i, X i → X i → ℝ := fun i s z => ∑ y, P.beliefs i s y * c i z y
  -- large enough multiples of the penalties
  let k : ∀ i, X i → ℝ := fun i z => ∑ s, |A i s z - A i z z| / gap i s z
  let K : Mechanism X :=
    { alloc := Q
      pay := fun x i => A i (x i) (x i) + k i (x i) * c i (x i) fun j => x j }
  have hpay : ∀ i s z, interimPayoff P K v (truthful X) i s z =
      A i s z - A i z z - k i z * gap i s z := by
    intro i s z
    have h1 : ∀ y, outcomePayoff K v i (Function.update (playAt (truthful X) (glue i s y)) i z)
        (glue i s y) = Q (glue i z y) i * v i (glue i s y) - (A i z z + k i z * c i z y) := by
      intro y
      have h2 : Function.update (playAt (truthful X) (glue i s y)) i z = glue i z y :=
        glue_update i s z y
      have h3 : (fun j : {j // j ≠ i} => glue i z y j) = y := funext fun j => glue_ne i z y j
      have h4 : K.pay (glue i z y) i = A i z z + k i z * c i z y := by
        change A i (glue i z y i) (glue i z y i) + k i (glue i z y i) *
          c i (glue i z y i) (fun j : {j // j ≠ i} => glue i z y j) = _
        rw [h3, glue_self]
      rw [h2, outcomePayoff, h4]
    rw [interimPayoff, Finset.sum_congr rfl fun y _ => by rw [h1 y]]
    have h5 : ∑ y, P.beliefs i s y * A i z z = A i z z := by
      rw [← Finset.sum_mul, P.sum_beliefs (hpos i s).ne', one_mul]
    have h6 : ∑ y, P.beliefs i s y * (k i z * c i z y) = k i z * gap i s z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    simp only [mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h5, h6]
    change A i s z - _ = _
    ring
  have hgap : ∀ i s, gap i s s = 0 := fun i s => hc0 i s
  have hself : ∀ i s, interimPayoff P K v (truthful X) i s s = 0 := fun i s => by
    rw [hpay, hgap, mul_zero, sub_self, sub_zero]
  refine ⟨K, rfl, fun i s z => ?_, hself⟩
  refine le_of_le_of_eq ?_ (hself i s).symm
  by_cases hz : z = s
  · rw [hz, hself]
  rw [hpay]
  have hg : 0 < gap i s z := hc i z s (Ne.symm hz)
  have hterm : |A i s z - A i z z| / gap i s z ≤ k i z := by
    refine Finset.single_le_sum (f := fun s => |A i s z - A i z z| / gap i s z)
      (fun t _ => div_nonneg (abs_nonneg _) ?_) (Finset.mem_univ s)
    by_cases ht : t = z
    · rw [ht, hgap]
    · exact (hc i z t ht).le
  have h7 := (div_le_iff₀ hg).1 hterm
  linarith [le_abs_self (A i s z - A i z z)]

/-- **Full extraction in Bayesian-Nash equilibrium** (see Krishna, p. 154), without a single
crossing condition: under the assumptions of `cremer_mcLean_bayesian` some direct mechanism has a
truthful Bayesian-Nash equilibrium that allocates efficiently and leaves every buyer an expected
payoff of zero. Its revenue is the expected highest value. -/
theorem cremer_mcLean_bayesian_revenue [Nonempty ι] (hpos : ∀ i s, 0 < P.marginal i s)
    (h : ∀ i, ConvexlyIndependent P i) (v : ι → (∀ j, X j) → ℝ) :
    ∃ K : Mechanism X, EfficientRule v K.alloc ∧ IsBayesEq P K v (truthful X) ∧
      (∀ i s, interimPayoff P K v (truthful X) i s s = 0) ∧
      revenue P K (truthful X) = surplus P v := by
  obtain ⟨K, h1, h2, h3⟩ := cremer_mcLean_bayesian hpos h v (equalShare v)
  have he : EfficientRule v K.alloc := h1 ▸ efficientRule_equalShare v
  exact ⟨K, he, h2, h3, revenue_eq_surplus he h3⟩

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two buyers with the values 10 and 20

Krishna, *Auction Theory*, p. 153 and Problems 10.1 and 10.3.

Each buyer has the private value `10` or `20`, with equal probability. The two values are the same
with probability `q` (`sameLaw q`). The problems have `q = 2/5`; the values are independent if
`q = 1/2`.

* `problem_10_1`: the generalized VCG mechanism, with revenue `12`; `sameLaw_surplus`: the expected
  highest value is `18`.
* `cremer_mcLean_payments`: the only payments `c_i` that extract all surplus.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

/-- The signals: `0` stands for the value `10` and `1` for the value `20`. -/
abbrev TwoTypes (_ : Fin 2) : Type := Fin 2

/-- The value `10` or `20`. -/
noncomputable def tenTwenty (s : Fin 2) : ℝ := if s = 0 then 10 else 20

/-- Private values. -/
noncomputable def twoValues (i : Fin 2) (x : ∀ j, TwoTypes j) : ℝ := tenTwenty (x i)

theorem twoValues_nonneg (i x) : 0 ≤ twoValues i x := by
  unfold twoValues tenTwenty
  split_ifs <;> norm_num

/-- Both values are `10` with probability `q/2`, both are `20` with probability `q/2`, and each of
the two other pairs has probability `(1 - q)/2`. -/
noncomputable def sameLaw (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : SignalLaw TwoTypes where
  p x := if x 0 = x 1 then q / 2 else (1 - q) / 2
  nonneg x := by split_ifs <;> linarith
  total := by
    rw [sum_pairUp]
    simp only [pairUp_zero, pairUp_one, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    ring

/-- The profile in which buyer `i` has `s` and the other buyer has `t`. -/
def profileOf (i s t : Fin 2) : ∀ j, TwoTypes j := fun j => if j = i then s else t

theorem glue_eq_profileOf (i s : Fin 2) (y : OthersSignals TwoTypes i) (h : 1 - i ≠ i) :
    glue i s y = profileOf i s (y ⟨1 - i, h⟩) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [glue_self]
    exact (ite_eq_left rfl).symm
  · rw [glue_ne i s y ⟨j, hj⟩, profileOf, ite_eq_right hj]
    congr 2
    omega

theorem sum_others (i s : Fin 2) (f : (∀ j, TwoTypes j) → ℝ) :
    ∑ y : OthersSignals TwoTypes i, f (glue i s y) = ∑ t, f (profileOf i s t) := by
  have h : 1 - i ≠ i := by omega
  refine Fintype.sum_equiv
    { toFun := fun y => y ⟨1 - i, h⟩
      invFun := fun t _ => t
      left_inv := fun y => ?_
      right_inv := fun t => rfl } _ _ fun y => ?_
  · funext j
    obtain ⟨j, hj⟩ := j
    obtain rfl : j = 1 - i := by omega
    rfl
  · rw [glue_eq_profileOf i s y h]
    rfl

variable {q : ℝ} {h0 : 0 ≤ q} {h1 : q ≤ 1}

theorem sameLaw_profileOf (i s t : Fin 2) :
    (sameLaw q h0 h1).p (profileOf i s t) = if s = t then q / 2 else (1 - q) / 2 := by
  have : (profileOf i s t 0 = profileOf i s t 1) ↔ s = t := by
    revert i s t
    decide
  change (if _ then _ else _) = _
  simp only [this]

theorem sameLaw_marginal (i s : Fin 2) : (sameLaw q h0 h1).marginal i s = 1 / 2 := by
  rw [SignalLaw.marginal, sum_others i s fun x => (sameLaw q h0 h1).p x]
  simp only [sameLaw_profileOf]
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    simp only [Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero] <;> ring

/-- A buyer believes that the other has the same value with probability `q`. -/
theorem sameLaw_belief_sum (i s : Fin 2) (f : (∀ j, TwoTypes j) → ℝ) :
    ∑ y, (sameLaw q h0 h1).beliefs i s y * f (glue i s y) =
      ∑ t, (if s = t then q else 1 - q) * f (profileOf i s t) := by
  have h : ∀ y, (sameLaw q h0 h1).beliefs i s y * f (glue i s y) =
      (sameLaw q h0 h1).p (glue i s y) / (1 / 2) * f (glue i s y) := fun y => by
    rw [← sameLaw_marginal (h0 := h0) (h1 := h1) i s]
    rfl
  rw [Finset.sum_congr rfl fun y _ => h y,
    sum_others i s fun x => (sameLaw q h0 h1).p x / (1 / 2) * f x]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sameLaw_profileOf]
  split_ifs <;> ring

/-- Expected payoffs in the two-value environment. -/
theorem sameLaw_interim {B : Fin 2 → Type*} (Γ : Mechanism B) (β : ∀ i, Fin 2 → B i)
    (i s : Fin 2) (b : B i) :
    interimPayoff (sameLaw q h0 h1) Γ twoValues β i s b =
      ∑ t, (if s = t then q else 1 - q) *
        outcomePayoff Γ twoValues i (Function.update (playAt β (profileOf i s t)) i b)
          (profileOf i s t) :=
  sameLaw_belief_sum i s fun x =>
    outcomePayoff Γ twoValues i (Function.update (playAt β x) i b) x

/-- Both matrices of beliefs have full rank unless the values are independent. -/
theorem sameLaw_rank (hq : q ≠ 1 / 2) (i : Fin 2) :
    ((sameLaw q h0 h1).beliefs i).rank = Fintype.card (TwoTypes i) := by
  have hm : ∀ s, 0 < (sameLaw q h0 h1).marginal i s := fun s => by
    rw [sameLaw_marginal]; norm_num
  refine (rank_two_signals (X := TwoTypes) (P := sameLaw q h0 h1) (i := i) (s := (0 : Fin 2))
    (z := (1 : Fin 2)) (Fintype.card_fin 2) zero_ne_one (hm 0) (hm 1)).2 fun h => hq ?_
  -- compare the probabilities that the other has the value `10`
  let f : (∀ j, TwoTypes j) → ℝ := fun x => if x (1 - i) = 0 then 1 else 0
  have hf : ∀ y, f (glue i (0 : Fin 2) y) = f (glue i (1 : Fin 2) y) := fun y => by
    change (if _ then _ else _) = if _ then _ else _
    rw [glue_ne i (0 : Fin 2) y ⟨1 - i, by omega⟩, glue_ne i (1 : Fin 2) y ⟨1 - i, by omega⟩]
  have h2 := sameLaw_belief_sum (h0 := h0) (h1 := h1) i 0 f
  have h3 := sameLaw_belief_sum (h0 := h0) (h1 := h1) i 1 f
  have h4 : ∀ s t : Fin 2, f (profileOf i s t) = if t = 0 then 1 else 0 := by
    intro s t
    change (if (if 1 - i = i then s else t) = 0 then (1 : ℝ) else 0) = _
    rw [ite_eq_right (by omega : ¬ 1 - i = i)]
  rw [Finset.sum_congr rfl fun y _ => by rw [h, hf], h3] at h2
  simp only [h4, Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero] at h2
  linarith

/-- **The hypotheses of Proposition 10.2 can hold**: the private values `0` and `1` satisfy both
forms of the discrete single crossing condition, and with the distribution `sameLaw q`, `q ≠ 1/2`,
all matrices of beliefs have full row rank. -/
theorem proposition_10_2_instance (hq : q ≠ 1 / 2) :
    (gridValues fun _ : Fin 2 => 2).StrictCrossing ∧
      (gridValues fun _ : Fin 2 => 2).SingleCrossing ∧
      ∀ i, (SignalLaw.beliefs (X := (gridValues fun _ : Fin 2 => 2).Signal)
        (sameLaw q h0 h1) i).rank = 2 :=
  ⟨gridValues_strictCrossing _, (gridValues_strictCrossing _).singleCrossing, fun i =>
    (sameLaw_rank hq i).trans (Fintype.card_fin 2)⟩

/-- The highest value. -/
theorem iSup_twoValues (x : ∀ j, TwoTypes j) :
    ⨆ i, twoValues i x = max (tenTwenty (x 0)) (tenTwenty (x 1)) := by
  refine le_antisymm (ciSup_le fun i => ?_) (max_le ?_ ?_)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact le_ciSup (Finite.bddAbove_range fun i => twoValues i x) 0
  · exact le_ciSup (Finite.bddAbove_range fun i => twoValues i x) 1

/-- The expected highest value is `20 - 5 q`. -/
theorem sameLaw_surplus : surplus (sameLaw q h0 h1) twoValues = 20 - 5 * q := by
  rw [surplus, sum_pairUp]
  simp only [iSup_twoValues, sameLaw, pairUp_zero, pairUp_one, Fin.sum_univ_two, ↓reduceIte,
    zero_ne_one, one_ne_zero, tenTwenty]
  norm_num
  ring

theorem twoValues_profileOf (i s t k : Fin 2) :
    twoValues k (profileOf i s t) = if k = i then tenTwenty s else tenTwenty t := by
  unfold twoValues profileOf
  split_ifs <;> rfl

theorem update_profileOf (i s t z : Fin 2) :
    Function.update (profileOf i s t) i z = profileOf i z t := by
  revert i s t z
  decide

/-! ### Problem 10.1 -/

/-- The generalized VCG mechanism (10.2), (10.3) for two buyers with the values `10` and `20`. -/
noncomputable def twoValueVCG : Mechanism TwoTypes :=
  thresholdMechanism twoValues (equalShare twoValues)

/-- **Problem 10.1, the mechanism** (Krishna, p. 154). If the values are the same, each buyer gets
the object with probability `1/2`. Otherwise the buyer with the value `20` gets it. The winner pays
the value of the other buyer (`t` is the report of the other). -/
theorem problem_10_1_mechanism (i s t : Fin 2) :
    twoValueVCG.alloc (profileOf i s t) i = (if s = t then 1 / 2 else if s = 1 then 1 else 0) ∧
      twoValueVCG.pay (profileOf i s t) i =
        (if s = t then 1 / 2 else if s = 1 then 1 else 0) * tenTwenty t := by
  have hl : IsLeast {z | 0 < equalShare twoValues (Function.update (profileOf i s t) i z) i} t := by
    constructor
    · refine equalShare_pos_iff.2 fun k => ?_
      rw [update_profileOf, twoValues_profileOf, twoValues_profileOf, ite_eq_left rfl]
      split_ifs <;> exact le_rfl
    · intro z hz
      have hz' := equalShare_pos_iff.1 hz (1 - i)
      rw [update_profileOf, twoValues_profileOf, twoValues_profileOf, ite_eq_left rfl,
        ite_eq_right (by omega)] at hz'
      revert hz'
      unfold tenTwenty
      have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
      rcases h01 t with rfl | rfl <;> rcases h01 z with rfl | rfl <;> norm_num
  have ha : twoValueVCG.alloc (profileOf i s t) i =
      if s = t then 1 / 2 else if s = 1 then 1 else 0 := by
    change equalShare twoValues (profileOf i s t) i = _
    obtain ⟨e1, e2, e3⟩ := equation_10_2 twoValues (profileOf i s t) i
    split_ifs with h h'
    · have hall : ∀ k, twoValues k (profileOf i s t) = twoValues i (profileOf i s t) := by
        intro k
        rw [twoValues_profileOf, twoValues_profileOf, h]
        split_ifs <;> rfl
      rw [e3 fun k => (hall k).le, Finset.filter_true_of_mem fun k _ => hall k]
      simp
    · refine e1 fun k hk => ?_
      rw [twoValues_profileOf, twoValues_profileOf, ite_eq_left rfl, ite_eq_right hk, h',
        show t = 0 by omega]
      norm_num [tenTwenty]
    · refine e2 ⟨1 - i, ?_⟩
      rw [twoValues_profileOf, twoValues_profileOf, ite_eq_left rfl, ite_eq_right (by omega),
        show s = 0 by omega, show t = 1 by omega]
      norm_num [tenTwenty]
  refine ⟨ha, ?_⟩
  change equalShare twoValues (profileOf i s t) i * twoValues i _ = _
  rw [pivotalSignal_eq hl, update_profileOf, twoValues_profileOf, ite_eq_left rfl]
  exact congrArg (· * tenTwenty t) ha

/-- Truth-telling is an efficient ex post equilibrium of the mechanism. -/
theorem problem_10_1_exPost : IsExPostEq twoValueVCG twoValues (truthful TwoTypes) ∧
    EfficientRule twoValues twoValueVCG.alloc := by
  have hmono : StrictMono tenTwenty := by
    intro a b hab
    rw [show a = 0 by omega, show b = 1 by omega]
    norm_num [tenTwenty]
  refine ⟨(threshold_exPost (fun x i z z' h => ?_) (sharpThresholds_equalShare
    (fun x i z h hz k hk => ?_) fun x i h => discrete_least (S := {z : Fin 2 | _})
      ⟨x i, by simpa using h⟩)).1, efficientRule_equalShare _⟩
  · simp only [twoValues, Function.update_self]
    exact hmono.monotone h
  · simp only [twoValues, Function.update_self, Function.update_of_ne hk]
    exact (h k).trans_lt (hmono hz)

theorem pairUp_eq_profileOf (a b : Fin 2) :
    pairUp (X := TwoTypes) a b = profileOf 0 a b ∧
      pairUp (X := TwoTypes) a b = profileOf 1 b a := by
  constructor <;> funext j <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl

/-- The expected revenue of a direct mechanism in the two-value environment. -/
theorem sameLaw_revenue (K : Mechanism TwoTypes) :
    revenue (sameLaw q h0 h1) K (truthful TwoTypes) = ∑ a : Fin 2, ∑ b : Fin 2,
      (if a = b then q / 2 else (1 - q) / 2) *
        (K.pay (profileOf 0 a b) 0 + K.pay (profileOf 1 b a) 1) := by
  rw [revenue, sum_pairUp]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.sum_univ_two, playAt_truthful]
  nth_rw 2 [(pairUp_eq_profileOf a b).1]
  rw [(pairUp_eq_profileOf a b).2, ← (pairUp_eq_profileOf a b).1, (pairUp_eq_profileOf a b).2]
  rfl

/-- The generalized VCG mechanism has the expected revenue `10 + 5 q`. -/
theorem twoValueVCG_revenue :
    revenue (sameLaw q h0 h1) twoValueVCG (truthful TwoTypes) = 10 + 5 * q := by
  rw [sameLaw_revenue]
  simp only [problem_10_1_mechanism, Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero,
    tenTwenty]
  ring

/-- **Problem 10.1, the revenue** (Krishna, p. 154): with `q = 2/5` the expected revenue of the
generalized VCG mechanism is `12`. The expected highest value is `18`. -/
theorem problem_10_1 (h0 : 0 ≤ (2 / 5 : ℝ)) (h1 : (2 / 5 : ℝ) ≤ 1) :
    revenue (sameLaw (2 / 5) h0 h1) twoValueVCG (truthful TwoTypes) = 12 ∧
      surplus (sameLaw (2 / 5) h0 h1) twoValues = 18 := by
  rw [twoValueVCG_revenue, sameLaw_surplus]
  norm_num

/-- The payoffs in the generalized VCG mechanism: a buyer with the value `20` whose rival has `10`
gets `10`, and everybody else gets nothing. -/
theorem twoValueVCG_payoff (i s t : Fin 2) :
    outcomePayoff twoValueVCG twoValues i (profileOf i s t) (profileOf i s t) =
      if s = 1 ∧ t = 0 then 10 else 0 := by
  rw [outcomePayoff, (problem_10_1_mechanism i s t).1, (problem_10_1_mechanism i s t).2,
    twoValues_profileOf, ite_eq_left rfl]
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> norm_num [tenTwenty]

/-! ### Problem 10.3 -/

/-- Expected payoffs from truth-telling in a direct mechanism. -/
theorem sameLaw_interim_truthful (K : Mechanism TwoTypes) (i s : Fin 2) :
    interimPayoff (sameLaw q h0 h1) K twoValues (truthful TwoTypes) i s s =
      ∑ t, (if s = t then q else 1 - q) *
        outcomePayoff K twoValues i (profileOf i s t) (profileOf i s t) := by
  rw [sameLaw_interim]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [playAt_truthful, update_profileOf]

/-- **The Crémer-McLean payments in the two-value environment** (Krishna, p. 152 and Problem 10.3).
If `q ≠ 1/2`, the additional payments that make all expected payoffs zero are unique: buyer `i` pays
`10 (1 - q)² / (1 - 2 q)` if the other reports `10`, and `- 10 q (1 - q) / (1 - 2 q)` if the other
reports `20`. Both grow without bound as `q` approaches `1/2`, the case of independent values. -/
theorem cremer_mcLean_payments (hq : q ≠ 1 / 2) (c : ∀ i, OthersSignals TwoTypes i → ℝ) :
    (∀ i s, interimPayoff (sameLaw q h0 h1) (withLottery twoValueVCG c) twoValues
        (truthful TwoTypes) i s s = 0) ↔
      ∀ i, c i (fun _ => (0 : Fin 2)) = 10 * (1 - q) ^ 2 / (1 - 2 * q) ∧
        c i (fun _ => (1 : Fin 2)) = -(10 * q * (1 - q) / (1 - 2 * q)) := by
  have hd : 1 - 2 * q ≠ 0 := fun h => hq (by linarith)
  have hpay : ∀ i s, interimPayoff (sameLaw q h0 h1) (withLottery twoValueVCG c) twoValues
      (truthful TwoTypes) i s s = ∑ t, (if s = t then q else 1 - q) *
        ((if s = 1 ∧ t = 0 then 10 else 0) - c i (fun _ => t)) := by
    intro i s
    rw [sameLaw_interim_truthful]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h2 : (fun j : {j // j ≠ i} => profileOf i s t j) = fun _ => t :=
      funext fun j => ite_eq_right j.2
    have h3 : (withLottery twoValueVCG c).pay (profileOf i s t) i =
        twoValueVCG.pay (profileOf i s t) i + c i (fun _ => t) := by
      rw [← h2]; rfl
    rw [← twoValueVCG_payoff i s t, outcomePayoff, h3, outcomePayoff]
    simp only [withLottery]
    ring
  have hs : ∀ i, (∀ s, interimPayoff (sameLaw q h0 h1) (withLottery twoValueVCG c) twoValues
      (truthful TwoTypes) i s s = 0) ↔
        (q * -c i (fun _ => (0 : Fin 2)) + (1 - q) * -c i (fun _ => (1 : Fin 2)) = 0 ∧
          (1 - q) * (10 - c i (fun _ => (0 : Fin 2))) + q * -c i (fun _ => (1 : Fin 2)) = 0) := by
    intro i
    rw [Fin.forall_fin_two, hpay, hpay]
    simp only [Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero, false_and, and_false,
      and_self, zero_sub]
  refine forall_congr' fun i => (hs i).trans ?_
  generalize c i (fun _ => (0 : Fin 2)) = a
  generalize c i (fun _ => (1 : Fin 2)) = b
  constructor
  · rintro ⟨e1, e2⟩
    constructor
    · rw [eq_div_iff hd]
      linear_combination q * e1 - (1 - q) * e2
    · rw [← neg_div, eq_div_iff hd]
      linear_combination -(1 - q) * e1 + q * e2
  · rintro ⟨rfl, rfl⟩
    have hr : (1 - 2 * q) * (1 - 2 * q)⁻¹ = 1 := mul_inv_cancel₀ hd
    simp only [div_eq_mul_inv]
    constructor
    · ring
    · linear_combination -10 * (1 - q) * hr

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# What full extraction costs with two values

Krishna, *Auction Theory*, p. 153 and Problems 10.3 and 10.4.

* `problem_10_3`: the Crémer-McLean mechanism for `q = 2/5`. The additional payments are `18` if the
  other buyer reports `10` and `-12` if he reports `20`; the revenue is `18`.
* `problem_10_3_exPost_loss`: both buyers lose when both values are `10`.
* `claim_10_large_payments`: whatever the mechanism, full extraction requires that some buyer's
  payoff varies by at least `5 (1 - q) / |1 - 2 q|` with the value of the other.
  `claim_10_unbounded_payments`: payoffs become arbitrarily large, in absolute value, as the values
  become almost independent.
* `problem_10_4`: no mechanism with nonnegative payoffs at all realizations extracts all surplus.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {q : ℝ} {h0 : 0 ≤ q} {h1 : q ≤ 1}

/-- The two additional payments of Problem 10.3: `18` against the report `10`, and `-12` against the
report `20`. -/
noncomputable def problemPayments (i : Fin 2) (y : OthersSignals TwoTypes i) : ℝ :=
  if ∀ j, y j = 0 then 18 else -12

/-- **Problem 10.3** (Krishna, p. 154). For `q = 2/5` the Crémer-McLean mechanism adds to the
generalized VCG mechanism the payments `c_i(10) = 18` and `c_i(20) = -12`. Truth-telling is an ex
post equilibrium, the allocation is efficient, all expected payoffs are zero, and the expected
revenue is `18`. No other payments `c_i(x_{-i})` make all expected payoffs zero. -/
theorem problem_10_3 (h0 : 0 ≤ (2 / 5 : ℝ)) (h1 : (2 / 5 : ℝ) ≤ 1) :
    IsExPostEq (withLottery twoValueVCG problemPayments) twoValues (truthful TwoTypes) ∧
      EfficientRule twoValues (withLottery twoValueVCG problemPayments).alloc ∧
      (∀ i s, interimPayoff (sameLaw (2 / 5) h0 h1) (withLottery twoValueVCG problemPayments)
        twoValues (truthful TwoTypes) i s s = 0) ∧
      revenue (sameLaw (2 / 5) h0 h1) (withLottery twoValueVCG problemPayments)
        (truthful TwoTypes) = 18 ∧
      ∀ c : ∀ i, OthersSignals TwoTypes i → ℝ,
        (∀ i s, interimPayoff (sameLaw (2 / 5) h0 h1) (withLottery twoValueVCG c) twoValues
          (truthful TwoTypes) i s s = 0) →
        ∀ i, c i (fun _ => (0 : Fin 2)) = 18 ∧ c i (fun _ => (1 : Fin 2)) = -12 := by
  have hz : ∀ i s, interimPayoff (sameLaw (2 / 5) h0 h1) (withLottery twoValueVCG problemPayments)
      twoValues (truthful TwoTypes) i s s = 0 := by
    refine (cremer_mcLean_payments (by norm_num) _).2 fun i => ⟨?_, ?_⟩
    · rw [problemPayments, ite_eq_left fun _ => rfl]
      norm_num
    · rw [problemPayments, ite_eq_right fun h =>
        one_ne_zero (h ⟨1 - i, by omega⟩ : (1 : Fin 2) = 0)]
      norm_num
  refine ⟨withLottery_exPost problem_10_1_exPost.1 _, problem_10_1_exPost.2, hz, ?_,
    fun c hc i => ?_⟩
  · rw [revenue_eq_surplus problem_10_1_exPost.2 hz, sameLaw_surplus]
    norm_num
  · have h := (cremer_mcLean_payments (by norm_num) c).1 hc i
    norm_num at h
    exact h

/-- **The Crémer-McLean mechanism is not individually rational ex post** (Krishna, p. 153): when
both values are `10`, each buyer has the payoff `-18`. -/
theorem problem_10_3_exPost_loss (i : Fin 2) :
    outcomePayoff (withLottery twoValueVCG problemPayments) twoValues i (profileOf i 0 0)
      (profileOf i 0 0) = -18 := by
  have h2 : (fun j : {j // j ≠ i} => profileOf i 0 0 j) = fun _ => (0 : Fin 2) :=
    funext fun j => ite_eq_right j.2
  have h3 : (withLottery twoValueVCG problemPayments).pay (profileOf i 0 0) i =
      twoValueVCG.pay (profileOf i 0 0) i + 18 := by
    change _ + problemPayments i _ = _
    rw [h2, problemPayments, ite_eq_left fun _ => rfl]
  have h4 := twoValueVCG_payoff i 0 0
  rw [outcomePayoff] at h4
  rw [outcomePayoff, h3]
  simp only [withLottery]
  norm_num at h4
  linarith

/-- **Full extraction and the payoffs of the low type.** Let a mechanism with feasible allocations
have a Bayesian-Nash equilibrium in which no expected payoff is negative and the revenue is the
expected highest value. Then for some buyer `i` the payoffs `g_i(t)` with the value `10`, when the
other buyer has the value `t`, satisfy `5 (1 - q) ≤ (1 - 2 q) (g_i(20) - g_i(10))`, and
`q g_i(10) + (1 - q) g_i(20) = 0`. -/
theorem extraction_low_type (hq0 : 0 < q) (hq1 : q < 1) {B : Fin 2 → Type*} {Γ : Mechanism B}
    {β : ∀ i, Fin 2 → B i} (hf : ∀ b, Γ.alloc b ∈ saleAlloc (Fin 2))
    (h : IsBayesEq (sameLaw q h0 h1) Γ twoValues β)
    (hir : ∀ i s, 0 ≤ interimPayoff (sameLaw q h0 h1) Γ twoValues β i s (β i s))
    (hrev : revenue (sameLaw q h0 h1) Γ β = surplus (sameLaw q h0 h1) twoValues) :
    ∃ i, 5 * (1 - q) ≤ (1 - 2 * q) *
        (outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) -
          outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0)) ∧
      q * outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0) +
        (1 - q) * outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) =
          0 := by
  obtain ⟨hz, he⟩ := extraction_consequences twoValues_nonneg hf hir hrev
  have hp : ∀ i s t, 0 < (sameLaw q h0 h1).p (profileOf i s t) := by
    intro i s t
    rw [sameLaw_profileOf]
    split_ifs <;> linarith
  -- a buyer with `10` whose rival has `20` gets nothing
  have ha1 : ∀ i, Γ.alloc (playAt β (profileOf i 0 1)) i = 0 := by
    intro i
    have h2 := he _ (hp i 0 1)
    have h3 := hf (playAt β (profileOf i 0 1))
    have h4 := h3.1
    have h5 := h3.2
    rw [iSup_twoValues, Fin.sum_univ_two] at h2
    rw [Fin.sum_univ_two] at h5
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · have e0 : profileOf 0 0 1 0 = 0 := rfl
      have e1 : profileOf 0 0 1 1 = 1 := rfl
      simp only [twoValues, e0, e1, tenTwenty, ↓reduceIte, one_ne_zero] at h2
      norm_num at h2
      linarith [h4 0]
    · have e0 : profileOf 1 0 1 0 = 1 := rfl
      have e1 : profileOf 1 0 1 1 = 0 := rfl
      simp only [twoValues, e0, e1, tenTwenty, ↓reduceIte, one_ne_zero] at h2
      norm_num at h2
      linarith [h4 1]
  -- if both have `10`, somebody gets the object
  have ha0 : Γ.alloc (playAt β (profileOf 0 0 0)) 0 +
      Γ.alloc (playAt β (profileOf 1 0 0)) 1 = 1 := by
    have e : profileOf 1 0 0 = profileOf 0 0 0 := by decide
    have h2 := he _ (hp 0 0 0)
    have e0 : profileOf 0 0 0 0 = 0 := rfl
    have e1 : profileOf 0 0 0 1 = 0 := rfl
    rw [iSup_twoValues, Fin.sum_univ_two] at h2
    simp only [twoValues, e0, e1, tenTwenty, ↓reduceIte, max_self] at h2
    rw [e]
    linarith
  -- the zero expected payoff of `10`, and the incentive of `20` to report `10`
  have hzero : ∀ i, q * outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0) +
      (1 - q) * outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) = 0 := by
    intro i
    have h2 := hz i 0 (by rw [sameLaw_marginal]; norm_num)
    rw [interimPayoff_self, sameLaw_belief_sum i 0 fun x =>
      outcomePayoff Γ twoValues i (playAt β x) x] at h2
    simpa only [Fin.sum_univ_two, ↓reduceIte, zero_ne_one] using h2
  have hdev : ∀ i, (1 - q) * (outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0))
        (profileOf i 0 0) + 10 * Γ.alloc (playAt β (profileOf i 0 0)) i) +
      q * outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) ≤ 0 := by
    intro i
    have h2 := h i 1 (β i 0)
    rw [hz i 1 (by rw [sameLaw_marginal]; norm_num), sameLaw_interim] at h2
    have h3 : ∀ t, outcomePayoff Γ twoValues i
        (Function.update (playAt β (profileOf i 1 t)) i (β i 0)) (profileOf i 1 t) =
        outcomePayoff Γ twoValues i (playAt β (profileOf i 0 t)) (profileOf i 0 t) +
          10 * Γ.alloc (playAt β (profileOf i 0 t)) i := by
      intro t
      rw [← playAt_update_signal, update_profileOf, outcomePayoff, outcomePayoff,
        twoValues_profileOf, twoValues_profileOf, ite_eq_left rfl, ite_eq_left rfl, tenTwenty,
        tenTwenty, ite_eq_left rfl, ite_eq_right one_ne_zero]
      ring
    simp only [h3, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, ha1, mul_zero, add_zero] at h2
    exact h2
  have key : ∀ i, 10 * (1 - q) * Γ.alloc (playAt β (profileOf i 0 0)) i ≤ (1 - 2 * q) *
      (outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) -
        outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0)) := by
    intro i
    linarith [hzero i, hdev i]
  by_cases hhalf : 1 / 2 ≤ Γ.alloc (playAt β (profileOf 0 0 0)) 0
  · refine ⟨0, le_trans ?_ (key 0), hzero 0⟩
    nlinarith
  · refine ⟨1, le_trans ?_ (key 1), hzero 1⟩
    have : 1 / 2 ≤ Γ.alloc (playAt β (profileOf 1 0 0)) 1 := by linarith
    nlinarith

/-- **Almost independent values make the payments large** (Krishna, p. 153). In every mechanism that
extracts all surplus, some buyer with the value `10` has payoffs against the other's values `10` and
`20` that differ by at least `5 (1 - q) / |1 - 2 q|`. In particular, extraction is impossible if
`q = 1/2`. -/
theorem claim_10_large_payments (hq0 : 0 < q) (hq1 : q < 1) {B : Fin 2 → Type*} {Γ : Mechanism B}
    {β : ∀ i, Fin 2 → B i} (hf : ∀ b, Γ.alloc b ∈ saleAlloc (Fin 2))
    (h : IsBayesEq (sameLaw q h0 h1) Γ twoValues β)
    (hir : ∀ i s, 0 ≤ interimPayoff (sameLaw q h0 h1) Γ twoValues β i s (β i s))
    (hrev : revenue (sameLaw q h0 h1) Γ β = surplus (sameLaw q h0 h1) twoValues) :
    q ≠ 1 / 2 ∧ ∃ i, 5 * (1 - q) / |1 - 2 * q| ≤
      |outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) -
        outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0)| := by
  obtain ⟨i, hi, -⟩ := extraction_low_type hq0 hq1 hf h hir hrev
  have hq : q ≠ 1 / 2 := by
    intro hq
    rw [hq] at hi
    norm_num at hi
  refine ⟨hq, i, ?_⟩
  have hd : 0 < |1 - 2 * q| := abs_pos.2 fun h => hq (by linarith)
  rw [div_le_iff₀ hd, ← abs_mul]
  refine hi.trans (le_trans (le_of_eq ?_) (le_abs_self _))
  ring

/-- **The payments grow without bound** (Krishna, p. 153: the necessary payments "may be very
large"). For every `C` there is `δ > 0` such that, if `q` is within `δ` of `1/2`, every mechanism
that extracts all surplus gives some buyer, at some pair of values, a payoff above `C` or below
`-C`. -/
theorem claim_10_unbounded_payments (C : ℝ) : ∃ δ > 0, ∀ (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1),
    |q - 1 / 2| < δ → ∀ (B : Fin 2 → Type*) (Γ : Mechanism B) (β : ∀ i, Fin 2 → B i),
      (∀ b, Γ.alloc b ∈ saleAlloc (Fin 2)) → IsBayesEq (sameLaw q h0 h1) Γ twoValues β →
      (∀ i s, 0 ≤ interimPayoff (sameLaw q h0 h1) Γ twoValues β i s (β i s)) →
      revenue (sameLaw q h0 h1) Γ β = surplus (sameLaw q h0 h1) twoValues →
      ∃ i x, C < |outcomePayoff Γ twoValues i (playAt β x) x| := by
  have hC : 0 < |C| + 1 := by positivity
  refine ⟨min (1 / 4) (1 / (4 * (|C| + 1))), by positivity, ?_⟩
  intro q h0 h1 hq B Γ β hf h hir hrev
  have hq4 := abs_lt.1 (hq.trans_le (min_le_left _ _))
  obtain ⟨hne, i, hi⟩ := claim_10_large_payments (by linarith) (by linarith) hf h hir hrev
  have hd : 0 < |1 - 2 * q| := abs_pos.2 fun h => hne (by linarith)
  have hd2 : |1 - 2 * q| = 2 * |q - 1 / 2| := by
    rw [show 1 - 2 * q = -(2 * (q - 1 / 2)) by ring, abs_neg, abs_mul, abs_two]
  have h3 : |1 - 2 * q| * (2 * (|C| + 1)) < 1 := by
    have h4 := hq.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h4
    rw [hd2]
    linarith
  rw [div_le_iff₀ hd] at hi
  set a := outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) with ha
  set b := outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0) with hb
  have h5 : 2 * (|C| + 1) < |a - b| := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hd.le
    linarith
  have h6 := abs_sub a b
  by_cases h7 : C < |a|
  · exact ⟨i, _, h7⟩
  · refine ⟨i, _, (?_ : C < |b|)⟩
    linarith [le_abs_self C]

/-- **Problem 10.4** (Krishna, p. 154): no. For `q = 2/5`, take any mechanism with feasible
allocations, with any messages, and a Bayesian-Nash equilibrium of it in which every buyer has a
nonnegative payoff at every realization of the values. Its expected revenue is less than `18`, the
expected highest value. So no incentive compatible mechanism of this kind extracts all surplus. -/
theorem problem_10_4 (h0 : 0 ≤ (2 / 5 : ℝ)) (h1 : (2 / 5 : ℝ) ≤ 1) {B : Fin 2 → Type*}
    {Γ : Mechanism B} {β : ∀ i, Fin 2 → B i} (hf : ∀ b, Γ.alloc b ∈ saleAlloc (Fin 2))
    (h : IsBayesEq (sameLaw (2 / 5) h0 h1) Γ twoValues β)
    (hpos : ∀ i x, 0 ≤ outcomePayoff Γ twoValues i (playAt β x) x) :
    revenue (sameLaw (2 / 5) h0 h1) Γ β < 18 := by
  have hir : ∀ i s, 0 ≤ interimPayoff (sameLaw (2 / 5) h0 h1) Γ twoValues β i s (β i s) := by
    intro i s
    rw [interimPayoff_self]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (SignalLaw.beliefs_nonneg i s y) (hpos i _)
  have hsur : surplus (sameLaw (2 / 5) h0 h1) twoValues = 18 := by
    rw [sameLaw_surplus]; norm_num
  refine lt_of_le_of_ne (hsur ▸ revenue_le_surplus twoValues_nonneg hf hir) fun he => ?_
  obtain ⟨i, h2, h3⟩ := extraction_low_type (by norm_num) (by norm_num) hf h hir
    (he.trans hsur.symm)
  have h4 := hpos i (profileOf i 0 0)
  have h5 := hpos i (profileOf i 0 1)
  norm_num at h2 h3
  linarith

end Krishna.InterdependentMechanisms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A mechanism with several equilibria

Krishna, *Auction Theory*, Problem 10.2, p. 154.

* `problemMechanism`: the mechanism of the problem.
* `problem_10_2_a`: it is incentive compatible and individually rational; expected payoffs are
  zero.
* `problem_10_2_b`: its expected revenue in the truthful equilibrium is `18`, the expected highest
  value.
* `problem_10_2_c`: all equilibria, also in mixed strategies. A buyer with the value `10` always
  reports it. A buyer with the value `20` may report `10` with any probability, as long as at most
  one of the two buyers does so. `problem_10_2_c_pure`: there are three equilibria in pure
  strategies.
* `problem_10_2_c_participation`: in every other equilibrium than the truthful one, one buyer has a
  negative expected payoff.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

/-- **The mechanism of Problem 10.2** (Krishna, p. 154). Payments are expected payments over the
random choice of the winner. If both report `20`, one of them, chosen at random, gets the object and
pays `20`. If both report `10`, the one who gets it pays `19` and the other pays `9`, which is `14`
on average. If the reports differ, the buyer who reports `20` gets the object and pays `20`, and the
other receives `6`. -/
noncomputable def problemMechanism : Mechanism TwoTypes where
  alloc b i := if b 0 = b 1 then 1 / 2 else if b i = 1 then 1 else 0
  pay b i := if b 0 = b 1 then (if b i = 1 then 1 / 2 * 20 else 1 / 2 * 19 + 1 / 2 * 9)
    else if b i = 1 then 20 else -6

/-- The payoffs when buyer `i` reports `a`, the other reports `b`, and the values are `s`, `t`. -/
theorem problemMechanism_payoff (i a b s t : Fin 2) :
    outcomePayoff problemMechanism twoValues i (profileOf i a b) (profileOf i s t) =
      if a = b then (if a = 1 then tenTwenty s / 2 - 10 else tenTwenty s / 2 - 14)
        else if a = 1 then tenTwenty s - 20 else 6 := by
  have h : (profileOf i a b 0 = profileOf i a b 1) ↔ a = b := by
    revert i a b
    decide
  have h2 : profileOf i a b i = a := ite_eq_left rfl
  rw [outcomePayoff, twoValues_profileOf, ite_eq_left rfl]
  simp only [problemMechanism, h, h2]
  split_ifs <;> ring

variable (h0 : 0 ≤ (2 / 5 : ℝ)) (h1 : (2 / 5 : ℝ) ≤ 1)

/-- The expected payoff of buyer `i` with the value `s` who reports `a`, when the others tell the
truth. -/
theorem problem_10_2_interim (i s a : Fin 2) :
    interimPayoff (sameLaw (2 / 5) h0 h1) problemMechanism twoValues (truthful TwoTypes) i s a =
      if s = 0 ∧ a = 1 then -7 else 0 := by
  rw [sameLaw_interim]
  simp only [playAt_truthful, update_profileOf, problemMechanism_payoff, Fin.sum_univ_two]
  have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  rcases h01 s with rfl | rfl <;> rcases h01 a with rfl | rfl <;> norm_num [tenTwenty]

/-- **Problem 10.2(a)** (Krishna, p. 154). The mechanism is incentive compatible and individually
rational: truth-telling is a Bayesian-Nash equilibrium, and all expected payoffs are zero. A buyer
with the value `20` is indifferent between his two reports. -/
theorem problem_10_2_a :
    IsBayesEq (sameLaw (2 / 5) h0 h1) problemMechanism twoValues (truthful TwoTypes) ∧
      ∀ i s, interimPayoff (sameLaw (2 / 5) h0 h1) problemMechanism twoValues
        (truthful TwoTypes) i s s = 0 := by
  have hz : ∀ i s, interimPayoff (sameLaw (2 / 5) h0 h1) problemMechanism twoValues
      (truthful TwoTypes) i s s = 0 := by
    intro i s
    rw [problem_10_2_interim]
    refine ite_eq_right fun h => ?_
    exact zero_ne_one (h.1.symm.trans h.2)
  refine ⟨fun i s b => ?_, hz⟩
  refine le_of_le_of_eq ?_ (hz i s).symm
  rw [problem_10_2_interim]
  split_ifs <;> norm_num

/-- **Problem 10.2(b)** (Krishna, p. 154). The expected revenue in the truthful equilibrium is `18`,
the expected highest value. -/
theorem problem_10_2_b :
    revenue (sameLaw (2 / 5) h0 h1) problemMechanism (truthful TwoTypes) = 18 ∧
      surplus (sameLaw (2 / 5) h0 h1) twoValues = 18 := by
  have hs : surplus (sameLaw (2 / 5) h0 h1) twoValues = 18 := by
    rw [sameLaw_surplus]; norm_num
  refine ⟨?_, hs⟩
  rw [← hs]
  refine revenue_eq_surplus (fun x => ⟨⟨fun i => ?_, ?_⟩, fun i hi k => ?_⟩)
    (problem_10_2_a h0 h1).2
  · simp only [problemMechanism]
    split_ifs <;> norm_num
  · simp only [problemMechanism, playAt_truthful, Fin.sum_univ_two]
    have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
    rcases h01 (x 0) with h | h <;> rcases h01 (x 1) with h' | h' <;> norm_num [h, h']
  · have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
    simp only [problemMechanism, playAt_truthful] at hi
    unfold twoValues tenTwenty
    rcases h01 (x 0) with h | h <;> rcases h01 (x 1) with h' | h' <;>
      rcases h01 i with rfl | rfl <;> rcases h01 k with rfl | rfl <;>
        first
          | (norm_num [h, h']; done)
          | norm_num [h, h'] at hi

/-! ### All equilibria -/

/-- The probability of the report `b` for a buyer who reports `10` with probability `w`. -/
def reportWeight (w : ℝ) (b : Fin 2) : ℝ := if b = 0 then w else 1 - w

/-- The expected payoff of buyer `i` with the value `s` from the report `a`, when the other buyer
reports `10` with probability `w t` if his value is `t`. -/
noncomputable def mixedPayoff (i s a : Fin 2) (w : Fin 2 → ℝ) : ℝ :=
  ∑ t, (if s = t then 2 / 5 else 1 - 2 / 5) * ∑ b, reportWeight (w t) b *
    outcomePayoff problemMechanism twoValues i (profileOf i a b) (profileOf i s t)

/-- **Equilibrium in mixed strategies.** `r i s` is the probability with which buyer `i` with the
value `s` reports `10`. Every report that is made with positive probability is a best one. -/
def IsMixedEq (r : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i s, 0 ≤ r i s ∧ r i s ≤ 1) ∧
    ∀ i s a, 0 < reportWeight (r i s) a → ∀ b, mixedPayoff i s b (r (1 - i)) ≤
      mixedPayoff i s a (r (1 - i))

/-- The payoffs from both reports at both values. -/
theorem mixedPayoff_eq (i : Fin 2) (w : Fin 2 → ℝ) :
    mixedPayoff i 0 0 w = 6 - 15 * (2 / 5 * w 0 + 3 / 5 * w 1) ∧
      mixedPayoff i 0 1 w = -5 - 5 * (2 / 5 * w 0 + 3 / 5 * w 1) ∧
      mixedPayoff i 1 0 w = 6 - 10 * (3 / 5 * w 0 + 2 / 5 * w 1) ∧
      mixedPayoff i 1 1 w = 0 := by
  simp only [mixedPayoff, reportWeight, problemMechanism_payoff, Fin.sum_univ_two, tenTwenty,
    ↓reduceIte, zero_ne_one, one_ne_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **Problem 10.2(c)** (Krishna, p. 154): yes. The equilibria are the following: buyers with the
value `10` report it, and at most one of the buyers reports `10` with positive probability when his
value is `20`. That probability is arbitrary. -/
theorem problem_10_2_c (r : Fin 2 → Fin 2 → ℝ) : IsMixedEq r ↔
    (∀ i s, 0 ≤ r i s ∧ r i s ≤ 1) ∧ (∀ i, r i 0 = 1) ∧ (r 0 1 = 0 ∨ r 1 1 = 0) := by
  unfold IsMixedEq
  refine and_congr_right fun hr => ?_
  have w0 : ∀ w, reportWeight w 0 = w := fun w => rfl
  have w1 : ∀ w, reportWeight w 1 = 1 - w := fun w => rfl
  constructor
  · intro h
    have hlow : ∀ i, r i 0 = 1 := by
      intro i
      by_contra hne
      have h2 := h i 0 1 (by rw [w1]; linarith [lt_of_le_of_ne (hr i 0).2 hne]) 0
      rw [(mixedPayoff_eq i _).1, (mixedPayoff_eq i _).2.1] at h2
      linarith [(hr (1 - i) 0).2, (hr (1 - i) 1).2]
    refine ⟨hlow, ?_⟩
    by_contra hne
    rw [not_or] at hne
    have h2 := h 0 1 0 (by rw [w0]; exact lt_of_le_of_ne (hr 0 1).1 (Ne.symm hne.1)) 1
    rw [(mixedPayoff_eq 0 _).2.2.1, (mixedPayoff_eq 0 _).2.2.2, hlow] at h2
    have h3 : 0 < r 1 1 := lt_of_le_of_ne (hr 1 1).1 (Ne.symm hne.2)
    have h4 : r (1 - 0) 1 = r 1 1 := rfl
    linarith
  · rintro ⟨hlow, hhigh⟩ i s a ha b
    obtain ⟨e1, e2, e3, e4⟩ := mixedPayoff_eq i (r (1 - i))
    have h5 := (hr (1 - i) 1)
    have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
    rw [hlow] at e1 e2 e3
    rcases h01 s with rfl | rfl <;> rcases h01 a with rfl | rfl <;>
      rcases h01 b with rfl | rfl
    · exact le_rfl
    · linarith
    · rw [w1, hlow, sub_self] at ha
      exact absurd ha (lt_irrefl _)
    · exact le_rfl
    · exact le_rfl
    · -- buyer `i` reports `10` at the value `20`, so the other does not
      rw [w0] at ha
      have h6 : r (1 - i) 1 = 0 := by
        rcases h01 i with rfl | rfl
        · exact hhigh.resolve_left ha.ne'
        · exact hhigh.resolve_right ha.ne'
      rw [e3, e4, h6]
      norm_num
    · rw [e3, e4]
      linarith
    · exact le_rfl

/-- Pure strategies as mixed strategies. -/
theorem isBayesEq_iff_isMixedEq (β : ∀ i, TwoTypes i → TwoTypes i) :
    IsBayesEq (sameLaw (2 / 5) h0 h1) problemMechanism twoValues β ↔
      IsMixedEq fun i s => if β i s = 0 then 1 else 0 := by
  have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  have hw : ∀ i (s a : Fin 2), reportWeight (if β i s = 0 then 1 else 0) a =
      if a = β i s then 1 else 0 := by
    intro i s a
    unfold reportWeight
    rcases h01 (β i s) with h | h <;> rcases h01 a with rfl | rfl <;> norm_num [h]
  have hpay : ∀ i (s a : Fin 2), mixedPayoff i s a (fun s => if β (1 - i) s = 0 then 1 else 0) =
      interimPayoff (sameLaw (2 / 5) h0 h1) problemMechanism twoValues β i s a := by
    intro i s a
    rw [sameLaw_interim, mixedPayoff]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    simp only [hw, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact ite_eq_left rfl
    · rw [Function.update_of_ne hj]
      obtain rfl : j = 1 - i := by omega
      change (if _ then _ else _) = β (1 - i) (if _ then _ else _)
      rw [ite_eq_right hj, ite_eq_right hj]
  constructor
  · refine fun h => ⟨fun i s => by dsimp only; split_ifs <;> norm_num, fun i s a ha b => ?_⟩
    rw [hw] at ha
    have : a = β i s := by
      by_contra hne
      rw [ite_eq_right hne] at ha
      exact lt_irrefl _ ha
    rw [hpay, hpay, this]
    exact h i s b
  · intro h i s b
    have h2 := h.2 i s (β i s) (by rw [hw, ite_eq_left rfl]; exact one_pos) b
    rwa [hpay, hpay] at h2

/-- **Problem 10.2(c), pure strategies** (Krishna, p. 154). Strategies are a Bayesian-Nash
equilibrium if and only if both buyers report the value `10` truthfully, and at least one of them
reports the value `20` truthfully. So there are two equilibria that are not truthful: in each of
them one buyer always reports `10`. -/
theorem problem_10_2_c_pure (β : ∀ i, TwoTypes i → TwoTypes i) :
    IsBayesEq (sameLaw (2 / 5) h0 h1) problemMechanism twoValues β ↔
      (∀ i, β i 0 = 0) ∧ (β 0 1 = 1 ∨ β 1 1 = 1) := by
  have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  have h2 : ∀ z : Fin 2, (if z = 0 then (1 : ℝ) else 0) = 0 ↔ z = 1 := by
    intro z
    rcases h01 z with rfl | rfl <;> norm_num
  have h3 : ∀ z : Fin 2, (if z = 0 then (1 : ℝ) else 0) = 1 ↔ z = 0 := by
    intro z
    rcases h01 z with rfl | rfl <;> norm_num
  rw [isBayesEq_iff_isMixedEq, problem_10_2_c]
  simp only [h2, h3]
  exact and_iff_right fun i s => by split_ifs <;> norm_num

/-- **The other equilibria violate individual rationality.** If the other buyer reports `10` with
probability `w` at the value `20`, a truthful buyer with the value `10` has the expected payoff
`-9 w`. So the truthful equilibrium is the only one in which both buyers want to participate. -/
theorem problem_10_2_c_participation {r : Fin 2 → Fin 2 → ℝ} (h : IsMixedEq r) :
    (∀ i, mixedPayoff i 0 0 (r (1 - i)) = -9 * r (1 - i) 1) ∧
      ((∀ i, 0 ≤ mixedPayoff i 0 0 (r (1 - i))) ↔ ∀ i, r i 1 = 0) := by
  obtain ⟨hr, hlow, -⟩ := (problem_10_2_c r).1 h
  have hp : ∀ i, mixedPayoff i 0 0 (r (1 - i)) = -9 * r (1 - i) 1 := by
    intro i
    rw [(mixedPayoff_eq i _).1, hlow]
    ring
  refine ⟨hp, fun h2 i => ?_, fun h2 i => by rw [hp, h2, mul_zero]⟩
  have h3 := h2 (1 - i)
  rw [hp, sub_sub_cancel] at h3
  linarith [(hr i 1).1]

end Krishna.InterdependentMechanisms

set_option linter.style.longLine false
#print axioms Krishna.InterdependentMechanisms.outcomePayoff
#print axioms Krishna.InterdependentMechanisms.directOf
#print axioms Krishna.InterdependentMechanisms.truthful
#print axioms Krishna.InterdependentMechanisms.playAt_truthful
#print axioms Krishna.InterdependentMechanisms.lotteries
#print axioms Krishna.InterdependentMechanisms.EfficientRule
#print axioms Krishna.InterdependentMechanisms.EfficientRule.eq_one
#print axioms Krishna.InterdependentMechanisms.EfficientRule.le_one
#print axioms Krishna.InterdependentMechanisms.EfficientRule.eq_zero
#print axioms Krishna.InterdependentMechanisms.efficientRule_iff_welfare
#print axioms Krishna.InterdependentMechanisms.IsExPostEq
#print axioms Krishna.InterdependentMechanisms.directOf_payoff
#print axioms Krishna.InterdependentMechanisms.playAt_update_signal
#print axioms Krishna.InterdependentMechanisms.revelation_exPost
#print axioms Krishna.InterdependentMechanisms.mechanismGame
#print axioms Krishna.InterdependentMechanisms.revelation_bayesian
#print axioms Krishna.InterdependentMechanisms.isExPostEq_iff_noRegret
#print axioms Krishna.InterdependentMechanisms.IsExPostEq.isExPost
#print axioms Krishna.InterdependentMechanisms.IsExPostEq.isAlwaysOptimal
#print axioms Krishna.InterdependentMechanisms.exampleSignal
#print axioms Krishna.InterdependentMechanisms.exampleValue
#print axioms Krishna.InterdependentMechanisms.exampleValueOn
#print axioms Krishna.InterdependentMechanisms.exampleDeriv
#print axioms Krishna.InterdependentMechanisms.exampleDeriv_spec
#print axioms Krishna.InterdependentMechanisms.example_10_1_not_singleCrossing
#print axioms Krishna.InterdependentMechanisms.example_10_1_values
#print axioms Krishna.InterdependentMechanisms.exampleProfile
#print axioms Krishna.InterdependentMechanisms.exampleProfile_zero
#print axioms Krishna.InterdependentMechanisms.exampleProfile_one
#print axioms Krishna.InterdependentMechanisms.example_10_1_alloc
#print axioms Krishna.InterdependentMechanisms.example_10_1_update
#print axioms Krishna.InterdependentMechanisms.example_10_1_constraints
#print axioms Krishna.InterdependentMechanisms.example_10_1
#print axioms Krishna.InterdependentMechanisms.example_10_1_independent
#print axioms Krishna.InterdependentMechanisms.example_10_1_bayesian
#print axioms Krishna.InterdependentMechanisms.sameBounds
#print axioms Krishna.InterdependentMechanisms.commonProfile
#print axioms Krishna.InterdependentMechanisms.measurable_commonProfile
#print axioms Krishna.InterdependentMechanisms.commonSignals
#print axioms Krishna.InterdependentMechanisms.finesMechanism
#print axioms Krishna.InterdependentMechanisms.example_10_1_correlated
#print axioms Krishna.InterdependentMechanisms.pivotalSignal
#print axioms Krishna.InterdependentMechanisms.thresholdMechanism
#print axioms Krishna.InterdependentMechanisms.pivotalSignal_eq
#print axioms Krishna.InterdependentMechanisms.pivotalSignal_update
#print axioms Krishna.InterdependentMechanisms.SharpThresholds
#print axioms Krishna.InterdependentMechanisms.SharpThresholds.mk
#print axioms Krishna.InterdependentMechanisms.SharpThresholds.nonneg
#print axioms Krishna.InterdependentMechanisms.SharpThresholds.le_one
#print axioms Krishna.InterdependentMechanisms.SharpThresholds.least
#print axioms Krishna.InterdependentMechanisms.SharpThresholds.raise
#print axioms Krishna.InterdependentMechanisms.threshold_payoff
#print axioms Krishna.InterdependentMechanisms.threshold_payoff_zero
#print axioms Krishna.InterdependentMechanisms.threshold_exPost
#print axioms Krishna.InterdependentMechanisms.equalShare
#print axioms Krishna.InterdependentMechanisms.equalShare_pos_iff
#print axioms Krishna.InterdependentMechanisms.efficientRule_equalShare
#print axioms Krishna.InterdependentMechanisms.equation_10_2
#print axioms Krishna.InterdependentMechanisms.sharpThresholds_equalShare
#print axioms Krishna.InterdependentMechanisms.SignalOf
#print axioms Krishna.InterdependentMechanisms.valueOf
#print axioms Krishna.InterdependentMechanisms.signal_mem_box
#print axioms Krishna.InterdependentMechanisms.coe_update
#print axioms Krishna.InterdependentMechanisms.valueOf_update
#print axioms Krishna.InterdependentMechanisms.generalizedVCG
#print axioms Krishna.InterdependentMechanisms.valueOf_strictMono
#print axioms Krishna.InterdependentMechanisms.valueOf_continuous
#print axioms Krishna.InterdependentMechanisms.exists_least_top
#print axioms Krishna.InterdependentMechanisms.CrossesOnce
#print axioms Krishna.InterdependentMechanisms.crossesOnce_of_singleCrossing
#print axioms Krishna.InterdependentMechanisms.sharpThresholds_of_crossesOnce
#print axioms Krishna.InterdependentMechanisms.proposition_10_1_crossesOnce
#print axioms Krishna.InterdependentMechanisms.proposition_10_1
#print axioms Krishna.InterdependentMechanisms.proposition_10_1_nonneg
#print axioms Krishna.InterdependentMechanisms.proposition_10_1_game
#print axioms Krishna.InterdependentMechanisms.topSignals
#print axioms Krishna.InterdependentMechanisms.pivotalSignal_isLeast
#print axioms Krishna.InterdependentMechanisms.equation_10_3
#print axioms Krishna.InterdependentMechanisms.claim_10_price
#print axioms Krishna.InterdependentMechanisms.linear_singleCrossing
#print axioms Krishna.InterdependentMechanisms.zeroThresholdValues
#print axioms Krishna.InterdependentMechanisms.claim_10_price_printed_false
#print axioms Krishna.InterdependentMechanisms.symmetricLinear
#print axioms Krishna.InterdependentMechanisms.symmetricLinear_v
#print axioms Krishna.InterdependentMechanisms.symmetricLinear_singleCrossing
#print axioms Krishna.InterdependentMechanisms.secondHighestValue
#print axioms Krishna.InterdependentMechanisms.pairOf
#print axioms Krishna.InterdependentMechanisms.pairOf_update
#print axioms Krishna.InterdependentMechanisms.claim_10_second_highest
#print axioms Krishna.InterdependentMechanisms.claim_10_report_threshold
#print axioms Krishna.InterdependentMechanisms.doubledFirst
#print axioms Krishna.InterdependentMechanisms.claim_10_not_anonymous
#print axioms Krishna.InterdependentMechanisms.IsPivotal
#print axioms Krishna.InterdependentMechanisms.equation_10_1
#print axioms Krishna.InterdependentMechanisms.claim_10_monotone
#print axioms Krishna.InterdependentMechanisms.claim_10_weak_crossing
#print axioms Krishna.InterdependentMechanisms.tangentValues
#print axioms Krishna.InterdependentMechanisms.claim_10_necessary_printed_false
#print axioms Krishna.InterdependentMechanisms.alwaysSecond
#print axioms Krishna.InterdependentMechanisms.claim_10_vacuous_printed_false
#print axioms Krishna.InterdependentMechanisms.averagedThird
#print axioms Krishna.InterdependentMechanisms.claim_10_three_way_printed_false
#print axioms Krishna.InterdependentMechanisms.equalShare_eq_winProb
#print axioms Krishna.InterdependentMechanisms.claim_10_private_second_price
#print axioms Krishna.InterdependentMechanisms.claim_10_private_dominant
#print axioms Krishna.InterdependentMechanisms.two_buyers_core
#print axioms Krishna.InterdependentMechanisms.claim_10_two_buyers
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations.mk
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations.t
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations.v
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations.nonneg
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations.v_zero
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations.mono
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations.strict
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations.Signal
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations.SingleCrossing
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations.StrictCrossing
#print axioms Krishna.InterdependentMechanisms.DiscreteValuations.StrictCrossing.singleCrossing
#print axioms Krishna.InterdependentMechanisms.signal_induction
#print axioms Krishna.InterdependentMechanisms.signal_raise
#print axioms Krishna.InterdependentMechanisms.discrete_monotone
#print axioms Krishna.InterdependentMechanisms.discrete_least
#print axioms Krishna.InterdependentMechanisms.discreteVCG
#print axioms Krishna.InterdependentMechanisms.claim_10_discrete_strict
#print axioms Krishna.InterdependentMechanisms.priorityShare
#print axioms Krishna.InterdependentMechanisms.priorityShare_eq_one
#print axioms Krishna.InterdependentMechanisms.priorityShare_pos_iff
#print axioms Krishna.InterdependentMechanisms.efficientRule_priorityShare
#print axioms Krishna.InterdependentMechanisms.priorityVCG
#print axioms Krishna.InterdependentMechanisms.claim_10_discrete
#print axioms Krishna.InterdependentMechanisms.tiedValues
#print axioms Krishna.InterdependentMechanisms.tiedValues_v
#print axioms Krishna.InterdependentMechanisms.tiedValues_singleCrossing
#print axioms Krishna.InterdependentMechanisms.claim_10_discrete_printed_false
#print axioms Krishna.InterdependentMechanisms.OthersSignals
#print axioms Krishna.InterdependentMechanisms.glue
#print axioms Krishna.InterdependentMechanisms.glue_self
#print axioms Krishna.InterdependentMechanisms.glue_ne
#print axioms Krishna.InterdependentMechanisms.glue_eta
#print axioms Krishna.InterdependentMechanisms.glue_update
#print axioms Krishna.InterdependentMechanisms.sum_glue
#print axioms Krishna.InterdependentMechanisms.pairUp
#print axioms Krishna.InterdependentMechanisms.pairUp_zero
#print axioms Krishna.InterdependentMechanisms.pairUp_one
#print axioms Krishna.InterdependentMechanisms.sum_pairUp
#print axioms Krishna.InterdependentMechanisms.SignalLaw
#print axioms Krishna.InterdependentMechanisms.SignalLaw.mk
#print axioms Krishna.InterdependentMechanisms.SignalLaw.p
#print axioms Krishna.InterdependentMechanisms.SignalLaw.nonneg
#print axioms Krishna.InterdependentMechanisms.SignalLaw.total
#print axioms Krishna.InterdependentMechanisms.SignalLaw.marginal
#print axioms Krishna.InterdependentMechanisms.SignalLaw.beliefs
#print axioms Krishna.InterdependentMechanisms.SignalLaw.marginal_nonneg
#print axioms Krishna.InterdependentMechanisms.SignalLaw.p_le_marginal
#print axioms Krishna.InterdependentMechanisms.SignalLaw.beliefs_nonneg
#print axioms Krishna.InterdependentMechanisms.SignalLaw.marginal_mul_beliefs
#print axioms Krishna.InterdependentMechanisms.SignalLaw.sum_beliefs
#print axioms Krishna.InterdependentMechanisms.interimPayoff
#print axioms Krishna.InterdependentMechanisms.IsBayesEq
#print axioms Krishna.InterdependentMechanisms.revenue
#print axioms Krishna.InterdependentMechanisms.surplus
#print axioms Krishna.InterdependentMechanisms.interimPayoff_self
#print axioms Krishna.InterdependentMechanisms.IsExPostEq.isBayesEq
#print axioms Krishna.InterdependentMechanisms.sum_marginal_payoff
#print axioms Krishna.InterdependentMechanisms.revenue_add_payoffs
#print axioms Krishna.InterdependentMechanisms.alloc_value_le
#print axioms Krishna.InterdependentMechanisms.revenue_le_surplus
#print axioms Krishna.InterdependentMechanisms.extraction_consequences
#print axioms Krishna.InterdependentMechanisms.revenue_eq_surplus
#print axioms Krishna.InterdependentMechanisms.exists_lottery
#print axioms Krishna.InterdependentMechanisms.marginal_pos_of_rank
#print axioms Krishna.InterdependentMechanisms.card_le_of_rank
#print axioms Krishna.InterdependentMechanisms.withLottery
#print axioms Krishna.InterdependentMechanisms.withLottery_exPost
#print axioms Krishna.InterdependentMechanisms.withLottery_payoff
#print axioms Krishna.InterdependentMechanisms.cremer_mcLean
#print axioms Krishna.InterdependentMechanisms.buyerRank
#print axioms Krishna.InterdependentMechanisms.buyerRank_injective
#print axioms Krishna.InterdependentMechanisms.proposition_10_2
#print axioms Krishna.InterdependentMechanisms.proposition_10_2_strict
#print axioms Krishna.InterdependentMechanisms.proposition_10_2_optimal
#print axioms Krishna.InterdependentMechanisms.secondPriceOf
#print axioms Krishna.InterdependentMechanisms.claim_10_private_extraction
#print axioms Krishna.InterdependentMechanisms.claim_10_private_price
#print axioms Krishna.InterdependentMechanisms.unevenPrivate
#print axioms Krishna.InterdependentMechanisms.claim_10_private_price_printed_false
#print axioms Krishna.InterdependentMechanisms.information_rent
#print axioms Krishna.InterdependentMechanisms.no_extraction_of_equal_beliefs
#print axioms Krishna.InterdependentMechanisms.rank_ne_of_equal_beliefs
#print axioms Krishna.InterdependentMechanisms.SignalLaw.Independent
#print axioms Krishna.InterdependentMechanisms.independent_beliefs
#print axioms Krishna.InterdependentMechanisms.one_le_rank
#print axioms Krishna.InterdependentMechanisms.independent_rank
#print axioms Krishna.InterdependentMechanisms.independent_no_extraction
#print axioms Krishna.InterdependentMechanisms.rank_two_signals
#print axioms Krishna.InterdependentMechanisms.marginal_eq_sum
#print axioms Krishna.InterdependentMechanisms.claim_10_two_signals
#print axioms Krishna.InterdependentMechanisms.gridValues
#print axioms Krishna.InterdependentMechanisms.gridValues_strictCrossing
#print axioms Krishna.InterdependentMechanisms.gridValues_glue_self
#print axioms Krishna.InterdependentMechanisms.gridValues_glue_ne
#print axioms Krishna.InterdependentMechanisms.lumpLaw
#print axioms Krishna.InterdependentMechanisms.lumpLaw_pos
#print axioms Krishna.InterdependentMechanisms.claim_10_slightest_correlation_printed_false
#print axioms Krishna.InterdependentMechanisms.loneCount
#print axioms Krishna.InterdependentMechanisms.loneLaw
#print axioms Krishna.InterdependentMechanisms.loneLaw_independent
#print axioms Krishna.InterdependentMechanisms.full_rank_columns_false
#print axioms Krishna.InterdependentMechanisms.ConvexlyIndependent
#print axioms Krishna.InterdependentMechanisms.convexlyIndependent_of_rank
#print axioms Krishna.InterdependentMechanisms.exists_penalty
#print axioms Krishna.InterdependentMechanisms.cremer_mcLean_bayesian
#print axioms Krishna.InterdependentMechanisms.cremer_mcLean_bayesian_revenue
#print axioms Krishna.InterdependentMechanisms.TwoTypes
#print axioms Krishna.InterdependentMechanisms.tenTwenty
#print axioms Krishna.InterdependentMechanisms.twoValues
#print axioms Krishna.InterdependentMechanisms.twoValues_nonneg
#print axioms Krishna.InterdependentMechanisms.sameLaw
#print axioms Krishna.InterdependentMechanisms.profileOf
#print axioms Krishna.InterdependentMechanisms.glue_eq_profileOf
#print axioms Krishna.InterdependentMechanisms.sum_others
#print axioms Krishna.InterdependentMechanisms.sameLaw_profileOf
#print axioms Krishna.InterdependentMechanisms.sameLaw_marginal
#print axioms Krishna.InterdependentMechanisms.sameLaw_belief_sum
#print axioms Krishna.InterdependentMechanisms.sameLaw_interim
#print axioms Krishna.InterdependentMechanisms.sameLaw_rank
#print axioms Krishna.InterdependentMechanisms.proposition_10_2_instance
#print axioms Krishna.InterdependentMechanisms.iSup_twoValues
#print axioms Krishna.InterdependentMechanisms.sameLaw_surplus
#print axioms Krishna.InterdependentMechanisms.twoValues_profileOf
#print axioms Krishna.InterdependentMechanisms.update_profileOf
#print axioms Krishna.InterdependentMechanisms.twoValueVCG
#print axioms Krishna.InterdependentMechanisms.problem_10_1_mechanism
#print axioms Krishna.InterdependentMechanisms.problem_10_1_exPost
#print axioms Krishna.InterdependentMechanisms.pairUp_eq_profileOf
#print axioms Krishna.InterdependentMechanisms.sameLaw_revenue
#print axioms Krishna.InterdependentMechanisms.twoValueVCG_revenue
#print axioms Krishna.InterdependentMechanisms.problem_10_1
#print axioms Krishna.InterdependentMechanisms.twoValueVCG_payoff
#print axioms Krishna.InterdependentMechanisms.sameLaw_interim_truthful
#print axioms Krishna.InterdependentMechanisms.cremer_mcLean_payments
#print axioms Krishna.InterdependentMechanisms.problemPayments
#print axioms Krishna.InterdependentMechanisms.problem_10_3
#print axioms Krishna.InterdependentMechanisms.problem_10_3_exPost_loss
#print axioms Krishna.InterdependentMechanisms.extraction_low_type
#print axioms Krishna.InterdependentMechanisms.claim_10_large_payments
#print axioms Krishna.InterdependentMechanisms.claim_10_unbounded_payments
#print axioms Krishna.InterdependentMechanisms.problem_10_4
#print axioms Krishna.InterdependentMechanisms.problemMechanism
#print axioms Krishna.InterdependentMechanisms.problemMechanism_payoff
#print axioms Krishna.InterdependentMechanisms.problem_10_2_interim
#print axioms Krishna.InterdependentMechanisms.problem_10_2_a
#print axioms Krishna.InterdependentMechanisms.problem_10_2_b
#print axioms Krishna.InterdependentMechanisms.reportWeight
#print axioms Krishna.InterdependentMechanisms.mixedPayoff
#print axioms Krishna.InterdependentMechanisms.IsMixedEq
#print axioms Krishna.InterdependentMechanisms.mixedPayoff_eq
#print axioms Krishna.InterdependentMechanisms.problem_10_2_c
#print axioms Krishna.InterdependentMechanisms.isBayesEq_iff_isMixedEq
#print axioms Krishna.InterdependentMechanisms.problem_10_2_c_pure
#print axioms Krishna.InterdependentMechanisms.problem_10_2_c_participation
