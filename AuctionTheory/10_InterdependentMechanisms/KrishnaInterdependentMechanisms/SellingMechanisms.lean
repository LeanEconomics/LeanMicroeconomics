/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.RevelationPrinciple
import KrishnaEnglishEfficiency.Valuations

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
