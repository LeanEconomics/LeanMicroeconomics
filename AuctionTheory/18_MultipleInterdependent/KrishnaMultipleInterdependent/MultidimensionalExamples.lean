/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultipleInterdependent.EqualGradients

/-!
# Two examples without efficient mechanisms

Krishna, *Auction Theory*, §18.2.1, pp. 260-261. One object, two buyers, two-dimensional signals.

* `example_18_2`: buyer 1 knows both values, `v^1 = x_1^1` and `v^2 = x_2^1`, and buyer 2 is
  uninformed. No mechanism, with any message sets, has an efficient Bayesian-Nash equilibrium, let
  alone an ex post equilibrium (`example_18_2_exPost`). `example_18_2_payments` and
  `example_18_2_choice` are the steps of the book's argument.
* `example_18_sum`: the unnumbered example of p. 261 with `v^1 = x_1^1 + x_2^1` and
  `v^2 = x_1^2 + α x_2^1`. No mechanism has an efficient ex post equilibrium.
  `example_18_sum_bayesian`: with independent signals there is no efficient Bayesian-Nash
  equilibrium either, if the signal `x_1^2` of buyer 2 falls between `1 - α` and `1 - α/4` with
  positive probability, for example if it is uniform (`example_18_sum_uniform`).
* `claim_18_same_value`: signals that give a buyer the same value give the same payoffs from all
  messages, so a mechanism can extract only information about the own value.
-/

namespace Krishna.MultipleInterdependent

open MeasureTheory Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency
open Krishna.InterdependentMechanisms

/-- **pp. 261, 263** (Krishna): "Buyer 1 cares only about the sum of his own signals, so he cannot
be induced to reveal more than that"; "the information that can be extracted concerns the value of
the buyer, rather than his signal". If two profiles of signals give buyer `i` the same value, then
all messages give the same payoff at both. -/
theorem claim_18_same_value {ι : Type*} {X B : ι → Type*} (Γ : Mechanism B)
    (v : ι → (∀ j, X j) → ℝ) {i : ι} {x x' : ∀ j, X j} (h : v i x = v i x') (b : ∀ j, B j) :
    outcomePayoff Γ v i b x = outcomePayoff Γ v i b x' := by
  rw [outcomePayoff, outcomePayoff, h]

/-! ### Example 18.2 -/

/-- The signals in Example 18.2: buyer 1 has a signal in the unit square, and buyer 2, who is
uninformed, has only one possible signal. -/
def oneInformed (i : Fin 2) : Set (Fin 2 → ℝ) := if i = 0 then Set.Icc 0 1 else {0}

/-- The values in Example 18.2: `v^1 = x_1^1` and `v^2 = x_2^1`. -/
def oneInformedValue (i : Fin 2) (x : ∀ j, oneInformed j) : ℝ := (x 0 : Fin 2 → ℝ) i

/-- A signal of buyer 1 in Example 18.2. -/
def informedSignal (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    oneInformed 0 :=
  ⟨![s, t], by
    simp only [oneInformed, ↓reduceIte]
    constructor <;> intro l <;> fin_cases l
    exacts [hs.1, ht.1, hs.2, ht.2]⟩

/-- At given signals of the others, the profile is determined by the signal of buyer 1. -/
theorem oneInformed_eq {x x' : ∀ j, oneInformed j} (h : x 0 = x' 0) : x = x' := by
  funext j
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · exact h
  · have h1 : ∀ z : oneInformed 1, (z : Fin 2 → ℝ) = 0 := fun z => by
      have := z.2
      simpa [oneInformed] using this
    exact Subtype.ext ((h1 _).trans (h1 _).symm)

/-- The incentive constraints of buyer 1 in Example 18.2, given an efficient allocation: buyer 1
gets the object for sure if `x_1^1 > x_2^1` and never if `x_1^1 < x_2^1`. -/
theorem oneInformed_alloc {Q : (∀ j, oneInformed j) → Fin 2 → ℝ}
    (he : EfficientRule oneInformedValue Q) (x : ∀ j, oneInformed j) :
    ((x 0 : Fin 2 → ℝ) 1 < (x 0 : Fin 2 → ℝ) 0 → Q x 0 = 1) ∧
      ((x 0 : Fin 2 → ℝ) 0 < (x 0 : Fin 2 → ℝ) 1 → Q x 0 = 0) := by
  refine ⟨fun h => he.eq_one fun k hk => ?_, fun h => he.eq_zero (k := 1) h⟩
  obtain rfl : k = 1 := by omega
  exact h

/-- **Example 18.2, the payments** (Krishna, p. 260). Suppose that the allocation is efficient and
buyer 1 has no incentive to imitate another signal. Then there are numbers `m` and `m'` such that
buyer 1 pays `m` at all signals with `x_1^1 > x_2^1` and `m'` at all signals with
`x_1^1 < x_2^1`. -/
theorem example_18_2_payments {B : Fin 2 → Type*} {Γ : Mechanism B}
    {β : ∀ i, oneInformed i → B i}
    (h : ∀ (x : ∀ j, oneInformed j) (z : oneInformed 0),
      outcomePayoff Γ oneInformedValue 0 (Function.update (playAt β x) 0 (β 0 z)) x ≤
        outcomePayoff Γ oneInformedValue 0 (playAt β x) x)
    (he : EfficientRule oneInformedValue fun x => Γ.alloc (playAt β x)) :
    ∃ m m' : ℝ, ∀ x : ∀ j, oneInformed j,
      ((x 0 : Fin 2 → ℝ) 1 < (x 0 : Fin 2 → ℝ) 0 → Γ.pay (playAt β x) 0 = m) ∧
        ((x 0 : Fin 2 → ℝ) 0 < (x 0 : Fin 2 → ℝ) 1 → Γ.pay (playAt β x) 0 = m') := by
  -- signals with the same allocation have the same payment
  have key : ∀ x x' : ∀ j, oneInformed j, Γ.alloc (playAt β x) 0 = Γ.alloc (playAt β x') 0 →
      Γ.pay (playAt β x) 0 ≤ Γ.pay (playAt β x') 0 := by
    intro x x' heq
    have h1 := h x (x' 0)
    rw [← playAt_update_signal, oneInformed_eq (x := Function.update x 0 (x' 0)) (x' := x')
      (Function.update_self _ _ _), outcomePayoff, outcomePayoff, heq] at h1
    linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : (0 : Fin 2 → ℝ) ∈ oneInformed 1 := by simp [oneInformed]
  let p : oneInformed 0 → ∀ j, oneInformed j := fun s =>
    Fin.cons (α := fun j => oneInformed j) s
      (Fin.cons (α := fun j : Fin 1 => oneInformed j.succ) ⟨0, hz⟩ fun k => k.elim0)
  refine ⟨Γ.pay (playAt β (p (informedSignal 1 0 h1 h0))) 0,
    Γ.pay (playAt β (p (informedSignal 0 1 h0 h1))) 0, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hb := (oneInformed_alloc he (p (informedSignal 1 0 h1 h0))).1 zero_lt_one
    have hx' := (oneInformed_alloc he x).1 hx
    exact le_antisymm (key _ _ (hx'.trans hb.symm)) (key _ _ (hb.trans hx'.symm))
  · have hb := (oneInformed_alloc he (p (informedSignal 0 1 h0 h1))).2 zero_lt_one
    have hx' := (oneInformed_alloc he x).2 hx
    exact le_antisymm (key _ _ (hx'.trans hb.symm)) (key _ _ (hb.trans hx'.symm))

/-- **Example 18.2, the choice of buyer 1** (Krishna, p. 260). If the messages of the signal `y` get
the object for the payment `m`, and those of `z` do not get it for the payment `m'`, then at the
true signals `x` the first message is at least as good as the second one if and only if
`x_1^1 ≥ m - m'`. The signal `x_2^1` has no influence on this choice. -/
theorem example_18_2_choice {B : Fin 2 → Type*} (Γ : Mechanism B) (x : ∀ j, oneInformed j)
    (b c : ∀ j, B j) (hb : Γ.alloc b 0 = 1) (hc : Γ.alloc c 0 = 0) :
    outcomePayoff Γ oneInformedValue 0 c x ≤ outcomePayoff Γ oneInformedValue 0 b x ↔
      Γ.pay b 0 - Γ.pay c 0 ≤ (x 0 : Fin 2 → ℝ) 0 := by
  rw [outcomePayoff, outcomePayoff, hb, hc]
  change 0 * _ - _ ≤ 1 * (x 0 : Fin 2 → ℝ) 0 - _ ↔ _
  constructor <;> intro h <;> linarith

/-- The incentive constraints of buyer 1 contradict efficiency in Example 18.2: with the signal
`(1/2, 1/4)` buyer 1 has to win and with `(3/4, 1)` to lose, although the second one gives the
object a higher value. -/
theorem example_18_2_constraints {B : Fin 2 → Type*} {Γ : Mechanism B}
    {β : ∀ i, oneInformed i → B i}
    (h : ∀ (x : ∀ j, oneInformed j) (z : oneInformed 0),
      outcomePayoff Γ oneInformedValue 0 (Function.update (playAt β x) 0 (β 0 z)) x ≤
        outcomePayoff Γ oneInformedValue 0 (playAt β x) x) (x : ∀ j, oneInformed j) :
    ¬ EfficientRule oneInformedValue fun x => Γ.alloc (playAt β x) := by
  intro he
  set y := informedSignal (1 / 2) (1 / 4) (by norm_num) (by norm_num) with hy
  set z := informedSignal (3 / 4) 1 (by norm_num) (by norm_num) with hz
  have h1 := h (Function.update x 0 y) z
  have h2 := h (Function.update x 0 z) y
  have hay : Γ.alloc (playAt β (Function.update x 0 y)) 0 = 1 :=
    (oneInformed_alloc he _).1 (by
      rw [Function.update_self]; simp [hy, informedSignal]; norm_num)
  have haz : Γ.alloc (playAt β (Function.update x 0 z)) 0 = 0 :=
    (oneInformed_alloc he _).2 (by
      rw [Function.update_self]; simp [hz, informedSignal]; norm_num)
  have hvy : oneInformedValue 0 (Function.update x 0 y) = 1 / 2 := by
    rw [oneInformedValue, Function.update_self]; rfl
  have hvz : oneInformedValue 0 (Function.update x 0 z) = 3 / 4 := by
    rw [oneInformedValue, Function.update_self]; rfl
  rw [← playAt_update_signal, Function.update_idem] at h1 h2
  simp only [outcomePayoff, hay, haz, hvy, hvz] at h1 h2
  linarith

/-- **Example 18.2** (Krishna, p. 260). Buyer 1 has a two-dimensional signal in the unit square and
the value `x_1^1`; buyer 2 is uninformed and has the value `x_2^1`. "There does not exist an
incentive compatible mechanism that is efficient": for no mechanism, direct or not, is there a
Bayesian-Nash equilibrium with an efficient allocation, whatever the distribution of the signals and
however ties are broken. -/
theorem example_18_2 {B : Fin 2 → Type*} (Γ : Mechanism B) (β : ∀ i, oneInformed i → B i)
    (S : SignalStructure fun i => oneInformed i) :
    ¬ ((mechanismGame Γ oneInformedValue S).IsBNE β ∧
      EfficientRule oneInformedValue fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  have := S.prior_prob
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure S.prior
  refine example_18_2_constraints (fun x z => ?_) x₀ he
  -- given his own signal, buyer 1 knows the whole profile
  have key : ∀ b : B 0, (mechanismGame Γ oneInformedValue S).interim β 0 (x 0) b =
      outcomePayoff Γ oneInformedValue 0 (Function.update (playAt β x) 0 b) x := by
    intro b
    have := (S.post_spec 0).markov
    refine (integral_congr_ae (g := fun _ =>
      outcomePayoff Γ oneInformedValue 0 (Function.update (playAt β x) 0 b) x) ?_).trans ?_
    · filter_upwards [(S.post_spec 0).own (x 0)] with x' hx'
      rw [oneInformed_eq hx']
      rfl
    · rw [integral_const]
      change (S.post 0 (x 0)).real _ • _ = _
      rw [probReal_univ, one_smul]
  have h1 := h 0 (x 0) (β 0 z)
  rw [key, key, playAt_update_self] at h1
  exact h1

/-- **Example 18.2** (Krishna, p. 260) for ex post equilibria. -/
theorem example_18_2_exPost {B : Fin 2 → Type*} (Γ : Mechanism B) (β : ∀ i, oneInformed i → B i) :
    ¬ (IsExPostEq Γ oneInformedValue β ∧
      EfficientRule oneInformedValue fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  have hz : (0 : Fin 2 → ℝ) ∈ oneInformed 1 := by simp [oneInformed]
  exact example_18_2_constraints (fun x z => h x 0 (β 0 z))
    (Fin.cons (α := fun j => oneInformed j) (informedSignal 0 0 (by norm_num) (by norm_num))
      (Fin.cons (α := fun j : Fin 1 => oneInformed j.succ) ⟨0, hz⟩ fun k => k.elim0)) he

/-! ### The second example -/

/-- The values of the second example (Krishna, p. 261): `v^1 = x_1^1 + x_2^1` and
`v^2 = x_1^2 + α x_2^1`. -/
def sumValue (α : ℝ) (i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) : ℝ :=
  if i = 0 then (x 0 : Fin 2 → ℝ) 0 + (x 0 : Fin 2 → ℝ) 1
  else (x 1 : Fin 2 → ℝ) 0 + α * (x 0 : Fin 2 → ℝ) 1

/-- A signal in the unit square. -/
def squareSignal {i : Fin 2} (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    unitSquare i :=
  ⟨![s, t], by
    constructor <;> intro l <;> fin_cases l
    exacts [hs.1, ht.1, hs.2, ht.2]⟩

/-- **p. 261** (Krishna): "now each buyer's signals have a greater impact on his own value than on
the value of the other buyer". This holds for both signals of buyer 1, whose effects on `v^1` and
`v^2` are `1 > 0` and `1 > α`, and for the first signal of buyer 2, with effects `0` and `1`. The
second signal of buyer 2 has no effect on any value. -/
theorem example_18_sum_effects (α : ℝ) (x : ∀ j : Fin 2, unitSquare j) :
    OwnGradient (sumValue α 0) 0 x ![1, 1] ∧ OwnGradient (sumValue α 1) 0 x ![0, α] ∧
      OwnGradient (sumValue α 0) 1 x ![0, 0] ∧ OwnGradient (sumValue α 1) 1 x ![1, 0] := by
  refine ⟨⟨fun z => ![1, 1] ⬝ᵥ z + 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩,
    ⟨fun z => ![0, α] ⬝ᵥ z + (x 1 : Fin 2 → ℝ) 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩,
    ⟨fun z => ![0, 0] ⬝ᵥ z + ((x 0 : Fin 2 → ℝ) 0 + (x 0 : Fin 2 → ℝ) 1), fun z => ?_,
      hasSignalGradient_affine _ _ _⟩,
    ⟨fun z => ![1, 0] ⬝ᵥ z + α * (x 0 : Fin 2 → ℝ) 1, fun z => ?_,
      hasSignalGradient_affine _ _ _⟩⟩ <;>
    simp [sumValue, dotProduct, Fin.sum_univ_two, add_comm]

/-- **The second example** (Krishna, p. 261): "efficiency is impossible to achieve". For
`0 < α < 1` no mechanism has an ex post equilibrium with an efficient allocation. If buyer 2 has the
signal `x_1^2 = 1 - α/2`, then buyer 1 has to win with the signal `(1 - α/4, 0)` and to lose with
the signal `(0, 1)`, although his value is higher with the second one. -/
theorem example_18_sum {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {B : Fin 2 → Type*} (Γ : Mechanism B)
    (β : ∀ i : Fin 2, unitSquare i → B i) :
    ¬ (IsExPostEq Γ (sumValue α) β ∧
      EfficientRule (sumValue α) fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  have hs : 1 - α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht : 1 - α / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let x : ∀ j : Fin 2, unitSquare j := fun _ => squareSignal (1 - α / 2) 0 hs h0
  have hv0 : ∀ z : unitSquare (0 : Fin 2), sumValue α 0 (Function.update x 0 z) =
      (z : Fin 2 → ℝ) 0 + (z : Fin 2 → ℝ) 1 := fun z => by simp [sumValue]
  have hv1 : ∀ z : unitSquare (0 : Fin 2), sumValue α 1 (Function.update x 0 z) =
      1 - α / 2 + α * (z : Fin 2 → ℝ) 1 := fun z => by simp [sumValue, x, squareSignal]
  have hp : IsPivotal (sumValue α) 0 x (squareSignal (1 - α / 4) 0 ht h0)
      (squareSignal 0 1 h0 h1) := by
    refine ⟨fun k hk => ?_, 1, ?_⟩
    · obtain rfl : k = 1 := by omega
      rw [hv0, hv1]
      simp only [squareSignal, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · rw [hv0, hv1]
      simp only [squareSignal, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have h2 := (claim_18_pivotal h he hp).2.2
  rw [hv0, hv0] at h2
  simp only [squareSignal, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  linarith

/-- **The second example for Bayesian-Nash equilibria** (Krishna, p. 261). The signals of the two
buyers are independent, with the distributions `μ i` on the unit square, and `x_1^2` falls between
`1 - α` and `1 - α/4` with positive probability. Then no mechanism has an efficient Bayesian-Nash
equilibrium in which interim payoffs exist. -/
theorem example_18_sum_bayesian {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (μ : ∀ i : Fin 2, Measure (unitSquare i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : μ 1 {z | 1 - α < (z : Fin 2 → ℝ) 0 ∧ (z : Fin 2 → ℝ) 0 < 1 - α / 4} ≠ 0)
    {B : Fin 2 → Type*} (Γ : Mechanism B) (β : ∀ i : Fin 2, unitSquare i → B i)
    (hint : (mechanismGame Γ (sumValue α) (SignalStructure.indep μ)).InterimIntegrable β) :
    ¬ ((mechanismGame Γ (sumValue α) (SignalStructure.indep μ)).IsBNE β ∧
      EfficientRule (sumValue α) fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  have ht : 1 - α / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let y : unitSquare (0 : Fin 2) := squareSignal (1 - α / 4) 0 ht h0
  let z : unitSquare (0 : Fin 2) := squareSignal 0 1 h0 h1
  let w : unitSquare (0 : Fin 2) → ℝ := fun s => (s : Fin 2 → ℝ) 0 + (s : Fin 2 → ℝ) 1
  have hwy : w y = 1 - α / 4 := by simp [w, y, squareSignal]
  have hwz : w z = 1 := by simp [w, z, squareSignal]
  -- the payoff of the signal `t` from the message of the signal `s`, as a function of the profile
  let F : unitSquare (0 : Fin 2) → unitSquare (0 : Fin 2) → (∀ j : Fin 2, unitSquare j) → ℝ :=
    fun t s x => Γ.alloc (playAt β (Function.update x 0 s)) 0 * w t -
      Γ.pay (playAt β (Function.update x 0 s)) 0
  have hF : ∀ t s, Integrable (F t s) (Measure.pi μ) ∧
      (mechanismGame Γ (sumValue α) (SignalStructure.indep μ)).interim β 0 t (β 0 s) =
        ∫ x, F t s x ∂(Measure.pi μ) := by
    intro t s
    have hm : Measurable fun x : ∀ j : Fin 2, unitSquare j => Function.update x 0 t :=
      measurable_update_left
    have hi := hint 0 t (β 0 s)
    have hcomp : ∀ x, (mechanismGame Γ (sumValue α) (SignalStructure.indep μ)).devPayoff β 0
        (β 0 s) (Function.update x 0 t) = F t s x := by
      intro x
      change outcomePayoff Γ (sumValue α) 0
        (Function.update (playAt β (Function.update x 0 t)) 0 (β 0 s)) (Function.update x 0 t) = _
      rw [← playAt_update_signal, Function.update_idem, outcomePayoff]
      simp [F, w, sumValue]
    have hi' : Integrable ((mechanismGame Γ (sumValue α) (SignalStructure.indep μ)).devPayoff β 0
        (β 0 s)) ((Measure.pi μ).map fun x => Function.update x 0 t) := hi
    constructor
    · exact (hi'.comp_measurable hm).congr (.of_forall hcomp)
    · refine (integral_map hm.aemeasurable hi'.aestronglyMeasurable).trans ?_
      exact integral_congr_ae (.of_forall hcomp)
  have hb1 := h 0 y (β 0 z)
  have hb2 := h 0 z (β 0 y)
  rw [(hF _ _).2, (hF _ _).2] at hb1 hb2
  -- the sum of the two constraints
  let G : (∀ j : Fin 2, unitSquare j) → ℝ := fun x =>
    (F y y x - F y z x) + (F z z x - F z y x)
  have hG : ∀ x, G x = (Γ.alloc (playAt β (Function.update x 0 z)) 0 -
      Γ.alloc (playAt β (Function.update x 0 y)) 0) * (α / 4) := by
    intro x
    simp only [G, F, hwy, hwz]
    ring
  have hGi : Integrable G (Measure.pi μ) :=
    (((hF y y).1.sub (hF y z).1).add ((hF z z).1.sub (hF z y).1))
  have hGint : 0 ≤ ∫ x, G x ∂(Measure.pi μ) := by
    have h2 : ∫ x, G x ∂(Measure.pi μ) = (∫ x, F y y x ∂(Measure.pi μ) -
        ∫ x, F y z x ∂(Measure.pi μ)) + (∫ x, F z z x ∂(Measure.pi μ) -
          ∫ x, F z y x ∂(Measure.pi μ)) := by
      rw [← integral_sub (hF y y).1 (hF y z).1, ← integral_sub (hF z z).1 (hF z y).1]
      exact integral_add ((hF y y).1.sub (hF y z).1) ((hF z z).1.sub (hF z y).1)
    rw [h2]
    linarith
  -- the allocation at the two signals
  have hval : ∀ (x : ∀ j : Fin 2, unitSquare j) (s : unitSquare (0 : Fin 2)),
      sumValue α 0 (Function.update x 0 s) = w s ∧ sumValue α 1 (Function.update x 0 s) =
        (x 1 : Fin 2 → ℝ) 0 + α * (s : Fin 2 → ℝ) 1 := fun x s => by simp [sumValue, w]
  have hy1 : ∀ x : ∀ j : Fin 2, unitSquare j, (x 1 : Fin 2 → ℝ) 0 < 1 - α / 4 →
      Γ.alloc (playAt β (Function.update x 0 y)) 0 = 1 := by
    intro x hx
    refine he.eq_one (x := Function.update x 0 y) fun k hk => ?_
    obtain rfl : k = 1 := by omega
    rw [(hval x y).1, (hval x y).2, hwy]
    simpa [y, squareSignal] using hx
  have hz0 : ∀ x : ∀ j : Fin 2, unitSquare j, 1 - α < (x 1 : Fin 2 → ℝ) 0 →
      Γ.alloc (playAt β (Function.update x 0 z)) 0 = 0 := by
    intro x hx
    refine he.eq_zero (x := Function.update x 0 z) (k := 1) ?_
    rw [(hval x z).1, (hval x z).2, hwz]
    have hz1 : (z : Fin 2 → ℝ) 1 = 1 := rfl
    rw [hz1]
    linarith
  have hneg : ∀ x, G x ≤ 0 := by
    intro x
    rw [hG]
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (by positivity)
    by_cases hx : (x 1 : Fin 2 → ℝ) 0 < 1 - α / 4
    · rw [hy1 x hx]
      exact he.le_one (Function.update x 0 z) 0
    · rw [hz0 x (by linarith [not_lt.1 hx])]
      exact (he (Function.update x 0 y)).1.1 0
  have hzero : ∀ᵐ x ∂(Measure.pi μ), G x = 0 := by
    have h2 : ∫ x, -G x ∂(Measure.pi μ) = 0 := by
      rw [integral_neg]
      have := integral_nonpos (μ := Measure.pi μ) hneg
      linarith
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => neg_nonneg.2 (hneg x))
      hGi.neg).1 h2] with x hx
    exact neg_eq_zero.1 hx
  refine hμ ?_
  have hpre : (Measure.pi μ) ((fun x : ∀ j : Fin 2, unitSquare j => x 1) ⁻¹'
      {z | 1 - α < (z : Fin 2 → ℝ) 0 ∧ (z : Fin 2 → ℝ) 0 < 1 - α / 4}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hzero)
    have hx : 1 - α < (x 1 : Fin 2 → ℝ) 0 ∧ (x 1 : Fin 2 → ℝ) 0 < 1 - α / 4 := hx
    change ¬ G x = 0
    rw [hG, hy1 x hx.2, hz0 x hx.1]
    linarith
  have hmeas : MeasurableSet {z : unitSquare (1 : Fin 2) |
      1 - α < (z : Fin 2 → ℝ) 0 ∧ (z : Fin 2 → ℝ) 0 < 1 - α / 4} := by
    have hc : Measurable fun z : unitSquare (1 : Fin 2) => (z : Fin 2 → ℝ) 0 :=
      (measurable_pi_apply 0).comp measurable_subtype_coe
    exact (measurableSet_lt measurable_const hc).inter (measurableSet_lt hc measurable_const)
  rwa [(measurePreserving_eval μ 1).measure_preimage hmeas.nullMeasurableSet] at hpre

/-- The uniform distribution on the unit square. -/
noncomputable def uniformSquare (i : Fin 2) : Measure (unitSquare i) :=
  (volume : Measure (Fin 2 → ℝ)).comap Subtype.val

theorem uniformSquare_prob (i : Fin 2) : IsProbabilityMeasure (uniformSquare i) := by
  constructor
  rw [uniformSquare, comap_subtype_coe_apply measurableSet_Icc, Set.image_univ,
    Subtype.range_coe, Real.volume_Icc_pi]
  simp

/-- The condition of `example_18_sum_bayesian` holds for the uniform distribution. -/
theorem example_18_sum_uniform {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    uniformSquare 1 {z | 1 - α < (z : Fin 2 → ℝ) 0 ∧ (z : Fin 2 → ℝ) 0 < 1 - α / 4} ≠ 0 := by
  rw [uniformSquare, comap_subtype_coe_apply measurableSet_Icc]
  have hsub : Set.pi Set.univ (fun l : Fin 2 => Set.Ioo (![1 - α, 0] l) (![1 - α / 4, 1] l)) ⊆
      Subtype.val '' {z : unitSquare (1 : Fin 2) |
        1 - α < (z : Fin 2 → ℝ) 0 ∧ (z : Fin 2 → ℝ) 0 < 1 - α / 4} := by
    intro w hw
    have h0 := hw 0 trivial
    have h1 := hw 1 trivial
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo] at h0 h1
    refine ⟨⟨w, fun l => ?_, fun l => ?_⟩, h0, rfl⟩ <;> fin_cases l
    · exact (sub_pos.2 hα1).le.trans h0.1.le
    · exact h1.1.le
    · change w 0 ≤ 1
      linarith [h0.2]
    · exact h1.2.le
  intro hz
  have h2 := measure_mono_null hsub hz
  rw [Real.volume_pi_Ioo] at h2
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero,
    ENNReal.ofReal_eq_zero] at h2
  rcases h2 with h2 | h2 <;> linarith

end Krishna.MultipleInterdependent
