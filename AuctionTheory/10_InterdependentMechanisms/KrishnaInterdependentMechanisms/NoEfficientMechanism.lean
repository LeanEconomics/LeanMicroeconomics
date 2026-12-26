/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.SellingMechanisms
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp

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
