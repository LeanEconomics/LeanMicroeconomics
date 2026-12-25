import CEFoundations.Relations
import ChoiceUnderUncertainty.AnscombeAumann
import StrzaleckiBayesianChoice.Experiments
import StrzaleckiStochasticRisk.ExpectedUtilityTheory
import StrzaleckiStochasticRisk.TieBreakers
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.Convex.Approximation
import Mathlib.MeasureTheory.Integral.Layercake
import StrzaleckiBayesianChoice.Blackwell
import StrzaleckiBayesianChoice.PerceptionThurstone
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Anscombe-Aumann acts and the deterministic theorem

Strzalecki, *Stochastic Choice Theory*, Section 5.3 up to Theorem 5.14 (pp. 74-75).

* `Act S Z` is the set of acts `f : S → Δˢ(Z)`, `constAct p` the constant act of the lottery `p`,
  `mixAct a f g` the act `a f + (1 - a) g`, and `aaValue v q f = E_q v(f)`.
* `claim_5_3_no_identification`: with a state-dependent utility the belief is not identified.
* `theorem_5_14`: the theorem of Anscombe and Aumann, with mixture continuity or with Archimedean
  continuity, and its uniqueness part. The state-dependent representation and uniqueness are taken
  from the formalisation of Kreps, *Microeconomic Foundations I* (Propositions 5.12 and 5.13). His
  Proposition 5.13 has probabilities that are all positive; Axiom 5.12 allows null states.

The set `S` of states is finite and nonempty; with no states there is no prior.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice

variable {S Z : Type*}

/-! ### Acts -/

/-- **Acts** in the sense of Anscombe and Aumann (Strzalecki, p. 74): in every state the agent gets
a simple lottery over prizes. -/
abbrev Act (S Z : Type*) := S → Lottery Z

/-- The constant act that pays off the lottery `p` in every state (p. 75). -/
abbrev constAct (S : Type*) {Z : Type*} (p : Lottery Z) : Act S Z := fun _ => p

/-- The **mixture** `a f + (1 - a) g` of two acts, state by state (p. 75). -/
noncomputable def mixAct (a : unitInterval) (f g : Act S Z) : Act S Z := fun s => mix a (f s) (g s)

theorem mixAct_eq_mix (a : unitInterval) (f g : Act S Z) :
    Kreps.ChoiceUnderUncertainty.Mix a f g = mixAct a f g :=
  funext fun s => Kreps.ChoiceUnderUncertainty.mix_act_apply a f g s

theorem mixAct_one (f g : Act S Z) : mixAct 1 f g = f := funext fun s => mix_one (f s) (g s)

theorem mixAct_zero (f g : Act S Z) : mixAct 0 f g = g := funext fun s => mix_zero (f s) (g s)

theorem mixAct_const (a : unitInterval) (p q : Lottery Z) :
    mixAct a (constAct S p) (constAct S q) = constAct S (mix a p q) := rfl

theorem mixAct_left_injective {a : unitInterval} (h0 : 0 < (a : ℝ)) {f f' g : Act S Z}
    (h : mixAct a f g = mixAct a f' g) : f = f' :=
  funext fun s => mix_left_injective h0 (congrFun h s)

theorem constAct_injective [Nonempty S] : Function.Injective (constAct S (Z := Z)) :=
  fun _ _ h => congrFun h (Classical.arbitrary S)

variable [Fintype S]

/-- The **subjective expected utility** `E_q v(f) = ∑ s, v(f(s)) q(s)` of the act `f` at the belief
`q`, where `v` is a Bernoulli utility and `v(p)` its expected value for the lottery `p` (p. 74). -/
noncomputable def aaValue (v : Z → ℝ) (q : S → ℝ) (f : Act S Z) : ℝ := ∑ s, q s * EU v (f s)

theorem aaValue_eq_subjective (v : Z → ℝ) (q : S → ℝ) (f : Act S Z) :
    aaValue v q f = Kreps.ChoiceUnderUncertainty.SubjectiveHorseValue q v f := rfl

/-- **Subjective expected utility is linear in mixtures of acts** (Strzalecki, p. 75). -/
theorem claim_5_3_linear (v : Z → ℝ) (q : S → ℝ) (a : unitInterval) (f g : Act S Z) :
    aaValue v q (mixAct a f g) = a * aaValue v q f + (1 - a) * aaValue v q g := by
  simp only [aaValue, mixAct, EU_mix, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem aaValue_const (v : Z → ℝ) {q : S → ℝ} (hq : ∑ s, q s = 1) (p : Lottery Z) :
    aaValue v q (constAct S p) = EU v p := by
  change ∑ s, q s * EU v p = _
  rw [← Finset.sum_mul, hq, one_mul]

theorem aaValue_affine (v : Z → ℝ) {q : S → ℝ} (hq : ∑ s, q s = 1) (c d : ℝ) (f : Act S Z) :
    aaValue (fun z => c * v z + d) q f = c * aaValue v q f + d := by
  simp only [aaValue, EU_affine, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hq, one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

theorem aaValue_mono (v : Z → ℝ) {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) {f g : Act S Z}
    (h : ∀ s, EU v (g s) ≤ EU v (f s)) : aaValue v q g ≤ aaValue v q f :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hq s)

/-- **State-dependent utility does not identify the belief** (Strzalecki, p. 74): if the preference
is represented by the belief `p` and the state-dependent utility `v`, then for every belief `q` with
full support it is also represented by `q` and `v̂(x, s) = v(x, s) p(s) / q(s)`; the expected
utilities are even equal. -/
theorem claim_5_3_no_identification {X : Type*} (v : X → S → ℝ) (p : S → ℝ) {q : S → ℝ}
    (hq : ∀ s, 0 < q s) (x : X) :
    expectedUtility (fun x s => v x s * p s / q s) q x = expectedUtility v p x :=
  Finset.sum_congr rfl fun s _ => by
    have := (hq s).ne'
    field_simp

/-- **Footnote 9** (Strzalecki, p. 75): without acts, an agent whose utility does not depend on the
state has the same expected utility at every belief, so the choices are deterministic. -/
theorem footnote_9 {X : Type*} (v : X → ℝ) {q : S → ℝ} (hq : q ∈ beliefSet S) (x : X) :
    expectedUtility (fun x _ => v x) q x = v x := by
  rw [expectedUtility, ← Finset.sum_mul, hq.2, one_mul]

/-! ### The axioms -/

omit [Fintype S] in
/-- **Axiom 5.11, Independence** (Strzalecki, p. 75): for all `a ∈ (0, 1)` and all acts, `f ≽ g` iff
`a f + (1 - a) h ≽ a g + (1 - a) h`. -/
def ActIndependence (R : Act S Z → Act S Z → Prop) : Prop :=
  ∀ a : unitInterval, 0 < (a : ℝ) → (a : ℝ) < 1 → ∀ f g h,
    R f g ↔ R (mixAct a f h) (mixAct a g h)

/-- **Axiom 5.12, Monotonicity** (Strzalecki, p. 75): if in every state `s` the constant act `f(s)`
is at least as good as the constant act `g(s)`, then `f ≽ g`. -/
def ActMonotonicity (R : Act S Z → Act S Z → Prop) : Prop :=
  ∀ f g, (∀ s, R (constAct S (f s)) (constAct S (g s))) → R f g

/-- **Axiom 5.13, Mixture Continuity** (Strzalecki, p. 75): the sets of all `a ∈ [0, 1]` with
`a f + (1 - a) g ≽ h` and with `a f + (1 - a) g ≼ h` are closed. -/
def ActMixtureContinuousPref (R : Act S Z → Act S Z → Prop) : Prop :=
  ∀ f g h, IsClosed {a : unitInterval | R (mixAct a f g) h} ∧
    IsClosed {a : unitInterval | R h (mixAct a f g)}

/-- **Archimedean continuity** for acts, the alternative to Axiom 5.13 that is mentioned on p. 75;
compare Axiom 4.3. -/
def ActArchimedean (R : Act S Z → Act S Z → Prop) : Prop :=
  ∀ f g h, CE.Foundations.StrictPart R f g → CE.Foundations.StrictPart R g h →
    ∃ a b : unitInterval, (0 < (a : ℝ) ∧ (a : ℝ) < 1) ∧ (0 < (b : ℝ) ∧ (b : ℝ) < 1) ∧
      CE.Foundations.StrictPart R (mixAct a f h) g ∧ CE.Foundations.StrictPart R g (mixAct b f h)

/-- `(p, v)` is an **Anscombe-Aumann representation** of the preference `R` (Strzalecki, p. 74):
`p` is a belief and `f ≽ g` iff `E_p v(f) ≥ E_p v(g)`. -/
structure AAPrefRep (p : S → ℝ) (v : Z → ℝ) (R : Act S Z → Act S Z → Prop) : Prop where
  belief : p ∈ beliefSet S
  represents : ∀ f g, R f g ↔ aaValue v p g ≤ aaValue v p f

variable {R : Act S Z → Act S Z → Prop} {p : S → ℝ} {v : Z → ℝ}

theorem AAPrefRep.isPreference (h : AAPrefRep p v R) : CE.Foundations.IsPreference R :=
  ⟨fun f g => by rw [h.represents, h.represents]; exact le_total _ _, fun f g k h1 h2 => by
    rw [h.represents] at h1 h2 ⊢
    exact h2.trans h1⟩

theorem AAPrefRep.independence (h : AAPrefRep p v R) : ActIndependence R := by
  intro a h0 _ f g k
  rw [h.represents, h.represents, claim_5_3_linear, claim_5_3_linear, add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ h0).symm

theorem AAPrefRep.monotonicity (h : AAPrefRep p v R) : ActMonotonicity R := by
  intro f g hs
  refine (h.represents f g).2 (aaValue_mono v h.belief.1 fun s => ?_)
  have := (h.represents _ _).1 (hs s)
  rwa [aaValue_const v h.belief.2, aaValue_const v h.belief.2] at this

theorem AAPrefRep.mixtureContinuous (h : AAPrefRep p v R) : ActMixtureContinuousPref R := by
  intro f g k
  have hc : Continuous fun a : unitInterval => aaValue v p (mixAct a f g) := by
    simp only [claim_5_3_linear]
    fun_prop
  simp only [h.represents _ _]
  exact ⟨isClosed_le continuous_const hc, isClosed_le hc continuous_const⟩

omit [Fintype S] in
/-- For a preference, mixture continuity implies Archimedean continuity. -/
theorem ActMixtureContinuousPref.archimedean (hR : CE.Foundations.IsPreference R)
    (h : ActMixtureContinuousPref R) : ActArchimedean R := by
  intro f g k hfg hgk
  have e1 : {a : unitInterval | CE.Foundations.StrictPart R (mixAct a f k) g} =
      {a : unitInterval | R g (mixAct a f k)}ᶜ := by
    ext a
    exact hR.complete.strictPart_iff
  have e2 : {a : unitInterval | CE.Foundations.StrictPart R g (mixAct a f k)} =
      {a : unitInterval | R (mixAct a f k) g}ᶜ := by
    ext a
    exact hR.complete.strictPart_iff
  obtain ⟨a, ha, ha'⟩ := exists_interior_near_one
    (s := {a : unitInterval | CE.Foundations.StrictPart R (mixAct a f k) g})
    (e1 ▸ (h f k g).2.isOpen_compl) (by
      change CE.Foundations.StrictPart R (mixAct 1 f k) g
      rwa [mixAct_one])
  obtain ⟨b, hb, hb'⟩ := exists_interior_near_zero
    (s := {a : unitInterval | CE.Foundations.StrictPart R g (mixAct a f k)})
    (e2 ▸ (h f k g).1.isOpen_compl) (by
      change CE.Foundations.StrictPart R g (mixAct 0 f k)
      rwa [mixAct_zero])
  exact ⟨a, b, ha', hb', ha, hb⟩

/-! ### Theorem 5.14 -/

omit [Fintype S] in
/-- If one expected utility is weakly increasing in another, it is a nonnegative affine
transformation of it. -/
theorem exists_affine_of_monotone {u w : Z → ℝ}
    (h : ∀ p q : Lottery Z, EU u q ≤ EU u p → EU w q ≤ EU w p) :
    ∃ a ≥ 0, ∃ b : ℝ, ∀ z, w z = a * u z + b := by
  have he : ∀ p q : Lottery Z, EU u p = EU u q → EU w p = EU w q := fun p q e =>
    le_antisymm (h _ _ e.le) (h _ _ e.ge)
  by_cases hc : ∃ x y, u x < u y
  · obtain ⟨x, y, hxy⟩ := hc
    have hd : 0 < u y - u x := sub_pos.2 hxy
    have hw : w x ≤ w y := by
      have := h (pointMass y) (pointMass x) (by rw [EU_pointMass, EU_pointMass]; exact hxy.le)
      rwa [EU_pointMass, EU_pointMass] at this
    -- on a segment whose ends are ordered, the middle is a mixture
    have key : ∀ l m r : Z, u l < u r → u l ≤ u m → u m ≤ u r →
        (u r - u l) * (w m - w l) = (u m - u l) * (w r - w l) := by
      intro l m r hlr h1 h2
      have hp : 0 < u r - u l := sub_pos.2 hlr
      let a : unitInterval := ⟨(u m - u l) / (u r - u l), div_nonneg (by linarith) hp.le,
        (div_le_one hp).2 (by linarith)⟩
      have ha : (a : ℝ) * (u r - u l) = u m - u l := div_mul_cancel₀ _ hp.ne'
      have h3 := he (pointMass m) (mix a (pointMass r) (pointMass l)) (by
        rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass]
        linarith)
      rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass] at h3
      rw [h3, ← ha]
      ring
    refine ⟨(w y - w x) / (u y - u x), div_nonneg (sub_nonneg.2 hw) hd.le,
      w x - (w y - w x) / (u y - u x) * u x, fun z => ?_⟩
    have h4 : (u y - u x) * (w z - w x) = (u z - u x) * (w y - w x) := by
      rcases le_total (u x) (u z) with h1 | h1
      · rcases le_total (u z) (u y) with h2 | h2
        · exact key x z y hxy h1 h2
        · have := key x y z (hxy.trans_le h2) hxy.le h2
          linarith
      · have := key z x y (h1.trans_lt hxy) h1 hxy.le
        linarith
    field_simp
    linarith
  · have hu : ∀ x y, u x = u y := fun x y =>
      le_antisymm (not_lt.1 fun h1 => hc ⟨y, x, h1⟩) (not_lt.1 fun h1 => hc ⟨x, y, h1⟩)
    rcases isEmpty_or_nonempty Z with hZ | ⟨⟨x⟩⟩
    · exact ⟨0, le_rfl, 0, fun z => (hZ.false z).elim⟩
    · refine ⟨0, le_rfl, w x, fun z => ?_⟩
      have := he (pointMass z) (pointMass x) (by rw [EU_pointMass, EU_pointMass, hu z x])
      rw [EU_pointMass, EU_pointMass] at this
      rw [this, zero_mul, zero_add]

/-- **Theorem 5.14, sufficiency with Archimedean continuity** (Strzalecki, p. 75). -/
theorem exists_aaPrefRep [Nonempty S] (hR : CE.Foundations.IsPreference R)
    (hi : ActIndependence R) (hm : ActMonotonicity R) (hc : ActArchimedean R) :
    ∃ p v, AAPrefRep p v R := by
  classical
  have hr : Kreps.ChoiceUnderUncertainty.Rational R := ⟨hR.complete, hR.trans⟩
  have h1 := (Kreps.ChoiceUnderUncertainty.proposition_5_11 hr).2
    ⟨fun f g h a h0 h1 k => by
      rw [mixAct_eq_mix, mixAct_eq_mix]
      exact ⟨(hi a h0 h1 f g k).1 h.1, fun h2 => h.2 ((hi a h0 h1 g f k).2 h2)⟩,
      fun f g k h1 h2 => by
        simp only [mixAct_eq_mix]
        exact hc f g k h1 h2⟩
  obtain ⟨U, hU⟩ := Kreps.ChoiceUnderUncertainty.proposition_5_12.1 ⟨hr, h1.1, h1.2⟩
  have hU' : ∀ f g, R f g ↔ ∑ s, EU (U s) (g s) ≤ ∑ s, EU (U s) (f s) := hU
  -- the utility of constant acts
  let W : Z → ℝ := fun z => ∑ s, U s z
  have hW : ∀ q : Lottery Z, EU W q = ∑ s, EU (U s) q := by
    intro q
    simp only [EU_eq_support, W, Finset.mul_sum]
    exact Finset.sum_comm
  -- by Monotonicity the utility in every state is increasing in the one of constant acts
  have hs : ∀ s, ∃ a ≥ 0, ∃ b : ℝ, ∀ z, U s z = a * W z + b := by
    intro s
    refine exists_affine_of_monotone fun q r hqr => ?_
    have h2 := (hU' _ _).1 (hm (Function.update (constAct S r) s q) (constAct S r) fun t => by
      by_cases hts : t = s
      · subst hts
        rw [Function.update_self, hU', ← hW, ← hW]
        exact hqr
      · rw [Function.update_of_ne hts]
        exact (hR.complete _ _).elim id id)
    have h3 : ∑ t ∈ Finset.univ.erase s, EU (U t) (Function.update (constAct S r) s q t) =
        ∑ t ∈ Finset.univ.erase s, EU (U t) r := Finset.sum_congr rfl fun t ht => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase _ (fun t => EU (U t) (Function.update (constAct S r) s q t))
        (Finset.mem_univ s), h3, Function.update_self] at h2
    exact le_of_add_le_add_right h2
  choose a ha b hab using hs
  have hEU : ∀ s (q : Lottery Z), EU (U s) q = a s * EU W q + b s := fun s q => by
    rw [← EU_affine]
    exact EU_congr fun z _ => hab s z
  by_cases hA : ∑ s, a s = 0
  · -- every state is null: total indifference
    have h0 : ∀ s, a s = 0 := fun s =>
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ => ha s).1 hA s (Finset.mem_univ s)
    refine ⟨_, fun _ => 0, (uniform_mem S).1, fun f g => ?_⟩
    rw [hU']
    simp only [hEU, h0, zero_mul, zero_add, le_refl, aaValue, EU_const, mul_zero]
  · have hA0 : 0 < ∑ s, a s := lt_of_le_of_ne (Finset.sum_nonneg fun s _ => ha s) (Ne.symm hA)
    refine ⟨fun s => a s / ∑ t, a t, W, ⟨fun s => div_nonneg (ha s) hA0.le, ?_⟩, fun f g => ?_⟩
    · rw [← Finset.sum_div, div_self hA]
    · have h3 : ∀ f : Act S Z, ∑ s, EU (U s) (f s) =
          (∑ s, a s) * aaValue W (fun s => a s / ∑ t, a t) f + ∑ s, b s := by
        intro f
        rw [aaValue, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hEU]
        field_simp
      rw [hU', h3, h3, add_le_add_iff_right]
      exact mul_le_mul_iff_right₀ hA0

/-- **Theorem 5.14, Anscombe and Aumann** (Strzalecki, p. 75): for a finite nonempty set `S` of
states and an arbitrary set of prizes, a preference over acts satisfies Independence, Monotonicity
and Mixture Continuity iff it has an Anscombe-Aumann representation. -/
theorem theorem_5_14 [Nonempty S] (hR : CE.Foundations.IsPreference R) :
    (ActIndependence R ∧ ActMonotonicity R ∧ ActMixtureContinuousPref R) ↔
      ∃ p v, AAPrefRep p v R :=
  ⟨fun h => exists_aaPrefRep hR h.1 h.2.1 (h.2.2.archimedean hR),
    fun ⟨_, _, h⟩ => ⟨h.independence, h.monotonicity, h.mixtureContinuous⟩⟩

/-- **Theorem 5.14 with Archimedean continuity** in place of Axiom 5.13 (Strzalecki, p. 75). -/
theorem theorem_5_14_archimedean [Nonempty S] (hR : CE.Foundations.IsPreference R) :
    (ActIndependence R ∧ ActMonotonicity R ∧ ActArchimedean R) ↔ ∃ p v, AAPrefRep p v R :=
  ⟨fun h => exists_aaPrefRep hR h.1 h.2.1 h.2.2,
    fun ⟨_, _, h⟩ => ⟨h.independence, h.monotonicity,
      h.mixtureContinuous.archimedean h.isPreference⟩⟩

/-- **Theorem 5.14, uniqueness** (Strzalecki, p. 75): if the preference is nontrivial, that is,
some act is strictly better than another one, then the probability is unique and the utility is
cardinally unique. -/
theorem theorem_5_14_unique {p' : S → ℝ} {v' : Z → ℝ} (h : AAPrefRep p v R)
    (h' : AAPrefRep p' v' R) (hn : ∃ f g, ¬ R f g) :
    p' = p ∧ ∃ a > 0, ∃ b : ℝ, ∀ z, v' z = a * v z + b := by
  have hv : ∃ x y, v x ≠ v y := by
    by_contra hc
    push Not at hc
    obtain ⟨f, g, hfg⟩ := hn
    refine hfg ((h.represents f g).2 (le_of_eq ?_))
    rcases isEmpty_or_nonempty Z with hZ | ⟨⟨x⟩⟩
    · simp [aaValue, EU_eq_support, Subsingleton.elim (_ : Z → ℝ) 0]
    · have e : v = fun _ => v x := funext fun z => hc z x
      simp only [aaValue]
      rw [e]
      simp only [EU_const]
  obtain ⟨x, y, hxy⟩ := hv
  exact ⟨Kreps.ChoiceUnderUncertainty.subjective_probabilities_unique p p' h.belief.2 h'.belief.2
      v v' h.represents h'.represents hxy,
    Kreps.ChoiceUnderUncertainty.subjective_prize_utility_unique p p' h.belief.2 h'.belief.2
      v v' h.represents h'.represents⟩

/-- **An instance**: every belief and every Bernoulli utility define a preference that satisfies the
axioms; it is nontrivial iff the utility is not constant. -/
theorem theorem_5_14_instance (hp : p ∈ beliefSet S) (v : Z → ℝ) :
    AAPrefRep p v (fun f g => aaValue v p g ≤ aaValue v p f) ∧
      ∀ x y, v x < v y → ¬ aaValue v p (constAct S (pointMass y)) ≤
        aaValue v p (constAct S (pointMass x)) := by
  refine ⟨⟨hp, fun _ _ => Iff.rfl⟩, fun x y hxy => ?_⟩
  rw [aaValue_const v hp.2, aaValue_const v hp.2, EU_pointMass, EU_pointMass]
  exact not_le.2 hxy

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Stochastic choice over acts: the axioms

Strzalecki, *Stochastic Choice Theory*, Section 5.3.2 (pp. 75-76): Regularity and the axioms of Gul
and Pesendorfer (4.14, 4.15, 4.16, 4.18) for stochastic choice functions on menus of acts, written
with mixtures of acts, and Axioms 5.16 and 5.17.

* `ActContinuity` is Axiom 4.16: continuity from menus with the Hausdorff metric to probability
  measures with the weak topology, written out with expected values of continuous functions of the
  act; `ActMixtureContinuity` is the weaker Axiom 4.18 in the same form. They need a finite set of
  prizes, as in Chapter 4.
* `LuAxioms` collects the axioms with mixture continuity, `LuAxiomsPrinted` the ones that are listed
  in Theorem 5.18, with Axiom 4.16.
* `AARep v μ ρ`: `ρ` has the Anscombe-Aumann representation `(v, μ)` **modulo ties**. This is a
  convention of this library, not the one of Lu (2016): the probability that `f` is chosen lies
  between the probability that it is the unique best act and the probability that it is a best act.
* `AARepPrinted v μ ρ` is Definition 5.15 as printed.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z : Type*}

/-! ### Menus of acts -/

open Classical in
/-- The mixture `a A + (1 - a) B` of two menus of acts. -/
noncomputable def mixActMenus (a : unitInterval) (A B : Finset (Act S Z)) : Finset (Act S Z) :=
  (A ×ˢ B).image fun x => mixAct a x.1 x.2

theorem mem_mixActMenus {a : unitInterval} {A B : Finset (Act S Z)} {h : Act S Z} :
    h ∈ mixActMenus a A B ↔ ∃ f ∈ A, ∃ g ∈ B, mixAct a f g = h := by
  classical
  simp only [mixActMenus, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨hp, hq⟩, h⟩
    exact ⟨p, hp, q, hq, h⟩
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨p, q, ⟨hp, hq⟩, h⟩

theorem mixAct_mem (a : unitInterval) {A B : Finset (Act S Z)} {f g : Act S Z} (hf : f ∈ A)
    (hg : g ∈ B) : mixAct a f g ∈ mixActMenus a A B := mem_mixActMenus.2 ⟨f, hf, g, hg, rfl⟩

theorem mixActMenus_nonempty (a : unitInterval) {A B : Finset (Act S Z)} (hA : A.Nonempty)
    (hB : B.Nonempty) : (mixActMenus a A B).Nonempty := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  exact ⟨_, mixAct_mem a hf hg⟩

open Classical in
/-- The menu `A(s) = {f(s) : f ∈ A}` of constant acts (Strzalecki, p. 76). -/
noncomputable def constMenu (A : Finset (Act S Z)) (s : S) : Finset (Act S Z) :=
  A.image fun f => constAct S (f s)

theorem mem_constMenu {A : Finset (Act S Z)} {s : S} {h : Act S Z} :
    h ∈ constMenu A s ↔ ∃ f ∈ A, constAct S (f s) = h := by
  classical
  rw [constMenu, Finset.mem_image]

theorem constMenu_mem {A : Finset (Act S Z)} {f : Act S Z} (hf : f ∈ A) (s : S) :
    constAct S (f s) ∈ constMenu A s := mem_constMenu.2 ⟨f, hf, rfl⟩

/-! ### The axioms of Gul and Pesendorfer for acts -/

/-- The probabilities of an act as a vector. -/
def actVec (f : Act S Z) : S → Z →₀ ℝ := fun s => (f s).weights

theorem actVec_injective : Function.Injective (actVec (S := S) (Z := Z)) := fun _ _ h =>
  funext fun s => lottery_ext fun z => DFunLike.congr_fun (congrFun h s) z

theorem actVec_mix (a : unitInterval) (f g : Act S Z) :
    actVec (mixAct a f g) = (a : ℝ) • actVec f + (1 - (a : ℝ)) • actVec g := by
  funext s
  ext z
  simp [actVec, mixAct, mix_weights]

/-- **Axiom 4.14, Linearity**, for acts (Strzalecki, pp. 53, 76). -/
def ActLinearity (ρ : SCF (Act S Z)) : Prop :=
  ∀ a : unitInterval, 0 < (a : ℝ) → (a : ℝ) < 1 → ∀ A : Finset (Act S Z), ∀ f ∈ A,
    ∀ h : Act S Z, ρ.P A f = ρ.P (mixActMenus a A {h}) (mixAct a f h)

/-- `f` is an **extreme point** of the menu `A` of acts: it is in `A` and not a convex combination
of the other acts in `A`. -/
def IsExtremeAct (A : Finset (Act S Z)) (f : Act S Z) : Prop :=
  f ∈ A ∧ actVec f ∉ convexHull ℝ (actVec '' {g : Act S Z | g ∈ A ∧ g ≠ f})

open Classical in
/-- **Axiom 4.15, Extremeness**, for acts (Strzalecki, pp. 53, 76): `ρ(ext A, A) = 1`. -/
def ActExtremeness (ρ : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), A.Nonempty → ∑ f ∈ A with IsExtremeAct A f, ρ.P A f = 1

/-- Extremeness means that acts that are not extreme points are never chosen. -/
theorem actExtremeness_iff (ρ : SCF (Act S Z)) :
    ActExtremeness ρ ↔ ∀ A : Finset (Act S Z), ∀ f ∈ A, ¬ IsExtremeAct A f → ρ.P A f = 0 := by
  classical
  constructor
  · intro h A p hp hne
    have h1 := h A ⟨p, hp⟩
    have h2 := Finset.sum_filter_add_sum_filter_not A (IsExtremeAct A) (ρ.P A)
    rw [ρ.sum_eq_one A ⟨p, hp⟩] at h2
    have h3 : ∑ p ∈ A with ¬ IsExtremeAct A p, ρ.P A p = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => ρ.nonneg A q).1 h3 p
      (Finset.mem_filter.2 ⟨hp, hne⟩)
  · intro h A hA
    rw [Finset.sum_filter_of_ne, ρ.sum_eq_one A hA]
    intro p hp hne
    by_contra h'
    exact hne (h A p hp h')

/-- The act as an element of a product of simplexes, with its usual metric. -/
noncomputable def actPoint [Fintype Z] (f : Act S Z) : S → ProbVector Z := fun s =>
  lotteryEquiv (f s)

theorem actPoint_injective [Fintype Z] : Function.Injective (actPoint (S := S) (Z := Z)) :=
  fun _ _ h => funext fun s => lotteryEquiv.injective (congrFun h s)

theorem actPoint_surjective [Fintype Z] : Function.Surjective (actPoint (S := S) (Z := Z)) :=
  fun x => ⟨fun s => lotteryEquiv.symm (x s), funext fun s => lotteryEquiv.apply_symm_apply (x s)⟩

theorem continuous_actPoint_mix [Fintype Z] (f g : Act S Z) :
    Continuous fun a : unitInterval => actPoint (mixAct a f g) := by
  refine continuous_pi fun s => ?_
  simp only [actPoint, mixAct, lotteryEquiv_mix]
  exact CE.StochasticChoice.continuous_mix _ _

/-- The expected value of the function `φ` of the chosen act, the integral with respect to
`ρ(·, A)`. -/
noncomputable def actExpect [Fintype Z] (ρ : SCF (Act S Z)) (A : Finset (Act S Z))
    (φ : (S → ProbVector Z) → ℝ) : ℝ := ∑ f ∈ A, ρ.P A f * φ (actPoint f)

/-- **Axiom 4.18, Mixture Continuity**, for acts (Strzalecki, pp. 56, 76): for all menus `A` and `B`
the function `a ↦ ρ(·, a A + (1 - a) B)` is continuous for the weak topology. -/
def ActMixtureContinuity [Fintype Z] (ρ : SCF (Act S Z)) : Prop :=
  ∀ A B : Finset (Act S Z), A.Nonempty → B.Nonempty → ∀ φ : (S → ProbVector Z) → ℝ,
    Continuous φ → Continuous fun a : unitInterval => actExpect ρ (mixActMenus a A B) φ

/-- **Axiom 4.16, Continuity**, for acts (Strzalecki, pp. 53, 76): `A ↦ ρ(·, A)` is continuous from
menus with the Hausdorff metric to probability measures with the weak topology. -/
def ActContinuity [Fintype S] [Fintype Z] (ρ : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), A.Nonempty → ∀ φ : (S → ProbVector Z) → ℝ, Continuous φ →
    ∀ ε > 0, ∃ δ > 0, ∀ B : Finset (Act S Z), B.Nonempty →
      (∀ f ∈ A, ∃ g ∈ B, dist (actPoint f) (actPoint g) < δ) →
      (∀ g ∈ B, ∃ f ∈ A, dist (actPoint f) (actPoint g) < δ) →
        |actExpect ρ B φ - actExpect ρ A φ| < ε

/-- Continuity implies Mixture Continuity (p. 56). -/
theorem ActContinuity.mixture [Fintype S] [Fintype Z] {ρ : SCF (Act S Z)} (h : ActContinuity ρ) :
    ActMixtureContinuity ρ := by
  intro A B hA hB φ hφ
  refine continuous_iff_continuousAt.2 fun t => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := h (mixActMenus t A B) (mixActMenus_nonempty t hA hB) φ hφ ε hε
  have h1 : ∀ᶠ a : unitInterval in nhds t, ∀ f ∈ A, ∀ g ∈ B,
      dist (actPoint (mixAct t f g)) (actPoint (mixAct a f g)) < δ := by
    refine (Filter.eventually_all_finset A).2 fun f _ => (Filter.eventually_all_finset B).2
      fun g _ => ?_
    have h2 := Metric.tendsto_nhds.1 ((continuous_actPoint_mix f g).tendsto t) δ hδ
    filter_upwards [h2] with a ha
    rwa [dist_comm]
  filter_upwards [h1] with a ha
  rw [Real.dist_eq]
  refine hd _ (mixActMenus_nonempty a hA hB) (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨f, hf, g, hg, rfl⟩ := mem_mixActMenus.1 hx
    exact ⟨_, mixAct_mem a hf hg, ha f hf g hg⟩
  · obtain ⟨f, hf, g, hg, rfl⟩ := mem_mixActMenus.1 hx
    exact ⟨_, mixAct_mem t hf hg, ha f hf g hg⟩

/-! ### Axioms 5.16 and 5.17 -/

/-- **Axiom 5.16** (Strzalecki, p. 76): if `ρ(f(s), A(s)) = 1` for all states `s`, then
`ρ(f, A) = 1`. -/
def StateDominance (ρ : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), ∀ f ∈ A, (∀ s, ρ.P (constMenu A s) (constAct S (f s)) = 1) → ρ.P A f = 1

/-- **Axiom 5.17** (Strzalecki, p. 76): if `A` is a menu of constant acts, then `ρ(f, A) = 1` for
some `f ∈ A`. -/
def DeterministicTastes (ρ : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), A.Nonempty → (∀ f ∈ A, ∃ p, f = constAct S p) → ∃ f ∈ A, ρ.P A f = 1

/-- The axioms of Theorem 5.18, with Mixture Continuity (Axiom 4.18) as the continuity axiom. -/
structure LuAxioms [Fintype Z] (ρ : SCF (Act S Z)) : Prop where
  regularity : Regularity ρ
  linearity : ActLinearity ρ
  extremeness : ActExtremeness ρ
  mixtureContinuity : ActMixtureContinuity ρ
  dominance : StateDominance ρ
  tastes : DeterministicTastes ρ

/-- The axioms of Theorem 5.18 as printed, with Continuity (Axiom 4.16). -/
structure LuAxiomsPrinted [Fintype S] [Fintype Z] (ρ : SCF (Act S Z)) : Prop where
  regularity : Regularity ρ
  linearity : ActLinearity ρ
  extremeness : ActExtremeness ρ
  continuity : ActContinuity ρ
  dominance : StateDominance ρ
  tastes : DeterministicTastes ρ

theorem LuAxiomsPrinted.luAxioms [Fintype S] [Fintype Z] {ρ : SCF (Act S Z)}
    (h : LuAxiomsPrinted ρ) : LuAxioms ρ :=
  ⟨h.regularity, h.linearity, h.extremeness, h.continuity.mixture, h.dominance, h.tastes⟩

/-! ### Representations -/

variable [Fintype S]

/-- The set of beliefs at which `f` is a best act in `A`. -/
def bestBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (f : Act S Z) : Set (beliefSet S) :=
  {q | ∀ g ∈ A, aaValue v q g ≤ aaValue v q f}

/-- The set of beliefs at which `f` is the unique best act in `A`. -/
def uniqueBestBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (f : Act S Z) : Set (beliefSet S) :=
  {q | ∀ g ∈ A, g ≠ f → aaValue v q g < aaValue v q f}

theorem uniqueBest_subset (v : Z → ℝ) (A : Finset (Act S Z)) (f : Act S Z) :
    uniqueBestBeliefs v A f ⊆ bestBeliefs v A f := fun q hq g hg => by
  by_cases h : g = f
  · rw [h]
  · exact (hq g hg h).le

theorem continuous_aaValue (v : Z → ℝ) (f : Act S Z) :
    Continuous fun q : beliefSet S => aaValue v q f :=
  continuous_finsetSum _ fun s _ =>
    ((continuous_apply s).comp continuous_subtype_val).mul continuous_const

theorem isClosed_bestBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (f : Act S Z) :
    IsClosed (bestBeliefs v A f) := by
  simp only [bestBeliefs, Set.ofPred_forall]
  exact isClosed_biInter fun g _ => isClosed_le (continuous_aaValue v g) (continuous_aaValue v f)

theorem isOpen_uniqueBestBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (f : Act S Z) :
    IsOpen (uniqueBestBeliefs v A f) := by
  have e : uniqueBestBeliefs v A f =
      ⋂ g ∈ A, {q : beliefSet S | g ≠ f → aaValue v q g < aaValue v q f} := by
    ext q
    simp [uniqueBestBeliefs]
  rw [e]
  refine isOpen_biInter_finset fun g _ => ?_
  by_cases h : g = f
  · simp [h]
  · simpa [h] using isOpen_lt (continuous_aaValue v g) (continuous_aaValue v f)

/-- **Definition 5.15 as printed** (Strzalecki, p. 76): `ρ(f, A)` is the probability, for the
distribution over posteriors `μ`, that `f` maximizes the expected utility in `A`. -/
structure AARepPrinted (v : Z → ℝ) (μ : Measure (beliefSet S)) (ρ : SCF (Act S Z)) : Prop where
  prob : IsProbabilityMeasure μ
  eq : ∀ A : Finset (Act S Z), ∀ f ∈ A, ρ.P A f = μ.real (bestBeliefs v A f)

/-- **Anscombe-Aumann representation modulo ties**, our version of Definition 5.15 (Strzalecki,
p. 76). The convention on ties is ours and not the one of Lu (2016): nothing is required of the
choice between best acts, so `ρ(f, A)` is at least the probability that `f` is the unique best act
and at most the probability that it is a best act. The utility `v` is not constant; for constant `v`
the conditions would be empty. -/
structure AARep (v : Z → ℝ) (μ : Measure (beliefSet S)) (ρ : SCF (Act S Z)) : Prop where
  prob : IsProbabilityMeasure μ
  nonconst : ∃ x y, v x < v y
  lower : ∀ A : Finset (Act S Z), ∀ f ∈ A, μ.real (uniqueBestBeliefs v A f) ≤ ρ.P A f
  upper : ∀ A : Finset (Act S Z), ∀ f ∈ A, ρ.P A f ≤ μ.real (bestBeliefs v A f)

theorem beliefSet_nonempty [Nonempty S] : Nonempty (beliefSet S) := ⟨⟨_, (uniform_mem S).1⟩⟩

/-- With a representation, a constant act that is strictly better is chosen for sure. -/
theorem AARep.constant_one {v : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) [DecidableEq (Act S Z)] {p q : Lottery Z} (hpq : EU v q < EU v p) :
    ρ.P {constAct S p, constAct S q} (constAct S p) = 1 := by
  have := h.prob
  have h1 := h.lower {constAct S p, constAct S q} (constAct S p) (by simp)
  have e : uniqueBestBeliefs v {constAct S p, constAct S q} (constAct S p) = Set.univ := by
    refine Set.eq_univ_of_forall fun b g hg hne => ?_
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.1 hg, aaValue_const v b.2.2, aaValue_const v b.2.2]
      exact hpq
  rw [e, probReal_univ] at h1
  refine le_antisymm ?_ h1
  rw [← ρ.sum_eq_one {constAct S p, constAct S q} ⟨constAct S p, by simp⟩]
  exact Finset.single_le_sum (fun g _ => ρ.nonneg _ g) (by simp)

omit [Fintype S] in
theorem actProb_le_one (ρ : SCF (Act S Z)) {A : Finset (Act S Z)} {f : Act S Z} (hf : f ∈ A) :
    ρ.P A f ≤ 1 := by
  rw [← ρ.sum_eq_one A ⟨f, hf⟩]
  exact Finset.single_le_sum (fun g _ => ρ.nonneg _ g) hf

omit [Fintype S] in
/-- If `f` is chosen for sure, no other act is chosen. -/
theorem prob_eq_zero_of_one (ρ : SCF (Act S Z)) {A : Finset (Act S Z)} {f g : Act S Z}
    (hf : f ∈ A) (hg : g ∈ A) (hne : g ≠ f) (h : ρ.P A f = 1) : ρ.P A g = 0 := by
  classical
  have h1 := ρ.sum_eq_one A ⟨f, hf⟩
  rw [← Finset.add_sum_erase _ _ hf, h, add_eq_left] at h1
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => ρ.nonneg _ x).1 h1 g
    (Finset.mem_erase.2 ⟨hne, hg⟩)

omit [Fintype S] in
/-- If no other act is ever chosen, `f` is chosen for sure. -/
theorem prob_eq_one_of_zero (ρ : SCF (Act S Z)) {A : Finset (Act S Z)} {f : Act S Z}
    (hf : f ∈ A) (h : ∀ g ∈ A, g ≠ f → ρ.P A g = 0) : ρ.P A f = 1 := by
  rw [← ρ.sum_eq_one A ⟨f, hf⟩]
  exact (Finset.sum_eq_single_of_mem f hf h).symm

/-! ### Convex hulls and faces -/

/-- A point of a convex hull at which a linear functional is maximal is in the convex hull of the
generators at which the functional is maximal. -/
theorem mem_convexHull_face {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ) {T : Set E}
    {x : E} (hx : x ∈ convexHull ℝ T) (hT : ∀ y ∈ T, L y ≤ L x) :
    x ∈ convexHull ℝ {y | y ∈ T ∧ L y = L x} := by
  set F := convexHull ℝ {y | y ∈ T ∧ L y = L x} with hF
  have hFL : ∀ y ∈ F, L y = L x := by
    intro y hy
    have : F ⊆ {y | L y = L x} := convexHull_min (fun y hy => hy.2)
      (convex_hyperplane L.isLinear _)
    exact this hy
  have hconv : Convex ℝ ({y | L y < L x} ∪ F) := by
    intro y hy z hz a b ha hb hab
    have hle : ∀ w ∈ ({y | L y < L x} ∪ F), L w ≤ L x := by
      rintro w (hw | hw)
      exacts [le_of_lt hw, (hFL w hw).le]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      rw [hab, zero_smul, zero_add, one_smul]
      exact hz
    rcases hb.eq_or_lt with rfl | hb'
    · rw [add_zero] at hab
      rw [hab, zero_smul, add_zero, one_smul]
      exact hy
    by_cases h : L y < L x ∨ L z < L x
    · left
      change L (a • y + b • z) < L x
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : L x = a * L x + b * L x := by rw [← add_mul, hab, one_mul]
      rw [h1]
      rcases h with h | h
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha')
          (mul_le_mul_of_nonneg_left (hle z hz) hb)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hle y hy) ha)
          (mul_lt_mul_of_pos_left h hb')
    · push Not at h
      right
      exact convex_convexHull ℝ _ (hy.resolve_left fun h' => (not_lt.2 h.1) h')
        (hz.resolve_left fun h' => (not_lt.2 h.2) h') ha hb hab
  have hsub : T ⊆ {y | L y < L x} ∪ F := fun y hy => by
    rcases (hT y hy).lt_or_eq with h | h
    exacts [Or.inl h, Or.inr (subset_convexHull ℝ _ ⟨hy, h⟩)]
  exact (convexHull_min hsub hconv hx).resolve_left fun h => lt_irrefl (L x) h

/-- The subjective expected utility as a linear functional of the probabilities. -/
noncomputable def aaLinear (v : Z → ℝ) (q : S → ℝ) : (S → Z →₀ ℝ) →ₗ[ℝ] ℝ :=
  ∑ s, q s • (Finsupp.linearCombination ℝ v).comp (LinearMap.proj s)

theorem aaLinear_actVec (v : Z → ℝ) (q : S → ℝ) (f : Act S Z) :
    aaLinear v q (actVec f) = aaValue v q f := by
  simp only [aaLinear, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, smul_eq_mul, aaValue]
  rfl

/-- A nonextreme act that maximizes a subjective expected utility is not extreme among the
maximizers. -/
theorem not_isExtremeAct_maximizers (v : Z → ℝ) (q : S → ℝ) {A : Finset (Act S Z)} {f : Act S Z}
    (hf : f ∈ maximizers (aaValue v q) A) (hne : ¬ IsExtremeAct A f) :
    ¬ IsExtremeAct (maximizers (aaValue v q) A) f := by
  obtain ⟨hfA, hmax⟩ := mem_maximizers.1 hf
  have h1 : actVec f ∈ convexHull ℝ (actVec '' {g : Act S Z | g ∈ A ∧ g ≠ f}) := by
    by_contra h
    exact hne ⟨hfA, h⟩
  intro h
  refine h.2 (convexHull_mono ?_ (mem_convexHull_face (aaLinear v q) h1 ?_))
  · rintro _ ⟨⟨g, hg, rfl⟩, h2⟩
    rw [aaLinear_actVec, aaLinear_actVec] at h2
    exact ⟨g, ⟨mem_maximizers.2 ⟨hg.1, fun k hk => (hmax k hk).trans h2.ge⟩, hg.2⟩, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    rw [aaLinear_actVec, aaLinear_actVec]
    exact hmax g hg.1

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random state-dependent utility from the axioms of Gul and Pesendorfer

Strzalecki, *Stochastic Choice Theory*, Section 5.3.2 (p. 76): for stochastic choice over acts,
Regularity and the axioms of Gul and Pesendorfer lead to a random utility that is linear in acts, so
of the form `U(f) = ∑ s, u_s(f(s))` with a random state-dependent utility `u`
(`claim_5_3_random_linear`). With Mixture Continuity the probability is finitely additive.

The proof reduces acts to lotteries. Fix a prize `z₀` and let `ActPrize S z₀` consist of one base
point and the pairs `(s, z)` with `z ≠ z₀`. The map `toAct` from lotteries over `ActPrize S z₀` to
acts is injective and linear in mixtures, and its image contains `a f + (1 - a) δ_{z₀}` for every
act `f` if `a` is small. Hence Theorem 4.19 (i) applies to the restriction of `ρ` to the image, and
Linearity gives the representation for all menus of acts.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

universe u w

variable {S : Type u} {Z : Type w} [Fintype S] [Fintype Z]

/-! ### Acts as lotteries -/

/-- A base point and the pairs of a state and a prize different from `z₀`. -/
abbrev ActPrize (S : Type*) {Z : Type*} (z₀ : Z) := Option (S × {z : Z // z ≠ z₀})

omit [Fintype S] in
/-- The lottery with given probabilities. -/
noncomputable def ofWeights (x : Z → ℝ) (h0 : ∀ z, 0 ≤ x z) (h1 : ∑ z, x z = 1) : Lottery Z :=
  lotteryEquiv.symm ⟨x, h0, h1⟩

theorem ofWeights_apply (x : Z → ℝ) (h0 : ∀ z, 0 ≤ x z) (h1 : ∑ z, x z = 1) (z : Z) :
    (ofWeights x h0 h1).weights z = x z := rfl

theorem sum_weights (p : Lottery Z) : ∑ z, p.weights z = 1 :=
  weights_sum_eq_one (Finset.subset_univ _)

variable [DecidableEq Z]

/-- The probabilities of the act `toAct p`; the base prize takes the remaining probability. -/
noncomputable def toActFun (z₀ : Z) (x : ActPrize S z₀ → ℝ) (s : S) (z : Z) : ℝ :=
  if h : z = z₀ then ∑ y, x y - ∑ t : {z : Z // z ≠ z₀}, x (some (s, t)) else x (some (s, ⟨z, h⟩))

theorem toActFun_base (z₀ : Z) (x : ActPrize S z₀ → ℝ) (s : S) :
    toActFun z₀ x s z₀ = ∑ y, x y - ∑ t : {z : Z // z ≠ z₀}, x (some (s, t)) := by
  simp [toActFun]

theorem toActFun_ne {z₀ : Z} (x : ActPrize S z₀ → ℝ) (s : S) (t : {z : Z // z ≠ z₀}) :
    toActFun z₀ x s t = x (some (s, t)) := by
  simp [toActFun, t.2]

theorem sum_toActFun (z₀ : Z) (x : ActPrize S z₀ → ℝ) (s : S) :
    ∑ z, toActFun z₀ x s z = ∑ y, x y := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ z₀, toActFun_base]
  simp only [toActFun_ne]
  exact sub_add_cancel _ _

theorem sum_state_le {z₀ : Z} {x : ActPrize S z₀ → ℝ} (h : ∀ y, 0 ≤ x y) (s : S) :
    ∑ t : {z : Z // z ≠ z₀}, x (some (s, t)) ≤ ∑ y, x y := by
  classical
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have h1 := Finset.single_le_sum (f := fun s => ∑ t : {z : Z // z ≠ z₀}, x (some (s, t)))
    (fun s _ => Finset.sum_nonneg fun t _ => h _) (Finset.mem_univ s)
  linarith [h none]

theorem toActFun_nonneg {z₀ : Z} {x : ActPrize S z₀ → ℝ} (h : ∀ y, 0 ≤ x y) (s : S) (z : Z) :
    0 ≤ toActFun z₀ x s z := by
  by_cases hz : z = z₀
  · rw [hz, toActFun_base]
    exact sub_nonneg.2 (sum_state_le h s)
  · exact (toActFun_ne x s ⟨z, hz⟩).symm ▸ h _

/-- The act of a lottery over `ActPrize S z₀`. -/
noncomputable def toAct (z₀ : Z) (p : Lottery (ActPrize S z₀)) : Act S Z := fun s =>
  ofWeights (toActFun z₀ p.weights s) (toActFun_nonneg p.weights_nonneg s)
    ((sum_toActFun z₀ _ s).trans (sum_weights p))

theorem toAct_weights (z₀ : Z) (p : Lottery (ActPrize S z₀)) (s : S) (z : Z) :
    (toAct z₀ p s).weights z = toActFun z₀ p.weights s z := rfl

theorem toActFun_combination (z₀ : Z) (a b : ℝ) (x y : ActPrize S z₀ → ℝ) (s : S) (z : Z) :
    toActFun z₀ (fun i => a * x i + b * y i) s z =
      a * toActFun z₀ x s z + b * toActFun z₀ y s z := by
  by_cases hz : z = z₀
  · rw [hz]
    simp only [toActFun_base, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · have := fun x : ActPrize S z₀ → ℝ => toActFun_ne x s ⟨z, hz⟩
    simp only at this
    rw [this, this, this]

theorem toAct_mix (z₀ : Z) (a : unitInterval) (p q : Lottery (ActPrize S z₀)) :
    toAct z₀ (mix a p q) = mixAct a (toAct z₀ p) (toAct z₀ q) := by
  refine funext fun s => lottery_ext fun z => ?_
  rw [mixAct, mix_weights, toAct_weights, toAct_weights, toAct_weights, ← toActFun_combination]
  congr 1
  exact funext fun i => mix_weights a p q i

theorem toAct_injective (z₀ : Z) : Function.Injective (toAct (S := S) z₀) := by
  classical
  intro p q h
  have h1 : ∀ i : S × {z : Z // z ≠ z₀}, p.weights (some i) = q.weights (some i) := fun i => by
    have := congrArg (fun r : Lottery Z => r.weights i.2) (congrFun h i.1)
    simp only [toAct_weights, toActFun_ne] at this
    exact this
  refine lottery_ext fun y => ?_
  rcases y with _ | i
  · have h2 := (sum_weights p).trans (sum_weights q).symm
    rw [Fintype.sum_option, Fintype.sum_option, Finset.sum_congr rfl fun i _ => h1 i] at h2
    exact add_right_cancel h2
  · exact h1 i

/-- The weight with which acts are mixed with the constant act of the base prize. -/
noncomputable def shrink (S : Type*) [Fintype S] : unitInterval :=
  ⟨((Fintype.card S : ℝ) + 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by simp)⟩

omit [Fintype Z] in
theorem shrink_pos : 0 < (shrink S : ℝ) := by
  change 0 < ((Fintype.card S : ℝ) + 1)⁻¹
  positivity

theorem shrink_lt_one [Nonempty S] : (shrink S : ℝ) < 1 := by
  refine inv_lt_one_of_one_lt₀ ?_
  have : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  linarith

theorem shrink_mul_card : (shrink S : ℝ) * Fintype.card S ≤ 1 := by
  change ((Fintype.card S : ℝ) + 1)⁻¹ * _ ≤ 1
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

/-- The probabilities of the lottery `ofAct f`. -/
noncomputable def ofActFun (z₀ : Z) (f : Act S Z) : ActPrize S z₀ → ℝ
  | none => 1 - ∑ i : S × {z : Z // z ≠ z₀}, shrink S * (f i.1).weights i.2
  | some i => shrink S * (f i.1).weights i.2

theorem ofActFun_nonneg (z₀ : Z) (f : Act S Z) (y : ActPrize S z₀) : 0 ≤ ofActFun z₀ f y := by
  classical
  rcases y with _ | i
  · refine sub_nonneg.2 ?_
    rw [Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum (g := fun _ => (shrink S : ℝ)) fun s _ => ?_)
      ((le_of_eq ?_).trans (shrink_mul_card (S := S)))
    · rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right shrink_pos.le ?_
      have := sum_weights (f s)
      rw [Fintype.sum_eq_add_sum_subtype_ne _ z₀] at this
      linarith [(f s).weights_nonneg z₀]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  · exact mul_nonneg shrink_pos.le ((f i.1).weights_nonneg _)

/-- The lottery over `ActPrize S z₀` whose act is the mixture of `f` with the base prize. -/
noncomputable def ofAct (z₀ : Z) (f : Act S Z) : Lottery (ActPrize S z₀) :=
  ofWeights (ofActFun z₀ f) (ofActFun_nonneg z₀ f) (by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _)

theorem ofAct_weights (z₀ : Z) (f : Act S Z) (y : ActPrize S z₀) :
    (ofAct z₀ f).weights y = ofActFun z₀ f y := rfl

theorem toAct_ofAct (z₀ : Z) (f : Act S Z) :
    toAct z₀ (ofAct z₀ f) = mixAct (shrink S) f (constAct S (pointMass z₀)) := by
  classical
  refine funext fun s => lottery_ext fun z => ?_
  rw [toAct_weights, mixAct, mix_weights, pointMass_weights]
  by_cases hz : z = z₀
  · have h1 := sum_weights (f s)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ z₀] at h1
    rw [hz, toActFun_base, sum_weights]
    simp only [ofAct_weights, ofActFun, ↓reduceIte, ← Finset.mul_sum]
    have h2 : (f s).weights z₀ = 1 - ∑ t : {z : Z // z ≠ z₀}, (f s).weights t := by linarith
    rw [h2]
    ring
  · have := toActFun_ne (fun y => (ofAct z₀ f).weights y) s ⟨z, hz⟩
    simp only at this
    rw [this, ite_eq_right (Ne.symm hz), mul_zero, add_zero]
    rfl

/-! ### State-dependent utilities -/

/-- The state-dependent utility that corresponds to a utility on `ActPrize S z₀`. -/
noncomputable def stateUtility (z₀ : Z) (x : ActPrize S z₀ → ℝ) (s : S) (z : Z) : ℝ :=
  if h : z = z₀ then 0 else x (some (s, ⟨z, h⟩)) - x none

/-- The value `∑ s, u_s(f(s))` of an act for the state-dependent utility `u`. -/
noncomputable def sdValue (x : S → Z → ℝ) (f : Act S Z) : ℝ := ∑ s, EU (x s) (f s)

theorem EU_ofAct (z₀ : Z) (x : ActPrize S z₀ → ℝ) (f : Act S Z) :
    EU x (ofAct z₀ f) = x none + shrink S * sdValue (stateUtility z₀ x) f := by
  classical
  have h1 : ∀ s, EU (stateUtility z₀ x s) (f s) =
      ∑ t : {z : Z // z ≠ z₀}, (f s).weights t * (x (some (s, t)) - x none) := by
    intro s
    rw [EU_eq_fintype, Fintype.sum_eq_add_sum_subtype_ne _ z₀]
    have h2 : stateUtility z₀ x s z₀ = 0 := by simp [stateUtility]
    rw [h2, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [stateUtility, t.2]
  rw [EU_eq_fintype, Fintype.sum_option, sdValue]
  simp only [h1, ofAct_weights, ofActFun, Finset.mul_sum]
  rw [← Fintype.sum_prod_type (f := fun i : S × {z : Z // z ≠ z₀} =>
    (shrink S : ℝ) * ((f i.1).weights i.2 * (x (some i) - x none))), sub_mul, one_mul,
    Finset.sum_mul, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype Z] [DecidableEq Z] in
/-- The event that `f` maximizes a state-dependent utility in the menu `A`. -/
def actEvent (A : Finset (Act S Z)) (f : Act S Z) : Set (S → Z → ℝ) :=
  {x | ∀ g ∈ A, sdValue x g ≤ sdValue x f}

omit [Fintype Z] [DecidableEq Z] in
/-- The algebra of sets of state-dependent utilities that is generated by the events
`actEvent A f`. -/
def actAlgebra (S Z : Type*) [Fintype S] : Set (Set (S → Z → ℝ)) :=
  generateSetAlgebra {T | ∃ (A : Finset (Act S Z)) (f : Act S Z), f ∈ A ∧ T = actEvent A f}

omit [Fintype Z] [DecidableEq Z] in
theorem actEvent_mem {A : Finset (Act S Z)} {f : Act S Z} (hf : f ∈ A) :
    actEvent A f ∈ actAlgebra S Z := self_subset_generateSetAlgebra ⟨A, f, hf, rfl⟩

open Classical in
theorem preimage_actEvent (z₀ : Z)
    (A : Finset (Act S Z)) (f : Act S Z) :
    stateUtility z₀ ⁻¹' actEvent A f = bernoulliEvent (A.image (ofAct z₀)) (ofAct z₀ f) := by
  ext x
  simp only [Set.mem_preimage, actEvent, bernoulliEvent, Set.mem_ofPred_eq, Finset.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, EU_ofAct, add_le_add_iff_left]
  exact forall₂_congr fun g _ => (mul_le_mul_iff_right₀ shrink_pos).symm

/-! ### The restriction of a stochastic choice function -/

/-- The stochastic choice function over lotteries on `ActPrize S z₀` that is given by the acts
`toAct p`. -/
noncomputable def restrictSCF (z₀ : Z) (ρ : SCF (Act S Z)) : SCF (Lottery (ActPrize S z₀)) where
  P A p := ρ.P (A.map ⟨toAct z₀, toAct_injective z₀⟩) (toAct z₀ p)
  nonneg _ _ := ρ.nonneg _ _
  eq_zero A p hp := ρ.eq_zero _ _ fun h => hp ((Finset.mem_map' ⟨toAct z₀, toAct_injective z₀⟩).1 h)
  sum_eq_one A hA := by
    rw [← ρ.sum_eq_one _ (Finset.map_nonempty.2 hA), Finset.sum_map]
    rfl

theorem map_mixMenus (z₀ : Z) (a : unitInterval) (A B : Finset (Lottery (ActPrize S z₀))) :
    (mixMenus a A B).map ⟨toAct z₀, toAct_injective z₀⟩ =
      mixActMenus a (A.map ⟨toAct z₀, toAct_injective z₀⟩)
        (B.map ⟨toAct z₀, toAct_injective z₀⟩) := by
  ext h
  simp only [Finset.mem_map, mem_mixMenus, mem_mixActMenus, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, (toAct_mix z₀ a p q).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, q, hq, rfl⟩, toAct_mix z₀ a p q⟩

theorem restrictSCF_regularity (z₀ : Z) {ρ : SCF (Act S Z)} (h : Regularity ρ) :
    Regularity (restrictSCF z₀ ρ) := fun _ _ hAB _ hp =>
  h _ _ (Finset.map_subset_map.2 hAB) _ (Finset.mem_map_of_mem _ hp)

theorem restrictSCF_linearity (z₀ : Z) {ρ : SCF (Act S Z)} (h : ActLinearity ρ) :
    Linearity (restrictSCF z₀ ρ) := by
  intro a h0 h1 A p hp r
  change ρ.P _ _ = ρ.P ((mixMenus a A {r}).map _) _
  rw [map_mixMenus, toAct_mix, Finset.map_singleton]
  exact h a h0 h1 _ _ (Finset.mem_map_of_mem _ hp) _

/-- The map `toAct` as a linear map on probabilities. -/
noncomputable def toActLinear (z₀ : Z) : (ActPrize S z₀ →₀ ℝ) →ₗ[ℝ] (S → Z →₀ ℝ) where
  toFun x s := Finsupp.equivFunOnFinite.symm (toActFun z₀ x s)
  map_add' x y := by
    funext s
    ext z
    have := toActFun_combination z₀ 1 1 x y s z
    simp only [one_mul] at this
    exact this
  map_smul' c x := by
    funext s
    ext z
    have := toActFun_combination z₀ c 0 x x s z
    simp only [zero_mul, add_zero] at this
    exact this

theorem restrictSCF_extremeness (z₀ : Z) {ρ : SCF (Act S Z)} (h : ActExtremeness ρ) :
    Extremeness (restrictSCF z₀ ρ) := by
  refine (extremeness_iff _).2 fun A p hp hne => ?_
  refine (actExtremeness_iff ρ).1 h _ _ (Finset.mem_map_of_mem _ hp) fun h1 =>
    hne ⟨hp, fun h2 => ?_⟩
  refine h1.2 ?_
  have h3 := Set.mem_image_of_mem (toActLinear z₀) h2
  rw [LinearMap.image_convexHull] at h3
  refine convexHull_mono ?_ h3
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact ⟨toAct z₀ q, ⟨Finset.mem_map_of_mem _ hq.1, fun e => hq.2 (toAct_injective z₀ e)⟩, rfl⟩

theorem isClosedEmbedding_toAct (z₀ : Z) : Topology.IsClosedEmbedding
    fun x : ProbVector (ActPrize S z₀) => actPoint (toAct z₀ (lotteryEquiv.symm x)) := by
  have := compactSpace_probVector (Z := ActPrize S z₀)
  refine Continuous.isClosedEmbedding (continuous_pi fun s =>
    continuous_induced_rng.2 (continuous_pi fun z => ?_)) fun x y h =>
      lotteryEquiv.symm.injective (toAct_injective z₀ (actPoint_injective h))
  change Continuous fun x : ProbVector (ActPrize S z₀) => toActFun z₀ x.1 s z
  have hc : ∀ i, Continuous fun x : ProbVector (ActPrize S z₀) => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  by_cases hz : z = z₀
  · rw [hz]
    simp only [toActFun_base]
    exact (continuous_finsetSum _ fun i _ => hc i).sub (continuous_finsetSum _ fun t _ => hc _)
  · have := fun x : ActPrize S z₀ → ℝ => toActFun_ne x s ⟨z, hz⟩
    simp only at this
    simp only [this]
    exact hc _

theorem restrictSCF_mixtureContinuity (z₀ : Z) {ρ : SCF (Act S Z)} (h : ActMixtureContinuity ρ) :
    MixtureContinuity (restrictSCF z₀ ρ) := by
  rw [← mixtureContinuous_ceRule]
  intro A' B' hA hB φ hφ
  obtain ⟨A, rfl⟩ := exists_vecMenu A'
  obtain ⟨B, rfl⟩ := exists_vecMenu B'
  obtain ⟨ψ, hψ⟩ := ContinuousMap.exists_extension' (isClosedEmbedding_toAct (S := S) z₀) ⟨φ, hφ⟩
  have h1 := h (A.map ⟨toAct z₀, toAct_injective z₀⟩) (B.map ⟨toAct z₀, toAct_injective z₀⟩)
    (Finset.map_nonempty.2 (vecMenu_nonempty.1 hA))
    (Finset.map_nonempty.2 (vecMenu_nonempty.1 hB)) ψ ψ.continuous
  refine h1.congr fun a => ?_
  rw [← map_mixMenus, actExpect, Finset.sum_map, ← vecMenu_mix, CE.StochasticChoice.expect,
    sum_vecMenu]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ceRule_vecMenu]
  have h2 := congrFun hψ (lotteryEquiv p)
  simp only [Function.comp_apply, Equiv.symm_apply_apply, ContinuousMap.coe_mk] at h2
  rw [← h2]
  rfl

omit [DecidableEq Z] in
/-- **The axioms of Gul and Pesendorfer lead to a random linear utility over acts** (Strzalecki,
p. 76): for finite sets of states and prizes, if a stochastic choice function over acts satisfies
Regularity, Linearity, Extremeness and Mixture Continuity, then there is a finitely additive
probability `m` over state-dependent utilities `u` such that `ρ(f, A)` is the probability that `f`
maximizes `∑ s, u_s(f(s))` in `A`. -/
theorem claim_5_3_random_linear [Nonempty S] [Nonempty Z] {ρ : SCF (Act S Z)} (h1 : Regularity ρ)
    (h2 : ActLinearity ρ) (h3 : ActExtremeness ρ) (h4 : ActMixtureContinuity ρ) :
    ∃ m : Set (S → Z → ℝ) → ℝ, CE.StochasticChoice.IsFinAddProb (actAlgebra S Z) m ∧
      ∀ A : Finset (Act S Z), ∀ f ∈ A, ρ.P A f = m (actEvent A f) := by
  classical
  let z₀ : Z := Classical.arbitrary Z
  obtain ⟨m, hm⟩ := (theorem_4_19_i (restrictSCF z₀ ρ)).2
    ⟨restrictSCF_regularity z₀ h1, restrictSCF_linearity z₀ h2, restrictSCF_extremeness z₀ h3,
      restrictSCF_mixtureContinuity z₀ h4⟩
  have hal := isSetAlgebra_bernoulliAlgebra (ActPrize S z₀)
  have hpre : ∀ T ∈ actAlgebra S Z, stateUtility z₀ ⁻¹' T ∈ bernoulliAlgebra (ActPrize S z₀) := by
    intro T hT
    induction hT using generateSetAlgebra_induction with
    | base T hT =>
      obtain ⟨A, f, hf, rfl⟩ := hT
      rw [preimage_actEvent]
      exact bernoulliEvent_mem (Finset.mem_image_of_mem _ hf)
    | empty => exact hal.empty_mem
    | compl T _ ih => exact hal.compl_mem ih
    | union T U _ _ ihT ihU => exact hal.union_mem ihT ihU
  refine ⟨fun T => m (stateUtility z₀ ⁻¹' T), ⟨fun T hT => hm.prob.nonneg _ (hpre T hT),
    hm.prob.univ, fun T hT U hU hd => hm.prob.add _ (hpre T hT) _ (hpre U hU)
      (hd.preimage _)⟩, fun A f hf => ?_⟩
  change _ = m (stateUtility z₀ ⁻¹' actEvent A f)
  rw [preimage_actEvent, ← hm.prob_eq _ _ (Finset.mem_image_of_mem _ hf)]
  change _ = ρ.P _ _
  rw [toAct_ofAct, h2 (shrink S) shrink_pos shrink_lt_one A f hf (constAct S (pointMass z₀))]
  congr 1
  ext g
  simp only [mem_mixActMenus, Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk,
    Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, toAct_ofAct z₀ k⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, (toAct_ofAct z₀ k).symm⟩

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lexicographic choice over acts

A deterministic choice rule over acts that satisfies all axioms of Theorem 5.18 of Strzalecki,
*Stochastic Choice Theory* (p. 76), with Mixture Continuity, and that agrees with a given Bernoulli
utility on constant acts (`exists_tieBreaker`). It is used to break ties, and it shows that the
axioms are consistent.

The rule maximizes a finite list of linear functionals lexicographically. The first functionals
compare the averages over the states of a lexicographic order of lotteries, whose first criterion is
the given utility; the last ones are the probabilities of all prizes in all states, so that there is
no indifference.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

/-! ### Lexicographic comparison by linear functionals -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `x` is **lexicographically smaller** than `y` for a list of linear functionals. -/
def LexLT : List (E →ₗ[ℝ] ℝ) → E → E → Prop
  | [], _, _ => False
  | l :: L, x, y => l x < l y ∨ (l x = l y ∧ LexLT L x y)

theorem lexLT_irrefl (L : List (E →ₗ[ℝ] ℝ)) (x : E) : ¬ LexLT L x x := by
  induction L with
  | nil => exact id
  | cons l L ih => exact fun h => h.elim (lt_irrefl _) fun h => ih h.2

theorem lexLT_asymm {L : List (E →ₗ[ℝ] ℝ)} {x y : E} (h : LexLT L x y) : ¬ LexLT L y x := by
  induction L with
  | nil => exact h.elim
  | cons l L ih =>
    rintro (h' | h')
    · rcases h with h | h
      exacts [lt_asymm h h', h'.ne h.1.symm]
    · rcases h with h | h
      exacts [h.ne h'.1.symm, ih h.2 h'.2]

theorem lexLT_total (L : List (E →ₗ[ℝ] ℝ)) (x y : E) :
    (∀ l ∈ L, l x = l y) ∨ LexLT L x y ∨ LexLT L y x := by
  induction L with
  | nil => exact Or.inl (by simp)
  | cons l L ih =>
    rcases lt_trichotomy (l x) (l y) with h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · rcases ih with ih | ih | ih
      · exact Or.inl (by simpa [h] using ih)
      · exact Or.inr (Or.inl (Or.inr ⟨h, ih⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, ih⟩))
    · exact Or.inr (Or.inr (Or.inl h))

theorem lexLT_append {L : List (E →ₗ[ℝ] ℝ)} (L' : List (E →ₗ[ℝ] ℝ)) {x y : E}
    (h : LexLT L x y) : LexLT (L ++ L') x y := by
  induction L with
  | nil => exact h.elim
  | cons l L ih => exact h.imp id fun h => ⟨h.1, ih h.2⟩

/-- Lexicographic comparisons can be added with nonnegative weights. -/
theorem lexLT_combination {L : List (E →ₗ[ℝ] ℝ)} {x y x' y' : E} {a b : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (h : LexLT L x y) (h' : x' = y' ∨ LexLT L x' y') :
    LexLT L (a • x + b • x') (a • y + b • y') := by
  induction L generalizing x' y' with
  | nil => exact h.elim
  | cons l L ih =>
    have hle : l x' ≤ l y' := by
      rcases h' with h' | h' | h'
      exacts [h' ▸ le_rfl, h'.le, h'.1.le]
    simp only [LexLT, map_add, map_smul, smul_eq_mul]
    rcases h with h | h
    · exact Or.inl (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
        (mul_le_mul_of_nonneg_left hle hb))
    · rcases (mul_le_mul_of_nonneg_left hle hb).lt_or_eq with h1 | h1
      · exact Or.inl (by rw [h.1]; linarith)
      · refine Or.inr ⟨by rw [h.1, h1], ?_⟩
        rcases h' with h' | h' | h'
        · exact ih h.2 (Or.inl h')
        · rcases hb.eq_or_lt with hb0 | hb0
          · have := ih (x' := y') h.2 (Or.inl rfl)
            simp only [← hb0, zero_smul, add_zero] at this ⊢
            exact this
          · exact absurd h1 (mul_lt_mul_of_pos_left h' hb0).ne
        · exact ih h.2 (Or.inr h'.2)

/-- Every nonempty finite set has a lexicographic maximum. -/
theorem exists_lexMax {X : Type*} (e : X → E) (L : List (E →ₗ[ℝ] ℝ)) {A : Finset X}
    (hA : A.Nonempty) : ∃ x ∈ A, ∀ y ∈ A, ¬ LexLT L (e x) (e y) := by
  classical
  induction L generalizing A with
  | nil => exact hA.imp fun x hx => ⟨hx, fun _ _ => id⟩
  | cons l L ih =>
    obtain ⟨m, hm, hmax⟩ := A.exists_max_image (fun x => l (e x)) hA
    obtain ⟨x, hx, h⟩ := ih (A := A.filter fun x => l (e x) = l (e m))
      ⟨m, Finset.mem_filter.2 ⟨hm, rfl⟩⟩
    obtain ⟨hxA, hxm⟩ := Finset.mem_filter.1 hx
    refine ⟨x, hxA, fun y hy => ?_⟩
    rintro (h1 | h1)
    · exact absurd (hmax y hy) (not_le.2 (hxm ▸ h1))
    · exact h y (Finset.mem_filter.2 ⟨hy, h1.1.symm.trans hxm⟩) h1.2

/-! ### Choice rules -/

variable {S Z : Type*}

/-- The list `L` distinguishes all acts. -/
def Separates (L : List ((S → Z →₀ ℝ) →ₗ[ℝ] ℝ)) : Prop :=
  ∀ f g : Act S Z, (∀ l ∈ L, l (actVec f) = l (actVec g)) → f = g

/-- `f` is the lexicographic maximum of the menu `A`. -/
def IsLexBest (L : List ((S → Z →₀ ℝ) →ₗ[ℝ] ℝ)) (A : Finset (Act S Z)) (f : Act S Z) : Prop :=
  f ∈ A ∧ ∀ g ∈ A, g ≠ f → LexLT L (actVec g) (actVec f)

variable {L : List ((S → Z →₀ ℝ) →ₗ[ℝ] ℝ)}

theorem Separates.total (hL : Separates L) {f g : Act S Z} (h : f ≠ g) :
    LexLT L (actVec f) (actVec g) ∨ LexLT L (actVec g) (actVec f) :=
  (lexLT_total L _ _).resolve_left fun h' => h (hL f g h')

theorem Separates.exists_best (hL : Separates L) {A : Finset (Act S Z)} (hA : A.Nonempty) :
    ∃ f, IsLexBest L A f := by
  obtain ⟨f, hf, h⟩ := exists_lexMax actVec L hA
  exact ⟨f, hf, fun g hg hne => (hL.total hne).resolve_right (h g hg)⟩

theorem IsLexBest.unique {A : Finset (Act S Z)} {f g : Act S Z} (hf : IsLexBest L A f)
    (hg : IsLexBest L A g) : f = g := by
  by_contra h
  exact lexLT_asymm (hf.2 g hg.1 (Ne.symm h)) (hg.2 f hf.1 h)

open Classical in
/-- The stochastic choice function that chooses the lexicographic maximum for sure. -/
noncomputable def lexSCF (hL : Separates L) : SCF (Act S Z) where
  P A f := if IsLexBest L A f then 1 else 0
  nonneg A f := by split_ifs <;> norm_num
  eq_zero A f hf := ite_eq_right fun h => hf h.1
  sum_eq_one A hA := by
    obtain ⟨f, hf⟩ := hL.exists_best hA
    rw [Finset.sum_eq_single_of_mem f hf.1 fun g _ hne => ite_eq_right fun h => hne (h.unique hf),
      ite_eq_left hf]

theorem lexSCF_one (hL : Separates L) {A : Finset (Act S Z)} {f : Act S Z}
    (h : IsLexBest L A f) : (lexSCF hL).P A f = 1 := by
  classical
  exact ite_eq_left h

theorem lexSCF_zero (hL : Separates L) {A : Finset (Act S Z)} {f : Act S Z}
    (h : ¬ IsLexBest L A f) : (lexSCF hL).P A f = 0 := by
  classical
  exact ite_eq_right h

theorem isLexBest_of_one (hL : Separates L) {A : Finset (Act S Z)} {f : Act S Z}
    (h : (lexSCF hL).P A f = 1) : IsLexBest L A f := by
  by_contra h'
  rw [lexSCF_zero hL h'] at h
  exact zero_ne_one h

theorem lexSCF_regularity (hL : Separates L) : Regularity (lexSCF hL) := by
  intro A B hAB f hf
  by_cases h : IsLexBest L B f
  · rw [lexSCF_one hL h, lexSCF_one hL (A := A) ⟨hf, fun g hg => h.2 g (hAB hg)⟩]
  · rw [lexSCF_zero hL h]
    exact (lexSCF hL).nonneg _ _

/-- The mixture of two lexicographic maxima is the lexicographic maximum of the mixture. -/
theorem IsLexBest.mix {A B : Finset (Act S Z)} {f g : Act S Z} (hf : IsLexBest L A f)
    (hg : IsLexBest L B g) (a : unitInterval) :
    IsLexBest L (mixActMenus a A B) (mixAct a f g) := by
  refine ⟨mixAct_mem a hf.1 hg.1, fun h hh hne => ?_⟩
  obtain ⟨f', hf', g', hg', rfl⟩ := mem_mixActMenus.1 hh
  have h1 : actVec f' = actVec f ∨ LexLT L (actVec f') (actVec f) := by
    by_cases h : f' = f
    exacts [Or.inl (by rw [h]), Or.inr (hf.2 f' hf' h)]
  have h2 : actVec g' = actVec g ∨ LexLT L (actVec g') (actVec g) := by
    by_cases h : g' = g
    exacts [Or.inl (by rw [h]), Or.inr (hg.2 g' hg' h)]
  have h3 : actVec (mixAct a f' g') ≠ actVec (mixAct a f g) := fun h => hne (actVec_injective h)
  rw [actVec_mix, actVec_mix] at h3 ⊢
  have ha : (0 : ℝ) ≤ a := a.2.1
  have hb : (0 : ℝ) ≤ 1 - a := sub_nonneg.2 a.2.2
  by_cases h4 : LexLT L (actVec f') (actVec f) ∧ 0 < (a : ℝ)
  · exact lexLT_combination h4.2 hb h4.1 h2
  by_cases h5 : LexLT L (actVec g') (actVec g) ∧ 0 < 1 - (a : ℝ)
  · rw [add_comm, add_comm ((a : ℝ) • actVec f)]
    exact lexLT_combination h5.2 ha h5.1 h1
  refine absurd ?_ h3
  have h6 : (a : ℝ) • actVec f' = (a : ℝ) • actVec f := by
    rcases h1 with h1 | h1
    · rw [h1]
    · rw [le_antisymm (not_lt.1 fun h => h4 ⟨h1, h⟩) ha, zero_smul, zero_smul]
  have h7 : (1 - (a : ℝ)) • actVec g' = (1 - (a : ℝ)) • actVec g := by
    rcases h2 with h2 | h2
    · rw [h2]
    · rw [le_antisymm (not_lt.1 fun h => h5 ⟨h2, h⟩) hb, zero_smul, zero_smul]
  rw [h6, h7]

theorem lexSCF_linearity (hL : Separates L) : ActLinearity (lexSCF hL) := by
  intro a h0 _ A f hf h
  have hh : IsLexBest L {h} h := ⟨Finset.mem_singleton_self h, fun g hg hne =>
    absurd (Finset.mem_singleton.1 hg) hne⟩
  by_cases h1 : IsLexBest L A f
  · rw [lexSCF_one hL h1, lexSCF_one hL (h1.mix hh a)]
  · rw [lexSCF_zero hL h1, lexSCF_zero hL fun h2 => h1 ?_]
    obtain ⟨g, hg⟩ := hL.exists_best ⟨f, hf⟩
    have := mixAct_left_injective h0 (h2.unique (hg.mix hh a))
    rwa [this]

theorem lexSCF_extremeness (hL : Separates L) : ActExtremeness (lexSCF hL) := by
  refine (actExtremeness_iff _).2 fun A f _ hne => lexSCF_zero hL fun h => hne ⟨h.1, fun hc => ?_⟩
  have h1 : convexHull ℝ (actVec '' {g : Act S Z | g ∈ A ∧ g ≠ f}) ⊆
      {x | LexLT L x (actVec f)} := by
    refine convexHull_min ?_ fun x hx y hy a b ha hb hab => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact h.2 g hg.1 hg.2
    · have e : actVec f = a • actVec f + b • actVec f :=
        (Convex.combo_self hab _).symm
      change LexLT L _ _
      rw [e]
      rcases ha.eq_or_lt with h0 | h0
      · have hb1 : b = 1 := by linarith
        rw [← h0, hb1, zero_smul, zero_add, one_smul, zero_smul, zero_add, one_smul]
        exact hy
      · exact lexLT_combination h0 hb hx (Or.inr hy)
  exact lexLT_irrefl L _ (h1 hc)

theorem lexSCF_expect [Fintype Z] (hL : Separates L) {A : Finset (Act S Z)} {f : Act S Z}
    (h : IsLexBest L A f) (φ : (S → ProbVector Z) → ℝ) :
    actExpect (lexSCF hL) A φ = φ (actPoint f) := by
  rw [actExpect, Finset.sum_eq_single_of_mem f h.1 fun g _ hne => by
    rw [lexSCF_zero hL fun h' => hne (h'.unique h), zero_mul], lexSCF_one hL h, one_mul]

theorem lexSCF_mixtureContinuity [Fintype Z] (hL : Separates L) :
    ActMixtureContinuity (lexSCF hL) := by
  intro A B hA hB φ hφ
  obtain ⟨f, hf⟩ := hL.exists_best hA
  obtain ⟨g, hg⟩ := hL.exists_best hB
  simp only [fun a : unitInterval => lexSCF_expect hL (hf.mix hg a) φ]
  exact hφ.comp (continuous_actPoint_mix f g)

theorem lexSCF_tastes (hL : Separates L) : DeterministicTastes (lexSCF hL) := by
  intro A hA _
  obtain ⟨f, hf⟩ := hL.exists_best hA
  exact ⟨f, hf.1, lexSCF_one hL hf⟩

/-! ### The list of functionals -/

variable [Fintype S]

/-- The sum over the states of a linear functional of lotteries. -/
noncomputable def stateSum (k : (Z →₀ ℝ) →ₗ[ℝ] ℝ) : (S → Z →₀ ℝ) →ₗ[ℝ] ℝ :=
  ∑ s, k.comp (LinearMap.proj s)

theorem stateSum_apply (k : (Z →₀ ℝ) →ₗ[ℝ] ℝ) (x : S → Z →₀ ℝ) :
    stateSum k x = ∑ s, k (x s) := by
  simp [stateSum]

/-- If `x` is lexicographically not larger than `y` in every state and `x ≠ y`, then `x` is
lexicographically smaller for the sums over the states. -/
theorem lexLT_of_states (K : List ((Z →₀ ℝ) →ₗ[ℝ] ℝ)) {x y : S → Z →₀ ℝ} (hne : x ≠ y)
    (h : ∀ s, x s = y s ∨ LexLT K (x s) (y s)) : LexLT (K.map stateSum) x y := by
  induction K with
  | nil => exact hne (funext fun s => (h s).resolve_right id)
  | cons k K ih =>
    have hle : ∀ s, k (x s) ≤ k (y s) := fun s => by
      rcases h s with h | h | h
      exacts [h ▸ le_rfl, h.le, h.1.le]
    simp only [List.map_cons, LexLT, stateSum_apply]
    by_cases hlt : ∃ s, k (x s) < k (y s)
    · obtain ⟨s, hs⟩ := hlt
      exact Or.inl (Finset.sum_lt_sum (fun s _ => hle s) ⟨s, Finset.mem_univ s, hs⟩)
    · have he : ∀ s, k (x s) = k (y s) := fun s =>
        le_antisymm (hle s) (not_lt.1 fun h => hlt ⟨s, h⟩)
      refine Or.inr ⟨Finset.sum_congr rfl fun s _ => he s, ih fun s => ?_⟩
      rcases h s with h | h | h
      exacts [Or.inl h, absurd (he s) h.ne, Or.inr h.2]

variable [Fintype Z]

/-- Lotteries are compared first by the utility `v`, then by the probabilities of the prizes. -/
noncomputable def prizeList (v : Z → ℝ) : List ((Z →₀ ℝ) →ₗ[ℝ] ℝ) :=
  Finsupp.linearCombination ℝ v :: (Finset.univ : Finset Z).toList.map fun z => Finsupp.lapply z

/-- Acts are compared first by the sums over the states of `prizeList v`, then by all
probabilities. -/
noncomputable def actList (S : Type*) [Fintype S] (v : Z → ℝ) : List ((S → Z →₀ ℝ) →ₗ[ℝ] ℝ) :=
  (prizeList v).map stateSum ++ (Finset.univ : Finset (S × Z)).toList.map fun i =>
    (Finsupp.lapply i.2).comp (LinearMap.proj i.1)

theorem separates_actList (v : Z → ℝ) : Separates (actList S v) := by
  intro f g h
  refine funext fun s => lottery_ext fun z => ?_
  exact h ((Finsupp.lapply z).comp (LinearMap.proj s)) (List.mem_append_right _
    (List.mem_map.2 ⟨(s, z), by simp, rfl⟩))

theorem prizeList_total (v : Z → ℝ) {p q : Lottery Z} (h : p ≠ q) :
    LexLT (prizeList v) p.weights q.weights ∨ LexLT (prizeList v) q.weights p.weights := by
  refine (lexLT_total _ _ _).resolve_left fun h' => h (lottery_ext fun z => ?_)
  exact h' (Finsupp.lapply z) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨z, by simp, rfl⟩))

theorem actList_of_states (v : Z → ℝ) {f g : Act S Z} (hne : f ≠ g)
    (h : ∀ s, f s = g s ∨ LexLT (prizeList v) (f s).weights (g s).weights) :
    LexLT (actList S v) (actVec f) (actVec g) :=
  lexLT_append _ (lexLT_of_states _ (fun e => hne (actVec_injective e)) fun s =>
    (h s).imp (fun e => by simp only [actVec, e]) id)

theorem lexSCF_dominance (v : Z → ℝ) : StateDominance (lexSCF (separates_actList (S := S) v)) := by
  intro A f hf h
  refine lexSCF_one _ ⟨hf, fun g hg hne => actList_of_states v hne fun s => ?_⟩
  by_cases he : g s = f s
  · exact Or.inl he
  right
  refine (prizeList_total v he).resolve_right fun h1 => ?_
  have : Nonempty S := ⟨s⟩
  have hne' : constAct S (g s) ≠ constAct S (f s) := constAct_injective.ne he
  have h2 := (isLexBest_of_one _ (h s)).2 _ (constMenu_mem hg s) hne'
  exact lexLT_asymm h2 (actList_of_states v hne'.symm fun _ => Or.inr h1)

/-- `τ` is a **tie-breaker** for the utility `v`, our convention: it satisfies the axioms of Theorem
5.18 with Mixture Continuity, and among constant acts it never chooses one with a lower utility
`v`. -/
structure IsTieBreaker (v : Z → ℝ) (τ : SCF (Act S Z)) : Prop where
  axioms : LuAxioms τ
  respects : ∀ p q : Lottery Z, EU v q < EU v p → ∀ A : Finset (Act S Z),
    constAct S p ∈ A → constAct S q ∈ A → τ.P A (constAct S q) = 0

omit [Fintype S] in
/-- **Tie-breakers exist** for every utility: a lexicographic rule. In particular the axioms of
Theorem 5.18, with Mixture Continuity, are consistent for every finite set of prizes. -/
theorem exists_tieBreaker [Finite S] [Nonempty S] (v : Z → ℝ) :
    ∃ τ : SCF (Act S Z), IsTieBreaker v τ := by
  have := Fintype.ofFinite S
  have hL := separates_actList (S := S) v
  refine ⟨lexSCF hL, ⟨lexSCF_regularity hL, lexSCF_linearity hL, lexSCF_extremeness hL,
    lexSCF_mixtureContinuity hL, lexSCF_dominance v, lexSCF_tastes hL⟩, ?_⟩
  intro p q hpq A hp hq
  have hne : constAct S q ≠ constAct S p := constAct_injective.ne fun e => hpq.ne (by rw [e])
  refine lexSCF_zero hL fun h => lexLT_asymm (h.2 _ hp hne.symm) ?_
  exact actList_of_states v hne fun _ => Or.inr (Or.inl hpq)

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random posteriors with a tie-breaker: the axioms are necessary

Strzalecki, *Stochastic Choice Theory*, Theorem 5.18 (p. 76), necessity of the axioms.

* `AATieRep v μ τ ρ`: a posterior is drawn from `μ`, the expected utility with the utility `v` is
  maximized, and ties are broken by an independent draw from the tie-breaker `τ`. This is our way to
  make Definition 5.15 precise for all `v` and `μ`, in the spirit of the tie-breakers of Gul and
  Pesendorfer on p. 55; it is not the approach of Lu (2016).
* `theorem_5_18_necessity`: such a `ρ` satisfies all axioms, with Mixture Continuity.
* `exists_aaTieRep`: for all `v` and `μ` there is such a `ρ`.
* `AATieRep.aaRep`: it is an Anscombe-Aumann representation modulo ties.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z : Type*} [Fintype S]

/-! ### Measurability of the set of best acts -/

theorem mem_maximizers_iff {v : Z → ℝ} {q : beliefSet S} {A : Finset (Act S Z)} {f : Act S Z} :
    f ∈ maximizers (aaValue v q) A ↔ f ∈ A ∧ q ∈ bestBeliefs v A f := mem_maximizers

/-- A function of the sets of best acts in two menus is a measurable function of the belief. -/
theorem measurable_maximizers₂ (v : Z → ℝ) (A B : Finset (Act S Z))
    (h : Finset (Act S Z) → Finset (Act S Z) → ℝ) : Measurable fun q : beliefSet S =>
      h (maximizers (aaValue v q) A) (maximizers (aaValue v q) B) := by
  classical
  let F : beliefSet S → (A → Prop) × (B → Prop) := fun q =>
    (fun f => q ∈ bestBeliefs v A f, fun f => q ∈ bestBeliefs v B f)
  have hF : Measurable F := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun f => ?_) (measurable_pi_iff.2 fun f => ?_)
    exacts [(isClosed_bestBeliefs v A f).measurableSet.mem,
      (isClosed_bestBeliefs v B f).measurableSet.mem]
  let G : (A → Prop) × (B → Prop) → ℝ := fun P =>
    h ((A.attach.filter fun f => P.1 f).map (Function.Embedding.subtype _))
      ((B.attach.filter fun f => P.2 f).map (Function.Embedding.subtype _))
  have e : ∀ (C : Finset (Act S Z)) (q : beliefSet S),
      maximizers (aaValue v q) C = (C.attach.filter fun f => q ∈ bestBeliefs v C f.1).map
        (Function.Embedding.subtype _) := by
    intro C q
    ext f
    simp [mem_maximizers_iff, and_comm]
  have hG : (fun q : beliefSet S => h (maximizers (aaValue v q) A) (maximizers (aaValue v q) B)) =
      G ∘ F := by
    funext q
    simp only [G, F, Function.comp_apply, ← e]
  rw [hG]
  exact (measurable_of_countable G).comp hF

theorem measurable_maximizers (v : Z → ℝ) (A : Finset (Act S Z)) (h : Finset (Act S Z) → ℝ) :
    Measurable fun q : beliefSet S => h (maximizers (aaValue v q) A) :=
  measurable_maximizers₂ v A A fun C _ => h C

/-- The choice probabilities of the tie-breaker among the best acts are integrable. -/
theorem integrable_tie (v : Z → ℝ) (μ : Measure (beliefSet S)) [IsFiniteMeasure μ]
    (τ : SCF (Act S Z)) (A : Finset (Act S Z)) (f : Act S Z) :
    Integrable (fun q : beliefSet S => τ.P (maximizers (aaValue v q) A) f) μ := by
  refine Integrable.of_bound (measurable_maximizers v A fun C => τ.P C f).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (τ.nonneg _ _)]
  by_cases h : f ∈ maximizers (aaValue v q) A
  · exact actProb_le_one τ h
  · rw [τ.eq_zero _ _ h]
    exact zero_le_one

/-! ### Maximizers and mixtures -/

/-- The best acts in a mixture of two menus are the mixtures of best acts. -/
theorem maximizers_mixActMenus (v : Z → ℝ) (q : S → ℝ) (a : unitInterval) {A B : Finset (Act S Z)}
    (hA : A.Nonempty) (hB : B.Nonempty) : maximizers (aaValue v q) (mixActMenus a A B) =
      mixActMenus a (maximizers (aaValue v q) A) (maximizers (aaValue v q) B) := by
  have ha : (0 : ℝ) ≤ a := a.2.1
  have hb : (0 : ℝ) ≤ 1 - a := sub_nonneg.2 a.2.2
  obtain ⟨f₀, hf₀⟩ := maximizers_nonempty (aaValue v q) hA
  obtain ⟨g₀, hg₀⟩ := maximizers_nonempty (aaValue v q) hB
  have hf₀' := mem_maximizers.1 hf₀
  have hg₀' := mem_maximizers.1 hg₀
  ext h
  constructor
  · intro hh
    obtain ⟨hh, hmax⟩ := mem_maximizers.1 hh
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_mixActMenus.1 hh
    have h1 := hmax _ (mixAct_mem a hf₀'.1 hg₀'.1)
    rw [claim_5_3_linear, claim_5_3_linear] at h1
    have h2 := mul_le_mul_of_nonneg_left (hf₀'.2 f hf) ha
    have h3 := mul_le_mul_of_nonneg_left (hg₀'.2 g hg) hb
    -- a component with weight zero may be replaced
    have hf' : ∃ f' ∈ maximizers (aaValue v q) A, ∀ g : Act S Z, mixAct a f' g = mixAct a f g := by
      rcases ha.eq_or_lt with h0 | h0
      · refine ⟨f₀, hf₀, fun g => ?_⟩
        rw [show a = 0 from Subtype.ext h0.symm, mixAct_zero, mixAct_zero]
      · refine ⟨f, mem_maximizers.2 ⟨hf, fun k hk => (hf₀'.2 k hk).trans ?_⟩, fun _ => rfl⟩
        exact le_of_mul_le_mul_left (by linarith) h0
    have hg' : ∃ g' ∈ maximizers (aaValue v q) B, ∀ f : Act S Z, mixAct a f g' = mixAct a f g := by
      rcases hb.eq_or_lt with h0 | h0
      · refine ⟨g₀, hg₀, fun g => ?_⟩
        rw [show a = 1 from Subtype.ext (by change (a : ℝ) = 1; linarith), mixAct_one, mixAct_one]
      · refine ⟨g, mem_maximizers.2 ⟨hg, fun k hk => (hg₀'.2 k hk).trans ?_⟩, fun _ => rfl⟩
        exact le_of_mul_le_mul_left (by linarith) h0
    obtain ⟨f', hf'A, hf'⟩ := hf'
    obtain ⟨g', hg'B, hg'⟩ := hg'
    rw [← hf', ← hg']
    exact mixAct_mem a hf'A hg'B
  · intro hh
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_mixActMenus.1 hh
    obtain ⟨hf, h2⟩ := mem_maximizers.1 hf
    obtain ⟨hg, h3⟩ := mem_maximizers.1 hg
    refine mem_maximizers.2 ⟨mixAct_mem a hf hg, fun k hk => ?_⟩
    obtain ⟨f', hf', g', hg', rfl⟩ := mem_mixActMenus.1 hk
    rw [claim_5_3_linear, claim_5_3_linear]
    exact add_le_add (mul_le_mul_of_nonneg_left (h2 f' hf') ha)
      (mul_le_mul_of_nonneg_left (h3 g' hg') hb)

omit [Fintype S] in
theorem maximizers_singleton_act (w : Act S Z → ℝ) (h : Act S Z) : maximizers w {h} = {h} := by
  ext g
  rw [mem_maximizers]
  exact ⟨fun h => h.1, fun h => ⟨h, fun k hk => by
    rw [Finset.mem_singleton.1 h, Finset.mem_singleton.1 hk]⟩⟩

omit [Fintype S] in
/-- Regularity of the procedure for one belief. -/
theorem maximizers_act_regular {τ : SCF (Act S Z)} (hτ : Regularity τ) (w : Act S Z → ℝ)
    {A B : Finset (Act S Z)} (hAB : A ⊆ B) {f : Act S Z} (hf : f ∈ A) :
    τ.P (maximizers w B) f ≤ τ.P (maximizers w A) f := by
  by_cases h : f ∈ maximizers w B
  · have hfA : f ∈ maximizers w A :=
      mem_maximizers.2 ⟨hf, fun g hg => (mem_maximizers.1 h).2 g (hAB hg)⟩
    refine hτ _ _ (fun g hg => mem_maximizers.2 ⟨hAB (mem_maximizers.1 hg).1, fun k hk => ?_⟩) f hfA
    exact ((mem_maximizers.1 h).2 k hk).trans ((mem_maximizers.1 hg).2 f hf)
  · rw [τ.eq_zero _ _ h]
    exact τ.nonneg _ _

/-- The best acts in a menu of constant acts do not depend on the belief. -/
theorem maximizers_constant (v : Z → ℝ) {A : Finset (Act S Z)}
    (hA : ∀ f ∈ A, ∃ p, f = constAct S p) (q q' : beliefSet S) :
    maximizers (aaValue v q) A = maximizers (aaValue v q') A := by
  have h : ∀ f ∈ A, aaValue v q f = aaValue v q' f := fun f hf => by
    obtain ⟨p, rfl⟩ := hA f hf
    rw [aaValue_const v q.2.2, aaValue_const v q'.2.2]
  ext f
  rw [mem_maximizers, mem_maximizers]
  refine and_congr_right fun hf => forall₂_congr fun g hg => ?_
  rw [h f hf, h g hg]

/-! ### Representations with a tie-breaker -/

variable [Fintype Z]

/-- **Anscombe-Aumann representation with a tie-breaker**, our precise version of Definition 5.15
(Strzalecki, p. 76): the posterior `q` has the law `μ`, the agent maximizes `E_q v(f)`, and the
tie-breaker `τ` chooses among the best acts. The utility `v` is not constant. -/
structure AATieRep (v : Z → ℝ) (μ : Measure (beliefSet S)) (τ ρ : SCF (Act S Z)) : Prop where
  prob : IsProbabilityMeasure μ
  nonconst : ∃ x y, v x < v y
  tie : IsTieBreaker v τ
  eq : ∀ A : Finset (Act S Z), ∀ f ∈ A,
    ρ.P A f = ∫ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f ∂μ

/-- **Existence**: every nonconstant utility, distribution over posteriors and tie-breaker define a
stochastic choice function. -/
theorem exists_aaTieRep_of_tie {v : Z → ℝ} (hv : ∃ x y, v x < v y) (μ : Measure (beliefSet S))
    [hμ : IsProbabilityMeasure μ] {τ : SCF (Act S Z)} (hτ : IsTieBreaker v τ) :
    ∃ ρ : SCF (Act S Z), AATieRep v μ τ ρ := by
  refine ⟨⟨fun A f => ∫ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f ∂μ,
    fun A f => integral_nonneg fun q => τ.nonneg _ _, fun A f hf => ?_, fun A hA => ?_⟩,
    hμ, hv, hτ, fun _ _ _ => rfl⟩
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
    exact τ.eq_zero _ _ fun h => hf (mem_maximizers.1 h).1
  · rw [← integral_finsetSum _ fun f _ => integrable_tie v μ τ A f]
    have h1 : ∀ q : beliefSet S, ∑ f ∈ A, τ.P (maximizers (aaValue v q) A) f = 1 := fun q => by
      rw [← τ.sum_eq_one _ (maximizers_nonempty (aaValue v q) hA)]
      exact (Finset.sum_subset (fun f hf => (mem_maximizers.1 hf).1)
        fun f _ hf => τ.eq_zero _ _ hf).symm
    simp only [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- For all `v` and `μ` there are a tie-breaker and a stochastic choice function with the
representation `(v, μ)`. -/
theorem exists_aaTieRep {v : Z → ℝ} (hv : ∃ x y, v x < v y) (μ : Measure (beliefSet S))
    [hμ : IsProbabilityMeasure μ] : ∃ τ ρ : SCF (Act S Z), AATieRep v μ τ ρ := by
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    obtain ⟨q⟩ := μ.nonempty_of_neZero
    simpa using q.2.2
  obtain ⟨τ, hτ⟩ := exists_tieBreaker (S := S) v
  exact ⟨τ, exists_aaTieRep_of_tie hv μ hτ⟩

variable {v : Z → ℝ} {μ : Measure (beliefSet S)} {τ ρ : SCF (Act S Z)}

/-- **A representation with a tie-breaker is a representation modulo ties.** -/
theorem AATieRep.aaRep (h : AATieRep v μ τ ρ) : AARep v μ ρ := by
  have := h.prob
  refine ⟨h.prob, h.nonconst, fun A f hf => ?_, fun A f hf => ?_⟩
  · rw [h.eq A f hf, ← integral_indicator_one (isOpen_uniqueBestBeliefs v A f).measurableSet]
    refine integral_mono ((integrable_const 1).indicator
      (isOpen_uniqueBestBeliefs v A f).measurableSet) (integrable_tie v μ τ A f) fun q => ?_
    by_cases hq : q ∈ uniqueBestBeliefs v A f
    · have e : maximizers (aaValue v q) A = {f} := by
        ext g
        rw [mem_maximizers_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hg, h2⟩
          by_contra hne
          exact absurd (h2 f hf) (not_le.2 (hq g hg hne))
        · rintro rfl
          exact ⟨hf, uniqueBest_subset v A g hq⟩
      have h1 := τ.sum_eq_one {f} ⟨f, Finset.mem_singleton_self f⟩
      rw [Finset.sum_singleton] at h1
      simp only [Set.indicator_of_mem hq, e, h1, Pi.one_apply, le_refl]
    · simp only [Set.indicator_of_notMem hq]
      exact τ.nonneg _ _
  · rw [h.eq A f hf, ← integral_indicator_one (isClosed_bestBeliefs v A f).measurableSet]
    refine integral_mono (integrable_tie v μ τ A f) ((integrable_const 1).indicator
      (isClosed_bestBeliefs v A f).measurableSet) fun q => ?_
    by_cases hq : q ∈ bestBeliefs v A f
    · simp only [Set.indicator_of_mem hq, Pi.one_apply]
      exact actProb_le_one τ (mem_maximizers_iff.2 ⟨hf, hq⟩)
    · simp only [Set.indicator_of_notMem hq]
      exact (τ.eq_zero _ _ fun h => hq (mem_maximizers_iff.1 h).2).le

theorem AATieRep.regularity (h : AATieRep v μ τ ρ) : Regularity ρ := by
  have := h.prob
  intro A B hAB f hf
  rw [h.eq A f hf, h.eq B f (hAB hf)]
  exact integral_mono (integrable_tie v μ τ B f) (integrable_tie v μ τ A f) fun q =>
    maximizers_act_regular h.tie.axioms.regularity _ hAB hf

theorem AATieRep.linearity (h : AATieRep v μ τ ρ) : ActLinearity ρ := by
  intro a h0 h1 A f hf k
  have hk := Finset.mem_singleton_self k
  rw [h.eq A f hf, h.eq _ _ (mixAct_mem a hf hk)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [maximizers_mixActMenus v q a ⟨f, hf⟩ ⟨k, hk⟩, maximizers_singleton_act]
  by_cases hfM : f ∈ maximizers (aaValue v q) A
  · exact h.tie.axioms.linearity a h0 h1 _ f hfM k
  · rw [τ.eq_zero _ _ hfM, τ.eq_zero _ _ fun h' => hfM ?_]
    obtain ⟨g, hg, k', hk', e⟩ := mem_mixActMenus.1 h'
    rw [Finset.mem_singleton.1 hk'] at e
    rwa [← mixAct_left_injective h0 e]

theorem AATieRep.extremeness (h : AATieRep v μ τ ρ) : ActExtremeness ρ := by
  refine (actExtremeness_iff ρ).2 fun A f hf hne => ?_
  have key : ∀ q : S → ℝ, τ.P (maximizers (aaValue v q) A) f = 0 := fun q => by
    by_cases hfM : f ∈ maximizers (aaValue v q) A
    · exact (actExtremeness_iff τ).1 h.tie.axioms.extremeness _ f hfM
        (not_isExtremeAct_maximizers v q hfM hne)
    · exact τ.eq_zero _ _ hfM
  rw [h.eq A f hf]
  simp only [key, integral_zero]

/-- The expected value of a function of the chosen act is an integral over the beliefs. -/
theorem AATieRep.actExpect_eq (h : AATieRep v μ τ ρ) (A : Finset (Act S Z))
    (φ : (S → ProbVector Z) → ℝ) : actExpect ρ A φ =
      ∫ q : beliefSet S, actExpect τ (maximizers (aaValue v q) A) φ ∂μ := by
  have := h.prob
  have h1 : ∀ q : beliefSet S, actExpect τ (maximizers (aaValue v q) A) φ =
      ∑ f ∈ A, τ.P (maximizers (aaValue v q) A) f * φ (actPoint f) := fun q =>
    Finset.sum_subset (fun f hf => (mem_maximizers.1 hf).1)
      fun f _ hf => by rw [τ.eq_zero _ _ hf, zero_mul]
  simp only [h1]
  rw [integral_finsetSum _ fun f _ => (integrable_tie v μ τ A f).mul_const _]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [h.eq A f hf, integral_mul_const]

omit [Fintype S] in
theorem abs_actExpect_le (ρ : SCF (Act S Z)) {A : Finset (Act S Z)} (hA : A.Nonempty)
    {φ : (S → ProbVector Z) → ℝ} {C : ℝ} (hC : ∀ x, |φ x| ≤ C) : |actExpect ρ A φ| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ f ∈ A, |ρ.P A f * φ (actPoint f)| ≤ ρ.P A f * C := fun f _ => by
    rw [abs_mul, abs_of_nonneg (ρ.nonneg A f)]
    exact mul_le_mul_of_nonneg_left (hC _) (ρ.nonneg A f)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ρ.sum_eq_one A hA, one_mul]

omit [Fintype S] in
/-- Continuous functions of an act are bounded. -/
theorem exists_abs_le {φ : (S → ProbVector Z) → ℝ} (hφ : Continuous φ) :
    ∃ C, ∀ x, |φ x| ≤ C := by
  have := compactSpace_probVector (Z := Z)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨C, fun x => hC x (Set.mem_univ x)⟩

theorem AATieRep.mixtureContinuity (h : AATieRep v μ τ ρ) : ActMixtureContinuity ρ := by
  have := h.prob
  intro A B hA hB φ hφ
  obtain ⟨C, hC⟩ := exists_abs_le hφ
  simp only [h.actExpect_eq, maximizers_mixActMenus v _ _ hA hB]
  refine continuous_of_dominated (bound := fun _ => C) (fun a => ?_)
    (fun a => Filter.Eventually.of_forall fun q => ?_) (integrable_const C)
    (Filter.Eventually.of_forall fun q => ?_)
  · exact (measurable_maximizers₂ v A B fun A' B' =>
      actExpect τ (mixActMenus a A' B') φ).aestronglyMeasurable
  · exact abs_actExpect_le τ (mixActMenus_nonempty a (maximizers_nonempty _ hA)
      (maximizers_nonempty _ hB)) hC
  · exact h.tie.axioms.mixtureContinuity _ _ (maximizers_nonempty _ hA)
      (maximizers_nonempty _ hB) φ hφ

/-- On menus of constant acts the choice is the one of the tie-breaker among the best acts, whatever
the belief. -/
theorem AATieRep.constant_eq (h : AATieRep v μ τ ρ) {A : Finset (Act S Z)}
    (hA : ∀ f ∈ A, ∃ p, f = constAct S p) {f : Act S Z} (hf : f ∈ A) (q : beliefSet S) :
    ρ.P A f = τ.P (maximizers (aaValue v q) A) f := by
  have := h.prob
  rw [h.eq A f hf]
  simp only [maximizers_constant v hA _ q, integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem AATieRep.tastes (h : AATieRep v μ τ ρ) : DeterministicTastes ρ := by
  have := h.prob
  intro A hA hc
  obtain ⟨q⟩ := μ.nonempty_of_neZero
  obtain ⟨f, hf, h1⟩ := h.tie.axioms.tastes _ (maximizers_nonempty (aaValue v q) hA)
    fun f hf => hc f (mem_maximizers.1 hf).1
  have hfA := (mem_maximizers.1 hf).1
  exact ⟨f, hfA, by rw [h.constant_eq hc hfA q, h1]⟩

omit [Fintype S] [Fintype Z] in
theorem constMenu_const (A : Finset (Act S Z)) (s : S) : ∀ f ∈ constMenu A s,
    ∃ p, f = constAct S p := fun f hf => by
  obtain ⟨g, -, rfl⟩ := mem_constMenu.1 hf
  exact ⟨_, rfl⟩

theorem AATieRep.dominance (h : AATieRep v μ τ ρ) : StateDominance ρ := by
  classical
  have := h.prob
  intro A f hf hs
  have key : ∀ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f = 1 := by
    intro q
    have h1 : ∀ s, τ.P (maximizers (aaValue v q) (constMenu A s)) (constAct S (f s)) = 1 :=
      fun s => by rw [← h.constant_eq (constMenu_const A s) (constMenu_mem hf s) q, hs s]
    have h2 : ∀ s, constAct S (f s) ∈ maximizers (aaValue v q) (constMenu A s) := fun s => by
      by_contra hn
      have h4 := h1 s
      rw [τ.eq_zero _ _ hn] at h4
      exact zero_ne_one h4
    have h3 : ∀ s, ∀ g ∈ A, EU v (g s) ≤ EU v (f s) := fun s g hg => by
      have := (mem_maximizers.1 (h2 s)).2 _ (constMenu_mem hg s)
      rwa [aaValue_const v q.2.2, aaValue_const v q.2.2] at this
    have hfM : f ∈ maximizers (aaValue v q) A :=
      mem_maximizers.2 ⟨hf, fun g hg => aaValue_mono v q.2.1 fun s => h3 s g hg⟩
    refine h.tie.axioms.dominance _ f hfM fun s => ?_
    refine prob_eq_one_of_zero τ (constMenu_mem hfM s) fun k hk hne => ?_
    obtain ⟨g, hg, rfl⟩ := mem_constMenu.1 hk
    have hgA := (mem_maximizers.1 hg).1
    rcases (h3 s g hgA).lt_or_eq with hlt | he
    · exact h.tie.respects _ _ hlt _ (constMenu_mem hfM s) (constMenu_mem hg s)
    · -- both are best among the constant acts, and the tie-breaker chooses `f(s)`
      have hgD : constAct S (g s) ∈ maximizers (aaValue v q) (constMenu A s) := by
        refine mem_maximizers.2 ⟨constMenu_mem hgA s, fun k' hk' => ?_⟩
        refine ((mem_maximizers.1 (h2 s)).2 k' hk').trans (le_of_eq ?_)
        rw [aaValue_const v q.2.2, aaValue_const v q.2.2, he]
      have hx : constAct S (f s) ∈ ({constAct S (f s), constAct S (g s)} : Finset (Act S Z)) := by
        simp
      have hy : constAct S (g s) ∈ ({constAct S (f s), constAct S (g s)} : Finset (Act S Z)) := by
        simp
      have h4 : τ.P {constAct S (f s), constAct S (g s)} (constAct S (f s)) = 1 := by
        refine le_antisymm (actProb_le_one τ hx) ?_
        rw [← h1 s]
        refine h.tie.axioms.regularity _ _ (fun k' hk' => ?_) _ hx
        rcases Finset.mem_insert.1 hk' with rfl | hk'
        exacts [h2 s, Finset.mem_singleton.1 hk' ▸ hgD]
      refine le_antisymm ?_ (τ.nonneg _ _)
      rw [← prob_eq_zero_of_one τ hx hy hne h4]
      refine h.tie.axioms.regularity _ _ (fun k' hk' => ?_) _ hy
      rcases Finset.mem_insert.1 hk' with rfl | hk'
      exacts [constMenu_mem hfM s, Finset.mem_singleton.1 hk' ▸ constMenu_mem hg s]
  rw [h.eq A f hf]
  simp only [key, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- **Theorem 5.18, necessity of the axioms** (Strzalecki, p. 76), with our convention on ties: a
stochastic choice function with an Anscombe-Aumann representation with a tie-breaker satisfies
Regularity, Linearity, Extremeness, Mixture Continuity, Axiom 5.16 and Axiom 5.17. -/
theorem theorem_5_18_necessity (h : AATieRep v μ τ ρ) : LuAxioms ρ :=
  ⟨h.regularity, h.linearity, h.extremeness, h.mixtureContinuity, h.dominance, h.tastes⟩

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Uniqueness of the utility and of the distribution over posteriors

Strzalecki, *Stochastic Choice Theory*, Theorem 5.18 (p. 76), uniqueness: the distribution `μ` over
posteriors is unique and the utility `v` is cardinally unique (`theorem_5_18_unique`). The proof
only uses the representation modulo ties, so the result holds for every way of breaking ties, also
if the two representations break ties differently.

Constant acts identify `v`. Binary menus of acts identify the law of every linear functional of the
posterior, because an act can have any vector of utilities in the unit cube. These laws identify
`μ`, by the theorem of Cramér and Wold.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z : Type*} [Fintype S]

/-! ### The set of beliefs -/

theorem isClosed_beliefSet : IsClosed (beliefSet S) := by
  have h : beliefSet S = (⋂ s, {q : S → ℝ | 0 ≤ q s}) ∩ {q | ∑ s, q s = 1} := by
    ext q
    simp [beliefSet]
  rw [h]
  exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
    (isClosed_eq (continuous_finsetSum _ fun s _ => continuous_apply s) continuous_const)

theorem isCompact_beliefSet : IsCompact (beliefSet S) := by
  refine (isCompact_univ_pi fun _ : S => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    isClosed_beliefSet fun q hq s _ => ⟨hq.1 s, beliefSet_le_one hq s⟩

theorem compactSpace_beliefSet : CompactSpace (beliefSet S) :=
  isCompact_iff_compactSpace.1 isCompact_beliefSet

/-! ### Acts with given utilities -/

/-- The lottery that gives `y` with probability `t` and `x` otherwise. -/
noncomputable def binaryLottery (x y : Z) (t : unitInterval) : Lottery Z :=
  mix t (pointMass y) (pointMass x)

theorem EU_binaryLottery (v : Z → ℝ) (x y : Z) (t : unitInterval) :
    EU v (binaryLottery x y t) = v x + t * (v y - v x) := by
  rw [binaryLottery, EU_mix, EU_pointMass, EU_pointMass]
  ring

theorem aaValue_binary (v : Z → ℝ) (x y : Z) (t : S → unitInterval) {q : S → ℝ}
    (hq : q ∈ beliefSet S) : aaValue v q (fun s => binaryLottery x y (t s)) =
      v x + (∑ s, q s * t s) * (v y - v x) := by
  simp only [aaValue, EU_binaryLottery, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hq.2, one_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

/-- Every half space of beliefs is given by a comparison of two acts. -/
theorem exists_halfspace_acts {v : Z → ℝ} (hv : ∃ x y, v x < v y) (w : S → ℝ) (c : ℝ) :
    ∃ f g : Act S Z, ∃ κ > 0, ∀ q ∈ beliefSet S,
      aaValue v q f - aaValue v q g = κ * (∑ s, q s * w s - c) := by
  obtain ⟨x, y, hxy⟩ := hv
  have hd : 0 < v y - v x := sub_pos.2 hxy
  let K : ℝ := 1 + ∑ s, |w s| + |c|
  have hw : 0 ≤ ∑ s, |w s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  have hK : 0 < K := by have := abs_nonneg c; change 0 < 1 + ∑ s, |w s| + |c|; linarith
  have hu : ∀ r : ℝ, |r| ≤ K → 1 / 2 + r / (2 * K) ∈ unitInterval := by
    intro r hr
    have h1 : |r / (2 * K)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * K), div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    exact ⟨by linarith, by linarith⟩
  have h1 : ∀ s, |w s| ≤ K := fun s => by
    have := Finset.single_le_sum (f := fun s => |w s|) (fun s _ => abs_nonneg _)
      (Finset.mem_univ s)
    have h2 := abs_nonneg c
    change |w s| ≤ 1 + ∑ s, |w s| + |c|
    linarith
  have h2 : |c| ≤ K := by change |c| ≤ 1 + ∑ s, |w s| + |c|; linarith
  refine ⟨fun s => binaryLottery x y ⟨_, hu _ (h1 s)⟩, fun _ => binaryLottery x y ⟨_, hu _ h2⟩,
    (v y - v x) / (2 * K), by positivity, fun q hq => ?_⟩
  rw [aaValue_binary v x y _ hq, aaValue_binary v x y _ hq]
  have e1 : ∑ s, q s * (1 / 2 + w s / (2 * K)) = 1 / 2 + (∑ s, q s * w s) / (2 * K) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hq.2, one_mul, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ s, q s * (1 / 2 + c / (2 * K)) = 1 / 2 + c / (2 * K) := by
    rw [← Finset.sum_mul, hq.2, one_mul]
  simp only [e1, e2]
  field_simp
  ring

/-! ### Uniqueness of the utility -/

/-- The best acts do not change under positive affine transformations of the utility. -/
theorem AARep.affine {v v' : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) {a b : ℝ} (ha : 0 < a) (hv : ∀ z, v' z = a * v z + b) : AARep v' μ ρ := by
  have e : v' = fun z => a * v z + b := funext hv
  have h1 : ∀ (q : beliefSet S) (f : Act S Z), aaValue v' q f = a * aaValue v q f + b :=
    fun q f => by rw [e, aaValue_affine v q.2.2]
  refine ⟨h.prob, ?_, fun A f hf => ?_, fun A f hf => ?_⟩
  · obtain ⟨x, y, hxy⟩ := h.nonconst
    exact ⟨x, y, by rw [hv, hv]; linarith [mul_lt_mul_of_pos_left hxy ha]⟩
  · refine le_trans (le_of_eq ?_) (h.lower A f hf)
    congr 1
    ext q
    simp only [uniqueBestBeliefs, Set.mem_ofPred_eq, h1, add_lt_add_iff_right,
      mul_lt_mul_iff_right₀ ha]
  · refine (h.upper A f hf).trans (le_of_eq ?_)
    congr 1
    ext q
    simp only [bestBeliefs, Set.mem_ofPred_eq, h1, add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- Two utilities that represent the same `ρ` never compare two lotteries in opposite ways. -/
theorem AARep.not_opposite {v v' : Z → ℝ} {μ μ' : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    [Nonempty S] (h : AARep v μ ρ) (h' : AARep v' μ' ρ) {p q : Lottery Z} (hpq : EU v q < EU v p) :
    EU v' q ≤ EU v' p := by
  classical
  by_contra hn
  push Not at hn
  have h1 := h.constant_one hpq
  have h2 := h'.constant_one hn
  rw [Finset.pair_comm] at h2
  have hne : constAct S q ≠ constAct S p := constAct_injective.ne fun e => hpq.ne (by rw [e])
  have h3 := prob_eq_zero_of_one ρ (by simp) (by simp) hne h1
  rw [h2] at h3
  exact one_ne_zero h3

/-- If a nonconstant utility and another one never compare two lotteries in opposite ways, the
second is a nonnegative affine transformation of the first. -/
theorem exists_affine_of_not_opposite {v v' : Z → ℝ} (hv : ∃ x y, v x < v y)
    (h : ∀ p q : Lottery Z, EU v q < EU v p → EU v' q ≤ EU v' p) :
    ∃ a ≥ 0, ∃ b : ℝ, ∀ z, v' z = a * v z + b := by
  obtain ⟨x, y, hxy⟩ := hv
  refine exists_affine_of_monotone fun p q hpq => ?_
  by_contra hn
  push Not at hn
  set C := v' y - v' x with hC
  have hD : 0 < EU v' q - EU v' p := sub_pos.2 hn
  set D := EU v' q - EU v' p with hDd
  have hC0 := abs_nonneg C
  have hT : 0 < |C| + 2 * D := by linarith
  let a : unitInterval := ⟨(|C| + D) / (|C| + 2 * D), by positivity, by
    rw [div_le_one hT]; linarith⟩
  have ha : (a : ℝ) = (|C| + D) / (|C| + 2 * D) := rfl
  have ha1 : 1 - (a : ℝ) = D / (|C| + 2 * D) := by
    rw [ha]
    field_simp
    ring
  have h1 := h (mix a p (pointMass y)) (mix a q (pointMass x)) (by
    rw [EU_mix, EU_mix, EU_pointMass, EU_pointMass]
    have h2 : 0 < 1 - (a : ℝ) := by rw [ha1]; positivity
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hpq a.2.1)
      (mul_lt_mul_of_pos_left hxy h2))
  rw [EU_mix, EU_mix, EU_pointMass, EU_pointMass] at h1
  have h2 : (a : ℝ) * D ≤ (1 - a) * C := by
    rw [hDd, hC]
    linarith
  rw [ha1, ha, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT] at h2
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self C) hD.le, mul_pos hD hD]

/-- **Cardinal uniqueness of the utility** in Theorem 5.18. -/
theorem AARep.utility_unique {v v' : Z → ℝ} {μ μ' : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    [Nonempty S] (h : AARep v μ ρ) (h' : AARep v' μ' ρ) :
    ∃ a > 0, ∃ b : ℝ, ∀ z, v' z = a * v z + b := by
  obtain ⟨a, ha, b, hab⟩ := exists_affine_of_not_opposite h.nonconst fun p q => h.not_opposite h'
  refine ⟨a, lt_of_le_of_ne ha fun e => ?_, b, hab⟩
  obtain ⟨x, y, hxy⟩ := h'.nonconst
  rw [hab, hab, ← e, zero_mul, zero_mul] at hxy
  exact lt_irrefl _ hxy

/-! ### Uniqueness of the distribution -/

/-- Half lines have the same measure if the open one has always at most the measure of the closed
one. -/
theorem measure_Ici_le_of_Ioi {ν ν' : Measure ℝ} [IsFiniteMeasure ν']
    (h : ∀ c, ν (Set.Ioi c) ≤ ν' (Set.Ici c)) (c : ℝ) : ν (Set.Ici c) ≤ ν' (Set.Ici c) := by
  have h1 : ⋂ n : ℕ, Set.Ici (c - 1 / ((n : ℝ) + 1)) = Set.Ici c := by
    ext r
    simp only [Set.mem_iInter, Set.mem_Ici]
    refine ⟨fun hr => ?_, fun hr n => le_trans (sub_le_self c (by positivity)) hr⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [hr n]
  have h2 := tendsto_measure_iInter_atTop (μ := ν')
    (s := fun n : ℕ => Set.Ici (c - 1 / ((n : ℝ) + 1)))
    (fun n => measurableSet_Ici.nullMeasurableSet)
    (fun m n hmn => Set.Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) c))
    ⟨0, measure_ne_top _ _⟩
  rw [h1] at h2
  refine ge_of_tendsto' h2 fun n => le_trans (measure_mono fun r hr => ?_) (h _)
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact lt_of_lt_of_le (sub_lt_self c this) hr

/-- **Laws of linear functionals identify the distribution over beliefs** (Cramér and Wold): it is
enough that open half spaces have at most the probability of closed ones. -/
theorem beliefMeasure_ext {μ μ' : Measure (beliefSet S)} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ (w : S → ℝ) (c : ℝ), μ {q | c < ∑ s, q.1 s * w s} ≤ μ' {q | c ≤ ∑ s, q.1 s * w s})
    (h' : ∀ (w : S → ℝ) (c : ℝ), μ' {q | c < ∑ s, q.1 s * w s} ≤ μ {q | c ≤ ∑ s, q.1 s * w s}) :
    μ = μ' := by
  classical
  have hm : ∀ w : S → ℝ, Measurable fun q : beliefSet S => ∑ s, q.1 s * w s := fun w =>
    Finset.measurable_fun_sum _ fun s _ =>
      ((measurable_pi_apply s).comp measurable_subtype_coe).mul_const _
  have h1 : ∀ w : S → ℝ, μ.map (fun q => ∑ s, q.1 s * w s) =
      μ'.map (fun q => ∑ s, q.1 s * w s) := by
    intro w
    have := Measure.isFiniteMeasure_map μ fun q : beliefSet S => ∑ s, q.1 s * w s
    have := Measure.isFiniteMeasure_map μ' fun q : beliefSet S => ∑ s, q.1 s * w s
    refine Measure.ext_of_Ici _ _ fun c => le_antisymm ?_ ?_
    · refine measure_Ici_le_of_Ioi (fun c => ?_) c
      rw [Measure.map_apply (hm w) measurableSet_Ioi, Measure.map_apply (hm w) measurableSet_Ici]
      exact h w c
    · refine measure_Ici_le_of_Ioi (fun c => ?_) c
      rw [Measure.map_apply (hm w) measurableSet_Ioi, Measure.map_apply (hm w) measurableSet_Ici]
      exact h' w c
  refine (MeasurableEmbedding.subtype_coe isClosed_beliefSet.measurableSet).map_injective ?_
  have := Measure.isFiniteMeasure_map μ (Subtype.val : beliefSet S → S → ℝ)
  have := Measure.isFiniteMeasure_map μ' (Subtype.val : beliefSet S → S → ℝ)
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable measurable_subtype_coe,
    Measure.map_map L.continuous.measurable measurable_subtype_coe]
  have e : (L : (S → ℝ) → ℝ) ∘ (Subtype.val : beliefSet S → S → ℝ) =
      fun q => ∑ s, q.1 s * L (Pi.single s 1) := by
    funext q
    have h2 := (L : (S → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ q.1
    simp only [smul_eq_mul, ContinuousLinearMap.coe_coe] at h2
    rw [Function.comp_apply, h2]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    funext t
    simp [Pi.single_apply, eq_comm]
  rw [e, h1]

/-- A comparison of two acts bounds the probability of a half space of beliefs. -/
theorem AARep.halfspace_le {v : Z → ℝ} {μ μ' : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) (h' : AARep v μ' ρ) (w : S → ℝ) (c : ℝ) :
    μ {q | c < ∑ s, q.1 s * w s} ≤ μ' {q | c ≤ ∑ s, q.1 s * w s} := by
  classical
  have := h.prob
  have := h'.prob
  obtain ⟨f, g, κ, hκ, hfg⟩ := exists_halfspace_acts (S := S) h.nonconst w c
  have hlt : ∀ q : beliefSet S, c < ∑ s, q.1 s * w s → aaValue v q g < aaValue v q f :=
    fun q hq => sub_pos.1 (by rw [hfg q q.2]; exact mul_pos hκ (sub_pos.2 hq))
  have hf : f ∈ ({f, g} : Finset (Act S Z)) := by simp
  have h1 : μ.real {q | c < ∑ s, q.1 s * w s} ≤ μ.real (uniqueBestBeliefs v {f, g} f) := by
    refine measureReal_mono fun q hq k hk hne => ?_
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.1 hk]
      exact hlt q hq
  have h2 : μ'.real (bestBeliefs v {f, g} f) ≤ μ'.real {q | c ≤ ∑ s, q.1 s * w s} := by
    refine measureReal_mono fun q hq => ?_
    have h3 := sub_nonneg.2 (hq g (by simp))
    rw [hfg q q.2] at h3
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 hκ)
  have h3 := (h1.trans (h.lower _ f hf)).trans ((h'.upper _ f hf).trans h2)
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h3

/-- **Theorem 5.18, uniqueness** (Strzalecki, p. 76): the distribution over posteriors `μ` is unique
and the utility `v` is cardinally unique. The hypothesis is our representation modulo ties, so the
uniqueness holds for all conventions on ties. -/
theorem theorem_5_18_unique [Nonempty S] {v v' : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v' μ' ρ) :
    μ' = μ ∧ ∃ a > 0, ∃ b : ℝ, ∀ z, v' z = a * v z + b := by
  have hv := h.utility_unique h'
  refine ⟨?_, hv⟩
  obtain ⟨a, ha, b, hab⟩ := hv
  have h1 := h.affine ha hab
  have := h.prob
  have := h'.prob
  exact beliefMeasure_ext (h'.halfspace_le h1) (h1.halfspace_le h')

/-- The converse of cardinal uniqueness: a positive affine transformation of the utility gives
another representation with the same distribution over posteriors. -/
theorem theorem_5_18_affine {v v' : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) {a b : ℝ} (ha : 0 < a) (hv : ∀ z, v' z = a * v z + b) : AARep v' μ ρ :=
  h.affine ha hv

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# From the axioms to a distribution over posteriors

Strzalecki, *Stochastic Choice Theory*, Theorem 5.18 (p. 76), sufficiency of the axioms, with our
convention on ties: if `ρ` satisfies Regularity, Linearity, Extremeness, Mixture Continuity and
Axioms 5.16 and 5.17, then it has an Anscombe-Aumann representation modulo ties, with a countably
additive distribution over posteriors (`theorem_5_18_sufficiency`).

Lu (2016) is cited in the book for this result; the proof here is our own. By
`claim_5_3_random_linear` the axioms of Gul and Pesendorfer give a finitely additive probability
over state-dependent utilities. On finitely many menus it agrees with a probability with finite
support on the compact set of normalized utilities. A limit point of these probabilities represents
`ρ` modulo ties. Axioms 5.16 and 5.17 force almost all utilities in its support to be of the form
`u_s = a_s v + b_s` with one `v` and with `a_s ≥ 0`, and `a_s / ∑ a_t` is the posterior.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory Filter

universe u w

variable {S : Type u} {Z : Type w} [Fintype S] [Fintype Z]

/-! ### Normalized state-dependent utilities -/

/-- State-dependent utilities that are zero at the prize `z₀` and have norm one. -/
def normUtilities (S : Type*) {Z : Type*} [Fintype S] [Fintype Z] (z₀ : Z) : Set (S → Z → ℝ) :=
  {x | (∀ s, x s z₀ = 0) ∧ ‖x‖ = 1}

theorem compactSpace_normUtilities (z₀ : Z) : CompactSpace (normUtilities S z₀) := by
  refine isCompact_iff_compactSpace.1 ((isCompact_sphere (0 : S → Z → ℝ) 1).of_isClosed_subset ?_
    fun x hx => mem_sphere_zero_iff_norm.2 hx.2)
  have h : normUtilities S z₀ = (⋂ s, {x : S → Z → ℝ | x s z₀ = 0}) ∩ {x | ‖x‖ = 1} := by
    ext x
    simp [normUtilities]
  rw [h]
  exact (isClosed_iInter fun s => isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq continuous_norm continuous_const)

/-- A state-dependent utility that is not constant in some state can be normalized. -/
theorem exists_normalize {z₀ : Z} {x : S → Z → ℝ} (h : ∃ s z, x s z ≠ x s z₀) :
    ∃ y : normUtilities S z₀, ∃ κ > 0, ∀ s z, y.1 s z = κ * (x s z - x s z₀) := by
  let d : S → Z → ℝ := fun s z => x s z - x s z₀
  have hd : 0 < ‖d‖ := norm_pos_iff.2 fun h0 => by
    obtain ⟨s, z, hsz⟩ := h
    exact hsz (sub_eq_zero.1 (congrFun (congrFun h0 s) z))
  refine ⟨⟨‖d‖⁻¹ • d, fun s => ?_, ?_⟩, ‖d‖⁻¹, inv_pos.2 hd, fun s z => rfl⟩
  · change ‖d‖⁻¹ * (x s z₀ - x s z₀) = 0
    rw [sub_self, mul_zero]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne']

omit [Fintype Z] in
theorem sdValue_affine {x y : S → Z → ℝ} {κ : ℝ} {b : S → ℝ}
    (h : ∀ s z, y s z = κ * x s z + b s) (f : Act S Z) :
    sdValue y f = κ * sdValue x f + ∑ s, b s := by
  simp only [sdValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← EU_affine]
  congr 1
  exact funext (h s)

/-- The normalized utilities for which `f` is a best act in `A`. -/
def normBest (z₀ : Z) (A : Finset (Act S Z)) (f : Act S Z) : Set (normUtilities S z₀) :=
  {x | ∀ g ∈ A, sdValue x.1 g ≤ sdValue x.1 f}

theorem continuous_sdValue (z₀ : Z) (f : Act S Z) :
    Continuous fun x : normUtilities S z₀ => sdValue x.1 f := by
  simp only [sdValue, EU_eq_fintype]
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun z _ => ?_
  exact continuous_const.mul
    ((continuous_apply z).comp ((continuous_apply s).comp continuous_subtype_val))

theorem isClosed_normBest (z₀ : Z) (A : Finset (Act S Z)) (f : Act S Z) :
    IsClosed (normBest z₀ A f) := by
  simp only [normBest, Set.ofPred_forall]
  exact isClosed_biInter fun g _ => isClosed_le (continuous_sdValue z₀ g) (continuous_sdValue z₀ f)

theorem isOpen_normUnique (z₀ : Z) (A : Finset (Act S Z)) (f : Act S Z) :
    IsOpen {x : normUtilities S z₀ | ∀ g ∈ A, g ≠ f → sdValue x.1 g < sdValue x.1 f} := by
  have e : {x : normUtilities S z₀ | ∀ g ∈ A, g ≠ f → sdValue x.1 g < sdValue x.1 f} =
      ⋂ g ∈ A, {x : normUtilities S z₀ | g ≠ f → sdValue x.1 g < sdValue x.1 f} := by
    ext q
    simp
  rw [e]
  refine isOpen_biInter_finset fun g _ => ?_
  by_cases h : g = f
  · simp [h]
  · simpa [h] using isOpen_lt (continuous_sdValue z₀ g) (continuous_sdValue z₀ f)

/-! ### Acts that differ in one state -/

open Classical in
/-- The act that gives `p` in the state `s` and `r` in all other states. -/
noncomputable def oneStateAct (s : S) (r p : Lottery Z) : Act S Z :=
  Function.update (constAct S r) s p

omit [Fintype Z] in
theorem sdValue_oneState (x : S → Z → ℝ) (s : S) (r p q : Lottery Z) :
    sdValue x (oneStateAct s r p) - sdValue x (oneStateAct s r q) = EU (x s) p - EU (x s) q := by
  classical
  rw [sdValue, sdValue, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · simp [oneStateAct]
  · intro t _ ht
    simp [oneStateAct, ht]

omit [Fintype S] [Fintype Z] in
theorem oneStateAct_injective (s : S) (r : Lottery Z) : Function.Injective (oneStateAct s r) := by
  classical
  intro p q h
  simpa [oneStateAct] using congrFun h s

omit [Fintype S] in
/-- By Axiom 5.16 a preference between constant acts gives a sure choice between acts that differ in
one state. -/
theorem LuAxioms.oneState [DecidableEq (Act S Z)] {ρ : SCF (Act S Z)} (h : LuAxioms ρ)
    {p q : Lottery Z}
    (hpq : ρ.P {constAct S p, constAct S q} (constAct S p) = 1) (s : S) (r : Lottery Z) :
    ρ.P {oneStateAct s r p, oneStateAct s r q} (oneStateAct s r p) = 1 := by
  refine h.dominance _ _ (by simp) fun t => ?_
  have e : constMenu {oneStateAct s r p, oneStateAct s r q} t =
      {constAct S (oneStateAct s r p t), constAct S (oneStateAct s r q t)} := by
    ext k
    simp [mem_constMenu, eq_comm]
  rw [e]
  by_cases ht : t = s
  · rw [ht]
    simpa [oneStateAct] using hpq
  · have h1 := ρ.sum_eq_one {constAct S r} ⟨_, Finset.mem_singleton_self _⟩
    rw [Finset.sum_singleton] at h1
    simpa [oneStateAct, ht, constAct] using h1

/-! ### Finitely supported probabilities on normalized utilities -/

/-- For finitely many menus there is a probability on normalized utilities that gives `ρ`. -/
theorem exists_normalized_finite [Nonempty S] {z₀ z₁ : Z} (hz : z₁ ≠ z₀) {ρ : SCF (Act S Z)}
    (h : LuAxioms ρ) (F : Finset (Finset (Act S Z) × Act S Z)) :
    ∃ ν : ProbabilityMeasure (normUtilities S z₀), ∀ x ∈ F, x.2 ∈ x.1 →
      (ν : Measure (normUtilities S z₀)) (normBest z₀ x.1 x.2) = ENNReal.ofReal (ρ.P x.1 x.2) := by
  classical
  have : Nonempty Z := ⟨z₀⟩
  obtain ⟨m, hm, hρ⟩ := claim_5_3_random_linear h.regularity h.linearity h.extremeness
    h.mixtureContinuity
  let s₀ : S := Classical.arbitrary S
  let f₀ : Act S Z := oneStateAct s₀ (pointMass z₀) (pointMass z₀)
  let f₁ : Act S Z := oneStateAct s₀ (pointMass z₀) (pointMass z₁)
  have hne : f₀ ≠ f₁ := (oneStateAct_injective s₀ _).ne
    (pointMass_injective.ne hz.symm)
  let B : Finset (Act S Z) := {f₀, f₁}
  have h0B : f₀ ∈ B := by simp [B]
  have h1B : f₁ ∈ B := by simp [B]
  let G : Finset (Set (S → Z → ℝ)) :=
    insert (actEvent B f₀) (insert (actEvent B f₁)
      ((F.filter fun x => x.2 ∈ x.1).image fun x => actEvent x.1 x.2))
  obtain ⟨s, c, hc, hc1, hG⟩ := exists_finite_support hm isSetAlgebra_generateSetAlgebra G
    (fun T hT => by
      simp only [G, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hT
      rcases hT with rfl | rfl | ⟨x, ⟨_, hx⟩, rfl⟩
      exacts [actEvent_mem h0B, actEvent_mem h1B, actEvent_mem hx])
  -- the utilities in the support are not constant
  have hnc : ∀ x ∈ s, c x ≠ 0 → ∃ s z, x s z ≠ x s z₀ := by
    intro x hx hcx
    refine ⟨s₀, z₁, fun e => hcx ?_⟩
    have h1 : ρ.P B f₀ + ρ.P B f₁ = 1 := by
      rw [← ρ.sum_eq_one B ⟨f₀, h0B⟩, Finset.sum_pair hne]
    rw [hρ B f₀ h0B, hρ B f₁ h1B, hG _ (by simp [G]), hG _ (by simp [G]), ← hc1, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    have hd : ∀ y : S → Z → ℝ, sdValue y f₀ - sdValue y f₁ = y s₀ z₀ - y s₀ z₁ := fun y => by
      rw [sdValue_oneState, EU_pointMass, EU_pointMass]
    have hB : ∀ (y : S → Z → ℝ) (f : Act S Z), y ∈ actEvent B f ↔
        sdValue y f₀ ≤ sdValue y f ∧ sdValue y f₁ ≤ sdValue y f := fun y f => by
      simp [actEvent, B]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => ?_).1 h1 x hx
    · have h3 := hd x
      rw [e, sub_self] at h3
      rw [ite_eq_left ((hB x f₀).2 ⟨le_rfl, by linarith⟩),
        ite_eq_left ((hB x f₁).2 ⟨by linarith, le_rfl⟩)] at h2
      linarith
    · have h4 := hc y hy
      rcases le_total (sdValue y f₀) (sdValue y f₁) with h5 | h5
      · rw [ite_eq_left ((hB y f₁).2 ⟨h5, le_rfl⟩)]
        split_ifs <;> linarith
      · rw [ite_eq_left ((hB y f₀).2 ⟨le_rfl, h5⟩)]
        split_ifs <;> linarith
  -- the normalization
  have hN : Nonempty (normUtilities S z₀) := by
    obtain ⟨y, -⟩ := exists_normalize (S := S) (z₀ := z₀) (x := fun _ z => if z = z₀ then 0 else 1)
      ⟨s₀, z₁, by simp [hz]⟩
    exact ⟨y⟩
  have hnorm : ∀ x : S → Z → ℝ, ∃ y : normUtilities S z₀, (∃ s z, x s z ≠ x s z₀) →
      ∃ κ > 0, ∀ s z, y.1 s z = κ * (x s z - x s z₀) := fun x => by
    by_cases hx : ∃ s z, x s z ≠ x s z₀
    · exact (exists_normalize hx).imp fun y hy _ => hy
    · exact ⟨hN.some, fun h' => absurd h' hx⟩
  choose φ hφ using hnorm
  have hiff : ∀ x ∈ s, c x ≠ 0 → ∀ (A : Finset (Act S Z)) (f : Act S Z),
      φ x ∈ normBest z₀ A f ↔ x ∈ actEvent A f := by
    intro x hx hcx A f
    obtain ⟨κ, hκ, hy⟩ := hφ x (hnc x hx hcx)
    have hy' : ∀ s z, (φ x).1 s z = κ * x s z + -(κ * x s z₀) := fun s z => by
      rw [hy]
      ring
    refine forall₂_congr fun g _ => ?_
    rw [sdValue_affine hy', sdValue_affine hy', add_le_add_iff_right, mul_le_mul_iff_right₀ hκ]
  let ν : Measure (normUtilities S z₀) :=
    ∑ x ∈ s, ENNReal.ofReal (c x) • Measure.dirac (φ x)
  have hν : ∀ T : Set (normUtilities S z₀), MeasurableSet T →
      ν T = ENNReal.ofReal (∑ x ∈ s with φ x ∈ T, c x) := by
    intro T hT
    rw [Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun x hx => by
      split_ifs
      exacts [hc x hx, le_rfl]]
    simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Measure.dirac_apply' _ hT]
    by_cases hx : φ x ∈ T
    · rw [Set.indicator_of_mem hx, ite_eq_left hx, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx, mul_zero, ENNReal.ofReal_zero]
  have hν1 : IsProbabilityMeasure ν := ⟨by
    rw [hν _ MeasurableSet.univ]
    simp [hc1]⟩
  refine ⟨⟨ν, hν1⟩, fun x hx hxA => ?_⟩
  change ν _ = _
  rw [hν _ (isClosed_normBest z₀ x.1 x.2).measurableSet, hρ _ _ hxA, hG (actEvent x.1 x.2) (by
    simp only [G, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
    exact Or.inr (Or.inr ⟨x, ⟨hx, hxA⟩, rfl⟩)), Finset.sum_filter, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hcy : c y = 0
  · simp only [hcy, ite_self]
  · simp only [hiff y hy hcy]

/-! ### The limit -/

/-- **A countably additive random state-dependent utility**, modulo ties: the axioms give a
probability measure on the normalized state-dependent utilities that represents `ρ` modulo ties. -/
theorem exists_normalized_measure [Nonempty S] {z₀ z₁ : Z} (hz : z₁ ≠ z₀) {ρ : SCF (Act S Z)}
    (h : LuAxioms ρ) : ∃ ν : Measure (normUtilities S z₀), IsProbabilityMeasure ν ∧
      ∀ A : Finset (Act S Z), ∀ f ∈ A,
        ν {x | ∀ g ∈ A, g ≠ f → sdValue x.1 g < sdValue x.1 f} ≤ ENNReal.ofReal (ρ.P A f) ∧
        ENNReal.ofReal (ρ.P A f) ≤ ν (normBest z₀ A f) := by
  classical
  have := compactSpace_normUtilities (S := S) z₀
  choose N hN using exists_normalized_finite hz h
  let U : Ultrafilter (Finset (Finset (Act S Z) × Act S Z)) := Ultrafilter.of atTop
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map N) (by simp)
  have hlim : Tendsto N U (nhds ν) := hν
  have hev : ∀ A : Finset (Act S Z), ∀ f ∈ A, ∀ᶠ i in (U : Filter _),
      (N i : Measure (normUtilities S z₀)) (normBest z₀ A f) = ENNReal.ofReal (ρ.P A f) := by
    intro A f hf
    refine (Ultrafilter.of_le (f := atTop)) ?_
    filter_upwards [eventually_ge_atTop {(A, f)}] with i hi
    exact hN i (A, f) (hi (Finset.mem_singleton_self _)) hf
  refine ⟨ν, inferInstance, fun A f hf => ⟨?_, ?_⟩⟩
  · refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
      (isOpen_normUnique z₀ A f)).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hev A f hf] with i hi
    rw [← hi]
    refine measure_mono fun x hx g hg => ?_
    by_cases hgf : g = f
    exacts [hgf ▸ le_rfl, (hx g hg hgf).le]
  · refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
      (isClosed_normBest z₀ A f))
    refine le_limsup_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hev A f hf] with i hi
    exact hi.ge

/-! ### Sufficiency -/

/-- **Theorem 5.18, sufficiency of the axioms** (Strzalecki, p. 76), with our convention on ties:
for finite sets of states and prizes, with at least two prizes, a stochastic choice function over
acts that satisfies Regularity, Linearity, Extremeness, Mixture Continuity and Axioms 5.16 and 5.17
has an Anscombe-Aumann representation modulo ties, with a (countably additive) distribution over
posteriors. -/
theorem theorem_5_18_sufficiency [Nonempty S] [Nontrivial Z] {ρ : SCF (Act S Z)}
    (h : LuAxioms ρ) : ∃ (v : Z → ℝ) (μ : Measure (beliefSet S)), AARep v μ ρ := by
  classical
  obtain ⟨z₁, z₀, hz⟩ := exists_pair_ne Z
  obtain ⟨ν, hν1, hν⟩ := exists_normalized_measure hz h
  -- almost all utilities are monotone in the preference over constant acts
  let T : Set (normUtilities S z₀) := {x | ∀ p q : Lottery Z,
    ρ.P {constAct S p, constAct S q} (constAct S p) = 1 → ∀ s, EU (x.1 s) q ≤ EU (x.1 s) p}
  have hT : ν Tᶜ = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨p, q, hpq, s, hs⟩ := hx
    let f : Act S Z := oneStateAct s p p
    let g : Act S Z := oneStateAct s p q
    have h1 : ρ.P {f, g} f = 1 := h.oneState hpq s p
    refine ⟨(normBest z₀ {f, g} f)ᶜ, mem_nhdsWithin_of_mem_nhds
      ((isClosed_normBest z₀ _ _).isOpen_compl.mem_nhds fun hb => ?_), ?_⟩
    · have h2 := hb g (by simp)
      have h3 := sdValue_oneState x.1 s p p q
      change sdValue x.1 f - sdValue x.1 g = _ at h3
      linarith
    · rw [prob_compl_eq_zero_iff (isClosed_normBest z₀ _ _).measurableSet]
      refine le_antisymm prob_le_one ?_
      have h2 := (hν {f, g} f (by simp)).2
      rwa [h1, ENNReal.ofReal_one] at h2
  have hTae : ∀ᵐ x ∂ν, x ∈ T := by
    rw [ae_iff]
    exact hT
  obtain ⟨x₀, hx₀⟩ := hTae.exists
  -- one of its components is the utility
  have hsome : ∀ x : normUtilities S z₀, ∃ s z, x.1 s z ≠ 0 := by
    intro x
    by_contra hn
    push Not at hn
    have h1 := x.2.2
    rw [show x.1 = 0 from funext fun s => funext (hn s), norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨s₁, z₂, hs₁⟩ := hsome x₀
  let v : Z → ℝ := x₀.1 s₁
  have hv : ∃ x y, v x < v y := by
    have h0 : v z₀ = 0 := x₀.2.1 s₁
    rcases lt_or_gt_of_ne hs₁ with h1 | h1
    exacts [⟨z₂, z₀, h0.symm ▸ h1⟩, ⟨z₀, z₂, h0.symm ▸ h1⟩]
  obtain ⟨a₀, b₀, hab⟩ := id hv
  have hd : 0 < v b₀ - v a₀ := sub_pos.2 hab
  have hpref : ∀ p q : Lottery Z, EU v q < EU v p →
      ρ.P {constAct S p, constAct S q} (constAct S p) = 1 := by
    intro p q hpq
    obtain ⟨f, hf, h1⟩ := h.tastes {constAct S p, constAct S q} ⟨constAct S p, by simp⟩
      fun f hf => by
        rcases Finset.mem_insert.1 hf with rfl | hf
        exacts [⟨p, rfl⟩, ⟨q, Finset.mem_singleton.1 hf⟩]
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact h1
    · rw [Finset.mem_singleton.1 hf, Finset.pair_comm] at h1
      exact absurd (hx₀ q p h1 s₁) (not_le.2 hpq)
  -- the weights of the states
  let α : (S → Z → ℝ) → S → ℝ := fun x s => (x s b₀ - x s a₀) / (v b₀ - v a₀)
  have hα : ∀ x ∈ T, ∀ s, 0 ≤ α x.1 s ∧ ∃ b, ∀ z, x.1 s z = α x.1 s * v z + b := by
    intro x hx s
    obtain ⟨a, ha, b, hb⟩ := exists_affine_of_not_opposite hv fun p q hpq =>
      hx p q (hpref p q hpq) s
    have e : α x.1 s = a := by
      change (x.1 s b₀ - x.1 s a₀) / _ = a
      rw [hb, hb, div_eq_iff hd.ne']
      ring
    rw [e]
    exact ⟨ha, b, hb⟩
  have hαpos : ∀ x ∈ T, 0 < ∑ s, α x.1 s := by
    intro x hx
    obtain ⟨s, z, hsz⟩ := hsome x
    refine Finset.sum_pos' (fun s _ => (hα x hx s).1) ⟨s, Finset.mem_univ s,
      lt_of_le_of_ne (hα x hx s).1 fun e => hsz ?_⟩
    obtain ⟨b, hb⟩ := (hα x hx s).2
    have h1 := hb z₀
    rw [x.2.1 s, ← e, zero_mul, zero_add] at h1
    rw [hb z, ← e, ← h1, zero_mul, zero_add]
  -- the posterior
  obtain ⟨r, hr, hr'⟩ := isClosed_beliefSet.measurableSet.exists_measurable_proj
    ⟨_, (uniform_mem S).1⟩
  let θ : normUtilities S z₀ → S → ℝ := fun x s => α x.1 s / ∑ t, α x.1 t
  have hαm : ∀ s, Measurable fun x : normUtilities S z₀ => α x.1 s := fun s => by
    have h1 : ∀ z, Measurable fun x : normUtilities S z₀ => x.1 s z := fun z =>
      (measurable_pi_apply z).comp ((measurable_pi_apply s).comp measurable_subtype_coe)
    exact ((h1 b₀).sub (h1 a₀)).div_const _
  have hθ : Measurable θ := measurable_pi_iff.2 fun s =>
    (hαm s).div (Finset.measurable_fun_sum _ fun t _ => hαm t)
  have hψ : Measurable fun x => r (θ x) := hr.comp hθ
  have hval : ∀ x ∈ T, ∀ f g : Act S Z, aaValue v (r (θ x)) g ≤ aaValue v (r (θ x)) f ↔
      sdValue x.1 g ≤ sdValue x.1 f := by
    intro x hx f g
    have hS := hαpos x hx
    have h1 : θ x ∈ beliefSet S := ⟨fun s => div_nonneg (hα x hx s).1 hS.le, by
      change ∑ s, α x.1 s / _ = 1
      rw [← Finset.sum_div, div_self hS.ne']⟩
    have h2 : (r (θ x) : S → ℝ) = θ x := congrArg Subtype.val (hr' ⟨θ x, h1⟩)
    choose b hb using fun s => (hα x hx s).2
    have h3 : ∀ k : Act S Z, sdValue x.1 k =
        (∑ s, α x.1 s) * aaValue v (r (θ x)) k + ∑ s, b s := by
      intro k
      rw [h2, sdValue, aaValue, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show x.1 s = fun z => α x.1 s * v z + b s from funext (hb s), EU_affine, ← mul_assoc,
        mul_div_cancel₀ _ hS.ne']
    rw [h3, h3, add_le_add_iff_right, mul_le_mul_iff_right₀ hS]
  have hprob : IsProbabilityMeasure (ν.map fun x => r (θ x)) :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 hν1
  refine ⟨v, ν.map fun x => r (θ x), hprob, hv, fun A f hf => ?_, fun A f hf => ?_⟩
  · refine ENNReal.toReal_le_of_le_ofReal (ρ.nonneg _ _) (le_trans ?_ (hν A f hf).1)
    rw [Measure.map_apply hψ (isOpen_uniqueBestBeliefs v A f).measurableSet]
    refine measure_mono_ae ?_
    filter_upwards [hTae] with x hx hq g hg hne
    exact not_le.1 fun h' => absurd ((hval x hx g f).2 h') (not_le.2 (hq g hg hne))
  · refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ((hν A f hf).2.trans ?_)
    rw [Measure.map_apply hψ (isClosed_bestBeliefs v A f).measurableSet]
    refine measure_mono_ae ?_
    filter_upwards [hTae] with x hx hq g hg
    exact (hval x hx f g).2 (hq g hg)

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Definition 5.15 as printed

Strzalecki, *Stochastic Choice Theory*, Definition 5.15 (p. 76), without a convention on ties.

* As printed, `ρ(f, A) = μ{q : f is a best act in A}`. The probabilities of the acts in a menu add
  up to one, so ties must have probability zero. With at least three prizes two different lotteries
  are indifferent, so **no** stochastic choice function has such a representation
  (`definition_5_15_printed_false`). This is why Lu (2016) and this library need a convention.
* With two prizes there are such representations: `exists_aaRepPrinted`,
  `definition_5_15_instance`.
* A representation as printed is a representation with any tie-breaker (`AARepPrinted.tieRep`), so
  the axioms are necessary; that Axiom 4.16 is also necessary is `AARepPrinted.continuity`.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory Filter

variable {S Z : Type*} [Fintype S] {v : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}

/-! ### Ties have probability zero -/

/-- With a representation as printed, two different acts are indifferent with probability zero. -/
theorem AARepPrinted.tie_null (h : AARepPrinted v μ ρ) {f g : Act S Z} (hfg : f ≠ g) :
    μ {q | aaValue v q f = aaValue v q g} = 0 := by
  classical
  have := h.prob
  have hf : f ∈ ({f, g} : Finset (Act S Z)) := by simp
  have hg : g ∈ ({f, g} : Finset (Act S Z)) := by simp
  have h1 := ρ.sum_eq_one {f, g} ⟨f, hf⟩
  rw [Finset.sum_pair hfg, h.eq _ _ hf, h.eq _ _ hg] at h1
  have h2 := measureReal_union_add_inter (μ := μ) (s := bestBeliefs v {f, g} f)
    (isClosed_bestBeliefs v {f, g} g).measurableSet
  have h3 : bestBeliefs v {f, g} f ∪ bestBeliefs v {f, g} g = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    simp only [bestBeliefs, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, true_and, and_true]
    exact le_total _ _
  rw [h3, probReal_univ, h1, add_eq_left, measureReal_eq_zero_iff] at h2
  refine measure_mono_null (fun q hq => ?_) h2
  have hq' : aaValue v q f = aaValue v q g := hq
  constructor <;> intro k hk <;> rcases Finset.mem_insert.1 hk with rfl | hk
  exacts [le_rfl, (Finset.mem_singleton.1 hk) ▸ hq'.ge, hq'.le,
    (Finset.mem_singleton.1 hk) ▸ le_rfl]

/-- **Definition 5.15 is empty as printed if there are at least three prizes**: no stochastic choice
function over acts satisfies `ρ(f, A) = μ{q : f is a best act in A}` for all menus. Two different
lotteries with the same expected utility give two constant acts that are both chosen with
probability one. -/
theorem definition_5_15_printed_false [Nonempty S] (h3 : ∃ x y z : Z, x ≠ y ∧ y ≠ z ∧ x ≠ z) :
    ¬ ∃ (v : Z → ℝ) (μ : Measure (beliefSet S)) (ρ : SCF (Act S Z)), AARepPrinted v μ ρ := by
  rintro ⟨v, μ, ρ, h⟩
  have := h.prob
  obtain ⟨p, q, hpq, he⟩ := claim_4_3_indifference h3 v
  have h1 := h.tie_null (constAct_injective.ne hpq : constAct S p ≠ constAct S q)
  have h2 : {b : beliefSet S | aaValue v b (constAct S p) = aaValue v b (constAct S q)} =
      Set.univ := Set.eq_univ_of_forall fun b => by
    rw [Set.mem_ofPred_eq, aaValue_const v b.2.2, aaValue_const v b.2.2, he]
  rw [h2, measure_univ] at h1
  exact one_ne_zero h1

/-- A representation modulo ties is a representation as printed if ties have probability zero. -/
theorem AARep.printed (h : AARep v μ ρ)
    (h0 : ∀ f g : Act S Z, f ≠ g → μ {q : beliefSet S | aaValue v q f = aaValue v q g} = 0) :
    AARepPrinted v μ ρ := by
  have := h.prob
  refine ⟨h.prob, fun A f hf => le_antisymm (h.upper A f hf) (le_trans ?_ (h.lower A f hf))⟩
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have h1 : ∀ᵐ q : beliefSet S ∂μ, ∀ g ∈ A, g ≠ f → aaValue v q g ≠ aaValue v q f := by
    refine (ae_ball_iff A.countable_toSet).2 fun g _ => ?_
    by_cases hgf : g = f
    · exact Eventually.of_forall fun q hne => absurd hgf hne
    · have h2 : ∀ᵐ q : beliefSet S ∂μ, aaValue v q g ≠ aaValue v q f := by
        rw [ae_iff]
        simpa using h0 g f hgf
      filter_upwards [h2] with q hq _ using hq
  filter_upwards [h1] with q hq hb g hg hne
  exact lt_of_le_of_ne (hb g hg) (hq g hg hne)

/-- If there are at least two prizes, the utility in a representation as printed is not constant.
-/
theorem AARepPrinted.nonconst [Nonempty S] [Nontrivial Z] (h : AARepPrinted v μ ρ) :
    ∃ x y, v x < v y := by
  by_contra hn
  push Not at hn
  have := h.prob
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  have h1 := h.tie_null (constAct_injective.ne (pointMass_injective.ne hxy) :
    constAct S (pointMass x) ≠ constAct S (pointMass y))
  have h2 : {b : beliefSet S | aaValue v b (constAct S (pointMass x)) =
      aaValue v b (constAct S (pointMass y))} = Set.univ := Set.eq_univ_of_forall fun b => by
    rw [Set.mem_ofPred_eq, aaValue_const v b.2.2, aaValue_const v b.2.2, EU_pointMass, EU_pointMass]
    exact le_antisymm (hn _ _) (hn _ _)
  rw [h2, measure_univ] at h1
  exact one_ne_zero h1

/-- A representation as printed is a representation modulo ties. -/
theorem AARepPrinted.aaRep [Nonempty S] [Nontrivial Z] (h : AARepPrinted v μ ρ) :
    AARep v μ ρ := by
  have := h.prob
  exact ⟨h.prob, h.nonconst, fun A f hf => (h.eq A f hf).symm ▸
    measureReal_mono (uniqueBest_subset v A f), fun A f hf => (h.eq A f hf).le⟩

variable [Fintype Z]

/-- A representation as printed is a representation with any tie-breaker, because ties have
probability zero. -/
theorem AARepPrinted.tieRep [Nonempty S] [Nontrivial Z] (h : AARepPrinted v μ ρ)
    {τ : SCF (Act S Z)} (hτ : IsTieBreaker v τ) : AATieRep v μ τ ρ := by
  have := h.prob
  obtain ⟨ρ', h'⟩ := exists_aaTieRep_of_tie h.nonconst μ hτ
  suffices e : ρ = ρ' by rw [e]; exact h'
  refine SCF.ext_of_mem fun A f hf => ?_
  have h1 : ∀ g ∈ A, ρ'.P A g ≤ ρ.P A g := fun g hg =>
    (h'.aaRep.upper A g hg).trans (h.eq A g hg).ge
  have h2 : ∑ g ∈ A, ρ'.P A g = ∑ g ∈ A, ρ.P A g := by
    rw [ρ.sum_eq_one A ⟨f, hf⟩, ρ'.sum_eq_one A ⟨f, hf⟩]
  exact ((Finset.sum_eq_sum_iff_of_le h1).1 h2 f hf).symm

/-! ### Axiom 4.16 -/

/-- The value of an act is Lipschitz in the probabilities, uniformly in the belief. -/
theorem abs_aaValue_sub_le (v : Z → ℝ) (q : beliefSet S) (f g : Act S Z) :
    |aaValue v q f - aaValue v q g| ≤ (∑ z, |v z|) * dist (actPoint f) (actPoint g) := by
  have h1 : ∀ s, |EU v (f s) - EU v (g s)| ≤ (∑ z, |v z|) * dist (actPoint f) (actPoint g) := by
    intro s
    rw [EU_eq_fintype, EU_eq_fintype, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [← sub_mul, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h2 : dist ((actPoint f s).1 z) ((actPoint g s).1 z) ≤ dist (actPoint f s) (actPoint g s) :=
      dist_le_pi_dist (actPoint f s).1 (actPoint g s).1 z
    exact h2.trans (dist_le_pi_dist (actPoint f) (actPoint g) s)
  rw [aaValue, aaValue, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ s ∈ Finset.univ, |q.1 s * EU v (f s) - q.1 s * EU v (g s)| ≤
      q.1 s * ((∑ z, |v z|) * dist (actPoint f) (actPoint g)) := fun s _ => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (q.2.1 s)]
    exact mul_le_mul_of_nonneg_left (h1 s) (q.2.1 s)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul, q.2.2, one_mul]

/-- The beliefs at which some act in `A` is better than all others by at least `η`. -/
def gapBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (η : ℝ) : Set (beliefSet S) :=
  {q | ∃ f ∈ A, ∀ g ∈ A, g ≠ f → aaValue v q g + η ≤ aaValue v q f}

omit [Fintype Z] in
theorem measurableSet_gapBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (η : ℝ) :
    MeasurableSet (gapBeliefs v A η) := by
  have e : gapBeliefs v A η =
      ⋃ f ∈ A, ⋂ g ∈ A, {q : beliefSet S | g ≠ f → aaValue v q g + η ≤ aaValue v q f} := by
    ext q
    simp [gapBeliefs]
  rw [e]
  refine A.measurableSet_biUnion fun f _ => A.measurableSet_biInter fun g _ => ?_
  by_cases h : g = f
  · simp [h]
  · simpa [h] using (isClosed_le ((continuous_aaValue v g).add continuous_const)
      (continuous_aaValue v f)).measurableSet

omit [Fintype Z] in
/-- If ties have probability zero, the best act is better by a small margin with a probability close
to one. -/
theorem AARepPrinted.exists_gap (h : AARepPrinted v μ ρ) {A : Finset (Act S Z)} (hA : A.Nonempty)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, μ.real (gapBeliefs v A η)ᶜ < ε := by
  have := h.prob
  have h1 : ∀ᵐ q : beliefSet S ∂μ, ∀ f ∈ A, ∀ g ∈ A, g ≠ f → aaValue v q g ≠ aaValue v q f := by
    refine (ae_ball_iff A.countable_toSet).2 fun f _ =>
      (ae_ball_iff A.countable_toSet).2 fun g _ => ?_
    by_cases hgf : g = f
    · exact Eventually.of_forall fun q hne => absurd hgf hne
    · have h2 : ∀ᵐ q : beliefSet S ∂μ, aaValue v q g ≠ aaValue v q f := by
        rw [ae_iff]
        simpa using h.tie_null hgf
      filter_upwards [h2] with q hq _ using hq
  have hanti : Antitone fun n : ℕ => (gapBeliefs v A (1 / ((n : ℝ) + 1)))ᶜ := by
    intro m n hmn
    refine Set.compl_subset_compl.2 fun q hq => ?_
    obtain ⟨f, hf, h2⟩ := hq
    exact ⟨f, hf, fun g hg hne => (add_le_add_right (Nat.one_div_le_one_div hmn) _).trans
      (h2 g hg hne)⟩
  have h2 := tendsto_measure_iInter_atTop (μ := μ)
    (fun n : ℕ => (measurableSet_gapBeliefs v A (1 / ((n : ℝ) + 1))).compl.nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h3 : μ (⋂ n : ℕ, (gapBeliefs v A (1 / ((n : ℝ) + 1)))ᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro q hq hq'
    obtain ⟨f, hf, hmax⟩ := A.exists_max_image (aaValue v q) hA
    have h4 : ∀ g ∈ A, g ≠ f → aaValue v q g < aaValue v q f := fun g hg hne =>
      lt_of_le_of_ne (hmax g hg) (hq' f hf g hg hne)
    have h5 : ∃ η > 0, ∀ g ∈ A, g ≠ f → aaValue v q g + η ≤ aaValue v q f := by
      classical
      rcases (A.erase f).eq_empty_or_nonempty with h6 | h6
      · refine ⟨1, one_pos, fun g hg hne => absurd (Finset.mem_erase.2 ⟨hne, hg⟩) ?_⟩
        rw [h6]
        exact Finset.notMem_empty g
      · obtain ⟨k, hk, hk'⟩ := (A.erase f).exists_max_image (aaValue v q) h6
        obtain ⟨hne, hkA⟩ := Finset.mem_erase.1 hk
        refine ⟨aaValue v q f - aaValue v q k, sub_pos.2 (h4 k hkA hne), fun g hg hg' => ?_⟩
        linarith [hk' g (Finset.mem_erase.2 ⟨hg', hg⟩)]
    obtain ⟨η, hη, h6⟩ := h5
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    exact Set.mem_iInter.1 hq n ⟨f, hf, fun g hg hne => by linarith [h6 g hg hne]⟩
  rw [h3] at h2
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hn

omit [Fintype S] in
/-- An expected value is close to `c` if the function is close to `c` on the acts that are chosen.
-/
theorem abs_actExpect_sub_le (τ : SCF (Act S Z)) {A : Finset (Act S Z)} (hA : A.Nonempty)
    {φ : (S → ProbVector Z) → ℝ} {c ε : ℝ} (h : ∀ f ∈ A, |φ (actPoint f) - c| ≤ ε) :
    |actExpect τ A φ - c| ≤ ε := by
  have h1 : actExpect τ A φ - c = ∑ f ∈ A, τ.P A f * (φ (actPoint f) - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, τ.sum_eq_one A hA, one_mul]
    rfl
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ f ∈ A, |τ.P A f * (φ (actPoint f) - c)| ≤ τ.P A f * ε := fun f hf => by
    rw [abs_mul, abs_of_nonneg (τ.nonneg A f)]
    exact mul_le_mul_of_nonneg_left (h f hf) (τ.nonneg A f)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul, τ.sum_eq_one A hA, one_mul]

/-- **Axiom 4.16 is necessary** for a representation as printed. -/
theorem AARepPrinted.continuity [Nonempty S] [Nontrivial Z] (h : AARepPrinted v μ ρ) :
    ActContinuity ρ := by
  have := h.prob
  have := compactSpace_probVector (Z := Z)
  obtain ⟨τ, hτ⟩ := exists_tieBreaker (S := S) v
  have ht := h.tieRep hτ
  intro A hA φ hφ ε hε
  obtain ⟨C, hC⟩ := exists_abs_le hφ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (actPoint hA.choose))
  obtain ⟨η, hη, hgap⟩ := h.exists_gap hA (ε := ε / (8 * (C + 1))) (by positivity)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hφ) (ε / 4) (by positivity)
  let K : ℝ := ∑ z, |v z|
  have hK : 0 ≤ K := Finset.sum_nonneg fun z _ => abs_nonneg _
  refine ⟨min δ (η / (4 * (K + 1))), lt_min hδ (by positivity), fun B hB h1 h2 => ?_⟩
  have hω : ∀ (q : beliefSet S) (f g : Act S Z),
      dist (actPoint f) (actPoint g) < min δ (η / (4 * (K + 1))) →
        |aaValue v q f - aaValue v q g| < η / 2 := by
    intro q f g hfg
    have h3 := hfg.trans_le (min_le_right _ _)
    refine (abs_aaValue_sub_le v q f g).trans_lt ?_
    calc K * dist (actPoint f) (actPoint g) ≤ (K + 1) * dist (actPoint f) (actPoint g) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (K + 1) * (η / (4 * (K + 1))) := mul_lt_mul_of_pos_left h3 (by linarith)
      _ = η / 4 := by field_simp
      _ < η / 2 := by linarith
  -- pointwise comparison
  have hpt : ∀ q : beliefSet S, |actExpect τ (maximizers (aaValue v q) B) φ -
      actExpect τ (maximizers (aaValue v q) A) φ| ≤
        ε / 4 + (gapBeliefs v A η)ᶜ.indicator (fun _ => 2 * C) q := by
    intro q
    have hMA := maximizers_nonempty (aaValue v q) hA
    have hMB := maximizers_nonempty (aaValue v q) hB
    by_cases hq : q ∈ gapBeliefs v A η
    · rw [Set.indicator_of_notMem (by simpa using hq), add_zero]
      obtain ⟨f, hf, hfg⟩ := hq
      have e : maximizers (aaValue v q) A = {f} := by
        ext g
        rw [mem_maximizers, Finset.mem_singleton]
        constructor
        · rintro ⟨hg, h3⟩
          by_contra hne
          linarith [h3 f hf, hfg g hg hne]
        · rintro rfl
          refine ⟨hf, fun k hk => ?_⟩
          by_cases hkg : k = g
          exacts [hkg ▸ le_rfl, by linarith [hfg k hk hkg]]
      have e' : actExpect τ {f} φ = φ (actPoint f) := by
        have h3 := τ.sum_eq_one {f} ⟨f, Finset.mem_singleton_self f⟩
        rw [Finset.sum_singleton] at h3
        rw [actExpect, Finset.sum_singleton, h3, one_mul]
      rw [e, e']
      refine abs_actExpect_sub_le τ hMB fun k hk => ?_
      obtain ⟨hkB, hkmax⟩ := mem_maximizers.1 hk
      obtain ⟨g, hg, hgk⟩ := h2 k hkB
      obtain ⟨f', hf', hff'⟩ := h1 f hf
      have hgf : g = f := by
        by_contra hne
        have h3 := hfg g hg hne
        have h4 := (abs_lt.1 (hω q g k hgk)).1
        have h5 := (abs_lt.1 (hω q f f' hff')).2
        linarith [hkmax f' hf']
      rw [hgf] at hgk
      have h6 := hu (hgk.trans_le (min_le_left _ _))
      rw [dist_comm, Real.dist_eq] at h6
      exact h6.le
    · rw [Set.indicator_of_mem (by simpa using hq)]
      have h3 := abs_actExpect_le τ hMA hC
      have h4 := abs_actExpect_le τ hMB hC
      refine (abs_sub _ _).trans ?_
      linarith
  have hint : ∀ D : Finset (Act S Z), D.Nonempty →
      Integrable (fun q : beliefSet S => actExpect τ (maximizers (aaValue v q) D) φ) μ :=
    fun D hD => Integrable.of_bound
      (measurable_maximizers v D fun E => actExpect τ E φ).aestronglyMeasurable C
      (Eventually.of_forall fun q => abs_actExpect_le τ (maximizers_nonempty _ hD) hC)
  have hms := (measurableSet_gapBeliefs v A η).compl
  rw [ht.actExpect_eq, ht.actExpect_eq, ← integral_sub (hint B hB) (hint A hA)]
  refine (abs_integral_le_integral_abs).trans_lt ?_
  refine (integral_mono ((hint B hB).sub (hint A hA)).abs ((integrable_const _).add
    ((integrable_const (2 * C)).indicator hms)) hpt).trans_lt ?_
  rw [integral_add' (integrable_const _) ((integrable_const (2 * C)).indicator hms),
    integral_indicator_const _ hms, integral_const, probReal_univ, one_smul, smul_eq_mul]
  have h7 : μ.real (gapBeliefs v A η)ᶜ * (2 * C) ≤ ε / (8 * (C + 1)) * (2 * (C + 1)) :=
    mul_le_mul hgap.le (by linarith) (by linarith) (by positivity)
  have h8 : ε / (8 * (C + 1)) * (2 * (C + 1)) = ε / 4 := by
    field_simp
    ring
  linarith

/-! ### Existence with two prizes -/

omit [Fintype Z] in
/-- **Representations as printed exist with two prizes**: if every prize is `x₀` or `x₁`, the
utility of `x₁` is larger, and `μ` gives probability zero to every set `{q : ∑ s, w(s) q(s) = 0}`
with `w ≠ 0`, then `(v, μ)` represents a stochastic choice function in the sense of Definition
5.15. -/
theorem exists_aaRepPrinted {x₀ x₁ : Z} (hZ : ∀ z, z = x₀ ∨ z = x₁) (hv : v x₀ < v x₁)
    [IsProbabilityMeasure μ] (hμ : ∀ w : S → ℝ, w ≠ 0 → μ {q | ∑ s, q.1 s * w s = 0} = 0) :
    ∃ ρ : SCF (Act S Z), AARepPrinted v μ ρ := by
  classical
  have : Finite Z := Finite.of_surjective (fun b : Bool => if b then x₁ else x₀) fun z => by
    rcases hZ z with rfl | rfl
    exacts [⟨false, by simp⟩, ⟨true, by simp⟩]
  have := Fintype.ofFinite Z
  obtain ⟨τ, ρ, h⟩ := exists_aaTieRep ⟨x₀, x₁, hv⟩ μ
  refine ⟨ρ, h.aaRep.printed fun f g hfg => ?_⟩
  have hne : x₀ ≠ x₁ := fun e => hv.ne (by rw [e])
  have hU : (Finset.univ : Finset Z) = {x₀, x₁} := by
    ext z
    simpa using hZ z
  have hEU : ∀ p : Lottery Z, EU v p = v x₀ + p.weights x₁ * (v x₁ - v x₀) := fun p => by
    have h1 := sum_weights p
    rw [hU, Finset.sum_pair hne] at h1
    rw [EU_eq_fintype, hU, Finset.sum_pair hne]
    linear_combination v x₀ * h1
  have hw : (fun s => EU v (f s) - EU v (g s)) ≠ 0 := fun e => hfg (funext fun s => by
    have h1 := congrFun e s
    simp only [hEU, Pi.zero_apply] at h1
    have h2 : (f s).weights x₁ = (g s).weights x₁ := by
      have h3 : ((f s).weights x₁ - (g s).weights x₁) * (v x₁ - v x₀) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (sub_pos.2 hv).ne')
    refine lottery_ext fun z => ?_
    rcases hZ z with rfl | rfl
    · have h3 := sum_weights (f s)
      have h4 := sum_weights (g s)
      rw [hU, Finset.sum_pair hne] at h3 h4
      linarith
    · exact h2)
  convert hμ _ hw using 2
  ext q
  simp only [Set.mem_ofPred_eq, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  rfl

/-- The belief over two states with probability `t` for `true`. -/
def boolBelief (t : unitInterval) : beliefSet Bool :=
  ⟨fun b => if b then (t : ℝ) else 1 - t, fun b => by
    cases b
    exacts [sub_nonneg.2 t.2.2, t.2.1], by simp⟩

theorem continuous_boolBelief : Continuous boolBelief := by
  refine continuous_induced_rng.2 (continuous_pi fun b => ?_)
  cases b
  · change Continuous fun t : unitInterval => 1 - (t : ℝ)
    fun_prop
  · exact continuous_subtype_val

/-- The distribution of `(t, 1 - t)` for uniform `t` gives probability zero to all hyperplanes. -/
theorem boolBelief_hyperplane (w : Bool → ℝ) (hw : w ≠ 0) :
    (volume.map boolBelief) {q : beliefSet Bool | ∑ s, q.1 s * w s = 0} = 0 := by
  have hc : IsClosed {q : beliefSet Bool | ∑ s, q.1 s * w s = 0} := by
    refine isClosed_eq (continuous_finsetSum _ fun s _ => ?_) continuous_const
    exact ((continuous_apply s).comp continuous_subtype_val).mul continuous_const
  rw [Measure.map_apply continuous_boolBelief.measurable hc.measurableSet]
  refine Set.Subsingleton.measure_zero (fun t ht t' ht' => ?_) _
  have h1 : (t : ℝ) * w true + (1 - t) * w false = 0 := by simpa [boolBelief] using ht
  have h2 : (t' : ℝ) * w true + (1 - t') * w false = 0 := by simpa [boolBelief] using ht'
  by_contra hne
  have h3 : ((t : ℝ) - t') * (w true - w false) = 0 := by linarith
  have h4 : w true = w false := sub_eq_zero.1
    ((mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun e => hne (Subtype.ext e)))
  have h5 : w false = 0 := by rw [h4] at h1; linarith
  exact hw (funext fun b => by cases b <;> simp [h4, h5])

/-- **An instance of Definition 5.15 as printed**: two states, two prizes with utilities `0` and
`1`, and the uniform distribution over the posterior probability of the first state. -/
theorem definition_5_15_instance : ∃ ρ : SCF (Act Bool Bool),
    AARepPrinted (fun z : Bool => if z then 1 else 0) (volume.map boolBelief) ρ := by
  have : IsProbabilityMeasure (volume.map boolBelief) :=
    (Measure.isProbabilityMeasure_map_iff continuous_boolBelief.measurable.aemeasurable).2
      inferInstance
  exact exists_aaRepPrinted (x₀ := false) (x₁ := true) (fun z => by cases z <;> simp) (by simp)
    boolBelief_hyperplane

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 5.18 (Lu)

Strzalecki, *Stochastic Choice Theory*, Theorem 5.18 (p. 76), for finite sets of states and prizes.

* `theorem_5_18_printed` is the statement as printed, with Definition 5.15 as printed: Regularity
  and Axioms 4.14-4.16, 5.16 and 5.17 hold iff there is an Anscombe-Aumann representation. It is
  true, but with three or more prizes both sides are false (`theorem_5_18_printed_empty`), so it
  has content only for two prizes.
* `theorem_5_18` is the version with our convention on ties, which has content for every number of
  prizes: Mixture Continuity (Axiom 4.18) replaces Axiom 4.16, sufficiency gives a representation
  modulo ties, necessity is shown for a tie-breaker, and `μ` and `v` are unique.
* Axioms 5.16 and 5.17 do not follow from the other axioms: `claim_5_3_needs_5_16`,
  `claim_5_3_needs_5_17`.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory Filter

variable {S Z : Type*} [Fintype S] [Fintype Z] {v : Z → ℝ} {μ : Measure (beliefSet S)}
  {ρ : SCF (Act S Z)}

/-! ### Axiom 4.16 excludes ties -/

/-- **Axiom 4.16 makes a representation modulo ties a representation as printed**: a small change
of the acts makes a best act the unique best act, so by continuity a best act is chosen at least
with the probability that it is best. -/
theorem AARep.printed_of_continuity (h : AARep v μ ρ) (hc : ActContinuity ρ) :
    AARepPrinted v μ ρ := by
  classical
  have := h.prob
  refine ⟨h.prob, fun A f hf => le_antisymm (h.upper A f hf) ?_⟩
  obtain ⟨x, y, hxy⟩ := h.nonconst
  -- a test function that is one at `f` and zero at the other acts
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ g ∈ A, g ≠ f → r ≤ dist (actPoint g) (actPoint f) := by
    have h1 : IsClosed (actPoint '' {g : Act S Z | g ∈ A ∧ g ≠ f}) :=
      ((A.finite_toSet.subset fun g hg => hg.1).image _).isClosed
    obtain ⟨r, hr, h2⟩ := Metric.isOpen_iff.1 h1.isOpen_compl (actPoint f) (by
      rintro ⟨g, hg, e⟩
      exact hg.2 (actPoint_injective e))
    exact ⟨r, hr, fun g hg hne => not_lt.1 fun hlt => h2 hlt ⟨g, ⟨hg, hne⟩, rfl⟩⟩
  let φ : (S → ProbVector Z) → ℝ := fun p => max 0 (1 - dist p (actPoint f) / r)
  have hφ : Continuous φ := continuous_const.max
    (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
  have hφA : actExpect ρ A φ = ρ.P A f := by
    rw [actExpect, Finset.sum_eq_single_of_mem f hf fun g hg hne => ?_]
    · simp [φ]
    · have h1 : 1 ≤ dist (actPoint g) (actPoint f) / r := (one_le_div hr).2 (hball g hg hne)
      have h2 : φ (actPoint g) = 0 := max_eq_left (by linarith)
      rw [h2, mul_zero]
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ, hd⟩ := hc A ⟨f, hf⟩ φ hφ (η / 2) (by positivity)
  -- the perturbation
  let P : unitInterval → Act S Z → Act S Z := fun a g =>
    mixAct a g (constAct S (pointMass (if g = f then y else x)))
  have hP : ∀ g, Continuous fun a => dist (actPoint g) (actPoint (P a g)) := fun g =>
    continuous_const.dist (continuous_actPoint_mix g _)
  have hopen : IsOpen {a : unitInterval | ∀ g ∈ A,
      dist (actPoint g) (actPoint (P a g)) < min δ (η / 2 * r)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun g _ => isOpen_lt (hP g) continuous_const
  obtain ⟨a, ha, ha0, ha1⟩ := exists_interior_near_one hopen (by
    intro g _
    rw [show P 1 g = g from mixAct_one g _, dist_self]
    positivity)
  have hfB : P a f ∈ A.image (P a) := Finset.mem_image_of_mem _ hf
  have h1 := hd (A.image (P a)) ⟨_, hfB⟩
    (fun g hg => ⟨_, Finset.mem_image_of_mem _ hg, (ha g hg).trans_le (min_le_left _ _)⟩)
    (fun k hk => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hk
      exact ⟨g, hg, (ha g hg).trans_le (min_le_left _ _)⟩)
  rw [hφA] at h1
  -- the perturbed act is the unique best act
  have h2 : μ.real (bestBeliefs v A f) ≤ ρ.P (A.image (P a)) (P a f) := by
    refine le_trans (measureReal_mono ?_) (h.lower _ _ hfB)
    intro q hq k hk hne
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hk
    have hgf : g ≠ f := fun e => hne (by rw [e])
    simp only [P, hgf, ↓reduceIte, claim_5_3_linear, aaValue_const v q.2.2, EU_pointMass]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hq g hg) ha0.le)
      (mul_lt_mul_of_pos_left hxy (sub_pos.2 ha1))
  have h3 : 1 - η / 2 ≤ φ (actPoint (P a f)) := by
    refine le_max_of_le_right (sub_le_sub_left ?_ 1)
    rw [div_le_iff₀ hr, dist_comm]
    exact ((ha f hf).trans_le (min_le_right _ _)).le
  have h4 : ρ.P (A.image (P a)) (P a f) * φ (actPoint (P a f)) ≤ actExpect ρ (A.image (P a)) φ :=
    Finset.single_le_sum (f := fun k => ρ.P (A.image (P a)) k * φ (actPoint k))
      (fun k _ => mul_nonneg (ρ.nonneg _ _) (le_max_left _ _)) hfB
  have h5 := (abs_lt.1 h1).2
  have h6 := actProb_le_one ρ hfB
  have h7 := ρ.nonneg (A.image (P a)) (P a f)
  have h8 := mul_le_mul_of_nonneg_left h3 h7
  nlinarith

/-! ### One prize -/

omit [Fintype S] [Fintype Z] in
theorem subsingleton_act [Subsingleton Z] : Subsingleton (Act S Z) := by
  have := Fintype.ofFinite Z
  exact ⟨fun f g => funext fun s => lottery_ext fun z => by
    have h : ∀ p : Lottery Z, p.weights z = 1 := fun p => by
      have h1 := sum_weights p
      rwa [Fintype.sum_eq_single z fun y hy => absurd (Subsingleton.elim y z) hy] at h1
    rw [h, h]⟩

omit [Fintype S] [Fintype Z] in
theorem prob_eq_one_of_subsingleton [Subsingleton (Act S Z)] (ρ : SCF (Act S Z))
    {A : Finset (Act S Z)} {f : Act S Z} (hf : f ∈ A) : ρ.P A f = 1 :=
  prob_eq_one_of_zero ρ hf fun g _ hne => absurd (Subsingleton.elim g f) hne

/-- With at most one act all axioms hold. -/
theorem luAxiomsPrinted_of_subsingleton [Subsingleton (Act S Z)] (ρ : SCF (Act S Z)) :
    LuAxiomsPrinted ρ := by
  have h1 := fun (A : Finset (Act S Z)) (f : Act S Z) (hf : f ∈ A) =>
    prob_eq_one_of_subsingleton ρ hf
  have h3 : ∀ (A : Finset (Act S Z)) (f : Act S Z), f ∈ A → IsExtremeAct A f := fun A f hf => by
    have e : {g : Act S Z | g ∈ A ∧ g ≠ f} = ∅ :=
      Set.eq_empty_of_forall_notMem fun g hg => hg.2 (Subsingleton.elim g f)
    refine ⟨hf, ?_⟩
    rw [e, Set.image_empty, convexHull_empty]
    exact Set.notMem_empty _
  refine ⟨fun A B hAB f hf => ?_, fun a _ _ A f hf k => ?_, (actExtremeness_iff ρ).2
    fun A f hf hne => absurd (h3 A f hf) hne, fun A hA φ _ ε hε => ⟨1, one_pos, fun B hB _ _ => ?_⟩,
    fun A f hf _ => h1 A f hf, fun A hA _ => hA.imp fun f hf => ⟨hf, h1 A f hf⟩⟩
  · rw [h1 A f hf, h1 B f (hAB hf)]
  · rw [h1 A f hf, h1 _ _ (mixAct_mem a hf (Finset.mem_singleton_self k))]
  · obtain ⟨f, hf⟩ := id hA
    have h2 : ∀ D : Finset (Act S Z), D.Nonempty →
        actExpect ρ D φ = φ (actPoint f) := fun D hD => by
      have h3 : ∀ g ∈ D, ρ.P D g * φ (actPoint g) = ρ.P D g * φ (actPoint f) := fun g _ => by
        rw [Subsingleton.elim g f]
      rw [actExpect, Finset.sum_congr rfl h3, ← Finset.sum_mul, ρ.sum_eq_one D hD, one_mul]
    rw [h2 B hB, h2 A hA, sub_self, abs_zero]
    exact hε

omit [Fintype Z] in
theorem aaRepPrinted_of_subsingleton [Nonempty S] [Subsingleton (Act S Z)] (v : Z → ℝ)
    (ρ : SCF (Act S Z)) : ∃ μ : Measure (beliefSet S), AARepPrinted v μ ρ := by
  obtain ⟨q⟩ := beliefSet_nonempty (S := S)
  refine ⟨Measure.dirac q, inferInstance, fun A f hf => ?_⟩
  have e : bestBeliefs v A f = Set.univ := Set.eq_univ_of_forall fun q g _ => by
    rw [Subsingleton.elim g f]
  rw [e, probReal_univ, prob_eq_one_of_subsingleton ρ hf]

/-! ### The theorem -/

/-- **Theorem 5.18 as printed** (Strzalecki, p. 76), for finite sets of states and prizes and with
Definition 5.15 as printed: a stochastic choice function over acts satisfies Regularity, Linearity,
Extremeness, Continuity, Axiom 5.16 and Axiom 5.17 iff it has an Anscombe-Aumann representation. See
`theorem_5_18_printed_empty` for what this says with three prizes. -/
theorem theorem_5_18_printed [Nonempty S] (ρ : SCF (Act S Z)) :
    LuAxiomsPrinted ρ ↔ ∃ (v : Z → ℝ) (μ : Measure (beliefSet S)), AARepPrinted v μ ρ := by
  rcases subsingleton_or_nontrivial Z with hZ | hZ
  · have := subsingleton_act (S := S) (Z := Z)
    exact ⟨fun _ => ⟨0, aaRepPrinted_of_subsingleton 0 ρ⟩,
      fun _ => luAxiomsPrinted_of_subsingleton ρ⟩
  · constructor
    · intro h
      obtain ⟨v, μ, h1⟩ := theorem_5_18_sufficiency h.luAxioms
      exact ⟨v, μ, h1.printed_of_continuity h.continuity⟩
    · rintro ⟨v, μ, h⟩
      obtain ⟨τ, hτ⟩ := exists_tieBreaker (S := S) v
      have h1 := theorem_5_18_necessity (h.tieRep hτ)
      exact ⟨h1.regularity, h1.linearity, h1.extremeness, h.continuity, h1.dominance, h1.tastes⟩

omit [Fintype Z] in
/-- **Theorem 5.18 as printed, uniqueness** (Strzalecki, p. 76): if there are at least two prizes,
`μ` is unique and `v` is cardinally unique. -/
theorem theorem_5_18_printed_unique [Nonempty S] [Nontrivial Z] {v' : Z → ℝ}
    {μ' : Measure (beliefSet S)} (h : AARepPrinted v μ ρ) (h' : AARepPrinted v' μ' ρ) :
    μ' = μ ∧ ∃ a > 0, ∃ b : ℝ, ∀ z, v' z = a * v z + b :=
  theorem_5_18_unique h.aaRep h'.aaRep

/-- The axioms as printed are consistent for two prizes: they hold for the choice function of
`definition_5_15_instance`, in which posteriors are random. -/
theorem luAxiomsPrinted_instance : ∃ ρ : SCF (Act Bool Bool), LuAxiomsPrinted ρ ∧
    AARepPrinted (fun z : Bool => if z then 1 else 0) (volume.map boolBelief) ρ := by
  obtain ⟨ρ, h⟩ := definition_5_15_instance
  exact ⟨ρ, (theorem_5_18_printed ρ).2 ⟨_, _, h⟩, h⟩

/-- **With three prizes the axioms in Theorem 5.18 are inconsistent** as printed: Axiom 4.16 with
the other axioms excludes ties, but two different lotteries are always indifferent. -/
theorem theorem_5_18_printed_empty [Nonempty S] (h3 : ∃ x y z : Z, x ≠ y ∧ y ≠ z ∧ x ≠ z)
    (ρ : SCF (Act S Z)) : ¬ LuAxiomsPrinted ρ := fun h => by
  obtain ⟨v, μ, h1⟩ := (theorem_5_18_printed ρ).1 h
  exact definition_5_15_printed_false h3 ⟨v, μ, ρ, h1⟩

/-- **Theorem 5.18** (Strzalecki, p. 76; Lu, 2016), with **our** convention on ties, for finite sets
of states and prizes and at least two prizes.

1. If `ρ` satisfies Regularity, Linearity, Extremeness, Mixture Continuity and Axioms 5.16 and 5.17,
   then it has an Anscombe-Aumann representation modulo ties.
2. Conversely, a representation with a tie-breaker satisfies these axioms and is a representation
   modulo ties, and it exists for every nonconstant utility and every distribution over posteriors.
3. In a representation modulo ties `μ` is unique and `v` is cardinally unique. -/
theorem theorem_5_18 (S Z : Type*) [Fintype S] [Fintype Z] [Nonempty S] [Nontrivial Z] :
    (∀ ρ : SCF (Act S Z), LuAxioms ρ → ∃ (v : Z → ℝ) (μ : Measure (beliefSet S)), AARep v μ ρ) ∧
    (∀ (v : Z → ℝ) (μ : Measure (beliefSet S)) (τ ρ : SCF (Act S Z)), AATieRep v μ τ ρ →
      LuAxioms ρ ∧ AARep v μ ρ) ∧
    (∀ (v : Z → ℝ) (μ : Measure (beliefSet S)), (∃ x y, v x < v y) → IsProbabilityMeasure μ →
      ∃ τ ρ : SCF (Act S Z), AATieRep v μ τ ρ) ∧
    ∀ (v v' : Z → ℝ) (μ μ' : Measure (beliefSet S)) (ρ : SCF (Act S Z)), AARep v μ ρ →
      AARep v' μ' ρ → μ' = μ ∧ ∃ a > 0, ∃ b : ℝ, ∀ z, v' z = a * v z + b :=
  ⟨fun _ h => theorem_5_18_sufficiency h, fun _ _ _ _ h => ⟨theorem_5_18_necessity h, h.aaRep⟩,
    fun _ μ hv _ => exists_aaTieRep hv μ, fun _ _ _ _ _ h h' => theorem_5_18_unique h h'⟩

/-! ### Axioms 5.16 and 5.17 are needed -/

omit [Fintype S] [Fintype Z] in
/-- The average of two stochastic choice functions. -/
noncomputable def averageSCF (ρ τ : SCF (Act S Z)) : SCF (Act S Z) where
  P A f := (ρ.P A f + τ.P A f) / 2
  nonneg A f := by linarith [ρ.nonneg A f, τ.nonneg A f]
  eq_zero A f hf := by rw [ρ.eq_zero A f hf, τ.eq_zero A f hf, add_zero, zero_div]
  sum_eq_one A hA := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ρ.sum_eq_one A hA, τ.sum_eq_one A hA]
    norm_num

omit [Fintype S] in
/-- All axioms but Axiom 5.17 are preserved by averages. -/
theorem averageSCF_axioms {ρ τ : SCF (Act S Z)} (h : LuAxioms ρ) (h' : LuAxioms τ) :
    Regularity (averageSCF ρ τ) ∧ ActLinearity (averageSCF ρ τ) ∧
      ActExtremeness (averageSCF ρ τ) ∧ ActMixtureContinuity (averageSCF ρ τ) ∧
      StateDominance (averageSCF ρ τ) := by
  refine ⟨fun A B hAB f hf => ?_, fun a h0 h1 A f hf k => ?_, (actExtremeness_iff _).2
    fun A f hf hne => ?_, fun A B hA hB φ hφ => ?_, fun A f hf hs => ?_⟩
  · change (_ + _) / 2 ≤ (_ + _) / 2
    linarith [h.regularity A B hAB f hf, h'.regularity A B hAB f hf]
  · change (_ + _) / 2 = (_ + _) / 2
    rw [h.linearity a h0 h1 A f hf k, h'.linearity a h0 h1 A f hf k]
  · change (_ + _) / 2 = _
    rw [(actExtremeness_iff ρ).1 h.extremeness A f hf hne,
      (actExtremeness_iff τ).1 h'.extremeness A f hf hne, add_zero, zero_div]
  · have e : ∀ D : Finset (Act S Z), actExpect (averageSCF ρ τ) D φ =
        (actExpect ρ D φ + actExpect τ D φ) / 2 := fun D => by
      rw [actExpect, actExpect, actExpect, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      change (_ + _) / 2 * _ = _
      ring
    simp only [e]
    exact ((h.mixtureContinuity A B hA hB φ hφ).add
      (h'.mixtureContinuity A B hA hB φ hφ)).div_const 2
  · have h1 : ∀ s, ρ.P (constMenu A s) (constAct S (f s)) = 1 ∧
        τ.P (constMenu A s) (constAct S (f s)) = 1 := fun s => by
      have h2 : (_ + _) / 2 = (1 : ℝ) := hs s
      have h3 := actProb_le_one ρ (constMenu_mem hf s)
      have h4 := actProb_le_one τ (constMenu_mem hf s)
      constructor <;> linarith
    change (_ + _) / 2 = (1 : ℝ)
    rw [h.dominance A f hf fun s => (h1 s).1, h'.dominance A f hf fun s => (h1 s).2]
    norm_num

omit [Fintype S] in
/-- **Axiom 5.17 does not follow from the other axioms** (Strzalecki, p. 76): if the utility is `v`
or `-v` with probability one half each, all other axioms hold, but tastes are random. -/
theorem claim_5_3_needs_5_17 [Finite S] [Nonempty S] [Nontrivial Z] : ∃ ρ : SCF (Act S Z),
    Regularity ρ ∧ ActLinearity ρ ∧ ActExtremeness ρ ∧ ActMixtureContinuity ρ ∧
      StateDominance ρ ∧ ¬ DeterministicTastes ρ := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  let v : Z → ℝ := fun z => if z = y then 1 else 0
  have hvx : v x = 0 := ite_eq_right hxy
  have hvy : v y = 1 := ite_eq_left rfl
  obtain ⟨ρ, h⟩ := exists_tieBreaker (S := S) v
  obtain ⟨τ, h'⟩ := exists_tieBreaker (S := S) (-v)
  obtain ⟨h1, h2, h3, h4, h5⟩ := averageSCF_axioms h.axioms h'.axioms
  refine ⟨averageSCF ρ τ, h1, h2, h3, h4, h5, fun h6 => ?_⟩
  let X : Act S Z := constAct S (pointMass x)
  let Y : Act S Z := constAct S (pointMass y)
  have hX : X ∈ ({X, Y} : Finset (Act S Z)) := by simp
  have hY : Y ∈ ({X, Y} : Finset (Act S Z)) := by simp
  have e1 : ρ.P {X, Y} X = 0 := h.respects _ _ (by
    rw [EU_pointMass, EU_pointMass, hvx, hvy]
    exact one_pos) _ hY hX
  have e2 : τ.P {X, Y} Y = 0 := h'.respects _ _ (by
    rw [EU_pointMass, EU_pointMass, Pi.neg_apply, Pi.neg_apply, hvx, hvy]
    norm_num) _ hX hY
  obtain ⟨f, hf, h7⟩ := h6 {X, Y} ⟨X, hX⟩ fun f hf => by
    rcases Finset.mem_insert.1 hf with rfl | hf
    exacts [⟨_, rfl⟩, ⟨_, Finset.mem_singleton.1 hf⟩]
  have h8 : (ρ.P {X, Y} f + τ.P {X, Y} f) / 2 = 1 := h7
  have h9 := actProb_le_one ρ hf
  have h10 := actProb_le_one τ hf
  rcases Finset.mem_insert.1 hf with rfl | hf
  · linarith
  · rw [Finset.mem_singleton.1 hf] at h8 h9 h10
    linarith

/-- **Axiom 5.16 does not follow from the other axioms** (Strzalecki, p. 76): a deterministic
choice rule with a state-dependent utility satisfies all other axioms, also Axiom 5.17. -/
theorem claim_5_3_needs_5_16 : ∃ ρ : SCF (Act Bool Bool),
    Regularity ρ ∧ ActLinearity ρ ∧ ActExtremeness ρ ∧ ActMixtureContinuity ρ ∧
      DeterministicTastes ρ ∧ ¬ StateDominance ρ := by
  classical
  let v : Bool → ℝ := fun z => if z then 1 else 0
  -- twice the utility in the first state minus the utility in the second one
  let l : (Bool → Bool →₀ ℝ) →ₗ[ℝ] ℝ :=
    (2 : ℝ) • (Finsupp.linearCombination ℝ v).comp (LinearMap.proj true) -
      (Finsupp.linearCombination ℝ v).comp (LinearMap.proj false)
  have hl : ∀ f : Act Bool Bool, l (actVec f) = 2 * EU v (f true) - EU v (f false) := fun f => rfl
  have hL : Separates (l :: actList Bool v) := fun f g h =>
    separates_actList v f g fun k hk => h k (List.mem_cons_of_mem _ hk)
  refine ⟨lexSCF hL, lexSCF_regularity hL, lexSCF_linearity hL, lexSCF_extremeness hL,
    lexSCF_mixtureContinuity hL, lexSCF_tastes hL, fun h => ?_⟩
  have hv1 : EU v (pointMass true) = 1 := by rw [EU_pointMass]; rfl
  have hv0 : EU v (pointMass false) = 0 := by rw [EU_pointMass]; rfl
  let f : Act Bool Bool := fun _ => pointMass true
  let g : Act Bool Bool := fun s => pointMass s
  have hgf : g ≠ f := fun e => by
    have h1 := congrArg (EU v) (congrFun e false)
    rw [show g false = pointMass false from rfl, show f false = pointMass true from rfl, hv0,
      hv1] at h1
    exact zero_ne_one h1
  have h1 := isLexBest_of_one hL (h {f, g} f (by simp) fun s => lexSCF_one hL
    ⟨constMenu_mem (by simp) s, fun k hk hne => Or.inl ?_⟩)
  · have h2 := h1.2 g (by simp) hgf
    refine lexLT_asymm h2 (Or.inl ?_)
    rw [hl, hl]
    simp only [f, g, hv1, hv0]
    norm_num
  · obtain ⟨k', hk', rfl⟩ := mem_constMenu.1 hk
    rcases Finset.mem_insert.1 hk' with rfl | hk'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.1 hk'] at hne ⊢
      cases s
      · rw [hl, hl]
        simp only [f, g, constAct, hv1, hv0]
        norm_num
      · exact absurd rfl hne

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# State-dependent stochastic choice and Bayes consistency

Strzalecki, *Stochastic Choice Theory*, Section 5.3.3 (pp. 76-77): Axiom 5.19, Condition 5.20 and
Proposition 5.21. The analyst observes a stochastic choice function `ρ s` over acts for every state
`s`, and the frequency `π` of the states. In every state Theorem 5.18 gives a distribution `μ s`
over posteriors. If tastes do not depend on the state and the posteriors are consistent with Bayes'
rule, then `ρ` comes from one experiment and one utility.

As in the book, the distributions `μ s` have finite support, and the conclusion holds modulo ties:
the probability that `f` is chosen lies between the probabilities that `f` is the unique best act
and that it is a best act.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z M : Type*}

/-- A **state-dependent stochastic choice function** over acts: one stochastic choice function for
every state (Strzalecki, p. 76). -/
abbrev StateSCF (S Z : Type*) := S → SCF (Act S Z)

/-- **Axiom 5.19, State-Independence of Tastes** (Strzalecki, p. 77): on menus of constant acts the
stochastic choice functions of all states are the same. -/
def StateIndependentTastes (ρ : StateSCF S Z) : Prop :=
  ∀ s s' : S, ∀ A : Finset (Act S Z), (∀ f ∈ A, ∃ p, f = constAct S p) →
    ∀ f ∈ A, (ρ s).P A f = (ρ s').P A f

variable [Fintype S]

/-- **Condition 5.20, Bayes Consistency** (Strzalecki, p. 77): for every state `s` and every belief
`q` in the support of at least one of the distributions `μ t`, Bayes' rule with the prior `π`, for
the message `q`, gives the belief `q`. For distributions with finite support `q` is in the support
iff it has positive probability. -/
def BayesConsistent (π₀ : S → ℝ) (μ : S → Measure (beliefSet S)) : Prop :=
  ∀ s : S, ∀ q : beliefSet S, (∃ t, 0 < (μ t).real {q}) →
    π₀ s * (μ s).real {q} / ∑ s', π₀ s' * (μ s').real {q} = q.1 s

variable [Fintype M] in
open Classical in
/-- A **Bayes representation of state-dependent choice over acts, modulo ties**, the conclusion of
Proposition 5.21 (Strzalecki, p. 77; compare Definition 5.1): `β` is an experiment, and in state `s`
the probability that `f` is chosen from `A` is the probability `β_s` of the messages `m` for which
`f` maximizes the expected utility at the Bayesian posterior `q_m`, up to messages with ties. -/
structure BayesActRep (π₀ : S → ℝ) (β : S → M → ℝ) (v : Z → ℝ) (ρ : StateSCF S Z) : Prop where
  experiment : IsExperiment β
  nonconst : ∃ x y, v x < v y
  lower : ∀ s, ∀ A : Finset (Act S Z), ∀ f ∈ A,
    ∑ m with ∀ g ∈ A, g ≠ f → aaValue v (posterior π₀ β m) g < aaValue v (posterior π₀ β m) f,
      β s m ≤ (ρ s).P A f
  upper : ∀ s, ∀ A : Finset (Act S Z), ∀ f ∈ A, (ρ s).P A f ≤
    ∑ m with ∀ g ∈ A, aaValue v (posterior π₀ β m) g ≤ aaValue v (posterior π₀ β m) f, β s m

/-! ### Measures with finite support -/

theorem measureReal_eq_sum_of_support {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {μ : Measure E} [IsFiniteMeasure μ] {F : Finset E} (hF : μ (F : Set E)ᶜ = 0) (B : Set E)
    [DecidablePred (· ∈ B)] : μ.real B = ∑ q : F with q.1 ∈ B, μ.real {q.1} := by
  classical
  have h1 : μ.real B = μ.real ((F.filter (· ∈ B) : Finset E) : Set E) := by
    refine measureReal_congr ?_
    have h2 : ∀ᵐ q ∂μ, q ∈ (F : Set E) := ae_iff.2 hF
    filter_upwards [h2] with q hq
    refine propext ⟨fun h => ?_, fun h => (Finset.mem_filter.1 h).2⟩
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hq, h⟩)
  rw [h1, ← sum_measureReal_singleton, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_coe_sort F fun q => if q ∈ B then μ.real {q} else 0]

/-- The law of the belief `q m` if the message `m` has probability `w m`. -/
noncomputable def messageLaw [Fintype M] (w : M → ℝ) (q : M → beliefSet S) :
    Measure (beliefSet S) := ∑ m, ENNReal.ofReal (w m) • Measure.dirac (q m)

theorem messageLaw_apply [Fintype M] {w : M → ℝ} (hw : ∀ m, 0 ≤ w m) (q : M → beliefSet S)
    {B : Set (beliefSet S)} [DecidablePred fun m => q m ∈ B] (hB : MeasurableSet B) :
    messageLaw w q B = ENNReal.ofReal (∑ m with q m ∈ B, w m) := by
  rw [Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun m _ => by
    split_ifs
    exacts [hw m, le_rfl]]
  simp only [messageLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Measure.dirac_apply' _ hB]
  by_cases h : q m ∈ B
  · rw [Set.indicator_of_mem h, ite_eq_left h, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem h, ite_eq_right h, mul_zero, ENNReal.ofReal_zero]

theorem messageLaw_real [Fintype M] {w : M → ℝ} (hw : ∀ m, 0 ≤ w m) (q : M → beliefSet S)
    {B : Set (beliefSet S)} [DecidablePred fun m => q m ∈ B] (hB : MeasurableSet B) :
    (messageLaw w q).real B = ∑ m with q m ∈ B, w m := by
  rw [measureReal_def, messageLaw_apply hw q hB, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun m _ => hw m

theorem isProbabilityMeasure_messageLaw [Fintype M] {w : M → ℝ} (hw : w ∈ beliefSet M)
    (q : M → beliefSet S) : IsProbabilityMeasure (messageLaw w q) := ⟨by
  classical
  rw [messageLaw_apply hw.1 q MeasurableSet.univ]
  simp [hw.2]⟩

/-- The integral of a function with respect to the law of a belief. -/
theorem integral_messageLaw [Fintype M] {w : M → ℝ} (hw : ∀ m, 0 ≤ w m) (q : M → beliefSet S)
    (φ : beliefSet S → ℝ) : ∫ x, φ x ∂messageLaw w q = ∑ m, w m * φ (q m) := by
  rw [messageLaw, integral_finsetSum_measure fun m _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw m), smul_eq_mul]

/-! ### Proposition 5.21 -/

/-- If `p` is chosen for sure over `q`, its expected utility is not lower. -/
theorem AARep.le_of_one [Nonempty S] [DecidableEq (Act S Z)] {v : Z → ℝ}
    {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)} (h : AARep v μ ρ) {p q : Lottery Z}
    (hpq : ρ.P {constAct S p, constAct S q} (constAct S p) = 1) : EU v q ≤ EU v p := by
  by_contra hn
  push Not at hn
  have h2 := h.constant_one hn
  rw [Finset.pair_comm] at h2
  have hne : constAct S q ≠ constAct S p := constAct_injective.ne fun e => hn.ne (by rw [e])
  have h3 := prob_eq_zero_of_one ρ (by simp) (by simp) hne hpq
  rw [h2] at h3
  exact one_ne_zero h3

/-- By Axiom 5.19 one utility can be used in all states. -/
theorem StateIndependentTastes.common_utility {ρ : StateSCF S Z}
    (h : StateIndependentTastes ρ) {μ : S → Measure (beliefSet S)}
    (hμ : ∀ s, ∃ v, AARep v (μ s) (ρ s)) (s₀ : S) : ∃ v, ∀ s, AARep v (μ s) (ρ s) := by
  classical
  have : Nonempty S := ⟨s₀⟩
  obtain ⟨v, hv⟩ := hμ s₀
  refine ⟨v, fun s => ?_⟩
  obtain ⟨u, hu⟩ := hμ s
  obtain ⟨a, ha, b, hab⟩ := exists_affine_of_not_opposite (v' := v) hu.nonconst fun p q hpq => by
    refine hv.le_of_one ?_
    rw [← hu.constant_one hpq]
    refine h s₀ s _ (fun f hf => ?_) _ (by simp)
    rcases Finset.mem_insert.1 hf with rfl | hf
    exacts [⟨p, rfl⟩, ⟨q, Finset.mem_singleton.1 hf⟩]
  refine hu.affine (lt_of_le_of_ne ha fun e => ?_) hab
  obtain ⟨x, y, hxy⟩ := hv.nonconst
  rw [hab, hab, ← e, zero_mul, zero_mul] at hxy
  exact lt_irrefl _ hxy

/-- **Proposition 5.21 for given distributions over posteriors** (Strzalecki, p. 77): if in every
state `s` the stochastic choice function `ρ s` has an Anscombe-Aumann representation modulo ties
with the distribution `μ s`, all `μ s` are concentrated on the finite set `F`, tastes do not depend
on the state and Bayes Consistency holds, then the experiment whose messages are the beliefs in `F`,
with `β(q|s) = μ_s(q)`, and one utility represent `ρ`. -/
theorem proposition_5_21_rep [Nonempty S] {π₀ : S → ℝ} {ρ : StateSCF S Z}
    {μ : S → Measure (beliefSet S)} (hμ : ∀ s, ∃ v, AARep v (μ s) (ρ s)) {F : Finset (beliefSet S)}
    (hF : ∀ s, μ s (F : Set (beliefSet S))ᶜ = 0) (h1 : StateIndependentTastes ρ)
    (h2 : BayesConsistent π₀ μ) :
    ∃ v : Z → ℝ, BayesActRep π₀ (fun s (q : F) => (μ s).real {q.1}) v ρ := by
  classical
  obtain ⟨v, hv⟩ := h1.common_utility hμ (Classical.arbitrary S)
  have hp := fun s => (hv s).prob
  -- the posterior after the message `q` is `q`
  have hpost : ∀ (q : F) (t : S), (μ t).real {q.1} ≠ 0 →
      posterior π₀ (fun s (q : F) => (μ s).real {q.1}) q = q.1.1 := by
    intro q t ht
    have h3 := fun s => h2 s q.1 ⟨t, lt_of_le_of_ne measureReal_nonneg (Ne.symm ht)⟩
    have h4 : messageProb π₀ (fun s (q : F) => (μ s).real {q.1}) q ≠ 0 := by
      intro h0
      have h5 : ∀ s, q.1.1 s = 0 := fun s => by
        rw [← h3 s]
        change _ / messageProb π₀ (fun s (q : F) => (μ s).real {q.1}) q = 0
        rw [h0, div_zero]
      have h6 := q.1.2.2
      simp only [h5, Finset.sum_const_zero] at h6
      exact zero_ne_one h6
    funext s
    rw [posterior, ite_eq_right h4]
    exact h3 s
  refine ⟨v, fun s => ⟨fun q => measureReal_nonneg, ?_⟩, (hv (Classical.arbitrary S)).nonconst,
    fun s A f hf => ?_, fun s A f hf => ?_⟩
  · have h3 := measureReal_eq_sum_of_support (hF s) Set.univ
    rw [probReal_univ] at h3
    simpa using h3.symm
  · refine le_trans (le_of_eq ?_) ((hv s).lower A f hf)
    rw [measureReal_eq_sum_of_support (hF s), Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h0 : (μ s).real {q.1} = 0
    · simp only [h0, ite_self]
    · refine if_congr ?_ rfl rfl
      rw [hpost q s h0]
      exact Iff.rfl
  · refine ((hv s).upper A f hf).trans (le_of_eq ?_)
    rw [measureReal_eq_sum_of_support (hF s), Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h0 : (μ s).real {q.1} = 0
    · simp only [h0, ite_self]
    · refine if_congr ?_ rfl rfl
      rw [hpost q s h0]
      exact Iff.rfl

/-- **Proposition 5.21** (Strzalecki, p. 77), for a finite set of prizes with at least two elements:
suppose that `ρ s` satisfies the axioms of Theorem 5.18 in every state (with Mixture Continuity), so
that there are unique distributions `μ s` over posteriors. If they have finite support and Axiom
5.19 and Condition 5.20 hold, then there are an experiment `β` with finitely many messages and a
utility `v` that represent `ρ` modulo ties, with the Bayesian posteriors for the prior `π₀`. -/
theorem proposition_5_21 [Nonempty S] [Fintype Z] [Nontrivial Z] {ρ : StateSCF S Z}
    (h : ∀ s, LuAxioms (ρ s)) : ∃ μ : S → Measure (beliefSet S),
      (∀ s, ∃ v, AARep v (μ s) (ρ s)) ∧
      (∀ μ' : S → Measure (beliefSet S), (∀ s, ∃ v, AARep v (μ' s) (ρ s)) → μ' = μ) ∧
      ∀ π₀ : S → ℝ, (∃ F : Finset (beliefSet S), ∀ s, μ s (F : Set (beliefSet S))ᶜ = 0) →
        StateIndependentTastes ρ → BayesConsistent π₀ μ →
          ∃ (F : Finset (beliefSet S)) (β : S → F → ℝ) (v : Z → ℝ), BayesActRep π₀ β v ρ := by
  choose v μ hμ using fun s => theorem_5_18_sufficiency (h s)
  refine ⟨μ, fun s => ⟨v s, hμ s⟩, fun μ' h' => funext fun s => ?_, fun π₀ ⟨F, hF⟩ h1 h2 => ?_⟩
  · obtain ⟨v', hv'⟩ := h' s
    exact (theorem_5_18_unique (hμ s) hv').1
  · exact ⟨F, _, proposition_5_21_rep (fun s => ⟨v s, hμ s⟩) hF h1 h2⟩

/-! ### The converse -/

/-- The distribution over posteriors in state `s` for the prior `π₀` and the experiment `β`. -/
noncomputable def posteriorLaw [Fintype M] {π₀ : S → ℝ} (hπ : π₀ ∈ beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) (s : S) : Measure (beliefSet S) :=
  messageLaw (β s) fun m => ⟨posterior π₀ β m, posterior_mem hπ fun t => (hβ t).1 m⟩

/-- **Bayes Consistency is necessary**: the distributions over posteriors of an experiment satisfy
Condition 5.20 if the prior has full support. -/
theorem condition_5_20_necessary [Fintype M] {π₀ : S → ℝ} (hπ : π₀ ∈ beliefSet S)
    (h0 : ∀ s, 0 < π₀ s) {β : S → M → ℝ} (hβ : IsExperiment β) :
    BayesConsistent π₀ (posteriorLaw hπ hβ) := by
  classical
  intro s q ⟨t, ht⟩
  let Q : M → beliefSet S := fun m => ⟨posterior π₀ β m, posterior_mem hπ fun t => (hβ t).1 m⟩
  have h1 : ∀ s, (posteriorLaw hπ hβ s).real {q} = ∑ m with Q m ∈ ({q} : Set (beliefSet S)),
      β s m := fun s => messageLaw_real (hβ s).1 Q (measurableSet_singleton q)
  have h2 : ∑ s', π₀ s' * (posteriorLaw hπ hβ s').real {q} =
      ∑ m with Q m ∈ ({q} : Set (beliefSet S)), messageProb π₀ β m := by
    simp only [h1, Finset.mul_sum, messageProb]
    exact Finset.sum_comm
  have h3 : π₀ s * (posteriorLaw hπ hβ s).real {q} =
      (∑ m with Q m ∈ ({q} : Set (beliefSet S)), messageProb π₀ β m) * q.1 s := by
    rw [h1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h4 : Q m = q := (Finset.mem_filter.1 hm).2
    rw [← h4]
    exact (messageProb_mul_posterior hπ.1 (fun t => (hβ t).1 m) s).symm
  have h5 : 0 < ∑ s', π₀ s' * (posteriorLaw hπ hβ s').real {q} :=
    Finset.sum_pos' (fun s' _ => mul_nonneg (h0 s').le measureReal_nonneg)
      ⟨t, Finset.mem_univ t, mul_pos (h0 t) ht⟩
  rw [h3, ← h2, mul_div_assoc, mul_comm, div_mul_cancel₀ _ h5.ne']

/-- **The hypotheses of Proposition 5.21 are satisfied by every experiment**: for a prior with full
support, an experiment and a nonconstant utility there are stochastic choice functions that satisfy
the axioms in every state, Axiom 5.19 and Condition 5.20, with distributions over posteriors with
finite support. -/
theorem proposition_5_21_converse [Fintype M] [Fintype Z] {π₀ : S → ℝ} (hπ : π₀ ∈ beliefSet S)
    (h0 : ∀ s, 0 < π₀ s) {β : S → M → ℝ} (hβ : IsExperiment β) {v : Z → ℝ}
    (hv : ∃ x y, v x < v y) : ∃ ρ : StateSCF S Z, (∀ s, LuAxioms (ρ s)) ∧
      (∀ s, AARep v (posteriorLaw hπ hβ s) (ρ s)) ∧ StateIndependentTastes ρ ∧
      BayesConsistent π₀ (posteriorLaw hπ hβ) ∧
      ∃ F : Finset (beliefSet S), ∀ s, posteriorLaw hπ hβ s (F : Set (beliefSet S))ᶜ = 0 := by
  classical
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simpa using hπ.2
  obtain ⟨τ, hτ⟩ := exists_tieBreaker (S := S) v
  have hp : ∀ s, IsProbabilityMeasure (posteriorLaw hπ hβ s) := fun s =>
    isProbabilityMeasure_messageLaw (hβ s) _
  choose ρ hρ using fun s => exists_aaTieRep_of_tie hv (posteriorLaw hπ hβ s) hτ
  refine ⟨ρ, fun s => theorem_5_18_necessity (hρ s), fun s => (hρ s).aaRep,
    fun s s' A hA f hf => ?_, condition_5_20_necessary hπ h0 hβ,
    Finset.univ.image fun m => ⟨posterior π₀ β m, posterior_mem hπ fun t => (hβ t).1 m⟩,
    fun s => ?_⟩
  · rw [(hρ s).constant_eq hA hf ⟨π₀, hπ⟩, (hρ s').constant_eq hA hf ⟨π₀, hπ⟩]
  · rw [posteriorLaw, messageLaw_apply (hβ s).1 _ (Finset.measurableSet _).compl]
    simp

/-- **Bayes representations exist**: for a prior with full support, every experiment and every
nonconstant utility there is a state-dependent stochastic choice function with the conclusion of
Proposition 5.21. -/
theorem exists_bayesActRep [Fintype M] [Finite Z] {π₀ : S → ℝ} (hπ : π₀ ∈ beliefSet S)
    (h0 : ∀ s, 0 < π₀ s) {β : S → M → ℝ} (hβ : IsExperiment β) {v : Z → ℝ}
    (hv : ∃ x y, v x < v y) : ∃ (ρ : StateSCF S Z) (F : Finset (beliefSet S)) (u : Z → ℝ),
      BayesActRep π₀ (fun s (q : F) => (posteriorLaw hπ hβ s).real {q.1}) u ρ := by
  have := Fintype.ofFinite Z
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simpa using hπ.2
  obtain ⟨ρ, -, h1, h2, h3, F, hF⟩ := proposition_5_21_converse hπ h0 hβ hv
  obtain ⟨u, hu⟩ := proposition_5_21_rep (fun s => ⟨v, h1 s⟩) hF h2 h3
  exact ⟨ρ, F, u, hu⟩

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# More informative means more random

Strzalecki, *Stochastic Choice Theory*, Section 5.3.4 (pp. 78-79), Theorem 5.23 (Lu, 2016). The test
function of a menu `A` is `α ↦ ρ(A, A ∪ {f^α})`, where `f^α` mixes the worst act, with weight `α`,
with the best act. Modulo ties it is the distribution function of `1 - max_{f ∈ A} E_q v(f)`.

* `MoreRandom b w ρ ρ'` compares the integrals of the test functions, with the test functions of
  `ρ'` **second-order stochastically dominating** the ones of `ρ`.
* `MoreInformative μ μ'` is Blackwell dominance (Section A.6.2), in the form of Theorem A.6.4 (2)
  (iii): `∫ φ dμ' ≤ ∫ φ dμ` for every convex continuous function `φ` of the posterior.
* `theorem_5_23`: `ρ` is more random than `ρ'` iff `μ` is more informative than `μ'`.
* The book defines "`ρ` is more random" with the dominance in the other direction. With that
  definition the theorem is false: `theorem_5_23_printed_reversed`, `theorem_5_23_printed_false`.
* The hypothesis that `μ` and `μ'` have the same mean is not needed: `theorem_5_23_mean`.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z M : Type*}

/-! ### Test functions -/

/-- The **test act** `f^α = α f_worst + (1 - α) f_best`, a constant act, for the best prize `b` and
the worst prize `w` (Strzalecki, pp. 78-79). -/
noncomputable def testAct (S : Type*) (b w : Z) (α : unitInterval) : Act S Z :=
  mixAct α (constAct S (pointMass w)) (constAct S (pointMass b))

open Classical in
/-- The **test function** `α ↦ ρ(A, A ∪ {f^α})` of the menu `A` (Strzalecki, p. 79), for real `α`;
outside `[0, 1]` it is continued by its values at `0` and `1`. -/
noncomputable def testFunction (ρ : SCF (Act S Z)) (b w : Z) (A : Finset (Act S Z)) (α : ℝ) : ℝ :=
  ∑ f ∈ A, ρ.P (insert (testAct S b w (Set.projIcc 0 1 zero_le_one α)) A) f

/-- `ρ` is **more random** than `ρ'` (Strzalecki, p. 79, with the order corrected): for every menu
`A` the test function of `ρ'` second-order stochastically dominates the test function of `ρ`, that
is, `∫₀ˣ` of the test function of `ρ'` is at most `∫₀ˣ` of the one of `ρ` for all `x`. -/
def MoreRandom (b w : Z) (ρ ρ' : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), ∀ x ∈ Set.Icc (0 : ℝ) 1,
    ∫ α in (0 : ℝ)..x, testFunction ρ' b w A α ≤ ∫ α in (0 : ℝ)..x, testFunction ρ b w A α

/-- "More random" **as printed** (Strzalecki, p. 79): for every menu the test function of `ρ`
second-order stochastically dominates the test function of `ρ'`. -/
def MoreRandomPrinted (b w : Z) (ρ ρ' : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), ∀ x ∈ Set.Icc (0 : ℝ) 1,
    ∫ α in (0 : ℝ)..x, testFunction ρ b w A α ≤ ∫ α in (0 : ℝ)..x, testFunction ρ' b w A α

theorem moreRandomPrinted_iff {b w : Z} {ρ ρ' : SCF (Act S Z)} :
    MoreRandomPrinted b w ρ ρ' ↔ MoreRandom b w ρ' ρ := Iff.rfl

variable [Fintype S]

/-- `μ` is **more informative** than `μ'` (Strzalecki, pp. 78, 173): Blackwell dominance in the form
of Theorem A.6.4 (2) (iii). -/
def MoreInformative (μ μ' : Measure (beliefSet S)) : Prop :=
  ∀ φ : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) φ → ContinuousOn φ (beliefSet S) →
    ∫ q, φ q.1 ∂μ' ≤ ∫ q, φ q.1 ∂μ

/-- **The test act has a sure expected utility** `1 - α` (Strzalecki, p. 79). -/
theorem claim_5_3_test_act {v : Z → ℝ} {b w : Z} (hb : v b = 1) (hw : v w = 0) (α : unitInterval)
    (q : beliefSet S) : aaValue v q (testAct S b w α) = 1 - α := by
  rw [testAct, mixAct_const, aaValue_const v q.2.2, EU_mix, EU_pointMass, EU_pointMass, hb, hw]
  ring

/-- **With state-independent utility the best and the worst act can be chosen constant**
(Strzalecki, pp. 78-79): the constant acts of a best and of a worst prize are best and worst among
all acts, at every belief. -/
theorem claim_5_3_best_act {v : Z → ℝ} {b w : Z} (hb : ∀ z, v z ≤ v b) (hw : ∀ z, v w ≤ v z)
    (q : beliefSet S) (f : Act S Z) :
    aaValue v q (constAct S (pointMass w)) ≤ aaValue v q f ∧
      aaValue v q f ≤ aaValue v q (constAct S (pointMass b)) := by
  have h1 : ∀ (p : Lottery Z) (c : ℝ), ∑ z ∈ p.weights.support, p.weights z * c = c := fun p c => by
    rw [← Finset.sum_mul, weights_sum_eq_one (Finset.Subset.refl _), one_mul]
  constructor <;> refine aaValue_mono v q.2.1 fun s => ?_
  · change EU v (pointMass w) ≤ _
    rw [EU_pointMass, EU_eq_sum v (Finset.Subset.refl _), ← h1 (f s) (v w)]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hw z) ((f s).weights_nonneg z)
  · change _ ≤ EU v (pointMass b)
    rw [EU_pointMass, EU_eq_sum v (Finset.Subset.refl _), ← h1 (f s) (v b)]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hb z) ((f s).weights_nonneg z)

/-- The value `max_{f ∈ A} E_q v(f)` of the menu `A` at the belief `q`. -/
noncomputable def actMenuValue (v : Z → ℝ) (A : Finset (Act S Z)) (hA : A.Nonempty)
    (q : S → ℝ) : ℝ :=
  menuValue (fun (f : Act S Z) s => EU v (f s)) A hA q

theorem le_actMenuValue_iff {v : Z → ℝ} {A : Finset (Act S Z)} {hA : A.Nonempty} {q : S → ℝ}
    {c : ℝ} : c ≤ actMenuValue v A hA q ↔ ∃ f ∈ A, c ≤ aaValue v q f := Finset.le_sup'_iff hA

theorem actMenuValue_le_iff {v : Z → ℝ} {A : Finset (Act S Z)} {hA : A.Nonempty} {q : S → ℝ}
    {c : ℝ} : actMenuValue v A hA q ≤ c ↔ ∀ f ∈ A, aaValue v q f ≤ c := Finset.sup'_le_iff hA _

theorem continuous_actMenuValue (v : Z → ℝ) (A : Finset (Act S Z)) (hA : A.Nonempty) :
    Continuous (actMenuValue v A hA) := continuous_menuValue _ A hA

theorem convexOn_actMenuValue (v : Z → ℝ) (A : Finset (Act S Z)) (hA : A.Nonempty) :
    ConvexOn ℝ (beliefSet S) (actMenuValue v A hA) :=
  convexOn_menuValue _ A hA (convex_beliefSet S)

theorem EU_mem_unit {v : Z → ℝ} (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 1) (p : Lottery Z) :
    0 ≤ EU v p ∧ EU v p ≤ 1 := by
  rw [EU_eq_sum v (Finset.Subset.refl p.weights.support)]
  refine ⟨Finset.sum_nonneg fun z _ => mul_nonneg (p.weights_nonneg z) (h0 z), ?_⟩
  refine le_trans (Finset.sum_le_sum (g := p.weights) fun z _ => ?_)
    (weights_sum_eq_one (Finset.Subset.refl p.weights.support)).le
  exact mul_le_of_le_one_right (p.weights_nonneg z) (h1 z)

theorem aaValue_mem_unit {v : Z → ℝ} (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 1) (q : beliefSet S)
    (f : Act S Z) : 0 ≤ aaValue v q f ∧ aaValue v q f ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun s _ => mul_nonneg (q.2.1 s) (EU_mem_unit h0 h1 _).1, ?_⟩
  refine le_trans (Finset.sum_le_sum (g := q.1) fun s _ => ?_) q.2.2.le
  exact mul_le_of_le_one_right (q.2.1 s) (EU_mem_unit h0 h1 _).2

/-- Bounds for the test function. -/
theorem AARep.testFunction_bounds {v : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) {b w : Z} (hb : v b = 1) (hw : v w = 0) (A : Finset (Act S Z))
    (hA : A.Nonempty) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {q | 1 - α < actMenuValue v A hA q.1} ≤ testFunction ρ b w A α ∧
      testFunction ρ b w A α ≤ μ.real {q | 1 - α ≤ actMenuValue v A hA q.1} := by
  classical
  have := h.prob
  let a : unitInterval := ⟨α, hα⟩
  let k : Act S Z := testAct S b w a
  have hk : ∀ q : beliefSet S, aaValue v q k = 1 - α := claim_5_3_test_act hb hw a
  have hT : testFunction ρ b w A α = ∑ f ∈ A, ρ.P (insert k A) f := by
    rw [testFunction, Set.projIcc_of_mem zero_le_one hα]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr!
  have hm : Measurable fun q : beliefSet S => actMenuValue v A hA q.1 :=
    ((continuous_actMenuValue v A hA).comp continuous_subtype_val).measurable
  rw [hT]
  by_cases hkA : k ∈ A
  · rw [Finset.insert_eq_of_mem hkA, ρ.sum_eq_one A hA]
    refine ⟨measureReal_le_one, le_of_eq ?_⟩
    have e : {q : beliefSet S | 1 - α ≤ actMenuValue v A hA q.1} = Set.univ :=
      Set.eq_univ_of_forall fun q => le_actMenuValue_iff.2 ⟨k, hkA, (hk q).ge⟩
    rw [e, probReal_univ]
  · have hkB := Finset.mem_insert_self k A
    have h1 := ρ.sum_eq_one (insert k A) ⟨k, hkB⟩
    rw [Finset.sum_insert hkA] at h1
    have h2 := h.lower _ k hkB
    have h3 := h.upper _ k hkB
    have c1 : {q : beliefSet S | 1 - α < actMenuValue v A hA q.1} =
        (bestBeliefs v (insert k A) k)ᶜ := by
      ext q
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, ← not_le, actMenuValue_le_iff]
      refine not_congr ?_
      simp only [bestBeliefs, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, hk, le_refl,
        true_and]
    have c2 : {q : beliefSet S | 1 - α ≤ actMenuValue v A hA q.1} ⊇
        (uniqueBestBeliefs v (insert k A) k)ᶜ := by
      intro q hq
      by_contra h4
      refine hq fun g hg hne => ?_
      rw [Set.mem_ofPred_eq, le_actMenuValue_iff] at h4
      push Not at h4
      rw [hk]
      exact h4 g ((Finset.mem_insert.1 hg).resolve_left hne)
    have h5 := measureReal_mono (μ := μ) c2
    rw [probReal_compl_eq_one_sub (isOpen_uniqueBestBeliefs v _ k).measurableSet] at h5
    rw [c1, probReal_compl_eq_one_sub (isClosed_bestBeliefs v _ k).measurableSet]
    constructor <;> linarith

/-- **The test function is an increasing function from `[0, 1]` to itself** (Strzalecki, p. 79). -/
theorem claim_5_3_test_monotone {v : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) {b w : Z} (hb : v b = 1) (hw : v w = 0) (A : Finset (Act S Z)) :
    MonotoneOn (testFunction ρ b w A) (Set.Icc 0 1) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, testFunction ρ b w A α ∈ Set.Icc (0 : ℝ) 1 := by
  have := h.prob
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [testFunction, MonotoneOn]
  refine ⟨fun α hα β hβ hab => ?_, fun α hα => ?_⟩
  · rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    refine (h.testFunction_bounds hb hw A hA hα).2.trans
      (le_trans (measureReal_mono fun q hq => ?_) (h.testFunction_bounds hb hw A hA hβ).1)
    exact lt_of_lt_of_le (sub_lt_sub_left hab 1) hq
  · obtain ⟨h1, h2⟩ := h.testFunction_bounds hb hw A hA hα
    exact ⟨measureReal_nonneg.trans h1, h2.trans measureReal_le_one⟩

/-- **The integral of the test function**: `∫₀ˣ ρ(A, A ∪ {f^α}) dα` is the expected value of the
excess of the value of the menu `A` over `1 - x`. Ties do not matter. -/
theorem AARep.integral_testFunction {v : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) {b w : Z} (hb : v b = 1) (hw : v w = 0) (h0 : ∀ z, 0 ≤ v z)
    (h1 : ∀ z, v z ≤ 1) (A : Finset (Act S Z)) (hA : A.Nonempty) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : ∫ α in (0 : ℝ)..x, testFunction ρ b w A α =
      ∫ q : beliefSet S, max (actMenuValue v A hA q.1 - (1 - x)) 0 ∂μ := by
  have := h.prob
  have := compactSpace_beliefSet (S := S)
  let H : beliefSet S → ℝ := fun q => max (actMenuValue v A hA q.1 - (1 - x)) 0
  have hc : Continuous H := (((continuous_actMenuValue v A hA).comp
    continuous_subtype_val).sub continuous_const).max continuous_const
  have hle : ∀ q, H q ≤ x := fun q => max_le (by
    have : actMenuValue v A hA q.1 ≤ 1 := actMenuValue_le_iff.2 fun f _ =>
      (aaValue_mem_unit h0 h1 q f).2
    linarith) hx.1
  have hint : Integrable H μ := Integrable.of_bound hc.aestronglyMeasurable x
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact hle q)
  change _ = ∫ q, H q ∂μ
  rw [hint.integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall fun q => le_max_right _ _)
    (Filter.Eventually.of_forall hle), ← intervalIntegral.integral_of_le hx.1]
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := x)
    (fun α => testFunction ρ b w A α) x
  rw [sub_self, sub_zero] at h2
  rw [← h2]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [meas_le_ae_eq_meas_lt μ volume H] with t ht htx
  rw [Set.uIoc_of_le hx.1] at htx
  obtain ⟨h3, h4⟩ := h.testFunction_bounds hb hw A hA (α := x - t)
    ⟨sub_nonneg.2 htx.2, by linarith [htx.1, hx.2]⟩
  have e1 : {q : beliefSet S | 1 - (x - t) < actMenuValue v A hA q.1} = {q | t < H q} := by
    ext q
    simp only [H, Set.mem_ofPred_eq, lt_max_iff, not_lt.2 htx.1.le, or_false]
    constructor <;> intro h <;> linarith
  have e2 : {q : beliefSet S | 1 - (x - t) ≤ actMenuValue v A hA q.1} = {q | t ≤ H q} := by
    ext q
    simp only [H, Set.mem_ofPred_eq, le_max_iff, not_le.2 htx.1, or_false]
    constructor <;> intro h <;> linarith
  rw [e1] at h3
  rw [e2] at h4
  have h5 : μ.real {q | t ≤ H q} = μ.real {q | t < H q} := congrArg ENNReal.toReal ht
  exact le_antisymm h4 (h5 ▸ h3)

/-! ### Convex functions and menus -/

theorem integrable_belief {μ : Measure (beliefSet S)} [IsFiniteMeasure μ] {φ : (S → ℝ) → ℝ}
    (hφ : ContinuousOn φ (beliefSet S)) : Integrable (fun q : beliefSet S => φ q.1) μ := by
  have := compactSpace_beliefSet (S := S)
  have hc : Continuous fun q : beliefSet S => φ q.1 := continuousOn_iff_continuous_domRestrict.1 hφ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun q => hC q (Set.mem_univ q))

/-- More informative distributions give more random choice. -/
theorem MoreInformative.moreRandom {v : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ ρ' : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v μ' ρ') {b w : Z} (hb : v b = 1)
    (hw : v w = 0) (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 1) (hi : MoreInformative μ μ') :
    MoreRandom b w ρ ρ' := by
  intro A x hx
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [testFunction]
  rw [h.integral_testFunction hb hw h0 h1 A hA hx, h'.integral_testFunction hb hw h0 h1 A hA hx]
  refine hi (fun q => max (actMenuValue v A hA q - (1 - x)) 0) ?_ ?_
  · exact ((convexOn_actMenuValue v A hA).sub (concaveOn_const _ (convex_beliefSet S))).sup
      (convexOn_const _ (convex_beliefSet S))
  · exact (((continuous_actMenuValue v A hA).sub continuous_const).max
      continuous_const).continuousOn

/-- If `ρ` is more random, `∫ max_i ℓ_i dμ' ≤ ∫ max_i ℓ_i dμ` for finitely many linear functions. -/
theorem MoreRandom.integral_sup_le {v : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ ρ' : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v μ' ρ') {b w : Z} (hb : v b = 1)
    (hw : v w = 0) (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 1) (hr : MoreRandom b w ρ ρ')
    {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (y : ι → S → ℝ) :
    ∫ q : beliefSet S, I.sup' hI (fun i => ∑ s, q.1 s * y i s) ∂μ' ≤
      ∫ q : beliefSet S, I.sup' hI (fun i => ∑ s, q.1 s * y i s) ∂μ := by
  classical
  have := h.prob
  have := h'.prob
  -- acts with the utilities `1 / 2 + y i s / (2 K)`
  let K : ℝ := 1 + ∑ i ∈ I, ∑ s, |y i s|
  have hS : ∀ i, 0 ≤ ∑ s, |y i s| := fun i => Finset.sum_nonneg fun s _ => abs_nonneg _
  have hK : 0 < K := by
    have := Finset.sum_nonneg fun i (_ : i ∈ I) => hS i
    change 0 < 1 + ∑ i ∈ I, ∑ s, |y i s|
    linarith
  have hu : ∀ i ∈ I, ∀ s, 1 / 2 + y i s / (2 * K) ∈ unitInterval := by
    intro i hi s
    have h2 : |y i s| ≤ K := by
      have h3 := Finset.single_le_sum (f := fun s => |y i s|) (fun s _ => abs_nonneg _)
        (Finset.mem_univ s)
      have h4 := Finset.single_le_sum (f := fun i => ∑ s, |y i s|) (fun i _ => hS i) hi
      change |y i s| ≤ 1 + ∑ i ∈ I, ∑ s, |y i s|
      linarith
    have h3 : |y i s / (2 * K)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * K), div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    exact ⟨by linarith, by linarith⟩
  let G : ι → Act S Z := fun i s =>
    binaryLottery w b (Set.projIcc 0 1 zero_le_one (1 / 2 + y i s / (2 * K)))
  have hG : ∀ i ∈ I, ∀ q : beliefSet S,
      aaValue v q (G i) = 1 / 2 + (∑ s, q.1 s * y i s) / (2 * K) := by
    intro i hi q
    rw [aaValue_binary v w b _ q.2, hb, hw]
    simp only [fun s => Set.projIcc_of_mem zero_le_one (hu i hi s), mul_add,
      Finset.sum_add_distrib]
    rw [← Finset.sum_mul, q.2.2, Finset.sum_div]
    simp only [mul_div_assoc]
    ring
  have hA : (I.image G).Nonempty := hI.image G
  have hval : ∀ q : beliefSet S, actMenuValue v (I.image G) hA q.1 =
      1 / 2 + I.sup' hI (fun i => ∑ s, q.1 s * y i s) / (2 * K) := by
    intro q
    refine le_antisymm (actMenuValue_le_iff.2 fun f hf => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
      rw [hG i hi]
      have := Finset.le_sup' (fun i => ∑ s, q.1 s * y i s) hi
      gcongr
    · obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup' hI fun i => ∑ s, q.1 s * y i s
      rw [e, ← hG i hi]
      exact le_actMenuValue_iff.2 ⟨G i, Finset.mem_image_of_mem _ hi, le_rfl⟩
  have key := hr (I.image G) 1 ⟨zero_le_one, le_rfl⟩
  rw [h.integral_testFunction hb hw h0 h1 _ hA ⟨zero_le_one, le_rfl⟩,
    h'.integral_testFunction hb hw h0 h1 _ hA ⟨zero_le_one, le_rfl⟩] at key
  have hpos : ∀ q : beliefSet S, max (actMenuValue v (I.image G) hA q.1 - (1 - 1)) 0 =
      1 / 2 + I.sup' hI (fun i => ∑ s, q.1 s * y i s) / (2 * K) := by
    intro q
    rw [sub_self, sub_zero, ← hval q]
    obtain ⟨f, hf⟩ := id hA
    exact max_eq_left ((aaValue_mem_unit h0 h1 q f).1.trans (Finset.le_sup' (aaValue v q.1) hf))
  have hcont : Continuous fun q : S → ℝ => I.sup' hI fun i => ∑ s, q s * y i s :=
    Continuous.finset_sup'_apply hI fun i _ => continuous_finsetSum _ fun s _ =>
      (continuous_apply s).mul continuous_const
  have hi : ∀ ν : Measure (beliefSet S), IsProbabilityMeasure ν →
      ∫ q : beliefSet S, (1 / 2 + I.sup' hI (fun i => ∑ s, q.1 s * y i s) / (2 * K)) ∂ν =
        1 / 2 + (∫ q : beliefSet S, I.sup' hI (fun i => ∑ s, q.1 s * y i s) ∂ν) / (2 * K) := by
    intro ν hν
    rw [integral_add (integrable_const _) ((integrable_belief (φ := fun q =>
      I.sup' hI fun i => ∑ s, q s * y i s) hcont.continuousOn).div_const _), integral_const,
      probReal_univ, one_smul, integral_div]
  simp only [hpos] at key
  rw [hi μ' inferInstance, hi μ inferInstance, add_le_add_iff_left,
    div_le_div_iff_of_pos_right (by positivity)] at key
  exact key

/-- A convex continuous function on the beliefs is approximated from below by a maximum of finitely
many linear functions. -/
theorem exists_sup_approx [Nonempty S] {φ : (S → ℝ) → ℝ} (hφ : ConvexOn ℝ (beliefSet S) φ)
    (hc : ContinuousOn φ (beliefSet S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (beliefSet S)) (hI : I.Nonempty) (y : beliefSet S → S → ℝ), ∀ q : beliefSet S,
      I.sup' hI (fun i => ∑ s, q.1 s * y i s) ≤ φ q.1 ∧
        φ q.1 - ε ≤ I.sup' hI (fun i => ∑ s, q.1 s * y i s) := by
  classical
  have := compactSpace_beliefSet (S := S)
  have := beliefSet_nonempty (S := S)
  -- a linear function below `φ` that is close at one belief
  have h1 : ∀ r : beliefSet S, ∃ y : S → ℝ, (∀ q : beliefSet S, ∑ s, q.1 s * y s ≤ φ q.1) ∧
      φ r.1 - ε / 2 = ∑ s, r.1 s * y s := by
    intro r
    obtain ⟨l, c, hl, hr⟩ := hφ.exists_affine_le_of_lt (𝕜 := ℝ) r.2
      (show φ r.1 - ε / 2 < φ r.1 by linarith) isClosed_beliefSet hc.lowerSemicontinuousOn
    have e : ∀ q : beliefSet S, ∑ s, q.1 s * (l (Pi.single s 1) + c) = l q.1 + c := by
      intro q
      have h2 := (l : (S → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ q.1
      simp only [smul_eq_mul, ContinuousLinearMap.coe_coe] at h2
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, q.2.2, one_mul, h2]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 2
      funext t
      simp [Pi.single_apply, eq_comm]
    refine ⟨fun s => l (Pi.single s 1) + c, fun q => ?_, ?_⟩
    · rw [e]
      exact hl q
    · rw [e]
      exact hr.symm
  choose y hy hy' using h1
  have hcy : ∀ r, Continuous fun q : beliefSet S => ∑ s, q.1 s * y r s := fun r =>
    continuous_finsetSum _ fun s _ =>
      ((continuous_apply s).comp continuous_subtype_val).mul continuous_const
  have hcφ : Continuous fun q : beliefSet S => φ q.1 :=
    continuousOn_iff_continuous_domRestrict.1 hc
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun r : beliefSet S => {q : beliefSet S | φ q.1 - ε < ∑ s, q.1 s * y r s})
    (fun r => isOpen_lt (hcφ.sub continuous_const) (hcy r)) fun r _ =>
      Set.mem_iUnion.2 ⟨r, by rw [Set.mem_ofPred_eq, ← hy' r]; linarith⟩
  have hI' : ∀ q : beliefSet S, ∃ r ∈ I, φ q.1 - ε < ∑ s, q.1 s * y r s := fun q => by
    simpa using hI (Set.mem_univ q)
  have hne : I.Nonempty := by
    obtain ⟨r, hr, -⟩ := hI' (Classical.arbitrary _)
    exact ⟨r, hr⟩
  refine ⟨I, hne, y, fun q => ⟨Finset.sup'_le _ _ fun r _ => hy r q, ?_⟩⟩
  obtain ⟨r, hr, h2⟩ := hI' q
  exact h2.le.trans (Finset.le_sup' (fun i => ∑ s, q.1 s * y i s) hr)

/-- More random choice comes from a more informative distribution. -/
theorem MoreRandom.moreInformative [Nonempty S] {v : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ ρ' : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v μ' ρ') {b w : Z} (hb : v b = 1)
    (hw : v w = 0) (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 1) (hr : MoreRandom b w ρ ρ') :
    MoreInformative μ μ' := by
  have := h.prob
  have := h'.prob
  intro φ hφ hc
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨I, hI, y, hy⟩ := exists_sup_approx hφ hc hε
  have hcont : Continuous fun q : S → ℝ => I.sup' hI fun i => ∑ s, q s * y i s :=
    Continuous.finset_sup'_apply hI fun i _ => continuous_finsetSum _ fun s _ =>
      (continuous_apply s).mul continuous_const
  have hint := fun (ν : Measure (beliefSet S)) (_ : IsFiniteMeasure ν) =>
    integrable_belief (μ := ν) (φ := fun q => I.sup' hI fun i => ∑ s, q s * y i s)
      hcont.continuousOn
  have h2 := hr.integral_sup_le h h' hb hw h0 h1 I hI y
  have h3 := integral_mono (hint μ inferInstance) (integrable_belief hc) fun q => (hy q).1
  have h4 := integral_mono ((integrable_belief (μ := μ') hc).sub (integrable_const ε))
    (hint μ' inferInstance) fun q => (hy q).2
  simp only [Pi.sub_apply] at h4
  rw [integral_sub (integrable_belief hc) (integrable_const ε), integral_const, probReal_univ,
    one_smul] at h4
  linarith

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 5.23 (Lu)

Strzalecki, *Stochastic Choice Theory*, Theorem 5.23 (p. 79): of two stochastic choice functions
with Anscombe-Aumann representations with the same utility, one is more random iff its distribution
over posteriors is more informative.

* `theorem_5_23` is the theorem with the order of the test functions corrected.
* `theorem_5_23_printed_reversed`, `theorem_5_23_printed_false`: with the order as printed, "`ρ` is
  more random than `ρ'`" means that `μ'` is more informative than `μ`, and the printed equivalence
  is false.
* `theorem_5_23_mean`: distributions that are ordered by informativeness have the same mean.
* `moreInformative_iff_isDilation`: for finite support, more informative means dilation, Definition
  A.6.2.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z M : Type*} [Fintype S]

/-- **Theorem 5.23** (Strzalecki, p. 79; Lu, 2016), corrected: let `ρ` and `ρ'` have Anscombe-Aumann
representations `(v, μ)` and `(v, μ')` modulo ties, and let `b` and `w` be a best and a worst prize.
Then `ρ` is more random than `ρ'`, in the sense that all test functions of `ρ'` second-order
stochastically dominate those of `ρ`, iff `μ` is more informative than `μ'`. The hypothesis that `μ`
and `μ'` have the same mean is not needed. -/
theorem theorem_5_23 [Nonempty S] {v : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ ρ' : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v μ' ρ') {b w : Z}
    (hb : ∀ z, v z ≤ v b) (hw : ∀ z, v w ≤ v z) :
    MoreRandom b w ρ ρ' ↔ MoreInformative μ μ' := by
  obtain ⟨x, y, hxy⟩ := h.nonconst
  have hd : 0 < v b - v w := by linarith [hb y, hw x]
  let u : Z → ℝ := fun z => (v b - v w)⁻¹ * v z + -((v b - v w)⁻¹ * v w)
  have hu : ∀ z, u z = (v z - v w) / (v b - v w) := fun z => by
    change (v b - v w)⁻¹ * v z + -((v b - v w)⁻¹ * v w) = _
    field_simp
    ring
  have h1 := h.affine (v' := u) (inv_pos.2 hd) fun _ => rfl
  have h1' := h'.affine (v' := u) (inv_pos.2 hd) fun _ => rfl
  have hub : u b = 1 := by rw [hu, div_self hd.ne']
  have huw : u w = 0 := by rw [hu, sub_self, zero_div]
  have hu0 : ∀ z, 0 ≤ u z := fun z => by
    rw [hu]
    exact div_nonneg (sub_nonneg.2 (hw z)) hd.le
  have hu1 : ∀ z, u z ≤ 1 := fun z => by
    rw [hu, div_le_one hd]
    linarith [hb z]
  exact ⟨fun hr => hr.moreInformative h1 h1' hub huw hu0 hu1,
    fun hi => hi.moreRandom h1 h1' hub huw hu0 hu1⟩

/-- **Theorem 5.23 with the order as printed is reversed**: the test functions of `ρ` second-order
stochastically dominate the test functions of `ρ'` iff `μ'` is more informative than `μ`. -/
theorem theorem_5_23_printed_reversed [Nonempty S] {v : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ ρ' : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v μ' ρ') {b w : Z}
    (hb : ∀ z, v z ≤ v b) (hw : ∀ z, v w ≤ v z) :
    MoreRandomPrinted b w ρ ρ' ↔ MoreInformative μ' μ := theorem_5_23 h' h hb hw

/-- **A more informative distribution has the same mean**, so the hypothesis `p_μ = p_μ'` of Theorem
5.23 (Strzalecki, p. 79) follows from either side of the equivalence. -/
theorem theorem_5_23_mean {μ μ' : Measure (beliefSet S)} (h : MoreInformative μ μ') (s : S) :
    ∫ q : beliefSet S, q.1 s ∂μ' = ∫ q : beliefSet S, q.1 s ∂μ := by
  have hc : ContinuousOn (fun q : S → ℝ => q s) (beliefSet S) := (continuous_apply s).continuousOn
  refine le_antisymm (h (fun q => q s) ⟨convex_beliefSet S, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩ hc) ?_
  have h1 := h (fun q => -q s) ⟨convex_beliefSet S, fun q _ r _ a c _ _ _ => le_of_eq (by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)⟩ hc.neg
  rw [integral_neg, integral_neg] at h1
  exact neg_le_neg_iff.1 h1

/-! ### Finite support -/

/-- The measure of a finitely supported distribution over posteriors. -/
noncomputable def lawMeasure {L : (S → ℝ) →₀ ℝ} (hL : IsBeliefLaw L) : Measure (beliefSet S) :=
  messageLaw (fun q : L.support => L q) fun q => ⟨q.1, hL.mem q.1 q.2⟩

theorem integral_lawMeasure {L : (S → ℝ) →₀ ℝ} (hL : IsBeliefLaw L) (φ : (S → ℝ) → ℝ) :
    ∫ q, φ q.1 ∂lawMeasure hL = lawIntegral L φ := by
  rw [lawMeasure, integral_messageLaw (M := L.support) (fun q => hL.nonneg q.1) _ fun q => φ q.1,
    lawIntegral_eq_sum]
  exact Finset.sum_coe_sort L.support fun q => L q * φ q

/-- For distributions with finite support, **more informative means dilation** (Definition A.6.2 and
Theorem A.6.4 (2), Strzalecki, pp. 172-173). -/
theorem moreInformative_iff_isDilation {L L' : (S → ℝ) →₀ ℝ} (hL : IsBeliefLaw L)
    (hL' : IsBeliefLaw L') :
    MoreInformative (lawMeasure hL) (lawMeasure hL') ↔ IsDilation L L' := by
  have h : IsDilation L L' ↔ ∀ φ : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) φ →
      ContinuousOn φ (beliefSet S) → lawIntegral L' φ ≤ lawIntegral L φ :=
    (theorem_A_6_4_2 hL hL').out 1 3
  rw [h]
  refine forall_congr' fun φ => forall₂_congr fun _ _ => ?_
  rw [integral_lawMeasure, integral_lawMeasure]

/-! ### The printed statement is false -/

/-- Full information about two equally likely states. -/
noncomputable def fullInfo : Measure (beliefSet Bool) :=
  messageLaw (fun _ : Bool => 1 / 2) fun s => ⟨certainty s, certainty_mem s⟩

/-- No information about two equally likely states. -/
noncomputable def noInfo : Measure (beliefSet Bool) :=
  messageLaw (fun _ : Unit => 1) fun _ => ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num⟩

theorem isProbabilityMeasure_fullInfo : IsProbabilityMeasure fullInfo :=
  isProbabilityMeasure_messageLaw ⟨fun _ => by norm_num, by norm_num⟩ _

theorem isProbabilityMeasure_noInfo : IsProbabilityMeasure noInfo :=
  isProbabilityMeasure_messageLaw ⟨fun _ => zero_le_one, by simp⟩ _

theorem integral_fullInfo (φ : (Bool → ℝ) → ℝ) :
    ∫ q, φ q.1 ∂fullInfo = 1 / 2 * φ (certainty true) + 1 / 2 * φ (certainty false) := by
  rw [fullInfo, integral_messageLaw (fun _ => by norm_num) _ fun q => φ q.1, Fintype.sum_bool]

theorem integral_noInfo (φ : (Bool → ℝ) → ℝ) :
    ∫ q, φ q.1 ∂noInfo = φ fun _ => 1 / 2 := by
  rw [noInfo, integral_messageLaw (fun _ => zero_le_one) _ fun q => φ q.1]
  simp

/-- Full information is more informative than no information, and not conversely. -/
theorem fullInfo_moreInformative :
    MoreInformative fullInfo noInfo ∧ ¬ MoreInformative noInfo fullInfo := by
  constructor
  · intro φ hφ _
    rw [integral_fullInfo, integral_noInfo]
    have h := hφ.2 (certainty_mem true) (certainty_mem false)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • certainty true + (1 / 2 : ℝ) • certainty false =
        fun _ : Bool => (1 / 2 : ℝ) := by
      funext s
      cases s <;> simp [certainty]
    rw [e] at h
    exact h
  · intro h
    have hc : ConvexOn ℝ (beliefSet Bool) fun q => q true ^ 2 := by
      have h1 := (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap
        (LinearMap.proj true : (Bool → ℝ) →ₗ[ℝ] ℝ)
      exact h1.subset (Set.subset_univ _) (convex_beliefSet Bool)
    have h1 := h (fun q => q true ^ 2) hc (by fun_prop)
    rw [integral_fullInfo fun q => q true ^ 2, integral_noInfo fun q => q true ^ 2] at h1
    simp only [certainty] at h1
    norm_num at h1

/-- **Theorem 5.23 is false with the order as printed** (Strzalecki, p. 79): with two states and two
prizes there are `ρ` with full information and `ρ'` without information, with the same utility and
the same prior, such that `μ` is more informative than `μ'`, but the test functions of `ρ` do not
second-order stochastically dominate the test functions of `ρ'`. -/
theorem theorem_5_23_printed_false : ¬ ∀ (v : Bool → ℝ) (μ μ' : Measure (beliefSet Bool))
    (ρ ρ' : SCF (Act Bool Bool)) (b w : Bool), AARep v μ ρ → AARep v μ' ρ' → (∀ z, v z ≤ v b) →
      (∀ z, v w ≤ v z) → (∀ s, ∫ q : beliefSet Bool, q.1 s ∂μ = ∫ q : beliefSet Bool, q.1 s ∂μ') →
        (MoreRandomPrinted b w ρ ρ' ↔ MoreInformative μ μ') := by
  intro h
  have := isProbabilityMeasure_fullInfo
  have := isProbabilityMeasure_noInfo
  let v : Bool → ℝ := fun z => if z then 1 else 0
  have hv : ∃ x y, v x < v y := ⟨false, true, by simp [v]⟩
  obtain ⟨_, ρ, hρ⟩ := exists_aaTieRep hv fullInfo
  obtain ⟨_, ρ', hρ'⟩ := exists_aaTieRep hv noInfo
  have hb : ∀ z, v z ≤ v true := fun z => by cases z <;> simp [v]
  have hw : ∀ z, v false ≤ v z := fun z => by cases z <;> simp [v]
  obtain ⟨h1, h2⟩ := fullInfo_moreInformative
  have h3 := (h v fullInfo noInfo ρ ρ' true false hρ.aaRep hρ'.aaRep hb hw fun s =>
    (theorem_5_23_mean h1 s).symm).2 h1
  exact h2 ((theorem_5_23_printed_reversed hρ.aaRep hρ'.aaRep hb hw).1 h3)

end Strzalecki.CitedResults

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Information and randomness of choice: examples

Strzalecki, *Stochastic Choice Theory*, Section 5.3.4 (pp. 78-79).

* The Normal-Normal model of perception: the probability of the correct choice increases to one as
  the noise vanishes (`claim_5_3_less_noise`, `claim_5_3_no_noise`), but the average choice is
  always half-half (`claim_5_3_average_choice`).
* Example 5.22: more information makes the average choice less random.
* Example 5.24: a lender's approvals reveal the distribution of the lender's posteriors.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory Filter

/-! ### The Normal-Normal model -/

/-- **Less noise leads to less stochastic choice** (Strzalecki, p. 78): if the left weight is
larger, `d = γ(s(l)) - γ(s(r)) > 0`, then the probability `Φ(d / (√2 σ))` of choosing the left
object, see `claim_5_2_thurstone`, is strictly decreasing in the noise `σ`. -/
theorem claim_5_3_less_noise {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (fun σ : ℝ => normalCDF (d / (√2 * σ))) (Set.Ioi 0) := by
  intro σ hσ σ' _ h
  have hσ0 : (0 : ℝ) < σ := hσ
  have h2 : (0 : ℝ) < √2 := by positivity
  exact strictMono_normalCDF (div_lt_div_of_pos_left hd (mul_pos h2 hσ0)
    (mul_lt_mul_of_pos_left h h2))

/-- **As the noise vanishes the choice becomes deterministic** (Strzalecki, p. 78): the probability
`Φ(d / (√2 σ))` of choosing the heavier object converges to one as `σ → 0`. -/
theorem claim_5_3_no_noise {d : ℝ} (hd : 0 < d) :
    Tendsto (fun σ : ℝ => normalCDF (d / (√2 * σ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h1 : Tendsto normalCDF atTop (nhds 1) := by
    have h2 := ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)
    exact h2.congr fun t => (normalCDF_eq_cdf t).symm
  refine h1.comp ?_
  have h3 : ∀ σ : ℝ, d / (√2 * σ) = d / √2 * σ⁻¹ := fun σ => by
    rw [div_mul_eq_div_div, div_eq_mul_inv (d / √2)]
  simp only [h3]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)

/-- **The average choice is half-half however informative the signal is** (Strzalecki, p. 78): if
the states in which the left and in which the right object is heavier, by the same `d`, are equally
likely, an analyst who does not observe the state sees the left object chosen with probability one
half. -/
theorem claim_5_3_average_choice (d σ : ℝ) :
    1 / 2 * normalCDF (d / (√2 * σ)) + 1 / 2 * normalCDF (-d / (√2 * σ)) = 1 / 2 := by
  rw [neg_div, normalCDF_neg]
  ring

/-! ### Example 5.22 -/

variable {S M : Type*} [Fintype S]

/-- The experiment that reveals the cell `c s` of the state `s` in a partition. -/
def partitionExperiment [DecidableEq M] (c : S → M) (s : S) (m : M) : ℝ :=
  if c s = m then 1 else 0

omit [Fintype S] in
theorem isExperiment_partition [DecidableEq M] [Fintype M] (c : S → M) :
    IsExperiment (partitionExperiment c) := fun s => ⟨fun m => by
  rw [partitionExperiment]
  split_ifs <;> norm_num, by simp [partitionExperiment]⟩

open Classical in
/-- The probability, for an analyst who does not observe the state, of a message after which the act
`x` is strictly better than the act `y`. -/
noncomputable def averageStrict [Fintype M] {X : Type*} (p : S → ℝ) (β : S → M → ℝ)
    (v : X → S → ℝ) (x y : X) : ℝ :=
  ∑ m with expectedUtility v (posterior p β m) y < expectedUtility v (posterior p β m) x,
    messageProb p β m

/-- Expected utilities at a posterior are compared with the joint probabilities. -/
theorem expectedUtility_posterior_lt {X : Type*} {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {β : S → M → ℝ}
    {m : M} (hβ : ∀ s, 0 ≤ β s m) (h : 0 < messageProb p β m) (v : X → S → ℝ) (x y : X) :
    expectedUtility v (posterior p β m) y < expectedUtility v (posterior p β m) x ↔
      ∑ s, p s * β s m * v y s < ∑ s, p s * β s m * v x s := by
  have e : ∀ z, ∑ s, p s * β s m * v z s =
      messageProb p β m * expectedUtility v (posterior p β m) z := fun z => by
    rw [expectedUtility, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, messageProb_mul_posterior hp hβ s]
  rw [e, e]
  exact (mul_lt_mul_iff_right₀ h).symm

/-- The prior `(.49, .01, .01, .49)` of Example 5.22. -/
noncomputable def priorExample : Fin 4 → ℝ := ![49 / 100, 1 / 100, 1 / 100, 49 / 100]

/-- Table 5.1: the payoffs of the acts `f` (index `0`) and `g` (index `1`). -/
def payoffExample : Fin 2 → Fin 4 → ℝ := ![![1, 0, 0, 1], ![0, 1, 50, 0]]

theorem priorExample_mem : priorExample ∈ beliefSet (Fin 4) := by
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s <;> simp [priorExample] <;> norm_num
  · simp only [priorExample, Fin.sum_univ_four, Matrix.cons_val]
    norm_num

/-- **Example 5.22** (Strzalecki, p. 78): the first experiment reveals whether the state is in
`{s₁, s₂}` or in `{s₃, s₄}`, the second one reveals the state. For an analyst who does not observe
the state, `f` and `g` are chosen with the probabilities `(.5, .5)` in the first case and
`(.98, .02)` in the second one. There are no ties: the act that is counted is strictly better. -/
theorem example_5_22 :
    averageStrict priorExample (partitionExperiment ![(0 : Fin 2), 0, 1, 1]) payoffExample 0 1 =
      1 / 2 ∧
    averageStrict priorExample (partitionExperiment ![(0 : Fin 2), 0, 1, 1]) payoffExample 1 0 =
      1 / 2 ∧
    averageStrict priorExample (partitionExperiment (id : Fin 4 → Fin 4)) payoffExample 0 1 =
      98 / 100 ∧
    averageStrict priorExample (partitionExperiment (id : Fin 4 → Fin 4)) payoffExample 1 0 =
      2 / 100 := by
  classical
  have h1 : ∀ m : Fin 2, messageProb priorExample
      (partitionExperiment ![(0 : Fin 2), 0, 1, 1]) m = 1 / 2 := by
    intro m
    fin_cases m <;> simp [messageProb, priorExample, partitionExperiment, Fin.sum_univ_four] <;>
      norm_num
  have h2 : ∀ m : Fin 4, messageProb priorExample
      (partitionExperiment (id : Fin 4 → Fin 4)) m = priorExample m := by
    intro m
    simp [messageProb, partitionExperiment]
  have hpos : ∀ m, 0 < priorExample m := by
    intro m
    fin_cases m <;> simp [priorExample]
  have c1 := fun (m : Fin 2) (x y : Fin 2) => expectedUtility_posterior_lt priorExample_mem.1
    (fun s => (isExperiment_partition ![(0 : Fin 2), 0, 1, 1] s).1 m)
    (by rw [h1]; norm_num) payoffExample x y
  have c2 := fun (m : Fin 4) (x y : Fin 2) => expectedUtility_posterior_lt priorExample_mem.1
    (fun s => (isExperiment_partition (id : Fin 4 → Fin 4) s).1 m)
    (by rw [h2]; exact hpos m) payoffExample x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [averageStrict, c1, h1, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_four]
    simp [priorExample, payoffExample, partitionExperiment]
    norm_num
  · simp only [averageStrict, c1, h1, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_four]
    simp [priorExample, payoffExample, partitionExperiment]
    norm_num
  · simp only [averageStrict, c2, h2, Finset.sum_filter, Fin.sum_univ_four]
    simp [priorExample, payoffExample, partitionExperiment]
    norm_num
  · simp only [averageStrict, c2, h2, Finset.sum_filter, Fin.sum_univ_four]
    simp [priorExample, payoffExample, partitionExperiment]
    norm_num

/-! ### Example 5.24 -/

/-- **Representations modulo ties exist for an arbitrary set of prizes**: ties are broken with equal
probabilities. (The axioms are not claimed for this rule.) -/
theorem exists_aaRep {Z : Type*} {v : Z → ℝ} (hv : ∃ x y, v x < v y) (μ : Measure (beliefSet S))
    [hμ : IsProbabilityMeasure μ] : ∃ ρ : SCF (Act S Z), AARep v μ ρ := by
  classical
  let τ : SCF (Act S Z) :=
    { P := fun A f => if f ∈ A then (A.card : ℝ)⁻¹ else 0
      nonneg := fun A f => by
        split_ifs
        exacts [by positivity, le_rfl]
      eq_zero := fun A f hf => ite_eq_right hf
      sum_eq_one := fun A hA => by
        rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hA.card_pos.ne') }
  let ρ : SCF (Act S Z) :=
    { P := fun A f => ∫ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f ∂μ
      nonneg := fun A f => integral_nonneg fun q => τ.nonneg _ _
      eq_zero := fun A f hf => by
        have h1 : ∀ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f = 0 := fun q =>
          τ.eq_zero _ _ fun h => hf (mem_maximizers.1 h).1
        simp only [h1, integral_zero]
      sum_eq_one := fun A hA => by
        rw [← integral_finsetSum _ fun f _ => integrable_tie v μ τ A f]
        have h1 : ∀ q : beliefSet S, ∑ f ∈ A, τ.P (maximizers (aaValue v q) A) f = 1 :=
          fun q => by
            rw [← τ.sum_eq_one _ (maximizers_nonempty (aaValue v q) hA)]
            exact (Finset.sum_subset (fun f hf => (mem_maximizers.1 hf).1)
              fun f _ hf => τ.eq_zero _ _ hf).symm
        simp only [h1, integral_const, probReal_univ, smul_eq_mul, mul_one] }
  refine ⟨ρ, hμ, hv, fun A f hf => ?_, fun A f hf => ?_⟩
  · change _ ≤ ∫ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f ∂μ
    have hm := (isOpen_uniqueBestBeliefs v A f).measurableSet
    rw [← integral_indicator_one hm]
    refine integral_mono ((integrable_const 1).indicator hm) (integrable_tie v μ τ A f) fun q => ?_
    by_cases hq : q ∈ uniqueBestBeliefs v A f
    · have e : maximizers (aaValue v q) A = {f} := by
        ext g
        rw [mem_maximizers_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hg, h2⟩
          by_contra hne
          exact absurd (h2 f hf) (not_le.2 (hq g hg hne))
        · rintro rfl
          exact ⟨hf, uniqueBest_subset v A g hq⟩
      have h1 := τ.sum_eq_one {f} ⟨f, Finset.mem_singleton_self f⟩
      rw [Finset.sum_singleton] at h1
      simp only [Set.indicator_of_mem hq, e, h1, Pi.one_apply, le_refl]
    · simp only [Set.indicator_of_notMem hq]
      exact τ.nonneg _ _
  · change ∫ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f ∂μ ≤ _
    have hm := (isClosed_bestBeliefs v A f).measurableSet
    rw [← integral_indicator_one hm]
    refine integral_mono (integrable_tie v μ τ A f) ((integrable_const 1).indicator hm) fun q => ?_
    by_cases hq : q ∈ bestBeliefs v A f
    · simp only [Set.indicator_of_mem hq, Pi.one_apply]
      exact actProb_le_one τ (mem_maximizers_iff.2 ⟨hf, hq⟩)
    · simp only [Set.indicator_of_notMem hq]
      exact (τ.eq_zero _ _ fun h => hq (mem_maximizers_iff.1 h).2).le

/-- Approving the loan in Example 5.24: the payoff is one without default (state `0`) and zero with
default (state `1`). -/
noncomputable def approveAct : Act (Fin 2) ℝ := ![pointMass 1, pointMass 0]

/-- Declining the loan in Example 5.24: the payoff is `1 - α` in both states. -/
noncomputable def declineAct (α : ℝ) : Act (Fin 2) ℝ := constAct (Fin 2) (pointMass (1 - α))

/-- **The lender approves iff the probability of no default is at least `1 - α`** (Strzalecki,
p. 79). The lender is risk neutral, `v(x) = x`. -/
theorem example_5_24_threshold (q : beliefSet (Fin 2)) (α : ℝ) :
    aaValue id q approveAct - aaValue id q (declineAct α) = q.1 0 - (1 - α) := by
  rw [declineAct, aaValue_const id q.2.2, EU_pointMass, aaValue, Fin.sum_univ_two]
  simp [approveAct, EU_pointMass]

theorem approveAct_ne (α : ℝ) : approveAct ≠ declineAct α := fun h => by
  have h0 : pointMass (1 : ℝ) = pointMass (1 - α) := congrFun h 0
  have h1 : pointMass (0 : ℝ) = pointMass (1 - α) := congrFun h 1
  exact one_ne_zero (pointMass_injective (h0.trans h1.symm))

open Classical in
/-- **Example 5.24, the approval probability** (Strzalecki, p. 79): the lender with the information
`μ` approves with the probability `μ{q : q(0) ≥ 1 - α}`, up to ties `q(0) = 1 - α`. -/
theorem example_5_24 {μ : Measure (beliefSet (Fin 2))} {ρ : SCF (Act (Fin 2) ℝ)}
    (h : AARep id μ ρ) (α : ℝ) :
    μ.real {q | 1 - α < q.1 0} ≤ ρ.P {approveAct, declineAct α} approveAct ∧
      ρ.P {approveAct, declineAct α} approveAct ≤ μ.real {q | 1 - α ≤ q.1 0} := by
  have := h.prob
  have hf : approveAct ∈ ({approveAct, declineAct α} : Finset (Act (Fin 2) ℝ)) := by simp
  refine ⟨le_trans (measureReal_mono ?_) (h.lower _ _ hf),
    (h.upper _ _ hf).trans (measureReal_mono ?_)⟩
  · intro q hq g hg hne
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.1 hg, ← sub_pos, example_5_24_threshold]
      exact sub_pos.2 hq
  · intro q hq
    have h1 := sub_nonneg.2 (hq (declineAct α) (by simp))
    rw [example_5_24_threshold] at h1
    exact sub_nonneg.1 h1

open Classical in
/-- **Example 5.24, identification** (Strzalecki, p. 79): if the regulator can vary `α` in `[0, 1]`,
the approval probabilities determine the distribution `μ` of the lender's posteriors. -/
theorem example_5_24_identification {μ μ' : Measure (beliefSet (Fin 2))}
    {ρ ρ' : SCF (Act (Fin 2) ℝ)} (h : AARep id μ ρ) (h' : AARep id μ' ρ')
    (he : ∀ α ∈ Set.Icc (0 : ℝ) 1, ρ.P {approveAct, declineAct α} approveAct =
      ρ'.P {approveAct, declineAct α} approveAct) : μ = μ' := by
  have := h.prob
  have := h'.prob
  have := compactSpace_beliefSet (S := Fin 2)
  have hc : Continuous fun q : beliefSet (Fin 2) => q.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have hinj : Function.Injective fun q : beliefSet (Fin 2) => q.1 0 := by
    intro q r hqr
    have h1 := q.2.2
    have h2 := r.2.2
    rw [Fin.sum_univ_two] at h1 h2
    have h3 : q.1 0 = r.1 0 := hqr
    refine Subtype.ext (funext fun s => ?_)
    fin_cases s
    · exact h3
    · change q.1 1 = r.1 1
      linarith
  have key : ∀ {ν ν' : Measure (beliefSet (Fin 2))} {σ σ' : SCF (Act (Fin 2) ℝ)},
      AARep id ν σ → AARep id ν' σ' → (∀ α ∈ Set.Icc (0 : ℝ) 1,
        σ.P {approveAct, declineAct α} approveAct = σ'.P {approveAct, declineAct α} approveAct) →
      ∀ c, (ν.map fun q => q.1 0) (Set.Ioi c) ≤ (ν'.map fun q => q.1 0) (Set.Ici c) := by
    intro ν ν' σ σ' hν hν' hσ c
    have := hν.prob
    have := hν'.prob
    rw [Measure.map_apply hc.measurable measurableSet_Ioi,
      Measure.map_apply hc.measurable measurableSet_Ici]
    by_cases h0 : c < 0
    · have e : (fun q : beliefSet (Fin 2) => q.1 0) ⁻¹' Set.Ici c = Set.univ :=
        Set.eq_univ_of_forall fun q => h0.le.trans (q.2.1 0)
      rw [e, measure_univ]
      exact prob_le_one
    by_cases h1 : 1 < c
    · have e : (fun q : beliefSet (Fin 2) => q.1 0) ⁻¹' Set.Ioi c = ∅ :=
        Set.eq_empty_of_forall_notMem fun q hq =>
          absurd (lt_trans h1 hq) (not_lt.2 (beliefSet_le_one q.2 0))
      rw [e, measure_empty]
      exact zero_le
    have h2 := (example_5_24 hν (1 - c)).1
    have h3 := (example_5_24 hν' (1 - c)).2
    rw [hσ (1 - c) ⟨by linarith, by linarith⟩] at h2
    simp only [sub_sub_cancel] at h2 h3
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (h2.trans h3)
  refine (hc.isClosedEmbedding hinj).measurableEmbedding.map_injective ?_
  have := Measure.isFiniteMeasure_map μ fun q : beliefSet (Fin 2) => q.1 0
  have := Measure.isFiniteMeasure_map μ' fun q : beliefSet (Fin 2) => q.1 0
  exact Measure.ext_of_Ici _ _ fun c => le_antisymm (measure_Ici_le_of_Ioi (key h h' he) c)
    (measure_Ici_le_of_Ioi (key h' h fun α hα => (he α hα).symm) c)

end Strzalecki.CitedResults

set_option linter.style.longLine false
#print axioms Strzalecki.CitedResults.Act
#print axioms Strzalecki.CitedResults.constAct
#print axioms Strzalecki.CitedResults.mixAct
#print axioms Strzalecki.CitedResults.mixAct_eq_mix
#print axioms Strzalecki.CitedResults.mixAct_one
#print axioms Strzalecki.CitedResults.mixAct_zero
#print axioms Strzalecki.CitedResults.mixAct_const
#print axioms Strzalecki.CitedResults.mixAct_left_injective
#print axioms Strzalecki.CitedResults.constAct_injective
#print axioms Strzalecki.CitedResults.aaValue
#print axioms Strzalecki.CitedResults.aaValue_eq_subjective
#print axioms Strzalecki.CitedResults.claim_5_3_linear
#print axioms Strzalecki.CitedResults.aaValue_const
#print axioms Strzalecki.CitedResults.aaValue_affine
#print axioms Strzalecki.CitedResults.aaValue_mono
#print axioms Strzalecki.CitedResults.claim_5_3_no_identification
#print axioms Strzalecki.CitedResults.footnote_9
#print axioms Strzalecki.CitedResults.ActIndependence
#print axioms Strzalecki.CitedResults.ActMonotonicity
#print axioms Strzalecki.CitedResults.ActMixtureContinuousPref
#print axioms Strzalecki.CitedResults.ActArchimedean
#print axioms Strzalecki.CitedResults.AAPrefRep
#print axioms Strzalecki.CitedResults.AAPrefRep.mk
#print axioms Strzalecki.CitedResults.AAPrefRep.belief
#print axioms Strzalecki.CitedResults.AAPrefRep.represents
#print axioms Strzalecki.CitedResults.AAPrefRep.isPreference
#print axioms Strzalecki.CitedResults.AAPrefRep.independence
#print axioms Strzalecki.CitedResults.AAPrefRep.monotonicity
#print axioms Strzalecki.CitedResults.AAPrefRep.mixtureContinuous
#print axioms Strzalecki.CitedResults.ActMixtureContinuousPref.archimedean
#print axioms Strzalecki.CitedResults.exists_affine_of_monotone
#print axioms Strzalecki.CitedResults.exists_aaPrefRep
#print axioms Strzalecki.CitedResults.theorem_5_14
#print axioms Strzalecki.CitedResults.theorem_5_14_archimedean
#print axioms Strzalecki.CitedResults.theorem_5_14_unique
#print axioms Strzalecki.CitedResults.theorem_5_14_instance
#print axioms Strzalecki.CitedResults.mixActMenus
#print axioms Strzalecki.CitedResults.mem_mixActMenus
#print axioms Strzalecki.CitedResults.mixAct_mem
#print axioms Strzalecki.CitedResults.mixActMenus_nonempty
#print axioms Strzalecki.CitedResults.constMenu
#print axioms Strzalecki.CitedResults.mem_constMenu
#print axioms Strzalecki.CitedResults.constMenu_mem
#print axioms Strzalecki.CitedResults.actVec
#print axioms Strzalecki.CitedResults.actVec_injective
#print axioms Strzalecki.CitedResults.actVec_mix
#print axioms Strzalecki.CitedResults.ActLinearity
#print axioms Strzalecki.CitedResults.IsExtremeAct
#print axioms Strzalecki.CitedResults.ActExtremeness
#print axioms Strzalecki.CitedResults.actExtremeness_iff
#print axioms Strzalecki.CitedResults.actPoint
#print axioms Strzalecki.CitedResults.actPoint_injective
#print axioms Strzalecki.CitedResults.actPoint_surjective
#print axioms Strzalecki.CitedResults.continuous_actPoint_mix
#print axioms Strzalecki.CitedResults.actExpect
#print axioms Strzalecki.CitedResults.ActMixtureContinuity
#print axioms Strzalecki.CitedResults.ActContinuity
#print axioms Strzalecki.CitedResults.ActContinuity.mixture
#print axioms Strzalecki.CitedResults.StateDominance
#print axioms Strzalecki.CitedResults.DeterministicTastes
#print axioms Strzalecki.CitedResults.LuAxioms
#print axioms Strzalecki.CitedResults.LuAxioms.mk
#print axioms Strzalecki.CitedResults.LuAxioms.regularity
#print axioms Strzalecki.CitedResults.LuAxioms.linearity
#print axioms Strzalecki.CitedResults.LuAxioms.extremeness
#print axioms Strzalecki.CitedResults.LuAxioms.mixtureContinuity
#print axioms Strzalecki.CitedResults.LuAxioms.dominance
#print axioms Strzalecki.CitedResults.LuAxioms.tastes
#print axioms Strzalecki.CitedResults.LuAxiomsPrinted
#print axioms Strzalecki.CitedResults.LuAxiomsPrinted.mk
#print axioms Strzalecki.CitedResults.LuAxiomsPrinted.regularity
#print axioms Strzalecki.CitedResults.LuAxiomsPrinted.linearity
#print axioms Strzalecki.CitedResults.LuAxiomsPrinted.extremeness
#print axioms Strzalecki.CitedResults.LuAxiomsPrinted.continuity
#print axioms Strzalecki.CitedResults.LuAxiomsPrinted.dominance
#print axioms Strzalecki.CitedResults.LuAxiomsPrinted.tastes
#print axioms Strzalecki.CitedResults.LuAxiomsPrinted.luAxioms
#print axioms Strzalecki.CitedResults.bestBeliefs
#print axioms Strzalecki.CitedResults.uniqueBestBeliefs
#print axioms Strzalecki.CitedResults.uniqueBest_subset
#print axioms Strzalecki.CitedResults.continuous_aaValue
#print axioms Strzalecki.CitedResults.isClosed_bestBeliefs
#print axioms Strzalecki.CitedResults.isOpen_uniqueBestBeliefs
#print axioms Strzalecki.CitedResults.AARepPrinted
#print axioms Strzalecki.CitedResults.AARepPrinted.mk
#print axioms Strzalecki.CitedResults.AARepPrinted.prob
#print axioms Strzalecki.CitedResults.AARepPrinted.eq
#print axioms Strzalecki.CitedResults.AARep
#print axioms Strzalecki.CitedResults.AARep.mk
#print axioms Strzalecki.CitedResults.AARep.prob
#print axioms Strzalecki.CitedResults.AARep.nonconst
#print axioms Strzalecki.CitedResults.AARep.lower
#print axioms Strzalecki.CitedResults.AARep.upper
#print axioms Strzalecki.CitedResults.beliefSet_nonempty
#print axioms Strzalecki.CitedResults.AARep.constant_one
#print axioms Strzalecki.CitedResults.actProb_le_one
#print axioms Strzalecki.CitedResults.prob_eq_zero_of_one
#print axioms Strzalecki.CitedResults.prob_eq_one_of_zero
#print axioms Strzalecki.CitedResults.mem_convexHull_face
#print axioms Strzalecki.CitedResults.aaLinear
#print axioms Strzalecki.CitedResults.aaLinear_actVec
#print axioms Strzalecki.CitedResults.not_isExtremeAct_maximizers
#print axioms Strzalecki.CitedResults.ActPrize
#print axioms Strzalecki.CitedResults.ofWeights
#print axioms Strzalecki.CitedResults.ofWeights_apply
#print axioms Strzalecki.CitedResults.sum_weights
#print axioms Strzalecki.CitedResults.toActFun
#print axioms Strzalecki.CitedResults.toActFun_base
#print axioms Strzalecki.CitedResults.toActFun_ne
#print axioms Strzalecki.CitedResults.sum_toActFun
#print axioms Strzalecki.CitedResults.sum_state_le
#print axioms Strzalecki.CitedResults.toActFun_nonneg
#print axioms Strzalecki.CitedResults.toAct
#print axioms Strzalecki.CitedResults.toAct_weights
#print axioms Strzalecki.CitedResults.toActFun_combination
#print axioms Strzalecki.CitedResults.toAct_mix
#print axioms Strzalecki.CitedResults.toAct_injective
#print axioms Strzalecki.CitedResults.shrink
#print axioms Strzalecki.CitedResults.shrink_pos
#print axioms Strzalecki.CitedResults.shrink_lt_one
#print axioms Strzalecki.CitedResults.shrink_mul_card
#print axioms Strzalecki.CitedResults.ofActFun
#print axioms Strzalecki.CitedResults.ofActFun_nonneg
#print axioms Strzalecki.CitedResults.ofAct
#print axioms Strzalecki.CitedResults.ofAct_weights
#print axioms Strzalecki.CitedResults.toAct_ofAct
#print axioms Strzalecki.CitedResults.stateUtility
#print axioms Strzalecki.CitedResults.sdValue
#print axioms Strzalecki.CitedResults.EU_ofAct
#print axioms Strzalecki.CitedResults.actEvent
#print axioms Strzalecki.CitedResults.actAlgebra
#print axioms Strzalecki.CitedResults.actEvent_mem
#print axioms Strzalecki.CitedResults.preimage_actEvent
#print axioms Strzalecki.CitedResults.restrictSCF
#print axioms Strzalecki.CitedResults.map_mixMenus
#print axioms Strzalecki.CitedResults.restrictSCF_regularity
#print axioms Strzalecki.CitedResults.restrictSCF_linearity
#print axioms Strzalecki.CitedResults.toActLinear
#print axioms Strzalecki.CitedResults.restrictSCF_extremeness
#print axioms Strzalecki.CitedResults.isClosedEmbedding_toAct
#print axioms Strzalecki.CitedResults.restrictSCF_mixtureContinuity
#print axioms Strzalecki.CitedResults.claim_5_3_random_linear
#print axioms Strzalecki.CitedResults.LexLT
#print axioms Strzalecki.CitedResults.lexLT_irrefl
#print axioms Strzalecki.CitedResults.lexLT_asymm
#print axioms Strzalecki.CitedResults.lexLT_total
#print axioms Strzalecki.CitedResults.lexLT_append
#print axioms Strzalecki.CitedResults.lexLT_combination
#print axioms Strzalecki.CitedResults.exists_lexMax
#print axioms Strzalecki.CitedResults.Separates
#print axioms Strzalecki.CitedResults.IsLexBest
#print axioms Strzalecki.CitedResults.Separates.total
#print axioms Strzalecki.CitedResults.Separates.exists_best
#print axioms Strzalecki.CitedResults.IsLexBest.unique
#print axioms Strzalecki.CitedResults.lexSCF
#print axioms Strzalecki.CitedResults.lexSCF_one
#print axioms Strzalecki.CitedResults.lexSCF_zero
#print axioms Strzalecki.CitedResults.isLexBest_of_one
#print axioms Strzalecki.CitedResults.lexSCF_regularity
#print axioms Strzalecki.CitedResults.IsLexBest.mix
#print axioms Strzalecki.CitedResults.lexSCF_linearity
#print axioms Strzalecki.CitedResults.lexSCF_extremeness
#print axioms Strzalecki.CitedResults.lexSCF_expect
#print axioms Strzalecki.CitedResults.lexSCF_mixtureContinuity
#print axioms Strzalecki.CitedResults.lexSCF_tastes
#print axioms Strzalecki.CitedResults.stateSum
#print axioms Strzalecki.CitedResults.stateSum_apply
#print axioms Strzalecki.CitedResults.lexLT_of_states
#print axioms Strzalecki.CitedResults.prizeList
#print axioms Strzalecki.CitedResults.actList
#print axioms Strzalecki.CitedResults.separates_actList
#print axioms Strzalecki.CitedResults.prizeList_total
#print axioms Strzalecki.CitedResults.actList_of_states
#print axioms Strzalecki.CitedResults.lexSCF_dominance
#print axioms Strzalecki.CitedResults.IsTieBreaker
#print axioms Strzalecki.CitedResults.IsTieBreaker.mk
#print axioms Strzalecki.CitedResults.IsTieBreaker.axioms
#print axioms Strzalecki.CitedResults.IsTieBreaker.respects
#print axioms Strzalecki.CitedResults.exists_tieBreaker
#print axioms Strzalecki.CitedResults.mem_maximizers_iff
#print axioms Strzalecki.CitedResults.measurable_maximizers₂
#print axioms Strzalecki.CitedResults.measurable_maximizers
#print axioms Strzalecki.CitedResults.integrable_tie
#print axioms Strzalecki.CitedResults.maximizers_mixActMenus
#print axioms Strzalecki.CitedResults.maximizers_singleton_act
#print axioms Strzalecki.CitedResults.maximizers_act_regular
#print axioms Strzalecki.CitedResults.maximizers_constant
#print axioms Strzalecki.CitedResults.AATieRep
#print axioms Strzalecki.CitedResults.AATieRep.mk
#print axioms Strzalecki.CitedResults.AATieRep.prob
#print axioms Strzalecki.CitedResults.AATieRep.nonconst
#print axioms Strzalecki.CitedResults.AATieRep.tie
#print axioms Strzalecki.CitedResults.AATieRep.eq
#print axioms Strzalecki.CitedResults.exists_aaTieRep_of_tie
#print axioms Strzalecki.CitedResults.exists_aaTieRep
#print axioms Strzalecki.CitedResults.AATieRep.aaRep
#print axioms Strzalecki.CitedResults.AATieRep.regularity
#print axioms Strzalecki.CitedResults.AATieRep.linearity
#print axioms Strzalecki.CitedResults.AATieRep.extremeness
#print axioms Strzalecki.CitedResults.AATieRep.actExpect_eq
#print axioms Strzalecki.CitedResults.abs_actExpect_le
#print axioms Strzalecki.CitedResults.exists_abs_le
#print axioms Strzalecki.CitedResults.AATieRep.mixtureContinuity
#print axioms Strzalecki.CitedResults.AATieRep.constant_eq
#print axioms Strzalecki.CitedResults.AATieRep.tastes
#print axioms Strzalecki.CitedResults.constMenu_const
#print axioms Strzalecki.CitedResults.AATieRep.dominance
#print axioms Strzalecki.CitedResults.theorem_5_18_necessity
#print axioms Strzalecki.CitedResults.isClosed_beliefSet
#print axioms Strzalecki.CitedResults.isCompact_beliefSet
#print axioms Strzalecki.CitedResults.compactSpace_beliefSet
#print axioms Strzalecki.CitedResults.binaryLottery
#print axioms Strzalecki.CitedResults.EU_binaryLottery
#print axioms Strzalecki.CitedResults.aaValue_binary
#print axioms Strzalecki.CitedResults.exists_halfspace_acts
#print axioms Strzalecki.CitedResults.AARep.affine
#print axioms Strzalecki.CitedResults.AARep.not_opposite
#print axioms Strzalecki.CitedResults.exists_affine_of_not_opposite
#print axioms Strzalecki.CitedResults.AARep.utility_unique
#print axioms Strzalecki.CitedResults.measure_Ici_le_of_Ioi
#print axioms Strzalecki.CitedResults.beliefMeasure_ext
#print axioms Strzalecki.CitedResults.AARep.halfspace_le
#print axioms Strzalecki.CitedResults.theorem_5_18_unique
#print axioms Strzalecki.CitedResults.theorem_5_18_affine
#print axioms Strzalecki.CitedResults.normUtilities
#print axioms Strzalecki.CitedResults.compactSpace_normUtilities
#print axioms Strzalecki.CitedResults.exists_normalize
#print axioms Strzalecki.CitedResults.sdValue_affine
#print axioms Strzalecki.CitedResults.normBest
#print axioms Strzalecki.CitedResults.continuous_sdValue
#print axioms Strzalecki.CitedResults.isClosed_normBest
#print axioms Strzalecki.CitedResults.isOpen_normUnique
#print axioms Strzalecki.CitedResults.oneStateAct
#print axioms Strzalecki.CitedResults.sdValue_oneState
#print axioms Strzalecki.CitedResults.oneStateAct_injective
#print axioms Strzalecki.CitedResults.LuAxioms.oneState
#print axioms Strzalecki.CitedResults.exists_normalized_finite
#print axioms Strzalecki.CitedResults.exists_normalized_measure
#print axioms Strzalecki.CitedResults.theorem_5_18_sufficiency
#print axioms Strzalecki.CitedResults.AARepPrinted.tie_null
#print axioms Strzalecki.CitedResults.definition_5_15_printed_false
#print axioms Strzalecki.CitedResults.AARep.printed
#print axioms Strzalecki.CitedResults.AARepPrinted.nonconst
#print axioms Strzalecki.CitedResults.AARepPrinted.aaRep
#print axioms Strzalecki.CitedResults.AARepPrinted.tieRep
#print axioms Strzalecki.CitedResults.abs_aaValue_sub_le
#print axioms Strzalecki.CitedResults.gapBeliefs
#print axioms Strzalecki.CitedResults.measurableSet_gapBeliefs
#print axioms Strzalecki.CitedResults.AARepPrinted.exists_gap
#print axioms Strzalecki.CitedResults.abs_actExpect_sub_le
#print axioms Strzalecki.CitedResults.AARepPrinted.continuity
#print axioms Strzalecki.CitedResults.exists_aaRepPrinted
#print axioms Strzalecki.CitedResults.boolBelief
#print axioms Strzalecki.CitedResults.continuous_boolBelief
#print axioms Strzalecki.CitedResults.boolBelief_hyperplane
#print axioms Strzalecki.CitedResults.definition_5_15_instance
#print axioms Strzalecki.CitedResults.AARep.printed_of_continuity
#print axioms Strzalecki.CitedResults.subsingleton_act
#print axioms Strzalecki.CitedResults.prob_eq_one_of_subsingleton
#print axioms Strzalecki.CitedResults.luAxiomsPrinted_of_subsingleton
#print axioms Strzalecki.CitedResults.aaRepPrinted_of_subsingleton
#print axioms Strzalecki.CitedResults.theorem_5_18_printed
#print axioms Strzalecki.CitedResults.theorem_5_18_printed_unique
#print axioms Strzalecki.CitedResults.luAxiomsPrinted_instance
#print axioms Strzalecki.CitedResults.theorem_5_18_printed_empty
#print axioms Strzalecki.CitedResults.theorem_5_18
#print axioms Strzalecki.CitedResults.averageSCF
#print axioms Strzalecki.CitedResults.averageSCF_axioms
#print axioms Strzalecki.CitedResults.claim_5_3_needs_5_17
#print axioms Strzalecki.CitedResults.claim_5_3_needs_5_16
#print axioms Strzalecki.CitedResults.StateSCF
#print axioms Strzalecki.CitedResults.StateIndependentTastes
#print axioms Strzalecki.CitedResults.BayesConsistent
#print axioms Strzalecki.CitedResults.BayesActRep
#print axioms Strzalecki.CitedResults.BayesActRep.mk
#print axioms Strzalecki.CitedResults.BayesActRep.experiment
#print axioms Strzalecki.CitedResults.BayesActRep.nonconst
#print axioms Strzalecki.CitedResults.BayesActRep.lower
#print axioms Strzalecki.CitedResults.BayesActRep.upper
#print axioms Strzalecki.CitedResults.measureReal_eq_sum_of_support
#print axioms Strzalecki.CitedResults.messageLaw
#print axioms Strzalecki.CitedResults.messageLaw_apply
#print axioms Strzalecki.CitedResults.messageLaw_real
#print axioms Strzalecki.CitedResults.isProbabilityMeasure_messageLaw
#print axioms Strzalecki.CitedResults.integral_messageLaw
#print axioms Strzalecki.CitedResults.AARep.le_of_one
#print axioms Strzalecki.CitedResults.StateIndependentTastes.common_utility
#print axioms Strzalecki.CitedResults.proposition_5_21_rep
#print axioms Strzalecki.CitedResults.proposition_5_21
#print axioms Strzalecki.CitedResults.posteriorLaw
#print axioms Strzalecki.CitedResults.condition_5_20_necessary
#print axioms Strzalecki.CitedResults.proposition_5_21_converse
#print axioms Strzalecki.CitedResults.exists_bayesActRep
#print axioms Strzalecki.CitedResults.testAct
#print axioms Strzalecki.CitedResults.testFunction
#print axioms Strzalecki.CitedResults.MoreRandom
#print axioms Strzalecki.CitedResults.MoreRandomPrinted
#print axioms Strzalecki.CitedResults.moreRandomPrinted_iff
#print axioms Strzalecki.CitedResults.MoreInformative
#print axioms Strzalecki.CitedResults.claim_5_3_test_act
#print axioms Strzalecki.CitedResults.claim_5_3_best_act
#print axioms Strzalecki.CitedResults.actMenuValue
#print axioms Strzalecki.CitedResults.le_actMenuValue_iff
#print axioms Strzalecki.CitedResults.actMenuValue_le_iff
#print axioms Strzalecki.CitedResults.continuous_actMenuValue
#print axioms Strzalecki.CitedResults.convexOn_actMenuValue
#print axioms Strzalecki.CitedResults.EU_mem_unit
#print axioms Strzalecki.CitedResults.aaValue_mem_unit
#print axioms Strzalecki.CitedResults.AARep.testFunction_bounds
#print axioms Strzalecki.CitedResults.claim_5_3_test_monotone
#print axioms Strzalecki.CitedResults.AARep.integral_testFunction
#print axioms Strzalecki.CitedResults.integrable_belief
#print axioms Strzalecki.CitedResults.MoreInformative.moreRandom
#print axioms Strzalecki.CitedResults.MoreRandom.integral_sup_le
#print axioms Strzalecki.CitedResults.exists_sup_approx
#print axioms Strzalecki.CitedResults.MoreRandom.moreInformative
#print axioms Strzalecki.CitedResults.theorem_5_23
#print axioms Strzalecki.CitedResults.theorem_5_23_printed_reversed
#print axioms Strzalecki.CitedResults.theorem_5_23_mean
#print axioms Strzalecki.CitedResults.lawMeasure
#print axioms Strzalecki.CitedResults.integral_lawMeasure
#print axioms Strzalecki.CitedResults.moreInformative_iff_isDilation
#print axioms Strzalecki.CitedResults.fullInfo
#print axioms Strzalecki.CitedResults.noInfo
#print axioms Strzalecki.CitedResults.isProbabilityMeasure_fullInfo
#print axioms Strzalecki.CitedResults.isProbabilityMeasure_noInfo
#print axioms Strzalecki.CitedResults.integral_fullInfo
#print axioms Strzalecki.CitedResults.integral_noInfo
#print axioms Strzalecki.CitedResults.fullInfo_moreInformative
#print axioms Strzalecki.CitedResults.theorem_5_23_printed_false
#print axioms Strzalecki.CitedResults.claim_5_3_less_noise
#print axioms Strzalecki.CitedResults.claim_5_3_no_noise
#print axioms Strzalecki.CitedResults.claim_5_3_average_choice
#print axioms Strzalecki.CitedResults.partitionExperiment
#print axioms Strzalecki.CitedResults.isExperiment_partition
#print axioms Strzalecki.CitedResults.averageStrict
#print axioms Strzalecki.CitedResults.expectedUtility_posterior_lt
#print axioms Strzalecki.CitedResults.priorExample
#print axioms Strzalecki.CitedResults.payoffExample
#print axioms Strzalecki.CitedResults.priorExample_mem
#print axioms Strzalecki.CitedResults.example_5_22
#print axioms Strzalecki.CitedResults.exists_aaRep
#print axioms Strzalecki.CitedResults.approveAct
#print axioms Strzalecki.CitedResults.declineAct
#print axioms Strzalecki.CitedResults.example_5_24_threshold
#print axioms Strzalecki.CitedResults.approveAct_ne
#print axioms Strzalecki.CitedResults.example_5_24
#print axioms Strzalecki.CitedResults.example_5_24_identification
