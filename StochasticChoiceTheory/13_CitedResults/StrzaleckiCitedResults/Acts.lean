/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.Relations
import ChoiceUnderUncertainty.AnscombeAumann
import StrzaleckiBayesianChoice.Experiments
import StrzaleckiStochasticRisk.ExpectedUtilityTheory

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
