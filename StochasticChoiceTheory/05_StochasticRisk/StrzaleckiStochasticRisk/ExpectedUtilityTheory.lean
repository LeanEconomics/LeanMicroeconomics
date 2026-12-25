/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.Relations
import ChoiceUnderUncertainty.AffineUniqueness
import ChoiceUnderUncertainty.AlternativeRepresentation
import StrzaleckiStochasticRisk.Lotteries

/-!
# The expected utility theorem

Strzalecki, *Stochastic Choice Theory*, Sections 4.1.1-4.1.2 (pp. 47-49): vNM independence
(Axiom 4.2), Archimedean continuity (4.3), mixture continuity (4.4) and the theorem of von Neumann
and Morgenstern (4.5) with either continuity axiom, for an arbitrary set of prizes. The
representation and its uniqueness are taken from the formalisation of Kreps, *Microeconomic
Foundations I* (Propositions 5.3 and 5.11); new here are the axioms in the form of the book, the
version with mixture continuity, and footnote 2 on ordinal and cardinal uniqueness.
-/

namespace Strzalecki.StochasticRisk

variable {Z : Type*}

/-- `U` **represents** the relation `R` (Strzalecki, p. 47): `U(p) ≥ U(q)` iff `p ≽ q`. -/
def RepresentsPref (U : Lottery Z → ℝ) (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ p q, R p q ↔ U q ≤ U p

/-- The relation `R` **has an EU representation** (Strzalecki, p. 47). -/
def HasEURep (R : Lottery Z → Lottery Z → Prop) : Prop := ∃ u : Z → ℝ, RepresentsPref (EU u) R

/-- **Axiom 4.2, vNM independence** (Strzalecki, p. 48): for all `a ∈ (0, 1)` and all lotteries `r`,
`p ≽ q` iff `a p + (1 - a) r ≽ a q + (1 - a) r`. -/
def VNMIndependence (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ a : unitInterval, 0 < (a : ℝ) → (a : ℝ) < 1 → ∀ p q r,
    R p q ↔ R (mix a p r) (mix a q r)

/-- **Axiom 4.3, Archimedean continuity** (Strzalecki, p. 48): if `p ≻ q ≻ r`, then there are
`a, b ∈ (0, 1)` with `a p + (1 - a) r ≻ q ≻ b p + (1 - b) r`. -/
def ArchimedeanContinuity (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ p q r, CE.Foundations.StrictPart R p q → CE.Foundations.StrictPart R q r →
    ∃ a b : unitInterval, (0 < (a : ℝ) ∧ (a : ℝ) < 1) ∧ (0 < (b : ℝ) ∧ (b : ℝ) < 1) ∧
      CE.Foundations.StrictPart R (mix a p r) q ∧ CE.Foundations.StrictPart R q (mix b p r)

/-- **Axiom 4.4, mixture continuity** of a preference (Strzalecki, p. 48): for all `p, q, r` the two
sets of all `a ∈ [0, 1]` with `a p + (1 - a) q ≽ r` and with `a p + (1 - a) q ≼ r` are closed. -/
def MixtureContinuousPref (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ p q r, IsClosed {a : unitInterval | R (mix a p q) r} ∧
    IsClosed {a : unitInterval | R r (mix a p q)}

variable {R : Lottery Z → Lottery Z → Prop}

theorem RepresentsPref.isPreference {U : Lottery Z → ℝ} (h : RepresentsPref U R) :
    CE.Foundations.IsPreference R :=
  ⟨fun p q => by rw [h, h]; exact le_total _ _, fun p q r h1 h2 => by
    rw [h] at h1 h2 ⊢
    exact h2.trans h1⟩

theorem RepresentsPref.strict_iff {U : Lottery Z → ℝ} (h : RepresentsPref U R) (p q : Lottery Z) :
    CE.Foundations.StrictPart R p q ↔ U q < U p := by
  rw [CE.Foundations.StrictPart, h, h, not_le]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨h1.le, h1⟩⟩

/-- An expected utility preference satisfies independence. -/
theorem RepresentsPref.vnmIndependence {u : Z → ℝ} (h : RepresentsPref (EU u) R) :
    VNMIndependence R := by
  intro a h0 _ p q r
  rw [h, h, EU_mix, EU_mix, add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ h0).symm

theorem eu_continuous_mix (u : Z → ℝ) (p q : Lottery Z) :
    Continuous fun a : unitInterval => EU u (mix a p q) := by
  simp only [EU_mix]
  fun_prop

/-- An expected utility preference satisfies mixture continuity. -/
theorem RepresentsPref.mixtureContinuousPref {u : Z → ℝ} (h : RepresentsPref (EU u) R) :
    MixtureContinuousPref R := by
  intro p q r
  simp only [h _ _]
  exact ⟨isClosed_le continuous_const (eu_continuous_mix u p q),
    isClosed_le (eu_continuous_mix u p q) continuous_const⟩

/-- Near the end `0` of the unit interval an open condition that holds at `0` holds at some interior
point. -/
theorem exists_interior_near_zero {s : Set unitInterval} (hs : IsOpen s) (h0 : 0 ∈ s) :
    ∃ a ∈ s, 0 < (a : ℝ) ∧ (a : ℝ) < 1 := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hs 0 h0
  have h1 : 0 < min (ε / 2) (1 / 2) := by positivity
  have h2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h3 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
  refine ⟨⟨min (ε / 2) (1 / 2), h1.le, by linarith⟩, h ?_, h1, by
    change min (ε / 2) (1 / 2) < 1
    linarith⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  change |min (ε / 2) (1 / 2) - 0| < ε
  rw [sub_zero, abs_of_pos h1]
  linarith

/-- Near the end `1` of the unit interval an open condition that holds at `1` holds at some interior
point. -/
theorem exists_interior_near_one {s : Set unitInterval} (hs : IsOpen s) (h1 : 1 ∈ s) :
    ∃ a ∈ s, 0 < (a : ℝ) ∧ (a : ℝ) < 1 := by
  obtain ⟨a, ha, h2, h3⟩ := exists_interior_near_zero
    (hs.preimage unitInterval.continuous_symm) (by simpa using h1)
  refine ⟨unitInterval.symm a, ha, ?_, ?_⟩ <;> rw [unitInterval.coe_symm_eq] <;> linarith

/-- For a preference, mixture continuity implies Archimedean continuity; independence is not
needed. -/
theorem MixtureContinuousPref.archimedean (hR : CE.Foundations.IsPreference R)
    (h : MixtureContinuousPref R) : ArchimedeanContinuity R := by
  intro p q r hpq hqr
  have e1 : {a : unitInterval | CE.Foundations.StrictPart R (mix a p r) q} =
      {a : unitInterval | R q (mix a p r)}ᶜ := by
    ext a
    exact hR.complete.strictPart_iff
  have e2 : {a : unitInterval | CE.Foundations.StrictPart R q (mix a p r)} =
      {a : unitInterval | R (mix a p r) q}ᶜ := by
    ext a
    exact hR.complete.strictPart_iff
  obtain ⟨a, ha, ha'⟩ := exists_interior_near_one
    (s := {a : unitInterval | CE.Foundations.StrictPart R (mix a p r) q})
    (e1 ▸ (h p r q).2.isOpen_compl) (by
      change CE.Foundations.StrictPart R (mix 1 p r) q
      rwa [mix_one])
  obtain ⟨b, hb, hb'⟩ := exists_interior_near_zero
    (s := {a : unitInterval | CE.Foundations.StrictPart R q (mix a p r)})
    (e2 ▸ (h p r q).1.isOpen_compl) (by
      change CE.Foundations.StrictPart R q (mix 0 p r)
      rwa [mix_zero])
  exact ⟨a, b, ha', hb', ha, hb⟩

/-- An expected utility preference satisfies Archimedean continuity. -/
theorem RepresentsPref.archimedean {u : Z → ℝ} (h : RepresentsPref (EU u) R) :
    ArchimedeanContinuity R := h.mixtureContinuousPref.archimedean h.isPreference

/-- **Theorem 4.5, sufficiency with Archimedean continuity** (Strzalecki, p. 49). -/
theorem hasEURep_of_axioms (hR : CE.Foundations.IsPreference R) (hi : VNMIndependence R)
    (hc : ArchimedeanContinuity R) : HasEURep R := by
  have hr : Kreps.ChoiceUnderUncertainty.Rational R := ⟨hR.complete, hR.trans⟩
  have h1 := (Kreps.ChoiceUnderUncertainty.proposition_5_11 hr).2
    ⟨fun p q h a h0 h1 r => ⟨(hi a h0 h1 p q r).1 h.1, fun h2 => h.2 ((hi a h0 h1 q p r).2 h2)⟩,
      hc⟩
  exact Kreps.ChoiceUnderUncertainty.proposition_5_3.1 ⟨hr, h1.1, h1.2⟩

/-- **Theorem 4.5, von Neumann and Morgenstern** (Strzalecki, p. 49), with Archimedean continuity: a
preference on the simple lotteries over an arbitrary set `Z` has an EU representation iff it
satisfies vNM independence and Archimedean continuity. -/
theorem theorem_4_5 (hR : CE.Foundations.IsPreference R) :
    HasEURep R ↔ VNMIndependence R ∧ ArchimedeanContinuity R :=
  ⟨fun ⟨_, h⟩ => ⟨h.vnmIndependence, h.archimedean⟩, fun h => hasEURep_of_axioms hR h.1 h.2⟩

/-- **Theorem 4.5** (Strzalecki, p. 49), with mixture continuity in place of Archimedean
continuity. -/
theorem theorem_4_5_mixture (hR : CE.Foundations.IsPreference R) :
    HasEURep R ↔ VNMIndependence R ∧ MixtureContinuousPref R :=
  ⟨fun ⟨_, h⟩ => ⟨h.vnmIndependence, h.mixtureContinuousPref⟩,
    fun h => hasEURep_of_axioms hR h.1 (h.2.archimedean hR)⟩

/-- **Theorem 4.5, cardinal uniqueness** (Strzalecki, p. 49): if `u₁` and `u₂` represent the same
preference, then `u₂ = a u₁ + b` for some `a > 0` and `b`. -/
theorem theorem_4_5_unique {u₁ u₂ : Z → ℝ} (h1 : RepresentsPref (EU u₁) R)
    (h2 : RepresentsPref (EU u₂) R) : ∃ a > 0, ∃ b : ℝ, ∀ z, u₂ z = a * u₁ z + b :=
  Kreps.ChoiceUnderUncertainty.proposition_5_3_unique h1 h2

/-- The converse of cardinal uniqueness: positive affine transformations of the Bernoulli utility
represent the same preference (Strzalecki, p. 49). -/
theorem theorem_4_5_affine {u : Z → ℝ} (h : RepresentsPref (EU u) R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    RepresentsPref (EU fun z => a * u z + b) R := by
  intro p q
  rw [h, EU_affine, EU_affine, add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ ha).symm

/-- **Footnote 2, cardinal uniqueness of the vNM utility** (Strzalecki, p. 49): two expected utility
functions that represent the same preference are positive affine transformations of each other. -/
theorem claim_4_1_cardinal {U₁ U₂ : Lottery Z → ℝ} (e1 : IsEUFunction U₁) (e2 : IsEUFunction U₂)
    (h1 : RepresentsPref U₁ R) (h2 : RepresentsPref U₂ R) :
    ∃ a > 0, ∃ b : ℝ, ∀ p, U₂ p = a * U₁ p + b := by
  obtain ⟨u₁, rfl⟩ := e1
  obtain ⟨u₂, rfl⟩ := e2
  obtain ⟨a, ha, b, h⟩ := theorem_4_5_unique h1 h2
  refine ⟨a, ha, b, fun p => ?_⟩
  rw [← EU_affine]
  exact EU_congr fun z _ => h z

/-- **Footnote 2, ordinal uniqueness** (Strzalecki, p. 49): for a function `φ` that is strictly
increasing on the range of the expected utility function `U`, the function `φ ∘ U` represents the
same preference, and `φ ∘ U` is an expected utility function iff `φ` is affine on the range of
`U`. -/
theorem claim_4_1_ordinal {u : Z → ℝ} (h : RepresentsPref (EU u) R) {φ : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Set.range (EU u))) :
    RepresentsPref (fun p => φ (EU u p)) R ∧
      (IsEUFunction (fun p => φ (EU u p)) ↔
        ∃ a > 0, ∃ b : ℝ, ∀ t ∈ Set.range (EU u), φ t = a * t + b) := by
  have h1 : RepresentsPref (fun p => φ (EU u p)) R := fun p q => by
    rw [h]
    exact (hφ.le_iff_le ⟨q, rfl⟩ ⟨p, rfl⟩).symm
  refine ⟨h1, fun h2 => ?_, fun ⟨a, _, b, h2⟩ => ?_⟩
  · obtain ⟨a, ha, b, h3⟩ := claim_4_1_cardinal ⟨u, rfl⟩ h2 h h1
    refine ⟨a, ha, b, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact h3 p
  · refine ⟨fun z => a * u z + b, funext fun p => ?_⟩
    rw [EU_affine]
    exact h2 _ ⟨p, rfl⟩

/-- **An instance**: every Bernoulli utility defines a preference that satisfies all axioms. -/
theorem claim_4_1_instance (u : Z → ℝ) :
    CE.Foundations.IsPreference (fun p q : Lottery Z => EU u q ≤ EU u p) ∧
      VNMIndependence (fun p q : Lottery Z => EU u q ≤ EU u p) ∧
      ArchimedeanContinuity (fun p q : Lottery Z => EU u q ≤ EU u p) ∧
      MixtureContinuousPref (fun p q : Lottery Z => EU u q ≤ EU u p) := by
  have h : RepresentsPref (EU u) (fun p q : Lottery Z => EU u q ≤ EU u p) := fun _ _ => Iff.rfl
  exact ⟨h.isPreference, h.vnmIndependence, h.archimedean, h.mixtureContinuousPref⟩

/-! ### Nontrivial indifference -/

/-- **An expected utility preference with at least three prizes has nontrivial indifference curves**
(Strzalecki, p. 55): two different lotteries are indifferent. -/
theorem claim_4_3_indifference (h3 : ∃ x y z : Z, x ≠ y ∧ y ≠ z ∧ x ≠ z) (u : Z → ℝ) :
    ∃ p q : Lottery Z, p ≠ q ∧ EU u p = EU u q := by
  classical
  -- a prize `m` between two others is indifferent to a mixture of them
  have key : ∀ x m y : Z, x ≠ m → m ≠ y → u x ≤ u m → u m ≤ u y →
      ∃ p q : Lottery Z, p ≠ q ∧ EU u p = EU u q := by
    intro x m y hxm hmy h1 h2
    by_cases he : u x = u y
    · exact ⟨pointMass x, pointMass m, fun h => hxm (pointMass_injective h), by
        rw [EU_pointMass, EU_pointMass]
        linarith⟩
    have hlt : 0 < u y - u x := sub_pos.2 (lt_of_le_of_ne (h1.trans h2) he)
    let a : unitInterval := ⟨(u y - u m) / (u y - u x), div_nonneg (by linarith) hlt.le,
      (div_le_one hlt).2 (by linarith)⟩
    refine ⟨pointMass m, mix a (pointMass x) (pointMass y), fun h => ?_, ?_⟩
    · have h4 := congrArg (fun r : Lottery Z => r.weights m) h
      simp only [mix_weights, pointMass_weights, ↓reduceIte, hxm, hmy.symm, mul_zero,
        add_zero] at h4
      exact one_ne_zero h4
    · rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass]
      change u m = (u y - u m) / (u y - u x) * u x + (1 - (u y - u m) / (u y - u x)) * u y
      field_simp
      ring
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := h3
  rcases le_total (u x) (u y) with h1 | h1 <;> rcases le_total (u y) (u z) with h2 | h2 <;>
    rcases le_total (u x) (u z) with h3 | h3
  · exact key x y z hxy hyz h1 h2
  · exact key x y z hxy hyz h1 h2
  · exact key x z y hxz hyz.symm h3 h2
  · exact key z x y hxz.symm hxy h3 h1
  · exact key y x z hxy.symm hxz h1 h3
  · exact key y z x hyz hxz.symm h2 h3
  · exact key z y x hyz.symm hxy.symm h2 h1
  · exact key z y x hyz.symm hxy.symm h2 h1

end Strzalecki.StochasticRisk
