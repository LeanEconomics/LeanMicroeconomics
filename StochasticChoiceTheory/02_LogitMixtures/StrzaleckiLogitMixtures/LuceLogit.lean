/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.Luce
import StrzaleckiRandomUtility.AdditiveUtility
import StrzaleckiRandomUtility.DeterministicChoice
import StrzaleckiRandomUtility.TieBreaking

/-!
# Logit and the Luce model

Strzalecki, *Stochastic Choice Theory*, Sections 3.1.1-3.1.4 (pp. 29-31): the logit formula
(Theorem 3.1), Luce representations (Definition 3.2), Luce's IIA and the choice axiom (Axioms 3.3
and 3.4), their equivalence (Theorem 3.5), uniqueness, and the noise parameter with its limits. The
set `X` is arbitrary.

* `HasLogit lam v ρ` is logit with noise parameter `lam` and representative utility `v`; the
  existential statement `HasLogitRep` of Definition 1.13 is the case `lam = 1`.
* The book says that the two axioms are equivalent also without positivity (footnote 2). This is
  true if the ratios in Luce's IIA are compared by cross multiplication, and false if the axiom is
  only required when all four probabilities are positive.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u}

/-! ### The softmax formula -/

/-- The **softmax** or logit formula `e^{v(x)} / ∑_{y ∈ A} e^{v(y)}` (Strzalecki, pp. 29, 31). -/
noncomputable def softmax (v : X → ℝ) (A : Finset X) (x : X) : ℝ :=
  Real.exp (v x) / ∑ y ∈ A, Real.exp (v y)

theorem softmax_den_pos (v : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    0 < ∑ y ∈ A, Real.exp (v y) := Finset.sum_pos (fun _ _ => Real.exp_pos _) hA

theorem softmax_nonneg (v : X → ℝ) (A : Finset X) (x : X) : 0 ≤ softmax v A x :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem softmax_pos (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) : 0 < softmax v A x :=
  div_pos (Real.exp_pos _) (softmax_den_pos v ⟨x, hx⟩)

theorem sum_softmax (v : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    ∑ x ∈ A, softmax v A x = 1 := by
  simp only [softmax]
  rw [← Finset.sum_div, div_self (softmax_den_pos v hA).ne']

theorem softmax_le_one (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) : softmax v A x ≤ 1 := by
  rw [← sum_softmax v ⟨x, hx⟩]
  exact Finset.single_le_sum (fun y _ => softmax_nonneg v A y) hx

/-- The softmax formula in terms of utility differences. -/
theorem softmax_eq_inv (v : X → ℝ) (A : Finset X) (x : X) :
    softmax v A x = (∑ y ∈ A, Real.exp (v y - v x))⁻¹ := by
  have h : ∑ y ∈ A, Real.exp (v y - v x) = (∑ y ∈ A, Real.exp (v y)) / Real.exp (v x) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => Real.exp_sub _ _
  rw [h, inv_div, softmax]

/-! ### Logit -/

/-- The shocks `ε(x)`, `x ∈ X`, are **i.i.d. TIEV** (Definition 1.13): independent with distribution
function `exp(-exp(-t))`. -/
def IsIIDGumbel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : Ω → X → ℝ) : Prop :=
  iIndepFun (fun x ω => ε ω x) P ∧
    ∀ (x : X) (t : ℝ), P.real {ω | ε ω x ≤ t} = Real.exp (-Real.exp (-t))

/-- **Logit with noise parameter `lam`** (Strzalecki, p. 30): `ρ` is represented by the additive
random utility `v(x) + lam ε(x)` with i.i.d. TIEV shocks `ε(x)`. -/
def HasLogit (lam : ℝ) (v : X → ℝ) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
    ARURep P v (fun ω x => lam * ε ω x) ρ ∧ IsIIDGumbel P ε

/-- Logit in the sense of Definition 1.13 is logit with noise parameter one. -/
theorem hasLogitRep_iff (ρ : SCF X) : HasLogitRep ρ ↔ ∃ v, HasLogit 1 v ρ := by
  simp only [HasLogit, one_mul, HasLogitRep, IsIIDGumbel]
  exact ⟨fun ⟨Ω, m, P, v, ε, h⟩ => ⟨v, Ω, m, P, ε, h⟩, fun ⟨v, Ω, m, P, ε, h⟩ => ⟨Ω, m, P, v, ε, h⟩⟩

/-- The canonical space of i.i.d. TIEV shocks: the product measure on `ℝ^X`. -/
noncomputable abbrev gumbelNoise (X : Type*) : Measure (X → ℝ) :=
  Measure.infinitePi fun _ : X => CE.StochasticChoice.gumbelMeasure 1

theorem isProbabilityMeasure_gumbelNoise (X : Type*) : IsProbabilityMeasure (gumbelNoise X) := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  infer_instance

theorem isIIDGumbel_gumbelNoise (X : Type*) : IsIIDGumbel (gumbelNoise X) fun e => e := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨hind, hlaw⟩ :=
    CE.StochasticChoice.canonical_shocks (X := X) (CE.StochasticChoice.gumbelMeasure 1)
  refine ⟨hind, fun x t => ?_⟩
  have h1 := map_measureReal_apply (μ := gumbelNoise X) (measurable_pi_apply x)
    (measurableSet_Iic (a := t))
  rw [hlaw x, CE.StochasticChoice.gumbel_real_Iic one_pos, neg_one_mul] at h1
  exact h1.symm

/-- The choice probabilities of i.i.d. TIEV shocks with any noise parameter. -/
theorem IsIIDGumbel.real_argmaxEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε) (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ}
    (hlam : 0 < lam) (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) :
    P.real (argmaxEvent (fun ω x => v x + lam * ε ω x) A x) = softmax (fun y => v y / lam) A x := by
  have := h.1.isProbabilityMeasure
  rw [softmax, ← CE.StochasticChoice.gumbel_choice_probability one_pos h.1 hε
    (fun x => map_eq_gumbel (hε x) (h.2 x)) (fun y => v y / lam) hx]
  congr 1
  ext ω
  refine forall₂_congr fun y _ => ?_
  have h1 : ∀ z, v z + lam * ε ω z = lam * (v z / lam + ε ω z) := fun z => by field_simp
  dsimp only
  rw [h1, h1, mul_le_mul_iff_right₀ hlam]

/-- I.i.d. TIEV shocks multiplied by the noise parameter are smooth. -/
theorem IsIIDGumbel.isSmooth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε) (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ}
    (hlam : lam ≠ 0) : IsSmooth P fun ω x => lam * ε ω x := by
  have := h.1.isProbabilityMeasure
  refine isSmooth_of_independent (h.1.comp (fun _ t => lam * t) fun _ => by fun_prop)
    (fun x => (hε x).const_mul lam) fun x => ?_
  have h1 : P.map (fun ω => lam * ε ω x) =
      (CE.StochasticChoice.gumbelMeasure 1).map fun t => lam * t := by
    rw [← map_eq_gumbel (hε x) (h.2 x), Measure.map_map (by fun_prop) (hε x)]
    rfl
  rw [h1]
  have hq : Measure.QuasiMeasurePreserving (fun t : ℝ => lam * t) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [Real.map_volume_mul_left hlam]
    exact Measure.smul_absolutelyContinuous
  exact (gumbel_absolutelyContinuous.map (by fun_prop)).trans hq.absolutelyContinuous

/-- **Equation (3.1)** (Strzalecki, p. 30): `ρ` is logit with noise parameter `lam > 0` and utility
`v` iff `ρ(x, A) = e^{v(x)/lam} / ∑_{y ∈ A} e^{v(y)/lam}`. -/
theorem equation_3_1 {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) (ρ : SCF X) :
    HasLogit lam v ρ ↔ ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = softmax (fun y => v y / lam) A x := by
  have key : ∀ τ : SCF X, HasLogit lam v τ →
      ∀ A : Finset X, ∀ x ∈ A, τ.P A x = softmax (fun y => v y / lam) A x := by
    rintro τ ⟨Ω, m, P, ε, h, hG⟩ A x hx
    have hε : ∀ x, Measurable fun ω => ε ω x := fun x => by
      have h1 := (measurable_pi_iff.1 h.measurable x).const_mul lam⁻¹
      simpa [hlam.ne'] using h1
    rw [h.ru.prob_eq A x hx, hG.real_argmaxEvent hε hlam v hx]
  refine ⟨key ρ, fun h => ?_⟩
  have hG := isIIDGumbel_gumbelNoise X
  have := isProbabilityMeasure_gumbelNoise X
  obtain ⟨τ, hτ⟩ := exists_aruRep (gumbelNoise X) (ε := fun e x => lam * e x)
    (by fun_prop)
    (hG.isSmooth (fun x => measurable_pi_apply x) hlam.ne') v
  have h1 : HasLogit lam v τ := ⟨X → ℝ, inferInstance, gumbelNoise X, _, hτ, hG⟩
  have h2 : ρ = τ := SCF.ext_of_mem fun A x hx => (h A x hx).trans (key τ h1 A x hx).symm
  exact h2 ▸ h1

/-- **Theorem 3.1** (Holman and Marley; Strzalecki, p. 29): if `ρ` is logit, then
`ρ(x, A) = e^{v(x)} / ∑_{y ∈ A} e^{v(y)}`. -/
theorem theorem_3_1 {v : X → ℝ} {ρ : SCF X} (h : HasLogit 1 v ρ) {A : Finset X} {x : X}
    (hx : x ∈ A) : ρ.P A x = Real.exp (v x) / ∑ y ∈ A, Real.exp (v y) := by
  have h1 := (equation_3_1 one_pos v ρ).1 h A x hx
  simpa only [div_one, softmax] using h1

/-- Logit models exist for every utility `v` and every noise parameter. -/
theorem claim_3_1_logit_exists {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) :
    ∃ ρ : SCF X, HasLogit lam v ρ :=
  ⟨SCF.mk' (softmax fun y => v y / lam) (fun A x _ => softmax_nonneg _ A x)
    fun _ hA => sum_softmax _ hA, (equation_3_1 hlam v _).2 fun _ _ hx => SCF.mk'_apply hx⟩

/-! ### Luce representations and axioms -/

/-- **Definition 3.2** (Strzalecki, p. 29): the function `w : X → ℝ₊₊` is a **Luce representation**
of `ρ`, `ρ(x, A) = w(x) / ∑_{z ∈ A} w(z)`. -/
def IsLuceRep (w : X → ℝ) (ρ : SCF X) : Prop :=
  (∀ x, 0 < w x) ∧ ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = w x / ∑ z ∈ A, w z

/-- A Luce representation is an index in the sense of Chambers and Echenique. -/
theorem isLuceRep_iff (w : X → ℝ) (ρ : SCF X) :
    IsLuceRep w ρ ↔ CE.StochasticChoice.LuceIndex ρ w :=
  ⟨fun h => ⟨fun x => (h.1 x).le, h.2⟩, fun h => ⟨CE.StochasticChoice.luce_index_pos h, h.2⟩⟩

/-- **Axiom 3.3, Luce's IIA** (Strzalecki, p. 30): for `x, y ∈ A ∩ B`, whenever the probabilities
are positive, `ρ(x, A) / ρ(y, A) = ρ(x, B) / ρ(y, B)`. -/
def LuceIIA (ρ : SCF X) : Prop := ∀ (A B : Finset X) (x y : X), x ∈ A → x ∈ B → y ∈ A → y ∈ B →
  0 < ρ.P A x → 0 < ρ.P A y → 0 < ρ.P B x → 0 < ρ.P B y → ρ.P A x / ρ.P A y = ρ.P B x / ρ.P B y

/-- Luce's IIA with cross multiplication, required for all probabilities: the ratios
`ρ(x, A) : ρ(y, A)` and `ρ(x, B) : ρ(y, B)` agree in `[0, ∞]` unless one of them is `0 : 0`. -/
def LuceIIACross (ρ : SCF X) : Prop := ∀ (A B : Finset X) (x y : X), x ∈ A → x ∈ B → y ∈ A →
  y ∈ B → ρ.P A x * ρ.P B y = ρ.P B x * ρ.P A y

/-- The probability `ρ(A, B) = ∑_{x ∈ A} ρ(x, B)` that something from `A` is chosen from the menu
`B` (Strzalecki, p. 30). -/
def chosenFrom (ρ : SCF X) (A B : Finset X) : ℝ := ∑ x ∈ A, ρ.P B x

/-- **Axiom 3.4, Luce's choice axiom** (Strzalecki, p. 30): `ρ(x, B) = ρ(x, A) ρ(A, B)` for all
`x ∈ A ⊆ B`. -/
def ChoiceAxiom (ρ : SCF X) : Prop :=
  ∀ A B : Finset X, A ⊆ B → ∀ x ∈ A, ρ.P B x = ρ.P A x * chosenFrom ρ A B

/-- **The two axioms are equivalent with or without positivity** (Strzalecki, p. 30, footnote 2),
if Luce's IIA is read with cross multiplication. -/
theorem claim_3_1_axioms_equivalent (ρ : SCF X) : LuceIIACross ρ ↔ ChoiceAxiom ρ := by
  classical
  constructor
  · intro h A B hAB x hx
    have h1 : ∑ y ∈ A, ρ.P A x * ρ.P B y = ∑ y ∈ A, ρ.P B x * ρ.P A y :=
      Finset.sum_congr rfl fun y hy => h A B x y hx (hAB hx) hy (hAB hy)
    rw [← Finset.mul_sum, ← Finset.mul_sum, ρ.sum_eq_one A ⟨x, hx⟩, mul_one] at h1
    exact h1.symm
  · intro h A B x y hxA hxB hyA hyB
    have hx : x ∈ A ∩ B := Finset.mem_inter.2 ⟨hxA, hxB⟩
    have hy : y ∈ A ∩ B := Finset.mem_inter.2 ⟨hyA, hyB⟩
    rw [h _ A Finset.inter_subset_left x hx, h _ A Finset.inter_subset_left y hy,
      h _ B Finset.inter_subset_right x hx, h _ B Finset.inter_subset_right y hy]
    ring

/-- Under positivity the two readings of Luce's IIA agree. -/
theorem luceIIA_iff_cross {ρ : SCF X} (hpos : Positivity ρ) : LuceIIA ρ ↔ LuceIIACross ρ := by
  constructor
  · intro h A B x y hxA hxB hyA hyB
    have h1 := h A B x y hxA hxB hyA hyB (hpos _ _ hxA) (hpos _ _ hyA) (hpos _ _ hxB) (hpos _ _ hyB)
    rwa [div_eq_div_iff (hpos _ _ hyA).ne' (hpos _ _ hyB).ne'] at h1
  · intro h A B x y hxA hxB hyA hyB _ h2 _ h4
    rw [div_eq_div_iff h2.ne' h4.ne']
    exact h A B x y hxA hxB hyA hyB

open Classical in
/-- The stochastic choice function of a deterministic choice function `χ`: `χ(A)` is chosen from `A`
with probability one. -/
noncomputable def deterministicSCF (χ : ChoiceFunction X) : SCF X :=
  SCF.mk' (fun A x => if h : A.Nonempty then if x = χ.choice ⟨A, h⟩ then 1 else 0 else 0)
    (fun A x _ => by split_ifs <;> norm_num) fun A hA => by
      simp only [dite_eq_left hA]
      rw [Finset.sum_ite_eq', ite_eq_left (χ.mem ⟨A, hA⟩)]

open Classical in
theorem deterministicSCF_apply (χ : ChoiceFunction X) (A : Menu X) {x : X} (hx : x ∈ A.1) :
    (deterministicSCF χ).P A.1 x = if x = χ.choice A then 1 else 0 := by
  rw [deterministicSCF, SCF.mk'_apply hx, dite_eq_left A.2]

/-- **With Luce's IIA read literally, only for positive probabilities, the axioms are not equivalent
without positivity** (against footnote 2 on p. 30): every deterministic choice function satisfies
this form of Luce's IIA, but only those that satisfy Sen's α satisfy the choice axiom. -/
theorem claim_3_1_footnote_2_printed_false :
    ∃ ρ : SCF (Fin 3), LuceIIA ρ ∧ ¬ ChoiceAxiom ρ := by
  classical
  obtain ⟨χ, hχ⟩ : ∃ χ : ChoiceFunction (Fin 3), ¬ SenAlpha χ := by
    obtain ⟨χ, hχ⟩ := claim_1_2_irrational
    exact ⟨χ, fun h => hχ ((proposition_1_2 χ).1.1 h)⟩
  refine ⟨deterministicSCF χ, fun A B x y hxA hxB hyA hyB h1 h2 h3 h4 => ?_, fun h => hχ ?_⟩
  · have hx := deterministicSCF_apply χ ⟨A, x, hxA⟩ hxA
    have hy := deterministicSCF_apply χ ⟨A, x, hxA⟩ hyA
    have hxe : x = χ.choice ⟨A, x, hxA⟩ := by
      by_contra hne
      rw [ite_eq_right hne] at hx
      exact h1.ne' hx
    have hye : y = χ.choice ⟨A, x, hxA⟩ := by
      by_contra hne
      rw [ite_eq_right hne] at hy
      exact h2.ne' hy
    have hxy : x = y := hxe.trans hye.symm
    subst hxy
    rw [div_self h1.ne', div_self h3.ne']
  · intro A B hAB x hx hxB
    have h1 := h A.1 B.1 hAB x hx
    rw [deterministicSCF_apply χ B (hAB hx), ite_eq_left hxB, deterministicSCF_apply χ A hx] at h1
    by_contra hne
    rw [ite_eq_right hne, zero_mul] at h1
    exact one_ne_zero h1

/-- **Theorem 3.5, (iii) and (iv) with the functions** (Strzalecki, p. 30): `w` is a Luce
representation iff `w > 0` and `ρ` is logit with utility `v(x) = log w(x)`. -/
theorem theorem_3_5_log (w : X → ℝ) (ρ : SCF X) :
    IsLuceRep w ρ ↔ (∀ x, 0 < w x) ∧ HasLogit 1 (fun x => Real.log (w x)) ρ := by
  refine and_congr_right fun hw => ?_
  rw [equation_3_1 one_pos]
  refine forall₂_congr fun A x => imp_congr_right fun _ => ?_
  simp only [softmax, div_one, Real.exp_log (hw _)]

/-- `ρ` is logit with utility `v` iff `e^v` is a Luce representation. -/
theorem hasLogit_iff_isLuceRep (v : X → ℝ) (ρ : SCF X) :
    HasLogit 1 v ρ ↔ IsLuceRep (fun x => Real.exp (v x)) ρ := by
  rw [theorem_3_5_log]
  simp only [Real.log_exp, Real.exp_pos, implies_true, true_and]

/-- **Theorem 3.5** (Strzalecki, p. 30). For any set `X` the following are equivalent: (i) Luce's
IIA and positivity, (ii) Luce's choice axiom and positivity, (iii) `ρ` has a Luce representation,
(iv) `ρ` has a logit representation. -/
theorem theorem_3_5 (ρ : SCF X) : List.TFAE [LuceIIA ρ ∧ Positivity ρ, ChoiceAxiom ρ ∧ Positivity ρ,
    ∃ w, IsLuceRep w ρ, HasLogitRep ρ] := by
  classical
  tfae_have 1 ↔ 2 := by
    rw [← claim_3_1_axioms_equivalent]
    exact and_congr_left luceIIA_iff_cross
  tfae_have 1 → 3 := by
    rintro ⟨h, hpos⟩
    have h1 := (luceIIA_iff_cross hpos).1 h
    obtain ⟨w, hw⟩ := (CE.StochasticChoice.claim_7_2_luce_iff_liia ρ).2
      ⟨fun A x hx y hy => h1 A {x, y} x y hx (by simp) hy (by simp), hpos⟩
    exact ⟨w, (isLuceRep_iff w ρ).2 hw⟩
  tfae_have 3 → 2 := by
    rintro ⟨w, hw, h⟩
    have hs : ∀ A : Finset X, A.Nonempty → 0 < ∑ z ∈ A, w z := fun A hA =>
      Finset.sum_pos (fun z _ => hw z) hA
    refine ⟨fun A B hAB x hx => ?_, fun A x hx => ?_⟩
    · have h1 : chosenFrom ρ A B = (∑ z ∈ A, w z) / ∑ z ∈ B, w z := by
        rw [chosenFrom, Finset.sum_div]
        exact Finset.sum_congr rfl fun z hz => h B z (hAB hz)
      have := hs A ⟨x, hx⟩
      rw [h1, h B x (hAB hx), h A x hx]
      field_simp
    · rw [h A x hx]
      exact div_pos (hw x) (hs A ⟨x, hx⟩)
  tfae_have 3 ↔ 4 := by
    rw [hasLogitRep_iff]
    exact ⟨fun ⟨w, hw⟩ => ⟨_, ((theorem_3_5_log w ρ).1 hw).2⟩,
      fun ⟨v, hv⟩ => ⟨_, (hasLogit_iff_isLuceRep v ρ).1 hv⟩⟩
  tfae_finish

/-- **The probability distribution on `A` is the conditional of the distribution on the grand set**
(Strzalecki, p. 30), for a finite set `X`: a Luce model satisfies `ρ(x, A) = ρ(x, X) / ρ(A, X)`. -/
theorem claim_3_1_conditional [Fintype X] {w : X → ℝ} {ρ : SCF X} (h : IsLuceRep w ρ)
    {A : Finset X} {x : X} (hx : x ∈ A) :
    ρ.P A x = ρ.P Finset.univ x / chosenFrom ρ A Finset.univ := by
  have h' : (∃ w, IsLuceRep w ρ) ↔ ChoiceAxiom ρ ∧ Positivity ρ := (theorem_3_5 ρ).out 3 2
  have h0 := h'.1 ⟨w, h⟩
  obtain ⟨h1, h2⟩ := h0
  have h3 : 0 < chosenFrom ρ A Finset.univ :=
    Finset.sum_pos (fun y _ => h2 _ y (Finset.mem_univ y)) ⟨x, hx⟩
  rw [eq_div_iff h3.ne', ← h1 A _ (Finset.subset_univ A) x hx]

/-! ### Uniqueness -/

/-- **The function `w` is unique up to multiplication by a positive number** (Strzalecki, p. 29). -/
theorem claim_3_1_luce_unique {w w' : X → ℝ} {ρ : SCF X} (h : IsLuceRep w ρ) :
    IsLuceRep w' ρ ↔ ∃ c > 0, ∀ x, w' x = c * w x := by
  constructor
  · intro h'
    rcases isEmpty_or_nonempty X with he | ⟨⟨z⟩⟩
    · exact ⟨1, one_pos, fun x => he.elim x⟩
    · refine ⟨w' z / w z, div_pos (h'.1 z) (h.1 z), fun x => ?_⟩
      have h1 := CE.StochasticChoice.claim_7_2_index_unique ((isLuceRep_iff w ρ).1 h)
        ((isLuceRep_iff w' ρ).1 h') x z
      have h2 := h.1 z
      have h3 := h'.1 z
      rw [div_eq_div_iff h2.ne' h3.ne'] at h1
      field_simp
      linarith
  · rintro ⟨c, hc, h1⟩
    refine ⟨fun x => (h1 x).symm ▸ mul_pos hc (h.1 x), fun A x hx => ?_⟩
    simp only [h1]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']
    exact h.2 A x hx

/-- **The function `v` in logit is unique up to adding a constant** (Strzalecki, p. 29). -/
theorem claim_3_1_logit_unique {v v' : X → ℝ} {ρ : SCF X} (h : HasLogit 1 v ρ) :
    HasLogit 1 v' ρ ↔ ∃ c, ∀ x, v' x = v x + c := by
  rw [hasLogit_iff_isLuceRep, claim_3_1_luce_unique ((hasLogit_iff_isLuceRep v ρ).1 h)]
  constructor
  · rintro ⟨c, hc, h1⟩
    refine ⟨Real.log c, fun x => ?_⟩
    rw [← Real.log_exp (v' x), h1, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
  · rintro ⟨c, h1⟩
    exact ⟨Real.exp c, Real.exp_pos c, fun x => by rw [h1, Real.exp_add, mul_comm]⟩

/-! ### The noise parameter -/

/-- The softmax probabilities converge to uniform choice from the maximizers as the noise parameter
goes to zero. -/
theorem tendsto_softmax_zero (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) :
    Tendsto (fun lam : ℝ => softmax (fun y => v y / lam) A x) (𝓝[>] 0)
      (𝓝 (uniformChoice v A x)) := by
  classical
  have hneg : ∀ c : ℝ, c < 0 → Tendsto (fun lam : ℝ => Real.exp (c / lam)) (𝓝[>] 0) (𝓝 0) := by
    intro c hc
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hc).congr fun lam =>
      (div_eq_mul_inv c lam).symm
  rw [uniformChoice]
  split_ifs with h
  · have hmax := (mem_maximizers.1 h).2
    simp only [softmax_eq_inv, ← sub_div]
    have h1 : ((maximizers v A).card : ℝ) = ∑ y ∈ A, if y ∈ maximizers v A then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext y
      rw [Finset.mem_filter]
      exact ⟨fun hy => ⟨(mem_maximizers.1 hy).1, hy⟩, fun hy => hy.2⟩
    have h2 : ((maximizers v A).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨x, h⟩).ne'
    refine Tendsto.inv₀ ?_ h2
    rw [h1]
    refine tendsto_finsetSum _ fun y hy => ?_
    split_ifs with hm
    · have h3 : v y = v x := le_antisymm (hmax y hy) ((mem_maximizers.1 hm).2 x hx)
      simp [h3]
    · refine hneg _ (sub_neg.2 (lt_of_le_of_ne (hmax y hy) fun he => hm ?_))
      exact mem_maximizers.2 ⟨hy, fun z hz => he ▸ hmax z hz⟩
  · obtain ⟨z, hz, hlt⟩ : ∃ z ∈ A, v x < v z := by
      by_contra hn
      push Not at hn
      exact h (mem_maximizers.2 ⟨hx, hn⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hneg _ (sub_neg.2 hlt)) (fun lam => softmax_nonneg _ A x) fun lam => ?_
    dsimp only
    rw [softmax, sub_div, Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
      (Finset.single_le_sum (f := fun y => Real.exp (v y / lam)) (fun _ _ => (Real.exp_pos _).le)
        hz)

/-- **As the noise parameter goes to zero, logit converges to the maximization of `v`, with ties
broken uniformly** (Strzalecki, p. 31). -/
theorem claim_3_1_noise_zero {v : X → ℝ} {ρ : ℝ → SCF X} (h : ∀ lam > 0, HasLogit lam v (ρ lam))
    {A : Finset X} {x : X} (hx : x ∈ A) :
    Tendsto (fun lam => (ρ lam).P A x) (𝓝[>] 0) (𝓝 (uniformChoice v A x)) := by
  refine (tendsto_softmax_zero v hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact ((equation_3_1 hlam v _).1 (h lam hlam) A x hx).symm

/-- **As the noise parameter goes to infinity, choice from any menu becomes uniform** (Strzalecki,
p. 31). -/
theorem claim_3_1_noise_infinity {v : X → ℝ} {ρ : ℝ → SCF X}
    (h : ∀ lam > 0, HasLogit lam v (ρ lam)) {A : Finset X} {x : X} (hx : x ∈ A) :
    Tendsto (fun lam => (ρ lam).P A x) atTop (𝓝 (A.card : ℝ)⁻¹) := by
  have h1 : Tendsto (fun lam : ℝ => softmax (fun y => v y / lam) A x) atTop
      (𝓝 (A.card : ℝ)⁻¹) := by
    simp only [softmax_eq_inv, ← sub_div]
    refine Tendsto.inv₀ ?_ (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨x, hx⟩).ne')
    have h2 : (A.card : ℝ) = ∑ _y ∈ A, (1 : ℝ) := by simp
    rw [h2]
    refine tendsto_finsetSum _ fun y _ => ?_
    have h3 := (Real.continuous_exp.tendsto 0).comp
      (tendsto_const_nhds (x := v y - v x).div_atTop tendsto_id)
    rwa [Real.exp_zero] at h3
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  exact ((equation_3_1 hlam v _).1 (h lam hlam) A x hx).symm

/-- A concrete family for the two limits: `X = {0, 1}` with `v = (0, 1)`. In the limit without noise
alternative `1` is chosen for sure. -/
theorem claim_3_1_noise_instance : ∃ ρ : ℝ → SCF (Fin 2),
    (∀ lam > 0, HasLogit lam ![0, 1] (ρ lam)) ∧
      Tendsto (fun lam => (ρ lam).P Finset.univ 1) (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun lam => (ρ lam).P Finset.univ 1) atTop (𝓝 (1 / 2)) := by
  classical
  have h : ∀ lam : ℝ, ∃ ρ : SCF (Fin 2), 0 < lam → HasLogit lam ![0, 1] ρ := fun lam => by
    by_cases hlam : 0 < lam
    · obtain ⟨ρ, hρ⟩ := claim_3_1_logit_exists hlam ![(0 : ℝ), 1]
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨CE.StochasticChoice.deterministicPair, fun h => absurd h hlam⟩
  choose ρ hρ using h
  refine ⟨ρ, hρ, ?_, ?_⟩
  · have h1 := claim_3_1_noise_zero hρ (Finset.mem_univ (1 : Fin 2))
    have h2 : maximizers ![(0 : ℝ), 1] Finset.univ = {1} := by
      ext z
      rw [mem_maximizers]
      fin_cases z <;> simp
    simpa [uniformChoice, h2] using h1
  · have h1 := claim_3_1_noise_infinity hρ (Finset.mem_univ (1 : Fin 2))
    simpa using h1

end Strzalecki.LogitMixtures
