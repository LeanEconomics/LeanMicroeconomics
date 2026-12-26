/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Prod.Lex
import Mathlib.MeasureTheory.Integral.Prod
import StrzaleckiRandomUtility.RandomUtilityForms

/-!
# Ties and tie-breaking

Strzalecki, *Stochastic Choice Theory*, Section 1.6 (pp. 13-15): random utilities that may have
ties, uniform tie-breaking, the tie-breakers of Gul and Pesendorfer, Proposition 1.10, and the two
notions of a tie for infinite sets `X`.

* In Proposition 1.10 "improper" has to mean "not necessarily proper". If it means "not proper",
  then (i) does not imply (ii): `proposition_1_10_printed_false`. Part (iii) can always be
  obtained with a random utility that is not proper: `proposition_1_10_improper_gp`.
* The step from (iii) to (i) of the book rescales the utilities; here the utility of `x` is the
  number of alternatives that are worse than `x` in the lexicographic order of `(U, W)`.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory

universe u

variable {X : Type u} {Ω : Type*} [MeasurableSpace Ω] {Ψ : Type*} [MeasurableSpace Ψ]

/-! ### Definitions -/

open Classical in
/-- The set of maximizers of `u` in the menu `A`. -/
noncomputable def maximizers (u : X → ℝ) (A : Finset X) : Finset X :=
  A.filter fun x => ∀ y ∈ A, u y ≤ u x

theorem mem_maximizers {u : X → ℝ} {A : Finset X} {x : X} :
    x ∈ maximizers u A ↔ x ∈ A ∧ ∀ y ∈ A, u y ≤ u x := by
  classical
  rw [maximizers, Finset.mem_filter]

theorem maximizers_nonempty (u : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    (maximizers u A).Nonempty := by
  obtain ⟨x, hx, h⟩ := A.exists_max_image u hA
  exact ⟨x, mem_maximizers.2 ⟨hx, h⟩⟩

open Classical in
/-- The probability that `x` is chosen from `A` if the agent with utility `u` chooses each maximizer
with the same probability. -/
noncomputable def uniformChoice (u : X → ℝ) (A : Finset X) (x : X) : ℝ :=
  if x ∈ maximizers u A then ((maximizers u A).card : ℝ)⁻¹ else 0

/-- **Uniform tie-breaking** (Strzalecki, p. 14): `ρ(x, A)` is the probability that `x` is chosen if
the agent maximizes `U` and then selects one of the maximizers at random. The random utility `U`
need not be proper. -/
structure UniformTieRep (P : Measure Ω) (U : Ω → X → ℝ) (ρ : SCF X) : Prop where
  isProb : IsProbabilityMeasure P
  measurable : Measurable U
  prob_eq : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∫ ω, uniformChoice (U ω) A x ∂P

/-- The event that `x` is chosen from `A` if the agent first maximizes `U` and then breaks ties with
`W`; the state space is the product `Ω × Ψ` (Strzalecki, p. 14). -/
def tieEvent (U : Ω → X → ℝ) (W : Ψ → X → ℝ) (A : Finset X) (x : X) : Set (Ω × Ψ) :=
  {s | x ∈ maximizers (U s.1) A ∧ ∀ y ∈ maximizers (U s.1) A, W s.2 y ≤ W s.2 x}

variable (P : Measure Ω) (Q : Measure Ψ) (U : Ω → X → ℝ) (W : Ψ → X → ℝ)

/-- **Tie-breaking of Gul and Pesendorfer** (Strzalecki, p. 14): the tie-breaker `W` is a proper
random utility on its own probability space, and `ρ(x, A)` is the probability that `x` maximizes `U`
in `A` and then maximizes `W` among the maximizers of `U`. The random utility `U` need not be
proper. -/
structure TieBreakerRep (ρ : SCF X) : Prop where
  isProb : IsProbabilityMeasure P
  isProb_tie : IsProbabilityMeasure Q
  measurable : Measurable U
  measurable_tie : Measurable W
  proper : IsProper Q W
  prob_eq : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = (P.prod Q).real (tieEvent U W A x)

variable {P Q U W}

/-! ### Both procedures define stochastic choice functions -/

theorem measurableSet_maximizers (hU : Measurable U) (A : Finset X) (x : X) :
    MeasurableSet {ω | x ∈ maximizers (U ω) A} := by
  have h : {ω | x ∈ maximizers (U ω) A} = {ω | x ∈ A} ∩ argmaxEvent U A x := by
    ext ω
    exact mem_maximizers
  rw [h]
  exact (MeasurableSet.const _).inter (measurableSet_argmaxEvent hU A x)

theorem uniformChoice_nonneg (u : X → ℝ) (A : Finset X) (x : X) : 0 ≤ uniformChoice u A x := by
  rw [uniformChoice]
  split_ifs
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · exact le_rfl

theorem sum_uniformChoice (u : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    ∑ x ∈ A, uniformChoice u A x = 1 := by
  classical
  have hsub : maximizers u A ⊆ A := fun x hx => (mem_maximizers.1 hx).1
  have h := Finset.sum_subset (f := uniformChoice u A) hsub fun x _ hx => ite_eq_right hx
  rw [← h]
  refine (Finset.sum_congr rfl fun x hx =>
    (ite_eq_left hx : uniformChoice u A x = ((maximizers u A).card : ℝ)⁻¹)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_pos.2 (maximizers_nonempty u hA)).ne')

theorem uniformChoice_le_one (u : X → ℝ) (A : Finset X) (x : X) : uniformChoice u A x ≤ 1 := by
  by_cases hx : x ∈ A
  · rw [← sum_uniformChoice u ⟨x, hx⟩]
    exact Finset.single_le_sum (fun y _ => uniformChoice_nonneg u A y) hx
  · rw [uniformChoice, ite_eq_right fun h => hx (mem_maximizers.1 h).1]
    exact zero_le_one

theorem measurable_uniformChoice (hU : Measurable U) (A : Finset X) (x : X) :
    Measurable fun ω => uniformChoice (U ω) A x := by
  classical
  have h : ∀ ω, ((maximizers (U ω) A).card : ℝ) =
      ∑ y ∈ A, if y ∈ maximizers (U ω) A then (1 : ℝ) else 0 := by
    intro ω
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext y
    rw [Finset.mem_filter]
    exact ⟨fun hy => ⟨(mem_maximizers.1 hy).1, hy⟩, fun hy => hy.2⟩
  simp only [uniformChoice, h]
  refine Measurable.ite (measurableSet_maximizers hU A x) (Measurable.inv ?_) measurable_const
  exact Finset.measurable_fun_sum _ fun y _ =>
    Measurable.ite (measurableSet_maximizers hU A y) measurable_const measurable_const

theorem integrable_uniformChoice [IsProbabilityMeasure P] (hU : Measurable U) (A : Finset X)
    (x : X) : Integrable (fun ω => uniformChoice (U ω) A x) P :=
  Integrable.of_bound (measurable_uniformChoice hU A x).aestronglyMeasurable 1 <|
    Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (uniformChoice_nonneg _ A x)]
      exact uniformChoice_le_one _ A x

/-- **Uniform tie-breaking gives a well-defined stochastic choice function** (Strzalecki, p. 14)
for every measurable random utility, proper or not. -/
theorem claim_1_6_uniform_well_defined (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : Measurable U) : ∃ ρ : SCF X, UniformTieRep P U ρ := by
  refine ⟨SCF.mk' (fun A x => ∫ ω, uniformChoice (U ω) A x ∂P)
    (fun A x _ => integral_nonneg fun ω => uniformChoice_nonneg _ A x) fun A hA => ?_,
    ⟨inferInstance, hU, fun A x hx => SCF.mk'_apply hx⟩⟩
  rw [← integral_finsetSum _ fun x _ => integrable_uniformChoice hU A x]
  simp only [sum_uniformChoice _ hA, integral_const, probReal_univ, smul_eq_mul, mul_one]

theorem measurableSet_tieEvent (hU : Measurable U) (hW : Measurable W) (A : Finset X) (x : X) :
    MeasurableSet (tieEvent U W A x) := by
  have h : tieEvent U W A x = Prod.fst ⁻¹' {ω | x ∈ maximizers (U ω) A} ∩
      ⋂ y ∈ A, (Prod.fst ⁻¹' {ω | y ∈ maximizers (U ω) A})ᶜ ∪
        Prod.snd ⁻¹' {ψ | W ψ y ≤ W ψ x} := by
    ext s
    simp only [tieEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff]
    refine and_congr_right fun _ => ⟨fun h y _ => ?_, fun h y hy => ?_⟩
    · by_cases hy : y ∈ maximizers (U s.1) A
      · exact Or.inr (h y hy)
      · exact Or.inl hy
    · exact (h y (mem_maximizers.1 hy).1).resolve_left fun hn => hn hy
  rw [h]
  refine (measurable_fst (measurableSet_maximizers hU A x)).inter ?_
  refine Finset.measurableSet_biInter A fun y _ => MeasurableSet.union ?_ ?_
  · exact (measurable_fst (measurableSet_maximizers hU A y)).compl
  · exact measurable_snd (measurableSet_le (measurable_pi_iff.1 hW y) (measurable_pi_iff.1 hW x))

/-- The probability of the event that `x` is chosen, computed by integration over the states of the
first stage. -/
theorem real_tieEvent [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hU : Measurable U)
    (hW : Measurable W) (A : Finset X) (x : X) : (P.prod Q).real (tieEvent U W A x) =
      ∫ ω, Q.real {ψ | (ω, ψ) ∈ tieEvent U W A x} ∂P := by
  have hm := measurableSet_tieEvent hU hW A x
  rw [← integral_indicator_one hm, integral_prod _ ((integrable_const 1).indicator hm)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact integral_indicator_one (measurable_prodMk_left hm)

/-- **Tie-breaking with a proper `W` gives a well-defined stochastic choice function** (Strzalecki,
p. 14) for every measurable random utility `U`, proper or not; the set `X` is arbitrary. -/
theorem claim_1_6_gp_well_defined (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ψ)
    [IsProbabilityMeasure Q] (hU : Measurable U) (hW : Measurable W) (h : IsProper Q W) :
    ∃ ρ : SCF X, TieBreakerRep P Q U W ρ := by
  classical
  refine ⟨SCF.mk' (fun A x => (P.prod Q).real (tieEvent U W A x)) (fun _ _ _ => measureReal_nonneg)
    fun A hA => ?_, ⟨inferInstance, inferInstance, hU, hW, h, fun A x hx => SCF.mk'_apply hx⟩⟩
  have hint : ∀ x, Integrable (fun ω => Q.real {ψ | (ω, ψ) ∈ tieEvent U W A x}) P := fun x =>
    Integrable.of_bound (measurable_measure_prodMk_left
      (measurableSet_tieEvent hU hW A x)).ennreal_toReal.aestronglyMeasurable 1 <|
        Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
  simp only [real_tieEvent hU hW]
  rw [← integral_finsetSum _ fun x _ => hint x]
  have h1 : ∀ ω, ∑ x ∈ A, Q.real {ψ | (ω, ψ) ∈ tieEvent U W A x} = 1 := by
    intro ω
    have hsub : maximizers (U ω) A ⊆ A := fun x hx => (mem_maximizers.1 hx).1
    rw [← h.sum_real_argmaxEvent hW (maximizers_nonempty (U ω) hA),
      ← Finset.sum_subset hsub fun x _ hx => ?_]
    · refine Finset.sum_congr rfl fun x hx => ?_
      congr 1
      ext ψ
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    · have h2 : {ψ | (ω, ψ) ∈ tieEvent U W A x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ψ hψ => hx hψ.1
      rw [h2, measureReal_empty]
  simp only [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-! ### Proposition 1.10 -/

/-- **Proposition 1.10, (i) implies (ii)** (Strzalecki, p. 14): without ties it does not matter how
they are broken. -/
theorem RURep.uniformTieRep {ρ : SCF X} (h : RURep P U ρ) : UniformTieRep P U ρ := by
  refine ⟨h.isProb, h.measurable, fun A x hx => ?_⟩
  rw [h.prob_eq A x hx, ← integral_indicator_one (measurableSet_argmaxEvent h.measurable A x)]
  refine integral_congr_ae ?_
  filter_upwards [h.isProper A ⟨x, hx⟩] with ω hω
  obtain ⟨z, hz, hu⟩ := hω
  have h1 : maximizers (U ω) A = {z} := by
    ext y
    rw [mem_maximizers, Finset.mem_singleton]
    exact ⟨hu y, fun he => he ▸ hz⟩
  by_cases hm : ω ∈ argmaxEvent U A x
  · have h2 : x ∈ maximizers (U ω) A := mem_maximizers.2 ⟨hx, hm⟩
    rw [Set.indicator_of_mem hm, uniformChoice, ite_eq_left h2, h1]
    simp
  · have h2 : x ∉ maximizers (U ω) A := fun h => hm (mem_maximizers.1 h).2
    rw [Set.indicator_of_notMem hm, uniformChoice, ite_eq_right h2]

open Classical in
/-- **Uniform tie-breaking is tie-breaking with a uniformly distributed strict preference**
(Strzalecki, p. 14): under the uniform distribution over all strict preferences every element of a
finite set `B` is best in `B` with probability `1 / |B|`. -/
theorem claim_1_6_uniform_order [Fintype X] {B : Finset X} {x : X} (hx : x ∈ B) :
    ∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ B, o y ≤ o x,
      (Fintype.card (CE.StochasticChoice.StrictUtility X) : ℝ)⁻¹ = (B.card : ℝ)⁻¹ := by
  set c := (Fintype.card (CE.StochasticChoice.StrictUtility X) : ℝ)⁻¹ with hc
  let f : X → ℝ := fun z =>
    ∑ o : CE.StochasticChoice.StrictUtility X, if ∀ y ∈ B, o y ≤ o z then c else 0
  have h1 : ∀ z ∈ B, f z = f x := by
    intro z hz
    refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.swap x z) (Equiv.refl _)) _ _ fun o => ?_
    have h2 : (∀ y ∈ B, o y ≤ o z) ↔
        ∀ y ∈ B, (Equiv.equivCongr (Equiv.swap x z) (Equiv.refl _) o) y ≤
          (Equiv.equivCongr (Equiv.swap x z) (Equiv.refl _) o) x := by
      have h3 : ∀ y, (Equiv.equivCongr (Equiv.swap x z) (Equiv.refl _) o) y =
          o (Equiv.swap x z y) := fun y => rfl
      have h4 : ∀ y ∈ B, Equiv.swap x z y ∈ B := by
        intro y hy
        rw [Equiv.swap_apply_def]
        split_ifs
        · exact hz
        · exact hx
        · exact hy
      simp only [h3, Equiv.swap_apply_left]
      constructor
      · exact fun h y hy => h _ (h4 y hy)
      · intro h y hy
        have := h _ (h4 y hy)
        rwa [Equiv.swap_apply_self] at this
    by_cases hp : ∀ y ∈ B, o y ≤ o z
    · rw [ite_eq_left hp, ite_eq_left (h2.1 hp)]
    · rw [ite_eq_right hp, ite_eq_right fun h => hp (h2.2 h)]
  have h2 := (CE.StochasticChoice.inducedSystem _
    (CE.StochasticChoice.uniform_isPreferenceDistribution (X := X))).sum_eq_one B ⟨x, hx⟩
  have h3 : ∑ z ∈ B, f z = 1 := by
    rw [← h2]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(CE.StochasticChoice.inducedSystem_rationalizes _ _).2 B trivial z hz, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul] at h3
  rw [Finset.sum_filter]
  exact eq_inv_of_mul_eq_one_right h3

/-- The uniform distribution over strict preferences, as a proper random utility. -/
theorem exists_uniform_tieBreaker (X : Type u) [Finite X] :
    ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (W : Ψ → X → ℝ),
      IsProbabilityMeasure Q ∧ Measurable W ∧ IsProper Q W ∧
        ∀ B : Finset X, ∀ x ∈ B, Q.real {ψ | ∀ y ∈ B, W ψ y ≤ W ψ x} = (B.card : ℝ)⁻¹ := by
  classical
  have := Fintype.ofFinite X
  let _ : MeasurableSpace (CE.StochasticChoice.StrictUtility X) := ⊤
  have : MeasurableSingletonClass (CE.StochasticChoice.StrictUtility X) := ⟨fun _ => trivial⟩
  obtain ⟨h0, h1⟩ := CE.StochasticChoice.uniform_isPreferenceDistribution (X := X)
  refine ⟨CE.StochasticChoice.StrictUtility X, ⊤, finiteLaw fun _ =>
    (Fintype.card (CE.StochasticChoice.StrictUtility X) : ℝ)⁻¹, fun o x => ((o x : ℕ) : ℝ),
    isProbabilityMeasure_finiteLaw h0 h1, fun _ _ => trivial, ?_, fun B x hx => ?_⟩
  · refine isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun o he => hxy ?_
    exact o.injective (Fin.ext (Nat.cast_injective he))
  · rw [← claim_1_6_uniform_order hx]
    refine (finiteLaw_real_setOf h0 fun o => ∀ y ∈ B, ((o y : ℕ) : ℝ) ≤ ((o x : ℕ) : ℝ)).trans ?_
    refine Finset.sum_congr (Finset.filter_congr fun o _ => ?_) fun _ _ => rfl
    exact forall₂_congr fun y _ => Nat.cast_le (α := ℝ)

/-- **Proposition 1.10, (ii) implies (iii)** (Strzalecki, p. 14). -/
theorem UniformTieRep.exists_tieBreaker [Finite X] {ρ : SCF X} (h : UniformTieRep P U ρ) :
    ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (W : Ψ → X → ℝ),
      TieBreakerRep P Q U W ρ := by
  obtain ⟨Ψ, m, Q, W, h1, h2, h3, h4⟩ := exists_uniform_tieBreaker X
  have := h.isProb
  refine ⟨Ψ, m, Q, W, h.isProb, h1, h.measurable, h2, h3, fun A x hx => ?_⟩
  rw [real_tieEvent h.measurable h2, h.prob_eq A x hx]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  by_cases hm : x ∈ maximizers (U ω) A
  · rw [uniformChoice, ite_eq_left hm, ← h4 _ x hm]
    congr 1
    ext ψ
    exact ⟨fun h => ⟨hm, h⟩, fun h => h.2⟩
  · have h5 : {ψ | (ω, ψ) ∈ tieEvent U W A x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ψ hψ => hm hψ.1
    rw [uniformChoice, ite_eq_right hm, h5, measureReal_empty]

/-- The number of worse alternatives represents any ranking of a finite set by a function with
values in a linear order. -/
theorem card_worse_le_iff [Fintype X] {L : Type*} [LinearOrder L] (f : X → L) (x y : X) :
    (Finset.univ.filter fun z => f z < f y).card ≤ (Finset.univ.filter fun z => f z < f x).card ↔
      f y ≤ f x := by
  constructor
  · intro h
    by_contra hn
    rw [not_le] at hn
    refine absurd h (not_le.2 (Finset.card_lt_card ?_))
    refine Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2 ⟨x, by simpa using hn, by simp⟩
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hn⟩
  · intro h
    refine Finset.card_le_card fun z hz => ?_
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans_le h⟩

/-- **Proposition 1.10, (iii) implies (i)** (Strzalecki, p. 14): the lexicographic combination of
`U` and the tie-breaker is a random utility on the product space. -/
theorem TieBreakerRep.hasRU [Finite X] {ρ : SCF X} (h : TieBreakerRep P Q U W ρ) : HasRU ρ := by
  classical
  have := Fintype.ofFinite X
  have := h.isProb
  have := h.isProb_tie
  let f : Ω × Ψ → X → ℝ ×ₗ ℝ := fun s x => toLex (U s.1 x, W s.2 x)
  let Z : Ω × Ψ → X → ℝ := fun s x => ((Finset.univ.filter fun z => f s z < f s x).card : ℝ)
  have hZ : ∀ s x y, Z s y ≤ Z s x ↔ f s y ≤ f s x := fun s x y =>
    Nat.cast_le.trans (card_worse_le_iff (f s) x y)
  have hU : ∀ x, Measurable fun s : Ω × Ψ => U s.1 x := fun x =>
    (measurable_pi_iff.1 h.measurable x).comp measurable_fst
  have hW : ∀ x, Measurable fun s : Ω × Ψ => W s.2 x := fun x =>
    (measurable_pi_iff.1 h.measurable_tie x).comp measurable_snd
  have hm : Measurable Z := by
    refine measurable_pi_iff.2 fun x => ?_
    have h1 : (fun s => Z s x) = fun s => ∑ z : X, if f s z < f s x then (1 : ℝ) else 0 := by
      funext s
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    refine Finset.measurable_fun_sum _ fun z _ => Measurable.ite ?_ measurable_const
      measurable_const
    have h2 : {s | f s z < f s x} = {s | U s.1 z < U s.1 x} ∪
        ({s | U s.1 z = U s.1 x} ∩ {s | W s.2 z < W s.2 x}) := by
      ext s
      exact Prod.Lex.toLex_lt_toLex
    rw [h2]
    exact (measurableSet_lt (hU z) (hU x)).union
      ((measurableSet_eq_fun (hU z) (hU x)).inter (measurableSet_lt (hW z) (hW x)))
  refine RURep.hasRU (P := P.prod Q) (U := Z) ⟨inferInstance, hm, fun A x hx => ?_⟩
  rw [h.prob_eq A x hx]
  congr 1
  ext s
  have h3 : ∀ y, f s y ≤ f s x ↔ U s.1 y < U s.1 x ∨ U s.1 y = U s.1 x ∧ W s.2 y ≤ W s.2 x :=
    fun y => Prod.Lex.toLex_le_toLex
  constructor
  · rintro ⟨h1, h2⟩ y hy
    rw [hZ, h3]
    have h4 := (mem_maximizers.1 h1).2
    rcases (h4 y hy).lt_or_eq with h5 | h5
    · exact Or.inl h5
    · exact Or.inr ⟨h5, h2 y (mem_maximizers.2 ⟨hy, fun w hw => (h4 w hw).trans h5.ge⟩)⟩
  · intro h1
    have h4 : ∀ y ∈ A, U s.1 y ≤ U s.1 x := fun y hy =>
      ((h3 y).1 ((hZ s x y).1 (h1 y hy))).elim le_of_lt fun h => h.1.le
    refine ⟨mem_maximizers.2 ⟨hx, h4⟩, fun y hy => ?_⟩
    obtain ⟨hyA, hy⟩ := mem_maximizers.1 hy
    exact (((h3 y).1 ((hZ s x y).1 (h1 y hyA))).resolve_left (not_lt.2 (hy x hx))).2

/-- **Proposition 1.10** (Strzalecki, p. 14). For a finite set `X` the following are equivalent:
(i) `ρ` has a proper random utility representation, (ii) `ρ` has a random utility representation
with uniform tie-breaking, (iii) `ρ` has a random utility representation with a tie-breaker of Gul
and Pesendorfer. In (ii) and (iii) the random utility is not required to be proper. -/
theorem proposition_1_10 [Finite X] (ρ : SCF X) : List.TFAE [
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → X → ℝ),
      IsProper P U ∧ RURep P U ρ,
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → X → ℝ), UniformTieRep P U ρ,
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → X → ℝ)
      (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (W : Ψ → X → ℝ),
        TieBreakerRep P Q U W ρ] := by
  tfae_have 1 → 2 := fun ⟨Ω, m, P, U, _, h⟩ => ⟨Ω, m, P, U, h.uniformTieRep⟩
  tfae_have 2 → 3 := fun ⟨Ω, m, P, U, h⟩ => ⟨Ω, m, P, U, h.exists_tieBreaker⟩
  tfae_have 3 → 1 := by
    rintro ⟨_, _, _, _, _, _, _, _, h⟩
    obtain ⟨Ω, m, P, U, h⟩ := h.hasRU
    exact ⟨Ω, m, P, U, h.isProper, h⟩
  tfae_finish

/-- **Proposition 1.10 is false if "improper" means "not proper"** (Strzalecki, p. 14): the rule
that always chooses `1` from `{0, 1}` has a proper random utility representation, but none with
uniform tie-breaking and a random utility that is not proper. -/
theorem proposition_1_10_printed_false : ∃ ρ : SCF (Fin 2), HasRU ρ ∧
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → Fin 2 → ℝ),
      ¬ IsProper P U ∧ UniformTieRep P U ρ := by
  let V : Unit → Fin 2 → ℝ := fun _ x => ((x : ℕ) : ℝ)
  have hV : IsProper (Measure.dirac ()) V := isProper_iff.2 fun x y hxy =>
    Filter.Eventually.of_forall fun _ he => hxy (Fin.ext (Nat.cast_injective he))
  have hr := ruRep_scfOfProper (Measure.dirac ()) V measurable_from_top hV
  refine ⟨_, hr.hasRU, ?_⟩
  rintro ⟨Ω, m, P, U, hU, h⟩
  have := h.isProb
  have h1 := h.prob_eq {0, 1} 0 (by simp)
  have h0 : argmaxEvent V {0, 1} 0 = ∅ := by
    ext s
    simp [argmaxEvent, V]
  rw [hr.prob_eq _ 0 (by simp), h0, measureReal_empty] at h1
  have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => uniformChoice_nonneg (U ω) _ 0)
    (integrable_uniformChoice h.measurable _ _)).1 h1.symm
  have h3 : ∀ᵐ ω ∂P, U ω 0 ≠ U ω 1 := by
    filter_upwards [h2] with ω hω he
    have h4 : (0 : Fin 2) ∈ maximizers (U ω) {0, 1} := mem_maximizers.2 ⟨by simp, by simp [he]⟩
    rw [Pi.zero_apply, uniformChoice, ite_eq_left h4, inv_eq_zero, Nat.cast_eq_zero,
      Finset.card_eq_zero] at hω
    rw [hω] at h4
    simp at h4
  refine hU (isProper_iff.2 fun x y hxy => ?_)
  have h5 : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by omega
  rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h3
  · exact h3.mono fun _ hω => hω.symm

/-- **Part (iii) with a random utility that is not proper** (Strzalecki, p. 14): if `X` has at least
two elements, every random utility model is obtained from constant utility, where all alternatives
are tied, with a suitable tie-breaker. -/
theorem proposition_1_10_improper_gp [Nontrivial X] {ρ : SCF X} (h : RURep P U ρ) :
    ¬ IsProper (Measure.dirac PUnit.unit) (fun (_ : PUnit.{u + 1}) (_ : X) => (0 : ℝ)) ∧
      TieBreakerRep (Measure.dirac PUnit.unit) P (fun (_ : PUnit.{u + 1}) (_ : X) => (0 : ℝ))
        U ρ := by
  have := h.isProb
  constructor
  · intro hp
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have h1 := isProper_iff.1 hp x y hxy
    rw [ae_dirac_eq] at h1
    exact h1 rfl
  · refine ⟨inferInstance, h.isProb, measurable_const, h.measurable, h.isProper, fun A x hx => ?_⟩
    rw [real_tieEvent measurable_const h.measurable, integral_dirac, h.prob_eq A x hx]
    have h1 : maximizers (fun _ : X => (0 : ℝ)) A = A := by
      ext y
      rw [mem_maximizers]
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => le_rfl⟩⟩
    congr 1
    ext ω
    simp only [tieEvent, Set.mem_ofPred_eq, h1]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

/-! ### Two notions of a tie -/

/-- **A tie is counted twice** (Strzalecki, pp. 13-14): for every random utility the probabilities
of `U(x) ≥ U(y)` and of `U(y) ≥ U(x)` add up to `1 + P(U(x) = U(y))`, so a random utility with a tie
of positive probability does not define a stochastic choice function; see `RURep.isProper`. -/
theorem claim_1_6_double_count [IsProbabilityMeasure P] (hU : Measurable U) (x y : X) :
    P.real {ω | U ω y ≤ U ω x} + P.real {ω | U ω x ≤ U ω y} = 1 + P.real {ω | U ω x = U ω y} := by
  have hx : ∀ z, Measurable fun ω => U ω z := measurable_pi_iff.1 hU
  have h := measureReal_union_add_inter (μ := P) (s := {ω | U ω y ≤ U ω x})
    (measurableSet_le (hx x) (hx y))
  have h1 : {ω | U ω y ≤ U ω x} ∪ {ω | U ω x ≤ U ω y} = Set.univ :=
    Set.eq_univ_of_forall fun ω => le_total (U ω y) (U ω x)
  have h2 : {ω | U ω y ≤ U ω x} ∩ {ω | U ω x ≤ U ω y} = {ω | U ω x = U ω y} := by
    ext ω
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  rw [h1, h2, probReal_univ] at h
  exact h.symm

omit [MeasurableSpace Ω] in
/-- The event `T` that some two alternatives are tied is the union of the events `T^{xy}` that `x`
and `y` are tied (Strzalecki, p. 15). -/
theorem claim_1_6_tie_union (U : Ω → X → ℝ) : {ω | ¬ Function.Injective (U ω)} =
    ⋃ x, ⋃ y, ⋃ _ : x ≠ y, {ω | U ω x = U ω y} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Function.Injective, not_forall]
  exact ⟨fun ⟨x, y, h, hne⟩ => ⟨x, y, hne, h⟩, fun ⟨x, y, hne, h⟩ => ⟨x, y, h, hne⟩⟩

/-- **For a finite or countable `X` the two notions of a tie agree** (Strzalecki, p. 15):
`P(T) = 0` iff `P(T^{xy}) = 0` for all `x ≠ y`. -/
theorem claim_1_6_tie_iff [Countable X] (P : Measure Ω) (U : Ω → X → ℝ) :
    P {ω | ¬ Function.Injective (U ω)} = 0 ↔ ∀ x y, x ≠ y → P {ω | U ω x = U ω y} = 0 := by
  rw [claim_1_6_tie_union]
  simp only [measure_iUnion_null_iff]

/-- A continuous function on a real vector space of dimension at least two is not one-to-one. -/
theorem claim_1_6_continuous_not_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (hE : 1 < Module.rank ℝ E)
    {u : E → ℝ} (hu : Continuous u) : ¬ Function.Injective u := by
  intro hi
  have hn : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  obtain ⟨a, b, hab⟩ : ∃ a b, u a < u b := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne E
    rcases lt_or_gt_of_ne fun h => hab (hi h) with h | h
    · exact ⟨a, b, h⟩
    · exact ⟨b, a, h⟩
  have hc : IsPreconnected (Set.univ : Set E) := convex_univ.isPreconnected
  obtain ⟨m, hm1, hm2⟩ := exists_between hab
  obtain ⟨p, -, hp⟩ := hc.intermediate_value (Set.mem_univ a) (Set.mem_univ b) hu.continuousOn
    ⟨hm1.le, hm2.le⟩
  have ha : a ∈ ({p}ᶜ : Set E) := fun h => by
    rw [Set.mem_singleton_iff.1 h, hp] at hm1
    exact lt_irrefl _ hm1
  have hb : b ∈ ({p}ᶜ : Set E) := fun h => by
    rw [Set.mem_singleton_iff.1 h, hp] at hm2
    exact lt_irrefl _ hm2
  obtain ⟨q, hq, hq2⟩ := (isConnected_compl_singleton_of_one_lt_rank hE p).isPreconnected
    |>.intermediate_value ha hb hu.continuousOn ⟨hm1.le, hm2.le⟩
  exact hq (hi (hq2.trans hp.symm))

/-- **Continuous utilities on a multidimensional set always have ties** (Strzalecki, p. 15), so that
`P(T) = 1`. -/
theorem claim_1_6_continuous_ties {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (hE : 1 < Module.rank ℝ E) (P : Measure Ω)
    [IsProbabilityMeasure P] {U : Ω → E → ℝ} (hU : ∀ ω, Continuous (U ω)) :
    P {ω | ¬ Function.Injective (U ω)} = 1 := by
  have h : {ω | ¬ Function.Injective (U ω)} = Set.univ :=
    Set.eq_univ_of_forall fun ω => claim_1_6_continuous_not_injective hE (hU ω)
  rw [h, measure_univ]

/-- **And yet any two given alternatives may be tied with probability zero** (Strzalecki, p. 15):
linear utilities `U_a(x) = a · x` on `ℝ^n`, `n ≥ 2`, with `a` uniformly distributed on the unit
cube, are continuous and proper, and there are ties with probability one. -/
theorem claim_1_6_linear_utilities {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
      (Measurable fun (a : Fin n → ℝ) (x : Fin n → ℝ) => ∑ i, a i * x i) ∧
      (∀ a : Fin n → ℝ, Continuous fun x : Fin n → ℝ => ∑ i, a i * x i) ∧
      IsProper P (fun (a : Fin n → ℝ) (x : Fin n → ℝ) => ∑ i, a i * x i) ∧
      P {a | ¬ Function.Injective fun x : Fin n → ℝ => ∑ i, a i * x i} = 1 := by
  have hP : IsProbabilityMeasure ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp
  have hc : ∀ a : Fin n → ℝ, Continuous fun x : Fin n → ℝ => ∑ i, a i * x i := fun a => by
    fun_prop
  have hr : 1 < Module.rank ℝ (Fin n → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast hn
  refine ⟨_, hP, measurable_pi_iff.2 fun x => by fun_prop, hc, ?_,
    claim_1_6_continuous_ties hr _ hc⟩
  refine isProper_iff.2 fun x y hxy => ae_restrict_of_ae ?_
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, (x i - y i) • LinearMap.proj i
  have hL : ∀ a, L a = ∑ i, (x i - y i) * a i := fun a => by simp [L]
  have hz : volume (LinearMap.ker L : Set (Fin n → ℝ)) = 0 := by
    refine Measure.addHaar_submodule volume _ fun ht => hxy ?_
    have h1 : L (fun i => x i - y i) = 0 := by
      have : (fun i => x i - y i) ∈ LinearMap.ker L := ht ▸ Submodule.mem_top
      exact this
    rw [hL] at h1
    funext i
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x i - y i)).1 h1 i
      (Finset.mem_univ i)
    exact sub_eq_zero.1 (mul_self_eq_zero.1 h2)
  refine (measure_eq_zero_iff_ae_notMem.1 hz).mono fun a ha he => ha ?_
  have h3 : L a = 0 := by
    rw [hL, ← sub_eq_zero.2 he, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact h3

end Strzalecki.RandomUtility
