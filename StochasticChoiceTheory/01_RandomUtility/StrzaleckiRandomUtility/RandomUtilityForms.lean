/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.IndependentUtility
import CEStochasticChoice.RevealedStochastic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import StrzaleckiRandomUtility.StochasticChoice

/-!
# Three equivalent forms of random utility

Strzalecki, *Stochastic Choice Theory*, Section 1.5 (pp. 10-13): Proposition 1.9, that a
distribution over strict preferences, a distribution over utilities and a random utility function
are the same thing for a finite set `X`; discrete distributions are enough; without variation of the
menu, or with a distribution that depends on the menu, every stochastic choice function has such a
representation; and the version of Proposition 1.9 for a countable set `X`.

Proposition 1.9 rests on `CE.StochasticChoice.claim_7_2_random_utility_iff`. The step that is not
there, that ties have probability zero, is `RURep.isProper`.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory

universe u

variable {X : Type u}

/-! ### Finitely supported laws -/

/-- The measure with mass `p s` at each point `s` of a finite set. -/
noncomputable def finiteLaw {S : Type*} [Fintype S] [MeasurableSpace S] (p : S → ℝ) : Measure S :=
  ∑ s, ENNReal.ofReal (p s) • Measure.dirac s

open Classical in
/-- The probability of an event under a finitely supported law. -/
theorem finiteLaw_real {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {p : S → ℝ} (h0 : ∀ s, 0 ≤ p s) (T : Set S) :
    (finiteLaw p).real T = ∑ s with s ∈ T, p s := by
  have h1 : finiteLaw p T = ENNReal.ofReal (∑ s with s ∈ T, p s) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => h0 s, Finset.sum_filter]
    simp only [finiteLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Measure.dirac_apply]
    by_cases hs : s ∈ T <;> simp [hs]
  rw [measureReal_def, h1, ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => h0 s)]

/-- The probability of an event given by a decidable property under a finitely supported law. -/
theorem finiteLaw_real_setOf {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : S → ℝ} (h0 : ∀ s, 0 ≤ p s) (q : S → Prop)
    [DecidablePred q] : (finiteLaw p).real {s | q s} = ∑ s with q s, p s := by
  classical
  rw [finiteLaw_real h0, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : q s
  · rw [ite_eq_left hs, ite_eq_left (show s ∈ {s | q s} from hs)]
  · rw [ite_eq_right hs, ite_eq_right (show s ∉ {s | q s} from hs)]

/-- A finitely supported law with total mass one is a probability measure. -/
theorem isProbabilityMeasure_finiteLaw {S : Type*} [Fintype S] [MeasurableSpace S] {p : S → ℝ}
    (h0 : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1) : IsProbabilityMeasure (finiteLaw p) := by
  refine ⟨?_⟩
  simp only [finiteLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => h0 s, h1, ENNReal.ofReal_one]

/-! ### Proposition 1.9 -/

/-- **Proposition 1.9, (i) implies (ii)** (Strzalecki, p. 12). -/
theorem proposition_1_9_i_ii [Fintype X] [DecidableEq X] {ρ : SCF X} (h : HasPreferenceRep ρ) :
    HasUtilityRep ρ := by
  obtain ⟨S, m, μ, U, h1, h2, -, h4⟩ :=
    (CE.StochasticChoice.claim_7_2_random_utility_iff ρ).1 h
  exact (RURep.mk (U := fun s x => U x s) h1 (measurable_pi_iff.2 h2) h4).hasUtilityRep

/-- **Proposition 1.9, (iii) implies (i)** (Strzalecki, p. 13), for a random utility on a
probability space in any universe. -/
theorem RURep.hasPreferenceRep [Fintype X] [DecidableEq X] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X} (h : RURep P U ρ) : HasPreferenceRep ρ := by
  have := h.isProb
  obtain ⟨C, hC, hP⟩ := CE.StochasticChoice.claim_7_2_random_utility P (fun x ω => U ω x)
    (fun x => measurable_pi_iff.1 h.measurable x) h.isProper.ae_injective
  have h1 : C = ρ := SCF.ext_of_mem fun A x hx => (hP A x hx).trans (h.prob_eq A x hx).symm
  exact h1 ▸ hC

/-- **Proposition 1.9** (Strzalecki, p. 12; Block and Marschak). For a finite set `X` the following
are equivalent: (i) `ρ` is represented by a distribution over strict preferences, (ii) `ρ` is
represented by a distribution over utilities, (iii) `ρ` has a random utility representation. The
book writes `ρ ∼ RU` in this case. -/
theorem proposition_1_9 [Fintype X] [DecidableEq X] (ρ : SCF X) :
    List.TFAE [HasPreferenceRep ρ, HasUtilityRep ρ, HasRU ρ] := by
  tfae_have 1 → 2 := proposition_1_9_i_ii
  tfae_have 2 → 3 := (hasUtilityRep_iff_hasRU ρ).1
  tfae_have 3 → 1 := fun ⟨_, _, _, _, h⟩ => h.hasPreferenceRep
  tfae_finish

/-- **Proposition 1.9, (i) iff (iii)** (Strzalecki, p. 12). -/
theorem hasPreferenceRep_iff_hasRU [Fintype X] [DecidableEq X] (ρ : SCF X) :
    HasPreferenceRep ρ ↔ HasRU ρ := (proposition_1_9 ρ).out 1 3

/-- The two descriptions of the event `N(x, A)` (Strzalecki, p. 11): `u(x) ≥ u(y)` for all `y ∈ A`,
and `u(x) = max_{y ∈ A} u(y)`. -/
theorem claim_1_5_event_max {A : Finset X} {x : X} (hx : x ∈ A) :
    utilityEvent A x = {u | u x = A.sup' ⟨x, hx⟩ u} := by
  ext u
  constructor
  · intro h
    exact le_antisymm (Finset.le_sup' u hx) (Finset.sup'_le _ _ h)
  · intro h y hy
    exact (Finset.le_sup' u hy).trans (le_of_eq h.symm)

/-- **The utilities that represent a given strict preference form an open set** (Strzalecki, p. 13),
for a finite set `X`. -/
theorem claim_1_5_open [Finite X] (R : StrictPreference X) :
    IsOpen {u : X → ℝ | ∀ x y, R.1 x y ↔ u y ≤ u x} := by
  have h : {u : X → ℝ | ∀ x y, R.1 x y ↔ u y ≤ u x} =
      ⋂ x, ⋂ y, ⋂ _ : ¬ R.1 y x, {u : X → ℝ | u y < u x} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h x y hxy
      exact not_le.1 fun hle => hxy ((h y x).2 hle)
    · intro h x y
      constructor
      · intro hxy
        by_cases hyx : R.1 y x
        · by_cases he : x = y
          · rw [he]
          · exact absurd hyx (R.2.antisymm x y he hxy)
        · exact (h x y hyx).le
      · intro hle
        by_contra hn
        exact absurd (h y x hn) (not_lt.2 hle)
  rw [h]
  exact isOpen_iInter_of_finite fun x => isOpen_iInter_of_finite fun y =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply y) (continuous_apply x)

open Classical in
/-- **Discrete distributions are enough** (Strzalecki, p. 11): for a finite set `X`, a random
utility representation can be replaced by a distribution on a finite set `T` of utility functions,
all of them one-to-one. -/
theorem claim_1_5_discrete [Fintype X] (ρ : SCF X) :
    HasRU ρ ↔ ∃ (T : Finset (X → ℝ)) (w : (X → ℝ) → ℝ), (∀ u ∈ T, Function.Injective u) ∧
      (∀ u ∈ T, 0 ≤ w u) ∧ ∑ u ∈ T, w u = 1 ∧
        ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∑ u ∈ T with ∀ y ∈ A, u y ≤ u x, w u := by
  constructor
  · intro h
    obtain ⟨ν, ⟨h0, h1⟩, hρ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 h
    let e : CE.StochasticChoice.StrictUtility X ↪ (X → ℝ) :=
      ⟨fun o x => ((o x : ℕ) : ℝ), fun o τ h => Equiv.ext fun x =>
        Fin.ext (Nat.cast_injective (congrFun h x))⟩
    have he : ∀ o, Function.extend e ν 0 (e o) = ν o := fun o => e.injective.extend_apply ν 0 o
    refine ⟨Finset.univ.map e, Function.extend e ν 0, ?_, ?_, ?_, fun A x hx => ?_⟩
    · intro u hu
      obtain ⟨o, -, rfl⟩ := Finset.mem_map.1 hu
      exact fun x y hxy => o.injective (Fin.ext (Nat.cast_injective hxy))
    · intro u hu
      obtain ⟨o, -, rfl⟩ := Finset.mem_map.1 hu
      rw [he]
      exact h0 o
    · rw [Finset.sum_map, ← h1]
      exact Finset.sum_congr rfl fun o _ => he o
    · rw [hρ A trivial x hx, Finset.sum_filter, Finset.sum_filter, Finset.sum_map]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [he]
      have h2 : (∀ y ∈ A, e o y ≤ e o x) ↔ ∀ y ∈ A, o y ≤ o x :=
        forall₂_congr fun y _ => Nat.cast_le (α := ℝ)
      by_cases hp : ∀ y ∈ A, o y ≤ o x
      · rw [ite_eq_left hp, ite_eq_left (h2.2 hp)]
      · rw [ite_eq_right hp, ite_eq_right fun h => hp (h2.1 h)]
  · rintro ⟨T, w, -, h0, h1, hρ⟩
    have h0' : ∀ s : T, 0 ≤ w s := fun s => h0 s s.2
    have := isProbabilityMeasure_finiteLaw h0' ((Finset.sum_coe_sort T w).trans h1)
    refine RURep.hasRU (P := finiteLaw fun s : T => w s) (U := fun s => s.1)
      ⟨this, measurable_subtype_coe, fun A x hx => ?_⟩
    rw [finiteLaw_real h0', hρ A x hx, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hp : ∀ y ∈ A, s.1 y ≤ s.1 x
    · rw [ite_eq_left hp, ite_eq_left (show s ∈ argmaxEvent (fun s : T => s.1) A x from hp)]
    · rw [ite_eq_right hp, ite_eq_right (show s ∉ argmaxEvent (fun s : T => s.1) A x from hp)]

/-! ### The role of menu variation -/

/-- Every alternative of a finite set is on top of some strict preference. -/
theorem exists_top_strictUtility [Fintype X] (x : X) :
    ∃ o : CE.StochasticChoice.StrictUtility X, ∀ y, o y ≤ o x := by
  classical
  have : Nonempty X := ⟨x⟩
  let o₀ : CE.StochasticChoice.StrictUtility X := Fintype.equivFin X
  obtain ⟨z, hz⟩ := Finite.exists_max o₀
  refine ⟨(Equiv.swap x z).trans o₀, fun y => ?_⟩
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  exact hz _

/-- The distribution of the strict preference `p i`, where `i` has the finite distribution `w`. -/
def mixPreference [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (p : ι → CE.StochasticChoice.StrictUtility X) : CE.StochasticChoice.StrictUtility X → ℝ :=
  fun o => ∑ i, if p i = o then w i else 0

/-- Probabilities under the distribution of a random strict preference. -/
theorem sum_mixPreference [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (p : ι → CE.StochasticChoice.StrictUtility X)
    (q : CE.StochasticChoice.StrictUtility X → Prop) [DecidablePred q] :
    ∑ o with q o, mixPreference w p o = ∑ i with q (p i), w i := by
  simp only [mixPreference]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The distribution of a random strict preference is a distribution over strict preferences. -/
theorem isPreferenceDistribution_mixPreference [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (p : ι → CE.StochasticChoice.StrictUtility X) :
    CE.StochasticChoice.IsPreferenceDistribution (mixPreference w p) := by
  refine ⟨fun o => Finset.sum_nonneg fun i _ => ?_, ?_⟩
  · split_ifs
    · exact h0 i
    · exact le_rfl
  · have h := sum_mixPreference w p fun _ => True
    simpa [h1] using h

/-- **One menu is not enough to refute the model** (Strzalecki, p. 11): every probability
distribution `p` on one menu `A` is generated by a distribution over strict preferences. -/
theorem claim_1_5_one_menu [Fintype X] [DecidableEq X] {A : Finset X} {p : X → ℝ}
    (h0 : ∀ x ∈ A, 0 ≤ p x) (h1 : ∑ x ∈ A, p x = 1) :
    ∃ ν : CE.StochasticChoice.StrictUtility X → ℝ,
      CE.StochasticChoice.IsPreferenceDistribution ν ∧ ∀ x ∈ A, p x =
        ∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x, ν o := by
  choose t ht using exists_top_strictUtility (X := X)
  refine ⟨fun o => ∑ z ∈ A, if t z = o then p z else 0, ⟨fun o => ?_, ?_⟩, fun x hx => ?_⟩
  · refine Finset.sum_nonneg fun z hz => ?_
    split_ifs
    · exact h0 z hz
    · exact le_rfl
  · rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun z _ => by simp
  · rw [Finset.sum_comm]
    have h2 : ∀ z ∈ A, (∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x,
        if t z = o then p z else 0) = if z = x then p z else 0 := by
      intro z hz
      rw [Finset.sum_ite_eq]
      by_cases hzx : z = x
      · subst hzx
        simp [ht z]
      · have h3 : ¬ ∀ y ∈ A, t z y ≤ t z x := fun h =>
          hzx ((t z).injective (le_antisymm (h z hz) (ht z x)))
        simp [h3, hzx]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' A x p, ite_eq_left hx]

/-- **If the distribution over preferences may depend on the menu, every stochastic choice function
can be explained** (Strzalecki, p. 11, "why?"). -/
theorem claim_1_5_menu_dependent [Fintype X] [DecidableEq X] (ρ : SCF X) :
    ∃ ν : Menu X → CE.StochasticChoice.StrictUtility X → ℝ,
      (∀ A, CE.StochasticChoice.IsPreferenceDistribution (ν A)) ∧
        ∀ A : Menu X, ∀ x ∈ A.1, ρ.P A.1 x =
          ∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A.1, o y ≤ o x, ν A o := by
  choose ν h1 h2 using fun A : Menu X =>
    claim_1_5_one_menu (fun x _ => ρ.nonneg A.1 x) (ρ.sum_eq_one A.1 A.2)
  exact ⟨ν, h1, h2⟩

/-- **The assumption that the distribution does not depend on the menu has content** (Strzalecki,
p. 11): on four alternatives there is a stochastic choice function without a random utility
representation, `CE.StochasticChoice.regularExample`. -/
theorem claim_1_5_invariance_has_content : ∃ ρ : SCF (Fin 4), ¬ HasRU ρ :=
  ⟨CE.StochasticChoice.regularExample, fun h =>
    CE.StochasticChoice.claim_7_1_regular_not_rationalizable.2.2
      ((hasPreferenceRep_iff_hasRU _).2 h)⟩

/-! ### Countable sets of alternatives -/

/-- There is a strict preference on every countable set. -/
theorem nonempty_strictPreference [Countable X] : Nonempty (StrictPreference X) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat X
  exact ⟨⟨_, isStrictPreference_of_injective he⟩⟩

/-- **Proposition 1.9 for a countable set `X`** (Strzalecki, p. 13; Cohen): `ρ` has a random utility
representation iff there is a probability measure `μ` on the set of strict preferences with
`ρ(x, A) = μ({≽ : x ≽ y for all y ∈ A})`. The σ-algebra on the set of strict preferences is the one
generated by the events `{≽ : x ≽ y}`. -/
theorem claim_1_5_countable [Countable X] (ρ : SCF X) :
    HasRU ρ ↔ ∃ μ : Measure (StrictPreference X), IsProbabilityMeasure μ ∧
      ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = μ.real {R | ∀ y ∈ A, R.1 x y} := by
  have hmeas : ∀ x y, MeasurableSet {R : StrictPreference X | R.1 x y} := fun x y =>
    measurableSet_setOfPred.2
      ((measurable_pi_iff.1 (measurable_pi_iff.1 measurable_subtype_coe x)) y)
  have hN : ∀ (A : Finset X) (x : X),
      MeasurableSet {R : StrictPreference X | ∀ y ∈ A, R.1 x y} := by
    intro A x
    have h : {R : StrictPreference X | ∀ y ∈ A, R.1 x y} = ⋂ y ∈ A, {R | R.1 x y} := by
      ext R
      simp
    rw [h]
    exact Finset.measurableSet_biInter A fun y _ => hmeas x y
  constructor
  · rintro ⟨Ω, m, P, U, h⟩
    have := h.isProb
    obtain ⟨R₀⟩ := nonempty_strictPreference (X := X)
    let F : Ω → X → X → Prop := fun ω x y =>
      (Function.Injective (U ω) ∧ U ω y ≤ U ω x) ∨ (¬ Function.Injective (U ω) ∧ R₀.1 x y)
    have hF : ∀ ω, CE.Foundations.IsStrictPreference (F ω) := by
      intro ω
      by_cases hi : Function.Injective (U ω)
      · have h1 : F ω = fun x y => U ω y ≤ U ω x := by
          funext x y
          simp [F, hi]
        rw [h1]
        exact isStrictPreference_of_injective hi
      · have h1 : F ω = R₀.1 := by
          funext x y
          simp [F, hi]
        rw [h1]
        exact R₀.2
    have hUx : ∀ x, Measurable fun ω => U ω x := measurable_pi_iff.1 h.measurable
    have hinj : MeasurableSet {ω | Function.Injective (U ω)} := by
      have h1 : {ω | Function.Injective (U ω)} = ⋂ x, ⋂ y, ⋂ _ : x ≠ y, {ω | U ω x = U ω y}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
        exact ⟨fun hi x y hne he => hne (hi he),
          fun hi x y he => by_contra fun hne => hi x y hne he⟩
      rw [h1]
      exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
        MeasurableSet.iInter fun _ => (measurableSet_eq_fun (hUx x) (hUx y)).compl
    have hG : Measurable fun ω => (⟨F ω, hF ω⟩ : StrictPreference X) := by
      refine Measurable.subtype_mk (measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_)
      refine measurableSet_setOfPred.1 ?_
      exact (hinj.inter (measurableSet_le (hUx y) (hUx x))).union
        (hinj.compl.inter (MeasurableSet.const _))
    refine ⟨P.map fun ω => ⟨F ω, hF ω⟩, inferInstance, fun A x hx => ?_⟩
    rw [map_measureReal_apply hG (hN A x), h.prob_eq A x hx]
    refine measureReal_congr ?_
    filter_upwards [h.isProper.ae_injective] with ω hω
    refine propext (forall₂_congr fun y _ => ?_)
    simp [F, hω]
  · rintro ⟨μ, hμ, hρ⟩
    obtain ⟨e, he⟩ := Countable.exists_injective_nat X
    classical
    let V : StrictPreference X → X → ENNReal := fun R x =>
      ∑' z, if R.1 x z then (2⁻¹ : ENNReal) ^ e z else 0
    have hfin : ∀ R x, V R x ≠ ⊤ := by
      intro R x
      refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (2⁻¹ : ENNReal) ^ n) ?_ ?_
      · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        exact ENNReal.ofNat_ne_top
      · refine le_trans (ENNReal.tsum_le_tsum fun z => ?_)
          (ENNReal.tsum_comp_le_tsum_of_injective he fun n => (2⁻¹ : ENNReal) ^ n)
        split_ifs
        · exact le_rfl
        · exact zero_le
    have hle : ∀ (R : StrictPreference X) (x y : X), (V R y).toReal ≤ (V R x).toReal ↔ R.1 x y := by
      intro R x y
      have hmono : ∀ a b, R.1 a b → ∀ z, (if R.1 b z then (2⁻¹ : ENNReal) ^ e z else 0) ≤
          if R.1 a z then (2⁻¹ : ENNReal) ^ e z else 0 := by
        intro a b hab z
        by_cases hz : R.1 b z
        · rw [ite_eq_left hz, ite_eq_left (R.2.trans a b z hab hz)]
        · rw [ite_eq_right hz]
          exact zero_le
      rw [ENNReal.toReal_le_toReal (hfin R y) (hfin R x)]
      constructor
      · intro hxy
        by_contra hn
        have hyx := (R.2.complete x y).resolve_left hn
        refine absurd hxy (not_le.2 ?_)
        refine ENNReal.tsum_lt_tsum (i := y) (hfin R x) (hmono y x hyx) ?_
        rw [ite_eq_right hn, ite_eq_left ((R.2.complete y y).elim id id)]
        exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
      · exact fun hxy => ENNReal.tsum_le_tsum (hmono x y hxy)
    have hVm : Measurable fun R x => (V R x).toReal := by
      refine measurable_pi_iff.2 fun x => ENNReal.measurable_toReal.comp ?_
      exact Measurable.tsum fun z => Measurable.ite (hmeas x z) measurable_const
        measurable_const
    refine RURep.hasRU (P := μ) (U := fun R x => (V R x).toReal) ⟨hμ, hVm, fun A x hx => ?_⟩
    rw [hρ A x hx]
    congr 1
    ext R
    exact forall₂_congr fun y _ => (hle R x y).symm

end Strzalecki.RandomUtility
