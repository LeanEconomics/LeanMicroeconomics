/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.IndependentUtility
import StrzaleckiRandomUtility.IndependentShocks
import StrzaleckiStochasticRisk.RandomExpectedUtility
import StrzaleckiStochasticRisk.ShockGap

/-!
# Additive random expected utility

Strzalecki, *Stochastic Choice Theory*, Definition 4.13 (p. 52) and Section 4.5 (pp. 56-57):
expected utility plus a shock that is i.i.d. across lotteries.

* `IIDAREURep P v ε ν ρ`: the utility of the lottery `p` is `E_p v + ε(p)`, the shocks `ε(p)` are
  independent with the common distribution `ν`, and they are smooth. Such a representation exists
  for every `v` and every distribution `ν` with a density.
* `IIDAREURep.binary_eq`: the binary choice probabilities are `gap ν (E_p v - E_q v)`. Hence the
  stochastic preference `p ≽* q :⇔ ρ(p, q) ≥ 1/2` is the expected utility preference of `v`, which
  gives Axioms 4.20 and 4.21, and strong stochastic transitivity.
* `StochPref`, `WST`, `SST` are defined for an arbitrary set of alternatives (Sections 3.7 and 4.6).
* Positivity needs shocks with full support (`IIDAREURep.positivity`): without it, it can fail
  (`claim_4_6_positivity_printed_false`).
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

universe u

/-! ### Stochastic preference and stochastic transitivity -/

variable {X : Type u}

/-- The **stochastic preference** (Strzalecki, p. 56): `x ≽* y` iff `ρ(x, y) ≥ 1/2`. -/
def StochPref (ρ : SCF X) (x y : X) : Prop := 1 / 2 ≤ ρ.binary x y

/-- **Weak stochastic transitivity** (Strzalecki, p. 58): the stochastic preference is
transitive. -/
def WST (ρ : SCF X) : Prop := ∀ x y z, StochPref ρ x y → StochPref ρ y z → StochPref ρ x z

/-- **Strong stochastic transitivity** (Strzalecki, p. 58): if `ρ(x, y) ≥ 1/2` and `ρ(y, z) ≥ 1/2`,
then `ρ(x, z) ≥ max (ρ(x, y), ρ(y, z))`. -/
def SST (ρ : SCF X) : Prop := ∀ x y z, StochPref ρ x y → StochPref ρ y z →
  max (ρ.binary x y) (ρ.binary y z) ≤ ρ.binary x z

theorem SST.wst {ρ : SCF X} (h : SST ρ) : WST ρ := fun x y z h1 h2 =>
  (h1.trans (le_max_left _ _)).trans (h x y z h1 h2)

/-! ### Definition 4.13 -/

variable {Z : Type u} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Z → ℝ}
  {ε : Ω → Lottery Z → ℝ} {ν : Measure ℝ} {ρ : SCF (Lottery Z)}

variable (P v ε ν ρ) in
/-- **Definition 4.13** (Strzalecki, p. 52): `ρ` is represented by the **additive random expected
utility** `U(p) = E_p v + ε(p)`, where the smooth shocks `ε(p)` are independent across lotteries
with the common distribution `ν`. -/
structure IIDAREURep : Prop where
  aru : ARURep P (EU v) ε ρ
  indep : iIndepFun (fun p ω => ε ω p) P
  law : ∀ p, P.map (fun ω => ε ω p) = ν

/-- **Definition 4.13** (Strzalecki, p. 52): `ρ` has an i.i.d. additive random expected utility
representation, the book's `ρ ∼ i.i.d. AREU`. -/
def HasIIDAREU (ρ : SCF (Lottery Z)) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (v : Z → ℝ) (ε : Ω → Lottery Z → ℝ)
    (ν : Measure ℝ), IIDAREURep P v ε ν ρ

/-- **I.i.d. AREU is a special case of ARU, and hence of RU** (Strzalecki, p. 52). -/
theorem HasIIDAREU.hasRU : HasIIDAREU ρ → HasRU ρ :=
  fun ⟨Ω, m, P, _, _, _, h⟩ => ⟨Ω, m, P, _, h.aru.ru⟩

/-- **I.i.d. additive random expected utilities exist** for every Bernoulli utility `v` and every
distribution `ν` of the shocks that has a density. -/
theorem exists_iidAREURep (v : Z → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ν ≪ volume) :
    ∃ ρ : SCF (Lottery Z), IIDAREURep (Measure.infinitePi fun _ : Lottery Z => ν) v
      (fun e => e) ν ρ := by
  obtain ⟨hind, hlaw⟩ := CE.StochasticChoice.canonical_shocks (X := Lottery Z) ν
  obtain ⟨ρ, hρ⟩ := exists_aruRep (Measure.infinitePi fun _ : Lottery Z => ν)
    (ε := fun e : Lottery Z → ℝ => e) measurable_id
    (isSmooth_of_independent hind (fun x => measurable_pi_apply x) fun x => by rwa [hlaw x]) (EU v)
  exact ⟨ρ, hρ, hind, hlaw⟩

namespace IIDAREURep

theorem measurable_shock (h : IIDAREURep P v ε ν ρ) (p : Lottery Z) :
    Measurable fun ω => ε ω p := measurable_pi_iff.1 h.aru.measurable p

/-- There is at least one lottery, because the shocks have a distribution. -/
theorem isProbabilityMeasure (h : IIDAREURep P v ε ν ρ) (p : Lottery Z) :
    IsProbabilityMeasure ν := by
  have := h.aru.ru.isProb
  rw [← h.law p]
  exact (Measure.isProbabilityMeasure_map_iff (h.measurable_shock p).aemeasurable).2 inferInstance

/-- The distribution of the shocks has a density. -/
theorem absolutelyContinuous (h : IIDAREURep P v ε ν ρ) (p : Lottery Z) : ν ≪ volume := by
  let A : Finset (Lottery Z) := {p}
  have hp : p ∈ A := Finset.mem_singleton_self p
  have h1 := (h.aru.smooth A).map (measurable_pi_apply (⟨p, hp⟩ : A))
  have h2 : Measurable fun ω (x : A) => ε ω x := measurable_pi_iff.2 fun x => h.measurable_shock x
  rw [Measure.map_map (measurable_pi_apply _) h2] at h1
  rw [← h.law p]
  refine h1.trans ?_
  rw [volume_pi]
  exact (Measure.quasiMeasurePreserving_eval (fun _ : A => (volume : Measure ℝ))
    ⟨p, hp⟩).absolutelyContinuous

theorem nullSingletonClass (h : IIDAREURep P v ε ν ρ) (p : Lottery Z) : NullSingletonClass ν :=
  ⟨fun x => h.absolutelyContinuous p (measure_singleton x)⟩

/-- The joint distribution of the shocks of two different lotteries. -/
theorem map_pair (h : IIDAREURep P v ε ν ρ) {p q : Lottery Z} (hpq : p ≠ q) :
    P.map (fun ω => (ε ω p, ε ω q)) = ν.prod ν := by
  have := h.aru.ru.isProb
  rw [(indepFun_iff_map_prod_eq_prod_map_map (h.measurable_shock p).aemeasurable
    (h.measurable_shock q).aemeasurable).1 (h.indep.indepFun hpq), h.law, h.law]

/-- **Binary choice probabilities depend on the difference of the expected utilities**: `ρ(p, q)` is
the probability that the difference of two independent shocks is at most `E_p v - E_q v`. -/
theorem binary_eq (h : IIDAREURep P v ε ν ρ) (p q : Lottery Z) :
    ρ.binary p q = gap ν (EU v p - EU v q) := by
  classical
  have := h.isProbabilityMeasure p
  have := h.nullSingletonClass p
  by_cases hpq : p = q
  · rw [hpq, SCF.binary_self, sub_self, gap_zero]
  · rw [ρ.binary_of_ne hpq, h.aru.ru.prob_eq _ p (by simp), gap, ← h.map_pair hpq,
      map_measureReal_apply ((h.measurable_shock p).prodMk (h.measurable_shock q))
        (measurableSet_gap _)]
    congr 1
    ext ω
    simp only [argmaxEvent, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, true_and]
    constructor <;> intro h <;> linarith

/-- **The stochastic preference is the expected utility preference of `v`**. -/
theorem representsPref (h : IIDAREURep P v ε ν ρ) : RepresentsPref (EU v) (StochPref ρ) := by
  intro p q
  have := h.isProbabilityMeasure p
  have := h.nullSingletonClass p
  rw [StochPref, h.binary_eq, half_le_gap_iff, sub_nonneg]

/-- **Axiom 4.20, Stochastic Independence** (Strzalecki, p. 56), holds in every i.i.d. AREU: the
stochastic preference satisfies the vNM Independence axiom 4.2. -/
theorem claim_4_5_stochastic_independence (h : IIDAREURep P v ε ν ρ) :
    VNMIndependence (StochPref ρ) := h.representsPref.vnmIndependence

/-- **Axiom 4.21, Stochastic Continuity** (Strzalecki, p. 56), holds in every i.i.d. AREU: the
stochastic preference satisfies the Archimedean axiom 4.3. -/
theorem claim_4_5_stochastic_continuity (h : IIDAREURep P v ε ν ρ) :
    ArchimedeanContinuity (StochPref ρ) := h.representsPref.archimedean

/-- **I.i.d. AREU satisfies strong stochastic transitivity** (Strzalecki, p. 58, Table 4.1). -/
theorem claim_4_6_sst (h : IIDAREURep P v ε ν ρ) : SST ρ := by
  intro p q r h1 h2
  have := h.isProbabilityMeasure p
  rw [h.representsPref] at h1 h2
  rw [h.binary_eq, h.binary_eq, h.binary_eq]
  exact max_le (gap_mono ν (by linarith)) (gap_mono ν (by linarith))

/-- **Positivity of i.i.d. AREU** (Strzalecki, p. 58, Table 4.1), if every open interval has
positive probability under the distribution of the shocks. -/
theorem positivity [ν.IsOpenPosMeasure] (h : IIDAREURep P v ε ν ρ) : Positivity ρ := by
  classical
  intro A p hp
  have := h.isProbabilityMeasure p
  have hm : Measurable fun ω (x : A) => ε ω x := measurable_pi_iff.2 fun x => h.measurable_shock x
  have hmap : P.map (fun ω (x : A) => ε ω x) = Measure.pi fun _ : A => ν := by
    rw [map_restrict_independent h.indep h.measurable_shock A]
    simp only [h.law]
  let O : Set (A → ℝ) := {e | ∀ q : A, q ≠ ⟨p, hp⟩ → EU v q + e q < EU v p + e ⟨p, hp⟩}
  have hO : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun q => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) (by fun_prop)
  have hne : O.Nonempty := by
    refine ⟨fun q => if q = ⟨p, hp⟩ then 1 else EU v p - EU v q, fun q hq => ?_⟩
    simp only [hq, ↓reduceIte]
    linarith
  have h1 := hO.measure_pos (Measure.pi fun _ : A => ν) hne
  rw [← hmap, Measure.map_apply hm hO.measurableSet] at h1
  have := h.aru.ru.isProb
  rw [h.aru.ru.prob_eq A p hp, measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨h1.trans_le (measure_mono fun ω hω q hq => ?_), measure_lt_top _ _⟩
  by_cases hqp : q = p
  · rw [hqp]
  · exact (hω ⟨q, hq⟩ fun e => hqp (congrArg Subtype.val e)).le

end IIDAREURep

/-! ### Instances -/

/-- The uniform distribution on the unit interval, a distribution of shocks with a density but
without full support. -/
noncomputable abbrev uniformShock : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem uniformShock_facts : IsProbabilityMeasure uniformShock ∧ uniformShock ≪ volume ∧
    uniformShock (Set.Icc 0 1) = 1 := by
  have h1 : uniformShock (Set.Icc 0 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
    simp
  refine ⟨⟨?_⟩, Measure.restrict_le_self.absolutelyContinuous, h1⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-- A probability distribution with a density and full support exists: the Gumbel distribution. -/
theorem fullSupport_instance : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ≪ volume ∧
    ν.IsOpenPosMeasure :=
  ⟨CE.StochasticChoice.gumbelMeasure 1, CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos,
    gumbel_absolutelyContinuous, volume_absolutelyContinuous_gumbel.isOpenPosMeasure⟩

/-- **I.i.d. AREU with Positivity** exist for every Bernoulli utility `v`. -/
theorem claim_4_6_positivity_instance (v : Z → ℝ) : ∃ (ν : Measure ℝ) (ρ : SCF (Lottery Z)),
    IsProbabilityMeasure ν ∧ IIDAREURep (Measure.infinitePi fun _ : Lottery Z => ν) v (fun e => e)
      ν ρ ∧ HasIIDAREU ρ ∧ Positivity ρ := by
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  obtain ⟨ρ, h⟩ := exists_iidAREURep v ν h2
  exact ⟨ν, ρ, h1, h, ⟨_, _, _, _, _, _, h⟩, h.positivity⟩

/-- **Positivity can fail in i.i.d. AREU** (Strzalecki, p. 58, Table 4.1): if the shocks are
uniformly distributed on the unit interval and the prize `x` has a Bernoulli utility that is larger
by one than that of `y`, then `y` is never chosen over `x`. -/
theorem claim_4_6_positivity_printed_false {x y : Z} (hxy : x ≠ y) :
    ∃ ρ : SCF (Lottery Z), HasIIDAREU ρ ∧ ¬ Positivity ρ := by
  classical
  obtain ⟨h1, h2, h3⟩ := uniformShock_facts
  obtain ⟨ρ, h⟩ := exists_iidAREURep (fun z => if z = x then (1 : ℝ) else 0) uniformShock h2
  refine ⟨ρ, ⟨_, _, _, _, _, _, h⟩, fun hp => ?_⟩
  have hne : pointMass x ≠ pointMass y := pointMass_injective.ne hxy
  have h4 : ρ.binary (pointMass x) (pointMass y) = 1 := by
    rw [h.binary_eq, EU_pointMass, EU_pointMass]
    exact gap_eq_one _ h3 (by simp [hxy.symm])
  have h5 := hp {pointMass y, pointMass x} (pointMass y) (by simp)
  have h6 := ρ.binary_add (pointMass x) (pointMass y)
  rw [ρ.binary_of_ne hne.symm] at h6
  linarith

end Strzalecki.StochasticRisk
