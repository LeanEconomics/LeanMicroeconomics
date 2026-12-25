/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.Luce
import StrzaleckiRandomUtility.AdditiveUtility
import StrzaleckiStochasticRisk.AdditiveExpectedUtility

/-!
# Luce expected utility

Strzalecki, *Stochastic Choice Theory*, Definition 4.22 and Proposition 4.23 (pp. 56-57), with the
proof of Appendix A.4.1. The set `Z` of prizes is arbitrary.

* `HasLEU ρ`: `ρ` is a Luce model with weights `w(p) = h(E_p v)`, where `h` is positive, and
  strictly increasing on the convex hull of the range of `v`.
* `proposition_4_23`: this holds iff `ρ` satisfies Positivity, Luce's IIA, Stochastic Independence
  and Stochastic Continuity.
* `claim_4_5_exponential`: for `h = exp` it is the i.i.d. additive random expected utility with
  Gumbel shocks.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {Z : Type u} {ρ : SCF (Lottery Z)}

/-- The expected utilities of lotteries fill the convex hull of the range of the Bernoulli
utility. -/
theorem range_EU (v : Z → ℝ) : Set.range (EU v) = convexHull ℝ (Set.range v) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro _ ⟨p, rfl⟩
    rw [EU_eq_support]
    exact (convex_convexHull ℝ _).sum_mem (fun z _ => p.weights_nonneg z)
      (weights_sum_eq_one (Finset.Subset.refl _)) fun z _ => subset_convexHull ℝ _ ⟨z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨pointMass z, EU_pointMass v z⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
    refine ⟨mix ⟨a, ha, by linarith⟩ p q, ?_⟩
    rw [EU_mix, smul_eq_mul, smul_eq_mul]
    change a * _ + (1 - a) * _ = _
    rw [← hab, add_sub_cancel_left]

/-- **Definition 4.22, Luce expected utility** (Strzalecki, p. 56), with the Bernoulli utility `v`
and the function `h`: `ρ(p, A) = h(E_p v) / ∑_{q ∈ A} h(E_q v)`. -/
structure LEURep (v : Z → ℝ) (h : ℝ → ℝ) (ρ : SCF (Lottery Z)) : Prop where
  pos : ∀ t, 0 < h t
  strictMono : StrictMonoOn h (convexHull ℝ (Set.range v))
  prob_eq : ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p = h (EU v p) / ∑ q ∈ A, h (EU v q)

/-- **Definition 4.22** (Strzalecki, p. 56): `ρ` has a Luce expected utility representation, the
book's `ρ ∼ LEU`. -/
def HasLEU (ρ : SCF (Lottery Z)) : Prop := ∃ v h, LEURep v h ρ

/-- In a Luce model, `x ≽* y` iff the weight of `x` is at least the weight of `y`. -/
theorem stochPref_luce {X : Type u} {ρ : SCF X} {w : X → ℝ}
    (h : CE.StochasticChoice.LuceIndex ρ w) (x y : X) : StochPref ρ x y ↔ w y ≤ w x := by
  classical
  have hw := CE.StochasticChoice.luce_index_pos h
  rw [StochPref]
  by_cases hxy : x = y
  · rw [hxy, ρ.binary_self]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · rw [ρ.binary_of_ne hxy, h.2 _ x (by simp), Finset.sum_pair hxy,
      div_le_div_iff₀ two_pos (add_pos (hw x) (hw y))]
    constructor <;> intro h' <;> linarith

theorem LEURep.luceIndex {v : Z → ℝ} {h : ℝ → ℝ} (H : LEURep v h ρ) :
    CE.StochasticChoice.LuceIndex ρ fun p => h (EU v p) :=
  ⟨fun _ => (H.pos _).le, H.prob_eq⟩

/-- The stochastic preference of a Luce expected utility is the expected utility preference. -/
theorem LEURep.representsPref {v : Z → ℝ} {h : ℝ → ℝ} (H : LEURep v h ρ) :
    RepresentsPref (EU v) (StochPref ρ) := by
  intro p q
  rw [stochPref_luce H.luceIndex]
  exact H.strictMono.le_iff_le (range_EU v ▸ Set.mem_range_self q)
    (range_EU v ▸ Set.mem_range_self p)

/-- **Proposition 4.23** (Strzalecki, p. 57; Dagsvik, 2008; proof in Appendix A.4.1): `ρ` has a Luce
expected utility representation iff it satisfies Positivity, Luce's IIA, Stochastic Independence
(Axiom 4.20) and Stochastic Continuity (Axiom 4.21). -/
theorem proposition_4_23 [DecidableEq (Lottery Z)] (ρ : SCF (Lottery Z)) : HasLEU ρ ↔
    (Positivity ρ ∧ ρ.LIIA) ∧ VNMIndependence (StochPref ρ) ∧
      ArchimedeanContinuity (StochPref ρ) := by
  classical
  constructor
  · rintro ⟨v, h, H⟩
    obtain ⟨h1, h2⟩ := (CE.StochasticChoice.claim_7_2_luce_iff_liia ρ).1 ⟨_, H.luceIndex⟩
    exact ⟨⟨h2, h1⟩, H.representsPref.vnmIndependence, H.representsPref.archimedean⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨w, hw⟩ := (CE.StochasticChoice.claim_7_2_luce_iff_liia ρ).2 ⟨h2, h1⟩
    have hpos := CE.StochasticChoice.luce_index_pos hw
    have hrep : RepresentsPref w (StochPref ρ) := fun p q => stochPref_luce hw p q
    obtain ⟨v, hv⟩ := hasEURep_of_axioms hrep.isPreference h3 h4
    have hwv : ∀ p q, w q ≤ w p ↔ EU v q ≤ EU v p := fun p q => (hrep p q).symm.trans (hv p q)
    let h : ℝ → ℝ := fun t => if ht : ∃ p : Lottery Z, EU v p = t then w ht.choose else 1
    have hh : ∀ p, h (EU v p) = w p := by
      intro p
      have ht : ∃ q : Lottery Z, EU v q = EU v p := ⟨p, rfl⟩
      have e : h (EU v p) = w ht.choose := dite_eq_left ht
      rw [e]
      exact le_antisymm ((hwv _ _).2 ht.choose_spec.le) ((hwv _ _).2 ht.choose_spec.ge)
    refine ⟨v, h, fun t => ?_, ?_, fun A p hp => ?_⟩
    · by_cases ht : ∃ p : Lottery Z, EU v p = t
      · obtain ⟨p, rfl⟩ := ht
        rw [hh]
        exact hpos p
      · have e : h t = 1 := dite_eq_right ht
        rw [e]
        exact one_pos
    · rw [← range_EU]
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
      rw [hh, hh]
      exact not_le.1 fun h' => absurd ((hwv _ _).1 h') (not_le.2 hpq)
    · rw [hh, hw.2 A p hp]
      simp only [hh]

/-- **Luce expected utility with the exponential function is an i.i.d. additive random expected
utility** (Strzalecki, p. 57), namely the one with Gumbel shocks. -/
theorem claim_4_5_exponential {v : Z → ℝ} (H : LEURep v Real.exp ρ) : HasIIDAREU ρ := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨ρ', h⟩ := exists_iidAREURep v (CE.StochasticChoice.gumbelMeasure 1)
    gumbel_absolutelyContinuous
  have hG : ∀ (p : Lottery Z) (t : ℝ), (Measure.infinitePi fun _ : Lottery Z =>
      CE.StochasticChoice.gumbelMeasure 1).real {e | e p ≤ t} = Real.exp (-Real.exp (-t)) := by
    intro p t
    have h1 := map_measureReal_apply (μ := Measure.infinitePi fun _ : Lottery Z =>
      CE.StochasticChoice.gumbelMeasure 1) (measurable_pi_apply p) (measurableSet_Iic (a := t))
    rw [h.law p, CE.StochasticChoice.gumbel_real_Iic one_pos, neg_one_mul] at h1
    exact h1.symm
  have e : ρ = ρ' := SCF.ext_of_mem fun A p hp => by
    rw [H.prob_eq A p hp, claim_1_7_logit_formula h.aru h.indep hG hp]
  rw [e]
  exact ⟨_, _, _, _, _, _, h⟩

/-- Luce expected utilities exist for every Bernoulli utility and every positive, strictly
increasing `h`; for example `h = exp`. -/
theorem claim_4_5_leu_exists (v : Z → ℝ) {h : ℝ → ℝ} (h0 : ∀ t, 0 < h t) (h1 : StrictMono h) :
    ∃ ρ, LEURep v h ρ := by
  classical
  exact ⟨CE.StochasticChoice.luceSystem (fun p => h (EU v p)) fun p => h0 _, h0, h1.strictMonoOn _,
    (CE.StochasticChoice.luceSystem_index _ _).2⟩

end Strzalecki.StochasticRisk
