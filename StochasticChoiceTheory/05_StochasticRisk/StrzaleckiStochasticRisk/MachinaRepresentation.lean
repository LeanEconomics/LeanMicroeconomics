/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.OrderPairs
import StrzaleckiStochasticRisk.RationalMixing

/-!
# Rational mixing and Machina representations

Strzalecki, *Stochastic Choice Theory*, Section 4.7 (p. 60): Proposition 4.26 (Cerreia-Vioglio,
Dillenberger, Ortoleva and Riella, 2019). A stochastic choice function on the finite menus of Borel
lotteries on a compact interval satisfies Rational Mixing iff it has a Machina representation.

Sufficiency: `RationalMixing.acyclicPair` says that revealed preference together with first-order
stochastic dominance has no cycle with a strict dominance, and the extension theorem for order pairs
(Chambers and Echenique, Theorem 1.5) gives a complete and transitive extension. The book asks for a
preference relation, not for a utility function, so no continuity is involved.

`proposition_4_26_weak_monotone_false`: "FOSD-monotone" has to include that strict dominance gives
strict preference. If only `p ≥_FOSD q ⟹ p ≿ q` were asked, then total indifference would represent
every stochastic choice function.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory

variable {a b : ℝ}

/-- **Necessity in Proposition 4.26**: a stochastic choice function with a Machina representation
satisfies Rational Mixing. -/
theorem MachinaRep.rationalMixing {ρ : RandomUtility.SCF (BorelLottery a b)}
    {B : BorelLottery a b → BorelLottery a b → Prop} (h : MachinaRep ρ B) : RationalMixing ρ := by
  intro k hk A hA q hq hs
  have hchain : ∀ i, 1 ≤ i → i ≤ k → B (averageChoice ρ (A 1)) (averageChoice ρ (A i)) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => h.monotone.1 _ _ (borelFOSD_refl _)
    | succ i hi ih =>
      exact fun hik => h.isPreference.trans _ _ _ (ih (by omega))
        (h.best _ _ (hA i hi (by omega)))
  exact (h.monotone.2 _ _ hs).2
    (h.isPreference.trans _ _ _ (hchain k (by omega) le_rfl) (h.best _ _ hq))

/-- **Sufficiency in Proposition 4.26**: Rational Mixing gives a Machina representation. -/
theorem RationalMixing.hasMachinaRep {ρ : RandomUtility.SCF (BorelLottery a b)}
    (h : RationalMixing ρ) : HasMachinaRep ρ := by
  have hP : CE.Foundations.IsOrderPair (MixingAtLeast ρ) BorelStrictFOSD :=
    fun _ _ hs => Or.inr hs.1
  obtain ⟨B, hB, h1, h2⟩ := (CE.Foundations.theorem_1_5 hP).2 h.acyclicPair
  exact ⟨B, hB, ⟨fun p q hpq => h1 p q (Or.inr hpq), h2⟩,
    fun A q hq => h1 _ _ (Or.inl ⟨A, rfl, hq⟩)⟩

/-- **Proposition 4.26** (Cerreia-Vioglio, Dillenberger, Ortoleva and Riella 2019; Strzalecki,
p. 60). A stochastic choice function on the finite menus of Borel probability measures on a compact
interval satisfies Rational Mixing iff it has a Machina representation. -/
theorem proposition_4_26 (ρ : RandomUtility.SCF (BorelLottery a b)) :
    RationalMixing ρ ↔ HasMachinaRep ρ :=
  ⟨RationalMixing.hasMachinaRep, fun ⟨_, h⟩ => h.rationalMixing⟩

/-! ### Stochastic choice functions with given average choices -/

/-- Every selection of a lottery from the convex hull of each menu is the average choice of some
stochastic choice function. -/
theorem exists_scf_averageChoice
    (r : RandomUtility.Menu (BorelLottery a b) → BorelLottery a b)
    (hr : ∀ A, r A ∈ mixtureHull A.1) :
    ∃ ρ : RandomUtility.SCF (BorelLottery a b), ∀ A, averageChoice ρ A = r A := by
  classical
  choose w h0 h1 h using hr
  let ρ : RandomUtility.SCF (BorelLottery a b) :=
    RandomUtility.SCF.mk' (fun A q => if hA : A.Nonempty then w ⟨A, hA⟩ q else 0)
      (fun A q hq => by
        have hA : A.Nonempty := ⟨q, hq⟩
        simpa only [hA, ↓reduceDIte] using h0 ⟨A, hA⟩ q hq)
      (fun A hA => by simpa only [hA, ↓reduceDIte] using h1 ⟨A, hA⟩)
  refine ⟨ρ, fun A => ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [h A]
  change weightedSum (ρ.P A.1) A.1 = _
  refine Finset.sum_congr rfl fun q hq => ?_
  have h2 : ρ.P A.1 q = w A q := by
    refine (RandomUtility.SCF.mk'_apply hq).trans ?_
    simp only [A.2, ↓reduceDIte]
  rw [h2]

/-! ### Weak monotonicity is not enough -/

/-- The lottery that gives the prize `z` for sure. -/
noncomputable def borelPoint (z : Set.Icc a b) : BorelLottery a b :=
  ⟨Measure.dirac z, inferInstance⟩

theorem integral_borelPoint (z : Set.Icc a b) (u : Set.Icc a b → ℝ) :
    ∫ x, u x ∂(borelPoint z : Measure (Set.Icc a b)) = u z := by
  change ∫ x, u x ∂(Measure.dirac z) = u z
  exact integral_dirac u z

theorem borelPoint_strict {y z : Set.Icc a b} (h : y < z) :
    BorelStrictFOSD (borelPoint z) (borelPoint y) := by
  refine borelStrictFOSD_iff_lt.2 ⟨fun u hu => ?_, fun x => x, fun _ _ hxy => hxy, ?_⟩
  · rw [integral_borelPoint, integral_borelPoint]
    exact hu h.le
  · rw [integral_borelPoint, integral_borelPoint]
    exact h

/-- **Proposition 4.26 with weak monotonicity only is false** (Strzalecki, pp. 59-60). If a Machina
representation is only asked to satisfy `p ≥_FOSD q ⟹ p ≿ q`, then on every interval `a < b` there
is a stochastic choice function that has one and violates Rational Mixing. -/
theorem proposition_4_26_weak_monotone_false (hab : a < b) :
    ∃ ρ : RandomUtility.SCF (BorelLottery a b),
      (∃ B : BorelLottery a b → BorelLottery a b → Prop, CE.Foundations.IsPreference B ∧
        (∀ p q, BorelFOSD p q → B p q) ∧
        ∀ A : RandomUtility.Menu (BorelLottery a b), ∀ q ∈ mixtureHull A.1,
          B (averageChoice ρ A) q) ∧ ¬ RationalMixing ρ := by
  classical
  let x : BorelLottery a b := borelPoint ⟨a, le_rfl, hab.le⟩
  let y : BorelLottery a b := borelPoint ⟨b, hab.le, le_rfl⟩
  have hne : ∀ A : RandomUtility.Menu (BorelLottery a b), ∃ q, q ∈ A.1 := fun A => A.2
  choose c hc using hne
  obtain ⟨ρ, hρ⟩ := exists_scf_averageChoice
    (fun A : RandomUtility.Menu (BorelLottery a b) => if x ∈ A.1 then x else c A)
    (fun A => by
      split_ifs with h
      · exact subset_mixtureHull h
      · exact subset_mixtureHull (hc A))
  refine ⟨ρ, ⟨fun _ _ => True, ⟨fun _ _ => Or.inl trivial, fun _ _ _ _ _ => trivial⟩,
    fun _ _ _ => trivial, fun _ _ _ => trivial⟩, fun h => ?_⟩
  let A : RandomUtility.Menu (BorelLottery a b) := ⟨{x, y}, Finset.insert_nonempty _ _⟩
  refine h.one A (q := y) (subset_mixtureHull (by simp [A])) ?_
  rw [hρ A]
  simp only [A, Finset.mem_insert, true_or, ↓reduceIte]
  exact borelPoint_strict (Subtype.mk_lt_mk.2 hab)

end Strzalecki.StochasticRisk
