/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.OrderPairs
import StrzaleckiRandomUtility.StochasticChoice
import StrzaleckiStochasticRisk.BorelLotteries

/-!
# Rational mixing

Strzalecki, *Stochastic Choice Theory*, Section 4.7 (pp. 59-60): the average choice `ρ̄(A)`, Machina
representations, Axiom 4.25 (Rational Mixing), and the consequences of the axiom for revealed
preference that Proposition 4.26 needs.

The average choice from `A` is **revealed preferred** to every element of `co(A)`. Axiom 4.25 rules
out a chain of such revelations that is closed by *one* strict dominance. The step that makes one
enough is `MixingRevealed.absorb`: if the average choice `x` from a menu `A` is revealed preferred
to `y`, and `y` strictly dominates `z`, then `x` is also revealed preferred to `z`, by the menu
`{x, z}`. For if the average choice from `{x, z}` were `t x + (1 - t) z` with `t < 1`, then
`t x + (1 - t) y`, an element of `co(A)`, would strictly dominate it, which the axiom with `k = 2`
excludes. So dominance steps inside a longer cycle can be removed one after the other.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory Relation

variable {a b : ℝ}

/-! ### Average choice, Machina representations, the axiom -/

/-- The **average choice** `ρ̄(A) = ∑_{q ∈ A} ρ(q, A) q` (Strzalecki, p. 59): the lottery that the
stochastic choices from the menu `A` induce. -/
noncomputable def averageChoice (ρ : RandomUtility.SCF (BorelLottery a b))
    (A : RandomUtility.Menu (BorelLottery a b)) : BorelLottery a b :=
  ⟨weightedSum (ρ.P A.1) A.1, weightedSum_isProbabilityMeasure (fun q _ => ρ.nonneg A.1 q)
    (ρ.sum_eq_one A.1 A.2)⟩

/-- A relation `≿` on lotteries is **FOSD-monotone** (Strzalecki, p. 59): `p ≥_FOSD q` implies
`p ≿ q`, and `p >_FOSD q` implies `p ≻ q`. The strict half is needed:
see `proposition_4_26_weak_monotone_false`. -/
def FOSDMonotone (B : BorelLottery a b → BorelLottery a b → Prop) : Prop :=
  (∀ p q, BorelFOSD p q → B p q) ∧ ∀ p q, BorelStrictFOSD p q → CE.Foundations.StrictPart B p q

variable (ρ : RandomUtility.SCF (BorelLottery a b))
  (B : BorelLottery a b → BorelLottery a b → Prop)

/-- The preference `≿` is a **Machina representation** of `ρ` (Strzalecki, p. 59): it is complete,
transitive and FOSD-monotone, and `ρ̄(A) ≿ q` for all menus `A` and all `q ∈ co(A)`. -/
structure MachinaRep : Prop where
  isPreference : CE.Foundations.IsPreference B
  monotone : FOSDMonotone B
  best : ∀ A : RandomUtility.Menu (BorelLottery a b), ∀ q ∈ mixtureHull A.1,
    B (averageChoice ρ A) q

/-- `ρ` **has a Machina representation** (Strzalecki, p. 59). -/
def HasMachinaRep (ρ : RandomUtility.SCF (BorelLottery a b)) : Prop :=
  ∃ B : BorelLottery a b → BorelLottery a b → Prop, MachinaRep ρ B

/-- **Axiom 4.25** (Rational Mixing; Strzalecki, p. 60). For all `k ≥ 2` and menus `A₁, …, A_k` with
`ρ̄(A₂) ∈ co(A₁), …, ρ̄(A_k) ∈ co(A_{k-1})`, no `q ∈ co(A_k)` strictly dominates `ρ̄(A₁)`. -/
def RationalMixing (ρ : RandomUtility.SCF (BorelLottery a b)) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ A : ℕ → RandomUtility.Menu (BorelLottery a b),
    (∀ i, 1 ≤ i → i < k → averageChoice ρ (A (i + 1)) ∈ mixtureHull (A i).1) →
    ∀ q ∈ mixtureHull (A k).1, ¬ BorelStrictFOSD q (averageChoice ρ (A 1))

variable {ρ}

theorem averageChoice_mem (ρ : RandomUtility.SCF (BorelLottery a b))
    (A : RandomUtility.Menu (BorelLottery a b)) : averageChoice ρ A ∈ mixtureHull A.1 :=
  ⟨ρ.P A.1, fun q _ => ρ.nonneg A.1 q, ρ.sum_eq_one A.1 A.2, rfl⟩

/-- The expected utility of the average choice is the average of the expected utilities. -/
theorem integral_averageChoice (ρ : RandomUtility.SCF (BorelLottery a b))
    (A : RandomUtility.Menu (BorelLottery a b)) {u : Set.Icc a b → ℝ}
    (hu : ∀ q : BorelLottery a b, Integrable u (q : Measure (Set.Icc a b))) :
    ∫ z, u z ∂(averageChoice ρ A : Measure (Set.Icc a b)) =
      ∑ q ∈ A.1, ρ.P A.1 q * ∫ z, u z ∂(q : Measure (Set.Icc a b)) :=
  integral_weightedSum (fun q _ => ρ.nonneg A.1 q) hu

/-- The axiom for `k = 1`, which the book does not list, follows from the case `k = 2`: no element
of `co(A)` strictly dominates `ρ̄(A)`. -/
theorem RationalMixing.one (h : RationalMixing ρ) (A : RandomUtility.Menu (BorelLottery a b))
    {q : BorelLottery a b} (hq : q ∈ mixtureHull A.1) :
    ¬ BorelStrictFOSD q (averageChoice ρ A) :=
  h 2 le_rfl (fun _ => A) (fun _ _ _ => averageChoice_mem ρ A) q hq

/-- The axiom for `k = 2`. -/
theorem RationalMixing.two (h : RationalMixing ρ) (A B : RandomUtility.Menu (BorelLottery a b))
    (hB : averageChoice ρ B ∈ mixtureHull A.1) {q : BorelLottery a b}
    (hq : q ∈ mixtureHull B.1) : ¬ BorelStrictFOSD q (averageChoice ρ A) := by
  refine h 2 le_rfl (fun i => if i = 1 then A else B) (fun i h1 h2 => ?_) q (by simpa using hq)
  obtain rfl : i = 1 := by omega
  simpa using hB

/-! ### Revealed preference -/

/-- `x` is **revealed preferred** to `y`: `x` is the average choice from a menu whose convex hull
contains `y`. -/
def MixingRevealed (ρ : RandomUtility.SCF (BorelLottery a b)) (x y : BorelLottery a b) : Prop :=
  ∃ A : RandomUtility.Menu (BorelLottery a b), averageChoice ρ A = x ∧ y ∈ mixtureHull A.1

/-- **A dominance step can be absorbed**: under Rational Mixing, if `x` is revealed preferred to `y`
and `y` strictly dominates `z`, then `x` is revealed preferred to `z`. -/
theorem MixingRevealed.absorb (h : RationalMixing ρ) {x y z : BorelLottery a b}
    (hxy : MixingRevealed ρ x y) (hyz : BorelStrictFOSD y z) : MixingRevealed ρ x z := by
  classical
  obtain ⟨A, rfl, hy⟩ := hxy
  let B : RandomUtility.Menu (BorelLottery a b) :=
    ⟨{averageChoice ρ A, z}, Finset.insert_nonempty _ _⟩
  have hx : averageChoice ρ A ∈ mixtureHull B.1 := subset_mixtureHull (by simp [B])
  have hz : z ∈ mixtureHull B.1 := subset_mixtureHull (by simp [B])
  obtain ⟨t, ht⟩ := mem_mixtureHull_pair.1 (averageChoice_mem ρ B)
  rcases eq_or_lt_of_le t.2.2 with h1 | h1
  · have h2 : t = 1 := Subtype.ext h1
    rw [h2, borelMix_one] at ht
    exact ⟨B, ht, hz⟩
  · refine absurd ?_ (h.two B A hx (borelMix_mem_mixtureHull (averageChoice_mem ρ A) hy t))
    rw [ht]
    exact borelMix_strict_right h1 hyz _

/-- A chain of revealed preferences is a sequence of menus as in Axiom 4.25. -/
theorem MixingRevealed.exists_menus {x y : BorelLottery a b} (h : TransGen (MixingRevealed ρ) x y) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A : ℕ → RandomUtility.Menu (BorelLottery a b),
      averageChoice ρ (A 1) = x ∧ y ∈ mixtureHull (A k).1 ∧
      ∀ i, 1 ≤ i → i < k → averageChoice ρ (A (i + 1)) ∈ mixtureHull (A i).1 := by
  induction h with
  | single h =>
    obtain ⟨A, hx, hy⟩ := h
    exact ⟨1, le_rfl, fun _ => A, hx, hy, fun i h1 h2 => absurd h2 (by omega)⟩
  | tail _ h ih =>
    obtain ⟨k, hk, A, hx, hy, hA⟩ := ih
    obtain ⟨B, rfl, hz⟩ := h
    refine ⟨k + 1, by omega, fun i => if i = k + 1 then B else A i, ?_, ?_, fun i h1 h2 => ?_⟩
    · simpa [show k ≠ 0 by omega] using hx
    · simpa using hz
    · rcases eq_or_ne i k with rfl | hne
      · simpa using hy
      · simpa [hne, show i ≠ k + 1 by omega] using hA i h1 (by omega)

/-- Under Rational Mixing no chain of revealed preferences ends in a lottery that strictly dominates
its first member. -/
theorem RationalMixing.no_chain (h : RationalMixing ρ) {x y : BorelLottery a b}
    (hxy : TransGen (MixingRevealed ρ) x y) : ¬ BorelStrictFOSD y x := by
  obtain ⟨k, hk, A, rfl, hy, hA⟩ := MixingRevealed.exists_menus hxy
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · obtain rfl : k = 1 := by omega
    exact h.one (A 1) hy
  · exact h k h2 A hA y hy

/-- `x` is **directly at least as good as** `y`: by revealed preference or by dominance. -/
def MixingAtLeast (ρ : RandomUtility.SCF (BorelLottery a b)) (x y : BorelLottery a b) : Prop :=
  MixingRevealed ρ x y ∨ BorelFOSD x y

/-- **Normal form of chains.** Under Rational Mixing every chain of revealed preferences and
dominances is a dominance, or a dominance followed by a chain of revealed preferences alone. -/
theorem RationalMixing.normal_form (h : RationalMixing ρ) {x y : BorelLottery a b}
    (hxy : ReflTransGen (MixingAtLeast ρ) x y) :
    BorelFOSD x y ∨ ∃ x', BorelFOSD x x' ∧ TransGen (MixingRevealed ρ) x' y := by
  induction hxy with
  | refl => exact Or.inl (borelFOSD_refl x)
  | tail _ hyz ih =>
    rename_i y z _
    rcases ih with ih | ⟨x', hx, hc⟩
    · rcases hyz with hyz | hyz
      · exact Or.inr ⟨y, ih, TransGen.single hyz⟩
      · exact Or.inl (ih.trans hyz)
    · refine Or.inr ⟨x', hx, ?_⟩
      rcases hyz with hyz | hyz
      · exact hc.tail hyz
      · by_cases hne : y = z
        · exact hne ▸ hc
        · have hs : BorelStrictFOSD y z := borelStrictFOSD_iff_ne.2 ⟨hyz, hne⟩
          rcases TransGen.tail'_iff.1 hc with ⟨w, hw, hwy⟩
          exact TransGen.tail' hw (hwy.absorb h hs)

/-- **Cycles of every length are excluded**: under Rational Mixing the pair of `MixingAtLeast ρ` and
strict dominance is acyclic, however many dominance steps a cycle has. -/
theorem RationalMixing.acyclicPair (h : RationalMixing ρ) :
    CE.Foundations.AcyclicPair (MixingAtLeast ρ) BorelStrictFOSD := by
  intro x y hxy hyx
  rcases h.normal_form hxy with h1 | ⟨x', h1, h2⟩
  · exact hyx.2 h1
  · exact h.no_chain h2 (hyx.trans_right h1)

end Strzalecki.StochasticRisk
