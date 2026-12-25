import ChoiceUnderUncertainty.AffineUniqueness
import ChoiceUnderUncertainty.AlternativeRepresentation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Gauge
import ChoiceUnderUncertainty.StrictPreference
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import ChoiceUnderUncertainty.SimpleLottery
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.ContinuousMap.Bounded.Normed
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lotteries and the von Neumann-Morgenstern theorem

Gilboa, Section 9.2, pp. 114-118. Lotteries with finite support over an arbitrary set of
outcomes, the axioms V1-V3, and Theorem 3 with its uniqueness statement. The lotteries are the
`SimpleLottery` type of the Kreps project; `lotteryEquiv` identifies it with the book's set of
functions. The proof of sufficiency here goes through Kreps's Propositions 5.3 and 5.11. The
three proofs the book sketches are in `AlgebraicProof`, `GeometricProof` and `SeparationProof`.

Footnote 65 says that one direction of the independence axiom is enough. This is right for one
direction (`footnote_65_backward_suffices`) and false for the other
(`footnote_65_forward_printed_false`).
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

/-- The set `L` of the book (Gilboa, p. 114): functions from outcomes to `[0, 1]` with finite
support and total mass one. -/
abbrev BookLottery (X : Type*) :=
  {P : X → ℝ // (∀ x, 0 ≤ P x ∧ P x ≤ 1) ∧ {x | 0 < P x}.Finite ∧ ∑ᶠ x, P x = 1}

/-- The sum of the probabilities is a finite sum over the support (Gilboa, p. 115). -/
theorem claim_9_2_sum_well_defined {X : Type*} (P : X → ℝ) (h0 : ∀ x, 0 ≤ P x)
    (hf : {x | 0 < P x}.Finite) : ∑ᶠ x, P x = ∑ x ∈ hf.toFinset, P x := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  simpa using lt_of_le_of_ne (h0 x) (Ne.symm hx)

/-- The total mass of a simple lottery as an unrestricted finite sum. -/
theorem lottery_finsum {X : Type*} (P : SimpleLottery X) : ∑ᶠ x, P.weights x = 1 := by
  rw [← P.total, Finsupp.sum]
  exact finsum_eq_sum_of_support_subset _ (by intro x hx; simpa using hx)

/-- The book's set `L` and the type `SimpleLottery X` are the same set of lotteries
(Gilboa, p. 114). -/
noncomputable def lotteryEquiv (X : Type*) : SimpleLottery X ≃ BookLottery X where
  toFun P := ⟨fun x => P.weights x, fun x => ⟨P.nonneg x, P.weights_apply_le_one x⟩,
    P.weights.hasFiniteSupport.subset fun _ hx => ne_of_gt hx, lottery_finsum P⟩
  invFun P :=
    { weights := Finsupp.ofSupportFinite P.1 (P.2.2.1.subset fun x hx =>
        lt_of_le_of_ne (P.2.1 x).1 (Ne.symm (Function.mem_support.mp hx)))
      nonneg := fun x => (P.2.1 x).1
      total := by
        refine Eq.trans ?_ P.2.2.2
        exact (finsum_eq_sum_of_support_subset _ (by intro x hx; simpa using hx)).symm }
  left_inv P := by
    apply StdSimplex.ext
    ext x
    rfl
  right_inv P := rfl

/-- The identification keeps the probabilities. -/
theorem lotteryEquiv_apply {X : Type*} (P : SimpleLottery X) (x : X) :
    (lotteryEquiv X P).1 x = P.weights x := rfl

/-- The mixing operation (Gilboa, p. 115) is computed outcome by outcome. -/
theorem claim_9_2_mixing {X : Type*} (a : Weight) (P Q : SimpleLottery X) (x : X) :
    (lotteryEquiv X (Mix a P Q)).1 x =
      a.val * (lotteryEquiv X P).1 x + (1 - a.val) * (lotteryEquiv X Q).1 x :=
  lottery_mix_weight a P Q x

/-- Expected utility is the sum over all outcomes that appears in Theorem 3. -/
theorem expectedUtility_eq_finsum {X : Type*} (u : X → ℝ) (P : SimpleLottery X) :
    ExpectedUtility u P = ∑ᶠ x, P.weights x * u x := by
  refine (finsum_eq_sum_of_support_subset _ ?_).symm
  intro x hx
  simpa using left_ne_zero_of_mul hx

/-- **Axiom V3**, independence (Gilboa, p. 115): a common part of two mixtures does not matter,
in both directions. -/
def Independence {Z : Type*} [ConvexSpace ℝ Z] (r : Z → Z → Prop) : Prop :=
  ∀ P Q R, ∀ a : Weight, 0 < a.val → a.val < 1 → (r P Q ↔ r (Mix a P R) (Mix a Q R))

/-- **Axioms V1-V3** (Gilboa, p. 115): weak order, continuity and independence. V2 is the
`ArchimedeanMix` condition of the Kreps project. -/
def VNMAxioms {Z : Type*} [ConvexSpace ℝ Z] (r : Z → Z → Prop) : Prop :=
  Rational r ∧ ArchimedeanMix r ∧ Independence r

/-- The forward half of independence. -/
def ForwardIndependence {Z : Type*} [ConvexSpace ℝ Z] (r : Z → Z → Prop) : Prop :=
  ∀ P Q R, ∀ a : Weight, 0 < a.val → a.val < 1 → r P Q → r (Mix a P R) (Mix a Q R)

/-- The backward half of independence. -/
def BackwardIndependence {Z : Type*} [ConvexSpace ℝ Z] (r : Z → Z → Prop) : Prop :=
  ∀ P Q R, ∀ a : Weight, 0 < a.val → a.val < 1 → r (Mix a P R) (Mix a Q R) → r P Q

/-- The backward half is strict independence, by completeness. -/
theorem backward_iff_strictIndependence {Z : Type*} [ConvexSpace ℝ Z] {r : Z → Z → Prop}
    (hr : Rational r) : BackwardIndependence r ↔ StrictIndependence r := by
  constructor
  · intro h x y hxy a h0 h1 z
    exact (proposition_1_9a hr.1 _ _).mpr fun hn => hxy.2 (h y x z a h0 h1 hn)
  · intro h P Q R a h0 h1 hm
    by_contra hn
    exact (h Q P ((proposition_1_9a hr.1 _ _).mpr hn) a h0 h1 R).2 hm

/-- The axioms V1-V3 are equivalent to the mixture axioms used in the Kreps project. -/
theorem vnmAxioms_iff_mixtureAxioms {Z : Type*} [ConvexSpace ℝ Z] {r : Z → Z → Prop} :
    VNMAxioms r ↔ MixtureAxioms r := by
  constructor
  · rintro ⟨hr, hc, hi⟩
    exact ⟨hr, (proposition_5_11 hr).mpr ⟨(backward_iff_strictIndependence hr).mp
      fun P Q R a h0 h1 => (hi P Q R a h0 h1).mpr, hc⟩⟩
  · rintro ⟨hr, h⟩
    have h' := (proposition_5_11 hr).mp h
    refine ⟨hr, h'.2, fun P Q R a h0 h1 => ⟨fun hPQ => mix_monotone ⟨hr, h⟩ hPQ a R, ?_⟩⟩
    exact (backward_iff_strictIndependence hr).mpr h'.1 P Q R a h0 h1

/-- **Theorem 3** (von Neumann-Morgenstern; Gilboa, p. 118). A relation on the lotteries with
finite support over an arbitrary set satisfies V1-V3 if and only if some utility on outcomes
represents it by expected utility. -/
theorem theorem_3 {X : Type*} (r : SimpleLottery X → SimpleLottery X → Prop) :
    VNMAxioms r ↔ ∃ u : X → ℝ, ∀ P Q : SimpleLottery X,
      r P Q ↔ ∑ᶠ x, P.weights x * u x ≥ ∑ᶠ x, Q.weights x * u x := by
  rw [vnmAxioms_iff_mixtureAxioms, proposition_5_3]
  simp only [Represents, expectedUtility_eq_finsum, ge_iff_le]

/-- **Theorem 3, uniqueness** (Gilboa, p. 118). The utilities that represent a given relation
are exactly the positive affine transformations of any one of them. -/
theorem theorem_3_unique {X : Type*} {r : SimpleLottery X → SimpleLottery X → Prop}
    {u : X → ℝ} (hu : Represents (ExpectedUtility u) r) (v : X → ℝ) :
    Represents (ExpectedUtility v) r ↔ ∃ A > 0, ∃ B : ℝ, ∀ x, v x = A * u x + B := by
  constructor
  · exact proposition_5_3_unique hu
  · rintro ⟨A, hA, B, h⟩
    have h1 := positive_affine_representation hu (expectedUtility_affine u) A B hA
    have h2 : ExpectedUtility v = fun P => A * ExpectedUtility u P + B := by
      funext P
      rw [affineInMix_eq_expectedUtility h1.2 P]
      simp only [expectedUtility_pure]
      rw [funext h]
    rw [h2]
    exact h1.1

/-- Expected utility satisfies V1-V3: the necessity part of Theorem 3 (Gilboa, p. 119). -/
theorem theorem_3_necessity {X : Type*} (u : X → ℝ) :
    VNMAxioms (fun P Q : SimpleLottery X => ExpectedUtility u Q ≤ ExpectedUtility u P) :=
  vnmAxioms_iff_mixtureAxioms.mpr (proposition_5_3.mpr ⟨u, fun _ _ => Iff.rfl⟩)

/-- The axioms V1-V3 hold for a relation that is not trivial. -/
theorem vnmAxioms_instance : ∃ r : SimpleLottery Bool → SimpleLottery Bool → Prop,
    VNMAxioms r ∧ Strict r (PureLottery true) (PureLottery false) := by
  refine ⟨_, theorem_3_necessity (fun b => if b then 1 else 0), ?_⟩
  simp [Strict, expectedUtility_pure]

/-- **Footnote 70** (Herstein and Milnor; Gilboa, p. 124). On an abstract mixture space V1-V3
hold if and only if a utility that is affine in mixtures represents the relation. -/
theorem footnote_70 {Z : Type*} [ConvexSpace ℝ Z] (r : Z → Z → Prop) :
    VNMAxioms r ↔ ∃ U : Z → ℝ, Represents U r ∧
      ∀ (a : Weight) P R, U (Mix a P R) = a.val * U P + (1 - a.val) * U R :=
  vnmAxioms_iff_mixtureAxioms.trans proposition_5_4

/-- **Footnote 70, uniqueness** (Gilboa, p. 124): two affine utilities for one relation differ
by a positive affine transformation. -/
theorem footnote_70_unique {Z : Type*} [ConvexSpace ℝ Z] {r : Z → Z → Prop} {U V : Z → ℝ}
    (hU : Represents U r) (hV : Represents V r) (haU : AffineInMix U) (haV : AffineInMix V) :
    ∃ A > 0, ∃ B : ℝ, ∀ x, V x = A * U x + B :=
  proposition_5_4_unique hU hV haU haV

/-- **Footnote 65, the direction that suffices** (Gilboa, p. 115). Together with V1 and V2, the
implication from the ranking of the mixtures to the ranking of `P` and `Q` gives V3. -/
theorem footnote_65_backward_suffices {Z : Type*} [ConvexSpace ℝ Z] {r : Z → Z → Prop}
    (hr : Rational r) (hc : ArchimedeanMix r) (hb : BackwardIndependence r) : VNMAxioms r :=
  vnmAxioms_iff_mixtureAxioms.mpr ⟨hr, (proposition_5_11 hr).mpr
    ⟨(backward_iff_strictIndependence hr).mp hb, hc⟩⟩

/-- The ranking that only asks whether the outcome `true` is certain. -/
def CertaintyPref (P Q : SimpleLottery Bool) : Prop :=
  Q.weights true = 1 → P.weights true = 1

/-- **Footnote 65, the direction that does not suffice** (Gilboa, p. 115). The ranking that only
asks whether an outcome is certain satisfies V1, V2 and the forward half of V3, but not V3. -/
theorem footnote_65_forward_printed_false :
    Rational CertaintyPref ∧ ArchimedeanMix CertaintyPref ∧
      ForwardIndependence CertaintyPref ∧ ¬ Independence CertaintyPref := by
  refine ⟨⟨fun P Q => ?_, fun P Q R h1 h2 h => h1 (h2 h)⟩, ?_, ?_, ?_⟩
  · by_cases h : P.weights true = 1
    · exact Or.inl fun _ => h
    · exact Or.inr fun h' => absurd h' h
  · intro P Q R h1 h2
    simp only [Strict, CertaintyPref] at h1 h2
    tauto
  · intro P Q R a h0 h1 h hm
    rw [lottery_mix_weight] at hm ⊢
    have hQ := Q.weights_apply_le_one true
    have hR := R.weights_apply_le_one true
    have hQ1 : Q.weights true = 1 := by nlinarith
    have hR1 : R.weights true = 1 := by nlinarith
    rw [h hQ1, hR1]
    ring
  · intro h
    have h1 := (h (PureLottery false) (PureLottery true) (PureLottery false)
      ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)).mpr
    have h2 : CertaintyPref (PureLottery false) (PureLottery true) := by
      apply h1
      intro hm
      rw [lottery_mix_weight] at hm
      norm_num [PureLottery] at hm
    simpa [PureLottery] using h2 (by simp [PureLottery])

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Preferences along segments

Gilboa, Section 9.3, p. 119, facts (15) and (16), on any mixture space. Both use only the weak
order V1 and independence V3; continuity is not needed. The module also has the forms of
independence used by the three proofs of Theorem 3.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {Z : Type*} [ConvexSpace ℝ Z] {r : Z → Z → Prop}

/-- Independence contains strict independence. -/
theorem segment_strictIndependence (hr : Rational r) (hi : Independence r) :
    StrictIndependence r :=
  (backward_iff_strictIndependence hr).mp fun P Q R a h0 h1 => (hi P Q R a h0 h1).mpr

/-- Independence with the common part in the first position. -/
theorem segment_independence_left (hi : Independence r) (P Q R : Z) (a : Weight)
    (h0 : 0 < a.val) (h1 : a.val < 1) : r P Q ↔ r (Mix a R P) (Mix a R Q) := by
  rw [mix_swap a R P, mix_swap a R Q]
  exact hi P Q R (Complement a) (sub_pos.mpr h1) (sub_lt_self _ h0)

/-- Weak improvements in both parts improve a mixture, by two uses of independence
(Gilboa, p. 123). -/
theorem segment_mix_both (hr : Rational r) (hi : Independence r) {P Q R S : Z}
    (hPQ : r P Q) (hRS : r R S) (a : Weight) (h0 : 0 < a.val) (h1 : a.val < 1) :
    r (Mix a P R) (Mix a Q S) :=
  hr.2 _ _ _ ((hi P Q R a h0 h1).mp hPQ) ((segment_independence_left hi R S Q a h0 h1).mp hRS)

/-- An interior mixture of a better lottery with a worse one is strictly better than the
worse one. -/
theorem segment_above_base (hr : Rational r) (hi : Independence r) {P Q : Z}
    (h : Strict r P Q) (a : Weight) (h0 : 0 < a.val) : Strict r (Mix a P Q) Q := by
  by_cases h1 : a.val = 1
  · rwa [show a = 1 from Subtype.ext h1, mix_one]
  have h2 := segment_strictIndependence hr hi P Q h a h0 (lt_of_le_of_ne a.property.2 h1) Q
  rwa [mix_self] at h2

/-- The strict half of fact (15): more weight on the better lottery is strictly better. -/
theorem segment_strict_mono (hr : Rational r) (hi : Independence r) {P Q : Z}
    (h : Strict r P Q) {s t : Weight} (hst : s.val < t.val) :
    Strict r (Mix t P Q) (Mix s P Q) := by
  have ht : 0 < t.val := s.property.1.trans_lt hst
  have hD := segment_above_base hr hi h t ht
  by_cases hs : s.val = 0
  · rwa [show s = 0 from Subtype.ext hs, mix_zero]
  have hs0 := lt_of_le_of_ne s.property.1 (Ne.symm hs)
  let a : Weight := ⟨s.val / t.val, div_nonneg s.property.1 ht.le, (div_le_one ht).mpr hst.le⟩
  have ha0 : 0 < a.val := div_pos hs0 ht
  have ha1 : a.val < 1 := (div_lt_one ht).mpr hst
  rw [← mix_toward_baseline a t s (div_mul_cancel₀ _ ht.ne') P Q]
  have h2 := segment_strictIndependence hr hi _ _ hD (Complement a) (sub_pos.mpr ha1)
    (sub_lt_self _ ha0) (Mix t P Q)
  rwa [mix_self, mix_complement] at h2

/-- **Fact (15)** (Gilboa, p. 119). If `P` is strictly better than `Q`, mixtures of the two are
ranked by the weight on `P`. V1 and V3 are enough. -/
theorem fact_15 (hr : Rational r) (hi : Independence r) {P Q : Z} (h : Strict r P Q)
    (a b : Weight) : r (Mix a P Q) (Mix b P Q) ↔ a.val ≥ b.val := by
  constructor
  · intro hm
    by_contra hn
    exact (segment_strict_mono hr hi h (not_le.mp hn)).2 hm
  · intro hab
    rcases lt_or_eq_of_le hab with hlt | he
    · exact (segment_strict_mono hr hi h hlt).1
    · rw [show a = b from Subtype.ext he.symm]
      exact complete_refl hr.1 _

/-- **Fact (16)** (Gilboa, p. 119). Every mixture of two indifferent lotteries is indifferent to
both. V1 and V3 are enough. -/
theorem fact_16 (hr : Rational r) (hi : Independence r) {P Q : Z} (h : Indifferent r P Q)
    (a : Weight) : Indifferent r (Mix a P Q) P := by
  by_cases h0 : a.val = 0
  · rw [show a = 0 from Subtype.ext h0, mix_zero]
    exact proposition_1_9e h
  by_cases h1 : a.val = 1
  · rw [show a = 1 from Subtype.ext h1, mix_one]
    exact proposition_1_9d hr.1 P
  have h0' := lt_of_le_of_ne a.property.1 (Ne.symm h0)
  have h1' := lt_of_le_of_ne a.property.2 h1
  have h2 := (segment_independence_left hi P Q P a h0' h1').mp h.1
  have h3 := (segment_independence_left hi Q P P a h0' h1').mp h.2
  rw [mix_self] at h2 h3
  exact ⟨h3, h2⟩

/-- Indifferent parts can be exchanged in a mixture, at every weight. -/
theorem segment_substitution (hr : Rational r) (hi : Independence r) {P Q R S : Z}
    (hPQ : Indifferent r P Q) (hRS : Indifferent r R S) (a : Weight) :
    Indifferent r (Mix a P R) (Mix a Q S) := by
  by_cases h0 : a.val = 0
  · rwa [show a = 0 from Subtype.ext h0, mix_zero, mix_zero]
  by_cases h1 : a.val = 1
  · rwa [show a = 1 from Subtype.ext h1, mix_one, mix_one]
  have h0' := lt_of_le_of_ne a.property.1 (Ne.symm h0)
  have h1' := lt_of_le_of_ne a.property.2 h1
  exact ⟨segment_mix_both hr hi hPQ.1 hRS.1 a h0' h1',
    segment_mix_both hr hi hPQ.2 hRS.2 a h0' h1'⟩

/-- Under V1-V3, a strictly better lottery stays strictly better when enough of its weight is
kept and the rest goes to any third lottery (Gilboa, p. 116). -/
theorem claim_9_2_high_enough_weight (h : VNMAxioms r) {P Q : Z} (hPQ : Strict r P Q) (R : Z) :
    ∃ c < (1 : ℝ), 0 < c ∧ ∀ a : Weight, c < a.val →
      Strict r (Mix a P R) Q ∧ Strict r P (Mix a Q R) := by
  obtain ⟨c, hc, hh⟩ := (vnmAxioms_iff_mixtureAxioms.mp h).2.2 P Q hPQ R
  exact ⟨c, hc.2, hc.1, hh⟩

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The St. Petersburg game and the thought experiments on continuity

Gilboa, Section 9.1, p. 112, with footnote 63, and Section 9.2, pp. 116-117. The expected prize
of the St. Petersburg game is infinite, its expected logarithm is finite, and every utility that
is unbounded above has a game of the same kind. A preference that never accepts a risk of death
satisfies V1 and V3 and violates V2. No finite set of observations can show a violation of V2.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity
open scoped ENNReal

/-- The probability that the first Head comes at trial `n + 1` (Gilboa, p. 112). -/
noncomputable def petersburgProb (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

/-- The prize when the first Head comes at trial `n + 1` (Gilboa, p. 112). -/
noncomputable def petersburgPrize (n : ℕ) : ℝ := 2 ^ (n + 1)

/-- The probabilities of the St. Petersburg game sum to one. -/
theorem petersburg_total : HasSum petersburgProb 1 := by
  have h := hasSum_geometric_two.mul_right (1 / 2 : ℝ)
  convert h using 1
  · funext n
    rw [petersburgProb, pow_succ]
  · norm_num

/-- **St. Petersburg paradox** (Gilboa, p. 112). The expected prize is infinite. -/
theorem claim_9_1_expected_prize_infinite :
    ∑' n, ENNReal.ofReal (petersburgProb n * petersburgPrize n) = ⊤ := by
  have h (n : ℕ) : petersburgProb n * petersburgPrize n = 1 := by
    rw [petersburgProb, petersburgPrize, ← mul_pow]
    norm_num
  simp only [h, ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- **Bernoulli's resolution** (Gilboa, p. 112). The expected logarithm of the prize is finite;
it equals `2 log 2`. -/
theorem claim_9_1_expected_log_finite :
    HasSum (fun n => petersburgProb n * Real.log (petersburgPrize n)) (2 * Real.log 2) := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2)
    (by norm_num)).mul_right (1 / 2 * Real.log 2)
  have h2 := hasSum_geometric_two.mul_right (1 / 2 * Real.log 2)
  have h3 := h1.add h2
  convert h3 using 1
  · funext n
    rw [petersburgProb, petersburgPrize, Real.log_pow]
    push_cast
    ring
  · norm_num
    ring

/-- With logarithmic utility the St. Petersburg game is worth as much as four dollars. -/
theorem claim_9_1_log_certainty_equivalent :
    ∑' n, petersburgProb n * Real.log (petersburgPrize n) = Real.log 4 := by
  rw [claim_9_1_expected_log_finite.tsum_eq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- **Footnote 63** (Gilboa, p. 112). For every utility that is unbounded above, prizes can be
attached to the St. Petersburg probabilities so that all utilities are positive and the expected
utility is infinite. -/
theorem footnote_63 {X : Type*} (u : X → ℝ) (hu : ¬ BddAbove (Set.range u)) :
    ∃ x : ℕ → X, (∀ n, 0 < u (x n)) ∧
      ∑' n, ENNReal.ofReal (petersburgProb n * u (x n)) = ⊤ := by
  have h (n : ℕ) : ∃ z, petersburgPrize n < u z := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := not_bddAbove_iff.mp hu (petersburgPrize n)
    exact ⟨z, hz⟩
  choose x hx using h
  refine ⟨x, fun n => lt_trans (by unfold petersburgPrize; positivity) (hx n), ?_⟩
  rw [eq_top_iff, ← claim_9_1_expected_prize_infinite]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left (hx n).le (by unfold petersburgProb; positivity)

/-- The converse of footnote 63: with a bounded utility the expected utility of the
St. Petersburg game is finite for every choice of the prizes. -/
theorem footnote_63_bounded {X : Type*} (u : X → ℝ) (M : ℝ) (hu : ∀ z, |u z| ≤ M) (x : ℕ → X) :
    Summable fun n => petersburgProb n * u (x n) := by
  refine Summable.of_norm_bounded (petersburg_total.summable.mul_right M) fun n => ?_
  have h : 0 ≤ petersburgProb n := by unfold petersburgProb; positivity
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hu _) h

/-- A preference over lotteries on `$1` (outcome `0`), `$0` (outcome `1`) and death (outcome `2`)
that first minimises the probability of death (Gilboa, p. 116). -/
def NeverRiskDeath (P Q : SimpleLottery (Fin 3)) : Prop :=
  P.weights 2 < Q.weights 2 ∨ P.weights 2 = Q.weights 2 ∧ Q.weights 0 ≤ P.weights 0

/-- **The thought experiment on continuity** (Gilboa, p. 116). The preference that never risks
death satisfies V1 and V3, ranks `$1` over `$0` over death, prefers `$0` for sure to every gamble
with a positive probability of death, and violates V2. -/
theorem claim_9_2_death_example :
    Rational NeverRiskDeath ∧ Independence NeverRiskDeath ∧
      Strict NeverRiskDeath (PureLottery 0) (PureLottery 1) ∧
      Strict NeverRiskDeath (PureLottery 1) (PureLottery 2) ∧
      (∀ a : Weight, a.val < 1 →
        Strict NeverRiskDeath (PureLottery 1) (Mix a (PureLottery 0) (PureLottery 2))) ∧
      ¬ ArchimedeanMix NeverRiskDeath := by
  have h01 : Strict NeverRiskDeath (PureLottery 0) (PureLottery 1) := by
    simp [Strict, NeverRiskDeath, PureLottery]
  have h12 : Strict NeverRiskDeath (PureLottery 1) (PureLottery 2) := by
    simp [Strict, NeverRiskDeath, PureLottery]
  have hd : ∀ a : Weight, a.val < 1 →
      Strict NeverRiskDeath (PureLottery 1) (Mix a (PureLottery 0) (PureLottery 2)) := by
    intro a ha
    have h1 : (PureLottery (1 : Fin 3)).weights 2 = 0 := by simp [PureLottery]
    have h2 : (Mix a (PureLottery (0 : Fin 3)) (PureLottery 2)).weights 2 = 1 - a.val := by
      rw [lottery_mix_weight]
      simp [PureLottery]
    rw [Strict, NeverRiskDeath, NeverRiskDeath, h1, h2]
    refine ⟨Or.inl (by linarith), ?_⟩
    rintro (h | ⟨h, _⟩) <;> linarith
  refine ⟨⟨fun P Q => ?_, fun P Q R h1 h2 => ?_⟩, ?_, h01, h12, hd, ?_⟩
  · unfold NeverRiskDeath
    rcases lt_trichotomy (P.weights 2) (Q.weights 2) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (Q.weights 0) (P.weights 0) with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  · unfold NeverRiskDeath at *
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, h2'.trans h1'⟩
  · intro P Q R a h0 _
    simp only [NeverRiskDeath, lottery_mix_weight, add_lt_add_iff_right, add_left_inj,
      add_le_add_iff_right, mul_lt_mul_iff_right₀ h0, mul_le_mul_iff_right₀ h0,
      mul_right_inj' h0.ne']
  · intro h
    obtain ⟨a, _, ha, _, h1, _⟩ := h _ _ _ h01 h12
    exact h1.2 (hd a ha.2).1

/-- **Footnote 66** (Gilboa, p. 116). However small the finitely many risks of death that were
refused, the refusals are consistent with V1-V3: some expected-utility preference ranks `$1` over
`$0` over death and refuses all of them. -/
theorem footnote_66_refusals (s : Finset ℝ) (hs : ∀ a ∈ s, a < 1) :
    ∃ r : SimpleLottery (Fin 3) → SimpleLottery (Fin 3) → Prop, VNMAxioms r ∧
      Strict r (PureLottery 0) (PureLottery 1) ∧ Strict r (PureLottery 1) (PureLottery 2) ∧
      ∀ a : Weight, a.val ∈ s →
        Strict r (PureLottery 1) (Mix a (PureLottery 0) (PureLottery 2)) := by
  obtain ⟨M, hM0, hM⟩ : ∃ M > (0 : ℝ), ∀ a ∈ s, a - (1 - a) * M < 0 := by
    refine ⟨1 + ∑ a ∈ s, |a| / (1 - a), ?_, fun a ha => ?_⟩
    · have : 0 ≤ ∑ a ∈ s, |a| / (1 - a) :=
        Finset.sum_nonneg fun a ha => div_nonneg (abs_nonneg a) (by linarith [hs a ha])
      linarith
    · have h1 : 0 < 1 - a := by linarith [hs a ha]
      have h2 : |a| / (1 - a) ≤ ∑ a ∈ s, |a| / (1 - a) :=
        Finset.single_le_sum (f := fun a => |a| / (1 - a))
          (fun a ha => div_nonneg (abs_nonneg a) (by linarith [hs a ha])) ha
      have h3 := mul_le_mul_of_nonneg_left h2 h1.le
      rw [mul_div_cancel₀ _ h1.ne'] at h3
      nlinarith [le_abs_self a]
  refine ⟨_, theorem_3_necessity ![1, 0, -M], ?_, ?_, fun a ha => ?_⟩
  · simp [Strict, expectedUtility_pure]
  · simp [Strict, expectedUtility_pure, hM0, hM0.le]
  · have h := hM a.val ha
    simp only [Strict, expectedUtility_affine _ a, expectedUtility_pure]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · linarith
    · intro h'
      linarith

/-- **Footnote 66, the other half of V2** (Gilboa, p. 116). Finitely many gambles with a positive
probability of the best outcome that were all preferred to the middle one are also consistent
with V1-V3. -/
theorem footnote_66_acceptances (s : Finset ℝ) (hs : ∀ b ∈ s, 0 < b) :
    ∃ r : SimpleLottery (Fin 3) → SimpleLottery (Fin 3) → Prop, VNMAxioms r ∧
      Strict r (PureLottery 0) (PureLottery 1) ∧ Strict r (PureLottery 1) (PureLottery 2) ∧
      ∀ b : Weight, b.val ∈ s →
        Strict r (Mix b (PureLottery 0) (PureLottery 2)) (PureLottery 1) := by
  obtain ⟨M, hM0, hM⟩ : ∃ M > (0 : ℝ), ∀ b ∈ s, 0 < b * M - (1 - b) := by
    refine ⟨1 + ∑ b ∈ s, 1 / b, ?_, fun b hb => ?_⟩
    · have : 0 ≤ ∑ b ∈ s, 1 / b :=
        Finset.sum_nonneg fun b hb => (one_div_pos.mpr (hs b hb)).le
      linarith
    · have h1 := hs b hb
      have h2 : 1 / b ≤ ∑ b ∈ s, 1 / b :=
        Finset.single_le_sum (f := fun b => 1 / b)
          (fun b hb => (one_div_pos.mpr (hs b hb)).le) hb
      have h3 := mul_le_mul_of_nonneg_left h2 h1.le
      rw [mul_one_div_cancel h1.ne'] at h3
      nlinarith
  refine ⟨_, theorem_3_necessity ![M, 0, -1], ?_, ?_, fun b hb => ?_⟩
  · simp [Strict, expectedUtility_pure, hM0, hM0.le]
  · simp [Strict, expectedUtility_pure]
  · have h := hM b.val hb
    simp only [Strict, expectedUtility_affine _ b, expectedUtility_pure]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · linarith
    · intro h'
      linarith

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Elicitation of the utility function

Gilboa, Section 9.4, pp. 124-126. A utility for a relation that satisfies V1-V3 can be normalised
at two outcomes. Comparisons of one sure outcome with lotteries on at most two outcomes then
determine it completely, and with it the ranking of all lotteries.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {X : Type*} {r : SimpleLottery X → SimpleLottery X → Prop}

/-- Expected utility of a lottery with two outcomes. -/
theorem elicitation_two_outcomes (u : X → ℝ) (a : Weight) (x y : X) :
    ExpectedUtility u (Mix a (PureLottery x) (PureLottery y)) =
      a.val * u x + (1 - a.val) * u y := by
  rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]

/-- **Normalisation** (Gilboa, pp. 124-125). Under V1-V3, if `g` is strictly better than `b`, there
is exactly one representing utility with value zero at `b` and one at `g`. -/
theorem claim_9_4_normalised (h : VNMAxioms r) {g b : X}
    (hgb : Strict r (PureLottery g) (PureLottery b)) :
    ∃! u : X → ℝ, Represents (ExpectedUtility u) r ∧ u b = 0 ∧ u g = 1 := by
  obtain ⟨u, hu⟩ := proposition_5_3.mp (vnmAxioms_iff_mixtureAxioms.mp h)
  have h1 : u b < u g := by
    have h2 := hgb.2
    rw [hu, expectedUtility_pure, expectedUtility_pure] at h2
    exact not_le.mp h2
  have h2 : 0 < u g - u b := sub_pos.mpr h1
  refine ⟨fun x => (u g - u b)⁻¹ * u x + -((u g - u b)⁻¹ * u b),
    ⟨(theorem_3_unique hu _).mpr ⟨_, inv_pos.mpr h2, _, fun _ => rfl⟩, add_neg_cancel _, ?_⟩, ?_⟩
  · change (u g - u b)⁻¹ * u g + -((u g - u b)⁻¹ * u b) = 1
    rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ h2.ne']
  · rintro v ⟨hv, hb, hg⟩
    obtain ⟨A, _, B, hAB⟩ := (theorem_3_unique hu v).mp hv
    have h3 : A * u b + B = 0 := (hAB b).symm.trans hb
    have h4 : A * u g + B = 1 := (hAB g).symm.trans hg
    have h5 : A = (u g - u b)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
    funext x
    rw [hAB x, ← h5]
    linarith

/-- **Reading off a utility value** (Gilboa, pp. 124-125). With `u b = 0` and `u g = 1`, an outcome
that is indifferent to a gamble with probability `p` of `g` and `1 - p` of `b` has utility `p`. -/
theorem claim_9_4_elicit_between {u : X → ℝ} (hu : Represents (ExpectedUtility u) r) {g b x : X}
    (hb : u b = 0) (hg : u g = 1) (p : Weight)
    (hx : Indifferent r (PureLottery x) (Mix p (PureLottery g) (PureLottery b))) :
    u x = p.val := by
  have h1 := le_antisymm ((hu _ _).mp hx.2) ((hu _ _).mp hx.1)
  rw [elicitation_two_outcomes, expectedUtility_pure, hb, hg] at h1
  linarith

/-- **The dollar example** (Gilboa, p. 125). If `$500` for sure is indifferent to `$1000` with
probability `.6` and `$0` otherwise, and `u($0) = 0`, `u($1000) = 1`, then `u($500) = .6`. -/
theorem claim_9_4_dollar_example {r : SimpleLottery ℝ → SimpleLottery ℝ → Prop} {u : ℝ → ℝ}
    (hu : Represents (ExpectedUtility u) r) (h0 : u 0 = 0) (h1 : u 1000 = 1)
    (hx : Indifferent r (PureLottery 500)
      (Mix ⟨0.6, by norm_num, by norm_num⟩ (PureLottery 1000) (PureLottery 0))) :
    u 500 = 0.6 :=
  claim_9_4_elicit_between hu h0 h1 _ hx

/-- **Outcomes better than the upper anchor** (Gilboa, p. 125, "continuing in this way"). If `g` is
indifferent to `x` with probability `p` and `b` otherwise, the utility of `x` is `1 / p`. -/
theorem claim_9_4_elicit_above {u : X → ℝ} (hu : Represents (ExpectedUtility u) r) {g b x : X}
    (hb : u b = 0) (hg : u g = 1) (p : Weight)
    (hx : Indifferent r (PureLottery g) (Mix p (PureLottery x) (PureLottery b))) :
    u x = 1 / p.val := by
  have h1 := le_antisymm ((hu _ _).mp hx.2) ((hu _ _).mp hx.1)
  rw [elicitation_two_outcomes, expectedUtility_pure, hb, hg, mul_zero, add_zero] at h1
  exact eq_one_div_of_mul_eq_one_right h1.symm

/-- **Outcomes worse than the lower anchor** (Gilboa, p. 125, "continuing in this way"). If `b` is
indifferent to `g` with probability `p` and `x` otherwise, the utility of `x` is `-p / (1 - p)`. -/
theorem claim_9_4_elicit_below {u : X → ℝ} (hu : Represents (ExpectedUtility u) r) {g b x : X}
    (hb : u b = 0) (hg : u g = 1) (p : Weight)
    (hx : Indifferent r (PureLottery b) (Mix p (PureLottery g) (PureLottery x))) :
    u x = -p.val / (1 - p.val) := by
  have h1 := le_antisymm ((hu _ _).mp hx.2) ((hu _ _).mp hx.1)
  rw [elicitation_two_outcomes, expectedUtility_pure, hb, hg] at h1
  have h2 : 1 - p.val ≠ 0 := by
    intro h2
    rw [h2] at h1
    linarith
  rw [eq_div_iff h2]
  linarith

/-- Two relations agree on every comparison between a sure outcome and a lottery with at most two
outcomes. -/
def AgreeOnBinary (r s : SimpleLottery X → SimpleLottery X → Prop) : Prop :=
  ∀ (a : Weight) (x y z : X),
    (r (Mix a (PureLottery x) (PureLottery y)) (PureLottery z) ↔
      s (Mix a (PureLottery x) (PureLottery y)) (PureLottery z)) ∧
    (r (PureLottery z) (Mix a (PureLottery x) (PureLottery y)) ↔
      s (PureLottery z) (Mix a (PureLottery x) (PureLottery y)))

/-- Three outcomes are placed in the same proportion by two utilities that agree on binary
comparisons. -/
theorem elicitation_segment {s : SimpleLottery X → SimpleLottery X → Prop} {u v : X → ℝ}
    (hu : Represents (ExpectedUtility u) r) (hv : Represents (ExpectedUtility v) s)
    (h : AgreeOnBinary r s) {l m g : X} (hl : u l ≤ u m) (hg : u m ≤ u g) (hlt : u l < u g) :
    (v m - v l) * (u g - u l) = (u m - u l) * (v g - v l) := by
  have hd := sub_pos.mpr hlt
  let a : Weight := ⟨(u m - u l) / (u g - u l),
    div_nonneg (sub_nonneg.mpr hl) hd.le, (div_le_one hd).mpr (by linarith)⟩
  have hw : a.val * (u g - u l) = u m - u l := div_mul_cancel₀ _ hd.ne'
  have he : a.val * u g + (1 - a.val) * u l = u m := by linarith
  have h1 : r (Mix a (PureLottery g) (PureLottery l)) (PureLottery m) := by
    rw [hu, elicitation_two_outcomes, expectedUtility_pure, he]
  have h2 : r (PureLottery m) (Mix a (PureLottery g) (PureLottery l)) := by
    rw [hu, elicitation_two_outcomes, expectedUtility_pure, he]
  have h3 := (hv _ _).mp ((h a g l m).1.mp h1)
  have h4 := (hv _ _).mp ((h a g l m).2.mp h2)
  rw [elicitation_two_outcomes, expectedUtility_pure] at h3 h4
  have h5 : v m - v l = a.val * (v g - v l) := by linarith
  rw [h5, ← hw]
  ring

/-- **Simple questions are enough** (Gilboa, p. 125). Two relations that satisfy V1-V3 and agree on
all comparisons of one sure outcome with a lottery on at most two outcomes agree on all
lotteries. -/
theorem claim_9_4_binary_comparisons_determine {s : SimpleLottery X → SimpleLottery X → Prop}
    (hr : VNMAxioms r) (hs : VNMAxioms s) (h : AgreeOnBinary r s) (P Q : SimpleLottery X) :
    r P Q ↔ s P Q := by
  obtain ⟨u, hu⟩ := proposition_5_3.mp (vnmAxioms_iff_mixtureAxioms.mp hr)
  obtain ⟨v, hv⟩ := proposition_5_3.mp (vnmAxioms_iff_mixtureAxioms.mp hs)
  have hpure (x y : X) : u y ≤ u x ↔ v y ≤ v x := by
    have h1 := (h 1 x x y).1
    rw [mix_one, hu, hv] at h1
    simpa only [expectedUtility_pure] using h1
  suffices hAB : ∃ A > 0, ∃ B : ℝ, ∀ x, v x = A * u x + B by
    exact ((theorem_3_unique hu v).mpr hAB P Q).trans (hv P Q).symm
  by_cases hex : ∃ l g, u l < u g
  · obtain ⟨l, g, hlg⟩ := hex
    have hd := sub_pos.mpr hlg
    have hvlt : v l < v g := lt_of_not_ge fun e => hlg.not_ge ((hpure l g).mpr e)
    have hA : (v g - v l) / (u g - u l) * (u g - u l) = v g - v l := div_mul_cancel₀ _ hd.ne'
    refine ⟨(v g - v l) / (u g - u l), div_pos (sub_pos.mpr hvlt) hd,
      v l - (v g - v l) / (u g - u l) * u l, fun x => ?_⟩
    have cross : (v x - v l) * (u g - u l) = (u x - u l) * (v g - v l) := by
      by_cases hb : u x < u l
      · have he := elicitation_segment hu hv h hb.le hlg.le (hb.trans hlg)
        linarith only [he]
      · by_cases ht : u g < u x
        · have he := elicitation_segment hu hv h hlg.le ht.le (hlg.trans ht)
          linarith only [he]
        · exact elicitation_segment hu hv h (le_of_not_gt hb) (le_of_not_gt ht) hlg
    rw [← hA] at cross
    apply (mul_left_inj' hd.ne').mp
    linarith only [cross]
  · obtain ⟨z, _⟩ := P.support_weights_nonempty
    have hall (x y : X) : u x ≤ u y := le_of_not_gt fun h => hex ⟨_, _, h⟩
    refine ⟨1, one_pos, v z - u z, fun x => ?_⟩
    have h1 := le_antisymm (hall x z) (hall z x)
    have h2 := le_antisymm ((hpure z x).mp (hall x z)) ((hpure x z).mp (hall z x))
    linarith

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The ranking of two lotteries depends only on their difference

Gilboa, pp. 122-123. By independence, `P` and `Q` are ranked in the same way as `R` and `S`
whenever `P - Q` and `R - S` are positive multiples of the same vector. The geometric proof
reads this as "indifference curves are parallel", the separation proof as "R is at least as good
as S if and only if `R - S` lies in the set `A`".
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {X : Type*} {r : SimpleLottery X → SimpleLottery X → Prop}

/-- Proportional differences give the same ranking. -/
theorem differences_rank (hi : Independence r) {P Q R S : SimpleLottery X} {l m : ℝ}
    (hl : 0 < l) (hm : 0 < m)
    (h : ∀ x, l * (P.weights x - Q.weights x) = m * (R.weights x - S.weights x)) :
    r P Q ↔ r R S := by
  have hlm : 0 < l + m := add_pos hl hm
  let t : Weight := ⟨l / (l + m), (div_pos hl hlm).le, (div_le_one hlm).mpr (by linarith)⟩
  have h0 : 0 < t.val := div_pos hl hlm
  have h1 : t.val < 1 := (div_lt_one hlm).mpr (by linarith)
  have he : Mix t P S = Mix t Q R := by
    apply StdSimplex.ext
    ext x
    rw [lottery_mix_weight, lottery_mix_weight]
    change l / (l + m) * _ + (1 - l / (l + m)) * _ = l / (l + m) * _ + (1 - l / (l + m)) * _
    have h2 := h x
    field_simp
    linarith
  rw [hi P Q S t h0 h1, he]
  exact (segment_independence_left hi R S Q t h0 h1).symm

/-- **Parallel translation** (Gilboa, p. 122). If `P` and `Q` are indifferent and
`S = R + (Q - P)` is a lottery, then `R` and `S` are indifferent. This holds on every set of
outcomes. -/
theorem claim_9_3_2_parallel (hi : Independence r) {P Q R S : SimpleLottery X}
    (hPQ : Indifferent r P Q)
    (hS : ∀ x, S.weights x = R.weights x + (Q.weights x - P.weights x)) : Indifferent r R S :=
  ⟨(differences_rank hi one_pos one_pos fun x => by rw [hS x]; ring).mp hPQ.1,
    (differences_rank hi one_pos one_pos fun x => by rw [hS x]; ring).mp hPQ.2⟩

/-- The two midpoints in the book's argument are the same lottery (Gilboa, p. 122). -/
theorem claim_9_3_2_midpoints_identical {P Q R S : SimpleLottery X}
    (hS : ∀ x, S.weights x = R.weights x + (Q.weights x - P.weights x)) (a : Weight)
    (ha : a.val = 1 / 2) : Mix a R Q = Mix a S P := by
  apply StdSimplex.ext
  ext x
  rw [lottery_mix_weight, lottery_mix_weight, hS x, ha]
  ring

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lotteries on a subset of the outcomes, and patching of utilities

Gilboa, pp. 120-122. A preference on all lotteries is restricted to the lotteries whose support
lies in a given set of outcomes. The axioms V1-V3 pass to the restriction, representations are
unique on it, and representations on all finite sets of outcomes can be patched together. The
algebraic and the geometric proof of Theorem 3 both end with this step.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {X Y : Type*}

/-- The preference between lotteries on `Y` obtained by carrying them to `X`. -/
def PullPref (f : Y → X) (r : SimpleLottery X → SimpleLottery X → Prop)
    (P Q : SimpleLottery Y) : Prop :=
  r (P.map f) (Q.map f)

/-- Relabelling outcomes commutes with mixing. -/
theorem restrict_map_mix (f : Y → X) (a : Weight) (P Q : SimpleLottery Y) :
    (Mix a P Q).map f = Mix a (P.map f) (Q.map f) :=
  (StdSimplex.isAffineMap_map ℝ f).map_convexCombPair ..

/-- Relabelling a sure outcome. -/
theorem restrict_map_pure (f : Y → X) (y : Y) :
    (PureLottery y).map f = PureLottery (f y) :=
  StdSimplex.map_single y f

/-- Expected utility after relabelling is the expectation of the composed utility. -/
theorem restrict_expectedUtility_map (f : Y → X) (u : X → ℝ) (P : SimpleLottery Y) :
    ExpectedUtility u (P.map f) = ExpectedUtility (u ∘ f) P := by
  unfold ExpectedUtility
  rw [StdSimplex.weights_map, Finsupp.sum_mapDomain_index]
  · rfl
  · intro x
    exact zero_mul _
  · intro x a b
    exact add_mul a b _

/-- V1-V3 pass to lotteries on a smaller or relabelled set of outcomes. -/
theorem restrict_vnmAxioms (f : Y → X) {r : SimpleLottery X → SimpleLottery X → Prop}
    (h : VNMAxioms r) : VNMAxioms (PullPref f r) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨fun P Q => h1 _ _, fun P Q R => h2 _ _ _⟩, ?_, ?_⟩
  · intro P Q R hPQ hQR
    obtain ⟨a, b, ha, hb, h5, h6⟩ := h3 _ _ _ hPQ hQR
    refine ⟨a, b, ha, hb, ?_, ?_⟩
    · simpa only [Strict, PullPref, restrict_map_mix] using h5
    · simpa only [Strict, PullPref, restrict_map_mix] using h6
  · intro P Q R a h0 h5
    simpa only [PullPref, restrict_map_mix] using h4 (P.map f) (Q.map f) (R.map f) a h0 h5

/-- The utility `u` represents the preference on the lotteries with support in `S`. -/
def RepOn (S : Set X) (u : X → ℝ) (r : SimpleLottery X → SimpleLottery X → Prop) : Prop :=
  ∀ P Q : SimpleLottery X, ↑P.weights.support ⊆ S → ↑Q.weights.support ⊆ S →
    (r P Q ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)

/-- The support of a lottery carried from a subset lies in the subset. -/
theorem restrict_support_map (S : Set X) (P : SimpleLottery S) :
    ↑(P.map Subtype.val).weights.support ⊆ S := by
  classical
  intro x hx
  rw [StdSimplex.weights_map] at hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  exact y.2

/-- A lottery with support in a set comes from a lottery on that set. -/
theorem restrict_exists_map (S : Set X) (P : SimpleLottery X) (h : ↑P.weights.support ⊆ S) :
    ∃ P' : SimpleLottery S, P'.map Subtype.val = P := by
  apply (StdSimplex.mem_range_map_iff (R := ℝ) (Subtype.val : S → X) P).mpr
  intro x hx
  by_contra hn
  exact hx ⟨⟨x, h (Finsupp.mem_support_iff.mpr hn)⟩, rfl⟩

/-- Representation on a set of outcomes is representation of the restricted preference. -/
theorem repOn_iff (S : Set X) (u : X → ℝ) (r : SimpleLottery X → SimpleLottery X → Prop) :
    RepOn S u r ↔ Represents (ExpectedUtility (u ∘ Subtype.val)) (PullPref (Subtype.val : S → X) r)
    := by
  constructor
  · intro h P Q
    rw [← restrict_expectedUtility_map, ← restrict_expectedUtility_map]
    exact h _ _ (restrict_support_map S P) (restrict_support_map S Q)
  · intro h P Q hP hQ
    obtain ⟨P, rfl⟩ := restrict_exists_map S P hP
    obtain ⟨Q, rfl⟩ := restrict_exists_map S Q hQ
    rw [restrict_expectedUtility_map, restrict_expectedUtility_map]
    exact h P Q

/-- A representation on a set is one on every subset. -/
theorem repOn_mono {S T : Set X} (hST : S ⊆ T) {u : X → ℝ}
    {r : SimpleLottery X → SimpleLottery X → Prop} (h : RepOn T u r) : RepOn S u r :=
  fun P Q hP hQ => h P Q (hP.trans hST) (hQ.trans hST)

/-- Two representations on the same set of outcomes agree on it up to a positive affine
transformation (Gilboa, pp. 120-121). -/
theorem repOn_unique {S : Set X} {u v : X → ℝ} {r : SimpleLottery X → SimpleLottery X → Prop}
    (hu : RepOn S u r) (hv : RepOn S v r) :
    ∃ A > 0, ∃ B : ℝ, ∀ x ∈ S, v x = A * u x + B := by
  obtain ⟨A, hA, B, h⟩ := proposition_5_3_unique ((repOn_iff S u r).mp hu)
    ((repOn_iff S v r).mp hv)
  exact ⟨A, hA, B, fun x hx => h ⟨x, hx⟩⟩

/-- A positive affine transformation of a representation on a set is a representation there. -/
theorem repOn_affine {S : Set X} {u : X → ℝ} {r : SimpleLottery X → SimpleLottery X → Prop}
    (hu : RepOn S u r) (A B : ℝ) (hA : 0 < A) : RepOn S (fun x => A * u x + B) r := by
  rw [repOn_iff] at hu ⊢
  exact (theorem_3_unique hu _).mpr ⟨A, hA, B, fun _ => rfl⟩

/-- A representation on a set can be normalised at two outcomes that are strictly ranked. -/
theorem repOn_normalised {S : Set X} {u : X → ℝ} {r : SimpleLottery X → SimpleLottery X → Prop}
    (hu : RepOn S u r) {g b : X} (hg : g ∈ S) (hb : b ∈ S)
    (hgb : Strict r (PureLottery g) (PureLottery b)) :
    ∃ v, RepOn S v r ∧ v g = 1 ∧ v b = 0 := by
  have hs (x : X) (hx : x ∈ S) : ↑(PureLottery x).weights.support ⊆ S := by
    intro y hy
    have : y = x := by simpa [PureLottery, Finsupp.single_apply, eq_comm] using hy
    exact this ▸ hx
  have h1 : u b < u g := by
    have h := hgb.2
    rw [hu _ _ (hs b hb) (hs g hg), expectedUtility_pure, expectedUtility_pure] at h
    exact not_le.mp h
  have h2 : 0 < u g - u b := sub_pos.mpr h1
  refine ⟨_, repOn_affine hu (u g - u b)⁻¹ (-((u g - u b)⁻¹ * u b)) (inv_pos.mpr h2), ?_, ?_⟩
  · rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ h2.ne']
  · exact add_neg_cancel _

/-- Two representations on a set that agree at two strictly ranked outcomes agree on the whole
set. -/
theorem repOn_agree {S : Set X} {u v : X → ℝ} {r : SimpleLottery X → SimpleLottery X → Prop}
    (hu : RepOn S u r) (hv : RepOn S v r) {g b : X} (hg : g ∈ S) (hb : b ∈ S)
    (h1 : u g = 1) (h2 : u b = 0) (h3 : v g = 1) (h4 : v b = 0) : ∀ x ∈ S, v x = u x := by
  obtain ⟨A, _, B, h⟩ := repOn_unique hu hv
  have h5 := h g hg
  have h6 := h b hb
  rw [h1, h3] at h5
  rw [h2, h4] at h6
  have hB : B = 0 := by linarith
  have hA : A = 1 := by linarith
  intro x hx
  rw [h x hx, hA, hB]
  ring

/-- **Patching** (Gilboa, pp. 120-122). If the preference has an expected-utility representation
on the lotteries over every finite set of outcomes, then it has one on all lotteries. -/
theorem claim_9_3_patching {r : SimpleLottery X → SimpleLottery X → Prop}
    (h : ∀ F : Finset X, ∃ u, RepOn (F : Set X) u r) :
    ∃ u : X → ℝ, Represents (ExpectedUtility u) r := by
  classical
  by_cases hex : ∃ g b, Strict r (PureLottery g) (PureLottery b)
  · obtain ⟨g, b, hgb⟩ := hex
    have h' (F : Finset X) : ∃ u, RepOn (↑(insert g (insert b F)) : Set X) u r ∧
        u g = 1 ∧ u b = 0 := by
      obtain ⟨u, hu⟩ := h (insert g (insert b F))
      exact repOn_normalised hu (by simp) (by simp) hgb
    choose U hU hg hb using h'
    refine ⟨fun x => U {x} x, fun P Q => ?_⟩
    let F := P.weights.support ∪ Q.weights.support
    have he (x : X) (hx : x ∈ F) : U F x = U {x} x := by
      refine repOn_agree (S := ↑(insert g (insert b ({x} : Finset X)))) (g := g) (b := b)
        (hU {x}) (repOn_mono ?_ (hU F)) (by simp) (by simp) (hg _) (hb _) (hg _) (hb _) x
        (by simp)
      intro y hy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · simp
      · simp
      · simp [hx]
    have hEU (R : SimpleLottery X) (hR : R.weights.support ⊆ F) :
        ExpectedUtility (fun x => U {x} x) R = ExpectedUtility (U F) R :=
      Finset.sum_congr rfl fun x hx => congrArg (R.weights x * ·) (he x (hR hx)).symm
    have hP : P.weights.support ⊆ F := Finset.subset_union_left
    have hQ : Q.weights.support ⊆ F := Finset.subset_union_right
    rw [hEU P hP, hEU Q hQ]
    refine hU F P Q ?_ ?_
    · intro y hy
      simp [hP hy]
    · intro y hy
      simp [hQ hy]
  · refine ⟨fun _ => 0, fun P Q => ?_⟩
    obtain ⟨u, hu⟩ := h (P.weights.support ∪ Q.weights.support)
    have hP : (↑P.weights.support : Set X) ⊆ ↑(P.weights.support ∪ Q.weights.support) := by simp
    have hQ : (↑Q.weights.support : Set X) ⊆ ↑(P.weights.support ∪ Q.weights.support) := by simp
    have hs (x : X) (hx : x ∈ P.weights.support ∪ Q.weights.support) :
        ↑(PureLottery x).weights.support ⊆
          (↑(P.weights.support ∪ Q.weights.support) : Set X) := by
      intro y hy
      have : y = x := by simpa [PureLottery, Finsupp.single_apply, eq_comm] using hy
      exact this ▸ hx
    have hle (x y : X) (hx : x ∈ P.weights.support ∪ Q.weights.support)
        (hy : y ∈ P.weights.support ∪ Q.weights.support) : u x ≤ u y := by
      by_contra hn
      apply hex
      refine ⟨x, y, ?_, ?_⟩
      · rw [hu _ _ (hs x hx) (hs y hy), expectedUtility_pure, expectedUtility_pure]
        exact (not_le.mp hn).le
      · rw [hu _ _ (hs y hy) (hs x hx), expectedUtility_pure, expectedUtility_pure]
        exact hn
    obtain ⟨z, hz⟩ := P.support_weights_nonempty
    have hz' : z ∈ P.weights.support ∪ Q.weights.support := Finset.mem_union_left _ hz
    have hc (R : SimpleLottery X) (hR : R.weights.support ⊆ P.weights.support ∪ Q.weights.support) :
        ExpectedUtility u R = u z := by
      calc ExpectedUtility u R = ∑ x ∈ R.weights.support, R.weights x * u z :=
            Finset.sum_congr rfl fun x hx => congrArg (R.weights x * ·)
              (le_antisymm (hle x z (hR hx) hz') (hle z x hz' (hR hx)))
        _ = (R.weights.sum fun _ a => a) * u z := by rw [Finsupp.sum, Finset.sum_mul]
        _ = u z := by rw [R.total, one_mul]
    rw [hu P Q hP hQ, hc P Finset.subset_union_left, hc Q Finset.subset_union_right]
    simp [ExpectedUtility]

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The algebraic proof of Theorem 3

Gilboa, Section 9.3.1, pp. 119-121. With a best and a worst outcome, every outcome is
indifferent to a unique mixture of the two (`claim_9_3_1_calibration`), by connectedness of the
unit interval. Replacing the outcomes of a lottery one by one gives the utility. Without a best
and a worst outcome the construction is done on preference intervals, whose utilities agree up
to a positive affine transformation, and the results are patched together.

The book says that the two sets of weights used for the calibration are non-empty. This fails
when the outcome is indifferent to one of the two anchors
(`claim_9_3_1_sets_nonempty_printed_false`); the calibration is then immediate.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {Z X : Type*} [ConvexSpace ℝ Z] {r : Z → Z → Prop}

/-- The set of weights whose mixture of the anchors is strictly better than `x`
(Gilboa, p. 120). -/
def BetterWeights (r : Z → Z → Prop) (g b x : Z) : Set Weight :=
  {a | Strict r (Mix a g b) x}

/-- The set of weights whose mixture of the anchors is strictly worse than `x`
(Gilboa, p. 120). -/
def WorseWeights (r : Z → Z → Prop) (g b x : Z) : Set Weight :=
  {a | Strict r x (Mix a g b)}

/-- The set of better weights is open in the unit interval, by the continuity axiom
(Gilboa, p. 120). -/
theorem claim_9_3_1_better_open (h : VNMAxioms r) {g b : Z} (hgb : Strict r g b) (x : Z) :
    IsOpen (BetterWeights r g b x) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have ha' : Strict r (Mix a g b) x := ha
  have mono {s t : Weight} (hs : Strict r (Mix s g b) x) (hst : s ≤ t) :
      Strict r (Mix t g b) x :=
    weak_strict_trans h.1.2 ((fact_15 h.1 h.2.2 hgb t s).mpr hst) hs
  by_cases h0 : a = 0
  · refine Filter.mem_of_superset Filter.univ_mem fun t _ => mono ha' ?_
    rw [h0]
    exact t.property.1
  have hp : 0 < a.val := lt_of_le_of_ne a.property.1 fun e => h0 (Subtype.ext e.symm)
  obtain ⟨c, hc1, hc0, hc⟩ := claim_9_2_high_enough_weight h ha' b
  let d : Weight := ⟨(c + 1) / 2, by constructor <;> linarith⟩
  let e : Weight := ⟨d.val * a.val, mul_nonneg d.property.1 hp.le,
    (mul_le_of_le_one_left hp.le d.property.2).trans a.property.2⟩
  have he : Strict r (Mix e g b) x := by
    rw [← mix_toward_baseline d a e rfl g b]
    exact (hc d (by change c < (c + 1) / 2; linarith)).1
  have hea : e < a := by
    change (c + 1) / 2 * a.val < a.val
    nlinarith
  exact Filter.mem_of_superset (Ioi_mem_nhds hea) fun t ht => mono he (le_of_lt ht)

/-- The set of worse weights is open in the unit interval, by the continuity axiom
(Gilboa, p. 120). -/
theorem claim_9_3_1_worse_open (h : VNMAxioms r) {g b : Z} (hgb : Strict r g b) (x : Z) :
    IsOpen (WorseWeights r g b x) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have ha' : Strict r x (Mix a g b) := ha
  have mono {s t : Weight} (hs : Strict r x (Mix s g b)) (hst : t ≤ s) :
      Strict r x (Mix t g b) :=
    strict_weak_trans h.1.2 hs ((fact_15 h.1 h.2.2 hgb s t).mpr hst)
  by_cases h1 : a = 1
  · refine Filter.mem_of_superset Filter.univ_mem fun t _ => mono ha' ?_
    rw [h1]
    exact t.property.2
  have hp : a.val < 1 := lt_of_le_of_ne a.property.2 fun e => h1 (Subtype.ext e)
  obtain ⟨c, hc1, hc0, hc⟩ := claim_9_2_high_enough_weight h ha' g
  let d : Weight := ⟨(c + 1) / 2, by constructor <;> linarith⟩
  have he : Strict r x (Mix (WeightMean d a 1) g b) := by
    have h2 := (hc d (by change c < (c + 1) / 2; linarith)).2
    rwa [show Mix d (Mix a g b) g = Mix d (Mix a g b) (Mix 1 g b) by rw [mix_one],
      mix_mix] at h2
  have hea : a < WeightMean d a 1 := by
    change a.val < (c + 1) / 2 * a.val + (1 - (c + 1) / 2) * 1
    nlinarith
  exact Filter.mem_of_superset (Iio_mem_nhds hea) fun t ht => mono he (le_of_lt ht)

/-- The two sets of weights are disjoint (Gilboa, p. 120). -/
theorem claim_9_3_1_disjoint (r : Z → Z → Prop) (g b x : Z) :
    Disjoint (BetterWeights r g b x) (WorseWeights r g b x) :=
  Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1

/-- The two sets of weights are non-empty when `x` lies strictly between the two anchors. -/
theorem claim_9_3_1_sets_nonempty {g b x : Z} (h1 : Strict r g x) (h2 : Strict r x b) :
    (BetterWeights r g b x).Nonempty ∧ (WorseWeights r g b x).Nonempty :=
  ⟨⟨1, by change Strict r (Mix 1 g b) x; rwa [mix_one]⟩,
    ⟨0, by change Strict r x (Mix 0 g b); rwa [mix_zero]⟩⟩

/-- **The non-emptiness claim is false at the anchors** (Gilboa, p. 120). No mixture is strictly
better than the best outcome or strictly worse than the worst one. -/
theorem claim_9_3_1_sets_nonempty_printed_false (hr : Rational r) (hi : Independence r)
    {g b : Z} (hgb : Strict r g b) :
    BetterWeights r g b g = ∅ ∧ WorseWeights r g b b = ∅ := by
  constructor
  · refine Set.eq_empty_iff_forall_notMem.mpr fun a ha => ha.2 ?_
    exact (alt_segment_bounds hr (segment_strictIndependence hr hi) hgb.1 a).1
  · refine Set.eq_empty_iff_forall_notMem.mpr fun a ha => ha.2 ?_
    exact (alt_segment_bounds hr (segment_strictIndependence hr hi) hgb.1 a).2

/-- **Calibration** (Gilboa, pp. 119-120). If `g` is strictly better than `b` and `x` lies weakly
between them, then `x` is indifferent to exactly one mixture of `g` and `b`. -/
theorem claim_9_3_1_calibration (h : VNMAxioms r) {g b x : Z} (hgb : Strict r g b)
    (hgx : r g x) (hxb : r x b) : ∃! a : Weight, Indifferent r x (Mix a g b) := by
  have hex : ∃ a : Weight, Indifferent r x (Mix a g b) := by
    by_cases h1 : r x g
    · exact ⟨1, by rw [mix_one]; exact ⟨h1, hgx⟩⟩
    by_cases h2 : r b x
    · exact ⟨0, by rw [mix_zero]; exact ⟨hxb, h2⟩⟩
    by_contra hn
    obtain ⟨n1, n2⟩ := claim_9_3_1_sets_nonempty (r := r) ⟨hgx, h1⟩ ⟨hxb, h2⟩
    have hcov : (Set.univ : Set Weight) ⊆ BetterWeights r g b x ∪ WorseWeights r g b x := by
      intro a _
      by_cases h3 : r x (Mix a g b)
      · refine Or.inr ⟨h3, fun h4 => hn ⟨a, h3, h4⟩⟩
      · exact Or.inl ((proposition_1_9a h.1.1 _ _).mpr h3)
    obtain ⟨a, _, ha⟩ := isPreconnected_univ _ _ (claim_9_3_1_better_open h hgb x)
      (claim_9_3_1_worse_open h hgb x) hcov (by simpa using n1) (by simpa using n2)
    exact Set.disjoint_left.mp (claim_9_3_1_disjoint r g b x) ha.1 ha.2
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, fun c hc => ?_⟩
  have h1 := proposition_1_9f h.1.2 (proposition_1_9e ha) hc
  exact Subtype.ext (le_antisymm ((fact_15 h.1 h.2.2 hgb a c).mp h1.1)
    ((fact_15 h.1 h.2.2 hgb c a).mp h1.2))

variable {p : SimpleLottery X → SimpleLottery X → Prop}

/-- Averaging a family of lotteries commutes with mixing the averaging weights. -/
theorem algebraic_iConvexComb_mix {Y : Type*} (a : Weight) (P Q : SimpleLottery Y)
    (k : Y → SimpleLottery X) :
    (Mix a P Q).iConvexComb k = Mix a (P.iConvexComb k) (Q.iConvexComb k) := by
  change ((Mix a P Q).map k).sConvexComb = _
  rw [restrict_map_mix]
  exact sConvexComb_convexCombPair ..

/-- A property of lotteries that holds for sure outcomes and passes to mixtures holds for all
lotteries. This is the induction on the support in the book's proof (Gilboa, p. 120). -/
theorem algebraic_lottery_induction {S : SimpleLottery X → Prop} (h1 : ∀ x, S (PureLottery x))
    (h2 : ∀ (a : Weight) P Q, S P → S Q → S (Mix a P Q)) (P : SimpleLottery X) : S P := by
  have hs : IsConvexSet ℝ {Q | S Q} := by
    apply IsConvexSet.of_convexCombPair_mem
    intro a b ha hb hab x hx y hy
    have he : b = 1 - a := by linarith
    subst b
    exact h2 ⟨a, ha, by linarith⟩ x y hx hy
  have hP : P.iConvexComb (fun x => PureLottery x) ∈ {Q | S Q} :=
    hs.iConvexComb_mem fun x _ => h1 x
  change P ∈ {Q | S Q}
  simpa only [PureLottery, StdSimplex.iConvexComb_single] using hP

/-- If every outcome in a compound lottery is replaced by an indifferent lottery, the compound
lottery stays in its indifference class. -/
theorem claim_9_3_1_substitution {Y : Type*} (hr : Rational p) (hi : Independence p)
    {k l : Y → SimpleLottery X} (hk : ∀ y, Indifferent p (k y) (l y)) (P : SimpleLottery Y) :
    Indifferent p (P.iConvexComb k) (P.iConvexComb l) := by
  refine algebraic_lottery_induction
    (S := fun P => Indifferent p (P.iConvexComb k) (P.iConvexComb l)) (fun y => ?_)
    (fun a P Q h1 h2 => ?_) P
  · simpa [PureLottery] using hk y
  · rw [algebraic_iConvexComb_mix, algebraic_iConvexComb_mix]
    exact segment_substitution hr hi h1 h2 a

/-- **Splitting off one outcome** (Gilboa, p. 120). A lottery that gives `x` a probability below
one is the mixture of `x` and a lottery on the other outcomes of the support. -/
theorem claim_9_3_1_split [DecidableEq X] (P : SimpleLottery X) (x : X) (hx : P.weights x < 1) :
    ∃ Q : SimpleLottery X, Q.weights.support = P.weights.support.erase x ∧
      (∀ y, y ≠ x → Q.weights y = P.weights y / (1 - P.weights x)) ∧
      P = Mix ⟨P.weights x, P.nonneg x, P.weights_apply_le_one x⟩ (PureLottery x) Q := by
  have hd : 0 < 1 - P.weights x := sub_pos.mpr hx
  have htot : (P.weights.erase x).sum (fun _ a => a) = 1 - P.weights x := by
    have h1 := Finsupp.add_sum_erase' P.weights x (fun _ a => a) (fun _ => rfl)
    rw [P.total] at h1
    linarith
  let Q : SimpleLottery X :=
    { weights := (1 - P.weights x)⁻¹ • P.weights.erase x
      nonneg := by
        intro y
        rw [Finsupp.smul_apply, Finsupp.erase_apply]
        split_ifs
        · simp
        · exact mul_nonneg (inv_nonneg.mpr hd.le) (P.nonneg y)
      total := by
        rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, htot,
          inv_mul_cancel₀ hd.ne'] }
  have hQ (y : X) (hy : y ≠ x) : Q.weights y = P.weights y / (1 - P.weights x) := by
    change (1 - P.weights x)⁻¹ * P.weights.erase x y = _
    rw [Finsupp.erase_ne hy, div_eq_inv_mul]
  have hQx : Q.weights x = 0 := by
    change (1 - P.weights x)⁻¹ * P.weights.erase x x = _
    rw [Finsupp.erase_same, mul_zero]
  refine ⟨Q, ?_, hQ, ?_⟩
  · ext y
    rw [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.mem_support_iff]
    by_cases hy : y = x
    · simp [hy, hQx]
    · rw [hQ y hy]
      simp [hy, hd.ne']
  · apply StdSimplex.ext
    ext y
    rw [lottery_mix_weight]
    by_cases hy : y = x
    · rw [hy, hQx]
      simp [PureLottery]
    · rw [hQ y hy, mul_div_cancel₀ _ hd.ne']
      simp [PureLottery, Ne.symm hy]

/-- The lottery in which the outcomes in `s` have been replaced by their mixtures of the anchors
(Gilboa, p. 120). -/
noncomputable def Replaced (g b : X) (w : X → Weight) (P : SimpleLottery X) (s : Set X) :
    SimpleLottery X := by
  classical exact P.iConvexComb fun x =>
    if x ∈ s then Mix (w x) (PureLottery g) (PureLottery b) else PureLottery x

/-- **The sequence of replacements** (Gilboa, p. 120). Whatever set of outcomes has been
replaced so far, the lottery is indifferent to the original one, and its support consists of the
anchors and of outcomes not yet replaced. With no outcome replaced it is the original lottery. -/
theorem claim_9_3_1_replacement (hr : Rational p) (hi : Independence p) {g b : X} {w : X → Weight}
    (hw : ∀ x, Indifferent p (PureLottery x) (Mix (w x) (PureLottery g) (PureLottery b)))
    (P : SimpleLottery X) :
    Replaced g b w P ∅ = P ∧ (∀ s, Indifferent p (Replaced g b w P s) P) ∧
      ∀ s, ∀ y ∈ (Replaced g b w P s).weights.support,
        y = g ∨ y = b ∨ y ∈ P.weights.support ∧ y ∉ s := by
  classical
  have h0 : Replaced g b w P ∅ = P := by
    simp [Replaced, PureLottery]
  refine ⟨h0, fun s => ?_, fun s y hy => ?_⟩
  · conv_rhs => rw [← h0]
    refine claim_9_3_1_substitution hr hi (fun x => ?_) P
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Set.notMem_empty x))]
    split_ifs with h1
    · exact proposition_1_9e (hw x)
    · exact proposition_1_9d hr.1 _
  · by_contra hn
    simp only [not_or, not_and, not_not] at hn
    apply Finsupp.mem_support_iff.mp hy
    unfold Replaced
    rw [StdSimplex.weights_iConvexComb, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finsupp.smul_apply]
    split_ifs with h1
    · rw [lottery_mix_weight]
      simp [PureLottery, Ne.symm hn.1, Ne.symm hn.2.1]
    · have : x ≠ y := by
        rintro rfl
        exact h1 (hn.2.2 hx)
      simp [PureLottery, this]

/-- **Elimination of all the outcomes** (Gilboa, p. 120). A lottery is indifferent to the mixture
of the anchors whose weight on the better one is the average of the calibrating weights. -/
theorem claim_9_3_1_elimination (hr : Rational p) (hi : Independence p) {g b : X} {w : X → Weight}
    (hw : ∀ x, Indifferent p (PureLottery x) (Mix (w x) (PureLottery g) (PureLottery b)))
    (P : SimpleLottery X) :
    ∃ c : Weight, c.val = ∑ᶠ x, P.weights x * (w x).val ∧
      Indifferent p P (Mix c (PureLottery g) (PureLottery b)) := by
  rw [← expectedUtility_eq_finsum (fun x => (w x).val) P]
  refine algebraic_lottery_induction (S := fun P => ∃ c : Weight,
    c.val = ExpectedUtility (fun x => (w x).val) P ∧
      Indifferent p P (Mix c (PureLottery g) (PureLottery b))) (fun x => ?_) ?_ P
  · exact ⟨w x, (expectedUtility_pure (fun x => (w x).val) x).symm, hw x⟩
  · rintro a P Q ⟨c, hc, hP⟩ ⟨d, hd, hQ⟩
    refine ⟨WeightMean a c d, ?_, ?_⟩
    · rw [expectedUtility_affine, ← hc, ← hd]
      rfl
    · rw [← mix_mix]
      exact segment_substitution hr hi hP hQ a

/-- **Indifferent extremes** (Gilboa, p. 119). If the best and the worst outcome are indifferent,
all lotteries are indifferent. -/
theorem claim_9_3_1_indifferent_extremes (hr : Rational p) (hi : Independence p) {g b : X}
    (hg : ∀ x, p (PureLottery g) (PureLottery x)) (hb : ∀ x, p (PureLottery x) (PureLottery b))
    (hgb : p (PureLottery b) (PureLottery g)) (P Q : SimpleLottery X) : Indifferent p P Q := by
  have h (P : SimpleLottery X) : Indifferent p P (PureLottery b) := by
    have h1 := claim_9_3_1_substitution hr hi (k := fun x => PureLottery x)
      (l := fun _ => PureLottery b)
      (fun x => ⟨hb x, hr.2 _ _ _ hgb (hg x)⟩) P
    simpa [PureLottery] using h1
  exact proposition_1_9f hr.2 (h P) (proposition_1_9e (h Q))

/-- **Theorem 3 with a best and a worst outcome** (Gilboa, pp. 119-120). The calibrating weights
are an expected-utility representation. -/
theorem claim_9_3_1_best_worst (h : VNMAxioms p) {g b : X}
    (hg : ∀ x, p (PureLottery g) (PureLottery x)) (hb : ∀ x, p (PureLottery x) (PureLottery b)) :
    ∃ u : X → ℝ, Represents (ExpectedUtility u) p := by
  by_cases hgb : p (PureLottery b) (PureLottery g)
  · refine ⟨fun _ => 0, fun P Q => iff_of_true
      (claim_9_3_1_indifferent_extremes h.1 h.2.2 hg hb hgb P Q).1 ?_⟩
    simp [ExpectedUtility]
  · have hs := (proposition_1_9a h.1.1 _ _).mpr hgb
    choose w hw _ using fun x => claim_9_3_1_calibration h hs (hg x) (hb x)
    refine ⟨fun x => (w x).val, fun P Q => ?_⟩
    obtain ⟨c, hc, hP⟩ := claim_9_3_1_elimination h.1 h.2.2 hw P
    obtain ⟨d, hd, hQ⟩ := claim_9_3_1_elimination h.1 h.2.2 hw Q
    rw [← expectedUtility_eq_finsum] at hc hd
    rw [← hc, ← hd, ← ge_iff_le, ← fact_15 h.1 h.2.2 hs c d]
    exact ⟨fun h1 => h.1.2 _ _ _ (h.1.2 _ _ _ hP.2 h1) hQ.1,
      fun h1 => h.1.2 _ _ _ (h.1.2 _ _ _ hP.1 h1) hQ.2⟩

/-- The outcomes between two outcomes in the preference order. -/
def PrefInterval (p : SimpleLottery X → SimpleLottery X → Prop) (g b : X) : Set X :=
  {x | p (PureLottery g) (PureLottery x) ∧ p (PureLottery x) (PureLottery b)}

/-- **Representation on a preference interval** (Gilboa, p. 120). For `g` at least as good as
`b`, some utility represents the preference on the lotteries whose outcomes lie between them. -/
theorem claim_9_3_1_interval (h : VNMAxioms p) {g b : X}
    (hgb : p (PureLottery g) (PureLottery b)) : ∃ u : X → ℝ, RepOn (PrefInterval p g b) u p := by
  classical
  have hg : g ∈ PrefInterval p g b := ⟨complete_refl h.1.1 _, hgb⟩
  have hb : b ∈ PrefInterval p g b := ⟨hgb, complete_refl h.1.1 _⟩
  obtain ⟨u, hu⟩ := claim_9_3_1_best_worst (restrict_vnmAxioms
    (Subtype.val : PrefInterval p g b → X) h) (g := ⟨g, hg⟩) (b := ⟨b, hb⟩)
    (fun x => by simpa only [PullPref, restrict_map_pure] using x.2.1)
    (fun x => by simpa only [PullPref, restrict_map_pure] using x.2.2)
  refine ⟨fun x => if hx : x ∈ PrefInterval p g b then u ⟨x, hx⟩ else 0, (repOn_iff _ _ _).mpr ?_⟩
  have he : (fun x => if hx : x ∈ PrefInterval p g b then u ⟨x, hx⟩ else 0) ∘
      (Subtype.val : PrefInterval p g b → X) = u := by
    funext x
    simp [x.2]
  exact he.symm ▸ hu

/-- **Agreement on nested intervals** (Gilboa, pp. 120-121). A utility for a larger preference
interval agrees on a smaller one, up to a positive affine transformation, with every utility for
the smaller one. -/
theorem claim_9_3_1_nested_agree (h : VNMAxioms p) {g b g' b' : X} {u v : X → ℝ}
    (hg : p (PureLottery g') (PureLottery g)) (hb : p (PureLottery b) (PureLottery b'))
    (hu : RepOn (PrefInterval p g b) u p) (hv : RepOn (PrefInterval p g' b') v p) :
    PrefInterval p g b ⊆ PrefInterval p g' b' ∧
      ∃ A > 0, ∃ B : ℝ, ∀ x ∈ PrefInterval p g b, v x = A * u x + B := by
  have hs : PrefInterval p g b ⊆ PrefInterval p g' b' :=
    fun x hx => ⟨h.1.2 _ _ _ hg hx.1, h.1.2 _ _ _ hx.2 hb⟩
  exact ⟨hs, repOn_unique hu (repOn_mono hs hv)⟩

/-- Every finite set of outcomes lies in a preference interval. -/
theorem algebraic_finite_interval (hr : Rational p) (F : Finset X) (hF : F.Nonempty) :
    ∃ g b, p (PureLottery g) (PureLottery b) ∧ ↑F ⊆ PrefInterval p g b := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, a, complete_refl hr.1 _, ?_⟩
    simp [PrefInterval, complete_refl hr.1]
  | cons a s ha hs ih =>
    obtain ⟨g, b, hgb, h1⟩ := ih
    have key (g' b' : X) (h2 : p (PureLottery g') (PureLottery g))
        (h3 : p (PureLottery b) (PureLottery b')) (h4 : a ∈ PrefInterval p g' b') :
        ∃ g b, p (PureLottery g) (PureLottery b) ∧
          ↑(Finset.cons a s ha) ⊆ PrefInterval p g b := by
      refine ⟨g', b', hr.2 _ _ _ h2 (hr.2 _ _ _ hgb h3), ?_⟩
      intro x hx
      rcases Finset.mem_cons.mp (Finset.mem_coe.mp hx) with rfl | hx
      · exact h4
      · have h5 := h1 hx
        exact ⟨hr.2 _ _ _ h2 h5.1, hr.2 _ _ _ h5.2 h3⟩
    rcases hr.1 (PureLottery g) (PureLottery a) with h2 | h2
    · rcases hr.1 (PureLottery a) (PureLottery b) with h3 | h3
      · exact key g b (complete_refl hr.1 _) (complete_refl hr.1 _) ⟨h2, h3⟩
      · exact key g a (complete_refl hr.1 _) h3 ⟨h2, complete_refl hr.1 _⟩
    · exact key a b h2 (complete_refl hr.1 _) ⟨complete_refl hr.1 _, hr.2 _ _ _ h2 hgb⟩

/-- **Theorem 3, sufficiency by the algebraic approach** (Gilboa, pp. 119-121): calibration on
preference intervals, then patching. The proof does not use the mixture-space theorem of the
Kreps project. -/
theorem theorem_3_algebraic (h : VNMAxioms p) :
    ∃ u : X → ℝ, Represents (ExpectedUtility u) p := by
  refine claim_9_3_patching fun F => ?_
  rcases F.eq_empty_or_nonempty with rfl | hF
  · refine ⟨fun _ => 0, fun P Q hP _ => ?_⟩
    obtain ⟨x, hx⟩ := P.support_weights_nonempty
    simpa using hP hx
  · obtain ⟨g, b, hgb, hF'⟩ := algebraic_finite_interval h.1 F hF
    obtain ⟨u, hu⟩ := claim_9_3_1_interval h hgb
    exact ⟨u, repOn_mono hF' hu⟩

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The geometric proof of Theorem 3 in the Marschak-Machina triangle

Gilboa, Section 9.3.2, pp. 121-122, with footnote 69. For three outcomes `x₁ ≻ x₂ ≻ x₃` (here
`0`, `1`, `2`) a lottery is a point `(p₁, p₃)` of a triangle. The indifference curve of `x₂` is
the graph of a continuous function and a straight segment; every indifference curve is a segment
with the same slope; so one linear function ranks all lotteries. Footnote 69 is shown by a
preference whose indifference curves are segments of lines that meet at `(-1, -1)`.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {r : SimpleLottery (Fin 3) → SimpleLottery (Fin 3) → Prop}

/-- The Marschak-Machina triangle (Gilboa, p. 121). -/
def Triangle : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-- The point `(p₁, p₃)` of a lottery on three outcomes (Gilboa, p. 121). -/
def triPoint (P : SimpleLottery (Fin 3)) : ℝ × ℝ := (P.weights 0, P.weights 2)

/-- The three probabilities sum to one. -/
theorem geometric_total (P : SimpleLottery (Fin 3)) :
    P.weights 0 + P.weights 1 + P.weights 2 = 1 := by
  rw [← P.total_of_fintype, Fin.sum_univ_three]

/-- **Lotteries are the points of the triangle** (Gilboa, p. 121): the correspondence is one to
one and onto. -/
theorem claim_9_3_2_triangle : Set.BijOn triPoint Set.univ Triangle := by
  refine ⟨fun P _ => ?_, fun P _ Q _ h => ?_, fun q hq => ?_⟩
  · have h1 := geometric_total P
    have h2 : 0 ≤ P.weights 1 := P.nonneg 1
    exact ⟨P.nonneg 0, P.nonneg 2, by change P.weights 0 + P.weights 2 ≤ 1; linarith⟩
  · have h1 : P.weights 0 = Q.weights 0 := congrArg Prod.fst h
    have h2 : P.weights 2 = Q.weights 2 := congrArg Prod.snd h
    have h3 := geometric_total P
    have h4 := geometric_total Q
    apply StdSimplex.ext
    ext x
    fin_cases x
    · exact h1
    · change P.weights 1 = Q.weights 1
      linarith
    · exact h2
  · obtain ⟨h1, h2, h3⟩ := hq
    let P : SimpleLottery (Fin 3) :=
      { weights := Finsupp.equivFunOnFinite.symm ![q.1, 1 - q.1 - q.2, q.2]
        nonneg := by
          intro x
          fin_cases x
          · exact h1
          · change (0 : ℝ) ≤ 1 - q.1 - q.2
            linarith
          · exact h2
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
          change q.1 + (1 - q.1 - q.2) + q.2 = 1
          ring }
    exact ⟨P, Set.mem_univ _, rfl⟩

/-- The three sure outcomes are the corners `(1, 0)`, `(0, 0)` and `(0, 1)` (Gilboa, p. 121). -/
theorem claim_9_3_2_corners : triPoint (PureLottery 0) = (1, 0) ∧
    triPoint (PureLottery 1) = (0, 0) ∧ triPoint (PureLottery 2) = (0, 1) := by
  simp [triPoint, PureLottery]

/-- The point of a mixture is the same mixture of the points. -/
theorem geometric_point_mix (a : Weight) (P Q : SimpleLottery (Fin 3)) :
    triPoint (Mix a P Q) = (a.val * P.weights 0 + (1 - a.val) * Q.weights 0,
      a.val * P.weights 2 + (1 - a.val) * Q.weights 2) := by
  simp only [triPoint, lottery_mix_weight]

/-- The lottery at the point `(0, c)` of the vertical side. -/
noncomputable def SidePoint (c : Weight) : SimpleLottery (Fin 3) :=
  Mix c (PureLottery 2) (PureLottery 1)

/-- **One equivalent point on every segment** (Gilboa, p. 121). For every `c` in `[0, 1]` the
segment from `(1, 0)` to `(0, c)` has exactly one point indifferent to `(0, 0)`. -/
theorem claim_9_3_2_unique_point (h : VNMAxioms r) (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) (c : Weight) :
    ∃! a : Weight, Indifferent r (PureLottery 1) (Mix a (PureLottery 0) (SidePoint c)) := by
  have h1 : r (PureLottery 1) (SidePoint c) := by
    unfold SidePoint
    rw [mix_swap]
    exact (alt_segment_bounds h.1 (segment_strictIndependence h.1 h.2.2) h23.1 _).1
  exact claim_9_3_1_calibration h (strict_weak_trans h.1.2 h12 h1) h12.1 h1

/-- The calibrating weight of the middle outcome lies strictly between zero and one. -/
theorem geometric_weight_interior (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) {t : Weight}
    (ht : Indifferent r (PureLottery 1) (Mix t (PureLottery 0) (PureLottery 2))) :
    0 < t.val ∧ t.val < 1 := by
  constructor
  · refine lt_of_le_of_ne t.property.1 fun e => ?_
    rw [show t = 0 from Subtype.ext e.symm, mix_zero] at ht
    exact h23.2 ht.2
  · refine lt_of_le_of_ne t.property.2 fun e => ?_
    rw [show t = 1 from Subtype.ext e, mix_one] at ht
    exact h12.2 ht.1

/-- **The indifference curve of the middle outcome** (Gilboa, p. 121). The equivalent point on the
segment from `(1, 0)` to `(0, c)` depends continuously on `c`, and all these points lie on one
line through `(0, 0)`: with `t` the calibrating weight of `x₂`, they satisfy
`(1 - t) p₁ = t p₃`. -/
theorem claim_9_3_2_curve (h : VNMAxioms r) (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) {t : Weight}
    (ht : Indifferent r (PureLottery 1) (Mix t (PureLottery 0) (PureLottery 2))) :
    ∃ f : Weight → Weight, Continuous f ∧
      (∀ c a, Indifferent r (PureLottery 1) (Mix a (PureLottery 0) (SidePoint c)) ↔ a = f c) ∧
      Continuous (fun c => triPoint (Mix (f c) (PureLottery 0) (SidePoint c))) ∧
      ∀ c, (1 - t.val) * (triPoint (Mix (f c) (PureLottery 0) (SidePoint c))).1 =
        t.val * (triPoint (Mix (f c) (PureLottery 0) (SidePoint c))).2 := by
  obtain ⟨h0, h1⟩ := geometric_weight_interior h12 h23 ht
  have hd (c : Weight) : 0 < 1 - t.val + c.val * t.val := by
    have := mul_nonneg c.property.1 h0.le
    linarith
  let f : Weight → Weight := fun c => ⟨c.val * t.val / (1 - t.val + c.val * t.val),
    div_nonneg (mul_nonneg c.property.1 h0.le) (hd c).le,
    (div_le_one (hd c)).mpr (by linarith)⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.mul continuous_const).div
      (continuous_const.add (continuous_subtype_val.mul continuous_const)) fun c => (hd c).ne'
  have hp (c : Weight) : triPoint (Mix (f c) (PureLottery 0) (SidePoint c)) =
      ((f c).val, (1 - (f c).val) * c.val) := by
    rw [geometric_point_mix]
    simp [SidePoint, lottery_mix_weight, PureLottery]
  have hfc (c : Weight) : (f c).val = c.val * t.val / (1 - t.val + c.val * t.val) := rfl
  have hind (c : Weight) :
      Indifferent r (PureLottery 1) (Mix (f c) (PureLottery 0) (SidePoint c)) := by
    let s : Weight := ⟨c.val / (1 - t.val + c.val * t.val), div_nonneg c.property.1 (hd c).le,
      (div_le_one (hd c)).mpr (by nlinarith [c.property.2])⟩
    have hs : Mix (f c) (PureLottery 0) (SidePoint c) =
        Mix s (Mix t (PureLottery 0) (PureLottery 2)) (PureLottery 1) := by
      apply claim_9_3_2_triangle.injOn (Set.mem_univ _) (Set.mem_univ _)
      rw [hp, geometric_point_mix, hfc]
      have := (hd c).ne'
      simp only [lottery_mix_weight, PureLottery, StdSimplex.weights_single]
      simp only [Prod.mk.injEq]
      constructor
      · simp [s]
        ring
      · simp [s]
        field_simp
        ring
    rw [hs]
    have h2 := fact_16 h.1 h.2.2 (proposition_1_9e ht) s
    exact proposition_1_9f h.1.2 ht (proposition_1_9e h2)
  refine ⟨f, hf, fun c a => ⟨fun ha => ?_, fun ha => ha ▸ hind c⟩, ?_, fun c => ?_⟩
  · exact (claim_9_3_2_unique_point h h12 h23 c).unique ha (hind c)
  · simp only [hp]
    exact (continuous_subtype_val.comp hf).prodMk
      ((continuous_const.sub (continuous_subtype_val.comp hf)).mul continuous_subtype_val)
  · have h2 : (f c).val * (1 - t.val + c.val * t.val) = c.val * t.val :=
      div_mul_cancel₀ _ (hd c).ne'
    rw [hp]
    linear_combination h2

/-- **Sliding along the indifference direction** (Gilboa, p. 122). Every lottery is indifferent to
the lottery on the side from `(1, 0)` to `(0, 1)` that is reached by moving parallel to the
indifference curve of the middle outcome. -/
theorem claim_9_3_2_slide (h : VNMAxioms r) {t : Weight}
    (ht : Indifferent r (PureLottery 1) (Mix t (PureLottery 0) (PureLottery 2)))
    (P : SimpleLottery (Fin 3)) :
    ∃ c : Weight, c.val = P.weights 0 + t.val * P.weights 1 ∧
      Indifferent r P (Mix c (PureLottery 0) (PureLottery 2)) := by
  have h1 := geometric_total P
  have hp0 : 0 ≤ P.weights 0 := P.nonneg 0
  have hp1 : 0 ≤ P.weights 1 := P.nonneg 1
  have hp2 : 0 ≤ P.weights 2 := P.nonneg 2
  let c : Weight := ⟨P.weights 0 + t.val * P.weights 1,
    add_nonneg hp0 (mul_nonneg t.property.1 hp1), by nlinarith [t.property.2]⟩
  refine ⟨c, rfl, ?_⟩
  have key (x : Fin 3) : P.weights 1 * ((PureLottery (1 : Fin 3)).weights x -
      (Mix t (PureLottery (0 : Fin 3)) (PureLottery 2)).weights x) =
      1 * (P.weights x - (Mix c (PureLottery (0 : Fin 3)) (PureLottery 2)).weights x) := by
    rw [lottery_mix_weight, lottery_mix_weight]
    change _ = 1 * (_ - ((P.weights 0 + t.val * P.weights 1) * _ +
      (1 - (P.weights 0 + t.val * P.weights 1)) * _))
    fin_cases x
    · simp [PureLottery]
      ring
    · simp [PureLottery]
    · simp [PureLottery]
      linarith
  rcases eq_or_lt_of_le hp1 with h0 | h0
  · have he : P = Mix c (PureLottery 0) (PureLottery 2) := by
      apply StdSimplex.ext
      ext x
      have := key x
      rw [← h0] at this
      linarith
    rw [← he]
    exact proposition_1_9d h.1.1 P
  · refine ⟨(differences_rank h.2.2 h0 one_pos key).mp ht.1,
      (differences_rank h.2.2 h0 one_pos fun x => ?_).mp ht.2⟩
    linarith [key x]

/-- **Theorem 3 in the triangle** (Gilboa, p. 122). For `x₁ ≻ x₂ ≻ x₃` and V1-V3, there are
`a₁ > 0 > a₃` such that lotteries are ranked by `a₁ p₁ + a₃ p₃`. -/
theorem claim_9_3_2_linear_function (h : VNMAxioms r)
    (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) :
    ∃ a₁ a₃ : ℝ, a₃ < 0 ∧ 0 < a₁ ∧ ∀ P Q, r P Q ↔
      a₁ * (triPoint Q).1 + a₃ * (triPoint Q).2 ≤ a₁ * (triPoint P).1 + a₃ * (triPoint P).2 := by
  have h13 : Strict r (PureLottery 0) (PureLottery 2) := strict_weak_trans h.1.2 h12 h23.1
  obtain ⟨t, ht, _⟩ := claim_9_3_1_calibration h h13 h12.1 h23.1
  obtain ⟨h0, h1⟩ := geometric_weight_interior h12 h23 ht
  refine ⟨1 - t.val, -t.val, by linarith, by linarith, fun P Q => ?_⟩
  obtain ⟨c, hc, hP⟩ := claim_9_3_2_slide h ht P
  obtain ⟨d, hd, hQ⟩ := claim_9_3_2_slide h ht Q
  have h2 : r P Q ↔ d.val ≤ c.val := by
    rw [← ge_iff_le, ← fact_15 h.1 h.2.2 h13 c d]
    exact ⟨fun h3 => h.1.2 _ _ _ (h.1.2 _ _ _ hP.2 h3) hQ.1,
      fun h3 => h.1.2 _ _ _ (h.1.2 _ _ _ hP.1 h3) hQ.2⟩
  have h3 := geometric_total P
  have h4 := geometric_total Q
  rw [h2, hc, hd, show P.weights 1 = 1 - P.weights 0 - P.weights 2 by linarith,
    show Q.weights 1 = 1 - Q.weights 0 - Q.weights 2 by linarith]
  change _ ↔ (1 - t.val) * Q.weights 0 + -t.val * Q.weights 2 ≤
    (1 - t.val) * P.weights 0 + -t.val * P.weights 2
  constructor <;> intro h5 <;> linarith

/-- **All indifference curves are linear and parallel** (Gilboa, p. 122). Two lotteries are
indifferent if and only if their points lie on a common line `a₁ p₁ + a₃ p₃ = c`, with the same
`a₁ > 0 > a₃` for all curves. -/
theorem claim_9_3_2_curves_parallel (h : VNMAxioms r)
    (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) :
    ∃ a₁ a₃ : ℝ, a₃ < 0 ∧ 0 < a₁ ∧ ∀ P Q, Indifferent r P Q ↔
      a₁ * (triPoint P).1 + a₃ * (triPoint P).2 = a₁ * (triPoint Q).1 + a₃ * (triPoint Q).2 := by
  obtain ⟨a₁, a₃, h3, h1, hr⟩ := claim_9_3_2_linear_function h h12 h23
  refine ⟨a₁, a₃, h3, h1, fun P Q => ?_⟩
  rw [Indifferent, hr, hr]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- **The expected-utility form** (Gilboa, p. 122): `u(x₁) = a₁`, `u(x₂) = 0`, `u(x₃) = a₃`. -/
theorem claim_9_3_2_expected_utility (h : VNMAxioms r)
    (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) :
    ∃ u : Fin 3 → ℝ, u 1 = 0 ∧ u 2 < 0 ∧ 0 < u 0 ∧ Represents (ExpectedUtility u) r := by
  obtain ⟨a₁, a₃, h3, h1, hr⟩ := claim_9_3_2_linear_function h h12 h23
  refine ⟨![a₁, 0, a₃], rfl, h3, h1, fun P Q => ?_⟩
  have he (R : SimpleLottery (Fin 3)) : ExpectedUtility ![a₁, 0, a₃] R =
      a₁ * (triPoint R).1 + a₃ * (triPoint R).2 := by
    rw [expectedUtility_eq_sum, Fin.sum_univ_three]
    change R.weights 0 * a₁ + R.weights 1 * 0 + R.weights 2 * a₃ =
      a₁ * R.weights 0 + a₃ * R.weights 2
    ring
  rw [he, he]
  exact hr P Q

/-- The index `(1 + p₁) / (1 + p₃)` of footnote 69. -/
noncomputable def FanIndex (P : SimpleLottery (Fin 3)) : ℝ :=
  (1 + P.weights 0) / (1 + P.weights 2)

/-- The preference of footnote 69, whose indifference curves fan out from `(-1, -1)`. -/
def FanPref (P Q : SimpleLottery (Fin 3)) : Prop := FanIndex Q ≤ FanIndex P

/-- The level sets of the index are the lines through `(-1, -1)`. -/
theorem geometric_fan_level (P : SimpleLottery (Fin 3)) (v : ℝ) :
    (v < FanIndex P ↔ 0 < ExpectedUtility ![2 - v, 1 - v, 1 - 2 * v] P) ∧
      (FanIndex P < v ↔ ExpectedUtility ![2 - v, 1 - v, 1 - 2 * v] P < 0) := by
  have h2 : 0 ≤ P.weights 2 := P.nonneg 2
  have hd : 0 < 1 + P.weights 2 := by linarith
  have h1 := geometric_total P
  have he : ExpectedUtility ![2 - v, 1 - v, 1 - 2 * v] P =
      1 + P.weights 0 - v * (1 + P.weights 2) := by
    rw [expectedUtility_eq_sum, Fin.sum_univ_three]
    change P.weights 0 * (2 - v) + P.weights 1 * (1 - v) + P.weights 2 * (1 - 2 * v) = _
    linear_combination (1 - v) * h1
  rw [he, FanIndex, lt_div_iff₀ hd, div_lt_iff₀ hd, sub_pos, sub_neg]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Footnote 69** (Gilboa, p. 121). There is a transitive and complete preference on the triangle
that ranks the three outcomes strictly, satisfies the continuity axiom, and has indifference
curves that are segments (every mixture of two indifferent lotteries is indifferent to them), but
not parallel ones: the lines that carry them meet at `(-1, -1)`, outside the triangle. It violates
independence. -/
theorem footnote_69 :
    Rational FanPref ∧ ArchimedeanMix FanPref ∧
      Strict FanPref (PureLottery 0) (PureLottery 1) ∧
      Strict FanPref (PureLottery 1) (PureLottery 2) ∧
      (∀ P Q, Indifferent FanPref P Q → ∀ a, Indifferent FanPref (Mix a P Q) P) ∧
      (∀ P Q, Indifferent FanPref P Q ↔ ((triPoint P).1 + 1) * ((triPoint Q).2 + 1) =
        ((triPoint Q).1 + 1) * ((triPoint P).2 + 1)) ∧
      ((-1, -1) : ℝ × ℝ) ∉ Triangle ∧
      (∃ P Q R S, Indifferent FanPref P Q ∧ Indifferent FanPref R S ∧
        ((triPoint Q).1 - (triPoint P).1) * ((triPoint S).2 - (triPoint R).2) ≠
          ((triPoint Q).2 - (triPoint P).2) * ((triPoint S).1 - (triPoint R).1)) ∧
      ¬ Independence FanPref := by
  have hs (P Q : SimpleLottery (Fin 3)) : Strict FanPref P Q ↔ FanIndex Q < FanIndex P := by
    rw [Strict, FanPref, FanPref, not_le]
    exact ⟨And.right, fun h => ⟨h.le, h⟩⟩
  have hind (P Q : SimpleLottery (Fin 3)) :
      Indifferent FanPref P Q ↔ FanIndex P = FanIndex Q :=
    ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  have hpos (P : SimpleLottery (Fin 3)) : 0 < 1 + P.weights 2 := by
    have : 0 ≤ P.weights 2 := P.nonneg 2
    linarith
  have hline (P Q : SimpleLottery (Fin 3)) : Indifferent FanPref P Q ↔
      ((triPoint P).1 + 1) * ((triPoint Q).2 + 1) =
        ((triPoint Q).1 + 1) * ((triPoint P).2 + 1) := by
    rw [hind, FanIndex, FanIndex, div_eq_div_iff (hpos P).ne' (hpos Q).ne']
    change _ ↔ (P.weights 0 + 1) * (Q.weights 2 + 1) = (Q.weights 0 + 1) * (P.weights 2 + 1)
    constructor <;> intro h <;> linarith
  have hrat : Rational FanPref := ⟨fun P Q => le_total _ _, fun P Q R h1 h2 => le_trans h2 h1⟩
  have hseg : ∀ P Q, Indifferent FanPref P Q → ∀ a, Indifferent FanPref (Mix a P Q) P := by
    intro P Q h a
    rw [hline] at h ⊢
    rw [geometric_point_mix]
    change (P.weights 0 + 1) * (Q.weights 2 + 1) = (Q.weights 0 + 1) * (P.weights 2 + 1) at h
    change (a.val * P.weights 0 + (1 - a.val) * Q.weights 0 + 1) * (P.weights 2 + 1) =
      (P.weights 0 + 1) * (a.val * P.weights 2 + (1 - a.val) * Q.weights 2 + 1)
    linear_combination -(1 - a.val) * h
  obtain ⟨P, _, hP⟩ := claim_9_3_2_triangle.surjOn
    (show ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ Triangle by norm_num [Triangle])
  obtain ⟨R, _, hR⟩ := claim_9_3_2_triangle.surjOn
    (show ((1 / 2, 0) : ℝ × ℝ) ∈ Triangle by norm_num [Triangle])
  obtain ⟨S, _, hS⟩ := claim_9_3_2_triangle.surjOn
    (show ((4 / 5, 1 / 5) : ℝ × ℝ) ∈ Triangle by norm_num [Triangle])
  have hO : triPoint (PureLottery 1) = (0, 0) := claim_9_3_2_corners.2.1
  have h1 : Indifferent FanPref (PureLottery 1) P := by
    rw [hline, hO, hP]
    norm_num
  have h2 : Indifferent FanPref R S := by
    rw [hline, hR, hS]
    norm_num
  refine ⟨hrat, ?_, ?_, ?_, hseg, hline, ?_, ⟨PureLottery 1, P, R, S, h1, h2, ?_⟩, ?_⟩
  · intro P Q R hPQ hQR
    rw [hs] at hPQ hQR
    have hQ : ExpectedUtility ![2 - FanIndex Q, 1 - FanIndex Q, 1 - 2 * FanIndex Q] Q = 0 :=
      le_antisymm
        (not_lt.mp fun h => lt_irrefl _ ((geometric_fan_level Q (FanIndex Q)).1.mpr h))
        (not_lt.mp fun h => lt_irrefl _ ((geometric_fan_level Q (FanIndex Q)).2.mpr h))
    have hsu (u : Fin 3 → ℝ) (P Q : SimpleLottery (Fin 3)) :
        Strict (fun P Q => ExpectedUtility u Q ≤ ExpectedUtility u P) P Q ↔
          ExpectedUtility u Q < ExpectedUtility u P := by
      rw [Strict, not_le]
      exact ⟨And.right, fun h => ⟨h.le, h⟩⟩
    obtain ⟨a, b, ha, hb, h3, h4⟩ := (theorem_3_necessity
      ![2 - FanIndex Q, 1 - FanIndex Q, 1 - 2 * FanIndex Q]).2.1 P Q R
      ((hsu _ _ _).mpr (by rw [hQ]; exact (geometric_fan_level P _).1.mp hPQ))
      ((hsu _ _ _).mpr (by rw [hQ]; exact (geometric_fan_level R _).2.mp hQR))
    rw [hsu, hQ] at h3 h4
    exact ⟨a, b, ha, hb, (hs _ _).mpr ((geometric_fan_level _ _).1.mpr h3),
      (hs _ _).mpr ((geometric_fan_level _ _).2.mpr h4)⟩
  · rw [hs]
    norm_num [FanIndex, PureLottery]
  · rw [hs]
    norm_num [FanIndex, PureLottery]
  · norm_num [Triangle]
  · rw [hO, hP, hR, hS]
    norm_num
  · intro hi
    obtain ⟨T, _, hT⟩ := claim_9_3_2_triangle.surjOn
      (show ((1, 0) : ℝ × ℝ) ∈ Triangle by norm_num [Triangle])
    let a : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
    have ha0 : 0 < a.val := by norm_num [a]
    have ha1 : a.val < 1 := by norm_num [a]
    have h3 : Indifferent FanPref (Mix a (PureLottery 1) T) (Mix a P T) :=
      ⟨(hi _ _ T a ha0 ha1).mp h1.1, (hi _ _ T a ha0 ha1).mp h1.2⟩
    have hP0 : P.weights 0 = 1 / 2 := congrArg Prod.fst hP
    have hP2 : P.weights 2 = 1 / 2 := congrArg Prod.snd hP
    have hT0 : T.weights 0 = 1 := congrArg Prod.fst hT
    have hT2 : T.weights 2 = 0 := congrArg Prod.snd hT
    rw [hline, geometric_point_mix, geometric_point_mix, hP0, hP2, hT0, hT2] at h3
    norm_num [a, PureLottery] at h3

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The topology in the separation argument

Gilboa, Section 9.3.3, p. 123. A set of lotteries is open in the topology of the book when, from
each of its points `P`, it contains an initial segment towards every lottery `R`. This is the
topology in which V2 is continuity of the preference (`claim_9_3_3_continuity_iff`).

Two statements of the page are not right.

* The displayed neighbourhood has the weight `α` on `P` where it should be on `R`: as printed, the
  set contains every lottery (`claim_9_3_3_neighbourhood_printed_false`).
* The topology does not make the vector operations continuous. Addition is not jointly continuous
  in the plane (`claim_9_3_3_addition_printed_false`), nor is mixing in the triangle
  (`claim_9_3_3_mixing_printed_false`). Each operation is continuous in one variable at a time.

The topologies are passed as explicit arguments, since the spaces have standard ones.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

/-- A set of a real vector space that contains, from each of its points, an initial segment in
every direction (Gilboa, p. 123). -/
def RayOpen {E : Type*} [AddCommGroup E] [Module ℝ E] (U : Set E) : Prop :=
  ∀ p ∈ U, ∀ v : E, ∃ e > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < e → p + t • v ∈ U

/-- The ray-open sets form a topology. -/
abbrev rayTopology (E : Type*) [AddCommGroup E] [Module ℝ E] : TopologicalSpace E where
  IsOpen := RayOpen
  isOpen_univ := fun _ _ _ => ⟨1, one_pos, fun _ _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV p hp v
    obtain ⟨e, he, h1⟩ := hU p hp.1 v
    obtain ⟨d, hd, h2⟩ := hV p hp.2 v
    exact ⟨min e d, lt_min he hd, fun t h0 ht =>
      ⟨h1 t h0 (ht.trans_le (min_le_left _ _)), h2 t h0 (ht.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    intro S hS p hp v
    obtain ⟨U, hU, hpU⟩ := hp
    obtain ⟨e, he, h1⟩ := hS U hU p hpU v
    exact ⟨e, he, fun t h0 ht => ⟨U, hU, h1 t h0 ht⟩⟩

/-- Being ray-open can be stated with the segments towards the points of the space, as in the
book. -/
theorem claim_9_3_3_segments {E : Type*} [AddCommGroup E] [Module ℝ E] (U : Set E) :
    RayOpen U ↔ ∀ p ∈ U, ∀ q : E, ∃ e > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < e →
      (1 - t) • p + t • q ∈ U := by
  have he (p q : E) (t : ℝ) : (1 - t) • p + t • q = p + t • (q - p) := by module
  constructor
  · intro h p hp q
    simpa only [he] using h p hp (q - p)
  · intro h p hp v
    have h1 := h p hp (p + v)
    simpa only [he, add_sub_cancel_left] using h1

/-- Every affine map is continuous for the ray topologies. In particular translations and
multiplication by a fixed number are, so addition is continuous in each variable separately. -/
theorem claim_9_3_3_affine_continuous {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (T : E →ₗ[ℝ] F) (c : F) :
    @Continuous E F (rayTopology E) (rayTopology F) fun p => T p + c := by
  refine @Continuous.mk E F (rayTopology E) (rayTopology F) _ fun U hU p hp v => ?_
  obtain ⟨e, he, h1⟩ := hU (T p + c) hp (T v)
  refine ⟨e, he, fun t h0 ht => ?_⟩
  change T (p + t • v) + c ∈ U
  rw [map_add, map_smul, add_right_comm]
  exact h1 t h0 ht

/-- Addition is continuous in each variable separately. -/
theorem claim_9_3_3_translation_continuous {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E) :
    @Continuous E E (rayTopology E) (rayTopology E) fun p => p + c :=
  claim_9_3_3_affine_continuous LinearMap.id c

/-- Every open set of a normed space is ray-open. -/
theorem claim_9_3_3_finer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) : RayOpen U := by
  intro p hp v
  have hc : Continuous fun t : ℝ => p + t • v := by fun_prop
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => p + t • v) ⁻¹' U := by simpa using hp
  obtain ⟨e, he, h1⟩ := Metric.isOpen_iff.mp (hU.preimage hc) 0 h0
  refine ⟨e, he, fun t h2 h3 => h1 ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h2]
  exact h3

/-- The plane without the parabola `y = x²`, but with the origin. -/
def ParabolaGap : Set (ℝ × ℝ) := {q | q.2 = q.1 ^ 2 → q.1 = 0}

/-- A line meets a parabola in at most two points, so the set is ray-open. -/
theorem radial_parabolaGap_rayOpen : RayOpen ParabolaGap := by
  rintro ⟨x, y⟩ hp ⟨v, w⟩
  have key : ∃ e > (0 : ℝ), ∀ t : ℝ, 0 < t → t < e →
      y + t * w = (x + t * v) ^ 2 → x + t * v = 0 := by
    by_cases h1 : y = x ^ 2
    · have hx : x = 0 := hp h1
      subst hx
      by_cases hv : v = 0
      · exact ⟨1, one_pos, fun t _ _ _ => by simp [hv]⟩
      · by_cases hw : 0 < w / v ^ 2
        · refine ⟨w / v ^ 2, hw, fun t h0 ht h2 => ?_⟩
          exfalso
          have hv2 : 0 < v ^ 2 := by positivity
          rw [lt_div_iff₀ hv2] at ht
          have h3 : t * w = t * (t * v ^ 2) := by rw [h1] at h2; linarith
          have := mul_left_cancel₀ h0.ne' h3
          linarith
        · refine ⟨1, one_pos, fun t h0 _ h2 => ?_⟩
          exfalso
          have hv2 : 0 < v ^ 2 := by positivity
          have h3 : t * w = t * (t * v ^ 2) := by rw [h1] at h2; linarith
          have h4 := mul_left_cancel₀ h0.ne' h3
          exact hw (by rw [h4, mul_div_cancel_right₀ _ hv2.ne']; exact h0)
    · have hc : Continuous fun t : ℝ => y + t * w - (x + t * v) ^ 2 := by fun_prop
      have hne : (0 : ℝ) ∈ (fun t : ℝ => y + t * w - (x + t * v) ^ 2) ⁻¹' {0}ᶜ := by
        simpa [sub_eq_zero] using h1
      obtain ⟨e, he, h2⟩ :=
        Metric.isOpen_iff.mp (isOpen_compl_singleton.preimage hc) 0 hne
      refine ⟨e, he, fun t h0 ht h3 => ?_⟩
      have h4 : t ∈ Metric.ball (0 : ℝ) e := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]
        exact ht
      exact absurd (sub_eq_zero.mpr h3) (h2 h4)
  obtain ⟨e, he, h1⟩ := key
  refine ⟨e, he, fun t h0 ht => ?_⟩
  rcases eq_or_lt_of_le h0 with rfl | h0
  · simpa using hp
  · exact h1 t h0 ht

/-- **The topology is not the standard one** (Gilboa, p. 123), already in the plane: some ray-open
set is not open. -/
theorem claim_9_3_3_not_standard : ∃ U : Set (ℝ × ℝ), RayOpen U ∧ ¬ IsOpen U := by
  refine ⟨ParabolaGap, radial_parabolaGap_rayOpen, fun h => ?_⟩
  obtain ⟨e, he, h1⟩ := Metric.isOpen_iff.mp h (0, 0) (by simp [ParabolaGap])
  let d := min (e / 2) (1 / 2)
  have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
  have hd1 : d < e := (min_le_left _ _).trans_lt (by linarith)
  have hd2 : d ≤ 1 / 2 := min_le_right _ _
  have h2 : (d, d ^ 2) ∈ Metric.ball ((0, 0) : ℝ × ℝ) e := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_pos hd0, abs_of_pos (by positivity)]
    exact max_lt hd1 (lt_of_le_of_lt (by nlinarith) hd1)
  exact hd0.ne' (h1 h2 rfl)

/-- **The vector operations are not continuous** (Gilboa, p. 123). In the plane with the topology
of the book, addition is not a continuous function of the two summands. -/
theorem claim_9_3_3_addition_printed_false :
    ¬ @Continuous ((ℝ × ℝ) × (ℝ × ℝ)) (ℝ × ℝ)
      (@instTopologicalSpaceProd _ _ (rayTopology (ℝ × ℝ)) (rayTopology (ℝ × ℝ)))
      (rayTopology (ℝ × ℝ)) fun p => p.1 + p.2 := by
  intro h
  have h1 := @Continuous.isOpen_preimage _ _
    (@instTopologicalSpaceProd _ _ (rayTopology (ℝ × ℝ)) (rayTopology (ℝ × ℝ)))
    (rayTopology (ℝ × ℝ)) _ h ParabolaGap radial_parabolaGap_rayOpen
  obtain ⟨V, W, hV, hW, h0V, h0W, hVW⟩ := (@isOpen_prod_iff _ _ (rayTopology (ℝ × ℝ))
    (rayTopology (ℝ × ℝ)) _).mp h1 (0, 0) (0, 0) (by simp [ParabolaGap])
  obtain ⟨e, he, h2⟩ := hV _ h0V (1, 0)
  obtain ⟨d, hd, h3⟩ := hW _ h0W (0, 1)
  let a := min (e / 2) (min (d / 2) (1 / 2))
  have ha0 : 0 < a := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have ha1 : a < e := (min_le_left _ _).trans_lt (by linarith)
  have ha2 : a < d := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have ha3 : a ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h4 := hVW (Set.mk_mem_prod (h2 a ha0.le ha1)
    (h3 (a ^ 2) (by positivity) (lt_of_le_of_lt (by nlinarith) ha2)))
  have h5 : a = 0 := by simpa [ParabolaGap] using h4
  exact ha0.ne' h5

/-- **Stars need not be open** (Gilboa, p. 123). A set that contains a segment from one point `P`
in every direction need not be ray-open. The sets displayed in the book describe the
neighbourhoods of `P`; an open set has to contain such a star around each of its points. -/
theorem claim_9_3_3_star_not_open : ∃ U : Set (ℝ × ℝ),
    (∀ v : ℝ × ℝ, ∃ e > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < e → t • v ∈ U) ∧
      (∀ q ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • q ∈ U) ∧ ¬ RayOpen U := by
  refine ⟨{q | q.1 < 1 ∨ q.2 = 0}, fun v => ?_, ?_, fun h => ?_⟩
  · refine ⟨1 / (1 + |v.1|), by positivity, fun t h0 ht => Or.inl ?_⟩
    rw [lt_div_iff₀ (by positivity)] at ht
    change t * v.1 < 1
    nlinarith [le_abs_self v.1]
  · rintro q (hq | hq) t h0 h1
    · refine Or.inl ?_
      change t * q.1 < 1
      by_cases h2 : 0 ≤ q.1
      · nlinarith
      · nlinarith
    · refine Or.inr ?_
      change t * q.2 = 0
      rw [hq, mul_zero]
  · obtain ⟨e, he, h1⟩ := h (1, 0) (Or.inr rfl) (0, 1)
    have h2 := h1 (e / 2) (by linarith) (by linarith)
    simp at h2
    linarith

/-- The neighbourhood of `P` as it is displayed in the book, with the weight on `P`
(Gilboa, p. 123). -/
def PrintedNeighbourhood {X : Type*} (P : SimpleLottery X) (e : SimpleLottery X → ℝ) :
    Set (SimpleLottery X) :=
  ⋃ R, {S | ∃ a : Weight, a.val < e R ∧ S = Mix a P R}

/-- **The displayed neighbourhood contains every lottery** (Gilboa, p. 123): at `α = 0` the
displayed mixture is `R`, not `P`. -/
theorem claim_9_3_3_neighbourhood_printed_false {X : Type*} (P : SimpleLottery X)
    (e : SimpleLottery X → ℝ) (he : ∀ R, 0 < e R) : PrintedNeighbourhood P e = Set.univ :=
  Set.eq_univ_of_forall fun R => Set.mem_iUnion.mpr ⟨R, 0, he R, (mix_zero P R).symm⟩

/-- A set of lotteries is open when, from each of its points `P`, it contains an initial segment
towards every lottery `R`. This is the topology meant on p. 123, with the weight `α` on `R`. -/
def LotteryOpen {X : Type*} (U : Set (SimpleLottery X)) : Prop :=
  ∀ P ∈ U, ∀ R, ∃ e > (0 : ℝ), ∀ a : Weight, a.val < e → Mix a R P ∈ U

/-- The topology on lotteries of p. 123. -/
abbrev lotteryTopology (X : Type*) : TopologicalSpace (SimpleLottery X) where
  IsOpen := LotteryOpen
  isOpen_univ := fun _ _ _ => ⟨1, one_pos, fun _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV P hP R
    obtain ⟨e, he, h1⟩ := hU P hP.1 R
    obtain ⟨d, hd, h2⟩ := hV P hP.2 R
    exact ⟨min e d, lt_min he hd, fun a ha =>
      ⟨h1 a (ha.trans_le (min_le_left _ _)), h2 a (ha.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    intro S hS P hP R
    obtain ⟨U, hU, hPU⟩ := hP
    obtain ⟨e, he, h1⟩ := hS U hU P hPU R
    exact ⟨e, he, fun a ha => ⟨U, hU, h1 a ha⟩⟩

/-- **V2 is continuity of the preference in this topology** (Gilboa, p. 123). Given V1 and V3, the
continuity axiom holds if and only if the lotteries strictly better, and those strictly worse,
than any given one form open sets. -/
theorem claim_9_3_3_continuity_iff {X : Type*} {r : SimpleLottery X → SimpleLottery X → Prop}
    (hr : Rational r) (hi : Independence r) :
    ArchimedeanMix r ↔ ∀ Q, LotteryOpen {P | Strict r P Q} ∧ LotteryOpen {P | Strict r Q P} := by
  constructor
  · intro hc Q
    constructor
    · intro P hP R
      obtain ⟨c, hc1, _, h1⟩ := claim_9_2_high_enough_weight ⟨hr, hc, hi⟩ hP R
      refine ⟨1 - c, sub_pos.mpr hc1, fun a ha => ?_⟩
      rw [mix_swap]
      exact (h1 (Complement a) (by change c < 1 - a.val; linarith)).1
    · intro P hP R
      obtain ⟨c, hc1, _, h1⟩ := claim_9_2_high_enough_weight ⟨hr, hc, hi⟩ hP R
      refine ⟨1 - c, sub_pos.mpr hc1, fun a ha => ?_⟩
      rw [mix_swap]
      exact (h1 (Complement a) (by change c < 1 - a.val; linarith)).2
  · intro h P Q R hPQ hQR
    obtain ⟨e, he, h1⟩ := (h Q).1 P hPQ R
    obtain ⟨d, hd, h2⟩ := (h Q).2 R hQR P
    let a : Weight := ⟨min (e / 2) (1 / 2), le_min (by linarith) (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
    let b : Weight := ⟨min (d / 2) (1 / 2), le_min (by linarith) (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
    have ha0 : 0 < a.val := lt_min (by linarith) (by norm_num)
    have ha1 : a.val < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hb0 : 0 < b.val := lt_min (by linarith) (by norm_num)
    have hb1 : b.val < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨Complement a, b, ⟨sub_pos.mpr ha1, sub_lt_self _ ha0⟩, ⟨hb0, hb1⟩, ?_, ?_⟩
    · rw [mix_complement]
      exact h1 a ((min_le_left _ _).trans_lt (by linarith))
    · exact h2 b ((min_le_left _ _).trans_lt (by linarith))

/-- Mixtures can be taken in either order. -/
theorem radial_mix_interchange {X : Type*} (a b : Weight) (P Q R S : SimpleLottery X) :
    Mix a (Mix b P Q) (Mix b R S) = Mix b (Mix a P R) (Mix a Q S) := by
  apply StdSimplex.ext
  ext x
  simp only [lottery_mix_weight]
  ring

/-- Mixing with a fixed lottery at a fixed weight is continuous in this topology. -/
theorem claim_9_3_3_mixing_separately_continuous {X : Type*} (a : Weight) (Q : SimpleLottery X) :
    @Continuous _ _ (lotteryTopology X) (lotteryTopology X) fun P => Mix a P Q := by
  refine @Continuous.mk _ _ (lotteryTopology X) (lotteryTopology X) _ fun U hU P hP R => ?_
  obtain ⟨e, he, h1⟩ := hU _ hP (Mix a R Q)
  refine ⟨e, he, fun b hb => ?_⟩
  change Mix a (Mix b R P) Q ∈ U
  have h2 := h1 b hb
  rwa [← radial_mix_interchange, mix_self] at h2

/-- **Mixing is not jointly continuous** (Gilboa, p. 123). On the lotteries over three outcomes
with the topology of the book, the even mixture of two lotteries is not a continuous function of
the two. -/
theorem claim_9_3_3_mixing_printed_false :
    ¬ @Continuous (SimpleLottery (Fin 3) × SimpleLottery (Fin 3)) (SimpleLottery (Fin 3))
      (@instTopologicalSpaceProd _ _ (lotteryTopology (Fin 3)) (lotteryTopology (Fin 3)))
      (lotteryTopology (Fin 3))
      fun p => Mix ⟨1 / 2, by norm_num, by norm_num⟩ p.1 p.2 := by
  intro h
  let half : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
  let U : Set (SimpleLottery (Fin 3)) := {P | triPoint P ∈ ParabolaGap}
  have hU : LotteryOpen U := by
    intro P hP R
    obtain ⟨e, he, h1⟩ := (claim_9_3_3_segments _).mp radial_parabolaGap_rayOpen _ hP (triPoint R)
    refine ⟨e, he, fun a ha => ?_⟩
    have h2 := h1 a.val a.property.1 ha
    have h3 : triPoint (Mix a R P) = (1 - a.val) • triPoint P + a.val • triPoint R := by
      rw [geometric_point_mix]
      apply Prod.ext
      · change _ = (1 - a.val) * P.weights 0 + a.val * R.weights 0
        ring
      · change _ = (1 - a.val) * P.weights 2 + a.val * R.weights 2
        ring
    change triPoint (Mix a R P) ∈ ParabolaGap
    rwa [h3]
  have h1 := @Continuous.isOpen_preimage _ _
    (@instTopologicalSpaceProd _ _ (lotteryTopology (Fin 3)) (lotteryTopology (Fin 3)))
    (lotteryTopology (Fin 3)) _ h U hU
  have hO : triPoint (PureLottery 1) = (0, 0) := claim_9_3_2_corners.2.1
  obtain ⟨V, W, hV, hW, h0V, h0W, hVW⟩ := (@isOpen_prod_iff _ _ (lotteryTopology (Fin 3))
    (lotteryTopology (Fin 3)) _).mp h1 (PureLottery 1) (PureLottery 1) (by
      change triPoint (Mix _ _ _) ∈ ParabolaGap
      rw [mix_self, hO]
      simp [ParabolaGap])
  obtain ⟨e, he, h2⟩ := hV _ h0V (PureLottery 0)
  obtain ⟨d, hd, h3⟩ := hW _ h0W (PureLottery 2)
  let c := min (e / 2) (min (d / 2) (1 / 2))
  have ha0 : 0 < c := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have ha1 : c < e := (min_le_left _ _).trans_lt (by linarith)
  have ha2 : c < d := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have ha3 : c ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let a : Weight := ⟨c, ha0.le, by linarith⟩
  let b : Weight := ⟨c ^ 2 / 2, by positivity, by nlinarith⟩
  have h4 := hVW (Set.mk_mem_prod (h2 a ha1) (h3 b (by change c ^ 2 / 2 < d; nlinarith)))
  change triPoint (Mix half (Mix a (PureLottery 0) (PureLottery 1))
    (Mix b (PureLottery 2) (PureLottery 1))) ∈ ParabolaGap at h4
  have h5 : triPoint (Mix half (Mix a (PureLottery (0 : Fin 3)) (PureLottery 1))
      (Mix b (PureLottery 2) (PureLottery 1))) = (c / 2, (c / 2) ^ 2) := by
    rw [geometric_point_mix]
    simp only [lottery_mix_weight]
    apply Prod.ext
    · simp [PureLottery, half, a]
      ring
    · simp [PureLottery, half, b]
      ring
  rw [h5] at h4
  have h6 : c / 2 = 0 := h4 rfl
  linarith

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Separation of convex sets without a vector topology

Gilboa, p. 123, separates two convex sets, one of them open in the ray topology. Since that
topology is not a vector topology, the usual Hahn-Banach separation theorem does not apply. The
theorem here needs no topology on the space: a convex set that contains an initial segment from
each of its points in every direction can be separated by a linear functional from every disjoint
convex set. The proof applies the algebraic Hahn-Banach theorem to the gauge of a translate of
the difference of the two sets.
-/

namespace Gilboa.LotteriesBets

open Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A ray-open set that contains the origin is absorbent. -/
theorem separation_absorbent {C : Set E} (h0 : (0 : E) ∈ C) (hC : RayOpen C) :
    Absorbent ℝ C := by
  rw [absorbent_iff_eventually_nhdsNE_zero]
  intro x
  obtain ⟨e, he, h1⟩ := hC 0 h0 x
  obtain ⟨d, hd, h2⟩ := hC 0 h0 (-x)
  have h3 : Set.Ioo (-d) e ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) he
  refine Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds h3) fun t ht => ?_
  change t • x ∈ C
  rcases le_total 0 t with h4 | h4
  · simpa using h1 t h4 ht.2
  · have h5 := h2 (-t) (by linarith) (by linarith [ht.1])
    simpa using h5

/-- The gauge is below one on a ray-open set. -/
theorem separation_gauge_lt_one {C : Set E} (hC : RayOpen C) {x : E} (hx : x ∈ C) :
    gauge C x < 1 := by
  obtain ⟨e, he, h1⟩ := hC x hx x
  have h2 := h1 (e / 2) (by linarith) (by linarith)
  have h3 : 0 < 1 + e / 2 := by linarith
  have h4 : x ∈ (1 + e / 2)⁻¹ • C := by
    refine ⟨x + (e / 2) • x, h2, ?_⟩
    change (1 + e / 2)⁻¹ • (x + (e / 2) • x) = x
    rw [show x + (e / 2) • x = (1 + e / 2) • x by module, inv_smul_smul₀ h3.ne']
  refine (gauge_le_of_mem (inv_nonneg.mpr h3.le) h4).trans_lt ?_
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- A point outside a convex ray-open set around the origin is separated from it. -/
theorem separation_point {C : Set E} (h0 : (0 : E) ∈ C) (hc : Convex ℝ C) (hC : RayOpen C)
    {z : E} (hz : z ∉ C) : ∃ f : E →ₗ[ℝ] ℝ, f z = 1 ∧ ∀ x ∈ C, f x < 1 := by
  have habs := separation_absorbent h0 hC
  have hz0 : z ≠ 0 := fun h => hz (h ▸ h0)
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton z 1 hz0
  have hf : ∀ x : f.domain, f x ≤ gauge C x := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [mul_one, smul_eq_mul]
    obtain h | h := le_or_gt y 0
    · exact h.trans (gauge_nonneg _)
    · rw [gauge_smul_of_nonneg h.le, smul_eq_mul, RingHom.id_apply, le_mul_iff_one_le_right h]
      exact one_le_gauge_of_notMem (hc.starConvex h0) habs.absorbs hz
  obtain ⟨g, h1, h2⟩ := exists_extension_of_le_sublinear f (gauge C)
    (fun c hc => gauge_smul_of_nonneg hc.le) (gauge_add_le hc habs) hf
  refine ⟨g, ?_, fun x hx => (h2 x).trans_lt (separation_gauge_lt_one hC hx)⟩
  exact (h1 ⟨z, Submodule.mem_span_singleton_self z⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)

/-- **Separation in the ray topology** (for Gilboa, p. 123). In any real vector space, a convex
set `B` that is open along rays and a disjoint convex set `A` are separated by a linear
functional: it is below some number on `B` and at least that number on `A`. -/
theorem claim_9_3_3_separation {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hBo : RayOpen B) (hd : Disjoint A B) (hAn : A.Nonempty) (hBn : B.Nonempty) :
    ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ b ∈ B, f b < c) ∧ ∀ a ∈ A, c ≤ f a := by
  obtain ⟨a₀, ha₀⟩ := hAn
  obtain ⟨b₀, hb₀⟩ := hBn
  let z := a₀ - b₀
  let C := z +ᵥ (B - A)
  have hmem {b a : E} (hb : b ∈ B) (ha : a ∈ A) : z + (b - a) ∈ C :=
    Set.vadd_mem_vadd_set (Set.sub_mem_sub hb ha)
  have h0 : (0 : E) ∈ C := by
    have h := hmem hb₀ ha₀
    rwa [show z + (b₀ - a₀) = 0 by simp [z]] at h
  have hc : Convex ℝ C := (hB.sub hA).vadd _
  have hCo : RayOpen C := by
    rintro _ ⟨_, ⟨b, hb, a, ha, rfl⟩, rfl⟩ v
    obtain ⟨e, he, h1⟩ := hBo b hb v
    refine ⟨e, he, fun t h2 h3 => ?_⟩
    have h4 := hmem (h1 t h2 h3) ha
    change z + (b - a) + t • v ∈ C
    rwa [show z + (b - a) + t • v = z + (b + t • v - a) by abel]
  have hz : z ∉ C := by
    rintro ⟨_, ⟨b, hb, a, ha, rfl⟩, h⟩
    have h1 : z + (b - a) = z := h
    have h2 : b = a := sub_eq_zero.mp (by simpa using h1)
    exact Set.disjoint_left.mp hd ha (h2 ▸ hb)
  obtain ⟨f, hf1, hf2⟩ := separation_point h0 hc hCo hz
  have hle {b a : E} (hb : b ∈ B) (ha : a ∈ A) : f b < f a := by
    have h1 := hf2 _ (hmem hb ha)
    rw [map_add, hf1, map_sub] at h1
    linarith
  have hbdd : BddBelow (f '' A) := by
    refine ⟨f b₀, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (hle hb₀ ha).le
  refine ⟨f, sInf (f '' A), fun b hb => ?_, fun a ha => csInf_le hbdd ⟨a, ha, rfl⟩⟩
  obtain ⟨e, he, h1⟩ := hBo b hb z
  have h2 : f b + e / 2 ≤ sInf (f '' A) := by
    refine le_csInf ⟨_, a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have h3 := hle (h1 (e / 2) (by linarith) (by linarith)) ha
    rw [map_add, map_smul, hf1, smul_eq_mul, mul_one] at h3
    exact h3.le
  linarith

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The separation proof of Theorem 3

Gilboa, Section 9.3.3, pp. 122-124. Lotteries are embedded in the finitely supported real
functions on the outcomes. The sets `A` and `B` of differences `P - Q` with `P ≽ Q` and with
`Q ≻ P` are convex and disjoint, and `B` is open along rays. The proof is given for an arbitrary
set of outcomes, by the separation theorem of `RaySeparation`, which needs no vector topology.

`A` and `B` lie in the hyperplane of functions with sum zero, so they are first extended to the
whole space: a function belongs to the extension of `B` if, after subtracting its sum at one
fixed outcome, it is a positive multiple of an element of `B`. The separating functional has
threshold zero because the extensions are cones.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {X : Type*} {r : SimpleLottery X → SimpleLottery X → Prop}

/-- The set `A` of differences `P - Q` with `P` at least as good as `Q` (Gilboa, p. 122). -/
def DiffA (r : SimpleLottery X → SimpleLottery X → Prop) : Set (X →₀ ℝ) :=
  {d | ∃ P Q, r P Q ∧ d = P.weights - Q.weights}

/-- The set `B` of differences `P - Q` with `Q` strictly better than `P` (Gilboa, p. 123). -/
def DiffB (r : SimpleLottery X → SimpleLottery X → Prop) : Set (X →₀ ℝ) :=
  {d | ∃ P Q, Strict r Q P ∧ d = P.weights - Q.weights}

/-- The set of all differences of two lotteries. -/
def DiffAll (X : Type*) : Set (X →₀ ℝ) :=
  {d | ∃ P Q : SimpleLottery X, d = P.weights - Q.weights}

/-- Equal differences give equal rankings. -/
theorem separation_rank (hi : Independence r) {P Q R S : SimpleLottery X}
    (h : R.weights - S.weights = P.weights - Q.weights) : r R S ↔ r P Q := by
  refine differences_rank hi one_pos one_pos fun x => ?_
  have h1 := DFunLike.congr_fun h x
  simpa using h1

/-- **Membership in `A`** (Gilboa, p. 123): `R` is at least as good as `S` if and only if `R - S`
is in `A`. -/
theorem claim_9_3_3_mem_A (hi : Independence r) (R S : SimpleLottery X) :
    r R S ↔ R.weights - S.weights ∈ DiffA r := by
  constructor
  · exact fun h => ⟨R, S, h, rfl⟩
  · rintro ⟨P, Q, h, he⟩
    exact (separation_rank hi he).mpr h

/-- **Membership in `B`** (Gilboa, p. 123): `S` is strictly better than `R` if and only if `R - S`
is in `B`. -/
theorem claim_9_3_3_mem_B (hi : Independence r) (R S : SimpleLottery X) :
    Strict r S R ↔ R.weights - S.weights ∈ DiffB r := by
  constructor
  · exact fun h => ⟨R, S, h, rfl⟩
  · rintro ⟨P, Q, h, he⟩
    have he' : S.weights - R.weights = Q.weights - P.weights := by
      rw [← neg_sub, he, neg_sub]
    exact ⟨(separation_rank hi he').mpr h.1, fun h1 => h.2 ((separation_rank hi he).mp h1)⟩

/-- The sets `A` and `B` are disjoint. -/
theorem claim_9_3_3_disjoint (hi : Independence r) : Disjoint (DiffA r) (DiffB r) := by
  rw [Set.disjoint_left]
  rintro _ ⟨P, Q, h, rfl⟩ hB
  exact ((claim_9_3_3_mem_B hi P Q).mpr hB).2 h

/-- The sets `A` and `B` cover all differences of lotteries. -/
theorem claim_9_3_3_cover (hr : Rational r) : DiffA r ∪ DiffB r = DiffAll X := by
  ext d
  constructor
  · rintro (⟨P, Q, _, h⟩ | ⟨P, Q, _, h⟩) <;> exact ⟨P, Q, h⟩
  · rintro ⟨P, Q, h⟩
    by_cases h1 : r P Q
    · exact Or.inl ⟨P, Q, h1, h⟩
    · exact Or.inr ⟨P, Q, (proposition_1_9a hr.1 _ _).mpr h1, h⟩

/-- The displayed identity for the mixture of two differences (Gilboa, p. 123). -/
theorem claim_9_3_3_mixed_difference (a : Weight) (P Q R S : SimpleLottery X) :
    a.val • (P.weights - Q.weights) + (1 - a.val) • (R.weights - S.weights) =
      (Mix a P R).weights - (Mix a Q S).weights := by
  ext x
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    lottery_mix_weight]
  ring

/-- **`A` is convex** (Gilboa, p. 123), by two applications of independence. -/
theorem claim_9_3_3_convex_A (hr : Rational r) (hi : Independence r) : Convex ℝ (DiffA r) := by
  rw [convex_iff_forall_pos]
  rintro _ ⟨P, Q, h1, rfl⟩ _ ⟨R, S, h2, rfl⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  let t : Weight := ⟨a, ha.le, by linarith⟩
  exact ⟨Mix t P R, Mix t Q S, segment_mix_both hr hi h1 h2 t ha (by change a < 1; linarith),
    claim_9_3_3_mixed_difference t P Q R S⟩

/-- **`B` is convex** (Gilboa, p. 123), by the same reasoning. -/
theorem claim_9_3_3_convex_B (hr : Rational r) (hi : Independence r) : Convex ℝ (DiffB r) := by
  rw [convex_iff_forall_pos]
  rintro _ ⟨P, Q, h1, rfl⟩ _ ⟨R, S, h2, rfl⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  let t : Weight := ⟨a, ha.le, by linarith⟩
  exact ⟨Mix t P R, Mix t Q S, mix_strict_both hr (segment_strictIndependence hr hi) h1 h2 t ha
    (by change a < 1; linarith), claim_9_3_3_mixed_difference t P Q R S⟩

/-- **`B` is open** (Gilboa, p. 123): from each of its points it contains an initial segment
towards every difference of two lotteries. -/
theorem claim_9_3_3_B_open (h : VNMAxioms r) {d e : X →₀ ℝ} (hd : d ∈ DiffB r)
    (he : e ∈ DiffAll X) :
    ∃ c > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < c → (1 - t) • d + t • e ∈ DiffB r := by
  obtain ⟨P, Q, hQP, rfl⟩ := hd
  obtain ⟨R, S, rfl⟩ := he
  let half : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : Strict r (Mix half Q P) P :=
    segment_above_base h.1 h.2.2 hQP half (by norm_num [half])
  have h2 : Strict r Q (Mix half Q P) := by
    have h3 := segment_strict_mono h.1 h.2.2 hQP (s := half) (t := 1)
      (by change (1 / 2 : ℝ) < 1; norm_num)
    rwa [mix_one] at h3
  obtain ⟨c, hc1, hc0, h4⟩ := claim_9_2_high_enough_weight h h2 S
  obtain ⟨d, hd1, hd0, h5⟩ := claim_9_2_high_enough_weight h h1 R
  refine ⟨min (1 - c) (1 - d), lt_min (by linarith) (by linarith), fun t h6 h7 => ?_⟩
  have h8 := h7.trans_le (min_le_left _ _)
  have h9 := h7.trans_le (min_le_right _ _)
  let a : Weight := ⟨1 - t, by linarith, by linarith⟩
  refine ⟨Mix a P R, Mix a Q S, ?_, ?_⟩
  · exact proposition_1_9h h.1.2 _ _ _ (h4 a (by change c < 1 - t; linarith)).1
      (h5 a (by change d < 1 - t; linarith)).2
  · have h10 := claim_9_3_3_mixed_difference a P Q R S
    change (1 - t) • _ + (1 - (1 - t)) • _ = _ at h10
    rwa [sub_sub_cancel] at h10

/-- **`A` is closed** (Gilboa, p. 123): a difference of lotteries outside `A` stays outside `A`
along an initial segment towards every difference of lotteries. -/
theorem claim_9_3_3_A_closed (h : VNMAxioms r) {d e : X →₀ ℝ} (hd : d ∈ DiffAll X)
    (hdA : d ∉ DiffA r) (he : e ∈ DiffAll X) :
    ∃ c > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < c → (1 - t) • d + t • e ∉ DiffA r := by
  have hdB : d ∈ DiffB r := by
    rw [← claim_9_3_3_cover h.1] at hd
    exact hd.resolve_left hdA
  obtain ⟨c, hc, h1⟩ := claim_9_3_3_B_open h hdB he
  exact ⟨c, hc, fun t h2 h3 hA =>
    Set.disjoint_left.mp (claim_9_3_3_disjoint h.2.2) hA (h1 t h2 h3)⟩

/-- **`B` is not open in the space of all functions** (Gilboa, p. 123). The claims on the page hold
relative to the differences of lotteries: every function in `B` has sum zero, so `B` contains no
segment in the direction of a sure outcome. -/
theorem claim_9_3_3_B_not_open_in_space (hB : (DiffB r).Nonempty) : ¬ RayOpen (DiffB r) := by
  intro h
  obtain ⟨d, P, Q, hd, rfl⟩ := hB
  obtain ⟨o, _⟩ := P.support_weights_nonempty
  obtain ⟨e, he, h1⟩ := h _ ⟨P, Q, hd, rfl⟩ (Finsupp.single o 1)
  obtain ⟨R, S, _, h2⟩ := h1 (e / 2) (by linarith) (by linarith)
  have hs (U V : SimpleLottery X) : ((U.weights - V.weights).sum fun _ a => a) = 0 := by
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), U.total, V.total, sub_self]
  have h3 := congrArg (fun v : X →₀ ℝ => v.sum fun _ a => a) h2
  classical
  simp only [hs, Finsupp.smul_single, smul_eq_mul, mul_one] at h3
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hs,
    Finsupp.sum_single_index rfl] at h3
  linarith

/-- The function with its sum subtracted at the outcome `o`; it has sum zero. -/
noncomputable def Centre (o : X) : (X →₀ ℝ) →ₗ[ℝ] (X →₀ ℝ) :=
  LinearMap.id - (Finsupp.lsingle o).comp (Finsupp.lsum ℝ fun _ => LinearMap.id)

/-- The centred function, written out. -/
theorem separation_centre_apply (o : X) (v : X →₀ ℝ) :
    Centre o v = v - Finsupp.single o (v.sum fun _ a => a) := rfl

/-- Differences of lotteries have sum zero and are not changed by centring. -/
theorem separation_centre_diff (o : X) (P Q : SimpleLottery X) :
    Centre o (P.weights - Q.weights) = P.weights - Q.weights := by
  rw [map_sub, separation_centre_apply, separation_centre_apply, P.total, Q.total]
  abel

/-- Every function with sum zero is a positive multiple of a difference of two lotteries. -/
theorem separation_exists_multiple (o : X) (v : X →₀ ℝ) :
    ∃ l > (0 : ℝ), ∃ d ∈ DiffAll X, Centre o v = l • d := by
  classical
  let w := Centre o v
  have hw : (w.sum fun _ a => a) = 0 := by
    change ((v - Finsupp.single o (v.sum fun _ a => a)).sum fun _ a => a) = 0
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, sub_self]
  let p : X →₀ ℝ := w.mapRange (fun a => max a 0) (max_self 0)
  let n : X →₀ ℝ := w.mapRange (fun a => max (-a) 0) (by simp)
  have hpn : p - n = w := by
    ext x
    change max (w x) 0 - max (-w x) 0 = w x
    rcases le_total 0 (w x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hp0 : 0 ≤ p := fun x => le_max_right (w x) 0
  have hn0 : 0 ≤ n := fun x => le_max_right (-w x) 0
  have hsum : (p.sum fun _ a => a) = n.sum fun _ a => a := by
    rw [← hpn, Finsupp.sum_sub_index (fun _ _ _ => rfl)] at hw
    exact sub_eq_zero.mp hw
  let m := p.sum fun _ a => a
  have hm : 0 ≤ m := Finsupp.sum_nonneg fun x _ => hp0 x
  rcases eq_or_lt_of_le hm with h | h
  · have hz (q : X →₀ ℝ) (hq : 0 ≤ q) (hs : (q.sum fun _ a => a) = 0) : q = 0 := by
      ext x
      by_cases hx : x ∈ q.support
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hq x).mp hs x hx
      · exact Finsupp.notMem_support_iff.mp hx
    have hw0 : w = 0 := by
      rw [← hpn, hz p hp0 h.symm, hz n hn0 (hsum.symm.trans h.symm), sub_zero]
    refine ⟨1, one_pos, 0, ⟨PureLottery o, PureLottery o, (sub_self _).symm⟩, ?_⟩
    rw [smul_zero]
    exact hw0
  · let mk (q : X →₀ ℝ) (hq : 0 ≤ q) (hs : (q.sum fun _ a => a) = m) : SimpleLottery X :=
      { weights := m⁻¹ • q
        nonneg := fun x => mul_nonneg (inv_nonneg.mpr hm) (hq x)
        total := by
          rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, hs,
            inv_mul_cancel₀ h.ne'] }
    refine ⟨m, h, m⁻¹ • p - m⁻¹ • n, ⟨mk p hp0 rfl, mk n hn0 hsum.symm, rfl⟩, ?_⟩
    rw [← smul_sub, hpn, smul_inv_smul₀ h.ne']

/-- The cone in the whole space that extends a set of differences. -/
def ConeExt (o : X) (D : Set (X →₀ ℝ)) : Set (X →₀ ℝ) :=
  {v | ∃ l > (0 : ℝ), ∃ d ∈ D, Centre o v = l • d}

/-- The extension of a convex set is convex. -/
theorem separation_coneExt_convex (o : X) {D : Set (X →₀ ℝ)} (hD : Convex ℝ D) :
    Convex ℝ (ConeExt o D) := by
  rw [convex_iff_forall_pos]
  rintro v ⟨l, hl, d, hd, hv⟩ w ⟨m, hm, e, he, hw⟩ a b ha hb _
  have h1 : 0 < a * l + b * m := by positivity
  refine ⟨a * l + b * m, h1, _, hD hd he (a := a * l / (a * l + b * m))
    (b := b * m / (a * l + b * m)) (by positivity) (by positivity) ?_, ?_⟩
  · rw [← add_div, div_self h1.ne']
  · rw [map_add, map_smul, map_smul, hv, hw, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ h1.ne']

/-- The extension of `B` is open along the rays of the whole space. -/
theorem separation_coneExt_rayOpen (h : VNMAxioms r) (o : X) :
    RayOpen (ConeExt o (DiffB r)) := by
  rintro v ⟨l, hl, d, hd, hv⟩ w
  obtain ⟨m, hm, e, he, hw⟩ := separation_exists_multiple o w
  obtain ⟨c, hc, h1⟩ := claim_9_3_3_B_open h hd he
  refine ⟨c * l / m, by positivity, fun t h2 h3 => ?_⟩
  have h4 : 0 < l + t * m := by positivity
  have h5 : t * m / (l + t * m) < c := by
    rw [lt_div_iff₀ hm] at h3
    rw [div_lt_iff₀ h4]
    nlinarith [mul_nonneg hc.le (mul_nonneg h2 hm.le)]
  refine ⟨l + t * m, h4, _, h1 _ (by positivity) h5, ?_⟩
  rw [map_add, map_smul, hv, hw, smul_add, smul_smul, smul_smul, smul_smul,
    mul_div_cancel₀ _ h4.ne', mul_sub, mul_one, mul_div_cancel₀ _ h4.ne', add_sub_cancel_right]

/-- The extensions of `A` and `B` are disjoint. -/
theorem separation_coneExt_disjoint (hi : Independence r) (o : X) :
    Disjoint (ConeExt o (DiffA r)) (ConeExt o (DiffB r)) := by
  rw [Set.disjoint_left]
  rintro v ⟨l, hl, _, ⟨P, Q, h1, rfl⟩, hv⟩ ⟨m, hm, _, ⟨R, S, h2, rfl⟩, hw⟩
  refine h2.2 ((differences_rank hi hl hm fun x => ?_).mp h1)
  have h3 := DFunLike.congr_fun (hv.symm.trans hw) x
  simpa using h3

/-- **Theorem 3, sufficiency by separation** (Gilboa, pp. 122-124), for an arbitrary set of
outcomes: the utility is a linear functional that separates `A` from `B`. The proof uses neither
the other two proofs nor the mixture-space theorem of the Kreps project. -/
theorem theorem_3_separation (h : VNMAxioms r) :
    ∃ u : X → ℝ, Represents (ExpectedUtility u) r := by
  by_cases hB : (DiffB r).Nonempty
  · obtain ⟨_, P₀, Q₀, h0, rfl⟩ := hB
    obtain ⟨o, _⟩ := P₀.support_weights_nonempty
    have hself (d : X →₀ ℝ) (D : Set (X →₀ ℝ)) (hd : d ∈ D) (hall : d ∈ DiffAll X) :
        d ∈ ConeExt o D := by
      obtain ⟨P, Q, rfl⟩ := hall
      exact ⟨1, one_pos, _, hd, by rw [separation_centre_diff, one_smul]⟩
    have hBmem : P₀.weights - Q₀.weights ∈ ConeExt o (DiffB r) :=
      hself _ _ ⟨P₀, Q₀, h0, rfl⟩ ⟨P₀, Q₀, rfl⟩
    have hAmem : (0 : X →₀ ℝ) ∈ ConeExt o (DiffA r) :=
      hself _ _ ⟨P₀, P₀, complete_refl h.1.1 _, (sub_self _).symm⟩ ⟨P₀, P₀, (sub_self _).symm⟩
    obtain ⟨f, c, hfB, hfA⟩ := claim_9_3_3_separation
      (separation_coneExt_convex o (claim_9_3_3_convex_A h.1 h.2.2))
      (separation_coneExt_convex o (claim_9_3_3_convex_B h.1 h.2.2))
      (separation_coneExt_rayOpen h o) (separation_coneExt_disjoint h.2.2 o)
      ⟨0, hAmem⟩ ⟨_, hBmem⟩
    have hc0 : c ≤ 0 := by simpa using hfA 0 hAmem
    have hc : c = 0 := by
      refine le_antisymm hc0 (not_lt.mp fun hneg => ?_)
      let y := f (P₀.weights - Q₀.weights)
      have hy : y < c := hfB _ hBmem
      have hs : 0 < c / (2 * y) := div_pos_of_neg_of_neg hneg (by linarith)
      obtain ⟨l, hl, d, hd, he⟩ := hBmem
      have h1 := hfB ((c / (2 * y)) • (P₀.weights - Q₀.weights))
        ⟨c / (2 * y) * l, mul_pos hs hl, d, hd, by rw [map_smul, he, smul_smul]⟩
      rw [map_smul, smul_eq_mul] at h1
      change c / (2 * y) * y < c at h1
      have hy0 : y ≠ 0 := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff_of_neg (by linarith)] at h1
      nlinarith [mul_pos_of_neg_of_neg hneg (hy.trans hneg)]
    have hEU (P : SimpleLottery X) :
        ExpectedUtility (fun x => f (Finsupp.single x 1)) P = f P.weights := by
      conv_rhs => rw [← Finsupp.sum_single P.weights]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change P.weights x * f (Finsupp.single x 1) = _
      rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    refine ⟨fun x => f (Finsupp.single x 1), fun P Q => ?_⟩
    rw [hEU, hEU, ← sub_nonneg, ← map_sub]
    constructor
    · intro h1
      have h2 := hfA _ (hself _ _ ⟨P, Q, h1, rfl⟩ ⟨P, Q, rfl⟩)
      rwa [hc] at h2
    · intro h1
      by_contra hn
      have h2 := hfB _ (hself _ _ ⟨P, Q, (proposition_1_9a h.1.1 _ _).mpr hn, rfl⟩ ⟨P, Q, rfl⟩)
      linarith
  · refine ⟨fun _ => 0, fun P Q => iff_of_true ?_ (by simp [ExpectedUtility])⟩
    by_contra hn
    exact hB ⟨_, P, Q, (proposition_1_9a h.1.1 _ _).mpr hn, rfl⟩

/-- **Affinity of the utility gives the expected-utility formula** (Gilboa, pp. 123-124): a
function of lotteries that is affine in mixtures is the expectation of its values at the sure
outcomes. -/
theorem claim_9_3_3_affine_expected_utility {U : SimpleLottery X → ℝ}
    (hU : ∀ (a : Weight) P R, U (Mix a P R) = a.val * U P + (1 - a.val) * U R)
    (P : SimpleLottery X) : U P = ∑ᶠ x, P.weights x * U (PureLottery x) := by
  rw [← expectedUtility_eq_finsum]
  exact affineInMix_eq_expectedUtility hU P

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# De Finetti's theorem: subjective probability from bets

Gilboa, Sections 10.2 and 10.3, pp. 128-132. The axioms D1-D5 on bets, Theorem 4 with the
book's proof, and each step of that proof: the sets `A` and `B`, midpoints, binary rationals,
the segment, separation, and the threshold zero. The steps that use only D1-D3 are proved for
bets in any real topological vector space; `BetsInfinite` uses this for infinitely many states.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty

/-- **Axiom D2**, continuity (Gilboa, p. 129): the bets strictly worse and those strictly better
than a given one form open sets. -/
def BetContinuity {V : Type*} [TopologicalSpace V] (r : V → V → Prop) : Prop :=
  ∀ x, IsOpen {y | Strict r x y} ∧ IsOpen {y | Strict r y x}

/-- **Axiom D3**, additivity (Gilboa, p. 129). -/
def Additivity {V : Type*} [Add V] (r : V → V → Prop) : Prop :=
  ∀ x y z, r x y ↔ r (x + z) (y + z)

/-- **Axiom D4**, monotonicity (Gilboa, p. 129): a bet that pays at least as much in every state
is at least as good. -/
def BetMonotonicity {S : Type*} (r : (S → ℝ) → (S → ℝ) → Prop) : Prop :=
  ∀ x y, (∀ i, y i ≤ x i) → r x y

/-- **Axiom D5**, non-triviality (Gilboa, p. 129). -/
def BetNontriviality {V : Type*} (r : V → V → Prop) : Prop := ∃ x y, Strict r x y

/-- The probability vectors on `n` states (Gilboa, p. 130). -/
def ProbVector (n : ℕ) : Set (Fin n → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- **Axioms D1-D5** (Gilboa, p. 129) for bets on `n` states. -/
def DeFinettiAxioms {n : ℕ} (r : (Fin n → ℝ) → (Fin n → ℝ) → Prop) : Prop :=
  Rational r ∧ BetContinuity r ∧ Additivity r ∧ BetMonotonicity r ∧ BetNontriviality r

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r : V → V → Prop}

omit [Module ℝ V] in
/-- **Reduction to zero** (Gilboa, p. 130): `x` is at least as good as `y` if and only if `x - y`
is at least as good as the zero bet. -/
theorem claim_10_3_reduction (h3 : Additivity r) (x y : V) : r x y ↔ r (x - y) 0 := by
  rw [h3 x y (-y), add_neg_cancel, sub_eq_add_neg]

/-- **Midpoints** (Gilboa, p. 131). If `x` is at least as good as `y`, the midpoint lies between
them in the preference. Only D1 and D3 are used. -/
theorem claim_10_3_midpoint (h1 : Rational r) (h3 : Additivity r) {x y : V} (hxy : r x y) :
    r x ((1 / 2 : ℝ) • (x + y)) ∧ r ((1 / 2 : ℝ) • (x + y)) y := by
  let z := (1 / 2 : ℝ) • (x + y)
  let d := (1 / 2 : ℝ) • (y - x)
  have hx : x + d = z := by simp only [d, z]; module
  have hz : z + d = y := by simp only [d, z]; module
  have key : r x z ↔ r z y := by
    have h := h3 x z d
    rwa [hx, hz] at h
  have hxz : r x z := by
    by_contra hn
    have h4 := (h1.1 x z).resolve_left hn
    have h5 := (h1.1 z y).resolve_left fun h => hn (key.mpr h)
    exact hn (key.mpr (h1.2 _ _ _ h4 hxy))
  exact ⟨hxz, key.mp hxz⟩

/-- **Binary rational weights** (Gilboa, p. 131), by induction from the midpoint claim. -/
theorem claim_10_3_dyadic (h1 : Rational r) (h3 : Additivity r) {x y : V} (hxy : r x y) (i : ℕ) :
    ∀ k : ℕ, k ≤ 2 ^ i →
      r x (((k : ℝ) / 2 ^ i) • x + (1 - (k : ℝ) / 2 ^ i) • y) ∧
        r (((k : ℝ) / 2 ^ i) • x + (1 - (k : ℝ) / 2 ^ i) • y) y := by
  induction i with
  | zero =>
    intro k hk
    rw [pow_zero] at hk
    interval_cases k
    · simpa using ⟨hxy, complete_refl h1.1 y⟩
    · simpa using ⟨complete_refl h1.1 x, hxy⟩
  | succ i ih =>
    intro k hk
    by_cases h : k ≤ 2 ^ i
    · obtain ⟨h4, h5⟩ := ih k h
      obtain ⟨h6, h7⟩ := claim_10_3_midpoint h1 h3 h5
      have he : ((k : ℝ) / 2 ^ (i + 1)) • x + (1 - (k : ℝ) / 2 ^ (i + 1)) • y =
          (1 / 2 : ℝ) • (((k : ℝ) / 2 ^ i) • x + (1 - (k : ℝ) / 2 ^ i) • y + y) := by
        rw [pow_succ, ← div_div]
        module
      rw [he]
      exact ⟨h1.2 _ _ _ h4 h6, h7⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp h).le
      have hm : m ≤ 2 ^ i := by
        rw [pow_succ] at hk
        omega
      obtain ⟨h4, h5⟩ := ih m hm
      obtain ⟨h6, h7⟩ := claim_10_3_midpoint h1 h3 h4
      have he : (((2 ^ i + m : ℕ) : ℝ) / 2 ^ (i + 1)) • x +
          (1 - ((2 ^ i + m : ℕ) : ℝ) / 2 ^ (i + 1)) • y =
          (1 / 2 : ℝ) • (x + (((m : ℝ) / 2 ^ i) • x + (1 - (m : ℝ) / 2 ^ i) • y)) := by
        have h8 : ((2 ^ i + m : ℕ) : ℝ) / 2 ^ (i + 1) = 1 / 2 + (m : ℝ) / 2 ^ i / 2 := by
          push_cast
          rw [pow_succ]
          field_simp
        rw [h8]
        module
      rw [he]
      exact ⟨h6, h1.2 _ _ _ h7 h5⟩

/-- Binary rationals are dense in the unit interval. -/
theorem bets_exists_dyadic {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : ∃ i k : ℕ, k ≤ 2 ^ i ∧ (k : ℝ) / 2 ^ i ∈ U := by
  obtain ⟨e, he, h2⟩ := Metric.isOpen_iff.mp hU t ht
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1 / 2 : ℝ) < 1)
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  have h3 := Nat.floor_le (mul_nonneg h0 hp.le)
  have h4 := Nat.lt_floor_add_one (t * 2 ^ i)
  refine ⟨i, ⌊t * 2 ^ i⌋₊, ?_, h2 ?_⟩
  · have h5 : (⌊t * 2 ^ i⌋₊ : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h5
  · have h5 : (⌊t * 2 ^ i⌋₊ : ℝ) / 2 ^ i ≤ t := (div_le_iff₀ hp).mpr h3
    have h6 : t - 1 / 2 ^ i < (⌊t * 2 ^ i⌋₊ : ℝ) / 2 ^ i := by
      rw [lt_div_iff₀ hp, sub_mul, one_div_mul_cancel hp.ne']
      linarith
    rw [one_div_pow] at hi
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- **The whole segment** (Gilboa, p. 131). If `x` is at least as good as `y`, every point of the
segment lies between them in the preference: by continuity from the binary rationals. -/
theorem claim_10_3_segment (h1 : Rational r) (h2 : BetContinuity r) (h3 : Additivity r) {x y : V}
    (hxy : r x y) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1) :
    r x (t • x + (1 - t) • y) ∧ r (t • x + (1 - t) • y) y := by
  have hc : Continuous fun s : ℝ => s • x + (1 - s) • y := by fun_prop
  constructor
  · by_contra hn
    obtain ⟨i, k, hk, h4⟩ := bets_exists_dyadic ((h2 x).2.preimage hc)
      (show t ∈ _ from (proposition_1_9a h1.1 _ _).mpr hn) h0 ht
    exact h4.2 (claim_10_3_dyadic h1 h3 hxy i k hk).1
  · by_contra hn
    obtain ⟨i, k, hk, h4⟩ := bets_exists_dyadic ((h2 y).1.preimage hc)
      (show t ∈ _ from (proposition_1_9a h1.1 _ _).mpr hn) h0 ht
    exact h4.2 (claim_10_3_dyadic h1 h3 hxy i k hk).2

/-- The set `A` of bets at least as good as the zero bet (Gilboa, p. 130). -/
def BetA (r : V → V → Prop) : Set V := {x | r x 0}

/-- The set `B` of bets strictly worse than the zero bet (Gilboa, p. 130). -/
def BetB (r : V → V → Prop) : Set V := {x | Strict r 0 x}

omit [Module ℝ V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- **The sets `A` and `B`** (Gilboa, p. 131) are complementary; `A` is closed, `B` is open. -/
theorem claim_10_3_A_B (h1 : Rational r) (h2 : BetContinuity r) :
    BetA r ∩ BetB r = ∅ ∧ BetA r ∪ BetB r = Set.univ ∧ IsClosed (BetA r) ∧ IsOpen (BetB r) := by
  have hc : (BetA r)ᶜ = BetB r := by
    ext x
    exact (proposition_1_9a h1.1 0 x).symm
  refine ⟨?_, ?_, ?_, (h2 0).1⟩
  · rw [← hc]
    exact Set.inter_compl_self _
  · rw [← hc]
    exact Set.union_compl_self _
  · rw [← isOpen_compl_iff, hc]
    exact (h2 0).1

/-- **`A` and `B` are convex** (Gilboa, p. 131). -/
theorem claim_10_3_convex (h1 : Rational r) (h2 : BetContinuity r) (h3 : Additivity r) :
    Convex ℝ (BetA r) ∧ Convex ℝ (BetB r) := by
  constructor
  · intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    rcases h1.1 x y with h | h
    · exact h1.2 _ _ _ (claim_10_3_segment h1 h2 h3 h ha (by linarith)).2 hy
    · have h4 := (claim_10_3_segment h1 h2 h3 h hb (by linarith)).2
      rw [sub_sub_cancel, add_comm] at h4
      exact h1.2 _ _ _ h4 hx
  · intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    rcases h1.1 x y with h | h
    · exact strict_weak_trans h1.2 hx (claim_10_3_segment h1 h2 h3 h ha (by linarith)).1
    · have h4 := (claim_10_3_segment h1 h2 h3 h hb (by linarith)).1
      rw [sub_sub_cancel, add_comm] at h4
      exact strict_weak_trans h1.2 hy h4

/-- **Separation** (Gilboa, p. 131). Some continuous linear function `f` and some number `c`
satisfy: `x ∈ A` if and only if `f x ≥ c`, and `x ∈ B` if and only if `f x < c`. -/
theorem claim_10_3_separation (h1 : Rational r) (h2 : BetContinuity r) (h3 : Additivity r) :
    ∃ (f : StrongDual ℝ V) (c : ℝ), (∀ x, x ∈ BetA r ↔ c ≤ f x) ∧ ∀ x, x ∈ BetB r ↔ f x < c := by
  obtain ⟨hd, hu, _, ho⟩ := claim_10_3_A_B h1 h2
  obtain ⟨hA, hB⟩ := claim_10_3_convex h1 h2 h3
  obtain ⟨f, c, h4, h5⟩ := geometric_hahn_banach_open hB ho hA
    (Set.disjoint_iff_inter_eq_empty.mpr (by rwa [Set.inter_comm]))
  have hall (x : V) : x ∈ BetA r ∨ x ∈ BetB r := by
    have : x ∈ BetA r ∪ BetB r := hu ▸ Set.mem_univ x
    exact this
  refine ⟨f, c, fun x => ⟨h5 x, fun h => ?_⟩, fun x => ⟨h4 x, fun h => ?_⟩⟩
  · exact (hall x).resolve_right fun h6 => absurd (h4 x h6) (not_lt.mpr h)
  · exact (hall x).resolve_left fun h6 => absurd (h5 x h6) (not_le.mpr h)

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- Doubling a bet that is at least as good as zero keeps it so, by additivity. -/
theorem claim_10_3_doubling (h1 : Rational r) (h3 : Additivity r) {x : V} (hx : r x 0) :
    r ((2 : ℝ) • x) 0 := by
  have h4 := (h3 x 0 x).mp hx
  rw [zero_add, ← two_smul ℝ x] at h4
  exact h1.2 _ _ _ h4 hx

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- **The threshold is zero** (Gilboa, p. 131). If a non-zero linear function describes `A` with
threshold `c`, then `c = 0`: otherwise a bet with value `3c/4` would be in `A` and its double
would not. -/
theorem claim_10_3_threshold_zero (h1 : Rational r) (h3 : Additivity r) (f : V →ₗ[ℝ] ℝ) {c : ℝ}
    (hf : f ≠ 0) (hA : ∀ x, x ∈ BetA r ↔ c ≤ f x) : c = 0 := by
  have h0 : c ≤ 0 := by simpa using (hA 0).mp (complete_refl h1.1 0)
  refine le_antisymm h0 (not_lt.mp fun hneg => ?_)
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hn
    exact hf (LinearMap.ext fun v => not_not.mp fun h => hn ⟨v, h⟩)
  let x := (3 * c / 4 / f v) • v
  have hx : f x = 3 * c / 4 := by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have h4 : x ∈ BetA r := (hA x).mpr (by rw [hx]; linarith)
  have h5 := (hA _).mp (claim_10_3_doubling h1 h3 h4)
  rw [map_smul, hx, smul_eq_mul] at h5
  linarith

/-- **D1-D3 and linear representation** (Gilboa, p. 130), for bets in any real topological vector
space: D1-D3 hold if and only if a continuous linear function represents the preference. -/
theorem claim_10_3_linear :
    (Rational r ∧ BetContinuity r ∧ Additivity r) ↔
      ∃ f : StrongDual ℝ V, ∀ x y, r x y ↔ f y ≤ f x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hB : (BetB r).Nonempty
    · obtain ⟨f, c, h4, h5⟩ := claim_10_3_separation h1 h2 h3
      have hf : (f : V →ₗ[ℝ] ℝ) ≠ 0 := by
        intro h
        obtain ⟨b, hb⟩ := hB
        have hz (x : V) : f x = 0 := DFunLike.congr_fun h x
        have h6 := (h5 b).mp hb
        have h7 := (h4 0).mp (complete_refl h1.1 0)
        rw [hz] at h6 h7
        linarith
      have hc : c = 0 := claim_10_3_threshold_zero h1 h3 (f : V →ₗ[ℝ] ℝ) hf h4
      refine ⟨f, fun x y => ?_⟩
      rw [claim_10_3_reduction h3, ← sub_nonneg, ← map_sub, ← hc]
      exact h4 (x - y)
    · refine ⟨0, fun x y => iff_of_true ?_ le_rfl⟩
      rw [claim_10_3_reduction h3]
      by_contra hn
      exact hB ⟨_, (proposition_1_9a h1.1 _ _).mpr hn⟩
  · rintro ⟨f, hf⟩
    have hs (x y : V) : Strict r x y ↔ f y < f x := by
      rw [Strict, hf, hf, not_le]
      exact ⟨And.right, fun h => ⟨h.le, h⟩⟩
    refine ⟨⟨fun x y => ?_, fun x y z => ?_⟩, fun x => ?_, fun x y z => ?_⟩
    · rw [hf, hf]
      exact le_total _ _
    · rw [hf, hf, hf]
      exact fun h4 h5 => h5.trans h4
    · simp only [hs]
      exact ⟨isOpen_lt f.continuous continuous_const, isOpen_lt continuous_const f.continuous⟩
    · rw [hf, hf, map_add, map_add, add_le_add_iff_right]

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- Two linear functions that represent the same preference are positive multiples of each other. -/
theorem claim_10_3_linear_unique {f g : V →ₗ[ℝ] ℝ} (hf : ∀ x y, r x y ↔ f y ≤ f x)
    (hg : ∀ x y, r x y ↔ g y ≤ g x) : ∃ a > (0 : ℝ), ∀ x, g x = a * f x := by
  have hfg (x y : V) : f y ≤ f x ↔ g y ≤ g x := (hf x y).symm.trans (hg x y)
  have hz (x : V) (hx : f x = 0) : g x = 0 := by
    have h1 := (hfg x 0).mp (by rw [hx, map_zero])
    have h2 := (hfg 0 x).mp (by rw [hx, map_zero])
    rw [map_zero] at h1 h2
    exact le_antisymm h2 h1
  by_cases h0 : ∃ v, f v ≠ 0
  · obtain ⟨v, hv⟩ := h0
    let e := (f v)⁻¹ • v
    have he : f e = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
    have h1 : 0 < g e := by
      have h2 := (hfg 0 e).not.mp (by rw [he, map_zero]; norm_num)
      rw [map_zero, not_le] at h2
      exact h2
    refine ⟨g e, h1, fun x => ?_⟩
    have h2 := hz (x - f x • e) (by rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
    rw [h2, mul_comm]
  · refine ⟨1, one_pos, fun x => ?_⟩
    have h1 : f x = 0 := not_not.mp fun h => h0 ⟨x, h⟩
    rw [hz x h1, h1, mul_zero]

variable {n : ℕ} {s : (Fin n → ℝ) → (Fin n → ℝ) → Prop}

/-- The linear function on bets with coefficients `p`. -/
def BetValue (p : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, p i * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The value of the bet that pays one unit in state `i` is `p i`. -/
theorem bets_value_single (p : Fin n → ℝ) (i : Fin n) : BetValue p (Pi.single i 1) = p i := by
  change ∑ j, p j * (Pi.single i 1 : Fin n → ℝ) j = p i
  simp [Pi.single_apply]

/-- **D1-D3 for bets on `n` states** (Gilboa, p. 130): they hold if and only if there is a vector
`p` with `x ≽ y` exactly when `p x ≥ p y`. The coefficient `p i` is the value of the `i`-th unit
vector. -/
theorem claim_10_3_vector : (Rational s ∧ BetContinuity s ∧ Additivity s) ↔
    ∃ p : Fin n → ℝ, ∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i := by
  rw [claim_10_3_linear]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f (Pi.single i 1), fun x y => ?_⟩
    have h (x : Fin n → ℝ) : f x = ∑ i, f (Pi.single i 1) * x i := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (x i) : Fin n → ℝ) = x i • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    rw [hf, h x, h y]
  · rintro ⟨p, hp⟩
    exact ⟨LinearMap.toContinuousLinearMap (BetValue p), hp⟩

/-- **Monotonicity means non-negative coefficients** (Gilboa, p. 132). -/
theorem claim_10_3_monotone_iff {p : Fin n → ℝ}
    (hp : ∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) :
    BetMonotonicity s ↔ ∀ i, 0 ≤ p i := by
  constructor
  · intro h i
    have h1 := (hp (Pi.single i 1) 0).mp (h _ _ fun j => by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj])
    have h2 := bets_value_single p i
    change ∑ j, p j * (Pi.single i 1 : Fin n → ℝ) j = p i at h2
    rw [h2] at h1
    simpa using h1
  · intro h x y hxy
    exact (hp x y).mpr (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (h i))

/-- **Non-triviality means a non-zero vector** (Gilboa, p. 132). -/
theorem claim_10_3_nontrivial_iff {p : Fin n → ℝ}
    (hp : ∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) : BetNontriviality s ↔ p ≠ 0 := by
  constructor
  · rintro ⟨x, y, _, h⟩ rfl
    exact h ((hp y x).mpr (by simp))
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have h1 : ∑ j, p j * (p i • Pi.single i 1 : Fin n → ℝ) j = p i * p i := by
      have h2 := map_smul (BetValue p) (p i) (Pi.single i 1)
      rw [bets_value_single] at h2
      exact h2
    have h3 : 0 < p i * p i := mul_self_pos.mpr hi
    refine ⟨p i • Pi.single i 1, 0, (hp _ _).mpr ?_, fun h4 => ?_⟩
    · rw [h1]
      simpa using h3.le
    · have h5 := (hp _ _).mp h4
      rw [h1] at h5
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h5
      linarith

/-- For non-negative coefficients, a non-zero vector is one with a positive sum (Gilboa, p. 132). -/
theorem claim_10_3_positive_sum {p : Fin n → ℝ} (h : ∀ i, 0 ≤ p i) : p ≠ 0 ↔ 0 < ∑ i, p i := by
  rw [Finset.sum_pos_iff_of_nonneg fun i _ => h i, Function.ne_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h i) (Ne.symm hi)⟩
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi.ne'⟩

/-- **Theorem 4** (de Finetti; Gilboa, p. 130). A relation on the bets on `n` states satisfies
D1-D5 if and only if there is a probability vector `p` such that bets are ranked by their
expected payoff `p x`. -/
theorem theorem_4 (s : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :
    DeFinettiAxioms s ↔
      ∃ p ∈ ProbVector n, ∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨q, hq⟩ := claim_10_3_vector.mp ⟨h1, h2, h3⟩
    have h6 := (claim_10_3_monotone_iff hq).mp h4
    have h7 := (claim_10_3_positive_sum h6).mp ((claim_10_3_nontrivial_iff hq).mp h5)
    refine ⟨fun i => q i / ∑ j, q j, ⟨fun i => div_nonneg (h6 i) h7.le, ?_⟩, fun x y => ?_⟩
    · rw [← Finset.sum_div, div_self h7.ne']
    · have h (x : Fin n → ℝ) : ∑ i, q i / (∑ j, q j) * x i = (∑ i, q i * x i) / ∑ j, q j := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
      rw [hq, h x, h y, ge_iff_le, ge_iff_le, div_le_div_iff_of_pos_right h7]
  · rintro ⟨p, hp, hs⟩
    obtain ⟨h1, h2, h3⟩ := claim_10_3_vector.mpr ⟨p, hs⟩
    refine ⟨h1, h2, h3, (claim_10_3_monotone_iff hs).mpr hp.1,
      (claim_10_3_nontrivial_iff hs).mpr ((claim_10_3_positive_sum hp.1).mpr ?_)⟩
    rw [hp.2]
    exact one_pos

/-- **Theorem 4, uniqueness** (Gilboa, p. 130). The probability vector is unique. -/
theorem theorem_4_unique {p q : Fin n → ℝ} (hp : p ∈ ProbVector n)
    (hq : q ∈ ProbVector n)
    (h1 : ∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i)
    (h2 : ∀ x y, s x y ↔ ∑ i, q i * x i ≥ ∑ i, q i * y i) : p = q := by
  obtain ⟨a, _, h⟩ := claim_10_3_linear_unique (f := BetValue p) (g := BetValue q) h1 h2
  have h3 (i : Fin n) : q i = a * p i := by
    have h4 := h (Pi.single i 1)
    rwa [bets_value_single, bets_value_single] at h4
  have h5 : a = 1 := by
    have h6 := hq.2
    rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum, hp.2, mul_one] at h6
    exact h6
  funext i
  rw [h3 i, h5, one_mul]

/-- **Without D5** (Gilboa, p. 130). If D1-D4 hold and D5 fails, the representation still holds, and
the zero vector is the only one that represents the preference. -/
theorem claim_10_2_without_nontriviality (h1 : Rational s) (h2 : BetContinuity s)
    (h3 : Additivity s) (h5 : ¬ BetNontriviality s) (p : Fin n → ℝ) :
    (∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) ↔ p = 0 := by
  have h (q : Fin n → ℝ) (hq : ∀ x y, s x y ↔ ∑ i, q i * x i ≥ ∑ i, q i * y i) : q = 0 :=
    not_not.mp fun hn => h5 ((claim_10_3_nontrivial_iff hq).mpr hn)
  refine ⟨h p, ?_⟩
  rintro rfl
  obtain ⟨q, hq⟩ := claim_10_3_vector.mp ⟨h1, h2, h3⟩
  rwa [h q hq] at hq

/-- The axioms D1-D5 hold for the expected payoff with two equally likely states. -/
theorem deFinettiAxioms_instance :
    DeFinettiAxioms fun x y : Fin 2 → ℝ => ∑ i, (1 / 2 : ℝ) * x i ≥ ∑ i, (1 / 2 : ℝ) * y i :=
  (theorem_4 _).mpr ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by norm_num⟩, fun _ _ => Iff.rfl⟩

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Additivity, elicitation of probabilities, and the roulette wheel

Gilboa, pp. 129 and 132-133. Two equally likely states: additivity forces risk neutrality, while
indifference between the two unit bets does not. The probabilities can be read off simple
comparisons. If a bet pays in slots of an objective roulette wheel, expected utility satisfies
the additivity axiom.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty

/-- **The example for D3** (Gilboa, p. 129). With two states, additivity and the indifference
between `(1, -1)` and `(-1, 1)` imply that `(2, -2)` is indifferent to `(0, 0)`. -/
theorem claim_10_2_additivity_example {r : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop} (h3 : Additivity r)
    (h : Indifferent r ![1, -1] ![-1, 1]) : Indifferent r ![2, -2] ![0, 0] := by
  have h1 : (![1, -1] : Fin 2 → ℝ) + ![1, -1] = ![2, -2] := by
    ext i
    fin_cases i <;> simp <;> norm_num
  have h2 : (![-1, 1] : Fin 2 → ℝ) + ![1, -1] = ![0, 0] := by
    ext i
    fin_cases i <;> simp
  have h4 := (h3 ![1, -1] ![-1, 1] ![1, -1]).mp h.1
  have h5 := (h3 ![-1, 1] ![1, -1] ![1, -1]).mp h.2
  rw [h1, h2] at h4 h5
  exact ⟨h4, h5⟩

/-- Preference over bets on `n` states by expected utility with probabilities `p`. -/
def ExpectedUtilityBets {n : ℕ} (p : Fin n → ℝ) (u : ℝ → ℝ) (x y : Fin n → ℝ) : Prop :=
  ∑ i, p i * u (y i) ≤ ∑ i, p i * u (x i)

/-- **The indifference is compatible with every attitude to risk** (Gilboa, p. 129). An expected
utility maximizer with `u 1 ≠ u (-1)` is indifferent between `(1, -1)` and `(-1, 1)` if and only if
the two states are equally likely. -/
theorem claim_10_2_equally_likely {p : Fin 2 → ℝ} {u : ℝ → ℝ} (hu : u 1 ≠ u (-1)) :
    Indifferent (ExpectedUtilityBets p u) ![1, -1] ![-1, 1] ↔ p 0 = p 1 := by
  simp only [Indifferent, ExpectedUtilityBets, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (p 0 - p 1) * (u 1 - u (-1)) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · exact absurd (by linarith) hu
  · intro h
    rw [h]
    constructor <;> linarith

/-- For equally likely states the indifference holds for every utility function. -/
theorem claim_10_2_any_utility (u : ℝ → ℝ) (q : ℝ) :
    Indifferent (ExpectedUtilityBets (fun _ : Fin 2 => q) u) ![1, -1] ![-1, 1] := by
  simp only [Indifferent, ExpectedUtilityBets, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor <;> linarith

/-- **Risk aversion violates additivity** (Gilboa, pp. 129 and 132). With two equally likely states
and a strictly concave utility, `(0, 0)` is strictly better than `(2, -2)`, so D3 fails. Hence
the theory can be refuted. -/
theorem claim_10_2_risk_averse_violates {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ Set.univ u) :
    Rational (ExpectedUtilityBets (fun _ : Fin 2 => 1 / 2) u) ∧
      Strict (ExpectedUtilityBets (fun _ : Fin 2 => 1 / 2) u) ![0, 0] ![2, -2] ∧
      ¬ Additivity (ExpectedUtilityBets (fun _ : Fin 2 => 1 / 2) u) := by
  have h1 : Strict (ExpectedUtilityBets (fun _ : Fin 2 => 1 / 2) u) ![0, 0] ![2, -2] := by
    have h2 := hu.2 (Set.mem_univ 2) (Set.mem_univ (-2)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    norm_num at h2
    simp only [Strict, ExpectedUtilityBets, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor
    · linarith
    · intro h3
      linarith
  exact ⟨⟨fun x y => le_total _ _, fun x y z h2 h3 => h3.trans h2⟩, h1,
    fun h3 => h1.2 (claim_10_2_additivity_example h3 (claim_10_2_any_utility u _)).1⟩

/-- A strictly concave utility exists, so the previous statement is not empty. -/
theorem claim_10_2_risk_averse_instance : StrictConcaveOn ℝ Set.univ fun x : ℝ => -x ^ 2 := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  have h : 0 < a * (1 - a) * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (by positivity [sub_ne_zero.mpr hxy])
  nlinarith

/-- A sum of bets each at least as good as `y` is at least as good as the multiple of `y`. -/
theorem bets_sum_rank {V ι : Type*} [AddCommGroup V] {r : V → V → Prop} (h1 : Rational r)
    (h3 : Additivity r) (F : Finset ι) (x y : ι → V) (h : ∀ i, r (x i) (y i)) :
    r (∑ i ∈ F, x i) (∑ i ∈ F, y i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact complete_refl h1.1 _
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h4 := (h3 _ _ (∑ i ∈ F, x i)).mp (h a)
    have h5 := (h3 _ _ (y a)).mp ih
    rw [add_comm _ (y a), add_comm _ (y a)] at h5
    exact h1.2 _ _ _ h4 h5

/-- A positive multiple of a bet is at least as good as zero only if the bet is. -/
theorem bets_nsmul_cancel {V : Type*} [AddCommGroup V] {r : V → V → Prop} (h1 : Rational r)
    (h3 : Additivity r) {m : ℕ} (hm : 0 < m) {x : V} (h : r (m • x) 0) : r x 0 := by
  by_contra hn
  have h0 : r 0 x := (h1.1 x 0).resolve_left hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h4 : r 0 (k • x) := by
    have h5 := bets_sum_rank h1 h3 (Finset.range k) (fun _ => (0 : V)) (fun _ => x) fun _ => h0
    simpa using h5
  have h6 := (h3 0 (k • x) x).mp h4
  rw [zero_add, ← succ_nsmul] at h6
  exact hn (h1.2 _ _ _ h6 h)

/-- **Symmetry and additivity give the expectation** (Gilboa, p. 129). If a bet on `n + 1` states is
indifferent to every rearrangement of its payoffs over the states, then D1 and D3 make it
indifferent to the sure payment of its average. -/
theorem claim_10_2_symmetric_expectation {n : ℕ}
    {r : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → Prop} (h1 : Rational r) (h3 : Additivity r)
    (x : Fin (n + 1) → ℝ) (h : ∀ e : Equiv.Perm (Fin (n + 1)), Indifferent r x (x ∘ e)) :
    Indifferent r x fun _ => (∑ i, x i) / (n + 1) := by
  let c : Fin (n + 1) → ℝ := fun _ => (∑ i, x i) / (n + 1)
  let rot (k : Fin (n + 1)) : Fin (n + 1) → ℝ := x ∘ Equiv.addRight k
  have hsum : ∑ k, rot k = (n + 1) • c := by
    ext i
    rw [Finset.sum_apply]
    change ∑ k, x (i + k) = _
    rw [Fintype.sum_equiv (Equiv.addLeft i) (fun k => x (i + k)) x fun _ => rfl]
    simp only [c, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hx : ∑ _k : Fin (n + 1), x = (n + 1) • x := by simp
  have h4 := bets_sum_rank h1 h3 Finset.univ (fun _ => x) rot fun k => (h _).1
  have h5 := bets_sum_rank h1 h3 Finset.univ rot (fun _ => x) fun k => (h _).2
  rw [hsum, hx] at h4 h5
  constructor
  · rw [claim_10_3_reduction h3] at h4 ⊢
    rw [← smul_sub] at h4
    exact bets_nsmul_cancel h1 h3 n.succ_pos h4
  · rw [claim_10_3_reduction h3] at h5 ⊢
    rw [← smul_sub] at h5
    exact bets_nsmul_cancel h1 h3 n.succ_pos h5

variable {n : ℕ} {r : (Fin n → ℝ) → (Fin n → ℝ) → Prop} {p : Fin n → ℝ}

/-- **Eliciting odds** (Gilboa, pp. 132-133). If the bet that pays `a` in state `i` and costs one
unit in state `j` is indifferent to the zero bet, then `p j = a * p i`. -/
theorem claim_10_4_odds (hp : ∀ x y, r x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) {i j : Fin n}
    (a : ℝ) (h : Indifferent r (a • Pi.single i 1 - Pi.single j 1) 0) : p j = a * p i := by
  have h1 : BetValue p (a • Pi.single i 1 - Pi.single j 1) = BetValue p 0 :=
    le_antisymm ((hp _ _).mp h.2) ((hp _ _).mp h.1)
  rw [map_sub, map_smul, bets_value_single, bets_value_single, map_zero, smul_eq_mul] at h1
  linarith

/-- **Every bet has one certainty equivalent**, its expected payoff. -/
theorem claim_10_4_certainty_equivalent (h0 : p ∈ ProbVector n)
    (hp : ∀ x y, r x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) (x : Fin n → ℝ) (b : ℝ) :
    Indifferent r x (fun _ => b) ↔ b = ∑ i, p i * x i := by
  have h1 : ∑ i, p i * b = b := by rw [← Finset.sum_mul, h0.2, one_mul]
  rw [Indifferent, hp, hp, h1]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- **Eliciting a probability** (Gilboa, pp. 132-133). The certainty equivalent of the bet that pays
one unit in state `i` is `p i`. -/
theorem claim_10_4_elicit_probability (h0 : p ∈ ProbVector n)
    (hp : ∀ x y, r x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) (i : Fin n) (b : ℝ) :
    Indifferent r (Pi.single i 1) (fun _ => b) ↔ b = p i := by
  rw [claim_10_4_certainty_equivalent h0 hp]
  have h1 := bets_value_single p i
  change ∑ j, p j * (Pi.single i 1 : Fin n → ℝ) j = p i at h1
  rw [h1]

/-- The lottery that wins (outcome `true`) with probability `k / 37`: the bettor holds `k` slots of
a fair roulette wheel (Gilboa, p. 133). -/
noncomputable def RouletteLottery (k : Fin 38) : SimpleLottery Bool :=
  Mix ⟨(k : ℝ) / 37, by positivity, by
    rw [div_le_one (by norm_num)]
    exact_mod_cast Nat.le_of_lt_succ k.isLt⟩ (PureLottery true) (PureLottery false)

/-- The subjective expected utility of a bet that pays in slots of the wheel. -/
noncomputable def RouletteValue (p : Fin n → ℝ) (u : Bool → ℝ) (x : Fin n → Fin 38) : ℝ :=
  ∑ i, p i * ExpectedUtility u (RouletteLottery (x i))

/-- The expected utility of a bet in slots is affine in the expected number of slots. -/
theorem claim_10_4_roulette_affine (h0 : p ∈ ProbVector n) (u : Bool → ℝ)
    (x : Fin n → Fin 38) : RouletteValue p u x =
      u false + (u true - u false) / 37 * ∑ i, p i * ((x i : ℕ) : ℝ) := by
  have h1 (i : Fin n) : p i * ExpectedUtility u (RouletteLottery (x i)) =
      p i * u false + (u true - u false) / 37 * (p i * ((x i : ℕ) : ℝ)) := by
    rw [RouletteLottery, expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]
    ring
  rw [RouletteValue, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib,
    ← Finset.sum_mul, h0.2, one_mul, ← Finset.mul_sum]

/-- **The defence of additivity by objective probabilities** (Gilboa, p. 133). If bets pay in slots
of a fair roulette wheel, an expected utility maximizer satisfies additivity: adding the same
slots to two bets does not change their ranking, as long as the wheel has enough slots. -/
theorem claim_10_4_roulette_additive (h0 : p ∈ ProbVector n) (u : Bool → ℝ)
    (x y z x' y' : Fin n → Fin 38) (hx : ∀ i, (x' i : ℕ) = x i + z i)
    (hy : ∀ i, (y' i : ℕ) = y i + z i) :
    RouletteValue p u x ≥ RouletteValue p u y ↔ RouletteValue p u x' ≥ RouletteValue p u y' := by
  simp only [claim_10_4_roulette_affine h0]
  have h1 (a b c : Fin n → Fin 38) (h : ∀ i, (a i : ℕ) = b i + c i) :
      ∑ i, p i * ((a i : ℕ) : ℝ) = ∑ i, p i * ((b i : ℕ) : ℝ) + ∑ i, p i * ((c i : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i]
    push_cast
    ring
  rw [h1 x' x z hx, h1 y' y z hy]
  constructor <;> intro h <;> linarith

end Gilboa.LotteriesBets

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# De Finetti's theorem for infinitely many states

Gilboa, p. 128, remarks that the extension of Theorem 4 to infinite state spaces is
straightforward. Here a bet is a bounded real function on an arbitrary set of states, and D2
refers to uniform convergence. The representation is by a positive normalised linear functional,
that is, by the expectation for a finitely additive probability; countable additivity does not
follow from the axioms and is not claimed.

Bounded functions are bounded continuous functions for the discrete topology on the states.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty
open scoped BoundedContinuousFunction

variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S]

/-- A finitely additive expectation: a linear functional on bounded functions that is positive and
gives the constant one the value one. -/
def IsExpectation (L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ x : S →ᵇ ℝ, (∀ s, 0 ≤ x s) → 0 ≤ L x) ∧ L (BoundedContinuousFunction.const S 1) = 1

/-- Axioms D1-D5 for bounded bets on an arbitrary set of states. -/
def BoundedBetAxioms (r : (S →ᵇ ℝ) → (S →ᵇ ℝ) → Prop) : Prop :=
  Rational r ∧ BetContinuity r ∧ Additivity r ∧ (∀ x y : S →ᵇ ℝ, (∀ s, y s ≤ x s) → r x y) ∧
    BetNontriviality r

omit [DiscreteTopology S] in
/-- A positive functional is monotone. -/
theorem infinite_expectation_mono {L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ}
    (hL : ∀ x : S →ᵇ ℝ, (∀ s, 0 ≤ x s) → 0 ≤ L x) {x y : S →ᵇ ℝ} (h : ∀ s, y s ≤ x s) :
    L y ≤ L x := by
  have h1 := hL (x - y) fun s => sub_nonneg.mpr (h s)
  rw [map_sub] at h1
  linarith

omit [DiscreteTopology S] in
/-- A finitely additive expectation is at most the supremum norm in absolute value, so it is
continuous. -/
theorem infinite_expectation_bound {L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : IsExpectation L) (x : S →ᵇ ℝ) :
    ‖L x‖ ≤ 1 * ‖x‖ := by
  have h1 (a : ℝ) : L (BoundedContinuousFunction.const S a) = a := by
    have h2 : BoundedContinuousFunction.const S a = a • BoundedContinuousFunction.const S 1 := by
      ext s
      simp
    rw [h2, map_smul, hL.2, smul_eq_mul, mul_one]
  have h3 (s : S) := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (x.norm_coe_le_norm s))
  have h4 := infinite_expectation_mono hL.1 (x := BoundedContinuousFunction.const S ‖x‖) (y := x)
    fun s => (h3 s).2
  have h5 := infinite_expectation_mono hL.1 (x := x) (y := BoundedContinuousFunction.const S (-‖x‖))
    fun s => (h3 s).1
  rw [h1] at h4 h5
  rw [one_mul, Real.norm_eq_abs, abs_le]
  exact ⟨h5, h4⟩

omit [DiscreteTopology S] in
/-- **Theorem 4 for an arbitrary set of states** (Gilboa, p. 128). A relation on the bounded bets
satisfies D1-D5 if and only if a finitely additive expectation represents it. -/
theorem claim_10_2_infinite_states (r : (S →ᵇ ℝ) → (S →ᵇ ℝ) → Prop) :
    BoundedBetAxioms r ↔
      ∃ L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ, IsExpectation L ∧ ∀ x y, r x y ↔ L x ≥ L y := by
  constructor
  · rintro ⟨h1, h2, h3, h4, x₀, y₀, h5⟩
    obtain ⟨f, hf⟩ := claim_10_3_linear.mp ⟨h1, h2, h3⟩
    have hpos (x : S →ᵇ ℝ) (hx : ∀ s, 0 ≤ x s) : 0 ≤ f x := by
      have h6 := (hf x 0).mp (h4 x 0 hx)
      rwa [map_zero] at h6
    let e : S →ᵇ ℝ := BoundedContinuousFunction.const S 1
    have he : 0 < f e := by
      refine lt_of_le_of_ne (hpos e fun _ => zero_le_one) fun h0 => h5.2 ?_
      have hz (x : S →ᵇ ℝ) : f x ≤ 0 := by
        have h6 := infinite_expectation_mono (L := (f : (S →ᵇ ℝ) →ₗ[ℝ] ℝ)) hpos
          (x := ‖x‖ • e) (y := x) fun s => by
            simpa [e] using (le_abs_self _).trans
              ((Real.norm_eq_abs _).symm.trans_le (x.norm_coe_le_norm s))
        rw [map_smul] at h6
        change f x ≤ ‖x‖ • f e at h6
        rwa [← h0, smul_zero] at h6
      have hz' (x : S →ᵇ ℝ) : f x = 0 := by
        refine le_antisymm (hz x) ?_
        have h7 := hz (-x)
        rw [map_neg] at h7
        linarith
      rw [hf, hz', hz']
    refine ⟨(f e)⁻¹ • (f : (S →ᵇ ℝ) →ₗ[ℝ] ℝ), ⟨fun x hx => ?_, ?_⟩, fun x y => ?_⟩
    · exact mul_nonneg (inv_nonneg.mpr he.le) (hpos x hx)
    · exact inv_mul_cancel₀ he.ne'
    · rw [hf]
      change _ ↔ (f e)⁻¹ * f x ≥ (f e)⁻¹ * f y
      rw [ge_iff_le, mul_le_mul_iff_right₀ (inv_pos.mpr he)]
  · rintro ⟨L, hL, hr⟩
    obtain ⟨h1, h2, h3⟩ := claim_10_3_linear.mpr
      ⟨L.mkContinuous 1 (infinite_expectation_bound hL), hr⟩
    refine ⟨h1, h2, h3, fun x y hxy => (hr x y).mpr (infinite_expectation_mono hL.1 hxy),
      BoundedContinuousFunction.const S 1, 0, ?_⟩
    rw [Strict, hr, hr, hL.2, map_zero]
    norm_num

omit [DiscreteTopology S] in
/-- The finitely additive expectation is unique (Gilboa, p. 128). -/
theorem claim_10_2_infinite_unique {r : (S →ᵇ ℝ) → (S →ᵇ ℝ) → Prop} {L M : (S →ᵇ ℝ) →ₗ[ℝ] ℝ}
    (hL : IsExpectation L) (hM : IsExpectation M) (h1 : ∀ x y, r x y ↔ L x ≥ L y)
    (h2 : ∀ x y, r x y ↔ M x ≥ M y) : L = M := by
  obtain ⟨a, _, h⟩ := claim_10_3_linear_unique h1 h2
  have h3 := h (BoundedContinuousFunction.const S 1)
  rw [hL.2, hM.2, mul_one] at h3
  ext x
  rw [h x, ← h3, one_mul]

/-- The indicator of an event as a bounded function. -/
noncomputable def EventBet (E : Set S) : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨E.indicator fun _ => 1, continuous_of_discreteTopology⟩ 1
    fun s t => by
      classical
      change dist (E.indicator (fun _ => (1 : ℝ)) s) (E.indicator (fun _ => 1) t) ≤ 1
      rw [Set.indicator_apply, Set.indicator_apply, Real.dist_eq]
      split_ifs <;> norm_num

/-- The price of an event is a finitely additive probability on all sets of states. -/
theorem claim_10_2_infinite_probability {L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : IsExpectation L) :
    (∀ E : Set S, 0 ≤ L (EventBet E)) ∧ L (EventBet Set.univ) = 1 ∧
      ∀ E F : Set S, Disjoint E F →
        L (EventBet (E ∪ F)) = L (EventBet E) + L (EventBet F) := by
  refine ⟨fun E => hL.1 _ fun s => ?_, ?_, fun E F h => ?_⟩
  · exact Set.indicator_nonneg (f := fun _ : S => (1 : ℝ)) (fun _ _ => zero_le_one) s
  · have h1 : EventBet (Set.univ : Set S) = BoundedContinuousFunction.const S 1 := by
      ext s
      exact Set.indicator_of_mem (Set.mem_univ s) fun _ => (1 : ℝ)
    rw [h1, hL.2]
  · rw [← map_add]
    congr 1
    ext s
    exact congrFun (Set.indicator_union_of_disjoint h fun _ => (1 : ℝ)) s

omit [DiscreteTopology S] in
/-- Evaluation at a state is a finitely additive expectation, so the axioms hold for some relation
on every non-empty set of states. -/
theorem claim_10_2_infinite_instance (s : S) :
    BoundedBetAxioms fun x y : S →ᵇ ℝ => x s ≥ y s := by
  let L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (claim_10_2_infinite_states _).mpr ⟨L, ⟨fun x hx => hx s, rfl⟩, fun _ _ => Iff.rfl⟩

end Gilboa.LotteriesBets

set_option linter.style.longLine false
#print axioms Gilboa.LotteriesBets.BookLottery
#print axioms Gilboa.LotteriesBets.claim_9_2_sum_well_defined
#print axioms Gilboa.LotteriesBets.lottery_finsum
#print axioms Gilboa.LotteriesBets.lotteryEquiv
#print axioms Gilboa.LotteriesBets.lotteryEquiv_apply
#print axioms Gilboa.LotteriesBets.claim_9_2_mixing
#print axioms Gilboa.LotteriesBets.expectedUtility_eq_finsum
#print axioms Gilboa.LotteriesBets.Independence
#print axioms Gilboa.LotteriesBets.VNMAxioms
#print axioms Gilboa.LotteriesBets.ForwardIndependence
#print axioms Gilboa.LotteriesBets.BackwardIndependence
#print axioms Gilboa.LotteriesBets.backward_iff_strictIndependence
#print axioms Gilboa.LotteriesBets.vnmAxioms_iff_mixtureAxioms
#print axioms Gilboa.LotteriesBets.theorem_3
#print axioms Gilboa.LotteriesBets.theorem_3_unique
#print axioms Gilboa.LotteriesBets.theorem_3_necessity
#print axioms Gilboa.LotteriesBets.vnmAxioms_instance
#print axioms Gilboa.LotteriesBets.footnote_70
#print axioms Gilboa.LotteriesBets.footnote_70_unique
#print axioms Gilboa.LotteriesBets.footnote_65_backward_suffices
#print axioms Gilboa.LotteriesBets.CertaintyPref
#print axioms Gilboa.LotteriesBets.footnote_65_forward_printed_false
#print axioms Gilboa.LotteriesBets.segment_strictIndependence
#print axioms Gilboa.LotteriesBets.segment_independence_left
#print axioms Gilboa.LotteriesBets.segment_mix_both
#print axioms Gilboa.LotteriesBets.segment_above_base
#print axioms Gilboa.LotteriesBets.segment_strict_mono
#print axioms Gilboa.LotteriesBets.fact_15
#print axioms Gilboa.LotteriesBets.fact_16
#print axioms Gilboa.LotteriesBets.segment_substitution
#print axioms Gilboa.LotteriesBets.claim_9_2_high_enough_weight
#print axioms Gilboa.LotteriesBets.petersburgProb
#print axioms Gilboa.LotteriesBets.petersburgPrize
#print axioms Gilboa.LotteriesBets.petersburg_total
#print axioms Gilboa.LotteriesBets.claim_9_1_expected_prize_infinite
#print axioms Gilboa.LotteriesBets.claim_9_1_expected_log_finite
#print axioms Gilboa.LotteriesBets.claim_9_1_log_certainty_equivalent
#print axioms Gilboa.LotteriesBets.footnote_63
#print axioms Gilboa.LotteriesBets.footnote_63_bounded
#print axioms Gilboa.LotteriesBets.NeverRiskDeath
#print axioms Gilboa.LotteriesBets.claim_9_2_death_example
#print axioms Gilboa.LotteriesBets.footnote_66_refusals
#print axioms Gilboa.LotteriesBets.footnote_66_acceptances
#print axioms Gilboa.LotteriesBets.elicitation_two_outcomes
#print axioms Gilboa.LotteriesBets.claim_9_4_normalised
#print axioms Gilboa.LotteriesBets.claim_9_4_elicit_between
#print axioms Gilboa.LotteriesBets.claim_9_4_dollar_example
#print axioms Gilboa.LotteriesBets.claim_9_4_elicit_above
#print axioms Gilboa.LotteriesBets.claim_9_4_elicit_below
#print axioms Gilboa.LotteriesBets.AgreeOnBinary
#print axioms Gilboa.LotteriesBets.elicitation_segment
#print axioms Gilboa.LotteriesBets.claim_9_4_binary_comparisons_determine
#print axioms Gilboa.LotteriesBets.differences_rank
#print axioms Gilboa.LotteriesBets.claim_9_3_2_parallel
#print axioms Gilboa.LotteriesBets.claim_9_3_2_midpoints_identical
#print axioms Gilboa.LotteriesBets.PullPref
#print axioms Gilboa.LotteriesBets.restrict_map_mix
#print axioms Gilboa.LotteriesBets.restrict_map_pure
#print axioms Gilboa.LotteriesBets.restrict_expectedUtility_map
#print axioms Gilboa.LotteriesBets.restrict_vnmAxioms
#print axioms Gilboa.LotteriesBets.RepOn
#print axioms Gilboa.LotteriesBets.restrict_support_map
#print axioms Gilboa.LotteriesBets.restrict_exists_map
#print axioms Gilboa.LotteriesBets.repOn_iff
#print axioms Gilboa.LotteriesBets.repOn_mono
#print axioms Gilboa.LotteriesBets.repOn_unique
#print axioms Gilboa.LotteriesBets.repOn_affine
#print axioms Gilboa.LotteriesBets.repOn_normalised
#print axioms Gilboa.LotteriesBets.repOn_agree
#print axioms Gilboa.LotteriesBets.claim_9_3_patching
#print axioms Gilboa.LotteriesBets.BetterWeights
#print axioms Gilboa.LotteriesBets.WorseWeights
#print axioms Gilboa.LotteriesBets.claim_9_3_1_better_open
#print axioms Gilboa.LotteriesBets.claim_9_3_1_worse_open
#print axioms Gilboa.LotteriesBets.claim_9_3_1_disjoint
#print axioms Gilboa.LotteriesBets.claim_9_3_1_sets_nonempty
#print axioms Gilboa.LotteriesBets.claim_9_3_1_sets_nonempty_printed_false
#print axioms Gilboa.LotteriesBets.claim_9_3_1_calibration
#print axioms Gilboa.LotteriesBets.algebraic_iConvexComb_mix
#print axioms Gilboa.LotteriesBets.algebraic_lottery_induction
#print axioms Gilboa.LotteriesBets.claim_9_3_1_substitution
#print axioms Gilboa.LotteriesBets.claim_9_3_1_split
#print axioms Gilboa.LotteriesBets.Replaced
#print axioms Gilboa.LotteriesBets.claim_9_3_1_replacement
#print axioms Gilboa.LotteriesBets.claim_9_3_1_elimination
#print axioms Gilboa.LotteriesBets.claim_9_3_1_indifferent_extremes
#print axioms Gilboa.LotteriesBets.claim_9_3_1_best_worst
#print axioms Gilboa.LotteriesBets.PrefInterval
#print axioms Gilboa.LotteriesBets.claim_9_3_1_interval
#print axioms Gilboa.LotteriesBets.claim_9_3_1_nested_agree
#print axioms Gilboa.LotteriesBets.algebraic_finite_interval
#print axioms Gilboa.LotteriesBets.theorem_3_algebraic
#print axioms Gilboa.LotteriesBets.Triangle
#print axioms Gilboa.LotteriesBets.triPoint
#print axioms Gilboa.LotteriesBets.geometric_total
#print axioms Gilboa.LotteriesBets.claim_9_3_2_triangle
#print axioms Gilboa.LotteriesBets.claim_9_3_2_corners
#print axioms Gilboa.LotteriesBets.geometric_point_mix
#print axioms Gilboa.LotteriesBets.SidePoint
#print axioms Gilboa.LotteriesBets.claim_9_3_2_unique_point
#print axioms Gilboa.LotteriesBets.geometric_weight_interior
#print axioms Gilboa.LotteriesBets.claim_9_3_2_curve
#print axioms Gilboa.LotteriesBets.claim_9_3_2_slide
#print axioms Gilboa.LotteriesBets.claim_9_3_2_linear_function
#print axioms Gilboa.LotteriesBets.claim_9_3_2_curves_parallel
#print axioms Gilboa.LotteriesBets.claim_9_3_2_expected_utility
#print axioms Gilboa.LotteriesBets.FanIndex
#print axioms Gilboa.LotteriesBets.FanPref
#print axioms Gilboa.LotteriesBets.geometric_fan_level
#print axioms Gilboa.LotteriesBets.footnote_69
#print axioms Gilboa.LotteriesBets.RayOpen
#print axioms Gilboa.LotteriesBets.rayTopology
#print axioms Gilboa.LotteriesBets.claim_9_3_3_segments
#print axioms Gilboa.LotteriesBets.claim_9_3_3_affine_continuous
#print axioms Gilboa.LotteriesBets.claim_9_3_3_translation_continuous
#print axioms Gilboa.LotteriesBets.claim_9_3_3_finer
#print axioms Gilboa.LotteriesBets.ParabolaGap
#print axioms Gilboa.LotteriesBets.radial_parabolaGap_rayOpen
#print axioms Gilboa.LotteriesBets.claim_9_3_3_not_standard
#print axioms Gilboa.LotteriesBets.claim_9_3_3_addition_printed_false
#print axioms Gilboa.LotteriesBets.claim_9_3_3_star_not_open
#print axioms Gilboa.LotteriesBets.PrintedNeighbourhood
#print axioms Gilboa.LotteriesBets.claim_9_3_3_neighbourhood_printed_false
#print axioms Gilboa.LotteriesBets.LotteryOpen
#print axioms Gilboa.LotteriesBets.lotteryTopology
#print axioms Gilboa.LotteriesBets.claim_9_3_3_continuity_iff
#print axioms Gilboa.LotteriesBets.radial_mix_interchange
#print axioms Gilboa.LotteriesBets.claim_9_3_3_mixing_separately_continuous
#print axioms Gilboa.LotteriesBets.claim_9_3_3_mixing_printed_false
#print axioms Gilboa.LotteriesBets.separation_absorbent
#print axioms Gilboa.LotteriesBets.separation_gauge_lt_one
#print axioms Gilboa.LotteriesBets.separation_point
#print axioms Gilboa.LotteriesBets.claim_9_3_3_separation
#print axioms Gilboa.LotteriesBets.DiffA
#print axioms Gilboa.LotteriesBets.DiffB
#print axioms Gilboa.LotteriesBets.DiffAll
#print axioms Gilboa.LotteriesBets.separation_rank
#print axioms Gilboa.LotteriesBets.claim_9_3_3_mem_A
#print axioms Gilboa.LotteriesBets.claim_9_3_3_mem_B
#print axioms Gilboa.LotteriesBets.claim_9_3_3_disjoint
#print axioms Gilboa.LotteriesBets.claim_9_3_3_cover
#print axioms Gilboa.LotteriesBets.claim_9_3_3_mixed_difference
#print axioms Gilboa.LotteriesBets.claim_9_3_3_convex_A
#print axioms Gilboa.LotteriesBets.claim_9_3_3_convex_B
#print axioms Gilboa.LotteriesBets.claim_9_3_3_B_open
#print axioms Gilboa.LotteriesBets.claim_9_3_3_A_closed
#print axioms Gilboa.LotteriesBets.claim_9_3_3_B_not_open_in_space
#print axioms Gilboa.LotteriesBets.Centre
#print axioms Gilboa.LotteriesBets.separation_centre_apply
#print axioms Gilboa.LotteriesBets.separation_centre_diff
#print axioms Gilboa.LotteriesBets.separation_exists_multiple
#print axioms Gilboa.LotteriesBets.ConeExt
#print axioms Gilboa.LotteriesBets.separation_coneExt_convex
#print axioms Gilboa.LotteriesBets.separation_coneExt_rayOpen
#print axioms Gilboa.LotteriesBets.separation_coneExt_disjoint
#print axioms Gilboa.LotteriesBets.theorem_3_separation
#print axioms Gilboa.LotteriesBets.claim_9_3_3_affine_expected_utility
#print axioms Gilboa.LotteriesBets.BetContinuity
#print axioms Gilboa.LotteriesBets.Additivity
#print axioms Gilboa.LotteriesBets.BetMonotonicity
#print axioms Gilboa.LotteriesBets.BetNontriviality
#print axioms Gilboa.LotteriesBets.ProbVector
#print axioms Gilboa.LotteriesBets.DeFinettiAxioms
#print axioms Gilboa.LotteriesBets.claim_10_3_reduction
#print axioms Gilboa.LotteriesBets.claim_10_3_midpoint
#print axioms Gilboa.LotteriesBets.claim_10_3_dyadic
#print axioms Gilboa.LotteriesBets.bets_exists_dyadic
#print axioms Gilboa.LotteriesBets.claim_10_3_segment
#print axioms Gilboa.LotteriesBets.BetA
#print axioms Gilboa.LotteriesBets.BetB
#print axioms Gilboa.LotteriesBets.claim_10_3_A_B
#print axioms Gilboa.LotteriesBets.claim_10_3_convex
#print axioms Gilboa.LotteriesBets.claim_10_3_separation
#print axioms Gilboa.LotteriesBets.claim_10_3_doubling
#print axioms Gilboa.LotteriesBets.claim_10_3_threshold_zero
#print axioms Gilboa.LotteriesBets.claim_10_3_linear
#print axioms Gilboa.LotteriesBets.claim_10_3_linear_unique
#print axioms Gilboa.LotteriesBets.BetValue
#print axioms Gilboa.LotteriesBets.bets_value_single
#print axioms Gilboa.LotteriesBets.claim_10_3_vector
#print axioms Gilboa.LotteriesBets.claim_10_3_monotone_iff
#print axioms Gilboa.LotteriesBets.claim_10_3_nontrivial_iff
#print axioms Gilboa.LotteriesBets.claim_10_3_positive_sum
#print axioms Gilboa.LotteriesBets.theorem_4
#print axioms Gilboa.LotteriesBets.theorem_4_unique
#print axioms Gilboa.LotteriesBets.claim_10_2_without_nontriviality
#print axioms Gilboa.LotteriesBets.deFinettiAxioms_instance
#print axioms Gilboa.LotteriesBets.claim_10_2_additivity_example
#print axioms Gilboa.LotteriesBets.ExpectedUtilityBets
#print axioms Gilboa.LotteriesBets.claim_10_2_equally_likely
#print axioms Gilboa.LotteriesBets.claim_10_2_any_utility
#print axioms Gilboa.LotteriesBets.claim_10_2_risk_averse_violates
#print axioms Gilboa.LotteriesBets.claim_10_2_risk_averse_instance
#print axioms Gilboa.LotteriesBets.bets_sum_rank
#print axioms Gilboa.LotteriesBets.bets_nsmul_cancel
#print axioms Gilboa.LotteriesBets.claim_10_2_symmetric_expectation
#print axioms Gilboa.LotteriesBets.claim_10_4_odds
#print axioms Gilboa.LotteriesBets.claim_10_4_certainty_equivalent
#print axioms Gilboa.LotteriesBets.claim_10_4_elicit_probability
#print axioms Gilboa.LotteriesBets.RouletteLottery
#print axioms Gilboa.LotteriesBets.RouletteValue
#print axioms Gilboa.LotteriesBets.claim_10_4_roulette_affine
#print axioms Gilboa.LotteriesBets.claim_10_4_roulette_additive
#print axioms Gilboa.LotteriesBets.IsExpectation
#print axioms Gilboa.LotteriesBets.BoundedBetAxioms
#print axioms Gilboa.LotteriesBets.infinite_expectation_mono
#print axioms Gilboa.LotteriesBets.infinite_expectation_bound
#print axioms Gilboa.LotteriesBets.claim_10_2_infinite_states
#print axioms Gilboa.LotteriesBets.claim_10_2_infinite_unique
#print axioms Gilboa.LotteriesBets.EventBet
#print axioms Gilboa.LotteriesBets.claim_10_2_infinite_probability
#print axioms Gilboa.LotteriesBets.claim_10_2_infinite_instance
