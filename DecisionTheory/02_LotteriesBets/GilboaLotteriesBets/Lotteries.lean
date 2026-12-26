/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoiceUnderUncertainty.AffineUniqueness
import ChoiceUnderUncertainty.AlternativeRepresentation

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
