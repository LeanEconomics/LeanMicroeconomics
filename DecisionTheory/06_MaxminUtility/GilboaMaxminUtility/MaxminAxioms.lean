/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.SchmeidlerTheorem
import GilboaMaxminUtility.Priors

/-!
# The axioms of maxmin expected utility and their necessity

Gilboa, *Theory of Decision under Uncertainty*, Section 18.3 (pp. 228-229) and formula (25)
(p. 227). Acts and the axioms AA1, AA2, AA4 and AA5 are those of project `05_ChoquetUtility`.

* `CIndependence`, `UncertaintyAversion` and the six axioms of Theorem 9 (`MaxminAxioms`).
* `maxminValue C u f` is `J_{u,C}(f)`, and `IsMaxminRep C u R` is the representation of Theorem 9:
  `C` is a nonempty closed convex set of probabilities and `u` is not constant.
* The axioms are necessary, and every such `C` and `u` give a preference that satisfies them.
* Both new axioms are weaker than Independence; the axioms of Theorem 8 imply C-Independence.
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*}

/-! ### Axioms -/

/-- **C-Independence** (Gilboa, p. 229): Independence for mixtures with constant acts `h`. -/
def CIndependence (R : Act S X → Act S X → Prop) : Prop :=
  ∀ (f g : Act S X) (P : SimpleLottery X) (a : Weight), 0 < a.val → a.val < 1 →
    (R f g ↔ R (Mix a f (constAct S P)) (Mix a g (constAct S P)))

/-- **Uncertainty Aversion** (Gilboa, p. 229): if `f ∼ g`, then `a f + (1 - a) g ≽ f` for every
`a ∈ (0, 1)`. -/
def UncertaintyAversion (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g : Act S X, IndiffPart R f g → ∀ a : Weight, 0 < a.val → a.val < 1 → R (Mix a f g) f

/-- The weight one half. -/
noncomputable def halfWeight : Weight := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Uncertainty Aversion for `a = 1/2` only (Gilboa, p. 229, footnote 124). -/
def HalfUncertaintyAversion (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g : Act S X, IndiffPart R f g → R (Mix halfWeight f g) f

/-- The axioms of Theorem 9 (Gilboa, p. 229). -/
structure MaxminAxioms (R : Act S X → Act S X → Prop) : Prop where
  weakOrder : ActWeakOrder R
  continuity : ActContinuity R
  cIndependence : CIndependence R
  monotonicity : ActMonotonicity R
  nontrivial : ActNontrivial R
  uncertaintyAversion : UncertaintyAversion R

variable {R : Act S X → Act S X → Prop}

theorem halfWeight_pos : 0 < halfWeight.val ∧ halfWeight.val < 1 := by
  norm_num [halfWeight]

theorem UncertaintyAversion.half (h : UncertaintyAversion R) : HalfUncertaintyAversion R :=
  fun f g hfg => h f g hfg halfWeight halfWeight_pos.1 halfWeight_pos.2

/-- Independence implies C-Independence (Gilboa, p. 228). -/
theorem claim_18_3_independence_cIndependence (h : ActIndependence R) : CIndependence R :=
  fun f g P => h f g (constAct S P)

/-- **Uncertainty Aversion is a weak version of Independence** (Gilboa, p. 229): Independence
requires `a f + (1 - a) g ∼ f` whenever `f ∼ g`. -/
theorem claim_18_3_independence_aversion (h1 : ActWeakOrder R) (h3 : ActIndependence R) :
    (∀ f g : Act S X, IndiffPart R f g → ∀ a : Weight, 0 < a.val → a.val < 1 →
      IndiffPart R (Mix a f g) f) ∧ UncertaintyAversion R := by
  have key : ∀ f g : Act S X, IndiffPart R f g → ∀ a : Weight, 0 < a.val → a.val < 1 →
      IndiffPart R (Mix a f g) f := by
    intro f g hfg a h0 ha
    have e1 := (h3 f g g a h0 ha).1 hfg.1
    have e2 := (h3 g f g a h0 ha).1 hfg.2
    rw [mix_self] at e1 e2
    exact ⟨h1.trans _ _ _ e1 hfg.2, h1.trans _ _ _ hfg.1 e2⟩
  exact ⟨key, fun f g hfg a h0 ha => (key f g hfg a h0 ha).1⟩

/-- The axioms of Theorem 7 imply those of Theorem 9 (Gilboa, pp. 228-229). -/
theorem claim_18_3_anscombeAumann (h : AnscombeAumannAxioms R) : MaxminAxioms R :=
  ⟨h.weakOrder, h.continuity, claim_18_3_independence_cIndependence h.independence,
    h.monotonicity, h.nontrivial, (claim_18_3_independence_aversion h.weakOrder h.independence).2⟩

/-! ### The representation -/

variable [Fintype S]

/-- **Maxmin expected utility** `J(f) = min_{p ∈ C} ∫ E_{f(s)} u dp` (Gilboa, (25), p. 227). -/
noncomputable def maxminValue (C : Set (S → ℝ)) (u : X → ℝ) (f : Act S X) : ℝ :=
  minExp C (utilityOf u f)

/-- `(C, u)` is a **maxmin expected utility representation** of `R` (Gilboa, p. 229). -/
structure IsMaxminRep (C : Set (S → ℝ)) (u : X → ℝ) (R : Act S X → Act S X → Prop) : Prop where
  priors : IsPriorSet C
  convex : Convex ℝ C
  nonconstant : ∃ x y, u x ≠ u y
  represents : ∀ f g, R f g ↔ maxminValue C u g ≤ maxminValue C u f

variable {C : Set (S → ℝ)} {u : X → ℝ}

theorem maxminValue_const (hC : IsPriorSet C) (P : SimpleLottery X) :
    maxminValue C u (constAct S P) = ExpectedUtility u P := by
  have e : utilityOf u (constAct S P) = fun _ => ExpectedUtility u P := rfl
  rw [maxminValue, e, minExp_const hC]

/-- A positive affine transformation of the utility transforms the maxmin value. -/
theorem maxminValue_affine (hC : IsPriorSet C) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (f : Act S X) :
    maxminValue C (fun x => a * u x + b) f = a * maxminValue C u f + b := by
  have e : utilityOf (fun x => a * u x + b) f = fun s => a * utilityOf u f s + b :=
    funext fun s => expectedUtility_affine_transform u a b (f s)
  rw [maxminValue, e, minExp_affine hC _ ha, maxminValue]

/-- Mixtures are at least as good as the mixture of the values. -/
theorem maxminValue_mix_le (hC : IsPriorSet C) (f g : Act S X) (a : Weight) :
    a.val * maxminValue C u f + (1 - a.val) * maxminValue C u g ≤
      maxminValue C u (Mix a f g) := by
  have h := minExp_superadditive hC (fun s => a.val * utilityOf u f s)
    fun s => (1 - a.val) * utilityOf u g s
  rw [minExp_smul hC _ a.2.1, minExp_smul hC _ (sub_nonneg.2 a.2.2)] at h
  rwa [maxminValue, maxminValue, maxminValue, utilityOf_mix]

/-- The value is affine in mixtures with constant acts. -/
theorem maxminValue_mix_const (hC : IsPriorSet C) (f : Act S X) (P : SimpleLottery X)
    (a : Weight) : maxminValue C u (Mix a f (constAct S P)) =
      a.val * maxminValue C u f + (1 - a.val) * ExpectedUtility u P := by
  have e : utilityOf u (constAct S P) = fun _ => ExpectedUtility u P := rfl
  rw [maxminValue, utilityOf_mix, e, minExp_affine hC _ a.2.1, maxminValue]

/-! ### The axioms are necessary -/

theorem IsMaxminRep.const_iff (h : IsMaxminRep C u R) (P Q : SimpleLottery X) :
    R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  rw [h.represents, maxminValue_const h.priors, maxminValue_const h.priors]

theorem IsMaxminRep.strict_iff (h : IsMaxminRep C u R) (f g : Act S X) :
    StrictPart R f g ↔ maxminValue C u g < maxminValue C u f := by
  rw [StrictPart, h.represents, h.represents, not_le]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

theorem IsMaxminRep.indiff_iff (h : IsMaxminRep C u R) (f g : Act S X) :
    IndiffPart R f g ↔ maxminValue C u f = maxminValue C u g := by
  rw [IndiffPart, h.represents, h.represents]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

theorem IsMaxminRep.weakOrder (h : IsMaxminRep C u R) : ActWeakOrder R :=
  ⟨fun f g => by rw [h.represents, h.represents]; exact le_total _ _, fun f g k h1 h2 => by
    rw [h.represents] at h1 h2 ⊢
    exact h2.trans h1⟩

theorem IsMaxminRep.outcomeNontrivial (h : IsMaxminRep C u R) : OutcomeNontrivial R := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨x, y, (h.strict_iff _ _).2 ?_⟩
  rwa [maxminValue_const h.priors, maxminValue_const h.priors, expectedUtility_pure,
    expectedUtility_pure]

theorem IsMaxminRep.continuity (h : IsMaxminRep C u R) : ActContinuity R := by
  intro f g k hfg hgk
  rw [h.strict_iff] at hfg hgk
  let F : ℝ → ℝ := fun x => minExp C fun s => x * utilityOf u f s + (1 - x) * utilityOf u k s
  have hF : Continuous F := (minExp_continuous h.priors).comp
    (continuous_pi fun s => by fun_prop)
  have hF1 : F 1 = maxminValue C u f := by
    simp only [F, maxminValue, one_mul, sub_self, zero_mul, add_zero]
  have hF0 : F 0 = maxminValue C u k := by
    simp only [F, maxminValue, zero_mul, sub_zero, one_mul, zero_add]
  have hFa : ∀ a : Weight, F a.val = maxminValue C u (Mix a f k) := fun a => by
    rw [maxminValue, utilityOf_mix]
  rw [← hF1] at hfg
  rw [← hF0] at hgk
  obtain ⟨a, b, ha, hb, h1, h2⟩ := exists_interior_weights hF hfg hgk
  rw [hFa] at h1 h2
  exact ⟨a, b, ha, hb, (h.strict_iff _ _).2 h1, (h.strict_iff _ _).2 h2⟩

/-- **Theorem 9, necessity of the axioms** (Gilboa, p. 229). -/
theorem IsMaxminRep.axioms (h : IsMaxminRep C u R) : MaxminAxioms R := by
  obtain ⟨x, y, hxy⟩ := h.outcomeNontrivial
  refine ⟨h.weakOrder, h.continuity, fun f g P a h0 _ => ?_, fun f g hs => ?_, ⟨_, _, hxy⟩,
    fun f g hfg a _ _ => ?_⟩
  · rw [h.represents, h.represents, maxminValue_mix_const h.priors,
      maxminValue_mix_const h.priors, add_le_add_iff_right]
    exact (mul_le_mul_iff_right₀ h0).symm
  · rw [h.represents]
    exact minExp_mono h.priors fun s => (h.const_iff _ _).1 (hs s)
  · rw [h.represents]
    have h1 := maxminValue_mix_le (u := u) h.priors f g a
    rw [← (h.indiff_iff f g).1 hfg] at h1
    linarith

/-- **An instance**: every closed convex set of priors and every non-constant utility define a
preference that satisfies the axioms of Theorem 9. -/
theorem theorem_9_instance (hC : IsPriorSet C) (hC' : Convex ℝ C) (hu : ∃ x y, u x ≠ u y) :
    IsMaxminRep C u (fun f g : Act S X => maxminValue C u g ≤ maxminValue C u f) ∧
    MaxminAxioms (fun f g : Act S X => maxminValue C u g ≤ maxminValue C u f) := by
  have h : IsMaxminRep C u fun f g : Act S X => maxminValue C u g ≤ maxminValue C u f :=
    ⟨hC, hC', hu, fun _ _ => Iff.rfl⟩
  exact ⟨h, h.axioms⟩

omit [Fintype S] in
/-- The axioms of Theorem 8 imply C-Independence, because constant acts are comonotonic with all
acts and the Choquet integral is affine in mixtures with them. -/
theorem claim_18_3_schmeidler_cIndependence [Finite S] (h : SchmeidlerAxioms R) :
    CIndependence R := by
  have := Fintype.ofFinite S
  obtain ⟨v, u, h⟩ := theorem_8.1 h
  have key : ∀ (f : Act S X) (P : SimpleLottery X) (a : Weight),
      choquetValue v u (Mix a f (constAct S P)) =
        a.val * choquetValue v u f + (1 - a.val) * ExpectedUtility u P := fun f P a => by
    rw [choquetValue_mix h.capacity ((h.comonotonic_iff _ _).1
      (claim_16_4_const_comonotonic R P f).symm), choquetValue_const h.capacity]
  intro f g P a h0 _
  rw [h.represents, h.represents, key, key, add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ h0).symm

end Gilboa.MaxminUtility
