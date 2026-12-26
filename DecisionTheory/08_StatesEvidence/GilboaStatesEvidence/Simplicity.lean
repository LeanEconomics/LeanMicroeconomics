/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.ComplexityLanguages
import GilboaStatesEvidence.Indifference
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Why prefer simple theories?

Gilboa, Section 5.2.5 (pp. 49-51). Two arguments are made precise.

* An organism predicts the next term of a sequence of bits. If nature is random, all rules succeed
  with probability one half; if nature is simple (constant), the rule that continues the pattern
  succeeds for sure. So a preference for simplicity weakly dominates.
* Over-fitting (footnote 22): `n + 1` observations are explained perfectly by a constant and `n`
  randomly drawn variables, with probability one, whatever the variable to be explained is.
-/

namespace Gilboa.StatesEvidence

open MeasureTheory

/-- The prior that is certain of the state `s`. -/
def certainPrior {S : Type*} [Fintype S] [DecidableEq S] (s : S) : Prior S where
  weight t := if t = s then 1 else 0
  weight_nonneg t := by positivity
  weight_sum := by simp

theorem certainPrior_prob {S : Type*} [Fintype S] [DecidableEq S] (s : S) (A : S → Prop)
    [DecidablePred A] : (certainPrior s).prob A = if A s then 1 else 0 := by
  rw [Prior.prior_prob_eq_sum_ite, Finset.sum_eq_single s]
  · simp [certainPrior]
  · intro t _ ht
    simp [certainPrior, ht]
  · simp

/-- The law of `n` past bits and the next one in an environment: `some b` is a simple nature that
always produces `b`, and `none` is a completely random nature. -/
noncomputable def environment (n : ℕ) : Option Bool → Prior ((Fin n → Bool) × Bool)
  | some b => certainPrior (fun _ ↦ b, b)
  | none => uniformPrior _

/-- The probability that the prediction rule `r` predicts the next bit correctly. -/
noncomputable def successProb {n : ℕ} (r : (Fin n → Bool) → Bool) (e : Option Bool) : ℝ :=
  (environment n e).prob fun h ↦ r h.1 = h.2

/-- A rule that prefers simplicity: after a constant past it predicts the same bit again. -/
def PrefersSimplicity {n : ℕ} (r : (Fin n → Bool) → Bool) : Prop := ∀ b, r (fun _ ↦ b) = b

/-- Such rules exist as soon as there is some past: repeating the first bit is one. -/
theorem prefersSimplicity_exists (n : ℕ) :
    ∃ r : (Fin (n + 1) → Bool) → Bool, PrefersSimplicity r := ⟨fun x ↦ x 0, fun _ ↦ rfl⟩

/-- **A random nature rewards no rule** (Gilboa, p. 50): every prediction rule is right with
probability one half. -/
theorem claim_5_2_5_random_nature {n : ℕ} (r : (Fin n → Bool) → Bool) :
    successProb r none = 1 / 2 := by
  have hcard : (Finset.univ.filter fun h : (Fin n → Bool) × Bool ↦ r h.1 = h.2).card =
      Fintype.card (Fin n → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij' (fun h _ ↦ h.1) (fun x _ ↦ (x, r x)) ?_ ?_ ?_ ?_
    · simp
    · simp
    · rintro ⟨x, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp [h]
    · simp
  have hpos : (0 : ℝ) < Fintype.card (Fin n → Bool) := by exact_mod_cast Fintype.card_pos
  rw [successProb, environment, uniformPrior_prob, hcard, Fintype.card_prod, Fintype.card_bool]
  push_cast
  field_simp

/-- **No bias given the past** (Gilboa, p. 50 and footnote 21). Under a random nature, whatever the
past `x`, for example `000`, the next bit is `0` or `1` with conditional probability one half. -/
theorem claim_5_2_5_random_given_past {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    (environment n none).condProb (fun h ↦ h.2 = b) (fun h ↦ h.1 = x) = 1 / 2 := by
  have h1 : (Finset.univ.filter fun h : (Fin n → Bool) × Bool ↦ h.2 = b ∧ h.1 = x).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨(x, b), by ext ⟨y, c⟩; simp [and_comm]⟩
  have h2 : (Finset.univ.filter fun h : (Fin n → Bool) × Bool ↦ h.1 = x).card = 2 := by
    rw [Finset.card_eq_two]
    refine ⟨(x, true), (x, false), by simp, ?_⟩
    ext ⟨y, c⟩
    cases c <;> simp
  have hpos : (0 : ℝ) < Fintype.card ((Fin n → Bool) × Bool) := by exact_mod_cast Fintype.card_pos
  rw [Prior.condProb, environment, uniformPrior_prob, uniformPrior_prob, h1, h2]
  push_cast
  field_simp

/-- **A random pattern is likely to be complex** (Gilboa, footnote 21, p. 50). In any language, if a
sequence of `n` bits is drawn at random, the probability that its complexity is at most `m` is at
most `2 ^ (m + 1) / 2 ^ n`: for `m = n - 11` it is below one in a thousand. -/
theorem claim_5_2_5_random_is_complex (l : DescriptionLanguage (List Bool)) (n m : ℕ)
    [DecidablePred fun x : Fin n → Bool ↦ complexity l (List.ofFn x) ≤ m] :
    (uniformPrior (Fin n → Bool)).prob (fun x ↦ complexity l (List.ofFn x) ≤ m) ≤
      2 ^ (m + 1) / 2 ^ n := by
  have hex : ∀ x : {x : Fin n → Bool // complexity l (List.ofFn x) ≤ m},
      ∃ p, List.ofFn x.1 ∈ l p ∧ p.length ≤ m := fun x ↦ exists_program_of_complexity_le x.2
  choose p hp hlen using hex
  let g : {x : Fin n → Bool // complexity l (List.ofFn x) ≤ m} → List.Vector Bool (m + 1) :=
    fun x ↦ ⟨padProgram (m + 1) (p x), by
      have := hlen x
      simp only [padProgram, List.length_append, List.length_cons, List.length_replicate]
      omega⟩
  have hg : Function.Injective g := by
    intro x y h
    have h1 := padProgram_injective (m + 1) _ _ (congrArg Subtype.val h)
    have h2 := hp x
    rw [h1] at h2
    exact Subtype.ext (List.ofFn_injective (Part.mem_unique h2 (hp y)))
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_subtype, card_vector, Fintype.card_bool] at hcard
  rw [uniformPrior_prob, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  gcongr
  exact_mod_cast hcard

/-- **A simple nature rewards simplicity** (Gilboa, p. 50): against a constant sequence, a rule is
right for sure if it continues the pattern and wrong for sure if it does not. -/
theorem claim_5_2_5_simple_nature {n : ℕ} (r : (Fin n → Bool) → Bool) (b : Bool) :
    successProb r (some b) = if r (fun _ ↦ b) = b then 1 else 0 := by
  rw [successProb, environment, certainPrior_prob]

/-- **Preference for simplicity weakly dominates** (Gilboa, p. 50). A rule that prefers simplicity
is at least as good as any other rule in every environment, and strictly better in some environment
than a rule that does not prefer simplicity. -/
theorem claim_5_2_5_weak_dominance {n : ℕ} {r r' : (Fin n → Bool) → Bool}
    (hr : PrefersSimplicity r) :
    (∀ e, successProb r' e ≤ successProb r e) ∧
      (¬ PrefersSimplicity r' → ∃ e, successProb r' e < successProb r e) := by
  constructor
  · rintro (_ | b)
    · rw [claim_5_2_5_random_nature, claim_5_2_5_random_nature]
    · rw [claim_5_2_5_simple_nature, claim_5_2_5_simple_nature, hr b]
      split_ifs <;> simp_all
  · intro h
    simp only [PrefersSimplicity, not_forall] at h
    obtain ⟨b, hb⟩ := h
    refine ⟨some b, ?_⟩
    rw [claim_5_2_5_simple_nature, claim_5_2_5_simple_nature, hr b]
    simp [hb]

/-- A nonzero polynomial in `m` independent draws from laws without atoms is nonzero almost
surely. -/
theorem overfit_polynomial_ae (m : ℕ) (μ : Fin m → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, NullSingletonClass (μ i)] (p : MvPolynomial (Fin m) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂Measure.pi μ, MvPolynomial.eval x p ≠ 0 := by
  induction m with
  | zero =>
    refine Filter.Eventually.of_forall fun x hx ↦ hp ?_
    rw [MvPolynomial.eq_C_of_isEmpty p] at hx ⊢
    rw [MvPolynomial.eval_C] at hx
    rw [hx, map_zero]
  | succ m ih =>
    obtain ⟨j, hj⟩ := MvPolynomial.nonempty_support_finSuccEquiv hp
    have hrest := ih (fun i ↦ μ i.succ) _ (Polynomial.mem_support_iff.1 hj)
    have hm : MeasurableSet {w : ℝ × (Fin m → ℝ) |
        MvPolynomial.eval (Fin.cons w.1 w.2) p ≠ 0} := by
      refine (measurableSet_eq_fun ?_ measurable_const).compl
      refine p.continuous_eval.measurable.comp (Measurable.of_eval fun i ↦ ?_)
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact measurable_fst
      · exact (measurable_pi_apply j).comp measurable_snd
    have hiter : ∀ᵐ y ∂Measure.pi fun i : Fin m ↦ μ i.succ,
        ∀ᵐ z ∂μ 0, MvPolynomial.eval (Fin.cons z y) p ≠ 0 := by
      filter_upwards [hrest] with y hy
      have hmap : Polynomial.map (MvPolynomial.eval y) (MvPolynomial.finSuccEquiv ℝ m p) ≠ 0 := by
        intro hz
        exact hy (by simpa using congrArg (fun q : Polynomial ℝ ↦ q.coeff j) hz)
      simp only [MvPolynomial.eval_eq_eval_mv_eval']
      exact (Polynomial.finite_setOfPred_isRoot hmap).countable.ae_notMem (μ 0)
    have hprod := (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hiter)
    have hback := (measurePreserving_piFinSuccAbove μ 0).quasiMeasurePreserving.ae hprod
    simpa [MeasurableEquiv.piFinSuccAbove] using hback

/-- The table of explanatory variables with a first column of ones: row `i` holds the constant and
the values `x (i, 0), ..., x (i, n - 1)` of the `n` variables in observation `i`. -/
def regressorMatrix {R : Type*} [One R] {n : ℕ} (x : Fin (n + 1) × Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ (Fin.cons 1 (fun k ↦ x (i, k)) : Fin (n + 1) → R) j

/-- **Over-fitting** (Gilboa, footnote 22, p. 51). Take `n + 1` observations and `n` explanatory
variables whose values are drawn independently from laws without atoms. With probability one, every
variable `y` is a constant plus a linear combination of them in all the observations: a perfect fit,
even if the variables have nothing to do with `y`. -/
theorem claim_5_2_5_overfitting {n : ℕ} (μ : Fin (n + 1) × Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ x ∂Measure.pi μ, ∀ y : Fin (n + 1) → ℝ, ∃ (a : ℝ) (b : Fin n → ℝ),
      ∀ i, y i = a + ∑ j, b j * x (i, j) := by
  classical
  let p : MvPolynomial (Fin (n + 1) × Fin n) ℝ := (regressorMatrix MvPolynomial.X).det
  have heval : ∀ x, MvPolynomial.eval x p = (regressorMatrix x).det := by
    intro x
    rw [RingHom.map_det]
    congr 1
    ext i j
    refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp [regressorMatrix]
  have hp : p ≠ 0 := by
    intro h0
    have h1 := heval fun ij ↦ if ij.1 = ij.2.succ then 1 else 0
    rw [h0, map_zero, Matrix.det_of_isLowerTriangular] at h1
    · refine one_ne_zero (h1.trans (Finset.prod_eq_one fun i _ ↦ ?_)).symm
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [regressorMatrix]
    · intro i j hij
      have hij' : i < j := hij
      revert hij'
      refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero i)) (fun k h ↦ ?_) j
      simp [regressorMatrix, h.ne]
  let e := Fintype.equivFin (Fin (n + 1) × Fin n)
  have hr : MvPolynomial.rename e p ≠ 0 := fun h ↦
    hp ((MvPolynomial.renameEquiv ℝ e).injective (by simpa using h))
  have h := overfit_polynomial_ae _ (fun j ↦ μ (e.symm j)) _ hr
  have ht := (measurePreserving_piCongrLeft μ e.symm).symm.quasiMeasurePreserving.ae h
  filter_upwards [ht] with x hx y
  have hdet : (regressorMatrix x).det ≠ 0 := by
    rw [← heval]
    simpa [MvPolynomial.eval_rename, Function.comp_def, MeasurableEquiv.piCongrLeft] using hx
  have hu : IsUnit (regressorMatrix x).det := isUnit_iff_ne_zero.2 hdet
  let c := (regressorMatrix x)⁻¹.mulVec y
  have hc : (regressorMatrix x).mulVec c = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  refine ⟨c 0, fun j ↦ c j.succ, fun i ↦ ?_⟩
  have hi := congrFun hc i
  rw [← hi, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp [regressorMatrix, mul_comm]

end Gilboa.StatesEvidence
