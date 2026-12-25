import Mathlib.Tactic.Linarith
import StrzaleckiRandomUtility.StochasticChoice
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import CEFoundations.IntegerAlternative
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.CDF
import StrzaleckiLogitMixtures.IndependentARU
import StrzaleckiStochasticRisk.ShockGap
import Mathlib.MeasureTheory.Function.Floor
import StrzaleckiRandomUtility.RandomUtilityForms
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import StrzaleckiStochasticRisk.ComparisonTable
import StrzaleckiLogitMixtures.OrdinalIIA
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Lattice
import StrzaleckiRandomUtility.SmallSets
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Fechnerian representations

Strzalecki, *Stochastic Choice Theory*, Section 3.6 (pp. 36-38): Definition 3.16 and Axioms 3.19,
3.20 and 3.22.

* `SCF.binary` from the first project is `ρ(x, y)`, with the convention `ρ(x, x) = 1/2`. Every
  function `p` with `0 ≤ p` and `p(x, y) + p(y, x) = 1` is the binary part of a stochastic choice
  function (`exists_scf_of_binary`).
* `FechnerRep v F ρ`: `ρ(x, y) = F(v(x) - v(y))` with `F` strictly increasing and symmetric on the
  set `utilityDifferences v` of all differences. The function `F` is defined on all of `ℝ`, but only
  its values on that set matter.
* `DifferenceRep v ρ` is the ordinal form (A.1) of the appendix: `ρ(x, y) ≥ ρ(z, w)` iff
  `v(x) - v(y) ≥ v(z) - v(w)`. It is equivalent to a Fechnerian representation with the same `v`
  (`differenceRep_iff`).
* The axioms: `QuadrupleCondition`, `Richness`, `Acyclicity`.
-/

namespace Strzalecki.FechnerTransitivity

open Strzalecki.RandomUtility

variable {X : Type*}

/-! ### Binary choice probabilities -/

/-- `ρ(y, x) = 1 - ρ(x, y)`. -/
theorem binary_swap (ρ : SCF X) (x y : X) : ρ.binary y x = 1 - ρ.binary x y := by
  linarith [ρ.binary_add x y]

theorem binary_nonneg (ρ : SCF X) (x y : X) : 0 ≤ ρ.binary x y := by
  classical
  by_cases h : x = y
  · rw [h, ρ.binary_self]
    norm_num
  · rw [ρ.binary_of_ne h]
    exact ρ.nonneg _ _

theorem binary_le_one (ρ : SCF X) (x y : X) : ρ.binary x y ≤ 1 := by
  linarith [ρ.binary_add x y, binary_nonneg ρ y x]

/-- **Every system of binary choice probabilities extends to all menus**: if `0 ≤ p` and
`p(x, y) + p(y, x) = 1`, then some stochastic choice function has `ρ(x, y) = p(x, y)`. (Menus with
one or with more than two elements are given uniform choice.) -/
theorem exists_scf_of_binary (p : X → X → ℝ) (h0 : ∀ x y, 0 ≤ p x y)
    (h1 : ∀ x y, p x y + p y x = 1) : ∃ ρ : SCF X, ∀ x y, ρ.binary x y = p x y := by
  classical
  let q : Finset X → X → ℝ := fun A x =>
    if A.card = 2 then ∏ y ∈ A.erase x, p x y else 1 / A.card
  have hq0 : ∀ A : Finset X, ∀ x ∈ A, 0 ≤ q A x := fun A x _ => by
    dsimp only [q]
    split_ifs
    · exact Finset.prod_nonneg fun y _ => h0 x y
    · positivity
  have hpair : ∀ x y, x ≠ y → q {x, y} x = p x y := fun x y hxy => by
    have h2 : ({x, y} : Finset X).erase x = {y} := by
      rw [Finset.erase_insert (by simpa using hxy)]
    simp only [q, Finset.card_pair hxy, ↓reduceIte, h2, Finset.prod_singleton]
  have hq1 : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, q A x = 1 := fun A hA => by
    by_cases hc : A.card = 2
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hc
      rw [Finset.sum_pair hxy, hpair x y hxy, Finset.pair_comm x y, hpair y x hxy.symm, h1]
    · have h3 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hA)
      simp only [q, hc, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      field_simp
  refine ⟨SCF.mk' q hq0 hq1, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [SCF.binary_self]
    linarith [h1 x x]
  · rw [SCF.binary_of_ne _ hxy, SCF.mk'_apply (Finset.mem_insert_self x {y}), hpair x y hxy]

/-! ### Definition 3.16 -/

/-- The set `D = {v(x) - v(y) : x, y ∈ X}` of utility differences (Strzalecki, p. 37). -/
def utilityDifferences (v : X → ℝ) : Set ℝ := {t | ∃ x y, v x - v y = t}

theorem sub_mem_utilityDifferences (v : X → ℝ) (x y : X) : v x - v y ∈ utilityDifferences v :=
  ⟨x, y, rfl⟩

theorem neg_mem_utilityDifferences {v : X → ℝ} {t : ℝ} (h : t ∈ utilityDifferences v) :
    -t ∈ utilityDifferences v := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨y, x, by ring⟩

/-- **Definition 3.16** (Strzalecki, p. 37): `(v, F)` is a Fechnerian representation of `ρ`:
`ρ(x, y) = F(v(x) - v(y))`, where `F` is strictly increasing on the set `D` of utility differences
and `F(-k) = 1 - F(k)` for all `k ∈ D`. -/
structure FechnerRep (v : X → ℝ) (F : ℝ → ℝ) (ρ : SCF X) : Prop where
  binary_eq : ∀ x y, ρ.binary x y = F (v x - v y)
  strictMonoOn : StrictMonoOn F (utilityDifferences v)
  symm : ∀ k ∈ utilityDifferences v, F (-k) = 1 - F k

/-- **Definition 3.16** (Strzalecki, p. 37): `ρ` has a Fechnerian representation. -/
def HasFechnerRep (ρ : SCF X) : Prop := ∃ (v : X → ℝ) (F : ℝ → ℝ), FechnerRep v F ρ

/-- `ρ` has a **continuous Fechnerian representation** (Strzalecki, Theorem 3.21): one in which `F`
is continuous on its domain `D`. -/
def HasContinuousFechnerRep (ρ : SCF X) : Prop :=
  ∃ (v : X → ℝ) (F : ℝ → ℝ), FechnerRep v F ρ ∧ ContinuousOn F (utilityDifferences v)

/-- **Equation (A.1)** (Strzalecki, p. 169): the ordinal form of a Fechnerian representation,
`ρ(x, y) ≥ ρ(z, w)` iff `v(x) - v(y) ≥ v(z) - v(w)`. -/
def DifferenceRep (v : X → ℝ) (ρ : SCF X) : Prop :=
  ∀ x y z w, ρ.binary z w ≤ ρ.binary x y ↔ v z - v w ≤ v x - v y

theorem HasContinuousFechnerRep.hasFechnerRep {ρ : SCF X} (h : HasContinuousFechnerRep ρ) :
    HasFechnerRep ρ := by
  obtain ⟨v, F, h, -⟩ := h
  exact ⟨v, F, h⟩

/-- A Fechnerian representation gives (A.1). -/
theorem FechnerRep.differenceRep {v : X → ℝ} {F : ℝ → ℝ} {ρ : SCF X} (h : FechnerRep v F ρ) :
    DifferenceRep v ρ := fun x y z w => by
  rw [h.binary_eq, h.binary_eq]
  exact h.strictMonoOn.le_iff_le (sub_mem_utilityDifferences v z w)
    (sub_mem_utilityDifferences v x y)

theorem DifferenceRep.lt_iff {v : X → ℝ} {ρ : SCF X} (h : DifferenceRep v ρ) {x y z w : X} :
    ρ.binary z w < ρ.binary x y ↔ v z - v w < v x - v y := by
  rw [← not_le, ← not_le, h]

theorem DifferenceRep.eq_iff {v : X → ℝ} {ρ : SCF X} (h : DifferenceRep v ρ) {x y z w : X} :
    ρ.binary z w = ρ.binary x y ↔ v z - v w = v x - v y := by
  rw [le_antisymm_iff, le_antisymm_iff, h, h]

/-- `ρ(x, y) ≥ 1/2` iff `v(x) ≥ v(y)`. -/
theorem DifferenceRep.half_le_iff {v : X → ℝ} {ρ : SCF X} (h : DifferenceRep v ρ) {x y : X} :
    1 / 2 ≤ ρ.binary x y ↔ v y ≤ v x := by
  rw [← ρ.binary_self y, h, sub_self, sub_nonneg]

/-- `ρ(x, y) > 1/2` iff `v(x) > v(y)`. -/
theorem DifferenceRep.half_lt_iff {v : X → ℝ} {ρ : SCF X} (h : DifferenceRep v ρ) {x y : X} :
    1 / 2 < ρ.binary x y ↔ v y < v x := by
  rw [← ρ.binary_self y, h.lt_iff, sub_self, sub_pos]

/-- **"It remains to conjure up the `F` function"** (Strzalecki, p. 169): from (A.1) one gets `F`
with `ρ(x, y) = F(v(x) - v(y))`. -/
theorem DifferenceRep.exists_fechnerRep {v : X → ℝ} {ρ : SCF X} (h : DifferenceRep v ρ) :
    ∃ F : ℝ → ℝ, FechnerRep v F ρ := by
  classical
  let F : ℝ → ℝ := fun t =>
    if ht : t ∈ utilityDifferences v then ρ.binary ht.choose ht.choose_spec.choose else 0
  have hF : ∀ x y, F (v x - v y) = ρ.binary x y := fun x y => by
    have ht := sub_mem_utilityDifferences v x y
    have h1 : F (v x - v y) = ρ.binary ht.choose ht.choose_spec.choose := by
      simp only [F, ht, ↓reduceDIte]
    rw [h1, h.eq_iff]
    exact ht.choose_spec.choose_spec
  refine ⟨F, fun x y => (hF x y).symm, ?_, ?_⟩
  · rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ hlt
    rw [hF, hF, h.lt_iff]
    exact hlt
  · rintro _ ⟨x, y, rfl⟩
    rw [neg_sub, hF, hF, binary_swap]

/-- `v` is part of a Fechnerian representation of `ρ` iff (A.1) holds. -/
theorem differenceRep_iff {v : X → ℝ} {ρ : SCF X} :
    DifferenceRep v ρ ↔ ∃ F : ℝ → ℝ, FechnerRep v F ρ :=
  ⟨DifferenceRep.exists_fechnerRep, fun ⟨_, h⟩ => h.differenceRep⟩

theorem hasFechnerRep_iff {ρ : SCF X} : HasFechnerRep ρ ↔ ∃ v : X → ℝ, DifferenceRep v ρ :=
  exists_congr fun _ => differenceRep_iff.symm

/-- **Whether `ρ` is Fechnerian depends only on its restriction to binary menus** (Strzalecki,
p. 36). -/
theorem claim_3_6_binary {ρ τ : SCF X} (h : ∀ x y, ρ.binary x y = τ.binary x y) :
    HasFechnerRep ρ ↔ HasFechnerRep τ := by
  simp only [hasFechnerRep_iff, DifferenceRep, h]

/-- **Fechnerian representations exist**: every strictly increasing `F` with `F(-t) = 1 - F(t)` and
values in `[0, 1]` defines a Fechnerian model for every utility `v`. -/
theorem exists_fechnerian (v : X → ℝ) {F : ℝ → ℝ} (hF : StrictMonoOn F (utilityDifferences v))
    (h0 : ∀ t ∈ utilityDifferences v, 0 ≤ F t)
    (h1 : ∀ t ∈ utilityDifferences v, F (-t) = 1 - F t) : ∃ ρ : SCF X, FechnerRep v F ρ := by
  obtain ⟨ρ, hρ⟩ := exists_scf_of_binary (fun x y => F (v x - v y))
    (fun x y => h0 _ (sub_mem_utilityDifferences v x y)) fun x y => by
      rw [← neg_sub (v x) (v y), h1 _ (sub_mem_utilityDifferences v x y)]
      ring
  exact ⟨ρ, hρ, hF, h1⟩

/-! ### The axioms -/

/-- **Axiom 3.19, the Quadruple condition** (Strzalecki, p. 38): `ρ(x, y) ≥ ρ(w, z)` if and only if
`ρ(x, w) ≥ ρ(y, z)`. -/
def QuadrupleCondition (ρ : SCF X) : Prop :=
  ∀ x y z w, ρ.binary w z ≤ ρ.binary x y ↔ ρ.binary y z ≤ ρ.binary x w

/-- **Axiom 3.20, Richness** (Strzalecki, p. 38): if `ρ(x, y) ≤ α ≤ ρ(z, y)`, then `ρ(w, y) = α`
for some `w`. -/
def Richness (ρ : SCF X) : Prop :=
  ∀ (x y z : X) (α : ℝ), ρ.binary x y ≤ α → α ≤ ρ.binary z y → ∃ w, ρ.binary w y = α

/-- **Axiom 3.22, Acyclicity** (Strzalecki, p. 38), for sequences of length `n + 1` with the indices
`0, …, n`: if `ρ(x_k, y_k) ≥ ρ(x_{f(k)}, y_{g(k)})` for all `k` except the last one, then
`ρ(x_n, y_n) ≤ ρ(x_{f(n)}, y_{g(n)})` for the last one. -/
def Acyclicity (ρ : SCF X) : Prop :=
  ∀ (n : ℕ) (x y : Fin (n + 1) → X) (f g : Equiv.Perm (Fin (n + 1))),
    (∀ k, k ≠ Fin.last n → ρ.binary (x (f k)) (y (g k)) ≤ ρ.binary (x k) (y k)) →
      ρ.binary (x (Fin.last n)) (y (Fin.last n)) ≤
        ρ.binary (x (f (Fin.last n))) (y (g (Fin.last n)))

/-- **The Quadruple condition is necessary** (Strzalecki, p. 38), for every set `X`. -/
theorem claim_3_6_quadruple_necessary {ρ : SCF X} (h : HasFechnerRep ρ) :
    QuadrupleCondition ρ := by
  obtain ⟨v, h⟩ := hasFechnerRep_iff.1 h
  intro x y z w
  rw [h, h]
  constructor <;> intro h1 <;> linarith

/-- **Stochastic preference in a Fechnerian model** (Strzalecki, p. 40): `ρ(x, y) ≥ 1/2` iff
`v(x) ≥ v(y)`. -/
theorem FechnerRep.half_le_iff {v : X → ℝ} {F : ℝ → ℝ} {ρ : SCF X} (h : FechnerRep v F ρ)
    {x y : X} : 1 / 2 ≤ ρ.binary x y ↔ v y ≤ v x := h.differenceRep.half_le_iff

/-- A strictly increasing function from the real line to `(0, 1)` with `F(-t) = 1 - F(t)`, used for
examples: `F(t) = (1 + t/(1 + |t|))/2`. -/
noncomputable def squash (t : ℝ) : ℝ := (1 + t / (1 + |t|)) / 2

theorem squash_strictMono : StrictMono squash := by
  have hpos : ∀ t : ℝ, 0 < 1 + |t| := fun t => by positivity
  intro s t hst
  have h1 : s / (1 + |s|) < t / (1 + |t|) := by
    rw [div_lt_div_iff₀ (hpos s) (hpos t)]
    rcases abs_cases s with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;>
      rcases abs_cases t with ⟨ht, ht'⟩ | ⟨ht, ht'⟩ <;> rw [hs, ht] <;> nlinarith
  unfold squash
  linarith

theorem squash_neg (t : ℝ) : squash (-t) = 1 - squash t := by
  unfold squash
  rw [abs_neg]
  ring

theorem squash_pos (t : ℝ) : 0 < squash t := by
  have hpos : 0 < 1 + |t| := by positivity
  have h1 : -1 < t / (1 + |t|) := by
    rw [lt_div_iff₀ hpos]
    linarith [neg_abs_le t]
  unfold squash
  linarith

theorem squash_lt_one (t : ℝ) : squash t < 1 := by
  linarith [squash_pos (-t), squash_neg t]

/-- **Every utility `v` on every set `X` has a Fechnerian model**, and all its binary choice
probabilities can be taken strictly between zero and one. -/
theorem fechnerRep_instance (v : X → ℝ) : ∃ ρ : SCF X, FechnerRep v squash ρ ∧
    ∀ x y, 0 < ρ.binary x y ∧ ρ.binary x y < 1 := by
  obtain ⟨ρ, h⟩ := exists_fechnerian v (squash_strictMono.strictMonoOn _)
    (fun t _ => (squash_pos t).le) fun t _ => squash_neg t
  exact ⟨ρ, h, fun x y => by rw [h.binary_eq]; exact ⟨squash_pos _, squash_lt_one _⟩⟩

/-- A Fechnerian representation stays one after a positive affine transformation of `v` and the
corresponding change of scale in `F`. -/
theorem FechnerRep.affine {v : X → ℝ} {F : ℝ → ℝ} {ρ : SCF X} (h : FechnerRep v F ρ) {α : ℝ}
    (hα : 0 < α) (β : ℝ) : FechnerRep (fun x => α * v x + β) (fun t => F (α⁻¹ * t)) ρ := by
  have h1 : ∀ x y, α⁻¹ * (α * v x + β - (α * v y + β)) = v x - v y := fun x y => by
    field_simp
    ring
  refine ⟨fun x y => by rw [h1, h.binary_eq], ?_, ?_⟩
  · rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ hlt
    dsimp only at hlt ⊢
    rw [h1, h1]
    refine h.strictMonoOn (sub_mem_utilityDifferences v x y) (sub_mem_utilityDifferences v z w) ?_
    rw [← h1 x y, ← h1 z w]
    exact mul_lt_mul_of_pos_left hlt (inv_pos.2 hα)
  · rintro _ ⟨x, y, rfl⟩
    dsimp only
    rw [mul_neg, h1, h.symm _ (sub_mem_utilityDifferences v x y)]

end Strzalecki.FechnerTransitivity

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Standard sequences

Tools for Theorem 3.21 (Strzalecki, *Stochastic Choice Theory*, p. 38; Debreu 1958), which the book
only cites. The proof here is our own.

Fix `ρ` with the Quadruple condition and Richness. For a level `t > 1/2` the statement
`Steps ρ t n x y` says that one can go up from `y` to `x` in `n` steps, each of which is chosen over
the preceding one with probability at least `t`.

* The number of steps from `y` to `x` depends only on `ρ(x, y)` (`Steps.congr`).
* It is additive up to one step (`Steps.trans`, `Steps.split`).
* It is finite (`exists_not_steps`): this is the Archimedean property, and it is where Richness and
  the boundedness of `ρ` are used.
* The numbers of steps for two pairs are comparable, uniformly in `t` (`steps_le_mul`), and they
  are unbounded as `t` decreases to `1/2` (`exists_level`).
-/

namespace Strzalecki.FechnerTransitivity

open Strzalecki.RandomUtility

variable {X : Type*} {ρ : SCF X}

/-! ### Consequences of the Quadruple condition -/

/-- `ρ(x, y) ≥ 1/2` iff `ρ(x, w) ≥ ρ(y, w)`. -/
theorem QuadrupleCondition.half_le_iff (hQ : QuadrupleCondition ρ) (x y w : X) :
    1 / 2 ≤ ρ.binary x y ↔ ρ.binary y w ≤ ρ.binary x w := by
  rw [← ρ.binary_self w]
  exact hQ x y w w

/-- `ρ(x, y) ≥ 1/2` iff `ρ(w, x) ≤ ρ(w, y)`. -/
theorem QuadrupleCondition.half_le_iff_right (hQ : QuadrupleCondition ρ) (x y w : X) :
    1 / 2 ≤ ρ.binary x y ↔ ρ.binary w x ≤ ρ.binary w y := by
  rw [hQ.half_le_iff x y w, binary_swap ρ x w, binary_swap ρ y w]
  constructor <;> intro h <;> linarith

theorem QuadrupleCondition.half_le_trans (hQ : QuadrupleCondition ρ) {x y z : X}
    (h1 : 1 / 2 ≤ ρ.binary x y) (h2 : 1 / 2 ≤ ρ.binary y z) : 1 / 2 ≤ ρ.binary x z :=
  h2.trans ((hQ.half_le_iff x y z).1 h1)

/-- Equal probabilities can be exchanged: `ρ(x, y) = ρ(x', y')` iff `ρ(x, x') = ρ(y, y')`. -/
theorem QuadrupleCondition.eq_iff (hQ : QuadrupleCondition ρ) (x y x' y' : X) :
    ρ.binary x y = ρ.binary x' y' ↔ ρ.binary x x' = ρ.binary y y' := by
  have h1 := hQ x y y' x'
  have h2 := hQ x' y' y x
  rw [binary_swap ρ y y', binary_swap ρ x x'] at h2
  constructor <;> intro h
  · exact le_antisymm (by linarith [h2.1 h.le]) (h1.1 h.ge)
  · exact le_antisymm (h2.2 (by linarith)) (h1.2 h.ge)

theorem half_le_total (ρ : SCF X) (x y : X) :
    1 / 2 ≤ ρ.binary x y ∨ 1 / 2 ≤ ρ.binary y x := by
  by_contra! h
  linarith [ρ.binary_add x y]

/-- Richness in the second argument. -/
theorem Richness.right (hR : Richness ρ) (x y z : X) (α : ℝ) (h1 : ρ.binary y x ≤ α)
    (h2 : α ≤ ρ.binary y z) : ∃ w, ρ.binary y w = α := by
  rw [binary_swap ρ x y] at h1
  rw [binary_swap ρ z y] at h2
  obtain ⟨w, hw⟩ := hR z y x (1 - α) (by linarith) (by linarith)
  exact ⟨w, by rw [binary_swap ρ w y, hw]; ring⟩

/-! ### Counting steps -/

/-- `Steps ρ t n x y`: there are points `y = q_0, q_1, …, q_n` with `ρ(q_{i+1}, q_i) ≥ t` for all
`i < n` and `ρ(x, q_n) ≥ 1/2`. -/
def Steps (ρ : SCF X) (t : ℝ) : ℕ → X → X → Prop
  | 0, x, y => 1 / 2 ≤ ρ.binary x y
  | n + 1, x, y => ∃ z, t ≤ ρ.binary z y ∧ Steps ρ t n x z

theorem steps_zero {t : ℝ} {x y : X} : Steps ρ t 0 x y ↔ 1 / 2 ≤ ρ.binary x y := Iff.rfl

theorem steps_succ {t : ℝ} {n : ℕ} {x y : X} :
    Steps ρ t (n + 1) x y ↔ ∃ z, t ≤ ρ.binary z y ∧ Steps ρ t n x z := Iff.rfl

theorem Steps.half_le (hQ : QuadrupleCondition ρ) {t : ℝ} (ht : 1 / 2 ≤ t) {n : ℕ} :
    ∀ {x y : X}, Steps ρ t n x y → 1 / 2 ≤ ρ.binary x y := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    rintro x y ⟨z, h1, h2⟩
    exact hQ.half_le_trans (ih h2) (ht.trans h1)

/-- Fewer steps are possible if more are. -/
theorem Steps.of_succ (hQ : QuadrupleCondition ρ) {t : ℝ} (ht : 1 / 2 ≤ t) {n : ℕ} :
    ∀ {x y : X}, Steps ρ t (n + 1) x y → Steps ρ t n x y := by
  induction n with
  | zero => exact fun h => h.half_le hQ ht
  | succ n ih =>
    rintro x y ⟨z, h1, h2⟩
    exact ⟨z, h1, ih h2⟩

theorem Steps.of_le (hQ : QuadrupleCondition ρ) {t : ℝ} (ht : 1 / 2 ≤ t) {m n : ℕ} (hmn : m ≤ n)
    {x y : X} (h : Steps ρ t n x y) : Steps ρ t m x y := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (h.of_succ hQ ht)

/-- The starting point can be lowered. -/
theorem Steps.lower (hQ : QuadrupleCondition ρ) {t : ℝ} {n : ℕ} {x y z : X}
    (h : Steps ρ t n x y) (hyz : 1 / 2 ≤ ρ.binary y z) : Steps ρ t n x z := by
  cases n with
  | zero => exact hQ.half_le_trans h hyz
  | succ n =>
    obtain ⟨w, h1, h2⟩ := h
    exact ⟨w, h1.trans ((hQ.half_le_iff_right y z w).1 hyz), h2⟩

/-- The end point can be raised. -/
theorem Steps.raise (hQ : QuadrupleCondition ρ) {t : ℝ} {n : ℕ} {x x' : X}
    (hx : 1 / 2 ≤ ρ.binary x' x) : ∀ {y : X}, Steps ρ t n x y → Steps ρ t n x' y := by
  induction n with
  | zero => exact fun h => hQ.half_le_trans hx h
  | succ n ih =>
    rintro y ⟨z, h1, h2⟩
    exact ⟨z, h1, ih h2⟩

/-- Sequences of steps can be put together. -/
theorem Steps.trans (hQ : QuadrupleCondition ρ) {t : ℝ} {m n : ℕ} {x y : X}
    (h : Steps ρ t n x y) : ∀ {z : X}, Steps ρ t m y z → Steps ρ t (n + m) x z := by
  induction m with
  | zero => exact fun h' => h.lower hQ h'
  | succ m ih =>
    rintro z ⟨w, h1, h2⟩
    exact ⟨w, h1, ih h2⟩

/-- A sequence of steps is cut into two at any point, and at most one step is lost. -/
theorem Steps.split (hQ : QuadrupleCondition ρ) {t : ℝ} {n : ℕ} {x y : X}
    (hxy : 1 / 2 ≤ ρ.binary x y) : ∀ {z : X}, Steps ρ t n x z → 1 / 2 ≤ ρ.binary y z →
      ∃ m k, Steps ρ t m y z ∧ Steps ρ t k x y ∧ n ≤ m + k + 1 := by
  induction n with
  | zero => exact fun _ h2 => ⟨0, 0, h2, hxy, Nat.zero_le _⟩
  | succ n ih =>
    rintro z ⟨w, h1, h2⟩ hyz
    rcases half_le_total ρ y w with h3 | h3
    · obtain ⟨m, k, hm, hk, hn⟩ := ih h2 h3
      exact ⟨m + 1, k, ⟨w, h1, hm⟩, hk, by omega⟩
    · exact ⟨0, n, hyz, h2.lower hQ h3, by omega⟩

/-- **The number of steps depends only on the probability.** -/
theorem Steps.congr (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ} (ht : 1 / 2 ≤ t) {n : ℕ}
    {x x' : X} : ∀ {y y' : X}, ρ.binary x y = ρ.binary x' y' → Steps ρ t n x y →
      Steps ρ t n x' y' := by
  induction n with
  | zero => exact fun h h' => (steps_zero.1 h').trans h.le
  | succ n ih =>
    rintro y y' h ⟨z, h1, h2⟩
    have h3 : ρ.binary z y ≤ ρ.binary x y := (hQ.half_le_iff x z y).1 (h2.half_le hQ ht)
    obtain ⟨z', hz'⟩ := hR y' y' x' (ρ.binary z y) (by rw [ρ.binary_self]; exact ht.trans h1)
      (h3.trans h.le)
    refine ⟨z', h1.trans hz'.ge, ih ?_ h2⟩
    rw [hQ.eq_iff] at h ⊢
    exact h.trans ((hQ.eq_iff z y z' y').1 hz'.symm).symm

/-! ### The Archimedean property -/

/-- If no `n` steps lead from `y` to `w` and `z` is less than a step above `w`, then no `n + 1`
steps lead from `y` to `z`. -/
theorem not_steps_of_near (hQ : QuadrupleCondition ρ) {t : ℝ} (ht : 1 / 2 ≤ t) {n : ℕ} {w y z : X}
    (hw : ¬ Steps ρ t n w y) (hwy : 1 / 2 ≤ ρ.binary w y) (hz : 1 / 2 ≤ ρ.binary z w)
    (hzt : ρ.binary z w < t) : ¬ Steps ρ t (n + 1) z y := fun h => by
  obtain ⟨m, k, hm, hk, hn⟩ := h.split hQ hz hwy
  cases k with
  | zero => exact hw (hm.of_le hQ ht (by omega))
  | succ k =>
    obtain ⟨u, h1, h2⟩ := hk
    exact absurd (h1.trans ((hQ.half_le_iff z u w).1 (h2.half_le hQ ht))) (not_le.2 hzt)

/-- **The Archimedean property**: for a level `t > 1/2` only finitely many steps lead from `y` to
`x`. -/
theorem exists_not_steps (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ} (ht : 1 / 2 < t)
    (x y : X) : ∃ n, ¬ Steps ρ t n x y := by
  by_cases hxy : 1 / 2 ≤ ρ.binary x y
  swap
  · exact ⟨0, hxy⟩
  let S : Set ℝ := {r | ∃ z, 1 / 2 ≤ ρ.binary z y ∧ 1 / 2 ≤ ρ.binary x z ∧
    (∃ n, ¬ Steps ρ t n z y) ∧ ρ.binary z y = r}
  have hyS : (1 / 2 : ℝ) ∈ S := by
    refine ⟨y, (ρ.binary_self y).ge, hxy, ⟨1, ?_⟩, ρ.binary_self y⟩
    rintro ⟨z, h1, h2 : 1 / 2 ≤ ρ.binary y z⟩
    linarith [ρ.binary_add y z]
  have hSle : ∀ r ∈ S, r ≤ ρ.binary x y := by
    rintro r ⟨z, -, h2, -, rfl⟩
    exact (hQ.half_le_iff x z y).1 h2
  have hbdd : BddAbove S := ⟨_, hSle⟩
  have hs1 := le_csSup hbdd hyS
  obtain ⟨z, hz⟩ := hR y y x (sSup S) (by rwa [ρ.binary_self]) (csSup_le ⟨_, hyS⟩ hSle)
  have hzy : 1 / 2 ≤ ρ.binary z y := by rwa [hz]
  have hxz : 1 / 2 ≤ ρ.binary x z :=
    (hQ.half_le_iff x z y).2 (by rw [hz]; exact csSup_le ⟨_, hyS⟩ hSle)
  -- a point `w` with finitely many steps, less than a step below `z`
  obtain ⟨w, hwy, hzw, hzwt, n, hn⟩ : ∃ w, 1 / 2 ≤ ρ.binary w y ∧ 1 / 2 ≤ ρ.binary z w ∧
      ρ.binary z w < t ∧ ∃ n, ¬ Steps ρ t n w y := by
    rcases hzy.eq_or_lt with h | h
    · obtain ⟨u, h1, -, h2, -⟩ := hyS
      exact ⟨y, (ρ.binary_self y).ge, hzy, h ▸ ht, 1, by
        rintro ⟨u, h1, h2 : 1 / 2 ≤ ρ.binary y u⟩
        linarith [ρ.binary_add y u]⟩
    · obtain ⟨a, ha1, ha2⟩ := exists_between (lt_min h ht)
      obtain ⟨w, hw⟩ := hR.right z z y a (by rw [ρ.binary_self]; exact ha1.le)
        (ha2.le.trans (min_le_left _ _))
      have hwy : ρ.binary w y < sSup S := by
        rw [← hz]
        by_contra! h3
        have h4 := (hQ.half_le_iff w z y).2 h3
        linarith [ρ.binary_add w z]
      have hyw : 1 / 2 ≤ ρ.binary w y :=
        (hQ.half_le_iff_right w y z).2 (by rw [hw]; exact ha2.le.trans (min_le_left _ _))
      obtain ⟨r, ⟨u, -, -, ⟨n, hn⟩, rfl⟩, hru⟩ := exists_lt_of_lt_csSup ⟨_, hyS⟩ hwy
      refine ⟨w, hyw, by rw [hw]; exact ha1.le, by rw [hw]; exact ha2.trans_le (min_le_right _ _),
        n, fun h5 => hn (h5.raise hQ ((hQ.half_le_iff u w y).2 hru.le))⟩
  -- `x` is less than a step above `w`, or `z` was not the supremum
  rcases lt_or_ge (ρ.binary x w) t with h | h
  · exact ⟨n + 1, not_steps_of_near hQ ht.le hn hwy (hQ.half_le_trans hxz hzw) h⟩
  · exfalso
    obtain ⟨a, ha1, ha2⟩ := exists_between hzwt
    obtain ⟨u, hu⟩ := hR z w x a ha1.le (ha2.le.trans h)
    have huw : 1 / 2 ≤ ρ.binary u w := by rw [hu]; exact hzw.trans ha1.le
    have huz : ρ.binary z y < ρ.binary u y := by
      by_contra! h3
      have h4 := (hQ.half_le_iff z u w).1 ((hQ.half_le_iff z u y).2 h3)
      linarith
    have hxu : 1 / 2 ≤ ρ.binary x u := (hQ.half_le_iff x u w).2 (by rw [hu]; exact ha2.le.trans h)
    have := le_csSup hbdd ⟨u, hQ.half_le_trans huw hwy, hxu,
      ⟨n + 1, not_steps_of_near hQ ht.le hn hwy huw (hu ▸ ha2)⟩, rfl⟩
    linarith

/-! ### Comparison of two pairs -/

/-- For a level below `1/2` any number of steps is possible. -/
theorem steps_of_low {s : ℝ} (hs : s ≤ 1 / 2) {x y : X} (h : 1 / 2 ≤ ρ.binary x y) :
    ∀ n, Steps ρ s n x y
  | 0 => h
  | n + 1 => ⟨y, by rwa [ρ.binary_self], steps_of_low hs h n⟩

/-- If at most `N` steps lead from `y` to `x`, and less than `n` large steps of size `ρ(x, y)` lead
from `y'` to `x'`, then at most `n (N + 1)` steps lead from `y'` to `x'`. -/
theorem steps_le_mul (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ} (ht : 1 / 2 ≤ t)
    {x y x' : X} {N : ℕ} (hN : ∀ j, Steps ρ t j x y → j ≤ N) {n : ℕ} :
    ∀ {y' : X}, ¬ Steps ρ (ρ.binary x y) n x' y' → ∀ k, Steps ρ t k x' y' → k ≤ n * (N + 1) := by
  induction n with
  | zero => exact fun h k hk => absurd (hk.half_le hQ ht) h
  | succ n ih =>
    intro y' h k hk
    have hxy' := hk.half_le hQ ht
    rcases lt_or_ge (ρ.binary x' y') (ρ.binary x y) with h1 | h1
    · obtain ⟨w, hw⟩ := hR y y x (ρ.binary x' y') (by rwa [ρ.binary_self]) h1.le
      have h2 := hN k ((hk.congr hQ hR ht hw.symm).raise hQ ((hQ.half_le_iff x w y).2 (hw ▸ h1.le)))
      nlinarith
    · by_cases h0 : 1 / 2 ≤ ρ.binary x y
      · obtain ⟨z, hz⟩ := hR y' y' x' (ρ.binary x y) (by rwa [ρ.binary_self]) h1
        have hxz : 1 / 2 ≤ ρ.binary x' z := (hQ.half_le_iff x' z y').2 (hz ▸ h1)
        obtain ⟨m, j, hm, hj, hk'⟩ := hk.split hQ hxz (hz ▸ h0)
        have h2 := hN m (hm.congr hQ hR ht hz)
        have h3 := ih (fun h4 => h ⟨z, hz.ge, h4⟩) j hj
        rw [Nat.succ_mul]
        omega
      · exact absurd (steps_of_low (not_le.1 h0).le hxy' (n + 1)) h

/-- **Small steps are many**: if `ρ(x, y) > 1/2`, then for every `k` there are at least `k` steps
from `y` to `x` for all levels `t` close to `1/2`. -/
theorem exists_level (hQ : QuadrupleCondition ρ) (hR : Richness ρ) (k : ℕ) {x : X} :
    ∀ {y : X}, 1 / 2 < ρ.binary x y → ∃ t₀ > 1 / 2, ∀ t ≤ t₀, Steps ρ t k x y := by
  induction k with
  | zero => exact fun h => ⟨1, by norm_num, fun _ _ => h.le⟩
  | succ k ih =>
    intro y h
    obtain ⟨a, ha1, ha2⟩ := exists_between h
    obtain ⟨z, hz⟩ := hR y y x a (by rw [ρ.binary_self]; exact ha1.le) ha2.le
    have hxz : 1 / 2 < ρ.binary x z := by
      by_contra! h1
      have h2 := (hQ.half_le_iff z x y).1 (by linarith [ρ.binary_add x z])
      linarith
    obtain ⟨t₀, h1, h2⟩ := ih hxz
    exact ⟨min t₀ a, lt_min h1 ha1, fun t ht => ⟨z, hz ▸ ht.trans (min_le_right _ _),
      h2 t (ht.trans (min_le_left _ _))⟩⟩

end Strzalecki.FechnerTransitivity

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Debreu's theorem

Strzalecki, *Stochastic Choice Theory*, Theorem 3.21 (p. 38) and Appendix A.3.3 (pp. 169-170):
under Richness, `ρ` has a continuous Fechnerian representation iff it satisfies the Quadruple
condition, and the representation is unique up to a positive affine transformation.

The book cites Debreu (1958) for the existence of `v` and for its uniqueness. Both are proved here
with the standard sequences of the preceding module.

* Existence: `v(x) - v(y)` is the limit, as the level `t` decreases to `1/2`, of the number of steps
  from `y` to `x` divided by the number of steps between two fixed alternatives. The limit is taken
  along an ultrafilter, so that no convergence has to be shown.
* Uniqueness: in every representation the number of steps is the utility difference divided by the
  size of a step, rounded down.
* Continuity of `F`: Richness implies that the values of `F` form an interval. One step replaces the
  four cases of the book: `F(d) ≥ q ≥ 1/2` gives `q = ρ(w, y)` directly, and `q < 1/2` follows by
  symmetry.
-/

namespace Strzalecki.FechnerTransitivity

open Filter Topology Strzalecki.RandomUtility

variable {X : Type*} {ρ : SCF X}

/-! ### The number of steps -/

/-- The largest number of steps of level `t` from `y` to `x`. -/
noncomputable def stepCount (ρ : SCF X) (t : ℝ) (x y : X) : ℕ := sSup {n | Steps ρ t n x y}

theorem steps_iff_le_stepCount (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ}
    (ht : 1 / 2 < t) {x y : X} (hxy : 1 / 2 ≤ ρ.binary x y) (n : ℕ) :
    Steps ρ t n x y ↔ n ≤ stepCount ρ t x y := by
  classical
  have h := exists_not_steps hQ hR ht x y
  obtain ⟨N, hN⟩ : ∃ N, Nat.find h = N + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 =>
    Nat.find_spec h (h0 ▸ hxy)
  have h1 : ∀ n, Steps ρ t n x y ↔ n ≤ N := fun n => by
    constructor
    · intro h2
      by_contra! h3
      exact Nat.find_spec h (h2.of_le hQ ht.le (by omega))
    · intro h2
      exact not_not.1 (Nat.find_min h (by omega : n < Nat.find h))
  have h2 : {n | Steps ρ t n x y} = Set.Iic N := Set.ext h1
  rw [h1, stepCount, h2, csSup_Iic]

theorem stepCount_congr (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ} (ht : 1 / 2 < t)
    {x y x' y' : X} (h : ρ.binary x y = ρ.binary x' y') :
    stepCount ρ t x y = stepCount ρ t x' y' := by
  have h1 : {n | Steps ρ t n x y} = {n | Steps ρ t n x' y'} :=
    Set.ext fun n => ⟨fun h2 => h2.congr hQ hR ht.le h, fun h2 => h2.congr hQ hR ht.le h.symm⟩
  rw [stepCount, stepCount, h1]

/-- The number of steps is additive up to one step. -/
theorem stepCount_add (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ} (ht : 1 / 2 < t)
    {x y z : X} (hxy : 1 / 2 ≤ ρ.binary x y) (hyz : 1 / 2 ≤ ρ.binary y z) :
    stepCount ρ t x y + stepCount ρ t y z ≤ stepCount ρ t x z ∧
      stepCount ρ t x z ≤ stepCount ρ t x y + stepCount ρ t y z + 1 := by
  have hxz := hQ.half_le_trans hxy hyz
  constructor
  · rw [← steps_iff_le_stepCount hQ hR ht hxz]
    exact ((steps_iff_le_stepCount hQ hR ht hxy _).2 le_rfl).trans hQ
      ((steps_iff_le_stepCount hQ hR ht hyz _).2 le_rfl)
  · obtain ⟨m, k, hm, hk, h⟩ :=
      ((steps_iff_le_stepCount hQ hR ht hxz _).2 le_rfl).split hQ hxy hyz
    rw [steps_iff_le_stepCount hQ hR ht hyz] at hm
    rw [steps_iff_le_stepCount hQ hR ht hxy] at hk
    omega

/-- The numbers of steps for two pairs are comparable. -/
theorem exists_stepCount_le (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {x y x' y' : X}
    (hxy : 1 / 2 < ρ.binary x y) (h : 1 / 2 ≤ ρ.binary x' y') :
    ∃ n : ℕ, ∀ t > 1 / 2, stepCount ρ t x' y' ≤ n * (stepCount ρ t x y + 1) := by
  obtain ⟨n, hn⟩ := exists_not_steps hQ hR hxy x' y'
  exact ⟨n, fun t ht => steps_le_mul hQ hR (le_of_lt ht)
    (fun j => (steps_iff_le_stepCount hQ hR ht hxy.le j).1) hn _
    ((steps_iff_le_stepCount hQ hR ht h _).2 le_rfl)⟩

/-- The number of steps between two different levels goes to infinity as `t` decreases to `1/2`. -/
theorem tendsto_stepCount (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {x y : X}
    (hxy : 1 / 2 < ρ.binary x y) :
    Tendsto (fun t => (stepCount ρ t x y : ℝ)) (𝓝[>] (1 / 2)) atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun k => ?_)
  obtain ⟨t₀, h1, h2⟩ := exists_level hQ hR k hxy
  filter_upwards [Ioc_mem_nhdsGT h1] with t ht
  exact (steps_iff_le_stepCount hQ hR ht.1 hxy.le k).1 (h2 t ht.2)

/-! ### Existence -/

/-- An additive measure of distance: for `ρ(b, a) > 1/2` there is a function `L ≥ 0` on the pairs
with `ρ(x, y) ≥ 1/2` that is additive, depends only on `ρ(x, y)`, and is positive if
`ρ(x, y) > 1/2`. -/
theorem exists_distance (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {a b : X}
    (hab : 1 / 2 < ρ.binary b a) : ∃ L : X → X → ℝ,
      (∀ x y z, 1 / 2 ≤ ρ.binary x y → 1 / 2 ≤ ρ.binary y z → L x z = L x y + L y z) ∧
      (∀ x y x' y', 1 / 2 ≤ ρ.binary x y → ρ.binary x y = ρ.binary x' y' → L x y = L x' y') ∧
      ∀ x y, 1 / 2 < ρ.binary x y → 0 < L x y := by
  let U : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (1 / 2))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] (1 / 2) := Ultrafilter.of_le _
  have hgt : ∀ᶠ t in (U : Filter ℝ), 1 / 2 < t := hU self_mem_nhdsWithin
  have hinf : Tendsto (fun t => (stepCount ρ t b a : ℝ)) U atTop :=
    (tendsto_stepCount hQ hR hab).mono_left hU
  have hinv : Tendsto (fun t => (1 : ℝ) / stepCount ρ t b a) U (𝓝 0) := by
    simp only [one_div]
    exact hinf.inv_tendsto_atTop
  have hone : ∀ᶠ t in (U : Filter ℝ), (1 : ℝ) ≤ stepCount ρ t b a := hinf.eventually_ge_atTop 1
  have hlim : ∀ x y, ∃ l : ℝ, 1 / 2 ≤ ρ.binary x y →
      Tendsto (fun t => (stepCount ρ t x y : ℝ) / stepCount ρ t b a) U (𝓝 l) := by
    intro x y
    by_cases hxy : 1 / 2 ≤ ρ.binary x y
    swap
    · exact ⟨0, fun h => absurd h hxy⟩
    obtain ⟨n, hn⟩ := exists_stepCount_le hQ hR hab hxy
    have hmem : ∀ᶠ t in (U : Filter ℝ),
        (stepCount ρ t x y : ℝ) / stepCount ρ t b a ∈ Set.Icc (0 : ℝ) (2 * n) := by
      filter_upwards [hgt, hone] with t ht h1
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by linarith)]
      have h2 : (stepCount ρ t x y : ℝ) ≤ n * (stepCount ρ t b a + 1) := by exact_mod_cast hn t ht
      have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds'
      (U.map fun t => (stepCount ρ t x y : ℝ) / stepCount ρ t b a) hmem
    exact ⟨l, fun _ => hl⟩
  choose L hL using hlim
  refine ⟨L, fun x y z hxy hyz => ?_, fun x y x' y' hxy h => ?_, fun x y hxy => ?_⟩
  · have h1 := ((hL x y hxy).add (hL y z hyz))
    have h2 := h1.add hinv
    rw [add_zero] at h2
    refine tendsto_nhds_unique (hL x z (hQ.half_le_trans hxy hyz))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_)
    · filter_upwards [hgt, hone] with t ht h3
      have h4 : (stepCount ρ t x y : ℝ) + stepCount ρ t y z ≤ stepCount ρ t x z := by
        exact_mod_cast (stepCount_add hQ hR ht hxy hyz).1
      rw [← add_div]
      gcongr
    · filter_upwards [hgt, hone] with t ht h3
      have h4 : (stepCount ρ t x z : ℝ) ≤ stepCount ρ t x y + stepCount ρ t y z + 1 := by
        exact_mod_cast (stepCount_add hQ hR ht hxy hyz).2
      rw [← add_div, ← add_div]
      gcongr
  · refine tendsto_nhds_unique (hL x y hxy) ((hL x' y' (h ▸ hxy)).congr' ?_)
    filter_upwards [hgt] with t ht
    rw [stepCount_congr hQ hR ht h]
  · obtain ⟨n, hn⟩ := exists_stepCount_le hQ hR hxy hab.le
    have h1 := ((hL x y hxy.le).add hinv).const_mul (n : ℝ)
    rw [add_zero] at h1
    have h2 : (1 : ℝ) ≤ n * L x y := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [hgt, hone] with t ht h3
      have h4 : (stepCount ρ t b a : ℝ) ≤ n * (stepCount ρ t x y + 1) := by exact_mod_cast hn t ht
      rw [← add_div, ← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      exact h4
    by_contra! h3
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- **Debreu's theorem, existence** (Strzalecki, (A.1), p. 169): with Richness and the Quadruple
condition there is `v` with `ρ(x, y) ≥ ρ(z, w)` iff `v(x) - v(y) ≥ v(z) - v(w)`. -/
theorem claim_A_3_3_debreu (hQ : QuadrupleCondition ρ) (hR : Richness ρ) :
    ∃ v : X → ℝ, DifferenceRep v ρ := by
  classical
  by_cases hne : ∃ a b, 1 / 2 < ρ.binary b a
  swap
  · push Not at hne
    have h1 : ∀ x y, ρ.binary x y = 1 / 2 := fun x y =>
      le_antisymm (hne y x) (by linarith [ρ.binary_add x y, hne x y])
    exact ⟨fun _ => 0, fun x y z w => by simp only [h1, le_refl]⟩
  obtain ⟨a, b, hab⟩ := hne
  obtain ⟨L, hadd, hcongr, hpos⟩ := exists_distance hQ hR hab
  let v : X → ℝ := fun x => if 1 / 2 ≤ ρ.binary x a then L x a else - L a x
  have hge : ∀ x y, ¬ 1 / 2 ≤ ρ.binary x y → 1 / 2 ≤ ρ.binary y x := fun x y h =>
    (half_le_total ρ x y).resolve_left h
  have hv : ∀ x y, 1 / 2 ≤ ρ.binary x y → v x - v y = L x y := by
    intro x y hxy
    by_cases hx : 1 / 2 ≤ ρ.binary x a <;> by_cases hy : 1 / 2 ≤ ρ.binary y a <;>
      simp only [v, hx, hy, ↓reduceIte]
    · linarith [hadd x y a hxy hy]
    · linarith [hadd x a y hx (hge _ _ hy)]
    · exact absurd (hQ.half_le_trans hxy hy) hx
    · linarith [hadd a x y (hge _ _ hx) hxy]
  have hmono : ∀ x y z w, 1 / 2 ≤ ρ.binary z w → ρ.binary z w < ρ.binary x y →
      v z - v w < v x - v y := by
    intro x y z w h1 h2
    obtain ⟨u, hu⟩ := hR y y x (ρ.binary z w) (by rwa [ρ.binary_self]) h2.le
    have hxu : 1 / 2 < ρ.binary x u := by
      by_contra! h3
      have h4 := (hQ.half_le_iff u x y).1 (by linarith [ρ.binary_add x u])
      linarith
    rw [hv z w h1, hv x y (h1.trans h2.le), hadd x u y hxu.le (hu ▸ h1), hcongr z w u y h1 hu.symm]
    linarith [hpos x u hxu]
  have hzero : ∀ x y, 1 / 2 ≤ ρ.binary x y → 0 ≤ v x - v y := by
    intro x y h
    rcases h.eq_or_lt with h1 | h1
    · have h2 := hadd y y y (ρ.binary_self y).ge (ρ.binary_self y).ge
      rw [hv x y h, hcongr x y y y h (h1.symm.trans (ρ.binary_self y).symm)]
      linarith
    · rw [hv x y h]
      exact (hpos x y h1).le
  have hlt : ∀ x y z w, ρ.binary z w < ρ.binary x y → v z - v w < v x - v y := by
    intro x y z w h
    by_cases h1 : 1 / 2 ≤ ρ.binary z w
    · exact hmono x y z w h1 h
    have h1' := hge _ _ h1
    by_cases h2 : 1 / 2 ≤ ρ.binary x y
    · have h3 := hmono w z z z (ρ.binary_self z).ge
        (by rw [ρ.binary_self]; linarith [ρ.binary_add z w, not_le.1 h1])
      linarith [hzero x y h2]
    · have h3 := hmono w z y x (hge _ _ h2) (by rw [binary_swap ρ x y, binary_swap ρ z w]; linarith)
      linarith
  have heq : ∀ x y z w, ρ.binary z w = ρ.binary x y → v z - v w = v x - v y := by
    intro x y z w h
    by_cases h1 : 1 / 2 ≤ ρ.binary z w
    · rw [hv z w h1, hv x y (h ▸ h1), hcongr z w x y h1 h]
    · have h2 := hge _ _ h1
      have h3 : ρ.binary w z = ρ.binary y x := by
        rw [binary_swap ρ z w, h, binary_swap ρ x y]
      have h4 := (hv w z h2).trans ((hcongr w z y x h2 h3).trans (hv y x (h3 ▸ h2)).symm)
      linarith
  refine ⟨v, fun x y z w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases h.eq_or_lt with h1 | h1
    · exact (heq x y z w h1).le
    · exact (hlt x y z w h1).le
  · by_contra! h1
    exact absurd (hlt z w x y h1) (not_lt.2 h)

/-! ### Uniqueness -/

/-- **The number of steps in terms of utility**: if `ρ(p, q) > 1/2`, then `n` steps of the level
`ρ(p, q)` lead from `y` to `x` iff `n (v(p) - v(q)) ≤ v(x) - v(y)`. -/
theorem DifferenceRep.steps_iff {v : X → ℝ} (h : DifferenceRep v ρ) (hR : Richness ρ) {p q : X}
    (hpq : 1 / 2 < ρ.binary p q) {n : ℕ} : ∀ {x y : X},
      Steps ρ (ρ.binary p q) n x y ↔ n * (v p - v q) ≤ v x - v y := by
  induction n with
  | zero => intro x y; rw [steps_zero, h.half_le_iff, Nat.cast_zero, zero_mul, sub_nonneg]
  | succ n ih =>
    intro x y
    have hs : 0 < v p - v q := sub_pos.2 (h.half_lt_iff.1 hpq)
    have hn : (0 : ℝ) ≤ n * (v p - v q) := mul_nonneg (Nat.cast_nonneg n) hs.le
    rw [steps_succ, Nat.cast_succ]
    constructor
    · rintro ⟨z, h1, h2⟩
      rw [ih] at h2
      rw [h] at h1
      linarith
    · intro h1
      obtain ⟨z, hz⟩ := hR y y x (ρ.binary p q) (by rw [ρ.binary_self]; exact hpq.le)
        ((h x y p q).2 (by linarith))
      refine ⟨z, hz.ge, ih.2 ?_⟩
      linarith [h.eq_iff.1 hz]

/-- **Debreu's theorem, uniqueness of `v`** (Strzalecki, Theorem 3.21, p. 38), in the ordinal form:
under Richness two representations differ by a positive affine transformation. No continuity is
assumed. -/
theorem claim_A_3_3_debreu_unique {v₁ v₂ : X → ℝ} (h₁ : DifferenceRep v₁ ρ)
    (h₂ : DifferenceRep v₂ ρ) (hR : Richness ρ) :
    ∃ α > 0, ∃ β : ℝ, ∀ x, v₂ x = α * v₁ x + β := by
  have hQ : QuadrupleCondition ρ :=
    claim_3_6_quadruple_necessary (hasFechnerRep_iff.2 ⟨v₁, h₁⟩)
  by_cases hne : ∃ a b, 1 / 2 < ρ.binary b a
  swap
  · push Not at hne
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact ⟨1, one_pos, 0, fun x => (hX.false x).elim⟩
    · have h0 : ∀ x, 1 / 2 ≤ ρ.binary x x₀ ∧ 1 / 2 ≤ ρ.binary x₀ x := fun x =>
        ⟨by linarith [ρ.binary_add x x₀, hne x x₀], by linarith [ρ.binary_add x x₀, hne x₀ x]⟩
      refine ⟨1, one_pos, v₂ x₀ - v₁ x₀, fun x => ?_⟩
      linarith [h₁.half_le_iff.1 (h0 x).1, h₁.half_le_iff.1 (h0 x).2, h₂.half_le_iff.1 (h0 x).1,
        h₂.half_le_iff.1 (h0 x).2]
  obtain ⟨a, b, hab⟩ := hne
  have hd₁ : 0 < v₁ b - v₁ a := sub_pos.2 (h₁.half_lt_iff.1 hab)
  have hd₂ : 0 < v₂ b - v₂ a := sub_pos.2 (h₂.half_lt_iff.1 hab)
  -- for small steps the two numbers of steps differ by less than one
  have key : ∀ x c, v₁ c ≤ v₁ x →
      (v₁ x - v₁ c) * (v₂ b - v₂ a) = (v₁ b - v₁ a) * (v₂ x - v₂ c) := by
    intro x c hx
    have hx' : v₂ c ≤ v₂ x := h₂.half_le_iff.1 (h₁.half_le_iff.2 hx)
    by_contra hcon
    have hc := abs_pos.2 (sub_ne_zero.2 hcon)
    have hM : 0 < (v₁ b - v₁ a) + (v₁ x - v₁ c) := by linarith
    -- a step whose size in terms of `v₂` is small
    obtain ⟨k, hk⟩ := exists_nat_gt (((v₁ b - v₁ a) + (v₁ x - v₁ c)) * (v₂ b - v₂ a) /
      |(v₁ x - v₁ c) * (v₂ b - v₂ a) - (v₁ b - v₁ a) * (v₂ x - v₂ c)|)
    obtain ⟨t₀, ht₀, hlev⟩ := exists_level hQ hR k hab
    obtain ⟨p, hp⟩ := hR a a b (min t₀ (ρ.binary b a))
      (by rw [ρ.binary_self]; exact le_min ht₀.le hab.le) (min_le_right _ _)
    have hpa : 1 / 2 < ρ.binary p a := by rw [hp]; exact lt_min ht₀ hab
    have hs₁ : 0 < v₁ p - v₁ a := sub_pos.2 (h₁.half_lt_iff.1 hpa)
    have hs₂ : 0 < v₂ p - v₂ a := sub_pos.2 (h₂.half_lt_iff.1 hpa)
    have hkb := (h₂.steps_iff hR hpa).1 (hlev _ (hp ▸ min_le_left _ _))
    rw [div_lt_iff₀ hc] at hk
    have hsmall : ((v₁ b - v₁ a) + (v₁ x - v₁ c)) * (v₂ p - v₂ a) <
        |(v₁ x - v₁ c) * (v₂ b - v₂ a) - (v₁ b - v₁ a) * (v₂ x - v₂ c)| := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [Nat.cast_zero, zero_mul] at hk
        exact absurd hk (not_lt.2 (by positivity))
      · have hk1 : (0 : ℝ) < k := Nat.cast_pos.2 hk0
        have h3 := mul_le_mul_of_nonneg_left hkb hM.le
        by_contra! h4
        have h5 := mul_le_mul_of_nonneg_left h4 hk1.le
        linarith
    -- comparison of the two numbers of steps
    have hcomp : ∀ y c, v₁ c ≤ v₁ y →
        |(v₁ y - v₁ c) * (v₂ p - v₂ a) - (v₂ y - v₂ c) * (v₁ p - v₁ a)| ≤
          (v₁ p - v₁ a) * (v₂ p - v₂ a) := by
      intro y c hy
      have hiff : ∀ n : ℕ, n * (v₁ p - v₁ a) ≤ v₁ y - v₁ c ↔ n * (v₂ p - v₂ a) ≤ v₂ y - v₂ c :=
        fun n => by rw [← h₁.steps_iff hR hpa, h₂.steps_iff hR hpa]
      have hn1 := Nat.floor_le (div_nonneg (sub_nonneg.2 hy) hs₁.le)
      have hn2 := Nat.lt_floor_add_one ((v₁ y - v₁ c) / (v₁ p - v₁ a))
      set n := ⌊(v₁ y - v₁ c) / (v₁ p - v₁ a)⌋₊
      rw [le_div_iff₀ hs₁] at hn1
      rw [div_lt_iff₀ hs₁] at hn2
      have hn3 := (hiff n).1 hn1
      have hn4 : v₂ y - v₂ c < (n + 1) * (v₂ p - v₂ a) := by
        by_contra! h6
        have h7 := (hiff (n + 1)).2 (by push_cast; exact h6)
        push_cast at h7
        linarith
      rw [abs_le]
      constructor <;> nlinarith
    have hx1 := abs_le.1 (hcomp x c hx)
    have hb1 := abs_le.1 (hcomp b a (by linarith))
    have h8 : |(v₁ x - v₁ c) * (v₂ b - v₂ a) - (v₁ b - v₁ a) * (v₂ x - v₂ c)| * (v₁ p - v₁ a) ≤
        ((v₁ b - v₁ a) + (v₁ x - v₁ c)) * (v₂ p - v₂ a) * (v₁ p - v₁ a) := by
      have h9 : 0 ≤ v₁ x - v₁ c := by linarith
      rw [← abs_of_pos hs₁, ← abs_mul, abs_of_pos hs₁, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx1.1 hd₁.le,
        mul_le_mul_of_nonneg_left hx1.2 hd₁.le, mul_le_mul_of_nonneg_left hb1.1 h9,
        mul_le_mul_of_nonneg_left hb1.2 h9]
    exact absurd (le_of_mul_le_mul_right h8 hs₁) (not_le.2 hsmall)
  refine ⟨(v₂ b - v₂ a) / (v₁ b - v₁ a), div_pos hd₂ hd₁,
    v₂ a - (v₂ b - v₂ a) / (v₁ b - v₁ a) * v₁ a, fun x => ?_⟩
  have h1 : (v₁ x - v₁ a) * (v₂ b - v₂ a) = (v₁ b - v₁ a) * (v₂ x - v₂ a) := by
    rcases le_total (v₁ a) (v₁ x) with h | h
    · exact key x a h
    · linarith [key a x h]
  field_simp
  linarith

/-! ### Continuity of `F` -/

/-- **A converse of the intermediate value theorem** (Strzalecki, p. 169): a strictly increasing
function on a subset `D` of the real line whose values form an interval is continuous on `D`. The
set `D` does not have to be an interval. -/
theorem claim_A_3_3_monotone_continuous {F : ℝ → ℝ} {D : Set ℝ} (hF : StrictMonoOn F D)
    (h : (F '' D).OrdConnected) : ContinuousOn F D := by
  intro d hd
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_cases h1 : ∃ d₁ ∈ D, F d₁ ≤ b
    · obtain ⟨d₁, hd₁, hb₁⟩ := h1
      obtain ⟨q, hq₁, hq₂⟩ := exists_between hb
      obtain ⟨e, he, rfl⟩ := h.out ⟨d₁, hd₁, rfl⟩ ⟨d, hd, rfl⟩ ⟨hb₁.trans hq₁.le, hq₂.le⟩
      have hed : e < d := (hF.lt_iff_lt he hd).1 hq₂
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hed)]
        with t ht het
      exact hq₁.trans (hF he ht het)
    · push Not at h1
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact h1 t ht
  · by_cases h1 : ∃ d₁ ∈ D, b ≤ F d₁
    · obtain ⟨d₁, hd₁, hb₁⟩ := h1
      obtain ⟨q, hq₁, hq₂⟩ := exists_between hb
      obtain ⟨e, he, rfl⟩ := h.out ⟨d, hd, rfl⟩ ⟨d₁, hd₁, rfl⟩ ⟨hq₁.le, hq₂.le.trans hb₁⟩
      have hed : d < e := (hF.lt_iff_lt hd he).1 hq₁
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hed)]
        with t ht het
      exact (hF ht he het).trans hq₂
    · push Not at h1
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact h1 t ht

/-- **Under Richness the binary choice probabilities form an interval** (Strzalecki, pp. 169-170).
The four cases of the book are not needed. -/
theorem claim_A_3_3_interval (hR : Richness ρ) :
    {r | ∃ x y, ρ.binary x y = r}.OrdConnected := by
  have key : ∀ x y q, 1 / 2 ≤ q → q ≤ ρ.binary x y → ∃ x y, ρ.binary x y = q := by
    intro x y q h1 h2
    obtain ⟨w, hw⟩ := hR y y x q (by rwa [ρ.binary_self]) h2
    exact ⟨w, y, hw⟩
  refine ⟨?_⟩
  rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ q ⟨h1, h2⟩
  rcases le_total (1 / 2) q with h | h
  · exact key z w q h h2
  · obtain ⟨a, b, hab⟩ := key y x (1 - q) (by linarith) (by rw [binary_swap ρ x y]; linarith)
    exact ⟨b, a, by rw [binary_swap ρ a b, hab]; ring⟩

/-- **Under Richness the function `F` of every Fechnerian representation is continuous** on its
domain. -/
theorem FechnerRep.continuousOn {v : X → ℝ} {F : ℝ → ℝ} (h : FechnerRep v F ρ)
    (hR : Richness ρ) : ContinuousOn F (utilityDifferences v) := by
  refine claim_A_3_3_monotone_continuous h.strictMonoOn ?_
  convert claim_A_3_3_interval hR using 1
  ext r
  constructor
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
    exact ⟨x, y, h.binary_eq x y⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨_, ⟨x, y, rfl⟩, (h.binary_eq x y).symm⟩

/-! ### Theorem 3.21 -/

/-- **Theorem 3.21** (Debreu 1958; Strzalecki, p. 38), first part: if `ρ` satisfies Richness, then
it has a continuous Fechnerian representation if and only if it satisfies the Quadruple
condition. -/
theorem theorem_3_21 (hR : Richness ρ) : HasContinuousFechnerRep ρ ↔ QuadrupleCondition ρ := by
  refine ⟨fun h => claim_3_6_quadruple_necessary h.hasFechnerRep, fun hQ => ?_⟩
  obtain ⟨v, hv⟩ := claim_A_3_3_debreu hQ hR
  obtain ⟨F, hF⟩ := hv.exists_fechnerRep
  exact ⟨v, F, hF, hF.continuousOn hR⟩

/-- **Theorem 3.21** (Debreu 1958; Strzalecki, p. 38), second part: if `ρ` satisfies Richness and
`(v₁, F₁)`, `(v₂, F₂)` are Fechnerian representations of `ρ`, then `v₂ = α v₁ + β` for some `α > 0`
and `β`, and `F₂(α t) = F₁(t)` for all `t` in the set `D₁` of differences of `v₁`. The two
representations need not be assumed continuous. -/
theorem theorem_3_21_unique (hR : Richness ρ) {v₁ v₂ : X → ℝ} {F₁ F₂ : ℝ → ℝ}
    (h₁ : FechnerRep v₁ F₁ ρ) (h₂ : FechnerRep v₂ F₂ ρ) : ∃ α > 0, ∃ β : ℝ,
      (∀ x, v₂ x = α * v₁ x + β) ∧ ∀ t ∈ utilityDifferences v₁, F₂ (α * t) = F₁ t := by
  obtain ⟨α, hα, β, h⟩ := claim_A_3_3_debreu_unique h₁.differenceRep h₂.differenceRep hR
  refine ⟨α, hα, β, h, ?_⟩
  rintro _ ⟨x, y, rfl⟩
  rw [← h₁.binary_eq, h₂.binary_eq, h, h]
  congr 1
  ring

end Strzalecki.FechnerTransitivity

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Scott's theorem

Strzalecki, *Stochastic Choice Theory*, Axiom 3.22 and Theorem 3.23 (pp. 38-39) and Appendix A.3.4
(p. 170): for a finite set `X`, `ρ` has a Fechnerian representation iff it satisfies the Quadruple
condition and Acyclicity.

* The book cites Scott (1964). The proof here uses the theorem of the alternative with integer
  coefficients of Chambers and Echenique (`integer_marked`).
* The theorem needs a finite set `X`, which the book says only in the text before Axiom 3.22. For
  `X = ℤ × ℤ` with the lexicographic order it is false (`theorem_3_23_printed_false`).
* Acyclicity implies the Quadruple condition, for every set `X`
  (`claim_3_6_acyclicity_quadruple`), so for finite `X` Acyclicity alone is enough
  (`theorem_3_23_acyclicity`).
-/

namespace Strzalecki.FechnerTransitivity

open Strzalecki.RandomUtility

universe u

variable {X : Type u} {ρ : SCF X}

/-! ### Forms of Acyclicity -/

/-- Acyclicity for sequences with an arbitrary finite index set and an arbitrary last index. -/
theorem Acyclicity.of_fintype (h : Acyclicity ρ) {J : Type*} [Finite J] (x y : J → X)
    (f g : Equiv.Perm J) (j₀ : J)
    (hk : ∀ k, k ≠ j₀ → ρ.binary (x (f k)) (y (g k)) ≤ ρ.binary (x k) (y k)) :
    ρ.binary (x j₀) (y j₀) ≤ ρ.binary (x (f j₀)) (y (g j₀)) := by
  classical
  obtain ⟨m, ⟨e₀⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 =>
    (Fin.cast h0 (e₀ j₀)).elim0
  let e : J ≃ Fin (n + 1) := e₀.trans (Equiv.swap (e₀ j₀) (Fin.last n))
  have he : e j₀ = Fin.last n := Equiv.swap_apply_left _ _
  have he' : e.symm (Fin.last n) = j₀ := by rw [← he, Equiv.symm_apply_apply]
  have h1 := h n (fun k => x (e.symm k)) (fun k => y (e.symm k)) (e.symm.trans (f.trans e))
    (e.symm.trans (g.trans e)) fun k hne => by
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hk _ fun h0 => hne (by rw [← he, ← h0, Equiv.apply_symm_apply])
  simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, he'] using h1

/-- Two finite sequences in which every element occurs equally often are rearrangements of each
other. -/
theorem exists_perm_of_card_eq {J : Type*} [Finite J] {a c : J → X}
    (h : ∀ k, Nat.card {j // a j = k} = Nat.card {j // c j = k}) :
    ∃ f : Equiv.Perm J, ∀ j, a (f j) = c j := by
  let e : ∀ k, {j // c j = k} ≃ {j // a j = k} := fun k =>
    (Finite.card_eq.1 (h k).symm).some
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a)), fun j => ?_⟩
  exact (e (c j) ⟨j, rfl⟩).2

/-- **Acyclicity for balanced systems**: if `ρ(a_j, b_j) ≥ ρ(c_j, d_j)` for all `j`, and every
alternative occurs in `a` and `d` together as often as in `b` and `c` together, then there is
equality for all `j`. The proof applies Acyclicity to all pairs and their reversed pairs. -/
theorem Acyclicity.balanced (h : Acyclicity ρ) {J : Type*} [Finite J] {a b c d : J → X}
    (hb : ∀ k, Nat.card {j // a j = k} + Nat.card {j // d j = k} =
      Nat.card {j // b j = k} + Nat.card {j // c j = k})
    (hj : ∀ j, ρ.binary (c j) (d j) ≤ ρ.binary (a j) (b j)) (j : J) :
    ρ.binary (c j) (d j) = ρ.binary (a j) (b j) := by
  have hsum : ∀ (p q : J → X) (k : X), Nat.card {s // Sum.elim p q s = k} =
      Nat.card {j // p j = k} + Nat.card {j // q j = k} := fun p q k => by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.subtypeSum (p := fun s => Sum.elim p q s = k))
  obtain ⟨f, hf⟩ := exists_perm_of_card_eq (a := Sum.elim a d) (c := Sum.elim c b) fun k => by
    rw [hsum, hsum, hb, add_comm]
  obtain ⟨g, hg⟩ := exists_perm_of_card_eq (a := Sum.elim b c) (c := Sum.elim d a) fun k => by
    rw [hsum, hsum, ← hb, add_comm]
  have h1 := h.of_fintype (Sum.elim a d) (Sum.elim b c) f g (Sum.inl j) fun s _ => by
    rw [hf, hg]
    rcases s with i | i
    · exact hj i
    · change ρ.binary (b i) (a i) ≤ ρ.binary (d i) (c i)
      rw [binary_swap ρ (a i) (b i), binary_swap ρ (c i) (d i)]
      linarith [hj i]
  rw [hf, hg] at h1
  exact le_antisymm (hj j) h1

/-- **Acyclicity implies the Quadruple condition**, for every set `X`. So the Quadruple condition
is redundant in Theorem 3.23. -/
theorem claim_3_6_acyclicity_quadruple (h : Acyclicity ρ) : QuadrupleCondition ρ := by
  classical
  obtain ⟨c, hcard⟩ : ∃ c : X → X → ℕ, ∀ (p : Fin 2 → X) (k : X),
      Nat.card {j // p j = k} = c (p 0) k + c (p 1) k := by
    refine ⟨fun x k => if x = k then 1 else 0, fun p k => ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  have key : ∀ x y z w, ρ.binary w z ≤ ρ.binary x y → ρ.binary y z ≤ ρ.binary x w := by
    intro x y z w h1
    by_contra! h2
    have h3 := h.balanced (a := ![x, y]) (b := ![y, z]) (c := ![w, x]) (d := ![z, w])
      (fun k => by
        rw [hcard, hcard, hcard, hcard]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring)
      (fun j => by
        fin_cases j
        · exact h1
        · exact h2.le) 1
    exact h2.ne h3
  exact fun x y z w => ⟨key x y z w, key x w z y⟩

/-! ### Necessity -/

/-- Acyclicity holds if `ρ(x, y)` is ordered by the differences `v(x) - v(y)` of a function `v` with
values in an ordered group. -/
theorem acyclicity_of_group {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {v : X → G} (h : ∀ x y z w, ρ.binary z w ≤ ρ.binary x y ↔ v z - v w ≤ v x - v y) :
    Acyclicity ρ := by
  intro n x y f g hk
  by_contra! h1
  have h2 : v (x (f (Fin.last n))) - v (y (g (Fin.last n))) <
      v (x (Fin.last n)) - v (y (Fin.last n)) := by
    rw [← not_le, ← h, not_le]
    exact h1
  have h3 : ∑ k, (v (x (f k)) - v (y (g k))) < ∑ k, (v (x k) - v (y k)) := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨Fin.last n, Finset.mem_univ _, h2⟩
    by_cases hkn : k = Fin.last n
    · rw [hkn]
      exact h2.le
    · exact (h _ _ _ _).1 (hk k hkn)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp f fun k => v (x k),
    Equiv.sum_comp g fun k => v (y k)] at h3
  exact lt_irrefl _ h3

/-- **Acyclicity is necessary** (Strzalecki, p. 39: "plug it into the representation and see what
happens"), for every set `X`. -/
theorem claim_3_6_acyclicity_necessary (h : HasFechnerRep ρ) : Acyclicity ρ := by
  obtain ⟨v, hv⟩ := hasFechnerRep_iff.1 h
  exact acyclicity_of_group hv

/-! ### Theorem 3.23 -/

/-- **Scott's theorem in the form (A.2)** (Strzalecki, p. 170): if `X` is finite and `ρ` satisfies
Acyclicity, there is `v` with `ρ(x, y) ≥ ρ(z, w)` iff `v(x) - v(y) ≥ v(z) - v(w)`. -/
theorem claim_A_3_4_scott [Finite X] (h : Acyclicity ρ) : ∃ v : X → ℝ, DifferenceRep v ρ := by
  classical
  cases nonempty_fintype X
  let I := {q : (X × X) × (X × X) // ρ.binary q.2.1 q.2.2 ≤ ρ.binary q.1.1 q.1.2}
  let B : I → X → ℚ := fun i k => (if i.1.1.1 = k then 1 else 0) + (if i.1.2.2 = k then 1 else 0) -
    (if i.1.1.2 = k then 1 else 0) - (if i.1.2.1 = k then 1 else 0)
  let s : I → Prop := fun i => ρ.binary i.1.2.1 i.1.2.2 < ρ.binary i.1.1.1 i.1.1.2
  have hone : ∀ (x : X) (v : X → ℝ), ∑ k, ((if x = k then (1 : ℚ) else 0 : ℚ) : ℝ) * v k = v x :=
    fun x v => by
      rw [Finset.sum_eq_single x (fun k _ hk => by simp [hk.symm]) (by simp)]
      simp
  have hB : ∀ (i : I) (v : X → ℝ), (fun k => (B i k : ℝ)) ⬝ᵥ v =
      v i.1.1.1 + v i.1.2.2 - v i.1.1.2 - v i.1.2.1 := fun i v => by
    simp only [B, dotProduct, Rat.cast_sub, Rat.cast_add, sub_mul, add_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hone]
  have halt := CE.Foundations.integer_marked ℝ B s
  by_cases hex : ∃ θ : X → ℝ, (∀ i, ¬ s i → 0 ≤ (fun k => (B i k : ℝ)) ⬝ᵥ θ) ∧
      ∀ i, s i → 0 < (fun k => (B i k : ℝ)) ⬝ᵥ θ
  · obtain ⟨v, h1, h2⟩ := hex
    refine ⟨v, fun x y z w => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
    · have h4 : 0 ≤ (fun k => (B ⟨((x, y), (z, w)), h3⟩ k : ℝ)) ⬝ᵥ v := by
        by_cases hs : s ⟨((x, y), (z, w)), h3⟩
        · exact (h2 _ hs).le
        · exact h1 _ hs
      rw [hB] at h4
      dsimp only at h4
      linarith
    · by_contra! h4
      have h5 := h2 ⟨((z, w), (x, y)), h4.le⟩ h4
      rw [hB] at h5
      dsimp only at h5
      linarith
  · exfalso
    obtain ⟨m, hm, i₀, hs, hi₀⟩ := not_not.1 fun h1 => hex (halt.2 h1)
    let J := Σ i : I, Fin (m i)
    have hcard : ∀ (p : I → X) (k : X), (Nat.card {j : J // p j.1 = k} : ℚ) =
        ∑ i, (m i : ℚ) * if p i = k then 1 else 0 := fun p k => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := h.balanced (J := J) (a := fun j => j.1.1.1.1) (b := fun j => j.1.1.1.2)
      (c := fun j => j.1.1.2.1) (d := fun j => j.1.1.2.2) (fun k => by
        have h2 := hm k
        simp only [B, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
        rw [← Nat.cast_inj (R := ℚ)]
        push_cast
        rw [hcard fun i => i.1.1.1, hcard fun i => i.1.2.2, hcard fun i => i.1.1.2,
          hcard fun i => i.1.2.1]
        linarith) (fun j => j.1.2) ⟨i₀, ⟨0, hi₀⟩⟩
    exact absurd h1 (ne_of_lt hs)

/-- For finite `X`, **Acyclicity alone characterizes the Fechnerian model**. -/
theorem theorem_3_23_acyclicity [Finite X] : HasFechnerRep ρ ↔ Acyclicity ρ :=
  ⟨claim_3_6_acyclicity_necessary, fun h => hasFechnerRep_iff.2 (claim_A_3_4_scott h)⟩

/-- **Theorem 3.23** (Scott 1964; Strzalecki, p. 39), for finite `X`: `ρ` has a Fechnerian
representation if and only if it satisfies the Quadruple condition and Acyclicity. -/
theorem theorem_3_23 [Finite X] :
    HasFechnerRep ρ ↔ QuadrupleCondition ρ ∧ Acyclicity ρ :=
  ⟨fun h => ⟨claim_3_6_quadruple_necessary h, claim_3_6_acyclicity_necessary h⟩,
    fun h => theorem_3_23_acyclicity.2 h.2⟩

/-- **Theorem 3.23 is false for infinite `X`** (as printed, the statement does not restrict `X`):
on `ℤ × ℤ` with the lexicographic order let `ρ(x, y)` be a strictly increasing function of the
vector `x - y`. The Quadruple condition and Acyclicity hold, but there is no Fechnerian
representation. The set `X` is countable and all binary probabilities are strictly between zero and
one. -/
theorem theorem_3_23_printed_false : ∃ ρ : SCF (ℤ ×ₗ ℤ),
    (∀ x y, 0 < ρ.binary x y ∧ ρ.binary x y < 1) ∧ QuadrupleCondition ρ ∧ Acyclicity ρ ∧
      ¬ HasFechnerRep ρ := by
  have : Countable (ℤ ×ₗ ℤ) := inferInstanceAs (Countable (ℤ × ℤ))
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (ℤ ×ₗ ℤ) ℚ
  let φ : ℤ ×ₗ ℤ → ℝ := fun a => squash ((e a : ℝ) - (e (-a) : ℝ))
  have hφ : StrictMono φ := fun a b hab => by
    refine squash_strictMono ?_
    have h1 : (e a : ℝ) < e b := Rat.cast_lt.2 (e.strictMono hab)
    have h2 : (e (-b) : ℝ) < e (-a) := Rat.cast_lt.2 (e.strictMono (neg_lt_neg hab))
    linarith
  obtain ⟨ρ, hρ⟩ := exists_scf_of_binary (fun x y => φ (x - y)) (fun x y => (squash_pos _).le)
    fun x y => by
      have h1 : squash ((e (y - x) : ℝ) - (e (-(y - x)) : ℝ)) =
          1 - squash ((e (x - y) : ℝ) - (e (-(x - y)) : ℝ)) := by
        rw [← squash_neg, neg_sub y x, neg_sub x y, neg_sub]
      dsimp only [φ]
      rw [h1]
      ring
  have hord : ∀ x y z w, ρ.binary z w ≤ ρ.binary x y ↔ z - w ≤ x - y := fun x y z w => by
    rw [hρ, hρ]
    exact hφ.le_iff_le
  have hac : Acyclicity ρ := acyclicity_of_group (v := id) hord
  refine ⟨ρ, fun x y => by rw [hρ]; exact ⟨squash_pos _, squash_lt_one _⟩,
    claim_3_6_acyclicity_quadruple hac, hac, fun h => ?_⟩
  obtain ⟨v, hv⟩ := hasFechnerRep_iff.1 h
  have heq : ∀ x y z w : ℤ ×ₗ ℤ, z - w = x - y → v z - v w = v x - v y := fun x y z w h1 =>
    hv.eq_iff.1 (le_antisymm ((hord _ _ _ _).2 h1.le) ((hord _ _ _ _).2 h1.ge))
  have hlt : ∀ x y : ℤ ×ₗ ℤ, x < y → v x < v y := fun x y h1 => by
    have h2 := hv.lt_iff (x := y) (y := x) (z := x) (w := x)
    rw [sub_self, sub_pos, ← not_le, hord, not_le, sub_self, sub_pos] at h2
    exact h2.1 h1
  let a : ℤ → ℤ ×ₗ ℤ := fun n => toLex (0, n)
  have hstep : ∀ n : ℕ, v (a n) - v (a 0) = n * (v (a 1) - v (a 0)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := heq (a 1) (a 0) (a (n + 1 : ℕ)) (a n) (by
        simp only [a, ← toLex_sub, Prod.mk_sub_mk]
        push_cast
        simp)
      push_cast at h1 ih ⊢
      linarith
  have h1 : 0 < v (a 1) - v (a 0) := sub_pos.2 (hlt _ _ (by simp [a, Prod.Lex.toLex_lt_toLex]))
  obtain ⟨n, hn⟩ := Archimedean.arch (v (toLex (1, 0)) - v (a 0)) h1
  rw [nsmul_eq_mul, ← hstep] at hn
  have h2 := hlt (a n) (toLex (1, 0)) (by simp [a, Prod.Lex.toLex_lt_toLex])
  linarith

end Strzalecki.FechnerTransitivity

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Identification of additive random utility with i.i.d. shocks

Strzalecki, *Stochastic Choice Theory*, Section 3.2.2 with Proposition 3.10 (p. 32), Appendix A.3.2
(p. 168), and the statement on p. 37 that i.i.d. ARU with a positive density is Fechnerian.

* `PositiveDensity μ`: the common distribution `μ` of the shocks has an everywhere positive density.
  For finite `X` this is the notion of Section 1.6 for the joint distribution of the shocks
  (`hasPositiveDensity_iff_law`).
* `differenceCDF μ` is the distribution function `F` of the difference of two shocks.
* Proposition 3.10 follows from the uniqueness part of Theorem 3.21, as in the book: a continuous
  `F` and an interval of utilities give Richness.
-/

namespace Strzalecki.FechnerTransitivity

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-! ### Positive density -/

/-- The distribution `μ` on the real line has an **everywhere positive density** (Strzalecki,
p. 16, for the common distribution of i.i.d. shocks). -/
def PositiveDensity (μ : Measure ℝ) : Prop :=
  ∃ f : ℝ → ENNReal, Measurable f ∧ (∀ t, 0 < f t) ∧ μ = volume.withDensity f

theorem PositiveDensity.absolutelyContinuous {μ : Measure ℝ} (h : PositiveDensity μ) :
    μ ≪ volume := by
  obtain ⟨f, -, -, rfl⟩ := h
  exact withDensity_absolutelyContinuous _ _

theorem PositiveDensity.volume_absolutelyContinuous {μ : Measure ℝ} (h : PositiveDensity μ) :
    volume ≪ μ := by
  obtain ⟨f, hf, h0, rfl⟩ := h
  exact withDensity_absolutelyContinuous' hf.aemeasurable (ae_of_all _ fun t => (h0 t).ne')

/-- A distribution has a positive density iff it has the same null sets as Lebesgue measure. -/
theorem positiveDensity_iff {μ : Measure ℝ} [IsFiniteMeasure μ] :
    PositiveDensity μ ↔ μ ≪ volume ∧ volume ≪ μ := by
  refine ⟨fun h => ⟨h.absolutelyContinuous, h.volume_absolutelyContinuous⟩, fun ⟨h1, h2⟩ => ?_⟩
  let g := μ.rnDeriv volume
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have h3 : ∀ᵐ t ∂(volume : Measure ℝ), 0 < g t := h2.ae_le (Measure.rnDeriv_pos h1)
  refine ⟨fun t => if 0 < g t then g t else 1,
    Measurable.ite (measurableSet_lt measurable_const hg) hg measurable_const, fun t => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact one_pos
  · refine (Measure.withDensity_rnDeriv_eq _ _ h1).symm.trans (withDensity_congr_ae ?_)
    exact h3.mono fun t ht => (ite_eq_left ht).symm

/-- Normal distributions have positive densities. -/
theorem positiveDensity_gaussian (m : ℝ) {s : NNReal} (hs : s ≠ 0) :
    PositiveDensity (gaussianReal m s) :=
  positiveDensity_iff.2
    ⟨gaussianReal_absolutelyContinuous m hs, gaussianReal_absolutelyContinuous' m hs⟩

/-- For finite nonempty `X` and i.i.d. shocks, the joint distribution of the shocks has a positive
density, as on p. 16 of the book, iff their common distribution has one. -/
theorem hasPositiveDensity_iff_law [Fintype X] [Nonempty X] {P : Measure Ω} {μ : Measure ℝ}
    {ε : Ω → X → ℝ} (h : IIDShocks P μ ε) (hε : ∀ x, Measurable fun ω => ε ω x) :
    HasPositiveDensity P ε ↔ PositiveDensity μ := by
  have := h.isProb
  have := h.indep.isProbabilityMeasure
  rw [positiveDensity_iff]
  constructor
  · intro h1
    obtain ⟨h2, h3⟩ := hasPositiveDensity_iff.1 h1
    obtain ⟨x⟩ := ‹Nonempty X›
    have hm : Measurable ε := measurable_pi_iff.2 hε
    have h4 : P.map (fun ω => ε ω x) = (P.map ε).map fun e => e x :=
      (Measure.map_map (measurable_pi_apply x) hm).symm
    constructor
    · rw [← h.law x, h4]
      exact (h2.map (measurable_pi_apply x)).trans
        (Measure.quasiMeasurePreserving_eval (fun _ => volume) x).absolutelyContinuous
    · classical
      refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
      rw [← h.law x, h4, Measure.map_apply (measurable_pi_apply x) hN] at hN0
      have h5 := h3 hN0
      have h6 : (fun e : X → ℝ => e x) ⁻¹' N =
          Set.univ.pi fun y => if y = x then N else Set.univ := by
        ext e
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
        refine ⟨fun he y => ?_, fun he => by simpa using he x⟩
        split_ifs with hy
        · exact hy ▸ he
        · trivial
      rw [h6, volume_pi, Measure.pi_pi, Finset.prod_eq_zero_iff] at h5
      obtain ⟨y, -, hy⟩ := h5
      split_ifs at hy with hyx
      · exact hy
      · simp at hy
  · rintro ⟨h1, h2⟩
    exact hasPositiveDensity_of_independent h.indep hε (fun x => by rwa [h.law x])
      fun x => by rwa [h.law x]

/-! ### The distribution of the difference -/

theorem differenceCDF_eq_gap (μ : Measure ℝ) : differenceCDF μ = StochasticRisk.gap μ := rfl

/-- The distribution function of the difference is continuous if the shocks have a density. -/
theorem continuous_differenceCDF {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    Continuous (differenceCDF μ) := by
  have : NullSingletonClass μ := ⟨fun x => hμ (measure_singleton x)⟩
  exact StochasticRisk.continuous_gap μ

/-- **"The function `F` is strictly increasing since `ε` has a positive density (why?)"**
(Strzalecki, p. 168). -/
theorem claim_A_3_2_strictMono {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : PositiveDensity μ) :
    StrictMono (differenceCDF μ) := by
  have := hμ.volume_absolutelyContinuous.isOpenPosMeasure
  exact StochasticRisk.gap_strictMono μ

/-- The distribution of the difference `ε(y) - ε(x)` of two independent shocks. -/
noncomputable def differenceLaw (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map fun p => p.2 - p.1

theorem isProbabilityMeasure_differenceLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (differenceLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem differenceLaw_real_Iic (μ : Measure ℝ) (t : ℝ) :
    (differenceLaw μ).real (Set.Iic t) = differenceCDF μ t := by
  rw [differenceLaw, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  rfl

/-- `F` determines the distribution of the difference of the shocks. -/
theorem differenceLaw_eq_iff {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    differenceLaw μ = differenceLaw ν ↔ differenceCDF μ = differenceCDF ν := by
  have := isProbabilityMeasure_differenceLaw μ
  have := isProbabilityMeasure_differenceLaw ν
  constructor <;> intro h
  · funext t
    rw [← differenceLaw_real_Iic, ← differenceLaw_real_Iic, h]
  · refine Measure.eq_of_cdf _ _ ?_
    refine StieltjesFunction.ext fun t => ?_
    rw [cdf_eq_real, cdf_eq_real, differenceLaw_real_Iic, differenceLaw_real_Iic, h]

theorem tendsto_differenceCDF (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Filter.Tendsto (differenceCDF μ) Filter.atTop (nhds 1) := by
  have := isProbabilityMeasure_differenceLaw μ
  refine (tendsto_cdf_atTop (differenceLaw μ)).congr fun t => ?_
  rw [cdf_eq_real, differenceLaw_real_Iic]

/-! ### I.i.d. ARU with a positive density is Fechnerian -/

/-- **"A canonical Fechnerian model is i.i.d. ARU with positive density"** (Strzalecki, p. 37): `F`
is the distribution function of the difference of two shocks. -/
theorem claim_3_6_iid_fechnerian {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ}
    {ρ : SCF X} (h : IIDARURep P μ v ε ρ) (hμ : PositiveDensity μ) :
    FechnerRep v (differenceCDF μ) ρ := by
  have := h.iid.isProb
  exact ⟨equation_3_3 h, (claim_A_3_2_strictMono hμ).strictMonoOn _,
    fun k _ => claim_3_2_symmetric hμ.absolutelyContinuous k⟩

/-- I.i.d. ARU models with a positive density exist for every `v` and every set `X`. -/
theorem claim_3_6_iid_instance (v : X → ℝ) : ∃ ρ : SCF X,
    IIDARURep (Measure.infinitePi fun _ : X => gaussianReal 0 1) (gaussianReal 0 1) v
      (fun e => e) ρ ∧ PositiveDensity (gaussianReal 0 1) ∧
        FechnerRep v (differenceCDF (gaussianReal 0 1)) ρ := by
  obtain ⟨ρ, h⟩ := claim_3_2_probit (one_ne_zero (α := NNReal)) v
  have h1 := positiveDensity_gaussian 0 (one_ne_zero (α := NNReal))
  exact ⟨ρ, h, h1, claim_3_6_iid_fechnerian h h1⟩

/-- A continuous `F` and an interval of utilities give Richness. -/
theorem FechnerRep.richness {v : X → ℝ} {F : ℝ → ℝ} {ρ : SCF X} (h : FechnerRep v F ρ)
    (hF : Continuous F) (hv : (Set.range v).OrdConnected) : Richness ρ := by
  intro x y z α h1 h2
  have h3 : ContinuousOn (fun s => F (s - v y)) (Set.uIcc (v x) (v z)) := by fun_prop
  rw [h.binary_eq] at h1 h2
  obtain ⟨s, hs, hα⟩ := intermediate_value_uIcc h3
    (Set.mem_uIcc_of_le h1 h2 : α ∈ Set.uIcc (F (v x - v y)) (F (v z - v y)))
  obtain ⟨w, rfl⟩ := hv.uIcc_subset ⟨x, rfl⟩ ⟨z, rfl⟩ hs
  exact ⟨w, by rw [h.binary_eq, ← hα]⟩

/-! ### Proposition 3.10 -/

/-- **Proposition 3.10** (Strzalecki, p. 32): let `ρ` have two i.i.d. ARU representations with
positive densities, with utilities `v₁`, `v₂` and difference distribution functions `F₁`, `F₂`. If
the range of `v₁` is an interval, then `v₂ = α v₁ + β` with `α > 0`, and `F₂(t) = F₁(α⁻¹ t)` for all
`t ∈ {v₂(x) - v₂(y) : x, y ∈ X}`. (The book asks for a nontrivial interval. For a single point the
statement holds too; nontriviality makes `α` and `β` unique, see `proposition_3_10_scale`.) -/
theorem proposition_3_10 {P₁ : Measure Ω} {P₂ : Measure Ω'} {μ₁ μ₂ : Measure ℝ} {v₁ v₂ : X → ℝ}
    {ε₁ : Ω → X → ℝ} {ε₂ : Ω' → X → ℝ} {ρ : SCF X} (h₁ : IIDARURep P₁ μ₁ v₁ ε₁ ρ)
    (h₂ : IIDARURep P₂ μ₂ v₂ ε₂ ρ) (hμ₁ : PositiveDensity μ₁) (hμ₂ : PositiveDensity μ₂)
    (hv : (Set.range v₁).OrdConnected) : ∃ α > 0, ∃ β : ℝ, (∀ x, v₂ x = α * v₁ x + β) ∧
      ∀ t ∈ utilityDifferences v₂, differenceCDF μ₂ t = differenceCDF μ₁ (α⁻¹ * t) := by
  have := h₁.iid.isProb
  have hF₁ := claim_3_6_iid_fechnerian h₁ hμ₁
  obtain ⟨α, hα, β, h, hF⟩ := theorem_3_21_unique
    (hF₁.richness (continuous_differenceCDF hμ₁.absolutelyContinuous) hv) hF₁
    (claim_3_6_iid_fechnerian h₂ hμ₂)
  refine ⟨α, hα, β, h, ?_⟩
  rintro _ ⟨x, y, rfl⟩
  have h1 : v₂ x - v₂ y = α * (v₁ x - v₁ y) := by rw [h, h]; ring
  rw [h1, hF _ (sub_mem_utilityDifferences v₁ x y), inv_mul_cancel_left₀ hα.ne']

/-- The numbers `α` and `β` of Proposition 3.10 are unique if `v₁` is not constant. -/
theorem proposition_3_10_scale {v₁ v₂ : X → ℝ} (hne : ∃ x y, v₁ x ≠ v₁ y) {α β α' β' : ℝ}
    (h : ∀ x, v₂ x = α * v₁ x + β) (h' : ∀ x, v₂ x = α' * v₁ x + β') : α = α' ∧ β = β' := by
  obtain ⟨x, y, hxy⟩ := hne
  have h1 : (α - α') * (v₁ x - v₁ y) = 0 := by linarith [h x, h y, h' x, h' y]
  have h2 : α = α' := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hxy))
  refine ⟨h2, ?_⟩
  have := h x
  rw [h' x, h2] at this
  linarith

/-- An affine image of a distribution with a density has a density. -/
theorem map_affine_absolutelyContinuous {μ : Measure ℝ} (hμ : μ ≪ volume) {α : ℝ} (hα : α ≠ 0)
    (c : ℝ) : μ.map (fun t => α * t + c) ≪ volume := by
  refine (hμ.map (by fun_prop : Measurable fun t => α * t + c)).trans ?_
  have h1 : (volume : Measure ℝ).map (fun t => α * t + c) =
      ((volume : Measure ℝ).map (α * ·)).map (· + c) :=
    (Measure.map_map (g := fun t => t + c) (f := fun t => α * t) (by fun_prop)
      (by fun_prop)).symm
  rw [h1, Real.map_volume_mul_left hα, Measure.map_smul, map_add_right_eq_self]
  · exact Measure.smul_absolutelyContinuous
  · fun_prop

/-- **The transformations of Proposition 3.10 are possible, and the mean of the shocks cancels out**
(Strzalecki, p. 32): if `v + ε` represents `ρ`, then so does `(α v + β) + (α ε + c)` for all `α > 0`
and all `β`, `c`. -/
theorem claim_3_2_affine {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ}
    {ρ : SCF X} (h : IIDARURep P μ v ε ρ) {α : ℝ} (hα : 0 < α) (β c : ℝ) :
    IIDARURep P (μ.map fun t => α * t + c) (fun x => α * v x + β) (fun ω x => α * ε ω x + c)
      ρ := by
  have hm := fun x => measurable_pi_iff.1 h.aru.measurable x
  have := h.iid.isProb
  have hlaw : ∀ x, P.map (fun ω => α * ε ω x + c) = μ.map fun t => α * t + c := fun x => by
    rw [← h.iid.law x, Measure.map_map (by fun_prop) (hm x)]
    rfl
  have hind : iIndepFun (fun x ω => α * ε ω x + c) P :=
    h.iid.indep.comp (fun _ t => α * t + c) fun _ => by fun_prop
  refine ⟨⟨⟨h.aru.ru.isProb, measurable_pi_iff.2 fun x => ?_, fun A x hx => ?_⟩, ?_⟩,
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance, hind, hlaw⟩
  · exact ((hm x).const_mul α).add_const c |>.const_add _
  · rw [h.aru.ru.prob_eq A x hx]
    congr 1
    ext ω
    simp only [argmaxEvent, Set.mem_ofPred_eq]
    refine forall₂_congr fun y _ => ?_
    constructor
    · intro h1
      linarith [mul_le_mul_of_nonneg_left h1 hα.le]
    · intro h1
      exact le_of_mul_le_mul_left (by linarith) hα
  · refine isSmooth_of_independent hind (fun x => ((hm x).const_mul α).add_const c) fun x => ?_
    rw [hlaw x]
    exact map_affine_absolutelyContinuous (h.law_absolutelyContinuous x) hα.ne' c

/-- An instance of Proposition 3.10 on the real line: `v₁(x) = x` with standard normal shocks and
`v₂(x) = 2 x + 1` with normal shocks of variance `4`. -/
theorem proposition_3_10_instance : ∃ (ρ : SCF ℝ) (P : Measure (ℝ → ℝ)) (ε₁ ε₂ : (ℝ → ℝ) → ℝ → ℝ),
    IIDARURep P (gaussianReal 0 1) (fun x => x) ε₁ ρ ∧
    IIDARURep P (gaussianReal 0 4) (fun x => 2 * x + 1) ε₂ ρ ∧
      PositiveDensity (gaussianReal 0 1) ∧ PositiveDensity (gaussianReal 0 4) ∧
        (Set.range fun x : ℝ => x).OrdConnected := by
  obtain ⟨ρ, h, hd, -⟩ := claim_3_6_iid_instance (fun x : ℝ => x)
  have h1 := claim_3_2_affine h two_pos 1 0
  have h2 : (gaussianReal 0 1).map (fun t => 2 * t + 0) = gaussianReal 0 4 := by
    simp only [add_zero]
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    refine NNReal.coe_injective ?_
    norm_num
  rw [h2] at h1
  refine ⟨ρ, _, _, _, h, h1, hd, positiveDensity_gaussian 0 (by norm_num), ?_⟩
  rw [Set.range_id']
  exact Set.ordConnected_univ

/-! ### Appendix A.3.2: weaker results without the interval -/

/-- **Appendix A.3.2 (i)** (Strzalecki, p. 168): if two i.i.d. ARU representations have the same
distribution function of the shock differences, `F₁ = F₂`, with a positive density, then the
utilities differ by a constant. The set `X` need not be finite. -/
theorem claim_A_3_2_same_shocks {P₁ : Measure Ω} {P₂ : Measure Ω'} {μ₁ μ₂ : Measure ℝ}
    {v₁ v₂ : X → ℝ} {ε₁ : Ω → X → ℝ} {ε₂ : Ω' → X → ℝ} {ρ : SCF X}
    (h₁ : IIDARURep P₁ μ₁ v₁ ε₁ ρ) (h₂ : IIDARURep P₂ μ₂ v₂ ε₂ ρ) (hμ : PositiveDensity μ₁)
    (hF : differenceCDF μ₁ = differenceCDF μ₂) : ∃ β : ℝ, ∀ x, v₂ x = v₁ x + β := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => (hX.false x).elim⟩
  have := h₁.iid.isProb
  refine ⟨v₂ x₀ - v₁ x₀, fun x => ?_⟩
  have h1 := (equation_3_3 h₁ x x₀).symm.trans (equation_3_3 h₂ x x₀)
  rw [← hF] at h1
  linarith [(claim_A_3_2_strictMono hμ).injective h1]

/-- **Appendix A.3.2 (ii)** (Strzalecki, p. 168): if the utilities are the same, then `F₁` and `F₂`
coincide on the set of utility differences. -/
theorem claim_A_3_2_same_utility {P₁ : Measure Ω} {P₂ : Measure Ω'} {μ₁ μ₂ : Measure ℝ}
    {v : X → ℝ} {ε₁ : Ω → X → ℝ} {ε₂ : Ω' → X → ℝ} {ρ : SCF X} (h₁ : IIDARURep P₁ μ₁ v ε₁ ρ)
    (h₂ : IIDARURep P₂ μ₂ v ε₂ ρ) :
    Set.EqOn (differenceCDF μ₁) (differenceCDF μ₂) (utilityDifferences v) := by
  rintro _ ⟨x, y, rfl⟩
  rw [← equation_3_3 h₁, ← equation_3_3 h₂]

/-- **For finite `X` a Fechnerian representation is not unique up to affine transformations**
(Strzalecki, p. 168: only "weaker results can be obtained in the finite `X` case"): the utilities
`(3, 1, 0)` and `(4, 1, 0)` represent the same `ρ`. -/
theorem claim_A_3_2_finite_not_unique : ∃ ρ : SCF (Fin 3), (∃ F, FechnerRep ![3, 1, 0] F ρ) ∧
    (∃ F, FechnerRep ![4, 1, 0] F ρ) ∧
      ¬ ∃ α β : ℝ, ∀ x, (![4, 1, 0] : Fin 3 → ℝ) x = α * (![3, 1, 0] : Fin 3 → ℝ) x + β := by
  obtain ⟨ρ, h, -⟩ := fechnerRep_instance (![3, 1, 0] : Fin 3 → ℝ)
  refine ⟨ρ, ⟨_, h⟩, differenceRep_iff.1 fun x y z w => ?_, ?_⟩
  · rw [h.differenceRep]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> norm_num
  · rintro ⟨α, β, h1⟩
    have h2 := h1 0
    have h3 := h1 1
    have h4 := h1 2
    simp at h2 h3 h4
    linarith

end Strzalecki.FechnerTransitivity

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Models that are Fechnerian and models that are not

Strzalecki, *Stochastic Choice Theory*, Section 3.6 (pp. 36-38): Examples 3.17 and 3.18, Richness
and the size of `X`, random utility without a Fechnerian representation, and the claim that for
finite `X` every Fechnerian model is an i.i.d. ARU model.

* The two step functions of Examples 3.17 and 3.18 do not have the shape of Definition 3.16. That
  the models are not Fechnerian for any other `v` and `F` needs enough variation in `v`: three
  alternatives in a suitable position (`example_3_17`, `example_3_18`). Without it the models can be
  Fechnerian (`example_3_17_degenerate`, `example_3_18_two_levels`).
* "This condition [Richness] implies that `X` is infinite" fails if `ρ(x, y) = 1/2` for all pairs;
  otherwise it is true (`claim_3_6_richness_infinite`).
* "When `X` is finite, all Fechnerian models can be written" as i.i.d. ARU with a positive density
  is false (`claim_3_6_finite_printed_false`): two independent copies of a random variable are close
  to each other too often (`difference_concentration`). It is true for two alternatives
  (`claim_3_6_two_options`).
-/

namespace Strzalecki.FechnerTransitivity

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u} {ρ : SCF X}

/-! ### The shape of the psychometric function -/

/-- **"An S-shaped `F` leads to an S-shaped psychometric function"** (Strzalecki, p. 37), if the
perceived strength of the stimulus `x` is linear, `v(x) = α x + β` with `α > 0`: if `F` is convex to
the left and concave to the right of zero, then `ρ(·, y)` is convex to the left and concave to the
right of `y`. (For a general increasing `v` this fails already for the normal distribution function;
see `example_1_15_s_shape_printed_false` in the first project.) -/
theorem claim_3_6_s_shape {ρ : SCF ℝ} {F : ℝ → ℝ} {α β : ℝ} (hα : 0 < α)
    (h : FechnerRep (fun x => α * x + β) F ρ) (h1 : ConvexOn ℝ (Set.Iic 0) F)
    (h2 : ConcaveOn ℝ (Set.Ici 0) F) (y : ℝ) :
    ConvexOn ℝ (Set.Iic y) (fun x => ρ.binary x y) ∧
      ConcaveOn ℝ (Set.Ici y) fun x => ρ.binary x y := by
  have h3 : ∀ x, ρ.binary x y = F (α * (x - y)) := fun x => by
    rw [h.binary_eq]
    congr 1
    ring
  have h4 : ∀ a b x z : ℝ, a + b = 1 →
      α * (a * x + b * z - y) = a * (α * (x - y)) + b * (α * (z - y)) := fun a b x z hab => by
    linear_combination α * y * hab
  simp only [h3]
  refine ⟨⟨convex_Iic y, fun x hx z hz a b ha hb hab => ?_⟩,
    ⟨convex_Ici y, fun x hx z hz a b ha hb hab => ?_⟩⟩
  · have h5 := h1.2 (mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.2 hx) : α * (x - y) ≤ 0)
      (mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.2 hz) : α * (z - y) ≤ 0) ha hb hab
    simp only [smul_eq_mul] at h5 ⊢
    rwa [h4 a b x z hab]
  · have h5 := h2.2 (mul_nonneg hα.le (sub_nonneg.2 hx) : 0 ≤ α * (x - y))
      (mul_nonneg hα.le (sub_nonneg.2 hz) : 0 ≤ α * (z - y)) ha hb hab
    simp only [smul_eq_mul] at h5 ⊢
    rwa [h4 a b x z hab]

/-! ### Example 3.17: just-noticeable difference -/

/-- The step function of **Example 3.17** (Strzalecki, p. 37). The book does not define it at `±δ`;
here the value there is `1/2`. -/
noncomputable def jndF (δ t : ℝ) : ℝ := if t < -δ then 0 else if t ≤ δ then 1 / 2 else 1

theorem jndF_neg {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) : jndF δ (-t) = 1 - jndF δ t := by
  unfold jndF
  split_ifs <;> linarith

theorem jndF_of_abs_le {δ t : ℝ} (h : |t| ≤ δ) : jndF δ t = 1 / 2 := by
  have h1 := abs_le.1 h
  simp only [jndF, not_lt.2 h1.1, h1.2, ↓reduceIte]

theorem jndF_of_lt {δ t : ℝ} (hδ : 0 ≤ δ) (h : δ < t) : jndF δ t = 1 := by
  have h1 : ¬ t < -δ := by linarith
  simp only [jndF, h1, not_le.2 h, ↓reduceIte]

/-- The model of just-noticeable differences exists for every `v` and every threshold `δ ≥ 0`. -/
theorem claim_3_6_jnd_exists (v : X → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ ρ : SCF X, ∀ x y, ρ.binary x y = jndF δ (v x - v y) := by
  refine exists_scf_of_binary _ (fun x y => ?_) fun x y => ?_
  · unfold jndF
    split_ifs <;> norm_num
  · rw [← neg_sub (v x) (v y), jndF_neg hδ]
    ring

/-- **Example 3.17** (Strzalecki, p. 37): the model of just-noticeable differences is not
Fechnerian, for any choice of `v` and `F`, if there are three alternatives such that `x` cannot be
told from `y` and `y` not from `z`, but `x` can be told from `z`. -/
theorem example_3_17 {v : X → ℝ} {δ : ℝ} (hρ : ∀ x y, ρ.binary x y = jndF δ (v x - v y))
    (hδ : 0 ≤ δ) {x y z : X} (hxy : |v x - v y| ≤ δ) (hyz : |v y - v z| ≤ δ)
    (hxz : δ < v x - v z) : ¬ HasFechnerRep ρ := fun h => by
  obtain ⟨w, hw⟩ := hasFechnerRep_iff.1 h
  have h1 : w y = w x :=
    le_antisymm (hw.half_le_iff.1 (by rw [hρ, jndF_of_abs_le hxy]))
      (hw.half_le_iff.1 (by rw [hρ, jndF_of_abs_le (abs_sub_comm (v x) (v y) ▸ hxy)]))
  have h2 : w z = w y :=
    le_antisymm (hw.half_le_iff.1 (by rw [hρ, jndF_of_abs_le hyz]))
      (hw.half_le_iff.1 (by rw [hρ, jndF_of_abs_le (abs_sub_comm (v y) (v z) ▸ hyz)]))
  have h3 := hw.half_lt_iff.1 (by rw [hρ, jndF_of_lt hδ hxz]; norm_num : 1 / 2 < ρ.binary x z)
  linarith

/-- An instance of Example 3.17: the real line with `v(x) = x` and any `δ > 0`. -/
theorem example_3_17_instance {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : SCF ℝ,
    (∀ x y, ρ.binary x y = jndF δ (x - y)) ∧ ¬ HasFechnerRep ρ := by
  obtain ⟨ρ, h⟩ := claim_3_6_jnd_exists (id : ℝ → ℝ) hδ.le
  have h1 : |δ| ≤ δ := (abs_of_pos hδ).le
  exact ⟨ρ, h, example_3_17 h hδ.le (x := 2 * δ) (y := δ) (z := 0)
    (by simpa only [id, two_mul, add_sub_cancel_right] using h1) (by simpa only [id, sub_zero])
    (by simp only [id]; linarith)⟩

/-- If no two alternatives can be told apart, then the model of Example 3.17 is Fechnerian, with a
constant utility. -/
theorem example_3_17_degenerate {v : X → ℝ} {δ : ℝ}
    (hρ : ∀ x y, ρ.binary x y = jndF δ (v x - v y)) (h : ∀ x y, |v x - v y| ≤ δ) :
    HasFechnerRep ρ :=
  hasFechnerRep_iff.2 ⟨fun _ => 0, fun x y z w => by
    simp only [hρ, jndF_of_abs_le (h _ _), le_refl]⟩

/-- **Semiorders** (Strzalecki, p. 37; Luce 1956): in Example 3.17 the relation "`x` is always
chosen over `y`" is a semiorder: it is irreflexive, and `x P y`, `z P w` imply `x P w` or `z P y`,
and `x P y`, `y P z` imply `x P w` or `w P z` for every `w`. -/
theorem claim_3_6_semiorder {v : X → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hρ : ∀ x y, ρ.binary x y = jndF δ (v x - v y)) :
    (∀ x, ρ.binary x x ≠ 1) ∧
    (∀ x y z w, ρ.binary x y = 1 → ρ.binary z w = 1 → ρ.binary x w = 1 ∨ ρ.binary z y = 1) ∧
    ∀ x y z w, ρ.binary x y = 1 → ρ.binary y z = 1 → ρ.binary x w = 1 ∨ ρ.binary w z = 1 := by
  have h1 : ∀ x y, ρ.binary x y = 1 ↔ δ < v x - v y := fun x y => by
    rw [hρ]
    refine ⟨fun h => ?_, jndF_of_lt hδ⟩
    by_contra! h2
    unfold jndF at h
    split_ifs at h <;> norm_num at h
  simp only [h1, ne_eq]
  refine ⟨fun x => by rw [sub_self]; exact not_lt.2 hδ, fun x y z w h2 h3 => ?_,
    fun x y z w h2 h3 => ?_⟩
  · by_contra! h4
    linarith [h4.1, h4.2]
  · by_contra! h4
    linarith [h4.1, h4.2]

/-- **Interval orders** (Strzalecki, p. 37): if the threshold `δ(y) ≥ 0` depends on the alternative,
the relation `x P y :⇔ v(x) - v(y) > δ(y)` is still an interval order: it is irreflexive, and
`x P y`, `z P w` imply `x P w` or `z P y`. The second property of semiorders can fail. -/
theorem claim_3_6_interval_order :
    (∀ (v δ : X → ℝ), (∀ x, 0 ≤ δ x) → (∀ x, ¬ δ x < v x - v x) ∧
      ∀ x y z w, δ y < v x - v y → δ w < v z - v w → δ w < v x - v w ∨ δ y < v z - v y) ∧
    ∃ v δ : Fin 4 → ℝ, (∀ x, 0 ≤ δ x) ∧ ∃ x y z w, δ y < v x - v y ∧ δ z < v y - v z ∧
      ¬ δ w < v x - v w ∧ ¬ δ z < v w - v z := by
  constructor
  · refine fun v δ hδ => ⟨fun x => by rw [sub_self]; exact not_lt.2 (hδ x), fun x y z w h1 h2 => ?_⟩
    by_contra! h3
    linarith [h3.1, h3.2]
  · refine ⟨![2, 1, 0, 0], ![0, 0, 0, 5], fun x => ?_, 0, 1, 2, 3, ?_⟩
    · fin_cases x <;> norm_num
    · norm_num

/-! ### Example 3.18: the constant-error model -/

/-- The step function of **Example 3.18** (Strzalecki, p. 37), with error probability `p`. -/
noncomputable def constantErrorF (p t : ℝ) : ℝ :=
  if t < 0 then p else if t = 0 then 1 / 2 else 1 - p

theorem constantErrorF_neg (p t : ℝ) : constantErrorF p (-t) = 1 - constantErrorF p t := by
  unfold constantErrorF
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 : ¬ -t < 0 := by linarith
    have h2 : -t ≠ 0 := by linarith
    simp only [h, h1, h2, ↓reduceIte]
  · norm_num
  · have h1 : ¬ t < 0 := by linarith
    simp only [neg_lt_zero.2 h, h1, h.ne', ↓reduceIte, sub_sub_cancel]

theorem constantErrorF_of_pos (p : ℝ) {t : ℝ} (h : 0 < t) : constantErrorF p t = 1 - p := by
  simp only [constantErrorF, not_lt.2 h.le, h.ne', ↓reduceIte]

/-- The constant-error model exists for every `v` and every `p ∈ [0, 1]`. -/
theorem claim_3_6_constant_error_exists (v : X → ℝ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ ρ : SCF X, ∀ x y, ρ.binary x y = constantErrorF p (v x - v y) := by
  refine exists_scf_of_binary _ (fun x y => ?_) fun x y => ?_
  · unfold constantErrorF
    split_ifs <;> linarith
  · rw [← neg_sub (v x) (v y), constantErrorF_neg]
    ring

/-- **Example 3.18** (Strzalecki, p. 37): the constant-error model with `0 < p < 1/2` is not
Fechnerian, for any choice of `v` and `F`, if `v` takes at least three values. -/
theorem example_3_18 {v : X → ℝ} {p : ℝ} (hp : p < 1 / 2)
    (hρ : ∀ x y, ρ.binary x y = constantErrorF p (v x - v y)) {x y z : X} (hxy : v y < v x)
    (hyz : v z < v y) : ¬ HasFechnerRep ρ := fun h => by
  obtain ⟨w, hw⟩ := hasFechnerRep_iff.1 h
  have h1 : ρ.binary x y = 1 - p := by rw [hρ, constantErrorF_of_pos p (sub_pos.2 hxy)]
  have h2 : ρ.binary x z = 1 - p := by rw [hρ, constantErrorF_of_pos p (by linarith)]
  have h3 : ρ.binary y z = 1 - p := by rw [hρ, constantErrorF_of_pos p (sub_pos.2 hyz)]
  have h4 := hw.eq_iff.1 (h1.trans h2.symm)
  have h5 := hw.half_lt_iff.1 (by rw [h3]; linarith : 1 / 2 < ρ.binary y z)
  linarith

/-- An instance of Example 3.18: three alternatives with utilities `2, 1, 0`. -/
theorem example_3_18_instance {p : ℝ} (h0 : 0 < p) (hp : p < 1 / 2) : ∃ ρ : SCF (Fin 3),
    (∀ x y, ρ.binary x y =
      constantErrorF p ((![2, 1, 0] : Fin 3 → ℝ) x - (![2, 1, 0] : Fin 3 → ℝ) y)) ∧
      ¬ HasFechnerRep ρ := by
  obtain ⟨ρ, h⟩ := claim_3_6_constant_error_exists (![2, 1, 0] : Fin 3 → ℝ) h0.le (by linarith)
  exact ⟨ρ, h, example_3_18 hp h (x := 0) (y := 1) (z := 2) (by simp) (by simp)⟩

/-- With only two utility levels, here `0` and `1`, the constant-error model is Fechnerian. -/
theorem example_3_18_two_levels {v : X → ℝ} {p : ℝ} (hp : p < 1 / 2)
    (hρ : ∀ x y, ρ.binary x y = constantErrorF p (v x - v y)) (hv : ∀ x, v x = 0 ∨ v x = 1) :
    HasFechnerRep ρ := by
  have h1 : constantErrorF p 1 = 1 - p := constantErrorF_of_pos p one_pos
  have h2 : constantErrorF p (-1) = p := by rw [constantErrorF_neg, h1]; ring
  have h3 : constantErrorF p 0 = 1 / 2 := by simp [constantErrorF]
  have h4 : p < 1 - p := by linarith
  have h5 : 1 / 2 < 1 - p := by linarith
  refine hasFechnerRep_iff.2 ⟨v, fun x y z w => ?_⟩
  rw [hρ, hρ]
  rcases hv x with hx | hx <;> rcases hv y with hy | hy <;> rcases hv z with hz | hz <;>
    rcases hv w with hw | hw <;> rw [hx, hy, hz, hw] <;>
    simp only [sub_self, sub_zero, zero_sub, h1, h2, h3] <;>
    constructor <;> intro h <;> linarith

/-! ### Richness and the size of `X` -/

/-- **Richness implies that `X` is infinite** (Strzalecki, p. 38), if `ρ(x, y) ≠ 1/2` for some
pair. -/
theorem claim_3_6_richness_infinite (hR : Richness ρ) (h : ∃ x y, ρ.binary x y ≠ 1 / 2) :
    Infinite X := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, 1 / 2 < ρ.binary x y := by
    obtain ⟨x, y, h⟩ := h
    rcases lt_or_gt_of_ne h with h1 | h1
    · exact ⟨y, x, by rw [binary_swap ρ x y]; linarith⟩
    · exact ⟨x, y, h1⟩
  have h1 : Set.Icc (1 / 2) (ρ.binary x y) ⊆ Set.range fun w => ρ.binary w y := fun r hr => by
    obtain ⟨w, hw⟩ := hR y y x r (by rw [ρ.binary_self]; exact hr.1) hr.2
    exact ⟨w, hw⟩
  by_contra hX
  rw [not_infinite_iff_finite] at hX
  exact (Set.Icc_infinite hxy) ((Set.finite_range _).subset h1)

/-- **Richness alone does not imply that `X` is infinite** (Strzalecki, p. 38): with fifty-fifty
choices from all pairs it holds for every `X`, for example with two elements. -/
theorem claim_3_6_richness_infinite_printed_false : ∃ ρ : SCF (Fin 2), Richness ρ := by
  obtain ⟨ρ, hρ⟩ := exists_scf_of_binary (fun _ _ : Fin 2 => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
    fun _ _ => by norm_num
  refine ⟨ρ, fun x y z α h1 h2 => ⟨x, ?_⟩⟩
  rw [hρ] at h1 h2 ⊢
  exact le_antisymm h1 h2

/-! ### Random utility that is not Fechnerian -/

/-- The three cyclic orders of `{0, 1, 2}`. -/
def cyclicOrder : Fin 3 → CE.StochasticChoice.StrictUtility (Fin 3) :=
  ![Equiv.refl _, finRotate 3, (finRotate 3).symm]

/-- **"In general, RU is not Fechnerian"** (Strzalecki, p. 37; Marschak 1959): a random utility
model, also an additive one, without any Fechnerian representation. The three cyclic orders have
probability `1/3` each. -/
theorem claim_3_6_ru_not_fechnerian : ∃ ρ : SCF (Fin 3), HasRU ρ ∧ HasARU ρ ∧
    ¬ HasFechnerRep ρ := by
  let w := mixPreference (fun _ => (1 / 3 : ℝ)) cyclicOrder
  have hd : CE.StochasticChoice.IsPreferenceDistribution w :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have hr := CE.StochasticChoice.inducedSystem_rationalizes w hd
  have hP : ∀ A : Finset (Fin 3), ∀ x ∈ A, (CE.StochasticChoice.inducedSystem w hd).P A x =
      ∑ i with ∀ y ∈ A, cyclicOrder i y ≤ cyclicOrder i x, (1 / 3 : ℝ) := by
    intro A x hx
    refine (hr.2 A trivial x hx).trans ?_
    convert sum_mixPreference (fun _ => (1 / 3 : ℝ)) cyclicOrder fun o => ∀ y ∈ A, o y ≤ o x
  have key : ∀ x y : Fin 3, x ≠ y →
      (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({x, y} : Finset (Fin 3)),
        cyclicOrder i z ≤ cyclicOrder i x).card = 2 →
        1 / 2 < SCF.binary (CE.StochasticChoice.inducedSystem w hd) x y := by
    intro x y hxy hk
    rw [SCF.binary_of_ne _ hxy, hP _ x (Finset.mem_insert_self _ _), Finset.sum_const, hk,
      nsmul_eq_mul]
    norm_num
  have hru := (hasPreferenceRep_iff_hasRU _).1 ⟨_, hr⟩
  refine ⟨_, hru, (proposition_1_12 _).1 hru, fun h => ?_⟩
  obtain ⟨v, hv⟩ := hasFechnerRep_iff.1 h
  have h1 := hv.half_lt_iff.1 (key 1 0 (by decide) (by decide))
  have h2 := hv.half_lt_iff.1 (key 2 1 (by decide) (by decide))
  have h3 := hv.half_lt_iff.1 (key 0 2 (by decide) (by decide))
  linarith

/-! ### Fechnerian models that are not i.i.d. ARU -/

/-- **Two independent copies of a random variable are often close to each other**: if they are
within distance `2d` of each other with probability `q`, then they are within distance `d` with
probability at least `q/5`. -/
theorem difference_concentration (μ : Measure ℝ) [IsProbabilityMeasure μ] {d : ℝ} (hd : 0 < d) :
    (μ.prod μ).real {p | |p.2 - p.1| ≤ 2 * d} ≤ 5 * (μ.prod μ).real {p | |p.2 - p.1| < d} := by
  let A : ℤ → Set ℝ := fun k => {r | ⌊r / d⌋ = k}
  let E : ℤ → Set (ℝ × ℝ) := fun j => {p | ⌊p.2 / d⌋ = ⌊p.1 / d⌋ + j}
  have hfl : Measurable fun r : ℝ => ⌊r / d⌋ := Int.measurable_floor.comp (by fun_prop)
  have hA : ∀ k, MeasurableSet (A k) := fun k => hfl (measurableSet_singleton k)
  have hE : ∀ j, (μ.prod μ) (E j) = ∑' k, μ (A k) * μ (A (k + j)) := by
    intro j
    have h1 : E j = ⋃ k, A k ×ˢ A (k + j) := by
      ext ⟨a, b⟩
      simp only [E, A, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨k, h2, h3⟩ => by rw [h2, h3]⟩
    rw [h1, measure_iUnion (fun k l hkl => ?_) fun k => (hA k).prod (hA _)]
    · simp only [Measure.prod_prod]
    · refine Set.disjoint_left.2 ?_
      rintro ⟨a, b⟩ ⟨h2, -⟩ ⟨h3, -⟩
      exact hkl (h2.symm.trans h3)
  have hsq : ∀ a b : ENNReal, 2 * (a * b) ≤ a * a + b * b := by
    have h1 : ∀ a c : ENNReal, 2 * (a * (a + c)) ≤ a * a + (a + c) * (a + c) := fun a c => by
      have h2 : a * a + (a + c) * (a + c) = 2 * (a * (a + c)) + c * c := by ring
      rw [h2]
      exact le_self_add
    intro a b
    rcases le_total a b with h | h
    · obtain ⟨c, rfl⟩ := exists_add_of_le h
      exact h1 a c
    · obtain ⟨c, rfl⟩ := exists_add_of_le h
      rw [mul_comm (b + c) b, add_comm ((b + c) * (b + c))]
      exact h1 b c
  have hle : ∀ j, (μ.prod μ) (E j) ≤ (μ.prod μ) (E 0) := by
    intro j
    have h0 : ∑' k, μ (A (k + j)) * μ (A (k + j)) = ∑' k, μ (A k) * μ (A k) :=
      (Equiv.addRight j).tsum_eq fun k => μ (A k) * μ (A k)
    have h1 : 2 * (μ.prod μ) (E j) ≤ 2 * (μ.prod μ) (E 0) := by
      rw [hE, hE, ← ENNReal.tsum_mul_left]
      refine (ENNReal.tsum_le_tsum fun k => hsq _ _).trans ?_
      rw [ENNReal.tsum_add, h0, two_mul]
      simp only [add_zero, le_refl]
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h1
  have hcover : {p : ℝ × ℝ | |p.2 - p.1| ≤ 2 * d} ⊆ ⋃ j ∈ Finset.Icc (-2 : ℤ) 2, E j := by
    rintro ⟨a, b⟩ hp
    have h0 : |b - a| ≤ 2 * d := hp
    have h1 := abs_le.1 h0
    have h2 : b / d ≤ a / d + (2 : ℤ) := by
      rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
      push_cast
      linarith
    have h3 : a / d ≤ b / d + (2 : ℤ) := by
      rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
      push_cast
      linarith
    have h4 := Int.floor_le_floor h2
    have h5 := Int.floor_le_floor h3
    rw [Int.floor_add_intCast] at h4 h5
    refine Set.mem_iUnion₂.2 ⟨⌊b / d⌋ - ⌊a / d⌋, Finset.mem_Icc.2 ⟨by linarith, by linarith⟩, ?_⟩
    simp only [E, Set.mem_ofPred_eq]
    ring
  have hE0 : E 0 ⊆ {p : ℝ × ℝ | |p.2 - p.1| < d} := by
    rintro ⟨a, b⟩ h
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor
      ((h : ⌊b / d⌋ = ⌊a / d⌋ + 0).trans (add_zero _))
    rwa [← sub_div, abs_div, abs_of_pos hd, div_lt_one hd] at h1
  have hmain : (μ.prod μ) {p | |p.2 - p.1| ≤ 2 * d} ≤ 5 * (μ.prod μ) {p | |p.2 - p.1| < d} := by
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun j _ => (hle j).trans (measure_mono hE0)).trans ?_
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    norm_num
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _))
    hmain
  rwa [ENNReal.toReal_mul] at h1

/-- In terms of the distribution function `F` of the difference of two i.i.d. shocks with a density:
`2 F(2d) - 1 ≤ 5 (2 F(d) - 1)`. -/
theorem differenceCDF_concentration {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    {d : ℝ} (hd : 0 < d) :
    2 * differenceCDF μ (2 * d) - 1 ≤ 5 * (2 * differenceCDF μ d - 1) := by
  have h1 : ∀ t : ℝ, 0 < t → 2 * differenceCDF μ t - 1 =
      (μ.prod μ).real {p | -t < p.2 - p.1 ∧ p.2 - p.1 ≤ t} := fun t ht => by
    rw [← StochasticRisk.gap_sub_gap μ (by linarith : -t ≤ t), ← differenceCDF_eq_gap,
      claim_3_2_symmetric hμ]
    ring
  have h2 := difference_concentration μ hd
  rw [h1 _ (by linarith), h1 _ hd]
  refine (measureReal_mono fun p hp => abs_le.2 ⟨hp.1.le, hp.2⟩).trans (h2.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono fun p hp => ⟨(abs_lt.1 hp).1, (abs_lt.1 hp).2.le⟩) (by norm_num)

/-- **"When `X` is finite, all Fechnerian models can be written this way"** (as i.i.d. ARU models
with a positive density; Strzalecki, p. 37) **is false**: with three alternatives,
`ρ(x, y) = ρ(y, z) = 0.51` and `ρ(x, z) = 0.9` is Fechnerian, all probabilities are strictly between
zero and one, and no i.i.d. shocks with any density give these probabilities. -/
theorem claim_3_6_finite_printed_false : ∃ ρ : SCF (Fin 3), HasFechnerRep ρ ∧
    (∀ x y, 0 < ρ.binary x y ∧ ρ.binary x y < 1) ∧ ρ.binary 0 1 = 51 / 100 ∧
      ρ.binary 1 2 = 51 / 100 ∧ ρ.binary 0 2 = 9 / 10 ∧ ¬ HasIIDARU ρ := by
  let F : ℝ → ℝ := fun t =>
    1 / 2 + t / 100 + 38 / 100 * max (t - 1) 0 - 38 / 100 * max (-t - 1) 0
  have hF : StrictMono F := fun s t hst => by
    have h1 : max (s - 1) 0 ≤ max (t - 1) 0 := max_le_max (by linarith) le_rfl
    have h2 : max (-t - 1) 0 ≤ max (-s - 1) 0 := max_le_max (by linarith) le_rfl
    dsimp only [F]
    linarith
  have hsymm : ∀ t, F (-t) = 1 - F t := fun t => by
    dsimp only [F]
    rw [neg_neg]
    ring
  have h2 : F 2 = 9 / 10 := by norm_num [F]
  have h1 : F 1 = 51 / 100 := by norm_num [F]
  have h2' : F (-2) = 1 / 10 := by rw [hsymm, h2]; norm_num
  let v : Fin 3 → ℝ := ![2, 1, 0]
  have hv : ∀ x, 0 ≤ v x ∧ v x ≤ 2 := fun x => by fin_cases x <;> norm_num [v]
  have hpos : ∀ x y, 1 / 10 ≤ F (v x - v y) := fun x y => by
    rw [← h2']
    exact hF.monotone (by linarith [(hv x).1, (hv y).2])
  obtain ⟨ρ, hρ⟩ := exists_fechnerian v (hF.strictMonoOn _)
    (by rintro _ ⟨x, y, rfl⟩; linarith [hpos x y]) fun t _ => hsymm t
  have e1 : ρ.binary 0 1 = 51 / 100 := by rw [hρ.binary_eq, ← h1]; congr 1; norm_num [v]
  have e2 : ρ.binary 1 2 = 51 / 100 := by rw [hρ.binary_eq, ← h1]; congr 1; norm_num [v]
  have e3 : ρ.binary 0 2 = 9 / 10 := by rw [hρ.binary_eq, ← h2]; congr 1; norm_num [v]
  have hpos' : ∀ x y, 0 < ρ.binary x y := fun x y => by
    rw [hρ.binary_eq]
    linarith [hpos x y]
  refine ⟨ρ, ⟨v, F, hρ⟩, fun x y => ⟨hpos' x y, by linarith [hpos' y x, ρ.binary_add x y]⟩,
    e1, e2, e3, ?_⟩
  rintro ⟨Ω, m, P, μ, w, ε, h⟩
  have := h.iid.isProb
  have hμ := h.law_absolutelyContinuous 0
  rw [equation_3_3 h] at e1 e2 e3
  have hm := differenceCDF_mono μ
  -- the larger one of the two steps
  obtain ⟨d, hd1, hd2, hd3⟩ : ∃ d, differenceCDF μ d = 51 / 100 ∧ w 0 - w 1 ≤ d ∧
      w 1 - w 2 ≤ d := by
    rcases le_total (w 0 - w 1) (w 1 - w 2) with h3 | h3
    · exact ⟨_, e2, h3, le_rfl⟩
    · exact ⟨_, e1, le_rfl, h3⟩
  have hd : 0 < d := by
    by_contra! h3
    have h4 := hm h3
    rw [hd1, differenceCDF_zero hμ] at h4
    norm_num at h4
  have h5 := hm (by linarith : w 0 - w 2 ≤ 2 * d)
  have h6 := differenceCDF_concentration hμ hd
  rw [hd1] at h6
  rw [e3] at h5
  linarith

/-- **The claim of p. 37 is true for two alternatives**: if `X = {x, y}` and
`0 < ρ(x, y) < 1`, then `ρ` agrees on all pairs with an i.i.d. ARU model with normal shocks, which
have a positive density. -/
theorem claim_3_6_two_options {x y : X} (hX : ∀ z, z = x ∨ z = y) (h0 : 0 < ρ.binary x y)
    (h1 : ρ.binary x y < 1) : ∃ (v : X → ℝ) (τ : SCF X),
      IIDARURep (Measure.infinitePi fun _ : X => gaussianReal 0 1) (gaussianReal 0 1) v
        (fun e => e) τ ∧ PositiveDensity (gaussianReal 0 1) ∧
          ∀ a b, τ.binary a b = ρ.binary a b := by
  classical
  have hμ := positiveDensity_gaussian 0 (one_ne_zero (α := NNReal))
  have hsurj : ∀ q, 1 / 2 ≤ q → q < 1 → ∃ t, differenceCDF (gaussianReal 0 1) t = q := by
    intro q hq hq1
    obtain ⟨T, hT⟩ := ((tendsto_differenceCDF (gaussianReal 0 1)).eventually_const_le hq1).exists
    exact mem_range_of_exists_le_of_exists_ge (continuous_differenceCDF hμ.absolutelyContinuous)
      ⟨0, by rwa [differenceCDF_zero hμ.absolutelyContinuous]⟩ ⟨T, hT⟩
  obtain ⟨t, ht⟩ : ∃ t, differenceCDF (gaussianReal 0 1) t = ρ.binary x y := by
    rcases le_total (1 / 2) (ρ.binary x y) with h | h
    · exact hsurj _ h h1
    · obtain ⟨t, ht⟩ := hsurj (1 - ρ.binary x y) (by linarith) (by linarith)
      exact ⟨-t, by rw [claim_3_2_symmetric hμ.absolutelyContinuous, ht]; ring⟩
  by_cases hxy : x = y
  · have hall : ∀ a b : X, a = b := fun a b => by
      rcases hX a with rfl | rfl <;> rcases hX b with rfl | rfl <;> first | rfl | exact hxy |
        exact hxy.symm
    obtain ⟨τ, hτ, -⟩ := claim_3_6_iid_instance (fun _ : X => (0 : ℝ))
    exact ⟨_, τ, hτ, hμ, fun a b => by rw [hall a b, SCF.binary_self, SCF.binary_self]⟩
  · obtain ⟨τ, hτ, -⟩ := claim_3_6_iid_instance (fun z : X => if z = x then t else 0)
    have h2 : τ.binary x y = ρ.binary x y := by
      rw [equation_3_3 hτ, ← ht]
      simp only [Ne.symm hxy, ↓reduceIte, sub_zero]
    refine ⟨_, τ, hτ, hμ, fun a b => ?_⟩
    rcases hX a with rfl | rfl <;> rcases hX b with rfl | rfl
    · rw [SCF.binary_self, SCF.binary_self]
    · exact h2
    · rw [binary_swap τ b a, h2, binary_swap ρ b a]
    · rw [SCF.binary_self, SCF.binary_self]

/-- **The density has to be positive** in the claim that i.i.d. ARU is Fechnerian (Strzalecki,
p. 37): an i.i.d. ARU model whose shocks are bounded and have a density need not be Fechnerian. Here
the shocks are uniform on `[0, 1]` and the utilities are `10, 5, 0`, so that all choices are
deterministic. -/
theorem claim_3_6_positive_density_needed : ∃ ρ : SCF (Fin 3), HasIIDARU ρ ∧
    ¬ HasFechnerRep ρ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨ρ, h⟩ := exists_iidARU μ
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    (![10, 5, 0] : Fin 3 → ℝ)
  refine ⟨ρ, ⟨_, _, _, _, _, _, h⟩, fun hF => ?_⟩
  have h1 : ∀ d : ℝ, 1 ≤ d → differenceCDF μ d = 1 := fun d hd =>
    StochasticRisk.gap_eq_one μ (a := 0) (b := 1) (by simp [μ]) (by linarith)
  have e1 : ρ.binary 0 1 = 1 := by rw [equation_3_3 h]; exact h1 _ (by norm_num)
  have e2 : ρ.binary 0 2 = 1 := by rw [equation_3_3 h]; exact h1 _ (by norm_num)
  have e3 : ρ.binary 1 2 = 1 := by rw [equation_3_3 h]; exact h1 _ (by norm_num)
  obtain ⟨v, hv⟩ := hasFechnerRep_iff.1 hF
  have h2 := hv.eq_iff.1 (e1.trans e2.symm)
  have h3 := hv.half_lt_iff.1 (by rw [e3]; norm_num : 1 / 2 < ρ.binary 1 2)
  linarith

end Strzalecki.FechnerTransitivity

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Differences of two i.i.d. random variables

Strzalecki, *Stochastic Choice Theory*, Example A.2 (pp. 168-169) with footnote 7 (p. 37), and the
remarks on p. 32 about the shocks behind a given `F`.

* The characteristic function of the difference of two independent shocks with distribution `μ` is
  `|φ|²`, where `φ` is the characteristic function of `μ` (`charFun_differenceLaw`).
* The characteristic function of the uniform distribution on `[-1, 1]` is `sin(t)/t`, which takes
  negative values; so this distribution is not that of a difference (`footnote_7`).
* Example A.2: `X = [-1/2, 1/2]` and `ρ(x, y) = (1 + x - y)/2` is Fechnerian and satisfies Richness,
  but it is not an i.i.d. ARU model, whatever the density of the shocks is. The uniqueness part of
  Theorem 3.21 applies only to strictly increasing `F`; that this holds for shocks whose density may
  vanish needs an argument (`differenceRep_of_iid`).
* Within the normal distributions `F` determines the distribution of the shocks up to the mean
  (`claim_3_2_normal`).
-/

namespace Strzalecki.FechnerTransitivity

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

/-! ### Characteristic functions -/

/-- **The characteristic function of the difference of two i.i.d. random variables is `|φ|²`**, a
real and nonnegative function (Strzalecki, p. 169). -/
theorem charFun_differenceLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    charFun (differenceLaw μ) t = ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ p : ℝ × ℝ, Complex.exp (t * ((p.2 - p.1 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-t : ℝ) : ℂ) * p.1 * Complex.I) * Complex.exp (t * p.2 * Complex.I) :=
    fun p => by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  rw [charFun_apply_real, differenceLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [h1]
  rw [integral_prod_mul (fun s : ℝ => Complex.exp (((-t : ℝ) : ℂ) * s * Complex.I))
    fun s : ℝ => Complex.exp (t * s * Complex.I), ← charFun_apply_real, ← charFun_apply_real,
    charFun_neg, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Two distributions with characteristic functions of the same absolute value have the same `F`. -/
theorem differenceCDF_eq_iff {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    differenceCDF μ = differenceCDF ν ↔ ∀ t, ‖charFun μ t‖ = ‖charFun ν t‖ := by
  have := isProbabilityMeasure_differenceLaw μ
  have := isProbabilityMeasure_differenceLaw ν
  rw [← differenceLaw_eq_iff]
  constructor
  · intro h t
    have h1 := congrArg (fun κ => charFun κ t) h
    rw [charFun_differenceLaw, charFun_differenceLaw, Complex.ofReal_inj] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  · intro h
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_differenceLaw, charFun_differenceLaw, h t]

/-! ### The uniform distribution -/

/-- The uniform distribution on `[-1, 1]`. -/
noncomputable def uniformLaw : Measure ℝ :=
  (2⁻¹ : ENNReal) • (volume : Measure ℝ).restrict (Set.Ioc (-1) 1)

theorem isProbabilityMeasure_uniformLaw : IsProbabilityMeasure uniformLaw := by
  refine ⟨?_⟩
  rw [uniformLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The distribution function of the uniform distribution on `[-1, 1]` is `(1 + t)/2`. -/
theorem uniformLaw_real_Iic {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    uniformLaw.real (Set.Iic t) = (1 + t) / 2 := by
  have h3 : Set.Iic t ∩ Set.Ioc (-1) 1 = Set.Ioc (-1) t := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans h2⟩⟩
  rw [measureReal_def, uniformLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, h3,
    Real.volume_Ioc, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  norm_num
  ring

/-- **The characteristic function of the uniform distribution on `[-1, 1]` is `sin(t)/t`**
(Strzalecki, p. 169). -/
theorem claim_A_3_2_sinc {t : ℝ} (ht : t ≠ 0) :
    charFun uniformLaw t = ((Real.sin t / t : ℝ) : ℂ) := by
  have h1 : (t * Complex.I : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 ht) Complex.I_ne_zero
  have h2 : ∀ x : ℝ, Complex.exp (t * x * Complex.I) = Complex.exp (t * Complex.I * x) :=
    fun x => by congr 1; ring
  rw [charFun_apply_real, uniformLaw, integral_smul_measure]
  simp only [h2]
  rw [← intervalIntegral.integral_of_le (by norm_num), integral_exp_mul_complex h1]
  have h3 : Complex.exp (t * Complex.I * (1 : ℝ)) - Complex.exp (t * Complex.I * (-1 : ℝ)) =
      2 * Complex.sin t * Complex.I := by
    rw [Complex.sin]
    push_cast
    have h4 : (t : ℂ) * Complex.I * 1 = t * Complex.I := mul_one _
    have h5 : (t : ℂ) * Complex.I * (-1) = -t * Complex.I := by ring
    rw [h4, h5]
    linear_combination (Complex.exp (t * Complex.I) - Complex.exp (-t * Complex.I)) *
      Complex.I_sq
  rw [h3]
  have h6 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  have h7 : (2⁻¹ : ENNReal).toReal = 2⁻¹ := by norm_num
  rw [h7, Complex.real_smul]
  push_cast
  field_simp

/-- `sin(t)/t` takes negative values, for example at `t = 3π/2`. -/
theorem sinc_neg : Real.sin (3 * Real.pi / 2) / (3 * Real.pi / 2) < 0 := by
  have h1 : Real.sin (3 * Real.pi / 2) = -1 := by
    have h2 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h2, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [h1]
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith [Real.pi_pos])

/-- No multiple of a uniform random variable is the difference of two i.i.d. random variables. -/
theorem uniform_scaled_not_difference {α : ℝ} (hα : α ≠ 0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : differenceLaw μ ≠ uniformLaw.map (α * ·) := by
  intro h
  have h1 := congrArg (fun κ => charFun κ (α⁻¹ * (3 * Real.pi / 2))) h
  have hne : 3 * Real.pi / 2 ≠ 0 := by have := Real.pi_pos; positivity
  rw [charFun_differenceLaw, charFun_map_mul, mul_inv_cancel_left₀ hα, claim_A_3_2_sinc hne,
    Complex.ofReal_inj] at h1
  have h2 := sinc_neg
  rw [← h1] at h2
  exact absurd h2 (not_lt.2 (by positivity))

/-- **Footnote 7** (Strzalecki, p. 37): "the uniform distribution is not decomposable": the uniform
distribution on `[-1, 1]` is not the distribution of the difference of two i.i.d. random variables,
with or without a density. -/
theorem footnote_7 : ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ differenceLaw μ = uniformLaw := by
  rintro ⟨μ, hμ, h⟩
  refine uniform_scaled_not_difference one_ne_zero μ (h.trans ?_)
  simp only [one_mul, Measure.map_id']

/-! ### Example A.2 -/

/-- If `ρ` is the model `ρ(x, y) = (1 + x - y)/2` on `[-1/2, 1/2]` and has an i.i.d. ARU
representation with utility `w`, then `ρ(x, y)` is strictly increasing in `w(x) - w(y)`, also if the
density of the shocks vanishes somewhere: a flat piece of `F` would mean that `w` has infinitely
many jumps of the same size. -/
theorem differenceRep_of_iid {ρ : SCF (Set.Icc (-1 / 2 : ℝ) (1 / 2))}
    (hρ : ∀ x y, ρ.binary x y = (1 + (x - y : ℝ)) / 2) {F : ℝ → ℝ} (hF : Monotone F)
    {w : Set.Icc (-1 / 2 : ℝ) (1 / 2) → ℝ} (h : ∀ x y, ρ.binary x y = F (w x - w y)) :
    DifferenceRep w ρ := by
  have hlt : ∀ x y z u : Set.Icc (-1 / 2 : ℝ) (1 / 2), (x - y : ℝ) < z - u →
      w x - w y < w z - w u := by
    intro x y z u h1
    by_contra! h2
    have h3 := hF h2
    rw [← h, ← h, hρ, hρ] at h3
    linarith
  -- equal differences: first for a positive difference
  have key : ∀ x y z u : Set.Icc (-1 / 2 : ℝ) (1 / 2), (x - y : ℝ) = z - u → (0 : ℝ) < x - y →
      ¬ w x - w y < w z - w u := by
    intro x y z u h1 h0 h2
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = x - y := ⟨_, rfl⟩
    have hx := x.2
    have hy := y.2
    have hz := z.2
    have hu := u.2
    simp only [Set.mem_Icc] at hx hy hz hu
    have hc1 : c < 1 := by
      by_contra! h3
      have e1 : x = z := Subtype.ext (by linarith)
      have e2 : y = u := Subtype.ext (by linarith)
      rw [e1, e2] at h2
      exact lt_irrefl _ h2
    obtain ⟨n, hn⟩ := exists_nat_gt ((w ⟨1 / 2, by norm_num⟩ - w ⟨-1 / 2, by norm_num⟩) /
      ((w z - w u) - (w x - w y)))
    rw [div_lt_iff₀ (by linarith)] at hn
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h3
      · have h4 := hlt ⟨-1 / 2, by norm_num⟩ ⟨-1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩
          ⟨-1 / 2, by norm_num⟩ (by norm_num)
        rw [Nat.cast_zero, zero_mul] at hn
        linarith
      · exact h3
    have hn1 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    -- the points `p_i = -1/2 + c + (1 - c) i / n`
    let p : ℕ → ℝ := fun i => -1 / 2 + c + (1 - c) * (i / n)
    have hp : ∀ i ≤ n, p i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun i hi => by
      have h3 : (i : ℝ) / n ≤ 1 := (div_le_one hn1).2 (Nat.cast_le.2 hi)
      have h4 : (0 : ℝ) ≤ i / n := by positivity
      constructor
      · dsimp only [p]
        nlinarith
      · dsimp only [p]
        nlinarith
    have hstep : ∀ i (hi : i ≤ n), w ⟨p 0, hp 0 (Nat.zero_le n)⟩ +
        i * ((w z - w u) - (w x - w y)) ≤ w ⟨p i, hp i hi⟩ := by
      intro i
      induction i with
      | zero => intro hi; rw [Nat.cast_zero, zero_mul, add_zero]
      | succ i ih =>
        intro hi
        have h3 := ih (by omega)
        have h4 : p i < p (i + 1) := by
          dsimp only [p]
          have h5 : (i : ℝ) / n < ((i + 1 : ℕ) : ℝ) / n := by
            gcongr
            exact Nat.lt_succ_self i
          nlinarith
        have hi1 := hp i (by omega)
        have hi2 := hp (i + 1) hi
        have h6 : -1 / 2 + c ≤ p i := by
          have h7 : (0 : ℝ) ≤ i / n := by positivity
          dsimp only [p]
          nlinarith
        have hq : (p i + p (i + 1)) / 2 - c ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
          ⟨by linarith, by linarith [hi1.2, hi2.2]⟩
        have h7 := hlt ⟨p i, hi1⟩ ⟨_, hq⟩ x y (by dsimp only; linarith)
        have h8 := hlt z u ⟨p (i + 1), hi2⟩ ⟨_, hq⟩ (by dsimp only; linarith)
        push_cast
        linarith
    have h3 := hstep n le_rfl
    have hmono : ∀ a b : Set.Icc (-1 / 2 : ℝ) (1 / 2), (a : ℝ) ≤ b → w a ≤ w b := fun a b hab => by
      rcases hab.eq_or_lt with h4 | h4
      · rw [Subtype.ext h4]
      · linarith [hlt a a b a (by linarith)]
    have h4 := hmono ⟨p n, hp n le_rfl⟩ ⟨1 / 2, by norm_num⟩ (hp n le_rfl).2
    have h5 := hmono ⟨-1 / 2, by norm_num⟩ ⟨p 0, hp 0 (Nat.zero_le n)⟩ (hp 0 (Nat.zero_le n)).1
    linarith
  have heq : ∀ x y z u : Set.Icc (-1 / 2 : ℝ) (1 / 2), (x - y : ℝ) = z - u →
      w x - w y = w z - w u := by
    intro x y z u h1
    rcases lt_trichotomy (x - y : ℝ) 0 with h0 | h0 | h0
    · have h2 := key y x u z (by linarith) (by linarith)
      have h3 := key u z y x (by linarith) (by linarith)
      linarith [not_lt.1 h2, not_lt.1 h3]
    · have e1 : x = y := Subtype.ext (by linarith)
      have e2 : z = u := Subtype.ext (by linarith)
      rw [e1, e2, sub_self, sub_self]
    · have h2 := key x y z u h1 h0
      have h3 := key z u x y h1.symm (h1 ▸ h0)
      linarith [not_lt.1 h2, not_lt.1 h3]
  intro x y z u
  rw [hρ, hρ]
  constructor
  · intro h1
    rcases (by linarith : (z - u : ℝ) ≤ x - y).eq_or_lt with h2 | h2
    · exact (heq _ _ _ _ h2).le
    · exact (hlt _ _ _ _ h2).le
  · intro h1
    by_contra! h2
    exact absurd (hlt x y z u (by linarith)) (not_lt.2 h1)

/-- **Example A.2** (Jetlir Duraj; Strzalecki, pp. 168-169), Fechnerian but not i.i.d. ARU: on
`X = [-1/2, 1/2]` let `ρ(x, y) = (1 + x - y)/2`. Then `v(x) = x` and the distribution function
`F(t) = (1 + t)/2` of the uniform distribution on `[-1, 1]` are a Fechnerian representation, `ρ`
satisfies Richness, and `ρ` has no i.i.d. ARU representation. -/
theorem example_A_2 : ∃ ρ : SCF (Set.Icc (-1 / 2 : ℝ) (1 / 2)),
    (∀ x y, ρ.binary x y = (1 + (x - y : ℝ)) / 2) ∧
    FechnerRep Subtype.val (fun t => uniformLaw.real (Set.Iic t)) ρ ∧ Richness ρ ∧
      ¬ HasIIDARU ρ := by
  have hbd : ∀ x y : Set.Icc (-1 / 2 : ℝ) (1 / 2), -1 ≤ (x - y : ℝ) ∧ (x - y : ℝ) ≤ 1 :=
    fun x y => ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  obtain ⟨ρ, hρ⟩ := exists_scf_of_binary
    (fun x y : Set.Icc (-1 / 2 : ℝ) (1 / 2) => (1 + (x - y : ℝ)) / 2)
    (fun x y => by linarith [(hbd x y).1]) fun x y => by ring
  have hrep : FechnerRep Subtype.val (fun t => uniformLaw.real (Set.Iic t)) ρ := by
    refine ⟨fun x y => ?_, ?_, ?_⟩
    · rw [hρ, uniformLaw_real_Iic (hbd x y).1 (hbd x y).2]
    · rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ h
      dsimp only at h ⊢
      rw [uniformLaw_real_Iic (hbd x y).1 (hbd x y).2, uniformLaw_real_Iic (hbd z w).1 (hbd z w).2]
      linarith
    · rintro _ ⟨x, y, rfl⟩
      rw [neg_sub, uniformLaw_real_Iic (hbd x y).1 (hbd x y).2,
        uniformLaw_real_Iic (hbd y x).1 (hbd y x).2]
      ring
  have hrich : Richness ρ := fun x y z α h1 h2 => by
    rw [hρ] at h1 h2
    refine ⟨⟨2 * α - 1 + y, by linarith [x.2.1], by linarith [z.2.2]⟩, ?_⟩
    rw [hρ]
    ring
  refine ⟨ρ, hρ, hrep, hrich, ?_⟩
  rintro ⟨Ω, m, P, μ, w, ε, h⟩
  have := h.iid.isProb
  have hw := differenceRep_of_iid hρ (differenceCDF_mono μ) (equation_3_3 h)
  obtain ⟨α, hα, β, hαβ⟩ := claim_A_3_3_debreu_unique hrep.differenceRep hw hrich
  -- the difference of the shocks is uniform on `[-α, α]`
  have hF : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → differenceCDF μ (α * t) = (1 + t) / 2 := fun t h1 h2 => by
    have h3 := equation_3_3 h ⟨t / 2, by linarith, by linarith⟩ ⟨-t / 2, by linarith, by linarith⟩
    rw [hρ, hαβ, hαβ] at h3
    dsimp only at h3
    have h4 : α * (t / 2) + β - (α * (-t / 2) + β) = α * t := by ring
    rw [h4] at h3
    rw [← h3]
    ring
  have := isProbabilityMeasure_differenceLaw μ
  have := isProbabilityMeasure_uniformLaw
  have hmp : IsProbabilityMeasure (uniformLaw.map (α * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine uniform_scaled_not_difference hα.ne' μ (Measure.eq_of_cdf _ _ ?_)
  refine StieltjesFunction.ext fun s => ?_
  have hpre : (α * ·) ⁻¹' Set.Iic s = Set.Iic (s / α) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [le_div_iff₀ hα, mul_comm]
  rw [cdf_eq_real, cdf_eq_real, differenceLaw_real_Iic, map_measureReal_apply (by fun_prop)
    measurableSet_Iic, hpre]
  obtain ⟨t, ht⟩ : ∃ t, t = s / α := ⟨_, rfl⟩
  have hs : s = α * t := by rw [ht, mul_div_cancel₀ _ hα.ne']
  rw [← ht, hs]
  have hle : ∀ r, differenceCDF μ r ≤ 1 := fun r => measureReal_le_one
  rcases lt_or_ge t (-1) with h1 | h1
  · have h2 := differenceCDF_mono μ (mul_le_mul_of_nonneg_left h1.le hα.le)
    rw [hF (-1) le_rfl (by norm_num)] at h2
    have h3 : uniformLaw.real (Set.Iic t) ≤ uniformLaw.real (Set.Iic (-1)) :=
      measureReal_mono (Set.Iic_subset_Iic.2 h1.le)
    rw [uniformLaw_real_Iic le_rfl (by norm_num)] at h3
    have h4 : 0 ≤ differenceCDF μ (α * t) := measureReal_nonneg
    have h5 : 0 ≤ uniformLaw.real (Set.Iic t) := measureReal_nonneg
    linarith
  · rcases le_or_gt t 1 with h2 | h2
    · rw [hF t h1 h2, uniformLaw_real_Iic h1 h2]
    · have h3 := differenceCDF_mono μ (mul_le_mul_of_nonneg_left h2.le hα.le)
      rw [hF 1 (by norm_num) le_rfl] at h3
      have h4 : uniformLaw.real (Set.Iic 1) ≤ uniformLaw.real (Set.Iic t) :=
        measureReal_mono (Set.Iic_subset_Iic.2 h2.le)
      rw [uniformLaw_real_Iic (by norm_num) le_rfl] at h4
      have h5 : uniformLaw.real (Set.Iic t) ≤ 1 := measureReal_le_one
      linarith [hle (α * t)]

/-! ### The shocks behind a given `F` -/

/-- **Within the normal distributions `F` pins down the shocks up to the mean** (Strzalecki,
p. 32). -/
theorem claim_3_2_normal (m₁ m₂ : ℝ) (s₁ s₂ : NNReal) :
    differenceCDF (gaussianReal m₁ s₁) = differenceCDF (gaussianReal m₂ s₂) ↔ s₁ = s₂ := by
  have h1 : ∀ (m : ℝ) (s : NNReal) (t : ℝ),
      ‖charFun (gaussianReal m s) t‖ = Real.exp (-(s * t ^ 2 / 2)) := fun m s t => by
    rw [charFun_gaussianReal, Complex.norm_exp]
    congr 1
    have h2 : (t * m * Complex.I - s * t ^ 2 / 2 : ℂ) =
        ((-(s * t ^ 2 / 2) : ℝ) : ℂ) + ((t * m : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  rw [differenceCDF_eq_iff]
  constructor
  · intro h
    have h2 := h 1
    rw [h1, h1, Real.exp_eq_exp] at h2
    exact NNReal.coe_injective (by linarith)
  · rintro rfl t
    rw [h1, h1]

end Strzalecki.FechnerTransitivity

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Different shocks with the same distribution of differences

Strzalecki, *Stochastic Choice Theory*, p. 32 with footnote 4: `F` does not determine the
distribution of the shocks, not even up to location and scale.

The book refers to an example of Feller with two symmetric distributions, and says that these do not
have full support "but perhaps such counterexamples also exist". They do
(`claim_3_2_not_identified`): two symmetric distributions with everywhere positive densities, the
same `F`, and neither is an affine image of the other.

The construction: take a distribution `κ` whose characteristic function `a ≥ 0` vanishes outside a
bounded interval; it has the density `|ĥ|²` for a smooth function `h ≥ 0` with small support. The
distributions with the densities `1 ± cos(6 π x)` with respect to `κ` have the characteristic
functions `a(s) ± (a(s + 3) + a(s - 3))/2`. The three pieces have disjoint supports, so the squares
are equal. Adding an independent normal random variable makes the densities positive.
-/

namespace Strzalecki.FechnerTransitivity

open MeasureTheory ProbabilityTheory Strzalecki.LogitMixtures
open scoped FourierTransform ContDiff

/-! ### A characteristic function with bounded support -/

/-- There is a distribution on the real line whose characteristic function is real, nonnegative and
even, and vanishes outside an interval. (The argument is scaled by `2π`.) -/
theorem exists_charFun_bounded_support : ∃ (κ : Measure ℝ) (a : ℝ → ℝ), IsProbabilityMeasure κ ∧
    (∀ s, charFun κ (2 * Real.pi * s) = (a s : ℂ)) ∧ (∀ s, 0 ≤ a s) ∧ (∀ s, a (-s) = a s) ∧
      a 0 = 1 ∧ ∀ s, 1 ≤ |s| → a s = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  -- the shifted functions `h(y + s)`
  let h : ℝ → ℝ → ℂ := fun s y => ((b (y + s) : ℝ) : ℂ)
  have hcs : ∀ s, HasCompactSupport (h s) := fun s =>
    (b.hasCompactSupport.comp_homeomorph (Homeomorph.addRight s)).comp_left
      (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have hcd : ∀ s, ContDiff ℝ ∞ (h s) := fun s =>
    Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_id.add contDiff_const))
  let f : ℝ → SchwartzMap ℝ ℂ := fun s => (hcs s).toSchwartzMap (hcd s)
  have hf : ∀ s y, f s y = ((b (y + s) : ℝ) : ℂ) := fun s y => rfl
  let A : ℝ → ℝ := fun s => ∫ y, b y * b (y + s)
  -- the Fourier transform of the shifted function
  have hshift : ∀ s ξ, 𝓕 (f s) ξ = Complex.exp (((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I) *
      𝓕 (f 0) ξ := by
    intro s ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (integral_add_right_eq_self
      (fun y : ℝ => Complex.exp (((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-2 * Real.pi * y * ξ : ℝ) : ℂ) * Complex.I) • f 0 y)) s)
    dsimp only
    rw [hf, hf, add_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  let G : ℝ → ℝ := fun ξ => ‖𝓕 (f 0) ξ‖ ^ 2
  have hplan : ∀ s, ∫ ξ, Complex.exp (((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I) * (G ξ : ℂ) =
      (A s : ℂ) := by
    intro s
    have h1 := SchwartzMap.integral_inner_fourier_fourier (f 0) (f s)
    have h2 : ∀ ξ, inner ℂ (𝓕 (f 0) ξ) (𝓕 (f s) ξ) =
        Complex.exp (((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I) * (G ξ : ℂ) := fun ξ => by
      rw [hshift s ξ, RCLike.inner_apply, mul_assoc]
      congr 1
      rw [mul_comm]
      dsimp only [G]
      push_cast
      exact Complex.conj_mul' _
    have h3 : ∀ y, inner ℂ (f 0 y) (f s y) = ((b y * b (y + s) : ℝ) : ℂ) := fun y => by
      rw [hf, hf, add_zero, RCLike.inner_apply]
      simp [mul_comm]
    simp only [h2, h3] at h1
    rw [h1, integral_complex_ofReal]
  have hbc : Continuous fun y => b y * b y := b.continuous.mul b.continuous
  have hA0 : A 0 = ∫ y, b y * b y := by simp only [A, add_zero]
  have hApos : 0 < A 0 := by
    rw [hA0]
    refine hbc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (b.hasCompactSupport.mul_left) (fun y => mul_self_nonneg _) ?_
    have h1 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    rw [h1]
    norm_num
  have hAnn : ∀ s, 0 ≤ A s := fun s =>
    integral_nonneg fun y => mul_nonneg (b.nonneg' _) (b.nonneg' _)
  have hAev : ∀ s, A (-s) = A s := fun s => by
    have h1 := integral_add_right_eq_self (μ := volume) (fun y : ℝ => b y * b (y + -s)) s
    simp only [A, ← h1, add_neg_cancel_right]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  have hAz : ∀ s, 1 ≤ |s| → A s = 0 := fun s hs => by
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    have h1 : ∀ z : ℝ, 1 / 2 ≤ |z| → b z = 0 := fun z hz =>
      b.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
    dsimp only [Pi.zero_apply]
    rcases le_or_gt (1 / 2) |y| with h2 | h2
    · rw [h1 y h2, zero_mul]
    · rw [h1 (y + s), mul_zero]
      have h3 := abs_sub_abs_le_abs_sub s (-y)
      rw [abs_neg, sub_neg_eq_add, add_comm s y] at h3
      linarith
  have hGint : ∫ ξ, G ξ = A 0 := by
    have h1 := hplan 0
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] at h1
    rw [integral_complex_ofReal] at h1
    exact Complex.ofReal_injective h1
  let g : ℝ → ℝ := fun ξ => G ξ / A 0
  have hgnn : ∀ ξ, 0 ≤ g ξ := fun ξ => by dsimp only [g, G]; positivity
  have hgone : ∫ ξ, g ξ = 1 := by
    simp only [g]
    rw [integral_div, hGint, div_self hApos.ne']
  have hgcont : Continuous g := ((𝓕 (f 0)).continuous.norm.pow 2).div_const _
  have hgi : Integrable g := by
    by_contra h1
    rw [integral_undef h1] at hgone
    exact zero_ne_one hgone
  have hprob : IsProbabilityMeasure (volume.withDensity fun ξ => ENNReal.ofReal (g ξ)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hgnn), hgone, ENNReal.ofReal_one]
  refine ⟨_, fun s => A s / A 0, hprob, fun s => ?_, fun s => div_nonneg (hAnn s) hApos.le,
    fun s => congrArg (· / A 0) (hAev s), div_self hApos.ne',
    fun s hs => (congrArg (· / A 0) (hAz s hs)).trans (zero_div _)⟩
  rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
    hgcont.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∀ ξ : ℝ, (ENNReal.ofReal (g ξ)).toReal •
      Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * ξ * Complex.I) =
        Complex.exp (((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I) * (G ξ : ℂ) / (A 0 : ℂ) :=
    fun ξ => by
      rw [ENNReal.toReal_ofReal (hgnn ξ), Complex.real_smul]
      dsimp only [g]
      push_cast
      ring
  rw [integral_congr_ae (ae_of_all _ h1), integral_div, hplan]
  push_cast
  rfl

/-! ### Tilting by a cosine -/

/-- The distribution with density `1 + σ cos(6 π x)`, `|σ| ≤ 1`, with respect to `κ` has the
characteristic function `a(s) + σ (a(s + 3) + a(s - 3))/2`. -/
theorem exists_cosine_tilt {κ : Measure ℝ} [IsProbabilityMeasure κ] {a : ℝ → ℝ}
    (ha : ∀ s, charFun κ (2 * Real.pi * s) = (a s : ℂ)) (h0 : a 0 = 1) (h3 : a 3 = 0)
    (h3' : a (-3) = 0) {σ : ℝ} (hσ : |σ| ≤ 1) : ∃ τ : Measure ℝ, IsProbabilityMeasure τ ∧
      ∀ s, charFun τ (2 * Real.pi * s) = ((a s + σ * (a (s + 3) + a (s - 3)) / 2 : ℝ) : ℂ) := by
  let e : ℝ → ℝ → ℂ := fun s x => Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * x * Complex.I)
  have he : ∀ s, ∫ x, e s x ∂κ = (a s : ℂ) := fun s => by
    rw [← ha, charFun_apply_real]
  have hei : ∀ s, Integrable (e s) κ := fun s => by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) (ae_of_all _ fun x => ?_)
    have h1 : e s x = Complex.exp (((2 * Real.pi * s * x : ℝ) : ℂ) * Complex.I) := by
      dsimp only [e]
      push_cast
      rfl
    rw [h1, Complex.norm_exp_ofReal_mul_I, norm_one]
  let g : ℝ → ℝ := fun x => 1 + σ * Real.cos (6 * Real.pi * x)
  have hcos : ∀ x : ℝ, |σ * Real.cos (6 * Real.pi * x)| ≤ 1 := fun x => by
    rw [abs_mul]
    calc |σ| * |Real.cos (6 * Real.pi * x)| ≤ 1 * 1 :=
          mul_le_mul hσ (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hg : ∀ x, 0 ≤ g x := fun x => by linarith [(abs_le.1 (hcos x)).1]
  have hgm : Continuous g := by fun_prop
  have hpt : ∀ s x, (g x : ℂ) * e s x = e s x + (σ / 2 : ℂ) * (e (s + 3) x + e (s - 3) x) := by
    intro s x
    have h1 : e (s + 3) x = e s x * Complex.exp ((6 * Real.pi * x : ℂ) * Complex.I) := by
      dsimp only [e]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : e (s - 3) x = e s x * Complex.exp (-(6 * Real.pi * x : ℂ) * Complex.I) := by
      dsimp only [e]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2]
    dsimp only [g]
    push_cast
    rw [Complex.cos]
    ring
  have hint : ∀ s, ∫ x, (g x : ℂ) * e s x ∂κ =
      ((a s + σ * (a (s + 3) + a (s - 3)) / 2 : ℝ) : ℂ) := by
    intro s
    simp only [hpt]
    have h1 : Integrable (fun x => e (s + 3) x + e (s - 3) x) κ := (hei _).add (hei _)
    rw [integral_add (hei s) (h1.const_mul _), integral_const_mul,
      integral_add (hei _) (hei _), he, he, he]
    push_cast
    ring
  have hgi : Integrable g κ := by
    refine (integrable_const (2 : ℝ)).mono hgm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hg x), Real.norm_of_nonneg zero_le_two]
    linarith [(abs_le.1 (hcos x)).2]
  have hone : ∫ x, g x ∂κ = 1 := by
    have h1 := hint 0
    have h2 : ∀ x, e 0 x = 1 := fun x => by simp [e]
    simp only [h2, mul_one, zero_add, zero_sub, h0, h3, h3', add_zero, mul_zero, zero_div] at h1
    rw [integral_complex_ofReal] at h1
    exact Complex.ofReal_injective h1
  refine ⟨κ.withDensity fun x => ENNReal.ofReal (g x), ⟨?_⟩, fun s => ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg), hone, ENNReal.ofReal_one]
  · rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
      hgm.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← hint s]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg x), Complex.real_smul]

/-! ### Positive densities -/

/-- The sum of any random variable and an independent one with a positive density has a positive
density. -/
theorem positiveDensity_conv (κ ν : Measure ℝ) [IsProbabilityMeasure κ] [IsProbabilityMeasure ν]
    (hν : PositiveDensity ν) : PositiveDensity (κ.conv ν) := by
  have hkey : ∀ N : Set ℝ, MeasurableSet N →
      ((κ.conv ν) N = 0 ↔ ∀ᵐ x ∂κ, ν ((fun y => x + y) ⁻¹' N) = 0) := fun N hN => by
    rw [Measure.conv, Measure.map_apply (by fun_prop) hN,
      Measure.measure_prod_null (hN.preimage (by fun_prop))]
    rfl
  have hvol : ∀ (x : ℝ) (N : Set ℝ), volume ((fun y => x + y) ⁻¹' N) = volume N :=
    fun x N => measure_preimage_add volume x N
  rw [positiveDensity_iff]
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => (hkey N hN).2 (ae_of_all _ fun x => ?_)
    exact hν.absolutelyContinuous (by rw [hvol, h0])
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    obtain ⟨x, hx⟩ := ((hkey N hN).1 h0).exists
    rw [← hvol x N]
    exact hν.volume_absolutelyContinuous hx

/-! ### The example -/

/-- **`F` does not determine the distribution of the shocks** (Strzalecki, p. 32 with footnote 4;
the book cites an example of Feller without full support and asks for one with full support): there
are two distributions `μ₁`, `μ₂` with everywhere positive densities, both symmetric about zero, with
the same distribution function `F` of the difference of two independent copies, such that `μ₂` is
not the distribution of `α ε + c` for any `α`, `c` when `ε` has the distribution `μ₁`. -/
theorem claim_3_2_not_identified : ∃ μ₁ μ₂ : Measure ℝ, IsProbabilityMeasure μ₁ ∧
    IsProbabilityMeasure μ₂ ∧ PositiveDensity μ₁ ∧ PositiveDensity μ₂ ∧
      μ₁.map (fun t => -t) = μ₁ ∧ μ₂.map (fun t => -t) = μ₂ ∧
        differenceCDF μ₁ = differenceCDF μ₂ ∧ ∀ α c : ℝ, μ₂ ≠ μ₁.map fun t => α * t + c := by
  obtain ⟨κ, a, hκ, ha, hnn, hev, h0, hz⟩ := exists_charFun_bounded_support
  have h3 : a 3 = 0 := hz 3 (by norm_num)
  have h3' : a (-3) = 0 := hz (-3) (by norm_num)
  let ψ : ℝ → ℝ → ℝ := fun σ s => a s + σ * (a (s + 3) + a (s - 3)) / 2
  let N : Measure ℝ := gaussianReal 0 1
  have hN : ∀ t, charFun N t = ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := fun t => by
    rw [charFun_gaussianReal]
    push_cast
    congr 1
    ring
  have hNd : PositiveDensity N := positiveDensity_gaussian 0 one_ne_zero
  have key : ∀ σ : ℝ, |σ| ≤ 1 → ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ PositiveDensity μ ∧
      ∀ s, charFun μ (2 * Real.pi * s) =
        ((ψ σ s * Real.exp (-((2 * Real.pi * s) ^ 2 / 2)) : ℝ) : ℂ) := by
    intro σ hσ
    obtain ⟨τ, hτ, h⟩ := exists_cosine_tilt ha h0 h3 h3' hσ
    refine ⟨τ.conv N, inferInstance, positiveDensity_conv τ N hNd, fun s => ?_⟩
    rw [charFun_conv, h, hN, ← Complex.ofReal_mul]
  have hpi : 2 * Real.pi ≠ 0 := by have := Real.pi_pos; positivity
  have hscale : ∀ t : ℝ, t = 2 * Real.pi * (t / (2 * Real.pi)) := fun t =>
    (mul_div_cancel₀ t hpi).symm
  have hψev : ∀ σ s, ψ σ (-s) = ψ σ s := fun σ s => by
    have e1 : a (-s + 3) = a (s - 3) := by rw [← hev]; congr 1; ring
    have e2 : a (-s - 3) = a (s + 3) := by rw [← hev]; congr 1; ring
    dsimp only [ψ]
    rw [hev, e1, e2]
    ring
  have hsymm : ∀ (σ : ℝ) (μ : Measure ℝ), IsProbabilityMeasure μ →
      (∀ s, charFun μ (2 * Real.pi * s) =
        ((ψ σ s * Real.exp (-((2 * Real.pi * s) ^ 2 / 2)) : ℝ) : ℂ)) →
          μ.map (fun t => -t) = μ := by
    intro σ μ hμ h
    have : IsProbabilityMeasure (μ.map fun t => -t) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have h1 : (fun t : ℝ => -t) = ((-1 : ℝ) * ·) := funext fun t => (neg_one_mul t).symm
    rw [h1, charFun_map_mul, hscale t]
    have h2 : (-1 : ℝ) * (2 * Real.pi * (t / (2 * Real.pi))) =
        2 * Real.pi * (-(t / (2 * Real.pi))) := by ring
    rw [h2, h, h, hψev]
    congr 3
    ring
  obtain ⟨μ₁, hp₁, hd₁, hc₁⟩ := key 1 (by norm_num)
  obtain ⟨μ₂, hp₂, hd₂, hc₂⟩ := key (-1) (by norm_num)
  refine ⟨μ₁, μ₂, hp₁, hp₂, hd₁, hd₂, hsymm _ _ hp₁ hc₁, hsymm _ _ hp₂ hc₂, ?_, ?_⟩
  · -- the two characteristic functions have the same absolute value
    refine differenceCDF_eq_iff.2 fun t => ?_
    rw [hscale t, hc₁, hc₂, Complex.norm_real, Complex.norm_real, norm_mul, norm_mul]
    congr 1
    generalize t / (2 * Real.pi) = s
    dsimp only [ψ]
    by_cases hs : 1 ≤ |s|
    · rw [hz s hs, ← norm_neg]
      congr 1
      ring
    · have hs' := abs_lt.1 (not_le.1 hs)
      rw [hz (s + 3) (by rw [abs_of_pos] <;> linarith),
        hz (s - 3) (by rw [abs_of_neg] <;> linarith)]
      simp
  · intro α c h
    have hmap : ∀ t, charFun μ₂ t = charFun μ₁ (α * t) * Complex.exp ((c * t : ℝ) * Complex.I) := by
      intro t
      have h1 : μ₁.map (fun t => α * t + c) = (μ₁.map (α * ·)).map (· + c) :=
        (Measure.map_map (g := fun t => t + c) (f := fun t => α * t) (by fun_prop)
          (by fun_prop)).symm
      rw [h, h1, charFun_map_add_const, charFun_map_mul]
      congr 4
      simp [mul_comm]
    have hψ₁ : ∀ s, 0 ≤ ψ 1 s := fun s => by
      dsimp only [ψ]
      linarith [hnn s, hnn (s + 3), hnn (s - 3)]
    -- for some `n` the point `3/n` is so small that `a(3/n) > 0`
    obtain ⟨n, hn2, hn⟩ : ∃ n : ℕ, 2 ≤ n ∧ 0 < a (3 / n) := by
      have hcont : Continuous fun s : ℝ => (charFun κ (2 * Real.pi * s)).re :=
        Complex.continuous_re.comp (continuous_charFun.comp (by fun_prop))
      have hlim : Filter.Tendsto (fun n : ℕ => (3 : ℝ) / n) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 3
      have h1 := (hcont.tendsto 0).comp hlim
      simp only [ha, Complex.ofReal_re, h0] at h1
      obtain ⟨n, h2, h4⟩ := ((h1.eventually_const_lt zero_lt_one).and
        (Filter.eventually_ge_atTop 2)).exists
      exact ⟨n, h4, by simpa only [Function.comp_apply, ha, Complex.ofReal_re] using h2⟩
    have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn3 : (0 : ℝ) < 3 / n ∧ (3 : ℝ) / n ≤ 3 / 2 :=
      ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn0⟩
    have hψn : ψ (-1) (3 / n) = a (3 / n) := by
      dsimp only [ψ]
      rw [hz (3 / n + 3) (by rw [abs_of_pos] <;> linarith),
        hz (3 / n - 3) (by rw [abs_of_neg] <;> linarith)]
      ring
    -- hence `exp(i c 2π 3/n) = 1`
    have hexp : Complex.exp ((c * (2 * Real.pi * (3 / n)) : ℝ) * Complex.I) = 1 := by
      have h1 := hmap (2 * Real.pi * (3 / n))
      have h2 : α * (2 * Real.pi * (3 / n)) = 2 * Real.pi * (α * (3 / n)) := by ring
      rw [hc₂, h2, hc₁, hψn] at h1
      set p := a (3 / n) * Real.exp (-((2 * Real.pi * (3 / n)) ^ 2 / 2)) with hp
      set q := ψ 1 (α * (3 / n)) * Real.exp (-((2 * Real.pi * (α * (3 / n))) ^ 2 / 2)) with hq
      have hp0 : 0 < p := mul_pos hn (Real.exp_pos _)
      have hq0 : 0 ≤ q := mul_nonneg (hψ₁ _) (Real.exp_pos _).le
      have h4 := congrArg norm h1
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hp0.le, Real.norm_of_nonneg hq0] at h4
      rw [← h4] at h1
      exact (mul_eq_left₀ (Complex.ofReal_ne_zero.2 hp0.ne')).1 h1.symm
    have hexp3 : Complex.exp ((c * (2 * Real.pi * 3) : ℝ) * Complex.I) = 1 := by
      have h1 : ((c * (2 * Real.pi * 3) : ℝ) * Complex.I : ℂ) =
          n * ((c * (2 * Real.pi * (3 / n)) : ℝ) * Complex.I) := by
        have h2 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        push_cast
        field_simp
      rw [h1, Complex.exp_nat_mul, hexp, one_pow]
    have h1 := hmap (2 * Real.pi * 3)
    have h2 : α * (2 * Real.pi * 3) = 2 * Real.pi * (α * 3) := by ring
    rw [hexp3, mul_one, h2, hc₂, hc₁, Complex.ofReal_inj] at h1
    have h4 : ψ (-1) 3 = -1 / 2 := by
      dsimp only [ψ]
      rw [h3, sub_self, h0, hz (3 + 3) (by norm_num)]
      norm_num
    have h5 : 0 ≤ ψ 1 (α * 3) * Real.exp (-((2 * Real.pi * (α * 3)) ^ 2 / 2)) :=
      mul_nonneg (hψ₁ _) (Real.exp_pos _).le
    rw [← h1, h4] at h5
    have h6 := Real.exp_pos (-((2 * Real.pi * 3) ^ 2 / 2))
    linarith

end Strzalecki.FechnerTransitivity

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Weak, moderate and strong stochastic transitivity

Strzalecki, *Stochastic Choice Theory*, Section 3.7 (pp. 39-40), the notions of transitivity and
Examples 3.24 and 3.25.

* `StochPref`, `WST` and `SST` are the definitions of the project on stochastic choice over
  lotteries, where they are stated for an arbitrary set of alternatives. New here: `MST`, and the
  stronger forms `SSTPlus` (Axiom 3.27) and `MSTPlus` (Axiom 3.31).
* The implications are `SST⁺ ⇒ SST ⇒ MST⁺ ⇒ MST ⇒ WST`, and none can be reversed: there are
  counterexamples with three alternatives.
* Example 3.24, the Condorcet paradox, is correct. In Example 3.25, the intransitive dice, each die
  beats the next one with probability `5/9`, not `2/3`; the violation of weak transitivity remains.

All axioms use the convention `ρ(x, x) = 1/2` of the book, so the alternatives in them may coincide.
-/

namespace Strzalecki.FechnerTransitivity

open MeasureTheory Strzalecki.RandomUtility
open Strzalecki.StochasticRisk (StochPref WST SST condorcetOrder)

variable {X : Type*}

/-! ### The axioms -/

/-- **Moderate stochastic transitivity** (Strzalecki, p. 39): if `ρ(x, y) ≥ 1/2` and
`ρ(y, z) ≥ 1/2`, then `ρ(x, z) ≥ min (ρ(x, y), ρ(y, z))`. -/
def MST (ρ : SCF X) : Prop := ∀ x y z, StochPref ρ x y → StochPref ρ y z →
  min (ρ.binary x y) (ρ.binary y z) ≤ ρ.binary x z

/-- **Axiom 3.27, SST⁺** (Strzalecki, p. 40): strong stochastic transitivity, and if both
hypotheses `ρ(x, y) > 1/2` and `ρ(y, z) > 1/2` are strict, then so is the conclusion
`ρ(x, z) > max (ρ(x, y), ρ(y, z))`. -/
def SSTPlus (ρ : SCF X) : Prop := SST ρ ∧ ∀ x y z, 1 / 2 < ρ.binary x y → 1 / 2 < ρ.binary y z →
  max (ρ.binary x y) (ρ.binary y z) < ρ.binary x z

/-- **Axiom 3.31, MST⁺** (Strzalecki, p. 40): if `ρ(x, y) ≥ 1/2` and `ρ(y, z) ≥ 1/2`, then
`ρ(x, z) > min (ρ(x, y), ρ(y, z))` or `ρ(x, z) = ρ(x, y) = ρ(y, z)`. -/
def MSTPlus (ρ : SCF X) : Prop := ∀ x y z, StochPref ρ x y → StochPref ρ y z →
  min (ρ.binary x y) (ρ.binary y z) < ρ.binary x z ∨
    (ρ.binary x z = ρ.binary x y ∧ ρ.binary x y = ρ.binary y z)

/-! ### Stochastic preference -/

/-- The stochastic preference is reflexive, because `ρ(x, x) = 1/2`. -/
theorem stochPref_refl (ρ : SCF X) (x : X) : StochPref ρ x x := (ρ.binary_self x).ge

/-- The stochastic preference is complete. -/
theorem stochPref_total (ρ : SCF X) (x y : X) : StochPref ρ x y ∨ StochPref ρ y x := by
  have h := ρ.binary_add x y
  unfold StochPref
  by_contra! h1
  linarith

/-- Strict stochastic preference: `¬ y ≽* x` iff `ρ(x, y) > 1/2`. -/
theorem not_stochPref_iff (ρ : SCF X) (x y : X) : ¬ StochPref ρ y x ↔ 1 / 2 < ρ.binary x y := by
  have h := ρ.binary_add x y
  unfold StochPref
  constructor <;> intro h1 <;> [rw [not_le] at h1; rw [not_le]] <;> linarith

/-- **Weak stochastic transitivity is transitivity of the stochastic preference** (Strzalecki,
p. 39): `ρ(x, y) ≥ 1/2` and `ρ(y, z) ≥ 1/2` imply `ρ(x, z) ≥ 1/2` iff `≽*` is transitive. -/
theorem claim_3_7_wst_iff_transitive (ρ : SCF X) :
    (∀ x y z, 1 / 2 ≤ ρ.binary x y → 1 / 2 ≤ ρ.binary y z → 1 / 2 ≤ ρ.binary x z) ↔
      IsTrans X (StochPref ρ) := ⟨fun h => ⟨h⟩, fun h => h.trans⟩

/-! ### Implications -/

theorem SSTPlus.sst {ρ : SCF X} (h : SSTPlus ρ) : SST ρ := h.1

/-- Strong stochastic transitivity implies MST⁺. -/
theorem claim_3_7_sst_mstPlus {ρ : SCF X} (h : SST ρ) : MSTPlus ρ := by
  intro x y z h1 h2
  have h3 := h x y z h1 h2
  rcases lt_trichotomy (ρ.binary x y) (ρ.binary y z) with h4 | h4 | h4
  · left
    rw [min_eq_left h4.le]
    exact h4.trans_le ((le_max_right _ _).trans h3)
  · rw [h4, max_self] at h3
    rw [h4, min_self]
    rcases h3.lt_or_eq with h5 | h5
    · exact Or.inl h5
    · exact Or.inr ⟨h5.symm, rfl⟩
  · left
    rw [min_eq_right h4.le]
    exact h4.trans_le ((le_max_left _ _).trans h3)

/-- MST⁺ implies moderate stochastic transitivity. -/
theorem claim_3_7_mstPlus_mst {ρ : SCF X} (h : MSTPlus ρ) : MST ρ := by
  intro x y z h1 h2
  rcases h x y z h1 h2 with h3 | ⟨h3, h4⟩
  · exact h3.le
  · rw [h3]
    exact min_le_left _ _

/-- Moderate stochastic transitivity implies weak stochastic transitivity. -/
theorem claim_3_7_mst_wst {ρ : SCF X} (h : MST ρ) : WST ρ := fun x y z h1 h2 =>
  (le_min h1 h2).trans (h x y z h1 h2)

/-- Strong stochastic transitivity implies moderate stochastic transitivity. -/
theorem claim_3_7_sst_mst {ρ : SCF X} (h : SST ρ) : MST ρ :=
  claim_3_7_mstPlus_mst (claim_3_7_sst_mstPlus h)

/-! ### None of the implications can be reversed -/

/-- The binary choice probabilities `ρ(0, 1) = p`, `ρ(1, 2) = q` and `ρ(0, 2) = r` on three
alternatives. -/
noncomputable def threeTable (p q r : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, p, r], ![1 - p, 1 / 2, q], ![1 - r, 1 - q, 1 / 2]]

/-- Every choice of `p, q, r ∈ [0, 1]` belongs to a stochastic choice function. -/
theorem exists_scf_threeTable {p q r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ 1) :
    ∃ ρ : SCF (Fin 3), ∀ i j, ρ.binary i j = threeTable p q r i j := by
  refine exists_scf_of_binary _ (fun i j => ?_) fun i j => ?_
  · fin_cases i <;> fin_cases j <;> simp [threeTable] <;> linarith
  · fin_cases i <;> fin_cases j <;> simp [threeTable] <;> norm_num

/-- **Strong transitivity is weaker than SST⁺** ("a slight strengthening", Strzalecki, p. 40): take
`ρ(x, y) = ρ(y, z) = ρ(x, z) = 3/5`. -/
theorem claim_3_7_sst_not_sstPlus : ∃ ρ : SCF (Fin 3), SST ρ ∧ ¬ SSTPlus ρ := by
  obtain ⟨ρ, h⟩ := exists_scf_threeTable (p := 3 / 5) (q := 3 / 5) (r := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ, fun x y z => ?_, fun h1 => ?_⟩
  · unfold StochPref
    rw [h, h, h]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threeTable]
  · have h2 := h1.2 0 1 2
    rw [h, h, h] at h2
    norm_num [threeTable] at h2

/-- MST⁺ does not imply strong transitivity: `ρ(x, y) = 3/5`, `ρ(y, z) = 4/5`,
`ρ(x, z) = 7/10`. -/
theorem claim_3_7_mstPlus_not_sst : ∃ ρ : SCF (Fin 3), MSTPlus ρ ∧ ¬ SST ρ := by
  obtain ⟨ρ, h⟩ := exists_scf_threeTable (p := 3 / 5) (q := 4 / 5) (r := 7 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ, fun x y z => ?_, fun h1 => ?_⟩
  · unfold StochPref
    rw [h, h, h]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threeTable]
  · have h2 := h1 0 1 2
    unfold StochPref at h2
    rw [h, h, h] at h2
    norm_num [threeTable] at h2

/-- **MST⁺ is slightly stronger than moderate transitivity** (Strzalecki, p. 40):
`ρ(x, y) = ρ(x, z) = 3/5` and `ρ(y, z) = 7/10`. -/
theorem claim_3_7_mst_not_mstPlus : ∃ ρ : SCF (Fin 3), MST ρ ∧ ¬ MSTPlus ρ := by
  obtain ⟨ρ, h⟩ := exists_scf_threeTable (p := 3 / 5) (q := 7 / 10) (r := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ, fun x y z => ?_, fun h1 => ?_⟩
  · unfold StochPref
    rw [h, h, h]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threeTable]
  · have h2 := h1 0 1 2
    unfold StochPref at h2
    rw [h, h, h] at h2
    norm_num [threeTable] at h2

/-- Weak transitivity does not imply moderate transitivity: `ρ(x, y) = ρ(y, z) = 4/5` and
`ρ(x, z) = 3/5`. -/
theorem claim_3_7_wst_not_mst : ∃ ρ : SCF (Fin 3), WST ρ ∧ ¬ MST ρ := by
  obtain ⟨ρ, h⟩ := exists_scf_threeTable (p := 4 / 5) (q := 4 / 5) (r := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ, fun x y z => ?_, fun h1 => ?_⟩
  · unfold StochPref
    rw [h, h, h]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threeTable]
  · have h2 := h1 0 1 2
    unfold StochPref at h2
    rw [h, h, h] at h2
    norm_num [threeTable] at h2

/-! ### Example 3.24 -/

/-- The weights `1/3, 1/3, 1/3` on the orders `x ≻ y ≻ z`, `y ≻ z ≻ x`, `z ≻ x ≻ y` of Example 3.24,
with `x, y, z = 0, 1, 2`. -/
noncomputable def condorcetLaw : CE.StochasticChoice.StrictUtility (Fin 3) → ℝ :=
  mixPreference (fun _ => (1 / 3 : ℝ)) condorcetOrder

/-- The three orders are the ones of the book. -/
theorem condorcetOrder_spec :
    (condorcetOrder 0 1 < condorcetOrder 0 0 ∧ condorcetOrder 0 2 < condorcetOrder 0 1) ∧
    (condorcetOrder 1 2 < condorcetOrder 1 1 ∧ condorcetOrder 1 0 < condorcetOrder 1 2) ∧
    (condorcetOrder 2 0 < condorcetOrder 2 2 ∧ condorcetOrder 2 1 < condorcetOrder 2 0) := by
  decide

/-- A stochastic choice function with the distribution `condorcetLaw` exists. -/
theorem exists_condorcet : ∃ ρ : SCF (Fin 3), PreferenceRep condorcetLaw ρ := by
  have h0 : ∀ _ : Fin 3, (0 : ℝ) ≤ 1 / 3 := fun _ => by norm_num
  have := isProbabilityMeasure_finiteLaw h0 (by norm_num)
  let U : Fin 3 → Fin 3 → ℝ := fun i x => ((condorcetOrder i x : Fin _) : ℕ)
  have hU : Measurable U := measurable_of_finite U
  have hle : ∀ i x y, U i y ≤ U i x ↔ condorcetOrder i y ≤ condorcetOrder i x := fun i x y => by
    simp only [U, Nat.cast_le, Fin.val_fin_le]
  have hp : IsProper (finiteLaw fun _ : Fin 3 => (1 / 3 : ℝ)) U := by
    refine isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun i he => hxy ?_
    exact (condorcetOrder i).injective
      (le_antisymm ((hle i y x).1 he.le) ((hle i x y).1 he.ge))
  have h1 := ruRep_scfOfProper _ U hU hp
  have hw : CE.StochasticChoice.IsPreferenceDistribution condorcetLaw :=
    isPreferenceDistribution_mixPreference h0 (by norm_num) _
  refine ⟨scfOfProper _ U hU hp, hw, fun A _ x hx => ?_⟩
  rw [h1.prob_eq A x hx, condorcetLaw, sum_mixPreference]
  have h2 : argmaxEvent U A x = {i | ∀ y ∈ A, condorcetOrder i y ≤ condorcetOrder i x} := by
    ext i
    exact forall₂_congr fun y _ => hle i x y
  rw [h2]
  convert finiteLaw_real_setOf h0 fun i => ∀ y ∈ A, condorcetOrder i y ≤ condorcetOrder i x

/-- **Example 3.24, the Condorcet paradox** (Strzalecki, p. 39): with weight `1/3` on each of the
orders `x ≻ y ≻ z`, `y ≻ z ≻ x`, `z ≻ x ≻ y` we have `ρ(x, y) = ρ(y, z) = ρ(z, x) = 2/3`, and weak
stochastic transitivity fails. -/
theorem example_3_24 {ρ : SCF (Fin 3)} (h : PreferenceRep condorcetLaw ρ) :
    ρ.binary 0 1 = 2 / 3 ∧ ρ.binary 1 2 = 2 / 3 ∧ ρ.binary 2 0 = 2 / 3 ∧ ¬ WST ρ := by
  have key : ∀ x y : Fin 3, x ≠ y → ρ.binary x y =
      ∑ i with ∀ z ∈ ({x, y} : Finset (Fin 3)), condorcetOrder i z ≤ condorcetOrder i x,
        (1 / 3 : ℝ) := fun x y hxy => by
    rw [ρ.binary_of_ne hxy, h.2 {x, y} trivial x (by simp), condorcetLaw, sum_mixPreference]
    congr!
  have h01 : ρ.binary 0 1 = 2 / 3 := by
    rw [key 0 1 (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({0, 1} : Finset (Fin 3)),
        condorcetOrder i z ≤ condorcetOrder i 0).card = 2 by decide]
    norm_num
  have h12 : ρ.binary 1 2 = 2 / 3 := by
    rw [key 1 2 (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({1, 2} : Finset (Fin 3)),
        condorcetOrder i z ≤ condorcetOrder i 1).card = 2 by decide]
    norm_num
  have h20 : ρ.binary 2 0 = 2 / 3 := by
    rw [key 2 0 (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({2, 0} : Finset (Fin 3)),
        condorcetOrder i z ≤ condorcetOrder i 2).card = 2 by decide]
    norm_num
  refine ⟨h01, h12, h20, fun hw => ?_⟩
  have h1 : StochPref ρ 0 2 := hw 0 1 2 (by rw [StochPref, h01]; norm_num)
    (by rw [StochPref, h12]; norm_num)
  unfold StochPref at h1
  linarith [ρ.binary_add 0 2]

/-- **Random utility can violate weak stochastic transitivity** (Strzalecki, p. 39). -/
theorem claim_3_7_ru_not_wst : ∃ ρ : SCF (Fin 3), HasRU ρ ∧ ¬ WST ρ := by
  obtain ⟨ρ, h⟩ := exists_condorcet
  exact ⟨ρ, (hasPreferenceRep_iff_hasRU ρ).1 ⟨_, h⟩, (example_3_24 h).2.2.2⟩

/-! ### Example 3.25 -/

/-- The sides of the three dice `x, y, z = 0, 1, 2` of Example 3.25. -/
def diceSides : Fin 3 → Fin 6 → ℕ :=
  ![![2, 2, 4, 4, 9, 9], ![1, 1, 6, 6, 8, 8], ![3, 3, 5, 5, 7, 7]]

/-- The law of three independent throws of a fair die: weight `1/216` on each triple of sides. -/
noncomputable def diceLaw : Measure (Fin 3 → Fin 6) := finiteLaw fun _ => (1 / 216 : ℝ)

/-- The random utility of Example 3.25: the utility of a die is the number that it shows. -/
def diceUtility (ω : Fin 3 → Fin 6) (x : Fin 3) : ℝ := diceSides x (ω x)

/-- The dice never show equal numbers, so they define a stochastic choice function. -/
theorem exists_dice : ∃ ρ : SCF (Fin 3), RURep diceLaw diceUtility ρ := by
  have h0 : ∀ _ : Fin 3 → Fin 6, (0 : ℝ) ≤ 1 / 216 := fun _ => by norm_num
  have : IsProbabilityMeasure diceLaw := isProbabilityMeasure_finiteLaw h0 (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
    norm_num)
  have h1 : ∀ x y : Fin 3, x ≠ y → ∀ i j, diceSides x i ≠ diceSides y j := by decide
  have hp : IsProper diceLaw diceUtility := isProper_iff.2 fun x y hxy =>
    Filter.Eventually.of_forall fun ω he => h1 x y hxy (ω x) (ω y) (Nat.cast_injective he)
  exact ⟨_, ruRep_scfOfProper _ _ (measurable_of_finite _) hp⟩

/-- **Example 3.25, the intransitive dice** (Strzalecki, p. 39), corrected: each die beats the next
one with probability `ρ(x, y) = ρ(y, z) = ρ(z, x) = 5/9`, and weak stochastic transitivity fails. -/
theorem example_3_25 {ρ : SCF (Fin 3)} (h : RURep diceLaw diceUtility ρ) :
    ρ.binary 0 1 = 5 / 9 ∧ ρ.binary 1 2 = 5 / 9 ∧ ρ.binary 2 0 = 5 / 9 ∧ ¬ WST ρ := by
  have key : ∀ x y : Fin 3, x ≠ y → ρ.binary x y = ((Finset.univ.filter
      fun ω : Fin 3 → Fin 6 => diceSides y (ω y) ≤ diceSides x (ω x)).card : ℝ) / 216 := by
    intro x y hxy
    have h2 : argmaxEvent diceUtility {x, y} x =
        {ω | diceSides y (ω y) ≤ diceSides x (ω x)} := by
      ext ω
      simp [argmaxEvent, diceUtility]
    rw [ρ.binary_of_ne hxy, h.prob_eq {x, y} x (by simp), h2, diceLaw,
      finiteLaw_real_setOf (fun _ => by norm_num), Finset.sum_const, nsmul_eq_mul]
    ring
  have h01 : ρ.binary 0 1 = 5 / 9 := by
    rw [key 0 1 (by decide), show (Finset.univ.filter fun ω : Fin 3 → Fin 6 =>
      diceSides 1 (ω 1) ≤ diceSides 0 (ω 0)).card = 120 by decide +kernel]
    norm_num
  have h12 : ρ.binary 1 2 = 5 / 9 := by
    rw [key 1 2 (by decide), show (Finset.univ.filter fun ω : Fin 3 → Fin 6 =>
      diceSides 2 (ω 2) ≤ diceSides 1 (ω 1)).card = 120 by decide +kernel]
    norm_num
  have h20 : ρ.binary 2 0 = 5 / 9 := by
    rw [key 2 0 (by decide), show (Finset.univ.filter fun ω : Fin 3 → Fin 6 =>
      diceSides 0 (ω 0) ≤ diceSides 2 (ω 2)).card = 120 by decide +kernel]
    norm_num
  refine ⟨h01, h12, h20, fun hw => ?_⟩
  have h1 : StochPref ρ 0 2 := hw 0 1 2 (by rw [StochPref, h01]; norm_num)
    (by rw [StochPref, h12]; norm_num)
  unfold StochPref at h1
  linarith [ρ.binary_add 0 2]

/-- **Example 3.25 as printed is false** (Strzalecki, p. 39): the probabilities are not `2/3`. -/
theorem example_3_25_printed_false {ρ : SCF (Fin 3)} (h : RURep diceLaw diceUtility ρ) :
    ρ.binary 0 1 ≠ 2 / 3 ∧ ρ.binary 1 2 ≠ 2 / 3 ∧ ρ.binary 2 0 ≠ 2 / 3 := by
  obtain ⟨h1, h2, h3, -⟩ := example_3_25 h
  rw [h1, h2, h3]
  norm_num

end Strzalecki.FechnerTransitivity

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Simple scalability

Strzalecki, *Stochastic Choice Theory*, Section 3.7 (p. 40): Definition 3.26, Axioms 3.27-3.29 and
Proposition 3.30 (Tversky and Russo).

* Proposition 3.30 is proved for every set `X` and without Positivity, which is not used. The
  utility function is `v(x) = ρ(x, z₀)` with an arbitrary fixed `z₀`.
* A Fechnerian representation is a simple scalability representation with `H(s, t) = F(s - t)`; so
  Fechnerian models satisfy SST⁺ and SST. The converse fails, already for four alternatives.
* Substitutability and Tversky's IIA use the convention `ρ(x, x) = 1/2`: their variables may
  coincide.
-/

namespace Strzalecki.FechnerTransitivity

open Strzalecki.RandomUtility
open Strzalecki.StochasticRisk (StochPref WST SST)

variable {X : Type*}

/-! ### Definitions -/

/-- **Definition 3.26** (Strzalecki, p. 40): `(v, H)` is a **simple scalability representation** of
`ρ`: `ρ(x, y) = H(v(x), v(y))`, where on `D × D` with `D = v(X)` the function `H` is strictly
increasing in the first argument, strictly decreasing in the second one, and symmetric,
`H(s, t) = 1 - H(t, s)`. -/
structure SimpleScalabilityRep (v : X → ℝ) (H : ℝ → ℝ → ℝ) (ρ : SCF X) : Prop where
  binary_eq : ∀ x y, ρ.binary x y = H (v x) (v y)
  strictMono_left : ∀ t ∈ Set.range v, StrictMonoOn (fun s => H s t) (Set.range v)
  strictAnti_right : ∀ s ∈ Set.range v, StrictAntiOn (H s) (Set.range v)
  symm : ∀ s ∈ Set.range v, ∀ t ∈ Set.range v, H s t = 1 - H t s

/-- **Definition 3.26** (Strzalecki, p. 40): `ρ` has a simple scalability representation. -/
def HasSimpleScalability (ρ : SCF X) : Prop :=
  ∃ (v : X → ℝ) (H : ℝ → ℝ → ℝ), SimpleScalabilityRep v H ρ

/-- **Axiom 3.28, Substitutability** (Strzalecki, p. 40): `ρ(x, z) ≥ ρ(y, z)` iff
`ρ(x, y) ≥ 1/2`. -/
def Substitutability (ρ : SCF X) : Prop :=
  ∀ x y z, ρ.binary y z ≤ ρ.binary x z ↔ 1 / 2 ≤ ρ.binary x y

/-- **Axiom 3.29, Tversky's IIA** (Strzalecki, p. 40): `ρ(x, z) ≥ ρ(y, z)` iff
`ρ(x, w) ≥ ρ(y, w)`. -/
def TverskyIIA (ρ : SCF X) : Prop :=
  ∀ x y z w, ρ.binary y z ≤ ρ.binary x z ↔ ρ.binary y w ≤ ρ.binary x w

/-! ### Proposition 3.30 -/

/-- SST⁺ implies Substitutability. -/
theorem SSTPlus.substitutability {ρ : SCF X} (h : SSTPlus ρ) : Substitutability ρ := by
  have hs := ρ.binary_add
  have h1 : ∀ x y z, 1 / 2 ≤ ρ.binary x y → ρ.binary y z ≤ ρ.binary x z := by
    intro x y z hxy
    by_cases hyz : 1 / 2 ≤ ρ.binary y z
    · exact (le_max_right _ _).trans (h.1 x y z hxy hyz)
    · by_cases hzx : 1 / 2 ≤ ρ.binary z x
      · linarith [(le_max_left _ _).trans (h.1 z x y hzx hxy), hs y z, hs x z]
      · linarith [hs x z]
  refine fun x y z => ⟨fun hle => ?_, h1 x y z⟩
  by_contra! hlt
  have hyx : 1 / 2 < ρ.binary y x := by linarith [hs x y]
  have hle2 := h1 y x z hyx.le
  rcases lt_trichotomy (1 / 2) (ρ.binary x z) with hxz | hxz | hxz
  · linarith [(le_max_right _ _).trans_lt (h.2 y x z hyx hxz)]
  · linarith [(le_max_left _ _).trans (h.1 y x z hyx.le hxz.le)]
  · linarith [(le_max_left _ _).trans_lt
      (h.2 z y x (by linarith [hs y z] : 1 / 2 < ρ.binary z y) hyx), hs y z, hs x z]

/-- Substitutability implies Tversky's IIA. -/
theorem Substitutability.tverskyIIA {ρ : SCF X} (h : Substitutability ρ) : TverskyIIA ρ :=
  fun x y z w => (h x y z).trans (h x y w).symm

/-- Tversky's IIA implies simple scalability, with `v(x) = ρ(x, z₀)`. -/
theorem TverskyIIA.simpleScalability {ρ : SCF X} (h : TverskyIIA ρ) (z₀ : X) :
    ∃ H : ℝ → ℝ → ℝ, SimpleScalabilityRep (fun x => ρ.binary x z₀) H ρ := by
  have : Nonempty X := ⟨z₀⟩
  let v : X → ℝ := fun x => ρ.binary x z₀
  let g : ℝ → X := Function.invFun v
  have hg : ∀ x, v (g (v x)) = v x := fun x => Function.invFun_eq ⟨x, rfl⟩
  have hle : ∀ x y z, v y ≤ v x ↔ ρ.binary y z ≤ ρ.binary x z := fun x y z => h x y z₀ z
  have heq : ∀ x y z, v x = v y → ρ.binary x z = ρ.binary y z := fun x y z he =>
    le_antisymm ((hle y x z).1 he.le) ((hle x y z).1 he.ge)
  have heq2 : ∀ x y z, v x = v y → ρ.binary z x = ρ.binary z y := fun x y z he => by
    linarith [heq x y z he, ρ.binary_add z x, ρ.binary_add z y]
  have hH : ∀ x y, ρ.binary (g (v x)) (g (v y)) = ρ.binary x y := fun x y =>
    (heq _ _ _ (hg x)).trans (heq2 _ _ _ (hg y))
  refine ⟨fun s t => ρ.binary (g s) (g t), fun x y => (hH x y).symm, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hlt
    change ρ.binary (g (v x)) (g (v z)) < ρ.binary (g (v y)) (g (v z))
    rw [hH, hH, ← not_le, ← hle x y z, not_le]
    exact hlt
  · rintro _ ⟨z, rfl⟩ _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hlt
    change ρ.binary (g (v z)) (g (v y)) < ρ.binary (g (v z)) (g (v x))
    have h1 : ρ.binary x z < ρ.binary y z := by
      rw [← not_le, ← hle x y z, not_le]
      exact hlt
    rw [hH, hH]
    linarith [ρ.binary_add x z, ρ.binary_add y z]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact binary_swap ρ _ _

/-- In a simple scalability representation `ρ(x, y) ≥ 1/2` iff `v(x) ≥ v(y)`. -/
theorem SimpleScalabilityRep.half_le_iff {v : X → ℝ} {H : ℝ → ℝ → ℝ} {ρ : SCF X}
    (h : SimpleScalabilityRep v H ρ) {x y : X} : 1 / 2 ≤ ρ.binary x y ↔ v y ≤ v x := by
  rw [← ρ.binary_self y, h.binary_eq, h.binary_eq]
  exact (h.strictMono_left (v y) ⟨y, rfl⟩).le_iff_le ⟨y, rfl⟩ ⟨x, rfl⟩

/-- Simple scalability implies SST⁺. -/
theorem SimpleScalabilityRep.sstPlus {v : X → ℝ} {H : ℝ → ℝ → ℝ} {ρ : SCF X}
    (h : SimpleScalabilityRep v H ρ) : SSTPlus ρ := by
  have h1 : ∀ x y, 1 / 2 < ρ.binary x y ↔ v y < v x := fun x y => by
    have h2 := h.half_le_iff (x := y) (y := x)
    have h3 := ρ.binary_add x y
    constructor <;> intro h4 <;> by_contra h5
    · linarith [h2.2 (not_lt.1 h5)]
    · linarith [h2.1 (by linarith)]
  constructor
  · intro x y z hxy hyz
    have a := h.half_le_iff.1 hxy
    have b := h.half_le_iff.1 hyz
    rw [h.binary_eq, h.binary_eq, h.binary_eq]
    exact max_le ((h.strictAnti_right (v x) ⟨x, rfl⟩).antitoneOn ⟨z, rfl⟩ ⟨y, rfl⟩ b)
      ((h.strictMono_left (v z) ⟨z, rfl⟩).monotoneOn ⟨y, rfl⟩ ⟨x, rfl⟩ a)
  · intro x y z hxy hyz
    have a := (h1 x y).1 hxy
    have b := (h1 y z).1 hyz
    rw [h.binary_eq, h.binary_eq, h.binary_eq]
    exact max_lt (h.strictAnti_right (v x) ⟨x, rfl⟩ ⟨z, rfl⟩ ⟨y, rfl⟩ b)
      (h.strictMono_left (v z) ⟨z, rfl⟩ ⟨y, rfl⟩ ⟨x, rfl⟩ a)

/-- **Proposition 3.30** (Strzalecki, p. 40; Tversky and Russo): the following are equivalent:
(i) SST⁺, (ii) Substitutability, (iii) Tversky's IIA, (iv) `ρ` has a simple scalability
representation. The set `X` is arbitrary, and the assumption of Positivity in the book is not
needed. -/
theorem proposition_3_30 (ρ : SCF X) :
    List.TFAE [SSTPlus ρ, Substitutability ρ, TverskyIIA ρ, HasSimpleScalability ρ] := by
  tfae_have 1 → 2 := SSTPlus.substitutability
  tfae_have 2 → 3 := Substitutability.tverskyIIA
  tfae_have 3 → 4 := fun h => by
    rcases isEmpty_or_nonempty X with hX | ⟨⟨z₀⟩⟩
    · refine ⟨fun _ => 0, fun _ _ => 0, fun x => (hX.false x).elim, ?_, ?_, ?_⟩ <;>
        rintro _ ⟨x, -⟩ <;> exact (hX.false x).elim
    · exact ⟨_, h.simpleScalability z₀⟩
  tfae_have 4 → 1 := fun ⟨_, _, h⟩ => h.sstPlus
  tfae_finish

/-! ### Fechnerian models -/

/-- **Fechnerian representations are a special case of simple scalability** (Strzalecki, p. 40),
with `H(s, t) = F(s - t)`. -/
theorem claim_3_7_fechner_scalable {v : X → ℝ} {F : ℝ → ℝ} {ρ : SCF X} (h : FechnerRep v F ρ) :
    SimpleScalabilityRep v (fun s t => F (s - t)) ρ := by
  refine ⟨h.binary_eq, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hlt
    exact h.strictMonoOn ⟨x, z, rfl⟩ ⟨y, z, rfl⟩ (sub_lt_sub_right hlt _)
  · rintro _ ⟨z, rfl⟩ _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hlt
    exact h.strictMonoOn ⟨z, y, rfl⟩ ⟨z, x, rfl⟩ (sub_lt_sub_left hlt _)
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← neg_sub (v y) (v x), h.symm _ ⟨y, x, rfl⟩]

/-- **Fechnerian models satisfy weak stochastic transitivity** (Strzalecki, p. 40), because
`ρ(x, y) ≥ 1/2` iff `v(x) ≥ v(y)`. -/
theorem claim_3_7_fechner_wst {ρ : SCF X} (h : HasFechnerRep ρ) : WST ρ := by
  obtain ⟨v, F, h⟩ := h
  exact fun x y z h1 h2 => h.half_le_iff.2 ((h.half_le_iff.1 h2).trans (h.half_le_iff.1 h1))

/-- **Fechnerian models satisfy strong stochastic transitivity** (Strzalecki, p. 40, "why?"), and
even SST⁺. -/
theorem claim_3_7_fechner_sst {ρ : SCF X} (h : HasFechnerRep ρ) : SSTPlus ρ ∧ SST ρ := by
  obtain ⟨v, F, h⟩ := h
  exact ⟨(claim_3_7_fechner_scalable h).sstPlus, (claim_3_7_fechner_scalable h).sstPlus.1⟩

/-- The binary choice probabilities of a simply scalable model that is not Fechnerian. -/
noncomputable def scalableTable : Fin 4 → Fin 4 → ℝ :=
  ![![1 / 2, 14 / 20, 15 / 20, 18 / 20], ![6 / 20, 1 / 2, 12 / 20, 16 / 20],
    ![5 / 20, 8 / 20, 1 / 2, 12 / 20], ![2 / 20, 4 / 20, 8 / 20, 1 / 2]]

/-- **Simple scalability, and hence strong transitivity, is satisfied by a wider class than the
Fechnerian models** (Strzalecki, p. 40): on four alternatives there is a simply scalable `ρ`, with
all probabilities strictly between zero and one, that violates the Quadruple condition. -/
theorem claim_3_7_wider_class :
    ∃ ρ : SCF (Fin 4), HasSimpleScalability ρ ∧ SST ρ ∧ ¬ HasFechnerRep ρ := by
  obtain ⟨ρ, h⟩ := exists_scf_of_binary scalableTable
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [scalableTable])
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [scalableTable])
  have h1 : Substitutability ρ := fun x y z => by
    rw [h, h, h]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [scalableTable]
  have h0 : SSTPlus ρ := ((proposition_3_30 ρ).out 2 1).1 h1
  refine ⟨ρ, ((proposition_3_30 ρ).out 2 4).1 h1, h0.1, fun h2 => ?_⟩
  have h3 := claim_3_6_quadruple_necessary h2 0 1 3 2
  rw [h, h, h, h] at h3
  norm_num [scalableTable] at h3

/-! ### The connection with the axiom of Gul, Natenzon and Pesendorfer -/

/-- **Tversky's IIA is the singleton version of Axiom 3.7** (Strzalecki, p. 40): the axiom of Gul,
Natenzon and Pesendorfer for the menus `{x}, {y}, {z}, {w}` says that `ρ(x, z) ≥ ρ(y, z)` iff
`ρ(x, w) ≥ ρ(y, w)`, for `x, y ∉ {z, w}`. -/
theorem claim_3_7_gnp_singleton [DecidableEq X] {ρ : SCF X} (h : LogitMixtures.GNPIIA ρ)
    {x y z w : X} (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    ρ.binary y z ≤ ρ.binary x z ↔ ρ.binary y w ≤ ρ.binary x w := by
  have h1 : ∀ a b, a ≠ b → LogitMixtures.share ρ {a} {b} = ρ.binary a b := fun a b hab => by
    rw [ρ.binary_of_ne hab]
    rw [LogitMixtures.share, LogitMixtures.chosenFrom, Finset.sum_singleton, ← Finset.insert_eq]
  have h2 : Disjoint ({x} ∪ {y} : Finset X) ({z} ∪ {w}) := by
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_singleton]
    rintro a (rfl | rfl) (rfl | rfl) <;> contradiction
  rw [← h1 y z hyz, ← h1 x z hxz, ← h1 y w hyw, ← h1 x w hxw]
  refine ⟨h {x} {y} {z} {w} ?_ ?_ ?_ ?_ h2, h {x} {y} {w} {z} ?_ ?_ ?_ ?_ ?_⟩
  case refine_9 => rwa [Finset.union_comm {w} {z}]
  all_goals exact Finset.singleton_nonempty _

end Strzalecki.FechnerTransitivity

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Moderate utility

Strzalecki, *Stochastic Choice Theory*, Section 3.7 (pp. 40-41): Axiom 3.31 and Proposition 3.32
(He and Natenzon). The book cites the result without a proof; the proof here is our own.

* `ModerateUtilityRep v d F ρ`: `ρ(x, y) = F((v(x) - v(y)) / d(x, y))` for `x ≠ y`, where `d` is a
  metric and `F` is strictly increasing with `F(-t) = 1 - F(t)` on the set `D` of all ratios with
  `x ≠ y`. The book does not say what `0/0` means for `x = y`; we ask for the formula only for
  `x ≠ y`. With `0/0 = 0` it can be had for all `x, y`.
* Necessity of MST⁺ holds for every set `X`. For sufficiency let `v(x)` be the number of
  alternatives `z` with `x ≽* z`, let `q(x, y) = max (ρ(x, y), ρ(y, x))` and take
  `d(x, y) = |v(x) - v(y)| (1 + exp(-M q(x, y)))` if `v(x) ≠ v(y)`, and `d(x, y) = 1` if `x ≠ y` but
  `v(x) = v(y)`. For large `M` all distances are so close to `|v(x) - v(y)|` that only the triangle
  inequalities along `x ≽* y ≽* z` matter, and these reduce to
  `(v(x) - v(z)) exp(-M q(x, z)) ≤ max (exp(-M q(x, y)), exp(-M q(y, z)))`, which is MST⁺.
* If all binary choice probabilities are positive, `F` can be a continuous strictly increasing
  function from `ℝ` to `(0, 1)`. If some binary probability is one, `F` cannot be strictly
  increasing on `ℝ` with values in `[0, 1]`, so the "appropriate domain" of the book is needed.
* The representation of weak transitivity with a semimetric (p. 41) is proved as well, and an
  example shows that Proposition 3.32 fails for some infinite `X`.
-/

namespace Strzalecki.FechnerTransitivity

open Filter Strzalecki.RandomUtility
open Strzalecki.StochasticRisk (StochPref WST SST)

variable {X : Type*}

/-! ### Definitions -/

/-- A **semimetric**: a distance that need not satisfy the triangle inequality (Strzalecki,
p. 41). -/
structure IsDistanceSemimetric (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero_iff : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x

/-- A **distance metric** `d : X × X → ℝ₊` (Strzalecki, p. 40). -/
structure IsDistanceMetric (d : X → X → ℝ) : Prop where
  semimetric : IsDistanceSemimetric d
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- The distance of a metric space is a distance metric. -/
theorem isDistanceMetric_dist (Y : Type*) [MetricSpace Y] :
    IsDistanceMetric (fun x y : Y => dist x y) :=
  ⟨⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero, dist_comm⟩, dist_triangle⟩

theorem IsDistanceSemimetric.pos {d : X → X → ℝ} (h : IsDistanceSemimetric d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (h.nonneg x y) fun he => hxy ((h.eq_zero_iff x y).1 he.symm)

/-- The domain `D` of `F`: all ratios `(v(x) - v(y)) / d(x, y)` with `x ≠ y`. -/
def utilityRatios (v : X → ℝ) (d : X → X → ℝ) : Set ℝ :=
  {t | ∃ x y, x ≠ y ∧ (v x - v y) / d x y = t}

/-- The formula of the moderate utility model: `ρ(x, y) = F((v(x) - v(y)) / d(x, y))` for `x ≠ y`,
with `F` strictly increasing and `F(-t) = 1 - F(t)` on the set of all ratios. -/
structure RatioRep (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ) (ρ : SCF X) : Prop where
  binary_eq : ∀ x y, x ≠ y → ρ.binary x y = F ((v x - v y) / d x y)
  strictMonoOn : StrictMonoOn F (utilityRatios v d)
  symm : ∀ t ∈ utilityRatios v d, F (-t) = 1 - F t

/-- **Moderate utility** (Strzalecki, p. 40): `ρ(x, y) = F((v(x) - v(y)) / d(x, y))` with a distance
metric `d`. -/
structure ModerateUtilityRep (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ) (ρ : SCF X) : Prop where
  metric : IsDistanceMetric d
  ratio : RatioRep v d F ρ

/-- `ρ` has a **moderate utility representation** (Strzalecki, p. 40). -/
def HasModerateUtilityRep (ρ : SCF X) : Prop :=
  ∃ (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ), ModerateUtilityRep v d F ρ

/-! ### Necessity -/

/-- In a ratio representation, `ρ(x, y) ≥ 1/2` iff `v(x) ≥ v(y)`. -/
theorem RatioRep.half_le_iff {v : X → ℝ} {d : X → X → ℝ} {F : ℝ → ℝ} {ρ : SCF X}
    (h : RatioRep v d F ρ) (hd : IsDistanceSemimetric d) {x y : X} :
    1 / 2 ≤ ρ.binary x y ↔ v y ≤ v x := by
  by_cases hxy : x = y
  · subst hxy
    simp only [ρ.binary_self, le_refl]
  have h1 : ∀ a b : X, a ≠ b → v a < v b → ρ.binary a b < 1 / 2 := by
    intro a b hab hlt
    have hr : (v a - v b) / d a b < (v b - v a) / d b a := by
      rw [hd.symm b a]
      exact div_lt_div_of_pos_right (by linarith) (hd.pos hab)
    have h2 := h.strictMonoOn ⟨a, b, hab, rfl⟩ ⟨b, a, Ne.symm hab, rfl⟩ hr
    rw [← h.binary_eq a b hab, ← h.binary_eq b a (Ne.symm hab)] at h2
    linarith [ρ.binary_add a b]
  constructor
  · intro h2
    by_contra! h3
    linarith [h1 x y hxy h3]
  · intro h2
    rcases h2.lt_or_eq with h3 | h3
    · linarith [h1 y x (Ne.symm hxy) h3, ρ.binary_add x y]
    · have h4 := h.symm _ ⟨x, y, hxy, rfl⟩
      rw [h.binary_eq x y hxy]
      rw [h3, sub_self, zero_div, neg_zero] at h4
      rw [h3, sub_self, zero_div]
      linarith

/-- The mediant inequality: if `a/p, b/q ≥ 0` and `r ≤ p + q`, then `(a + b)/r` is strictly above
the smaller one of `a/p` and `b/q`, or all three are equal. -/
theorem moderate_mediant {a b p q r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hrpq : r ≤ p + q) : a / p < (a + b) / r ∨ b / q < (a + b) / r ∨
      (a / p = (a + b) / r ∧ b / q = (a + b) / r) := by
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  have hs : 0 ≤ (a + b) / r := by positivity
  have e : (a + b) / r * r = a + b := div_mul_cancel₀ _ hr.ne'
  have e1 : (a + b) / r * p ≤ a := (le_div_iff₀ hp).1 h1
  have e2 : (a + b) / r * q ≤ b := (le_div_iff₀ hq).1 h2
  have e3 : (a + b) / r * r ≤ (a + b) / r * (p + q) := mul_le_mul_of_nonneg_left hrpq hs
  refine h3 ?_ ?_
  · rw [div_eq_iff hp.ne']
    linarith
  · rw [div_eq_iff hq.ne']
    linarith

/-- **Proposition 3.32, necessity** (Strzalecki, p. 41), for every set `X`: a moderate utility model
satisfies MST⁺. -/
theorem proposition_3_32_necessary {ρ : SCF X} (h : HasModerateUtilityRep ρ) : MSTPlus ρ := by
  obtain ⟨v, d, F, hd, h⟩ := h
  have hd' := hd.semimetric
  intro x y z hxy hyz
  have a := (h.half_le_iff hd').1 hxy
  have b := (h.half_le_iff hd').1 hyz
  unfold StochPref at hxy hyz
  by_cases e1 : x = y
  · subst e1
    rw [ρ.binary_self, min_eq_left hyz]
    rcases hyz.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, h1⟩
  by_cases e2 : y = z
  · subst e2
    rw [ρ.binary_self, min_eq_right hxy]
    rcases hxy.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, h1.symm⟩
  by_cases e3 : x = z
  · subst e3
    have h1 := ρ.binary_add x y
    right
    rw [ρ.binary_self]
    constructor <;> linarith
  have hD : ∀ a b, a ≠ b → (v a - v b) / d a b ∈ utilityRatios v d := fun a b hab =>
    ⟨a, b, hab, rfl⟩
  have e : v x - v z = (v x - v y) + (v y - v z) := by ring
  rw [h.binary_eq x y e1, h.binary_eq y z e2, h.binary_eq x z e3]
  have hm := moderate_mediant (sub_nonneg.2 a) (sub_nonneg.2 b) (hd'.pos e1) (hd'.pos e2)
    (hd'.pos e3) (hd.triangle x y z)
  rw [← e] at hm
  rcases hm with h1 | h1 | ⟨h1, h2⟩
  · exact Or.inl ((min_le_left _ _).trans_lt (h.strictMonoOn (hD x y e1) (hD x z e3) h1))
  · exact Or.inl ((min_le_right _ _).trans_lt (h.strictMonoOn (hD y z e2) (hD x z e3) h1))
  · exact Or.inr ⟨by rw [h1], by rw [h1, h2]⟩

/-! ### Tools for sufficiency -/

/-- **A utility for the stochastic preference** on a finite set: under weak stochastic transitivity
let `v(x)` be the number of `z` with `x ≽* z`. Differences of `v` are whole numbers. -/
theorem exists_stochPref_utility [Finite X] {ρ : SCF X} (h : WST ρ) :
    ∃ (v : X → ℝ) (N : ℝ), 1 ≤ N ∧ (∀ x y, StochPref ρ x y ↔ v y ≤ v x) ∧
      (∀ x y, v y < v x → v y + 1 ≤ v x) ∧ ∀ x y, v x - v y ≤ N := by
  classical
  have := Fintype.ofFinite X
  let c : X → ℕ := fun x => (Finset.univ.filter fun z => StochPref ρ x z).card
  have h1 : ∀ x y, StochPref ρ x y → c y ≤ c x := fun x y hxy =>
    Finset.card_le_card fun z hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact h x y z hxy hz
  have h2 : ∀ x y, ¬ StochPref ρ x y → c x < c y := fun x y hxy => by
    have hyx := (stochPref_total ρ x y).resolve_left hxy
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨y, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact h y x z hyx hz
    · simpa using stochPref_refl ρ y
    · simpa using hxy
  refine ⟨fun x => c x, Fintype.card X + 1, by simp, fun x y => ?_, fun x y hlt => ?_,
    fun x y => ?_⟩
  · rw [Nat.cast_le]
    exact ⟨h1 x y, fun hle => by_contra fun hn => absurd (h2 x y hn) (not_lt.2 hle)⟩
  · change (c y : ℝ) < c x at hlt
    change (c y : ℝ) + 1 ≤ c x
    exact_mod_cast hlt
  · have h3 : (c x : ℝ) ≤ Fintype.card X := by exact_mod_cast Finset.card_le_univ _
    have h4 : (0 : ℝ) ≤ c y := Nat.cast_nonneg _
    linarith

/-- Given finitely many positive numbers `c`, all numbers `N exp(-M c)` are at most one for some
large `M`. -/
theorem exists_exp_scale {ι : Type*} [Finite ι] (N : ℝ) (c : ι → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, 0 < c i → N * Real.exp (-M * c i) ≤ 1 := by
  have h1 : ∀ i, ∀ᶠ M : ℝ in atTop, 0 < c i → N * Real.exp (-M * c i) ≤ 1 := by
    intro i
    by_cases hc : 0 < c i
    · have h2 : Tendsto (fun M : ℝ => N * Real.exp (-M * c i)) atTop (nhds (N * 0)) := by
        refine Tendsto.const_mul N (Real.tendsto_exp_atBot.comp ?_)
        simp only [neg_mul]
        exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hc)
      rw [mul_zero] at h2
      exact (h2.eventually_lt_const one_pos).mono fun _ h _ => h.le
    · exact Eventually.of_forall fun _ h => absurd h hc
  obtain ⟨M, h2, h3⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 h1)).exists
  exact ⟨M, h2, h3⟩

/-- **From ordinal data to `F`**: if `q` orders the pairs as `ρ` does and `q(y, x) = -q(x, y)`, then
`ρ(x, y) = F(q(x, y))` for all `x, y`, with `F` strictly increasing and symmetric on the values
of `q`. -/
theorem exists_ratio_transform {ρ : SCF X} {q : X → X → ℝ}
    (h : ∀ x y z w, ρ.binary z w ≤ ρ.binary x y ↔ q z w ≤ q x y) (hs : ∀ x y, q y x = -q x y) :
    ∃ F : ℝ → ℝ, (∀ x y, ρ.binary x y = F (q x y)) ∧ StrictMonoOn F {t | ∃ x y, q x y = t} ∧
      ∀ t ∈ {t | ∃ x y, q x y = t}, F (-t) = 1 - F t := by
  classical
  let F : ℝ → ℝ := fun t => if ht : ∃ x y, q x y = t then ρ.binary ht.choose ht.choose_spec.choose
    else 0
  have hF : ∀ x y, F (q x y) = ρ.binary x y := fun x y => by
    have ht : ∃ a b, q a b = q x y := ⟨x, y, rfl⟩
    have h1 : F (q x y) = ρ.binary ht.choose ht.choose_spec.choose := dite_eq_left ht
    have h2 := ht.choose_spec.choose_spec
    rw [h1]
    exact le_antisymm ((h _ _ _ _).2 h2.le) ((h _ _ _ _).2 h2.ge)
  refine ⟨F, fun x y => (hF x y).symm, ?_, ?_⟩
  · rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ hlt
    rw [hF, hF, ← not_le, h, not_le]
    exact hlt
  · rintro _ ⟨x, y, rfl⟩
    rw [← hs, hF, hF, binary_swap]

/-- The scale of the ratios: `s(p) = 1/(1 + exp(-M p))` for `p > 1/2`, `s(1/2) = 0` and
`s(1 - p) = -s(p)`. -/
noncomputable def moderateScale (M p : ℝ) : ℝ :=
  if 1 / 2 < p then 1 / (1 + Real.exp (-M * p)) else
    if p = 1 / 2 then 0 else -(1 / (1 + Real.exp (-M * (1 - p))))

theorem moderateScale_strictMono {M : ℝ} (hM : 0 < M) : StrictMono (moderateScale M) := by
  have hpos : ∀ t : ℝ, 0 < 1 / (1 + Real.exp t) := fun t => by positivity
  have hanti : ∀ s t : ℝ, s < t → 1 / (1 + Real.exp (-M * s)) < 1 / (1 + Real.exp (-M * t)) := by
    intro s t hst
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have : Real.exp (-M * t) < Real.exp (-M * s) := Real.exp_lt_exp.2 (by nlinarith)
    linarith
  intro p r hpr
  unfold moderateScale
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | exact hanti p r hpr
    | linarith [hpos (-M * p), hpos (-M * r), hpos (-M * (1 - p)), hpos (-M * (1 - r))]
    | exact absurd (lt_of_le_of_ne (not_lt.1 ‹¬ 1 / 2 < r›) ‹¬ r = 1 / 2›) (by linarith)
    | exact neg_lt_neg (hanti _ _ (by linarith))

/-! ### Sufficiency -/

variable {v : X → ℝ} {N : ℝ} {e : X → X → ℝ}

variable (v e) in
open Classical in
/-- The distance of the proof: `|v(x) - v(y)| (1 + e(x, y))`, replaced by one for `x ≠ y` with
`v(x) = v(y)`. -/
noncomputable def moderateDist (x y : X) : ℝ :=
  if x = y then 0 else if v x = v y then 1 else |v x - v y| * (1 + e x y)

theorem moderateDist_symm (he : ∀ x y, e x y = e y x) (x y : X) :
    moderateDist v e x y = moderateDist v e y x := by
  by_cases hxy : x = y
  · rw [hxy]
  by_cases hv : v x = v y
  · simp only [moderateDist, hxy, Ne.symm hxy, hv, ↓reduceIte]
  · simp only [moderateDist, hxy, Ne.symm hxy, hv, Ne.symm hv, ↓reduceIte, he x y,
      abs_sub_comm (v x) (v y)]

/-- `d(x, y)` lies between `max (1, |v(x) - v(y)|)` and `|v(x) - v(y)| + 1`. -/
theorem moderateDist_bounds (hv : ∀ x y, v y < v x → v y + 1 ≤ v x) (hN : ∀ x y, v x - v y ≤ N)
    (he : ∀ x y, 0 < e x y) (heN : ∀ x y, N * e x y ≤ 1) {x y : X} (hxy : x ≠ y) :
    1 ≤ moderateDist v e x y ∧ |v x - v y| ≤ moderateDist v e x y ∧
      moderateDist v e x y ≤ |v x - v y| + 1 := by
  have h1 := he x y
  have h2 := heN x y
  simp only [moderateDist, hxy, ↓reduceIte]
  split_ifs with h
  · rw [h, sub_self, abs_zero]
    norm_num
  · have h3 : 1 ≤ |v x - v y| := by
      rcases lt_or_gt_of_ne h with h4 | h4
      · rw [abs_of_neg (by linarith)]
        linarith [hv y x h4]
      · rw [abs_of_pos (by linarith)]
        linarith [hv x y h4]
    have h4 : |v x - v y| ≤ N := abs_le.2 ⟨by linarith [hN y x], hN x y⟩
    have h5 : |v x - v y| * e x y ≤ N * e x y := mul_le_mul_of_nonneg_right h4 h1.le
    have h6 : 0 ≤ |v x - v y| * e x y := by positivity
    rw [mul_add, mul_one]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The triangle inequality along `v(x) ≥ v(y) ≥ v(z)`; here MST⁺ is needed. -/
theorem moderateDist_between (hv : ∀ x y, v y < v x → v y + 1 ≤ v x) (hN : ∀ x y, v x - v y ≤ N)
    (he : ∀ x y, 0 < e x y) (heN : ∀ x y, N * e x y ≤ 1)
    (hm : ∀ x y z, v y ≤ v x → v z ≤ v y → N * e x z ≤ max (e x y) (e y z) ∨
      (e x z = e x y ∧ e x y = e y z)) {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : v y ≤ v x) (h2 : v z ≤ v y) :
    moderateDist v e x z ≤ moderateDist v e x y + moderateDist v e y z := by
  have b1 := moderateDist_bounds hv hN he heN hxy
  have b2 := moderateDist_bounds hv hN he heN hyz
  have b3 := moderateDist_bounds hv hN he heN hxz
  rw [abs_of_nonneg (by linarith)] at b1 b2 b3
  rcases h1.lt_or_eq with h3 | h3
  · rcases h2.lt_or_eq with h4 | h4
    · have e1 : moderateDist v e x y = (v x - v y) * (1 + e x y) := by
        simp only [moderateDist, hxy, h3.ne', ↓reduceIte, abs_of_pos (sub_pos.2 h3)]
      have e2 : moderateDist v e y z = (v y - v z) * (1 + e y z) := by
        simp only [moderateDist, hyz, h4.ne', ↓reduceIte, abs_of_pos (sub_pos.2 h4)]
      have e3 : moderateDist v e x z = (v x - v z) * (1 + e x z) := by
        simp only [moderateDist, hxz, (h4.trans h3).ne', ↓reduceIte,
          abs_of_pos (sub_pos.2 (h4.trans h3))]
      rw [e1, e2, e3]
      have p1 := he x y
      have p2 := he y z
      have p3 := he x z
      have g1 := hv x y h3
      have g2 := hv y z h4
      have key : (v x - v z) * e x z ≤ (v x - v y) * e x y + (v y - v z) * e y z := by
        rcases hm x y z h1 h2 with h5 | ⟨h5, h6⟩
        · have q0 : (v x - v z) * e x z ≤ N * e x z := mul_le_mul_of_nonneg_right (hN x z) p3.le
          have q1 : 1 * e x y ≤ (v x - v y) * e x y :=
            mul_le_mul_of_nonneg_right (by linarith) p1.le
          have q2 : 1 * e y z ≤ (v y - v z) * e y z :=
            mul_le_mul_of_nonneg_right (by linarith) p2.le
          rcases le_max_iff.1 h5 with h6 | h6 <;> linarith
        · rw [h5, ← h6]
          exact le_of_eq (by ring)
      linarith
    · linarith
  · linarith

/-- The distance of the proof is a metric. -/
theorem isDistanceMetric_moderateDist (hv : ∀ x y, v y < v x → v y + 1 ≤ v x)
    (hN : ∀ x y, v x - v y ≤ N) (he : ∀ x y, 0 < e x y) (hes : ∀ x y, e x y = e y x)
    (heN : ∀ x y, N * e x y ≤ 1)
    (hm : ∀ x y z, v y ≤ v x → v z ≤ v y → N * e x z ≤ max (e x y) (e y z) ∨
      (e x z = e x y ∧ e x y = e y z)) : IsDistanceMetric (moderateDist v e) := by
  have h0 : ∀ x, moderateDist v e x x = 0 := fun x => by simp [moderateDist]
  have hs := moderateDist_symm (v := v) hes
  have hb : ∀ {x y}, x ≠ y → 1 ≤ moderateDist v e x y ∧ |v x - v y| ≤ moderateDist v e x y ∧
      moderateDist v e x y ≤ |v x - v y| + 1 := fun h => moderateDist_bounds hv hN he heN h
  have hn : ∀ x y, 0 ≤ moderateDist v e x y := fun x y => by
    by_cases h : x = y
    · rw [h, h0]
    · linarith [(hb h).1]
  refine ⟨⟨hn, fun x y => ⟨fun h => ?_, fun h => h ▸ h0 x⟩, hs⟩, fun x y z => ?_⟩
  · by_contra hxy
    linarith [(hb hxy).1]
  by_cases hxy : x = y
  · rw [hxy, h0, zero_add]
  by_cases hyz : y = z
  · rw [hyz, h0, add_zero]
  by_cases hxz : x = z
  · rw [hxz, h0]
    exact add_nonneg (hn _ _) (hn _ _)
  rcases le_total (v y) (v x) with h1 | h1 <;> rcases le_total (v z) (v y) with h2 | h2
  · exact moderateDist_between hv hN he heN hm hxy hyz hxz h1 h2
  · have b1 := hb hxy
    have b2 := hb hyz
    have b3 := hb hxz
    rw [abs_of_nonneg (by linarith)] at b1
    rw [abs_of_nonpos (by linarith)] at b2
    rcases abs_cases (v x - v z) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at b3
    · rcases h2.lt_or_eq with h3 | h3 <;> [have := hv _ _ h3; skip] <;> linarith
    · rcases h1.lt_or_eq with h3 | h3 <;> [have := hv _ _ h3; skip] <;> linarith
  · have b1 := hb hxy
    have b2 := hb hyz
    have b3 := hb hxz
    rw [abs_of_nonpos (by linarith)] at b1
    rw [abs_of_nonneg (by linarith)] at b2
    rcases abs_cases (v x - v z) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at b3
    · rcases h1.lt_or_eq with h3 | h3 <;> [have := hv _ _ h3; skip] <;> linarith
    · rcases h2.lt_or_eq with h3 | h3 <;> [have := hv _ _ h3; skip] <;> linarith
  · rw [hs x z, hs x y, hs y z, add_comm]
    exact moderateDist_between hv hN he heN hm (Ne.symm hyz) (Ne.symm hxy) (Ne.symm hxz) h2 h1

/-- **The construction behind Proposition 3.32**: for a finite `X` and `ρ` with MST⁺ there are `v`,
a metric `d` and a strictly increasing `s` with `(v(x) - v(y)) / d(x, y) = s(ρ(x, y))` for all
`x, y` (with `0/0 = 0`). -/
theorem exists_moderate_scale [Finite X] {ρ : SCF X} (h : MSTPlus ρ) :
    ∃ (v : X → ℝ) (d : X → X → ℝ) (s : ℝ → ℝ), IsDistanceMetric d ∧ StrictMono s ∧
      ∀ x y, (v x - v y) / d x y = s (ρ.binary x y) := by
  obtain ⟨v, N, hN1, hpref, hv, hN⟩ :=
    exists_stochPref_utility (claim_3_7_mst_wst (claim_3_7_mstPlus_mst h))
  let q : X → X → ℝ := fun x y => max (ρ.binary x y) (ρ.binary y x)
  have hq : ∀ x y, 1 / 2 ≤ q x y := fun x y => by
    rcases stochPref_total ρ x y with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · exact h1.trans (le_max_right _ _)
  have hqv : ∀ x y, v y ≤ v x → q x y = ρ.binary x y := fun x y hxy => by
    have h1 : 1 / 2 ≤ ρ.binary x y := (hpref x y).2 hxy
    exact max_eq_left (by linarith [ρ.binary_add x y])
  obtain ⟨M, hM, hscale⟩ := exists_exp_scale N fun i : Option ((X × X) × (X × X)) =>
    i.elim (1 / 2) fun i => q i.1.1 i.1.2 - q i.2.1 i.2.2
  let e : X → X → ℝ := fun x y => Real.exp (-M * q x y)
  have he : ∀ x y, 0 < e x y := fun x y => Real.exp_pos _
  have hes : ∀ x y, e x y = e y x := fun x y => by simp only [e, q, max_comm]
  have heN : ∀ x y, N * e x y ≤ 1 := fun x y => by
    refine le_trans ?_ (hscale none (by norm_num))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
    exact mul_le_mul_of_nonpos_left (hq x y) (by linarith)
  have hdrop : ∀ x y z w, q z w < q x y → N * e x y ≤ e z w := fun x y z w hlt => by
    have h1 : N * Real.exp (-M * (q x y - q z w)) ≤ 1 :=
      hscale (some ((x, y), (z, w))) (sub_pos.2 hlt)
    have h2 : e x y = Real.exp (-M * (q x y - q z w)) * e z w := by
      change Real.exp _ = _ * Real.exp _
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2, ← mul_assoc]
    exact mul_le_of_le_one_left (he z w).le h1
  have hm : ∀ x y z, v y ≤ v x → v z ≤ v y → N * e x z ≤ max (e x y) (e y z) ∨
      (e x z = e x y ∧ e x y = e y z) := by
    intro x y z h1 h2
    have h3 := h x y z ((hpref x y).2 h1) ((hpref y z).2 h2)
    rw [← hqv x y h1, ← hqv y z h2, ← hqv x z (h2.trans h1)] at h3
    rcases h3 with h3 | ⟨h3, h4⟩
    · rcases min_lt_iff.1 h3 with h4 | h4
      · exact Or.inl ((hdrop _ _ _ _ h4).trans (le_max_left _ _))
      · exact Or.inl ((hdrop _ _ _ _ h4).trans (le_max_right _ _))
    · exact Or.inr ⟨by simp only [e, h3], by simp only [e, h4]⟩
  refine ⟨v, moderateDist v e, moderateScale M,
    isDistanceMetric_moderateDist hv hN he hes heN hm, moderateScale_strictMono hM, ?_⟩
  have hhalf : ∀ x y, v x = v y → ρ.binary x y = 1 / 2 := fun x y hxy => by
    have h1 : 1 / 2 ≤ ρ.binary x y := (hpref x y).2 hxy.ge
    have h2 : 1 / 2 ≤ ρ.binary y x := (hpref y x).2 hxy.le
    linarith [ρ.binary_add x y]
  have hgt : ∀ x y, v y < v x →
      (v x - v y) / moderateDist v e x y = 1 / (1 + Real.exp (-M * ρ.binary x y)) ∧
        1 / 2 < ρ.binary x y := by
    intro x y hlt
    have hne : x ≠ y := fun h => hlt.ne' (h ▸ rfl)
    have h1 : v x - v y ≠ 0 := (sub_pos.2 hlt).ne'
    constructor
    · simp only [moderateDist, hne, hlt.ne', ↓reduceIte, abs_of_pos (sub_pos.2 hlt), e,
        hqv x y hlt.le]
      rw [div_mul_eq_div_div, div_self h1]
    · rw [← not_stochPref_iff, hpref, not_le]
      exact hlt
  intro x y
  rcases lt_trichotomy (v x) (v y) with h1 | h1 | h1
  · obtain ⟨h2, h3⟩ := hgt y x h1
    have h4 := ρ.binary_add x y
    have h5 : ¬ 1 / 2 < ρ.binary x y := by linarith
    have h6 : ρ.binary x y ≠ 1 / 2 := by
      intro h7
      linarith
    have h7 : 1 - ρ.binary x y = ρ.binary y x := by linarith
    simp only [moderateScale, h5, h6, ↓reduceIte, h7]
    rw [← h2, moderateDist_symm hes x y]
    ring
  · rw [hhalf x y h1, h1, sub_self, zero_div]
    simp [moderateScale]
  · obtain ⟨h2, h3⟩ := hgt x y h1
    simp only [moderateScale, h3, ↓reduceIte]
    exact h2

/-- The ratios of a scale representation are antisymmetric. -/
theorem ratio_antisymm {d : X → X → ℝ} (hd : IsDistanceSemimetric d) (v : X → ℝ) (x y : X) :
    (v y - v x) / d y x = -((v x - v y) / d x y) := by
  rw [hd.symm y x]
  ring

/-- **Proposition 3.32, sufficiency** (Strzalecki, p. 41): if `X` is finite and `ρ` satisfies MST⁺,
then there are `v`, a metric `d` and `F` with `ρ(x, y) = F((v(x) - v(y)) / d(x, y))`; with the
convention `0/0 = 0` the formula holds also for `x = y`. -/
theorem proposition_3_32_sufficient [Finite X] {ρ : SCF X} (h : MSTPlus ρ) :
    ∃ (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ), ModerateUtilityRep v d F ρ ∧
      ∀ x y, ρ.binary x y = F ((v x - v y) / d x y) := by
  obtain ⟨v, d, s, hd, hs, hr⟩ := exists_moderate_scale h
  obtain ⟨F, h1, h2, h3⟩ := exists_ratio_transform (ρ := ρ) (q := fun x y => (v x - v y) / d x y)
    (fun x y z w => by rw [hr, hr, hs.le_iff_le]) (ratio_antisymm hd.semimetric v)
  have hsub : utilityRatios v d ⊆ {t | ∃ x y, (v x - v y) / d x y = t} :=
    fun t ⟨x, y, _, ht⟩ => ⟨x, y, ht⟩
  exact ⟨v, d, F, ⟨hd, fun x y _ => h1 x y, h2.mono hsub, fun t ht => h3 t (hsub ht)⟩, h1⟩

/-- **Proposition 3.32** (Strzalecki, p. 41; He and Natenzon): if `X` is finite, then `ρ` satisfies
MST⁺ if and only if it has a moderate utility representation. -/
theorem proposition_3_32 [Finite X] (ρ : SCF X) : MSTPlus ρ ↔ HasModerateUtilityRep ρ := by
  refine ⟨fun h => ?_, proposition_3_32_necessary⟩
  obtain ⟨v, d, F, h1, -⟩ := proposition_3_32_sufficient h
  exact ⟨v, d, F, h1⟩

/-! ### The domain of `F` -/

/-- A strictly increasing function on a finite set of real numbers extends to a continuous strictly
increasing function on `ℝ`. -/
theorem exists_strictMono_extension {D : Set ℝ} (hD : D.Finite) {f : ℝ → ℝ}
    (hf : StrictMonoOn f D) :
    ∃ H : ℝ → ℝ, StrictMono H ∧ Continuous H ∧ ∀ t ∈ D, H t = f t := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, strictMono_id, continuous_id, fun _ h => h.elim⟩
  have hsmall : ∀ c δ : ℝ, 0 < δ → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε * c ≤ δ := by
    intro c δ hδ
    have h1 : Tendsto (fun ε : ℝ => ε * c) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * c)) :=
      (tendsto_id.mul_const c).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h1
    exact (h1.eventually_lt_const hδ).mono fun _ h => h.le
  have hall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ s ∈ D, ∀ t ∈ D, s < t →
      ε * (t - s) ≤ f t - f s ∧ ε * (f t - f s) ≤ t - s := by
    refine (eventually_all_finite hD).2 fun s hs => (eventually_all_finite hD).2 fun t ht => ?_
    by_cases hst : s < t
    · filter_upwards [hsmall (t - s) _ (sub_pos.2 (hf hs ht hst)),
        hsmall (f t - f s) _ (sub_pos.2 hst)] with ε h1 h2 _ using ⟨h1, h2⟩
    · exact Eventually.of_forall fun _ h => absurd h hst
  obtain ⟨ε, h1, h2, hε⟩ := (hall.and ((hsmall 1 1 one_pos).and self_mem_nhdsWithin)).exists
  have hε0 : 0 < ε := hε
  let S := hD.toFinset
  have hS : S.Nonempty := hD.toFinset_nonempty.2 hne
  let g : ℝ → ℝ → ℝ := fun d t => f d + max (ε * (t - d)) ((t - d) / ε)
  have hg : ∀ d, StrictMono (g d) := fun d s t hst => by
    have a1 : ε * (s - d) < ε * (t - d) := mul_lt_mul_of_pos_left (by linarith) hε0
    have a2 : (s - d) / ε < (t - d) / ε := div_lt_div_of_pos_right (by linarith) hε0
    have a3 := max_lt_max a1 a2
    change f d + _ < f d + _
    linarith
  refine ⟨fun t => S.inf' hS fun d => g d t, fun s t hst => ?_, ?_, fun t ht => ?_⟩
  · obtain ⟨d, hd, he⟩ := S.exists_mem_eq_inf' hS fun d => g d t
    change S.inf' hS (fun d => g d s) < S.inf' hS fun d => g d t
    rw [he]
    exact (Finset.inf'_le _ hd).trans_lt (hg d hst)
  · refine Continuous.finset_inf'_apply hS fun d _ => ?_
    change Continuous fun t => f d + max (ε * (t - d)) ((t - d) / ε)
    fun_prop
  · refine le_antisymm ?_ (Finset.le_inf' _ _ fun d hd => ?_)
    · refine (Finset.inf'_le _ (hD.mem_toFinset.2 ht)).trans (le_of_eq ?_)
      simp [g]
    · have hd' : d ∈ D := hD.mem_toFinset.1 hd
      change f t ≤ f d + max (ε * (t - d)) ((t - d) / ε)
      rcases lt_trichotomy d t with h3 | h3 | h3
      · have h4 := (h1 d hd' t ht h3).2
        have h5 : f t - f d ≤ (t - d) / ε := by
          rw [le_div_iff₀ hε0]
          linarith
        linarith [le_max_right (ε * (t - d)) ((t - d) / ε)]
      · simp [h3]
      · have h4 := (h1 t ht d hd' h3).1
        linarith [le_max_left (ε * (t - d)) ((t - d) / ε)]

/-- **Proposition 3.32 with `F` defined on the whole real line**: if `X` is finite, `ρ` satisfies
MST⁺ and all binary choice probabilities are positive, then `F : ℝ → (0, 1)` can be chosen
continuous and strictly increasing with `F(-t) = 1 - F(t)` for all real `t`. -/
theorem proposition_3_32_positive [Finite X] {ρ : SCF X} (h : MSTPlus ρ)
    (hpos : ∀ x y, 0 < ρ.binary x y) :
    ∃ (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ), IsDistanceMetric d ∧ StrictMono F ∧ Continuous F ∧
      (∀ t, F (-t) = 1 - F t) ∧ (∀ t, 0 < F t ∧ F t < 1) ∧
        ∀ x y, ρ.binary x y = F ((v x - v y) / d x y) := by
  obtain ⟨v, d, s, hd, hs, hr⟩ := exists_moderate_scale h
  obtain ⟨F, h1, h2, h3⟩ := exists_ratio_transform (ρ := ρ) (q := fun x y => (v x - v y) / d x y)
    (fun x y z w => by rw [hr, hr, hs.le_iff_le]) (ratio_antisymm hd.semimetric v)
  have hfin : {t | ∃ x y, (v x - v y) / d x y = t}.Finite := by
    refine (Set.finite_range fun p : X × X => (v p.1 - v p.2) / d p.1 p.2).subset ?_
    rintro t ⟨x, y, rfl⟩
    exact ⟨(x, y), rfl⟩
  have hF1 : ∀ x y, 0 < ρ.binary x y ∧ ρ.binary x y < 1 := fun x y =>
    ⟨hpos x y, by linarith [hpos y x, ρ.binary_add x y]⟩
  obtain ⟨H, hH, hHc, hHe⟩ := exists_strictMono_extension hfin
    (f := fun t => Real.log (F t) - Real.log (1 - F t)) (by
      rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ hlt
      have h4 := h2 ⟨x, y, rfl⟩ ⟨z, w, rfl⟩ hlt
      have h5 := hF1 x y
      have h6 := hF1 z w
      rw [h1] at h5 h6
      have h7 := Real.log_lt_log h5.1 h4
      have h8 := Real.log_lt_log (sub_pos.2 h6.2) (sub_lt_sub_left h4 1)
      change Real.log _ - Real.log _ < Real.log _ - Real.log _
      linarith)
  let L : ℝ → ℝ := fun t => 1 / (1 + Real.exp (-t))
  have hL : StrictMono L := fun s t hst => by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    linarith [Real.exp_lt_exp.2 (neg_lt_neg hst)]
  have hLs : ∀ t, L (-t) = 1 - L t := fun t => by
    have h4 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h5 := Real.exp_pos t
    have h6 := Real.exp_pos (-t)
    simp only [L, neg_neg]
    field_simp
    linarith
  have hLlog : ∀ p : ℝ, 0 < p → p < 1 → L (Real.log p - Real.log (1 - p)) = p := fun p h4 h5 => by
    have h6 : 0 < 1 - p := sub_pos.2 h5
    simp only [L]
    rw [neg_sub, Real.exp_sub, Real.exp_log h4, Real.exp_log h6]
    field_simp
    ring
  let K : ℝ → ℝ := fun t => (H t - H (-t)) / 2
  have hK : StrictMono K := fun s t hst => by
    have h4 := hH hst
    have h5 := hH (neg_lt_neg hst)
    change (_ - _) / 2 < (_ - _) / 2
    linarith
  refine ⟨v, d, fun t => L (K t), hd, hL.comp hK, ?_, fun t => ?_, fun t => ⟨?_, ?_⟩, fun x y => ?_⟩
  · have hKc : Continuous K := by
      change Continuous fun t => (H t - H (-t)) / 2
      fun_prop
    have hLc : Continuous L :=
      continuous_const.div (by fun_prop) fun t => by positivity
    exact hLc.comp hKc
  · have h4 : K (-t) = -K t := by
      change (_ - H (- -t)) / 2 = _
      rw [neg_neg]
      ring
    change L (K (-t)) = _
    rw [h4, hLs]
  · positivity
  · change 1 / (1 + Real.exp (-K t)) < 1
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos (-K t)]
  · have hx := hHe _ ⟨x, y, rfl⟩
    have hy := hHe _ ⟨y, x, rfl⟩
    have h4 := hF1 x y
    rw [ratio_antisymm hd.semimetric v x y] at hy
    simp only [← h1] at hx
    rw [h3 _ ⟨x, y, rfl⟩, ← h1, sub_sub_cancel] at hy
    have h5 : K ((v x - v y) / d x y) =
        Real.log (ρ.binary x y) - Real.log (1 - ρ.binary x y) := by
      change (_ - _) / 2 = _
      rw [hx, hy]
      ring
    change _ = L (K _)
    rw [h5, hLlog _ h4.1 h4.2]

/-- **`F` needs "an appropriate domain"** (Strzalecki, p. 40): if `ρ(x, y) = 1` for some `x, y`,
then no strictly increasing `F` from all of `ℝ` to `[0, 1]` gives `ρ(x, y) = F(t)` for a
real `t`. -/
theorem claim_3_7_domain_needed {ρ : SCF X} {x y : X} (h : ρ.binary x y = 1) :
    ¬ ∃ F : ℝ → ℝ, StrictMono F ∧ (∀ t, F t ≤ 1) ∧ ∃ t, ρ.binary x y = F t := by
  rintro ⟨F, h1, h2, t, h3⟩
  linarith [h1 (lt_add_one t), h2 (t + 1)]

/-! ### Finiteness -/

/-- **Proposition 3.32 needs a restriction on `X`** (Strzalecki, p. 41, assumes that `X` is finite):
on some infinite set there is a `ρ` with MST⁺ and even strong transitivity that has no moderate
utility representation. Take a strict linear order on the set of all subsets of `ℝ` and let the
better alternative be chosen for sure: `v` would embed this set in `ℝ`. -/
theorem proposition_3_32_infinite_fails :
    ∃ ρ : SCF (Set ℝ), SST ρ ∧ MSTPlus ρ ∧ ¬ HasModerateUtilityRep ρ := by
  classical
  let r : Set ℝ → Set ℝ → Prop := WellOrderingRel
  have htri : ∀ x y, r x y ∨ x = y ∨ r y x := fun x y => trichotomous_of WellOrderingRel x y
  have hirr : ∀ x, ¬ r x x := fun x => irrefl_of WellOrderingRel x
  have htr : ∀ x y z, r x y → r y z → r x z := fun x y z => trans_of WellOrderingRel
  have has : ∀ x y, r x y → ¬ r y x := fun x y h1 h2 => hirr x (htr _ _ _ h1 h2)
  obtain ⟨ρ, h⟩ := exists_scf_of_binary
    (fun x y => if x = y then 1 / 2 else if r x y then 1 else 0)
    (fun x y => by split_ifs <;> norm_num) fun x y => by
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]
        norm_num
      · rcases htri x y with h1 | h1 | h1
        · simp [hxy, Ne.symm hxy, h1, has _ _ h1]
        · exact absurd h1 hxy
        · simp [hxy, Ne.symm hxy, h1, has _ _ h1]
  have h1 : ∀ x y, StochPref ρ x y → x = y ∨ r x y := fun x y hxy => by
    unfold StochPref at hxy
    rw [h] at hxy
    by_contra! h2
    simp only [h2, ↓reduceIte] at hxy
    norm_num at hxy
  have h2 : ∀ x y, r x y → ρ.binary x y = 1 := fun x y hxy => by
    have h3 : x ≠ y := fun he => hirr y (he ▸ hxy)
    rw [h]
    simp only [h3, hxy, ↓reduceIte]
  have hsst : SST ρ := fun x y z hxy hyz => by
    rcases h1 x y hxy with rfl | hxy'
    · rw [ρ.binary_self]
      exact max_le hyz le_rfl
    · rcases h1 y z hyz with rfl | hyz'
      · rw [ρ.binary_self]
        exact max_le le_rfl hxy
      · rw [h2 _ _ (htr _ _ _ hxy' hyz')]
        exact max_le (binary_le_one ρ _ _) (binary_le_one ρ _ _)
  refine ⟨ρ, hsst, claim_3_7_sst_mstPlus hsst, ?_⟩
  rintro ⟨v, d, F, hd, hF⟩
  refine Function.cantor_injective v fun x y hxy => ?_
  have h3 := hF.half_le_iff hd.semimetric (x := x) (y := y)
  have h4 := hF.half_le_iff hd.semimetric (x := y) (y := x)
  rcases h1 x y (h3.2 hxy.ge) with h5 | h5
  · exact h5
  · rcases h1 y x (h4.2 hxy.le) with h6 | h6
    · exact h6.symm
    · exact absurd h6 (has _ _ h5)

/-! ### Weak transitivity and semimetrics -/

/-- **Weak transitivity and the semimetric version of moderate utility** (Strzalecki, p. 41; He and
Natenzon): if `X` is finite, then `ρ` satisfies weak stochastic transitivity iff
`ρ(x, y) = F((v(x) - v(y)) / d(x, y))` for a semimetric `d`, which need not satisfy the triangle
inequality. In the proof `F(t) = 1/2 + t`. -/
theorem claim_3_7_wst_semimetric [Finite X] (ρ : SCF X) :
    WST ρ ↔ ∃ (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ),
      IsDistanceSemimetric d ∧ RatioRep v d F ρ := by
  classical
  constructor
  · intro h
    obtain ⟨v, N, -, hpref, -, -⟩ := exists_stochPref_utility h
    have hs : ∀ x y, 0 < v x - v y ↔ 0 < ρ.binary x y - 1 / 2 := fun x y => by
      rw [sub_pos, sub_pos, ← not_stochPref_iff, hpref, not_le]
    let d : X → X → ℝ := fun x y => if x = y then 0 else if v x = v y then 1 else
      (v x - v y) / (ρ.binary x y - 1 / 2)
    have hd : ∀ x y, x ≠ y → 0 < d x y ∧ (v x - v y) / d x y = ρ.binary x y - 1 / 2 := by
      intro x y hxy
      have h1 := hs x y
      have h2 := hs y x
      have h3 := ρ.binary_add x y
      simp only [d, hxy, ↓reduceIte]
      rcases lt_trichotomy (v x) (v y) with h4 | h4 | h4
      · have h5 := h2.1 (sub_pos.2 h4)
        have h6 : v x - v y < 0 := by linarith
        have h7 : ρ.binary x y - 1 / 2 < 0 := by linarith
        simp only [h4.ne, ↓reduceIte]
        exact ⟨div_pos_of_neg_of_neg h6 h7, div_div_cancel₀ h6.ne⟩
      · simp only [h4, ↓reduceIte, sub_self, lt_irrefl, false_iff, not_lt] at h1 h2 ⊢
        exact ⟨one_pos, by linarith⟩
      · have h5 := h1.1 (sub_pos.2 h4)
        simp only [h4.ne', ↓reduceIte]
        exact ⟨div_pos (sub_pos.2 h4) h5, div_div_cancel₀ (sub_pos.2 h4).ne'⟩
    refine ⟨v, d, fun t => 1 / 2 + t, ⟨fun x y => ?_, fun x y => ⟨fun h1 => ?_, fun h1 => ?_⟩,
      fun x y => ?_⟩, ⟨fun x y hxy => ?_, fun s _ t _ hst => ?_, fun t _ => by ring⟩⟩
    · by_cases hxy : x = y
      · simp [d, hxy]
      · exact (hd x y hxy).1.le
    · by_contra hxy
      exact (hd x y hxy).1.ne' h1
    · simp [d, h1]
    · have h1 : (v x - v y) / (ρ.binary x y - 1 / 2) = (v y - v x) / (ρ.binary y x - 1 / 2) := by
        rw [← neg_div_neg_eq]
        congr 1
        · ring
        · linarith [ρ.binary_add x y]
      simp only [d, h1, eq_comm]
    · rw [(hd x y hxy).2]
      ring
    · change 1 / 2 + s < 1 / 2 + t
      linarith
  · rintro ⟨v, d, F, hd, h⟩ x y z h1 h2
    exact (h.half_le_iff hd).2 (((h.half_le_iff hd).1 h2).trans ((h.half_le_iff hd).1 h1))

/-! ### A concrete model -/

/-- **A concrete moderate utility model**: on the real line with `v(x) = x`, the metric
`d(x, y) = |x - y| + 1` for `x ≠ y`, and `F(t) = (1 + t)/2`. -/
theorem moderateUtilityRep_instance : ∃ ρ : SCF ℝ, ModerateUtilityRep id
    (fun x y => if x = y then 0 else |x - y| + 1) (fun t => (1 + t) / 2) ρ := by
  have hneg : ∀ x y : ℝ, (y - x) / (if y = x then 0 else |y - x| + 1) =
      -((x - y) / (if x = y then 0 else |x - y| + 1)) := fun x y => by
    rw [abs_sub_comm y x]
    simp only [eq_comm (a := y)]
    ring
  have hbd : ∀ x y : ℝ, -1 ≤ (x - y) / (if x = y then 0 else |x - y| + 1) := fun x y => by
    split_ifs with h
    · simp
    · rw [le_div_iff₀ (by positivity)]
      linarith [neg_abs_le (x - y)]
  obtain ⟨ρ, h⟩ := exists_scf_of_binary
    (fun x y : ℝ => (1 + (x - y) / (if x = y then 0 else |x - y| + 1)) / 2)
    (fun x y => by linarith [hbd x y]) (fun x y => by rw [hneg x y]; ring)
  refine ⟨ρ, ⟨⟨fun x y => ?_, fun x y => ⟨fun h1 => ?_, fun h1 => ite_eq_left h1⟩, fun x y => ?_⟩,
    fun x y z => ?_⟩, fun x y _ => h x y, fun s _ t _ hst => ?_, fun t _ => by ring⟩
  · split_ifs <;> positivity
  · by_contra hxy
    simp only [hxy, ↓reduceIte] at h1
    linarith [abs_nonneg (x - y)]
  · rw [abs_sub_comm x y]
    simp only [eq_comm]
  · have h1 := abs_sub_le x y z
    by_cases hxy : x = y
    · subst hxy
      simp
    · by_cases hyz : y = z
      · subst hyz
        simp
      · simp only [hxy, hyz, ↓reduceIte]
        split_ifs
        · positivity
        · linarith
  · change (1 + s) / 2 < (1 + t) / 2
    linarith

end Strzalecki.FechnerTransitivity

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The triangle axiom

Strzalecki, *Stochastic Choice Theory*, Section 3.7 (p. 41): Axiom 3.33 and the text after it.

* Regularity, and hence random utility, implies the triangle axiom. So a `ρ` can satisfy weak
  stochastic transitivity without being a random utility model (p. 39).
* The triangle axiom does not suffice for random utility on binary menus. The counterexample has six
  alternatives `a₀, a₁, a₂, b₀, b₁, b₂`, with `ρ(aᵢ, bᵢ) = 1/2`, `ρ(aᵢ, bⱼ) = 1/20` for `i ≠ j`, and
  `1/2` for all pairs with the same letter.
* The same example refutes the statement on p. 41 that every `ρ` with the triangle axiom has an
  extension to all menus that satisfies Regularity. In the menu `{a₀, a₁, a₂, bᵢ}` Regularity bounds
  the probabilities of `bᵢ` by `1/2` and of `aⱼ`, `j ≠ i`, by `1/20`, so `aᵢ` has at least `2/5`;
  then each of `a₀, a₁, a₂` has at least `2/5` in the menu `{a₀, a₁, a₂}`.
* What is true: for every set `X`, the triangle axiom gives an extension that satisfies Regularity
  on all menus with at most three elements. So for `|X| ≤ 3` it characterizes random utility on
  binary menus.
-/

namespace Strzalecki.FechnerTransitivity

open Strzalecki.RandomUtility
open Strzalecki.StochasticRisk (StochPref WST SST)

universe u

variable {X : Type u}

/-- **Axiom 3.33, Triangle** (Strzalecki, p. 41): `ρ(x, y) + ρ(y, z) ≥ ρ(x, z)` for any three
distinct `x, y, z`. -/
def TriangleAxiom (ρ : SCF X) : Prop := ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
  ρ.binary x z ≤ ρ.binary x y + ρ.binary y z

/-! ### Necessity -/

/-- Under Regularity `ρ(x, A) ≤ ρ(x, y)` for all `y ∈ A`, `y ≠ x`. -/
theorem regularity_le_binary {ρ : SCF X} (h : Regularity ρ) {A : Finset X} {x y : X} (hx : x ∈ A)
    (hy : y ∈ A) (hxy : x ≠ y) : ρ.P A x ≤ ρ.binary x y := by
  classical
  rw [ρ.binary_of_ne hxy]
  refine h {x, y} A ?_ x (by simp)
  simp [Finset.insert_subset_iff, hx, hy]

/-- Regularity implies the triangle axiom. -/
theorem claim_3_7_regularity_triangle {ρ : SCF X} (h : Regularity ρ) : TriangleAxiom ρ := by
  classical
  intro x y z hxy hyz hxz
  have h1 := ρ.sum_eq_one {x, y, z} (Finset.insert_nonempty _ _)
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at h1
  have h2 := regularity_le_binary h (A := {x, y, z}) (x := x) (y := y) (by simp) (by simp) hxy
  have h3 := regularity_le_binary h (A := {x, y, z}) (x := y) (y := z) (by simp) (by simp) hyz
  have h4 := regularity_le_binary h (A := {x, y, z}) (x := z) (y := x) (by simp) (by simp)
    (Ne.symm hxz)
  linarith [ρ.binary_add x z]

/-- **The triangle axiom is necessary for random utility on binary menus** (Strzalecki, p. 41): if
`ρ` agrees on all binary menus with some random utility model, then it satisfies the axiom. -/
theorem claim_3_7_triangle_necessary {ρ τ : SCF X} (hτ : HasRU τ)
    (h : ∀ x y, ρ.binary x y = τ.binary x y) : TriangleAxiom ρ := fun x y z hxy hyz hxz => by
  rw [h, h, h]
  exact claim_3_7_regularity_triangle (proposition_2_2 hτ) x y z hxy hyz hxz

/-- **Weak stochastic transitivity does not imply random utility** (Strzalecki, p. 39): with
`ρ(x, y) = ρ(y, z) = 1` and `ρ(x, z) = 3/5` weak transitivity holds, but no random utility model
agrees with `ρ` even on the binary menus. -/
theorem claim_3_7_wst_not_ru : ∃ ρ : SCF (Fin 3), WST ρ ∧ ¬ HasRU ρ ∧
    ¬ ∃ τ : SCF (Fin 3), HasRU τ ∧ ∀ x y, ρ.binary x y = τ.binary x y := by
  obtain ⟨ρ, h⟩ := exists_scf_threeTable (p := 1) (q := 1) (r := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 : ¬ ∃ τ : SCF (Fin 3), HasRU τ ∧ ∀ x y, ρ.binary x y = τ.binary x y := by
    rintro ⟨τ, hτ, hρ⟩
    have h2 := claim_3_7_triangle_necessary hτ hρ 2 1 0 (by decide) (by decide) (by decide)
    rw [h, h, h] at h2
    norm_num [threeTable] at h2
  refine ⟨ρ, fun x y z => ?_, fun h2 => h1 ⟨ρ, h2, fun _ _ => rfl⟩, h1⟩
  unfold StochPref
  rw [h, h, h]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threeTable]

/-! ### The counterexample -/

/-- The binary choice probabilities of the counterexample; `(i, true)` is `aᵢ` and `(i, false)` is
`bᵢ`. -/
noncomputable def fenceTable : Fin 3 × Bool → Fin 3 × Bool → ℝ
  | (_, true), (_, true) => 1 / 2
  | (_, false), (_, false) => 1 / 2
  | (i, true), (j, false) => if i = j then 1 / 2 else 1 / 20
  | (i, false), (j, true) => if j = i then 1 / 2 else 19 / 20

/-- A stochastic choice function with the binary choice probabilities `fenceTable`. All of them are
positive and the triangle axiom holds. -/
theorem exists_fence : ∃ ρ : SCF (Fin 3 × Bool), (∀ x y, ρ.binary x y = fenceTable x y) ∧
    (∀ x y, 0 < ρ.binary x y) ∧ TriangleAxiom ρ := by
  have hpos : ∀ x y, 0 < fenceTable x y := by
    rintro ⟨i, b⟩ ⟨j, c⟩
    cases b <;> cases c <;> simp only [fenceTable] <;> (try split_ifs) <;> norm_num
  obtain ⟨ρ, h⟩ := exists_scf_of_binary fenceTable (fun x y => (hpos x y).le) (by
    rintro ⟨i, b⟩ ⟨j, c⟩
    cases b <;> cases c <;> simp only [fenceTable] <;> (try split_ifs) <;> norm_num)
  refine ⟨ρ, h, fun x y => h x y ▸ hpos x y, ?_⟩
  rintro ⟨i, b⟩ ⟨j, c⟩ ⟨k, d⟩ - - -
  rw [h, h, h]
  cases b <;> cases c <;> cases d <;> simp only [fenceTable] <;> (try split_ifs) <;> norm_num

/-- No stochastic choice function with the binary choice probabilities `fenceTable` satisfies
Regularity. -/
theorem fence_not_regularity {τ : SCF (Fin 3 × Bool)} (h : ∀ x y, τ.binary x y = fenceTable x y) :
    ¬ Regularity τ := by
  intro hr
  let S : Finset (Fin 3 × Bool) := {(0, true), (1, true), (2, true)}
  have hS : ∀ i : Fin 3, (i, true) ∈ S := by decide
  have h1 : ∀ i : Fin 3, 2 / 5 ≤ τ.P S (i, true) := by
    intro i
    let A : Finset (Fin 3 × Bool) := insert (i, false) S
    have hA : ∀ j : Fin 3, (j, true) ∈ A := fun j => Finset.mem_insert_of_mem (hS j)
    have hb : (i, false) ∈ A := Finset.mem_insert_self _ _
    have hnot : ∀ i : Fin 3, (i, false) ∉ S := by decide
    have hsum := τ.sum_eq_one A ⟨_, hb⟩
    rw [Finset.sum_insert (hnot i), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      at hsum
    have b1 : τ.P A (i, false) ≤ 1 / 2 := by
      have h2 := regularity_le_binary hr hb (hA i) (by simp)
      rw [h] at h2
      simpa [fenceTable] using h2
    have b2 : ∀ j, j ≠ i → τ.P A (j, true) ≤ 1 / 20 := by
      intro j hj
      have h2 := regularity_le_binary hr (hA j) hb (by simp)
      rw [h] at h2
      simpa only [fenceTable, hj, ↓reduceIte] using h2
    have b3 : τ.P A (i, true) ≤ τ.P S (i, true) :=
      hr S A (Finset.subset_insert _ _) _ (hS i)
    refine le_trans ?_ b3
    have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases h3 with rfl | rfl | rfl
    · linarith [b2 1 (by decide), b2 2 (by decide)]
    · linarith [b2 0 (by decide), b2 2 (by decide)]
    · linarith [b2 0 (by decide), b2 1 (by decide)]
  have h2 := τ.sum_eq_one S ⟨_, hS 0⟩
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h2
  linarith [h1 0, h1 1, h1 2]

/-- **The triangle axiom is not sufficient for random utility on binary menus** (Strzalecki, p. 41):
some `ρ` with positive binary choice probabilities satisfies it, but no random utility model agrees
with `ρ` on the binary menus. -/
theorem claim_3_7_triangle_not_sufficient : ∃ ρ : SCF (Fin 3 × Bool), TriangleAxiom ρ ∧
    (∀ x y, 0 < ρ.binary x y) ∧ ¬ ∃ τ : SCF (Fin 3 × Bool), HasRU τ ∧
      ∀ x y, ρ.binary x y = τ.binary x y := by
  obtain ⟨ρ, h, hpos, ht⟩ := exists_fence
  refine ⟨ρ, ht, hpos, ?_⟩
  rintro ⟨τ, hτ, he⟩
  exact fence_not_regularity (fun x y => (he x y).symm.trans (h x y)) (proposition_2_2 hτ)

/-- **The extension statement on p. 41 is false as printed** (Strzalecki, who cites Sprumont): some
`ρ` satisfies the triangle axiom, but no stochastic choice function on all menus that agrees with
`ρ` on the binary menus satisfies Regularity. -/
theorem claim_3_7_regular_extension_printed_false : ∃ ρ : SCF (Fin 3 × Bool), TriangleAxiom ρ ∧
    (∀ x y, 0 < ρ.binary x y) ∧ ¬ ∃ τ : SCF (Fin 3 × Bool), Regularity τ ∧
      ∀ x y, ρ.binary x y = τ.binary x y := by
  obtain ⟨ρ, h, hpos, ht⟩ := exists_fence
  refine ⟨ρ, ht, hpos, ?_⟩
  rintro ⟨τ, hτ, he⟩
  exact fence_not_regularity (fun x y => (he x y).symm.trans (h x y)) hτ

/-! ### What is true: menus with three elements -/

/-- On a menu with three elements let `m(x)` be the smallest `ρ(x, y)`, `y ≠ x`. The triangle axiom
says that the sum of the `m(x)` is at least one. -/
theorem exists_trio_bounds {ρ : SCF X} (h : TriangleAxiom ρ) {A : Finset X} (hA : A.card = 3) :
    ∃ m : X → ℝ, (∀ x ∈ A, 0 ≤ m x) ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → m x ≤ ρ.binary x y) ∧
      1 ≤ ∑ x ∈ A, m x := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hA
  have key : ∀ x, ∃ t : ℝ, x ∈ ({a, b, c} : Finset X) → 0 ≤ t ∧
      (∀ y ∈ ({a, b, c} : Finset X), x ≠ y → t ≤ ρ.binary x y) ∧
        ∃ y ∈ ({a, b, c} : Finset X), x ≠ y ∧ t = ρ.binary x y := by
    intro x
    by_cases hne : (({a, b, c} : Finset X).erase x).Nonempty
    · obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (ρ.binary x) hne
      rw [Finset.mem_erase] at hy
      exact ⟨ρ.binary x y, fun _ => ⟨binary_nonneg ρ x y, fun z hz hxz =>
        hmin z (Finset.mem_erase.2 ⟨Ne.symm hxz, hz⟩), y, hy.2, Ne.symm hy.1, rfl⟩⟩
    · refine ⟨0, fun hx => absurd ?_ hne⟩
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx, hA]
      norm_num
  choose m hm using key
  refine ⟨m, fun x hx => (hm x hx).1, fun x hx => (hm x hx).2.1, ?_⟩
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  obtain ⟨y1, hy1, n1, e1⟩ := (hm a (by simp)).2.2
  obtain ⟨y2, hy2, n2, e2⟩ := (hm b (by simp)).2.2
  obtain ⟨y3, hy3, n3, e3⟩ := (hm c (by simp)).2.2
  have p1 := (hm a (by simp)).1
  have p2 := (hm b (by simp)).1
  have p3 := (hm c (by simp)).1
  have s1 := ρ.binary_add a b
  have s2 := ρ.binary_add a c
  have s3 := ρ.binary_add b c
  have t1 := h a b c hab hbc hac
  have t2 := h a c b hac (Ne.symm hbc) hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2 hy3
  rcases hy1 with rfl | rfl | rfl
  · exact absurd rfl n1
  · rcases hy2 with rfl | rfl | rfl
    · linarith
    · exact absurd rfl n2
    · rcases hy3 with rfl | rfl | rfl
      · linarith
      · linarith
      · exact absurd rfl n3
  · rcases hy3 with rfl | rfl | rfl
    · linarith
    · rcases hy2 with rfl | rfl | rfl
      · linarith
      · exact absurd rfl n2
      · linarith
    · exact absurd rfl n3

/-- **The extension statement of p. 41, corrected**: for every set `X`, if `ρ` satisfies the
triangle axiom, then some stochastic choice function agrees with `ρ` on the binary menus and
satisfies Regularity on all menus with at most three elements. -/
theorem claim_3_7_regular_extension {ρ : SCF X} (h : TriangleAxiom ρ) :
    ∃ τ : SCF X, (∀ x y, ρ.binary x y = τ.binary x y) ∧
      ∀ A B : Finset X, A ⊆ B → B.card ≤ 3 → ∀ x ∈ A, τ.P B x ≤ τ.P A x := by
  classical
  have key : ∀ A : Finset X, ∃ r : X → ℝ, (∀ x ∈ A, 0 ≤ r x) ∧ (A.Nonempty → ∑ x ∈ A, r x = 1) ∧
      (A.card ≠ 3 → r = ρ.P A) ∧
        (A.card = 3 → ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r x ≤ ρ.binary x y) := by
    intro A
    by_cases hA : A.card = 3
    · obtain ⟨m, h0, h1, h2⟩ := exists_trio_bounds h hA
      have h3 : 0 < ∑ x ∈ A, m x := one_pos.trans_le h2
      refine ⟨fun x => m x / ∑ z ∈ A, m z, fun x hx => div_nonneg (h0 x hx) h3.le, fun _ => ?_,
        fun h4 => absurd hA h4, fun _ x hx y hy hxy => ?_⟩
      · rw [← Finset.sum_div, div_self h3.ne']
      · exact (div_le_self (h0 x hx) h2).trans (h1 x hx y hy hxy)
    · exact ⟨ρ.P A, fun x _ => ρ.nonneg A x, ρ.sum_eq_one A, fun _ => rfl, fun h4 => absurd h4 hA⟩
  choose r h0 h1 h2 h3 using key
  let τ : SCF X := SCF.mk' r h0 h1
  have hτ : ∀ A : Finset X, ∀ x ∈ A, τ.P A x = r A x := fun A x hx => SCF.mk'_apply hx
  have hb : ∀ x y, ρ.binary x y = τ.binary x y := fun x y => by
    by_cases hxy : x = y
    · rw [hxy, ρ.binary_self, τ.binary_self]
    · rw [ρ.binary_of_ne hxy, τ.binary_of_ne hxy, hτ _ x (by simp),
        h2 _ (by rw [Finset.card_pair hxy]; norm_num)]
  refine ⟨τ, hb, fun A B hAB hB x hx => ?_⟩
  rcases hAB.eq_or_ssubset with rfl | hss
  · exact le_rfl
  have hlt := Finset.card_lt_card hss
  have hpos : 0 < A.card := Finset.card_pos.2 ⟨x, hx⟩
  by_cases hA : A.card = 1
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 hA
    rw [Finset.mem_singleton.1 hx, τ.singleton]
    exact τ.le_one B y
  · have hA2 : A.card = 2 := by omega
    have hB3 : B.card = 3 := by omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1
      (show (A.erase x).card = 1 by rw [Finset.card_erase_of_mem hx, hA2])
    have hy' : y ∈ A.erase x := by rw [hy]; exact Finset.mem_singleton_self y
    obtain ⟨hyx, hyA⟩ := Finset.mem_erase.1 hy'
    have hAe : A = {x, y} := by rw [← Finset.insert_erase hx, hy]
    have h4 : τ.P A x = ρ.binary x y := by rw [hb, τ.binary_of_ne (Ne.symm hyx), hAe]
    rw [h4, hτ B x (hAB hx)]
    exact h3 B hB3 x (hAB hx) y (hAB hyA) (Ne.symm hyx)

/-- **Marschak's conjecture is right for at most three alternatives** (Strzalecki, p. 41): if
`|X| ≤ 3`, then `ρ` satisfies the triangle axiom iff it agrees with some random utility model on the
binary menus. -/
theorem claim_3_7_triangle_three [Fintype X] (hX : Fintype.card X ≤ 3) (ρ : SCF X) :
    TriangleAxiom ρ ↔ ∃ τ : SCF X, HasRU τ ∧ ∀ x y, ρ.binary x y = τ.binary x y := by
  constructor
  · intro h
    obtain ⟨τ, h1, h2⟩ := claim_3_7_regular_extension h
    exact ⟨τ, (claim_2_2_three hX τ).2 fun A B hAB x hx =>
      h2 A B hAB ((Finset.card_le_univ B).trans hX) x hx, h1⟩
  · rintro ⟨τ, hτ, h⟩
    exact claim_3_7_triangle_necessary hτ h

end Strzalecki.FechnerTransitivity

set_option linter.style.longLine false
#print axioms Strzalecki.FechnerTransitivity.binary_swap
#print axioms Strzalecki.FechnerTransitivity.binary_nonneg
#print axioms Strzalecki.FechnerTransitivity.binary_le_one
#print axioms Strzalecki.FechnerTransitivity.exists_scf_of_binary
#print axioms Strzalecki.FechnerTransitivity.utilityDifferences
#print axioms Strzalecki.FechnerTransitivity.sub_mem_utilityDifferences
#print axioms Strzalecki.FechnerTransitivity.neg_mem_utilityDifferences
#print axioms Strzalecki.FechnerTransitivity.FechnerRep
#print axioms Strzalecki.FechnerTransitivity.FechnerRep.mk
#print axioms Strzalecki.FechnerTransitivity.FechnerRep.binary_eq
#print axioms Strzalecki.FechnerTransitivity.FechnerRep.strictMonoOn
#print axioms Strzalecki.FechnerTransitivity.FechnerRep.symm
#print axioms Strzalecki.FechnerTransitivity.HasFechnerRep
#print axioms Strzalecki.FechnerTransitivity.HasContinuousFechnerRep
#print axioms Strzalecki.FechnerTransitivity.DifferenceRep
#print axioms Strzalecki.FechnerTransitivity.HasContinuousFechnerRep.hasFechnerRep
#print axioms Strzalecki.FechnerTransitivity.FechnerRep.differenceRep
#print axioms Strzalecki.FechnerTransitivity.DifferenceRep.lt_iff
#print axioms Strzalecki.FechnerTransitivity.DifferenceRep.eq_iff
#print axioms Strzalecki.FechnerTransitivity.DifferenceRep.half_le_iff
#print axioms Strzalecki.FechnerTransitivity.DifferenceRep.half_lt_iff
#print axioms Strzalecki.FechnerTransitivity.DifferenceRep.exists_fechnerRep
#print axioms Strzalecki.FechnerTransitivity.differenceRep_iff
#print axioms Strzalecki.FechnerTransitivity.hasFechnerRep_iff
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_binary
#print axioms Strzalecki.FechnerTransitivity.exists_fechnerian
#print axioms Strzalecki.FechnerTransitivity.QuadrupleCondition
#print axioms Strzalecki.FechnerTransitivity.Richness
#print axioms Strzalecki.FechnerTransitivity.Acyclicity
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_quadruple_necessary
#print axioms Strzalecki.FechnerTransitivity.FechnerRep.half_le_iff
#print axioms Strzalecki.FechnerTransitivity.squash
#print axioms Strzalecki.FechnerTransitivity.squash_strictMono
#print axioms Strzalecki.FechnerTransitivity.squash_neg
#print axioms Strzalecki.FechnerTransitivity.squash_pos
#print axioms Strzalecki.FechnerTransitivity.squash_lt_one
#print axioms Strzalecki.FechnerTransitivity.fechnerRep_instance
#print axioms Strzalecki.FechnerTransitivity.FechnerRep.affine
#print axioms Strzalecki.FechnerTransitivity.QuadrupleCondition.half_le_iff
#print axioms Strzalecki.FechnerTransitivity.QuadrupleCondition.half_le_iff_right
#print axioms Strzalecki.FechnerTransitivity.QuadrupleCondition.half_le_trans
#print axioms Strzalecki.FechnerTransitivity.QuadrupleCondition.eq_iff
#print axioms Strzalecki.FechnerTransitivity.half_le_total
#print axioms Strzalecki.FechnerTransitivity.Richness.right
#print axioms Strzalecki.FechnerTransitivity.Steps
#print axioms Strzalecki.FechnerTransitivity.steps_zero
#print axioms Strzalecki.FechnerTransitivity.steps_succ
#print axioms Strzalecki.FechnerTransitivity.Steps.half_le
#print axioms Strzalecki.FechnerTransitivity.Steps.of_succ
#print axioms Strzalecki.FechnerTransitivity.Steps.of_le
#print axioms Strzalecki.FechnerTransitivity.Steps.lower
#print axioms Strzalecki.FechnerTransitivity.Steps.raise
#print axioms Strzalecki.FechnerTransitivity.Steps.trans
#print axioms Strzalecki.FechnerTransitivity.Steps.split
#print axioms Strzalecki.FechnerTransitivity.Steps.congr
#print axioms Strzalecki.FechnerTransitivity.not_steps_of_near
#print axioms Strzalecki.FechnerTransitivity.exists_not_steps
#print axioms Strzalecki.FechnerTransitivity.steps_of_low
#print axioms Strzalecki.FechnerTransitivity.steps_le_mul
#print axioms Strzalecki.FechnerTransitivity.exists_level
#print axioms Strzalecki.FechnerTransitivity.stepCount
#print axioms Strzalecki.FechnerTransitivity.steps_iff_le_stepCount
#print axioms Strzalecki.FechnerTransitivity.stepCount_congr
#print axioms Strzalecki.FechnerTransitivity.stepCount_add
#print axioms Strzalecki.FechnerTransitivity.exists_stepCount_le
#print axioms Strzalecki.FechnerTransitivity.tendsto_stepCount
#print axioms Strzalecki.FechnerTransitivity.exists_distance
#print axioms Strzalecki.FechnerTransitivity.claim_A_3_3_debreu
#print axioms Strzalecki.FechnerTransitivity.DifferenceRep.steps_iff
#print axioms Strzalecki.FechnerTransitivity.claim_A_3_3_debreu_unique
#print axioms Strzalecki.FechnerTransitivity.claim_A_3_3_monotone_continuous
#print axioms Strzalecki.FechnerTransitivity.claim_A_3_3_interval
#print axioms Strzalecki.FechnerTransitivity.FechnerRep.continuousOn
#print axioms Strzalecki.FechnerTransitivity.theorem_3_21
#print axioms Strzalecki.FechnerTransitivity.theorem_3_21_unique
#print axioms Strzalecki.FechnerTransitivity.Acyclicity.of_fintype
#print axioms Strzalecki.FechnerTransitivity.exists_perm_of_card_eq
#print axioms Strzalecki.FechnerTransitivity.Acyclicity.balanced
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_acyclicity_quadruple
#print axioms Strzalecki.FechnerTransitivity.acyclicity_of_group
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_acyclicity_necessary
#print axioms Strzalecki.FechnerTransitivity.claim_A_3_4_scott
#print axioms Strzalecki.FechnerTransitivity.theorem_3_23_acyclicity
#print axioms Strzalecki.FechnerTransitivity.theorem_3_23
#print axioms Strzalecki.FechnerTransitivity.theorem_3_23_printed_false
#print axioms Strzalecki.FechnerTransitivity.PositiveDensity
#print axioms Strzalecki.FechnerTransitivity.PositiveDensity.absolutelyContinuous
#print axioms Strzalecki.FechnerTransitivity.PositiveDensity.volume_absolutelyContinuous
#print axioms Strzalecki.FechnerTransitivity.positiveDensity_iff
#print axioms Strzalecki.FechnerTransitivity.positiveDensity_gaussian
#print axioms Strzalecki.FechnerTransitivity.hasPositiveDensity_iff_law
#print axioms Strzalecki.FechnerTransitivity.differenceCDF_eq_gap
#print axioms Strzalecki.FechnerTransitivity.continuous_differenceCDF
#print axioms Strzalecki.FechnerTransitivity.claim_A_3_2_strictMono
#print axioms Strzalecki.FechnerTransitivity.differenceLaw
#print axioms Strzalecki.FechnerTransitivity.isProbabilityMeasure_differenceLaw
#print axioms Strzalecki.FechnerTransitivity.differenceLaw_real_Iic
#print axioms Strzalecki.FechnerTransitivity.differenceLaw_eq_iff
#print axioms Strzalecki.FechnerTransitivity.tendsto_differenceCDF
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_iid_fechnerian
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_iid_instance
#print axioms Strzalecki.FechnerTransitivity.FechnerRep.richness
#print axioms Strzalecki.FechnerTransitivity.proposition_3_10
#print axioms Strzalecki.FechnerTransitivity.proposition_3_10_scale
#print axioms Strzalecki.FechnerTransitivity.map_affine_absolutelyContinuous
#print axioms Strzalecki.FechnerTransitivity.claim_3_2_affine
#print axioms Strzalecki.FechnerTransitivity.proposition_3_10_instance
#print axioms Strzalecki.FechnerTransitivity.claim_A_3_2_same_shocks
#print axioms Strzalecki.FechnerTransitivity.claim_A_3_2_same_utility
#print axioms Strzalecki.FechnerTransitivity.claim_A_3_2_finite_not_unique
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_s_shape
#print axioms Strzalecki.FechnerTransitivity.jndF
#print axioms Strzalecki.FechnerTransitivity.jndF_neg
#print axioms Strzalecki.FechnerTransitivity.jndF_of_abs_le
#print axioms Strzalecki.FechnerTransitivity.jndF_of_lt
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_jnd_exists
#print axioms Strzalecki.FechnerTransitivity.example_3_17
#print axioms Strzalecki.FechnerTransitivity.example_3_17_instance
#print axioms Strzalecki.FechnerTransitivity.example_3_17_degenerate
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_semiorder
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_interval_order
#print axioms Strzalecki.FechnerTransitivity.constantErrorF
#print axioms Strzalecki.FechnerTransitivity.constantErrorF_neg
#print axioms Strzalecki.FechnerTransitivity.constantErrorF_of_pos
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_constant_error_exists
#print axioms Strzalecki.FechnerTransitivity.example_3_18
#print axioms Strzalecki.FechnerTransitivity.example_3_18_instance
#print axioms Strzalecki.FechnerTransitivity.example_3_18_two_levels
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_richness_infinite
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_richness_infinite_printed_false
#print axioms Strzalecki.FechnerTransitivity.cyclicOrder
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_ru_not_fechnerian
#print axioms Strzalecki.FechnerTransitivity.difference_concentration
#print axioms Strzalecki.FechnerTransitivity.differenceCDF_concentration
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_finite_printed_false
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_two_options
#print axioms Strzalecki.FechnerTransitivity.claim_3_6_positive_density_needed
#print axioms Strzalecki.FechnerTransitivity.charFun_differenceLaw
#print axioms Strzalecki.FechnerTransitivity.differenceCDF_eq_iff
#print axioms Strzalecki.FechnerTransitivity.uniformLaw
#print axioms Strzalecki.FechnerTransitivity.isProbabilityMeasure_uniformLaw
#print axioms Strzalecki.FechnerTransitivity.uniformLaw_real_Iic
#print axioms Strzalecki.FechnerTransitivity.claim_A_3_2_sinc
#print axioms Strzalecki.FechnerTransitivity.sinc_neg
#print axioms Strzalecki.FechnerTransitivity.uniform_scaled_not_difference
#print axioms Strzalecki.FechnerTransitivity.footnote_7
#print axioms Strzalecki.FechnerTransitivity.differenceRep_of_iid
#print axioms Strzalecki.FechnerTransitivity.example_A_2
#print axioms Strzalecki.FechnerTransitivity.claim_3_2_normal
#print axioms Strzalecki.FechnerTransitivity.exists_charFun_bounded_support
#print axioms Strzalecki.FechnerTransitivity.exists_cosine_tilt
#print axioms Strzalecki.FechnerTransitivity.positiveDensity_conv
#print axioms Strzalecki.FechnerTransitivity.claim_3_2_not_identified
#print axioms Strzalecki.FechnerTransitivity.MST
#print axioms Strzalecki.FechnerTransitivity.SSTPlus
#print axioms Strzalecki.FechnerTransitivity.MSTPlus
#print axioms Strzalecki.FechnerTransitivity.stochPref_refl
#print axioms Strzalecki.FechnerTransitivity.stochPref_total
#print axioms Strzalecki.FechnerTransitivity.not_stochPref_iff
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_wst_iff_transitive
#print axioms Strzalecki.FechnerTransitivity.SSTPlus.sst
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_sst_mstPlus
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_mstPlus_mst
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_mst_wst
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_sst_mst
#print axioms Strzalecki.FechnerTransitivity.threeTable
#print axioms Strzalecki.FechnerTransitivity.exists_scf_threeTable
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_sst_not_sstPlus
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_mstPlus_not_sst
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_mst_not_mstPlus
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_wst_not_mst
#print axioms Strzalecki.FechnerTransitivity.condorcetLaw
#print axioms Strzalecki.FechnerTransitivity.condorcetOrder_spec
#print axioms Strzalecki.FechnerTransitivity.exists_condorcet
#print axioms Strzalecki.FechnerTransitivity.example_3_24
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_ru_not_wst
#print axioms Strzalecki.FechnerTransitivity.diceSides
#print axioms Strzalecki.FechnerTransitivity.diceLaw
#print axioms Strzalecki.FechnerTransitivity.diceUtility
#print axioms Strzalecki.FechnerTransitivity.exists_dice
#print axioms Strzalecki.FechnerTransitivity.example_3_25
#print axioms Strzalecki.FechnerTransitivity.example_3_25_printed_false
#print axioms Strzalecki.FechnerTransitivity.SimpleScalabilityRep
#print axioms Strzalecki.FechnerTransitivity.SimpleScalabilityRep.mk
#print axioms Strzalecki.FechnerTransitivity.SimpleScalabilityRep.binary_eq
#print axioms Strzalecki.FechnerTransitivity.SimpleScalabilityRep.strictMono_left
#print axioms Strzalecki.FechnerTransitivity.SimpleScalabilityRep.strictAnti_right
#print axioms Strzalecki.FechnerTransitivity.SimpleScalabilityRep.symm
#print axioms Strzalecki.FechnerTransitivity.HasSimpleScalability
#print axioms Strzalecki.FechnerTransitivity.Substitutability
#print axioms Strzalecki.FechnerTransitivity.TverskyIIA
#print axioms Strzalecki.FechnerTransitivity.SSTPlus.substitutability
#print axioms Strzalecki.FechnerTransitivity.Substitutability.tverskyIIA
#print axioms Strzalecki.FechnerTransitivity.TverskyIIA.simpleScalability
#print axioms Strzalecki.FechnerTransitivity.SimpleScalabilityRep.half_le_iff
#print axioms Strzalecki.FechnerTransitivity.SimpleScalabilityRep.sstPlus
#print axioms Strzalecki.FechnerTransitivity.proposition_3_30
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_fechner_scalable
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_fechner_wst
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_fechner_sst
#print axioms Strzalecki.FechnerTransitivity.scalableTable
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_wider_class
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_gnp_singleton
#print axioms Strzalecki.FechnerTransitivity.IsDistanceSemimetric
#print axioms Strzalecki.FechnerTransitivity.IsDistanceSemimetric.mk
#print axioms Strzalecki.FechnerTransitivity.IsDistanceSemimetric.nonneg
#print axioms Strzalecki.FechnerTransitivity.IsDistanceSemimetric.eq_zero_iff
#print axioms Strzalecki.FechnerTransitivity.IsDistanceSemimetric.symm
#print axioms Strzalecki.FechnerTransitivity.IsDistanceMetric
#print axioms Strzalecki.FechnerTransitivity.IsDistanceMetric.mk
#print axioms Strzalecki.FechnerTransitivity.IsDistanceMetric.semimetric
#print axioms Strzalecki.FechnerTransitivity.IsDistanceMetric.triangle
#print axioms Strzalecki.FechnerTransitivity.isDistanceMetric_dist
#print axioms Strzalecki.FechnerTransitivity.IsDistanceSemimetric.pos
#print axioms Strzalecki.FechnerTransitivity.utilityRatios
#print axioms Strzalecki.FechnerTransitivity.RatioRep
#print axioms Strzalecki.FechnerTransitivity.RatioRep.mk
#print axioms Strzalecki.FechnerTransitivity.RatioRep.binary_eq
#print axioms Strzalecki.FechnerTransitivity.RatioRep.strictMonoOn
#print axioms Strzalecki.FechnerTransitivity.RatioRep.symm
#print axioms Strzalecki.FechnerTransitivity.ModerateUtilityRep
#print axioms Strzalecki.FechnerTransitivity.ModerateUtilityRep.mk
#print axioms Strzalecki.FechnerTransitivity.ModerateUtilityRep.metric
#print axioms Strzalecki.FechnerTransitivity.ModerateUtilityRep.ratio
#print axioms Strzalecki.FechnerTransitivity.HasModerateUtilityRep
#print axioms Strzalecki.FechnerTransitivity.RatioRep.half_le_iff
#print axioms Strzalecki.FechnerTransitivity.moderate_mediant
#print axioms Strzalecki.FechnerTransitivity.proposition_3_32_necessary
#print axioms Strzalecki.FechnerTransitivity.exists_stochPref_utility
#print axioms Strzalecki.FechnerTransitivity.exists_exp_scale
#print axioms Strzalecki.FechnerTransitivity.exists_ratio_transform
#print axioms Strzalecki.FechnerTransitivity.moderateScale
#print axioms Strzalecki.FechnerTransitivity.moderateScale_strictMono
#print axioms Strzalecki.FechnerTransitivity.moderateDist
#print axioms Strzalecki.FechnerTransitivity.moderateDist_symm
#print axioms Strzalecki.FechnerTransitivity.moderateDist_bounds
#print axioms Strzalecki.FechnerTransitivity.moderateDist_between
#print axioms Strzalecki.FechnerTransitivity.isDistanceMetric_moderateDist
#print axioms Strzalecki.FechnerTransitivity.exists_moderate_scale
#print axioms Strzalecki.FechnerTransitivity.ratio_antisymm
#print axioms Strzalecki.FechnerTransitivity.proposition_3_32_sufficient
#print axioms Strzalecki.FechnerTransitivity.proposition_3_32
#print axioms Strzalecki.FechnerTransitivity.exists_strictMono_extension
#print axioms Strzalecki.FechnerTransitivity.proposition_3_32_positive
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_domain_needed
#print axioms Strzalecki.FechnerTransitivity.proposition_3_32_infinite_fails
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_wst_semimetric
#print axioms Strzalecki.FechnerTransitivity.moderateUtilityRep_instance
#print axioms Strzalecki.FechnerTransitivity.TriangleAxiom
#print axioms Strzalecki.FechnerTransitivity.regularity_le_binary
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_regularity_triangle
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_triangle_necessary
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_wst_not_ru
#print axioms Strzalecki.FechnerTransitivity.fenceTable
#print axioms Strzalecki.FechnerTransitivity.exists_fence
#print axioms Strzalecki.FechnerTransitivity.fence_not_regularity
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_triangle_not_sufficient
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_regular_extension_printed_false
#print axioms Strzalecki.FechnerTransitivity.exists_trio_bounds
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_regular_extension
#print axioms Strzalecki.FechnerTransitivity.claim_3_7_triangle_three
