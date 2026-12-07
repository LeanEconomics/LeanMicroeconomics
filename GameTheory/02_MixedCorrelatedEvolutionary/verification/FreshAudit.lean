import ORStrategicGames.StrictlyCompetitive
import ORStrategicGames.Existence
import ORStrategicGames.BayesianExamples
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import ORStrategicGames.BayesianGame
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.ContDiff.Defs
import MWGSimultaneousMoveGames.Bimatrix
import LeanEconomics.FixedPoint.FanGlicksberg
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The mixed extension and mixed strategy Nash equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, opener and §3.1.1 (pp. 31-34),
Definition 44.1 (§3.2.5, p. 44) and the remark on von Neumann (1928) in the Notes (p. 51).

From this chapter on a strategic game `⟨N, (Aᵢ), (uᵢ)⟩` has von Neumann-Morgenstern payoff
functions `uᵢ : A → ℝ`. For finite games we use MWG Chapter 7's `NormalForm ι A` with
`[Fintype ι]` and `[∀ i, Fintype (A i)]`, and MWG's representation of mixed strategies as
probability vectors (`IsMixedStrategy`), so that the results of MWG Chapter 8 bridge directly.

* **Mixed strategies.** `MixedStrategy T` is `Δ(T)`, the probability vectors on the finite set
  `T`; `MixedProfile A` is the set `×ᵢ Δ(Aᵢ)` of mixed strategy profiles (an O&R `Profile`);
  `degenerate a` is `e(a)`; `mixedSupport σ = {x | σ(x) > 0}` is the support;
  `mixedVals α` is the underlying MWG profile of vectors.
* **Expected payoff and the mixed extension** (Definition 32.1). `expectedPayoff N α i` is
  `Uᵢ(α) = Σ_{a ∈ A} (Π_j αⱼ(aⱼ)) uᵢ(a)`, the expected value of `uᵢ` under the product lottery
  `productLottery α` (a `PMF` on `A`). `mixedExtGame N` is the mixed extension
  `⟨N, (Δ(Aᵢ)), (Uᵢ)⟩` as an O&R `StrategicGame` (Definition 11.1), equal to
  `StrategicGame.ofPayoff N.mixedExtensionGame` (MWG Section 7.E).
* **Mixed strategy Nash equilibrium** (Definition 32.3). `IsMixedNE N α` is *literally* the Nash
  equilibrium (Definition 14.1) of `mixedExtGame N`. Bridges: `isMixedNE_iff_update` (the payoff
  form), `isMixedNE_iff_isMixedNash` (MWG Definition 8.D.2), `isMixedNE_iff_mixedExtensionGame`
  (MWG's Nash equilibrium of `Γ_N`), and `isMixedNE_prof2_iff_mixedExt` (project 01's
  two-player mixed extension `mixedExt`).
* **Proposition 33.1** via MWG Proposition 8.D.2 (`proposition_33_1`) and, as in the book, via
  Proposition 20.3 (`proposition_33_1_via_20_3`); the hypothesis that every `Aᵢ` is nonempty is
  necessary (`proposition_33_1_iff`) and is part of Definition 11.1 (`proposition_33_1_printed`).
* **Lemma 33.2** in O&R's form (`lemma_33_2`: every action in the support of `α*ᵢ` is a best
  response to `α*₋ᵢ` in the mixed extension), in the pure-deviation form (`lemma_33_2_pure`) and
  in MWG's indifference form (`lemma_33_2_indifference`); Definition 44.1 (`IsMixedNEBeliefs`)
  and its equivalence with Definition 32.3 (`claim_3_2_i`).
* **Claims** 3.1 (a)-(e), (h), (i), 3.2 (a), (i) and Notes (a). Glicksberg's theorem
  (claim 3.1 (g)): the finite case (`claim_3_1_g_finite`) here, the general case in
  `Glicksberg.lean`.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Mixed strategies and supports (§3.1.1, p. 32) -/

/-- **Claim** (O&R, §3.1.1, p. 32). `Δ(T)`: the mixed strategies on a finite set `T`, i.e. the
probability distributions on `T`, as probability vectors (MWG Definition 7.E.1). -/
abbrev MixedStrategy (T : Type*) [Fintype T] : Type _ := {σ : T → ℝ // IsMixedStrategy σ}

/-- The mixed strategy profiles `×ᵢ Δ(Aᵢ)` (O&R, §3.1.1, p. 32), as O&R profiles. -/
abbrev MixedProfile (A : ι → Type*) [∀ i, Fintype (A i)] : Type _ :=
  Profile fun i => MixedStrategy (A i)

/-- The degenerate mixed strategy `e(a)` attaching probability one to `a` (O&R, p. 32). -/
def degenerate {T : Type*} [Fintype T] [DecidableEq T] (a : T) : MixedStrategy T :=
  ⟨pureMixed a, isMixedStrategy_pureMixed a⟩

@[simp] theorem degenerate_val {T : Type*} [Fintype T] [DecidableEq T] (a : T) :
    (degenerate a).1 = pureMixed a := rfl

/-- The degenerate mixed strategy `e(a)` assigns probability one to `a`. -/
theorem degenerate_apply_self {T : Type*} [Fintype T] [DecidableEq T] (a : T) :
    (degenerate a).1 a = 1 := by
  simp [pureMixed]

/-- Pure strategies can be identified with a subset of `Δ(Aᵢ)` (O&R, p. 32): `a ↦ e(a)` is
injective. -/
theorem degenerate_injective {T : Type*} [Fintype T] [DecidableEq T] :
    Injective (degenerate : T → MixedStrategy T) := by
  intro a b h
  have h1 := congrArg (fun σ : MixedStrategy T => σ.1 a) h
  by_contra hab
  simp [pureMixed, hab] at h1

/-- **Claim** (O&R, §3.1.1, p. 32). The *support* of `δ ∈ Δ(X)`: the set of `x ∈ X` with
`δ(x) > 0`. -/
def mixedSupport {T : Type*} (σ : T → ℝ) : Set T := {x | 0 < σ x}

@[simp] theorem mem_mixedSupport {T : Type*} (σ : T → ℝ) (x : T) :
    x ∈ mixedSupport σ ↔ 0 < σ x := Iff.rfl

/-- For a mixed strategy, the support is Mathlib's `Function.support` (`σ x ≠ 0`). -/
theorem mixedSupport_eq_support {T : Type*} [Fintype T] {σ : T → ℝ} (hσ : IsMixedStrategy σ) :
    mixedSupport σ = Function.support σ := by
  ext x
  simp only [mem_mixedSupport, Function.mem_support]
  exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (hσ.1 x) (Ne.symm h)⟩

/-- The support of a mixed strategy is nonempty. -/
theorem mixedSupport_nonempty {T : Type*} [Fintype T] {σ : T → ℝ} (hσ : IsMixedStrategy σ) :
    (mixedSupport σ).Nonempty := by
  by_contra h
  simp only [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, mem_mixedSupport,
    not_lt] at h
  have := Finset.sum_nonpos fun x (_ : x ∈ Finset.univ) => h x
  linarith [hσ.2]

/-- The support of `e(a)` is `{a}`. -/
theorem mixedSupport_degenerate {T : Type*} [Fintype T] [DecidableEq T] (a : T) :
    mixedSupport (degenerate a).1 = {a} := by
  ext x
  by_cases hx : x = a <;> simp [pureMixed, hx]

/-- There is no mixed strategy on an empty set. -/
theorem isEmpty_mixedStrategy {T : Type*} [Fintype T] [IsEmpty T] : IsEmpty (MixedStrategy T) :=
  ⟨fun σ => by simpa using σ.2.2⟩

/-- A mixed strategy exists iff the set of pure strategies is nonempty. -/
theorem nonempty_mixedStrategy_iff {T : Type*} [Fintype T] :
    Nonempty (MixedStrategy T) ↔ Nonempty T := by
  classical
  refine ⟨fun ⟨σ⟩ => ?_, fun ⟨a⟩ => ⟨degenerate a⟩⟩
  obtain ⟨x, -⟩ := mixedSupport_nonempty σ.2
  exact ⟨x⟩

/-- The underlying MWG profile of probability vectors `(αⱼ)_{j ∈ N}`. -/
def mixedVals [∀ i, Fintype (A i)] (α : MixedProfile A) : (i : ι) → A i → ℝ := fun i => (α i).1

/-- The underlying vectors of a mixed profile form an MWG mixed profile. -/
theorem isMixedProfile_mixedVals [∀ i, Fintype (A i)] (α : MixedProfile A) :
    IsMixedProfile (mixedVals α) := fun i => (α i).2

/-- Replacing one player's mixed strategy commutes with taking the underlying vectors. -/
theorem mixedVals_update [DecidableEq ι] [∀ i, Fintype (A i)] (α : MixedProfile A) (i : ι)
    (β : MixedStrategy (A i)) : mixedVals (update α i β) = update (mixedVals α) i β.1 := by
  funext j
  exact apply_update (fun j (x : MixedStrategy (A j)) => x.1) α i β j

/-- The degenerate profile `(e(aᵢ))` has the vectors of MWG's `pureProfile a`. -/
@[simp] theorem mixedVals_degenerate [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a : Profile A) : mixedVals (fun i => degenerate (a i)) = pureProfile a := rfl

/-- Every MWG mixed profile is the vector profile of an O&R mixed profile. -/
theorem mixedVals_mk [∀ i, Fintype (A i)] {σ : (i : ι) → A i → ℝ} (hσ : IsMixedProfile σ) :
    mixedVals (fun i => (⟨σ i, hσ i⟩ : MixedStrategy (A i))) = σ := rfl

/-! ### Expected payoff and the mixed extension (Definition 32.1) -/

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-- Player `i`'s expected payoff `Uᵢ(α) = Σ_{a ∈ A} (Π_{j ∈ N} αⱼ(aⱼ)) uᵢ(a)` from the mixed
profile `α` (O&R, Definition 32.1, p. 32): MWG's `mixedPayoff`. -/
noncomputable def expectedPayoff (N : NormalForm ι A) (α : MixedProfile A) (i : ι) : ℝ :=
  N.mixedPayoff (mixedVals α) i

/-- `Uᵢ(α₋ⱼ, βⱼ)` in terms of MWG's vectors. -/
theorem expectedPayoff_update (N : NormalForm ι A) (α : MixedProfile A) (j : ι)
    (β : MixedStrategy (A j)) (i : ι) :
    expectedPayoff N (update α j β) i = N.mixedPayoff (update (mixedVals α) j β.1) i := by
  rw [expectedPayoff, mixedVals_update]

/-- **Claim** (O&R, §3.1.1, p. 32). Independent randomizations `(αⱼ)` induce a probability
distribution on the finite set `A`, the probability of `a` being `Π_j αⱼ(aⱼ)`. -/
noncomputable def productLottery (α : MixedProfile A) : PMF (Profile A) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (∏ j, (α j).1 (a j))) (by
    have h := NormalForm.sum_prod_mixed fun j => (α j).2
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => h.1 a, h.2, ENNReal.ofReal_one])

/-- The probability of `a` under the product lottery is `Π_j αⱼ(aⱼ)`. -/
theorem productLottery_apply_toReal (α : MixedProfile A) (a : Profile A) :
    (productLottery α a).toReal = ∏ j, (α j).1 (a j) := by
  rw [productLottery, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal ((NormalForm.sum_prod_mixed fun j => (α j).2).1 a)]

/-- **Claim** (O&R, §3.1.1, p. 32). The product `a ↦ Π_j αⱼ(aⱼ)` is a probability distribution
on `A`, and player `i` evaluates `α` by `Σ_{a ∈ A} (Π_j αⱼ(aⱼ)) uᵢ(a)`, the expected value of
`uᵢ` under the product lottery. -/
theorem claim_3_1_b (N : NormalForm ι A) (α : MixedProfile A) (i : ι) :
    (∀ a : Profile A, 0 ≤ ∏ j, (α j).1 (a j)) ∧ ∑ a : Profile A, ∏ j, (α j).1 (a j) = 1 ∧
      expectedPayoff N α i = ∑ a : Profile A, (∏ j, (α j).1 (a j)) * N.payoff i a ∧
      expectedPayoff N α i = expectedUtility (productLottery α) (N.payoff i) := by
  have h := NormalForm.sum_prod_mixed fun j => (α j).2
  refine ⟨h.1, h.2, rfl, ?_⟩
  simp only [expectedUtility, productLottery_apply_toReal]
  rfl

/-- **Definition 32.1** (O&R, p. 32). The *mixed extension* of `⟨N, (Aᵢ), (uᵢ)⟩`: the strategic
game `⟨N, (Δ(Aᵢ)), (Uᵢ)⟩` in which `Uᵢ` assigns to each `α ∈ ×ⱼ Δ(Aⱼ)` the expected value
under `uᵢ` of the lottery over `A` induced by `α`. It is an O&R strategic game (Definition 11.1)
whose preferences are represented by the `Uᵢ`. -/
noncomputable def mixedExtGame (N : NormalForm ι A) :
    StrategicGame ι fun i => MixedStrategy (A i) :=
  StrategicGame.ofPayoff ⟨fun i α => expectedPayoff N α i⟩

/-- **Definition 32.1** (O&R, p. 32). The mixed extension is the strategic game with action sets
`Δ(Aᵢ)` whose preferences are represented by `Uᵢ(α) = Σ_a (Π_j αⱼ(aⱼ)) uᵢ(a)`, the expected value
of `uᵢ` under the lottery induced by `α`; it is MWG's mixed extension `Γ_N` read as an O&R
game. -/
theorem definition_32_1 (N : NormalForm ι A) :
    (mixedExtGame N).IsPayoffRep (fun i α => expectedPayoff N α i) ∧
      (∀ i α, expectedPayoff N α i = ∑ a : Profile A, (∏ j, (α j).1 (a j)) * N.payoff i a) ∧
      (∀ i α, expectedPayoff N α i = expectedUtility (productLottery α) (N.payoff i)) ∧
      mixedExtGame N = StrategicGame.ofPayoff N.mixedExtensionGame :=
  ⟨StrategicGame.ofPayoff_isPayoffRep _, fun i α => (claim_3_1_b N α i).2.2.1,
    fun i α => (claim_3_1_b N α i).2.2.2, rfl⟩

/-- `α ≿ᵢ β` in the mixed extension iff `Uᵢ(α) ≥ Uᵢ(β)`. -/
theorem mixedExtGame_pref (N : NormalForm ι A) (i : ι) (α β : MixedProfile A) :
    (mixedExtGame N).pref i α β ↔ expectedPayoff N β i ≤ expectedPayoff N α i := Iff.rfl

/-- On degenerate profiles the expected payoff is the pure payoff: `Uᵢ((e(aⱼ))ⱼ) = uᵢ(a)`. -/
theorem expectedPayoff_degenerate [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (a : Profile A)
    (i : ι) : expectedPayoff N (fun j => degenerate (a j)) i = N.payoff i a :=
  N.mixedPayoff_pure a i

/-- `Uᵢ((e(aⱼ))₋ₖ, e(bₖ)) = uᵢ(a₋ₖ, bₖ)`. -/
theorem expectedPayoff_degenerate_update [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (a : Profile A) (k : ι) (b : A k) (i : ι) :
    expectedPayoff N (update (fun j => degenerate (a j)) k (degenerate b)) i =
      N.payoff i (update a k b) := by
  rw [expectedPayoff_update]
  exact mixedPayoff_pureProfile_update N a k b i

/-! ### The model of the chapter (p. 31) -/

/-- Player `i`'s von Neumann-Morgenstern preference over lotteries on `A`: `p ≿ᵢ q` iff the
expected value of `uᵢ` under `p` is at least that under `q` (O&R, §3.1.1, p. 31). -/
noncomputable def vnmPref (N : NormalForm ι A) (i : ι) : PMF (Profile A) → PMF (Profile A) → Prop :=
  Kreps.ChoicePreferenceUtility.UtilityPref fun p => expectedUtility p (N.payoff i)

/-- The expected utility of a degenerate lottery is the utility of its outcome. -/
theorem expectedUtility_pure {C : Type*} [Fintype C] (c : C) (u : C → ℝ) :
    expectedUtility (PMF.pure c) u = u c := by
  classical
  simp only [expectedUtility, PMF.pure_apply]
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **Claim** (O&R, §3.1.1, p. 31). The basic model `⟨N, (Aᵢ), (uᵢ)⟩`: each player's
preference over lotteries on `A` is a preference relation represented by the expected value of
`uᵢ : A → ℝ`; on degenerate lotteries it is the preference of the strategic game with payoffs
`uᵢ` (Definition 11.1), and the lottery induced by a mixed profile `α` is evaluated by
`Uᵢ(α)`. -/
theorem claim_3_1_a (N : NormalForm ι A) (i : ι) :
    IsPreference (vnmPref N i) ∧
      Kreps.ChoicePreferenceUtility.Represents (fun p => expectedUtility p (N.payoff i))
        (vnmPref N i) ∧
      (∀ a b, vnmPref N i (PMF.pure a) (PMF.pure b) ↔ (StrategicGame.ofPayoff N).pref i a b) ∧
      ∀ α β : MixedProfile A, vnmPref N i (productLottery α) (productLottery β) ↔
        (mixedExtGame N).pref i α β := by
  refine ⟨(claim_1_4_b _).1, (claim_1_4_b _).2.1, fun a b => ?_, fun α β => ?_⟩
  · simp only [vnmPref, Kreps.ChoicePreferenceUtility.UtilityPref, expectedUtility_pure]
    rfl
  · simp only [vnmPref, Kreps.ChoicePreferenceUtility.UtilityPref, mixedExtGame_pref,
      (claim_3_1_b N _ i).2.2.2]

/-! ### Multilinearity and (32.2) (p. 32) -/

/-- **Claim** (O&R, §3.1.1, p. 32). `Uᵢ` is multilinear: for mixed strategies `βᵢ, γᵢ` and
`λ ∈ [0, 1]`, `λβᵢ + (1 - λ)γᵢ` is a mixed strategy and
`U(α₋ᵢ, λβᵢ + (1 - λ)γᵢ) = λU(α₋ᵢ, βᵢ) + (1 - λ)U(α₋ᵢ, γᵢ)` (for every player's payoff). -/
theorem claim_3_1_c (N : NormalForm ι A) (α : MixedProfile A) (i : ι)
    (β γ : MixedStrategy (A i)) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (k : ι) :
    IsMixedStrategy (lam • β.1 + (1 - lam) • γ.1) ∧
      N.mixedPayoff (update (mixedVals α) i (lam • β.1 + (1 - lam) • γ.1)) k =
        lam * expectedPayoff N (update α i β) k + (1 - lam) * expectedPayoff N (update α i γ) k
      := by
  refine ⟨convex_mixedExtension (A i) β.2 γ.2 hlam.1 (by linarith [hlam.2]) (by ring), ?_⟩
  simp only [expectedPayoff_update, mixedPayoff_update, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Claim** (O&R, §3.1.1, (32.2), p. 32). With finite action sets,
`Uᵢ(α) = Σ_{aᵢ ∈ Aᵢ} αᵢ(aᵢ) Uᵢ(α₋ᵢ, e(aᵢ))` (here for the payoff of any player `k`; the book's
(32.2) is `k = i`). -/
theorem claim_3_1_d [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (α : MixedProfile A) (i k : ι) :
    expectedPayoff N α k = ∑ a, (α i).1 a * expectedPayoff N (update α i (degenerate a)) k := by
  simp only [expectedPayoff_update, degenerate_val]
  have := mixedPayoff_update_eq_sum_pure N (mixedVals α) i (α i).1 k
  rwa [show (α i).1 = mixedVals α i from rfl, update_eq_self] at this

/-- (32.2) for a unilateral deviation: `Uₖ(α₋ᵢ, βᵢ) = Σ_{aᵢ} βᵢ(aᵢ) Uₖ(α₋ᵢ, e(aᵢ))`. -/
theorem expectedPayoff_update_eq_sum [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (α : MixedProfile A) (i : ι) (β : MixedStrategy (A i)) (k : ι) :
    expectedPayoff N (update α i β) k =
      ∑ a, β.1 a * expectedPayoff N (update α i (degenerate a)) k := by
  simp only [expectedPayoff_update, degenerate_val]
  exact mixedPayoff_update_eq_sum_pure N (mixedVals α) i β.1 k

/-! ### Mixed strategy Nash equilibrium (Definition 32.3) -/

/-- **Definition 32.3** (O&R, p. 32). A *mixed strategy Nash equilibrium* of a strategic game is
a Nash equilibrium (Definition 14.1) of its mixed extension. -/
def IsMixedNE (N : NormalForm ι A) (α : MixedProfile A) : Prop :=
  (mixedExtGame N).IsNashEquilibrium α

/-- **Definition 32.3** (O&R, p. 32). -/
theorem definition_32_3 (N : NormalForm ι A) (α : MixedProfile A) :
    IsMixedNE N α ↔ (mixedExtGame N).IsNashEquilibrium α := Iff.rfl

/-- A mixed strategy Nash equilibrium in payoff form: `Uᵢ(α*₋ᵢ, βᵢ) ≤ Uᵢ(α*)` for every player
`i` and every mixed strategy `βᵢ ∈ Δ(Aᵢ)`. -/
theorem isMixedNE_iff_update (N : NormalForm ι A) (α : MixedProfile A) :
    IsMixedNE N α ↔ ∀ i (β : MixedStrategy (A i)),
      expectedPayoff N (update α i β) i ≤ expectedPayoff N α i := by
  rw [IsMixedNE, StrategicGame.isNashEquilibrium_iff_update]
  rfl

/-- Definition 32.3 is MWG's mixed strategy Nash equilibrium (Definition 8.D.2). -/
theorem isMixedNE_iff_isMixedNash (N : NormalForm ι A) (α : MixedProfile A) :
    IsMixedNE N α ↔ IsMixedNash N (mixedVals α) := by
  rw [isMixedNE_iff_update]
  constructor
  · intro h
    refine ⟨isMixedProfile_mixedVals α, fun i τ hτ => ?_⟩
    have := h i ⟨τ, hτ⟩
    rwa [expectedPayoff_update] at this
  · rintro ⟨-, h⟩ i β
    rw [expectedPayoff_update]
    exact h i β.1 β.2

/-- An MWG mixed Nash equilibrium is an O&R mixed strategy Nash equilibrium. -/
theorem isMixedNash_iff_isMixedNE (N : NormalForm ι A) (σ : (i : ι) → A i → ℝ) :
    IsMixedNash N σ ↔ ∃ hσ : IsMixedProfile σ, IsMixedNE N fun i => ⟨σ i, hσ i⟩ := by
  refine ⟨fun h => ⟨h.1, (isMixedNE_iff_isMixedNash _ _).mpr h⟩, fun ⟨hσ, h⟩ => ?_⟩
  exact (isMixedNE_iff_isMixedNash _ _).mp h

/-- Definition 32.3 is MWG's Nash equilibrium (Definition 8.D.1) of the mixed extension
`Γ_N = [I, {Δ(S_i)}, {u_i(·)}]`. -/
theorem isMixedNE_iff_mixedExtensionGame (N : NormalForm ι A) (α : MixedProfile A) :
    IsMixedNE N α ↔ MWG.SimultaneousMoveGames.IsNashEquilibrium N.mixedExtensionGame α :=
  StrategicGame.isNashEquilibrium_ofPayoff_iff _ α

/-- Two-player games: Definition 32.3 is the Nash equilibrium of project 01's mixed extension
`mixedExt N` (whose action sets are MWG's `Δ₁`, `Δ₂`). -/
theorem isMixedNE_prof2_iff_mixedExt {T : Fin 2 → Type*} [∀ i, Fintype (T i)]
    (N : NormalForm (Fin 2) T) (x : Δ₁ T) (y : Δ₂ T) :
    IsMixedNE N (prof2 (B := fun i => MixedStrategy (T i)) x y) ↔
      (StrategicGame.ofPayoff (mixedExt N)).IsNashEquilibrium
        (prof2 (B := ![Δ₁ T, Δ₂ T]) x y) := by
  rw [isMixedNE_iff_isMixedNash, ← isMixedNash_iff_mixedExt]
  have : mixedVals (prof2 (B := fun i => MixedStrategy (T i)) x y) = mprof x.1 y.1 := by
    funext i
    fin_cases i <;> rfl
  rw [this]

/-- **Claim** (O&R, §3.1.1, pp. 32-33). A profile `a*` is a Nash equilibrium of `G` iff the
profile `(e(a*ᵢ))` of degenerate mixed strategies is a mixed strategy Nash equilibrium. -/
theorem claim_3_1_e [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (a : Profile A) :
    (StrategicGame.ofPayoff N).IsNashEquilibrium a ↔ IsMixedNE N fun i => degenerate (a i) := by
  rw [StrategicGame.isNashEquilibrium_ofPayoff_iff, corollary_8_D_1, isMixedNE_iff_isMixedNash,
    mixedVals_degenerate]

/-- **Claim** (O&R, §3.1.1, p. 33). The set of Nash equilibria is a subset of the set of mixed
strategy Nash equilibria: `a ↦ (e(aᵢ))` is injective and maps Nash equilibria to mixed
strategy Nash equilibria (and only Nash equilibria to them). -/
theorem claim_3_1_e_subset [∀ i, DecidableEq (A i)] (N : NormalForm ι A) :
    Injective (fun (a : Profile A) (i : ι) => degenerate (a i)) ∧
      (fun (a : Profile A) (i : ι) => degenerate (a i)) ''
          {a | (StrategicGame.ofPayoff N).IsNashEquilibrium a} ⊆ {α | IsMixedNE N α} := by
  refine ⟨fun a b h => funext fun i => degenerate_injective (congrFun h i), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (claim_3_1_e N a).mp ha

/-! ### Existence (Proposition 33.1) -/

/-- **Proposition 33.1** (O&R, p. 33). Every finite strategic game (finitely many players, each
action set finite and nonempty) has a mixed strategy Nash equilibrium. Proof via MWG
Proposition 8.D.2. -/
theorem proposition_33_1 [∀ i, Nonempty (A i)] (N : NormalForm ι A) : ∃ α, IsMixedNE N α := by
  obtain ⟨σ, hσ⟩ := proposition_8_D_2 N
  exact ⟨fun i => ⟨σ i, hσ.1 i⟩, (isMixedNE_iff_isMixedNash _ _).mpr hσ⟩

/-- **Proposition 33.1** (O&R, p. 33), the book's proof: `Δ(Aᵢ)` is a nonempty, convex and
compact set of vectors, and `Uᵢ` is continuous and linear (hence quasi-concave) in `αᵢ`, so the
mixed extension satisfies the hypotheses of Proposition 20.3 (in preference form,
`proposition_20_3_payoff_of_pref`). -/
theorem proposition_33_1_via_20_3 [∀ i, Nonempty (A i)] (N : NormalForm ι A) :
    ∃ α, IsMixedNE N α := by
  obtain ⟨α, hα⟩ := proposition_20_3_payoff_of_pref (V := fun i => A i → ℝ)
    (u := fun i σ => N.mixedPayoff σ i) (S := fun i => mixedExtension (A i))
    (fun i => ⟨_, isMixedStrategy_uniformMixed (A i)⟩)
    (fun i => isCompact_mixedExtension (A i)) (fun i => convex_mixedExtension (A i))
    (fun i => (continuous_mixedPayoff N i).continuousOn)
    (fun i σ _ => (concaveOn_mixedPayoff_update N σ i
      (convex_mixedExtension (A i))).quasiconcaveOn)
  exact ⟨α, hα⟩

/-- If some action set is empty there is no mixed strategy profile, hence no mixed strategy
Nash equilibrium. -/
theorem proposition_33_1_empty (N : NormalForm ι A) (h : ∃ i, IsEmpty (A i)) :
    ¬∃ α, IsMixedNE N α := by
  rintro ⟨α, -⟩
  obtain ⟨i, hi⟩ := h
  exact (isEmpty_mixedStrategy (T := A i)).false (α i)

/-- **Proposition 33.1** (O&R, p. 33), with the nonemptiness hypothesis shown necessary: a finite
game has a mixed strategy Nash equilibrium iff every action set is nonempty. -/
theorem proposition_33_1_iff (N : NormalForm ι A) :
    (∃ α, IsMixedNE N α) ↔ ∀ i, Nonempty (A i) := by
  refine ⟨fun ⟨α, _⟩ i => nonempty_mixedStrategy_iff.mp ⟨α i⟩, fun h => ?_⟩
  exact proposition_33_1 N

/-- **Proposition 33.1** (O&R, p. 33), as printed: a finite strategic game in the sense of
Definition 11.1 (which requires nonempty action sets) has a mixed strategy Nash equilibrium. -/
theorem proposition_33_1_printed (N : NormalForm ι A)
    (hG : IsStrategicGameData ι A (StrategicGame.ofPayoff N).pref) : ∃ α, IsMixedNE N α :=
  (proposition_33_1_iff N).mpr hG.2.1

/-! ### Best responses in the mixed extension and Lemma 33.2 -/

/-- `βᵢ` is a best response to `α₋ᵢ` in the mixed extension iff `Uᵢ(α₋ᵢ, γᵢ) ≤ Uᵢ(α₋ᵢ, βᵢ)`
for every mixed strategy `γᵢ`. -/
theorem mem_bestResponse_mixedExtGame_iff (N : NormalForm ι A) (α : MixedProfile A) (i : ι)
    (β : MixedStrategy (A i)) :
    β ∈ (mixedExtGame N).bestResponse i (others α i) ↔
      ∀ γ : MixedStrategy (A i), expectedPayoff N (update α i γ) i ≤
        expectedPayoff N (update α i β) i := by
  rw [StrategicGame.mem_bestResponse_iff_update]
  rfl

/-- Best responses in the mixed extension are MWG's best responses (Section 8.D). -/
theorem mem_bestResponse_mixedExtGame_iff_isBestResponse (N : NormalForm ι A)
    (α : MixedProfile A) (i : ι) (β : MixedStrategy (A i)) :
    β ∈ (mixedExtGame N).bestResponse i (others α i) ↔ IsBestResponse N i β.1 (mixedVals α) := by
  rw [mem_bestResponse_mixedExtGame_iff]
  simp only [expectedPayoff_update]
  exact ⟨fun h => ⟨β.2, fun τ hτ => h ⟨τ, hτ⟩⟩, fun h γ => h.2 γ.1 γ.2⟩

/-- `e(aᵢ)` is a best response to `α₋ᵢ` in the mixed extension iff no pure action does better:
`Uᵢ(α₋ᵢ, e(bᵢ)) ≤ Uᵢ(α₋ᵢ, e(aᵢ))` for all `bᵢ ∈ Aᵢ`. -/
theorem degenerate_mem_bestResponse_iff [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (α : MixedProfile A) (i : ι) (a : A i) :
    degenerate a ∈ (mixedExtGame N).bestResponse i (others α i) ↔
      ∀ b, expectedPayoff N (update α i (degenerate b)) i ≤
        expectedPayoff N (update α i (degenerate a)) i := by
  rw [mem_bestResponse_mixedExtGame_iff]
  refine ⟨fun h b => h (degenerate b), fun h γ => ?_⟩
  simp only [expectedPayoff_update, degenerate_val] at h ⊢
  exact mixedPayoff_le_of_pure_le N (mixedVals α) i γ.2 i h

/-- **Lemma 33.2** (O&R, p. 33). In a finite game, `α*` is a mixed strategy Nash equilibrium iff
for every player `i` every pure strategy in the support of `α*ᵢ` is a best response to `α*₋ᵢ`
(in the mixed extension). -/
theorem lemma_33_2 [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (α : MixedProfile A) :
    IsMixedNE N α ↔ ∀ i, ∀ a ∈ mixedSupport (α i).1,
      degenerate a ∈ (mixedExtGame N).bestResponse i (others α i) := by
  rw [isMixedNE_iff_isMixedNash, isMixedNash_iff_bestResponse]
  simp only [isMixedProfile_mixedVals α, true_and, degenerate_mem_bestResponse_iff,
    expectedPayoff_update, degenerate_val, mem_mixedSupport]
  exact forall_congr' fun i => isBestResponse_iff_support N i (α i).2 _

/-- **Lemma 33.2** (O&R, p. 33), pure-deviation form: `α*` is a mixed strategy Nash equilibrium
iff for every `i`, every `aᵢ` with `α*ᵢ(aᵢ) > 0` and every `bᵢ ∈ Aᵢ`,
`Uᵢ(α*₋ᵢ, e(bᵢ)) ≤ Uᵢ(α*₋ᵢ, e(aᵢ))`. -/
theorem lemma_33_2_pure [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (α : MixedProfile A) :
    IsMixedNE N α ↔ ∀ i, ∀ a, 0 < (α i).1 a → ∀ b,
      expectedPayoff N (update α i (degenerate b)) i ≤
        expectedPayoff N (update α i (degenerate a)) i := by
  rw [lemma_33_2]
  simp only [mem_mixedSupport, degenerate_mem_bestResponse_iff]

/-- **Lemma 33.2** (O&R, p. 33) in MWG's form (Proposition 8.D.1): all actions in the support of
`α*ᵢ` give the same payoff against `α*₋ᵢ`, and none gives less than an action outside it. -/
theorem lemma_33_2_indifference [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (α : MixedProfile A) :
    IsMixedNE N α ↔ ∀ i,
      (∀ a b, 0 < (α i).1 a → 0 < (α i).1 b →
        expectedPayoff N (update α i (degenerate a)) i =
          expectedPayoff N (update α i (degenerate b)) i) ∧
      (∀ a b, 0 < (α i).1 a → ¬0 < (α i).1 b →
        expectedPayoff N (update α i (degenerate b)) i ≤
          expectedPayoff N (update α i (degenerate a)) i) := by
  rw [isMixedNE_iff_isMixedNash, proposition_8_D_1 N (isMixedProfile_mixedVals α)]
  simp only [expectedPayoff_update, degenerate_val]
  rfl

/-- **Claim** (O&R, §3.1.1, p. 34). In a mixed strategy Nash equilibrium of a finite game every
action in the support of a player's equilibrium strategy yields that player the same payoff,
namely the equilibrium payoff: `Uᵢ(α*₋ᵢ, e(aᵢ)) = Uᵢ(α*)` for `aᵢ ∈ supp α*ᵢ`. -/
theorem claim_3_1_i [∀ i, DecidableEq (A i)] {N : NormalForm ι A} {α : MixedProfile A}
    (h : IsMixedNE N α) (i : ι) {a : A i} (ha : a ∈ mixedSupport (α i).1) :
    expectedPayoff N (update α i (degenerate a)) i = expectedPayoff N α i := by
  have hle : ∀ b, expectedPayoff N (update α i (degenerate b)) i ≤ expectedPayoff N α i :=
    fun b => (isMixedNE_iff_update N α).mp h i (degenerate b)
  refine le_antisymm (hle a) (le_of_not_gt fun hlt => ?_)
  have hsum := claim_3_1_d N α i i
  have hstrict : ∑ b, (α i).1 b * expectedPayoff N (update α i (degenerate b)) i <
      ∑ b, (α i).1 b * expectedPayoff N α i :=
    Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) ((α i).2.1 b))
      ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left hlt ha⟩
  rw [← Finset.sum_mul, (α i).2.2, one_mul, ← hsum] at hstrict
  exact lt_irrefl _ hstrict

/-! ### Mixed strategies as beliefs (Definition 44.1) -/

/-- **Definition 44.1** (O&R, p. 44). A mixed strategy Nash equilibrium of a finite strategic
game, beliefs form: a mixed strategy profile `α*` such that for every player `i` every action in
the support of `α*ᵢ` is a best response to `α*₋ᵢ`. -/
def IsMixedNEBeliefs [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (α : MixedProfile A) : Prop :=
  ∀ i, ∀ a ∈ mixedSupport (α i).1, degenerate a ∈ (mixedExtGame N).bestResponse i (others α i)

/-- **Definition 44.1** (O&R, p. 44), with best responses written out: every `aᵢ` with
`α*ᵢ(aᵢ) > 0` satisfies `Uᵢ(α*₋ᵢ, e(bᵢ)) ≤ Uᵢ(α*₋ᵢ, e(aᵢ))` for all `bᵢ`. -/
theorem definition_44_1 [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (α : MixedProfile A) :
    IsMixedNEBeliefs N α ↔ ∀ i, ∀ a, 0 < (α i).1 a → ∀ b,
      expectedPayoff N (update α i (degenerate b)) i ≤
        expectedPayoff N (update α i (degenerate a)) i := by
  simp only [IsMixedNEBeliefs, mem_mixedSupport, degenerate_mem_bestResponse_iff]

/-- **Claim** (O&R, §3.2.5, p. 44). By Lemma 33.2, Definition 44.1 is equivalent to
Definition 32.3. -/
theorem claim_3_2_i [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (α : MixedProfile A) :
    IsMixedNEBeliefs N α ↔ IsMixedNE N α :=
  (lemma_33_2 N α).symm

/-- **Claim** (O&R, §3.2.1, p. 38, mjo). In a mixed strategy Nash equilibrium each player is
indifferent between all mixed strategies whose supports are subsets of her equilibrium
strategy's support: `Uᵢ(α*₋ᵢ, βᵢ) = Uᵢ(α*)` whenever `supp βᵢ ⊆ supp α*ᵢ`; in particular every
such `βᵢ` is also a best response to `α*₋ᵢ`. -/
theorem claim_3_2_a {N : NormalForm ι A} {α : MixedProfile A}
    (h : IsMixedNE N α) (i : ι) (β : MixedStrategy (A i))
    (hβ : mixedSupport β.1 ⊆ mixedSupport (α i).1) :
    expectedPayoff N (update α i β) i = expectedPayoff N α i ∧
      β ∈ (mixedExtGame N).bestResponse i (others α i) := by
  classical
  have heq : expectedPayoff N (update α i β) i = expectedPayoff N α i := by
    rw [expectedPayoff_update_eq_sum]
    have : ∀ b, β.1 b * expectedPayoff N (update α i (degenerate b)) i =
        β.1 b * expectedPayoff N α i := by
      intro b
      rcases (β.2.1 b).lt_or_eq with hb | hb
      · rw [claim_3_1_i h i (hβ hb)]
      · rw [← hb, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun b _ => this b, ← Finset.sum_mul, β.2.2, one_mul]
  refine ⟨heq, (mem_bestResponse_mixedExtGame_iff N α i β).mpr fun γ => ?_⟩
  rw [heq]
  exact (isMixedNE_iff_update N α).mp h i γ

/-! ### Glicksberg and the pure case (p. 33) -/

omit [Fintype ι] in
/-- **Claim** (O&R, §3.1.1, p. 33), parenthetical: if each action set is a nonempty convex
compact subset of a Euclidean space and each payoff function is continuous and quasi-concave in
the player's own action, Proposition 20.3 gives a (pure strategy) Nash equilibrium. -/
theorem claim_3_1_h [Finite ι] {m : ι → ℕ} {T : (i : ι) → Set (EuclideanSpace ℝ (Fin (m i)))}
    {u : ι → ((i : ι) → EuclideanSpace ℝ (Fin (m i))) → ℝ}
    (hne : ∀ i, (T i).Nonempty) (hcpt : ∀ i, IsCompact (T i)) (hconv : ∀ i, Convex ℝ (T i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.univ.pi T))
    (hqc : ∀ i, ∀ s ∈ Set.univ.pi T, QuasiconcaveOn ℝ (T i) fun t => u i (update s i t)) :
    ∃ a, (StrategicGame.ofPayoff (restrictGame u T)).IsNashEquilibrium a :=
  proposition_20_3_payoff hne hcpt hconv hcont hqc

/-- **Claim** (O&R, §3.1.1, p. 33), Glicksberg (1952), finite case only: if each action set is a
finite nonempty subset of a Euclidean space (every payoff function on it is continuous), the
game has a mixed strategy Nash equilibrium. The general statement (compact action sets, mixed
strategies the Borel probability measures) is `claim_3_1_g` in `Glicksberg.lean`. -/
theorem claim_3_1_g_finite {m : ι → ℕ} (F : (i : ι) → Finset (EuclideanSpace ℝ (Fin (m i))))
    (hne : ∀ i, (F i).Nonempty) (N : NormalForm ι fun i => F i) : ∃ α, IsMixedNE N α := by
  have : ∀ i, Nonempty (F i) := fun i => (hne i).to_subtype
  exact proposition_33_1 N

/-! ### Von Neumann (1928) (Notes, p. 51) -/

/-- **Claim** (O&R, Notes to Chapter 3, p. 51). Von Neumann (1928): every finite strictly
competitive (zero-sum) game has a mixed strategy Nash equilibrium, and player 1's maxmin and
minmax levels over mixed strategies are equal. -/
theorem claim_3_notes_a {T : Fin 2 → Type*} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
    (N : NormalForm (Fin 2) T) (hz : IsZeroSum2 N) :
    (∃ α, IsMixedNE N α) ∧ maximin₁ N = minimax₁ N := by
  classical
  obtain ⟨σ, hσ⟩ := proposition_8_D_2 N
  refine ⟨⟨fun i => ⟨σ i, hσ.1 i⟩, (isMixedNE_iff_isMixedNash _ _).mpr hσ⟩, ?_⟩
  have hσe : σ = mprof (σ 0) (σ 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hσe] at hσ
  obtain ⟨e1, e2, -, -⟩ := exercise_8_D_7b hz ⟨σ 0, hσ.1 0⟩ ⟨σ 1, hσ.1 1⟩ hσ
  rw [← e1, ← e2]

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite examples of mixed strategy Nash equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.1.2 (pp. 34-36), the Matching
Pennies remark of §3.2.1 (p. 38) and the remark on predictive content in §3.2.5 (p. 44).

* **Two-player tables.** For a game `payoffTable u₁ u₂` (project 01) the expected payoffs are
  `Σ_{a,b} α₁(a) α₂(b) uᵢ(a, b)` (`expectedPayoff_payoffTable`), and a mixed profile is a mixed
  strategy Nash equilibrium iff no pure deviation is profitable (`isMixedNE_payoffTable_iff`,
  from the general `isMixedNE_iff_degenerate_deviations`). For zero-sum tables, given one pair
  of mixed strategies guaranteeing the value `V` to each player, the mixed strategy Nash
  equilibria are exactly the pairs of strategies guaranteeing `V`
  (`isMixedNE_payoffTable_zeroSum_iff`), and every one yields `V`
  (`expectedPayoff_of_isMixedNE_zeroSum`): Proposition 22.2 for the mixed extension.
* **Example 34.1 (BoS).** The mixed strategy Nash equilibria are exactly `(e(B), e(B))`,
  `(e(S), e(S))` and `((2/3, 1/3), (1/3, 2/3))` (`example_34_1`, `example_34_1_iff`); their
  payoff profiles are `(2, 1)`, `(1, 2)` and `(2/3, 2/3)` (`bos_mixedNE_payoffs`, used for
  Example 46.1). The best response correspondences of Figure 35.1 are `claim_3_1_l`
  (player 1) and `claim_3_1_l_two` (player 2).
* **Claims of p. 36.** Proposition 22.2 applied to a strictly competitive mixed extension
  (`claim_3_1_m`, with the zero-sum instance `claim_3_1_m_zeroSum`), and a strictly competitive
  game whose mixed extension is not strictly competitive (`claim_3_1_n`).
* **Exercise 36.1 (Guessing right).** The unique mixed strategy Nash equilibrium is
  (uniform, uniform), with value `1/K` (`exercise_36_1`).
* **Exercise 36.3.** For nonempty compact convex `X, Y ⊆ ℝᵏ` there are `x* ∈ X`, `y* ∈ Y` with
  `x*·y ≤ x*·y* ≤ x·y*` (`exercise_36_3`); nonemptiness is necessary
  (`exercise_36_3_printed_false`).
* **Matching Pennies** (§3.2.1, p. 38): `(1/2, 1/2)` is the unique maxminimizer of the mixed
  extension and strictly maximizes the guaranteed payoff (`claim_3_2_b`).
* **Predictive content** (§3.2.5, p. 44): best responses to equilibrium beliefs may lie outside
  the support (`claim_3_2_j`).

Exercise 36.2 (Air strike) is in `AirStrike.lean`.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

/-! ### Pure deviations and two-player tables -/

/-- Definition 32.3 by pure deviations (MWG `isMixedNash_iff_pure_deviations`): `α*` is a mixed
strategy Nash equilibrium iff `Uᵢ(α*₋ᵢ, e(bᵢ)) ≤ Uᵢ(α*)` for every player `i` and action `bᵢ`. -/
theorem isMixedNE_iff_degenerate_deviations {ι : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (α : MixedProfile A) :
    IsMixedNE N α ↔ ∀ i b, expectedPayoff N (update α i (degenerate b)) i ≤ expectedPayoff N α i
    := by
  rw [isMixedNE_iff_isMixedNash, isMixedNash_iff_pure_deviations N (isMixedProfile_mixedVals α)]
  simp only [expectedPayoff_update, degenerate_val]
  rfl

/-- A weighted average of values at most `c` is at most `c`. -/
theorem mixed_wsum_le {Y : Type*} [Fintype Y] {w f : Y → ℝ} {c : ℝ} (hw : IsMixedStrategy w)
    (h : ∀ y, f y ≤ c) : ∑ y, w y * f y ≤ c :=
  calc ∑ y, w y * f y ≤ ∑ y, w y * c :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hw.1 y)
    _ = c := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- A weighted average of values at least `c` is at least `c`. -/
theorem le_mixed_wsum {Y : Type*} [Fintype Y] {w f : Y → ℝ} {c : ℝ} (hw : IsMixedStrategy w)
    (h : ∀ y, c ≤ f y) : c ≤ ∑ y, w y * f y :=
  calc c = ∑ y, w y * c := by rw [← Finset.sum_mul, hw.2, one_mul]
    _ ≤ ∑ y, w y * f y := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hw.1 y)

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- Expected payoffs in the two-player table `payoffTable u₁ u₂`:
`Uᵢ(α) = Σ_{a, b} α₁(a) α₂(b) uᵢ(a, b)`. -/
theorem expectedPayoff_payoffTable (u₁ u₂ : X → X → ℝ) (α : MixedProfile fun _ : Fin 2 => X) :
    expectedPayoff (payoffTable u₁ u₂) α 0 = ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b ∧
      expectedPayoff (payoffTable u₁ u₂) α 1 = ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₂ a b := by
  simp only [expectedPayoff, mixedPayoff_fin_two]
  exact ⟨rfl, rfl⟩

/-- Player 1's payoff from the pure action `a'` against `α₂`: `Σ_b α₂(b) u₁(a', b)`. -/
theorem expectedPayoff_payoffTable_dev_zero (u₁ u₂ : X → X → ℝ)
    (α : MixedProfile fun _ : Fin 2 => X) (a' : X) :
    expectedPayoff (payoffTable u₁ u₂) (update α 0 (degenerate a')) 0 =
      ∑ b, (α 1).1 b * u₁ a' b := by
  rw [(expectedPayoff_payoffTable u₁ u₂ _).1]
  simp [pureMixed, ite_mul, Finset.sum_ite_eq']

/-- Player 2's payoff from the pure action `b'` against `α₁`: `Σ_a α₁(a) u₂(a, b')`. -/
theorem expectedPayoff_payoffTable_dev_one (u₁ u₂ : X → X → ℝ)
    (α : MixedProfile fun _ : Fin 2 => X) (b' : X) :
    expectedPayoff (payoffTable u₁ u₂) (update α 1 (degenerate b')) 1 =
      ∑ a, (α 0).1 a * u₂ a b' := by
  rw [(expectedPayoff_payoffTable u₁ u₂ _).2]
  simp [pureMixed, ite_mul, Finset.sum_ite_eq']

omit [DecidableEq X] in
/-- Mixed strategy Nash equilibrium of a two-player table (Lemma 33.2 in pure-deviation form):
`(α₁, α₂)` is an equilibrium iff no pure action `a'` gives player 1 more than `U₁(α)` and no
pure action `b'` gives player 2 more than `U₂(α)`. -/
theorem isMixedNE_payoffTable_iff (u₁ u₂ : X → X → ℝ) (α : MixedProfile fun _ : Fin 2 => X) :
    IsMixedNE (payoffTable u₁ u₂) α ↔
      (∀ a', ∑ b, (α 1).1 b * u₁ a' b ≤ ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b) ∧
        ∀ b', ∑ a, (α 0).1 a * u₂ a b' ≤ ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₂ a b := by
  classical
  rw [isMixedNE_iff_degenerate_deviations, Fin.forall_fin_two]
  simp only [expectedPayoff_payoffTable_dev_zero, expectedPayoff_payoffTable_dev_one,
    (expectedPayoff_payoffTable u₁ u₂ α).1, (expectedPayoff_payoffTable u₁ u₂ α).2]

omit [DecidableEq X] in
/-- Zero-sum tables (`u₂ = -u₁`): if the mixed strategies `p*`, `q*` guarantee the value `V`
(`p*` gives player 1 at least `V` against every column, `q*` holds her to at most `V` against
every row), then every mixed strategy Nash equilibrium yields player 1 exactly `V`. -/
theorem expectedPayoff_of_isMixedNE_zeroSum (u₁ u₂ : X → X → ℝ) (hz : ∀ a b, u₂ a b = -u₁ a b)
    {V : ℝ} (ps qs : MixedStrategy X) (hps : ∀ b, V ≤ ∑ a, ps.1 a * u₁ a b)
    (hqs : ∀ a, ∑ b, qs.1 b * u₁ a b ≤ V) {α : MixedProfile fun _ : Fin 2 => X}
    (h : IsMixedNE (payoffTable u₁ u₂) α) : expectedPayoff (payoffTable u₁ u₂) α 0 = V := by
  classical
  rw [isMixedNE_payoffTable_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [(expectedPayoff_payoffTable u₁ u₂ α).1]
  simp only [hz, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h2
  have hR : ∀ (w : X → ℝ) (v : X → ℝ), ∑ a, ∑ b, w a * v b * u₁ a b =
      ∑ a, w a * ∑ b, v b * u₁ a b := fun w v => by
    simp only [Finset.mul_sum, mul_assoc]
  have hC : ∀ (w : X → ℝ) (v : X → ℝ), ∑ a, ∑ b, w a * v b * u₁ a b =
      ∑ b, v b * ∑ a, w a * u₁ a b := fun w v => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  refine le_antisymm ?_ ?_
  · calc ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b ≤ ∑ b, qs.1 b * ∑ a, (α 0).1 a * u₁ a b :=
          le_mixed_wsum qs.2 h2
      _ = ∑ a, (α 0).1 a * ∑ b, qs.1 b * u₁ a b := by rw [← hC, hR]
      _ ≤ V := mixed_wsum_le (α 0).2 hqs
  · calc V ≤ ∑ b, (α 1).1 b * ∑ a, ps.1 a * u₁ a b := le_mixed_wsum (α 1).2 hps
      _ = ∑ a, ps.1 a * ∑ b, (α 1).1 b * u₁ a b := by rw [← hC, hR]
      _ ≤ ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b := mixed_wsum_le ps.2 h1

omit [DecidableEq X] in
/-- **Proposition 22.2** (O&R, p. 22) for the mixed extension of a zero-sum table, in
guarantee form. If `p*`, `q*` guarantee the value `V`, then `(α₁, α₂)` is a mixed strategy Nash
equilibrium iff `α₁` guarantees player 1 at least `V` against every pure action of player 2 and
`α₂` holds player 1 to at most `V` against every pure action of player 1 (that is, iff `α₁` and
`α₂` are maxminimizers of the mixed extension). -/
theorem isMixedNE_payoffTable_zeroSum_iff (u₁ u₂ : X → X → ℝ) (hz : ∀ a b, u₂ a b = -u₁ a b)
    {V : ℝ} (ps qs : MixedStrategy X) (hps : ∀ b, V ≤ ∑ a, ps.1 a * u₁ a b)
    (hqs : ∀ a, ∑ b, qs.1 b * u₁ a b ≤ V) (α : MixedProfile fun _ : Fin 2 => X) :
    IsMixedNE (payoffTable u₁ u₂) α ↔
      (∀ b, V ≤ ∑ a, (α 0).1 a * u₁ a b) ∧ ∀ a, ∑ b, (α 1).1 b * u₁ a b ≤ V := by
  classical
  have hR : ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b =
      ∑ a, (α 0).1 a * ∑ b, (α 1).1 b * u₁ a b := by
    simp only [Finset.mul_sum, mul_assoc]
  have hC : ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b =
      ∑ b, (α 1).1 b * ∑ a, (α 0).1 a * u₁ a b := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  constructor
  · intro h
    have hV := expectedPayoff_of_isMixedNE_zeroSum u₁ u₂ hz ps qs hps hqs h
    rw [(expectedPayoff_payoffTable u₁ u₂ α).1] at hV
    rw [isMixedNE_payoffTable_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp only [hz, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h2
    exact ⟨fun b => hV ▸ h2 b, fun a => hV ▸ h1 a⟩
  · rintro ⟨g1, g2⟩
    have hle : ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b ≤ V := hR ▸ mixed_wsum_le (α 0).2 g2
    have hge : V ≤ ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b := hC ▸ le_mixed_wsum (α 1).2 g1
    rw [isMixedNE_payoffTable_iff]
    simp only [hz, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
    exact ⟨fun a => (g2 a).trans hge, fun b => hle.trans (g1 b)⟩

/-! ### Mixed strategies on a two-element set -/

/-- The mixed strategy `(t, 1 - t)` on a two-element set (`t` is the probability of the first
action). -/
def mix2 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : MixedStrategy (Fin 2) :=
  ⟨![t, 1 - t], fun s => by fin_cases s <;> simp [h0, h1], by simp [Fin.sum_univ_two]⟩

@[simp] theorem mix2_apply_zero (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (mix2 t h0 h1).1 0 = t :=
  rfl

/-- A mixed strategy on a two-element set is determined by the probability of the first
action. -/
theorem mixedStrategy_fin_two_ext {σ τ : MixedStrategy (Fin 2)} (h : σ.1 0 = τ.1 0) : σ = τ := by
  have hσ := σ.2.2
  have hτ := τ.2.2
  rw [Fin.sum_univ_two] at hσ hτ
  refine Subtype.ext (funext fun s => ?_)
  fin_cases s
  · exact h
  · change σ.1 1 = τ.1 1
    linarith

/-- The probabilities of the two actions add up to one. -/
theorem mixedStrategy_fin_two_one (σ : MixedStrategy (Fin 2)) : σ.1 1 = 1 - σ.1 0 := by
  have hσ := σ.2.2
  rw [Fin.sum_univ_two] at hσ
  linarith

/-! ### Example 34.1: BoS -/

/-- The nondegenerate mixed strategy Nash equilibrium `((2/3, 1/3), (1/3, 2/3))` of BoS. -/
noncomputable def bosMixedNE : MixedProfile fun _ : Fin 2 => Fin 2 :=
  prof2 (B := fun _ => MixedStrategy (Fin 2)) (mix2 (2 / 3) (by norm_num) (by norm_num))
    (mix2 (1 / 3) (by norm_num) (by norm_num))

/-- **Example 34.1** (O&R, pp. 34-35), numerical form. With `α₁(B)` and `α₂(B)` the
probabilities of Bach, `(α₁, α₂)` is a mixed strategy Nash equilibrium of BoS iff
`(α₁(B), α₂(B))` is `(1, 1)`, `(0, 0)` or `(2/3, 1/3)`. -/
theorem example_34_1_iff (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsMixedNE bosPayoff α ↔ ((α 0).1 0 = 1 ∧ (α 1).1 0 = 1) ∨ ((α 0).1 0 = 0 ∧ (α 1).1 0 = 0) ∨
      ((α 0).1 0 = 2 / 3 ∧ (α 1).1 0 = 1 / 3) := by
  have hx1 := mixedStrategy_fin_two_one (α 0)
  have hy1 := mixedStrategy_fin_two_one (α 1)
  have hx0 := (α 0).2.1 0
  have hx0' := (α 0).2.1 1
  have hy0 := (α 1).2.1 0
  have hy0' := (α 1).2.1 1
  rw [bosPayoff, isMixedNE_payoffTable_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, bosU₁, bosU₂]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
    mul_zero, add_zero, zero_add]
  rw [hx1, hy1]
  rw [hx1] at hx0'
  rw [hy1] at hy0'
  generalize (α 0).1 0 = p at *
  generalize (α 1).1 0 = q at *
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rcases hx0.eq_or_lt with hp | hp
    · subst hp
      exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
    rcases (show p ≤ 1 by linarith).eq_or_lt with hp' | hp'
    · subst hp'
      exact Or.inl ⟨rfl, by linarith⟩
    have ha : (1 - p) * 0 ≤ (1 - p) * (1 - 3 * q) := by nlinarith
    have hb : p * 0 ≤ p * (3 * q - 1) := by nlinarith
    have ha' := le_of_mul_le_mul_left ha (by linarith)
    have hb' := le_of_mul_le_mul_left hb hp
    have hq : q = 1 / 3 := by linarith
    subst hq
    exact Or.inr (Or.inr ⟨by linarith, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Two mixed profiles of a game with two actions per player are equal iff the probabilities of
the first actions agree. -/
theorem mixedProfile_fin_two_eq_iff {α β : MixedProfile fun _ : Fin 2 => Fin 2} :
    α = β ↔ (α 0).1 0 = (β 0).1 0 ∧ (α 1).1 0 = (β 1).1 0 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ => funext fun i => ?_⟩
  fin_cases i
  · exact mixedStrategy_fin_two_ext h0
  · exact mixedStrategy_fin_two_ext h1

/-- **Example 34.1** (O&R, pp. 34-35). The mixed strategy Nash equilibria of BoS are exactly the
two pure equilibria `(e(B), e(B))` and `(e(S), e(S))` and the profile
`((2/3, 1/3), (1/3, 2/3))`. -/
theorem example_34_1 :
    {α | IsMixedNE bosPayoff α} =
      {fun _ => degenerate BoS.bach, fun _ => degenerate BoS.stravinsky, bosMixedNE} := by
  ext α
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, example_34_1_iff,
    mixedProfile_fin_two_eq_iff]
  simp [bosMixedNE, degenerate, pureMixed]

/-- **Example 34.1** (O&R, p. 34): "the only nondegenerate mixed strategy Nash equilibrium of the
game is `((2/3, 1/3), (1/3, 2/3))`": if `0 < α₁(B) < 1` in an equilibrium, it is that one. -/
theorem example_34_1_nondegenerate {α : MixedProfile fun _ : Fin 2 => Fin 2}
    (h : IsMixedNE bosPayoff α) (h0 : 0 < (α 0).1 0) (h1 : (α 0).1 0 < 1) : α = bosMixedNE := by
  rw [mixedProfile_fin_two_eq_iff]
  rcases (example_34_1_iff α).mp h with ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, hb⟩
  · exact absurd ha h1.ne
  · exact absurd ha h0.ne'
  · exact ⟨ha, hb⟩

/-- Expected payoffs in BoS in terms of `p = α₁(B)` and `q = α₂(B)`:
`U₁ = 2pq + (1 - p)(1 - q)` and `U₂ = pq + 2(1 - p)(1 - q)`. -/
theorem bos_expectedPayoff (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    expectedPayoff bosPayoff α 0 =
        2 * (α 0).1 0 * (α 1).1 0 + (1 - (α 0).1 0) * (1 - (α 1).1 0) ∧
      expectedPayoff bosPayoff α 1 =
        (α 0).1 0 * (α 1).1 0 + 2 * (1 - (α 0).1 0) * (1 - (α 1).1 0) := by
  rw [bosPayoff, (expectedPayoff_payoffTable _ _ α).1, (expectedPayoff_payoffTable _ _ α).2]
  simp only [Fin.sum_univ_two, bosU₁, bosU₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [mixedStrategy_fin_two_one (α 0), mixedStrategy_fin_two_one (α 1)]
  constructor <;> ring

/-- **Example 34.1** (O&R, p. 34), payoffs (used in Example 46.1, p. 46): the payoff profiles of
the mixed strategy Nash equilibria of BoS are exactly `(2, 1)`, `(1, 2)` and `(2/3, 2/3)`. -/
theorem bos_mixedNE_payoffs :
    {v : Fin 2 → ℝ | ∃ α, IsMixedNE bosPayoff α ∧ (fun i => expectedPayoff bosPayoff α i) = v} =
      {![2, 1], ![1, 2], ![2 / 3, 2 / 3]} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    have he := bos_expectedPayoff α
    rcases (example_34_1_iff α).mp hα with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb]
    · right; left
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb]
    · right; right
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb] <;> norm_num
  · rintro (rfl | rfl | rfl)
    · refine ⟨fun _ => degenerate BoS.bach,
        (example_34_1_iff _).mpr (by simp [degenerate, pureMixed]), ?_⟩
      funext i
      fin_cases i <;> simp [bos_expectedPayoff, degenerate, pureMixed]
    · refine ⟨fun _ => degenerate BoS.stravinsky,
        (example_34_1_iff _).mpr (by simp [degenerate, pureMixed]), ?_⟩
      funext i
      fin_cases i <;> simp [bos_expectedPayoff, degenerate, pureMixed]
    · refine ⟨bosMixedNE, (example_34_1_iff _).mpr (by simp [bosMixedNE]), ?_⟩
      funext i
      fin_cases i <;> simp [bos_expectedPayoff, bosMixedNE] <;> norm_num

/-- **Claim** (O&R, §3.1.2, pp. 34-35, Figure 35.1). Player 1's best response correspondence in
the mixed extension of BoS: if `α₂(B) < 1/3` her unique best response has `α₁(B) = 0`; if
`α₂(B) > 1/3` her unique best response has `α₁(B) = 1`; if `α₂(B) = 1/3` all of her mixed
strategies are best responses. -/
theorem claim_3_1_l (α : MixedProfile fun _ : Fin 2 => Fin 2) (β : MixedStrategy (Fin 2)) :
    ((α 1).1 0 < 1 / 3 →
        (β ∈ (mixedExtGame bosPayoff).bestResponse 0 (others α 0) ↔ β.1 0 = 0)) ∧
      (1 / 3 < (α 1).1 0 →
        (β ∈ (mixedExtGame bosPayoff).bestResponse 0 (others α 0) ↔ β.1 0 = 1)) ∧
      ((α 1).1 0 = 1 / 3 → β ∈ (mixedExtGame bosPayoff).bestResponse 0 (others α 0)) := by
  have key : ∀ γ : MixedStrategy (Fin 2), expectedPayoff bosPayoff (update α 0 γ) 0 =
      (1 - (α 1).1 0) + γ.1 0 * (3 * (α 1).1 0 - 1) := fun γ => by
    rw [(bos_expectedPayoff _).1]
    simp only [update_self, ne_eq, one_ne_zero, not_false_eq_true, update_of_ne]
    ring
  have hβ0 := β.2.1 0
  have hβ1 : β.1 0 ≤ 1 := by linarith [β.2.1 1, mixedStrategy_fin_two_one β]
  have hd0 : (degenerate (1 : Fin 2)).1 0 = 0 := by simp [pureMixed]
  have hd1 : (degenerate (0 : Fin 2)).1 0 = 1 := by simp [pureMixed]
  simp only [mem_bestResponse_mixedExtGame_iff, key]
  refine ⟨fun hq => ⟨fun h => ?_, fun h γ => ?_⟩, fun hq => ⟨fun h => ?_, fun h γ => ?_⟩,
    fun hq γ => ?_⟩
  · have := h (degenerate 1)
    rw [hd0] at this
    nlinarith
  · rw [h]
    nlinarith [γ.2.1 0]
  · have := h (degenerate 0)
    rw [hd1] at this
    nlinarith
  · rw [h]
    have : γ.1 0 ≤ 1 := by linarith [γ.2.1 1, mixedStrategy_fin_two_one γ]
    nlinarith
  · rw [hq]
    ring_nf
    exact le_rfl

/-- **Claim** (O&R, §3.1.2, p. 35, Figure 35.1). Player 2's best response correspondence in the
mixed extension of BoS: if `α₁(B) < 2/3` her unique best response has `α₂(B) = 0`; if
`α₁(B) > 2/3` her unique best response has `α₂(B) = 1`; if `α₁(B) = 2/3` all of her mixed
strategies are best responses. -/
theorem claim_3_1_l_two (α : MixedProfile fun _ : Fin 2 => Fin 2) (β : MixedStrategy (Fin 2)) :
    ((α 0).1 0 < 2 / 3 →
        (β ∈ (mixedExtGame bosPayoff).bestResponse 1 (others α 1) ↔ β.1 0 = 0)) ∧
      (2 / 3 < (α 0).1 0 →
        (β ∈ (mixedExtGame bosPayoff).bestResponse 1 (others α 1) ↔ β.1 0 = 1)) ∧
      ((α 0).1 0 = 2 / 3 → β ∈ (mixedExtGame bosPayoff).bestResponse 1 (others α 1)) := by
  have key : ∀ γ : MixedStrategy (Fin 2), expectedPayoff bosPayoff (update α 1 γ) 1 =
      2 * (1 - (α 0).1 0) + γ.1 0 * (3 * (α 0).1 0 - 2) := fun γ => by
    rw [(bos_expectedPayoff _).2]
    simp only [update_self, ne_eq, zero_ne_one, not_false_eq_true, update_of_ne]
    ring
  have hβ0 := β.2.1 0
  have hβ1 : β.1 0 ≤ 1 := by linarith [β.2.1 1, mixedStrategy_fin_two_one β]
  have hd0 : (degenerate (1 : Fin 2)).1 0 = 0 := by simp [pureMixed]
  have hd1 : (degenerate (0 : Fin 2)).1 0 = 1 := by simp [pureMixed]
  simp only [mem_bestResponse_mixedExtGame_iff, key]
  refine ⟨fun hq => ⟨fun h => ?_, fun h γ => ?_⟩, fun hq => ⟨fun h => ?_, fun h γ => ?_⟩,
    fun hq γ => ?_⟩
  · have := h (degenerate 1)
    rw [hd0] at this
    nlinarith
  · rw [h]
    nlinarith [γ.2.1 0]
  · have := h (degenerate 0)
    rw [hd1] at this
    nlinarith
  · rw [h]
    have : γ.1 0 ≤ 1 := by linarith [γ.2.1 1, mixedStrategy_fin_two_one γ]
    nlinarith
  · rw [hq]
    ring_nf
    exact le_rfl

/-! ### Claims of p. 36: strictly competitive mixed extensions -/

/-- In the mixed extension of a finite two-player game, every security level
`min_y U₁(x, y)` is attained (at a pure strategy of player 2). -/
theorem mixedExt_min_attained₁ {T : Fin 2 → Type*} [∀ i, Fintype (T i)] [Nonempty (T 1)]
    (N : NormalForm (Fin 2) T) (k : Fin 2) (x : Δ₁ T) :
    ∃ y₀ : Δ₂ T, ∀ y : Δ₂ T, pay2 N k x y₀ ≤ pay2 N k x y := by
  classical
  have hsum : ∀ y : Δ₂ T, pay2 N k x y =
      ∑ b, y.1 b * N.mixedPayoff (mprof x.1 (pureMixed b)) k := fun y => by
    have := mixedPayoff_update_eq_sum_pure N (mprof x.1 y.1) 1 y.1 k
    simp only [update_mprof_one] at this
    exact this
  obtain ⟨b₀, hb₀⟩ := Finite.exists_min fun b => N.mixedPayoff (mprof x.1 (pureMixed b)) k
  refine ⟨⟨pureMixed b₀, isMixedStrategy_pureMixed b₀⟩, fun y => ?_⟩
  rw [hsum y]
  exact le_mixed_wsum y.2 hb₀

/-- In the mixed extension of a finite two-player game, every level `min_x U₂(x, y)` is
attained (at a pure strategy of player 1). -/
theorem mixedExt_min_attained₂ {T : Fin 2 → Type*} [∀ i, Fintype (T i)] [Nonempty (T 0)]
    (N : NormalForm (Fin 2) T) (k : Fin 2) (y : Δ₂ T) :
    ∃ x₀ : Δ₁ T, ∀ x : Δ₁ T, pay2 N k x₀ y ≤ pay2 N k x y := by
  classical
  have hsum : ∀ x : Δ₁ T, pay2 N k x y =
      ∑ a, x.1 a * N.mixedPayoff (mprof (pureMixed a) y.1) k := fun x => by
    have := mixedPayoff_update_eq_sum_pure N (mprof x.1 y.1) 0 x.1 k
    simp only [update_mprof_zero] at this
    exact this
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min fun a => N.mixedPayoff (mprof (pureMixed a) y.1) k
  refine ⟨⟨pureMixed a₀, isMixedStrategy_pureMixed a₀⟩, fun x => ?_⟩
  rw [hsum x]
  exact le_mixed_wsum x.2 ha₀

/-- **Claim** (O&R, §3.1.2, p. 36). Proposition 22.2 can be used to find the mixed strategy Nash
equilibria of games whose mixed extensions are strictly competitive: if the mixed extension of a
finite two-player game is strictly competitive (Definition 21.1) and has a Nash equilibrium,
its Nash equilibria are exactly the pairs of maxminimizers (for the expected payoffs
`U₁`, `U₂`). -/
theorem claim_3_1_m {T : Fin 2 → Type*} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
    (N : NormalForm (Fin 2) T)
    (hsc : (StrategicGame.ofPayoff (mixedExt N)).IsStrictlyCompetitive) {xs : Δ₁ T} {ys : Δ₂ T}
    (hne : (StrategicGame.ofPayoff (mixedExt N)).IsNashEquilibrium
      (prof2 (B := ![Δ₁ T, Δ₂ T]) xs ys)) (x : Δ₁ T) (y : Δ₂ T) :
    (StrategicGame.ofPayoff (mixedExt N)).IsNashEquilibrium (prof2 (B := ![Δ₁ T, Δ₂ T]) x y) ↔
      IsMaxminimizer₁ (mixedExt N) x ∧ IsMaxminimizer₂ (mixedExt N) y := by
  classical
  have hv := StrategicGame.ofPayoff_isPayoffRep (mixedExt N)
  obtain ⟨e1, e2, e3⟩ := claim_2_5_e_wlog hsc hv
    (fun x => mixedExt_min_attained₁ N 0 x) (fun y => mixedExt_min_attained₂ N 1 y)
  have hz := isZeroSum2_zeroSumOf ((mixedExt N).payoff 0)
  have hne' := (e3 _).mp hne
  rw [e3, e1 x, e2 y]
  constructor
  · exact fun h => proposition_22_2_a hz h
  · rintro ⟨hx, hy⟩
    have hb := proposition_22_2_b hz hne'
    exact proposition_22_2_c hz (hb.2.2.2.2.1.trans hb.2.2.2.2.2.symm) hx hy

/-- **Claim** (O&R, §3.1.2, p. 36), the zero-sum instance of `claim_3_1_m`: the mixed extension
of a finite zero-sum two-player game with nonempty action sets is strictly competitive and has
a Nash equilibrium, so its mixed strategy Nash equilibria are exactly the pairs of
maxminimizers of the mixed extension. -/
theorem claim_3_1_m_zeroSum {T : Fin 2 → Type*} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
    (N : NormalForm (Fin 2) T) (hz : IsZeroSum2 N) :
    (StrategicGame.ofPayoff (mixedExt N)).IsStrictlyCompetitive ∧
      (∃ xs ys, (StrategicGame.ofPayoff (mixedExt N)).IsNashEquilibrium
        (prof2 (B := ![Δ₁ T, Δ₂ T]) xs ys)) ∧
      ∀ (x : Δ₁ T) (y : Δ₂ T), IsMixedNE N (prof2 (B := fun i => MixedStrategy (T i)) x y) ↔
        IsMaxminimizer₁ (mixedExt N) x ∧ IsMaxminimizer₂ (mixedExt N) y := by
  classical
  have hsc : (StrategicGame.ofPayoff (mixedExt N)).IsStrictlyCompetitive :=
    StrategicGame.isStrictlyCompetitive_of_isPayoffRep
      (StrategicGame.ofPayoff_isPayoffRep (mixedExt N)) (isZeroSum2_mixedExt hz)
  obtain ⟨σ, hσ⟩ := proposition_8_D_2 N
  have hσe : σ = mprof (σ 0) (σ 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hσe] at hσ
  have hne := (isMixedNash_iff_mixedExt N ⟨σ 0, hσ.1 0⟩ ⟨σ 1, hσ.1 1⟩).mp hσ
  refine ⟨hsc, ⟨_, _, hne⟩, fun x y => ?_⟩
  rw [isMixedNE_prof2_iff_mixedExt]
  exact claim_3_1_m N hsc hne x y

/-- Player 1's payoffs in the game of claim 3.1 (n): `u₁(a₁) = 2`, `u₁(a₂) = 3/2`, `u₁(a₃) = 0`
for the three outcomes chosen by player 1 (player 2's choice is irrelevant). -/
noncomputable def scMixU₁ : Fin 3 → Fin 3 → ℝ := fun a _ => ![2, 3 / 2, 0] a

/-- Player 2's payoffs in the game of claim 3.1 (n): `u₂(a₁) = 0`, `u₂(a₂) = 3/2`,
`u₂(a₃) = 2`. -/
noncomputable def scMixU₂ : Fin 3 → Fin 3 → ℝ := fun a _ => ![0, 3 / 2, 2] a

/-- The game of claim 3.1 (n): three outcomes `a₁ ≻₁ a₂ ≻₁ a₃`, `a₃ ≻₂ a₂ ≻₂ a₁`. -/
noncomputable def scMixPayoff : NormalForm (Fin 2) fun _ => Fin 3 := payoffTable scMixU₁ scMixU₂

/-- The lottery `½ a₁ + ½ a₃` as a mixed strategy of player 1. -/
noncomputable def halfOneThree : MixedStrategy (Fin 3) :=
  ⟨![1 / 2, 0, 1 / 2], fun s => by fin_cases s <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- **Claim** (O&R, §3.1.2, p. 36). A strictly competitive game need not have a strictly
competitive mixed extension: with three outcomes, `a₁ ≻₁ a₂ ≻₁ a₃` and `a₃ ≻₂ a₂ ≻₂ a₁` (so the
game is strictly competitive), both players may strictly prefer `a₂` to the lottery
`½ a₁ + ½ a₃` (vNM payoffs `(2, 3/2, 0)` and `(0, 3/2, 2)`), so the mixed extension is not
strictly competitive. -/
theorem claim_3_1_n :
    (StrategicGame.ofPayoff scMixPayoff).IsStrictlyCompetitive ∧
      (∀ i, expectedPayoff scMixPayoff (prof2 (B := fun _ => MixedStrategy (Fin 3))
          halfOneThree (degenerate 0)) i <
        expectedPayoff scMixPayoff (fun _ => degenerate 1) i) ∧
      ¬(mixedExtGame scMixPayoff).IsStrictlyCompetitive := by
  have hL : ∀ i, expectedPayoff scMixPayoff (prof2 (B := fun _ => MixedStrategy (Fin 3))
      halfOneThree (degenerate 0)) i = 1 := by
    intro i
    fin_cases i
    · simp [scMixPayoff, expectedPayoff_payoffTable, Fin.sum_univ_three, scMixU₁, halfOneThree,
        degenerate, pureMixed]
    · simp [scMixPayoff, expectedPayoff_payoffTable, Fin.sum_univ_three, scMixU₂, halfOneThree,
        degenerate, pureMixed]
  have hD : ∀ i, expectedPayoff scMixPayoff (fun _ => degenerate 1) i = 3 / 2 := by
    intro i
    fin_cases i
    · simp [scMixPayoff, expectedPayoff_payoffTable, scMixU₁, degenerate, pureMixed]
    · simp [scMixPayoff, expectedPayoff_payoffTable, scMixU₂, degenerate, pureMixed]
  have hlt : ∀ i, expectedPayoff scMixPayoff (prof2 (B := fun _ => MixedStrategy (Fin 3))
      halfOneThree (degenerate 0)) i < expectedPayoff scMixPayoff (fun _ => degenerate 1) i :=
    fun i => by rw [hL, hD]; norm_num
  refine ⟨fun a b => ?_, hlt, fun h => ?_⟩
  · change scMixU₁ (b 0) (b 1) ≤ scMixU₁ (a 0) (a 1) ↔ scMixU₂ (a 0) (a 1) ≤ scMixU₂ (b 0) (b 1)
    simp only [scMixU₁, scMixU₂]
    generalize a 0 = x
    generalize b 0 = y
    fin_cases x <;> fin_cases y <;> norm_num
  · have h0 := (h (fun _ => degenerate 1) (prof2 (B := fun _ => MixedStrategy (Fin 3))
      halfOneThree (degenerate 0))).mp (hlt 0).le
    exact absurd h0 (not_le.mpr (hlt 1))

/-! ### Exercise 36.1: Guessing right -/

/-- Player 1's payoff in Guessing right: `1` (paid by player 2) if both choose the same number
in `{1, …, K}` (here `Fin K`), `0` otherwise. -/
def guessU (K : ℕ) : Fin K → Fin K → ℝ := fun a b => if a = b then 1 else 0

/-- **Exercise 36.1** (O&R, p. 36), the game: `A₁ = A₂ = {1, …, K}`, `u₁(a) = 1` if `a₁ = a₂`
and `0` otherwise, `u₂ = -u₁`. -/
def guessingRight (K : ℕ) : NormalForm (Fin 2) fun _ => Fin K :=
  payoffTable (guessU K) fun a b => -guessU K a b

/-- The uniform mixed strategy on `{1, …, K}`. -/
noncomputable def uniformGuess (K : ℕ) [NeZero K] : MixedStrategy (Fin K) :=
  ⟨uniformMixed (Fin K), isMixedStrategy_uniformMixed (Fin K)⟩

/-- Under the uniform strategy each number has probability `1/K`. -/
theorem uniformGuess_apply (K : ℕ) [NeZero K] (a : Fin K) : (uniformGuess K).1 a = 1 / K := by
  simp [uniformGuess, uniformMixed]

/-- **Exercise 36.1** (O&R, p. 36). Guessing right is strictly competitive (it is zero-sum). -/
theorem exercise_36_1_strictlyCompetitive (K : ℕ) :
    (StrategicGame.ofPayoff (guessingRight K)).IsStrictlyCompetitive :=
  StrategicGame.isStrictlyCompetitive_of_isPayoffRep
    (StrategicGame.ofPayoff_isPayoffRep (guessingRight K)) fun a => by
      simp [guessingRight, payoffTable]

/-- The uniform strategies guarantee the value `1/K` in Guessing right. -/
theorem guessingRight_guarantee (K : ℕ) [NeZero K] :
    (∀ b, 1 / (K : ℝ) ≤ ∑ a, (uniformGuess K).1 a * guessU K a b) ∧
      ∀ a, ∑ b, (uniformGuess K).1 b * guessU K a b ≤ 1 / (K : ℝ) := by
  refine ⟨fun b => ?_, fun a => ?_⟩ <;>
    simp [uniformGuess_apply, guessU, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **Exercise 36.1** (O&R, p. 36). Guessing right with `K ≥ 1` numbers has a unique mixed
strategy Nash equilibrium: each player chooses every number with probability `1/K`. -/
theorem exercise_36_1 (K : ℕ) [NeZero K] (α : MixedProfile fun _ : Fin 2 => Fin K) :
    IsMixedNE (guessingRight K) α ↔ ∀ i a, (α i).1 a = 1 / K := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  obtain ⟨hps, hqs⟩ := guessingRight_guarantee K
  rw [guessingRight, isMixedNE_payoffTable_zeroSum_iff _ _ (fun _ _ => rfl) _ _ hps hqs,
    Fin.forall_fin_two]
  simp only [guessU, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hsumK : ∑ _a : Fin K, (1 / (K : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ]
  constructor
  · rintro ⟨g1, g2⟩
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have hs := (α 0).2.2
      rw [← hsumK] at hs
      exact ((Finset.sum_eq_sum_iff_of_le fun b _ => g1 b).mp hs.symm a
        (Finset.mem_univ a)).symm
    · have hs := (α 1).2.2
      rw [← hsumK] at hs
      exact (Finset.sum_eq_sum_iff_of_le fun b _ => g2 b).mp hs a (Finset.mem_univ a)
  · rintro ⟨g1, g2⟩
    exact ⟨fun b => (g1 b).ge, fun a => (g2 a).le⟩

/-- **Exercise 36.1** (O&R, p. 36). In every mixed strategy Nash equilibrium of Guessing right
player 1's expected payoff (the value of the game) is `1/K`. -/
theorem exercise_36_1_value (K : ℕ) [NeZero K] {α : MixedProfile fun _ : Fin 2 => Fin K}
    (h : IsMixedNE (guessingRight K) α) : expectedPayoff (guessingRight K) α 0 = 1 / K := by
  obtain ⟨hps, hqs⟩ := guessingRight_guarantee K
  exact expectedPayoff_of_isMixedNE_zeroSum _ _ (fun _ _ => rfl) _ _ hps hqs h

/-! ### Matching Pennies (§3.2.1, p. 38) -/

/-- Player 1's expected payoff in Matching Pennies, `(2x - 1)(2y - 1)` with `x`, `y` the
probabilities of Head. -/
theorem matchingPennies_pay2 (x : Δ₁ fun _ : Fin 2 => Fin 2) (y : Δ₂ fun _ : Fin 2 => Fin 2) :
    pay2 matchingPenniesPayoff 0 x y = (2 * x.1 0 - 1) * (2 * y.1 0 - 1) := by
  have hx := mixedStrategy_fin_two_one ⟨x.1, x.2⟩
  have hy := mixedStrategy_fin_two_one ⟨y.1, y.2⟩
  simp only at hx hy
  simp only [pay2, mixedPayoff_fin_two, Fin.sum_univ_two]
  change x.1 0 * y.1 0 * matchingPenniesU₁ 0 0 + x.1 0 * y.1 1 * matchingPenniesU₁ 0 1 +
    (x.1 1 * y.1 0 * matchingPenniesU₁ 1 0 + x.1 1 * y.1 1 * matchingPenniesU₁ 1 1) = _
  simp only [matchingPenniesU₁, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hx, hy]
  ring

/-- **Claim** (O&R, §3.2.1, p. 38, mjo). In a strictly competitive game an equilibrium mixed
strategy may strictly maximize the payoff a player can guarantee, as in Matching Pennies: the
unique mixed strategy Nash equilibrium is `((1/2, 1/2), (1/2, 1/2))`; in the mixed extension the
security level of player 1's mixed strategy `x` is `-|2x(H) - 1|`, so `(1/2, 1/2)` (security
level `0`) is the unique maxminimizer and every other mixed strategy guarantees strictly less. -/
theorem claim_3_2_b :
    (∀ α : MixedProfile fun _ : Fin 2 => Fin 2,
      IsMixedNE matchingPenniesPayoff α ↔ (α 0).1 0 = 1 / 2 ∧ (α 1).1 0 = 1 / 2) ∧
    (∀ x : Δ₁ fun _ : Fin 2 => Fin 2, securityLevel₁ (mixedExt matchingPenniesPayoff) x =
      ((-|2 * x.1 0 - 1| : ℝ) : EReal)) ∧
    (∀ x : Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt matchingPenniesPayoff) x ↔ x.1 0 = 1 / 2) ∧
    ∀ x x' : Δ₁ fun _ : Fin 2 => Fin 2, x'.1 0 = 1 / 2 → x.1 0 ≠ 1 / 2 →
      securityLevel₁ (mixedExt matchingPenniesPayoff) x <
        securityLevel₁ (mixedExt matchingPenniesPayoff) x' := by
  -- the security levels
  have hsec : ∀ x : Δ₁ fun _ : Fin 2 => Fin 2, securityLevel₁ (mixedExt matchingPenniesPayoff) x =
      ((-|2 * x.1 0 - 1| : ℝ) : EReal) := by
    intro x
    refine eInf_eq_of_isLeast ⟨?_, ?_⟩
    · rcases le_or_gt (1 / 2) (x.1 0) with hx | hx
      · refine ⟨⟨(mix2 0 le_rfl zero_le_one).1, (mix2 0 le_rfl zero_le_one).2⟩, ?_⟩
        simp only [game2_payoff_zero, mixedExt]
        rw [matchingPennies_pay2, abs_of_nonneg (by linarith)]
        simp only [mix2_apply_zero]
        ring
      · refine ⟨⟨(mix2 1 zero_le_one le_rfl).1, (mix2 1 zero_le_one le_rfl).2⟩, ?_⟩
        simp only [game2_payoff_zero, mixedExt]
        rw [matchingPennies_pay2, abs_of_neg (by linarith)]
        simp only [mix2_apply_zero]
        ring
    · rintro _ ⟨y, rfl⟩
      change -|2 * x.1 0 - 1| ≤ pay2 matchingPenniesPayoff 0 x y
      rw [matchingPennies_pay2 x y]
      have hy0 := y.2.1 0
      have hy1 : y.1 0 ≤ 1 := by linarith [y.2.1 1, mixedStrategy_fin_two_one ⟨y.1, y.2⟩]
      rcases le_or_gt 0 (2 * x.1 0 - 1) with hx | hx
      · rw [abs_of_nonneg hx]
        nlinarith
      · rw [abs_of_neg hx]
        nlinarith
  have hmax : ∀ x : Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt matchingPenniesPayoff) x ↔ x.1 0 = 1 / 2 := by
    intro x
    have hhalf := (mix2 (1 / 2) (by norm_num) (by norm_num)).2
    constructor
    · intro h
      have := h ⟨_, hhalf⟩
      rw [hsec, hsec, EReal.coe_le_coe_iff] at this
      have h0 : (⟨_, hhalf⟩ : Δ₁ fun _ : Fin 2 => Fin 2).1 0 = 1 / 2 := rfl
      have h4 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
      rw [h0, h4, abs_zero, neg_zero] at this
      have := abs_nonneg (2 * x.1 0 - 1)
      have h2 : |2 * x.1 0 - 1| = 0 := by linarith
      rw [abs_eq_zero] at h2
      linarith
    · intro h x'
      rw [hsec x', hsec x, EReal.coe_le_coe_iff, h]
      norm_num
  refine ⟨fun α => ?_, hsec, hmax, fun x x' hx' hx => ?_⟩
  · have hhalf : ∀ b, (0 : ℝ) ≤ ∑ a, (mix2 (1 / 2) (by norm_num) (by norm_num)).1 a *
        matchingPenniesU₁ a b := fun b => by
      fin_cases b <;> simp [Fin.sum_univ_two, mix2, matchingPenniesU₁] <;> norm_num
    have hhalf' : ∀ a, ∑ b, (mix2 (1 / 2) (by norm_num) (by norm_num)).1 b *
        matchingPenniesU₁ a b ≤ 0 := fun a => by
      fin_cases a <;> simp [Fin.sum_univ_two, mix2, matchingPenniesU₁] <;> norm_num
    rw [matchingPenniesPayoff, isMixedNE_payoffTable_zeroSum_iff _ _
      (fun a b => by fin_cases a <;> fin_cases b <;> simp [matchingPenniesU₁, matchingPenniesU₂])
      _ _ hhalf hhalf']
    simp only [Fin.forall_fin_two, Fin.sum_univ_two, matchingPenniesU₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mixedStrategy_fin_two_one (α 0), mixedStrategy_fin_two_one (α 1)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      norm_num
  · rw [hsec, hsec, EReal.coe_lt_coe_iff, hx']
    norm_num
    exact fun h => hx (by linarith)

/-! ### Predictive content of the beliefs interpretation (§3.2.5, p. 44) -/

/-- The game in which every payoff is `0`. -/
def zeroTable : NormalForm (Fin 2) fun _ => Fin 2 := payoffTable (fun _ _ => 0) fun _ _ => 0

/-- **Claim** (O&R, §3.2.5, p. 44). Under the beliefs interpretation the predictive content of an
equilibrium is small: the best responses to the equilibrium beliefs include every action in the
support of a player's equilibrium strategy (`lemma_33_2`) and may include actions outside it.
In the game with all payoffs `0`, `(e(a₁), e(a₂))` is a mixed strategy Nash equilibrium and
player 1's action `b₁ ∉ supp e(a₁)` is a best response. -/
theorem claim_3_2_j :
    IsMixedNE zeroTable (fun _ => degenerate 0) ∧
      (1 : Fin 2) ∉ mixedSupport ((fun _ : Fin 2 => degenerate (0 : Fin 2)) 0).1 ∧
      degenerate 1 ∈ (mixedExtGame zeroTable).bestResponse 0 (others (fun _ => degenerate 0) 0)
      := by
  refine ⟨?_, by simp [pureMixed], ?_⟩
  · rw [zeroTable, isMixedNE_payoffTable_iff]
    simp
  · rw [mem_bestResponse_mixedExtGame_iff]
    intro γ
    simp [zeroTable, expectedPayoff_payoffTable]

/-! ### Exercise 36.3: a minimax theorem for `x·y` -/

/-- **Exercise 36.3** (O&R, p. 36), with nonempty sets (the book omits nonemptiness, see
`exercise_36_3_printed_false`). For nonempty compact convex subsets `X` and `Y` of `ℝᵏ` there
exist `x* ∈ X` and `y* ∈ Y` with `x*·y ≤ x*·y* ≤ x·y*` for all `x ∈ X` and `y ∈ Y`. Proof by the
book's first route: the strategic game in which player 1 chooses `x ∈ X` with payoff `-x·y` and
player 2 chooses `y ∈ Y` with payoff `x·y` satisfies the hypotheses of Proposition 20.3 (each
payoff is continuous and linear, hence quasi-concave, in the player's own action; MWG
Proposition 8.D.3 form), and a Nash equilibrium `(x*, y*)` is the required pair. -/
theorem exercise_36_3 {k : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin k))} (hXne : X.Nonempty)
    (hYne : Y.Nonempty) (hXc : IsCompact X) (hYc : IsCompact Y) (hXv : Convex ℝ X)
    (hYv : Convex ℝ Y) :
    ∃ xs ∈ X, ∃ ys ∈ Y, ∀ x ∈ X, ∀ y ∈ Y,
      inner ℝ xs y ≤ inner ℝ xs ys ∧ inner ℝ xs ys ≤ inner ℝ x ys := by
  let u : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin k)) → ℝ :=
    ![fun s => -inner ℝ (s 0) (s 1), fun s => inner ℝ (s 0) (s 1)]
  have hcont : Continuous fun s : Fin 2 → EuclideanSpace ℝ (Fin k) => inner ℝ (s 0) (s 1) :=
    (continuous_apply 0).inner (continuous_apply 1)
  obtain ⟨s, hs, hne⟩ := nash_exists_of_quasiconcave (u := u) (S := ![X, Y])
    (Fin.forall_fin_two.mpr ⟨hXne, hYne⟩) (Fin.forall_fin_two.mpr ⟨hXc, hYc⟩)
    (Fin.forall_fin_two.mpr ⟨hXv, hYv⟩)
    (Fin.forall_fin_two.mpr ⟨hcont.neg.continuousOn, hcont.continuousOn⟩)
    (Fin.forall_fin_two.mpr ⟨fun s _ => ConcaveOn.quasiconcaveOn ⟨hXv, fun x _ y _ a b _ _ _ =>
      le_of_eq (by simp [u, inner_add_left, real_inner_smul_left]; ring)⟩,
      fun s _ => ConcaveOn.quasiconcaveOn ⟨hYv, fun x _ y _ a b _ _ _ =>
      le_of_eq (by simp [u, inner_add_right, real_inner_smul_right])⟩⟩)
  refine ⟨s 0, hs 0 (Set.mem_univ _), s 1, hs 1 (Set.mem_univ _), fun x hx y hy => ⟨?_, ?_⟩⟩
  · have := hne 1 y hy
    simpa [u] using this
  · have := hne 0 x hx
    simpa [u] using this

/-- **Exercise 36.3 as printed is false** (O&R, p. 36): without nonemptiness the conclusion
fails, since the empty set is compact and convex. -/
theorem exercise_36_3_printed_false :
    ¬∀ X Y : Set (EuclideanSpace ℝ (Fin 1)), IsCompact X → IsCompact Y → Convex ℝ X →
      Convex ℝ Y → ∃ xs ∈ X, ∃ ys ∈ Y, ∀ x ∈ X, ∀ y ∈ Y,
        inner ℝ xs y ≤ inner ℝ xs ys ∧ inner ℝ xs ys ≤ inner ℝ x ys := by
  intro h
  obtain ⟨xs, hxs, -⟩ := h ∅ ∅ isCompact_empty isCompact_empty convex_empty convex_empty
  exact hxs

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 36.2: Air strike

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, Exercise 36.2 (p. 36).

Army A attacks one of three targets with values `v₁ > v₂ > v₃ > 0` (here `v 0 > v 1 > v 2 > 0`),
army B defends one; A's payoff is the value of the attacked target if it is undefended and `0`
otherwise, B's payoff is the negative (`airStrike v`, strictly competitive:
`exercise_36_2_strictlyCompetitive`). The book prints no answer. With
`θ = v₁v₂/(v₁ + v₂)` there are three regimes:

* `v₃ < θ` (`exercise_36_2_a`): the unique equilibrium has A attacking targets 1 and 2 with
  probabilities `(v₂, v₁)/(v₁ + v₂)` and B defending them with probabilities
  `(v₁, v₂)/(v₁ + v₂)`; target 3 is neither attacked nor defended. The value is `θ`.
* `v₃ > θ` (`exercise_36_2_b`): the unique equilibrium has A attacking target `k` with
  probability proportional to `1/vₖ` and B defending it with probability `1 - V/vₖ`, where
  `V = 2/(1/v₁ + 1/v₂ + 1/v₃)` is the value.
* `v₃ = θ` (`exercise_36_2_c`): B's equilibrium strategy is unique, `(v₁, v₂, 0)/(v₁ + v₂)`, and
  A's equilibrium strategies are all `p` with `p₁v₁ = p₂v₂ ≥ p₃v₃` (a segment). The value is `θ`.

The proofs use the guarantee form of Proposition 22.2 for the mixed extension
(`isMixedNE_payoffTable_zeroSum_iff`): `(p, q)` is an equilibrium iff `p` guarantees A the
value against every defended target and `q` holds A to the value against every attacked target.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

/-- A's payoff in the air strike game: `vᵢ` if target `i` is attacked and target `j ≠ i` is
defended, `0` if the attacked target is defended. -/
def airStrikeU (v : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 0 else v i

/-- **Exercise 36.2** (O&R, p. 36), the game: player 1 (army A) chooses the target attacked,
player 2 (army B) the target defended; A's payoff is the expected damage, B's its negative. -/
def airStrike (v : Fin 3 → ℝ) : NormalForm (Fin 2) fun _ => Fin 3 :=
  payoffTable (airStrikeU v) fun i j => -airStrikeU v i j

/-- **Exercise 36.2** (O&R, p. 36). The air strike game is strictly competitive. -/
theorem exercise_36_2_strictlyCompetitive (v : Fin 3 → ℝ) :
    (StrategicGame.ofPayoff (airStrike v)).IsStrictlyCompetitive :=
  StrategicGame.isStrictlyCompetitive_of_isPayoffRep
    (StrategicGame.ofPayoff_isPayoffRep (airStrike v)) fun a => by
      simp [airStrike, payoffTable]

/-- A's expected damage from `p` when B defends target `b`: `Σ_a pₐvₐ - p_b v_b`. -/
theorem airStrike_col (v p : Fin 3 → ℝ) (b : Fin 3) :
    ∑ a, p a * airStrikeU v a b = p 0 * v 0 + p 1 * v 1 + p 2 * v 2 - p b * v b := by
  fin_cases b <;> simp [Fin.sum_univ_three, airStrikeU] <;> ring

/-- A's expected damage from attacking target `a` when B defends with `q`: `vₐ(1 - qₐ)`. -/
theorem airStrike_row (v : Fin 3 → ℝ) (q : MixedStrategy (Fin 3)) (a : Fin 3) :
    ∑ b, q.1 b * airStrikeU v a b = v a * (1 - q.1 a) := by
  have hq := q.2.2
  rw [Fin.sum_univ_three] at hq
  fin_cases a
  · simp [Fin.sum_univ_three, airStrikeU]
    linear_combination (v 0) * hq
  · simp [Fin.sum_univ_three, airStrikeU]
    linear_combination (v 1) * hq
  · simp [Fin.sum_univ_three, airStrikeU]
    linear_combination (v 2) * hq

/-- Guarantee form of the equilibrium condition in the air strike game: given strategies `p*`,
`q*` guaranteeing `V`, `(p, q)` is a mixed strategy Nash equilibrium iff A's damage from `p` is
at least `V` whichever target is defended and A's damage from every target against `q` is at
most `V`. -/
theorem airStrike_isMixedNE_iff (v : Fin 3 → ℝ) {V : ℝ} (ps qs : MixedStrategy (Fin 3))
    (hps : ∀ b, V ≤ ps.1 0 * v 0 + ps.1 1 * v 1 + ps.1 2 * v 2 - ps.1 b * v b)
    (hqs : ∀ a, v a * (1 - qs.1 a) ≤ V) (α : MixedProfile fun _ : Fin 2 => Fin 3) :
    IsMixedNE (airStrike v) α ↔
      (∀ b, V ≤ (α 0).1 0 * v 0 + (α 0).1 1 * v 1 + (α 0).1 2 * v 2 - (α 0).1 b * v b) ∧
        ∀ a, v a * (1 - (α 1).1 a) ≤ V := by
  rw [airStrike, isMixedNE_payoffTable_zeroSum_iff _ _ (fun _ _ => rfl) ps qs
    (fun b => (airStrike_col v ps.1 b).symm ▸ hps b)
    (fun a => (airStrike_row v qs a).symm ▸ hqs a)]
  simp only [airStrike_col, airStrike_row]

/-- In every mixed strategy Nash equilibrium of the air strike game A's expected damage is the
value `V` guaranteed by `p*`, `q*`. -/
theorem airStrike_value (v : Fin 3 → ℝ) {V : ℝ} (ps qs : MixedStrategy (Fin 3))
    (hps : ∀ b, V ≤ ps.1 0 * v 0 + ps.1 1 * v 1 + ps.1 2 * v 2 - ps.1 b * v b)
    (hqs : ∀ a, v a * (1 - qs.1 a) ≤ V) {α : MixedProfile fun _ : Fin 2 => Fin 3}
    (h : IsMixedNE (airStrike v) α) : expectedPayoff (airStrike v) α 0 = V :=
  expectedPayoff_of_isMixedNE_zeroSum _ _ (fun _ _ => rfl) ps qs
    (fun b => (airStrike_col v ps.1 b).symm ▸ hps b)
    (fun a => (airStrike_row v qs a).symm ▸ hqs a) h

/-! ### The arithmetic of the three regimes -/

/-- B's side when `v₃ ≤ θ` (`θ (v₁ + v₂) = v₁v₂`): `q` holds A to at most `θ` on every target
iff `q = (v₁, v₂, 0)/(v₁ + v₂)`. -/
theorem airStrike_low_q {v0 v1 v2 t q0 q1 q2 : ℝ} (h0 : 0 < v0) (h1 : 0 < v1)
    (ht : t * (v0 + v1) = v0 * v1) (hv2 : v2 ≤ t) (hq2 : 0 ≤ q2) (hq : q0 + q1 + q2 = 1) :
    (v0 * (1 - q0) ≤ t ∧ v1 * (1 - q1) ≤ t ∧ v2 * (1 - q2) ≤ t) ↔
      q0 = v0 / (v0 + v1) ∧ q1 = v1 / (v0 + v1) ∧ q2 = 0 := by
  have hs : 0 < v0 + v1 := by linarith
  rw [eq_div_iff hs.ne', eq_div_iff hs.ne']
  constructor
  · rintro ⟨a0, a1, -⟩
    have b0 : v0 ≤ q0 * (v0 + v1) := by nlinarith [mul_le_mul_of_nonneg_right a0 hs.le]
    have b1 : v1 ≤ q1 * (v0 + v1) := by nlinarith [mul_le_mul_of_nonneg_right a1 hs.le]
    have c : 1 ≤ q0 + q1 := by nlinarith
    have e2 : q2 = 0 := by linarith
    have e1 : q1 = 1 - q0 := by linarith
    rw [e1] at b1
    exact ⟨by linarith, by rw [e1]; linarith, e2⟩
  · rintro ⟨e0, e1, e2⟩
    have k0 : (v0 * (1 - q0) - t) * (v0 + v1) = 0 := by linear_combination (-v0) * e0 - ht
    have k1 : (v1 * (1 - q1) - t) * (v0 + v1) = 0 := by linear_combination (-v1) * e1 - ht
    have k0' := (mul_eq_zero.mp k0).resolve_right hs.ne'
    have k1' := (mul_eq_zero.mp k1).resolve_right hs.ne'
    refine ⟨by linarith, by linarith, ?_⟩
    rw [e2]
    linarith

/-- A's side when `v₃ < θ`: `p` guarantees A at least `θ` whichever target is defended iff
`p = (v₂, v₁, 0)/(v₁ + v₂)`. -/
theorem airStrike_low_p {v0 v1 v2 t p0 p1 p2 : ℝ} (h0 : 0 < v0) (h1 : 0 < v1)
    (ht : t * (v0 + v1) = v0 * v1) (hv2 : v2 < t) (hp2 : 0 ≤ p2) (hp : p0 + p1 + p2 = 1) :
    (t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p0 * v0 ∧ t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p1 * v1 ∧
        t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p2 * v2) ↔
      p0 = v1 / (v0 + v1) ∧ p1 = v0 / (v0 + v1) ∧ p2 = 0 := by
  have hs : 0 < v0 + v1 := by linarith
  have htpos : 0 < t := by nlinarith [mul_pos h0 h1]
  rw [eq_div_iff hs.ne', eq_div_iff hs.ne']
  constructor
  · rintro ⟨B0, B1, -⟩
    have k : 0 ≤ p2 * ((v0 + v1) * (v2 - t)) := by
      have hpv : (p0 + p1 + p2) * (v0 * v1) = v0 * v1 := by rw [hp, one_mul]
      have hpt : p2 * (t * (v0 + v1)) = p2 * (v0 * v1) := by rw [ht]
      nlinarith [mul_le_mul_of_nonneg_left B0 h0.le, mul_le_mul_of_nonneg_left B1 h1.le]
    have e2 : p2 = 0 := by
      rcases hp2.eq_or_lt with h | h
      · exact h.symm
      · have := mul_neg_of_pos_of_neg h (mul_neg_of_pos_of_neg hs (by linarith : v2 - t < 0))
        linarith
    rw [e2] at B0 B1 hp
    have c0 : v1 ≤ p0 * (v0 + v1) := by nlinarith [mul_le_mul_of_nonneg_right B1 hs.le]
    have c1 : v0 ≤ p1 * (v0 + v1) := by nlinarith [mul_le_mul_of_nonneg_right B0 hs.le]
    have e1 : p1 = 1 - p0 := by linarith
    rw [e1] at c1
    exact ⟨by linarith, by rw [e1]; linarith, e2⟩
  · rintro ⟨e0, e1, e2⟩
    have k0 : (p0 * v0 - t) * (v0 + v1) = 0 := by linear_combination v0 * e0 - ht
    have k1 : (p1 * v1 - t) * (v0 + v1) = 0 := by linear_combination v1 * e1 - ht
    have k0' := (mul_eq_zero.mp k0).resolve_right hs.ne'
    have k1' := (mul_eq_zero.mp k1).resolve_right hs.ne'
    rw [e2]
    refine ⟨by linarith, by linarith, by linarith⟩

/-- A's side when `v₃ = θ`: `p` guarantees A at least `θ` whichever target is defended iff
`p₁v₁ = p₂v₂ ≥ p₃v₃`. -/
theorem airStrike_mid_p {v0 v1 v2 t p0 p1 p2 : ℝ} (h0 : 0 < v0) (h1 : 0 < v1)
    (ht : t * (v0 + v1) = v0 * v1) (hv2 : v2 = t) (hp : p0 + p1 + p2 = 1) :
    (t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p0 * v0 ∧ t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p1 * v1 ∧
        t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p2 * v2) ↔
      p0 * v0 = p1 * v1 ∧ p2 * v2 ≤ p0 * v0 := by
  have hs : 0 < v0 + v1 := by linarith
  constructor
  · rintro ⟨B0, B1, B2⟩
    have hsum : v0 * (p1 * v1 + p2 * v2 - t) + v1 * (p0 * v0 + p2 * v2 - t) = 0 := by
      linear_combination (v0 * v1) * hp + (p2 * (v0 + v1)) * hv2 - (1 - p2) * ht
    have r0 : 0 ≤ p1 * v1 + p2 * v2 - t := by linarith
    have r1 : 0 ≤ p0 * v0 + p2 * v2 - t := by linarith
    have z0 : p1 * v1 + p2 * v2 - t = 0 := by
      nlinarith [mul_nonneg h0.le r0, mul_nonneg h1.le r1]
    have z1 : p0 * v0 + p2 * v2 - t = 0 := by
      nlinarith [mul_nonneg h0.le r0, mul_nonneg h1.le r1]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨e, f⟩
    have k : (p0 * v0 + p2 * v2 - t) * (v0 + v1) = 0 := by
      linear_combination v0 * e + (v0 * v1) * hp + (p2 * (v0 + v1)) * hv2 - (1 - p2) * ht
    have k' := (mul_eq_zero.mp k).resolve_right hs.ne'
    refine ⟨by linarith, by linarith, by linarith⟩

/-- B's side when `v₃ ≥ θ`, with `wₖ = 1/vₖ` and `V(w₁ + w₂ + w₃) = 2`: `q` holds A to at most
`V` on every target iff `qₖ = 1 - Vwₖ` for every `k`. -/
theorem airStrike_high_q {v0 v1 v2 w0 w1 w2 V q0 q1 q2 : ℝ} (h0 : 0 < v0) (h1 : 0 < v1)
    (h2 : 0 < v2) (hw0 : w0 * v0 = 1) (hw1 : w1 * v1 = 1) (hw2 : w2 * v2 = 1)
    (hV : V * (w0 + w1 + w2) = 2) (hq : q0 + q1 + q2 = 1) :
    (v0 * (1 - q0) ≤ V ∧ v1 * (1 - q1) ≤ V ∧ v2 * (1 - q2) ≤ V) ↔
      q0 = 1 - V * w0 ∧ q1 = 1 - V * w1 ∧ q2 = 1 - V * w2 := by
  have hw0p : 0 < w0 := by nlinarith
  have hw1p : 0 < w1 := by nlinarith
  have hw2p : 0 < w2 := by nlinarith
  constructor
  · rintro ⟨a0, a1, a2⟩
    have b0 : 1 - q0 ≤ V * w0 := by
      have m := mul_le_mul_of_nonneg_left a0 hw0p.le
      have e : w0 * (v0 * (1 - q0)) = 1 - q0 := by linear_combination (1 - q0) * hw0
      linarith
    have b1 : 1 - q1 ≤ V * w1 := by
      have m := mul_le_mul_of_nonneg_left a1 hw1p.le
      have e : w1 * (v1 * (1 - q1)) = 1 - q1 := by linear_combination (1 - q1) * hw1
      linarith
    have b2 : 1 - q2 ≤ V * w2 := by
      have m := mul_le_mul_of_nonneg_left a2 hw2p.le
      have e : w2 * (v2 * (1 - q2)) = 1 - q2 := by linear_combination (1 - q2) * hw2
      linarith
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨e0, e1, e2⟩
    rw [e0, e1, e2]
    refine ⟨le_of_eq ?_, le_of_eq ?_, le_of_eq ?_⟩
    · linear_combination V * hw0
    · linear_combination V * hw1
    · linear_combination V * hw2

/-- A's side when `v₃ > θ`, with `wₖ = 1/vₖ`, `H = w₁ + w₂ + w₃`, `VH = 2` and `Vwₖ < 1`: `p`
guarantees A at least `V` whichever target is defended iff `pₖ = wₖ/H` for every `k`. -/
theorem airStrike_high_p {v0 v1 v2 w0 w1 w2 V p0 p1 p2 : ℝ} (h0 : 0 < v0) (h1 : 0 < v1)
    (h2 : 0 < v2) (hw0 : w0 * v0 = 1) (hw1 : w1 * v1 = 1) (hw2 : w2 * v2 = 1)
    (hV : V * (w0 + w1 + w2) = 2) (hl0 : V * w0 < 1) (hl1 : V * w1 < 1) (hl2 : V * w2 < 1)
    (hp : p0 + p1 + p2 = 1) :
    (V ≤ p0 * v0 + p1 * v1 + p2 * v2 - p0 * v0 ∧ V ≤ p0 * v0 + p1 * v1 + p2 * v2 - p1 * v1 ∧
        V ≤ p0 * v0 + p1 * v1 + p2 * v2 - p2 * v2) ↔
      p0 = w0 / (w0 + w1 + w2) ∧ p1 = w1 / (w0 + w1 + w2) ∧ p2 = w2 / (w0 + w1 + w2) := by
  have hw0p : 0 < w0 := by nlinarith
  have hw1p : 0 < w1 := by nlinarith
  have hw2p : 0 < w2 := by nlinarith
  have hH : 0 < w0 + w1 + w2 := by linarith
  rw [eq_div_iff hH.ne', eq_div_iff hH.ne', eq_div_iff hH.ne']
  set S := p0 * v0 + p1 * v1 + p2 * v2 with hS
  constructor
  · rintro ⟨B0, B1, B2⟩
    have hsum : (1 - V * w0) * (S - p0 * v0 - V) + (1 - V * w1) * (S - p1 * v1 - V) +
        (1 - V * w2) * (S - p2 * v2 - V) = 0 := by
      linear_combination (V * p0) * hw0 + (V * p1) * hw1 + (V * p2) * hw2 + V * hp +
        (V - S) * hV + hS
    have m0 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - V * w0) (by linarith : 0 ≤ S - p0 * v0 - V)
    have m1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - V * w1) (by linarith : 0 ≤ S - p1 * v1 - V)
    have m2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - V * w2) (by linarith : 0 ≤ S - p2 * v2 - V)
    have z0 := (mul_eq_zero.mp (by linarith : (1 - V * w0) * (S - p0 * v0 - V) = 0)).resolve_left
      (by linarith)
    have z1 := (mul_eq_zero.mp (by linarith : (1 - V * w1) * (S - p1 * v1 - V) = 0)).resolve_left
      (by linarith)
    have z2 := (mul_eq_zero.mp (by linarith : (1 - V * w2) * (S - p2 * v2 - V) = 0)).resolve_left
      (by linarith)
    -- each `pₖvₖ` equals `c = S - V`, so `pₖ = c wₖ` and `c H = 1`
    have f0 : p0 = (S - V) * w0 := by linear_combination (-p0) * hw0 - w0 * z0
    have f1 : p1 = (S - V) * w1 := by linear_combination (-p1) * hw1 - w1 * z1
    have f2 : p2 = (S - V) * w2 := by linear_combination (-p2) * hw2 - w2 * z2
    have hc : (S - V) * (w0 + w1 + w2) = 1 := by linear_combination f0.symm + f1.symm + f2.symm + hp
    refine ⟨?_, ?_, ?_⟩
    · rw [f0]; linear_combination w0 * hc
    · rw [f1]; linear_combination w1 * hc
    · rw [f2]; linear_combination w2 * hc
  · rintro ⟨e0, e1, e2⟩
    -- `pₖvₖ = 1/H` for every `k`, so each bound is `2/H = V`
    have g0 : p0 * v0 * (w0 + w1 + w2) = 1 := by linear_combination v0 * e0 + hw0
    have g1 : p1 * v1 * (w0 + w1 + w2) = 1 := by linear_combination v1 * e1 + hw1
    have g2 : p2 * v2 * (w0 + w1 + w2) = 1 := by linear_combination v2 * e2 + hw2
    have k0 : (S - p0 * v0 - V) * (w0 + w1 + w2) = 0 := by
      rw [hS]; linear_combination g1 + g2 - hV
    have k1 : (S - p1 * v1 - V) * (w0 + w1 + w2) = 0 := by
      rw [hS]; linear_combination g0 + g2 - hV
    have k2 : (S - p2 * v2 - V) * (w0 + w1 + w2) = 0 := by
      rw [hS]; linear_combination g0 + g1 - hV
    have k0' := (mul_eq_zero.mp k0).resolve_right hH.ne'
    have k1' := (mul_eq_zero.mp k1).resolve_right hH.ne'
    have k2' := (mul_eq_zero.mp k2).resolve_right hH.ne'
    refine ⟨by linarith, by linarith, by linarith⟩

/-! ### The equilibria -/

/-- `θ = v₁v₂/(v₁ + v₂)`, the threshold for `v₃` and the value of the game when `v₃ ≤ θ`. -/
noncomputable def airStrikeTheta (v : Fin 3 → ℝ) : ℝ := v 0 * v 1 / (v 0 + v 1)

/-- `H = 1/v₁ + 1/v₂ + 1/v₃`. -/
noncomputable def airStrikeH (v : Fin 3 → ℝ) : ℝ := 1 / v 0 + 1 / v 1 + 1 / v 2

/-- `V = 2/H`, the value of the game when `v₃ ≥ θ`. -/
noncomputable def airStrikeValue (v : Fin 3 → ℝ) : ℝ := 2 / airStrikeH v

/-- A's equilibrium strategy when `v₃ < θ`: `(v₂, v₁, 0)/(v₁ + v₂)`. -/
noncomputable def airStrikeLowA (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 1 / (v 0 + v 1), v 0 / (v 0 + v 1), 0]

/-- B's equilibrium strategy when `v₃ ≤ θ`: `(v₁, v₂, 0)/(v₁ + v₂)`. -/
noncomputable def airStrikeLowB (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0 / (v 0 + v 1), v 1 / (v 0 + v 1), 0]

/-- A's equilibrium strategy when `v₃ > θ`: `pₖ = (1/vₖ)/H`. -/
noncomputable def airStrikeHighA (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun k => 1 / v k / airStrikeH v

/-- B's equilibrium strategy when `v₃ > θ`: `qₖ = 1 - V/vₖ`. -/
noncomputable def airStrikeHighB (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => 1 - airStrikeValue v / v k

/-- A statement about all three targets is a statement about each. -/
theorem forall_fin_three_iff {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩

/-- Two vectors indexed by the three targets are equal iff their entries are. -/
theorem fin_three_funext_iff {f g : Fin 3 → ℝ} : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 :=
  ⟨fun h => by simp [h], fun ⟨h0, h1, h2⟩ => funext fun i => by fin_cases i <;> assumption⟩

/-- The probabilities of a mixed strategy on three targets add up to one. -/
theorem mixedStrategy_fin_three_sum (σ : MixedStrategy (Fin 3)) : σ.1 0 + σ.1 1 + σ.1 2 = 1 := by
  have := σ.2.2
  rwa [Fin.sum_univ_three] at this

/-- The threshold `θ` satisfies `θ (v₁ + v₂) = v₁v₂`. -/
theorem airStrikeTheta_mul {v : Fin 3 → ℝ} (h0 : 0 < v 0) (h1 : 0 < v 1) :
    airStrikeTheta v * (v 0 + v 1) = v 0 * v 1 := by
  have hs : v 0 + v 1 ≠ 0 := by linarith
  rw [airStrikeTheta, div_mul_cancel₀ _ hs]

/-- `(v₁, v₂, 0)/(v₁ + v₂)` is a mixed strategy. -/
theorem isMixedStrategy_airStrikeLowB {v : Fin 3 → ℝ} (h0 : 0 < v 0) (h1 : 0 < v 1) :
    IsMixedStrategy (airStrikeLowB v) := by
  have hs : 0 < v 0 + v 1 := by linarith
  refine ⟨fun k => ?_, ?_⟩
  · revert k
    exact forall_fin_three_iff.mpr ⟨div_nonneg h0.le hs.le, div_nonneg h1.le hs.le, le_rfl⟩
  · simp only [airStrikeLowB, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_zero]
    field_simp

/-- `(v₂, v₁, 0)/(v₁ + v₂)` is a mixed strategy. -/
theorem isMixedStrategy_airStrikeLowA {v : Fin 3 → ℝ} (h0 : 0 < v 0) (h1 : 0 < v 1) :
    IsMixedStrategy (airStrikeLowA v) := by
  have hs : 0 < v 0 + v 1 := by linarith
  refine ⟨fun k => ?_, ?_⟩
  · revert k
    exact forall_fin_three_iff.mpr ⟨div_nonneg h1.le hs.le, div_nonneg h0.le hs.le, le_rfl⟩
  · simp only [airStrikeLowA, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_zero]
    field_simp
    ring

/-- **Exercise 36.2** (O&R, p. 36), regime `v₃ < θ = v₁v₂/(v₁ + v₂)`. The air strike game has a
unique mixed strategy Nash equilibrium: A attacks targets 1 and 2 with probabilities
`(v₂, v₁)/(v₁ + v₂)`, B defends them with probabilities `(v₁, v₂)/(v₁ + v₂)`, and target 3 is
neither attacked nor defended. -/
theorem exercise_36_2_a {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1) (h01 : v 1 < v 0)
    (hθ : v 2 < airStrikeTheta v) (α : MixedProfile fun _ : Fin 2 => Fin 3) :
    IsMixedNE (airStrike v) α ↔ (α 0).1 = airStrikeLowA v ∧ (α 1).1 = airStrikeLowB v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have ht := airStrikeTheta_mul h0 h1
  have hA := isMixedStrategy_airStrikeLowA h0 h1
  have hB := isMixedStrategy_airStrikeLowB h0 h1
  have hps : ∀ b, airStrikeTheta v ≤ airStrikeLowA v 0 * v 0 + airStrikeLowA v 1 * v 1 +
      airStrikeLowA v 2 * v 2 - airStrikeLowA v b * v b :=
    forall_fin_three_iff.mpr ((airStrike_low_p h0 h1 ht hθ (hA.1 2)
    (mixedStrategy_fin_three_sum ⟨_, hA⟩)).mpr (by simp [airStrikeLowA]))
  have hqs : ∀ a, v a * (1 - airStrikeLowB v a) ≤ airStrikeTheta v :=
    forall_fin_three_iff.mpr ((airStrike_low_q h0 h1 ht hθ.le (hB.1 2)
    (mixedStrategy_fin_three_sum ⟨_, hB⟩)).mpr (by simp [airStrikeLowB]))
  rw [airStrike_isMixedNE_iff v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs α, forall_fin_three_iff,
    forall_fin_three_iff, airStrike_low_p h0 h1 ht hθ ((α 0).2.1 2)
    (mixedStrategy_fin_three_sum (α 0)), airStrike_low_q h0 h1 ht hθ.le ((α 1).2.1 2)
    (mixedStrategy_fin_three_sum (α 1)), fin_three_funext_iff, fin_three_funext_iff]
  simp [airStrikeLowA, airStrikeLowB]

/-- **Exercise 36.2** (O&R, p. 36), regime `v₃ < θ`: the value of the game is `θ`. -/
theorem exercise_36_2_a_value {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1)
    (h01 : v 1 < v 0) (hθ : v 2 < airStrikeTheta v) {α : MixedProfile fun _ : Fin 2 => Fin 3}
    (h : IsMixedNE (airStrike v) α) : expectedPayoff (airStrike v) α 0 = airStrikeTheta v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have ht := airStrikeTheta_mul h0 h1
  have hA := isMixedStrategy_airStrikeLowA h0 h1
  have hB := isMixedStrategy_airStrikeLowB h0 h1
  have hps : ∀ b, airStrikeTheta v ≤ airStrikeLowA v 0 * v 0 + airStrikeLowA v 1 * v 1 +
      airStrikeLowA v 2 * v 2 - airStrikeLowA v b * v b :=
    forall_fin_three_iff.mpr ((airStrike_low_p h0 h1 ht hθ (hA.1 2)
      (mixedStrategy_fin_three_sum ⟨_, hA⟩)).mpr (by simp [airStrikeLowA]))
  have hqs : ∀ a, v a * (1 - airStrikeLowB v a) ≤ airStrikeTheta v :=
    forall_fin_three_iff.mpr ((airStrike_low_q h0 h1 ht hθ.le (hB.1 2)
      (mixedStrategy_fin_three_sum ⟨_, hB⟩)).mpr (by simp [airStrikeLowB]))
  exact airStrike_value v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs h

/-- **Exercise 36.2** (O&R, p. 36), boundary regime `v₃ = θ`. B's equilibrium strategy is
unique, `(v₁, v₂, 0)/(v₁ + v₂)`, while A's equilibrium strategies are exactly the `p` with
`p₁v₁ = p₂v₂ ≥ p₃v₃`. -/
theorem exercise_36_2_c {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1) (h01 : v 1 < v 0)
    (hθ : v 2 = airStrikeTheta v) (α : MixedProfile fun _ : Fin 2 => Fin 3) :
    IsMixedNE (airStrike v) α ↔
      ((α 0).1 0 * v 0 = (α 0).1 1 * v 1 ∧ (α 0).1 2 * v 2 ≤ (α 0).1 0 * v 0) ∧
        (α 1).1 = airStrikeLowB v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have hs : 0 < v 0 + v 1 := by linarith
  have ht := airStrikeTheta_mul h0 h1
  have hA := isMixedStrategy_airStrikeLowA h0 h1
  have hB := isMixedStrategy_airStrikeLowB h0 h1
  have hps : ∀ b, airStrikeTheta v ≤ airStrikeLowA v 0 * v 0 + airStrikeLowA v 1 * v 1 +
      airStrikeLowA v 2 * v 2 - airStrikeLowA v b * v b :=
    forall_fin_three_iff.mpr ((airStrike_mid_p h0 h1 ht hθ
    (mixedStrategy_fin_three_sum ⟨_, hA⟩)).mpr ⟨by
      change v 1 / (v 0 + v 1) * v 0 = v 0 / (v 0 + v 1) * v 1
      ring, by
      change 0 * v 2 ≤ v 1 / (v 0 + v 1) * v 0
      rw [zero_mul]
      positivity⟩)
  have hqs : ∀ a, v a * (1 - airStrikeLowB v a) ≤ airStrikeTheta v :=
    forall_fin_three_iff.mpr ((airStrike_low_q h0 h1 ht hθ.le (hB.1 2)
    (mixedStrategy_fin_three_sum ⟨_, hB⟩)).mpr (by simp [airStrikeLowB]))
  rw [airStrike_isMixedNE_iff v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs α, forall_fin_three_iff,
    forall_fin_three_iff, airStrike_mid_p h0 h1 ht hθ (mixedStrategy_fin_three_sum (α 0)),
    airStrike_low_q h0 h1 ht hθ.le ((α 1).2.1 2) (mixedStrategy_fin_three_sum (α 1)),
    fin_three_funext_iff]
  simp [airStrikeLowB]

/-- **Exercise 36.2** (O&R, p. 36), boundary regime `v₃ = θ`: the value of the game is `θ`. -/
theorem exercise_36_2_c_value {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1)
    (h01 : v 1 < v 0) (hθ : v 2 = airStrikeTheta v) {α : MixedProfile fun _ : Fin 2 => Fin 3}
    (h : IsMixedNE (airStrike v) α) : expectedPayoff (airStrike v) α 0 = airStrikeTheta v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have hs : 0 < v 0 + v 1 := by linarith
  have ht := airStrikeTheta_mul h0 h1
  have hA := isMixedStrategy_airStrikeLowA h0 h1
  have hB := isMixedStrategy_airStrikeLowB h0 h1
  have hps : ∀ b, airStrikeTheta v ≤ airStrikeLowA v 0 * v 0 + airStrikeLowA v 1 * v 1 +
      airStrikeLowA v 2 * v 2 - airStrikeLowA v b * v b :=
    forall_fin_three_iff.mpr ((airStrike_mid_p h0 h1 ht hθ
      (mixedStrategy_fin_three_sum ⟨_, hA⟩)).mpr ⟨by
        change v 1 / (v 0 + v 1) * v 0 = v 0 / (v 0 + v 1) * v 1
        ring, by
        change 0 * v 2 ≤ v 1 / (v 0 + v 1) * v 0
        rw [zero_mul]
        positivity⟩)
  have hqs : ∀ a, v a * (1 - airStrikeLowB v a) ≤ airStrikeTheta v :=
    forall_fin_three_iff.mpr ((airStrike_low_q h0 h1 ht hθ.le (hB.1 2)
      (mixedStrategy_fin_three_sum ⟨_, hB⟩)).mpr (by simp [airStrikeLowB]))
  exact airStrike_value v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs h

/-- When `θ < v₃`, the value `V = 2/(1/v₁ + 1/v₂ + 1/v₃)` lies strictly below every target
value. -/
theorem airStrikeValue_lt {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1) (h01 : v 1 < v 0)
    (hθ : airStrikeTheta v < v 2) :
    airStrikeValue v < v 0 ∧ airStrikeValue v < v 1 ∧ airStrikeValue v < v 2 := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have hs : 0 < v 0 + v 1 := by linarith
  have hH : 0 < airStrikeH v := by rw [airStrikeH]; positivity
  have key : v 0 * v 1 < v 2 * (v 0 + v 1) := (div_lt_iff₀ hs).mp hθ
  have e : v 2 * airStrikeH v * (v 0 * v 1) = v 2 * (v 0 + v 1) + v 0 * v 1 := by
    rw [airStrikeH]
    field_simp
    ring
  have h2H : 2 < v 2 * airStrikeH v := by nlinarith [mul_pos h0 h1]
  have hV2 : airStrikeValue v < v 2 := by
    rw [airStrikeValue, div_lt_iff₀ hH]
    exact h2H
  exact ⟨by linarith, by linarith, hV2⟩

/-- The setup of the regime `v₃ > θ`: `(1/vₖ)/H` and `1 - V/vₖ` are mixed strategies, and they
guarantee the value `V` to A and to B. -/
theorem airStrike_high_guarantee {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1)
    (h01 : v 1 < v 0) (hθ : airStrikeTheta v < v 2) :
    IsMixedStrategy (airStrikeHighA v) ∧ IsMixedStrategy (airStrikeHighB v) ∧
      (∀ b, airStrikeValue v ≤ airStrikeHighA v 0 * v 0 + airStrikeHighA v 1 * v 1 +
        airStrikeHighA v 2 * v 2 - airStrikeHighA v b * v b) ∧
      ∀ a, v a * (1 - airStrikeHighB v a) ≤ airStrikeValue v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have hH : 0 < airStrikeH v := by rw [airStrikeH]; positivity
  obtain ⟨hV0, hV1, hV2⟩ := airStrikeValue_lt h2 h12 h01 hθ
  have hw0 : 1 / v 0 * v 0 = 1 := one_div_mul_cancel h0.ne'
  have hw1 : 1 / v 1 * v 1 = 1 := one_div_mul_cancel h1.ne'
  have hw2 : 1 / v 2 * v 2 = 1 := one_div_mul_cancel h2.ne'
  have hV : airStrikeValue v * (1 / v 0 + 1 / v 1 + 1 / v 2) = 2 :=
    div_mul_cancel₀ (2 : ℝ) hH.ne'
  have hl0 : airStrikeValue v * (1 / v 0) < 1 := by rw [mul_one_div, div_lt_one h0]; exact hV0
  have hl1 : airStrikeValue v * (1 / v 1) < 1 := by rw [mul_one_div, div_lt_one h1]; exact hV1
  have hl2 : airStrikeValue v * (1 / v 2) < 1 := by rw [mul_one_div, div_lt_one h2]; exact hV2
  have hpos : ∀ k, 0 < v k := forall_fin_three_iff.mpr ⟨h0, h1, h2⟩
  have hA : IsMixedStrategy (airStrikeHighA v) := by
    refine ⟨fun k => div_nonneg (div_nonneg zero_le_one (hpos k).le) hH.le, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [airStrikeHighA]
    rw [← add_div, ← add_div]
    exact div_self hH.ne'
  have hB : IsMixedStrategy (airStrikeHighB v) := by
    refine ⟨forall_fin_three_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · exact sub_nonneg.mpr ((div_le_one h0).mpr hV0.le)
    · exact sub_nonneg.mpr ((div_le_one h1).mpr hV1.le)
    · exact sub_nonneg.mpr ((div_le_one h2).mpr hV2.le)
    · rw [Fin.sum_univ_three]
      simp only [airStrikeHighB]
      rw [← mul_one_div (airStrikeValue v) (v 0), ← mul_one_div (airStrikeValue v) (v 1),
        ← mul_one_div (airStrikeValue v) (v 2)]
      linear_combination (-1 : ℝ) * hV
  have hps : ∀ b, airStrikeValue v ≤ airStrikeHighA v 0 * v 0 + airStrikeHighA v 1 * v 1 +
      airStrikeHighA v 2 * v 2 - airStrikeHighA v b * v b :=
    forall_fin_three_iff.mpr ((airStrike_high_p h0 h1 h2 hw0 hw1 hw2 hV hl0 hl1 hl2
      (mixedStrategy_fin_three_sum ⟨_, hA⟩)).mpr ⟨rfl, rfl, rfl⟩)
  have hqs : ∀ a, v a * (1 - airStrikeHighB v a) ≤ airStrikeValue v :=
    forall_fin_three_iff.mpr ((airStrike_high_q h0 h1 h2 hw0 hw1 hw2 hV
      (mixedStrategy_fin_three_sum ⟨_, hB⟩)).mpr
        (by simp [airStrikeHighB, div_eq_mul_inv]))
  exact ⟨hA, hB, hps, hqs⟩

/-- **Exercise 36.2** (O&R, p. 36), regime `v₃ > θ`. The air strike game has a unique mixed
strategy Nash equilibrium: A attacks target `k` with probability `(1/vₖ)/H`
(`H = 1/v₁ + 1/v₂ + 1/v₃`) and B defends it with probability `1 - V/vₖ`, `V = 2/H`. -/
theorem exercise_36_2_b {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1) (h01 : v 1 < v 0)
    (hθ : airStrikeTheta v < v 2) (α : MixedProfile fun _ : Fin 2 => Fin 3) :
    IsMixedNE (airStrike v) α ↔ (α 0).1 = airStrikeHighA v ∧ (α 1).1 = airStrikeHighB v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have hH : 0 < airStrikeH v := by rw [airStrikeH]; positivity
  obtain ⟨hV0, hV1, hV2⟩ := airStrikeValue_lt h2 h12 h01 hθ
  have hw0 : 1 / v 0 * v 0 = 1 := one_div_mul_cancel h0.ne'
  have hw1 : 1 / v 1 * v 1 = 1 := one_div_mul_cancel h1.ne'
  have hw2 : 1 / v 2 * v 2 = 1 := one_div_mul_cancel h2.ne'
  have hV : airStrikeValue v * (1 / v 0 + 1 / v 1 + 1 / v 2) = 2 :=
    div_mul_cancel₀ (2 : ℝ) hH.ne'
  have hl0 : airStrikeValue v * (1 / v 0) < 1 := by rw [mul_one_div, div_lt_one h0]; exact hV0
  have hl1 : airStrikeValue v * (1 / v 1) < 1 := by rw [mul_one_div, div_lt_one h1]; exact hV1
  have hl2 : airStrikeValue v * (1 / v 2) < 1 := by rw [mul_one_div, div_lt_one h2]; exact hV2
  obtain ⟨hA, hB, hps, hqs⟩ := airStrike_high_guarantee h2 h12 h01 hθ
  rw [airStrike_isMixedNE_iff v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs α, forall_fin_three_iff,
    forall_fin_three_iff, airStrike_high_p h0 h1 h2 hw0 hw1 hw2 hV hl0 hl1 hl2
    (mixedStrategy_fin_three_sum (α 0)), airStrike_high_q h0 h1 h2 hw0 hw1 hw2 hV
    (mixedStrategy_fin_three_sum (α 1)), fin_three_funext_iff, fin_three_funext_iff]
  simp only [airStrikeHighA, airStrikeHighB, airStrikeH, mul_one_div]

/-- **Exercise 36.2** (O&R, p. 36), regime `v₃ > θ`: the value of the game is
`V = 2/(1/v₁ + 1/v₂ + 1/v₃)`. -/
theorem exercise_36_2_b_value {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1)
    (h01 : v 1 < v 0) (hθ : airStrikeTheta v < v 2) {α : MixedProfile fun _ : Fin 2 => Fin 3}
    (h : IsMixedNE (airStrike v) α) : expectedPayoff (airStrike v) α 0 = airStrikeValue v := by
  obtain ⟨hA, hB, hps, hqs⟩ := airStrike_high_guarantee h2 h12 h01 hθ
  exact airStrike_value v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs h

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Correlated equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.3 (pp. 44-48): Definition 45.1,
Propositions 45.3, 46.2 and 47.1, and the claims of pp. 45-47. The examples (Examples 46.1 and
46.3, Exercise 48.1, the claims of pp. 44-45 and 48) are in `CorrelatedExamples.lean`.

* **Information partitions.** Partitions are project 01's `IsPartitionOf` (O&R's partitions,
  §1.7), used literally as in Definition 45.1; a function `f : Ω → X` is measurable for the
  partition `P` (`IsInfoMeasurable P f`) iff it is constant on every cell of `P`.
* **Definition 45.1.** `CorrelatedStructure ι Ω A` is the data `⟨(Ω, π), (𝒫ᵢ), (σᵢ)⟩`: a finite
  set `Ω` of states (`[Fintype Ω]`), a probability vector `π` on `Ω` (`MixedStrategy Ω`, as for
  mixed strategies), a partition `𝒫ᵢ` of `Ω` for each player and a strategy `σᵢ : Ω → Aᵢ` that is
  `𝒫ᵢ`-measurable. `S.IsCE N` is inequality (45.2) for every `𝒫ᵢ`-measurable `τᵢ`. The game
  `N : NormalForm ι A` is arbitrary (any players, any action sets). `IsCEPayoffProfile N v`: `v`
  is the payoff profile of some correlated equilibrium (with `Ω : Type`; correlated equilibria
  can be moved along bijections of the state space, `isCE_comap`, so this loses nothing:
  `isCEPayoffProfile_of_isCE`).
* **Claims of p. 45.** (45.2) is equivalent to optimality of `σᵢ(ω)` given player `i`'s
  information at every state of positive probability (`claim_3_3_d`).
* **Proposition 45.3.** A mixed strategy Nash equilibrium `α` of a finite game gives the
  correlated equilibrium on `Ω = A` with `π(a) = Πⱼ αⱼ(aⱼ)`, `𝒫ᵢ = {{a : aᵢ = bᵢ}}` and
  `σᵢ(a) = aᵢ`, whose marginal distributions are the `αᵢ` (`proposition_45_3`).
* **Proposition 46.2.** A convex combination of correlated equilibrium payoff profiles is a
  correlated equilibrium payoff profile (`proposition_46_2`, via the mixture structure
  `CorrelatedStructure.mixture` on `Σ k, Ωₖ`; any game).
* **Proposition 47.1.** The canonical structure `canonical (S.outcomeDist)` on `Ω' = A`, with
  `π' = σ_*π`, is a correlated equilibrium with the same outcome distribution
  (`proposition_47_1`). The book's proof only defines the structure; the incentive argument is
  supplied here: the outcome distribution of a correlated equilibrium satisfies the *obedience
  constraints* (`obedient_outcomeDist`), and the canonical structure on `μ` is a correlated
  equilibrium iff `μ` is obedient (`isCE_canonical_iff`).
* **Claim of p. 47.** The correlated equilibrium payoff profiles of a finite game are the payoff
  profiles of the obedient distributions on `A` (`claim_3_3_e`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

/-! ### Information partitions (Definition 45.1) -/

/-- A function `f : Ω → X` is *measurable with respect to the partition* `P` of `Ω` if it is
constant on every cell: `f(ω) = f(ω')` whenever `ω, ω' ∈ P` for some `P ∈ 𝒫` (O&R,
Definition 45.1, p. 45). -/
def IsInfoMeasurable {Ω X : Type*} (P : Set (Set Ω)) (f : Ω → X) : Prop :=
  ∀ B ∈ P, ∀ ω ∈ B, ∀ ω' ∈ B, f ω = f ω'

/-- Every state lies in a cell of a partition. -/
theorem partition_exists_mem {Ω : Type*} {P : Set (Set Ω)} (hP : IsPartitionOf P) (ω : Ω) :
    ∃ B ∈ P, ω ∈ B :=
  Set.mem_sUnion.mp (hP.2 ▸ Set.mem_univ ω)

/-- Two cells of a partition that share a state are equal. -/
theorem partition_eq_of_mem {Ω : Type*} {P : Set (Set Ω)} (hP : IsPartitionOf P) {B D : Set Ω}
    (hB : B ∈ P) (hD : D ∈ P) {ω : Ω} (hωB : ω ∈ B) (hωD : ω ∈ D) : B = D := by
  by_contra hne
  exact Set.disjoint_left.mp (hP.1 B hB D hD hne) hωB hωD

/-- A function composed with a measurable function is measurable. -/
theorem IsInfoMeasurable.comp {Ω X Y : Type*} {P : Set (Set Ω)} {f : Ω → X}
    (hf : IsInfoMeasurable P f) (g : X → Y) : IsInfoMeasurable P (g ∘ f) :=
  fun B hB ω hω ω' hω' => congrArg g (hf B hB ω hω ω' hω')

/-! ### Definition 45.1 -/

/-- **Definition 45.1** (O&R, p. 45), the data. A *correlated structure* for a strategic game
`⟨N, (Aᵢ), (uᵢ)⟩` consists of a finite probability space `(Ω, π)` (`π` a probability vector on
the finite set `Ω`), for each player `i` a partition `𝒫ᵢ` of `Ω` (player `i`'s information
partition) and for each player `i` a function `σᵢ : Ω → Aᵢ` (player `i`'s strategy) with
`σᵢ(ω) = σᵢ(ω')` whenever `ω, ω'` lie in the same cell of `𝒫ᵢ`. -/
structure CorrelatedStructure (ι Ω : Type*) [Fintype Ω] (A : ι → Type*) where
  /-- The probability `π` on the finite set of states. -/
  prob : MixedStrategy Ω
  /-- Player `i`'s information partition `𝒫ᵢ`. -/
  info : ι → Set (Set Ω)
  /-- Each `𝒫ᵢ` is a partition of `Ω`. -/
  isPartition : ∀ i, IsPartitionOf (info i)
  /-- Player `i`'s strategy `σᵢ : Ω → Aᵢ`. -/
  strategy : (i : ι) → Ω → A i
  /-- `σᵢ` is constant on every cell of `𝒫ᵢ`. -/
  measurable : ∀ i, IsInfoMeasurable (info i) (strategy i)

namespace CorrelatedStructure

variable {ι Ω : Type*} [Fintype Ω] {A : ι → Type*}

/-- The action profile `σ(ω) = (σⱼ(ω))_{j ∈ N}` in state `ω`. -/
def outcome (S : CorrelatedStructure ι Ω A) (ω : Ω) : Profile A := fun j => S.strategy j ω

/-- Player `i`'s expected payoff `Σ_ω π(ω) uᵢ(σ(ω))` (the left-hand side of (45.2)). -/
noncomputable def payoff (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) (i : ι) : ℝ :=
  ∑ ω, S.prob.1 ω * N.payoff i (S.outcome ω)

variable [DecidableEq ι]

/-- Player `i`'s expected payoff `Σ_ω π(ω) uᵢ(σ₋ᵢ(ω), τᵢ(ω))` when he uses `τᵢ` and the others
use `σ₋ᵢ` (the right-hand side of (45.2)). -/
noncomputable def devPayoff (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) (i : ι)
    (τ : Ω → A i) : ℝ :=
  ∑ ω, S.prob.1 ω * N.payoff i (update (S.outcome ω) i (τ ω))

/-- **Definition 45.1** (O&R, p. 45). A *correlated equilibrium*: for every player `i` and every
strategy `τᵢ : Ω → Aᵢ` of player `i` (a `𝒫ᵢ`-measurable function), inequality (45.2)
`Σ_ω π(ω) uᵢ(σ₋ᵢ(ω), σᵢ(ω)) ≥ Σ_ω π(ω) uᵢ(σ₋ᵢ(ω), τᵢ(ω))` holds. -/
def IsCE (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) : Prop :=
  ∀ i (τ : Ω → A i), IsInfoMeasurable (S.info i) τ → S.devPayoff N i τ ≤ S.payoff N i

/-- `(σ₋ᵢ(ω), σᵢ(ω)) = σ(ω)`. -/
theorem update_outcome_self (S : CorrelatedStructure ι Ω A) (i : ι) (ω : Ω) :
    update (S.outcome ω) i (S.strategy i ω) = S.outcome ω :=
  update_eq_self i (S.outcome ω)

/-- Using `σᵢ` itself gives the equilibrium payoff. -/
theorem devPayoff_self (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) (i : ι) :
    S.devPayoff N i (S.strategy i) = S.payoff N i := by
  simp only [devPayoff, payoff, update_outcome_self]

/-- **Definition 45.1** (O&R, p. 45), inequality (45.2) as printed: for every player `i` and
every `𝒫ᵢ`-measurable `τᵢ`,
`Σ_ω π(ω) uᵢ(σ₋ᵢ(ω), σᵢ(ω)) ≥ Σ_ω π(ω) uᵢ(σ₋ᵢ(ω), τᵢ(ω))`. -/
theorem definition_45_1 (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) :
    S.IsCE N ↔ ∀ i (τ : Ω → A i), IsInfoMeasurable (S.info i) τ →
      ∑ ω, S.prob.1 ω * N.payoff i (update (S.outcome ω) i (τ ω)) ≤
        ∑ ω, S.prob.1 ω * N.payoff i (update (S.outcome ω) i (S.strategy i ω)) := by
  simp only [update_outcome_self]
  rfl

end CorrelatedStructure

/-- A *correlated equilibrium payoff profile* of `N`: the payoff profile
`(Σ_ω π(ω) uᵢ(σ(ω)))_{i ∈ N}` of some correlated equilibrium (O&R, p. 46). -/
def IsCEPayoffProfile {ι : Type*} {A : ι → Type*} [DecidableEq ι] (N : NormalForm ι A)
    (v : ι → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (S : CorrelatedStructure ι Ω A), S.IsCE N ∧ ∀ i, S.payoff N i = v i

namespace CorrelatedStructure

variable {ι Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {A : ι → Type*}

/-! ### Relabelling the states -/

/-- The structure `S` with its states relabelled along a bijection `e : Ω' ≃ Ω`. -/
def comap (S : CorrelatedStructure ι Ω A) (e : Ω' ≃ Ω) : CorrelatedStructure ι Ω' A where
  prob := ⟨fun ω => S.prob.1 (e ω), fun ω => S.prob.2.1 (e ω), by
    rw [e.sum_comp (fun ω => S.prob.1 ω)]
    exact S.prob.2.2⟩
  info i := {B | ∃ C ∈ S.info i, B = e ⁻¹' C}
  isPartition i := by
    refine ⟨?_, Set.eq_univ_of_forall fun ω => ?_⟩
    · rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
      exact ((S.isPartition i).1 C hC D hD fun h => hne (h ▸ rfl)).preimage e
    · obtain ⟨C, hC, hω⟩ := partition_exists_mem (S.isPartition i) (e ω)
      exact Set.mem_sUnion.mpr ⟨e ⁻¹' C, ⟨C, hC, rfl⟩, hω⟩
  strategy i ω := S.strategy i (e ω)
  measurable i := by
    rintro _ ⟨C, hC, rfl⟩ ω hω ω' hω'
    exact S.measurable i C hC _ hω _ hω'

/-- Relabelling the states does not change the payoffs. -/
theorem payoff_comap (S : CorrelatedStructure ι Ω A) (e : Ω' ≃ Ω) (N : NormalForm ι A)
    (i : ι) : (S.comap e).payoff N i = S.payoff N i :=
  e.sum_comp (fun ω => S.prob.1 ω * N.payoff i (S.outcome ω))

/-- Relabelling the states of a correlated equilibrium gives a correlated equilibrium. -/
theorem isCE_comap [DecidableEq ι] {S : CorrelatedStructure ι Ω A} {N : NormalForm ι A}
    (h : S.IsCE N) (e : Ω' ≃ Ω) : (S.comap e).IsCE N := by
  intro i τ hτ
  have hτ' : IsInfoMeasurable (S.info i) (τ ∘ e.symm) := by
    intro C hC ω hω ω' hω'
    refine hτ (e ⁻¹' C) ⟨C, hC, rfl⟩ (e.symm ω) ?_ (e.symm ω') ?_ <;>
      simpa only [Set.mem_preimage, Equiv.apply_symm_apply]
  have hle := h i (τ ∘ e.symm) hτ'
  rw [payoff_comap]
  refine le_of_eq_of_le ?_ hle
  rw [devPayoff, devPayoff, ← e.sum_comp]
  simp only [comp_apply, Equiv.symm_apply_apply]
  rfl

end CorrelatedStructure

/-- Every correlated equilibrium (on any finite set of states) yields a correlated equilibrium
payoff profile (relabel the states by `Fin n`). -/
theorem isCEPayoffProfile_of_isCE {ι Ω : Type*} [Fintype Ω] {A : ι → Type*} [DecidableEq ι]
    {N : NormalForm ι A} {S : CorrelatedStructure ι Ω A} (h : S.IsCE N) :
    IsCEPayoffProfile N (S.payoff N) :=
  ⟨Fin (Fintype.card Ω), inferInstance, S.comap (Fintype.equivFin Ω).symm,
    CorrelatedStructure.isCE_comap h _, fun i => CorrelatedStructure.payoff_comap _ _ N i⟩

/-! ### Optimality given the information (p. 45) -/

open Classical in
/-- **Claim** (O&R, §3.3, p. 45). Inequality (45.2) for player `i` is equivalent to the
requirement that for every state `ω` with `π(ω) > 0` the action `σᵢ(ω)` is optimal given the
other players' strategies and player `i`'s knowledge `Pᵢ(ω)` (the cell `B ∋ ω`): it maximizes
`x ↦ Σ_{ω' ∈ Pᵢ(ω)} π(ω') uᵢ(σ₋ᵢ(ω'), x)`, the expected payoff conditional on `Pᵢ(ω)` times the
positive number `π(Pᵢ(ω))`. -/
theorem claim_3_3_d {ι Ω : Type*} [Fintype Ω] {A : ι → Type*} [DecidableEq ι]
    (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) (i : ι) :
    (∀ τ : Ω → A i, IsInfoMeasurable (S.info i) τ → S.devPayoff N i τ ≤ S.payoff N i) ↔
      ∀ B ∈ S.info i, ∀ ω ∈ B, 0 < S.prob.1 ω → ∀ x : A i,
        ∑ ω' ∈ Finset.univ.filter (· ∈ B), S.prob.1 ω' * N.payoff i (update (S.outcome ω') i x) ≤
          ∑ ω' ∈ Finset.univ.filter (· ∈ B),
            S.prob.1 ω' * N.payoff i (update (S.outcome ω') i (S.strategy i ω)) := by
  have hP := S.isPartition i
  -- on the cell `B ∋ ω`, `(σ₋ᵢ(ω'), σᵢ(ω)) = σ(ω')`
  have hcell : ∀ B ∈ S.info i, ∀ ω ∈ B, ∀ ω' ∈ Finset.univ.filter (· ∈ B),
      update (S.outcome ω') i (S.strategy i ω) = S.outcome ω' := by
    intro B hB ω hω ω' hω'
    rw [S.measurable i B hB ω hω ω' (Finset.mem_filter.mp hω').2]
    exact S.update_outcome_self i ω'
  constructor
  · intro h B hB ω hω _ x
    have hR : ∑ ω' ∈ Finset.univ.filter (· ∈ B),
        S.prob.1 ω' * N.payoff i (update (S.outcome ω') i (S.strategy i ω)) =
          ∑ ω' ∈ Finset.univ.filter (· ∈ B), S.prob.1 ω' * N.payoff i (S.outcome ω') :=
      Finset.sum_congr rfl fun ω' hω' => by rw [hcell B hB ω hω ω' hω']
    rw [hR]
    set τ : Ω → A i := fun ω' => if ω' ∈ B then x else S.strategy i ω' with hτdef
    have hτ : IsInfoMeasurable (S.info i) τ := by
      intro C hC ω₁ h₁ ω₂ h₂
      by_cases hCB : C = B
      · subst hCB
        simp only [hτdef, h₁, h₂, ↓reduceIte]
      · have n₁ : ω₁ ∉ B := fun hm => hCB (partition_eq_of_mem hP hC hB h₁ hm)
        have n₂ : ω₂ ∉ B := fun hm => hCB (partition_eq_of_mem hP hC hB h₂ hm)
        simp only [hτdef, n₁, n₂, ↓reduceIte]
        exact S.measurable i C hC ω₁ h₁ ω₂ h₂
    have hle := h τ hτ
    rw [CorrelatedStructure.devPayoff, CorrelatedStructure.payoff,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)] at hle
    have h1 : ∑ ω' ∈ Finset.univ.filter (· ∈ B),
        S.prob.1 ω' * N.payoff i (update (S.outcome ω') i (τ ω')) =
          ∑ ω' ∈ Finset.univ.filter (· ∈ B),
            S.prob.1 ω' * N.payoff i (update (S.outcome ω') i x) :=
      Finset.sum_congr rfl fun ω' hω' => by
        simp only [hτdef, (Finset.mem_filter.mp hω').2, ↓reduceIte]
    have h2 : ∑ ω' ∈ Finset.univ.filter (fun ω' => ¬ω' ∈ B),
        S.prob.1 ω' * N.payoff i (update (S.outcome ω') i (τ ω')) =
          ∑ ω' ∈ Finset.univ.filter (fun ω' => ¬ω' ∈ B),
            S.prob.1 ω' * N.payoff i (S.outcome ω') :=
      Finset.sum_congr rfl fun ω' hω' => by
        simp only [hτdef, (Finset.mem_filter.mp hω').2, ↓reduceIte, S.update_outcome_self]
    rw [h1, h2] at hle
    linarith
  · intro h τ hτ
    choose c hcP hcmem using partition_exists_mem hP
    have hiff : ∀ ω ω', ω' ∈ c ω ↔ c ω' = c ω := fun ω ω' =>
      ⟨fun hm => partition_eq_of_mem hP (hcP ω') (hcP ω) (hcmem ω') hm,
        fun he => he ▸ hcmem ω'⟩
    rw [← sub_nonneg, CorrelatedStructure.devPayoff, CorrelatedStructure.payoff,
      ← Finset.sum_sub_distrib,
      ← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ.image c)
        (fun ω _ => Finset.mem_image_of_mem c (Finset.mem_univ ω))]
    refine Finset.sum_nonneg fun B hB => ?_
    obtain ⟨ω₁, -, rfl⟩ := Finset.mem_image.mp hB
    have hfilt : Finset.univ.filter (fun ω => c ω = c ω₁) = Finset.univ.filter (· ∈ c ω₁) :=
      Finset.filter_congr fun ω _ => (hiff ω₁ ω).symm
    rw [hfilt]
    by_cases hpos : ∃ ω₀ ∈ c ω₁, 0 < S.prob.1 ω₀
    · obtain ⟨ω₀, hω₀, hπ⟩ := hpos
      have hle := h (c ω₁) (hcP ω₁) ω₀ hω₀ hπ (τ ω₁)
      have hR : ∑ ω' ∈ Finset.univ.filter (· ∈ c ω₁),
          S.prob.1 ω' * N.payoff i (update (S.outcome ω') i (S.strategy i ω₀)) =
            ∑ ω' ∈ Finset.univ.filter (· ∈ c ω₁), S.prob.1 ω' * N.payoff i (S.outcome ω') :=
        Finset.sum_congr rfl fun ω' hω' => by rw [hcell (c ω₁) (hcP ω₁) ω₀ hω₀ ω' hω']
      rw [hR] at hle
      rw [Finset.sum_sub_distrib, sub_nonneg]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun ω' hω' => ?_) hle
      rw [hτ (c ω₁) (hcP ω₁) ω' (Finset.mem_filter.mp hω').2 ω₁ (hcmem ω₁)]
    · simp only [not_exists, not_and, not_lt] at hpos
      refine Finset.sum_nonneg fun ω' hω' => ?_
      have h0 : S.prob.1 ω' = 0 :=
        le_antisymm (hpos ω' (Finset.mem_filter.mp hω').2) (S.prob.2.1 ω')
      simp [h0]

/-! ### Proposition 46.2: convex combinations -/

namespace CorrelatedStructure

variable {ι κ : Type*} [Fintype κ] {Ω : κ → Type*} [∀ k, Fintype (Ω k)] {A : ι → Type*}

/-- The correlated structure of the proof of Proposition 46.2 (O&R, p. 46): the states are the
disjoint union `Ω = ⊔ₖ Ωᵏ` (`Σ k, Ωₖ`), `π(ω) = λₖ πᵏ(ω)` for `ω ∈ Ωᵏ`, `𝒫ᵢ = ∪ₖ 𝒫ᵢᵏ` and
`σᵢ = σᵢᵏ` on `Ωᵏ`. -/
def mixture (lam : MixedStrategy κ) (S : ∀ k, CorrelatedStructure ι (Ω k) A) :
    CorrelatedStructure ι (Σ k, Ω k) A where
  prob := ⟨fun x => lam.1 x.1 * (S x.1).prob.1 x.2,
    fun x => mul_nonneg (lam.2.1 x.1) ((S x.1).prob.2.1 x.2), by
      rw [Fintype.sum_sigma]
      simp only [← Finset.mul_sum, (S _).prob.2.2, mul_one]
      exact lam.2.2⟩
  info i := {B | ∃ k, ∃ C ∈ (S k).info i, B = Sigma.mk k '' C}
  isPartition i := by
    refine ⟨?_, Set.eq_univ_of_forall fun x => ?_⟩
    · rintro _ ⟨k, C, hC, rfl⟩ _ ⟨k', C', hC', rfl⟩ hne
      rw [Set.disjoint_left]
      rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
      obtain rfl := eq_of_heq h2
      have hCC : C ≠ C' := fun h => hne (h ▸ rfl)
      exact Set.disjoint_left.mp (((S _).isPartition i).1 C hC C' hC' hCC) hc hc'
    · obtain ⟨C, hC, hx⟩ := partition_exists_mem ((S x.1).isPartition i) x.2
      exact Set.mem_sUnion.mpr ⟨Sigma.mk x.1 '' C, ⟨x.1, C, hC, rfl⟩, x.2, hx, rfl⟩
  strategy i x := (S x.1).strategy i x.2
  measurable i := by
    rintro _ ⟨k, C, hC, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    exact (S k).measurable i C hC c hc c' hc'

/-- The payoff of the mixture is `Σₖ λₖ uᵏ`. -/
theorem payoff_mixture (lam : MixedStrategy κ) (S : ∀ k, CorrelatedStructure ι (Ω k) A)
    (N : NormalForm ι A) (i : ι) :
    (mixture lam S).payoff N i = ∑ k, lam.1 k * (S k).payoff N i := by
  simp only [payoff, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => ?_
  exact mul_assoc _ _ _

/-- The mixture of correlated equilibria is a correlated equilibrium. -/
theorem isCE_mixture [DecidableEq ι] {N : NormalForm ι A} (lam : MixedStrategy κ)
    {S : ∀ k, CorrelatedStructure ι (Ω k) A} (h : ∀ k, (S k).IsCE N) :
    (mixture lam S).IsCE N := by
  intro i τ hτ
  have hτk : ∀ k, IsInfoMeasurable ((S k).info i) fun ω => τ ⟨k, ω⟩ := by
    intro k C hC ω hω ω' hω'
    exact hτ _ ⟨k, C, hC, rfl⟩ _ ⟨ω, hω, rfl⟩ _ ⟨ω', hω', rfl⟩
  have hdev : (mixture lam S).devPayoff N i τ =
      ∑ k, lam.1 k * (S k).devPayoff N i fun ω => τ ⟨k, ω⟩ := by
    simp only [devPayoff, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => ?_
    exact mul_assoc _ _ _
  rw [hdev, payoff_mixture]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (h k i _ (hτk k)) (lam.2.1 k)

end CorrelatedStructure

/-- **Proposition 46.2** (O&R, p. 46). Let `G = ⟨N, (Aᵢ), (uᵢ)⟩` be a strategic game (arbitrary
players and actions). Any convex combination `Σₖ λₖ uᵏ` (`λ` a probability vector on a finite
index set) of correlated equilibrium payoff profiles `uᵏ` of `G` is a correlated equilibrium
payoff profile of `G`. -/
theorem proposition_46_2 {ι : Type*} {A : ι → Type*} [DecidableEq ι] {N : NormalForm ι A}
    {κ : Type} [Fintype κ] (lam : MixedStrategy κ) (v : κ → ι → ℝ)
    (hv : ∀ k, IsCEPayoffProfile N (v k)) :
    IsCEPayoffProfile N fun i => ∑ k, lam.1 k * v k i := by
  choose Ω hΩ S hS hpay using hv
  refine ⟨Σ k, Ω k, inferInstance, CorrelatedStructure.mixture lam S,
    CorrelatedStructure.isCE_mixture lam hS, fun i => ?_⟩
  rw [CorrelatedStructure.payoff_mixture]
  simp only [hpay]

/-- **Proposition 46.2** (O&R, p. 46), geometric form: the set of correlated equilibrium payoff
profiles of a strategic game is convex. -/
theorem proposition_46_2_convex {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (N : NormalForm ι A) : Convex ℝ {v | IsCEPayoffProfile N v} := by
  intro x hx y hy a b ha hb hab
  have h := proposition_46_2 (N := N)
    ⟨![a, b], fun k => by fin_cases k <;> simpa, by simp [Fin.sum_univ_two, hab]⟩ ![x, y]
    (fun k => by fin_cases k <;> assumption)
  change IsCEPayoffProfile N (a • x + b • y)
  convert h using 1
  funext i
  simp [Fin.sum_univ_two]

/-! ### Finite games: outcome distributions, the canonical structure, obedience -/

variable {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

namespace CorrelatedStructure

variable {Ω : Type*} [Fintype Ω]

/-- The distribution `σ_*π` over outcomes induced by a correlated structure:
`a ↦ π({ω ∈ Ω : σ(ω) = a})` (O&R, p. 47). -/
noncomputable def outcomeDist (S : CorrelatedStructure ι Ω A) : MixedStrategy (Profile A) :=
  ⟨fun a => ∑ ω, if S.outcome ω = a then S.prob.1 ω else 0,
    fun a => Finset.sum_nonneg fun ω _ => by
      split_ifs
      · exact S.prob.2.1 ω
      · exact le_rfl, by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact S.prob.2.2⟩

/-- `σ_*π(a) = π({ω : σ(ω) = a})`. -/
theorem outcomeDist_apply (S : CorrelatedStructure ι Ω A) (a : Profile A) :
    S.outcomeDist.1 a = ∑ ω ∈ Finset.univ.filter (fun ω => S.outcome ω = a), S.prob.1 ω := by
  rw [Finset.sum_filter]
  rfl

/-- Change of variables: `Σ_a σ_*π(a) F(a) = Σ_ω π(ω) F(σ(ω))`. -/
theorem sum_outcomeDist_mul (S : CorrelatedStructure ι Ω A) (F : Profile A → ℝ) :
    ∑ a, S.outcomeDist.1 a * F a = ∑ ω, S.prob.1 ω * F (S.outcome ω) := by
  simp only [outcomeDist, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The payoffs of a correlated structure depend only on its outcome distribution. -/
theorem payoff_eq_sum_outcomeDist (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A)
    (i : ι) : S.payoff N i = ∑ a, S.outcomeDist.1 a * N.payoff i a :=
  (S.sum_outcomeDist_mul (N.payoff i)).symm

/-- Player `i`'s marginal distribution `bᵢ ↦ π({ω : σᵢ(ω) = bᵢ})` (the distribution on `Aᵢ`
induced by `σᵢ`, O&R, p. 45). -/
noncomputable def marginal (S : CorrelatedStructure ι Ω A) (i : ι) (b : A i) : ℝ :=
  ∑ ω, if S.strategy i ω = b then S.prob.1 ω else 0

end CorrelatedStructure

/-- The canonical correlated structure on `Ω = A` (O&R, Propositions 45.3 and 47.1): the
probability `μ` on outcomes, player `i`'s partition `{{a ∈ A : aᵢ = bᵢ} : bᵢ ∈ Aᵢ}` (he is told
his own component) and `σᵢ(a) = aᵢ`. -/
def canonical (μ : MixedStrategy (Profile A)) : CorrelatedStructure ι (Profile A) A where
  prob := μ
  info i := Set.range fun b : A i => {a : Profile A | a i = b}
  isPartition i := by
    refine ⟨?_, Set.eq_univ_of_forall fun a => Set.mem_sUnion.mpr ⟨_, ⟨a i, rfl⟩, rfl⟩⟩
    rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ hne
    rw [Set.disjoint_left]
    intro a (ha : a i = b) (ha' : a i = b')
    exact hne (by rw [← ha, ← ha'])
  strategy i a := a i
  measurable i := by
    rintro _ ⟨b, rfl⟩ x (hx : x i = b) y (hy : y i = b)
    exact hx.trans hy.symm

omit [∀ i, DecidableEq (A i)] in
@[simp] theorem canonical_prob (μ : MixedStrategy (Profile A)) : (canonical μ).prob = μ := rfl

omit [∀ i, DecidableEq (A i)] in
@[simp] theorem canonical_outcome (μ : MixedStrategy (Profile A)) (a : Profile A) :
    (canonical μ).outcome a = a := rfl

/-- The canonical structure on `μ` induces the outcome distribution `μ`. -/
theorem outcomeDist_canonical (μ : MixedStrategy (Profile A)) :
    (canonical μ).outcomeDist = μ := by
  refine Subtype.ext (funext fun a => ?_)
  change (∑ ω, if ω = a then μ.1 ω else 0) = μ.1 a
  simp

/-- The *obedience constraints* on a distribution `μ` over outcomes: for every player `i` and
actions `bᵢ, cᵢ`, `Σ_{a : aᵢ = bᵢ} μ(a) uᵢ(a₋ᵢ, cᵢ) ≤ Σ_{a : aᵢ = bᵢ} μ(a) uᵢ(a)`: a player
told to play `bᵢ` does not gain by playing `cᵢ` instead (the standard form of correlated
equilibrium on `Ω = A`; not printed in O&R). -/
def IsObedient (N : NormalForm ι A) (μ : MixedStrategy (Profile A)) : Prop :=
  ∀ i (b c : A i),
    ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b), μ.1 a * N.payoff i (update a i c) ≤
      ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b), μ.1 a * N.payoff i a

/-- The canonical structure on `μ` is a correlated equilibrium iff `μ` satisfies the obedience
constraints. -/
theorem isCE_canonical_iff (N : NormalForm ι A) (μ : MixedStrategy (Profile A)) :
    (canonical μ).IsCE N ↔ IsObedient N μ := by
  constructor
  · intro h i b c
    set τ : Profile A → A i := fun a => if a i = b then c else a i with hτdef
    have hτ : IsInfoMeasurable ((canonical μ).info i) τ := by
      rintro _ ⟨b', rfl⟩ x (hx : x i = b') y (hy : y i = b')
      simp only [hτdef, hx, hy]
    have hle := h i τ hτ
    simp only [CorrelatedStructure.devPayoff, CorrelatedStructure.payoff, canonical_outcome]
      at hle
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Profile A => a i = b),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Profile A => a i = b)] at hle
    have h1 : ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b),
        (canonical μ).prob.1 a * N.payoff i (update a i (τ a)) =
          ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b),
            μ.1 a * N.payoff i (update a i c) :=
      Finset.sum_congr rfl fun a ha => by
        simp only [hτdef, (Finset.mem_filter.mp ha).2, ↓reduceIte]
        rfl
    have h2 : ∑ a ∈ Finset.univ.filter (fun a : Profile A => ¬a i = b),
        (canonical μ).prob.1 a * N.payoff i (update a i (τ a)) =
          ∑ a ∈ Finset.univ.filter (fun a : Profile A => ¬a i = b),
            (canonical μ).prob.1 a * N.payoff i a :=
      Finset.sum_congr rfl fun a ha => by
        simp only [hτdef, (Finset.mem_filter.mp ha).2, ↓reduceIte, update_eq_self]
    rw [h1, h2] at hle
    simp only [canonical_prob] at hle
    linarith
  · intro h i τ hτ
    simp only [CorrelatedStructure.devPayoff, CorrelatedStructure.payoff, canonical_outcome]
    rw [← Finset.sum_fiberwise Finset.univ (fun a : Profile A => a i),
      ← Finset.sum_fiberwise Finset.univ (fun a : Profile A => a i)]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : ∃ a₀ : Profile A, a₀ i = b
    · obtain ⟨a₀, ha₀⟩ := hb
      refine le_of_eq_of_le (Finset.sum_congr rfl fun a ha => ?_) (h i b (τ a₀))
      rw [hτ _ ⟨b, rfl⟩ a (Finset.mem_filter.mp ha).2 a₀ ha₀]
      rfl
    · simp only [not_exists] at hb
      rw [Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (hb a),
        Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (hb a)]

/-- The outcome distribution of a correlated equilibrium satisfies the obedience constraints:
sum (45.2) for the deviation "play `cᵢ` whenever `σᵢ` says `bᵢ`", which is `𝒫ᵢ`-measurable
because `σᵢ` is. -/
theorem obedient_outcomeDist {Ω : Type*} [Fintype Ω] {N : NormalForm ι A}
    {S : CorrelatedStructure ι Ω A} (h : S.IsCE N) : IsObedient N S.outcomeDist := by
  intro i b c
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [← mul_ite_zero]
  rw [S.sum_outcomeDist_mul, S.sum_outcomeDist_mul]
  set τ : Ω → A i := fun ω => if S.strategy i ω = b then c else S.strategy i ω with hτdef
  have hτ : IsInfoMeasurable (S.info i) τ := by
    intro B hB ω hω ω' hω'
    simp only [hτdef, S.measurable i B hB ω hω ω' hω']
  have hle := h i τ hτ
  have hdev : S.devPayoff N i τ =
      (∑ ω, S.prob.1 ω * if S.outcome ω i = b then N.payoff i (update (S.outcome ω) i c) else 0)
        + ∑ ω, S.prob.1 ω * if S.outcome ω i = b then 0 else N.payoff i (S.outcome ω) := by
    rw [CorrelatedStructure.devPayoff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    change _ = _ * (if S.strategy i ω = b then _ else _) + _ * (if S.strategy i ω = b then _ else _)
    by_cases hω : S.strategy i ω = b
    · simp only [hτdef, hω, ↓reduceIte, mul_zero, add_zero]
    · simp only [hτdef, hω, ↓reduceIte, zero_add, mul_zero, S.update_outcome_self]
  have hpay : S.payoff N i =
      (∑ ω, S.prob.1 ω * if S.outcome ω i = b then N.payoff i (S.outcome ω) else 0)
        + ∑ ω, S.prob.1 ω * if S.outcome ω i = b then 0 else N.payoff i (S.outcome ω) := by
    rw [CorrelatedStructure.payoff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  rw [hdev, hpay] at hle
  linarith

/-- **Proposition 47.1** (O&R, p. 47). Let `G` be a finite strategic game. For every correlated
equilibrium `⟨(Ω, π), (𝒫ᵢ), (σᵢ)⟩` of `G`, the canonical structure with `Ω' = A`,
`π'(a) = π({ω : σ(ω) = a})`, `𝒫'ᵢ = {{a ∈ A : aᵢ = bᵢ} : bᵢ ∈ Aᵢ}` and `σ'ᵢ(a) = aᵢ` is a
correlated equilibrium with the same distribution over outcomes (and hence the same payoffs).
The book's proof only defines the structure; the incentive argument is
`obedient_outcomeDist` + `isCE_canonical_iff`. -/
theorem proposition_47_1 {Ω : Type*} [Fintype Ω] {N : NormalForm ι A}
    {S : CorrelatedStructure ι Ω A} (h : S.IsCE N) :
    (canonical S.outcomeDist).IsCE N ∧ (canonical S.outcomeDist).outcomeDist = S.outcomeDist ∧
      ∀ i, (canonical S.outcomeDist).payoff N i = S.payoff N i := by
  refine ⟨(isCE_canonical_iff N _).mpr (obedient_outcomeDist h), outcomeDist_canonical _,
    fun i => ?_⟩
  rw [CorrelatedStructure.payoff_eq_sum_outcomeDist, outcomeDist_canonical,
    ← CorrelatedStructure.payoff_eq_sum_outcomeDist]

/-- **Claim** (O&R, §3.3, p. 47). When calculating correlated equilibrium payoffs one may confine
attention to equilibria in which the set of states is the set of outcomes: the canonical
structure on `μ` is a correlated equilibrium iff `μ` satisfies the obedience constraints, every
correlated equilibrium has an obedient outcome distribution, and the correlated equilibrium
payoff profiles of a finite game are exactly the payoff profiles
`(Σ_a μ(a) uᵢ(a))ᵢ` of the obedient distributions `μ` on `A`. -/
theorem claim_3_3_e (N : NormalForm ι A) :
    (∀ μ, (canonical μ).IsCE N ↔ IsObedient N μ) ∧
      (∀ (Ω : Type*) [Fintype Ω] (S : CorrelatedStructure ι Ω A), S.IsCE N →
        IsObedient N S.outcomeDist) ∧
      ∀ v, IsCEPayoffProfile N v ↔
        ∃ μ, IsObedient N μ ∧ ∀ i, ∑ a, μ.1 a * N.payoff i a = v i := by
  refine ⟨isCE_canonical_iff N, fun Ω _ S h => obedient_outcomeDist h, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨Ω, _, S, hS, hv⟩
    exact ⟨S.outcomeDist, obedient_outcomeDist hS, fun i => by
      rw [← S.payoff_eq_sum_outcomeDist, hv]⟩
  · rintro ⟨μ, hμ, hv⟩
    have h := isCEPayoffProfile_of_isCE ((isCE_canonical_iff N μ).mpr hμ)
    convert h using 1
    funext i
    rw [← hv i, CorrelatedStructure.payoff_eq_sum_outcomeDist, outcomeDist_canonical]

/-! ### Proposition 45.3: mixed strategy Nash equilibria are correlated equilibria -/

/-- The product distribution `a ↦ Πⱼ αⱼ(aⱼ)` on `A` of a mixed profile, as a probability
vector. -/
def productDist (α : MixedProfile A) : MixedStrategy (Profile A) :=
  ⟨fun a => ∏ j, (α j).1 (a j), NormalForm.sum_prod_mixed fun j => (α j).2⟩

omit [∀ i, DecidableEq (A i)] in
/-- The probability of `a` under the product distribution is `Πⱼ αⱼ(aⱼ)`. -/
theorem productDist_apply (α : MixedProfile A) (a : Profile A) :
    (productDist α).1 a = ∏ j, (α j).1 (a j) := rfl

/-- Conditioning the product distribution on `aᵢ = bᵢ`:
`Σ_{a : aᵢ = bᵢ} (Πⱼ αⱼ(aⱼ)) f(a) = αᵢ(bᵢ) Σ_a (Πⱼ αⱼ(aⱼ)) f(a₋ᵢ, bᵢ)`. -/
theorem sum_filter_prod_mul (α : MixedProfile A) (i : ι) (b : A i) (f : Profile A → ℝ) :
    ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b), (∏ j, (α j).1 (a j)) * f a =
      (α i).1 b * ∑ a, (∏ j, (α j).1 (a j)) * f (update a i b) := by
  set N' : NormalForm ι A := ⟨fun _ => f⟩
  set τ : A i → ℝ := fun x => if x = b then (α i).1 b else 0 with hτdef
  have h1 : N'.mixedPayoff (update (mixedVals α) i τ) i =
      ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b), (∏ j, (α j).1 (a j)) * f a := by
    rw [mixedPayoff_update, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hab : a i = b
    · simp only [hτdef, hab, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (α j).1 (a j)) (Finset.mem_univ i), hab]
      exact (mul_assoc _ _ _).symm
    · simp [hτdef, hab]
  have h2 : N'.mixedPayoff (update (mixedVals α) i τ) i =
      (α i).1 b * N'.mixedPayoff (update (mixedVals α) i (pureMixed b)) i := by
    rw [mixedPayoff_update_eq_sum_pure]
    simp [hτdef]
  have h3 : N'.mixedPayoff (update (mixedVals α) i (pureMixed b)) i =
      ∑ a, (∏ j, (α j).1 (a j)) * f (update a i b) := by
    rw [mixedPayoff_update_eq_expect N' _ i (α i).2.2]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mixedPayoff_pureProfile_update]
    rfl
  rw [← h1, h2, h3]

/-- `Uᵢ(α₋ᵢ, e(cᵢ)) = Σ_a (Πⱼ αⱼ(aⱼ)) uᵢ(a₋ᵢ, cᵢ)`. -/
theorem expectedPayoff_update_degenerate_eq_sum (N : NormalForm ι A) (α : MixedProfile A)
    (i : ι) (c : A i) :
    expectedPayoff N (update α i (degenerate c)) i =
      ∑ a, (∏ j, (α j).1 (a j)) * N.payoff i (update a i c) := by
  rw [expectedPayoff_update, degenerate_val, mixedPayoff_update_eq_expect N _ i (α i).2.2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mixedPayoff_pureProfile_update]
  rfl

/-- **Proposition 45.3** (O&R, pp. 45-46). For every mixed strategy Nash equilibrium `α` of a
finite strategic game, the structure with `Ω = A`, `π(a) = Πⱼ αⱼ(aⱼ)`,
`𝒫ᵢ = {{a ∈ A : aᵢ = bᵢ} : bᵢ ∈ Aᵢ}` and `σᵢ(a) = aᵢ` (`canonical (productDist α)`) is a
correlated equilibrium in which, for each player `i`, the distribution on `Aᵢ` induced by `σᵢ`
is `αᵢ`; its payoffs are the equilibrium payoffs `Uᵢ(α)`. -/
theorem proposition_45_3 {N : NormalForm ι A} {α : MixedProfile A} (h : IsMixedNE N α) :
    (canonical (productDist α)).IsCE N ∧
      (∀ i (b : A i), (canonical (productDist α)).marginal i b = (α i).1 b) ∧
      ∀ i, (canonical (productDist α)).payoff N i = expectedPayoff N α i := by
  have hpure := (lemma_33_2_pure N α).mp h
  refine ⟨(isCE_canonical_iff N _).mpr fun i b c => ?_, fun i b => ?_, fun i => rfl⟩
  · simp only [productDist_apply]
    rw [sum_filter_prod_mul, sum_filter_prod_mul]
    simp only [update_idem]
    rw [← expectedPayoff_update_degenerate_eq_sum, ← expectedPayoff_update_degenerate_eq_sum]
    rcases ((α i).2.1 b).eq_or_lt with hb | hb
    · rw [← hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hpure i b hb c) hb.le
  · have h1 := sum_filter_prod_mul α i b fun _ => 1
    simp only [mul_one] at h1
    rw [(NormalForm.sum_prod_mixed fun j => (α j).2).2, mul_one, Finset.sum_filter] at h1
    exact h1

omit [∀ i, DecidableEq (A i)] in
/-- **Proposition 45.3** (O&R, p. 45), payoff form: "the set of correlated equilibria contains
the set of mixed strategy Nash equilibria": the payoff profile `(Uᵢ(α))ᵢ` of a mixed strategy
Nash equilibrium of a finite game is a correlated equilibrium payoff profile. -/
theorem isCEPayoffProfile_of_isMixedNE {N : NormalForm ι A} {α : MixedProfile A}
    (h : IsMixedNE N α) : IsCEPayoffProfile N fun i => expectedPayoff N α i := by
  classical
  have h' := isCEPayoffProfile_of_isCE (proposition_45_3 h).1
  convert h' using 1
  funext i
  exact ((proposition_45_3 h).2.2 i).symm

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of correlated equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.3 (pp. 44-48): the motivating
examples of pp. 44-45, Examples 46.1 and 46.3, the different-priors remark of p. 48 and
Exercise 48.1. The general theory is in `CorrelatedEquilibrium.lean`.

* **Tools.** Full-information partitions (`isPartitionOf_range_singleton`), the trivial
  partition `{Ω}`, the partitions `{{x}, {y, z}}` and `{{x, y}, {z}}` of a three-element set,
  and the correlated equilibrium condition for two-player tables (`isCE_payoffTable_iff`).
* **The public coin in BoS** (p. 44, Example 46.1): `coinStructure` is a correlated equilibrium
  with payoffs `(3/2, 3/2)`, which is not a mixed strategy Nash equilibrium payoff profile
  (`claim_3_3_a`, `example_46_1`).
* **Partitions `{{x}, {y, z}}`, `{{x, y}, {z}}`** (pp. 44-45): strategies are pairs of actions and
  player 1's optimality on `{y, z}` uses the conditional probabilities `η/(η + ζ)`,
  `ζ/(η + ζ)` (`claim_3_3_b`; `η + ζ > 0` is needed and unstated).
* **Example 46.3** (Figure 47.1): the mixed strategy Nash equilibrium payoff profiles are exactly
  `(2, 7)`, `(7, 2)`, `(14/3, 14/3)` (`example_46_3_nash`); the three-state structure is a
  correlated equilibrium with payoffs `(5, 5)` (`example_46_3_ce`), outside the convex hull of
  the Nash equilibrium payoffs (`example_46_3_outside`).
* **Different priors** (p. 48): in BoS, if player 1 is sure that team T1 wins and player 2 that
  T2 wins, playing `(Bach, Bach)` if T1 wins and `(Stravinsky, Stravinsky)` if T2 wins is a Nash
  equilibrium of the Bayesian game (project 01's `BayesianGame`, individual priors) in which each
  player observes the winner, with expected payoff 2 to each (`claim_3_3_f`); `(2, 2)` is not a
  correlated equilibrium payoff profile (`claim_3_3_f_not_common`). With a common prior and
  partitional information it cannot be common knowledge (Definition 73.1) that player 1 is sure
  T1 wins and player 2 is sure T2 wins (`claim_3_3_g`), a case of the agreement result of §5.3
  (Proposition 75.1), proved here for any set of individuals (`claim_3_3_g_agreement`, via the
  law of iterated expectations `condProbFin_tower`); without individual information the two
  beliefs simply coincide (`claim_3_3_g_trivial`).
* **Exercise 48.1** (Figure 48.1): the pure Nash equilibrium payoff profiles are `(1, 0, 0)`,
  `(0, 1, 0)` and `(0, 0, 0)` (`exercise_48_1_a`); a correlated equilibrium in which player 3
  chooses `B` and players 1 and 2 play `(T, L)` and `(B, R)` with equal probabilities
  (`exercise_48_1_b`); if player 3 is told what players 1 and 2 coordinate on, that profile is
  no longer an equilibrium, and the equilibrium of (b) gives player 3 more than any pure Nash
  equilibrium (`exercise_48_1_c`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

/-! ### Partitions used in the examples -/

/-- The full-information partition `{{ω} : ω ∈ Ω}` is a partition. -/
theorem isPartitionOf_range_singleton (Ω : Type*) :
    IsPartitionOf (Set.range fun ω : Ω => ({ω} : Set Ω)) := by
  refine ⟨?_, Set.eq_univ_of_forall fun ω => Set.mem_sUnion.mpr ⟨{ω}, ⟨ω, rfl⟩, rfl⟩⟩
  rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩ hne
  exact Set.disjoint_singleton.mpr fun h => hne (h ▸ rfl)

/-- Every function is measurable for the full-information partition. -/
theorem isInfoMeasurable_range_singleton {Ω X : Type*} (f : Ω → X) :
    IsInfoMeasurable (Set.range fun ω : Ω => ({ω} : Set Ω)) f := by
  rintro _ ⟨ω, rfl⟩ x (hx : x = ω) y (hy : y = ω)
  rw [hx, hy]

/-- The trivial partition `{Ω}` (no information). -/
theorem isPartitionOf_univ (Ω : Type*) : IsPartitionOf ({Set.univ} : Set (Set Ω)) := by
  refine ⟨fun B hB D hD hne => absurd ((Set.mem_singleton_iff.mp hB).trans
    (Set.mem_singleton_iff.mp hD).symm) hne, Set.sUnion_singleton _⟩

/-- A function is measurable for the trivial partition iff it is constant. -/
theorem isInfoMeasurable_univ_iff {Ω X : Type*} (f : Ω → X) :
    IsInfoMeasurable ({Set.univ} : Set (Set Ω)) f ↔ ∀ ω ω', f ω = f ω' :=
  ⟨fun h ω ω' => h Set.univ rfl ω trivial ω' trivial, fun h _ _ ω _ ω' _ => h ω ω'⟩

/-- The partition `{{x}, {y, z}}` of `{x, y, z}` (`x, y, z = 0, 1, 2`). -/
theorem isPartitionOf_split12 : IsPartitionOf ({{0}, {1, 2}} : Set (Set (Fin 3))) := by
  refine ⟨?_, ?_⟩
  · intro B hB D hD hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB hD
    rcases hB with rfl | rfl <;> rcases hD with rfl | rfl <;> simp_all
  · ext x
    fin_cases x <;> simp

/-- The partition `{{x, y}, {z}}` of `{x, y, z}`. -/
theorem isPartitionOf_split01 : IsPartitionOf ({{0, 1}, {2}} : Set (Set (Fin 3))) := by
  refine ⟨?_, ?_⟩
  · intro B hB D hD hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB hD
    rcases hB with rfl | rfl <;> rcases hD with rfl | rfl <;> simp_all
  · ext x
    fin_cases x <;> simp

/-- A function is measurable for `{{x}, {y, z}}` iff it takes the same value at `y` and `z`. -/
theorem isInfoMeasurable_split12_iff {X : Type*} (f : Fin 3 → X) :
    IsInfoMeasurable ({{0}, {1, 2}} : Set (Set (Fin 3))) f ↔ f 1 = f 2 := by
  refine ⟨fun h => h {1, 2} (by simp) 1 (by simp) 2 (by simp), fun h B hB ω hω ω' hω' => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
  rcases hB with rfl | rfl
  · rw [Set.mem_singleton_iff.mp hω, Set.mem_singleton_iff.mp hω']
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω hω'
    rcases hω with rfl | rfl <;> rcases hω' with rfl | rfl <;> simp [h]

/-- A function is measurable for `{{x, y}, {z}}` iff it takes the same value at `x` and `y`. -/
theorem isInfoMeasurable_split01_iff {X : Type*} (f : Fin 3 → X) :
    IsInfoMeasurable ({{0, 1}, {2}} : Set (Set (Fin 3))) f ↔ f 0 = f 1 := by
  refine ⟨fun h => h {0, 1} (by simp) 0 (by simp) 1 (by simp), fun h B hB ω hω ω' hω' => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
  rcases hB with rfl | rfl
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω hω'
    rcases hω with rfl | rfl <;> rcases hω' with rfl | rfl <;> simp [h]
  · rw [Set.mem_singleton_iff.mp hω, Set.mem_singleton_iff.mp hω']

/-! ### Two-player tables -/

/-- The payoffs of a correlated structure in a two-player table `payoffTable u₁ u₂`. -/
theorem payoff_payoffTable {X Ω : Type*} [Fintype Ω] (u₁ u₂ : X → X → ℝ)
    (S : CorrelatedStructure (Fin 2) Ω fun _ => X) :
    S.payoff (payoffTable u₁ u₂) 0 = ∑ ω, S.prob.1 ω * u₁ (S.strategy 0 ω) (S.strategy 1 ω) ∧
      S.payoff (payoffTable u₁ u₂) 1 = ∑ ω, S.prob.1 ω * u₂ (S.strategy 0 ω) (S.strategy 1 ω) :=
  ⟨rfl, rfl⟩

/-- Definition 45.1 for a two-player table: no measurable deviation `τ` of player 1 raises
`Σ_ω π(ω) u₁(τ(ω), σ₂(ω))`, and none of player 2 raises `Σ_ω π(ω) u₂(σ₁(ω), τ(ω))`. -/
theorem isCE_payoffTable_iff {X Ω : Type*} [Fintype Ω] (u₁ u₂ : X → X → ℝ)
    (S : CorrelatedStructure (Fin 2) Ω fun _ => X) :
    S.IsCE (payoffTable u₁ u₂) ↔
      (∀ τ : Ω → X, IsInfoMeasurable (S.info 0) τ →
        ∑ ω, S.prob.1 ω * u₁ (τ ω) (S.strategy 1 ω) ≤
          ∑ ω, S.prob.1 ω * u₁ (S.strategy 0 ω) (S.strategy 1 ω)) ∧
      ∀ τ : Ω → X, IsInfoMeasurable (S.info 1) τ →
        ∑ ω, S.prob.1 ω * u₂ (S.strategy 0 ω) (τ ω) ≤
          ∑ ω, S.prob.1 ω * u₂ (S.strategy 0 ω) (S.strategy 1 ω) := by
  rw [CorrelatedStructure.IsCE, Fin.forall_fin_two]
  rfl

/-! ### The public coin in BoS (p. 44, Example 46.1) -/

/-- The correlated structure of Example 46.1 (O&R, p. 46): `Ω = {x, y}` (`0, 1`),
`π(x) = π(y) = 1/2`, both players fully informed (`𝒫₁ = 𝒫₂ = {{x}, {y}}`), and both play Bach
(`0`) at `x` and Stravinsky (`1`) at `y`. -/
noncomputable def coinStructure : CorrelatedStructure (Fin 2) (Fin 2) fun _ => Fin 2 where
  prob := mix2 (1 / 2) (by norm_num) (by norm_num)
  info _ := Set.range fun ω => {ω}
  isPartition _ := isPartitionOf_range_singleton _
  strategy _ ω := ω
  measurable _ := isInfoMeasurable_range_singleton _

/-- The partitions of `coinStructure` are `{{x}, {y}}`. -/
theorem coinStructure_info (i : Fin 2) : coinStructure.info i = {{0}, {1}} := by
  ext B
  simp only [coinStructure, Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

/-- `coinStructure` is a correlated equilibrium of BoS. -/
theorem coinStructure_isCE : coinStructure.IsCE bosPayoff := by
  rw [bosPayoff, isCE_payoffTable_iff]
  refine ⟨fun τ _ => ?_, fun τ _ => ?_⟩
  · simp only [Fin.sum_univ_two, coinStructure, mix2]
    generalize τ 0 = p
    generalize τ 1 = q
    fin_cases p <;> fin_cases q <;> norm_num [bosU₁]
  · simp only [Fin.sum_univ_two, coinStructure, mix2]
    generalize τ 0 = p
    generalize τ 1 = q
    fin_cases p <;> fin_cases q <;> norm_num [bosU₂]

/-- The payoffs of `coinStructure` in BoS are `(3/2, 3/2)`. -/
theorem coinStructure_payoff : coinStructure.payoff bosPayoff = ![3 / 2, 3 / 2] := by
  funext i
  fin_cases i <;>
    norm_num [bosPayoff, payoff_payoffTable, Fin.sum_univ_two, coinStructure, mix2, bosU₁, bosU₂]

/-- **Claim** (O&R, §3.3, p. 44). In BoS, if both players observe a random variable taking the
values `x` and `y` with probability `1/2` each, both choosing Bach at `x` and Stravinsky at `y` is
an equilibrium: the players have the same (public) information and the structure is a
correlated equilibrium. -/
theorem claim_3_3_a :
    coinStructure.info 0 = coinStructure.info 1 ∧ coinStructure.IsCE bosPayoff ∧
      (∀ ω, coinStructure.outcome ω 0 = coinStructure.outcome ω 1) :=
  ⟨rfl, coinStructure_isCE, fun _ => rfl⟩

/-- **Example 46.1** (O&R, p. 46). The three mixed strategy Nash equilibrium payoff profiles of
BoS are `(2, 1)`, `(1, 2)` and `(2/3, 2/3)` (Example 34.1); the public coin toss gives a
correlated equilibrium with payoff profile `(3/2, 3/2)`, which is a correlated equilibrium
payoff profile but not a mixed strategy Nash equilibrium payoff profile. -/
theorem example_46_1 :
    {v : Fin 2 → ℝ | ∃ α, IsMixedNE bosPayoff α ∧ (fun i => expectedPayoff bosPayoff α i) = v} =
        {![2, 1], ![1, 2], ![2 / 3, 2 / 3]} ∧
      coinStructure.IsCE bosPayoff ∧ coinStructure.payoff bosPayoff = ![3 / 2, 3 / 2] ∧
      IsCEPayoffProfile bosPayoff ![3 / 2, 3 / 2] ∧
      ![3 / 2, 3 / 2] ∉
        {v : Fin 2 → ℝ | ∃ α, IsMixedNE bosPayoff α ∧ (fun i => expectedPayoff bosPayoff α i) = v}
      := by
  refine ⟨bos_mixedNE_payoffs, coinStructure_isCE, coinStructure_payoff,
    coinStructure_payoff ▸ isCEPayoffProfile_of_isCE coinStructure_isCE, ?_⟩
  rw [bos_mixedNE_payoffs]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have := congrFun h 0
    norm_num at this

/-! ### Partitions `{{x}, {y, z}}` and `{{x, y}, {z}}` (pp. 44-45) -/

/-- **Claim** (O&R, §3.3, pp. 44-45). With information partitions `{{x}, {y, z}}` for player 1
and `{{x, y}, {z}}` for player 2, a strategy of player 1 is a pair of actions (one for `{x}`,
one for `{y, z}`), and similarly for player 2. If `π(y) = η`, `π(z) = ζ` and player 2 plays `a₂`
on `{x, y}` and `b₂` on `{z}`, then player 1, informed that `y` or `z` occurred, compares her
actions as if player 2 chose `a₂` with probability `η/(η + ζ)` and `b₂` with probability
`ζ/(η + ζ)`: these conditional probabilities sum to one, and the ranking of actions by
`η u₁(·, a₂) + ζ u₁(·, b₂)` (the sum over `{y, z}` in `claim_3_3_d`) is the ranking by the
conditional expected payoff. This needs `η + ζ > 0`, which the book does not state. -/
theorem claim_3_3_b {X : Type*} (u₁ : X → X → ℝ) (prob : MixedStrategy (Fin 3)) {η ζ : ℝ}
    (hη : prob.1 1 = η) (hζ : prob.1 2 = ζ) (hpos : 0 < η + ζ) (a₂ b₂ x x' : X) :
    (∀ f : Fin 3 → X, IsInfoMeasurable ({{0}, {1, 2}} : Set (Set (Fin 3))) f ↔ f 1 = f 2) ∧
      (∀ f : Fin 3 → X, IsInfoMeasurable ({{0, 1}, {2}} : Set (Set (Fin 3))) f ↔ f 0 = f 1) ∧
      η / (η + ζ) + ζ / (η + ζ) = 1 ∧
      (∑ ω ∈ Finset.univ.filter (· ∈ ({1, 2} : Set (Fin 3))), prob.1 ω * u₁ x (![a₂, a₂, b₂] ω)
        = η * u₁ x a₂ + ζ * u₁ x b₂) ∧
      (η * u₁ x' a₂ + ζ * u₁ x' b₂ ≤ η * u₁ x a₂ + ζ * u₁ x b₂ ↔
        η / (η + ζ) * u₁ x' a₂ + ζ / (η + ζ) * u₁ x' b₂ ≤
          η / (η + ζ) * u₁ x a₂ + ζ / (η + ζ) * u₁ x b₂) := by
  subst hη hζ
  refine ⟨isInfoMeasurable_split12_iff, isInfoMeasurable_split01_iff, ?_, ?_, ?_⟩
  · rw [← add_div, div_self hpos.ne']
  · have hfilt : Finset.univ.filter (· ∈ ({1, 2} : Set (Fin 3))) = {1, 2} := by
      ext ω
      fin_cases ω <;> simp
    rw [hfilt, Finset.sum_pair (by decide)]
    rfl
  · simp only [div_mul_eq_mul_div, ← add_div]
    exact (div_le_div_iff_of_pos_right hpos).symm

/-! ### Example 46.3 (Figure 47.1) -/

/-- Player 1's payoffs in the game of Figure 47.1: `u₁(T, L) = 6`, `u₁(T, R) = 2`,
`u₁(B, L) = 7`, `u₁(B, R) = 0` (`T, L = 0`; `B, R = 1`). -/
def fig47U₁ : Fin 2 → Fin 2 → ℝ := ![![6, 2], ![7, 0]]

/-- Player 2's payoffs in the game of Figure 47.1: `u₂(T, L) = 6`, `u₂(T, R) = 7`,
`u₂(B, L) = 2`, `u₂(B, R) = 0`. -/
def fig47U₂ : Fin 2 → Fin 2 → ℝ := ![![6, 7], ![2, 0]]

/-- The game of Figure 47.1 (O&R, p. 47). -/
def fig47 : NormalForm (Fin 2) fun _ => Fin 2 := payoffTable fig47U₁ fig47U₂

/-- The mixed strategy Nash equilibria of the game of Figure 47.1: with `α₁(T)` and `α₂(L)` the
probabilities of the first actions, `(α₁(T), α₂(L))` is `(1, 0)`, `(0, 1)` or `(2/3, 2/3)`. -/
theorem fig47_isMixedNE_iff (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsMixedNE fig47 α ↔ ((α 0).1 0 = 1 ∧ (α 1).1 0 = 0) ∨ ((α 0).1 0 = 0 ∧ (α 1).1 0 = 1) ∨
      ((α 0).1 0 = 2 / 3 ∧ (α 1).1 0 = 2 / 3) := by
  have hx1 := mixedStrategy_fin_two_one (α 0)
  have hy1 := mixedStrategy_fin_two_one (α 1)
  have hx0 := (α 0).2.1 0
  have hx0' := (α 0).2.1 1
  have hy0 := (α 1).2.1 0
  have hy0' := (α 1).2.1 1
  rw [fig47, isMixedNE_payoffTable_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, fig47U₁, fig47U₂]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    add_zero]
  rw [hx1, hy1]
  rw [hx1] at hx0'
  rw [hy1] at hy0'
  generalize (α 0).1 0 = p at *
  generalize (α 1).1 0 = q at *
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have ha : 0 ≤ (1 - p) * (3 * q - 2) := by nlinarith
    have hb : 0 ≤ p * (2 - 3 * q) := by nlinarith
    have hc : 0 ≤ (1 - q) * (3 * p - 2) := by nlinarith
    have hd : 0 ≤ q * (2 - 3 * p) := by nlinarith
    rcases hx0.eq_or_lt with hp | hp
    · subst hp
      exact Or.inr (Or.inl ⟨rfl, by nlinarith⟩)
    rcases (show p ≤ 1 by linarith).eq_or_lt with hp' | hp'
    · subst hp'
      exact Or.inl ⟨rfl, by nlinarith⟩
    have hq1 : 0 ≤ 3 * q - 2 := (mul_nonneg_iff_of_pos_left (by linarith)).mp ha
    have hq2 : 0 ≤ 2 - 3 * q := (mul_nonneg_iff_of_pos_left hp).mp hb
    have hq : q = 2 / 3 := by linarith
    subst hq
    have hp1 : 0 ≤ 3 * p - 2 := (mul_nonneg_iff_of_pos_left (by norm_num)).mp hc
    have hp2 : 0 ≤ 2 - 3 * p := (mul_nonneg_iff_of_pos_left (by norm_num)).mp hd
    exact Or.inr (Or.inr ⟨by linarith, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Expected payoffs in the game of Figure 47.1 in terms of `p = α₁(T)` and `q = α₂(L)`. -/
theorem fig47_expectedPayoff (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    expectedPayoff fig47 α 0 =
        6 * (α 0).1 0 * (α 1).1 0 + 2 * (α 0).1 0 * (1 - (α 1).1 0) +
          7 * (1 - (α 0).1 0) * (α 1).1 0 ∧
      expectedPayoff fig47 α 1 =
        6 * (α 0).1 0 * (α 1).1 0 + 7 * (α 0).1 0 * (1 - (α 1).1 0) +
          2 * (1 - (α 0).1 0) * (α 1).1 0 := by
  rw [fig47, (expectedPayoff_payoffTable _ _ α).1, (expectedPayoff_payoffTable _ _ α).2]
  simp only [Fin.sum_univ_two, fig47U₁, fig47U₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [mixedStrategy_fin_two_one (α 0), mixedStrategy_fin_two_one (α 1)]
  constructor <;> ring

/-- **Example 46.3** (O&R, pp. 46-47), (i). The mixed strategy Nash equilibrium payoff profiles
of the game of Figure 47.1 are exactly `(2, 7)`, `(7, 2)` (pure) and `(14/3, 14/3)` (mixed). -/
theorem example_46_3_nash :
    {v : Fin 2 → ℝ | ∃ α, IsMixedNE fig47 α ∧ (fun i => expectedPayoff fig47 α i) = v} =
      {![2, 7], ![7, 2], ![14 / 3, 14 / 3]} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    have he := fig47_expectedPayoff α
    rcases (fig47_isMixedNE_iff α).mp hα with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb]
    · right; left
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb]
    · right; right
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb] <;> norm_num
  · rintro (rfl | rfl | rfl)
    · refine ⟨prof2 (B := fun _ => MixedStrategy (Fin 2)) (degenerate 0) (degenerate 1),
        (fig47_isMixedNE_iff _).mpr (by simp [degenerate, pureMixed]), ?_⟩
      funext i
      fin_cases i <;> simp [fig47_expectedPayoff, degenerate, pureMixed]
    · refine ⟨prof2 (B := fun _ => MixedStrategy (Fin 2)) (degenerate 1) (degenerate 0),
        (fig47_isMixedNE_iff _).mpr (by simp [degenerate, pureMixed]), ?_⟩
      funext i
      fin_cases i <;> simp [fig47_expectedPayoff, degenerate, pureMixed]
    · refine ⟨prof2 (B := fun _ => MixedStrategy (Fin 2))
        (mix2 (2 / 3) (by norm_num) (by norm_num)) (mix2 (2 / 3) (by norm_num) (by norm_num)),
        (fig47_isMixedNE_iff _).mpr (by simp), ?_⟩
      funext i
      fin_cases i <;> simp [fig47_expectedPayoff] <;> norm_num

/-- The correlated structure of Example 46.3 (O&R, p. 47, right of Figure 47.1):
`Ω = {x, y, z}` (`0, 1, 2`) with `π = (1/3, 1/3, 1/3)`, player 1's partition `{{x}, {y, z}}`,
player 2's `{{x, y}, {z}}`, `σ₁ = (B, T, T)` and `σ₂ = (L, L, R)`. -/
noncomputable def fig47Structure : CorrelatedStructure (Fin 2) (Fin 3) fun _ => Fin 2 where
  prob := ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩
  info := ![{{0}, {1, 2}}, {{0, 1}, {2}}]
  isPartition i := by
    fin_cases i
    · exact isPartitionOf_split12
    · exact isPartitionOf_split01
  strategy := ![![1, 0, 0], ![0, 0, 1]]
  measurable i := by
    fin_cases i
    · exact (isInfoMeasurable_split12_iff _).mpr rfl
    · exact (isInfoMeasurable_split01_iff _).mpr rfl

/-- **Example 46.3** (O&R, p. 47), (ii). The three-state structure is a correlated equilibrium
of the game of Figure 47.1 with payoff profile `(5, 5)`. -/
theorem example_46_3_ce :
    fig47Structure.IsCE fig47 ∧ fig47Structure.payoff fig47 = ![5, 5] := by
  refine ⟨?_, ?_⟩
  · rw [fig47, isCE_payoffTable_iff]
    refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
    · have h12 : τ 1 = τ 2 := (isInfoMeasurable_split12_iff τ).mp hτ
      simp only [Fin.sum_univ_three, fig47Structure]
      rw [← h12]
      generalize τ 0 = p
      generalize τ 1 = q
      fin_cases p <;> fin_cases q <;> norm_num [fig47U₁]
    · have h01 : τ 0 = τ 1 := (isInfoMeasurable_split01_iff τ).mp hτ
      simp only [Fin.sum_univ_three, fig47Structure]
      rw [← h01]
      generalize τ 0 = p
      generalize τ 2 = q
      fin_cases p <;> fin_cases q <;> norm_num [fig47U₂]
  · funext i
    fin_cases i <;>
      norm_num [fig47, payoff_payoffTable, Fin.sum_univ_three, fig47Structure, fig47U₁, fig47U₂]

/-- **Example 46.3** (O&R, p. 47), (iii). The correlated equilibrium payoff profile `(5, 5)` is
outside the convex hull of the Nash equilibrium payoff profiles `(2, 7)`, `(7, 2)`,
`(14/3, 14/3)`: on the hull `v₁ + v₂ ≤ 28/3 < 10`. -/
theorem example_46_3_outside :
    IsCEPayoffProfile fig47 ![5, 5] ∧
      ![5, 5] ∉ convexHull ℝ
        {v : Fin 2 → ℝ | ∃ α, IsMixedNE fig47 α ∧ (fun i => expectedPayoff fig47 α i) = v} := by
  refine ⟨example_46_3_ce.2 ▸ isCEPayoffProfile_of_isCE example_46_3_ce.1, fun h => ?_⟩
  rw [example_46_3_nash] at h
  have hlin : IsLinearMap ℝ fun v : Fin 2 → ℝ => v 0 + v 1 :=
    ⟨fun x y => by simp only [Pi.add_apply]; ring, fun c x => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
  have hsub := convexHull_min (𝕜 := ℝ) (s := ({![2, 7], ![7, 2], ![14 / 3, 14 / 3]} :
      Set (Fin 2 → ℝ))) (t := {v | v 0 + v 1 ≤ 28 / 3}) (fun v hv => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> norm_num) (convex_halfSpace_le hlin _)
  have := hsub h
  norm_num at this

/-! ### Different priors (p. 48) -/

/-- The priors of the different-priors story (O&R, p. 48): the state is the winner of the
contest (`0`: team T1, `1`: team T2); player 1 is sure that T1 wins, player 2 that T2 wins. -/
noncomputable def teamPrior : Fin 2 → PMF (Fin 2) := fun i => PMF.pure i

/-- The Bayesian game of the different-priors story: the players of BoS observe the winner of
the contest before acting, so an action is a plan `Fin 2 → Fin 2` (the action as a function of
the winner); types are trivial and the priors are `teamPrior`. -/
noncomputable def teamBayes : BayesianGame (Fin 2) (Fin 2) (fun _ => Fin 2 → Fin 2)
    (fun _ => Unit) :=
  BayesianGame.ofExpectedPayoff (fun _ _ => ()) teamPrior (fun i _ => by
    fin_cases i <;> simp [teamPrior])
    (fun i x => bosPayoff.payoff i fun j => x.1 j x.2)

/-- The plan profile "play Bach if T1 wins and Stravinsky if T2 wins" (for both players). -/
def teamPlan : (k : Σ _ : Fin 2, Unit) → Fin 2 → Fin 2 := fun _ ω => ω

/-- **Claim** (O&R, §3.3, p. 48). If player 1 is sure that team T1 will win and player 2 is sure
that team T2 will win, then in BoS there is an equilibrium in which the outcome is
`(Bach, Bach)` if T1 wins and `(Stravinsky, Stravinsky)` if T2 wins, giving each player an
expected payoff of `2` under his own belief: `teamPlan` is a Nash equilibrium of the Bayesian
game `teamBayes` (Definition 26.1, individual priors), and each player's expected payoff under
his prior is `2`. -/
theorem claim_3_3_f :
    teamBayes.IsNashEquilibrium teamPlan ∧
      ∀ i : Fin 2, ∑ ω, (teamPrior i ω).toReal * bosPayoff.payoff i (fun _ => teamPlan ⟨i, ()⟩ ω)
        = 2 := by
  refine ⟨?_, fun i => ?_⟩
  · rw [teamBayes, BayesianGame.isNashEquilibrium_ofExpectedPayoff_iff]
    intro i t x
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    fin_cases i <;> fin_cases p <;> fin_cases q <;>
      norm_num [Fin.sum_univ_two, teamPrior, teamPlan, bosPayoff, payoffTable, bosU₁, bosU₂,
        update_apply, hp, hq]
  · fin_cases i <;>
      simp [Fin.sum_univ_two, teamPrior, PMF.pure_apply, teamPlan, bosPayoff, payoffTable,
        bosU₁, bosU₂]

/-- **Claim** (O&R, §3.3, p. 48), the comparison: with a common prior, `(2, 2)` is not a
correlated equilibrium payoff profile of BoS (in every outcome the payoffs sum to at most `3`),
so the different priors give an additional equilibrium payoff profile. -/
theorem claim_3_3_f_not_common : ¬IsCEPayoffProfile bosPayoff ![2, 2] := by
  rintro ⟨Ω, _, S, -, hv⟩
  have h0 := hv 0
  have h1 := hv 1
  rw [bosPayoff] at h0 h1
  have hsum : S.payoff (payoffTable bosU₁ bosU₂) 0 + S.payoff (payoffTable bosU₁ bosU₂) 1 ≤ 3
      := by
    rw [(payoff_payoffTable bosU₁ bosU₂ S).1, (payoff_payoffTable bosU₁ bosU₂ S).2,
      ← Finset.sum_add_distrib]
    calc ∑ ω, (S.prob.1 ω * bosU₁ (S.strategy 0 ω) (S.strategy 1 ω) +
          S.prob.1 ω * bosU₂ (S.strategy 0 ω) (S.strategy 1 ω))
        ≤ ∑ ω, S.prob.1 ω * 3 := Finset.sum_le_sum fun ω _ => by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (S.prob.2.1 ω)
          generalize S.strategy 0 ω = p
          generalize S.strategy 1 ω = q
          fin_cases p <;> fin_cases q <;> norm_num [bosU₁, bosU₂]
      _ = 3 := by rw [← Finset.sum_mul, S.prob.2.2, one_mul]
  rw [h0, h1] at hsum
  norm_num at hsum

/-- **Claim** (O&R, §3.3, p. 48), the special case without individual information of the
parenthetical remark (the general statement is the agreement result of §5.3): if the players
share a common prior `p` and have no information of their own, their beliefs about the winner
coincide, so it cannot be that player 1 is sure that T1 wins while player 2 is sure that T2
wins. -/
theorem claim_3_3_g_trivial (p : PMF (Fin 2)) : ¬(p 0 = 1 ∧ p 1 = 1) := by
  rintro ⟨h0, h1⟩
  have h := p.tsum_coe
  rw [tsum_fintype, Fin.sum_univ_two, h0, h1] at h
  norm_num at h

/-! ### The agreement result behind the remark of p. 48 -/

/-- **Claim** (O&R, §3.3, p. 48), tool (the notion of §5.1, p. 68): an information function
`P : Ω → Finset Ω` is partitional if `ω ∈ P ω` for every `ω` and `ω' ∈ P ω` implies
`P ω' = P ω`. -/
def IsPartitionalInfo {Ω : Type*} (P : Ω → Finset Ω) : Prop :=
  (∀ ω, ω ∈ P ω) ∧ ∀ ω ω', ω' ∈ P ω → P ω' = P ω

/-- **Claim** (O&R, §3.3, p. 48), instance: full information `P ω = {ω}` is partitional. -/
theorem isPartitionalInfo_singleton (Ω : Type*) :
    IsPartitionalInfo fun ω : Ω => ({ω} : Finset Ω) := by
  refine ⟨fun ω => Finset.mem_singleton_self ω, fun ω ω' h => ?_⟩
  rw [Finset.mem_singleton.mp h]

/-- **Claim** (O&R, §3.3, p. 48), tool (the knowledge function of §5.1, p. 69):
`K(E) = {ω : P(ω) ⊆ E}`. -/
def knowsEvent {Ω : Type*} (P : Ω → Finset Ω) (E : Set Ω) : Set Ω :=
  {ω | ∀ ω' ∈ P ω, ω' ∈ E}

/-- **Claim** (O&R, §3.3, p. 48), tool: `K_{i₁}(K_{i₂}(⋯ K_{i_k}(E) ⋯))` for the list
`[i₁, …, i_k]` of individuals. -/
def iteratedKnows {Ω ι : Type*} (P : ι → Ω → Finset Ω) (l : List ι) (E : Set Ω) : Set Ω :=
  l.foldr (fun i S => knowsEvent (P i) S) E

/-- **Claim** (O&R, §3.3, p. 48), tool (Definition 73.1, p. 73): the event `E` is common
knowledge in the state `ω` if `ω` is a member of every set `K_{i₁}(K_{i₂}(⋯ K_{i_k}(E) ⋯))`
with `k ≥ 1`. -/
def IsCommonKnowledgeAt {Ω ι : Type*} (P : ι → Ω → Finset Ω) (E : Set Ω) (ω : Ω) : Prop :=
  ∀ l : List ι, l ≠ [] → ω ∈ iteratedKnows P l E

/-- **Claim** (O&R, §3.3, p. 48), tool: the conditional probability `ρ(E | C) = ρ(E ∩ C)/ρ(C)`
for a (not necessarily normalised) nonnegative weight `ρ` on a finite state space (it is `0`
when `ρ(C) = 0`, by Lean's convention `x / 0 = 0`). -/
noncomputable def condProbFin {Ω : Type*} [DecidableEq Ω] (ρ : Ω → ℝ) (E C : Finset Ω) : ℝ :=
  (∑ ω ∈ C, if ω ∈ E then ρ ω else 0) / ∑ ω ∈ C, ρ ω

/-- **Claim** (O&R, §3.3, p. 48), tool (the law of iterated expectations): on an event `F` that
is a union of cells of a partitional information function `P`, averaging the conditional
probabilities `ρ(E | P(ω))` with the weights `ρ(ω)` gives `ρ(E ∩ F)`. -/
theorem condProbFin_tower {Ω : Type*} [DecidableEq Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω)
    (P : Ω → Finset Ω) (hP : IsPartitionalInfo P) (E F : Finset Ω)
    (hF : ∀ ω ∈ F, P ω ⊆ F) :
    ∑ ω ∈ F, ρ ω * condProbFin ρ E (P ω) = ∑ ω ∈ F, if ω ∈ E then ρ ω else 0 := by
  have hexp : ∀ ω, ρ ω * condProbFin ρ E (P ω) =
      ∑ ω' ∈ P ω, (if ω' ∈ E then ρ ω * ρ ω' / ∑ x ∈ P ω, ρ x else 0) := by
    intro ω
    unfold condProbFin
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun ω _ => hexp ω]
  rw [Finset.sum_comm' (t' := F) (s' := fun ω' => P ω') (fun x y => ⟨fun ⟨hx, hy⟩ =>
    ⟨(hP.2 x y hy).symm ▸ hP.1 x, hF x hx hy⟩, fun ⟨hx, hy⟩ =>
    ⟨hF y hy hx, (hP.2 y x hx).symm ▸ hP.1 y⟩⟩)]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  calc ∑ x ∈ P ω', (if ω' ∈ E then ρ x * ρ ω' / ∑ z ∈ P x, ρ z else 0)
      = ∑ x ∈ P ω', (if ω' ∈ E then ρ x * ρ ω' / ∑ z ∈ P ω', ρ z else 0) :=
        Finset.sum_congr rfl fun x hx => by rw [hP.2 ω' x hx]
    _ = if ω' ∈ E then ρ ω' else 0 := by
        split_ifs with hE
        · rw [← Finset.sum_div, ← Finset.sum_mul]
          by_cases hs : ∑ z ∈ P ω', ρ z = 0
          · have h0 : ρ ω' = 0 := le_antisymm
              (hs ▸ Finset.single_le_sum (fun z _ => hρ z) (hP.1 ω')) (hρ ω')
            rw [hs, h0, mul_zero, zero_div]
          · exact mul_div_cancel_left₀ _ hs
        · simp

/-- **Claim** (O&R, §3.3, p. 48), general form (Proposition 75.1 of §5.3, for any set of
individuals): on a finite set of states with a common prior `ρ ≥ 0` and partitional information
functions `Pᵢ`, if it is common knowledge in some state `ω₀` that every individual `i` assigns
probability `ηᵢ` to the event `E` (that is, `ρ(E | Pᵢ(ω)) = ηᵢ`), then all the `ηᵢ` are
equal. The prior need not be normalised or have full support. -/
theorem claim_3_3_g_agreement {Ω ι : Type*} [Finite Ω] [DecidableEq Ω] (ρ : Ω → ℝ)
    (hρ : ∀ ω, 0 ≤ ρ ω) (P : ι → Ω → Finset Ω) (hP : ∀ i, IsPartitionalInfo (P i))
    (E : Finset Ω) (η : ι → ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledgeAt P {ω | ∀ i, condProbFin ρ E (P i ω) = η i} ω₀) (i j : ι) :
    η i = η j := by
  classical
  cases nonempty_fintype Ω
  set A : Set Ω := {ω | ∀ i, condProbFin ρ E (P i ω) = η i} with hA
  let F : Finset Ω := Finset.univ.filter fun ω => IsCommonKnowledgeAt P A ω
  have hmemF : ∀ ω, ω ∈ F ↔ IsCommonKnowledgeAt P A ω := fun ω => by simp [F]
  have hclosed : ∀ k, ∀ ω ∈ F, P k ω ⊆ F := by
    intro k ω hω ω' hω'
    rw [hmemF] at hω ⊢
    intro l hl
    exact hω (k :: l) (List.cons_ne_nil k l) ω' hω'
  have hFA : ∀ ω ∈ F, ω ∈ A := by
    intro ω hω
    rw [hmemF] at hω
    exact hω [i] (List.cons_ne_nil i []) ω ((hP i).1 ω)
  have h0 : ω₀ ∈ F := (hmemF ω₀).mpr hck
  have hkey : ∀ k, η k * ∑ ω ∈ F, ρ ω = ∑ ω ∈ F, if ω ∈ E then ρ ω else 0 := by
    intro k
    rw [← condProbFin_tower ρ hρ (P k) (hP k) E F (hclosed k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [hFA ω hω k, mul_comm]
  by_cases hs : ∑ ω ∈ F, ρ ω = 0
  · have hcell : ∀ k, η k = 0 := by
      intro k
      have hle : ∑ ω ∈ P k ω₀, ρ ω ≤ 0 := hs ▸ Finset.sum_le_sum_of_subset_of_nonneg
        (hclosed k ω₀ h0) fun ω _ _ => hρ ω
      have hz : ∑ ω ∈ P k ω₀, ρ ω = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun ω _ => hρ ω)
      rw [← hFA ω₀ h0 k, condProbFin, hz, div_zero]
    rw [hcell i, hcell j]
  · exact mul_right_cancel₀ hs ((hkey i).trans (hkey j).symm)

/-- **Claim** (O&R, §3.3, p. 48): with a common prior and partitional information it cannot be
common knowledge between two players that player 1 is sure that team T1 wins (he assigns
probability 1 to the event `E`) while player 2 is sure that team T2 wins (she assigns
probability 0 to `E`). -/
theorem claim_3_3_g {Ω : Type*} [Finite Ω] [DecidableEq Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω)
    (P : Fin 2 → Ω → Finset Ω) (hP : ∀ i, IsPartitionalInfo (P i)) (E : Finset Ω) (ω₀ : Ω) :
    ¬IsCommonKnowledgeAt P
      {ω | condProbFin ρ E (P 0 ω) = 1 ∧ condProbFin ρ E (P 1 ω) = 0} ω₀ := by
  intro hck
  have hset : {ω | condProbFin ρ E (P 0 ω) = 1 ∧ condProbFin ρ E (P 1 ω) = 0} =
      {ω | ∀ i, condProbFin ρ E (P i ω) = (![1, 0] : Fin 2 → ℝ) i} := by
    ext ω
    simp [Fin.forall_fin_two]
  rw [hset] at hck
  have h := claim_3_3_g_agreement ρ hρ P hP E ![1, 0] ω₀ hck 0 1
  norm_num at h

/-- **Claim** (O&R, §3.3, p. 48), non-vacuity of the common knowledge hypothesis: the sure
event is common knowledge in every state, for any information functions. -/
theorem isCommonKnowledgeAt_univ {Ω ι : Type*} (P : ι → Ω → Finset Ω) (ω : Ω) :
    IsCommonKnowledgeAt P Set.univ ω := by
  intro l _
  have h : ∀ l : List ι, iteratedKnows P l Set.univ = Set.univ := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      simp only [iteratedKnows, List.foldr_cons] at ih ⊢
      rw [ih]
      exact Set.eq_univ_of_forall fun _ _ _ => Set.mem_univ _
  rw [h l]
  exact Set.mem_univ ω

/-- **Claim** (O&R, §3.3, p. 48), a nondegenerate instance of the agreement result: with the
uniform prior on two states, full information for player 1 and none for player 2, the event
"player 1 assigns probability `1/2` to `{0}`" is not common knowledge anywhere, although player 2
assigns probability `1/2` to `{0}` in every state. -/
theorem claim_3_3_g_instance (ω₀ : Fin 2) :
    ¬IsCommonKnowledgeAt ![fun ω : Fin 2 => ({ω} : Finset (Fin 2)), fun _ => Finset.univ]
      {ω | ∀ i, condProbFin (fun _ => (1 : ℝ)) {0}
        ((![fun ω : Fin 2 => ({ω} : Finset (Fin 2)), fun _ => Finset.univ] : Fin 2 → _) i ω) =
          (1 / 2 : ℝ)} ω₀ := by
  intro hck
  have h := hck [0] (List.cons_ne_nil 0 []) ω₀ (by simp)
  simp only [Fin.forall_fin_two] at h
  fin_cases ω₀ <;> simp [condProbFin] at h

/-! ### Exercise 48.1 (Figure 48.1) -/

/-- The action sets of Figure 48.1: rows `T, B` (`0, 1`) for player 1, columns `L, R` (`0, 1`)
for player 2, tables `A, B, C` (`0, 1, 2`) for player 3. -/
abbrev fig48Act : Fin 3 → Type := fun i => Fin (![2, 2, 3] i)

/-- A family indexed by the three players, from its three members. -/
def tuple3 {β : Fin 3 → Sort*} (x : β 0) (y : β 1) (z : β 2) : (i : Fin 3) → β i :=
  Fin.cons x (Fin.cons y (Fin.cons z finZeroElim))

@[simp] theorem tuple3_zero {β : Fin 3 → Sort*} (x : β 0) (y : β 1) (z : β 2) :
    tuple3 x y z 0 = x := rfl

@[simp] theorem tuple3_one {β : Fin 3 → Sort*} (x : β 0) (y : β 1) (z : β 2) :
    tuple3 x y z 1 = y := rfl

@[simp] theorem tuple3_two {β : Fin 3 → Sort*} (x : β 0) (y : β 1) (z : β 2) :
    tuple3 x y z 2 = z := rfl

/-- Every three-player family is a `tuple3`. -/
theorem tuple3_eta {β : Fin 3 → Sort*} (a : (i : Fin 3) → β i) :
    tuple3 (a 0) (a 1) (a 2) = a := by
  funext i
  fin_cases i <;> rfl

/-- The payoffs of Figure 48.1: `fig48Payoff i x y z` is player `i`'s payoff when player 1
chooses row `x`, player 2 column `y` and player 3 table `z`. -/
def fig48Payoff : Fin 3 → Fin 2 → Fin 2 → Fin 3 → ℝ :=
  ![![![![0, 2, 0], ![0, 0, 0]], ![![1, 0, 0], ![0, 2, 0]]],
    ![![![0, 2, 0], ![0, 0, 0]], ![![0, 0, 1], ![0, 2, 0]]],
    ![![![3, 2, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 2, 3]]]]

/-- The three-player game of Figure 48.1 (O&R, p. 48). -/
def fig48 : NormalForm (Fin 3) fig48Act where
  payoff i a := fig48Payoff i (a 0) (a 1) (a 2)

@[simp] theorem fig48_payoff (i : Fin 3) (x y : Fin 2) (z : Fin 3) :
    fig48.payoff i (tuple3 (β := fig48Act) x y z) = fig48Payoff i x y z := rfl

/-- Pure Nash equilibria of the game of Figure 48.1: no player gains by changing his own
component. -/
theorem fig48_isNE_iff (a : Profile fig48Act) :
    (StrategicGame.ofPayoff fig48).IsNashEquilibrium a ↔
      (∀ x' : Fin 2, fig48Payoff 0 x' (a 1) (a 2) ≤ fig48Payoff 0 (a 0) (a 1) (a 2)) ∧
        (∀ y' : Fin 2, fig48Payoff 1 (a 0) y' (a 2) ≤ fig48Payoff 1 (a 0) (a 1) (a 2)) ∧
        ∀ z' : Fin 3, fig48Payoff 2 (a 0) (a 1) z' ≤ fig48Payoff 2 (a 0) (a 1) (a 2) := by
  rw [StrategicGame.isNashEquilibrium_ofPayoff_iff]
  constructor
  · intro h
    exact ⟨fun x' => h 0 x', fun y' => h 1 y', fun z' => h 2 z'⟩
  · rintro ⟨h0, h1, h2⟩ i t
    fin_cases i
    · exact h0 t
    · exact h1 t
    · exact h2 t

/-- Pure Nash equilibria of the game of Figure 48.1 at the profile `(x, y, z)`. -/
theorem fig48_isNE_tuple3_iff (x y : Fin 2) (z : Fin 3) :
    (StrategicGame.ofPayoff fig48).IsNashEquilibrium (tuple3 (β := fig48Act) x y z) ↔
      (∀ x', fig48Payoff 0 x' y z ≤ fig48Payoff 0 x y z) ∧
        (∀ y', fig48Payoff 1 x y' z ≤ fig48Payoff 1 x y z) ∧
        ∀ z', fig48Payoff 2 x y z' ≤ fig48Payoff 2 x y z :=
  fig48_isNE_iff _

/-- **Exercise 48.1** (O&R, p. 48), (a). The pure strategy Nash equilibrium payoff profiles of
the game of Figure 48.1 are `(1, 0, 0)`, `(0, 1, 0)` and `(0, 0, 0)` (attained at `(B, L, A)`,
`(B, L, C)`, and `(T, R, A)`, `(T, R, C)`). -/
theorem exercise_48_1_a :
    {v : Fin 3 → ℝ | ∃ a, (StrategicGame.ofPayoff fig48).IsNashEquilibrium a ∧
      (fun i => fig48.payoff i a) = v} = {![1, 0, 0], ![0, 1, 0], ![0, 0, 0]} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h0, h1, h2⟩ := (fig48_isNE_iff a).mp ha
    change (fun i => fig48Payoff i (a 0) (a 1) (a 2)) = _ ∨ (fun i => fig48Payoff i (a 0) (a 1)
      (a 2)) = _ ∨ (fun i => fig48Payoff i (a 0) (a 1) (a 2)) = _
    obtain ⟨x, hx⟩ : ∃ x : Fin 2, a 0 = x := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin 2, a 1 = y := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Fin 3, a 2 = z := ⟨_, rfl⟩
    rw [hx, hy, hz] at h0 h1 h2 ⊢
    fin_cases x <;> fin_cases y <;> fin_cases z
    · exact absurd (h0 1) (by norm_num [fig48Payoff])
    · exact absurd (h2 0) (by norm_num [fig48Payoff])
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · left; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; left; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · exact absurd (h2 2) (by norm_num [fig48Payoff])
    · exact absurd (h1 0) (by norm_num [fig48Payoff])
  · rintro (rfl | rfl | rfl)
    · refine ⟨tuple3 (β := fig48Act) (1 : Fin 2) (0 : Fin 2) (0 : Fin 3),
        (fig48_isNE_tuple3_iff _ _ _).mpr ?_, ?_⟩
      · refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> fin_cases x <;> simp [fig48Payoff]
      · change (fun i => fig48Payoff i 1 0 0) = _
        funext i
        fin_cases i <;> simp [fig48Payoff]
    · refine ⟨tuple3 (β := fig48Act) (1 : Fin 2) (0 : Fin 2) (2 : Fin 3),
        (fig48_isNE_tuple3_iff _ _ _).mpr ?_, ?_⟩
      · refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> fin_cases x <;> simp [fig48Payoff]
      · change (fun i => fig48Payoff i 1 0 2) = _
        funext i
        fin_cases i <;> simp [fig48Payoff]
    · refine ⟨tuple3 (β := fig48Act) (0 : Fin 2) (1 : Fin 2) (0 : Fin 3),
        (fig48_isNE_tuple3_iff _ _ _).mpr ?_, ?_⟩
      · refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> fin_cases x <;> simp [fig48Payoff]
      · change (fun i => fig48Payoff i 0 1 0) = _
        funext i
        fin_cases i <;> simp [fig48Payoff]

/-- The strategies of Exercise 48.1 (b): with two equally likely states, players 1 and 2 play
`(T, L)` in state `0` and `(B, R)` in state `1`, and player 3 always chooses table `B`. -/
def fig48Strategy : (i : Fin 3) → Fin 2 → fig48Act i :=
  tuple3 (β := fun i => Fin 2 → fig48Act i) (fun ω => ω) (fun ω => ω) fun _ => (1 : Fin 3)

/-- The correlated structure of Exercise 48.1 (b), given player 3's partition `P₃`: the states
`0, 1` are equally likely, players 1 and 2 are fully informed, and the strategies are
`fig48Strategy`. -/
noncomputable def fig48Structure (P₃ : Set (Set (Fin 2))) (hP₃ : IsPartitionOf P₃) :
    CorrelatedStructure (Fin 3) (Fin 2) fig48Act where
  prob := mix2 (1 / 2) (by norm_num) (by norm_num)
  info := tuple3 (β := fun _ => Set (Set (Fin 2))) (Set.range fun ω => {ω})
    (Set.range fun ω => {ω}) P₃
  isPartition i := by
    fin_cases i
    · exact isPartitionOf_range_singleton _
    · exact isPartitionOf_range_singleton _
    · exact hP₃
  strategy := fig48Strategy
  measurable i := by
    fin_cases i
    · exact isInfoMeasurable_range_singleton _
    · exact isInfoMeasurable_range_singleton _
    · intro _ _ _ _ _ _
      rfl

/-- **Exercise 48.1** (O&R, p. 48), (b). There is a correlated equilibrium of the game of
Figure 48.1 in which player 3 chooses `B` and players 1 and 2 play `(T, L)` and `(B, R)` with
equal probabilities: two equally likely states, players 1 and 2 fully informed, player 3
uninformed. Its payoff profile is `(2, 2, 2)`. -/
theorem exercise_48_1_b :
    (fig48Structure {Set.univ} (isPartitionOf_univ _)).IsCE fig48 ∧
      (fig48Structure {Set.univ} (isPartitionOf_univ _)).payoff fig48 = ![2, 2, 2] := by
  refine ⟨?_, ?_⟩
  · intro i τ hτ
    fin_cases i
    · change ∑ ω, _ * fig48Payoff 0 (τ ω) ω 1 ≤ ∑ ω, _ * fig48Payoff 0 ω ω 1
      simp only [Fin.sum_univ_two, fig48Structure, mix2]
      obtain ⟨p, hp⟩ : ∃ p : Fin 2, τ 0 = p := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q : Fin 2, τ 1 = q := ⟨_, rfl⟩
      rw [hp, hq]
      fin_cases p <;> fin_cases q <;> norm_num [fig48Payoff]
    · change ∑ ω, _ * fig48Payoff 1 ω (τ ω) 1 ≤ ∑ ω, _ * fig48Payoff 1 ω ω 1
      simp only [Fin.sum_univ_two, fig48Structure, mix2]
      obtain ⟨p, hp⟩ : ∃ p : Fin 2, τ 0 = p := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q : Fin 2, τ 1 = q := ⟨_, rfl⟩
      rw [hp, hq]
      fin_cases p <;> fin_cases q <;> norm_num [fig48Payoff]
    · have hc : τ 1 = τ 0 := (isInfoMeasurable_univ_iff τ).mp hτ 1 0
      change ∑ ω, _ * fig48Payoff 2 ω ω (τ ω) ≤ ∑ ω, _ * fig48Payoff 2 ω ω 1
      simp only [Fin.sum_univ_two, fig48Structure, mix2]
      rw [hc]
      obtain ⟨p, hp⟩ : ∃ p : Fin 3, τ 0 = p := ⟨_, rfl⟩
      rw [hp]
      fin_cases p <;> norm_num [fig48Payoff]
  · funext i
    change ∑ ω, (mix2 (1 / 2) (by norm_num) (by norm_num)).1 ω * fig48Payoff i ω ω 1 = _
    simp only [Fin.sum_univ_two, mix2]
    fin_cases i <;> norm_num [fig48Payoff]

/-- **Exercise 48.1** (O&R, p. 48), (c), formal content. Player 3 prefers not to have the
information that players 1 and 2 use to coordinate: if player 3 is also told the state
(partition `{{0}, {1}}`), the strategies of (b) are no longer a correlated equilibrium (choosing
`A` in state `0` and `C` in state `1` gives her `3 > 2`), whereas without the information she
gets `2`, more than her payoff `0` in every pure strategy Nash equilibrium. -/
theorem exercise_48_1_c :
    ¬(fig48Structure (Set.range fun ω => {ω}) (isPartitionOf_range_singleton _)).IsCE fig48 ∧
      (fig48Structure {Set.univ} (isPartitionOf_univ _)).payoff fig48 2 = 2 ∧
      ∀ a, (StrategicGame.ofPayoff fig48).IsNashEquilibrium a → fig48.payoff 2 a = 0 := by
  refine ⟨fun h => ?_, by rw [exercise_48_1_b.2]; rfl, fun a ha => ?_⟩
  · have := h 2 (fun ω => if ω = 0 then (0 : Fin 3) else (2 : Fin 3))
      (isInfoMeasurable_range_singleton _)
    change ∑ ω, _ * fig48Payoff 2 ω ω (if ω = 0 then (0 : Fin 3) else (2 : Fin 3)) ≤
      ∑ ω, _ * fig48Payoff 2 ω ω 1 at this
    simp only [Fin.sum_univ_two, fig48Structure, mix2] at this
    norm_num [fig48Payoff] at this
  · have hv : (fun i => fig48.payoff i a) ∈
        {v : Fin 3 → ℝ | ∃ a, (StrategicGame.ofPayoff fig48).IsNashEquilibrium a ∧
          (fun i => fig48.payoff i a) = v} := ⟨a, ha, rfl⟩
    rw [exercise_48_1_a] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h | h | h <;> simpa using congrFun h 2

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Evolutionarily stable strategies

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.4 (pp. 48-51): the general
theory. The examples (Hawk-Dove, Figure 50.2, Exercise 51.1) are in `EvolutionaryExamples.lean`.

* **The symmetric game** (claim 3.4 (a)). For any set `B` and any `u : B → B → ℝ`,
  `essGame u` is the two-player game `⟨{1, 2}, (B, B), (uᵢ)⟩` with `u₁(a, b) = u(a, b)` and
  `u₂(a, b) = u(b, a)`; it is symmetric in the sense of project 01 (`StrategicGame.IsSymmetric`),
  and every game whose preferences are represented by such payoffs is `essGame u`
  (`essGame_eq_of_isPayoffRep`).
* **Definition 49.1.** `IsESS u b*`: `(b*, b*)` is a Nash equilibrium (`u(b, b*) ≤ u(b*, b*)`
  for all `b`) and `u(b, b) < u(b*, b)` for every `b ≠ b*` with `u(b, b*) = u(b*, b*)`;
  `definition_49_1` is the book's wording (Nash equilibrium of `essGame u`, best responses), and
  `definition_49_1_symmetric` uses project 01's `IsSymmetricEquilibrium`.
* **The invasion argument** (claims 3.4 (b)-(d)). The payoffs of mutants and non-mutants when a
  fraction `ε` of the population are mutants (`essMutantPayoff`, `essIncumbentPayoff`); every
  mutant `b ≠ b*` earns less than `b*` for all sufficiently small `ε > 0` (the bound depending
  on `b`) iff the two-case condition holds (`claim_3_4_c`) iff `b*` is an ESS (`claim_3_4_d`,
  `isESS_iff_invasion`). The bound cannot in general be chosen independently of `b`
  (`claim_3_4_c_not_uniform`).
* **Mixed strategies** (claim 3.4 (e)). For a finite set `X` and `v : X → X → ℝ`,
  `essMixedPayoff v` is the bilinear extension of `v` to `Δ(X)`; the mixed extension of
  `essGame v` is `essGame (essMixedPayoff v)` (`mixedExtGame_essPayoffTable`), so ESSs of
  `essMixedPayoff v` are the book's ESSs with `B = Δ(X)`. A symmetric mixed strategy Nash
  equilibrium `(p, p)` makes every action in the support of `p` a best response to `p`
  (`essMixedPayoff_degenerate_eq_of_mem_support`).
* **Strict and nonstrict equilibria** (claims 3.4 (g), (h)): a strict symmetric equilibrium
  strategy is an ESS; in a game with a constant payoff every `(b, b)` is a Nash equilibrium and
  there is no ESS, both for two pure actions and for the mixed strategies over them.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

variable {B : Type*}

/-! ### The symmetric game (claim 3.4 (a)) -/

/-- The payoff table of the symmetric game: `u₁(a, b) = u(a, b)`, `u₂(a, b) = u(b, a)`. -/
def essPayoffTable (u : B → B → ℝ) : NormalForm (Fin 2) fun _ => B :=
  payoffTable u fun a b => u b a

/-- **Claim** (O&R, §3.4, p. 49). The two-player symmetric strategic game
`⟨{1, 2}, (B, B), (uᵢ)⟩` with `u₁(a, b) = u(a, b)` and `u₂(a, b) = u(b, a)`. -/
def essGame (u : B → B → ℝ) : StrategicGame (Fin 2) fun _ => B :=
  StrategicGame.ofPayoff (essPayoffTable u)

/-- **Claim** (O&R, §3.4, p. 49). The game `essGame u` is a symmetric strategic game
(Exercise 20.4) whose preferences are represented by `u₁(a, b) = u(a, b)` and
`u₂(a, b) = u(b, a)`. -/
theorem claim_3_4_a (u : B → B → ℝ) :
    (essGame u).IsSymmetric ∧ (essGame u).IsPayoffRep (essPayoffTable u).payoff ∧
      (∀ a b, (essPayoffTable u).payoff 0 (prof2 a b) = u a b) ∧
      ∀ a b, (essPayoffTable u).payoff 1 (prof2 a b) = u b a :=
  ⟨isSymmetric_ofPayoff_payoffTable u, StrategicGame.ofPayoff_isPayoffRep _, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- Every two-player game with action sets `(B, B)` whose preferences are represented by
`u₁(a, b) = u(a, b)` and `u₂(a, b) = u(b, a)` is `essGame u`. -/
theorem essGame_eq_of_isPayoffRep (G : StrategicGame (Fin 2) fun _ => B) (u : B → B → ℝ)
    (h : G.IsPayoffRep fun i a => if i = 0 then u (a 0) (a 1) else u (a 1) (a 0)) :
    G = essGame u :=
  (G.isPayoffRep_iff_eq_ofPayoff _).mp h

/-- Nash equilibria of the symmetric game: `(x, y)` is a Nash equilibrium iff `x` is a best
response to `y` and `y` is a best response to `x`, both for the payoff `u`. -/
theorem essGame_isNashEquilibrium_iff (u : B → B → ℝ) (x y : B) :
    (essGame u).IsNashEquilibrium (prof2 x y) ↔ (∀ x', u x' y ≤ u x y) ∧ ∀ y', u y' x ≤ u y x :=
  isNashEquilibrium_payoffTable_iff _ _ x y

/-- `(b*, b*)` is a Nash equilibrium of the symmetric game iff `u(b, b*) ≤ u(b*, b*)` for all
`b`. -/
theorem essGame_isNashEquilibrium_diag_iff (u : B → B → ℝ) (bs : B) :
    (essGame u).IsNashEquilibrium (prof2 bs bs) ↔ ∀ b, u b bs ≤ u bs bs := by
  rw [essGame_isNashEquilibrium_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- The symmetric equilibria (project 01, Exercise 20.4) of the symmetric game are the profiles
`(b*, b*)` with `u(b, b*) ≤ u(b*, b*)` for all `b`. -/
theorem essGame_isSymmetricEquilibrium_iff (u : B → B → ℝ) (bs : B) :
    (essGame u).IsSymmetricEquilibrium (prof2 bs bs) ↔ ∀ b, u b bs ≤ u bs bs :=
  ⟨fun h => (essGame_isNashEquilibrium_diag_iff u bs).mp h.1,
    fun h => ⟨(essGame_isNashEquilibrium_diag_iff u bs).mpr h, rfl⟩⟩

/-! ### Definition 49.1 -/

/-- **Definition 49.1** (O&R, p. 49). An *evolutionarily stable strategy* (ESS) of the symmetric
game `⟨{1, 2}, (B, B), (uᵢ)⟩` with `u₁(a, b) = u₂(b, a) = u(a, b)`: an action `b* ∈ B` such that
`(b*, b*)` is a Nash equilibrium, i.e. `u(b, b*) ≤ u(b*, b*)` for all `b`, and
`u(b, b) < u(b*, b)` for every best response `b ≠ b*` to `b*`, i.e. every `b ≠ b*` with
`u(b, b*) = u(b*, b*)`. -/
def IsESS (u : B → B → ℝ) (bs : B) : Prop :=
  (∀ b, u b bs ≤ u bs bs) ∧ ∀ b, b ≠ bs → u b bs = u bs bs → u b b < u bs b

/-- **Definition 49.1** (O&R, p. 49), as printed: `b*` is an ESS iff `(b*, b*)` is a Nash
equilibrium of the symmetric game and `u(b, b) < u(b*, b)` for every best response `b ∈ B` to
`b*` with `b ≠ b*`. -/
theorem definition_49_1 (u : B → B → ℝ) (bs : B) :
    IsESS u bs ↔ (essGame u).IsNashEquilibrium (prof2 bs bs) ∧
      ∀ b, (∀ b', u b' bs ≤ u b bs) → b ≠ bs → u b b < u bs b := by
  rw [essGame_isNashEquilibrium_diag_iff]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun b hbr hne => h2 b hne (le_antisymm (h1 b) (hbr bs))⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun b hne heq => h2 b (fun b' => heq ▸ h1 b') hne⟩⟩

/-- **Definition 49.1** (O&R, p. 49) with project 01's symmetric equilibrium: `b*` is an ESS iff
`(b*, b*)` is a symmetric equilibrium of the symmetric game and every mutant `b ≠ b*` that does
as well as `b*` against `b*` does worse against itself than `b*` does against it. -/
theorem definition_49_1_symmetric (u : B → B → ℝ) (bs : B) :
    IsESS u bs ↔ (essGame u).IsSymmetricEquilibrium (prof2 bs bs) ∧
      ∀ b, b ≠ bs → u b bs = u bs bs → u b b < u bs b := by
  rw [essGame_isSymmetricEquilibrium_iff]
  rfl

/-- An ESS is a symmetric Nash equilibrium strategy. -/
theorem IsESS.isNE {u : B → B → ℝ} {bs : B} (h : IsESS u bs) : ∀ b, u b bs ≤ u bs bs := h.1

/-! ### The invasion argument (claims 3.4 (b)-(d)) -/

/-- The average payoff `(1 - ε) u(b, b*) + ε u(b, b)` of a mutant following `b` when a fraction
`ε` of the population are mutants and the rest follow `b*` (O&R, p. 49). -/
def essMutantPayoff (u : B → B → ℝ) (bs b : B) (ε : ℝ) : ℝ := (1 - ε) * u b bs + ε * u b b

/-- The average payoff `(1 - ε) u(b*, b*) + ε u(b*, b)` of a non-mutant following `b*` when a
fraction `ε` of the population are mutants following `b` (O&R, p. 49). -/
def essIncumbentPayoff (u : B → B → ℝ) (bs b : B) (ε : ℝ) : ℝ := (1 - ε) * u bs bs + ε * u bs b

/-- **Claim** (O&R, §3.4, p. 49). When a fraction `ε` of the population are mutants following
`b` and the rest follow `b*`, an organism meets a non-mutant with probability `1 - ε` and a
mutant with probability `ε`; its average payoff is the expectation of `u(a, ·)` under this
distribution, which is `(1 - ε) u(b, b*) + ε u(b, b)` for a mutant and
`(1 - ε) u(b*, b*) + ε u(b*, b)` for a non-mutant. -/
theorem claim_3_4_b (u : B → B → ℝ) (bs b : B) (ε : ℝ) :
    essMutantPayoff u bs b ε = ∑ k : Fin 2, ![1 - ε, ε] k * u b (![bs, b] k) ∧
      essIncumbentPayoff u bs b ε = ∑ k : Fin 2, ![1 - ε, ε] k * u bs (![bs, b] k) := by
  simp [essMutantPayoff, essIncumbentPayoff, Fin.sum_univ_two]

/-- The elementary fact behind claim 3.4 (c): `(1 - ε) x + ε y < 0` for all sufficiently small
`ε > 0` iff `x < 0`, or `x = 0` and `y < 0`. -/
theorem essSmallEps_iff (x y : ℝ) :
    (∃ e > 0, ∀ ε, 0 < ε → ε < e → (1 - ε) * x + ε * y < 0) ↔ x < 0 ∨ (x = 0 ∧ y < 0) := by
  constructor
  · rintro ⟨e, he, h⟩
    rcases lt_trichotomy x 0 with hx | hx | hx
    · exact Or.inl hx
    · refine Or.inr ⟨hx, ?_⟩
      have h1 := h (e / 2) (by linarith) (by linarith)
      rw [hx, mul_zero, zero_add] at h1
      by_contra hy
      exact absurd h1 (not_lt.mpr (mul_nonneg (by linarith) (not_lt.mp hy)))
    · exfalso
      have hpos : 0 < 2 * (x + |y|) := by linarith [abs_nonneg y]
      set ε := min (e / 2) (x / (2 * (x + |y|))) with hεdef
      have hε0 : 0 < ε := lt_min (by linarith) (div_pos hx hpos)
      have hε1 : ε < e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hε2 : ε * (2 * (x + |y|)) ≤ x := (le_div_iff₀ hpos).mp (min_le_right _ _)
      have hy : ε * (-|y|) ≤ ε * y := mul_le_mul_of_nonneg_left (neg_abs_le y) hε0.le
      have := h ε hε0 hε1
      nlinarith
  · rintro (hx | ⟨rfl, hy⟩)
    · have hpos : 0 < -x + |y| := by linarith [abs_nonneg y]
      refine ⟨-x / (-x + |y|), div_pos (by linarith) hpos, fun ε h0 h1 => ?_⟩
      have h2 : ε * (-x + |y|) < -x := (lt_div_iff₀ hpos).mp h1
      have hy : ε * y ≤ ε * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) h0.le
      nlinarith
    · refine ⟨1, one_pos, fun ε h0 _ => ?_⟩
      rw [mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg h0 hy

/-- A mutant does worse than a non-mutant iff `(1 - ε)(u(b, b*) - u(b*, b*)) +
ε (u(b, b) - u(b*, b)) < 0`. -/
theorem essMutant_lt_iff (u : B → B → ℝ) (bs b : B) (ε : ℝ) :
    essMutantPayoff u bs b ε < essIncumbentPayoff u bs b ε ↔
      (1 - ε) * (u b bs - u bs bs) + ε * (u b b - u bs b) < 0 := by
  have h : essMutantPayoff u bs b ε - essIncumbentPayoff u bs b ε =
      (1 - ε) * (u b bs - u bs bs) + ε * (u b b - u bs b) := by
    simp only [essMutantPayoff, essIncumbentPayoff]
    ring
  rw [← h, sub_neg]

/-- **Claim** (O&R, §3.4, p. 49). For every mutant `b ≠ b*`, the mutant's average payoff is
below the non-mutants' for all sufficiently small mutant shares `ε > 0` (the bound `ε̄` may
depend on `b`) iff for every `b ≠ b*` either `u(b, b*) < u(b*, b*)`, or
`u(b, b*) = u(b*, b*)` and `u(b, b) < u(b*, b)`. -/
theorem claim_3_4_c (u : B → B → ℝ) (bs : B) :
    (∀ b, b ≠ bs → ∃ e > 0, ∀ ε, 0 < ε → ε < e →
        essMutantPayoff u bs b ε < essIncumbentPayoff u bs b ε) ↔
      ∀ b, b ≠ bs → u b bs < u bs bs ∨ (u b bs = u bs bs ∧ u b b < u bs b) := by
  refine forall_congr' fun b => imp_congr_right fun _ => ?_
  simp only [essMutant_lt_iff]
  rw [essSmallEps_iff, sub_neg, sub_eq_zero, sub_neg]

/-- **Claim** (O&R, §3.4, p. 49). The two-case condition of claim 3.4 (c) is Definition 49.1:
it holds for every `b ≠ b*` iff `b*` is an ESS. -/
theorem claim_3_4_d (u : B → B → ℝ) (bs : B) :
    (∀ b, b ≠ bs → u b bs < u bs bs ∨ (u b bs = u bs bs ∧ u b b < u bs b)) ↔ IsESS u bs := by
  constructor
  · intro H
    refine ⟨fun b => ?_, fun b hne heq => ?_⟩
    · by_cases hb : b = bs
      · rw [hb]
      · exact (H b hb).elim le_of_lt fun h => h.1.le
    · exact ((H b hne).resolve_left (by rw [heq]; exact lt_irrefl _)).2
  · rintro ⟨h1, h2⟩ b hne
    exact (h1 b).lt_or_eq.imp id fun heq => ⟨heq, h2 b hne heq⟩

/-- **Claims 3.4 (c), (d)** (O&R, p. 49): `b*` is an ESS iff every mutant `b ≠ b*` earns less
than `b*` when its population share `ε > 0` is small enough. -/
theorem isESS_iff_invasion (u : B → B → ℝ) (bs : B) :
    IsESS u bs ↔ ∀ b, b ≠ bs → ∃ e > 0, ∀ ε, 0 < ε → ε < e →
      essMutantPayoff u bs b ε < essIncumbentPayoff u bs b ε := by
  rw [claim_3_4_c, claim_3_4_d]

/-- The payoff on `ℕ` used to show that the invasion bound of claim 3.4 (c) depends on the
mutant: `u(0, 0) = 0`, `u(b, 0) = -1/(b + 1)` and `u(b, b) = 1` for `b ≠ 0`, `0` otherwise. -/
noncomputable def essNatU : ℕ → ℕ → ℝ := fun a b =>
  if a = b then (if a = 0 then 0 else 1) else if b = 0 then -1 / ((a : ℝ) + 1) else 0

/-- **Claim** (O&R, §3.4, p. 49): in claim 3.4 (c) the bound `ε̄` on the mutant share must be
allowed to depend on the mutant `b`. For `essNatU` the action `0` is an ESS, but no single
`ε̄ > 0` works for all mutants. -/
theorem claim_3_4_c_not_uniform :
    IsESS essNatU 0 ∧ ¬∃ e > 0, ∀ b, b ≠ 0 → ∀ ε, 0 < ε → ε < e →
      essMutantPayoff essNatU 0 b ε < essIncumbentPayoff essNatU 0 b ε := by
  have hb0 : ∀ b : ℕ, b ≠ 0 → essNatU b 0 = -1 / ((b : ℝ) + 1) := fun b hb => by
    simp [essNatU, hb]
  have h00 : essNatU 0 0 = 0 := by simp [essNatU]
  refine ⟨⟨fun b => ?_, fun b hb heq => ?_⟩, ?_⟩
  · by_cases hb : b = 0
    · rw [hb]
    · rw [hb0 b hb, h00]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  · rw [hb0 b hb, h00] at heq
    have : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    rw [div_eq_zero_iff] at heq
    rcases heq with h | h <;> linarith
  · rintro ⟨e, he, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / e)
    have h1 := h (n + 1) (Nat.succ_ne_zero n) (e / 2) (by linarith) (by linarith)
    have hnn : essNatU (n + 1) (n + 1) = 1 := by simp [essNatU]
    have h0n : essNatU 0 (n + 1) = 0 := by simp [essNatU]
    simp only [essMutantPayoff, essIncumbentPayoff, hb0 (n + 1) (Nat.succ_ne_zero n), hnn, h00,
      h0n] at h1
    push_cast at h1
    have hpos : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have hne : 2 < (n : ℝ) * e := (div_lt_iff₀ he).mp hn
    set t := 1 / ((n : ℝ) + 1 + 1) with ht
    have ht0 : 0 < t := by positivity
    have htl : t * ((n : ℝ) + 1 + 1) = 1 := by rw [ht]; field_simp
    have hneg : -1 / ((n : ℝ) + 1 + 1) = -t := by rw [ht, neg_div]
    rw [hneg] at h1
    nlinarith

/-! ### Strict and nonstrict equilibria (claims 3.4 (g), (h)) -/

/-- **Claim** (O&R, §3.4, p. 50). If `(b*, b*)` is a strict symmetric equilibrium, i.e.
`u(b, b*) < u(b*, b*)` for every `b ≠ b*`, then `b*` is an ESS. -/
theorem claim_3_4_g (u : B → B → ℝ) (bs : B) (h : ∀ b, b ≠ bs → u b bs < u bs bs) :
    IsESS u bs :=
  (claim_3_4_d u bs).mp fun b hb => Or.inl (h b hb)

/-- **Claim** (O&R, §3.4, p. 50), in the book's words: if `(b*, b*)` is a Nash equilibrium of the
symmetric game and no strategy other than `b*` is a best response to `b*`, then `b*` is an
ESS. -/
theorem claim_3_4_g_bestResponse (u : B → B → ℝ) (bs : B)
    (hNE : (essGame u).IsSymmetricEquilibrium (prof2 bs bs))
    (huniq : ∀ b, (∀ b', u b' bs ≤ u b bs) → b = bs) : IsESS u bs := by
  rw [essGame_isSymmetricEquilibrium_iff] at hNE
  refine ⟨hNE, fun b hne heq => absurd (huniq b fun b' => heq ▸ hNE b') hne⟩

/-- In a symmetric game with a constant payoff and at least two actions, every `(b, b)` is a
symmetric Nash equilibrium and no action is an ESS. -/
theorem essConst_noESS [Nontrivial B] (k : ℝ) :
    (∀ b : B, (essGame fun _ _ : B => k).IsSymmetricEquilibrium (prof2 b b)) ∧
      ∀ b : B, ¬IsESS (fun _ _ => k) b := by
  refine ⟨fun b => (essGame_isSymmetricEquilibrium_iff _ b).mpr fun _ => le_rfl,
    fun b h => ?_⟩
  obtain ⟨b', hb'⟩ := exists_ne b
  exact lt_irrefl k (h.2 b' hb' rfl)

/-- **Claim** (O&R, §3.4, p. 50). A nonstrict equilibrium strategy need not be an ESS: in the
symmetric game with two actions and `u(a, b) = 1` for all `(a, b)`, every `(b, b)` is a Nash
equilibrium and no action is an ESS. -/
theorem claim_3_4_h :
    (∀ b : Fin 2, (essGame fun _ _ : Fin 2 => (1 : ℝ)).IsSymmetricEquilibrium (prof2 b b)) ∧
      ∀ b : Fin 2, ¬IsESS (fun _ _ => (1 : ℝ)) b :=
  essConst_noESS 1

/-! ### Mixed strategies (claim 3.4 (e)) -/

variable {X : Type*} [Fintype X]

/-- The bilinear extension `u(p, q) = Σ_{a, b} p(a) q(b) v(a, b)` of a payoff `v : X → X → ℝ`
to mixed strategies (O&R, p. 49: "`B` is the set of mixed strategies over some finite set"). -/
noncomputable def essMixedPayoff (v : X → X → ℝ) (p q : MixedStrategy X) : ℝ :=
  ∑ a, ∑ b, p.1 a * q.1 b * v a b

/-- The payoff of a pure action `a` against `q`: `u(e(a), q) = Σ_b q(b) v(a, b)`. -/
theorem essMixedPayoff_degenerate_left [DecidableEq X] (v : X → X → ℝ) (a : X)
    (q : MixedStrategy X) : essMixedPayoff v (degenerate a) q = ∑ b, q.1 b * v a b := by
  simp [essMixedPayoff, pureMixed, ite_mul, Finset.sum_ite_eq']

/-- The payoff of `p` against a pure action `b`: `u(p, e(b)) = Σ_a p(a) v(a, b)`. -/
theorem essMixedPayoff_degenerate_right [DecidableEq X] (v : X → X → ℝ) (p : MixedStrategy X)
    (b : X) : essMixedPayoff v p (degenerate b) = ∑ a, p.1 a * v a b := by
  simp [essMixedPayoff, pureMixed, mul_ite, ite_mul, Finset.sum_ite_eq']

/-- Linearity in the first argument: `u(p, q) = Σ_a p(a) u(e(a), q)`. -/
theorem essMixedPayoff_eq_sum_left [DecidableEq X] (v : X → X → ℝ) (p q : MixedStrategy X) :
    essMixedPayoff v p q = ∑ a, p.1 a * essMixedPayoff v (degenerate a) q := by
  simp_rw [essMixedPayoff_degenerate_left]
  rw [essMixedPayoff]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Linearity in the second argument: `u(p, q) = Σ_b q(b) u(p, e(b))`. -/
theorem essMixedPayoff_eq_sum_right [DecidableEq X] (v : X → X → ℝ) (p q : MixedStrategy X) :
    essMixedPayoff v p q = ∑ b, q.1 b * essMixedPayoff v p (degenerate b) := by
  simp_rw [essMixedPayoff_degenerate_right]
  rw [essMixedPayoff]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Claim** (O&R, §3.4, p. 49). With `B` the set of mixed strategies over a finite set `X`,
the payoff `u` is the bilinear extension of the payoff on `X`: it agrees with `v` on degenerate
strategies, it is linear in each argument, and the mixed extension (Definition 32.1) of the
symmetric game with payoff `v` is the symmetric game with payoff `u`. -/
theorem claim_3_4_e [DecidableEq X] (v : X → X → ℝ) :
    (∀ a b, essMixedPayoff v (degenerate a) (degenerate b) = v a b) ∧
      (∀ p q, essMixedPayoff v p q = ∑ a, p.1 a * essMixedPayoff v (degenerate a) q) ∧
      (∀ p q, essMixedPayoff v p q = ∑ b, q.1 b * essMixedPayoff v p (degenerate b)) ∧
      mixedExtGame (essPayoffTable v) = essGame (essMixedPayoff v) := by
  refine ⟨fun a b => ?_, essMixedPayoff_eq_sum_left v, essMixedPayoff_eq_sum_right v, ?_⟩
  · rw [essMixedPayoff_degenerate_left]
    simp [pureMixed, ite_mul]
  · have hpay : ∀ i α, expectedPayoff (essPayoffTable v) α i =
        (essPayoffTable (essMixedPayoff v)).payoff i α := by
      intro i α
      have h := expectedPayoff_payoffTable v (fun a b => v b a) α
      fin_cases i
      · exact h.1
      · refine h.2.trans ?_
        change _ = essMixedPayoff v (α 1) (α 0)
        unfold essMixedPayoff
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    unfold mixedExtGame essGame
    conv_rhs => rw [show essPayoffTable (essMixedPayoff v) =
      ⟨(essPayoffTable (essMixedPayoff v)).payoff⟩ from rfl]
    congr 1
    congr 1
    funext i α
    exact hpay i α

/-- The mixed extension of the symmetric game with payoff `v` is the symmetric game with the
bilinear payoff `essMixedPayoff v` (O&R, p. 49). -/
theorem mixedExtGame_essPayoffTable (v : X → X → ℝ) :
    mixedExtGame (essPayoffTable v) = essGame (essMixedPayoff v) := by
  classical
  exact (claim_3_4_e v).2.2.2

/-- Mixed strategy Nash equilibria (Definition 32.3) of the symmetric game with payoff `v` are
the Nash equilibria of the symmetric game with the bilinear payoff `essMixedPayoff v`. -/
theorem isMixedNE_essPayoffTable_iff (v : X → X → ℝ)
    (α : MixedProfile fun _ : Fin 2 => X) :
    IsMixedNE (essPayoffTable v) α ↔ (essGame (essMixedPayoff v)).IsNashEquilibrium α := by
  rw [IsMixedNE, mixedExtGame_essPayoffTable]

/-- The symmetric mixed strategy Nash equilibria of the symmetric game with payoff `v` are the
profiles `(p, p)` with `u(q, p) ≤ u(p, p)` for every mixed strategy `q`. -/
theorem isMixedNE_essPayoffTable_symm_iff (v : X → X → ℝ)
    (α : MixedProfile fun _ : Fin 2 => X) :
    IsMixedNE (essPayoffTable v) α ∧ α 0 = α 1 ↔
      ∃ p, α = prof2 p p ∧ ∀ q, essMixedPayoff v q p ≤ essMixedPayoff v p p := by
  rw [isMixedNE_essPayoffTable_iff]
  constructor
  · rintro ⟨h, h01⟩
    refine ⟨α 0, ?_, ?_⟩
    · rw [eq_prof2 α, ← h01]
      rfl
    · rw [eq_prof2 α, ← h01, essGame_isNashEquilibrium_diag_iff] at h
      exact h
  · rintro ⟨p, rfl, h⟩
    exact ⟨(essGame_isNashEquilibrium_diag_iff _ p).mpr h, rfl⟩

/-- In a symmetric mixed strategy equilibrium `(p, p)` every action in the support of `p` is a
best response to `p` (Lemma 33.2): `u(e(a), p) = u(p, p)` whenever `p(a) > 0`. -/
theorem essMixedPayoff_degenerate_eq_of_mem_support [DecidableEq X] (v : X → X → ℝ)
    {p : MixedStrategy X} (h : ∀ q, essMixedPayoff v q p ≤ essMixedPayoff v p p) {a : X}
    (ha : 0 < p.1 a) : essMixedPayoff v (degenerate a) p = essMixedPayoff v p p := by
  set U := essMixedPayoff v p p
  have hsum : ∑ x, p.1 x * (U - essMixedPayoff v (degenerate x) p) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.2.2, one_mul]
    rw [← essMixedPayoff_eq_sum_left]
    exact sub_self U
  have hnn : ∀ x ∈ Finset.univ, 0 ≤ p.1 x * (U - essMixedPayoff v (degenerate x) p) :=
    fun x _ => mul_nonneg (p.2.1 x) (sub_nonneg.mpr (h _))
  have hx := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum a (Finset.mem_univ a)
  rcases mul_eq_zero.mp hx with h0 | h0
  · exact absurd h0 ha.ne'
  · linarith

omit [Fintype X] in
/-- **Claim** (O&R, §3.4, p. 50), for mixed strategies: in the symmetric game over mixed
strategies on two actions with the constant payoff `1`, every `(p, p)` is a Nash equilibrium and
no mixed strategy is an ESS. -/
theorem claim_3_4_h_mixed :
    (∀ p : MixedStrategy (Fin 2),
        (essGame (essMixedPayoff fun _ _ : Fin 2 => (1 : ℝ))).IsSymmetricEquilibrium (prof2 p p)) ∧
      ∀ p : MixedStrategy (Fin 2), ¬IsESS (essMixedPayoff fun _ _ : Fin 2 => (1 : ℝ)) p := by
  have hc : essMixedPayoff (fun _ _ : Fin 2 => (1 : ℝ)) = fun _ _ => 1 := by
    funext p q
    simp only [essMixedPayoff, mul_one, ← Finset.sum_mul_sum, p.2.2, q.2.2]
  have hne : degenerate (0 : Fin 2) ≠ degenerate 1 := fun h => by
    simpa using degenerate_injective h
  have : Nontrivial (MixedStrategy (Fin 2)) := ⟨⟨_, _, hne⟩⟩
  rw [hc]
  exact essConst_noESS 1

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Evolutionarily stable strategies: examples

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.4 (pp. 49-51): Example 49.2,
the game of Figure 50.2 and Exercise 51.1. Throughout, `B` is the set of mixed strategies over a
finite set and the payoff is the bilinear extension `essMixedPayoff v` (claim 3.4 (e)).

* **Example 49.2 (Hawk-Dove).** `hawkDoveESSU c` is Figure 50.1 (action `0` = D, `1` = H).
  For `c > 1`: the unique symmetric mixed strategy Nash equilibrium is `(1 - 1/c, 1/c)`
  (`example_49_2_i`), it is the only ESS (`example_49_2_ii`), and `e(H)` is not an ESS
  (`example_49_2_iii`). For `c < 1`: the unique mixed strategy Nash equilibrium is
  `(e(H), e(H))` (`example_49_2_iv`) and `e(H)` is the only ESS (`example_49_2_v`). The case
  `c = 1`, omitted in the book, is `example_49_2_c_eq_one`: `e(H)` is the only ESS and
  `(e(H), e(H))` the only symmetric equilibrium, but there are asymmetric equilibria. For
  `c > 1` the pure game is project 01's Hawk-Dove of Figure 17.2 (`claim_3_4_f`).
* **Figure 50.2.** `rpsESSU γ`. For `0 < γ < 1` the unique symmetric mixed strategy Nash
  equilibrium is `(1/3, 1/3, 1/3)` (`claim_3_4_i`); at `γ = 1`, which the book allows, this is
  false (`claim_3_4_i_printed_false`, `claim_3_4_i_gamma_one`). The payoffs of pure mutants
  (`claim_3_4_j`) show that `(1/3, 1/3, 1/3)` is not an ESS for every `γ > 0`, and for
  `0 < γ ≤ 1` the game has a Nash equilibrium but no ESS (`claim_3_4_k`); for `γ > 1` the pure
  strategies are ESSs (`claim_3_4_k_gamma_gt_one`).
* **Exercise 51.1.** A symmetric two-action game with pairwise distinct payoffs has an ESS
  (`exercise_51_1`); it suffices that `u(a, a) ≠ u(b, a)` and `u(a, b) ≠ u(b, b)`
  (`exercise_51_1_weak`). Without such a hypothesis there may be no ESS (`claim_3_4_h_mixed`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

/-! ### Mixed strategies on two actions -/

/-- A mixed strategy on two actions is determined by the probability of the second action. -/
theorem essFinTwo_ext_one {σ τ : MixedStrategy (Fin 2)} (h : σ.1 1 = τ.1 1) : σ = τ :=
  mixedStrategy_fin_two_ext (by linarith [mixedStrategy_fin_two_one σ, mixedStrategy_fin_two_one τ])

/-- The probability of the second action lies in `[0, 1]`. -/
theorem essFinTwo_bounds (σ : MixedStrategy (Fin 2)) : 0 ≤ σ.1 1 ∧ σ.1 1 ≤ 1 :=
  ⟨σ.2.1 1, by linarith [mixedStrategy_fin_two_one σ, σ.2.1 0]⟩

/-- The bilinear payoff of a two-action symmetric game in terms of the probabilities `p(0)`,
`q(0)` of the first action. -/
theorem essFinTwo_payoff (v : Fin 2 → Fin 2 → ℝ) (p q : MixedStrategy (Fin 2)) :
    essMixedPayoff v p q = p.1 0 * q.1 0 * v 0 0 + p.1 0 * (1 - q.1 0) * v 0 1 +
      (1 - p.1 0) * q.1 0 * v 1 0 + (1 - p.1 0) * (1 - q.1 0) * v 1 1 := by
  simp only [essMixedPayoff, Fin.sum_univ_two, mixedStrategy_fin_two_one]
  ring

/-! ### Example 49.2: Hawk-Dove -/

/-- **Example 49.2** (O&R, Figure 50.1, p. 50). The Hawk-Dove game with prey value `1` and cost
of fighting `c`: `u(D, D) = 1/2`, `u(D, H) = 0`, `u(H, D) = 1`, `u(H, H) = (1 - c)/2` (action
`0` = D, `1` = H). -/
noncomputable def hawkDoveESSU (c : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 0], ![1, (1 - c) / 2]]

/-- The key identity of Example 49.2: with `p(H)`, `q(H)` the probabilities of H,
`u(p, q) = (1 - q(H))/2 + p(H)(1 - c q(H))/2`. -/
theorem hawkDoveESS_payoff (c : ℝ) (p q : MixedStrategy (Fin 2)) :
    essMixedPayoff (hawkDoveESSU c) p q = (1 - q.1 1) / 2 + p.1 1 * (1 - c * q.1 1) / 2 := by
  rw [essFinTwo_payoff, mixedStrategy_fin_two_one p, mixedStrategy_fin_two_one q]
  simp only [hawkDoveESSU, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Deviations in Hawk-Dove: `u(p', q) - u(p, q) = (p'(H) - p(H))(1 - c q(H))/2`. -/
theorem hawkDoveESS_dev (c : ℝ) (p p' q : MixedStrategy (Fin 2)) :
    essMixedPayoff (hawkDoveESSU c) p' q - essMixedPayoff (hawkDoveESSU c) p q =
      (p'.1 1 - p.1 1) * (1 - c * q.1 1) / 2 := by
  rw [hawkDoveESS_payoff, hawkDoveESS_payoff]
  ring

/-- The mixed strategy `(1 - 1/c, 1/c)` of Example 49.2 (probability `1/c` on H), for `c > 1`. -/
noncomputable def hawkDoveMixedESS (c : ℝ) (hc : 1 < c) : MixedStrategy (Fin 2) :=
  mix2 (1 - 1 / c) (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hc.le))
    (by linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ c)])

/-- The strategy `(1 - 1/c, 1/c)` plays H with probability `1/c`. -/
theorem hawkDoveMixedESS_one (c : ℝ) (hc : 1 < c) : (hawkDoveMixedESS c hc).1 1 = 1 / c := by
  change 1 - (1 - 1 / c) = 1 / c
  ring

/-- `e(H)` plays H with probability one. -/
theorem essHawk_prob_hawk : (degenerate (1 : Fin 2)).1 1 = 1 := degenerate_apply_self 1

/-- `e(D)` plays H with probability zero. -/
theorem essDove_prob_hawk : (degenerate (0 : Fin 2)).1 1 = 0 := by simp [pureMixed]

/-- For `c > 1`, `(p, p)` is a symmetric equilibrium iff `p = (1 - 1/c, 1/c)`. -/
theorem hawkDoveESS_symNE_iff {c : ℝ} (hc : 1 < c) (p : MixedStrategy (Fin 2)) :
    (∀ q, essMixedPayoff (hawkDoveESSU c) q p ≤ essMixedPayoff (hawkDoveESSU c) p p) ↔
      p = hawkDoveMixedESS c hc := by
  obtain ⟨hs0, hs1⟩ := essFinTwo_bounds p
  constructor
  · intro h
    have hH := hawkDoveESS_dev c p (degenerate 1) p
    have hD := hawkDoveESS_dev c p (degenerate 0) p
    rw [essHawk_prob_hawk] at hH
    rw [essDove_prob_hawk] at hD
    have hH' := h (degenerate 1)
    have hD' := h (degenerate 0)
    have hcs : c * p.1 1 = 1 := by
      rcases lt_trichotomy (c * p.1 1) 1 with hlt | heq | hgt
      · have h1 : p.1 1 = 1 := by nlinarith
        rw [h1] at hlt
        linarith
      · exact heq
      · have hpos : 0 < p.1 1 := by nlinarith
        nlinarith
    apply essFinTwo_ext_one
    rw [hawkDoveMixedESS_one, eq_div_iff (by linarith)]
    linarith
  · rintro rfl q
    have := hawkDoveESS_dev c (hawkDoveMixedESS c hc) q (hawkDoveMixedESS c hc)
    rw [hawkDoveMixedESS_one, mul_one_div_cancel (by linarith), sub_self, mul_zero,
      zero_div] at this
    linarith

/-- **Example 49.2** (O&R, p. 50), first claim. If `c > 1`, the Hawk-Dove game has a unique
symmetric mixed strategy Nash equilibrium, in which each player uses `(1 - 1/c, 1/c)`. -/
theorem example_49_2_i {c : ℝ} (hc : 1 < c) (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsMixedNE (essPayoffTable (hawkDoveESSU c)) α ∧ α 0 = α 1 ↔
      α = prof2 (hawkDoveMixedESS c hc) (hawkDoveMixedESS c hc) := by
  rw [isMixedNE_essPayoffTable_symm_iff]
  constructor
  · rintro ⟨p, rfl, h⟩
    rw [(hawkDoveESS_symNE_iff hc p).mp h]
  · rintro rfl
    exact ⟨_, rfl, (hawkDoveESS_symNE_iff hc _).mpr rfl⟩

/-- **Example 49.2** (O&R, p. 50), second claim. If `c > 1`, the strategy `(1 - 1/c, 1/c)` is
the only ESS: `u(p*, q) - u(q, q) = (1 - c q(H))²/(2c) > 0` for `q ≠ p*`. -/
theorem example_49_2_ii {c : ℝ} (hc : 1 < c) (p : MixedStrategy (Fin 2)) :
    IsESS (essMixedPayoff (hawkDoveESSU c)) p ↔ p = hawkDoveMixedESS c hc := by
  constructor
  · exact fun h => (hawkDoveESS_symNE_iff hc p).mp h.1
  · rintro rfl
    refine ⟨(hawkDoveESS_symNE_iff hc _).mpr rfl, fun q hne _ => ?_⟩
    have hc0 : 0 < c := by linarith
    have hd := hawkDoveESS_dev c q (hawkDoveMixedESS c hc) q
    rw [hawkDoveMixedESS_one] at hd
    have hne' : 1 - c * q.1 1 ≠ 0 := by
      intro h0
      apply hne
      apply essFinTwo_ext_one
      rw [hawkDoveMixedESS_one, eq_div_iff hc0.ne']
      linarith
    have hkey : (1 / c - q.1 1) * (1 - c * q.1 1) / 2 = (1 - c * q.1 1) ^ 2 / (2 * c) := by
      field_simp
    have hpos : 0 < (1 - c * q.1 1) ^ 2 / (2 * c) := by positivity
    linarith

/-- **Example 49.2** (O&R, p. 50). If `c > 1`, a population exclusively of hawks is not
evolutionarily stable: `e(H)` is not an ESS. -/
theorem example_49_2_iii {c : ℝ} (hc : 1 < c) :
    ¬IsESS (essMixedPayoff (hawkDoveESSU c)) (degenerate 1) := by
  intro h
  have h1 := congrArg (fun σ : MixedStrategy (Fin 2) => σ.1 1) ((example_49_2_ii hc _).mp h)
  simp only [essHawk_prob_hawk, hawkDoveMixedESS_one] at h1
  rw [eq_div_iff (by linarith), one_mul] at h1
  linarith

/-- **Example 49.2** (O&R, p. 50), third claim. If `0 < c < 1`, the Hawk-Dove game has a
unique mixed strategy Nash equilibrium (symmetric or not), in which each player uses the pure
strategy H. -/
theorem example_49_2_iv {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsMixedNE (essPayoffTable (hawkDoveESSU c)) α ↔ α = prof2 (degenerate 1) (degenerate 1) := by
  obtain ⟨p, q, rfl⟩ : ∃ p q, α = prof2 p q := ⟨α 0, α 1, eq_prof2 α⟩
  rw [isMixedNE_essPayoffTable_iff, essGame_isNashEquilibrium_iff, prof2_inj]
  obtain ⟨hp0, hp1⟩ := essFinTwo_bounds p
  obtain ⟨hq0, hq1⟩ := essFinTwo_bounds q
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := hawkDoveESS_dev c p (degenerate 1) q
    have e2 := hawkDoveESS_dev c q (degenerate 1) p
    rw [essHawk_prob_hawk] at e1 e2
    have f1 := h1 (degenerate 1)
    have f2 := h2 (degenerate 1)
    have g1 : 0 < 1 - c * q.1 1 := by nlinarith
    have g2 : 0 < 1 - c * p.1 1 := by nlinarith
    have hp : p.1 1 = 1 := by nlinarith
    have hq : q.1 1 = 1 := by nlinarith
    exact ⟨essFinTwo_ext_one (hp.trans essHawk_prob_hawk.symm),
      essFinTwo_ext_one (hq.trans essHawk_prob_hawk.symm)⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x => ?_, fun y => ?_⟩
    · have e := hawkDoveESS_dev c (degenerate 1) x (degenerate 1)
      rw [essHawk_prob_hawk] at e
      have := (essFinTwo_bounds x).2
      nlinarith
    · have e := hawkDoveESS_dev c (degenerate 1) y (degenerate 1)
      rw [essHawk_prob_hawk] at e
      have := (essFinTwo_bounds y).2
      nlinarith

/-- **Example 49.2** (O&R, p. 50), fourth claim. If `0 < c < 1`, the pure strategy H is the only
ESS. -/
theorem example_49_2_v {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (p : MixedStrategy (Fin 2)) :
    IsESS (essMixedPayoff (hawkDoveESSU c)) p ↔ p = degenerate 1 := by
  constructor
  · intro h
    have hNE : IsMixedNE (essPayoffTable (hawkDoveESSU c)) (prof2 p p) := by
      rw [isMixedNE_essPayoffTable_iff, essGame_isNashEquilibrium_diag_iff]
      exact h.1
    exact (prof2_inj.mp ((example_49_2_iv hc0 hc1 _).mp hNE)).1
  · rintro rfl
    refine claim_3_4_g _ _ fun q hq => ?_
    have e := hawkDoveESS_dev c (degenerate 1) q (degenerate 1)
    rw [essHawk_prob_hawk] at e
    have hlt : q.1 1 < 1 := lt_of_le_of_ne (essFinTwo_bounds q).2 fun h1 =>
      hq (essFinTwo_ext_one (h1.trans essHawk_prob_hawk.symm))
    nlinarith

/-- **Example 49.2** (O&R, p. 50), the case `c = 1` omitted by the book. Then H is weakly
dominant: `e(H)` is the only ESS and `(e(H), e(H))` the only symmetric mixed strategy Nash
equilibrium, but unlike the case `c < 1` it is not the only mixed strategy Nash equilibrium:
`(e(H), e(D))` is another. -/
theorem example_49_2_c_eq_one :
    (∀ p, IsESS (essMixedPayoff (hawkDoveESSU 1)) p ↔ p = degenerate 1) ∧
      (∀ α : MixedProfile fun _ : Fin 2 => Fin 2,
        IsMixedNE (essPayoffTable (hawkDoveESSU 1)) α ∧ α 0 = α 1 ↔
          α = prof2 (degenerate 1) (degenerate 1)) ∧
      IsMixedNE (essPayoffTable (hawkDoveESSU 1)) (prof2 (degenerate 1) (degenerate 0)) ∧
      (prof2 (degenerate 1) (degenerate 0) : MixedProfile fun _ : Fin 2 => Fin 2) ≠
        prof2 (degenerate 1) (degenerate 1) := by
  have hsym : ∀ p : MixedStrategy (Fin 2), (∀ q, essMixedPayoff (hawkDoveESSU 1) q p ≤
      essMixedPayoff (hawkDoveESSU 1) p p) ↔ p = degenerate 1 := by
    intro p
    obtain ⟨hs0, hs1⟩ := essFinTwo_bounds p
    constructor
    · intro h
      have e := hawkDoveESS_dev 1 p (degenerate 1) p
      rw [essHawk_prob_hawk] at e
      have := h (degenerate 1)
      have hp : p.1 1 = 1 := by nlinarith
      exact essFinTwo_ext_one (hp.trans essHawk_prob_hawk.symm)
    · rintro rfl q
      have e := hawkDoveESS_dev 1 (degenerate 1) q (degenerate 1)
      rw [essHawk_prob_hawk] at e
      linarith
  have h01 : degenerate (1 : Fin 2) ≠ degenerate 0 := fun h => by
    simpa using degenerate_injective h
  refine ⟨fun p => ⟨fun h => (hsym p).mp h.1, ?_⟩, fun α => ?_, ?_, ?_⟩
  · rintro rfl
    refine ⟨(hsym _).mpr rfl, fun q hne _ => ?_⟩
    have e := hawkDoveESS_dev 1 q (degenerate 1) q
    rw [essHawk_prob_hawk] at e
    have hlt : q.1 1 < 1 := lt_of_le_of_ne (essFinTwo_bounds q).2 fun h1 =>
      hne (essFinTwo_ext_one (h1.trans essHawk_prob_hawk.symm))
    nlinarith
  · rw [isMixedNE_essPayoffTable_symm_iff]
    constructor
    · rintro ⟨p, rfl, h⟩
      rw [(hsym p).mp h]
    · rintro rfl
      exact ⟨_, rfl, (hsym _).mpr rfl⟩
  · rw [isMixedNE_essPayoffTable_iff, essGame_isNashEquilibrium_iff]
    refine ⟨fun x => ?_, fun y => ?_⟩
    · have e := hawkDoveESS_dev 1 (degenerate 1) x (degenerate 0)
      rw [essHawk_prob_hawk, essDove_prob_hawk] at e
      have := (essFinTwo_bounds x).2
      nlinarith
    · have e := hawkDoveESS_dev 1 (degenerate 0) y (degenerate 1)
      rw [essHawk_prob_hawk, essDove_prob_hawk] at e
      linarith
  · rw [Ne, prof2_inj]
    exact fun h => h01.symm h.2

/-- **Claim** (O&R, §3.4, p. 50). If `c > 1` the pure Hawk-Dove game of Figure 50.1 "has the
same structure as" that of Figure 17.2: as an O&R strategic game (preferences) it *is* project
01's `hawkDove`, so it has the same Nash equilibria `(D, H)` and `(H, D)`. -/
theorem claim_3_4_f {c : ℝ} (hc : 1 < c) :
    essGame (hawkDoveESSU c) = hawkDove ∧
      {a | (essGame (hawkDoveESSU c)).IsNashEquilibrium a} =
        {prof2 HD.dove HD.hawk, prof2 HD.hawk HD.dove} := by
  have h : essGame (hawkDoveESSU c) = hawkDove := by
    ext i a b
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    obtain ⟨x', y', rfl⟩ : ∃ x y : Fin 2, b = prof2 x y := ⟨b 0, b 1, eq_prof2 b⟩
    fin_cases i
    · change hawkDoveESSU c x' y' ≤ hawkDoveESSU c x y ↔ hawkDoveU₁ x' y' ≤ hawkDoveU₁ x y
      fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
        norm_num [hawkDoveESSU, hawkDoveU₁] <;> linarith
    · change hawkDoveESSU c y' x' ≤ hawkDoveESSU c y x ↔ hawkDoveU₂ x' y' ≤ hawkDoveU₂ x y
      fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
        norm_num [hawkDoveESSU, hawkDoveU₂] <;> linarith
  exact ⟨h, by rw [h]; exact example_16_3⟩

/-! ### Figure 50.2: a game without an ESS -/

/-- **Claim** (O&R, Figure 50.2, p. 50). The symmetric game of Figure 50.2 with parameter `γ`:
player 1's payoffs are the rows `(γ, 1, -1)`, `(-1, γ, 1)`, `(1, -1, γ)`. -/
noncomputable def rpsESSU (γ : ℝ) : Fin 3 → Fin 3 → ℝ := ![![γ, 1, -1], ![-1, γ, 1], ![1, -1, γ]]

/-- The bilinear payoff in the game of Figure 50.2. -/
theorem rpsESS_payoff (γ : ℝ) (p q : MixedStrategy (Fin 3)) :
    essMixedPayoff (rpsESSU γ) p q =
      p.1 0 * (γ * q.1 0 + q.1 1 - q.1 2) + p.1 1 * (-q.1 0 + γ * q.1 1 + q.1 2) +
        p.1 2 * (q.1 0 - q.1 1 + γ * q.1 2) := by
  simp only [essMixedPayoff, Fin.sum_univ_three, rpsESSU]
  simp
  ring

/-- The payoffs of the pure strategies against `q` in the game of Figure 50.2. -/
theorem rpsESS_payoff_degenerate_left (γ : ℝ) (q : MixedStrategy (Fin 3)) :
    essMixedPayoff (rpsESSU γ) (degenerate 0) q = γ * q.1 0 + q.1 1 - q.1 2 ∧
      essMixedPayoff (rpsESSU γ) (degenerate 1) q = -q.1 0 + γ * q.1 1 + q.1 2 ∧
      essMixedPayoff (rpsESSU γ) (degenerate 2) q = q.1 0 - q.1 1 + γ * q.1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [rpsESS_payoff] <;> simp [pureMixed]

/-- The payoffs of `p` against the pure strategies in the game of Figure 50.2. -/
theorem rpsESS_payoff_degenerate_right (γ : ℝ) (p : MixedStrategy (Fin 3)) :
    essMixedPayoff (rpsESSU γ) p (degenerate 0) = γ * p.1 0 - p.1 1 + p.1 2 ∧
      essMixedPayoff (rpsESSU γ) p (degenerate 1) = p.1 0 + γ * p.1 1 - p.1 2 ∧
      essMixedPayoff (rpsESSU γ) p (degenerate 2) = -p.1 0 + p.1 1 + γ * p.1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [rpsESS_payoff] <;> simp [pureMixed] <;> ring

/-- The uniform strategy `(1/3, 1/3, 1/3)` puts probability `1/3` on each action. -/
theorem uniformGuess_three_apply (a : Fin 3) : (uniformGuess 3).1 a = 1 / 3 := by
  rw [uniformGuess_apply]
  norm_num

/-- Against `(1/3, 1/3, 1/3)` every mixed strategy yields `γ/3`. -/
theorem rpsESS_payoff_uniform (γ : ℝ) (q : MixedStrategy (Fin 3)) :
    essMixedPayoff (rpsESSU γ) q (uniformGuess 3) = γ / 3 := by
  rw [rpsESS_payoff]
  simp only [uniformGuess_three_apply]
  linear_combination γ / 3 * mixedStrategy_fin_three_sum q

/-- `(1/3, 1/3, 1/3)` against itself yields `γ/3`, and against a pure strategy also `γ/3`. -/
theorem rpsESS_uniform_degenerate (γ : ℝ) (a : Fin 3) :
    essMixedPayoff (rpsESSU γ) (uniformGuess 3) (degenerate a) = γ / 3 := by
  rw [essMixedPayoff_eq_sum_left]
  simp only [Fin.sum_univ_three, uniformGuess_three_apply, essMixedPayoff_degenerate_left]
  fin_cases a <;> simp [pureMixed, rpsESSU] <;> ring

/-- In the game of Figure 50.2, `((1/3, 1/3, 1/3), (1/3, 1/3, 1/3))` is a symmetric mixed
strategy Nash equilibrium for every `γ`. -/
theorem rpsESS_uniform_symNE (γ : ℝ) (q : MixedStrategy (Fin 3)) :
    essMixedPayoff (rpsESSU γ) q (uniformGuess 3) ≤
      essMixedPayoff (rpsESSU γ) (uniformGuess 3) (uniformGuess 3) := by
  rw [rpsESS_payoff_uniform, rpsESS_payoff_uniform]

/-- An auxiliary real-arithmetic step for claim 3.4 (i): for `0 < γ < 1`, a symmetric
equilibrium `(p, p)` of the game of Figure 50.2 puts positive probability on the third action.
Here `U = u(p, p)` and the hypotheses `H₀`-`H₂` say that no pure strategy does better than `p`
against `p`. -/
theorem rpsESS_pos_aux {γ p0 p1 p2 U : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1)
    (h2 : 0 ≤ p2) (hs : p0 + p1 + p2 = 1)
    (hU : U = p0 * (γ * p0 + p1 - p2) + p1 * (-p0 + γ * p1 + p2) + p2 * (p0 - p1 + γ * p2))
    (H0 : γ * p0 + p1 - p2 ≤ U) (H1 : -p0 + γ * p1 + p2 ≤ U) (H2 : p0 - p1 + γ * p2 ≤ U) :
    0 < p2 := by
  by_contra hneg
  have hp2 : p2 = 0 := le_antisymm (not_lt.mp hneg) h2
  subst hp2
  have hsum : p0 * (U - (γ * p0 + p1 - 0)) + p1 * (U - (-p0 + γ * p1 + 0)) = 0 := by
    linear_combination U * hs + hU
  have t0 : 0 ≤ p0 * (U - (γ * p0 + p1 - 0)) := mul_nonneg h0 (by linarith)
  have t1 : 0 ≤ p1 * (U - (-p0 + γ * p1 + 0)) := mul_nonneg h1 (by linarith)
  rcases h0.eq_or_lt with e0 | e0
  · subst e0
    have hp1 : p1 = 1 := by linarith
    subst hp1
    norm_num at hU H0
    linarith
  · have z0 : p0 * (U - (γ * p0 + p1 - 0)) = 0 := by linarith
    have hU0 : U - (γ * p0 + p1 - 0) = 0 := (mul_eq_zero.mp z0).resolve_left e0.ne'
    rcases h1.eq_or_lt with e1 | e1
    · subst e1
      have hp0 : p0 = 1 := by linarith
      subst hp0
      norm_num at hU H2
      linarith
    · have z1 : p1 * (U - (-p0 + γ * p1 + 0)) = 0 := by linarith
      have hU1 : U - (-p0 + γ * p1 + 0) = 0 := (mul_eq_zero.mp z1).resolve_left e1.ne'
      nlinarith [mul_pos e0 hγ0, mul_pos e1 (sub_pos.mpr hγ1)]

/-- An auxiliary real-arithmetic step for claim 3.4 (i): if every action yields the same payoff
against `p`, then `p(1) = 1/3` (for every `γ`; the determinant is `3γ² + 9`). -/
theorem rpsESS_full_aux {γ p0 p1 p2 : ℝ} (hs : p0 + p1 + p2 = 1)
    (e1 : γ * p0 + p1 - p2 = -p0 + γ * p1 + p2) (e2 : -p0 + γ * p1 + p2 = p0 - p1 + γ * p2) :
    p0 = 1 / 3 := by
  have h : (3 * γ ^ 2 + 9) * (p0 - 1 / 3) = 0 := by
    linear_combination (2 * γ) * e1 - (3 - γ) * e2 + (4 * γ - (3 - γ) * (γ - 1)) * hs
  have hpos : 3 * γ ^ 2 + 9 ≠ 0 := by positivity
  linarith [(mul_eq_zero.mp h).resolve_left hpos]

/-- The real-arithmetic core of claim 3.4 (i): for `0 < γ < 1`, if no pure strategy does better
than `p` against `p` in the game of Figure 50.2, then `p = (1/3, 1/3, 1/3)`. -/
theorem rpsESS_symNE_real {γ p0 p1 p2 U : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (h0 : 0 ≤ p0)
    (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (hs : p0 + p1 + p2 = 1)
    (hU : U = p0 * (γ * p0 + p1 - p2) + p1 * (-p0 + γ * p1 + p2) + p2 * (p0 - p1 + γ * p2))
    (H0 : γ * p0 + p1 - p2 ≤ U) (H1 : -p0 + γ * p1 + p2 ≤ U) (H2 : p0 - p1 + γ * p2 ≤ U) :
    p0 = 1 / 3 ∧ p1 = 1 / 3 ∧ p2 = 1 / 3 := by
  have pos2 := rpsESS_pos_aux hγ0 hγ1 h0 h1 h2 hs hU H0 H1 H2
  have pos0 := rpsESS_pos_aux (p0 := p1) (p1 := p2) (p2 := p0) (U := U) hγ0 hγ1 h1 h2 h0
    (by linarith)
    (by rw [hU]; ring) (by linarith) (by linarith) (by linarith)
  have pos1 := rpsESS_pos_aux (p0 := p2) (p1 := p0) (p2 := p1) (U := U) hγ0 hγ1 h2 h0 h1
    (by linarith)
    (by rw [hU]; ring) (by linarith) (by linarith) (by linarith)
  have hsum : p0 * (U - (γ * p0 + p1 - p2)) + p1 * (U - (-p0 + γ * p1 + p2)) +
      p2 * (U - (p0 - p1 + γ * p2)) = 0 := by
    linear_combination U * hs + hU
  have t0 : 0 ≤ p0 * (U - (γ * p0 + p1 - p2)) := mul_nonneg h0 (by linarith)
  have t1 : 0 ≤ p1 * (U - (-p0 + γ * p1 + p2)) := mul_nonneg h1 (by linarith)
  have t2 : 0 ≤ p2 * (U - (p0 - p1 + γ * p2)) := mul_nonneg h2 (by linarith)
  have r0 := (mul_eq_zero.mp (show p0 * (U - (γ * p0 + p1 - p2)) = 0 by linarith)).resolve_left
    pos0.ne'
  have r1 := (mul_eq_zero.mp (show p1 * (U - (-p0 + γ * p1 + p2)) = 0 by linarith)).resolve_left
    pos1.ne'
  have r2 := (mul_eq_zero.mp (show p2 * (U - (p0 - p1 + γ * p2)) = 0 by linarith)).resolve_left
    pos2.ne'
  have q0 := rpsESS_full_aux (γ := γ) hs (by linarith) (by linarith)
  have q1 := rpsESS_full_aux (γ := γ) (p0 := p1) (p1 := p2) (p2 := p0) (by linarith)
    (by linarith) (by linarith)
  exact ⟨q0, q1, by linarith⟩

/-- For `0 < γ < 1`, `(p, p)` is a symmetric equilibrium of the game of Figure 50.2 iff
`p = (1/3, 1/3, 1/3)`. -/
theorem rpsESS_symNE_iff {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (p : MixedStrategy (Fin 3)) :
    (∀ q, essMixedPayoff (rpsESSU γ) q p ≤ essMixedPayoff (rpsESSU γ) p p) ↔
      p = uniformGuess 3 := by
  constructor
  · intro h
    obtain ⟨d0, d1, d2⟩ := rpsESS_payoff_degenerate_left γ p
    have H0 := h (degenerate 0)
    have H1 := h (degenerate 1)
    have H2 := h (degenerate 2)
    rw [d0] at H0
    rw [d1] at H1
    rw [d2] at H2
    obtain ⟨q0, q1, q2⟩ := rpsESS_symNE_real hγ0 hγ1 (p.2.1 0) (p.2.1 1) (p.2.1 2)
      (mixedStrategy_fin_three_sum p) (rpsESS_payoff γ p p) H0 H1 H2
    refine Subtype.ext (fin_three_funext_iff.mpr ?_)
    simp only [uniformGuess_three_apply]
    exact ⟨q0, q1, q2⟩
  · rintro rfl q
    exact rpsESS_uniform_symNE γ q

/-- **Claim** (O&R, §3.4, pp. 50-51), corrected. For `0 < γ < 1` the game of Figure 50.2 has a
unique symmetric mixed strategy Nash equilibrium, in which each player's mixed strategy is
`(1/3, 1/3, 1/3)`. (The book allows `0 < γ ≤ 1`; see `claim_3_4_i_printed_false`.) -/
theorem claim_3_4_i {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (α : MixedProfile fun _ : Fin 2 => Fin 3) :
    IsMixedNE (essPayoffTable (rpsESSU γ)) α ∧ α 0 = α 1 ↔
      α = prof2 (uniformGuess 3) (uniformGuess 3) := by
  rw [isMixedNE_essPayoffTable_symm_iff]
  constructor
  · rintro ⟨p, rfl, h⟩
    rw [(rpsESS_symNE_iff hγ0 hγ1 p).mp h]
  · rintro rfl
    exact ⟨_, rfl, rpsESS_uniform_symNE γ⟩

/-- At `γ = 1` every pure strategy `e(k)` of Figure 50.2 gives a symmetric mixed strategy Nash
equilibrium `(e(k), e(k))`. -/
theorem claim_3_4_i_gamma_one (k : Fin 3) :
    IsMixedNE (essPayoffTable (rpsESSU 1)) (prof2 (degenerate k) (degenerate k)) := by
  rw [isMixedNE_essPayoffTable_iff, essGame_isNashEquilibrium_diag_iff]
  intro q
  obtain ⟨c0, c1, c2⟩ := rpsESS_payoff_degenerate_right 1 q
  have hs := mixedStrategy_fin_three_sum q
  have n0 := q.2.1 0
  have n1 := q.2.1 1
  have n2 := q.2.1 2
  fin_cases k
  · rw [show ((⟨0, by norm_num⟩ : Fin 3)) = 0 from rfl, c0, (claim_3_4_e _).1]
    simp only [rpsESSU]
    norm_num
    linarith
  · rw [show ((⟨1, by norm_num⟩ : Fin 3)) = 1 from rfl, c1, (claim_3_4_e _).1]
    simp only [rpsESSU]
    norm_num
    linarith
  · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, c2, (claim_3_4_e _).1]
    simp only [rpsESSU]
    norm_num
    linarith

/-- **Claim** (O&R, §3.4, pp. 50-51), printed version false. At `γ = 1`, which the book allows,
`(1/3, 1/3, 1/3)` is not the unique symmetric mixed strategy Nash equilibrium: `(e(1), e(1))`
is another. -/
theorem claim_3_4_i_printed_false :
    ¬∀ α : MixedProfile fun _ : Fin 2 => Fin 3,
      IsMixedNE (essPayoffTable (rpsESSU 1)) α ∧ α 0 = α 1 ↔
        α = prof2 (uniformGuess 3) (uniformGuess 3) := by
  intro h
  have := (h (prof2 (degenerate 0) (degenerate 0))).mp ⟨claim_3_4_i_gamma_one 0, rfl⟩
  have h0 := congrArg (fun σ : MixedStrategy (Fin 3) => σ.1 0) (prof2_inj.mp this).1
  simp only [degenerate_apply_self, uniformGuess_three_apply] at h0
  norm_num at h0

/-- **Claim** (O&R, §3.4, p. 51). In the equilibrium `((1/3, 1/3, 1/3), (1/3, 1/3, 1/3))` of
Figure 50.2 each player's payoff is `γ/3`; a mutant using a pure strategy obtains `γ/3` against
a non-mutant but `γ` against another mutant, while a non-mutant obtains `γ/3` against a mutant.
Hence for `γ > 0` the equilibrium strategy is not an ESS. -/
theorem claim_3_4_j {γ : ℝ} (hγ : 0 < γ) :
    essMixedPayoff (rpsESSU γ) (uniformGuess 3) (uniformGuess 3) = γ / 3 ∧
      (∀ k : Fin 3, essMixedPayoff (rpsESSU γ) (degenerate k) (uniformGuess 3) = γ / 3 ∧
        essMixedPayoff (rpsESSU γ) (degenerate k) (degenerate k) = γ ∧
        essMixedPayoff (rpsESSU γ) (uniformGuess 3) (degenerate k) = γ / 3) ∧
      ¬IsESS (essMixedPayoff (rpsESSU γ)) (uniformGuess 3) := by
  have hkk : ∀ k : Fin 3, essMixedPayoff (rpsESSU γ) (degenerate k) (degenerate k) = γ := by
    intro k
    rw [(claim_3_4_e _).1]
    fin_cases k <;> rfl
  refine ⟨rpsESS_payoff_uniform γ _, fun k => ⟨rpsESS_payoff_uniform γ _, hkk k,
    rpsESS_uniform_degenerate γ k⟩, fun h => ?_⟩
  have hne : degenerate (0 : Fin 3) ≠ uniformGuess 3 := fun e => by
    have h0 := congrArg (fun σ : MixedStrategy (Fin 3) => σ.1 0) e
    simp only [degenerate_apply_self, uniformGuess_three_apply] at h0
    norm_num at h0
  have := h.2 (degenerate 0) hne (by rw [rpsESS_payoff_uniform, rpsESS_payoff_uniform])
  rw [hkk, rpsESS_uniform_degenerate] at this
  linarith

/-- A pure strategy `e(a)` of Figure 50.2 is not an ESS when `0 < γ ≤ 1`: some `e(b)` does as
well as `e(a)` against `e(a)` (payoff `1 ≥ γ`) and better against itself. -/
theorem rpsESS_degenerate_not_ess {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (a b : Fin 3)
    (hab : a ≠ b) (hba : rpsESSU γ b a = 1) (haa : rpsESSU γ a a = γ) (hbb : rpsESSU γ b b = γ)
    (hab' : rpsESSU γ a b = -1) : ¬IsESS (essMixedPayoff (rpsESSU γ)) (degenerate a) := by
  intro h
  have e := (claim_3_4_e (rpsESSU γ)).1
  have h1 := h.1 (degenerate b)
  rw [e, e, hba, haa] at h1
  have hγ : γ = 1 := le_antisymm hγ1 h1
  have h2 := h.2 (degenerate b) (fun hb => hab (degenerate_injective hb).symm)
    (by rw [e, e, hba, haa, hγ])
  rw [e, e, hbb, hab'] at h2
  linarith

/-- An auxiliary real-arithmetic step for claim 3.4 (k): no strategy `p` of Figure 50.2 can be
beaten, as the book's ESS condition requires, by every action in its support. -/
theorem rpsESS_noESS_real {γ p0 p1 p2 : ℝ} (hγ : 0 < γ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1)
    (h2 : 0 ≤ p2) (hs : p0 + p1 + p2 = 1) (C0 : 0 < p0 → γ < γ * p0 - p1 + p2)
    (C1 : 0 < p1 → γ < p0 + γ * p1 - p2) (C2 : 0 < p2 → γ < -p0 + p1 + γ * p2) : False := by
  have key : p0 * (γ * p0 - p1 + p2) + p1 * (p0 + γ * p1 - p2) + p2 * (-p0 + p1 + γ * p2) =
      γ * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) := by ring
  have hsq : γ * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ γ := by
    have : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have k0 : p0 * γ ≤ p0 * (γ * p0 - p1 + p2) := by
    rcases h0.eq_or_lt with e | e
    · rw [← e, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (C0 e).le h0
  have k1 : p1 * γ ≤ p1 * (p0 + γ * p1 - p2) := by
    rcases h1.eq_or_lt with e | e
    · rw [← e, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (C1 e).le h1
  have k2 : p2 * γ ≤ p2 * (-p0 + p1 + γ * p2) := by
    rcases h2.eq_or_lt with e | e
    · rw [← e, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (C2 e).le h2
  have hγs : p0 * γ + p1 * γ + p2 * γ = γ := by linear_combination γ * hs
  rcases h0.eq_or_lt with e0 | e0
  · rcases h1.eq_or_lt with e1 | e1
    · have e2 : 0 < p2 := by linarith
      have := mul_lt_mul_of_pos_left (C2 e2) e2
      linarith
    · have := mul_lt_mul_of_pos_left (C1 e1) e1
      linarith
  · have := mul_lt_mul_of_pos_left (C0 e0) e0
    linarith

/-- **Claim** (O&R, §3.4, p. 51). Not every game that has a Nash equilibrium has an ESS: for
`0 < γ ≤ 1` the game of Figure 50.2 has a (symmetric) mixed strategy Nash equilibrium but no
ESS. -/
theorem claim_3_4_k {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∃ α, IsMixedNE (essPayoffTable (rpsESSU γ)) α) ∧
      ∀ p, ¬IsESS (essMixedPayoff (rpsESSU γ)) p := by
  refine ⟨⟨prof2 (uniformGuess 3) (uniformGuess 3),
    ((isMixedNE_essPayoffTable_symm_iff _ _).mpr ⟨_, rfl, rpsESS_uniform_symNE γ⟩).1⟩,
    fun p h => ?_⟩
  by_cases hpure : ∃ k, p = degenerate k
  · obtain ⟨k, rfl⟩ := hpure
    fin_cases k
    · exact rpsESS_degenerate_not_ess hγ0 hγ1 0 2 (by decide) rfl rfl rfl rfl h
    · exact rpsESS_degenerate_not_ess hγ0 hγ1 1 0 (by decide) rfl rfl rfl rfl h
    · exact rpsESS_degenerate_not_ess hγ0 hγ1 2 1 (by decide) rfl rfl rfl rfl h
  · simp only [not_exists] at hpure
    have C : ∀ a, 0 < p.1 a → γ < essMixedPayoff (rpsESSU γ) p (degenerate a) := by
      intro a ha
      have := h.2 _ (Ne.symm (hpure a))
        (essMixedPayoff_degenerate_eq_of_mem_support _ h.1 ha)
      rwa [(claim_3_4_e _).1, show rpsESSU γ a a = γ by fin_cases a <;> rfl] at this
    obtain ⟨c0, c1, c2⟩ := rpsESS_payoff_degenerate_right γ p
    exact rpsESS_noESS_real hγ0 (p.2.1 0) (p.2.1 1) (p.2.1 2) (mixedStrategy_fin_three_sum p)
      (fun ha => c0 ▸ C 0 ha) (fun ha => c1 ▸ C 1 ha) (fun ha => c2 ▸ C 2 ha)

/-- The bound `γ ≤ 1` in claim 3.4 (k) is needed: for `γ > 1` the pure strategy `e(1)` of
Figure 50.2 is a strict symmetric equilibrium strategy, hence an ESS. -/
theorem claim_3_4_k_gamma_gt_one {γ : ℝ} (hγ : 1 < γ) :
    IsESS (essMixedPayoff (rpsESSU γ)) (degenerate 0) := by
  refine claim_3_4_g _ _ fun q hq => ?_
  rw [(rpsESS_payoff_degenerate_right γ q).1, (claim_3_4_e _).1]
  change γ * q.1 0 - q.1 1 + q.1 2 < γ
  have hs := mixedStrategy_fin_three_sum q
  have n1 := q.2.1 1
  have n2 := q.2.1 2
  by_contra hle
  have z1 : q.1 1 = 0 := by nlinarith
  have z2 : q.1 2 = 0 := by nlinarith
  apply hq
  refine Subtype.ext (fin_three_funext_iff.mpr ⟨?_, ?_, ?_⟩)
  · simp [pureMixed]
    linarith
  · simp [pureMixed, z1]
  · simp [pureMixed, z2]

/-! ### Exercise 51.1 -/

/-- **Exercise 51.1** (O&R, p. 51), under the weaker hypothesis actually needed: in a symmetric
two-player game with two pure actions `a = 0`, `b = 1`, if `u(a, a) ≠ u(b, a)` and
`u(a, b) ≠ u(b, b)`, some mixed strategy is an ESS. If `u(a, a) > u(b, a)` then `e(a)` is a
strict equilibrium strategy, if `u(b, b) > u(a, b)` then `e(b)` is, and otherwise the mixed
strategy equalizing the payoffs of `a` and `b` is an ESS. -/
theorem exercise_51_1_weak (v : Fin 2 → Fin 2 → ℝ) (h1 : v 0 0 ≠ v 1 0) (h2 : v 0 1 ≠ v 1 1) :
    ∃ p, IsESS (essMixedPayoff v) p := by
  have d00 : (degenerate (0 : Fin 2)).1 0 = 1 := degenerate_apply_self 0
  have d10 : (degenerate (1 : Fin 2)).1 0 = 0 := by simp [pureMixed]
  rcases lt_or_gt_of_ne h1 with hA | hA
  · rcases lt_or_gt_of_ne h2 with hB | hB
    · refine ⟨degenerate 1, claim_3_4_g _ _ fun q hq => ?_⟩
      rw [essFinTwo_payoff, essFinTwo_payoff, d10]
      have hq0 : 0 < q.1 0 := lt_of_le_of_ne (q.2.1 0) fun h0 =>
        hq (mixedStrategy_fin_two_ext (h0.symm.trans d10.symm))
      nlinarith
    · set S := v 0 0 - v 1 0 + (v 1 1 - v 0 1) with hSdef
      have hS : S < 0 := by linarith
      set p0 := (v 1 1 - v 0 1) / S with hp0def
      have hp : p0 * S = v 1 1 - v 0 1 := div_mul_cancel₀ _ hS.ne
      have hp0 : 0 ≤ p0 := div_nonneg_of_nonpos (by linarith) hS.le
      have hp1 : p0 ≤ 1 := (div_le_one_of_neg hS).mpr (by linarith)
      refine ⟨mix2 p0 hp0 hp1, fun q => ?_, fun q hq _ => ?_⟩
      · rw [essFinTwo_payoff, essFinTwo_payoff, mix2_apply_zero]
        have e : q.1 0 * p0 * v 0 0 + q.1 0 * (1 - p0) * v 0 1 + (1 - q.1 0) * p0 * v 1 0 +
            (1 - q.1 0) * (1 - p0) * v 1 1 - (p0 * p0 * v 0 0 + p0 * (1 - p0) * v 0 1 +
              (1 - p0) * p0 * v 1 0 + (1 - p0) * (1 - p0) * v 1 1) =
            (q.1 0 - p0) * (p0 * S - (v 1 1 - v 0 1)) := by
          rw [hSdef]
          ring
        rw [hp, sub_self, mul_zero] at e
        linarith
      · rw [essFinTwo_payoff, essFinTwo_payoff, mix2_apply_zero]
        have hne : q.1 0 - p0 ≠ 0 := fun h0 =>
          hq (mixedStrategy_fin_two_ext (by rw [mix2_apply_zero]; linarith))
        have e : p0 * q.1 0 * v 0 0 + p0 * (1 - q.1 0) * v 0 1 + (1 - p0) * q.1 0 * v 1 0 +
            (1 - p0) * (1 - q.1 0) * v 1 1 - (q.1 0 * q.1 0 * v 0 0 +
              q.1 0 * (1 - q.1 0) * v 0 1 + (1 - q.1 0) * q.1 0 * v 1 0 +
              (1 - q.1 0) * (1 - q.1 0) * v 1 1) = -S * (q.1 0 - p0) ^ 2 := by
          rw [hSdef]
          linear_combination (p0 - q.1 0) * hp
        have : 0 < -S * (q.1 0 - p0) ^ 2 := mul_pos (by linarith) (by positivity)
        linarith
  · refine ⟨degenerate 0, claim_3_4_g _ _ fun q hq => ?_⟩
    rw [essFinTwo_payoff, essFinTwo_payoff, d00]
    have hq0 : q.1 0 < 1 := lt_of_le_of_ne (by linarith [mixedStrategy_fin_two_one q, q.2.1 1])
      fun h0 => hq (mixedStrategy_fin_two_ext (h0.trans d00.symm))
    nlinarith

/-- **Exercise 51.1** (O&R, p. 51). In every two-player symmetric strategic game in which each
player has two pure strategies and the payoffs `u(a, a)`, `u(a, b)`, `u(b, a)`, `u(b, b)` to the
four strategy profiles are different, there is a mixed strategy that is an ESS. -/
theorem exercise_51_1 (v : Fin 2 → Fin 2 → ℝ)
    (h : Injective fun x : Fin 2 × Fin 2 => v x.1 x.2) : ∃ p, IsESS (essMixedPayoff v) p := by
  refine exercise_51_1_weak v (fun e => ?_) (fun e => ?_)
  · exact absurd (congrArg Prod.fst (@h (0, 0) (1, 0) e)) (by decide)
  · exact absurd (congrArg Prod.fst (@h (0, 1) (1, 1) e)) (by decide)

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Guess the average (Exercise 35.1)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.1.2, Exercise 35.1 (p. 35).

Each of `n` people announces a number in `{1, …, K}`; a prize of `1` is split equally among the
people whose number is closest to `2/3` of the average number. We index the players by `Fin n`
and the announcements by `Fin K` (the action `k` announces `k + 1`, `gtaNum`). Multiplying all
distances by `3n`, player `j`'s distance is `gtaDev s j = |3n·aⱼ - 2 Σₖ aₖ|`
(`gtaDev_eq_dist`), the winners are `gtaWinners s` and the payoff is `gtaPayoff`; the game is
`gtaGame n K`.

* **Exercise 35.1.** For `n ≥ 2` and `K ≥ 1` the game has a unique mixed strategy Nash
  equilibrium, and it is pure: every player announces `1` (`exercise_35_1`,
  `exercise_35_1_unique`, `exercise_35_1_isMixedNE`, `exercise_35_1_pure`).
* **The proof.** (a) Against any profile of the others, a player who copies a suitable other
  player is among the winners (`gta_copy_wins`), so in equilibrium every player has a deviation
  with positive payoff, hence every support action has positive payoff. (b) If `M ≥ 2` is the
  largest announcement in any support, held by player `i`, then announcing `M - 1` instead is
  weakly better against every profile in which nobody exceeds `M`, and strictly better whenever
  `M` wins: the highest announcement never wins alone, and after lowering it `i` wins alone
  (`gta_lower_gains`). With (a) this contradicts Lemma 33.2. Existence is Proposition 33.1.
* **Corrections.** The book's "n people" needs `n ≥ 2`: with one player every mixed strategy is
  an equilibrium (`exercise_35_1_one_player`, `exercise_35_1_printed_false`); and `K ≥ 1`
  (with `K = 0` there is no strategy, `exercise_35_1_K_zero`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

variable {n K : ℕ}

/-! ### The game -/

/-- The number `k + 1 ∈ {1, …, K}` announced by player `j` in the profile `s`. -/
def gtaNum (s : Fin n → Fin K) (j : Fin n) : ℤ := ((s j : ℕ) : ℤ) + 1

/-- The sum `Σⱼ aⱼ` of the announced numbers. -/
def gtaTot (s : Fin n → Fin K) : ℤ := ∑ j, gtaNum s j

/-- `3n` times the distance between player `j`'s number and `2/3` of the average:
`|3n·aⱼ - 2 Σₖ aₖ|`. -/
def gtaDev (s : Fin n → Fin K) (j : Fin n) : ℤ := |3 * (n : ℤ) * gtaNum s j - 2 * gtaTot s|

/-- The people whose number is closest to `2/3` of the average. -/
def gtaWinners (s : Fin n → Fin K) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∀ k, gtaDev s j ≤ gtaDev s k

/-- The prize of `1` split equally among the winners. -/
noncomputable def gtaPayoff (i : Fin n) (s : Fin n → Fin K) : ℝ :=
  if i ∈ gtaWinners s then 1 / ((gtaWinners s).card : ℝ) else 0

/-- **Exercise 35.1** (O&R, p. 35). The strategic game *Guess the average*: `n` players, actions
`{1, …, K}` (as `Fin K`), payoffs `gtaPayoff`. -/
noncomputable def gtaGame (n K : ℕ) : NormalForm (Fin n) fun _ => Fin K :=
  ⟨fun i s => gtaPayoff i s⟩

/-- `gtaDev` is `3n` times the distance between `aⱼ` and `2/3` of the average `(Σₖ aₖ)/n`. -/
theorem gtaDev_eq_dist (hn : 0 < n) (s : Fin n → Fin K) (j : Fin n) :
    (gtaDev s j : ℝ) =
      3 * n * |((s j : ℕ) + 1 : ℝ) - 2 / 3 * ((∑ k, ((s k : ℕ) + 1 : ℝ)) / n)| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (0 : ℝ) ≤ 3 * n := by positivity
  rw [← abs_of_nonneg h3, ← abs_mul, gtaDev, gtaTot, gtaNum]
  push_cast
  congr 1
  simp only [gtaNum]
  push_cast
  field_simp

/-- A player wins iff her distance is minimal. -/
theorem mem_gtaWinners (s : Fin n → Fin K) (j : Fin n) :
    j ∈ gtaWinners s ↔ ∀ k, gtaDev s j ≤ gtaDev s k := by
  simp [gtaWinners]

/-- The payoffs are nonnegative. -/
theorem gtaPayoff_nonneg (i : Fin n) (s : Fin n → Fin K) : 0 ≤ gtaPayoff i s := by
  unfold gtaPayoff
  split_ifs
  · positivity
  · exact le_rfl

/-- A player has a positive payoff iff she is among the winners. -/
theorem gtaPayoff_pos_iff (i : Fin n) (s : Fin n → Fin K) :
    0 < gtaPayoff i s ↔ i ∈ gtaWinners s := by
  unfold gtaPayoff
  split_ifs with h
  · have : 0 < (gtaWinners s).card := Finset.card_pos.mpr ⟨i, h⟩
    simp only [h, iff_true]
    positivity
  · simp [h]

/-- A winner who shares the prize with another winner gets at most `1/2`. -/
theorem gtaPayoff_le_half {i j : Fin n} {s : Fin n → Fin K} (hi : i ∈ gtaWinners s)
    (hj : j ∈ gtaWinners s) (hij : j ≠ i) : gtaPayoff i s ≤ 1 / 2 := by
  have hc : 1 < (gtaWinners s).card := Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij.symm⟩
  have hc' : (2 : ℝ) ≤ (gtaWinners s).card := by exact_mod_cast hc
  simp only [gtaPayoff, hi, ↓reduceIte]
  exact one_div_le_one_div_of_le (by norm_num) hc'

/-- A player who is strictly closer than everybody else wins the whole prize. -/
theorem gtaPayoff_eq_one {i : Fin n} {s : Fin n → Fin K}
    (h : ∀ j, j ≠ i → gtaDev s i < gtaDev s j) : gtaPayoff i s = 1 := by
  have hi : i ∈ gtaWinners s := by
    rw [mem_gtaWinners]
    intro k
    by_cases hk : k = i
    · rw [hk]
    · exact (h k hk).le
  have hW : gtaWinners s = {i} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun x hx => ?_⟩
    by_contra hxi
    exact absurd ((mem_gtaWinners s x).mp hx i) (not_le.mpr (h x hxi))
  simp [gtaPayoff, hW]

/-! ### Sums over the other players -/

/-- `Σⱼ aⱼ = aᵢ + Σ_{j ≠ i} aⱼ`. -/
theorem gtaTot_eq (s : Fin n → Fin K) (i : Fin n) :
    gtaTot s = gtaNum s i + ∑ j ∈ Finset.univ.erase i, gtaNum s j :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

/-- Replacing player `i`'s action does not change the others' numbers. -/
theorem gtaNum_update_of_ne (s : Fin n → Fin K) {i j : Fin n} (b : Fin K) (h : j ≠ i) :
    gtaNum (update s i b) j = gtaNum s j := by
  simp [gtaNum, update_of_ne h]

/-- The others' total after a unilateral change by player `i`. -/
theorem gtaTot_update (s : Fin n → Fin K) (i : Fin n) (b : Fin K) :
    gtaTot (update s i b) = ((b : ℕ) : ℤ) + 1 + ∑ j ∈ Finset.univ.erase i, gtaNum s j := by
  rw [gtaTot_eq _ i]
  congr 1
  · simp [gtaNum]
  · exact Finset.sum_congr rfl fun j hj => gtaNum_update_of_ne s b (Finset.ne_of_mem_erase hj)

/-! ### Copying a suitable player wins -/

/-- Against any profile of the others (`n ≥ 2`), player `i` is among the winners if she copies
the number of the other player `k` whose number is closest to the fixed point
`2 Σ_{j ≠ i} aⱼ / (3n - 2)`. -/
theorem gta_copy_wins (hn : 2 ≤ n) (s : Fin n → Fin K) (i : Fin n) :
    ∃ k, k ≠ i ∧ i ∈ gtaWinners (update s i (s k)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ j ∈ Finset.univ.erase i, gtaNum s j := ⟨_, rfl⟩
  set p : Fin n → ℤ := fun j => (3 * (n : ℤ) - 2) * gtaNum s j - 2 * T with hp
  have hne : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (fun j => |p j|) hne
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  refine ⟨k, hki, (mem_gtaWinners _ _).mpr fun j => ?_⟩
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have htot : gtaTot (update s i (s k)) = gtaNum s k + T := by
    rw [gtaTot_update, hT]
    rfl
  have hdi : gtaDev (update s i (s k)) i = |p k| := by
    rw [gtaDev, htot]
    simp only [gtaNum, update_self, hp]
    congr 1
    ring
  by_cases hji : j = i
  · rw [hji]
  · have hdj : gtaDev (update s i (s k)) j = |3 * (n : ℤ) * gtaNum s j - 2 * gtaNum s k - 2 * T|
        := by
      rw [gtaDev, htot, gtaNum_update_of_ne s _ hji]
      congr 1
      ring
    rw [hdi, hdj]
    have hpj : |p k| ≤ |p j| := hmin j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have hX : (3 * (n : ℤ) - 2) * (3 * n * gtaNum s j - 2 * gtaNum s k - 2 * T) =
        3 * n * p j - 2 * p k := by
      simp only [hp]
      ring
    have hpos : (0 : ℤ) < 3 * n - 2 := by omega
    have h1 : 3 * (n : ℤ) * |p j| - 2 * |p k| ≤ |3 * n * p j - 2 * p k| := by
      have := abs_sub_abs_le_abs_sub (3 * (n : ℤ) * p j) (2 * p k)
      rwa [abs_mul (3 * (n : ℤ)) (p j), abs_mul 2 (p k), abs_of_nonneg (by omega : (0 : ℤ) ≤ 3 * n),
        abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at this
    have h2 : (3 * (n : ℤ) - 2) * |3 * n * gtaNum s j - 2 * gtaNum s k - 2 * T| =
        |3 * n * p j - 2 * p k| := by
      rw [← hX, abs_mul, abs_of_pos hpos]
    have h3 : 3 * (n : ℤ) * |p k| ≤ 3 * n * |p j| :=
      mul_le_mul_of_nonneg_left hpj (by positivity)
    have h4 : (3 * (n : ℤ) - 2) * |p k| ≤
        (3 * n - 2) * |3 * n * gtaNum s j - 2 * gtaNum s k - 2 * T| := by
      rw [h2]
      linarith
    exact le_of_mul_le_mul_left h4 hpos

/-! ### Lowering the highest number -/

/-- If player `i` announces `m ≥ 2` (the action `m`, with `m' + 1 = m`) and nobody announces more,
then announcing `m - 1` (the action `m'`) is weakly better, and strictly better whenever `i` wins
at `m`: the highest number never wins alone, and after lowering it `i` wins alone. -/
theorem gta_lower_gains (hn : 2 ≤ n) (s : Fin n → Fin K) (i : Fin n) (m' : Fin K)
    (hm : (s i : ℕ) = (m' : ℕ) + 1) (hmax : ∀ j, (s j : ℕ) ≤ s i) :
    gtaPayoff i s ≤ gtaPayoff i (update s i m') ∧
      (0 < gtaPayoff i s → gtaPayoff i s < gtaPayoff i (update s i m')) := by
  by_cases hiW : i ∈ gtaWinners s
  · -- notation: `M = aᵢ`, `S = Σ aⱼ`, `E = 3nM - 2S`
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    obtain ⟨M, hM⟩ : ∃ M, M = gtaNum s i := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = ∑ j ∈ Finset.univ.erase i, gtaNum s j := ⟨_, rfl⟩
    have hS : gtaTot s = M + T := by rw [gtaTot_eq s i, hM, hT]
    have hM2 : 2 ≤ M := by simp only [hM, gtaNum, hm]; push_cast; omega
    have hle : ∀ j, gtaNum s j ≤ M := fun j => by
      simp only [hM, gtaNum]
      exact_mod_cast Nat.add_le_add_right (hmax j) 1
    have hcard : (Finset.univ.erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hcard' : ((Finset.univ.erase i).card : ℤ) = n - 1 := by
      rw [hcard]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      ring
    have hTle : T ≤ (n - 1) * M := by
      calc T ≤ ∑ _j ∈ Finset.univ.erase i, M := hT ▸ Finset.sum_le_sum fun j _ => hle j
        _ = (n - 1) * M := by rw [Finset.sum_const, nsmul_eq_mul, hcard']
    have hT0 : 0 ≤ T := hT ▸ Finset.sum_nonneg fun j _ => by simp only [gtaNum]; positivity
    have hE : 2 * (n : ℤ) ≤ 3 * n * M - 2 * (M + T) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ n) (by linarith : (0 : ℤ) ≤ M - 2)]
    have hwin := (mem_gtaWinners s i).mp hiW
    have hdevi : gtaDev s i = 3 * n * M - 2 * (M + T) := by
      rw [gtaDev, hS, ← hM, abs_of_nonneg (by nlinarith)]
    -- every other player is either tied at `M` or at least as far below the target
    have hcase : ∀ j, j ≠ i → gtaNum s j = M ∨
        3 * (n : ℤ) * gtaNum s j - 2 * (M + T) ≤ -(3 * n * M - 2 * (M + T)) := by
      intro j _
      have h1 := hwin j
      rw [hdevi, gtaDev, hS] at h1
      have hxle : 3 * (n : ℤ) * gtaNum s j ≤ 3 * n * M :=
        mul_le_mul_of_nonneg_left (hle j) (by positivity)
      rcases abs_cases (3 * (n : ℤ) * gtaNum s j - 2 * (M + T)) with ⟨h3, -⟩ | ⟨h3, -⟩
      · left
        have h4 : 3 * (n : ℤ) * gtaNum s j = 3 * n * M := by linarith
        exact mul_left_cancel₀ (by omega : (3 * n : ℤ) ≠ 0) h4
      · right
        linarith
    -- after lowering to `M - 1`, `i` is strictly closer than everybody else
    have hone : gtaPayoff i (update s i m') = 1 := by
      refine gtaPayoff_eq_one fun j hji => ?_
      have htot : gtaTot (update s i m') = M - 1 + T := by
        rw [gtaTot_update, ← hT, hM]
        simp only [gtaNum, hm]
        push_cast
        ring
      have hdi : gtaDev (update s i m') i = |3 * n * M - 2 * (M + T) - 3 * n + 2| := by
        rw [gtaDev, htot]
        simp only [gtaNum, update_self]
        congr 1
        rw [hM]
        simp only [gtaNum, hm]
        push_cast
        ring
      have hdj : gtaDev (update s i m') j = |3 * n * gtaNum s j - 2 * (M + T) + 2| := by
        rw [gtaDev, htot, gtaNum_update_of_ne s _ hji]
        congr 1
        ring
      rw [hdi, hdj]
      rcases hcase j hji with h | h
      · rw [h]
        rcases abs_cases (3 * (n : ℤ) * M - 2 * (M + T) - 3 * n + 2) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases abs_cases (3 * (n : ℤ) * M - 2 * (M + T) + 2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
        linarith
      · rcases abs_cases (3 * (n : ℤ) * M - 2 * (M + T) - 3 * n + 2) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases abs_cases (3 * (n : ℤ) * gtaNum s j - 2 * (M + T) + 2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
        linarith
    -- the highest number does not win alone
    have htie : ∃ j, j ≠ i ∧ gtaNum s j = M := by
      by_contra hno
      push Not at hno
      have hlow : ∀ j ∈ Finset.univ.erase i,
          3 * (n : ℤ) * gtaNum s j - 2 * (M + T) ≤ -(3 * n * M - 2 * (M + T)) := by
        intro j hj
        exact (hcase j (Finset.ne_of_mem_erase hj)).resolve_left (hno j
          (Finset.ne_of_mem_erase hj))
      have hsum := Finset.sum_le_sum hlow
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hT, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, hcard'] at hsum
      have hT1 : (n : ℤ) - 1 ≤ T := by
        calc (n : ℤ) - 1 = ∑ _j ∈ Finset.univ.erase i, (1 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard', mul_one]
          _ ≤ T := hT ▸ Finset.sum_le_sum fun j _ => by simp only [gtaNum]; omega
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2) (by linarith : 0 ≤ (n - 1) * M - T),
        mul_pos (by linarith : (0 : ℤ) < n - 1) (by linarith : (0 : ℤ) < M + T)]
    obtain ⟨j, hji, hjM⟩ := htie
    have hjW : j ∈ gtaWinners s := by
      rw [mem_gtaWinners]
      intro k
      have : gtaDev s j = gtaDev s i := by rw [gtaDev, gtaDev, hjM, hM]
      rw [this]
      exact hwin k
    have hhalf := gtaPayoff_le_half hiW hjW hji
    rw [hone]
    exact ⟨by linarith, fun _ => by linarith⟩
  · have h0 : gtaPayoff i s = 0 := by simp [gtaPayoff, hiW]
    rw [h0]
    exact ⟨gtaPayoff_nonneg _ _, fun h => absurd h (lt_irrefl 0)⟩

/-! ### Exercise 35.1 -/

/-- The probability `Πⱼ αⱼ(sⱼ)` of the pure profile `s` under the mixed profile `α`. -/
def gtaWeight (α : MixedProfile fun _ : Fin n => Fin K) (s : Fin n → Fin K) : ℝ :=
  ∏ j, (α j).1 (s j)

/-- Expected payoff of a pure deviation in `gtaGame`:
`Uᵢ(α₋ᵢ, e(b)) = Σ_s (Πⱼ αⱼ(sⱼ)) uᵢ(s₋ᵢ, b)`. -/
theorem gta_deviation_eq (α : MixedProfile fun _ : Fin n => Fin K) (i : Fin n) (b : Fin K) :
    expectedPayoff (gtaGame n K) (update α i (degenerate b)) i =
      ∑ s : Fin n → Fin K, gtaWeight α s * gtaPayoff i (update s i b) :=
  expectedPayoff_update_degenerate_eq_sum (gtaGame n K) α i b

/-- **Exercise 35.1** (O&R, p. 35), uniqueness: for `n ≥ 2`, every mixed strategy Nash
equilibrium of Guess the average is the pure profile in which every player announces `1`. -/
theorem exercise_35_1_unique (hn : 2 ≤ n) (hK : 0 < K) (α : MixedProfile fun _ : Fin n => Fin K)
    (hα : IsMixedNE (gtaGame n K) α) : α = fun _ => degenerate ⟨0, hK⟩ := by
  have hsupp := (lemma_33_2_pure _ α).mp hα
  have hw0 : ∀ s, 0 ≤ gtaWeight α s := fun s => Finset.prod_nonneg fun j _ => (α j).2.1 _
  -- a profile with positive probability
  obtain ⟨s₀, hs₀⟩ : ∃ s, 0 < gtaWeight α s := by
    by_contra hno
    push Not at hno
    have h1 : ∑ s, gtaWeight α s = 1 := (NormalForm.sum_prod_mixed fun j => (α j).2).2
    have h2 : ∑ s, gtaWeight α s ≤ 0 := Finset.sum_nonpos fun s _ => hno s
    linarith
  -- (a) every player has a pure strategy with positive expected payoff
  have hposdev : ∀ i, ∃ b, 0 < expectedPayoff (gtaGame n K) (update α i (degenerate b)) i := by
    intro i
    obtain ⟨k, -, hk⟩ := gta_copy_wins hn s₀ i
    refine ⟨s₀ k, ?_⟩
    rw [gta_deviation_eq]
    have hterm : 0 < gtaWeight α s₀ * gtaPayoff i (update s₀ i (s₀ k)) :=
      mul_pos hs₀ ((gtaPayoff_pos_iff _ _).mpr hk)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun s =>
      gtaWeight α s * gtaPayoff i (update s i (s₀ k)))
      (fun s _ => mul_nonneg (hw0 s) (gtaPayoff_nonneg _ _)) (Finset.mem_univ s₀))
  -- (b) the largest number in any support
  set P := Finset.univ.filter fun p : Fin n × Fin K => 0 < (α p.1).1 p.2 with hP
  have hPne : P.Nonempty := by
    obtain ⟨a, ha⟩ := mixedSupport_nonempty (α ⟨0, by omega⟩).2
    exact ⟨(⟨0, by omega⟩, a), by simpa [hP] using ha⟩
  obtain ⟨⟨i, m⟩, hmP, hmax⟩ := P.exists_max_image (fun p => (p.2 : ℕ)) hPne
  have hmpos : 0 < (α i).1 m := by simpa [hP] using hmP
  have hmax' : ∀ j a, 0 < (α j).1 a → (a : ℕ) ≤ m := fun j a h =>
    hmax (j, a) (by simpa [hP] using h)
  have hm0 : (m : ℕ) = 0 := by
    by_contra hm0
    obtain ⟨m', hm'⟩ : ∃ m' : Fin K, (m' : ℕ) + 1 = m :=
      ⟨⟨(m : ℕ) - 1, by have := m.isLt; omega⟩, by simp only; omega⟩
    have hlt : expectedPayoff (gtaGame n K) (update α i (degenerate m)) i <
        expectedPayoff (gtaGame n K) (update α i (degenerate m')) i := by
      rw [gta_deviation_eq, gta_deviation_eq]
      -- the profiles with positive probability have all numbers at most `m`
      have hgain : ∀ s, 0 < gtaWeight α s →
          gtaPayoff i (update s i m) ≤ gtaPayoff i (update s i m') ∧
          (0 < gtaPayoff i (update s i m) →
            gtaPayoff i (update s i m) < gtaPayoff i (update s i m')) := by
        intro s hs
        have hpos : ∀ j, 0 < (α j).1 (s j) := by
          intro j
          rcases ((α j).2.1 (s j)).eq_or_lt with h | h
          · exfalso
            have : gtaWeight α s = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h.symm
            linarith
          · exact h
        have h := gta_lower_gains hn (update s i m) i m' (by rw [update_self]; omega) (fun j => by
          by_cases hji : j = i
          · rw [hji]
          · rw [update_of_ne hji, update_self]
            exact hmax' j (s j) (hpos j))
        rwa [update_idem] at h
      have hle : ∀ s ∈ Finset.univ, gtaWeight α s * gtaPayoff i (update s i m) ≤
          gtaWeight α s * gtaPayoff i (update s i m') := by
        intro s _
        rcases (hw0 s).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hgain s h).1 h.le
      -- some profile with positive probability gives `m` a positive payoff
      obtain ⟨b, hb⟩ := hposdev i
      have hmb := hsupp i m hmpos b
      rw [gta_deviation_eq, gta_deviation_eq] at hmb
      rw [gta_deviation_eq] at hb
      obtain ⟨s₁, -, hs₁⟩ : ∃ s ∈ Finset.univ, 0 < gtaWeight α s * gtaPayoff i (update s i m) := by
        by_contra hno
        push Not at hno
        have := Finset.sum_nonpos hno
        linarith
      have hws₁ : 0 < gtaWeight α s₁ := by
        by_contra h
        have h' : gtaWeight α s₁ = 0 := le_antisymm (not_lt.mp h) (hw0 s₁)
        rw [h', zero_mul] at hs₁
        exact lt_irrefl 0 hs₁
      have hpay : 0 < gtaPayoff i (update s₁ i m) := by
        by_contra h
        have h' : gtaPayoff i (update s₁ i m) = 0 :=
          le_antisymm (not_lt.mp h) (gtaPayoff_nonneg _ _)
        rw [h', mul_zero] at hs₁
        exact lt_irrefl 0 hs₁
      exact Finset.sum_lt_sum hle ⟨s₁, Finset.mem_univ _,
        mul_lt_mul_of_pos_left ((hgain s₁ hws₁).2 hpay) hws₁⟩
    exact absurd (hsupp i m hmpos m') (not_le.mpr hlt)
  -- (c) every support is `{1}`
  funext j
  refine Subtype.ext (funext fun a => ?_)
  have hzero : ∀ c : Fin K, c ≠ ⟨0, hK⟩ → (α j).1 c = 0 := by
    intro c hc
    rcases ((α j).2.1 c).eq_or_lt with h | h
    · exact h.symm
    · exfalso
      have := hmax' j c h
      exact hc (Fin.ext (show (c : ℕ) = 0 by omega))
  simp only [degenerate_val, pureMixed]
  split_ifs with ha
  · rw [ha]
    have hsum := (α j).2.2
    rw [Finset.sum_eq_single ⟨0, hK⟩ (fun c _ hc => hzero c hc) (by simp)] at hsum
    exact hsum
  · exact hzero a ha

/-- **Exercise 35.1** (O&R, p. 35), existence: for `n ≥ 2` and `K ≥ 1` the profile in which every
player announces `1` is a mixed strategy Nash equilibrium (from Proposition 33.1 and
uniqueness). -/
theorem exercise_35_1_isMixedNE (hn : 2 ≤ n) (hK : 0 < K) :
    IsMixedNE (gtaGame n K) fun _ => degenerate ⟨0, hK⟩ := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨α, hα⟩ := proposition_33_1 (gtaGame n K)
  rwa [exercise_35_1_unique hn hK α hα] at hα

/-- **Exercise 35.1** (O&R, p. 35). Guess the average with `n ≥ 2` players and `K ≥ 1` has a
unique mixed strategy Nash equilibrium; it is pure, every player announcing the number `1`. -/
theorem exercise_35_1 (hn : 2 ≤ n) (hK : 0 < K) :
    (∃! α, IsMixedNE (gtaGame n K) α) ∧
      ∀ α, IsMixedNE (gtaGame n K) α →
        ∃ a : Fin n → Fin K, α = (fun j => degenerate (a j)) ∧ ∀ j, gtaNum a j = 1 :=
  ⟨⟨_, exercise_35_1_isMixedNE hn hK, fun α hα => exercise_35_1_unique hn hK α hα⟩,
    fun α hα => ⟨fun _ => ⟨0, hK⟩, exercise_35_1_unique hn hK α hα, fun _ => by simp [gtaNum]⟩⟩

/-- **Exercise 35.1** (O&R, p. 35), pure strategies: the unique Nash equilibrium is the profile
in which every player announces `1`. -/
theorem exercise_35_1_pure (hn : 2 ≤ n) (hK : 0 < K) (a : Fin n → Fin K) :
    (StrategicGame.ofPayoff (gtaGame n K)).IsNashEquilibrium a ↔ a = fun _ => ⟨0, hK⟩ := by
  rw [claim_3_1_e]
  refine ⟨fun h => ?_, fun h => by subst h; exact exercise_35_1_isMixedNE hn hK⟩
  have := exercise_35_1_unique hn hK _ h
  exact funext fun j => degenerate_injective (congrFun this j)

/-! ### One player, and no actions -/

/-- With a single player every mixed strategy is a mixed strategy Nash equilibrium: she always
wins the whole prize. -/
theorem exercise_35_1_one_player (α : MixedProfile fun _ : Fin 1 => Fin K) :
    IsMixedNE (gtaGame 1 K) α := by
  have hpay : ∀ i (s : Fin 1 → Fin K), gtaPayoff i s = 1 := by
    intro i s
    refine gtaPayoff_eq_one fun j hj => absurd (Subsingleton.elim j i) hj
  have hU : ∀ β : MixedProfile fun _ : Fin 1 => Fin K, ∀ i,
      expectedPayoff (gtaGame 1 K) β i = 1 := by
    intro β i
    rw [(claim_3_1_b (gtaGame 1 K) β i).2.2.1]
    simp only [gtaGame, hpay, mul_one]
    exact (claim_3_1_b (gtaGame 1 K) β i).2.1
  rw [isMixedNE_iff_update]
  intro i β
  rw [hU, hU]

/-- **Exercise 35.1** (O&R, p. 35), as printed for all `n`: false for `n = 1` (and `K = 2`), where
both `e(1)` and `e(2)` are mixed strategy Nash equilibria. -/
theorem exercise_35_1_printed_false :
    ¬∀ n K : ℕ, 0 < K → ∃! α, IsMixedNE (gtaGame n K) α := by
  intro h
  obtain ⟨α, -, hα⟩ := h 1 2 (by norm_num)
  have h0 := hα _ (exercise_35_1_one_player fun _ => degenerate (0 : Fin 2))
  have h1 := hα _ (exercise_35_1_one_player fun _ => degenerate (1 : Fin 2))
  have := congrFun (h0.trans h1.symm) 0
  exact absurd (degenerate_injective this) (by decide)

/-- With `K = 0` (and at least one player) there is no mixed strategy Nash equilibrium. -/
theorem exercise_35_1_K_zero (hn : 0 < n) : ¬∃ α, IsMixedNE (gtaGame n 0) α :=
  proposition_33_1_empty _ ⟨⟨0, hn⟩, inferInstanceAs (IsEmpty (Fin 0))⟩

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mixed strategies on infinite action sets

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.1.1-3.1.2 (pp. 33-36): the
claims on games with infinite action sets and Exercise 35.2.

* **Mixed strategies as measures.** For measurable action sets `Aᵢ` a mixed strategy is a
  probability measure on `Aᵢ` (`MeasMixedProfile`); the product lottery is the product measure
  (`profileMeasure`), `Uᵢ(α) = ∫ uᵢ d(×ⱼ αⱼ)` (`measPayoff`), the mixed extension is
  `measMixedExtGame` and a mixed strategy Nash equilibrium is a Nash equilibrium of it
  (`IsMeasMixedNE`, `isMeasMixedNE_iff_update`). We assume bounded measurable payoffs
  (`IsBoundedMeasurablePayoff`). `measDev u α i x` is `Uᵢ(α₋ᵢ, e(x))`.
* **Fubini for a unilateral deviation.** `Uᵢ(α₋ᵢ, βᵢ) = ∫ Uᵢ(α₋ᵢ, e(x)) dβᵢ(x)`
  (`measPayoff_update_eq_integral`), from the product decomposition
  `×ⱼ (α₋ᵢ, βᵢ)ⱼ = (x, y) ↦ (y₋ᵢ, x)` pushed forward from `(×ⱼ αⱼ) ⊗ βᵢ`
  (`ia_pi_update_eq_map`).
* **Claim 3.1 (j)** (p. 34): `α*` is a mixed strategy Nash equilibrium iff for every player no
  action yields more than `Uᵢ(α*)` against `α*₋ᵢ` and the actions yielding less have
  `α*ᵢ`-measure zero (`claim_3_1_j`, via `claim_3_1_j_core`).
* **Claim 3.1 (f)** (p. 33): a game with no mixed strategy Nash equilibrium: one player,
  actions `ℕ`, payoff `n/(n+1)` (`claim_3_1_f`).
* **Exercise 35.2 (investment race).** Two players spend `xᵢ ∈ [0, 1]` (`unitInterval`); the
  one spending more wins the prize `1`, a tie splits it, and both lose what they spend
  (`irPayoff`, `irGame`, `exercise_35_2_payoff`). The unique mixed strategy Nash equilibrium is
  (uniform, uniform), with payoffs `0` (`exercise_35_2`, `exercise_35_2_isMeasMixedNE`,
  `exercise_35_2_unique`, `exercise_35_2_payoff_zero`). The payoffs are discontinuous
  (`exercise_35_2_discontinuous`), so Glicksberg's theorem does not apply. Uniqueness: with
  `Wν(x) = ν[0, x) + ν{x}/2`, equilibrium gives `Wν(x) - x ≤ v₁` everywhere; integrating
  against both players' strategies (`irW_cross`, `irW_self`) forces equality `ν`-a.e. and then
  Lebesgue-a.e. on `[0, 1]`, so `Wν(x) = x` and `ν` is uniform (`ir_eq_volume_of_bounds`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames OR.StrategicGames Function MeasureTheory

/-! ### Mixed strategies as probability measures -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, MeasurableSpace (A i)]

/-- **Claim** (O&R, §3.1.1, pp. 32-33). For arbitrary (measurable) action sets, the mixed
strategies are the probability measures on `Aᵢ`; `MeasMixedProfile A` is `×ᵢ Δ(Aᵢ)`. -/
abbrev MeasMixedProfile (A : ι → Type*) [∀ i, MeasurableSpace (A i)] : Type _ :=
  Profile fun i => ProbabilityMeasure (A i)

/-- The probability distribution on `A` induced by independent randomizations: the product
measure `×ⱼ αⱼ`. -/
noncomputable abbrev profileMeasure (α : MeasMixedProfile A) : Measure ((i : ι) → A i) :=
  Measure.pi fun i => (α i : Measure (A i))

/-- Player `i`'s expected payoff `Uᵢ(α) = ∫ uᵢ d(×ⱼ αⱼ)`. -/
noncomputable def measPayoff (u : ι → ((i : ι) → A i) → ℝ) (α : MeasMixedProfile A) (i : ι) :
    ℝ :=
  ∫ a, u i a ∂profileMeasure α

/-- **Definition 32.1** (O&R, p. 32), for measurable action sets: the mixed extension, with
mixed strategies the probability measures on `Aᵢ` and payoffs `Uᵢ`. -/
noncomputable def measMixedExtGame (u : ι → ((i : ι) → A i) → ℝ) :
    StrategicGame ι fun i => ProbabilityMeasure (A i) :=
  StrategicGame.ofPayoff ⟨fun i α => measPayoff u α i⟩

/-- **Definition 32.3** (O&R, p. 32), for measurable action sets: a mixed strategy Nash
equilibrium is a Nash equilibrium of the mixed extension. -/
def IsMeasMixedNE (u : ι → ((i : ι) → A i) → ℝ) (α : MeasMixedProfile A) : Prop :=
  (measMixedExtGame u).IsNashEquilibrium α

/-- A mixed strategy Nash equilibrium in payoff form. -/
theorem isMeasMixedNE_iff_update (u : ι → ((i : ι) → A i) → ℝ) (α : MeasMixedProfile A) :
    IsMeasMixedNE u α ↔ ∀ i (β : ProbabilityMeasure (A i)),
      measPayoff u (update α i β) i ≤ measPayoff u α i := by
  rw [IsMeasMixedNE, StrategicGame.isNashEquilibrium_iff_update]
  rfl

/-- The degenerate mixed strategy `e(x)`: the Dirac measure at `x`. -/
noncomputable def diracPM {X : Type*} [MeasurableSpace X] (x : X) : ProbabilityMeasure X :=
  ⟨Measure.dirac x, inferInstance⟩

/-- `Uᵢ(α₋ᵢ, e(x))`: player `i`'s payoff from the action `x` against `α₋ᵢ`. -/
noncomputable def measDev (u : ι → ((i : ι) → A i) → ℝ) (α : MeasMixedProfile A) (i : ι)
    (x : A i) : ℝ :=
  measPayoff u (update α i (diracPM x)) i

/-- Payoff functions that are measurable and bounded (so that all expected payoffs exist). -/
def IsBoundedMeasurablePayoff (u : ι → ((i : ι) → A i) → ℝ) : Prop :=
  ∀ i, Measurable (u i) ∧ ∃ C, ∀ a, |u i a| ≤ C

/-! ### Fubini for unilateral deviations -/

omit [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (A i)] in
/-- A bounded measurable function is integrable for a finite measure. -/
theorem ia_integrable_of_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

/-- Replacing the `i`-th factor of a product of probability measures by `ρ`: the product
`×ⱼ (μ₋ᵢ, ρ)ⱼ` is the image of `(×ⱼ μⱼ) ⊗ ρ` under `(y, x) ↦ (y₋ᵢ, x)`. -/
theorem ia_pi_update_eq_map (μ : (j : ι) → Measure (A j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : ι) (ρ : Measure (A i)) [IsProbabilityMeasure ρ] :
    Measure.pi (update μ i ρ) =
      ((Measure.pi μ).prod ρ).map (fun p : ((j : ι) → A j) × A i => update p.1 i p.2) := by
  have hP : ∀ j, IsProbabilityMeasure (update μ i ρ j) := by
    intro j
    by_cases h : j = i
    · subst h
      rw [update_self]
      infer_instance
    · rw [update_of_ne h]
      infer_instance
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : ((j : ι) → A j) × A i => update p.1 i p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (update s i Set.univ) ×ˢ s i := by
    ext ⟨y, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj
          rw [update_self]
          exact Set.mem_univ _
        · rw [update_of_ne hj]
          have := h j
          rwa [update_of_ne hj] at this
      · have := h i
        rwa [update_self] at this
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj
        rw [update_self]
        exact h2
      · rw [update_of_ne hj]
        have := h1 j
        rwa [update_of_ne hj] at this
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => update μ i ρ j (s j)) (Finset.mem_univ i)]
  have hprod : ∏ j ∈ Finset.univ.erase i, μ j (update s i Set.univ j) =
      ∏ j ∈ Finset.univ.erase i, update μ i ρ j (s j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, update_self, update_self, measure_univ, one_mul, mul_comm]

/-- Fubini for a unilateral deviation:
`∫ f d(μ₋ᵢ, ρ) = ∫ (∫ f(y₋ᵢ, x) d(×ⱼ μⱼ)(y)) dρ(x)`. -/
theorem ia_integral_pi_update (μ : (j : ι) → Measure (A j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : ι) (ρ : Measure (A i)) [IsProbabilityMeasure ρ] (f : ((j : ι) → A j) → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : ∀ a, |f a| ≤ C) :
    ∫ a, f a ∂Measure.pi (update μ i ρ) =
      ∫ x, (∫ y, f (update y i x) ∂Measure.pi μ) ∂ρ := by
  rw [ia_pi_update_eq_map μ i ρ,
    integral_map measurable_update'.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod_symm (fun p : ((j : ι) → A j) × A i => f (update p.1 i p.2))
    (ia_integrable_of_abs_le (hf.comp measurable_update') fun p => hC _)

/-- The deviation payoff against a Dirac measure: `∫ f d(μ₋ᵢ, e(x)) = ∫ f(y₋ᵢ, x) d(×ⱼ μⱼ)`. -/
theorem ia_integral_pi_update_dirac (μ : (j : ι) → Measure (A j))
    [∀ j, IsProbabilityMeasure (μ j)] (i : ι) (f : ((j : ι) → A j) → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ a, |f a| ≤ C) (x : A i) :
    ∫ a, f a ∂Measure.pi (update μ i (Measure.dirac x)) =
      ∫ y, f (update y i x) ∂Measure.pi μ := by
  rw [ia_integral_pi_update μ i _ f hf hC]
  exact integral_dirac' _ x
    ((hf.comp measurable_update').stronglyMeasurable.integral_prod_left' (μ := Measure.pi μ))

/-- The product measure of a unilateral deviation. -/
theorem profileMeasure_update (α : MeasMixedProfile A) (i : ι) (β : ProbabilityMeasure (A i)) :
    profileMeasure (update α i β) =
      Measure.pi (update (fun j => (α j : Measure (A j))) i (β : Measure (A i))) := by
  unfold profileMeasure
  congr 1
  funext j
  exact apply_update (fun j (m : ProbabilityMeasure (A j)) => (m : Measure (A j))) α i β j

/-- `Uᵢ(α₋ᵢ, e(x)) = ∫ uᵢ(y₋ᵢ, x) d(×ⱼ αⱼ)(y)`. -/
theorem measDev_eq (u : ι → ((i : ι) → A i) → ℝ) (hu : IsBoundedMeasurablePayoff u)
    (α : MeasMixedProfile A) (i : ι) (x : A i) :
    measDev u α i x = ∫ y, u i (update y i x) ∂profileMeasure α := by
  obtain ⟨hm, C, hC⟩ := hu i
  rw [measDev, measPayoff, profileMeasure_update]
  exact ia_integral_pi_update_dirac _ i (u i) hm hC x

/-- The deviation payoffs `x ↦ Uᵢ(α₋ᵢ, e(x))` are measurable. -/
theorem measDev_measurable (u : ι → ((i : ι) → A i) → ℝ) (hu : IsBoundedMeasurablePayoff u)
    (α : MeasMixedProfile A) (i : ι) : Measurable (measDev u α i) := by
  have h : measDev u α i = fun x => ∫ y, u i (update y i x) ∂profileMeasure α :=
    funext (measDev_eq u hu α i)
  rw [h]
  exact (((hu i).1.comp measurable_update').stronglyMeasurable.integral_prod_left'
    (μ := profileMeasure α)).measurable

/-- The deviation payoffs are bounded. -/
theorem measDev_abs_le (u : ι → ((i : ι) → A i) → ℝ) (hu : IsBoundedMeasurablePayoff u)
    (α : MeasMixedProfile A) (i : ι) : ∃ C, ∀ x, |measDev u α i x| ≤ C := by
  obtain ⟨-, C, hC⟩ := hu i
  refine ⟨C, fun x => ?_⟩
  rw [measDev_eq u hu]
  have h := norm_integral_le_of_norm_le_const (μ := profileMeasure α)
    (f := fun y => u i (update y i x)) (C := C)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC _)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

/-- Fubini (O&R, p. 34): `Uᵢ(α₋ᵢ, βᵢ) = ∫ Uᵢ(α₋ᵢ, e(x)) dβᵢ(x)`. -/
theorem measPayoff_update_eq_integral (u : ι → ((i : ι) → A i) → ℝ)
    (hu : IsBoundedMeasurablePayoff u) (α : MeasMixedProfile A) (i : ι)
    (β : ProbabilityMeasure (A i)) :
    measPayoff u (update α i β) i = ∫ x, measDev u α i x ∂(β : Measure (A i)) := by
  obtain ⟨hm, C, hC⟩ := hu i
  rw [measPayoff, profileMeasure_update, ia_integral_pi_update _ i _ (u i) hm hC]
  congr 1
  funext x
  rw [measDev_eq u hu]

/-- `Uᵢ(α) = ∫ Uᵢ(α₋ᵢ, e(x)) dαᵢ(x)`. -/
theorem measPayoff_eq_integral (u : ι → ((i : ι) → A i) → ℝ) (hu : IsBoundedMeasurablePayoff u)
    (α : MeasMixedProfile A) (i : ι) :
    measPayoff u α i = ∫ x, measDev u α i x ∂(α i : Measure (A i)) := by
  have h := measPayoff_update_eq_integral u hu α i (α i)
  rwa [update_eq_self] at h

/-! ### Claim 3.1 (j) -/

omit [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (A i)] in
/-- The measure-theoretic core of claim 3.1 (j): for bounded measurable `g` and a probability
measure `μ`, `μ` maximizes `ρ ↦ ∫ g dρ` over all probability measures iff `g ≤ ∫ g dμ`
everywhere and `μ{g < ∫ g dμ} = 0`. -/
theorem claim_3_1_j_core {X : Type*} [MeasurableSpace X] (g : X → ℝ) (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (μ : ProbabilityMeasure X) :
    (∀ ρ : ProbabilityMeasure X, ∫ x, g x ∂(ρ : Measure X) ≤ ∫ x, g x ∂(μ : Measure X)) ↔
      (∀ x, g x ≤ ∫ y, g y ∂(μ : Measure X)) ∧
        (μ : Measure X) {x | g x < ∫ y, g y ∂(μ : Measure X)} = 0 := by
  set c := ∫ y, g y ∂(μ : Measure X)
  constructor
  · intro h
    have hi : ∀ x, g x ≤ c := fun x => by
      have := h (diracPM x)
      rwa [show ((diracPM x : ProbabilityMeasure X) : Measure X) = Measure.dirac x from rfl,
        integral_dirac' g x hg.stronglyMeasurable] at this
    refine ⟨hi, ?_⟩
    have hint : Integrable g (μ : Measure X) := ia_integrable_of_abs_le hg hC
    have h0 : ∫ x, (c - g x) ∂(μ : Measure X) = 0 := by
      rw [integral_sub (integrable_const c) hint, integral_const, probReal_univ, one_smul,
        sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hi x))
      ((integrable_const c).sub hint)).mp h0
    rw [Filter.EventuallyEq, ae_iff] at hae
    refine measure_mono_null ?_ hae
    intro x hx h
    exact (sub_pos.mpr hx).ne' h
  · rintro ⟨hi, -⟩ ρ
    calc ∫ x, g x ∂(ρ : Measure X) ≤ ∫ _x, c ∂(ρ : Measure X) :=
          integral_mono (ia_integrable_of_abs_le hg hC) (integrable_const c) hi
      _ = c := by rw [integral_const, probReal_univ, one_smul]

/-- **Claim** (O&R, §3.1.1, p. 34). If action sets are not finite, `α*` is a mixed strategy
Nash equilibrium iff for every player `i` (i) no action `aᵢ ∈ Aᵢ` yields, against `α*₋ᵢ`, a
payoff exceeding the equilibrium payoff `Uᵢ(α*)`, and (ii) the set of actions yielding less has
`α*ᵢ`-measure zero (for bounded measurable payoffs). -/
theorem claim_3_1_j (u : ι → ((i : ι) → A i) → ℝ) (hu : IsBoundedMeasurablePayoff u)
    (α : MeasMixedProfile A) :
    IsMeasMixedNE u α ↔ ∀ i, (∀ x, measDev u α i x ≤ measPayoff u α i) ∧
      (α i : Measure (A i)) {x | measDev u α i x < measPayoff u α i} = 0 := by
  rw [isMeasMixedNE_iff_update]
  refine forall_congr' fun i => ?_
  obtain ⟨C, hC⟩ := measDev_abs_le u hu α i
  have hcore := claim_3_1_j_core (measDev u α i) (measDev_measurable u hu α i) hC (α i)
  rw [← measPayoff_eq_integral u hu α i] at hcore
  simp only [measPayoff_update_eq_integral u hu α i]
  exact hcore

/-! ### Claim 3.1 (f) -/

/-- One player with actions `ℕ` and payoff `n/(n+1)`. -/
noncomputable def natPayoff : Fin 1 → (Fin 1 → ℕ) → ℝ :=
  fun _ a => (a 0 : ℝ) / ((a 0 : ℝ) + 1)

/-- The payoff `n/(n+1)` is bounded and measurable. -/
theorem natPayoff_bounded : IsBoundedMeasurablePayoff natPayoff := by
  intro i
  refine ⟨(measurable_from_nat (f := fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1))).comp
    (measurable_pi_apply 0), 1, fun a => ?_⟩
  have h0 : (0 : ℝ) ≤ (a 0 : ℝ) := Nat.cast_nonneg _
  rw [natPayoff, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

/-- **Claim** (O&R, §3.1.1, p. 33). There are games for which the set of mixed strategy Nash
equilibria is empty: one player choosing `n ∈ ℕ` with payoff `n/(n+1)` (bounded and
measurable); no probability measure on `ℕ` attains the supremum `1`. -/
theorem claim_3_1_f : ∃ u : Fin 1 → (Fin 1 → ℕ) → ℝ,
    IsBoundedMeasurablePayoff u ∧ ¬∃ α : MeasMixedProfile fun _ : Fin 1 => ℕ, IsMeasMixedNE u α
    := by
  refine ⟨natPayoff, natPayoff_bounded, ?_⟩
  rintro ⟨α, hα⟩
  obtain ⟨h1, -⟩ := (claim_3_1_j natPayoff natPayoff_bounded α).mp hα 0
  have hdev : ∀ n : ℕ, measDev natPayoff α 0 n = (n : ℝ) / ((n : ℝ) + 1) := by
    intro n
    rw [measDev_eq natPayoff natPayoff_bounded]
    simp only [natPayoff, update_self, integral_const, probReal_univ, one_smul]
  have hU : measPayoff natPayoff α 0 < 1 := by
    rw [measPayoff_eq_integral natPayoff natPayoff_bounded]
    simp only [hdev]
    have hint : Integrable (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) (α 0 : Measure ℕ) :=
      ia_integrable_of_abs_le measurable_from_nat (C := 1) fun n => by
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
        linarith
    have hint2 : Integrable (fun n : ℕ => 1 - (n : ℝ) / ((n : ℝ) + 1)) (α 0 : Measure ℕ) :=
      (integrable_const 1).sub hint
    have hpos : 0 < ∫ n : ℕ, (1 - (n : ℝ) / ((n : ℝ) + 1)) ∂(α 0 : Measure ℕ) := by
      rw [integral_pos_iff_support_of_nonneg _ hint2]
      · have hsupp : Function.support (fun n : ℕ => 1 - (n : ℝ) / ((n : ℝ) + 1)) = Set.univ := by
          refine Set.eq_univ_of_forall fun n => ?_
          rw [Function.mem_support]
          have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
          have : (n : ℝ) / ((n : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith
        rw [hsupp, measure_univ]
        exact one_pos
      · intro n
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        have : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        simp only [Pi.zero_apply]
        linarith
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at hpos
    linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hU)
  have h := h1 n
  rw [hdev] at h
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by field_simp; ring
  linarith

/-! ### Exercise 35.2: the investment race -/

/-- The share of the prize won by spending `x` against `z`: `1` if `x > z`, `1/2` if `x = z`,
`0` if `x < z`. -/
noncomputable def irWin (x z : unitInterval) : ℝ :=
  if z < x then 1 else if x < z then 0 else 1 / 2

/-- **Exercise 35.2** (O&R, pp. 35-36). Payoffs of the investment race (all-pay reading: each
investor loses what she spends): `uᵢ(x) = 1 - xᵢ` if `xᵢ > xⱼ`, `1/2 - xᵢ` if `xᵢ = xⱼ`,
`-xᵢ` if `xᵢ < xⱼ`. -/
noncomputable def irPayoff (i : Fin 2) (a : Fin 2 → unitInterval) : ℝ :=
  irWin (a i) (a (i + 1)) - (a i : ℝ)

/-- **Exercise 35.2** (O&R, pp. 35-36). The investment race as a strategic game: two players,
action sets `[0, 1]`, payoffs `irPayoff`. -/
noncomputable def irGame : StrategicGame (Fin 2) fun _ => unitInterval :=
  StrategicGame.ofPayoff ⟨irPayoff⟩

/-- **Exercise 35.2** (O&R, pp. 35-36). The payoffs of the investment race case by case. -/
theorem exercise_35_2_payoff (a : Fin 2 → unitInterval) (i : Fin 2) :
    (a (i + 1) < a i → irPayoff i a = 1 - a i) ∧ (a i = a (i + 1) → irPayoff i a = 1 / 2 - a i) ∧
      (a i < a (i + 1) → irPayoff i a = -(a i : ℝ)) := by
  refine ⟨fun h => by simp [irPayoff, irWin, h], fun h => ?_, fun h => ?_⟩
  · simp [irPayoff, irWin, h]
  · simp [irPayoff, irWin, h, not_lt.mpr h.le]

/-- `Wν(x) = ν[0, x) + ν{x}/2`: the expected share of the prize won by spending `x` against an
opponent who randomizes according to `ν`. -/
noncomputable def irW (ν : Measure unitInterval) (x : unitInterval) : ℝ :=
  ν.real (Set.Iio x) + 1 / 2 * ν.real {x}

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def irUniform : ProbabilityMeasure unitInterval :=
  ⟨volume, inferInstance⟩

/-- Both investors randomize uniformly on `[0, 1]`. -/
noncomputable def irUniformProfile : MeasMixedProfile fun _ : Fin 2 => unitInterval :=
  fun _ => irUniform

theorem irWin_measurable : Measurable fun p : unitInterval × unitInterval => irWin p.1 p.2 :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
      measurable_const)

theorem irWin_abs_le (x z : unitInterval) : |irWin x z| ≤ 1 := by
  unfold irWin
  split_ifs <;> norm_num

/-- Exactly one unit of prize is shared: `irWin x z + irWin z x = 1`. -/
theorem irWin_add_swap (x z : unitInterval) : irWin x z + irWin z x = 1 := by
  rcases lt_trichotomy z x with h | h | h
  · simp [irWin, h, not_lt.mpr h.le]
  · subst h
    simp only [irWin, lt_irrefl, ↓reduceIte]
    norm_num
  · simp [irWin, h, not_lt.mpr h.le]

theorem irWin_integrable_right (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    (x : unitInterval) : Integrable (fun z => irWin x z) ν :=
  ia_integrable_of_abs_le (irWin_measurable.comp (measurable_const.prodMk measurable_id))
    (irWin_abs_le x)

/-- `∫ irWin(x, ·) dν = Wν(x)`. -/
theorem integral_irWin (ν : Measure unitInterval) [IsProbabilityMeasure ν] (x : unitInterval) :
    ∫ z, irWin x z ∂ν = irW ν x := by
  have h : (fun z => irWin x z) =
      fun z => (Set.Iio x).indicator 1 z + 1 / 2 * ({x} : Set unitInterval).indicator 1 z := by
    funext z
    rcases lt_trichotomy z x with hz | hz | hz
    · have hne : z ∉ ({x} : Set unitInterval) := fun h => (ne_of_lt hz) h
      simp [irWin, hz, hne]
    · subst hz
      simp [irWin]
    · have h1 : z ∉ Set.Iio x := fun h => (lt_asymm hz) h
      have h2 : z ∉ ({x} : Set unitInterval) := fun h => (ne_of_gt hz) h
      simp [irWin, hz, not_lt.mpr hz.le, h1, h2]
  have i1 : Integrable ((Set.Iio x).indicator (1 : unitInterval → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have i2 : Integrable (({x} : Set unitInterval).indicator (1 : unitInterval → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton x)
  rw [h, integral_add i1 (i2.const_mul _),
    integral_const_mul, integral_indicator_one measurableSet_Iio,
    integral_indicator_one (measurableSet_singleton x)]
  rfl

theorem irW_abs_le (ν : Measure unitInterval) [IsProbabilityMeasure ν] (x : unitInterval) :
    |irW ν x| ≤ 1 := by
  rw [← integral_irWin]
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun z => irWin x z) (C := 1)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact irWin_abs_le x z)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

theorem irW_measurable (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    Measurable (irW ν) := by
  have h : irW ν = fun x => ∫ z, irWin x z ∂ν := funext fun x => (integral_irWin ν x).symm
  rw [h]
  exact (irWin_measurable.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem irW_integrable (ν ρ : Measure unitInterval) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] : Integrable (irW ν) ρ :=
  ia_integrable_of_abs_le (irW_measurable ν) (irW_abs_le ν)

theorem coe_integrable (ρ : Measure unitInterval) [IsProbabilityMeasure ρ] :
    Integrable (fun x : unitInterval => (x : ℝ)) ρ :=
  ia_integrable_of_abs_le measurable_subtype_coe fun x => by
    rw [abs_of_nonneg x.2.1]
    exact x.2.2

/-- Against the uniform distribution, `W(x) = x`. -/
theorem irW_volume (x : unitInterval) : irW volume x = x := by
  simp only [irW, Measure.real, unitInterval.volume_Iio, measure_singleton,
    ENNReal.toReal_ofReal x.2.1, ENNReal.toReal_zero, mul_zero, add_zero]

/-- `∫ Wν dμ + ∫ Wμ dν = 1`: the prize is always fully allocated. -/
theorem irW_cross (μ ν : Measure unitInterval) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : ∫ x, irW ν x ∂μ + ∫ y, irW μ y ∂ν = 1 := by
  have hint : ∀ (ρ ρ' : Measure unitInterval) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'],
      Integrable (uncurry irWin) (ρ.prod ρ') := fun ρ ρ' _ _ =>
    ia_integrable_of_abs_le irWin_measurable fun p => irWin_abs_le p.1 p.2
  simp only [← integral_irWin]
  have i1 : Integrable (fun x => ∫ z, irWin x z ∂ν) μ := (hint μ ν).integral_prod_left
  have i2 : Integrable (fun y => ∫ x, irWin x y ∂ν) μ := (hint ν μ).integral_prod_right
  rw [integral_integral_swap (hint ν μ), ← integral_add i1 i2]
  have h : ∀ x, ∫ z, irWin x z ∂ν + ∫ z, irWin z x ∂ν = 1 := by
    intro x
    have i3 : Integrable (fun z => irWin z x) ν :=
      ia_integrable_of_abs_le (irWin_measurable.comp (measurable_id.prodMk measurable_const))
        fun z => irWin_abs_le z x
    rw [← integral_add (irWin_integrable_right ν x) i3]
    simp only [irWin_add_swap, integral_const, probReal_univ, one_smul]
  simp only [h, integral_const, probReal_univ, one_smul]

/-- `∫ Wν dν = 1/2`. -/
theorem irW_self (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    ∫ x, irW ν x ∂ν = 1 / 2 := by
  have := irW_cross ν ν
  linarith

/-- The investment race has bounded measurable payoffs. -/
theorem irPayoff_bounded : IsBoundedMeasurablePayoff irPayoff := by
  intro i
  have hA : Measurable fun a : Fin 2 → unitInterval => irWin (a i) (a (i + 1)) :=
    irWin_measurable.comp (f := fun a : Fin 2 → unitInterval => (a i, a (i + 1)))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1)))
  have hB : Measurable fun a : Fin 2 → unitInterval => ((a i : unitInterval) : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  refine ⟨hA.sub hB, 2, fun a => ?_⟩
  have h1 := irWin_abs_le (a i) (a (i + 1))
  have h2 : |((a i : unitInterval) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (a i).2.1]
    exact (a i).2.2
  calc |irPayoff i a| ≤ |irWin (a i) (a (i + 1))| + |((a i : unitInterval) : ℝ)| := abs_sub _ _
    _ ≤ 2 := by linarith

/-- In the investment race, `Uᵢ(α₋ᵢ, e(x)) = Wαⱼ(x) - x`. -/
theorem measDev_ir (α : MeasMixedProfile fun _ : Fin 2 => unitInterval) (i : Fin 2)
    (x : unitInterval) : measDev irPayoff α i x = irW (α (i + 1)) x - x := by
  have hne : i + 1 ≠ i := by fin_cases i <;> decide
  have hupd : ∀ y : Fin 2 → unitInterval, irPayoff i (update y i x) = irWin x (y (i + 1)) - x := by
    intro y
    unfold irPayoff
    rw [update_self, update_of_ne hne]
  rw [measDev_eq irPayoff irPayoff_bounded]
  simp only [hupd]
  have hint : Integrable (fun y : Fin 2 → unitInterval => irWin x (y (i + 1)))
      (profileMeasure α) :=
    ia_integrable_of_abs_le ((irWin_measurable.comp (measurable_const.prodMk measurable_id)).comp
      (measurable_pi_apply (i + 1))) fun y => irWin_abs_le _ _
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_comp_eval (μ := fun j => (α j : Measure unitInterval)) (i := i + 1)
      (f := fun z => irWin x z)
      (irWin_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
    integral_irWin]

/-- Against the uniform distribution every expenditure yields `0`. -/
theorem measDev_ir_uniform (i : Fin 2) (x : unitInterval) :
    measDev irPayoff irUniformProfile i x = 0 := by
  rw [measDev_ir]
  exact sub_eq_zero.mpr (irW_volume x)

/-- **Exercise 35.2** (O&R, pp. 35-36), existence: (uniform, uniform) is a mixed strategy Nash
equilibrium of the investment race. -/
theorem exercise_35_2_isMeasMixedNE : IsMeasMixedNE irPayoff irUniformProfile := by
  rw [isMeasMixedNE_iff_update]
  intro i β
  rw [measPayoff_update_eq_integral irPayoff irPayoff_bounded,
    measPayoff_eq_integral irPayoff irPayoff_bounded]
  simp only [measDev_ir_uniform, integral_zero, le_refl]

/-- **Exercise 35.2** (O&R, pp. 35-36): in this equilibrium each investor's payoff is `0`. -/
theorem exercise_35_2_payoff_zero (i : Fin 2) : measPayoff irPayoff irUniformProfile i = 0 := by
  rw [measPayoff_eq_integral irPayoff irPayoff_bounded]
  simp only [measDev_ir_uniform, integral_zero]

/-- If `Wν(x) ≤ v + x` for all `x ∈ [0, 1]`, with equality `ν`-almost everywhere, then `ν` is the
uniform distribution. -/
theorem ir_eq_volume_of_bounds (ν : Measure unitInterval) [IsProbabilityMeasure ν] (v : ℝ)
    (hle : ∀ x, irW ν x ≤ v + x) (hae : ∀ᵐ x ∂ν, irW ν x = v + x) : ν = volume := by
  have hvx : ∀ (ρ : Measure unitInterval) [IsProbabilityMeasure ρ],
      Integrable (fun x : unitInterval => v + (x : ℝ)) ρ := fun ρ _ =>
    (integrable_const v).add (coe_integrable ρ)
  -- `∫ Wν dν = 1/2 = v + E_ν`
  have hb : ∫ x, irW ν x ∂ν = v + ∫ x, (x : ℝ) ∂ν := by
    rw [integral_congr_ae hae, integral_add (integrable_const v) (coe_integrable ν),
      integral_const, probReal_univ, one_smul]
  have ha := irW_self ν
  -- `∫ Wν dλ = 1 - E_ν` and `∫ x dλ = 1/2`
  have hc : ∫ x, irW ν x ∂(volume : Measure unitInterval) = 1 - ∫ x, (x : ℝ) ∂ν := by
    have := irW_cross volume ν
    simp only [irW_volume] at this
    linarith
  have hd : ∫ x, (x : ℝ) ∂(volume : Measure unitInterval) = 1 / 2 := by
    have := irW_self (volume : Measure unitInterval)
    simp only [irW_volume] at this
    exact this
  -- hence `Wν(x) = v + x` Lebesgue-a.e.
  have he : ∀ᵐ x ∂(volume : Measure unitInterval), irW ν x = v + x := by
    have hi : Integrable (fun x : unitInterval => v + (x : ℝ) - irW ν x) volume :=
      (hvx volume).sub (irW_integrable ν volume)
    have h0 : ∫ x, (v + (x : ℝ) - irW ν x) ∂(volume : Measure unitInterval) = 0 := by
      rw [integral_sub (hvx volume) (irW_integrable ν volume),
        integral_add (integrable_const v) (coe_integrable volume), integral_const, probReal_univ,
        one_smul, hd, hc]
      linarith
    have := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hle x)) hi).mp h0
    filter_upwards [this] with x hx
    have hx' : v + (x : ℝ) - irW ν x = 0 := hx
    linarith
  -- `ν[0, y] ≥ Wν(y)`
  have hIic : ∀ y : unitInterval, ν.real (Set.Iio y) + ν.real {y} = ν.real (Set.Iic y) := by
    intro y
    rw [← Set.Iio_union_right, measureReal_union (s₁ := Set.Iio y) (s₂ := {y})
      (Set.disjoint_singleton_right.mpr (lt_irrefl y)) (measurableSet_singleton y)]
  -- for `x₀ > 0`: `ν[0, x₀) ≥ v + x₀`
  have hf : ∀ x0 : unitInterval, 0 < (x0 : ℝ) → v + x0 ≤ ν.real (Set.Iio x0) := by
    intro x0 hx0
    by_contra hlt
    push Not at hlt
    set δ := v + x0 - ν.real (Set.Iio x0) with hδ
    have hδpos : 0 < δ := by linarith
    let a : unitInterval := ⟨max 0 ((x0 : ℝ) - δ), le_max_left _ _,
      max_le zero_le_one (by linarith [x0.2.2])⟩
    have hax : (a : ℝ) < x0 := max_lt hx0 (by linarith)
    have hsub : Set.Ioo a x0 ⊆ {x | ¬irW ν x = v + x} := by
      intro y hy hyeq
      have h1 : irW ν y ≤ ν.real (Set.Iic y) := by
        rw [← hIic]
        unfold irW
        linarith [measureReal_nonneg (μ := ν) (s := {y})]
      have h2 : ν.real (Set.Iic y) ≤ ν.real (Set.Iio x0) :=
        measureReal_mono (Set.Iic_subset_Iio.mpr hy.2)
      have h3 : (x0 : ℝ) - δ < y :=
        lt_of_le_of_lt (le_max_right _ _) (Subtype.coe_lt_coe.mpr hy.1)
      linarith
    have hnull : volume (Set.Ioo a x0) = 0 := measure_mono_null hsub (ae_iff.mp he)
    rw [unitInterval.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  have hg : ∀ x0 : unitInterval, 0 < (x0 : ℝ) →
      ν.real {x0} = 0 ∧ ν.real (Set.Iio x0) = v + x0 := by
    intro x0 hx0
    have h1 := hf x0 hx0
    have h2 := hle x0
    have h3 : 0 ≤ ν.real {x0} := measureReal_nonneg
    unfold irW at h2
    constructor <;> linarith
  -- `v = 0`, from `x₀ = 1`
  have hv : v = 0 := by
    obtain ⟨h1, h2⟩ := hg 1 (by simp)
    have h3 := hIic 1
    have huniv : Set.Iic (1 : unitInterval) = Set.univ :=
      Set.eq_univ_of_forall fun x => unitInterval.le_one'
    rw [huniv, probReal_univ, h1, h2] at h3
    simp only [Set.Icc.coe_one] at h3
    linarith
  -- no atom at `0`
  have hI0 : Set.Iio (0 : unitInterval) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => not_lt.mpr unitInterval.nonneg' hx
  have h0 : ν.real {(0 : unitInterval)} = 0 := by
    have h := hle 0
    unfold irW at h
    rw [hI0, measureReal_empty, hv] at h
    simp only [Set.Icc.coe_zero, add_zero, zero_add] at h
    linarith [measureReal_nonneg (μ := ν) (s := {0})]
  -- the distribution function is `x ↦ x`
  refine Measure.ext_of_Iic ν volume fun x => ?_
  rw [unitInterval.volume_Iic, ← ofReal_measureReal (μ := ν) (s := Set.Iic x), ← hIic]
  congr 1
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx | hx
  · have hx0 : x = 0 := Subtype.ext hx.symm
    subst hx0
    rw [hI0, measureReal_empty, h0]
    simp
  · obtain ⟨h1, h2⟩ := hg x hx
    rw [h1, h2, hv]
    ring

/-- In an equilibrium of the investment race the inequality `Wν(x) - x ≤ v₁` holds with equality
`ν`-almost everywhere (`ν` the opponent's strategy). -/
theorem ir_ae_of_eqm (μ ν : Measure unitInterval) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (v0 v1 : ℝ) (h0 : ∀ x, irW ν x - x ≤ v0)
    (h1 : ∀ y, irW μ y - y ≤ v1) (hv0 : v0 = ∫ x, (irW ν x - x) ∂μ)
    (hv1 : v1 = ∫ y, (irW μ y - y) ∂ν) : ∀ᵐ x ∂ν, irW ν x = v0 + x := by
  have hs : ∀ (ρ ρ' : Measure unitInterval) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'],
      ∫ x, (irW ρ' x - x) ∂ρ = ∫ x, irW ρ' x ∂ρ - ∫ x, (x : ℝ) ∂ρ := fun ρ ρ' _ _ =>
    integral_sub (irW_integrable ρ' ρ) (coe_integrable ρ)
  have hcross := irW_cross μ ν
  have hselfν := irW_self ν
  have hselfμ := irW_self μ
  have hlow0 : ∫ x, (irW ν x - x) ∂ν ≤ v0 := by
    calc ∫ x, (irW ν x - x) ∂ν ≤ ∫ _x, v0 ∂ν :=
          integral_mono ((irW_integrable ν ν).sub (coe_integrable ν)) (integrable_const v0) h0
      _ = v0 := by rw [integral_const, probReal_univ, one_smul]
  have hlow1 : ∫ y, (irW μ y - y) ∂μ ≤ v1 := by
    calc ∫ y, (irW μ y - y) ∂μ ≤ ∫ _y, v1 ∂μ :=
          integral_mono ((irW_integrable μ μ).sub (coe_integrable μ)) (integrable_const v1) h1
      _ = v1 := by rw [integral_const, probReal_univ, one_smul]
  rw [hs] at hlow0 hlow1 hv0 hv1
  have hI1 : Integrable (fun x : unitInterval => irW ν x - x) ν :=
    (irW_integrable ν ν).sub (coe_integrable ν)
  have heq : ∫ x, (v0 - (irW ν x - x)) ∂ν = 0 := by
    rw [integral_sub (integrable_const v0) hI1, hs,
      integral_const, probReal_univ, one_smul]
    linarith
  have hi : Integrable (fun x : unitInterval => v0 - (irW ν x - x)) ν :=
    (integrable_const v0).sub ((irW_integrable ν ν).sub (coe_integrable ν))
  have := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (h0 x)) hi).mp heq
  filter_upwards [this] with x hx
  have hx' : v0 - (irW ν x - x) = 0 := hx
  linarith

/-- **Exercise 35.2** (O&R, pp. 35-36), uniqueness: every mixed strategy Nash equilibrium of the
investment race is (uniform, uniform). -/
theorem exercise_35_2_unique (α : MeasMixedProfile fun _ : Fin 2 => unitInterval)
    (hα : IsMeasMixedNE irPayoff α) : α = irUniformProfile := by
  have hj := (claim_3_1_j irPayoff irPayoff_bounded α).mp hα
  have hdev0 : ∀ x, measDev irPayoff α 0 x = irW (α 1) x - x := fun x => measDev_ir α 0 x
  have hdev1 : ∀ x, measDev irPayoff α 1 x = irW (α 0) x - x := fun x => measDev_ir α 1 x
  have hv0 : measPayoff irPayoff α 0 = ∫ x, (irW (α 1) x - x) ∂(α 0 : Measure unitInterval) := by
    rw [measPayoff_eq_integral irPayoff irPayoff_bounded]
    simp only [hdev0]
  have hv1 : measPayoff irPayoff α 1 = ∫ x, (irW (α 0) x - x) ∂(α 1 : Measure unitInterval) := by
    rw [measPayoff_eq_integral irPayoff irPayoff_bounded]
    simp only [hdev1]
  have h0 : ∀ x, irW (α 1) x - x ≤ measPayoff irPayoff α 0 := fun x => by
    rw [← hdev0]
    exact (hj 0).1 x
  have h1 : ∀ x, irW (α 0) x - x ≤ measPayoff irPayoff α 1 := fun x => by
    rw [← hdev1]
    exact (hj 1).1 x
  have hν := ir_eq_volume_of_bounds (α 1) _ (fun x => by linarith [h0 x])
    (ir_ae_of_eqm (α 0) (α 1) _ _ h0 h1 hv0 hv1)
  have hμ := ir_eq_volume_of_bounds (α 0) _ (fun x => by linarith [h1 x])
    (ir_ae_of_eqm (α 1) (α 0) _ _ h1 h0 hv1 hv0)
  funext i
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨ProbabilityMeasure.toMeasure_injective hμ, ProbabilityMeasure.toMeasure_injective hν⟩

/-- **Exercise 35.2** (O&R, pp. 35-36). The investment race has a unique mixed strategy Nash
equilibrium: both investors spend an amount uniformly distributed on `[0, 1]`; each investor's
equilibrium payoff is `0`. -/
theorem exercise_35_2 :
    (∃! α, IsMeasMixedNE irPayoff α) ∧ ∀ i, measPayoff irPayoff irUniformProfile i = 0 :=
  ⟨⟨irUniformProfile, exercise_35_2_isMeasMixedNE, exercise_35_2_unique⟩,
    exercise_35_2_payoff_zero⟩

/-- **Exercise 35.2** (O&R, p. 36), parenthetical: the payoff functions are discontinuous (so
Glicksberg's theorem does not apply), yet the game has a mixed strategy Nash equilibrium
(`exercise_35_2_isMeasMixedNE`). -/
theorem exercise_35_2_discontinuous : ¬Continuous (irPayoff 0) := by
  intro hc
  set p : unitInterval → Fin 2 → unitInterval := fun t => update (fun _ => 0) 0 t with hp
  have hpc : Continuous p := continuous_const.update 0 continuous_id
  have hval : ∀ t : unitInterval, irPayoff 0 (p t) + t = irWin t 0 := by
    intro t
    simp only [hp, irPayoff]
    rw [update_self, update_of_ne (by decide : (0 : Fin 2) + 1 ≠ 0)]
    ring
  have hopen : IsOpen ((fun t => irPayoff 0 (p t) + t) ⁻¹' Set.Iio (3 / 4)) :=
    isOpen_Iio.preimage ((hc.comp hpc).add continuous_subtype_val)
  have hset : (fun t => irPayoff 0 (p t) + t) ⁻¹' Set.Iio (3 / 4) = {0} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff, hval]
    constructor
    · intro h
      by_contra ht
      have hpos : (0 : unitInterval) < t := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm ht)
      simp only [irWin, hpos, ↓reduceIte] at h
      norm_num at h
    · intro ht
      subst ht
      simp only [irWin, lt_irrefl, ↓reduceIte]
      norm_num
  rw [hset, Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen 0 rfl
  let t : unitInterval := ⟨min (ε / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
  have htmem : t ∈ Metric.ball (0 : unitInterval) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [Set.Icc.coe_zero, sub_zero, t]
    rw [abs_of_nonneg (le_min (by linarith) zero_le_one)]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht0 := hball htmem
  have : (t : ℝ) = 0 := by rw [ht0]; rfl
  have hpos : 0 < (t : ℝ) := lt_min (by linarith) zero_lt_one
  linarith

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Extended games, perturbed games and purification

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.2.3-3.2.4 (pp. 39-43) and the
Notes (p. 52).

* **Extended games** (§3.2.3). `extendedGame N μ` is the Bayesian game (project 01's
  `BayesianGame`, Definition 25.1) in which each player alone observes an independent,
  payoff-irrelevant type with full-support distribution `μⱼ`. A type-contingent pure profile
  `(fⱼ)` is a Nash equilibrium of it iff the induced profile `αⱼ = (fⱼ)_* μⱼ` is a mixed
  strategy Nash equilibrium (`claim_3_2_d`, through project 01's bridge to MWG Proposition
  8.E.1); BoS with three moods (`claim_3_2_c`).
* **Perturbed games** (§3.2.4). `HarsanyiPerturbation` (distributions of the perturbation
  vectors `εᵢ` on `[-1, 1]^A`), pure strategy profiles of `G(γε)` (`PerturbedProfile`) and their
  associated mixed profiles (`PerturbedProfile.induced`), the payoffs of the types
  (`perturbedTypePayoff`, `claim_3_2_e`), equilibria (`IsPerturbedEq`, `IsStrictPerturbedEq`,
  `IsEveryTypeStrictPerturbedEq`) and approachability (`IsApproachable`).
* **Harsanyi's Theorem 5** (`claim_3_2_g`): limits of equilibria of `G(γₖε)` as `γₖ → 0` are mixed
  strategy Nash equilibria, for every finite game; hence approachable profiles are equilibria
  (`isMixedNE_of_isApproachable`).
* **Statements only (OPEN):** Harsanyi's Theorems 2 and 7 (`HarsanyiTheorems2And7`, with the
  regularity conditions `IsHarsanyiAdmissible`) and Shapley's non-convergence example
  (`ShapleyNonConvergence`, `shapleyGame`). Robinson's theorem on fictitious play
  (`RobinsonTheorem`, with `IsFictitiousPlay` and `empiricalProfile`) is stated here and proved in
  `FictitiousPlay.lean` (`robinson_theorem`).
* **Claim Notes (d)** (`claim_3_notes_d`): outside strictly competitive games fictitious play
  need not approach equilibrium. In `fpGame` (player 1 wants to match, player 2 is indifferent;
  not strictly competitive) player 2 plays `k mod 2` in the periods `[10ᵏ, 10ᵏ⁺¹)` and player 1
  the more frequent of player 2's past actions (`fpPlay`, a fictitious play). Player 1's
  frequencies lag behind player 2's, so at the periods `30 · 10^(2j+1)` player 2 plays `0` with
  frequency at least `3/5` while player 1 plays `1` with frequency at least `1/5`, and a cluster
  point of these frequencies is not a mixed strategy Nash equilibrium. The example uses player
  2's indifference; Shapley's game itself stays a statement.

Departures (see the corrections): the regularity of the perturbations is not imposed in the
definitions (Exercise 42.1 violates it); strict optimality is required of almost every type;
`G(γε)` is formalised in reduced form (interim payoffs computed from the independent
distributions of the others' actions). Exercise 42.1 is in `PerturbedExamples.lean`.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function MeasureTheory
open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-! ### Images of independent type distributions -/

/-- The expected payoff of a profile of functions of independent types: if the types `θⱼ` have
weights `wⱼ` and player `j` plays `gⱼ(θⱼ)`, then
`Σ_θ (Π_j wⱼ(θⱼ)) uᵢ((gⱼ(θⱼ))ⱼ) = Σ_a (Π_j (gⱼ)_* wⱼ (aⱼ)) uᵢ(a)`, MWG's expected payoff of the
image weights `(gⱼ)_* wⱼ(a) = Σ_{gⱼ(t) = a} wⱼ(t)`. -/
theorem purif_sum_prod_comp [∀ i, DecidableEq (A i)] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]
    (N : NormalForm ι A) (w : (j : ι) → Θ j → ℝ) (g : (j : ι) → Θ j → A j) (i : ι) :
    ∑ θ : (j : ι) → Θ j, (∏ j, w j (θ j)) * N.payoff i (fun j => g j (θ j)) =
      N.mixedPayoff (fun j a => ∑ t ∈ Finset.univ.filter (fun t => g j t = a), w j t) i := by
  unfold NormalForm.mixedPayoff
  simp_rw [Finset.sum_filter, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.sum_eq_single (fun j => g j (θ j))]
  · simp
  · intro a _ ha
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (Ne.symm ha)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Putting the weight `c` on `a` and zero elsewhere scales the expected payoff of `e(a)`:
`Uₖ(σ₋ᵢ, c·e(a)) = c · Uₖ(σ₋ᵢ, e(a))`. -/
theorem purif_mixedPayoff_update_smul_pure [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (σ : (j : ι) → A j → ℝ) (i : ι) (c : ℝ) (a : A i) (k : ι) :
    N.mixedPayoff (update σ i fun b => if b = a then c else 0) k =
      c * N.mixedPayoff (update σ i (pureMixed a)) k := by
  rw [mixedPayoff_update_eq_sum_pure, Finset.sum_eq_single a]
  · simp only [↓reduceIte]
  · intro b _ hb
    simp only [hb, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

variable {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

omit [Fintype ι] [DecidableEq ι] in
/-- Every type space of a profile of mixed strategies is nonempty, so every type `tᵢ` belongs to
some type profile. -/
theorem purif_exists_profile (μ : MixedProfile Θ) (i : ι) (t : Θ i) :
    ∃ θ : (j : ι) → Θ j, θ i = t := by
  classical
  have hne : ∀ j, Nonempty (Θ j) := fun j => ⟨(mixedSupport_nonempty (μ j).2).some⟩
  exact ⟨update (fun j => (hne j).some) i t, update_self _ _ _⟩

/-- With full-support independent type distributions `μⱼ`, every type profile has positive
probability `Π_j μⱼ(θⱼ)`. -/
theorem purif_productLottery_pos (μ : MixedProfile Θ) (hμ : ∀ j t, 0 < (μ j).1 t)
    (θ : (j : ι) → Θ j) : 0 < (productLottery μ θ).toReal := by
  rw [productLottery_apply_toReal]
  exact Finset.prod_pos fun j _ => hμ j (θ j)

/-- With full-support independent type distributions every type `tᵢ` has positive prior
probability. -/
theorem purif_typeProb_pos (μ : MixedProfile Θ) (hμ : ∀ j t, 0 < (μ j).1 t) (i : ι) (t : Θ i) :
    0 < (productLottery μ).toOuterMeasure ((fun θ : (j : ι) → Θ j => θ i) ⁻¹' {t}) := by
  obtain ⟨θ, hθ⟩ := purif_exists_profile μ i t
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  refine ⟨θ, ?_, hθ⟩
  rw [PMF.mem_support_iff]
  intro h
  have := purif_productLottery_pos μ hμ θ
  rw [h, ENNReal.toReal_zero] at this
  exact lt_irrefl _ this

/-- **Claim** (O&R, §3.2.3, p. 40). The *extended game* of a finite game `N`: a Bayesian game
(Definition 25.1, project 01's `BayesianGame`) in which each player `j` alone observes a
type `θⱼ ∈ Θⱼ` (his "mood"), the types are independent with full-support distributions `μⱼ`
(states: type profiles; common prior `Π_j μⱼ(θⱼ)`; signals `τⱼ(θ) = θⱼ`), and the types are
payoff irrelevant: player `i`'s payoff at `(a, θ)` is `uᵢ(a)`. -/
noncomputable def extendedGame (N : NormalForm ι A) (μ : MixedProfile Θ)
    (hμ : ∀ j t, 0 < (μ j).1 t) : BayesianGame ι ((j : ι) → Θ j) A Θ :=
  BayesianGame.ofExpectedPayoff (fun i θ => θ i) (fun _ => productLottery μ)
    (fun i t => purif_typeProb_pos μ hμ i t) fun i y => N.payoff i y.1

/-- **Claim** (O&R, §3.2.3, p. 40). Mixed strategies as pure strategies in an extended game: "we
need the players' own (unshared) information only to be rich enough that they can create the
appropriate random variables". Let the types `θⱼ` be independent with full-support
distributions `μⱼ` and payoff irrelevant, and let player `j` of type `θⱼ` play `fⱼ(θⱼ)`, so that
the induced distribution of `j`'s action is `αⱼ = (fⱼ)_* μⱼ`. Then the pure strategy profile
`(fⱼ)` is a Nash equilibrium of the extended Bayesian game (Definition 26.1) iff `α` is a mixed
strategy Nash equilibrium of the original game. -/
theorem claim_3_2_d [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (μ : MixedProfile Θ) (hμ : ∀ j t, 0 < (μ j).1 t) (f : (j : ι) → Θ j → A j)
    (α : MixedProfile A)
    (hf : ∀ j a, (α j).1 a = ∑ t ∈ Finset.univ.filter (fun t => f j t = a), (μ j).1 t) :
    (extendedGame N μ hμ).IsNashEquilibrium (fun k => f k.1 k.2) ↔ IsMixedNE N α := by
  classical
  set F := productLottery μ with hF
  set M : MWG.SimultaneousMoveGames.BayesianGame ι A Θ :=
    ⟨fun θ => (F θ).toReal, fun i y _ => N.payoff i y⟩ with hM
  have hbr := BayesianGame.isNashEquilibrium_iff_isBNE F
    (fun i t => purif_typeProb_pos μ hμ i t) (fun i y _ => N.payoff i y) (fun k => f k.1 k.2)
  have hprior : M.IsPrior := by
    refine ⟨fun θ => ENNReal.toReal_nonneg, ?_⟩
    simp only [hM, hF, productLottery_apply_toReal]
    exact (NormalForm.sum_prod_mixed fun j => (μ j).2).2
  -- the gain of type `t` from the action `a`
  have hgain : ∀ i (t : Θ i) (a : A i), M.typeGain (fun i t => f i t) i t a =
      (μ i).1 t * expectedPayoff N (update α i (degenerate a)) i := by
    intro i t a
    unfold MWG.SimultaneousMoveGames.BayesianGame.typeGain
    rw [Finset.sum_filter]
    have hc := purif_sum_prod_comp N
      (update (fun j => (μ j).1) i fun s => if s = t then (μ i).1 t else 0)
      (update f i fun _ => a) i
    have himg : (fun j b => ∑ s ∈ Finset.univ.filter
        (fun s => update f i (fun _ => a) j s = b),
          update (fun j => (μ j).1) i (fun s => if s = t then (μ i).1 t else 0) j s) =
        update (mixedVals α) i fun b => if b = a then (μ i).1 t else 0 := by
      funext j b
      by_cases hj : j = i
      · subst hj
        simp only [update_self, Finset.sum_filter]
        by_cases hb : b = a
        · simp [hb]
        · simp [hb, Ne.symm hb]
      · simp only [update_of_ne hj, mixedVals]
        exact (hf j b).symm
    rw [himg, purif_mixedPayoff_update_smul_pure, ← degenerate_val, ← expectedPayoff_update]
      at hc
    rw [← hc]
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases hθ : θ i = t
    · simp only [hθ, ↓reduceIte, hM, hF, productLottery_apply_toReal]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj
          simp [hθ]
        · simp only [update_of_ne hj]
      · congr 1
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [update_self]
        · simp only [update_of_ne hj, MWG.SimultaneousMoveGames.BayesianGame.play]
    · simp only [hθ, ↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hθ]), zero_mul]
  -- every type has positive probability
  have hprob : ∀ i (t : Θ i), 0 < M.typeProb i t := by
    intro i t
    obtain ⟨θ, hθ⟩ := purif_exists_profile μ i t
    exact Finset.sum_pos' (fun θ _ => ENNReal.toReal_nonneg)
      ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩, purif_productLottery_pos μ hμ θ⟩
  refine hbr.trans ?_
  rw [MWG.SimultaneousMoveGames.BayesianGame.proposition_8_E_1 M hprior, lemma_33_2_pure]
  simp only [MWG.SimultaneousMoveGames.BayesianGame.condPayoff,
    div_le_div_iff_of_pos_right (hprob _ _), hgain, mul_le_mul_iff_right₀ (hμ _ _)]
  constructor
  · intro h i a ha b
    have hpos : 0 < ∑ t ∈ Finset.univ.filter (fun t => f i t = a), (μ i).1 t := hf i a ▸ ha
    obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hft : f i t = a := (Finset.mem_filter.mp ht).2
    exact hft ▸ h i t (hprob i t) b
  · intro h i t _ b
    refine h i (f i t) ?_ b
    rw [hf]
    exact lt_of_lt_of_le (hμ i t) (Finset.single_le_sum (fun s _ => (μ i).2.1 s)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩))

/-! ### BoS with three moods (§3.2.3, p. 40) -/

/-- Each of three moods occurs one-third of the time. -/
noncomputable def thirdMood : MixedStrategy (Fin 3) :=
  ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp only [Fin.sum_univ_three]; norm_num⟩

/-- The moods of the two players are independent, each uniform on three moods. -/
noncomputable def moodsProfile : MixedProfile fun _ : Fin 2 => Fin 3 := fun _ => thirdMood

/-- The behaviour of p. 40: player 1 chooses Bach (`0`) in moods 1 and 2 and Stravinsky (`1`) in
mood 3; player 2 chooses Bach in mood 1 and Stravinsky in moods 2 and 3. -/
def bosMoodPlay : (j : Fin 2) → Fin 3 → Fin 2 :=
  ![fun m => if m = 2 then 1 else 0, fun m => if m = 0 then 0 else 1]

/-- The behaviour of p. 40 induces the mixed strategies `(2/3, 1/3)` and `(1/3, 2/3)`. -/
theorem bosMoodPlay_induces (j : Fin 2) (a : Fin 2) :
    (bosMixedNE j).1 a =
      ∑ t ∈ Finset.univ.filter (fun t => bosMoodPlay j t = a), (moodsProfile j).1 t := by
  rw [Finset.sum_filter, Fin.sum_univ_three]
  fin_cases j <;> fin_cases a <;>
    simp [bosMixedNE, bosMoodPlay, moodsProfile, thirdMood, mix2, prof2] <;> norm_num

/-- **Claim** (O&R, §3.2.3, p. 40). BoS with three independent, equally likely,
payoff-irrelevant moods for each player: if player 1 chooses Bach in moods 1 and 2 and Stravinsky
in mood 3, and player 2 chooses Bach in mood 1 and Stravinsky in moods 2 and 3, this behaviour is
a pure strategy Nash equilibrium of the Bayesian game, and it corresponds exactly to the mixed
strategy Nash equilibrium `((2/3, 1/3), (1/3, 2/3))` of BoS. -/
theorem claim_3_2_c :
    (extendedGame bosPayoff moodsProfile fun _ _ => by
        simp only [moodsProfile, thirdMood]; norm_num).IsNashEquilibrium
      (fun k => bosMoodPlay k.1 k.2) ∧
    ∀ j a, (bosMixedNE j).1 a =
      ∑ t ∈ Finset.univ.filter (fun t => bosMoodPlay j t = a), (moodsProfile j).1 t := by
  refine ⟨(claim_3_2_d bosPayoff moodsProfile _ bosMoodPlay bosMixedNE
    bosMoodPlay_induces).mpr ?_, bosMoodPlay_induces⟩
  rw [example_34_1_iff]
  right; right
  simp [bosMixedNE, mix2, prof2]

/-! ### The perturbed game `G(γε)` (§3.2.4, pp. 41-42) -/

/-- The cube `[-1, 1]^A` of perturbation vectors `(εᵢ(a))_{a ∈ A}`: the range of `εᵢ`. -/
def perturbCube (A : ι → Type*) : Set (Profile A → ℝ) := {t | ∀ a, t a ∈ Set.Icc (-1 : ℝ) 1}

/-- **Claim** (O&R, §3.2.4, pp. 41-42). The random payoff perturbations
`ε = (εᵢ(a))_{i ∈ N, a ∈ A}` of Harsanyi's model: for each player `i` the distribution of the
vector `εᵢ = (εᵢ(a))_{a ∈ A}`, a probability measure on `ℝ^A` concentrated on the cube
`[-1, 1]^A` (the range of the `εᵢ(a)`). The vectors `εᵢ` are independent across players, which
is built into the payoffs of the types (`perturbedTypePayoff`). The regularity conditions of the
book (a continuously differentiable density and an absolutely continuous distribution function)
are not imposed: they are needed only for Harsanyi's Theorems 2 and 7 (claim 3.2 (f), OPEN), and
the perturbation of Exercise 42.1 does not satisfy them (see `PerturbedExamples.lean`). -/
structure HarsanyiPerturbation (ι : Type*) (A : ι → Type*) where
  /-- The distribution of player `i`'s perturbation vector `εᵢ`. -/
  dist : ι → Measure (Profile A → ℝ)
  /-- Each distribution is a probability measure. -/
  isProbabilityMeasure_dist : ∀ i, IsProbabilityMeasure (dist i)
  /-- Almost surely every `εᵢ(a)` lies in `[-1, 1]`. -/
  ae_mem_cube : ∀ i, ∀ᵐ t ∂dist i, t ∈ perturbCube A

/-- A pure strategy profile of the perturbed Bayesian game `G(γε)`: player `i`'s type is the
realisation `t = (εᵢ(a))_{a ∈ A}` of his perturbation, and `act i t` is the action of type `t`.
The strategies are measurable (each action is chosen on a measurable set of types), so that they
induce distributions on actions. -/
structure PerturbedProfile (ι : Type*) (A : ι → Type*) where
  /-- The action `sᵢ(t)` of type `t` of player `i`. -/
  act : (i : ι) → (Profile A → ℝ) → A i
  /-- Each action is chosen on a measurable set of types. -/
  measurableSet_act : ∀ i x, MeasurableSet (act i ⁻¹' {x})

/-- The mixed strategy profile associated with a pure strategy profile of `G(γε)`: player `i`
chooses `x` with probability `αᵢ(x) = Prob(sᵢ(εᵢ) = x)`. -/
noncomputable def PerturbedProfile.induced (E : HarsanyiPerturbation ι A)
    (σ : PerturbedProfile ι A) : MixedProfile A := fun i =>
  ⟨fun x => (E.dist i (σ.act i ⁻¹' {x})).toReal, fun _ => ENNReal.toReal_nonneg, by
    have := E.isProbabilityMeasure_dist i
    rw [← ENNReal.toReal_sum fun x _ => measure_ne_top _ _,
      sum_measure_preimage_singleton _ fun x _ => σ.measurableSet_act i x]
    simp⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The probability `αᵢ(x)` of `x` in the associated profile. -/
theorem PerturbedProfile.induced_apply (E : HarsanyiPerturbation ι A) (σ : PerturbedProfile ι A)
    (i : ι) (x : A i) : (σ.induced E i).1 x = (E.dist i (σ.act i ⁻¹' {x})).toReal := rfl

/-- The game with payoffs `uⱼ(a) + γ t(a)`: player `i`'s payoffs when his perturbation vector is
`t` and the perturbation is scaled by `γ`. -/
def perturbedForm (N : NormalForm ι A) (γ : ℝ) (t : Profile A → ℝ) : NormalForm ι A :=
  ⟨fun j a => N.payoff j a + γ * t a⟩

/-- **Claim** (O&R, §3.2.4, p. 42). The expected payoff in `G(γε)` of type `t` of player `i` from
the action `x` when the others' strategies induce `α₋ᵢ`: the expected value of
`uᵢ(a) + γ t(a)` when `aᵢ = x` and the others' actions are independent with distributions `α₋ᵢ`.
(Since the `εⱼ` are independent, a type's information says nothing about the others' types,
so this is the conditional expected payoff of the type.) -/
noncomputable def perturbedTypePayoff (N : NormalForm ι A) (γ : ℝ) (t : Profile A → ℝ)
    (α : MixedProfile A) (i : ι) [∀ i, DecidableEq (A i)] (x : A i) : ℝ :=
  expectedPayoff (perturbedForm N γ t) (update α i (degenerate x)) i

/-- **Claim** (O&R, §3.2.4, p. 42). A pure strategy equilibrium of the Bayesian game `G(γε)`
(Definition 26.1 with a continuum of types): every type `t ∈ [-1, 1]^A` of every player chooses
an optimal action given the distributions of the others' actions. -/
def IsPerturbedEq [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (E : HarsanyiPerturbation ι A)
    (γ : ℝ) (σ : PerturbedProfile ι A) : Prop :=
  ∀ i, ∀ t ∈ perturbCube A, ∀ x, perturbedTypePayoff N γ t (σ.induced E) i x ≤
    perturbedTypePayoff N γ t (σ.induced E) i (σ.act i t)

/-- **Claim** (O&R, §3.2.4, p. 42). A pure strategy equilibrium of `G(γε)` in which the action of
(almost) every type is strictly optimal. O&R write "the action chosen by each type is strictly
optimal"; with a continuum of types the indifferent types cannot be avoided, but they form a
null set: we require strict optimality for almost every type (see
`IsEveryTypeStrictPerturbedEq` and `exercise_42_1_a_every_type` for the literal reading). -/
def IsStrictPerturbedEq [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (E : HarsanyiPerturbation ι A) (γ : ℝ) (σ : PerturbedProfile ι A) : Prop :=
  IsPerturbedEq N E γ σ ∧ ∀ i, ∀ᵐ t ∂E.dist i, ∀ x, x ≠ σ.act i t →
    perturbedTypePayoff N γ t (σ.induced E) i x <
      perturbedTypePayoff N γ t (σ.induced E) i (σ.act i t)

/-- The literal reading of p. 42: a pure strategy equilibrium of `G(γε)` in which the action of
every type in `[-1, 1]^A` is strictly optimal. -/
def IsEveryTypeStrictPerturbedEq [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (E : HarsanyiPerturbation ι A) (γ : ℝ) (σ : PerturbedProfile ι A) : Prop :=
  ∀ i, ∀ t ∈ perturbCube A, ∀ x, x ≠ σ.act i t →
    perturbedTypePayoff N γ t (σ.induced E) i x <
      perturbedTypePayoff N γ t (σ.induced E) i (σ.act i t)

/-- **Claim** (O&R, §3.2.4, p. 42). A mixed strategy profile `α` of `G` is *approachable under
`ε`* if it is the limit, as the size `γ` of the perturbation vanishes, of the mixed strategy
profiles associated with pure strategy equilibria of `G(γε)` in which the action of (almost)
every type is strictly optimal: there are `γₖ > 0` with `γₖ → 0` and such equilibria `σₖ` of
`G(γₖε)` whose associated profiles converge to `α`. -/
def IsApproachable [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (E : HarsanyiPerturbation ι A)
    (α : MixedProfile A) : Prop :=
  ∃ (γ : ℕ → ℝ) (σ : ℕ → PerturbedProfile ι A), (∀ k, 0 < γ k) ∧ Tendsto γ atTop (𝓝 0) ∧
    (∀ k, IsStrictPerturbedEq N E (γ k) (σ k)) ∧
    ∀ i x, Tendsto (fun k => ((σ k).induced E i).1 x) atTop (𝓝 ((α i).1 x))

/-- The expected payoff in the perturbed game splits into the expected payoff in `G` and `γ`
times the expected perturbation. -/
theorem expectedPayoff_perturbedForm (N : NormalForm ι A) (γ : ℝ) (t : Profile A → ℝ)
    (β : MixedProfile A) (i : ι) :
    expectedPayoff (perturbedForm N γ t) β i =
      expectedPayoff N β i + γ * ∑ a : Profile A, (∏ j, (β j).1 (a j)) * t a := by
  simp only [expectedPayoff, NormalForm.mixedPayoff, perturbedForm, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mixedVals]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The expected perturbation of a type in `[-1, 1]^A` lies in `[-1, 1]`. -/
theorem abs_expected_perturbation_le (β : MixedProfile A) {t : Profile A → ℝ}
    (ht : t ∈ perturbCube A) : |∑ a : Profile A, (∏ j, (β j).1 (a j)) * t a| ≤ 1 := by
  have hw : IsMixedStrategy fun a : Profile A => ∏ j, (β j).1 (a j) :=
    NormalForm.sum_prod_mixed fun j => (β j).2
  exact abs_le.mpr ⟨le_mixed_wsum hw fun a => (ht a).1, mixed_wsum_le hw fun a => (ht a).2⟩

/-- **Claim** (O&R, §3.2.4, pp. 41-42). In `G(γε)` the payoff of type `t ∈ [-1, 1]^A` of player
`i` from `x` is `Uᵢ(α₋ᵢ, e(x))` plus `γ` times the expected perturbation, so it differs from the
payoff in `G` by at most `|γ|`: the perturbations are small when `γ` is small. -/
theorem claim_3_2_e [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (γ : ℝ)
    {t : Profile A → ℝ} (ht : t ∈ perturbCube A) (α : MixedProfile A) (i : ι) (x : A i) :
    perturbedTypePayoff N γ t α i x = expectedPayoff N (update α i (degenerate x)) i +
        γ * ∑ a : Profile A, (∏ j, (update α i (degenerate x) j).1 (a j)) * t a ∧
      |perturbedTypePayoff N γ t α i x - expectedPayoff N (update α i (degenerate x)) i| ≤
        |γ| := by
  have h := expectedPayoff_perturbedForm N γ t (update α i (degenerate x)) i
  refine ⟨h, ?_⟩
  rw [perturbedTypePayoff, h, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg γ) (abs_expected_perturbation_le _ ht)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- **Claim** (O&R, §3.2.4, p. 42): "each player has infinitely many types": the cube
`[-1, 1]^A` of possible realisations of `εᵢ` is infinite (for nonempty action sets). -/
theorem claim_3_2_e_infinite [Nonempty (Profile A)] : (perturbCube A).Infinite := by
  have hinj : Injective fun c : Set.Icc (-1 : ℝ) 1 => fun _ : Profile A => (c : ℝ) := by
    intro c d h
    exact Subtype.ext (congrFun h (Classical.arbitrary _))
  have : Infinite (Set.Icc (-1 : ℝ) 1) := (Set.Icc_infinite (by norm_num)).to_subtype
  exact Set.infinite_of_injective_forall_mem hinj fun c _ => c.2

/-! ### Harsanyi's Theorem 5 (claim 3.2 (g)) -/

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- A set of positive measure contains a type in `[-1, 1]^A`. -/
theorem exists_mem_perturbCube_of_ne_zero (E : HarsanyiPerturbation ι A) (i : ι)
    {S : Set (Profile A → ℝ)} (hS : E.dist i S ≠ 0) : ∃ t ∈ S, t ∈ perturbCube A := by
  by_contra h
  refine hS (measure_mono_null (fun t ht => ?_) (ae_iff.mp (E.ae_mem_cube i)))
  exact fun hc => h ⟨t, ht, hc⟩

/-- Pure deviations against converging profiles: `Uᵢ(α^k₋ᵢ, e(x)) → Uᵢ(α₋ᵢ, e(x))` when the
profiles `α^k` converge to `α` action by action. -/
theorem tendsto_expectedPayoff_update_degenerate [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    {β : ℕ → MixedProfile A} {α : MixedProfile A}
    (h : ∀ i x, Tendsto (fun k => (β k i).1 x) atTop (𝓝 ((α i).1 x))) (i : ι) (x : A i) :
    Tendsto (fun k => expectedPayoff N (update (β k) i (degenerate x)) i) atTop
      (𝓝 (expectedPayoff N (update α i (degenerate x)) i)) := by
  simp only [expectedPayoff_update, degenerate_val]
  refine ((continuous_mixedPayoff N i).tendsto _).comp ?_
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun y => ?_
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    exact tendsto_const_nhds
  · simp only [update_of_ne hj, mixedVals]
    exact h j y

/-- **Claim** (O&R, §3.2.4, p. 42; Harsanyi (1973), Theorem 5). The limit of any convergent
sequence of (mixed strategy profiles associated with) pure strategy equilibria of the perturbed
games `G(γₖε)`, as the size `γₖ` of the perturbation vanishes, is a mixed strategy Nash
equilibrium of `G`. Proved for every finite game and every perturbation with values in
`[-1, 1]` (no regularity of the distributions and no strict optimality are needed): an action
used with positive probability in the limit is, for large `k`, the choice of some type, hence a
`2|γₖ|`-best response to `α^k₋ᵢ` in `G`; let `k → ∞` and apply Lemma 33.2. -/
theorem claim_3_2_g [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (E : HarsanyiPerturbation ι A)
    (γ : ℕ → ℝ) (σ : ℕ → PerturbedProfile ι A) (α : MixedProfile A)
    (hγ : Tendsto γ atTop (𝓝 0)) (heq : ∀ k, IsPerturbedEq N E (γ k) (σ k))
    (hconv : ∀ i x, Tendsto (fun k => ((σ k).induced E i).1 x) atTop (𝓝 ((α i).1 x))) :
    IsMixedNE N α := by
  rw [lemma_33_2_pure]
  intro i a ha b
  have hev : ∀ᶠ k in atTop, 0 < ((σ k).induced E i).1 a := (hconv i a).eventually (lt_mem_nhds ha)
  have hbound : ∀ᶠ k in atTop,
      expectedPayoff N (update ((σ k).induced E) i (degenerate b)) i ≤
        expectedPayoff N (update ((σ k).induced E) i (degenerate a)) i + 2 * |γ k| := by
    filter_upwards [hev] with k hk
    have hne : E.dist i ((σ k).act i ⁻¹' {a}) ≠ 0 := by
      intro h0
      rw [PerturbedProfile.induced_apply, h0, ENNReal.toReal_zero] at hk
      exact lt_irrefl _ hk
    obtain ⟨t, hta, htc⟩ := exists_mem_perturbCube_of_ne_zero E i hne
    have h := heq k i t htc b
    rw [show (σ k).act i t = a from hta] at h
    have hb := claim_3_2_e N (γ k) htc ((σ k).induced E) i b
    have ha' := claim_3_2_e N (γ k) htc ((σ k).induced E) i a
    have hb2 := abs_le.mp hb.2
    have ha2 := abs_le.mp ha'.2
    linarith
  have h2 : Tendsto (fun k => 2 * |γ k|) atTop (𝓝 0) := by
    simpa using hγ.abs.const_mul 2
  have := le_of_tendsto_of_tendsto (tendsto_expectedPayoff_update_degenerate N hconv i b)
    ((tendsto_expectedPayoff_update_degenerate N hconv i a).add h2) hbound
  simpa using this

/-- **Claim** (O&R, §3.2.4, p. 42). Every mixed strategy profile that is approachable under a
perturbation is a mixed strategy Nash equilibrium (from Harsanyi's Theorem 5, `claim_3_2_g`):
"a mixed strategy equilibrium of `G` with this property is approachable". -/
theorem isMixedNE_of_isApproachable [∀ i, DecidableEq (A i)] {N : NormalForm ι A}
    {E : HarsanyiPerturbation ι A} {α : MixedProfile A} (h : IsApproachable N E α) :
    IsMixedNE N α := by
  obtain ⟨γ, σ, -, hγ, heq, hconv⟩ := h
  exact claim_3_2_g N E γ σ α hγ (fun k => (heq k).1) hconv

/-! ### Harsanyi's Theorems 2 and 7 (claim 3.2 (f)): statement only -/

/-- The regularity conditions of p. 42: each `εᵢ` has a continuously differentiable density on
`ℝ^A` (so its distribution function is absolutely continuous). -/
def IsHarsanyiAdmissible (E : HarsanyiPerturbation ι A) : Prop :=
  ∀ i, ∃ ρ : (Profile A → ℝ) → ℝ, ContDiff ℝ 1 ρ ∧ (∀ t, 0 ≤ ρ t) ∧
    E.dist i = volume.withDensity fun t => ENNReal.ofReal (ρ t)

/-- **Claim** (O&R, §3.2.4, p. 42; Harsanyi (1973), Theorems 2 and 7), *statement only* (OPEN,
not proved here): for almost every game `G` (Lebesgue-almost every payoff vector
`u ∈ ℝ^{N × A}`) and every admissible perturbation `ε*`, every mixed strategy Nash equilibrium of
`G` is approachable under `ε*`. ("Almost any" equilibrium of a generic game is every
equilibrium, since generic games have finitely many, all regular.) -/
def HarsanyiTheorems2And7 (ι : Type*) [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] : Prop :=
  ∀ᵐ u ∂(volume : Measure (ι → Profile A → ℝ)), ∀ E : HarsanyiPerturbation ι A,
    IsHarsanyiAdmissible E → ∀ α : MixedProfile A, IsMixedNE ⟨u⟩ α → IsApproachable ⟨u⟩ E α

/-! ### Fictitious play (Notes, p. 52): definitions and statements -/

/-- The empirical frequencies of the actions in the first `n + 1` periods of a sequence of
action profiles: `αⱼ(x) = #{s ≤ n | aˢⱼ = x}/(n + 1)`. -/
noncomputable def empiricalProfile [∀ i, DecidableEq (A i)] (a : ℕ → Profile A) (n : ℕ) :
    MixedProfile A := fun j =>
  ⟨fun x => ((Finset.range (n + 1)).filter (fun s => a s j = x)).card / ((n : ℝ) + 1),
    fun _ => by positivity, by
      rw [← Finset.sum_div, ← Nat.cast_sum,
        ← Finset.card_eq_sum_card_fiberwise fun s _ => Finset.mem_univ (a s j)]
      simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)⟩

/-- **Claim** (O&R, Notes, p. 52). *Fictitious play* (Brown 1951): in every period each player
chooses a best response to the empirical frequencies of the other players' past actions. -/
def IsFictitiousPlay [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (a : ℕ → Profile A) : Prop :=
  ∀ n i (y : A i), expectedPayoff N (update (empiricalProfile a n) i (degenerate y)) i ≤
    expectedPayoff N (update (empiricalProfile a n) i (degenerate (a (n + 1) i))) i

/-- **Claim** (O&R, Notes, p. 52; Robinson 1951), the statement (proved as `robinson_theorem` in
`FictitiousPlay.lean`): in a finite two-player zero-sum game every fictitious play converges in
beliefs to the mixed strategy Nash equilibria: every cluster point of the empirical frequencies
is a mixed strategy Nash equilibrium. -/
def RobinsonTheorem {B : Fin 2 → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (N : NormalForm (Fin 2) B) : Prop :=
  (∀ b, N.payoff 1 b = -N.payoff 0 b) → ∀ a : ℕ → Profile B, IsFictitiousPlay N a →
    ∀ β, MapClusterPt β atTop (empiricalProfile a) → IsMixedNE N β

/-- Shapley's (1964, §5) two-player game with three actions each, in the form `u₁ = I`,
`u₂ = P` (the identity and the cyclic permutation matrix): player 1 gets `1` when the column
matches her row, player 2 gets `1` when his column is one step ahead of the row (cyclically),
all other payoffs `0`. Relabelling player 2's actions `y ↦ y + 1` gives the table of Fudenberg
and Levine (1998, §2.8) (`u₁ = 1` iff `y = x + 1`, `u₂ = 1` iff `y = x - 1`). -/
def shapleyGame : NormalForm (Fin 2) fun _ => Fin 3 :=
  payoffTable (fun x y => if y = x then 1 else 0) fun x y => if y = x + 1 then 1 else 0

/-- **Claim** (O&R, Notes, p. 52; Shapley 1964, §5), *statement only* (OPEN, not proved here):
in games that are not strictly competitive fictitious play need not converge; in Shapley's game
there is a fictitious play whose empirical frequencies do not converge. -/
def ShapleyNonConvergence : Prop :=
  ∃ a : ℕ → Profile fun _ : Fin 2 => Fin 3, IsFictitiousPlay shapleyGame a ∧
    ¬∃ β, Tendsto (empiricalProfile a) atTop (𝓝 β)

/-! ### Claim Notes (d): fictitious play need not approach equilibrium -/

/-- **Claim** (O&R, Notes, p. 52), the game of `claim_3_notes_d`: two actions each; player 1
gets `1` when his action matches player 2's (`u₁(x, y) = [x = y]`), player 2 is indifferent
(`u₂ = 0`). -/
def fpGame : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable (fun x y => if y = x then 1 else 0) fun _ _ => 0

/-- Player 2's actions in `claim_3_notes_d`: in the periods `s ∈ [10ᵏ, 10ᵏ⁺¹)` he plays
`k mod 2` (and `0` in period `0`). -/
def fpB (s : ℕ) : Fin 2 := if Odd (Nat.log 10 s) then 1 else 0

/-- Player 1's actions in `claim_3_notes_d`: `0` in period `0`, and afterwards the more frequent
of player 2's past actions (`0` in a tie). -/
def fpA (n : ℕ) : Fin 2 :=
  match n with
  | 0 => 0
  | m + 1 => if ((Finset.range (m + 1)).filter fun s => fpB s = 1).card ≤
      ((Finset.range (m + 1)).filter fun s => fpB s = 0).card then 0 else 1

/-- The play of `claim_3_notes_d`: `aˢ = (fpA s, fpB s)`. -/
def fpPlay (s : ℕ) : Profile fun _ : Fin 2 => Fin 2 := ![fpA s, fpB s]

/-- Player 1's empirical frequencies in `fpPlay`. -/
theorem fp_emp_zero (n : ℕ) (x : Fin 2) : (empiricalProfile fpPlay n 0).1 x =
    ((Finset.range (n + 1)).filter fun s => fpA s = x).card / ((n : ℝ) + 1) := rfl

/-- Player 2's empirical frequencies in `fpPlay`. -/
theorem fp_emp_one (n : ℕ) (x : Fin 2) : (empiricalProfile fpPlay n 1).1 x =
    ((Finset.range (n + 1)).filter fun s => fpB s = x).card / ((n : ℝ) + 1) := rfl

/-- **Claim** (O&R, Notes, p. 52): `fpPlay` is a fictitious play of `fpGame`. -/
theorem fpPlay_isFictitiousPlay : IsFictitiousPlay fpGame fpPlay := by
  intro n i y
  fin_cases i
  · simp only [fpGame, Fin.zero_eta, Fin.isValue]
    rw [expectedPayoff_payoffTable_dev_zero, expectedPayoff_payoffTable_dev_zero,
      Fin.sum_univ_two, Fin.sum_univ_two, fp_emp_one, fp_emp_one]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hA : fpPlay (n + 1) 0 = fpA (n + 1) := rfl
    rw [hA]
    by_cases h : ((Finset.range (n + 1)).filter fun s => fpB s = 1).card ≤
        ((Finset.range (n + 1)).filter fun s => fpB s = 0).card
    · have ha : fpA (n + 1) = 0 := by simp only [fpA, h, ite_true]
      rw [ha]
      fin_cases y
      · simp
      · simpa using div_le_div_of_nonneg_right (by exact_mod_cast h) hpos.le
    · have ha : fpA (n + 1) = 1 := by simp only [fpA, h, ite_false]
      rw [ha]
      fin_cases y
      · simpa using div_le_div_of_nonneg_right (by exact_mod_cast (not_le.mp h).le) hpos.le
      · simp
  · simp only [fpGame, Fin.mk_one, Fin.isValue]
    rw [expectedPayoff_payoffTable_dev_one, expectedPayoff_payoffTable_dev_one]

/-- In the periods `[10ᵏ, 10ᵏ⁺¹)` player 2 plays `k mod 2`. -/
theorem fpB_of_mem {k s : ℕ} (h1 : 10 ^ k ≤ s) (h2 : s < 10 ^ (k + 1)) :
    fpB s = if Odd k then 1 else 0 := by
  rw [fpB, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

/-- Player 2's two action counts add up to the number of periods. -/
theorem fp_card_add (m : ℕ) : ((Finset.range (m + 1)).filter fun s => fpB s = 0).card +
    ((Finset.range (m + 1)).filter fun s => fpB s = 1).card = m + 1 := by
  conv_rhs => rw [← Finset.card_range (m + 1),
    ← Finset.card_filter_add_card_filter_not (fun s => fpB s = 0)]
  congr 2
  refine Finset.filter_congr fun s _ => ?_
  generalize fpB s = x
  fin_cases x <;> simp

/-- With `K = 10^(2j+1)`, player 2 plays `1` in the periods `[K, 10K)`. -/
theorem fpB_odd_block (j : ℕ) {s : ℕ} (h1 : 10 ^ (2 * j + 1) ≤ s)
    (h2 : s < 10 * 10 ^ (2 * j + 1)) : fpB s = 1 := by
  rw [fpB_of_mem h1 (by rwa [pow_succ, mul_comm])]
  simp [odd_two_mul_add_one j]

/-- With `K = 10^(2j+1)`, player 2 plays `0` in the periods `[10K, 100K)`. -/
theorem fpB_even_block (j : ℕ) {s : ℕ} (h1 : 10 * 10 ^ (2 * j + 1) ≤ s)
    (h2 : s < 100 * 10 ^ (2 * j + 1)) : fpB s = 0 := by
  have e1 : 10 * 10 ^ (2 * j + 1) = 10 ^ (2 * j + 2) := by ring
  have e2 : 100 * 10 ^ (2 * j + 1) = 10 ^ (2 * j + 2 + 1) := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hev : ¬Odd (2 * j + 2) := Nat.not_odd_iff_even.mpr ⟨j + 1, by ring⟩
  rw [fpB_of_mem h1 h2]
  simp [hev]

/-- Player 1 lags: with `K = 10^(2j+1)`, in the periods `m + 1` with `10K ≤ m < 17K` action
`1` is still the more frequent of player 2's past actions, so player 1 plays `1`. -/
theorem fpA_lag (j : ℕ) {m : ℕ} (h1 : 10 * 10 ^ (2 * j + 1) ≤ m)
    (h2 : m < 17 * 10 ^ (2 * j + 1)) : fpA (m + 1) = 1 := by
  set K := 10 ^ (2 * j + 1) with hK
  have hc1 : 9 * K ≤ ((Finset.range (m + 1)).filter fun s => fpB s = 1).card := by
    have hsub : Finset.Ico K (10 * K) ⊆ (Finset.range (m + 1)).filter fun s => fpB s = 1 := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fpB_odd_block j hs.1 hs.2⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h
    omega
  have hsum := fp_card_add m
  have hlt : ¬((Finset.range (m + 1)).filter fun s => fpB s = 1).card ≤
      ((Finset.range (m + 1)).filter fun s => fpB s = 0).card := by omega
  simp only [fpA, hlt, ite_false]

/-- At the period `n = 30K` (`K = 10^(2j+1)`) player 2's frequency of `0` is at least `3/5`
while player 1's frequency of `1` is at least `1/5`. -/
theorem fp_mem (j : ℕ) :
    3 / 5 ≤ (empiricalProfile fpPlay (30 * 10 ^ (2 * j + 1)) 1).1 0 ∧
      1 / 5 ≤ (empiricalProfile fpPlay (30 * 10 ^ (2 * j + 1)) 0).1 1 := by
  set K := 10 ^ (2 * j + 1) with hK
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by norm_num)
  have hpos : (0 : ℝ) < ((30 * K : ℕ) : ℝ) + 1 := by positivity
  have hB : 20 * K ≤ ((Finset.range (30 * K + 1)).filter fun s => fpB s = 0).card := by
    have hsub : Finset.Ico (10 * K) (30 * K) ⊆
        (Finset.range (30 * K + 1)).filter fun s => fpB s = 0 := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fpB_even_block j hs.1 (by omega)⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h
    omega
  have hA : 7 * K ≤ ((Finset.range (30 * K + 1)).filter fun s => fpA s = 1).card := by
    have hsub : Finset.Ico (10 * K + 1) (17 * K + 1) ⊆
        (Finset.range (30 * K + 1)).filter fun s => fpA s = 1 := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_filter, Finset.mem_range]
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      exact ⟨by omega, fpA_lag j (by omega) (by omega)⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h
    omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hBr : (20 * K : ℝ) ≤ (((Finset.range (30 * K + 1)).filter fun s => fpB s = 0).card : ℝ) :=
    by exact_mod_cast hB
  have hAr : (7 * K : ℝ) ≤ (((Finset.range (30 * K + 1)).filter fun s => fpA s = 1).card : ℝ) :=
    by exact_mod_cast hA
  rw [fp_emp_one, fp_emp_zero, le_div_iff₀ hpos, le_div_iff₀ hpos]
  push_cast
  constructor <;> linarith

/-- **Claim** (O&R, Notes, p. 52; the point of Shapley 1964, §5): outside strictly competitive
games fictitious play need not approach the mixed strategy Nash equilibria. In `fpGame`, which
is not strictly competitive, `fpPlay` is a fictitious play whose empirical frequencies have a
cluster point that is not a mixed strategy Nash equilibrium (so Robinson's conclusion
`RobinsonTheorem` fails for it). -/
theorem claim_3_notes_d :
    ¬(StrategicGame.ofPayoff fpGame).IsStrictlyCompetitive ∧ IsFictitiousPlay fpGame fpPlay ∧
      ∃ β, MapClusterPt β atTop (empiricalProfile fpPlay) ∧ ¬IsMixedNE fpGame β := by
  refine ⟨fun h => ?_, fpPlay_isFictitiousPlay, ?_⟩
  · have h1 := (h ![1, 0] ![0, 0]).mpr (le_refl (0 : ℝ))
    change fpGame.payoff 0 ![0, 0] ≤ fpGame.payoff 0 ![1, 0] at h1
    norm_num [fpGame, payoffTable] at h1
  · have hcpt : CompactSpace (MixedStrategy (Fin 2)) :=
      isCompact_iff_compactSpace.mp (isCompact_mixedExtension (Fin 2))
    let C : Set (MixedProfile fun _ : Fin 2 => Fin 2) :=
      {α | 3 / 5 ≤ (α 1).1 0 ∧ 1 / 5 ≤ (α 0).1 1}
    have hC : IsClosed C :=
      IsClosed.inter (isClosed_le (f := fun _ => (3 / 5 : ℝ))
          (g := fun α : MixedProfile (fun _ : Fin 2 => Fin 2) => (α 1).1 0) continuous_const
          ((continuous_apply (0 : Fin 2)).comp
            (continuous_subtype_val.comp (continuous_apply (1 : Fin 2)))))
        (isClosed_le (f := fun _ => (1 / 5 : ℝ))
          (g := fun α : MixedProfile (fun _ : Fin 2 => Fin 2) => (α 0).1 1) continuous_const
          ((continuous_apply (1 : Fin 2)).comp
            (continuous_subtype_val.comp (continuous_apply (0 : Fin 2)))))
    have hfreq : ∃ᶠ n in atTop, empiricalProfile fpPlay n ∈ C := by
      rw [frequently_atTop]
      intro N
      refine ⟨30 * 10 ^ (2 * N + 1), ?_, fp_mem N⟩
      have h := Nat.lt_pow_self (by norm_num : 1 < 10) (n := 2 * N + 1)
      omega
    obtain ⟨β, hβC, hβ⟩ := hC.isCompact.exists_mapClusterPt_of_frequently hfreq
    refine ⟨β, hβ, fun hNE => ?_⟩
    have h := (isMixedNE_iff_degenerate_deviations fpGame β).mp hNE 0 0
    simp only [fpGame] at h
    rw [expectedPayoff_payoffTable_dev_zero, (expectedPayoff_payoffTable _ _ β).1] at h
    simp only [Fin.sum_univ_two, Fin.isValue] at h
    norm_num at h
    have hs0 := (β 0).2.2
    have hs1 := (β 1).2.2
    rw [Fin.sum_univ_two] at hs0 hs1
    have := (β 0).2.1 0
    have := (β 1).2.1 1
    nlinarith [hβC.1, hβC.2]

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Robinson's theorem on fictitious play

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, Notes (p. 52): in a finite
two-player zero-sum game every cluster point of the empirical frequencies of a fictitious play is
a mixed strategy Nash equilibrium (Robinson 1951). This proves the statement `RobinsonTheorem`
of `Purification.lean` (`robinson_theorem`, `claim_3_notes_c`).

* **Vector systems** (Robinson 1951). `FpSys M S T L U V i j`: up to the horizon `L`, the row
  `i k ∈ S` maximises `U k` over `S`, the column `j k ∈ T` minimises `V k` over `T`,
  `U (k + 1) = U k + M (·, j k)`, `V (k + 1) = V k + M (i k, ·)`, and `U 0 ≤ V 0` on `S × T`.
* **Robinson's main lemma** (`fp_main`): for every `ε > 0` there is `C` with
  `max U L - min V L ≤ C + ε L` for every vector system, by induction on `|S| + |T|`. In a block
  of periods in which every row and column is somewhere maximal (minimal) the gap is at most
  `4ct` (`FpSys.exists_le`, `FpSys.row_elig`, `FpSys.col_elig`); otherwise the system
  restricted to the other rows (columns) is a smaller vector system (`FpSys.restrict`).
* **Fictitious play** is a vector system with `U k x = Σ_{s<k} u₁(x, b_s)` and
  `V k y = Σ_{s<k} u₁(a_s, y)` (`fp_isFpSys`), so `max_x U k x / k - min_y V k y / k` has
  `limsup ≤ 0`; at a cluster point `β` of the empirical frequencies
  `max_x U₁(x, β₂) ≤ min_y U₁(β₁, y)` (`fp_clusterPt_le`), hence `β` is an equilibrium.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function
open Filter Topology

/-! ### Vector systems (Robinson 1951) -/

variable {X Y : Type*}

variable (M : X → Y → ℝ) (S : Finset X) (T : Finset Y) (L : ℕ) (U : ℕ → X → ℝ)
  (V : ℕ → Y → ℝ) (i : ℕ → X) (j : ℕ → Y) in
/-- A *vector system* of horizon `L` (Robinson 1951) for the matrix `M` on the rows `S` and the
columns `T`: in each period `k ≤ L` the row `i k ∈ S` maximises `U k` over `S` and the column
`j k ∈ T` minimises `V k` over `T`; the vectors are updated by `U (k + 1) = U k + M (·, j k)`
and `V (k + 1) = V k + M (i k, ·)`; and initially `U 0 x ≤ V 0 y` on `S × T`. -/
structure FpSys : Prop where
  /-- The chosen rows lie in `S`. -/
  mem_rows : ∀ k ≤ L, i k ∈ S
  /-- The chosen columns lie in `T`. -/
  mem_cols : ∀ k ≤ L, j k ∈ T
  /-- The row `i k` maximises `U k` over `S`. -/
  max_rows : ∀ k ≤ L, ∀ x ∈ S, U k x ≤ U k (i k)
  /-- The column `j k` minimises `V k` over `T`. -/
  min_cols : ∀ k ≤ L, ∀ y ∈ T, V k (j k) ≤ V k y
  /-- The row update `U (k + 1) = U k + M (·, j k)`. -/
  step_rows : ∀ k < L, ∀ x, U (k + 1) x = U k x + M x (j k)
  /-- The column update `V (k + 1) = V k + M (i k, ·)`. -/
  step_cols : ∀ k < L, ∀ y, V (k + 1) y = V k y + M (i k) y
  /-- The initial condition `U 0 ≤ V 0` on `S × T`. -/
  init : ∀ x ∈ S, ∀ y ∈ T, U 0 x ≤ V 0 y

variable {M : X → Y → ℝ} {S : Finset X} {T : Finset Y} {L : ℕ} {U : ℕ → X → ℝ}
  {V : ℕ → Y → ℝ} {i : ℕ → X} {j : ℕ → Y}

/-- A vector system of horizon `L` is one of every shorter horizon. -/
theorem FpSys.mono (h : FpSys M S T L U V i j) {K : ℕ} (hK : K ≤ L) : FpSys M S T K U V i j where
  mem_rows k hk := h.mem_rows k (hk.trans hK)
  mem_cols k hk := h.mem_cols k (hk.trans hK)
  max_rows k hk := h.max_rows k (hk.trans hK)
  min_cols k hk := h.min_cols k (hk.trans hK)
  step_rows k hk := h.step_rows k (lt_of_lt_of_le hk hK)
  step_cols k hk := h.step_cols k (lt_of_lt_of_le hk hK)
  init := h.init

/-- The transposed system: rows and columns exchange roles, with the matrix `-Mᵀ` and the
vectors `-V`, `-U`. -/
theorem FpSys.transpose (h : FpSys M S T L U V i j) :
    FpSys (fun y x => -M x y) T S L (fun k y => -V k y) (fun k x => -U k x) j i where
  mem_rows := h.mem_cols
  mem_cols := h.mem_rows
  max_rows k hk y hy := neg_le_neg (h.min_cols k hk y hy)
  min_cols k hk x hx := neg_le_neg (h.max_rows k hk x hx)
  step_rows k hk y := by rw [h.step_cols k hk y]; ring
  step_cols k hk x := by rw [h.step_rows k hk x]; ring
  init y hy x hx := neg_le_neg (h.init x hx y hy)

/-- The rows after `m` more periods: `U (k + m) x = U k x + Σ_{t<m} M x (j (k + t))`. -/
theorem FpSys.formula (h : FpSys M S T L U V i j) {k m : ℕ} (hkm : k + m ≤ L) (x : X) :
    U (k + m) x = U k x + ∑ t ∈ Finset.range m, M x (j (k + t)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, h.step_rows (k + m) (by omega) x, ih (by omega), Finset.sum_range_succ,
      add_assoc]

/-- Each row value moves by at most `c` per period: `|U (k + m) x - U k x| ≤ c m`. -/
theorem FpSys.abs_sub_le (h : FpSys M S T L U V i j) {c : ℝ} (hc : ∀ x y, |M x y| ≤ c)
    {k m : ℕ} (hkm : k + m ≤ L) (x : X) : |U (k + m) x - U k x| ≤ c * m := by
  rw [h.formula hkm x, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun t _ => hc x (j (k + t))).trans ?_
  simp [mul_comm]

/-- The maximum `U k (i k)` moves by at most `c` per period. -/
theorem FpSys.max_sub_le (h : FpSys M S T L U V i j) {c : ℝ} (hc : ∀ x y, |M x y| ≤ c)
    {k m : ℕ} (hkm : k + m ≤ L) :
    U k (i k) - c * m ≤ U (k + m) (i (k + m)) ∧ U (k + m) (i (k + m)) ≤ U k (i k) + c * m := by
  have h1 := abs_le.mp (h.abs_sub_le hc hkm (i k))
  have h2 := abs_le.mp (h.abs_sub_le hc hkm (i (k + m)))
  have h3 := h.max_rows (k + m) hkm (i k) (h.mem_rows k (by omega))
  have h4 := h.max_rows k (by omega) (i (k + m)) (h.mem_rows (k + m) hkm)
  constructor <;> linarith [h1.1, h2.2]

/-- **Robinson's Lemma 1** (analogue): in every period some value `U L x` (`x ∈ S`) is at most
some value `V L y` (`y ∈ T`): `min_S U L ≤ max_T V L`. Both `Σ_{s<L} (U L (i s) - U 0 (i s))`
and `Σ_{s<L} (V L (j s) - V 0 (j s))` equal `Σ_{s,t<L} M (i s) (j t)`. -/
theorem FpSys.exists_le (h : FpSys M S T L U V i j) : ∃ x ∈ S, ∃ y ∈ T, U L x ≤ V L y := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    exact ⟨i 0, h.mem_rows 0 le_rfl, j 0, h.mem_cols 0 le_rfl,
      h.init _ (h.mem_rows 0 le_rfl) _ (h.mem_cols 0 le_rfl)⟩
  have hU : ∀ x, U L x = U 0 x + ∑ t ∈ Finset.range L, M x (j t) := by
    intro x
    simpa using h.formula (k := 0) (m := L) (by omega) x
  have hV : ∀ y, V L y = V 0 y + ∑ t ∈ Finset.range L, M (i t) y := by
    intro y
    have := h.transpose.formula (k := 0) (m := L) (by omega) y
    simp only [zero_add, Finset.sum_neg_distrib] at this
    linarith
  have hsum : ∑ s ∈ Finset.range L, U L (i s) ≤ ∑ s ∈ Finset.range L, V L (j s) := by
    simp only [hU, hV, Finset.sum_add_distrib]
    refine add_le_add (Finset.sum_le_sum fun s hs => ?_) (le_of_eq (Finset.sum_comm))
    have hs' : s ≤ L := (Finset.mem_range.mp hs).le
    exact h.init _ (h.mem_rows s hs') _ (h.mem_cols s hs')
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hL.ne') hsum
  have hs' : s ≤ L := (Finset.mem_range.mp hs).le
  exact ⟨i s, h.mem_rows s hs', j s, h.mem_cols s hs', hle⟩

/-- A row that is maximal somewhere in the block `[s, s + t]` is within `2ct` of the maximum at
its end. -/
theorem FpSys.row_elig (h : FpSys M S T L U V i j) {c : ℝ} (hc : ∀ x y, |M x y| ≤ c)
    {s t : ℕ} (hst : s + t ≤ L) (x : X)
    (hx : ∃ k, s ≤ k ∧ k ≤ s + t ∧ U k (i k) ≤ U k x) :
    U (s + t) (i (s + t)) - 2 * c * t ≤ U (s + t) x := by
  obtain ⟨k, hk1, hk2, hk⟩ := hx
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc x (j 0))
  have hkm : k + (s + t - k) = s + t := by omega
  have h1 := abs_le.mp (h.abs_sub_le hc (k := k) (m := s + t - k) (by omega) x)
  have h2 := (h.max_sub_le hc (k := k) (m := s + t - k) (by omega)).2
  rw [hkm] at h1 h2
  have hm : ((s + t - k : ℕ) : ℝ) ≤ t := by exact_mod_cast (by omega : s + t - k ≤ t)
  nlinarith [mul_le_mul_of_nonneg_left hm hc0]

/-- A column that is minimal somewhere in the block `[s, s + t]` is within `2ct` of the
minimum at its end. -/
theorem FpSys.col_elig (h : FpSys M S T L U V i j) {c : ℝ} (hc : ∀ x y, |M x y| ≤ c)
    {s t : ℕ} (hst : s + t ≤ L) (y : Y)
    (hy : ∃ k, s ≤ k ∧ k ≤ s + t ∧ V k y ≤ V k (j k)) :
    V (s + t) y ≤ V (s + t) (j (s + t)) + 2 * c * t := by
  have hc' : ∀ y x, |(fun y x => -M x y) y x| ≤ c := fun y x => by
    simpa only [abs_neg] using hc x y
  obtain ⟨k, hk1, hk2, hk⟩ := hy
  have := h.transpose.row_elig hc' hst y ⟨k, hk1, hk2, neg_le_neg hk⟩
  linarith

/-- **Restriction**: the system shifted to start at period `s`, with `V` raised by the gap
`U s (i s) - V s (j s)`, is a vector system of horizon `t` on any rows `S' ⊆ S` and columns
`T' ⊆ T` that contain the choices of the periods `[s, s + t]`. -/
theorem FpSys.restrict (h : FpSys M S T L U V i j) {s t : ℕ} (hst : s + t ≤ L)
    {S' : Finset X} {T' : Finset Y} (hS : S' ⊆ S) (hT : T' ⊆ T)
    (hi : ∀ k ≤ t, i (s + k) ∈ S') (hj : ∀ k ≤ t, j (s + k) ∈ T') :
    FpSys M S' T' t (fun k => U (s + k)) (fun k y => V (s + k) y + (U s (i s) - V s (j s)))
      (fun k => i (s + k)) (fun k => j (s + k)) where
  mem_rows := hi
  mem_cols := hj
  max_rows k hk x hx := h.max_rows (s + k) (by omega) x (hS hx)
  min_cols k hk y hy := by
    have := h.min_cols (s + k) (by omega) y (hT hy)
    linarith
  step_rows k hk x := by
    rw [← add_assoc, h.step_rows (s + k) (by omega) x]
  step_cols k hk y := by
    rw [← add_assoc, h.step_cols (s + k) (by omega) y]
    ring
  init x hx y hy := by
    have h1 := h.max_rows s (by omega) x (hS hx)
    have h2 := h.min_cols s (by omega) y (hT hy)
    simp only [add_zero]
    linarith

/-- **Robinson's main lemma** (Robinson 1951): for every `ε > 0` there is a constant `C` such
that every vector system on at most `n` rows and columns (in total) satisfies
`max U L - min V L ≤ C + ε L`. By induction on `n`: with blocks of length `t`, if every row and
column is maximal (minimal) somewhere in the last block the gap is at most `4ct`; otherwise the
system restricted to the remaining rows (columns) is smaller and the block adds at most
`C₁ + (ε / 2) t ≤ ε t` to the gap. -/
theorem fp_main (M : X → Y → ℝ) {c : ℝ}
    (hc : ∀ x y, |M x y| ≤ c) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (S : Finset X) (T : Finset Y) (L : ℕ) (U : ℕ → X → ℝ) (V : ℕ → Y → ℝ)
      (i : ℕ → X) (j : ℕ → Y), S.card + T.card ≤ n → FpSys M S T L U V i j →
        U L (i L) - V L (j L) ≤ C + ε * L := by
  classical
  induction n generalizing ε with
  | zero =>
    refine ⟨0, fun S T L U V i j hcard h => ?_⟩
    have := Finset.card_pos.mpr ⟨_, h.mem_rows 0 (Nat.zero_le _)⟩
    omega
  | succ n ih =>
    obtain ⟨C₁, hC₁⟩ := ih (ε := ε / 2) (by positivity)
    set t : ℕ := ⌈2 * |C₁| / ε⌉₊ + 1 with ht_def
    have ht : C₁ ≤ ε / 2 * t := by
      have h1 := Nat.le_ceil (2 * |C₁| / ε)
      have h2 : (⌈2 * |C₁| / ε⌉₊ : ℝ) ≤ t := by rw [ht_def]; push_cast; linarith
      have h3 : ε / 2 * (2 * |C₁| / ε) = |C₁| := by field_simp
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0 : ℝ) ≤ ε / 2)
      linarith [le_abs_self C₁]
    refine ⟨4 * c * t, fun S T L U V i j hcard h => ?_⟩
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (i 0) (j 0))
    suffices key : ∀ m ≤ L, U m (i m) - V m (j m) ≤ 4 * c * t + ε * m from key L le_rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro hm
    by_cases hmt : m ≤ t
    · have h1 := (h.max_sub_le hc (k := 0) (m := m) (by omega)).2
      have hc' : ∀ y x, |(fun y x => -M x y) y x| ≤ c := fun y x => by
        simpa only [abs_neg] using hc x y
      have h2 := (h.transpose.max_sub_le hc' (k := 0) (m := m) (by omega)).2
      have h3 := h.init _ (h.mem_rows 0 (Nat.zero_le _)) _ (h.mem_cols 0 (Nat.zero_le _))
      simp only [zero_add] at h1 h2
      have hmt' : (m : ℝ) ≤ t := by exact_mod_cast hmt
      nlinarith [mul_le_mul_of_nonneg_left hmt' hc0, mul_nonneg hε.le (Nat.cast_nonneg m),
        mul_nonneg hc0 (Nat.cast_nonneg t)]
    obtain ⟨s, rfl⟩ : ∃ s, m = s + t := ⟨m - t, by omega⟩
    have ihs := ihm s (by omega) (by omega)
    push_cast
    by_cases hall : (∀ x ∈ S, ∃ k, s ≤ k ∧ k ≤ s + t ∧ U k (i k) ≤ U k x) ∧
        (∀ y ∈ T, ∃ k, s ≤ k ∧ k ≤ s + t ∧ V k y ≤ V k (j k))
    · obtain ⟨x, hx, y, hy, hxy⟩ := (h.mono hm).exists_le
      have h1 := h.row_elig hc hm x (hall.1 x hx)
      have h2 := h.col_elig hc hm y (hall.2 y hy)
      nlinarith [mul_nonneg hε.le (Nat.cast_nonneg s), mul_nonneg hε.le (Nat.cast_nonneg t)]
    rw [not_and_or] at hall
    rcases hall with hr | hcol
    · push Not at hr
      obtain ⟨x, hx, hxk⟩ := hr
      have hsys := h.restrict (s := s) (t := t) (S' := S.erase x) (T' := T) hm
        (Finset.erase_subset _ _) subset_rfl
        (fun k hk => Finset.mem_erase.mpr ⟨fun he => by
          have := hxk (s + k) (by omega) (by omega)
          rw [he] at this
          exact lt_irrefl _ this, h.mem_rows _ (by omega)⟩)
        (fun k hk => h.mem_cols _ (by omega))
      have hcard' : (S.erase x).card + T.card ≤ n := by
        rw [Finset.card_erase_of_mem hx]
        have := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have := hC₁ _ _ _ _ _ _ _ hcard' hsys
      linarith
    · push Not at hcol
      obtain ⟨y, hy, hyk⟩ := hcol
      have hsys := h.restrict (s := s) (t := t) (S' := S) (T' := T.erase y) hm
        subset_rfl (Finset.erase_subset _ _)
        (fun k hk => h.mem_rows _ (by omega))
        (fun k hk => Finset.mem_erase.mpr ⟨fun he => by
          have := hyk (s + k) (by omega) (by omega)
          rw [he] at this
          exact lt_irrefl _ this, h.mem_cols _ (by omega)⟩)
      have hcard' : S.card + (T.erase y).card ≤ n := by
        rw [Finset.card_erase_of_mem hy]
        have := Finset.card_pos.mpr ⟨y, hy⟩
        omega
      have := hC₁ _ _ _ _ _ _ _ hcard' hsys
      linarith

/-! ### Fictitious play in a two-player zero-sum game -/

/-- Mixing two payoff comparisons: if `R x ≤ K y` for all `x`, `y`, then the `p`-average of `R`
is at most the `q`-average of `K` for all probability vectors `p`, `q`. -/
theorem fp_weighted {P Q : Type*} [Fintype P] [Fintype Q] {p : P → ℝ} {q : Q → ℝ}
    (hp : IsMixedStrategy p) (hq : IsMixedStrategy q) {R : P → ℝ} {K : Q → ℝ}
    (h : ∀ x y, R x ≤ K y) : ∑ x, p x * R x ≤ ∑ y, q y * K y := by
  calc ∑ x, p x * R x = ∑ x, ∑ y, p x * q y * R x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hq.2, mul_one]
    _ ≤ ∑ x, ∑ y, p x * q y * K y := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (hp.1 x) (hq.1 y))
    _ = ∑ y, q y * K y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [show ∑ x, p x * q y * K y = (∑ x, p x) * (q y * K y) by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring, hp.2, one_mul]

variable {B : Fin 2 → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- Player 1's payoffs `u₁(x, y)` as a matrix (rows: player 1's actions, columns: player 2's). -/
def fpM (N : NormalForm (Fin 2) B) (x : B 0) (y : B 1) : ℝ :=
  N.payoff 0 (Fin.cons x (Fin.cons y finZeroElim))

omit [∀ i, DecidableEq (B i)] in
/-- Player 1's expected payoff `U₁(γ) = Σ_x Σ_y γ₁(x) γ₂(y) u₁(x, y)`. -/
theorem fp_expectedPayoff_zero (N : NormalForm (Fin 2) B) (γ : MixedProfile B) :
    expectedPayoff N γ 0 = ∑ x, ∑ y, (γ 0).1 x * (γ 1).1 y * fpM N x y := by
  rw [expectedPayoff, mixedPayoff_fin_two]
  rfl

omit [∀ i, DecidableEq (B i)] in
/-- Player 2's expected payoff in a zero-sum game: `U₂(γ) = -U₁(γ)`. -/
theorem fp_expectedPayoff_one (N : NormalForm (Fin 2) B)
    (hzs : ∀ b, N.payoff 1 b = -N.payoff 0 b) (γ : MixedProfile B) :
    expectedPayoff N γ 1 = -∑ x, ∑ y, (γ 0).1 x * (γ 1).1 y * fpM N x y := by
  rw [expectedPayoff, mixedPayoff_fin_two]
  simp only [hzs, fpM, mixedVals, mul_neg, Finset.sum_neg_distrib]

/-- Player 1's payoff from the pure deviation `x`: `Σ_y γ₂(y) u₁(x, y)`. -/
theorem fp_dev_zero (N : NormalForm (Fin 2) B) (γ : MixedProfile B) (x : B 0) :
    expectedPayoff N (update γ 0 (degenerate x)) 0 = ∑ y, (γ 1).1 y * fpM N x y := by
  rw [fp_expectedPayoff_zero, Finset.sum_comm]
  simp only [update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide), degenerate_val,
    pureMixed, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Player 2's payoff from the pure deviation `y` in a zero-sum game: `-Σ_x γ₁(x) u₁(x, y)`. -/
theorem fp_dev_one (N : NormalForm (Fin 2) B) (hzs : ∀ b, N.payoff 1 b = -N.payoff 0 b)
    (γ : MixedProfile B) (y : B 1) :
    expectedPayoff N (update γ 1 (degenerate y)) 1 = -∑ x, (γ 0).1 x * fpM N x y := by
  rw [fp_expectedPayoff_one N hzs]
  simp only [update_self, update_of_ne (show (0 : Fin 2) ≠ 1 by decide), degenerate_val,
    pureMixed, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Player 1's cumulative payoffs `U k x = Σ_{s<k} u₁(x, a^s_2)` against player 2's past play. -/
noncomputable def fpRow (N : NormalForm (Fin 2) B) (a : ℕ → Profile B) (k : ℕ) (x : B 0) : ℝ :=
  ∑ s ∈ Finset.range k, fpM N x (a s 1)

/-- Player 1's cumulative payoffs `V k y = Σ_{s<k} u₁(a^s_1, y)` when player 2 plays `y`
against player 1's past play. -/
noncomputable def fpCol (N : NormalForm (Fin 2) B) (a : ℕ → Profile B) (k : ℕ) (y : B 1) : ℝ :=
  ∑ s ∈ Finset.range k, fpM N (a s 0) y

/-- Against player 2's empirical frequencies, row `x` earns `U (n + 1) x / (n + 1)`. -/
theorem fp_emp_row (N : NormalForm (Fin 2) B) (a : ℕ → Profile B) (n : ℕ) (x : B 0) :
    ∑ y, (empiricalProfile a n 1).1 y * fpM N x y = fpRow N a (n + 1) x / ((n : ℝ) + 1) := by
  rw [fpRow, ← Finset.sum_fiberwise (Finset.range (n + 1)) (fun s => a s 1)
    (fun s => fpM N x (a s 1)), Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => fpM N x y)
    (fun s hs => by rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const, nsmul_eq_mul]
  exact div_mul_eq_mul_div _ _ _

/-- Against player 1's empirical frequencies, column `y` gives `V (n + 1) y / (n + 1)`. -/
theorem fp_emp_col (N : NormalForm (Fin 2) B) (a : ℕ → Profile B) (n : ℕ) (y : B 1) :
    ∑ x, (empiricalProfile a n 0).1 x * fpM N x y = fpCol N a (n + 1) y / ((n : ℝ) + 1) := by
  rw [fpCol, ← Finset.sum_fiberwise (Finset.range (n + 1)) (fun s => a s 0)
    (fun s => fpM N (a s 0) y), Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => fpM N x y)
    (fun s hs => by rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const, nsmul_eq_mul]
  exact div_mul_eq_mul_div _ _ _

/-- A fictitious play of a zero-sum game is a vector system (of every horizon) on all rows and
columns, with `U = fpRow` and `V = fpCol`. -/
theorem fp_isFpSys (N : NormalForm (Fin 2) B) (hzs : ∀ b, N.payoff 1 b = -N.payoff 0 b)
    (a : ℕ → Profile B) (hfp : IsFictitiousPlay N a) (L : ℕ) :
    FpSys (fpM N) Finset.univ Finset.univ L (fpRow N a) (fpCol N a) (fun k => a k 0)
      (fun k => a k 1) where
  mem_rows _ _ := Finset.mem_univ _
  mem_cols _ _ := Finset.mem_univ _
  max_rows k _ x _ := by
    cases k with
    | zero => simp [fpRow]
    | succ n =>
      have h := hfp n 0 x
      rw [fp_dev_zero, fp_dev_zero, fp_emp_row, fp_emp_row] at h
      exact (div_le_div_iff_of_pos_right (by positivity)).mp h
  min_cols k _ y _ := by
    cases k with
    | zero => simp [fpCol]
    | succ n =>
      have h := hfp n 1 y
      rw [fp_dev_one N hzs, fp_dev_one N hzs, fp_emp_col, fp_emp_col, neg_le_neg_iff] at h
      exact (div_le_div_iff_of_pos_right (by positivity)).mp h
  step_rows _ _ _ := Finset.sum_range_succ _ _
  step_cols _ _ _ := Finset.sum_range_succ _ _
  init _ _ _ _ := by simp [fpRow, fpCol]

/-- The gap of fictitious play: for every `ε > 0` there is `C` with
`max_x U L x - min_y V L y ≤ C + ε L` for all `L` (from Robinson's main lemma `fp_main`). -/
theorem fp_gap (N : NormalForm (Fin 2) B) (hzs : ∀ b, N.payoff 1 b = -N.payoff 0 b)
    (a : ℕ → Profile B) (hfp : IsFictitiousPlay N a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ L : ℕ, fpRow N a L (a L 0) - fpCol N a L (a L 1) ≤ C + ε * L := by
  have hc : ∀ x y, |fpM N x y| ≤ ∑ x', ∑ y', |fpM N x' y'| := fun x y =>
    (Finset.single_le_sum (f := fun y' => |fpM N x y'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ y)).trans
    (Finset.single_le_sum (f := fun x' => ∑ y', |fpM N x' y'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x))
  obtain ⟨C, hC⟩ := fp_main (fpM N) hc (Fintype.card (B 0) + Fintype.card (B 1)) hε
  exact ⟨C, fun L => hC _ _ L _ _ _ _ (by simp) (fp_isFpSys N hzs a hfp L)⟩

/-- At a cluster point `β` of the empirical frequencies of a fictitious play of a zero-sum game,
every pure action of player 1 earns at most what every pure action of player 2 concedes:
`U₁(x, β₂) ≤ U₁(β₁, y)`. -/
theorem fp_clusterPt_le (N : NormalForm (Fin 2) B) (hzs : ∀ b, N.payoff 1 b = -N.payoff 0 b)
    (a : ℕ → Profile B) (hfp : IsFictitiousPlay N a) (β : MixedProfile B)
    (hβ : MapClusterPt β atTop (empiricalProfile a)) (x : B 0) (y : B 1) :
    ∑ y', (β 1).1 y' * fpM N x y' ≤ ∑ x', (β 0).1 x' * fpM N x' y := by
  set f : MixedProfile B → ℝ :=
    fun γ => ∑ y', (γ 1).1 y' * fpM N x y' - ∑ x', (γ 0).1 x' * fpM N x' y with hf
  have hc1 : ∀ i (z : B i), Continuous fun γ : MixedProfile B => (γ i).1 z := fun i z =>
    (continuous_apply z).comp (continuous_subtype_val.comp (continuous_apply i))
  have hcont : Continuous f :=
    (continuous_finsetSum _ fun y' _ => (hc1 1 y').mul continuous_const).sub
      (continuous_finsetSum _ fun x' _ => (hc1 0 x').mul continuous_const)
  suffices hβ0 : f β ≤ 0 by
    simp only [hf] at hβ0
    linarith
  by_contra hpos
  push Not at hpos
  obtain ⟨C, hC⟩ := fp_gap N hzs a hfp (ε := f β / 4) (by positivity)
  have hev : ∀ᶠ n in atTop, f (empiricalProfile a n) ≤ f β / 2 := by
    filter_upwards [eventually_ge_atTop ⌈C / (f β / 4)⌉₊] with n hn
    have h1 := hC (n + 1)
    have hsys := fp_isFpSys N hzs a hfp (n + 1)
    have hrow := hsys.max_rows (n + 1) le_rfl x (Finset.mem_univ x)
    have hcol := hsys.min_cols (n + 1) le_rfl y (Finset.mem_univ y)
    have hfe : f (empiricalProfile a n) =
        (fpRow N a (n + 1) x - fpCol N a (n + 1) y) / ((n : ℝ) + 1) := by
      simp only [hf, fp_emp_row, fp_emp_col]
      ring
    have hn' : C / (f β / 4) ≤ (n : ℝ) + 1 := by
      have h2 := Nat.le_ceil (C / (f β / 4))
      have h3 : (⌈C / (f β / 4)⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [div_le_iff₀ (by positivity)] at hn'
    rw [hfe, div_le_iff₀ (by positivity)]
    push_cast at h1
    nlinarith
  have hfreq := hβ.frequently (hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos)))
  obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually hev).exists
  linarith

/-- **Robinson's theorem** (O&R, Notes, p. 52; Robinson 1951): in a finite two-player zero-sum
game every cluster point of the empirical frequencies of a fictitious play is a mixed strategy
Nash equilibrium. -/
theorem robinson_theorem {B : Fin 2 → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (N : NormalForm (Fin 2) B) : RobinsonTheorem N := by
  intro hzs a hfp β hβ
  have key := fp_clusterPt_le N hzs a hfp β hβ
  rw [isMixedNE_iff_update]
  intro i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> intro β'
  · rw [fp_expectedPayoff_zero, fp_expectedPayoff_zero]
    simp only [update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    have h := fp_weighted β'.2 (β 1).2 (R := fun x => ∑ y, (β 1).1 y * fpM N x y)
      (K := fun y => ∑ x, (β 0).1 x * fpM N x y) key
    convert h using 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  · rw [fp_expectedPayoff_one N hzs, fp_expectedPayoff_one N hzs, neg_le_neg_iff]
    simp only [update_self, update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    have h := fp_weighted (β 0).2 β'.2 (R := fun x => ∑ y, (β 1).1 y * fpM N x y)
      (K := fun y => ∑ x, (β 0).1 x * fpM N x y) key
    convert h using 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- **Claim** (O&R, Notes, p. 52; Robinson 1951). In a finite two-player zero-sum game every
cluster point of the empirical frequencies of a fictitious play is a mixed strategy Nash
equilibrium (`robinson_theorem`). -/
theorem claim_3_notes_c {B : Fin 2 → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (N : NormalForm (Fin 2) B) : RobinsonTheorem N :=
  robinson_theorem N

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Perturbed two-by-two games: Exercise 42.1

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.2.4 (pp. 42-43).

* **The perturbations of Exercise 42.1** (`IsDiffPerturbation E L`): `εᵢ(aᵢ, x) - εᵢ(bᵢ, x) = δⁱ`
  for both opponent actions `x`, `δⁱ` with law `Lᵢ` (uniform on `[-1, 1]`: `uniformPM`, with
  `Prob(δ ≥ τ) = tailProb τ`); an instance is `exr421Perturbation`.
* **Equilibria of `G(γε)` are cutoff equilibria.** In every equilibrium, type `δⁱ` of player `i`
  chooses `aᵢ` if `δⁱ > τᵢ = -gᵢ/γ` and `bᵢ` if `δⁱ < τᵢ` (`cutoff_of_isPerturbedEq`), so the
  probabilities of the first actions solve `wᵢ = Prob(δⁱ ≥ -gᵢ(w₋ᵢ)/γ)`
  (`isCutoffFixedPoint_of_isPerturbedEq`); conversely every solution is the profile of an
  equilibrium in which almost every type is strictly optimal (`exists_strictEq_of_cutoff`,
  `exists_strictEq_of_fixedPoint`).
* **Exercise 42.1 (c)** zero game: only `((1/2, 1/2), (1/2, 1/2))` is approachable
  (`exercise_42_1_c`). **(b)**: only `(a₁, a₂)` (`exercise_42_1_b`; for `γ < 1/2` the equilibrium
  of `G(γε)` is unique, `exercise_42_1_b_eq`). **(a)** BoS: all three equilibria are approachable
  (`exercise_42_1_a`; the interior cutoff equilibrium has probabilities of Bach
  `(γ + 2)/(2γ + 3)` and `(γ + 1)/(2γ + 3)`), and the approachable profiles are exactly the
  equilibria (`exercise_42_1_a_iff`).
* **Literal reading** of "each type strictly optimal" makes (a) fail for the mixed equilibrium
  (`exercise_42_1_a_every_type`).
* **Claim 3.2 (h)**: in the zero game every profile is approachable under some perturbation
  (`claim_3_2_h`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function MeasureTheory
open Filter Topology
open scoped ENNReal

/-! ### The uniform distribution on `[-1, 1]` -/

/-- The uniform distribution on `[-1, 1]` (density `1/2` on `[-1, 1]`). -/
noncomputable def uniformPM : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)

/-- `Prob(δ ≥ τ)` for `δ` uniform on `[-1, 1]`: `1` for `τ ≤ -1`, `(1 - τ)/2` on `[-1, 1]` and `0`
for `τ ≥ 1`. -/
noncomputable def tailProb (τ : ℝ) : ℝ := max 0 (1 - max τ (-1)) / 2

theorem tailProb_of_le {τ : ℝ} (h : τ ≤ -1) : tailProb τ = 1 := by
  rw [tailProb, max_eq_right h]
  norm_num

theorem tailProb_of_ge {τ : ℝ} (h : 1 ≤ τ) : tailProb τ = 0 := by
  rw [tailProb, max_eq_left (show (-1 : ℝ) ≤ τ by linarith),
    max_eq_left (show 1 - τ ≤ 0 by linarith)]
  norm_num

theorem tailProb_of_mem {τ : ℝ} (h1 : -1 ≤ τ) (h2 : τ ≤ 1) : tailProb τ = (1 - τ) / 2 := by
  rw [tailProb, max_eq_left h1, max_eq_right (by linarith)]

theorem tailProb_nonneg (τ : ℝ) : 0 ≤ tailProb τ :=
  div_nonneg (le_max_left _ _) (by norm_num)

theorem tailProb_le_one (τ : ℝ) : tailProb τ ≤ 1 := by
  rw [tailProb, div_le_one (by norm_num)]
  exact max_le (by norm_num) (by linarith [le_max_right τ (-1)])

/-- `Prob(δ ≥ τ) ≥ 1/2` for `τ ≤ 0`. -/
theorem half_le_tailProb {τ : ℝ} (h : τ ≤ 0) : 1 / 2 ≤ tailProb τ := by
  rw [tailProb, div_le_div_iff_of_pos_right (by norm_num)]
  exact le_max_of_le_right (by linarith [max_le h (by norm_num : (-1 : ℝ) ≤ 0)])

theorem uniformPM_apply {s : Set ℝ} (hs : MeasurableSet s) :
    uniformPM s = 2⁻¹ * volume (s ∩ Set.Icc (-1 : ℝ) 1) := by
  rw [uniformPM, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]

theorem isProbabilityMeasure_uniformPM : IsProbabilityMeasure uniformPM := by
  constructor
  rw [uniformPM_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem uniformPM_singleton (τ : ℝ) : uniformPM {τ} = 0 := by
  rw [uniformPM_apply (measurableSet_singleton τ)]
  exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)

theorem uniformPM_Ici (τ : ℝ) : uniformPM (Set.Ici τ) = ENNReal.ofReal (tailProb τ) := by
  rw [uniformPM_apply measurableSet_Ici]
  have hset : Set.Ici τ ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (max τ (-1)) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, max_le_iff]
    tauto
  rw [hset, Real.volume_Icc, tailProb, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
  congr 1
  by_cases h : 0 ≤ 1 - max τ (-1)
  · rw [max_eq_right h]
  · push Not at h
    rw [max_eq_left h.le, ENNReal.ofReal_of_nonpos h.le, ENNReal.ofReal_zero]

theorem uniformPM_Ioi (τ : ℝ) : uniformPM (Set.Ioi τ) = ENNReal.ofReal (tailProb τ) := by
  rw [← uniformPM_Ici]
  refine le_antisymm (measure_mono Set.Ioi_subset_Ici_self) ?_
  calc uniformPM (Set.Ici τ) = uniformPM ({τ} ∪ Set.Ioi τ) := by
        rw [← Set.insert_eq, Set.Ioi_insert]
    _ ≤ uniformPM {τ} + uniformPM (Set.Ioi τ) := measure_union_le _ _
    _ = uniformPM (Set.Ioi τ) := by rw [uniformPM_singleton, zero_add]

/-- The sandwich: if `S` contains the types with `d > τ` and only types with `d ≥ τ` (up to a
null set), its measure lies between `Prob(d > τ)` and `Prob(d ≥ τ)`. -/
theorem measure_sandwich_of_cutoff {T : Type*} [MeasurableSpace T] (ν : Measure T) {d : T → ℝ}
    (hd : Measurable d) {L : Measure ℝ} (hmap : ν.map d = L) {G : Set T} (hG : ∀ᵐ t ∂ν, t ∈ G)
    {S : Set T} {τ : ℝ} (h1 : ∀ t ∈ G, τ < d t → t ∈ S) (h2 : ∀ t ∈ G, t ∈ S → τ ≤ d t) :
    L (Set.Ioi τ) ≤ ν S ∧ ν S ≤ L (Set.Ici τ) := by
  have hGc : ν Gᶜ = 0 := ae_iff.mp hG
  refine ⟨?_, ?_⟩
  · rw [← hmap, Measure.map_apply hd measurableSet_Ioi, ← measure_inter_conull hGc]
    exact measure_mono fun t ht => h1 t ht.2 ht.1
  · rw [← hmap, Measure.map_apply hd measurableSet_Ici]
    calc ν S ≤ ν (d ⁻¹' Set.Ici τ ∪ Gᶜ) := measure_mono fun t ht => by
          by_cases hg : t ∈ G
          · exact Or.inl (h2 t hg ht)
          · exact Or.inr hg
      _ ≤ ν (d ⁻¹' Set.Ici τ) + ν Gᶜ := measure_union_le _ _
      _ = ν (d ⁻¹' Set.Ici τ) := by rw [hGc, add_zero]

/-! ### Two-by-two games with the perturbations of Exercise 42.1 -/

/-- `δⁱ` read off player `i`'s perturbation vector `t`: `εᵢ(aᵢ, a₋ᵢ) - εᵢ(bᵢ, a₋ᵢ)` (the
difference at the opponent's first action). Action `0` is `aᵢ`, action `1` is `bᵢ`. -/
def pertDelta : Fin 2 → (Profile (fun _ : Fin 2 => Fin 2) → ℝ) → ℝ :=
  ![fun t => t ![0, 0] - t ![1, 0], fun t => t ![0, 0] - t ![0, 1]]

/-- The same difference at the opponent's second action: `εᵢ(aᵢ, b₋ᵢ) - εᵢ(bᵢ, b₋ᵢ)`. -/
def pertDelta' : Fin 2 → (Profile (fun _ : Fin 2 => Fin 2) → ℝ) → ℝ :=
  ![fun t => t ![0, 1] - t ![1, 1], fun t => t ![1, 0] - t ![1, 1]]

theorem measurable_pertDelta (i : Fin 2) : Measurable (pertDelta i) := by
  fin_cases i <;> exact (measurable_pi_apply _).sub (measurable_pi_apply _)

theorem measurable_pertDelta' (i : Fin 2) : Measurable (pertDelta' i) := by
  fin_cases i <;> exact (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- **Exercise 42.1** (O&R, p. 42). The perturbations of Exercise 42.1 with laws `Lᵢ` of `δⁱ`:
almost surely `ε₁(a₁, x) - ε₁(b₁, x) = δ¹` and `ε₂(x, a₂) - ε₂(x, b₂) = δ²` for both actions `x`
of the opponent, where `δⁱ` has distribution `Lᵢ` (in the exercise, uniform on `[-1, 1]`:
`L = fun _ => uniformPM`). The levels of the `εᵢ(a)` are arbitrary. -/
def IsDiffPerturbation (E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2)
    (L : Fin 2 → Measure ℝ) : Prop :=
  ∀ i, (E.dist i).map (pertDelta i) = L i ∧ ∀ᵐ t ∂E.dist i, pertDelta' i t = pertDelta i t

/-- Player `i`'s gain in `G` from his first action over his second when the opponent plays her
first action with probability `r`: `r (u₁(a₁,a₂) - u₁(b₁,a₂)) + (1 - r) (u₁(a₁,b₂) - u₁(b₁,b₂))`
for player 1, and symmetrically for player 2. -/
def gainOf (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (i : Fin 2) (r : ℝ) : ℝ :=
  if i = 0 then r * (u₁ 0 0 - u₁ 1 0) + (1 - r) * (u₁ 0 1 - u₁ 1 1)
  else r * (u₂ 0 0 - u₂ 0 1) + (1 - r) * (u₂ 1 0 - u₂ 1 1)

/-- An element of `Fin 2` is `0` or `1`. -/
theorem fin_two_cases (y : Fin 2) : y = 0 ∨ y = 1 := by
  fin_cases y <;> simp

/-- In a two-player table the perturbed game is again a table. -/
theorem perturbedForm_payoffTable (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ)
    (t : Profile (fun _ : Fin 2 => Fin 2) → ℝ) :
    perturbedForm (payoffTable u₁ u₂) γ t =
      payoffTable (fun x y => u₁ x y + γ * t ![x, y]) (fun x y => u₂ x y + γ * t ![x, y]) := by
  simp only [perturbedForm, payoffTable]
  congr 1
  funext i a
  have ha : ![a 0, a 1] = a := by
    funext k
    fin_cases k <;> rfl
  rw [ha]
  split_ifs <;> rfl

/-- The payoff difference of a type: in `G(γε)` type `t` of player `i` gains
`gᵢ(r) + γ (r δ + (1 - r) δ')` from his first action over his second, where `r` is the
opponent's probability of her first action and `δ`, `δ'` are the differences of `t`. -/
theorem perturbedTypePayoff_sub (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ)
    (t : Profile (fun _ : Fin 2 => Fin 2) → ℝ) (α : MixedProfile fun _ : Fin 2 => Fin 2)
    (i : Fin 2) :
    perturbedTypePayoff (payoffTable u₁ u₂) γ t α i 0 -
        perturbedTypePayoff (payoffTable u₁ u₂) γ t α i 1 =
      gainOf u₁ u₂ i ((α (1 - i)).1 0) + γ * ((α (1 - i)).1 0 * pertDelta i t +
        (1 - (α (1 - i)).1 0) * pertDelta' i t) := by
  rcases fin_two_cases i with rfl | rfl
  · simp only [perturbedTypePayoff, perturbedForm_payoffTable,
      expectedPayoff_payoffTable_dev_zero, Fin.sum_univ_two, mixedStrategy_fin_two_one (α 1)]
    simp [gainOf, pertDelta, pertDelta']
    ring
  · simp only [perturbedTypePayoff, perturbedForm_payoffTable,
      expectedPayoff_payoffTable_dev_one, Fin.sum_univ_two, mixedStrategy_fin_two_one (α 0)]
    simp [gainOf, pertDelta, pertDelta']
    ring

/-- **Exercise 42.1** (O&R, pp. 42-43), equilibrium of `G(γε)`, cutoff form. In every pure
strategy equilibrium of `G(γε)` (`γ > 0`) almost every type of player `i` with
`δⁱ > τᵢ = -gᵢ(r)/γ` chooses `aᵢ` and almost every type with `δⁱ < τᵢ` chooses `bᵢ`; hence the
probability of `aᵢ` lies between `Prob(δⁱ > τᵢ)` and `Prob(δⁱ ≥ τᵢ)`. -/
theorem cutoff_of_isPerturbedEq {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2} {L : Fin 2 → Measure ℝ}
    (hE : IsDiffPerturbation E L) {γ : ℝ} (hγ : 0 < γ)
    {σ : PerturbedProfile (Fin 2) fun _ => Fin 2} (h : IsPerturbedEq (payoffTable u₁ u₂) E γ σ)
    (i : Fin 2) :
    L i (Set.Ioi (-gainOf u₁ u₂ i ((σ.induced E (1 - i)).1 0) / γ)) ≤
        E.dist i (σ.act i ⁻¹' {0}) ∧
      E.dist i (σ.act i ⁻¹' {0}) ≤
        L i (Set.Ici (-gainOf u₁ u₂ i ((σ.induced E (1 - i)).1 0) / γ)) := by
  refine measure_sandwich_of_cutoff (E.dist i) (measurable_pertDelta i) (hE i).1
    (G := {t | t ∈ perturbCube _ ∧ pertDelta' i t = pertDelta i t})
    ((E.ae_mem_cube i).and (hE i).2) ?_ ?_
  · rintro t ⟨htc, htd⟩ hlt
    rw [div_lt_iff₀ hγ] at hlt
    rcases fin_two_cases (σ.act i t) with h0 | h1
    · exact h0
    · exfalso
      have hle := h i t htc 0
      rw [h1] at hle
      have hd := perturbedTypePayoff_sub u₁ u₂ γ t (σ.induced E) i
      rw [htd] at hd
      have hring : ∀ r : ℝ, r * pertDelta i t + (1 - r) * pertDelta i t = pertDelta i t :=
        fun r => by ring
      rw [hring] at hd
      nlinarith
  · rintro t ⟨htc, htd⟩ hS
    have hS' : σ.act i t = 0 := hS
    rw [div_le_iff₀ hγ]
    have hle := h i t htc 1
    rw [hS'] at hle
    have hd := perturbedTypePayoff_sub u₁ u₂ γ t (σ.induced E) i
    rw [htd] at hd
    have hring : ∀ r : ℝ, r * pertDelta i t + (1 - r) * pertDelta i t = pertDelta i t :=
      fun r => by ring
    rw [hring] at hd
    nlinarith

/-- The fixed point condition of Exercise 42.1: with `δⁱ` uniform on `[-1, 1]`, the
probabilities `wᵢ` of the first actions satisfy `wᵢ = Prob(δⁱ ≥ -gᵢ(w₋ᵢ)/γ)`. -/
def IsCutoffFixedPoint (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ) (w : Fin 2 → ℝ) : Prop :=
  ∀ i, w i = tailProb (-gainOf u₁ u₂ i (w (1 - i)) / γ)

/-- **Exercise 42.1** (O&R, pp. 42-43). With `δⁱ` uniform on `[-1, 1]`, the profile associated
with any pure strategy equilibrium of `G(γε)` (`γ > 0`) is a solution of the cutoff fixed point
condition. -/
theorem isCutoffFixedPoint_of_isPerturbedEq {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {γ : ℝ} (hγ : 0 < γ)
    {σ : PerturbedProfile (Fin 2) fun _ => Fin 2} (h : IsPerturbedEq (payoffTable u₁ u₂) E γ σ) :
    IsCutoffFixedPoint u₁ u₂ γ fun i => (σ.induced E i).1 0 := by
  intro i
  obtain ⟨h1, h2⟩ := cutoff_of_isPerturbedEq hE hγ h i
  rw [uniformPM_Ioi] at h1
  rw [uniformPM_Ici] at h2
  change (σ.induced E i).1 0 = _
  rw [PerturbedProfile.induced_apply, le_antisymm h2 h1,
    ENNReal.toReal_ofReal (tailProb_nonneg _)]

/-- The payoff gain from the first action of type `t` of player `i` in `G(γε)` when the
opponent's first action has probability `w (1 - i)`. -/
noncomputable def cutoffGap (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ) (w : Fin 2 → ℝ) (i : Fin 2)
    (t : Profile (fun _ : Fin 2 => Fin 2) → ℝ) : ℝ :=
  gainOf u₁ u₂ i (w (1 - i)) +
    γ * (w (1 - i) * pertDelta i t + (1 - w (1 - i)) * pertDelta' i t)

theorem measurable_cutoffGap (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ) (w : Fin 2 → ℝ) (i : Fin 2) :
    Measurable (cutoffGap u₁ u₂ γ w i) :=
  measurable_const.add (measurable_const.mul ((measurable_const.mul (measurable_pertDelta i)).add
    (measurable_const.mul (measurable_pertDelta' i))))

/-- The cutoff (best response) strategies against the target probabilities `w`: type `t` of
player `i` chooses `aᵢ` iff its gain from `aᵢ` is nonnegative. -/
noncomputable def cutoffProfile (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ) (w : Fin 2 → ℝ) :
    PerturbedProfile (Fin 2) fun _ => Fin 2 where
  act i t := if 0 ≤ cutoffGap u₁ u₂ γ w i t then 0 else 1
  measurableSet_act i x := by
    have hm : Measurable fun t => if 0 ≤ cutoffGap u₁ u₂ γ w i t then (0 : Fin 2) else 1 :=
      Measurable.ite (measurableSet_le measurable_const (measurable_cutoffGap u₁ u₂ γ w i))
        measurable_const measurable_const
    exact hm (measurableSet_singleton x)

/-- **Exercise 42.1** (O&R, pp. 42-43), equilibrium of `G(γε)`, converse. If the target
probabilities `wᵢ` satisfy `wᵢ = Prob(δⁱ ≥ τᵢ)` with `τᵢ = -gᵢ(w₋ᵢ)/γ` and `δⁱ` has no atom at
`τᵢ`, the cutoff strategies form a pure strategy equilibrium of `G(γε)` in which almost every
type's action is strictly optimal, and its associated profile is `w`. -/
theorem exists_strictEq_of_cutoff {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2} {L : Fin 2 → Measure ℝ}
    (hE : IsDiffPerturbation E L) {γ : ℝ} (hγ : 0 < γ) (w : Fin 2 → ℝ)
    (hw : ∀ i, w i = (L i (Set.Ici (-gainOf u₁ u₂ i (w (1 - i)) / γ))).toReal)
    (hat : ∀ i, L i {-gainOf u₁ u₂ i (w (1 - i)) / γ} = 0) :
    IsStrictPerturbedEq (payoffTable u₁ u₂) E γ (cutoffProfile u₁ u₂ γ w) ∧
      ∀ i, ((cutoffProfile u₁ u₂ γ w).induced E i).1 0 = w i := by
  set σ := cutoffProfile u₁ u₂ γ w with hσ
  have hgood : ∀ i t, pertDelta' i t = pertDelta i t →
      cutoffGap u₁ u₂ γ w i t = gainOf u₁ u₂ i (w (1 - i)) + γ * pertDelta i t := by
    intro i t h
    simp only [cutoffGap, h]
    ring
  have hact0 : ∀ i t, 0 ≤ cutoffGap u₁ u₂ γ w i t → σ.act i t = 0 := by
    intro i t h
    simp only [hσ, cutoffProfile, h, ↓reduceIte]
  have hact1 : ∀ i t, ¬0 ≤ cutoffGap u₁ u₂ γ w i t → σ.act i t = 1 := by
    intro i t h
    simp only [hσ, cutoffProfile, h, ↓reduceIte]
  have hind : ∀ i, (σ.induced E i).1 0 = w i := by
    intro i
    obtain ⟨h1, h2⟩ := measure_sandwich_of_cutoff (E.dist i) (measurable_pertDelta i) (hE i).1
      (G := {t | pertDelta' i t = pertDelta i t}) (hE i).2 (S := σ.act i ⁻¹' {0})
      (τ := -gainOf u₁ u₂ i (w (1 - i)) / γ) (fun t ht hlt => by
        rw [div_lt_iff₀ hγ] at hlt
        refine hact0 i t ?_
        rw [hgood i t ht]
        nlinarith) (fun t ht hS => by
        rw [div_le_iff₀ hγ]
        have h0 : 0 ≤ cutoffGap u₁ u₂ γ w i t := by
          by_contra hneg
          have hS' : σ.act i t = 0 := hS
          rw [hact1 i t hneg] at hS'
          exact absurd hS' (by decide)
        rw [hgood i t ht] at h0
        nlinarith)
    have heq : L i (Set.Ici (-gainOf u₁ u₂ i (w (1 - i)) / γ)) ≤
        L i (Set.Ioi (-gainOf u₁ u₂ i (w (1 - i)) / γ)) := by
      calc L i (Set.Ici (-gainOf u₁ u₂ i (w (1 - i)) / γ)) =
            L i ({-gainOf u₁ u₂ i (w (1 - i)) / γ} ∪
              Set.Ioi (-gainOf u₁ u₂ i (w (1 - i)) / γ)) := by
            rw [← Set.insert_eq, Set.Ioi_insert]
        _ ≤ _ := measure_union_le _ _
        _ = _ := by rw [hat i, zero_add]
    rw [PerturbedProfile.induced_apply, le_antisymm h2 (heq.trans h1), hw i]
  have hdiff : ∀ i t, perturbedTypePayoff (payoffTable u₁ u₂) γ t (σ.induced E) i 0 -
      perturbedTypePayoff (payoffTable u₁ u₂) γ t (σ.induced E) i 1 =
        cutoffGap u₁ u₂ γ w i t := by
    intro i t
    rw [perturbedTypePayoff_sub, hind (1 - i)]
    rfl
  refine ⟨⟨fun i t _ x => ?_, fun i => ?_⟩, hind⟩
  · have hd := hdiff i t
    by_cases hg : 0 ≤ cutoffGap u₁ u₂ γ w i t
    · rw [hact0 i t hg]
      rcases fin_two_cases x with rfl | rfl
      · exact le_rfl
      · linarith
    · rw [hact1 i t hg]
      rcases fin_two_cases x with rfl | rfl
      · linarith
      · exact le_rfl
  · have hnull : ∀ᵐ t ∂E.dist i, pertDelta i t ≠ -gainOf u₁ u₂ i (w (1 - i)) / γ := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      have hm := Measure.map_apply (μ := E.dist i) (measurable_pertDelta i)
        (measurableSet_singleton (-gainOf u₁ u₂ i (w (1 - i)) / γ))
      rw [(hE i).1, hat i] at hm
      exact hm.symm
    filter_upwards [(hE i).2, hnull] with t ht hne x hx
    have hd := hdiff i t
    have hg := hgood i t ht
    have hne' : cutoffGap u₁ u₂ γ w i t ≠ 0 := by
      rw [hg]
      intro h0
      apply hne
      rw [eq_div_iff hγ.ne']
      linarith
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have ha := hact1 i t (not_le.mpr hlt)
      rw [ha] at hx ⊢
      rcases fin_two_cases x with rfl | rfl
      · linarith
      · exact absurd rfl hx
    · have ha := hact0 i t hgt.le
      rw [ha] at hx ⊢
      rcases fin_two_cases x with rfl | rfl
      · exact absurd rfl hx
      · linarith

/-- **Exercise 42.1** (O&R, pp. 42-43). With `δⁱ` uniform on `[-1, 1]`, every solution `w` of
the cutoff fixed point condition is the profile associated with a pure strategy equilibrium of
`G(γε)` in which almost every type's action is strictly optimal (the cutoff strategies). -/
theorem exists_strictEq_of_fixedPoint {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {γ : ℝ} (hγ : 0 < γ) {w : Fin 2 → ℝ}
    (hw : IsCutoffFixedPoint u₁ u₂ γ w) :
    IsStrictPerturbedEq (payoffTable u₁ u₂) E γ (cutoffProfile u₁ u₂ γ w) ∧
      ∀ i, ((cutoffProfile u₁ u₂ γ w).induced E i).1 0 = w i :=
  exists_strictEq_of_cutoff hE hγ w
    (fun i => by
      simp only [uniformPM_Ici, ENNReal.toReal_ofReal (tailProb_nonneg _)]
      exact hw i)
    fun i => uniformPM_singleton _

/-- The sizes `γₖ = 1/(k+1)` of the perturbations. -/
noncomputable def gammaSeq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem gammaSeq_pos (k : ℕ) : 0 < gammaSeq k := by
  unfold gammaSeq
  positivity

theorem gammaSeq_le_one (k : ℕ) : gammaSeq k ≤ 1 := by
  unfold gammaSeq
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem tendsto_gammaSeq : Tendsto gammaSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Approachability from fixed points: if `wₖ` solve the cutoff fixed point conditions for
`γₖ > 0`, `γₖ → 0`, and `wₖ` converges to the probabilities of the first actions in `α`, then
`α` is approachable under `ε`. -/
theorem isApproachable_of_fixedPoints {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) (γ : ℕ → ℝ) (hγ0 : ∀ k, 0 < γ k)
    (hγ : Tendsto γ atTop (𝓝 0)) (w : ℕ → Fin 2 → ℝ)
    (hw : ∀ k, IsCutoffFixedPoint u₁ u₂ (γ k) (w k)) (α : MixedProfile fun _ : Fin 2 => Fin 2)
    (hα : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 ((α i).1 0))) :
    IsApproachable (payoffTable u₁ u₂) E α := by
  refine ⟨γ, fun k => cutoffProfile u₁ u₂ (γ k) (w k), hγ0, hγ,
    fun k => (exists_strictEq_of_fixedPoint hE (hγ0 k) (hw k)).1, fun i x => ?_⟩
  have hk : ∀ k, ((cutoffProfile u₁ u₂ (γ k) (w k)).induced E i).1 0 = w k i :=
    fun k => (exists_strictEq_of_fixedPoint hE (hγ0 k) (hw k)).2 i
  rcases fin_two_cases x with rfl | rfl
  · simpa only [hk] using hα i
  · simp only [mixedStrategy_fin_two_one, hk]
    exact (hα i).const_sub 1

/-- Fixed points from approachability: an approachable `α` is the limit of solutions of the
cutoff fixed point conditions for some `γₖ > 0`, `γₖ → 0`. -/
theorem fixedPoints_of_isApproachable {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {α : MixedProfile fun _ : Fin 2 => Fin 2}
    (h : IsApproachable (payoffTable u₁ u₂) E α) :
    ∃ γ : ℕ → ℝ, (∀ k, 0 < γ k) ∧ Tendsto γ atTop (𝓝 0) ∧ ∃ w : ℕ → Fin 2 → ℝ,
      (∀ k, IsCutoffFixedPoint u₁ u₂ (γ k) (w k)) ∧
        ∀ i, Tendsto (fun k => w k i) atTop (𝓝 ((α i).1 0)) := by
  obtain ⟨γ, σ, hγ0, hγ, heq, hconv⟩ := h
  exact ⟨γ, hγ0, hγ, fun k i => ((σ k).induced E i).1 0,
    fun k => isCutoffFixedPoint_of_isPerturbedEq hE (hγ0 k) (heq k).1, fun i => hconv i 0⟩

/-! ### The perturbation of Exercise 42.1 exists -/

/-- The perturbation vector with `εᵢ(aᵢ, x) = δ` and `εᵢ(bᵢ, x) = 0`. -/
noncomputable def pertEmbed (i : Fin 2) (δ : ℝ) : Profile (fun _ : Fin 2 => Fin 2) → ℝ :=
  fun a => if a i = 0 then δ else 0

theorem measurable_pertEmbed (i : Fin 2) : Measurable (pertEmbed i) := by
  refine measurable_pi_iff.mpr fun a => ?_
  by_cases h : a i = 0
  · simp only [pertEmbed, h, ↓reduceIte]
    exact measurable_id
  · simp only [pertEmbed, h, ↓reduceIte]
    exact measurable_const

theorem pertDelta_pertEmbed (i : Fin 2) (δ : ℝ) :
    pertDelta i (pertEmbed i δ) = δ ∧ pertDelta' i (pertEmbed i δ) = δ := by
  rcases fin_two_cases i with rfl | rfl <;> simp [pertDelta, pertDelta', pertEmbed]

theorem pertEmbed_mem_perturbCube {i : Fin 2} {δ : ℝ} (h : δ ∈ Set.Icc (-1 : ℝ) 1) :
    pertEmbed i δ ∈ perturbCube _ := by
  intro a
  unfold pertEmbed
  split_ifs
  · exact h
  · norm_num

theorem measurableSet_perturbCube : MeasurableSet (perturbCube fun _ : Fin 2 => Fin 2) := by
  have h : perturbCube (fun _ : Fin 2 => Fin 2) = Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1 := by
    exact Set.ext fun t => ⟨fun h a _ => h a, fun h a => h a (Set.mem_univ a)⟩
  rw [h]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- The perturbation in which `δⁱ` has law `Lᵢ` (concentrated on `[-1, 1]`), with
`εᵢ(aᵢ, x) = δⁱ` and `εᵢ(bᵢ, x) = 0`. -/
noncomputable def diffPerturbation (L : Fin 2 → Measure ℝ) (hL : ∀ i, IsProbabilityMeasure (L i))
    (hLc : ∀ i, ∀ᵐ x ∂L i, x ∈ Set.Icc (-1 : ℝ) 1) :
    HarsanyiPerturbation (Fin 2) fun _ => Fin 2 where
  dist i := (L i).map (pertEmbed i)
  isProbabilityMeasure_dist i :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pertEmbed i).aemeasurable).mpr (hL i)
  ae_mem_cube i := by
    rw [ae_map_iff (measurable_pertEmbed i).aemeasurable (p := fun t => t ∈ perturbCube _)
      measurableSet_perturbCube]
    filter_upwards [hLc i] with x hx
    exact pertEmbed_mem_perturbCube hx

theorem isDiffPerturbation_diffPerturbation (L : Fin 2 → Measure ℝ)
    (hL : ∀ i, IsProbabilityMeasure (L i)) (hLc : ∀ i, ∀ᵐ x ∂L i, x ∈ Set.Icc (-1 : ℝ) 1) :
    IsDiffPerturbation (diffPerturbation L hL hLc) L := by
  intro i
  refine ⟨?_, ?_⟩
  · change ((L i).map (pertEmbed i)).map (pertDelta i) = L i
    rw [Measure.map_map (measurable_pertDelta i) (measurable_pertEmbed i)]
    have h : pertDelta i ∘ pertEmbed i = id := funext fun δ => (pertDelta_pertEmbed i δ).1
    rw [h, Measure.map_id]
  · change ∀ᵐ t ∂(L i).map (pertEmbed i), pertDelta' i t = pertDelta i t
    rw [ae_map_iff (measurable_pertEmbed i).aemeasurable
      (measurableSet_eq_fun (measurable_pertDelta' i) (measurable_pertDelta i))]
    exact Filter.Eventually.of_forall fun δ => by
      rw [(pertDelta_pertEmbed i δ).1, (pertDelta_pertEmbed i δ).2]

/-- The uniform distribution is concentrated on `[-1, 1]`. -/
theorem ae_mem_Icc_uniformPM : ∀ᵐ x ∂uniformPM, x ∈ Set.Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- **Exercise 42.1** (O&R, p. 42). A perturbation as in Exercise 42.1: `δ¹`, `δ²` independent
and uniform on `[-1, 1]`, `εᵢ(aᵢ, x) = δⁱ` and `εᵢ(bᵢ, x) = 0`. -/
noncomputable def exr421Perturbation : HarsanyiPerturbation (Fin 2) fun _ => Fin 2 :=
  diffPerturbation (fun _ => uniformPM) (fun _ => isProbabilityMeasure_uniformPM)
    fun _ => ae_mem_Icc_uniformPM

/-- **Exercise 42.1** (O&R, p. 42). `exr421Perturbation` has the properties required in the
exercise (an instance of the hypothesis of `exercise_42_1_a`, `_b`, `_c`). -/
theorem isDiffPerturbation_exr421 :
    IsDiffPerturbation exr421Perturbation fun _ => uniformPM :=
  isDiffPerturbation_diffPerturbation _ _ _

/-! ### Exercise 42.1 (c): the zero game -/

/-- The mixed strategy profile `((1/2, 1/2), (1/2, 1/2))`. -/
noncomputable def halfProfile : MixedProfile fun _ : Fin 2 => Fin 2 :=
  fun _ => mix2 (1 / 2) (by norm_num) (by norm_num)

/-- In the zero game every mixed strategy profile is a mixed strategy Nash equilibrium. -/
theorem zeroTable_isMixedNE (α : MixedProfile fun _ : Fin 2 => Fin 2) : IsMixedNE zeroTable α := by
  rw [zeroTable, isMixedNE_payoffTable_iff]
  simp

/-- In the zero game the cutoff fixed point is `(1/2, 1/2)` for every `γ`. -/
theorem zero_fixedPoint {γ : ℝ} {w : Fin 2 → ℝ}
    (hw : IsCutoffFixedPoint (fun _ _ => 0) (fun _ _ => 0) γ w) (i : Fin 2) : w i = 1 / 2 := by
  rw [hw i]
  simp only [gainOf, sub_self, mul_zero, add_zero, ite_self, neg_zero, zero_div]
  rw [tailProb_of_mem (by norm_num) (by norm_num)]
  norm_num

/-- **Exercise 42.1 (c)** (O&R, p. 43), the perturbed games. In the zero game, for every `γ > 0`,
the profile associated with every pure strategy equilibrium of `G(γε)` is
`((1/2, 1/2), (1/2, 1/2))`: each type `δⁱ > 0` strictly prefers `aᵢ`, each type `δⁱ < 0`
strictly prefers `bᵢ`. -/
theorem exercise_42_1_c_eq {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {γ : ℝ} (hγ : 0 < γ)
    {σ : PerturbedProfile (Fin 2) fun _ => Fin 2} (h : IsPerturbedEq zeroTable E γ σ) :
    σ.induced E = halfProfile := by
  have hw := zero_fixedPoint (isCutoffFixedPoint_of_isPerturbedEq hE hγ h)
  rw [mixedProfile_fin_two_eq_iff]
  exact ⟨hw 0, hw 1⟩

/-- **Exercise 42.1 (c)** (O&R, p. 43). In the game in which every payoff is `0` (every mixed
strategy profile is a mixed strategy Nash equilibrium, `zeroTable_isMixedNE`), only the
equilibrium `α` with `αᵢ(aᵢ) = αᵢ(bᵢ) = 1/2` is approachable under `ε`. -/
theorem exercise_42_1_c {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsApproachable zeroTable E α ↔ α = halfProfile := by
  constructor
  · intro h
    obtain ⟨γ, -, -, w, hw, hα⟩ := fixedPoints_of_isApproachable hE h
    have hlim : ∀ i, (α i).1 0 = 1 / 2 := fun i =>
      tendsto_nhds_unique (hα i) (by simp only [fun k => zero_fixedPoint (hw k) i]; exact
        tendsto_const_nhds)
    rw [mixedProfile_fin_two_eq_iff]
    exact ⟨hlim 0, hlim 1⟩
  · rintro rfl
    refine isApproachable_of_fixedPoints hE gammaSeq gammaSeq_pos tendsto_gammaSeq
      (fun _ _ => 1 / 2) (fun k i => ?_) halfProfile fun i => tendsto_const_nhds
    simp only [gainOf, sub_self, mul_zero, add_zero, ite_self, neg_zero, zero_div]
    rw [tailProb_of_mem (by norm_num) (by norm_num)]
    norm_num

/-! ### Exercise 42.1 (b): a coordination game -/

/-- The payoffs of Exercise 42.1 (b): `uᵢ(a₁, a₂) = 1`, all other payoffs `0`. -/
def coordU (x y : Fin 2) : ℝ := if x = 0 ∧ y = 0 then 1 else 0

/-- The game of Exercise 42.1 (b). -/
def coordGame : NormalForm (Fin 2) fun _ => Fin 2 := payoffTable coordU coordU

theorem gainOf_coord (i : Fin 2) (r : ℝ) : gainOf coordU coordU i r = r := by
  rcases fin_two_cases i with rfl | rfl <;> simp [gainOf, coordU]

/-- The mixed strategy Nash equilibria of the game of Exercise 42.1 (b) are exactly `(a₁, a₂)`
and `(b₁, b₂)`. -/
theorem coordGame_isMixedNE_iff (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsMixedNE coordGame α ↔ ((α 0).1 0 = 1 ∧ (α 1).1 0 = 1) ∨ ((α 0).1 0 = 0 ∧ (α 1).1 0 = 0) := by
  have hx0 := (α 0).2.1 0
  have hx1 := (α 0).2.1 1
  have hy0 := (α 1).2.1 0
  have hy1 := (α 1).2.1 1
  rw [mixedStrategy_fin_two_one] at hx1 hy1
  rw [coordGame, isMixedNE_payoffTable_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, coordU]
  simp only [mixedStrategy_fin_two_one (α 0), mixedStrategy_fin_two_one (α 1)]
  norm_num
  generalize (α 0).1 0 = p at *
  generalize (α 1).1 0 = q at *
  constructor
  · rintro ⟨⟨h1, -⟩, h2, -⟩
    rcases hy0.eq_or_lt with hq | hq
    · subst hq
      right
      exact ⟨by nlinarith, rfl⟩
    · left
      have hp : p = 1 := by nlinarith
      subst hp
      exact ⟨rfl, by nlinarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- For `γ < 1/2` the cutoff fixed point of the game of Exercise 42.1 (b) is unique: both
players choose their first action with probability one. -/
theorem coord_fixedPoint_unique {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 1 / 2) {w : Fin 2 → ℝ}
    (hw : IsCutoffFixedPoint coordU coordU γ w) : ∀ i, w i = 1 := by
  have hhalf : ∀ i, 1 / 2 ≤ w i := by
    intro i
    rw [hw i, gainOf_coord]
    refine half_le_tailProb ?_
    rw [hw (1 - i), gainOf_coord]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (tailProb_nonneg _)) hγ.le
  intro i
  rw [hw i, gainOf_coord]
  refine tailProb_of_le ?_
  rw [div_le_iff₀ hγ]
  linarith [hhalf (1 - i)]

/-- **Exercise 42.1 (b)** (O&R, p. 43), the perturbed games: for `γ < 1/2` the unique
equilibrium of `G(γε)` has both players choosing `aᵢ` with probability one. -/
theorem exercise_42_1_b_eq {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 1 / 2)
    {σ : PerturbedProfile (Fin 2) fun _ => Fin 2} (h : IsPerturbedEq coordGame E γ σ) :
    σ.induced E = fun _ => degenerate 0 := by
  have hw := coord_fixedPoint_unique hγ hγ2 (isCutoffFixedPoint_of_isPerturbedEq hE hγ h)
  rw [mixedProfile_fin_two_eq_iff]
  exact ⟨(hw 0).trans (degenerate_apply_self 0).symm, (hw 1).trans (degenerate_apply_self 0).symm⟩

/-- **Exercise 42.1 (b)** (O&R, p. 43). In the game with `uᵢ(a₁, a₂) = 1` and all other payoffs
`0` (whose mixed strategy Nash equilibria are `(a₁, a₂)` and `(b₁, b₂)`,
`coordGame_isMixedNE_iff`), only the equilibrium `(a₁, a₂)` is approachable under `ε`. -/
theorem exercise_42_1_b {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsApproachable coordGame E α ↔ α = fun _ => degenerate 0 := by
  constructor
  · intro h
    obtain ⟨γ, hγ0, hγ, w, hw, hα⟩ := fixedPoints_of_isApproachable hE h
    have hev : ∀ᶠ k in atTop, γ k < 1 / 2 := hγ.eventually (gt_mem_nhds (by norm_num))
    have hlim : ∀ i, (α i).1 0 = 1 := fun i => by
      refine tendsto_nhds_unique (hα i) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hev] with k hk
      exact (coord_fixedPoint_unique (hγ0 k) hk (hw k) i).symm
    rw [mixedProfile_fin_two_eq_iff]
    exact ⟨(hlim 0).trans (degenerate_apply_self 0).symm,
      (hlim 1).trans (degenerate_apply_self 0).symm⟩
  · rintro rfl
    refine isApproachable_of_fixedPoints hE gammaSeq gammaSeq_pos tendsto_gammaSeq
      (fun _ _ => 1) (fun k i => ?_) _ fun i => ?_
    · rw [gainOf_coord, tailProb_of_le]
      rw [div_le_iff₀ (gammaSeq_pos k)]
      linarith [gammaSeq_le_one k]
    · rw [degenerate_apply_self]
      exact tendsto_const_nhds

/-! ### Exercise 42.1 (a): BoS -/

theorem gainOf_bos_zero (r : ℝ) : gainOf bosU₁ bosU₂ 0 r = 3 * r - 1 := by
  simp [gainOf, bosU₁]
  ring

theorem gainOf_bos_one (r : ℝ) : gainOf bosU₁ bosU₂ 1 r = 3 * r - 2 := by
  simp [gainOf, bosU₂]
  ring

/-- In BoS, `(B, B)` gives a cutoff fixed point for every `γ ≤ 1`. -/
theorem bos_fixedPoint_bach {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    IsCutoffFixedPoint bosU₁ bosU₂ γ fun _ => 1 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [gainOf_bos_zero, tailProb_of_le]
    rw [div_le_iff₀ hγ]
    linarith
  · rw [gainOf_bos_one, tailProb_of_le]
    rw [div_le_iff₀ hγ]
    linarith

/-- In BoS, `(S, S)` gives a cutoff fixed point for every `γ ≤ 1`. -/
theorem bos_fixedPoint_stravinsky {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    IsCutoffFixedPoint bosU₁ bosU₂ γ fun _ => 0 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [gainOf_bos_zero, tailProb_of_ge]
    rw [le_div_iff₀ hγ]
    linarith
  · rw [gainOf_bos_one, tailProb_of_ge]
    rw [le_div_iff₀ hγ]
    linarith

/-- In BoS the interior cutoff fixed point: for every `γ > 0`, player 1 chooses Bach with
probability `(γ + 2)/(2γ + 3)` (her cutoff is `δ¹ ≥ -1/(2γ + 3)`) and player 2 with probability
`(γ + 1)/(2γ + 3)` (cutoff `δ² ≥ 1/(2γ + 3)`). -/
theorem bos_fixedPoint_mixed {γ : ℝ} (hγ : 0 < γ) :
    IsCutoffFixedPoint bosU₁ bosU₂ γ ![(γ + 2) / (2 * γ + 3), (γ + 1) / (2 * γ + 3)] := by
  have h3 : 0 < 2 * γ + 3 := by linarith
  intro i
  rcases fin_two_cases i with rfl | rfl
  · have hτ : -gainOf bosU₁ bosU₂ 0 ((γ + 1) / (2 * γ + 3)) / γ = -1 / (2 * γ + 3) := by
      rw [gainOf_bos_zero]
      field_simp
      ring
    have hb1 : -1 ≤ -1 / (2 * γ + 3) := by
      rw [le_div_iff₀ h3]
      linarith
    have hb2 : -1 / (2 * γ + 3) ≤ 1 := by
      rw [div_le_iff₀ h3]
      linarith
    simp only [Matrix.cons_val_zero, show (1 : Fin 2) - 0 = 1 from rfl, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hτ, tailProb_of_mem hb1 hb2]
    field_simp
    ring
  · have hτ : -gainOf bosU₁ bosU₂ 1 ((γ + 2) / (2 * γ + 3)) / γ = 1 / (2 * γ + 3) := by
      rw [gainOf_bos_one]
      field_simp
      ring
    have hb1 : -1 ≤ 1 / (2 * γ + 3) := by
      rw [le_div_iff₀ h3]
      linarith
    have hb2 : 1 / (2 * γ + 3) ≤ 1 := by
      rw [div_le_iff₀ h3]
      linarith
    simp only [Matrix.cons_val_zero, show (1 : Fin 2) - 1 = 0 from rfl, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hτ, tailProb_of_mem hb1 hb2]
    field_simp
    ring

theorem bosMixedNE_apply_zero : (bosMixedNE 0).1 0 = 2 / 3 := by
  simp [bosMixedNE, mix2, prof2]

theorem bosMixedNE_apply_one : (bosMixedNE 1).1 0 = 1 / 3 := by
  simp [bosMixedNE, mix2, prof2]

/-- **Exercise 42.1 (a)** (O&R, p. 42). All the mixed strategy Nash equilibria of BoS (the two
pure equilibria and `((2/3, 1/3), (1/3, 2/3))`, Example 34.1) are approachable under `ε`. For
the mixed equilibrium, `G(γε)` has the cutoff equilibrium with probabilities of Bach
`(γ + 2)/(2γ + 3) → 2/3` and `(γ + 1)/(2γ + 3) → 1/3` (`bos_fixedPoint_mixed`). -/
theorem exercise_42_1_a {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) (α : MixedProfile fun _ : Fin 2 => Fin 2)
    (h : IsMixedNE bosPayoff α) : IsApproachable bosPayoff E α := by
  rcases (example_34_1_iff α).mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine isApproachable_of_fixedPoints hE gammaSeq gammaSeq_pos tendsto_gammaSeq
      (fun _ _ => 1) (fun k => bos_fixedPoint_bach (gammaSeq_pos k) (gammaSeq_le_one k)) α
      fun i => ?_
    rcases fin_two_cases i with rfl | rfl
    · rw [h0]
      exact tendsto_const_nhds
    · rw [h1]
      exact tendsto_const_nhds
  · refine isApproachable_of_fixedPoints hE gammaSeq gammaSeq_pos tendsto_gammaSeq
      (fun _ _ => 0) (fun k => bos_fixedPoint_stravinsky (gammaSeq_pos k) (gammaSeq_le_one k))
      α fun i => ?_
    rcases fin_two_cases i with rfl | rfl
    · rw [h0]
      exact tendsto_const_nhds
    · rw [h1]
      exact tendsto_const_nhds
  · refine isApproachable_of_fixedPoints hE gammaSeq gammaSeq_pos tendsto_gammaSeq
      (fun k => ![(gammaSeq k + 2) / (2 * gammaSeq k + 3), (gammaSeq k + 1) / (2 * gammaSeq k + 3)])
      (fun k => bos_fixedPoint_mixed (gammaSeq_pos k)) α fun i => ?_
    have hden : Tendsto (fun k => 2 * gammaSeq k + 3) atTop (𝓝 (2 * 0 + 3)) :=
      (tendsto_gammaSeq.const_mul 2).add_const 3
    rcases fin_two_cases i with rfl | rfl
    · rw [h0]
      have h2 : Tendsto (fun k => (gammaSeq k + 2) / (2 * gammaSeq k + 3)) atTop
          (𝓝 ((0 + 2) / (2 * 0 + 3))) := (tendsto_gammaSeq.add_const 2).div hden (by norm_num)
      rw [show (2 : ℝ) / 3 = (0 + 2) / (2 * 0 + 3) by norm_num]
      exact h2
    · rw [h1]
      have h2 : Tendsto (fun k => (gammaSeq k + 1) / (2 * gammaSeq k + 3)) atTop
          (𝓝 ((0 + 1) / (2 * 0 + 3))) := (tendsto_gammaSeq.add_const 1).div hden (by norm_num)
      rw [show (1 : ℝ) / 3 = (0 + 1) / (2 * 0 + 3) by norm_num]
      exact h2

/-- **Exercise 42.1 (a)** (O&R, p. 42), with Harsanyi's Theorem 5 (`claim_3_2_g`): in BoS the
profiles approachable under `ε` are exactly the mixed strategy Nash equilibria. -/
theorem exercise_42_1_a_iff {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsApproachable bosPayoff E α ↔ IsMixedNE bosPayoff α :=
  ⟨isMixedNE_of_isApproachable, exercise_42_1_a hE α⟩

/-! ### "Each type strictly optimal", read literally -/

/-- With `δⁱ` uniform on `[-1, 1]`, in a pure strategy equilibrium of `G(γε)` in which *every*
type in `[-1, 1]^A` has a strictly optimal action, each player chooses one action with
probability one: an interior cutoff `τᵢ ∈ [-1, 1]` would be an indifferent type. -/
theorem induced_pure_of_everyTypeStrict {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {γ : ℝ} (hγ : 0 < γ)
    {σ : PerturbedProfile (Fin 2) fun _ => Fin 2}
    (h : IsEveryTypeStrictPerturbedEq (payoffTable u₁ u₂) E γ σ) (i : Fin 2) :
    (σ.induced E i).1 0 = 0 ∨ (σ.induced E i).1 0 = 1 := by
  have heq : IsPerturbedEq (payoffTable u₁ u₂) E γ σ := by
    intro j t ht x
    by_cases hx : x = σ.act j t
    · rw [hx]
    · exact (h j t ht x hx).le
  have hf : (σ.induced E i).1 0 =
      tailProb (-gainOf u₁ u₂ i ((σ.induced E (1 - i)).1 0) / γ) :=
    isCutoffFixedPoint_of_isPerturbedEq hE hγ heq i
  set τ := -gainOf u₁ u₂ i ((σ.induced E (1 - i)).1 0) / γ with hτ
  rcases lt_or_ge τ (-1) with hlo | hlo
  · exact Or.inr (hf.trans (tailProb_of_le hlo.le))
  rcases lt_or_ge 1 τ with hhi | hhi
  · exact Or.inl (hf.trans (tailProb_of_ge hhi.le))
  exfalso
  -- the type `δⁱ = τ` is indifferent
  have hc := pertEmbed_mem_perturbCube (i := i) ⟨hlo, hhi⟩
  have hd := perturbedTypePayoff_sub u₁ u₂ γ (pertEmbed i τ) (σ.induced E) i
  rw [(pertDelta_pertEmbed i τ).1, (pertDelta_pertEmbed i τ).2] at hd
  have hzero : gainOf u₁ u₂ i ((σ.induced E (1 - i)).1 0) + γ * τ = 0 := by
    rw [hτ]
    field_simp
    ring
  have hring : ∀ r : ℝ, r * τ + (1 - r) * τ = τ := fun r => by ring
  rw [hring, hzero] at hd
  rcases fin_two_cases (σ.act i (pertEmbed i τ)) with ha | ha
  · have := h i _ hc 1 (by rw [ha]; simp)
    rw [ha] at this
    linarith
  · have := h i _ hc 0 (by rw [ha]; simp)
    rw [ha] at this
    linarith

/-- **Exercise 42.1 (a)** (O&R, p. 42), printed reading of "the action chosen by each type is
strictly optimal" (p. 42): if strict optimality is required of *every* type, the mixed strategy
equilibrium `((2/3, 1/3), (1/3, 2/3))` of BoS is not approachable under `ε` (the profiles of such
equilibria are pure). Hence approachability is defined with almost every type
(`IsStrictPerturbedEq`). -/
theorem exercise_42_1_a_every_type {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) :
    ¬∃ (γ : ℕ → ℝ) (σ : ℕ → PerturbedProfile (Fin 2) fun _ => Fin 2), (∀ k, 0 < γ k) ∧
      Tendsto γ atTop (𝓝 0) ∧ (∀ k, IsEveryTypeStrictPerturbedEq bosPayoff E (γ k) (σ k)) ∧
      ∀ i x, Tendsto (fun k => ((σ k).induced E i).1 x) atTop (𝓝 ((bosMixedNE i).1 x)) := by
  rintro ⟨γ, σ, hγ0, -, hs, hconv⟩
  have hev : ∀ᶠ k in atTop, ((σ k).induced E 0).1 0 ∈ Set.Ioo (1 / 2 : ℝ) (5 / 6) := by
    refine (hconv 0 0).eventually (Ioo_mem_nhds ?_ ?_) <;> rw [bosMixedNE_apply_zero] <;> norm_num
  obtain ⟨k, hk⟩ := hev.exists
  rcases induced_pure_of_everyTypeStrict hE (hγ0 k) (hs k) 0 with h0 | h1
  · rw [h0] at hk
    norm_num at hk
  · rw [h1] at hk
    norm_num at hk

/-! ### Other perturbations (claim 3.2 (h)) -/

/-- The law of `(δ - (1 - 2p))/2` for `δ` uniform on `[-1, 1]`: uniform on `[p - 1, p]`, so
that `Prob(δ' ≥ 0) = p`. -/
noncomputable def shiftedLaw (p : ℝ) : Measure ℝ :=
  uniformPM.map fun δ => (δ - (1 - 2 * p)) / 2

theorem measurable_shift (p : ℝ) : Measurable fun δ : ℝ => (δ - (1 - 2 * p)) / 2 := by
  fun_prop

theorem shiftedLaw_Ici_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (shiftedLaw p (Set.Ici 0)).toReal = p := by
  rw [shiftedLaw, Measure.map_apply (measurable_shift p) measurableSet_Ici]
  have h : (fun δ : ℝ => (δ - (1 - 2 * p)) / 2) ⁻¹' Set.Ici 0 = Set.Ici (1 - 2 * p) := by
    ext δ
    simp only [Set.mem_preimage, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [h, uniformPM_Ici, tailProb_of_mem (by linarith) (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  ring

theorem shiftedLaw_zero (p : ℝ) : shiftedLaw p {0} = 0 := by
  rw [shiftedLaw, Measure.map_apply (measurable_shift p) (measurableSet_singleton 0)]
  have h : (fun δ : ℝ => (δ - (1 - 2 * p)) / 2) ⁻¹' {0} = {1 - 2 * p} := by
    ext δ
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [h, uniformPM_singleton]

theorem isProbabilityMeasure_shiftedLaw (p : ℝ) : IsProbabilityMeasure (shiftedLaw p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_shift p).aemeasurable).mpr
    isProbabilityMeasure_uniformPM

theorem ae_mem_Icc_shiftedLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂shiftedLaw p, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [shiftedLaw, ae_map_iff (measurable_shift p).aemeasurable
    (p := fun x => x ∈ Set.Icc (-1 : ℝ) 1) measurableSet_Icc]
  filter_upwards [ae_mem_Icc_uniformPM] with δ hδ
  exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩

/-- **Claim** (O&R, §3.2.4, p. 43): "Other equilibria are approachable under other
perturbations." In the zero game (where every mixed strategy profile is a mixed strategy Nash
equilibrium) *every* profile `α` is approachable under a suitable perturbation of the form of
Exercise 42.1: take `δⁱ` uniform on `[αᵢ(aᵢ) - 1, αᵢ(aᵢ)]`. -/
theorem claim_3_2_h (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    ∃ E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2, IsApproachable zeroTable E α := by
  have hp0 : ∀ i, 0 ≤ (α i).1 0 := fun i => (α i).2.1 0
  have hp1 : ∀ i, (α i).1 0 ≤ 1 := fun i => by
    have := (α i).2.1 1
    rw [mixedStrategy_fin_two_one] at this
    linarith
  set L : Fin 2 → Measure ℝ := fun i => shiftedLaw ((α i).1 0)
  set E := diffPerturbation L (fun i => isProbabilityMeasure_shiftedLaw _)
    fun i => ae_mem_Icc_shiftedLaw (hp0 i) (hp1 i)
  have hE := isDiffPerturbation_diffPerturbation L (fun i => isProbabilityMeasure_shiftedLaw _)
    fun i => ae_mem_Icc_shiftedLaw (hp0 i) (hp1 i)
  have hgain : ∀ γ i (r : ℝ), -gainOf (fun _ _ => 0) (fun _ _ => 0) i r / γ = 0 := by
    intro γ i r
    simp [gainOf]
  have hk : ∀ k, IsStrictPerturbedEq zeroTable E (gammaSeq k)
      (cutoffProfile (fun _ _ => 0) (fun _ _ => 0) (gammaSeq k) fun i => (α i).1 0) ∧
      ∀ i, ((cutoffProfile (fun _ _ => 0) (fun _ _ => 0) (gammaSeq k)
        fun i => (α i).1 0).induced E i).1 0 = (α i).1 0 := fun k =>
    exists_strictEq_of_cutoff hE (gammaSeq_pos k) _
      (fun i => by rw [hgain]; exact (shiftedLaw_Ici_zero (hp0 i) (hp1 i)).symm)
      fun i => by rw [hgain]; exact shiftedLaw_zero _
  refine ⟨E, gammaSeq, fun k => cutoffProfile (fun _ _ => 0) (fun _ _ => 0) (gammaSeq k)
    fun i => (α i).1 0, gammaSeq_pos, tendsto_gammaSeq, fun k => (hk k).1, fun i x => ?_⟩
  rcases fin_two_cases x with rfl | rfl
  · simp only [(hk _).2 i]
    exact tendsto_const_nhds
  · simp only [mixedStrategy_fin_two_one, (hk _).2 i]
    exact tendsto_const_nhds

end OR.MixedCorrelatedEvolutionary

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Glicksberg's theorem

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.1.1 (p. 33): Glicksberg (1952)
shows that a game in which each action set is a convex compact subset of a Euclidean space and
each payoff function is continuous has a mixed strategy Nash equilibrium (claim 3.1 (g)).

Mixed strategies are Borel probability measures with the topology of weak convergence, as in
`InfiniteAction.lean` (`MeasMixedProfile`, `measPayoff`, `IsMeasMixedNE`).

* **Mixtures and the embedding.** `glMix t ρ σ = t ρ + (1 - t) σ`; integrals are affine in the
  mixture (`integral_glMix`). `glEmbed ρ = (f ↦ ∫ f dρ)` maps `Δ(X)` into the locally convex
  space `(X →ᵇ ℝ) → ℝ`, continuously (`continuous_glEmbed`), injectively on Borel measures of a
  pseudo-metrizable space (`glEmbed_injective`), and carries mixtures to convex combinations
  (`glEmbed_glMix`).
* **Payoffs.** For continuous payoffs on compact second countable pseudo-metrizable action sets
  `Uᵢ` is continuous in the whole profile (`continuous_measPayoff`, from Mathlib's continuity of
  the product measure in its factors) and affine in player `i`'s own strategy
  (`measPayoff_update_glMix`).
* **The theorem** (`glicksberg_compact`): for compact metrizable action sets and continuous
  payoffs a mixed strategy Nash equilibrium exists. The best-response correspondence, carried to
  the embedded profile space, has nonempty convex values and a closed graph (the image of the
  compact set of pairs `(α, β)` with `βᵢ` a best response to `α`), and LeanEconomics'
  Fan–Glicksberg theorem gives a fixed point. Convexity of the action sets is not needed.
* **Claim 3.1 (g)** in the book's setting (`claim_3_1_g`): nonempty convex compact subsets of
  Euclidean spaces and payoffs continuous on the product of the action sets.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames OR.StrategicGames Function MeasureTheory
open scoped BoundedContinuousFunction

/-! ### Mixtures of probability measures and the embedding -/

/-- **Claim** (O&R, §3.1.1, p. 33), tool: the mixture `t ρ + (1 - t) σ` of two probability
measures, `0 ≤ t ≤ 1`. -/
noncomputable def glMix {X : Type*} [MeasurableSpace X] (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ρ σ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal t • (ρ : Measure X) + ENNReal.ofReal (1 - t) • (σ : Measure X), ⟨by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ht.1 (sub_nonneg.2 ht.2),
      add_sub_cancel, ENNReal.ofReal_one]⟩⟩

/-- **Claim** (O&R, §3.1.1, p. 33), tool: integrals are affine in the mixture. -/
theorem integral_glMix {X : Type*} [MeasurableSpace X] (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ρ σ : ProbabilityMeasure X) {g : X → ℝ} (hρ : Integrable g (ρ : Measure X))
    (hσ : Integrable g (σ : Measure X)) :
    ∫ x, g x ∂(glMix t ht ρ σ : Measure X) =
      t * ∫ x, g x ∂(ρ : Measure X) + (1 - t) * ∫ x, g x ∂(σ : Measure X) := by
  change ∫ x, g x ∂(ENNReal.ofReal t • (ρ : Measure X) +
    ENNReal.ofReal (1 - t) • (σ : Measure X)) = _
  rw [integral_add_measure (hρ.smul_measure ENNReal.ofReal_ne_top)
      (hσ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.2 ht.2), smul_eq_mul,
    smul_eq_mul]

/-- **Claim** (O&R, §3.1.1, p. 33), tool: the embedding `ρ ↦ (f ↦ ∫ f dρ)` of the probability
measures on `X` into the locally convex space `(X →ᵇ ℝ) → ℝ`. -/
noncomputable def glEmbed {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (ρ : ProbabilityMeasure X) : (X →ᵇ ℝ) → ℝ :=
  fun f => ∫ x, f x ∂(ρ : Measure X)

/-- **Claim** (O&R, §3.1.1, p. 33), tool: the embedding is continuous for the topology of weak
convergence. -/
theorem continuous_glEmbed {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] : Continuous (glEmbed : ProbabilityMeasure X → _) :=
  continuous_pi fun f => ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

/-- **Claim** (O&R, §3.1.1, p. 33), tool: the embedding is injective (Borel measures on a
pseudo-metrizable space are determined by the integrals of bounded continuous functions). -/
theorem glEmbed_injective {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [HasOuterApproxClosed X] [BorelSpace X] : Injective (glEmbed : ProbabilityMeasure X → _) :=
  fun _ _ h => ProbabilityMeasure.toMeasure_injective
    (ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => congrFun h f)

/-- **Claim** (O&R, §3.1.1, p. 33), tool: mixtures embed as convex combinations. -/
theorem glEmbed_glMix {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ρ σ : ProbabilityMeasure X) :
    glEmbed (glMix t ht ρ σ) = t • glEmbed ρ + (1 - t) • glEmbed σ := by
  funext f
  simp only [glEmbed, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact integral_glMix t ht ρ σ (f.integrable _) (f.integrable _)

/-! ### Payoffs in the mixed extension -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, MeasurableSpace (A i)]

/-- **Claim** (O&R, §3.1.1, p. 33): player `i`'s expected payoff is affine in his own
strategy: `Uᵢ(α₋ᵢ, t ρ + (1 - t) σ) = t Uᵢ(α₋ᵢ, ρ) + (1 - t) Uᵢ(α₋ᵢ, σ)`. -/
theorem measPayoff_update_glMix (u : ι → ((i : ι) → A i) → ℝ)
    (hu : IsBoundedMeasurablePayoff u) (α : MeasMixedProfile A) (i : ι) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ρ σ : ProbabilityMeasure (A i)) :
    measPayoff u (update α i (glMix t ht ρ σ)) i =
      t * measPayoff u (update α i ρ) i + (1 - t) * measPayoff u (update α i σ) i := by
  have hint : ∀ β : ProbabilityMeasure (A i), Integrable (measDev u α i) (β : Measure (A i)) := by
    intro β
    obtain ⟨C, hC⟩ := measDev_abs_le u hu α i
    exact Integrable.of_bound (measDev_measurable u hu α i).aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rw [measPayoff_update_eq_integral u hu, measPayoff_update_eq_integral u hu,
    measPayoff_update_eq_integral u hu]
  exact integral_glMix t ht ρ σ (hint ρ) (hint σ)

variable [∀ i, TopologicalSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, SecondCountableTopology (A i)]

omit [DecidableEq ι] in
/-- **Claim** (O&R, §3.1.1, p. 33): with continuous payoffs on compact second countable
metrizable action sets, `Uᵢ` is continuous in the profile of mixed strategies (the topology of
weak convergence on each `Δ(Aⱼ)` and the product topology). -/
theorem continuous_measPayoff (u : ι → ((i : ι) → A i) → ℝ) (hu : ∀ i, Continuous (u i))
    (i : ι) : Continuous fun α : MeasMixedProfile A => measPayoff u α i := by
  let ub : ((j : ι) → A j) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨u i, hu i⟩
  have h : (fun α : MeasMixedProfile A => measPayoff u α i) =
      (fun μ : ProbabilityMeasure ((j : ι) → A j) => ∫ a, ub a ∂(μ : Measure _)) ∘
        ProbabilityMeasure.pi := rfl
  rw [h]
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction ub).comp
    ProbabilityMeasure.continuous_pi

/-! ### The theorem -/

omit [DecidableEq ι] in
/-- **Claim** (O&R, §3.1.1, p. 33), Glicksberg (1952), for compact metrizable action sets: if
every action set is a nonempty compact metrizable space and every payoff function is continuous,
the game has a mixed strategy Nash equilibrium (mixed strategies the Borel probability
measures). Proof: Fan–Glicksberg applied to the best-response correspondence on the image of
the profile space under `glEmbed`. -/
theorem glicksberg_compact [∀ i, Nonempty (A i)] (u : ι → ((i : ι) → A i) → ℝ)
    (hu : ∀ i, Continuous (u i)) : ∃ α : MeasMixedProfile A, IsMeasMixedNE u α := by
  classical
  have hbm : IsBoundedMeasurablePayoff u := by
    intro i
    let ub : ((j : ι) → A j) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨u i, hu i⟩
    refine ⟨(hu i).measurable, ‖ub‖, fun a => ?_⟩
    have h := ub.norm_coe_le_norm a
    rwa [Real.norm_eq_abs] at h
  have hdev : ∀ i (γ : ProbabilityMeasure (A i)),
      Continuous fun p : MeasMixedProfile A × MeasMixedProfile A =>
        measPayoff u (update p.1 i γ) i := fun i γ =>
    (continuous_measPayoff u hu i).comp (continuous_fst.update i continuous_const)
  have hbr : ∀ i, Continuous fun p : MeasMixedProfile A × MeasMixedProfile A =>
      measPayoff u (update p.1 i (p.2 i)) i := fun i =>
    (continuous_measPayoff u hu i).comp
      (continuous_fst.update i ((continuous_apply i).comp continuous_snd))
  let emb : MeasMixedProfile A → (i : ι) → (A i →ᵇ ℝ) → ℝ := fun α i => glEmbed (α i)
  have hemb : Continuous emb := continuous_pi fun i => continuous_glEmbed.comp (continuous_apply i)
  have hinj : Injective emb := fun α β h => funext fun i => glEmbed_injective (congrFun h i)
  let BR : Set (MeasMixedProfile A × MeasMixedProfile A) :=
    {p | ∀ i (γ : ProbabilityMeasure (A i)),
      measPayoff u (update p.1 i γ) i ≤ measPayoff u (update p.1 i (p.2 i)) i}
  let F : ((i : ι) → (A i →ᵇ ℝ) → ℝ) → Set ((i : ι) → (A i →ᵇ ℝ) → ℝ) :=
    fun x => {y | ∃ p ∈ BR, emb p.1 = x ∧ emb p.2 = y}
  have hK : IsCompact (Set.range emb) := isCompact_range hemb
  have hconv : Convex ℝ (Set.range emb) := by
    rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ a b ha hb hab
    have ht : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    obtain rfl : b = 1 - a := by linarith
    exact ⟨fun i => glMix a ht (α i) (β i), funext fun i => glEmbed_glMix a ht (α i) (β i)⟩
  have hne : (Set.range emb).Nonempty :=
    ⟨emb fun i => diracPM (Classical.arbitrary (A i)), _, rfl⟩
  have hFne : ∀ x ∈ Set.range emb, (F x).Nonempty := by
    rintro _ ⟨α, rfl⟩
    have hmax : ∀ i, ∃ β : ProbabilityMeasure (A i), ∀ γ : ProbabilityMeasure (A i),
        measPayoff u (update α i γ) i ≤ measPayoff u (update α i β) i := by
      intro i
      have hc : Continuous fun γ : ProbabilityMeasure (A i) => measPayoff u (update α i γ) i :=
        (continuous_measPayoff u hu i).comp (continuous_const.update i continuous_id)
      obtain ⟨β, -, hβ⟩ := isCompact_univ.exists_isMaxOn
        ⟨diracPM (Classical.arbitrary (A i)), Set.mem_univ _⟩ hc.continuousOn
      exact ⟨β, fun γ => hβ (Set.mem_univ γ)⟩
    choose β hβ using hmax
    exact ⟨emb β, (α, β), fun i γ => hβ i γ, rfl, rfl⟩
  have hFconv : ∀ x ∈ Set.range emb, Convex ℝ (F x) := by
    rintro x - _ ⟨p, hp, hp1, rfl⟩ _ ⟨q, hq, hq1, rfl⟩ a b ha hb hab
    have ht : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    obtain rfl : b = 1 - a := by linarith
    have hpq : q.1 = p.1 := hinj (hq1.trans hp1.symm)
    refine ⟨(p.1, fun i => glMix a ht (p.2 i) (q.2 i)), fun i γ => ?_, hp1,
      funext fun i => glEmbed_glMix a ht (p.2 i) (q.2 i)⟩
    have h1 := hp i γ
    have h2 := hq i γ
    rw [hpq] at h2
    change measPayoff u (update p.1 i γ) i ≤
      measPayoff u (update p.1 i (glMix a ht (p.2 i) (q.2 i))) i
    rw [measPayoff_update_glMix u hbm]
    nlinarith
  have hFK : ∀ x ∈ Set.range emb, F x ⊆ Set.range emb := by
    rintro x - _ ⟨p, -, -, rfl⟩
    exact ⟨p.2, rfl⟩
  have hBR : IsClosed BR := by
    have h : BR = ⋂ i, ⋂ γ : ProbabilityMeasure (A i),
        {p : MeasMixedProfile A × MeasMixedProfile A |
          measPayoff u (update p.1 i γ) i ≤ measPayoff u (update p.1 i (p.2 i)) i} := by
      ext p
      simp only [BR, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [h]
    exact isClosed_iInter fun i => isClosed_iInter fun γ => isClosed_le (hdev i γ) (hbr i)
  have hgraph : IsClosed (LeanEconomics.FixedPoint.graphOn (Set.range emb) F) := by
    have h : LeanEconomics.FixedPoint.graphOn (Set.range emb) F =
        (fun p : MeasMixedProfile A × MeasMixedProfile A => (emb p.1, emb p.2)) '' BR := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨-, p, hp, rfl, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, h⟩
        simp only [Prod.mk.injEq] at h
        exact ⟨⟨p.1, h.1⟩, p, hp, h.1, h.2⟩
    rw [h]
    exact (hBR.isCompact.image ((hemb.comp continuous_fst).prodMk
      (hemb.comp continuous_snd))).isClosed
  obtain ⟨x, -, p, hp, hp1, hp2⟩ :=
    LeanEconomics.FixedPoint.fanGlicksberg hK hconv hne hFne hFconv hFK hgraph
  have hpp : p.2 = p.1 := hinj (hp2.trans hp1.symm)
  refine ⟨p.1, (isMeasMixedNE_iff_update u p.1).mpr fun i β => ?_⟩
  have h := hp i β
  rwa [hpp, update_eq_self] at h

omit [DecidableEq ι] in
/-- **Claim** (O&R, §3.1.1, p. 33), Glicksberg (1952), in the book's setting: if each action
set `Tᵢ` is a nonempty convex compact subset of a Euclidean space and each payoff function is
continuous on `×ᵢ Tᵢ`, the game has a mixed strategy Nash equilibrium (mixed strategies the
Borel probability measures on `Tᵢ`). Convexity is not used (`glicksberg_compact`). -/
theorem claim_3_1_g {m : ι → ℕ} {T : (i : ι) → Set (EuclideanSpace ℝ (Fin (m i)))}
    (hne : ∀ i, (T i).Nonempty) (hcpt : ∀ i, IsCompact (T i)) (_hconv : ∀ i, Convex ℝ (T i))
    {u : ι → ((i : ι) → EuclideanSpace ℝ (Fin (m i))) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) (Set.univ.pi T)) :
    ∃ α : MeasMixedProfile fun i => T i,
      IsMeasMixedNE (fun i (a : (j : ι) → T j) => u i fun j => (a j : EuclideanSpace ℝ (Fin (m j))))
        α := by
  have : ∀ i, CompactSpace (T i) := fun i => isCompact_iff_compactSpace.mp (hcpt i)
  have : ∀ i, Nonempty (T i) := fun i => (hne i).to_subtype
  refine glicksberg_compact _ fun i => ?_
  exact (hcont i).comp_continuous
    (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))
    fun a => Set.mem_univ_pi.mpr fun j => (a j).2

end OR.MixedCorrelatedEvolutionary

set_option linter.style.longLine false
#print axioms OR.MixedCorrelatedEvolutionary.MixedStrategy
#print axioms OR.MixedCorrelatedEvolutionary.MixedProfile
#print axioms OR.MixedCorrelatedEvolutionary.degenerate
#print axioms OR.MixedCorrelatedEvolutionary.degenerate_val
#print axioms OR.MixedCorrelatedEvolutionary.degenerate_apply_self
#print axioms OR.MixedCorrelatedEvolutionary.degenerate_injective
#print axioms OR.MixedCorrelatedEvolutionary.mixedSupport
#print axioms OR.MixedCorrelatedEvolutionary.mem_mixedSupport
#print axioms OR.MixedCorrelatedEvolutionary.mixedSupport_eq_support
#print axioms OR.MixedCorrelatedEvolutionary.mixedSupport_nonempty
#print axioms OR.MixedCorrelatedEvolutionary.mixedSupport_degenerate
#print axioms OR.MixedCorrelatedEvolutionary.isEmpty_mixedStrategy
#print axioms OR.MixedCorrelatedEvolutionary.nonempty_mixedStrategy_iff
#print axioms OR.MixedCorrelatedEvolutionary.mixedVals
#print axioms OR.MixedCorrelatedEvolutionary.isMixedProfile_mixedVals
#print axioms OR.MixedCorrelatedEvolutionary.mixedVals_update
#print axioms OR.MixedCorrelatedEvolutionary.mixedVals_degenerate
#print axioms OR.MixedCorrelatedEvolutionary.mixedVals_mk
#print axioms OR.MixedCorrelatedEvolutionary.expectedPayoff
#print axioms OR.MixedCorrelatedEvolutionary.expectedPayoff_update
#print axioms OR.MixedCorrelatedEvolutionary.productLottery
#print axioms OR.MixedCorrelatedEvolutionary.productLottery_apply_toReal
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_b
#print axioms OR.MixedCorrelatedEvolutionary.mixedExtGame
#print axioms OR.MixedCorrelatedEvolutionary.definition_32_1
#print axioms OR.MixedCorrelatedEvolutionary.mixedExtGame_pref
#print axioms OR.MixedCorrelatedEvolutionary.expectedPayoff_degenerate
#print axioms OR.MixedCorrelatedEvolutionary.expectedPayoff_degenerate_update
#print axioms OR.MixedCorrelatedEvolutionary.vnmPref
#print axioms OR.MixedCorrelatedEvolutionary.expectedUtility_pure
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_a
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_c
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_d
#print axioms OR.MixedCorrelatedEvolutionary.expectedPayoff_update_eq_sum
#print axioms OR.MixedCorrelatedEvolutionary.IsMixedNE
#print axioms OR.MixedCorrelatedEvolutionary.definition_32_3
#print axioms OR.MixedCorrelatedEvolutionary.isMixedNE_iff_update
#print axioms OR.MixedCorrelatedEvolutionary.isMixedNE_iff_isMixedNash
#print axioms OR.MixedCorrelatedEvolutionary.isMixedNash_iff_isMixedNE
#print axioms OR.MixedCorrelatedEvolutionary.isMixedNE_iff_mixedExtensionGame
#print axioms OR.MixedCorrelatedEvolutionary.isMixedNE_prof2_iff_mixedExt
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_e
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_e_subset
#print axioms OR.MixedCorrelatedEvolutionary.proposition_33_1
#print axioms OR.MixedCorrelatedEvolutionary.proposition_33_1_via_20_3
#print axioms OR.MixedCorrelatedEvolutionary.proposition_33_1_empty
#print axioms OR.MixedCorrelatedEvolutionary.proposition_33_1_iff
#print axioms OR.MixedCorrelatedEvolutionary.proposition_33_1_printed
#print axioms OR.MixedCorrelatedEvolutionary.mem_bestResponse_mixedExtGame_iff
#print axioms OR.MixedCorrelatedEvolutionary.mem_bestResponse_mixedExtGame_iff_isBestResponse
#print axioms OR.MixedCorrelatedEvolutionary.degenerate_mem_bestResponse_iff
#print axioms OR.MixedCorrelatedEvolutionary.lemma_33_2
#print axioms OR.MixedCorrelatedEvolutionary.lemma_33_2_pure
#print axioms OR.MixedCorrelatedEvolutionary.lemma_33_2_indifference
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_i
#print axioms OR.MixedCorrelatedEvolutionary.IsMixedNEBeliefs
#print axioms OR.MixedCorrelatedEvolutionary.definition_44_1
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_2_i
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_2_a
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_h
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_g_finite
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_notes_a
#print axioms OR.MixedCorrelatedEvolutionary.isMixedNE_iff_degenerate_deviations
#print axioms OR.MixedCorrelatedEvolutionary.mixed_wsum_le
#print axioms OR.MixedCorrelatedEvolutionary.le_mixed_wsum
#print axioms OR.MixedCorrelatedEvolutionary.expectedPayoff_payoffTable
#print axioms OR.MixedCorrelatedEvolutionary.expectedPayoff_payoffTable_dev_zero
#print axioms OR.MixedCorrelatedEvolutionary.expectedPayoff_payoffTable_dev_one
#print axioms OR.MixedCorrelatedEvolutionary.isMixedNE_payoffTable_iff
#print axioms OR.MixedCorrelatedEvolutionary.expectedPayoff_of_isMixedNE_zeroSum
#print axioms OR.MixedCorrelatedEvolutionary.isMixedNE_payoffTable_zeroSum_iff
#print axioms OR.MixedCorrelatedEvolutionary.mix2
#print axioms OR.MixedCorrelatedEvolutionary.mix2_apply_zero
#print axioms OR.MixedCorrelatedEvolutionary.mixedStrategy_fin_two_ext
#print axioms OR.MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one
#print axioms OR.MixedCorrelatedEvolutionary.bosMixedNE
#print axioms OR.MixedCorrelatedEvolutionary.example_34_1_iff
#print axioms OR.MixedCorrelatedEvolutionary.mixedProfile_fin_two_eq_iff
#print axioms OR.MixedCorrelatedEvolutionary.example_34_1
#print axioms OR.MixedCorrelatedEvolutionary.example_34_1_nondegenerate
#print axioms OR.MixedCorrelatedEvolutionary.bos_expectedPayoff
#print axioms OR.MixedCorrelatedEvolutionary.bos_mixedNE_payoffs
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_l
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_l_two
#print axioms OR.MixedCorrelatedEvolutionary.mixedExt_min_attained₁
#print axioms OR.MixedCorrelatedEvolutionary.mixedExt_min_attained₂
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_m
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_m_zeroSum
#print axioms OR.MixedCorrelatedEvolutionary.scMixU₁
#print axioms OR.MixedCorrelatedEvolutionary.scMixU₂
#print axioms OR.MixedCorrelatedEvolutionary.scMixPayoff
#print axioms OR.MixedCorrelatedEvolutionary.halfOneThree
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_n
#print axioms OR.MixedCorrelatedEvolutionary.guessU
#print axioms OR.MixedCorrelatedEvolutionary.guessingRight
#print axioms OR.MixedCorrelatedEvolutionary.uniformGuess
#print axioms OR.MixedCorrelatedEvolutionary.uniformGuess_apply
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_1_strictlyCompetitive
#print axioms OR.MixedCorrelatedEvolutionary.guessingRight_guarantee
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_1
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_1_value
#print axioms OR.MixedCorrelatedEvolutionary.matchingPennies_pay2
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_2_b
#print axioms OR.MixedCorrelatedEvolutionary.zeroTable
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_2_j
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_3
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_3_printed_false
#print axioms OR.MixedCorrelatedEvolutionary.airStrikeU
#print axioms OR.MixedCorrelatedEvolutionary.airStrike
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_2_strictlyCompetitive
#print axioms OR.MixedCorrelatedEvolutionary.airStrike_col
#print axioms OR.MixedCorrelatedEvolutionary.airStrike_row
#print axioms OR.MixedCorrelatedEvolutionary.airStrike_isMixedNE_iff
#print axioms OR.MixedCorrelatedEvolutionary.airStrike_value
#print axioms OR.MixedCorrelatedEvolutionary.airStrike_low_q
#print axioms OR.MixedCorrelatedEvolutionary.airStrike_low_p
#print axioms OR.MixedCorrelatedEvolutionary.airStrike_mid_p
#print axioms OR.MixedCorrelatedEvolutionary.airStrike_high_q
#print axioms OR.MixedCorrelatedEvolutionary.airStrike_high_p
#print axioms OR.MixedCorrelatedEvolutionary.airStrikeTheta
#print axioms OR.MixedCorrelatedEvolutionary.airStrikeH
#print axioms OR.MixedCorrelatedEvolutionary.airStrikeValue
#print axioms OR.MixedCorrelatedEvolutionary.airStrikeLowA
#print axioms OR.MixedCorrelatedEvolutionary.airStrikeLowB
#print axioms OR.MixedCorrelatedEvolutionary.airStrikeHighA
#print axioms OR.MixedCorrelatedEvolutionary.airStrikeHighB
#print axioms OR.MixedCorrelatedEvolutionary.forall_fin_three_iff
#print axioms OR.MixedCorrelatedEvolutionary.fin_three_funext_iff
#print axioms OR.MixedCorrelatedEvolutionary.mixedStrategy_fin_three_sum
#print axioms OR.MixedCorrelatedEvolutionary.airStrikeTheta_mul
#print axioms OR.MixedCorrelatedEvolutionary.isMixedStrategy_airStrikeLowB
#print axioms OR.MixedCorrelatedEvolutionary.isMixedStrategy_airStrikeLowA
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_2_a
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_2_a_value
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_2_c
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_2_c_value
#print axioms OR.MixedCorrelatedEvolutionary.airStrikeValue_lt
#print axioms OR.MixedCorrelatedEvolutionary.airStrike_high_guarantee
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_2_b
#print axioms OR.MixedCorrelatedEvolutionary.exercise_36_2_b_value
#print axioms OR.MixedCorrelatedEvolutionary.IsInfoMeasurable
#print axioms OR.MixedCorrelatedEvolutionary.partition_exists_mem
#print axioms OR.MixedCorrelatedEvolutionary.partition_eq_of_mem
#print axioms OR.MixedCorrelatedEvolutionary.IsInfoMeasurable.comp
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.mk
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.prob
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.info
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.isPartition
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.strategy
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.measurable
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.outcome
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.payoff
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.devPayoff
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.IsCE
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.update_outcome_self
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.devPayoff_self
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.definition_45_1
#print axioms OR.MixedCorrelatedEvolutionary.IsCEPayoffProfile
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.comap
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.payoff_comap
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.isCE_comap
#print axioms OR.MixedCorrelatedEvolutionary.isCEPayoffProfile_of_isCE
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_3_d
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.mixture
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.payoff_mixture
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.isCE_mixture
#print axioms OR.MixedCorrelatedEvolutionary.proposition_46_2
#print axioms OR.MixedCorrelatedEvolutionary.proposition_46_2_convex
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.outcomeDist
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.outcomeDist_apply
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.sum_outcomeDist_mul
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.payoff_eq_sum_outcomeDist
#print axioms OR.MixedCorrelatedEvolutionary.CorrelatedStructure.marginal
#print axioms OR.MixedCorrelatedEvolutionary.canonical
#print axioms OR.MixedCorrelatedEvolutionary.canonical_prob
#print axioms OR.MixedCorrelatedEvolutionary.canonical_outcome
#print axioms OR.MixedCorrelatedEvolutionary.outcomeDist_canonical
#print axioms OR.MixedCorrelatedEvolutionary.IsObedient
#print axioms OR.MixedCorrelatedEvolutionary.isCE_canonical_iff
#print axioms OR.MixedCorrelatedEvolutionary.obedient_outcomeDist
#print axioms OR.MixedCorrelatedEvolutionary.proposition_47_1
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_3_e
#print axioms OR.MixedCorrelatedEvolutionary.productDist
#print axioms OR.MixedCorrelatedEvolutionary.productDist_apply
#print axioms OR.MixedCorrelatedEvolutionary.sum_filter_prod_mul
#print axioms OR.MixedCorrelatedEvolutionary.expectedPayoff_update_degenerate_eq_sum
#print axioms OR.MixedCorrelatedEvolutionary.proposition_45_3
#print axioms OR.MixedCorrelatedEvolutionary.isCEPayoffProfile_of_isMixedNE
#print axioms OR.MixedCorrelatedEvolutionary.isPartitionOf_range_singleton
#print axioms OR.MixedCorrelatedEvolutionary.isInfoMeasurable_range_singleton
#print axioms OR.MixedCorrelatedEvolutionary.isPartitionOf_univ
#print axioms OR.MixedCorrelatedEvolutionary.isInfoMeasurable_univ_iff
#print axioms OR.MixedCorrelatedEvolutionary.isPartitionOf_split12
#print axioms OR.MixedCorrelatedEvolutionary.isPartitionOf_split01
#print axioms OR.MixedCorrelatedEvolutionary.isInfoMeasurable_split12_iff
#print axioms OR.MixedCorrelatedEvolutionary.isInfoMeasurable_split01_iff
#print axioms OR.MixedCorrelatedEvolutionary.payoff_payoffTable
#print axioms OR.MixedCorrelatedEvolutionary.isCE_payoffTable_iff
#print axioms OR.MixedCorrelatedEvolutionary.coinStructure
#print axioms OR.MixedCorrelatedEvolutionary.coinStructure_info
#print axioms OR.MixedCorrelatedEvolutionary.coinStructure_isCE
#print axioms OR.MixedCorrelatedEvolutionary.coinStructure_payoff
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_3_a
#print axioms OR.MixedCorrelatedEvolutionary.example_46_1
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_3_b
#print axioms OR.MixedCorrelatedEvolutionary.fig47U₁
#print axioms OR.MixedCorrelatedEvolutionary.fig47U₂
#print axioms OR.MixedCorrelatedEvolutionary.fig47
#print axioms OR.MixedCorrelatedEvolutionary.fig47_isMixedNE_iff
#print axioms OR.MixedCorrelatedEvolutionary.fig47_expectedPayoff
#print axioms OR.MixedCorrelatedEvolutionary.example_46_3_nash
#print axioms OR.MixedCorrelatedEvolutionary.fig47Structure
#print axioms OR.MixedCorrelatedEvolutionary.example_46_3_ce
#print axioms OR.MixedCorrelatedEvolutionary.example_46_3_outside
#print axioms OR.MixedCorrelatedEvolutionary.teamPrior
#print axioms OR.MixedCorrelatedEvolutionary.teamBayes
#print axioms OR.MixedCorrelatedEvolutionary.teamPlan
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_3_f
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_3_f_not_common
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_3_g_trivial
#print axioms OR.MixedCorrelatedEvolutionary.IsPartitionalInfo
#print axioms OR.MixedCorrelatedEvolutionary.isPartitionalInfo_singleton
#print axioms OR.MixedCorrelatedEvolutionary.knowsEvent
#print axioms OR.MixedCorrelatedEvolutionary.iteratedKnows
#print axioms OR.MixedCorrelatedEvolutionary.IsCommonKnowledgeAt
#print axioms OR.MixedCorrelatedEvolutionary.condProbFin
#print axioms OR.MixedCorrelatedEvolutionary.condProbFin_tower
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_3_g_agreement
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_3_g
#print axioms OR.MixedCorrelatedEvolutionary.isCommonKnowledgeAt_univ
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_3_g_instance
#print axioms OR.MixedCorrelatedEvolutionary.fig48Act
#print axioms OR.MixedCorrelatedEvolutionary.tuple3
#print axioms OR.MixedCorrelatedEvolutionary.tuple3_zero
#print axioms OR.MixedCorrelatedEvolutionary.tuple3_one
#print axioms OR.MixedCorrelatedEvolutionary.tuple3_two
#print axioms OR.MixedCorrelatedEvolutionary.tuple3_eta
#print axioms OR.MixedCorrelatedEvolutionary.fig48Payoff
#print axioms OR.MixedCorrelatedEvolutionary.fig48
#print axioms OR.MixedCorrelatedEvolutionary.fig48_payoff
#print axioms OR.MixedCorrelatedEvolutionary.fig48_isNE_iff
#print axioms OR.MixedCorrelatedEvolutionary.fig48_isNE_tuple3_iff
#print axioms OR.MixedCorrelatedEvolutionary.exercise_48_1_a
#print axioms OR.MixedCorrelatedEvolutionary.fig48Strategy
#print axioms OR.MixedCorrelatedEvolutionary.fig48Structure
#print axioms OR.MixedCorrelatedEvolutionary.exercise_48_1_b
#print axioms OR.MixedCorrelatedEvolutionary.exercise_48_1_c
#print axioms OR.MixedCorrelatedEvolutionary.essPayoffTable
#print axioms OR.MixedCorrelatedEvolutionary.essGame
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_a
#print axioms OR.MixedCorrelatedEvolutionary.essGame_eq_of_isPayoffRep
#print axioms OR.MixedCorrelatedEvolutionary.essGame_isNashEquilibrium_iff
#print axioms OR.MixedCorrelatedEvolutionary.essGame_isNashEquilibrium_diag_iff
#print axioms OR.MixedCorrelatedEvolutionary.essGame_isSymmetricEquilibrium_iff
#print axioms OR.MixedCorrelatedEvolutionary.IsESS
#print axioms OR.MixedCorrelatedEvolutionary.definition_49_1
#print axioms OR.MixedCorrelatedEvolutionary.definition_49_1_symmetric
#print axioms OR.MixedCorrelatedEvolutionary.IsESS.isNE
#print axioms OR.MixedCorrelatedEvolutionary.essMutantPayoff
#print axioms OR.MixedCorrelatedEvolutionary.essIncumbentPayoff
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_b
#print axioms OR.MixedCorrelatedEvolutionary.essSmallEps_iff
#print axioms OR.MixedCorrelatedEvolutionary.essMutant_lt_iff
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_c
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_d
#print axioms OR.MixedCorrelatedEvolutionary.isESS_iff_invasion
#print axioms OR.MixedCorrelatedEvolutionary.essNatU
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_c_not_uniform
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_g
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_g_bestResponse
#print axioms OR.MixedCorrelatedEvolutionary.essConst_noESS
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_h
#print axioms OR.MixedCorrelatedEvolutionary.essMixedPayoff
#print axioms OR.MixedCorrelatedEvolutionary.essMixedPayoff_degenerate_left
#print axioms OR.MixedCorrelatedEvolutionary.essMixedPayoff_degenerate_right
#print axioms OR.MixedCorrelatedEvolutionary.essMixedPayoff_eq_sum_left
#print axioms OR.MixedCorrelatedEvolutionary.essMixedPayoff_eq_sum_right
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_e
#print axioms OR.MixedCorrelatedEvolutionary.mixedExtGame_essPayoffTable
#print axioms OR.MixedCorrelatedEvolutionary.isMixedNE_essPayoffTable_iff
#print axioms OR.MixedCorrelatedEvolutionary.isMixedNE_essPayoffTable_symm_iff
#print axioms OR.MixedCorrelatedEvolutionary.essMixedPayoff_degenerate_eq_of_mem_support
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_h_mixed
#print axioms OR.MixedCorrelatedEvolutionary.essFinTwo_ext_one
#print axioms OR.MixedCorrelatedEvolutionary.essFinTwo_bounds
#print axioms OR.MixedCorrelatedEvolutionary.essFinTwo_payoff
#print axioms OR.MixedCorrelatedEvolutionary.hawkDoveESSU
#print axioms OR.MixedCorrelatedEvolutionary.hawkDoveESS_payoff
#print axioms OR.MixedCorrelatedEvolutionary.hawkDoveESS_dev
#print axioms OR.MixedCorrelatedEvolutionary.hawkDoveMixedESS
#print axioms OR.MixedCorrelatedEvolutionary.hawkDoveMixedESS_one
#print axioms OR.MixedCorrelatedEvolutionary.essHawk_prob_hawk
#print axioms OR.MixedCorrelatedEvolutionary.essDove_prob_hawk
#print axioms OR.MixedCorrelatedEvolutionary.hawkDoveESS_symNE_iff
#print axioms OR.MixedCorrelatedEvolutionary.example_49_2_i
#print axioms OR.MixedCorrelatedEvolutionary.example_49_2_ii
#print axioms OR.MixedCorrelatedEvolutionary.example_49_2_iii
#print axioms OR.MixedCorrelatedEvolutionary.example_49_2_iv
#print axioms OR.MixedCorrelatedEvolutionary.example_49_2_v
#print axioms OR.MixedCorrelatedEvolutionary.example_49_2_c_eq_one
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_f
#print axioms OR.MixedCorrelatedEvolutionary.rpsESSU
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_payoff
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_payoff_degenerate_left
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_payoff_degenerate_right
#print axioms OR.MixedCorrelatedEvolutionary.uniformGuess_three_apply
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_payoff_uniform
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_uniform_degenerate
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_uniform_symNE
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_pos_aux
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_full_aux
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_symNE_real
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_symNE_iff
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_i
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_i_gamma_one
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_i_printed_false
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_j
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_degenerate_not_ess
#print axioms OR.MixedCorrelatedEvolutionary.rpsESS_noESS_real
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_k
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_4_k_gamma_gt_one
#print axioms OR.MixedCorrelatedEvolutionary.exercise_51_1_weak
#print axioms OR.MixedCorrelatedEvolutionary.exercise_51_1
#print axioms OR.MixedCorrelatedEvolutionary.gtaNum
#print axioms OR.MixedCorrelatedEvolutionary.gtaTot
#print axioms OR.MixedCorrelatedEvolutionary.gtaDev
#print axioms OR.MixedCorrelatedEvolutionary.gtaWinners
#print axioms OR.MixedCorrelatedEvolutionary.gtaPayoff
#print axioms OR.MixedCorrelatedEvolutionary.gtaGame
#print axioms OR.MixedCorrelatedEvolutionary.gtaDev_eq_dist
#print axioms OR.MixedCorrelatedEvolutionary.mem_gtaWinners
#print axioms OR.MixedCorrelatedEvolutionary.gtaPayoff_nonneg
#print axioms OR.MixedCorrelatedEvolutionary.gtaPayoff_pos_iff
#print axioms OR.MixedCorrelatedEvolutionary.gtaPayoff_le_half
#print axioms OR.MixedCorrelatedEvolutionary.gtaPayoff_eq_one
#print axioms OR.MixedCorrelatedEvolutionary.gtaTot_eq
#print axioms OR.MixedCorrelatedEvolutionary.gtaNum_update_of_ne
#print axioms OR.MixedCorrelatedEvolutionary.gtaTot_update
#print axioms OR.MixedCorrelatedEvolutionary.gta_copy_wins
#print axioms OR.MixedCorrelatedEvolutionary.gta_lower_gains
#print axioms OR.MixedCorrelatedEvolutionary.gtaWeight
#print axioms OR.MixedCorrelatedEvolutionary.gta_deviation_eq
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_1_unique
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_1_isMixedNE
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_1
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_1_pure
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_1_one_player
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_1_printed_false
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_1_K_zero
#print axioms OR.MixedCorrelatedEvolutionary.MeasMixedProfile
#print axioms OR.MixedCorrelatedEvolutionary.profileMeasure
#print axioms OR.MixedCorrelatedEvolutionary.measPayoff
#print axioms OR.MixedCorrelatedEvolutionary.measMixedExtGame
#print axioms OR.MixedCorrelatedEvolutionary.IsMeasMixedNE
#print axioms OR.MixedCorrelatedEvolutionary.isMeasMixedNE_iff_update
#print axioms OR.MixedCorrelatedEvolutionary.diracPM
#print axioms OR.MixedCorrelatedEvolutionary.measDev
#print axioms OR.MixedCorrelatedEvolutionary.IsBoundedMeasurablePayoff
#print axioms OR.MixedCorrelatedEvolutionary.ia_integrable_of_abs_le
#print axioms OR.MixedCorrelatedEvolutionary.ia_pi_update_eq_map
#print axioms OR.MixedCorrelatedEvolutionary.ia_integral_pi_update
#print axioms OR.MixedCorrelatedEvolutionary.ia_integral_pi_update_dirac
#print axioms OR.MixedCorrelatedEvolutionary.profileMeasure_update
#print axioms OR.MixedCorrelatedEvolutionary.measDev_eq
#print axioms OR.MixedCorrelatedEvolutionary.measDev_measurable
#print axioms OR.MixedCorrelatedEvolutionary.measDev_abs_le
#print axioms OR.MixedCorrelatedEvolutionary.measPayoff_update_eq_integral
#print axioms OR.MixedCorrelatedEvolutionary.measPayoff_eq_integral
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_j_core
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_j
#print axioms OR.MixedCorrelatedEvolutionary.natPayoff
#print axioms OR.MixedCorrelatedEvolutionary.natPayoff_bounded
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_f
#print axioms OR.MixedCorrelatedEvolutionary.irWin
#print axioms OR.MixedCorrelatedEvolutionary.irPayoff
#print axioms OR.MixedCorrelatedEvolutionary.irGame
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_2_payoff
#print axioms OR.MixedCorrelatedEvolutionary.irW
#print axioms OR.MixedCorrelatedEvolutionary.irUniform
#print axioms OR.MixedCorrelatedEvolutionary.irUniformProfile
#print axioms OR.MixedCorrelatedEvolutionary.irWin_measurable
#print axioms OR.MixedCorrelatedEvolutionary.irWin_abs_le
#print axioms OR.MixedCorrelatedEvolutionary.irWin_add_swap
#print axioms OR.MixedCorrelatedEvolutionary.irWin_integrable_right
#print axioms OR.MixedCorrelatedEvolutionary.integral_irWin
#print axioms OR.MixedCorrelatedEvolutionary.irW_abs_le
#print axioms OR.MixedCorrelatedEvolutionary.irW_measurable
#print axioms OR.MixedCorrelatedEvolutionary.irW_integrable
#print axioms OR.MixedCorrelatedEvolutionary.coe_integrable
#print axioms OR.MixedCorrelatedEvolutionary.irW_volume
#print axioms OR.MixedCorrelatedEvolutionary.irW_cross
#print axioms OR.MixedCorrelatedEvolutionary.irW_self
#print axioms OR.MixedCorrelatedEvolutionary.irPayoff_bounded
#print axioms OR.MixedCorrelatedEvolutionary.measDev_ir
#print axioms OR.MixedCorrelatedEvolutionary.measDev_ir_uniform
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_2_isMeasMixedNE
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_2_payoff_zero
#print axioms OR.MixedCorrelatedEvolutionary.ir_eq_volume_of_bounds
#print axioms OR.MixedCorrelatedEvolutionary.ir_ae_of_eqm
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_2_unique
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_2
#print axioms OR.MixedCorrelatedEvolutionary.exercise_35_2_discontinuous
#print axioms OR.MixedCorrelatedEvolutionary.purif_sum_prod_comp
#print axioms OR.MixedCorrelatedEvolutionary.purif_mixedPayoff_update_smul_pure
#print axioms OR.MixedCorrelatedEvolutionary.purif_exists_profile
#print axioms OR.MixedCorrelatedEvolutionary.purif_productLottery_pos
#print axioms OR.MixedCorrelatedEvolutionary.purif_typeProb_pos
#print axioms OR.MixedCorrelatedEvolutionary.extendedGame
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_2_d
#print axioms OR.MixedCorrelatedEvolutionary.thirdMood
#print axioms OR.MixedCorrelatedEvolutionary.moodsProfile
#print axioms OR.MixedCorrelatedEvolutionary.bosMoodPlay
#print axioms OR.MixedCorrelatedEvolutionary.bosMoodPlay_induces
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_2_c
#print axioms OR.MixedCorrelatedEvolutionary.perturbCube
#print axioms OR.MixedCorrelatedEvolutionary.HarsanyiPerturbation
#print axioms OR.MixedCorrelatedEvolutionary.HarsanyiPerturbation.mk
#print axioms OR.MixedCorrelatedEvolutionary.HarsanyiPerturbation.dist
#print axioms OR.MixedCorrelatedEvolutionary.HarsanyiPerturbation.isProbabilityMeasure_dist
#print axioms OR.MixedCorrelatedEvolutionary.HarsanyiPerturbation.ae_mem_cube
#print axioms OR.MixedCorrelatedEvolutionary.PerturbedProfile
#print axioms OR.MixedCorrelatedEvolutionary.PerturbedProfile.mk
#print axioms OR.MixedCorrelatedEvolutionary.PerturbedProfile.act
#print axioms OR.MixedCorrelatedEvolutionary.PerturbedProfile.measurableSet_act
#print axioms OR.MixedCorrelatedEvolutionary.PerturbedProfile.induced
#print axioms OR.MixedCorrelatedEvolutionary.PerturbedProfile.induced_apply
#print axioms OR.MixedCorrelatedEvolutionary.perturbedForm
#print axioms OR.MixedCorrelatedEvolutionary.perturbedTypePayoff
#print axioms OR.MixedCorrelatedEvolutionary.IsPerturbedEq
#print axioms OR.MixedCorrelatedEvolutionary.IsStrictPerturbedEq
#print axioms OR.MixedCorrelatedEvolutionary.IsEveryTypeStrictPerturbedEq
#print axioms OR.MixedCorrelatedEvolutionary.IsApproachable
#print axioms OR.MixedCorrelatedEvolutionary.expectedPayoff_perturbedForm
#print axioms OR.MixedCorrelatedEvolutionary.abs_expected_perturbation_le
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_2_e
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_2_e_infinite
#print axioms OR.MixedCorrelatedEvolutionary.exists_mem_perturbCube_of_ne_zero
#print axioms OR.MixedCorrelatedEvolutionary.tendsto_expectedPayoff_update_degenerate
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_2_g
#print axioms OR.MixedCorrelatedEvolutionary.isMixedNE_of_isApproachable
#print axioms OR.MixedCorrelatedEvolutionary.IsHarsanyiAdmissible
#print axioms OR.MixedCorrelatedEvolutionary.HarsanyiTheorems2And7
#print axioms OR.MixedCorrelatedEvolutionary.empiricalProfile
#print axioms OR.MixedCorrelatedEvolutionary.IsFictitiousPlay
#print axioms OR.MixedCorrelatedEvolutionary.RobinsonTheorem
#print axioms OR.MixedCorrelatedEvolutionary.shapleyGame
#print axioms OR.MixedCorrelatedEvolutionary.ShapleyNonConvergence
#print axioms OR.MixedCorrelatedEvolutionary.fpGame
#print axioms OR.MixedCorrelatedEvolutionary.fpB
#print axioms OR.MixedCorrelatedEvolutionary.fpA
#print axioms OR.MixedCorrelatedEvolutionary.fpPlay
#print axioms OR.MixedCorrelatedEvolutionary.fp_emp_zero
#print axioms OR.MixedCorrelatedEvolutionary.fp_emp_one
#print axioms OR.MixedCorrelatedEvolutionary.fpPlay_isFictitiousPlay
#print axioms OR.MixedCorrelatedEvolutionary.fpB_of_mem
#print axioms OR.MixedCorrelatedEvolutionary.fp_card_add
#print axioms OR.MixedCorrelatedEvolutionary.fpB_odd_block
#print axioms OR.MixedCorrelatedEvolutionary.fpB_even_block
#print axioms OR.MixedCorrelatedEvolutionary.fpA_lag
#print axioms OR.MixedCorrelatedEvolutionary.fp_mem
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_notes_d
#print axioms OR.MixedCorrelatedEvolutionary.FpSys
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.mk
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.mem_rows
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.mem_cols
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.max_rows
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.min_cols
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.step_rows
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.step_cols
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.init
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.mono
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.transpose
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.formula
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.abs_sub_le
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.max_sub_le
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.exists_le
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.row_elig
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.col_elig
#print axioms OR.MixedCorrelatedEvolutionary.FpSys.restrict
#print axioms OR.MixedCorrelatedEvolutionary.fp_main
#print axioms OR.MixedCorrelatedEvolutionary.fp_weighted
#print axioms OR.MixedCorrelatedEvolutionary.fpM
#print axioms OR.MixedCorrelatedEvolutionary.fp_expectedPayoff_zero
#print axioms OR.MixedCorrelatedEvolutionary.fp_expectedPayoff_one
#print axioms OR.MixedCorrelatedEvolutionary.fp_dev_zero
#print axioms OR.MixedCorrelatedEvolutionary.fp_dev_one
#print axioms OR.MixedCorrelatedEvolutionary.fpRow
#print axioms OR.MixedCorrelatedEvolutionary.fpCol
#print axioms OR.MixedCorrelatedEvolutionary.fp_emp_row
#print axioms OR.MixedCorrelatedEvolutionary.fp_emp_col
#print axioms OR.MixedCorrelatedEvolutionary.fp_isFpSys
#print axioms OR.MixedCorrelatedEvolutionary.fp_gap
#print axioms OR.MixedCorrelatedEvolutionary.fp_clusterPt_le
#print axioms OR.MixedCorrelatedEvolutionary.robinson_theorem
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_notes_c
#print axioms OR.MixedCorrelatedEvolutionary.uniformPM
#print axioms OR.MixedCorrelatedEvolutionary.tailProb
#print axioms OR.MixedCorrelatedEvolutionary.tailProb_of_le
#print axioms OR.MixedCorrelatedEvolutionary.tailProb_of_ge
#print axioms OR.MixedCorrelatedEvolutionary.tailProb_of_mem
#print axioms OR.MixedCorrelatedEvolutionary.tailProb_nonneg
#print axioms OR.MixedCorrelatedEvolutionary.tailProb_le_one
#print axioms OR.MixedCorrelatedEvolutionary.half_le_tailProb
#print axioms OR.MixedCorrelatedEvolutionary.uniformPM_apply
#print axioms OR.MixedCorrelatedEvolutionary.isProbabilityMeasure_uniformPM
#print axioms OR.MixedCorrelatedEvolutionary.uniformPM_singleton
#print axioms OR.MixedCorrelatedEvolutionary.uniformPM_Ici
#print axioms OR.MixedCorrelatedEvolutionary.uniformPM_Ioi
#print axioms OR.MixedCorrelatedEvolutionary.measure_sandwich_of_cutoff
#print axioms OR.MixedCorrelatedEvolutionary.pertDelta
#print axioms OR.MixedCorrelatedEvolutionary.pertDelta'
#print axioms OR.MixedCorrelatedEvolutionary.measurable_pertDelta
#print axioms OR.MixedCorrelatedEvolutionary.measurable_pertDelta'
#print axioms OR.MixedCorrelatedEvolutionary.IsDiffPerturbation
#print axioms OR.MixedCorrelatedEvolutionary.gainOf
#print axioms OR.MixedCorrelatedEvolutionary.fin_two_cases
#print axioms OR.MixedCorrelatedEvolutionary.perturbedForm_payoffTable
#print axioms OR.MixedCorrelatedEvolutionary.perturbedTypePayoff_sub
#print axioms OR.MixedCorrelatedEvolutionary.cutoff_of_isPerturbedEq
#print axioms OR.MixedCorrelatedEvolutionary.IsCutoffFixedPoint
#print axioms OR.MixedCorrelatedEvolutionary.isCutoffFixedPoint_of_isPerturbedEq
#print axioms OR.MixedCorrelatedEvolutionary.cutoffGap
#print axioms OR.MixedCorrelatedEvolutionary.measurable_cutoffGap
#print axioms OR.MixedCorrelatedEvolutionary.cutoffProfile
#print axioms OR.MixedCorrelatedEvolutionary.exists_strictEq_of_cutoff
#print axioms OR.MixedCorrelatedEvolutionary.exists_strictEq_of_fixedPoint
#print axioms OR.MixedCorrelatedEvolutionary.gammaSeq
#print axioms OR.MixedCorrelatedEvolutionary.gammaSeq_pos
#print axioms OR.MixedCorrelatedEvolutionary.gammaSeq_le_one
#print axioms OR.MixedCorrelatedEvolutionary.tendsto_gammaSeq
#print axioms OR.MixedCorrelatedEvolutionary.isApproachable_of_fixedPoints
#print axioms OR.MixedCorrelatedEvolutionary.fixedPoints_of_isApproachable
#print axioms OR.MixedCorrelatedEvolutionary.pertEmbed
#print axioms OR.MixedCorrelatedEvolutionary.measurable_pertEmbed
#print axioms OR.MixedCorrelatedEvolutionary.pertDelta_pertEmbed
#print axioms OR.MixedCorrelatedEvolutionary.pertEmbed_mem_perturbCube
#print axioms OR.MixedCorrelatedEvolutionary.measurableSet_perturbCube
#print axioms OR.MixedCorrelatedEvolutionary.diffPerturbation
#print axioms OR.MixedCorrelatedEvolutionary.isDiffPerturbation_diffPerturbation
#print axioms OR.MixedCorrelatedEvolutionary.ae_mem_Icc_uniformPM
#print axioms OR.MixedCorrelatedEvolutionary.exr421Perturbation
#print axioms OR.MixedCorrelatedEvolutionary.isDiffPerturbation_exr421
#print axioms OR.MixedCorrelatedEvolutionary.halfProfile
#print axioms OR.MixedCorrelatedEvolutionary.zeroTable_isMixedNE
#print axioms OR.MixedCorrelatedEvolutionary.zero_fixedPoint
#print axioms OR.MixedCorrelatedEvolutionary.exercise_42_1_c_eq
#print axioms OR.MixedCorrelatedEvolutionary.exercise_42_1_c
#print axioms OR.MixedCorrelatedEvolutionary.coordU
#print axioms OR.MixedCorrelatedEvolutionary.coordGame
#print axioms OR.MixedCorrelatedEvolutionary.gainOf_coord
#print axioms OR.MixedCorrelatedEvolutionary.coordGame_isMixedNE_iff
#print axioms OR.MixedCorrelatedEvolutionary.coord_fixedPoint_unique
#print axioms OR.MixedCorrelatedEvolutionary.exercise_42_1_b_eq
#print axioms OR.MixedCorrelatedEvolutionary.exercise_42_1_b
#print axioms OR.MixedCorrelatedEvolutionary.gainOf_bos_zero
#print axioms OR.MixedCorrelatedEvolutionary.gainOf_bos_one
#print axioms OR.MixedCorrelatedEvolutionary.bos_fixedPoint_bach
#print axioms OR.MixedCorrelatedEvolutionary.bos_fixedPoint_stravinsky
#print axioms OR.MixedCorrelatedEvolutionary.bos_fixedPoint_mixed
#print axioms OR.MixedCorrelatedEvolutionary.bosMixedNE_apply_zero
#print axioms OR.MixedCorrelatedEvolutionary.bosMixedNE_apply_one
#print axioms OR.MixedCorrelatedEvolutionary.exercise_42_1_a
#print axioms OR.MixedCorrelatedEvolutionary.exercise_42_1_a_iff
#print axioms OR.MixedCorrelatedEvolutionary.induced_pure_of_everyTypeStrict
#print axioms OR.MixedCorrelatedEvolutionary.exercise_42_1_a_every_type
#print axioms OR.MixedCorrelatedEvolutionary.shiftedLaw
#print axioms OR.MixedCorrelatedEvolutionary.measurable_shift
#print axioms OR.MixedCorrelatedEvolutionary.shiftedLaw_Ici_zero
#print axioms OR.MixedCorrelatedEvolutionary.shiftedLaw_zero
#print axioms OR.MixedCorrelatedEvolutionary.isProbabilityMeasure_shiftedLaw
#print axioms OR.MixedCorrelatedEvolutionary.ae_mem_Icc_shiftedLaw
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_2_h
#print axioms OR.MixedCorrelatedEvolutionary.glMix
#print axioms OR.MixedCorrelatedEvolutionary.integral_glMix
#print axioms OR.MixedCorrelatedEvolutionary.glEmbed
#print axioms OR.MixedCorrelatedEvolutionary.continuous_glEmbed
#print axioms OR.MixedCorrelatedEvolutionary.glEmbed_injective
#print axioms OR.MixedCorrelatedEvolutionary.glEmbed_glMix
#print axioms OR.MixedCorrelatedEvolutionary.measPayoff_update_glMix
#print axioms OR.MixedCorrelatedEvolutionary.continuous_measPayoff
#print axioms OR.MixedCorrelatedEvolutionary.glicksberg_compact
#print axioms OR.MixedCorrelatedEvolutionary.claim_3_1_g
