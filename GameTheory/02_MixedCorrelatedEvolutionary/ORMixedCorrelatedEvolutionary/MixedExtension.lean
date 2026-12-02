/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.StrictlyCompetitive
import ORStrategicGames.Existence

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
