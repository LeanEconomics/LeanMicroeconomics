/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.NashEquilibrium
import MWGSimultaneousMoveGames.Bayesian
import Mathlib.Probability.Distributions.Uniform

/-!
# Bayesian games

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.6.1 (pp. 24-27).

* **Bayesian games** (Definition 25.1): `BayesianGame ι Ω A T` with players `ι`, states `Ω`,
  actions `A i`, types (signals) `T i`, signal functions `τᵢ : Ω → Tᵢ`, priors `pᵢ` (probability
  mass functions, possibly different across players) with `pᵢ(τᵢ⁻¹(tᵢ)) > 0` for every type, and
  preference relations on lotteries over `A × Ω` (`PMF (Profile A × Ω)`). The structure does not
  require `N`, `Ω` or `Tᵢ` to be finite: later chapters (§3.2.4, the electronic mail game of
  §5.5) use infinitely many types. `definition_25_1` gives the printed (finite) definition.
* **Posteriors** (`claim_2_6_a`): `posterior G i tᵢ` is `pᵢ` conditioned on `τᵢ⁻¹(tᵢ)` (Mathlib's
  `PMF.filter`), with the book's formula `pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))`; full information gives point
  masses (`claim_2_6_b`); independent signals teach nothing about the others (`claim_2_6_c`;
  with a product measure over all players as printed, `claim_2_6_c_product`).
* **Agent form and Bayesian Nash equilibrium** (Definition 26.1): `agentForm G` is the strategic
  game `G*` with players `(i, tᵢ)` (`Σ i, T i`) and actions `Aᵢ`, in which `(i, tᵢ)` ranks profiles
  `a*` by the lottery `Lᵢ(a*, tᵢ)` (`lottery`, the image of the posterior under
  `ω ↦ ((a*(j, τⱼ(ω)))ⱼ, ω)`, with the explicit formula `lottery_apply`); a Nash equilibrium of
  `G` is a Nash equilibrium of `G*` (`BayesianGame.IsNashEquilibrium`, `definition_26_1`).
* **Expected payoffs**: `ofExpectedPayoff` (preferences represented by expected payoffs
  `uᵢ : A × Ω → ℝ`), the expected payoff of `Lᵢ(a*, tᵢ)` (`pmfExpectation_lottery`), and the
  bridge to MWG Section 8.E (`isNashEquilibrium_iff_isBNE`): with a common prior on type
  profiles `Ω = ×ᵢ Θᵢ` and `τᵢ(θ) = θᵢ`, O&R's Nash equilibria of the agent form are exactly MWG's
  Bayesian Nash equilibria (Definition 8.E.1), through MWG Proposition 8.E.1.

Departures (see `docs/corrections.md`): finiteness of `Ω` and `Tᵢ` is dropped from the structure;
the book does not require `Aᵢ ≠ ∅`, but the agent form is a strategic game in the sense of
Definition 11.1 only if every `Aᵢ` is nonempty (`agentForm_not_isStrategicGameData`).
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility Function
open scoped ENNReal

/-! ### Probability mass functions: images and expectations -/

/-- The image of a probability mass function under an injective map gives `f(a)` the
probability of `a`. -/
theorem pmf_map_apply_of_injective {X Y : Type*} {f : Y → X} (hf : Injective f) (p : PMF Y)
    (y : Y) : p.map f (f y) = p y := by
  classical
  rw [PMF.map_apply, tsum_eq_single y fun y' hy' => ?_]
  · simp
  · rw [ite_eq_right_iff]
    exact fun h => absurd (hf h).symm hy'

/-- The image of a probability mass function gives probability zero outside the range. -/
theorem pmf_map_apply_of_notMem_range {X Y : Type*} {f : Y → X} (p : PMF Y) {x : X}
    (hx : x ∉ Set.range f) : p.map f x = 0 := by
  classical
  rw [PMF.map_apply]
  exact ENNReal.tsum_eq_zero.mpr fun y => by
    rw [ite_eq_right_iff]
    exact fun h => absurd ⟨y, h.symm⟩ hx

/-- The expected value `∑ₓ p(x) u(x)` of `u` under a probability mass function (the sum is a
`tsum`: it is the usual expectation when it converges absolutely, e.g. for finite support). -/
noncomputable def pmfExpectation {X : Type*} (p : PMF X) (u : X → ℝ) : ℝ :=
  ∑' x, (p x).toReal * u x

/-- On a finite set, `pmfExpectation` is the expected utility of §1.4 (`expectedUtility`). -/
theorem pmfExpectation_eq_expectedUtility {X : Type*} [Fintype X] (p : PMF X) (u : X → ℝ) :
    pmfExpectation p u = expectedUtility p u :=
  tsum_fintype _

/-- The expectation of `u` under the image of `p` by an injective `f` is the expectation of
`u ∘ f` under `p`. -/
theorem pmfExpectation_map_of_injective {X Y : Type*} {f : Y → X} (hf : Injective f)
    (p : PMF Y) (u : X → ℝ) :
    pmfExpectation (p.map f) u = ∑' y, (p y).toReal * u (f y) := by
  unfold pmfExpectation
  rw [← hf.tsum_eq fun x hx => ?_]
  · simp only [pmf_map_apply_of_injective hf]
  · by_contra h
    exact hx (by simp only [pmf_map_apply_of_notMem_range p h, ENNReal.toReal_zero, zero_mul])

/-- The expectation of a constant is the constant. -/
theorem pmfExpectation_const {X : Type*} (p : PMF X) (c : ℝ) :
    pmfExpectation p (fun _ => c) = c := by
  unfold pmfExpectation
  rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq fun x => p.apply_ne_top x, p.tsum_coe,
    ENNReal.toReal_one, one_mul]

/-! ### Bayesian games (§2.6.1, pp. 24-25) -/

/-- **Definition 25.1** (O&R, p. 25). A *Bayesian game* `⟨N, Ω, (Aᵢ), (Tᵢ), (τᵢ), (pᵢ), (≿ᵢ)⟩`:
players `ι`, states `Ω`, and for each player `i` a set of actions `A i`, a set of signals
(types) `T i` with a signal function `τᵢ : Ω → Tᵢ`, a prior belief `pᵢ` on `Ω` (a probability
mass function) with `pᵢ(τᵢ⁻¹(tᵢ)) > 0` for all `tᵢ ∈ Tᵢ`, and a preference relation `≿ᵢ` on
the lotteries over `A × Ω`. Finiteness of `N`, `Ω` and `Tᵢ` is not required (see
`definition_25_1` for the printed definition). -/
structure BayesianGame (ι Ω : Type*) (A T : ι → Type*) where
  /-- The signal function `τᵢ : Ω → Tᵢ` of player `i`. -/
  signal : (i : ι) → Ω → T i
  /-- The prior belief `pᵢ` of player `i` about the state. -/
  prior : ι → PMF Ω
  /-- Every type has positive prior probability: `pᵢ(τᵢ⁻¹(tᵢ)) > 0`. -/
  prior_pos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t})
  /-- The preference relation `≿ᵢ` of player `i` over lotteries on `A × Ω`. -/
  pref : ι → PMF (Profile A × Ω) → PMF (Profile A × Ω) → Prop
  /-- Each `≿ᵢ` is a preference relation. -/
  isPreference : ∀ i, IsPreference (pref i)

variable {ι Ω : Type*} {A T : ι → Type*}

/-- The data of Definition 25.1 as printed: finitely many players and states, finite type sets,
priors `pᵢ` with `pᵢ(τᵢ⁻¹(tᵢ)) > 0` (as real probabilities, `pmfProb`), and preference relations
on lotteries over `A × Ω`. -/
def IsBayesianGameData (ι Ω : Type*) (A T : ι → Type*) (signal : (i : ι) → Ω → T i)
    (prior : ι → PMF Ω) (pref : ι → PMF (Profile A × Ω) → PMF (Profile A × Ω) → Prop) : Prop :=
  Finite ι ∧ Finite Ω ∧ (∀ i, Finite (T i)) ∧
    (∀ i (t : T i), 0 < pmfProb (prior i) (signal i ⁻¹' {t})) ∧ ∀ i, IsPreference (pref i)

/-- A positive real probability is a positive probability. -/
theorem pmfProb_pos_iff {X : Type*} (p : PMF X) (s : Set X) :
    0 < pmfProb p s ↔ 0 < p.toOuterMeasure s := by
  rw [pmfProb, ENNReal.toReal_pos_iff, and_iff_left_iff_imp]
  intro _
  rw [PMF.toOuterMeasure_apply, lt_top_iff_ne_top]
  exact p.tsum_coe_indicator_ne_top s

/-- **Definition 25.1** (O&R, p. 25). Data form a Bayesian game as printed iff the players,
states and types are finite and the data are those of a `BayesianGame`. -/
theorem definition_25_1 (signal : (i : ι) → Ω → T i) (prior : ι → PMF Ω)
    (pref : ι → PMF (Profile A × Ω) → PMF (Profile A × Ω) → Prop) :
    IsBayesianGameData ι Ω A T signal prior pref ↔
      Finite ι ∧ Finite Ω ∧ (∀ i, Finite (T i)) ∧
        ∃ G : BayesianGame ι Ω A T, G.signal = signal ∧ G.prior = prior ∧ G.pref = pref := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, ⟨signal, prior, fun i t => (pmfProb_pos_iff _ _).mp (h4 i t), pref, h5⟩,
      rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, G, rfl, rfl, rfl⟩
    exact ⟨h1, h2, h3, fun i t => (pmfProb_pos_iff _ _).mpr (G.prior_pos i t), G.isPreference⟩

namespace BayesianGame

variable (G : BayesianGame ι Ω A T)

/-- The prior probability `pᵢ(τᵢ⁻¹(tᵢ))` that player `i` receives the signal `tᵢ`. -/
noncomputable def typeProb (i : ι) (t : T i) : ℝ≥0∞ :=
  (G.prior i).toOuterMeasure (G.signal i ⁻¹' {t})

theorem typeProb_ne_zero (i : ι) (t : T i) : G.typeProb i t ≠ 0 :=
  (G.prior_pos i t).ne'

theorem typeProb_ne_top (i : ι) (t : T i) : G.typeProb i t ≠ ⊤ := by
  rw [typeProb, PMF.toOuterMeasure_apply]
  exact (G.prior i).tsum_coe_indicator_ne_top _

/-- Some state in `τᵢ⁻¹(tᵢ)` has positive prior probability. -/
theorem exists_mem_support (i : ι) (t : T i) :
    ∃ ω ∈ G.signal i ⁻¹' {t}, ω ∈ (G.prior i).support := by
  have h := G.typeProb_ne_zero i t
  rw [typeProb, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff] at h
  obtain ⟨ω, h1, h2⟩ := h
  exact ⟨ω, h2, h1⟩

/-- Positivity makes every signal function onto: `Tᵢ` is the set of possible values of `τᵢ`. -/
theorem signal_surjective (i : ι) : Surjective (G.signal i) := fun t =>
  let ⟨ω, h, _⟩ := G.exists_mem_support i t
  ⟨ω, h⟩

include G in
/-- There is a state (a prior is a probability mass function). -/
theorem nonempty_state (i : ι) : Nonempty Ω :=
  ⟨(G.prior i).support_nonempty.some⟩

/-- **Claim** (O&R, §2.6.1, pp. 24-25). Player `i`'s *posterior belief* after the signal `tᵢ`:
the prior `pᵢ` conditioned on `τᵢ⁻¹(tᵢ)`. -/
noncomputable def posterior (i : ι) (t : T i) : PMF Ω :=
  (G.prior i).filter (G.signal i ⁻¹' {t}) (G.exists_mem_support i t)

/-- The posterior of `tᵢ` assigns `pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))` to `ω ∈ τᵢ⁻¹(tᵢ)`. -/
theorem posterior_apply_of_eq {i : ι} {t : T i} {ω : Ω} (h : G.signal i ω = t) :
    G.posterior i t ω = G.prior i ω / G.typeProb i t := by
  rw [posterior, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
    Set.indicator_of_mem (show ω ∈ G.signal i ⁻¹' {t} from h), div_eq_mul_inv]
  rfl

/-- The posterior of `tᵢ` assigns zero to every state outside `τᵢ⁻¹(tᵢ)`. -/
theorem posterior_apply_of_ne {i : ι} {t : T i} {ω : Ω} (h : G.signal i ω ≠ t) :
    G.posterior i t ω = 0 :=
  PMF.filter_apply_eq_zero_of_notMem _ h

open Classical in
/-- The posterior assigns `pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))` to `ω ∈ τᵢ⁻¹(tᵢ)` and zero to other states. -/
theorem posterior_apply (i : ι) (t : T i) (ω : Ω) :
    G.posterior i t ω = if G.signal i ω = t then G.prior i ω / G.typeProb i t else 0 := by
  by_cases h : G.signal i ω = t
  · simp only [h, ↓reduceIte, G.posterior_apply_of_eq h]
  · simp only [h, ↓reduceIte, G.posterior_apply_of_ne h]

open Classical in
/-- **Claim** (O&R, §2.6.1, pp. 24-25). The posterior of type `tᵢ` assigns
`pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))` to each `ω ∈ τᵢ⁻¹(tᵢ)` and zero to every other state; it is a probability
measure on `Ω` concentrated on `τᵢ⁻¹(tᵢ)`; and `Tᵢ` is the set of all values of `τᵢ`. -/
theorem claim_2_6_a (i : ι) (t : T i) :
    (∀ ω, G.posterior i t ω = if G.signal i ω = t then G.prior i ω / G.typeProb i t else 0) ∧
      (G.posterior i t).support ⊆ G.signal i ⁻¹' {t} ∧ ∑' ω, G.posterior i t ω = 1 ∧
      (G.posterior i t).toOuterMeasure (G.signal i ⁻¹' {t}) = 1 ∧
      Set.range (G.signal i) = Set.univ := by
  have hsupp : (G.posterior i t).support ⊆ G.signal i ⁻¹' {t} := by
    rw [posterior, PMF.support_filter]
    exact Set.inter_subset_left
  exact ⟨G.posterior_apply i t, hsupp, PMF.tsum_coe _,
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr hsupp,
    Set.range_eq_univ.mpr (G.signal_surjective i)⟩

/-- **Claim** (O&R, §2.6.1, p. 25). Full information: if `τᵢ` is one-to-one (e.g.
`τᵢ(ω) = ω`), the posterior of the type `τᵢ(ω)` is the point mass at `ω`. -/
theorem claim_2_6_b (i : ι) (hinj : Injective (G.signal i)) (ω : Ω) :
    G.posterior i (G.signal i ω) = PMF.pure ω := by
  have hpre : G.signal i ⁻¹' {G.signal i ω} = {ω} := Set.ext fun _ => hinj.eq_iff
  have htype : G.typeProb i (G.signal i ω) = G.prior i ω := by
    rw [typeProb, hpre, PMF.toOuterMeasure_apply_singleton]
  ext ω'
  rw [PMF.pure_apply]
  by_cases h : ω' = ω
  · subst h
    rw [G.posterior_apply_of_eq rfl, htype]
    simp only [↓reduceIte]
    rw [ENNReal.div_self (htype ▸ G.typeProb_ne_zero i _) (PMF.apply_ne_top _ _)]
  · rw [G.posterior_apply_of_ne (hinj.ne h)]
    simp only [h, ↓reduceIte]

open Classical in
/-- The independent product: `t ∼ ν` and `b ∼ ρ` independently give the state
`ω = (b, t)` (`combine b t`) of the profile space `Ω = ×ⱼ Tⱼ`. -/
theorem pmf_map_combine_apply [DecidableEq ι] {i : ι} (ρ : PMF (OthersProfile T i)) (t : T i)
    (ω : Profile T) :
    ρ.map (fun b => combine b t) ω = if ω i = t then ρ (others ω i) else 0 := by
  have hinj : Injective fun b : OthersProfile T i => combine b t := fun b b' h => by
    rw [← others_combine b t, ← others_combine b' t]
    exact congrArg (others · i) h
  by_cases h : ω i = t
  · simp only [h, ↓reduceIte]
    have hω : ω = combine (others ω i) t := by
      rw [← h, combine_others_self]
    rw [hω, pmf_map_apply_of_injective hinj, others_combine]
  · simp only [h, ↓reduceIte]
    exact pmf_map_apply_of_notMem_range ρ fun ⟨b, hb⟩ => h (hb ▸ combine_self b t)

/-- **Claim** (O&R, §2.6.1, p. 25). Independent signals: let `Ω = ×ⱼ Tⱼ` with `τᵢ(ω) = ωᵢ`, and
let `pᵢ` be the product of a distribution `ν` of `ωᵢ` and a distribution `ρ` of `ω₋ᵢ` (a product
measure over all players is of this form). Then the posterior of every type `tᵢ` is
`δ_{tᵢ} ⊗ ρ`, and its marginal on the others' signals is `ρ`, the prior marginal: player `i`
learns nothing from his signal about the other players' information. -/
theorem claim_2_6_c [DecidableEq ι] (G : BayesianGame ι (Profile T) A T) (i : ι)
    (hsig : ∀ ω, G.signal i ω = ω i) (ν : PMF (T i)) (ρ : PMF (OthersProfile T i))
    (hp : G.prior i = ν.bind fun t => ρ.map fun b => combine b t) (t : T i) :
    G.posterior i t = ρ.map (fun b => combine b t) ∧
      (G.posterior i t).map (fun ω => others ω i) = ρ ∧
      (G.prior i).map (fun ω => others ω i) = ρ := by
  have hs : G.signal i = fun ω => ω i := funext hsig
  -- the prior of a state
  have hprior : ∀ ω, G.prior i ω = ν (ω i) * ρ (others ω i) := by
    intro ω
    rw [hp, PMF.bind_apply, tsum_eq_single (ω i) fun t' ht' => ?_]
    · rw [pmf_map_combine_apply]
      simp
    · rw [pmf_map_combine_apply]
      simp [Ne.symm ht']
  -- the prior marginal of `ωᵢ` is `ν`
  have hmarg : (G.prior i).map (fun ω => ω i) = ν := by
    rw [hp, PMF.map_bind]
    have : ∀ t', (ρ.map fun b => combine b t').map (fun ω => ω i) = PMF.pure t' := by
      intro t'
      rw [PMF.map_comp]
      have hc : ((fun ω : Profile T => ω i) ∘ fun b => combine b t') = Function.const _ t' :=
        funext fun b => combine_self b t'
      rw [hc, PMF.map_const]
    simp only [this]
    exact PMF.bind_pure ν
  have htype : G.typeProb i t = ν t := by
    rw [typeProb, hs, ← PMF.toOuterMeasure_map_apply, hmarg, PMF.toOuterMeasure_apply_singleton]
  have hpost : G.posterior i t = ρ.map (fun b => combine b t) := by
    ext ω
    rw [posterior_apply, pmf_map_combine_apply, hs]
    by_cases h : ω i = t
    · simp only [h, ↓reduceIte]
      rw [hprior, htype, h, mul_comm, mul_div_assoc,
        ENNReal.div_self (htype ▸ G.typeProb_ne_zero i t) (PMF.apply_ne_top _ _), mul_one]
    · simp only [h, ↓reduceIte]
  have hothers : ∀ t', (ρ.map fun b => combine b t').map (fun ω => others ω i) = ρ := by
    intro t'
    rw [PMF.map_comp]
    have hc : ((fun ω : Profile T => others ω i) ∘ fun b => combine b t') = id :=
      funext fun b => others_combine b t'
    rw [hc, PMF.map_id]
  refine ⟨hpost, hpost ▸ hothers t, ?_⟩
  rw [hp, PMF.map_bind]
  simp only [hothers]
  exact PMF.bind_const ν ρ

open Classical in
/-- **Claim** (O&R, §2.6.1, p. 25), as printed: `Ω = ×ⱼ Tⱼ`, `τᵢ(ω) = ωᵢ`, and `pᵢ` is a product
measure over all players, `pᵢ(ω) = ∏ⱼ μⱼ(ωⱼ)` (finitely many players). Then the posterior of
every type `tᵢ` is `δ_{tᵢ} ⊗ ρ` with `ρ` the prior marginal of `ω₋ᵢ`, and the posterior marginal
on the others' signals is that prior marginal: player `i` learns nothing from his signal about
the other players' information. Obtained from `claim_2_6_c`. -/
theorem claim_2_6_c_product [DecidableEq ι] [Fintype ι] (G : BayesianGame ι (Profile T) A T)
    (i : ι) (hsig : ∀ ω, G.signal i ω = ω i) (μ : ∀ j, PMF (T j))
    (hprod : ∀ ω, G.prior i ω = ∏ j, μ j (ω j)) (t : T i) :
    G.posterior i t = ((G.prior i).map fun ω => others ω i).map (fun b => combine b t) ∧
      (G.posterior i t).map (fun ω => others ω i) =
        (G.prior i).map (fun ω => others ω i) := by
  set ρ := (G.prior i).map fun ω => others ω i with hρ
  -- the product over the players other than `i`
  have hQconst : ∀ (b : OthersProfile T i) (s s' : T i),
      ∏ j ∈ Finset.univ.erase i, μ j (combine b s j) =
        ∏ j ∈ Finset.univ.erase i, μ j (combine b s' j) := fun b s s' =>
    Finset.prod_congr rfl fun j hj => by
      rw [combine_of_ne b s (Finset.ne_of_mem_erase hj),
        combine_of_ne b s' (Finset.ne_of_mem_erase hj)]
  have hpriorQ : ∀ (b : OthersProfile T i) (s : T i),
      G.prior i (combine b s) = μ i s * ∏ j ∈ Finset.univ.erase i, μ j (combine b s j) := by
    intro b s
    rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), combine_self]
  -- the prior marginal of `ω₋ᵢ` is the product over the others
  have hρQ : ∀ (b : OthersProfile T i) (s : T i),
      ρ b = ∏ j ∈ Finset.univ.erase i, μ j (combine b s j) := by
    intro b s
    have hinj : Injective fun s' : T i => combine b s' := fun s₁ s₂ h => by
      simpa using congrFun h i
    rw [hρ, PMF.map_apply, ← hinj.tsum_eq ?_]
    · have hsum : ∀ s', μ i s' * ∏ j ∈ Finset.univ.erase i, μ j (combine b s' j) =
          μ i s' * ∏ j ∈ Finset.univ.erase i, μ j (combine b s j) := fun s' => by
        rw [hQconst b s' s]
      simp only [others_combine, ↓reduceIte, hpriorQ]
      rw [tsum_congr hsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · intro ω hω
      have hb : b = others ω i := by
        by_contra hne
        exact hω (by simp [hne])
      exact ⟨ω i, by simp only [hb, combine_others_self]⟩
  have hp : G.prior i = (μ i).bind fun s => ρ.map fun b => combine b s := by
    ext ω
    rw [PMF.bind_apply, tsum_eq_single (ω i) fun s hs => ?_]
    · simp only [pmf_map_combine_apply, ↓reduceIte]
      rw [hρQ _ (ω i), ← hpriorQ, combine_others_self]
    · simp only [pmf_map_combine_apply, Ne.symm hs, ↓reduceIte, mul_zero]
  obtain ⟨h1, h2, -⟩ := G.claim_2_6_c i hsig (μ i) ρ hp t
  exact ⟨h1, h2⟩

/-! ### The agent form and Bayesian Nash equilibrium (§2.6.1, pp. 26-27) -/

/-- The action profile `(a*(j, τⱼ(ω)))_{j ∈ N}` played in state `ω` when each type `(j, tⱼ)`
of the agent form plays `a*(j, tⱼ)`. -/
def outcome (a : (k : Σ i, T i) → A k.1) (ω : Ω) : Profile A := fun j => a ⟨j, G.signal j ω⟩

/-- **Definition 26.1** (O&R, p. 26). The lottery `Lᵢ(a*, tᵢ)` over `A × Ω`: the image of the
posterior of type `tᵢ` under `ω ↦ ((a*(j, τⱼ(ω)))_{j ∈ N}, ω)`. -/
noncomputable def lottery (i : ι) (a : (k : Σ i, T i) → A k.1) (t : T i) :
    PMF (Profile A × Ω) :=
  (G.posterior i t).map fun ω => (G.outcome a ω, ω)

open Classical in
/-- **Definition 26.1** (O&R, p. 26). `Lᵢ(a*, tᵢ)` assigns probability `pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))` to
`((a*(j, τⱼ(ω)))_{j ∈ N}, ω)` if `ω ∈ τᵢ⁻¹(tᵢ)`, and zero to every other pair. -/
theorem lottery_apply (i : ι) (a : (k : Σ i, T i) → A k.1) (t : T i) (c : Profile A)
    (ω : Ω) :
    G.lottery i a t (c, ω) =
      if G.signal i ω = t ∧ c = G.outcome a ω then G.prior i ω / G.typeProb i t else 0 := by
  have hinj : Injective fun ω => (G.outcome a ω, ω) := fun ω ω' h => congrArg Prod.snd h
  by_cases hc : c = G.outcome a ω
  · subst hc
    rw [lottery, pmf_map_apply_of_injective hinj, posterior_apply]
    simp
  · have hnot : (c, ω) ∉ Set.range fun ω => (G.outcome a ω, ω) := by
      rintro ⟨ω', h⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      simp only at h1 h2
      subst h2
      exact hc h1.symm
    rw [lottery, pmf_map_apply_of_notMem_range _ hnot]
    simp [hc]

/-- **Definition 26.1** (O&R, p. 26). The *agent form* `G*` of a Bayesian game: its players are
the pairs `(i, tᵢ)`, player `(i, tᵢ)` has the actions `Aᵢ`, and `a* ≿*_{(i, tᵢ)} b*` iff
`Lᵢ(a*, tᵢ) ≿ᵢ Lᵢ(b*, tᵢ)`. -/
noncomputable def agentForm : StrategicGame (Σ i, T i) fun k => A k.1 where
  pref k := consequencePref (fun a => G.lottery k.1 a k.2) (G.pref k.1)
  isPreference k := (claim_2_1_b _ (G.isPreference k.1)).1

/-- **Definition 26.1** (O&R, p. 26). A *Nash equilibrium of a Bayesian game* is a Nash
equilibrium (Definition 14.1) of its agent form `G*`. -/
def IsNashEquilibrium (a : (k : Σ i, T i) → A k.1) : Prop :=
  G.agentForm.IsNashEquilibrium a

/-- **Definition 26.1** (O&R, p. 26), unfolded: `a*` is a Nash equilibrium iff for every type
`(i, tᵢ)` and every profile `b*` that differs from `a*` only in the action of `(i, tᵢ)`,
`Lᵢ(a*, tᵢ) ≿ᵢ Lᵢ(b*, tᵢ)`. -/
theorem definition_26_1 (a : (k : Σ i, T i) → A k.1) :
    G.IsNashEquilibrium a ↔ ∀ (i : ι) (t : T i) (b : (k : Σ i, T i) → A k.1),
      (∀ k, k ≠ ⟨i, t⟩ → b k = a k) → G.pref i (G.lottery i a t) (G.lottery i b t) := by
  unfold IsNashEquilibrium StrategicGame.IsNashEquilibrium
  rw [Sigma.forall]
  simp only [others_eq_others_iff]
  rfl

open Classical in
/-- **Claim** (O&R, §2.6.1, p. 26). The agent form: the preference of player `(i, tᵢ)` compares
the lotteries `Lᵢ(·, tᵢ)`; the action profiles of `G*` are the elements of
`×_{j ∈ N} (×_{tⱼ ∈ Tⱼ} Aⱼ)`, i.e. profiles of type-contingent actions; and `Lᵢ(a*, tᵢ)` is given
by the formula of Definition 26.1. -/
theorem claim_2_6_d :
    (∀ (k : Σ i, T i) (a b : (k : Σ i, T i) → A k.1),
      G.agentForm.pref k a b ↔ G.pref k.1 (G.lottery k.1 a k.2) (G.lottery k.1 b k.2)) ∧
    Nonempty (((k : Σ i, T i) → A k.1) ≃ ((j : ι) → T j → A j)) ∧
    ∀ i (a : (k : Σ i, T i) → A k.1) (t : T i) c ω, G.lottery i a t (c, ω) =
      if G.signal i ω = t ∧ c = G.outcome a ω then G.prior i ω / G.typeProb i t else 0 :=
  ⟨fun _ _ _ => Iff.rfl, ⟨Equiv.piCurry fun j _ => A j⟩, G.lottery_apply⟩

/-- With finitely many players and types and nonempty action sets, the agent form is a strategic
game as printed in Definition 11.1. -/
theorem agentForm_isStrategicGameData [Finite ι] [∀ i, Finite (T i)] [∀ i, Nonempty (A i)] :
    IsStrategicGameData (Σ i, T i) (fun k => A k.1) G.agentForm.pref :=
  (definition_11_1 _).mpr ⟨inferInstance, fun _ => inferInstance, _, rfl⟩

/-- Definition 25.1 does not require `Aᵢ ≠ ∅`; but if some `Aᵢ` is empty, the agent form `G*`
has a player `(i, tᵢ)` with no action, so it is not a strategic game as printed in
Definition 11.1. -/
theorem agentForm_not_isStrategicGameData (i : ι) [IsEmpty (A i)] :
    ¬IsStrategicGameData (Σ i, T i) (fun k => A k.1) G.agentForm.pref := by
  rintro ⟨-, hne, -⟩
  obtain ⟨ω⟩ := G.nonempty_state i
  exact isEmptyElim (hne ⟨i, G.signal i ω⟩).some

/-! ### Expected payoffs -/

/-- The expected payoff of the lottery `Lᵢ(a*, tᵢ)`: the posterior expectation of
`u((a*(j, τⱼ(ω)))ⱼ, ω)`. -/
theorem pmfExpectation_lottery (i : ι) (a : (k : Σ i, T i) → A k.1) (t : T i)
    (u : Profile A × Ω → ℝ) :
    pmfExpectation (G.lottery i a t) u =
      ∑' ω, (G.posterior i t ω).toReal * u (G.outcome a ω, ω) :=
  pmfExpectation_map_of_injective (fun _ _ h => congrArg Prod.snd h) _ u

/-- If player `i`'s payoff depends only on his own action, `vᵢ(aᵢ)`, the expected payoff of
`Lᵢ(a*, tᵢ)` is `vᵢ(a*(i, tᵢ))`. -/
theorem pmfExpectation_lottery_own (i : ι) (v : A i → ℝ) (a : (k : Σ i, T i) → A k.1)
    (t : T i) : pmfExpectation (G.lottery i a t) (fun x => v (x.1 i)) = v (a ⟨i, t⟩) := by
  rw [pmfExpectation_lottery]
  have h : ∀ ω, (G.posterior i t ω).toReal * v (G.outcome a ω i) =
      (G.posterior i t ω).toReal * v (a ⟨i, t⟩) := by
    intro ω
    by_cases hω : G.signal i ω = t
    · simp only [outcome]
      rw [hω]
    · rw [G.posterior_apply_of_ne hω, ENNReal.toReal_zero, zero_mul, zero_mul]
  simp only [h]
  exact pmfExpectation_const _ _

end BayesianGame

/-- The Bayesian game whose preferences are represented by expected payoffs: `L ≿ᵢ L'` iff
`E_L[uᵢ] ≥ E_{L'}[uᵢ]`, for payoff functions `uᵢ : A × Ω → ℝ`. -/
noncomputable def BayesianGame.ofExpectedPayoff (signal : (i : ι) → Ω → T i)
    (prior : ι → PMF Ω) (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (u : ι → Profile A × Ω → ℝ) : BayesianGame ι Ω A T where
  signal := signal
  prior := prior
  prior_pos := hpos
  pref i := UtilityPref fun p => pmfExpectation p (u i)
  isPreference _ := (claim_1_4_b _).1

/-- In a Bayesian game in which each player's payoff `vᵢ(aᵢ)` depends only on his own action,
`a*` is a Nash equilibrium iff every type `(i, tᵢ)` chooses a maximizer of `vᵢ`. -/
theorem BayesianGame.isNashEquilibrium_ofExpectedPayoff_own (signal : (i : ι) → Ω → T i)
    (prior : ι → PMF Ω) (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (v : ∀ i, A i → ℝ) (a : (k : Σ i, T i) → A k.1) :
    (ofExpectedPayoff signal prior hpos fun i x => v i (x.1 i)).IsNashEquilibrium a ↔
      ∀ i (t : T i) (x : A i), v i x ≤ v i (a ⟨i, t⟩) := by
  classical
  rw [definition_26_1]
  simp only [ofExpectedPayoff, UtilityPref]
  constructor
  · intro h i t x
    have := h i t (update a ⟨i, t⟩ x) fun k hk => update_of_ne hk _ _
    rwa [BayesianGame.pmfExpectation_lottery_own, BayesianGame.pmfExpectation_lottery_own,
      update_self] at this
  · intro h i t b _
    rw [BayesianGame.pmfExpectation_lottery_own, BayesianGame.pmfExpectation_lottery_own]
    exact h i t _

/-- A concrete Bayesian game: each player observes only his own fair coin (`Ω = ι → Bool`,
uniform common prior, `τᵢ(ω) = ωᵢ`), chooses `true` or `false`, and gets `1` from `true`. -/
noncomputable def coinGame (ι : Type*) [Fintype ι] [DecidableEq ι] :
    BayesianGame ι (ι → Bool) (fun _ => Bool) (fun _ => Bool) :=
  BayesianGame.ofExpectedPayoff (fun i ω => ω i) (fun _ => PMF.uniformOfFintype _)
    (fun i t => by
      rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff,
        PMF.support_uniformOfFintype, top_disjoint]
      intro h
      have hmem : (fun _ => t) ∈ (fun ω : ι → Bool => ω i) ⁻¹' {t} := rfl
      rw [h] at hmem
      exact hmem)
    fun i x => if x.1 i then 1 else 0

/-- An instance of Definition 26.1: in `coinGame`, the unique Nash equilibrium is that every
type of every player chooses `true`. -/
theorem coinGame_isNashEquilibrium_iff (ι : Type*) [Fintype ι] [DecidableEq ι]
    (a : (k : Σ _ : ι, Bool) → Bool) :
    (coinGame ι).IsNashEquilibrium a ↔ a = fun _ => true := by
  rw [coinGame, BayesianGame.isNashEquilibrium_ofExpectedPayoff_own _ _ _
    (fun _ (b : Bool) => if b then (1 : ℝ) else 0)]
  constructor
  · intro h
    funext k
    have := h k.1 k.2 true
    revert this
    cases a k <;> simp
  · rintro rfl i t x
    cases x <;> simp

/-! ### Bridge to MWG Section 8.E (common prior, types as states) -/

/-- Bridge to MWG Definition 8.E.1. Take finitely many players with finite type sets `Θᵢ`, the
states `Ω = ×ᵢ Θᵢ` (type profiles), signals `τᵢ(θ) = θᵢ`, a common prior `F` giving every type
positive probability, and preferences given by expected payoffs `uᵢ(a, θ)`. Then O&R's Nash
equilibria of the Bayesian game (Definition 26.1) are exactly MWG's (pure strategy) Bayesian
Nash equilibria of `[I, {Sᵢ}, {uᵢ}, Θ, F]`, the profile `a*` of the agent form being the profile
of decision rules `sᵢ(θᵢ) = a*(i, θᵢ)`. The proof goes through MWG Proposition 8.E.1. -/
theorem BayesianGame.isNashEquilibrium_iff_isBNE [Fintype ι] [DecidableEq ι] {S Θ : ι → Type*}
    [∀ i, Fintype (Θ i)] (F : PMF ((i : ι) → Θ i))
    (hpos : ∀ i (t : Θ i), 0 < F.toOuterMeasure ((fun θ => θ i) ⁻¹' {t}))
    (u : ι → ((i : ι) → S i) → ((i : ι) → Θ i) → ℝ) (a : (k : Σ i, Θ i) → S k.1) :
    (ofExpectedPayoff (A := S) (fun i θ => θ i) (fun _ => F) hpos
        fun i y => u i y.1 y.2).IsNashEquilibrium a ↔
      MWG.SimultaneousMoveGames.BayesianGame.IsBNE ⟨fun θ => (F θ).toReal, u⟩
        fun i t => a ⟨i, t⟩ := by
  classical
  set G := ofExpectedPayoff (A := S) (fun i θ => θ i) (fun _ => F) hpos
    fun i y => u i y.1 y.2 with hG
  set M : MWG.SimultaneousMoveGames.BayesianGame ι S Θ := ⟨fun θ => (F θ).toReal, u⟩ with hM
  have hprior : M.IsPrior := by
    refine ⟨fun θ => ENNReal.toReal_nonneg, ?_⟩
    have h1 := F.tsum_coe
    rw [tsum_fintype] at h1
    rw [hM, ← ENNReal.toReal_sum fun θ _ => F.apply_ne_top θ, h1, ENNReal.toReal_one]
  -- the probability of a type
  have htp : ∀ i (t : Θ i), (G.typeProb i t).toReal = M.typeProb i t := by
    intro i t
    rw [BayesianGame.typeProb, PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum fun θ _ => by
        by_cases h : θ i = t
        · rw [Set.indicator_of_mem (show θ ∈ G.signal i ⁻¹' {t} from h)]
          exact F.apply_ne_top θ
        · rw [Set.indicator_of_notMem (show θ ∉ G.signal i ⁻¹' {t} from h)]
          exact ENNReal.zero_ne_top,
      MWG.SimultaneousMoveGames.BayesianGame.typeProb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases h : θ i = t
    · rw [Set.indicator_of_mem (show θ ∈ G.signal i ⁻¹' {t} from h)]
      simp only [h, ↓reduceIte, hM, hG, ofExpectedPayoff]
    · rw [Set.indicator_of_notMem (show θ ∉ G.signal i ⁻¹' {t} from h)]
      simp only [h, ↓reduceIte, ENNReal.toReal_zero]
  -- the expected payoff of a type's lottery is MWG's conditional expected payoff (8.E.2)
  have key : ∀ i (t : Θ i) (x : S i),
      pmfExpectation (G.lottery i (update a ⟨i, t⟩ x) t) (fun y => u i y.1 y.2) =
        M.condPayoff (fun i t => a ⟨i, t⟩) i t x := by
    intro i t x
    rw [BayesianGame.pmfExpectation_lottery, tsum_fintype,
      MWG.SimultaneousMoveGames.BayesianGame.condPayoff,
      MWG.SimultaneousMoveGames.BayesianGame.typeGain, ← htp, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω i = t
    · have hout : G.outcome (update a ⟨i, t⟩ x) ω =
          update (MWG.SimultaneousMoveGames.BayesianGame.play (fun i t => a ⟨i, t⟩) ω) i x := by
        funext j
        by_cases hj : j = i
        · subst hj
          change update a ⟨j, t⟩ x ⟨j, ω j⟩ = update _ j x j
          rw [update_self]
          rw [h, update_self]
        · have hne : (⟨j, ω j⟩ : Σ i, Θ i) ≠ ⟨i, t⟩ := fun e => hj (congrArg Sigma.fst e)
          change update a ⟨i, t⟩ x ⟨j, ω j⟩ = _
          rw [update_of_ne hne, update_of_ne hj]
          rfl
      rw [G.posterior_apply_of_eq (show G.signal i ω = t from h), hout, ENNReal.toReal_div]
      simp only [h, ↓reduceIte, hM, hG, ofExpectedPayoff]
      ring
    · rw [G.posterior_apply_of_ne (show G.signal i ω ≠ t from h)]
      simp only [h, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
  have hself : ∀ i (t : Θ i),
      pmfExpectation (G.lottery i a t) (fun y => u i y.1 y.2) =
        M.condPayoff (fun i t => a ⟨i, t⟩) i t (a ⟨i, t⟩) := by
    intro i t
    rw [← key, update_eq_self]
  rw [MWG.SimultaneousMoveGames.BayesianGame.proposition_8_E_1 M hprior,
    BayesianGame.IsNashEquilibrium, StrategicGame.isNashEquilibrium_iff_update, Sigma.forall]
  refine forall_congr' fun i => forall_congr' fun t => ?_
  have hpos' : 0 < M.typeProb i t := by
    rw [← htp]
    exact ENNReal.toReal_pos (G.typeProb_ne_zero i t) (G.typeProb_ne_top i t)
  simp only [hpos', true_implies]
  refine forall_congr' fun x => ?_
  rw [← key, ← hself]
  rfl

end OR.StrategicGames
