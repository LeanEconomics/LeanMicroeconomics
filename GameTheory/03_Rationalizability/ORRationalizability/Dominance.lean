/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRationalizability.Rationalizable
import MWGSimultaneousMoveGames.Dominance

/-!
# Never-best responses and dominated actions

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.2.1 (pp. 59-60) and the
opening of §4.3 (p. 62).

* **Mixed strategies.** A mixed strategy of player `i` is a probability mass function
  `αᵢ : PMF (A i)` (the same class as the beliefs of `ORRationalizability.Rationalizable`), and
  `mixedValue N i αᵢ a₋ᵢ = Uᵢ(a₋ᵢ, αᵢ) = ∑' xᵢ, αᵢ(xᵢ) uᵢ(a₋ᵢ, xᵢ)`. For a finite action set
  these are all mixed strategies (`pmfToVec`, `vecToPMF` translate to MWG's probability
  vectors).
* **Definition 59.1.** `IsNeverBestResponse N i xᵢ`: `xᵢ` is a best response to no belief
  (`definition_59_1`). Never-best responses are not rationalizable (`claim_4_2_b`); `xᵢ` is a
  never-best response iff against every belief some action is strictly better
  (`claim_4_2_c`).
* **Definition 59.2.** `IsStrictlyDominated N i xᵢ`: some mixed strategy is strictly better
  than `xᵢ` against every `a₋ᵢ` (`definition_59_2`); for finite games it is MWG's
  `MixedStrictlyDominated N i (pureMixed xᵢ)` (`isStrictlyDominated_iff_mixedStrictlyDominated`).
* **Lemma 60.1** (`lemma_60_1`): in a finite game an action is a never-best response iff it is
  strictly dominated, through MWG's `correlated_iff_not_dominated` (Gordan's alternative). The
  direction "strictly dominated ⇒ never-best response" holds in every game with bounded
  payoffs (`isNeverBestResponse_of_isStrictlyDominated`), hence strictly dominated actions are
  not rationalizable (`not_isRationalizable_of_isStrictlyDominated`).
* **Definition 62.1.** `IsWeaklyDominated N i xᵢ` (`definition_62_1`), MWG's
  `MixedWeaklyDominated` for finite games (`isWeaklyDominated_iff_mixedWeaklyDominated`). An
  action weakly dominated by another action is weakly dominated (`claim_4_3_a`, with the bridge
  `exists_isWeaklyDominatedBy_iff_weaklyDominated` to MWG's pure `WeaklyDominated`); an action
  that is weakly but not strictly dominated is a best response to some belief (`claim_4_3_b`).
* **Dominance within a subgame.** For iterated elimination (§4.2.2, §4.3) the relative notions
  `IsStrictlyDominatedIn N X i xᵢ` and `IsWeaklyDominatedIn N X i xᵢ` (dominators supported on
  `Xᵢ`, compared against every `a₋ᵢ ∈ X₋ᵢ`) reduce to the absolute ones for `X = A`
  (`isStrictlyDominatedIn_univ`, `isWeaklyDominatedIn_univ`); `IsBRToBeliefIn` is a best
  response among the actions of `Xᵢ`. Through the restricted game `restrictGame N X` on the
  subtypes `Xⱼ` (beliefs and mixed strategies transferred by `pmfComap` and `PMF.map`),
  Lemma 60.1 holds in every subgame of a finite game (`lemma_60_1_in`).

Departures. As for beliefs, mixed strategies are probability mass functions (countable
support); on an infinite action set with unbounded payoffs a non-summable series has Lean's
value `0`, so results about infinite games assume bounded payoffs. The book's proof of
Lemma 60.1 (an auxiliary strictly competitive game on `Aᵢ \ {a*ᵢ}`) breaks down when
`|Aᵢ| = 1`; the lemma itself holds, and our proof does not split cases.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Mixed strategies against the other players' actions (p. 59) -/

/-- **Definition 59.2** (O&R, p. 59), the payoff `Uᵢ(a₋ᵢ, αᵢ)` of player `i` from the mixed
strategy `αᵢ` when the other players' vector of actions is `a₋ᵢ`:
`∑' xᵢ, αᵢ(xᵢ) uᵢ(a₋ᵢ, xᵢ)`. -/
noncomputable def mixedValue [DecidableEq ι] (N : NormalForm ι A) (i : ι) (α : PMF (A i))
    (b : OthersProfile A i) : ℝ :=
  ∑' y, (α y).toReal * N.payoff i (combine b y)

/-- The payoff of a degenerate mixed strategy is the payoff of its action. -/
theorem mixedValue_pure [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i)
    (b : OthersProfile A i) : mixedValue N i (PMF.pure x) b = N.payoff i (combine b x) := by
  unfold mixedValue
  rw [tsum_eq_single x fun y hy => by simp [PMF.pure_apply, hy]]
  simp

/-- On a finite action set the payoff of a mixed strategy is a finite sum. -/
theorem mixedValue_eq_sum [DecidableEq ι] (N : NormalForm ι A) (i : ι) [Fintype (A i)]
    (α : PMF (A i)) (b : OthersProfile A i) :
    mixedValue N i α b = ∑ y, (α y).toReal * N.payoff i (combine b y) :=
  tsum_fintype _

/-- The probability vector of a mixed strategy (MWG's representation). -/
noncomputable def pmfToVec {T : Type*} (α : PMF T) : T → ℝ := fun y => (α y).toReal

/-- On a finite set the probability vector of a probability mass function is an MWG mixed
strategy. -/
theorem isMixedStrategy_pmfToVec {T : Type*} [Fintype T] (α : PMF T) :
    IsMixedStrategy (pmfToVec α) := by
  refine ⟨fun y => ENNReal.toReal_nonneg, ?_⟩
  have h1 := α.tsum_coe
  rw [tsum_fintype] at h1
  simp only [pmfToVec]
  rw [← ENNReal.toReal_sum fun y _ => α.apply_ne_top y, h1, ENNReal.toReal_one]

/-- An MWG mixed strategy (a probability vector on a finite set) as a probability mass
function. -/
noncomputable def vecToPMF {T : Type*} [Fintype T] (τ : T → ℝ) (hτ : IsMixedStrategy τ) :
    PMF T :=
  PMF.ofFintype (fun y => ENNReal.ofReal (τ y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hτ.1 y, hτ.2, ENNReal.ofReal_one])

/-- The probabilities of `vecToPMF τ` are the entries of `τ`. -/
theorem vecToPMF_apply_toReal {T : Type*} [Fintype T] (τ : T → ℝ) (hτ : IsMixedStrategy τ)
    (y : T) : (vecToPMF τ hτ y).toReal = τ y := by
  rw [vecToPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hτ.1 y)]

/-! ### Definition 59.1: never-best responses (p. 59) -/

/-- **Definition 59.1** (O&R, p. 59). An action of player `i` is a *never-best response* if it
is not a best response to any belief of player `i`. -/
def IsNeverBestResponse [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) : Prop :=
  ∀ μ : Belief A i, ¬IsBRToBelief N i μ x

/-- **Definition 59.1** (O&R, p. 59), as printed. -/
theorem definition_59_1 [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsNeverBestResponse N i x ↔ ¬∃ μ : Belief A i, IsBRToBelief N i μ x := by
  simp only [IsNeverBestResponse, not_exists]

/-- **Claim** (O&R, §4.2.1, p. 59). Any action that is a never-best response is not
rationalizable. -/
theorem claim_4_2_b [DecidableEq ι] {N : NormalForm ι A} {i : ι} {x : A i}
    (h : IsNeverBestResponse N i x) : ¬IsRationalizable N i x := by
  rintro ⟨Z, hZ, hx⟩
  obtain ⟨μ, -, hbr⟩ := hZ i x hx
  exact h μ hbr

/-- **Claim** (O&R, §4.2.1, p. 59). The action `xᵢ` is a never-best response iff for every
belief of player `i` there is some action, which may depend on the belief, that is better for
player `i` than `xᵢ`. -/
theorem claim_4_2_c [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsNeverBestResponse N i x ↔
      ∀ μ : Belief A i, ∃ y, beliefValue N i μ x < beliefValue N i μ y := by
  simp only [IsNeverBestResponse, claim_4_1_b, not_not]

/-! ### Definition 59.2: strictly dominated actions (p. 59) -/

/-- **Definition 59.2** (O&R, p. 59). The action `xᵢ` of player `i` is *strictly dominated*
if there is a mixed strategy `αᵢ` of player `i` with `Uᵢ(a₋ᵢ, αᵢ) > uᵢ(a₋ᵢ, xᵢ)` for all
`a₋ᵢ ∈ A₋ᵢ`. -/
def IsStrictlyDominated [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) : Prop :=
  ∃ α : PMF (A i), ∀ b : OthersProfile A i, N.payoff i (combine b x) < mixedValue N i α b

/-- **Definition 59.2** (O&R, p. 59), as printed. -/
theorem definition_59_2 [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsStrictlyDominated N i x ↔
      ∃ α : PMF (A i), ∀ b : OthersProfile A i, mixedValue N i α b > N.payoff i (combine b x) :=
  Iff.rfl

/-- An action strictly dominated by another action (a degenerate mixed strategy) is strictly
dominated. -/
theorem isStrictlyDominated_of_lt [DecidableEq ι] {N : NormalForm ι A} {i : ι} {x : A i}
    (y : A i) (h : ∀ b : OthersProfile A i, N.payoff i (combine b x) < N.payoff i (combine b y)) :
    IsStrictlyDominated N i x :=
  ⟨PMF.pure y, fun b => by rw [mixedValue_pure]; exact h b⟩

/-- MWG's strict domination of a pure strategy by a mixed strategy, tested against the others'
action vectors `a₋ᵢ`. -/
theorem mixedStrictlyDominated_pureMixed_iff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (x : A i) :
    MWG.SimultaneousMoveGames.MixedStrictlyDominated N i (pureMixed x) ↔
      ∃ τ, IsMixedStrategy τ ∧ ∀ b : OthersProfile A i,
        N.payoff i (combine b x) < ∑ y, τ y * N.payoff i (combine b y) := by
  unfold MWG.SimultaneousMoveGames.MixedStrictlyDominated
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  rw [MWG.SimultaneousMoveGames.mixedStrictlyDominates_iff_pure]
  simp only [MWG.SimultaneousMoveGames.mixedPayoff_pureProfile_update]
  simp only [MWG.SimultaneousMoveGames.mixedPayoff_pureProfile_update_mixed]
  constructor
  · intro h b
    simpa only [update_combine] using h (combine b x)
  · intro h s
    simpa only [combine_others] using h (others s i)

/-- **Definition 59.2** (O&R, p. 59), bridge to MWG Chapter 8: in a finite game `xᵢ` is
strictly dominated iff the pure strategy `xᵢ` is strictly dominated by a mixed strategy in
MWG's sense (`MixedStrictlyDominated`, Definition 8.B.4). -/
theorem isStrictlyDominated_iff_mixedStrictlyDominated [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsStrictlyDominated N i x ↔
      MWG.SimultaneousMoveGames.MixedStrictlyDominated N i (pureMixed x) := by
  rw [mixedStrictlyDominated_pureMixed_iff]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨pmfToVec α, isMixedStrategy_pmfToVec α, fun b => ?_⟩
    have := hα b
    rwa [mixedValue_eq_sum] at this
  · rintro ⟨τ, hτ, h⟩
    refine ⟨vecToPMF τ hτ, fun b => ?_⟩
    simp only [mixedValue_eq_sum, vecToPMF_apply_toReal]
    exact h b

/-! ### Lemma 60.1 (p. 60) -/

/-- **Lemma 60.1** (O&R, p. 60). An action of a player in a finite strategic game is a
never-best response if and only if it is strictly dominated. Proved through MWG's
`correlated_iff_not_dominated` (Gordan's alternative) and the belief bridge
`exists_isBRToBelief_iff_not_mixedStrictlyDominated`; no case split on `|Aᵢ|` is needed. -/
theorem lemma_60_1 [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] (N : NormalForm ι A) (i : ι)
    (x : A i) : IsNeverBestResponse N i x ↔ IsStrictlyDominated N i x := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ j, Fintype (A j) := fun j => Fintype.ofFinite (A j)
  rw [definition_59_1, exists_isBRToBelief_iff_not_mixedStrictlyDominated, not_not,
    isStrictlyDominated_iff_mixedStrictlyDominated]

/-- **Lemma 60.1** (O&R, p. 60), contrapositive form: in a finite game an action is a best
response to some belief iff it is not strictly dominated. -/
theorem lemma_60_1_exists_belief [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) (i : ι) (x : A i) :
    (∃ μ : Belief A i, IsBRToBelief N i μ x) ↔ ¬IsStrictlyDominated N i x := by
  rw [← lemma_60_1, definition_59_1, not_not]

/-- **Lemma 60.1** (O&R, p. 60), the direction "strictly dominated ⇒ never-best response", in
every game (any player set, any action sets) with bounded payoffs for player `i`: if `αᵢ`
strictly dominates `xᵢ` then against any belief `μ` the expected payoff of `αᵢ`, which is the
`αᵢ`-average of the expected payoffs of actions, exceeds that of `xᵢ`. -/
theorem isNeverBestResponse_of_isStrictlyDominated [DecidableEq ι] {N : NormalForm ι A}
    {i : ι} {x : A i} (hb : ∃ C, ∀ a, |N.payoff i a| ≤ C) (h : IsStrictlyDominated N i x) :
    IsNeverBestResponse N i x := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨α, hα⟩ := h
  intro μ hbr
  have hμs : Summable fun b => (μ b).toReal := ENNReal.summable_toReal μ.tsum_coe_ne_top
  have hαs : Summable fun y => (α y).toReal := ENNReal.summable_toReal α.tsum_coe_ne_top
  have hμ1 : ∑' b, (μ b).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun b => μ.apply_ne_top b, μ.tsum_coe, ENNReal.toReal_one]
  have hα1 : ∑' y, (α y).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun y => α.apply_ne_top y, α.tsum_coe, ENNReal.toReal_one]
  -- the joint weights `μ(a₋ᵢ) αᵢ(y) uᵢ(a₋ᵢ, y)`
  let f : OthersProfile A i → A i → ℝ :=
    fun b y => (μ b).toReal * ((α y).toReal * N.payoff i (combine b y))
  have hprod : Summable (uncurry f) := by
    refine Summable.of_norm_bounded ((hμs.mul_of_nonneg hαs (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg)).mul_right C) fun p => ?_
    have h1 : (0 : ℝ) ≤ (μ p.1).toReal := ENNReal.toReal_nonneg
    have h2 : (0 : ℝ) ≤ (α p.2).toReal := ENNReal.toReal_nonneg
    simp only [f, uncurry, Real.norm_eq_abs, abs_mul, ENNReal.abs_toReal]
    calc (μ p.1).toReal * ((α p.2).toReal * |N.payoff i (combine p.1 p.2)|)
        ≤ (μ p.1).toReal * ((α p.2).toReal * C) := by gcongr; exact hC _
      _ = (μ p.1).toReal * (α p.2).toReal * C := by ring
  have hrow : ∀ b, Summable (f b) := fun b => hprod.prod_factor b
  have hcol : ∀ y, Summable fun b => f b y := fun y => hprod.prod_symm.prod_factor y
  -- expected payoff of `αᵢ` against `μ`, computed two ways
  have hleft : ∀ b, (μ b).toReal * mixedValue N i α b = ∑' y, f b y := fun b => by
    rw [mixedValue, ← tsum_mul_left]
  have hright : ∀ y, (α y).toReal * beliefValue N i μ y = ∑' b, f b y := fun y => by
    rw [beliefValue, ← tsum_mul_left]
    exact tsum_congr fun b => by ring
  have hsumL : Summable fun b => (μ b).toReal * mixedValue N i α b := by
    simp_rw [hleft]
    exact hprod.prod
  have hsumR : Summable fun y => (α y).toReal * beliefValue N i μ y := by
    simp_rw [hright]
    exact hprod.prod_symm.prod
  have hcomm : ∑' b, (μ b).toReal * mixedValue N i α b =
      ∑' y, (α y).toReal * beliefValue N i μ y := by
    simp_rw [hleft, hright]
    exact (hprod.tsum_comm' hrow hcol).symm
  -- the payoff of `xᵢ` against `μ`
  have hsumx : Summable fun b => (μ b).toReal * N.payoff i (combine b x) :=
    summable_beliefValue N i μ x ⟨C, hC⟩
  obtain ⟨b₀, hb₀⟩ := μ.support_nonempty
  have hpos : 0 < (μ b₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hb₀) (μ.apply_ne_top b₀)
  have hlt : beliefValue N i μ x < ∑' b, (μ b).toReal * mixedValue N i α b :=
    Summable.tsum_lt_tsum (i := b₀)
      (fun b => mul_le_mul_of_nonneg_left (hα b).le ENNReal.toReal_nonneg)
      (mul_lt_mul_of_pos_left (hα b₀) hpos) hsumx hsumL
  have hle : ∑' y, (α y).toReal * beliefValue N i μ y ≤ beliefValue N i μ x := by
    calc ∑' y, (α y).toReal * beliefValue N i μ y
        ≤ ∑' y, (α y).toReal * beliefValue N i μ x :=
          Summable.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (hbr y)
            ENNReal.toReal_nonneg) hsumR (hαs.mul_right _)
      _ = beliefValue N i μ x := by rw [tsum_mul_right, hα1, one_mul]
  rw [hcomm] at hlt
  exact absurd hlt (not_lt.mpr hle)

/-- **Claims** (O&R, §4.2.1, p. 59, with §4.1). In a game with bounded payoffs a strictly
dominated action is not rationalizable. -/
theorem not_isRationalizable_of_isStrictlyDominated [DecidableEq ι] {N : NormalForm ι A}
    {i : ι} {x : A i} (hb : ∃ C, ∀ a, |N.payoff i a| ≤ C) (h : IsStrictlyDominated N i x) :
    ¬IsRationalizable N i x :=
  claim_4_2_b (isNeverBestResponse_of_isStrictlyDominated hb h)

/-! ### Definition 62.1: weakly dominated actions (p. 62) -/

/-- **Definition 62.1** (O&R, p. 62). The action `xᵢ` of player `i` is *weakly dominated* if
there is a mixed strategy `αᵢ` with `Uᵢ(a₋ᵢ, αᵢ) ≥ uᵢ(a₋ᵢ, xᵢ)` for all `a₋ᵢ ∈ A₋ᵢ` and
`Uᵢ(a₋ᵢ, αᵢ) > uᵢ(a₋ᵢ, xᵢ)` for some `a₋ᵢ ∈ A₋ᵢ`. -/
def IsWeaklyDominated [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) : Prop :=
  ∃ α : PMF (A i), (∀ b : OthersProfile A i, N.payoff i (combine b x) ≤ mixedValue N i α b) ∧
    ∃ b : OthersProfile A i, N.payoff i (combine b x) < mixedValue N i α b

/-- **Definition 62.1** (O&R, p. 62), as printed. -/
theorem definition_62_1 [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsWeaklyDominated N i x ↔
      ∃ α : PMF (A i), (∀ b : OthersProfile A i, mixedValue N i α b ≥ N.payoff i (combine b x)) ∧
        ∃ b : OthersProfile A i, mixedValue N i α b > N.payoff i (combine b x) :=
  Iff.rfl

/-- A strictly dominated action is weakly dominated (when the others have some action
vector). -/
theorem IsStrictlyDominated.isWeaklyDominated [DecidableEq ι] {N : NormalForm ι A} {i : ι}
    {x : A i} [Nonempty (OthersProfile A i)] (h : IsStrictlyDominated N i x) :
    IsWeaklyDominated N i x := by
  obtain ⟨α, hα⟩ := h
  exact ⟨α, fun b => (hα b).le, Classical.arbitrary _, hα _⟩

/-- MWG's weak domination of a pure strategy by a mixed strategy, tested against the others'
action vectors `a₋ᵢ`. -/
theorem mixedWeaklyDominated_pureMixed_iff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (x : A i) :
    MWG.SimultaneousMoveGames.MixedWeaklyDominated N i (pureMixed x) ↔
      ∃ τ, IsMixedStrategy τ ∧
        (∀ b : OthersProfile A i,
          N.payoff i (combine b x) ≤ ∑ y, τ y * N.payoff i (combine b y)) ∧
        ∃ b : OthersProfile A i,
          N.payoff i (combine b x) < ∑ y, τ y * N.payoff i (combine b y) := by
  unfold MWG.SimultaneousMoveGames.MixedWeaklyDominated
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  rw [MWG.SimultaneousMoveGames.mixedWeaklyDominates_iff_pure]
  simp only [MWG.SimultaneousMoveGames.mixedPayoff_pureProfile_update]
  simp only [MWG.SimultaneousMoveGames.mixedPayoff_pureProfile_update_mixed]
  constructor
  · rintro ⟨h1, s, hs⟩
    refine ⟨fun b => ?_, others s i, ?_⟩
    · simpa only [update_combine] using h1 (combine b x)
    · simpa only [combine_others] using hs
  · rintro ⟨h1, b, hb⟩
    refine ⟨fun s => ?_, combine b x, ?_⟩
    · simpa only [combine_others] using h1 (others s i)
    · simpa only [update_combine] using hb

/-- **Definition 62.1** (O&R, p. 62), bridge to MWG Chapter 8: in a finite game `xᵢ` is weakly
dominated iff the pure strategy `xᵢ` is weakly dominated by a mixed strategy in MWG's sense
(`MixedWeaklyDominated`). -/
theorem isWeaklyDominated_iff_mixedWeaklyDominated [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsWeaklyDominated N i x ↔
      MWG.SimultaneousMoveGames.MixedWeaklyDominated N i (pureMixed x) := by
  rw [mixedWeaklyDominated_pureMixed_iff]
  constructor
  · rintro ⟨α, h1, b, hb⟩
    refine ⟨pmfToVec α, isMixedStrategy_pmfToVec α, fun b' => ?_, b, ?_⟩
    · have := h1 b'
      rwa [mixedValue_eq_sum] at this
    · rwa [mixedValue_eq_sum] at hb
  · rintro ⟨τ, hτ, h1, b, hb⟩
    refine ⟨vecToPMF τ hτ, fun b' => ?_, b, ?_⟩
    · simp only [mixedValue_eq_sum, vecToPMF_apply_toReal]
      exact h1 b'
    · simp only [mixedValue_eq_sum, vecToPMF_apply_toReal]
      exact hb

/-- **Claim** (O&R, §4.3, p. 62), the informal definition: the action `yᵢ` of player `i` is at
least as good as `xᵢ` against every `a₋ᵢ` and better against some `a₋ᵢ`. -/
def IsWeaklyDominatedBy [DecidableEq ι] (N : NormalForm ι A) (i : ι) (y x : A i) : Prop :=
  (∀ b : OthersProfile A i, N.payoff i (combine b x) ≤ N.payoff i (combine b y)) ∧
    ∃ b : OthersProfile A i, N.payoff i (combine b x) < N.payoff i (combine b y)

/-- **Claim** (O&R, §4.3, p. 62). An action weakly dominated by another action (the informal
definition) is weakly dominated in the sense of Definition 62.1 (by the degenerate mixed
strategy). -/
theorem claim_4_3_a [DecidableEq ι] {N : NormalForm ι A} {i : ι} {x y : A i}
    (h : IsWeaklyDominatedBy N i y x) : IsWeaklyDominated N i x := by
  obtain ⟨h1, b, hb⟩ := h
  refine ⟨PMF.pure y, fun b' => ?_, b, ?_⟩
  · rw [mixedValue_pure]
    exact h1 b'
  · rw [mixedValue_pure]
    exact hb

/-- **Claim** (O&R, §4.3, p. 62), bridge to MWG Chapter 8: an action is weakly dominated by
another action iff it is weakly dominated in MWG's pure sense (`WeaklyDominated`,
Definition 8.B.3). -/
theorem exists_isWeaklyDominatedBy_iff_weaklyDominated [DecidableEq ι] (N : NormalForm ι A)
    (i : ι) (x : A i) :
    (∃ y, IsWeaklyDominatedBy N i y x) ↔ MWG.SimultaneousMoveGames.WeaklyDominated N i x := by
  unfold MWG.SimultaneousMoveGames.WeaklyDominated MWG.SimultaneousMoveGames.WeaklyDominates
  refine exists_congr fun y => ?_
  constructor
  · rintro ⟨h1, b, hb⟩
    refine ⟨fun r => ?_, combine b x, ?_⟩
    · simpa only [combine_others] using h1 (others r i)
    · simpa only [update_combine] using hb
  · rintro ⟨h1, r, hr⟩
    refine ⟨fun b => ?_, others r i, ?_⟩
    · simpa only [update_combine] using h1 (combine b x)
    · simpa only [combine_others] using hr

/-- **Claim** (O&R, §4.3, p. 62). By Lemma 60.1, in a finite game an action that is weakly
dominated but not strictly dominated is a best response to some belief. -/
theorem claim_4_3_b [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] {N : NormalForm ι A}
    {i : ι} {x : A i}
    (_hw : IsWeaklyDominated N i x) (hs : ¬IsStrictlyDominated N i x) :
    ∃ μ : Belief A i, IsBRToBelief N i μ x :=
  (lemma_60_1_exists_belief N i x).mpr hs

/-! ### Dominance within a subgame (used by §4.2.2 and §4.3) -/

/-- Strict domination in the game `⟨N, (Xⱼ), (uⱼ|X)⟩` obtained by restricting each player's
actions to `Xⱼ` (Definition 60.2's subgames): a mixed strategy `αᵢ` supported on `Xᵢ` does
strictly better than `xᵢ` against every `a₋ᵢ ∈ X₋ᵢ`. -/
def IsStrictlyDominatedIn [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j))
    (i : ι) (x : A i) : Prop :=
  ∃ α : PMF (A i), α.support ⊆ X i ∧
    ∀ b ∈ othersSet X i, N.payoff i (combine b x) < mixedValue N i α b

/-- Weak domination in the game obtained by restricting each player's actions to `Xⱼ`. -/
def IsWeaklyDominatedIn [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j))
    (i : ι) (x : A i) : Prop :=
  ∃ α : PMF (A i), α.support ⊆ X i ∧
    (∀ b ∈ othersSet X i, N.payoff i (combine b x) ≤ mixedValue N i α b) ∧
    ∃ b ∈ othersSet X i, N.payoff i (combine b x) < mixedValue N i α b

/-- In the whole game (`Xⱼ = Aⱼ`) relative strict domination is strict domination. -/
theorem isStrictlyDominatedIn_univ [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsStrictlyDominatedIn N (fun _ => Set.univ) i x ↔ IsStrictlyDominated N i x := by
  constructor
  · rintro ⟨α, -, h⟩
    exact ⟨α, fun b => h b fun _ => Set.mem_univ _⟩
  · rintro ⟨α, h⟩
    exact ⟨α, Set.subset_univ _, fun b _ => h b⟩

/-- In the whole game (`Xⱼ = Aⱼ`) relative weak domination is weak domination. -/
theorem isWeaklyDominatedIn_univ [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsWeaklyDominatedIn N (fun _ => Set.univ) i x ↔ IsWeaklyDominated N i x := by
  constructor
  · rintro ⟨α, -, h1, b, -, hb⟩
    exact ⟨α, fun b => h1 b fun _ => Set.mem_univ _, b, hb⟩
  · rintro ⟨α, h1, b, hb⟩
    exact ⟨α, Set.subset_univ _, fun b _ => h1 b, b, fun _ => Set.mem_univ _, hb⟩

/-- A best response within a subgame: `xᵢ` does at least as well against `μ` as every action of
`Xᵢ`. -/
def IsBRToBeliefIn [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) (i : ι)
    (μ : Belief A i) (x : A i) : Prop :=
  ∀ y ∈ X i, beliefValue N i μ y ≤ beliefValue N i μ x

/-- In the whole game a best response within the subgame is a best response. -/
theorem isBRToBeliefIn_univ [DecidableEq ι] (N : NormalForm ι A) (i : ι) (μ : Belief A i)
    (x : A i) : IsBRToBeliefIn N (fun _ => Set.univ) i μ x ↔ IsBRToBelief N i μ x :=
  ⟨fun h y => h y (Set.mem_univ y), fun h y _ => h y⟩

/-! ### Transfer to the restricted game -/

/-- The restriction of a probability mass function supported on the range of an injection
`e : α → β` to `α`. -/
noncomputable def pmfComap {α β : Type*} (e : α → β) (he : Injective e) (p : PMF β)
    (hp : p.support ⊆ Set.range e) : PMF α :=
  ⟨fun a => p (e a), by
    rw [ENNReal.summable.hasSum_iff, he.tsum_eq (f := ⇑p) hp, p.tsum_coe]⟩

/-- The probabilities of `pmfComap e p` are those of `p`. -/
theorem pmfComap_apply {α β : Type*} (e : α → β) (he : Injective e) (p : PMF β)
    (hp : p.support ⊆ Set.range e) (a : α) : pmfComap e he p hp a = p (e a) :=
  rfl

/-- The image of a probability mass function under an injection, at an image point. -/
theorem map_apply_of_injective {α β : Type*} {e : α → β} (he : Injective e) (p : PMF α)
    (a : α) : p.map e (e a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a fun a' ha' => by
    split_ifs with h
    exacts [absurd (he h).symm ha', rfl]]
  simp

/-- The image of a probability mass function under `e` is supported on the range of `e`. -/
theorem support_map_subset_range {α β : Type*} (e : α → β) (p : PMF α) :
    (p.map e).support ⊆ Set.range e := by
  rw [PMF.support_map]
  exact Set.image_subset_range _ _

/-- Pushing the restriction back along the injection recovers the original mass function. -/
theorem map_pmfComap {α β : Type*} (e : α → β) (he : Injective e) (p : PMF β)
    (hp : p.support ⊆ Set.range e) : (pmfComap e he p hp).map e = p := by
  ext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    rw [map_apply_of_injective he, pmfComap_apply]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr fun h => hb (support_map_subset_range e _ h),
      (PMF.apply_eq_zero_iff _ _).mpr fun h => hb (hp h)]

/-- A sum against the image of `p` under an injection is a sum against `p`. -/
theorem tsum_map_toReal_mul {α β : Type*} {e : α → β} (he : Injective e) (p : PMF α)
    (g : β → ℝ) : ∑' b, ((p.map e) b).toReal * g b = ∑' a, (p a).toReal * g (e a) := by
  rw [← he.tsum_eq (f := fun b => ((p.map e) b).toReal * g b) fun b hb =>
    support_map_subset_range e p ((PMF.mem_support_iff _ _).mpr fun h0 => hb (by simp [h0]))]
  simp only [map_apply_of_injective he]

/-- The game `⟨N, (Xⱼ), (uⱼ|X)⟩` obtained by restricting each player's actions to `Xⱼ`. -/
def restrictGame (N : NormalForm ι A) (X : (j : ι) → Set (A j)) : NormalForm ι fun j => X j :=
  ⟨fun i s => N.payoff i fun j => (s j : A j)⟩

/-- The others' action vector of the restricted game as one of the original game. -/
def othersVal (X : (j : ι) → Set (A j)) (i : ι) (b : OthersProfile (fun j => X j) i) :
    OthersProfile A i :=
  fun k => (b k : A k)

/-- `othersVal` is injective. -/
theorem othersVal_injective (X : (j : ι) → Set (A j)) (i : ι) : Injective (othersVal X i) :=
  fun _ _ h => funext fun k => Subtype.ext (congrFun h k)

/-- The range of `othersVal` is `X₋ᵢ`. -/
theorem range_othersVal (X : (j : ι) → Set (A j)) (i : ι) :
    Set.range (othersVal X i) = othersSet X i := by
  ext b
  constructor
  · rintro ⟨b', rfl⟩ k
    exact (b' k).2
  · intro hb
    exact ⟨fun k => ⟨b k, hb k⟩, rfl⟩

/-- Payoffs of the restricted game are payoffs of the original game. -/
theorem restrictGame_payoff_combine [DecidableEq ι] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) (i : ι) (b : OthersProfile (fun j => X j) i) (y : X i) :
    (restrictGame N X).payoff i (combine b y) = N.payoff i (combine (othersVal X i b) y) := by
  simp only [restrictGame]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [combine_self]
  · rw [combine_of_ne _ _ hj, combine_of_ne _ _ hj]
    rfl

/-- Expected payoffs against a belief of the restricted game. -/
theorem beliefValue_restrictGame [DecidableEq ι] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) (i : ι) (μ : Belief (fun j => X j) i) (y : X i) :
    beliefValue (restrictGame N X) i μ y =
      beliefValue N i (μ.map (othersVal X i)) (y : A i) := by
  rw [beliefValue, beliefValue, tsum_map_toReal_mul (othersVal_injective X i)]
  simp only [restrictGame_payoff_combine]

/-- Payoffs of a mixed strategy of the restricted game. -/
theorem mixedValue_restrictGame [DecidableEq ι] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) (i : ι) (α : PMF (X i)) (b : OthersProfile (fun j => X j) i) :
    mixedValue (restrictGame N X) i α b =
      mixedValue N i (α.map Subtype.val) (othersVal X i b) := by
  rw [mixedValue, mixedValue, tsum_map_toReal_mul Subtype.val_injective]
  simp only [restrictGame_payoff_combine]

/-- **Lemma 60.1** (O&R, p. 60), in a subgame `⟨N, (Xⱼ), (uⱼ|X)⟩` of a finite game (the form
used by Proposition 61.2 and iterated elimination): an action `xᵢ ∈ Xᵢ` is a best response,
among the actions in `Xᵢ`, to some belief supported on `X₋ᵢ` iff it is not strictly dominated
in the subgame. Obtained from `lemma_60_1` applied to the restricted game. -/
theorem lemma_60_1_in [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) (i : ι) {x : A i} (hx : x ∈ X i) :
    (∃ μ : Belief A i, μ.support ⊆ othersSet X i ∧ IsBRToBeliefIn N X i μ x) ↔
      ¬IsStrictlyDominatedIn N X i x := by
  have key := lemma_60_1_exists_belief (restrictGame N X) i ⟨x, hx⟩
  have hval : ∀ (μ : Belief A i) (hμ : μ.support ⊆ othersSet X i) (y : X i),
      beliefValue (restrictGame N X) i
        (pmfComap (othersVal X i) (othersVal_injective X i) μ
          (hμ.trans (range_othersVal X i).symm.subset)) y = beliefValue N i μ y := by
    intro μ hμ y
    rw [beliefValue_restrictGame, map_pmfComap]
  constructor
  · rintro ⟨μ, hμ, hbr⟩ ⟨α, hαX, hα⟩
    have hαX' : α.support ⊆ Set.range (Subtype.val : X i → A i) := by
      rwa [Subtype.range_coe]
    refine key.mp ⟨pmfComap (othersVal X i) (othersVal_injective X i) μ
      (hμ.trans (range_othersVal X i).symm.subset), fun y => ?_⟩
      ⟨pmfComap Subtype.val Subtype.val_injective α hαX', fun b => ?_⟩
    · rw [hval μ hμ, hval μ hμ]
      exact hbr y y.2
    · rw [mixedValue_restrictGame, map_pmfComap, restrictGame_payoff_combine]
      exact hα _ ((range_othersVal X i).subset ⟨b, rfl⟩)
  · intro hnd
    obtain ⟨μ, hμ⟩ := key.mpr fun ⟨α, hα⟩ => hnd ⟨α.map Subtype.val, by
      intro a ha
      rw [PMF.support_map] at ha
      obtain ⟨y, -, rfl⟩ := ha
      exact y.2, fun b hb => by
        obtain ⟨b', rfl⟩ := (range_othersVal X i).symm.subset hb
        have := hα b'
        rwa [restrictGame_payoff_combine, mixedValue_restrictGame] at this⟩
    refine ⟨μ.map (othersVal X i), ?_, fun y hy => ?_⟩
    · rw [← range_othersVal]
      exact support_map_subset_range _ _
    · have := hμ ⟨y, hy⟩
      rwa [beliefValue_restrictGame, beliefValue_restrictGame] at this

end OR.Rationalizability
