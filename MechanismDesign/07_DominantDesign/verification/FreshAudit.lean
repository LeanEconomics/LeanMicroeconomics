import BorgersIncentiveCompatibility.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import BorgersIncentiveCompatibility.AppliedModels
import BorgersIncentiveCompatibility.DirectMechanisms
import BorgersIncentiveCompatibility.PaymentScheme
import BorgersIncentiveCompatibility.RevenueEquivalence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import MWGMechanismDesign.BudgetBalance
import BorgersIncentiveCompatibility.RichTypeSpaces
import Mathlib.Data.Set.Finite.Lattice
import BorgersIncentiveCompatibility.ParticipationConstraint
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.DenselyOrdered
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dominant strategy mechanisms: definitions

Börgers, *An Introduction to the Theory of Mechanism Design*, Chapter 7 (pp. 130-138).

There are agents `ι`, a set `A` of alternatives and for each agent `i` a set `Θ i` of types. If the
alternative `a` is chosen and agent `i` pays `tᵢ`, the utility of `i` is `u i a θᵢ - tᵢ`. A direct
mechanism is a decision rule `q : (∀ i, Θ i) → A` with transfer rules
`t : ι → (∀ i, Θ i) → ℝ`, where `t i θ` is the payment of agent `i`.

The type vector `(θᵢ', θ₋ᵢ)` is `Function.update θ i θᵢ'`, and `Θ₋ᵢ` is `Others Θ i`.
Definitions 7.1-7.8 are in this module; the results are in the later modules.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*}

/-! ## Type vectors without the type of one agent -/

/-- The set `Θ₋ᵢ` of the type vectors of the agents other than `i` (Börgers, p. 131). -/
abbrev Others (Θ : ι → Type*) (i : ι) : Type _ := (j : {j : ι // j ≠ i}) → Θ j

/-- The vector `θ₋ᵢ` obtained from `θ` by leaving out the type of `i` (Börgers, p. 131). -/
def others (i : ι) (θ : (j : ι) → Θ j) : Others Θ i := fun j => θ j

@[simp]
theorem others_apply (i : ι) (θ : (j : ι) → Θ j) (j : {j : ι // j ≠ i}) : others i θ j = θ j := rfl

@[simp]
theorem others_update [DecidableEq ι] (i : ι) (θ : (j : ι) → Θ j) (x : Θ i) :
    others i (Function.update θ i x) = others i θ :=
  funext fun j => Function.update_of_ne j.2 _ _

/-- Two type vectors with the same `θ₋ᵢ` have the same sections in the type of `i`. -/
theorem update_eq_of_others_eq [DecidableEq ι] {i : ι} {θ θ' : (j : ι) → Θ j}
    (h : others i θ = others i θ') (x : Θ i) :
    Function.update θ i x = Function.update θ' i x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact congrFun h ⟨j, hj⟩

/-- A function of the type vector does not depend on the type of `i` if and only if it is a function
of `θ₋ᵢ`. -/
theorem exists_others_iff [DecidableEq ι] {Y : Type*} [Nonempty Y] (i : ι)
    (h : ((j : ι) → Θ j) → Y) :
    (∀ θ (x : Θ i), h (Function.update θ i x) = h θ) ↔
      ∃ τ : Others Θ i → Y, ∀ θ, h θ = τ (others i θ) := by
  classical
  constructor
  · intro hh
    refine ⟨fun η => if e : ∃ θ, others i θ = η then h e.choose else Classical.arbitrary Y,
      fun θ => ?_⟩
    have e : ∃ θ', others i θ' = others i θ := ⟨θ, rfl⟩
    simp only [e, ↓reduceDIte]
    rw [← hh e.choose (θ i), update_eq_of_others_eq e.choose_spec,
      Function.update_eq_self]
  · rintro ⟨τ, hτ⟩ θ x
    rw [hτ, hτ, others_update]

/-! ## Direct mechanisms and incentive compatibility -/

/-- **Definitions 7.1 and 7.2** (Börgers, p. 131). The direct mechanism `(q, t₁, …, t_N)` is
dominant strategy incentive-compatible: whatever the types of the others, no agent gains by
reporting another type. -/
def IsDSIC [DecidableEq ι] (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  ∀ θ i (x : Θ i), u i (q (Function.update θ i x)) (θ i) - t i (Function.update θ i x) ≤
    u i (q θ) (θ i) - t i θ

/-- The decision rule `q` is part of a dominant strategy incentive-compatible direct mechanism
(Börgers, p. 131). -/
def DSImplementable [DecidableEq ι] (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) :
    Prop :=
  ∃ t : ι → ((i : ι) → Θ i) → ℝ, IsDSIC u q t

/-- The rule faced by agent `i` when the others report `θ₋ᵢ`: it maps the report `x` of `i` to
`q (x, θ₋ᵢ)`. -/
def sectionRule [DecidableEq ι] {Y : Type*} (q : ((i : ι) → Θ i) → Y) (i : ι)
    (θ : (i : ι) → Θ i) : Θ i → Y :=
  fun x => q (Function.update θ i x)

/-- The rule `q` is weakly monotone in the type of every agent (Börgers, Proposition 7.5,
p. 135). -/
def WeaklyMonotoneInEach [DecidableEq ι] (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) : Prop :=
  ∀ i θ, IncentiveCompatibility.WeaklyMonotone (u i) (sectionRule q i θ)

/-! ## Efficiency and VCG mechanisms -/

/-- **Definition 7.3** (Börgers, p. 132). The decision rule `q` is efficient: it maximises the sum
of the agents' utilities at every type vector. -/
def IsEfficient [Fintype ι] (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) : Prop :=
  ∀ θ a, ∑ i, u i a (θ i) ≤ ∑ i, u i (q θ) (θ i)

/-- **Definition 7.4** (Börgers, p. 133), the payments: agent `i` receives the sum of the utilities
of the others and pays an amount which depends only on the types of the others. -/
def HasVCGTransfers [Fintype ι] [DecidableEq ι] (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  ∀ i, ∃ τ : Others Θ i → ℝ, ∀ θ,
    t i θ = -∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) + τ (others i θ)

/-- **Definition 7.4** (Börgers, p. 133). The direct mechanism `(q, t)` is a Vickrey-Clarke-Groves
mechanism. -/
def IsVCG [Fintype ι] [DecidableEq ι] (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  IsEfficient u q ∧ HasVCGTransfers u q t

/-! ## Positive association of differences -/

/-- **Definition 7.5** (Börgers, p. 135). The rule `q` satisfies positive association of differences
(PAD): if `a` is chosen at `θ` and the utility difference between `a` and every other alternative is
strictly larger at `θ'` for every agent, then `a` is chosen at `θ'`. -/
def SatisfiesPAD (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) : Prop :=
  ∀ θ θ' a, q θ = a →
    (∀ i b, b ≠ a → u i a (θ i) - u i b (θ i) < u i a (θ' i) - u i b (θ' i)) → q θ' = a

/-- **Definition 7.6** (Börgers, p. 135). The rule `q` is flexible: its range has at least three
elements. -/
def IsFlexible (q : ((i : ι) → Θ i) → A) : Prop := 3 ≤ (Set.range q).encard

/-- The domain condition of Propositions 7.6 and 7.7 (Börgers, pp. 135-136): every vector of
utilities of the alternatives is the utility of some type, for every agent. -/
def UnrestrictedDomain (u : (i : ι) → A → Θ i → ℝ) : Prop :=
  ∀ i (v : A → ℝ), ∃ x : Θ i, ∀ a, u i a x = v a

/-- The weighted utilitarian criterion with bias of Proposition 7.7 (Börgers, p. 136):
`∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)`. -/
def weightedWelfare [Fintype ι] (u : (i : ι) → A → Θ i → ℝ) (k : ι → ℝ) (F : A → ℝ)
    (θ : (i : ι) → Θ i) (a : A) : ℝ :=
  ∑ i, k i * u i a (θ i) + F a

/-- The rule `q` maximises the weighted criterion with weights `k` and bias `F` over the set `B` of
alternatives at every type vector. The book (Proposition 7.7, p. 136) takes all alternatives as `B`;
the corrected statement takes the range of `q`. -/
def IsAffineMaximizerOn [Fintype ι] (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (B : Set A) (k : ι → ℝ) (F : A → ℝ) : Prop :=
  ∀ θ, ∀ a ∈ B, weightedWelfare u k F θ a ≤ weightedWelfare u k F θ (q θ)

/-- **Roberts' theorem** (Börgers, Proposition 7.7, p. 136), the corrected statement for the
utilities `u`. If there are finitely many alternatives and the domain is unrestricted, then for
every flexible rule which satisfies PAD there are weights `kᵢ ≥ 0`, not all zero, and a bias `F`
such that the rule maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over *its range*. This is a definition;
the book cites the result without proof, and it is proved in `../10_RobertsHylland` as
`Borgers.RobertsHylland.robertsStatement`. The converse is
`proposition_7_7_converse`, and `robertsStatement_of_surjective` reduces the statement to surjective
rules on utility functions. -/
def RobertsStatement [Fintype ι] (u : (i : ι) → A → Θ i → ℝ) : Prop :=
  Finite A → UnrestrictedDomain u → ∀ q : ((i : ι) → Θ i) → A, IsFlexible q → SatisfiesPAD u q →
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F

/-! ## Individual rationality and budget balance -/

/-- **Definition 7.7** (Börgers, p. 137), for one agent `i` with outside option `a`. -/
def IsExPostIRFor (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) (i : ι) (a : A) : Prop :=
  ∀ θ, u i a (θ i) ≤ u i (q θ) (θ i) - t i θ

/-- **Definition 7.7** (Börgers, p. 137). The direct mechanism is ex post individually rational with
respect to the outside options `(a₁, …, a_N)`. -/
def IsExPostIR (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) (a : ι → A) : Prop :=
  ∀ i, IsExPostIRFor u q t i (a i)

/-- **Definition 7.8** (Börgers, p. 138). The direct mechanism is ex post budget balanced: the
transfers add up to zero at every type vector. -/
def IsBudgetBalanced [Fintype ι] (t : ι → ((i : ι) → Θ i) → ℝ) : Prop := ∀ θ, ∑ i, t i θ = 0

/-! ## First consequences -/

/-- Incentive compatibility in dominant strategies is incentive compatibility in the sense of
Chapter 5 for every agent and all types of the others. -/
theorem isDSIC_iff_sections [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} :
    IsDSIC u q t ↔ ∀ i θ, IncentiveCompatibility.IsIncentiveCompatible (u i) (sectionRule q i θ)
      (sectionRule (t i) i θ) := by
  constructor
  · intro h i θ x y
    simpa [sectionRule] using h (Function.update θ i x) i y
  · intro h θ i x
    simpa [sectionRule] using h i θ (θ i) x

/-- A rule is implementable in dominant strategies if and only if all its sections are implementable
in the sense of Chapter 5: the transfers for the different `θ₋ᵢ` can be chosen separately. -/
theorem dsImplementable_iff_sections [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} :
    DSImplementable u q ↔
      ∀ i θ, IncentiveCompatibility.Implementable (u i) (sectionRule q i θ) := by
  classical
  constructor
  · rintro ⟨t, ht⟩ i θ
    exact ⟨_, isDSIC_iff_sections.1 ht i θ⟩
  · intro h
    choose T hT using h
    refine ⟨fun i θ => if e : ∃ θ', others i θ' = others i θ then T i e.choose (θ i) else 0,
      isDSIC_iff_sections.2 fun i θ x y => ?_⟩
    have e : ∃ θ', others i θ' = others i θ := ⟨θ, rfl⟩
    have hs : sectionRule q i e.choose = sectionRule q i θ :=
      funext fun z => congrArg q (update_eq_of_others_eq e.choose_spec z)
    have key := hT i e.choose x y
    rw [hs] at key
    simpa [sectionRule, e] using key

end Borgers.DominantDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dominant strategy incentive compatibility

Börgers, Sections 7.1 and 7.2 (pp. 130-132): the revelation principle, dominant strategy mechanisms
are Bayesian incentive-compatible for every prior, deterministic payments, and Propositions 7.1
(cyclical monotonicity) and 7.2 (one-dimensional type spaces). Proposition 7.3 is in
`TransferEquivalence`.

The propositions of Chapter 5 are applied to every agent and every vector of types of the others;
`dsImplementable_iff_sections` puts the transfers together.
-/

universe w

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*} [DecidableEq ι]

/-! ## The revelation principle -/

/-- **Text of Section 7.2** (Börgers, p. 131), the revelation principle. In a mechanism with
strategy sets `S i`, outcome function `g` and payments `p`, let `σ i` prescribe a dominant strategy
to every type of every agent `i`. Then the direct mechanism which carries out these strategies is
dominant strategy incentive-compatible. -/
theorem claim_7_2_revelation_principle {S : ι → Type*} (u : (i : ι) → A → Θ i → ℝ)
    (g : ((i : ι) → S i) → A) (p : ι → ((i : ι) → S i) → ℝ) (σ : (i : ι) → Θ i → S i)
    (hσ : ∀ i (x : Θ i) (s : (j : ι) → S j), u i (g s) x - p i s ≤
      u i (g (Function.update s i (σ i x))) x - p i (Function.update s i (σ i x))) :
    IsDSIC u (fun θ => g fun j => σ j (θ j)) (fun i θ => p i fun j => σ j (θ j)) := by
  intro θ i x
  have h1 := hσ i (θ i) (fun j => σ j (Function.update θ i x j))
  have h2 : Function.update (fun j => σ j (Function.update θ i x j)) i (σ i (θ i)) =
      fun j => σ j (θ j) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rwa [h2] at h1

/-- The revelation principle as an equivalence (Börgers, p. 131): the decision rules and transfers
which dominant strategies generate in some mechanism are exactly the dominant strategy
incentive-compatible direct mechanisms. -/
theorem claim_7_2_revelation_principle_iff {κ : Type*} {T : κ → Type w} [DecidableEq κ]
    (u : (i : κ) → A → T i → ℝ) (q : ((i : κ) → T i) → A) (t : κ → ((i : κ) → T i) → ℝ) :
    IsDSIC u q t ↔ ∃ (S : κ → Type w) (g : ((i : κ) → S i) → A) (p : κ → ((i : κ) → S i) → ℝ)
      (σ : (i : κ) → T i → S i),
      (∀ i (x : T i) (s : (j : κ) → S j), u i (g s) x - p i s ≤
        u i (g (Function.update s i (σ i x))) x - p i (Function.update s i (σ i x))) ∧
      (∀ θ, g (fun j => σ j (θ j)) = q θ) ∧ ∀ i θ, p i (fun j => σ j (θ j)) = t i θ := by
  constructor
  · intro h
    refine ⟨T, q, t, fun _ => id, fun i x s => ?_, fun _ => rfl, fun _ _ => rfl⟩
    simpa using h (Function.update s i x) i (s i)
  · rintro ⟨S, g, p, σ, hσ, hq, ht⟩
    have h := claim_7_2_revelation_principle u g p σ hσ
    simpa only [hq, ht] using h

/-! ## Bayesian incentive compatibility and random payments -/

/-- **Text of Section 7.1** (Börgers, p. 130). A dominant strategy incentive-compatible mechanism is
Bayesian incentive-compatible for every prior: for every belief `μ` about the type vector (only the
types of the others matter), possibly dependent on the own type `x`, the expected utility of the
report `x` is at least that of any report `y`. -/
theorem claim_7_1_bayesian [∀ i, MeasurableSpace (Θ i)] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} (h : IsDSIC u q t) (i : ι)
    (x y : Θ i) (μ : MeasureTheory.Measure ((i : ι) → Θ i))
    (hint : ∀ z : Θ i, MeasureTheory.Integrable (fun θ => u i (q (Function.update θ i z)) x -
      t i (Function.update θ i z)) μ) :
    ∫ θ, (u i (q (Function.update θ i y)) x - t i (Function.update θ i y)) ∂μ ≤
      ∫ θ, (u i (q (Function.update θ i x)) x - t i (Function.update θ i x)) ∂μ :=
  MeasureTheory.integral_mono (hint y) (hint x) fun θ => by
    simpa using h (Function.update θ i x) i y

/-- **Text after Definition 7.1** (Börgers, p. 131). With random payments of finite mean, incentive
compatibility and individual rationality in expected payments hold if and only if they hold for the
direct mechanism that charges the mean payments. -/
theorem claim_7_2_deterministic_payments (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (a : ι → A) (μ : ι → ((i : ι) → Θ i) → MeasureTheory.Measure ℝ)
    [∀ i θ, MeasureTheory.IsProbabilityMeasure (μ i θ)]
    (hμ : ∀ i θ, MeasureTheory.Integrable (fun s : ℝ => s) (μ i θ)) :
    ((∀ θ i (x : Θ i), ∫ s, (u i (q (Function.update θ i x)) (θ i) - s) ∂μ i (Function.update θ i x)
        ≤ ∫ s, (u i (q θ) (θ i) - s) ∂μ i θ) ↔ IsDSIC u q fun i θ => ∫ s, s ∂μ i θ) ∧
      ((∀ i θ, u i (a i) (θ i) ≤ ∫ s, (u i (q θ) (θ i) - s) ∂μ i θ) ↔
        IsExPostIR u q (fun i θ => ∫ s, s ∂μ i θ) a) := by
  have key : ∀ i θ (c : ℝ), ∫ s, (c - s) ∂μ i θ = c - ∫ s, s ∂μ i θ := fun i θ c => by
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _) (hμ i θ)]
    simp
  simp only [key]
  exact ⟨Iff.rfl, Iff.rfl⟩

omit [DecidableEq ι] in
/-- **Text after Definition 7.1** (Börgers, p. 131), on budget balance with random payments. If
random payments add up to zero with probability one, then the mean payments add up to zero. -/
theorem claim_7_2_mean_balance [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (t : ι → ((i : ι) → Θ i) → Ω → ℝ)
    (hint : ∀ i θ, MeasureTheory.Integrable (t i θ) μ)
    (hbal : ∀ θ, ∀ᵐ ω ∂μ, ∑ i, t i θ ω = 0) :
    IsBudgetBalanced fun i θ => ∫ ω, t i θ ω ∂μ := by
  intro θ
  simp only
  rw [← MeasureTheory.integral_finsetSum _ fun i _ => hint i θ,
    MeasureTheory.integral_congr_ae (hbal θ)]
  simp

/-- The converse of `claim_7_2_mean_balance` fails, so for budget balance random payments matter:
two fair coins, one for each agent, give payments with mean zero which do not add up to zero. This
is the reason why the text calls budget balance more delicate (Börgers, p. 131). -/
theorem claim_7_2_balance_delicate :
    ∃ t : Fin 2 → Bool × Bool → ℝ, (∀ i, ∑ ω, (1 / 4 : ℝ) * t i ω = 0) ∧
      ∃ ω, ∑ i, t i ω ≠ 0 := by
  refine ⟨![fun ω => if ω.1 then 1 else -1, fun ω => if ω.2 then 1 else -1], fun i => ?_,
    (true, true), ?_⟩
  · fin_cases i <;> simp [Fintype.sum_prod_type]
  · simp [Fin.sum_univ_two]

/-! ## Propositions 7.1 and 7.2 -/

/-- **Proposition 7.1** (Börgers, p. 131). The decision rule `q` is part of a dominant strategy
incentive-compatible direct mechanism if and only if, for every agent `i` and all types `θ₋ᵢ` of the
others, it is cyclically monotone in the type of `i`. The sum of the book is written out in
`proposition_7_1_sum`. -/
theorem proposition_7_1 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} :
    DSImplementable u q ↔
      ∀ i θ, IncentiveCompatibility.CyclicallyMonotone (u i) (sectionRule q i θ) :=
  dsImplementable_iff_sections.trans
    (forall₂_congr fun i _ => IncentiveCompatibility.proposition_5_2 (u i) _)

/-- **Proposition 7.1** (Börgers, p. 131), with the sum written out: `x 0, …, x k` with
`x k = x 0` is a sequence of types of agent `i`, and `q (xκ, θ₋ᵢ)` is the alternative `a^κ`. -/
theorem proposition_7_1_sum {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} :
    DSImplementable u q ↔ ∀ i (θ : (i : ι) → Θ i) (k : ℕ) (x : ℕ → Θ i), x k = x 0 →
      ∑ κ ∈ Finset.range k, (u i (q (Function.update θ i (x κ))) (x (κ + 1)) -
        u i (q (Function.update θ i (x κ))) (x κ)) ≤ 0 :=
  proposition_7_1

/-- An implementable rule is weakly monotone in the type of every agent: Proposition 5.1 for every
agent (Börgers, p. 136). -/
theorem DSImplementable.weaklyMonotoneInEach {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} (h : DSImplementable u q) : WeaklyMonotoneInEach u q :=
  fun i θ => IncentiveCompatibility.proposition_5_1 (dsImplementable_iff_sections.1 h i θ)

/-- Proposition 7.2 without finiteness of `A` and boundedness of the type spaces. -/
theorem proposition_7_2_general {u : (i : ι) → A → Θ i → ℝ} {R : ι → A → A → Prop}
    (hR : ∀ i, IncentiveCompatibility.IsCompleteTransitive (R i))
    (h1 : ∀ i, IncentiveCompatibility.OneDimensional (u i) (R i)) (q : ((i : ι) → Θ i) → A) :
    (∃ t, IsDSIC u q t) ↔
      ∀ i θ, IncentiveCompatibility.MonotoneWrt (u i) (R i) (sectionRule q i θ) :=
  dsImplementable_iff_sections.trans (forall₂_congr fun i _ =>
    (IncentiveCompatibility.claim_5_6_equivalences (hR i) (h1 i) _).1)

/-- **Proposition 7.2** (Börgers, p. 132). Let `A` be finite and let every type space be bounded and
one-dimensional with respect to the order `R i` of the alternatives. There are transfers which make
`q` dominant strategy incentive-compatible if and only if, for every agent `i` and all types of the
others, `q` is monotone in the type of `i` with respect to `R i`. -/
theorem proposition_7_2 [Finite A] {u : (i : ι) → A → Θ i → ℝ} {R : ι → A → A → Prop}
    (hR : ∀ i, IncentiveCompatibility.IsCompleteTransitive (R i))
    (_hb : ∀ i, IncentiveCompatibility.BoundedTypeSpace (u i))
    (h1 : ∀ i, IncentiveCompatibility.OneDimensional (u i) (R i)) (q : ((i : ι) → Θ i) → A) :
    (∃ t, IsDSIC u q t) ↔
      ∀ i θ, IncentiveCompatibility.MonotoneWrt (u i) (R i) (sectionRule q i θ) :=
  proposition_7_2_general hR h1 q

/-! ## An instance: a public project -/

open Classical in
/-- An instance of Proposition 7.2 with two agents: types in `[0, 1]`, a project worth `θᵢ` to agent
`i`, carried out if the sum of the types is at least one. The hypotheses hold with the order
"project above no project", the rule is monotone and not constant, so that it is implementable. -/
theorem proposition_7_2_instance :
    let v : Bool → ℝ := fun a => if a = true then 1 else 0
    let u : (i : Fin 2) → Bool → Set.Icc (0 : ℝ) 1 → ℝ := fun _ =>
      IncentiveCompatibility.scaledUtility (Set.Icc 0 1) v
    let R : Fin 2 → Bool → Bool → Prop := fun _ a b => v b ≤ v a
    let q : (Fin 2 → Set.Icc (0 : ℝ) 1) → Bool := fun θ => decide ((1 : ℝ) ≤ θ 0 + θ 1)
    (∀ i, IncentiveCompatibility.IsCompleteTransitive (R i)) ∧
      (∀ i, IncentiveCompatibility.BoundedTypeSpace (u i)) ∧
      (∀ i, IncentiveCompatibility.OneDimensional (u i) (R i)) ∧
      (∀ i θ, IncentiveCompatibility.MonotoneWrt (u i) (R i) (sectionRule q i θ)) ∧
      Function.Surjective q ∧ DSImplementable u q := by
  intro v u R q
  have hR : ∀ i, IncentiveCompatibility.IsCompleteTransitive (R i) :=
    fun _ => IncentiveCompatibility.isCompleteTransitive_of_function v
  have h1 : ∀ i, IncentiveCompatibility.OneDimensional (u i) (R i) :=
    fun _ => IncentiveCompatibility.claim_5_6_linear_oneDimensional _ v
  have hm : ∀ i θ, IncentiveCompatibility.MonotoneWrt (u i) (R i) (sectionRule q i θ) := by
    intro i θ
    refine IncentiveCompatibility.claim_5_6_linear_monotone.2 fun x y hxy => ?_
    have hxy' : (x : ℝ) ≤ y := hxy
    have key : sectionRule q i θ x = true → sectionRule q i θ y = true := by
      fin_cases i <;> simp only [q, sectionRule, decide_eq_true_eq] <;> intro h
      · simp at h ⊢; linarith
      · simp at h ⊢; linarith
    by_cases hx : sectionRule q i θ x = true
    · simp [v, hx, key hx]
    · simp only [v, hx, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
  refine ⟨hR, fun _ => ⟨2, two_pos, fun a a' θ => ?_⟩, h1, hm, fun b => ?_,
    (proposition_7_2_general hR h1 q).2 hm⟩
  · have h0 := θ.2.1
    have h2 := θ.2.2
    cases a <;> cases a' <;> simp [u, v, IncentiveCompatibility.scaledUtility] <;>
      constructor <;> linarith
  · cases b
    · exact ⟨fun _ => ⟨0, by norm_num⟩, by simp [q]⟩
    · exact ⟨fun _ => ⟨1, by norm_num⟩, by simp [q]⟩

end Borgers.DominantDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Uniqueness of the transfers

Börgers, Proposition 7.3 (p. 132): on convex type spaces with convex utilities the transfers of a
dominant strategy incentive-compatible mechanism are determined by the decision rule up to a
function of the types of the others.

The printed statement inherits the gap of Proposition 5.8: a convex function may jump at the
boundary of its domain (`proposition_7_3_printed_false`). It holds if the utilities are also
continuous in the type, for which continuity along segments suffices, or if the type spaces are
open.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} [DecidableEq ι]

/-- If for every agent the transfers in the sense of Chapter 5 are unique up to a constant, then the
transfers of a dominant strategy mechanism are unique up to functions of the types of the
others. -/
theorem transfers_unique_of_sections {Θ : ι → Type*} {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ}
    (huniq : ∀ i (r : Θ i → A) (p p' : Θ i → ℝ),
      IncentiveCompatibility.IsIncentiveCompatible (u i) r p →
      (IncentiveCompatibility.IsIncentiveCompatible (u i) r p' ↔ ∃ c : ℝ, ∀ x, p' x = p x + c))
    (hIC : IsDSIC u q t) (t' : ι → ((i : ι) → Θ i) → ℝ) :
    IsDSIC u q t' ↔ ∀ i, ∃ τ : Others Θ i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ) := by
  have h := isDSIC_iff_sections.1 hIC
  constructor
  · intro h' i
    have h' := isDSIC_iff_sections.1 h'
    obtain ⟨τ, hτ⟩ := (exists_others_iff i fun θ => t' i θ - t i θ).1 fun θ x => by
      obtain ⟨c, hc⟩ := (huniq i _ _ _ (h i θ)).1 (h' i θ)
      have h1 := hc x
      have h2 := hc (θ i)
      simp only [sectionRule, Function.update_eq_self] at h1 h2
      linarith
    exact ⟨τ, fun θ => by linarith [hτ θ]⟩
  · intro h'
    refine isDSIC_iff_sections.2 fun i θ => ?_
    obtain ⟨τ, hτ⟩ := h' i
    exact (huniq i _ _ _ (h i θ)).2 ⟨τ (others i θ), fun x => by simp [sectionRule, hτ]⟩

variable {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- **Proposition 7.3** with the weakest continuity assumption: the utilities are convex in the type
and continuous along segments in the convex type spaces. -/
theorem proposition_7_3_segment {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    {u : (i : ι) → A → E i → ℝ} (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ∀ x ∈ S i, ∀ y ∈ S i,
      ContinuousOn (fun r : ℝ => u i a (AffineMap.lineMap x y r)) (Set.Icc 0 1))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t) (t' : ι → ((i : ι) → S i) → ℝ) :
    IsDSIC (fun i a (x : S i) => u i a x) q t' ↔
      ∀ i, ∃ τ : Others (fun i => S i) i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ) :=
  transfers_unique_of_sections (fun i _ _ p' hp =>
    IncentiveCompatibility.proposition_5_8_segment (hS i) (hconv i) (hcont i) hp p') hIC t'

variable [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
  [∀ i, ContinuousSMul ℝ (E i)]

/-- **Proposition 7.3** (Börgers, p. 132), corrected. Let every type space be a convex set and let
the utility of every alternative be a convex and continuous function of the type. If `(q, t)` is
dominant strategy incentive-compatible, then `(q, t')` is so if and only if for every agent `i`
there is a function `τᵢ` of the types of the others with `t'ᵢ θ = tᵢ θ + τᵢ θ₋ᵢ`. The type spaces
may lie in any topological vector spaces, not only in Euclidean ones. -/
theorem proposition_7_3 {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    {u : (i : ι) → A → E i → ℝ} (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ContinuousOn (u i a) (S i))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t) (t' : ι → ((i : ι) → S i) → ℝ) :
    IsDSIC (fun i a (x : S i) => u i a x) q t' ↔
      ∀ i, ∃ τ : Others (fun i => S i) i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ) :=
  transfers_unique_of_sections (fun i _ _ p' hp =>
    IncentiveCompatibility.proposition_5_8 (hS i) (hconv i) (hcont i) hp p') hIC t'

/-- **Proposition 7.3** as printed is true for open convex type spaces: no continuity assumption is
needed. -/
theorem proposition_7_3_isOpen {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    (hO : ∀ i, IsOpen (S i)) {u : (i : ι) → A → E i → ℝ}
    (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t) (t' : ι → ((i : ι) → S i) → ℝ) :
    IsDSIC (fun i a (x : S i) => u i a x) q t' ↔
      ∀ i, ∃ τ : Others (fun i => S i) i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ) :=
  transfers_unique_of_sections (fun i _ _ p' hp =>
    IncentiveCompatibility.proposition_5_8_isOpen (hS i) (hO i) (hconv i) hp p') hIC t'

omit [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)] in
/-- **Text of Section 7.2** (Börgers, p. 130), alternatives which are lotteries: with expected
utilities and convex sets of Bernoulli utilities the transfers are unique up to functions of the
types of the others. -/
theorem claim_7_2_lotteries {κ : Type*} [Fintype κ] {S : ι → Set (κ → ℝ)}
    (hS : ∀ i, Convex ℝ (S i))
    {q : ((i : ι) → S i) → IncentiveCompatibility.RichLottery κ} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i p (x : S i) => IncentiveCompatibility.richExpectedUtility p x) q t)
    (t' : ι → ((i : ι) → S i) → ℝ) :
    IsDSIC (fun i p (x : S i) => IncentiveCompatibility.richExpectedUtility p x) q t' ↔
      ∀ i, ∃ τ : Others (fun i => S i) i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ) :=
  transfers_unique_of_sections (fun i _ _ p' hp =>
    IncentiveCompatibility.claim_5_8_lotteries (hS i) hp p') hIC t'

/-! ## The printed statement fails -/

/-- The utilities of the counterexample: agent `0` is the agent of the counterexample to
Proposition 5.8 (alternative `true` is worth one unit to type `1` and nothing to the other types),
agent `1` is indifferent between all alternatives. -/
noncomputable def jumpUtility (i : Fin 2) (a : Bool) (x : ℝ) : ℝ :=
  if i = 0 then IncentiveCompatibility.revenueJumpUtility a x else 0

theorem jumpUtility_convexOn (i : Fin 2) (a : Bool) :
    ConvexOn ℝ (Set.Icc 0 1) (jumpUtility i a) := by
  fin_cases i
  · exact IncentiveCompatibility.revenueJumpUtility_convexOn a
  · exact convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1)

/-- The rule of the counterexample: alternative `true` for the type `1` of agent `0`. -/
noncomputable def jumpRule (θ : Fin 2 → Set.Icc (0 : ℝ) 1) : Bool := decide (1 ≤ (θ 0 : ℝ))

/-- The transfers of the counterexample: agent `0` pays `c` for alternative `true`. -/
noncomputable def jumpTransfer (c : ℝ) (i : Fin 2) (θ : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  if i = 0 ∧ 1 ≤ (θ 0 : ℝ) then c else 0

/-- Every price between zero and one implements the rule of the counterexample. -/
theorem jump_isDSIC {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    IsDSIC (fun i a (x : Set.Icc (0 : ℝ) 1) => jumpUtility i a x) jumpRule (jumpTransfer c) := by
  intro θ i x
  fin_cases i
  · have := IncentiveCompatibility.revenueJump_incentiveCompatible hc hc' (θ 0) x
    simpa [jumpUtility, jumpRule, jumpTransfer] using this
  · simp [jumpUtility, jumpTransfer]

/-- **Proposition 7.3** (Börgers, p. 132) is false as printed, without continuity: with two agents,
types in `[0, 1]`, two alternatives and utilities which are convex in the type, two mechanisms with
the same decision rule can differ by more than functions of the types of the others. -/
theorem proposition_7_3_printed_false :
    ¬ ∀ (A : Type) [Finite A] (S : Fin 2 → Set ℝ) (u : Fin 2 → A → ℝ → ℝ)
      (q : ((i : Fin 2) → S i) → A) (t t' : Fin 2 → ((i : Fin 2) → S i) → ℝ),
      (∀ i, Convex ℝ (S i)) → (∀ i a, ConvexOn ℝ (S i) (u i a)) →
      IsDSIC (fun i a (x : S i) => u i a x) q t →
      (IsDSIC (fun i a (x : S i) => u i a x) q t' ↔
        ∀ i, ∃ τ : Others (fun i => S i) i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ)) := by
  intro h
  obtain ⟨τ, hτ⟩ := (h Bool (fun _ => Set.Icc 0 1) jumpUtility jumpRule _ _
    (fun _ => convex_Icc 0 1) jumpUtility_convexOn (jump_isDSIC le_rfl zero_le_one)).1
    (jump_isDSIC zero_le_one le_rfl) 0
  let θ : Fin 2 → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, le_rfl, zero_le_one⟩
  have h0 := hτ θ
  have h1 := hτ (Function.update θ 0 ⟨1, zero_le_one, le_rfl⟩)
  rw [others_update] at h1
  norm_num [jumpTransfer, θ] at h0 h1
  linarith

end Borgers.DominantDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficient decision rules and Vickrey-Clarke-Groves mechanisms

Börgers, Section 7.3 (pp. 132-134) and Problems (a) and (b) of Section 7.7 (p. 140).

* `proposition_7_4`: VCG mechanisms are dominant strategy incentive-compatible.
* `equation_7_1`: the payment differences are the externality on the other agents.
* `corollary_7_1`: with convex type spaces and utilities that are convex *and continuous* in the
  type, every dominant strategy incentive-compatible mechanism with an efficient rule is a VCG
  mechanism. Without continuity this is false (`corollary_7_1_printed_false`).
* `problem_7_a`: efficient rules are cyclically monotone, proved directly.
* `problem_7_b`: the payments for agents with utility `uᵢ(a, θᵢ) - μᵢ(tᵢ)`.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]

/-! ## VCG mechanisms -/

/-- Total utility from the alternative `a` after a change of the type of agent `i` to `x`. -/
theorem sum_update_type (u : (i : ι) → A → Θ i → ℝ) (θ : (i : ι) → Θ i) (i : ι) (x : Θ i) (a : A) :
    ∑ j, u j a (Function.update θ i x j) =
      u i a x + ∑ j ∈ Finset.univ.erase i, u j a (θ j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

/-- Total utility split into the utility of agent `i` and that of the others. -/
theorem sum_split_type (u : (i : ι) → A → Θ i → ℝ) (θ : (i : ι) → Θ i) (i : ι) (a : A) :
    ∑ j, u j a (θ j) = u i a (θ i) + ∑ j ∈ Finset.univ.erase i, u j a (θ j) :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

/-- The first display of the proof of Proposition 7.4 (Börgers, p. 133): in a VCG mechanism, the
utility of agent `i` from the report `x` is the total utility from the resulting alternative at the
true types, minus a term which does not depend on the report. -/
theorem vcg_report_utility {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} {i : ι} {τ : Others Θ i → ℝ}
    (hτ : ∀ θ, t i θ = -∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) + τ (others i θ))
    (θ : (i : ι) → Θ i) (x : Θ i) :
    u i (q (Function.update θ i x)) (θ i) - t i (Function.update θ i x) =
      ∑ j, u j (q (Function.update θ i x)) (θ j) - τ (others i θ) := by
  have h : ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (Function.update θ i x j) =
      ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (θ j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hτ, others_update, h, sum_split_type u θ i]
  ring

/-- **Proposition 7.4** (Börgers, p. 133). VCG mechanisms are dominant strategy
incentive-compatible. -/
theorem proposition_7_4 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} (h : IsVCG u q t) : IsDSIC u q t := by
  intro θ i x
  obtain ⟨τ, hτ⟩ := h.2 i
  have h1 := vcg_report_utility hτ θ x
  have h2 := vcg_report_utility hτ θ (θ i)
  rw [Function.update_eq_self] at h2
  rw [h1, h2]
  exact sub_le_sub_right (h.1 θ _) _

omit [DecidableEq ι] in
/-- With finitely many alternatives there is an efficient decision rule. -/
theorem exists_isEfficient [Finite A] [Nonempty A] (u : (i : ι) → A → Θ i → ℝ) :
    ∃ q, IsEfficient u q := by
  have h : ∀ θ : (i : ι) → Θ i, ∃ a, ∀ b, ∑ i, u i b (θ i) ≤ ∑ i, u i a (θ i) :=
    fun θ => Finite.exists_max fun a => ∑ i, u i a (θ i)
  choose q hq using h
  exact ⟨q, hq⟩

/-- Every efficient rule has a VCG mechanism, for any choice of the functions `τᵢ`
(Börgers, p. 133). -/
theorem isVCG_of_efficient {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    (h : IsEfficient u q) (τ : (i : ι) → Others Θ i → ℝ) :
    IsVCG u q fun i θ => -∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) + τ i (others i θ) :=
  ⟨h, fun i => ⟨τ i, fun _ => rfl⟩⟩

/-- **Text of Section 7.3** (Börgers, p. 134): efficient decision rules can be implemented by a
dominant strategy incentive-compatible mechanism. (The book refers to Proposition 7.3; it is
Proposition 7.4.) -/
theorem claim_7_3_efficient_implementable {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    (h : IsEfficient u q) : DSImplementable u q :=
  ⟨_, proposition_7_4 (isVCG_of_efficient h fun _ _ => 0)⟩

/-- **Display (7.1)** (Börgers, p. 134): the payment of agent `i` after a true report minus the
payment after the report `x` is minus the difference of the total utilities of the others. The text
calls this the difference of the payments that the agent "receives"; with its sign it is the
difference of the payments that the agent *makes*. -/
theorem equation_7_1 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} (h : HasVCGTransfers u q t) (θ : (i : ι) → Θ i) (i : ι)
    (x : Θ i) :
    t i θ - t i (Function.update θ i x) = -(∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) -
      ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (θ j)) := by
  obtain ⟨τ, hτ⟩ := h i
  have h1 : ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (Function.update θ i x j) =
      ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (θ j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hτ, hτ, others_update, h1]
  ring

/-- **Text after (7.1)** (Börgers, p. 134): by a false report the net receipts `-tᵢ` of agent `i`
fall by exactly the loss which the changed decision causes to the other agents. -/
theorem claim_7_3_externality {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} (h : HasVCGTransfers u q t) (θ : (i : ι) → Θ i) (i : ι)
    (x : Θ i) :
    -t i θ - -t i (Function.update θ i x) = ∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) -
      ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (θ j) := by
  linarith [equation_7_1 h θ i x]

/-- Adding functions of the types of the others to VCG transfers gives VCG transfers: the last step
of the proof of Corollary 7.1 (Börgers, p. 134). -/
theorem HasVCGTransfers.add {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t t' : ι → ((i : ι) → Θ i) → ℝ} (h : HasVCGTransfers u q t)
    (h' : ∀ i, ∃ τ : Others Θ i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ)) :
    HasVCGTransfers u q t' := by
  intro i
  obtain ⟨τ, hτ⟩ := h i
  obtain ⟨σ, hσ⟩ := h' i
  exact ⟨fun η => τ η + σ η, fun θ => by rw [hσ, hτ]; ring⟩

/-! ## Uniqueness: Corollary 7.1 -/

/-- If the transfers of dominant strategy mechanisms with the efficient rule `q` are unique up to
functions of the types of the others, then all these mechanisms are VCG mechanisms. -/
theorem vcg_of_transfers_unique {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    (hq : IsEfficient u q)
    (huniq : ∀ t t' : ι → ((i : ι) → Θ i) → ℝ, IsDSIC u q t → IsDSIC u q t' →
      ∀ i, ∃ τ : Others Θ i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ))
    {t : ι → ((i : ι) → Θ i) → ℝ} (hIC : IsDSIC u q t) : IsVCG u q t :=
  have h0 := isVCG_of_efficient hq fun _ _ => 0
  ⟨hq, h0.2.add (huniq _ t (proposition_7_4 h0) hIC)⟩

variable {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- **Corollary 7.1** with continuity along segments only. -/
theorem corollary_7_1_segment {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    {u : (i : ι) → A → E i → ℝ} (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ∀ x ∈ S i, ∀ y ∈ S i,
      ContinuousOn (fun r : ℝ => u i a (AffineMap.lineMap x y r)) (Set.Icc 0 1))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t)
    (hq : IsEfficient (fun i a (x : S i) => u i a x) q) :
    IsVCG (fun i a (x : S i) => u i a x) q t :=
  vcg_of_transfers_unique hq
    (fun _ t' h h' => (proposition_7_3_segment hS hconv hcont h t').1 h') hIC

variable [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
  [∀ i, ContinuousSMul ℝ (E i)]

/-- **Corollary 7.1** (Börgers, p. 134), corrected. Let every type space be a convex set and let the
utility of every alternative be a convex and continuous function of the type. If `(q, t)` is
dominant strategy incentive-compatible and `q` is efficient, then `(q, t)` is a VCG mechanism. -/
theorem corollary_7_1 {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    {u : (i : ι) → A → E i → ℝ} (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ContinuousOn (u i a) (S i))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t)
    (hq : IsEfficient (fun i a (x : S i) => u i a x) q) :
    IsVCG (fun i a (x : S i) => u i a x) q t :=
  vcg_of_transfers_unique hq
    (fun _ t' h h' => (proposition_7_3 hS hconv hcont h t').1 h') hIC

/-- **Corollary 7.1** as printed is true for open convex type spaces. -/
theorem corollary_7_1_isOpen {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    (hO : ∀ i, IsOpen (S i)) {u : (i : ι) → A → E i → ℝ}
    (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t)
    (hq : IsEfficient (fun i a (x : S i) => u i a x) q) :
    IsVCG (fun i a (x : S i) => u i a x) q t :=
  vcg_of_transfers_unique hq
    (fun _ t' h h' => (proposition_7_3_isOpen hS hO hconv h t').1 h') hIC

/-- The rule of the counterexample to Proposition 7.3 is efficient. -/
theorem jumpRule_isEfficient :
    IsEfficient (fun i a (x : Set.Icc (0 : ℝ) 1) => jumpUtility i a x) jumpRule := by
  intro θ a
  by_cases h : 1 ≤ (θ 0 : ℝ) <;> cases a <;>
    simp [jumpUtility, jumpRule, IncentiveCompatibility.revenueJumpUtility, h]

/-- **Corollary 7.1** (Börgers, p. 134) is false as printed, without continuity: with two agents,
types in `[0, 1]` and utilities which are convex in the type, there is a dominant strategy
incentive-compatible mechanism with an efficient rule which is not a VCG mechanism. -/
theorem corollary_7_1_printed_false :
    ¬ ∀ (A : Type) [Finite A] (S : Fin 2 → Set ℝ) (u : Fin 2 → A → ℝ → ℝ)
      (q : ((i : Fin 2) → S i) → A) (t : Fin 2 → ((i : Fin 2) → S i) → ℝ),
      (∀ i, Convex ℝ (S i)) → (∀ i a, ConvexOn ℝ (S i) (u i a)) →
      IsDSIC (fun i a (x : S i) => u i a x) q t →
      IsEfficient (fun i a (x : S i) => u i a x) q →
      IsVCG (fun i a (x : S i) => u i a x) q t := by
  intro h
  obtain ⟨τ, hτ⟩ := (h Bool (fun _ => Set.Icc 0 1) jumpUtility jumpRule _
    (fun _ => convex_Icc 0 1) jumpUtility_convexOn (jump_isDSIC zero_le_one le_rfl)
    jumpRule_isEfficient).2 0
  let θ : Fin 2 → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, le_rfl, zero_le_one⟩
  have h0 := hτ θ
  have h1 := hτ (Function.update θ 0 ⟨1, zero_le_one, le_rfl⟩)
  rw [others_update] at h1
  have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  norm_num [jumpTransfer, jumpUtility, θ, he] at h0 h1
  linarith

/-! ## The second price auction -/

omit [Fintype ι] in
/-- The utilities in the allocation of one good: the alternative is the agent who gets the good. -/
def goodUtility (i : ι) (a : ι) (x : ℝ) : ℝ := if a = i then x else 0

theorem sum_goodUtility (θ : ι → ℝ) (a : ι) : ∑ i, goodUtility i a (θ i) = θ a := by
  simp [goodUtility]

/-- **Text of Section 7.3** (Börgers, p. 133): special cases of VCG mechanisms are in Chapter 4. The
second price auction is one: the good goes to an agent with the highest value, who pays the highest
value of the other agents, and nobody else pays. -/
theorem claim_7_3_second_price {q : (ι → ℝ) → ι} (hq : ∀ (θ : ι → ℝ) j, θ j ≤ θ (q θ)) :
    IsVCG (Θ := fun _ => ℝ) (fun i a x => goodUtility i a x) q
      (fun i θ => if q θ = i then ⨆ j : {j : ι // j ≠ i}, θ j else 0) := by
  refine ⟨fun θ a => ?_, fun i => ⟨fun η => ⨆ j, η j, fun θ => ?_⟩⟩
  · rw [sum_goodUtility, sum_goodUtility]
    exact hq θ a
  · have hs := sum_split_type (fun i a x => goodUtility i a x) θ i (q θ)
    rw [sum_goodUtility] at hs
    simp only [others]
    by_cases h : q θ = i
    · have h0 : ∑ j ∈ Finset.univ.erase i, goodUtility j (q θ) (θ j) = 0 := by
        rw [h] at hs ⊢
        simp only [goodUtility, ↓reduceIte] at hs ⊢
        linarith
      rw [h0]
      simp [h]
    · simp only [goodUtility, h, ↓reduceIte, zero_add] at hs ⊢
      rw [← hs]
      have : Nonempty {j : ι // j ≠ i} := ⟨⟨q θ, h⟩⟩
      have h1 : ⨆ j : {j : ι // j ≠ i}, θ j = θ (q θ) :=
        le_antisymm (ciSup_le fun j => hq θ j)
          (le_ciSup (f := fun j : {j : ι // j ≠ i} => θ j) (Set.finite_range _).bddAbove ⟨q θ, h⟩)
      rw [h1]
      ring

/-! ## Problems (a) and (b) -/

/-- **Problem (a)** (Börgers, p. 140): a direct proof that efficient decision rules are cyclically
monotone in the type of every agent. By efficiency at the type `x (κ + 1)`, each term of the sum is
at most the increase of the total utility along the sequence, and these increases add up to zero. -/
theorem problem_7_a {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} (h : IsEfficient u q)
    (i : ι) (θ : (i : ι) → Θ i) :
    IncentiveCompatibility.CyclicallyMonotone (u i) (sectionRule q i θ) := by
  intro k x hx
  let G : ℕ → ℝ := fun κ => u i (sectionRule q i θ (x κ)) (x κ) +
    ∑ j ∈ Finset.univ.erase i, u j (sectionRule q i θ (x κ)) (θ j)
  have hstep : ∀ κ ∈ Finset.range k, u i (sectionRule q i θ (x κ)) (x (κ + 1)) -
      u i (sectionRule q i θ (x κ)) (x κ) ≤ G (κ + 1) - G κ := by
    intro κ _
    have := h (Function.update θ i (x (κ + 1))) (sectionRule q i θ (x κ))
    rw [sum_update_type, sum_update_type] at this
    simp only [G]
    simp only [sectionRule] at this ⊢
    linarith
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_range_sub]
  simp [G, hx]

/-- The route proposed on p. 134: with Proposition 7.1, Problem (a) shows again that efficient
decision rules are implementable, without an explicit mechanism. -/
theorem problem_7_a_implementable {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    (h : IsEfficient u q) : DSImplementable u q :=
  dsImplementable_iff_sections.2 fun i θ =>
    (IncentiveCompatibility.proposition_5_2 (u i) _).2 (problem_7_a h i θ)

/-- **Problem (b)** (Börgers, p. 140). Let the preferences be `uᵢ(a, θᵢ) - μᵢ(tᵢ)` with strictly
increasing `μᵢ` from the real line onto the real line. The payments `μᵢ⁻¹(pᵢ θ)`, where `p` are the
payments of any VCG mechanism, make the efficient rule dominant strategy incentive-compatible. -/
theorem problem_7_b {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {p : ι → ((i : ι) → Θ i) → ℝ} (hp : IsVCG u q p) {μ : ι → ℝ → ℝ} (hμ : ∀ i, StrictMono (μ i))
    (hsurj : ∀ i, Function.Surjective (μ i)) :
    let t : ι → ((i : ι) → Θ i) → ℝ := fun i θ =>
      ((hμ i).orderIsoOfSurjective (μ i) (hsurj i)).symm (p i θ)
    ∀ θ i (x : Θ i), u i (q (Function.update θ i x)) (θ i) - μ i (t i (Function.update θ i x)) ≤
      u i (q θ) (θ i) - μ i (t i θ) := by
  intro t θ i x
  have key : ∀ θ, μ i (t i θ) = p i θ := fun θ =>
    ((hμ i).orderIsoOfSurjective (μ i) (hsurj i)).apply_symm_apply (p i θ)
  rw [key, key]
  exact proposition_7_4 hp θ i x

/-- **Problem (b)**, without surjectivity: it is enough that the payments of some VCG mechanism are
values of the functions `μᵢ`. -/
theorem problem_7_b_range {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {p : ι → ((i : ι) → Θ i) → ℝ} (hp : IsVCG u q p) {μ : ι → ℝ → ℝ}
    (hrange : ∀ i θ, p i θ ∈ Set.range (μ i)) :
    ∃ t : ι → ((i : ι) → Θ i) → ℝ, (∀ i θ, μ i (t i θ) = p i θ) ∧
      ∀ θ i (x : Θ i), u i (q (Function.update θ i x)) (θ i) -
        μ i (t i (Function.update θ i x)) ≤ u i (q θ) (θ i) - μ i (t i θ) := by
  choose t ht using hrange
  exact ⟨t, ht, fun θ i x => by rw [ht, ht]; exact proposition_7_4 hp θ i x⟩

/-- **Problem (b)** needs a condition on the range of `μᵢ`: strict monotonicity, which is all that
the book assumes, is not enough. If `μᵢ` is the arc tangent, disutilities of payments differ by less
than four, and an efficient rule which requires a difference of at least four cannot be
implemented. -/
theorem problem_7_b_onto_needed :
    let u : Fin 2 → Bool → Bool → ℝ := fun i a x =>
      if i = 0 then (if a = true then (if x = true then 6 else 4) else 0)
      else if a = true then 0 else 5
    let q : (Fin 2 → Bool) → Bool := fun θ => θ 0
    StrictMono Real.arctan ∧ IsEfficient u q ∧ ¬ ∃ t : Fin 2 → (Fin 2 → Bool) → ℝ,
      ∀ θ i (x : Bool), u i (q (Function.update θ i x)) (θ i) -
        Real.arctan (t i (Function.update θ i x)) ≤ u i (q θ) (θ i) - Real.arctan (t i θ) := by
  intro u q
  refine ⟨Real.arctan_strictMono, fun θ a => ?_, ?_⟩
  · cases h : θ 0 <;> cases a <;> simp [Fin.sum_univ_two, u, q, h] <;> norm_num
  · rintro ⟨t, ht⟩
    have h := ht (fun _ => false) 0 true
    simp only [u, q, ↓reduceIte, Function.update_self, Bool.false_eq_true] at h
    have h1 := Real.arctan_lt_pi_div_two (t 0 (Function.update (fun _ => false) 0 true))
    have h2 := Real.neg_pi_div_two_lt_arctan (t 0 fun _ => false)
    have h3 := Real.pi_le_four
    linarith

end Borgers.DominantDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Relation to the Groves mechanisms of Mas-Colell, Whinston and Green

The definitions of Chapter 7 of Börgers and of Section 23.C of MWG agree up to the sign of the
transfers: MWG's transfers are received, those of Börgers are paid. With this, Green and Laffont's
theorem (MWG, Proposition 23.C.5) gives Corollary 7.1 on the unrestricted domain, and MWG's
Proposition 23.C.6 gives an impossibility result for balanced budgets.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- Efficiency in Definition 7.3 is condition (23.C.7) of MWG. -/
theorem isEfficient_iff_efficientProject [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} :
    IsEfficient u q ↔ MWG.MechanismDesign.EfficientProject u q := Iff.rfl

/-- Dominant strategy incentive compatibility is strategy-proofness in the quasilinear environment
of MWG, with received transfers `-t`. -/
theorem isDSIC_iff_strategyProof {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} :
    IsDSIC u q t ↔ MWG.MechanismDesign.StrategyProof
      (MWG.MechanismDesign.qlU u fun _ => 0) (fun θ => (q θ, fun i => -t i θ)) := by
  simp only [IsDSIC, MWG.MechanismDesign.StrategyProof, MWG.MechanismDesign.qlU, zero_add,
    sub_eq_add_neg]
  exact ⟨fun h i θ x => h θ i x, fun h θ i x => h i θ x⟩

/-- VCG transfers are the Groves transfers of MWG with the opposite sign. -/
theorem hasVCGTransfers_iff_groves [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} :
    HasVCGTransfers u q t ↔ ∃ h : (i : ι) → ((j : ι) → Θ j) → ℝ,
      MWG.MechanismDesign.IndepOwn h ∧
        ∀ θ i, -t i θ = MWG.MechanismDesign.grovesTransfer u q h θ i := by
  constructor
  · intro H
    choose τ hτ using H
    refine ⟨fun i θ => -τ i (others i θ), fun i θ x => by simp, fun θ i => ?_⟩
    simp only [MWG.MechanismDesign.grovesTransfer, hτ i θ]
    ring
  · rintro ⟨h, hh, ht⟩ i
    obtain ⟨τ, hτ⟩ := (exists_others_iff i (h i)).1 (hh i)
    refine ⟨fun η => -τ η, fun θ => ?_⟩
    have := ht θ i
    simp only [MWG.MechanismDesign.grovesTransfer, hτ θ] at this
    linarith

/-- **Corollary 7.1 on the unrestricted domain** (Green and Laffont): if every vector of utilities
of the alternatives is possible for every agent, then every dominant strategy incentive-compatible
mechanism with an efficient rule is a VCG mechanism. Neither finiteness of `A` nor any structure of
the type spaces is needed. -/
theorem corollary_7_1_unrestricted [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ}
    (hIC : IsDSIC u q t) (hq : IsEfficient u q) : IsVCG u q t := by
  obtain ⟨h, hh, ht⟩ := MWG.MechanismDesign.proposition_23_C_5 (fun _ => 0) hu hq
    (isDSIC_iff_strategyProof.1 hIC)
  exact ⟨hq, hasVCGTransfers_iff_groves.2 ⟨h, hh, fun θ i => congrFun (ht θ) i⟩⟩

/-- On the unrestricted domain with at least two agents and two alternatives no efficient rule can
be implemented in dominant strategies with a balanced budget (Green and Laffont; MWG, Proposition
23.C.6): the welfare of an efficient rule is never of the form in Proposition 7.10. -/
theorem no_balanced_dsic_unrestricted [Fintype ι] (hN : 2 ≤ Fintype.card ι) {a b : A} (hab : a ≠ b)
    {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A}
    (hq : IsEfficient u q) : ¬ ∃ t, IsDSIC u q t ∧ IsBudgetBalanced t := by
  rintro ⟨t, hIC, hb⟩
  refine MWG.MechanismDesign.proposition_23_C_6 hN hab (fun _ => 0) hu hq
    (isDSIC_iff_strategyProof.1 hIC) fun θ => ?_
  simp [hb θ]

/-- An instance of the condition of Proposition 7.10 (MWG, Exercise 23.C.10(b)): with at least three
agents and utilities `gᵢ(θᵢ) a - a² / 2` of a real decision `a`, the efficient rule is the mean of
the `gᵢ(θᵢ)`, and it is implementable in dominant strategies with a balanced budget. -/
theorem balanced_quadratic_instance [Fintype ι] (hN : 3 ≤ Fintype.card ι)
    (g : (i : ι) → Θ i → ℝ) :
    IsEfficient (MWG.MechanismDesign.quadV g) (fun θ => (∑ i, g i (θ i)) / Fintype.card ι) ∧
      ∃ t, IsDSIC (MWG.MechanismDesign.quadV g) (fun θ => (∑ i, g i (θ i)) / Fintype.card ι) t ∧
        IsBudgetBalanced t := by
  obtain ⟨h, t, ht, hb⟩ := MWG.MechanismDesign.exercise_23_C_10b hN g fun _ => 0
  refine ⟨h, fun i θ => -t θ i, isDSIC_iff_strategyProof.2 (by simpa using ht), fun θ => ?_⟩
  simp [hb θ]

end Borgers.DominantDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Positive association of differences and affine maximisers

Börgers, Section 7.4 (pp. 134-137).

* `proposition_7_5`: weak monotonicity in every type implies positive association of differences
  (PAD); with Proposition 5.1, implementable rules satisfy PAD.
* `proposition_7_7_converse`: the easy half of Roberts' theorem. Rules which maximise
  `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over their range, with weights `kᵢ ≥ 0` that are not all zero,
  satisfy PAD.
* `proposition_7_8`: such rules are implementable if all weights are positive, with the payments
  (7.2).
* `proposition_7_8_iff`, `proposition_7_8_iff_unrestricted`: with weights `kᵢ ≥ 0` the rule is
  implementable if and only if it is implementable (on the unrestricted domain: weakly monotone) in
  the type of every agent with weight zero. These agents can only influence how ties are broken.
* `proposition_7_8_lexicographic`: ties may be broken by further criteria of the same form.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*}

/-! ## Weak monotonicity implies PAD -/

/-- **Proposition 7.5** (Börgers, p. 135). If `q` is weakly monotone in the type of every agent,
then it satisfies positive association of differences. The types are changed one agent after
the other. -/
theorem proposition_7_5 [Finite ι] [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} (h : WeaklyMonotoneInEach u q) : SatisfiesPAD u q := by
  classical
  have := Fintype.ofFinite ι
  intro θ θ' a ha hd
  have key : ∀ s : Finset ι, q (fun j => if j ∈ s then θ' j else θ j) = a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ha
    | insert i s hi ih =>
      set η : (j : ι) → Θ j := fun j => if j ∈ s then θ' j else θ j with hη
      have e1 : (fun j => if j ∈ insert i s then θ' j else θ j) = Function.update η i (θ' i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hη, hj]
      have e2 : Function.update η i (θ i) = η := by
        rw [Function.update_eq_self_iff]
        simp [hη, hi]
      rw [e1]
      by_contra hb
      have h1 := h i η (θ i) (θ' i)
      simp only [sectionRule, e2, ih] at h1
      linarith [hd i _ hb]
  simpa using key Finset.univ

/-- Implementable rules satisfy PAD: Propositions 5.1 and 7.5 (Börgers, p. 136). -/
theorem claim_7_4_pad_necessary [Finite ι] [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} (h : DSImplementable u q) : SatisfiesPAD u q :=
  proposition_7_5 h.weaklyMonotoneInEach

/-- On the unrestricted domain, weak monotonicity in the type of every agent is necessary and
sufficient for implementability in dominant strategies: Proposition 5.7 for every agent. -/
theorem dsImplementable_iff_weaklyMonotoneInEach [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) (q : ((i : ι) → Θ i) → A) :
    DSImplementable u q ↔ WeaklyMonotoneInEach u q :=
  ⟨DSImplementable.weaklyMonotoneInEach, fun h => dsImplementable_iff_sections.2 fun i θ =>
    IncentiveCompatibility.proposition_5_7_unrestricted (hu i) (h i θ)⟩

/-! ## Flexible rules -/

/-- **Text after Definition 7.6** (Börgers, p. 135): there are flexible rules only if there are at
least three alternatives. -/
theorem claim_7_4_three_alternatives {q : ((i : ι) → Θ i) → A} (h : IsFlexible q) :
    3 ≤ ENat.card A := by
  refine le_trans h ?_
  rw [← Set.encard_univ]
  exact Set.encard_le_encard (Set.subset_univ _)

/-- A rule with three different values is flexible. -/
theorem isFlexible_of_three {q : ((i : ι) → Θ i) → A} {a b c : A} (ha : a ∈ Set.range q)
    (hb : b ∈ Set.range q) (hc : c ∈ Set.range q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsFlexible q := by
  have h3 : ({a, b, c} : Set A).encard = 3 :=
    Set.encard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  unfold IsFlexible
  rw [← h3]
  refine Set.encard_le_encard ?_
  rintro x (rfl | rfl | rfl) <;> assumption

/-- A flexible rule has two different values. -/
theorem IsFlexible.exists_ne {q : ((i : ι) → Θ i) → A} (h : IsFlexible q) (a : A) :
    ∃ b ∈ Set.range q, b ≠ a := by
  refine Set.exists_ne_of_one_lt_encard (lt_of_lt_of_le ?_ h) a
  norm_num

/-! ## Affine maximisers satisfy PAD -/

variable [Fintype ι]

/-- The difference of the weighted criterion between two alternatives. -/
theorem weightedWelfare_sub (u : (i : ι) → A → Θ i → ℝ) (k : ι → ℝ) (F : A → ℝ)
    (θ : (i : ι) → Θ i) (a b : A) :
    weightedWelfare u k F θ a - weightedWelfare u k F θ b =
      ∑ i, k i * (u i a (θ i) - u i b (θ i)) + (F a - F b) := by
  simp only [weightedWelfare, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Proposition 7.7** (Börgers, p. 136), the direction from the maximisation to PAD, for the
corrected statement. A rule which maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over its range, with weights
`kᵢ ≥ 0` that are not all zero, satisfies PAD. It need not be flexible, `A` may be infinite and the
domain may be restricted. -/
theorem proposition_7_7_converse {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {k : ι → ℝ} {F : A → ℝ} (hk : ∀ i, 0 ≤ k i) (hpos : ∃ i, 0 < k i)
    (h : IsAffineMaximizerOn u q (Set.range q) k F) : SatisfiesPAD u q := by
  rintro θ θ' _ rfl hd
  by_contra hne
  have h1 := h θ (q θ') ⟨θ', rfl⟩
  have h2 := h θ' (q θ) ⟨θ, rfl⟩
  have e1 := weightedWelfare_sub u k F θ (q θ) (q θ')
  have e2 := weightedWelfare_sub u k F θ' (q θ) (q θ')
  obtain ⟨i₀, hi₀⟩ := hpos
  have h3 : ∑ i, k i * (u i (q θ) (θ i) - u i (q θ') (θ i)) <
      ∑ i, k i * (u i (q θ) (θ' i) - u i (q θ') (θ' i)) :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hd i _ hne).le (hk i))
      ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hd i₀ _ hne) hi₀⟩
  linarith

/-- **Text after Proposition 7.7** (Börgers, p. 136), the example of a status quo `s`: if the bias
is `z` for `s` and zero for the other alternatives, then an alternative other than `s` is chosen
only if its weighted welfare exceeds that of `s` by at least `z`. -/
theorem claim_7_4_status_quo {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {k : ι → ℝ}
    {F : A → ℝ} {s : A} {z : ℝ} (hs : F s = z) (h0 : ∀ a, a ≠ s → F a = 0)
    (h : IsAffineMaximizerOn u q Set.univ k F) (θ : (i : ι) → Θ i) (hθ : q θ ≠ s) :
    ∑ i, k i * u i s (θ i) + z ≤ ∑ i, k i * u i (q θ) (θ i) := by
  have := h θ s (Set.mem_univ s)
  simp only [weightedWelfare, hs, h0 _ hθ] at this
  linarith

/-! ## Proposition 7.8 -/

variable [DecidableEq ι]

/-- **Display (7.2)** (Börgers, p. 136): the payment of agent `i` for a rule which maximises the
weighted criterion. -/
noncomputable def affineTransfer (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (k : ι → ℝ)
    (F : A → ℝ) (i : ι) (θ : (i : ι) → Θ i) : ℝ :=
  -(1 / k i) * (∑ j ∈ Finset.univ.erase i, k j * u j (q θ) (θ j) + F (q θ))

/-- **Displays (7.3) and (7.4)** (Börgers, p. 137): with the payments (7.2), the utility of agent
`i` from the report `x`, multiplied by the weight `kᵢ`, is the weighted criterion at the true
types. -/
theorem equation_7_4 (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) {k : ι → ℝ}
    (F : A → ℝ) {i : ι} (hi : k i ≠ 0) (θ : (i : ι) → Θ i) (x : Θ i) :
    k i * (u i (q (Function.update θ i x)) (θ i) -
      affineTransfer u q k F i (Function.update θ i x)) =
      weightedWelfare u k F θ (q (Function.update θ i x)) := by
  have h : ∑ j ∈ Finset.univ.erase i,
      k j * u j (q (Function.update θ i x)) (Function.update θ i x j) =
      ∑ j ∈ Finset.univ.erase i, k j * u j (q (Function.update θ i x)) (θ j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [affineTransfer, h, weightedWelfare, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  field_simp
  ring

/-- The step from (7.4) to the conclusion (Börgers, p. 137), for one agent: with the payments (7.2)
an agent with positive weight reports the true type. -/
theorem affine_section_incentiveCompatible {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {k : ι → ℝ} {F : A → ℝ} (h : IsAffineMaximizerOn u q (Set.range q) k F) {i : ι}
    (hi : 0 < k i) (θ : (i : ι) → Θ i) (x : Θ i) :
    u i (q (Function.update θ i x)) (θ i) - affineTransfer u q k F i (Function.update θ i x) ≤
      u i (q θ) (θ i) - affineTransfer u q k F i θ := by
  have h1 := equation_7_4 u q F hi.ne' θ x
  have h2 := equation_7_4 u q F hi.ne' θ (θ i)
  rw [Function.update_eq_self] at h2
  refine le_of_mul_le_mul_left ?_ hi
  rw [h1, h2]
  exact h θ _ ⟨_, rfl⟩

/-- **Proposition 7.8** (Börgers, pp. 136-137). A rule which maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` with
positive weights `kᵢ` is dominant strategy incentive-compatible with the payments (7.2). It is
enough that the maximum is over the range of the rule. -/
theorem proposition_7_8 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {k : ι → ℝ}
    {F : A → ℝ} (hk : ∀ i, 0 < k i) (h : IsAffineMaximizerOn u q (Set.range q) k F) :
    IsDSIC u q (affineTransfer u q k F) :=
  fun θ i x => affine_section_incentiveCompatible h (hk i) θ x

/-- **Proposition 7.8** as printed: positive weights and the maximum over all alternatives. -/
theorem proposition_7_8_printed {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {k : ι → ℝ}
    {F : A → ℝ} (hk : ∀ i, 0 < k i) (h : IsAffineMaximizerOn u q Set.univ k F) :
    ∃ t, IsDSIC u q t :=
  ⟨_, proposition_7_8 hk fun θ a _ => h θ a (Set.mem_univ a)⟩

/-- **Proposition 7.8 with nonnegative weights.** A rule which maximises the weighted criterion over
its range is implementable if and only if it is implementable, in the sense of Chapter 5, in the
type of every agent with weight zero. Such an agent does not affect the criterion, but his report
can affect the choice among several maximisers. -/
theorem proposition_7_8_iff {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {k : ι → ℝ}
    {F : A → ℝ} (hk : ∀ i, 0 ≤ k i) (h : IsAffineMaximizerOn u q (Set.range q) k F) :
    DSImplementable u q ↔
      ∀ i, k i = 0 → ∀ θ, IncentiveCompatibility.Implementable (u i) (sectionRule q i θ) := by
  rw [dsImplementable_iff_sections]
  refine ⟨fun H i _ => H i, fun H i θ => ?_⟩
  rcases (hk i).eq_or_lt with h0 | h0
  · exact H i h0.symm θ
  · refine ⟨sectionRule (affineTransfer u q k F i) i θ, fun x y => ?_⟩
    simpa [sectionRule] using
      affine_section_incentiveCompatible h h0 (Function.update θ i x) y

/-- **Proposition 7.8 with nonnegative weights on the unrestricted domain.** The exact condition on
the tie-breaking is weak monotonicity in the type of every agent with weight zero. -/
theorem proposition_7_8_iff_unrestricted {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u)
    {q : ((i : ι) → Θ i) → A} {k : ι → ℝ} {F : A → ℝ} (hk : ∀ i, 0 ≤ k i)
    (h : IsAffineMaximizerOn u q (Set.range q) k F) :
    DSImplementable u q ↔
      ∀ i, k i = 0 → ∀ θ, IncentiveCompatibility.WeaklyMonotone (u i) (sectionRule q i θ) :=
  (proposition_7_8_iff hk h).trans <| forall₃_congr fun i _ _ =>
    ⟨IncentiveCompatibility.proposition_5_1,
      IncentiveCompatibility.proposition_5_7_unrestricted (hu i)⟩

/-- A sufficient condition on the tie-breaking: the decision does not depend on the reports of
agents with weight zero. -/
theorem proposition_7_8_ignoring {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {k : ι → ℝ}
    {F : A → ℝ} (hk : ∀ i, 0 ≤ k i) (h : IsAffineMaximizerOn u q (Set.range q) k F)
    (h0 : ∀ i, k i = 0 → ∀ θ (x : Θ i), q (Function.update θ i x) = q θ) :
    DSImplementable u q := by
  refine (proposition_7_8_iff hk h).2 fun i hi θ => ⟨fun _ => 0, fun x y => ?_⟩
  simp only [sectionRule, h0 i hi θ]
  exact le_rfl

/-- The rule `q` maximises lexicographically, over its range, the criteria with weights `K m` and
bias `F m` for `m = 0, 1, 2, …`: criterion `m` decides among the alternatives which are as good as
the chosen one for all earlier criteria. -/
def IsLexMaximizer (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (K : ℕ → ι → ℝ)
    (F : ℕ → A → ℝ) : Prop :=
  ∀ θ, ∀ a ∈ Set.range q, ∀ m,
    (∀ l < m, weightedWelfare u (K l) (F l) θ a = weightedWelfare u (K l) (F l) θ (q θ)) →
      weightedWelfare u (K m) (F m) θ a ≤ weightedWelfare u (K m) (F m) θ (q θ)

omit [DecidableEq ι] in
/-- The first criterion of a lexicographic maximiser is maximised over the range. -/
theorem IsLexMaximizer.first {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {K : ℕ → ι → ℝ} {F : ℕ → A → ℝ} (h : IsLexMaximizer u q K F) :
    IsAffineMaximizerOn u q (Set.range q) (K 0) (F 0) :=
  fun θ a ha => h θ a ha 0 fun l hl => absurd hl (Nat.not_lt_zero l)

/-- The weighted criterion does not change with the type of an agent of weight zero. -/
theorem weightedWelfare_update_of_zero (u : (i : ι) → A → Θ i → ℝ) {k : ι → ℝ} (F : A → ℝ) {i : ι}
    (hi : k i = 0) (θ : (i : ι) → Θ i) (x : Θ i) (a : A) :
    weightedWelfare u k F (Function.update θ i x) a = weightedWelfare u k F θ a := by
  unfold weightedWelfare
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [hi]
  · rw [Function.update_of_ne hj]

/-- **Proposition 7.8 with ties broken by further criteria.** Let `q` maximise a sequence of
weighted criteria lexicographically. If the first weight of every agent which is not zero is
positive, or the decision does not depend on the report of the agent, then `q` is implementable:
agent `i` pays (7.2) for the first criterion in which he has a positive weight. -/
theorem proposition_7_8_lexicographic {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {K : ℕ → ι → ℝ} {F : ℕ → A → ℝ} (h : IsLexMaximizer u q K F)
    (hK : ∀ i, (∃ m, 0 < K m i ∧ ∀ l < m, K l i = 0) ∨
      ∀ θ (x : Θ i), q (Function.update θ i x) = q θ) : DSImplementable u q := by
  refine dsImplementable_iff_sections.2 fun i θ => ?_
  rcases hK i with ⟨m, hm, h0⟩ | hc
  · refine ⟨sectionRule (affineTransfer u q (K m) (F m) i) i θ, fun x y => ?_⟩
    set η := Function.update θ i x with hη
    have hηi : η i = x := by simp [hη]
    have hy : Function.update η i y = Function.update θ i y := by simp [hη]
    -- the reports `x` and `y` lead to alternatives which tie for the earlier criteria
    have e : ∀ l < m, ∀ a, weightedWelfare u (K l) (F l) (Function.update η i y) a =
        weightedWelfare u (K l) (F l) η a :=
      fun l hl a => weightedWelfare_update_of_zero u _ (h0 l hl) η y a
    have tie : ∀ l, l < m → weightedWelfare u (K l) (F l) η (q (Function.update η i y)) =
        weightedWelfare u (K l) (F l) η (q η) := by
      intro l
      induction l using Nat.strong_induction_on with
      | _ l ih =>
        intro hl
        refine le_antisymm (h η _ ⟨_, rfl⟩ l fun l' hl' => ih l' hl' (hl'.trans hl)) ?_
        have := h (Function.update η i y) (q η) ⟨_, rfl⟩ l fun l' hl' => by
          rw [e l' (hl'.trans hl), e l' (hl'.trans hl)]
          exact (ih l' hl' (hl'.trans hl)).symm
        rwa [e l hl, e l hl] at this
    have h1 := equation_7_4 u q (F m) hm.ne' η y
    have h2 := equation_7_4 u q (F m) hm.ne' η (η i)
    rw [Function.update_eq_self] at h2
    have h3 := h η _ ⟨Function.update η i y, rfl⟩ m tie
    rw [← h1, ← h2] at h3
    have h4 := le_of_mul_le_mul_left h3 hm
    rw [hy, hηi] at h4
    simpa only [sectionRule] using h4
  · refine ⟨fun _ => 0, fun x y => ?_⟩
    simp only [sectionRule, hc θ]
    exact le_rfl

end Borgers.DominantDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Roberts' theorem: the printed statements and their repair

Börgers, Propositions 7.6 and 7.7 (pp. 135-136).

* `dictatorRule`: agent `0` chooses from a set `B` of alternatives and his ties are broken against
  agent `1`. It satisfies PAD, is flexible if `B` has three elements, and is not implementable.
* `proposition_7_6_printed_false`, `proposition_7_7_printed_false`: hence both propositions are
  false as printed. The weights cannot all be positive (`proposition_7_7_positive_weights_false`),
  and the maximum has to be taken over the range of the rule (`proposition_7_7_range_needed`).
* `proposition_7_6`: the corrected Proposition 7.6, for utilities for which Roberts' theorem in its
  corrected form `RobertsStatement` holds. A flexible rule is implementable if and only if it
  satisfies PAD and is weakly monotone in the type of every agent who is not influential.
* `proposition_7_6_influential`: PAD suffices if every agent is influential.

Agent `i` is influential (`IsInfluential`) if a change of the types can overturn the decision for
`a` in favour of `b` although all other agents move in favour of `a` against `b`. For affine
maximisers on the unrestricted domain this means that the weight of `i` is positive
(`isInfluential_iff`).
-/

namespace Borgers.DominantDesign

/-! ## Influential agents -/

variable {ι A : Type*} {Θ : ι → Type*}

/-- Agent `i` is influential for the rule `q`: there are type vectors `θ` and `θ'` with different
decisions `a = q θ` and `b = q θ'`, although for every other agent the utility difference between
`a` and `b` is strictly larger at `θ'` than at `θ`. Only agent `i` can be the cause of the
change. -/
def IsInfluential (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (i : ι) : Prop :=
  ∃ θ θ', q θ' ≠ q θ ∧ ∀ j, j ≠ i →
    u j (q θ) (θ j) - u j (q θ') (θ j) < u j (q θ) (θ' j) - u j (q θ') (θ' j)

/-- In every representation of the rule as an affine maximiser over its range, an influential agent
has a positive weight. -/
theorem IsInfluential.weight_pos [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {i : ι} (hi : IsInfluential u q i) {k : ι → ℝ} {F : A → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hpos : ∃ i, 0 < k i)
    (h : IsAffineMaximizerOn u q (Set.range q) k F) : 0 < k i := by
  obtain ⟨θ, θ', -, hd⟩ := hi
  by_contra hki
  have hki : k i = 0 := le_antisymm (not_lt.1 hki) (hk i)
  have h1 := h θ (q θ') ⟨θ', rfl⟩
  have h2 := h θ' (q θ) ⟨θ, rfl⟩
  have e1 := weightedWelfare_sub u k F θ (q θ) (q θ')
  have e2 := weightedWelfare_sub u k F θ' (q θ) (q θ')
  obtain ⟨i₀, hi₀⟩ := hpos
  have hne : i₀ ≠ i := by
    rintro rfl
    exact hi₀.ne' hki
  have h3 : ∑ j, k j * (u j (q θ) (θ j) - u j (q θ') (θ j)) <
      ∑ j, k j * (u j (q θ) (θ' j) - u j (q θ') (θ' j)) := by
    refine Finset.sum_lt_sum (fun j _ => ?_)
      ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hd i₀ hne) hi₀⟩
    by_cases hj : j = i
    · subst hj; simp [hki]
    · exact mul_le_mul_of_nonneg_left (hd j hj).le (hk j)
  linarith

/-- On the unrestricted domain with finitely many alternatives, an agent with positive weight is
influential, provided that the rule is not constant. -/
theorem isInfluential_of_weight_pos [Finite A] [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} {i : ι} {k : ι → ℝ} {F : A → ℝ}
    (h : IsAffineMaximizerOn u q (Set.range q) k F) (hi : 0 < k i) {θ : (i : ι) → Θ i} {b : A}
    (hb : b ∈ Set.range q) (hne : b ≠ q θ) : IsInfluential u q i := by
  classical
  -- the other agents move by one unit in favour of `q θ`, agent `i` moves by `M` in favour of `b`
  let w : ι → A → ℝ := fun j c => u j c (θ j) + if c = q θ then 1 else 0
  let G : A → ℝ := fun c => ∑ j ∈ Finset.univ.erase i, k j * w j c + F c
  obtain ⟨C, hC⟩ := (Set.finite_range fun c => G c - G b).bddAbove
  have hC' : ∀ c, G c - G b ≤ C := fun c => hC ⟨c, rfl⟩
  let M : ℝ := (C + 1) / k i
  have hM : k i * M = C + 1 := by simp only [M]; field_simp
  choose θ' hθ' using fun j => hu j (if j = i then fun c => if c = b then M else 0 else w j)
  have hW : ∀ c, weightedWelfare u k F θ' c = (k i * if c = b then M else 0) + G c := by
    intro c
    rw [weightedWelfare, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hθ' i c]
    have : ∑ j ∈ Finset.univ.erase i, k j * u j c (θ' j) =
        ∑ j ∈ Finset.univ.erase i, k j * w j c :=
      Finset.sum_congr rfl fun j hj => by simp [hθ' j c, Finset.ne_of_mem_erase hj]
    rw [this]
    simp only [↓reduceIte, G]
    ring
  have hq : q θ' = b := by
    by_contra hc
    have h1 := h θ' b hb
    rw [hW, hW] at h1
    simp only [↓reduceIte, hc, mul_zero, hM] at h1
    linarith [hC' (q θ')]
  refine ⟨θ, θ', by rwa [hq], fun j hj => ?_⟩
  rw [hq, hθ' j, hθ' j]
  simp only [hj, ↓reduceIte, w, hne]
  linarith

/-- For a rule which maximises a weighted criterion over its range, on the unrestricted domain with
finitely many alternatives, the influential agents are exactly those with positive weight. -/
theorem isInfluential_iff [Finite A] [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} {k : ι → ℝ} {F : A → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hpos : ∃ i, 0 < k i) (h : IsAffineMaximizerOn u q (Set.range q) k F)
    (hq : IsFlexible q) (i : ι) : IsInfluential u q i ↔ 0 < k i := by
  refine ⟨fun hi => hi.weight_pos hk hpos h, fun hi => ?_⟩
  choose θ _ using fun j => hu j fun _ => 0
  obtain ⟨b, hb, hne⟩ := hq.exists_ne (q θ)
  exact isInfluential_of_weight_pos hu h hi hb hne

/-! ## The corrected Proposition 7.6 -/

/-- **Proposition 7.7** (Börgers, p. 136), corrected, as an equivalence. The hypothesis `hR` is the
corrected statement of Roberts' theorem, which the book cites without proof. A flexible rule on the
unrestricted domain satisfies PAD if and only if it maximises, over its range, a weighted criterion
with weights that are nonnegative and not all zero. -/
theorem proposition_7_7_of_roberts [Finite A] [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    (hR : RobertsStatement u) (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A}
    (hq : IsFlexible q) :
    SatisfiesPAD u q ↔ ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F :=
  ⟨hR inferInstance hu q hq, fun ⟨_, _, hk, hpos, h⟩ => proposition_7_7_converse hk hpos h⟩

/-- **Proposition 7.6** (Börgers, p. 135), corrected. Let there be finitely many alternatives and an
unrestricted domain. The hypothesis `hR` is the corrected statement of Roberts' theorem. A flexible
rule is implementable in dominant strategies if and only if it satisfies PAD and is weakly monotone
in the type of every agent who is not influential, that is, of every agent whose report matters only
for ties. -/
theorem proposition_7_6 [Finite A] [Fintype ι] [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hR : RobertsStatement u) (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A}
    (hq : IsFlexible q) :
    (∃ t, IsDSIC u q t) ↔ SatisfiesPAD u q ∧ ∀ i, ¬ IsInfluential u q i →
      ∀ θ, IncentiveCompatibility.WeaklyMonotone (u i) (sectionRule q i θ) := by
  constructor
  · intro h
    exact ⟨claim_7_4_pad_necessary h, fun i _ => DSImplementable.weaklyMonotoneInEach h i⟩
  · rintro ⟨hpad, hw⟩
    obtain ⟨k, F, hk, hpos, h⟩ := hR inferInstance hu q hq hpad
    refine (proposition_7_8_iff_unrestricted hu hk h).2 fun i hi => hw i fun hinf => ?_
    exact (hinf.weight_pos hk hpos h).ne' hi

/-- **Proposition 7.6** (Börgers, p. 135) with its printed conclusion, under the additional
hypothesis that every agent is influential; `hR` is the corrected statement of Roberts' theorem.
Then PAD suffices, the weights are positive and the payments can be taken from (7.2). -/
theorem proposition_7_6_influential [Finite A] [Fintype ι] [DecidableEq ι]
    {u : (i : ι) → A → Θ i → ℝ} (hR : RobertsStatement u) (hu : UnrestrictedDomain u)
    {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q) (hpad : SatisfiesPAD u q)
    (hinf : ∀ i, IsInfluential u q i) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F ∧ IsDSIC u q (affineTransfer u q k F) := by
  obtain ⟨k, F, hk, hpos, h⟩ := hR inferInstance hu q hq hpad
  have hk' : ∀ i, 0 < k i := fun i => (hinf i).weight_pos hk hpos h
  exact ⟨k, F, hk', h, proposition_7_8 hk' h⟩

/-! ## The unrestricted domain and the dictatorship -/

/-- The unrestricted domain in its simplest form: the type of an agent is his utility function. -/
def valueUtility (ι A : Type*) (_ : ι) (a : A) (v : A → ℝ) : ℝ := v a

theorem valueUtility_unrestricted (ι A : Type*) : UnrestrictedDomain (valueUtility ι A) :=
  fun _ v => ⟨v, fun _ => rfl⟩

/-- On a finite nonempty set there is a point which maximises `f` and among the maximisers of `f`
minimises `g`. -/
theorem exists_lexicographic_choice [Finite A] {B : Set A} (hB : B.Nonempty) (f g : A → ℝ) :
    ∃ a ∈ B, (∀ b ∈ B, f b ≤ f a) ∧ ∀ b ∈ B, f b = f a → g a ≤ g b := by
  obtain ⟨a₀, ha₀, h₀⟩ := Set.exists_max_image B f B.toFinite hB
  obtain ⟨a, ha, h⟩ := Set.exists_min_image {b ∈ B | f b = f a₀} g (Set.toFinite _) ⟨a₀, ha₀, rfl⟩
  exact ⟨a, ha.1, fun b hb => (h₀ b hb).trans ha.2.ge, fun b hb e => h b ⟨hb, e.trans ha.2⟩⟩

/-- The dictatorship of the counterexamples: agent `0` gets his best alternative in `B`, and among
several best alternatives the one which is worst for agent `1` is taken. -/
noncomputable def dictatorRule [Finite A] {B : Set A} (hB : B.Nonempty) (θ : Fin 2 → A → ℝ) : A :=
  (exists_lexicographic_choice hB (θ 0) (θ 1)).choose

theorem dictatorRule_spec [Finite A] {B : Set A} (hB : B.Nonempty) (θ : Fin 2 → A → ℝ) :
    dictatorRule hB θ ∈ B ∧ (∀ b ∈ B, θ 0 b ≤ θ 0 (dictatorRule hB θ)) ∧
      ∀ b ∈ B, θ 0 b = θ 0 (dictatorRule hB θ) → θ 1 (dictatorRule hB θ) ≤ θ 1 b :=
  (exists_lexicographic_choice hB (θ 0) (θ 1)).choose_spec

/-- The dictator gets an alternative which is strictly best for him. -/
theorem dictatorRule_eq [Finite A] {B : Set A} (hB : B.Nonempty) {θ : Fin 2 → A → ℝ} {a : A}
    (ha : a ∈ B) (h : ∀ b ∈ B, b ≠ a → θ 0 b < θ 0 a) : dictatorRule hB θ = a := by
  obtain ⟨h1, h2, -⟩ := dictatorRule_spec hB θ
  by_contra hne
  exact absurd (h2 a ha) (not_le.2 (h _ h1 hne))

theorem dictatorRule_range [Finite A] {B : Set A} (hB : B.Nonempty) :
    Set.range (dictatorRule hB) = B := by
  classical
  ext b
  constructor
  · rintro ⟨θ, rfl⟩
    exact (dictatorRule_spec hB θ).1
  · intro hb
    refine ⟨fun _ c => if c = b then 1 else 0, dictatorRule_eq hB hb fun c _ hc => ?_⟩
    simp [hc]

theorem dictatorRule_isFlexible [Finite A] {B : Set A} (hB : B.Nonempty) (h3 : 3 ≤ B.encard) :
    IsFlexible (dictatorRule hB) := by
  unfold IsFlexible
  rwa [dictatorRule_range]

/-- The dictatorship maximises the criterion with weights `1` and `0` over its range, in agreement
with the corrected statement of Roberts' theorem. -/
theorem dictatorRule_affine [Finite A] {B : Set A} (hB : B.Nonempty) :
    IsAffineMaximizerOn (valueUtility (Fin 2) A) (dictatorRule hB) (Set.range (dictatorRule hB))
      ![1, 0] (fun _ => 0) := by
  intro θ a ha
  rw [dictatorRule_range] at ha
  simpa [weightedWelfare, valueUtility, Fin.sum_univ_two] using (dictatorRule_spec hB θ).2.1 a ha

/-- The dictatorship satisfies PAD. -/
theorem dictatorRule_pad [Finite A] {B : Set A} (hB : B.Nonempty) :
    SatisfiesPAD (valueUtility (Fin 2) A) (dictatorRule hB) :=
  proposition_7_7_converse (fun i => by fin_cases i <;> simp) ⟨0, by simp⟩ (dictatorRule_affine hB)

/-- The dictatorship is not weakly monotone in the type of agent `1` and therefore not
implementable: at a tie between two alternatives of the dictator, agent `1` gets the one that he
likes less. -/
theorem dictatorRule_not_weaklyMonotone [Finite A] {B : Set A} {a b : A} (ha : a ∈ B) (hb : b ∈ B)
    (hab : a ≠ b) (hB : B.Nonempty) :
    ¬ WeaklyMonotoneInEach (valueUtility (Fin 2) A) (dictatorRule hB) := by
  classical
  intro h
  -- the dictator is indifferent between `a` and `b` and prefers them to all others
  let v₀ : A → ℝ := fun c => if c = a ∨ c = b then 1 else 0
  let one : A → A → ℝ := fun x c => if c = x then 1 else 0
  let θ : Fin 2 → A → ℝ := ![v₀, one a]
  have key : ∀ x y, x ≠ y → (x = a ∨ x = b) → (y = a ∨ y = b) → x ∈ B → y ∈ B →
      dictatorRule hB (Function.update θ 1 (one x)) = y := by
    intro x y hxy hx hy hxB hyB
    obtain ⟨-, h2, h3⟩ := dictatorRule_spec hB (Function.update θ 1 (one x))
    set c := dictatorRule hB (Function.update θ 1 (one x))
    have e0 : Function.update θ 1 (one x) 0 = v₀ := by simp [θ]
    rw [e0] at h2 h3
    rw [Function.update_self] at h3
    have hc : c = a ∨ c = b := by
      by_contra hc
      have := h2 x hxB
      simp only [v₀, hx, hc, ↓reduceIte] at this
      norm_num at this
    have hcx : c ≠ x := by
      intro hcx
      have := h3 y hyB (by simp [v₀, hy, hc])
      simp only [one, hcx, hxy.symm, ↓reduceIte] at this
      norm_num at this
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hc.resolve_left hcx
    · exact hc.resolve_right hcx
    · exact absurd rfl hxy
  have h1 := h 1 θ (one a) (one b)
  simp only [sectionRule, key a b hab (Or.inl rfl) (Or.inr rfl) ha hb,
    key b a hab.symm (Or.inr rfl) (Or.inl rfl) hb ha, valueUtility, one, hab, hab.symm,
    ↓reduceIte] at h1
  norm_num at h1

/-! ## The printed statements fail -/

/-- Three alternatives have three elements. -/
theorem three_le_encard_univ : 3 ≤ (Set.univ : Set (Fin 3)).encard := by
  rw [Set.encard_univ]
  simp

/-- **Proposition 7.6** (Börgers, p. 135) is false as printed: with two agents, three alternatives
and an unrestricted domain, a flexible rule which satisfies PAD need not be implementable. The rule
is the dictatorship of agent `0` with ties broken against agent `1`. -/
theorem proposition_7_6_printed_false :
    ¬ ∀ (A : Type) [Finite A] (Θ : Fin 2 → Type) (u : (i : Fin 2) → A → Θ i → ℝ),
      UnrestrictedDomain u → ∀ q : ((i : Fin 2) → Θ i) → A, IsFlexible q → SatisfiesPAD u q →
        ∃ t, IsDSIC u q t := by
  intro h
  have := h (Fin 3) (fun _ => Fin 3 → ℝ) (valueUtility (Fin 2) (Fin 3))
    (valueUtility_unrestricted _ _) (dictatorRule Set.univ_nonempty)
    (dictatorRule_isFlexible _ three_le_encard_univ) (dictatorRule_pad _)
  exact dictatorRule_not_weaklyMonotone (Set.mem_univ 0) (Set.mem_univ 1) (by decide) _
    (DSImplementable.weaklyMonotoneInEach this)

/-- **Text after Proposition 7.5** (Börgers, p. 135): PAD is weaker than weak monotonicity in every
type, also for flexible rules on the unrestricted domain. -/
theorem claim_7_4_pad_weaker :
    ∃ q : (Fin 2 → Fin 3 → ℝ) → Fin 3, IsFlexible q ∧
      SatisfiesPAD (valueUtility (Fin 2) (Fin 3)) q ∧
      ¬ WeaklyMonotoneInEach (valueUtility (Fin 2) (Fin 3)) q :=
  ⟨dictatorRule Set.univ_nonempty, dictatorRule_isFlexible _ three_le_encard_univ,
    dictatorRule_pad _,
    dictatorRule_not_weaklyMonotone (Set.mem_univ 0) (Set.mem_univ 1) (by decide) _⟩

/-- **Proposition 7.7** (Börgers, p. 136): the weights cannot be required to be positive. The
dictatorship of agent `0` is flexible and satisfies PAD, but it maximises no weighted criterion in
which agent `1` has a positive weight, not even over its range. -/
theorem proposition_7_7_positive_weights_false [Finite A] {B : Set A} (hB : B.Nonempty) {a b : A}
    (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) (k : Fin 2 → ℝ) (F : A → ℝ) (hk : 0 < k 1) :
    ¬ IsAffineMaximizerOn (valueUtility (Fin 2) A) (dictatorRule hB)
      (Set.range (dictatorRule hB)) k F := by
  classical
  intro h
  let M : ℝ := (|k 0| + |F a - F b| + 1) / k 1
  have hM : k 1 * M = |k 0| + |F a - F b| + 1 := by simp only [M]; field_simp
  let θ : Fin 2 → A → ℝ := ![fun c => if c = a then 1 else 0, fun c => if c = b then M else 0]
  have hq : dictatorRule hB θ = a := dictatorRule_eq hB ha fun c _ hc => by simp [θ, hc]
  have h1 := h θ b (by rwa [dictatorRule_range])
  rw [hq] at h1
  simp only [weightedWelfare, valueUtility, Fin.sum_univ_two, θ, Matrix.cons_val_zero,
    Matrix.cons_val_one, hab, hab.symm, ↓reduceIte, mul_zero, mul_one, hM] at h1
  linarith [le_abs_self (k 0), le_abs_self (F a - F b)]

/-- **Proposition 7.7** (Börgers, p. 136): the maximum has to be taken over the range of the rule.
With four alternatives and a dictator who chooses from the first three, the rule is flexible and
satisfies PAD, but it maximises no weighted criterion over all alternatives, for any nonnegative
weights that are not all zero and any real-valued bias. -/
theorem proposition_7_7_range_needed :
    ∃ q : (Fin 2 → Fin 4 → ℝ) → Fin 4, IsFlexible q ∧
      SatisfiesPAD (valueUtility (Fin 2) (Fin 4)) q ∧
      ∀ (k : Fin 2 → ℝ) (F : Fin 4 → ℝ), (∀ i, 0 ≤ k i) → (∃ i, 0 < k i) →
        ¬ IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 4)) q Set.univ k F := by
  have hB : ({0, 1, 2} : Set (Fin 4)).Nonempty := ⟨0, by simp⟩
  have h3 : ({0, 1, 2} : Set (Fin 4)).encard = 3 :=
    Set.encard_eq_three.2 ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
  refine ⟨dictatorRule hB, dictatorRule_isFlexible hB h3.ge, dictatorRule_pad hB, ?_⟩
  intro k F hk ⟨i₀, hi₀⟩ h
  have hs : 0 < k 0 + k 1 := by
    have h0 := hk 0
    have h1 := hk 1
    fin_cases i₀
    · exact add_pos_of_pos_of_nonneg hi₀ h1
    · exact add_pos_of_nonneg_of_pos h0 hi₀
  obtain ⟨C, hC⟩ := (Set.finite_range fun c => F c - F 3).bddAbove
  let M : ℝ := (C + 1) / (k 0 + k 1)
  have hM : (k 0 + k 1) * M = C + 1 := by simp only [M]; field_simp
  let θ : Fin 2 → Fin 4 → ℝ := fun _ c => if c = 3 then M else 0
  have hne : dictatorRule hB θ ≠ 3 := by
    intro e
    have := (dictatorRule_spec hB θ).1
    rw [e] at this
    simp at this
  have h1 := h θ 3 (Set.mem_univ _)
  simp only [weightedWelfare, valueUtility, Fin.sum_univ_two, θ, hne, ↓reduceIte, mul_zero] at h1
  have h2 : F (dictatorRule hB θ) - F 3 ≤ C := hC ⟨_, rfl⟩
  linarith

/-- **Proposition 7.7** (Börgers, p. 136) is false as printed, with weights `kᵢ > 0` and the maximum
over all alternatives. -/
theorem proposition_7_7_printed_false :
    ¬ ∀ (A : Type) [Finite A] (Θ : Fin 2 → Type) (u : (i : Fin 2) → A → Θ i → ℝ),
      UnrestrictedDomain u → ∀ q : ((i : Fin 2) → Θ i) → A, IsFlexible q →
        (SatisfiesPAD u q ↔ ∃ (k : Fin 2 → ℝ) (F : A → ℝ), (∀ i, 0 < k i) ∧
          IsAffineMaximizerOn u q Set.univ k F) := by
  intro h
  obtain ⟨k, F, hk, hF⟩ := (h (Fin 3) (fun _ => Fin 3 → ℝ) (valueUtility (Fin 2) (Fin 3))
    (valueUtility_unrestricted _ _) (dictatorRule Set.univ_nonempty)
    (dictatorRule_isFlexible _ three_le_encard_univ)).1 (dictatorRule_pad _)
  exact proposition_7_7_positive_weights_false Set.univ_nonempty (Set.mem_univ 0) (Set.mem_univ 1)
    (by decide) k F (hk 1) fun θ a _ => hF θ a (Set.mem_univ a)

/-- **Proposition 7.8** needs the positive weights which the book assumes: with weights `1` and `0`,
which the corrected Proposition 7.7 allows, a maximiser of the criterion need not be
implementable. -/
theorem proposition_7_8_zero_weight_fails :
    ∃ q : (Fin 2 → Fin 3 → ℝ) → Fin 3,
      IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 3)) q Set.univ ![1, 0] (fun _ => 0) ∧
        ¬ DSImplementable (valueUtility (Fin 2) (Fin 3)) q := by
  refine ⟨dictatorRule Set.univ_nonempty, ?_, fun h =>
    dictatorRule_not_weaklyMonotone (Set.mem_univ 0) (Set.mem_univ 1) (by decide) _
      h.weaklyMonotoneInEach⟩
  have := dictatorRule_affine (A := Fin 3) Set.univ_nonempty
  rwa [dictatorRule_range] at this

/-! ## An instance of the corrected statements -/

/-- An instance of the hypotheses of the corrected Propositions 7.6-7.8, with three alternatives,
two agents and the unrestricted domain: a rule which maximises the sum of the utilities is flexible,
satisfies PAD, has only influential agents and is implementable. -/
theorem proposition_7_6_instance :
    ∃ q : (Fin 2 → Fin 3 → ℝ) → Fin 3, IsEfficient (valueUtility (Fin 2) (Fin 3)) q ∧
      IsFlexible q ∧ SatisfiesPAD (valueUtility (Fin 2) (Fin 3)) q ∧
      IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 3)) q (Set.range q) (fun _ => 1)
        (fun _ => 0) ∧
      (∀ i, IsInfluential (valueUtility (Fin 2) (Fin 3)) q i) ∧
      DSImplementable (valueUtility (Fin 2) (Fin 3)) q := by
  have hmax : ∀ θ : Fin 2 → Fin 3 → ℝ, ∃ a, ∀ b, ∑ i, θ i b ≤ ∑ i, θ i a :=
    fun θ => Finite.exists_max fun a => ∑ i, θ i a
  choose q hq using hmax
  have hsurj : ∀ b, b ∈ Set.range q := by
    intro b
    refine ⟨fun _ c => if c = b then 1 else 0, ?_⟩
    by_contra hne
    have := hq (fun _ c => if c = b then 1 else 0) b
    simp only [hne, ↓reduceIte, Finset.sum_const_zero, Finset.sum_const] at this
    norm_num at this
  have hflex : IsFlexible q := isFlexible_of_three (hsurj 0) (hsurj 1) (hsurj 2) (by decide)
    (by decide) (by decide)
  have haff : IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 3)) q (Set.range q) (fun _ => 1)
      (fun _ => 0) := fun θ a _ => by simpa [weightedWelfare, valueUtility] using hq θ a
  exact ⟨q, hq, hflex, proposition_7_7_converse (fun _ => zero_le_one) ⟨0, one_pos⟩ haff, haff,
    fun i => (isInfluential_iff (valueUtility_unrestricted _ _) (fun _ => zero_le_one)
      ⟨0, one_pos⟩ haff hflex i).2 one_pos, _, proposition_7_8 (fun _ => one_pos) haff⟩

end Borgers.DominantDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Roberts' theorem: reduction to surjective rules

The corrected statement of Roberts' theorem, `RobertsStatement`, allows arbitrary type sets, and
rules whose range is a proper subset of the alternatives. It follows from the special case in which
the types are the utility functions and every alternative is chosen for some types
(`robertsStatement_of_surjective`).

Given a rule `q` with range `B`, the reduced rule takes utilities on `B` and gives every alternative
outside `B` the mean utility of the alternatives in `B`. The utility difference between an
alternative in `B` and this mean increases if the differences to all other alternatives in `B`
increase, so that the reduced rule satisfies PAD. That the utilities outside `B` do not matter for
the maximisation follows again from PAD, by lowering them.
-/

namespace Borgers.DominantDesign

/-- Roberts' theorem for the unrestricted domain of utility functions on the finite set `B` and for
surjective rules. This is a definition; the statement is proved in `../10_RobertsHylland`. -/
def RobertsSurjectiveStatement (ι : Type*) [Fintype ι] (B : Type*) : Prop :=
  Finite B → 3 ≤ ENat.card B → ∀ q : (ι → B → ℝ) → B, Function.Surjective q →
    SatisfiesPAD (valueUtility ι B) q → ∃ (k : ι → ℝ) (F : B → ℝ), (∀ i, 0 ≤ k i) ∧
      (∃ i, 0 < k i) ∧ IsAffineMaximizerOn (valueUtility ι B) q Set.univ k F

/-- If the differences between `v a` and all other values of `v` increase, then so does the
difference between `v a` and the mean of `v`. -/
theorem sub_mean_lt {B : Type*} [Fintype B] {a b : B} (hab : b ≠ a) {v w : B → ℝ}
    (h : ∀ c, c ≠ a → v a - v c < w a - w c) :
    v a - (∑ c, v c) / Fintype.card B < w a - (∑ c, w c) / Fintype.card B := by
  have hn : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  have h1 : ∑ c, (v a - v c) < ∑ c, (w a - w c) := by
    refine Finset.sum_lt_sum (fun c _ => ?_) ⟨b, Finset.mem_univ _, h b hab⟩
    by_cases hc : c = a
    · subst hc; simp
    · exact (h c hc).le
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have e : ∀ x : B → ℝ, x a - (∑ c, x c) / Fintype.card B =
      (Fintype.card B * x a - ∑ c, x c) / Fintype.card B := fun x => by field_simp
  rw [e, e]
  exact div_lt_div_of_pos_right h1 hn

/-- **Reduction of Roberts' theorem.** If Roberts' theorem holds for surjective rules on the
unrestricted domains of utility functions over the subsets of `A`, then the corrected statement
`RobertsStatement` holds for all utilities `u` over the alternatives `A`. -/
theorem robertsStatement_of_surjective {ι A : Type*} {Θ : ι → Type*} [Fintype ι]
    (H : ∀ B : Set A, RobertsSurjectiveStatement ι B) (u : (i : ι) → A → Θ i → ℝ) :
    RobertsStatement u := by
  classical
  intro hfin hu q hflex hpad
  have := Fintype.ofFinite A
  set B : Set A := Set.range q with hB
  have hother : ∀ a : B, ∃ b : B, b ≠ a := fun a => by
    obtain ⟨b, hb, hne⟩ := hflex.exists_ne a.1
    exact ⟨⟨b, hb⟩, fun e => hne (congrArg Subtype.val e)⟩
  choose T hT using hu
  -- the types with utilities `w` on `B` and the mean of `w` outside `B`
  let ext : (B → ℝ) → A → ℝ := fun w c =>
    if h : c ∈ B then w ⟨c, h⟩ else (∑ b, w b) / Fintype.card B
  have ext_mem : ∀ (w : B → ℝ) (b : B), ext w b = w b := fun w b => by simp [ext]
  have ext_not : ∀ (w : B → ℝ) (c : A), c ∉ B → ext w c = (∑ b, w b) / Fintype.card B :=
    fun w c hc => by simp [ext, hc]
  let lift : (ι → B → ℝ) → (i : ι) → Θ i := fun w i => T i (ext (w i))
  let q' : (ι → B → ℝ) → B := fun w => ⟨q (lift w), lift w, rfl⟩
  -- the reduced rule is surjective
  have hsurj : Function.Surjective q' := by
    rintro ⟨_, θ, rfl⟩
    let D : ι → ℝ := fun i => ∑ c, |u i (q θ) (θ i) - u i c (θ i)| + 1
    have hDpos : ∀ i c, u i (q θ) (θ i) - u i c (θ i) < D i := fun i c => by
      have h1 := Finset.single_le_sum (f := fun c => |u i (q θ) (θ i) - u i c (θ i)|)
        (fun c _ => abs_nonneg _) (Finset.mem_univ c)
      have h2 := le_abs_self (u i (q θ) (θ i) - u i c (θ i))
      simp only [D]
      linarith
    let N : ℝ := Fintype.card B
    have hN2 : 1 < N := by
      obtain ⟨b, hb⟩ := hother ⟨q θ, θ, rfl⟩
      have : 1 < Fintype.card B := Fintype.one_lt_card_iff.2 ⟨b, _, hb⟩
      have h' : (1 : ℝ) < Fintype.card B := by exact_mod_cast this
      exact h'
    let E : ι → ℝ := fun i => |D i| * (N / (N - 1))
    let w : ι → B → ℝ := fun i b => if (b : A) = q θ then E i else 0
    refine ⟨w, Subtype.ext (hpad θ (lift w) (q θ) rfl fun i c hc => ?_)⟩
    have hN1 : 0 < N - 1 := by linarith
    have hE1 : |D i| ≤ E i := by
      refine le_mul_of_one_le_right (abs_nonneg _) ?_
      rw [le_div_iff₀ hN1]
      linarith
    have hE2 : E i - E i / N = |D i| := by
      simp only [E]
      field_simp
    have hD := (hDpos i c).trans_le (le_abs_self (D i))
    have ha : ext (w i) (q θ) = E i := by
      rw [ext_mem (w i) ⟨q θ, θ, rfl⟩]
      simp [w]
    simp only [lift, hT, ha]
    by_cases hcB : c ∈ B
    · rw [ext_mem (w i) ⟨c, hcB⟩]
      simp only [w, hc, ↓reduceIte]
      linarith
    · rw [ext_not (w i) c hcB]
      have : ∑ b, w i b = E i := by
        rw [Finset.sum_eq_single (⟨q θ, θ, rfl⟩ : B)]
        · simp [w]
        · intro b _ hb
          simp only [w, ite_eq_right_iff]
          exact fun e => absurd (Subtype.ext e) hb
        · simp
      rw [this]
      change _ < E i - E i / N
      linarith
  -- the reduced rule satisfies PAD
  have hpad' : SatisfiesPAD (valueUtility ι B) q' := by
    rintro w w' _ rfl hd
    refine Subtype.ext (hpad (lift w) (lift w') _ rfl fun i c hc => ?_)
    obtain ⟨b, hb⟩ := hother (q' w)
    simp only [lift, hT]
    have e : ∀ v : B → ℝ, ext v (q fun i => T i (ext (w i))) = v (q' w) := fun v => ext_mem v (q' w)
    rw [e, e]
    by_cases hcB : c ∈ B
    · rw [ext_mem _ ⟨c, hcB⟩, ext_mem _ ⟨c, hcB⟩]
      exact hd i ⟨c, hcB⟩ fun e => hc (congrArg Subtype.val e)
    · rw [ext_not _ c hcB, ext_not _ c hcB]
      exact sub_mean_lt hb fun c hc => hd i c hc
  have hcard : 3 ≤ ENat.card B := hflex
  obtain ⟨k, F, hk, hpos, haff⟩ := H B inferInstance hcard q' hsurj hpad'
  refine ⟨k, fun c => if h : c ∈ B then F ⟨c, h⟩ else 0, hk, hpos, ?_⟩
  intro θ c hc
  by_contra hlt
  rw [not_le] at hlt
  let b : B := ⟨c, hc⟩
  let a : B := ⟨q θ, θ, rfl⟩
  let w : ι → B → ℝ := fun i x => u i x (θ i)
  have hW : ∀ x : B, weightedWelfare u k (fun c => if h : c ∈ B then F ⟨c, h⟩ else 0) θ x =
      weightedWelfare (valueUtility ι B) k F w x := fun x => by
    simp [weightedWelfare, valueUtility, w]
  have hlt' : weightedWelfare (valueUtility ι B) k F w a <
      weightedWelfare (valueUtility ι B) k F w b := by
    rw [← hW a, ← hW b]
    exact hlt
  have hba : b ≠ a := by
    intro e
    rw [e] at hlt'
    exact lt_irrefl _ hlt'
  -- raise the utilities of `a` by a small amount, so that `b` is still better than `a`
  set δ := weightedWelfare (valueUtility ι B) k F w b - weightedWelfare (valueUtility ι B) k F w a
    with hδ
  have hδ0 : 0 < δ := sub_pos.2 hlt'
  have hK : 0 ≤ ∑ i, k i := Finset.sum_nonneg fun i _ => hk i
  let ε : ℝ := δ / (2 * ∑ i, k i + 1)
  have hε : 0 < ε := div_pos hδ0 (by linarith)
  have hεK : 2 * ε * ∑ i, k i < δ := by
    have : ε * (2 * ∑ i, k i + 1) = δ := div_mul_cancel₀ _ (by linarith)
    nlinarith
  let w₁ : ι → B → ℝ := fun i x => w i x + if x = a then 2 * ε else 0
  have hd : q' w₁ ≠ a := by
    intro e
    have h1 := haff w₁ b (Set.mem_univ b)
    rw [e] at h1
    have h2 : weightedWelfare (valueUtility ι B) k F w₁ a =
        weightedWelfare (valueUtility ι B) k F w a + 2 * ε * ∑ i, k i := by
      simp only [weightedWelfare, valueUtility, w₁, ↓reduceIte, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul]
      ring
    have h3 : weightedWelfare (valueUtility ι B) k F w₁ b =
        weightedWelfare (valueUtility ι B) k F w b := by
      simp [weightedWelfare, valueUtility, w₁, hba]
    rw [h2, h3] at h1
    linarith
  set d := q' w₁ with hdef
  -- raise `d` a little as well and make all alternatives outside `B` very bad
  have hL : ∀ i, ∃ L : ℝ, ∀ c, L < u i c (θ i) ∧ L < (∑ x, w₁ i x) / Fintype.card B := fun i => by
    obtain ⟨C, hC⟩ := (Set.finite_range fun c =>
      min (u i c (θ i)) ((∑ x, w₁ i x) / Fintype.card B)).bddBelow
    refine ⟨C - 1, fun c => ?_⟩
    have := le_min_iff.1 (hC ⟨c, rfl⟩)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  choose L hL using hL
  let v : ι → A → ℝ := fun i c =>
    if h : c ∈ B then w₁ i ⟨c, h⟩ + (if (⟨c, h⟩ : B) = d then ε else 0) else L i
  have v_mem : ∀ i (x : B), v i x = w₁ i x + if x = d then ε else 0 := fun i x => by simp [v]
  have v_not : ∀ i c, c ∉ B → v i c = L i := fun i c hc => by simp [v, hc]
  let θ' : (i : ι) → Θ i := fun i => T i (v i)
  have r1 : q θ' = a := by
    refine hpad θ θ' a rfl fun i c hc => ?_
    simp only [θ', hT]
    rw [v_mem i a]
    by_cases hcB : c ∈ B
    · have hca : (⟨c, hcB⟩ : B) ≠ a := fun e => hc (congrArg Subtype.val e)
      rw [v_mem i ⟨c, hcB⟩]
      simp only [w₁, w, ↓reduceIte, hd.symm, hca]
      split_ifs <;> linarith
    · rw [v_not i c hcB]
      simp only [w₁, w, ↓reduceIte, hd.symm]
      linarith [(hL i c).1]
  have r2 : q θ' = d := by
    refine hpad (lift w₁) θ' d rfl fun i c hc => ?_
    simp only [θ', lift, hT]
    rw [v_mem i d, ext_mem _ d]
    by_cases hcB : c ∈ B
    · have hcd : (⟨c, hcB⟩ : B) ≠ d := fun e => hc (congrArg Subtype.val e)
      rw [v_mem i ⟨c, hcB⟩, ext_mem _ ⟨c, hcB⟩]
      simp only [↓reduceIte, hcd]
      linarith
    · rw [v_not i c hcB, ext_not _ c hcB]
      simp only [↓reduceIte]
      linarith [(hL i c).2]
  exact hd (Subtype.ext (r2.symm.trans r1))

end Borgers.DominantDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Individual rationality and budget balance

Börgers, Section 7.5 (pp. 137-140).

* `proposition_7_9`: ex post individual rationality has to be checked only for the lowest type.
* `proposition_7_10`: an efficient rule has a budget balanced VCG mechanism if and only if its
  welfare is a sum of functions `fᵢ(θ₋ᵢ)`. With one agent this is false
  (`proposition_7_10_printed_false`); the book divides by `N - 1`.
* `proposition_7_10_mixed_differences`: the same condition without unknown functions.
* `claim_7_5_individually_rational_deficit`: a bound for the revenue of individually rational VCG
  mechanisms.

The bilateral trade and public goods models are in `TradeAndPublicGoods`.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*} [DecidableEq ι]

/-! ## Individual rationality -/

/-- **Proposition 7.9** (Börgers, pp. 137-138). Let `low` be the lowest type of agent `i` and `alow`
the lowest alternative in the order `R`. A dominant strategy incentive-compatible mechanism
satisfies the ex post individual rationality constraint of agent `i` with outside option `alow` if
and only if it does so for the type `low`, for all types of the others. -/
theorem proposition_7_9 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} (hIC : IsDSIC u q t) (i : ι) {R : A → A → Prop} {low : Θ i}
    {alow : A} (hlow : ∀ x, x ≠ low → IncentiveCompatibility.HigherType (u i) R x low)
    (hworst : ∀ b, b ≠ alow → R b alow) :
    IsExPostIRFor u q t i alow ↔ ∀ θ : (i : ι) → Θ i, u i alow low ≤
      u i (q (Function.update θ i low)) low - t i (Function.update θ i low) := by
  constructor
  · intro h θ
    simpa using h (Function.update θ i low)
  · intro h θ
    have := (IncentiveCompatibility.proposition_5_9 hlow hworst
      (isDSIC_iff_sections.1 hIC i θ)).2 (h θ) (θ i)
    simpa [sectionRule] using this

/-! ## Budget balance -/

variable [Fintype ι]

/-- **Text before Definition 7.8** (Börgers, p. 138): budget balance with zero sum is without loss
of generality. If the alternative `a` costs `c a`, include an equal share of the cost in the
utilities and subtract it from the transfers. This does not change incentives, and transfers that
cover the cost become transfers that add up to zero. -/
theorem claim_7_5_costs [Nonempty ι] (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) (c : A → ℝ) :
    (IsDSIC (fun i a x => u i a x - c a / Fintype.card ι) q
      (fun i θ => t i θ - c (q θ) / Fintype.card ι) ↔ IsDSIC u q t) ∧
      (IsBudgetBalanced (fun i θ => t i θ - c (q θ) / Fintype.card ι) ↔
        ∀ θ, ∑ i, t i θ = c (q θ)) := by
  constructor
  · refine forall₃_congr fun θ i x => ?_
    simp only [sub_sub_sub_cancel_right]
  · refine forall_congr' fun θ => ?_
    have hN : (Fintype.card ι : ℝ) ≠ 0 := by simp
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN, sub_eq_zero]

/-- **Displays (7.5) and (7.8)** (Börgers, pp. 138-139): the sum of the VCG payments is
`-(N - 1)` times the total utility plus the sum of the terms `τᵢ`. -/
theorem equation_7_5 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} {τ : (i : ι) → Others Θ i → ℝ}
    (hτ : ∀ i θ, t i θ = -∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) + τ i (others i θ))
    (θ : (i : ι) → Θ i) :
    ∑ i, t i θ = -((Fintype.card ι : ℝ) - 1) * ∑ i, u i (q θ) (θ i) + ∑ i, τ i (others i θ) := by
  have h : ∀ i, t i θ = u i (q θ) (θ i) - ∑ j, u j (q θ) (θ j) + τ i (others i θ) := fun i => by
    rw [hτ, sum_split_type u θ i]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Proposition 7.10** (Börgers, pp. 138-139; Holmström). Let the number of agents not be one, and
let `q` be efficient. There is a budget balanced VCG mechanism with the rule `q` if and only if
there are functions `fᵢ` of the types of the agents other than `i` such that the total utility from
`q` is `∑ᵢ fᵢ(θ₋ᵢ)`. -/
theorem proposition_7_10 (hN : Fintype.card ι ≠ 1) {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} (hq : IsEfficient u q) :
    (∃ t, IsVCG u q t ∧ IsBudgetBalanced t) ↔
      ∃ f : (i : ι) → Others Θ i → ℝ, ∀ θ, ∑ i, u i (q θ) (θ i) = ∑ i, f i (others i θ) := by
  have hN' : (Fintype.card ι : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hN)
  constructor
  · rintro ⟨t, ht, hb⟩
    choose τ hτ using ht.2
    refine ⟨fun i η => τ i η / ((Fintype.card ι : ℝ) - 1), fun θ => ?_⟩
    have h := equation_7_5 hτ θ
    rw [hb θ] at h
    rw [← Finset.sum_div, eq_div_iff hN']
    linarith
  · rintro ⟨f, hf⟩
    refine ⟨_, isVCG_of_efficient hq fun i η => ((Fintype.card ι : ℝ) - 1) * f i η, fun θ => ?_⟩
    rw [equation_7_5 (τ := fun i η => ((Fintype.card ι : ℝ) - 1) * f i η) (fun _ _ => rfl) θ, hf θ,
      ← Finset.mul_sum]
    ring

/-- **Proposition 7.10** (Börgers, p. 138) is false as printed if there is only one agent: then
every efficient rule has a budget balanced VCG mechanism, without payments, but the condition
requires the maximal utility to be the same for all types. -/
theorem proposition_7_10_printed_false :
    let u : Fin 1 → Bool → ℝ → ℝ := fun _ a x => if a = true then x else x - 1
    let q : (Fin 1 → ℝ) → Bool := fun _ => true
    IsEfficient (Θ := fun _ => ℝ) u q ∧
      (∃ t, IsVCG (Θ := fun _ => ℝ) u q t ∧ IsBudgetBalanced (Θ := fun _ => ℝ) t) ∧
      ¬ ∃ f : (i : Fin 1) → Others (fun _ => ℝ) i → ℝ, ∀ θ : Fin 1 → ℝ,
        ∑ i, u i (q θ) (θ i) = ∑ i, f i (others i θ) := by
  intro u q
  have hq : IsEfficient (Θ := fun _ => ℝ) u q := fun θ a => by cases a <;> simp [u, q]
  refine ⟨hq, ⟨_, isVCG_of_efficient hq fun _ _ => 0, fun θ => ?_⟩, ?_⟩
  · simp
  · rintro ⟨f, hf⟩
    have h0 := hf fun _ => 0
    have h1 := hf (Function.update (fun _ => 0) 0 1)
    simp only [Fin.sum_univ_one, others_update, u, q, ↓reduceIte, Function.update_self] at h0 h1
    linarith

/-- **Proposition 7.10 without unknown functions.** Let the number of agents not be one and let `q`
be efficient. A budget balanced VCG mechanism with the rule `q` exists if and only if all mixed
differences of the total utility vanish: for any two type vectors `θ⁰` and `θ¹`, the alternating sum
of the total utility over the `2 ^ N` vectors composed of `θ⁰` and `θ¹` is zero. For two agents this
is `W(a, b) + W(a', b') = W(a, b') + W(a', b)`. -/
theorem proposition_7_10_mixed_differences (hN : Fintype.card ι ≠ 1)
    {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} (hq : IsEfficient u q) :
    (∃ t, IsVCG u q t ∧ IsBudgetBalanced t) ↔ ∀ θ₀ θ₁ : (i : ι) → Θ i,
      ∑ S ∈ (Finset.univ : Finset ι).powerset, (-1 : ℝ) ^ S.card *
        ∑ i, u i (q (MWG.MechanismDesign.mixProfile θ₀ θ₁ S))
          (MWG.MechanismDesign.mixProfile θ₀ θ₁ S i) = 0 := by
  classical
  rw [proposition_7_10 hN hq]
  constructor
  · rintro ⟨f, hf⟩ θ₀ θ₁
    simp only [hf]
    exact MWG.MechanismDesign.mixedDifference_eq_zero θ₀ θ₁ (fun i θ => f i (others i θ))
      fun i θ x => by simp
  · intro h
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨fun _ _ => 0, fun θ => by simp⟩
    rcases isEmpty_or_nonempty ((i : ι) → Θ i) with he | ⟨⟨θ₀⟩⟩
    · exact ⟨fun _ _ => 0, fun θ => (he.false θ).elim⟩
    let W : ((i : ι) → Θ i) → ℝ := fun θ => ∑ i, u i (q θ) (θ i)
    let mix := MWG.MechanismDesign.mixProfile (Θ := Θ) θ₀
    -- every proper subset of the agents leaves out some agent
    have hc : ∀ S : Finset ι, ∃ i, S ≠ Finset.univ → i ∉ S := by
      intro S
      by_cases hS : S = Finset.univ
      · exact ⟨Classical.arbitrary ι, fun h => absurd hS h⟩
      · obtain ⟨i, hi⟩ := not_forall.1 fun hall => hS (Finset.eq_univ_iff_forall.2 hall)
        exact ⟨i, fun _ => hi⟩
    choose c hc using hc
    let P : Finset (Finset ι) := (Finset.univ : Finset ι).powerset.erase Finset.univ
    let s : ℝ := (-1) ^ (Finset.univ : Finset ι).card
    have hs : s * s = 1 := by simp only [s]; rw [← mul_pow]; norm_num
    let V : ι → ((i : ι) → Θ i) → ℝ := fun i θ =>
      -s * ∑ S ∈ P with c S = i, (-1 : ℝ) ^ S.card * W (mix θ S)
    have hV : ∀ i θ (x : Θ i), V i (Function.update θ i x) = V i θ := by
      intro i θ x
      simp only [V]
      congr 1
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨hS, hcS⟩ := Finset.mem_filter.1 hS
      have hi : i ∉ S := hcS ▸ hc S (Finset.ne_of_mem_erase hS)
      have : mix (Function.update θ i x) S = mix θ S := by
        funext j
        simp only [mix, MWG.MechanismDesign.mixProfile]
        split_ifs with hj
        · rw [Function.update_of_ne]
          rintro rfl
          exact hi hj
        · rfl
      rw [this]
    choose f hf using fun i => (exists_others_iff i (V i)).1 (hV i)
    refine ⟨f, fun θ => ?_⟩
    simp only [← hf]
    have h1 : ∑ i, V i θ = -s * ∑ S ∈ P, (-1 : ℝ) ^ S.card * W (mix θ S) := by
      simp only [V, ← Finset.mul_sum]
      rw [Finset.sum_fiberwise]
    have h2 : s * W θ + ∑ S ∈ P, (-1 : ℝ) ^ S.card * W (mix θ S) = 0 := by
      have h3 := h θ₀ θ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self Finset.univ)] at h3
      have h4 : MWG.MechanismDesign.mixProfile θ₀ θ Finset.univ = θ := by
        funext j
        simp [MWG.MechanismDesign.mixProfile]
      rw [h4] at h3
      exact h3
    rw [h1, eq_neg_of_add_eq_zero_right h2]
    linear_combination (-(W θ)) * hs

/-- **Text at the end of Section 7.5** (Börgers, p. 140). If all dominant strategy mechanisms with
an efficient rule are VCG mechanisms (Corollary 7.1), then the condition of Proposition 7.10 is
necessary and sufficient for the existence of *any* budget balanced dominant strategy mechanism with
this rule. Stated for convex type spaces and convex continuous utilities. -/
theorem claim_7_5_any_mechanism (hN : Fintype.card ι ≠ 1) {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)] {S : (i : ι) → Set (E i)}
    (hS : ∀ i, Convex ℝ (S i)) {u : (i : ι) → A → E i → ℝ}
    (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a)) (hcont : ∀ i a, ContinuousOn (u i a) (S i))
    {q : ((i : ι) → S i) → A} (hq : IsEfficient (fun i a (x : S i) => u i a x) q) :
    (∃ t, IsDSIC (fun i a (x : S i) => u i a x) q t ∧ IsBudgetBalanced t) ↔
      ∃ f : (i : ι) → Others (fun i => S i) i → ℝ, ∀ θ,
        ∑ i, u i (q θ) (θ i) = ∑ i, f i (others i θ) := by
  rw [← proposition_7_10 hN hq]
  exact ⟨fun ⟨t, h, hb⟩ => ⟨t, corollary_7_1 hS hconv hcont h hq, hb⟩,
    fun ⟨t, h, hb⟩ => ⟨t, proposition_7_4 h, hb⟩⟩

/-- A bound for the revenue of VCG mechanisms (Börgers, p. 140, asks for general results of this
kind). Let `W θ` be the total utility from `q`. If a VCG mechanism is ex post individually rational
with outside options `aᵢ`, then for all types `xᵢ` the revenue at `θ` is at most
`∑ᵢ (W (xᵢ, θ₋ᵢ) - uᵢ(aᵢ, xᵢ)) - (N - 1) W θ`. -/
theorem claim_7_5_individually_rational_deficit {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} {a : ι → A} (h : IsVCG u q t)
    (hIR : IsExPostIR u q t a) (θ x : (i : ι) → Θ i) :
    ∑ i, t i θ ≤ ∑ i, (∑ j, u j (q (Function.update θ i (x i))) (Function.update θ i (x i) j) -
      u i (a i) (x i)) - ((Fintype.card ι : ℝ) - 1) * ∑ i, u i (q θ) (θ i) := by
  choose τ hτ using h.2
  rw [equation_7_5 hτ θ]
  have key : ∀ i, τ i (others i θ) ≤
      ∑ j, u j (q (Function.update θ i (x i))) (Function.update θ i (x i) j) -
        u i (a i) (x i) := by
    intro i
    have h1 := vcg_report_utility (hτ i) (Function.update θ i (x i)) (x i)
    have h2 := hIR i (Function.update θ i (x i))
    rw [Function.update_idem, others_update] at h1
    rw [Function.update_self] at h1 h2
    linarith
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  linarith

end Borgers.DominantDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Budget balance in the trade and public goods models

Börgers, Section 7.5 (pp. 137, 139-140), and Problem (c) of Section 7.7 (p. 140).

* Bilateral trade: agent `0` is the seller, agent `1` the buyer, and alternative `true` is trade. No
  efficient rule has a budget balanced VCG mechanism if the type intervals overlap
  (`claim_7_5_trade`), nor any budget balanced dominant strategy mechanism
  (`claim_7_5_trade_any_mechanism`); `claim_7_5_trade_iff` is the exact condition.
* Individually rational VCG mechanisms never have a surplus in the bilateral trade model
  (`claim_7_5_trade_no_surplus`) and in the public goods model (`claim_7_5_public_no_surplus`).
* `problem_7_c`: no budget balanced dominant strategy mechanism gives a good to the one of two
  agents with the higher value, however ties are resolved.
-/

namespace Borgers.DominantDesign

/-! ## Bilateral trade -/

/-- The utilities in the bilateral trade model: the seller `0` keeps the good, which is worth his
type to him, unless there is trade; the buyer `1` gets it if there is trade. -/
def tradeUtility (i : Fin 2) (a : Bool) (x : ℝ) : ℝ :=
  if i = 0 then (if a = true then 0 else x) else (if a = true then x else 0)

variable {lo hi : Fin 2 → ℝ}

/-- The maximal welfare in the bilateral trade model is `max {θ_S, θ_B}` (Börgers, p. 139). -/
theorem trade_welfare {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q)
    (θ : (i : Fin 2) → Set.Icc (lo i) (hi i)) :
    ∑ i, tradeUtility i (q θ) (θ i) = max (θ 0 : ℝ) (θ 1) := by
  have h1 := hq θ true
  have h2 := hq θ false
  simp only [Fin.sum_univ_two, tradeUtility, ↓reduceIte, one_ne_zero, Bool.false_eq_true] at h1 h2 ⊢
  cases h : q θ <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; ring

theorem tradeUtility_convexOn (S : Set ℝ) (hS : Convex ℝ S) (i : Fin 2) (a : Bool) :
    ConvexOn ℝ S (tradeUtility i a) := by
  fin_cases i <;> cases a
  · exact convexOn_id hS
  · exact convexOn_const 0 hS
  · exact convexOn_const 0 hS
  · exact convexOn_id hS

theorem tradeUtility_continuous (i : Fin 2) (a : Bool) : Continuous (tradeUtility i a) := by
  fin_cases i <;> cases a
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id

/-- **Display (7.9)** (Börgers, p. 139): if two different numbers are possible types of both agents,
then `max {θ_S, θ_B}` is not the sum of a function of `θ_B` and a function of `θ_S`. -/
theorem equation_7_9 {θ θ' : ℝ} (h : θ < θ') (fB fS : ℝ → ℝ) :
    ¬ (max θ θ = fB θ + fS θ ∧ max θ θ' = fB θ + fS θ' ∧ max θ' θ = fB θ' + fS θ ∧
      max θ' θ' = fB θ' + fS θ') := by
  rintro ⟨h1, h2, h3, h4⟩
  rw [max_self] at h1 h4
  rw [max_eq_right h.le] at h2
  rw [max_eq_left h.le] at h3
  linarith

/-- The exact condition for budget balance in the bilateral trade model with type
intervals: an efficient rule has a budget balanced VCG mechanism if and only if the intervals have
at most one common point. -/
theorem claim_7_5_trade_iff
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q) :
    (∃ t, IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t ∧
      IsBudgetBalanced t) ↔ min (hi 0) (hi 1) ≤ max (lo 0) (lo 1) := by
  rw [proposition_7_10 (by simp) hq]
  simp only [trade_welfare hq, Fin.sum_univ_two]
  constructor
  · rintro ⟨f, hf⟩
    by_contra hlt
    rw [not_le] at hlt
    -- the two ends of the intersection of the intervals are types of both agents
    let x : (i : Fin 2) → Set.Icc (lo i) (hi i) := fun i => ⟨max (lo 0) (lo 1), by
      have := le_max_left (lo 0) (lo 1); have := le_max_right (lo 0) (lo 1)
      have := min_le_left (hi 0) (hi 1); have := min_le_right (hi 0) (hi 1)
      fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith⟩
    let y : (i : Fin 2) → Set.Icc (lo i) (hi i) := fun i => ⟨min (hi 0) (hi 1), by
      have := le_max_left (lo 0) (lo 1); have := le_max_right (lo 0) (lo 1)
      have := min_le_left (hi 0) (hi 1); have := min_le_right (hi 0) (hi 1)
      fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith⟩
    have e1 : others 0 (Function.update x 1 (y 1)) = others 0 y := by
      funext ⟨j, hj⟩
      have : j = 1 := by omega
      subst this; simp
    have e2 : others 1 (Function.update x 0 (y 0)) = others 1 y := by
      funext ⟨j, hj⟩
      have : j = 0 := by omega
      subst this; simp
    have h1 := hf x
    have h2 := hf (Function.update x 0 (y 0))
    have h3 := hf (Function.update x 1 (y 1))
    have h4 := hf y
    rw [others_update, e2] at h2
    rw [others_update, e1] at h3
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, zero_ne_one,
      Function.update_of_ne, x, y] at h1 h2 h3 h4
    rw [max_self] at h1 h4
    rw [max_eq_left hlt.le] at h2
    rw [max_eq_right hlt.le] at h3
    linarith
  · intro h
    -- one of the two types determines the welfare
    have hcase : (∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i), (θ 0 : ℝ) ≤ θ 1) ∨
        (∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i), (θ 1 : ℝ) ≤ θ 0) ∨
        (∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i), (θ 0 : ℝ) = lo 0) ∨
        ∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i), (θ 1 : ℝ) = lo 1 := by
      rcases min_le_iff.1 h with h | h <;> rcases le_max_iff.1 h with h | h
      · exact Or.inr (Or.inr (Or.inl fun θ => le_antisymm ((θ 0).2.2.trans h) (θ 0).2.1))
      · exact Or.inl fun θ => ((θ 0).2.2.trans h).trans (θ 1).2.1
      · exact Or.inr (Or.inl fun θ => ((θ 1).2.2.trans h).trans (θ 0).2.1)
      · exact Or.inr (Or.inr (Or.inr fun θ => le_antisymm ((θ 1).2.2.trans h) (θ 1).2.1))
    have mk : ∀ g₀ g₁ : ℝ → ℝ, (∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i),
        max (θ 0 : ℝ) (θ 1) = g₀ (θ 1) + g₁ (θ 0)) →
        ∃ f : (i : Fin 2) → Others (fun i => Set.Icc (lo i) (hi i)) i → ℝ,
          ∀ θ, max (θ 0 : ℝ) (θ 1) = f 0 (others 0 θ) + f 1 (others 1 θ) := by
      intro g₀ g₁ hg
      refine ⟨fun i η => if h : i = 0 then g₀ (η ⟨1, by simp [h]⟩)
        else g₁ (η ⟨0, fun e => h e.symm⟩), fun θ => ?_⟩
      simpa using hg θ
    rcases hcase with h | h | h | h
    · exact mk (fun x => x) (fun _ => 0) fun θ => by rw [max_eq_right (h θ), add_zero]
    · exact mk (fun _ => 0) (fun x => x) fun θ => by rw [max_eq_left (h θ), zero_add]
    · exact mk (fun x => max (lo 0) x) (fun _ => 0) fun θ => by rw [h θ, add_zero]
    · exact mk (fun _ => 0) (fun x => max x (lo 1)) fun θ => by rw [h θ, zero_add]

/-- If the intersection of two intervals has an interior point, it has two different points. -/
theorem trade_overlap (h : (interior (Set.Icc (lo 0) (hi 0) ∩ Set.Icc (lo 1) (hi 1))).Nonempty) :
    max (lo 0) (lo 1) < min (hi 0) (hi 1) := by
  rw [Set.Icc_inter_Icc, interior_Icc] at h
  exact Set.nonempty_Ioo.1 h

/-- **Text of Section 7.5** (Börgers, p. 139). In the bilateral trade model, let the intersection of
the two type intervals have a nonempty interior. Then no efficient rule has a budget balanced VCG
mechanism. -/
theorem claim_7_5_trade
    (h : (interior (Set.Icc (lo 0) (hi 0) ∩ Set.Icc (lo 1) (hi 1))).Nonempty)
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q) :
    ¬ ∃ t, IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t ∧
      IsBudgetBalanced t := by
  rw [claim_7_5_trade_iff hq, not_le]
  exact trade_overlap h

/-- **Text of Section 7.5** (Börgers, p. 140). In the bilateral trade model with overlapping type
intervals no budget balanced dominant strategy incentive-compatible mechanism has an efficient rule.
Individual rationality is not assumed, so this does not follow from Proposition 4.12. -/
theorem claim_7_5_trade_any_mechanism
    (h : (interior (Set.Icc (lo 0) (hi 0) ∩ Set.Icc (lo 1) (hi 1))).Nonempty)
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q) :
    ¬ ∃ t, IsDSIC (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t ∧
      IsBudgetBalanced t := by
  rintro ⟨t, hIC, hb⟩
  exact claim_7_5_trade h hq ⟨t, corollary_7_1 (fun _ => convex_Icc _ _)
    (fun i a => tradeUtility_convexOn _ (convex_Icc _ _) i a)
    (fun i a => (tradeUtility_continuous i a).continuousOn) hIC hq, hb⟩

/-- **Text before Proposition 7.9** (Börgers, p. 137). In the bilateral trade model a dominant
strategy mechanism is ex post individually rational, with no trade as the outside option, if and
only if the constraints hold for the highest type of the seller and for the lowest type of the
buyer. -/
theorem claim_7_5_trade_individually_rational (hlh : ∀ i, lo i ≤ hi i)
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    {t : Fin 2 → ((i : Fin 2) → Set.Icc (lo i) (hi i)) → ℝ}
    (hIC : IsDSIC (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t) :
    IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t (fun _ => false) ↔
      ∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i),
        (θ 0 = ⟨hi 0, hlh 0, le_rfl⟩ → hi 0 ≤ tradeUtility 0 (q θ) (hi 0) - t 0 θ) ∧
        (θ 1 = ⟨lo 1, le_rfl, hlh 1⟩ → 0 ≤ tradeUtility 1 (q θ) (lo 1) - t 1 θ) := by
  have hworst : ∀ b : Bool, b ≠ false → (fun a b : Bool => b ≤ a) b false :=
    fun b _ => Bool.false_le b
  have hs := proposition_7_9 hIC 0 (R := fun a b : Bool => b ≤ a) (low := ⟨hi 0, hlh 0, le_rfl⟩)
    (alow := false) (fun x hx => by
      have hlt : (x : ℝ) < hi 0 := lt_of_le_of_ne x.2.2 fun e => hx (Subtype.ext e)
      constructor
      · rintro (_ | _) (_ | _) ⟨h1, h2⟩ <;> simp_all [tradeUtility]
      · rintro (_ | _) (_ | _) ⟨h1, h2⟩
        · simp
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · simp) hworst
  have hb := proposition_7_9 hIC 1 (R := fun a b : Bool => b ≤ a) (low := ⟨lo 1, le_rfl, hlh 1⟩)
    (alow := false) (fun x hx => by
      have hlt : lo 1 < (x : ℝ) := lt_of_le_of_ne x.2.1 fun e => hx (Subtype.ext e.symm)
      constructor
      · rintro (_ | _) (_ | _) ⟨h1, h2⟩ <;> simp_all [tradeUtility]
      · rintro (_ | _) (_ | _) ⟨h1, h2⟩
        · simp
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · simp) hworst
  have hsplit : IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t
      (fun _ => false) ↔
      IsExPostIRFor (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t 0 false ∧
      IsExPostIRFor (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t 1 false :=
    Fin.forall_fin_two
  rw [hsplit, hs, hb]
  constructor
  · rintro ⟨h0, h1⟩ θ
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := h0 θ
      rw [← e, Function.update_eq_self] at this
      simpa [e, tradeUtility] using this
    · have := h1 θ
      rw [← e, Function.update_eq_self] at this
      simpa [e, tradeUtility] using this
  · intro h
    refine ⟨fun θ => ?_, fun θ => ?_⟩
    · simpa [tradeUtility] using (h (Function.update θ 0 ⟨hi 0, hlh 0, le_rfl⟩)).1 (by simp)
    · simpa [tradeUtility] using (h (Function.update θ 1 ⟨lo 1, le_rfl, hlh 1⟩)).2 (by simp)

/-- Individually rational VCG mechanisms exist in the bilateral trade model with nonnegative values:
take `τᵢ = 0`. So the hypotheses of `claim_7_5_trade_no_surplus` can be satisfied. -/
theorem trade_individually_rational_vcg (h0 : 0 ≤ lo 0)
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q) :
    ∃ t, IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t ∧
      IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t
        (fun _ => false) := by
  refine ⟨_, isVCG_of_efficient hq fun _ _ => 0, fun i θ => ?_⟩
  have h1 := sum_split_type
    (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a (x : ℝ)) θ i (q θ)
  rw [trade_welfare hq] at h1
  have h2 : tradeUtility i false (θ i) ≤ max (θ 0 : ℝ) (θ 1) := by
    fin_cases i
    · simp [tradeUtility]
    · simpa [tradeUtility] using Or.inl (h0.trans (θ 0).2.1)
  linarith

/-- **Text at the end of Section 7.5** (Börgers, p. 140), for bilateral trade: if trade is not
always efficient (the lowest type of the buyer is at most the highest type of the seller), then
every VCG mechanism that is ex post individually rational has zero or negative revenue at every type
vector. -/
theorem claim_7_5_trade_no_surplus (hlh : ∀ i, lo i ≤ hi i) (h : lo 1 ≤ hi 0)
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    {t : Fin 2 → ((i : Fin 2) → Set.Icc (lo i) (hi i)) → ℝ}
    (hv : IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t)
    (hIR : IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t
      (fun _ => false)) (θ : (i : Fin 2) → Set.Icc (lo i) (hi i)) : ∑ i, t i θ ≤ 0 := by
  let x : (i : Fin 2) → Set.Icc (lo i) (hi i) :=
    Fin.cons ⟨hi 0, hlh 0, le_rfl⟩ (Fin.cons ⟨lo 1, le_rfl, hlh 1⟩ finZeroElim)
  have hx0 : (x 0 : ℝ) = hi 0 := rfl
  have hx1 : (x 1 : ℝ) = lo 1 := rfl
  have key := claim_7_5_individually_rational_deficit hv hIR θ x
  simp only [trade_welfare hv.1] at key
  have hu0 : tradeUtility 0 false (x 0) = hi 0 := by simp [tradeUtility, hx0]
  have hu1 : tradeUtility 1 false (x 1) = 0 := by simp [tradeUtility]
  rw [Fin.sum_univ_two (f := fun i => max ((Function.update θ i (x i) 0 : Set.Icc (lo 0) (hi 0)) :
ℝ) (Function.update θ i (x i) 1) - tradeUtility i false (x i)), hu0, hu1] at key
  simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, zero_ne_one,
    Function.update_of_ne, hx0, hx1, Fintype.card_fin, Nat.cast_ofNat] at key
  refine key.trans ?_
  have h0 := (θ 0).2.2
  have h1 := (θ 1).2.1
  rcases le_total (hi 0) (θ 1 : ℝ) with h2 | h2
  · rw [max_eq_right h2, max_eq_right (h0.trans h2)]
    have : max (θ 0 : ℝ) (lo 1) ≤ hi 0 := max_le h0 h
    linarith
  · rw [max_eq_left h2]
    have : max (θ 0 : ℝ) (lo 1) ≤ max (θ 0 : ℝ) (θ 1) := max_le_max le_rfl h1
    linarith

/-- The condition of `claim_7_5_trade_no_surplus` is needed. If every type of the buyer is higher
than every type of the seller, then the rule "always trade" is efficient, and the mechanism in which
the buyer pays his lowest type and the seller receives his highest type is an ex post individually
rational VCG mechanism with positive revenue. -/
theorem trade_surplus_if_always_efficient (h : hi 0 < lo 1) :
    ∃ t : Fin 2 → ((i : Fin 2) → Set.Icc (lo i) (hi i)) → ℝ,
      IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) (fun _ => true) t ∧
        IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) (fun _ => true) t
          (fun _ => false) ∧ ∀ θ, 0 < ∑ i, t i θ := by
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine ⟨fun i _ => if i = 0 then -hi 0 else lo 1, ⟨fun θ a => ?_, fun i => ?_⟩,
    fun i θ => ?_, fun θ => ?_⟩
  · have h0 := (θ 0).2.2
    have h1 := (θ 1).2.1
    cases a <;> simp [Fin.sum_univ_two, tradeUtility]
    linarith
  · fin_cases i
    · refine ⟨fun η => (η ⟨1, by simp⟩ : ℝ) - hi 0, fun θ => ?_⟩
      simp only [Fin.zero_eta, ↓reduceIte, e0, Finset.sum_singleton, tradeUtility, one_ne_zero,
        others_apply]
      ring
    · exact ⟨fun _ => lo 1, fun θ => by simp [e1, tradeUtility]⟩
  · have h0 := (θ 0).2.2
    have h1 := (θ 1).2.1
    fin_cases i
    · simpa [tradeUtility] using h0
    · simpa [tradeUtility] using h1
  · simp only [Fin.sum_univ_two, ↓reduceIte, one_ne_zero]
    linarith

/-! ## Public goods -/

/-- The utilities in the public goods model with cost `c` of the good, of which every one of the `N`
agents bears the same share (Börgers, p. 138, on costs). -/
noncomputable def publicUtility (N : ℕ) (c : ℝ) (_ : Fin N) (a : Bool) (x : ℝ) : ℝ :=
  if a = true then x - c / N else 0

/-- The maximal welfare in the public goods model. -/
theorem public_welfare {N : ℕ} (hN : 0 < N) {c : ℝ} {lo hi : Fin N → ℝ}
    {q : ((i : Fin N) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q)
    (θ : (i : Fin N) → Set.Icc (lo i) (hi i)) :
    ∑ i, publicUtility N c i (q θ) (θ i) = max 0 (∑ i, (θ i : ℝ) - c) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : ∑ i, publicUtility N c i true (θ i) = ∑ i, (θ i : ℝ) - c := by
    simp only [publicUtility, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN']
  have hf : ∑ i, publicUtility N c i false (θ i) = 0 := by simp [publicUtility]
  have h1 := hq θ true
  have h2 := hq θ false
  cases h : q θ
  · rw [h, hf, ht] at h1
    rw [hf, max_eq_left h1]
  · rw [h, hf, ht] at h2
    rw [ht, max_eq_right h2]

/-- Individually rational VCG mechanisms exist in the public goods model: take `τᵢ = 0`. So the
hypotheses of `claim_7_5_public_no_surplus` can be satisfied. -/
theorem public_individually_rational_vcg {N : ℕ} (hN : 0 < N) {c : ℝ} {lo hi : Fin N → ℝ}
    {q : ((i : Fin N) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q) :
    ∃ t, IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q t ∧
      IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q t
        (fun _ => false) := by
  refine ⟨_, isVCG_of_efficient hq fun _ _ => 0, fun i θ => ?_⟩
  have h1 := sum_split_type
    (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a (x : ℝ)) θ i (q θ)
  rw [public_welfare hN hq] at h1
  have h2 : publicUtility N c i false (θ i) ≤ max 0 (∑ i, (θ i : ℝ) - c) := by
    simp [publicUtility]
  linarith

/-- **Text at the end of Section 7.5** (Börgers, p. 140), for the public goods model with `N`
agents: if the good is not always worth its cost (the lowest valuations add up to at most `c`), then
every VCG mechanism that is ex post individually rational, with "no public good" as the outside
option, has zero or negative revenue net of the cost at every type vector. -/
theorem claim_7_5_public_no_surplus {N : ℕ} (hN : 0 < N) {c : ℝ} {lo hi : Fin N → ℝ}
    (hlh : ∀ i, lo i ≤ hi i) (hc : ∑ i, lo i ≤ c)
    {q : ((i : Fin N) → Set.Icc (lo i) (hi i)) → Bool}
    {t : Fin N → ((i : Fin N) → Set.Icc (lo i) (hi i)) → ℝ}
    (hv : IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q t)
    (hIR : IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q t
      (fun _ => false)) (θ : (i : Fin N) → Set.Icc (lo i) (hi i)) : ∑ i, t i θ ≤ 0 := by
  let x : (i : Fin N) → Set.Icc (lo i) (hi i) := fun i => ⟨lo i, le_rfl, hlh i⟩
  have key := claim_7_5_individually_rational_deficit hv hIR θ x
  simp only [public_welfare hN hv.1] at key
  refine key.trans ?_
  set y : ℝ := ∑ i, (θ i : ℝ) - c with hy
  have hupd : ∀ i, ∑ j, ((Function.update θ i (x i) j : Set.Icc (lo j) (hi j)) : ℝ) - c =
      y - (θ i - lo i) := by
    intro i
    have h1 := sum_update_type (A := Unit) (fun j _ (z : Set.Icc (lo j) (hi j)) => (z : ℝ)) θ i
      (x i) ()
    have h2 := sum_split_type (A := Unit) (fun j _ (z : Set.Icc (lo j) (hi j)) => (z : ℝ)) θ i ()
    have h3 : ((x i : Set.Icc (lo i) (hi i)) : ℝ) = lo i := rfl
    linarith
  simp only [hupd, publicUtility, Bool.false_eq_true, ↓reduceIte, sub_zero, Fintype.card_fin]
  have hd : ∀ i, 0 ≤ (θ i : ℝ) - lo i := fun i => sub_nonneg.2 (θ i).2.1
  have hsum : y ≤ ∑ i, ((θ i : ℝ) - lo i) := by
    rw [Finset.sum_sub_distrib]
    linarith
  rw [sub_nonpos]
  rcases le_total y 0 with h0 | h0
  · rw [max_eq_left h0, mul_zero]
    exact (Finset.sum_eq_zero fun i _ => max_eq_left (by linarith [hd i])).le
  · rw [max_eq_right h0]
    by_cases hex : ∃ i, y ≤ (θ i : ℝ) - lo i
    · obtain ⟨i, hi⟩ := hex
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), max_eq_left (by linarith), zero_add]
      refine (Finset.sum_le_sum fun j _ => max_le h0 (sub_le_self y (hd j))).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred hN]
    · have : ∀ i, max 0 (y - ((θ i : ℝ) - lo i)) = y - (θ i - lo i) := fun i =>
        max_eq_right (sub_nonneg.2 (not_le.1 fun h => hex ⟨i, h⟩).le)
      simp only [this]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith

/-! ## Problem (c) -/

/-- **Problem (c)** (Börgers, p. 140). One good is to be allocated to one of two agents with values
in `[lo, hi]`. The answer is no: there is no budget balanced dominant strategy incentive-compatible
mechanism which gives the good to the agent with the higher value. The alternatives are the vectors
of the probabilities of getting the good; nothing is assumed about the allocation in case of a tie,
and individual rationality is not required. -/
theorem problem_7_c {lo hi : ℝ} (hlh : lo < hi) {q : (Fin 2 → Set.Icc lo hi) → Fin 2 → ℝ}
    (hq : ∀ θ i j, (θ j : ℝ) < θ i → q θ i = 1 ∧ q θ j = 0)
    {t : Fin 2 → (Fin 2 → Set.Icc lo hi) → ℝ}
    (hIC : IsDSIC (fun i (a : Fin 2 → ℝ) (x : Set.Icc lo hi) => a i * x) q t) :
    ¬ IsBudgetBalanced t := by
  intro hb
  have hd : 0 < hi - lo := sub_pos.2 hlh
  -- six types `z 0 < z 1 < … < z 5`
  let z : Fin 6 → Set.Icc lo hi := fun k => ⟨lo + (k : ℝ) / 5 * (hi - lo), by
    have h1 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h2 : (k : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.1 k.2
    constructor <;> nlinarith⟩
  have hz : ∀ k l, k < l → (z k : ℝ) < z l := by
    intro k l hkl
    have : (k : ℝ) < l := by exact_mod_cast hkl
    simp only [z]
    nlinarith
  let P : Fin 6 → Fin 6 → Fin 2 → Set.Icc lo hi := fun k l => ![z k, z l]
  have up0 : ∀ k l m, Function.update (P k l) 0 (z m) = P m l := by
    intro k l m; funext i; fin_cases i <;> simp [P]
  have up1 : ∀ k l m, Function.update (P k l) 1 (z m) = P k m := by
    intro k l m; funext i; fin_cases i <;> simp [P]
  have win0 : ∀ k l, l < k → q (P k l) 0 = 1 ∧ q (P k l) 1 = 0 :=
    fun k l h => hq (P k l) 0 1 (hz l k h)
  have win1 : ∀ k l, k < l → q (P k l) 1 = 1 ∧ q (P k l) 0 = 0 :=
    fun k l h => hq (P k l) 1 0 (hz k l h)
  have ic0 : ∀ k l m, q (P m l) 0 * z k - t 0 (P m l) ≤ q (P k l) 0 * z k - t 0 (P k l) := by
    intro k l m
    have := hIC (P k l) 0 (z m)
    rwa [up0] at this
  have ic1 : ∀ k l m, q (P k m) 1 * z l - t 1 (P k m) ≤ q (P k l) 1 * z l - t 1 (P k l) := by
    intro k l m
    have := hIC (P k l) 1 (z m)
    rwa [up1] at this
  have a1 := ic0 2 1 0
  have a2 := ic0 4 1 2
  have a3 := ic0 0 5 4
  have a4 := ic1 0 5 1
  have a5 := ic1 4 3 5
  have a6 := ic1 4 1 3
  rw [(win1 0 1 (by decide)).2, (win0 2 1 (by decide)).1] at a1
  rw [(win0 4 1 (by decide)).1, (win0 2 1 (by decide)).1] at a2
  rw [(win1 0 5 (by decide)).2, (win1 4 5 (by decide)).2] at a3
  rw [(win1 0 5 (by decide)).1, (win1 0 1 (by decide)).1] at a4
  rw [(win0 4 3 (by decide)).2, (win1 4 5 (by decide)).1] at a5
  rw [(win0 4 3 (by decide)).2, (win0 4 1 (by decide)).2] at a6
  have b1 := hb (P 0 1)
  have b2 := hb (P 4 1)
  have b3 := hb (P 0 5)
  have b4 := hb (P 4 5)
  rw [Fin.sum_univ_two] at b1 b2 b3 b4
  linarith [hz 2 3 (by decide)]

/-- **Problem (c)** for deterministic allocations, where the alternative is the agent who gets the
good. -/
theorem problem_7_c_deterministic {lo hi : ℝ} (hlh : lo < hi)
    {q : (Fin 2 → Set.Icc lo hi) → Fin 2} (hq : ∀ θ i j, (θ j : ℝ) < θ i → q θ = i) :
    ¬ ∃ t, IsDSIC (fun i a (x : Set.Icc lo hi) => goodUtility i a x) q t ∧
      IsBudgetBalanced t := by
  rintro ⟨t, hIC, hb⟩
  refine problem_7_c hlh (q := fun θ i => if q θ = i then 1 else 0) (t := t) (fun θ i j h => ?_)
    (fun θ i x => ?_) hb
  · have hij : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ h
    simp [hq θ i j h, hij]
  · simpa [goodUtility] using hIC θ i x

/-- The hypotheses of Problem (c) without budget balance can be satisfied: the second price auction
with values in `[0, 1]`. -/
theorem problem_7_c_instance :
    ∃ (q : (Fin 2 → Set.Icc (0 : ℝ) 1) → Fin 2) (t : Fin 2 → (Fin 2 → Set.Icc (0 : ℝ) 1) → ℝ),
      (∀ θ i j, (θ j : ℝ) < θ i → q θ = i) ∧
        IsDSIC (fun i a (x : Set.Icc (0 : ℝ) 1) => goodUtility i a x) q t := by
  classical
  have hmax : ∀ θ : Fin 2 → Set.Icc (0 : ℝ) 1, ∃ i, ∀ j, (θ j : ℝ) ≤ θ i :=
    fun θ => Finite.exists_max fun i => (θ i : ℝ)
  choose q hq using hmax
  refine ⟨q, _, fun θ i j h => ?_, proposition_7_4 (isVCG_of_efficient (fun θ a => ?_)
    fun _ _ => 0)⟩
  · have h1 := hq θ i
    by_contra hne
    have : q θ = j := by
      have hij : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ h
      omega
    rw [this] at h1
    linarith
  · rw [sum_goodUtility (fun i => (θ i : ℝ)), sum_goodUtility (fun i => (θ i : ℝ))]
    exact hq θ a

end Borgers.DominantDesign

set_option linter.style.longLine false
#print axioms Borgers.DominantDesign.Others
#print axioms Borgers.DominantDesign.others
#print axioms Borgers.DominantDesign.others_apply
#print axioms Borgers.DominantDesign.others_update
#print axioms Borgers.DominantDesign.update_eq_of_others_eq
#print axioms Borgers.DominantDesign.exists_others_iff
#print axioms Borgers.DominantDesign.IsDSIC
#print axioms Borgers.DominantDesign.DSImplementable
#print axioms Borgers.DominantDesign.sectionRule
#print axioms Borgers.DominantDesign.WeaklyMonotoneInEach
#print axioms Borgers.DominantDesign.IsEfficient
#print axioms Borgers.DominantDesign.HasVCGTransfers
#print axioms Borgers.DominantDesign.IsVCG
#print axioms Borgers.DominantDesign.SatisfiesPAD
#print axioms Borgers.DominantDesign.IsFlexible
#print axioms Borgers.DominantDesign.UnrestrictedDomain
#print axioms Borgers.DominantDesign.weightedWelfare
#print axioms Borgers.DominantDesign.IsAffineMaximizerOn
#print axioms Borgers.DominantDesign.RobertsStatement
#print axioms Borgers.DominantDesign.IsExPostIRFor
#print axioms Borgers.DominantDesign.IsExPostIR
#print axioms Borgers.DominantDesign.IsBudgetBalanced
#print axioms Borgers.DominantDesign.isDSIC_iff_sections
#print axioms Borgers.DominantDesign.dsImplementable_iff_sections
#print axioms Borgers.DominantDesign.claim_7_2_revelation_principle
#print axioms Borgers.DominantDesign.claim_7_2_revelation_principle_iff
#print axioms Borgers.DominantDesign.claim_7_1_bayesian
#print axioms Borgers.DominantDesign.claim_7_2_deterministic_payments
#print axioms Borgers.DominantDesign.claim_7_2_mean_balance
#print axioms Borgers.DominantDesign.claim_7_2_balance_delicate
#print axioms Borgers.DominantDesign.proposition_7_1
#print axioms Borgers.DominantDesign.proposition_7_1_sum
#print axioms Borgers.DominantDesign.DSImplementable.weaklyMonotoneInEach
#print axioms Borgers.DominantDesign.proposition_7_2_general
#print axioms Borgers.DominantDesign.proposition_7_2
#print axioms Borgers.DominantDesign.proposition_7_2_instance
#print axioms Borgers.DominantDesign.transfers_unique_of_sections
#print axioms Borgers.DominantDesign.proposition_7_3_segment
#print axioms Borgers.DominantDesign.proposition_7_3
#print axioms Borgers.DominantDesign.proposition_7_3_isOpen
#print axioms Borgers.DominantDesign.claim_7_2_lotteries
#print axioms Borgers.DominantDesign.jumpUtility
#print axioms Borgers.DominantDesign.jumpUtility_convexOn
#print axioms Borgers.DominantDesign.jumpRule
#print axioms Borgers.DominantDesign.jumpTransfer
#print axioms Borgers.DominantDesign.jump_isDSIC
#print axioms Borgers.DominantDesign.proposition_7_3_printed_false
#print axioms Borgers.DominantDesign.sum_update_type
#print axioms Borgers.DominantDesign.sum_split_type
#print axioms Borgers.DominantDesign.vcg_report_utility
#print axioms Borgers.DominantDesign.proposition_7_4
#print axioms Borgers.DominantDesign.exists_isEfficient
#print axioms Borgers.DominantDesign.isVCG_of_efficient
#print axioms Borgers.DominantDesign.claim_7_3_efficient_implementable
#print axioms Borgers.DominantDesign.equation_7_1
#print axioms Borgers.DominantDesign.claim_7_3_externality
#print axioms Borgers.DominantDesign.HasVCGTransfers.add
#print axioms Borgers.DominantDesign.vcg_of_transfers_unique
#print axioms Borgers.DominantDesign.corollary_7_1_segment
#print axioms Borgers.DominantDesign.corollary_7_1
#print axioms Borgers.DominantDesign.corollary_7_1_isOpen
#print axioms Borgers.DominantDesign.jumpRule_isEfficient
#print axioms Borgers.DominantDesign.corollary_7_1_printed_false
#print axioms Borgers.DominantDesign.goodUtility
#print axioms Borgers.DominantDesign.sum_goodUtility
#print axioms Borgers.DominantDesign.claim_7_3_second_price
#print axioms Borgers.DominantDesign.problem_7_a
#print axioms Borgers.DominantDesign.problem_7_a_implementable
#print axioms Borgers.DominantDesign.problem_7_b
#print axioms Borgers.DominantDesign.problem_7_b_range
#print axioms Borgers.DominantDesign.problem_7_b_onto_needed
#print axioms Borgers.DominantDesign.isEfficient_iff_efficientProject
#print axioms Borgers.DominantDesign.isDSIC_iff_strategyProof
#print axioms Borgers.DominantDesign.hasVCGTransfers_iff_groves
#print axioms Borgers.DominantDesign.corollary_7_1_unrestricted
#print axioms Borgers.DominantDesign.no_balanced_dsic_unrestricted
#print axioms Borgers.DominantDesign.balanced_quadratic_instance
#print axioms Borgers.DominantDesign.proposition_7_5
#print axioms Borgers.DominantDesign.claim_7_4_pad_necessary
#print axioms Borgers.DominantDesign.dsImplementable_iff_weaklyMonotoneInEach
#print axioms Borgers.DominantDesign.claim_7_4_three_alternatives
#print axioms Borgers.DominantDesign.isFlexible_of_three
#print axioms Borgers.DominantDesign.IsFlexible.exists_ne
#print axioms Borgers.DominantDesign.weightedWelfare_sub
#print axioms Borgers.DominantDesign.proposition_7_7_converse
#print axioms Borgers.DominantDesign.claim_7_4_status_quo
#print axioms Borgers.DominantDesign.affineTransfer
#print axioms Borgers.DominantDesign.equation_7_4
#print axioms Borgers.DominantDesign.affine_section_incentiveCompatible
#print axioms Borgers.DominantDesign.proposition_7_8
#print axioms Borgers.DominantDesign.proposition_7_8_printed
#print axioms Borgers.DominantDesign.proposition_7_8_iff
#print axioms Borgers.DominantDesign.proposition_7_8_iff_unrestricted
#print axioms Borgers.DominantDesign.proposition_7_8_ignoring
#print axioms Borgers.DominantDesign.IsLexMaximizer
#print axioms Borgers.DominantDesign.IsLexMaximizer.first
#print axioms Borgers.DominantDesign.weightedWelfare_update_of_zero
#print axioms Borgers.DominantDesign.proposition_7_8_lexicographic
#print axioms Borgers.DominantDesign.IsInfluential
#print axioms Borgers.DominantDesign.IsInfluential.weight_pos
#print axioms Borgers.DominantDesign.isInfluential_of_weight_pos
#print axioms Borgers.DominantDesign.isInfluential_iff
#print axioms Borgers.DominantDesign.proposition_7_7_of_roberts
#print axioms Borgers.DominantDesign.proposition_7_6
#print axioms Borgers.DominantDesign.proposition_7_6_influential
#print axioms Borgers.DominantDesign.valueUtility
#print axioms Borgers.DominantDesign.valueUtility_unrestricted
#print axioms Borgers.DominantDesign.exists_lexicographic_choice
#print axioms Borgers.DominantDesign.dictatorRule
#print axioms Borgers.DominantDesign.dictatorRule_spec
#print axioms Borgers.DominantDesign.dictatorRule_eq
#print axioms Borgers.DominantDesign.dictatorRule_range
#print axioms Borgers.DominantDesign.dictatorRule_isFlexible
#print axioms Borgers.DominantDesign.dictatorRule_affine
#print axioms Borgers.DominantDesign.dictatorRule_pad
#print axioms Borgers.DominantDesign.dictatorRule_not_weaklyMonotone
#print axioms Borgers.DominantDesign.three_le_encard_univ
#print axioms Borgers.DominantDesign.proposition_7_6_printed_false
#print axioms Borgers.DominantDesign.claim_7_4_pad_weaker
#print axioms Borgers.DominantDesign.proposition_7_7_positive_weights_false
#print axioms Borgers.DominantDesign.proposition_7_7_range_needed
#print axioms Borgers.DominantDesign.proposition_7_7_printed_false
#print axioms Borgers.DominantDesign.proposition_7_8_zero_weight_fails
#print axioms Borgers.DominantDesign.proposition_7_6_instance
#print axioms Borgers.DominantDesign.RobertsSurjectiveStatement
#print axioms Borgers.DominantDesign.sub_mean_lt
#print axioms Borgers.DominantDesign.robertsStatement_of_surjective
#print axioms Borgers.DominantDesign.proposition_7_9
#print axioms Borgers.DominantDesign.claim_7_5_costs
#print axioms Borgers.DominantDesign.equation_7_5
#print axioms Borgers.DominantDesign.proposition_7_10
#print axioms Borgers.DominantDesign.proposition_7_10_printed_false
#print axioms Borgers.DominantDesign.proposition_7_10_mixed_differences
#print axioms Borgers.DominantDesign.claim_7_5_any_mechanism
#print axioms Borgers.DominantDesign.claim_7_5_individually_rational_deficit
#print axioms Borgers.DominantDesign.tradeUtility
#print axioms Borgers.DominantDesign.trade_welfare
#print axioms Borgers.DominantDesign.tradeUtility_convexOn
#print axioms Borgers.DominantDesign.tradeUtility_continuous
#print axioms Borgers.DominantDesign.equation_7_9
#print axioms Borgers.DominantDesign.claim_7_5_trade_iff
#print axioms Borgers.DominantDesign.trade_overlap
#print axioms Borgers.DominantDesign.claim_7_5_trade
#print axioms Borgers.DominantDesign.claim_7_5_trade_any_mechanism
#print axioms Borgers.DominantDesign.claim_7_5_trade_individually_rational
#print axioms Borgers.DominantDesign.trade_individually_rational_vcg
#print axioms Borgers.DominantDesign.claim_7_5_trade_no_surplus
#print axioms Borgers.DominantDesign.trade_surplus_if_always_efficient
#print axioms Borgers.DominantDesign.publicUtility
#print axioms Borgers.DominantDesign.public_welfare
#print axioms Borgers.DominantDesign.public_individually_rational_vcg
#print axioms Borgers.DominantDesign.claim_7_5_public_no_surplus
#print axioms Borgers.DominantDesign.problem_7_c
#print axioms Borgers.DominantDesign.problem_7_c_deterministic
#print axioms Borgers.DominantDesign.problem_7_c_instance
