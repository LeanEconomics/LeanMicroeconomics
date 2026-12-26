/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SequentialSetup

/-!
# The dynamic revelation principle

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 206-208).

* `DynGame A B`: a mechanism in which the buyer first chooses `a` (after learning `τ`) and then an
  element of `B a` (after learning `θ`). `a` and `b` are the buyer's complete plans for the moves
  before and after she learns `θ`; moves of nature and the seller's randomisation are contained in
  the probability `win` of getting the good and the expected payment `pay`. This is the reduced form
  of an arbitrary game form in the sense of p. 207.
* `DynStrategy`: a pair `(σ₁, σ₂)`, where `σ₂` depends on both types and on the first action.
* `DynGame.IsOptimal`: `σ` is optimal. After the first action that `σ` prescribes, the second action
  is best for every `θ`, and no first action followed by any plan is better. (As in Proposition 2.1,
  optimality is required for every type, not for almost every type.) Nothing is required
  after a first action that `σ` does not prescribe.
* `proposition_11_1`: the dynamic revelation principle; `proposition_11_1_ex_ante`: the version for
  strategies that are only required to be optimal ex ante.
* `isIC_iff_truth_optimal`: Definition 11.2 says that truth-telling is an optimal strategy.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-- **A dynamic mechanism** (Börgers, p. 207), in reduced form; see the header of the module. -/
structure DynGame (A : Type*) (B : A → Type*) where
  win : ∀ a, B a → ℝ
  pay : ∀ a, B a → ℝ
  win_mem : ∀ a b, win a b ∈ Set.Icc (0 : ℝ) 1

/-- A strategy `σ = (σ₁, σ₂)` of the buyer (Börgers, pp. 206-207): `first τ` is the first action and
`second τ θ a` the action after the first action `a`. -/
structure DynStrategy (A : Type*) (B : A → Type*) where
  first : ℝ → A
  second : ℝ → ℝ → ∀ a, B a

namespace DynGame

variable {A : Type*} {B : A → Type*} (G : DynGame A B) (M : SeqModel)

/-- The utility of the ex post type `θ` after the actions `a` and `b`. -/
def payoff (θ : ℝ) (a : A) (b : B a) : ℝ := θ * G.win a b - G.pay a b

/-- The expected utility of the ex ante type `τ` from the first action `a` and the plan `s`. -/
noncomputable def value (τ : ℝ) (a : A) (s : ℝ → B a) : ℝ :=
  ∫ θ in M.lo..M.hi, G.payoff θ a (s θ) * M.dens τ θ

/-- The expected utility of the ex ante type `τ` from the strategy `σ`. -/
noncomputable def strategyValue (σ : DynStrategy A B) (τ : ℝ) : ℝ :=
  G.value M τ (σ.first τ) fun θ => σ.second τ θ (σ.first τ)

/-- `σ` is optimal ex ante: no first action followed by a plan whose expected utility exists is
better, for any ex ante type. -/
def IsExAnteOptimal (σ : DynStrategy A B) : Prop :=
  ∀ τ ∈ M.anteSet, ∀ a, ∀ s : ℝ → B a,
    IntervalIntegrable (fun θ => G.payoff θ a (s θ) * M.dens τ θ) volume M.lo M.hi →
    G.value M τ a s ≤ G.strategyValue M σ τ

/-- `σ` is optimal: it is optimal ex ante, and after the first action that it prescribes the second
action is best for every ex post type. -/
def IsOptimal (σ : DynStrategy A B) : Prop :=
  (∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, ∀ b : B (σ.first τ),
    G.payoff θ _ b ≤ G.payoff θ _ (σ.second τ θ (σ.first τ))) ∧ G.IsExAnteOptimal M σ

/-- The direct mechanism in which the reports of `θ` and `τ` replace the strategy `σ`. -/
def toDirect (σ : DynStrategy A B) : SeqMechanism where
  q τ θ := G.win (σ.first τ) (σ.second τ θ (σ.first τ))
  t τ θ := G.pay (σ.first τ) (σ.second τ θ (σ.first τ))

end DynGame

/-- A direct mechanism as a game: the actions are the reports. -/
def SeqMechanism.game (K : SeqMechanism) {M : SeqModel} (hK : K.IsUnitAlloc M) :
    DynGame M.anteSet fun _ => M.postSet where
  win a b := K.q a b
  pay a b := K.t a b
  win_mem a b := hK a a.2 b b.2

/-- The truthful strategy in a direct mechanism. (The projections are only there to have reports
for all real numbers.) -/
noncomputable def SeqModel.truth (M : SeqModel) :
    DynStrategy M.anteSet fun _ => M.postSet where
  first τ := Set.projIcc _ _ M.ante.lo_lt_hi.le τ
  second _ θ _ := Set.projIcc _ _ M.lo_lt_hi.le θ

theorem SeqModel.truth_first (M : SeqModel) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    M.truth.first τ = ⟨τ, hτ⟩ := Set.projIcc_of_mem M.ante.lo_lt_hi.le hτ

theorem SeqModel.truth_second (M : SeqModel) {θ : ℝ} (hθ : θ ∈ M.postSet) (τ : ℝ)
    (a : M.anteSet) : M.truth.second τ θ a = ⟨θ, hθ⟩ := Set.projIcc_of_mem M.lo_lt_hi.le hθ

variable {K : SeqMechanism} {M : SeqModel}

theorem strategyValue_truth (hK : K.IsUnitAlloc M) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    (K.game hK).strategyValue M M.truth τ = K.U M τ := by
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
  simp only [DynGame.payoff, SeqMechanism.game, M.truth_first hτ, M.truth_second hθ,
    SeqMechanism.u]

theorem isExAnteOptimal_truth_iff (hK : K.IsUnitAlloc M) :
    (K.game hK).IsExAnteOptimal M M.truth ↔ K.IsICAnte M := by
  constructor
  · intro h τ hτ τ' hτ' r hr hi
    have e : ∀ θ ∈ Set.uIcc M.lo M.hi, (θ * K.q τ' (r θ) - K.t τ' (r θ)) * M.dens τ θ =
        (K.game hK).payoff θ ⟨τ', hτ'⟩ (Set.projIcc _ _ M.lo_lt_hi.le (r θ)) * M.dens τ θ := by
      intro θ hθ
      rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
      simp only [DynGame.payoff, SeqMechanism.game, Set.projIcc_of_mem _ (hr θ hθ)]
    rw [← strategyValue_truth hK hτ, intervalIntegral.integral_congr e]
    refine h τ hτ ⟨τ', hτ'⟩ (fun θ => Set.projIcc _ _ M.lo_lt_hi.le (r θ)) (hi.congr ?_)
    intro θ hθ
    exact e θ (Set.uIoc_subset_uIcc hθ)
  · intro h τ hτ a s hi
    rw [strategyValue_truth hK hτ]
    exact h τ hτ a a.2 (fun θ => s θ) (fun θ _ => (s θ).2) hi

/-- **Definition 11.2** (Börgers, p. 208): a direct mechanism is incentive compatible iff the
truthful strategy is optimal in it. -/
theorem isIC_iff_truth_optimal (hK : K.IsUnitAlloc M) :
    K.IsIC M ↔ (K.game hK).IsOptimal M M.truth := by
  refine and_congr ⟨fun h τ hτ θ hθ b => ?_, fun h τ hτ θ hθ θ' hθ' => ?_⟩
    (isExAnteOptimal_truth_iff hK).symm
  · rw [M.truth_second hθ, DynGame.payoff, DynGame.payoff]
    simp only [SeqMechanism.game, M.truth_first hτ]
    exact h τ hτ θ hθ b b.2
  · have := h τ hτ θ hθ ⟨θ', hθ'⟩
    rw [M.truth_second hθ, DynGame.payoff, DynGame.payoff] at this
    simpa only [SeqMechanism.game, M.truth_first hτ, SeqMechanism.u] using this

variable {A : Type*} {B : A → Type*}

theorem DynGame.toDirect_isUnitAlloc (G : DynGame A B) (σ : DynStrategy A B) (M : SeqModel) :
    (G.toDirect σ).IsUnitAlloc M := fun _ _ _ _ => G.win_mem _ _

theorem DynGame.toDirect_U (G : DynGame A B) (σ : DynStrategy A B) (M : SeqModel) (τ : ℝ) :
    (G.toDirect σ).U M τ = G.strategyValue M σ τ := rfl

theorem DynGame.toDirect_isICAnte {G : DynGame A B} {σ : DynStrategy A B} {M : SeqModel}
    (h : G.IsExAnteOptimal M σ) : (G.toDirect σ).IsICAnte M :=
  fun τ hτ τ' _ r _ hi => h τ hτ (σ.first τ') (fun θ => σ.second τ' (r θ) (σ.first τ')) hi

theorem DynGame.toDirect_isIC {G : DynGame A B} {σ : DynStrategy A B} {M : SeqModel}
    (h : G.IsOptimal M σ) : (G.toDirect σ).IsIC M :=
  ⟨fun τ hτ θ hθ θ' _ => h.1 τ hτ θ hθ (σ.second τ θ' (σ.first τ)), toDirect_isICAnte h.2⟩

/-- **Proposition 11.1 (Dynamic Revelation Principle)** (Börgers, p. 207). For every dynamic
mechanism and every optimal strategy `σ` of the buyer there is a direct mechanism with an optimal
strategy `σ'` such that (i) `σ'` tells the truth about `τ`, and about `θ` after a true report of
`τ`; (ii) for all types the probability of getting the good and the payment are the probability and
the expected payment that result from `σ`. -/
theorem proposition_11_1 (G : DynGame A B) (M : SeqModel) (σ : DynStrategy A B)
    (h : G.IsOptimal M σ) : ∃ (K : SeqMechanism) (hK : K.IsUnitAlloc M)
      (σ' : DynStrategy M.anteSet fun _ => M.postSet),
      (K.game hK).IsOptimal M σ' ∧
      (∀ τ ∈ M.anteSet, (σ'.first τ : ℝ) = τ ∧
        ∀ θ ∈ M.postSet, (σ'.second τ θ (σ'.first τ) : ℝ) = θ) ∧
      ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet,
        K.q τ θ = G.win (σ.first τ) (σ.second τ θ (σ.first τ)) ∧
        K.t τ θ = G.pay (σ.first τ) (σ.second τ θ (σ.first τ)) := by
  refine ⟨G.toDirect σ, G.toDirect_isUnitAlloc σ M, M.truth,
    (isIC_iff_truth_optimal _).1 (DynGame.toDirect_isIC h), fun τ hτ => ⟨?_, fun θ hθ => ?_⟩,
    fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  · rw [M.truth_first hτ]
  · rw [M.truth_second hθ]

/-- **Proposition 11.1 for strategies that are optimal ex ante** (Börgers, p. 207): if `σ` is only
required to maximise the expected utility of every ex ante type, then so does truth-telling in the
direct mechanism. -/
theorem proposition_11_1_ex_ante (G : DynGame A B) (M : SeqModel) (σ : DynStrategy A B)
    (h : G.IsExAnteOptimal M σ) : ∃ (K : SeqMechanism) (hK : K.IsUnitAlloc M),
      (K.game hK).IsExAnteOptimal M M.truth ∧
      ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet,
        K.q τ θ = G.win (σ.first τ) (σ.second τ θ (σ.first τ)) ∧
        K.t τ θ = G.pay (σ.first τ) (σ.second τ θ (σ.first τ)) :=
  ⟨G.toDirect σ, G.toDirect_isUnitAlloc σ M,
    (isExAnteOptimal_truth_iff _).2 (DynGame.toDirect_isICAnte h), fun _ _ _ _ => ⟨rfl, rfl⟩⟩

end Borgers.DynamicDesign
