/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.DominanceOrder
import BorgersRobustDesign.EquilibriumExistence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Bets which improve every mechanism

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.10 (pp. 193-194): tools for
Propositions 10.10 and 10.11, for which the book gives only the intuition.

* `IsBettingCycle`: types `x true, x false` of agent `i` and `y true, y false` of agent `j`, such
  that `x b` is certain of `y b`, and `y b` is certain of `x (!b)`. Such types have inconsistent
  beliefs. `finiteTypes_bettingCycle`: they are finite types if some agent has two payoff types.
* `matchBet`: agents `i` and `j` choose `true`, `false` or `none`. If neither chooses `none`, then
  `i` wins the amount `K` from `j` if they choose the same, and otherwise `j` wins it from `i`; each
  of them pays the fee `K δ` to the designer. If one of them chooses `none`, nobody pays anything.
* `exists_equilibrium_prescribed`: on a type space in which every type vector lies in a finite
  belief-closed subset, a finite mechanism has strategies which are optimal for all types outside of
  a given set, whatever is prescribed for the types in the set. This is Proposition 10.5 for a
  changed game.
* `matchBet_equilibrium`: the bet has an equilibrium in which the types of the cycle win for sure in
  their own opinion. No other type loses, because every agent can choose `none`.
* `withPayments`: adds the outcome of the bet to any direct mechanism with transfers.
* `exists_improvement`: the result on which the propositions rest. It holds for every mechanism with
  quasi-linear utilities and every Bayesian equilibrium of it.

**Difference from the book.** The bets of Proposition 10.7 concern the types of third agents, and
the types that bet have to be known in advance, which is a fixed-point problem on a large type
space. The bet used here is between two agents about their own types; it works for `N ≥ 2`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ T S : ι → Type*} {A : Type*}

/-! ## Equilibria in which some choices are prescribed -/

/-- Let a finite mechanism be given on a type space in which every type vector lies in a finite
belief-closed subset. Prescribe the pure strategies `s₀` for the types in `D`. Then there are
strategies of the other types which are optimal, given the strategies of all types. -/
theorem exists_equilibrium_prescribed [∀ i, Finite (S i)] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A)
    (D : (i : ι) → Set (T i)) (s₀ : (i : ι) → T i → S i) :
    ∃ σ : StrategyProfile T S, (∀ i, ∀ x ∈ D i, σ i x = dirac (s₀ i x)) ∧
      ∀ i, ∀ x ∉ D i, ∀ ν, interimUtility u 𝒯 M σ i x ν ≤ interimUtility u 𝒯 M σ i x (σ i x) := by
  classical
  -- the same beliefs, but now the payoff type is the type, and the outcome is the strategy vector
  let 𝒯' : TypeSpace T T := ⟨𝒯.nonempty, fun _ => id, 𝒯.belief⟩
  let M' : Mechanism S ((i : ι) → S i) := ⟨M.nonempty, dirac⟩
  let v : ι → ((i : ι) → S i) → ((i : ι) → T i) → ℝ := fun i s τ =>
    if τ i ∈ D i then (if s i = s₀ i (τ i) then 1 else 0)
    else expect (M.outcome s) fun a => u i a (𝒯.payoffTypes τ)
  have h' : 𝒯'.IsLocallyFinite := h𝒯
  obtain ⟨σ, hσ⟩ := proposition_10_5_general h' v M'
  have hin : ∀ i, ∀ x ∈ D i, ∀ ν, interimUtility v 𝒯' M' σ i x ν = prob ν {s₀ i x} := by
    intro i x hx ν
    unfold interimUtility
    rw [← expect_const (𝒯'.belief i x) (prob ν {s₀ i x})]
    refine congrArg _ (funext fun η => ?_)
    simp only [Mechanism.mixedOutcome, expect_bind, M', expect_dirac, v,
      TypeSpace.payoffTypes, 𝒯', id, combine_same, hx, ↓reduceIte, expect_independent_combine,
      expect_const]
    exact expect_congr fun s _ => by simp [Set.indicator_apply]
  have hout : ∀ i, ∀ x ∉ D i, ∀ ν,
      interimUtility v 𝒯' M' σ i x ν = interimUtility u 𝒯 M σ i x ν := by
    intro i x hx ν
    unfold interimUtility
    refine congrArg _ (funext fun η => ?_)
    simp only [Mechanism.mixedOutcome, expect_bind, M', expect_dirac]
    refine congrArg _ (funext fun s => ?_)
    simp only [v, TypeSpace.payoffTypes_apply, 𝒯', id, combine_same, hx, ↓reduceIte]
    rfl
  refine ⟨σ, fun i x hx => ?_, fun i x hx ν => ?_⟩
  · have h1 := hσ i x (dirac (s₀ i x))
    rw [hin i x hx, hin i x hx] at h1
    have h2 : prob (dirac (s₀ i x)) {s₀ i x} = 1 := by simp [prob]
    rw [h2] at h1
    exact eq_dirac_of_support (prob_eq_one_iff.1 (le_antisymm (prob_le_one _ _) h1))
  · rw [← hout i x hx, ← hout i x hx]
    exact hσ i x ν

/-! ## Types with inconsistent beliefs -/

namespace TypeSpace

variable (𝒯 : TypeSpace Θ T) (i j : ι)

omit [Fintype ι] in
/-- Types of the agents `i` and `j` with inconsistent beliefs: the type `x b` of `i` is certain that
`j` has the type `y b`, and the type `y b` of `j` is certain that `i` has the type `x (!b)`. -/
structure IsBettingCycle (x : Bool → T i) (y : Bool → T j) : Prop where
  /-- The two agents are different. -/
  ne : i ≠ j
  /-- The two types of `i` are different. -/
  left_injective : Function.Injective x
  /-- The two types of `j` are different. -/
  right_injective : Function.Injective y
  /-- The beliefs of the types of `i`. -/
  left_certain : ∀ b, ∀ η ∈ (𝒯.belief i (x b)).weights.support, combine i (x b) η j = y b
  /-- The beliefs of the types of `j`. -/
  right_certain : ∀ b, ∀ η ∈ (𝒯.belief j (y b)).weights.support, combine j (y b) η i = x (!b)

end TypeSpace

omit [Fintype ι] in
/-- If agent `j` has two different payoff types and there is another agent `i`, then there are
betting cycles in the space of finite types. -/
theorem finiteTypes_bettingCycle [Finite ι] {hΘ : ∀ i, Nonempty (Θ i)} {i j : ι} (hij : i ≠ j)
    {a a' : Θ j} (ha : a ≠ a') : ∃ x y, (finiteTypes hΘ).IsBettingCycle i j x y := by
  classical
  -- a finite type space in which every agent has the types `true` and `false`
  let 𝒯₀ : TypeSpace Θ fun _ => Bool :=
    { nonempty := fun _ => ⟨true⟩
      payoffType := fun k b => Function.update (fun k => (hΘ k).some) j (if b then a else a') k
      belief := fun k b => dirac fun _ => if k = j then !b else b }
  have hy : Function.Injective (toFiniteType 𝒯₀ j) := by
    intro b b' h
    have h1 : 𝒯₀.payoffType j b = 𝒯₀.payoffType j b' := congrArg (fun p => p.1.1) h
    simp only [𝒯₀, Function.update_self] at h1
    cases b <;> cases b' <;> simp_all
  have hcert : ∀ k b, ∀ η ∈ ((finiteTypes hΘ).belief k (toFiniteType 𝒯₀ k b)).weights.support,
      η = fun l : {l // l ≠ k} => toFiniteType 𝒯₀ l (if k = j then !b else b) := by
    intro k b η hη
    rw [finiteTypes_belief, mem_support_map] at hη
    obtain ⟨ζ, hζ, rfl⟩ := hη
    rw [mem_support_dirac.1 hζ]
    rfl
  have hx : ∀ b, ∀ η ∈ ((finiteTypes hΘ).belief i (toFiniteType 𝒯₀ i b)).weights.support,
      combine i (toFiniteType 𝒯₀ i b) η j = toFiniteType 𝒯₀ j b := by
    intro b η hη
    rw [combine_ne _ _ _ hij.symm, hcert i b η hη]
    simp [hij]
  refine ⟨toFiniteType 𝒯₀ i, toFiniteType 𝒯₀ j, hij, fun b b' h => ?_, hy, hx, fun b η hη => ?_⟩
  · -- the types of `i` have different beliefs about the payoff type of `j`
    obtain ⟨η, hη⟩ := ((finiteTypes hΘ).belief i (toFiniteType 𝒯₀ i b)).support_weights_nonempty
    have h1 := hx b η hη
    rw [h] at hη h1
    exact hy (h1.symm.trans (hx b' η hη))
  · rw [combine_ne _ _ _ hij, hcert j b η hη]
    simp

/-! ## The bet -/

/-- The payments in the bet between `i` and `j`; see the description of the module. -/
noncomputable def matchBet (i j : ι) (K δ : ℝ) (s : ι → Option Bool) (k : ι) : ℝ :=
  if s i = none ∨ s j = none then 0
  else if k = i then K * ((if s i = s j then -1 else 1) + δ)
  else if k = j then K * ((if s i = s j then 1 else -1) + δ) else 0

/-- The bet as a mechanism whose outcomes are vectors of payments. -/
noncomputable def matchBetMechanism (i j : ι) (K δ : ℝ) :
    Mechanism (fun _ : ι => Option Bool) (ι → ℝ) :=
  ⟨fun _ => ⟨none⟩, fun s => dirac (matchBet i j K δ s)⟩

/-- Utility from payments. -/
def paymentUtility (Θ : ι → Type*) (k : ι) (r : ι → ℝ) (_ : (i : ι) → Θ i) : ℝ := -r k

omit [Fintype ι] in
theorem matchBet_ge {i j : ι} {K δ : ℝ} (hK : 0 ≤ K) (h1 : δ ≤ 1) (s : ι → Option Bool) (k : ι) :
    -(K * (1 - δ)) ≤ matchBet i j K δ s k := by
  have h2 : 0 ≤ K * (1 - δ) := mul_nonneg hK (by linarith)
  unfold matchBet
  split_ifs <;> linarith

theorem matchBet_sum {i j : ι} (hij : i ≠ j) (K δ : ℝ) (s : ι → Option Bool) :
    ∑ k, matchBet i j K δ s k = if s i = none ∨ s j = none then 0 else 2 * (K * δ) := by
  by_cases h : s i = none ∨ s j = none
  · simp [matchBet, h]
  · have h1 : ∀ k, matchBet i j K δ s k =
        (if k = i then K * ((if s i = s j then -1 else 1) + δ) else 0) +
          (if k = j then K * ((if s i = s j then 1 else -1) + δ) else 0) := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [matchBet, h, hij]
      · simp [matchBet, h, hk]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h]
    split_ifs <;> ring

/-- The expected utility from the bet is the expected value of a payment. -/
theorem expect_matchBet (i j : ι) (K δ : ℝ) (m : (k : ι) → Lottery (Option Bool))
    (f : (ι → ℝ) → ℝ) :
    expect ((matchBetMechanism i j K δ).mixedOutcome m) f =
      expect (independent m) fun s => f (matchBet i j K δ s) := by
  simp only [Mechanism.mixedOutcome, expect_bind, matchBetMechanism, expect_dirac]

/-- **The equilibrium of the bet.** Let every type vector lie in a finite belief-closed subset, and
let there be a betting cycle. Then the bet has a Bayesian equilibrium in which

* no type of any agent expects a loss;
* the types of the cycle expect the gain `K (1 - δ)`, the prize without the fee;
* the types `x b` and `y b'` choose `b` and `b'`. -/
theorem matchBet_equilibrium {𝒯 : TypeSpace Θ T} (h𝒯 : 𝒯.IsLocallyFinite) {i j : ι}
    {x : Bool → T i} {y : Bool → T j} (h : 𝒯.IsBettingCycle i j x y) {K δ : ℝ} (hK : 0 ≤ K)
    (h1 : δ ≤ 1) : ∃ σ : StrategyProfile T fun _ => Option Bool,
      IsBayesianEquilibrium (paymentUtility Θ) 𝒯 (matchBetMechanism i j K δ) σ ∧
      (∀ k z, 0 ≤ interimUtility (paymentUtility Θ) 𝒯 (matchBetMechanism i j K δ) σ k z (σ k z)) ∧
      (∀ b, interimUtility (paymentUtility Θ) 𝒯 (matchBetMechanism i j K δ) σ i (x b)
        (σ i (x b)) = K * (1 - δ)) ∧
      (∀ b, interimUtility (paymentUtility Θ) 𝒯 (matchBetMechanism i j K δ) σ j (y b)
        (σ j (y b)) = K * (1 - δ)) ∧
      (∀ b, σ i (x b) = dirac (some b)) ∧ ∀ b, σ j (y b) = dirac (some b) := by
  classical
  set u := paymentUtility (ι := ι) Θ with hu
  set B := matchBetMechanism i j K δ with hB
  have hij := h.ne
  let D : (k : ι) → Set (T k) := fun k =>
    {z | (∃ (e : i = k) (b : Bool), z = e ▸ x b) ∨ ∃ (e : j = k) (b : Bool), z = e ▸ y b}
  let s₀ : (k : ι) → T k → Option Bool := fun k z =>
    if (∃ e : i = k, z = e ▸ x true) ∨ ∃ e : j = k, z = e ▸ y true then some true else some false
  obtain ⟨σ, hD, hopt⟩ := exists_equilibrium_prescribed h𝒯 u B D s₀
  have hx : ∀ b, σ i (x b) = dirac (some b) := by
    intro b
    rw [hD i (x b) (Or.inl ⟨rfl, b, rfl⟩)]
    congr 1
    have h2 : (∃ e : j = i, x b = e ▸ y true) ↔ False := ⟨fun ⟨e, _⟩ => hij e.symm, False.elim⟩
    simp only [s₀, h2, or_false, exists_const, h.left_injective.eq_iff]
    cases b <;> simp
  have hy : ∀ b, σ j (y b) = dirac (some b) := by
    intro b
    rw [hD j (y b) (Or.inr ⟨rfl, b, rfl⟩)]
    congr 1
    have h2 : (∃ e : i = j, y b = e ▸ x true) ↔ False := ⟨fun ⟨e, _⟩ => hij e, False.elim⟩
    simp only [s₀, h2, false_or, exists_const, h.right_injective.eq_iff]
    cases b <;> simp
  -- no strategy gives more than the prize without the fee
  have hle : ∀ k z ν, interimUtility u 𝒯 B σ k z ν ≤ K * (1 - δ) := by
    intro k z ν
    unfold interimUtility
    refine (expect_mono fun η _ => ?_).trans_eq (expect_const _ (K * (1 - δ)))
    rw [hB, expect_matchBet]
    refine (expect_mono fun s _ => ?_).trans_eq (expect_const _ (K * (1 - δ)))
    have := matchBet_ge (i := i) (j := j) hK h1 s k
    simp only [hu, paymentUtility]
    linarith
  -- the strategy `none` gives zero
  have hnone : ∀ k z, interimUtility u 𝒯 B σ k z (dirac none) = 0 := by
    intro k z
    unfold interimUtility
    rw [← expect_const (𝒯.belief k z) 0]
    refine congrArg _ (funext fun η => ?_)
    rw [hB, expect_matchBet, expect_independent_combine, expect_dirac,
      ← expect_const (independent (σ.atOthers k η)) 0]
    refine congrArg _ (funext fun s => ?_)
    simp only [hu, paymentUtility, matchBet, neg_eq_zero]
    by_cases hki : i = k
    · subst hki; simp
    by_cases hkj : j = k
    · subst hkj; simp
    · simp [Ne.symm hki, Ne.symm hkj]
  -- the types of the cycle win for sure in their own opinion
  have hwx : ∀ b, interimUtility u 𝒯 B σ i (x b) (σ i (x b)) = K * (1 - δ) := by
    intro b
    unfold interimUtility
    rw [← expect_const (𝒯.belief i (x b)) (K * (1 - δ))]
    refine expect_congr fun η hη => ?_
    rw [hB, expect_matchBet, ← expect_const (independent (combine i (σ i (x b)) (σ.atOthers i η)))
      (K * (1 - δ))]
    refine expect_congr fun s hs => ?_
    rw [← StrategyProfile.at_combine, mem_support_independent] at hs
    have h2 := hs i
    have h3 := hs j
    rw [StrategyProfile.at, combine_same, hx, mem_support_dirac] at h2
    rw [StrategyProfile.at, h.left_certain b η hη, hy, mem_support_dirac] at h3
    simp only [hu, paymentUtility, matchBet, h2, h3, reduceCtorEq, or_self, ↓reduceIte]
    ring
  have hwy : ∀ b, interimUtility u 𝒯 B σ j (y b) (σ j (y b)) = K * (1 - δ) := by
    intro b
    unfold interimUtility
    rw [← expect_const (𝒯.belief j (y b)) (K * (1 - δ))]
    refine expect_congr fun η hη => ?_
    rw [hB, expect_matchBet, ← expect_const (independent (combine j (σ j (y b)) (σ.atOthers j η)))
      (K * (1 - δ))]
    refine expect_congr fun s hs => ?_
    rw [← StrategyProfile.at_combine, mem_support_independent] at hs
    have h2 := hs j
    have h3 := hs i
    rw [StrategyProfile.at, combine_same, hy, mem_support_dirac] at h2
    rw [StrategyProfile.at, h.right_certain b η hη, hx, mem_support_dirac] at h3
    have h4 : (some (!b) = some b) ↔ False := by cases b <;> simp
    simp only [hu, paymentUtility, matchBet, h2, h3, reduceCtorEq, or_self, ↓reduceIte, hij.symm,
      h4]
    ring
  have hall : ∀ k z ν, interimUtility u 𝒯 B σ k z ν ≤ interimUtility u 𝒯 B σ k z (σ k z) := by
    intro k z ν
    by_cases hz : z ∈ D k
    · rcases hz with ⟨rfl, b, rfl⟩ | ⟨rfl, b, rfl⟩
      · exact (hle _ _ ν).trans_eq (hwx b).symm
      · exact (hle _ _ ν).trans_eq (hwy b).symm
    · exact hopt k z hz ν
  exact ⟨σ, hall, fun k z => (hnone k z).symm.trans_le (hall k z _), hwx, hwy, hx, hy⟩

/-! ## Adding the bet to a mechanism -/

omit [Fintype ι] [DecidableEq ι] in
/-- The direct mechanism `G` with the additional payments of `H`. -/
noncomputable def withPayments (G : DirectMechanism T (A × (ι → ℝ)))
    (H : DirectMechanism T (ι → ℝ)) : DirectMechanism T (A × (ι → ℝ)) where
  nonempty := G.nonempty
  outcome τ := bind (G.outcome τ) fun o => (H.outcome τ).map fun r => (o.1, o.2 + r)

omit [Fintype ι] [DecidableEq ι] in
theorem expect_withPayments (G : DirectMechanism T (A × (ι → ℝ))) (H : DirectMechanism T (ι → ℝ))
    (τ : (i : ι) → T i) (f : A → ℝ) (g : (ι → ℝ) → ℝ) (hg : ∀ r s, g (r + s) = g r + g s) :
    expect ((withPayments G H).outcome τ) (fun o => f o.1 + g o.2) =
      expect (G.outcome τ) (fun o => f o.1 + g o.2) + expect (H.outcome τ) g := by
  simp only [withPayments, expect_bind, expect_map, hg, ← add_assoc, expect_add, expect_const]

/-- With quasi-linear utility the expected utilities from the mechanism and from the additional
payments add up. -/
theorem interimUtility_withPayments (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (G : DirectMechanism T (A × (ι → ℝ))) (H : DirectMechanism T (ι → ℝ)) (i : ι) (x y : T i) :
    interimUtility (quasiLinear u) 𝒯 (withPayments G H) (truthful T) i x (dirac y) =
      interimUtility (quasiLinear u) 𝒯 G (truthful T) i x (dirac y) +
        interimUtility (paymentUtility Θ) 𝒯 H (truthful T) i x (dirac y) := by
  simp only [interimUtility_truthful]
  rw [← expect_add]
  refine congrArg _ (funext fun η => ?_)
  exact expect_withPayments G H _ (fun a => u i a (𝒯.payoffTypes (combine i x η)))
    (fun r => -r i) fun r s => by simp; ring

/-- Truth-telling is an equilibrium of the combined mechanism if it is one of both parts. -/
theorem withPayments_equilibrium {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {G : DirectMechanism T (A × (ι → ℝ))} {H : DirectMechanism T (ι → ℝ)}
    (hG : IsBayesianEquilibrium (quasiLinear u) 𝒯 G (truthful T))
    (hH : IsBayesianEquilibrium (paymentUtility Θ) 𝒯 H (truthful T)) :
    IsBayesianEquilibrium (quasiLinear u) 𝒯 (withPayments G H) (truthful T) := by
  rw [isBayesianEquilibrium_iff_pure]
  intro i x y
  rw [show truthful T i x = dirac x from rfl, interimUtility_withPayments,
    interimUtility_withPayments]
  exact add_le_add (hG i x _) (hH i x _)

omit [Fintype ι] [DecidableEq ι] in
/-- The additional payments do not change the lottery over alternatives. -/
theorem withPayments_allocation (G : DirectMechanism T (A × (ι → ℝ)))
    (H : DirectMechanism T (ι → ℝ)) (τ : (i : ι) → T i) :
    ((withPayments G H).outcome τ).map Prod.fst = (G.outcome τ).map Prod.fst :=
  lottery_ext_expect fun f => by
    simp only [withPayments, expect_map, expect_bind, expect_const]

/-- **The improvement on which Propositions 10.10 and 10.11 rest** (Börgers, pp. 193-194). Let
utility be quasi-linear, let every type vector lie in a finite belief-closed subset, and let there
be a betting cycle `x, y`. For every mechanism with a Bayesian equilibrium `σ`, every prize `K ≥ 0`
and every fee `0 ≤ δ ≤ 1` there is a direct mechanism `G` in which truth-telling is a Bayesian
equilibrium, such that

* no type has a lower expected utility than in the equilibrium `σ`, and the expected utility of the
  types in the cycle is higher by `K (1 - δ)`;
* for every type vector the lottery over alternatives is unchanged;
* revenue is at least as large for every type vector, it is unchanged if `δ = 0`, and it is higher
  by `2 K δ` if the types of `i` and `j` are in the cycle. -/
theorem exists_improvement {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) {i j : ι} {x : Bool → T i} {y : Bool → T j}
    (h : 𝒯.IsBettingCycle i j x y) {M : Mechanism S (A × (ι → ℝ))} {σ : StrategyProfile T S}
    (hσ : IsBayesianEquilibrium (quasiLinear u) 𝒯 M σ) {K δ : ℝ} (hK : 0 ≤ K) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) : ∃ G : DirectMechanism T (A × (ι → ℝ)),
      IsBayesianEquilibrium (quasiLinear u) 𝒯 G (truthful T) ∧
      (∀ k z, interimUtility (quasiLinear u) 𝒯 M σ k z (σ k z) ≤
        interimUtility (quasiLinear u) 𝒯 G (truthful T) k z (dirac z)) ∧
      (∀ b, interimUtility (quasiLinear u) 𝒯 G (truthful T) i (x b) (dirac (x b)) =
        interimUtility (quasiLinear u) 𝒯 M σ i (x b) (σ i (x b)) + K * (1 - δ)) ∧
      (∀ b, interimUtility (quasiLinear u) 𝒯 G (truthful T) j (y b) (dirac (y b)) =
        interimUtility (quasiLinear u) 𝒯 M σ j (y b) (σ j (y b)) + K * (1 - δ)) ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      (∀ τ, expect (M.outcomeAt σ τ) (fun o => ∑ k, o.2 k) ≤
        expect (G.outcome τ) fun o => ∑ k, o.2 k) ∧
      (δ = 0 → ∀ τ, expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) fun o => ∑ k, o.2 k) ∧
      ∀ τ b b', τ i = x b → τ j = y b' → expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) (fun o => ∑ k, o.2 k) + 2 * (K * δ) := by
  obtain ⟨ρ, hρ, hpos, hwx, hwy, hx, hy⟩ := matchBet_equilibrium h𝒯 h hK h1
  set B := matchBetMechanism i j K δ with hB
  have hrev : ∀ τ, expect ((withPayments (directOf 𝒯 M σ) (directOf 𝒯 B ρ)).outcome τ)
      (fun o => ∑ k, o.2 k) = expect (M.outcomeAt σ τ) (fun o => ∑ k, o.2 k) +
        expect (independent (ρ.at τ)) fun s =>
          if s i = none ∨ s j = none then 0 else 2 * (K * δ) := by
    intro τ
    have h2 := expect_withPayments (directOf 𝒯 M σ) (directOf 𝒯 B ρ) τ (fun _ => 0)
      (fun r => ∑ k, r k) fun r s => by simp [Finset.sum_add_distrib]
    simp only [zero_add] at h2
    rw [h2]
    congr 1
    change expect (B.mixedOutcome (ρ.at τ)) _ = _
    rw [hB, expect_matchBet]
    exact congrArg _ (funext fun s => matchBet_sum h.ne K δ s)
  have hint : ∀ k z, interimUtility (quasiLinear u) 𝒯
      (withPayments (directOf 𝒯 M σ) (directOf 𝒯 B ρ)) (truthful T) k z (dirac z) =
        interimUtility (quasiLinear u) 𝒯 M σ k z (σ k z) +
          interimUtility (paymentUtility Θ) 𝒯 B ρ k z (ρ k z) := by
    intro k z
    rw [interimUtility_withPayments, interimUtility_directOf, interimUtility_directOf]
  refine ⟨withPayments (directOf 𝒯 M σ) (directOf 𝒯 B ρ),
    withPayments_equilibrium (proposition_10_2 hσ).1 (proposition_10_2 hρ).1, fun k z => ?_,
    fun b => ?_, fun b => ?_, fun τ => withPayments_allocation _ _ τ, fun τ => ?_, fun hδ τ => ?_,
    fun τ b b' hb hb' => ?_⟩
  · rw [hint]; linarith [hpos k z]
  · rw [hint, hwx]
  · rw [hint, hwy]
  · rw [hrev]
    refine le_add_of_nonneg_right ((expect_const (independent (ρ.at τ)) 0).symm.trans_le ?_)
    refine expect_mono fun s _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  · rw [hrev, hδ]; simp
  · rw [hrev]
    congr 1
    rw [← expect_const (independent (ρ.at τ)) (2 * (K * δ))]
    refine expect_congr fun s hs => ?_
    rw [mem_support_independent] at hs
    have h2 := hs i
    have h3 := hs j
    rw [StrategyProfile.at, hb, hx, mem_support_dirac] at h2
    rw [StrategyProfile.at, hb', hy, mem_support_dirac] at h3
    simp [h2, h3]

end Borgers.RobustDesign
