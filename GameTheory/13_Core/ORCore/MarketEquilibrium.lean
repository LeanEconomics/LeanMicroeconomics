/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Market
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The core and the competitive equilibria of a market (O&R, §13.4.3, pp. 265–267)

Prices are vectors `p : Fin ℓ → ℝ`; the value of a bundle is `dotProduct p z`.

* **Single input, identical production functions** (pp. 265–266; stated for any `ℓ`): the
  worth of `S` is `|S| f(∑_S ωᵢ / |S|)` and the equal split maximises total output
  (`claim_13_4_c`, `claim_13_4_c_split`); for a supergradient `p*` of `f` at the average
  endowment `ω*` ("the slope of a tangent"), with `g(z) = f(ω*) + p*(z - ω*)`, the profile
  `(g(ωᵢ))ᵢ` is in the core (`claim_13_4_d`); a supergradient exists when `ω* ≫ 0`
  (`claim_13_4_d_exists`) but need not exist otherwise (`claim_13_4_d_no_tangent`, `f = √`
  at `0`); `ω*` solves `max_z f(z) - p*(z - ωᵢ)`, `(p*, (ω*)ᵢ)` is a competitive equilibrium
  and `g(ωᵢ)` is `i`'s competitive payoff (`claim_13_4_e`); the solution need not be unique
  (`claim_13_4_e_printed_false`).
* **Definition** (p. 266): agent `i`'s problem (266.1) (`TPMarket.SolvesAgentProblem`),
  competitive equilibrium (`TPMarket.IsCompEq`), competitive payoffs (`TPMarket.compPayoff`).
* `claim_13_4_g`: in a competitive equilibrium `z*` maximises total output, so
  `v(N) = ∑ fᵢ(zᵢ*)`. **Proposition 267.1**: competitive payoffs are in the core
  (`proposition_267_1`).
* **Exercise 267.2** (corrected, see below): with `∑ ωᵢ ≫ 0` and `z*` a solution of
  `max ∑ fᵢ(zᵢ)` s.t. `∑ zᵢ ≤ ∑ ωᵢ`, the sets `∑ᵢ Xᵢ` and `{(z, y) : z ≤ ∑ zᵢ*,
  y ≥ ∑ fᵢ(zᵢ*)}` meet (`exercise_267_2_not_disjoint`) but are weakly separated by a
  hyperplane with positive output coefficient (`exercise_267_2_separation`, geometric
  Hahn–Banach); the coefficients of EVERY such hyperplane give prices `p ≥ 0` at which each
  `zᵢ*` solves (266.1) (`exercise_267_2_prices`), a competitive equilibrium when `z*` is an
  allocation (`exercise_267_2_ce_of_alloc`); some separating hyperplane gives competitive
  prices (`exercise_267_2`). Printed as "the hyperplane … defines competitive prices" it is
  false when `∑ zᵢ* < ∑ ωᵢ` (`exercise_267_2_printed_false`).
* `claim_13_4_h`: "every market with transferable payoff has a competitive equilibrium" is
  false without `∑ ωᵢ ≫ 0` (`claim_13_4_h_printed_false`: one input, `f = √`, `ω = 0`); with
  `∑ ωᵢ ≫ 0` a competitive equilibrium exists and the core is nonempty by Proposition 267.1
  (`claim_13_4_h`).

The interpretation of competitive equilibrium (trade at fixed prices, `claim_13_4_f`) and the
remarks on bargaining power (`claim_13_4_i`) are verbal.
-/

namespace OR.Core

/-! ### Prices and bundles -/

/-- The value of a sum of bundles is the sum of their values. -/
theorem market_dot_sum_sub {U : Type*} {ℓ : ℕ} (p : Fin ℓ → ℝ) (S : Finset U)
    (a b : U → Fin ℓ → ℝ) :
    ∑ i ∈ S, dotProduct p (a i - b i) = dotProduct p (∑ i ∈ S, a i - ∑ i ∈ S, b i) := by
  rw [← Finset.sum_sub_distrib, dotProduct_sum]

/-- Nonnegative prices value larger bundles more. -/
theorem market_dot_le_dot {ℓ : ℕ} {p u v : Fin ℓ → ℝ} (hp : ∀ k, 0 ≤ p k) (huv : u ≤ v) :
    dotProduct p u ≤ dotProduct p v :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (huv k) (hp k)

/-- At any prices, the net trades of an `S`-allocation are worth `0`. -/
theorem TPMarket.sum_dot_alloc {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (p : Fin ℓ → ℝ)
    {S : Finset U} {z : U → Fin ℓ → ℝ} (hz : z ∈ M.allocSet S) :
    ∑ i ∈ S, dotProduct p (z i - M.ω i) = 0 := by
  rw [market_dot_sum_sub, hz.2.2, sub_self, dotProduct_zero]

/-! ### Definition: competitive equilibrium (p. 266) -/

/-- **(266.1)** (O&R, p. 266). The bundle `zᵢ` solves agent `i`'s problem at the prices `p`:
`zᵢ ∈ ℝ^ℓ_+` maximises `fᵢ(z) - p (z - ωᵢ)` over `z ∈ ℝ^ℓ_+`. -/
def TPMarket.SolvesAgentProblem {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (p : Fin ℓ → ℝ)
    (i : U) (zi : Fin ℓ → ℝ) : Prop :=
  zi ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧ ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ,
    M.f i z - dotProduct p (z - M.ω i) ≤ M.f i zi - dotProduct p (zi - M.ω i)

/-- **Definition** (O&R, p. 266). A competitive equilibrium of a market with transferable
payoff: a price vector `p* ∈ ℝ^ℓ_+` and an allocation `(zᵢ*)` such that each `zᵢ*` solves
(266.1). -/
def TPMarket.IsCompEq {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (p : Fin ℓ → ℝ)
    (z : U → Fin ℓ → ℝ) : Prop :=
  p ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧ M.IsAllocation z ∧
    ∀ i ∈ M.N, M.SolvesAgentProblem p i (z i)

/-- **Definition** (O&R, p. 266). The competitive payoff `fᵢ(zᵢ*) - p*(zᵢ* - ωᵢ)` of agent `i`
(the value of the maximum in (266.1)). -/
def TPMarket.compPayoff {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (p : Fin ℓ → ℝ)
    (z : U → Fin ℓ → ℝ) : U → ℝ :=
  fun i => M.f i (z i) - dotProduct p (z i - M.ω i)

/-! ### Claim 13.4 g and Proposition 267.1 -/

/-- **Claim** (O&R, §13.4, p. 267, end of the proof of Proposition 267.1). In a competitive
equilibrium `(p*, z*)` the allocation `z*` maximises total output over all allocations, so
`v(N) = ∑ᵢ fᵢ(zᵢ*)`. -/
theorem claim_13_4_g {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {p : Fin ℓ → ℝ}
    {z : U → Fin ℓ → ℝ} (h : M.IsCompEq p z) :
    (∀ z' ∈ M.allocSet M.N, M.output M.N z' ≤ M.output M.N z) ∧
      M.worth M.N = ∑ i ∈ M.N, M.f i (z i) := by
  have hmax : ∀ z' ∈ M.allocSet M.N, M.output M.N z' ≤ M.output M.N z := by
    intro z' hz'
    have h1 := M.sum_dot_alloc p hz'
    have h2 := M.sum_dot_alloc p h.2.1
    have h3 : ∑ i ∈ M.N, (M.f i (z' i) - dotProduct p (z' i - M.ω i)) ≤
        ∑ i ∈ M.N, (M.f i (z i) - dotProduct p (z i - M.ω i)) :=
      Finset.sum_le_sum fun i hi => (h.2.2 i hi).2 (z' i) (hz'.1 i hi)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2] at h3
    simpa [TPMarket.output] using h3
  exact ⟨hmax, M.worth_eq_of_max h.2.1 hmax⟩

/-- **Proposition 267.1** (O&R, p. 267). Every profile of competitive payoffs in a market with
transferable payoff is in the core of the market. -/
theorem proposition_267_1 {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {p : Fin ℓ → ℝ}
    {z : U → Fin ℓ → ℝ} (h : M.IsCompEq p z) : M.compPayoff p z ∈ M.core := by
  change M.compPayoff p z ∈ M.game.core
  rw [TUGame.mem_core_iff]
  change ∑ i ∈ M.N, M.compPayoff p z i = M.worth M.N ∧
    ∀ S, IsCoalition M.N S → M.worth S ≤ ∑ i ∈ S, M.compPayoff p z i
  refine ⟨?_, fun S hS => ?_⟩
  · simp only [TPMarket.compPayoff]
    rw [Finset.sum_sub_distrib, M.sum_dot_alloc p h.2.1, sub_zero, (claim_13_4_g h).2]
  · obtain ⟨zS, hzS, hzSv, -⟩ := claim_13_4_a (M := M) hS.2
    rw [← hzSv, TPMarket.output]
    have h1 := M.sum_dot_alloc p hzS
    calc ∑ i ∈ S, M.f i (zS i)
        = ∑ i ∈ S, (M.f i (zS i) - dotProduct p (zS i - M.ω i)) := by
          rw [Finset.sum_sub_distrib, h1, sub_zero]
      _ ≤ ∑ i ∈ S, M.compPayoff p z i :=
          Finset.sum_le_sum fun i hi => (h.2.2 i (hS.2 hi)).2 (zS i) (hzS.1 i hi)

/-! ### Identical production functions: claims 13.4 c–e (pp. 265–266) -/

/-- The average endowment `∑_{i ∈ S} ωᵢ / |S|` of `S` (`ω*` for `S = N`). -/
noncomputable def TPMarket.avgEndow {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) :
    Fin ℓ → ℝ :=
  ((S.card : ℝ)⁻¹) • ∑ i ∈ S, M.ω i

open Classical in
/-- The equal split on `S`: every member of `S` gets the average endowment of `S`. -/
noncomputable def TPMarket.splitOn {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) :
    U → Fin ℓ → ℝ :=
  fun i => if i ∈ S then M.avgEndow S else 0

/-- `|S|` times the average endowment of `S` is the total endowment of `S`. -/
theorem TPMarket.card_smul_avgEndow {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) {S : Finset U}
    (hS : S.Nonempty) : (S.card : ℝ) • M.avgEndow S = ∑ i ∈ S, M.ω i := by
  have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.card_pos.ne'
  rw [TPMarket.avgEndow, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The average endowment of a set of agents is an input vector. -/
theorem TPMarket.avgEndow_mem {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) {S : Finset U}
    (hS : S ⊆ M.N) : M.avgEndow S ∈ MWG.ConsumerChoice.nonnegOrthant ℓ := by
  intro k
  simp only [TPMarket.avgEndow, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i hi => M.ω_mem i (hS hi) k)

/-- The equal split on a nonempty `S ⊆ N` is an `S`-allocation. -/
theorem TPMarket.splitOn_mem {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) {S : Finset U}
    (hSN : S ⊆ M.N) (hS : S.Nonempty) : M.splitOn S ∈ M.allocSet S := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [TPMarket.splitOn, hi, ↓reduceIte]
    exact M.avgEndow_mem hSN
  · simp [TPMarket.splitOn, hi]
  · rw [Finset.sum_congr rfl fun i hi => (by simp [TPMarket.splitOn, hi] :
      M.splitOn S i = M.avgEndow S), Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      M.card_smul_avgEndow hS]

/-- The net endowments `ωᵢ - ω_S` of the members of `S` are worth `0` at any prices. -/
theorem TPMarket.sum_dot_sub_avg {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (p : Fin ℓ → ℝ)
    {S : Finset U} (hS : S.Nonempty) :
    ∑ i ∈ S, dotProduct p (M.ω i - M.avgEndow S) = 0 := by
  rw [← dotProduct_sum, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    M.card_smul_avgEndow hS, sub_self, dotProduct_zero]

/-- **Claim** (O&R, §13.4, p. 265). If all agents have the same production function `f`, the
worth of a coalition is `v(S) = |S| f(∑_{i ∈ S} ωᵢ / |S|)` (Jensen's inequality; the book
states it for a single input, the argument works for any number of inputs). -/
theorem claim_13_4_c {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {f : (Fin ℓ → ℝ) → ℝ}
    (hf : ∀ i ∈ M.N, M.f i = f) {S : Finset U} (hSN : S ⊆ M.N) (hS : S.Nonempty) :
    M.worth S = S.card * f (M.avgEndow S) := by
  have hcpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have hconc : ConcaveOn ℝ (MWG.ConsumerChoice.nonnegOrthant ℓ) f := by
    obtain ⟨i, hi⟩ := hS
    rw [← hf i (hSN hi)]
    exact M.f_concave i (hSN hi)
  have hout : ∀ z, M.output S z = ∑ i ∈ S, f (z i) := fun z =>
    Finset.sum_congr rfl fun i hi => by rw [hf i (hSN hi)]
  have hsplit : M.output S (M.splitOn S) = S.card * f (M.avgEndow S) := by
    rw [hout, Finset.sum_congr rfl fun i hi => (by simp [TPMarket.splitOn, hi] :
      f (M.splitOn S i) = f (M.avgEndow S)), Finset.sum_const, nsmul_eq_mul]
  rw [M.worth_eq_of_max (M.splitOn_mem hSN hS) fun z' hz' => ?_, hsplit]
  rw [hsplit, hout]
  have hj := hconc.le_map_sum (t := S) (w := fun _ => ((S.card : ℝ))⁻¹) (p := z')
    (fun _ _ => inv_nonneg.2 hcpos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcpos.ne'])
    (fun i hi => hz'.1 i hi)
  have e : ∑ i ∈ S, ((S.card : ℝ))⁻¹ • z' i = M.avgEndow S := by
    rw [← Finset.smul_sum, hz'.2.2]
    rfl
  rw [e, ← Finset.smul_sum, smul_eq_mul] at hj
  have := mul_le_mul_of_nonneg_left hj hcpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at this

/-- **Claim** (O&R, §13.4, p. 265). With identical production functions, the allocation in
which each agent receives the average endowment `ω*` maximises total output. -/
theorem claim_13_4_c_split {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {f : (Fin ℓ → ℝ) → ℝ}
    (hf : ∀ i ∈ M.N, M.f i = f) (hN : M.N.Nonempty) :
    M.IsAllocation (M.splitOn M.N) ∧
      ∀ z' ∈ M.allocSet M.N, M.output M.N z' ≤ M.output M.N (M.splitOn M.N) := by
  refine ⟨M.splitOn_mem subset_rfl hN, fun z' hz' => ?_⟩
  obtain ⟨-, -, -, hmax⟩ := claim_13_4_a (M := M) subset_rfl
  have hw := claim_13_4_c hf subset_rfl hN
  have hs : M.output M.N (M.splitOn M.N) = M.N.card * f (M.avgEndow M.N) := by
    rw [TPMarket.output, Finset.sum_congr rfl fun i hi => (by
      simp [TPMarket.splitOn, hi, hf i hi] :
      M.f i (M.splitOn M.N i) = f (M.avgEndow M.N)), Finset.sum_const, nsmul_eq_mul]
  rw [hs, ← hw]
  exact hmax z' hz'

/-- `p` is a supergradient of `f` at `x` on `ℝ^ℓ_+` (O&R's "slope of a tangent", p. 265):
`f(z) ≤ f(x) + p (z - x)` for every `z ∈ ℝ^ℓ_+`. -/
def IsSupergradientAt {ℓ : ℕ} (f : (Fin ℓ → ℝ) → ℝ) (x p : Fin ℓ → ℝ) : Prop :=
  ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, f z ≤ f x + dotProduct p (z - x)

/-- A supergradient of a nondecreasing function at a point of `ℝ^ℓ_+` is nonnegative. -/
theorem IsSupergradientAt.nonneg {ℓ : ℕ} {f : (Fin ℓ → ℝ) → ℝ} {x p : Fin ℓ → ℝ}
    (hp : IsSupergradientAt f x p) (hx : x ∈ MWG.ConsumerChoice.nonnegOrthant ℓ)
    (hmono : ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, ∀ z', z ≤ z' → f z ≤ f z') :
    p ∈ MWG.ConsumerChoice.nonnegOrthant ℓ := by
  classical
  intro k
  have hle : x ≤ x + Pi.single k 1 := le_add_of_nonneg_right fun j => by
    by_cases h : j = k
    · subst h
      simp
    · simp [h]
  have hmem : x + Pi.single k 1 ∈ MWG.ConsumerChoice.nonnegOrthant ℓ :=
    fun j => (hx j).trans (hle j)
  have h1 := hp _ hmem
  have h2 := hmono x hx _ hle
  rw [add_sub_cancel_left, dotProduct_single, mul_one] at h1
  linarith

/-- **Claim** (O&R, §13.4, pp. 265–266). With identical production functions `f`, let `p*` be
a supergradient of `f` at the average endowment `ω*` and `g(z) = f(ω*) + p*(z - ω*)`. Then
`(g(ωᵢ))_{i ∈ N}` is in the core: `v(S) = |S| f(ω_S) ≤ |S| g(ω_S) = ∑_{i ∈ S} g(ωᵢ)` and
`v(N) = |N| f(ω*) = ∑_{i ∈ N} g(ωᵢ)`. -/
theorem claim_13_4_d {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {f : (Fin ℓ → ℝ) → ℝ}
    (hf : ∀ i ∈ M.N, M.f i = f) (hN : M.N.Nonempty) {p : Fin ℓ → ℝ}
    (hp : IsSupergradientAt f (M.avgEndow M.N) p) :
    (fun i => f (M.avgEndow M.N) + dotProduct p (M.ω i - M.avgEndow M.N)) ∈ M.core := by
  change _ ∈ M.game.core
  rw [TUGame.mem_core_iff]
  change ∑ i ∈ M.N, _ = M.worth M.N ∧ ∀ S, IsCoalition M.N S → M.worth S ≤ ∑ i ∈ S, _
  refine ⟨?_, fun S hS => ?_⟩
  · rw [Finset.sum_add_distrib, M.sum_dot_sub_avg p hN, add_zero, Finset.sum_const,
      nsmul_eq_mul, claim_13_4_c hf subset_rfl hN]
  · have hsplit : ∀ i, dotProduct p (M.ω i - M.avgEndow M.N) =
        dotProduct p (M.ω i - M.avgEndow S) + dotProduct p (M.avgEndow S - M.avgEndow M.N) :=
      fun i => by rw [← dotProduct_add, sub_add_sub_cancel]
    rw [claim_13_4_c hf hS.2 hS.1, Finset.sum_add_distrib, Finset.sum_congr rfl
      fun i _ => hsplit i, Finset.sum_add_distrib, M.sum_dot_sub_avg p hS.1, zero_add,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hp _ (M.avgEndow_mem hS.2)) (Nat.cast_nonneg _)

/-- **Claim** (O&R, §13.4, p. 266). With identical production functions and a supergradient
`p*` of `f` at `ω*`: (a) `ω*` solves agent `i`'s problem `max_z f(z) - p*(z - ωᵢ)` (266.1);
(b) `(p*, (ω*)ᵢ)` is a competitive equilibrium; (c) `i`'s competitive payoff is `g(ωᵢ)`. -/
theorem claim_13_4_e {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {f : (Fin ℓ → ℝ) → ℝ}
    (hf : ∀ i ∈ M.N, M.f i = f) (hN : M.N.Nonempty) {p : Fin ℓ → ℝ}
    (hp : IsSupergradientAt f (M.avgEndow M.N) p) :
    (∀ i ∈ M.N, M.SolvesAgentProblem p i (M.avgEndow M.N)) ∧
      M.IsCompEq p (M.splitOn M.N) ∧
      ∀ i ∈ M.N, M.compPayoff p (M.splitOn M.N) i =
        f (M.avgEndow M.N) + dotProduct p (M.ω i - M.avgEndow M.N) := by
  have hmem := M.avgEndow_mem (subset_refl M.N)
  have hsolve : ∀ i ∈ M.N, M.SolvesAgentProblem p i (M.avgEndow M.N) := by
    intro i hi
    refine ⟨hmem, fun z hz => ?_⟩
    rw [hf i hi]
    have h := hp z hz
    have e1 : dotProduct p (z - M.ω i) =
        dotProduct p (z - M.avgEndow M.N) + dotProduct p (M.avgEndow M.N - M.ω i) := by
      rw [← dotProduct_add, sub_add_sub_cancel]
    rw [e1]
    linarith
  have hfN : ∀ i ∈ M.N, M.f i = f := hf
  have hmono : ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, ∀ z', z ≤ z' → f z ≤ f z' := by
    obtain ⟨i, hi⟩ := hN
    rw [← hfN i hi]
    exact M.f_mono i hi
  refine ⟨hsolve, ⟨hp.nonneg hmem hmono, M.splitOn_mem subset_rfl hN, fun i hi => ?_⟩,
    fun i hi => ?_⟩
  · simp only [TPMarket.splitOn, hi, ↓reduceIte]
    exact hsolve i hi
  · simp only [TPMarket.compPayoff, TPMarket.splitOn, hi, ↓reduceIte, hf i hi]
    rw [← neg_sub (M.ω i) (M.avgEndow M.N), dotProduct_neg]
    ring

/-! ### Supporting hyperplanes in `ℝ^ℓ × ℝ` (geometric Hahn–Banach) -/

/-- The open set `{(w, y) : w ≫ 0, y < 0}` of `ℝ^ℓ × ℝ`. -/
theorem market_isOpen_posNeg (ℓ : ℕ) :
    IsOpen {a : (Fin ℓ → ℝ) × ℝ | (∀ k, 0 < a.1 k) ∧ a.2 < 0} := by
  have h1 : IsOpen {a : (Fin ℓ → ℝ) × ℝ | ∀ k, 0 < a.1 k} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const ((continuous_apply k).comp continuous_fst)
  exact h1.inter (isOpen_lt continuous_snd continuous_const)

/-- A point `(w₀, y₀)` with no point `(w₀, y₀ + ε)`, `ε > 0`, of `H` above it is not interior
to `H`. -/
theorem market_not_mem_interior {ℓ : ℕ} {H : Set ((Fin ℓ → ℝ) × ℝ)} {w0 : Fin ℓ → ℝ}
    {y0 : ℝ} (htop : ∀ ε > 0, (w0, y0 + ε) ∉ H) : (w0, y0) ∉ interior H := by
  intro h
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  refine htop (ε / 2) (half_pos hε) (hball ?_)
  rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
    abs_of_pos (half_pos hε)]
  exact max_lt hε (half_lt_self hε)

/-- A continuous linear functional on `ℝ^ℓ × ℝ` evaluated at `(w, y)`. -/
theorem market_clm_apply {ℓ : ℕ} (φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ) (w : Fin ℓ → ℝ) (y : ℝ) :
    φ (w, y) = ∑ k, w k * φ (Pi.single k 1, 0) + y * φ (0, 1) := by
  classical
  have hw : ((w, y) : (Fin ℓ → ℝ) × ℝ) =
      ∑ k, w k • ((Pi.single k (1 : ℝ) : Fin ℓ → ℝ), (0 : ℝ)) + y • ((0 : Fin ℓ → ℝ), 1) := by
    refine Prod.ext ?_ ?_
    · ext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hw, map_add, map_sum, map_smul, smul_eq_mul]
  simp only [map_smul, smul_eq_mul]

/-- The prices defined by the coefficients of a hyperplane `φ` in `ℝ^ℓ × ℝ` (input
coefficients divided by minus the output coefficient). -/
noncomputable def sepPrice {ℓ : ℕ} (φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ) : Fin ℓ → ℝ :=
  fun k => -φ (Pi.single k 1, 0) / φ (0, 1)

/-- With output coefficient `r ≠ 0`, `φ(w, y) = r (y - p w)` for the prices `p = sepPrice φ`. -/
theorem sepPrice_apply {ℓ : ℕ} {φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ} (hr : φ (0, 1) ≠ 0)
    (w : Fin ℓ → ℝ) (y : ℝ) : φ (w, y) = φ (0, 1) * (y - dotProduct (sepPrice φ) w) := by
  rw [market_clm_apply, mul_sub, dotProduct, Finset.mul_sum]
  have h : ∀ k, φ (0, 1) * (sepPrice φ k * w k) = -(w k * φ (Pi.single k 1, 0)) := by
    intro k
    simp only [sepPrice]
    field_simp
  simp only [h, Finset.sum_neg_distrib]
  ring

/-- **Supporting hyperplane** (geometric Hahn–Banach). Let `H ⊆ ℝ^ℓ × ℝ` be convex and contain
every `(w, y)` with `w ≫ 0`, `y < 0`; let `w₀ ≫ 0`, `y₀ ≥ 0`, and suppose no point `(w₀, y)`,
`y > y₀`, is in `H`. Then some continuous linear `φ` with positive output coefficient
`φ(0, 1) > 0` attains its maximum over `H` at `(w₀, y₀)`. -/
theorem market_supporting_hyperplane {ℓ : ℕ} {H : Set ((Fin ℓ → ℝ) × ℝ)}
    (hconv : Convex ℝ H) (hO : ∀ a : (Fin ℓ → ℝ) × ℝ, (∀ k, 0 < a.1 k) → a.2 < 0 → a ∈ H)
    {w0 : Fin ℓ → ℝ} {y0 : ℝ} (hw0 : ∀ k, 0 < w0 k) (hy0 : 0 ≤ y0)
    (htop : ∀ ε > 0, (w0, y0 + ε) ∉ H) :
    ∃ φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ, 0 < φ (0, 1) ∧ ∀ h ∈ H, φ h ≤ φ (w0, y0) := by
  have hint : (w0, (-1 : ℝ)) ∈ interior H :=
    interior_maximal (fun a ha => hO a ha.1 ha.2) (market_isOpen_posNeg ℓ)
      ⟨hw0, by norm_num⟩
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior
    (market_not_mem_interior htop)
  have hcl : H ⊆ closure (interior H) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨_, hint⟩]
    exact subset_closure
  have hclosed : IsClosed {h | φ h ≤ φ (w0, y0)} := isClosed_le φ.continuous continuous_const
  refine ⟨φ, ?_, fun h hh => closure_minimal (fun a ha => (hφ a ha).le) hclosed (hcl hh)⟩
  have h1 := hφ _ hint
  rw [market_clm_apply φ w0 (-1), market_clm_apply φ w0 y0] at h1
  nlinarith

/-- **Claim** (O&R, §13.4, p. 265): "the slope of a tangent" exists at an interior point. A
concave function `f ≥ 0` on `ℝ^ℓ_+` has a supergradient at every `x ≫ 0` (supporting
hyperplane to its hypograph). -/
theorem claim_13_4_d_exists {ℓ : ℕ} {f : (Fin ℓ → ℝ) → ℝ}
    (hconc : ConcaveOn ℝ (MWG.ConsumerChoice.nonnegOrthant ℓ) f)
    (hnonneg : ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, 0 ≤ f z) {x : Fin ℓ → ℝ}
    (hx : ∀ k, 0 < x k) : ∃ p, IsSupergradientAt f x p := by
  set H : Set ((Fin ℓ → ℝ) × ℝ) :=
    {a | a.1 ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧ a.2 ≤ f a.1} with hH
  have hxmem : x ∈ MWG.ConsumerChoice.nonnegOrthant ℓ := fun k => (hx k).le
  have hconv : Convex ℝ H := by
    intro a ha b hb s t hs ht hst
    refine ⟨hconc.1 ha.1 hb.1 hs ht hst, ?_⟩
    have := hconc.2 ha.1 hb.1 hs ht hst
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left ha.2 hs, mul_le_mul_of_nonneg_left hb.2 ht]
  obtain ⟨φ, hr, hφ⟩ := market_supporting_hyperplane hconv
    (fun a ha1 ha2 => ⟨fun k => (ha1 k).le, ha2.le.trans (hnonneg _ fun k => (ha1 k).le)⟩)
    hx (hnonneg x hxmem) (fun ε hε h => by linarith [h.2])
  refine ⟨sepPrice φ, fun z hz => ?_⟩
  have h := hφ (z, f z) ⟨hz, le_rfl⟩
  rw [sepPrice_apply hr.ne' z (f z), sepPrice_apply hr.ne' x (f x)] at h
  have h2 := le_of_mul_le_mul_left h hr
  rw [dotProduct_sub]
  linarith

/-- For `c ≥ 0` and `t = (1/(c+1))²`: `√t - c t > 0` (the square root beats every line
through the origin near `0`). -/
theorem market_sqrt_beats_line {c : ℝ} (hc : 0 ≤ c) :
    0 < √((1 / (c + 1)) ^ 2) - c * (1 / (c + 1)) ^ 2 := by
  have hc1 : 0 < c + 1 := by linarith
  rw [Real.sqrt_sq (by positivity)]
  have : c * (1 / (c + 1)) ^ 2 = (1 / (c + 1)) * (c / (c + 1)) := by
    field_simp
  rw [this]
  have h3 : c / (c + 1) < 1 := (div_lt_one hc1).2 (by linarith)
  nlinarith [one_div_pos.2 hc1]

/-- **Claim** (O&R, §13.4, p. 265), the tangent can fail to exist (inventory E6): the concave,
nondecreasing `f(z) = √z` has no supergradient at `0` (`f'(0+) = ∞`). -/
theorem claim_13_4_d_no_tangent :
    ¬ ∃ p, IsSupergradientAt (fun z : Fin 1 → ℝ => √(z 0)) 0 p := by
  rintro ⟨p, hp⟩
  set t : ℝ := (1 / (|p 0| + 1)) ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have h := hp (fun _ => t) fun _ => ht0
  simp only [Pi.zero_apply, Real.sqrt_zero, zero_add, sub_zero, dotProduct,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
  have h2 := market_sqrt_beats_line (abs_nonneg (p 0))
  rw [← ht] at h2
  have h3 : p 0 * t ≤ |p 0| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht0
  linarith

/-! ### One-input, one-agent markets (for counterexamples) -/

/-- The market with one agent (`Fin 1`), one input, endowment `ω₀ ≥ 0` and production function
`z ↦ g(z₀)` for a continuous, nondecreasing, concave `g ≥ 0` on `ℝ_+`. -/
noncomputable def oneInputMarket (ω0 : ℝ) (hω0 : 0 ≤ ω0) (g : ℝ → ℝ)
    (hg0 : ∀ t, 0 ≤ t → 0 ≤ g t) (hgc : ContinuousOn g (Set.Ici 0))
    (hgm : MonotoneOn g (Set.Ici 0)) (hgcc : ConcaveOn ℝ (Set.Ici 0) g) :
    TPMarket (Fin 1) 1 where
  N := Finset.univ
  hℓ := one_pos
  ω := fun _ _ => ω0
  ω_mem := fun _ _ _ => hω0
  f := fun _ z => g (z 0)
  f_nonneg := fun _ _ _ hz => hg0 _ (hz 0)
  f_cont := fun _ _ => hgc.comp (continuous_apply 0).continuousOn fun _ hz => hz 0
  f_mono := fun _ _ _ hz _ h =>
    hgm (Set.mem_Ici.2 (hz 0)) (Set.mem_Ici.2 ((hz 0).trans (h 0))) (h 0)
  f_concave := fun _ _ =>
    (hgcc.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)).subset
      (fun _ (hz : _ ∈ MWG.ConsumerChoice.nonnegOrthant 1) => Set.mem_Ici.2 (hz 0))
      (MWG.ConsumerChoice.convex_nonnegOrthant 1)

/-- In a one-agent, one-input market, an allocation gives the agent its endowment. -/
theorem oneInputMarket_alloc {ω0 : ℝ} {hω0 : 0 ≤ ω0} {g : ℝ → ℝ} {hg0 hgc hgm hgcc}
    {z : Fin 1 → Fin 1 → ℝ}
    (hz : (oneInputMarket ω0 hω0 g hg0 hgc hgm hgcc).IsAllocation z) : z 0 0 = ω0 := by
  have h := congrFun hz.2.2 0
  simpa [oneInputMarket] using h

/-- Agent `0`'s payoff `g(z₀) - p (z - ω)` in a one-agent, one-input market. -/
theorem oneInputMarket_payoff {ω0 : ℝ} {hω0 : 0 ≤ ω0} {g : ℝ → ℝ} {hg0 hgc hgm hgcc}
    (p z : Fin 1 → ℝ) :
    (oneInputMarket ω0 hω0 g hg0 hgc hgm hgcc).f 0 z -
      dotProduct p (z - (oneInputMarket ω0 hω0 g hg0 hgc hgm hgcc).ω 0) =
      g (z 0) - p 0 * (z 0 - ω0) := by
  simp [oneInputMarket, dotProduct]

/-- The market with one agent, one input, endowment `0` and `f(z) = √z`. -/
noncomputable abbrev marketSqrt : TPMarket (Fin 1) 1 :=
  oneInputMarket 0 le_rfl (fun t => √t) (fun _ _ => Real.sqrt_nonneg _)
    Real.continuous_sqrt.continuousOn (fun _ _ _ _ h => Real.sqrt_le_sqrt h)
    Real.strictConcaveOn_sqrt.concaveOn

/-- **Claim** (O&R, §13.4, p. 267), printed false (inventory E8): "every market with
transferable payoff has a competitive equilibrium". The market with one agent, one input,
`ω = 0` and `f(z) = √z` has none: the only allocation is `z = 0`, and `0` does not maximise
`√z - p z` for any `p`. (True when `∑ ωᵢ ≫ 0`: `claim_13_4_h`.) -/
theorem claim_13_4_h_printed_false :
    ¬ ∀ (U : Type) (ℓ : ℕ) (M : TPMarket U ℓ), ∃ p z, M.IsCompEq p z := by
  intro h
  obtain ⟨p, z, hp, hz, hopt⟩ := h (Fin 1) 1 marketSqrt
  have hz0 : z 0 0 = 0 := oneInputMarket_alloc hz
  set t : ℝ := (1 / (p 0 + 1)) ^ 2 with ht
  have h1 := (hopt 0 (Finset.mem_univ (0 : Fin 1) : (0 : Fin 1) ∈ marketSqrt.N)).2
    (fun _ => t) fun _ => by positivity
  simp [marketSqrt, oneInputMarket, dotProduct, hz0] at h1
  have h2 := market_sqrt_beats_line (hp 0)
  rw [← ht] at h2
  linarith

/-- The market with one agent, one input, endowment `1` and `f(z) = z` (linear). -/
noncomputable abbrev marketLin : TPMarket (Fin 1) 1 :=
  oneInputMarket 1 zero_le_one (fun t => t) (fun _ h => h) continuousOn_id monotoneOn_id
    (concaveOn_id (convex_Ici 0))

/-- **Claim** (O&R, §13.4, p. 266), printed too strongly (inventory E6): "the solution of
`max_z (f(z) - p*(z - ωᵢ))` is `ω*`" — `ω*` is *a* solution (`claim_13_4_e`), not the only
one. With `f(z) = z`, `ω = 1` and `p* = 1` (a supergradient at `ω* = 1`), every `z` solves the
problem, e.g. `z = 2`. -/
theorem claim_13_4_e_printed_false :
    ∃ (M : TPMarket (Fin 1) 1) (f : (Fin 1 → ℝ) → ℝ) (p : Fin 1 → ℝ),
      (∀ i ∈ M.N, M.f i = f) ∧ IsSupergradientAt f (M.avgEndow M.N) p ∧
      ∃ i ∈ M.N, ∃ z, z ≠ M.avgEndow M.N ∧ M.SolvesAgentProblem p i z := by
  have havg : marketLin.avgEndow marketLin.N = fun _ => 1 := by
    ext k
    simp [TPMarket.avgEndow, oneInputMarket]
  refine ⟨marketLin, fun z => z 0, fun _ => 1, fun _ _ => rfl, fun z _ => ?_, 0,
    Finset.mem_univ _, fun _ => 2, ?_, fun _ => zero_le_two, fun z _ => ?_⟩
  · rw [havg]
    simp [dotProduct]
  · rw [havg]
    intro h
    have := congrFun h 0
    norm_num at this
  · simp [oneInputMarket, dotProduct]

/-! ### Exercise 267.2: existence of a competitive equilibrium by separation -/

/-- **Exercise 267.2** (O&R, p. 267). Agent `i`'s production set
`Xᵢ = {(zᵢ, yᵢ) ∈ ℝ^ℓ_+ × ℝ : yᵢ ≤ fᵢ(zᵢ)}`. -/
def TPMarket.prodSet {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (i : U) :
    Set ((Fin ℓ → ℝ) × ℝ) :=
  {a | a.1 ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧ a.2 ≤ M.f i a.1}

/-- **Exercise 267.2** (O&R, p. 267). The set `∑_{i ∈ N} Xᵢ` of sums of points of the
production sets. -/
def TPMarket.aggProdSet {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) : Set ((Fin ℓ → ℝ) × ℝ) :=
  {a | ∃ (z : U → Fin ℓ → ℝ) (y : U → ℝ), (∀ i ∈ M.N, (z i, y i) ∈ M.prodSet i) ∧
    a = (∑ i ∈ M.N, z i, ∑ i ∈ M.N, y i)}

/-- **Exercise 267.2** (O&R, p. 267). The set `{(z, y) ∈ ℝ^ℓ × ℝ : z ≤ ∑ zᵢ*,
y ≥ ∑ fᵢ(zᵢ*)}`. -/
def TPMarket.upperSet267 {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (zs : U → Fin ℓ → ℝ) :
    Set ((Fin ℓ → ℝ) × ℝ) :=
  {b | b.1 ≤ ∑ i ∈ M.N, zs i ∧ ∑ i ∈ M.N, M.f i (zs i) ≤ b.2}

/-- **Exercise 267.2** (O&R, p. 267). `z*` solves `max ∑ᵢ fᵢ(zᵢ)` subject to
`∑ᵢ zᵢ ≤ ∑ᵢ ωᵢ` (over input vectors `zᵢ ∈ ℝ^ℓ_+`). -/
def TPMarket.IsSolution267 {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (zs : U → Fin ℓ → ℝ) :
    Prop :=
  (∀ i ∈ M.N, zs i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ) ∧
    ∑ i ∈ M.N, zs i ≤ ∑ i ∈ M.N, M.ω i ∧
    ∀ z : U → Fin ℓ → ℝ, (∀ i ∈ M.N, z i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ) →
      ∑ i ∈ M.N, z i ≤ ∑ i ∈ M.N, M.ω i → ∑ i ∈ M.N, M.f i (z i) ≤ ∑ i ∈ M.N, M.f i (zs i)

/-- The hyperplane `φ` (weakly) separates `A` from `B`: `φ a ≤ φ b` for `a ∈ A`, `b ∈ B`. -/
def MarketWeaklySeparates {ℓ : ℕ} (φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ) (A B : Set ((Fin ℓ → ℝ) × ℝ)) :
    Prop :=
  ∀ a ∈ A, ∀ b ∈ B, φ a ≤ φ b

open Classical in
/-- Give the extra bundle `v` to agent `i₀` (and nothing to agents outside `N`). -/
noncomputable def TPMarket.topUp {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (z : U → Fin ℓ → ℝ)
    (i0 : U) (v : Fin ℓ → ℝ) : U → Fin ℓ → ℝ :=
  fun i => if i ∈ M.N then z i + (if i = i0 then v else 0) else 0

/-- Properties of `topUp`: the extra bundle, zero off `N`, the total. -/
theorem TPMarket.topUp_spec {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (z : U → Fin ℓ → ℝ)
    {i0 : U} (hi0 : i0 ∈ M.N) (v : Fin ℓ → ℝ) :
    (∀ i ∈ M.N, ∃ e : Fin ℓ → ℝ, M.topUp z i0 v i = z i + e ∧ (e = 0 ∨ e = v)) ∧
      (∀ i, i ∉ M.N → M.topUp z i0 v i = 0) ∧
      ∑ i ∈ M.N, M.topUp z i0 v i = ∑ i ∈ M.N, z i + v := by
  classical
  refine ⟨fun i hi => ?_, fun i hi => by simp [TPMarket.topUp, hi], ?_⟩
  · by_cases h : i = i0
    · subst h
      exact ⟨v, by simp [TPMarket.topUp, hi], Or.inr rfl⟩
    · exact ⟨0, by simp [TPMarket.topUp, hi, h], Or.inl rfl⟩
  · rw [Finset.sum_congr rfl fun i hi => (by simp [TPMarket.topUp, hi] :
      M.topUp z i0 v i = z i + (if i = i0 then v else 0)), Finset.sum_add_distrib,
      Finset.sum_ite_eq' M.N i0]
    simp [hi0]

/-- Adding a nonnegative bundle of value `0` to a solution of (266.1) keeps it a solution
(production functions are nondecreasing). -/
theorem TPMarket.solvesAgentProblem_add {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    {p : Fin ℓ → ℝ} {i : U} (hi : i ∈ M.N) {x e : Fin ℓ → ℝ}
    (hx : M.SolvesAgentProblem p i x) (he : 0 ≤ e) (hpe : dotProduct p e = 0) :
    M.SolvesAgentProblem p i (x + e) := by
  have hle : x ≤ x + e := le_add_of_nonneg_right he
  refine ⟨fun k => (hx.1 k).trans (hle k), fun z hz => ?_⟩
  have h1 := hx.2 z hz
  have h2 := M.f_mono i hi x hx.1 _ hle
  have h3 : dotProduct p (x + e - M.ω i) = dotProduct p (x - M.ω i) := by
    rw [add_sub_right_comm, dotProduct_add, hpe, add_zero]
  rw [h3]
  linarith

/-- **Exercise 267.2** (O&R, p. 267): the maximisation problem has a solution (an output
maximising allocation, with any slack handed to one agent, does at least as well). -/
theorem exercise_267_2_solution_exists {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) :
    ∃ zs, M.IsSolution267 zs := by
  obtain ⟨zo, hzo, hzov, hmax⟩ := claim_13_4_a (M := M) subset_rfl
  refine ⟨zo, hzo.1, hzo.2.2.le, fun z hz hle => ?_⟩
  rcases M.N.eq_empty_or_nonempty with hN | ⟨i0, hi0⟩
  · simp [hN]
  obtain ⟨hsp1, hsp2, hsp3⟩ := M.topUp_spec z hi0 (∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, z i)
  have hv : 0 ≤ ∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, z i := sub_nonneg.2 hle
  have hzle : ∀ i ∈ M.N, z i ≤ M.topUp z i0 (∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, z i) i := by
    intro i hi
    obtain ⟨e, he, he'⟩ := hsp1 i hi
    rw [he]
    rcases he' with rfl | rfl
    · rw [add_zero]
    · exact le_add_of_nonneg_right hv
  have hmem : M.topUp z i0 (∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, z i) ∈ M.allocSet M.N := by
    refine ⟨fun i hi k => (hz i hi k).trans (hzle i hi k), hsp2, ?_⟩
    rw [hsp3, add_sub_cancel]
  calc ∑ i ∈ M.N, M.f i (z i)
      ≤ M.output M.N (M.topUp z i0 (∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, z i)) :=
        Finset.sum_le_sum fun i hi => M.f_mono i hi _ (hz i hi) _ (hzle i hi)
    _ ≤ M.worth M.N := hmax _ hmem
    _ = ∑ i ∈ M.N, M.f i (zo i) := hzov.symm

/-- `∑ᵢ Xᵢ` is convex (each `fᵢ` is concave). -/
theorem TPMarket.convex_aggProdSet {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) :
    Convex ℝ M.aggProdSet := by
  rintro _ ⟨z, y, hzy, rfl⟩ _ ⟨z', y', hzy', rfl⟩ s t hs ht hst
  refine ⟨fun i => s • z i + t • z' i, fun i => s * y i + t * y' i, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · exact MWG.ConsumerChoice.convex_nonnegOrthant ℓ (hzy i hi).1 (hzy' i hi).1 hs ht hst
  · have h := (M.f_concave i hi).2 (hzy i hi).1 (hzy' i hi).1 hs ht hst
    simp only [smul_eq_mul] at h
    exact (add_le_add (mul_le_mul_of_nonneg_left (hzy i hi).2 hs)
      (mul_le_mul_of_nonneg_left (hzy' i hi).2 ht)).trans h
  · refine Prod.ext ?_ ?_
    · simp [Finset.sum_add_distrib, Finset.smul_sum]
    · simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- **Exercise 267.2** (O&R, p. 267), inventory E9: the two sets of the exercise are NOT
disjoint — both contain `(∑ zᵢ*, ∑ fᵢ(zᵢ*))` — so "the hyperplane that separates" them can
only separate them weakly. -/
theorem exercise_267_2_not_disjoint {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    {zs : U → Fin ℓ → ℝ} (hzs : ∀ i ∈ M.N, zs i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ) :
    (∑ i ∈ M.N, zs i, ∑ i ∈ M.N, M.f i (zs i)) ∈ M.aggProdSet ∩ M.upperSet267 zs :=
  ⟨⟨zs, fun i => M.f i (zs i), fun i hi => ⟨hzs i hi, le_rfl⟩, rfl⟩, le_rfl, le_rfl⟩

/-- **Exercise 267.2** (O&R, p. 267), the separation step. If every component of `∑ ωᵢ` is
positive and `z*` solves the problem, some hyperplane with positive output coefficient weakly
separates `∑ᵢ Xᵢ` from `{(z, y) : z ≤ ∑ zᵢ*, y ≥ ∑ fᵢ(zᵢ*)}`, and it supports `∑ᵢ Xᵢ` at
`(∑ ωᵢ, ∑ fᵢ(zᵢ*))` (geometric Hahn–Banach; `∑ ωᵢ ≫ 0` is the Slater condition that makes
the output coefficient nonzero). -/
theorem exercise_267_2_separation {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    (hω : ∀ k, 0 < (∑ i ∈ M.N, M.ω i) k) {zs : U → Fin ℓ → ℝ} (hzs : M.IsSolution267 zs) :
    ∃ φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ, 0 < φ (0, 1) ∧
      MarketWeaklySeparates φ M.aggProdSet (M.upperSet267 zs) ∧
      ∀ a ∈ M.aggProdSet, φ a ≤ φ (∑ i ∈ M.N, M.ω i, ∑ i ∈ M.N, M.f i (zs i)) := by
  classical
  obtain ⟨i0, hi0⟩ : M.N.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hω ⟨0, M.hℓ⟩
    simp [h] at this
  set V := ∑ i ∈ M.N, M.f i (zs i) with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i hi => M.f_nonneg i hi _ (hzs.1 i hi)
  have hO : ∀ a : (Fin ℓ → ℝ) × ℝ, (∀ k, 0 < a.1 k) → a.2 < 0 → a ∈ M.aggProdSet := by
    intro a ha1 ha2
    refine ⟨fun i => if i = i0 then a.1 else 0, fun i => if i = i0 then a.2 else 0,
      fun i hi => ?_, ?_⟩
    · by_cases h : i = i0
      · subst h
        simp only [↓reduceIte]
        exact ⟨fun k => (ha1 k).le, ha2.le.trans (M.f_nonneg i hi _ fun k => (ha1 k).le)⟩
      · simp only [h, ↓reduceIte]
        exact ⟨fun _ => le_rfl, M.f_nonneg i hi _ fun _ => le_rfl⟩
    · rw [Finset.sum_ite_eq' M.N i0, Finset.sum_ite_eq' M.N i0]
      simp [hi0]
  have htop : ∀ ε > 0, (∑ i ∈ M.N, M.ω i, V + ε) ∉ M.aggProdSet := by
    rintro ε hε ⟨z, y, hzy, heq⟩
    rw [Prod.mk.injEq] at heq
    have h1 : ∑ i ∈ M.N, y i ≤ ∑ i ∈ M.N, M.f i (z i) :=
      Finset.sum_le_sum fun i hi => (hzy i hi).2
    have h2 := hzs.2.2 z (fun i hi => (hzy i hi).1) heq.1.symm.le
    linarith [heq.2]
  obtain ⟨φ, hr, hφ⟩ := market_supporting_hyperplane M.convex_aggProdSet hO hω hV0 htop
  set p := sepPrice φ with hp
  have hφap : ∀ w y, φ (w, y) = φ (0, 1) * (y - dotProduct p w) := sepPrice_apply hr.ne'
  set r := φ (0, 1) with hrdef
  have hpnn : ∀ k, 0 ≤ p k := by
    intro k
    set e := ∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, zs i + Pi.single k 1 with he
    have he0 : 0 ≤ e := add_nonneg (sub_nonneg.2 hzs.2.1) (Pi.single_nonneg.2 zero_le_one)
    obtain ⟨hsp1, -, hsp3⟩ := M.topUp_spec zs hi0 e
    have hmem : (∑ i ∈ M.N, M.ω i + Pi.single k 1, V) ∈ M.aggProdSet := by
      refine ⟨M.topUp zs i0 e, fun i => M.f i (zs i), fun i hi => ?_, ?_⟩
      · obtain ⟨e', he', he''⟩ := hsp1 i hi
        have hle : zs i ≤ zs i + e' := le_add_of_nonneg_right (by
          rcases he'' with rfl | rfl
          · exact le_rfl
          · exact he0)
        rw [he']
        exact ⟨fun k => (hzs.1 i hi k).trans (hle k), M.f_mono i hi _ (hzs.1 i hi) _ hle⟩
      · rw [hsp3, he]
        congr 1
        abel
    have h := hφ _ hmem
    rw [hφap, hφap, dotProduct_add, dotProduct_single, mul_one] at h
    have h2 := le_of_mul_le_mul_left h hr
    linarith
  refine ⟨φ, hr, fun a ha b hb => (hφ a ha).trans ?_, hφ⟩
  rw [hφap, hφap]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  have h1 : dotProduct p b.1 ≤ dotProduct p (∑ i ∈ M.N, zs i) := market_dot_le_dot hpnn hb.1
  have h2 : dotProduct p (∑ i ∈ M.N, zs i) ≤ dotProduct p (∑ i ∈ M.N, M.ω i) :=
    market_dot_le_dot hpnn hzs.2.1
  linarith [hb.2]

/-- **Exercise 267.2** (O&R, p. 267), the prices. For ANY hyperplane `φ` with positive output
coefficient that weakly separates `∑ᵢ Xᵢ` from `{(z, y) : z ≤ ∑ zᵢ*, y ≥ ∑ fᵢ(zᵢ*)}` (where
the `zᵢ*` are input vectors), the coefficients define prices `p = sepPrice φ ≥ 0` at which
each `zᵢ*` solves agent `i`'s problem (266.1). -/
theorem exercise_267_2_prices {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {zs : U → Fin ℓ → ℝ}
    (hzs : ∀ i ∈ M.N, zs i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ)
    {φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ} (hr : 0 < φ (0, 1))
    (hsep : MarketWeaklySeparates φ M.aggProdSet (M.upperSet267 zs)) :
    sepPrice φ ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧
      ∀ i ∈ M.N, M.SolvesAgentProblem (sepPrice φ) i (zs i) := by
  classical
  set p := sepPrice φ with hp
  have hφap : ∀ w y, φ (w, y) = φ (0, 1) * (y - dotProduct p w) := sepPrice_apply hr.ne'
  set r := φ (0, 1) with hrdef
  have hA := (exercise_267_2_not_disjoint hzs).1
  have hB := (exercise_267_2_not_disjoint hzs).2
  refine ⟨fun k => ?_, fun i hi => ⟨hzs i hi, fun z hz => ?_⟩⟩
  · have hb : (∑ i ∈ M.N, zs i - Pi.single k 1, ∑ i ∈ M.N, M.f i (zs i)) ∈
        M.upperSet267 zs := ⟨sub_le_self _ (Pi.single_nonneg.2 zero_le_one), le_rfl⟩
    have h := hsep _ hA _ hb
    rw [hφap, hφap, dotProduct_sub, dotProduct_single, mul_one] at h
    have h2 := le_of_mul_le_mul_left h hr
    linarith
  · set w := Function.update zs i z with hw
    have hwmem : ∀ j ∈ M.N, w j ∈ MWG.ConsumerChoice.nonnegOrthant ℓ := by
      intro j hj
      by_cases h : j = i
      · subst h
        simp [hw, hz]
      · simp only [hw, Function.update_of_ne h]
        exact hzs j hj
    have hwA : (∑ j ∈ M.N, w j, ∑ j ∈ M.N, M.f j (w j)) ∈ M.aggProdSet :=
      ⟨w, fun j => M.f j (w j), fun j hj => ⟨hwmem j hj, le_rfl⟩, rfl⟩
    have h := hsep _ hwA _ hB
    rw [hφap, hφap] at h
    have h2 := le_of_mul_le_mul_left h hr
    have key : ∀ u : U → Fin ℓ → ℝ, ∑ j ∈ M.N, M.f j (u j) - dotProduct p (∑ j ∈ M.N, u j) =
        (M.f i (u i) - dotProduct p (u i)) +
          ∑ j ∈ M.N.erase i, (M.f j (u j) - dotProduct p (u j)) := by
      intro u
      rw [dotProduct_sum, ← Finset.sum_sub_distrib]
      exact (Finset.add_sum_erase M.N (fun j => M.f j (u j) - dotProduct p (u j)) hi).symm
    have hrest : ∑ j ∈ M.N.erase i, (M.f j (w j) - dotProduct p (w j)) =
        ∑ j ∈ M.N.erase i, (M.f j (zs j) - dotProduct p (zs j)) :=
      Finset.sum_congr rfl fun j hj => by
        rw [hw, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [key w, key zs, hrest] at h2
    have hwi : w i = z := by simp [hw]
    rw [hwi] at h2
    rw [dotProduct_sub, dotProduct_sub]
    linarith

/-- **Exercise 267.2** (O&R, p. 267): if the solution `z*` is an allocation (it uses up the
endowments and is `0` off `N`), the prices of any separating hyperplane with positive output
coefficient form a competitive equilibrium `(p, z*)`. -/
theorem exercise_267_2_ce_of_alloc {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    {zs : U → Fin ℓ → ℝ} (hzs : M.IsAllocation zs) {φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ}
    (hr : 0 < φ (0, 1)) (hsep : MarketWeaklySeparates φ M.aggProdSet (M.upperSet267 zs)) :
    M.IsCompEq (sepPrice φ) zs :=
  ⟨(exercise_267_2_prices hzs.1 hr hsep).1, hzs, (exercise_267_2_prices hzs.1 hr hsep).2⟩

/-- **Exercise 267.2** (O&R, p. 267), corrected (inventory E9). Let every component of
`∑ ωᵢ` be positive and let `z*` solve `max ∑ fᵢ(zᵢ)` s.t. `∑ zᵢ ≤ ∑ ωᵢ`. Then some hyperplane
with positive output coefficient weakly separates `∑ᵢ Xᵢ` from
`{(z, y) : z ≤ ∑ zᵢ*, y ≥ ∑ fᵢ(zᵢ*)}` and its coefficients are competitive prices: with them,
`z*` plus the unused endowment (of value `0`) handed to one agent is a competitive
equilibrium. -/
theorem exercise_267_2 {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    (hω : ∀ k, 0 < (∑ i ∈ M.N, M.ω i) k) {zs : U → Fin ℓ → ℝ} (hzs : M.IsSolution267 zs) :
    ∃ φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ, 0 < φ (0, 1) ∧
      MarketWeaklySeparates φ M.aggProdSet (M.upperSet267 zs) ∧ ∃ z, M.IsCompEq (sepPrice φ) z := by
  obtain ⟨φ, hr, hsep, hsupp⟩ := exercise_267_2_separation hω hzs
  obtain ⟨hpnn, hsolve⟩ := exercise_267_2_prices hzs.1 hr hsep
  set p := sepPrice φ with hp
  obtain ⟨i0, hi0⟩ : M.N.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hω ⟨0, M.hℓ⟩
    simp [h] at this
  set e := ∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, zs i with he
  have he0 : 0 ≤ e := sub_nonneg.2 hzs.2.1
  have hpe : dotProduct p e = 0 := by
    have h := hsupp _ (exercise_267_2_not_disjoint hzs.1).1
    rw [sepPrice_apply hr.ne' (∑ i ∈ M.N, zs i), sepPrice_apply hr.ne' (∑ i ∈ M.N, M.ω i)] at h
    have h2 := le_of_mul_le_mul_left h hr
    have h3 := market_dot_le_dot hpnn hzs.2.1
    rw [he, dotProduct_sub]
    linarith
  obtain ⟨hsp1, hsp2, hsp3⟩ := M.topUp_spec zs hi0 e
  have hagent : ∀ i ∈ M.N, M.SolvesAgentProblem p i (M.topUp zs i0 e i) := by
    intro i hi
    obtain ⟨e', he', he''⟩ := hsp1 i hi
    rw [he']
    rcases he'' with rfl | rfl
    · rw [add_zero]
      exact hsolve i hi
    · exact M.solvesAgentProblem_add hi (hsolve i hi) he0 hpe
  exact ⟨φ, hr, hsep, M.topUp zs i0 e, hpnn,
    ⟨fun i hi => (hagent i hi).1, hsp2, by rw [hsp3, he, add_sub_cancel]⟩, hagent⟩

/-- The market with one agent, one input, endowment `1` and `f = 0`. -/
noncomputable abbrev marketZero : TPMarket (Fin 1) 1 :=
  oneInputMarket 1 zero_le_one (fun _ => 0) (fun _ _ => le_rfl) continuousOn_const
    monotoneOn_const (concaveOn_const 0 (convex_Ici 0))

/-- The hyperplane `φ(z, y) = y - z₀` in `ℝ × ℝ`. -/
noncomputable def market267Hyperplane : (Fin 1 → ℝ) × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)

/-- `φ(z, y) = y - z₀`. -/
theorem market267Hyperplane_apply (w : Fin 1 → ℝ) (y : ℝ) :
    market267Hyperplane (w, y) = y - w 0 := rfl

/-- **Exercise 267.2** (O&R, p. 267), printed form false (inventory E9): "the coefficients of
the hyperplane that separates `∑ᵢ Xᵢ` from `{(z, y) : z ≤ ∑ zᵢ*, y ≥ ∑ fᵢ(zᵢ*)}` define
competitive prices". One agent, one input, `ω = 1`, `f = 0`: `z* = 0` solves the problem, the
hyperplane `y - z = 0` separates the two sets with output coefficient `1`, but its price
`p = 1` is not a competitive price (the agent then demands `0`, not his endowment `1`). The
separating hyperplane is not unique, and only the one supporting `∑ᵢ Xᵢ` at `(∑ ωᵢ, ·)`, or any
one when `z*` is an allocation, works (`exercise_267_2`, `exercise_267_2_ce_of_alloc`). -/
theorem exercise_267_2_printed_false :
    ∃ (M : TPMarket (Fin 1) 1) (zs : Fin 1 → Fin 1 → ℝ) (φ : (Fin 1 → ℝ) × ℝ →L[ℝ] ℝ),
      (∀ k, 0 < (∑ i ∈ M.N, M.ω i) k) ∧ M.IsSolution267 zs ∧ 0 < φ (0, 1) ∧
      MarketWeaklySeparates φ M.aggProdSet (M.upperSet267 zs) ∧
        ¬ ∃ z, M.IsCompEq (sepPrice φ) z := by
  have hp : sepPrice market267Hyperplane = fun _ => 1 := by
    ext k
    fin_cases k
    simp [sepPrice, market267Hyperplane_apply]
  refine ⟨marketZero, 0, market267Hyperplane, fun k => by simp [oneInputMarket],
    ⟨fun _ _ _ => le_rfl, fun k => by simp [oneInputMarket], fun _ _ _ => by
      simp [oneInputMarket]⟩, by simp [market267Hyperplane_apply], ?_, ?_⟩
  · rintro _ ⟨z, y, hzy, rfl⟩ b hb
    have h0 := hzy 0 (Finset.mem_univ _)
    have hb1 := hb.1 0
    have hb2 := hb.2
    simp only [marketZero, oneInputMarket, TPMarket.prodSet, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply] at h0 hb1 hb2 ⊢
    rw [market267Hyperplane_apply, market267Hyperplane_apply]
    have := h0.1 0
    linarith [h0.2]
  · rintro ⟨z, hpnn, hz, hopt⟩
    have hz0 : z 0 0 = 1 := oneInputMarket_alloc hz
    have h1 := (hopt 0 (Finset.mem_univ _)).2 0 fun _ => le_rfl
    rw [hp] at h1
    simp [oneInputMarket, dotProduct, hz0] at h1
    linarith

/-- **Claim** (O&R, §13.4, p. 267), corrected (inventory E8): if every component of `∑ ωᵢ`
is positive, the market has a competitive equilibrium (Exercise 267.2), and hence, by
Proposition 267.1, a nonempty core ("an alternative route" to Proposition 264.2). -/
theorem claim_13_4_h {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    (hω : ∀ k, 0 < (∑ i ∈ M.N, M.ω i) k) :
    (∃ p z, M.IsCompEq p z) ∧ M.core.Nonempty := by
  obtain ⟨zs, hzs⟩ := exercise_267_2_solution_exists M
  obtain ⟨φ, -, -, z, hz⟩ := exercise_267_2 hω hzs
  exact ⟨⟨_, z, hz⟩, ⟨_, proposition_267_1 hz⟩⟩

end OR.Core
