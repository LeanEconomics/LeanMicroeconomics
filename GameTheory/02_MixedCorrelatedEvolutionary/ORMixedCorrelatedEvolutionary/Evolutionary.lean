/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.FiniteExamples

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
