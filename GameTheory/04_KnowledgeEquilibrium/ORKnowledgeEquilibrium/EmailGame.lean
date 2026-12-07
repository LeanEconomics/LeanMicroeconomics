/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORKnowledgeEquilibrium.CommonKnowledge
import ORStrategicGames.BayesianGame
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The electronic mail game (O&R §5.5, pp. 81-84)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 5, §5.5 "The Electronic Mail Game",
and the Notes (pp. 84-85).

Encoding. Players `0, 1 : Fin 2` are O&R's players 1 and 2; actions are `Bool` with
`false` = `A` and `true` = `B`; the component game index is `Bool` with `false` = `G_a` and
`true` = `G_b`. `emailOwn M L g x y` is a player's payoff in `G_g` when he plays `x` and his
partner plays `y` (Figure 81.1; both component games are symmetric).

* **Component games** (claims 5.5 (a), (b)): `componentGame M L g`, OR1's payoff game; `A` is
  strictly dominant in `G_a` and `(A, A)` is best there, `(B, B)` is best in `G_b`, where both
  `(A, A)` and `(B, B)` are Nash equilibria; `B` is a best response in `G_b` iff the partner
  plays `B` with probability at least `L/(L + M - 1) > 1/2`.
* **No communication and full communication** (claims 5.5 (c), (d)): two-state Bayesian games
  (OR1's `BayesianGame.ofExpectedPayoff`) whose types are the cells of the information
  partitions; without communication the unique equilibrium is "always `A`" with ex-ante payoff
  `(1 - p)M`; with full communication "`A` in `a`, `B` in `b`" is an equilibrium with payoff `M`.
* **The electronic mail game** (claims 5.5 (f)-(m), Proposition 83.1). The state
  `(Q₁, Q₂) ∈ Ω = {(Q₁, Q₂) : Q₁ = Q₂ ∨ Q₁ = Q₂ + 1}` is encoded by `n = Q₁ + Q₂ ∈ ℕ`
  (`emailState n = (⌈n/2⌉, ⌊n/2⌋)` is a bijection onto `Ω`, `emailState_bijective`); the
  signals are `τ₁(n) = ⌈n/2⌉`, `τ₂(n) = ⌊n/2⌋`; the common prior is `p(0) = 1 - p`,
  `p(n) = pε(1 - ε)^{n-1}`. We prove: the prior sums to one, and every type has positive
  probability iff `0 < p` and `ε < 1` (claim 5.5 (k)); the information functions and knowledge
  of the game (claims (f)-(h)); every word of `n - 1` knowledge operators holds at `n`, some word
  of `n` operators fails, and `G_b` is never common knowledge (the only self-evident events are
  `∅` and `Ω`) (claim (i)); the posteriors `1/(2 - ε) > 1/2` (claim (l)); and
  **Proposition 83.1**: the game has exactly one Nash equilibrium, "always `A`"
  (`proposition_83_1`), including the existence half the book does not check.

Departures: the book needs `0 < p` and `ε < 1` (unstated) for every type to have positive prior
probability (Definition 25.1), prints `P₁`, `P₂` only at the states `(q, q)`, and does not verify
that "always `A`" is an equilibrium; the states are indexed by `Q₁ + Q₂`.
-/

namespace OR.KnowledgeEquilibrium

/-! ### The component games (Figure 81.1) -/

/-- **Figure 81.1** (O&R, p. 81). A player's payoff `emailOwn M L g x y` in the component game
`G_a` (`g = false`) or `G_b` (`g = true`) when he chooses `x` and his partner chooses `y`
(`false` = `A`, `true` = `B`). Both games are symmetric. -/
def emailOwn (M L : ℝ) : Bool → Bool → Bool → ℝ
  | false, false, false => M
  | true, false, false => 0
  | _, false, true => 1
  | _, true, false => -L
  | false, true, true => 0
  | true, true, true => M

/-- The payoff functions of the component game `G_g` (players `0`, `1`). -/
def componentPayoff (M L : ℝ) (g : Bool) : MWG.NoncooperativeGames.NormalForm (Fin 2)
    fun _ => Bool :=
  ⟨fun i a => emailOwn M L g (a i) (a (1 - i))⟩

/-- **Figure 81.1** (O&R, p. 81). The component game `G_g` as a strategic game (OR1). -/
def componentGame (M L : ℝ) (g : Bool) : StrategicGames.StrategicGame (Fin 2) fun _ => Bool :=
  StrategicGames.StrategicGame.ofPayoff (componentPayoff M L g)

/-- **Figure 81.1** (O&R, p. 81). The payoff table: in `G_a`, `(A,A) ↦ (M,M)`, `(A,B) ↦ (1,-L)`,
`(B,A) ↦ (-L,1)`, `(B,B) ↦ (0,0)`; in `G_b`, `(A,A) ↦ (0,0)`, `(A,B) ↦ (1,-L)`,
`(B,A) ↦ (-L,1)`, `(B,B) ↦ (M,M)`. -/
theorem figure_81_1 (M L : ℝ) :
    ((componentPayoff M L false).payoff 0 ![false, false] = M ∧
      (componentPayoff M L false).payoff 1 ![false, false] = M ∧
      (componentPayoff M L false).payoff 0 ![false, true] = 1 ∧
      (componentPayoff M L false).payoff 1 ![false, true] = -L ∧
      (componentPayoff M L false).payoff 0 ![true, false] = -L ∧
      (componentPayoff M L false).payoff 1 ![true, false] = 1 ∧
      (componentPayoff M L false).payoff 0 ![true, true] = 0 ∧
      (componentPayoff M L false).payoff 1 ![true, true] = 0) ∧
    ((componentPayoff M L true).payoff 0 ![false, false] = 0 ∧
      (componentPayoff M L true).payoff 1 ![false, false] = 0 ∧
      (componentPayoff M L true).payoff 0 ![false, true] = 1 ∧
      (componentPayoff M L true).payoff 1 ![false, true] = -L ∧
      (componentPayoff M L true).payoff 0 ![true, false] = -L ∧
      (componentPayoff M L true).payoff 1 ![true, false] = 1 ∧
      (componentPayoff M L true).payoff 0 ![true, true] = M ∧
      (componentPayoff M L true).payoff 1 ![true, true] = M) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A profile is a Nash equilibrium of `G_g` iff no player gains by switching his action. -/
theorem componentGame_isNashEquilibrium_iff (M L : ℝ) (g : Bool) (a : Fin 2 → Bool) :
    (componentGame M L g).IsNashEquilibrium a ↔
      ∀ i (x : Bool), emailOwn M L g x (a (1 - i)) ≤ emailOwn M L g (a i) (a (1 - i)) := by
  rw [componentGame, StrategicGames.StrategicGame.isNashEquilibrium_iff_update]
  refine forall_congr' fun i => forall_congr' fun x => ?_
  have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
  simp only [StrategicGames.StrategicGame.ofPayoff, Kreps.ChoicePreferenceUtility.UtilityPref,
    componentPayoff, Function.update_self, Function.update_of_ne hne]

/-- **Claim** (O&R, §5.5, p. 81). With `L > M > 1`: in `G_a` the action `A` is strictly dominant
for each player and `(A, A)` gives each player his highest payoff; in `G_b` the outcome
`(B, B)` gives each player his highest payoff, and both `(A, A)` and `(B, B)` are Nash
equilibria of `G_b`. -/
theorem claim_5_5_a {M L : ℝ} (hM : 1 < M) (hML : M < L) :
    (∀ y, emailOwn M L false true y < emailOwn M L false false y) ∧
    (∀ i (b : Fin 2 → Bool), (componentPayoff M L false).payoff i b ≤
      (componentPayoff M L false).payoff i fun _ => false) ∧
    (∀ i (b : Fin 2 → Bool), (componentPayoff M L true).payoff i b ≤
      (componentPayoff M L true).payoff i fun _ => true) ∧
    (componentGame M L true).IsNashEquilibrium (fun _ => false) ∧
    (componentGame M L true).IsNashEquilibrium (fun _ => true) := by
  refine ⟨fun y => ?_, fun i b => ?_, fun i b => ?_, ?_, ?_⟩
  · cases y <;> simp only [emailOwn] <;> linarith
  · simp only [componentPayoff]
    cases b i <;> cases b (1 - i) <;> simp only [emailOwn] <;> linarith
  · simp only [componentPayoff]
    cases b i <;> cases b (1 - i) <;> simp only [emailOwn] <;> linarith
  · rw [componentGame_isNashEquilibrium_iff]
    intro i x
    cases x <;> simp only [emailOwn] <;> linarith
  · rw [componentGame_isNashEquilibrium_iff]
    intro i x
    cases x <;> simp only [emailOwn] <;> linarith

/-- **Claim** (O&R, §5.5, p. 81). Even when sure the game is `G_b`, `B` is risky: if the partner
plays `B` with probability `q`, `B` is a best response iff `q ≥ L/(L + M - 1)`, a threshold
above `1/2`. -/
theorem claim_5_5_b {M L : ℝ} (hM : 1 < M) (hML : M < L) (q : ℝ) :
    ((1 - q) * emailOwn M L true false false + q * emailOwn M L true false true ≤
        (1 - q) * emailOwn M L true true false + q * emailOwn M L true true true ↔
      L / (L + M - 1) ≤ q) ∧ 1 / 2 < L / (L + M - 1) := by
  have hpos : 0 < L + M - 1 := by linarith
  simp only [emailOwn]
  constructor
  · rw [div_le_iff₀ hpos]
    constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ hpos]
    linarith

/-! ### Bayesian games with expected payoffs: equilibrium by unnormalised sums -/

/-- In a Bayesian game with expected payoffs (OR1's `ofExpectedPayoff`), `a*` is a Nash
equilibrium iff no type `(i, tᵢ)` gains by a deviation, where gains are measured by the
unnormalised sum `∑_{ω : τᵢ(ω) = tᵢ} pᵢ(ω) uᵢ(a*(τ(ω)), ω)` (the posterior divided by the
positive constant `pᵢ(τᵢ⁻¹(tᵢ))`). -/
theorem ofExpectedPayoff_isNashEquilibrium_iff {ι Ω : Type*} {A T : ι → Type*}
    [∀ i, DecidableEq (T i)] (signal : (i : ι) → Ω → T i) (prior : ι → PMF Ω)
    (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (u : ι → StrategicGames.Profile A × Ω → ℝ) (a : (k : Σ i, T i) → A k.1) :
    (StrategicGames.BayesianGame.ofExpectedPayoff signal prior hpos u).IsNashEquilibrium a ↔
      ∀ i (t : T i) (b : (k : Σ i, T i) → A k.1), (∀ k, k ≠ ⟨i, t⟩ → b k = a k) →
        ∑' ω, (if signal i ω = t then
            (prior i ω).toReal * u i (fun j => b ⟨j, signal j ω⟩, ω) else 0) ≤
          ∑' ω, (if signal i ω = t then
            (prior i ω).toReal * u i (fun j => a ⟨j, signal j ω⟩, ω) else 0) := by
  set G := StrategicGames.BayesianGame.ofExpectedPayoff signal prior hpos u with hG
  have hexp : ∀ i (t : T i) (c : (k : Σ i, T i) → A k.1),
      StrategicGames.pmfExpectation (G.lottery i c t) (u i) =
        (∑' ω, (if signal i ω = t then
          (prior i ω).toReal * u i (fun j => c ⟨j, signal j ω⟩, ω) else 0)) /
          (G.typeProb i t).toReal := by
    intro i t c
    rw [G.pmfExpectation_lottery, ← tsum_div_const]
    refine tsum_congr fun ω => ?_
    by_cases h : signal i ω = t
    · rw [G.posterior_apply_of_eq h, ENNReal.toReal_div]
      simp only [h, ↓reduceIte]
      rw [div_mul_eq_mul_div]
      rfl
    · rw [G.posterior_apply_of_ne h]
      simp only [h, ↓reduceIte, ENNReal.toReal_zero, zero_mul, zero_div]
  have htp : ∀ i (t : T i), 0 < (G.typeProb i t).toReal := fun i t =>
    ENNReal.toReal_pos (G.typeProb_ne_zero i t) (G.typeProb_ne_top i t)
  rw [StrategicGames.BayesianGame.definition_26_1]
  refine forall_congr' fun i => forall_congr' fun t => forall_congr' fun b =>
    imp_congr Iff.rfl ?_
  change StrategicGames.pmfExpectation (G.lottery i b t) (u i) ≤
    StrategicGames.pmfExpectation (G.lottery i a t) (u i) ↔ _
  rw [hexp, hexp, div_le_div_iff_of_pos_right (htp i t)]

/-- A probability mass function given by nonnegative real weights summing to one. -/
noncomputable def emailRealPMF {X : Type*} (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : HasSum f 1) : PMF X :=
  ⟨fun x => ENNReal.ofReal (f x), by
    have h := ENNReal.ofReal_tsum_of_nonneg hf0 hf.summable
    rw [hf.tsum_eq, ENNReal.ofReal_one] at h
    rw [h]
    exact ENNReal.summable.hasSum⟩

theorem emailRealPMF_apply {X : Type*} (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf : HasSum f 1)
    (x : X) : emailRealPMF f hf0 hf x = ENNReal.ofReal (f x) :=
  rfl

theorem emailRealPMF_toReal {X : Type*} (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf : HasSum f 1)
    (x : X) : (emailRealPMF f hf0 hf x).toReal = f x :=
  ENNReal.toReal_ofReal (hf0 x)

/-- The probability of a finite event under `emailRealPMF` is the sum of the weights. -/
theorem emailRealPMF_toOuterMeasure_finset {X : Type*} (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : HasSum f 1) (s : Finset X) :
    (emailRealPMF f hf0 hf).toOuterMeasure ↑s = ENNReal.ofReal (∑ x ∈ s, f x) := by
  rw [PMF.toOuterMeasure_apply_finset, ENNReal.ofReal_sum_of_nonneg fun x _ => hf0 x]
  rfl

/-- An event containing a state of positive probability has positive probability. -/
theorem pmf_toOuterMeasure_pos_of_mem {X : Type*} (q : PMF X) {s : Set X} {x : X} (hx : x ∈ s)
    (hq : q x ≠ 0) : 0 < q.toOuterMeasure s := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  exact ⟨x, (PMF.mem_support_iff q x).mpr hq, hx⟩

/-- A sufficient condition for equilibrium with finitely many states: for every type and every
deviation, the deviation gains nothing in any state the type considers possible. -/
theorem ofExpectedPayoff_isNashEquilibrium_of_forall {ι Ω : Type*} {A T : ι → Type*} [Finite Ω]
    (signal : (i : ι) → Ω → T i) (prior : ι → PMF Ω)
    (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (u : ι → StrategicGames.Profile A × Ω → ℝ) (a : (k : Σ i, T i) → A k.1)
    (h : ∀ i (t : T i) (b : (k : Σ i, T i) → A k.1), (∀ k, k ≠ ⟨i, t⟩ → b k = a k) →
      ∀ ω, signal i ω = t →
        u i (fun j => b ⟨j, signal j ω⟩, ω) ≤ u i (fun j => a ⟨j, signal j ω⟩, ω)) :
    (StrategicGames.BayesianGame.ofExpectedPayoff signal prior hpos u).IsNashEquilibrium a := by
  classical
  have := Fintype.ofFinite Ω
  rw [ofExpectedPayoff_isNashEquilibrium_iff]
  intro i t b hb
  rw [tsum_fintype, tsum_fintype]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : signal i ω = t
  · simp only [hω, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (h i t b hb ω hω) ENNReal.toReal_nonneg
  · simp only [hω, ↓reduceIte, le_refl]

/-! ### No communication and full communication (claims 5.5 (c), (d)) -/

/-- The common prior `(1 - p, p)` on the states `a` (`false`, game `G_a`) and `b` (`true`,
game `G_b`). -/
noncomputable def twoStatePrior (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  emailRealPMF (fun ω => if ω then p else 1 - p)
    (fun ω => by cases ω <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith)
    (by
      convert hasSum_fintype (fun ω : Bool => if ω then p else 1 - p) using 1
      simp)

theorem twoStatePrior_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : Bool) :
    (twoStatePrior p hp0 hp1 ω).toReal = if ω then p else 1 - p :=
  emailRealPMF_toReal _ _ _ ω

/-- With `0 < p < 1` every cell of any information structure on `{a, b}` has positive prior
probability. -/
theorem twoState_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (info : Fin 2 → Bool → Set Bool) :
    ∀ i (t : Set.range (info i)), 0 < (twoStatePrior p hp0.le hp1.le).toOuterMeasure
      ((fun (j : Fin 2) (ω : Bool) => (⟨info j ω, ω, rfl⟩ : Set.range (info j))) i ⁻¹' {t}) := by
  rintro i ⟨S, ω, rfl⟩
  refine pmf_toOuterMeasure_pos_of_mem _ (x := ω) rfl ?_
  rw [twoStatePrior, emailRealPMF_apply, Ne, ENNReal.ofReal_eq_zero, not_le]
  cases ω <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- **Claim** (O&R, §5.5, p. 82). The Bayesian game with two states `a`, `b` (prior `(1 - p, p)`,
`G(a) = G_a`, `G(b) = G_b`) in which player `i`'s type is his information cell `info i ω`. -/
noncomputable def twoStateGame (M L p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (info : Fin 2 → Bool → Set Bool) :
    StrategicGames.BayesianGame (Fin 2) Bool (fun _ => Bool) fun i => Set.range (info i) :=
  StrategicGames.BayesianGame.ofExpectedPayoff
    (fun j ω => (⟨info j ω, ω, rfl⟩ : Set.range (info j)))
    (fun _ => twoStatePrior p hp0.le hp1.le) (fun i => twoState_pos p hp0 hp1 info i)
    (fun i x => emailOwn M L x.2 (x.1 i) (x.1 (1 - i)))

/-- The ex-ante expected payoff `(1 - p) uᵢ(a*(a), a) + p uᵢ(a*(b), b)` of player `i`. -/
noncomputable def twoStateExAnte (M L p : ℝ) (info : Fin 2 → Bool → Set Bool)
    (a : (k : Σ i, Set.range (info i)) → Bool) (i : Fin 2) : ℝ :=
  ∑ ω : Bool, (if ω then p else 1 - p) *
    emailOwn M L ω (a ⟨i, ⟨info i ω, ω, rfl⟩⟩) (a ⟨1 - i, ⟨info (1 - i) ω, ω, rfl⟩⟩)

/-- No communication: player 1's partition is `{{a}, {b}}`, player 2's is `{{a, b}}`. -/
def noCommInfo : Fin 2 → Bool → Set Bool :=
  ![fun ω => {ω}, fun _ => Set.univ]

/-- Full communication: both partitions are `{{a}, {b}}`. -/
def fullCommInfo : Fin 2 → Bool → Set Bool :=
  fun _ ω => {ω}

open Classical in
/-- The profile "choose `A` in state `a` and `B` in state `b`" (for full communication). -/
noncomputable def fullCommProfile (k : Σ i, Set.range (fullCommInfo i)) : Bool :=
  if true ∈ (k.2 : Set Bool) then true else false

/-- Equilibrium in a two-state game: no type gains by deviating, payoffs summed over the states
in the type's cell with weights `(1 - p, p)`. -/
theorem twoStateGame_isNashEquilibrium_iff (M L p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (info : Fin 2 → Bool → Set Bool) [∀ i, DecidableEq (Set.range (info i))]
    (a : (k : Σ i, Set.range (info i)) → Bool) :
    (twoStateGame M L p hp0 hp1 info).IsNashEquilibrium a ↔
      ∀ i (t : Set.range (info i)) (b : (k : Σ i, Set.range (info i)) → Bool),
        (∀ k, k ≠ ⟨i, t⟩ → b k = a k) →
        ∑ ω : Bool, (if (⟨info i ω, ω, rfl⟩ : Set.range (info i)) = t then
            (if ω then p else 1 - p) *
              emailOwn M L ω (b ⟨i, ⟨info i ω, ω, rfl⟩⟩) (b ⟨1 - i, ⟨info (1 - i) ω, ω, rfl⟩⟩)
            else 0) ≤
          ∑ ω : Bool, (if (⟨info i ω, ω, rfl⟩ : Set.range (info i)) = t then
            (if ω then p else 1 - p) *
              emailOwn M L ω (a ⟨i, ⟨info i ω, ω, rfl⟩⟩) (a ⟨1 - i, ⟨info (1 - i) ω, ω, rfl⟩⟩)
            else 0) := by
  unfold twoStateGame
  rw [ofExpectedPayoff_isNashEquilibrium_iff]
  simp only [tsum_fintype, twoStatePrior_toReal]

/-- The type `{a}` of player 1 without communication. -/
def noCommA : Set.range (noCommInfo 0) := ⟨{false}, false, rfl⟩

/-- The type `{b}` of player 1 without communication. -/
def noCommB : Set.range (noCommInfo 0) := ⟨{true}, true, rfl⟩

/-- The single type `{a, b}` of player 2 without communication. -/
def noCommU : Set.range (noCommInfo 1) := ⟨Set.univ, false, rfl⟩

theorem noComm_types (k : Σ i, Set.range (noCommInfo i)) :
    k = ⟨0, noCommA⟩ ∨ k = ⟨0, noCommB⟩ ∨ k = ⟨1, noCommU⟩ := by
  obtain ⟨i, S, ω, rfl⟩ := k
  fin_cases i <;> cases ω
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)

theorem noCommB_ne_A : noCommB ≠ noCommA := by
  intro h
  have h1 := congrArg (fun t : Set.range (noCommInfo 0) => true ∈ (t : Set Bool)) h
  simp [noCommA, noCommB] at h1

theorem noComm_sum_A (M L p : ℝ) (b : (k : Σ i, Set.range (noCommInfo i)) → Bool) :
    ∑ ω : Bool, (if (⟨noCommInfo 0 ω, ω, rfl⟩ : Set.range (noCommInfo 0)) = noCommA then
        (if ω then p else 1 - p) * emailOwn M L ω (b ⟨0, ⟨noCommInfo 0 ω, ω, rfl⟩⟩)
          (b ⟨1 - 0, ⟨noCommInfo (1 - 0) ω, ω, rfl⟩⟩) else 0) =
      (1 - p) * emailOwn M L false (b ⟨0, noCommA⟩) (b ⟨1, noCommU⟩) := by
  have h1 : (⟨noCommInfo 0 true, true, rfl⟩ : Set.range (noCommInfo 0)) ≠ noCommA :=
    noCommB_ne_A
  have h2 : (⟨noCommInfo 0 false, false, rfl⟩ : Set.range (noCommInfo 0)) = noCommA := rfl
  rw [Fintype.sum_bool]
  simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, zero_add]
  rfl

theorem noComm_sum_B (M L p : ℝ) (b : (k : Σ i, Set.range (noCommInfo i)) → Bool) :
    ∑ ω : Bool, (if (⟨noCommInfo 0 ω, ω, rfl⟩ : Set.range (noCommInfo 0)) = noCommB then
        (if ω then p else 1 - p) * emailOwn M L ω (b ⟨0, ⟨noCommInfo 0 ω, ω, rfl⟩⟩)
          (b ⟨1 - 0, ⟨noCommInfo (1 - 0) ω, ω, rfl⟩⟩) else 0) =
      p * emailOwn M L true (b ⟨0, noCommB⟩) (b ⟨1, noCommU⟩) := by
  have h1 : (⟨noCommInfo 0 true, true, rfl⟩ : Set.range (noCommInfo 0)) = noCommB := rfl
  have h2 : (⟨noCommInfo 0 false, false, rfl⟩ : Set.range (noCommInfo 0)) ≠ noCommB :=
    fun h => noCommB_ne_A h.symm
  rw [Fintype.sum_bool]
  simp only [h1, h2, ↓reduceIte, add_zero]
  rfl

theorem noComm_sum_U (M L p : ℝ) (b : (k : Σ i, Set.range (noCommInfo i)) → Bool) :
    ∑ ω : Bool, (if (⟨noCommInfo 1 ω, ω, rfl⟩ : Set.range (noCommInfo 1)) = noCommU then
        (if ω then p else 1 - p) * emailOwn M L ω (b ⟨1, ⟨noCommInfo 1 ω, ω, rfl⟩⟩)
          (b ⟨1 - 1, ⟨noCommInfo (1 - 1) ω, ω, rfl⟩⟩) else 0) =
      p * emailOwn M L true (b ⟨1, noCommU⟩) (b ⟨0, noCommB⟩) +
        (1 - p) * emailOwn M L false (b ⟨1, noCommU⟩) (b ⟨0, noCommA⟩) := by
  have h1 : (⟨noCommInfo 1 true, true, rfl⟩ : Set.range (noCommInfo 1)) = noCommU := rfl
  have h2 : (⟨noCommInfo 1 false, false, rfl⟩ : Set.range (noCommInfo 1)) = noCommU := rfl
  rw [Fintype.sum_bool]
  simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
  rfl

theorem fin2_sigma_ne {T : Fin 2 → Type*} (i : Fin 2) (s : T (1 - i)) (t : T i) :
    (⟨1 - i, s⟩ : Σ j, T j) ≠ ⟨i, t⟩ := fun h =>
  (by fin_cases i <;> decide : (1 - i : Fin 2) ≠ i) (congrArg Sigma.fst h)

/-- **Claim** (O&R, §5.5, p. 82). Without communication (player 1's partition `{{a}, {b}}`,
player 2's `{{a, b}}`), with `0 < p < 1/2` and `L > M > 1`, the Bayesian game has a unique
Nash equilibrium, in which both players always choose `A`; each player's expected payoff is
`(1 - p)M`. -/
theorem claim_5_5_c {M L p : ℝ} (hM : 1 < M) (hML : M < L) (hp0 : 0 < p) (hp : p < 1 / 2) :
    (∀ a, (twoStateGame M L p hp0 (by linarith) noCommInfo).IsNashEquilibrium a ↔
      ∀ k, a k = false) ∧
    ∀ i, twoStateExAnte M L p noCommInfo (fun _ => false) i = (1 - p) * M := by
  classical
  have h1p : 0 < 1 - p := by linarith
  refine ⟨fun a => ⟨fun h => ?_, fun h => ?_⟩, fun i => ?_⟩
  · have hNE := (twoStateGame_isNashEquilibrium_iff _ _ _ _ _ _ a).mp h
    have dev : ∀ (k : Σ i, Set.range (noCommInfo i)) (x : Bool),
        ∀ k', k' ≠ k → Function.update a k x k' = a k' :=
      fun k x k' hk' => Function.update_of_ne hk' _ _
    have hUA : (⟨1, noCommU⟩ : Σ i, Set.range (noCommInfo i)) ≠ ⟨0, noCommA⟩ :=
      fin2_sigma_ne 0 _ _
    have hUB : (⟨1, noCommU⟩ : Σ i, Set.range (noCommInfo i)) ≠ ⟨0, noCommB⟩ :=
      fin2_sigma_ne 0 _ _
    have hAU : (⟨0, noCommA⟩ : Σ i, Set.range (noCommInfo i)) ≠ ⟨1, noCommU⟩ :=
      fin2_sigma_ne 1 _ _
    have hBU : (⟨0, noCommB⟩ : Σ i, Set.range (noCommInfo i)) ≠ ⟨1, noCommU⟩ :=
      fin2_sigma_ne 1 _ _
    have hA : a ⟨0, noCommA⟩ = false := by
      have e := hNE 0 noCommA _ (dev ⟨0, noCommA⟩ false)
      rw [noComm_sum_A, noComm_sum_A, Function.update_self,
        Function.update_of_ne hUA] at e
      cases hx : a ⟨0, noCommA⟩
      · rfl
      · rw [hx] at e
        generalize a ⟨1, noCommU⟩ = y at e
        cases y <;> simp only [emailOwn] at e <;> nlinarith
    have hU : a ⟨1, noCommU⟩ = false := by
      have e := hNE 1 noCommU _ (dev ⟨1, noCommU⟩ false)
      rw [noComm_sum_U, noComm_sum_U, Function.update_self, Function.update_of_ne hAU,
        Function.update_of_ne hBU, hA] at e
      cases hx : a ⟨1, noCommU⟩
      · rfl
      · rw [hx] at e
        generalize a ⟨0, noCommB⟩ = y at e
        cases y <;> simp only [emailOwn] at e <;> nlinarith
    have hB : a ⟨0, noCommB⟩ = false := by
      have e := hNE 0 noCommB _ (dev ⟨0, noCommB⟩ false)
      rw [noComm_sum_B, noComm_sum_B, Function.update_self,
        Function.update_of_ne hUB, hU] at e
      cases hx : a ⟨0, noCommB⟩
      · rfl
      · rw [hx] at e
        simp only [emailOwn] at e
        nlinarith
    intro k
    rcases noComm_types k with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hU
  · have ha : a = fun _ => false := funext h
    subst ha
    unfold twoStateGame
    apply ofExpectedPayoff_isNashEquilibrium_of_forall
    intro i t b hb ω _
    dsimp only
    rw [hb ⟨1 - i, _⟩ (fin2_sigma_ne (T := fun j => Set.range (noCommInfo j)) i _ t)]
    cases ω <;> cases b ⟨i, ⟨noCommInfo i _, _, rfl⟩⟩ <;> simp only [emailOwn] <;> linarith
  · simp only [twoStateExAnte, Fintype.sum_bool, emailOwn, ↓reduceIte, Bool.false_eq_true]
    ring

theorem fullCommProfile_apply (j : Fin 2) (ω : Bool) :
    fullCommProfile ⟨j, ⟨fullCommInfo j ω, ω, rfl⟩⟩ = ω := by
  cases ω <;> simp [fullCommProfile, fullCommInfo]

/-- **Claim** (O&R, §5.5, p. 82). With full communication (both partitions `{{a}, {b}}`) the
profile in which each player chooses `A` in state `a` and `B` in state `b` is a Nash
equilibrium, and each player's expected payoff is `M`. -/
theorem claim_5_5_d {M L p : ℝ} (hM : 1 < M) (hML : M < L) (hp0 : 0 < p) (hp1 : p < 1) :
    (twoStateGame M L p hp0 hp1 fullCommInfo).IsNashEquilibrium fullCommProfile ∧
    ∀ i, twoStateExAnte M L p fullCommInfo fullCommProfile i = M := by
  refine ⟨?_, fun i => ?_⟩
  · unfold twoStateGame
    apply ofExpectedPayoff_isNashEquilibrium_of_forall
    intro i t b hb ω _
    dsimp only
    rw [hb ⟨1 - i, _⟩ (fin2_sigma_ne (T := fun j => Set.range (fullCommInfo j)) i _ t),
      fullCommProfile_apply, fullCommProfile_apply]
    cases ω <;> cases b ⟨i, ⟨fullCommInfo i _, _, rfl⟩⟩ <;> simp only [emailOwn] <;> linarith
  · simp only [twoStateExAnte, Fintype.sum_bool, fullCommProfile_apply, emailOwn, ↓reduceIte,
      Bool.false_eq_true]
    ring

/-! ### The electronic mail game: states, signals and the prior -/

/-- **Claim** (O&R, §5.5, p. 83). The signal functions `τᵢ(Q₁, Q₂) = Qᵢ`, with the state
`(Q₁, Q₂)` indexed by `n = Q₁ + Q₂`: `τ₁(n) = ⌈n/2⌉`, `τ₂(n) = ⌊n/2⌋`. -/
def emailSignal (i : Fin 2) (n : ℕ) : ℕ :=
  if i = 0 then (n + 1) / 2 else n / 2

@[simp]
theorem emailSignal_zero (n : ℕ) : emailSignal 0 n = (n + 1) / 2 := by
  simp [emailSignal]

@[simp]
theorem emailSignal_one (n : ℕ) : emailSignal 1 n = n / 2 := by
  simp [emailSignal]

/-- The state `(Q₁, Q₂)` with index `n`: `(⌈n/2⌉, ⌊n/2⌋)`. -/
def emailState (n : ℕ) : ℕ × ℕ :=
  (emailSignal 0 n, emailSignal 1 n)

/-- **Claim** (O&R, §5.5, p. 82). The set of states `Ω = {(Q₁, Q₂) : Q₁ = Q₂ or Q₁ = Q₂ + 1}`. -/
def emailOmega : Set (ℕ × ℕ) :=
  {x | x.1 = x.2 ∨ x.1 = x.2 + 1}

/-- The indexing `n ↦ emailState n` is a bijection from `ℕ` onto `Ω`, with inverse
`(Q₁, Q₂) ↦ Q₁ + Q₂`; in it the signals are the coordinates. -/
theorem emailState_bijective :
    Function.Injective emailState ∧ Set.range emailState = emailOmega ∧
      (∀ n, (emailState n).1 + (emailState n).2 = n) ∧
      ∀ n, (emailState n).1 = emailSignal 0 n ∧ (emailState n).2 = emailSignal 1 n := by
  refine ⟨fun n m h => ?_, ?_, fun n => ?_, fun n => ⟨rfl, rfl⟩⟩
  · simp only [emailState, emailSignal_zero, emailSignal_one, Prod.mk.injEq] at h
    omega
  · ext x
    constructor
    · rintro ⟨n, rfl⟩
      simp only [emailOmega, emailState, emailSignal_zero, emailSignal_one, Set.mem_ofPred_eq]
      omega
    · intro hx
      refine ⟨x.1 + x.2, Prod.ext ?_ ?_⟩ <;>
        simp only [emailOmega, Set.mem_ofPred_eq] at hx <;>
        simp only [emailState, emailSignal_zero, emailSignal_one] <;> omega
  · simp only [emailState, emailSignal_zero, emailSignal_one]
    omega

theorem emailState_even (q : ℕ) : emailState (2 * q) = (q, q) := by
  simp only [emailState, emailSignal_zero, emailSignal_one, Prod.mk.injEq]
  omega

theorem emailState_odd (q : ℕ) : emailState (2 * q + 1) = (q + 1, q) := by
  simp only [emailState, emailSignal_zero, emailSignal_one, Prod.mk.injEq]
  omega

theorem emailState_even_succ (q : ℕ) : emailState (2 * q + 2) = (q + 1, q + 1) := by
  simp only [emailState, emailSignal_zero, emailSignal_one, Prod.mk.injEq]
  omega

/-- The game played in the state with index `n`: `G(0, 0) = G_a` (`false`), otherwise `G_b`. -/
def emailGameIndex (n : ℕ) : Bool :=
  decide (n ≠ 0)

@[simp]
theorem emailGameIndex_zero : emailGameIndex 0 = false :=
  rfl

theorem emailGameIndex_of_ne {n : ℕ} (h : n ≠ 0) : emailGameIndex n = true :=
  decide_eq_true h

/-- **Claim** (O&R, §5.5, p. 83). The common prior on states, as real weights:
`p(0, 0) = 1 - p` and `p(n) = pε(1 - ε)^{n-1}` for `n ≥ 1`. -/
noncomputable def emailPriorR (p ε : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 - p else p * ε * (1 - ε) ^ (n - 1)

theorem emailPriorR_of_ne (p ε : ℝ) {n : ℕ} (h : n ≠ 0) :
    emailPriorR p ε n = p * ε * (1 - ε) ^ (n - 1) := by
  simp only [emailPriorR, h, ↓reduceIte]

/-- **Claim** (O&R, §5.5, p. 83). The prior as printed: `p(0, 0) = 1 - p`,
`p(q + 1, q) = pε(1 - ε)^{2q}` and `p(q + 1, q + 1) = pε(1 - ε)^{2q+1}`. -/
theorem emailPriorR_book (p ε : ℝ) (q : ℕ) :
    emailState 0 = (0, 0) ∧ emailPriorR p ε 0 = 1 - p ∧
    emailState (2 * q + 1) = (q + 1, q) ∧
      emailPriorR p ε (2 * q + 1) = p * ε * (1 - ε) ^ (2 * q) ∧
    emailState (2 * q + 2) = (q + 1, q + 1) ∧
      emailPriorR p ε (2 * q + 2) = p * ε * (1 - ε) ^ (2 * q + 1) := by
  refine ⟨rfl, rfl, emailState_odd q, ?_, emailState_even_succ q, ?_⟩
  · rw [emailPriorR_of_ne p ε (by omega), show 2 * q + 1 - 1 = 2 * q by omega]
  · rw [emailPriorR_of_ne p ε (by omega), show 2 * q + 2 - 1 = 2 * q + 1 by omega]

theorem emailPriorR_nonneg {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (n : ℕ) : 0 ≤ emailPriorR p ε n := by
  unfold emailPriorR
  split_ifs
  · linarith
  · exact mul_nonneg (mul_nonneg hp0 hε0) (pow_nonneg (by linarith) _)

/-- **Claim** (O&R, §5.5, p. 83). For `0 < ε ≤ 1` the prior sums to one:
`(1 - p) + Σₙ pε(1 - ε)ⁿ = 1`. -/
theorem emailPriorR_hasSum (p : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    HasSum (emailPriorR p ε) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  have hg := (hasSum_geometric_of_lt_one (r := 1 - ε) (by linarith) (by linarith)).mul_left
    (p * ε)
  convert hg using 1
  · funext n
    rw [emailPriorR_of_ne p ε (by omega), Nat.add_sub_cancel]
  · simp only [Finset.range_one, Finset.sum_singleton, emailPriorR, ↓reduceIte, sub_sub_cancel]
    field_simp

/-- Without losses (`ε = 0`) the weights sum to `1 - p`: the prior is a probability only if
`ε > 0` or `p = 0`. -/
theorem emailPriorR_hasSum_eps_zero (p : ℝ) : HasSum (emailPriorR p 0) (1 - p) := by
  have h : HasSum (emailPriorR p 0) (emailPriorR p 0 0) := hasSum_single 0 fun n hn => by
    rw [emailPriorR_of_ne p 0 hn, mul_zero, zero_mul]
  exact h

/-- The common prior of the electronic mail game, for `0 ≤ p ≤ 1` and `0 < ε ≤ 1`. -/
noncomputable def emailPriorPMF (p ε : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : PMF ℕ :=
  emailRealPMF (emailPriorR p ε) (emailPriorR_nonneg hp0 hp1 hε0.le hε1)
    (emailPriorR_hasSum p hε0 hε1)

/-- The cell `τᵢ⁻¹(t)` of player `i`'s type `t`, as a finite set of state indices. -/
def emailCell (i : Fin 2) (t : ℕ) : Finset ℕ :=
  (Finset.range (2 * t + 2)).filter fun n => emailSignal i n = t

theorem emailSignal_eq_iff_mem (i : Fin 2) (t n : ℕ) :
    emailSignal i n = t ↔ n ∈ emailCell i t := by
  simp only [emailCell, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, emailSignal_zero, emailSignal_one] at h <;>
    omega

theorem emailSignal_preimage (i : Fin 2) (t : ℕ) :
    emailSignal i ⁻¹' {t} = ↑(emailCell i t) := by
  ext n
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, emailSignal_eq_iff_mem]

theorem emailCell_zero_zero : emailCell 0 0 = {0} := by
  ext n
  rw [← emailSignal_eq_iff_mem, emailSignal_zero, Finset.mem_singleton]
  omega

theorem emailCell_zero_succ (q : ℕ) : emailCell 0 (q + 1) = {2 * q + 1, 2 * q + 2} := by
  ext n
  rw [← emailSignal_eq_iff_mem, emailSignal_zero, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem emailCell_one (q : ℕ) : emailCell 1 q = {2 * q, 2 * q + 1} := by
  ext n
  rw [← emailSignal_eq_iff_mem, emailSignal_one, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- A sum over the states in which player `i` receives the signal `t` is a sum over the cell. -/
theorem email_tsum_ite_eq (i : Fin 2) (t : ℕ) (f : ℕ → ℝ) :
    ∑' n, (if emailSignal i n = t then f n else 0) = ∑ n ∈ emailCell i t, f n := by
  rw [tsum_eq_sum (s := emailCell i t) fun n hn => ?_]
  · refine Finset.sum_congr rfl fun n hn => ?_
    simp only [(emailSignal_eq_iff_mem i t n).mpr hn, ↓reduceIte]
  · have h : ¬emailSignal i n = t := fun h => hn ((emailSignal_eq_iff_mem i t n).mp h)
    simp only [h, ↓reduceIte]

/-- **Claim** (O&R, §5.5, p. 83; Definition 25.1). For `0 ≤ p < 1` and `0 < ε ≤ 1` the prior
is a probability distribution, and every type of both players has positive prior probability
(as Definition 25.1 requires) iff `0 < p` and `ε < 1` (unstated in the book). -/
theorem claim_5_5_k {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    HasSum (emailPriorR p ε) 1 ∧
    ((∀ i t, 0 < (emailPriorPMF p ε hp0 hp1.le hε0 hε1).toOuterMeasure
        (emailSignal i ⁻¹' {t})) ↔ 0 < p ∧ ε < 1) := by
  refine ⟨emailPriorR_hasSum p hε0 hε1, ?_⟩
  simp only [emailSignal_preimage, emailPriorPMF, emailRealPMF_toOuterMeasure_finset,
    ENNReal.ofReal_pos]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hp
      have hp' : p = 0 := by linarith
      have h1 := h 0 1
      rw [emailCell_zero_succ, Finset.sum_pair (by omega), emailPriorR_of_ne _ _ (by omega),
        emailPriorR_of_ne _ _ (by omega), hp'] at h1
      simp at h1
    · by_contra hε
      have hε' : ε = 1 := by linarith
      have h1 := h 0 2
      rw [emailCell_zero_succ, Finset.sum_pair (by omega), emailPriorR_of_ne _ _ (by omega),
        emailPriorR_of_ne _ _ (by omega), hε'] at h1
      simp at h1
  · rintro ⟨hp, hε⟩ i t
    have hpos : ∀ n, 0 < emailPriorR p ε n := by
      intro n
      unfold emailPriorR
      split_ifs
      · linarith
      · exact mul_pos (mul_pos hp hε0) (pow_pos (by linarith) _)
    refine Finset.sum_pos (fun n _ => hpos n) ⟨2 * t, ?_⟩
    rw [← emailSignal_eq_iff_mem]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, emailSignal_zero, emailSignal_one] <;>
      omega

/-- **Claim** (O&R, §5.5, p. 83), as printed: the stated conditions `p < 1/2` and `ε > 0` (with
`0 ≤ p`, `ε ≤ 1` so that the weights form a prior) do not give every type positive probability,
as Definition 25.1 requires: with `p = 0` player 1's type `1` has probability zero. -/
theorem claim_5_5_k_printed_false :
    ∃ (p ε : ℝ) (hp0 : 0 ≤ p) (hp : p < 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1),
      ∃ i t, (emailPriorPMF p ε hp0 (by linarith) hε0 hε1).toOuterMeasure
        (emailSignal i ⁻¹' {t}) = 0 := by
  refine ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
  by_contra h
  push Not at h
  have := (claim_5_5_k (p := 0) (ε := 1 / 2) le_rfl (by norm_num) (by norm_num)
    (by norm_num)).2.mp fun i t => pos_iff_ne_zero.mpr (h i t)
  exact lt_irrefl 0 this.1

/-- The electronic mail game has infinitely many states, so it is a Bayesian game only in OR1's
general sense (`BayesianGame`, no finiteness), not in the printed finite Definition 25.1. -/
theorem email_not_isBayesianGameData (prior : Fin 2 → PMF ℕ)
    (pref : Fin 2 → PMF (StrategicGames.Profile (fun _ : Fin 2 => Bool) × ℕ) →
      PMF (StrategicGames.Profile (fun _ : Fin 2 => Bool) × ℕ) → Prop) :
    ¬StrategicGames.IsBayesianGameData (Fin 2) ℕ (fun _ => Bool) (fun _ => ℕ) emailSignal prior
      pref := fun h =>
  have : Finite ℕ := h.2.1
  not_finite ℕ

/-! ### The electronic mail game as a Bayesian game -/

/-- The parameters of the electronic mail game: `0 < p < 1/2` (Figure 81.1 states only
`p < 1/2`), `0 < ε < 1` (the book states `ε > 0`), and `L > M > 1`. -/
structure EmailParams where
  /-- The probability `p` of the game `G_b`. -/
  p : ℝ
  /-- The probability `ε` that a message is lost. -/
  ε : ℝ
  /-- The payoff `M`. -/
  M : ℝ
  /-- The loss `L`. -/
  L : ℝ
  p_pos : 0 < p
  p_lt : p < 1 / 2
  ε_pos : 0 < ε
  ε_lt : ε < 1
  one_lt_M : 1 < M
  M_lt_L : M < L

/-- A concrete instance: `p = 1/4`, `ε = 1/10`, `M = 2`, `L = 3`. -/
noncomputable def emailParamsExample : EmailParams :=
  ⟨1 / 4, 1 / 10, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

namespace EmailParams

variable (P : EmailParams)

/-- The common prior of the electronic mail game. -/
noncomputable def prior : PMF ℕ :=
  emailPriorPMF P.p P.ε P.p_pos.le (by linarith [P.p_lt]) P.ε_pos P.ε_lt.le

theorem prior_toReal (n : ℕ) : (P.prior n).toReal = emailPriorR P.p P.ε n :=
  ENNReal.toReal_ofReal (emailPriorR_nonneg P.p_pos.le (by linarith [P.p_lt]) P.ε_pos.le
    P.ε_lt.le n)

theorem priorR_pos (n : ℕ) : 0 < emailPriorR P.p P.ε n := by
  unfold emailPriorR
  split_ifs
  · linarith [P.p_lt]
  · exact mul_pos (mul_pos P.p_pos P.ε_pos) (pow_pos (by linarith [P.ε_lt]) _)

/-- Every type has positive prior probability (Definition 25.1). -/
theorem prior_pos (i : Fin 2) (t : ℕ) : 0 < P.prior.toOuterMeasure (emailSignal i ⁻¹' {t}) :=
  ((claim_5_5_k P.p_pos.le (by linarith [P.p_lt]) P.ε_pos P.ε_lt.le).2.mpr
    ⟨P.p_pos, P.ε_lt⟩) i t

end EmailParams

/-- **Claim** (O&R, §5.5, p. 83). The *electronic mail game*: states `ℕ` (the state `n` is
`emailState n = (Q₁, Q₂)`), types `ℕ` (the number on the screen), signals `τᵢ(Q₁, Q₂) = Qᵢ`,
the common prior `p(0, 0) = 1 - p`, `p(n) = pε(1 - ε)^{n-1}`, and in each state the payoffs of
the game `G(Q₁, Q₂)`, compared by expected payoff. -/
noncomputable def emailGame (P : EmailParams) :
    StrategicGames.BayesianGame (Fin 2) ℕ (fun _ => Bool) fun _ => ℕ :=
  StrategicGames.BayesianGame.ofExpectedPayoff emailSignal (fun _ => P.prior) P.prior_pos
    fun i x => emailOwn P.M P.L (emailGameIndex x.2) (x.1 i) (x.1 (1 - i))

/-- The unnormalised expected payoff of type `(i, t)` under the profile `b`:
`Σ_{n : τᵢ(n) = t} p(n) uᵢ(b(τ(n)), n)`. -/
noncomputable def emailS (P : EmailParams) (i : Fin 2) (t : ℕ)
    (b : (k : Σ _ : Fin 2, ℕ) → Bool) : ℝ :=
  ∑' n, (if emailSignal i n = t then emailPriorR P.p P.ε n *
    emailOwn P.M P.L (emailGameIndex n) (b ⟨i, emailSignal i n⟩)
      (b ⟨1 - i, emailSignal (1 - i) n⟩) else 0)

/-- Equilibrium of the electronic mail game: no type gains by a deviation, gains measured by
the unnormalised expected payoff `emailS`. -/
theorem emailGame_isNashEquilibrium_iff (P : EmailParams) (a : (k : Σ _ : Fin 2, ℕ) → Bool) :
    (emailGame P).IsNashEquilibrium a ↔
      ∀ i t (b : (k : Σ _ : Fin 2, ℕ) → Bool), (∀ k, k ≠ ⟨i, t⟩ → b k = a k) →
        emailS P i t b ≤ emailS P i t a := by
  unfold emailGame
  rw [ofExpectedPayoff_isNashEquilibrium_iff]
  simp only [EmailParams.prior_toReal]
  rfl

theorem emailS_zero_zero (P : EmailParams) (b : (k : Σ _ : Fin 2, ℕ) → Bool) :
    emailS P 0 0 b = (1 - P.p) * emailOwn P.M P.L false (b ⟨0, 0⟩) (b ⟨1, 0⟩) := by
  rw [emailS, email_tsum_ite_eq, emailCell_zero_zero, Finset.sum_singleton]
  rfl

theorem emailS_zero_succ (P : EmailParams) (q : ℕ) (b : (k : Σ _ : Fin 2, ℕ) → Bool) :
    emailS P 0 (q + 1) b =
      P.p * P.ε * (1 - P.ε) ^ (2 * q) *
          emailOwn P.M P.L true (b ⟨0, q + 1⟩) (b ⟨1, q⟩) +
        P.p * P.ε * (1 - P.ε) ^ (2 * q + 1) *
          emailOwn P.M P.L true (b ⟨0, q + 1⟩) (b ⟨1, q + 1⟩) := by
  rw [emailS, email_tsum_ite_eq, emailCell_zero_succ, Finset.sum_pair (by omega),
    (emailPriorR_book P.p P.ε q).2.2.2.1, (emailPriorR_book P.p P.ε q).2.2.2.2.2,
    emailGameIndex_of_ne (by omega), emailGameIndex_of_ne (by omega)]
  have h1 : emailSignal 0 (2 * q + 1) = q + 1 := by simp only [emailSignal_zero]; omega
  have h2 : emailSignal (1 - 0) (2 * q + 1) = q := by
    simp only [sub_zero, emailSignal_one]; omega
  have h3 : emailSignal 0 (2 * q + 2) = q + 1 := by simp only [emailSignal_zero]; omega
  have h4 : emailSignal (1 - 0) (2 * q + 2) = q + 1 := by
    simp only [sub_zero, emailSignal_one]; omega
  rw [h1, h2, h3, h4]
  rfl

theorem emailS_one_zero (P : EmailParams) (b : (k : Σ _ : Fin 2, ℕ) → Bool) :
    emailS P 1 0 b = (1 - P.p) * emailOwn P.M P.L false (b ⟨1, 0⟩) (b ⟨0, 0⟩) +
      P.p * P.ε * emailOwn P.M P.L true (b ⟨1, 0⟩) (b ⟨0, 1⟩) := by
  rw [emailS, email_tsum_ite_eq, emailCell_one, Finset.sum_pair (by omega)]
  have h1 : emailPriorR P.p P.ε (2 * 0 + 1) = P.p * P.ε := by
    rw [emailPriorR_of_ne _ _ (by omega)]
    simp
  have h2 : emailGameIndex (2 * 0 + 1) = true := emailGameIndex_of_ne (by omega)
  rw [h1, h2]
  rfl

theorem emailS_one_succ (P : EmailParams) (q : ℕ) (b : (k : Σ _ : Fin 2, ℕ) → Bool) :
    emailS P 1 (q + 1) b =
      P.p * P.ε * (1 - P.ε) ^ (2 * q + 1) *
          emailOwn P.M P.L true (b ⟨1, q + 1⟩) (b ⟨0, q + 1⟩) +
        P.p * P.ε * (1 - P.ε) ^ (2 * q + 2) *
          emailOwn P.M P.L true (b ⟨1, q + 1⟩) (b ⟨0, q + 2⟩) := by
  rw [emailS, email_tsum_ite_eq, emailCell_one, Finset.sum_pair (by omega),
    emailGameIndex_of_ne (by omega), emailGameIndex_of_ne (by omega),
    emailPriorR_of_ne _ _ (by omega), emailPriorR_of_ne _ _ (by omega)]
  have h1 : emailSignal 1 (2 * (q + 1)) = q + 1 := by simp only [emailSignal_one]; omega
  have h2 : emailSignal (1 - 1) (2 * (q + 1)) = q + 1 := by
    simp only [sub_self, emailSignal_zero]; omega
  have h3 : emailSignal 1 (2 * (q + 1) + 1) = q + 1 := by simp only [emailSignal_one]; omega
  have h4 : emailSignal (1 - 1) (2 * (q + 1) + 1) = q + 2 := by
    simp only [sub_self, emailSignal_zero]; omega
  have h5 : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
  have h6 : 2 * (q + 1) + 1 - 1 = 2 * q + 2 := by omega
  rw [h1, h2, h3, h4, h5, h6]
  rfl

/-! ### Proposition 83.1 -/

/-- The key step of the proof of Proposition 83.1 (O&R, p. 84): a type of either player with
signal `q ≥ 1` (game `G_b`) puts weight `c` on the state in which the partner chooses `A` and
`c(1 - ε)` on the other; then `B` is strictly worse than `A`, whatever the partner does in the
other state. -/
theorem email_key_step {M L c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hM : 1 < M)
    (hML : M < L) (y : Bool) :
    c * emailOwn M L true true false + c * (1 - ε) * emailOwn M L true true y <
      c * emailOwn M L true false false + c * (1 - ε) * emailOwn M L true false y := by
  have hc1 : 0 < c * (1 - ε) := mul_pos hc (by linarith)
  have h1 : (1 - ε) * (M - 1) < L := by nlinarith [mul_pos hε0 (sub_pos.2 hM)]
  have h2 := mul_lt_mul_of_pos_left h1 hc
  have key : c * (1 - ε) * M < c * L + c * (1 - ε) := by nlinarith
  cases y <;> simp only [emailOwn] <;> nlinarith

/-- The base step for player 2 (O&R, p. 83): with no message, player 2 puts weight `1 - p` on
`(0, 0)` (where player 1 chooses `A`) and `pε` on `(1, 0)`; since `p < 1/2`, `B` is strictly
worse than `A`: `(1 - p)(M + L) > pεM`. -/
theorem email_base_step {M L p ε : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hM : 1 < M) (hML : M < L) (y : Bool) :
    (1 - p) * emailOwn M L false true false + p * ε * emailOwn M L true true y <
      (1 - p) * emailOwn M L false false false + p * ε * emailOwn M L true false y := by
  have hpe : 0 < p * ε := mul_pos hp0 hε0
  have hpe1 : p * ε < 1 - p := by nlinarith
  have k1 : p * ε * M < (1 - p) * M := by nlinarith
  have k2 : 0 < (1 - p) * L := mul_pos (by linarith) (by linarith)
  cases y <;> simp only [emailOwn] <;> nlinarith

/-- The weights `pε(1 - ε)^k` are positive. -/
theorem EmailParams.weight_pos (P : EmailParams) (k : ℕ) : 0 < P.p * P.ε * (1 - P.ε) ^ k :=
  mul_pos (mul_pos P.p_pos P.ε_pos) (pow_pos (by linarith [P.ε_lt]) _)

theorem email_sigma_ne {i j : Fin 2} (h : i ≠ j) (s t : ℕ) :
    (⟨i, s⟩ : Σ _ : Fin 2, ℕ) ≠ ⟨j, t⟩ :=
  fun e => h (congrArg Sigma.fst e)

/-- **Proposition 83.1** (O&R, p. 83), uniqueness: in every Nash equilibrium of the electronic
mail game both players choose `A` after every signal. The proof is the book's induction (here on
the signal `q`: first player 1 with `q`, using player 2 with `q - 1`, then player 2 with `q`). -/
theorem proposition_83_1_unique (P : EmailParams) (a : (k : Σ _ : Fin 2, ℕ) → Bool)
    (h : (emailGame P).IsNashEquilibrium a) : ∀ k, a k = false := by
  classical
  have hNE := (emailGame_isNashEquilibrium_iff P a).mp h
  have dev : ∀ (k : Σ _ : Fin 2, ℕ) (x : Bool), ∀ k', k' ≠ k → Function.update a k x k' = a k' :=
    fun k x k' hk' => Function.update_of_ne hk' _ _
  have hM := P.one_lt_M
  have hML := P.M_lt_L
  have h00 : a ⟨0, 0⟩ = false := by
    have e := hNE 0 0 _ (dev ⟨0, 0⟩ false)
    rw [emailS_zero_zero, emailS_zero_zero, Function.update_self,
      Function.update_of_ne (email_sigma_ne (by decide) 0 0)] at e
    cases hx : a ⟨0, 0⟩
    · rfl
    · rw [hx] at e
      have h1p : 0 < 1 - P.p := by linarith [P.p_lt]
      generalize a ⟨1, 0⟩ = y at e
      cases y <;> simp only [emailOwn] at e <;> nlinarith
  have h10 : a ⟨1, 0⟩ = false := by
    have e := hNE 1 0 _ (dev ⟨1, 0⟩ false)
    rw [emailS_one_zero, emailS_one_zero, Function.update_self,
      Function.update_of_ne (email_sigma_ne (by decide) 0 0),
      Function.update_of_ne (email_sigma_ne (by decide) 1 0), h00] at e
    cases hx : a ⟨1, 0⟩
    · rfl
    · rw [hx] at e
      exact absurd e (not_le.mpr (email_base_step P.p_pos P.p_lt P.ε_pos P.ε_lt hM hML _))
  have step : ∀ q, a ⟨0, q⟩ = false ∧ a ⟨1, q⟩ = false := by
    intro q
    induction q with
    | zero => exact ⟨h00, h10⟩
    | succ q ih =>
      have h0 : a ⟨0, q + 1⟩ = false := by
        have e := hNE 0 (q + 1) _ (dev ⟨0, q + 1⟩ false)
        rw [emailS_zero_succ, emailS_zero_succ, Function.update_self,
          Function.update_of_ne (email_sigma_ne (by decide) q (q + 1)),
          Function.update_of_ne (email_sigma_ne (by decide) (q + 1) (q + 1)), ih.2,
          pow_succ, ← mul_assoc] at e
        cases hx : a ⟨0, q + 1⟩
        · rfl
        · rw [hx] at e
          exact absurd e (not_le.mpr (email_key_step (P.weight_pos (2 * q)) P.ε_pos P.ε_lt
            hM hML _))
      refine ⟨h0, ?_⟩
      have e := hNE 1 (q + 1) _ (dev ⟨1, q + 1⟩ false)
      rw [emailS_one_succ, emailS_one_succ, Function.update_self,
        Function.update_of_ne (email_sigma_ne (by decide) (q + 1) (q + 1)),
        Function.update_of_ne (email_sigma_ne (by decide) (q + 2) (q + 1)), h0,
        show 2 * q + 2 = 2 * q + 1 + 1 by omega, pow_succ (1 - P.ε) (2 * q + 1),
        ← mul_assoc] at e
      cases hx : a ⟨1, q + 1⟩
      · rfl
      · rw [hx] at e
        exact absurd e (not_le.mpr (email_key_step (P.weight_pos (2 * q + 1)) P.ε_pos P.ε_lt
          hM hML _))
  rintro ⟨i, q⟩
  fin_cases i
  · exact (step q).1
  · exact (step q).2

/-- **Proposition 83.1** (O&R, p. 83), existence (not checked in the book's proof): the profile
in which both players always choose `A` is a Nash equilibrium of the electronic mail game. -/
theorem proposition_83_1_exists (P : EmailParams) :
    (emailGame P).IsNashEquilibrium (fun _ : Σ _ : Fin 2, ℕ => false) := by
  rw [emailGame_isNashEquilibrium_iff]
  have hM := P.one_lt_M
  have hML := P.M_lt_L
  have h1p : 0 < 1 - P.p := by linarith [P.p_lt]
  have hpe : 0 < P.p * P.ε := mul_pos P.p_pos P.ε_pos
  intro i t b hb
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · cases t with
    | zero =>
      rw [emailS_zero_zero, emailS_zero_zero, hb ⟨1, 0⟩ (email_sigma_ne (by decide) 0 0)]
      generalize b ⟨0, 0⟩ = x
      cases x <;> simp only [emailOwn] <;> nlinarith
    | succ q =>
      rw [emailS_zero_succ, emailS_zero_succ, hb ⟨1, q⟩ (email_sigma_ne (by decide) q (q + 1)),
        hb ⟨1, q + 1⟩ (email_sigma_ne (by decide) (q + 1) (q + 1))]
      have w1 := P.weight_pos (2 * q)
      have w2 := P.weight_pos (2 * q + 1)
      generalize b ⟨0, q + 1⟩ = x
      cases x <;> simp only [emailOwn] <;> nlinarith
  · cases t with
    | zero =>
      rw [emailS_one_zero, emailS_one_zero, hb ⟨0, 0⟩ (email_sigma_ne (by decide) 0 0),
        hb ⟨0, 1⟩ (email_sigma_ne (by decide) 1 0)]
      generalize b ⟨1, 0⟩ = x
      cases x <;> simp only [emailOwn] <;> nlinarith
    | succ q =>
      rw [emailS_one_succ, emailS_one_succ,
        hb ⟨0, q + 1⟩ (email_sigma_ne (by decide) (q + 1) (q + 1)),
        hb ⟨0, q + 2⟩ (email_sigma_ne (by decide) (q + 2) (q + 1))]
      have w1 := P.weight_pos (2 * q + 1)
      have w2 := P.weight_pos (2 * q + 2)
      generalize b ⟨1, q + 1⟩ = x
      cases x <;> simp only [emailOwn] <;> nlinarith

/-- **Proposition 83.1** (O&R, p. 83). The electronic mail game has a unique Nash equilibrium,
in which both players always choose `A`: a profile is an equilibrium iff every type chooses
`A`. -/
theorem proposition_83_1 (P : EmailParams) :
    (∀ a : (k : Σ _ : Fin 2, ℕ) → Bool, (emailGame P).IsNashEquilibrium a ↔ ∀ k, a k = false) ∧
    ∃! a : (k : Σ _ : Fin 2, ℕ) → Bool, (emailGame P).IsNashEquilibrium a := by
  have hiff : ∀ a : (k : Σ _ : Fin 2, ℕ) → Bool,
      (emailGame P).IsNashEquilibrium a ↔ ∀ k, a k = false := by
    intro a
    refine ⟨proposition_83_1_unique P a, fun h => ?_⟩
    have ha : a = fun _ => false := funext h
    rw [ha]
    exact proposition_83_1_exists P
  exact ⟨hiff, ⟨fun _ => false, proposition_83_1_exists P, fun a h => funext ((hiff a).mp h)⟩⟩

/-- Proposition 83.1 for the concrete parameters `p = 1/4`, `ε = 1/10`, `M = 2`, `L = 3`. -/
theorem proposition_83_1_instance :
    ∃! a : (k : Σ _ : Fin 2, ℕ) → Bool, (emailGame emailParamsExample).IsNashEquilibrium a :=
  (proposition_83_1 emailParamsExample).2

/-! ### Knowledge in the electronic mail game (claims 5.5 (f)-(i)) -/

/-- The information functions of the two players: `Pᵢ(ω) = τᵢ⁻¹(τᵢ(ω))`. -/
def emailInfo (i : Fin 2) : ℕ → Set ℕ :=
  infoOfSignal (emailSignal i)

/-- The event "the game is `G_b`": `{(Q₁, Q₂) : Q₁ + Q₂ ≥ 1}`. -/
def emailEb : Set ℕ :=
  {n | n ≠ 0}

/-- The event `{(Q₁, Q₂) : Q₁ + Q₂ ≥ m}`. -/
def emailUp (m : ℕ) : Set ℕ :=
  {n | m ≤ n}

theorem emailEb_eq : emailEb = emailUp 1 := by
  ext n
  simp only [emailEb, emailUp, Set.mem_ofPred_eq]
  omega

/-- **Claim** (O&R, §5.5, p. 82). The information functions are partitional and are those of
the book: `P₁(0, 0) = {(0, 0)}`, `P₁(q, q) = P₁(q, q - 1) = {(q, q), (q, q - 1)}` for `q ≥ 1`,
`P₂(q, q) = P₂(q + 1, q) = {(q, q), (q + 1, q)}`. (The book prints `Pᵢ` only at the states
`(q, q)`; the values at `(q + 1, q)` follow from the signals.) -/
theorem claim_5_5_f (q : ℕ) :
    (∀ i, IsPartitional (emailInfo i)) ∧
    emailInfo 0 0 = {0} ∧
    emailInfo 0 (2 * q + 2) = {2 * q + 1, 2 * q + 2} ∧
    emailInfo 0 (2 * q + 1) = emailInfo 0 (2 * q + 2) ∧
    emailInfo 1 (2 * q) = {2 * q, 2 * q + 1} ∧
    emailInfo 1 (2 * q + 1) = emailInfo 1 (2 * q) ∧
    emailState '' emailInfo 0 (2 * q + 2) = {(q + 1, q), (q + 1, q + 1)} ∧
    emailState '' emailInfo 1 (2 * q) = {(q, q), (q + 1, q)} := by
  have h0 : emailInfo 0 (2 * q + 2) = {2 * q + 1, 2 * q + 2} := by
    ext n
    simp only [emailInfo, mem_infoOfSignal, emailSignal_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  have h1 : emailInfo 1 (2 * q) = {2 * q, 2 * q + 1} := by
    ext n
    simp only [emailInfo, mem_infoOfSignal, emailSignal_one, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  refine ⟨fun i => (isPartitional_infoOfSignal _).1, ?_, h0, ?_, h1, ?_, ?_, ?_⟩
  · ext n
    simp only [emailInfo, mem_infoOfSignal, emailSignal_zero, Set.mem_singleton_iff]
    omega
  · ext n
    simp only [emailInfo, mem_infoOfSignal, emailSignal_zero]
    omega
  · ext n
    simp only [emailInfo, mem_infoOfSignal, emailSignal_one]
    omega
  · rw [h0, Set.image_insert_eq, Set.image_singleton, emailState_odd, emailState_even_succ]
  · rw [h1, Set.image_insert_eq, Set.image_singleton, emailState_even, emailState_odd]

/-- **Claim** (O&R, §5.5, p. 82). Player 1 knows the game in every state; player 2 knows it
exactly in the states other than `(0, 0)` and `(1, 0)`. -/
theorem claim_5_5_g :
    (∀ n, n ∈ knowledgeFn (emailInfo 0) {m | emailGameIndex m = emailGameIndex n}) ∧
    ∀ n, n ∈ knowledgeFn (emailInfo 1) {m | emailGameIndex m = emailGameIndex n} ↔ 2 ≤ n := by
  refine ⟨fun n m hm => ?_, fun n => ⟨fun h => ?_, fun hn m hm => ?_⟩⟩
  · simp only [emailInfo, mem_infoOfSignal, emailSignal_zero] at hm
    simp only [Set.mem_ofPred_eq, emailGameIndex, decide_eq_decide]
    omega
  · by_contra hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · have h1 := h (show 1 ∈ emailInfo 1 0 by
        simp only [emailInfo, mem_infoOfSignal, emailSignal_one])
      simp [emailGameIndex] at h1
    · have h1 := h (show 0 ∈ emailInfo 1 1 by
        simp only [emailInfo, mem_infoOfSignal, emailSignal_one])
      simp [emailGameIndex] at h1
  · simp only [emailInfo, mem_infoOfSignal, emailSignal_one] at hm
    simp only [Set.mem_ofPred_eq, emailGameIndex, decide_eq_decide]
    omega

/-- Player 1's knowledge of `{Q₁ + Q₂ ≥ m}`: it is `{Q₁ + Q₂ ≥ m}` if `m` is `0` or odd, and
`{Q₁ + Q₂ ≥ m + 1}` if `m ≥ 2` is even. -/
theorem email_knows_zero_up (m : ℕ) :
    knowledgeFn (emailInfo 0) (emailUp m) =
      emailUp (m + if m ≠ 0 ∧ m % 2 = 0 then 1 else 0) := by
  ext n
  simp only [mem_knowledgeFn, emailUp, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hmin := h (show (if n = 0 then 0 else 2 * ((n + 1) / 2) - 1) ∈ emailInfo 0 n by
      simp only [emailInfo, mem_infoOfSignal, emailSignal_zero]
      split_ifs <;> omega)
    simp only [Set.mem_ofPred_eq] at hmin
    split_ifs at hmin ⊢ <;> omega
  · intro hn n' hn'
    simp only [emailInfo, mem_infoOfSignal, emailSignal_zero] at hn'
    simp only [Set.mem_ofPred_eq]
    split_ifs at hn <;> omega

/-- Player 2's knowledge of `{Q₁ + Q₂ ≥ m}`: it is `{Q₁ + Q₂ ≥ m}` if `m` is even and
`{Q₁ + Q₂ ≥ m + 1}` if `m` is odd. -/
theorem email_knows_one_up (m : ℕ) :
    knowledgeFn (emailInfo 1) (emailUp m) = emailUp (m + if m % 2 = 1 then 1 else 0) := by
  ext n
  simp only [mem_knowledgeFn, emailUp, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hmin := h (show 2 * (n / 2) ∈ emailInfo 1 n by
      simp only [emailInfo, mem_infoOfSignal, emailSignal_one]
      omega)
    simp only [Set.mem_ofPred_eq] at hmin
    split_ifs <;> omega
  · intro hn n' hn'
    simp only [emailInfo, mem_infoOfSignal, emailSignal_one] at hn'
    simp only [Set.mem_ofPred_eq]
    split_ifs at hn <;> omega

/-- **Claim** (O&R, §5.5, pp. 82-83). In the states `(1, 0)` and `(1, 1)` player 1 knows that the
game is `G_b` but does not know that player 2 knows it; in the states `(1, 1)` and `(2, 1)`
player 2 knows that the game is `G_b` but does not know whether player 1 knows that player 2
knows it (he knows neither that event nor its complement). -/
theorem claim_5_5_h :
    (1 ∈ knowledgeFn (emailInfo 0) emailEb ∧ 2 ∈ knowledgeFn (emailInfo 0) emailEb ∧
      1 ∉ knowledgeFn (emailInfo 0) (knowledgeFn (emailInfo 1) emailEb) ∧
      2 ∉ knowledgeFn (emailInfo 0) (knowledgeFn (emailInfo 1) emailEb)) ∧
    (2 ∈ knowledgeFn (emailInfo 1) emailEb ∧ 3 ∈ knowledgeFn (emailInfo 1) emailEb ∧
      ∀ n ∈ ({2, 3} : Set ℕ),
        n ∉ knowledgeFn (emailInfo 1)
          (knowledgeFn (emailInfo 0) (knowledgeFn (emailInfo 1) emailEb)) ∧
        n ∉ knowledgeFn (emailInfo 1)
          (knowledgeFn (emailInfo 0) (knowledgeFn (emailInfo 1) emailEb))ᶜ) := by
  have e1 : knowledgeFn (emailInfo 0) emailEb = emailUp 1 := by
    rw [emailEb_eq, email_knows_zero_up]
    rfl
  have e2 : knowledgeFn (emailInfo 1) emailEb = emailUp 2 := by
    rw [emailEb_eq, email_knows_one_up]
    rfl
  have e3 : knowledgeFn (emailInfo 0) (emailUp 2) = emailUp 3 := by
    rw [email_knows_zero_up]
    rfl
  have e4 : knowledgeFn (emailInfo 1) (emailUp 3) = emailUp 4 := by
    rw [email_knows_one_up]
    rfl
  rw [e1, e2, e3, e4]
  refine ⟨⟨by simp [emailUp], by simp [emailUp], by simp [emailUp], by simp [emailUp]⟩,
    by simp [emailUp], by simp [emailUp], ?_⟩
  intro n hn
  have h23 : n = 2 ∨ n = 3 := hn
  refine ⟨by rcases h23 with rfl | rfl <;> simp [emailUp], fun h => ?_⟩
  have h3 : 3 ∈ emailInfo 1 n := by
    simp only [emailInfo, mem_infoOfSignal, emailSignal_one]
    omega
  have := h h3
  simp [emailUp] at this

/-- Every knowledge operator raises the threshold of `{Q₁ + Q₂ ≥ m}` by at most one. -/
theorem email_up_succ_subset_knows (i : Fin 2) (m : ℕ) :
    emailUp (m + 1) ⊆ knowledgeFn (emailInfo i) (emailUp m) := by
  intro n hn
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rw [email_knows_zero_up]
    simp only [emailUp, Set.mem_ofPred_eq] at hn ⊢
    split_ifs <;> omega
  · rw [email_knows_one_up]
    simp only [emailUp, Set.mem_ofPred_eq] at hn ⊢
    split_ifs <;> omega

/-- The only self-evident events of the electronic mail game are `∅` and `Ω`: the cells chain
`(0,0)–(1,0)–(1,1)–(2,1)–…`. -/
theorem email_isSelfEvident_iff (F : Set ℕ) :
    IsSelfEvident emailInfo F ↔ F = ∅ ∨ F = Set.univ := by
  constructor
  · intro hF
    have hstep : ∀ n, n ∈ F ↔ n + 1 ∈ F := by
      intro n
      obtain ⟨i, hi⟩ : ∃ i, emailSignal i (n + 1) = emailSignal i n := by
        by_cases h : n % 2 = 0
        · exact ⟨1, by simp only [emailSignal_one]; omega⟩
        · exact ⟨0, by simp only [emailSignal_zero]; omega⟩
      constructor
      · intro hn
        exact hF i n hn (show n + 1 ∈ emailInfo i n from hi)
      · intro hn
        exact hF i (n + 1) hn (show n ∈ emailInfo i (n + 1) from hi.symm)
    have hall : ∀ n, n ∈ F ↔ 0 ∈ F := by
      intro n
      induction n with
      | zero => exact Iff.rfl
      | succ n ih => exact (hstep n).symm.trans ih
    by_cases h0 : 0 ∈ F
    · exact Or.inr (Set.eq_univ_of_forall fun n => (hall n).mpr h0)
    · exact Or.inl (Set.eq_empty_of_forall_notMem fun n hn => h0 ((hall n).mp hn))
  · rintro (rfl | rfl)
    · exact isSelfEvident_empty _
    · exact isSelfEvident_univ _

/-- **Claim** (O&R, §5.5, p. 83). The larger `Q₁ + Q₂`, the more statements "player `i` knows
that player `j` knows that … the game is `G_b`" are true: in the state with index `n` every such
statement with fewer than `n` knowledge operators holds, and some statement with `n` operators
fails; yet in no state is it common knowledge that the game is `G_b` (Definition 73.2, and
equivalently Definition 73.1), because the only self-evident events are `∅` and `Ω`. -/
theorem claim_5_5_i :
    (∀ (l : List (Fin 2)) n, l.length < n → n ∈ knowsIter emailInfo l emailEb) ∧
    (∀ n, ∃ l : List (Fin 2), l.length = n ∧ knowsIter emailInfo l emailEb = emailUp (n + 1) ∧
      n ∉ knowsIter emailInfo l emailEb) ∧
    (∀ F, IsSelfEvident emailInfo F ↔ F = ∅ ∨ F = Set.univ) ∧
    (∀ n, ¬IsCommonKnowledge emailInfo emailEb n) ∧
    ∀ n, ¬IsCommonKnowledgeAlt (knowledgeFn (emailInfo 0)) (knowledgeFn (emailInfo 1))
      emailEb n := by
  have hlow : ∀ l : List (Fin 2), emailUp (l.length + 1) ⊆ knowsIter emailInfo l emailEb := by
    intro l
    induction l with
    | nil => exact emailEb_eq.symm.subset
    | cons i l ih =>
      rw [knowsIter_cons, List.length_cons]
      exact (email_up_succ_subset_knows i _).trans (knowledgeFn_mono _ ih)
  have hnoCK : ∀ n, ¬IsCommonKnowledge emailInfo emailEb n := by
    rintro n ⟨F, hF, hn, hFE⟩
    rcases (email_isSelfEvident_iff F).mp hF with rfl | rfl
    · exact hn
    · exact hFE (Set.mem_univ 0) rfl
  refine ⟨fun l n hn => hlow l (by simp only [emailUp, Set.mem_ofPred_eq]; omega), ?_,
    email_isSelfEvident_iff, hnoCK, fun n h => hnoCK n ?_⟩
  · intro n
    have hex : ∃ l : List (Fin 2), l.length = n ∧
        knowsIter emailInfo l emailEb = emailUp (n + 1) := by
      induction n with
      | zero => exact ⟨[], rfl, emailEb_eq⟩
      | succ n ih =>
        obtain ⟨l, hl, he⟩ := ih
        by_cases hpar : (n + 1) % 2 = 1
        · refine ⟨1 :: l, by rw [List.length_cons, hl], ?_⟩
          rw [knowsIter_cons, he, email_knows_one_up]
          simp only [hpar, ↓reduceIte]
        · refine ⟨0 :: l, by rw [List.length_cons, hl], ?_⟩
          rw [knowsIter_cons, he, email_knows_zero_up]
          have hc : (n + 1 ≠ 0 ∧ (n + 1) % 2 = 0) := ⟨by omega, by omega⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    obtain ⟨l, hl, he⟩ := hex
    refine ⟨l, hl, he, ?_⟩
    rw [he]
    simp [emailUp]
  · have hP : emailInfo = ![emailInfo 0, emailInfo 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hP]
    exact (proposition_74_2_general ((claim_5_5_f 0).1 0) ((claim_5_5_f 0).1 1) emailEb n).mp h

/-! ### Posteriors (claim 5.5 (l)) and the paradox (claim 5.5 (m)) -/

/-- The posterior of type `(i, t)` in the electronic mail game: `p(n)` divided by the prior
probability of the cell `τᵢ⁻¹(t)`. -/
theorem emailGame_posterior_toReal (P : EmailParams) {i : Fin 2} {t n : ℕ}
    (h : emailSignal i n = t) :
    ((emailGame P).posterior i t n).toReal =
      emailPriorR P.p P.ε n / ∑ m ∈ emailCell i t, emailPriorR P.p P.ε m := by
  rw [(emailGame P).posterior_apply_of_eq h, ENNReal.toReal_div]
  have h1 : ((emailGame P).prior i n).toReal = emailPriorR P.p P.ε n := P.prior_toReal n
  have h2 : (emailGame P).typeProb i t =
      ENNReal.ofReal (∑ m ∈ emailCell i t, emailPriorR P.p P.ε m) := by
    change P.prior.toOuterMeasure (emailSignal i ⁻¹' {t}) = _
    rw [emailSignal_preimage]
    exact emailRealPMF_toOuterMeasure_finset (emailPriorR P.p P.ε)
      (emailPriorR_nonneg P.p_pos.le (by linarith [P.p_lt]) P.ε_pos.le P.ε_lt.le)
      (emailPriorR_hasSum P.p P.ε_pos P.ε_lt.le) _
  rw [h1, h2, ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ => (P.priorR_pos m).le)]

/-- **Claim** (O&R, §5.5, p. 84, proof of Proposition 83.1). Player 1 with signal `q ≥ 1`
assigns probability `z = ε/[ε + (1 - ε)ε] = 1/(2 - ε) > 1/2` to `Q₂ = q - 1` (her last message
was lost); player 2 with signal `q ≥ 1` assigns `1/(2 - ε)` to `Q₁ = q`; player 2 with signal
`0` assigns `(1 - p)/[(1 - p) + pε]` to the state `(0, 0)`. -/
theorem claim_5_5_l (P : EmailParams) (q : ℕ) :
    ((emailGame P).posterior 0 (q + 1) (2 * q + 1)).toReal = 1 / (2 - P.ε) ∧
    1 / (2 - P.ε) = P.ε / (P.ε + (1 - P.ε) * P.ε) ∧
    1 / 2 < 1 / (2 - P.ε) ∧
    ((emailGame P).posterior 1 (q + 1) (2 * q + 2)).toReal = 1 / (2 - P.ε) ∧
    ((emailGame P).posterior 1 0 0).toReal = (1 - P.p) / ((1 - P.p) + P.p * P.ε) := by
  have hε0 := P.ε_pos
  have hε1 := P.ε_lt
  have h2ε : 0 < 2 - P.ε := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [emailGame_posterior_toReal P (by simp only [emailSignal_zero]; omega),
      emailCell_zero_succ, Finset.sum_pair (by omega), (emailPriorR_book P.p P.ε q).2.2.2.1,
      (emailPriorR_book P.p P.ε q).2.2.2.2.2, pow_succ]
    have hc := P.weight_pos (2 * q)
    rw [div_eq_div_iff (by nlinarith) h2ε.ne']
    ring
  · rw [div_eq_div_iff h2ε.ne' (by nlinarith)]
    ring
  · rw [div_lt_div_iff₀ (by norm_num) h2ε]
    linarith
  · rw [show 2 * q + 2 = 2 * (q + 1) by ring,
      emailGame_posterior_toReal P (by simp only [emailSignal_one]; omega),
      emailCell_one, Finset.sum_pair (by omega), emailPriorR_of_ne _ _ (by omega),
      emailPriorR_of_ne _ _ (by omega), show 2 * (q + 1) - 1 = 2 * q + 1 by omega,
      show 2 * (q + 1) + 1 - 1 = 2 * q + 1 + 1 by omega, pow_succ (1 - P.ε) (2 * q + 1)]
    have hc := P.weight_pos (2 * q + 1)
    rw [div_eq_div_iff (by nlinarith) h2ε.ne']
    ring
  · rw [emailGame_posterior_toReal P (by simp only [emailSignal_one]),
      emailCell_one, Finset.sum_pair (by omega)]
    have h1 : emailPriorR P.p P.ε (2 * 0 + 1) = P.p * P.ε := by
      rw [emailPriorR_of_ne _ _ (by omega)]
      simp
    rw [h1]
    rfl

/-- The ex-ante expected payoff `Σₙ p(n) uᵢ(b(τ(n)), n)` of player `i` under the profile `b`. -/
noncomputable def emailExAnte (P : EmailParams) (b : (k : Σ _ : Fin 2, ℕ) → Bool) (i : Fin 2) :
    ℝ :=
  ∑' n, emailPriorR P.p P.ε n *
    emailOwn P.M P.L (emailGameIndex n) (b ⟨i, emailSignal i n⟩) (b ⟨1 - i, emailSignal (1 - i) n⟩)

/-- **Claim** (O&R, §5.5, p. 84). Even if both players know that the game is `G_b` (in every
state `(Q₁, Q₂)` with `Q₁ + Q₂ ≥ 2`) and however small the loss probability `ε` is, the unique
equilibrium has both players choose `A` after every signal, as in the absence of the electronic
mail system: each player's ex-ante payoff is `(1 - p)M`, the payoff without communication
(claim 5.5 (c)), not the payoff `M` of full communication (claim 5.5 (d)). -/
theorem claim_5_5_m (P : EmailParams) :
    (∀ n, 2 ≤ n → n ∈ knowledgeFn (emailInfo 0) emailEb ∧ n ∈ knowledgeFn (emailInfo 1) emailEb) ∧
    (∀ a : (k : Σ _ : Fin 2, ℕ) → Bool, (emailGame P).IsNashEquilibrium a ↔ ∀ k, a k = false) ∧
    (∀ i, emailExAnte P (fun _ => false) i = (1 - P.p) * P.M) ∧
    ∀ i, twoStateExAnte P.M P.L P.p noCommInfo (fun _ => false) i = (1 - P.p) * P.M := by
  refine ⟨fun n hn => ⟨?_, ?_⟩, (proposition_83_1 P).1, fun i => ?_, fun i =>
    (claim_5_5_c P.one_lt_M P.M_lt_L P.p_pos P.p_lt).2 i⟩
  · rw [emailEb_eq, email_knows_zero_up]
    simp only [emailUp, Set.mem_ofPred_eq]
    split_ifs <;> omega
  · rw [emailEb_eq, email_knows_one_up]
    simp only [emailUp, Set.mem_ofPred_eq]
    split_ifs <;> omega
  · rw [emailExAnte, tsum_eq_single 0 fun n hn => ?_]
    · rfl
    · rw [emailGameIndex_of_ne hn]
      simp only [emailOwn, mul_zero]

end OR.KnowledgeEquilibrium
