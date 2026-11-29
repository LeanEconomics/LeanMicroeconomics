/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.PerfectBayesian
import TIOGameTheoryManual.BayesianEquilibrium
import MWGDynamicGames.Sequential
import MWGAdverseSelection.Refinements

/-!
# Existence of equilibrium and refinements in the signalling game

Tirole, §11.6.1 (pp. 444-446) and §11.6.2-§11.6.2.1 (pp. 446-448), equations (11.15)-(11.17)
and footnotes 28-30.

* **Existence** (§11.6.1): Debreu's theorem in Tirole's form (`claim_11_6_a`, MWG Proposition
  8.D.3; nonempty action sets are needed, `claim_11_6_a_needs_nonempty`); finite games: the
  mixed payoff is linear in a player's own strategy and continuous, and a mixed equilibrium
  exists (`claim_11_6_b`, MWG Proposition 8.D.2); Bayesian equilibrium through the game of
  `∑_i |T_i|` incarnations (`claim_11_6_c`, with `claim_11_4_a`); Kuhn's backward induction
  (`claim_11_6_d`, MWG Proposition 9.B.2); "trembling hand" perfect ⊂ sequential ⊂ PBE and
  existence of both (`claim_11_6_thp_sequential_pbe`, `claim_11_6_pbe_exists`, MWG Appendix 9.B).
* **Trembles** (§11.6.1.3): totally mixed strategies `Ã_i⁰` (`tTotallyMixed`), the
  constrained problem (11.15) (`IsEq1115`, `eq_11_15`: MWG's perturbed games), `ε`-perfect
  equilibria (`IsEpsPerfect`), their existence for given trembles (`claim_11_6_e`, which needs
  `∑_{a_i} ε(a_i) ≤ 1`, `claim_11_6_e_needs_sum`), Tirole's "trembling hand" perfect equilibrium
  as a limit (`IsTTHP`), which is a Nash equilibrium and exists (`claim_11_6_f`), and coincides
  with MWG's Definition 8.F.1 (`isTTHP_iff_isTHP`). Remarks 1-2: the agents' normal form is MWG's
  extensive-form THP (`remark_11_6_1`), which is a PBE (`remark_11_6_2`).
* **Game 1** (`claim_11_6_g`): in every perturbed equilibrium of its normal form player 2 puts
  the minimum weight on every strategy other than `a₂³ = (ℓ, r)` (`claim_11_6_g_tremble`), and
  `(R, a₂³)` is its unique trembling-hand perfect equilibrium (`claim_11_6_g`,
  `claim_11_6_g_tirole`).
* **The signalling game** (§11.6.2.1, `TSigGame`: finite types, arbitrary message and response
  types, so that a continuum of messages is allowed): best responses `BR(p̃₁, a₁)` and
  `BR(I, a₁)` (`TSigGame.BR`, `TSigGame.BRon`, `isBeliefOn_iff_mass`), Tirole's PBE (P₁), (P₂),
  (B) (`TSigGame.IsSigPBE`), bridged to MWG's PBE of Chapter 13, Appendix A
  (`isSigPBE_iff_mwg`); a PBE with mixed (finitely supported) sender strategies
  (`TSigGame.IsSigHybridPBE`, `isSigHybridPBE_of_pure`); off the path Bayes' rule imposes nothing
  (`claim_11_6_offpath`), on the path it pins beliefs down (`claim_11_6_onpath`). Remark 3: in the
  signalling game every PBE assessment is Kreps-Wilson consistent (`remark_11_6_3`).
* **Refinements**: Definition 1, weak dominance (11.16) (`TSigGame.WeakDomBy`; MWG's strict
  (13.AA.1) implies it, `eq_11_16`, not conversely, `eq_11_16_not_strict`); the reasonable
  restriction on beliefs (`sig_reasonable_iff`, impossible when `J = T₁`,
  `claim_11_6_reasonable_empty`); the stronger restriction on best responses
  (`TSigGame.WeakDomByBR`, `claim_11_6_stronger`); equilibrium dominance (11.16')
  (`TSigGame.EqWeakDom`, `eq_11_16_prime`, `eq_11_16_prime_of_mwg`); a weakly dominated action is
  equilibrium weakly dominated (`claim_11_6_h`, `claim_11_6_h_strict`); the Cho-Kreps condition
  (11.17) and the intuitive criterion (`TSigGame.CKCond`, `TSigGame.FailsIC`), bridged to MWG's
  (13.AA.4) (`eq_11_17`); its version for hybrid PBE (`TSigGame.FailsICHybrid`,
  `failsICHybrid_pure_iff`), with the hybrid equilibrium payoff well defined
  (`TSigGame.IsSigHybridPBE.exists_eqPay`).

Departures (see the corrections file): Debreu's theorem needs nonempty action sets; for given
trembles (11.15) needs `∑ ε(a_i) ≤ 1` (we assume `< 1`, as MWG); the stronger restriction
(Definition 1 on best responses) does not always enlarge the set of weakly dominated actions
(`claim_11_6_stronger_printed_false`), and a weakly dominated action need not be equilibrium
weakly dominated (`claim_11_6_h_printed_false`) because the strict inequality can be lost; the
printed intuitive criterion must require `T₁ − J ≠ ∅`, otherwise (11.17) is vacuous and the
unique PBE of a trivial game fails it (`claim_11_6_ic_printed_false`); "weakly dominated for all
types in `J`" in the criterion is read as Definition 2. The signalling game's PBE is bridged to
MWG's signalling-game PBE (pure strategies), not to MWG's extensive-form weak PBE; Remark 3's
consistency is stated on the signalling game directly. Dasgupta-Maskin, Kreps-Wilson's generic
coincidence, Cho-Sobel (footnote 30) and Kohlberg-Mertens existence are cited only (OPEN).
-/

namespace TIO.GameTheoryManual

open MWG.SimultaneousMoveGames MWG.NoncooperativeGames MWG.NoncooperativeGames.ExtensiveForm
  MWG.DynamicGames MWG.AdverseSelection Function Filter Topology

/-! ### §11.6.1 Existence of equilibrium -/

/-- **Theorem** (Tirole, §11.6.1, p. 444; a special case of Debreu 1952). If every `A_i` is a
(nonempty) compact and convex subset of a Euclidean space and every `Π^i` is continuous in `a`
and quasi-concave in `a_i`, there is a Nash equilibrium `a*`: `Π^i(a*) ≥ Π^i(a_i, a*_{−i})` for
all `i` and `a_i ∈ A_i`. This is MWG's Proposition 8.D.3. -/
theorem claim_11_6_a {I : Type*} [Finite I] [DecidableEq I] {M : I → ℕ}
    {payoff : I → ((i : I) → Fin (M i) → ℝ) → ℝ} {A : (i : I) → Set (Fin (M i) → ℝ)}
    (hne : ∀ i, (A i).Nonempty) (hconv : ∀ i, Convex ℝ (A i)) (hcpt : ∀ i, IsCompact (A i))
    (hcont : ∀ i, ContinuousOn (payoff i) (Set.pi Set.univ A))
    (hqc : ∀ i, ∀ a ∈ Set.pi Set.univ A,
      QuasiconcaveOn ℝ (A i) fun x => payoff i (update a i x)) :
    ∃ aStar ∈ Set.pi Set.univ A, ∀ i, ∀ x ∈ A i, payoff i (update aStar i x) ≤ payoff i aStar :=
  proposition_8_D_3 hne hconv hcpt hcont hqc

/-- **Correction to the Theorem** (Tirole, p. 444). The empty set is compact and convex, but if
some `A_{i₀}` is empty there is no action vector at all, so nonemptiness must be assumed. -/
theorem claim_11_6_a_needs_nonempty {I : Type*} [DecidableEq I] {M : I → ℕ}
    (payoff : I → ((i : I) → Fin (M i) → ℝ) → ℝ) {A : (i : I) → Set (Fin (M i) → ℝ)} (i₀ : I)
    (h : A i₀ = ∅) :
    Convex ℝ (A i₀) ∧ IsCompact (A i₀) ∧
      ¬ ∃ aStar ∈ Set.pi Set.univ A, ∀ i, ∀ x ∈ A i,
        payoff i (update aStar i x) ≤ payoff i aStar := by
  refine ⟨h ▸ convex_empty, h ▸ isCompact_empty, fun ⟨a, ha, _⟩ => ?_⟩
  have := ha i₀ (Set.mem_univ _)
  rw [h] at this
  exact this

/-- **Claim** (Tirole, §11.6.1, p. 444; Nash 1950). In a game with finitely many (nonempty) pure
strategies the set `Ã_i` of mixed strategies is compact and convex, `Π^i` (an expectation) is
linear in player `i`'s own mixed strategy and continuous in the profile, and a mixed-strategy
equilibrium exists (MWG Proposition 8.D.2). Matching pennies has no pure equilibrium
(`claim_11_2_f`). -/
theorem claim_11_6_b {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] (N : NormalForm I S) :
    (∀ i, IsCompact (mixedExtension (S i)) ∧ Convex ℝ (mixedExtension (S i))) ∧
      (∀ i, Continuous fun σ : (j : I) → S j → ℝ => N.mixedPayoff σ i) ∧
      (∀ (σ : (j : I) → S j → ℝ) (i : I) (x y : S i → ℝ) (u v : ℝ),
        N.mixedPayoff (update σ i (u • x + v • y)) i =
          u * N.mixedPayoff (update σ i x) i + v * N.mixedPayoff (update σ i y) i) ∧
      ∃ σ, IsMixedNash N σ := by
  refine ⟨fun i => ⟨isCompact_mixedExtension _, convex_mixedExtension _⟩,
    fun i => continuous_mixedPayoff N i, fun σ i x y u v => ?_, proposition_8_D_2 N⟩
  simp only [mixedPayoff_update, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Claim** (Tirole, §11.6.1.1, p. 445). The Bayesian game is transformed into a game between
the `∑_i |T_i|` incarnations `(i, t_i)` of the players, each maximising its own (conditional)
expected payoff. This game is finite, so it has a mixed-strategy equilibrium (in which every
type mixes independently), and its pure equilibria are exactly the Bayesian equilibria of the
original game (`claim_11_4_a`); MWG's mixed Bayesian Nash equilibrium also exists. -/
theorem claim_11_6_c {I : Type*} {S Θ : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : BayesianGame I S Θ) (hG : G.IsPrior) :
    (∃ σ, IsMixedNash (bayesAgentForm G) σ) ∧
      (∀ s : (i : I) → Θ i → S i,
        IsNashEquilibrium (bayesAgentForm G) (fun p => s p.1 p.2) ↔ G.IsBNE s) ∧
      ∃ σ, IsMixedNash G.toNormalForm σ :=
  ⟨proposition_8_D_2 (bayesAgentForm G), fun s => (claim_11_4_a G hG s).symm,
    G.exists_mixed_BNE⟩

/-- **Claim** (Tirole, §11.6.1.2, p. 445). For games of perfect information Kuhn's algorithm
(backward induction) constructs a (pure) perfect equilibrium: MWG Proposition 9.B.2. -/
theorem claim_11_6_d {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I]
    (G : ExtensiveForm I A H) (hPI : G.PerfectInformation) :
    ∃ s : (i : I) → G.PureStrategy i, IsSPNE G (pureB G s) :=
  (proposition_9_B_2 G hPI).1

/-- **Claim** (Tirole, §11.6.1.3, p. 445). A "trembling hand" perfect equilibrium (in the
agents' normal form, MWG Appendix 9.B) is a sequential equilibrium (Kreps-Wilson), which is a
PBE: "trembling hand" perfect ⊂ sequential ⊂ perfect Bayesian (perfect recall, nature with full
support). -/
theorem claim_11_6_thp_sequential_pbe {I A H : Type*} [DecidableEq A] [Fintype A]
    [DecidableEq I] [DecidableEq H] [Fintype H] (G : ExtensiveForm I A H)
    (hPR : G.PerfectRecall) (hN : NatureFullSupport G) {F : I → H → A → ℝ}
    (hF : IsEFTHP G F) : ∃ μ, IsSequentialEq G F μ ∧ IsTPBE G F μ := by
  obtain ⟨μ, hμ⟩ := isSequentialEq_of_isEFTHP G hPR hN hF
  exact ⟨μ, hμ, remark_11_5_sequential hμ⟩

/-- **Claim** (Tirole, §11.6.1.3, p. 445). Existence of a PBE and of a sequential equilibrium
"as by-products" of the existence of a "trembling hand" perfect equilibrium (finite games with
perfect recall, nature with full support). -/
theorem claim_11_6_pbe_exists {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I]
    [DecidableEq H] [Fintype H] (G : ExtensiveForm I A H) (hPR : G.PerfectRecall)
    (hN : NatureFullSupport G) : ∃ F μ, IsEFTHP G F ∧ IsSequentialEq G F μ ∧ IsTPBE G F μ := by
  obtain ⟨F, hF⟩ := exists_isEFTHP G
  obtain ⟨μ, hμ, hP⟩ := claim_11_6_thp_sequential_pbe G hPR hN hF
  exact ⟨F, μ, hF, hμ, hP⟩

/-! ### §11.6.1.3 Trembles: (11.15), `ε`-perfect and "trembling hand" perfect equilibrium -/

/-- **Definition** (Tirole, §11.6.1.3, p. 445). The totally mixed strategies
`Ã_i⁰ = {σ_i ∈ ℝ^{|A_i|} : ∑_{a_i} σ_i(a_i) = 1, σ_i(a_i) > 0 for all a_i}` (printed with
`σ_1` for `σ_i`). -/
def tTotallyMixed (B : Type*) [Fintype B] : Set (B → ℝ) :=
  {σ | ∑ a, σ a = 1 ∧ ∀ a, 0 < σ a}

/-- Tirole's `Ã_i⁰` is MWG's set of totally mixed strategies (Section 8.F). -/
theorem mem_tTotallyMixed_iff {B : Type*} [Fintype B] (σ : B → ℝ) :
    σ ∈ tTotallyMixed B ↔ IsTotallyMixed σ :=
  ⟨fun h => ⟨⟨fun a => (h.2 a).le, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

variable {I : Type*} {S : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

/-- **(11.15)** (Tirole, p. 445). Given the minimum trembles `ε(a_i)`, `σ_i` solves player `i`'s
problem `max_{σ_i} Π^i(σ_i, σ_{−i})` subject to `σ_i(a_i) ≥ ε(a_i)` for all `a_i` (over mixed
strategies; the constraint set is MWG's `Δ_ε(S_i)`). -/
def IsEq1115 (N : NormalForm I S) (e : (i : I) → S i → ℝ) (σ : (i : I) → S i → ℝ) (i : I) :
    Prop :=
  σ i ∈ perturbedSet e i ∧
    ∀ τ ∈ perturbedSet e i, N.mixedPayoff (update σ i τ) i ≤ N.mixedPayoff σ i

/-- **Definition** (Tirole, p. 445). An `ε`-perfect equilibrium: a profile of totally mixed
strategies such that, for some trembles `0 < ε(a_i) < ε`, every `σ_i` solves (11.15). -/
def IsEpsPerfect (N : NormalForm I S) (ε : ℝ) (σ : (i : I) → S i → ℝ) : Prop :=
  (∀ i, σ i ∈ tTotallyMixed (S i)) ∧ ∃ e : (i : I) → S i → ℝ,
    (∀ i a, 0 < e i a ∧ e i a < ε) ∧ ∀ i, IsEq1115 N e σ i

/-- **Definition** (Tirole, p. 445). A "trembling hand" perfect equilibrium: a limit of
`ε`-perfect equilibria as `ε` tends to zero. -/
def IsTTHP (N : NormalForm I S) (σ : (i : I) → S i → ℝ) : Prop :=
  ∃ (εs : ℕ → ℝ) (σs : ℕ → (i : I) → S i → ℝ), Tendsto εs atTop (𝓝 0) ∧
    (∀ k, IsEpsPerfect N (εs k) (σs k)) ∧ Tendsto σs atTop (𝓝 σ)

omit [∀ i, DecidableEq (S i)] in
/-- **(11.15)** (Tirole, p. 445): "an `ε`-perfect equilibrium is a Nash equilibrium of a
constrained game". A profile solves (11.15) for every player iff it is a Nash equilibrium of
MWG's perturbed game `Γ_ε`. -/
theorem eq_11_15 (N : NormalForm I S) (e : (i : I) → S i → ℝ) (σ : (i : I) → S i → ℝ) :
    (∀ i, IsEq1115 N e σ i) ↔ IsPerturbedNash N e σ :=
  ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

omit [∀ i, DecidableEq (S i)] in
/-- **Claim** (Tirole, p. 445). For given trembles `{ε(a_i)}` with `0 < ε(a_i) < ε` (and
`∑_{a_i} ε(a_i) < 1`, needed for the constraint set to be nonempty), an `ε`-perfect equilibrium
exists, by Debreu's theorem: the constrained strategy sets are compact convex subsets of the
simplices. -/
theorem claim_11_6_e [∀ i, Nonempty (S i)] (N : NormalForm I S) {ε : ℝ}
    {e : (i : I) → S i → ℝ} (he : ∀ i a, 0 < e i a ∧ e i a < ε)
    (hsum : ∀ i, ∑ a, e i a < 1) :
    ∃ σ, IsEpsPerfect N ε σ ∧ ∀ i, IsEq1115 N e σ i := by
  have hP : IsPerturbation e := by
    refine ⟨fun i a => ⟨(he i a).1, ?_⟩, hsum⟩
    exact (Finset.single_le_sum (fun b _ => (he i b).1.le) (Finset.mem_univ a)).trans_lt
      (hsum i)
  obtain ⟨σ, hσ⟩ := exists_perturbedNash N hP
  have h15 := (eq_11_15 N e σ).2 hσ
  exact ⟨σ, ⟨fun i => (mem_tTotallyMixed_iff _).2 (isTotallyMixed_of_perturbedNash hP hσ i),
    e, he, h15⟩, h15⟩

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (S i)] in
/-- **Correction to (11.15)** (Tirole, p. 445). If `∑_{a_i} ε(a_i) > 1` for some player no mixed
strategy satisfies the constraints, so (11.15) has no solution. -/
theorem claim_11_6_e_needs_sum {e : (i : I) → S i → ℝ} {i : I} (h : 1 < ∑ a, e i a) :
    perturbedSet e i = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun τ hτ => ?_
  have : ∑ a, e i a ≤ ∑ a, τ a := Finset.sum_le_sum fun a _ => hτ.1 a
  linarith [hτ.2]

omit [∀ i, DecidableEq (S i)] in
/-- **Claim** (Tirole, p. 445): "because the profit functions `Π^i` are continuous, any limit is
a Nash equilibrium (from condition 11.15)". -/
theorem claim_11_6_f_nash (N : NormalForm I S) {σ : (i : I) → S i → ℝ} (h : IsTTHP N σ) :
    IsMixedNash N σ := by
  obtain ⟨εs, σs, hε0, hεp, hlim⟩ := h
  choose hTM e he h15 using hεp
  have hmixk : ∀ k i, IsMixedStrategy (σs k i) := fun k i =>
    ((mem_tTotallyMixed_iff _).1 (hTM k i)).1
  have hσ : IsMixedProfile σ := by
    intro i
    have hcl : IsClosed (mixedExtension (S i)) := (isCompact_mixedExtension (S i)).isClosed
    exact hcl.mem_of_tendsto ((continuous_apply i).tendsto σ |>.comp hlim)
      (Eventually.of_forall fun k => hmixk k i)
  refine ⟨hσ, fun i τ hτ => ?_⟩
  -- the trembles vanish
  have he0 : ∀ a, Tendsto (fun k => e k i a) atTop (𝓝 0) := fun a =>
    squeeze_zero (fun k => (he k i a).1.le) (fun k => (he k i a).2.le) hε0
  set E : ℕ → ℝ := fun k => ∑ a, e k i a with hE
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (S i)) fun a _ => he0 a
    simpa using this
  have hE1 : ∀ k, E k ≤ 1 := fun k => by
    rw [← (hmixk k i).2]
    exact Finset.sum_le_sum fun a _ => ((h15 k i).1).1 a
  set τs : ℕ → S i → ℝ := fun k => (1 - E k) • τ + e k i with hτs
  have hτlim : Tendsto τs atTop (𝓝 τ) := by
    have h1 : Tendsto (fun k => (1 - E k) • τ) atTop (𝓝 ((1 - 0 : ℝ) • τ)) :=
      (tendsto_const_nhds.sub hE0).smul_const τ
    have h2 : Tendsto (fun k => e k i) atTop (𝓝 0) := tendsto_pi_nhds.2 he0
    simpa using h1.add h2
  have hτmem : ∀ k, τs k ∈ perturbedSet (e k) i := by
    intro k
    refine ⟨fun a => ?_, ?_⟩
    · simp only [hτs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hτ.1 a, hE1 k]
    · simp only [hτs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hτ.2, mul_one, hE]
      ring
  have hineq : ∀ k, N.mixedPayoff (update (σs k) i (τs k)) i ≤ N.mixedPayoff (σs k) i :=
    fun k => (h15 k i).2 _ (hτmem k)
  have hl1 := tendsto_mixedPayoff_update N i hlim hτlim
  have hl2 : Tendsto (fun k => N.mixedPayoff (σs k) i) atTop (𝓝 (N.mixedPayoff σ i)) :=
    ((continuous_mixedPayoff N i).tendsto σ).comp hlim
  exact le_of_tendsto_of_tendsto' hl1 hl2 hineq

omit [∀ i, DecidableEq (S i)] in
/-- **Bridge** (Tirole, p. 445; MWG Definition 8.F.1). Tirole's "trembling hand" perfect
equilibrium (a limit of `ε`-perfect equilibria) is MWG's normal-form trembling-hand perfect
Nash equilibrium. -/
theorem isTTHP_iff_isTHP (N : NormalForm I S) (σ : (i : I) → S i → ℝ) :
    IsTTHP N σ ↔ IsTHP N σ := by
  constructor
  · intro h
    have hNE := claim_11_6_f_nash N h
    obtain ⟨εs, σs, hε0, hεp, hlim⟩ := h
    choose hTM e he h15 using hεp
    set c : ℝ := ∑ i, (Fintype.card (S i) : ℝ) + 1 with hc
    have hcard : ∀ i, (Fintype.card (S i) : ℝ) < c := by
      intro i
      have : (Fintype.card (S i) : ℝ) ≤ ∑ j, (Fintype.card (S j) : ℝ) :=
        Finset.single_le_sum (f := fun j => (Fintype.card (S j) : ℝ))
          (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i)
      linarith
    have hcpos : 0 < c := by
      have : (0 : ℝ) ≤ ∑ i, (Fintype.card (S i) : ℝ) :=
        Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
      linarith
    have hev : ∀ᶠ k in atTop, εs k < 1 / c :=
      hε0.eventually (gt_mem_nhds (one_div_pos.2 hcpos))
    obtain ⟨K, hK⟩ := eventually_atTop.1 hev
    have hc1 : 1 / c ≤ 1 := by
      rw [div_le_one hcpos]
      have : (0 : ℝ) ≤ ∑ i, (Fintype.card (S i) : ℝ) :=
        Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
      linarith
    have hpert : ∀ k, IsPerturbation (e (k + K)) := by
      intro k
      have hk := hK (k + K) (Nat.le_add_left K k)
      refine ⟨fun i a => ⟨(he _ i a).1, by linarith [(he (k + K) i a).2]⟩, fun i => ?_⟩
      have h1 : ∑ a, e (k + K) i a ≤ ∑ _a : S i, εs (k + K) :=
        Finset.sum_le_sum fun a _ => (he _ i a).2.le
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      have h2 : (Fintype.card (S i) : ℝ) * εs (k + K) ≤ (Fintype.card (S i) : ℝ) * (1 / c) :=
        mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg _)
      have h3 : (Fintype.card (S i) : ℝ) * (1 / c) < 1 := by
        rw [mul_one_div, div_lt_one hcpos]
        exact hcard i
      linarith
    refine ⟨hNE, fun k => e (k + K), fun k => σs (k + K), hpert, fun i a => ?_,
      fun k => (eq_11_15 N _ _).1 (h15 (k + K)), (tendsto_add_atTop_iff_nat K).2 hlim⟩
    exact squeeze_zero (fun k => (he (k + K) i a).1.le) (fun k => (he (k + K) i a).2.le)
      ((tendsto_add_atTop_iff_nat K).2 hε0)
  · rintro ⟨-, ε, σs, hε, hε0, hσs, hlim⟩
    set εs : ℕ → ℝ := fun k => ∑ i, ∑ a, ε k i a + 1 / ((k : ℝ) + 1) with hεs
    refine ⟨εs, σs, ?_, fun k => ⟨fun i => (mem_tTotallyMixed_iff _).2
      (isTotallyMixed_of_perturbedNash (hε k) (hσs k) i), ε k, fun i a => ⟨(hε k).1 i a |>.1,
        ?_⟩, (eq_11_15 N _ _).2 (hσs k)⟩, hlim⟩
    · have h1 : Tendsto (fun k => ∑ i, ∑ a, ε k i a) atTop (𝓝 0) := by
        have := tendsto_finsetSum (Finset.univ : Finset I) fun i _ =>
          tendsto_finsetSum (Finset.univ : Finset (S i)) fun a _ => hε0 i a
        simpa using this
      simpa only [add_zero] using h1.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · have h1 : ε k i a ≤ ∑ a', ε k i a' :=
        Finset.single_le_sum (fun b _ => ((hε k).1 i b).1.le) (Finset.mem_univ a)
      have h2 : ∑ a', ε k i a' ≤ ∑ j, ∑ a', ε k j a' :=
        Finset.single_le_sum (f := fun j => ∑ a', ε k j a')
          (fun j _ => Finset.sum_nonneg fun b _ => ((hε k).1 j b).1.le) (Finset.mem_univ i)
      have h3 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      simp only [hεs]
      linarith

omit [∀ i, DecidableEq (S i)] in
/-- **Claim** (Tirole, p. 445). Because strategy spaces are compact a "trembling hand" perfect
equilibrium exists (a convergent subsequence of `ε`-perfect equilibria), and any such limit is
a Nash equilibrium (MWG Exercise 8.F.3, Selten 1975). -/
theorem claim_11_6_f [∀ i, Nonempty (S i)] (N : NormalForm I S) :
    (∃ σ, IsTTHP N σ) ∧ ∀ σ, IsTTHP N σ → IsMixedNash N σ := by
  obtain ⟨σ, hσ⟩ := exercise_8_F_3 N
  exact ⟨⟨σ, (isTTHP_iff_isTHP N σ).2 hσ⟩, fun σ h => claim_11_6_f_nash N h⟩

/-- **Remark 1** (Tirole, p. 445). In the agents' normal form every information set is a
distinct player with the payoff of the player it incarnates, and trembles at different
information sets are independent; the resulting "trembling hand" perfect equilibrium is MWG's
extensive-form trembling-hand perfect equilibrium (Definition 9.BB.1), which exists. -/
theorem remark_11_6_1 {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    [Fintype H] (G : ExtensiveForm I A H) : ∃ F, IsEFTHP G F :=
  exists_isEFTHP G

/-- **Remark 2** (Tirole, pp. 445-446). A "trembling hand" perfect equilibrium is not only a
Nash equilibrium but also a PBE (perfect recall, nature with full support). -/
theorem remark_11_6_2 {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I]
    [DecidableEq H] [Fintype H] (G : ExtensiveForm I A H) (hPR : G.PerfectRecall)
    (hN : NatureFullSupport G) {F : I → H → A → ℝ} (hF : IsEFTHP G F) : ∃ μ, IsTPBE G F μ := by
  obtain ⟨μ, -, hP⟩ := claim_11_6_thp_sequential_pbe G hPR hN hF
  exact ⟨μ, hP⟩

/-! ### Game 1 (Remark 2, p. 446) -/

/-- A weakly dominated pure strategy is weakly dominated as a mixed strategy (in the sense used
by MWG's Proposition 8.F.2). -/
theorem mixedWeaklyDominated_pureMixed {N : NormalForm I S} {i : I} {s' s : S i}
    (h : WeaklyDominates N i s' s) : MixedWeaklyDominated N i (pureMixed s) := by
  refine ⟨pureMixed s', isMixedStrategy_pureMixed s', (mixedWeaklyDominates_iff_pure N i _ _).2
    ⟨fun r => ?_, ?_⟩⟩
  · rw [mixedPayoff_pureProfile_update, mixedPayoff_pureProfile_update]
    exact h.1 r
  · obtain ⟨r, hr⟩ := h.2
    exact ⟨r, by rw [mixedPayoff_pureProfile_update, mixedPayoff_pureProfile_update]; exact hr⟩

/-- **Claim** (Tirole, p. 446): "if player 1 is forced to play `R` with probability at least
`ε(R) > 0`, player 2 necessarily puts as much weight as he can on `r` following `R`". In every
perturbed equilibrium of the normal form of Game 1, player 2 plays each strategy other than
`a₂³ = (ℓ, r)` with its minimal probability. -/
theorem claim_11_6_g_tremble {e : (i : Fin 2) → S2 2 4 i → ℝ}
    {σ : (i : Fin 2) → S2 2 4 i → ℝ} (he : IsPerturbation e) (h : IsPerturbedNash game1 e σ) :
    σ 1 (0 : Fin 4) = e 1 (0 : Fin 4) ∧ σ 1 (1 : Fin 4) = e 1 (1 : Fin 4) ∧
      σ 1 (3 : Fin 4) = e 1 (3 : Fin 4) := by
  have hTM := isTotallyMixed_of_perturbedNash he h 0
  have hL : 0 < σ 0 (0 : Fin 2) := hTM.2 (0 : Fin 2)
  have hR : 0 < σ 0 (1 : Fin 2) := hTM.2 (1 : Fin 2)
  have hcol : ∀ b : Fin 4, game1.mixedPayoff (update σ 1 (pureMixed b)) 1 =
      σ 0 (0 : Fin 2) * g1U₂ 0 b + σ 0 (1 : Fin 2) * g1U₂ 1 b := fun b => by
    rw [bimatrix_mixedPayoff_col]
    exact Fin.sum_univ_two _
  have key : ∀ b : Fin 4, σ 0 (0 : Fin 2) * g1U₂ 0 b + σ 0 (1 : Fin 2) * g1U₂ 1 b <
      σ 0 (0 : Fin 2) * g1U₂ 0 2 + σ 0 (1 : Fin 2) * g1U₂ 1 2 → σ 1 b = e 1 b := fun b hb =>
    perturbedNash_eq_of_not_best h 1 (b := (2 : Fin 4)) (by rw [hcol, hcol]; exact hb)
  rw [figure_11_3_game1.2] at key
  refine ⟨key 0 ?_, key 1 ?_, key 3 ?_⟩ <;> simp <;> linarith

/-- **Claim** (Tirole, p. 446): "on the normal form of game 1, Selten's construction yields only
the unique perfect equilibrium". The unique (normal-form) trembling-hand perfect equilibrium of
Game 1 is `(R, a₂³) = (R, (ℓ, r))`; the noncredible threat `(L, a₂¹)` is not. -/
theorem claim_11_6_g (σ : (i : Fin 2) → S2 2 4 i → ℝ) :
    IsTHP game1 σ ↔ σ = mp (pureMixed (1 : Fin 2)) (pureMixed (2 : Fin 4)) := by
  have key : ∀ σ : (i : Fin 2) → S2 2 4 i → ℝ, IsTHP game1 σ →
      σ = mp (pureMixed (1 : Fin 2)) (pureMixed (2 : Fin 4)) := by
    intro σ h
    obtain ⟨hd0, hd1, hd3, -⟩ := claim_11_2_a
    have h0 := proposition_8_F_2_pure game1 h 1 (0 : Fin 4) (mixedWeaklyDominated_pureMixed hd0)
    have h1 := proposition_8_F_2_pure game1 h 1 (1 : Fin 4) (mixedWeaklyDominated_pureMixed hd1)
    have h3 := proposition_8_F_2_pure game1 h 1 (3 : Fin 4) (mixedWeaklyDominated_pureMixed
      ⟨fun r => (hd3 r).le, ⟨pp 0 0, hd3 _⟩⟩)
    have hs1 := (h.1.1 1).2
    have hs0 := (h.1.1 0).2
    change σ 1 (0 : Fin 4) = 0 at h0
    change σ 1 (1 : Fin 4) = 0 at h1
    change σ 1 (3 : Fin 4) = 0 at h3
    replace hs1 : σ 1 (0 : Fin 4) + σ 1 (1 : Fin 4) + σ 1 (2 : Fin 4) + σ 1 (3 : Fin 4) = 1 :=
      (Fin.sum_univ_four _).symm.trans hs1
    replace hs0 : σ 0 (0 : Fin 2) + σ 0 (1 : Fin 2) = 1 := (Fin.sum_univ_two _).symm.trans hs0
    have h2 : σ 1 (2 : Fin 4) = 1 := by linarith
    have hdev := h.1.2 0 (pureMixed (1 : Fin 2)) (isMixedStrategy_pureMixed _)
    rw [bimatrix_mixedPayoff_row, (bimatrix_mixedPayoff g1U₁ g1U₂ σ).1,
      figure_11_3_game1.1] at hdev
    simp only [Fin.sum_univ_two, Fin.sum_univ_four] at hdev
    simp [h0, h1, h2, h3] at hdev
    have hL0 : σ 0 (0 : Fin 2) = 0 := by linarith [(h.1.1 0).1 (0 : Fin 2)]
    have hR1 : σ 0 (1 : Fin 2) = 1 := by linarith
    funext i a
    fin_cases i
    · fin_cases a
      · change σ 0 (0 : Fin 2) = pureMixed (1 : Fin 2) 0
        rw [hL0]; simp [pureMixed]
      · change σ 0 (1 : Fin 2) = pureMixed (1 : Fin 2) 1
        rw [hR1]; simp [pureMixed]
    · fin_cases a
      · change σ 1 (0 : Fin 4) = pureMixed (2 : Fin 4) 0
        rw [h0]; simp [pureMixed]
      · change σ 1 (1 : Fin 4) = pureMixed (2 : Fin 4) 1
        rw [h1]; simp [pureMixed]
      · change σ 1 (2 : Fin 4) = pureMixed (2 : Fin 4) 2
        rw [h2]; simp [pureMixed]
      · change σ 1 (3 : Fin 4) = pureMixed (2 : Fin 4) 3
        rw [h3]; simp [pureMixed]
  refine ⟨key σ, fun hσ => ?_⟩
  have : ∀ i, Nonempty (S2 2 4 i) := fun i => ⟨⟨0, by fin_cases i <;> simp⟩⟩
  obtain ⟨τ, hτ⟩ := exercise_8_F_3 game1
  rw [hσ, ← key τ hτ]
  exact hτ

/-- **Claim** (Tirole, p. 446), in Tirole's form: the unique limit of `ε`-perfect equilibria of
the normal form of Game 1 is `(R, a₂³)`. -/
theorem claim_11_6_g_tirole (σ : (i : Fin 2) → S2 2 4 i → ℝ) :
    IsTTHP game1 σ ↔ σ = mp (pureMixed (1 : Fin 2)) (pureMixed (2 : Fin 4)) :=
  (isTTHP_iff_isTHP game1 σ).trans (claim_11_6_g σ)

/-! ### §11.6.2.1 The signalling game -/

/-- **Model** (Tirole, §11.6.2.1, p. 447). The signalling game: player 1 (the leader, or sender)
knows his own type `t₁ ∈ T₁` and chooses `a₁ ∈ A₁`; player 2 (the follower, or receiver), whose
type is common knowledge, observes `a₁` and chooses `a₂ ∈ A₂`; payoffs are `Π^i(a₁, a₂, t₁)`.
The prior `p₁(t₁)` is passed separately. `T₁` is finite; `A₁` and `A₂` are arbitrary types (a
continuum of education levels and wage demands is allowed). -/
structure TSigGame (T A₁ A₂ : Type*) where
  /-- The sender's payoff `Π¹(a₁, a₂, t₁)`. -/
  pay1 : A₁ → A₂ → T → ℝ
  /-- The receiver's payoff `Π²(a₁, a₂, t₁)`. -/
  pay2 : A₁ → A₂ → T → ℝ

variable {T A₁ A₂ : Type*}

/-- Tirole's signalling game as an MWG signalling game (Chapter 13, Appendix A) with a single
responder (`J = Unit`). -/
def TSigGame.toMWG (G : TSigGame T A₁ A₂) : SignalingGame T A₁ Unit (fun _ => A₂) where
  u1 a s t := G.pay1 a (s ()) t
  u _ a s t := G.pay2 a (s ()) t

/-- **Definition 1, (11.16)** (Tirole, p. 447). `a₁` is weakly dominated by `a₁'` for type `t₁`:
`Π¹(a₁, a₂, t₁) ≤ Π¹(a₁', a₂', t₁)` for all `a₂, a₂' ∈ A₂`, with at least one strict inequality
for some `(a₂, a₂')`. -/
def TSigGame.WeakDomBy (G : TSigGame T A₁ A₂) (a a' : A₁) (t : T) : Prop :=
  (∀ a₂ a₂', G.pay1 a a₂ t ≤ G.pay1 a' a₂' t) ∧ ∃ a₂ a₂', G.pay1 a a₂ t < G.pay1 a' a₂' t

/-- **Definition 1** (Tirole, p. 447). `a₁` is weakly dominated for type `t₁` if it is weakly
dominated by some action `a₁'` for `t₁`. -/
def TSigGame.WeakDom (G : TSigGame T A₁ A₂) (a : A₁) (t : T) : Prop :=
  ∃ a', G.WeakDomBy a a' t

/-- **Definition** (Tirole, p. 447). `J = {t₁ ∈ T₁ | a₁ is weakly dominated for type t₁}`. -/
def TSigGame.domTypes (G : TSigGame T A₁ A₂) (a : A₁) : Set T :=
  {t | G.WeakDom a t}

/-- The equilibrium payoff `Π^{1*}(t₁) = Π¹(a₁*(t₁), a₂*(a₁*(t₁)), t₁)` of type `t₁`. -/
def TSigGame.eqPay (G : TSigGame T A₁ A₂) (aS : T → A₁) (sS : A₁ → A₂) (t : T) : ℝ :=
  G.pay1 (aS t) (sS (aS t)) t

variable [Fintype T]

/-- The receiver's expected payoff `∑_{t₁} p̃₁(t₁)Π²(a₁, a₂, t₁)` under the belief `p̃₁`. -/
def TSigGame.expPay2 (G : TSigGame T A₁ A₂) (μ : T → ℝ) (a : A₁) (a₂ : A₂) : ℝ :=
  ∑ t, μ t * G.pay2 a a₂ t

/-- **Definition** (Tirole, p. 447).
`BR(p̃₁, a₁) = argmax_{a₂ ∈ A₂} ∑_{t₁ ∈ T₁} p̃₁(t₁)Π²(a₁, a₂, t₁)`. -/
def TSigGame.BR (G : TSigGame T A₁ A₂) (μ : T → ℝ) (a : A₁) : Set A₂ :=
  {a₂ | ∀ b, G.expPay2 μ a b ≤ G.expPay2 μ a a₂}

/-- **Definition** (Tirole, p. 448). `BR(I, a₁) = ⋃_{p̃₁ : p̃₁(I) = 1} BR(p̃₁, a₁)`: player 2's best
responses when his beliefs put all the weight on `I` (`isBeliefOn_iff_mass`). -/
def TSigGame.BRon (G : TSigGame T A₁ A₂) (K : Set T) (a : A₁) : Set A₂ :=
  {a₂ | ∃ μ, SignalingGame.IsBeliefOn K μ ∧ a₂ ∈ G.BR μ a}

open Classical in
/-- **p. 448.** A belief puts all the weight on `I` (`p̃₁(I) = 1`) iff it is concentrated on `I`
(MWG's `IsBeliefOn`). -/
theorem isBeliefOn_iff_mass (K : Set T) (μ : T → ℝ) :
    SignalingGame.IsBeliefOn K μ ↔
      (∀ t, 0 ≤ μ t) ∧ ∑ t, μ t = 1 ∧ ∑ t ∈ Finset.univ.filter (· ∈ K), μ t = 1 := by
  constructor
  · rintro ⟨h0, h1, hs⟩
    refine ⟨h0, h1, ?_⟩
    rw [← h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rfl
    · exact (le_antisymm (not_lt.1 fun hp => ht (hs t hp)) (h0 t)).symm
  · rintro ⟨h0, h1, hK⟩
    refine ⟨h0, h1, fun t ht => ?_⟩
    by_contra hn
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K) μ
    rw [h1, hK] at hsplit
    have hz : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ K), μ x = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => h0 x)).1 hz t (by simp [hn])
    linarith

/-- The responder's Nash condition in MWG's response game is Tirole's best response. -/
theorem toMWG_nash_iff (G : TSigGame T A₁ A₂) (a : A₁) (μ : T → ℝ) (s : (j : Unit) → A₂) :
    IsNashEquilibrium (G.toMWG.responseGame a μ) s ↔ s () ∈ G.BR μ a := by
  constructor
  · intro h b
    simpa [SignalingGame.responseGame, TSigGame.toMWG, TSigGame.expPay2] using h () b
  · intro h j b
    cases j
    simpa [SignalingGame.responseGame, TSigGame.toMWG, TSigGame.expPay2] using h b

/-- **Bridge** (Tirole, p. 448; MWG p. 469). `BR(I, a₁)` is MWG's set `S*(I, a₁)` of equilibrium
responses to beliefs concentrated on `I`. -/
theorem mem_eqResponses_iff (G : TSigGame T A₁ A₂) (K : Set T) (a : A₁)
    (s : (j : Unit) → A₂) : s ∈ G.toMWG.eqResponses K a ↔ s () ∈ G.BRon K a := by
  constructor
  · rintro ⟨μ, hμ, hN⟩
    exact ⟨μ, hμ, (toMWG_nash_iff G a μ s).1 hN⟩
  · rintro ⟨μ, hμ, hN⟩
    exact ⟨μ, hμ, (toMWG_nash_iff G a μ s).2 hN⟩

open Classical in
/-- **(B)** (Tirole, p. 447). The posterior `ν = p̃₁(· | a₁)` is derived from the prior `p₁` and
the sender's strategy `a₁*(·)` by Bayes' rule "when applicable", i.e. when some type plays `a₁`. -/
def sigBayesAt (p : T → ℝ) (aS : T → A₁) (a : A₁) (ν : T → ℝ) : Prop :=
  (∃ t', aS t' = a) → ∀ t,
    ν t * ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' = if aS t = a then p t else 0

/-- **Definition** (Tirole, p. 447). A perfect Bayesian equilibrium of the signalling game:
strategies `a₁*(t₁)`, `a₂*(a₁)` and posterior beliefs `p̃₁(t₁ | a₁)` with
(P₁) `a₂*(a₁) ∈ argmax_{a₂} ∑_{t₁} p̃₁(t₁ | a₁)Π²(a₁, a₂, t₁)`,
(P₂) `a₁*(t₁) ∈ argmax_{a₁} Π¹(a₁, a₂*(a₁), t₁)`, and
(B) the posteriors are probability distributions derived by Bayes' rule when applicable.
Pure strategies; mixed sender strategies are in `TSigGame.IsSigHybridPBE`. -/
def TSigGame.IsSigPBE (G : TSigGame T A₁ A₂) (p : T → ℝ) (aS : T → A₁) (sS : A₁ → A₂)
    (μ : A₁ → T → ℝ) : Prop :=
  (∀ a, sS a ∈ G.BR (μ a) a) ∧ (∀ t a, G.pay1 a (sS a) t ≤ G.pay1 (aS t) (sS (aS t)) t) ∧
    (∀ a, SignalingGame.IsBeliefOn Set.univ (μ a)) ∧ ∀ a, sigBayesAt p aS a (μ a)

/-- **Bridge** (Tirole, p. 447; MWG Chapter 13, Appendix A, p. 468). Tirole's PBE of the
signalling game is MWG's (pure strategy) perfect Bayesian equilibrium of the signalling game. -/
theorem isSigPBE_iff_mwg (G : TSigGame T A₁ A₂) (p : T → ℝ) (aS : T → A₁) (sS : A₁ → A₂)
    (μ : A₁ → T → ℝ) : G.IsSigPBE p aS sS μ ↔ G.toMWG.IsPBE p aS (fun a _ => sS a) μ := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, fun a θ ha => h4 a ha θ,
      fun a => ⟨h3 a, (toMWG_nash_iff G a (μ a) _).2 (h1 a)⟩⟩
  · rintro ⟨h2, h4, h13⟩
    exact ⟨fun a => (toMWG_nash_iff G a (μ a) _).1 (h13 a).2, h2, fun a => (h13 a).1,
      fun a ha θ => h4 a θ ha⟩

/-- In a PBE, the response to every action is a potential best reaction: `a₂*(a₁) ∈ BR(T₁, a₁)`. -/
theorem TSigGame.IsSigPBE.mem_BRon {G : TSigGame T A₁ A₂} {p : T → ℝ} {aS : T → A₁}
    {sS : A₁ → A₂} {μ : A₁ → T → ℝ} (h : G.IsSigPBE p aS sS μ) (a : A₁) :
    sS a ∈ G.BRon Set.univ a :=
  ⟨μ a, h.2.2.1 a, h.1 a⟩

/-- **Claim** (Tirole, p. 447): "if `a₁` is not part of player 1's optimal strategy for some
type, observing `a₁` is a zero-probability event and Bayes' rule does not pin down posterior
beliefs. Any posterior beliefs are then admissible." -/
theorem claim_11_6_offpath (p : T → ℝ) (aS : T → A₁) {a : A₁} (hoff : ∀ t, aS t ≠ a)
    (ν : T → ℝ) : sigBayesAt p aS a ν :=
  fun ⟨t', ht'⟩ => absurd ht' (hoff t')

open Classical in
/-- **Claim** (Tirole, p. 447). On the equilibrium path (and with a positive prior) Bayes' rule
determines the posterior: `p̃₁(t₁ | a₁) = p₁(t₁)/∑_{t₁' : a₁*(t₁') = a₁} p₁(t₁')` if
`a₁*(t₁) = a₁`, and `0` otherwise. -/
theorem claim_11_6_onpath {p : T → ℝ} (hp : ∀ t, 0 < p t) {aS : T → A₁} {a : A₁}
    (ha : ∃ t', aS t' = a) {ν : T → ℝ} (h : sigBayesAt p aS a ν) (t : T) :
    ν t = (if aS t = a then p t else 0) /
      ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' := by
  obtain ⟨t', ht'⟩ := ha
  have hpos : 0 < ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' :=
    Finset.sum_pos (fun x _ => hp x) ⟨t', by simp [ht']⟩
  rw [eq_div_iff hpos.ne']
  exact h ⟨t', ht'⟩ t

/-- **Definition** (Tirole, p. 447: "this notation allows a mixed strategy"). A PBE in which the
sender may mix over finitely many messages (`σ(t₁)(a₁)` is the probability that type `t₁` sends
`a₁`) and the receiver plays a pure strategy: every message sent with positive probability is
optimal, and the posteriors satisfy Bayes' rule
`p̃₁(t₁ | a₁)∑_{t₁'} p₁(t₁')σ(t₁')(a₁) = p₁(t₁)σ(t₁)(a₁)` (vacuous when `a₁` is not sent). -/
def TSigGame.IsSigHybridPBE (G : TSigGame T A₁ A₂) (p : T → ℝ) (σ : T → A₁ → ℝ)
    (sS : A₁ → A₂) (μ : A₁ → T → ℝ) : Prop :=
  (∀ t a, 0 ≤ σ t a) ∧ (∃ M : Finset A₁, ∀ t, (∀ a ∉ M, σ t a = 0) ∧ ∑ a ∈ M, σ t a = 1) ∧
    (∀ a, sS a ∈ G.BR (μ a) a) ∧
    (∀ t a, 0 < σ t a → ∀ a', G.pay1 a' (sS a') t ≤ G.pay1 a (sS a) t) ∧
    (∀ a, SignalingGame.IsBeliefOn Set.univ (μ a)) ∧
    ∀ a t, μ a t * ∑ t', p t' * σ t' a = p t * σ t a

open Classical in
/-- A pure-strategy PBE is a PBE with (degenerate) mixed sender strategies. -/
theorem isSigHybridPBE_of_pure {G : TSigGame T A₁ A₂} {p : T → ℝ} {aS : T → A₁}
    {sS : A₁ → A₂} {μ : A₁ → T → ℝ} (h : G.IsSigPBE p aS sS μ) :
    G.IsSigHybridPBE p (fun t a => if aS t = a then 1 else 0) sS μ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun t a => by beta_reduce; split_ifs <;> norm_num,
    ⟨Finset.univ.image aS, fun t => ⟨fun a ha => ?_, ?_⟩⟩, h1, fun t a ha a' => ?_, h3,
    fun a t => ?_⟩
  · have : aS t ≠ a := fun he => ha (he ▸ Finset.mem_image_of_mem aS (Finset.mem_univ t))
    simp [this]
  · rw [Finset.sum_ite_eq]
    simp
  · have : aS t = a := by
      by_contra hne
      simp [hne] at ha
    subst this
    exact h2 t a'
  · by_cases ha : ∃ t', aS t' = a
    · have hs : ∑ t', p t' * (if aS t' = a then (1 : ℝ) else 0) =
          ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t' _ => ?_
        split_ifs <;> simp
      rw [hs, h4 a ha t]
      by_cases hc : aS t = a <;> simp [hc]
    · push Not at ha
      simp [ha]

/-! ### Remark 3: consistency has no bite in the signalling game -/

open Classical in
/-- **Remark 3** (Tirole, p. 446; Kreps-Wilson consistency, MWG Definition 9.C.4(ii), on the
signalling game with finitely many messages). The assessment (sender strategy `a₁*`, beliefs
`p̃₁`) is the limit of totally mixed sender strategies whose Bayes posteriors converge to the
beliefs. -/
def IsSigConsistent [Fintype A₁] (p : T → ℝ) (aS : T → A₁)
    (μ : A₁ → T → ℝ) : Prop :=
  ∃ σs : ℕ → T → A₁ → ℝ, (∀ n t a, 0 < σs n t a) ∧ (∀ n t, ∑ a, σs n t a = 1) ∧
    (∀ t a, Tendsto (fun n => σs n t a) atTop (𝓝 (if aS t = a then 1 else 0))) ∧
    ∀ a t, Tendsto (fun n => p t * σs n t a / ∑ t', p t' * σs n t' a) atTop (𝓝 (μ a t))

open Classical in
/-- **Remark 3** (Tirole, p. 446): "it is easy to see that in the signaling game studied in
subsection 11.6.2.1 this consistency criterion has no bite". With a positive prior, every PBE
assessment of a signalling game with finitely many messages is consistent: off the path the
trembles `δ(p̃₁(t₁ | a₁) + δ)/p₁(t₁)` (normalised) generate exactly the chosen posterior in the
limit, on the path Bayes' rule already holds. -/
theorem remark_11_6_3 [Fintype A₁] {G : TSigGame T A₁ A₂} {p : T → ℝ}
    {aS : T → A₁} {sS : A₁ → A₂} {μ : A₁ → T → ℝ} (hp : ∀ t, 0 < p t)
    (h : G.IsSigPBE p aS sS μ) : IsSigConsistent p aS μ := by
  obtain ⟨-, -, hμ, hB⟩ := h
  set v : ℝ → T → A₁ → ℝ := fun δ t a => if aS t = a then 1 else δ * (μ a t + δ) / p t
    with hvdef
  set Z : ℝ → T → ℝ := fun δ t => ∑ a, v δ t a with hZdef
  set σ : ℝ → T → A₁ → ℝ := fun δ t a => v δ t a / Z δ t with hσdef
  set δs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδsdef
  have hδpos : ∀ n, 0 < δs n := fun n => by positivity
  have hδ0 : Tendsto δs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv0 : ∀ t a, v 0 t a = if aS t = a then 1 else 0 := fun t a => by
    simp only [hvdef]
    split_ifs <;> simp
  have hZ0 : ∀ t, Z 0 t = 1 := fun t => by
    simp only [hZdef, hv0]
    rw [Finset.sum_ite_eq]
    simp
  have hvpos : ∀ δ, 0 < δ → ∀ t a, 0 < v δ t a := by
    intro δ hδ t a
    simp only [hvdef]
    split_ifs
    · exact one_pos
    · exact div_pos (mul_pos hδ (by linarith [(hμ a).1 t])) (hp t)
  have hZpos : ∀ δ, 0 < δ → ∀ t, 0 < Z δ t := fun δ hδ t =>
    Finset.sum_pos (fun a _ => hvpos δ hδ t a) ⟨aS t, Finset.mem_univ _⟩
  have hvc : ∀ t a, Continuous fun δ => v δ t a := by
    intro t a
    simp only [hvdef]
    split_ifs
    · exact continuous_const
    · fun_prop
  have hZt : ∀ t, Tendsto (fun n => Z (δs n) t) atTop (𝓝 1) := fun t => by
    have := ((continuous_finsetSum Finset.univ fun a _ => hvc t a).tendsto 0).comp hδ0
    rw [← hZ0 t]
    exact this
  have hσt : ∀ t a, Tendsto (fun n => σ (δs n) t a) atTop (𝓝 (if aS t = a then 1 else 0)) := by
    intro t a
    have h1 : Tendsto (fun n => v (δs n) t a) atTop (𝓝 (v 0 t a)) :=
      ((hvc t a).tendsto 0).comp hδ0
    have := h1.div (hZt t) one_ne_zero
    rw [hv0, div_one] at this
    exact this
  refine ⟨fun n => σ (δs n), fun n t a => div_pos (hvpos _ (hδpos n) t a)
    (hZpos _ (hδpos n) t), fun n t => ?_, hσt, fun a t => ?_⟩
  · simp only [hσdef]
    rw [← Finset.sum_div, div_self (hZpos _ (hδpos n) t).ne']
  · by_cases ha : ∃ t', aS t' = a
    · -- on the path: Bayes' rule
      have hnum : Tendsto (fun n => p t * σ (δs n) t a) atTop
          (𝓝 (p t * if aS t = a then 1 else 0)) := tendsto_const_nhds.mul (hσt t a)
      have hden : Tendsto (fun n => ∑ t', p t' * σ (δs n) t' a) atTop
          (𝓝 (∑ t', p t' * if aS t' = a then 1 else 0)) :=
        tendsto_finsetSum _ fun t' _ => tendsto_const_nhds.mul (hσt t' a)
      have hs : ∑ t', p t' * (if aS t' = a then (1 : ℝ) else 0) =
          ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t' _ => ?_
        split_ifs <;> simp
      obtain ⟨t₀, ht₀⟩ := ha
      have hpos : 0 < ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' :=
        Finset.sum_pos (fun x _ => hp x) ⟨t₀, by simp [ht₀]⟩
      have hlim := hnum.div hden (by rw [hs]; exact hpos.ne')
      have hval : (p t * if aS t = a then 1 else 0) / ∑ t', p t' * (if aS t' = a then 1 else 0)
          = μ a t := by
        rw [hs, eq_comm, eq_div_iff hpos.ne', hB a ⟨t₀, ht₀⟩ t]
        split_ifs <;> simp
      rw [hval] at hlim
      exact hlim
    · -- off the path: the trembles reproduce `μ(· | a)`
      push Not at ha
      set g : ℝ → T → ℝ := fun δ t' => (μ a t' + δ) / Z δ t' with hgdef
      have hterm : ∀ n t', p t' * σ (δs n) t' a = δs n * g (δs n) t' := by
        intro n t'
        have h1 := (hp t').ne'
        have h2 := (hZpos _ (hδpos n) t').ne'
        simp only [hσdef, hvdef, hgdef, ha t', ↓reduceIte]
        field_simp
      have heq : ∀ n, p t * σ (δs n) t a / ∑ t', p t' * σ (δs n) t' a =
          g (δs n) t / ∑ t', g (δs n) t' := by
        intro n
        rw [Finset.sum_congr rfl fun t' _ => hterm n t', hterm n t, ← Finset.mul_sum,
          mul_div_mul_left _ _ (hδpos n).ne']
      have hgt : ∀ t', Tendsto (fun n => g (δs n) t') atTop (𝓝 (μ a t')) := by
        intro t'
        have := ((tendsto_const_nhds (x := μ a t')).add hδ0).div (hZt t') one_ne_zero
        rw [add_zero, div_one] at this
        exact this
      have hlim := (hgt t).div (tendsto_finsetSum _ fun t' _ => hgt t')
        (by rw [(hμ a).2.1]; exact one_ne_zero)
      rw [(hμ a).2.1, div_one] at hlim
      exact hlim.congr fun n => (heq n).symm

/-! ### Elimination of weakly dominated strategies (Definition 1) -/

omit [Fintype T] in
/-- **Definition 1, (11.16)** (Tirole, p. 447), bridged to MWG (13.AA.1) (p. 468): MWG's strict
dominance for type `t₁` (every payoff from `a₁'` exceeds every payoff from `a₁`) is (11.16) with
all inequalities strict. -/
theorem eq_11_16_strict (G : TSigGame T A₁ A₂) (a : A₁) (t : T) :
    G.toMWG.DominatedFor (fun _ => Set.univ) a t ↔
      ∃ a', ∀ a₂ a₂', G.pay1 a a₂ t < G.pay1 a' a₂' t := by
  constructor
  · rintro ⟨a', h⟩
    exact ⟨a', fun a₂ a₂' => h (fun _ => a₂) trivial (fun _ => a₂') trivial⟩
  · rintro ⟨a', h⟩
    exact ⟨a', fun s _ s' _ => h (s ()) (s' ())⟩

omit [Fintype T] in
/-- **Definition 1, (11.16)** (Tirole, p. 447). An action strictly dominated for `t₁` in MWG's
sense (13.AA.1) is weakly dominated for `t₁` in Tirole's sense. -/
theorem eq_11_16 [Nonempty A₂] {G : TSigGame T A₁ A₂} {a : A₁} {t : T}
    (h : G.toMWG.DominatedFor (fun _ => Set.univ) a t) : G.WeakDom a t := by
  obtain ⟨a', ha'⟩ := (eq_11_16_strict G a t).1 h
  obtain ⟨b⟩ := ‹Nonempty A₂›
  exact ⟨a', fun a₂ a₂' => (ha' a₂ a₂').le, b, b, ha' b b⟩

/-- A one-type, two-message, two-response signalling game used for counterexamples: the
sender's payoff is `1` at `(true, true)` and `0` otherwise; the receiver strictly prefers the
response `false`. -/
def exSig : TSigGame Unit Bool Bool where
  pay1 a b _ := if a = true ∧ b = true then 1 else 0
  pay2 _ b _ := if b = true then 0 else 1

/-- In `exSig` the only potential best reaction is `false`. -/
theorem exSig_mem_BRon {K : Set Unit} {a b : Bool} (h : b ∈ exSig.BRon K a) : b = false := by
  obtain ⟨μ, ⟨-, h1, -⟩, hb⟩ := h
  have hμ : μ () = 1 := by simpa using h1
  have := hb false
  cases b
  · rfl
  · norm_num [TSigGame.expPay2, exSig, hμ] at this

/-- In `exSig`, `false` is a best reaction to every message. -/
theorem exSig_false_mem_BRon (a : Bool) : false ∈ exSig.BRon Set.univ a :=
  ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp, fun _ _ => trivial⟩,
    fun b => by cases b <;> simp [TSigGame.expPay2, exSig]⟩

/-- **Definition 1** (Tirole, p. 447) is weaker than MWG's (13.AA.1): in `exSig` the message
`false` is weakly dominated by `true` (`0 ≤ Π¹(true, a₂')`, strictly for `a₂' = true`) but not
strictly dominated. -/
theorem eq_11_16_not_strict :
    exSig.WeakDomBy false true () ∧
      ¬ exSig.toMWG.DominatedFor (fun _ => Set.univ) false () := by
  refine ⟨⟨fun a₂ a₂' => ?_, false, true, by simp [exSig]⟩, ?_⟩
  · cases a₂ <;> cases a₂' <;> simp [exSig]
  · rw [eq_11_16_strict]
    rintro ⟨a', h⟩
    have := h false false
    cases a' <;> simp [exSig] at this

open Classical in
/-- **p. 447.** For a probability belief, the "reasonable" restriction
`∑_{t₁ ∈ J} p̃₁(t₁ | a₁) = 0` says exactly that the belief has support in `T₁ − J`. -/
theorem sig_reasonable_iff {μ : T → ℝ} (hμ : ∀ t, 0 ≤ μ t) (J : Set T) :
    ∑ t ∈ Finset.univ.filter (· ∈ J), μ t = 0 ↔ ∀ t, 0 < μ t → t ∉ J := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ => hμ t]
  constructor
  · intro h t ht hJ
    have := h t (by simp [hJ])
    linarith
  · intro h t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact le_antisymm (not_lt.1 fun hp => h t hp ht) (hμ t)

open Classical in
/-- **p. 448** ("`T₁ − J` may be empty"). If `a₁` is weakly dominated for every type, no
probability belief satisfies the reasonable restriction. -/
theorem claim_11_6_reasonable_empty (G : TSigGame T A₁ A₂) (a : A₁)
    (hJ : G.domTypes a = Set.univ) :
    ¬ ∃ μ : T → ℝ, SignalingGame.IsBeliefOn Set.univ μ ∧
      ∑ t ∈ Finset.univ.filter (· ∈ G.domTypes a), μ t = 0 := by
  rintro ⟨μ, ⟨-, h1, -⟩, h0⟩
  simp only [hJ, Set.mem_univ] at h0
  rw [Finset.filter_true_of_mem fun _ _ => trivial] at h0
  linarith

/-- **Definition** (Tirole, p. 448). The stronger restriction: Definition 1 with "for all `a₂`
and `a₂'` in `A₂`" replaced by "for all `a₂ ∈ BR(T₁, a₁)` and `a₂' ∈ BR(T₁, a₁')`" (the strict
inequality also for such a pair). -/
def TSigGame.WeakDomByBR (G : TSigGame T A₁ A₂) (a a' : A₁) (t : T) : Prop :=
  (∀ a₂ ∈ G.BRon Set.univ a, ∀ a₂' ∈ G.BRon Set.univ a', G.pay1 a a₂ t ≤ G.pay1 a' a₂' t) ∧
    ∃ a₂ ∈ G.BRon Set.univ a, ∃ a₂' ∈ G.BRon Set.univ a', G.pay1 a a₂ t < G.pay1 a' a₂' t

/-- **Claim** (Tirole, p. 448), precise form of "this increases the number of weakly dominated
strategies": the weak inequalities of Definition 1 survive the restriction to best responses,
and an action dominated with all inequalities strict stays dominated when both best-response
sets are nonempty. -/
theorem claim_11_6_stronger (G : TSigGame T A₁ A₂) (a a' : A₁) (t : T) :
    (G.WeakDomBy a a' t → ∀ a₂ ∈ G.BRon Set.univ a, ∀ a₂' ∈ G.BRon Set.univ a',
      G.pay1 a a₂ t ≤ G.pay1 a' a₂' t) ∧
    ((∀ a₂ a₂', G.pay1 a a₂ t < G.pay1 a' a₂' t) → (G.BRon Set.univ a).Nonempty →
      (G.BRon Set.univ a').Nonempty → G.WeakDomByBR a a' t) := by
  refine ⟨fun h a₂ _ a₂' _ => h.1 a₂ a₂', fun h ⟨b, hb⟩ ⟨b', hb'⟩ => ⟨fun a₂ _ a₂' _ =>
    (h a₂ a₂').le, b, hb, b', hb', h b b'⟩⟩

/-- **Correction** (Tirole, p. 448). With the strict inequality of Definition 1 the restriction to
best responses need not enlarge the set of weakly dominated actions: in `exSig`, `false` is
weakly dominated (by `true`) but is not weakly dominated in the restricted sense by any action,
because the only best reaction is `false` and `Π¹(·, false) = 0`. -/
theorem claim_11_6_stronger_printed_false :
    exSig.WeakDomBy false true () ∧ ∀ a', ¬ exSig.WeakDomByBR false a' () := by
  refine ⟨eq_11_16_not_strict.1, fun a' h => ?_⟩
  obtain ⟨-, a₂, ha₂, a₂', ha₂', hlt⟩ := h
  rw [exSig_mem_BRon ha₂, exSig_mem_BRon ha₂'] at hlt
  cases a' <;> simp [exSig] at hlt

/-! ### Elimination of equilibrium weakly dominated strategies (Definition 2) -/

/-- **Definition 2, (11.16')** (Tirole, p. 448). `a₁` is equilibrium weakly dominated for type
`t₁` (given the proposed equilibrium payoffs `Π^{1*}`) if `Π¹(a₁, a₂, t₁) ≤ Π^{1*}(t₁)` for all
`a₂ ∈ BR(T₁, a₁)`, with at least one strict inequality. -/
def TSigGame.EqWeakDom (G : TSigGame T A₁ A₂) (uS : T → ℝ) (a : A₁) (t : T) : Prop :=
  (∀ a₂ ∈ G.BRon Set.univ a, G.pay1 a a₂ t ≤ uS t) ∧
    ∃ a₂ ∈ G.BRon Set.univ a, G.pay1 a a₂ t < uS t

/-- **(11.16')** (Tirole, p. 448), bridged to MWG (13.AA.3) (p. 471): MWG's equilibrium
dominance is (11.16') with all inequalities strict. -/
theorem eq_11_16_prime (G : TSigGame T A₁ A₂) (uS : T → ℝ) (a : A₁) (t : T) :
    G.toMWG.EqDominated uS a t ↔ ∀ a₂ ∈ G.BRon Set.univ a, G.pay1 a a₂ t < uS t := by
  constructor
  · intro h a₂ ha
    exact h (fun _ => a₂) ((mem_eqResponses_iff G _ a _).2 ha)
  · intro h s hs
    exact h (s ()) ((mem_eqResponses_iff G _ a s).1 hs)

/-- **(11.16')** (Tirole, p. 448). MWG's (strict) equilibrium dominance implies Tirole's when
`BR(T₁, a₁)` is nonempty (always the case in a PBE, `TSigGame.IsSigPBE.mem_BRon`). -/
theorem eq_11_16_prime_of_mwg {G : TSigGame T A₁ A₂} {uS : T → ℝ} {a : A₁} {t : T}
    (h : G.toMWG.EqDominated uS a t) (hne : (G.BRon Set.univ a).Nonempty) :
    G.EqWeakDom uS a t := by
  have h' := (eq_11_16_prime G uS a t).1 h
  obtain ⟨b, hb⟩ := hne
  exact ⟨fun a₂ ha => (h' a₂ ha).le, b, hb, h' b hb⟩

/-- **Claim** (Tirole, p. 448): "a weakly dominated strategy is automatically an equilibrium
weakly dominated strategy" — the weak inequalities. In a PBE, if `a₁` is weakly dominated by
`a₁'` for `t₁`, then `Π¹(a₁, a₂, t₁) ≤ Π¹(a₁', a₂*(a₁'), t₁) ≤ Π^{1*}(t₁)` for every `a₂`. -/
theorem claim_11_6_h {G : TSigGame T A₁ A₂} {p : T → ℝ} {aS : T → A₁} {sS : A₁ → A₂}
    {μ : A₁ → T → ℝ} (h : G.IsSigPBE p aS sS μ) {a a' : A₁} {t : T}
    (hd : G.WeakDomBy a a' t) (a₂ : A₂) : G.pay1 a a₂ t ≤ G.eqPay aS sS t :=
  (hd.1 a₂ (sS a')).trans (h.2.1 t a')

/-- **Claim** (Tirole, p. 448), with strict dominance: in a PBE an action dominated for `t₁` with
all inequalities strict is equilibrium weakly dominated for `t₁` (through MWG's
`eqDominated_of_dominated`, p. 471). -/
theorem claim_11_6_h_strict {G : TSigGame T A₁ A₂} {p : T → ℝ} {aS : T → A₁} {sS : A₁ → A₂}
    {μ : A₁ → T → ℝ} (h : G.IsSigPBE p aS sS μ) {a a' : A₁} {t : T}
    (hd : ∀ a₂ a₂', G.pay1 a a₂ t < G.pay1 a' a₂' t) : G.EqWeakDom (G.eqPay aS sS) a t := by
  have hmwg := (isSigPBE_iff_mwg G p aS sS μ).1 h
  have hdom : G.toMWG.DominatedFor (G.toMWG.eqResponses Set.univ) a t :=
    ⟨a', fun s _ s' _ => hd (s ()) (s' ())⟩
  exact eq_11_16_prime_of_mwg (SignalingGame.eqDominated_of_dominated hmwg hdom)
    ⟨sS a, h.mem_BRon a⟩

/-- **Correction** (Tirole, p. 448). A weakly dominated action need not be equilibrium weakly
dominated: in `exSig` with the PBE "send `true`, respond `false`" (equilibrium payoff `0`), the
off-path message `false` is weakly dominated (Definition 1) but `Π¹(false, a₂) = 0` for the only
best reaction `a₂ = false`, so no strict inequality in (11.16') holds. -/
theorem claim_11_6_h_printed_false :
    exSig.IsSigPBE (fun _ => 1) (fun _ => true) (fun _ => false) (fun _ _ => 1) ∧
      (∀ t, (fun _ : Unit => true) t ≠ false) ∧ exSig.WeakDom false () ∧
      ¬ exSig.EqWeakDom (exSig.eqPay (fun _ => true) (fun _ => false)) false () := by
  refine ⟨⟨fun a b => ?_, fun t a => ?_, fun a => ⟨fun _ => zero_le_one, by simp,
    fun _ _ => trivial⟩, fun a _ t => ?_⟩, fun _ h => by simp at h,
    ⟨true, eq_11_16_not_strict.1⟩, ?_⟩
  · cases b <;> simp [TSigGame.expPay2, exSig]
  · simp [exSig]
  · cases a <;> simp
  · rintro ⟨-, a₂, ha₂, hlt⟩
    rw [exSig_mem_BRon ha₂] at hlt
    simp [exSig, TSigGame.eqPay] at hlt

/-! ### The intuitive criterion: (11.17) -/

/-- **(11.17)** (Tirole, p. 448; Cho and Kreps 1987). For all `a₂ ∈ BR(T₁ − J, a₁)` there is a
type `t₁ ∈ T₁ − J` with `Π¹(a₁, a₂, t₁) > Π^{1*}(t₁)`. -/
def TSigGame.CKCond (G : TSigGame T A₁ A₂) (uS : T → ℝ) (a : A₁) (J : Set T) : Prop :=
  ∀ a₂ ∈ G.BRon Jᶜ a, ∃ t ∉ J, uS t < G.pay1 a a₂ t

/-- **The intuitive criterion as printed** (Tirole, p. 448). The PBE with equilibrium payoffs
`Π^{1*}` and sender strategy `a₁*` fails it if there are an off-the-equilibrium-path action `a₁`
and a set `J` of types for all of which `a₁` is equilibrium weakly dominated, such that (11.17)
holds. -/
def TSigGame.FailsICPrinted (G : TSigGame T A₁ A₂) (uS : T → ℝ) (aS : T → A₁) : Prop :=
  ∃ a, (∀ t, aS t ≠ a) ∧ ∃ J : Set T, (∀ t ∈ J, G.EqWeakDom uS a t) ∧ G.CKCond uS a J

/-- **The intuitive criterion, corrected** (Tirole, p. 448; Cho and Kreps 1987): as printed, but
with `T₁ − J` nonempty. -/
def TSigGame.FailsIC (G : TSigGame T A₁ A₂) (uS : T → ℝ) (aS : T → A₁) : Prop :=
  ∃ a, (∀ t, aS t ≠ a) ∧ ∃ J : Set T, (∃ t, t ∉ J) ∧ (∀ t ∈ J, G.EqWeakDom uS a t) ∧
    G.CKCond uS a J

/-- **The intuitive criterion for hybrid PBE** (Tirole, p. 450, footnote 35: "duplicate the
reasoning used above"). A PBE with (mixed) sender strategy `σ` and equilibrium payoffs `uS`
fails the criterion if there are an action `a₁` sent by no type (`σ(t₁)(a₁) = 0`) and a set `J`
with `T₁ − J ≠ ∅`, `a₁` equilibrium weakly dominated for every type in `J`, and (11.17). For a
pure strategy this is `TSigGame.FailsIC` (`failsICHybrid_pure_iff`). -/
def TSigGame.FailsICHybrid (G : TSigGame T A₁ A₂) (uS : T → ℝ) (σ : T → A₁ → ℝ) :
    Prop :=
  ∃ a, (∀ t, σ t a = 0) ∧ ∃ J : Set T, (∃ t, t ∉ J) ∧ (∀ t ∈ J, G.EqWeakDom uS a t) ∧
    G.CKCond uS a J

/-- In a hybrid PBE each type's equilibrium payoff `Π^{1*}(t₁)` is well defined: it is the
payoff of every action the type sends with positive probability. -/
theorem TSigGame.IsSigHybridPBE.exists_eqPay {G : TSigGame T A₁ A₂} {p : T → ℝ}
    {σ : T → A₁ → ℝ} {sS : A₁ → A₂} {μ : A₁ → T → ℝ}
    (h : G.IsSigHybridPBE p σ sS μ) :
    ∃ uS : T → ℝ, ∀ t a, 0 < σ t a → uS t = G.pay1 a (sS a) t := by
  obtain ⟨h0, ⟨M, hM⟩, -, hopt, -, -⟩ := h
  have hex : ∀ t, ∃ a, 0 < σ t a := by
    intro t
    by_contra hno
    push Not at hno
    have := Finset.sum_nonpos fun a (_ : a ∈ M) => hno a
    linarith [(hM t).2]
  choose m hm using hex
  exact ⟨fun t => G.pay1 (m t) (sS (m t)) t, fun t a ha =>
    le_antisymm (hopt t a ha (m t)) (hopt t (m t) (hm t) a)⟩

open Classical in
/-- For a pure sender strategy the hybrid criterion is `TSigGame.FailsIC`. -/
theorem failsICHybrid_pure_iff (G : TSigGame T A₁ A₂) (uS : T → ℝ) (aS : T → A₁) :
    G.FailsICHybrid uS (fun t a => if aS t = a then 1 else 0) ↔ G.FailsIC uS aS := by
  unfold TSigGame.FailsICHybrid TSigGame.FailsIC
  have e : ∀ a, (∀ t, (if aS t = a then (1 : ℝ) else 0) = 0) ↔ ∀ t, aS t ≠ a :=
    fun a => forall_congr' fun t => by split_ifs with h <;> simp [h]
  simp only [e]

/-- **(11.17) when `T₁ − J = ∅`** (Tirole, p. 448). No belief is concentrated on the empty set,
so `BR(∅, a₁) = ∅` and (11.17) holds vacuously. -/
theorem eq_11_17_vacuous (G : TSigGame T A₁ A₂) (uS : T → ℝ) (a : A₁) :
    G.CKCond uS a Set.univ := by
  rintro a₂ ⟨μ, ⟨h0, h1, hs⟩, -⟩
  exfalso
  have : ∃ t, 0 < μ t := by
    by_contra hno
    push Not at hno
    have := Finset.sum_nonpos fun t (_ : t ∈ Finset.univ) => hno t
    linarith
  obtain ⟨t, ht⟩ := this
  exact hs t ht (Set.mem_univ t)

/-- A one-type game with two messages and one response: `true` gives `0`, `false` gives `−1`. -/
def exTriv : TSigGame Unit Bool Unit where
  pay1 a _ _ := if a = true then 0 else -1
  pay2 _ _ _ := 0

/-- In `exTriv` every response is a best reaction to beliefs on any nonempty set of types. -/
theorem exTriv_mem_BRon {K : Set Unit} (hK : () ∈ K) (a : Bool) : () ∈ exTriv.BRon K a :=
  ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp, fun t _ => by cases t; exact hK⟩,
    fun _ => by simp [TSigGame.expPay2, exTriv]⟩

/-- **Correction** (Tirole, p. 448). As printed (with `J = T₁` allowed) the intuitive criterion
eliminates every PBE of the trivial game `exTriv` (the unique equilibrium message `true`; the
off-path `false` is equilibrium dominated for the only type and (11.17) is vacuous), contradicting
the existence of an equilibrium satisfying it; with `T₁ − J ≠ ∅` the PBE passes. -/
theorem claim_11_6_ic_printed_false :
    (∀ p aS sS μ, exTriv.IsSigPBE p aS sS μ → exTriv.FailsICPrinted (exTriv.eqPay aS sS) aS) ∧
      exTriv.IsSigPBE (fun _ => 1) (fun _ => true) (fun _ => ()) (fun _ _ => 1) ∧
      ¬ exTriv.FailsIC (exTriv.eqPay (fun _ => true) (fun _ => ())) (fun _ => true) := by
  refine ⟨fun p aS sS μ h => ?_, ⟨fun a b => by simp [TSigGame.expPay2, exTriv],
    fun t a => ?_, fun a => ⟨fun _ => zero_le_one, by simp, fun _ _ => trivial⟩,
    fun a _ t => ?_⟩, ?_⟩
  · have hA : ∀ t, aS t = true := by
      intro t
      have := h.2.1 t true
      cases hc : aS t
      · norm_num [exTriv, hc] at this
      · rfl
    refine ⟨false, fun t => by simp [hA t], Set.univ, fun t _ => ⟨fun a₂ _ => ?_,
      (), exTriv_mem_BRon (Set.mem_univ _) false, ?_⟩, eq_11_17_vacuous _ _ _⟩
    · simp [exTriv, TSigGame.eqPay, hA t]
    · simp [exTriv, TSigGame.eqPay, hA t]
  · cases a <;> simp [exTriv]
  · cases a <;> simp
  · rintro ⟨a, hoff, J, ⟨t, ht⟩, -, hck⟩
    cases a
    · have hmem : () ∈ Jᶜ := by cases t; exact ht
      obtain ⟨t', -, hlt⟩ := hck () (exTriv_mem_BRon hmem false)
      norm_num [exTriv, TSigGame.eqPay] at hlt
    · exact hoff () rfl

/-- **(11.17) and the intuitive criterion** (Tirole, p. 448), bridged to MWG (13.AA.4) (p. 471).
If a PBE violates MWG's intuitive criterion at an off-path action `a₁` with `Θ**(a₁) ≠ ∅`
(MWG's `typesNotEqDominated`), then it fails Tirole's (corrected) intuitive criterion with `J` the
set of types for which `a₁` is (strictly) equilibrium dominated. -/
theorem eq_11_17 {G : TSigGame T A₁ A₂} {p : T → ℝ} {aS : T → A₁} {sS : A₁ → A₂}
    {μ : A₁ → T → ℝ} (h : G.IsSigPBE p aS sS μ) {a : A₁} (hoff : ∀ t, aS t ≠ a)
    (hne : (G.toMWG.typesNotEqDominated (G.eqPay aS sS) a).Nonempty) {θ : T}
    (hv : ∀ s ∈ G.toMWG.eqResponses (G.toMWG.icTypes (G.eqPay aS sS) a) a,
      G.eqPay aS sS θ < G.toMWG.u1 a s θ) :
    G.FailsIC (G.eqPay aS sS) aS := by
  have hic : G.toMWG.icTypes (G.eqPay aS sS) a =
      G.toMWG.typesNotEqDominated (G.eqPay aS sS) a := by
    unfold SignalingGame.icTypes
    split_ifs
    rfl
  refine ⟨a, hoff, {t | G.toMWG.EqDominated (G.eqPay aS sS) a t}, ?_, fun t ht =>
    eq_11_16_prime_of_mwg ht ⟨sS a, h.mem_BRon a⟩, fun a₂ ha₂ => ?_⟩
  · obtain ⟨t, ht⟩ := hne
    exact ⟨t, ht⟩
  · have hmem : (fun _ => a₂ : (j : Unit) → A₂) ∈
        G.toMWG.eqResponses (G.toMWG.icTypes (G.eqPay aS sS) a) a := by
      rw [hic, mem_eqResponses_iff]
      exact ha₂
    refine ⟨θ, fun hθ => ?_, hv _ hmem⟩
    obtain ⟨ν, hν, hbr⟩ := ha₂
    have hall : (fun _ => a₂ : (j : Unit) → A₂) ∈ G.toMWG.eqResponses Set.univ a :=
      (mem_eqResponses_iff G _ a _).2 ⟨ν, ⟨hν.1, hν.2.1, fun _ _ => trivial⟩, hbr⟩
    exact lt_asymm (hv _ hmem) (hθ _ hall)

/-- A two-type signalling game in which a pooling PBE fails the intuitive criterion: types
`false = L`, `true = H` (prior `½`-`½`); the message `true` (a signal) costs `3` to `L` and `1`
to `H`; the receiver guesses the type (`a₂ = true` means "`H`"), earning `1` if right, and the
sender gets `2` when judged `H`. -/
def exCK : TSigGame Bool Bool Bool where
  pay1 m r t := (if r = true then 2 else 0) - (if m = true then (if t = true then 1 else 3) else 0)
  pay2 _ r t := if r = t then 1 else 0

/-- The beliefs of the pooling PBE of `exCK`: the prior after no signal, `L` after the signal. -/
noncomputable def exCKBelief (m t : Bool) : ℝ :=
  if m = true then (if t = true then 0 else 1) else 1 / 2

/-- In `exCK` the receiver's expected payoff from guessing `b` is the probability of `b`. -/
theorem exCK_expPay2 (μ : Bool → ℝ) (m b : Bool) : exCK.expPay2 μ m b = μ b := by
  cases b <;> simp [TSigGame.expPay2, exCK]

/-- The pooling PBE of `exCK`: both types send no signal, the receiver guesses `L` after both
messages (beliefs `exCKBelief`). -/
theorem exCK_isSigPBE :
    exCK.IsSigPBE (fun _ => 1 / 2) (fun _ => false) (fun _ => false) exCKBelief := by
  refine ⟨fun a b => ?_, fun t a => ?_, fun a => ⟨fun t => ?_, ?_, fun _ _ => trivial⟩,
    fun a ha t => ?_⟩
  · rw [exCK_expPay2, exCK_expPay2]
    cases a <;> cases b <;> norm_num [exCKBelief]
  · cases a <;> cases t <;> norm_num [exCK]
  · cases a <;> cases t <;> norm_num [exCKBelief]
  · cases a <;> norm_num [exCKBelief, Fintype.sum_bool]
  · obtain ⟨t', ht'⟩ := ha
    cases a
    · simp [exCKBelief]
    · simp at ht'

/-- **(11.17)** (Tirole, p. 448), an instance of `eq_11_17`: the signal is equilibrium dominated
for `L` (it costs `3 > 2`) but not for `H`; with beliefs concentrated on `H` the receiver guesses
`H` and `H` gains (`1 > 0`). So the pooling PBE of `exCK` violates MWG's intuitive criterion
(13.AA.4) and fails Tirole's (corrected) intuitive criterion. -/
theorem eq_11_17_example :
    exCK.IsSigPBE (fun _ => 1 / 2) (fun _ => false) (fun _ => false) exCKBelief ∧
      exCK.FailsIC (exCK.eqPay (fun _ => false) (fun _ => false)) (fun _ => false) := by
  refine ⟨exCK_isSigPBE, eq_11_17 exCK_isSigPBE (a := true) (fun _ h => by simp at h)
    (θ := true) ?_ ?_⟩
  · -- `H` is not equilibrium dominated at the signal
    refine ⟨true, fun hd => ?_⟩
    have hmem : (fun _ => true : (j : Unit) → Bool) ∈ exCK.toMWG.eqResponses Set.univ true := by
      rw [mem_eqResponses_iff]
      refine ⟨fun t => if t = true then 1 else 0, ⟨fun t => ?_, by simp,
        fun _ _ => trivial⟩, fun b => ?_⟩
      · beta_reduce
        split_ifs <;> norm_num
      · rw [exCK_expPay2, exCK_expPay2]
        cases b <;> simp
    have := hd _ hmem
    norm_num [exCK, TSigGame.eqPay, TSigGame.toMWG] at this
  · -- with beliefs on `Θ**`, the receiver guesses `H` and `H` gains
    intro s hs
    have hL : exCK.toMWG.EqDominated (exCK.eqPay (fun _ => false) (fun _ => false)) true false :=
      fun s' _ => by
        cases h : s' () <;> norm_num [exCK, TSigGame.eqPay, TSigGame.toMWG, h]
    have hne : (exCK.toMWG.typesNotEqDominated
        (exCK.eqPay (fun _ => false) (fun _ => false)) true).Nonempty := by
      refine ⟨true, fun hd => ?_⟩
      have := hd (fun _ => true) ((mem_eqResponses_iff _ _ _ _).2 ⟨fun t => if t = true then 1
        else 0, ⟨fun t => by beta_reduce; split_ifs <;> norm_num, by simp,
          fun _ _ => trivial⟩, fun b => by rw [exCK_expPay2, exCK_expPay2]; cases b <;> simp⟩)
      norm_num [exCK, TSigGame.eqPay, TSigGame.toMWG] at this
    have hic : exCK.toMWG.icTypes (exCK.eqPay (fun _ => false) (fun _ => false)) true =
        exCK.toMWG.typesNotEqDominated (exCK.eqPay (fun _ => false) (fun _ => false)) true := by
      unfold SignalingGame.icTypes
      split_ifs
      rfl
    rw [hic, mem_eqResponses_iff] at hs
    obtain ⟨ν, ⟨h0, h1, hsupp⟩, hbr⟩ := hs
    have hν0 : ν false = 0 :=
      le_antisymm (not_lt.1 fun hp => hsupp false hp hL) (h0 false)
    have hν1 : ν true = 1 := by
      rw [Fintype.sum_bool, hν0] at h1
      linarith
    have hb := hbr true
    rw [exCK_expPay2, exCK_expPay2, hν1] at hb
    cases h : s ()
    · rw [h, hν0] at hb
      norm_num at hb
    · norm_num [exCK, TSigGame.eqPay, TSigGame.toMWG, h]

/-- The PBE of `exSig` (send `true`, respond `false`) as a PBE with degenerate mixed sender
strategies: `TSigGame.IsSigHybridPBE` has an instance. -/
theorem exSig_isSigHybridPBE :
    exSig.IsSigHybridPBE (fun _ => 1) (fun _ a => if true = a then 1 else 0) (fun _ => false)
      (fun _ _ => 1) := by
  convert isSigHybridPBE_of_pure claim_11_6_h_printed_false.1 using 2
  funext a
  congr

/-- **Remark 3** (Tirole, p. 446), an instance: the PBE assessment of `exSig` is consistent. -/
theorem exSig_isSigConsistent :
    IsSigConsistent (A₁ := Bool) (fun _ : Unit => 1) (fun _ => true) (fun _ _ => 1) :=
  remark_11_6_3 (fun _ => one_pos) claim_11_6_h_printed_false.1

end TIO.GameTheoryManual
