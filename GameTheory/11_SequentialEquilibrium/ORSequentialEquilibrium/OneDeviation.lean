/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.Assessment

/-!
# The one deviation property for sequential equilibrium (O&R, pp. 225 and 227)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2: Exercise 227.1 (the one
deviation property for sequential equilibrium) and the claim of p. 225 that in a game with
perfect information an assessment is a sequential equilibrium iff its strategy profile is
subgame perfect. The games are those of `Assessment` (project 10's finite game forms, MWG tree
`T = F.toMWG hfin h0 u`).

## Exercise 227.1

* **(a)** `exercise_227_1_a`: for a consistent assessment `(β, μ)` of a game with perfect
  recall (chance moves of full support), a strategy `βᵢ'` of `i`, `β' = (β₋ᵢ, βᵢ')` and two
  information sets `Iᵢ`, `Iᵢ'` of `i` such that `Iᵢ'` contains a history with a subhistory in
  `Iᵢ`: `O(β', μ | Iᵢ)(h) = O(β', μ | Iᵢ')(h) · Pr(β', μ | Iᵢ)(Iᵢ')` for every history `h`
  with a subhistory in `Iᵢ'`, where `Pr(β', μ | Iᵢ)(Iᵢ') = ∑_{h' ∈ Iᵢ'} O(β', μ | Iᵢ)(h')`
  (`condReachProb`). The proof works on the MWG tree (`mwg_factor`): along a completely mixed
  sequence `βⁿ → β` with Bayes beliefs `μⁿ → μ`, player `i`'s own move probabilities are
  replaced by a completely mixed `γⁿ → βᵢ'`; by perfect recall `i`'s own factor of the
  probability of reaching a node is constant on each of her information sets
  (`mwg_weight_eq_of_recall`, through MWG's Kuhn theorem), so the weights that `μⁿ(Iᵢ)` and
  `(βⁿ₋ᵢ, γⁿ)` put on `Iᵢ'` are proportional to `μⁿ(Iᵢ')` (`mwg_propagate`), and so are the
  limits.
* **(b)** `exercise_227_1_b`: a consistent assessment is sequentially rational iff no player
  can raise his expected payoff conditional on reaching an information set `Iᵢ` by changing
  `βᵢ(Iᵢ)` alone (`NoOneDeviationGain`). The direction ⇐ is MWG's one-shot deviation principle
  for consistent assessments (`oneShot_consistent`, proved there with the Bayes propagation of
  part (a)); a change to a sure action at a single information set is translated with
  `cont_update_dirac`.

## Perfect information (claim 12.2.m, p. 225)

For `ofChance B` (a game with perfect information and chance moves; every information set a
singleton, `ofChance_perfectInformation`):

* `claim_12_2_m_spne`: if `(β, μ)` is a sequential equilibrium then `β` is a subgame perfect
  equilibrium (MWG's `IsSPNE` on `T`); no hypothesis on chance is needed (sequential
  rationality at the singleton information sets is one-shot optimality, MWG's
  `isSPNE_iff_oneShotOptimal`).
* `claim_12_2_m_of_spne`: conversely, with chance moves of full support, if `β` is subgame
  perfect and `μ` is the (unique) belief system then `(β, μ)` is a sequential equilibrium:
  every behavioral profile with these beliefs is consistent
  (`mwg_isConsistent_of_perfectInformation`).
* `claim_12_2_m`: the equivalence, under `ChanceFullSupport`.
* `claim_12_2_m_pure`: for a profile `s` of pure strategies, `(s, μ)` is a sequential
  equilibrium iff `μ` is the belief system and `s` is a subgame perfect equilibrium of the
  game with chance moves of project 05 (`ChanceGame.IsSubgamePerfect`, Definition 97.2 with
  chance moves, §6.3.1; the preferences over lotteries are the expected payoffs of `u`).
  Through MWG's one-shot optimality, `cont_pure_eq_expectFrom` (MWG continuation payoffs are
  project 05's recursive expected payoffs `expectFrom`) and project 05's one deviation property
  `exercise_102_1_1` (Lemma 98.2 with chance moves).

## Departures

* As everywhere in this project, chance moves have full support (`ChanceFullSupport`) where
  consistency is used: Exercise 227.1 (a), (b) and the direction SPE ⇒ SE of claim 12.2.m (see
  docs/corrections.md).
* Part (a) is proved for every history with a subhistory in `Iᵢ'`, not only terminal ones.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.NoncooperativeGames.ExtensiveForm MWG.DynamicGames Function Filter Topology

variable {N A : Type*}

/-! ### Player `i`'s own factor of reach probabilities (MWG trees) -/

/-- The probability of reaching a node factorises into player `i`'s own move probabilities
(`weight (some i) g`) and those of everybody else (the profile with `i`'s moves replaced by
`1`). -/
theorem mwg_reach_update {I H : Type*} [DecidableEq I] (G : ExtensiveForm I A H)
    (Φ : I → H → A → ℝ) (i : I) (g : H → A → ℝ) (x : List A) :
    G.reach (G.assemble (update Φ i g)) x =
      G.weight (some i) g x * G.reach (G.assemble (update Φ i fun _ _ => 1)) x := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [reach_cons, reach_cons, ih, weight_cons]
    cases hk : G.player (G.info x) with
    | none =>
      rw [G.assemble_of_none _ hk, G.assemble_of_none _ hk]
      simp only [reduceCtorEq, ↓reduceIte, mul_one]
      ring
    | some j =>
      rw [G.assemble_of_some _ hk, G.assemble_of_some _ hk]
      by_cases hj : j = i
      · subst hj
        simp only [update_self, ↓reduceIte, mul_one]
        ring
      · have hji : (some j : Option I) ≠ some i := fun h => hj (Option.some_inj.mp h)
        simp only [update_of_ne hj, hji, ↓reduceIte, mul_one]
        ring

/-- **Perfect recall and own weights.** With perfect recall, player `i`'s own factor of the
reach probability under a behaviour strategy `g` is the same at all nodes of one of her
information sets (MWG's Kuhn theorem: `g` is realization equivalent to a mixed strategy, whose
weights agree on the information set). -/
theorem mwg_weight_eq_of_recall {I H : Type*} [DecidableEq I] [Finite A] [Finite H]
    (G : ExtensiveForm I A H) (hPR : G.PerfectRecall) {i : I}
    {g : H → A → ℝ} (hg : G.IsBehaviorStrategy i g) {x x' : List A} (hx : G.IsDecision x)
    (hx' : G.IsDecision x') (hown : G.player (G.info x) = some i) (he : G.info x = G.info x') :
    G.weight (some i) g x = G.weight (some i) g x' := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite H
  rw [← G.mixedWeight_mixedOfBehavior hPR.1 hg x hx.1,
    ← G.mixedWeight_mixedOfBehavior hPR.1 hg x' hx'.1]
  exact (G.mixedWeight_eq_of_recall (hPR.2 i) _ hx hx' hown he hx.2.choose).1

/-- A behaviour strategy with positive probabilities gives positive own weights. -/
theorem mwg_weight_pos {I H : Type*} [DecidableEq I] (G : ExtensiveForm I A H) {i : I}
    {g : H → A → ℝ} (hg : ∀ k, G.player k = some i → ∀ a ∈ G.avail k, 0 < g k a)
    {x : List A} (hx : x ∈ G.nodes) : 0 < G.weight (some i) g x := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [weight_cons]
    have ha : a ∈ G.avail (G.info x) := G.mem_avail_of_cons_mem hx
    refine mul_pos (ih (G.mem_of_cons_mem hx)) ?_
    split_ifs with hk
    · exact hg _ hk a ha
    · exact one_pos

/-! ### The conditional outcome on the MWG tree -/

/-- MWG form of `O(β, μ | I)`: the sum over the nodes `x` of the information set `k` that
precede `z` of `μ(x)` times the probability of the moves from `x` to `z`. -/
noncomputable def mwgCondOutcome {I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    (G : ExtensiveForm I A H) (f : H → A → ℝ)
    (μ : List A → ℝ) (k : H) (z : List A) : ℝ :=
  ∑ x ∈ G.infoSet k, if x <:+ z then μ x * reachFrom G f x z else 0

/-- Without absent-mindedness only one node of `k` precedes `z`. -/
theorem mwgCondOutcome_of_suffix {I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    (G : ExtensiveForm I A H)
    (hNA : G.NoAbsentMindedness) (f : H → A → ℝ) (μ : List A → ℝ) {k : H} {x z : List A}
    (hx : x ∈ G.infoSet k) (hxz : x <:+ z) :
    mwgCondOutcome G f μ k z = μ x * reachFrom G f x z := by
  classical
  unfold mwgCondOutcome
  rw [Finset.sum_eq_single x (fun y hy hne => ?_) (fun h => absurd hx h)]
  · simp only [hxz, ↓reduceIte]
  · have hyz : ¬ y <:+ z := by
      intro hyz
      apply hne
      obtain ⟨hyd, hyk⟩ := (mem_infoSet G).1 hy
      obtain ⟨hxd, hxk⟩ := (mem_infoSet G).1 hx
      rcases le_total y.length x.length with hl | hl
      · exact eq_of_absentMinded G hNA hyd hxd (by rw [hyk, hxk])
          (List.suffix_of_suffix_length_le hyz hxz hl)
      · exact (eq_of_absentMinded G hNA hxd hyd (by rw [hyk, hxk])
          (List.suffix_of_suffix_length_le hxz hyz hl)).symm
    simp only [hyz, ↓reduceIte]

/-- With perfect recall, if one node of player `i`'s information set `k'` follows a node of her
information set `k`, then every node of `k'` does. -/
theorem mwg_pred_all {I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    (G : ExtensiveForm I A H)
    (hPR : G.PerfectRecall) {i : I} {k k' : H} (hk : G.player k = some i)
    (hk' : G.player k' = some i) {x₀ x'₀ : List A} (hx₀ : x₀ ∈ G.infoSet k)
    (hx'₀ : x'₀ ∈ G.infoSet k') (h : x₀ <:+ x'₀) :
    ∀ x'' ∈ G.infoSet k', ∃ x ∈ G.infoSet k, x <:+ x'' := by
  intro x'' hx''
  obtain ⟨hd₀, hi₀⟩ := (mem_infoSet G).1 hx₀
  obtain ⟨hd'₀, hi'₀⟩ := (mem_infoSet G).1 hx'₀
  obtain ⟨hd'', hi''⟩ := (mem_infoSet G).1 hx''
  by_cases he : x₀ = x'₀
  · subst he
    refine ⟨x'', ?_, List.suffix_refl _⟩
    rw [mem_infoSet]
    exact ⟨hd'', by rw [hi'', ← hi'₀, hi₀]⟩
  · obtain ⟨b, hb⟩ := exists_cons_suffix h he
    obtain ⟨y', hy', hby', hinfo⟩ := recall_pred G (hPR.2 i) hd'₀ hd'' (by rw [hi'₀]; exact hk')
      (by rw [hi'₀, hi'']) hb (by rw [hi₀]; exact hk)
    exact ⟨y', (mem_infoSet G).2 ⟨hy', by rw [hinfo, hi₀]⟩,
      (List.suffix_cons b y').trans hby'⟩

/-! ### Bayes propagation for a deviation of player `i` (Exercise 227.1(a) on MWG trees) -/

/-- **Bayes propagation under a deviation.** Perfect recall, nature with full support, a
consistent assessment `(F, μ)`, two information sets `k`, `k'` of player `i` with every node of
`k'` following a node of `k`, and a behaviour strategy `g` of `i`: the weights that the beliefs
at `k` followed by `(F₋ᵢ, g)` put on the nodes of `k'` are proportional to the beliefs at `k'`.
Proof: along the totally mixed sequence `Fⁿ`, replace `i`'s moves by the totally mixed
`γⁿ = (1 - εₙ) g + εₙ Fⁿᵢ → g`; by perfect recall `i`'s own weights are constant on `k` and on
`k'`, so the exact Bayes relation holds for every `n` with a factor independent of the node of
`k'`; pass to the limit. -/
theorem mwg_propagate {I H : Type*} [DecidableEq I] [DecidableEq A] [Fintype A] [Finite H]
    [DecidableEq H] (G : ExtensiveForm I A H) (hPR : G.PerfectRecall)
    (hN : NatureFullSupport G) {F : I → H → A → ℝ} {μ : List A → ℝ} (hc : IsConsistent G F μ)
    {i : I} {k k' : H} (hk : G.player k = some i) (hk' : G.player k' = some i)
    (hpred : ∀ x' ∈ G.infoSet k', ∃ x ∈ G.infoSet k, x <:+ x')
    {g : H → A → ℝ} (hg : G.IsBehaviorStrategy i g) :
    ∃ c, 0 ≤ c ∧ ∀ x' ∈ G.infoSet k',
      mwgCondOutcome G (G.assemble (update F i g)) μ k x' = c * μ x' := by
  obtain ⟨Fs, hFs, hlim, hbel⟩ := hc
  -- the trembles
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ε = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hε0 : ∀ n, 0 < ε n := fun n => by rw [hε]; positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    rw [hε]
    exact (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    rw [hε]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨gs, hgs⟩ : ∃ gs : ℕ → H → A → ℝ,
      gs = fun n k a => (1 - ε n) * g k a + ε n * Fs n i k a := ⟨_, rfl⟩
  obtain ⟨Hs, hHs⟩ : ∃ Hs : ℕ → I → H → A → ℝ, Hs = fun n => update (Fs n) i (gs n) :=
    ⟨_, rfl⟩
  have hgsB : ∀ n, G.IsBehaviorStrategy i (gs n) := by
    intro n k₁ hk₁
    obtain ⟨h1, h2, h3⟩ := hg k₁ hk₁
    obtain ⟨f1, f2, f3⟩ := (hFs n).1 i k₁ hk₁
    have hε1' : 0 ≤ 1 - ε n := by linarith [hε1 n]
    refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
    · rw [hgs]
      exact add_nonneg (mul_nonneg hε1' (h1 a)) (mul_nonneg (hε0 n).le (f1 a))
    · rw [hgs]
      simp only [h2 a ha, f2 a ha, mul_zero, add_zero]
    · rw [hgs]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h3, f3]
      ring
  have hgspos : ∀ n k₁, G.player k₁ = some i → ∀ a ∈ G.avail k₁, 0 < gs n k₁ a := by
    intro n k₁ hk₁ a ha
    rw [hgs]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hε1 n]) ((hg k₁ hk₁).1 a))
      (mul_pos (hε0 n) ((hFs n).2 i k₁ hk₁ a ha))
  have hHsM : ∀ n, IsTotallyMixedB G (Hs n) := by
    intro n
    refine ⟨fun j => ?_, fun j k₁ hk₁ a ha => ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [hHs]
        simp only [update_self]
        exact hgsB n
      · rw [hHs]
        simp only [update_of_ne hj]
        exact (hFs n).1 j
    · by_cases hj : j = i
      · subst hj
        rw [hHs]
        simp only [update_self]
        exact hgspos n k₁ hk₁ a ha
      · rw [hHs]
        simp only [update_of_ne hj]
        exact (hFs n).2 j k₁ hk₁ a ha
  have hgslim : Tendsto gs atTop (𝓝 g) := by
    refine tendsto_pi_nhds.2 fun k₁ => tendsto_pi_nhds.2 fun a => ?_
    have h1 : Tendsto (fun n => Fs n i k₁ a) atTop (𝓝 (F i k₁ a)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) k₁) a
    have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hεlim).mul
      (tendsto_const_nhds (x := g k₁ a))).add
      (hεlim.mul h1)
    rw [sub_zero, one_mul, zero_mul, add_zero] at h2
    rw [hgs]
    exact h2
  have hHslim : Tendsto Hs atTop (𝓝 (update F i g)) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [hHs]
      simp only [update_self]
      exact hgslim
    · rw [hHs]
      simp only [update_of_ne hj]
      exact tendsto_pi_nhds.1 hlim j
  -- notation for the sequence
  set fn : ℕ → H → A → ℝ := fun n => G.assemble (Fs n) with hfn
  set fn' : ℕ → H → A → ℝ := fun n => G.assemble (Hs n) with hfn'
  set R : ℕ → List A → ℝ := fun n => G.reach (G.assemble (update (Fs n) i fun _ _ => 1))
    with hR
  have hreach : ∀ n y, G.reach (fn n) y = G.weight (some i) (Fs n i) y * R n y := by
    intro n y
    have := mwg_reach_update G (Fs n) i (Fs n i) y
    rw [update_eq_self] at this
    exact this
  have hreach' : ∀ n y, G.reach (fn' n) y = G.weight (some i) (gs n) y * R n y := by
    intro n y
    have := mwg_reach_update G (Fs n) i (gs n) y
    simp only [fn', hHs]
    exact this
  have hP : ∀ n k₁, 0 < probInfo G (fn n) k₁ := fun n k₁ => probInfo_pos G hN (hFs n) k₁
  -- representatives
  set r := G.rep k
  set r' := G.rep k'
  have hr : r ∈ G.infoSet k := (mem_infoSet G).2 ⟨G.rep_isDecision k, G.info_rep k⟩
  have hr' : r' ∈ G.infoSet k' := (mem_infoSet G).2 ⟨G.rep_isDecision k', G.info_rep k'⟩
  have hw : ∀ (f : H → A → ℝ), G.IsBehaviorStrategy i f → ∀ k₁, G.player k₁ = some i →
      ∀ x ∈ G.infoSet k₁, G.weight (some i) f x = G.weight (some i) f (G.rep k₁) := by
    intro f hf k₁ hk₁ x hx
    obtain ⟨hxd, hxk⟩ := (mem_infoSet G).1 hx
    exact mwg_weight_eq_of_recall G hPR hf hxd (G.rep_isDecision k₁) (by rw [hxk]; exact hk₁)
      (by rw [hxk, G.info_rep])
  have hwpos : ∀ n x, x ∈ G.nodes → 0 < G.weight (some i) (Fs n i) x := fun n x hx =>
    mwg_weight_pos G (fun k₁ hk₁ a ha => (hFs n).2 i k₁ hk₁ a ha) hx
  have hwpos' : ∀ n x, x ∈ G.nodes → 0 < G.weight (some i) (gs n) x := fun n x hx =>
    mwg_weight_pos G (fun k₁ hk₁ a ha => hgspos n k₁ hk₁ a ha) hx
  -- the exact relation along the sequence
  set lam : ℕ → ℝ := fun n => G.weight (some i) (Fs n i) r * G.weight (some i) (gs n) r' *
    probInfo G (fn n) k' / (probInfo G (fn n) k * G.weight (some i) (gs n) r *
      G.weight (some i) (Fs n i) r') with hlam
  have hrel : ∀ n, ∀ x' ∈ G.infoSet k', mwgCondOutcome G (fn' n) (bayesBelief G (fn n)) k x' =
      lam n * bayesBelief G (fn n) x' := by
    intro n x' hx'
    obtain ⟨x₀, hx₀, hx₀x'⟩ := hpred x' hx'
    rw [mwgCondOutcome_of_suffix G hPR.1 _ _ hx₀ hx₀x']
    obtain ⟨hx₀d, hx₀k⟩ := (mem_infoSet G).1 hx₀
    obtain ⟨hx'd, hx'k⟩ := (mem_infoSet G).1 hx'
    have e1 : bayesBelief G (fn n) x₀ =
        G.weight (some i) (Fs n i) r * R n x₀ / probInfo G (fn n) k := by
      rw [bayesBelief, hx₀k, hreach, hw _ ((hFs n).1 i) k hk x₀ hx₀]
    have e2 : bayesBelief G (fn n) x' =
        G.weight (some i) (Fs n i) r' * R n x' / probInfo G (fn n) k' := by
      rw [bayesBelief, hx'k, hreach, hw _ ((hFs n).1 i) k' hk' x' hx']
    have e3 : G.weight (some i) (gs n) r' * R n x' =
        G.weight (some i) (gs n) r * R n x₀ * reachFrom G (fn' n) x₀ x' := by
      have := reach_eq_mul_reachFrom G (fn' n) hx₀x'
      rw [hreach', hreach', hw _ (hgsB n) k' hk' x' hx', hw _ (hgsB n) k hk x₀ hx₀] at this
      exact this
    have p1 := (hP n k).ne'
    have p2 := (hP n k').ne'
    have p3 := (hwpos' n r ((mem_infoSet G).1 hr).1.1).ne'
    have p4 := (hwpos n r' ((mem_infoSet G).1 hr').1.1).ne'
    rw [e1, e2, hlam]
    field_simp
    linear_combination (-G.weight (some i) (Fs n i) r) * e3
  -- summing the relation over `k'`
  have hsum1 : ∀ n, ∑ x' ∈ G.infoSet k', bayesBelief G (fn n) x' = 1 := fun n =>
    sum_bayesBelief G (hP n k')
  have hrel' : ∀ n, ∀ x' ∈ G.infoSet k', mwgCondOutcome G (fn' n) (bayesBelief G (fn n)) k x' =
      (∑ y' ∈ G.infoSet k', mwgCondOutcome G (fn' n) (bayesBelief G (fn n)) k y') *
        bayesBelief G (fn n) x' := by
    intro n x' hx'
    rw [Finset.sum_congr rfl (hrel n), ← Finset.mul_sum, hsum1 n, mul_one, hrel n x' hx']
  -- limits
  have hconv : ∀ z, Tendsto (fun n => mwgCondOutcome G (fn' n) (bayesBelief G (fn n)) k z) atTop
      (𝓝 (mwgCondOutcome G (G.assemble (update F i g)) μ k z)) := by
    intro z
    unfold mwgCondOutcome
    refine tendsto_finsetSum _ fun x hx => ?_
    split_ifs
    · exact (hbel x ((mem_infoSet G).1 hx).1).mul (tendsto_reachFrom G hHslim x z)
    · exact tendsto_const_nhds
  have hFnn : ∀ k₁ a, 0 ≤ G.assemble (update F i g) k₁ a := fun k₁ a =>
    ge_of_tendsto' (tendsto_assemble G hHslim k₁ a) fun n => assemble_nonneg G (hHsM n).1 k₁ a
  have hμnn : ∀ x, G.IsDecision x → 0 ≤ μ x := fun x hx =>
    ge_of_tendsto' (hbel x hx) fun n => div_nonneg
      (G.reach_nonneg (assemble_nonneg G (hFs n).1) x)
      (Finset.sum_nonneg fun y _ => G.reach_nonneg (assemble_nonneg G (hFs n).1) y)
  refine ⟨∑ y' ∈ G.infoSet k', mwgCondOutcome G (G.assemble (update F i g)) μ k y',
    Finset.sum_nonneg fun y' _ => Finset.sum_nonneg fun x hx => ?_, fun x' hx' => ?_⟩
  · split_ifs
    · exact mul_nonneg (hμnn x ((mem_infoSet G).1 hx).1) (reachFrom_nonneg G hFnn _ _)
    · exact le_rfl
  · refine tendsto_nhds_unique (hconv x') ?_
    exact ((tendsto_finsetSum _ fun y' _ => hconv y').mul
      (hbel x' ((mem_infoSet G).1 hx').1)).congr fun n => (hrel' n x' hx').symm

/-- **Exercise 227.1(a) on MWG trees.** Under the hypotheses of `mwg_propagate`, for a node `z`
following a node `x'` of `k'`: `O(f', μ | k)(z) = O(f', μ | k')(z) · Pr(f', μ | k)(k')`, where
`f' = (F₋ᵢ, g)` and `Pr(f', μ | k)(k') = ∑_{y' ∈ k'} O(f', μ | k)(y')`. -/
theorem mwg_factor {I H : Type*} [DecidableEq I] [DecidableEq A] [Fintype A] [Finite H]
    [DecidableEq H] (G : ExtensiveForm I A H) (hPR : G.PerfectRecall)
    (hN : NatureFullSupport G) {F : I → H → A → ℝ} {μ : List A → ℝ} (hc : IsConsistent G F μ)
    (hμ : IsBeliefSystem G μ) {i : I} {k k' : H} (hk : G.player k = some i)
    (hk' : G.player k' = some i) {x₀ x'₀ : List A} (hx₀ : x₀ ∈ G.infoSet k)
    (hx'₀ : x'₀ ∈ G.infoSet k') (h : x₀ <:+ x'₀) {g : H → A → ℝ}
    (hg : G.IsBehaviorStrategy i g) {x' z : List A} (hx' : x' ∈ G.infoSet k') (hxz : x' <:+ z) :
    mwgCondOutcome G (G.assemble (update F i g)) μ k z =
      mwgCondOutcome G (G.assemble (update F i g)) μ k' z *
        ∑ y' ∈ G.infoSet k', mwgCondOutcome G (G.assemble (update F i g)) μ k y' := by
  have hpred := mwg_pred_all G hPR hk hk' hx₀ hx'₀ h
  obtain ⟨c, -, hcμ⟩ := mwg_propagate G hPR hN hc hk hk' hpred hg
  obtain ⟨x, hx, hxx'⟩ := hpred x' hx'
  have hsum : ∑ y' ∈ G.infoSet k', mwgCondOutcome G (G.assemble (update F i g)) μ k y' = c := by
    rw [Finset.sum_congr rfl hcμ, ← Finset.mul_sum, hμ.2 k', mul_one]
  have hW := hcμ x' hx'
  rw [mwgCondOutcome_of_suffix G hPR.1 _ _ hx hxx'] at hW
  rw [hsum, mwgCondOutcome_of_suffix G hPR.1 _ _ hx (hxx'.trans hxz),
    mwgCondOutcome_of_suffix G hPR.1 _ _ hx' hxz, reachFrom_trans G _ hxx' hxz]
  calc μ x * (reachFrom G (G.assemble (update F i g)) x x' *
        reachFrom G (G.assemble (update F i g)) x' z)
      = (μ x * reachFrom G (G.assemble (update F i g)) x x') *
          reachFrom G (G.assemble (update F i g)) x' z := by ring
    _ = μ x' * reachFrom G (G.assemble (update F i g)) x' z * c := by rw [hW]; ring

/-! ### Perfect information (claim 12.2.m): MWG trees -/

/-- In a game of perfect information the information set of a decision node is that node. -/
theorem mwg_infoSet_of_perfectInformation {I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    (G : ExtensiveForm I A H) (hPI : G.PerfectInformation) {x : List A} (hx : G.IsDecision x) :
    G.infoSet (G.info x) = {x} := by
  ext y
  rw [mem_infoSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, he⟩
    exact hPI y hy.1 x hx.1 hy.2 hx.2 he
  · rintro rfl
    exact ⟨hx, rfl⟩

/-- In a game of perfect information the only system of beliefs puts probability one on every
decision node. -/
theorem mwg_belief_eq_one {I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    (G : ExtensiveForm I A H)
    (hPI : G.PerfectInformation) {μ : List A → ℝ} (hμ : IsBeliefSystem G μ) {x : List A}
    (hx : G.IsDecision x) : μ x = 1 := by
  have := hμ.2 (G.info x)
  rwa [mwg_infoSet_of_perfectInformation G hPI hx, Finset.sum_singleton] at this

/-- In a game of perfect information the expected payoff at the information set of a decision
node, with beliefs one, is the continuation payoff there. -/
theorem mwg_condPayoff_of_perfectInformation {I H : Type*} [DecidableEq A] [Fintype A]
    [DecidableEq H]
    (G : ExtensiveForm I A H) (hPI : G.PerfectInformation) (f : H → A → ℝ) {μ : List A → ℝ}
    (hμ : IsBeliefSystem G μ) {x : List A} (hx : G.IsDecision x) (i : I) :
    condPayoff G f μ (G.info x) i = cont G f x i := by
  rw [condPayoff, mwg_infoSet_of_perfectInformation G hPI hx, Finset.sum_singleton,
    mwg_belief_eq_one G hPI hμ hx, one_mul]

/-- Replacing player `i`'s move at her information set `k` by the sure action `b`. -/
theorem mwg_assemble_update_dirac {I H : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq H]
    (G : ExtensiveForm I A H) (Φ : I → H → A → ℝ) {i : I} {k : H} (hk : G.player k = some i)
    (b : A) :
    G.assemble (update Φ i (update (Φ i) k (dirac b))) =
      update (G.assemble Φ) k (dirac b) := by
  funext k₁
  by_cases hkk : k₁ = k
  · subst hkk
    rw [assemble_update_self G Φ _ hk, update_self, update_self]
  · rw [update_of_ne hkk]
    cases hk₁ : G.player k₁ with
    | none => rw [assemble_update_of_none G Φ i _ hk₁]
    | some l =>
      by_cases hli : l = i
      · subst hli
        rw [assemble_update_self G Φ _ hk₁, update_of_ne hkk, G.assemble_of_some _ hk₁]
      · rw [assemble_update_of_ne G Φ _ hk₁ hli]

/-- A behaviour strategy with the move at `k` replaced by an available sure action is a
behaviour strategy. -/
theorem mwg_isBehaviorStrategy_update_dirac {I H : Type*} [DecidableEq A] [DecidableEq H]
    (G : ExtensiveForm I A H) {i : I} {g : H → A → ℝ} (hg : G.IsBehaviorStrategy i g) {k : H}
    {b : A} (hb : b ∈ G.avail k) : G.IsBehaviorStrategy i (update g k (dirac b)) := by
  intro k₁ hk₁
  by_cases hkk : k₁ = k
  · subst hkk
    simp only [update_self]
    refine ⟨fun a => by unfold dirac; split_ifs <;> norm_num, fun a ha => ?_, ?_⟩
    · have hab : a ≠ b := fun h => ha (h ▸ hb)
      simp [dirac, hab]
    · simp only [dirac]
      rw [Finset.sum_ite_eq' (G.avail k₁)]
      simp [hb]
  · simp only [update_of_ne hkk]
    exact hg k₁ hk₁

/-- **Perfect information, sequential rationality ⇒ SPNE.** In a game of perfect information
a behaviour profile sequentially rational for a system of beliefs is a subgame perfect Nash
equilibrium (sequential rationality at the singleton information sets gives one-shot
optimality, MWG's `isSPNE_iff_oneShotOptimal`). -/
theorem mwg_isSPNE_of_seqRational {I H : Type*} [DecidableEq I] [DecidableEq A] [Fintype A]
    [DecidableEq H] (G : ExtensiveForm I A H) (hPI : G.PerfectInformation)
    {F : I → H → A → ℝ} (hF : IsBehaviorProfile G F) {μ : List A → ℝ}
    (hμ : IsBeliefSystem G μ) (hSR : SeqRational G F μ) : IsSPNE G F := by
  rw [isSPNE_iff_oneShotOptimal G hPI hF]
  intro x hx j hj a ha
  have h1 := hSR (G.info x) j hj _ (mwg_isBehaviorStrategy_update_dirac G (hF j) ha)
  rw [mwg_assemble_update_dirac G F hj a, mwg_condPayoff_of_perfectInformation G hPI _ hμ hx,
    mwg_condPayoff_of_perfectInformation G hPI _ hμ hx, cont_dirac_update G hPI _ hx ha] at h1
  exact h1

/-- **Perfect information, SPNE ⇒ sequential rationality** (every decision node starts a
subgame). -/
theorem mwg_seqRational_of_isSPNE {I H : Type*} [DecidableEq I] [DecidableEq A] [Fintype A]
    [DecidableEq H] (G : ExtensiveForm I A H) (hPI : G.PerfectInformation)
    {F : I → H → A → ℝ} (h : IsSPNE G F) {μ : List A → ℝ} (hμ : IsBeliefSystem G μ) :
    SeqRational G F μ := by
  intro k i hk g hg
  obtain ⟨x, hx, hb, rfl⟩ := G.info_surj k
  have hxd : G.IsDecision x := ⟨hx, hb⟩
  rw [mwg_condPayoff_of_perfectInformation G hPI _ hμ hxd,
    mwg_condPayoff_of_perfectInformation G hPI _ hμ hxd]
  exact h.2 x (isSubgameRoot_of_perfectInformation G hPI hxd) i g hg

/-- **Perfect information: every assessment is consistent.** In a game of perfect information
in which nature's moves have full support, every behaviour profile with the beliefs one at
every decision node is consistent: the totally mixed profiles `(1 - εₙ) F + εₙ U` (`U`
uniform on the available actions) converge to `F`, and every information set being a single
node reached with positive probability, their Bayes beliefs are one. -/
theorem mwg_isConsistent_of_perfectInformation {I H : Type*} [DecidableEq A] [Fintype A]
    [DecidableEq H] (G : ExtensiveForm I A H) (hPI : G.PerfectInformation)
    (hN : NatureFullSupport G) {F : I → H → A → ℝ} (hF : IsBehaviorProfile G F)
    {μ : List A → ℝ} (hμ1 : ∀ x, G.IsDecision x → μ x = 1) : IsConsistent G F μ := by
  classical
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ε = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hε0 : ∀ n, 0 < ε n := fun n => by rw [hε]; positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    rw [hε]
    exact (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    rw [hε]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨U, hU⟩ : ∃ U : H → A → ℝ,
      U = fun k a => if a ∈ G.avail k then 1 / ((G.avail k).card : ℝ) else 0 := ⟨_, rfl⟩
  have hcard : ∀ k, 0 < ((G.avail k).card : ℝ) := fun k =>
    Nat.cast_pos.2 (Finset.card_pos.2 (G.avail_nonempty k))
  obtain ⟨Fs, hFs⟩ : ∃ Fs : ℕ → I → H → A → ℝ,
      Fs = fun n j k a => (1 - ε n) * F j k a + ε n * U k a := ⟨_, rfl⟩
  have hTM : ∀ n, IsTotallyMixedB G (Fs n) := by
    intro n
    have hε1' : 0 ≤ 1 - ε n := by linarith [hε1 n]
    refine ⟨fun j k hk => ⟨fun a => ?_, fun a ha => ?_, ?_⟩, fun j k hk a ha => ?_⟩
    · rw [hFs, hU]
      refine add_nonneg (mul_nonneg hε1' ((hF j k hk).1 a)) (mul_nonneg (hε0 n).le ?_)
      dsimp only
      split_ifs
      · exact (one_div_pos.2 (hcard k)).le
      · exact le_rfl
    · rw [hFs, hU]
      simp only [(hF j k hk).2.1 a ha, ha, ↓reduceIte, mul_zero, add_zero]
    · rw [hFs, hU]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, (hF j k hk).2.2]
      rw [Finset.sum_ite_of_true (fun a ha => ha), Finset.sum_const, nsmul_eq_mul,
        mul_one_div_cancel (hcard k).ne']
      ring
    · rw [hFs, hU]
      simp only [ha, ↓reduceIte]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hε1' ((hF j k hk).1 a))
        (mul_pos (hε0 n) (one_div_pos.2 (hcard k)))
  refine ⟨Fs, hTM, ?_, fun x hx => ?_⟩
  · refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun a => ?_
    have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hεlim).mul
      (tendsto_const_nhds (x := F j k a))).add (hεlim.mul (tendsto_const_nhds (x := U k a)))
    rw [sub_zero, one_mul, zero_mul, add_zero] at h2
    rw [hFs]
    exact h2
  · rw [hμ1 x hx]
    refine tendsto_const_nhds.congr fun n => ?_
    have hpos := reach_pos_of_totallyMixed G hN (hTM n) hx.1
    rw [bayesBelief, probInfo, mwg_infoSet_of_perfectInformation G hPI hx, Finset.sum_singleton,
      div_self hpos.ne']

/-! ### Exercise 227.1(a) -/

variable (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite) [DecidableEq A] [Fintype A]
  (h0 : F.base.form.IsNonterminal []) (u : N → F.base.form.Terminal → ℝ)

/-- `O(β, μ | I)` is its MWG form on the tree of `F`. -/
theorem condOutcome_eq_mwg (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S : F.InfoSet i) (z : List A) :
    condOutcome F hfin h0 u β μ S z =
      mwgCondOutcome (F.toMWG hfin h0 u)
        ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) (toMWGBelief F μ)
        (F.toMWGInfoSet hfin h0 u i S).1 z.reverse := by
  classical
  rw [mwgCondOutcome, sum_toMWG_infoSet, condOutcome]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [toMWGBelief_of_mem F μ S ((mem_infoFinset S).mp hh)]
  by_cases hz : h <+: z
  · have hz' : h.reverse <:+ z.reverse := List.reverse_suffix.mpr hz
    simp only [hz, hz', ↓reduceIte]
    rfl
  · have hz' : ¬ h.reverse <:+ z.reverse := fun h' => hz (List.reverse_suffix.mp h')
    simp only [hz, hz', ↓reduceIte]

/-- `Pr(β, μ | I)(I')` (O&R, p. 227): the probability, according to `(β, μ)`, that the
information set `I'` is reached given that `I` is reached, `∑_{h' ∈ I'} O(β, μ | I)(h')`. -/
noncomputable def condReachProb (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S S' : F.InfoSet i) : ℝ :=
  ∑ h' ∈ infoFinset F hfin S'.1, condOutcome F hfin h0 u β μ S h'

/-- **Exercise 227.1(a)** (O&R, p. 227). Let `(β, μ)` be a consistent assessment of a finite
game with perfect recall (chance moves of full support), `βᵢ'` a strategy of player `i` and
`β' = (β₋ᵢ, βᵢ')`. If `Iᵢ'` contains a history with a subhistory in `Iᵢ`, then
`O(β', μ | Iᵢ)(h) = O(β', μ | Iᵢ')(h) · Pr(β', μ | Iᵢ)(Iᵢ')` for every (terminal) history `h`
with a subhistory in `Iᵢ'`. -/
theorem exercise_227_1_a [DecidableEq N] (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F)
    {β : (j : N) → F.InfoSet j → A → ℝ} {μ : (j : N) → F.InfoSet j → List A → ℝ}
    (hA : IsAssessment F hfin β μ) (hc : IsConsistentAssessment F hfin h0 u β μ) {i : N}
    {βi' : F.InfoSet i → A → ℝ} (hβ' : F.IsBehavioral i βi') (S S' : F.InfoSet i)
    (hSS' : ∃ h' ∈ S'.1, ∃ h ∈ S.1, h <+: h') {z : List A} (hz : ∃ h' ∈ S'.1, h' <+: z) :
    condOutcome F hfin h0 u (update β i βi') μ S z =
      condOutcome F hfin h0 u (update β i βi') μ S' z *
        condReachProb F hfin h0 u (update β i βi') μ S S' := by
  classical
  have hPR' := (F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR
  have hN' := (chanceFullSupport_iff F hfin h0 u).mp hN
  have hc' := toMWG_isConsistent F hfin h0 u hN hc
  have hμ := ((definition_222_1 F hfin h0 u β μ).mp hA).2
  have hg := (F.isBehavioral_iff_toMWGBeh hfin h0 u βi').mp hβ'
  have hupd := toMWGBeh_update F hfin h0 u β i βi'
  obtain ⟨h', hh', h, hh, hhh'⟩ := hSS'
  obtain ⟨g', hg', hg'z⟩ := hz
  have mem : ∀ (S₀ : F.InfoSet i) {g : List A}, g ∈ S₀.1 →
      g.reverse ∈ (F.toMWG hfin h0 u).infoSet (F.toMWGInfoSet hfin h0 u i S₀).1 :=
    fun S₀ g hg => (mem_toMWG_infoSet F hfin h0 u S₀).mpr (by rwa [List.reverse_reverse])
  have key := mwg_factor (F.toMWG hfin h0 u) hPR' hN' hc' hμ (F.toMWGInfoSet hfin h0 u i S).2
    (F.toMWGInfoSet hfin h0 u i S').2 (mem S hh) (mem S' hh') (List.reverse_suffix.mpr hhh') hg
    (mem S' hg') (List.reverse_suffix.mpr hg'z)
  rw [condReachProb]
  simp only [condOutcome_eq_mwg F hfin h0 u, hupd]
  rw [key, sum_toMWG_infoSet]

/-! ### Exercise 227.1(b): the one deviation property -/

/-- No player `i` has an information set `Iᵢ` at which a change in `βᵢ(Iᵢ)` alone (holding the
rest of `βᵢ` fixed) increases his expected payoff conditional on reaching `Iᵢ`. -/
def NoOneDeviationGain [DecidableEq N] (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) : Prop :=
  ∀ i (S : F.InfoSet i) (βi' : F.InfoSet i → A → ℝ), F.IsBehavioral i βi' →
    (∀ S', S' ≠ S → βi' S' = β i S') →
      condExpPayoff F hfin h0 u (update β i βi') μ S i ≤ condExpPayoff F hfin h0 u β μ S i

/-- **Exercise 227.1(b)** (O&R, p. 227), the one deviation property for sequential
equilibrium: a consistent assessment `(β, μ)` of a finite game with perfect recall (chance
moves of full support) is sequentially rational iff no player can increase his expected payoff
conditional on reaching one of his information sets `Iᵢ` by changing `βᵢ(Iᵢ)` alone. The
direction ⇐ is MWG's one-shot deviation principle for consistent assessments
(`oneShot_consistent`, whose proof is the Bayes propagation of part (a)), applied to the
deviations to a sure action at one information set (`cont_update_dirac`). -/
theorem exercise_227_1_b [DecidableEq N] (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F)
    {β : (j : N) → F.InfoSet j → A → ℝ} {μ : (j : N) → F.InfoSet j → List A → ℝ}
    (hA : IsAssessment F hfin β μ) (hc : IsConsistentAssessment F hfin h0 u β μ) :
    IsSeqRational F hfin h0 u β μ ↔ NoOneDeviationGain F hfin h0 u β μ := by
  classical
  refine ⟨fun h i S βi' hβ' _ => h i S βi' hβ', fun h => ?_⟩
  have hPR' := (F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR
  have hN' := (chanceFullSupport_iff F hfin h0 u).mp hN
  have hc' := toMWG_isConsistent F hfin h0 u hN hc
  rw [definition_224_1]
  intro k i hk g hg
  refine oneShot_consistent (F.toMWG hfin h0 u) hPR' hN' hc' (fun k hk b hb => ?_) hg hk
  set T := F.toMWG hfin h0 u with hT
  set Φ : N → F.BridgeLabel hfin → A → ℝ := fun j => F.toMWGBeh hfin h0 u (β j) with hΦ
  obtain ⟨S, hS⟩ := (F.toMWGInfoSet hfin h0 u i).surjective ⟨k, hk⟩
  have hkS : (F.toMWGInfoSet hfin h0 u i S).1 = k := by rw [hS]
  set gb : F.BridgeLabel hfin → A → ℝ := update (Φ i) k (dirac b) with hgb
  have hΦB : T.IsBehaviorStrategy i (Φ i) :=
    (F.isBehavioral_iff_toMWGBeh hfin h0 u (β i)).mp (hA.1 i)
  have hgbB : T.IsBehaviorStrategy i gb := by
    intro k₁ hk₁
    by_cases hkk : k₁ = k
    · subst hkk
      simp only [hgb, update_self]
      refine ⟨fun a => by unfold dirac; split_ifs <;> norm_num, fun a ha => ?_, ?_⟩
      · have hab : a ≠ b := fun h => ha (h ▸ hb)
        simp [dirac, hab]
      · simp only [dirac]
        rw [Finset.sum_ite_eq' (T.avail k₁)]
        simp [hb]
    · simp only [hgb, update_of_ne hkk]
      exact hΦB k₁ hk₁
  have hagree : ∀ S', S' ≠ S → F.fromMWGBeh hfin h0 u (i := i) gb S' = β i S' := by
    intro S' hS'
    funext a
    have hne : (F.toMWGInfoSet hfin h0 u i S').1 ≠ k := fun he =>
      hS' ((F.toMWGInfoSet hfin h0 u i).injective (Subtype.ext (he.trans hkS.symm)))
    simp only [ImperfectGameForm.fromMWGBeh, hgb, update_of_ne hne, hΦ]
    exact F.toMWGBeh_toMWGInfoSet hfin h0 u (β i) S' a
  have h1 := h i S _ (F.isBehavioral_fromMWGBeh hfin h0 u hgbB) hagree
  rw [condExpPayoff_eq_condPayoff, condExpPayoff_eq_condPayoff, toMWGBeh_update,
    assemble_update_fromMWGBeh, hkS] at h1
  have heq : T.assemble (update Φ i gb) = update (T.assemble Φ) k (dirac b) := by
    funext k₁
    by_cases hkk : k₁ = k
    · subst hkk
      rw [assemble_update_self T Φ gb hk, update_self, hgb, update_self]
    · rw [update_of_ne hkk]
      cases hk₁ : T.player k₁ with
      | none => rw [assemble_update_of_none T Φ i gb hk₁]
      | some l =>
        by_cases hli : l = i
        · subst hli
          rw [assemble_update_self T Φ gb hk₁, hgb, update_of_ne hkk, T.assemble_of_some _ hk₁]
        · rw [assemble_update_of_ne T Φ gb hk₁ hli]
  rw [heq] at h1
  refine Eq.trans_le ?_ h1
  unfold condPayoff
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hxd, hxk⟩ := (mem_infoSet T).1 hx
  rw [← hxk, cont_update_dirac T hPR'.1 _ hxd (by rw [hxk]; exact hb)]


/-! ### Claim 12.2.m: perfect information -/

omit [DecidableEq A] [Fintype A] in
/-- In `ofChance B` (perfect information) the cell of every nonterminal history is the history
alone. -/
theorem ofChance_cell (B : ChanceGameForm N A) {h : List A} (hn : B.form.IsNonterminal h) :
    (ofChance B).cell h = {h} := by
  rcases (ofChance B).nonterminal_cases hn with ⟨i, hm⟩ | hc
  · rw [(ofChance B).cell_of_movesAt hm]
    rfl
  · exact (ofChance B).cell_of_chance hc

/-- The MWG tree of a game with perfect information and chance moves (`ofChance B`) has
perfect information. -/
theorem ofChance_perfectInformation (B : ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) (h0 : (ofChance B).base.form.IsNonterminal [])
    (u : N → (ofChance B).base.form.Terminal → ℝ) :
    ((ofChance B).toMWG hfin h0 u).PerfectInformation := by
  intro x hx x' hx' hb hb' he
  have hn := ((ofChance B).toMWG_isDecision_iff hfin h0 u).mp ⟨hx, hb⟩
  have hn' := ((ofChance B).toMWG_isDecision_iff hfin h0 u).mp ⟨hx', hb'⟩
  have he' : ((ofChance B).toMWG hfin h0 u).info x.reverse.reverse =
      ((ofChance B).toMWG hfin h0 u).info x'.reverse.reverse := by
    rw [List.reverse_reverse, List.reverse_reverse]
    exact he
  have hc := ((ofChance B).toMWG_info_eq_iff hfin h0 u hn hn').mp he'
  rw [ofChance_cell B hn, ofChance_cell B hn'] at hc
  exact List.reverse_injective (Set.singleton_eq_singleton_iff.mp hc)

/-- **Claim** (O&R, §12.2, p. 225), direction ⇒: in an extensive game with perfect information
(and chance moves), if `(β, μ)` is a sequential equilibrium then `β` is a subgame perfect
equilibrium (MWG's `IsSPNE` on the tree of the game; no hypothesis on chance is needed). -/
theorem claim_12_2_m_spne [DecidableEq N] (B : ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) (h0 : (ofChance B).base.form.IsNonterminal [])
    (u : N → (ofChance B).base.form.Terminal → ℝ)
    {β : (j : N) → (ofChance B).InfoSet j → A → ℝ}
    {μ : (j : N) → (ofChance B).InfoSet j → List A → ℝ}
    (h : IsSeqEquilibrium (ofChance B) hfin h0 u β μ) :
    IsSPNE ((ofChance B).toMWG hfin h0 u) fun j => (ofChance B).toMWGBeh hfin h0 u (β j) := by
  obtain ⟨hA, hSR, -⟩ := h
  obtain ⟨hB, hμ⟩ := (definition_222_1 (ofChance B) hfin h0 u β μ).mp hA
  exact mwg_isSPNE_of_seqRational _ (ofChance_perfectInformation B hfin h0 u) hB hμ
    ((definition_224_1 (ofChance B) hfin h0 u β μ).mp hSR)

/-- **Claim** (O&R, §12.2, p. 225), direction ⇐: in an extensive game with perfect information
in which chance moves have full support, if `β` is a subgame perfect equilibrium and `μ` is the
(unique) belief system, then `(β, μ)` is a sequential equilibrium. -/
theorem claim_12_2_m_of_spne [DecidableEq N] (B : ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) (h0 : (ofChance B).base.form.IsNonterminal [])
    (u : N → (ofChance B).base.form.Terminal → ℝ) (hN : ChanceFullSupport (ofChance B))
    {β : (j : N) → (ofChance B).InfoSet j → A → ℝ}
    {μ : (j : N) → (ofChance B).InfoSet j → List A → ℝ} (hμ : IsBeliefs (ofChance B) hfin μ)
    (h : IsSPNE ((ofChance B).toMWG hfin h0 u) fun j => (ofChance B).toMWGBeh hfin h0 u (β j)) :
    IsSeqEquilibrium (ofChance B) hfin h0 u β μ := by
  have hPI := ofChance_perfectInformation B hfin h0 u
  have hν := (isBeliefs_iff (ofChance B) hfin h0 u μ).mp hμ
  rw [definition_225_1 (ofChance B) hfin h0 u hN]
  exact ⟨h.1, hν, mwg_seqRational_of_isSPNE _ hPI h hν,
    mwg_isConsistent_of_perfectInformation _ hPI ((chanceFullSupport_iff _ hfin h0 u).mp hN) h.1
      fun x hx => mwg_belief_eq_one _ hPI hν hx⟩

/-- **Claim** (O&R, §12.2, p. 225). In an extensive game with perfect information (and chance
moves of full support), `(β, μ)` is a sequential equilibrium iff `μ` is the (unique) belief
system and `β` is a subgame perfect equilibrium. -/
theorem claim_12_2_m [DecidableEq N] (B : ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) (h0 : (ofChance B).base.form.IsNonterminal [])
    (u : N → (ofChance B).base.form.Terminal → ℝ) (hN : ChanceFullSupport (ofChance B))
    (β : (j : N) → (ofChance B).InfoSet j → A → ℝ)
    (μ : (j : N) → (ofChance B).InfoSet j → List A → ℝ) :
    IsSeqEquilibrium (ofChance B) hfin h0 u β μ ↔ IsBeliefs (ofChance B) hfin μ ∧
      IsSPNE ((ofChance B).toMWG hfin h0 u) fun j => (ofChance B).toMWGBeh hfin h0 u (β j) :=
  ⟨fun h => ⟨h.1.2, claim_12_2_m_spne B hfin h0 u h⟩,
    fun h => claim_12_2_m_of_spne B hfin h0 u hN h.1 h.2⟩

/-- At a nonterminal history `g`, the MWG choices at the node of `g` are the actions `a` with
`(g, a) ∈ H`. -/
theorem mem_toMWG_avail_info {g : List A} (hn : F.base.form.IsNonterminal g) (a : A) :
    a ∈ (F.toMWG hfin h0 u).avail ((F.toMWG hfin h0 u).info g.reverse) ↔
      g ++ [a] ∈ F.base.form.H := by
  have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hn
  constructor
  · intro ha
    have := (F.toMWG hfin h0 u).cons_mem_of_mem_avail hd ha
    rw [F.mem_toMWG_nodes hfin h0 u] at this
    simpa using this
  · intro ha
    refine (F.toMWG hfin h0 u).mem_avail_of_cons_mem ?_
    rw [F.mem_toMWG_nodes hfin h0 u]
    simpa using ha

/-- MWG continuation payoffs under a pure profile are project 05's recursive expected payoffs
`expectFrom` of the induced profile (Definition 97.2 with chance moves, §6.3.1). -/
theorem cont_pure_eq_expectFrom (s : OR.StrategicGames.Profile F.PureStrategy) (i : N) :
    ∀ g ∈ F.base.form.H, cont (F.toMWG hfin h0 u)
        ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (F.pureBehav (s j)))
        g.reverse i =
      F.base.expectFrom (F.toHistProfile s) (F.base.liftPayoff (u i)) g := by
  classical
  have hF := F.base.form.hasFiniteHorizon_of_isFinite (F.base.form.isFinite_iff.mpr hfin)
  set T := F.toMWG hfin h0 u with hT
  set f := T.assemble fun j => F.toMWGBeh hfin h0 u (F.pureBehav (s j)) with hf
  refine F.base.form.hasFiniteHorizon_induction hF fun g hg ih => ?_
  by_cases hn : F.base.form.IsNonterminal g
  · have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hn
    rw [cont_decision T f hd]
    rcases F.nonterminal_cases hn with ⟨j, hm⟩ | hc
    · have hk := F.toMWG_player_info_of_movesAt hfin h0 u hm
      have hp : F.base.form.player g ≠ none := by rw [hm.2]; simp
      obtain ⟨c, hc⟩ : ∃ c, c = (s j (F.infoOf hm)).1 := ⟨_, rfl⟩
      have hcH : g ++ [c] ∈ F.base.form.H := by
        rw [hc]
        exact F.definition_203_1 (s j) hm
      have hact : F.base.form.act (F.base.fillChance (F.toHistProfile s)) g hn = c := by
        rw [F.base.act_fillChance _ hn hm.2, hc]
        exact F.toHistStrategy_apply (s j) hm
      have hfa : ∀ a, f (T.info g.reverse) a = if c = a then 1 else 0 := by
        intro a
        rw [hf, T.assemble_of_some _ hk, F.toMWGBeh_of hfin h0 u _ hk,
          F.toMWGInfoSet_symm_info hfin h0 u hm, hc]
        rfl
      simp only [hfa, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      have hcav : c ∈ T.avail (T.info g.reverse) := (mem_toMWG_avail_info F hfin h0 u hn _).mpr hcH
      simp only [hcav, ↓reduceIte]
      rw [F.base.expectFrom_player hF _ _ hn hp, hact, ← ih _ hcH, reverse_append_singleton]
    · have hk := F.toMWG_player_info_of_chance hfin h0 u hc
      have hfa : ∀ a, f (T.info g.reverse) a = (F.base.chance g hc a).toReal := fun a => by
        rw [hf, T.assemble_of_none _ hk, F.toMWG_natureProb hfin h0 u hc]
      rw [F.base.expectFrom_chance hfin _ _ hc (S := T.avail (T.info g.reverse))
        fun a ha => (mem_toMWG_avail_info F hfin h0 u hn a).mpr (F.base.chance_mem g hc a ha)]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hfa, ← ih a ((mem_toMWG_avail_info F hfin h0 u hn a).mp ha),
        reverse_append_singleton]
  · have ht : F.base.form.IsFiniteTerminal g := ⟨hg, fun a ha => hn ⟨hg, a, ha⟩⟩
    have ht' : T.IsTerminal g.reverse := (F.toMWG_isTerminal_iff hfin h0 u).mpr (by
      rw [List.reverse_reverse]
      exact ht)
    rw [F.base.expectFrom_of_not_isNonterminal _ _ hn, cont_terminal T f ht' i,
      F.toMWG_payoff_reverse hfin h0 u ht i]
    simp [ChanceGameForm.liftPayoff, ht]

/-- **Claim** (O&R, §12.2, p. 225), for pure strategy profiles, with project 05's subgame
perfect equilibrium: in an extensive game with perfect information and chance moves of full
support (preferences over lotteries given by the expected payoffs of `u`), the profile `s` of
pure strategies with the belief system `μ` is a sequential equilibrium iff `μ` is the (unique)
belief system and `s` is a subgame perfect equilibrium (`ChanceGame.IsSubgamePerfect`,
§6.3.1). Proof: one-shot optimality in MWG (`isSPNE_iff_oneShotOptimal`) is project 05's one
deviation property (`exercise_102_1_1`) through `cont_pure_eq_expectFrom`. -/
theorem claim_12_2_m_pure [DecidableEq N] (B : ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) (h0 : (ofChance B).base.form.IsNonterminal [])
    (u : N → (ofChance B).base.form.Terminal → ℝ) (hN : ChanceFullSupport (ofChance B))
    (s : OR.StrategicGames.Profile (ofChance B).PureStrategy)
    (μ : (j : N) → (ofChance B).InfoSet j → List A → ℝ) :
    IsSeqEquilibrium (ofChance B) hfin h0 u (fun j => (ofChance B).pureBehav (s j)) μ ↔
      IsBeliefs (ofChance B) hfin μ ∧
        (ChanceGame.ofExpectedPayoff B u).IsSubgamePerfect ((ofChance B).toHistProfile s) := by
  classical
  have hPI := ofChance_perfectInformation B hfin h0 u
  have hB : IsBehaviorProfile ((ofChance B).toMWG hfin h0 u)
      (fun j => (ofChance B).toMWGBeh hfin h0 u ((ofChance B).pureBehav (s j))) := fun j =>
    ((ofChance B).isBehavioral_iff_toMWGBeh hfin h0 u _).mp
      ((ofChance B).isBehavioral_pureBehav (s j))
  rw [claim_12_2_m B hfin h0 u hN, isSPNE_iff_oneShotOptimal _ hPI hB]
  refine and_congr_right fun _ => Iff.trans ?_ ((ChanceGame.ofExpectedPayoff B u).exercise_102_1_1
    hfin (ChanceGame.ofExpectedPayoff_isExpectedPayoffRep B u) ((ofChance B).toHistProfile s)).symm
  refine ⟨fun h g hg i hp a ha => ?_, fun h x hx j hj a ha => ?_⟩
  · have hd := ((ofChance B).toMWG_isDecision_reverse hfin h0 u).mpr hg
    have h1 := h _ hd i (by rw [(ofChance B).toMWG_player_info hfin h0 u hg]; exact hp) a
      ((mem_toMWG_avail_info (ofChance B) hfin h0 u hg a).mpr ha)
    rw [← reverse_append_singleton, cont_pure_eq_expectFrom (ofChance B) hfin h0 u s i _ ha,
      cont_pure_eq_expectFrom (ofChance B) hfin h0 u s i _ hg.1] at h1
    have e1 := ChanceGameForm.lotteryExpect_outcomeLottery B hfin
      ((ofChance B).toHistProfile s) ha (u i)
    have e2 := ChanceGameForm.lotteryExpect_outcomeLottery B hfin
      ((ofChance B).toHistProfile s) hg.1 (u i)
    exact (e1.trans_le h1).trans_eq e2.symm
  · obtain ⟨g, rfl⟩ : ∃ g, x = g.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
    have hg := ((ofChance B).toMWG_isDecision_reverse hfin h0 u).mp hx
    have hp : (ofChance B).base.form.player g = some j := by
      rw [← (ofChance B).toMWG_player_info hfin h0 u hg]
      exact hj
    have ha' := (mem_toMWG_avail_info (ofChance B) hfin h0 u hg a).mp ha
    have h1 := h g hg j hp a ha'
    have e1 := ChanceGameForm.lotteryExpect_outcomeLottery B hfin
      ((ofChance B).toHistProfile s) ha' (u j)
    have e2 := ChanceGameForm.lotteryExpect_outcomeLottery B hfin
      ((ofChance B).toHistProfile s) hg.1 (u j)
    rw [← reverse_append_singleton, cont_pure_eq_expectFrom (ofChance B) hfin h0 u s j _ ha',
      cont_pure_eq_expectFrom (ofChance B) hfin h0 u s j _ hg.1]
    exact (e1.symm.trans_le h1).trans_eq e2

end OR.SequentialEquilibrium
