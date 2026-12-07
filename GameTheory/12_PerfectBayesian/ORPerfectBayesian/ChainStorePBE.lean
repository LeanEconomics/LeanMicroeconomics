/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.ChainStore

/-!
# The perturbed chain-store game: the pair of Example 239.1 is a PBE (Exercise 243.1)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3.2 (pp. 239-243).

* **Expectations in the chain-store game form** (`kw_expect_le`, `kw_expect_ge`): a function
  `V` on histories that dominates (is dominated by) its one-step average under a profile and
  equals the payoff on terminal histories bounds the expected payoff from above (below). This
  is backward induction on the remaining periods, through project 05's finite horizon.
* **The chain-store's value** `kwValCS` (payoff so far plus `kwContR`/`kwContQ` of
  `ORPerfectBayesian.ChainStore`): it averages correctly at the challengers' histories
  (`kwValCS_ch`) and, at the chain-store's histories, the prescribed response averages it while
  no response improves on it (`kwValCS_cs`, from `kwContQ_opt`). Hence every deviation of
  either type does at most as well as the prescribed strategy (`kw_typePayoff_cs_le`).
* **A challenger's value** `kwValCh`: its expected payoff when it enters with probability
  `s(In)` is `s(In)·(b − φ)` with `φ` the fighting probability of the chain-store's type; with
  the belief `µ_CS(h)` the comparison is `claim_12_3_ad` (`kw_challenger_opt`).
* **Bayes' rule** for the chain-store's responses (`kw_bayes_cs`).
* **Exercise 243.1** (`exercise_243_1`): the pair `(kwσ, kwμ)` is a perfect Bayesian equilibrium
  (Definition 232.1, `IsPBE`) of the game `kwGame K P`, for every `K` and all parameters
  `a > 1`, `0 < b < 1`, `0 < ε < 1`. **Example 239.1** (`example_239_1`): the game, the strategies
  and the beliefs are those printed, and the pair is a PBE.
* `claim_12_3_ac_value`: the regular chain-store's expected payoff (Definition 232.1's
  `typePayoff`) at a challenger's history on the graph is its payoff so far plus `1`.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation

variable {K : ℕ}

/-! ### Expectations in the chain-store game form -/

/-- Backward induction bound: if `V` equals the payoff at the terminal histories extending
`h0` and dominates its average under `prof` at the nonterminal ones, it bounds the expected
payoff from every history extending `h0`. -/
theorem kw_expect_le (prof : (j : Option (Fin K)) → List Bool → Bool → ℝ)
    (hprof : ∀ h, (chainStoreForm K).IsNonterminal h → ∀ x,
      0 ≤ prof ((chainStoreForm K).player h) h x)
    (g V : List Bool → ℝ) (h0 : List Bool)
    (hterm : ∀ z, h0 <+: z → (chainStoreForm K).IsFiniteTerminal z → g z ≤ V z)
    (hstep : ∀ h, h0 <+: h → (chainStoreForm K).IsNonterminal h →
      ∑ x, prof ((chainStoreForm K).player h) h x * V (h ++ [x]) ≤ V h) :
    ∀ h ∈ (chainStoreForm K).H, h0 <+: h →
      expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K) prof h g ≤ V h := by
  refine (chainStoreForm K).hasFiniteHorizon_induction (chainStore_hasFiniteHorizon K)
    (P := fun h => h0 <+: h →
      expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K) prof h g ≤ V h)
    fun h hh ih h0h => ?_
  by_cases hn : (chainStoreForm K).IsNonterminal h
  · rw [expectFrom_of_nonterminal _ prof _ hn]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hstep h h0h hn)
    rw [moveProb_toSimultaneous]
    exact mul_le_mul_of_nonneg_left (ih x (chainStore_mem_of_isNonterminal hn x)
      (h0h.trans (List.prefix_append h [x]))) (hprof h hn x)
  · have ht : (chainStoreForm K).IsFiniteTerminal h := ⟨hh, fun a ha => hn ⟨hh, a, ha⟩⟩
    rw [expectFrom_of_terminal _ prof _ ht]
    exact hterm h h0h ht

/-- Backward induction bound from below (the mirror image of `kw_expect_le`). -/
theorem kw_expect_ge (prof : (j : Option (Fin K)) → List Bool → Bool → ℝ)
    (hprof : ∀ h, (chainStoreForm K).IsNonterminal h → ∀ x,
      0 ≤ prof ((chainStoreForm K).player h) h x)
    (g V : List Bool → ℝ) (h0 : List Bool)
    (hterm : ∀ z, h0 <+: z → (chainStoreForm K).IsFiniteTerminal z → V z ≤ g z)
    (hstep : ∀ h, h0 <+: h → (chainStoreForm K).IsNonterminal h →
      V h ≤ ∑ x, prof ((chainStoreForm K).player h) h x * V (h ++ [x])) :
    ∀ h ∈ (chainStoreForm K).H, h0 <+: h →
      V h ≤ expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K) prof h g := by
  refine (chainStoreForm K).hasFiniteHorizon_induction (chainStore_hasFiniteHorizon K)
    (P := fun h => h0 <+: h →
      V h ≤ expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K) prof h g)
    fun h hh ih h0h => ?_
  by_cases hn : (chainStoreForm K).IsNonterminal h
  · rw [expectFrom_of_nonterminal _ prof _ hn]
    refine le_trans (hstep h h0h hn) (Finset.sum_le_sum fun x _ => ?_)
    rw [moveProb_toSimultaneous]
    exact mul_le_mul_of_nonneg_left (ih x (chainStore_mem_of_isNonterminal hn x)
      (h0h.trans (List.prefix_append h [x]))) (hprof h hn x)
  · have ht : (chainStoreForm K).IsFiniteTerminal h := ⟨hh, fun a ha => hn ⟨hh, a, ha⟩⟩
    rw [expectFrom_of_terminal _ prof _ ht]
    exact hterm h h0h ht

/-! ### Positions and movers -/

/-- The position `2·(completed periods) + (pending entry)` never decreases along a history. -/
theorem kw_pos_rank (h w : List Bool) :
    2 * (chainStorePos h).1 + (if (chainStorePos h).2 then 1 else 0) ≤
      2 * (chainStorePos (h ++ w)).1 + (if (chainStorePos (h ++ w)).2 then 1 else 0) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [← List.append_assoc, chainStorePos_append_singleton]
    rcases hq : chainStorePos (h ++ w) with ⟨j, p⟩
    rw [hq] at ih
    cases p <;> cases x <;> simp [chainStoreNext] at ih ⊢ <;> omega

theorem kw_player_some {h : List Bool} {k : Fin K}
    (hp : (chainStoreForm K).player h = some k) : chainStorePos h = (k.val, false) := by
  simp only [chainStoreForm] at hp
  split_ifs at hp with h1 h2
  cases hp
  exact Prod.ext rfl (by simpa using h1)

theorem kw_lt_of_nonterminal {h : List Bool} (hn : (chainStoreForm K).IsNonterminal h)
    (hc : (chainStorePos h).2 = false) : (chainStorePos h).1 < K := by
  obtain ⟨-, h2⟩ := chainStore_isNonterminal_iff.mp hn
  rcases h2 with h2 | h2
  · rw [hc] at h2
    cases h2
  · unfold chainStoreCount at h2
    simpa [hc] using h2

theorem kw_player_none {h : List Bool} (hn : (chainStoreForm K).IsNonterminal h)
    (hp : (chainStoreForm K).player h = none) : (chainStorePos h).2 = true := by
  by_contra hc
  simp only [Bool.not_eq_true] at hc
  rw [chainStore_player_of_not_pending hc (kw_lt_of_nonterminal hn hc)] at hp
  cases hp

variable (P : KWParams)

/-- Every `σᵢ(θᵢ)(h)` is a probability distribution on `{false, true}`. -/
theorem kwσ_mem (i : Option (Fin K)) (t : kwTypes K i) (h : List Bool) :
    (∀ x, 0 ≤ kwσ K P i t h x) ∧ ∑ x, kwσ K P i t h x = 1 := by
  rcases i with _ | k
  · simp only [kwσ_cs]
    exact ⟨kwMix_mem (kwFight_mem P _ _ (kwBelief_mem P K h).1), kwMix_sum _⟩
  · simp only [kwσ_ch]
    exact ⟨kwMix_mem (kwOut_mem P _ _), kwMix_sum _⟩

/-- A profile in which one player deviates to a behavioral strategy is a distribution at every
nonterminal history. -/
theorem kw_dev_mem (θ : (i : Option (Fin K)) → kwTypes K i) (i : Option (Fin K))
    (s : List Bool → Bool → ℝ) (hs : IsBehavStrategy (chainStoreForm K).toSimultaneous i s)
    {h : List Bool} (hn : (chainStoreForm K).IsNonterminal h) :
    (∀ x, 0 ≤ devProfile (kwσ K P) θ i s ((chainStoreForm K).player h) h x) ∧
      ∑ x, devProfile (kwσ K P) θ i s ((chainStoreForm K).player h) h x = 1 := by
  by_cases hi : (chainStoreForm K).player h = i
  · rw [hi, devProfile_self]
    obtain ⟨h1, -, h3⟩ := hs h hn hi.symm
    exact ⟨h1, h3⟩
  · rw [devProfile_of_ne (kwσ K P) θ s hi]
    exact kwσ_mem P _ _ h

/-! ### The chain-store's value -/

/-- The value of the regular (`tough = false`) or tough chain-store after `h` under the pair:
its payoff so far plus its continuation value. -/
noncomputable def kwValCS (K : ℕ) (tough : Bool) (h : List Bool) : ℝ :=
  kwPayList (kwEventCS P.a tough) h +
    if (chainStorePos h).2 then
      kwContQ P.a P.b tough (K - ((chainStorePos h).1 + 1)) (kwBelief K P.b P.ε h)
    else kwContR P.a P.b tough (K - (chainStorePos h).1) (kwBelief K P.b P.ε h)

/-- At a challenger's history the chain-store's value is the average under the challenger's
strategy. -/
theorem kwValCS_ch {h : List Bool} {j : ℕ} (hpos : chainStorePos h = (j, false)) (hj : j < K)
    (tough : Bool) (k : Fin K) (τ : kwTypes K (some k)) :
    ∑ x, kwσ K P (some k) τ h x * kwValCS P K tough (h ++ [x]) = kwValCS P K tough h := by
  rw [Fintype.sum_bool]
  simp only [kwσ_ch, kwValCS, kwPayList_append_singleton, chainStorePos_append_singleton,
    kwBelief_append_singleton, hpos, chainStoreNext, kwEventCS, kwBelStep, kwMix,
    Bool.false_eq_true, ↓reduceIte]
  rw [show K - j = (K - (j + 1)) + 1 by omega, kwContR_succ]
  ring

/-- At the chain-store's history the prescribed response averages the value and no response
improves on it. -/
theorem kwValCS_cs {h : List Bool} {j : ℕ} (hpos : chainStorePos h = (j, true)) (tough : Bool) :
    ∑ x, kwMix (kwFight P.b tough (K - (j + 1)) (kwBelief K P.b P.ε h)) x *
        kwValCS P K tough (h ++ [x]) = kwValCS P K tough h ∧
      ∀ x, kwValCS P K tough (h ++ [x]) ≤ kwValCS P K tough h := by
  have hm := kwBelief_mem P K h
  have hopt := kwContQ_opt P tough (K - (j + 1)) hm.1 hm.2
  have e : ∀ x, kwValCS P K tough (h ++ [x]) = kwPayList (kwEventCS P.a tough) h +
      (if x then kwCostC tough + kwContR P.a P.b tough (K - (j + 1)) 0 else
        kwCostF tough + kwContR P.a P.b tough (K - (j + 1))
          (kwUpd P.b (K - (j + 1)) (kwBelief K P.b P.ε h))) := by
    intro x
    cases x <;> simp only [kwValCS, kwPayList_append_singleton, chainStorePos_append_singleton,
      kwBelief_append_singleton, hpos, chainStoreNext, kwEventCS, kwBelStep,
      Bool.false_eq_true, ↓reduceIte] <;> ring
  have e0 : kwValCS P K tough h = kwPayList (kwEventCS P.a tough) h +
      kwContQ P.a P.b tough (K - (j + 1)) (kwBelief K P.b P.ε h) := by
    simp only [kwValCS, hpos, ↓reduceIte]
  refine ⟨?_, fun x => ?_⟩
  · rw [Fintype.sum_bool, e true, e false, e0]
    simp only [kwMix, kwContQ, ↓reduceIte, Bool.false_eq_true]
    ring
  · rw [e x, e0]
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [hopt.1]
    · simp only [↓reduceIte]
      linarith [hopt.2]

theorem kwValCS_terminal {z : List Bool} (hz : (chainStoreForm K).IsFiniteTerminal z)
    (tough : Bool) : kwValCS P K tough z = kwPayList (kwEventCS P.a tough) z := by
  have hpos := chainStorePos_of_not_isNonterminal hz.1 fun hn => by
    obtain ⟨a, ha⟩ := hn.2
    exact hz.2 a ha
  simp [kwValCS, hpos, kwContR_zero]

/-- Type `t` of the chain-store, when it uses `s`: Definition 232.1's expected payoff is the
expectation under the profile in which the challengers follow `kwσ`. -/
theorem kw_typePayoff_cs (s : List Bool → Bool → ℝ) (t : kwTypes K none) (h : List Bool) :
    typePayoff (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) none s t h =
      expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K)
        (devProfile (kwσ K P) (kwθ K t) none s) h (kwPayoff K P none (kwθ K t)) := by
  unfold typePayoff
  rw [Finset.sum_eq_single (kwθ K t)]
  · have hw : othersWeight (kwμ K P) none t h (kwθ K t) = 1 := by
      unfold othersWeight
      simp only [kwθ_none, ↓reduceIte]
      refine Finset.prod_eq_one fun j hj => ?_
      have hj' : j ≠ none := Finset.ne_of_mem_erase hj
      simp [kwμ, hj']
    rw [hw, one_mul]
    rfl
  · intro θ _ hθ
    have : othersWeight (kwμ K P) none t h θ = 0 := by
      unfold othersWeight
      split_ifs with he
      · exact absurd (kw_prof_ext (by rw [he]; rfl)) hθ
      · rfl
    rw [this, zero_mul]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

/-- The chain-store's expected payoff from `h` under `kwσ` is its value `kwValCS`. -/
theorem kw_value_cs (t : kwTypes K none) {h : List Bool} (hh : h ∈ (chainStoreForm K).H) :
    typePayoff (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) none (kwσ K P none t)
      t h = kwValCS P K (decide (t.val = 1)) h := by
  rw [kw_typePayoff_cs, show kwσ K P none t = kwσ K P none (kwθ K t none) from rfl,
    devProfile_eq]
  have hprof : ∀ h', (chainStoreForm K).IsNonterminal h' → ∀ x,
      0 ≤ kwσ K P ((chainStoreForm K).player h') (kwθ K t ((chainStoreForm K).player h')) h' x :=
    fun h' _ x => (kwσ_mem P _ _ h').1 x
  have hstep : ∀ h', (chainStoreForm K).IsNonterminal h' →
      ∑ x, kwσ K P ((chainStoreForm K).player h') (kwθ K t ((chainStoreForm K).player h')) h' x *
        kwValCS P K (decide (t.val = 1)) (h' ++ [x]) = kwValCS P K (decide (t.val = 1)) h' := by
    intro h' hn
    rcases hpl : (chainStoreForm K).player h' with _ | k
    · have hp := kw_player_none hn hpl
      rcases hq : chainStorePos h' with ⟨j, p⟩
      rw [hq] at hp
      subst hp
      have := (kwValCS_cs (K := K) P hq (decide (t.val = 1))).1
      rw [← this]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [kwσ_cs, hq]
      rfl
    · have hq := kw_player_some hpl
      exact kwValCS_ch P hq k.isLt _ k _
  have hterm : ∀ z, (chainStoreForm K).IsFiniteTerminal z →
      kwPayoff K P none (kwθ K t) z = kwValCS P K (decide (t.val = 1)) z := fun z hz => by
    rw [kwValCS_terminal P hz]
    rfl
  refine le_antisymm (kw_expect_le _ hprof _ _ h (fun z _ hz => (hterm z hz).le)
    (fun h' _ hn => (hstep h' hn).le) h hh (List.prefix_refl h))
    (kw_expect_ge _ hprof _ _ h (fun z _ hz => (hterm z hz).ge)
    (fun h' _ hn => (hstep h' hn).ge) h hh (List.prefix_refl h))

/-- No deviation of type `t` of the chain-store does better than its value. -/
theorem kw_typePayoff_cs_le (t : kwTypes K none) (s : List Bool → Bool → ℝ)
    (hs : IsBehavStrategy (chainStoreForm K).toSimultaneous none s) {h : List Bool}
    (hh : h ∈ (chainStoreForm K).H) :
    typePayoff (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) none s t h ≤
      kwValCS P K (decide (t.val = 1)) h := by
  rw [kw_typePayoff_cs]
  refine kw_expect_le _ (fun h' hn => (kw_dev_mem P _ none s hs hn).1) _ _ h
    (fun z _ hz => by rw [kwValCS_terminal P hz]; rfl) (fun h' _ hn => ?_) h hh
    (List.prefix_refl h)
  rcases hpl : (chainStoreForm K).player h' with _ | k
  · have hp := kw_player_none hn hpl
    rcases hq : chainStorePos h' with ⟨j, p⟩
    rw [hq] at hp
    subst hp
    have hle := (kwValCS_cs (K := K) P hq (decide (t.val = 1))).2
    obtain ⟨h1, -, h3⟩ := hs h' hn hpl.symm
    rw [devProfile_self]
    calc ∑ x, s h' x * kwValCS P K (decide (t.val = 1)) (h' ++ [x])
        ≤ ∑ x, s h' x * kwValCS P K (decide (t.val = 1)) h' :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) (h1 x)
      _ = kwValCS P K (decide (t.val = 1)) h' := by rw [← Finset.sum_mul, h3, one_mul]
  · have hq := kw_player_some hpl
    rw [devProfile_of_ne (kwσ K P) _ s (by simp)]
    exact (kwValCS_ch P hq k.isLt _ k _).le

/-! ### A challenger's value -/

/-- Challenger `k + 1`'s value under the profile `prof` after histories from its own move on:
its payoff so far plus `b − φ` after its entry (`φ` the chain-store's fighting probability) and
`s(In)·(b − φ)` before its move. -/
noncomputable def kwValCh (k : ℕ) (prof : Option (Fin K) → List Bool → Bool → ℝ)
    (h : List Bool) : ℝ :=
  kwPayList (kwEventCh P.b k) h +
    if chainStorePos h = (k, true) then P.b - prof none h false
    else if chainStorePos h = (k, false) then
      prof ((chainStoreForm K).player h) h true * (P.b - prof none (h ++ [true]) false)
    else 0

theorem kwValCh_step (k : ℕ) (prof : Option (Fin K) → List Bool → Bool → ℝ) {h : List Bool}
    (hs : prof ((chainStoreForm K).player h) h true +
      prof ((chainStoreForm K).player h) h false = 1)
    (hr : k ≤ (chainStorePos h).1) :
    ∑ x, prof ((chainStoreForm K).player h) h x * kwValCh P k prof (h ++ [x]) =
      kwValCh P k prof h := by
  rw [Fintype.sum_bool]
  rcases hpos : chainStorePos h with ⟨j, p⟩
  rw [hpos] at hr
  simp only at hr
  rcases eq_or_lt_of_le hr with rfl | hjk
  · cases p with
    | false =>
      simp only [kwValCh, kwPayList_append_singleton, chainStorePos_append_singleton, hpos,
        chainStoreNext, kwEventCh, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true,
        and_false, Nat.succ_ne_self]
      linear_combination (kwPayList (kwEventCh P.b k) h) * hs
    | true =>
      have hpl := chainStore_player_of_pending (K := K) (h := h) (by rw [hpos])
      rw [hpl] at hs ⊢
      simp only [kwValCh, kwPayList_append_singleton, chainStorePos_append_singleton, hpos,
        chainStoreNext, kwEventCh, ↓reduceIte, Prod.mk.injEq, and_true, and_false,
        Nat.succ_ne_self, Bool.false_eq_true]
      linear_combination (kwPayList (kwEventCh P.b k) h + P.b) * hs
  · have h1 : j ≠ k := hjk.ne'
    have h2 : j + 1 ≠ k := by omega
    cases p <;> simp only [kwValCh, kwPayList_append_singleton, chainStorePos_append_singleton,
      hpos, chainStoreNext, kwEventCh, ↓reduceIte, Prod.mk.injEq, h1, h2, false_and,
      Bool.false_eq_true, and_false] <;>
      linear_combination (kwPayList (kwEventCh P.b k) h) * hs

/-- Challenger `k + 1`'s expected payoff at its own history `h` when it uses `s` and the
chain-store's type is `θ_CS`. -/
theorem kw_expect_ch (k : Fin K) (θ : (i : Option (Fin K)) → kwTypes K i)
    (s : List Bool → Bool → ℝ) (hs : IsBehavStrategy (chainStoreForm K).toSimultaneous (some k) s)
    {h : List Bool} (hh : h ∈ (chainStoreForm K).H) (hpos : chainStorePos h = (k.val, false)) :
    expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K)
        (devProfile (kwσ K P) θ (some k) s) h (kwPayoff K P (some k) θ) =
      kwPayList (kwEventCh P.b k.val) h +
        s h true * (P.b - kwσ K P none (θ none) (h ++ [true]) false) := by
  set prof := devProfile (kwσ K P) θ (some k) s with hprof
  have hval : kwValCh P k.val prof h = kwPayList (kwEventCh P.b k.val) h +
      s h true * (P.b - kwσ K P none (θ none) (h ++ [true]) false) := by
    have hpl : (chainStoreForm K).player h = some k := by
      rw [chainStore_player_of_not_pending (by rw [hpos]) (by rw [hpos]; exact k.isLt)]
      congr 1
      ext
      simp [hpos]
    simp only [kwValCh, hpos, Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte,
      hpl, hprof, devProfile_self]
    rw [devProfile_of_ne (kwσ K P) θ s (by simp)]
  rw [← hval]
  have hterm : ∀ z, h <+: z → (chainStoreForm K).IsFiniteTerminal z →
      kwPayoff K P (some k) θ z = kwValCh P k.val prof z := by
    intro z _ hz
    have hz' := chainStorePos_of_not_isNonterminal hz.1 fun hn => by
      obtain ⟨a, ha⟩ := hn.2
      exact hz.2 a ha
    have h1 : ¬ (K, false) = (k.val, true) := by simp
    have h2 : ¬ (K, false) = (k.val, false) := by simp [k.isLt.ne']
    simp only [kwValCh, hz', h1, h2, ↓reduceIte, add_zero]
    rfl
  have hstep : ∀ h', h <+: h' → (chainStoreForm K).IsNonterminal h' →
      ∑ x, prof ((chainStoreForm K).player h') h' x * kwValCh P k.val prof (h' ++ [x]) =
        kwValCh P k.val prof h' := by
    intro h' hpre hn
    refine kwValCh_step P k.val prof ?_ ?_
    · have := (kw_dev_mem P θ (some k) s hs hn).2
      rwa [Fintype.sum_bool] at this
    · obtain ⟨w, rfl⟩ := hpre
      have := kw_pos_rank h w
      rw [hpos] at this
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at this
      split_ifs at this <;> omega
  have hp : ∀ h', (chainStoreForm K).IsNonterminal h' → ∀ x,
      0 ≤ prof ((chainStoreForm K).player h') h' x :=
    fun h' hn => (kw_dev_mem P θ (some k) s hs hn).1
  exact le_antisymm
    (kw_expect_le _ hp _ _ h (fun z hz ht => (hterm z hz ht).le)
      (fun h' hpre hn => (hstep h' hpre hn).le) h hh (List.prefix_refl h))
    (kw_expect_ge _ hp _ _ h (fun z hz ht => (hterm z hz ht).ge)
      (fun h' hpre hn => (hstep h' hpre hn).ge) h hh (List.prefix_refl h))

/-- Challenger `k + 1`'s expected payoff (Definition 232.1) averages over the chain-store's
types with the belief `µ_CS(h)`. -/
theorem kw_typePayoff_ch (k : Fin K) (s : List Bool → Bool → ℝ) (t : kwTypes K (some k))
    (h : List Bool) :
    typePayoff (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) (some k) s t h =
      ∑ t' : kwTypes K none, kwμ K P none h t' *
        expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K)
          (devProfile (kwσ K P) (kwθ K t') (some k) s) h (kwPayoff K P (some k) (kwθ K t')) := by
  unfold typePayoff
  rw [← Equiv.sum_comp (kwProfEquiv K).symm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  have e : (kwProfEquiv K).symm t' = kwθ K t' := rfl
  rw [e]
  congr 1
  unfold othersWeight
  split_ifs with hc
  · rw [Finset.prod_eq_single_of_mem none (by simp) fun j _ hj => by simp [kwμ, hj]]
    rfl
  · exact absurd (kw_ch_eq _ _) hc

/-- The challenger's comparison: entering with probability `1 − kwOut` is optimal against the
average fighting probability `(1 − µ)φ_R + µ`. -/
theorem kw_challenger_opt (n : ℕ) {m s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * (P.b - ((1 - m) * kwFightR P.b n m + m * 1)) ≤
      (1 - kwOut P.a P.b (n + 1) m) * (P.b - ((1 - m) * kwFightR P.b n m + m * 1)) := by
  have had := claim_12_3_ad P n (m := m)
  rcases lt_trichotomy m (P.b ^ (n + 1)) with h | h | h
  · rw [kwOut_of_lt P h, sub_zero, one_mul]
    have := had.1 h
    nlinarith
  · rw [h, (claim_12_3_ab P n).1]
    simp
  · rw [kwOut_of_gt P h, sub_self, zero_mul]
    have := had.2 h
    nlinarith

/-! ### Bayes' rule -/

/-- Bayes' rule after the chain-store's response `x` at belief `µ`, with the regular type
fighting with probability `kwFightR` and the tough type with probability `1`: the posterior
probability of `T` is `0` after `C` and `max{bⁿ, µ}` after `F`. -/
theorem kw_bayes_cs (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (x : Bool)
    (hD : 0 < kwMix (kwFightR P.b n m) x * (1 - m) + kwMix 1 x * m) :
    (if x then 0 else kwUpd P.b n m) =
        kwMix 1 x * m / (kwMix (kwFightR P.b n m) x * (1 - m) + kwMix 1 x * m) ∧
      1 - (if x then 0 else kwUpd P.b n m) =
        kwMix (kwFightR P.b n m) x * (1 - m) /
          (kwMix (kwFightR P.b n m) x * (1 - m) + kwMix 1 x * m) := by
  cases x with
  | true =>
    simp only [kwMix, ↓reduceIte, sub_self, zero_mul, add_zero, zero_div, sub_zero] at hD ⊢
    exact ⟨trivial, (div_self hD.ne').symm⟩
  | false =>
    simp only [kwMix, Bool.false_eq_true, ↓reduceIte, one_mul] at hD ⊢
    rcases hm0.eq_or_lt with rfl | hm
    · rw [kwFightR_at_zero] at hD
      simp at hD
    have hc := P.bpow_pos n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hu : kwUpd P.b 0 m = 1 := by
        simp only [kwUpd, hm, ↓reduceIte, pow_zero]
        exact max_eq_left hm1
      rw [kwFightR_zero, hu, zero_mul, zero_add, div_self hm.ne']
      simp
    rcases le_or_gt (P.b ^ n) m with h | h
    · have hD1 : kwFightR P.b n m * (1 - m) + m = 1 := by
        rw [kwFightR_of_le P hn.ne' h]
        ring
      rw [hD1, div_one, div_one, kwUpd_of_ge P h, kwFightR_of_le P hn.ne' h, one_mul]
      exact ⟨rfl, rfl⟩
    · have h1m' : (1 : ℝ) - m ≠ 0 := by linarith [P.bpow_le_one n]
      have hD1 : kwFightR P.b n m * (1 - m) + m = m / P.b ^ n := by
        have := kw_fightbar P hn.ne' h
        linear_combination this
      rw [hD1, kwUpd_of_le P hm h.le, kwFightR_of_lt P hn.ne' h]
      constructor
      · field_simp
      · field_simp

/-! ### Exercise 243.1 -/

theorem kwσ_behav (i : Option (Fin K)) (t : kwTypes K i) :
    IsBehavStrategy (chainStoreForm K).toSimultaneous i (kwσ K P i t) :=
  fun h hn _ => ⟨(kwσ_mem P i t h).1, fun x hx => absurd
    ((mem_actionSetOf_toSimultaneous _).mpr (chainStore_mem_of_isNonterminal hn x)) hx,
    (kwσ_mem P i t h).2⟩

/-- **Exercise 243.1** (O&R, p. 243). The pair `((σᵢ), (µᵢ))` of Example 239.1 is a perfect
Bayesian equilibrium (Definition 232.1) of the perturbed chain-store game, for every number `K`
of challengers and all parameters `a > 1`, `0 < b < 1`, `0 < ε < 1`. -/
theorem exercise_243_1 : IsPBE (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) where
  behav := kwσ_behav P
  beliefs i h _ := by
    have hm := kwBelief_mem P K h
    rcases i with _ | k
    · refine ⟨fun t => ?_, ?_⟩
      · simp only [kwμ, ↓reduceIte]
        split_ifs <;> linarith
      · rw [kw_sum_cs]
        simp only [kwμ, kwR_val, kwT_val, ↓reduceIte]
        norm_num
    · refine ⟨fun t => by simp [kwμ], ?_⟩
      rw [kw_sum_ch]
      simp [kwμ]
  seqRational h hn i hi t s hs := by
    rcases i with _ | k
    · rw [kw_value_cs P t hn.1]
      exact kw_typePayoff_cs_le P t s hs hn.1
    · have hpos := kw_player_some (K := K) ((mem_players_toSimultaneous _).mp hi).symm
      rw [kw_typePayoff_ch, kw_typePayoff_ch, kw_sum_cs, kw_sum_cs,
        kw_expect_ch P k (kwθ K (kwR K)) s hs hn.1 hpos,
        kw_expect_ch P k (kwθ K (kwT K)) s hs hn.1 hpos,
        kw_expect_ch P k (kwθ K (kwR K)) _ (kwσ_behav P _ t) hn.1 hpos,
        kw_expect_ch P k (kwθ K (kwT K)) _ (kwσ_behav P _ t) hn.1 hpos]
      have hpos1 : chainStorePos (h ++ [true]) = (k.val, true) := by
        rw [chainStorePos_append_singleton, hpos]
        simp [chainStoreNext]
      have hb1 : kwBelief K P.b P.ε (h ++ [true]) = kwBelief K P.b P.ε h :=
        (claim_12_3_w P h).1 (by rw [hpos]) true
      have eR : kwσ K P none (kwθ K (kwR K) none) (h ++ [true]) false =
          kwFightR P.b (K - (k.val + 1)) (kwBelief K P.b P.ε h) := by
        rw [kwθ_none, kwσ_cs, hpos1, hb1]
        simp [kwMix, kwFight, kwR_val]
      have eT : kwσ K P none (kwθ K (kwT K) none) (h ++ [true]) false = 1 := by
        rw [kwθ_none, kwσ_cs]
        simp [kwMix, kwFight, kwT_val]
      have eμR : kwμ K P none h (kwR K) = 1 - kwBelief K P.b P.ε h := by simp [kwμ, kwR_val]
      have eμT : kwμ K P none h (kwT K) = kwBelief K P.b P.ε h := by simp [kwμ, kwT_val]
      have hK : K - k.val = (K - (k.val + 1)) + 1 := by have := k.isLt; omega
      have eσ : kwσ K P (some k) t h true =
          1 - kwOut P.a P.b ((K - (k.val + 1)) + 1) (kwBelief K P.b P.ε h) := by
        simp only [kwσ_ch, hpos, kwMix, ↓reduceIte]
        rw [hK]
      rw [eR, eT, eμR, eμT, eσ]
      obtain ⟨h1, -, h3⟩ := hs h hn hi
      rw [Fintype.sum_bool] at h3
      have hopt := kw_challenger_opt P (K - (k.val + 1)) (m := kwBelief K P.b P.ε h) (h1 true)
        (by linarith [h1 false])
      linear_combination hopt
  correctInitial i := by
    funext t
    rcases i with _ | k
    · simp [kwμ, kwGame, kwPrior, kwBelief_nil]
    · simp [kwμ, kwGame, kwPrior]
  actionDetermined h a ha := by
    refine ⟨fun i hi => ?_, fun i _ a' _ he => ?_⟩
    · rcases i with _ | k
      · have hp : (chainStorePos h).2 = false := by
          by_contra hc
          simp only [Bool.not_eq_false] at hc
          exact hi (chainStore_player_of_pending hc).symm
        funext t
        simp only [kwμ, ↓reduceIte, (claim_12_3_w P h).1 hp a]
      · funext t
        simp [kwμ]
    · have e : a = a' := he
      subst e
      rfl
  bayes h a ha i hi hex t' := by
    have hn : (chainStoreForm K).IsNonterminal h :=
      (chainStoreForm K).isNonterminal_iff.mpr ⟨a, ha⟩
    have hi' := (mem_players_toSimultaneous _).mp hi
    obtain ⟨t0, hμ0, hσ0⟩ := hex
    change kwμ K P i (h ++ [a]) t' = kwσ K P i t' h a * kwμ K P i h t' /
      ∑ t, kwσ K P i t h a * kwμ K P i h t
    rcases i with _ | k
    · have hσ0' : 0 < kwσ K P none t0 h a := hσ0
      have hp := kw_player_none hn hi'.symm
      rcases hq : chainStorePos h with ⟨j, p⟩
      rw [hq] at hp
      subst hp
      have hm := kwBelief_mem P K h
      have eσ : ∀ t x, kwσ K P none t h x = kwMix (kwFight P.b (decide (t.val = 1))
          (K - (j + 1)) (kwBelief K P.b P.ε h)) x := fun t x => by rw [kwσ_cs, hq]
      have eR : ∀ x, kwσ K P none (kwR K) h x =
          kwMix (kwFightR P.b (K - (j + 1)) (kwBelief K P.b P.ε h)) x := fun x => by
        rw [eσ]
        simp [kwFight, kwR_val]
      have eT : ∀ x, kwσ K P none (kwT K) h x = kwMix 1 x := fun x => by
        rw [eσ]
        simp [kwFight, kwT_val]
      have eμR : kwμ K P none h (kwR K) = 1 - kwBelief K P.b P.ε h := by simp [kwμ, kwR_val]
      have eμT : kwμ K P none h (kwT K) = kwBelief K P.b P.ε h := by simp [kwμ, kwT_val]
      have hb : kwBelief K P.b P.ε (h ++ [a]) =
          if a then 0 else kwUpd P.b (K - (j + 1)) (kwBelief K P.b P.ε h) := by
        rw [kwBelief_append_singleton, hq]
        simp [kwBelStep]
      have eμR' : kwμ K P none (h ++ [a]) (kwR K) =
          1 - (if a then 0 else kwUpd P.b (K - (j + 1)) (kwBelief K P.b P.ε h)) := by
        simp only [kwμ, kwR_val, ↓reduceIte, hb]
        simp
      have eμT' : kwμ K P none (h ++ [a]) (kwT K) =
          (if a then 0 else kwUpd P.b (K - (j + 1)) (kwBelief K P.b P.ε h)) := by
        simp only [kwμ, kwT_val, ↓reduceIte, hb]
      have hD : 0 < kwMix (kwFightR P.b (K - (j + 1)) (kwBelief K P.b P.ε h)) a *
          (1 - kwBelief K P.b P.ε h) + kwMix 1 a * kwBelief K P.b P.ε h := by
        have hsum : 0 < ∑ t, kwσ K P none t h a * kwμ K P none h t := by
          refine Finset.sum_pos' (fun t _ => mul_nonneg ((kwσ_mem P _ t h).1 a) ?_)
            ⟨t0, Finset.mem_univ _, mul_pos hσ0' hμ0⟩
          rcases kw_cs_cases t with rfl | rfl
          · rw [eμR]
            linarith
          · rw [eμT]
            linarith
        rwa [kw_sum_cs, eR, eT, eμR, eμT] at hsum
      obtain ⟨b1, b2⟩ := kw_bayes_cs P (K - (j + 1)) hm.1 hm.2 a hD
      rw [kw_sum_cs, eR, eT, eμR, eμT]
      rcases kw_cs_cases t' with rfl | rfl
      · rw [eR, eμR, eμR']
        exact b2
      · rw [eT, eμT, eμT']
        exact b1
    · have hσ0' : kwσ K P (some k) t0 h a ≠ 0 := hσ0.ne'
      have e3 : ∀ τ, kwσ K P (some k) τ h a = kwσ K P (some k) t0 h a := fun τ => by
        rw [kwσ_ch, kwσ_ch]
      simp only [kwμ, reduceCtorEq, ↓reduceIte, mul_one]
      rw [kw_sum_ch, e3 t', e3 ⟨0, by simp⟩, div_self hσ0']

/-! ### Example 239.1 and the regular chain-store's value on the graph -/

/-- **Example 239.1** (O&R, pp. 239-241). In the perturbed chain-store game `kwGame K P` (payoffs:
`kwPay_flatten_cs`, `kwPay_flatten_ch`): the prior gives `T` probability `ε`; after the entry of
challenger `t(h) = j + 1` the regular chain-store cooperates if `t(h) = K`, fights if
`t(h) ≤ K − 1` and `µ_CS(h)(T) ≥ b^{K−t(h)}`, and otherwise fights with probability
`(1 − b^{K−t(h)})µ / ((1 − µ)b^{K−t(h)})`; the tough one fights; challenger `k + 1` stays out
with probability `1`, `1/a` or `0` according as `µ` is above, on or below `b^{K−k}`; the beliefs
start at `ε`, are unchanged by a challenger's move, and after a response become `0` after `C`
and `max{b^{K−t(h)}, µ}` (`0` if `µ = 0`) after `F`; and this pair is a perfect Bayesian
equilibrium (Exercise 243.1). -/
theorem example_239_1 :
    (kwGame K P).prior none (kwT K) = P.ε ∧ (kwGame K P).prior none (kwR K) = 1 - P.ε ∧
    (∀ h j, chainStorePos h = (j, true) → j + 1 = K → kwσ K P none (kwR K) h true = 1) ∧
    (∀ h j, chainStorePos h = (j, true) → j + 1 ≤ K - 1 →
      P.b ^ (K - (j + 1)) ≤ kwBelief K P.b P.ε h → kwσ K P none (kwR K) h false = 1) ∧
    (∀ h j, chainStorePos h = (j, true) → j + 1 ≤ K - 1 →
      kwBelief K P.b P.ε h < P.b ^ (K - (j + 1)) → kwσ K P none (kwR K) h false =
        (1 - P.b ^ (K - (j + 1))) * kwBelief K P.b P.ε h /
          ((1 - kwBelief K P.b P.ε h) * P.b ^ (K - (j + 1)))) ∧
    (∀ h, kwσ K P none (kwT K) h false = 1) ∧
    (∀ (k : Fin K) τ h, chainStorePos h = (k.val, false) →
      P.b ^ (K - k.val) < kwBelief K P.b P.ε h → kwσ K P (some k) τ h false = 1) ∧
    (∀ (k : Fin K) τ h, chainStorePos h = (k.val, false) →
      kwBelief K P.b P.ε h = P.b ^ (K - k.val) → kwσ K P (some k) τ h false = 1 / P.a) ∧
    (∀ (k : Fin K) τ h, chainStorePos h = (k.val, false) →
      kwBelief K P.b P.ε h < P.b ^ (K - k.val) → kwσ K P (some k) τ h true = 1) ∧
    kwμ K P none [] (kwT K) = P.ε ∧
    (∀ h j x, chainStorePos h = (j, false) → kwμ K P none (h ++ [x]) = kwμ K P none h) ∧
    (∀ h j, chainStorePos h = (j, true) → kwBelief K P.b P.ε (h ++ [true]) = 0) ∧
    (∀ h j, chainStorePos h = (j, true) → 0 < kwBelief K P.b P.ε h →
      kwBelief K P.b P.ε (h ++ [false]) = max (P.b ^ (K - (j + 1))) (kwBelief K P.b P.ε h)) ∧
    (∀ h j, chainStorePos h = (j, true) → kwBelief K P.b P.ε h = 0 →
      kwBelief K P.b P.ε (h ++ [false]) = 0) ∧
    IsPBE (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) := by
  refine ⟨by simp [kwGame, kwPrior, kwT_val], by simp [kwGame, kwPrior, kwR_val],
    fun h j hp hj => ?_, fun h j hp hj hm => ?_, fun h j hp hj hm => ?_, fun h => ?_,
    fun k τ h hp hm => ?_, fun k τ h hp hm => ?_, fun k τ h hp hm => ?_, by simp [kwμ, kwT_val,
    kwBelief_nil], fun h j x hp => ?_, fun h j hp => ?_, fun h j hp hm => ?_, fun h j hp hm => ?_,
    exercise_243_1 P⟩
  · rw [kwσ_cs, hp, show K - (j + 1) = 0 by omega]
    simp [kwMix, kwFight, kwR_val, kwFightR_zero]
  · rw [kwσ_cs, hp]
    simp only [kwMix, kwFight, kwR_val, Bool.false_eq_true, ↓reduceIte]
    simp only [zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact kwFightR_of_le P (by omega) hm
  · rw [kwσ_cs, hp]
    simp only [kwMix, kwFight, kwR_val, Bool.false_eq_true, ↓reduceIte]
    simp only [zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact kwFightR_of_lt P (by omega) hm
  · rw [kwσ_cs]
    simp [kwMix, kwFight, kwT_val]
  · rw [kwσ_ch, hp]
    simp [kwMix, kwOut_of_gt P hm]
  · rw [kwσ_ch, hp, hm]
    simp [kwMix, kwOut_of_eq]
  · rw [kwσ_ch, hp]
    simp [kwMix, kwOut_of_lt P hm]
  · funext t
    simp only [kwμ, ↓reduceIte, (claim_12_3_w P h).1 (by rw [hp]) x]
  · exact (claim_12_3_w P h).2.1 (by rw [hp])
  · rw [kwBelief_append_singleton, hp]
    simp [kwBelStep, kwUpd, hm]
  · rw [kwBelief_append_singleton, hp, hm]
    simp [kwBelStep, kwUpd]

/-- **Claim** (O&R, §12.3.2, p. 243), in terms of Definition 232.1's expected payoffs: at a
challenger's history `h` whose belief is on the graph (`µ_CS(h)(T) = b^{K−j}` before challenger
`j + 1` moves), the regular chain-store's expected payoff under the pair is its payoff so far plus
`1` (the challenger's `Out` probability `1/a` makes `(1/a)·a + (1 − 1/a)·0 = 1`), which is what
makes fighting at the preceding entry (`−1 + 1`) as good as cooperating (`0`). -/
theorem claim_12_3_ac_value {h : List Bool} (hh : h ∈ (chainStoreForm K).H) {j : ℕ}
    (hpos : chainStorePos h = (j, false)) (hj : j < K)
    (hm : kwBelief K P.b P.ε h = P.b ^ (K - j)) :
    typePayoff (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) none
      (kwσ K P none (kwR K)) (kwR K) h = kwPayList (kwEventCS P.a false) h + 1 := by
  have hd : decide ((kwR K).val = 1) = false := rfl
  rw [kw_value_cs P _ hh, hd]
  simp only [kwValCS, hpos, Bool.false_eq_true, ↓reduceIte]
  rw [hm, show K - j = (K - j - 1) + 1 by omega, (kwContR_reg P _).2 (Nat.succ_ne_zero _)]

end OR.PerfectBayesian
