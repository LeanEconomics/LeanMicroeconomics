/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.Basic
import ORPerfectInformation.NotableGames

/-!
# The perturbed chain-store game (Example 239.1): definitions and the value recursion

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3.2 (pp. 238-243).

* **The game** (Example 239.1). The game form is project 05's `chainStoreForm K` (§6.5.1: the
  per-period outcomes are flattened into actions, `Out ↦ [false]`, `(In, c) ↦ [true, c]`,
  `c = true` meaning `C`; `none` is the chain-store, `some k` the book's challenger `k + 1`).
  Types `kwTypes K` (`Θ_CS = Fin 2`, `0` regular, `1` tough; every `Θ_k` a singleton), prior
  `kwPrior` (`p_CS(T) = ε`), payoffs `kwPayoff` (sums of the per-period payoffs `kwEventCS`,
  `kwEventCh`; `kwPay_flatten_cs`, `kwPay_flatten_ch` give the book's formulas on `Q^K`),
  the parameters `KWParams` (`a > 1`, `0 < b < 1`, `0 < ε < 1`), the game `kwGame`.
* **The pair of Example 239.1.** The challengers' belief `kwBelief` (`µ_CS(h)(T)`, updated by
  `kwBelStep`), the regular chain-store's fighting probability `kwFightR`, the challengers'
  probability of `Out` (`kwOut`), the profile `kwσ` and the beliefs `kwμ`.
* **The regular and tough chain-store's continuation values** `kwContR` (before a challenger
  moves) and `kwContQ` (after an entry) under the pair, and the optimality of the prescribed
  responses (`kwContQ_opt`): these are the inductive step of Exercise 243.1, completed in
  `ORPerfectBayesian.ChainStorePBE`.
* **The analysis on pp. 240-243**: `claim_12_3_u` (payoff rankings), `claim_12_3_w`,
  `claim_12_3_aa` (belief transitions), `claim_12_3_x` (the path up to `k*`, with the printed
  parenthetical false for challenger `k* − 1`: `claim_12_3_x_printed_false`), `claim_12_3_y`
  (the fighting probability increases towards the graph), `claim_12_3_ab`, `claim_12_3_ad`
  (the fighting probability is `b` on the graph, below `b` below it, above `b` above it),
  `claim_12_3_ac` (the challenger's mixing makes the regular chain-store indifferent; its
  continuation value on the graph is `1`), `claim_12_3_ae` (the number of periods after the
  first entry is independent of `K` once `K ≥ n̄`; `claim_12_3_ae_printed_false`),
  `claim_12_3_t` (the unique SPE of the chain-store game, project 05's `claim_6_5_e`).

## Departures

* The first challenger to enter on the path, `k*`, is described by `kwIsKStar` (the book's
  "smallest `k` with `ε < b^{K−k+1}`"), indexed by the number `j* = k* − 1` of earlier periods;
  it exists iff `ε < b` (`kw_exists_kstar_iff`), which the book leaves implicit.
* The book's parenthetical on p. 241 (a challenger before `k*` who enters is fought by both
  types and the belief stays `ε`) is false for challenger `k* − 1`; the corrected statement
  holds for challengers `1, …, k* − 2` (`claim_12_3_x`, `claim_12_3_x_printed_false`). The
  challengers before `k*` stay out for sure except challenger `k* − 1` in the knife-edge case
  `ε = b^{K−k*+2}`, and the regular chain-store randomises after the entry of challenger `k*`
  only if `k* < K` (if `k* = K` it cooperates).
* "`K − k*` is independent of the length of the game" holds for `K ≥ n̄`, where
  `n̄ = max{n : bⁿ > ε}` (`claim_12_3_ae`); it is false in general (`claim_12_3_ae_printed_false`).
* "The chain-store's expected payoff 0 regardless of its future actions" (p. 243) is read as
  the regular chain-store's indifference between fighting and cooperating (`claim_12_3_ac`).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.StrategicGames

/-! ### Parameters, types and priors -/

/-- The parameters of Example 239.1 (O&R, pp. 239-240): the chain-store's payoff `a > 1` when a
challenger stays out, a challenger's payoff `0 < b < 1` from accommodated entry, and the prior
probability `0 < ε < 1` that the chain-store is tough. -/
structure KWParams where
  /-- The chain-store's payoff in a period in which the challenger stays out. -/
  a : ℝ
  /-- A challenger's payoff from accommodated entry. -/
  b : ℝ
  /-- The prior probability that the chain-store is tough. -/
  ε : ℝ
  one_lt_a : 1 < a
  b_pos : 0 < b
  b_lt_one : b < 1
  ε_pos : 0 < ε
  ε_lt_one : ε < 1

/-- A concrete choice of the parameters: `a = 2`, `b = 1/2`, `ε = 1/10`. -/
noncomputable def kwEx : KWParams where
  a := 2
  b := 1 / 2
  ε := 1 / 10
  one_lt_a := by norm_num
  b_pos := by norm_num
  b_lt_one := by norm_num
  ε_pos := by norm_num
  ε_lt_one := by norm_num

/-- The type sets of Example 239.1: the chain-store (`none`) has the two types `0` (regular)
and `1` (tough), every challenger a single type. -/
abbrev kwTypes (K : ℕ) : Option (Fin K) → Type := fun i => Fin (cond i.isSome 1 2)

/-- The regular type `R` of the chain-store. -/
def kwR (K : ℕ) : kwTypes K none := ⟨0, by simp⟩

/-- The tough type `T` of the chain-store. -/
def kwT (K : ℕ) : kwTypes K none := ⟨1, by simp⟩

/-- The type profile in which the chain-store has type `t`. -/
def kwθ (K : ℕ) (t : kwTypes K none) : (i : Option (Fin K)) → kwTypes K i
  | none => t
  | some _ => ⟨0, by simp⟩

theorem kw_sum_cs (K : ℕ) (f : kwTypes K none → ℝ) : ∑ t, f t = f (kwR K) + f (kwT K) :=
  Fin.sum_univ_two f

theorem kw_sum_ch (K : ℕ) (k : Fin K) (f : kwTypes K (some k) → ℝ) :
    ∑ t, f t = f ⟨0, by simp⟩ :=
  Fin.sum_univ_one f

theorem kw_ch_eq {K : ℕ} {k : Fin K} (t t' : kwTypes K (some k)) : t = t' := by
  have h1 : t.val < 1 := t.isLt
  have h2 : t'.val < 1 := t'.isLt
  exact Fin.ext (by omega)

/-- A type profile is determined by the chain-store's type. -/
theorem kw_prof_ext {K : ℕ} {θ θ' : (i : Option (Fin K)) → kwTypes K i}
    (h : θ none = θ' none) : θ = θ' := by
  funext i
  rcases i with _ | k
  · exact h
  · exact kw_ch_eq _ _

theorem kwθ_none (K : ℕ) (t : kwTypes K none) : kwθ K t none = t := rfl

theorem kw_prof_eq_kwθ {K : ℕ} (θ : (i : Option (Fin K)) → kwTypes K i) :
    θ = kwθ K (θ none) :=
  kw_prof_ext rfl

/-- Type profiles correspond to the chain-store's types. -/
def kwProfEquiv (K : ℕ) : ((i : Option (Fin K)) → kwTypes K i) ≃ kwTypes K none where
  toFun θ := θ none
  invFun t := kwθ K t
  left_inv θ := (kw_prof_eq_kwθ θ).symm
  right_inv _ := rfl

theorem kw_cs_cases {K : ℕ} (t : kwTypes K none) : t = kwR K ∨ t = kwT K := by
  have ht : t.val < 2 := t.isLt
  rcases (by omega : t.val = 0 ∨ t.val = 1) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem kwR_val (K : ℕ) : (kwR K).val = 0 := rfl

theorem kwT_val (K : ℕ) : (kwT K).val = 1 := rfl

/-- The prior of Example 239.1: `p_CS(T) = ε`, `p_CS(R) = 1 − ε`. -/
noncomputable def kwPrior (K : ℕ) (P : KWParams) : (i : Option (Fin K)) → kwTypes K i → ℝ :=
  fun i t => if i = none then (if t.val = 1 then P.ε else 1 - P.ε) else 1

/-! ### Payoffs -/

/-- Fold a real quantity along a chain-store history: starting from `init`, the action `x`
taken in the state `st` (project 05's `chainStorePos`) turns `v` into `f st v x`. -/
def kwFold (f : ℕ × Bool → ℝ → Bool → ℝ) (init : ℝ) (h : List Bool) : ℝ :=
  (h.foldl (fun p x => (chainStoreNext p.1 x, f p.1 p.2 x)) ((0, false), init)).2

theorem kwFold_fst (f : ℕ × Bool → ℝ → Bool → ℝ) (init : ℝ) (h : List Bool) :
    (h.foldl (fun p x => (chainStoreNext p.1 x, f p.1 p.2 x)) ((0, false), init)).1 =
      chainStorePos h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.foldl_append, chainStorePos_append_singleton, ← ih]
    rfl

theorem kwFold_nil (f : ℕ × Bool → ℝ → Bool → ℝ) (init : ℝ) : kwFold f init [] = init := rfl

theorem kwFold_append_singleton (f : ℕ × Bool → ℝ → Bool → ℝ) (init : ℝ) (h : List Bool)
    (x : Bool) : kwFold f init (h ++ [x]) = f (chainStorePos h) (kwFold f init h) x := by
  unfold kwFold
  rw [List.foldl_append, ← kwFold_fst f init h]
  rfl

/-- The regular (`tough = false`) or tough chain-store's payoff from fighting an entrant. -/
noncomputable def kwCostF (tough : Bool) : ℝ := if tough then 0 else -1

/-- The regular or tough chain-store's payoff from accommodating an entrant. -/
noncomputable def kwCostC (tough : Bool) : ℝ := if tough then -1 else 0

/-- The chain-store's payoff from the action `x` taken in the state `st` (O&R, p. 240): `a` when
the challenger stays out, `kwCostC`/`kwCostF` when it responds to an entry. -/
noncomputable def kwEventCS (a : ℝ) (tough : Bool) (st : ℕ × Bool) (x : Bool) : ℝ :=
  if st.2 then (if x then kwCostC tough else kwCostF tough) else (if x then 0 else a)

/-- Challenger `k + 1`'s payoff from the action `x` taken in the state `st` (O&R, p. 239): `b`
after `(In, C)`, `b − 1` after `(In, F)` in its own period. -/
noncomputable def kwEventCh (b : ℝ) (k : ℕ) (st : ℕ × Bool) (x : Bool) : ℝ :=
  if st.1 = k ∧ st.2 = true then (if x then b else b - 1) else 0

/-- Accumulated payoffs along a history. -/
noncomputable def kwPayList (e : ℕ × Bool → Bool → ℝ) (h : List Bool) : ℝ :=
  kwFold (fun st v x => v + e st x) 0 h

theorem kwPayList_nil (e : ℕ × Bool → Bool → ℝ) : kwPayList e [] = 0 := rfl

theorem kwPayList_append_singleton (e : ℕ × Bool → Bool → ℝ) (h : List Bool) (x : Bool) :
    kwPayList e (h ++ [x]) = kwPayList e h + e (chainStorePos h) x :=
  kwFold_append_singleton _ _ _ _

/-- The chain-store's payoff in one period (O&R, p. 240): `a` after `Out`, `0`/`−1` after
`(In, C)` and `−1`/`0` after `(In, F)` for the regular/tough type. -/
noncomputable def kwCityCS (a : ℝ) (tough : Bool) : Option Bool → ℝ
  | none => a
  | some true => kwCostC tough
  | some false => kwCostF tough

/-- A challenger's payoff in its own period (O&R, p. 239): `0` after `Out`, `b` after
`(In, C)`, `b − 1` after `(In, F)`. -/
noncomputable def kwCityCh (b : ℝ) : Option Bool → ℝ
  | none => 0
  | some true => b
  | some false => b - 1

/-- The chain-store's payoff is the sum of its payoffs in the periods (O&R, p. 240). -/
theorem kwPay_flatten_cs (a : ℝ) (tough : Bool) (q : List (Option Bool)) :
    kwPayList (kwEventCS a tough) (chainStoreFlatten q) = (q.map (kwCityCS a tough)).sum := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton q x ih =>
    rw [chainStoreFlatten_append_singleton, List.map_append, List.sum_append, ← ih]
    cases x with
    | none =>
      rw [chainStoreChunk, kwPayList_append_singleton, chainStorePos_flatten]
      simp [kwEventCS, kwCityCS]
    | some c =>
      rw [chainStoreChunk, show [true, c] = [true] ++ [c] from rfl, ← List.append_assoc,
        kwPayList_append_singleton, kwPayList_append_singleton, chainStorePos_flatten_in,
        chainStorePos_flatten]
      cases c <;> simp [kwEventCS, kwCityCS]

/-- Challenger `k + 1`'s payoff is its payoff in period `k + 1` (O&R, p. 239). -/
theorem kwPay_flatten_ch (b : ℝ) (k : ℕ) (q : List (Option Bool)) :
    kwPayList (kwEventCh b k) (chainStoreFlatten q) = kwCityCh b (q.getD k none) := by
  induction q using List.reverseRecOn with
  | nil => simp [kwCityCh, kwPayList_nil, chainStoreFlatten]
  | append_singleton q x ih =>
    rw [chainStoreFlatten_append_singleton]
    have hget : (q ++ [x]).getD k none = if k = q.length then x else q.getD k none := by
      rcases lt_trichotomy k q.length with hk | rfl | hk
      · simp [List.getElem?_append_left hk, hk.ne]
      · simp
      · have h1 : (q ++ [x]).length ≤ k := by simp; omega
        simp [List.getElem?_eq_none h1, List.getElem?_eq_none hk.le, hk.ne']
    rw [hget]
    cases x with
    | none =>
      rw [chainStoreChunk, kwPayList_append_singleton, chainStorePos_flatten, ih]
      by_cases hk : k = q.length
      · subst hk
        simp [kwEventCh, kwCityCh]
      · simp [kwEventCh, hk]
    | some c =>
      rw [chainStoreChunk, show [true, c] = [true] ++ [c] from rfl, ← List.append_assoc,
        kwPayList_append_singleton, kwPayList_append_singleton, chainStorePos_flatten_in,
        chainStorePos_flatten, ih]
      by_cases hk : k = q.length
      · subst hk
        cases c <;> simp [kwEventCh, kwCityCh]
      · simp [kwEventCh, hk, Ne.symm hk]

/-- The payoff functions of Example 239.1: the chain-store's (type-dependent) sum of its
per-period payoffs, challenger `k + 1`'s (type-independent) payoff in its period. -/
noncomputable def kwPayoff (K : ℕ) (P : KWParams) :
    Option (Fin K) → ((i : Option (Fin K)) → kwTypes K i) → List Bool → ℝ
  | none, θ, z => kwPayList (kwEventCS P.a (decide ((θ none).val = 1))) z
  | some k, _, z => kwPayList (kwEventCh P.b k.val) z

theorem kwPrior_pos (K : ℕ) (P : KWParams) : ∀ i t, 0 < kwPrior K P i t := by
  intro i t
  have := P.ε_pos
  have := P.ε_lt_one
  rcases i with _ | k
  · simp only [kwPrior, ↓reduceIte]
    split_ifs <;> linarith
  · simp [kwPrior]

theorem kwPrior_sum (K : ℕ) (P : KWParams) : ∀ i, ∑ t, kwPrior K P i t = 1 := by
  intro i
  rcases i with _ | k
  · rw [kw_sum_cs]
    simp only [kwPrior, kwR_val, kwT_val, ↓reduceIte]
    norm_num
  · rw [kw_sum_ch]
    simp [kwPrior]

/-- **Example 239.1** (O&R, pp. 239-240). The perturbed chain-store game: the Bayesian extensive
game with observable actions with the chain-store game form of §6.5.1, the types `kwTypes`, the
prior `kwPrior` and the payoffs `kwPayoff`. -/
noncomputable def kwGame (K : ℕ) (P : KWParams) :
    BEGOA (chainStoreForm K).toSimultaneous (kwTypes K) where
  prior := kwPrior K P
  prior_pos := kwPrior_pos K P
  prior_sum := kwPrior_sum K P
  payoff := kwPayoff K P

/-! ### The strategies and beliefs of Example 239.1 -/

/-- `max{b^n, µ}` if `µ > 0`, else `0`: the belief after a fought entry with `n` periods to go. -/
noncomputable def kwUpd (b : ℝ) (n : ℕ) (m : ℝ) : ℝ := if 0 < m then max (b ^ n) m else 0

/-- The challengers' updating of `µ_CS(h)(T)` (O&R, p. 241) when `x` is taken in the state
`st`: unchanged after a challenger's move; after the response to the entry of challenger
`k = st.1 + 1`, `0` after `C` and `max{b^{K−k}, µ}` (or `0` if `µ = 0`) after `F`. -/
noncomputable def kwBelStep (K : ℕ) (b : ℝ) (st : ℕ × Bool) (m : ℝ) (x : Bool) : ℝ :=
  if st.2 then (if x then 0 else kwUpd b (K - (st.1 + 1)) m) else m

/-- `µ_CS(h)(T)`, the challengers' belief that the chain-store is tough after `h`. -/
noncomputable def kwBelief (K : ℕ) (b ε : ℝ) (h : List Bool) : ℝ := kwFold (kwBelStep K b) ε h

/-- The regular chain-store's probability of fighting with `n` periods to go after the current
one and belief `µ` (O&R, pp. 240-241): `0` (`C`) if `n = 0`; `1` (`F`) if `µ ≥ bⁿ`; else
`m_CS`: `(1 − bⁿ)µ / ((1 − µ)bⁿ)`. -/
noncomputable def kwFightR (b : ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  if n = 0 then 0 else if b ^ n ≤ m then 1 else (1 - b ^ n) * m / ((1 - m) * b ^ n)

/-- The chain-store's probability of fighting: `1` for the tough type. -/
noncomputable def kwFight (b : ℝ) (tough : Bool) (n : ℕ) (m : ℝ) : ℝ :=
  if tough then 1 else kwFightR b n m

/-- A challenger's probability of `Out` with `n` periods to go including its own and belief `µ`
(O&R, p. 241): `1` if `µ > bⁿ`, `1/a` (`m_k`) if `µ = bⁿ`, `0` if `µ < bⁿ`. -/
noncomputable def kwOut (a b : ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  if b ^ n < m then 1 else if m = b ^ n then 1 / a else 0

/-- The mixed action putting probability `p` on `false` (`Out`, `F`) and `1 − p` on `true`. -/
noncomputable def kwMix (p : ℝ) (x : Bool) : ℝ := if x then 1 - p else p

/-- The profile `(σᵢ)` of Example 239.1 (O&R, pp. 240-241); `σ_CS(θ)(h)` after an entry,
`σ_k(h)` before challenger `k = (chainStorePos h).1 + 1` moves. -/
noncomputable def kwσ (K : ℕ) (P : KWParams) :
    (i : Option (Fin K)) → kwTypes K i → List Bool → Bool → ℝ :=
  fun i t h => if i = none then
      kwMix (kwFight P.b (decide (t.val = 1)) (K - ((chainStorePos h).1 + 1))
        (kwBelief K P.b P.ε h))
    else kwMix (kwOut P.a P.b (K - (chainStorePos h).1) (kwBelief K P.b P.ε h))

/-- The beliefs `(µᵢ)` of Example 239.1: `µ_CS(h)(T) = kwBelief`, and the challengers' (trivial)
singleton beliefs. -/
noncomputable def kwμ (K : ℕ) (P : KWParams) :
    (i : Option (Fin K)) → List Bool → kwTypes K i → ℝ :=
  fun i h t => if i = none then
      (if t.val = 1 then kwBelief K P.b P.ε h else 1 - kwBelief K P.b P.ε h) else 1

/-! ### Basic facts -/


variable (P : KWParams)

theorem KWParams.a_pos : 0 < P.a := lt_trans zero_lt_one P.one_lt_a

theorem KWParams.bpow_pos (n : ℕ) : 0 < P.b ^ n := pow_pos P.b_pos n

theorem KWParams.bpow_le_one (n : ℕ) : P.b ^ n ≤ 1 := pow_le_one₀ P.b_pos.le P.b_lt_one.le

theorem KWParams.bpow_succ_lt (n : ℕ) : P.b ^ (n + 1) < P.b ^ n := by
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (P.bpow_pos n) P.b_lt_one

/-- `bⁿ` is strictly decreasing in `n`. -/
theorem KWParams.bpow_lt {m n : ℕ} (h : m < n) : P.b ^ n < P.b ^ m :=
  lt_of_le_of_lt (pow_le_pow_of_le_one P.b_pos.le P.b_lt_one.le h) (P.bpow_succ_lt m)

theorem KWParams.bpow_le {m n : ℕ} (h : m ≤ n) : P.b ^ n ≤ P.b ^ m :=
  pow_le_pow_of_le_one P.b_pos.le P.b_lt_one.le h

theorem KWParams.bpow_lt_one {n : ℕ} (hn : n ≠ 0) : P.b ^ n < 1 := by
  have := P.bpow_lt (Nat.pos_of_ne_zero hn)
  simpa using this

theorem kwOut_of_lt {n : ℕ} {m : ℝ} (h : m < P.b ^ n) : kwOut P.a P.b n m = 0 := by
  simp [kwOut, not_lt.2 h.le, h.ne]

theorem kwOut_of_eq (n : ℕ) : kwOut P.a P.b n (P.b ^ n) = 1 / P.a := by
  simp [kwOut]

theorem kwOut_of_gt {n : ℕ} {m : ℝ} (h : P.b ^ n < m) : kwOut P.a P.b n m = 1 := by
  simp [kwOut, h]

theorem kwOut_mem (n : ℕ) (m : ℝ) : 0 ≤ kwOut P.a P.b n m ∧ kwOut P.a P.b n m ≤ 1 := by
  have ha := P.a_pos
  have ha1 := P.one_lt_a
  unfold kwOut
  split_ifs
  · norm_num
  · constructor
    · positivity
    · rw [div_le_one ha]
      exact ha1.le
  · norm_num

theorem kwFightR_zero (m : ℝ) : kwFightR P.b 0 m = 0 := by simp [kwFightR]

theorem kwFightR_of_le {n : ℕ} {m : ℝ} (hn : n ≠ 0) (h : P.b ^ n ≤ m) :
    kwFightR P.b n m = 1 := by
  simp [kwFightR, hn, h]

theorem kwFightR_of_lt {n : ℕ} {m : ℝ} (hn : n ≠ 0) (h : m < P.b ^ n) :
    kwFightR P.b n m = (1 - P.b ^ n) * m / ((1 - m) * P.b ^ n) := by
  simp [kwFightR, hn, not_le.2 h]

theorem kwFightR_at_zero (n : ℕ) : kwFightR P.b n 0 = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact kwFightR_zero P 0
  · rw [kwFightR_of_lt P hn.ne' (P.bpow_pos n)]
    simp

theorem kwFightR_mem (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) :
    0 ≤ kwFightR P.b n m ∧ kwFightR P.b n m ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [kwFightR_zero]
    norm_num
  rcases le_or_gt (P.b ^ n) m with h | h
  · rw [kwFightR_of_le P hn.ne' h]
    norm_num
  · rw [kwFightR_of_lt P hn.ne' h]
    have hpos := P.bpow_pos n
    have h1 : 0 < 1 - m := by linarith [P.bpow_le_one n]
    have h2 : 0 ≤ 1 - P.b ^ n := by linarith [P.bpow_le_one n]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    nlinarith

theorem kwFightR_lt_one {n : ℕ} {m : ℝ} (hn : n ≠ 0) (h : m < P.b ^ n) :
    kwFightR P.b n m < 1 := by
  rw [kwFightR_of_lt P hn h]
  have hpos := P.bpow_pos n
  have h1 : 0 < 1 - m := by linarith [P.bpow_le_one n]
  rw [div_lt_one (by positivity)]
  nlinarith

theorem kwFightR_pos {n : ℕ} {m : ℝ} (hn : n ≠ 0) (hm0 : 0 < m) (h : m < P.b ^ n) :
    0 < kwFightR P.b n m := by
  rw [kwFightR_of_lt P hn h]
  have hpos := P.bpow_pos n
  have h1 : 0 < 1 - m := by linarith [P.bpow_le_one n]
  have h2 : 0 < 1 - P.b ^ n := by linarith [P.bpow_lt_one hn]
  positivity

theorem kwFight_mem (tough : Bool) (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) :
    0 ≤ kwFight P.b tough n m ∧ kwFight P.b tough n m ≤ 1 := by
  cases tough
  · exact kwFightR_mem P n hm0
  · simp [kwFight]

theorem kwMix_mem {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (x : Bool) : 0 ≤ kwMix p x := by
  cases x <;> simp [kwMix] <;> linarith [hp.1, hp.2]

theorem kwMix_sum (p : ℝ) : ∑ x, kwMix p x = 1 := by
  rw [Fintype.sum_bool]
  simp [kwMix]

theorem kwUpd_zero (n : ℕ) : kwUpd P.b n 0 = 0 := by simp [kwUpd]

theorem kwUpd_of_le {n : ℕ} {m : ℝ} (hm : 0 < m) (h : m ≤ P.b ^ n) : kwUpd P.b n m = P.b ^ n := by
  simp [kwUpd, hm, h]

theorem kwUpd_of_ge {n : ℕ} {m : ℝ} (h : P.b ^ n ≤ m) : kwUpd P.b n m = m := by
  simp [kwUpd, lt_of_lt_of_le (P.bpow_pos n) h, h]

theorem kwUpd_mem (n : ℕ) {m : ℝ} (hm1 : m ≤ 1) : 0 ≤ kwUpd P.b n m ∧ kwUpd P.b n m ≤ 1 := by
  unfold kwUpd
  split_ifs with h
  · exact ⟨le_trans (P.bpow_pos n).le (le_max_left _ _), max_le (P.bpow_le_one n) hm1⟩
  · norm_num

/-- `µ_CS(h)(T) ∈ [0, 1]` after every history. -/
theorem kwBelief_mem (K : ℕ) (h : List Bool) :
    0 ≤ kwBelief K P.b P.ε h ∧ kwBelief K P.b P.ε h ≤ 1 := by
  induction h using List.reverseRecOn with
  | nil => exact ⟨P.ε_pos.le, P.ε_lt_one.le⟩
  | append_singleton l x ih =>
    unfold kwBelief at ih ⊢
    rw [kwFold_append_singleton]
    unfold kwBelStep
    split_ifs
    · norm_num
    · exact kwUpd_mem P _ ih.2
    · exact ih

theorem kwBelief_nil (K : ℕ) : kwBelief K P.b P.ε [] = P.ε := rfl

theorem kwBelief_append_singleton (K : ℕ) (h : List Bool) (x : Bool) :
    kwBelief K P.b P.ε (h ++ [x]) =
      kwBelStep K P.b (chainStorePos h) (kwBelief K P.b P.ε h) x :=
  kwFold_append_singleton _ _ _ _

/-! ### Continuation values -/

/-- The continuation value, under the pair of Example 239.1, of the regular (`tough = false`)
or tough chain-store before a challenger moves, with `n` periods to go (including the current
one) and belief `µ`. -/
noncomputable def kwContR (a b : ℝ) (tough : Bool) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, m => kwOut a b (n + 1) m * (a + kwContR a b tough n m) +
      (1 - kwOut a b (n + 1) m) *
        (kwFight b tough n m * (kwCostF tough + kwContR a b tough n (kwUpd b n m)) +
          (1 - kwFight b tough n m) * (kwCostC tough + kwContR a b tough n 0))

/-- The continuation value after an entry, with `n` periods to go after the current one. -/
noncomputable def kwContQ (a b : ℝ) (tough : Bool) (n : ℕ) (m : ℝ) : ℝ :=
  kwFight b tough n m * (kwCostF tough + kwContR a b tough n (kwUpd b n m)) +
    (1 - kwFight b tough n m) * (kwCostC tough + kwContR a b tough n 0)

theorem kwContR_zero (a b : ℝ) (tough : Bool) (m : ℝ) : kwContR a b tough 0 m = 0 := rfl

theorem kwContR_succ (a b : ℝ) (tough : Bool) (n : ℕ) (m : ℝ) :
    kwContR a b tough (n + 1) m = kwOut a b (n + 1) m * (a + kwContR a b tough n m) +
      (1 - kwOut a b (n + 1) m) * kwContQ a b tough n m := rfl

/-- Below the next period's graph, the regular chain-store's value after an entry is `0`. -/
theorem kwContQ_reg_eq_zero (n : ℕ)
    (hA : ∀ m, 0 ≤ m → m < P.b ^ n → kwContR P.a P.b false n m = 0)
    (hB : n ≠ 0 → kwContR P.a P.b false n (P.b ^ n) = 1) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : m < P.b ^ n) : kwContQ P.a P.b false n m = 0 := by
  have hR0 : kwContR P.a P.b false n 0 = 0 := hA 0 le_rfl (P.bpow_pos n)
  unfold kwContQ kwFight kwCostF kwCostC
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [kwFightR_zero, kwContR_zero, kwContR_zero]
    ring
  · rcases hm0.eq_or_lt with rfl | hm0'
    · rw [kwUpd_zero, hR0, kwFightR_at_zero]
      ring
    · rw [kwUpd_of_le P hm0' hm.le, hB hn.ne', hR0]
      ring

/-- The regular chain-store's continuation value is `0` below the graph and `1` on it. -/
theorem kwContR_reg (n : ℕ) :
    (∀ m, 0 ≤ m → m < P.b ^ n → kwContR P.a P.b false n m = 0) ∧
      (n ≠ 0 → kwContR P.a P.b false n (P.b ^ n) = 1) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => rfl, fun h => absurd rfl h⟩
  | succ n ih =>
    have hlt := P.bpow_succ_lt n
    have ha0 : P.a ≠ 0 := P.a_pos.ne'
    refine ⟨fun m hm0 hm => ?_, fun _ => ?_⟩
    · rw [kwContR_succ, kwOut_of_lt P hm, kwContQ_reg_eq_zero P n ih.1 ih.2 hm0 (hm.trans hlt)]
      ring
    · rw [kwContR_succ, kwOut_of_eq, ih.1 _ (P.bpow_pos _).le hlt,
        kwContQ_reg_eq_zero P n ih.1 ih.2 (P.bpow_pos _).le hlt]
      field_simp
      ring

theorem kwContR_reg_nonneg (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) : 0 ≤ kwContR P.a P.b false n m := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rcases lt_trichotomy m (P.b ^ (n + 1)) with h | rfl | h
    · rw [(kwContR_reg P (n + 1)).1 m hm0 h]
    · rw [(kwContR_reg P (n + 1)).2 (Nat.succ_ne_zero n)]
      norm_num
    · rw [kwContR_succ, kwOut_of_gt P h]
      linarith [P.a_pos]

/-- On or above the graph, the regular chain-store's continuation value is at least `1`. -/
theorem kwContR_reg_ge_one (n : ℕ) {m : ℝ} (hm : P.b ^ (n + 1) ≤ m) :
    1 ≤ kwContR P.a P.b false (n + 1) m := by
  rcases hm.eq_or_lt with rfl | h
  · rw [(kwContR_reg P (n + 1)).2 (Nat.succ_ne_zero n)]
  · rw [kwContR_succ, kwOut_of_gt P h]
    have := kwContR_reg_nonneg P n (le_trans (P.bpow_pos _).le h.le)
    linarith [P.one_lt_a]

theorem kwContR_tough_nonneg (n : ℕ) (m : ℝ) : 0 ≤ kwContR P.a P.b true n m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    rw [kwContR_succ]
    have hout := kwOut_mem P (n + 1) m
    have hQ : 0 ≤ kwContQ P.a P.b true n m := by
      simp only [kwContQ, kwFight, kwCostF, ↓reduceIte]
      linarith [ih (kwUpd P.b n m)]
    have := ih m
    have h1 : 0 ≤ kwOut P.a P.b (n + 1) m * (P.a + kwContR P.a P.b true n m) :=
      mul_nonneg hout.1 (by linarith [P.a_pos])
    have h2 : 0 ≤ (1 - kwOut P.a P.b (n + 1) m) * kwContQ P.a P.b true n m :=
      mul_nonneg (by linarith [hout.2]) hQ
    linarith

theorem kwContR_tough_zero (n : ℕ) : kwContR P.a P.b true n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kwContR_succ, kwOut_of_lt P (P.bpow_pos _)]
    simp only [kwContQ, kwFight, kwCostF, kwCostC, ↓reduceIte, kwUpd_zero, ih]
    ring

/-- **The one-step optimality** (the core of Exercise 243.1): after an entry, the response
prescribed for each type (fight with probability `kwFight`) gives the maximal continuation
value: neither `F` nor `C` does better. -/
theorem kwContQ_opt (tough : Bool) (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    kwCostF tough + kwContR P.a P.b tough n (kwUpd P.b n m) ≤ kwContQ P.a P.b tough n m ∧
      kwCostC tough + kwContR P.a P.b tough n 0 ≤ kwContQ P.a P.b tough n m := by
  cases tough with
  | true =>
    simp only [kwContQ, kwFight, kwCostF, kwCostC, ↓reduceIte, kwContR_tough_zero]
    constructor
    · linarith
    · linarith [kwContR_tough_nonneg P n (kwUpd P.b n m)]
  | false =>
    have hR0 : kwContR P.a P.b false n 0 = 0 := (kwContR_reg P n).1 0 le_rfl (P.bpow_pos n)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [kwContQ, kwFight, kwCostF, kwCostC, Bool.false_eq_true, ↓reduceIte,
        kwFightR_zero, kwContR_zero]
      norm_num
    rcases lt_or_ge m (P.b ^ n) with h | h
    · rw [kwContQ_reg_eq_zero P n (kwContR_reg P n).1 (kwContR_reg P n).2 hm0 h, hR0]
      simp only [kwCostF, kwCostC, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, by norm_num⟩
      rcases hm0.eq_or_lt with rfl | hm0'
      · rw [kwUpd_zero, hR0]
        norm_num
      · rw [kwUpd_of_le P hm0' h.le, (kwContR_reg P n).2 hn.ne']
        norm_num
    · have hge : 1 ≤ kwContR P.a P.b false n m := by
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact kwContR_reg_ge_one P n' h
      simp only [kwContQ, kwFight, kwCostF, kwCostC, Bool.false_eq_true, ↓reduceIte,
        kwFightR_of_le P hn.ne' h, kwUpd_of_ge P h, hR0]
      constructor <;> linarith

/-! ### Evaluating the profile -/

variable {K : ℕ}

theorem kwσ_ch (k : Fin K) (τ : kwTypes K (some k)) (h : List Bool) (x : Bool) :
    kwσ K P (some k) τ h x =
      kwMix (kwOut P.a P.b (K - (chainStorePos h).1) (kwBelief K P.b P.ε h)) x := by
  simp [kwσ]

theorem kwσ_cs (t : kwTypes K none) (h : List Bool) (x : Bool) :
    kwσ K P none t h x = kwMix (kwFight P.b (decide (t.val = 1))
      (K - ((chainStorePos h).1 + 1)) (kwBelief K P.b P.ε h)) x := by
  simp [kwσ]

/-- The history in which the first `j` challengers stayed out. -/
def kwHOut (j : ℕ) : List Bool := chainStoreFlatten (List.replicate j none)

theorem kwHOut_succ (j : ℕ) : kwHOut (j + 1) = kwHOut j ++ [false] := by
  unfold kwHOut
  rw [List.replicate_succ', chainStoreFlatten_append_singleton]
  rfl

theorem kwHOut_pos (j : ℕ) : chainStorePos (kwHOut j) = (j, false) := by
  rw [kwHOut, chainStorePos_flatten, List.length_replicate]

/-- While nobody enters, the belief stays `ε`. -/
theorem kwBelief_hOut (j : ℕ) : kwBelief K P.b P.ε (kwHOut j) = P.ε := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [kwHOut_succ, kwBelief_append_singleton, kwHOut_pos, ih]
    simp [kwBelStep]

theorem kwHIn_pos (j : ℕ) : chainStorePos (kwHOut j ++ [true]) = (j, true) := by
  rw [chainStorePos_append_singleton, kwHOut_pos]
  simp [chainStoreNext]

theorem kwBelief_hIn (j : ℕ) : kwBelief K P.b P.ε (kwHOut j ++ [true]) = P.ε := by
  rw [kwBelief_append_singleton, kwHOut_pos, kwBelief_hOut]
  simp [kwBelStep]

theorem kwBelief_hIn_resp (j : ℕ) (x : Bool) :
    kwBelief K P.b P.ε (kwHOut j ++ [true] ++ [x]) =
      if x then 0 else kwUpd P.b (K - (j + 1)) P.ε := by
  rw [kwBelief_append_singleton, kwHIn_pos, kwBelief_hIn]
  simp [kwBelStep]

/-! ### Claims of pp. 240-243 -/

/-- **Claim** (O&R, §12.3.2, p. 240). For both types of chain-store the best outcome in any
period is that the challenger stays out; the regular chain-store prefers to accommodate an
entrant than to fight, the tough one prefers to fight. -/
theorem claim_12_3_u (tough : Bool) :
    kwCityCS P.a tough (some true) < kwCityCS P.a tough none ∧
      kwCityCS P.a tough (some false) < kwCityCS P.a tough none ∧
      kwCityCS P.a false (some false) < kwCityCS P.a false (some true) ∧
      kwCityCS P.a true (some true) < kwCityCS P.a true (some false) := by
  have := P.a_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals cases tough
  all_goals simp only [kwCityCS, kwCostC, kwCostF, Bool.false_eq_true, ↓reduceIte]
  all_goals linarith

/-- The first challenger to enter on the path: `j` is the number of earlier periods, so that
challenger `j + 1` is the book's `k*`, the smallest `k` with `ε < b^{K−k+1}` (O&R, p. 241). -/
def kwIsKStar (K : ℕ) (b ε : ℝ) (j : ℕ) : Prop :=
  j < K ∧ ε < b ^ (K - j) ∧ ∀ j' < j, b ^ (K - j') ≤ ε

/-- **Claim** (O&R, §12.3.2, p. 241). `k*` exists iff `ε < b` (for `K ≥ 1`). -/
theorem kw_exists_kstar_iff (hK : 1 ≤ K) : (∃ j, kwIsKStar K P.b P.ε j) ↔ P.ε < P.b := by
  constructor
  · rintro ⟨j, hj, he, _⟩
    have : P.b ^ (K - j) ≤ P.b ^ 1 := P.bpow_le (by omega)
    rw [pow_one] at this
    linarith
  · intro hε
    classical
    have hw : P.ε < P.b ^ (K - (K - 1)) := by
      rw [show K - (K - 1) = 1 by omega, pow_one]
      exact hε
    have hex : ∃ j, P.ε < P.b ^ (K - j) := ⟨K - 1, hw⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j' hj' => not_lt.1 (Nat.find_min hex hj')⟩
    have := Nat.find_min' hex hw
    omega

/-- If `ε > b`, no challenger ever enters on the path (O&R §12.3.2; the case excluded by the
book's "small probability"). -/
theorem kw_no_entry_of_lt (hε : P.b < P.ε) (k : Fin K) (τ : kwTypes K (some k)) :
    kwσ K P (some k) τ (kwHOut k.val) false = 1 := by
  rw [kwσ_ch, kwHOut_pos, kwBelief_hOut]
  have : P.b ^ (K - k.val) ≤ P.b ^ 1 := P.bpow_le (by omega)
  rw [pow_one] at this
  simp [kwMix, kwOut_of_gt P (lt_of_le_of_lt this hε)]

/-- **Claim** (O&R, §12.3.2, p. 241), corrected (`j` = `k* − 1`, challenger `k.val + 1` moves
after `kwHOut k.val`): along the path through period `k*` the belief stays `ε`;
challengers `1, …, k* − 2` stay out; challenger `k* − 1` stays out unless `ε = b^{K−k*+2}` (then
it randomises, `Out` with probability `1/a`); challenger `k*` enters; after its entry the regular
chain-store fights with probability in `(0, 1)` if `k* < K` and cooperates if `k* = K`, the
tough one fights; after `F` the belief is `b^{K−k*}`, after `C` it is `0`. Corrected
parenthetical: if challenger `k ≤ k* − 2` enters, the regular chain-store fights for sure and the
belief after `F` stays `ε`. -/
theorem claim_12_3_x {j : ℕ} (hj : kwIsKStar K P.b P.ε j) :
    (∀ i, kwBelief K P.b P.ε (kwHOut i) = P.ε) ∧
    (∀ (k : Fin K) τ, k.val + 1 < j → kwσ K P (some k) τ (kwHOut k.val) false = 1) ∧
    (∀ (k : Fin K) τ, k.val + 1 = j → P.ε ≠ P.b ^ (K - k.val) →
      kwσ K P (some k) τ (kwHOut k.val) false = 1) ∧
    (∀ (k : Fin K) τ, k.val + 1 = j → P.ε = P.b ^ (K - k.val) →
      kwσ K P (some k) τ (kwHOut k.val) false = 1 / P.a) ∧
    (∀ (k : Fin K) τ, k.val = j → kwσ K P (some k) τ (kwHOut k.val) true = 1) ∧
    (j + 1 < K → 0 < kwσ K P none (kwR K) (kwHOut j ++ [true]) false ∧
      kwσ K P none (kwR K) (kwHOut j ++ [true]) false < 1) ∧
    (j + 1 = K → kwσ K P none (kwR K) (kwHOut j ++ [true]) false = 0) ∧
    kwσ K P none (kwT K) (kwHOut j ++ [true]) false = 1 ∧
    kwBelief K P.b P.ε (kwHOut j ++ [true] ++ [false]) = P.b ^ (K - (j + 1)) ∧
    kwBelief K P.b P.ε (kwHOut j ++ [true] ++ [true]) = 0 ∧
    (∀ i, i + 2 ≤ j → kwσ K P none (kwR K) (kwHOut i ++ [true]) false = 1 ∧
      kwBelief K P.b P.ε (kwHOut i ++ [true] ++ [false]) = P.ε) := by
  obtain ⟨hjK, hε, hmin⟩ := hj
  have hεb : P.ε < P.b ^ (K - (j + 1)) := lt_trans hε (P.bpow_lt (by omega))
  refine ⟨kwBelief_hOut P, fun k τ hk => ?_, fun k τ hk hne => ?_, fun k τ hk he => ?_,
    fun k τ hk => ?_, fun hjK' => ?_, fun hjK' => ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [kwσ_ch, kwHOut_pos, kwBelief_hOut]
    have h1 := hmin (k.val + 1) hk
    have h2 : P.b ^ (K - k.val) < P.b ^ (K - (k.val + 1)) := P.bpow_lt (by omega)
    simp [kwMix, kwOut_of_gt P (lt_of_lt_of_le h2 h1)]
  · rw [kwσ_ch, kwHOut_pos, kwBelief_hOut]
    have h1 := hmin k.val (by omega)
    simp [kwMix, kwOut_of_gt P (lt_of_le_of_ne h1 (Ne.symm hne))]
  · rw [kwσ_ch, kwHOut_pos, kwBelief_hOut, he]
    simp [kwMix, kwOut_of_eq]
  · rw [kwσ_ch, kwHOut_pos, kwBelief_hOut, hk]
    simp [kwMix, kwOut_of_lt P hε]
  · rw [kwσ_cs, kwHIn_pos, kwBelief_hIn]
    simp only [kwR_val, kwMix, kwFight, Bool.false_eq_true, ↓reduceIte]
    exact ⟨kwFightR_pos P (by omega) P.ε_pos hεb,
      kwFightR_lt_one P (by omega) hεb⟩
  · rw [kwσ_cs, kwHIn_pos, kwBelief_hIn, show K - (j + 1) = 0 by omega]
    simp [kwMix, kwFight, kwR_val, kwFightR_zero]
  · rw [kwσ_cs]
    simp [kwMix, kwFight, kwT_val]
  · rw [kwBelief_hIn_resp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact kwUpd_of_le P P.ε_pos hεb.le
  · rw [kwBelief_hIn_resp]
    simp
  · have h1 := hmin (i + 1) (by omega)
    rw [kwσ_cs, kwHIn_pos, kwBelief_hIn, kwBelief_hIn_resp]
    simp only [kwR_val, kwMix, kwFight, Bool.false_eq_true, ↓reduceIte]
    exact ⟨kwFightR_of_le P (by omega) h1, kwUpd_of_ge P h1⟩

/-- **Claim** (O&R, §12.3.2, p. 241), as printed: "if, contrary to its strategy, one of [the
challengers through `k* − 1`] enters then the regular chain-store, as well as the tough one,
responds by fighting, after which the beliefs … are also maintained at `ε`". False for
challenger `k* − 1` (whenever `k* ≥ 2`): the regular chain-store randomises, and after `F` the
belief jumps to `b^{K−k*+1} > ε`. -/
theorem claim_12_3_x_printed_false {j : ℕ} (hj : kwIsKStar K P.b P.ε j) (hj1 : 1 ≤ j) :
    kwσ K P none (kwR K) (kwHOut (j - 1) ++ [true]) false < 1 ∧
      kwBelief K P.b P.ε (kwHOut (j - 1) ++ [true] ++ [false]) ≠ P.ε := by
  obtain ⟨hjK, hε, -⟩ := hj
  have hn : K - (j - 1 + 1) = K - j := by omega
  rw [kwσ_cs, kwHIn_pos, kwBelief_hIn, kwBelief_hIn_resp, hn]
  simp only [kwR_val, kwMix, kwFight, Bool.false_eq_true, ↓reduceIte]
  refine ⟨kwFightR_lt_one P (by omega) hε, ?_⟩
  rw [kwUpd_of_le P P.ε_pos hε.le]
  exact hε.ne'

/-- For `a = 2`, `b = 1/2`, `ε = 1/10` and `K = 5`, `k* = 3` (`j = 2`): a case of `kwIsKStar`
with `k* ≥ 2`, so `claim_12_3_x_printed_false` is not vacuous. -/
theorem kwEx_kstar : kwIsKStar 5 kwEx.b kwEx.ε 2 := by
  refine ⟨by norm_num, by norm_num [kwEx], fun j' hj' => ?_⟩
  interval_cases j' <;> norm_num [kwEx]

/-- **Claim** (O&R, §12.3.2, p. 240), formal content of the description of the equilibrium:
while challengers move the belief is unchanged; accommodated entry gives belief `0`; fought
entry maintains or increases a positive belief; belief `0` is absorbing, and at belief `0`
every challenger enters and the regular chain-store cooperates. -/
theorem claim_12_3_w (h : List Bool) :
    ((chainStorePos h).2 = false → ∀ x,
      kwBelief K P.b P.ε (h ++ [x]) = kwBelief K P.b P.ε h) ∧
    ((chainStorePos h).2 = true → kwBelief K P.b P.ε (h ++ [true]) = 0) ∧
    ((chainStorePos h).2 = true → 0 < kwBelief K P.b P.ε h →
      kwBelief K P.b P.ε h ≤ kwBelief K P.b P.ε (h ++ [false])) ∧
    (kwBelief K P.b P.ε h = 0 → ∀ x, kwBelief K P.b P.ε (h ++ [x]) = 0) ∧
    (∀ n, kwOut P.a P.b n 0 = 0) ∧ (∀ n, kwFightR P.b n 0 = 0) := by
  refine ⟨fun hp x => ?_, fun hp => ?_, fun hp hm => ?_, fun hm x => ?_,
    fun n => kwOut_of_lt P (P.bpow_pos n), kwFightR_at_zero P⟩
  · rw [kwBelief_append_singleton]
    simp [kwBelStep, hp]
  · rw [kwBelief_append_singleton]
    simp [kwBelStep, hp]
  · rw [kwBelief_append_singleton]
    simp only [kwBelStep, hp, ↓reduceIte, Bool.false_eq_true, kwUpd, hm]
    exact le_max_right _ _
  · rw [kwBelief_append_singleton, hm]
    unfold kwBelStep
    split_ifs
    · rfl
    · exact kwUpd_zero P _
    · rfl

/-- **Claim** (O&R, §12.3.2, p. 242), the transitions relative to the graph `b^{K−k+1}` (with
`n + 1` periods to go including the current one): below the graph the challenger enters; a
fight after entry from a positive belief at most `bⁿ` moves the belief to `bⁿ`, the graph for
the next period; on the graph the challenger randomises, `Out` with probability
`1/a ∈ (0, 1)`; after `Out` the unchanged belief is below the next period's graph; after `C` the
belief is `0`. -/
theorem claim_12_3_aa (n : ℕ) :
    (∀ m, m < P.b ^ (n + 1) → kwOut P.a P.b (n + 1) m = 0) ∧
    (∀ m, 0 < m → m ≤ P.b ^ n → kwUpd P.b n m = P.b ^ n) ∧
    (kwOut P.a P.b (n + 1) (P.b ^ (n + 1)) = 1 / P.a ∧ 0 < 1 / P.a ∧ 1 / P.a < 1) ∧
    P.b ^ (n + 1) < P.b ^ n ∧
    (∀ (j : ℕ) (m : ℝ), kwBelStep K P.b (j, true) m true = 0) := by
  refine ⟨fun m hm => kwOut_of_lt P hm, fun m hm h => kwUpd_of_le P hm h,
    ⟨kwOut_of_eq P _, by have := P.a_pos; positivity, ?_⟩, P.bpow_succ_lt n,
    fun j m => by simp [kwBelStep]⟩
  rw [div_lt_one P.a_pos]
  exact P.one_lt_a

/-- **Claim** (O&R, §12.3.2, p. 241). The closer the belief is to (below) the graph, the higher
the regular chain-store's fighting probability: `µ ↦ (1 − bⁿ)µ / ((1 − µ)bⁿ)` is strictly
increasing on `[0, bⁿ)` (`n ≥ 1`). -/
theorem claim_12_3_y {n : ℕ} (hn : n ≠ 0) :
    StrictMonoOn (fun m => (1 - P.b ^ n) * m / ((1 - m) * P.b ^ n)) (Set.Ico 0 (P.b ^ n)) := by
  intro x hx y hy hxy
  have hc := P.bpow_pos n
  have hc1 := P.bpow_lt_one hn
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  simp only
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : x * (1 - y) < y * (1 - x) := by nlinarith
  have hcc : 0 < (1 - P.b ^ n) * P.b ^ n := mul_pos (by linarith) hc
  nlinarith [mul_lt_mul_of_pos_left key hcc]

/-- The probability that the chain-store fights after entry at belief `µ < bⁿ` (`n ≥ 1`):
`µ(R)·m_CS(F) + µ(T)·1 = µ / bⁿ`. -/
theorem kw_fightbar {n : ℕ} (hn : n ≠ 0) {m : ℝ} (h : m < P.b ^ n) :
    (1 - m) * kwFightR P.b n m + m * 1 = m / P.b ^ n := by
  rw [kwFightR_of_lt P hn h]
  have hc := P.bpow_pos n
  have h1 : 1 - m ≠ 0 := by linarith [P.bpow_le_one n]
  field_simp
  ring

/-- **Claim** (O&R, §12.3.2, pp. 242-243). On the graph (`µ = b^{K−k+1}`, `n = K − k` periods
after the current one) the probability that the chain-store fights after entry is
`µ(R)σ_CS(R)(F) + µ(T)·1 = b`, so the challenger is indifferent; the printed expression
`(1 − b^{K−k+1})[(1 − b^{K−k})b^{K−k+1}]/[(1 − b^{K−k+1})b^{K−k}] + b^{K−k+1}` equals `b`. -/
theorem claim_12_3_ab (n : ℕ) :
    (1 - P.b ^ (n + 1)) * kwFightR P.b n (P.b ^ (n + 1)) + P.b ^ (n + 1) * 1 = P.b ∧
      (n ≠ 0 → (1 - P.b ^ (n + 1)) * ((1 - P.b ^ n) * P.b ^ (n + 1) /
        ((1 - P.b ^ (n + 1)) * P.b ^ n)) + P.b ^ (n + 1) = P.b) := by
  have hc := P.bpow_pos n
  have h1 : 1 - P.b ^ (n + 1) ≠ 0 := by
    have := P.bpow_lt_one (n := n + 1) (by omega)
    linarith
  constructor
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [kwFightR_zero]
    · rw [kw_fightbar P hn.ne' (P.bpow_succ_lt n)]
      field_simp
      ring
  · intro _
    field_simp
    ring

/-- **Claim** (O&R, §12.3.2, p. 243). Below the graph the fighting probability after entry is
less than `b` (entering is optimal), above it greater than `b` (staying out is optimal). -/
theorem claim_12_3_ad (n : ℕ) {m : ℝ} :
    (m < P.b ^ (n + 1) → (1 - m) * kwFightR P.b n m + m * 1 < P.b) ∧
      (P.b ^ (n + 1) < m → P.b < (1 - m) * kwFightR P.b n m + m * 1) := by
  have hc := P.bpow_pos n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [kwFightR_zero, zero_add, pow_one, mul_zero, mul_one]
    exact ⟨id, id⟩
  have hbn : P.b ^ (n + 1) = P.b * P.b ^ n := by ring
  constructor
  · intro h
    rw [kw_fightbar P hn.ne' (lt_trans h (P.bpow_succ_lt n)), div_lt_iff₀ hc]
    linarith
  · intro h
    rcases lt_or_ge m (P.b ^ n) with h' | h'
    · rw [kw_fightbar P hn.ne' h', lt_div_iff₀ hc]
      linarith
    · rw [kwFightR_of_le P hn.ne' h']
      linarith [P.b_lt_one]

/-- **Claim** (O&R, §12.3.2, p. 243), read as indifference (the printed "expected payoff 0
regardless of its future actions" is imprecise): when the challenger on the graph stays out with
probability `1/a`, the regular chain-store's continuation value on the graph is
`(1/a)·a + (1 − 1/a)·0 = 1`, so after an entry below the next period's graph fighting
(`−1 + 1`) and cooperating (`0 + 0`) give the same payoff `0`. -/
theorem claim_12_3_ac (n : ℕ) :
    kwContR P.a P.b false (n + 1) (P.b ^ (n + 1)) = 1 ∧
      kwOut P.a P.b (n + 1) (P.b ^ (n + 1)) * P.a +
        (1 - kwOut P.a P.b (n + 1) (P.b ^ (n + 1))) * 0 = 1 ∧
      (∀ m, n ≠ 0 → 0 < m → m < P.b ^ n →
        kwCostF false + kwContR P.a P.b false n (kwUpd P.b n m) = 0 ∧
          kwCostC false + kwContR P.a P.b false n 0 = 0) := by
  refine ⟨(kwContR_reg P (n + 1)).2 (Nat.succ_ne_zero n), ?_, fun m hn hm h => ?_⟩
  · rw [kwOut_of_eq]
    field_simp [P.a_pos.ne']
    ring
  · rw [kwUpd_of_le P hm h.le, (kwContR_reg P n).2 hn,
      (kwContR_reg P n).1 0 le_rfl (P.bpow_pos n)]
    simp [kwCostF, kwCostC]

/-- **Claim** (O&R, §12.3.2, p. 243), with the needed qualifier: if `n̄ ≥ 1` is the largest `n`
with `bⁿ > ε` and `K ≥ n̄`, then `k* − 1 = K − n̄` periods pass without entry and `K − k* = n̄ − 1`
periods remain after the first entry, independently of `K`. -/
theorem claim_12_3_ae {j n : ℕ} (hj : kwIsKStar K P.b P.ε j) (hn1 : 1 ≤ n)
    (hn : P.ε < P.b ^ n) (hn' : P.b ^ (n + 1) ≤ P.ε) (hK : n ≤ K) :
    j = K - n ∧ K - (j + 1) = n - 1 := by
  obtain ⟨hjK, hε, hmin⟩ := hj
  have h1 : K - j ≤ n := by
    by_contra hc
    have : P.b ^ (K - j) ≤ P.b ^ (n + 1) := P.bpow_le (by omega)
    linarith
  have h2 : j ≤ K - n := by
    by_contra hc
    have := hmin (K - n) (by omega)
    rw [show K - (K - n) = n by omega] at this
    linarith
  omega

/-- **Claim** (O&R, §12.3.2, p. 243), as printed: "the number of periods remaining after the
first entry of a challenger (`K − k*`) is independent of the length of the game". False without
the qualifier `K ≥ n̄`: for `b = 1/2`, `ε = 1/10` (`n̄ = 3`), `K − k* = 0` when `K = 1` but
`K − k* = 2` when `K = 4`. -/
theorem claim_12_3_ae_printed_false :
    ¬ ∃ c : ℕ, ∀ K j, kwIsKStar K kwEx.b kwEx.ε j → K - (j + 1) = c := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 0 ⟨by norm_num, by norm_num [kwEx], fun j' hj' => absurd hj' (by omega)⟩
  have h2 := hc 4 1 ⟨by norm_num, by norm_num [kwEx], fun j' hj' => by
    rw [show j' = 0 by omega]
    norm_num [kwEx]⟩
  omega

/-- **Claim** (O&R, §12.3.2, pp. 238-239). In the unique subgame perfect equilibrium of the
chain-store game (§6.5.1, perfect information) the chain-store acquiesces after every history,
even one in which it fought many entrants: every subgame perfect equilibrium chooses `C` (and
`In`) after every nonterminal history, and its outcome is `(In, C)` in every period (project
05's `claim_6_5_e`). -/
theorem claim_12_3_t (s : Profile (chainStoreForm K).Strategy)
    (hs : (chainStoreGame K).IsSubgamePerfect s) {h : List Bool}
    (hh : (chainStoreForm K).IsNonterminal h) :
    (chainStoreForm K).act s h hh = true ∧
      ((chainStoreForm K).outcome s).1 =
        Sum.inl (chainStoreFlatten (List.replicate K (some true))) := by
  have := (claim_6_5_e s).1.1 hs
  subst this
  exact ⟨rfl, (claim_6_5_e (chainStoreSPE K)).2⟩

/-- **Claim** (O&R, §12.3.2, p. 240). The equilibrium "differs radically" from the unique SPE:
in the perfect Bayesian equilibrium the challengers before `k*` stay out for sure (when no
belief lies on the graph) with the belief at `ε`, while in the unique SPE of the chain-store game
every challenger enters and is accommodated. -/
theorem claim_12_3_v {j : ℕ} (hj : kwIsKStar K P.b P.ε j)
    (hne : ∀ i < j, P.ε ≠ P.b ^ (K - i)) :
    (∀ (k : Fin K) τ, k.val < j → kwσ K P (some k) τ (kwHOut k.val) false = 1 ∧
      kwBelief K P.b P.ε (kwHOut k.val) = P.ε) ∧
    (∀ s : Profile (chainStoreForm K).Strategy,
      (chainStoreGame K).IsSubgamePerfect s ↔ s = chainStoreSPE K) ∧
    ((chainStoreForm K).outcome (chainStoreSPE K)).1 =
      Sum.inl (chainStoreFlatten (List.replicate K (some true))) := by
  refine ⟨fun k τ hk => ⟨?_, kwBelief_hOut P _⟩, fun s => (claim_6_5_e s).1,
    (claim_6_5_e (chainStoreSPE K)).2⟩
  rw [kwσ_ch, kwHOut_pos, kwBelief_hOut]
  have h1 := hj.2.2 k.val hk
  simp [kwMix, kwOut_of_gt P (lt_of_le_of_ne h1 (Ne.symm (hne k.val hk)))]

/-- Only challenger `k* − 1` can be on the graph before `k*` (O&R, p. 241; the knife edge). -/
theorem kw_tie_only_last {j : ℕ} (hj : kwIsKStar K P.b P.ε j) (i : ℕ) (hi : i + 1 < j) :
    P.ε ≠ P.b ^ (K - i) := by
  have h1 := hj.2.2 (i + 1) hi
  have h2 : P.b ^ (K - i) < P.b ^ (K - (i + 1)) := P.bpow_lt (by have := hj.1; omega)
  exact (lt_of_lt_of_le h2 h1).ne'

/-- **Claim** (O&R, §12.3.2, p. 243), formal kernel of the "builds reputation" discussion: on
the path no entry takes place before `k*` (outside the knife edge), so the regular chain-store
never gets to fight on the path before `k*`; were a challenger `k ≤ k* − 2` to enter, the regular
chain-store would fight and keep the belief at `ε` (`claim_12_3_x`). -/
theorem claim_12_3_af {j : ℕ} (hj : kwIsKStar K P.b P.ε j)
    (hne : 1 ≤ j → P.ε ≠ P.b ^ (K - (j - 1))) (k : Fin K) (τ : kwTypes K (some k))
    (hk : k.val < j) : kwσ K P (some k) τ (kwHOut k.val) false = 1 := by
  refine ((claim_12_3_v P hj fun i hi => ?_).1 k τ hk).1
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
  · exact kw_tie_only_last P hj i h
  · have := hne (by omega)
    rwa [show j - 1 = i by omega] at this

end OR.PerfectBayesian
