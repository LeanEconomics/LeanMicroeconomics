/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Exchange
import MWGCoreFoundations.DebreuScarf

/-!
# Replica economies: equal treatment and the Debreu–Scarf theorem (O&R, §13.6.2, pp. 272–274)

For an exchange economy `E` and `k ≥ 1`, `kE` is `E.replica k hk` (agents `(t, m)`, type `t`).
A profile `x` of bundles for the types induces MWG's equal-treatment profile `typeAlloc x k`.

**Lemma 272.2** (`lemma_272_2`, equal treatment in the core of `kE`) is obtained from MWG's
`proposition_18_B_2` through the bridge of `ORCore.Exchange` (`core_eq_toMWG_core`,
`replica_toMWG`, `toMWG_standing`). O&R assume "increasing and strictly quasi-concave"
preferences; with the standing nondecreasingness and continuity, strict quasi-concavity alone
gives strong monotonicity (`prefStronglyMonotone_of_strictlyConvex`), so only it is assumed.
The steps of its proof (`claim_13_6_m`): the type averages `z_t` sum to `∑ ω_t`
(`claim_13_6_m_sum`), are weakly preferred to the worst bundle of the type
(`claim_13_6_m_worst`, quasi-concavity) and strictly when two bundles of the type differ
(`claim_13_6_m_strict`). The identification of the core of `kE` with type profiles and the
inclusion in the core of `E` (`claim_13_6_n`, from `mem_core_of_typeAlloc` and the monotonicity
`typeAlloc_core_mono`: a coalition blocking in `jE` blocks in `kE` for `j ≤ k`; no assumption
on preferences).

**Proposition 273.1** (`proposition_273_1`, Debreu–Scarf) through MWG's `proposition_18_B_3`
(whose hypothesis `ωₕ ≫ 0` is exactly O&R's "every agent's endowment of every good is
positive"), and its converse (`proposition_273_1_iff`, with Proposition 272.1). The rational
weights in the book's proof ("we need to do some approximation", inventory E3) are handled in
MWG by `exists_rounding`. Elementary steps of the proof (`claim_13_6_o_*`): `p·ωᵢ > 0`
(printed "pwᵢ > 0"), the limit `ε → 0`, and equality of expenditure in an allocation.

**Claims on p. 274.** `claim_13_6_q`: `(p, x)` is a competitive equilibrium of `E` iff
`(p, typeAlloc x k)` is one of `kE` (no assumption on preferences). `claim_13_6_p` ("in any
competitive equilibrium of `kE` all agents of the same type consume the same bundle") holds
under strict quasi-concavity (`claim_13_6_p`, via MWG `replica_walras_equalTreatment`) and is
false as printed (`claim_13_6_p_printed_false` in `ORCore.Exercise274`).
-/

namespace OR.Core

open MWG.ConsumerChoice MWG.ClassicalDemand MWG.WelfareTheorems MWG.CoreFoundations
open Kreps.PreferenceProperties

variable {ι : Type*} [Fintype ι] {ℓ : ℕ}

/-! ### The replica under strict quasi-concavity -/

/-- Under strict quasi-concavity every agent of `kE` has strongly monotone preferences. -/
theorem ExchangeEconomy.replica_stronglyMonotone (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    (j : ι × Fin k) : PrefStronglyMonotone (nonnegOrthant ℓ) ((E.replica k hk).pref j) :=
  E.prefStronglyMonotone_of_strictlyConvex j.1 (hsc j.1)

/-- **Bridge**: under strict quasi-concavity the O&R core of `kE` is MWG's core of the
`k`-replica of `toMWG`. -/
theorem ExchangeEconomy.replica_core_eq_mwg (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k) :
    (E.replica k hk).core = (E.toMWG.replica k).core := by
  rw [(E.replica k hk).core_eq_toMWG_core (E.replica_stronglyMonotone hsc k hk),
    E.replica_toMWG k hk]

/-- **Lemma 272.2** (O&R, p. 272; equal treatment in the core). If every preference relation is
strictly quasi-concave (with the standing assumptions this implies "increasing"), then in every
allocation in the core of `kE` all agents of the same type obtain the same bundle. Through MWG's
Proposition 18.B.2. -/
theorem lemma_272_2 (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : x ∈ (E.replica k hk).core) : EqualTreatment x :=
  proposition_18_B_2 E.toMWG (E.toMWG_standing hsc) (by
    rw [← E.replica_core_eq_mwg hsc k hk]
    exact hx)

/-- **Lemma 272.2** (O&R, p. 272), in the book's words: two agents of the same type
`ι(j) = ι(j')` get the same bundle. -/
theorem lemma_272_2_types (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : x ∈ (E.replica k hk).core) {j j' : ι × Fin k}
    (h : j.1 = j'.1) : x j = x j' := by
  obtain ⟨t, m⟩ := j
  obtain ⟨t', m'⟩ := j'
  obtain rfl : t = t' := h
  exact lemma_272_2 E hsc k hk hx t m m'

/-! ### The proof of Lemma 272.2 (claim 13.6 m) -/

/-- The type averages `z_t = (1/k) ∑_m x_{(t,m)}` of a profile of `kE`. -/
noncomputable def repTypeAvg {k : ℕ} (x : ι × Fin k → Fin ℓ → ℝ) (t : ι) : Fin ℓ → ℝ :=
  ((Finset.univ : Finset (Fin k)).card : ℝ)⁻¹ • ∑ m, x (t, m)

/-- The sum over the agents of `kE` of an equal-treatment profile is `k` times the sum over
types. -/
theorem sum_typeAlloc (x : ι → Fin ℓ → ℝ) (k : ℕ) :
    ∑ j, typeAlloc x k j = (k : ℝ) • ∑ i, x i := by
  rw [Fintype.sum_prod_type]
  simp only [typeAlloc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul, Finset.smul_sum]

/-- **Claim** (O&R, §13.6.2, p. 273, proof of Lemma 272.2): for an allocation `x` of `kE` the
type averages satisfy `∑_t z_t = ∑_t ω_t`. -/
theorem claim_13_6_m_sum (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : (E.replica k hk).IsAllocation x) :
    ∑ t, repTypeAvg x t = ∑ t, E.ω t := by
  have hsum : ∑ j, x j = (k : ℝ) • ∑ t, E.ω t := by
    rw [hx.2]
    exact sum_typeAlloc E.ω k
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  simp only [repTypeAvg, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.smul_sum, ← Fintype.sum_prod_type', hsum, smul_smul, inv_mul_cancel₀ hk',
    one_smul]

/-- **Claim** (O&R, §13.6.2, p. 273, proof of Lemma 272.2): for each type `t` some agent
`(t, m)` of `kE` is worst off in his type, and the type average `z_t` is weakly preferred to his
bundle (quasi-concavity of `≿_t`, a standing assumption). -/
theorem claim_13_6_m_worst (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : ∀ j, x j ∈ nonnegOrthant ℓ) (t : ι) :
    ∃ m, (∀ m', E.pref t (x (t, m')) (x (t, m))) ∧ E.pref t (repTypeAvg x t) (x (t, m)) := by
  obtain ⟨m, -, hm⟩ := exists_worst (E.pref_rational t) Finset.univ
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun m => x (t, m)) fun m _ => hx (t, m)
  refine ⟨m, fun m' => hm m' (Finset.mem_univ _), ?_⟩
  have hc : (0 : ℝ) < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hk
  have hmem := (E.pref_quasiConcave t (x (t, m)) (hx (t, m))).sum_mem
    (t := Finset.univ) (w := fun _ => ((Finset.univ : Finset (Fin k)).card : ℝ)⁻¹)
    (z := fun m' => x (t, m')) (fun _ _ => inv_nonneg.2 hc.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
    fun m' _ => ⟨hx (t, m'), hm m' (Finset.mem_univ _)⟩
  rw [← Finset.smul_sum] at hmem
  exact hmem.2

/-- **Claim** (O&R, §13.6.2, p. 273, proof of Lemma 272.2): if two agents of type `t` get
different bundles, the type average is strictly preferred to the bundle of the worst agent of
the type (strict quasi-concavity; MWG's `avg_strict`). -/
theorem claim_13_6_m_strict (E : ExchangeEconomy ι ℓ) (k : ℕ)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : ∀ j, x j ∈ nonnegOrthant ℓ) (t : ι)
    (hsc : PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref t)) {m : Fin k}
    (hm : ∀ m', E.pref t (x (t, m')) (x (t, m))) {a b : Fin k} (hab : x (t, a) ≠ x (t, b)) :
    Strict (E.pref t) (repTypeAvg x t) (x (t, m)) :=
  avg_strict hsc (hx (t, m)) Finset.univ (fun m' => x (t, m'))
    (fun m' _ => ⟨hx (t, m'), hm m'⟩) (Finset.mem_univ a) (Finset.mem_univ b) hab

/-! ### The core of `kE` as a set of type profiles (claim 13.6 n) -/

/-- An equal-treatment profile is an allocation of `kE` iff the type profile is an allocation of
`E`. -/
theorem ExchangeEconomy.isAllocation_typeAlloc_iff (E : ExchangeEconomy ι ℓ) (k : ℕ)
    (hk : 0 < k) (x : ι → Fin ℓ → ℝ) :
    (E.replica k hk).IsAllocation (typeAlloc x k) ↔ E.IsAllocation x := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hω : ∑ j, (E.replica k hk).ω j = (k : ℝ) • ∑ i, E.ω i := sum_typeAlloc E.ω k
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨fun i => h0 (i, ⟨0, hk⟩), ?_⟩
    rw [sum_typeAlloc, hω] at hs
    exact smul_right_injective _ hk' hs
  · rintro ⟨h0, hs⟩
    refine ⟨fun j => h0 j.1, ?_⟩
    rw [sum_typeAlloc, hω, hs]

/-- If the equal-treatment profile of `x` is in the core of `kE`, then `x` is in the core of
`E`: a coalition `S` blocking `x` in `E` gives the coalition of the `m`-th copies of its members,
which blocks in `kE`. No assumption on preferences. -/
theorem ExchangeEconomy.mem_core_of_typeAlloc (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k)
    {x : ι → Fin ℓ → ℝ} (hx : typeAlloc x k ∈ (E.replica k hk).core) : x ∈ E.core := by
  rw [ExchangeEconomy.mem_core_iff] at hx ⊢
  refine ⟨(E.isAllocation_typeAlloc_iff k hk x).1 hx.1, ?_⟩
  rintro S ⟨hS, y, hy, hsum, hstr⟩
  let e : ι ↪ ι × Fin k := ⟨fun i => (i, ⟨0, hk⟩), fun a b h => (Prod.mk.inj h).1⟩
  refine hx.2 (S.map e) ⟨hS.map, fun j => y j.1, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact hy i hi
  · rw [Finset.sum_map, Finset.sum_map]
    exact hsum
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact hstr i hi

/-- `C_k ⊆ C_j` for `1 ≤ j ≤ k` (O&R, p. 273; MWG's `CN_succ_subset`, here without any
assumption on preferences and without free disposal): if the equal-treatment profile of `x` is in
the core of `kE`, it is in the core of `jE` (a coalition blocking in `jE` blocks in `kE`). -/
theorem ExchangeEconomy.typeAlloc_core_mono (E : ExchangeEconomy ι ℓ) {j k : ℕ} (hj : 0 < j)
    (hjk : j ≤ k) {x : ι → Fin ℓ → ℝ}
    (hx : typeAlloc x k ∈ (E.replica k (hj.trans_le hjk)).core) :
    typeAlloc x j ∈ (E.replica j hj).core := by
  rw [ExchangeEconomy.mem_core_iff] at hx ⊢
  refine ⟨(E.isAllocation_typeAlloc_iff j hj x).2
    ((E.isAllocation_typeAlloc_iff k _ x).1 hx.1), ?_⟩
  rintro S ⟨hS, y, hy, hsum, hstr⟩
  let e : ι × Fin j ↪ ι × Fin k := ⟨fun q => (q.1, Fin.castLE hjk q.2), fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Fin.castLE_injective hjk h2)⟩
  let y' : ι × Fin k → Fin ℓ → ℝ := fun q =>
    if h : q.2.val < j then y (q.1, ⟨q.2.val, h⟩) else 0
  have hy' : ∀ q, y' (e q) = y q := fun q => by
    change (if h : (Fin.castLE hjk q.2 : ℕ) < j then y (q.1, ⟨(Fin.castLE hjk q.2 : ℕ), h⟩)
      else 0) = y q
    split_ifs with h
    · rfl
    · exact absurd q.2.isLt h
  refine hx.2 (S.map e) ⟨hS.map, y', ?_, ?_, ?_⟩
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hq'
    rw [hy']
    exact hy q hq
  · rw [Finset.sum_map, Finset.sum_map]
    simp only [hy']
    exact hsum
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hq'
    rw [hy']
    exact hstr q hq

/-- **Claim** (O&R, §13.6.2, p. 273): under the hypotheses of Lemma 272.2 the core of `kE` is
identified with a set of profiles of bundles for the types, and "under this identification it is
clear that the core of `kE` is a subset of the core of `E`": every core allocation of `kE` is the
equal-treatment profile of some `x̄` in the core of `E`. -/
theorem claim_13_6_n (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : x ∈ (E.replica k hk).core) :
    ∃ xbar ∈ E.core, x = typeAlloc xbar k := by
  have hx' : x = typeAlloc (fun i => x (i, ⟨0, hk⟩)) k := by
    funext q
    exact lemma_272_2 E hsc k hk hx q.1 q.2 ⟨0, hk⟩
  refine ⟨fun i => x (i, ⟨0, hk⟩), E.mem_core_of_typeAlloc k hk ?_, hx'⟩
  rw [← hx']
  exact hx

/-- **Bridge**: for an allocation `x` of `E` and strictly quasi-concave preferences, MWG's
`C_k` membership is O&R's "the equal-treatment allocation is in the core of `kE`". -/
theorem ExchangeEconomy.mem_CN_iff (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {x : ι → Fin ℓ → ℝ} (hx : E.IsAllocation x) :
    x ∈ E.toMWG.CN k ↔ typeAlloc x k ∈ (E.replica k hk).core := by
  rw [E.replica_core_eq_mwg hsc k hk]
  exact ⟨fun h => h.2, fun h => ⟨E.isFeasible_toMWG hx, h⟩⟩

/-! ### Proposition 273.1 (Debreu–Scarf) -/

/-- **Proposition 273.1** (O&R, p. 273; Debreu–Scarf). Let every preference relation be strictly
quasi-concave (hence, with the standing assumptions, increasing) and every endowment `ωᵢ ≫ 0`.
If `x` is an allocation of `E` such that for every `k ≥ 1` the allocation of `kE` in which every
agent of type `t` receives `x_t` is in the core of `kE`, then `x` is a competitive allocation of
`E`. Through MWG's Proposition 18.B.3. -/
theorem proposition_273_1 (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (hω : ∀ i l, 0 < E.ω i l)
    {x : ι → Fin ℓ → ℝ} (hx : E.IsAllocation x)
    (hcore : ∀ k (hk : 0 < k), typeAlloc x k ∈ (E.replica k hk).core) : E.IsCompAlloc x :=
  (E.isCompAlloc_iff_toMWG (fun i => E.prefStronglyMonotone_of_strictlyConvex i (hsc i)) x).2
    (proposition_18_B_3 E.toMWG (E.toMWG_standing hsc) hω fun k hk =>
      (E.mem_CN_iff hsc k hk hx).2 (hcore k hk))

/-! ### Claim 13.6 q: equilibria of `E` and equal-treatment equilibria of `kE` -/

/-- **Claim** (O&R, §13.6.2, p. 274): a competitive equilibrium `(p, x)` of `E` gives the
equal-treatment competitive equilibrium `(p, (x_{ι(j)}))` of `kE`, and conversely (`k ≥ 1`; no
assumption on preferences). -/
theorem claim_13_6_q (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k) (p : Fin ℓ → ℝ)
    (x : ι → Fin ℓ → ℝ) : E.IsCompEq p x ↔ (E.replica k hk).IsCompEq p (typeAlloc x k) := by
  constructor
  · rintro ⟨hp, hp0, hal, hopt⟩
    exact ⟨hp, hp0, (E.isAllocation_typeAlloc_iff k hk x).2 hal, fun j => hopt j.1⟩
  · rintro ⟨hp, hp0, hal, hopt⟩
    exact ⟨hp, hp0, (E.isAllocation_typeAlloc_iff k hk x).1 hal, fun i => hopt (i, ⟨0, hk⟩)⟩

/-- **Proposition 273.1** with its converse (O&R, pp. 272–273): under the hypotheses of
Proposition 273.1 an allocation `x` of `E` is competitive iff for every `k ≥ 1` its
equal-treatment allocation is in the core of `kE` (the converse by Proposition 272.1 and
`claim_13_6_q`, without any assumption). -/
theorem proposition_273_1_iff (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (hω : ∀ i l, 0 < E.ω i l)
    {x : ι → Fin ℓ → ℝ} (hx : E.IsAllocation x) :
    E.IsCompAlloc x ↔ ∀ k (hk : 0 < k), typeAlloc x k ∈ (E.replica k hk).core := by
  refine ⟨fun ⟨p, hp⟩ k hk => ?_, proposition_273_1 E hsc hω hx⟩
  exact proposition_272_1 (E.replica k hk) ((claim_13_6_q E k hk p x).1 hp)

/-! ### Steps of the proof of Proposition 273.1 (claim 13.6 o) -/

/-- **Claim** (O&R, §13.6.2, p. 274, proof of Proposition 273.1): a nonzero `p ≥ 0` gives
`p·ωᵢ > 0` when every component of `ωᵢ` is positive (printed "pwᵢ > 0", a misprint for
`pωᵢ > 0`). -/
theorem claim_13_6_o_pos {p ω : Fin ℓ → ℝ} (hp : ∀ l, 0 ≤ p l) (hp0 : p ≠ 0)
    (hω : ∀ l, 0 < ω l) : 0 < p ⬝ᵥ ω := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hp0
  exact Finset.sum_pos' (fun m _ => mul_nonneg (hp m) (hω m).le)
    ⟨l, Finset.mem_univ l, mul_pos (lt_of_le_of_ne (hp l) (Ne.symm hl)) (hω l)⟩

/-- **Claim** (O&R, §13.6.2, p. 274, proof of Proposition 273.1): if
`p·(xᵢ - ωᵢ + ε𝟙) ≥ 0` for every `ε > 0`, then `p·xᵢ ≥ p·ωᵢ` ("taking `ε` small"). -/
theorem claim_13_6_o_eps {p x ω : Fin ℓ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ p ⬝ᵥ (x - ω + fun _ => ε)) : p ⬝ᵥ ω ≤ p ⬝ᵥ x := by
  have hlin : ∀ ε : ℝ, p ⬝ᵥ (x - ω + fun _ => ε) = p ⬝ᵥ x - p ⬝ᵥ ω + ε * ∑ l, p l := by
    intro ε
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  by_contra hlt
  push Not at hlt
  set d := p ⬝ᵥ ω - p ⬝ᵥ x with hd
  have hd0 : 0 < d := by linarith
  set c := |∑ l, p l| + 1 with hc
  have hc0 : 0 < c := by positivity
  have h1 := h (d / (2 * c)) (by positivity)
  rw [hlin] at h1
  have h2 : d / (2 * c) * ∑ l, p l ≤ d / (2 * c) * c := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [le_abs_self (∑ l, p l)]
  have h3 : d / (2 * c) * c = d / 2 := by field_simp
  linarith

/-- **Claim** (O&R, §13.6.2, p. 274, proof of Proposition 273.1): "but `x` is an allocation, so
`pxᵢ = pωᵢ` for all `i`": in an allocation, `p·xᵢ ≥ p·ωᵢ` for all `i` forces equality. -/
theorem claim_13_6_o_alloc (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    (hx : E.IsAllocation x) {p : Fin ℓ → ℝ} (h : ∀ i, p ⬝ᵥ E.ω i ≤ p ⬝ᵥ x i) (i : ι) :
    p ⬝ᵥ x i = p ⬝ᵥ E.ω i := by
  have htot : ∑ j, (p ⬝ᵥ x j - p ⬝ᵥ E.ω j) = 0 := by
    rw [Finset.sum_sub_distrib, ← dotProduct_sum, ← dotProduct_sum, hx.2, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (h j)).1 htot i
    (Finset.mem_univ i)
  linarith

/-- **Claim** (O&R, §13.6.2, p. 274, end of the proof of Proposition 273.1): if
`θ·(p·yᵢ) ≥ p·ωᵢ` for some `θ ∈ [0, 1)` and `p·ωᵢ > 0`, then `p·yᵢ > p·ωᵢ`. -/
theorem claim_13_6_o_theta {a b θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hb : 0 < b)
    (h : b ≤ θ * a) : b < a := by
  have ha : 0 < a := by
    by_contra ha
    push Not at ha
    nlinarith
  nlinarith

/-! ### Claim 13.6 p (corrected) -/

/-- **Claim** (O&R, §13.6.2, p. 274), corrected: if every preference relation is strictly
quasi-concave, then in every competitive equilibrium of `kE` all agents of the same type consume
the same bundle (MWG's `replica_walras_equalTreatment`; Exercise 18.B.3). As printed, without
strict quasi-concavity, the claim is false: `claim_13_6_p_printed_false`. -/
theorem claim_13_6_p (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {p : Fin ℓ → ℝ} {x : ι × Fin k → Fin ℓ → ℝ} (h : (E.replica k hk).IsCompEq p x) :
    EqualTreatment x :=
  replica_walras_equalTreatment E.toMWG (fun i => E.pref_rational i) hsc
    ⟨p, (E.replica k hk).isCompEq_toMWG h⟩

/-- **Claim** (O&R, §13.6.2, p. 274), corrected: under strict quasi-concavity every competitive
equilibrium of `kE` "is naturally associated with a competitive equilibrium of `E`": its
allocation is the equal-treatment allocation of a competitive allocation of `E` at the same
prices. -/
theorem claim_13_6_p_assoc (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {p : Fin ℓ → ℝ} {x : ι × Fin k → Fin ℓ → ℝ} (h : (E.replica k hk).IsCompEq p x) :
    ∃ xbar, E.IsCompEq p xbar ∧ x = typeAlloc xbar k := by
  have hx' : x = typeAlloc (fun i => x (i, ⟨0, hk⟩)) k := by
    funext q
    exact claim_13_6_p E hsc k hk h q.1 q.2 ⟨0, hk⟩
  refine ⟨fun i => x (i, ⟨0, hk⟩), (claim_13_6_q E k hk p _).2 ?_, hx'⟩
  rw [← hx']
  exact h

/-! ### Instances of the hypotheses -/

/-- The endowments `ω₁ = ω₂ = (1, 1)` (every component positive). -/
def repOnesEndow : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

/-- The square-root economy with `ω₁ = ω₂ = (1, 1)`. -/
noncomputable def repSqrtEconomy : ExchangeEconomy (Fin 2) 2 :=
  sqrtExchange (by norm_num) repOnesEndow (fun _ _ => zero_le_one)
    fun _ => by simp [repOnesEndow]

/-- Instance of the hypotheses of Lemma 272.2 and Proposition 273.1: `repSqrtEconomy` has
strictly quasi-concave preferences and endowments `≫ 0`. -/
theorem repSqrtEconomy_hyp :
    (∀ i, PrefStrictlyConvex (nonnegOrthant 2) (repSqrtEconomy.pref i)) ∧
      ∀ i l, 0 < repSqrtEconomy.ω i l :=
  ⟨fun _ => exch_sqrtU_strictlyConvex, fun _ _ => one_pos⟩

/-- Instance of Proposition 273.1: in `repSqrtEconomy` the no-trade allocation (each type keeps
`(1, 1)`) is in the core of every replica, hence competitive; and its equal-treatment profile
is in the core of every replica by Proposition 272.1 at the price `(1, 1)`. -/
theorem repSqrtEconomy_noTrade_compAlloc : repSqrtEconomy.IsCompAlloc repOnesEndow := by
  refine proposition_273_1 _ repSqrtEconomy_hyp.1 repSqrtEconomy_hyp.2
    ⟨fun _ _ => zero_le_one, rfl⟩ fun k hk => ?_
  refine proposition_272_1 (repSqrtEconomy.replica k hk) (p := fun _ => 1) ?_
  refine ⟨fun _ => zero_le_one, fun h => by simpa using congrFun h 0,
    ⟨fun _ _ => zero_le_one, rfl⟩, fun j => ⟨le_rfl, fun z hz hzb => ?_⟩⟩
  have hb : z 0 + z 1 ≤ 2 := by
    simpa [repSqrtEconomy, sqrtExchange, ExchangeEconomy.replica, repOnesEndow, dotProduct,
      Fin.sum_univ_two] using hzb
  change sqrtU z ≤ sqrtU (typeAlloc repOnesEndow k j)
  simp only [sqrtU, typeAlloc, repOnesEndow, Fin.sum_univ_two, Real.sqrt_one]
  nlinarith [Real.sq_sqrt (hz 0), Real.sq_sqrt (hz 1), sq_nonneg (Real.sqrt (z 0) - 1),
    sq_nonneg (Real.sqrt (z 1) - 1)]

end OR.Core
