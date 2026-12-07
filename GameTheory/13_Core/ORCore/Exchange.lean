/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Basic
import MWGCoreFoundations.EqualTreatment
import MWGPositiveEquilibriumTheory.ExistenceGeneral
import MWGPositiveEquilibriumTheory.Existence

/-!
# Exchange economies (O&R, §13.6, pp. 269–272)

**Definitions (§13.6.1, pp. 269–271).** An exchange economy `⟨N, ℓ, (ωᵢ), (≿ᵢ)⟩`
(`ExchangeEconomy ι ℓ`): a finite set `ι` of agents (a `Fintype`), `ℓ ≥ 1` goods, endowments
`ωᵢ ∈ ℝ^ℓ_+` with `∑ᵢ ωᵢ ≫ 0`, and preference relations `≿ᵢ` on `ℝ^ℓ_+` (MWG's
`nonnegOrthant`) that are complete and transitive (`RationalOn`), nondecreasing, continuous
(`PrefContinuous`, the sequential form of O&R p. 7) and quasi-concave (`PrefConvex`).
O&R define "nondecreasing" and "increasing" only for functions (p. 7, with `x > y` meaning
`xₖ > yₖ` for every `k`); for preference relations we read them in the same way:
`PrefNondecreasing` (`y ≫ x ⇒ y ≿ x`) and "increasing" `y ≫ x ⇒ y ≻ x`, which is MWG's
`PrefMonotone`. With continuity, nondecreasing gives `x ≤ y ⇒ y ≿ x` (`pref_of_le`).
Allocations (`IsAllocation`, with equality `∑ xᵢ = ∑ ωᵢ`), competitive equilibria
(`IsCompEq`, condition (269.1) is `eq_269_1`) and competitive allocations (`IsCompAlloc`).
The associated coalitional game without transferable payoff (`ExchangeEconomy.game`, a
`CoalitionalGame` of Definition 268.2 on the profiles `BundleProfile ι ℓ` of bundles in
`ℝ^ℓ_+`) and the core of the economy (`ExchangeEconomy.core`), with its direct description
by blocking coalitions (`mem_core_iff`).

**Claims.** `claim_13_6_b` (p. 270, existence of a competitive equilibrium when every `≿ᵢ` is
increasing) is proved when every `ωᵢ ≫ 0`, through MWG's footnote 17.BB.82
(`footnote_17_BB_82`; the free-disposal equilibrium is turned into an O&R equilibrium by
handing the disposed goods, all of price `0`, to one agent), and also, with only `∑ ωᵢ ≫ 0`,
for preferences represented by continuous, strictly quasi-concave, strongly monotone
utilities (`claim_13_6_b_utility`, through MWG's `proposition_17_C_1_economy`). The general
statement (only `∑ ωᵢ ≫ 0`, Arrow–Hahn's resource relatedness) is OPEN. `claim_13_6_d` (many
equilibria: a continuum of competitive allocations in a linear economy), `claim_13_6_e` (the
budget line through `ωᵢ` and `xᵢ*`: `p*·xᵢ* = p*·ωᵢ`), `claim_13_6_f` (each agent cares only
about his own bundle), `claim_13_6_g` (`V(N)` is the set of allocations, `V({j}) = {ω}`),
`claim_13_6_h` (the core of a two-agent economy), **Proposition 272.1**
(`proposition_272_1`) and `claim_13_6_j` (an economy with a competitive equilibrium has a
nonempty core). Claims 13.6 a, c and i are verbal or graphical (see the source map).

**Bridge to MWG 18.** `ExchangeEconomy.toMWG` is MWG's `CoreEconomy` with `Y = -ℝ^ℓ_+`
(free disposal in feasibility and in blocking). Without further assumptions O&R's core is
contained in MWG's (`core_subset_toMWG_core`) and an O&R equilibrium is an MWG equilibrium
(`isCompEq_toMWG`). Under strong monotonicity the cores coincide (`core_eq_toMWG_core`) and so
do the equilibria (`isCompEq_iff_toMWG`, `isCompAlloc_iff_toMWG`): every MWG equilibrium price
is then `≫ 0` (`walras_price_pos`), so MWG's missing clause `p ≠ 0` holds and nothing is
disposed. Strict quasi-concavity (with the standing continuity and nondecreasingness) implies
strong monotonicity (`prefStronglyMonotone_of_strictlyConvex`), so under O&R's hypotheses of
Lemma 272.2 / Proposition 273.1 MWG's standing assumptions hold (`toMWG_standing`). The
`k`-replica `ExchangeEconomy.replica` (p. 272) satisfies
`(E.replica k hk).toMWG = E.toMWG.replica k` (`replica_toMWG`, by `rfl`).

*For Lemma 272.2 and Proposition 273.1 (batch B6).* Given
`hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)`:
- `E.toMWG_standing hsc : E.toMWG.Standing` (MWG 18.B standing assumptions);
- strong monotonicity of `E` and of its replica:
  `fun i => E.prefStronglyMonotone_of_strictlyConvex i (hsc i)` and, for `E.replica k hk`,
  `fun j => E.prefStronglyMonotone_of_strictlyConvex j.1 (hsc j.1)` (its `pref j` is
  `E.pref j.1` by definition);
- `(E.replica k hk).core_eq_toMWG_core hsm : (E.replica k hk).core = (E.replica k hk).toMWG.core`
  and `E.replica_toMWG k hk : (E.replica k hk).toMWG = E.toMWG.replica k` (`rfl`) turn an O&R
  core of the replica into MWG's `(E.toMWG.replica k).core`;
- Lemma 272.2: `proposition_18_B_2 E.toMWG (E.toMWG_standing hsc) hx : EqualTreatment x` for
  `hx : x ∈ (E.toMWG.replica k).core`;
- Proposition 273.1: `proposition_18_B_3 E.toMWG (E.toMWG_standing hsc) hω hx :
  E.toMWG.IsWalrasAlloc x`, which needs `hω : ∀ i k, 0 < E.ω i k` (MWG assumes `ωₕ ≫ 0`) and
  `hx : ∀ N, 1 ≤ N → x ∈ E.toMWG.CN N`; return with
  `(E.isCompAlloc_iff_toMWG hsm x).2 : E.toMWG.IsWalrasAlloc x → E.IsCompAlloc x`.

Concrete instances of every hypothesis: the linear economies `linearExchange` (utility
`∑ₖ xₖ`, strongly monotone) and the square-root economies `sqrtExchange` (utility `∑ₖ √xₖ`,
strictly convex, a `StandardUtility`).
-/

namespace OR.Core

open MWG.ConsumerChoice MWG.ClassicalDemand MWG.WelfareTheorems MWG.CoreFoundations
open Kreps.PreferenceProperties

/-! ### Preference properties and the definition of an exchange economy -/

/-- **Notation** (O&R, p. 7), for preference relations: `≿` is nondecreasing on `X` if
`y > x` (every coordinate larger) implies `y ≿ x`. -/
def PrefNondecreasing {ℓ : ℕ} (X : Set (Fin ℓ → ℝ)) (r : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop) :
    Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (∀ k, x k < y k) → r y x

/-- **Definition** (O&R, p. 269). An exchange economy `⟨N, ℓ, (ωᵢ), (≿ᵢ)⟩`: a finite set of
agents (the `Fintype` `ι`), a positive number `ℓ` of goods, endowments `ωᵢ ∈ ℝ^ℓ_+` with
every component of `∑ᵢ ωᵢ` positive, and for each agent a nondecreasing, continuous and
quasi-concave preference relation on `ℝ^ℓ_+` (`pref i x y` is `x ≿ᵢ y`). -/
structure ExchangeEconomy (ι : Type*) [Fintype ι] (ℓ : ℕ) where
  /-- The number of goods is a positive integer. -/
  hℓ : 0 < ℓ
  /-- The endowments. -/
  ω : ι → Fin ℓ → ℝ
  /-- Endowments are bundles in `ℝ^ℓ_+`. -/
  ω_mem : ∀ i, ω i ∈ nonnegOrthant ℓ
  /-- Every component of the total endowment is positive. -/
  total_pos : ∀ k, 0 < ∑ i, ω i k
  /-- The preference relations: `pref i x y` is `x ≿ᵢ y`. -/
  pref : ι → (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop
  /-- Each `≿ᵢ` is a preference relation (complete and transitive) on `ℝ^ℓ_+`. -/
  pref_rational : ∀ i, RationalOn (nonnegOrthant ℓ) (pref i)
  /-- Each `≿ᵢ` is nondecreasing. -/
  pref_nondecreasing : ∀ i, PrefNondecreasing (nonnegOrthant ℓ) (pref i)
  /-- Each `≿ᵢ` is continuous. -/
  pref_cont : ∀ i, PrefContinuous (nonnegOrthant ℓ) (pref i)
  /-- Each `≿ᵢ` is quasi-concave (convex upper contour sets). -/
  pref_quasiConcave : ∀ i, PrefConvex (nonnegOrthant ℓ) (pref i)

variable {ι : Type*} [Fintype ι] {ℓ : ℕ}

/-- An exchange economy has at least one agent (`∑ᵢ ωᵢ ≫ 0` and `ℓ ≥ 1`). -/
theorem ExchangeEconomy.nonempty (E : ExchangeEconomy ι ℓ) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := E.total_pos ⟨0, E.hℓ⟩
  simp at this

/-- Strict preference is preserved when the better bundle is replaced by a weakly better one. -/
theorem ExchangeEconomy.strict_of_pref_of_strict (E : ExchangeEconomy ι ℓ) (i : ι)
    {a b c : Fin ℓ → ℝ} (ha : a ∈ nonnegOrthant ℓ) (hb : b ∈ nonnegOrthant ℓ)
    (hc : c ∈ nonnegOrthant ℓ) (hab : E.pref i a b) (hbc : Strict (E.pref i) b c) :
    Strict (E.pref i) a c :=
  ⟨(E.pref_rational i).2 a ha b hb c hc hab hbc.1,
    fun hca => hbc.2 ((E.pref_rational i).2 c hc a ha b hb hca hab)⟩

/-- With continuity, a nondecreasing preference relation prefers more of every good weakly:
`x ≤ y` implies `y ≿ x`. -/
theorem ExchangeEconomy.pref_of_le (E : ExchangeEconomy ι ℓ) (i : ι) {x y : Fin ℓ → ℝ}
    (hx : x ∈ nonnegOrthant ℓ) (hxy : x ≤ y) : E.pref i y x := by
  have hy : y ∈ nonnegOrthant ℓ := fun k => (hx k).trans (hxy k)
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hmem : ∀ n : ℕ, (fun k => y k + 1 / ((n : ℝ) + 1)) ∈ nonnegOrthant ℓ :=
    fun n k => by
      change 0 ≤ y k + 1 / ((n : ℝ) + 1)
      linarith [hy k, hpos n]
  have hlim : Filter.Tendsto (fun n : ℕ => fun k => y k + 1 / ((n : ℝ) + 1)) Filter.atTop
      (nhds y) := by
    rw [tendsto_pi_nhds]
    intro k
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (y k)
  exact E.pref_cont i _ (fun _ => x) y x hmem (fun _ => hx) hy hx
    (fun n => E.pref_nondecreasing i x hx _ (hmem n) fun k => by
      linarith [hxy k, hpos n]) hlim tendsto_const_nhds

/-- Strong monotonicity implies O&R's "increasing" (`PrefMonotone`). -/
theorem exch_prefMonotone_of_stronglyMonotone (hℓ : 0 < ℓ)
    {r : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop} (h : PrefStronglyMonotone (nonnegOrthant ℓ) r) :
    PrefMonotone (nonnegOrthant ℓ) r :=
  fun x hx y hy hxy => h x hx y hy (fun k => (hxy k).le)
    fun he => (hxy ⟨0, hℓ⟩).ne (congrFun he ⟨0, hℓ⟩).symm

/-- An increasing preference relation is locally nonsatiated. -/
theorem exch_lns_of_prefMonotone {r : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop}
    (h : PrefMonotone (nonnegOrthant ℓ) r) : LocallyNonsatiated (nonnegOrthant ℓ) r := by
  intro x hx ε hε
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hδ : 0 < ε / ((ℓ : ℝ) + 1) := by positivity
  have hδε : ε / ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) = ε := div_mul_cancel₀ ε (by positivity)
  have hmem : (fun k => x k + ε / ((ℓ : ℝ) + 1)) ∈ nonnegOrthant ℓ := fun k => by
    change 0 ≤ x k + ε / ((ℓ : ℝ) + 1)
    linarith [hx k]
  refine ⟨_, hmem, ?_, h x hx _ hmem fun k => by
    linarith⟩
  unfold euclidDist
  have hsum : ∑ l : Fin ℓ, ((fun k => x k + ε / ((ℓ : ℝ) + 1)) l - x l) ^ 2 =
      (ℓ : ℝ) * (ε / ((ℓ : ℝ) + 1)) ^ 2 := by
    simp
  rw [hsum]
  calc Real.sqrt ((ℓ : ℝ) * (ε / ((ℓ : ℝ) + 1)) ^ 2) ≤ Real.sqrt (ε ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_pos hδ hδ])
    _ = ε := Real.sqrt_sq hε.le

/-- With continuity and nondecreasingness, a strictly quasi-concave preference relation is
strongly monotone: `x ≤ y`, `y ≠ x` imply `y ≻ x` (the midpoint of `x` and `y` is strictly
better than `x` and weakly worse than `y`). -/
theorem ExchangeEconomy.prefStronglyMonotone_of_strictlyConvex (E : ExchangeEconomy ι ℓ)
    (i : ι) (hsc : PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) :
    PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i) := by
  intro x hx y hy hxy hne
  refine ⟨E.pref_of_le i hx hxy, fun hxy' => ?_⟩
  have hxx : E.pref i x x := ((E.pref_rational i).1 x hx x hx).elim id id
  have hm := hsc x hx y hy x hx (E.pref_of_le i hx hxy) hxx hne (1 / 2) (by norm_num)
    (by norm_num)
  have hmX : (1 / 2 : ℝ) • y + (1 - 1 / 2 : ℝ) • x ∈ nonnegOrthant ℓ :=
    convex_nonnegOrthant ℓ hy hx (by norm_num) (by norm_num) (by norm_num)
  have hmy : (1 / 2 : ℝ) • y + (1 - 1 / 2 : ℝ) • x ≤ y := fun k => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hxy k]
  exact hm.2 ((E.pref_rational i).2 x hx y hy _ hmX hxy' (E.pref_of_le i hmX hmy))

/-! ### Allocations and competitive equilibrium -/

/-- **Definition** (O&R, p. 269). An allocation: a profile of bundles `xᵢ ∈ ℝ^ℓ_+` with
`∑ᵢ xᵢ = ∑ᵢ ωᵢ`. -/
def ExchangeEconomy.IsAllocation (E : ExchangeEconomy ι ℓ) (x : ι → Fin ℓ → ℝ) : Prop :=
  (∀ i, x i ∈ nonnegOrthant ℓ) ∧ ∑ i, x i = ∑ i, E.ω i

/-- **Definition** (O&R, p. 269). A competitive equilibrium `(p*, (x*ᵢ))`: a price vector
`p* ∈ ℝ^ℓ_+`, `p* ≠ 0`, and an allocation `x*` with `p*·x*ᵢ ≤ p*·ωᵢ` and (269.1): `x*ᵢ ≿ᵢ xᵢ`
for every `xᵢ ∈ ℝ^ℓ_+` with `p*·xᵢ ≤ p*·ωᵢ`. -/
def ExchangeEconomy.IsCompEq (E : ExchangeEconomy ι ℓ) (p : Fin ℓ → ℝ)
    (x : ι → Fin ℓ → ℝ) : Prop :=
  p ∈ nonnegOrthant ℓ ∧ p ≠ 0 ∧ E.IsAllocation x ∧
    ∀ i, p ⬝ᵥ x i ≤ p ⬝ᵥ E.ω i ∧
      ∀ y ∈ nonnegOrthant ℓ, p ⬝ᵥ y ≤ p ⬝ᵥ E.ω i → E.pref i (x i) y

/-- **(269.1)** (O&R, p. 269). In a competitive equilibrium each agent's bundle is optimal in
his budget set. -/
theorem eq_269_1 (E : ExchangeEconomy ι ℓ) {p : Fin ℓ → ℝ} {x : ι → Fin ℓ → ℝ}
    (h : E.IsCompEq p x) (i : ι) {y : Fin ℓ → ℝ} (hy : y ∈ nonnegOrthant ℓ)
    (hb : p ⬝ᵥ y ≤ p ⬝ᵥ E.ω i) : E.pref i (x i) y :=
  (h.2.2.2 i).2 y hy hb

/-- **Definition** (O&R, p. 269). A competitive allocation: the allocation of some competitive
equilibrium. -/
def ExchangeEconomy.IsCompAlloc (E : ExchangeEconomy ι ℓ) (x : ι → Fin ℓ → ℝ) : Prop :=
  ∃ p, E.IsCompEq p x

/-- **Claim** (O&R, §13.6, pp. 270–271, Figure 270.1). In a competitive equilibrium every
agent's bundle lies on his budget line through his endowment: `p*·x*ᵢ = p*·ωᵢ`. -/
theorem claim_13_6_e (E : ExchangeEconomy ι ℓ) {p : Fin ℓ → ℝ} {x : ι → Fin ℓ → ℝ}
    (h : E.IsCompEq p x) (i : ι) : p ⬝ᵥ x i = p ⬝ᵥ E.ω i := by
  obtain ⟨-, -, ⟨-, hsum⟩, hopt⟩ := h
  have htot : ∑ j, (p ⬝ᵥ E.ω j - p ⬝ᵥ x j) = 0 := by
    rw [Finset.sum_sub_distrib, ← dotProduct_sum, ← dotProduct_sum, hsum, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hopt j).1).1 htot i
    (Finset.mem_univ i)
  linarith

/-! ### The associated coalitional game and the core -/

/-- The profiles `(xᵢ)` of bundles `xᵢ ∈ ℝ^ℓ_+`: the consequences `X` of the game of an
exchange economy (O&R, p. 271). -/
abbrev BundleProfile (ι : Type*) (ℓ : ℕ) : Type _ :=
  {x : ι → Fin ℓ → ℝ // ∀ i, x i ∈ nonnegOrthant ℓ}

/-- **Definition** (O&R, p. 271). The coalitional game `⟨N, X, V, (≿ᵢ)⟩` associated with an
exchange economy: `X` the profiles of bundles in `ℝ^ℓ_+`,
`V(S) = {x ∈ X : ∑_{i∈S} xᵢ = ∑_{i∈S} ωᵢ, xⱼ = ωⱼ for j ∉ S}` and `x ≿ᵢ y ⟺ xᵢ ≿ᵢ yᵢ`. -/
def ExchangeEconomy.game (E : ExchangeEconomy ι ℓ) : CoalitionalGame ι (BundleProfile ι ℓ) where
  N := Finset.univ
  V := fun S => {x | ∑ i ∈ S, x.1 i = ∑ i ∈ S, E.ω i ∧ ∀ j, j ∉ S → x.1 j = E.ω j}
  pref := fun i x y => E.pref i (x.1 i) (y.1 i)
  pref_total := fun i x y => (E.pref_rational i).1 _ (x.2 i) _ (y.2 i)
  pref_trans := fun i x y z => (E.pref_rational i).2 _ (x.2 i) _ (y.2 i) _ (z.2 i)

/-- **Definition** (O&R, p. 271). The core of an exchange economy: the core (Definition 268.3)
of the associated coalitional game, as a set of profiles of bundles. -/
def ExchangeEconomy.core (E : ExchangeEconomy ι ℓ) : Set (ι → Fin ℓ → ℝ) :=
  Subtype.val '' E.game.core

/-- The coalition `S` can improve on `x` in the economy: a nonempty `S` and bundles
`yᵢ ∈ ℝ^ℓ_+`, `i ∈ S`, with `∑_{i∈S} yᵢ = ∑_{i∈S} ωᵢ` and `yᵢ ≻ᵢ xᵢ` for every `i ∈ S`. -/
def ExchangeEconomy.Blocks (E : ExchangeEconomy ι ℓ) (S : Finset ι) (x : ι → Fin ℓ → ℝ) :
    Prop :=
  S.Nonempty ∧ ∃ y : ι → Fin ℓ → ℝ, (∀ i ∈ S, y i ∈ nonnegOrthant ℓ) ∧
    ∑ i ∈ S, y i = ∑ i ∈ S, E.ω i ∧ ∀ i ∈ S, Strict (E.pref i) (y i) (x i)

/-- **Claim** (O&R, §13.6, p. 271): "each agent cares only about his own consumption". -/
theorem claim_13_6_f (E : ExchangeEconomy ι ℓ) (i : ι) (x y : BundleProfile ι ℓ) :
    E.game.pref i x y ↔ E.pref i (x.1 i) (y.1 i) :=
  Iff.rfl

/-- **Definition** (O&R, p. 271), unfolded: `x` is in the core iff it is an allocation and no
coalition can improve on it by redistributing its own endowment. -/
theorem ExchangeEconomy.mem_core_iff (E : ExchangeEconomy ι ℓ) (x : ι → Fin ℓ → ℝ) :
    x ∈ E.core ↔ E.IsAllocation x ∧ ∀ S, ¬ E.Blocks S x := by
  classical
  constructor
  · rintro ⟨z, ⟨hzV, hz⟩, rfl⟩
    obtain ⟨hz1, -⟩ := hzV
    refine ⟨⟨z.2, hz1⟩, ?_⟩
    rintro S ⟨hS, y, hy, hsum, hstr⟩
    let w : BundleProfile ι ℓ := ⟨fun i => if i ∈ S then y i else E.ω i, fun i => by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        exact hy i hi
      · simp only [hi, ↓reduceIte]
        exact E.ω_mem i⟩
    have hw : ∀ i ∈ S, w.1 i = y i := fun i hi => by simp [w, hi]
    refine hz S ⟨⟨hS, Finset.subset_univ S⟩, w, ⟨?_, fun j hj => by simp [w, hj]⟩,
      fun i hi => ?_⟩
    · rw [← hsum]
      exact Finset.sum_congr rfl hw
    · change Strict (E.pref i) (w.1 i) (z.1 i)
      rw [hw i hi]
      exact hstr i hi
  · rintro ⟨⟨hx0, hsum⟩, hb⟩
    refine ⟨⟨x, hx0⟩, ⟨⟨hsum, fun j hj => absurd (Finset.mem_univ j) hj⟩, ?_⟩, rfl⟩
    rintro S ⟨⟨hS, -⟩, w, ⟨hwS, -⟩, hstr⟩
    exact hb S ⟨hS, w.1, fun i _ => w.2 i, hwS, fun i hi => hstr i hi⟩

/-- **Claim** (O&R, §13.6.2, p. 271). In the game of an exchange economy `V(N)` is the set of
allocations and `V({j}) = {(ωᵢ)}` for every agent `j`. -/
theorem claim_13_6_g (E : ExchangeEconomy ι ℓ) :
    (∀ x : BundleProfile ι ℓ, x ∈ E.game.V Finset.univ ↔ E.IsAllocation x.1) ∧
      ∀ j : ι, ∀ x : BundleProfile ι ℓ, x ∈ E.game.V {j} ↔ x.1 = E.ω := by
  refine ⟨fun x => ⟨fun h => ?_, fun h => ⟨h.2, fun j hj => absurd (Finset.mem_univ j) hj⟩⟩,
    fun j x => ⟨fun h => ?_, fun h => ⟨by rw [h], fun i _ => by rw [h]⟩⟩⟩
  · obtain ⟨h1, -⟩ := h
    exact ⟨x.2, h1⟩
  · obtain ⟨h1, h2⟩ := h
    funext i
    by_cases hij : i = j
    · subst hij
      simpa using h1
    · exact h2 i (by simpa using hij)

/-- Core allocations are individually rational: `xⱼ ≿ⱼ ωⱼ` (else `{j}` improves on `x`). -/
theorem ExchangeEconomy.core_pref_endowment (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    (hx : x ∈ E.core) (j : ι) : E.pref j (x j) (E.ω j) := by
  obtain ⟨⟨hx0, -⟩, hb⟩ := (E.mem_core_iff x).1 hx
  by_contra h
  refine hb {j} ⟨Finset.singleton_nonempty j, E.ω, fun i _ => E.ω_mem i, rfl, fun i hi => ?_⟩
  rw [Finset.mem_singleton] at hi
  subst hi
  exact ⟨((E.pref_rational i).1 _ (E.ω_mem i) _ (hx0 i)).resolve_right h, h⟩

/-- No allocation makes every agent strictly better off than a core allocation (else `N`
improves on it). -/
theorem ExchangeEconomy.core_not_dominated (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    (hx : x ∈ E.core) : ¬ ∃ x', E.IsAllocation x' ∧ ∀ j, Strict (E.pref j) (x' j) (x j) := by
  have := E.nonempty
  rintro ⟨x', ⟨hx'0, hsum⟩, hstr⟩
  exact ((E.mem_core_iff x).1 hx).2 Finset.univ
    ⟨Finset.univ_nonempty, x', fun i _ => hx'0 i, hsum, fun i _ => hstr i⟩

/-- **Claim** (O&R, §13.6.2, p. 271). The core of a two-agent economy is the set of allocations
`x` with `xⱼ ≿ⱼ ωⱼ` for both agents such that no allocation `x'` has `x'ⱼ ≻ⱼ xⱼ` for both. -/
theorem claim_13_6_h (E : ExchangeEconomy ι ℓ) (hcard : Fintype.card ι = 2)
    (x : ι → Fin ℓ → ℝ) :
    x ∈ E.core ↔ E.IsAllocation x ∧ (∀ j, E.pref j (x j) (E.ω j)) ∧
      ¬ ∃ x', E.IsAllocation x' ∧ ∀ j, Strict (E.pref j) (x' j) (x j) := by
  refine ⟨fun hx => ⟨((E.mem_core_iff x).1 hx).1, E.core_pref_endowment hx,
    E.core_not_dominated hx⟩, ?_⟩
  rintro ⟨hal, hir, hpo⟩
  refine (E.mem_core_iff x).2 ⟨hal, fun S ⟨hS, y, hy, hsum, hstr⟩ => ?_⟩
  have hle : S.card ≤ 2 := hcard ▸ Finset.card_le_univ S
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h1 | h2
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    have hyj : y j = E.ω j := by simpa using hsum
    exact (hstr j (Finset.mem_singleton_self j)).2 (by rw [hyj]; exact hir j)
  · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by rw [h2, hcard])
    subst hSu
    exact hpo ⟨y, ⟨fun i => hy i (Finset.mem_univ i), hsum⟩,
      fun j => hstr j (Finset.mem_univ j)⟩

/-! ### Proposition 272.1 -/

/-- **Proposition 272.1** (O&R, p. 272). Every competitive allocation of an exchange economy is
in the core: if `S` improves on `x*` with `y`, (269.1) gives `p*·yᵢ > p*·ωᵢ` for `i ∈ S`,
contradicting `∑_{i∈S} yᵢ = ∑_{i∈S} ωᵢ`. -/
theorem proposition_272_1 (E : ExchangeEconomy ι ℓ) {p : Fin ℓ → ℝ} {x : ι → Fin ℓ → ℝ}
    (h : E.IsCompEq p x) : x ∈ E.core := by
  obtain ⟨-, -, hal, hopt⟩ := h
  refine (E.mem_core_iff x).2 ⟨hal, fun S ⟨hS, y, hy, hsum, hstr⟩ => ?_⟩
  have hgt : ∀ i ∈ S, p ⬝ᵥ E.ω i < p ⬝ᵥ y i := by
    intro i hi
    by_contra hle
    exact (hstr i hi).2 ((hopt i).2 _ (hy i hi) (not_lt.1 hle))
  have hlt := Finset.sum_lt_sum_of_nonempty hS hgt
  rw [← dotProduct_sum, ← dotProduct_sum, hsum] at hlt
  exact lt_irrefl _ hlt

/-- **Proposition 272.1** (O&R, p. 272), for competitive allocations. -/
theorem proposition_272_1_alloc (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    (h : E.IsCompAlloc x) : x ∈ E.core :=
  proposition_272_1 E h.choose_spec

/-- **Claim** (O&R, §13.6.2, p. 272). An economy that has a competitive equilibrium has a
nonempty core. -/
theorem claim_13_6_j (E : ExchangeEconomy ι ℓ) (h : ∃ p x, E.IsCompEq p x) :
    E.core.Nonempty :=
  let ⟨_, x, hx⟩ := h
  ⟨x, proposition_272_1 E hx⟩

/-! ### The bridge to MWG 18 (`CoreEconomy` with `Y = -ℝ^ℓ_+`) -/

/-- The exchange economy as an MWG `CoreEconomy` with the free-disposal technology
`Y = -ℝ^ℓ_+` (MWG, Section 18.B, p. 653). -/
def ExchangeEconomy.toMWG (E : ExchangeEconomy ι ℓ) : CoreEconomy ι ℓ where
  pref := E.pref
  ω := E.ω
  Y := nonposOrthant ℓ

/-- An O&R allocation is MWG-feasible (with `y = 0`). -/
theorem ExchangeEconomy.isFeasible_toMWG (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    (h : E.IsAllocation x) : E.toMWG.IsFeasible x :=
  ⟨h.1, 0, fun _ => le_refl 0, by rw [zero_add]; exact h.2⟩

/-- O&R's core is contained in MWG's core of `toMWG` (only nondecreasingness and continuity are
used: a blocking coalition of MWG's economy hands the goods it would dispose of to one of its
members). -/
theorem ExchangeEconomy.core_subset_toMWG_core (E : ExchangeEconomy ι ℓ) :
    E.core ⊆ E.toMWG.core := by
  classical
  intro x hx
  obtain ⟨hal, hb⟩ := (E.mem_core_iff x).1 hx
  refine ⟨E.isFeasible_toMWG hal, ?_⟩
  rintro S ⟨hS, x', hx', y, hy, hsum'⟩
  obtain ⟨i₀, hi₀⟩ := hS
  have hy' : ∀ k, y k ≤ 0 := hy
  obtain ⟨d, hd⟩ : ∃ d : ι → Fin ℓ → ℝ, d = Pi.single i₀ (-y) := ⟨_, rfl⟩
  have hd' : ∀ i, (0 : Fin ℓ → ℝ) ≤ d i := fun i => by
    rw [hd, Pi.single_apply]
    split_ifs
    · exact fun k => neg_nonneg.2 (hy' k)
    · exact le_refl 0
  have hle : ∀ i, x' i ≤ x' i + d i := fun i => le_add_of_nonneg_right (hd' i)
  have hmem : ∀ i ∈ S, x' i + d i ∈ nonnegOrthant ℓ :=
    fun i hi k => ((hx' i hi).1 k).trans (hle i k)
  refine hb S ⟨⟨i₀, hi₀⟩, fun i => x' i + d i, hmem, ?_, fun i hi =>
    E.strict_of_pref_of_strict i (hmem i hi) (hx' i hi).1 (hal.1 i)
      (E.pref_of_le i (hx' i hi).1 (hle i)) (hx' i hi).2⟩
  have hsum : ∑ i ∈ S, x' i = y + ∑ i ∈ S, E.ω i := hsum'
  rw [Finset.sum_add_distrib, hd, Finset.sum_pi_single', hsum]
  simp only [hi₀, ↓reduceIte]
  abel

/-- An O&R competitive equilibrium is an MWG Walrasian equilibrium of `toMWG` (with `y = 0`). -/
theorem ExchangeEconomy.isCompEq_toMWG (E : ExchangeEconomy ι ℓ) {p : Fin ℓ → ℝ}
    {x : ι → Fin ℓ → ℝ} (h : E.IsCompEq p x) : E.toMWG.IsWalrasEqm x p := by
  obtain ⟨hp, -, hal, hopt⟩ := h
  refine ⟨⟨0, fun _ => le_refl 0, by rw [zero_add]; exact hal.2, fun y' hy' => ?_⟩,
    fun i => ⟨⟨hal.1 i, (hopt i).1⟩, fun z hz => (hopt i).2 z hz.1 hz.2⟩⟩
  rw [dotProduct_zero]
  exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hp k) (hy' k)

/-- MWG equilibrium prices of `toMWG` are nonnegative (profit maximization on `-ℝ^ℓ_+`). -/
theorem ExchangeEconomy.walras_price_nonneg (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    {p : Fin ℓ → ℝ} (h : E.toMWG.IsWalrasEqm x p) (k : Fin ℓ) : 0 ≤ p k := by
  obtain ⟨⟨y, hy, -, hmax⟩, -⟩ := h
  have h0 : p ⬝ᵥ y = 0 := profit_eq_zero_of_max isCRSTechnology_nonposOrthant hy hmax
  have hk := hmax (-Pi.single k 1) fun l => neg_nonpos.2 (by
    rw [Pi.single_apply]
    split_ifs <;> norm_num)
  rw [dotProduct_neg, dotProduct_single, mul_one, h0] at hk
  linarith

/-- With increasing preferences, MWG equilibrium prices of `toMWG` are not `0` (at `p = 0`
every bundle is affordable and none is maximal). -/
theorem ExchangeEconomy.walras_price_ne_zero (E : ExchangeEconomy ι ℓ)
    (hinc : ∀ i, PrefMonotone (nonnegOrthant ℓ) (E.pref i)) {x : ι → Fin ℓ → ℝ}
    {p : Fin ℓ → ℝ} (h : E.toMWG.IsWalrasEqm x p) : p ≠ 0 := by
  rintro rfl
  obtain ⟨i⟩ := E.nonempty
  obtain ⟨-, hx⟩ := h
  have hxi : x i ∈ nonnegOrthant ℓ := (hx i).1.1
  have hz : (fun k => x i k + 1) ∈ nonnegOrthant ℓ := fun k => by
    change 0 ≤ x i k + 1
    linarith [hxi k]
  exact (hinc i (x i) hxi _ hz fun k => by linarith).2
    ((hx i).2 _ ⟨hz, by simp⟩)

/-- With strongly monotone preferences, MWG equilibrium prices of `toMWG` are `≫ 0`. -/
theorem ExchangeEconomy.walras_price_pos (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) {x : ι → Fin ℓ → ℝ}
    {p : Fin ℓ → ℝ} (h : E.toMWG.IsWalrasEqm x p) (k : Fin ℓ) : 0 < p k := by
  rcases (E.walras_price_nonneg h k).lt_or_eq with hk | hk
  · exact hk
  exfalso
  obtain ⟨i⟩ := E.nonempty
  have hxi : x i ∈ nonnegOrthant ℓ := (h.2 i).1.1
  have hle : x i ≤ x i + Pi.single k 1 :=
    le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)
  have hz : x i + Pi.single k 1 ∈ budgetSetOn (nonnegOrthant ℓ) p (p ⬝ᵥ E.ω i) := by
    refine ⟨fun l => (hxi l).trans (hle l), ?_⟩
    rw [dotProduct_add, dotProduct_single, ← hk, mul_one, add_zero]
    exact (h.2 i).1.2
  have hne : x i + Pi.single k 1 ≠ x i := by
    intro he
    have := congrFun he k
    simp at this
  exact (hsm i (x i) hxi _ hz.1 hle hne).2 ((h.2 i).2 _ hz)

/-- With strongly monotone preferences an MWG equilibrium of `toMWG` disposes of nothing: its
consumption profile is an O&R allocation. -/
theorem ExchangeEconomy.walras_isAllocation (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) {x : ι → Fin ℓ → ℝ}
    {p : Fin ℓ → ℝ} (h : E.toMWG.IsWalrasEqm x p) : E.IsAllocation x := by
  obtain ⟨y, hy, hsum, hmax⟩ := h.1
  have hy' : ∀ k, y k ≤ 0 := hy
  have h0 : ∑ k, p k * y k = 0 := profit_eq_zero_of_max isCRSTechnology_nonposOrthant hy hmax
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun k _ =>
    mul_nonpos_of_nonneg_of_nonpos (E.walras_price_pos hsm h k).le (hy' k)).1 h0
  have hy0 : y = 0 := funext fun k => by
    rcases mul_eq_zero.1 (hterm k (Finset.mem_univ k)) with hp | hyk
    · exact absurd hp (E.walras_price_pos hsm h k).ne'
    · exact hyk
  have hsum' : ∑ i, x i = y + ∑ i, E.ω i := hsum
  exact ⟨fun i => (h.2 i).1.1, by rw [hsum', hy0, zero_add]⟩

/-- **Bridge** (O&R, p. 269; MWG, p. 655). With strongly monotone preferences the O&R
competitive equilibria are exactly the MWG Walrasian equilibria of `toMWG` (MWG's definition
has no clause `p ≠ 0`; here every equilibrium price is `≫ 0`). -/
theorem ExchangeEconomy.isCompEq_iff_toMWG (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) (p : Fin ℓ → ℝ)
    (x : ι → Fin ℓ → ℝ) : E.IsCompEq p x ↔ E.toMWG.IsWalrasEqm x p := by
  refine ⟨E.isCompEq_toMWG, fun h => ⟨fun k => (E.walras_price_pos hsm h k).le, fun hp0 => ?_,
    E.walras_isAllocation hsm h, fun i => ⟨(h.2 i).1.2, fun z hz hzb => (h.2 i).2 z ⟨hz, hzb⟩⟩⟩⟩
  have := E.walras_price_pos hsm h ⟨0, E.hℓ⟩
  rw [hp0] at this
  exact lt_irrefl _ this

/-- **Bridge**: with strongly monotone preferences the competitive allocations are MWG's
Walrasian allocations of `toMWG`. -/
theorem ExchangeEconomy.isCompAlloc_iff_toMWG (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) (x : ι → Fin ℓ → ℝ) :
    E.IsCompAlloc x ↔ E.toMWG.IsWalrasAlloc x :=
  exists_congr fun p => E.isCompEq_iff_toMWG hsm p x

/-- **Bridge** (O&R, p. 271; MWG, Definition 18.B.2). With strongly monotone preferences the
core of the exchange economy is MWG's core of `toMWG` (free disposal in feasibility and in
blocking changes nothing: disposed goods can be shared out to make everybody better off). -/
theorem ExchangeEconomy.core_eq_toMWG_core (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) :
    E.core = E.toMWG.core := by
  refine Set.Subset.antisymm E.core_subset_toMWG_core fun x hx => ?_
  obtain ⟨⟨hx0, y, hy, hsum⟩, hb⟩ := hx
  have hy' : ∀ k, y k ≤ 0 := hy
  have hsum' : ∑ i, x i = y + ∑ i, E.ω i := hsum
  have := E.nonempty
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hc : (0 : ℝ) < 1 / (Fintype.card ι : ℝ) := by positivity
  have hy0 : y = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hle : ∀ i, x i ≤ x i + (1 / (Fintype.card ι : ℝ)) • -y := fun i =>
      le_add_of_nonneg_right (smul_nonneg hc.le fun l => neg_nonneg.2 (hy' l))
    have hmem : ∀ i, x i + (1 / (Fintype.card ι : ℝ)) • -y ∈ nonnegOrthant ℓ :=
      fun i l => (hx0 i l).trans (hle i l)
    have hne' : ∀ i, x i + (1 / (Fintype.card ι : ℝ)) • -y ≠ x i := fun i he => by
      have h1 := congrFun he k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h1
      have h2 : 1 / (Fintype.card ι : ℝ) * y k = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hc.ne' h3
      · exact hk h3
    refine hb Finset.univ ⟨Finset.univ_nonempty,
      fun i => x i + (1 / (Fintype.card ι : ℝ)) • -y,
      fun i _ => ⟨hmem i, hsm i (x i) (hx0 i) _ (hmem i) (hle i) (hne' i)⟩, 0,
      fun _ => le_refl 0, ?_⟩
    change ∑ i, (x i + (1 / (Fintype.card ι : ℝ)) • -y) = 0 + ∑ i, E.ω i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hsum',
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hcard.ne', one_smul, zero_add]
    abel
  refine (E.mem_core_iff x).2 ⟨⟨hx0, by rw [hsum', hy0, zero_add]⟩,
    fun S ⟨hS, z, hz, hzs, hstr⟩ => hb S ⟨hS, z, fun i hi => ⟨hz i hi, hstr i hi⟩, 0,
      fun _ => le_refl 0, by rw [zero_add]; exact hzs⟩⟩

/-- **Bridge** (O&R, pp. 272–273; MWG, p. 653). If every `≿ᵢ` is strictly quasi-concave, the
MWG economy `toMWG` satisfies MWG's standing assumptions of Section 18.B (constant returns
`Y = -ℝ^ℓ_+`, `ωᵢ ≥ 0`, rational, continuous, strictly convex, strongly monotone). -/
theorem ExchangeEconomy.toMWG_standing (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) : E.toMWG.Standing :=
  ⟨isCRSTechnology_nonposOrthant, fun i => ⟨E.ω_mem i, E.pref_rational i, E.pref_cont i, hsc i,
    E.prefStronglyMonotone_of_strictlyConvex i (hsc i)⟩⟩

/-- **Definition** (O&R, p. 272). The `k`-replica `kE` (`k ≥ 1`): agents `(i, m)`,
`m = 1, …, k`, where agent `(i, m)` (of type `i`) has the endowment and preferences of `i`. -/
def ExchangeEconomy.replica (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k) :
    ExchangeEconomy (ι × Fin k) ℓ where
  hℓ := E.hℓ
  ω := fun j => E.ω j.1
  ω_mem := fun j => E.ω_mem j.1
  total_pos := fun l => by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    exact mul_pos (by exact_mod_cast hk) (E.total_pos l)
  pref := fun j => E.pref j.1
  pref_rational := fun j => E.pref_rational j.1
  pref_nondecreasing := fun j => E.pref_nondecreasing j.1
  pref_cont := fun j => E.pref_cont j.1
  pref_quasiConcave := fun j => E.pref_quasiConcave j.1

/-- **Bridge**: the replica of the O&R economy is MWG's replica (MWG, p. 656). -/
theorem ExchangeEconomy.replica_toMWG (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k) :
    (E.replica k hk).toMWG = E.toMWG.replica k :=
  rfl

/-! ### Existence of competitive equilibrium (p. 270) -/

/-- Converting a free-disposal (MWG) equilibrium with `p ≠ 0` into an O&R competitive
equilibrium at the same prices: the disposed goods have price `0` and are handed to one agent,
who (by nondecreasingness and continuity) likes the bigger bundle at least as much. -/
theorem ExchangeEconomy.exists_compEq_of_walras (E : ExchangeEconomy ι ℓ)
    {x : ι → Fin ℓ → ℝ} {p : Fin ℓ → ℝ} (h : E.toMWG.IsWalrasEqm x p) (hp : p ≠ 0) :
    ∃ x', E.IsCompEq p x' := by
  classical
  obtain ⟨i₀⟩ := E.nonempty
  have hpn : ∀ k, 0 ≤ p k := E.walras_price_nonneg h
  obtain ⟨⟨y, hy, hsum, hmax⟩, hx⟩ := h
  have hy' : ∀ k, y k ≤ 0 := hy
  have h0 : p ⬝ᵥ y = 0 := profit_eq_zero_of_max isCRSTechnology_nonposOrthant hy hmax
  have hsum' : ∑ i, x i = y + ∑ i, E.ω i := hsum
  obtain ⟨d, hd⟩ : ∃ d : ι → Fin ℓ → ℝ, d = Pi.single i₀ (-y) := ⟨_, rfl⟩
  have hd' : ∀ i, (0 : Fin ℓ → ℝ) ≤ d i := fun i => by
    rw [hd, Pi.single_apply]
    split_ifs
    · exact fun k => neg_nonneg.2 (hy' k)
    · exact le_refl 0
  have hle : ∀ i, x i ≤ x i + d i := fun i => le_add_of_nonneg_right (hd' i)
  have hdp : ∀ i, p ⬝ᵥ d i = 0 := fun i => by
    by_cases hi : i = i₀
    · subst hi
      rw [hd, Pi.single_eq_same, dotProduct_neg, h0, neg_zero]
    · rw [hd, Pi.single_eq_of_ne hi, dotProduct_zero]
  have hxi : ∀ i, x i ∈ nonnegOrthant ℓ := fun i => (hx i).1.1
  have hmem : ∀ i, x i + d i ∈ nonnegOrthant ℓ :=
    fun i k => (hxi i k).trans (hle i k)
  refine ⟨fun i => x i + d i, hpn, hp, ⟨hmem, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [Finset.sum_add_distrib, hd, Finset.sum_pi_single', hsum']
    simp only [Finset.mem_univ, ↓reduceIte]
    abel
  · rw [dotProduct_add, hdp, add_zero]
    exact (hx i).1.2
  · intro z hz hzb
    exact (E.pref_rational i).2 _ (hmem i) _ (hxi i) z hz (E.pref_of_le i (hxi i) (hle i))
      ((hx i).2 z ⟨hz, hzb⟩)

/-- The ownership economy (MWG, Section 16.B) of an exchange economy: one firm with the
free-disposal technology, owned in equal shares, satisfies every hypothesis of MWG's
Proposition 17.BB.2 when the preferences are increasing (the feasible set is bounded by the
total endowment). -/
theorem ExchangeEconomy.generalExistenceHyp (E : ExchangeEconomy ι ℓ)
    (hinc : ∀ i, PrefMonotone (nonnegOrthant ℓ) (E.pref i)) :
    MWG.PositiveEquilibriumTheory.GeneralExistenceHyp
      (E.toMWG.toPriv fun _ => 1 / (Fintype.card ι : ℝ)) := by
  have := E.nonempty
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun _ => isClosed_nonnegOrthant, fun _ => convex_nonnegOrthant ℓ, E.pref_rational,
    E.pref_cont, fun i => exch_lns_of_prefMonotone (hinc i), E.pref_quasiConcave,
    fun i => ⟨0, fun _ => le_refl 0, fun k => E.ω_mem i k⟩, fun _ => isClosed_nonposOrthant,
    fun _ => isCRSTechnology_nonposOrthant.1, fun _ => isCRSTechnology_nonposOrthant.2.1,
    fun _ y hy y' hy' k => (hy' k).trans (hy k), ?_,
    ⟨fun _ _ => ⟨div_nonneg zero_le_one hcard.le, ?_⟩, fun _ => ?_⟩⟩
  · have hW : ∀ k, ∑ i, E.ω i k ≤ ∑ l, ∑ i, E.ω i l := fun k =>
      Finset.single_le_sum (f := fun l => ∑ i, E.ω i l)
        (fun l _ => Finset.sum_nonneg fun i _ => E.ω_mem i l) (Finset.mem_univ k)
    refine (isCompact_Icc (a := ((fun _ _ => -∑ l, ∑ i, E.ω i l, fun _ _ => -∑ l, ∑ i, E.ω i l) :
        (ι → Fin ℓ → ℝ) × (Unit → Fin ℓ → ℝ)))
      (b := (fun _ _ => ∑ l, ∑ i, E.ω i l, fun _ _ => ∑ l, ∑ i, E.ω i l))).of_isClosed_subset
      (MWG.PositiveEquilibriumTheory.isClosed_bbFeasibleSet (fun _ => isClosed_nonnegOrthant)
        fun _ => isClosed_nonposOrthant) fun a ha => ?_
    obtain ⟨hx, hy, hs⟩ := ha
    have hx' : ∀ i k, 0 ≤ a.1 i k := fun i k => hx i k
    have hy' : ∀ k, a.2 () k ≤ 0 := fun k => hy () k
    have hsl : ∀ k, ∑ i, a.1 i k ≤ ∑ i, E.ω i k + a.2 () k := fun k => by
      have := hs k
      simpa [Finset.sum_apply, CoreEconomy.toPriv, ExchangeEconomy.toMWG] using this
    have hxle : ∀ i k, a.1 i k ≤ ∑ i, E.ω i k + a.2 () k := fun i k =>
      (Finset.single_le_sum (fun j _ => hx' j k) (Finset.mem_univ i)).trans (hsl k)
    have hs0 : ∀ k, 0 ≤ ∑ i, a.1 i k := fun k => Finset.sum_nonneg fun i _ => hx' i k
    have hW0 : ∀ k, 0 ≤ ∑ i, E.ω i k := fun k => Finset.sum_nonneg fun i _ => E.ω_mem i k
    refine ⟨⟨fun i k => ?_, fun j k => ?_⟩, ⟨fun i k => ?_, fun j k => ?_⟩⟩
    · change -(∑ l, ∑ i, E.ω i l) ≤ a.1 i k
      linarith [hx' i k, hW k, hW0 k]
    · change -(∑ l, ∑ i, E.ω i l) ≤ a.2 j k
      linarith [hsl k, hs0 k, hW k]
    · change a.1 i k ≤ ∑ l, ∑ i, E.ω i l
      linarith [hxle i k, hy' k, hW k]
    · change a.2 j k ≤ ∑ l, ∑ i, E.ω i l
      linarith [hy' k, hW k, hW0 k]
  · exact (div_le_one hcard).2 (by exact_mod_cast Fintype.card_pos)
  · change ∑ _i : ι, 1 / (Fintype.card ι : ℝ) = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard.ne']

/-- **Claim** (O&R, §13.6.1, p. 270; Arrow–Hahn 1971, Theorem 5, p. 119), the case where every
endowment is `≫ 0`: an exchange economy in which every preference relation is increasing has a
competitive equilibrium. Proof through MWG's footnote 17.BB.82 (an equilibrium of the economy
with free disposal and `p ≠ 0`), then `exists_compEq_of_walras`. The general statement (only
`∑ᵢ ωᵢ ≫ 0`) is OPEN. -/
theorem claim_13_6_b (E : ExchangeEconomy ι ℓ)
    (hinc : ∀ i, PrefMonotone (nonnegOrthant ℓ) (E.pref i)) (hω : ∀ i k, 0 < E.ω i k) :
    ∃ p x, E.IsCompEq p x := by
  have := E.nonempty
  obtain ⟨a, p, ha, hp, -⟩ := MWG.PositiveEquilibriumTheory.footnote_17_BB_82
    (E.generalExistenceHyp hinc) fun i => ⟨0, fun _ => le_refl 0, fun k => hω i k⟩
  have hW : E.toMWG.IsWalrasEqm a.x p :=
    (isWalrasEqm_iff_toPriv E.toMWG isCRSTechnology_nonposOrthant _ a.x p).2
      ⟨a.y (), (ha.1 ()).1, ha⟩
  obtain ⟨x, hx⟩ := E.exists_compEq_of_walras hW hp
  exact ⟨p, x, hx⟩

/-- **Claim** (O&R, §13.6.1, p. 270), the case of utility-represented preferences with only
`∑ᵢ ωᵢ ≫ 0`: if every `≿ᵢ` is represented by a continuous, strictly quasi-concave, strongly
monotone utility (MWG's `StandardUtility`), a competitive equilibrium exists. Proof through
MWG's Proposition 17.C.1 (`proposition_17_C_1_economy`). -/
theorem claim_13_6_b_utility (E : ExchangeEconomy ι ℓ) (u : ι → (Fin ℓ → ℝ) → ℝ)
    (hrep : ∀ i, E.pref i = utilityPref (u i))
    (hu : ∀ i, MWG.PositiveEquilibriumTheory.StandardUtility (u i)) :
    ∃ p x, E.IsCompEq p x := by
  obtain ⟨p, a, ha⟩ := MWG.PositiveEquilibriumTheory.proposition_17_C_1_economy
    (E := ⟨fun _ => nonnegOrthant ℓ, u, E.ω⟩) E.hℓ (fun _ => rfl) hu E.ω_mem fun k => by
      simpa [MWG.GeneralEquilibriumExamples.ExchangeEconomy.totalEndowment, Finset.sum_apply]
        using E.total_pos k
  have heq : MWG.PositiveEquilibriumTheory.pureExchangeEconomy ⟨fun _ => nonnegOrthant ℓ, u, E.ω⟩
      = E.toMWG.toPriv fun _ => 1 := by
    simp only [MWG.PositiveEquilibriumTheory.pureExchangeEconomy, CoreEconomy.toPriv,
      ExchangeEconomy.toMWG]
    congr 1
    funext i
    exact (hrep i).symm
  rw [heq] at ha
  have hW : E.toMWG.IsWalrasEqm a.x p :=
    (isWalrasEqm_iff_toPriv E.toMWG isCRSTechnology_nonposOrthant _ a.x p).2
      ⟨a.y (), (ha.1 ()).1, ha⟩
  have hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i) := fun i => by
    rw [hrep i]
    exact (hu i).2.2
  obtain ⟨x, hx⟩ := E.exists_compEq_of_walras hW (E.walras_price_ne_zero
    (fun i => exch_prefMonotone_of_stronglyMonotone E.hℓ (hsm i)) hW)
  exact ⟨p, x, hx⟩

/-! ### Concrete economies -/

/-- The linear utility `∑ₖ xₖ`. -/
def exchLinU (x : Fin ℓ → ℝ) : ℝ := ∑ k, x k

/-- The linear utility is strongly monotone on `ℝ^ℓ_+`. -/
theorem exchLinU_stronglyMonotone :
    PrefStronglyMonotone (nonnegOrthant ℓ) (utilityPref (exchLinU (ℓ := ℓ))) := by
  intro x _ y _ hxy hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have hlt : exchLinU x < exchLinU y :=
    Finset.sum_lt_sum (fun l _ => hxy l) ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hxy k) hk.symm⟩
  exact ⟨hlt.le, not_le.2 hlt⟩

/-- The linear utility gives convex preferences. -/
theorem exchLinU_prefConvex :
    PrefConvex (nonnegOrthant ℓ) (utilityPref (exchLinU (ℓ := ℓ))) := by
  intro x _ y hy z hz a b ha hb hab
  refine ⟨convex_nonnegOrthant ℓ hy.1 hz.1 ha hb hab, ?_⟩
  have h1 : exchLinU x ≤ exchLinU y := hy.2
  have h2 : exchLinU x ≤ exchLinU z := hz.2
  change exchLinU x ≤ exchLinU (a • y + b • z)
  have hlin : exchLinU (a • y + b • z) = a * exchLinU y + b * exchLinU z := by
    simp only [exchLinU, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  have hx : a * exchLinU x + b * exchLinU x = exchLinU x := by rw [← add_mul, hab, one_mul]
  rw [hlin]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- The exchange economy in which every agent has the linear utility `∑ₖ xₖ` (an instance of
the definition: increasing, continuous, quasi-concave preferences). -/
def linearExchange (hℓ : 0 < ℓ) (ω : ι → Fin ℓ → ℝ) (hω : ∀ i, ω i ∈ nonnegOrthant ℓ)
    (htot : ∀ k, 0 < ∑ i, ω i k) : ExchangeEconomy ι ℓ where
  hℓ := hℓ
  ω := ω
  ω_mem := hω
  total_pos := htot
  pref := fun _ => utilityPref exchLinU
  pref_rational := fun _ => rationalOn_utilityPref _ _
  pref_nondecreasing := fun _ _ _ _ _ hxy => Finset.sum_le_sum fun k _ => (hxy k).le
  pref_cont := fun _ => prefContinuous_utilityPref
    (show Continuous (exchLinU (ℓ := ℓ)) from
      continuous_finsetSum _ fun k _ => continuous_apply k).continuousOn
  pref_quasiConcave := fun _ => exchLinU_prefConvex

/-- The linear economies have strongly monotone (hence increasing) preferences: an instance of
the hypotheses of the bridge theorems and of `claim_13_6_b`. -/
theorem linearExchange_stronglyMonotone (hℓ : 0 < ℓ) (ω : ι → Fin ℓ → ℝ)
    (hω : ∀ i, ω i ∈ nonnegOrthant ℓ) (htot : ∀ k, 0 < ∑ i, ω i k) (i : ι) :
    PrefStronglyMonotone (nonnegOrthant ℓ) ((linearExchange hℓ ω hω htot).pref i) :=
  exchLinU_stronglyMonotone

/-- The square-root utility `∑ₖ √xₖ` (MWG's `sqrtU`) gives strictly convex preferences. -/
theorem exch_sqrtU_strictlyConvex :
    PrefStrictlyConvex (nonnegOrthant ℓ) (utilityPref (sqrtU (L := ℓ))) :=
  ((sqrtEconomy_standing (ι := Unit) (ω := fun _ _ => (0 : ℝ))
    fun _ _ => le_refl 0).2 ()).2.2.2.1

/-- The square-root utility gives strongly monotone preferences. -/
theorem exch_sqrtU_stronglyMonotone :
    PrefStronglyMonotone (nonnegOrthant ℓ) (utilityPref (sqrtU (L := ℓ))) :=
  ((sqrtEconomy_standing (ι := Unit) (ω := fun _ _ => (0 : ℝ))
    fun _ _ => le_refl 0).2 ()).2.2.2.2

/-- The exchange economy in which every agent has the utility `∑ₖ √xₖ` (strictly convex,
strongly monotone, continuous preferences). -/
noncomputable def sqrtExchange (hℓ : 0 < ℓ) (ω : ι → Fin ℓ → ℝ)
    (hω : ∀ i, ω i ∈ nonnegOrthant ℓ) (htot : ∀ k, 0 < ∑ i, ω i k) : ExchangeEconomy ι ℓ where
  hℓ := hℓ
  ω := ω
  ω_mem := hω
  total_pos := htot
  pref := fun _ => utilityPref sqrtU
  pref_rational := fun _ => rationalOn_utilityPref _ _
  pref_nondecreasing := fun _ x hx y hy hxy =>
    (exch_prefMonotone_of_stronglyMonotone hℓ exch_sqrtU_stronglyMonotone x hx y hy hxy).1
  pref_cont := fun _ => prefContinuous_utilityPref continuous_sqrtU.continuousOn
  pref_quasiConcave := fun _ _ hx => convex_upper_of_strictlyConvex exch_sqrtU_strictlyConvex hx

/-- Instance of `toMWG_standing`: the square-root economies satisfy MWG's standing
assumptions. -/
theorem sqrtExchange_standing (hℓ : 0 < ℓ) (ω : ι → Fin ℓ → ℝ)
    (hω : ∀ i, ω i ∈ nonnegOrthant ℓ) (htot : ∀ k, 0 < ∑ i, ω i k) :
    (sqrtExchange hℓ ω hω htot).toMWG.Standing :=
  (sqrtExchange hℓ ω hω htot).toMWG_standing fun _ => exch_sqrtU_strictlyConvex

/-- The endowments `ω₁ = (1, 0)`, `ω₂ = (0, 1)`. -/
def exchUnitEndow : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- The endowments `exchUnitEndow` are bundles in `ℝ²₊`. -/
theorem exchUnitEndow_mem (i : Fin 2) : exchUnitEndow i ∈ nonnegOrthant 2 := fun k => by
  fin_cases i <;> fin_cases k <;> simp [exchUnitEndow]

/-- The total endowment `(1, 1)` is `≫ 0`. -/
theorem exchUnitEndow_total (k : Fin 2) : 0 < ∑ i, exchUnitEndow i k := by
  fin_cases k <;> simp [exchUnitEndow, Fin.sum_univ_two]

/-- The two-agent, two-good linear economy with `ω₁ = (1, 0)`, `ω₂ = (0, 1)`. -/
def exchLinearBox : ExchangeEconomy (Fin 2) 2 :=
  linearExchange (by norm_num) exchUnitEndow exchUnitEndow_mem exchUnitEndow_total

/-- The allocation `x₁ = (a, 1 - a)`, `x₂ = (1 - a, a)`. -/
def exchSwapAlloc (a : ℝ) : Fin 2 → Fin 2 → ℝ := ![![a, 1 - a], ![1 - a, a]]

/-- Different `a` give different allocations. -/
theorem exchSwapAlloc_injective : Function.Injective exchSwapAlloc := fun a b h => by
  have := congrFun (congrFun h 0) 0
  simpa [exchSwapAlloc] using this

/-- In `exchLinearBox`, `p = (1, 1)` with the allocation `((a, 1 - a), (1 - a, a))` is a
competitive equilibrium for every `a ∈ [0, 1]`. -/
theorem exchLinearBox_compEq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    exchLinearBox.IsCompEq ![1, 1] (exchSwapAlloc a) := by
  refine ⟨fun k => by fin_cases k <;> simp, fun h => by simpa using congrFun h 0,
    ⟨fun i k => ?_, ?_⟩, fun i => ⟨?_, fun z hz hzb => ?_⟩⟩
  · fin_cases i <;> fin_cases k <;> simp [exchSwapAlloc] <;> linarith
  · funext k
    fin_cases k <;> simp [exchSwapAlloc, exchLinearBox, linearExchange, exchUnitEndow,
      Fin.sum_univ_two]
  · fin_cases i <;> simp [exchSwapAlloc, exchLinearBox, linearExchange, exchUnitEndow,
      dotProduct, Fin.sum_univ_two]
  · have hz' : z 0 + z 1 ≤ 1 := by
      fin_cases i <;> simpa [exchLinearBox, linearExchange, exchUnitEndow, dotProduct,
        Fin.sum_univ_two] using hzb
    change exchLinU z ≤ exchLinU (exchSwapAlloc a i)
    fin_cases i <;> simp [exchLinU, exchSwapAlloc, Fin.sum_univ_two] <;> linarith

/-- **Claim** (O&R, §13.6.1, p. 270): "an economy may possess many such equilibria". In the
linear economy `exchLinearBox` the set of competitive allocations is infinite. -/
theorem claim_13_6_d : {x | exchLinearBox.IsCompAlloc x}.Infinite := by
  refine Set.Infinite.mono ?_
    ((Set.Icc_infinite (zero_lt_one' ℝ)).image exchSwapAlloc_injective.injOn)
  rintro _ ⟨a, ⟨ha0, ha1⟩, rfl⟩
  exact ⟨_, exchLinearBox_compEq ha0 ha1⟩

/-- Instance of `claim_13_6_b`: the linear economy with `ω₁ = ω₂ = (1, 1)` (increasing
preferences, endowments `≫ 0`) has a competitive equilibrium. -/
theorem claim_13_6_b_example :
    ∃ p x, (linearExchange (ι := Fin 2) (ℓ := 2) (by norm_num) (fun _ _ => 1)
      (fun _ _ => zero_le_one) (fun _ => by simp)).IsCompEq p x :=
  claim_13_6_b _ (fun _ => exch_prefMonotone_of_stronglyMonotone (by norm_num)
    exchLinU_stronglyMonotone) fun _ _ => one_pos

/-- Instance of `claim_13_6_b_utility`: the square-root economy with `ω₁ = (1, 0)`,
`ω₂ = (0, 1)` (no endowment is `≫ 0`) has a competitive equilibrium. -/
theorem claim_13_6_b_utility_example :
    ∃ p x, (sqrtExchange (by norm_num) exchUnitEndow exchUnitEndow_mem
      exchUnitEndow_total).IsCompEq p x :=
  claim_13_6_b_utility _ (fun _ => MWG.PositiveEquilibriumTheory.sqrtUtility 2) (fun _ => rfl)
    fun _ => MWG.PositiveEquilibriumTheory.standardUtility_sqrtUtility 2

/-- Instance of `core_eq_toMWG_core`: in `exchLinearBox` the O&R core is MWG's core. -/
theorem exchLinearBox_core_eq : exchLinearBox.core = exchLinearBox.toMWG.core :=
  exchLinearBox.core_eq_toMWG_core fun _ => exchLinU_stronglyMonotone

end OR.Core
