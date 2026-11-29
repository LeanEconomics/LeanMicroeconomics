/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Limits to discretion: takeovers, supervision; profit maximization and the market

Tirole, *The Theory of the Firm*, §2.2, pp. 42-45 (takeovers, supervision; footnote 87) and §2.4,
p. 50.

* `claim_2_2_b`: the Grossman-Hart free-rider problem, as printed: a non-pivotal shareholder
  tenders only if the tender price is at least the post-raid value, so the raider cannot both buy
  shares and make a profit on them; with any positive takeover cost no raid is profitable.
* `claim_2_2_c`: dilution rewards the raider; `claim_2_2_d`: a large shareholder gains on his own
  shares even if the others free-ride, but internalizes only his share of the value increase, so
  his incentive to take over the firm may be too small.
* `claim_2_2_e`: team production with equal sharing (`50¢` per dollar) leads each employee to
  underprovide effort; `claim_2_2_f` (Holmström): efficient incentives with linear sharing rules
  require a marginal share of `$1` for each of the `n ≥ 2` employees, so the budget must be broken;
  `footnote_87`: the employees would then collude to expand production.
* `claim_2_4_a`: separability of internal organization and the output decision: the expected
  profit `P(q)q - (E c̃)q - E w(c̃)` and `P(q)q - (E c̃)q` have the same maximizers, so the firm is
  observationally equivalent to a monopoly with cost `c̃`.
-/

namespace TIO.TheoryOfTheFirm

/-- **Claim** (Tirole, §2.2, p. 43). The free-rider problem of Grossman and Hart (1980). A small
(non-pivotal) shareholder compares the tender price `p` with the post-raid value `v₁` of a share he
keeps; he tenders only if `p ≥ v₁`. Hence any fraction `f ≥ 0` of shares the raider acquires gives
him a profit `f(v₁ - p) ≤ 0` on them: "he cannot both buy the shares and make a profit on them".
With a takeover cost `K > 0` (information gathering), every raid that acquires shares loses
money. -/
theorem claim_2_2_b {v₁ p f K : ℝ} (htender : 0 < f → v₁ ≤ p) (hf : 0 ≤ f) (hK : 0 < K) :
    f * (v₁ - p) ≤ 0 ∧ f * (v₁ - p) - K < 0 := by
  have : f * (v₁ - p) ≤ 0 := by
    rcases hf.lt_or_eq with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos hf (by linarith [htender h])
    · rw [← h, zero_mul]
  exact ⟨this, by linarith⟩

/-- **Claim** (Tirole, §2.2, p. 43). Dilution: if after a successful raid the raider can divert `φ`
per share from minority shareholders, a minority share is worth `v₁ - φ`, small shareholders tender
at `p = v₁ - φ`, and the raider earns `fφ` on a fraction `f` of the shares: dilution "is tantamount
to a reward to the raider, and encourages takeovers". -/
theorem claim_2_2_c {v₁ φ f K : ℝ} (hφ : 0 < φ) (hf : 0 < f) (hK : K < f * φ) :
    v₁ - φ ≤ v₁ - φ ∧ 0 < f * (v₁ - (v₁ - φ)) ∧ 0 < f * (v₁ - (v₁ - φ)) - K := by
  refine ⟨le_rfl, by rw [sub_sub_cancel]; positivity, by rw [sub_sub_cancel]; linarith⟩

/-- **Claim** (Tirole, §2.2, p. 43). A large shareholder with stake `α` who raises the value of the
firm from `v₀` to `v₁` at cost `K` gains `α(v₁ - v₀) - K` even if the other shareholders free-ride
(he makes no profit on purchased shares). He internalizes only the increase in the value of his
own shares: whenever `α(v₁ - v₀) < K ≤ v₁ - v₀`, the takeover is socially worthwhile but he does
not undertake it ("their incentive … may be too small"). -/
theorem claim_2_2_d {α v₀ v₁ K : ℝ} (hα : α < 1) (hv : v₀ < v₁) :
    α * (v₁ - v₀) < v₁ - v₀ ∧
      (α * (v₁ - v₀) < K → K ≤ v₁ - v₀ → α * (v₁ - v₀) - K < 0 ∧ 0 ≤ (v₁ - v₀) - K) := by
  refine ⟨by nlinarith, fun h1 h2 => ⟨by linarith, by linarith⟩⟩

/-- **Claim** (Tirole, §2.2, p. 45). Team production with equal sharing: when two employees share
every extra dollar equally, each receives only `50¢` for each dollar he generates. With output
`e` from effort cost `e²/2`, his privately optimal effort is `1/2`, while the efficient effort is
`1`: the free-rider problem leads each to contribute too little. -/
theorem claim_2_2_e :
    (∀ e : ℝ, e / 2 - e ^ 2 / 2 ≤ 1 / 2 / 2 - (1 / 2) ^ 2 / 2) ∧
      (∀ e : ℝ, e - e ^ 2 / 2 ≤ 1 - 1 ^ 2 / 2) ∧ (1 / 2 : ℝ) < 1 := by
  refine ⟨fun e => by nlinarith [sq_nonneg (e - 1 / 2)], fun e => by nlinarith [sq_nonneg (e - 1)],
    by norm_num⟩

/-- **Claim** (Tirole, §2.2, p. 45), Holmström's budget-breaking argument with linear sharing
rules. Suppose employee `i` receives `sᵢ Y + tᵢ` of the team's output `Y = ∑ eⱼ` and has effort cost
`eᵢ²/2`. He chooses the efficient effort `1` only if `sᵢ = 1` ("if a decision yields one extra
dollar to the firm …, the employee must receive that extra dollar"). Then the marginal distribution
of profits is `∑ sᵢ = n`, which exceeds the marginal output `1` when `n ≥ 2`: the budget constraint
`∑ wᵢ = Y` must be broken by a source. -/
theorem claim_2_2_f {n : ℕ} (hn : 2 ≤ n) (s : Fin n → ℝ)
    (heff : ∀ i, ∀ e : ℝ, s i * e - e ^ 2 / 2 ≤ s i * 1 - 1 ^ 2 / 2) :
    (∀ i, s i = 1) ∧ 1 < ∑ i, s i := by
  have hs : ∀ i, s i = 1 := by
    intro i
    have := heff i (s i)
    nlinarith [sq_nonneg (s i - 1)]
  refine ⟨hs, ?_⟩
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast (by omega : 1 < n)

/-- **Footnote 87** (Tirole, p. 45). With a source paying each of the two employees `$1` for every
extra dollar, the employees "have an incentive to get together to expand production beyond its
noncooperative level": jointly they maximize `2(e₁ + e₂) - e₁²/2 - e₂²/2`, whose optimum `eᵢ = 2`
exceeds the noncooperative effort `1`. -/
theorem footnote_87 :
    (∀ e₁ e₂ : ℝ, 2 * (e₁ + e₂) - e₁ ^ 2 / 2 - e₂ ^ 2 / 2 ≤ 2 * (2 + 2) - 2 ^ 2 / 2 - 2 ^ 2 / 2) ∧
      (∀ e : ℝ, 1 * e - e ^ 2 / 2 ≤ 1 * 1 - 1 ^ 2 / 2) ∧ (1 : ℝ) < 2 := by
  refine ⟨fun e₁ e₂ => by nlinarith [sq_nonneg (e₁ - 2), sq_nonneg (e₂ - 2)],
    fun e => by nlinarith [sq_nonneg (e - 1)], by norm_num⟩

/-- **Claim** (Tirole, §2.4, p. 50). Given the optimal wage structure and the effort it induces,
the shareholders' expected profit is `E Π = P(q)q - (E c̃)q - E w(c̃)`. The choice of `q` does not
affect the managerial-control problem, so `q` maximizes `E Π` iff it maximizes `P(q)q - (E c̃)q`:
for an outside observer the firm behaves like a monopoly without X-inefficiency whose cost has the
distribution of `c̃`. -/
theorem claim_2_4_a (P : ℝ → ℝ) (Ec Ew q : ℝ) :
    (∀ q', P q' * q' - Ec * q' - Ew ≤ P q * q - Ec * q - Ew) ↔
      (∀ q', P q' * q' - Ec * q' ≤ P q * q - Ec * q) :=
  ⟨fun h q' => by linarith [h q'], fun h q' => by linarith [h q']⟩

end TIO.TheoryOfTheFirm
