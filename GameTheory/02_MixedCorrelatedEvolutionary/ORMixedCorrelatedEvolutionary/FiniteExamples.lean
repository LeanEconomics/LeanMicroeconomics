/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.MixedExtension

/-!
# Finite examples of mixed strategy Nash equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.1.2 (pp. 34-36), the Matching
Pennies remark of §3.2.1 (p. 38) and the remark on predictive content in §3.2.5 (p. 44).

* **Two-player tables.** For a game `payoffTable u₁ u₂` (project 01) the expected payoffs are
  `Σ_{a,b} α₁(a) α₂(b) uᵢ(a, b)` (`expectedPayoff_payoffTable`), and a mixed profile is a mixed
  strategy Nash equilibrium iff no pure deviation is profitable (`isMixedNE_payoffTable_iff`,
  from the general `isMixedNE_iff_degenerate_deviations`). For zero-sum tables, given one pair
  of mixed strategies guaranteeing the value `V` to each player, the mixed strategy Nash
  equilibria are exactly the pairs of strategies guaranteeing `V`
  (`isMixedNE_payoffTable_zeroSum_iff`), and every one yields `V`
  (`expectedPayoff_of_isMixedNE_zeroSum`): Proposition 22.2 for the mixed extension.
* **Example 34.1 (BoS).** The mixed strategy Nash equilibria are exactly `(e(B), e(B))`,
  `(e(S), e(S))` and `((2/3, 1/3), (1/3, 2/3))` (`example_34_1`, `example_34_1_iff`); their
  payoff profiles are `(2, 1)`, `(1, 2)` and `(2/3, 2/3)` (`bos_mixedNE_payoffs`, used for
  Example 46.1). The best response correspondences of Figure 35.1 are `claim_3_1_l`
  (player 1) and `claim_3_1_l_two` (player 2).
* **Claims of p. 36.** Proposition 22.2 applied to a strictly competitive mixed extension
  (`claim_3_1_m`, with the zero-sum instance `claim_3_1_m_zeroSum`), and a strictly competitive
  game whose mixed extension is not strictly competitive (`claim_3_1_n`).
* **Exercise 36.1 (Guessing right).** The unique mixed strategy Nash equilibrium is
  (uniform, uniform), with value `1/K` (`exercise_36_1`).
* **Exercise 36.3.** For nonempty compact convex `X, Y ⊆ ℝᵏ` there are `x* ∈ X`, `y* ∈ Y` with
  `x*·y ≤ x*·y* ≤ x·y*` (`exercise_36_3`); nonemptiness is necessary
  (`exercise_36_3_printed_false`).
* **Matching Pennies** (§3.2.1, p. 38): `(1/2, 1/2)` is the unique maxminimizer of the mixed
  extension and strictly maximizes the guaranteed payoff (`claim_3_2_b`).
* **Predictive content** (§3.2.5, p. 44): best responses to equilibrium beliefs may lie outside
  the support (`claim_3_2_j`).

Exercise 36.2 (Air strike) is in `AirStrike.lean`.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

/-! ### Pure deviations and two-player tables -/

/-- Definition 32.3 by pure deviations (MWG `isMixedNash_iff_pure_deviations`): `α*` is a mixed
strategy Nash equilibrium iff `Uᵢ(α*₋ᵢ, e(bᵢ)) ≤ Uᵢ(α*)` for every player `i` and action `bᵢ`. -/
theorem isMixedNE_iff_degenerate_deviations {ι : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (α : MixedProfile A) :
    IsMixedNE N α ↔ ∀ i b, expectedPayoff N (update α i (degenerate b)) i ≤ expectedPayoff N α i
    := by
  rw [isMixedNE_iff_isMixedNash, isMixedNash_iff_pure_deviations N (isMixedProfile_mixedVals α)]
  simp only [expectedPayoff_update, degenerate_val]
  rfl

/-- A weighted average of values at most `c` is at most `c`. -/
theorem mixed_wsum_le {Y : Type*} [Fintype Y] {w f : Y → ℝ} {c : ℝ} (hw : IsMixedStrategy w)
    (h : ∀ y, f y ≤ c) : ∑ y, w y * f y ≤ c :=
  calc ∑ y, w y * f y ≤ ∑ y, w y * c :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hw.1 y)
    _ = c := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- A weighted average of values at least `c` is at least `c`. -/
theorem le_mixed_wsum {Y : Type*} [Fintype Y] {w f : Y → ℝ} {c : ℝ} (hw : IsMixedStrategy w)
    (h : ∀ y, c ≤ f y) : c ≤ ∑ y, w y * f y :=
  calc c = ∑ y, w y * c := by rw [← Finset.sum_mul, hw.2, one_mul]
    _ ≤ ∑ y, w y * f y := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hw.1 y)

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- Expected payoffs in the two-player table `payoffTable u₁ u₂`:
`Uᵢ(α) = Σ_{a, b} α₁(a) α₂(b) uᵢ(a, b)`. -/
theorem expectedPayoff_payoffTable (u₁ u₂ : X → X → ℝ) (α : MixedProfile fun _ : Fin 2 => X) :
    expectedPayoff (payoffTable u₁ u₂) α 0 = ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b ∧
      expectedPayoff (payoffTable u₁ u₂) α 1 = ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₂ a b := by
  simp only [expectedPayoff, mixedPayoff_fin_two]
  exact ⟨rfl, rfl⟩

/-- Player 1's payoff from the pure action `a'` against `α₂`: `Σ_b α₂(b) u₁(a', b)`. -/
theorem expectedPayoff_payoffTable_dev_zero (u₁ u₂ : X → X → ℝ)
    (α : MixedProfile fun _ : Fin 2 => X) (a' : X) :
    expectedPayoff (payoffTable u₁ u₂) (update α 0 (degenerate a')) 0 =
      ∑ b, (α 1).1 b * u₁ a' b := by
  rw [(expectedPayoff_payoffTable u₁ u₂ _).1]
  simp [pureMixed, ite_mul, Finset.sum_ite_eq']

/-- Player 2's payoff from the pure action `b'` against `α₁`: `Σ_a α₁(a) u₂(a, b')`. -/
theorem expectedPayoff_payoffTable_dev_one (u₁ u₂ : X → X → ℝ)
    (α : MixedProfile fun _ : Fin 2 => X) (b' : X) :
    expectedPayoff (payoffTable u₁ u₂) (update α 1 (degenerate b')) 1 =
      ∑ a, (α 0).1 a * u₂ a b' := by
  rw [(expectedPayoff_payoffTable u₁ u₂ _).2]
  simp [pureMixed, ite_mul, Finset.sum_ite_eq']

omit [DecidableEq X] in
/-- Mixed strategy Nash equilibrium of a two-player table (Lemma 33.2 in pure-deviation form):
`(α₁, α₂)` is an equilibrium iff no pure action `a'` gives player 1 more than `U₁(α)` and no
pure action `b'` gives player 2 more than `U₂(α)`. -/
theorem isMixedNE_payoffTable_iff (u₁ u₂ : X → X → ℝ) (α : MixedProfile fun _ : Fin 2 => X) :
    IsMixedNE (payoffTable u₁ u₂) α ↔
      (∀ a', ∑ b, (α 1).1 b * u₁ a' b ≤ ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b) ∧
        ∀ b', ∑ a, (α 0).1 a * u₂ a b' ≤ ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₂ a b := by
  classical
  rw [isMixedNE_iff_degenerate_deviations, Fin.forall_fin_two]
  simp only [expectedPayoff_payoffTable_dev_zero, expectedPayoff_payoffTable_dev_one,
    (expectedPayoff_payoffTable u₁ u₂ α).1, (expectedPayoff_payoffTable u₁ u₂ α).2]

omit [DecidableEq X] in
/-- Zero-sum tables (`u₂ = -u₁`): if the mixed strategies `p*`, `q*` guarantee the value `V`
(`p*` gives player 1 at least `V` against every column, `q*` holds her to at most `V` against
every row), then every mixed strategy Nash equilibrium yields player 1 exactly `V`. -/
theorem expectedPayoff_of_isMixedNE_zeroSum (u₁ u₂ : X → X → ℝ) (hz : ∀ a b, u₂ a b = -u₁ a b)
    {V : ℝ} (ps qs : MixedStrategy X) (hps : ∀ b, V ≤ ∑ a, ps.1 a * u₁ a b)
    (hqs : ∀ a, ∑ b, qs.1 b * u₁ a b ≤ V) {α : MixedProfile fun _ : Fin 2 => X}
    (h : IsMixedNE (payoffTable u₁ u₂) α) : expectedPayoff (payoffTable u₁ u₂) α 0 = V := by
  classical
  rw [isMixedNE_payoffTable_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [(expectedPayoff_payoffTable u₁ u₂ α).1]
  simp only [hz, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h2
  have hR : ∀ (w : X → ℝ) (v : X → ℝ), ∑ a, ∑ b, w a * v b * u₁ a b =
      ∑ a, w a * ∑ b, v b * u₁ a b := fun w v => by
    simp only [Finset.mul_sum, mul_assoc]
  have hC : ∀ (w : X → ℝ) (v : X → ℝ), ∑ a, ∑ b, w a * v b * u₁ a b =
      ∑ b, v b * ∑ a, w a * u₁ a b := fun w v => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  refine le_antisymm ?_ ?_
  · calc ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b ≤ ∑ b, qs.1 b * ∑ a, (α 0).1 a * u₁ a b :=
          le_mixed_wsum qs.2 h2
      _ = ∑ a, (α 0).1 a * ∑ b, qs.1 b * u₁ a b := by rw [← hC, hR]
      _ ≤ V := mixed_wsum_le (α 0).2 hqs
  · calc V ≤ ∑ b, (α 1).1 b * ∑ a, ps.1 a * u₁ a b := le_mixed_wsum (α 1).2 hps
      _ = ∑ a, ps.1 a * ∑ b, (α 1).1 b * u₁ a b := by rw [← hC, hR]
      _ ≤ ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b := mixed_wsum_le ps.2 h1

omit [DecidableEq X] in
/-- **Proposition 22.2** (O&R, p. 22) for the mixed extension of a zero-sum table, in
guarantee form. If `p*`, `q*` guarantee the value `V`, then `(α₁, α₂)` is a mixed strategy Nash
equilibrium iff `α₁` guarantees player 1 at least `V` against every pure action of player 2 and
`α₂` holds player 1 to at most `V` against every pure action of player 1 (that is, iff `α₁` and
`α₂` are maxminimizers of the mixed extension). -/
theorem isMixedNE_payoffTable_zeroSum_iff (u₁ u₂ : X → X → ℝ) (hz : ∀ a b, u₂ a b = -u₁ a b)
    {V : ℝ} (ps qs : MixedStrategy X) (hps : ∀ b, V ≤ ∑ a, ps.1 a * u₁ a b)
    (hqs : ∀ a, ∑ b, qs.1 b * u₁ a b ≤ V) (α : MixedProfile fun _ : Fin 2 => X) :
    IsMixedNE (payoffTable u₁ u₂) α ↔
      (∀ b, V ≤ ∑ a, (α 0).1 a * u₁ a b) ∧ ∀ a, ∑ b, (α 1).1 b * u₁ a b ≤ V := by
  classical
  have hR : ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b =
      ∑ a, (α 0).1 a * ∑ b, (α 1).1 b * u₁ a b := by
    simp only [Finset.mul_sum, mul_assoc]
  have hC : ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b =
      ∑ b, (α 1).1 b * ∑ a, (α 0).1 a * u₁ a b := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  constructor
  · intro h
    have hV := expectedPayoff_of_isMixedNE_zeroSum u₁ u₂ hz ps qs hps hqs h
    rw [(expectedPayoff_payoffTable u₁ u₂ α).1] at hV
    rw [isMixedNE_payoffTable_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp only [hz, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h2
    exact ⟨fun b => hV ▸ h2 b, fun a => hV ▸ h1 a⟩
  · rintro ⟨g1, g2⟩
    have hle : ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b ≤ V := hR ▸ mixed_wsum_le (α 0).2 g2
    have hge : V ≤ ∑ a, ∑ b, (α 0).1 a * (α 1).1 b * u₁ a b := hC ▸ le_mixed_wsum (α 1).2 g1
    rw [isMixedNE_payoffTable_iff]
    simp only [hz, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
    exact ⟨fun a => (g2 a).trans hge, fun b => hle.trans (g1 b)⟩

/-! ### Mixed strategies on a two-element set -/

/-- The mixed strategy `(t, 1 - t)` on a two-element set (`t` is the probability of the first
action). -/
def mix2 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : MixedStrategy (Fin 2) :=
  ⟨![t, 1 - t], fun s => by fin_cases s <;> simp [h0, h1], by simp [Fin.sum_univ_two]⟩

@[simp] theorem mix2_apply_zero (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (mix2 t h0 h1).1 0 = t :=
  rfl

/-- A mixed strategy on a two-element set is determined by the probability of the first
action. -/
theorem mixedStrategy_fin_two_ext {σ τ : MixedStrategy (Fin 2)} (h : σ.1 0 = τ.1 0) : σ = τ := by
  have hσ := σ.2.2
  have hτ := τ.2.2
  rw [Fin.sum_univ_two] at hσ hτ
  refine Subtype.ext (funext fun s => ?_)
  fin_cases s
  · exact h
  · change σ.1 1 = τ.1 1
    linarith

/-- The probabilities of the two actions add up to one. -/
theorem mixedStrategy_fin_two_one (σ : MixedStrategy (Fin 2)) : σ.1 1 = 1 - σ.1 0 := by
  have hσ := σ.2.2
  rw [Fin.sum_univ_two] at hσ
  linarith

/-! ### Example 34.1: BoS -/

/-- The nondegenerate mixed strategy Nash equilibrium `((2/3, 1/3), (1/3, 2/3))` of BoS. -/
noncomputable def bosMixedNE : MixedProfile fun _ : Fin 2 => Fin 2 :=
  prof2 (B := fun _ => MixedStrategy (Fin 2)) (mix2 (2 / 3) (by norm_num) (by norm_num))
    (mix2 (1 / 3) (by norm_num) (by norm_num))

/-- **Example 34.1** (O&R, pp. 34-35), numerical form. With `α₁(B)` and `α₂(B)` the
probabilities of Bach, `(α₁, α₂)` is a mixed strategy Nash equilibrium of BoS iff
`(α₁(B), α₂(B))` is `(1, 1)`, `(0, 0)` or `(2/3, 1/3)`. -/
theorem example_34_1_iff (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsMixedNE bosPayoff α ↔ ((α 0).1 0 = 1 ∧ (α 1).1 0 = 1) ∨ ((α 0).1 0 = 0 ∧ (α 1).1 0 = 0) ∨
      ((α 0).1 0 = 2 / 3 ∧ (α 1).1 0 = 1 / 3) := by
  have hx1 := mixedStrategy_fin_two_one (α 0)
  have hy1 := mixedStrategy_fin_two_one (α 1)
  have hx0 := (α 0).2.1 0
  have hx0' := (α 0).2.1 1
  have hy0 := (α 1).2.1 0
  have hy0' := (α 1).2.1 1
  rw [bosPayoff, isMixedNE_payoffTable_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, bosU₁, bosU₂]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
    mul_zero, add_zero, zero_add]
  rw [hx1, hy1]
  rw [hx1] at hx0'
  rw [hy1] at hy0'
  generalize (α 0).1 0 = p at *
  generalize (α 1).1 0 = q at *
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rcases hx0.eq_or_lt with hp | hp
    · subst hp
      exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
    rcases (show p ≤ 1 by linarith).eq_or_lt with hp' | hp'
    · subst hp'
      exact Or.inl ⟨rfl, by linarith⟩
    have ha : (1 - p) * 0 ≤ (1 - p) * (1 - 3 * q) := by nlinarith
    have hb : p * 0 ≤ p * (3 * q - 1) := by nlinarith
    have ha' := le_of_mul_le_mul_left ha (by linarith)
    have hb' := le_of_mul_le_mul_left hb hp
    have hq : q = 1 / 3 := by linarith
    subst hq
    exact Or.inr (Or.inr ⟨by linarith, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Two mixed profiles of a game with two actions per player are equal iff the probabilities of
the first actions agree. -/
theorem mixedProfile_fin_two_eq_iff {α β : MixedProfile fun _ : Fin 2 => Fin 2} :
    α = β ↔ (α 0).1 0 = (β 0).1 0 ∧ (α 1).1 0 = (β 1).1 0 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ => funext fun i => ?_⟩
  fin_cases i
  · exact mixedStrategy_fin_two_ext h0
  · exact mixedStrategy_fin_two_ext h1

/-- **Example 34.1** (O&R, pp. 34-35). The mixed strategy Nash equilibria of BoS are exactly the
two pure equilibria `(e(B), e(B))` and `(e(S), e(S))` and the profile
`((2/3, 1/3), (1/3, 2/3))`. -/
theorem example_34_1 :
    {α | IsMixedNE bosPayoff α} =
      {fun _ => degenerate BoS.bach, fun _ => degenerate BoS.stravinsky, bosMixedNE} := by
  ext α
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, example_34_1_iff,
    mixedProfile_fin_two_eq_iff]
  simp [bosMixedNE, degenerate, pureMixed]

/-- **Example 34.1** (O&R, p. 34): "the only nondegenerate mixed strategy Nash equilibrium of the
game is `((2/3, 1/3), (1/3, 2/3))`": if `0 < α₁(B) < 1` in an equilibrium, it is that one. -/
theorem example_34_1_nondegenerate {α : MixedProfile fun _ : Fin 2 => Fin 2}
    (h : IsMixedNE bosPayoff α) (h0 : 0 < (α 0).1 0) (h1 : (α 0).1 0 < 1) : α = bosMixedNE := by
  rw [mixedProfile_fin_two_eq_iff]
  rcases (example_34_1_iff α).mp h with ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, hb⟩
  · exact absurd ha h1.ne
  · exact absurd ha h0.ne'
  · exact ⟨ha, hb⟩

/-- Expected payoffs in BoS in terms of `p = α₁(B)` and `q = α₂(B)`:
`U₁ = 2pq + (1 - p)(1 - q)` and `U₂ = pq + 2(1 - p)(1 - q)`. -/
theorem bos_expectedPayoff (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    expectedPayoff bosPayoff α 0 =
        2 * (α 0).1 0 * (α 1).1 0 + (1 - (α 0).1 0) * (1 - (α 1).1 0) ∧
      expectedPayoff bosPayoff α 1 =
        (α 0).1 0 * (α 1).1 0 + 2 * (1 - (α 0).1 0) * (1 - (α 1).1 0) := by
  rw [bosPayoff, (expectedPayoff_payoffTable _ _ α).1, (expectedPayoff_payoffTable _ _ α).2]
  simp only [Fin.sum_univ_two, bosU₁, bosU₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [mixedStrategy_fin_two_one (α 0), mixedStrategy_fin_two_one (α 1)]
  constructor <;> ring

/-- **Example 34.1** (O&R, p. 34), payoffs (used in Example 46.1, p. 46): the payoff profiles of
the mixed strategy Nash equilibria of BoS are exactly `(2, 1)`, `(1, 2)` and `(2/3, 2/3)`. -/
theorem bos_mixedNE_payoffs :
    {v : Fin 2 → ℝ | ∃ α, IsMixedNE bosPayoff α ∧ (fun i => expectedPayoff bosPayoff α i) = v} =
      {![2, 1], ![1, 2], ![2 / 3, 2 / 3]} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    have he := bos_expectedPayoff α
    rcases (example_34_1_iff α).mp hα with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb]
    · right; left
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb]
    · right; right
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb] <;> norm_num
  · rintro (rfl | rfl | rfl)
    · refine ⟨fun _ => degenerate BoS.bach,
        (example_34_1_iff _).mpr (by simp [degenerate, pureMixed]), ?_⟩
      funext i
      fin_cases i <;> simp [bos_expectedPayoff, degenerate, pureMixed]
    · refine ⟨fun _ => degenerate BoS.stravinsky,
        (example_34_1_iff _).mpr (by simp [degenerate, pureMixed]), ?_⟩
      funext i
      fin_cases i <;> simp [bos_expectedPayoff, degenerate, pureMixed]
    · refine ⟨bosMixedNE, (example_34_1_iff _).mpr (by simp [bosMixedNE]), ?_⟩
      funext i
      fin_cases i <;> simp [bos_expectedPayoff, bosMixedNE] <;> norm_num

/-- **Claim** (O&R, §3.1.2, pp. 34-35, Figure 35.1). Player 1's best response correspondence in
the mixed extension of BoS: if `α₂(B) < 1/3` her unique best response has `α₁(B) = 0`; if
`α₂(B) > 1/3` her unique best response has `α₁(B) = 1`; if `α₂(B) = 1/3` all of her mixed
strategies are best responses. -/
theorem claim_3_1_l (α : MixedProfile fun _ : Fin 2 => Fin 2) (β : MixedStrategy (Fin 2)) :
    ((α 1).1 0 < 1 / 3 →
        (β ∈ (mixedExtGame bosPayoff).bestResponse 0 (others α 0) ↔ β.1 0 = 0)) ∧
      (1 / 3 < (α 1).1 0 →
        (β ∈ (mixedExtGame bosPayoff).bestResponse 0 (others α 0) ↔ β.1 0 = 1)) ∧
      ((α 1).1 0 = 1 / 3 → β ∈ (mixedExtGame bosPayoff).bestResponse 0 (others α 0)) := by
  have key : ∀ γ : MixedStrategy (Fin 2), expectedPayoff bosPayoff (update α 0 γ) 0 =
      (1 - (α 1).1 0) + γ.1 0 * (3 * (α 1).1 0 - 1) := fun γ => by
    rw [(bos_expectedPayoff _).1]
    simp only [update_self, ne_eq, one_ne_zero, not_false_eq_true, update_of_ne]
    ring
  have hβ0 := β.2.1 0
  have hβ1 : β.1 0 ≤ 1 := by linarith [β.2.1 1, mixedStrategy_fin_two_one β]
  have hd0 : (degenerate (1 : Fin 2)).1 0 = 0 := by simp [pureMixed]
  have hd1 : (degenerate (0 : Fin 2)).1 0 = 1 := by simp [pureMixed]
  simp only [mem_bestResponse_mixedExtGame_iff, key]
  refine ⟨fun hq => ⟨fun h => ?_, fun h γ => ?_⟩, fun hq => ⟨fun h => ?_, fun h γ => ?_⟩,
    fun hq γ => ?_⟩
  · have := h (degenerate 1)
    rw [hd0] at this
    nlinarith
  · rw [h]
    nlinarith [γ.2.1 0]
  · have := h (degenerate 0)
    rw [hd1] at this
    nlinarith
  · rw [h]
    have : γ.1 0 ≤ 1 := by linarith [γ.2.1 1, mixedStrategy_fin_two_one γ]
    nlinarith
  · rw [hq]
    ring_nf
    exact le_rfl

/-- **Claim** (O&R, §3.1.2, p. 35, Figure 35.1). Player 2's best response correspondence in the
mixed extension of BoS: if `α₁(B) < 2/3` her unique best response has `α₂(B) = 0`; if
`α₁(B) > 2/3` her unique best response has `α₂(B) = 1`; if `α₁(B) = 2/3` all of her mixed
strategies are best responses. -/
theorem claim_3_1_l_two (α : MixedProfile fun _ : Fin 2 => Fin 2) (β : MixedStrategy (Fin 2)) :
    ((α 0).1 0 < 2 / 3 →
        (β ∈ (mixedExtGame bosPayoff).bestResponse 1 (others α 1) ↔ β.1 0 = 0)) ∧
      (2 / 3 < (α 0).1 0 →
        (β ∈ (mixedExtGame bosPayoff).bestResponse 1 (others α 1) ↔ β.1 0 = 1)) ∧
      ((α 0).1 0 = 2 / 3 → β ∈ (mixedExtGame bosPayoff).bestResponse 1 (others α 1)) := by
  have key : ∀ γ : MixedStrategy (Fin 2), expectedPayoff bosPayoff (update α 1 γ) 1 =
      2 * (1 - (α 0).1 0) + γ.1 0 * (3 * (α 0).1 0 - 2) := fun γ => by
    rw [(bos_expectedPayoff _).2]
    simp only [update_self, ne_eq, zero_ne_one, not_false_eq_true, update_of_ne]
    ring
  have hβ0 := β.2.1 0
  have hβ1 : β.1 0 ≤ 1 := by linarith [β.2.1 1, mixedStrategy_fin_two_one β]
  have hd0 : (degenerate (1 : Fin 2)).1 0 = 0 := by simp [pureMixed]
  have hd1 : (degenerate (0 : Fin 2)).1 0 = 1 := by simp [pureMixed]
  simp only [mem_bestResponse_mixedExtGame_iff, key]
  refine ⟨fun hq => ⟨fun h => ?_, fun h γ => ?_⟩, fun hq => ⟨fun h => ?_, fun h γ => ?_⟩,
    fun hq γ => ?_⟩
  · have := h (degenerate 1)
    rw [hd0] at this
    nlinarith
  · rw [h]
    nlinarith [γ.2.1 0]
  · have := h (degenerate 0)
    rw [hd1] at this
    nlinarith
  · rw [h]
    have : γ.1 0 ≤ 1 := by linarith [γ.2.1 1, mixedStrategy_fin_two_one γ]
    nlinarith
  · rw [hq]
    ring_nf
    exact le_rfl

/-! ### Claims of p. 36: strictly competitive mixed extensions -/

/-- In the mixed extension of a finite two-player game, every security level
`min_y U₁(x, y)` is attained (at a pure strategy of player 2). -/
theorem mixedExt_min_attained₁ {T : Fin 2 → Type*} [∀ i, Fintype (T i)] [Nonempty (T 1)]
    (N : NormalForm (Fin 2) T) (k : Fin 2) (x : Δ₁ T) :
    ∃ y₀ : Δ₂ T, ∀ y : Δ₂ T, pay2 N k x y₀ ≤ pay2 N k x y := by
  classical
  have hsum : ∀ y : Δ₂ T, pay2 N k x y =
      ∑ b, y.1 b * N.mixedPayoff (mprof x.1 (pureMixed b)) k := fun y => by
    have := mixedPayoff_update_eq_sum_pure N (mprof x.1 y.1) 1 y.1 k
    simp only [update_mprof_one] at this
    exact this
  obtain ⟨b₀, hb₀⟩ := Finite.exists_min fun b => N.mixedPayoff (mprof x.1 (pureMixed b)) k
  refine ⟨⟨pureMixed b₀, isMixedStrategy_pureMixed b₀⟩, fun y => ?_⟩
  rw [hsum y]
  exact le_mixed_wsum y.2 hb₀

/-- In the mixed extension of a finite two-player game, every level `min_x U₂(x, y)` is
attained (at a pure strategy of player 1). -/
theorem mixedExt_min_attained₂ {T : Fin 2 → Type*} [∀ i, Fintype (T i)] [Nonempty (T 0)]
    (N : NormalForm (Fin 2) T) (k : Fin 2) (y : Δ₂ T) :
    ∃ x₀ : Δ₁ T, ∀ x : Δ₁ T, pay2 N k x₀ y ≤ pay2 N k x y := by
  classical
  have hsum : ∀ x : Δ₁ T, pay2 N k x y =
      ∑ a, x.1 a * N.mixedPayoff (mprof (pureMixed a) y.1) k := fun x => by
    have := mixedPayoff_update_eq_sum_pure N (mprof x.1 y.1) 0 x.1 k
    simp only [update_mprof_zero] at this
    exact this
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min fun a => N.mixedPayoff (mprof (pureMixed a) y.1) k
  refine ⟨⟨pureMixed a₀, isMixedStrategy_pureMixed a₀⟩, fun x => ?_⟩
  rw [hsum x]
  exact le_mixed_wsum x.2 ha₀

/-- **Claim** (O&R, §3.1.2, p. 36). Proposition 22.2 can be used to find the mixed strategy Nash
equilibria of games whose mixed extensions are strictly competitive: if the mixed extension of a
finite two-player game is strictly competitive (Definition 21.1) and has a Nash equilibrium,
its Nash equilibria are exactly the pairs of maxminimizers (for the expected payoffs
`U₁`, `U₂`). -/
theorem claim_3_1_m {T : Fin 2 → Type*} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
    (N : NormalForm (Fin 2) T)
    (hsc : (StrategicGame.ofPayoff (mixedExt N)).IsStrictlyCompetitive) {xs : Δ₁ T} {ys : Δ₂ T}
    (hne : (StrategicGame.ofPayoff (mixedExt N)).IsNashEquilibrium
      (prof2 (B := ![Δ₁ T, Δ₂ T]) xs ys)) (x : Δ₁ T) (y : Δ₂ T) :
    (StrategicGame.ofPayoff (mixedExt N)).IsNashEquilibrium (prof2 (B := ![Δ₁ T, Δ₂ T]) x y) ↔
      IsMaxminimizer₁ (mixedExt N) x ∧ IsMaxminimizer₂ (mixedExt N) y := by
  classical
  have hv := StrategicGame.ofPayoff_isPayoffRep (mixedExt N)
  obtain ⟨e1, e2, e3⟩ := claim_2_5_e_wlog hsc hv
    (fun x => mixedExt_min_attained₁ N 0 x) (fun y => mixedExt_min_attained₂ N 1 y)
  have hz := isZeroSum2_zeroSumOf ((mixedExt N).payoff 0)
  have hne' := (e3 _).mp hne
  rw [e3, e1 x, e2 y]
  constructor
  · exact fun h => proposition_22_2_a hz h
  · rintro ⟨hx, hy⟩
    have hb := proposition_22_2_b hz hne'
    exact proposition_22_2_c hz (hb.2.2.2.2.1.trans hb.2.2.2.2.2.symm) hx hy

/-- **Claim** (O&R, §3.1.2, p. 36), the zero-sum instance of `claim_3_1_m`: the mixed extension
of a finite zero-sum two-player game with nonempty action sets is strictly competitive and has
a Nash equilibrium, so its mixed strategy Nash equilibria are exactly the pairs of
maxminimizers of the mixed extension. -/
theorem claim_3_1_m_zeroSum {T : Fin 2 → Type*} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
    (N : NormalForm (Fin 2) T) (hz : IsZeroSum2 N) :
    (StrategicGame.ofPayoff (mixedExt N)).IsStrictlyCompetitive ∧
      (∃ xs ys, (StrategicGame.ofPayoff (mixedExt N)).IsNashEquilibrium
        (prof2 (B := ![Δ₁ T, Δ₂ T]) xs ys)) ∧
      ∀ (x : Δ₁ T) (y : Δ₂ T), IsMixedNE N (prof2 (B := fun i => MixedStrategy (T i)) x y) ↔
        IsMaxminimizer₁ (mixedExt N) x ∧ IsMaxminimizer₂ (mixedExt N) y := by
  classical
  have hsc : (StrategicGame.ofPayoff (mixedExt N)).IsStrictlyCompetitive :=
    StrategicGame.isStrictlyCompetitive_of_isPayoffRep
      (StrategicGame.ofPayoff_isPayoffRep (mixedExt N)) (isZeroSum2_mixedExt hz)
  obtain ⟨σ, hσ⟩ := proposition_8_D_2 N
  have hσe : σ = mprof (σ 0) (σ 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hσe] at hσ
  have hne := (isMixedNash_iff_mixedExt N ⟨σ 0, hσ.1 0⟩ ⟨σ 1, hσ.1 1⟩).mp hσ
  refine ⟨hsc, ⟨_, _, hne⟩, fun x y => ?_⟩
  rw [isMixedNE_prof2_iff_mixedExt]
  exact claim_3_1_m N hsc hne x y

/-- Player 1's payoffs in the game of claim 3.1 (n): `u₁(a₁) = 2`, `u₁(a₂) = 3/2`, `u₁(a₃) = 0`
for the three outcomes chosen by player 1 (player 2's choice is irrelevant). -/
noncomputable def scMixU₁ : Fin 3 → Fin 3 → ℝ := fun a _ => ![2, 3 / 2, 0] a

/-- Player 2's payoffs in the game of claim 3.1 (n): `u₂(a₁) = 0`, `u₂(a₂) = 3/2`,
`u₂(a₃) = 2`. -/
noncomputable def scMixU₂ : Fin 3 → Fin 3 → ℝ := fun a _ => ![0, 3 / 2, 2] a

/-- The game of claim 3.1 (n): three outcomes `a₁ ≻₁ a₂ ≻₁ a₃`, `a₃ ≻₂ a₂ ≻₂ a₁`. -/
noncomputable def scMixPayoff : NormalForm (Fin 2) fun _ => Fin 3 := payoffTable scMixU₁ scMixU₂

/-- The lottery `½ a₁ + ½ a₃` as a mixed strategy of player 1. -/
noncomputable def halfOneThree : MixedStrategy (Fin 3) :=
  ⟨![1 / 2, 0, 1 / 2], fun s => by fin_cases s <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- **Claim** (O&R, §3.1.2, p. 36). A strictly competitive game need not have a strictly
competitive mixed extension: with three outcomes, `a₁ ≻₁ a₂ ≻₁ a₃` and `a₃ ≻₂ a₂ ≻₂ a₁` (so the
game is strictly competitive), both players may strictly prefer `a₂` to the lottery
`½ a₁ + ½ a₃` (vNM payoffs `(2, 3/2, 0)` and `(0, 3/2, 2)`), so the mixed extension is not
strictly competitive. -/
theorem claim_3_1_n :
    (StrategicGame.ofPayoff scMixPayoff).IsStrictlyCompetitive ∧
      (∀ i, expectedPayoff scMixPayoff (prof2 (B := fun _ => MixedStrategy (Fin 3))
          halfOneThree (degenerate 0)) i <
        expectedPayoff scMixPayoff (fun _ => degenerate 1) i) ∧
      ¬(mixedExtGame scMixPayoff).IsStrictlyCompetitive := by
  have hL : ∀ i, expectedPayoff scMixPayoff (prof2 (B := fun _ => MixedStrategy (Fin 3))
      halfOneThree (degenerate 0)) i = 1 := by
    intro i
    fin_cases i
    · simp [scMixPayoff, expectedPayoff_payoffTable, Fin.sum_univ_three, scMixU₁, halfOneThree,
        degenerate, pureMixed]
    · simp [scMixPayoff, expectedPayoff_payoffTable, Fin.sum_univ_three, scMixU₂, halfOneThree,
        degenerate, pureMixed]
  have hD : ∀ i, expectedPayoff scMixPayoff (fun _ => degenerate 1) i = 3 / 2 := by
    intro i
    fin_cases i
    · simp [scMixPayoff, expectedPayoff_payoffTable, scMixU₁, degenerate, pureMixed]
    · simp [scMixPayoff, expectedPayoff_payoffTable, scMixU₂, degenerate, pureMixed]
  have hlt : ∀ i, expectedPayoff scMixPayoff (prof2 (B := fun _ => MixedStrategy (Fin 3))
      halfOneThree (degenerate 0)) i < expectedPayoff scMixPayoff (fun _ => degenerate 1) i :=
    fun i => by rw [hL, hD]; norm_num
  refine ⟨fun a b => ?_, hlt, fun h => ?_⟩
  · change scMixU₁ (b 0) (b 1) ≤ scMixU₁ (a 0) (a 1) ↔ scMixU₂ (a 0) (a 1) ≤ scMixU₂ (b 0) (b 1)
    simp only [scMixU₁, scMixU₂]
    generalize a 0 = x
    generalize b 0 = y
    fin_cases x <;> fin_cases y <;> norm_num
  · have h0 := (h (fun _ => degenerate 1) (prof2 (B := fun _ => MixedStrategy (Fin 3))
      halfOneThree (degenerate 0))).mp (hlt 0).le
    exact absurd h0 (not_le.mpr (hlt 1))

/-! ### Exercise 36.1: Guessing right -/

/-- Player 1's payoff in Guessing right: `1` (paid by player 2) if both choose the same number
in `{1, …, K}` (here `Fin K`), `0` otherwise. -/
def guessU (K : ℕ) : Fin K → Fin K → ℝ := fun a b => if a = b then 1 else 0

/-- **Exercise 36.1** (O&R, p. 36), the game: `A₁ = A₂ = {1, …, K}`, `u₁(a) = 1` if `a₁ = a₂`
and `0` otherwise, `u₂ = -u₁`. -/
def guessingRight (K : ℕ) : NormalForm (Fin 2) fun _ => Fin K :=
  payoffTable (guessU K) fun a b => -guessU K a b

/-- The uniform mixed strategy on `{1, …, K}`. -/
noncomputable def uniformGuess (K : ℕ) [NeZero K] : MixedStrategy (Fin K) :=
  ⟨uniformMixed (Fin K), isMixedStrategy_uniformMixed (Fin K)⟩

/-- Under the uniform strategy each number has probability `1/K`. -/
theorem uniformGuess_apply (K : ℕ) [NeZero K] (a : Fin K) : (uniformGuess K).1 a = 1 / K := by
  simp [uniformGuess, uniformMixed]

/-- **Exercise 36.1** (O&R, p. 36). Guessing right is strictly competitive (it is zero-sum). -/
theorem exercise_36_1_strictlyCompetitive (K : ℕ) :
    (StrategicGame.ofPayoff (guessingRight K)).IsStrictlyCompetitive :=
  StrategicGame.isStrictlyCompetitive_of_isPayoffRep
    (StrategicGame.ofPayoff_isPayoffRep (guessingRight K)) fun a => by
      simp [guessingRight, payoffTable]

/-- The uniform strategies guarantee the value `1/K` in Guessing right. -/
theorem guessingRight_guarantee (K : ℕ) [NeZero K] :
    (∀ b, 1 / (K : ℝ) ≤ ∑ a, (uniformGuess K).1 a * guessU K a b) ∧
      ∀ a, ∑ b, (uniformGuess K).1 b * guessU K a b ≤ 1 / (K : ℝ) := by
  refine ⟨fun b => ?_, fun a => ?_⟩ <;>
    simp [uniformGuess_apply, guessU, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **Exercise 36.1** (O&R, p. 36). Guessing right with `K ≥ 1` numbers has a unique mixed
strategy Nash equilibrium: each player chooses every number with probability `1/K`. -/
theorem exercise_36_1 (K : ℕ) [NeZero K] (α : MixedProfile fun _ : Fin 2 => Fin K) :
    IsMixedNE (guessingRight K) α ↔ ∀ i a, (α i).1 a = 1 / K := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  obtain ⟨hps, hqs⟩ := guessingRight_guarantee K
  rw [guessingRight, isMixedNE_payoffTable_zeroSum_iff _ _ (fun _ _ => rfl) _ _ hps hqs,
    Fin.forall_fin_two]
  simp only [guessU, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hsumK : ∑ _a : Fin K, (1 / (K : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ]
  constructor
  · rintro ⟨g1, g2⟩
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have hs := (α 0).2.2
      rw [← hsumK] at hs
      exact ((Finset.sum_eq_sum_iff_of_le fun b _ => g1 b).mp hs.symm a
        (Finset.mem_univ a)).symm
    · have hs := (α 1).2.2
      rw [← hsumK] at hs
      exact (Finset.sum_eq_sum_iff_of_le fun b _ => g2 b).mp hs a (Finset.mem_univ a)
  · rintro ⟨g1, g2⟩
    exact ⟨fun b => (g1 b).ge, fun a => (g2 a).le⟩

/-- **Exercise 36.1** (O&R, p. 36). In every mixed strategy Nash equilibrium of Guessing right
player 1's expected payoff (the value of the game) is `1/K`. -/
theorem exercise_36_1_value (K : ℕ) [NeZero K] {α : MixedProfile fun _ : Fin 2 => Fin K}
    (h : IsMixedNE (guessingRight K) α) : expectedPayoff (guessingRight K) α 0 = 1 / K := by
  obtain ⟨hps, hqs⟩ := guessingRight_guarantee K
  exact expectedPayoff_of_isMixedNE_zeroSum _ _ (fun _ _ => rfl) _ _ hps hqs h

/-! ### Matching Pennies (§3.2.1, p. 38) -/

/-- Player 1's expected payoff in Matching Pennies, `(2x - 1)(2y - 1)` with `x`, `y` the
probabilities of Head. -/
theorem matchingPennies_pay2 (x : Δ₁ fun _ : Fin 2 => Fin 2) (y : Δ₂ fun _ : Fin 2 => Fin 2) :
    pay2 matchingPenniesPayoff 0 x y = (2 * x.1 0 - 1) * (2 * y.1 0 - 1) := by
  have hx := mixedStrategy_fin_two_one ⟨x.1, x.2⟩
  have hy := mixedStrategy_fin_two_one ⟨y.1, y.2⟩
  simp only at hx hy
  simp only [pay2, mixedPayoff_fin_two, Fin.sum_univ_two]
  change x.1 0 * y.1 0 * matchingPenniesU₁ 0 0 + x.1 0 * y.1 1 * matchingPenniesU₁ 0 1 +
    (x.1 1 * y.1 0 * matchingPenniesU₁ 1 0 + x.1 1 * y.1 1 * matchingPenniesU₁ 1 1) = _
  simp only [matchingPenniesU₁, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hx, hy]
  ring

/-- **Claim** (O&R, §3.2.1, p. 38, mjo). In a strictly competitive game an equilibrium mixed
strategy may strictly maximize the payoff a player can guarantee, as in Matching Pennies: the
unique mixed strategy Nash equilibrium is `((1/2, 1/2), (1/2, 1/2))`; in the mixed extension the
security level of player 1's mixed strategy `x` is `-|2x(H) - 1|`, so `(1/2, 1/2)` (security
level `0`) is the unique maxminimizer and every other mixed strategy guarantees strictly less. -/
theorem claim_3_2_b :
    (∀ α : MixedProfile fun _ : Fin 2 => Fin 2,
      IsMixedNE matchingPenniesPayoff α ↔ (α 0).1 0 = 1 / 2 ∧ (α 1).1 0 = 1 / 2) ∧
    (∀ x : Δ₁ fun _ : Fin 2 => Fin 2, securityLevel₁ (mixedExt matchingPenniesPayoff) x =
      ((-|2 * x.1 0 - 1| : ℝ) : EReal)) ∧
    (∀ x : Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt matchingPenniesPayoff) x ↔ x.1 0 = 1 / 2) ∧
    ∀ x x' : Δ₁ fun _ : Fin 2 => Fin 2, x'.1 0 = 1 / 2 → x.1 0 ≠ 1 / 2 →
      securityLevel₁ (mixedExt matchingPenniesPayoff) x <
        securityLevel₁ (mixedExt matchingPenniesPayoff) x' := by
  -- the security levels
  have hsec : ∀ x : Δ₁ fun _ : Fin 2 => Fin 2, securityLevel₁ (mixedExt matchingPenniesPayoff) x =
      ((-|2 * x.1 0 - 1| : ℝ) : EReal) := by
    intro x
    refine eInf_eq_of_isLeast ⟨?_, ?_⟩
    · rcases le_or_gt (1 / 2) (x.1 0) with hx | hx
      · refine ⟨⟨(mix2 0 le_rfl zero_le_one).1, (mix2 0 le_rfl zero_le_one).2⟩, ?_⟩
        simp only [game2_payoff_zero, mixedExt]
        rw [matchingPennies_pay2, abs_of_nonneg (by linarith)]
        simp only [mix2_apply_zero]
        ring
      · refine ⟨⟨(mix2 1 zero_le_one le_rfl).1, (mix2 1 zero_le_one le_rfl).2⟩, ?_⟩
        simp only [game2_payoff_zero, mixedExt]
        rw [matchingPennies_pay2, abs_of_neg (by linarith)]
        simp only [mix2_apply_zero]
        ring
    · rintro _ ⟨y, rfl⟩
      change -|2 * x.1 0 - 1| ≤ pay2 matchingPenniesPayoff 0 x y
      rw [matchingPennies_pay2 x y]
      have hy0 := y.2.1 0
      have hy1 : y.1 0 ≤ 1 := by linarith [y.2.1 1, mixedStrategy_fin_two_one ⟨y.1, y.2⟩]
      rcases le_or_gt 0 (2 * x.1 0 - 1) with hx | hx
      · rw [abs_of_nonneg hx]
        nlinarith
      · rw [abs_of_neg hx]
        nlinarith
  have hmax : ∀ x : Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt matchingPenniesPayoff) x ↔ x.1 0 = 1 / 2 := by
    intro x
    have hhalf := (mix2 (1 / 2) (by norm_num) (by norm_num)).2
    constructor
    · intro h
      have := h ⟨_, hhalf⟩
      rw [hsec, hsec, EReal.coe_le_coe_iff] at this
      have h0 : (⟨_, hhalf⟩ : Δ₁ fun _ : Fin 2 => Fin 2).1 0 = 1 / 2 := rfl
      have h4 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
      rw [h0, h4, abs_zero, neg_zero] at this
      have := abs_nonneg (2 * x.1 0 - 1)
      have h2 : |2 * x.1 0 - 1| = 0 := by linarith
      rw [abs_eq_zero] at h2
      linarith
    · intro h x'
      rw [hsec x', hsec x, EReal.coe_le_coe_iff, h]
      norm_num
  refine ⟨fun α => ?_, hsec, hmax, fun x x' hx' hx => ?_⟩
  · have hhalf : ∀ b, (0 : ℝ) ≤ ∑ a, (mix2 (1 / 2) (by norm_num) (by norm_num)).1 a *
        matchingPenniesU₁ a b := fun b => by
      fin_cases b <;> simp [Fin.sum_univ_two, mix2, matchingPenniesU₁] <;> norm_num
    have hhalf' : ∀ a, ∑ b, (mix2 (1 / 2) (by norm_num) (by norm_num)).1 b *
        matchingPenniesU₁ a b ≤ 0 := fun a => by
      fin_cases a <;> simp [Fin.sum_univ_two, mix2, matchingPenniesU₁] <;> norm_num
    rw [matchingPenniesPayoff, isMixedNE_payoffTable_zeroSum_iff _ _
      (fun a b => by fin_cases a <;> fin_cases b <;> simp [matchingPenniesU₁, matchingPenniesU₂])
      _ _ hhalf hhalf']
    simp only [Fin.forall_fin_two, Fin.sum_univ_two, matchingPenniesU₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mixedStrategy_fin_two_one (α 0), mixedStrategy_fin_two_one (α 1)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      norm_num
  · rw [hsec, hsec, EReal.coe_lt_coe_iff, hx']
    norm_num
    exact fun h => hx (by linarith)

/-! ### Predictive content of the beliefs interpretation (§3.2.5, p. 44) -/

/-- The game in which every payoff is `0`. -/
def zeroTable : NormalForm (Fin 2) fun _ => Fin 2 := payoffTable (fun _ _ => 0) fun _ _ => 0

/-- **Claim** (O&R, §3.2.5, p. 44). Under the beliefs interpretation the predictive content of an
equilibrium is small: the best responses to the equilibrium beliefs include every action in the
support of a player's equilibrium strategy (`lemma_33_2`) and may include actions outside it.
In the game with all payoffs `0`, `(e(a₁), e(a₂))` is a mixed strategy Nash equilibrium and
player 1's action `b₁ ∉ supp e(a₁)` is a best response. -/
theorem claim_3_2_j :
    IsMixedNE zeroTable (fun _ => degenerate 0) ∧
      (1 : Fin 2) ∉ mixedSupport ((fun _ : Fin 2 => degenerate (0 : Fin 2)) 0).1 ∧
      degenerate 1 ∈ (mixedExtGame zeroTable).bestResponse 0 (others (fun _ => degenerate 0) 0)
      := by
  refine ⟨?_, by simp [pureMixed], ?_⟩
  · rw [zeroTable, isMixedNE_payoffTable_iff]
    simp
  · rw [mem_bestResponse_mixedExtGame_iff]
    intro γ
    simp [zeroTable, expectedPayoff_payoffTable]

/-! ### Exercise 36.3: a minimax theorem for `x·y` -/

/-- **Exercise 36.3** (O&R, p. 36), with nonempty sets (the book omits nonemptiness, see
`exercise_36_3_printed_false`). For nonempty compact convex subsets `X` and `Y` of `ℝᵏ` there
exist `x* ∈ X` and `y* ∈ Y` with `x*·y ≤ x*·y* ≤ x·y*` for all `x ∈ X` and `y ∈ Y`. Proof by the
book's first route: the strategic game in which player 1 chooses `x ∈ X` with payoff `-x·y` and
player 2 chooses `y ∈ Y` with payoff `x·y` satisfies the hypotheses of Proposition 20.3 (each
payoff is continuous and linear, hence quasi-concave, in the player's own action; MWG
Proposition 8.D.3 form), and a Nash equilibrium `(x*, y*)` is the required pair. -/
theorem exercise_36_3 {k : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin k))} (hXne : X.Nonempty)
    (hYne : Y.Nonempty) (hXc : IsCompact X) (hYc : IsCompact Y) (hXv : Convex ℝ X)
    (hYv : Convex ℝ Y) :
    ∃ xs ∈ X, ∃ ys ∈ Y, ∀ x ∈ X, ∀ y ∈ Y,
      inner ℝ xs y ≤ inner ℝ xs ys ∧ inner ℝ xs ys ≤ inner ℝ x ys := by
  let u : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin k)) → ℝ :=
    ![fun s => -inner ℝ (s 0) (s 1), fun s => inner ℝ (s 0) (s 1)]
  have hcont : Continuous fun s : Fin 2 → EuclideanSpace ℝ (Fin k) => inner ℝ (s 0) (s 1) :=
    (continuous_apply 0).inner (continuous_apply 1)
  obtain ⟨s, hs, hne⟩ := nash_exists_of_quasiconcave (u := u) (S := ![X, Y])
    (Fin.forall_fin_two.mpr ⟨hXne, hYne⟩) (Fin.forall_fin_two.mpr ⟨hXc, hYc⟩)
    (Fin.forall_fin_two.mpr ⟨hXv, hYv⟩)
    (Fin.forall_fin_two.mpr ⟨hcont.neg.continuousOn, hcont.continuousOn⟩)
    (Fin.forall_fin_two.mpr ⟨fun s _ => ConcaveOn.quasiconcaveOn ⟨hXv, fun x _ y _ a b _ _ _ =>
      le_of_eq (by simp [u, inner_add_left, real_inner_smul_left]; ring)⟩,
      fun s _ => ConcaveOn.quasiconcaveOn ⟨hYv, fun x _ y _ a b _ _ _ =>
      le_of_eq (by simp [u, inner_add_right, real_inner_smul_right])⟩⟩)
  refine ⟨s 0, hs 0 (Set.mem_univ _), s 1, hs 1 (Set.mem_univ _), fun x hx y hy => ⟨?_, ?_⟩⟩
  · have := hne 1 y hy
    simpa [u] using this
  · have := hne 0 x hx
    simpa [u] using this

/-- **Exercise 36.3 as printed is false** (O&R, p. 36): without nonemptiness the conclusion
fails, since the empty set is compact and convex. -/
theorem exercise_36_3_printed_false :
    ¬∀ X Y : Set (EuclideanSpace ℝ (Fin 1)), IsCompact X → IsCompact Y → Convex ℝ X →
      Convex ℝ Y → ∃ xs ∈ X, ∃ ys ∈ Y, ∀ x ∈ X, ∀ y ∈ Y,
        inner ℝ xs y ≤ inner ℝ xs ys ∧ inner ℝ xs ys ≤ inner ℝ x ys := by
  intro h
  obtain ⟨xs, hxs, -⟩ := h ∅ ∅ isCompact_empty isCompact_empty convex_empty convex_empty
  exact hxs

end OR.MixedCorrelatedEvolutionary
