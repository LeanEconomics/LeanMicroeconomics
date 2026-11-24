/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.NonlinearTwoType

/-!
# Commodity bundling

Tirole, §3.5.2 (pp. 159-160), with Exercises 3.8-3.10 and the Answers and Hints to Exercises
3.8 and 3.10 (pp. 165-166).

**Two-good basket model.** A consumer ends up with a basket `x : Bool × Bool` (good 1? good 2?),
valued `v x`. A sales regime is a set of available baskets and a tariff `T x`
(`bdTariff p₁ p₂ pB`); the consumer picks an available basket maximising `v x − T x`
(`BdOptimal`). Pure bundling offers only the bundle (`bdPureAvail`), unbundled sales charge
`p₁ + p₂` for both goods (`bdUnb`), mixed bundling offers everything. The two units of a
homogeneous good are the special case `v(1,0) = v(0,1) = θV(1)`, `v(1,1) = θV(2)`.

Proved:
* Footnote 60: mixed bundling (bundle at `pB`, each good alone at `pB − c` of the other good)
  weakly dominates pure bundling, for any valuations and any finite population
  (`footnote_3_60`, per consumer `bd_mixed_dominates_pure_consumer`).
* Unbundled sales are mixed bundling with `pB = p₁ + p₂` (`claim_3_5_2_b`).
* Schmalensee (p. 160): with a competitively supplied second good (price = cost `c`) and
  independent valuations (product population), every mixed-bundling outcome is weakly beaten by
  separate sale of the monopolist's good at a single price (`claim_3_5_2_c`); footnote 64:
  selling the good at `pB − c` weakly dominates selling the bundle at `pB` (`footnote_3_64`),
  with identical consumer utilities when the consumer values the other good at least at `c`
  (`footnote_3_64_same`) but not otherwise (`footnote_3_64_counterexample`); with negatively
  correlated valuations mixed bundling can strictly gain (`footnote_3_64_correlated`).
* Footnote 62: strict concavity and `V(0) = 0` give `θ₂V(1) − θ₂V(2)/2 > 0` (`footnote_3_62`).
* Exercise 3.8 (i): pure bundling is strictly optimal iff `lam < 4/5` (`exercise_3_8_i`,
  `exercise_3_8_i_bound`, `claim_3_5_2_a`); (ii) the size-2 technology is strictly better iff
  `lam < 6/7` (`exercise_3_8_ii`), with the hint's four candidate profits (`exercise_3_8_ii_hint`).
* Exercise 3.10 (block booking): separate sales earn at most 8 (`exercise_3_10_separate`), the
  bundle earns 10 (`exercise_3_10`), which is the most any tariff can earn
  (`exercise_3_10_upper`); a strict version at `pB = 9/2` (`exercise_3_10_strict`).

Departures (docs/corrections.md): menus in Exercise 3.8 (i) are type-indexed (direct) menus with
no combining of packages (`exercise_3_8_i_combining`: with combining, the hint's menu fails);
at `lam = 4/5` both policies are optimal (the hint's "`≥` or `4/5 > lam`" is not an
equivalence); consumers break ties in the firm's favour where a supremum must be attained. The
hint to Exercise 3.10 prints "`max(2, 2 × 1) = 4`"; the value is 2 (`exercise_3_10_hint_film2`).
-/

namespace TIO.PriceDiscrimination

/-! ### The basket model (§3.5.2) -/

/-- A basket (Tirole, §3.5.2, pp. 159-160): whether the consumer ends up with good 1 and with
good 2 (for a homogeneous good, the first and the second unit). -/
abbrev BdBasket := Bool × Bool

/-- The price of each basket (Tirole, §3.5.2, p. 159): `0`, `p₁` (good 1 alone), `p₂` (good 2
alone) and `pB` (both). -/
def bdTariff (p₁ p₂ pB : ℝ) : BdBasket → ℝ
  | (false, false) => 0
  | (true, false) => p₁
  | (false, true) => p₂
  | (true, true) => pB

/-- The production cost of each basket (Tirole, §3.5.2, fn 60): unit costs `c₁`, `c₂`. -/
def bdCost (c₁ c₂ : ℝ) : BdBasket → ℝ
  | (false, false) => 0
  | (true, false) => c₁
  | (false, true) => c₂
  | (true, true) => c₁ + c₂

/-- The consumer's choice `x` is optimal (Tirole, §3.5.2): `x` is available and maximises
`v y − T y` over the available baskets. -/
def BdOptimal (v : BdBasket → ℝ) (avail : BdBasket → Prop) (T : BdBasket → ℝ)
    (x : BdBasket) : Prop :=
  avail x ∧ ∀ y, avail y → v y - T y ≤ v x - T x

/-- Pure bundling (Tirole, p. 159): only nothing or the bundle can be bought. -/
def bdPureAvail : BdBasket → Prop := fun x => x.1 = x.2

/-- Mixed bundling and unbundled sales (Tirole, pp. 159-160): every basket can be bought. -/
def bdAllAvail : BdBasket → Prop := fun _ => True

/-- Unbundled sales (Tirole, p. 160): each good at its own price. -/
def bdUnb (p₁ p₂ : ℝ) (x : BdBasket) : ℝ := (if x.1 then p₁ else 0) + (if x.2 then p₂ else 0)

/-- Additive valuations `a` for good 1 and `b` for good 2 (Tirole, p. 160, Exercise 3.10). -/
def bdAdd (a b : ℝ) (x : BdBasket) : ℝ := (if x.1 then a else 0) + (if x.2 then b else 0)

/-- With finitely many baskets an optimal choice exists when all baskets are available. -/
theorem bd_exists_optimal (v T : BdBasket → ℝ) : ∃ x, BdOptimal v bdAllAvail T x := by
  obtain ⟨x, hx⟩ := Finite.exists_max (fun y => v y - T y)
  exact ⟨x, trivial, fun y _ => hx y⟩

/-! ### Footnote 60: mixed bundling weakly dominates pure bundling -/

/-- **Footnote 60, one consumer** (Tirole, p. 159). With the bundle at `pB ≥ c₁ + c₂` and each
good alone at `pB` less the other good's cost, for every optimal choice under pure bundling
there is an optimal choice under mixed bundling with at least the same margin. -/
theorem bd_mixed_dominates_pure_consumer {v : BdBasket → ℝ} {c₁ c₂ pB : ℝ}
    (hc : c₁ + c₂ ≤ pB) {x : BdBasket} (hx : BdOptimal v bdPureAvail (bdTariff 0 0 pB) x) :
    ∃ y, BdOptimal v bdAllAvail (bdTariff (pB - c₂) (pB - c₁) pB) y ∧
      bdTariff 0 0 pB x - bdCost c₁ c₂ x ≤
        bdTariff (pB - c₂) (pB - c₁) pB y - bdCost c₁ c₂ y := by
  obtain ⟨hxa, hxo⟩ := hx
  obtain ⟨y, hy⟩ := bd_exists_optimal v (bdTariff (pB - c₂) (pB - c₁) pB)
  have hm : ∀ z : BdBasket, 0 ≤ bdTariff (pB - c₂) (pB - c₁) pB z - bdCost c₁ c₂ z := by
    rintro ⟨_ | _, _ | _⟩ <;> simp [bdTariff, bdCost] <;> linarith
  rcases x with ⟨_ | _, _ | _⟩
  · exact ⟨y, hy, by simpa [bdTariff, bdCost] using hm y⟩
  · exact absurd hxa (by simp [bdPureAvail])
  · exact absurd hxa (by simp [bdPureAvail])
  · have h00 := hxo (false, false) (by simp [bdPureAvail])
    simp only [bdTariff] at h00
    by_cases hy0 : y = (false, false)
    · refine ⟨(true, true), ⟨trivial, fun z _ => ?_⟩, le_rfl⟩
      have := hy.2 z trivial
      rw [hy0] at this
      simp only [bdTariff] at this ⊢
      linarith
    · refine ⟨y, hy, ?_⟩
      rcases y with ⟨_ | _, _ | _⟩
      · exact absurd rfl hy0
      · simp only [bdTariff, bdCost]; linarith
      · simp only [bdTariff, bdCost]; linarith
      · simp only [bdTariff, bdCost]; linarith

/-- **Footnote 60** (Tirole, p. 159): "mixed bundling always dominates pure bundling". For a
finite population (weights `w ≥ 0`, valuations `v i`), bundle price `pB ≥ c₁ + c₂` and any
optimal choices under pure bundling, there are optimal choices under the mixed menu (bundle at
`pB`, good 1 at `pB − c₂`, good 2 at `pB − c₁`) with at least the same profit. -/
theorem footnote_3_60 {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (v : ι → BdBasket → ℝ) {c₁ c₂ pB : ℝ} (hc : c₁ + c₂ ≤ pB) (x : ι → BdBasket)
    (hx : ∀ i, BdOptimal (v i) bdPureAvail (bdTariff 0 0 pB) (x i)) :
    ∃ y : ι → BdBasket, (∀ i, BdOptimal (v i) bdAllAvail (bdTariff (pB - c₂) (pB - c₁) pB) (y i))
      ∧ ∑ i, w i * (bdTariff 0 0 pB (x i) - bdCost c₁ c₂ (x i)) ≤
        ∑ i, w i * (bdTariff (pB - c₂) (pB - c₁) pB (y i) - bdCost c₁ c₂ (y i)) := by
  choose y hy hle using fun i => bd_mixed_dominates_pure_consumer hc (hx i)
  exact ⟨y, hy, Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw i)⟩

/-- **Claim** (Tirole, §3.5.2, p. 160): mixed bundling "also dominates unbundled sales (for the
same reason: the monopolist has more instruments)". Unbundled sales at `p₁, p₂` are the mixed
menu with `pB = p₁ + p₂`: the tariffs coincide, so the optimal choices and profits coincide. -/
theorem claim_3_5_2_b (p₁ p₂ : ℝ) (v : BdBasket → ℝ) (x : BdBasket) :
    bdUnb p₁ p₂ = bdTariff p₁ p₂ (p₁ + p₂) ∧
      (BdOptimal v bdAllAvail (bdUnb p₁ p₂) x ↔
        BdOptimal v bdAllAvail (bdTariff p₁ p₂ (p₁ + p₂)) x) := by
  have h : bdUnb p₁ p₂ = bdTariff p₁ p₂ (p₁ + p₂) := by
    funext y; rcases y with ⟨_ | _, _ | _⟩ <;> simp [bdUnb, bdTariff]
  exact ⟨h, by rw [h]⟩

/-! ### Footnote 62 -/

/-- **Footnote 62** (Tirole, p. 159). With `V` strictly concave on `[0, 2]`, `V(0) = 0` and
`θ₂ > 0`, at the per-unit price `θ₂V(2)/2` that would extract the high type's surplus from two
units, he strictly prefers one unit:
`θ₂V(1) − θ₂V(2)/2 > θ₂V(2) − 2(θ₂V(2)/2) = 0`. -/
theorem footnote_3_62 {V : ℝ → ℝ} (hV : StrictConcaveOn ℝ (Set.Icc 0 2) V) (hV0 : V 0 = 0)
    {θ₂ : ℝ} (hθ : 0 < θ₂) :
    θ₂ * V 1 - θ₂ * V 2 / 2 > θ₂ * V 2 - 2 * (θ₂ * V 2 / 2) ∧
      θ₂ * V 2 - 2 * (θ₂ * V 2 / 2) = 0 := by
  have h := hV.2 (show (0 : ℝ) ∈ Set.Icc 0 2 by norm_num)
    (show (2 : ℝ) ∈ Set.Icc 0 2 by norm_num) (by norm_num : (0 : ℝ) ≠ 2)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, hV0] at h
  norm_num at h
  refine ⟨?_, by ring⟩
  nlinarith

/-! ### Exercise 3.8 -/

/-- The gross surplus of Exercise 3.8 (Tirole, p. 159): `V(0) = 0`, `V(1) = 1`, `V(2) = 7/4`
(extended by `0` off `{0, 1, 2}`; only these quantities are allowed). -/
noncomputable def bdV38 (q : ℝ) : ℝ := if q = 1 then 1 else if q = 2 then 7 / 4 else 0

theorem bdV38_zero : bdV38 0 = 0 := by norm_num [bdV38]

theorem bdV38_one : bdV38 1 = 1 := by norm_num [bdV38]

theorem bdV38_two : bdV38 2 = 7 / 4 := by norm_num [bdV38]

/-- The allowed consumptions in Exercise 3.8 (Tirole, p. 159): `q ∈ {0, 1, 2}`. -/
def bdQ38 : Set ℝ := {0, 1, 2}

/-- The key bound of Exercise 3.8 (i) (Tirole, pp. 159, 165): for a feasible menu (with
`θ₁ = 1`, `θ₂ = 2`, `c = 3/4`; `NTFeasible` of §3.5.1), the profit is at most `2(1 − lam)` if
the low type gets nothing and at most `lam/4 + (1 − lam)` otherwise. -/
theorem exercise_3_8_i_bound {lam q₁ T₁ q₂ T₂ : ℝ} (hl1 : lam ≤ 1)
    (hq₁ : q₁ ∈ bdQ38) (hq₂ : q₂ ∈ bdQ38) (hF : NTFeasible bdV38 1 2 q₁ T₁ q₂ T₂) :
    (q₁ = 0 → ntProfit lam (3 / 4) q₁ T₁ q₂ T₂ ≤ 2 * (1 - lam)) ∧
      (q₁ ≠ 0 → ntProfit lam (3 / 4) q₁ T₁ q₂ T₂ ≤ lam / 4 + (1 - lam)) := by
  obtain ⟨-, -, hIR1, -, hIC2, -⟩ := hF
  simp only [ntUtil] at hIR1 hIC2
  have hT2 : (1 - lam) * T₂ ≤ (1 - lam) * (2 * bdV38 q₂ - 2 * bdV38 q₁ + T₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hT1 : T₁ ≤ bdV38 q₁ := by linarith
  simp only [ntProfit]
  simp only [bdQ38, Set.mem_insert_iff, Set.mem_singleton_iff] at hq₁ hq₂
  rcases hq₁ with rfl | rfl | rfl <;> rcases hq₂ with rfl | rfl | rfl <;>
    simp only [bdV38_zero, bdV38_one, bdV38_two] at hT2 hT1 <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first
    | (norm_num at h; done)
    | nlinarith

/-- The pure-bundling menu of Exercise 3.8 (Tirole, pp. 159, 165): nothing for the low type,
two units at `θ₂V(2) = 7/2` for the high type; feasible, with profit `2(1 − lam)`. -/
theorem exercise_3_8_pure_menu (lam : ℝ) :
    NTFeasible bdV38 1 2 0 0 2 (7 / 2) ∧ ntProfit lam (3 / 4) 0 0 2 (7 / 2) = 2 * (1 - lam) := by
  refine ⟨⟨le_rfl, by norm_num, ?_, ?_, ?_, ?_⟩, by simp only [ntProfit]; ring⟩ <;>
    simp only [ntUtil, bdV38_zero, bdV38_two] <;> norm_num

/-- The mixed menu of the hint to Exercise 3.8 (Tirole, p. 165): `T(1) = θ₁V(1) = 1`,
`T(2) = 5/2`; feasible, with profit `lam/4 + (1 − lam)`. -/
theorem exercise_3_8_mixed_menu (lam : ℝ) :
    NTFeasible bdV38 1 2 1 1 2 (5 / 2) ∧
      ntProfit lam (3 / 4) 1 1 2 (5 / 2) = lam / 4 + (1 - lam) := by
  refine ⟨⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩, by simp only [ntProfit]; ring⟩ <;>
    simp only [ntUtil, bdV38_one, bdV38_two] <;> norm_num

/-- **Exercise 3.8 (i)** (Tirole, p. 159). Without a technological constraint the monopolist
uses pure commodity bundling iff `lam < 4/5`: every feasible menu that serves the low type
earns strictly less than the pure-bundling profit `2(1 − lam)` exactly when `lam < 4/5`. -/
theorem exercise_3_8_i {lam : ℝ} (hl1 : lam ≤ 1) :
    (∀ q₁ T₁ q₂ T₂, q₁ ∈ bdQ38 → q₂ ∈ bdQ38 → NTFeasible bdV38 1 2 q₁ T₁ q₂ T₂ → q₁ ≠ 0 →
      ntProfit lam (3 / 4) q₁ T₁ q₂ T₂ < 2 * (1 - lam)) ↔ lam < 4 / 5 := by
  constructor
  · intro h
    have := h 1 1 2 (5 / 2) (by simp [bdQ38]) (by simp [bdQ38])
      (exercise_3_8_mixed_menu lam).1 one_ne_zero
    rw [(exercise_3_8_mixed_menu lam).2] at this
    linarith
  · intro hl q₁ T₁ q₂ T₂ hq₁ hq₂ hF h0
    have := (exercise_3_8_i_bound hl1 hq₁ hq₂ hF).2 h0
    linarith

/-- **Exercise 3.8 (i), optimal menus** (Tirole, pp. 159, 165). The larger of `2(1 − lam)`
(pure bundling) and `lam/4 + (1 − lam)` (the hint's mixed menu) bounds every feasible profit,
so pure bundling is optimal for `lam ≤ 4/5` and the mixed menu for `lam ≥ 4/5` (both at
`lam = 4/5`). -/
theorem exercise_3_8_i_optimal {lam q₁ T₁ q₂ T₂ : ℝ} (hl1 : lam ≤ 1)
    (hq₁ : q₁ ∈ bdQ38) (hq₂ : q₂ ∈ bdQ38) (hF : NTFeasible bdV38 1 2 q₁ T₁ q₂ T₂) :
    (lam ≤ 4 / 5 → ntProfit lam (3 / 4) q₁ T₁ q₂ T₂ ≤ ntProfit lam (3 / 4) 0 0 2 (7 / 2)) ∧
      (4 / 5 ≤ lam → ntProfit lam (3 / 4) q₁ T₁ q₂ T₂ ≤ ntProfit lam (3 / 4) 1 1 2 (5 / 2)) := by
  have hb := exercise_3_8_i_bound hl1 hq₁ hq₂ hF
  rw [(exercise_3_8_pure_menu lam).2, (exercise_3_8_mixed_menu lam).2]
  by_cases h0 : q₁ = 0
  · have := hb.1 h0
    exact ⟨fun _ => this, fun _ => by linarith⟩
  · have := hb.2 h0
    exact ⟨fun _ => by linarith, fun _ => this⟩

/-- **Claim** (Tirole, §3.5.2.1, p. 159), in Exercise 3.8's setting. When `lam < 4/5` every
optimal menu is pure bundling: the low type gets zero units and the high type two units at a
payment equal to his gross surplus `θ₂V(2) = 7/2`. -/
theorem claim_3_5_2_a {lam q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 ≤ lam) (hl : lam < 4 / 5)
    (hq₁ : q₁ ∈ bdQ38) (hq₂ : q₂ ∈ bdQ38) (hF : NTFeasible bdV38 1 2 q₁ T₁ q₂ T₂)
    (hopt : ntProfit lam (3 / 4) 0 0 2 (7 / 2) ≤ ntProfit lam (3 / 4) q₁ T₁ q₂ T₂) :
    q₁ = 0 ∧ q₂ = 2 ∧ T₂ = 7 / 2 := by
  have hb := exercise_3_8_i_bound (by linarith : lam ≤ 1) hq₁ hq₂ hF
  rw [(exercise_3_8_pure_menu lam).2] at hopt
  have h0 : q₁ = 0 := by
    by_contra h
    have := hb.2 h
    linarith
  subst h0
  obtain ⟨-, -, hIR1, hIR2, -, -⟩ := hF
  simp only [ntUtil, bdV38_zero] at hIR1
  simp only [ntProfit] at hopt
  simp only [bdQ38, Set.mem_insert_iff, Set.mem_singleton_iff] at hq₂
  have hT1 : lam * T₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl0 (by linarith)
  rcases hq₂ with rfl | rfl | rfl <;> simp only [ntUtil, bdV38_zero, bdV38_one, bdV38_two]
    at hIR2
  · nlinarith
  · nlinarith
  · refine ⟨rfl, rfl, ?_⟩
    have : (1 - lam) * (7 / 2 - T₂) ≤ 0 := by nlinarith
    have h7 : 7 / 2 - T₂ ≤ 0 := by
      rcases le_or_gt (7 / 2 - T₂) 0 with h | h
      · exact h
      · nlinarith
    linarith

/-- **Exercise 3.8 (i), combining packages** (Tirole, p. 165; departure). The hint's menu
`T(1) = 1`, `T(2) = 5/2` relies on consumers not combining two one-unit packages: buying two
at `2T(1) = 2` would give the high type `θ₂V(2) − 2 = 3/2 > 1 = θ₂V(2) − T(2)`. -/
theorem exercise_3_8_i_combining : 2 * bdV38 2 - 2 * 1 > 2 * bdV38 2 - 5 / 2 := by
  rw [bdV38_two]; norm_num

/-- At `lam = 4/5` both menus of Exercise 3.8 (i) earn the same (Tirole, p. 165; the hint's
"`2(1 − lam) ≥ lam/4 + (1 − lam)`, or `4/5 > lam`" is not an equivalence at this point). -/
theorem exercise_3_8_i_tie :
    ntProfit (4 / 5) (3 / 4) 0 0 2 (7 / 2) = ntProfit (4 / 5) (3 / 4) 1 1 2 (5 / 2) := by
  simp only [ntProfit]; norm_num

/-- A type-`θ` consumer's optimal number `n ∈ {0, 1, 2}` of size-1 packages at the price `p`
per package (Tirole, Exercise 3.8 (ii), p. 159). -/
def Bd38Size1Opt (θ p : ℝ) (n : ℕ) : Prop :=
  n ≤ 2 ∧ ∀ m : ℕ, m ≤ 2 → θ * bdV38 m - p * m ≤ θ * bdV38 n - p * n

/-- The profit `(lam n₁ + (1 − lam) n₂)(p − c)` with size-1 packages (Tirole, p. 165). -/
noncomputable def bd38Size1Profit (lam p : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (lam * n₁ + (1 - lam) * n₂) * (p - 3 / 4)

/-- A type-`θ` consumer's optimal purchase (`true` = buy) of one size-2 package at `p`
(Tirole, Exercise 3.8 (ii), p. 159). -/
def Bd38Size2Opt (θ p : ℝ) (b : Bool) : Prop :=
  (b = true → p ≤ θ * (7 / 4)) ∧ (b = false → θ * (7 / 4) ≤ p)

/-- The profit with size-2 packages, `(share buying)(p − 2c)` (Tirole, p. 165). -/
noncomputable def bd38Size2Profit (lam p : ℝ) (b₁ b₂ : Bool) : ℝ :=
  (lam * (if b₁ then 1 else 0) + (1 - lam) * (if b₂ then 1 else 0)) * (p - 3 / 2)

theorem bd38_size1_opt_cases {θ p : ℝ} {n : ℕ} (h : Bd38Size1Opt θ p n) :
    (n = 0 ∧ θ - p ≤ 0 ∧ θ * (7 / 4) - 2 * p ≤ 0) ∨
      (n = 1 ∧ 0 ≤ θ - p ∧ θ * (7 / 4) - 2 * p ≤ θ - p) ∨
      (n = 2 ∧ θ - p ≤ θ * (7 / 4) - 2 * p ∧ 0 ≤ θ * (7 / 4) - 2 * p) := by
  obtain ⟨hn, h⟩ := h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, bdV38_zero, bdV38_one, bdV38_two]
    at h0 h1 h2
  interval_cases n <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, bdV38_zero, bdV38_one, bdV38_two]
      at h0 h1 h2
  · exact Or.inl ⟨rfl, by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩)

/-- The best size-1 profit (Tirole, Exercise 3.8 (ii), p. 165): every outcome of a per-package
price `p` with optimal purchases earns at most `max(lam/4 + (1 − lam)/2, 3(1 − lam)/2)`. -/
theorem exercise_3_8_ii_size1_bound {lam p : ℝ} {n₁ n₂ : ℕ} (hl1 : lam ≤ 1)
    (h₁ : Bd38Size1Opt 1 p n₁) (h₂ : Bd38Size1Opt 2 p n₂) :
    bd38Size1Profit lam p n₁ n₂ ≤ max (lam / 4 + (1 - lam) / 2) (3 * (1 - lam) / 2) := by
  have hl1' : 0 ≤ 1 - lam := by linarith
  simp only [bd38Size1Profit]
  rcases bd38_size1_opt_cases h₁ with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ <;>
    rcases bd38_size1_opt_cases h₂ with ⟨rfl, c, d⟩ | ⟨rfl, c, d⟩ | ⟨rfl, c, d⟩ <;>
    push_cast <;>
    first
    | exact le_max_of_le_left (by nlinarith [hl1'])
    | exact le_max_of_le_right (by nlinarith [hl1'])

/-- The best size-2 profit (Tirole, Exercise 3.8 (ii), p. 165): at most
`max(1/4, 2(1 − lam))`. -/
theorem exercise_3_8_ii_size2_bound {lam p : ℝ} {b₁ b₂ : Bool} (hl1 : lam ≤ 1)
    (h₁ : Bd38Size2Opt 1 p b₁) (h₂ : Bd38Size2Opt 2 p b₂) :
    bd38Size2Profit lam p b₁ b₂ ≤ max (1 / 4) (2 * (1 - lam)) := by
  obtain ⟨h₁t, h₁f⟩ := h₁
  obtain ⟨h₂t, h₂f⟩ := h₂
  simp only [bd38Size2Profit]
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, forall_const,
    reduceCtorEq, IsEmpty.forall_iff] at h₁t h₁f h₂t h₂f ⊢
  · norm_num
  · exact le_max_of_le_right (by nlinarith)
  · linarith
  · exact le_max_of_le_left (by nlinarith)

/-- **Exercise 3.8 (ii)** (Tirole, p. 159). If the monopolist must choose one package size, he
strictly prefers size 2 iff `lam < 6/7`: some size-2 outcome beats every size-1 outcome
exactly when `lam < 6/7`. -/
theorem exercise_3_8_ii {lam : ℝ} (hl1 : lam < 1) :
    (∃ p b₁ b₂, Bd38Size2Opt 1 p b₁ ∧ Bd38Size2Opt 2 p b₂ ∧
      ∀ p' n₁ n₂, Bd38Size1Opt 1 p' n₁ → Bd38Size1Opt 2 p' n₂ →
        bd38Size1Profit lam p' n₁ n₂ < bd38Size2Profit lam p b₁ b₂) ↔ lam < 6 / 7 := by
  have hs1 : Bd38Size1Opt 1 1 1 ∧ Bd38Size1Opt 2 1 2 := by
    refine ⟨⟨by norm_num, fun m hm => ?_⟩, ⟨le_rfl, fun m hm => ?_⟩⟩ <;>
      interval_cases m <;> norm_num [bdV38]
  constructor
  · rintro ⟨p, b₁, b₂, h₁, h₂, h⟩
    have hlt := h 1 1 2 hs1.1 hs1.2
    have hle := exercise_3_8_ii_size2_bound hl1.le h₁ h₂
    simp only [bd38Size1Profit] at hlt
    by_contra hc
    have hc := not_lt.mp hc
    have : max (1 / 4 : ℝ) (2 * (1 - lam)) ≤ lam / 4 + (1 - lam) / 2 :=
      max_le (by linarith) (by linarith)
    norm_num at hlt
    linarith
  · intro hl
    refine ⟨7 / 2, false, true, ⟨by simp, fun _ => by norm_num⟩, ⟨fun _ => by norm_num,
      by simp⟩, fun p' n₁ n₂ h₁ h₂ => ?_⟩
    have := exercise_3_8_ii_size1_bound hl1.le h₁ h₂
    have hm : max (lam / 4 + (1 - lam) / 2) (3 * (1 - lam) / 2) < 2 * (1 - lam) :=
      max_lt (by linarith) (by linarith)
    simp only [bd38Size2Profit, Bool.false_eq_true, ↓reduceIte]
    linarith

/-- **Exercise 3.8 (ii), the hint's numbers** (Tirole, pp. 165-166). The size-2 package at
`θ₂V(2) = 7/2` earns `2(1 − lam)` and at `θ₁V(2) = 7/4` earns `1/4`; size-1 packages earn
`lam/4 + (1 − lam)/2` at `p = 1`, `0` at `p = 3/4`, `5(1 − lam)/4` at `p = 2` and
`3(1 − lam)/2` at `p = 3/2`, each with optimal purchases. -/
theorem exercise_3_8_ii_hint (lam : ℝ) :
    (Bd38Size2Opt 1 (7 / 2) false ∧ Bd38Size2Opt 2 (7 / 2) true ∧
      bd38Size2Profit lam (7 / 2) false true = 2 * (1 - lam)) ∧
    (Bd38Size2Opt 1 (7 / 4) true ∧ Bd38Size2Opt 2 (7 / 4) true ∧
      bd38Size2Profit lam (7 / 4) true true = 1 / 4) ∧
    (Bd38Size1Opt 1 1 1 ∧ Bd38Size1Opt 2 1 2 ∧
      bd38Size1Profit lam 1 1 2 = lam / 4 + (1 - lam) / 2) ∧
    (Bd38Size1Opt 1 (3 / 4) 2 ∧ Bd38Size1Opt 2 (3 / 4) 2 ∧
      bd38Size1Profit lam (3 / 4) 2 2 = 0) ∧
    (Bd38Size1Opt 1 2 0 ∧ Bd38Size1Opt 2 2 1 ∧ bd38Size1Profit lam 2 0 1 = 5 * (1 - lam) / 4) ∧
    (Bd38Size1Opt 1 (3 / 2) 0 ∧ Bd38Size1Opt 2 (3 / 2) 2 ∧
      bd38Size1Profit lam (3 / 2) 0 2 = 3 * (1 - lam) / 2) := by
  refine ⟨⟨⟨by simp, fun _ => by norm_num⟩, ⟨fun _ => by norm_num, by simp⟩, ?_⟩,
    ⟨⟨fun _ => by norm_num, by simp⟩, ⟨fun _ => by norm_num, by simp⟩, ?_⟩,
    ⟨⟨by norm_num, fun m hm => ?_⟩, ⟨le_rfl, fun m hm => ?_⟩, ?_⟩,
    ⟨⟨le_rfl, fun m hm => ?_⟩, ⟨le_rfl, fun m hm => ?_⟩, ?_⟩,
    ⟨⟨by norm_num, fun m hm => ?_⟩, ⟨by norm_num, fun m hm => ?_⟩, ?_⟩,
    ⟨⟨by norm_num, fun m hm => ?_⟩, ⟨le_rfl, fun m hm => ?_⟩, ?_⟩⟩ <;>
    first
    | (simp only [bd38Size2Profit, bd38Size1Profit]; norm_num; ring)
    | (simp only [bd38Size2Profit, bd38Size1Profit]; norm_num)
    | (interval_cases m <;> norm_num [bdV38])

/-! ### Bundling with a competitively supplied good (Schmalensee, p. 160, fn 64) -/

/-- The monopolist's margin when good 2 is supplied competitively at price = unit cost `c`
(Tirole, p. 160 and fn 64): good 1 alone at `p₁` earns `p₁ − c₁`, the bundle at `pB` earns
`pB − c − c₁`, and a purchase of good 2 alone goes to the competitive sector. -/
def bdSchMargin (p₁ pB c c₁ : ℝ) : BdBasket → ℝ
  | (false, false) => 0
  | (true, false) => p₁ - c₁
  | (false, true) => 0
  | (true, true) => pB - c - c₁

/-- The effective acceptance threshold for good 1 of a consumer valuing good 2 at `b` under
mixed bundling (good 1 at `p₁`, bundle at `pB`, good 2 at `c`): `min(p₁, pB − b) + max(0, b − c)`
(Tirole, p. 160; used for Schmalensee's claim). -/
noncomputable def bdThr (p₁ pB c b : ℝ) : ℝ := min p₁ (pB - b) + max 0 (b - c)

/-- One consumer with additive valuations under mixed bundling with a competitive good 2
(Tirole, p. 160): if he buys good 1, the monopolist's margin plus `c₁` is at most his threshold
`bdThr`, which is at most his valuation `a` of good 1; otherwise the margin is zero. -/
theorem bd_sch_consumer {a b p₁ pB c c₁ : ℝ} {x : BdBasket}
    (hx : BdOptimal (bdAdd a b) bdAllAvail (bdTariff p₁ c pB) x) :
    (x.1 = true → bdSchMargin p₁ pB c c₁ x + c₁ ≤ bdThr p₁ pB c b ∧ bdThr p₁ pB c b ≤ a) ∧
      (x.1 = false → bdSchMargin p₁ pB c c₁ x = 0) := by
  obtain ⟨-, h⟩ := hx
  have h00 := h (false, false) trivial
  have h10 := h (true, false) trivial
  have h01 := h (false, true) trivial
  have h11 := h (true, true) trivial
  have hmx := le_max_left 0 (b - c)
  have hmn1 := min_le_left p₁ (pB - b)
  have hmn2 := min_le_right p₁ (pB - b)
  rcases x with ⟨_ | _, _ | _⟩ <;>
    simp only [bdAdd, bdTariff, bdSchMargin, bdThr, Bool.false_eq_true, ↓reduceIte,
      add_zero, zero_add, sub_zero, forall_const, reduceCtorEq, IsEmpty.forall_iff,
      and_true] at h00 h10 h01 h11 ⊢
  · have hm : min p₁ (pB - b) = p₁ := min_eq_left (by linarith)
    have hx : max 0 (b - c) ≤ a - p₁ := max_le (by linarith) (by linarith)
    rw [hm]
    constructor <;> linarith
  · have hm : min p₁ (pB - b) = pB - b := min_eq_right (by linarith)
    have hx : max 0 (b - c) ≤ a + b - pB := max_le (by linarith) (by linarith)
    have hx' := le_max_right 0 (b - c)
    rw [hm]
    constructor <;> linarith

/-- **Claim (Schmalensee 1982b)** (Tirole, §3.5.2, p. 160): "a monopolist does not gain from
bundling his product to another product that is produced competitively if the consumers'
reservation values for the two products are independent". Model: consumers `(i, j)` with
weights `wa i * wb j` (independence) and additive valuations `a i`, `b j`; good 2 sells at its
cost `c`. For every mixed-bundling menu (good 1 at `p₁`, bundle at `pB`; pure bundling is the
case of a prohibitive `p₁`) and every optimal consumer choice, some single price `p` for good 1
sold separately, with optimal choices, earns at least as much. -/
theorem claim_3_5_2_c {ιa ιb : Type*} [Fintype ιa] [Fintype ιb] (wa : ιa → ℝ) (wb : ιb → ℝ)
    (hwa : ∀ i, 0 ≤ wa i) (hwb : ∀ j, 0 ≤ wb j) (a : ιa → ℝ) (b : ιb → ℝ) {c c₁ p₁ pB : ℝ}
    (x : ιa → ιb → BdBasket)
    (hx : ∀ i j, BdOptimal (bdAdd (a i) (b j)) bdAllAvail (bdTariff p₁ c pB) (x i j)) :
    ∃ p : ℝ, ∃ y : ιa → ιb → BdBasket,
      (∀ i j, BdOptimal (bdAdd (a i) (b j)) bdAllAvail (bdTariff p c (p + c)) (y i j)) ∧
      ∑ i, ∑ j, wa i * wb j * bdSchMargin p₁ pB c c₁ (x i j) ≤
        ∑ i, ∑ j, wa i * wb j * bdSchMargin p (p + c) c c₁ (y i j) := by
  classical
  set G : ℝ → ℝ := fun t => ∑ i, wa i * (if t ≤ a i then t - c₁ else 0) with hG
  set t : ιb → ℝ := fun j => bdThr p₁ pB c (b j) with ht
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℝ, ∀ i, a i < P0 := by
    refine ⟨∑ i, |a i| + 1, fun i => ?_⟩
    have h1 : |a i| ≤ ∑ k, |a k| :=
      Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := le_abs_self (a i)
    linarith
  have hG0 : G P0 = 0 := by
    simp only [hG]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [not_le.mpr (hP0 i)]
  obtain ⟨ts, -, hts⟩ := Finset.exists_max_image (insert P0 (Finset.univ.image t)) G
    ⟨P0, Finset.mem_insert_self _ _⟩
  have hP0le : G P0 ≤ G ts := hts P0 (Finset.mem_insert_self _ _)
  have htle : ∀ j, G (t j) ≤ G ts := fun j =>
    hts (t j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ j)))
  have hgroup : ∀ j, ∑ i, wa i * bdSchMargin p₁ pB c c₁ (x i j) ≤ G ts := by
    intro j
    have hcons := fun i => bd_sch_consumer (c₁ := c₁) (hx i j)
    by_cases hc : c₁ ≤ t j
    · refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hwa i))
        (htle j)
      rcases Bool.eq_false_or_eq_true (x i j).1 with h | h
      · obtain ⟨h1, h2⟩ := (hcons i).1 h
        simp only [ht] at hc ⊢
        simp only [h2, ↓reduceIte]
        linarith
      · rw [(hcons i).2 h]
        split_ifs <;> simp only [ht] at hc ⊢ <;> linarith
    · refine le_trans (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hwa i) ?_)
        (hG0 ▸ hP0le)
      rcases Bool.eq_false_or_eq_true (x i j).1 with h | h
      · obtain ⟨h1, -⟩ := (hcons i).1 h
        simp only [ht] at hc
        linarith
      · rw [(hcons i).2 h]
  refine ⟨ts, fun i j => (decide (ts ≤ a i), decide (c ≤ b j)), fun i j => ⟨trivial, ?_⟩, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ - <;>
      by_cases h1 : ts ≤ a i <;> by_cases h2 : c ≤ b j <;>
      simp [bdAdd, bdTariff, h1, h2] <;> linarith
  · have hL : ∑ i, ∑ j, wa i * wb j * bdSchMargin p₁ pB c c₁ (x i j) =
        ∑ j, wb j * ∑ i, wa i * bdSchMargin p₁ pB c c₁ (x i j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ i, ∑ j, wa i * wb j *
        bdSchMargin ts (ts + c) c c₁ (decide (ts ≤ a i), decide (c ≤ b j)) =
        ∑ j, wb j * G ts := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hG]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : ts ≤ a i <;> by_cases h2 : c ≤ b j <;> simp [bdSchMargin, h1, h2] <;> ring
    rw [hL, hR]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgroup j) (hwb j)

/-- **Footnote 64** (Tirole, p. 160). Let `c` be the unit cost and price of the other product.
"If the monopolist charges `pB` for the bundle, he can do the same by selling his good
separately at price `pB − c`": for any valuations and `pB ≥ c + c₁`, every optimal choice
under bundling (bundle at `pB`, good 2 alone at `c`, good 1 not sold alone) is matched by an
optimal choice under separate sales with at least the same margin. -/
theorem footnote_3_64 {v : BdBasket → ℝ} {c c₁ pB : ℝ} (hm : c + c₁ ≤ pB) {x : BdBasket}
    (hx : BdOptimal v (fun z => z ≠ (true, false)) (bdTariff 0 c pB) x) :
    ∃ y, BdOptimal v bdAllAvail (bdTariff (pB - c) c pB) y ∧
      bdSchMargin 0 pB c c₁ x ≤ bdSchMargin (pB - c) pB c c₁ y := by
  obtain ⟨hxa, hxo⟩ := hx
  obtain ⟨y, hy⟩ := bd_exists_optimal v (bdTariff (pB - c) c pB)
  have hpos : ∀ z, 0 ≤ bdSchMargin (pB - c) pB c c₁ z := by
    rintro ⟨_ | _, _ | _⟩ <;> simp only [bdSchMargin] <;> linarith
  rcases x with ⟨_ | _, _ | _⟩
  · exact ⟨y, hy, by simp only [bdSchMargin]; exact hpos y⟩
  · exact ⟨y, hy, by simp only [bdSchMargin]; exact hpos y⟩
  · exact absurd rfl hxa
  · by_cases hy1 : y.1 = true
    · refine ⟨y, hy, ?_⟩
      rcases y with ⟨_ | _, _ | _⟩
      · exact absurd hy1 (by simp)
      · exact absurd hy1 (by simp)
      · simp only [bdSchMargin]; linarith
      · simp only [bdSchMargin]; linarith
    · have hyt : y ≠ (true, false) := fun h => hy1 (by rw [h])
      have hyp : bdTariff (pB - c) c pB y = bdTariff 0 c pB y := by
        rcases y with ⟨_ | _, _ | _⟩ <;> simp_all [bdTariff]
      refine ⟨(true, true), ⟨trivial, fun z _ => ?_⟩, le_rfl⟩
      have h1 := hy.2 z trivial
      have h2 := hxo y hyt
      rw [hyp] at h1
      simp only [bdTariff] at h1 h2 ⊢
      linarith

/-- **Footnote 64, same outcome** (Tirole, p. 160). With additive valuations and `b ≥ c` (the
consumer values the other good at least at its price), the consumer's maximal utility is the
same under bundling at `pB` and under separate sale of good 1 at `pB − c`. -/
theorem footnote_3_64_same {a b c pB : ℝ} (hb : c ≤ b) {x y : BdBasket}
    (hx : BdOptimal (bdAdd a b) (fun z => z ≠ (true, false)) (bdTariff 0 c pB) x)
    (hy : BdOptimal (bdAdd a b) bdAllAvail (bdTariff (pB - c) c pB) y) :
    bdAdd a b x - bdTariff 0 c pB x = bdAdd a b y - bdTariff (pB - c) c pB y := by
  have hT : ∀ z : BdBasket, z ≠ (true, false) → bdTariff (pB - c) c pB z = bdTariff 0 c pB z := by
    rintro ⟨_ | _, _ | _⟩ h <;> simp_all [bdTariff]
  have h1 := hy.2 x trivial
  rw [hT x hx.1] at h1
  by_cases hyt : y = (true, false)
  · have h2 := hx.2 (true, true) (by simp)
    subst hyt
    simp only [bdAdd, bdTariff, ↓reduceIte, Bool.false_eq_true, add_zero] at h1 h2 ⊢
    linarith
  · have h2 := hx.2 y hyt
    rw [hT y hyt] at h1 ⊢
    linarith

/-- **Footnote 64, departure** (Tirole, p. 160). Without `b ≥ c` the outcomes differ: a
consumer with `a = 5`, `b = 0` (`c = 1`, `pB = 3`) gets utility 2 from the bundle but 3 from
good 1 alone at `pB − c = 2`. -/
theorem footnote_3_64_counterexample :
    BdOptimal (bdAdd 5 0) (fun z => z ≠ (true, false)) (bdTariff 0 1 3) (true, true) ∧
      BdOptimal (bdAdd 5 0) bdAllAvail (bdTariff (3 - 1) 1 3) (true, false) ∧
      bdAdd 5 0 (true, true) - bdTariff 0 1 3 (true, true) <
        bdAdd 5 0 (true, false) - bdTariff (3 - 1) 1 3 (true, false) := by
  refine ⟨⟨by simp, ?_⟩, ⟨trivial, ?_⟩, by norm_num [bdAdd, bdTariff]⟩ <;>
    rintro ⟨_ | _, _ | _⟩ h <;>
    first
    | exact absurd rfl h
    | norm_num [bdAdd, bdTariff]

/-- **Footnote 64, correlated valuations** (Tirole, p. 160: "This result does not extend to
correlated valuations ... the monopolist may strictly gain by pursuing mixed bundling").
Two consumers with negatively correlated valuations `(a, b) = (3, 0)` and `(2, 3)`, `c = 2`,
`c₁ = 0`: good 1 at `14/5` and the bundle at `7/2` earn `43/10`, while every separate price
with optimal choices earns at most `4`. -/
theorem footnote_3_64_correlated :
    (BdOptimal (bdAdd 3 0) bdAllAvail (bdTariff (14 / 5) 2 (7 / 2)) (true, false) ∧
      BdOptimal (bdAdd 2 3) bdAllAvail (bdTariff (14 / 5) 2 (7 / 2)) (true, true) ∧
      bdSchMargin (14 / 5) (7 / 2) 2 0 (true, false) +
        bdSchMargin (14 / 5) (7 / 2) 2 0 (true, true) = 43 / 10) ∧
    ∀ p y₁ y₂, BdOptimal (bdAdd 3 0) bdAllAvail (bdTariff p 2 (p + 2)) y₁ →
      BdOptimal (bdAdd 2 3) bdAllAvail (bdTariff p 2 (p + 2)) y₂ →
      bdSchMargin p (p + 2) 2 0 y₁ + bdSchMargin p (p + 2) 2 0 y₂ ≤ 4 := by
  refine ⟨⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩, by norm_num [bdSchMargin]⟩, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ _ <;> norm_num [bdAdd, bdTariff]
  · rintro ⟨_ | _, _ | _⟩ _ <;> norm_num [bdAdd, bdTariff]
  · intro p y₁ y₂ h₁ h₂
    have t₁ : bdThr p (p + 2) 2 0 = p := by
      simp only [bdThr]
      rw [min_eq_left (by linarith), max_eq_left (by norm_num)]; ring
    have t₂ : bdThr p (p + 2) 2 3 = p := by
      simp only [bdThr]
      rw [min_eq_right (by linarith), max_eq_right (by norm_num)]; ring
    have c₁ := bd_sch_consumer (c₁ := 0) h₁
    have c₂ := bd_sch_consumer (c₁ := 0) h₂
    rw [t₁] at c₁
    rw [t₂] at c₂
    rcases Bool.eq_false_or_eq_true y₁.1 with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true y₂.1 with h2 | h2
    · have := c₁.1 h1; have := c₂.1 h2; linarith
    · have := c₁.1 h1; rw [c₂.2 h2]; linarith
    · have := c₂.1 h2; rw [c₁.2 h1]; linarith
    · rw [c₁.2 h1, c₂.2 h2]; norm_num

/-! ### Exercise 3.10 (block booking) -/

/-- With additive valuations and unbundled sales, a consumer who buys a good values it at
least at its price (Tirole, Exercise 3.10, p. 160). -/
theorem bd_unb_consumer {a b p₁ p₂ : ℝ} {x : BdBasket}
    (hx : BdOptimal (bdAdd a b) bdAllAvail (bdUnb p₁ p₂) x) :
    (x.1 = true → p₁ ≤ a) ∧ (x.2 = true → p₂ ≤ b) := by
  obtain ⟨-, h⟩ := hx
  have h00 := h (false, false) trivial
  have h10 := h (true, false) trivial
  have h01 := h (false, true) trivial
  rcases x with ⟨_ | _, _ | _⟩ <;>
    simp only [bdAdd, bdUnb, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, sub_zero,
      forall_const, IsEmpty.forall_iff, and_true, true_and] at h00 h10 h01 ⊢
  · linarith
  · linarith
  · constructor <;> linarith

/-- **Exercise 3.10, film 1** (Tirole, p. 166): sold separately to theaters valuing it at 4 and
3, film 1 earns at most `max(4, 2 × 3) = 6`. -/
theorem exercise_3_10_film1 {p₁ p₂ : ℝ} {x y : BdBasket}
    (hx : BdOptimal (bdAdd 4 1) bdAllAvail (bdUnb p₁ p₂) x)
    (hy : BdOptimal (bdAdd 3 2) bdAllAvail (bdUnb p₁ p₂) y) :
    (if x.1 then p₁ else 0) + (if y.1 then p₁ else 0) ≤ 6 := by
  have h1 := (bd_unb_consumer hx).1
  have h2 := (bd_unb_consumer hy).1
  rcases Bool.eq_false_or_eq_true x.1 with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true y.1 with hy1 | hy1 <;>
    simp only [hx1, hy1, ↓reduceIte, Bool.false_eq_true] <;>
    first
    | linarith [h1 hx1, h2 hy1]
    | linarith [h1 hx1]
    | linarith [h2 hy1]
    | norm_num

/-- **Exercise 3.10, film 2, and the hint's typo** (Tirole, p. 166). Sold separately to theaters
valuing it at 1 and 2, film 2 earns at most 2, and 2 is attained (price 2, or price 1 to both);
the hint prints "`max(2, 2 × 1) = 4`", but `max(2, 2 × 1) = 2`. -/
theorem exercise_3_10_hint_film2 :
    (∀ p₁ p₂ x y, BdOptimal (bdAdd 4 1) bdAllAvail (bdUnb p₁ p₂) x →
      BdOptimal (bdAdd 3 2) bdAllAvail (bdUnb p₁ p₂) y →
      (if x.2 then p₂ else 0) + (if y.2 then p₂ else 0) ≤ 2) ∧
    max (2 : ℝ) (2 * 1) = 2 ∧ max (2 : ℝ) (2 * 1) ≠ 4 := by
  refine ⟨fun p₁ p₂ x y hx hy => ?_, by norm_num, by norm_num⟩
  have h1 := (bd_unb_consumer hx).2
  have h2 := (bd_unb_consumer hy).2
  rcases Bool.eq_false_or_eq_true x.2 with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true y.2 with hy1 | hy1 <;>
    simp only [hx1, hy1, ↓reduceIte, Bool.false_eq_true] <;>
    first
    | linarith [h1 hx1, h2 hy1]
    | linarith [h1 hx1]
    | linarith [h2 hy1]
    | norm_num

/-- **Exercise 3.10, separate sales** (Tirole, pp. 160, 166): at any prices `p₁, p₂` and any
optimal choices of the two theaters, separate sales earn at most `6 + 2 = 8`, and `8` is
attained (`p₁ = 3`, `p₂ = 1`, both theaters buy both films). -/
theorem exercise_3_10_separate :
    (∀ p₁ p₂ x y, BdOptimal (bdAdd 4 1) bdAllAvail (bdUnb p₁ p₂) x →
      BdOptimal (bdAdd 3 2) bdAllAvail (bdUnb p₁ p₂) y → bdUnb p₁ p₂ x + bdUnb p₁ p₂ y ≤ 8) ∧
    BdOptimal (bdAdd 4 1) bdAllAvail (bdUnb 3 1) (true, true) ∧
    BdOptimal (bdAdd 3 2) bdAllAvail (bdUnb 3 1) (true, true) ∧
    bdUnb 3 1 (true, true) + bdUnb 3 1 (true, true) = 8 := by
  refine ⟨fun p₁ p₂ x y hx hy => ?_, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩, by norm_num [bdUnb]⟩
  · have h1 := exercise_3_10_film1 hx hy
    have h2 := exercise_3_10_hint_film2.1 p₁ p₂ x y hx hy
    simp only [bdUnb]
    linarith
  · rintro ⟨_ | _, _ | _⟩ _ <;> norm_num [bdAdd, bdUnb]
  · rintro ⟨_ | _, _ | _⟩ _ <;> norm_num [bdAdd, bdUnb]

/-- **Exercise 3.10** (Tirole, p. 160). The film producer wants to bundle: separate sales earn
at most 8, whereas the bundle at `5` (each theater's total willingness to pay) is bought by
both theaters, earning `2 × 5 = 10`. -/
theorem exercise_3_10 :
    (∀ p₁ p₂ x y, BdOptimal (bdAdd 4 1) bdAllAvail (bdUnb p₁ p₂) x →
      BdOptimal (bdAdd 3 2) bdAllAvail (bdUnb p₁ p₂) y → bdUnb p₁ p₂ x + bdUnb p₁ p₂ y ≤ 8) ∧
    BdOptimal (bdAdd 4 1) bdPureAvail (bdTariff 0 0 5) (true, true) ∧
    BdOptimal (bdAdd 3 2) bdPureAvail (bdTariff 0 0 5) (true, true) ∧
    bdTariff 0 0 5 (true, true) + bdTariff 0 0 5 (true, true) = 10 := by
  refine ⟨exercise_3_10_separate.1, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, by norm_num [bdTariff]⟩ <;>
    rintro ⟨_ | _, _ | _⟩ h <;> simp_all [bdPureAvail, bdAdd, bdTariff] <;> norm_num at *

/-- **Exercise 3.10, strict version** (Tirole, p. 160): at the bundle price `9/2` both theaters
strictly prefer to buy, so every optimal choice earns `9 > 8`. -/
theorem exercise_3_10_strict {x y : BdBasket}
    (hx : BdOptimal (bdAdd 4 1) bdPureAvail (bdTariff 0 0 (9 / 2)) x)
    (hy : BdOptimal (bdAdd 3 2) bdPureAvail (bdTariff 0 0 (9 / 2)) y) :
    bdTariff 0 0 (9 / 2) x + bdTariff 0 0 (9 / 2) y = 9 := by
  have hx2 := hx.2 (true, true) rfl
  have hy2 := hy.2 (true, true) rfl
  obtain ⟨hxa, -⟩ := hx
  obtain ⟨hya, -⟩ := hy
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
    simp_all [bdPureAvail, bdAdd, bdTariff] <;> norm_num at *

/-- **Exercise 3.10, upper bound** (Tirole, p. 160): under any tariff with `T(∅) = 0` and
nothing always available, optimal choices of the two theaters pay at most their total
valuations `5 + 5 = 10`; so the bundle at `5` is optimal among all selling schemes. -/
theorem exercise_3_10_upper {avail : BdBasket → Prop} {T : BdBasket → ℝ}
    (h0 : avail (false, false)) (hT0 : T (false, false) = 0) {x y : BdBasket}
    (hx : BdOptimal (bdAdd 4 1) avail T x) (hy : BdOptimal (bdAdd 3 2) avail T y) :
    T x + T y ≤ 10 := by
  have hx0 := hx.2 _ h0
  have hy0 := hy.2 _ h0
  have hvx : bdAdd 4 1 x ≤ 5 := by
    rcases x with ⟨_ | _, _ | _⟩ <;> norm_num [bdAdd]
  have hvy : bdAdd 3 2 y ≤ 5 := by
    rcases y with ⟨_ | _, _ | _⟩ <;> norm_num [bdAdd]
  have e1 : bdAdd 4 1 (false, false) = 0 := by norm_num [bdAdd]
  have e2 : bdAdd 3 2 (false, false) = 0 := by norm_num [bdAdd]
  rw [hT0, e1] at hx0
  rw [hT0, e2] at hy0
  linarith

end TIO.PriceDiscrimination
