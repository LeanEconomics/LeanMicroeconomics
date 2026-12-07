/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORBargainingGames.Rubinstein
import MWGWelfareBargaining.RubinsteinGame

/-!
# Split-the-pie: sufficient conditions for A4, Example 125.1, delay costs (O&R pp. 122, 125)

O&R Chapter 7, §7.3.1 (pp. 122, 125): split-the-pie instances of Proposition 122.1 and the
bridges to MWG.

* Split-the-pie games (`PieDesirable`) satisfy A1, A3 and the frontier hypothesis; with
  `IsSplitThePiePref` also A2 and the standing hypotheses of `proposition_122_1`
  (`splitThePie_rubinsteinHyp`, `splitThePie_spe_iff`). Different `δᵢ` are reduced to a common
  discount factor (`splitThePieGame_commonRep`).
* **Example 125.1** (`example_125_1`): the pair `(x*, y*)`, its formulas, A1-A4 and the unique
  SPE; `a*`, `b*` are MWG's `xstar` (`example_125_1_xstar`).
* **Bridge to MWG Chapter 9**: strategies are translated both ways (`toMWG`, `toOR`,
  `toOR_toMWG`) and O&R subgame perfection is MWG's `IsSPNE`
  (`isSubgamePerfect_iff_isSPNE_toMWG`, via `rubinstein_isSPNE` and `exercise_9_B_12`).
* **Bridge to MWG Chapter 22**: a common `δ` and concave utilities `wᵢ` (`concPieGame`): (122.2)
  is MWG's `IsStationary`, A4 follows from `exercise_22_E_11a`, and O&R subgame perfection is
  `UIsSPNE` (`isSubgamePerfect_iff_uIsSPNE_toMWG`, via `uSPNE_unique`).
* **Claims 7.3.c, 7.3.d** (p. 122), sufficient conditions for A4: increasing loss to delay
  (`claim_7_3_c`); a concave frontier with preferences `δᵢᵗxᵢ` (`claim_7_3_d`, corrected:
  the printed condition omits that the frontier reaches the axis, `claim_7_3_d_printed_false`).
* **Claim 7.3.t** (p. 125), per-period costs `xᵢ − cᵢt` (`D` ranked worst, our choice): A2 and A4
  fail (`claim_7_3_t`); "many pairs if `c₁ = c₂`" needs `c < 1` (`claim_7_3_t_printed_false`).
* **Exercise 125.2(a)** (`exercise_125_2_a`): for `c₁ < c₂` and `c₁ ≤ 1` the SPE is unique
  and is the stationary profile with `x* = (1, 0)`, `y* = (1 − c₁, c₁)`.
* **Exercise 125.2(b)** (`exercise_125_2_b`): for `c₁ = c₂ = c < 1` infinitely many SPE outcomes,
  and for `c ≤ 1/3` an SPE with agreement delayed to period 1 (`costDelay_isSubgamePerfect`).
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Filter Topology

/-! ### Split-the-pie games satisfy A1, A2, A3 and the frontier hypothesis -/

/-- Period-0 desirability of the pie: at period `0` each player ranks agreements by her own
share (the property of split-the-pie preferences used for A1, A3 and efficiency; it also holds
for the delay-cost preferences of Exercise 125.2). -/
def PieDesirable (G : AlternatingOffersGame Pie) : Prop :=
  ∀ i (x y : Pie), G.pref i (some (x, 0)) (some (y, 0)) ↔ y.1 i ≤ x.1 i

theorem pieDesirable_of_isSplitThePiePref {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) : PieDesirable G :=
  fun i x y => (hs i).pie_desirable x y 0

theorem pie_other_share (x : Pie) : x.1 1 = 1 - x.1 0 := by linarith [x.add_eq_one]

/-- Under period-0 desirability every division of the pie is efficient. -/
theorem PieDesirable.isEfficient {G : AlternatingOffersGame Pie} (hd : PieDesirable G)
    (x : Pie) : IsEfficient G x := by
  rintro ⟨y, hy⟩
  have h0 : x.1 0 < y.1 0 := not_le.mp fun h => (hy 0).2 ((hd 0 x y).mpr h)
  have h1 : x.1 1 < y.1 1 := not_le.mp fun h => (hy 1).2 ((hd 1 x y).mpr h)
  linarith [x.add_eq_one, y.add_eq_one]

/-- Under period-0 desirability A1 holds. -/
theorem PieDesirable.assumptionA1 {G : AlternatingOffersGame Pie} (hd : PieDesirable G) :
    AssumptionA1 G := fun x y hxy h =>
  hxy (pie_ext (le_antisymm ((hd 0 y x).mp (h 0).2) ((hd 0 x y).mp (h 0).1)))

/-- Under period-0 desirability A3 holds. -/
theorem PieDesirable.assumptionA3 {G : AlternatingOffersGame Pie} (hd : PieDesirable G) :
    AssumptionA3 G := by
  intro x _ y hyx h
  have h0 : x.1 0 ≤ y.1 0 := (hd 0 y x).mp (h 0)
  have h1 : x.1 1 ≤ y.1 1 := (hd 1 y x).mp (h 1)
  exact hyx (pie_ext (by linarith [x.add_eq_one, y.add_eq_one]))

/-- Under period-0 desirability every preference level is attained on the (whole) frontier. -/
theorem PieDesirable.frontierAttains {G : AlternatingOffersGame Pie} (hd : PieDesirable G) :
    FrontierAttains G := fun i z =>
  ⟨z, hd.isEfficient z, (G.isBargainingPref i).isPreference.refl _,
    (G.isBargainingPref i).isPreference.refl _⟩

/-- Giving the whole pie to `i` is giving nothing to the other player. -/
theorem pieOf_one_eq_pieOf_zero {i j : Fin 2} (hij : i ≠ j) : pieOf i 1 = pieOf j 0 := by
  apply pie_ext
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
  · exact absurd rfl hij
  · rw [pieOf_apply_self 0 zero_le_one le_rfl, pieOf_apply_other (by decide : (0 : Fin 2) ≠ 1),
      clamp01_of_mem le_rfl zero_le_one]
    norm_num
  · rw [pieOf_apply_self 0 le_rfl zero_le_one, pieOf_apply_other (by decide : (0 : Fin 2) ≠ 1),
      clamp01_of_mem zero_le_one le_rfl]
    norm_num
  · exact absurd rfl hij

/-- Split-the-pie satisfies A2 (O&R, p. 122): `bⁱ` gives the whole pie to `i`, and the other
player is indifferent between `(bⁱ, 1)`, `(bⁱ, 0)` and `D`. -/
theorem splitThePie_assumptionA2 {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) : AssumptionA2 G := by
  intro i
  refine ⟨pieOf i 1, fun x => ?_, fun j hji => ?_⟩
  · rw [(hs i).pie_desirable, pieOf_apply_self i zero_le_one le_rfl]
    exact x.le_one i
  · have hb := G.isBargainingPref j
    have hD : Indifferent (G.pref j) (some (pieOf i 1, 0)) none := by
      rw [pieOf_one_eq_pieOf_zero (Ne.symm hji)]
      exact ⟨(hs j).disagreement.2, (hs j).disagreement.1⟩
    refine ⟨⟨hb.isPreference.trans _ _ _ (hb.agree_pref_disagree _ 1) hD.2,
      hb.time_valuable _ 0⟩, hD⟩

/-- The set of divisions of the pie has two distinct members. -/
theorem nontrivial_pie : Nontrivial Pie :=
  ⟨⟨pieOf 0 0, pieOf 0 1, fun e => by
    have := congrArg (fun x : Pie => x.1 0) e
    simp only [pieOf_apply_self 0 le_rfl zero_le_one,
      pieOf_apply_self 0 zero_le_one le_rfl] at this
    norm_num at this⟩⟩

/-- The set of divisions of the pie is connected. -/
theorem preconnectedSpace_pie : PreconnectedSpace Pie :=
  isPreconnected_iff_preconnectedSpace.mp isConnected_pieSet.isPreconnected

/-- The standing hypotheses `RubinsteinHyp` of the proof of Proposition 122.1 hold for every
split-the-pie game with a continuous representation `δᵗ uᵢ(x)` (common `δ`, `D` valued `0`),
with best agreements `bⁱ = pieOf i 1`. -/
theorem splitThePie_rubinsteinHyp {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : Fin 2 → Pie → ℝ} (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    (hcont : ∀ i, Continuous (u i)) : RubinsteinHyp G δ u (fun i => pieOf i 1) := by
  have hd := pieDesirable_of_isSplitThePiePref hs
  have hz : ∀ i j : Fin 2, i ≠ j → u j (pieOf i 1) = 0 := fun i j hij => by
    rw [pieOf_one_eq_pieOf_zero hij]
    have h1 := (hrep j _ _).mp (hs j).disagreement.1
    have h2 := (hrep j _ _).mp (hs j).disagreement.2
    simp only [discVal_none, discVal_some, pow_zero, one_mul] at h1 h2
    exact le_antisymm h1 h2
  refine ⟨hδ0, hδ1, hrep, hcont, fun i x => ?_, hz 0 1 (by decide), hz 1 0 (by decide),
    hd.assumptionA3, preconnectedSpace_pie, hd.frontierAttains⟩
  rw [hd i, pieOf_apply_self i zero_le_one le_rfl]
  exact x.le_one i

/-- Proposition 122.1 for split-the-pie: given a continuous representation `δᵗ uᵢ(x)` with a
common `δ` (Fishburn and Rubinstein's theorem, a hypothesis) and A4 with the pair `(x*, y*)`,
the stationary profile is the unique subgame perfect equilibrium (`claim_7_3_s`). -/
theorem splitThePie_spe_iff {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : Fin 2 → Pie → ℝ} (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    (hcont : ∀ i, Continuous (u i)) (hA4 : AssumptionA4 G) {xstar ystar : Pie}
    (hp : IsRubinsteinPair G xstar ystar) (s : Profile (altOffersForm Pie).Strategy) :
    G.toExtensiveGame.IsSubgamePerfect s ↔ s = rubinsteinProfile G xstar ystar := by
  have hd := pieDesirable_of_isSplitThePiePref hs
  have : Nontrivial Pie := nontrivial_pie
  have : PreconnectedSpace Pie := preconnectedSpace_pie
  have hu := claim_7_3_s hδ0 hδ1 hrep hcont (splitThePie_assumptionA2 hs) hd.assumptionA3 hA4
    hd.frontierAttains hd.isEfficient
  have hR := rubinsteinProfile_isSubgamePerfect hd.assumptionA3 hp
  refine ⟨fun h => hu.unique h hR, fun h => h ▸ hR⟩

/-! ### A common discount factor for split-the-pie with different `δᵢ` -/

/-- The utility `wᵢ(xᵢ)` of player `i`'s own share is continuous on the pie. -/
theorem continuous_share_util {w : ℝ → ℝ} (hwc : ContinuousOn w (Set.Icc 0 1)) (i : Fin 2) :
    Continuous fun x : Pie => w (x.1 i) :=
  hwc.comp_continuous ((continuous_apply i).comp continuous_subtype_val)
    fun x => ⟨x.nonneg i, x.le_one i⟩

/-- The split-the-pie game `δᵢᵗ wᵢ(xᵢ)` (Example 120.1) with possibly different discount factors
has a continuous representation with the COMMON discount factor `δ₁` (O&R's rescaling, p. 119,
`claim_7_2_g_disagreement`): player 2's utility becomes `w₂(x₂)^{ln δ₁ / ln δ₂}`. -/
theorem splitThePieGame_commonRep (δ : Fin 2 → ℝ) (w : Fin 2 → ℝ → ℝ) (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hw : ∀ i, StrictMonoOn (w i) (Set.Icc 0 1))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) (hw0 : ∀ i, w i 0 = 0) :
    ∃ u : Fin 2 → Pie → ℝ,
      (∀ i, IsDiscountedRepD (δ 0) (u i) ((splitThePieGame δ w hδ0 hδ1 hw hwc hw0).pref i)) ∧
      ∀ i, Continuous (u i) := by
  have hu0 : ∀ x : Pie, 0 ≤ w 1 (x.1 1) := fun x => by
    rw [← hw0 1]
    exact (hw 1).monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨x.nonneg 1, x.le_one 1⟩ (x.nonneg 1)
  obtain ⟨h1, h1c⟩ := claim_7_2_g_disagreement (hδ0 1) (hδ1 1) (hδ0 0) (hδ1 0) hu0
    (splitPiePref_isDiscountedRepD (δ 1) (w 1) 1)
  refine ⟨fun i => if i = 0 then fun x => w 0 (x.1 0)
    else fun x => w 1 (x.1 1) ^ (Real.log (δ 0) / Real.log (δ 1)), fun i => ?_, fun i => ?_⟩
  · rcases fin_two_cases i with rfl | rfl
    · exact splitPiePref_isDiscountedRepD (δ 0) (w 0) 0
    · exact h1
  · rcases fin_two_cases i with rfl | rfl
    · exact continuous_share_util (hwc 0) 0
    · exact h1c (continuous_share_util (hwc 1) 1)

/-- The split-the-pie game `δᵢᵗ wᵢ(xᵢ)` has the split-the-pie properties of Example 120.1. -/
theorem splitThePieGame_isSplitThePiePref (δ : Fin 2 → ℝ) (w : Fin 2 → ℝ → ℝ)
    (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) (hw : ∀ i, StrictMonoOn (w i) (Set.Icc 0 1))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) (hw0 : ∀ i, w i 0 = 0) (i : Fin 2) :
    IsSplitThePiePref i ((splitThePieGame δ w hδ0 hδ1 hw hwc hw0).pref i) :=
  (example_120_1 (hδ0 i) (hδ1 i) (hw i) (hwc i) (hw0 i) i).2

/-- Proposition 122.1 for every split-the-pie game `δᵢᵗ wᵢ(xᵢ)` satisfying A4: the stationary
profile of the pair `(x*, y*)` is the unique subgame perfect equilibrium. No representation
hypothesis is needed (it is constructed by rescaling, `splitThePieGame_commonRep`). -/
theorem splitThePieGame_spe_iff (δ : Fin 2 → ℝ) (w : Fin 2 → ℝ → ℝ) (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hw : ∀ i, StrictMonoOn (w i) (Set.Icc 0 1))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) (hw0 : ∀ i, w i 0 = 0)
    (hA4 : AssumptionA4 (splitThePieGame δ w hδ0 hδ1 hw hwc hw0)) {xstar ystar : Pie}
    (hp : IsRubinsteinPair (splitThePieGame δ w hδ0 hδ1 hw hwc hw0) xstar ystar)
    (s : Profile (altOffersForm Pie).Strategy) :
    (splitThePieGame δ w hδ0 hδ1 hw hwc hw0).toExtensiveGame.IsSubgamePerfect s ↔
      s = rubinsteinProfile (splitThePieGame δ w hδ0 hδ1 hw hwc hw0) xstar ystar := by
  obtain ⟨u, hrep, hcont⟩ := splitThePieGame_commonRep δ w hδ0 hδ1 hw hwc hw0
  exact splitThePie_spe_iff (splitThePieGame_isSplitThePiePref δ w hδ0 hδ1 hw hwc hw0)
    (hδ0 0) (hδ1 0) hrep hcont hA4 hp s

/-! ### Example 125.1: linear split-the-pie with discount factors `δᵢ` -/

/-- The linear split-the-pie game of Example 125.1 (O&R, p. 125): `≿ᵢ` represented by
`δᵢᵗ xᵢ`. -/
noncomputable def linPieGame (δ : Fin 2 → ℝ) (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    AlternatingOffersGame Pie :=
  splitThePieGame δ (fun _ => id) hδ0 hδ1 (fun _ => strictMono_id.strictMonoOn _)
    (fun _ => continuous_id.continuousOn) (fun _ => rfl)

/-- `a* = (1 − δ₂)/(1 − δ₁δ₂)`, player 1's share in her own proposal (Example 125.1). -/
noncomputable def ex125a (δ : Fin 2 → ℝ) : ℝ := (1 - δ 1) / (1 - δ 0 * δ 1)

/-- `b* = (1 − δ₁)/(1 − δ₁δ₂)`, player 2's share in his own proposal (Example 125.1). -/
noncomputable def ex125b (δ : Fin 2 → ℝ) : ℝ := (1 - δ 0) / (1 - δ 0 * δ 1)

/-- `x* = (a*, 1 − a*)`. -/
noncomputable def ex125x (δ : Fin 2 → ℝ) : Pie := pieOf 0 (ex125a δ)

/-- `y* = (1 − b*, b*)`. -/
noncomputable def ex125y (δ : Fin 2 → ℝ) : Pie := pieOf 0 (1 - ex125b δ)

theorem one_sub_mul_pos' {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    0 < 1 - δ 0 * δ 1 := by
  nlinarith [hδ0 0, hδ0 1, hδ1 0, hδ1 1]

/-- The equations of Example 125.1: `1 − b* = δ₁a*`, `1 − a* = δ₂b*`, and `a*, b* ∈ (0, 1)`. -/
theorem ex125_eqs {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    1 - ex125b δ = δ 0 * ex125a δ ∧ 1 - ex125a δ = δ 1 * ex125b δ ∧
      0 < ex125a δ ∧ ex125a δ < 1 ∧ 0 < ex125b δ ∧ ex125b δ < 1 := by
  have hD := one_sub_mul_pos' hδ0 hδ1
  have a0 := hδ0 0
  have a1 := hδ0 1
  have b0 := hδ1 0
  have b1 := hδ1 1
  unfold ex125a ex125b
  refine ⟨?_, ?_, div_pos (by linarith) hD, (div_lt_one hD).mpr (by nlinarith),
    div_pos (by linarith) hD, (div_lt_one hD).mpr (by nlinarith)⟩
  · have hD2 : 1 - δ 1 * δ 0 ≠ 0 := by rw [mul_comm]; exact hD.ne'
    have hD1 : 1 - δ 0 * δ 1 ≠ 0 := hD.ne'
    field_simp
    ring
  · have hD2 : 1 - δ 1 * δ 0 ≠ 0 := by rw [mul_comm]; exact hD.ne'
    have hD1 : 1 - δ 0 * δ 1 ≠ 0 := hD.ne'
    field_simp
    ring

theorem linPieGame_rep {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) (i : Fin 2) :
    IsDiscountedRepD (δ i) (pieShare i) ((linPieGame δ hδ0 hδ1).pref i) :=
  splitPiePref_isDiscountedRepD (δ i) id i

theorem linPieGame_isSplitThePiePref {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (i : Fin 2) : IsSplitThePiePref i ((linPieGame δ hδ0 hδ1).pref i) :=
  splitThePieGame_isSplitThePiePref _ _ _ _ _ _ _ i

/-- Indifference under a representation is equality of the representing values. -/
theorem indifferent_iff_of_represents {α : Type*} {f : α → ℝ} {r : α → α → Prop}
    (hf : Represents f r) (a b : α) : Indifferent r a b ↔ f a = f b := by
  unfold Indifferent
  rw [hf, hf]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- In the linear game, `(x, 1) ∼ᵢ (y, 0)` iff `δᵢ xᵢ = yᵢ`. -/
theorem linPieGame_indiff {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) (i : Fin 2)
    (x y : Pie) : Indifferent ((linPieGame δ hδ0 hδ1).pref i) (some (x, 1)) (some (y, 0)) ↔
      δ i * x.1 i = y.1 i := by
  rw [indifferent_iff_of_represents (linPieGame_rep hδ0 hδ1 i)]
  simp [pieShare]

/-- **Example 125.1** (O&R, p. 125). In the split-the-pie game in which player `i`'s preferences
are represented by `δᵢᵗ xᵢ` (`δᵢ ∈ (0, 1)`), `x* = (a*, 1 − a*)` and `y* = (1 − b*, b*)` with
`1 − b* = δ₁a*`, `1 − a* = δ₂b*`, so `a* = (1 − δ₂)/(1 − δ₁δ₂)` and `b* = (1 − δ₁)/(1 − δ₁δ₂)`:
`(x*, y*)` is the unique pair of (efficient) agreements solving (122.2), A1-A4 hold, and the
stationary profile of Proposition 122.1 is the unique subgame perfect equilibrium. -/
theorem example_125_1 {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    1 - ex125b δ = δ 0 * ex125a δ ∧ 1 - ex125a δ = δ 1 * ex125b δ ∧
    IsRubinsteinPair (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ) ∧
    (∀ x y, IsRubinsteinPair (linPieGame δ hδ0 hδ1) x y → x = ex125x δ ∧ y = ex125y δ) ∧
    AssumptionA1 (linPieGame δ hδ0 hδ1) ∧ AssumptionA2 (linPieGame δ hδ0 hδ1) ∧
    AssumptionA3 (linPieGame δ hδ0 hδ1) ∧ AssumptionA4 (linPieGame δ hδ0 hδ1) ∧
    ∀ s : Profile (altOffersForm Pie).Strategy,
      (linPieGame δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s ↔
        s = rubinsteinProfile (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ) := by
  obtain ⟨e1, e2, ha0, ha1, hb0, hb1⟩ := ex125_eqs hδ0 hδ1
  have hs := linPieGame_isSplitThePiePref hδ0 hδ1
  have hd := pieDesirable_of_isSplitThePiePref hs
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply (a := ex125a δ) ha0.le ha1.le
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := 1 - ex125b δ) (by linarith) (by linarith)
  have hp : IsRubinsteinPair (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ) := by
    refine ⟨(linPieGame_indiff hδ0 hδ1 0 _ _).mpr ?_, (linPieGame_indiff hδ0 hδ1 1 _ _).mpr ?_,
      hd.isEfficient _, hd.isEfficient _⟩
    · simp only [ex125x, ex125y, hx0, hy0]
      linarith
    · simp only [ex125x, ex125y, hx1, hy1]
      linarith
  have huniq : ∀ x y, IsRubinsteinPair (linPieGame δ hδ0 hδ1) x y →
      x = ex125x δ ∧ y = ex125y δ := by
    intro x y h
    have q0 := (linPieGame_indiff hδ0 hδ1 0 _ _).mp h.1
    have q1 := (linPieGame_indiff hδ0 hδ1 1 _ _).mp h.2.1
    rw [pie_other_share x, pie_other_share y] at q1
    have hD := one_sub_mul_pos' hδ0 hδ1
    have hxa : x.1 0 = ex125a δ := by
      unfold ex125a
      rw [eq_div_iff hD.ne']
      nlinarith
    refine ⟨pie_ext ?_, pie_ext ?_⟩
    · simp only [ex125x, hx0, hxa]
    · simp only [ex125y, hy0]
      rw [← q0, hxa]
      linarith
  have hA4 : AssumptionA4 (linPieGame δ hδ0 hδ1) :=
    ⟨(ex125x δ, ex125y δ), hp, fun q hq => by
      obtain ⟨h1, h2⟩ := huniq q.1 q.2 hq
      rw [← h1, ← h2]⟩
  exact ⟨e1, e2, hp, huniq, hd.assumptionA1, splitThePie_assumptionA2 hs, hd.assumptionA3, hA4,
    splitThePieGame_spe_iff δ _ hδ0 hδ1 _ _ _ hA4 hp⟩

/-! ### Bridge to MWG Chapter 9 (`MWG.DynamicGames.BargainingGame`) -/

/-- The O&R proposals of an MWG bargaining history (the list of rejected offers to the
responder, most recent first): the offer `y` in period `t` is the division giving the responder
of period `t` the share `y` (truncated to `[0, 1]`). Histories in book order. -/
noncomputable def mwgPies : List ℝ → List Pie
  | [] => []
  | y :: h => mwgPies h ++ [pieOf (responderAt h.length) y]

@[simp] theorem length_mwgPies (h : List ℝ) : (mwgPies h).length = h.length := by
  induction h with
  | nil => rfl
  | cons y h ih => simp [mwgPies, ih]

/-- The proposal of an action (`Sum.inl x ↦ x`; responses are mapped to a default). -/
def proposalOf : Pie ⊕ Bool → Pie
  | Sum.inl x => x
  | Sum.inr _ => pieOf 0 0

/-- The response of an action (`Sum.inr b ↦ b`; proposals are mapped to `false`). -/
def responseOf : Pie ⊕ Bool → Bool
  | Sum.inl _ => false
  | Sum.inr b => b

/-- The MWG profile of an O&R split-the-pie profile: at the MWG history `h` the offer is the
responder's share in the O&R proposal after `mwgPies h`, and the response to the offer `y` is
the O&R response to the division giving the responder `y`. -/
noncomputable def toMWG (s : Profile (altOffersForm Pie).Strategy) :
    MWG.DynamicGames.BargainingProfile where
  prop h := (proposalOf ((altOffersForm Pie).act s (rounds (mwgPies h))
    (isNonterminal_rounds_of _ (pieOf 0 0)))).1 (responderAt h.length)
  resp h y := responseOf ((altOffersForm Pie).act s
    (rounds (mwgPies h) ++ [Sum.inl (pieOf (responderAt h.length) y)])
    (isNonterminal_rounds_propose _ _))

open MWG.DynamicGames.BargainingGame in
theorem proposerAt_eq_proposer (t : ℕ) : proposerAt t = proposer t := by
  by_cases h : Even t
  · simp [proposerAt, proposer, h, Nat.even_iff.mp h]
  · simp [proposerAt, proposer, h, Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)]

open MWG.DynamicGames.BargainingGame in
theorem responderAt_eq_other (t : ℕ) : responderAt t = other (proposer t) := by
  by_cases h : Even t
  · simp [responderAt, proposer, other, h, Nat.even_iff.mp h]
  · simp [responderAt, proposer, other, h, Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)]

/-- The responder's share determines the division. -/
theorem pieOf_share (x : Pie) (i : Fin 2) : pieOf i (x.1 i) = x := pieOf_self x i

/-- The responder's share of a truncated offer. -/
theorem pieOf_apply_clamp (i : Fin 2) (a : ℝ) : (pieOf i a).1 i = clamp01 a := by
  simp [pieOf]

/-- Extensionality for MWG bargaining profiles. -/
theorem bargainingProfile_ext {σ τ : MWG.DynamicGames.BargainingProfile}
    (hp : ∀ h, σ.prop h = τ.prop h) (hr : ∀ h y, σ.resp h y = τ.resp h y) : σ = τ := by
  cases σ
  cases τ
  congr 1
  · exact funext hp
  · exact funext fun h => funext (hr h)

open Classical in
/-- `toMWG` of the stationary profile of Proposition 122.1 in a game whose period-0 preferences
compare own shares is MWG's threshold profile with the equilibrium offers `c t` (the
responder's share in the period-`t` equilibrium proposal), provided these are positive. -/
theorem toMWG_rubinsteinProfile {G : AlternatingOffersGame Pie} (hd : PieDesirable G)
    (xstar ystar : Pie) {c : ℕ → ℝ}
    (hc : ∀ t, (eqProposal xstar ystar t).1 (responderAt t) = c t) (hc0 : ∀ t, 0 < c t) :
    toMWG (rubinsteinProfile G xstar ystar) = MWG.DynamicGames.BargainingGame.threshold c := by
  have hp : ∀ h : List ℝ, (toMWG (rubinsteinProfile G xstar ystar)).prop h = c h.length := by
    intro h
    simp only [toMWG]
    rw [rubinsteinProfile_act_rounds, length_mwgPies]
    exact hc h.length
  have hr : ∀ (h : List ℝ) (y : ℝ), (toMWG (rubinsteinProfile G xstar ystar)).resp h y =
      decide (c h.length ≤ y) := by
    intro h y
    simp only [toMWG]
    rw [rubinsteinProfile_act_propose, length_mwgPies]
    simp only [responseOf]
    rw [hd, pieOf_apply_clamp, hc]
    have h1 : c h.length ≤ 1 := by
      rw [← hc]
      exact Pie.le_one _ _
    by_cases hy0 : y < 0
    · have : clamp01 y = 0 := by simp [clamp01, hy0.le, min_eq_left (hy0.le.trans zero_le_one)]
      rw [this]
      have := hc0 h.length
      simp only [decide_eq_decide]
      constructor <;> intro <;> linarith
    by_cases hy1 : 1 < y
    · have : clamp01 y = 1 := by simp [clamp01, hy1.le]
      rw [this]
      simp only [decide_eq_decide]
      constructor <;> intro <;> linarith
    · rw [clamp01_of_mem (not_lt.mp hy0) (not_lt.mp hy1)]
  exact bargainingProfile_ext (fun h => hp h) (fun h y => hr h y)

/-- A profile of the bargaining game is determined by its actions at the histories of types I
and II. -/
theorem profile_ext_rounds {X : Type*} [Nonempty X] {s t : Profile (altOffersForm X).Strategy}
    (h1 : ∀ xs hn, (altOffersForm X).act s (rounds xs) hn = (altOffersForm X).act t (rounds xs) hn)
    (h2 : ∀ xs y hn, (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) hn =
      (altOffersForm X).act t (rounds xs ++ [Sum.inl y]) hn) : s = t := by
  have hact : ∀ (h : List (X ⊕ Bool)) (hh : (altOffersForm X).IsNonterminal h),
      (altOffersForm X).act s h hh = (altOffersForm X).act t h hh := by
    intro h hh
    rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
    · exact h1 xs hh
    · exact h2 xs y hh
  funext i
  refine (altOffersForm X).strategy_ext fun k hk hpk => ?_
  subst hpk
  exact hact k hk

/-- At a history of type I the action is a proposal. -/
theorem exists_act_rounds {X : Type*} (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (hn : (altOffersForm X).IsNonterminal (rounds xs)) :
    ∃ z, (altOffersForm X).act s (rounds xs) hn = Sum.inl z := by
  have hm := (altOffersForm X).act_mem s _ hn
  have ha : (altOffersForm X).act s (rounds xs) hn ∈ Set.range Sum.inl := by
    rw [← actionSet_rounds xs]
    exact hm
  obtain ⟨z, hz⟩ := ha
  exact ⟨z, hz.symm⟩

/-- At a history of type II the action is a response. -/
theorem exists_act_propose {X : Type*} (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (y : X) (hn : (altOffersForm X).IsNonterminal (rounds xs ++ [Sum.inl y])) :
    ∃ b, (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) hn = Sum.inr b := by
  have hm := (altOffersForm X).act_mem s _ hn
  have ha : (altOffersForm X).act s _ hn ∈ Set.range Sum.inr := by
    rw [← actionSet_rounds_propose xs y]
    exact hm
  obtain ⟨b, hb⟩ := ha
  exact ⟨b, hb.symm⟩

/-- Every sequence of proposals is `mwgPies h` for a history `h` of feasible offers. -/
theorem exists_mwgPies (xs : List Pie) :
    ∃ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) ∧ mwgPies h = xs := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨[], fun _ hy => absurd hy List.not_mem_nil, rfl⟩
  | append_singleton xs x ih =>
    obtain ⟨h, hv, he⟩ := ih
    refine ⟨x.1 (responderAt xs.length) :: h, fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x.nonneg _, x.le_one _⟩
      · exact hv y hy
    · have hl : h.length = xs.length := by rw [← he, length_mwgPies]
      simp only [mwgPies, he, hl, pieOf_share]

open Classical in
/-- A profile whose MWG translation makes the threshold offers `c t` (the responder's share in
the equilibrium proposal) and uses the threshold responses at every feasible history and
feasible offer is the stationary profile of Proposition 122.1. -/
theorem eq_rubinsteinProfile_of_toMWG {G : AlternatingOffersGame Pie} (hd : PieDesirable G)
    (xstar ystar : Pie) {c : ℕ → ℝ}
    (hc : ∀ t, (eqProposal xstar ystar t).1 (responderAt t) = c t)
    (s : Profile (altOffersForm Pie).Strategy)
    (hprop : ∀ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) → (toMWG s).prop h = c h.length)
    (hresp : ∀ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (toMWG s).resp h y = decide (c h.length ≤ y)) :
    s = rubinsteinProfile G xstar ystar := by
  have : Nonempty Pie := ⟨xstar⟩
  refine profile_ext_rounds (fun xs hn => ?_) (fun xs y hn => ?_)
  · obtain ⟨h, hv, rfl⟩ := exists_mwgPies xs
    rw [rubinsteinProfile_act_rounds]
    obtain ⟨z, hz⟩ := exists_act_rounds s _ hn
    have hp := hprop h hv
    simp only [toMWG] at hp
    rw [hz] at hp
    simp only [proposalOf] at hp
    rw [hz, length_mwgPies, ← pieOf_share z (responderAt h.length), hp, ← hc,
      pieOf_share]
  · obtain ⟨h, hv, rfl⟩ := exists_mwgPies xs
    rw [rubinsteinProfile_act_propose]
    obtain ⟨b, hb⟩ := exists_act_propose s _ _ hn
    have hr := hresp h hv (y.1 (responderAt h.length)) ⟨y.nonneg _, y.le_one _⟩
    simp only [toMWG, pieOf_share] at hr
    rw [hb] at hr
    simp only [responseOf] at hr
    rw [hb, hr, hd, length_mwgPies, hc]

/-- The MWG bargaining game corresponding to Example 125.1: `v = 1`, discount factors `δᵢ`,
infinite horizon. -/
noncomputable def linBargaining (δ : Fin 2 → ℝ) (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    MWG.DynamicGames.BargainingGame where
  v := 1
  δ := δ
  T := ⊤
  v_pos := one_pos
  δ_pos := hδ0
  δ_lt_one := hδ1

/-- **Example 125.1** and MWG's `xstar`: player 1's proposer share `a*` and player 2's proposer
share `b*` are MWG's `x₁ = v(1 − δ₂)/(1 − δ₁δ₂)`, `x₂ = v(1 − δ₁)/(1 − δ₂δ₁)` with `v = 1`. -/
theorem example_125_1_xstar {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    (linBargaining δ hδ0 hδ1).xstar 0 = ex125a δ ∧
      (linBargaining δ hδ0 hδ1).xstar 1 = ex125b δ := by
  refine ⟨?_, ?_⟩
  · simp [MWG.DynamicGames.BargainingGame.xstar, linBargaining, ex125a,
      MWG.DynamicGames.BargainingGame.other]
  · simp [MWG.DynamicGames.BargainingGame.xstar, linBargaining, ex125b,
      MWG.DynamicGames.BargainingGame.other, mul_comm]

/-- The equilibrium offers of Example 125.1 are MWG's `rubOffer t = δⱼ xⱼ` (`j` the responder):
the responder's share in the period-`t` equilibrium proposal. -/
theorem example_125_1_rubOffer {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
    (t : ℕ) : (eqProposal (ex125x δ) (ex125y δ) t).1 (responderAt t) =
      (linBargaining δ hδ0 hδ1).rubOffer t := by
  obtain ⟨e1, e2, ha0, ha1, hb0, hb1⟩ := ex125_eqs hδ0 hδ1
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply (a := ex125a δ) ha0.le ha1.le
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := 1 - ex125b δ) (by linarith) (by linarith)
  obtain ⟨xa, xb⟩ := example_125_1_xstar hδ0 hδ1
  unfold MWG.DynamicGames.BargainingGame.rubOffer
  rw [← responderAt_eq_other]
  by_cases h : Even t
  · simp only [eqProposal, responderAt, h, ↓reduceIte, ex125x, hx1, xb]
    exact e2
  · simp only [eqProposal, responderAt, h, ↓reduceIte, ex125y, hy0, xa]
    exact e1

/-- The equilibrium offers of Example 125.1 are positive. -/
theorem example_125_1_rubOffer_pos {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
    (t : ℕ) : 0 < (linBargaining δ hδ0 hδ1).rubOffer t :=
  mul_pos ((linBargaining δ hδ0 hδ1).δ_pos _) ((linBargaining δ hδ0 hδ1).xstar_mem _).2

/-- **Bridge** (O&R Example 125.1 ↔ MWG Exercise 9.B.12): the MWG translation of the unique
subgame perfect equilibrium of the O&R game `δᵢᵗ xᵢ` is MWG's Rubinstein profile
`threshold rubOffer`. -/
theorem toMWG_example_125_1 {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    toMWG (rubinsteinProfile (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ)) =
      MWG.DynamicGames.BargainingGame.threshold (linBargaining δ hδ0 hδ1).rubOffer :=
  toMWG_rubinsteinProfile (pieDesirable_of_isSplitThePiePref
    (linPieGame_isSplitThePiePref hδ0 hδ1)) _ _ (example_125_1_rubOffer hδ0 hδ1)
    (example_125_1_rubOffer_pos hδ0 hδ1)

/-- **Bridge: O&R SPE ⇔ MWG SPNE** (O&R §7.3, Example 125.1; MWG Definition 9.B.2 and
Exercise 9.B.12) for the linear split-the-pie game with discount factors `δᵢ`: an O&R strategy
profile is a subgame perfect equilibrium iff its MWG translation is a subgame perfect Nash
equilibrium of MWG's alternating-offer game (`v = 1`, `T = ∞`). Both sides have a unique
equilibrium (Example 125.1, Exercise 9.B.12), which correspond (`toMWG_example_125_1`); the
translation is injective (`toOR_toMWG`). -/
theorem isSubgamePerfect_iff_isSPNE_toMWG {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (s : Profile (altOffersForm Pie).Strategy) :
    (linPieGame δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s ↔
      (linBargaining δ hδ0 hδ1).IsSPNE (toMWG s) := by
  have hE := (example_125_1 hδ0 hδ1).2.2.2.2.2.2.2.2 s
  have hT : (linBargaining δ hδ0 hδ1).T = ⊤ := rfl
  constructor
  · intro hs
    rw [hE.mp hs, toMWG_example_125_1]
    exact (linBargaining δ hδ0 hδ1).rubinstein_isSPNE hT
  · intro hσ
    have hU := ((linBargaining δ hδ0 hδ1).exercise_9_B_12 hT).2 _ hσ
    refine hE.mpr (eq_rubinsteinProfile_of_toMWG (pieDesirable_of_isSplitThePiePref
      (linPieGame_isSplitThePiePref hδ0 hδ1)) _ _ (example_125_1_rubOffer hδ0 hδ1) s
      (fun h hv => (hU h hv).1) (fun h hv y hy => (hU h hv).2.1 y hy))

/-! ### From MWG profiles to O&R profiles -/

/-- The MWG history (offers to the responder, most recent first) of a sequence of O&R
proposals: each proposal is recorded as the share of the responder of its period. -/
def offersOf (xs : List Pie) : List ℝ :=
  xs.foldl (fun acc x => x.1 (responderAt acc.length) :: acc) []

theorem offersOf_concat (xs : List Pie) (x : Pie) :
    offersOf (xs ++ [x]) = x.1 (responderAt (offersOf xs).length) :: offersOf xs := by
  simp [offersOf, List.foldl_append]

@[simp] theorem length_offersOf (xs : List Pie) : (offersOf xs).length = xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih => simp [offersOf_concat, ih]

theorem mwgPies_offersOf (xs : List Pie) : mwgPies (offersOf xs) = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    simp only [offersOf_concat, mwgPies, ih, length_offersOf, pieOf_share]

/-- The offers recorded from O&R proposals are feasible (in `[0, 1]`). -/
theorem offersOf_mem (xs : List Pie) : ∀ y ∈ offersOf xs, y ∈ Set.Icc (0 : ℝ) 1 := by
  induction xs using List.reverseRecOn with
  | nil => exact fun _ hy => absurd hy List.not_mem_nil
  | append_singleton xs x ih =>
    intro y hy
    rw [offersOf_concat] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x.nonneg _, x.le_one _⟩
    · exact ih y hy

/-- On feasible histories `offersOf` inverts `mwgPies`. -/
theorem offersOf_mwgPies (h : List ℝ) (hv : ∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) :
    offersOf (mwgPies h) = h := by
  induction h with
  | nil => rfl
  | cons y h ih =>
    have hy := hv y (List.mem_cons_self ..)
    simp only [mwgPies, offersOf_concat, ih fun z hz => hv z (List.mem_cons_of_mem _ hz),
      pieOf_apply_self _ hy.1 hy.2]

/-- The proposals in an O&R history, in order. -/
def proposalsOf (h : List (Pie ⊕ Bool)) : List Pie := h.filterMap Sum.getLeft?

theorem proposalsOf_rounds (xs : List Pie) : proposalsOf (rounds xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold proposalsOf at ih ⊢
    simp only [rounds_cons, List.filterMap_cons, Sum.getLeft?_inl, Sum.getLeft?_inr, ih]

theorem proposalsOf_rounds_propose (xs : List Pie) (y : Pie) :
    proposalsOf (rounds xs ++ [Sum.inl y]) = xs ++ [y] := by
  rw [proposalsOf, List.filterMap_append, ← proposalsOf, proposalsOf_rounds]
  rfl

/-- The O&R profile of an MWG profile `σ`: after the proposals `xs` (period `t = |xs|`) the
proposer proposes the division giving the responder `σ`'s offer (truncated to `[0, 1]`) at the
MWG history of `xs`; after a further proposal `y` the responder responds as `σ` does to the offer
of his share `yⱼ`. -/
noncomputable def toOR (σ : MWG.DynamicGames.BargainingProfile) :
    Profile (altOffersForm Pie).Strategy :=
  altProfile (fun h => pieOf (responderAt (h.length / 2)) (σ.prop (offersOf (proposalsOf h))))
    (fun h => σ.resp (offersOf (proposalsOf h).dropLast)
      (((proposalsOf h).getLast?).elim 0 fun y => y.1 (responderAt (h.length / 2))))

theorem toOR_act_rounds (σ : MWG.DynamicGames.BargainingProfile) (xs : List Pie) (hn) :
    (altOffersForm Pie).act (toOR σ) (rounds xs) hn =
      Sum.inl (pieOf (responderAt xs.length) (σ.prop (offersOf xs))) := by
  rw [toOR, act_altProfile, altChoice_rounds, proposalsOf_rounds, length_rounds]
  congr 3
  omega

theorem toOR_act_propose (σ : MWG.DynamicGames.BargainingProfile) (xs : List Pie) (y : Pie)
    (hn) : (altOffersForm Pie).act (toOR σ) (rounds xs ++ [Sum.inl y]) hn =
      Sum.inr (σ.resp (offersOf xs) (y.1 (responderAt xs.length))) := by
  rw [toOR, act_altProfile, altChoice_propose, proposalsOf_rounds_propose]
  have h2 : (rounds xs ++ [(Sum.inl y : Pie ⊕ Bool)]).length / 2 = xs.length := by
    simp only [List.length_append, length_rounds, List.length_cons, List.length_nil]
    omega
  have h3 : (2 * xs.length + 1) / 2 = xs.length := by omega
  simp [h3]

/-- **Bridge**: translating an O&R profile to MWG and back recovers it (`toMWG` is injective). -/
theorem toOR_toMWG (s : Profile (altOffersForm Pie).Strategy) : toOR (toMWG s) = s := by
  have : Nonempty Pie := ⟨pieOf 0 0⟩
  refine profile_ext_rounds (fun xs hn => ?_) (fun xs y hn => ?_)
  · rw [toOR_act_rounds]
    obtain ⟨z, hz⟩ := exists_act_rounds s _ hn
    rw [hz]
    simp only [toMWG, mwgPies_offersOf, length_offersOf]
    rw [hz]
    simp only [pieOf_share]
    rfl
  · rw [toOR_act_propose]
    obtain ⟨b, hb⟩ := exists_act_propose s _ _ hn
    rw [hb]
    simp only [toMWG, mwgPies_offersOf, length_offersOf, pieOf_share]
    rw [hb]
    rfl

/-- **Bridge** (O&R Example 125.1 ↔ MWG Exercise 9.B.12): the O&R translation of every MWG
subgame perfect Nash equilibrium of the game `v = 1`, `δᵢ`, `T = ∞` is the unique subgame
perfect equilibrium of the O&R game `δᵢᵗ xᵢ`; in particular `toOR` of MWG's Rubinstein profile
is O&R's stationary profile. -/
theorem toOR_of_isSPNE {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
    {σ : MWG.DynamicGames.BargainingProfile} (hσ : (linBargaining δ hδ0 hδ1).IsSPNE σ) :
    toOR σ = rubinsteinProfile (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ) ∧
      (linPieGame δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect (toOR σ) := by
  have hU := ((linBargaining δ hδ0 hδ1).exercise_9_B_12 rfl).2 _ hσ
  have hd := pieDesirable_of_isSplitThePiePref (linPieGame_isSplitThePiePref hδ0 hδ1)
  have : Nonempty Pie := ⟨pieOf 0 0⟩
  have he : toOR σ = rubinsteinProfile (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ) := by
    refine profile_ext_rounds (fun xs hn => ?_) (fun xs y hn => ?_)
    · rw [toOR_act_rounds, rubinsteinProfile_act_rounds]
      have := (hU (offersOf xs) (offersOf_mem xs)).1
      rw [this]
      change Sum.inl (pieOf _ ((linBargaining δ hδ0 hδ1).rubOffer (offersOf xs).length)) = _
      rw [length_offersOf, ← example_125_1_rubOffer hδ0 hδ1, pieOf_share]
    · rw [toOR_act_propose, rubinsteinProfile_act_propose]
      have := (hU (offersOf xs) (offersOf_mem xs)).2.1 (y.1 (responderAt xs.length))
        ⟨y.nonneg _, y.le_one _⟩
      rw [this]
      change Sum.inr (decide ((linBargaining δ hδ0 hδ1).rubOffer (offersOf xs).length ≤ _)) = _
      rw [length_offersOf, hd, ← example_125_1_rubOffer hδ0 hδ1]
  exact ⟨he, he ▸ ((example_125_1 hδ0 hδ1).2.2.2.2.2.2.2.2 _).mpr rfl⟩

/-! ### Existence of a pair solving (122.2) -/

/-- Under the standing hypotheses of Proposition 122.1 (with two distinct agreements) a pair of
efficient agreements solving (122.2) exists: the utility `a = u₁(x*)` solves
`φ(a) = δ φ(δ a)` by the intermediate value theorem (the existence half of A4). -/
theorem exists_isRubinsteinPair {X : Type*} [TopologicalSpace X] [Nontrivial X]
    {G : AlternatingOffersGame X} {δ : ℝ} {u : Fin 2 → X → ℝ} {b : Fin 2 → X}
    (H : RubinsteinHyp G δ u b) : ∃ x y, IsRubinsteinPair G x y := by
  obtain ⟨P1, -, P3, -, P5, P6, P7, -⟩ := H.frontier_props
  have hB := H.best_pos 0
  have hC := H.best_pos 1
  have hδ0 := H.delta_pos
  have hδ1 := H.delta_lt_one
  have hδmem : ∀ a ∈ Set.Icc 0 (u 0 (b 0)), δ * a ∈ Set.Icc 0 (u 0 (b 0)) := fun a ha =>
    ⟨mul_nonneg hδ0.le ha.1, by nlinarith [ha.1, ha.2]⟩
  have hFc : ContinuousOn (fun a => frontierFn G u a - δ * frontierFn G u (δ * a))
      (Set.Icc 0 (u 0 (b 0))) :=
    P5.sub (continuousOn_const.mul (P5.comp (continuousOn_const.mul continuousOn_id)
      fun a ha => hδmem a ha))
  have hF0 : 0 ≤ frontierFn G u 0 - δ * frontierFn G u (δ * 0) := by
    rw [mul_zero, P7]
    nlinarith
  have hFB : frontierFn G u (u 0 (b 0)) - δ * frontierFn G u (δ * u 0 (b 0)) ≤ 0 := by
    rw [P6]
    have := (P3 (hδmem _ ⟨hB.le, le_rfl⟩)).1
    nlinarith
  obtain ⟨a, ha, hFa⟩ := intermediate_value_Icc' hB.le hFc ⟨hFB, hF0⟩
  simp only at hFa
  obtain ⟨x, hx, hxa, hφx⟩ := P1 a ha
  obtain ⟨y, hy, hya, hφy⟩ := P1 (δ * a) (hδmem a ha)
  refine ⟨x, y, ?_, ?_, hx, hy⟩
  · rw [indifferent_iff_of_represents (H.rep 0)]
    simp only [discVal_some, pow_one, pow_zero, one_mul]
    rw [hxa, hya]
  · rw [indifferent_iff_of_represents (H.rep 1)]
    simp only [discVal_some, pow_one, pow_zero, one_mul]
    rw [← hφx, ← hφy]
    linarith

/-! ### Claim 7.3.c: increasing loss to delay implies A4 -/

/-- "Increasing loss to delay" (O&R, §7.3.1, p. 122) for player `i` of a split-the-pie game:
`xᵢ − fᵢ(x)ᵢ` is (strictly) increasing in `xᵢ`, where `fᵢ(x)` is the agreement with
`(fᵢ(x), 0) ∼ᵢ (x, 1)`. Stated without assuming `fᵢ(x)` exists: for any `z`, `z'` with
`(z, 0) ∼ᵢ (x, 1)` and `(z', 0) ∼ᵢ (y, 1)`, `xᵢ < yᵢ` implies `xᵢ − zᵢ < yᵢ − z'ᵢ`. -/
def IncreasingLossToDelay (G : AlternatingOffersGame Pie) (i : Fin 2) : Prop :=
  ∀ x y z z' : Pie, Indifferent (G.pref i) (some (z, 0)) (some (x, 1)) →
    Indifferent (G.pref i) (some (z', 0)) (some (y, 1)) → x.1 i < y.1 i →
      x.1 i - z.1 i < y.1 i - z'.1 i

/-- Increasing loss to delay makes the pair solving (122.2) unique (the uniqueness half of A4).
Only period-0 desirability, stationarity (C3) and transitivity are used. -/
theorem isRubinsteinPair_unique_of_increasingLoss {G : AlternatingOffersGame Pie}
    (hd : PieDesirable G) (hL : ∀ i, IncreasingLossToDelay G i) {x y x' y' : Pie}
    (h : IsRubinsteinPair G x y) (h' : IsRubinsteinPair G x' y') : x = x' ∧ y = y' := by
  have hb := G.isBargainingPref 0
  have key : ∀ {x y x' y' : Pie}, IsRubinsteinPair G x y → IsRubinsteinPair G x' y' →
      ¬x.1 0 < x'.1 0 := by
    intro x y x' y' h h' hlt
    have hx1 : ¬G.pref 0 (some (x, 1)) (some (x', 1)) := by
      rw [hb.stationary_same, hd 0]
      exact not_le.mpr hlt
    have hy : y.1 0 < y'.1 0 := by
      by_contra hle
      exact hx1 (hb.isPreference.trans _ _ _ h.1.1 (hb.isPreference.trans _ _ _
        ((hd 0 y y').mpr (not_lt.mp hle)) h'.1.2))
    have L0 := hL 0 x x' y y' ⟨h.1.2, h.1.1⟩ ⟨h'.1.2, h'.1.1⟩ hlt
    have hy1 : y'.1 1 < y.1 1 := by
      rw [pie_other_share y', pie_other_share y]
      linarith
    have L1 := hL 1 y' y x' x ⟨h'.2.1.2, h'.2.1.1⟩ ⟨h.2.1.2, h.2.1.1⟩ hy1
    rw [pie_other_share y', pie_other_share y, pie_other_share x', pie_other_share x] at L1
    linarith
  have he : x.1 0 = x'.1 0 :=
    le_antisymm (not_lt.mp (key h' h)) (not_lt.mp (key h h'))
  have hxx : x = x' := pie_ext he
  subst hxx
  refine ⟨rfl, pie_ext (le_antisymm ?_ ?_)⟩
  · exact (hd 0 y' y).mp (hb.isPreference.trans _ _ _ h'.1.2 h.1.1)
  · exact (hd 0 y y').mp (hb.isPreference.trans _ _ _ h.1.2 h'.1.1)

/-- **Claim** (O&R, §7.3.1, p. 122): in a split-the-pie game in which each player's preference
exhibits increasing loss to delay, A4 holds. The existence of the pair uses a continuous
representation `δᵗ uᵢ(x)` with a common `δ` (Fishburn and Rubinstein's theorem, a hypothesis
as in `RubinsteinHyp`) and the intermediate value theorem (`exists_isRubinsteinPair`); the
uniqueness uses only the preferences (`isRubinsteinPair_unique_of_increasingLoss`). -/
theorem claim_7_3_c {G : AlternatingOffersGame Pie} (hs : ∀ i, IsSplitThePiePref i (G.pref i))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {u : Fin 2 → Pie → ℝ}
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hL : ∀ i, IncreasingLossToDelay G i) : AssumptionA4 G := by
  have : Nontrivial Pie := nontrivial_pie
  have hd := pieDesirable_of_isSplitThePiePref hs
  obtain ⟨x, y, hp⟩ := exists_isRubinsteinPair (splitThePie_rubinsteinHyp hs hδ0 hδ1 hrep hcont)
  refine ⟨(x, y), hp, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := isRubinsteinPair_unique_of_increasingLoss hd hL hq hp
  exact Prod.ext h1 h2

/-- The linear preferences `δᵢᵗ xᵢ` exhibit increasing loss to delay: `fᵢ(x)ᵢ = δᵢxᵢ`, so the loss
`(1 − δᵢ)xᵢ` is increasing. -/
theorem linPieGame_increasingLoss {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
    (i : Fin 2) : IncreasingLossToDelay (linPieGame δ hδ0 hδ1) i := by
  intro x y z z' hz hz' hxy
  have e := (linPieGame_indiff hδ0 hδ1 i x z).mp ⟨hz.2, hz.1⟩
  have e' := (linPieGame_indiff hδ0 hδ1 i y z').mp ⟨hz'.2, hz'.1⟩
  rw [← e, ← e']
  nlinarith [hδ1 i]

/-- A concrete instance of the hypotheses of `claim_7_3_c`: the linear split-the-pie game of
Example 125.1 (with the rescaled common-`δ` representation). -/
theorem claim_7_3_c_instance {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    (∀ i, IsSplitThePiePref i ((linPieGame δ hδ0 hδ1).pref i)) ∧
    (∃ u : Fin 2 → Pie → ℝ, (∀ i, IsDiscountedRepD (δ 0) (u i) ((linPieGame δ hδ0 hδ1).pref i)) ∧
      ∀ i, Continuous (u i)) ∧
    (∀ i, IncreasingLossToDelay (linPieGame δ hδ0 hδ1) i) ∧
      AssumptionA4 (linPieGame δ hδ0 hδ1) := by
  obtain ⟨u, hrep, hcont⟩ := splitThePieGame_commonRep δ (fun _ => id) hδ0 hδ1
    (fun _ => strictMono_id.strictMonoOn _) (fun _ => continuous_id.continuousOn) (fun _ => rfl)
  exact ⟨linPieGame_isSplitThePiePref hδ0 hδ1, ⟨u, hrep, hcont⟩,
    linPieGame_increasingLoss hδ0 hδ1, claim_7_3_c (linPieGame_isSplitThePiePref hδ0 hδ1)
      (hδ0 0) (hδ1 0) hrep hcont (linPieGame_increasingLoss hδ0 hδ1)⟩

/-! ### Bridge to MWG Chapter 22: a common `δ` and concave utilities -/

theorem rubinsteinData_mono {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ) (i : Fin 2) :
    StrictMonoOn (w i) (Set.Icc 0 1) := by
  rcases fin_two_cases i with rfl | rfl
  · exact hD.mono₁
  · exact hD.mono₂

theorem rubinsteinData_zero {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ) (i : Fin 2) : w i 0 = 0 := by
  rcases fin_two_cases i with rfl | rfl
  · exact hD.zero₁
  · exact hD.zero₂

/-- Split-the-pie with a common discount factor `δ` and utilities `wᵢ` of the own share that
satisfy MWG's standing assumptions of Exercise 22.E.11 (`RubinsteinData`: strictly increasing,
concave, `wᵢ(0) = 0`) and are continuous: Example 120.1 with common `δ` and concave `wᵢ`. -/
noncomputable def concPieGame (w : Fin 2 → ℝ → ℝ) {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) : AlternatingOffersGame Pie :=
  splitThePieGame (fun _ => δ) w (fun _ => hD.δ_pos) (fun _ => hD.δ_lt_one)
    (rubinsteinData_mono hD) hwc (rubinsteinData_zero hD)

theorem concPieGame_rep {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) (i : Fin 2) :
    IsDiscountedRepD δ (fun x : Pie => w i (x.1 i)) ((concPieGame w hD hwc).pref i) :=
  splitPiePref_isDiscountedRepD δ (w i) i

/-- **Bridge** (O&R (122.2) ↔ MWG Exercise 22.E.11(a)): with `x* = (x, 1 − x)` and
`y* = (z, 1 − z)`, `(x*, y*)` solves (122.2) iff `(x, z)` is MWG's stationary configuration
(`u₂(1 − x) = δ u₂(1 − z)`, `u₁(z) = δ u₁(x)`). -/
theorem isRubinsteinPair_iff_isStationary {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) {x z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    IsRubinsteinPair (concPieGame w hD hwc) (pieOf 0 x) (pieOf 0 z) ↔
      MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 δ x z := by
  have hd := pieDesirable_of_isSplitThePiePref
    (splitThePieGame_isSplitThePiePref _ _ _ _ _ _ _ : ∀ i,
      IsSplitThePiePref i ((concPieGame w hD hwc).pref i))
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply hx.1 hx.2
  obtain ⟨hz0, hz1⟩ := pieOf_zero_apply hz.1 hz.2
  unfold IsRubinsteinPair MWG.WelfareBargaining.IsStationary
  rw [indifferent_iff_of_represents (concPieGame_rep hD hwc 0),
    indifferent_iff_of_represents (concPieGame_rep hD hwc 1)]
  simp only [discVal_some, pow_one, pow_zero, one_mul, hx0, hx1, hz0, hz1]
  constructor
  · rintro ⟨e0, e1, -, -⟩
    exact ⟨hz.1, hz.2, hx.1, hx.2, e1.symm, e0.symm⟩
  · rintro ⟨-, -, -, -, e1, e0⟩
    exact ⟨e0.symm, e1.symm, hd.isEfficient _, hd.isEfficient _⟩

/-- **Bridge** (O&R A4 ↔ MWG Exercise 22.E.11(a)): split-the-pie with a common `δ` and
continuous, strictly increasing, concave `wᵢ` with `wᵢ(0) = 0` satisfies A4: the pair exists
(`exercise_22_E_11a_exists`) and is unique (`exercise_22_E_11a`). This is the case of
Example 120.1 in which A4 follows from MWG's Chapter 22. -/
theorem concPieGame_assumptionA4 {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) :
    AssumptionA4 (concPieGame w hD hwc) := by
  obtain ⟨x, z, hst⟩ := MWG.WelfareBargaining.exercise_22_E_11a_exists hD (hwc 0) (hwc 1)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hst.2.2.1, hst.2.2.2.1⟩
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hst.1, hst.2.1⟩
  refine ⟨(pieOf 0 x, pieOf 0 z), (isRubinsteinPair_iff_isStationary hD hwc hx hz).mpr hst,
    fun q hq => ?_⟩
  obtain ⟨p, r⟩ := q
  have hp : p = pieOf 0 (p.1 0) := (pieOf_share p 0).symm
  have hr : r = pieOf 0 (r.1 0) := (pieOf_share r 0).symm
  have hpm : p.1 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨p.nonneg 0, p.le_one 0⟩
  have hrm : r.1 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨r.nonneg 0, r.le_one 0⟩
  change IsRubinsteinPair _ p r at hq
  rw [hp, hr] at hq
  obtain ⟨e1, e2⟩ := MWG.WelfareBargaining.exercise_22_E_11a hD
    ((isRubinsteinPair_iff_isStationary hD hwc hpm hrm).mp hq) hst
  rw [hp, hr, e1, e2]

/-- The MWG bargaining game with `v = 1`, common discount factor `δ`, infinite horizon. -/
noncomputable def concBargaining {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ) :
    MWG.DynamicGames.BargainingGame where
  v := 1
  δ := fun _ => δ
  T := ⊤
  v_pos := one_pos
  δ_pos := fun _ => hD.δ_pos
  δ_lt_one := fun _ => hD.δ_lt_one

/-- The equilibrium offers of the concave game are MWG's stationary offers `1 − s_p` (`s` the
proposer shares `stShares`). -/
theorem concPieGame_offer {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ) {x z : ℝ}
    (hst : MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 δ x z) (t : ℕ) :
    (eqProposal (pieOf 0 x) (pieOf 0 z) t).1 (responderAt t) =
      (concBargaining hD).v - MWG.WelfareBargaining.stShares (concBargaining hD) x z
        (MWG.DynamicGames.BargainingGame.proposer t) := by
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply (a := x) hst.2.2.1 hst.2.2.2.1
  obtain ⟨hz0, hz1⟩ := pieOf_zero_apply (a := z) hst.1 hst.2.1
  rw [← proposerAt_eq_proposer]
  by_cases h : Even t
  · simp only [eqProposal, responderAt, proposerAt, h, ↓reduceIte, hx1,
      MWG.WelfareBargaining.stShares]
    rfl
  · have e : (concBargaining hD).v = 1 := rfl
    simp [eqProposal, responderAt, proposerAt, h, hz0, MWG.WelfareBargaining.stShares, e]

/-- **Bridge** (O&R Proposition 122.1 ↔ MWG Exercise 22.E.11(c)): the MWG translation of the
stationary profile of the concave game is MWG's stationary profile `statProfile`. -/
theorem toMWG_concPieGame {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) {x z : ℝ}
    (hst : MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 δ x z) :
    toMWG (rubinsteinProfile (concPieGame w hD hwc) (pieOf 0 x) (pieOf 0 z)) =
      MWG.WelfareBargaining.statProfile (concBargaining hD)
        (MWG.WelfareBargaining.stShares (concBargaining hD) x z) := by
  have hd := pieDesirable_of_isSplitThePiePref
    (splitThePieGame_isSplitThePiePref _ _ _ _ _ _ _ : ∀ i,
      IsSplitThePiePref i ((concPieGame w hD hwc).pref i))
  obtain ⟨hz, hzx, hx⟩ := MWG.WelfareBargaining.stationary_interior hD hst
  refine toMWG_rubinsteinProfile hd _ _ (concPieGame_offer hD hst) fun t => ?_
  rw [← concPieGame_offer hD hst]
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply (a := x) hst.2.2.1 hst.2.2.2.1
  obtain ⟨hz0, hz1⟩ := pieOf_zero_apply (a := z) hst.1 hst.2.1
  by_cases h : Even t
  · simp only [eqProposal, responderAt, h, ↓reduceIte, hx1]
    linarith
  · simp only [eqProposal, responderAt, h, ↓reduceIte, hz0]
    exact hz

/-- A profile whose MWG translation's offers and responses at feasible histories are the
threshold ones has the threshold `toOR` image: `toOR σ` is the stationary profile. -/
theorem toOR_eq_rubinsteinProfile {G : AlternatingOffersGame Pie} (hd : PieDesirable G)
    (xstar ystar : Pie) {c : ℕ → ℝ}
    (hc : ∀ t, (eqProposal xstar ystar t).1 (responderAt t) = c t)
    {σ : MWG.DynamicGames.BargainingProfile}
    (hprop : ∀ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) → σ.prop h = c h.length)
    (hresp : ∀ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      σ.resp h y = decide (c h.length ≤ y)) :
    toOR σ = rubinsteinProfile G xstar ystar := by
  have : Nonempty Pie := ⟨xstar⟩
  refine profile_ext_rounds (fun xs hn => ?_) (fun xs y hn => ?_)
  · rw [toOR_act_rounds, rubinsteinProfile_act_rounds, hprop _ (offersOf_mem xs),
      length_offersOf, ← hc, pieOf_share]
  · rw [toOR_act_propose, rubinsteinProfile_act_propose,
      hresp _ (offersOf_mem xs) _ ⟨y.nonneg _, y.le_one _⟩, length_offersOf, hd, hc]

/-- In every MWG subgame perfect equilibrium of the concave game (utility payoffs, Exercise
22.E.11(c)), at every feasible history the offers and responses are the threshold ones: the
proposer offers `1 − s_p` and the responder accepts exactly the offers `y ≥ 1 − s_p`. MWG's
`uSPNE_unique` gives the offers and the acceptance of the equilibrium offer; the responses to
other offers follow from the one-shot conditions `u_accept_of_gt`, `u_reject_of_lt`. -/
theorem uIsSPNE_threshold {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) {x z : ℝ}
    (hst : MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 δ x z)
    {σ : MWG.DynamicGames.BargainingProfile}
    (hσ : MWG.WelfareBargaining.UIsSPNE (concBargaining hD) w σ) (h : List ℝ)
    (hv : ∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) :
    σ.prop h = 1 - MWG.WelfareBargaining.stShares (concBargaining hD) x z
        (MWG.DynamicGames.BargainingGame.proposer h.length) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, σ.resp h y = decide (1 - MWG.WelfareBargaining.stShares
        (concBargaining hD) x z (MWG.DynamicGames.BargainingGame.proposer h.length) ≤ y) := by
  set B := concBargaining hD
  have hT : B.T = ⊤ := rfl
  have hδ : B.δ 0 = B.δ 1 := rfl
  have hU := MWG.WelfareBargaining.uSPNE_unique w hT hδ hD hwc hst
  have hS := MWG.WelfareBargaining.stShares_spec w hδ hD hst
  obtain ⟨hprop, hacc, -, -⟩ := hU σ hσ h hv
  set p := MWG.DynamicGames.BargainingGame.proposer h.length
  set r := MWG.DynamicGames.BargainingGame.other p
  set c := B.v - MWG.WelfareBargaining.stShares B x z p
  have hl := B.live_of_top hT h.length
  have hv1 : B.v = 1 := rfl
  have hcm : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [((hS.1 p).1).2], by linarith [((hS.1 p).1).1]⟩
  -- the responder's discounted continuation is `u_r(c)`
  have hcont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      B.δ r * MWG.WelfareBargaining.uValue B w σ (y :: h) r = w r c := by
    intro y hy
    have hv' := B.validHist_cons hv hy
    obtain ⟨-, -, hval, -⟩ := hU σ hσ (y :: h) hv'
    have hpr : MWG.DynamicGames.BargainingGame.proposer (y :: h).length = r := by
      simp only [List.length_cons, MWG.DynamicGames.BargainingGame.proposer_succ]
      rfl
    rw [hpr] at hval
    rw [hval, ← hS.2 r, MWG.DynamicGames.BargainingGame.other_other]
  refine ⟨hprop, fun y hy => ?_⟩
  change σ.resp h y = decide (c ≤ y)
  have hmono := rubinsteinData_mono hD r
  rcases lt_trichotomy y c with hlt | heq | hgt
  · rw [MWG.WelfareBargaining.u_reject_of_lt w hσ hv hl hy (by
      rw [hcont y hy]; exact hmono hy hcm hlt)]
    exact (decide_eq_false (not_le.mpr hlt)).symm
  · subst heq
    rw [← hprop, hacc]
    exact (decide_eq_true le_rfl).symm
  · rw [MWG.WelfareBargaining.u_accept_of_gt w hσ hv hl hy (by
      rw [hcont y hy]; exact hmono hcm hy hgt)]
    exact (decide_eq_true hgt.le).symm

/-- **Bridge: O&R SPE ⇔ MWG SPNE with utility payoffs** (O&R Proposition 122.1 for split-the-pie
with common `δ` and concave `wᵢ`; MWG Exercise 22.E.11(c)): an O&R profile is a subgame perfect
equilibrium iff its MWG translation is a subgame perfect Nash equilibrium of MWG's game with
utility payoffs `δᵗ wᵢ(share)`; every MWG equilibrium translates back (`toOR`) to the unique O&R
equilibrium, the stationary profile of the stationary configuration `(x, z)`. -/
theorem isSubgamePerfect_iff_uIsSPNE_toMWG {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) {x z : ℝ}
    (hst : MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 δ x z)
    (s : Profile (altOffersForm Pie).Strategy) :
    ((concPieGame w hD hwc).toExtensiveGame.IsSubgamePerfect s ↔
      MWG.WelfareBargaining.UIsSPNE (concBargaining hD) w (toMWG s)) ∧
    ∀ σ, MWG.WelfareBargaining.UIsSPNE (concBargaining hD) w σ →
      toOR σ = rubinsteinProfile (concPieGame w hD hwc) (pieOf 0 x) (pieOf 0 z) := by
  have hs : ∀ i, IsSplitThePiePref i ((concPieGame w hD hwc).pref i) :=
    splitThePieGame_isSplitThePiePref _ _ _ _ _ _ _
  have hd := pieDesirable_of_isSplitThePiePref hs
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hst.2.2.1, hst.2.2.2.1⟩
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hst.1, hst.2.1⟩
  have hp := (isRubinsteinPair_iff_isStationary hD hwc hx hz).mpr hst
  have hE := splitThePie_spe_iff hs hD.δ_pos hD.δ_lt_one (concPieGame_rep hD hwc)
    (fun i => continuous_share_util (hwc i) i) (concPieGame_assumptionA4 hD hwc) hp
  have hT : (concBargaining hD).T = ⊤ := rfl
  have hback : ∀ σ, MWG.WelfareBargaining.UIsSPNE (concBargaining hD) w σ →
      toOR σ = rubinsteinProfile (concPieGame w hD hwc) (pieOf 0 x) (pieOf 0 z) :=
    fun σ hσ => toOR_eq_rubinsteinProfile hd _ _ (concPieGame_offer hD hst)
      (fun h hv => (uIsSPNE_threshold hD hwc hst hσ h hv).1)
      (fun h hv => (uIsSPNE_threshold hD hwc hst hσ h hv).2)
  refine ⟨⟨fun hs' => ?_, fun hσ => ?_⟩, hback⟩
  · rw [(hE s).mp hs', toMWG_concPieGame hD hwc hst]
    exact ((MWG.WelfareBargaining.exercise_22_E_11c w hT rfl hD hwc).2 x z hst).1
  · have := hback _ hσ
    rw [toOR_toMWG] at this
    exact (hE s).mpr this

/-- A concrete instance of the concave-utility hypotheses: linear utilities `wᵢ = id` with
`δ = 1/2` satisfy MWG's `RubinsteinData` and continuity, with stationary configuration
`(2/3, 1/3)`. -/
theorem concPieGame_instance :
    MWG.WelfareBargaining.RubinsteinData id id 1 (1 / 2) ∧
      (∀ _ : Fin 2, ContinuousOn (id : ℝ → ℝ) (Set.Icc 0 1)) ∧
      MWG.WelfareBargaining.IsStationary id id 1 (1 / 2) (2 / 3) (1 / 3) := by
  obtain ⟨hD, hst⟩ := MWG.WelfareBargaining.stationary_linear (m := 1) (δ := 1 / 2) one_pos
    (by norm_num) (by norm_num)
  refine ⟨hD, fun _ => continuousOn_id, ?_⟩
  convert hst using 1 <;> norm_num

/-! ### Claim 7.3.d: a concave Pareto frontier and linear preferences give A4 -/

/-- Player `i`'s coordinate `xᵢ` of an agreement `x ∈ S ⊆ ℝ²`. -/
def coordU (S : Set (ℝ × ℝ)) (i : Fin 2) (p : S) : ℝ := if i = 0 then p.1.1 else p.1.2

theorem coordU_zero (S : Set (ℝ × ℝ)) (p : S) : coordU S 0 p = p.1.1 := by simp [coordU]

theorem coordU_one (S : Set (ℝ × ℝ)) (p : S) : coordU S 1 p = p.1.2 := by simp [coordU]

theorem continuous_coordU (S : Set (ℝ × ℝ)) (i : Fin 2) : Continuous (coordU S i) := by
  rcases fin_two_cases i with rfl | rfl
  · rw [show coordU S 0 = fun p => p.1.1 from funext (coordU_zero S)]
    exact continuous_fst.comp continuous_subtype_val
  · rw [show coordU S 1 = fun p => p.1.2 from funext (coordU_one S)]
    exact continuous_snd.comp continuous_subtype_val

/-- The bargaining game on `S ⊆ ℝ²` in which player `i`'s preference is represented by
`δᵢᵗ xᵢ` (with `D` valued `0`); the coordinates must be nonnegative on `S` (C2). -/
noncomputable def coordGame (S : Set (ℝ × ℝ)) (δ : Fin 2 → ℝ) (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hnn : ∀ i (p : S), 0 ≤ coordU S i p) : AlternatingOffersGame S where
  pref i := UtilityPref (discVal (δ i) (coordU S i))
  isBargainingPref i := claim_7_2_f (hδ0 i) (hδ1 i) (continuous_coordU S i) (hnn i)
    (fun _ _ => Iff.rfl)

theorem coordGame_rep (S : Set (ℝ × ℝ)) (δ : Fin 2 → ℝ) (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hnn : ∀ i (p : S), 0 ≤ coordU S i p) (i : Fin 2) :
    IsDiscountedRepD (δ i) (coordU S i) ((coordGame S δ hδ0 hδ1 hnn).pref i) :=
  fun _ _ => Iff.rfl

/-- Slopes do not depend on the order of the two points. -/
theorem slope_symm (u v x y : ℝ) : (u - v) / (x - y) = (v - u) / (y - x) := by
  rw [← neg_sub v u, ← neg_sub y x, neg_div_neg_eq]

/-- For `g` strictly decreasing and concave on `[0, c]` with `g(c) = 0` and `δ₁, δ₂ ∈ (0, 1)`,
the equation `g(a) = δ₂ g(δ₁ a)` has at most one solution in `[0, c]`. (Chord slopes of a
concave function decrease: the slope over `[δ₁a, a]`, `(δ₂ − 1) g(δ₁a)/((1 − δ₁)a)`, is
decreasing in `a` only if `g(δ₁a)/a` is increasing, which `g` decreasing forbids.) -/
theorem concave_root_unique {g : ℝ → ℝ} {c d0 d1 : ℝ} (hc : 0 < c) (hd0 : 0 < d0)
    (hd0' : d0 < 1) (hd1' : d1 < 1) (hanti : StrictAntiOn g (Set.Icc 0 c))
    (hconc : ConcaveOn ℝ (Set.Icc 0 c) g) (hgc : g c = 0) {a a' : ℝ} (ha : a ∈ Set.Icc 0 c)
    (ha' : a' ∈ Set.Icc 0 c) (hr : g a = d1 * g (d0 * a)) (hr' : g a' = d1 * g (d0 * a')) :
    a = a' := by
  have hcm : c ∈ Set.Icc 0 c := ⟨hc.le, le_rfl⟩
  have hpos : ∀ b ∈ Set.Icc 0 c, b < c → 0 < g b := fun b hb hbc => by
    have := hanti hb hcm hbc
    rwa [hgc] at this
  have hmem : ∀ b ∈ Set.Icc 0 c, d0 * b ∈ Set.Icc 0 c := fun b hb =>
    ⟨mul_nonneg hd0.le hb.1, by nlinarith [hb.1, hb.2]⟩
  have key : ∀ {a a' : ℝ}, a ∈ Set.Icc 0 c → a' ∈ Set.Icc 0 c → g a = d1 * g (d0 * a) →
      g a' = d1 * g (d0 * a') → ¬a < a' := by
    intro a a' ha ha' hr hr' hlt
    have ha0 : 0 < a := by
      rcases ha.1.lt_or_eq with h | h
      · exact h
      · subst h
        have := hpos 0 ⟨le_rfl, hc.le⟩ hc
        rw [mul_zero] at hr
        nlinarith
    obtain ⟨p, hpd⟩ : ∃ p, p = d0 * a := ⟨_, rfl⟩
    obtain ⟨p', hpd'⟩ : ∃ p', p' = d0 * a' := ⟨_, rfl⟩
    rw [← hpd] at hr
    rw [← hpd'] at hr'
    have hp : p ∈ Set.Icc 0 c := hpd ▸ hmem a ha
    have hp' : p' ∈ Set.Icc 0 c := hpd' ▸ hmem a' ha'
    have hpa : p < a := by nlinarith
    have hpa' : p' < a' := by nlinarith
    have hpp : p < p' := by nlinarith
    have hgp' : 0 < g p' := hpos p' hp' (by linarith [ha'.2])
    have hgpp : g p' < g p := hanti hp hp' hpp
    have hf := hconc.neg
    have s1 := hf.secant_mono hp ha ha' hpa.ne' (by linarith) hlt.le
    have s2 := hf.secant_mono ha' hp hp' (by linarith) hpa'.ne hpp.le
    simp only [Pi.neg_apply] at s1 s2
    rw [slope_symm (-g p) (-g a') p a', slope_symm (-g p') (-g a') p' a'] at s2
    have s := s1.trans s2
    rw [div_le_div_iff₀ (by linarith) (by linarith), hr, hr'] at s
    have e1 : a' - p' = (1 - d0) * a' := by rw [hpd']; ring
    have e2 : a - p = (1 - d0) * a := by rw [hpd]; ring
    rw [e1, e2] at s
    have s' : ((1 - d1) * (1 - d0)) * (g p * a') ≤ ((1 - d1) * (1 - d0)) * (g p' * a) := by
      linarith
    have K := le_of_mul_le_mul_left s' (mul_pos (sub_pos.2 hd1') (sub_pos.2 hd0'))
    linarith [mul_lt_mul_of_pos_right hgpp (ha0.trans hlt), mul_lt_mul_of_pos_left hlt hgp']
  rcases lt_trichotomy a a' with h | h | h
  · exact absurd h (key ha ha' hr hr')
  · exact h
  · exact absurd h (key ha' ha hr' hr)

/-- **Claim** (O&R, §7.3.1, p. 122): if the Pareto frontier of `X ⊆ ℝ²` is the graph
`{x : x₂ = g(x₁)}` of a decreasing concave function and player `i`'s preference is represented
by `δᵢᵗ xᵢ`, then A4 holds. Hypotheses made precise: the frontier is the graph of `g` over
`[0, c]`, `g` strictly decreasing, concave and continuous there, with `g(c) = 0` (the graph
reaches the axis; without this A4 can fail, `claim_7_3_d_printed_false`). The pair is
`x* = (a, g(a))`, `y* = (δ₁a, g(δ₁a))` with `a` the unique root of `g(a) = δ₂ g(δ₁a)`. -/
theorem claim_7_3_d {S : Set (ℝ × ℝ)} {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hnn : ∀ i (p : S), 0 ≤ coordU S i p) {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hanti : StrictAntiOn g (Set.Icc 0 c)) (hconc : ConcaveOn ℝ (Set.Icc 0 c) g)
    (hgc : ContinuousOn g (Set.Icc 0 c)) (hgz : g c = 0)
    (hfront : ∀ x : S, IsEfficient (coordGame S δ hδ0 hδ1 hnn) x ↔
      x.1.1 ∈ Set.Icc 0 c ∧ x.1.2 = g x.1.1)
    (hgraph : ∀ a ∈ Set.Icc 0 c, (a, g a) ∈ S) : AssumptionA4 (coordGame S δ hδ0 hδ1 hnn) := by
  set G := coordGame S δ hδ0 hδ1 hnn
  have hrep : ∀ i, IsDiscountedRepD (δ i) (coordU S i) (G.pref i) := coordGame_rep S δ hδ0 hδ1 hnn
  have hind : ∀ i (x y : S), Indifferent (G.pref i) (some (x, 1)) (some (y, 0)) ↔
      δ i * coordU S i x = coordU S i y := fun i x y => by
    rw [indifferent_iff_of_represents (hrep i)]
    simp
  have hcm : c ∈ Set.Icc 0 c := ⟨hc.le, le_rfl⟩
  have hmem : ∀ b ∈ Set.Icc 0 c, δ 0 * b ∈ Set.Icc 0 c := fun b hb =>
    ⟨mul_nonneg (hδ0 0).le hb.1, by nlinarith [hb.1, hb.2, hδ1 0]⟩
  -- the pair conditions in coordinates
  have hpair : ∀ x y : S, IsRubinsteinPair G x y ↔
      (x.1.1 ∈ Set.Icc 0 c ∧ x.1.2 = g x.1.1) ∧ (y.1.1 ∈ Set.Icc 0 c ∧ y.1.2 = g y.1.1) ∧
        δ 0 * x.1.1 = y.1.1 ∧ δ 1 * y.1.2 = x.1.2 := by
    intro x y
    unfold IsRubinsteinPair
    rw [hind 0, hind 1, hfront, hfront, coordU_zero, coordU_zero, coordU_one, coordU_one]
    tauto
  -- existence by the intermediate value theorem
  have hF : ContinuousOn (fun a => g a - δ 1 * g (δ 0 * a)) (Set.Icc 0 c) :=
    hgc.sub (continuousOn_const.mul (hgc.comp (continuousOn_const.mul continuousOn_id)
      fun a ha => hmem a ha))
  have hg0 : 0 < g 0 := by
    have := hanti ⟨le_rfl, hc.le⟩ hcm hc
    rwa [hgz] at this
  have hgδ : 0 < g (δ 0 * c) := by
    have := hanti (hmem c hcm) hcm (by nlinarith [hδ1 0])
    rwa [hgz] at this
  have hFc0 : g c - δ 1 * g (δ 0 * c) ≤ 0 := by rw [hgz]; nlinarith [hδ0 1]
  have hF00 : 0 ≤ g 0 - δ 1 * g (δ 0 * 0) := by rw [mul_zero]; nlinarith [hδ1 1]
  obtain ⟨a, ha, hFa⟩ := intermediate_value_Icc' hc.le hF ⟨hFc0, hF00⟩
  simp only at hFa
  have hp : IsRubinsteinPair G ⟨(a, g a), hgraph a ha⟩
      ⟨(δ 0 * a, g (δ 0 * a)), hgraph _ (hmem a ha)⟩ :=
    (hpair _ _).mpr ⟨⟨ha, rfl⟩, ⟨hmem a ha, rfl⟩, rfl,
      show δ 1 * g (δ 0 * a) = g a by linarith⟩
  refine ⟨(_, _), hp, fun q hq => ?_⟩
  obtain ⟨⟨hq1, hq1g⟩, ⟨-, hq2g⟩, e0, e1⟩ := (hpair q.1 q.2).mp hq
  have hroot : g q.1.1.1 = δ 1 * g (δ 0 * q.1.1.1) := by
    rw [← hq1g, ← e1, hq2g, ← e0]
  have hqa : q.1.1.1 = a := concave_root_unique hc (hδ0 0) (hδ1 0) (hδ1 1) hanti hconc hgz
    hq1 ha hroot (by linarith)
  refine Prod.ext (Subtype.ext (Prod.ext hqa ?_)) (Subtype.ext (Prod.ext ?_ ?_))
  · rw [hq1g, hqa]
  · rw [← e0, hqa]
  · rw [hq2g, ← e0, hqa]

/-- The graph of `g(a) = 1 − a²` over `[0, 1]`. -/
def parabolaSet : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 1 - p.1 ^ 2}

theorem parabolaSet_nonneg (i : Fin 2) (p : parabolaSet) : 0 ≤ coordU parabolaSet i p := by
  obtain ⟨⟨a, b⟩, ⟨ha0, ha1⟩, hb⟩ := p
  rcases fin_two_cases i with rfl | rfl
  · simpa [coordU] using ha0
  · simp only [coordU, one_ne_zero, ↓reduceIte] at hb ⊢
    rw [hb]
    nlinarith

/-- The game on the parabola with `δ₁ = 1/2`, `δ₂ = 1/3`. -/
noncomputable def parabolaGame : AlternatingOffersGame parabolaSet :=
  coordGame parabolaSet ![1 / 2, 1 / 3] (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) parabolaSet_nonneg

/-- A concrete instance of the hypotheses of `claim_7_3_d`: the frontier `x₂ = 1 − x₁²` (strictly
decreasing and strictly concave on `[0, 1]`, reaching `0` at `1`) with `δ₁ = 1/2`, `δ₂ = 1/3`. -/
theorem claim_7_3_d_instance :
    StrictAntiOn (fun a : ℝ => 1 - a ^ 2) (Set.Icc 0 1) ∧
    ConcaveOn ℝ (Set.Icc 0 1) (fun a : ℝ => 1 - a ^ 2) ∧
    ContinuousOn (fun a : ℝ => 1 - a ^ 2) (Set.Icc 0 1) ∧
    (∀ x : parabolaSet, IsEfficient parabolaGame x ↔
      x.1.1 ∈ Set.Icc 0 1 ∧ x.1.2 = 1 - x.1.1 ^ 2) ∧
    (∀ a ∈ Set.Icc (0 : ℝ) 1, (a, 1 - a ^ 2) ∈ parabolaSet) ∧
    AssumptionA4 parabolaGame := by
  have hanti : StrictAntiOn (fun a : ℝ => 1 - a ^ 2) (Set.Icc 0 1) := fun a ha b _ hab => by
    simp only
    nlinarith [ha.1]
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) (fun a : ℝ => 1 - a ^ 2) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]
  have hcont : ContinuousOn (fun a : ℝ => 1 - a ^ 2) (Set.Icc 0 1) := by fun_prop
  have hrep : ∀ i, IsDiscountedRepD (![1 / 2, 1 / 3] i) (coordU parabolaSet i)
      (parabolaGame.pref i) := coordGame_rep _ _ _ _ _
  have hfront : ∀ x : parabolaSet, IsEfficient parabolaGame x ↔
      x.1.1 ∈ Set.Icc 0 1 ∧ x.1.2 = 1 - x.1.1 ^ 2 := by
    intro x
    refine ⟨fun _ => x.2, fun _ => ?_⟩
    rintro ⟨y, hy⟩
    have h0 := hy 0
    have h1 := hy 1
    unfold Strict at h0 h1
    rw [hrep, hrep] at h0 h1
    simp only [discVal_some, pow_zero, one_mul, coordU_zero, coordU_one, not_le] at h0 h1
    have hx : x.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.1.2 = 1 - x.1.1 ^ 2 := x.2
    have hy' : y.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.1.2 = 1 - y.1.1 ^ 2 := y.2
    rw [hx.2, hy'.2] at h1
    nlinarith [hx.1.1, h0.2]
  exact ⟨hanti, hconc, hcont, hfront, fun a ha => ⟨ha, rfl⟩,
    claim_7_3_d _ _ _ one_pos hanti hconc hcont (by norm_num) hfront fun a ha => ⟨ha, rfl⟩⟩

/-- The graph of `g(a) = 2 − a` over `[0, 1]`. -/
def lineSet : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 2 - p.1}

theorem lineSet_nonneg (i : Fin 2) (p : lineSet) : 0 ≤ coordU lineSet i p := by
  obtain ⟨⟨a, b⟩, ⟨ha0, ha1⟩, hb⟩ := p
  rcases fin_two_cases i with rfl | rfl
  · simpa [coordU] using ha0
  · simp only [coordU, one_ne_zero, ↓reduceIte] at hb ⊢
    rw [hb]
    linarith

/-- The game on the line `x₂ = 2 − x₁` with `δ₁ = δ₂ = 1/2`. -/
noncomputable def lineGame : AlternatingOffersGame lineSet :=
  coordGame lineSet (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num) lineSet_nonneg

/-- **Claim 7.3.d as printed is false** (O&R, p. 122): a Pareto frontier that is the graph of a
decreasing concave function and preferences `δᵢᵗ xᵢ` do not by themselves give A4. For `X` the
graph of `g(a) = 2 − a` over `[0, 1]` (every agreement efficient) and `δ₁ = δ₂ = 1/2` no pair of
agreements solves (122.2): it would need `2 − a = (1/2)(2 − a/2)`, i.e. `a = 4/3 ∉ [0, 1]`. The
missing condition is that the frontier reaches the axis (`g(c) = 0`, as A2 requires). -/
theorem claim_7_3_d_printed_false :
    StrictAntiOn (fun a : ℝ => 2 - a) (Set.Icc 0 1) ∧
    ConcaveOn ℝ (Set.Icc 0 1) (fun a : ℝ => 2 - a) ∧
    (∀ x : lineSet, IsEfficient lineGame x ↔ x.1.1 ∈ Set.Icc 0 1 ∧ x.1.2 = 2 - x.1.1) ∧
    ¬AssumptionA4 lineGame := by
  have hrep : ∀ i, IsDiscountedRepD (1 / 2) (coordU lineSet i) (lineGame.pref i) :=
    coordGame_rep _ _ _ _ _
  refine ⟨fun a _ b _ hab => by simp only; linarith,
    ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => by simp only [smul_eq_mul]; nlinarith⟩,
    fun x => ⟨fun _ => x.2, fun _ => ?_⟩, ?_⟩
  · rintro ⟨y, hy⟩
    have h0 := (hy 0)
    have h1 := (hy 1)
    unfold Strict at h0 h1
    rw [hrep, hrep] at h0 h1
    simp only [discVal_some, pow_zero, one_mul, coordU_zero, coordU_one, not_le] at h0 h1
    have hx : x.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.1.2 = 2 - x.1.1 := x.2
    have hy' : y.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.1.2 = 2 - y.1.1 := y.2
    rw [hx.2, hy'.2] at h1
    linarith [h0.2, h1.2]
  · rintro ⟨⟨x, y⟩, hp, -⟩
    have e0 := indiff_one_zero hrep hp.1
    have e1 := indiff_one_zero hrep hp.2.1
    rw [coordU_zero, coordU_zero] at e0
    rw [coordU_one, coordU_one] at e1
    have hx : x.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.1.2 = 2 - x.1.1 := x.2
    have hy : y.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.1.2 = 2 - y.1.1 := y.2
    rw [hx.2, hy.2] at e1
    linarith [hx.1.2]

/-! ### One-step cell lemmas for arbitrary profiles -/

/-- If at a history of type I the proposer proposes `z` and `z` is accepted, the cell is
`(z, t)`. -/
theorem cell_rounds_of_acts {X : Type*} (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (z : X) (hprop : (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs z) =
      Sum.inl z)
    (hacc : (altOffersForm X).act s (rounds xs ++ [Sum.inl z])
      (isNonterminal_rounds_propose xs z) = Sum.inr true) :
    cellFrom s (rounds xs) (rounds_mem xs) = some (z, xs.length) := by
  obtain ⟨x, hx, hc⟩ := cellFrom_rounds_eq s xs (isNonterminal_rounds_of xs z)
  rw [hprop, Sum.inl.injEq] at hx
  subst hx
  rw [hc]
  rcases cellFrom_propose_cases s xs z with ⟨_, h⟩ | ⟨hrej, _⟩
  · exact h
  · rw [hacc] at hrej
    exact absurd hrej (by simp)

/-- If after the proposal `y` the responder accepts iff `P`, and rejection leads to agreement on
`z'` in the next period, the cell after `y` is `(y, t)` or `(z', t + 1)` accordingly. -/
theorem cell_propose_of_acts {X : Type*} (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (y : X) (P : Prop) [Decidable P] (z' : X)
    (hresp : (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose xs y) = Sum.inr (decide P))
    (hnext : cellFrom s (rounds (xs ++ [y])) (rounds_mem _) = some (z', xs.length + 1)) :
    cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
      if P then some (y, xs.length) else some (z', xs.length + 1) := by
  rcases cellFrom_propose_cases s xs y with ⟨hacc, h⟩ | ⟨hrej, h⟩
  · rw [hresp, Sum.inr.injEq, decide_eq_true_iff] at hacc
    rw [h]
    simp only [hacc, ↓reduceIte]
  · rw [hresp, Sum.inr.injEq, decide_eq_false_iff_not] at hrej
    rw [h, hnext]
    simp only [hrej, ↓reduceIte]

/-! ### Linear delay costs (p. 125): the preferences -/

/-- The preference of player `i` with the per-period delay cost `c` (O&R, p. 125): agreement
`(x, t)` is valued `xᵢ − c t`. The book does not rank the disagreement event `D`; reading: since
"there is no upper bound on the total of these costs", `D` is worse than every agreement. -/
def costPref (c : ℝ) (i : Fin 2) : Option (Pie × ℕ) → Option (Pie × ℕ) → Prop
  | _, none => True
  | none, some _ => False
  | some (x, t), some (y, s) => y.1 i - c * s ≤ x.1 i - c * t

theorem costPref_none_right (c : ℝ) (i : Fin 2) (a : Option (Pie × ℕ)) :
    costPref c i a none := by
  cases a <;> simp [costPref]

theorem costPref_none_some (c : ℝ) (i : Fin 2) (q : Pie × ℕ) : ¬costPref c i none (some q) := by
  simp [costPref]

theorem costPref_some (c : ℝ) (i : Fin 2) (x y : Pie) (t s : ℕ) :
    costPref c i (some (x, t)) (some (y, s)) ↔ y.1 i - c * s ≤ x.1 i - c * t := Iff.rfl

/-- The delay-cost preferences satisfy C1-C4 (with `D` worst), so the delay-cost game is a
bargaining game of alternating offers. -/
theorem isBargainingPref_costPref {c : ℝ} (hc : 0 < c) (i : Fin 2) :
    IsBargainingPref (costPref c i) where
  isPreference := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | ⟨x, t⟩) (_ | ⟨y, s⟩) <;> simp only [costPref, true_or, or_true]
      exact le_total _ _
    · rintro (_ | ⟨x, t⟩) <;> simp [costPref]
    · intro a b d h1 h2
      rcases a with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, s⟩ <;> rcases d with _ | ⟨z, r⟩ <;>
        simp only [costPref] at h1 h2 ⊢
      linarith
  agree_pref_disagree _ _ := costPref_none_right c i _
  time_valuable x t := by
    rw [costPref_some]
    push_cast
    linarith
  time_valuable_strict x t _ := by
    refine ⟨?_, ?_⟩ <;> rw [costPref_some] <;> push_cast <;> linarith
  stationary_succ x y t := by
    rw [costPref_some, costPref_some]
    push_cast
    constructor <;> intro <;> linarith
  stationary_same x y t := by
    rw [costPref_some, costPref_some]
    push_cast
    constructor <;> intro <;> linarith
  continuous xn yn x y t s hx hy h := by
    rw [costPref_some]
    have hcont : Continuous fun p : Pie => p.1 i := (continuous_apply i).comp continuous_subtype_val
    exact le_of_tendsto_of_tendsto' (((hcont.tendsto y).comp hy).sub_const _)
      (((hcont.tendsto x).comp hx).sub_const _) fun n => (costPref_some c i _ _ _ _).mp (h n)

/-- The split-the-pie game with per-period delay costs `cᵢ > 0` (O&R, p. 125). -/
def costGame (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) : AlternatingOffersGame Pie where
  pref i := costPref (c i) i
  isBargainingPref i := isBargainingPref_costPref (hc i) i

theorem costGame_pref (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (i : Fin 2) (x y : Pie) (t s : ℕ) :
    (costGame c hc).pref i (some (x, t)) (some (y, s)) ↔ y.1 i - c i * s ≤ x.1 i - c i * t :=
  Iff.rfl

theorem costGame_pieDesirable (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) :
    PieDesirable (costGame c hc) := fun i x y => by
  rw [costGame_pref]
  push_cast
  constructor <;> intro <;> linarith

theorem costGame_indiff (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (i : Fin 2) (x y : Pie) :
    Indifferent ((costGame c hc).pref i) (some (x, 1)) (some (y, 0)) ↔
      y.1 i = x.1 i - c i := by
  unfold Indifferent
  rw [costGame_pref, costGame_pref]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · intro h
    constructor <;> linarith

/-- The pairs solving (122.2) in the delay-cost game: `y*₁ = x*₁ − c₁` and `x*₂ = y*₂ − c₂`. -/
theorem costGame_isRubinsteinPair_iff (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (x y : Pie) :
    IsRubinsteinPair (costGame c hc) x y ↔ y.1 0 = x.1 0 - c 0 ∧ x.1 1 = y.1 1 - c 1 := by
  unfold IsRubinsteinPair
  rw [costGame_indiff, costGame_indiff]
  have he := (costGame_pieDesirable c hc).isEfficient
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, he x, he y⟩⟩

/-- **Claim** (O&R, §7.3.1, p. 125): split-the-pie with per-period costs `cᵢ > 0` (payoff
`xᵢ − cᵢt`, `D` worst) is not covered by Proposition 122.1: `(x, 0) ≻ᵢ (x, 1)` for every
agreement, so A2 fails; if `c₁ ≠ c₂` no pair of agreements satisfies the two conditions of A4;
if `c₁ = c₂ = c` the pairs are exactly `y*₁ = x*₁ − c` with `x*₁ ≥ c`, so for `c < 1` there are
many (and A4 fails). -/
theorem claim_7_3_t (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) :
    (∀ i x, Strict ((costGame c hc).pref i) (some (x, 0)) (some (x, 1))) ∧
    ¬AssumptionA2 (costGame c hc) ∧
    (c 0 ≠ c 1 → ∀ x y, ¬IsRubinsteinPair (costGame c hc) x y) ∧
    (c 0 = c 1 → ∀ x y, IsRubinsteinPair (costGame c hc) x y ↔
      c 0 ≤ x.1 0 ∧ y.1 0 = x.1 0 - c 0) ∧
    (c 0 = c 1 → c 0 < 1 → ¬AssumptionA4 (costGame c hc)) := by
  have hrp := costGame_isRubinsteinPair_iff c hc
  have hiff : c 0 = c 1 → ∀ x y, IsRubinsteinPair (costGame c hc) x y ↔
      c 0 ≤ x.1 0 ∧ y.1 0 = x.1 0 - c 0 := fun he x y => by
    rw [hrp, pie_other_share x, pie_other_share y]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [y.nonneg 0], h1⟩
    · rintro ⟨-, h2⟩
      exact ⟨h2, by rw [← he]; linarith⟩
  refine ⟨fun i x => ⟨?_, ?_⟩, ?_, fun hne x y h => ?_, hiff, fun he h1 hA4 => ?_⟩
  · rw [costGame_pref]; push_cast; linarith [hc i]
  · rw [costGame_pref]; push_cast; linarith [hc i]
  · intro hA2
    obtain ⟨b, -, hb⟩ := hA2 0
    have := ((hb 1 (by decide)).1).1
    rw [costGame_pref] at this
    push_cast at this
    linarith [hc 1]
  · obtain ⟨h1, h2⟩ := (hrp x y).mp h
    rw [pie_other_share x, pie_other_share y] at h2
    exact hne (by linarith)
  · have hA : IsRubinsteinPair (costGame c hc) (pieOf 0 1) (pieOf 0 (1 - c 0)) := by
      rw [hiff he, (pieOf_zero_apply zero_le_one le_rfl).1,
        (pieOf_zero_apply (by linarith) (by linarith [hc 0])).1]
      exact ⟨h1.le, rfl⟩
    have hB : IsRubinsteinPair (costGame c hc) (pieOf 0 (c 0)) (pieOf 0 0) := by
      rw [hiff he, (pieOf_zero_apply (hc 0).le h1.le).1, (pieOf_zero_apply le_rfl zero_le_one).1]
      exact ⟨le_rfl, by ring⟩
    have e := hA4.unique (y₁ := (pieOf 0 1, pieOf 0 (1 - c 0))) (y₂ := (pieOf 0 (c 0), pieOf 0 0))
      hA hB
    simp only [Prod.mk.injEq] at e
    have := congrArg (fun x : Pie => x.1 0) e.1
    simp only [(pieOf_zero_apply zero_le_one le_rfl).1,
      (pieOf_zero_apply (hc 0).le h1.le).1] at this
    linarith

/-- **Claim 7.3.t as printed is false** (O&R, p. 125, "if `c₁ = c₂` then there are many such
pairs of agreements"): with `c₁ = c₂ = 2` there is no pair at all (a pair needs `x*₁ ≥ c`). -/
theorem claim_7_3_t_printed_false :
    ∀ x y, ¬IsRubinsteinPair (costGame (fun _ => 2) fun _ => two_pos) x y := by
  intro x y h
  have := ((claim_7_3_t _ fun _ => two_pos).2.2.2.1 rfl x y).mp h
  linarith [x.le_one 0, this.1]

/-! ### Exercise 125.2(a): `c₁ < c₂` -/

theorem even_facts {X : Type*} (x y : X) {n : ℕ} (h : Even n) :
    proposerAt n = 0 ∧ responderAt n = 1 ∧ eqProposal x y n = x ∧ eqProposal x y (n + 1) = y := by
  have h1 : ¬Even (n + 1) := by simpa [Nat.even_add_one] using h
  simp [proposerAt, responderAt, eqProposal, h, h1]

theorem odd_facts {X : Type*} (x y : X) {n : ℕ} (h : ¬Even n) :
    proposerAt n = 1 ∧ responderAt n = 0 ∧ eqProposal x y n = y ∧ eqProposal x y (n + 1) = x := by
  have h1 : Even (n + 1) := by simpa [Nat.even_add_one] using h
  simp [proposerAt, responderAt, eqProposal, h, h1]

theorem pieOf_zero_one : (pieOf 0 1).1 0 = 1 ∧ (pieOf 0 1).1 1 = 0 := by
  obtain ⟨h0, h1⟩ := pieOf_zero_apply (a := 1) zero_le_one le_rfl
  exact ⟨h0, by rw [h1]; ring⟩

/-- Player 2's equilibrium proposal in Exercise 125.2(a) is `pieOf 0 (1 − c₁)`, the division
giving player 1 the truncated share `max(0, 1 − c₁)`: `(1 − c₁, c₁)` if `c₁ ≤ 1`, and `(0, 1)`
if `c₁ > 1` (when `(1 − c₁, c₁)` is not a division of the pie). -/
theorem costYstar_apply {c0 : ℝ} (hc0 : 0 < c0) :
    (pieOf 0 (1 - c0)).1 0 = max 0 (1 - c0) ∧ (pieOf 0 (1 - c0)).1 1 = 1 - max 0 (1 - c0) := by
  have e : clamp01 (1 - c0) = max 0 (1 - c0) := by
    unfold clamp01
    rw [min_eq_left (by linarith)]
  exact ⟨(pieOf_apply_clamp 0 _).trans e, by rw [pie_other_share, (pieOf_apply_clamp 0 _).trans e]⟩

/-- Exercise 125.2(a), existence: for `c₁ < c₂` the stationary profile with `x* = (1, 0)` and
`y* = pieOf 0 (1 − c₁)` (`= (1 − c₁, c₁)` if `c₁ ≤ 1`, `(0, 1)` if `c₁ > 1`; player 1 always
proposes `(1, 0)` and accepts `y` iff `y₁ ≥ y*₁`; player 2 always proposes `y*` and accepts
every proposal) is a subgame perfect equilibrium. -/
theorem costA_isSubgamePerfect (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (h01 : c 0 < c 1) :
    (costGame c hc).toExtensiveGame.IsSubgamePerfect
      (rubinsteinProfile (costGame c hc) (pieOf 0 1) (pieOf 0 (1 - c 0))) := by
  classical
  have hc0 := hc 0
  have hc1 := hc 1
  obtain ⟨hx0, hx1⟩ := pieOf_zero_one
  obtain ⟨hy0, hy1⟩ := costYstar_apply hc0
  have hm0 := le_max_left 0 (1 - c 0)
  have hm1 := le_max_right 0 (1 - c 0)
  have hm2 : max 0 (1 - c 0) ≤ 1 := max_le zero_le_one (by linarith)
  have hm3 : max 0 (1 - c 0) = 0 ∨ max 0 (1 - c 0) = 1 - c 0 := max_choice _ _
  have : Nonempty Pie := ⟨pieOf 0 1⟩
  refine (exercise_123_1 (costGame c hc) _).mpr ?_
  intro h hh a ha
  rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y, rfl⟩ : ∃ y, a = Sum.inl y := by
      have : a ∈ (altOffersForm Pie).actionSet (rounds xs) := ha
      rw [actionSet_rounds] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hy.symm⟩
    change (costGame c hc).pref (altPlayer (rounds xs))
      (cellFrom (rubinsteinProfile (costGame c hc) _ _) (rounds xs) (rounds_mem xs))
      (cellFrom (rubinsteinProfile (costGame c hc) _ _) (rounds xs ++ [Sum.inl y]) ha)
    rw [altPlayer_rounds, rubinsteinProfile_cell_rounds, rubinsteinProfile_cell_propose]
    by_cases he : Even xs.length
    · obtain ⟨hp, hr, e0, e1⟩ := even_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      rw [hp, hr, e0, e1]
      split_ifs
      · rw [costGame_pref]
        linarith [y.le_one 0]
      · rw [costGame_pref]
        push_cast
        linarith
    · obtain ⟨hp, hr, e0, e1⟩ := odd_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      rw [hp, hr, e0, e1]
      split_ifs with hacc
      · rw [costGame_pref] at hacc ⊢
        simp only [Nat.cast_zero, mul_zero, sub_zero] at hacc
        linarith [pie_other_share y]
      · rw [costGame_pref]
        push_cast
        linarith
  · obtain ⟨b, rfl⟩ : ∃ b, a = Sum.inr b := by
      have : a ∈ (altOffersForm Pie).actionSet (rounds xs ++ [Sum.inl y]) := ha
      rw [actionSet_rounds_propose] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨b, hb.symm⟩
    change (costGame c hc).pref (altPlayer (rounds xs ++ [Sum.inl y]))
      (cellFrom (rubinsteinProfile (costGame c hc) _ _) (rounds xs ++ [Sum.inl y])
        (rounds_propose_mem xs y))
      (cellFrom (rubinsteinProfile (costGame c hc) _ _) (rounds xs ++ [Sum.inl y] ++ [Sum.inr b])
        ha)
    rw [altPlayer_rounds_propose, rubinsteinProfile_cell_propose,
      cellFrom_congr _ (by simp) ha (rounds_respond_mem xs y b)]
    have hr := ((costGame c hc).isBargainingPref (responderAt xs.length)).isPreference
    by_cases he : Even xs.length
    · obtain ⟨-, hrr, e0, e1⟩ := even_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      rw [hrr, e0]
      rw [hrr] at hr
      cases b
      · rw [cellFrom_reject, rubinsteinProfile_cell_rounds]
        simp only [List.length_append, List.length_cons, List.length_nil]
        rw [e1]
        split_ifs
        · rw [costGame_pref]
          push_cast
          linarith [y.nonneg 1]
        · exact hr.refl _
      · rw [cellFrom_accept]
        split_ifs with hacc
        · exact hr.refl _
        · exfalso
          refine hacc ?_
          rw [costGame_pref, hx1]
          simp only [Nat.cast_zero, mul_zero, sub_zero]
          exact y.nonneg 1
    · obtain ⟨-, hrr, e0, e1⟩ := odd_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      rw [hrr, e0]
      rw [hrr] at hr
      cases b
      · rw [cellFrom_reject, rubinsteinProfile_cell_rounds]
        simp only [List.length_append, List.length_cons, List.length_nil]
        rw [e1]
        split_ifs with hacc
        · rw [costGame_pref] at hacc ⊢
          simp only [Nat.cast_zero, mul_zero, sub_zero] at hacc
          push_cast
          linarith
        · exact hr.refl _
      · rw [cellFrom_accept]
        split_ifs with hacc
        · exact hr.refl _
        · rw [costGame_pref] at hacc ⊢
          simp only [Nat.cast_zero, mul_zero, sub_zero, not_le] at hacc
          rw [hy0] at hacc
          rw [e1, hx0]
          push_cast
          rcases hm3 with h | h
          · rw [h] at hacc
            linarith [y.nonneg 0]
          · rw [h] at hacc
            linarith

/-- In every SPE of the delay-cost game every history of type I leads to an agreement (`D` is
worst: the proposer can always offer the responder the whole pie, which he must accept). -/
theorem costSpe_some {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i}
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) (xs : List Pie) :
    ∃ x t, cellFrom s (rounds xs) (rounds_mem xs) = some (x, t) := by
  have hp := spe_propose_pref hs xs (pieOf (responderAt xs.length) 1)
  have hr := spe_respond_pref hs xs (pieOf (responderAt xs.length) 1) true
  rw [cellFrom_accept] at hr
  cases hcell : cellFrom s (rounds xs) (rounds_mem xs) with
  | some q => exact ⟨q.1, q.2, rfl⟩
  | none =>
    exfalso
    rw [hcell] at hp
    cases hw : cellFrom s (rounds xs ++ [Sum.inl (pieOf (responderAt xs.length) 1)])
        (rounds_propose_mem xs _) with
    | none =>
      rw [hw] at hr
      exact costPref_none_some (c (responderAt xs.length)) (responderAt xs.length)
        (pieOf (responderAt xs.length) 1, xs.length) hr
    | some q =>
      rw [hw] at hp
      exact costPref_none_some (c (proposerAt xs.length)) (proposerAt xs.length) q hp

/-- Exercise 125.2(a), lower bound: if player 2's payoff as proposer is at most `K` in every
subgame, then player 1's payoff as proposer is at least `1 − q` for every `q ∈ [0, 1]` with
`q > K − c₂` (she can offer player 2 the share `q`, which he must accept). -/
theorem costSpe_lower {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i}
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) {K : ℝ}
    (hK : ∀ ys : List Pie, ¬Even ys.length → ∀ x t,
      cellFrom s (rounds ys) (rounds_mem ys) = some (x, t) →
        x.1 1 - c 1 * ((t : ℝ) - ys.length) ≤ K)
    (xs : List Pie) (he : Even xs.length) (x : Pie) (t : ℕ)
    (hx : cellFrom s (rounds xs) (rounds_mem xs) = some (x, t)) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hqK : K - c 1 < q) : 1 - q ≤ x.1 0 - c 0 * ((t : ℝ) - xs.length) := by
  obtain ⟨hp0, hr1, -, -⟩ := even_facts (pieOf 0 0) (pieOf 0 0) he
  have hw1 : (pieOf 1 q).1 1 = q := pieOf_apply_self 1 hq0 hq1
  have hw0 : (pieOf 1 q).1 0 = 1 - q := by linarith [pie_other_share (pieOf 1 q)]
  have hprop := spe_propose_pref hs xs (pieOf 1 q)
  rw [hp0, hx] at hprop
  rcases cellFrom_propose_cases s xs (pieOf 1 q) with ⟨-, hacc⟩ | ⟨-, hrej⟩
  · rw [hacc, costGame_pref] at hprop
    linarith
  · exfalso
    obtain ⟨x', t', hx'⟩ := costSpe_some hs (xs ++ [pieOf 1 q])
    have hodd : ¬Even (xs ++ [pieOf 1 q]).length := by simp [Nat.even_add_one, he]
    have hb := hK _ hodd x' t' hx'
    have hresp := spe_respond_pref hs xs (pieOf 1 q) true
    rw [hr1, cellFrom_accept, hrej, hx', costGame_pref] at hresp
    simp only [List.length_append, List.length_cons, List.length_nil] at hb
    push_cast at hb
    linarith

/-- Exercise 125.2(a), upper bound: if player 1's payoff as proposer is at least `m` in every
subgame, player 2's payoff as proposer is at most `1 − m + c₁`. -/
theorem costSpe_upper {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i}
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) {m : ℝ}
    (hm : ∀ xs : List Pie, Even xs.length → ∀ x t,
      cellFrom s (rounds xs) (rounds_mem xs) = some (x, t) →
        m ≤ x.1 0 - c 0 * ((t : ℝ) - xs.length))
    (ys : List Pie) (ho : ¬Even ys.length) (x : Pie) (t : ℕ)
    (hx : cellFrom s (rounds ys) (rounds_mem ys) = some (x, t)) :
    x.1 1 - c 1 * ((t : ℝ) - ys.length) ≤ 1 - m + c 0 := by
  obtain ⟨-, hr0, -, -⟩ := odd_facts (pieOf 0 0) (pieOf 0 0) ho
  have hc0 := hc 0
  have hc1 := hc 1
  obtain ⟨y, -, hcy⟩ := cellFrom_rounds_eq s ys (isNonterminal_rounds_of ys x)
  have hev : Even (ys ++ [y]).length := by simp [Nat.even_add_one, ho]
  rcases cellFrom_propose_cases s ys y with ⟨-, hacc⟩ | ⟨-, hrej⟩
  · rw [hcy, hacc] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨x', t', hx'⟩ := costSpe_some hs (ys ++ [y])
    have hb := hm _ hev x' t' hx'
    have hresp := spe_respond_pref hs ys y false
    rw [hr0, hacc, cellFrom_reject, hx', costGame_pref] at hresp
    simp only [List.length_append, List.length_cons, List.length_nil] at hb
    push_cast at hb
    rw [pie_other_share, sub_self, mul_zero, sub_zero]
    linarith
  · rw [hcy, hrej] at hx
    have hb := hm _ hev x t hx
    have hle := le_of_cellFrom_rounds s _ hx
    simp only [List.length_append, List.length_cons, List.length_nil] at hb hle
    have hle' : (ys.length : ℝ) + 1 ≤ t := by exact_mod_cast hle
    push_cast at hb
    rw [pie_other_share]
    nlinarith [mul_nonneg hc1.le (by linarith : (0 : ℝ) ≤ t - ys.length),
      mul_nonneg hc0.le (by linarith : (0 : ℝ) ≤ t - (ys.length + 1))]

/-- Exercise 125.2(a), the key step: in every SPE, at every history at which player 1 proposes,
the outcome is immediate agreement on `(1, 0)`. Proof: `m`, the infimum of player 1's proposer
payoffs, satisfies `m ≥ min(1, m + (c₂ − c₁)/2)` (`costSpe_upper`, `costSpe_lower`), so `m ≥ 1`. -/
theorem costSpe_even {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i} (h01 : c 0 < c 1)
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) (xs : List Pie)
    (he : Even xs.length) :
    cellFrom s (rounds xs) (rounds_mem xs) = some (pieOf 0 1, xs.length) := by
  have hc0 := hc 0
  have hc1 := hc 1
  set S : Set ℝ := {v | ∃ xs : List Pie, Even xs.length ∧ ∃ x t,
    cellFrom s (rounds xs) (rounds_mem xs) = some (x, t) ∧
      v = x.1 0 - c 0 * ((t : ℝ) - xs.length)}
  have hK1 : ∀ ys : List Pie, ¬Even ys.length → ∀ x t,
      cellFrom s (rounds ys) (rounds_mem ys) = some (x, t) →
        x.1 1 - c 1 * ((t : ℝ) - ys.length) ≤ 1 := by
    intro ys _ x t hx
    have hle : (ys.length : ℝ) ≤ t := by exact_mod_cast le_of_cellFrom_rounds s ys hx
    nlinarith [x.le_one 1, mul_nonneg hc1.le (sub_nonneg.2 hle)]
  have hlow0 : ∀ v ∈ S, 0 ≤ v := by
    rintro v ⟨xs, he, x, t, hx, rfl⟩
    have := costSpe_lower hs hK1 xs he x t hx 1 zero_le_one le_rfl (by linarith)
    linarith
  have hne : S.Nonempty := by
    obtain ⟨x, t, hx⟩ := costSpe_some hs []
    exact ⟨_, [], by simp, x, t, hx, rfl⟩
  have hbdd : BddBelow S := ⟨0, fun v hv => hlow0 v hv⟩
  have hm : ∀ xs : List Pie, Even xs.length → ∀ x t,
      cellFrom s (rounds xs) (rounds_mem xs) = some (x, t) →
        sInf S ≤ x.1 0 - c 0 * ((t : ℝ) - xs.length) :=
    fun xs he x t hx => csInf_le hbdd ⟨xs, he, x, t, hx, rfl⟩
  have hm0 : 0 ≤ sInf S := le_csInf hne hlow0
  have hK := costSpe_upper hs hm
  have hm1 : 1 ≤ sInf S := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    have hd : 0 < c 1 - c 0 := by linarith
    have hq0 : 0 ≤ max 0 (1 - sInf S - (c 1 - c 0) / 2) := le_max_left _ _
    have hq1 : max 0 (1 - sInf S - (c 1 - c 0) / 2) ≤ 1 := max_le zero_le_one (by linarith)
    have hqK : 1 - sInf S + c 0 - c 1 < max 0 (1 - sInf S - (c 1 - c 0) / 2) :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hlow : ∀ v ∈ S, 1 - max 0 (1 - sInf S - (c 1 - c 0) / 2) ≤ v := by
      rintro v ⟨xs, he, x, t, hx, rfl⟩
      exact costSpe_lower hs hK xs he x t hx _ hq0 hq1 hqK
    have := le_csInf hne hlow
    rcases le_total 0 (1 - sInf S - (c 1 - c 0) / 2) with h | h
    · rw [max_eq_right h] at this
      linarith
    · rw [max_eq_left h] at this
      linarith
  obtain ⟨x, t, hx⟩ := costSpe_some hs xs
  have h1 := le_trans hm1 (hm xs he x t hx)
  have hle : (xs.length : ℝ) ≤ t := by exact_mod_cast le_of_cellFrom_rounds s xs hx
  have hx1 := x.le_one 0
  have hprod : c 0 * ((t : ℝ) - xs.length) ≤ 0 := by linarith
  have ht : (t : ℝ) ≤ xs.length := by nlinarith
  have hx0 : x.1 0 = 1 := by nlinarith [mul_nonneg hc0.le (sub_nonneg.2 hle)]
  have ht' : t = xs.length := le_antisymm (by exact_mod_cast ht) (by exact_mod_cast hle)
  rw [hx, ht', pie_ext (hx0.trans pieOf_zero_one.1.symm)]

/-- Exercise 125.2(a): in every SPE, at every history at which player 1 proposes, she proposes
`(1, 0)` and player 2 accepts it. -/
theorem costSpe_act_even {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i} (h01 : c 0 < c 1)
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) (xs : List Pie)
    (he : Even xs.length) (hn : (altOffersForm Pie).IsNonterminal (rounds xs)) :
    (altOffersForm Pie).act s (rounds xs) hn = Sum.inl (pieOf 0 1) ∧
      (altOffersForm Pie).act s (rounds xs ++ [Sum.inl (pieOf 0 1)])
        (isNonterminal_rounds_propose _ _) = Sum.inr true := by
  obtain ⟨y, hy, hcy⟩ := cellFrom_rounds_eq s xs hn
  have hE := costSpe_even h01 hs xs he
  rcases cellFrom_propose_cases s xs y with ⟨hacc, hcell⟩ | ⟨-, hrej⟩
  · rw [hcy, hcell] at hE
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hE
    subst hE
    exact ⟨hy, hacc⟩
  · rw [hcy, hrej] at hE
    have := le_of_cellFrom_rounds s _ hE
    simp at this

/-- Exercise 125.2(a): at a history at which player 2 proposes, player 1 accepts every `y` with
`y₁ > 1 − c₁` and rejects every `y` with `y₁ < 1 − c₁` (rejecting leads to `(1, 0)` next
period). -/
theorem costSpe_resp_odd {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i} (h01 : c 0 < c 1)
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) (xs : List Pie)
    (ho : ¬Even xs.length) (y : Pie) :
    (1 - c 0 < y.1 0 → (altOffersForm Pie).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose _ _) = Sum.inr true) ∧
    (y.1 0 < 1 - c 0 → (altOffersForm Pie).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose _ _) = Sum.inr false) := by
  obtain ⟨-, hr0, -, -⟩ := odd_facts (pieOf 0 0) (pieOf 0 0) ho
  have hev : Even (xs ++ [y]).length := by simp [Nat.even_add_one, ho]
  have hnext := costSpe_even h01 hs (xs ++ [y]) hev
  obtain ⟨hx0, -⟩ := pieOf_zero_one
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rcases cellFrom_propose_cases s xs y with ⟨hacc, -⟩ | ⟨-, hrej⟩
    · exact hacc
    · exfalso
      have hresp := spe_respond_pref hs xs y true
      rw [hr0, cellFrom_accept, hrej, hnext, costGame_pref] at hresp
      simp only [List.length_append, List.length_cons, List.length_nil] at hresp
      push_cast at hresp
      linarith
  · rcases cellFrom_propose_cases s xs y with ⟨-, hacc⟩ | ⟨hrej, -⟩
    · exfalso
      have hresp := spe_respond_pref hs xs y false
      rw [hr0, hacc, cellFrom_reject, hnext, costGame_pref] at hresp
      simp only [List.length_append, List.length_cons, List.length_nil] at hresp
      push_cast at hresp
      linarith
    · exact hrej

/-- Exercise 125.2(a): at every history at which player 2 proposes, he proposes
`y* = pieOf 0 (1 − c₁)` (`(1 − c₁, c₁)` if `c₁ ≤ 1`, `(0, 1)` if `c₁ > 1`), which player 1
accepts. -/
theorem costSpe_act_odd {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i} (h01 : c 0 < c 1)
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) (xs : List Pie)
    (ho : ¬Even xs.length) (hn : (altOffersForm Pie).IsNonterminal (rounds xs)) :
    (altOffersForm Pie).act s (rounds xs) hn = Sum.inl (pieOf 0 (1 - c 0)) ∧
      (altOffersForm Pie).act s (rounds xs ++ [Sum.inl (pieOf 0 (1 - c 0))])
        (isNonterminal_rounds_propose _ _) = Sum.inr true := by
  obtain ⟨hp1, -, -, -⟩ := odd_facts (pieOf 0 0) (pieOf 0 0) ho
  have hc0 := hc 0
  have hc1 := hc 1
  obtain ⟨hx0, hx1⟩ := pieOf_zero_one
  obtain ⟨hy0, -⟩ := costYstar_apply hc0
  have hm0 := le_max_left 0 (1 - c 0)
  have hm1 := le_max_right 0 (1 - c 0)
  have hm2 : max 0 (1 - c 0) < 1 := max_lt zero_lt_one (by linarith)
  have hresp := costSpe_resp_odd h01 hs xs ho
  -- every `q ∈ (max(0, 1 − c₁), 1]` offered to player 1 is accepted
  have hlow : ∀ q, max 0 (1 - c 0) < q → q ≤ 1 →
      (costGame c hc).pref 1 (cellFrom s (rounds xs) (rounds_mem xs))
        (some (pieOf 0 q, xs.length)) := by
    intro q hq hq1
    have hq0 : 0 ≤ q := by linarith
    have hp := spe_propose_pref hs xs (pieOf 0 q)
    rw [hp1] at hp
    have hacc := (hresp (pieOf 0 q)).1 (by rw [(pieOf_zero_apply hq0 hq1).1]; linarith)
    rcases cellFrom_propose_cases s xs (pieOf 0 q) with ⟨-, hcell⟩ | ⟨hrej, -⟩
    · rwa [hcell] at hp
    · rw [hacc] at hrej
      exact absurd hrej (by simp)
  obtain ⟨y, hy, hcy⟩ := cellFrom_rounds_eq s xs hn
  rcases cellFrom_propose_cases s xs y with ⟨hacc, hcell⟩ | ⟨-, hrej⟩
  · have hy0' : y.1 0 ≤ max 0 (1 - c 0) := by
      by_contra h
      have h' := not_le.mp h
      have hb := hlow ((y.1 0 + max 0 (1 - c 0)) / 2) (by linarith) (by linarith [y.le_one 0])
      rw [hcy, hcell, costGame_pref,
        (pieOf_zero_apply (by linarith) (by linarith [y.le_one 0])).2, pie_other_share y] at hb
      linarith
    have hyv : 1 - c 0 ≤ y.1 0 := by
      by_contra h
      rw [(hresp y).2 (not_le.mp h)] at hacc
      exact absurd hacc (by simp)
    have hyA : y = pieOf 0 (1 - c 0) := by
      refine pie_ext (le_antisymm (hy0'.trans_eq hy0.symm) ?_)
      rw [hy0]
      exact max_le (y.nonneg 0) hyv
    subst hyA
    exact ⟨hy, hacc⟩
  · exfalso
    have hev : Even (xs ++ [y]).length := by simp [Nat.even_add_one, ho]
    have hb := hlow 1 hm2 le_rfl
    rw [hcy, hrej, costSpe_even h01 hs (xs ++ [y]) hev, costGame_pref, hx1] at hb
    simp only [List.length_append, List.length_cons, List.length_nil] at hb
    push_cast at hb
    linarith

open Classical in
/-- **Exercise 125.2(a)** (O&R, p. 125). In split-the-pie with per-period costs `c₁ < c₂`
(payoff `xᵢ − cᵢt`, `D` worst), the subgame perfect equilibrium is unique, and it has the
structure of Proposition 122.1 with `x* = (1, 0)` and `y* = pieOf 0 (1 − c₁)`: it is the
stationary profile `rubinsteinProfile` of this pair (which solves the first equation of (122.2),
`(x*, 1) ∼₁ (y*, 0)`, but not the second). If `c₁ ≤ 1`, `y* = (1 − c₁, c₁)` as printed
(`exercise_125_2_a_le_one`); if `c₁ > 1` the printed `(1 − c₁, c₁)` is not a division of the
pie and `y* = (0, 1)` (`exercise_125_2_a_gt_one`, `exercise_125_2_a_printed_false`).
Explicitly, player 1 always proposes `(1, 0)` and accepts `y` iff `y₁ ≥ y*₁`; player 2 always
proposes `y*` and accepts every proposal (`exercise_125_2_a_structure`). -/
theorem exercise_125_2_a (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (h01 : c 0 < c 1)
    (s : Profile (altOffersForm Pie).Strategy) :
    (costGame c hc).toExtensiveGame.IsSubgamePerfect s ↔
      s = rubinsteinProfile (costGame c hc) (pieOf 0 1) (pieOf 0 (1 - c 0)) := by
  refine ⟨fun hs => ?_, fun h => h ▸ costA_isSubgamePerfect c hc h01⟩
  have : Nonempty Pie := ⟨pieOf 0 1⟩
  have hc0 := hc 0
  obtain ⟨hy0, hy1⟩ := costYstar_apply hc0
  have hm0 := le_max_left 0 (1 - c 0)
  have hm1 := le_max_right 0 (1 - c 0)
  have hm2 : max 0 (1 - c 0) ≤ 1 := max_le zero_le_one (by linarith)
  have hm3 : max 0 (1 - c 0) = 0 ∨ max 0 (1 - c 0) = 1 - c 0 := max_choice _ _
  obtain ⟨hx0, hx1⟩ := pieOf_zero_one
  refine profile_ext_rounds (fun xs hn => ?_) (fun xs y hn => ?_)
  · rw [rubinsteinProfile_act_rounds]
    by_cases he : Even xs.length
    · rw [(costSpe_act_even h01 hs xs he hn).1, (even_facts _ _ he).2.2.1]
    · rw [(costSpe_act_odd h01 hs xs he hn).1, (odd_facts _ _ he).2.2.1]
  · rw [rubinsteinProfile_act_propose]
    by_cases he : Even xs.length
    · obtain ⟨-, hr, e0, -⟩ := even_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      have hd : decide ((costGame c hc).pref (responderAt xs.length) (some (y, 0))
          (some (eqProposal (pieOf 0 1) (pieOf 0 (1 - c 0)) xs.length, 0))) = true := by
        rw [decide_eq_true_iff, hr, e0, costGame_pref, hx1]
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        exact y.nonneg 1
      rw [hd]
      -- player 2 accepts every proposal
      have hev' : ¬Even (xs ++ [y]).length := by simp [Nat.even_add_one, he]
      rcases cellFrom_propose_cases s xs y with ⟨hacc, -⟩ | ⟨-, hrej⟩
      · exact hacc
      · exfalso
        have hnext := cell_rounds_of_acts s (xs ++ [y]) (pieOf 0 (1 - c 0))
          (costSpe_act_odd h01 hs _ hev' _).1 (costSpe_act_odd h01 hs _ hev'
            (isNonterminal_rounds_of _ (pieOf 0 0))).2
        have hresp := spe_respond_pref hs xs y true
        rw [hr, cellFrom_accept, hrej, hnext, costGame_pref, hy1] at hresp
        simp only [List.length_append, List.length_cons, List.length_nil] at hresp
        push_cast at hresp
        linarith [y.nonneg 1, hc 1]
    · obtain ⟨-, hr, e0, -⟩ := odd_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      have hresp := costSpe_resp_odd h01 hs xs he y
      rcases lt_trichotomy (y.1 0) (max 0 (1 - c 0)) with hlt | heq | hgt
      · have hlt' : y.1 0 < 1 - c 0 := by
          rcases hm3 with h | h
          · rw [h] at hlt
            exact absurd (y.nonneg 0) (not_le.mpr hlt)
          · rwa [h] at hlt
        have hd : decide ((costGame c hc).pref (responderAt xs.length) (some (y, 0))
            (some (eqProposal (pieOf 0 1) (pieOf 0 (1 - c 0)) xs.length, 0))) = false := by
          rw [decide_eq_false_iff_not, hr, e0, costGame_pref, hy0]
          simp only [Nat.cast_zero, mul_zero, sub_zero, not_le]
          exact hlt
        rw [hd, hresp.2 hlt']
      · have hyA : y = pieOf 0 (1 - c 0) := pie_ext (heq.trans hy0.symm)
        subst hyA
        have hd : decide ((costGame c hc).pref (responderAt xs.length)
            (some (pieOf 0 (1 - c 0), 0))
            (some (eqProposal (pieOf 0 1) (pieOf 0 (1 - c 0)) xs.length, 0))) = true := by
          rw [decide_eq_true_iff, e0]
          exact ((costGame c hc).isBargainingPref _).isPreference.refl _
        rw [hd, (costSpe_act_odd h01 hs xs he (isNonterminal_rounds_of _ (pieOf 0 0))).2]
      · have hd : decide ((costGame c hc).pref (responderAt xs.length) (some (y, 0))
            (some (eqProposal (pieOf 0 1) (pieOf 0 (1 - c 0)) xs.length, 0))) = true := by
          rw [decide_eq_true_iff, hr, e0, costGame_pref, hy0]
          simp only [Nat.cast_zero, mul_zero, sub_zero]
          exact hgt.le
        rw [hd, hresp.1 (lt_of_le_of_lt hm1 hgt)]

/-- **Exercise 125.2(a)** (O&R, p. 125), the printed case `c₁ ≤ 1`: the unique SPE is
`rubinsteinProfile` of `x* = (1, 0)` and `y* = (1 − c₁, c₁)`. -/
theorem exercise_125_2_a_le_one (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (h01 : c 0 < c 1)
    (h0 : c 0 ≤ 1) (s : Profile (altOffersForm Pie).Strategy) :
    ((pieOf 0 (1 - c 0)).1 0 = 1 - c 0 ∧ (pieOf 0 (1 - c 0)).1 1 = c 0) ∧
    ((costGame c hc).toExtensiveGame.IsSubgamePerfect s ↔
      s = rubinsteinProfile (costGame c hc) (pieOf 0 1) (pieOf 0 (1 - c 0))) := by
  have hc0 := hc 0
  refine ⟨?_, exercise_125_2_a c hc h01 s⟩
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := 1 - c 0) (by linarith) (by linarith)
  exact ⟨hy0, by rw [hy1]; ring⟩

/-- **Exercise 125.2(a)** (O&R, p. 125), the case `c₁ > 1` (corrected): the unique SPE is
`rubinsteinProfile` of `x* = (1, 0)` and `y* = (0, 1)`: player 1 always proposes `(1, 0)`,
player 2 always proposes `(0, 1)`, and every proposal is accepted (rejecting costs player 1 more
than the whole pie is worth to her, `c₁ > 1`). -/
theorem exercise_125_2_a_gt_one (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (h01 : c 0 < c 1)
    (h1 : 1 < c 0) (s : Profile (altOffersForm Pie).Strategy) :
    (costGame c hc).toExtensiveGame.IsSubgamePerfect s ↔
      s = rubinsteinProfile (costGame c hc) (pieOf 0 1) (pieOf 0 0) := by
  have e : pieOf 0 (1 - c 0) = pieOf 0 0 := by
    refine pie_ext ?_
    rw [(costYstar_apply (hc 0)).1, (pieOf_zero_apply le_rfl zero_le_one).1]
    exact max_eq_left (by linarith)
  rw [← e]
  exact exercise_125_2_a c hc h01 s

/-- **Exercise 125.2(a)** (O&R, p. 125), the printed statement fails for `c₁ > 1`: the printed
`y* = (1 − c₁, c₁)` is not a division of the pie (no agreement gives player 1 the share
`1 − c₁ < 0`), and in the unique subgame perfect equilibrium player 2 proposes `(0, 1)` instead
(`exercise_125_2_a_gt_one`). -/
theorem exercise_125_2_a_printed_false (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (h01 : c 0 < c 1)
    (h1 : 1 < c 0) :
    (∀ y : Pie, y.1 0 ≠ 1 - c 0) ∧
      (costGame c hc).toExtensiveGame.IsSubgamePerfect
        (rubinsteinProfile (costGame c hc) (pieOf 0 1) (pieOf 0 0)) ∧
      (pieOf 0 0).1 0 = 0 ∧ (pieOf 0 0).1 1 = 1 := by
  obtain ⟨e0, e1⟩ := pieOf_zero_apply (a := 0) le_rfl zero_le_one
  refine ⟨fun y hy => ?_, (exercise_125_2_a_gt_one c hc h01 h1 _).mpr rfl, e0, by
    rw [e1]; ring⟩
  linarith [y.nonneg 0]

open Classical in
/-- **Exercise 125.2(a)**, the structure of the equilibrium (O&R, p. 125): in the stationary
profile, after every history at which player 1 proposes she proposes `(1, 0)` and player 2
accepts every proposal; after every history at which player 2 proposes he proposes
`(1 − c₁, c₁)` and player 1 accepts `y` iff `y₁ ≥ 1 − c₁`. -/
theorem exercise_125_2_a_structure (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (xs : List Pie)
    (hn : (altOffersForm Pie).IsNonterminal (rounds xs)) :
    (Even xs.length →
      (altOffersForm Pie).act (rubinsteinProfile (costGame c hc) (pieOf 0 1)
        (pieOf 0 (1 - c 0))) (rounds xs) hn = Sum.inl (pieOf 0 1) ∧
      ∀ y, (altOffersForm Pie).act (rubinsteinProfile (costGame c hc) (pieOf 0 1)
        (pieOf 0 (1 - c 0))) (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose _ _) =
          Sum.inr true) ∧
    (¬Even xs.length →
      (altOffersForm Pie).act (rubinsteinProfile (costGame c hc) (pieOf 0 1)
        (pieOf 0 (1 - c 0))) (rounds xs) hn = Sum.inl (pieOf 0 (1 - c 0)) ∧
      ∀ y, (altOffersForm Pie).act (rubinsteinProfile (costGame c hc) (pieOf 0 1)
        (pieOf 0 (1 - c 0))) (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose _ _) =
          Sum.inr (decide ((pieOf 0 (1 - c 0)).1 0 ≤ y.1 0))) := by
  obtain ⟨hx0, hx1⟩ := pieOf_zero_one
  refine ⟨fun he => ⟨?_, fun y => ?_⟩, fun ho => ⟨?_, fun y => ?_⟩⟩
  · rw [rubinsteinProfile_act_rounds, (even_facts _ _ he).2.2.1]
  · rw [rubinsteinProfile_act_propose, (even_facts (pieOf 0 1) (pieOf 0 1) he).2.1,
      (even_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he).2.2.1]
    congr 1
    rw [decide_eq_true_iff, costGame_pref, hx1]
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    exact y.nonneg 1
  · rw [rubinsteinProfile_act_rounds, (odd_facts _ _ ho).2.2.1]
  · rw [rubinsteinProfile_act_propose, (odd_facts (pieOf 0 1) (pieOf 0 1) ho).2.1,
      (odd_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) ho).2.2.1]
    congr 1
    rw [decide_eq_decide, costGame_pref]
    simp only [Nat.cast_zero, mul_zero, sub_zero]


/-! ### Exercise 125.2(b): `c₁ = c₂ = c` -/

open Classical in
/-- A sufficient condition for subgame perfection in a bargaining game of alternating offers:
the responder's rule is `R`, the cell after every history of type I is `V`, and no one-shot
deviation pays in terms of `V` (by the one deviation property, Exercise 123.1). -/
theorem isSubgamePerfect_of_cells {X : Type*} [TopologicalSpace X] [Nonempty X]
    (G : AlternatingOffersGame X) (s : Profile (altOffersForm X).Strategy)
    (R : List X → X → Prop) (V : List X → X × ℕ)
    (hR : ∀ xs y, (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose xs y) = Sum.inr (decide (R xs y)))
    (hV : ∀ xs, cellFrom s (rounds xs) (rounds_mem xs) = some (V xs))
    (hP : ∀ xs y, G.pref (proposerAt xs.length) (some (V xs))
      (if R xs y then some (y, xs.length) else some (V (xs ++ [y]))))
    (hA : ∀ xs y, R xs y →
      G.pref (responderAt xs.length) (some (y, xs.length)) (some (V (xs ++ [y]))))
    (hB : ∀ xs y, ¬R xs y →
      G.pref (responderAt xs.length) (some (V (xs ++ [y]))) (some (y, xs.length))) :
    G.toExtensiveGame.IsSubgamePerfect s := by
  have hcell : ∀ xs y, cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
      if R xs y then some (y, xs.length) else some (V (xs ++ [y])) := by
    intro xs y
    rcases cellFrom_propose_cases s xs y with ⟨hacc, h⟩ | ⟨hrej, h⟩
    · rw [hR, Sum.inr.injEq, decide_eq_true_iff] at hacc
      rw [h]
      simp only [hacc, ↓reduceIte]
    · rw [hR, Sum.inr.injEq, decide_eq_false_iff_not] at hrej
      rw [h, hV]
      simp only [hrej, ↓reduceIte]
  refine (exercise_123_1 G s).mpr ?_
  intro h hh a ha
  rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y, rfl⟩ : ∃ y, a = Sum.inl y := by
      have : a ∈ (altOffersForm X).actionSet (rounds xs) := ha
      rw [actionSet_rounds] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hy.symm⟩
    change G.pref (altPlayer (rounds xs)) (cellFrom s (rounds xs) (rounds_mem xs))
      (cellFrom s (rounds xs ++ [Sum.inl y]) ha)
    rw [altPlayer_rounds, hV, hcell]
    exact hP xs y
  · obtain ⟨b, rfl⟩ : ∃ b, a = Sum.inr b := by
      have : a ∈ (altOffersForm X).actionSet (rounds xs ++ [Sum.inl y]) := ha
      rw [actionSet_rounds_propose] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨b, hb.symm⟩
    change G.pref (altPlayer (rounds xs ++ [Sum.inl y]))
      (cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))
      (cellFrom s (rounds xs ++ [Sum.inl y] ++ [Sum.inr b]) ha)
    rw [altPlayer_rounds_propose, hcell,
      cellFrom_congr _ (by simp) ha (rounds_respond_mem xs y b)]
    have hr := (G.isBargainingPref (responderAt xs.length)).isPreference
    by_cases hRxy : R xs y
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hA xs y hRxy
      · rw [cellFrom_accept]
        exact hr.refl _
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hr.refl _
      · rw [cellFrom_accept]
        exact hB xs y hRxy

theorem costGame_const_pref (c : ℝ) (hc : 0 < c) (i : Fin 2) (x y : Pie) (t s : ℕ) :
    (costGame (fun _ => c) fun _ => hc).pref i (some (x, t)) (some (y, s)) ↔
      y.1 i - c * s ≤ x.1 i - c * t :=
  Iff.rfl

theorem pie_share_proposer (y : Pie) (n : ℕ) : y.1 (proposerAt n) = 1 - y.1 (responderAt n) := by
  have := y.add_eq_one
  by_cases he : Even n
  · obtain ⟨hp, hr, -, -⟩ := even_facts y y he
    rw [hp, hr]
    linarith
  · obtain ⟨hp, hr, -, -⟩ := odd_facts y y he
    rw [hp, hr]
    linarith

/-- The equilibrium proposal in period `n` of the stationary profile with `x* = (a, 1 − a)` and
`y* = (a − c, 1 − a + c)` (Exercise 125.2(b)). -/
noncomputable def costDelayZ (c a : ℝ) (n : ℕ) : Pie :=
  eqProposal (pieOf 0 a) (pieOf 0 (a - c)) n

/-- In that stationary profile the responder's share of the next equilibrium proposal exceeds
his share of the current one by exactly `c`. -/
theorem costDelayZ_next (c a : ℝ) (hc : 0 ≤ c) (hca : c ≤ a) (ha : a ≤ 1) (n : ℕ) :
    (costDelayZ c a (n + 1)).1 (responderAt n) = (costDelayZ c a n).1 (responderAt n) + c := by
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply (a := a) (by linarith) ha
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := a - c) (by linarith) (by linarith)
  unfold costDelayZ
  by_cases he : Even n
  · obtain ⟨-, hr, e0, e1⟩ := even_facts (pieOf 0 a) (pieOf 0 (a - c)) he
    rw [hr, e0, e1, hx1, hy1]
    ring
  · obtain ⟨-, hr, e0, e1⟩ := odd_facts (pieOf 0 a) (pieOf 0 (a - c)) he
    rw [hr, e0, e1, hx0, hy0]
    ring

/-- The one-shot checks for the stationary profile with `x* = (a, 1 − a)`,
`y* = (a − c, 1 − a + c)` (`c ≤ a ≤ 1`) in the game with common cost `c`. -/
theorem costDelayZ_checks (c a : ℝ) (hc : 0 < c) (hca : c ≤ a) (ha : a ≤ 1) (n : ℕ) (y : Pie) :
    (costGame (fun _ => c) fun _ => hc).pref (proposerAt n) (some (costDelayZ c a n, n))
      (if (costDelayZ c a n).1 (responderAt n) ≤ y.1 (responderAt n) then some (y, n)
        else some (costDelayZ c a (n + 1), n + 1)) ∧
    ((costDelayZ c a n).1 (responderAt n) ≤ y.1 (responderAt n) →
      (costGame (fun _ => c) fun _ => hc).pref (responderAt n) (some (y, n))
        (some (costDelayZ c a (n + 1), n + 1))) ∧
    (¬(costDelayZ c a n).1 (responderAt n) ≤ y.1 (responderAt n) →
      (costGame (fun _ => c) fun _ => hc).pref (responderAt n)
        (some (costDelayZ c a (n + 1), n + 1)) (some (y, n))) := by
  have hnext := costDelayZ_next c a hc.le hca ha n
  have hpz := pie_share_proposer (costDelayZ c a n) n
  have hpz' := pie_share_proposer (costDelayZ c a (n + 1)) n
  have hpy := pie_share_proposer y n
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · split_ifs with h
    · rw [costGame_const_pref]
      linarith
    · rw [costGame_const_pref]
      push_cast
      linarith
  · rw [costGame_const_pref]
    push_cast
    linarith
  · rw [costGame_const_pref]
    push_cast
    linarith [not_le.mp h]

/-- **Exercise 125.2(b)**, many equilibrium outcomes (O&R, p. 125): with common cost
`c₁ = c₂ = c` (`D` worst), for every `a ∈ [c, 1]` the stationary profile with
`x* = (a, 1 − a)` and `y* = (a − c, 1 − a + c)` is a subgame perfect equilibrium, with outcome
immediate agreement on `x*`. -/
theorem exercise_125_2_b_stationary (c : ℝ) (hc : 0 < c) (a : ℝ) (hca : c ≤ a) (ha : a ≤ 1) :
    (costGame (fun _ => c) fun _ => hc).toExtensiveGame.IsSubgamePerfect
      (rubinsteinProfile (costGame (fun _ => c) fun _ => hc) (pieOf 0 a) (pieOf 0 (a - c))) ∧
    cellFrom (rubinsteinProfile (costGame (fun _ => c) fun _ => hc) (pieOf 0 a)
      (pieOf 0 (a - c))) (rounds []) (rounds_mem []) = some (pieOf 0 a, 0) := by
  obtain ⟨hx0, -⟩ := pieOf_zero_apply (a := a) (by linarith) ha
  obtain ⟨hy0, -⟩ := pieOf_zero_apply (a := a - c) (by linarith) (by linarith)
  have hp : IsRubinsteinPair (costGame (fun _ => c) fun _ => hc) (pieOf 0 a) (pieOf 0 (a - c)) :=
    ((claim_7_3_t _ fun _ => hc).2.2.2.1 rfl _ _).mpr ⟨by rw [hx0]; exact hca, by rw [hx0, hy0]⟩
  refine ⟨rubinsteinProfile_isSubgamePerfect (costGame_pieDesirable _ _).assumptionA3 hp, ?_⟩
  rw [rubinsteinProfile_cell_rounds]
  simp [eqProposal]

/-- The anchor of the stationary continuation in the delay equilibrium of Exercise 125.2(b):
`1` (player 2 is punished) once player 1's on-path proposal `(1, 0)` has been rejected, `c`
(player 1 is punished) after any other first proposal. -/
noncomputable def costDelayAnchor (c : ℝ) (x : Pie) : ℝ :=
  open Classical in if x = pieOf 0 1 then 1 else c

theorem costDelayAnchor_mem (c : ℝ) (hc1 : c ≤ 1) (x : Pie) :
    c ≤ costDelayAnchor c x ∧ costDelayAnchor c x ≤ 1 := by
  unfold costDelayAnchor
  split_ifs <;> constructor <;> linarith

/-- Proposals in the delay equilibrium: player 1 opens with `(1, 0)`; after the first rejected
proposal `x` play follows the stationary profile anchored at `costDelayAnchor c x`. -/
noncomputable def costDelayProp (c : ℝ) : List Pie → Pie
  | [] => pieOf 0 1
  | x :: xs => costDelayZ c (costDelayAnchor c x) (xs.length + 1)

/-- Responses in the delay equilibrium: in period 0 player 2 rejects `(1, 0)` and accepts any
other `x` iff `x₂ ≥ 1 − c`; later the responder accepts iff he gets at least his share of the
current equilibrium proposal. -/
def costDelayR (c : ℝ) : List Pie → Pie → Prop
  | [], y => y ≠ pieOf 0 1 ∧ 1 - c ≤ y.1 1
  | x :: xs, y => (costDelayZ c (costDelayAnchor c x) (xs.length + 1)).1
      (responderAt (xs.length + 1)) ≤ y.1 (responderAt (xs.length + 1))

/-- The agreement reached from each history of type I in the delay equilibrium. -/
noncomputable def costDelayV (c : ℝ) : List Pie → Pie × ℕ
  | [] => (pieOf 0 (1 - c), 1)
  | x :: xs => (costDelayZ c (costDelayAnchor c x) (xs.length + 1), xs.length + 1)

open Classical in
/-- The delay equilibrium of Exercise 125.2(b) as a strategy profile. -/
noncomputable def costDelayProfile (c : ℝ) : Profile (altOffersForm Pie).Strategy :=
  altProfile (fun h => costDelayProp c (proposalsOf h))
    (fun h => decide (costDelayR c (proposalsOf h).dropLast
      ((proposalsOf h).getLastD (pieOf 0 1))))

theorem costDelayProfile_act_rounds (c : ℝ) (xs : List Pie)
    (hn : (altOffersForm Pie).IsNonterminal (rounds xs)) :
    (altOffersForm Pie).act (costDelayProfile c) (rounds xs) hn =
      Sum.inl (costDelayProp c xs) := by
  rw [costDelayProfile, act_altProfile, altChoice_rounds, proposalsOf_rounds]

open Classical in
theorem costDelayProfile_act_propose (c : ℝ) (xs : List Pie) (y : Pie)
    (hn : (altOffersForm Pie).IsNonterminal (rounds xs ++ [Sum.inl y])) :
    (altOffersForm Pie).act (costDelayProfile c) (rounds xs ++ [Sum.inl y]) hn =
      Sum.inr (decide (costDelayR c xs y)) := by
  rw [costDelayProfile, act_altProfile, altChoice_propose, proposalsOf_rounds_propose]
  simp

open Classical in
theorem costDelay_cell_cons (c : ℝ) (x : Pie) (xs : List Pie) :
    cellFrom (costDelayProfile c) (rounds (x :: xs)) (rounds_mem _) =
      some (costDelayV c (x :: xs)) := by
  have h := cell_rounds_of_acts (costDelayProfile c) (x :: xs) (costDelayProp c (x :: xs))
    (costDelayProfile_act_rounds c _ _) (by
      rw [costDelayProfile_act_propose, Sum.inr.injEq, decide_eq_true_iff]
      exact le_refl _)
  rw [h]
  rfl

open Classical in
theorem costDelay_cell_nil (c : ℝ) :
    cellFrom (costDelayProfile c) (rounds []) (rounds_mem _) = some (costDelayV c []) := by
  obtain ⟨x, hx, hcx⟩ := cellFrom_rounds_eq (costDelayProfile c) []
    (isNonterminal_rounds_of [] (pieOf 0 1))
  rw [costDelayProfile_act_rounds, Sum.inl.injEq] at hx
  subst hx
  rw [hcx]
  rcases cellFrom_propose_cases (costDelayProfile c) [] (costDelayProp c []) with
    ⟨hacc, -⟩ | ⟨-, h⟩
  · rw [costDelayProfile_act_propose, Sum.inr.injEq, decide_eq_true_iff] at hacc
    exact absurd rfl hacc.1
  · rw [h, cellFrom_congr _ (by simp) _ (rounds_mem [costDelayProp c []]), costDelay_cell_cons]
    simp [costDelayV, costDelayZ, costDelayAnchor, costDelayProp, eqProposal]

/-- **Exercise 125.2(b)**, delayed agreement (O&R, p. 125): with common cost `c ≤ 1/3` the
following profile is a subgame perfect equilibrium in which agreement is delayed to period 1.
Player 1 opens with `(1, 0)`, which player 2 rejects; then play follows the stationary
equilibrium with `x* = (1, 0)`, `y* = (1 − c, c)`, so agreement on `(1 − c, c)` is reached in
period 1. If instead player 1 opens with any other `x`, player 2 accepts iff `x₂ ≥ 1 − c` and
play then follows the stationary equilibrium with `x* = (c, 1 − c)`, `y* = (0, 1)`. Player 1's
deviation gets her at most `c ≤ 1 − 2c`, her equilibrium payoff. -/
theorem costDelay_isSubgamePerfect (c : ℝ) (hc : 0 < c) (hc3 : c ≤ 1 / 3) :
    (costGame (fun _ => c) fun _ => hc).toExtensiveGame.IsSubgamePerfect
      (costDelayProfile c) := by
  have hc1 : c ≤ 1 := by linarith
  have : Nonempty Pie := ⟨pieOf 0 1⟩
  obtain ⟨hp0, hr0, -, -⟩ := even_facts (pieOf 0 1) (pieOf 0 1) (⟨0, rfl⟩ : Even 0)
  obtain ⟨hx0, hx1⟩ := pieOf_zero_one
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := 1 - c) (by linarith) (by linarith)
  obtain ⟨hz0, hz1⟩ := pieOf_zero_apply (a := 0) le_rfl zero_le_one
  have hV0 : costDelayV c [pieOf 0 1] = (pieOf 0 (1 - c), 1) := by
    simp [costDelayV, costDelayZ, costDelayAnchor, eqProposal]
  have hV1 : ∀ y, y ≠ pieOf 0 1 → costDelayV c [y] = (pieOf 0 0, 1) := by
    intro y hy
    simp [costDelayV, costDelayZ, costDelayAnchor, eqProposal, hy]
  have hnil : costDelayV c [] = (pieOf 0 (1 - c), 1) := rfl
  have hcons : ∀ x xs y, costDelayV c ((x :: xs) ++ [y]) =
      (costDelayZ c (costDelayAnchor c x) (xs.length + 1 + 1), xs.length + 1 + 1) := by
    intro x xs y
    simp [costDelayV]
  refine isSubgamePerfect_of_cells _ _ (costDelayR c) (costDelayV c)
    (fun xs y => costDelayProfile_act_propose c xs y _) (fun xs => ?_) (fun xs y => ?_)
    (fun xs y hR => ?_) (fun xs y hR => ?_)
  · cases xs with
    | nil => exact costDelay_cell_nil c
    | cons x xs => exact costDelay_cell_cons c x xs
  · cases xs with
    | nil =>
      simp only [List.length_nil, hp0, List.nil_append, hnil]
      by_cases hy : y = pieOf 0 1
      · subst hy
        have hR : ¬costDelayR c [] (pieOf 0 1) := fun h => h.1 rfl
        simp only [hR, ↓reduceIte, hV0]
        exact ((costGame (fun _ => c) fun _ => hc).isBargainingPref 0).isPreference.refl _
      · rw [hV1 y hy]
        split_ifs with hR
        · rw [costGame_const_pref, hy0]
          have := hR.2
          push_cast
          linarith [pie_other_share y]
        · rw [costGame_const_pref, hy0, hz0]
          push_cast
          linarith
    | cons x xs =>
      obtain ⟨ha1, ha2⟩ := costDelayAnchor_mem c hc1 x
      rw [hcons]
      exact (costDelayZ_checks c _ hc ha1 ha2 (xs.length + 1) y).1
  · cases xs with
    | nil =>
      simp only [List.length_nil, hr0, List.nil_append]
      rw [hV1 y hR.1, costGame_const_pref, hz1]
      have := hR.2
      push_cast
      linarith
    | cons x xs =>
      obtain ⟨ha1, ha2⟩ := costDelayAnchor_mem c hc1 x
      rw [hcons]
      exact (costDelayZ_checks c _ hc ha1 ha2 (xs.length + 1) y).2.1 hR
  · cases xs with
    | nil =>
      simp only [List.length_nil, hr0, List.nil_append]
      by_cases hy : y = pieOf 0 1
      · subst hy
        rw [hV0, costGame_const_pref, hx1, hy1]
        push_cast
        linarith
      · rw [hV1 y hy, costGame_const_pref, hz1]
        have : y.1 1 < 1 - c := by
          by_contra hle
          exact hR ⟨hy, not_lt.mp hle⟩
        push_cast
        linarith
    | cons x xs =>
      obtain ⟨ha1, ha2⟩ := costDelayAnchor_mem c hc1 x
      rw [hcons]
      exact (costDelayZ_checks c _ hc ha1 ha2 (xs.length + 1) y).2.2 hR

/-- **Exercise 125.2(b)** (O&R, p. 125). If `c₁ = c₂ = c < 1` (payoff `xᵢ − ct`, `D` worst) the
game has infinitely many subgame perfect equilibrium outcomes (immediate agreement on
`(a, 1 − a)` for every `a ∈ [c, 1]`, `exercise_125_2_b_stationary`), and, if `c ≤ 1/3` (the book
says `c < 1/3`), a subgame perfect equilibrium in which agreement is delayed
(`costDelay_isSubgamePerfect`). -/
theorem exercise_125_2_b (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    {o | ∃ s, (costGame (fun _ => c) fun _ => hc).toExtensiveGame.IsSubgamePerfect s ∧
      cellFrom s (rounds []) (rounds_mem []) = o}.Infinite ∧
    (c ≤ 1 / 3 → ∃ s, (costGame (fun _ => c) fun _ => hc).toExtensiveGame.IsSubgamePerfect s ∧
      ∃ x t, 0 < t ∧ cellFrom s (rounds []) (rounds_mem []) = some (x, t)) := by
  refine ⟨?_, fun hc3 => ⟨_, costDelay_isSubgamePerfect c hc hc3, _, 1, one_pos,
    (costDelay_cell_nil c).trans rfl⟩⟩
  have hinj : Set.InjOn (fun a => (some (pieOf 0 a, 0) : Option (Pie × ℕ))) (Set.Icc c 1) := by
    intro a ha b hb e
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
    have := congrArg (fun x : Pie => x.1 0) e
    simp only [(pieOf_zero_apply (by linarith [ha.1]) ha.2).1,
      (pieOf_zero_apply (by linarith [hb.1]) hb.2).1] at this
    exact this
  refine Set.Infinite.mono ?_ ((Set.infinite_image_iff hinj).mpr (Set.Icc_infinite hc1))
  rintro o ⟨a, ha, rfl⟩
  exact ⟨_, (exercise_125_2_b_stationary c hc a ha.1 ha.2).1,
    (exercise_125_2_b_stationary c hc a ha.1 ha.2).2⟩

end OR.BargainingGames
