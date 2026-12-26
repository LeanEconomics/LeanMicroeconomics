/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import StrzaleckiStochasticRisk.FiniteLotteries

/-!
# The theorem of Gul and Pesendorfer

Strzalecki, *Stochastic Choice Theory*, Theorem 4.17 (p. 55): for a finite set of prizes the axioms
Regularity, Linearity, Extremeness and Continuity characterize random expected utility, and the
distribution over normalized Bernoulli utilities is unique on the Borel σ-algebra.

* `normalizedUtilities z₀` is the book's set of twice-normalized Bernoulli utilities.
* `measurable_of_events`: a random normalized Bernoulli utility is Borel measurable as soon as all
  events `N(p, A)` are measurable. Hence these events, which are closed under intersections by
  mixing, generate the Borel σ-algebra.
* With a single prize there is no normalized utility, and the uniqueness part of the theorem does
  not apply (`theorem_4_17_single_prize`).
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory RandomUtility

universe u

variable {Z : Type u} [Fintype Z]

/-! ### Normalized Bernoulli utilities -/

/-- The **twice-normalized Bernoulli utilities** (Strzalecki, p. 55):
`{u : Z → ℝ | u(z₀) = 0, ∑ z, u(z)² = 1}`. -/
def normalizedUtilities (z₀ : Z) : Set (Z → ℝ) := {u | u z₀ = 0 ∧ ∑ z, u z ^ 2 = 1}

theorem measurableSet_normalizedUtilities (z₀ : Z) : MeasurableSet (normalizedUtilities z₀) :=
  (measurableSet_eq_fun (measurable_pi_apply z₀) measurable_const).inter
    (measurableSet_eq_fun (Finset.measurable_fun_sum _ fun z _ =>
      (measurable_pi_apply z).pow_const 2) measurable_const)

/-- The normalization of a Bernoulli utility: subtract the utility of `z₀` and divide by the
Euclidean norm. Constant utilities become zero. -/
noncomputable def normalizeUtility (z₀ : Z) (u : Z → ℝ) : Z → ℝ :=
  fun z => (√(∑ x, (u x - u z₀) ^ 2))⁻¹ * (u z - u z₀)

theorem normalizeUtility_base (z₀ : Z) (u : Z → ℝ) : normalizeUtility z₀ u z₀ = 0 := by
  simp [normalizeUtility]

theorem sum_sq_eq_zero_iff {z₀ : Z} {u : Z → ℝ} :
    ∑ x, (u x - u z₀) ^ 2 = 0 ↔ ∀ x, u x = u z₀ := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _]
  simp [sub_eq_zero]

theorem normalizeUtility_sum_sq (z₀ : Z) (u : Z → ℝ) (h : ¬ ∀ x, u x = u z₀) :
    ∑ z, normalizeUtility z₀ u z ^ 2 = 1 := by
  have h0 : 0 ≤ ∑ x, (u x - u z₀) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have h1 : ∑ x, (u x - u z₀) ^ 2 ≠ 0 := fun e => h (sum_sq_eq_zero_iff.1 e)
  simp only [normalizeUtility, mul_pow, ← Finset.mul_sum]
  rw [inv_pow, Real.sq_sqrt h0, inv_mul_cancel₀ h1]

theorem normalizeUtility_sum_sq_or (z₀ : Z) (u : Z → ℝ) :
    ∑ z, normalizeUtility z₀ u z ^ 2 = 0 ∨ ∑ z, normalizeUtility z₀ u z ^ 2 = 1 := by
  by_cases h : ∀ x, u x = u z₀
  · left
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [normalizeUtility, h z]
  · exact Or.inr (normalizeUtility_sum_sq z₀ u h)

/-- Normalization does not change choices. -/
theorem normalizeUtility_mem (z₀ : Z) (u : Z → ℝ) (A : Finset (Lottery Z)) (p : Lottery Z) :
    normalizeUtility z₀ u ∈ bernoulliEvent A p ↔ u ∈ bernoulliEvent A p := by
  set k : ℝ := (√(∑ x, (u x - u z₀) ^ 2))⁻¹ with hk
  have e : ∀ q : Lottery Z, EU (normalizeUtility z₀ u) q = k * EU u q + -(k * u z₀) := by
    intro q
    rw [← EU_affine]
    congr 1
    funext z
    simp only [normalizeUtility, ← hk]
    ring
  by_cases h : ∀ x, u x = u z₀
  · have h1 : ∀ q : Lottery Z, EU u q = u z₀ := fun q => by
      rw [show u = fun _ => u z₀ from funext h, EU_const]
    refine ⟨fun _ q _ => by rw [h1, h1], fun _ q _ => by rw [e, e, h1, h1]⟩
  · have h0 : 0 < ∑ x, (u x - u z₀) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => sq_nonneg _)
        fun e => h (sum_sq_eq_zero_iff.1 e.symm)
    have hk0 : 0 < k := inv_pos.2 (Real.sqrt_pos.2 h0)
    refine forall₂_congr fun q _ => ?_
    rw [e, e, add_le_add_iff_right]
    exact mul_le_mul_iff_right₀ hk0

/-! ### The events `N(p, A)` determine the normalized utility -/

/-- Finitely many directions with total mass zero are, up to a common positive factor, differences
between lotteries and one fixed lottery. -/
theorem exists_directions [Nonempty Z] {ι : Type*} [Finite ι] {w : ι → Z → ℝ}
    (hw : ∀ i, ∑ z, w i z = 0) : ∃ (p : ι → Lottery Z) (q : Lottery Z) (t : ℝ), 0 < t ∧
      ∀ i z, (p i).weights z - q.weights z = t * w i z := by
  have := Fintype.ofFinite ι
  have hn : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hs : ∀ i, 0 ≤ ∑ z, |w i z| := fun i => Finset.sum_nonneg fun z _ => abs_nonneg _
  set K : ℝ := ∑ i, ∑ z, |w i z| + 1 with hK
  have hK0 : 0 < K := by
    have : 0 ≤ ∑ i, ∑ z, |w i z| := Finset.sum_nonneg fun i _ => hs i
    linarith
  have hwK : ∀ i z, |w i z| ≤ K := fun i z => by
    have h1 := Finset.single_le_sum (fun x _ => abs_nonneg (w i x)) (Finset.mem_univ z)
    have h2 := Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)
    linarith
  let t : ℝ := (Fintype.card Z : ℝ)⁻¹ * K⁻¹
  have ht : 0 < t := mul_pos (inv_pos.2 hn) (inv_pos.2 hK0)
  let q : ProbVector Z := ⟨fun _ => (Fintype.card Z : ℝ)⁻¹, fun _ => (inv_pos.2 hn).le, by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']⟩
  let p : ι → ProbVector Z := fun i => ⟨fun z => (Fintype.card Z : ℝ)⁻¹ + t * w i z, fun z => by
    have h1 : t * -K = -(Fintype.card Z : ℝ)⁻¹ := by
      simp only [t]
      field_simp
    have h2 : t * -K ≤ t * w i z :=
      mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (w i z), hwK i z]) ht.le
    linarith, by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_zero, add_zero]
    exact q.2.2⟩
  refine ⟨fun i => lotteryEquiv.symm (p i), lotteryEquiv.symm q, t, ht, fun i z => ?_⟩
  rw [← lotteryEquiv_apply, ← lotteryEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (Fintype.card Z : ℝ)⁻¹ + t * w i z - (Fintype.card Z : ℝ)⁻¹ = _
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If the events `N(p, A)` are measurable for a random Bernoulli utility with `W(z₀) = 0`, then so
is every half-space event. -/
theorem measurableSet_halfSpace {z₀ : Z} {W : Ω → Z → ℝ} (h0 : ∀ ω, W ω z₀ = 0)
    (h : ∀ (A : Finset (Lottery Z)) (p : Lottery Z), p ∈ A →
      MeasurableSet {ω | W ω ∈ bernoulliEvent A p}) (w : Z → ℝ) :
    MeasurableSet {ω | 0 ≤ ∑ z, w z * W ω z} := by
  classical
  have : Nonempty Z := ⟨z₀⟩
  let w' : Z → ℝ := fun z => w z - if z = z₀ then ∑ x, w x else 0
  have hw' : ∑ z, w' z = 0 := by simp [w', Finset.sum_sub_distrib]
  obtain ⟨p', q, t, ht, hpq'⟩ := exists_directions (ι := Unit) (w := fun _ => w') fun _ => hw'
  let p := p' ()
  have hpq : ∀ z, p.weights z - q.weights z = t * w' z := hpq' ()
  have e : {ω | 0 ≤ ∑ z, w z * W ω z} = {ω | W ω ∈ bernoulliEvent {p, q} p} := by
    ext ω
    have h1 : ∑ z, w' z * W ω z = ∑ z, w z * W ω z := by
      simp [w', sub_mul, Finset.sum_sub_distrib, h0]
    have h2 : EU (W ω) p - EU (W ω) q = t * ∑ z, w z * W ω z := by
      rw [EU_eq_fintype, EU_eq_fintype, ← Finset.sum_sub_distrib, ← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← sub_mul, hpq, mul_assoc]
    simp only [Set.mem_ofPred_eq, bernoulliEvent, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, le_refl, true_and]
    rw [← sub_nonneg (b := EU (W ω) q), h2, mul_nonneg_iff_of_pos_left ht]
  rw [e]
  exact h _ _ (Finset.mem_insert_self _ _)

/-- **The events `N(p, A)` determine a normalized Bernoulli utility**: if `W(z₀) = 0`, the Euclidean
norm of `W` is zero or one, and all events `W ∈ N(p, A)` are measurable, then `W` is measurable. -/
theorem measurable_of_events {z₀ : Z} {W : Ω → Z → ℝ} (h0 : ∀ ω, W ω z₀ = 0)
    (h1 : ∀ ω, ∑ z, W ω z ^ 2 = 0 ∨ ∑ z, W ω z ^ 2 = 1)
    (h : ∀ (A : Finset (Lottery Z)) (p : Lottery Z), p ∈ A →
      MeasurableSet {ω | W ω ∈ bernoulliEvent A p}) : Measurable W := by
  classical
  have key : ∀ (c d : ℝ) (x y : Z), MeasurableSet {ω | 0 ≤ c * W ω x + d * W ω y} := by
    intro c d x y
    have := measurableSet_halfSpace h0 h fun z =>
      (if z = x then c else 0) + if z = y then d else 0
    simpa [add_mul, Finset.sum_add_distrib] using this
  have hneg : ∀ z, MeasurableSet {ω | W ω z < 0} := fun z => by
    have := (key 1 0 z z).compl
    simpa [Set.compl_ofPred] using this
  have hpos : ∀ z, MeasurableSet {ω | 0 < W ω z} := fun z => by
    have := (key (-1) 0 z z).compl
    simpa [Set.compl_ofPred] using this
  have hratio : ∀ x z, Measurable fun ω => W ω x / W ω z := by
    intro x z
    refine measurable_of_Iic fun c => ?_
    have e : (fun ω => W ω x / W ω z) ⁻¹' Set.Iic c =
        ({ω | 0 < W ω z} ∩ {ω | 0 ≤ c * W ω z + -1 * W ω x}) ∪
          (({ω | W ω z < 0} ∩ {ω | 0 ≤ -c * W ω z + 1 * W ω x}) ∪
            (({ω | 0 < W ω z} ∪ {ω | W ω z < 0})ᶜ ∩ {_ω | 0 ≤ c})) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_compl_iff]
      rcases lt_trichotomy (W ω z) 0 with hz | hz | hz
      · rw [div_le_iff_of_neg hz]
        constructor
        · exact fun h' => Or.inr (Or.inl ⟨hz, by linarith⟩)
        · rintro (⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩)
          · exact absurd h' hz.asymm
          · linarith
          · exact absurd (Or.inr hz) h'
      · simp [hz]
      · rw [div_le_iff₀ hz]
        constructor
        · exact fun h' => Or.inl ⟨hz, by linarith⟩
        · rintro (⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩)
          · linarith
          · exact absurd h' hz.asymm
          · exact absurd (Or.inl hz) h'
    rw [e]
    exact ((hpos z).inter (key _ _ _ _)).union (((hneg z).inter (key _ _ _ _)).union
      (((hpos z).union (hneg z)).compl.inter (MeasurableSet.const _)))
  refine measurable_pi_iff.2 fun z => ?_
  have e : (fun ω => W ω z) = fun ω =>
      (if 0 < W ω z then (1 : ℝ) else if W ω z < 0 then -1 else 0) *
      (√(∑ x, (W ω x / W ω z) ^ 2))⁻¹ := by
    funext ω
    by_cases hz : W ω z = 0
    · simp [hz]
    have hS : ∑ x, W ω x ^ 2 = 1 := by
      refine (h1 ω).resolve_left fun e => hz ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).1 e z (Finset.mem_univ z)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have h2 : ∑ x, (W ω x / W ω z) ^ 2 = (W ω z ^ 2)⁻¹ := by
      simp only [div_pow, ← Finset.sum_div, hS, one_div]
    rw [h2, Real.sqrt_inv, inv_inv, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hz with hz' | hz'
    · simp [hz', hz'.asymm, abs_of_neg hz']
    · simp [hz', abs_of_pos hz']
  rw [e]
  refine Measurable.mul (Measurable.ite (hpos z) measurable_const
    (Measurable.ite (hneg z) measurable_const measurable_const)) (Measurable.inv
      (Real.continuous_sqrt.measurable.comp (Finset.measurable_fun_sum _ fun x _ =>
        (hratio x z).pow_const 2)))

omit [Fintype Z] in
/-- A random expected utility from a random Bernoulli utility for which only the events `N(p, A)`
are known to be measurable. -/
theorem hasREU_of_events [Finite Z] (z₀ : Z) (P : Measure Ω) [IsProbabilityMeasure P]
    {V : Ω → Z → ℝ} {ρ : SCF (Lottery Z)} (h : ∀ (A : Finset (Lottery Z)) (p : Lottery Z), p ∈ A →
      MeasurableSet {ω | V ω ∈ bernoulliEvent A p})
    (heq : ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p = P.real {ω | V ω ∈ bernoulliEvent A p}) :
    HasREU ρ := by
  have := Fintype.ofFinite Z
  have hm : Measurable fun ω => normalizeUtility z₀ (V ω) := by
    refine measurable_of_events (z₀ := z₀) (fun ω => normalizeUtility_base _ _)
      (fun ω => normalizeUtility_sum_sq_or _ _) fun A p hp => ?_
    simp only [normalizeUtility_mem]
    exact h A p hp
  refine (hasREU_iff_law ρ).2 ⟨P.map fun ω => normalizeUtility z₀ (V ω),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun A p hp => ?_⟩
  rw [map_measureReal_apply hm (measurableSet_bernoulliEvent A p), heq A p hp]
  congr 1
  ext ω
  exact (normalizeUtility_mem z₀ (V ω) A p).symm

/-! ### Theorem 4.17 -/

omit [Fintype Z] in
/-- With at most one prize there is at most one lottery. -/
theorem lottery_subsingleton [Subsingleton Z] (p q : Lottery Z) : p = q := by
  have := Fintype.ofFinite Z
  refine lottery_ext fun z => ?_
  have h : ∀ r : Lottery Z, r.weights z = 1 := fun r => by
    rw [← weights_sum_eq_one (Finset.subset_univ r.weights.support)]
    exact (Finset.sum_eq_single_of_mem z (Finset.mem_univ z)
      fun x _ hx => absurd (Subsingleton.elim x z) hx).symm
  rw [h, h]

omit [Fintype Z] in
/-- With at most one prize every stochastic choice function is a random expected utility. -/
theorem hasREU_of_subsingleton [Subsingleton Z] (ρ : SCF (Lottery Z)) : HasREU ρ := by
  refine (hasREU_iff_law ρ).2 ⟨Measure.dirac 0, inferInstance, fun A p hp => ?_⟩
  have h1 : A = {p} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hp, fun q _ => lottery_subsingleton q p⟩
  have h2 : bernoulliEvent A p = Set.univ := Set.eq_univ_of_forall fun u q _ => by
    rw [lottery_subsingleton q p]
  have h3 := ρ.sum_eq_one A ⟨p, hp⟩
  rw [h1, Finset.sum_singleton] at h3
  rw [h2, h1, h3, probReal_univ]

/-- **Continuity is necessary** (Strzalecki, p. 55). -/
theorem HasREU.continuity {ρ : SCF (Lottery Z)} (h : HasREU ρ) : Continuity ρ := by
  obtain ⟨μ, hμ, h1⟩ := (hasREU_iff_law ρ).1 h
  have hru := (reuRep_of_law h1).ru
  obtain ⟨m, hm⟩ : CE.StochasticChoice.CountablyRationalizable (ceRule ρ) := by
    refine CE.StochasticChoice.countablyRationalizable_of_borel (μ := μ) measure_univ
      (fun B x hx => ?_) fun B hB => ?_
    · obtain ⟨A, rfl⟩ := exists_vecMenu B
      obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
      rw [ceRule_vecMenu, h1 A p (mem_vecMenu.1 hx), bernoulliEvent_eq]
      rfl
    · have h2 : ∀ᵐ u ∂μ, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dotProduct u x.1 ≠ dotProduct u y.1 := by
        refine (Filter.eventually_all_finset B).2 fun x _ => (Filter.eventually_all_finset B).2
          fun y _ => ?_
        by_cases hxy : x = y
        · exact Filter.Eventually.of_forall fun u h => absurd hxy h
        obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
        obtain ⟨q, rfl⟩ := lotteryEquiv.surjective y
        filter_upwards [isProper_iff.1 hru.isProper p q fun e => hxy (by rw [e])] with u hu _
        rwa [EU_eq_dot, EU_eq_dot] at hu
      have h3 : ∀ᵐ u ∂μ, u ∈ CE.StochasticChoice.uniqueMax B := by
        filter_upwards [h2] with u hu
        exact CE.StochasticChoice.mem_uniqueMax_of_ne hB hu
      exact (measure_congr (Filter.eventuallyEqSet_univ.2 h3)).trans measure_univ
  exact (setContinuous_ceRule ρ).1 hm.setContinuous

/-- **Theorem 4.17** (Strzalecki, p. 55; Gul and Pesendorfer, 2006): for a finite set of prizes, a
stochastic choice function on lotteries satisfies Regularity, Linearity, Extremeness and Continuity
iff it has a random expected utility representation. -/
theorem theorem_4_17 (ρ : SCF (Lottery Z)) :
    (Regularity ρ ∧ Linearity ρ ∧ Extremeness ρ ∧ Continuity ρ) ↔ HasREU ρ := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases subsingleton_or_nontrivial Z with hZ | ⟨⟨z₀, -⟩⟩
    · exact hasREU_of_subsingleton ρ
    obtain ⟨μ, hμ⟩ := (CE.StochasticChoice.theorem_7_9_countably_additive (ceRule ρ)).2
      ⟨(regular_ceRule ρ).2 h1, (linearRule_ceRule ρ).2 h2, (extremeRule_ceRule ρ).2 h3,
        (setContinuous_ceRule ρ).2 h4⟩
    refine @hasREU_of_events Z (Z → ℝ) (CE.StochasticChoice.optSigma Z) _ z₀ μ
      (@IsProbabilityMeasure.mk _ (CE.StochasticChoice.optSigma Z) μ hμ.prob) (fun u => u) ρ
      (fun A p hp => ?_) fun A p hp => ?_
    · rw [bernoulliEvent_eq]
      exact MeasurableSpace.measurableSet_generateFrom ⟨_, _, mem_vecMenu.2 hp, rfl⟩
    · rw [← ceRule_vecMenu, hμ.eq _ _ (mem_vecMenu.2 hp), bernoulliEvent_eq]
      rfl
  · intro h
    obtain ⟨Ω, _, P, U, hU⟩ := h
    exact ⟨hU.regularity, hU.linearity, hU.extremeness, hU.hasREU.continuity⟩

/-- The events `N(p, A)` as subsets of the set of normalized utilities. -/
def normalizedEvents (z₀ : Z) : Set (Set (normalizedUtilities z₀)) :=
  {S | ∃ (A : Finset (Lottery Z)) (p : Lottery Z), p ∈ A ∧ S = {u | u.1 ∈ bernoulliEvent A p}}

/-- The events `N(p, A)` generate the Borel σ-algebra of the set of normalized utilities. -/
theorem generateFrom_normalizedEvents (z₀ : Z) :
    MeasurableSpace.generateFrom (normalizedEvents z₀) =
      (inferInstance : MeasurableSpace (normalizedUtilities z₀)) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨A, p, -, rfl⟩
    exact measurable_subtype_coe (measurableSet_bernoulliEvent A p)
  · exact Measurable.comap_le (@measurable_of_events Z _ (normalizedUtilities z₀)
      (MeasurableSpace.generateFrom (normalizedEvents z₀)) z₀ Subtype.val (fun u => u.2.1)
      (fun u => Or.inr u.2.2) fun A p hp =>
        MeasurableSpace.measurableSet_generateFrom ⟨A, p, hp, rfl⟩)

/-- Mixing makes the events `N(p, A)` closed under intersections. -/
theorem isPiSystem_normalizedEvents (z₀ : Z) : IsPiSystem (normalizedEvents z₀) := by
  rintro _ ⟨A, p, hp, rfl⟩ _ ⟨B, q, hq, rfl⟩ -
  refine ⟨_, _, mix_mem_mixMenus CE.StochasticChoice.half hp hq, ?_⟩
  rw [claim_4_3_event_mix CE.StochasticChoice.half_pos' CE.StochasticChoice.half_lt_one' hp hq]
  rfl

/-- **Theorem 4.17, uniqueness** (Strzalecki, p. 55, footnote 6): with two or more prizes, a
stochastic choice function with a random expected utility representation has exactly one
representing probability measure on the Borel σ-algebra of the set
`{u : Z → ℝ | u(z₀) = 0, ∑ z, u(z)² = 1}` of twice-normalized Bernoulli utilities. -/
theorem theorem_4_17_unique [Nontrivial Z] (z₀ : Z) {ρ : SCF (Lottery Z)} (h : HasREU ρ) :
    ∃! μ : Measure (normalizedUtilities z₀), IsProbabilityMeasure μ ∧
      ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p = μ.real {u | u.1 ∈ bernoulliEvent A p} := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨ν, hν, h1⟩ := (hasREU_iff_law ρ).1 h
    have hm : Measurable (normalizeUtility z₀) := by
      refine measurable_of_events (z₀ := z₀) (fun ω => normalizeUtility_base _ _)
        (fun ω => normalizeUtility_sum_sq_or _ _) fun A p _ => ?_
      simp only [normalizeUtility_mem]
      exact measurableSet_bernoulliEvent A p
    have hν' : IsProbabilityMeasure (ν.map (normalizeUtility z₀)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hν
    -- constant utilities have probability zero
    obtain ⟨x, hx⟩ := exists_ne z₀
    have hS : ∀ᵐ u ∂ν.map (normalizeUtility z₀), u ∈ normalizedUtilities z₀ := by
      refine (ae_map_iff hm.aemeasurable (measurableSet_normalizedUtilities z₀)).2 ?_
      filter_upwards [isProper_iff.1 (reuRep_of_law h1).ru.isProper _ _
        (pointMass_injective.ne hx)] with u hu
      rw [EU_pointMass, EU_pointMass] at hu
      exact ⟨normalizeUtility_base _ _, normalizeUtility_sum_sq _ _ fun h' => hu (h' x)⟩
    have hap : ∀ S : Set (Z → ℝ), (Measure.comap (Subtype.val : normalizedUtilities z₀ → Z → ℝ)
        (ν.map (normalizeUtility z₀))) {u | u.1 ∈ S} = ν.map (normalizeUtility z₀) S := by
      intro S
      rw [(MeasurableEmbedding.subtype_coe (measurableSet_normalizedUtilities z₀)).comap_apply]
      refine measure_congr ?_
      filter_upwards [hS] with u hu
      exact propext ⟨fun ⟨v, hv, e⟩ => e ▸ hv, fun h' => ⟨⟨u, hu⟩, h', rfl⟩⟩
    refine ⟨Measure.comap Subtype.val (ν.map (normalizeUtility z₀)), ⟨?_⟩, fun A p hp => ?_⟩
    · have := hap Set.univ
      simpa using this
    · rw [measureReal_def, hap, h1 A p hp, ← measureReal_def,
        map_measureReal_apply hm (measurableSet_bernoulliEvent A p)]
      congr 1
      ext u
      exact (normalizeUtility_mem z₀ u A p).symm
  · rintro μ₁ μ₂ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ext_of_generate_finite _ (generateFrom_normalizedEvents z₀).symm
      (isPiSystem_normalizedEvents z₀) ?_ (by rw [measure_univ, measure_univ])
    rintro _ ⟨A, p, hp, rfl⟩
    have := (h2 A p hp).symm.trans (h4 A p hp)
    exact (measureReal_eq_measureReal_iff).1 this

/-- **Theorem 4.17 with one prize**: the set of twice-normalized Bernoulli utilities is empty, so it
carries no probability measure, although the (only) stochastic choice function is a random expected
utility. The uniqueness statement needs two prizes. -/
theorem theorem_4_17_single_prize [Subsingleton Z] (z₀ : Z) (ρ : SCF (Lottery Z)) :
    HasREU ρ ∧ normalizedUtilities z₀ = ∅ ∧
      ¬ ∃ μ : Measure (normalizedUtilities z₀), IsProbabilityMeasure μ := by
  have h : normalizedUtilities z₀ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun u hu => ?_
    have h1 : ∀ z, u z = 0 := fun z => by rw [Subsingleton.elim z z₀, hu.1]
    have h2 := hu.2
    simp [h1] at h2
  refine ⟨hasREU_of_subsingleton ρ, h, fun ⟨μ, hμ⟩ => ?_⟩
  have : IsEmpty (normalizedUtilities z₀) := Set.isEmpty_coe_sort.2 h
  have h1 := hμ.measure_univ
  rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
  exact zero_ne_one h1

end Strzalecki.StochasticRisk
