/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.BargainingConstruction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalities
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Theorem 10.8: bargaining theories on data with a fixed disagreement point

Chambers and Echenique, *Revealed Preference Theory*, §10.3, pp. 150-153, and p. 157 of the chapter
references.

* `theorem_10_8`: comonotonicity, `g`-rationalizability and maxmin rationalizability are equivalent,
  for every strictly increasing, concave and smooth `g : [0, ∞) → ℝ ∪ {-∞}`.
* `theorem_10_8_common_utilities`: the stronger statement of the proof, one profile of utilities
  that works for every increasing, symmetric and quasiconcave aggregator.
* `claim_10_3_observational_equivalence`: the utilitarian, Nash and egalitarian theories have the
  same empirical content; `claim_10_3_nash_is_log`: Nash bargaining is the case `g = log`.
* `theorem_10_8_smoothness_needed`: "smooth" is part of the definition of `g` on p. 150 but is not
  repeated in the theorem; without it the theorem is false.
* `claim_10_5_unobserved_disagreement`: with unobservable disagreement points the theories are not
  testable.
-/

namespace CE.Games

variable {ι κ : Type*} [Fintype ι]

/-- **The averaging argument** (pp. 151-152): an increasing, symmetric and quasiconcave function of
nonnegative utilities is not larger at `v` than at a constant vector `w` with a sum that is at least
as large. -/
theorem claim_10_3_aggregator [Nonempty ι] {β : Type*} [LinearOrder β] {ϕ : (ι → ℝ) → β}
    (hinc : ∀ v w : ι → ℝ, (∀ i, 0 ≤ v i) → (∀ i, v i < w i) → ϕ v < ϕ w)
    (hsym : ∀ (σ : Equiv.Perm ι) (v : ι → ℝ), (∀ i, 0 ≤ v i) → ϕ (fun i => v (σ i)) = ϕ v)
    (hq : QuasiconcaveOn ℝ {v : ι → ℝ | ∀ i, 0 ≤ v i} ϕ) {v w : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ i j, w i = w j) (hle : ∑ i, v i ≤ ∑ i, w i) : ϕ v ≤ ϕ w := by
  classical
  by_contra hcon
  have hcon := not_le.1 hcon
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := Nat.cast_pos.2 Fintype.card_pos
  let C : ι → ℝ := fun i => ∑ σ : Equiv.Perm ι, v (σ i)
  have hC : ∀ i j, C i = C j := by
    intro i j
    simp only [C]
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) fun σ : Equiv.Perm ι => v (σ i)]
    simp
  have hCsum : ∑ i, C i = Fintype.card (Equiv.Perm ι) * ∑ i, v i := by
    simp only [C]
    rw [Finset.sum_comm]
    simp only [fun σ : Equiv.Perm ι => Equiv.sum_comp σ v]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hCval : ∀ i, C i / Fintype.card (Equiv.Perm ι) = (∑ i, v i) / Fintype.card ι := by
    intro i
    have h1 : ∑ j, C j = Fintype.card ι * C i := by
      rw [Finset.sum_congr rfl fun j _ => hC j i, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [div_eq_div_iff hN.ne' hn.ne', mul_comm (C i), ← h1, hCsum, mul_comm]
  have hmem : (fun _ : ι => (∑ i, v i) / Fintype.card ι) ∈
      {u ∈ {v : ι → ℝ | ∀ i, 0 ≤ v i} | ϕ v ≤ ϕ u} := by
    have h1 := (hq (ϕ v)).sum_mem (t := Finset.univ)
      (w := fun _ : Equiv.Perm ι => 1 / (Fintype.card (Equiv.Perm ι) : ℝ))
      (z := fun σ i => v (σ i)) (fun _ _ => (one_div_pos.2 hN).le) (by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one_div_cancel hN.ne'])
      fun σ _ => ⟨fun i => hv _, (hsym σ v hv).ge⟩
    convert h1 using 1
    ext i
    rw [Finset.sum_apply, ← hCval i]
    simp only [C, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hwc : w = fun _ => w i0 := funext fun i => hw i i0
  have hws : ∑ i, w i = Fintype.card ι * w i0 := by
    rw [Finset.sum_congr rfl fun j _ => hw j i0, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hab : (∑ i, v i) / Fintype.card ι ≤ w i0 := by
    rw [div_le_iff₀ hn, mul_comm, ← hws]
    exact hle
  rcases hab.eq_or_lt with h | h
  · rw [h, ← hwc] at hmem
    exact absurd hmem.2 (not_le.2 hcon)
  · have h1 := hinc _ w hmem.1 fun i => by rw [hw i i0]; exact h
    exact absurd (hmem.2.trans h1.le) (not_le.2 hcon)

/-- If some utility has the value `-∞` under `g`, so has the sum. -/
theorem sum_eq_bot {f : ι → EReal} {i : ι} (h : f i = ⊥) : ∑ i, f i = ⊥ := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), h, EReal.bot_add]

/-- A sum of finite values of `g` is the sum of real numbers. -/
theorem IsBargainingTransform.sum_eq_coe {g : ℝ → EReal} (hg : IsBargainingTransform g) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (h : ∀ i, g (v i) ≠ ⊥) :
    ∑ i, g (v i) = ((∑ i, (g (v i)).toReal : ℝ) : EReal) := by
  rw [ereal_coe_sum]
  exact Finset.sum_congr rfl fun i _ => (hg.coe_toReal (hv i) (h i)).symm

/-- **"As a special case, `ϕ(z) = ∑ g(z i)`"** (p. 151): the sum is increasing. -/
theorem IsBargainingTransform.sum_lt [Nonempty ι] {g : ℝ → EReal} (hg : IsBargainingTransform g)
    {v w : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hvw : ∀ i, v i < w i) : ∑ i, g (v i) < ∑ i, g (w i) := by
  have hw : ∀ i, 0 < w i := fun i => (hv i).trans_lt (hvw i)
  rw [hg.sum_eq_coe (fun i => (hw i).le) fun i => hg.ne_bot (hw i)]
  by_cases h : ∃ i, g (v i) = ⊥
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_bot (f := fun i => g (v i)) hi]
    exact EReal.bot_lt_coe _
  · push Not at h
    rw [hg.sum_eq_coe hv h, EReal.coe_lt_coe_iff]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      hg.toReal_lt (hv i) (h i) (hvw i)

/-- The sum `∑ g(z i)` is quasiconcave. -/
theorem IsBargainingTransform.sum_quasiconcave {g : ℝ → EReal} (hg : IsBargainingTransform g) :
    QuasiconcaveOn ℝ {v : ι → ℝ | ∀ i, 0 ≤ v i} fun v => ∑ i, g (v i) := by
  rintro r v ⟨hv, hrv⟩ w ⟨hw, hrw⟩ a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i)), ?_⟩
  change r ≤ ∑ i, g (v i) at hrv
  change r ≤ ∑ i, g (w i) at hrw
  by_cases h1 : ∃ i, g (v i) = ⊥
  · obtain ⟨i, hi⟩ := h1
    rw [sum_eq_bot (f := fun i => g (v i)) hi, le_bot_iff] at hrv
    rw [hrv]
    exact bot_le
  by_cases h2 : ∃ i, g (w i) = ⊥
  · obtain ⟨i, hi⟩ := h2
    rw [sum_eq_bot (f := fun i => g (w i)) hi, le_bot_iff] at hrw
    rw [hrw]
    exact bot_le
  push Not at h1 h2
  rw [hg.sum_eq_coe hv h1] at hrv
  rw [hg.sum_eq_coe hw h2] at hrw
  set S := ∑ i, (g (v i)).toReal
  set T := ∑ i, (g (w i)).toReal
  have h3 : r ≤ ((a * S + b * T : ℝ) : EReal) := by
    have h4 : min S T ≤ a * S + b * T := by
      have e1 := mul_le_mul_of_nonneg_left (min_le_left S T) ha
      have e2 := mul_le_mul_of_nonneg_left (min_le_right S T) hb
      calc min S T = a * min S T + b * min S T := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add e1 e2
    refine le_trans ?_ (EReal.coe_le_coe_iff.2 h4)
    rcases min_choice S T with h | h <;> rw [h] <;> assumption
  refine h3.trans ?_
  have h5 : a * S + b * T = ∑ i, (a * (g (v i)).toReal + b * (g (w i)).toReal) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [h5, ereal_coe_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h6 := hg.concave (v i) (w i) (hv i) (hw i) a b ha hb hab
  rw [← hg.coe_toReal (hv i) (h1 i), ← hg.coe_toReal (hw i) (h2 i)] at h6
  push_cast
  exact h6

/-- The minimum is increasing, symmetric and quasiconcave. -/
theorem min_aggregator [Nonempty ι] :
    (∀ v w : ι → ℝ, (∀ i, 0 ≤ v i) → (∀ i, v i < w i) →
      Finset.univ.inf' Finset.univ_nonempty v < Finset.univ.inf' Finset.univ_nonempty w) ∧
    (∀ (σ : Equiv.Perm ι) (v : ι → ℝ), (∀ i, 0 ≤ v i) →
      Finset.univ.inf' Finset.univ_nonempty (fun i => v (σ i)) =
        Finset.univ.inf' Finset.univ_nonempty v) ∧
    QuasiconcaveOn ℝ {v : ι → ℝ | ∀ i, 0 ≤ v i}
      fun v => Finset.univ.inf' Finset.univ_nonempty v := by
  refine ⟨fun v w _ h => ?_, fun σ v _ => ?_, ?_⟩
  · exact (Finset.lt_inf'_iff _).2 fun i hi => (Finset.inf'_le v hi).trans_lt (h i)
  · refine le_antisymm (Finset.le_inf' _ _ fun i _ => ?_) (Finset.le_inf' _ _ fun i _ =>
      Finset.inf'_le v (Finset.mem_univ _))
    exact (Finset.inf'_le (fun i => v (σ i)) (Finset.mem_univ (σ.symm i))).trans
      (le_of_eq (by simp))
  · rintro r v ⟨hv, hrv⟩ w ⟨hw, hrw⟩ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i)), ?_⟩
    refine Finset.le_inf' _ _ fun i hi => ?_
    have h1 := mul_le_mul_of_nonneg_left (hrv.trans (Finset.inf'_le v hi)) ha
    have h2 := mul_le_mul_of_nonneg_left (hrw.trans (Finset.inf'_le w hi)) hb
    calc r = a * r + b * r := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add h1 h2

/-- **The stronger statement in the proof of Theorem 10.8** (p. 151): for comonotonic data there is
one profile of utilities, strictly concave, continuous and strictly increasing, such that every
increasing, symmetric and quasiconcave aggregator `ϕ` of the utilities is maximal at the observed
divisions. The profile does not depend on `ϕ`; the values of `ϕ` may lie in any linear order, such
as `ℝ ∪ {-∞}`. -/
theorem theorem_10_8_common_utilities [Finite κ] [Nonempty ι] {x : κ → ι → ℝ}
    (hx : ∀ k i, 0 ≤ x k i) (hc : Comonotonic x) :
    ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
      ∀ {β : Type*} [LinearOrder β] (ϕ : (ι → ℝ) → β),
        (∀ v w : ι → ℝ, (∀ i, 0 ≤ v i) → (∀ i, v i < w i) → ϕ v < ϕ w) →
        (∀ (σ : Equiv.Perm ι) (v : ι → ℝ), (∀ i, 0 ≤ v i) → ϕ (fun i => v (σ i)) = ϕ v) →
        QuasiconcaveOn ℝ {v : ι → ℝ | ∀ i, 0 ≤ v i} ϕ →
          ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0,
            ϕ (fun i => u i (y i)) ≤ ϕ fun i => u i (x k i) := by
  obtain ⟨u, hu, heq, hmax⟩ := exists_common_utilities hx hc
  exact ⟨u, hu, fun ϕ h1 h2 h3 k y hy => claim_10_3_aggregator h1 h2 h3
    (fun i => (hu i).nonneg (hy.1 i)) (heq k) (hmax k y hy)⟩

/-- **One profile for all theories** (p. 151): for comonotonic data the same utilities rationalize
the data as `g`-rationalizable for every `g`, and as maxmin rationalizable. -/
theorem claim_10_3_same_utilities [Finite κ] [Nonempty ι] {x : κ → ι → ℝ}
    (hx : ∀ k i, 0 ≤ x k i) (hc : Comonotonic x) :
    ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧ ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0,
      (∀ g, IsBargainingTransform g → ∑ i, g (u i (y i)) ≤ ∑ i, g (u i (x k i))) ∧
        Finset.univ.inf' Finset.univ_nonempty (fun i => u i (y i)) ≤
          Finset.univ.inf' Finset.univ_nonempty fun i => u i (x k i) := by
  obtain ⟨u, hu, heq, hmax⟩ := exists_common_utilities hx hc
  refine ⟨u, hu, fun k y hy => ⟨fun g hg => ?_, ?_⟩⟩
  · exact claim_10_3_aggregator (ϕ := fun v : ι → ℝ => ∑ i, g (v i))
      (fun v w hv hvw => hg.sum_lt hv hvw) (fun σ v _ => Equiv.sum_comp σ fun i => g (v i))
      hg.sum_quasiconcave (fun i => (hu i).nonneg (hy.1 i)) (heq k) (hmax k y hy)
  · exact claim_10_3_aggregator (ϕ := fun v : ι → ℝ => Finset.univ.inf' Finset.univ_nonempty v)
      min_aggregator.1 min_aggregator.2.1 min_aggregator.2.2
      (fun i => (hu i).nonneg (hy.1 i)) (heq k) (hmax k y hy)

/-- **Theorem 10.8** (Chambers-Echenique, p. 151). For finitely many observed divisions among
finitely many agents and a strictly increasing, concave and smooth `g : [0, ∞) → ℝ ∪ {-∞}`, the
following are equivalent: (I) the data are comonotonic; (II) the data are `g`-rationalizable; (III)
the data are maxmin rationalizable. -/
theorem theorem_10_8 [Finite κ] [Nonempty ι] {g : ℝ → EReal} (hg : IsBargainingTransform g)
    (hs : SmoothTransform g) {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i) :
    [Comonotonic x, GRationalizable g x, MaxminRationalizable x].TFAE := by
  tfae_have 1 → 2 := fun h => by
    obtain ⟨u, hu, hmax⟩ := claim_10_3_same_utilities hx h
    exact ⟨u, hu, fun k y hy => (hmax k y hy).1 g hg⟩
  tfae_have 1 → 3 := fun h => by
    obtain ⟨u, hu, hmax⟩ := claim_10_3_same_utilities hx h
    exact ⟨u, fun i => ⟨(hu i).strictMono, (hu i).strictConcave, (hu i).zero⟩,
      fun k y hy => (hmax k y hy).2⟩
  tfae_have 2 → 1 := fun h => h.comonotonic hg hs hx
  tfae_have 3 → 1 := fun h => h.comonotonic hx
  tfae_finish

/-- The transform `g(z) = z` of the utilitarian theory. -/
theorem isBargainingTransform_coe : IsBargainingTransform (fun z => (z : EReal)) :=
  ⟨fun _ _ _ _ h => EReal.coe_lt_coe_iff.2 h, fun z _ => EReal.coe_ne_top z,
    fun y z _ _ a b _ _ _ => by push_cast; exact le_rfl⟩

theorem smoothTransform_coe : SmoothTransform (fun z => (z : EReal)) := by
  unfold SmoothTransform
  simp only [EReal.toReal_coe]
  exact contDiffOn_id

/-- The transform `g = log` with `log 0 = -∞`. -/
noncomputable def logTransform (z : ℝ) : EReal := if z = 0 then ⊥ else (Real.log z : EReal)

theorem logTransform_zero : logTransform 0 = ⊥ := by simp [logTransform]

theorem logTransform_of_pos {z : ℝ} (hz : 0 < z) : logTransform z = (Real.log z : EReal) := by
  simp [logTransform, hz.ne']

/-- `log` satisfies the assumptions on `g`: a concrete instance with an infinite value at `0`. -/
theorem isBargainingTransform_log : IsBargainingTransform logTransform := by
  refine ⟨fun y hy z _ hyz => ?_, fun z hz => ?_, fun y z hy hz a b ha hb hab => ?_⟩
  · have hz0 : 0 < z := lt_of_le_of_lt hy hyz
    rw [logTransform_of_pos hz0]
    rcases (Set.mem_Ici.1 hy).eq_or_lt with rfl | hy0
    · rw [logTransform_zero]
      exact EReal.bot_lt_coe _
    · rw [logTransform_of_pos hy0]
      exact EReal.coe_lt_coe_iff.2 (Real.log_lt_log hy0 hyz)
  · unfold logTransform
    split_ifs
    · exact bot_ne_top
    · exact EReal.coe_ne_top _
  · rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simp
    rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simp
    rcases hy.eq_or_lt with rfl | hy'
    · rw [logTransform_zero, EReal.coe_mul_bot_of_pos ha', EReal.bot_add]
      exact bot_le
    rcases hz.eq_or_lt with rfl | hz'
    · rw [logTransform_zero, EReal.coe_mul_bot_of_pos hb', EReal.add_bot]
      exact bot_le
    have hm : 0 < a * y + b * z := add_pos (mul_pos ha' hy') (mul_pos hb' hz')
    rw [logTransform_of_pos hy', logTransform_of_pos hz', logTransform_of_pos hm]
    have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hy') (Set.mem_Ioi.2 hz') ha hb hab
    simp only [smul_eq_mul] at this
    exact_mod_cast this

theorem smoothTransform_log : SmoothTransform logTransform := by
  have h : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) := fun z hz =>
    (Real.contDiffAt_log.2 (ne_of_gt hz)).contDiffWithinAt
  refine h.congr fun z hz => ?_
  rw [logTransform_of_pos hz, EReal.toReal_coe]

/-- The sum of the logarithms is the logarithm of the product, also when some factor is `0`. -/
theorem sum_logTransform {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∑ i, logTransform (v i) = logTransform (∏ i, v i) := by
  by_cases h : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, logTransform_zero]
    exact sum_eq_bot (i := i) (by rw [hi, logTransform_zero])
  · push Not at h
    have hpos : ∀ i, 0 < v i := fun i => lt_of_le_of_ne (hv i) (h i).symm
    rw [logTransform_of_pos (Finset.prod_pos fun i _ => hpos i),
      Real.log_prod (fun i _ => h i), ereal_coe_sum]
    exact Finset.sum_congr rfl fun i _ => logTransform_of_pos (hpos i)

/-- **"The Nash bargaining theory is a special case, letting `g = log`"** (p. 150): a sum of
logarithms, with `log 0 = -∞`, orders nonnegative utility gains as the Nash product does. -/
theorem claim_10_3_nash_is_log {v w : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, logTransform (v i) ≤ ∑ i, logTransform (w i) ↔ ∏ i, v i ≤ ∏ i, w i := by
  rw [sum_logTransform hv, sum_logTransform hw]
  exact isBargainingTransform_log.strictMono.le_iff_le
    (Set.mem_Ici.2 (Finset.prod_nonneg fun i _ => hv i))
    (Set.mem_Ici.2 (Finset.prod_nonneg fun i _ => hw i))

/-- Nash rationalizability is `g`-rationalizability for `g = log`, p. 150. -/
theorem claim_10_3_nash_rationalizable_iff {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i) :
    NashRationalizable x ↔ GRationalizable logTransform x := by
  refine exists_congr fun u => and_congr_right fun hu => forall_congr' fun k =>
    forall₂_congr fun y hy => (claim_10_3_nash_is_log (fun i => (hu i).nonneg (hy.1 i))
      fun i => (hu i).nonneg (hx k i)).symm

/-- Utilitarian rationalizability is `g`-rationalizability for `g(z) = z`, p. 150. -/
theorem claim_10_3_utilitarian_rationalizable_iff {x : κ → ι → ℝ} :
    UtilitarianRationalizable x ↔ GRationalizable (fun z => (z : EReal)) x := by
  refine exists_congr fun u => and_congr_right fun hu => forall_congr' fun k =>
    forall₂_congr fun y hy => ?_
  rw [← ereal_coe_sum, ← ereal_coe_sum, EReal.coe_le_coe_iff]

/-- **Observational equivalence of the bargaining theories** (pp. 149-151): with the disagreement
point fixed at `0`, the utilitarian, the Nash and the egalitarian theory rationalize the same data,
the comonotonic ones. -/
theorem claim_10_3_observational_equivalence [Finite κ] [Nonempty ι] {x : κ → ι → ℝ}
    (hx : ∀ k i, 0 ≤ x k i) :
    [Comonotonic x, UtilitarianRationalizable x, NashRationalizable x,
      MaxminRationalizable x].TFAE := by
  have h1 := theorem_10_8 isBargainingTransform_coe smoothTransform_coe hx
  have h2 := theorem_10_8 isBargainingTransform_log smoothTransform_log hx
  tfae_have 1 ↔ 2 := (h1.out 1 2).trans claim_10_3_utilitarian_rationalizable_iff.symm
  tfae_have 1 ↔ 3 := (h2.out 1 2).trans (claim_10_3_nash_rationalizable_iff hx).symm
  tfae_have 1 ↔ 4 := h1.out 1 3
  tfae_finish

/-- **"We can choose the unobservables so that they work for all rationalizations"** (p. 149): for
comonotonic data one profile of utilities rationalizes the data by all three theories. -/
theorem claim_10_3_one_profile [Finite κ] [Nonempty ι] {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i)
    (hc : Comonotonic x) : ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
      ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0, ∑ i, u i (y i) ≤ ∑ i, u i (x k i) ∧
        ∏ i, u i (y i) ≤ ∏ i, u i (x k i) ∧
          Finset.univ.inf' Finset.univ_nonempty (fun i => u i (y i)) ≤
            Finset.univ.inf' Finset.univ_nonempty fun i => u i (x k i) := by
  obtain ⟨u, hu, hmax⟩ := claim_10_3_same_utilities hx hc
  refine ⟨u, hu, fun k y hy => ⟨?_, ?_, (hmax k y hy).2⟩⟩
  · have := (hmax k y hy).1 _ isBargainingTransform_coe
    rwa [← ereal_coe_sum, ← ereal_coe_sum, EReal.coe_le_coe_iff] at this
  · exact (claim_10_3_nash_is_log (fun i => (hu i).nonneg (hy.1 i))
      fun i => (hu i).nonneg (hx k i)).1 ((hmax k y hy).1 _ isBargainingTransform_log)

/-- Multiples of the square root are admissible utilities: a concrete instance of
`IsBargainingUtility`. -/
theorem isBargainingUtility_sqrt {c : ℝ} (hc : 0 < c) : IsBargainingUtility fun z => c * √z := by
  have hd : ∀ z : ℝ, 0 < z → HasDerivAt (fun z => c * √z) (c * (1 / (2 * √z))) z := fun z hz =>
    (Real.hasDerivAt_sqrt hz.ne').const_mul c
  have hcont : Continuous fun z => c * √z := continuous_const.mul Real.continuous_sqrt
  refine ⟨by simp, fun y hy z _ h => mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hy h) hc, ?_,
    hcont.continuousOn, ?_, ?_⟩
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont.continuousOn ?_
    rw [interior_Ici]
    intro y hy z hz hyz
    rw [(hd y hy).deriv, (hd z hz).deriv]
    refine mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt ?_ ?_) hc
    · exact mul_pos two_pos (Real.sqrt_pos.2 hy)
    · exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (le_of_lt hy) hyz) two_pos
  · exact fun z hz => (contDiffAt_const.mul (Real.contDiffAt_sqrt (ne_of_gt hz))).contDiffWithinAt
  · have h2 : Filter.Tendsto (fun t : ℝ => √t) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Real.continuous_sqrt.tendsto 0
        rw [Real.sqrt_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.sqrt_pos.2 ht
    have h3 : Filter.Tendsto (fun t : ℝ => c / 2 * (√t)⁻¹) (nhdsWithin 0 (Set.Ioi 0))
        Filter.atTop := (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop (half_pos hc)
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [(hd t ht).deriv]
    ring

/-- The transform with a kink used below. -/
noncomputable def kinkTransform (z : ℝ) : EReal := ((min (2 * z) (z + 1) : ℝ) : EReal)

theorem isBargainingTransform_kink : IsBargainingTransform kinkTransform := by
  refine ⟨fun y _ z _ h => EReal.coe_lt_coe_iff.2 ?_, fun z _ => EReal.coe_ne_top _,
    fun y z _ _ a b ha hb hab => ?_⟩
  · exact lt_min ((min_le_left _ _).trans_lt (by linarith))
      ((min_le_right _ _).trans_lt (by linarith))
  · have : a * min (2 * y) (y + 1) + b * min (2 * z) (z + 1) ≤
        min (2 * (a * y + b * z)) (a * y + b * z + 1) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_left (2 * y) (y + 1)) ha
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (2 * y) (y + 1)) ha
      have h3 := mul_le_mul_of_nonneg_left (min_le_left (2 * z) (z + 1)) hb
      have h4 := mul_le_mul_of_nonneg_left (min_le_right (2 * z) (z + 1)) hb
      exact le_min (by linarith) (by linarith)
    unfold kinkTransform
    exact_mod_cast this

/-- **Smoothness of `g` is needed in Theorem 10.8.** The theorem repeats only "strictly increasing"
and "concave". For `g(z) = min (2 z) (z + 1)` the divisions `(1, 1)` and `(4, 1)` are
`g`-rationalizable, by `2 √z` and `√z`, but they are not comonotonic. -/
theorem theorem_10_8_smoothness_needed :
    ¬ ∀ g, IsBargainingTransform g → ∀ x : Fin 2 → Fin 2 → ℝ, (∀ k i, 0 ≤ x k i) →
      (Comonotonic x ↔ GRationalizable g x) := by
  intro h
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![4, 1]]
  have hx : ∀ k i, 0 ≤ x k i := by
    intro k i
    fin_cases k <;> fin_cases i <;> norm_num [x]
  have hnot : ¬ Comonotonic x := fun hc => by
    have := hc.1 0 1 0 1 (by norm_num [x])
    norm_num [x] at this
  refine hnot ((h _ isBargainingTransform_kink x hx).2
    ⟨![fun z => 2 * √z, fun z => 1 * √z], fun i => ?_, ?_⟩)
  · fin_cases i
    · exact isBargainingUtility_sqrt two_pos
    · exact isBargainingUtility_sqrt one_pos
  · have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hsq : ∀ z : ℝ, 0 ≤ z → √z * √z = z := fun z hz => Real.mul_self_sqrt hz
    intro k y hy
    have hy0 := hy.1 0
    have hy1 := hy.1 1
    have hs := hy.2.1
    have e0 := hsq _ hy0
    have e1 := hsq _ hy1
    simp only [Fin.sum_univ_two, kinkTransform, Matrix.cons_val_zero, Matrix.cons_val_one] at hs ⊢
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    fin_cases k
    · simp only [x, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one] at hs ⊢
      have a1 := min_le_right (2 * (2 * √(y 0))) (2 * √(y 0) + 1)
      have a2 := min_le_left (2 * (1 * √(y 1))) (1 * √(y 1) + 1)
      have b1 := mul_self_nonneg (√(y 0) - 1)
      have b2 := mul_self_nonneg (√(y 1) - 1)
      have r1 : min (2 * (2 * 1)) (2 * 1 + 1) = (3 : ℝ) := by norm_num
      have r2 : min (2 * (1 * 1)) (1 * 1 + 1) = (2 : ℝ) := by norm_num
      rw [r1, r2]
      linarith
    · simp only [x, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one, h4]
        at hs ⊢
      have a1 := min_le_right (2 * (2 * √(y 0))) (2 * √(y 0) + 1)
      have a2 := min_le_right (2 * (1 * √(y 1))) (1 * √(y 1) + 1)
      have b1 := mul_self_nonneg (√(y 0) - 2)
      have b2 := mul_self_nonneg (√(y 1) - 1)
      have r1 : min (2 * (2 * 2)) (2 * 2 + 1) = (5 : ℝ) := by norm_num
      have r2 : min (2 * (1 * 1)) (1 * 1 + 1) = (2 : ℝ) := by norm_num
      rw [r1, r2]
      linarith

/-- A concrete dataset that satisfies the equivalent conditions: `(1, 2)`, `(3, 5)` and `(0, 0)`. -/
theorem theorem_10_8_instance : Comonotonic (![![1, 2], ![3, 5], ![0, 0]] : Fin 3 → Fin 2 → ℝ) := by
  constructor
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

/-- Bargaining has empirical content: the divisions `(1, 2)` and `(2, 1)` are not comonotonic. -/
theorem claim_10_3_testable : ¬ Comonotonic (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) := fun h => by
  have := h.1 0 1 0 1 (by norm_num)
  norm_num at this

/-- **"When disagreement points are unobservable the theories become non-testable"** (p. 157): for
every positive dataset there are disagreement points, below the observed divisions, for which the
linear utilities `u i z = z` rationalize the data by the utilitarian, the Nash and the egalitarian
theory. -/
theorem claim_10_5_unobserved_disagreement [Nonempty ι] {x : κ → ι → ℝ} (hx : ∀ k i, 0 < x k i) :
    ∃ d : κ → ι → ℝ, (∀ k i, 0 ≤ d k i ∧ d k i < x k i) ∧
      ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) (d k),
        ∑ i, (y i - d k i) ≤ ∑ i, (x k i - d k i) ∧
        ∏ i, (y i - d k i) ≤ ∏ i, (x k i - d k i) ∧
        Finset.univ.inf' Finset.univ_nonempty (fun i => y i - d k i) ≤
          Finset.univ.inf' Finset.univ_nonempty fun i => x k i - d k i := by
  let e : κ → ℝ := fun k => Finset.univ.inf' Finset.univ_nonempty (x k)
  have he0 : ∀ k, 0 < e k := fun k => (Finset.lt_inf'_iff _).2 fun i _ => hx k i
  have hle : ∀ k i, e k ≤ x k i := fun k i => Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨fun k i => x k i - e k, fun k i => ⟨sub_nonneg.2 (hle k i), sub_lt_self _ (he0 k)⟩,
    fun k y hy => ?_⟩
  obtain ⟨-, hs, hd⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ∀ f g : ι → ℝ, ∑ i, f i ≤ ∑ i, g i → ∀ c : ι → ℝ,
        ∑ i, (f i - c i) ≤ ∑ i, (g i - c i) := fun f g h c => by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      exact sub_le_sub_right h _
    exact h0 y (x k) hs _
  · refine (claim_12_2_first_order (u := fun _ z => z) (d := fun i => x k i - e k)
      (fun _ => concaveOn_id (convex_Ici 0)) (fun _ => strictMono_id.strictMonoOn _)
      (fun i => sub_nonneg.2 (hle k i)) (fun i => sub_lt_self _ (he0 k))).2
      ⟨fun _ => 1, fun i z _ => by linarith, fun i j => by simp⟩ y hd hs
  · by_contra hcon
    have h1 : Finset.univ.inf' Finset.univ_nonempty (fun i => x k i - (x k i - e k)) = e k := by
      simp
    rw [h1, not_le] at hcon
    have h2 : ∀ i, e k < y i - (x k i - e k) := fun i =>
      hcon.trans_le (Finset.inf'_le (fun i => y i - (x k i - e k)) (Finset.mem_univ i))
    have h3 : ∑ i, x k i < ∑ i, y i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by linarith [h2 i]
    linarith

/-- With unobservable disagreement points the Nash bargaining theory is not testable even if the
utilities are known: for *every* profile of concave, continuous and strictly increasing utilities
and every positive dataset there are disagreement points that make the observed divisions Nash
solutions. -/
theorem claim_10_5_unobserved_disagreement_nash {u : ι → ℝ → ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hcont : ∀ i, ContinuousOn (u i) (Set.Ici 0)) {x : κ → ι → ℝ} (hx : ∀ k i, 0 < x k i) :
    ∃ d : κ → ι → ℝ, (∀ k i, 0 ≤ d k i ∧ d k i < x k i) ∧
      ∀ k, MaximizesNashProduct u (d k) (x k) := by
  have key : ∀ k, ∃ d : ι → ℝ, (∀ i, 0 ≤ d i ∧ d i < x k i) ∧ MaximizesNashProduct u d (x k) := by
    intro k
    choose μ hμ using fun i => exists_halfLineSupergradient (hcu i) (hx k i)
    have hμ0 : ∀ i, 0 < μ i := fun i => (hμ i).pos (hu i) (hx k i).le
    have hgain : ∀ i, 0 < u i (x k i) - u i 0 := fun i =>
      sub_pos.2 (hu i Set.self_mem_Ici (Set.mem_Ici.2 (hx k i).le) (hx k i))
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ i, t < (u i (x k i) - u i 0) / μ i := by
      refine Filter.eventually_all.2 fun i => ?_
      filter_upwards [Ioo_mem_nhdsGT (div_pos (hgain i) (hμ0 i))] with t ht
      exact ht.2
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    have hex : ∀ i, ∃ d, 0 ≤ d ∧ d ≤ x k i ∧ u i d = u i (x k i) - t * μ i := by
      intro i
      have h1 := (lt_div_iff₀ (hμ0 i)).1 (ht i)
      have h2 := mul_pos ht0 (hμ0 i)
      obtain ⟨d, hd, hd'⟩ := intermediate_value_Icc (hx k i).le
        ((hcont i).mono fun r hr => hr.1)
        (show u i (x k i) - t * μ i ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
      exact ⟨d, hd.1, hd.2, hd'⟩
    choose d hd0 hdx hdv using hex
    have hlt : ∀ i, d i < x k i := fun i => by
      refine lt_of_le_of_ne (hdx i) fun h => ?_
      have h1 := hdv i
      rw [h] at h1
      linarith [mul_pos ht0 (hμ0 i)]
    refine ⟨d, fun i => ⟨hd0 i, hlt i⟩, (claim_12_2_first_order hcu hu hd0 hlt).2
      ⟨μ, hμ, fun i j => ?_⟩⟩
    have h1 : ∀ i, μ i / (u i (x k i) - u i (d i)) = 1 / t := fun i => by
      rw [hdv, sub_sub_cancel, div_eq_div_iff (mul_pos ht0 (hμ0 i)).ne' ht0.ne']
      ring
    rw [h1, h1]
  choose d hd hmax using key
  exact ⟨d, hd, hmax⟩

end CE.Games
