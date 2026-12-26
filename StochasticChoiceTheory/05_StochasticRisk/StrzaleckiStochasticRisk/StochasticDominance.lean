/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import StrzaleckiStochasticRisk.RiskAversion

/-!
# Stochastic dominance

Strzalecki, *Stochastic Choice Theory*, Section 4.1.4 (p. 50): first-order stochastic dominance, the
concave order and second-order stochastic dominance for simple lotteries over an arbitrary set `S`
of real numbers, and their characterizations by distribution functions, which the book cites from
Shaked and Shanthikumar. The proofs are direct: on a finite set of prizes an increasing function is
a constant minus a positive combination of indicators `1{z ≤ k}`, and a concave function is an
affine function minus a positive combination of the functions `max (k - z) 0`.

The module also has the strict forms that are used for stochastic risk aversion (pp. 58-59): a
strictly increasing utility strictly prefers a dominating lottery, and a strictly concave utility
strictly prefers a lottery to a mean-preserving spread.
-/

namespace Strzalecki.StochasticRisk

variable {S : Set ℝ}

theorem EU_sum {Z ι : Type*} (F : Finset ι) (b : ι → ℝ) (f : ι → Z → ℝ) (p : Lottery Z) :
    EU (fun z => ∑ k ∈ F, b k * f k z) p = ∑ k ∈ F, b k * EU (f k) p := by
  simp only [EU_eq_support, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by ring

/-- The **distribution function** `F_p(x)` of a lottery: the probability of a prize `z ≤ x`
(Strzalecki, p. 50). -/
noncomputable def lotteryCDF (p : Lottery S) (x : ℝ) : ℝ :=
  EU (fun z : S => if (z : ℝ) ≤ x then 1 else 0) p

/-- The expected value of `max (x - z) 0`; it is the integral of the distribution function up to `x`
(`integral_lotteryCDF`). -/
noncomputable def expectedShortfall (p : Lottery S) (x : ℝ) : ℝ :=
  EU (fun z : S => max (x - z) 0) p

/-- `∫_{-∞}^x F_p(t) dt` is the expected value of `max (x - z) 0`. -/
theorem integral_lotteryCDF (p : Lottery S) (x : ℝ) :
    ∫ t in Set.Iic x, lotteryCDF p t = expectedShortfall p x := by
  have h1 : ∀ z : S, ∀ t : ℝ, p.weights z * (if (z : ℝ) ≤ t then (1 : ℝ) else 0) =
      (Set.Ici (z : ℝ)).indicator (fun _ => p.weights z) t := by
    intro z t
    by_cases h : (z : ℝ) ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 h)]
      simp [h]
    · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_Ici.1 h'))]
      simp [h]
  have h2 : ∀ z : S, (MeasureTheory.volume.restrict (Set.Iic x)).restrict (Set.Ici (z : ℝ)) =
      MeasureTheory.volume.restrict (Set.Icc (z : ℝ) x) := fun z => by
    rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ici, Set.Ici_inter_Iic]
  simp only [lotteryCDF, expectedShortfall, EU_eq_support, h1]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [MeasureTheory.integral_indicator measurableSet_Ici, h2, MeasureTheory.integral_const,
      MeasureTheory.measureReal_restrict_apply_univ, Real.volume_real_Icc, smul_eq_mul, mul_comm]
  · intro z _
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ici, MeasureTheory.IntegrableOn, h2]
    exact MeasureTheory.integrable_const _

/-! ### Increasing and concave functions on a finite set of prizes -/

/-- An increasing function on a finite set of prizes is a constant minus a positive combination of
the indicators `1{z ≤ k}`. -/
theorem exists_step_form {u : S → ℝ} {G : Finset S}
    (hu : ∀ x ∈ G, ∀ y ∈ G, x ≤ y → u x ≤ u y) (F : Finset S) (hF : F ⊆ G) :
    ∃ (b : S → ℝ) (c : ℝ), (∀ k, 0 ≤ b k) ∧
      ∀ z ∈ F, u z = c - ∑ k ∈ F, b k * (if (z : ℝ) ≤ k then 1 else 0) := by
  classical
  induction F using Finset.induction_on_min with
  | empty => exact ⟨fun _ => 0, 0, fun _ => le_rfl, by simp⟩
  | insert t F ht ih =>
    obtain ⟨b, c, hb, h⟩ := ih fun x hx => hF (Finset.mem_insert_of_mem hx)
    have htF : t ∉ F := fun h => (ht t h).false
    by_cases hne : F.Nonempty
    · set β := c - ∑ k ∈ F, b k - u t with hβ
      have h0 : 0 ≤ β := by
        obtain ⟨m, hm, hmin⟩ := F.exists_min_image (fun z => z) hne
        have h1 := h m hm
        rw [Finset.sum_congr rfl fun k hk => by
          rw [ite_eq_left (show (m : ℝ) ≤ k from hmin k hk), mul_one]] at h1
        have h2 := hu t (hF (Finset.mem_insert_self _ _)) m (hF (Finset.mem_insert_of_mem hm))
          (ht m hm).le
        linarith
      refine ⟨fun k => if k = t then β else b k, c, fun k => ?_, fun z hz => ?_⟩
      · dsimp only
        split_ifs
        exacts [h0, hb k]
      · have h3 : ∀ z : S, ∑ k ∈ F, (if k = t then β else b k) *
            (if (z : ℝ) ≤ k then (1 : ℝ) else 0) =
            ∑ k ∈ F, b k * (if (z : ℝ) ≤ k then 1 else 0) := fun z =>
          Finset.sum_congr rfl fun k hk => by
            rw [ite_eq_right fun e : k = t => htF (e ▸ hk)]
        rw [Finset.sum_insert htF, h3]
        rcases Finset.mem_insert.1 hz with rfl | hz
        · rw [Finset.sum_congr rfl fun k hk => by
            rw [ite_eq_left (show (z : ℝ) ≤ k from (ht k hk).le), mul_one]]
          simp only [↓reduceIte, le_refl, mul_one]
          linarith
        · rw [ite_eq_right (c := (z : ℝ) ≤ t) (not_le.2 (ht z hz)), mul_zero, zero_add]
          exact h z hz
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ => 0, u t, fun _ => le_rfl, by simp⟩

/-- The slope condition for concavity on a finite set of prizes. -/
def ConcaveOnFinset (u : S → ℝ) (G : Finset S) : Prop :=
  ∀ x ∈ G, ∀ m ∈ G, ∀ y ∈ G, (x : ℝ) < m → (m : ℝ) < y →
    (u y - u m) * ((m : ℝ) - x) ≤ (u m - u x) * ((y : ℝ) - m)

/-- A concave function on a finite set of prizes with largest element `m` is an affine function
minus a positive combination of the functions `max (k - z) 0`. -/
theorem exists_kink_form {u : S → ℝ} {G : Finset S} (hu : ConcaveOnFinset u G) {m : S}
    (hm : m ∈ G) (hmax : ∀ z ∈ G, z ≤ m) :
    ∃ (a : S → ℝ) (b : ℝ), (∀ k, 0 ≤ a k) ∧
      ((∀ x ∈ G, ∀ y ∈ G, x ≤ y → u x ≤ u y) → 0 ≤ b) ∧
      ∀ z ∈ G, u z = u m + b * ((z : ℝ) - m) - ∑ k ∈ G, a k * max ((k : ℝ) - z) 0 := by
  classical
  -- a line through the last point above the graph
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, ((∀ x ∈ G, ∀ y ∈ G, x ≤ y → u x ≤ u y) → 0 ≤ b) ∧
      ∀ z ∈ G, u z ≤ u m + b * ((z : ℝ) - m) := by
    by_cases hne : (G.erase m).Nonempty
    · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _
        (fun z : S => (u m - u z) / ((m : ℝ) - z)) hne
      have hlt : ∀ z ∈ G.erase m, (z : ℝ) < m := fun z hz =>
        lt_of_le_of_ne (hmax z (Finset.mem_of_mem_erase hz))
          fun e => Finset.ne_of_mem_erase hz (Subtype.ext e)
      refine ⟨(u m - u x) / ((m : ℝ) - x), fun h => div_nonneg
        (sub_nonneg.2 (h x (Finset.mem_of_mem_erase hx) m hm (hlt x hx).le))
        (sub_pos.2 (hlt x hx)).le, fun z hz => ?_⟩
      by_cases hzm : z = m
      · rw [hzm]
        simp
      · have h1 := hmin z (Finset.mem_erase.2 ⟨hzm, hz⟩)
        have h2 := sub_pos.2 (hlt z (Finset.mem_erase.2 ⟨hzm, hz⟩))
        rw [le_div_iff₀ h2] at h1
        linarith
    · refine ⟨0, fun _ => le_rfl, fun z hz => ?_⟩
      have h1 : z = m := by_contra fun h => hne ⟨z, Finset.mem_erase.2 ⟨h, hz⟩⟩
      rw [h1]
      simp
  -- add the points one by one, from the right to the left
  suffices H : ∀ F : Finset S, F ⊆ G → (∀ z ∈ F, z < m) → ∃ (a : S → ℝ) (k₁ : S),
      (∀ k, 0 ≤ a k) ∧ k₁ ∈ insert m F ∧ (∀ k ∈ insert m F, k₁ ≤ k) ∧
      (∀ k ∉ insert m F, a k = 0) ∧
      (∀ z ∈ insert m F,
        u z = u m + b * ((z : ℝ) - m) - ∑ k ∈ G, a k * max ((k : ℝ) - z) 0) ∧
      ∀ z ∈ G, z < k₁ →
        u z ≤ u m + b * ((z : ℝ) - m) - ∑ k ∈ G, a k * max ((k : ℝ) - z) 0 by
    obtain ⟨a, -, h1, -, -, -, h2, -⟩ := H (G.erase m) (Finset.erase_subset _ _) fun z hz =>
      lt_of_le_of_ne (hmax z (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz)
    rw [Finset.insert_erase hm] at h2
    exact ⟨a, b, h1, hb0, h2⟩
  intro F
  induction F using Finset.induction_on_min with
  | empty =>
    intro _ _
    exact ⟨fun _ => 0, m, fun _ => le_rfl, by simp, by simp, fun _ _ => rfl, by simp,
      fun z hz _ => by simpa using hb z hz⟩
  | insert t F ht ih =>
    intro hF hFm
    obtain ⟨a, k₁, ha, hk, hkmin, hsupp, heq, hle⟩ := ih
      (fun x hx => hF (Finset.mem_insert_of_mem hx)) fun x hx => hFm x (Finset.mem_insert_of_mem hx)
    have htG : t ∈ G := hF (Finset.mem_insert_self _ _)
    have hall : ∀ k ∈ insert m F, t < k := by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      exacts [hFm t (Finset.mem_insert_self _ _), ht k hk]
    have htk : (t : ℝ) < k₁ := hall k₁ hk
    have hkG : k₁ ∈ G := by
      rcases Finset.mem_insert.1 hk with h | h
      exacts [h ▸ hm, hF (Finset.mem_insert_of_mem h)]
    set g : S → ℝ := fun z => u m + b * ((z : ℝ) - m) - ∑ k ∈ G, a k * max ((k : ℝ) - z) 0
      with hg
    -- left of `k₁` the function `g` is affine
    obtain ⟨A, B, hAB⟩ : ∃ A B : ℝ, ∀ z : S, z ≤ k₁ → g z = A + B * (z : ℝ) := by
      refine ⟨u m - b * m - ∑ k ∈ G, a k * (k : ℝ), b + ∑ k ∈ G, a k, fun z hz => ?_⟩
      have h1 : ∀ k ∈ G, a k * max ((k : ℝ) - z) 0 = a k * (k : ℝ) - a k * z := by
        intro k _
        by_cases hk' : k ∈ insert m F
        · have h2 : (z : ℝ) ≤ k := hz.trans (hkmin k hk')
          rw [max_eq_left (by linarith)]
          ring
        · rw [hsupp k hk']
          ring
      rw [hg]
      dsimp only
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    set α := (g t - u t) / ((k₁ : ℝ) - t) with hα
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.2 (hle t htG htk)) (sub_pos.2 htk).le
    have hαt : α * ((k₁ : ℝ) - t) = g t - u t := div_mul_cancel₀ _ (sub_pos.2 htk).ne'
    have hnew : ∀ z : S, u m + b * ((z : ℝ) - m) -
        ∑ k ∈ G, (a k + if k = k₁ then α else 0) * max ((k : ℝ) - z) 0 =
          g z - α * max ((k₁ : ℝ) - z) 0 := by
      intro z
      have h1 : ∑ k ∈ G, (a k + if k = k₁ then α else 0) * max ((k : ℝ) - z) 0 =
          ∑ k ∈ G, a k * max ((k : ℝ) - z) 0 + α * max ((k₁ : ℝ) - z) 0 := by
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', hkG,
          ↓reduceIte]
      rw [h1, hg]
      ring
    refine ⟨fun k => a k + if k = k₁ then α else 0, t, fun k => ?_, by simp, fun k hk' => ?_,
      fun k hk' => ?_, fun z hz => ?_, fun z hz hzt => ?_⟩
    · refine add_nonneg (ha k) ?_
      split_ifs
      exacts [hα0, le_rfl]
    · rw [Finset.insert_comm] at hk'
      rcases Finset.mem_insert.1 hk' with rfl | hk'
      exacts [le_rfl, (hall k hk').le]
    · rw [Finset.insert_comm, Finset.mem_insert, not_or] at hk'
      dsimp only
      rw [hsupp k hk'.2, ite_eq_right fun e : k = k₁ => hk'.2 (e ▸ hk), add_zero]
    · rw [Finset.insert_comm] at hz
      rw [hnew z]
      rcases Finset.mem_insert.1 hz with rfl | hz
      · rw [max_eq_left (sub_pos.2 htk).le, hαt]
        ring
      · have h1 : (k₁ : ℝ) ≤ z := hkmin z hz
        rw [max_eq_right (by linarith), mul_zero, sub_zero]
        exact heq z hz
    · rw [hnew z]
      have h1 : (z : ℝ) < t := hzt
      rw [max_eq_left (by linarith), hAB z (h1.trans htk).le]
      have h2 := hu z hz t htG k₁ hkG h1 htk
      have h3 : u k₁ = g k₁ := heq k₁ hk
      rw [hAB t htk.le] at hαt
      rw [hAB k₁ le_rfl] at h3
      have h4 : 0 < (k₁ : ℝ) - t := sub_pos.2 htk
      refine le_of_mul_le_mul_right ?_ h4
      have h5 : (A + B * (z : ℝ) - α * ((k₁ : ℝ) - z)) * ((k₁ : ℝ) - t) =
          (A + B * (z : ℝ)) * ((k₁ : ℝ) - t) - (A + B * (t : ℝ) - u t) * ((k₁ : ℝ) - z) := by
        rw [← hαt]
        ring
      rw [h5]
      rw [h3] at h2
      nlinarith [h2]

/-! ### First-order stochastic dominance -/

/-- If the distribution function of `p` is below the one of `q`, then `p` is better for all
functions that are increasing on the prizes in question. -/
theorem EU_le_of_cdf_le {p q : Lottery S} {G : Finset S} (hp : p.weights.support ⊆ G)
    (hq : q.weights.support ⊆ G) {u : S → ℝ} (hu : ∀ x ∈ G, ∀ y ∈ G, x ≤ y → u x ≤ u y)
    (h : ∀ z : S, lotteryCDF p z ≤ lotteryCDF q z) : EU u q ≤ EU u p := by
  obtain ⟨b, c, hb, h1⟩ := exists_step_form hu G (Finset.Subset.refl G)
  have h2 : ∀ r : Lottery S, r.weights.support ⊆ G →
      EU u r = c - ∑ k ∈ G, b k * lotteryCDF r k := by
    intro r hr
    have h3 : EU u r = EU (fun z : S =>
        (-1) * (∑ k ∈ G, b k * (if (z : ℝ) ≤ k then 1 else 0)) + c) r :=
      EU_congr fun z hz => by rw [h1 z (hr hz)]; ring
    rw [h3, EU_affine, EU_sum G b fun (k : S) (z : S) => if (z : ℝ) ≤ k then (1 : ℝ) else 0]
    change -1 * (∑ k ∈ G, b k * lotteryCDF r k) + c = _
    ring
  rw [h2 p hp, h2 q hq]
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ G) => mul_le_mul_of_nonneg_left (h k) (hb k)
  linarith

/-- **First-order stochastic dominance by distribution functions** (Strzalecki, p. 50):
`p ≥_FOSD q` iff `F_p(z) ≤ F_q(z)` for all prizes `z`. -/
theorem claim_4_1_fosd_iff (p q : Lottery S) :
    FOSD p q ↔ ∀ z : S, lotteryCDF p z ≤ lotteryCDF q z := by
  classical
  constructor
  · intro h z
    have h1 := h (fun x => (-1) * (if (x : ℝ) ≤ z then 1 else 0) + 0) fun x y hxy => by
      have hxy' : (x : ℝ) ≤ y := hxy
      dsimp only
      split_ifs with h2 h3 h3
      · exact le_rfl
      · norm_num
      · exact absurd (hxy'.trans h3) h2
      · exact le_rfl
    rw [EU_affine, EU_affine] at h1
    change -1 * lotteryCDF q z + 0 ≤ -1 * lotteryCDF p z + 0 at h1
    linarith
  · intro h u hu
    exact EU_le_of_cdf_le (Finset.subset_union_left (s₂ := q.weights.support))
      Finset.subset_union_right (fun x _ y _ hxy => hu hxy) h

/-- First-order stochastic dominance in terms of upper tails (Strzalecki, p. 50): the probability of
getting at least `z` is higher under `p` than under `q`, for any prize `z`. -/
theorem claim_4_1_fosd_tails {p q : Lottery S} (h : FOSD p q) (z : S) :
    EU (fun x : S => if (z : ℝ) ≤ x then 1 else 0) q ≤
      EU (fun x : S => if (z : ℝ) ≤ x then 1 else 0) p :=
  h _ fun x y hxy => by
    have hxy' : (x : ℝ) ≤ y := hxy
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (h2.trans hxy') h3
    · norm_num
    · exact le_rfl

/-- **Upper tails characterize first-order stochastic dominance** (Strzalecki, p. 50, "in other
words"): `p ≥_FOSD q` iff for every prize `z` the probability of getting at least `z` is higher
under `p`. -/
theorem claim_4_1_fosd_tails_iff (p q : Lottery S) :
    FOSD p q ↔ ∀ z : S, EU (fun x : S => if (z : ℝ) ≤ x then 1 else 0) q ≤
      EU (fun x : S => if (z : ℝ) ≤ x then 1 else 0) p := by
  classical
  refine ⟨claim_4_1_fosd_tails, fun h => (claim_4_1_fosd_iff p q).2 fun z => ?_⟩
  set G := p.weights.support ∪ q.weights.support with hG
  have hp : p.weights.support ⊆ G := Finset.subset_union_left
  have hq : q.weights.support ⊆ G := Finset.subset_union_right
  by_cases hne : (G.filter fun x : S => (z : ℝ) < x).Nonempty
  · -- the next prize after `z`
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (fun x : S => x) hne
    have hy' := (Finset.mem_filter.1 hy).2
    have h1 : ∀ r : Lottery S, r.weights.support ⊆ G → lotteryCDF r z =
        (-1) * EU (fun x : S => if (y : ℝ) ≤ x then (1 : ℝ) else 0) r + 1 := by
      intro r hr
      rw [← EU_affine]
      refine EU_congr fun x hx => ?_
      by_cases h2 : (x : ℝ) ≤ z
      · rw [ite_eq_left h2, ite_eq_right (not_le.2 (h2.trans_lt hy'))]
        norm_num
      · have h3 : (y : ℝ) ≤ x := hmin x (Finset.mem_filter.2 ⟨hr hx, not_le.1 h2⟩)
        rw [ite_eq_right h2, ite_eq_left h3]
        norm_num
    rw [h1 p hp, h1 q hq]
    linarith [h y]
  · have h1 : ∀ r : Lottery S, r.weights.support ⊆ G → lotteryCDF r z = 1 := by
      intro r hr
      rw [← EU_const 1 r]
      refine EU_congr fun x hx => ite_eq_left ?_
      by_contra h2
      exact hne ⟨x, Finset.mem_filter.2 ⟨hr hx, not_le.1 h2⟩⟩
    rw [h1 p hp, h1 q hq]

/-! ### The concave order and second-order stochastic dominance -/

/-- If the integrated distribution function of `p` is below the one of `q`, then `p` is better for
all functions that are concave on the prizes in question, provided that the means are equal or that
the function is increasing. -/
theorem EU_le_of_shortfall_le {p q : Lottery S} {G : Finset S} (hp : p.weights.support ⊆ G)
    (hq : q.weights.support ⊆ G) {u : S → ℝ} (hu : ConcaveOnFinset u G)
    (h : ∀ x : S, expectedShortfall p x ≤ expectedShortfall q x)
    (hm : mean p = mean q ∨
      (∀ x ∈ G, ∀ y ∈ G, x ≤ y → u x ≤ u y) ∧ mean q ≤ mean p) : EU u q ≤ EU u p := by
  obtain ⟨m, hmG, hmax⟩ := G.exists_max_image (fun z => z) (p.support_weights_nonempty.mono hp)
  obtain ⟨a, b, ha, hb, h1⟩ := exists_kink_form hu hmG hmax
  have h2 : ∀ r : Lottery S, r.weights.support ⊆ G →
      EU u r = u m + b * (mean r - m) - ∑ k ∈ G, a k * expectedShortfall r k := by
    intro r hr
    have h3 : EU u r = EU (fun z : S => (b * (z : ℝ) + (u m - b * m)) +
        ((-1) * (∑ k ∈ G, a k * max ((k : ℝ) - z) 0) + 0)) r :=
      EU_congr fun z hz => by rw [h1 z (hr hz)]; ring
    rw [h3, EU_add, EU_affine, EU_affine, EU_sum G a fun (k : S) (z : S) => max ((k : ℝ) - z) 0]
    change b * mean r + (u m - b * m) + (-1 * (∑ k ∈ G, a k * expectedShortfall r k) + 0) = _
    ring
  rw [h2 p hp, h2 q hq]
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ G) => mul_le_mul_of_nonneg_left (h k) (ha k)
  rcases hm with hm | ⟨hm1, hm2⟩
  · rw [hm]
    linarith
  · have := mul_le_mul_of_nonneg_left hm2 (hb hm1)
    linarith

theorem concaveOnPrizes_shortfall (x : ℝ) :
    ConcaveOnPrizes fun z : S => (-1) * max (x - (z : ℝ)) 0 + 0 := by
  intro y y' m a h0 h1 hm
  have h2 : max (x - (m : ℝ)) 0 ≤ a * max (x - (y : ℝ)) 0 + (1 - a) * max (x - (y' : ℝ)) 0 := by
    have e1 := mul_le_mul_of_nonneg_left (le_max_left (x - (y : ℝ)) 0) h0.le
    have e2 := mul_le_mul_of_nonneg_left (le_max_left (x - (y' : ℝ)) 0) (sub_pos.2 h1).le
    have e3 := mul_nonneg h0.le (le_max_right (x - (y : ℝ)) 0)
    have e4 := mul_nonneg (sub_pos.2 h1).le (le_max_right (x - (y' : ℝ)) 0)
    refine max_le ?_ (by linarith)
    rw [hm]
    linarith
  linarith

theorem monotone_shortfall (x : ℝ) : Monotone fun z : S => (-1) * max (x - (z : ℝ)) 0 + 0 := by
  intro y y' h
  have h1 : (y : ℝ) ≤ y' := h
  have h2 : max (x - (y' : ℝ)) 0 ≤ max (x - (y : ℝ)) 0 := max_le_max_right 0 (by linarith)
  dsimp only
  linarith

/-- For large `x` the expected shortfall is `x` minus the mean. -/
theorem exists_shortfall_eq_mean (p q : Lottery S) : ∃ x : ℝ,
    expectedShortfall p x = x - mean p ∧ expectedShortfall q x = x - mean q := by
  classical
  obtain ⟨m, -, hmax⟩ := (p.weights.support ∪ q.weights.support).exists_max_image (fun z => z)
    (p.support_weights_nonempty.mono Finset.subset_union_left)
  have h1 : ∀ r : Lottery S, r.weights.support ⊆ p.weights.support ∪ q.weights.support →
      expectedShortfall r m = m - mean r := by
    intro r hr
    have h2 : expectedShortfall r m = EU (fun z : S => (-1) * (z : ℝ) + m) r :=
      EU_congr fun z hz => by
        have h3 : (z : ℝ) ≤ m := hmax z (hr hz)
        rw [max_eq_left (by linarith)]
        ring
    rw [h2, EU_affine]
    change -1 * mean r + m = _
    ring
  exact ⟨m, h1 p Finset.subset_union_left, h1 q Finset.subset_union_right⟩

/-- **The concave order implies equal expectations** (Strzalecki, p. 50, "why?"): the functions `z`
and `-z` are both concave. -/
theorem claim_4_1_concave_order_mean {p q : Lottery S} (h : ConcaveOrder p q) :
    mean p = mean q := by
  have hc : ∀ c : ℝ, ConcaveOnPrizes fun z : S => c * (z : ℝ) + 0 := by
    intro c x y m a _ _ hm
    dsimp only
    rw [hm]
    exact le_of_eq (by ring)
  have h1 := h _ (hc 1)
  have h2 := h _ (hc (-1))
  rw [EU_affine, EU_affine] at h1 h2
  change 1 * mean q + 0 ≤ 1 * mean p + 0 at h1
  change -1 * mean q + 0 ≤ -1 * mean p + 0 at h2
  linarith

theorem ConcaveOrder.shortfall_le {p q : Lottery S} (h : ConcaveOrder p q) (x : ℝ) :
    expectedShortfall p x ≤ expectedShortfall q x := by
  have h1 := h _ (concaveOnPrizes_shortfall x)
  rw [EU_affine, EU_affine] at h1
  change -1 * expectedShortfall q x + 0 ≤ -1 * expectedShortfall p x + 0 at h1
  linarith

/-- **The concave order by distribution functions** (Strzalecki, p. 50): for lotteries with the same
mean `p ≥_cv q` iff `∫_{-∞}^x F_p(t) dt ≤ ∫_{-∞}^x F_q(t) dt` for all `x`. -/
theorem claim_4_1_concave_order_iff {p q : Lottery S} (hm : mean p = mean q) :
    ConcaveOrder p q ↔
      ∀ x : ℝ, ∫ t in Set.Iic x, lotteryCDF p t ≤ ∫ t in Set.Iic x, lotteryCDF q t := by
  classical
  simp only [integral_lotteryCDF]
  refine ⟨fun h => h.shortfall_le, fun h u hu => ?_⟩
  exact EU_le_of_shortfall_le (Finset.subset_union_left (s₂ := q.weights.support))
    Finset.subset_union_right (fun _ _ _ _ _ _ h1 h2 => hu.slope h1 h2) (fun x => h x) (Or.inl hm)

/-- **Second-order stochastic dominance by distribution functions** (Strzalecki, p. 50): for any two
lotteries `p ≥_SOSD q` iff `∫_{-∞}^x F_p(t) dt ≤ ∫_{-∞}^x F_q(t) dt` for all `x`. -/
theorem claim_4_1_sosd_iff (p q : Lottery S) :
    SOSD p q ↔ ∀ x : ℝ, ∫ t in Set.Iic x, lotteryCDF p t ≤ ∫ t in Set.Iic x, lotteryCDF q t := by
  classical
  simp only [integral_lotteryCDF]
  constructor
  · intro h x
    have h1 := h _ (monotone_shortfall x) (concaveOnPrizes_shortfall x)
    rw [EU_affine, EU_affine] at h1
    change -1 * expectedShortfall q x + 0 ≤ -1 * expectedShortfall p x + 0 at h1
    linarith
  · intro h u hu hc
    obtain ⟨x, h1, h2⟩ := exists_shortfall_eq_mean p q
    have h3 := h x
    rw [h1, h2] at h3
    exact EU_le_of_shortfall_le (Finset.subset_union_left (s₂ := q.weights.support))
      Finset.subset_union_right (fun _ _ _ _ _ _ h1 h2 => hc.slope h1 h2) (fun x => h x)
      (Or.inr ⟨fun x _ y _ hxy => hu hxy, by linarith⟩)

/-- First-order dominance and the concave order both imply second-order dominance (Strzalecki,
p. 50, from the definitions). -/
theorem claim_4_1_sosd_of {p q : Lottery S} (h : FOSD p q ∨ ConcaveOrder p q) : SOSD p q :=
  fun u hu hc => h.elim (fun h => h u hu) fun h => h u hc

/-- **The three dominance relations are transitive** (Strzalecki, p. 50); they are also
reflexive. -/
theorem claim_4_1_dominance_transitive :
    (∀ p q r : Lottery S, FOSD p q → FOSD q r → FOSD p r) ∧
      (∀ p q r : Lottery S, ConcaveOrder p q → ConcaveOrder q r → ConcaveOrder p r) ∧
      (∀ p q r : Lottery S, SOSD p q → SOSD q r → SOSD p r) ∧
      ∀ p : Lottery S, FOSD p p ∧ ConcaveOrder p p ∧ SOSD p p :=
  ⟨fun _ _ _ h1 h2 u hu => (h2 u hu).trans (h1 u hu),
    fun _ _ _ h1 h2 u hu => (h2 u hu).trans (h1 u hu),
    fun _ _ _ h1 h2 u hu hc => (h2 u hu hc).trans (h1 u hu hc),
    fun _ => ⟨fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ => le_rfl⟩⟩

/-- **The three dominance relations are incomplete** (Strzalecki, p. 50): for prizes in `ℝ` there
are pairs of lotteries that are not ordered. -/
theorem claim_4_1_dominance_incomplete :
    (∃ p q : Lottery (Set.univ : Set ℝ), ¬ FOSD p q ∧ ¬ FOSD q p) ∧
      (∃ p q : Lottery (Set.univ : Set ℝ), ¬ ConcaveOrder p q ∧ ¬ ConcaveOrder q p) ∧
      ∃ p q : Lottery (Set.univ : Set ℝ), ¬ SOSD p q ∧ ¬ SOSD q p := by
  let d : ℝ → Lottery (Set.univ : Set ℝ) := fun x => pointMass ⟨x, trivial⟩
  let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hh : (h : ℝ) = 1 / 2 := rfl
  have hstep : ∀ c : ℝ,
      Monotone fun z : (Set.univ : Set ℝ) => if c ≤ (z : ℝ) then (1 : ℝ) else 0 := by
    intro c x y hxy
    have hxy' : (x : ℝ) ≤ y := hxy
    dsimp only
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (h2.trans hxy') h3
    · norm_num
    · exact le_rfl
  refine ⟨⟨d 1, mix h (d 0) (d 2), fun h1 => ?_, fun h1 => ?_⟩, ⟨d 0, d 1, fun h1 => ?_,
    fun h1 => ?_⟩, ⟨d 1, mix h (d 0) (d 10), fun h1 => ?_, fun h1 => ?_⟩⟩
  · have h2 := h1 _ (hstep 2)
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, hh] at h2
    norm_num at h2
  · have h2 := h1 _ (hstep 1)
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, hh] at h2
    norm_num at h2
  · have h2 := claim_4_1_concave_order_mean h1
    rw [mean_pointMass, mean_pointMass] at h2
    norm_num at h2
  · have h2 := claim_4_1_concave_order_mean h1
    rw [mean_pointMass, mean_pointMass] at h2
    norm_num at h2
  · have h2 := h1 (fun z => (z : ℝ)) (fun _ _ h => h) fun x y m a _ _ hm => hm.ge
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, hh] at h2
    norm_num at h2
  · have h2 := h1 _ (monotone_shortfall 1) (concaveOnPrizes_shortfall 1)
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, hh] at h2
    norm_num at h2

/-! ### Strict comparisons -/

/-- If all small perturbations of `u` are weakly better under `p`, then `u` is strictly better,
unless the lotteries are equal. -/
theorem EU_lt_of_perturb {p q : Lottery S} (hpq : p ≠ q) {u : S → ℝ}
    (h : ∀ g : S → ℝ, ∃ e > 0, EU (fun z => u z + e * g z) q ≤ EU (fun z => u z + e * g z) p) :
    EU u q < EU u p := by
  have key : ∀ g : S → ℝ, ∃ e > 0, EU u q + e * EU g q ≤ EU u p + e * EU g p := by
    intro g
    obtain ⟨e, he, h1⟩ := h g
    have h2 : ∀ r : Lottery S, EU (fun z => u z + e * g z) r = EU u r + e * EU g r := by
      intro r
      have h3 := EU_affine g e 0 r
      simp only [add_zero] at h3
      rw [EU_add, h3]
    rw [h2, h2] at h1
    exact ⟨e, he, h1⟩
  have hle : EU u q ≤ EU u p := by
    obtain ⟨e, -, h1⟩ := key fun _ => 0
    rw [EU_const, EU_const] at h1
    linarith
  refine lt_of_le_of_ne hle fun he => hpq (lottery_ext_EU fun g => ?_)
  have h3 : ∀ g : S → ℝ, EU g q ≤ EU g p := by
    intro g
    obtain ⟨e, he', h1⟩ := key g
    rw [he] at h1
    exact le_of_mul_le_mul_left (by linarith) he'
  have h4 := h3 fun z => (-1) * g z + 0
  rw [EU_affine, EU_affine] at h4
  linarith [h3 g]

/-- **A strictly increasing utility strictly prefers a dominating lottery** (used on p. 58). -/
theorem FOSD.EU_lt {p q : Lottery S} (h : FOSD p q) (hpq : p ≠ q) {u : S → ℝ}
    (hu : StrictMono u) : EU u q < EU u p := by
  classical
  refine EU_lt_of_perturb hpq fun g => ?_
  set G := p.weights.support ∪ q.weights.support with hG
  have h1 : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ x ∈ G, ∀ y ∈ G,
      x ≤ y → u x + e * g x ≤ u y + e * g y := by
    refine (Filter.eventually_all_finset G).2 fun x _ => (Filter.eventually_all_finset G).2
      fun y _ => ?_
    by_cases hxy : x < y
    · have h2 : Filter.Tendsto (fun e : ℝ => u y + e * g y - (u x + e * g x)) (nhds 0)
          (nhds (u y + 0 * g y - (u x + 0 * g x))) :=
        (Continuous.tendsto (by fun_prop) 0)
      have h3 : 0 < u y + 0 * g y - (u x + 0 * g x) := by
        have := hu hxy
        linarith
      exact ((h2.mono_left nhdsWithin_le_nhds).eventually_const_lt h3).mono fun e he _ => by
        linarith
    · refine Filter.Eventually.of_forall fun e hle => ?_
      rw [le_antisymm hle (not_lt.1 hxy)]
  obtain ⟨e, h2, he⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, he, EU_le_of_cdf_le Finset.subset_union_left Finset.subset_union_right h2
    ((claim_4_1_fosd_iff p q).1 h)⟩

/-- Strict concavity on a set of prizes, in the form of slopes. -/
def StrictConcaveOnPrizes (u : S → ℝ) : Prop :=
  ∀ x m y : S, (x : ℝ) < m → (m : ℝ) < y →
    (u y - u m) * ((m : ℝ) - x) < (u m - u x) * ((y : ℝ) - m)

/-- **A strictly concave utility strictly prefers a lottery to a mean-preserving spread** (used on
p. 59). -/
theorem ConcaveOrder.EU_lt {p q : Lottery S} (h : ConcaveOrder p q) (hpq : p ≠ q) {u : S → ℝ}
    (hu : StrictConcaveOnPrizes u) : EU u q < EU u p := by
  classical
  refine EU_lt_of_perturb hpq fun g => ?_
  set G := p.weights.support ∪ q.weights.support with hG
  have h1 : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), ConcaveOnFinset (fun z => u z + e * g z) G := by
    refine (Filter.eventually_all_finset G).2 fun x _ => (Filter.eventually_all_finset G).2
      fun m _ => (Filter.eventually_all_finset G).2 fun y _ => ?_
    by_cases hxy : (x : ℝ) < m ∧ (m : ℝ) < y
    · have h2 : Filter.Tendsto (fun e : ℝ => (u m + e * g m - (u x + e * g x)) * ((y : ℝ) - m) -
          (u y + e * g y - (u m + e * g m)) * ((m : ℝ) - x)) (nhds 0)
          (nhds ((u m + 0 * g m - (u x + 0 * g x)) * ((y : ℝ) - m) -
            (u y + 0 * g y - (u m + 0 * g m)) * ((m : ℝ) - x))) :=
        (Continuous.tendsto (by fun_prop) 0)
      have h3 : 0 < (u m + 0 * g m - (u x + 0 * g x)) * ((y : ℝ) - m) -
            (u y + 0 * g y - (u m + 0 * g m)) * ((m : ℝ) - x) := by
        have := hu x m y hxy.1 hxy.2
        simp only [zero_mul, add_zero]
        linarith
      exact ((h2.mono_left nhdsWithin_le_nhds).eventually_const_lt h3).mono fun e he _ _ => by
        linarith
    · exact Filter.Eventually.of_forall fun e h4 h5 => absurd ⟨h4, h5⟩ hxy
  obtain ⟨e, h2, he⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, he, EU_le_of_shortfall_le Finset.subset_union_left Finset.subset_union_right h2
    (fun x => h.shortfall_le x) (Or.inl (claim_4_1_concave_order_mean h))⟩

/-- **Mean-preserving spreads exist**: a lottery over two prizes, compared with its mean. -/
theorem claim_4_1_spread_instance {x y m : S} {a : ℝ} (h0 : 0 < a) (h1 : a < 1)
    (hm : (m : ℝ) = a * x + (1 - a) * y) :
    ConcaveOrder (pointMass m) (mix ⟨a, h0.le, h1.le⟩ (pointMass x) (pointMass y)) := by
  intro u hu
  rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass]
  exact hu x y m a h0 h1 hm

end Strzalecki.StochasticRisk
