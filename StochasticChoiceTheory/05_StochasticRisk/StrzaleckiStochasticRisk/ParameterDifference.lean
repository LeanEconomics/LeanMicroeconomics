/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiStochasticRisk.CaraCrra
import StrzaleckiStochasticRisk.ExponentialSums

/-!
# The CARA and CRRA value of a spread as a function of risk aversion

Strzalecki, *Stochastic Choice Theory*, Section 4.6 (pp. 58-59). Let `p` be a mean-preserving spread
of `q`. The difference `E_p u_θ - E_q u_θ` of the expected CARA or CRRA utilities is negative for
`θ > 0`. For large `θ` it is governed by the least prize to which the two lotteries give different
probabilities: the difference is eventually strictly increasing in `θ` if this prize is nonnegative
(CARA) or at least `1` (CRRA), and eventually strictly decreasing otherwise. For two different
lotteries the difference is zero only for countably many `θ`.
-/

namespace Strzalecki.StochasticRisk

variable {S : Set ℝ}

/-- The prizes at which two different lotteries differ, and the least one of them. -/
theorem exists_least_difference {p q : Lottery S} (hpq : p ≠ q) {w : S → ℝ} (hw : StrictMono w) :
    ∃ (F : Finset S) (z₀ : S), z₀ ∈ F ∧ (∀ z, z ∈ F ↔ p.weights z ≠ q.weights z) ∧
      ∀ z ∈ F, z ≠ z₀ → w z₀ < w z := by
  classical
  let F := (p.weights.support ∪ q.weights.support).filter fun z => p.weights z ≠ q.weights z
  have hF : ∀ z, z ∈ F ↔ p.weights z ≠ q.weights z := by
    intro z
    simp only [F, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff,
      and_iff_right_iff_imp]
    intro h
    by_contra hn
    push Not at hn
    exact h (hn.1.trans hn.2.symm)
  have hne : F.Nonempty := by
    by_contra hn
    refine hpq (lottery_ext fun z => ?_)
    by_contra h
    exact hn ⟨z, (hF z).2 h⟩
  exact ⟨F, F.min' hne, F.min'_mem hne, hF, fun z hz h =>
    hw (lt_of_le_of_ne (F.min'_le z hz) h.symm)⟩

/-- The difference of expected utilities as an exponential sum. -/
theorem difference_eq_expSum {p q : Lottery S} {F : Finset S}
    (hF : ∀ z, z ∈ F ↔ p.weights z ≠ q.weights z) {f w : S → ℝ} {s d : ℝ}
    (hf : ∀ z, f z = -s⁻¹ * Real.exp (-s * w z) + d) :
    EU f q - EU f p = s⁻¹ * expSum F (fun z => p.weights z - q.weights z) w s := by
  classical
  have h1 : F ⊆ p.weights.support ∪ q.weights.support := by
    intro z hz
    by_contra hn
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hn
    exact (hF z).1 hz (hn.1.trans hn.2.symm)
  have h2 : expSum F (fun z => p.weights z - q.weights z) w s =
      EU (fun z => Real.exp (-s * w z)) p - EU (fun z => Real.exp (-s * w z)) q := by
    rw [EU_eq_sum _ (Finset.subset_union_left (s₂ := q.weights.support)),
      EU_eq_sum _ (Finset.subset_union_right (s₁ := p.weights.support)),
      ← Finset.sum_sub_distrib, expSum]
    refine (Finset.sum_subset h1 fun z _ hz => ?_).trans (Finset.sum_congr rfl fun z _ => by ring)
    have h3 : p.weights z = q.weights z := by
      by_contra h
      exact hz ((hF z).2 h)
    simp only [h3, sub_self, zero_mul]
  rw [show f = fun z => -s⁻¹ * Real.exp (-s * w z) + d from funext hf, EU_affine, EU_affine, h2]
  ring

/-- A family of exponential utilities, shifted and scaled: CARA with `w z = z`, and CRRA with
`w z = log z` and the parameter moved by one. -/
theorem statics_of_shape {f : ℝ → S → ℝ} {w : S → ℝ} {e : ℝ → ℝ}
    (hw : StrictMono w) (hf : ∀ s, s ≠ 0 → ∀ z, f s z = -s⁻¹ * Real.exp (-s * w z) + e s)
    {p q : Lottery S} (hpq : p ≠ q) (hs : ∀ s, 0 < s → EU (f s) p < EU (f s) q) :
    ((∀ z, p.weights z ≠ q.weights z → 0 ≤ w z) →
      ∃ T, StrictMonoOn (fun s => EU (f s) p - EU (f s) q) (Set.Ici T)) ∧
    ((∃ z, p.weights z ≠ q.weights z ∧ w z < 0) →
      ∃ T, StrictAntiOn (fun s => EU (f s) p - EU (f s) q) (Set.Ici T)) := by
  obtain ⟨F, z₀, h0, hF, hmin⟩ := exists_least_difference hpq hw
  have hc : 0 < p.weights z₀ - q.weights z₀ := by
    refine lt_of_le_of_ne (not_lt.1 fun hn => ?_) (sub_ne_zero.2 ((hF z₀).1 h0)).symm
    have hF' : ∀ z, z ∈ F ↔ q.weights z ≠ p.weights z := fun z => (hF z).trans ne_comm
    obtain ⟨s, h1, h2⟩ := ((eventually_expSum_pos (c := fun z => q.weights z - p.weights z) h0
      (by linarith) hmin).and (Filter.eventually_gt_atTop 0)).exists
    have h3 := difference_eq_expSum hF' (hf s h2.ne')
    have h4 := mul_pos (inv_pos.2 h2) h1
    linarith [hs s h2]
  have key : ∀ s, 0 < s → EU (f s) p - EU (f s) q =
      -(s⁻¹ * expSum F (fun z => p.weights z - q.weights z) w s) := fun s h => by
    rw [← difference_eq_expSum hF (hf s h.ne')]
    ring
  constructor
  · intro h
    obtain ⟨T, hT, h1⟩ := expSum_div_strictAntiOn (c := fun z => p.weights z - q.weights z) h0 hc
      hmin (h z₀ ((hF z₀).1 h0))
    refine ⟨T, fun s hs' t ht hst => ?_⟩
    simp only
    rw [key s (lt_of_lt_of_le hT hs'), key t (lt_of_lt_of_le hT ht)]
    exact neg_lt_neg (h1 hs' ht hst)
  · rintro ⟨z, hz, hz0⟩
    have h2 : w z₀ < 0 := by
      by_cases e : z = z₀
      · rwa [← e]
      · exact (hmin z ((hF z).2 hz) e).trans hz0
    obtain ⟨T, hT, h1⟩ := expSum_div_strictMonoOn (c := fun z => p.weights z - q.weights z) h0 hc
      hmin h2
    refine ⟨T, fun s hs' t ht hst => ?_⟩
    simp only
    rw [key s (lt_of_lt_of_le hT hs'), key t (lt_of_lt_of_le hT ht)]
    exact neg_lt_neg (h1 hs' ht hst)

/-- Two different lotteries tie only for countably many parameters. -/
theorem countable_ties_of_shape {f : ℝ → S → ℝ} {w : S → ℝ} {e : ℝ → ℝ} (hw : StrictMono w)
    (hf : ∀ s, s ≠ 0 → ∀ z, f s z = -s⁻¹ * Real.exp (-s * w z) + e s) {p q : Lottery S}
    (hpq : p ≠ q) : {s | EU (f s) p = EU (f s) q}.Countable := by
  have key : ∀ (p q : Lottery S) (F : Finset S) (z₀ : S), z₀ ∈ F →
      (∀ z, z ∈ F ↔ p.weights z ≠ q.weights z) → (∀ z ∈ F, z ≠ z₀ → w z₀ < w z) →
      q.weights z₀ < p.weights z₀ → {s | EU (f s) p = EU (f s) q}.Countable := by
    intro p q F z₀ h0 hF hmin hlt
    refine ((countable_zeros (c := fun z => p.weights z - q.weights z) h0 (sub_pos.2 hlt)
      hmin).union (Set.countable_singleton 0)).mono fun s hs => ?_
    by_cases h : s = 0
    · exact Or.inr h
    · refine Or.inl ?_
      have h1 := difference_eq_expSum hF (hf s h)
      have hs' : EU (f s) p = EU (f s) q := hs
      rw [hs', sub_self] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero h)
  obtain ⟨F, z₀, h0, hF, hmin⟩ := exists_least_difference hpq hw
  rcases lt_or_gt_of_ne ((hF z₀).1 h0) with h | h
  · have := key q p F z₀ h0 (fun z => (hF z).trans ne_comm) hmin h
    simpa only [eq_comm] using this
  · exact key p q F z₀ h0 hF hmin h

theorem cara_shape (s : ℝ) (hs : s ≠ 0) (z : ℝ) : cara s z = -s⁻¹ * Real.exp (-s * z) + 0 := by
  rw [cara, ite_eq_right hs]
  ring

theorem crra_shape (s : ℝ) (hs : s ≠ 0) {z : ℝ} (hz : 0 < z) :
    crra (s + 1) z = -s⁻¹ * Real.exp (-s * Real.log z) + s⁻¹ := by
  rw [crra, ite_eq_right (by simpa using hs), Real.rpow_def_of_pos hz,
    show 1 - (s + 1) = -s by ring, show Real.log z * -s = -s * Real.log z by ring]
  field_simp
  ring

theorem strictMono_log_prize (hS : S ⊆ Set.Ioi 0) : StrictMono fun z : S => Real.log z :=
  fun x _ hxy => Real.log_lt_log (hS x.2) hxy

/-- The CARA value of a spread `p` of `q`, relative to `q`, for large `θ`. -/
theorem cara_difference_statics {p q : Lottery S} (h : ConcaveOrder q p) (hpq : p ≠ q) :
    ((∀ z : S, p.weights z ≠ q.weights z → 0 ≤ (z : ℝ)) → ∃ T, StrictMonoOn (fun θ =>
      EU (fun z : S => cara θ z) p - EU (fun z : S => cara θ z) q) (Set.Ici T)) ∧
    ((∃ z : S, p.weights z ≠ q.weights z ∧ (z : ℝ) < 0) → ∃ T, StrictAntiOn (fun θ =>
      EU (fun z : S => cara θ z) p - EU (fun z : S => cara θ z) q) (Set.Ici T)) :=
  statics_of_shape (f := fun θ z => cara θ z) (w := fun z : S => (z : ℝ)) (e := fun _ => 0)
    (fun _ _ h => h) (fun s hs z => cara_shape s hs z) hpq fun s hs =>
      not_le.1 fun hn => absurd ((cara_spread_iff h hpq s).1 hn) (not_le.2 hs)

/-- The CRRA value of a spread `p` of `q`, relative to `q`, for large `θ`. -/
theorem crra_difference_statics (hS : S ⊆ Set.Ioi 0) {p q : Lottery S} (h : ConcaveOrder q p)
    (hpq : p ≠ q) :
    ((∀ z : S, p.weights z ≠ q.weights z → 1 ≤ (z : ℝ)) → ∃ T, StrictMonoOn (fun θ =>
      EU (fun z : S => crra θ z) p - EU (fun z : S => crra θ z) q) (Set.Ici T)) ∧
    ((∃ z : S, p.weights z ≠ q.weights z ∧ (z : ℝ) < 1) → ∃ T, StrictAntiOn (fun θ =>
      EU (fun z : S => crra θ z) p - EU (fun z : S => crra θ z) q) (Set.Ici T)) := by
  obtain ⟨h1, h2⟩ := statics_of_shape (f := fun θ (z : S) => crra (θ + 1) z)
    (w := fun z : S => Real.log z) (e := fun s => s⁻¹) (strictMono_log_prize hS)
    (fun s hs z => crra_shape s hs (hS z.2)) hpq fun s hs =>
      not_le.1 fun hn => absurd ((crra_spread_iff hS h hpq (s + 1)).1 hn) (by linarith)
  constructor
  · intro h3
    obtain ⟨T, hT⟩ := h1 fun z hz => Real.log_nonneg (h3 z hz)
    refine ⟨T + 1, fun s hs t ht hst => ?_⟩
    have hs' : T + 1 ≤ s := hs
    have ht' : T + 1 ≤ t := ht
    have := hT (a := s - 1) (b := t - 1) (Set.mem_Ici.2 (by linarith))
      (Set.mem_Ici.2 (by linarith)) (by linarith)
    simpa only [sub_add_cancel] using this
  · rintro ⟨z, hz, hz1⟩
    obtain ⟨T, hT⟩ := h2 ⟨z, hz, Real.log_neg (hS z.2) hz1⟩
    refine ⟨T + 1, fun s hs t ht hst => ?_⟩
    have hs' : T + 1 ≤ s := hs
    have ht' : T + 1 ≤ t := ht
    have := hT (a := s - 1) (b := t - 1) (Set.mem_Ici.2 (by linarith))
      (Set.mem_Ici.2 (by linarith)) (by linarith)
    simpa only [sub_add_cancel] using this

/-- Two different lotteries are equally good for only countably many CARA parameters. -/
theorem cara_countable_ties {p q : Lottery S} (hpq : p ≠ q) :
    {θ | EU (fun z : S => cara θ z) p = EU (fun z : S => cara θ z) q}.Countable :=
  countable_ties_of_shape (f := fun θ z => cara θ z) (w := fun z : S => (z : ℝ)) (e := fun _ => 0)
    (fun _ _ h => h) (fun s hs z => cara_shape s hs z) hpq

/-- Two different lotteries are equally good for only countably many CRRA parameters. -/
theorem crra_countable_ties (hS : S ⊆ Set.Ioi 0) {p q : Lottery S} (hpq : p ≠ q) :
    {θ | EU (fun z : S => crra θ z) p = EU (fun z : S => crra θ z) q}.Countable := by
  have h := countable_ties_of_shape (f := fun θ (z : S) => crra (θ + 1) z)
    (w := fun z : S => Real.log z) (e := fun s => s⁻¹) (strictMono_log_prize hS)
    (fun s hs z => crra_shape s hs (hS z.2)) hpq
  refine (h.image fun s => s + 1).mono ?_
  intro θ hθ
  refine ⟨θ - 1, ?_, sub_add_cancel θ 1⟩
  simpa only [Set.mem_ofPred_eq, sub_add_cancel] using hθ

end Strzalecki.StochasticRisk
