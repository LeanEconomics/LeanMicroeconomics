/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEUncertainty.ObjectiveData
import CEFoundations.CyclicOrder

/-!
# First-order conditions for expected utility without differentiability

Chambers and Echenique, *Revealed Preference Theory*, proof of Theorem 8.3 (pp. 120-121): the two
steps between a concave rationalizing utility and multipliers with monotone marginal utilities.

The book takes the multipliers from a theorem on concave programs and an element of the
superdifferential of `u` at zero consumption. That superdifferential can be empty, for instance for
`u = √`, so the multipliers are constructed here from the smallest slope of the chords on the left
of each positive quantity (the left derivative), and a zero bundle gets a large multiplier. The
measure may have states of probability zero, which is needed in Section 8.2.2.
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

/-- The infimum of the slopes of the chords from the left, that is, the left derivative of a
concave function. -/
noncomputable def firstLeftSlope (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf {m | ∃ s, 0 ≤ s ∧ s < t ∧ m = (u t - u s) / (t - s)}

variable {u : ℝ → ℝ}

/-- The chord slopes on the left are bounded below by the increment on the right. -/
theorem first_slope_lower (hu : IsRiskAverseUtility u) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    u (t + 1) - u t ≤ (u t - u s) / (t - s) := by
  have h := hu.concave.slope_anti_adjacent (x := s) (y := t) (z := t + 1) hs
    (show (0 : ℝ) ≤ t + 1 by linarith) hst (by linarith)
  simpa using h

/-- The left slope is a lower bound of the chord slopes. -/
theorem firstLeftSlope_le (hu : IsRiskAverseUtility u) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    firstLeftSlope u t ≤ (u t - u s) / (t - s) := by
  refine csInf_le ⟨u (t + 1) - u t, ?_⟩ ⟨s, hs, hst, rfl⟩
  rintro _ ⟨s', hs', hst', rfl⟩
  exact first_slope_lower hu hs' hst'

/-- The left slope of a strictly increasing concave function is positive. -/
theorem firstLeftSlope_pos (hu : IsRiskAverseUtility u) {t : ℝ} (ht : 0 < t) :
    0 < firstLeftSlope u t := by
  have h1 : 0 < u (t + 1) - u t :=
    sub_pos.2 (hu.strictMono ht.le (show (0 : ℝ) ≤ t + 1 by linarith) (by linarith))
  refine h1.trans_le (le_csInf ⟨_, 0, le_rfl, ht, rfl⟩ ?_)
  rintro _ ⟨s, hs, hst, rfl⟩
  exact first_slope_lower hu hs hst

/-- A small increase below `t` is worth at least the left slope at `t`. -/
theorem firstLeftSlope_gain (hu : IsRiskAverseUtility u) {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hst : s + h ≤ t) : h * firstLeftSlope u t ≤ u (s + h) - u s := by
  have key : firstLeftSlope u t ≤ (u (s + h) - u s) / (s + h - s) := by
    rcases hst.eq_or_lt with rfl | hlt
    · exact firstLeftSlope_le hu hs (by linarith)
    · exact (firstLeftSlope_le hu (by linarith) hlt).trans
        (hu.concave.slope_anti_adjacent (x := s) (y := s + h) (z := t) hs
          (show (0 : ℝ) ≤ t by linarith) (by linarith) hlt)
  rw [add_sub_cancel_left, le_div_iff₀ hh] at key
  linarith

/-- The left slope is antitone. -/
theorem firstLeftSlope_anti (hu : IsRiskAverseUtility u) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    firstLeftSlope u t ≤ firstLeftSlope u s := by
  refine le_csInf ⟨_, 0, le_rfl, hs, rfl⟩ ?_
  rintro _ ⟨r, hr, hrs, rfl⟩
  have h := firstLeftSlope_gain hu (s := r) (h := s - r) (t := t) hr (by linarith) (by linarith)
  rw [le_div_iff₀ (by linarith)]
  rw [add_sub_cancel] at h
  linarith

/-- A small decrease at `t` costs no more than any slope above the left slope. -/
theorem firstLeftSlope_loss (hu : IsRiskAverseUtility u) {t c : ℝ} (ht : 0 < t)
    (hc : firstLeftSlope u t < c) :
    ∃ h₀, 0 < h₀ ∧ h₀ ≤ t ∧ ∀ h, 0 < h → h ≤ h₀ → u t - u (t - h) ≤ c * h := by
  have hne : {m | ∃ s, 0 ≤ s ∧ s < t ∧ m = (u t - u s) / (t - s)}.Nonempty :=
    ⟨_, 0, le_rfl, ht, rfl⟩
  obtain ⟨_, ⟨s, hs, hst, rfl⟩, hm⟩ := exists_lt_of_csInf_lt hne hc
  have h0 : 0 < t - s := by linarith
  refine ⟨t - s, h0, by linarith, fun h hh hle => ?_⟩
  have h1 := hu.concave.2 (Set.mem_Ici.2 hs) (Set.mem_Ici.2 ht.le)
    (show 0 ≤ h / (t - s) by positivity) (show 0 ≤ 1 - h / (t - s) from by
      rw [sub_nonneg, div_le_one h0]; exact hle) (by ring)
  have h2 : (h / (t - s)) • s + (1 - h / (t - s)) • t = t - h := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [h2] at h1
  simp only [smul_eq_mul] at h1
  have h3 : h * ((u t - u s) / (t - s)) ≤ h * c := mul_le_mul_of_nonneg_left hm.le hh.le
  have h4 : h * ((u t - u s) / (t - s)) = u t - (h / (t - s) * u s + (1 - h / (t - s)) * u t) := by
    field_simp
    ring
  linarith

variable {κ Ω : Type*} [Fintype Ω] {D : StateDataset κ Ω} {μ : Ω → ℝ}

/-- The exchange argument at an optimum: moving expenditure from a state with positive consumption
to another state is not profitable. -/
theorem first_exchange (hμ : ∀ ω, 0 ≤ μ ω) (h : EURationalizes μ u D) {k : κ} {ω ω' : Ω}
    (hx : 0 < D.x k ω) {t : ℝ} (ht : D.x k ω' < t) :
    μ ω' * firstLeftSlope u t * D.p k ω ≤ μ ω * firstLeftSlope u (D.x k ω) * D.p k ω' := by
  have hu := h.1
  have hp := D.price_pos k
  have hx0 : ∀ i, 0 ≤ D.x k i := D.mem k
  rcases eq_or_ne ω ω' with rfl | hne
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (firstLeftSlope_anti hu hx ht.le) (hμ ω)) (hp ω).le
  have key : ∀ c, firstLeftSlope u (D.x k ω) < c →
      μ ω' * firstLeftSlope u t * D.p k ω ≤ μ ω * c * D.p k ω' := by
    intro c hc
    obtain ⟨h₀, h0, h0t, hloss⟩ := firstLeftSlope_loss hu hx hc
    obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m, 0 < m ∧ m ≤ h₀ * D.p k ω ∧
        m ≤ (t - D.x k ω') * D.p k ω' :=
      ⟨min (h₀ * D.p k ω) ((t - D.x k ω') * D.p k ω'),
        lt_min (mul_pos h0 (hp ω)) (mul_pos (sub_pos.2 ht) (hp ω')), min_le_left _ _,
        min_le_right _ _⟩
    have ha : 0 < m / D.p k ω := div_pos hm0 (hp ω)
    have hb : 0 < m / D.p k ω' := div_pos hm0 (hp ω')
    have ha' : m / D.p k ω ≤ h₀ := (div_le_iff₀ (hp ω)).2 hm1
    have hb' : m / D.p k ω' ≤ t - D.x k ω' := (div_le_iff₀ (hp ω')).2 hm2
    obtain ⟨y, hy1, hy2, hy⟩ := exists_two_change hne (D.x k) (D.x k ω - m / D.p k ω)
      (D.x k ω' + m / D.p k ω')
    have hy0 : (0 : Ω → ℝ) ≤ y := by
      intro i
      by_cases h1 : i = ω
      · subst h1
        rw [hy1]
        exact sub_nonneg.2 (ha'.trans h0t)
      · by_cases h2 : i = ω'
        · subst h2
          rw [hy2]
          exact add_nonneg (hx0 i) hb.le
        · rw [hy i h1 h2]
          exact hx0 i
    have hcost := sum_two_change hne (fun i z => D.p k i * z) hy
    have hutil := sum_two_change hne (fun i z => μ i * u z) hy
    simp only [hy1, hy2] at hcost hutil
    have hc0 : D.p k ω * (D.x k ω - m / D.p k ω) - D.p k ω * D.x k ω +
        (D.p k ω' * (D.x k ω' + m / D.p k ω') - D.p k ω' * D.x k ω') = 0 := by
      have := (hp ω).ne'
      have := (hp ω').ne'
      field_simp
      ring
    rw [hc0] at hcost
    have hopt : expectedUtility μ u y ≤ expectedUtility μ u (D.x k) :=
      h.2 k y hy0 (sub_nonpos.1 hcost.le)
    unfold expectedUtility at hopt
    have h1 := hloss _ ha ha'
    have h2 := firstLeftSlope_gain hu (hx0 ω') hb (t := t) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 (hμ ω)
    have h4 := mul_le_mul_of_nonneg_left h2 (hμ ω')
    have h5 : μ ω' * (m / D.p k ω' * firstLeftSlope u t) ≤ μ ω * (c * (m / D.p k ω)) := by
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5
      (div_pos (mul_pos (hp ω) (hp ω')) hm0).le
    have h7 := (hp ω).ne'
    have h8 := (hp ω').ne'
    have h9 := hm0.ne'
    calc μ ω' * firstLeftSlope u t * D.p k ω
        = D.p k ω * D.p k ω' / m * (μ ω' * (m / D.p k ω' * firstLeftSlope u t)) := by
          field_simp
      _ ≤ _ := h6
      _ = μ ω * c * D.p k ω' := by field_simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hq : 0 < μ ω * D.p k ω' + 1 := by
    have := mul_nonneg (hμ ω) (hp ω').le
    linarith
  have h1 := key (firstLeftSlope u (D.x k ω) + ε / (μ ω * D.p k ω' + 1))
    (lt_add_of_pos_right _ (div_pos hε hq))
  have h2 : ε / (μ ω * D.p k ω' + 1) * (μ ω * D.p k ω') ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    nlinarith
  nlinarith

/-- At an optimum a state of probability zero gets no consumption. -/
theorem first_null_state (hμ : μ ∈ probSimplex Ω) (h : EURationalizes μ u D) {k : κ} {ω : Ω}
    (hx : 0 < D.x k ω) : 0 < μ ω := by
  refine (hμ.1 ω).lt_of_ne fun h0 => ?_
  obtain ⟨ω', -, hω'⟩ : ∃ ω' ∈ Finset.univ, 0 < μ ω' :=
    Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by rw [hμ.2]; simp)
  have h1 := first_exchange hμ.1 h hx (ω' := ω') (t := D.x k ω' + 1) (by linarith)
  have h2 : (0 : ℝ) < D.x k ω' + 1 := by
    have : (0 : ℝ) ≤ D.x k ω' := D.mem k ω'
    linarith
  rw [← h0, zero_mul, zero_mul] at h1
  exact absurd h1 (not_le.2 (mul_pos (mul_pos hω' (firstLeftSlope_pos h.1 h2)) (D.price_pos k ω)))

/-- (I) implies (II) in Theorems 8.3 and 8.6 (p. 120), in a form that allows states of probability
zero: there are positive multipliers such that `lam k * p k ω / μ ω` is monotone in the observed
quantities. -/
theorem first_multipliers [Finite κ] (hμ : μ ∈ probSimplex Ω) (h : EURationalizes μ u D) :
    ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧ ∀ k ω k' ω', D.x k' ω' < D.x k ω →
      lam k * D.p k ω * μ ω' ≤ lam k' * D.p k' ω' * μ ω := by
  classical
  have hu := h.1
  have key : ∀ k, ∃ l : ℝ, 0 < l ∧
      (∀ ω, 0 < D.x k ω → l * D.p k ω ≤ μ ω * firstLeftSlope u (D.x k ω)) ∧
      ∀ k' ω ω', D.x k ω' < D.x k' ω → μ ω' * firstLeftSlope u (D.x k' ω) ≤ l * D.p k ω' := by
    intro k
    have hp := D.price_pos k
    by_cases hz : ∃ ω, 0 < D.x k ω
    · obtain ⟨ω₀, h0, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun ω => 0 < D.x k ω)
        (fun ω => μ ω * firstLeftSlope u (D.x k ω) / D.p k ω)
        (hz.imp fun ω hω => by simpa using hω)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 hmin
      refine ⟨_, div_pos (mul_pos (first_null_state hμ h h0) (firstLeftSlope_pos hu h0)) (hp ω₀),
        fun ω hω => (le_div_iff₀ (hp ω)).1 (hmin ω hω), fun k' ω ω' hlt => ?_⟩
      have h1 := first_exchange hμ.1 h h0 hlt
      rwa [div_mul_eq_mul_div, le_div_iff₀ (hp ω₀)]
    · push Not at hz
      obtain ⟨M, hM⟩ := (Set.finite_range fun q : κ × Ω × Ω =>
        μ q.2.2 * firstLeftSlope u (D.x q.1 q.2.1) / D.p k q.2.2).bddAbove
      refine ⟨max M 1, lt_max_of_lt_right one_pos, fun ω hω => absurd hω (not_lt.2 (hz ω)),
        fun k' ω ω' _ => ?_⟩
      exact (div_le_iff₀ (hp ω')).1 ((hM ⟨(k', ω, ω'), rfl⟩).trans (le_max_left _ _))
  choose lam hpos h1 h2 using key
  refine ⟨lam, hpos, fun k ω k' ω' hlt => ?_⟩
  have h0 : 0 < D.x k ω := lt_of_le_of_lt (D.mem k' ω') hlt
  have h3 := mul_le_mul_of_nonneg_right (h1 k ω h0) (hμ.1 ω')
  have h4 := mul_le_mul_of_nonneg_left (h2 k' k ω ω' hlt) (hμ.1 ω)
  calc _ ≤ _ := h3
    _ = μ ω * (μ ω' * firstLeftSlope u (D.x k ω)) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-- The construction of the utility function on pp. 120-121: positive marginal utilities `v` that
decrease in the quantities `x` are supergradients of a strictly increasing concave function. -/
theorem first_utility {ι : Type*} [Finite ι] {x v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hm : ∀ i j, x j < x i → v i ≤ v j) :
    ∃ u : ℝ → ℝ, IsRiskAverseUtility u ∧ ∀ i y, u y ≤ u (x i) + v i * (y - x i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨_, isRiskAverseUtility_id, fun i => hι.elim i⟩
  let ρ : (Unit → ℝ) → Set (Unit → ℝ) := fun z => {w | ∃ i, z = (fun _ => x i) ∧ w = fun _ => v i}
  have hcyc : CyclicallyMonotone Set.univ ρ := by
    rw [claim_1_4_one_dimension]
    rintro _ - _ - _ ⟨i, rfl, rfl⟩ _ ⟨j, rfl, rfl⟩
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply]
    rcases lt_trichotomy (x i) (x j) with h | h | h
    · nlinarith [hm j i h]
    · rw [h]
      simp
    · nlinarith [hm i j h]
  have hfin : (⋃ z ∈ Set.univ, ρ z).Finite := by
    refine (Set.finite_range fun i => (fun _ : Unit => v i)).subset ?_
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨z, -, i, -, rfl⟩ := hw
    exact ⟨i, rfl⟩
  have hfin2 : {z ∈ (Set.univ : Set (Unit → ℝ)) | (ρ z).Nonempty}.Finite := by
    refine (Set.finite_range fun i => (fun _ : Unit => x i)).subset ?_
    rintro z ⟨-, w, i, rfl, -⟩
    exact ⟨i, rfl⟩
  obtain ⟨i₀⟩ := id hι
  have hne : (⋃ z ∈ Set.univ, ρ z).Nonempty :=
    ⟨fun _ => v i₀, Set.mem_biUnion (Set.mem_univ fun _ => x i₀) ⟨i₀, rfl, rfl⟩⟩
  obtain ⟨U, hUc, hU⟩ := ((corollary_1_10 Set.univ_nonempty convex_univ
    (Or.inr ⟨hfin2, hne, hfin⟩)).out 1 3).1 hcyc
  have hsup : ∀ i (y : ℝ), U (fun _ => y) ≤ U (fun _ => x i) + v i * (y - x i) := by
    intro i y
    have := (hU (fun _ => y) (Set.mem_univ _)).1
      ⟨fun _ => x i, Set.mem_univ _, fun _ => v i, ⟨i, rfl, rfl⟩, rfl⟩
    simpa [dotProduct] using this
  obtain ⟨m, hm⟩ := Finite.exists_min v
  refine ⟨fun y => U fun _ => y, ⟨fun a _ b _ hab => ?_, convex_Ici 0, ?_⟩, hsup⟩
  · have h1 : U (fun _ => a) + v m * (b - a) ≤ U (fun _ => b) := by
      refine (hU (fun _ => b) (Set.mem_univ _)).2 ?_
      rintro _ ⟨_, -, _, ⟨i, rfl, rfl⟩, rfl⟩
      have h2 := hsup i a
      have h3 : v m * (b - a) ≤ v i * (b - a) :=
        mul_le_mul_of_nonneg_right (hm i) (sub_nonneg.2 hab.le)
      simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply]
      linarith
    have h2 := mul_pos (hv m) (sub_pos.2 hab)
    change U (fun _ => a) < U fun _ => b
    linarith
  · intro a _ b _ s t hs ht hst
    exact hUc.2 (Set.mem_univ fun _ => a) (Set.mem_univ fun _ => b) hs ht hst

/-- The sufficiency of the first-order conditions, p. 121: if `μ ω * v k ω = lam k * p k ω` for
supergradients `v k ω` of `u` at the observed quantities, then the dataset is rationalized. -/
theorem first_sufficient {lam : κ → ℝ} {v : κ → Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (hl : ∀ k, 0 ≤ lam k) (hv : ∀ k ω, μ ω * v k ω = lam k * D.p k ω)
    (hu : IsRiskAverseUtility u)
    (hs : ∀ k ω y, 0 ≤ y → u y ≤ u (D.x k ω) + v k ω * (y - D.x k ω)) :
    EURationalizes μ u D := by
  refine ⟨hu, fun k y hy hp => ?_⟩
  have h1 : expectedUtility μ u y ≤
      ∑ ω, (μ ω * u (D.x k ω) + lam k * (D.p k ω * y ω - D.p k ω * D.x k ω)) := by
    refine Finset.sum_le_sum fun ω _ => ?_
    have h2 := mul_le_mul_of_nonneg_left (hs k ω (y ω) (hy ω)) (hμ ω)
    have h3 := hv k ω
    calc _ ≤ _ := h2
      _ = μ ω * u (D.x k ω) + μ ω * v k ω * (y ω - D.x k ω) := by ring
      _ = _ := by rw [h3]; ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at h1
  have h4 : lam k * (D.p k ⬝ᵥ y - D.p k ⬝ᵥ D.x k) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hl k) (sub_nonpos.2 hp)
  unfold dotProduct at h4
  unfold expectedUtility at h1 ⊢
  linarith

end CE.Uncertainty
