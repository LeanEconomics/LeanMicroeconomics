/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.ManyEfforts
import IncentivesMoralHazard.RiskAversion

/-!
# More than two levels of effort: first-order conditions and the choice of effort

Laffont and Martimort, Section 5.2.1 (pp. 187-188).

* `EffortTable.equation_5_3`: at an interior solution of `(P_k)` there are multipliers
  `λ_k^{k'} ≥ 0` with complementary slackness and `μ = E[1/u'] > 0`, so the participation
  constraint binds; `EffortTable.kt_sufficient`: the conditions are sufficient.
* `EffortTable.equation_5_4`: only the local downward constraint binds.
* `EffortTable.claim_5_local_approach`: with finitely many efforts, MLRP between `e_{k-1}` and
  `e_k` and convexity of the distribution function in effort make the program with the single
  constraint against `e_{k-1}` (a program of Chapter 4) equivalent to `(P_k)`.
* `EffortTable.secondBest_iff`, `EffortTable.exists_isSecondBest`: the second-best effort.
* `EffortTable.claim_5_strict_printed_false`: with a risk-neutral agent an incentive constraint may
  bind although the second-best cost equals the first-best cost.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The tangent of the inverse utility at an interior level lies below it. -/
theorem tangent_le {U : Utility} {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v w : ℝ}
    (hv : v ∈ interior U.levels) (hw : w ∈ U.levels) :
    U.h v + 1 / du (U.h v) * (w - v) ≤ U.h w := by
  have hd := U.hasDerivAt_h hdu hv
  have hvL := interior_subset hv
  rcases lt_trichotomy v w with h | h | h
  · have h1 := U.h_convex.le_slope_of_hasDerivAt hvL hw h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · subst h; simp
  · have h1 := U.h_convex.slope_le_of_hasDerivAt hw hvL h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

namespace EffortTable

variable {κ ι : Type*} [Fintype ι] {E : EffortTable κ ι} {U : Utility} {U0 : ℝ}

/-- The expectation under effort `k`, as a linear functional. -/
def meanL (E : EffortTable κ ι) (k : κ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := E.mean k
  map_add' := mean_add k
  map_smul' := mean_mul k

/-- **Equation (5.3)**, sufficiency (Laffont-Martimort, p. 188). Let `s i` be a slope of a line
that supports the inverse utility at `v i` (the slope `1/u'(t_i)` where `u` is differentiable). If
the first-order conditions hold with nonnegative multipliers and complementary slackness, the
feasible profile `v` solves `(P_k)`. -/
theorem kt_sufficient [Fintype κ] {k : κ} {v : ι → ℝ} (hv : E.LevelFeasible U U0 k v)
    {s : ι → ℝ} (hs : ∀ i, ∀ w ∈ U.levels, U.h (v i) + s i * (w - v i) ≤ U.h w)
    {lam : κ → ℝ} {mu : ℝ} (hlam : ∀ k', 0 ≤ lam k') (hmu : 0 ≤ mu)
    (hfoc : ∀ i, E.p k i * s i = mu * E.p k i + ∑ k', lam k' * (E.p k i - E.p k' i))
    (h1 : ∀ k', lam k' * (E.mean k v - E.psi k - (E.mean k' v - E.psi k')) = 0)
    (h2 : mu * (E.mean k v - E.psi k - U0) = 0) : E.IsLevelMin U U0 k v := by
  refine ⟨hv, fun w hw => ?_⟩
  have h3 : E.mean k (fun i => U.h (v i) + s i * (w i - v i)) ≤ E.mean k fun i => U.h (w i) :=
    mean_mono k fun i => hs i _ (hw.1 i)
  rw [mean_add] at h3
  have h4 : E.mean k (fun i => s i * (w i - v i)) =
      mu * (E.mean k w - E.mean k v) +
        ∑ k', lam k' * (E.mean k w - E.mean k v - (E.mean k' w - E.mean k' v)) := by
    simp only [← mean_sub]
    simp only [mean, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hfoc i, add_mul, Finset.sum_mul]
    refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun k' _ => by ring)
  have h5 : 0 ≤ mu * (E.mean k w - E.mean k v) := by
    have := mul_nonneg hmu (sub_nonneg.2 hw.2.2)
    linarith
  have h6 : 0 ≤ ∑ k', lam k' * (E.mean k w - E.mean k v - (E.mean k' w - E.mean k' v)) := by
    refine Finset.sum_nonneg fun k' _ => ?_
    have := mul_nonneg (hlam k') (sub_nonneg.2 (hw.2.1 k'))
    linarith [h1 k']
  linarith

/-- **Equation (5.3)** (Laffont-Martimort, p. 188), necessity. At an interior solution of `(P_k)`
there are multipliers `λ_k^{k'} ≥ 0` of the incentive constraints (5.1) and `μ` of the
participation constraint (5.2), with complementary slackness, such that
`1/u'(t_{ik}) = μ + ∑_{k'} λ_k^{k'} (π_{ik} - π_{ik'}) / π_{ik}`. Moreover `μ = E[1/u'] > 0`; hence
the participation constraint binds. No constraint qualification and no strict risk aversion are
needed. -/
theorem equation_5_3 [Fintype κ] {du : ℝ → ℝ} (hdu : U.HasMarginal du) {k : κ}
    (hp : ∀ i, 0 < E.p k i) {v : ι → ℝ} (hv : E.IsLevelMin U U0 k v)
    (hint : ∀ i, v i ∈ interior U.levels) :
    ∃ (lam : κ → ℝ) (mu : ℝ), (∀ k', 0 ≤ lam k') ∧ 0 < mu ∧
      (∀ i, 1 / du (U.h (v i)) = mu + ∑ k', lam k' * ((E.p k i - E.p k' i) / E.p k i)) ∧
      (∀ k', lam k' * (E.mean k v - E.psi k - (E.mean k' v - E.psi k')) = 0) ∧
      E.mean k v - E.psi k = U0 ∧ mu = E.mean k fun i => 1 / du (U.h (v i)) := by
  classical
  set s : ι → ℝ := fun i => 1 / du (U.h (v i)) with hs
  -- the constraints as linear functionals, and their slacks
  let a : Option κ → (ι → ℝ) →ₗ[ℝ] ℝ := fun j => j.elim (E.meanL k) fun k' => E.meanL k - E.meanL k'
  let sl : Option κ → ℝ := fun j => j.elim (E.mean k v - E.psi k - U0)
    fun k' => E.mean k v - E.psi k - (E.mean k' v - E.psi k')
  have hsl : ∀ j, 0 ≤ sl j := fun j => by
    cases j with
    | none => exact sub_nonneg.2 hv.1.2.2
    | some k' => exact sub_nonneg.2 (hv.1.2.1 k')
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => E.mean k fun i => s i * z i
      map_add' := fun x y => by
        rw [← mean_add]; exact congrArg _ (funext fun i => by simp [mul_add])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, smul_eq_mul, ← mean_mul]
        exact congrArg _ (funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; ring) }
  obtain ⟨c, hc, hL⟩ := farkas (Finset.univ.filter fun j => sl j = 0) a L (by
    intro z hz
    -- move from `v` in the direction `z`
    have hd : HasDerivAt (fun x : ℝ => E.mean k fun i => U.h (v i + x * z i)) (L z) 0 := by
      change HasDerivAt (fun x : ℝ => ∑ i, E.p k i * U.h (v i + x * z i))
        (∑ i, E.p k i * (s i * z i)) 0
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
      have h1 : HasDerivAt (fun x : ℝ => v i + x * z i) (z i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z i)).const_add (v i)
      have h2 : HasDerivAt U.h (s i) (v i + 0 * z i) := by
        rw [zero_mul, add_zero]
        exact U.hasDerivAt_h hdu (hint i)
      exact h2.comp (0 : ℝ) h1
    have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
        E.LevelFeasible U U0 k fun i => v i + x * z i := by
      have e1 : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i, v i + x * z i ∈ U.levels := by
        refine Filter.eventually_all.2 fun i => Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        have hcont : ContinuousAt (fun x : ℝ => v i + x * z i) 0 := by fun_prop
        have := hcont.preimage_mem_nhds (t := interior U.levels)
          (by simpa using isOpen_interior.mem_nhds (hint i))
        filter_upwards [this] with x hx using interior_subset hx
      have e2 : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ j, 0 ≤ sl j + x * a j z := by
        refine Filter.eventually_all.2 fun j => ?_
        rcases (hsl j).eq_or_lt with h | h
        · filter_upwards [self_mem_nhdsWithin] with x hx
          rw [← h, zero_add]
          exact mul_nonneg (Set.mem_Ioi.1 hx).le (hz j (by simp [← h]))
        · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
          have hcont : ContinuousAt (fun x : ℝ => sl j + x * a j z) 0 := by fun_prop
          have := hcont.eventually (lt_mem_nhds (by simpa using h : (0 : ℝ) < sl j + 0 * a j z))
          filter_upwards [this] with x hx using hx.le
      filter_upwards [e1, e2] with x h1 h2
      have hm : ∀ j, E.mean j (fun i => v i + x * z i) = E.mean j v + x * E.mean j z :=
        fun j => by rw [mean_add, mean_mul]
      refine ⟨h1, fun k' => ?_, ?_⟩
      · have := h2 (some k')
        simp only [sl, a, Option.elim, LinearMap.sub_apply] at this
        change 0 ≤ _ + x * (E.mean k z - E.mean k' z) at this
        rw [hm, hm]; linarith
      · have := h2 none
        simp only [sl, a, Option.elim] at this
        change 0 ≤ _ + x * E.mean k z at this
        rw [hm]; linarith
    refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hx0
    have := hv.2 _ hx
    rw [smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 (Set.mem_Ioi.1 hx0).le) (sub_nonneg.2 ?_)
    simpa using this)
  -- read the multipliers off coordinate by coordinate
  set c' : Option κ → ℝ := fun j => if sl j = 0 then c j else 0 with hc'
  have hc0 : ∀ j, 0 ≤ c' j := fun j => by
    simp only [hc']; split_ifs
    · exact hc j
    · exact le_rfl
  have hcs : ∀ j, c' j * sl j = 0 := fun j => by
    simp only [hc']; split_ifs with h
    · rw [h, mul_zero]
    · rw [zero_mul]
  have hL2 : ∀ z, L z = c' none * E.mean k z + ∑ k', c' (some k') * (E.mean k z - E.mean k' z) := by
    intro z
    rw [hL z, Finset.sum_filter, Fintype.sum_option]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun k' _ => ?_)
    · simp only [hc']; split_ifs
      · rfl
      · rw [zero_mul]
    · simp only [hc']; split_ifs
      · rfl
      · rw [zero_mul]
  have hsingle : ∀ (j : κ) (i : ι), E.mean j (Pi.single i (1 : ℝ)) = E.p j i := fun j i => by
    simp [mean, Pi.single_apply]
  have hfoc : ∀ i, s i = c' none + ∑ k', c' (some k') * ((E.p k i - E.p k' i) / E.p k i) := by
    intro i
    have h1 := hL2 (Pi.single i 1)
    simp only [hsingle] at h1
    have h2 : L (Pi.single i 1) = E.p k i * s i := by
      change E.mean k (fun j => s j * (Pi.single i (1 : ℝ) : ι → ℝ) j) = _
      simp [mean, Pi.single_apply]
    rw [h2] at h1
    have hpi := (hp i).ne'
    have h3 : ∑ k', c' (some k') * ((E.p k i - E.p k' i) / E.p k i) =
        (∑ k', c' (some k') * (E.p k i - E.p k' i)) / E.p k i := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k' _ => by ring
    rw [h3]
    field_simp
    linarith
  have hmu : c' none = E.mean k s := by
    have h1 := hL2 fun _ => 1
    simp only [mean_const, sub_self, mul_zero, Finset.sum_const_zero, mul_one, add_zero] at h1
    rw [← h1]
    change E.mean k (fun i => s i * 1) = _
    simp
  have hmupos : 0 < c' none := by
    have hne : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := E.p_sum k
      simp at this
    rw [hmu]
    exact Finset.sum_pos (fun i _ => mul_pos (hp i) (Utility.inv_marginal_pos hdu (hint i)))
      Finset.univ_nonempty
  refine ⟨fun k' => c' (some k'), c' none, fun k' => hc0 _, hmupos, hfoc, fun k' => hcs (some k'),
    ?_, hmu⟩
  have := (mul_eq_zero.1 (hcs none)).resolve_left hmupos.ne'
  change E.mean k v - E.psi k - U0 = 0 at this
  linarith

/-- **Equation (5.4)** (Laffont-Martimort, p. 188): if the only binding incentive constraint is the
one against `k'` (the local downward constraint: `k' = k - 1`), only its multiplier can differ from
zero. -/
theorem equation_5_4 [Finite κ] {du : ℝ → ℝ} (hdu : U.HasMarginal du) {k k' : κ} (hk : k' ≠ k)
    (hp : ∀ i, 0 < E.p k i) {v : ι → ℝ} (hv : E.IsLevelMin U U0 k v)
    (hint : ∀ i, v i ∈ interior U.levels)
    (hslack : ∀ j, j ≠ k → j ≠ k' → E.mean j v - E.psi j < E.mean k v - E.psi k) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 < mu ∧
      ∀ i, 1 / du (U.h (v i)) = mu + lam * ((E.p k i - E.p k' i) / E.p k i) := by
  have := Fintype.ofFinite κ
  obtain ⟨lam, mu, h1, h2, h3, h4, -, -⟩ := equation_5_3 hdu hp hv hint
  refine ⟨lam k', mu, h1 k', h2, fun i => ?_⟩
  rw [h3 i, Finset.sum_eq_single k']
  · intro j _ hj
    by_cases hjk : j = k
    · subst hjk; simp
    · have := (mul_eq_zero.1 (h4 j)).resolve_right (sub_pos.2 (hslack j hjk hj)).ne'
      rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### The choice of effort -/

/-- **Page 188**: the second-best effort `e^SB = arg max_k (∑ᵢ π_{ik} Sᵢ - C_k^SB)`. Let `t k` be a
cost-minimizing contract for every effort `k` that some contract induces. Then effort `k` is
second-best optimal if and only if it can be induced and maximizes expected return net of the
second-best cost among the efforts that can be induced. -/
theorem secondBest_iff {t : κ → ι → ℝ}
    (ht : ∀ k, (∃ s, E.Induces U U0 k s) → E.IsCostMin U U0 k (t k)) (S : ι → ℝ) (k : κ) :
    (∃ s, E.IsSecondBest U U0 S k s) ↔ (∃ s, E.Induces U U0 k s) ∧
      ∀ k', (∃ s, E.Induces U U0 k' s) →
        E.mean k' S - E.mean k' (t k') ≤ E.mean k S - E.mean k (t k) := by
  constructor
  · rintro ⟨s, hs, hopt⟩
    refine ⟨⟨s, hs⟩, fun k' hk' => ?_⟩
    have h1 := hopt k' _ (ht k' hk').1
    have h2 := (ht k ⟨s, hs⟩).2 s hs
    rw [profit_eq, profit_eq] at h1
    linarith
  · rintro ⟨hk, h⟩
    refine ⟨t k, (ht k hk).1, fun k' s hs => ?_⟩
    have h1 := h k' ⟨s, hs⟩
    have h2 := (ht k' ⟨s, hs⟩).2 s hs
    rw [profit_eq, profit_eq]
    linarith

/-- In a second-best optimum the contract minimizes the cost of the effort it induces. -/
theorem IsSecondBest.isCostMin {S : ι → ℝ} {k : κ} {t : ι → ℝ} (h : E.IsSecondBest U U0 S k t) :
    E.IsCostMin U U0 k t :=
  ⟨h.1, fun t' ht' => by have := h.2 k t' ht'; rw [profit_eq, profit_eq] at this; linarith⟩

/-- **Existence** of a second-best optimum with finitely many efforts, when some effort can be
induced (footnote 5: there may be several maximizers). -/
theorem exists_isSecondBest [Finite κ] (hU : U.RiskAverse) (hcl : U.ClosedSublevels)
    (hp : ∀ k i, 0 < E.p k i) (hf : ∃ k t, E.Induces U U0 k t) (S : ι → ℝ) :
    ∃ k t, E.IsSecondBest U U0 S k t := by
  classical
  have h1 : ∀ k, ∃ t, (∃ s, E.Induces U U0 k s) → E.IsCostMin U U0 k t := fun k => by
    by_cases h : ∃ s, E.Induces U U0 k s
    · obtain ⟨t, ht, -⟩ := exists_isCostMin hU hcl (hp k) h
      exact ⟨t, fun _ => ht⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose t ht using h1
  obtain ⟨k0, hk0⟩ := hf
  obtain ⟨k, hk, hmax⟩ := Set.exists_max_image {k | ∃ s, E.Induces U U0 k s}
    (fun k => E.mean k S - E.mean k (t k)) (Set.toFinite _) ⟨k0, hk0⟩
  obtain ⟨s, hs⟩ := (secondBest_iff ht S k).2 ⟨hk, hmax⟩
  exact ⟨k, s, hs⟩

/-- **The first-best effort** (p. 188) maximizes `∑ᵢ π_{ik} Sᵢ - h(ψ_k)`. -/
theorem firstBest_iff (hl : ∀ k, U0 + E.psi k ∈ U.levels) (S : ι → ℝ) (k : κ) :
    (∃ s, E.IsFirstBest U U0 S k s) ↔
      ∀ k', E.mean k' S - U.h (U0 + E.psi k') ≤ E.mean k S - U.h (U0 + E.psi k) := by
  constructor
  · rintro ⟨s, hs, hopt⟩ k'
    have h1 := hopt k' _ (firstBest_cost (hl k')).1
    have h2 := (firstBest_cost (hl k)).2 s hs
    rw [profit_eq, profit_eq, mean_const] at h1
    linarith
  · intro h
    refine ⟨_, (firstBest_cost (hl k)).1, fun k' s hs => ?_⟩
    have h1 := h k'
    have h2 := (firstBest_cost (hl k')).2 s hs
    rw [profit_eq, profit_eq, mean_const]
    linarith

/-! ### Validity of the local approach -/

omit [Fintype ι] in
/-- Abel summation: if the partial sums of `G` over initial segments of `s` are nonnegative, then
`∑ G_i v_i ≤ c ∑ G_i` for nondecreasing `v` bounded by `c`. -/
theorem abel_le [LinearOrder ι] {v : ι → ℝ} (hv : Monotone v) {G : ι → ℝ} (s : Finset ι) :
    ∀ c, (∀ i ∈ s, v i ≤ c) → (∀ q ∈ s, 0 ≤ ∑ i ∈ s.filter (· ≤ q), G i) →
      ∑ i ∈ s, G i * (v i - c) ≤ 0 := by
  induction s using Finset.induction_on_max with
  | empty => intro c _ _; simp
  | insert a s hmax ih =>
    intro c hc hG
    have ha : a ∉ s := fun h => lt_irrefl _ (hmax a h)
    have h1 := ih (v a) (fun i hi => hv (hmax i hi).le) fun q hq => by
      have := hG q (Finset.mem_insert_of_mem hq)
      simpa [Finset.filter_insert, not_le.2 (hmax q hq)] using this
    have h2 : 0 ≤ ∑ i ∈ insert a s, G i := by
      have := hG a (Finset.mem_insert_self a s)
      rwa [Finset.filter_true_of_mem] at this
      intro i hi
      rcases Finset.mem_insert.1 hi with e | hi
      · exact e.le
      · exact (hmax i hi).le
    have h3 : ∑ i ∈ insert a s, G i * (v i - c) =
        ∑ i ∈ s, G i * (v i - v a) + (v a - c) * ∑ i ∈ insert a s, G i := by
      have h4 : ∑ i ∈ s, G i * (v i - c) =
          ∑ i ∈ s, G i * (v i - v a) + (v a - c) * ∑ i ∈ s, G i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h4]; ring
    rw [h3]
    have := mul_nonneg (sub_nonneg.2 (hc a (Finset.mem_insert_self a s))) h2
    linarith

/-- The distribution function of output under effort `k`. -/
def cdf [LinearOrder ι] (E : EffortTable κ ι) (k : κ) (q : ι) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ q), E.p k i

/-- **Page 188** (Grossman and Hart 1983): validity of the local approach with finitely many
efforts and outcomes. Let `e k` be the size of effort `k`. Suppose that the disutility and the
distribution function of output at every output are convex in effort (stated for three efforts), and
that MLRP holds between `e_{k'}` and `e_k`, where `k'` is the effort just below `k`. Let `v` be an
interior solution of the program with the single incentive constraint against `k'`, which is a
program of Chapter 4. Then `v` is nondecreasing and it solves `(P_k)`; and it is the only solution
of `(P_k)`. -/
theorem claim_5_local_approach [LinearOrder ι] (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) {e : κ → ℝ} {k k' : κ} (hk : e k' < e k) (hpsi : E.psi k' < E.psi k)
    (hgap : ∀ j, e j ≤ e k' ∨ e k ≤ e j)
    (hcpsi : ∀ a b c, e a ≤ e b → e b ≤ e c →
      (e c - e a) * E.psi b ≤ (e c - e b) * E.psi a + (e b - e a) * E.psi c)
    (hcdf : ∀ a b c q, e a ≤ e b → e b ≤ e c →
      (e c - e a) * E.cdf b q ≤ (e c - e b) * E.cdf a q + (e b - e a) * E.cdf c q)
    (hp : ∀ i, 0 < E.p k i) (hmlrp : (E.pair k' k).MLRP) {v : ι → ℝ}
    (hv : (E.pair k' k).IsLevelMin U (U0 + E.psi k') (E.psi k - E.psi k') v)
    (hint : ∀ i, v i ∈ interior U.levels) :
    Monotone v ∧ E.IsLevelMin U U0 k v ∧ ∀ w, E.IsLevelMin U U0 k w → w = v := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := E.p_sum k
    simp at this
  have hψ : 0 < E.psi k - E.psi k' := sub_pos.2 hpsi
  obtain ⟨lam, mu, hlam, -, hfoc, -⟩ :=
    InfoStructure.equation_4_46_4_48 hU hdu (P := E.pair k' k) hp hψ hv hint
  have hmono : Monotone v := fun i j hij => by
    by_contra hcon
    have h1 := (Utility.inv_marginal_lt_iff hU hdu (hint j) (hint i)).2 (not_le.1 hcon)
    rw [hfoc, hfoc] at h1
    have := mul_le_mul_of_nonneg_left (hmlrp hij) hlam.le
    linarith
  have hbind := InfoStructure.ic_binds hU (P := E.pair k' k) hp hψ hv
  have hb : E.mean k v - E.psi k = E.mean k' v - E.psi k' := by
    rw [InfoStructure.sum_dp_mul] at hbind
    simp only [pair] at hbind
    simp only [mean]; linarith
  -- the agent's utility is concave in effort
  have hconc : ∀ a b c, e a ≤ e b → e b ≤ e c →
      (e c - e b) * E.mean a v + (e b - e a) * E.mean c v ≤ (e c - e a) * E.mean b v := by
    intro a b c hab hbc
    set G : ι → ℝ := fun i =>
      (e c - e b) * E.p a i + (e b - e a) * E.p c i - (e c - e a) * E.p b i with hG
    obtain ⟨m, hm⟩ := Finite.exists_max (α := ι) v
    have h1 := abel_le hmono (G := G) Finset.univ (v m) (fun i _ => hm i) fun q _ => by
      simp only [hG, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have := hcdf a b c q hab hbc
      simp only [cdf] at this
      linarith
    have h2 : ∑ i, G i * (v i - v m) =
        (e c - e b) * E.mean a v + (e b - e a) * E.mean c v - (e c - e a) * E.mean b v := by
      have e1 : ∑ i, G i * (v i - v m) = (e c - e b) * (E.mean a fun i => v i - v m) +
          (e b - e a) * (E.mean c fun i => v i - v m) -
            (e c - e a) * E.mean b fun i => v i - v m := by
        simp only [mean, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [hG]; ring
      rw [e1, mean_sub, mean_sub, mean_sub, mean_const, mean_const, mean_const]; ring
    linarith
  have hic : ∀ j, E.mean j v - E.psi j ≤ E.mean k v - E.psi k := by
    intro j
    rcases hgap j with h | h
    · have h1 := hconc j k' k h hk.le
      have h2 := hcpsi j k' k h hk.le
      have h3 : 0 < e k - e k' := sub_pos.2 hk
      by_contra hcon
      have := mul_lt_mul_of_pos_left (not_le.1 hcon) h3
      have h4 : (e k - e j) * (E.mean k v - E.psi k) = (e k - e j) * (E.mean k' v - E.psi k') := by
        rw [hb]
      linarith
    · have h1 := hconc k' k j hk.le h
      have h2 := hcpsi k' k j hk.le h
      have h3 : 0 < e k - e k' := sub_pos.2 hk
      by_contra hcon
      have := mul_lt_mul_of_pos_left (not_le.1 hcon) h3
      have h4 : (e j - e k) * (E.mean k v - E.psi k) = (e j - e k) * (E.mean k' v - E.psi k') := by
        rw [hb]
      linarith
  have hfeas := pair_feasible_iff.1 hv.1
  have hmin : E.IsLevelMin U U0 k v :=
    ⟨⟨hfeas.1, hic, hfeas.2.2⟩, fun w hw => hv.2 w (pair_feasible_iff.2 ⟨hw.1, hw.2.1 k', hw.2.2⟩)⟩
  exact ⟨hmono, hmin, fun w hw => isLevelMin_unique hU hp hw hmin⟩

end EffortTable

/-! ### Two efforts -/

/-- The two-effort model of Chapter 4 as an effort table. -/
def tableOf {ι : Type*} [Fintype ι] (P : InfoStructure ι) (psi : ℝ) : EffortTable Bool ι where
  p := fun e => if e then P.p1 else P.p0
  psi := fun e => if e then psi else 0
  p_nonneg := fun e i => by cases e; exacts [P.p0_nonneg i, P.p1_nonneg i]
  p_sum := fun e => by cases e; exacts [P.p0_sum, P.p1_sum]

theorem tableOf_feasible_iff {ι : Type*} [Fintype ι] {P : InfoStructure ι} {psi : ℝ} {U : Utility}
    {U0 : ℝ} {v : ι → ℝ} :
    (tableOf P psi).LevelFeasible U U0 true v ↔ P.LevelFeasible U U0 psi v := by
  simp only [EffortTable.LevelFeasible, InfoStructure.LevelFeasible, EffortTable.mean, tableOf,
    Bool.forall_bool, ↓reduceIte, Bool.false_eq_true, sub_zero, le_refl, and_true]

/-- With two efforts the program of p. 187 is that of Chapter 4. -/
theorem tableOf_isLevelMin_iff {ι : Type*} [Fintype ι] {P : InfoStructure ι} {psi : ℝ}
    {U : Utility} {U0 : ℝ} {v : ι → ℝ} :
    (tableOf P psi).IsLevelMin U U0 true v ↔ P.IsLevelMin U U0 psi v := by
  unfold EffortTable.IsLevelMin InfoStructure.IsLevelMin
  simp only [tableOf_feasible_iff]
  rfl

/-- **Page 188, as printed, is false for a risk-neutral agent**, whom the assumption `u'' ≤ 0` of
p. 187 allows: the incentive constraint binds at an optimum of the two-effort model, and the
second-best cost equals the first-best cost. -/
theorem claim_5_strict_printed_false (B : Binary) :
    let E := tableOf B.toInfo B.psi
    ∃ v, E.IsLevelMin riskNeutral 0 true v ∧
      E.mean false v - E.psi false = E.mean true v - E.psi true ∧ E.psi false < E.psi true ∧
      E.mean true (fun i => riskNeutral.h (v i)) = riskNeutral.h (0 + E.psi true) := by
  intro E
  have hb : (B.binding 0).InSet riskNeutral.levels := ⟨Set.mem_univ _, Set.mem_univ _⟩
  have h1 := B.binding_isCostMin (U := riskNeutral) (U0 := 0) hb
  have h2 : B.toInfo.IsCostMin riskNeutral 0 B.psi (B.binding 0).toFun :=
    Binary.isCostMin_iff_info.1 h1
  have h3 : B.toInfo.IsLevelMin riskNeutral 0 B.psi (B.binding 0).toFun :=
    (InfoStructure.isLevelMin_iff (v := (B.binding 0).toFun) fun _ => Set.mem_univ _).1 h2
  have h4 := B.binding_constraints 0
  have h5 : E.mean false (B.binding 0).toFun = (B.binding 0).mean B.p0 := B.toInfo_sum0 _
  have h6 : E.mean true (B.binding 0).toFun = (B.binding 0).mean B.p1 := B.toInfo_sum1 _
  have e0 : E.psi false = 0 := rfl
  have e1 : E.psi true = B.psi := rfl
  refine ⟨(B.binding 0).toFun, tableOf_isLevelMin_iff.2 h3, ?_, by rw [e0, e1]; exact B.psi_pos, ?_⟩
  · rw [h5, h6, e0, e1]; linarith [h4.1]
  · change E.mean true (B.binding 0).toFun = 0 + E.psi true
    rw [h6, e1, B.binding_mean]

end Incentives.MoralHazardConstraints
