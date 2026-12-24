/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaBiddingRings.ReserveComparison

/-!
# Problem 11.1: the maximal loss from collusion

Krishna, *Auction Theory*, p. 168. There are `N ≥ 2` bidders with values uniform on `[0, 1]`.

* `problem_11_1_a`: without a ring the expected revenue with the reserve price `r` is
  `(N-1)/(N+1) + r^N - (2N/(N+1)) r^{N+1}`, the optimal reserve price is `1/2`, and
  `Π* = (N - 1 + 2^{-N})/(N+1)`.
* `problem_11_1_b`: facing an all-inclusive ring the seller gets `r (1 - r^N)`, the optimal reserve
  price is `r** = (N+1)^{-1/N}`, and `Π** = (N/(N+1)) (N+1)^{-1/N}`.
* `problem_11_1_c`: `Π** > Π*/2` for every `N ≥ 2`.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The values of all bidders are uniform on `[0, 1]`. -/
noncomputable def uniformValues : ι → ValueDist := fun _ => ValueDist.uniformDist 1 one_pos

omit [Fintype ι] [DecidableEq ι] in
theorem uniformValues_integrable (i : ι) :
    Integrable (fun x => x) (uniformValues ι i).law :=
  ValueDist.integrable_id_of_finite _ (EReal.coe_lt_top 1)

omit [DecidableEq ι] in
theorem uniformValues_topCdf {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    topCdf (uniformValues ι) t = t ^ Fintype.card ι := by
  simp only [topCdf, uniformValues, Finset.prod_const, Finset.card_univ,
    ValueDist.uniformDist_F one_pos ht, div_one]

/-- With no ring, `Z` is the second-highest of `N` draws: `H(t) = N t^{N-1} - (N-1) t^N`. -/
theorem uniformValues_ringPriceCdf (k : ι) {t : ℝ} (ht : 0 ≤ t) :
    ringPriceCdf (uniformValues ι) {k} t =
      if t ≤ 1 then Fintype.card ι * t ^ (Fintype.card ι - 1) -
        (Fintype.card ι - 1) * t ^ Fintype.card ι else 1 := by
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨k⟩
  have h1 : (Finset.univ \ {k} : Finset ι).card = Fintype.card ι - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_singleton]
  have h2 : ∀ F : ℝ, (∏ _j ∈ Finset.univ \ {k}, F) + ∑ j ∈ Finset.univ \ {k},
      (1 - F) * ∏ _k ∈ Finset.univ.erase j, F =
        Fintype.card ι * F ^ (Fintype.card ι - 1) - (Fintype.card ι - 1) * F ^ Fintype.card ι :=
    fun F => by
      simp only [Finset.prod_const, h1, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Finset.sum_const, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      have h3 : F ^ Fintype.card ι = F * F ^ (Fintype.card ι - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hN]
      rw [h3]; ring
  have h4 := h2 ((ValueDist.uniformDist 1 one_pos).F t)
  change ringPriceCdf (uniformValues ι) {k} t = _ at h4
  rw [h4]
  split_ifs with h
  · rw [ValueDist.uniformDist_F one_pos ⟨ht, h⟩, div_one]
  · rw [ValueDist.F_eq_one _ (EReal.coe_le_coe_iff.2 (not_le.1 h).le)]
    simp

/-- **Problem 11.1 (a)** (Krishna, p. 168). Without a ring the expected revenue with the reserve
price `r ∈ [0, 1]` is `(N-1)/(N+1) + r^N - (2N/(N+1)) r^{N+1}`. The only optimal reserve price is
`r* = 1/2`, and the maximal revenue is `Π* = (N - 1 + 2^{-N})/(N+1)`. -/
theorem problem_11_1_a [Nontrivial ι] (k : ι) :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ringRevenue (uniformValues ι) {k} r =
        (Fintype.card ι - 1) / (Fintype.card ι + 1) + r ^ Fintype.card ι -
          2 * Fintype.card ι / (Fintype.card ι + 1) * r ^ (Fintype.card ι + 1)) ∧
      (∀ r, IsRingOptimal (uniformValues ι) {k} r ↔ r = 1 / 2) ∧
      ringRevenue (uniformValues ι) {k} (1 / 2) =
        (Fintype.card ι - 1 + (1 / 2) ^ Fintype.card ι) / (Fintype.card ι + 1) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hN0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have h1 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ringRevenue (uniformValues ι) {k} r =
      (Fintype.card ι - 1) / (Fintype.card ι + 1) + r ^ Fintype.card ι -
        2 * Fintype.card ι / (Fintype.card ι + 1) * r ^ (Fintype.card ι + 1) := fun r hr => by
    obtain ⟨h2, h3⟩ := ringRevenue_eq (Finset.singleton_nonempty k) hr.1
      (D := uniformValues ι) uniformValues_integrable
    have h4 := intervalIntegral.integral_Ioi_sub_Ioi
      (h3.mono_set (Set.Ioi_subset_Ioi hr.1)) hr.2
    have h5 : ∫ t in Set.Ioi (1 : ℝ), (1 - ringPriceCdf (uniformValues ι) {k} t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
        have ht' : 1 < t := ht
        rw [uniformValues_ringPriceCdf k (by linarith)]
        simp [not_le.2 ht']
    have h6 : ∫ t in r..1, (1 - ringPriceCdf (uniformValues ι) {k} t) =
        ∫ t in r..1, (1 - (Fintype.card ι * t ^ (Fintype.card ι - 1) -
          (Fintype.card ι - 1) * t ^ Fintype.card ι)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hr.2] at ht
        rw [uniformValues_ringPriceCdf k (hr.1.trans ht.1)]
        simp only [ht.2, ↓reduceIte]
    have h7 : ∫ t in r..1, (1 - (Fintype.card ι * t ^ (Fintype.card ι - 1) -
        (Fintype.card ι - 1) * t ^ Fintype.card ι)) =
          (1 - r) - ((1 - r ^ Fintype.card ι) - (Fintype.card ι - 1) *
            ((1 - r ^ (Fintype.card ι + 1)) / (Fintype.card ι + 1))) := by
      have hc : ∀ (a : ℝ) (n : ℕ), IntervalIntegrable (fun t => a * t ^ n) volume r 1 :=
        fun a n => (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub intervalIntegrable_const ((hc _ _).sub (hc _ _)),
        intervalIntegral.integral_sub (hc _ _) (hc _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_pow,
        intervalIntegral.integral_const, Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card ι),
        Nat.cast_sub (by omega : 1 ≤ Fintype.card ι)]
      simp only [smul_eq_mul, mul_one, one_pow, Nat.cast_one, sub_add_cancel]
      rw [mul_div_cancel₀ _ hN0.ne']
    rw [h2, uniformValues_topCdf hr, ← sub_zero (∫ t in Set.Ioi r, _), ← h5, h4, h6, h7]
    field_simp
    ring
  refine ⟨h1, fun r => ?_, ?_⟩
  · have h3 := (claim_11_v k (uniformValues_integrable k)
      (uniformDist_hasFiniteRevenue hN)).2 r
    exact h3.trans (uniform_optimal_reserve hN r)
  · rw [h1 _ (by norm_num), pow_succ]
    field_simp
    ring

/-- The optimal reserve price `r** = (N+1)^{-1/N}` against an all-inclusive ring. -/
noncomputable def cartelReserve (N : ℕ) : ℝ := (1 / (N + 1 : ℝ)) ^ (1 / (N : ℝ))

theorem cartelReserve_spec {N : ℕ} (hN : 1 ≤ N) :
    0 < cartelReserve N ∧ cartelReserve N < 1 ∧ cartelReserve N ^ N = 1 / (N + 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨Real.rpow_pos_of_pos (by positivity) _, ?_, ?_⟩
  · refine Real.rpow_lt_one (by positivity) ?_ (by positivity)
    rw [div_lt_one (by positivity)]; linarith
  · rw [cartelReserve, one_div (N : ℝ)]
    exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

/-- **Problem 11.1 (b)** (Krishna, p. 168). When all `N` bidders collude the expected revenue with
the reserve price `r ∈ [0, 1]` is `r (1 - r^N)`. The only optimal reserve price is `r** =
(N+1)^{-1/N}`, and the maximal revenue is `Π** = (N/(N+1)) (N+1)^{-1/N}`. -/
theorem problem_11_1_b [Nontrivial ι] :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ringRevenue (uniformValues ι) Finset.univ r =
        r * (1 - r ^ Fintype.card ι)) ∧
      (∀ r, IsRingOptimal (uniformValues ι) Finset.univ r ↔
        r = cartelReserve (Fintype.card ι)) ∧
      ringRevenue (uniformValues ι) Finset.univ (cartelReserve (Fintype.card ι)) =
        Fintype.card ι / (Fintype.card ι + 1) * cartelReserve (Fintype.card ι) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hN0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  obtain ⟨ha0, ha1, ha⟩ := cartelReserve_spec (N := Fintype.card ι) (by omega)
  set a := cartelReserve (Fintype.card ι)
  have h1 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ringRevenue (uniformValues ι) Finset.univ r =
      r * (1 - r ^ Fintype.card ι) := fun r hr => by
    rw [ringRevenue_univ uniformValues_integrable hr.1, uniformValues_topCdf hr]
  have h2 : ringRevenue (uniformValues ι) Finset.univ a =
      Fintype.card ι / (Fintype.card ι + 1) * a := by
    rw [h1 a ⟨ha0.le, ha1.le⟩, ha]; field_simp; ring
  have h3 : ∀ r, 0 ≤ r → r ≠ a → ringRevenue (uniformValues ι) Finset.univ r <
      ringRevenue (uniformValues ι) Finset.univ a := fun r hr hne => by
    rcases le_or_gt r 1 with h | h
    · rw [h2, h1 r ⟨hr, h⟩]
      -- Bernoulli's inequality for `r / a`
      have h4 := one_add_mul_self_lt_rpow_one_add (s := r / a - 1)
        (by linarith [div_nonneg hr ha0.le]) (sub_ne_zero.2 fun h => hne (by
          rwa [div_eq_one_iff_eq ha0.ne'] at h)) (p := (Fintype.card ι + 1 : ℕ))
          (by push_cast; linarith)
      rw [add_sub_cancel, Real.rpow_natCast, div_pow, pow_succ a, ha,
        lt_div_iff₀ (by positivity)] at h4
      have h5 : (1 + ((Fintype.card ι + 1 : ℕ) : ℝ) * (r / a - 1)) *
          (1 / (Fintype.card ι + 1) * a) = r - Fintype.card ι / (Fintype.card ι + 1) * a := by
        push_cast; field_simp; ring
      rw [h5, pow_succ] at h4
      linarith
    · rw [h2, ringRevenue_univ uniformValues_integrable hr]
      have h5 : topCdf (uniformValues ι) r = 1 := Finset.prod_eq_one fun i _ =>
        ValueDist.F_eq_one _ (EReal.coe_le_coe_iff.2 h.le)
      rw [h5, sub_self, mul_zero]
      positivity
  refine ⟨h1, fun r => ⟨fun h => ?_, fun h => ?_⟩, h2⟩
  · by_contra hne
    exact absurd (h.2 a ha0.le) (not_le.2 (h3 r h.1 hne))
  · subst h
    refine ⟨ha0.le, fun s hs => ?_⟩
    by_cases hsa : s = a
    · rw [hsa]
    · exact (h3 s hs hsa).le

/-- **Problem 11.1 (c)** (Krishna, p. 168). For every number `N ≥ 2` of bidders the optimal revenue
with collusion is more than one half of the optimal revenue without collusion, `Π** > Π*/2`. In
closed form: `(N - 1 + 2^{-N})/(N+1) < 2 (N/(N+1)) (N+1)^{-1/N}`. -/
theorem problem_11_1_c [Nontrivial ι] (k : ι) {r₁ r₂ : ℝ}
    (h1 : IsRingOptimal (uniformValues ι) {k} r₁)
    (h2 : IsRingOptimal (uniformValues ι) Finset.univ r₂) :
    1 / 2 * ringRevenue (uniformValues ι) {k} r₁ <
        ringRevenue (uniformValues ι) Finset.univ r₂ ∧
      1 / 2 * (((Fintype.card ι : ℝ) - 1 + (1 / 2) ^ Fintype.card ι) / (Fintype.card ι + 1)) <
        Fintype.card ι / (Fintype.card ι + 1) * cartelReserve (Fintype.card ι) := by
  obtain ⟨-, a1, a2⟩ := problem_11_1_a k
  obtain ⟨b1, b2, b3⟩ := problem_11_1_b (ι := ι)
  have h3 : 1 / 2 * ringRevenue (uniformValues ι) {k} r₁ <
      ringRevenue (uniformValues ι) Finset.univ r₂ := by
    -- compare with the reserve price `1/2`
    refine lt_of_lt_of_le ?_ (h2.2 (1 / 2) (by norm_num))
    rw [(a1 r₁).1 h1, a2, b1 _ (by norm_num)]
    have hN0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have h4 : (Fintype.card ι + 2 : ℝ) < 2 * 2 ^ Fintype.card ι := by
      have h5 : Fintype.card ι + 1 ≤ 2 ^ Fintype.card ι := Nat.lt_two_pow_self
      have h6 : (Fintype.card ι + 1 : ℝ) ≤ 2 ^ Fintype.card ι := by exact_mod_cast h5
      linarith
    have h7 : (Fintype.card ι + 2 : ℝ) * (1 / 2) ^ Fintype.card ι < 2 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; exact h4
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨h3, ?_⟩
  rwa [(a1 r₁).1 h1, a2, (b2 r₂).1 h2, b3] at h3

end Krishna.BiddingRings
