/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaBiddingRings.RingGains
import KrishnaPrivateValues.OptimalReserve

/-!
# The seller's revenue when there is a ring

Krishna, *Auction Theory*, §11.1.2 (pp. 163-165).

* `ringPrice`: the second-highest `Z^I` of `Y_1^I` and the outsiders' values, (11.3).
  `claim_11_t`: if the highest value is at least `r`, the seller gets `max {Z^I, r}`.
* `ringPriceCdf`: the distribution function `H^I` in closed form; `topCdf`: `G = ∏ F_j`.
* `claim_11_u`: the expected selling price `r (H^I(r) - G(r)) + ∫_r z dH^I(z)`, and
  `ringRevenue_eq`, a second form without a Stieltjes integral. `claim_11_u_density` has the density
  `h^I`, which exists unless the ring is all-inclusive.
* `equation_11_4`: the first-order condition.
* `claim_11_v`: with no ring and symmetric bidders the seller's problem is that of Chapter 2.
* `claim_11_w`: the comparison of `Z^J` and `Z^I` after (11.5).
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Finset ι} {r : ℝ}

/-! ### The price -/

/-- **(11.3)** (Krishna, p. 164): `Z^I`, the second-highest of the ring's highest value `Y_1^I` and
the values of the outsiders. In an all-inclusive ring there is only one number, and then `Z^I = 0`.
-/
noncomputable def ringPrice (C : Finset ι) (x : ι → ℝ) : ℝ :=
  orderStat 2 fun o : Option {j // j ∉ C} => o.elim (topOr 0 C x) fun j => x j

theorem measurable_ringPrice (C : Finset ι) : Measurable (ringPrice C) := by
  refine (measurable_orderStat 2).comp (measurable_pi_iff.2 fun o => ?_)
  cases o with
  | none => exact measurable_topOr 0 C
  | some j => exact measurable_pi_apply _

theorem ringPrice_univ (x : ι → ℝ) : ringPrice Finset.univ x = 0 := by
  have : IsEmpty {j : ι // j ∉ Finset.univ} := ⟨fun j => j.2 (Finset.mem_univ _)⟩
  have h : ∀ y : ℝ, (Finset.univ.filter fun o : Option {j : ι // j ∉ Finset.univ} =>
      y < o.elim (topOr 0 Finset.univ x) fun j => x j).card < 2 := fun y =>
    (Finset.card_le_univ _).trans_lt (by simp)
  simp only [ringPrice, orderStat, h, Set.ofPred_true, Real.sInf_univ]

/-- `Z^I ≤ t` iff no outsider's value exceeds `t`, or only one bidder's value does, an
outsider's. -/
theorem ringPrice_le_iff {x : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ringPrice C x ≤ t ↔ (∀ j, j ∉ C → x j ≤ t) ∨ ∃ j, j ∉ C ∧ ∀ k, k ≠ j → x k ≤ t := by
  by_cases hC : ∃ j, j ∉ C
  · obtain ⟨j₀, hj₀⟩ := hC
    have hc : 2 ≤ Fintype.card (Option {j // j ∉ C}) := by
      rw [Fintype.card_option]
      have : 0 < Fintype.card {j // j ∉ C} := Fintype.card_pos_iff.2 ⟨⟨j₀, hj₀⟩⟩
      omega
    rw [ringPrice, orderStat_le_iff (by norm_num) hc, Nat.lt_succ_iff, Finset.card_le_one]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      obtain ⟨⟨j, hj, hjt⟩, h2⟩ := hn
      obtain ⟨k, hkj, hkt⟩ := h2 j hj
      by_cases hk : k ∈ C
      · have := h none (hkt.trans_le (le_topOr_of_mem hk)) (some ⟨j, hj⟩) hjt
        cases this
      · have := h (some ⟨k, hk⟩) hkt (some ⟨j, hj⟩) hjt
        exact hkj (congrArg Subtype.val (Option.some.inj this))
    · rintro (h | ⟨j, hj, h⟩)
      · have h1 : ∀ o : Option {j // j ∉ C}, (t < o.elim (topOr 0 C x) fun j => x j) →
            o = none := fun o ho => by
          cases o with
          | none => rfl
          | some j => exact absurd ho (not_lt.2 (h j j.2))
        exact fun a ha b hb => (h1 a ha).trans (h1 b hb).symm
      · have h1 : ∀ o : Option {j // j ∉ C}, (t < o.elim (topOr 0 C x) fun j => x j) →
            o = some ⟨j, hj⟩ := fun o ho => by
          cases o with
          | none =>
            exact absurd ho (not_lt.2 (topOr_le_iff.2 ⟨ht, fun k hk => h k fun e => hj (e ▸ hk)⟩))
          | some k =>
            by_cases hkj : (k : ι) = j
            · exact congrArg some (Subtype.ext hkj)
            · exact absurd ho (not_lt.2 (h k hkj))
        exact fun a ha b hb => (h1 a ha).trans (h1 b hb).symm
  · push Not at hC
    have : C = Finset.univ := Finset.eq_univ_iff_forall.2 hC
    subst this
    rw [ringPrice_univ]
    simp [ht]

/-- `Z^I` is one of the bidders' values, unless the ring is all-inclusive. -/
theorem exists_ringPrice_eq (hC : C.Nonempty) (hU : ∃ j, j ∉ C) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ i, ringPrice C x = x i := by
  obtain ⟨j₀, hj₀⟩ := hU
  have hc : 2 ≤ Fintype.card (Option {j // j ∉ C}) := by
    rw [Fintype.card_option]
    have : 0 < Fintype.card {j // j ∉ C} := Fintype.card_pos_iff.2 ⟨⟨j₀, hj₀⟩⟩
    omega
  obtain ⟨o, ho⟩ := exists_orderStat_eq (k := 2) (by norm_num) hc
    fun o : Option {j // j ∉ C} => o.elim (topOr 0 C x) fun j => x j
  change ringPrice C x = _ at ho
  cases o with
  | none =>
    obtain ⟨k, hk⟩ := ringTop_nonempty hC x
    exact ⟨k, by rw [ho]; change topOr 0 C x = _; rw [topOr_ring hk, max_eq_left (hx k)]⟩
  | some j => exact ⟨j, ho⟩

theorem ringPrice_nonneg (hC : C.Nonempty) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ringPrice C x := by
  by_cases hU : ∃ j, j ∉ C
  · obtain ⟨i, hi⟩ := exists_ringPrice_eq hC hU hx
    rw [hi]; exact hx i
  · push Not at hU
    rw [Finset.eq_univ_iff_forall.2 hU, ringPrice_univ]

/-- **p. 164** (Krishna): the object is sold iff the highest value `Y_1^N` is at least `r`, and then
the seller receives `max {Z^I, r}`. This holds at every profile of nonnegative values, ties
included. -/
theorem claim_11_t [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) (x : ι → ℝ) :
    revenueAt (collusive C r) x = if ∃ i, r ≤ x i then max r (ringPrice C x) else 0 := by
  have hw : ∑ i, (collusive C r).Q x i * x i = if ∃ i, r ≤ x i then orderStat 1 x else 0 :=
    (welfare_collusive hC r x).trans (welfare_secondPriceDirect r x)
  have hp : ∑ i, profitAt (collusive C r) x i =
      max (topOr r C x - topOr r (Finset.univ \ C) x) 0 +
        ∑ j ∈ Finset.univ \ C, max (x j - topOr r (Finset.univ.erase j) x) 0 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ C), claim_11_d_ring_profit hC, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [claim_11_c_profit hC (Finset.mem_sdiff.1 hj).2, profitAt_secondPriceDirect]
  rw [revenueAt_eq, hw, hp]
  set A := topOr r C x with hA
  set B := topOr r (Finset.univ \ C) x with hB
  split_ifs with h
  · obtain ⟨m, hm⟩ := ringTop_nonempty (Finset.univ_nonempty (α := ι)) x
    have hmax : ∀ k, x k ≤ x m := fun k => (mem_ringTop.1 hm).2 k (Finset.mem_univ k)
    have hmr : r ≤ x m := by obtain ⟨i, hi⟩ := h; exact hi.trans (hmax i)
    rw [orderStat_one_eq_of_forall_le hmax]
    have h0 : 0 ≤ max r (ringPrice C x) := hr.trans (le_max_left _ _)
    have hAm : A ≤ x m := topOr_le_iff.2 ⟨hmr, fun k _ => hmax k⟩
    have hBm : B ≤ x m := topOr_le_iff.2 ⟨hmr, fun k _ => hmax k⟩
    by_cases hAB : B ≤ A
    · -- the ring has the highest value
      have h1 : ∀ j ∈ Finset.univ \ C, max (x j - topOr r (Finset.univ.erase j) x) 0 = 0 :=
        fun j hj => max_eq_right (by
          have h2 : x j ≤ B := le_topOr_of_mem hj
          have h3 : A ≤ topOr r (Finset.univ.erase j) x := topOr_mono (fun k hk =>
            Finset.mem_erase.2 ⟨fun e : k = j => (Finset.mem_sdiff.1 hj).2 (e ▸ hk),
              Finset.mem_univ k⟩) x
          linarith)
      have h4 : A = x m := by
        refine le_antisymm hAm ?_
        by_cases hmC : m ∈ C
        · exact le_topOr_of_mem hmC
        · exact (le_topOr_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ m, hmC⟩)).trans hAB
      rw [Finset.sum_eq_zero h1, max_eq_left (by linarith), h4]
      have h5 : B = max r (ringPrice C x) := by
        refine eq_of_forall_ge_iff fun t => ?_
        by_cases ht : r ≤ t
        · rw [hB, topOr_le_iff, max_le_iff, ringPrice_le_iff (hr.trans ht)]
          refine and_congr_right fun _ => ⟨fun h => Or.inl fun j hj =>
            h j (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩), ?_⟩
          rintro (h | ⟨j, hj, h⟩)
          · exact fun j hj => h j (Finset.mem_sdiff.1 hj).2
          · have h6 : A ≤ t := topOr_le_iff.2 ⟨ht, fun k hk => h k fun e => hj (e ▸ hk)⟩
            exact fun k hk => (le_topOr_of_mem hk).trans (hAB.trans h6)
        · exact ⟨fun h => absurd ((le_topOr r _ x).trans h) ht,
            fun h => absurd ((le_max_left _ _).trans h) ht⟩
      linarith
    · -- an outsider has the highest value
      push Not at hAB
      have hmC : m ∉ C := fun hmC => absurd (hBm.trans (le_topOr_of_mem hmC)) (not_le.2 hAB)
      have h1 : ∀ j ∈ Finset.univ \ C, j ≠ m →
          max (x j - topOr r (Finset.univ.erase j) x) 0 = 0 := fun j _ hj =>
        max_eq_right (by
          have h2 : x m ≤ topOr r (Finset.univ.erase j) x :=
            le_topOr_of_mem (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ m⟩)
          linarith [hmax j])
      rw [Finset.sum_eq_single_of_mem m (Finset.mem_sdiff.2 ⟨Finset.mem_univ m, hmC⟩) h1,
        max_eq_right (by linarith)]
      have h3 : topOr r (Finset.univ.erase m) x ≤ x m :=
        topOr_le_iff.2 ⟨hmr, fun k _ => hmax k⟩
      rw [max_eq_left (by linarith)]
      have h5 : topOr r (Finset.univ.erase m) x = max r (ringPrice C x) := by
        refine eq_of_forall_ge_iff fun t => ?_
        by_cases ht : r ≤ t
        · rw [topOr_le_iff, max_le_iff, ringPrice_le_iff (hr.trans ht)]
          refine and_congr_right fun _ => ⟨fun h => Or.inr ⟨m, hmC, fun k hk =>
            h k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)⟩, ?_⟩
          rintro (h | ⟨j, hj, h⟩) k hk
          · exact (hmax k).trans (h m hmC)
          · by_cases hjm : j = m
            · exact h k (hjm ▸ (Finset.mem_erase.1 hk).1)
            · exact (hmax k).trans (h m fun e => hjm e.symm)
        · exact ⟨fun h => absurd ((le_topOr r _ x).trans h) ht,
            fun h => absurd ((le_max_left _ _).trans h) ht⟩
      linarith
  · push Not at h
    have h1 : A = r := le_antisymm (topOr_le_iff.2 ⟨le_rfl, fun k _ => (h k).le⟩) (le_topOr _ _ _)
    have h2 : r ≤ B := le_topOr _ _ _
    rw [h1, max_eq_right (by linarith), Finset.sum_eq_zero fun j _ => max_eq_right (by
      linarith [h j, le_topOr r (Finset.univ.erase j) x])]
    ring

/-! ### The distribution functions -/

/-- Krishna, p. 164: `G(y) = ∏_j F_j(y)`, the distribution function of the highest value `Y_1^N`. -/
noncomputable def topCdf (D : ι → ValueDist) (t : ℝ) : ℝ := ∏ j, (D j).F t

/-- The distribution function `H^I` of `Z^I` (Krishna, p. 164), for `t ≥ 0`: either no outsider's
value exceeds `t`, or exactly one bidder's value does, and that bidder is an outsider. -/
noncomputable def ringPriceCdf (D : ι → ValueDist) (C : Finset ι) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ \ C, (D j).F t +
    ∑ j ∈ Finset.univ \ C, (1 - (D j).F t) * ∏ k ∈ Finset.univ.erase j, (D k).F t

omit [DecidableEq ι] in
/-- The probability of a box. -/
theorem prior_real_box (D : ι → ValueDist) (s : ι → Set ℝ) :
    (Env.ofDists D).prior.real (Set.univ.pi s) = ∏ i, (D i).law.real (s i) := by
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  change (Measure.pi fun i => (D i).law).real _ = _
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

omit [DecidableEq ι] in
theorem topCdf_eq (D : ι → ValueDist) (t : ℝ) :
    (Env.ofDists D).prior.real {x | ∀ i, x i ≤ t} = topCdf D t := by
  have h : {x : ι → ℝ | ∀ i, x i ≤ t} = Set.univ.pi fun _ => Set.Iic t := by
    ext x; simp only [Set.mem_univ_pi]; rfl
  rw [h, prior_real_box, topCdf]
  exact Finset.prod_congr rfl fun i _ => ((D i).F_eq_measureReal t).symm

/-- `H^I` is the distribution function of `Z^I`. -/
theorem ringPriceCdf_eq (D : ι → ValueDist) (C : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    (Env.ofDists D).prior.real {x | ringPrice C x ≤ t} = ringPriceCdf D C t := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  let S : ι → Set (ι → ℝ) := fun j =>
    Set.univ.pi (Function.update (fun _ => Set.Iic t) j (Set.Ioi t))
  let T : Set (ι → ℝ) := Set.univ.pi fun j => if j ∈ C then Set.univ else Set.Iic t
  have hS : ∀ j x, x ∈ S j ↔ t < x j ∧ ∀ k, k ≠ j → x k ≤ t := fun j x => by
    simp only [S, Set.mem_univ_pi]
    refine ⟨fun h => ⟨by simpa using h j, fun k hk => by simpa [hk] using h k⟩, fun h k => ?_⟩
    by_cases hk : k = j
    · subst hk; simpa using h.1
    · simpa [hk] using h.2 k hk
  have hT : ∀ x, x ∈ T ↔ ∀ j, j ∉ C → x j ≤ t := fun x => by
    simp only [T, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases hj : j ∈ C <;> simp [hj]
  have h1 : {x | ringPrice C x ≤ t} = T ∪ ⋃ j ∈ Finset.univ \ C, S j := by
    ext x
    change ringPrice C x ≤ t ↔ _
    rw [ringPrice_le_iff ht, Set.mem_union, hT]
    simp only [Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, hS, exists_prop]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact Or.inl h
      · by_cases hjt : x j ≤ t
        · exact Or.inl fun k _ => if e : k = j then e ▸ hjt else h k e
        · exact Or.inr ⟨j, hj, not_le.1 hjt, h⟩
    · rintro (h | ⟨j, hj, -, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, h⟩
  have hSm : ∀ j, MeasurableSet (S j) := fun j => MeasurableSet.univ_pi fun k => by
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have h2 : Disjoint T (⋃ j ∈ Finset.univ \ C, S j) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_iUnion, exists_prop] at hx'
    obtain ⟨j, hj, hxj⟩ := hx'
    exact absurd ((hT x).1 hx j (Finset.mem_sdiff.1 hj).2) (not_le.2 ((hS j x).1 hxj).1)
  have h3 : (↑(Finset.univ \ C) : Set ι).PairwiseDisjoint S := fun i _ j _ hij => by
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    exact absurd (((hS j x).1 hx').2 i hij) (not_le.2 ((hS i x).1 hx).1)
  rw [h1, measureReal_union h2 (Finset.measurableSet_biUnion _ fun j _ => hSm j)
    (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_biUnion_finset h3 (fun j _ => hSm j) fun j _ => measure_ne_top _ _, ringPriceCdf]
  congr 1
  · rw [prior_real_box, ← Finset.prod_sdiff (Finset.subset_univ C)]
    rw [Finset.prod_eq_one (s := C) fun j hj => ?_, mul_one]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [(Finset.mem_sdiff.1 hj).2, ↓reduceIte, (D j).F_eq_measureReal]
    · have := (D j).isProbabilityMeasure_law
      simp [hj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [prior_real_box, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp [(D j).law_real_Ioi]
    · refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_erase.1 hk).1, (D k).F_eq_measureReal]

omit [DecidableEq ι] in
theorem topCdf_nonneg (D : ι → ValueDist) (t : ℝ) : 0 ≤ topCdf D t :=
  Finset.prod_nonneg fun j _ => (D j).F_nonneg t

omit [DecidableEq ι] in
theorem topCdf_le_one (D : ι → ValueDist) (t : ℝ) : topCdf D t ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => (D j).F_nonneg t) fun j _ => (D j).F_le_one t

omit [DecidableEq ι] in
theorem topCdf_continuous (D : ι → ValueDist) : Continuous (topCdf D) :=
  continuous_finsetProd _ fun j _ => (D j).F_continuous

theorem ringPriceCdf_continuous (D : ι → ValueDist) (C : Finset ι) :
    Continuous (ringPriceCdf D C) :=
  (continuous_finsetProd _ fun j _ => (D j).F_continuous).add
    (continuous_finsetSum _ fun j _ => (continuous_const.sub (D j).F_continuous).mul
      (continuous_finsetProd _ fun k _ => (D k).F_continuous))

theorem ringPriceCdf_le_one (D : ι → ValueDist) (C : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    ringPriceCdf D C t ≤ 1 := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  rw [← ringPriceCdf_eq D C ht]
  exact measureReal_le_one

theorem topCdf_le_ringPriceCdf (D : ι → ValueDist) (C : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    topCdf D t ≤ ringPriceCdf D C t := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  rw [← ringPriceCdf_eq D C ht, ← topCdf_eq]
  exact measureReal_mono fun x hx => (ringPrice_le_iff ht).2 (Or.inl fun j _ => hx j)

/-- With an all-inclusive ring `Z^I = 0`, so that `H^I = 1`. -/
theorem ringPriceCdf_univ (D : ι → ValueDist) (t : ℝ) : ringPriceCdf D Finset.univ t = 1 := by
  simp [ringPriceCdf]

/-! ### The expected selling price -/

/-- The seller's expected revenue as a function of the reserve price when there is a ring `C`. -/
noncomputable def ringRevenue (D : ι → ValueDist) (C : Finset ι) (r : ℝ) : ℝ :=
  (collusive C r).revenue (Env.ofDists D)

theorem ringRevenue_eq_integral (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ringRevenue D C r = ∫ x, revenueAt (collusive C r) x ∂(Env.ofDists D).prior ∧
      Integrable (revenueAt (collusive C r)) (Env.ofDists D).prior :=
  ⟨DirectMechanism.revenue_eq_integral_sum fun i => collusive_M_integrable hC hr hD i,
    integrable_finsetSum _ fun i _ => collusive_M_integrable hC hr hD i⟩

theorem ringPrice_integrable (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    Integrable (ringPrice C) (Env.ofDists D).prior := by
  have h1 : ∀ i, Integrable (fun x : ι → ℝ => |x i|) (Env.ofDists D).prior := fun i => by
    have := (Env.ofDists D).prob
    exact ((measurePreserving_eval (Env.ofDists D).μ i).integrable_comp_of_integrable (hD i)).abs
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => h1 i)
    (measurable_ringPrice C).aestronglyMeasurable ?_
  filter_upwards [ae_open_values D] with x hx
  have h0 : ∀ i, 0 ≤ x i := fun i => (hx i).1.le
  rw [Real.norm_eq_abs, abs_of_nonneg (ringPrice_nonneg hC h0)]
  refine (ringPrice_le_iff (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 (Or.inl fun j _ => ?_)
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))

/-- **p. 164** (Krishna): the expected selling price is `r (H^I(r) - G(r)) + ∫_r^ω z dH^I(z)`. The
first term comes from the sales at the reserve price, the second one from the sales at a price above
it. The integral is here with respect to the law of `Z^I`. -/
theorem claim_11_u [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ringRevenue D C r = r * (ringPriceCdf D C r - topCdf D r) +
      ∫ z in Set.Ioi r, z ∂((Env.ofDists D).prior.map (ringPrice C)) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have hm := measurable_ringPrice C
  have hA : MeasurableSet {x : ι → ℝ | ringPrice C x ≤ r} := hm measurableSet_Iic
  have hB : MeasurableSet {x : ι → ℝ | ∀ i, x i ≤ r} := by
    have h : {x : ι → ℝ | ∀ i, x i ≤ r} = Set.univ.pi fun _ => Set.Iic r := by
      ext x; simp only [Set.mem_univ_pi]; rfl
    rw [h]; exact MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have hE : MeasurableSet {x : ι → ℝ | r < ringPrice C x} := hm measurableSet_Ioi
  have h1 : revenueAt (collusive C r) =ᵐ[(Env.ofDists D).prior] fun x =>
      {x : ι → ℝ | ringPrice C x ≤ r}.indicator (fun _ => r) x -
        {x : ι → ℝ | ∀ i, x i ≤ r}.indicator (fun _ => r) x +
          {x : ι → ℝ | r < ringPrice C x}.indicator (ringPrice C) x := by
    filter_upwards [ae_ne_value D r] with x hx
    rw [claim_11_t hC hr]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have h2 : (∃ i, r ≤ x i) ↔ ¬ ∀ i, x i ≤ r := by
      push Not
      exact exists_congr fun i => ⟨fun h => lt_of_le_of_ne h (hx i).symm, le_of_lt⟩
    have h3 : (∀ i, x i ≤ r) → ringPrice C x ≤ r := fun h =>
      (ringPrice_le_iff hr).2 (Or.inl fun j _ => h j)
    by_cases h4 : ∀ i, x i ≤ r
    · have h5 := h3 h4
      simp only [h2, h4, h5, not_lt.2 h5, implies_true, not_true_eq_false, ↓reduceIte]
      ring
    · by_cases h5 : ringPrice C x ≤ r
      · simp only [h2, h4, h5, not_lt.2 h5, not_false_eq_true, ↓reduceIte, max_eq_left h5]
        ring
      · simp only [h2, h4, h5, not_le.1 h5, not_false_eq_true, ↓reduceIte,
          max_eq_right (not_le.1 h5).le]
        ring
  have i1 := (integrable_const (μ := (Env.ofDists D).prior) r).indicator hA
  have i2 := (integrable_const (μ := (Env.ofDists D).prior) r).indicator hB
  have i3 := (ringPrice_integrable hC hD).indicator hE
  have j1 := integral_add (i1.sub i2) i3
  simp only [Pi.sub_apply] at j1
  rw [(ringRevenue_eq_integral hC hr hD).1, integral_congr_ae h1, j1,
    integral_sub i1 i2, integral_indicator hA, integral_indicator hB, integral_indicator hE,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, topCdf_eq,
    ringPriceCdf_eq D C hr, setIntegral_map (f := fun z => z) measurableSet_Ioi
      aestronglyMeasurable_id hm.aemeasurable]
  change _ = _ + ∫ x in {x : ι → ℝ | r < ringPrice C x}, ringPrice C x ∂(Env.ofDists D).prior
  ring

/-- Unless the ring is all-inclusive, `Z^I` has a density. -/
theorem ringPrice_law_absolutelyContinuous (hC : C.Nonempty) (hU : ∃ j, j ∉ C)
    (D : ι → ValueDist) : (Env.ofDists D).prior.map (ringPrice C) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.map_apply (measurable_ringPrice C) hs]
  have h1 : ∀ᵐ x ∂(Env.ofDists D).prior, ∀ i, x i ∉ s := ae_all_iff.2 fun i =>
    (Env.ofDists D).ae_prior (i := i) (p := fun t => t ∉ s)
      (measure_eq_zero_iff_ae_notMem.1 ((D i).law_absolutelyContinuous h0))
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1, ae_open_values D] with x hx hx'
  obtain ⟨i, hi⟩ := exists_ringPrice_eq hC hU fun i => (hx' i).1.le
  change ringPrice C x ∉ s
  rw [hi]
  exact hx i

/-- With an all-inclusive ring the law of `Z^I` is an atom at zero, and there is no density `h^I`.
-/
theorem ringPrice_law_univ (D : ι → ValueDist) :
    (Env.ofDists D).prior.map (ringPrice (Finset.univ : Finset ι)) = Measure.dirac 0 := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have h : ringPrice (Finset.univ : Finset ι) = fun _ => 0 := funext ringPrice_univ
  rw [h, Measure.map_const, measure_univ, one_smul]

/-- **p. 164** (Krishna): the expected selling price with the density `h^I` of `Z^I`, for a ring
that is not all-inclusive. -/
theorem claim_11_u_density [Nontrivial ι] (hC : C.Nonempty) (hU : ∃ j, j ∉ C) (hr : 0 ≤ r)
    {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ∃ h : ℝ → ℝ, (∀ z, 0 ≤ h z) ∧
      (∀ t, 0 ≤ t → ringPriceCdf D C t = ∫ z in Set.Iic t, h z) ∧
      ringRevenue D C r = r * (ringPriceCdf D C r - topCdf D r) + ∫ z in Set.Ioi r, z * h z := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have hm := measurable_ringPrice C
  set ν := (Env.ofDists D).prior.map (ringPrice C) with hν
  have hP : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this
  have hac : ν ≪ volume := ringPrice_law_absolutelyContinuous hC hU D
  refine ⟨fun z => (ν.rnDeriv volume z).toReal, fun z => ENNReal.toReal_nonneg, fun t ht => ?_, ?_⟩
  · rw [Measure.setIntegral_toReal_rnDeriv hac, ← ringPriceCdf_eq D C ht, hν,
      map_measureReal_apply hm measurableSet_Iic]
    rfl
  · rw [claim_11_u hC hr hD, ← setIntegral_rnDeriv_smul hac measurableSet_Ioi]
    simp only [smul_eq_mul, mul_comm]

/-- The expected selling price in a form without a Stieltjes integral:
`r (1 - G(r)) + ∫_r^∞ (1 - H^I(t)) dt`. -/
theorem ringRevenue_eq [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ringRevenue D C r = r * (1 - topCdf D r) + ∫ t in Set.Ioi r, (1 - ringPriceCdf D C t) ∧
      IntegrableOn (fun t => 1 - ringPriceCdf D C t) (Set.Ioi 0) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have hm := measurable_ringPrice C
  have hZ : ∀ t, 0 ≤ t → (Env.ofDists D).prior.real {x | t < ringPrice C x} =
      1 - ringPriceCdf D C t := fun t ht => by
    have h : {x : ι → ℝ | t < ringPrice C x} = {x | ringPrice C x ≤ t}ᶜ := by ext; simp
    have h' : MeasurableSet {x : ι → ℝ | ringPrice C x ≤ t} := hm measurableSet_Iic
    rw [h, probReal_compl_eq_one_sub h', ringPriceCdf_eq D C ht]
  have hG : (Env.ofDists D).prior.real {x | ∃ i, r ≤ x i} = 1 - topCdf D r := by
    have h : (Env.ofDists D).prior.real {x | ∃ i, r ≤ x i} =
        (Env.ofDists D).prior.real {x | ∀ i, x i ≤ r}ᶜ := by
      refine measureReal_congr ?_
      filter_upwards [ae_ne_value D r] with x hx
      refine propext ?_
      change (∃ i, r ≤ x i) ↔ ¬ ∀ i, x i ≤ r
      push Not
      exact exists_congr fun i => ⟨fun h => lt_of_le_of_ne h (hx i).symm, le_of_lt⟩
    have hB : MeasurableSet {x : ι → ℝ | ∀ i, x i ≤ r} := by
      have h : {x : ι → ℝ | ∀ i, x i ≤ r} = Set.univ.pi fun _ => Set.Iic r := by
        ext x; simp only [Set.mem_univ_pi]; rfl
      rw [h]; exact MeasurableSet.univ_pi fun _ => measurableSet_Iic
    rw [h, probReal_compl_eq_one_sub hB, topCdf_eq]
  obtain ⟨h1, h2⟩ := ringRevenue_eq_integral hC hr hD
  have hnn : ∀ x, 0 ≤ revenueAt (collusive C r) x := fun x =>
    Finset.sum_nonneg fun i _ => (collusive_bounds hC hr x i).2.2.1
  have hInt : IntegrableOn (fun t => 1 - ringPriceCdf D C t) (Set.Ioi 0) := by
    have h3 := (ringPrice_integrable hC hD)
    have h4 : 0 ≤ᵐ[(Env.ofDists D).prior] ringPrice C := by
      filter_upwards [ae_open_values D] with x hx
      exact ringPrice_nonneg hC fun i => (hx i).1.le
    have h5 := lintegral_eq_lintegral_meas_lt _ h4 h3.aemeasurable
    refine ⟨(continuous_const.sub (ringPriceCdf_continuous D C)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      sub_nonneg.2 (ringPriceCdf_le_one D C (le_of_lt ht)))]
    refine lt_of_le_of_lt (le_of_eq ?_) (h5 ▸ h3.lintegral_lt_top)
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [← hZ t (le_of_lt ht), ofReal_measureReal]
  refine ⟨?_, hInt⟩
  rw [h1, h2.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hnn)]
  have h3 : ∀ t ∈ Set.Ioo 0 r, (Env.ofDists D).prior.real
      {x | t < revenueAt (collusive C r) x} = 1 - topCdf D r := fun t ht => by
    rw [← hG]
    congr 1
    ext x
    change t < revenueAt (collusive C r) x ↔ ∃ i, r ≤ x i
    rw [claim_11_t hC hr]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => ht.2.trans_le (le_max_left _ _)⟩
    · exact ⟨fun h' => absurd h' (not_lt.2 ht.1.le), fun h' => absurd h' h⟩
  have h4 : ∀ t ∈ Set.Ioi r, (Env.ofDists D).prior.real
      {x | t < revenueAt (collusive C r) x} = 1 - ringPriceCdf D C t := fun t ht => by
    have ht' : r < t := ht
    rw [← hZ t (hr.trans ht'.le)]
    congr 1
    ext x
    change t < revenueAt (collusive C r) x ↔ t < ringPrice C x
    rw [claim_11_t hC hr]
    split_ifs with h
    · rw [lt_max_iff]
      exact ⟨fun h' => h'.resolve_left ht'.not_gt, Or.inr⟩
    · push Not at h
      have h5 : ringPrice C x ≤ t := (ringPrice_le_iff (hr.trans ht'.le)).2
        (Or.inl fun j _ => ((h j).trans ht').le)
      exact ⟨fun h' => absurd h' (not_lt.2 (hr.trans ht'.le)), fun h' => absurd h' (not_lt.2 h5)⟩
  have i1 : IntegrableOn (fun t => (Env.ofDists D).prior.real
      {x | t < revenueAt (collusive C r) x}) (Set.Ioc 0 r) := by
    have hanti : Antitone fun t => (Env.ofDists D).prior.real
        {x | t < revenueAt (collusive C r) x} := fun s t hst =>
      measureReal_mono fun x hx => lt_of_le_of_lt hst hx
    exact hanti.locallyIntegrable.integrableOn_isCompact isCompact_Icc |>.mono_set
      Set.Ioc_subset_Icc_self
  have i2 : IntegrableOn (fun t => (Env.ofDists D).prior.real
      {x | t < revenueAt (collusive C r) x}) (Set.Ioi r) :=
    (hInt.mono_set (Set.Ioi_subset_Ioi hr)).congr_fun (fun t ht => (h4 t ht).symm)
      measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi hr, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi i1 i2, setIntegral_congr_fun measurableSet_Ioi h4,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo h3, setIntegral_const,
    Real.volume_real_Ioo_of_le hr, sub_zero, smul_eq_mul]

/-- **p. 164** (Krishna): the derivative of the expected selling price in the reserve price is
`H^I(r) - G(r) - r g(r)`, where `g` is the density of the highest value. -/
theorem hasDerivAt_ringRevenue [Nontrivial ι] (hC : C.Nonempty) (hr : 0 < r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {g : ℝ} (hg : HasDerivAt (topCdf D) g r) :
    HasDerivAt (ringRevenue D C) (ringPriceCdf D C r - topCdf D r - r * g) r := by
  have hc : Continuous fun t => 1 - ringPriceCdf D C t :=
    continuous_const.sub (ringPriceCdf_continuous D C)
  have hInt := (ringRevenue_eq hC le_rfl hD).2
  have h1 : (fun s => s * (1 - topCdf D s) + ((∫ t in Set.Ioi 0, (1 - ringPriceCdf D C t)) -
      ∫ t in (0 : ℝ)..s, (1 - ringPriceCdf D C t))) =ᶠ[nhds r] ringRevenue D C := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [(ringRevenue_eq hC (le_of_lt hs) hD).1,
      ← intervalIntegral.integral_Ioi_sub_Ioi hInt (le_of_lt hs)]
    ring
  have h2 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h3 := ((hasDerivAt_id r).mul (hg.const_sub 1)).add (h2.const_sub
    (∫ t in Set.Ioi 0, (1 - ringPriceCdf D C t)))
  refine (h3.congr_of_eventuallyEq h1.symm).congr_deriv ?_
  simp only [id_eq]
  ring

/-- The density `g(r) = ∑_i f_i(r) ∏_{k ≠ i} F_k(r)` of the highest value `Y_1^N` (Krishna,
p. 164). -/
noncomputable def topPdf (D : ι → ValueDist) (t : ℝ) : ℝ :=
  ∑ i, (∏ k ∈ Finset.univ.erase i, (D k).F t) * (D i).f t

/-- `g` is the derivative of `G`, except perhaps at the upper ends `ω_i` of the supports. -/
theorem hasDerivAt_topCdf (D : ι → ValueDist) (hr : 0 < r) (hne : ∀ i, (r : EReal) ≠ (D i).ω) :
    HasDerivAt (topCdf D) (topPdf D r) r :=
  HasDerivAt.fun_finsetProd fun i _ => (D i).hasDerivAt_F_of_ne hr (hne i)

/-- `r` is an optimal reserve price for a seller who faces the ring `C`. -/
def IsRingOptimal (D : ι → ValueDist) (C : Finset ι) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ s, 0 ≤ s → ringRevenue D C s ≤ ringRevenue D C r

/-- **(11.4)** (Krishna, p. 164): a positive optimal reserve price `r*` satisfies
`H^I(r*) - G(r*) - r* g(r*) = 0`. If the supports differ, `r*` should not be the upper end of one of
them. -/
theorem equation_11_4 [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hopt : IsRingOptimal D C r) (hr : 0 < r)
    (hne : ∀ i, (r : EReal) ≠ (D i).ω) :
    ringPriceCdf D C r - topCdf D r - r * topPdf D r = 0 := by
  refine IsLocalMax.hasDerivAt_eq_zero ?_
    (hasDerivAt_ringRevenue hC hr hD (hasDerivAt_topCdf D hr hne))
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact hopt.2 s (le_of_lt hs)

/-- **p. 164** (Krishna): when there is no ring and the bidders are symmetric, the seller's expected
revenue is that of Chapter 2 with `x₀ = 0`, and so the optimal reserve prices are the same. -/
theorem claim_11_v [Nontrivial ι] (k : ι) {D : ValueDist} (hD : Integrable (fun x => x) D.law)
    (hF : HasFiniteRevenue D (Fintype.card ι)) :
    (∀ r, 0 ≤ r → ringRevenue (fun _ : ι => D) {k} r = sellerProfit D (Fintype.card ι) 0 r) ∧
      ∀ r, IsRingOptimal (fun _ : ι => D) {k} r ↔ IsOptimalReserve D (Fintype.card ι) 0 r := by
  have h1 : ∀ r, 0 ≤ r → ringRevenue (fun _ : ι => D) {k} r =
      sellerProfit D (Fintype.card ι) 0 r := fun r hr => by
    rw [(ringRevenue_eq_integral (Finset.singleton_nonempty k) hr fun _ => hD).1,
      ← (sellerPayoff_reserve hF 0 hr).2, collusive_singleton]
    simp only [Format.sellerPayoff, mul_zero, add_zero]
    rfl
  refine ⟨h1, fun r => and_congr_right fun hr => ?_⟩
  rw [isMaxOn_iff]
  exact forall_congr' fun s => ⟨fun h hs => by rw [← h1 s hs, ← h1 r hr]; exact h hs,
    fun h hs => by rw [h1 s hs, h1 r hr]; exact h hs⟩

/-! ### Enlarging the ring -/

/-- **p. 165** (Krishna): `Z^J ≤ Z^I` if the ring grows from `I` to `J`. -/
theorem ringPrice_anti (hC : C.Nonempty) {C' : Finset ι} (h : C ⊆ C') {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) : ringPrice C' x ≤ ringPrice C x := by
  have h0 := ringPrice_nonneg hC hx
  refine (ringPrice_le_iff h0).2 ?_
  rcases (ringPrice_le_iff h0).1 le_rfl with h1 | ⟨j, hj, h1⟩
  · exact Or.inl fun j hj => h1 j fun e => hj (h e)
  · by_cases hj' : j ∈ C'
    · exact Or.inl fun k hk => h1 k fun e => hk (e ▸ hj')
    · exact Or.inr ⟨j, hj', h1⟩

/-- **p. 165** (Krishna), after (11.5): the bidder `i` joins the ring `I`, and `J = I ∪ {i}`. Let
`B = Y_1^{N∖J}` be the highest value of the bidders who stay outside.

* If the smaller of `Y_1^I` and `X_i` exceeds `B`, then `Z^I` is that smaller value, `Z^J = B`, and
  so `Z^J < Z^I`.
* In all other circumstances `Z^J = Z^I`.

Hence `Z^J` and `Z^I` can only differ if (i) `Z^I = X_i > B` or (ii) `Z^I = Y_1^I ≤ X_i` and
`Y_1^I > B`. -/
theorem claim_11_w (hC : C.Nonempty) {i : ι} (hi : i ∉ C) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (topOr 0 (Finset.univ \ insert i C) x < min (topOr 0 C x) (x i) →
      ringPrice C x = min (topOr 0 C x) (x i) ∧
        ringPrice (insert i C) x = topOr 0 (Finset.univ \ insert i C) x) ∧
      (min (topOr 0 C x) (x i) ≤ topOr 0 (Finset.univ \ insert i C) x →
        ringPrice (insert i C) x = ringPrice C x) := by
  have h0 := ringPrice_nonneg hC hx
  have h0' := ringPrice_nonneg (Finset.insert_nonempty i C) hx
  set B := topOr 0 (Finset.univ \ insert i C) x with hB
  have hBt : ∀ t, 0 ≤ t → (B ≤ t ↔ ∀ j, j ∉ insert i C → x j ≤ t) := fun t ht => by
    rw [hB, topOr_le_iff]
    exact ⟨fun h j hj => h.2 j (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩),
      fun h => ⟨ht, fun j hj => h j (Finset.mem_sdiff.1 hj).2⟩⟩
  have hAt : ∀ t, 0 ≤ t → (topOr 0 C x ≤ t ↔ ∀ j ∈ C, x j ≤ t) := fun t ht => by
    rw [topOr_le_iff]; exact and_iff_right ht
  have hB0 : 0 ≤ B := le_topOr _ _ _
  have hm0 : 0 ≤ min (topOr 0 C x) (x i) := le_min (le_topOr _ _ _) (hx i)
  have ext : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (∀ t, 0 ≤ t → (a ≤ t ↔ b ≤ t)) → a = b :=
    fun ha hb h => le_antisymm ((h _ hb).2 le_rfl) ((h _ ha).1 le_rfl)
  refine ⟨fun hlt => ⟨ext h0 hm0 fun t ht => ?_, ext h0' hB0 fun t ht => ?_⟩, fun hle =>
    ext h0' h0 fun t ht => ⟨fun h => ?_, fun h =>
      (ringPrice_anti hC (Finset.subset_insert i C) hx).trans h⟩⟩
  · rw [ringPrice_le_iff ht]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact min_le_of_right_le (h i hi)
      · by_cases hji : i = j
        · exact min_le_of_left_le ((hAt t ht).2 fun k hk => h k fun e => hj (e ▸ hk))
        · exact min_le_of_right_le (h i hji)
    · intro h
      have hBt' := (hBt t ht).1 (hlt.le.trans h)
      rcases min_le_iff.1 h with h1 | h1
      · refine Or.inr ⟨i, hi, fun k hk => ?_⟩
        by_cases hkC : k ∈ C
        · exact (hAt t ht).1 h1 k hkC
        · exact hBt' k (by simp [hk, hkC])
      · refine Or.inl fun k hk => ?_
        by_cases hki : k = i
        · exact hki ▸ h1
        · exact hBt' k (by simp [hk, hki])
  · rw [ringPrice_le_iff ht, hBt t ht]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨j, hj, h⟩)
    · exact h
    · have hiC : i ≠ j := fun e => hj (e ▸ Finset.mem_insert_self i C)
      have h1 : min (topOr 0 C x) (x i) ≤ t := min_le_of_right_le (h i hiC)
      exact (hBt t ht).1 (hlt.le.trans h1)
  · refine (ringPrice_le_iff ht).2 ?_
    rcases (ringPrice_le_iff ht).1 h with h | ⟨j, hj, h⟩
    · rcases min_le_iff.1 (hle.trans ((hBt t ht).2 h)) with h1 | h1
      · refine Or.inr ⟨i, hi, fun k hk => ?_⟩
        by_cases hkC : k ∈ C
        · exact (hAt t ht).1 h1 k hkC
        · exact h k (by simp [hk, hkC])
      · refine Or.inl fun k hk => ?_
        by_cases hki : k = i
        · exact hki ▸ h1
        · exact h k (by simp [hk, hki])
    · exact Or.inr ⟨j, fun e => hj (Finset.mem_insert_of_mem e), h⟩

end Krishna.BiddingRings
