/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEquilibriumExistence.HellySelection
import KrishnaEquilibriumExistence.LimitPayoffs

/-!
# Limits of equilibria with discrete bids are equilibria

Krishna, *Auction Theory*, Appendix G, p. 303 ("Taking limits"), with complete proofs of the steps
that the book only describes.

* `claim_G_i`: every sequence of equilibria with discrete bids whose increments shrink to zero has a
  subsequence that converges at every value to nondecreasing strategies.
* `claim_G_j`: the convergence is uniform outside of sets of arbitrarily small probability.
* `claim_G_k`: if the limiting strategies are strictly increasing, they are an equilibrium of the
  auction in which all bids are allowed.
* `IsGridLimit.no_atoms`: with at least two bidders no bid is made with positive probability under
  the limiting strategies, so that they are strictly increasing (`claim_G_l`).
* `claim_G_m`: the limiting strategies are an equilibrium, against all bids.

The proof of `no_atoms`. Two bidders cannot both make the bid `b` with positive probability, because
each of them would win such ties for sure in the limit. If only bidder `j` does, then no other
bidder makes a bid slightly below `b`, because he would do better with the bid `b`. But then bidder
`j` could lower his bid without reducing his chance of winning.
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.Extensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {β : ι → ℝ → ℝ} {w : ι → ℝ} {ω : ℝ} {T : ℕ → ℕ}
  {βn : ℕ → ι → ℝ → ℝ}

/-! ### Convergence -/

/-- **p. 303** (Krishna): a sequence `β*(T)` of equilibria with discrete bids has a subsequence that
converges to a vector of strategies `β*`. The convergence is at every value. By
`IsGridLimit.monotoneOn` the strategies in `β*` are nondecreasing. -/
theorem claim_G_i (hμ : ∀ i, IsValueLaw (μ i) (w i)) (hle : ∀ i, w i ≤ ω)
    (hmeas : ∀ n j, AEMeasurable (βn n j) (μ j))
    (heq : ∀ n, IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω (T n))
      (βn n)) (hT : Tendsto T atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ β : ι → ℝ → ℝ,
      IsGridLimit μ w ω (T ∘ φ) (fun n => βn (φ n)) β := by
  have hw : ∀ i, 0 < w i := fun i => (hμ i).width_pos
  have hω : ∀ i : ι, 0 ≤ ω := fun i => (hw i).le.trans (hle i)
  obtain ⟨φ, hφ, β, hβ⟩ := helly_selection (M := ω) (fun i => (hw i).le) (f := βn)
    (fun n i => proposition_G_1_nondecreasing hμ (hω i) (hmeas n) (heq n) i)
    fun n i x hx => by
      obtain ⟨h1, h2⟩ := discreteEq_bounds hμ (hω i) (hmeas n) (heq n) hx
      exact ⟨h1, h2.trans (hx.2.trans (hle i))⟩
  exact ⟨φ, hφ, β, hμ, hle, fun n => hmeas _, fun n => heq _, hT.comp hφ.tendsto_atTop,
    fun i => (hβ i).2⟩

/-- **p. 303** (Krishna): the convergence to `β*` is uniform almost everywhere, in the sense that it
is uniform outside of a set of arbitrarily small probability. -/
theorem claim_G_j (h : IsGridLimit μ w ω T βn β) (i : ι) {ε : ENNReal} (hε : 0 < ε) :
    ∃ t, MeasurableSet t ∧ μ i t ≤ ε ∧
      TendstoUniformlyOn (fun n => βn n i) (β i) atTop (Set.Icc 0 (w i) \ t) :=
  uniform_off_small (fun n => proposition_G_1_nondecreasing h.law (h.omega_pos i).le (h.meas n)
    (h.eq n) i) (h.monotoneOn i) (h.lim i) hε

/-! ### Without ties the limit is an equilibrium -/

namespace IsGridLimit

variable (h : IsGridLimit μ w ω T βn β)

include h

/-- If no rival makes any bid with positive probability, the probability of winning is the
probability that all others bid at most `b`. -/
theorem winChance_eq_capLe {i : ι} {b : ℝ} (hb : 0 ≤ b)
    (h0 : ∀ j, j ≠ i → μ j {x | β j x = b} = 0) : winChance 0 μ β i b = capLe μ β i b := by
  rw [winChance_eq_prod h.aemeasurable hb h0, capLe_eq_prod]
  refine Finset.prod_congr rfl fun j hj => measureReal_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h0 j (Finset.ne_of_mem_erase hj))] with x hx
  exact propext ⟨fun h1 => le_of_lt h1, fun h1 => lt_of_le_of_ne h1 hx⟩

/-- If ties have probability zero, the limiting strategies are an equilibrium of the auction with
unrestricted bids. -/
theorem isAsymmetricEq_of_no_atoms (h0 : ∀ i j, j ≠ i → ∀ b, μ j {x | β j x = b} = 0) :
    IsAsymmetricEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) β := by
  rw [isAsymmetricEq_iff (firstPrice_isMeasurable 0) h.aemeasurable]
  intro i x hx b
  obtain ⟨h1, h2⟩ := h.bounds hx
  rw [firstPrice_interimPayoff, firstPrice_interimPayoff,
    h.winChance_eq_capLe h1 fun j hj => h0 i j hj _]
  rcases lt_or_ge b 0 with hb | hb
  · rw [winChance_of_lt_reserve _ _ _ hb, zero_mul]
    exact mul_nonneg (capLe_nonneg _ _) (sub_nonneg.2 h2)
  · rw [h.winChance_eq_capLe hb fun j hj => h0 i j hj _]
    exact h.optimal hx hb

/-! ### There are no ties -/

/-- Two bidders do not make the same bid with positive probability, if it can win. -/
theorem no_common_atom {i j : ι} (hij : j ≠ i) {b : ℝ} (hb : 0 ≤ b)
    (hall : ∀ k, μ k {x | β k x ≤ b} ≠ 0) (hi : μ i {x | β i x = b} ≠ 0) :
    μ j {x | β j x = b} = 0 := by
  by_contra hj
  have : Nonempty ι := ⟨i⟩
  have h1 : Measure.pi μ (Set.univ.pi fun k =>
      if k = i ∨ k = j then {x | β k x = b} else {x | β k x ≤ b}) ≠ 0 := by
    rw [Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    by_cases hk : k = i ∨ k = j
    · rw [ite_eq_left hk]
      rcases hk with rfl | rfl
      · exact hi
      · exact hj
    · rw [ite_eq_right hk]
      exact hall k
  refine h1 (measure_mono_null (fun y hy => ?_) (ae_iff.1 h.unique_winner))
  have h2 : ∀ k, β k (y k) ≤ b := fun k => by
    have := hy k (Set.mem_univ k)
    by_cases hk : k = i ∨ k = j
    · simp only [hk, ite_true] at this
      exact le_of_eq this
    · simpa only [hk, ite_false, Set.mem_ofPred_eq] using this
  have h3 : ∀ k, k = i ∨ k = j → k ∈ winners 0 fun j => β j (y j) := fun k hk => by
    have := hy k (Set.mem_univ k)
    simp only [hk, ite_true] at this
    have h4 : β k (y k) = b := this
    exact mem_winners.2 ⟨h4 ▸ hb, fun l => h4 ▸ h2 l⟩
  have h5 : 1 < (winners 0 fun j => β j (y j)).card :=
    Finset.one_lt_card.2 ⟨i, h3 i (Or.inl rfl), j, h3 j (Or.inr rfl), hij.symm⟩
  exact h5.ne'

/-- If bidder `j` bids `b` with positive probability, then no other bidder makes a bid just below
`b`: he would rather bid `b` and win against the bids `b` of bidder `j`. -/
theorem gap_below {j k : ι} (hjk : j ≠ k) {b : ℝ} (hb : 0 < b)
    (hj : μ j {x | β j x = b} ≠ 0) :
    ∀ᶠ c in 𝓝[<] b, ∀ x ∈ Set.Ioc 0 (w k), ¬ (c < β k x ∧ β k x < b) := by
  classical
  -- the gain in the probability of winning
  set q := (Measure.pi μ).real {y | (∀ l, l ≠ k → β l (y l) ≤ b) ∧ β j (y j) = b} with hq
  have hq0 : 0 < q := by
    refine measureReal_nonneg.lt_of_ne fun h0 => ?_
    rw [eq_comm, measureReal_eq_zero_iff] at h0
    have h1 : Measure.pi μ (Set.univ.pi fun l =>
        if l = j then {x | β l x = b} else if l = k then Set.univ else {x | β l x ≤ b}) ≠ 0 := by
      rw [Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
      by_cases hl : l = j
      · subst hl; simpa using hj
      · by_cases hl' : l = k
        · rw [ite_eq_right hl, ite_eq_left hl']; simp
        · simp only [hl, hl', ite_false]
          intro h2
          have := capLe_pos_iff.1 (h.capLe_pos k hb) l hl'
          rw [measureReal_def, h2] at this
          simp at this
    refine h1 (measure_mono_null (fun y hy => ?_) h0)
    have h3 : β j (y j) = b := by simpa using hy j (Set.mem_univ j)
    refine ⟨fun l hl => ?_, h3⟩
    by_cases hlj : l = j
    · rw [hlj, h3]
    · have := hy l (Set.mem_univ l)
      simpa only [hlj, hl, ite_false, Set.mem_ofPred_eq] using this
  have hgain : ∀ a, a < b → capLe μ β k a + q ≤ capLe μ β k b := by
    intro a ha
    have hm : NullMeasurableSet {y : ι → ℝ | ∀ l, l ≠ k → β l (y l) ≤ a} (Measure.pi μ) :=
      nullMeasurableSet_others (I := Set.Iic a) measurableSet_Iic h.aemeasurable k
    have hd : Disjoint {y : ι → ℝ | (∀ l, l ≠ k → β l (y l) ≤ b) ∧ β j (y j) = b}
        {y : ι → ℝ | ∀ l, l ≠ k → β l (y l) ≤ a} :=
      Set.disjoint_left.2 fun y hy1 hy2 => by
        have := hy2 j hjk
        rw [hy1.2] at this
        exact absurd ha (not_lt.2 this)
    rw [capLe, capLe, add_comm, hq, ← measureReal_union₀ hm hd.aedisjoint]
    refine measureReal_mono fun y hy => ?_
    rcases hy with hy | hy
    · exact hy.1
    · exact fun l hl => (hy l hl).trans ha.le
  -- the profit of a bidder who bids more than `b / 2`
  set v := capLe μ β k (b / 4) * (b / 4) with hv
  have hv0 : 0 < v := mul_pos (h.capLe_pos k (by positivity)) (by positivity)
  have hlt : max (b / 2) (b - q * v / (1 + q)) < b :=
    max_lt (half_lt_self hb) (sub_lt_self _ (by positivity))
  filter_upwards [Ioo_mem_nhdsLT hlt] with c hc x hx hxb
  obtain ⟨h1, h2⟩ := hxb
  set a := β k x with ha
  have hx' : x ∈ Set.Icc 0 (w k) := ⟨hx.1.le, hx.2⟩
  have hax : a < x := (h.profit_pos hx).2
  have hab : b / 2 < a := (le_max_left _ _).trans_lt (hc.1.trans h1)
  have k1 := h.optimal hx' (b := b / 4) (by positivity)
  have k2 := h.optimal hx' hb.le
  have k3 := hgain a h2
  have k4 := capLe_le_one (μ := μ) (β := β) k a
  have k5 := capLe_nonneg (μ := μ) (β := β) k a
  rw [← ha] at k1 k2
  have k6 : v ≤ x - a := by
    have e1 : v ≤ capLe μ β k (b / 4) * (x - b / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (capLe_nonneg _ _)
    have e2 : capLe μ β k a * (x - a) ≤ 1 * (x - a) :=
      mul_le_mul_of_nonneg_right k4 (by linarith)
    linarith
  have k7 : b - a < q * v / (1 + q) := by
    have := (le_max_right (b / 2) (b - q * v / (1 + q))).trans_lt (hc.1.trans h1)
    linarith
  rw [lt_div_iff₀ (by positivity)] at k7
  have k8 : (capLe μ β k a + q) * (x - b) ≤ capLe μ β k a * (x - a) := by
    rcases le_or_gt 0 (x - b) with e | e
    · exact (mul_le_mul_of_nonneg_right k3 e).trans k2
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) e.le).trans
        (mul_nonneg k5 (by linarith))
  have k9 : capLe μ β k a * (b - a) ≤ 1 * (b - a) :=
    mul_le_mul_of_nonneg_right k4 (by linarith)
  have k10 : q * v ≤ q * (x - a) := mul_le_mul_of_nonneg_left k6 hq0.le
  linarith [mul_comm q (b - a)]

/-- **No bid is made with positive probability** under the limiting strategies, if there are at
least two bidders. -/
theorem no_atoms {j k : ι} (hkj : k ≠ j) (b : ℝ) : μ j {x | β j x = b} = 0 := by
  by_contra hj
  obtain ⟨x, hxb, hx⟩ := exists_mem_of_ae (h.law j).mem hj
  have hxb' : β j x = b := hxb
  obtain ⟨h1, h2⟩ := h.profit_pos hx
  have hb : 0 ≤ b := hxb' ▸ (h.bounds ⟨hx.1.le, hx.2⟩).1
  rw [hxb'] at h1 h2
  have hall : ∀ l, μ l {x | β l x ≤ b} ≠ 0 := fun l => by
    by_cases hl : l = j
    · subst hl
      exact fun h0 => hj (measure_mono_null (fun y (hy : β l y = b) => hy.le) h0)
    · intro h0
      have := capLe_pos_iff.1 h1 l hl
      rw [measureReal_def, h0] at this
      simp at this
  have hother : ∀ l, l ≠ j → μ l {x | β l x = b} = 0 := fun l hl =>
    h.no_common_atom hl hb hall hj
  rcases hb.eq_or_lt with hb0 | hb0
  · -- a bid of `0`: the others bid `0` with positive probability as well
    refine hall k (measure_mono_null (t := {x | β k x = b} ∪ (Set.Ioc 0 (w k))ᶜ) (fun y hy => ?_)
      (measure_union_null (hother k hkj) (ae_iff.1 (h.law k).mem)))
    by_cases hyI : y ∈ Set.Ioc 0 (w k)
    · refine Or.inl (le_antisymm hy ?_)
      rw [← hb0]
      exact (h.bounds ⟨hyI.1.le, hyI.2⟩).1
    · exact Or.inr hyI
  · have hgap : ∀ᶠ c in 𝓝[<] b, ∀ l, l ≠ j → ∀ x ∈ Set.Ioc 0 (w l),
        ¬ (c < β l x ∧ β l x < b) := by
      refine eventually_all.2 fun l => ?_
      by_cases hl : l = j
      · exact Eventually.of_forall fun c hn => absurd hl hn
      · exact (h.gap_below (Ne.symm hl) hb0 hj).mono fun c hc _ => hc
    obtain ⟨c, hc, hc0, hcb⟩ := (hgap.and (Ioo_mem_nhdsLT hb0)).exists
    have h3 : capLe μ β j b ≤ capLe μ β j c := by
      rw [capLe_eq_prod, capLe_eq_prod]
      refine le_of_eq (Finset.prod_congr rfl fun l hl => measureReal_congr ?_)
      have hl' := Finset.ne_of_mem_erase hl
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hother l hl'), (h.law l).mem] with y hy hyI
      refine propext ⟨fun (h4 : β l y ≤ b) => ?_, fun (h4 : β l y ≤ c) => h4.trans hcb.le⟩
      exact not_lt.1 fun h5 => hc l hl' y hyI ⟨h5, lt_of_le_of_ne h4 hy⟩
    have h4 := h.optimal (i := j) ⟨hx.1.le, hx.2⟩ hc0.le
    rw [hxb'] at h4
    have h5 : capLe μ β j b * (x - c) ≤ capLe μ β j b * (x - b) :=
      (mul_le_mul_of_nonneg_right h3 (by linarith)).trans h4
    have := le_of_mul_le_mul_left h5 h1
    linarith

end IsGridLimit

/-! ### The limit is an equilibrium -/

/-- **p. 303** (Krishna): if the limiting strategies are strictly increasing, it follows immediately
that they are an equilibrium of the auction with unrestricted bids, because ties occur with
probability zero. -/
theorem claim_G_k (h : IsGridLimit μ w ω T βn β)
    (hs : ∀ i, StrictMonoOn (β i) (Set.Icc 0 (w i))) :
    IsAsymmetricEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) β := by
  refine h.isAsymmetricEq_of_no_atoms fun i j _ b => ?_
  by_cases hex : ∃ x ∈ Set.Icc 0 (w j), β j x = b
  · obtain ⟨x, hx, hxb⟩ := hex
    refine measure_mono_null (t := {x} ∪ (Set.Ioc 0 (w j))ᶜ) (fun y hy => ?_)
      (measure_union_null ((h.law j).atomless x) (ae_iff.1 (h.law j).mem))
    by_cases hyI : y ∈ Set.Ioc 0 (w j)
    · exact Or.inl ((hs j).injOn ⟨hyI.1.le, hyI.2⟩ hx (hxb ▸ hy))
    · exact Or.inr hyI
  · refine measure_mono_null (t := (Set.Ioc 0 (w j))ᶜ) (fun y hy hyI => ?_)
      (ae_iff.1 (h.law j).mem)
    exact hex ⟨y, ⟨hyI.1.le, hyI.2⟩, hy⟩

/-- **p. 303** (Krishna): the limiting strategies are indeed strictly increasing, if there are at
least two bidders and every interval of values in `[0, ω_i]` has positive probability. -/
theorem claim_G_l [Nontrivial ι] (h : IsGridLimit μ w ω T βn β) (i : ι)
    (hpos : ∀ a b, 0 ≤ a → a < b → b ≤ w i → μ i (Set.Ioo a b) ≠ 0) :
    StrictMonoOn (β i) (Set.Icc 0 (w i)) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (h.monotoneOn i hx hy hxy.le) fun he => ?_
  obtain ⟨k, hk⟩ := exists_ne i
  refine hpos x y hx.1 hxy hy.2 (measure_mono_null (fun z hz => ?_) (h.no_atoms hk (β i x)))
  have hzI : z ∈ Set.Icc 0 (w i) := ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
  exact le_antisymm ((h.monotoneOn i hzI hy hz.2.le).trans he.ge)
    (h.monotoneOn i hx hzI hz.1.le)

/-- **p. 303** (Krishna): the limit `β*` of equilibria with discrete bids is an equilibrium of the
auction with unrestricted bids. At every value the bid `β_i*(x)` is optimal against every real
bid. -/
theorem claim_G_m (h : IsGridLimit μ w ω T βn β) :
    IsAsymmetricEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) β :=
  h.isAsymmetricEq_of_no_atoms fun _ _ hij b => h.no_atoms hij.symm b

end Krishna.EquilibriumExistence
