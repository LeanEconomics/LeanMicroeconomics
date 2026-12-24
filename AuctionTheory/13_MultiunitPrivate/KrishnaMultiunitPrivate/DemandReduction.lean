/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.DemandShading
import KrishnaMultiunitPrivate.EfficientAlmostSurely
import KrishnaMultiunitPrivate.FirstUnitBids

/-!
# Demand reduction in the uniform-price auction

Krishna, *Auction Theory*, §13.4 (pp. 191-194).

* `claim_13_demand_reduction`: bids `b ≤ x` with `b ≠ x` are the same as a demand function that is
  nowhere above, and somewhere below, the true demand function.
* `demand_reduction`: in every equilibrium of the uniform-price auction in which the first bid is
  the value of the first unit and no bid exceeds the marginal value, almost all types of every
  bidder shade their bids for all units after the first which they can win when `N - 1` rivals win
  one unit each: units `k ≥ max {2, K - N + 2}`. Values are independent across bidders, and bidders
  may be asymmetric.
* `proposition_13_4`, `proposition_13_4_two`: Proposition 13.4 for these units.
  The module `UnshadedBids` shows that the proposition can fail for the other units.
* `proposition_13_5`: every undominated equilibrium of the uniform-price auction with at least two
  units is inefficient with positive probability.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} {ω : ℝ}

/-- **p. 192** (Krishna): a bid vector `b` satisfies `b ≤ x` and `b ≠ x` if and only if the demand
function `d` belonging to `b` is never above the true demand function `δ`, and `d(p) < δ(p)` for
some price `p`: demand is reduced. -/
theorem claim_13_demand_reduction {b x : Fin K → ℝ} (hb : Antitone b) (hx : Antitone x) :
    ((∀ k, b k ≤ x k) ∧ b ≠ x) ↔
      (∀ p, demand b p ≤ demand x p) ∧ ∃ p, demand b p < demand x p := by
  have h1 : (∀ k, b k ≤ x k) ↔ ∀ p, demand b p ≤ demand x p := by
    constructor
    · intro h p
      exact Finset.card_le_card fun k hk =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2.trans (h k)⟩
    · intro h k
      exact (lt_demand_iff hx k _).1 (((lt_demand_iff hb k _).2 le_rfl).trans_le (h _))
  rw [← h1]
  refine and_congr_right fun hle => ?_
  constructor
  · intro hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    refine ⟨x k, ?_⟩
    have h2 : demand b (x k) ≤ k := not_lt.1 fun h =>
      absurd ((lt_demand_iff hb k _).1 h) (not_le.2 (lt_of_le_of_ne (hle k) hk))
    exact h2.trans_lt ((lt_demand_iff hx k _).2 le_rfl)
  · rintro ⟨p, hp⟩ rfl
    exact lt_irrefl _ hp

/-! ### Rivals with one high value -/

variable {μ : ι → Measure (valueSet ω K)} [∀ i, IsProbabilityMeasure (μ i)]

/-- An open set of value vectors that contains an element of `X` has positive probability. -/
theorem pos_of_isOpen {ν : Measure (valueSet ω K)} (hν : IsValueLaw ω K (ν.map (↑)))
    {U : Set (Fin K → ℝ)} (hU : IsOpen U) (hne : (U ∩ valueSet ω K).Nonempty) :
    0 < ν {t | t.1 ∈ U} := by
  have h := hν.pos U hU hne
  rwa [Measure.map_apply measurable_subtype_coe hU.measurableSet] at h

/-- With positive probability the bidders in `J` have a first value above `v` and all other values
below `v`, and the others have only values below `v`. -/
theorem pos_one_high (hK : 0 < K) (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) {v : ℝ} (hv : 0 < v)
    (hvω : v < ω) (J : Finset ι) :
    0 < Measure.pi μ {x | ∀ j, (if j ∈ J then v < (x j).1 ⟨0, hK⟩ else (x j).1 ⟨0, hK⟩ < v) ∧
      ∀ l : Fin K, (l : ℕ) ≠ 0 → (x j).1 l < v} := by
  set U : ι → Set (Fin K → ℝ) := fun j =>
    {z | (if j ∈ J then v < z ⟨0, hK⟩ else z ⟨0, hK⟩ < v) ∧ ∀ l : Fin K, (l : ℕ) ≠ 0 → z l < v}
    with hU
  have hset : {x : ∀ _ : ι, valueSet ω K | ∀ j,
      (if j ∈ J then v < (x j).1 ⟨0, hK⟩ else (x j).1 ⟨0, hK⟩ < v) ∧
      ∀ l : Fin K, (l : ℕ) ≠ 0 → (x j).1 l < v} = Set.univ.pi fun j => {t | t.1 ∈ U j} := by
    ext x
    simp [hU]
  rw [hset, Measure.pi_pi]
  refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (pos_of_isOpen (hμ j) ?_ ?_).ne')
  · have h1 : IsOpen {z : Fin K → ℝ | if j ∈ J then v < z ⟨0, hK⟩ else z ⟨0, hK⟩ < v} := by
      split_ifs
      · exact isOpen_lt continuous_const (continuous_apply _)
      · exact isOpen_lt (continuous_apply _) continuous_const
    have h2 : IsOpen {z : Fin K → ℝ | ∀ l : Fin K, (l : ℕ) ≠ 0 → z l < v} := by
      have : {z : Fin K → ℝ | ∀ l : Fin K, (l : ℕ) ≠ 0 → z l < v} =
          ⋂ l : Fin K, {z | (l : ℕ) ≠ 0 → z l < v} := by ext z; simp
      rw [this]
      refine isOpen_iInter_of_finite fun l => ?_
      by_cases hl : (l : ℕ) = 0
      · simp [hl]
      · simpa [hl] using isOpen_lt (continuous_apply l) (continuous_const (y := v))
    exact h1.inter h2
  · set s : ℝ := if j ∈ J then (v + ω) / 2 else v / 2 with hs
    have hs0 : v / 2 ≤ s ∧ s ≤ ω := by
      rw [hs]; split_ifs <;> constructor <;> linarith
    refine ⟨fun l => if (l : ℕ) = 0 then s else v / 2, ⟨?_, fun l hl => ?_⟩, fun l m hlm => ?_,
      fun l => ?_⟩
    · simp only [↓reduceIte, hs]
      split_ifs <;> linarith
    · simp only [hl, ↓reduceIte]
      linarith
    · have : (l : ℕ) ≤ m := hlm
      dsimp only
      split_ifs
      · exact le_rfl
      · omega
      · exact hs0.1
      · exact le_rfl
    · dsimp only
      split_ifs <;> constructor <;> linarith [hs0.1, hs0.2]

variable [Nontrivial ι]

/-- The core of Propositions 13.4 and 13.5: suppose the rivals almost surely bid their values for
the first unit and at most their values for the others, and consider a type `t` who bids at most his
values. If his bid for unit `k` is his value `t_k ∈ (0, ω)`, where `k ≥ max {2, K - N + 2}` in the
book's numbering, and almost surely no rival bid is equal to `t_k`, his bids are not optimal. -/
theorem truthful_not_optimal (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i)) {i : ι} {t : valueSet ω K}
    (hopt : ∀ a, ((uniformPrice ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).interim β i t a ≤ ((uniformPrice ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).interim β i t (β i t))
    (hle : ∀ l, (β i t).1 l ≤ t.1 l)
    (hr : ∀ᵐ x ∂(Measure.pi μ), ∀ j, j ≠ i → (∀ l : Fin K, (l : ℕ) = 0 → (β j (x j)).1 l =
      (x j).1 l) ∧ ∀ l, (β j (x j)).1 l ≤ (x j).1 l)
    {k : Fin K} (hk : (k : ℕ) ≠ 0) (hkN : K < k + Fintype.card ι) (hk0 : 0 < t.1 k)
    (hkω : t.1 k < ω)
    (hatom : ∀ᵐ x ∂(Measure.pi μ), ∀ j, j ≠ i → ∀ l, (β j (x j)).1 l ≠ t.1 k) :
    (β i t).1 k ≠ t.1 k := by
  intro htruth
  have hK := Fin.pos k
  have hkK := k.2
  have h1 := shading_profitable μ (fun _ => measurable_valueBid) hβ (i := i) (t := t) hopt hle
    (C := ω) (by
      filter_upwards [hr] with x hx j hj l
      exact ((hx j hj).2 l).trans ((x j).2.2 l).2) hk htruth hk0 hatom
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i) (n := K - k) (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
  refine (pos_one_high hK hμ hk0 hkω J).ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [h1, hr] with x hx hxr hxJ
  refine hx ?_
  rw [← hJc]
  symm
  refine Finset.card_bij (fun j _ => (j, ⟨0, hK⟩)) (fun j hj => ?_)
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).1) fun c hc => ?_
  · have hji := Finset.ne_of_mem_erase (hJ hj)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hji, ?_⟩
    have h2 := (hxJ j).1
    simp only [hj, ↓reduceIte] at h2
    change t.1 k < (β j (x j)).1 ⟨0, hK⟩
    rw [(hxr j hji).1 _ rfl]
    exact h2
  · obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hc
    have h4 : t.1 k < (x c.1).1 c.2 := h3.trans_le ((hxr _ h2).2 _)
    have h5 : c.2 = ⟨0, hK⟩ := by
      by_contra h
      exact absurd ((hxJ c.1).2 c.2 fun h' => h (Fin.ext h')) (not_lt.2 h4.le)
    refine ⟨c.1, ?_, Prod.ext rfl h5.symm⟩
    by_contra h6
    have h7 := (hxJ c.1).1
    simp only [h6, ↓reduceIte] at h7
    rw [h5] at h4
    exact absurd h7 (not_lt.2 h4.le)

/-! ### Proposition 13.4 -/

omit [Nontrivial ι] in
/-- In an undominated equilibrium all types submit undominated bid vectors. -/
theorem undominated_bids {A : MultiunitFormat ι K} {β : ι → valueSet ω K → BidVec K}
    (heq : (A.privateGame (SignalStructure.indep μ) fun _ => valueBid).IsUndominatedEq β) (i : ι)
    (t : valueSet ω K) : BidUndominated A i (valueBid t).1 (β i t) := by
  have : Nonempty (valueSet ω K) := nonempty_of_isProbabilityMeasure (μ i)
  exact (isUndominated_iff_bids A (SignalStructure.indep μ) (fun _ => valueBid) i (β i)).1
    (heq.2 i) t

/-- **Demand reduction** (Krishna, pp. 192-194). Consider any equilibrium of the uniform-price
auction, symmetric or not, in which the bid for the first unit is always the value of this unit and
no bid exceeds the marginal value; by the results on dominated bids this is what "undominated"
means on p. 194. Then, for almost all types of every bidder, the bid for unit `k` is less than its
value if `k ≥ 2` and `k ≥ K - N + 2`. (In the formal statement units are numbered from `0`.) Bids
may have atoms. -/
theorem demand_reduction (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i))
    (heq : ((uniformPrice ι K).privateGame (SignalStructure.indep μ) fun _ => valueBid).IsBNE β)
    (hfirst : ∀ i t, ∀ k : Fin K, (k : ℕ) = 0 → (β i t).1 k = t.1 k)
    (hle : ∀ i t k, (β i t).1 k ≤ t.1 k) (i : ι) :
    ∀ᵐ t ∂(μ i), ∀ k : Fin K, (k : ℕ) ≠ 0 → K < k + Fintype.card ι → (β i t).1 k < t.1 k := by
  -- the atoms of the rival bids
  set D : Set ℝ := ⋃ j, ⋃ l, {d | 0 < μ j {s | (β j s).1 l = d}} with hD
  have hDc : D.Countable := Set.countable_iUnion fun j => Set.countable_iUnion fun l =>
    Measure.countable_meas_level_set_pos
      ((measurable_pi_apply l).comp (measurable_subtype_coe.comp (hβ j)))
  have h1 := ae_of_ae_map measurable_subtype_coe.aemeasurable ((hμ i).ae_notMem hDc)
  have h2 := ae_of_ae_map measurable_subtype_coe.aemeasurable (hμ i).ae_mem_Ioo
  filter_upwards [h1, h2] with t ht1 ht2 k hk hkN
  refine lt_of_le_of_ne (hle i t k) (truthful_not_optimal hμ hβ (fun a => heq i t a) (hle i t)
    (Filter.Eventually.of_forall fun x j _ => ⟨hfirst j (x j), hle j (x j)⟩) hk hkN (ht2.2 k).1
    (ht2.2 k).2 ?_)
  refine ae_all_iff.2 fun j => ?_
  have h3 : ∀ᵐ s ∂(μ j), ∀ l, (β j s).1 l ≠ t.1 k := ae_all_iff.2 fun l => by
    by_contra h
    have h0 : 0 < μ j {s | (β j s).1 l = t.1 k} := pos_iff_ne_zero.2 fun h0 =>
      h (measure_eq_zero_iff_ae_notMem.1 h0)
    exact ht1 k (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨l, h0⟩⟩)
  filter_upwards [(measurePreserving_eval μ j).quasiMeasurePreserving.ae h3] with x hx _
  exact hx

/-- **Proposition 13.4** (Krishna, p. 194), with the provisos it needs: in every undominated
equilibrium of the uniform-price auction the bid for the first unit is equal to its value, no bid
exceeds the marginal value, and for almost all types the bid for unit `k` is less than its value
if `k ≥ max {2, K - N + 2}`; if there are at least as many bidders as units these are all units
after the first. (In the formal statement units are numbered from `0`.)

`hover` excludes bids above the value of their unit that are equal to a bid below the value of
its unit; see the module `BidDominanceTies`. -/
theorem proposition_13_4 (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i))
    (heq : ((uniformPrice ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).IsUndominatedEq β)
    (hover : ∀ i t, ∀ l j : Fin K, (β i t).1 l = (β i t).1 j → t.1 l < (β i t).1 l →
      t.1 j ≤ (β i t).1 j) (i : ι) :
    (∀ t, (∀ k : Fin K, (k : ℕ) = 0 → (β i t).1 k = t.1 k) ∧ ∀ k, (β i t).1 k ≤ t.1 k) ∧
      ∀ᵐ t ∂(μ i), ∀ k : Fin K, (k : ℕ) ≠ 0 → K < k + Fintype.card ι →
        (β i t).1 k < t.1 k := by
  have h1 := fun i t => (claim_13_undominated_iff i (valueBid t) (β i t) (hover i t)).1
    (undominated_bids heq i t)
  exact ⟨h1 i, demand_reduction hμ hβ heq.1 (fun i t => (h1 i t).1) (fun i t => (h1 i t).2) i⟩

/-- **Proposition 13.4** (Krishna, p. 194) for two units: no proviso is needed. In every undominated
equilibrium the bid for the first unit is its value, and for almost all types the bid for the
second unit is less than its value. -/
theorem proposition_13_4_two {μ : ι → Measure (valueSet ω 2)} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, IsValueLaw ω 2 ((μ i).map (↑)))
    {β : ι → valueSet ω 2 → BidVec 2} (hβ : ∀ i, Measurable (β i))
    (heq : ((uniformPrice ι 2).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).IsUndominatedEq β) (i : ι) :
    (∀ t, (β i t).1 0 = t.1 0) ∧ ∀ᵐ t ∂(μ i), (β i t).1 1 < t.1 1 := by
  have h1 := fun i t => (claim_13_undominated_two i (valueBid t) (β i t)).1
    (undominated_bids heq i t)
  refine ⟨fun t => (h1 i t).1, ?_⟩
  have h2 := demand_reduction hμ hβ heq.1 (fun i t k hk => ?_)
    (fun i t => Fin.forall_fin_two.2 ⟨(h1 i t).1.le, (h1 i t).2⟩) i
  · filter_upwards [h2] with t ht
    have := Fintype.one_lt_card (α := ι)
    exact ht 1 (by decide) (by change 2 < 1 + _; omega)
  · obtain rfl : k = 0 := Fin.ext hk
    exact (h1 i t).1

/-! ### Proposition 13.5 -/

/-- An undominated first bid is at most the value of the first unit and at least the value of the
last one. No proviso about ties is needed. -/
theorem undominated_first {i : ι} {x : Fin K → ℝ} {b : BidVec K} {hx : Antitone x ∧ ∀ k, 0 ≤ x k}
    (h : BidUndominated (uniformPrice ι K) i (⟨x, hx⟩ : BidVec K).1 b) {f : Fin K}
    (hf : (f : ℕ) = 0) : b.1 f ≤ x f ∧ ∀ e, (∀ l, l ≤ e) → x e ≤ b.1 f := by
  have hfl : ∀ l : Fin K, f ≤ l := fun l => Fin.mk_le_of_le_val (by omega)
  constructor
  · refine not_lt.1 fun hlt => ?_
    obtain ⟨b', hb', -⟩ := claim_13_overbid i ⟨x, hx⟩ b (l := f) hlt fun j _ =>
      (hx.1 (hfl j)).trans hlt.le
    exact h ⟨b', hb'⟩
  · intro e hel
    refine not_lt.1 fun hlt => ?_
    refine h ⟨_, claim_13_first_unit i ⟨x, hx⟩ b (k₀ := f) hf
      (hlt.trans_le (hx.1 (hfl e))) fun l j _ _ hl => ?_⟩
    have h1 : b.1 l ≤ b.1 f := b.2.1 (hfl l)
    have h2 : x e ≤ x l := hx.1 (hel l)
    have h3 : x l < b.1 l := hl
    linarith

/-- Proposition 13.3 for strategies on the set `X` of value vectors: if the allocation is efficient
almost surely, the bids are given by one increasing function of the marginal values. -/
theorem efficient_bids (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K}
    (h : ∀ᵐ x ∂(Measure.pi μ), ∀ S, IsWinning (fun j => (β j (x j)).1) S →
      IsEfficientAlloc (fun j => (x j).1) (units S)) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Set.Ioo 0 ω) ∧
      ∀ i, ∀ᵐ t ∂(μ i), ∀ k, (β i t).1 k = φ (t.1 k) := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  obtain ⟨z⟩ : Nonempty (valueSet ω K) := nonempty_of_isProbabilityMeasure (μ i₀)
  have hms : MeasurableSet (valueSet ω K) := by
    have h1 : valueSet ω K = {x | Antitone x} ∩ ⋂ k, {x | 0 ≤ x k ∧ x k ≤ ω} := by
      ext x; simp [valueSet]
    rw [h1]
    refine (measurableSet_antitone_vec K).inter (MeasurableSet.iInter fun k => ?_)
    exact (measurableSet_le measurable_const (measurable_pi_apply k)).inter
      (measurableSet_le (measurable_pi_apply k) measurable_const)
  set r : (Fin K → ℝ) → valueSet ω K := fun x => if h : x ∈ valueSet ω K then ⟨x, h⟩ else z with hr
  have hrm : Measurable r := Measurable.dite (f := fun x : valueSet ω K => x)
    (g := fun _ => z) measurable_id measurable_const hms
  have hrx : ∀ t : valueSet ω K, r t.1 = t := fun t => by simp [hr]
  have hprob : ∀ i, IsProbabilityMeasure ((μ i).map ((↑) : valueSet ω K → Fin K → ℝ)) :=
    fun i => (hμ i).prob
  have hback : ∀ i, MeasurePreserving r ((μ i).map (↑)) (μ i) := fun i => ⟨hrm, by
    rw [Measure.map_map hrm measurable_subtype_coe]
    have : r ∘ ((↑) : valueSet ω K → Fin K → ℝ) = id := funext hrx
    rw [this, Measure.map_id]⟩
  have hpi := measurePreserving_pi _ _ hback
  have h1 : ∀ᵐ w ∂(Measure.pi fun i => (μ i).map ((↑) : valueSet ω K → Fin K → ℝ)),
      EfficientAt (fun i y => (β i (r y)).1) w := by
    have h2 : ∀ᵐ w ∂(Measure.pi fun i => (μ i).map ((↑) : valueSet ω K → Fin K → ℝ)),
        ∀ i, w i ∈ valueSet ω K := ae_all_iff.2 fun i =>
      (measurePreserving_eval _ i).quasiMeasurePreserving.ae (hμ i).mem
    filter_upwards [hpi.quasiMeasurePreserving.ae h, h2] with w hw hw2 S hS
    have h3 := hw S hS
    have h4 : (fun j => (r (w j)).1) = w := funext fun j => by simp [hr, hw2 j]
    rwa [h4] at h3
  obtain ⟨φ, hφ, h2⟩ := (proposition_13_3 hμ (fun i x _ => (β i (r x)).2.1)).1 h1
  refine ⟨φ, hφ, fun i => ?_⟩
  filter_upwards [ae_of_ae_map measurable_subtype_coe.aemeasurable (h2 i)] with t ht k
  have := ht k
  rwa [hrx] at this

/-- **Proposition 13.5** (Krishna, p. 194): every undominated equilibrium of the uniform-price
auction is inefficient: with positive probability there is a way of breaking the ties that leads to
an inefficient allocation. There are at least two units and two bidders, values are independent
across bidders and have full support; bidders may be asymmetric, and equilibria need not be
symmetric. -/
theorem proposition_13_5 (hK : 2 ≤ K) (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i))
    (heq : ((uniformPrice ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).IsUndominatedEq β) :
    ¬ ∀ᵐ x ∂(Measure.pi μ), ∀ S, IsWinning (fun j => (β j (x j)).1) S →
      IsEfficientAlloc (fun j => (x j).1) (units S) := by
  intro h
  have hund := undominated_bids heq
  obtain ⟨φ, hmono, hφ⟩ := efficient_bids hμ h
  set f : Fin K := ⟨0, by omega⟩ with hf
  set e : Fin K := ⟨K - 1, by omega⟩ with he
  have hel : ∀ l : Fin K, l ≤ e := fun l => by
    have := l.2
    exact Fin.mk_le_mk.2 (by omega)
  -- the first bid is between the lowest and the highest value
  have hup : ∀ i t, (β i t).1 f ≤ t.1 f := fun i t => (undominated_first (hund i t) rfl).1
  have hlow : ∀ i t, t.1 e ≤ (β i t).1 f := fun i t => (undominated_first (hund i t) rfl).2 e hel
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  -- hence everybody bids truthfully
  have hid : ∀ s ∈ Set.Ioo 0 ω, φ s = s := by
    have hbet : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ ω → ∃ z ∈ Set.Ioo a b, a < φ z ∧ φ z < b := by
      intro a b ha hab hb
      have h1 := (hμ i).pos_between ha hab hb
      rw [Measure.map_apply measurable_subtype_coe (isOpen_between a b).measurableSet] at h1
      obtain ⟨t, ht1, ht2⟩ : ∃ t : valueSet ω K, (∀ k, t.1 k ∈ Set.Ioo a b) ∧
          ∀ k, (β i t).1 k = φ (t.1 k) := by
        by_contra h'
        push Not at h'
        refine h1.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
        filter_upwards [hφ i] with t ht htab
        obtain ⟨k, hk⟩ := h' t htab
        exact hk (ht k)
      have h2 := hup i t
      have h3 := hlow i t
      rw [ht2] at h2 h3
      exact ⟨t.1 f, ht1 f, (ht1 e).1.trans_le h3, h2.trans_lt (ht1 f).2⟩
    intro s hs
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => ?_)
      (le_of_forall_lt_imp_le_of_dense fun a ha => ?_)
    · rcases lt_or_ge ω b with hbω | hbω
      · obtain ⟨z, hz, -, h2⟩ := hbet hs.1.le hs.2 le_rfl
        exact ((hmono hs ⟨hs.1.trans hz.1, hz.2⟩ hz.1).trans h2).le.trans hbω.le
      · obtain ⟨z, hz, -, h2⟩ := hbet hs.1.le hb hbω
        exact ((hmono hs ⟨hs.1.trans hz.1, hz.2.trans_le hbω⟩ hz.1).trans h2).le
    · rcases lt_or_ge a 0 with ha0 | ha0
      · obtain ⟨z, hz, h1, -⟩ := hbet le_rfl hs.1 hs.2.le
        exact ha0.le.trans (h1.trans (hmono ⟨hz.1, hz.2.trans hs.2⟩ hs hz.2)).le
      · obtain ⟨z, hz, h1, -⟩ := hbet ha0 ha hs.2.le
        exact (h1.trans (hmono ⟨ha0.trans_lt hz.1, hz.2.trans hs.2⟩ hs hz.2)).le
  have htr : ∀ i, ∀ᵐ t ∂(μ i), (∀ k, t.1 k ∈ Set.Ioo 0 ω) ∧ ∀ k, (β i t).1 k = t.1 k := fun i => by
    filter_upwards [hφ i, ae_of_ae_map measurable_subtype_coe.aemeasurable (hμ i).ae_mem_Ioo]
      with t h1 h2
    exact ⟨h2.2, fun k => (h1 k).trans (hid _ (h2.2 k))⟩
  -- but then it pays to shade the bid for the last unit
  obtain ⟨t, ht1, ht2⟩ : ∃ t : valueSet ω K, (∀ k, t.1 k ∈ Set.Ioo 0 ω) ∧
      ∀ k, (β i t).1 k = t.1 k := (htr i).exists
  have hall : ∀ᵐ x ∂(Measure.pi μ), ∀ j, ∀ k, (β j (x j)).1 k = (x j).1 k := ae_all_iff.2 fun j =>
    (measurePreserving_eval μ j).quasiMeasurePreserving.ae ((htr j).mono fun _ h => h.2)
  have hne : ∀ᵐ x ∂(Measure.pi μ), ∀ j, ∀ k, (x j).1 k ≠ t.1 e := ae_all_iff.2 fun j =>
    (measurePreserving_eval μ j).quasiMeasurePreserving.ae
      ((ae_of_ae_map measurable_subtype_coe.aemeasurable ((hμ j).ae_notMem
        (Set.countable_singleton (t.1 e)))).mono fun _ h => h)
  have hN := Fintype.one_lt_card (α := ι)
  refine truthful_not_optimal hμ hβ (fun a => heq.1 i t a) (fun l => (ht2 l).le) ?_ (k := e)
    (by change K - 1 ≠ 0; omega) (by change K < K - 1 + _; omega) (ht1 e).1 (ht1 e).2 ?_ (ht2 e)
  · filter_upwards [hall] with x hx j _
    exact ⟨fun l _ => hx j l, fun l => (hx j l).le⟩
  · filter_upwards [hall, hne] with x hx hx' j _ l
    rw [hx]
    exact hx' j l

end Krishna.MultiunitPrivate
