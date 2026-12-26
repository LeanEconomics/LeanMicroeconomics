/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.DistributionExamples
import KrishnaFoundations.OrderStatisticsJoint
import KrishnaMultiunitPrivate.VickreyAuction

/-!
# The model of multiunit demand

Krishna, *Auction Theory*, §13.1 (pp. 185-187).

* `valueSet ω K` is the set `X` of (13.1): decreasing vectors in `[0, ω]^K`.
* `IsValueLaw ω K μ`: `μ` is a possible distribution of a bidder's value vector: it is carried by
  `X`, has a density, and has full support on `X`. `isValueLaw_withDensity`: this holds for every
  density that is positive in the interior of `X`.
* `symmetricSignals μ`: the values of different bidders are independent draws from `μ`.
* `equation_13_2`: the true demand function.
* `limitedSet ω K L` and `padUnits`: the model of limited demand.
* `multiuseValue`: the multiuse model. `claim_13_multiuse`: the order statistics of the values in
  different uses are the marginal values if the units are used in the best way.
  `claim_13_multiuse_law`: with as many uses as units, the multiuse model has a density with full
  support; this gives concrete examples of value distributions, such as `uniformValueLaw`.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ω : ℝ} {K : ℕ}

/-! ### Value vectors -/

variable (ω K) in
/-- **Equation (13.1)** (Krishna, p. 185): the set `X` of value vectors: decreasing vectors with
components in `[0, ω]`. -/
def valueSet : Set (Fin K → ℝ) := {x | Antitone x ∧ ∀ k, 0 ≤ x k ∧ x k ≤ ω}

/-- **Equation (13.1)** (Krishna, p. 185), literally: `x ∈ [0, ω]^K` and `x_k ≥ x_{k+1}` for
all `k`. -/
theorem equation_13_1 (x : Fin K → ℝ) :
    x ∈ valueSet ω K ↔ (∀ k, x k ∈ Set.Icc 0 ω) ∧
      ∀ k (hk : k + 1 < K), x ⟨k + 1, hk⟩ ≤ x ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  refine ⟨fun h => ⟨h.2, fun k hk => h.1 (Fin.le_def.2 (Nat.le_succ k))⟩, fun h => ⟨?_, h.1⟩⟩
  rintro ⟨k, hk⟩ ⟨l, hl⟩ hkl
  have hkl' : k ≤ l := hkl
  clear hkl
  induction l, hkl' using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih => exact (h.2 l hl).trans (ih (Nat.lt_of_succ_lt hl))

/-- The bid vector `β(x) = x` for a value vector `x`. -/
def valueBid (x : valueSet ω K) : BidVec K := ⟨x.1, x.2.1, fun k => (x.2.2 k).1⟩

theorem measurable_valueBid : Measurable (valueBid : valueSet ω K → BidVec K) :=
  measurable_subtype_coe.subtype_mk

/-- **p. 185** (Krishna): marginal values are declining: the value of an additional unit is lower if
the bidder has more units. -/
theorem claim_13_declining {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) {k l : Fin K} (h : k ≤ l) :
    totalValue x (l + 1) - totalValue x l ≤ totalValue x (k + 1) - totalValue x k := by
  rw [totalValue_succ, totalValue_succ, add_sub_cancel_left, add_sub_cancel_left]
  exact hx.1 h

/-- **Equation (13.2)** (Krishna, p. 186): the true demand function `δ(p) = max {k : p ≤ x_k}`,
obtained by inverting the value vector. As in (12.1), the maximum is `0` if no value reaches
`p`. -/
theorem equation_13_2 {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) (p : ℝ) :
    IsGreatest {m : ℕ | m = 0 ∨ ∃ k : Fin K, (k : ℕ) + 1 = m ∧ p ≤ x k} (demand x p) :=
  equation_12_1 hx.1 p

/-- The true demand function is the demand of a buyer who can buy any number of units at the price
`p` and maximizes the value less the price paid. -/
theorem claim_13_true_demand {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) (p : ℝ) (n : ℕ)
    (hn : n ≤ K) : totalValue x n - n * p ≤ totalValue x (demand x p) - demand x p * p := by
  have h : ∀ m ≤ K, totalValue x m - m * p = totalValue (fun k => x k - p) m := fun m hm => by
    rw [← totalValue_sub_totalValue, totalValue_eq_sum_fin (fun _ => p) hm]
    simp
  rw [h n hn, h _ (demand_le x p)]
  exact totalValue_le_of_sign (fun k hk => sub_nonneg.2 ((lt_demand_iff hx.1 k p).1 hk))
    (fun k hk => sub_nonpos.2 (le_of_not_ge fun h' =>
      absurd ((lt_demand_iff hx.1 k p).2 h') (not_lt.2 hk))) n

/-! ### Distributions with full support -/

variable (ω K) in
/-- The interior of the set of value vectors: strictly decreasing vectors in `(0, ω)^K`. -/
def openValueSet : Set (Fin K → ℝ) := {x | StrictAnti x ∧ ∀ k, 0 < x k ∧ x k < ω}

theorem openValueSet_subset : openValueSet ω K ⊆ valueSet ω K := fun _ hx =>
  ⟨hx.1.antitone, fun k => ⟨(hx.2 k).1.le, (hx.2 k).2.le⟩⟩

theorem isOpen_openValueSet : IsOpen (openValueSet ω K) := by
  have h1 : openValueSet ω K = (⋂ k, ⋂ l, ⋂ (_ : k < l), {x : Fin K → ℝ | x l < x k}) ∩
      ⋂ k, {x : Fin K → ℝ | 0 < x k} ∩ {x | x k < ω} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨fun k l hkl => h.1 hkl, h.2⟩, fun h => ⟨fun k l hkl => h.1 k l hkl, h.2⟩⟩
  rw [h1]
  refine IsOpen.inter (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply l) (continuous_apply k))
    (isOpen_iInter_of_finite fun k => ?_)
  exact (isOpen_lt continuous_const (continuous_apply k)).inter
    (isOpen_lt (continuous_apply k) continuous_const)

/-- Every value vector can be approximated by vectors in the interior. -/
theorem openValueSet_dense (hω : 0 < ω) {x : Fin K → ℝ} (hx : x ∈ valueSet ω K)
    {U : Set (Fin K → ℝ)} (hU : IsOpen U) (hxU : x ∈ U) : (U ∩ openValueSet ω K).Nonempty := by
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  set z : Fin K → ℝ := fun k => ω * ((K - (k : ℕ) : ℝ) / (K + 1)) with hz
  have hz1 : ∀ k, 0 < z k ∧ z k < ω := fun k => by
    have hk : ((k : ℕ) : ℝ) < K := by exact_mod_cast k.2
    have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    refine ⟨mul_pos hω (div_pos (by linarith) hK1), ?_⟩
    have : (K - (k : ℕ) : ℝ) / (K + 1) < 1 := by rw [div_lt_one hK1]; linarith
    calc z k < ω * 1 := mul_lt_mul_of_pos_left this hω
      _ = ω := mul_one ω
  have hz2 : StrictAnti z := fun k l hkl => by
    have : ((k : ℕ) : ℝ) < (l : ℕ) := by exact_mod_cast hkl
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) hK1) hω
  have hc : Filter.Tendsto (fun t : ℝ => fun k => (1 - t) * x k + t * z k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have h1 : Continuous fun t : ℝ => fun k => (1 - t) * x k + t * z k := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  have h1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT one_pos
  obtain ⟨t, htU, ht0, ht1⟩ := ((hc.eventually (hU.mem_nhds hxU)).and h1).exists
  refine ⟨_, htU, fun k l hkl => ?_, fun k => ⟨?_, ?_⟩⟩
  · have h2 := mul_le_mul_of_nonneg_left (hx.1 hkl.le) (sub_nonneg.2 ht1.le)
    have h3 := mul_lt_mul_of_pos_left (hz2 hkl) ht0
    exact add_lt_add_of_le_of_lt h2 h3
  · have h2 := mul_nonneg (sub_nonneg.2 ht1.le) (hx.2 k).1
    have h3 := mul_pos ht0 (hz1 k).1
    exact add_pos_of_nonneg_of_pos h2 h3
  · have h2 := mul_le_mul_of_nonneg_left (hx.2 k).2 (sub_nonneg.2 ht1.le)
    have h3 := mul_lt_mul_of_pos_left (hz1 k).2 ht0
    linarith

variable (ω K) in
/-- **p. 185 and p. 189** (Krishna): a distribution of value vectors on `X` that has a density and
**full support** on `X`: every open set that meets `X` has positive probability. -/
structure IsValueLaw (μ : Measure (Fin K → ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  ac : μ ≪ volume
  mem : ∀ᵐ x ∂μ, x ∈ valueSet ω K
  pos : ∀ U : Set (Fin K → ℝ), IsOpen U → (U ∩ valueSet ω K).Nonempty → 0 < μ U

/-- A density that is positive in the interior of `X` and vanishes outside `X` has full support. -/
theorem isValueLaw_withDensity (hω : 0 < ω) {f : (Fin K → ℝ) → ℝ} (hf : AEMeasurable f volume)
    (hpos : ∀ x ∈ openValueSet ω K, 0 < f x) (hzero : ∀ᵐ x, x ∉ valueSet ω K → f x ≤ 0)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x))) :
    IsValueLaw ω K (volume.withDensity fun x => ENNReal.ofReal (f x)) where
  prob := hprob
  ac := withDensity_absolutelyContinuous _ _
  mem := by
    rw [ae_withDensity_iff' hf.ennreal_ofReal]
    filter_upwards [hzero] with x hx h
    by_contra h'
    exact h (ENNReal.ofReal_of_nonpos (hx h'))
  pos U hU hne := by
    obtain ⟨x, hxU, hx⟩ := hne
    have h1 := openValueSet_dense hω hx hU hxU
    have h2 : 0 < volume (U ∩ openValueSet ω K) :=
      (hU.inter isOpen_openValueSet).measure_pos volume h1
    refine pos_iff_ne_zero.2 fun h => h2.ne' ?_
    have h3 := measure_mono_null (Set.inter_subset_left (t := openValueSet ω K)) h
    rw [withDensity_apply_eq_zero' hf.ennreal_ofReal] at h3
    exact measure_mono_null
      (t := {y | ENNReal.ofReal (f y) ≠ 0} ∩ (U ∩ openValueSet ω K))
      (fun y hy => ⟨(ENNReal.ofReal_pos.2 (hpos y hy.2)).ne', hy⟩) h3

/-- **p. 185** (Krishna): the symmetric model: the value vectors of the bidders are independent
draws from one distribution `μ` on `X`. -/
noncomputable def symmetricSignals (ι : Type*) [Fintype ι] [DecidableEq ι]
    (μ : Measure (valueSet ω K))
    (hμ : IsProbabilityMeasure μ) : SignalStructure fun _ : ι => valueSet ω K :=
  SignalStructure.indep fun _ => μ

/-- Propositions 13.1 in the symmetric model of §13.1: in the Vickrey auction it is a weakly
dominant strategy to bid `β^V(x) = x`, and this is an ex post equilibrium. -/
theorem proposition_13_1_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (μ : Measure (valueSet ω K)) (hμ : IsProbabilityMeasure μ) :
    let G := (vickrey ι K).privateGame (symmetricSignals ι μ hμ) fun _ => valueBid
    G.IsDominantEq (fun _ => valueBid) ∧ G.IsExPost fun _ => valueBid :=
  ⟨proposition_13_1 _ _, proposition_13_1_exPost _ _ fun _ => measurable_valueBid⟩

/-! ### Limited demand -/

variable (ω K) in
/-- **p. 186** (Krishna), the limited demand model: `X(L)`, the value vectors with no value for more
than `L` units. -/
def limitedSet (L : ℕ) : Set (Fin K → ℝ) := {x ∈ valueSet ω K | ∀ k : Fin K, L ≤ k → x k = 0}

/-- The value vector `(x_1, …, x_L, 0, …, 0)`. -/
def padUnits (K : ℕ) {L : ℕ} (x : Fin L → ℝ) (k : Fin K) : ℝ :=
  if h : (k : ℕ) < L then x ⟨k, h⟩ else 0

/-- **p. 186** (Krishna): the vectors in `X(L)` are those of the form `(x_1, …, x_L, 0, …, 0)` with
a value vector `(x_1, …, x_L)` for `L` units. -/
theorem claim_13_limited (hω : 0 ≤ ω) {L : ℕ} (hL : L ≤ K) :
    Set.BijOn (padUnits K) (valueSet ω L) (limitedSet ω K L) := by
  refine ⟨fun x hx => ⟨⟨fun k l hkl => ?_, fun k => ?_⟩, fun k hk => ?_⟩, fun x _ y _ h => ?_,
    fun x hx => ⟨fun k => x (Fin.castLE hL k), ?_, ?_⟩⟩
  · have hkl' : (k : ℕ) ≤ l := hkl
    unfold padUnits
    split_ifs with h1 h2 h2
    · exact hx.1 (Fin.le_def.2 hkl')
    · omega
    · exact (hx.2 _).1
    · exact le_rfl
  · unfold padUnits
    split_ifs with h1
    · exact hx.2 _
    · exact ⟨le_rfl, hω⟩
  · simp [padUnits, not_lt.2 hk]
  · funext k
    have := congrFun h (Fin.castLE hL k)
    simpa [padUnits] using this
  · exact ⟨fun k l hkl => hx.1.1 (Fin.le_def.2 hkl), fun k => hx.1.2 _⟩
  · funext k
    unfold padUnits
    split_ifs with h
    · rfl
    · exact (hx.2 k (not_lt.1 h)).symm

/-- With single-unit demand (`L = 1`) any positive number of units is worth `x_1`. -/
theorem claim_13_single_unit {x : Fin K → ℝ} (hx : x ∈ limitedSet ω K 1) (hK : 0 < K) {n : ℕ}
    (hn : 0 < n) : totalValue x n = x ⟨0, hK⟩ := by
  rw [totalValue, Finset.sum_eq_single ⟨0, hK⟩]
  · simp [hn]
  · intro k _ hk
    have : 1 ≤ (k : ℕ) := Nat.one_le_iff_ne_zero.2 fun h => hk (Fin.ext h)
    rw [hx.2 k this, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### The multiuse model -/

/-- **p. 186** (Krishna), the multiuse model: the units have the values `z_1, …, z_L` in `L`
different uses. The marginal value of the `k`-th unit is the `k`-th highest of these. -/
noncomputable def multiuseValue (K : ℕ) {L : ℕ} (z : Fin L → ℝ) : Fin K → ℝ :=
  padUnits K (orderStats L z)

/-- **p. 186** (Krishna): in the multiuse model `x_1 + ⋯ + x_n` is the highest total value of `n`
units, over all ways to assign them to different uses. -/
theorem claim_13_multiuse {L : ℕ} (hL : L ≤ K) (z : Fin L → ℝ) (hz : ∀ u, 0 ≤ z u) (n : ℕ) :
    IsGreatest {w | ∃ T : Finset (Fin L), T.card ≤ n ∧ w = ∑ u ∈ T, z u}
      (totalValue (multiuseValue K z) n) := by
  obtain ⟨e, he⟩ := exists_antitone_equiv (Fintype.card_fin L) z
  set T := (Finset.univ.filter fun k : Fin L => (k : ℕ) < n).map e.toEmbedding with hT
  have hcard : T.card = min n L := by
    rw [hT, Finset.card_map, Fin.card_filter_val_lt]
    exact min_comm _ _
  have htop : IsTop z T := fun s hs t ht => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hs
    obtain ⟨l, rfl⟩ := e.surjective t
    have hl : ¬ (l : ℕ) < n := fun h => ht (Finset.mem_map.2
      ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, h⟩, rfl⟩)
    have hk' := (Finset.mem_filter.1 hk).2
    exact he (Fin.le_def.2 (by omega))
  have hsum : totalValue (multiuseValue K z) n = ∑ u ∈ T, z u := by
    rw [hT, Finset.sum_map, totalValue_eq_sum_filter]
    refine (Finset.sum_of_injOn (Fin.castLE hL) (Fin.castLE_injective hL).injOn (fun k hk => ?_)
      (fun k hk hk' => ?_) fun k _ => ?_).symm
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    · have hkL : ¬ (k : ℕ) < L := fun h => hk' ⟨⟨k, h⟩, by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.1 hk).2, rfl⟩
      simp [multiuseValue, padUnits, hkL]
    · have h1 : multiuseValue K z (Fin.castLE hL k) = orderStats L z k := by
        simp [multiuseValue, padUnits]
      rw [h1]
      exact (orderStat_eq_of_antitone e he k).symm
  rw [hsum]
  refine ⟨⟨T, hcard.trans_le (min_le_left _ _), rfl⟩, ?_⟩
  rintro w ⟨T', hT', rfl⟩
  refine htop.sum_le (Or.inr ⟨?_, hz⟩)
  rw [hcard]
  exact le_min hT' ((Finset.card_le_univ T').trans_eq (Fintype.card_fin L))

/-- **p. 186** (Krishna): if the values in `K` uses are independent draws from a distribution `D` on
`[0, ω]`, the vector of marginal values for `K` units has the density `K! f(x_1) ⋯ f(x_K)` on `X`,
and full support. -/
theorem claim_13_multiuse_law (D : ValueDist) (hω : 0 < ω) (hD : D.ω = ω) (K : ℕ) :
    IsValueLaw ω K ((Measure.pi fun _ : Fin K => D.law).map (multiuseValue K)) := by
  have hself : (multiuseValue K : (Fin K → ℝ) → Fin K → ℝ) = orderStats K := by
    funext z k
    simp [multiuseValue, padUnits]
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : Fin K => D.law).map (orderStats K)) := by
    have := fun _ : Fin K => D.isProbabilityMeasure_law
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_orderStats K).aemeasurable).2 inferInstance
  rw [hself]
  rw [claim_C_i] at hprob ⊢
  have hfac : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  refine isValueLaw_withDensity hω ?_ (fun x hx => ?_) ?_ hprob
  · refine AEMeasurable.indicator ?_ (measurableSet_antitone_vec K)
    refine (Finset.aemeasurable_fun_prod _ fun k _ => ?_).const_mul _
    exact D.f_aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval _ k)
  · have h1 : x ∈ {y : Fin K → ℝ | Antitone y} := hx.1.antitone
    rw [Set.indicator_of_mem h1]
    refine mul_pos hfac (Finset.prod_pos fun k _ => D.f_pos _ (hx.2 k).1 ?_)
    rw [hD]
    exact EReal.coe_lt_coe_iff.2 (hx.2 k).2
  · refine Filter.Eventually.of_forall fun x hx => ?_
    by_cases h1 : x ∈ {y : Fin K → ℝ | Antitone y}
    · obtain ⟨k, hk⟩ : ∃ k, ¬ (0 ≤ x k ∧ x k ≤ ω) := by
        by_contra h
        push Not at h
        exact hx ⟨h1, h⟩
      have h2 : D.f (x k) = 0 := D.f_zero _ (by
        by_cases h3 : 0 ≤ x k
        · right
          rw [hD]
          exact EReal.coe_lt_coe_iff.2 (not_le.1 fun h4 => hk ⟨h3, h4⟩)
        · exact Or.inl (not_le.1 h3))
      rw [Set.indicator_of_mem h1, Finset.prod_eq_zero (Finset.mem_univ k) h2, mul_zero]
    · rw [Set.indicator_of_notMem h1]

/-- A concrete example of the model: the values in `K` uses are uniform on `[0, 1]`. -/
theorem uniformValueLaw (K : ℕ) :
    IsValueLaw 1 K ((Measure.pi fun _ : Fin K => (ValueDist.uniformDist 1 one_pos).law).map
      (multiuseValue K)) :=
  claim_13_multiuse_law _ one_pos rfl K

end Krishna.MultiunitPrivate
