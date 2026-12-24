/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.CommonBidFunction

/-!
# The discriminatory auction is inefficient

Krishna, *Auction Theory*, Proposition 13.7 (p. 200).

`proposition_13_7`: with at least two units and two bidders and independent private values with full
support, every equilibrium of the discriminatory auction leads to an inefficient allocation with
positive probability. Bidders may be asymmetric, and the equilibrium need not be symmetric.

The proof: if the allocation is efficient, Proposition 13.3 gives one increasing bid function `φ`
for all units (`efficient_bids`). The bid for the first unit is a best reply to the `K`-th highest
value of the others, and the bid for the last unit to their highest value. By
`common_bid_proportional` the two values to be defeated would have the same distribution.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ} {ω : ℝ}

/-! ### Competing values -/

/-- The `(k + 1)`-th highest value of the rivals of bidder `i`. -/
noncomputable def rivalValue (i : ι) (k : Fin K) (x : ι → valueSet ω K) : ℝ :=
  rivalBid (fun _ => valueBid) i k x

omit [Nontrivial ι] in
theorem measurable_rivalValue (i : ι) (k : Fin K) :
    Measurable (rivalValue i k : (ι → valueSet ω K) → ℝ) :=
  measurable_rivalBid (fun _ => measurable_valueBid) i k

/-- If all bids are given by one increasing function `φ` of the values, the competing bids compare
with `φ(z)` as the competing values compare with `z`. -/
theorem rivalBid_compare {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Ioo 0 ω))
    {β : ι → valueSet ω K → BidVec K} {i : ι} {x : ι → valueSet ω K}
    (hx : ∀ j k, (x j).1 k ∈ Set.Ioo 0 ω ∧ (β j (x j)).1 k = φ ((x j).1 k)) (k : Fin K) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 ω) :
    (φ z ≤ rivalBid β i k x ↔ z ≤ rivalValue i k x) ∧
      (rivalBid β i k x ≤ φ z ↔ rivalValue i k x ≤ z) := by
  have hcard : (k : ℕ) + 1 ≤ Fintype.card ({j // j ≠ i} × Fin K) :=
    (Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i)
  constructor
  · refine (le_orderStat_iff (by omega) hcard _ _).trans
      (Iff.trans ?_ (le_orderStat_iff (by omega) hcard _ _).symm)
    have : (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => φ z ≤ (β c.1 (x c.1)).1 c.2) =
        Finset.univ.filter fun c : {j // j ≠ i} × Fin K => z ≤ (valueBid (x c.1)).1 c.2 := by
      refine Finset.filter_congr fun c _ => ?_
      rw [(hx _ _).2]
      exact hφ.le_iff_le hz (hx _ _).1
    rw [this]
  · refine (orderStat_le_iff (by omega) hcard _ _).trans
      (Iff.trans ?_ (orderStat_le_iff (by omega) hcard _ _).symm)
    have : (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => φ z < (β c.1 (x c.1)).1 c.2) =
        Finset.univ.filter fun c : {j // j ≠ i} × Fin K => z < (valueBid (x c.1)).1 c.2 := by
      refine Finset.filter_congr fun c _ => ?_
      rw [(hx _ _).2]
      exact hφ.lt_iff_lt hz (hx _ _).1
    rw [this]

variable {μ : ι → Measure (valueSet ω K)} [∀ i, IsProbabilityMeasure (μ i)]

omit [DecidableEq ι] [Nontrivial ι] in
/-- Almost surely all values are in `(0, ω)` and different from `z`. -/
theorem ae_values (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) (z : ℝ) :
    ∀ᵐ x ∂(Measure.pi μ), ∀ j k, (x j).1 k ∈ Set.Ioo 0 ω ∧ (x j).1 k ≠ z := by
  refine ae_all_iff.2 fun j => ?_
  have h : ∀ᵐ t ∂(μ j), ∀ k, t.1 k ∈ Set.Ioo 0 ω ∧ t.1 k ≠ z := by
    filter_upwards [ae_of_ae_map measurable_subtype_coe.aemeasurable (hμ j).ae_mem_Ioo,
      ae_of_ae_map measurable_subtype_coe.aemeasurable
        ((hμ j).ae_notMem (Set.countable_singleton z))] with t h1 h2 k
    exact ⟨h1.2 k, h2 k⟩
  exact (measurePreserving_eval μ j).quasiMeasurePreserving.ae h

/-- A competing value has no mass points. -/
theorem rivalValue_atom (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) (i : ι) (k : Fin K) (z : ℝ) :
    Measure.pi μ {x | rivalValue i k x = z} = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_values hμ z] with x hx h
  obtain ⟨c, hc⟩ := exists_orderStat_eq (by omega)
    ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
      fun c : {j // j ≠ i} × Fin K => (valueBid (x c.1)).1 c.2
  exact (hx c.1 c.2).2 (hc.symm.trans h)

/-- The distribution function of a competing value. -/
noncomputable def rivalCDF (μ : ι → Measure (valueSet ω K)) (i : ι) (k : Fin K) (z : ℝ) : ℝ :=
  (Measure.pi μ).real {x | rivalValue i k x ≤ z}

omit [Nontrivial ι] in
theorem rivalCDF_monotone (i : ι) (k : Fin K) : Monotone (rivalCDF μ i k) := fun _ _ h =>
  measureReal_mono fun _ hx => le_trans hx h

theorem rivalCDF_pos (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) (i : ι) (k : Fin K) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 ω) : 0 < rivalCDF μ i k z := by
  have h1 := pos_one_high (Fin.pos k) hμ hz.1 hz.2 ∅
  refine ENNReal.toReal_pos (h1.trans_le (measure_mono fun x hx => ?_)).ne' (measure_ne_top _ _)
  refine (orderStat_le_iff (by omega) ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
    _ _).2 (Nat.lt_succ_of_le ?_)
  rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c _ => not_lt.2 ?_)]
  · exact Nat.zero_le _
  · have h2 := (hx c.1).1
    simp only [Finset.notMem_empty, ↓reduceIte] at h2
    exact ((x c.1).2.1 (Fin.mk_le_of_le_val (Nat.zero_le _))).trans h2.le

/-- If bidder `j` has one value above `z`, and all other values are below `z`, then bidder `i ≠ j`
faces exactly one value above `z`. -/
theorem rivalValue_one_high (hK : 2 ≤ K) {i j : ι} (hj : j ≠ i) {z : ℝ} {x : ι → valueSet ω K}
    (hx : ∀ l, (if l ∈ ({j} : Finset ι) then z < (x l).1 ⟨0, by omega⟩ else
      (x l).1 ⟨0, by omega⟩ < z) ∧ ∀ k : Fin K, (k : ℕ) ≠ 0 → (x l).1 k < z) :
    rivalValue i ⟨K - 1, by omega⟩ x ≤ z ∧ z < rivalValue i ⟨0, by omega⟩ x := by
  have hK0 : 0 < K := by omega
  have hcard := le_card_rivalBids (K := K) i
  have hK1 : K - 1 + 1 ≤ Fintype.card ({j // j ≠ i} × Fin K) := by omega
  constructor
  · refine (orderStat_le_iff (Nat.succ_pos _) hK1 _ _).2 ?_
    refine lt_of_le_of_lt (b := 1) ?_ (by omega)
    refine Finset.card_le_one.2 fun c hc d hd => ?_
    have key : ∀ c : {j // j ≠ i} × Fin K, z < (x c.1).1 c.2 → c = (⟨j, hj⟩, ⟨0, hK0⟩) :=
      fun c hc => by
        have h3 : (c.2 : ℕ) = 0 := by
          by_contra h
          exact absurd ((hx c.1).2 c.2 h) (not_lt.2 (le_of_lt hc))
        have h4 : c.2 = ⟨0, hK0⟩ := Fin.ext h3
        refine Prod.ext (Subtype.ext ?_) h4
        by_contra h
        have h5 := (hx c.1).1
        have h6 : (c.1 : ι) ∉ ({j} : Finset ι) := by simpa using h
        simp only [h6, ↓reduceIte] at h5
        rw [h4] at hc
        exact lt_asymm hc h5
    rw [key c (Finset.mem_filter.1 hc).2, key d (Finset.mem_filter.1 hd).2]
  · refine (lt_orderStat_iff (Nat.succ_pos _) (by change 0 + 1 ≤ _; omega) _ _).2 ?_
    refine Finset.card_pos.2 ⟨(⟨j, hj⟩, ⟨0, hK0⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have h5 := (hx j).1
    simp only [Finset.mem_singleton, ↓reduceIte] at h5
    exact h5

/-- The highest competing value is at least the `K`-th highest one. -/
theorem rivalValue_le (i : ι) {k l : Fin K} (x : ι → valueSet ω K) (h : k ≤ l) :
    rivalValue i l x ≤ rivalValue i k x :=
  competing_antitone (fun j => (valueBid (x j)).1) i h

/-- An event is less likely than a larger one if the difference has positive probability. -/
theorem measure_real_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A B D : Set Ω} (hA : MeasurableSet A) (hAB : A ⊆ B) (hD : 0 < P D) (hDs : D ⊆ B \ A) :
    P.real A < P.real B := by
  have h1 : 0 < P.real (B \ A) :=
    ENNReal.toReal_pos (hD.trans_le (measure_mono hDs)).ne' (measure_ne_top _ _)
  rw [measureReal_sdiff hAB hA] at h1
  exact sub_pos.1 h1

/-- With at least two units, the highest competing value exceeds `z` and the `K`-th highest does
not, with positive probability. -/
theorem rivalCDF_lt (hK : 2 ≤ K) (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) (i : ι) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 ω) :
    rivalCDF μ i ⟨0, by omega⟩ z < rivalCDF μ i ⟨K - 1, by omega⟩ z := by
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 := pos_one_high (by omega : 0 < K) hμ hz.1 hz.2 {j}
  exact measure_real_lt (measurableSet_le (measurable_rivalValue _ _) measurable_const)
    (fun x hx => (rivalValue_le i x (Fin.mk_le_mk.2 (Nat.zero_le _))).trans hx) h1 fun x hx =>
      ⟨(rivalValue_one_high hK hj hx).1, not_le.2 (rivalValue_one_high hK hj hx).2⟩

/-! ### Proposition 13.7 -/

/-- The payoff in a discriminatory auction in which all bids of the rivals are given by an
increasing function `φ` of their values, from bids `φ(z_1) ≥ ⋯ ≥ φ(z_K)`. -/
theorem common_bid_interim (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i)) {φ : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Set.Ioo 0 ω)) (hβφ : ∀ i, ∀ᵐ t ∂(μ i), ∀ k, (β i t).1 k = φ (t.1 k))
    (i : ι) (t : valueSet ω K) (a : BidVec K) {z : Fin K → ℝ} (hz : ∀ k, z k ∈ Set.Ioo 0 ω)
    (ha : ∀ k, a.1 k = φ (z k)) :
    ((discriminatory ι K).privateGame (SignalStructure.indep μ) fun _ => valueBid).interim β i t a =
      ∑ l : Fin K, rivalCDF μ i (Fin.rev l) (z l) * (t.1 l - φ (z l)) := by
  have h1 : ∀ᵐ x ∂(Measure.pi μ), ∀ j k, (x j).1 k ∈ Set.Ioo 0 ω ∧
      (β j (x j)).1 k = φ ((x j).1 k) := by
    have h2 : ∀ᵐ x ∂(Measure.pi μ), ∀ j k, (β j (x j)).1 k = φ ((x j).1 k) := ae_all_iff.2 fun j =>
      (measurePreserving_eval μ j).quasiMeasurePreserving.ae (hβφ j)
    filter_upwards [ae_values hμ 0, h2] with x hx hx' j k
    exact ⟨(hx j k).1, hx' j k⟩
  have h3 : ∀ᵐ x ∂(Measure.pi μ), ∀ l, rivalValue i (Fin.rev l) x ≠ z l := ae_all_iff.2 fun l =>
    measure_eq_zero_iff_ae_notMem.1 (rivalValue_atom hμ i (Fin.rev l) (z l))
  have h4 : ∀ᵐ x ∂(Measure.pi μ), ∀ l, rivalBid β i (Fin.rev l) x ≠ a.1 l := by
    filter_upwards [h1, h3] with x hx hx' l h
    have h5 := rivalBid_compare hφ (i := i) hx (Fin.rev l) (hz l)
    rw [ha] at h
    exact hx' l (le_antisymm (h5.2.1 h.le) (h5.1.1 h.ge))
  rw [claim_13_discriminatory_units μ (fun _ => measurable_valueBid) hβ i t a h4]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ha]
  congr 1
  refine measureReal_congr ?_
  filter_upwards [h1, h4] with x hx hx'
  have h5 := rivalBid_compare hφ (i := i) hx (Fin.rev l) (hz l)
  refine propext ⟨fun h => h5.2.1 (le_of_lt h), fun h => lt_of_le_of_ne (h5.2.2 h) ?_⟩
  rw [← ha]
  exact hx' l

/-- Changing one member of a decreasing vector. -/
theorem antitone_update {t : Fin K → ℝ} (ht : Antitone t) {l : Fin K} {z : ℝ}
    (h1 : ∀ k, k < l → z ≤ t k) (h2 : ∀ k, l < k → t k ≤ z) : Antitone (Function.update t l z) := by
  intro k m hkm
  by_cases hk : k = l
  · subst hk
    rw [Function.update_self]
    by_cases hm : m = k
    · subst hm; rw [Function.update_self]
    · rw [Function.update_of_ne hm]
      exact h2 m (lt_of_le_of_ne hkm (Ne.symm hm))
  · rw [Function.update_of_ne hk]
    by_cases hm : m = l
    · subst hm
      rw [Function.update_self]
      exact h1 k (lt_of_le_of_ne hkm hk)
    · rw [Function.update_of_ne hm]
      exact ht hkm

/-- A vector whose member `l` is `s` and whose other members are `r`. -/
theorem update_mem_valueSet {l : Fin K} {r s : ℝ} (hr : 0 ≤ r ∧ r ≤ ω) (hs : 0 ≤ s ∧ s ≤ ω)
    (h1 : ∀ k, k < l → s ≤ r) (h2 : ∀ k, l < k → r ≤ s) :
    Function.update (fun _ => r) l s ∈ valueSet ω K :=
  ⟨antitone_update (fun _ _ _ => le_rfl) h1 h2, fun k => by
    by_cases hk : k = l
    · subst hk; rwa [Function.update_self]
    · rwa [Function.update_of_ne hk]⟩

/-- **Proposition 13.7** (Krishna, p. 200): every equilibrium of the discriminatory auction is
inefficient: with positive probability there is a way of breaking the ties that leads to an
inefficient allocation. There are at least two units and two bidders, values are independent across
bidders and have full support; bidders may be asymmetric, and equilibria need not be symmetric or
undominated. -/
theorem proposition_13_7 (hK : 2 ≤ K) (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i))
    (heq : ((discriminatory ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).IsBNE β) :
    ¬ ∀ᵐ x ∂(Measure.pi μ), ∀ S, IsWinning (fun j => (β j (x j)).1) S →
      IsEfficientAlloc (fun j => (x j).1) (units S) := by
  intro heff
  obtain ⟨φ, hφ, hβφ⟩ := efficient_bids hμ heff
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hK0 : 0 < K := by omega
  set f : Fin K := ⟨0, hK0⟩ with hf
  set e : Fin K := ⟨K - 1, by omega⟩ with he
  have hfe : f ≠ e := fun h => by
    have := congrArg Fin.val h
    change 0 = K - 1 at this
    omega
  have hle : ∀ l : Fin K, f ≤ l ∧ l ≤ e := fun l =>
    ⟨Fin.mk_le_of_le_val (Nat.zero_le _), Fin.le_def.2 (by
      have := l.2
      change (l : ℕ) ≤ K - 1
      omega)⟩
  -- types whose bids are given by `φ` exist in every open set
  have hgood : ∀ U : Set (Fin K → ℝ), IsOpen U → (U ∩ valueSet ω K).Nonempty →
      ∃ t : valueSet ω K, t.1 ∈ U ∧ ∀ k, t.1 k ∈ Set.Ioo 0 ω ∧ (β i t).1 k = φ (t.1 k) := by
    intro U hU hne
    by_contra h
    push Not at h
    refine (pos_of_isOpen (hμ i) hU hne).ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hβφ i, ae_of_ae_map measurable_subtype_coe.aemeasurable (hμ i).ae_mem_Ioo]
      with t ht1 ht2 htU
    obtain ⟨k, hk⟩ := h t htU
    exact hk (ht2.2 k) (ht1 k)
  have hω : 0 < ω := by
    obtain ⟨t, -, ht⟩ := hgood Set.univ isOpen_univ (by
      obtain ⟨t⟩ : Nonempty (valueSet ω K) := nonempty_of_isProbabilityMeasure (μ i)
      exact ⟨t.1, Set.mem_univ _, t.2⟩)
    exact (ht f).1.1.trans (ht f).1.2
  have hφ0 : ∀ z ∈ Set.Ioo 0 ω, 0 ≤ φ z := fun z hz => by
    obtain ⟨t, ht1, ht2⟩ := hgood _ (isOpen_between 0 z) ⟨fun _ => z / 2, fun _ =>
      ⟨by linarith [hz.1], by linarith [hz.1]⟩, const_mem_valueSet (by linarith [hz.1])
        (by linarith [hz.1, hz.2])⟩
    have h1 := (β i t).2.2 f
    rw [(ht2 f).2] at h1
    exact h1.trans (hφ (ht2 f).1 hz (ht1 f).2).le
  -- a deviation for one unit
  have hdev : ∀ t : valueSet ω K, (∀ k, t.1 k ∈ Set.Ioo 0 ω ∧ (β i t).1 k = φ (t.1 k)) →
      ∀ (l : Fin K) (z : ℝ), z ∈ Set.Ioo 0 ω → Antitone (Function.update t.1 l z) →
        rivalCDF μ i (Fin.rev l) z * (t.1 l - φ z) ≤
          rivalCDF μ i (Fin.rev l) (t.1 l) * (t.1 l - φ (t.1 l)) := by
    intro t ht l z hz hanti
    have hz' : ∀ k, Function.update t.1 l z k ∈ Set.Ioo 0 ω := fun k => by
      by_cases hk : k = l
      · subst hk; rwa [Function.update_self]
      · rw [Function.update_of_ne hk]; exact (ht k).1
    have h1 := heq i t ⟨fun k => φ (Function.update t.1 l z k), fun k m hkm =>
      hφ.monotoneOn (hz' m) (hz' k) (hanti hkm), fun k => hφ0 _ (hz' k)⟩
    rw [common_bid_interim hμ hβ hφ hβφ i t _ hz' fun _ => rfl,
      common_bid_interim hμ hβ hφ hβφ i t _ (fun k => (ht k).1) fun k => (ht k).2,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ (fun k => rivalCDF μ i (Fin.rev k) (t.1 k) * (t.1 k - φ (t.1 k)))
        (Finset.mem_univ l), Function.update_self] at h1
    have h2 : ∑ k ∈ Finset.univ.erase l, rivalCDF μ i (Fin.rev k) (Function.update t.1 l z k) *
        (t.1 k - φ (Function.update t.1 l z k)) = ∑ k ∈ Finset.univ.erase l,
          rivalCDF μ i (Fin.rev k) (t.1 k) * (t.1 k - φ (t.1 k)) :=
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    linarith
  have hopen : ∀ (l : Fin K) (a b c d : ℝ), IsOpen {x : Fin K → ℝ | x l ∈ Set.Ioo a b ∧
      ∀ k, k ≠ l → x k ∈ Set.Ioo c d} := fun l a b c d => by
    have : {x : Fin K → ℝ | x l ∈ Set.Ioo a b ∧ ∀ k, k ≠ l → x k ∈ Set.Ioo c d} =
        Set.univ.pi fun k => if k = l then Set.Ioo a b else Set.Ioo c d := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · rintro ⟨h1, h2⟩ k
        split_ifs with hk
        · rw [hk]; exact h1
        · exact h2 k hk
      · intro h
        refine ⟨by simpa using h l, fun k hk => by simpa [hk] using h k⟩
    rw [this]
    exact isOpen_set_pi Set.finite_univ fun k _ => by split_ifs <;> exact isOpen_Ioo
  have hd₀ : DenselyOptimal ω φ (rivalCDF μ i (Fin.rev f)) := by
    intro η hη a b ha hab hb
    have hm := lt_min hη ha
    have hm1 := min_le_left η a
    have hm2 := min_le_right η a
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := hgood _ (hopen f a b 0 (min η a))
      ⟨Function.update (fun _ => min η a / 2) f ((a + b) / 2), ⟨by
        rw [Function.update_self]; constructor <;> linarith, fun k hk => by
          rw [Function.update_of_ne hk]; constructor <;> linarith⟩, update_mem_valueSet
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (fun k hk => absurd hk (not_lt.2 (hle k).1)) fun _ _ => by linarith⟩
    refine ⟨t.1 f, ht1, fun z hz => hdev t ht f z ⟨hη.trans hz.1, by linarith [hz.2]⟩ ?_⟩
    exact antitone_update t.2.1 (fun k hk => absurd hk (not_lt.2 (hle k).1)) fun k hk => by
      linarith [(ht2 k hk.ne').2, hz.1]
  have hd₁ : DenselyOptimal ω φ (rivalCDF μ i (Fin.rev e)) := by
    intro η hη a b ha hab hb
    have hm : max (ω - η) b < ω := max_lt (by linarith) hb
    have hm1 := le_max_left (ω - η) b
    have hm2 := le_max_right (ω - η) b
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := hgood _ (hopen e a b (max (ω - η) b) ω)
      ⟨Function.update (fun _ => (max (ω - η) b + ω) / 2) e ((a + b) / 2), ⟨by
        rw [Function.update_self]; constructor <;> linarith, fun k hk => by
          rw [Function.update_of_ne hk]; constructor <;> linarith⟩, update_mem_valueSet
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (fun _ _ => by linarith) fun k hk => absurd hk (not_lt.2 (hle k).2)⟩
    refine ⟨t.1 e, ht1, fun z hz => hdev t ht e z ⟨hη.trans hz.1, by linarith [hz.2]⟩ ?_⟩
    exact antitone_update t.2.1 (fun k hk => by linarith [(ht2 k hk.ne).1, hz.2])
      fun k hk => absurd hk (not_lt.2 (hle k).2)
  have hlow : ∀ s ∈ Set.Ioo 0 ω, ∃ z ∈ Set.Ioo 0 ω, φ z < s := fun s hs => by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht1, ht2⟩ := hgood _ (isOpen_between 0 s) ⟨fun _ => s / 2, fun _ =>
      ⟨by linarith [hs.1], by linarith [hs.1]⟩, const_mem_valueSet (by linarith [hs.1])
        (by linarith [hs.1, hs.2])⟩
    have h1 := heq i t (flatBid K 0 le_rfl)
    rw [common_bid_interim hμ hβ hφ hβφ i t _ (fun k => (ht2 k).1) fun k => (ht2 k).2] at h1
    have h2 : 0 ≤ ((discriminatory ι K).privateGame (SignalStructure.indep μ)
        fun _ => valueBid).interim β i t (flatBid K 0 le_rfl) := by
      rw [interim_eq_integral discriminatory_isMeasurable μ (fun _ => measurable_valueBid) hβ]
      refine integral_nonneg fun x => ?_
      rw [Pi.zero_apply, discriminatory_payoff_eq]
      refine le_tieAverage fun S _ => totalValue_nonneg (fun k => ?_) _
      rw [bidsWith_self]
      exact sub_nonneg.2 (t.2.2 k).1
    have h3 : ∑ l : Fin K, rivalCDF μ i (Fin.rev l) (t.1 l) * (t.1 l - φ (t.1 l)) < 0 :=
      Finset.sum_neg (fun l _ => mul_neg_of_pos_of_neg (rivalCDF_pos hμ i _ (ht2 l).1)
        (sub_neg.2 ((ht1 l).2.trans_le (hcon _ (ht2 l).1)))) ⟨f, Finset.mem_univ _⟩
    linarith
  have hcont := fun k => continuous_cdf (measurable_rivalValue (K := K) (ω := ω) i k)
    (rivalValue_atom hμ i k)
  obtain ⟨c, hc⟩ := common_bid_proportional hφ.monotoneOn hφ0 hlow (hcont _) (hcont _)
    (rivalCDF_monotone _ _) (fun z hz => rivalCDF_pos hμ i _ hz)
      (fun z hz => rivalCDF_pos hμ i _ hz) hd₀ hd₁
  -- the constant is one
  have hone : ∀ k, rivalCDF μ i k ω = 1 := fun k => by
    have h1 : {x : ι → valueSet ω K | rivalValue i k x ≤ ω} = Set.univ :=
      Set.eq_univ_of_forall fun x => by
        obtain ⟨c, hc⟩ := exists_orderStat_eq (by omega)
          ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
            fun c : {j // j ≠ i} × Fin K => (valueBid (x c.1)).1 c.2
        exact hc.trans_le ((x c.1).2.2 c.2).2
    rw [rivalCDF, h1, probReal_univ]
  have hc1 : c = 1 := by
    have h1 : Set.EqOn (rivalCDF μ i (Fin.rev f)) (fun s => c * rivalCDF μ i (Fin.rev e) s)
        (closure (Set.Ioo 0 ω)) :=
      Set.EqOn.closure hc (hcont _) (continuous_const.mul (hcont _))
    rw [closure_Ioo hω.ne] at h1
    have h2 := h1 (Set.right_mem_Icc.2 hω.le)
    change rivalCDF μ i (Fin.rev f) ω = c * rivalCDF μ i (Fin.rev e) ω at h2
    rw [hone, hone, mul_one] at h2
    exact h2.symm
  have hmid : ω / 2 ∈ Set.Ioo 0 ω := ⟨by linarith, by linarith⟩
  have h1 := hc _ hmid
  have h2 := rivalCDF_lt hK hμ i hmid
  have h3 : Fin.rev f = ⟨K - 1, by omega⟩ := Fin.ext ((Fin.val_rev f).trans (by
    change K - (0 + 1) = K - 1; rfl))
  have h4 : Fin.rev e = ⟨0, by omega⟩ := Fin.ext ((Fin.val_rev e).trans (by
    change K - (K - 1 + 1) = 0; omega))
  rw [h3, h4, hc1, one_mul] at h1
  exact h2.ne' h1

end Krishna.MultiunitPrivate
