/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CECitedResults.EquilibriumExcessDemand
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Sequences

/-!
# Equilibrium price sets of exchange economies

The theorem of Mas-Colell (1977) cited by Chambers and Echenique, *Revealed Preference Theory*,
pp. 132 and 141: "any compact set in the interior of the price sphere can be the equilibrium price
set of a well-behaved economy (even taking the boundary into consideration)".

* `mas_colell_equilibrium_set`: for every nonempty compact `K ⊆ int S` there is an economy of `n`
  consumers with continuous, strictly convex, monotonic preferences whose set of equilibrium prices
  in the whole of `S` is exactly `K`. Corollary 9.3 only controls the equilibrium prices in a larger
  compact set `K' ⊆ int S`. At prices on the boundary of `S` no consumer has a best bundle.
* `excess_unbounded`: excess demand is unbounded near the boundary.
* `equilibrium_set_isCompact`: conversely, the set of equilibrium prices in `S` is compact.

The set `K` must be nonempty; see `mas_colell_empty_false` in `UzawaEquivalence`.
-/

namespace CE.CitedResults

open CE.Foundations CE.GeneralEquilibrium MWG.ConsumerChoice Filter Topology

variable {n : ℕ}

/-! ### Cutoff functions -/

/-- A `C²` function that vanishes where some coordinate is at most `η > 0` stays `C²` after division
by a coordinate. -/
theorem contDiff_div_coord {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) {η : ℝ} (hη : 0 < η)
    (h0 : ∀ q : Fin n → ℝ, (∃ l, q l ≤ η) → H q = 0) (j : Fin n) :
    ContDiff ℝ 2 fun q => H q / q j := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hq : q j < η
  · have hev : ∀ᶠ r in 𝓝 q, r j < η :=
      (continuous_apply j).continuousAt.eventually_lt continuousAt_const hq
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with r hr
    rw [h0 r ⟨j, hr.le⟩, zero_div]
  · exact hH.contDiffAt.div (contDiff_apply ℝ ℝ j).contDiffAt
      (hη.trans_le (not_lt.1 hq)).ne'

theorem isClosed_someCoordLe (η : ℝ) : IsClosed {q : Fin n → ℝ | ∃ l, q l ≤ η} := by
  have : {q : Fin n → ℝ | ∃ l, q l ≤ η} = ⋃ l, {q | q l ≤ η} := by
    ext q
    simp
  rw [this]
  exact isClosed_iUnion_of_finite fun l => isClosed_le (continuous_apply l) continuous_const

/-! ### Every nonempty compact set is an equilibrium price set -/

/-- The theorem of Mas-Colell for prices in the simplex. -/
theorem equilibrium_set_simplex {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hKS : K ⊆ priceSimplexInt n) :
    ∃ Ec : Economy (Fin n) n, (∀ i, RegularPref (Ec.pref i)) ∧
      (∀ i, StrictlyPositive (Ec.endow i)) ∧
        ∀ p ∈ priceSimplexInt n, (Ec.excess p = 0 ↔ p ∈ K) := by
  obtain ⟨α, hαK⟩ := hne
  obtain ⟨hα, hα1⟩ := hKS hαK
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun h => ?_
    subst h
    simp at hα1
  obtain ⟨η, hη, hle⟩ := exists_coord_lower_bound hK fun p hp => (hKS hp).1
  have hη2 := half_pos hη
  have hdisj : Disjoint K {q : Fin n → ℝ | ∃ l, q l ≤ η / 2} :=
    Set.disjoint_left.2 fun p hp ⟨l, hl⟩ => by linarith [hle p hp l]
  obtain ⟨χ, hχ, -, h0, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 2)
    (E := Fin n → ℝ) hK.isClosed (isClosed_someCoordLe (η / 2)) hdisj
  have hχ2 : ContDiff ℝ 2 χ := by exact_mod_cast hχ
  set E : (Fin n → ℝ) → Fin n → ℝ := fun q j => (χ q - 1) * (α j - q j) / q j with hE
  have hEc : ContDiff ℝ 2 E := contDiff_pi.2 fun j =>
    contDiff_div_coord ((hχ2.sub contDiff_const).mul (contDiff_const.sub (contDiff_apply ℝ ℝ j)))
      hη2 (fun q hq => by rw [(h1 q).1 hq, sub_self, zero_mul]) j
  have hW : ∀ p ∈ priceSimplexInt n, p ⬝ᵥ E p = 0 := by
    intro p hp
    have e : p ⬝ᵥ E p = ∑ j, (χ p - 1) * (α j - p j) :=
      Finset.sum_congr rfl fun j _ => mul_div_cancel₀ _ (hp.1 j).ne'
    rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, hα1, hp.2, sub_self, mul_zero]
  obtain ⟨c, hc, Ec, hR, hω, hex⟩ := excess_demand_everywhere hn hα hα1 hEc hW
  refine ⟨Ec, hR, hω, fun p hp => ?_⟩
  have hval : ∀ j, Ec.excess p j = c * (χ p * ((α j - p j) / p j)) := fun j => by
    rw [hex p hp j]
    have := (hp.1 j).ne'
    simp only [hE]
    field_simp
    ring
  constructor
  · intro hz
    by_cases hχ0 : χ p = 0
    · exact (h0 p).2 hχ0
    · have : α = p := by
        funext j
        have h2 := hval j
        rw [hz, Pi.zero_apply] at h2
        have h3 := (mul_eq_zero.1 h2.symm).resolve_left hc.ne'
        have h4 := (mul_eq_zero.1 h3).resolve_left hχ0
        exact sub_eq_zero.1 ((div_eq_zero_iff.1 h4).resolve_right (hp.1 j).ne')
      exact this ▸ hαK
  · intro hpK
    funext j
    rw [hval j, (h0 p).1 hpK, zero_mul, mul_zero, Pi.zero_apply]

/-- With strictly monotonic preferences there is no best bundle when some good is free. -/
theorem demandSet_empty_of_free {R : Pref n} (hR : StrictlyMonotonicPref R) {p : Fin n → ℝ}
    {l : Fin n} (hl : p l = 0) (M : ℝ) : demandSet R p M = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨hx, hxM, hb⟩
  have hlt : x < x + Pi.single l 1 := lt_add_of_pos_right _ (by
    rw [Pi.lt_def]
    exact ⟨fun j => by by_cases h : j = l <;> simp [h], l, by simp⟩)
  have hy : x + Pi.single l 1 ∈ nonnegOrthant n := isUpperSet_nonnegOrthant hlt.le hx
  refine (hR ⟨_, hy⟩ ⟨x, hx⟩ hlt).2 (hb ⟨_, hy⟩ ?_)
  rw [dotProduct_add, dotProduct_single, hl, zero_mul, add_zero]
  exact hxM

/-- **Every nonempty compact subset of `int S` is an equilibrium price set** (Mas-Colell, 1977;
Chambers-Echenique, pp. 132 and 141). Let `K ⊆ int S` be nonempty and compact. There is an exchange
economy of `n` consumers with continuous, strictly convex, monotonic preferences on `ℝⁿ₊` and
strictly positive endowments whose set of equilibrium prices in `S` is exactly `K`. At the prices
in `S` that are not in `int S` no consumer has a best affordable bundle. -/
theorem mas_colell_equilibrium_set {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hKS : K ⊆ priceSphereInt n) :
    ∃ Ec : Economy (Fin n) n, (∀ i, RegularPref (Ec.pref i)) ∧
      (∀ i, StrictlyPositive (Ec.endow i)) ∧
        {p | p ∈ priceSphere n ∧ Ec.IsEquilibriumPrice p} = K ∧
          ∀ p ∈ priceSphere n, p ∉ priceSphereInt n →
            ∀ i, demandSet (Ec.pref i) p (p ⬝ᵥ Ec.endow i) = ∅ := by
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun h => ?_
    subst h
    obtain ⟨p, hp⟩ := hne
    have := (hKS hp).2
    simp at this
  set N : (Fin n → ℝ) → Fin n → ℝ := fun p => (∑ l, p l)⁻¹ • p with hN
  have hNc : ContinuousOn N K := by
    have hsum : Continuous fun p : Fin n → ℝ => ∑ l, p l := by fun_prop
    refine (hsum.continuousOn.inv₀ fun p hp => ?_).smul continuousOn_id
    exact (inv_pos.1 (normalize_simplex hn (hKS hp).1).1).ne'
  obtain ⟨Ec, hR, hω, hex⟩ := equilibrium_set_simplex (hK.image_of_continuousOn hNc)
    (hne.image N) (by
      rintro _ ⟨p, hp, rfl⟩
      exact (normalize_simplex hn (hKS hp).1).2)
  refine ⟨Ec, hR, hω, ?_, fun p hp hpi i => ?_⟩
  · ext p
    constructor
    · rintro ⟨hpS, hpp, hz⟩
      obtain ⟨ht, hNp⟩ := normalize_simplex hn hpp
      obtain ⟨r, hr, hre⟩ := (hex _ hNp).1 (by
        rw [claim_9_0_excess_homogeneous Ec p ht, hz])
      obtain ⟨hs, -⟩ := normalize_simplex hn (hKS hr).1
      -- two proportional vectors of norm one are equal
      have h1 : p = ((∑ l, p l)⁻¹⁻¹ * (∑ l, r l)⁻¹) • r := by
        rw [mul_smul]
        change p = (∑ l, p l)⁻¹⁻¹ • N r
        rw [hre, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      set t := (∑ l, p l)⁻¹⁻¹ * (∑ l, r l)⁻¹ with htdef
      have ht0 : 0 < t := mul_pos (inv_pos.2 ht) hs
      have h2 := hpS.2
      rw [h1, smul_dotProduct, dotProduct_smul, (hKS hr).2, smul_eq_mul, smul_eq_mul,
        mul_one] at h2
      have h3 : t = 1 := by nlinarith
      rw [h1, h3, one_smul]
      exact hr
    · intro hp
      obtain ⟨hpp, hp1⟩ := hKS hp
      obtain ⟨ht, hNp⟩ := normalize_simplex hn hpp
      refine ⟨priceSphereInt_subset (hKS hp), hpp, ?_⟩
      rw [← claim_9_0_excess_homogeneous Ec p ht]
      exact (hex _ hNp).2 ⟨p, hp, rfl⟩
  · obtain ⟨l, hl⟩ : ∃ l, p l = 0 := by
      by_contra hcon
      push Not at hcon
      exact hpi ⟨fun l => lt_of_le_of_ne (hp.1 l) (hcon l).symm, hp.2⟩
    exact demandSet_empty_of_free (hR i).strictlyMonotonic hl _

/-- An instance of the hypotheses on `K`, with two goods and two equilibrium prices. -/
theorem mas_colell_instance : ∃ K : Set (Fin 2 → ℝ), IsCompact K ∧ K.Nontrivial ∧
    K ⊆ priceSphereInt 2 := by
  refine ⟨{![3 / 5, 4 / 5], ![4 / 5, 3 / 5]}, (Set.toFinite _).isCompact,
    Set.nontrivial_pair fun h => ?_, ?_⟩
  · have := congrFun h 0
    norm_num at this
  · rintro p (rfl | rfl)
    all_goals
      refine ⟨fun l => ?_, by norm_num [dotProduct, Fin.sum_univ_two]⟩
      fin_cases l <;> norm_num

/-! ### Excess demand near the boundary -/

theorem economy_demand_mem {I : Type*} {Ec : Economy I n} (hR : ∀ i, RegularPref (Ec.pref i))
    {p : Fin n → ℝ} (hp : StrictlyPositive p) (i : I) :
    demandFn (Ec.pref i) p (p ⬝ᵥ Ec.endow i) ∈ demandSet (Ec.pref i) p (p ⬝ᵥ Ec.endow i) := by
  rw [demandFn_mem (Economy.singleValuedAt hR hp i)]
  exact Set.mem_singleton _

/-- A consumer's demand is at most the aggregate excess demand plus the total endowment. -/
theorem economy_demand_le {I : Type*} [Fintype I] {Ec : Economy I n}
    (hR : ∀ i, RegularPref (Ec.pref i)) {p : Fin n → ℝ} (hp : StrictlyPositive p) (i : I)
    (j : Fin n) : demandFn (Ec.pref i) p (p ⬝ᵥ Ec.endow i) j ≤
      Ec.excess p j + ∑ i, Ec.endow i j := by
  rw [Economy.excess, Finset.sum_apply, ← Finset.sum_add_distrib]
  simp only [indivExcess, Pi.sub_apply, sub_add_cancel]
  exact Finset.single_le_sum (f := fun i => demandFn (Ec.pref i) p (p ⬝ᵥ Ec.endow i) j)
    (fun i _ => (economy_demand_mem hR hp i).1 j) (Finset.mem_univ i)

/-- **Excess demand is unbounded near the boundary**: if strictly positive prices converge to a
nonzero price vector with a zero coordinate, then the excess demands for the goods cannot all stay
below a common bound. -/
theorem excess_unbounded {I : Type*} [Fintype I] [Nonempty I] {Ec : Economy I n}
    (hR : ∀ i, RegularPref (Ec.pref i)) (hω : ∀ i, StrictlyPositive (Ec.endow i))
    {ps : ℕ → Fin n → ℝ} {p : Fin n → ℝ} (hps : ∀ k, StrictlyPositive (ps k))
    (hlim : Tendsto ps atTop (𝓝 p)) (hp0 : p ≠ 0) {l : Fin n} (hl : p l = 0) (M : ℝ) :
    ¬ ∀ k j, Ec.excess (ps k) j ≤ M := by
  intro hM
  obtain ⟨i⟩ := ‹Nonempty I›
  set R := Ec.pref i
  set ω := Ec.endow i
  have hdot : ∀ a : Fin n → ℝ, Continuous fun p : Fin n → ℝ => p ⬝ᵥ a := fun a => by
    unfold dotProduct
    fun_prop
  have hp : ∀ j, 0 ≤ p j := fun j =>
    ge_of_tendsto (((continuous_apply j).tendsto _).comp hlim)
      (Eventually.of_forall fun k => (hps k j).le)
  have hinc : 0 < p ⬝ᵥ ω := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hp0
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (hω i j).le)
      ⟨j, Finset.mem_univ j, mul_pos (lt_of_le_of_ne (hp j) (Ne.symm hj)) (hω i j)⟩
  set x : ℕ → Fin n → ℝ := fun k => demandFn R (ps k) (ps k ⬝ᵥ ω)
  have hx : ∀ k, x k ∈ demandSet R (ps k) (ps k ⬝ᵥ ω) := fun k =>
    economy_demand_mem hR (hps k) i
  have hbox : ∀ k, x k ∈ Set.Icc (0 : Fin n → ℝ) fun j => M + ∑ i, Ec.endow i j := fun k =>
    ⟨(hx k).1, fun j => (economy_demand_le hR (hps k) i j).trans
      (add_le_add (hM k j) le_rfl)⟩
  obtain ⟨y, hy, φ, hφ, hxy⟩ := isCompact_Icc.tendsto_subseq hbox
  have hps' : Tendsto (ps ∘ φ) atTop (𝓝 p) := hlim.comp hφ.tendsto_atTop
  have hy0 : y ∈ nonnegOrthant n := hy.1
  have hyM : p ⬝ᵥ y ≤ p ⬝ᵥ ω := by
    have h1 : Tendsto (fun k => ps (φ k) ⬝ᵥ x (φ k)) atTop (𝓝 (p ⬝ᵥ y)) := by
      unfold dotProduct
      exact tendsto_finsetSum _ fun j _ => (((continuous_apply j).tendsto _).comp hps').mul
        (((continuous_apply j).tendsto _).comp hxy)
    exact le_of_tendsto_of_tendsto h1 (((hdot ω).tendsto _).comp hps')
      (Eventually.of_forall fun k => (hx (φ k)).2.1)
  have hlt : ∀ w : nonnegOrthant n, p ⬝ᵥ (w : Fin n → ℝ) < p ⬝ᵥ ω → R ⟨y, hy0⟩ w := by
    intro w hw
    have h1 : Tendsto (fun k => (⟨x (φ k), (hx (φ k)).1⟩ : nonnegOrthant n)) atTop
        (𝓝 ⟨y, hy0⟩) := tendsto_subtype_rng.2 hxy
    refine ((hR i).continuous w).1.mem_of_tendsto h1 ?_
    have h2 : ∀ᶠ q in 𝓝 p, q ⬝ᵥ (w : Fin n → ℝ) < q ⬝ᵥ ω :=
      (hdot _).continuousAt.eventually_lt (hdot ω).continuousAt hw
    filter_upwards [hps'.eventually h2] with k hk
    exact (hx (φ k)).2.2 w hk.le
  -- one more unit of the free good is strictly better, but not preferred
  have hgt : y < y + Pi.single l 1 := lt_add_of_pos_right _ (by
    rw [Pi.lt_def]
    exact ⟨fun j => by by_cases h : j = l <;> simp [h], l, by simp⟩)
  have hw : y + Pi.single l 1 ∈ nonnegOrthant n := isUpperSet_nonnegOrthant hgt.le hy0
  set w := y + Pi.single l 1 with hwdef
  have hwp : p ⬝ᵥ w ≤ p ⬝ᵥ ω := by
    rw [hwdef, dotProduct_add, dotProduct_single, hl, zero_mul, add_zero]
    exact hyM
  refine ((hR i).strictlyMonotonic ⟨w, hw⟩ ⟨y, hy0⟩ hgt).2 ?_
  have ht : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    ⟨Nat.one_div_pos_of_nat, by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hmem : ∀ k : ℕ, (1 - 1 / ((k : ℝ) + 1)) • w ∈ nonnegOrthant n := fun k j =>
    mul_nonneg (sub_nonneg.2 (ht k).2) (hw j)
  have h3 : Tendsto (fun k : ℕ => (⟨(1 - 1 / ((k : ℝ) + 1)) • w, hmem k⟩ : nonnegOrthant n))
      atTop (𝓝 ⟨w, hw⟩) := by
    refine tendsto_subtype_rng.2 ?_
    have h4 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).smul_const w
    simpa using h4
  refine ((hR i).continuous ⟨y, hy0⟩).2.mem_of_tendsto h3 (Eventually.of_forall fun k => ?_)
  refine hlt _ ?_
  simp only [dotProduct_smul, smul_eq_mul]
  have h5 := mul_le_mul_of_nonneg_left hwp (sub_nonneg.2 (ht k).2)
  have h6 := mul_pos (ht k).1 hinc
  linarith

theorem isCompact_priceSphere (n : ℕ) : IsCompact (priceSphere n) := by
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => 1)).of_isClosed_subset ?_
    fun p hp => ⟨hp.1, priceSphere_le_one hp⟩
  exact (isClosed_Ici (a := (0 : Fin n → ℝ))).inter
    (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)

/-- **The set of equilibrium prices in `S` is compact** and contained in `int S`, for every economy
with at least one consumer, continuous, strictly convex, monotonic preferences and strictly positive
endowments. So compactness is necessary in the theorem of Mas-Colell. -/
theorem equilibrium_set_isCompact {I : Type*} [Fintype I] [Nonempty I] {Ec : Economy I n}
    (hR : ∀ i, RegularPref (Ec.pref i)) (hω : ∀ i, StrictlyPositive (Ec.endow i)) :
    IsCompact {p | p ∈ priceSphere n ∧ Ec.IsEquilibriumPrice p} ∧
      {p | p ∈ priceSphere n ∧ Ec.IsEquilibriumPrice p} ⊆ priceSphereInt n := by
  refine ⟨(isCompact_priceSphere n).of_isClosed_subset ?_ fun p hp => hp.1,
    fun p hp => ⟨hp.2.1, hp.1.2⟩⟩
  refine IsSeqClosed.isClosed fun ps p hps hlim => ?_
  have hpS : p ∈ priceSphere n :=
    (isCompact_priceSphere n).isClosed.mem_of_tendsto hlim (Eventually.of_forall fun k => (hps k).1)
  have hpp : StrictlyPositive p := by
    by_contra hcon
    unfold StrictlyPositive at hcon
    push Not at hcon
    obtain ⟨l, hl⟩ := hcon
    refine excess_unbounded hR hω (fun k => (hps k).2.1) hlim (fun h => ?_)
      (le_antisymm hl (hpS.1 l)) 0 fun k j => ?_
    · have := hpS.2
      rw [h] at this
      simp at this
    · rw [(hps k).2.2, Pi.zero_apply]
  refine ⟨hpS, hpp, ?_⟩
  have hc := claim_9_0_excess_continuous (E := Ec) (fun i => (hR i).isPreference)
    (fun i => (hR i).continuous) (fun i => (hR i).strictlyConvex)
  have h1 : Tendsto (fun k => Ec.excess (ps k)) atTop (𝓝 (Ec.excess p)) :=
    ((hc.continuousAt (isOpen_strictlyPositive.mem_nhds hpp)).tendsto).comp hlim
  refine tendsto_nhds_unique h1 ?_
  simp only [(hps _).2.2]
  exact tendsto_const_nhds

end CE.CitedResults
