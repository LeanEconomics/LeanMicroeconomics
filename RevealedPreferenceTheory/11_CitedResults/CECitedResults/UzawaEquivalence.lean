/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CECitedResults.EquilibriumPriceSet
import MWGPositiveEquilibriumTheory.ExistenceBrouwer
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Brouwer's theorem, zeros of excess demand, and equilibrium existence

The results of Uzawa (1960) cited by Chambers and Echenique, *Revealed Preference Theory*,
pp. 141-142: "Brouwer's Fixed-Point Theorem is equivalent to the existence theorem of the zeroes of
a continuous function satisfying the properties usually obtained from exchange economies. The SMD
Theorem implies that the Fixed-Point Theorem is equivalent to a standard equilibrium existence
theorem."

The three theorems are written as propositions about the number `n` of goods: `BrouwerSimplex n`,
`ExcessZeros n`, `EquilibriumExistence n`. All three are true for `n ≥ 1` (`uzawa_all_true`), so an
equivalence between them only has content through its proof. The implications below are proved
without using a fixed point theorem.

* `uzawa_equivalence`: `BrouwerSimplex n ↔ ExcessZeros n`.
* `equilibriumExistence_of_excessZeros`: `ExcessZeros n → EquilibriumExistence n`.
* `brouwer_of_equilibriumExistence`: `EquilibriumExistence n → BrouwerSimplex n` for `n ≥ 1`. The
  theorem as stated on p. 130 does not give this, because it says nothing about the equilibrium
  prices outside a compact subset of `int S`. We use the strengthening
  `excess_demand_everywhere`, in which excess demand is prescribed up to the boundary.
* `uzawa_smd_compact`: what the theorem on p. 130 itself gives.
* `mas_colell_empty_false`, `mas_colell_iff`: the empty set is not an equilibrium price set, so the
  equilibrium price sets are exactly the nonempty compact subsets of `int S`.
-/

namespace CE.CitedResults

open CE.Foundations CE.GeneralEquilibrium MWG.ConsumerChoice Filter Topology

variable {n : ℕ}

/-- **Brouwer's fixed point theorem** for the simplex `Δ` of `ℝⁿ`. -/
def BrouwerSimplex (n : ℕ) : Prop := ∀ f : (Fin n → ℝ) → Fin n → ℝ,
  ContinuousOn f (priceSimplex n) → Set.MapsTo f (priceSimplex n) (priceSimplex n) →
    ∃ p ∈ priceSimplex n, f p = p

/-- **Existence of zeros of excess demand**: every continuous `z` on `Δ` with Walras' law has a
`p ∈ Δ` with `z(p) ≤ 0`. By Walras' law `zₗ(p) = 0` when `pₗ > 0`. -/
def ExcessZeros (n : ℕ) : Prop := ∀ z : (Fin n → ℝ) → Fin n → ℝ,
  ContinuousOn z (priceSimplex n) → (∀ p ∈ priceSimplex n, p ⬝ᵥ z p = 0) →
    ∃ p ∈ priceSimplex n, ∀ l, z p l ≤ 0

/-- **Existence of equilibrium** in the economies of the Sonnenschein-Mantel-Debreu theorem: `n`
consumers with continuous, strictly convex, monotonic preferences and strictly positive endowments
have an equilibrium price. -/
def EquilibriumExistence (n : ℕ) : Prop := ∀ Ec : Economy (Fin n) n,
  (∀ i, RegularPref (Ec.pref i)) → (∀ i, StrictlyPositive (Ec.endow i)) →
    ∃ p, Ec.IsEquilibriumPrice p

theorem simplex_self_pos {p : Fin n → ℝ} (hp : p ∈ priceSimplex n) : 0 < p ⬝ᵥ p :=
  sr_self_pos fun h => by
    have := hp.2
    rw [h] at this
    simp at this

theorem continuous_dot_self : Continuous fun p : Fin n → ℝ => p ⬝ᵥ p := by
  unfold dotProduct
  fun_prop

/-! ### The theorem of Uzawa -/

/-- Uzawa's excess demand function for a map `f`: `z(p) = f(p) - (p · f(p) / p · p) p`. -/
noncomputable def uzawaZ (f : (Fin n → ℝ) → Fin n → ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  f p - (p ⬝ᵥ f p / p ⬝ᵥ p) • p

theorem uzawaZ_walras (f : (Fin n → ℝ) → Fin n → ℝ) {p : Fin n → ℝ} (hp : p ∈ priceSimplex n) :
    p ⬝ᵥ uzawaZ f p = 0 := by
  rw [uzawaZ, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ (simplex_self_pos hp).ne', sub_self]

theorem uzawaZ_continuousOn {f : (Fin n → ℝ) → Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hK : K ⊆ priceSimplex n) (hf : ContinuousOn f K) : ContinuousOn (uzawaZ f) K := by
  have h1 : ContinuousOn (fun p => p ⬝ᵥ f p) K := by
    unfold dotProduct
    exact continuousOn_finsetSum _ fun l _ =>
      (continuous_apply l).continuousOn.mul (continuousOn_pi.1 hf l)
  exact hf.sub ((h1.div continuous_dot_self.continuousOn
    fun p hp => (simplex_self_pos (hK hp)).ne').smul continuousOn_id)

/-- The zeros of Uzawa's function, also in the free-disposal form, are the fixed points of `f`. -/
theorem uzawaZ_nonpos_iff {f : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ}
    (hp : p ∈ priceSimplex n) (hfp : f p ∈ priceSimplex n) :
    ((∀ l, uzawaZ f p l ≤ 0) ↔ f p = p) ∧ (uzawaZ f p = 0 ↔ f p = p) := by
  have h2 : f p = p → uzawaZ f p = 0 := fun h => by
    rw [uzawaZ, h, div_self (simplex_self_pos hp).ne', one_smul, sub_self]
  have h1 : (∀ l, uzawaZ f p l ≤ 0) → f p = p := by
    intro hz
    set t := p ⬝ᵥ f p / p ⬝ᵥ p with ht
    have hle : ∀ l, f p l ≤ t * p l := fun l => sub_nonpos.1 (hz l)
    have hW := uzawaZ_walras f hp
    have h0 : ∀ l, p l * uzawaZ f p l = 0 := by
      have h3 : ∑ l, -(p l * uzawaZ f p l) = 0 := by
        rw [Finset.sum_neg_distrib, neg_eq_zero]
        exact hW
      intro l
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
        neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hp.1 l) (hz l))).1 h3 l (Finset.mem_univ l)
      linarith
    have heq : ∀ l, f p l = t * p l := by
      intro l
      rcases (hp.1 l).eq_or_lt with h | h
      · have h3 := hle l
        rw [← h, mul_zero] at h3 ⊢
        exact le_antisymm h3 (hfp.1 l)
      · exact sub_eq_zero.1 ((mul_eq_zero.1 (h0 l)).resolve_left h.ne')
    have ht1 : t = 1 := by
      have h3 : ∑ l, f p l = t * ∑ l, p l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => heq l
      rw [hfp.2, hp.2, mul_one] at h3
      exact h3.symm
    funext l
    rw [heq l, ht1, one_mul]
  exact ⟨⟨h1, fun h l => by rw [h2 h, Pi.zero_apply]⟩,
    ⟨fun h => h1 fun l => by rw [h, Pi.zero_apply], h2⟩⟩

/-- The zeros imply Brouwer's theorem: apply them to `uzawaZ f`. -/
theorem brouwer_of_excessZeros (h : ExcessZeros n) : BrouwerSimplex n := by
  intro f hf hm
  obtain ⟨p, hp, hz⟩ := h (uzawaZ f) (uzawaZ_continuousOn subset_rfl hf)
    fun p hp => uzawaZ_walras f hp
  exact ⟨p, hp, (uzawaZ_nonpos_iff hp (hm hp)).1.1 hz⟩

/-- Brouwer's theorem implies the zeros: a fixed point of `(p + z⁺(p)) / ∑ (pₗ + zₗ⁺(p))`. -/
theorem excessZeros_of_brouwer (h : BrouwerSimplex n) : ExcessZeros n := by
  intro z hz hW
  obtain ⟨p, hp, hfix⟩ := h (MWG.PositiveEquilibriumTheory.brouwerMap z)
    (MWG.PositiveEquilibriumTheory.brouwerMap_continuousOn hz)
    (MWG.PositiveEquilibriumTheory.brouwerMap_mapsTo z)
  refine ⟨p, hp, MWG.PositiveEquilibriumTheory.le_zero_of_zPlus_dotProduct_eq_zero (z p) ?_⟩
  have h0 : 0 < ∑ l, (p l + MWG.PositiveEquilibriumTheory.zPlus z p l) :=
    one_pos.trans_le (MWG.PositiveEquilibriumTheory.one_le_sum_zPlus z hp)
  have h1 : MWG.PositiveEquilibriumTheory.brouwerMap z p ⬝ᵥ z p =
      (∑ l, (p l + MWG.PositiveEquilibriumTheory.zPlus z p l))⁻¹ *
        (p ⬝ᵥ z p + MWG.PositiveEquilibriumTheory.zPlus z p ⬝ᵥ z p) := by
    simp only [MWG.PositiveEquilibriumTheory.brouwerMap, smul_dotProduct, add_dotProduct,
      smul_eq_mul]
  rw [hfix, hW p hp, zero_add] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero h0.ne')

/-- **Uzawa's equivalence theorem** (Uzawa, 1960; Chambers-Echenique, p. 141): Brouwer's fixed
point theorem for the simplex is equivalent to the existence of `p ∈ Δ` with `z(p) ≤ 0` for every
continuous function `z` on `Δ` with Walras' law. Neither implication uses a fixed point theorem. -/
theorem uzawa_equivalence (n : ℕ) : BrouwerSimplex n ↔ ExcessZeros n :=
  ⟨excessZeros_of_brouwer, brouwer_of_excessZeros⟩

/-! ### From zeros to equilibrium existence -/

theorem simplexInt_mix {b p : Fin n → ℝ} (hb : b ∈ priceSimplexInt n) (hp : p ∈ priceSimplex n)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : (1 - ε) • p + ε • b ∈ priceSimplexInt n := by
  refine ⟨fun l => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) (hp.1 l))
    (mul_pos h0 (hb.1 l)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hb.2]
  ring

/-- **Equilibrium existence from zeros of excess demand** on the closed simplex, for any positive
number of consumers. Excess demand is only defined for `p ≫ 0`; it is evaluated at prices mixed with
an interior price, corrected so that Walras' law holds, and the weight of the interior price tends
to zero. -/
theorem equilibrium_of_excessZeros (h : ExcessZeros n) (hn : 0 < n) {I : Type*} [Fintype I]
    [Nonempty I] {Ec : Economy I n} (hR : ∀ i, RegularPref (Ec.pref i))
    (hω : ∀ i, StrictlyPositive (Ec.endow i)) :
    ∃ p ∈ priceSimplexInt n, Ec.IsEquilibriumPrice p := by
  have hΔc : IsCompact (priceSimplex n) :=
    MWG.PositiveEquilibriumTheory.isCompact_priceSimplex n
  obtain ⟨b, hb⟩ := simplexInt_nonempty hn
  have hc := claim_9_0_excess_continuous (E := Ec) (fun i => (hR i).isPreference)
    (fun i => (hR i).continuous) (fun i => (hR i).strictlyConvex)
  obtain ⟨a, _, ha, -, hab⟩ := exists_bounds_of_pos hΔc continuous_dot_self.continuousOn
    fun p hp => simplex_self_pos hp
  set T := ∑ l, b l * ∑ i, Ec.endow i l with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun l _ =>
    mul_nonneg (hb.1 l).le (Finset.sum_nonneg fun i _ => (hω i l).le)
  have hZlow : ∀ p, StrictlyPositive p → -T ≤ b ⬝ᵥ Ec.excess p := by
    intro p hp
    rw [hT, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    obtain ⟨i⟩ := ‹Nonempty I›
    have h1 := (economy_demand_mem hR hp i).1 l
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (economy_demand_le hR hp i l)) (hb.1 l).le
    linarith
  -- approximate equilibrium prices
  have hε : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 2) ∧ 1 / ((k : ℝ) + 2) < 1 := fun k =>
    ⟨by positivity, by
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hstep : ∀ k : ℕ, ∃ p ∈ priceSimplex n, ∀ j,
      Ec.excess ((1 - 1 / ((k : ℝ) + 2)) • p + (1 / ((k : ℝ) + 2)) • b) j ≤
        1 / ((k : ℝ) + 1) * (T / a) := by
    intro k
    obtain ⟨e0, e1⟩ := hε k
    set ε := 1 / ((k : ℝ) + 2) with hεdef
    have hmix : ∀ p ∈ priceSimplex n, (1 - ε) • p + ε • b ∈ priceSimplexInt n :=
      fun p hp => simplexInt_mix hb hp e0 e1.le
    set F : (Fin n → ℝ) → Fin n → ℝ := fun p => Ec.excess ((1 - ε) • p + ε • b) with hF
    have hFc : ContinuousOn F (priceSimplex n) :=
      hc.comp (Continuous.continuousOn (by fun_prop)) fun p hp => (hmix p hp).1
    obtain ⟨p, hp, hz⟩ := h (uzawaZ F) (uzawaZ_continuousOn subset_rfl hFc)
      fun p hp => uzawaZ_walras F hp
    refine ⟨p, hp, fun j => ?_⟩
    have hpp := (hmix p hp).1
    have h1 := claim_9_0_walras (fun i => (hR i).locallyNonsatiated)
      (Economy.singleValuedAt hR hpp)
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hZlow _ hpp) e0.le
    have h3 : p ⬝ᵥ F p ≤ 1 / ((k : ℝ) + 1) * T := by
      have h4 : (1 - ε) * (p ⬝ᵥ F p) ≤ ε * T := by
        simp only [hF]
        linarith
      have h5 : ε * T = (1 - ε) * (1 / ((k : ℝ) + 1) * T) := by
        rw [hεdef]
        field_simp
        ring
      rw [h5] at h4
      exact le_of_mul_le_mul_left h4 (sub_pos.2 e1)
    have h6 : p ⬝ᵥ F p / p ⬝ᵥ p ≤ 1 / ((k : ℝ) + 1) * (T / a) := by
      rw [div_le_iff₀ (simplex_self_pos hp)]
      have h7 : 0 ≤ 1 / ((k : ℝ) + 1) * (T / a) := by positivity
      calc p ⬝ᵥ F p ≤ 1 / ((k : ℝ) + 1) * T := h3
        _ = 1 / ((k : ℝ) + 1) * (T / a) * a := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hab p hp).1 h7
    have h8 : F p j ≤ p ⬝ᵥ F p / p ⬝ᵥ p * p j := sub_nonpos.1 (hz j)
    have h9 : 0 ≤ 1 / ((k : ℝ) + 1) * (T / a) := by positivity
    have h10 : p j ≤ 1 := by
      have := Finset.single_le_sum (f := p) (fun l _ => hp.1 l) (Finset.mem_univ j)
      rwa [hp.2] at this
    calc F p j ≤ _ := h8
      _ ≤ 1 / ((k : ℝ) + 1) * (T / a) * p j := mul_le_mul_of_nonneg_right h6 (hp.1 j)
      _ ≤ _ := mul_le_of_le_one_right h9 h10
  choose p hp hpz using hstep
  obtain ⟨q, hq, φ, hφ, hpq⟩ := hΔc.tendsto_subseq hp
  set r : ℕ → Fin n → ℝ := fun k =>
    (1 - 1 / (((φ k : ℕ) : ℝ) + 2)) • p (φ k) + (1 / (((φ k : ℕ) : ℝ) + 2)) • b with hr
  have hrp : ∀ k, StrictlyPositive (r k) := fun k =>
    (simplexInt_mix hb (hp (φ k)) (hε _).1 (hε _).2.le).1
  have hε0 : Tendsto (fun k => 1 / (((φ k : ℕ) : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact h1.comp hφ.tendsto_atTop
  have hrq : Tendsto r atTop (𝓝 q) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hε0).smul hpq).add
      (hε0.smul (tendsto_const_nhds (x := b)))
    rw [sub_zero, one_smul, zero_smul, add_zero] at this
    exact this
  have hq0 : q ≠ 0 := fun h0 => by
    have := hq.2
    rw [h0] at this
    simp at this
  have hqp : StrictlyPositive q := by
    by_contra hcon
    unfold StrictlyPositive at hcon
    push Not at hcon
    obtain ⟨l, hl⟩ := hcon
    refine excess_unbounded hR hω hrp hrq hq0 (le_antisymm hl (hq.1 l)) (T / a) fun k j => ?_
    refine (hpz (φ k) j).trans (mul_le_of_le_one_left (div_nonneg hT0 ha.le) ?_)
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (φ k)]
  refine ⟨q, ⟨hqp, hq.2⟩, hqp, ?_⟩
  have h1 : Tendsto (fun k => Ec.excess (r k)) atTop (𝓝 (Ec.excess q)) :=
    ((hc.continuousAt (isOpen_strictlyPositive.mem_nhds hqp)).tendsto).comp hrq
  have h2 : ∀ j, Ec.excess q j ≤ 0 := by
    intro j
    have h3 : Tendsto (fun k => 1 / (((φ k : ℕ) : ℝ) + 1) * (T / a)) atTop (𝓝 (0 * (T / a))) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).mul_const _
    rw [zero_mul] at h3
    exact le_of_tendsto_of_tendsto (((continuous_apply j).tendsto _).comp h1) h3
      (Eventually.of_forall fun k => hpz (φ k) j)
  have h4 := claim_9_0_walras (fun i => (hR i).locallyNonsatiated)
    (Economy.singleValuedAt hR hqp)
  have h5 := eq_zero_of_dot_nonpos hqp (x := -Ec.excess q)
    (fun l => neg_nonneg.2 (h2 l)) (by rw [dotProduct_neg, h4, neg_zero])
  exact neg_eq_zero.1 h5

theorem equilibriumExistence_of_excessZeros (hn : 0 < n) (h : ExcessZeros n) :
    EquilibriumExistence n := fun _ hR hω => by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨p, -, hp⟩ := equilibrium_of_excessZeros h hn hR hω
  exact ⟨p, hp⟩

/-! ### From equilibrium existence to Brouwer's theorem -/

/-- A continuous map of the simplex into itself is approximated by a `C²` map `h` of the whole space
with coordinate sum one and with coordinates at least `2 δ` on the simplex. -/
theorem exists_smooth_interior_approx (hn : 0 < n) {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ContinuousOn f (priceSimplex n))
    (hm : Set.MapsTo f (priceSimplex n) (priceSimplex n)) {δ : ℝ} (hδ : 0 < δ)
    (hδn : 4 * n * δ ≤ 1) :
    ∃ h : (Fin n → ℝ) → Fin n → ℝ, ContDiff ℝ 2 h ∧ (∀ q, ∑ l, h q l = 1) ∧
      ∀ q ∈ priceSimplex n, ∀ l, 2 * δ ≤ h q l ∧ |h q l - f q l| ≤ 10 * n * δ := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  have hcl : IsClosed (priceSimplex n) :=
    (MWG.PositiveEquilibriumTheory.isCompact_priceSimplex n).isClosed
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hcl
    (⟨fun q => f q, continuousOn_iff_continuous_domRestrict.1 hf⟩ : C(priceSimplex n, Fin n → ℝ))
  have hFf : ∀ q ∈ priceSimplex n, F q = f q := fun q hq =>
    congrArg (fun g : C(priceSimplex n, Fin n → ℝ) => g ⟨q, hq⟩) hF
  obtain ⟨g, hg, hgF, -⟩ := F.continuous.exists_contDiff_approx 2
    (ε := fun _ => δ) continuous_const fun _ => hδ
  have hg2 : ContDiff ℝ 2 g := by exact_mod_cast hg
  have hgf : ∀ q ∈ priceSimplex n, ∀ l, |g q l - f q l| ≤ δ := by
    intro q hq l
    have h1 := (dist_le_pi_dist (g q) (F q) l).trans (hgF q).le
    rwa [hFf q hq, Real.dist_eq] at h1
  set σ := 4 * n * δ with hσ
  have hσ0 : 0 < σ := by positivity
  set k : (Fin n → ℝ) → Fin n → ℝ := fun q l => g q l + (1 - ∑ j, g q j) / n with hk
  have hks : ∀ q, ∑ l, k q l = 1 := by
    intro q
    simp only [hk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  have hkc : ContDiff ℝ 2 k := contDiff_pi.2 fun l =>
    ((contDiff_pi.1 hg2) l).add ((contDiff_const.sub
      (ContDiff.sum fun j _ => (contDiff_pi.1 hg2) j)).div_const _)
  refine ⟨fun q l => (1 - σ) * k q l + σ / n, contDiff_pi.2 fun l =>
    (contDiff_const.mul ((contDiff_pi.1 hkc) l)).add contDiff_const, fun q => ?_,
    fun q hq l => ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hks, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · have h1 : |(1 - ∑ j, g q j) / n| ≤ δ := by
      have h2 : 1 - ∑ j, g q j = ∑ j, (f q j - g q j) := by
        rw [Finset.sum_sub_distrib, (hm hq).2]
      rw [h2, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
      calc |∑ j, (f q j - g q j)| ≤ ∑ j, |f q j - g q j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, δ := Finset.sum_le_sum fun j _ => by
          rw [abs_sub_comm]
          exact hgf q hq j
        _ = δ * n := by simp [mul_comm]
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 (hgf q hq l)
    have h5 := (hm hq).1 l
    have h6 : f q l ≤ 1 := by
      have := Finset.single_le_sum (f := f q) (fun l _ => (hm hq).1 l) (Finset.mem_univ l)
      rwa [(hm hq).2] at this
    have h7 : σ / n = 4 * δ := by
      rw [hσ]
      field_simp
    have hkl : k q l = g q l + (1 - ∑ j, g q j) / n := rfl
    have hk1 : -(2 * δ) ≤ k q l - f q l ∧ k q l - f q l ≤ 2 * δ := by
      rw [hkl]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    have hk2 : -(2 * δ) ≤ k q l := by linarith [hk1.1]
    have hσ1 : 0 ≤ 1 - σ := sub_nonneg.2 hδn
    rw [h7]
    have hδσ : δ ≤ 1 / 4 := by nlinarith
    constructor
    · have h8 := mul_le_mul_of_nonneg_left hk2 hσ1
      nlinarith
    · have h9 : (1 - σ) * k q l + 4 * δ - f q l = k q l - f q l + (4 * δ - σ * k q l) := by ring
      have h10 : σ * k q l ≤ σ * (3 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hk1.2]) hσ0.le
      have h11 : σ * -(2 * δ) ≤ σ * k q l := mul_le_mul_of_nonneg_left hk2 hσ0.le
      have h12 : δ ≤ n * δ := le_mul_of_one_le_left hδ.le hN
      have h13 : σ * (2 * δ) ≤ σ * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hσ0.le
      rw [h9, abs_le]
      constructor <;> nlinarith [hk1.1, hk1.2]

/-- **Equilibrium existence implies Brouwer's theorem** (Uzawa's theorem combined with a
strengthening of the Sonnenschein-Mantel-Debreu theorem; Chambers-Echenique, pp. 141-142), for
`n ≥ 1`. A map `f` of the simplex is approximated by a smooth interior one; the economy of
`excess_demand_everywhere` whose excess demand is `c (hₗ(p) / pₗ - 1)` away from the boundary has
only fixed points of `h` as normalized equilibrium prices. -/
theorem brouwer_of_equilibriumExistence (hn : 0 < n) (hex : EquilibriumExistence n) :
    BrouwerSimplex n := by
  intro f hf hm
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  have hΔc : IsCompact (priceSimplex n) :=
    MWG.PositiveEquilibriumTheory.isCompact_priceSimplex n
  -- approximate fixed points suffice
  suffices happ : ∀ ρ > 0, ∃ p ∈ priceSimplex n, ‖f p - p‖ ≤ ρ by
    obtain ⟨p₀, hp₀, -⟩ := happ 1 one_pos
    obtain ⟨p, hp, hmin⟩ := hΔc.exists_isMinOn ⟨p₀, hp₀⟩ (hf.sub continuousOn_id).norm
    refine ⟨p, hp, sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ρ hρ => ?_))⟩
    obtain ⟨q, hq, hqρ⟩ := happ ρ hρ
    rw [zero_add]
    exact (hmin hq).trans hqρ
  intro ρ hρ
  set δ := min (1 / (4 * (n : ℝ))) (ρ / (10 * n)) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : 4 * (n : ℝ) * δ ≤ 1 := by
    have := min_le_left (1 / (4 * (n : ℝ))) (ρ / (10 * n))
    rw [← hδdef, le_div_iff₀ (by positivity)] at this
    linarith
  have hδ2 : 10 * (n : ℝ) * δ ≤ ρ := by
    have := min_le_right (1 / (4 * (n : ℝ))) (ρ / (10 * n))
    rw [← hδdef, le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨h, hh, hh1, hhf⟩ := exists_smooth_interior_approx hn hf hm hδ hδ1
  have hT0 : IsClosed {q : Fin n → ℝ | ∀ l, 2 * δ ≤ q l} := by
    have : {q : Fin n → ℝ | ∀ l, 2 * δ ≤ q l} = ⋂ l, {q | 2 * δ ≤ q l} := by
      ext q
      simp
    rw [this]
    exact isClosed_iInter fun l => isClosed_le continuous_const (continuous_apply l)
  obtain ⟨χ, hχ, hχr, h0, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 2)
    (E := Fin n → ℝ) hT0 (isClosed_someCoordLe δ) (Set.disjoint_left.2 fun p hp ⟨l, hl⟩ => by
      linarith [hp l])
  have hχ2 : ContDiff ℝ 2 χ := by exact_mod_cast hχ
  have hχ01 : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1 := fun q => hχr ⟨q, rfl⟩
  set α : Fin n → ℝ := fun _ => 1 / n with hα
  have hα1 : ∑ l, α l = 1 := by
    simp only [hα, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  set E : (Fin n → ℝ) → Fin n → ℝ := fun q j => (1 - χ q) * (h q j - α j) / q j with hE
  have hEc : ContDiff ℝ 2 E := contDiff_pi.2 fun j =>
    contDiff_div_coord ((contDiff_const.sub hχ2).mul ((contDiff_pi.1 hh j).sub contDiff_const))
      hδ (fun q hq => by rw [(h1 q).1 hq, sub_self, zero_mul]) j
  have hW : ∀ p ∈ priceSimplexInt n, p ⬝ᵥ E p = 0 := by
    intro p hp
    have e : p ⬝ᵥ E p = ∑ j, (1 - χ p) * (h p j - α j) :=
      Finset.sum_congr rfl fun j _ => mul_div_cancel₀ _ (hp.1 j).ne'
    rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, hα1, hh1, sub_self, mul_zero]
  obtain ⟨c, hc, Ec, hR, hω, hval⟩ := excess_demand_everywhere hn
    (fun _ => by positivity) hα1 hEc hW
  obtain ⟨p', hpp, hz⟩ := hex Ec hR hω
  obtain ⟨ht, hp⟩ := normalize_simplex hn hpp
  set p := (∑ l, p' l)⁻¹ • p' with hpdef
  have hz' : Ec.excess p = 0 := by rw [hpdef, claim_9_0_excess_homogeneous Ec p' ht, hz]
  have hpΔ := priceSimplexInt_subset hp
  have hfix : ∀ j, (1 - χ p) * h p j + χ p * α j = p j := by
    intro j
    have h2 := hval p hp j
    rw [hz', Pi.zero_apply] at h2
    have h3 := (mul_eq_zero.1 h2.symm).resolve_left hc.ne'
    have h4 := (hp.1 j).ne'
    simp only [hE] at h3
    field_simp at h3
    linarith
  have hχ0 : χ p = 0 := by
    refine (h0 p).1 fun l => ?_
    obtain ⟨c0, c1⟩ := hχ01 p
    have h2 : 2 * δ ≤ α l := by
      simp only [hα]
      rw [le_div_iff₀ hN0]
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left (hhf p hpΔ l).1 (sub_nonneg.2 c1)
    have h4 := mul_le_mul_of_nonneg_left h2 c0
    rw [← hfix l]
    linarith
  refine ⟨p, hpΔ, (pi_norm_le_iff_of_nonneg hρ.le).2 fun l => ?_⟩
  have h2 := hfix l
  rw [hχ0, sub_zero, one_mul, zero_mul, add_zero] at h2
  have h3 := (hhf p hpΔ l).2
  rw [h2, abs_sub_comm] at h3
  exact h3.trans hδ2

/-- **Brouwer's theorem, zeros of excess demand, and equilibrium existence** (Uzawa, 1960, and the
Sonnenschein-Mantel-Debreu theorem; Chambers-Echenique, pp. 141-142). For every `n ≥ 1` the
following are equivalent, with proofs of the implications that use no fixed point theorem:
(1) every continuous map of the simplex of `ℝⁿ` into itself has a fixed point;
(2) every continuous `z` on the simplex with Walras' law has a `p` with `z(p) ≤ 0`;
(3) every exchange economy of `n` consumers with continuous, strictly convex, monotonic preferences
on `ℝⁿ₊` and strictly positive endowments has an equilibrium price. -/
theorem uzawa_smd_equivalence (hn : 0 < n) :
    [BrouwerSimplex n, ExcessZeros n, EquilibriumExistence n].TFAE := by
  tfae_have 1 ↔ 2 := uzawa_equivalence n
  tfae_have 2 → 3 := equilibriumExistence_of_excessZeros hn
  tfae_have 3 → 1 := brouwer_of_equilibriumExistence hn
  tfae_finish

/-- The equivalence with equilibrium existence needs `n ≥ 1`: for `n = 0` the simplex is empty, so
(1) fails, but the zero vector is an equilibrium price. -/
theorem uzawa_smd_zero_goods : ¬ BrouwerSimplex 0 ∧ EquilibriumExistence 0 := by
  refine ⟨fun h => ?_, fun Ec _ _ => ⟨0, fun l => l.elim0, funext fun l => l.elim0⟩⟩
  obtain ⟨p, hp, -⟩ := h id continuousOn_id fun _ h => h
  have := hp.2
  simp at this

/-- **What the Sonnenschein-Mantel-Debreu theorem of p. 130 gives by itself**: for a continuous map
`f` of the simplex into itself and a compact `K ⊆ int Δ` there is an economy of `n` consumers whose
equilibrium prices *in* `K` are the fixed points of `f` in `K`. Nothing is said about equilibrium
prices outside `K`, so this does not reduce Brouwer's theorem to equilibrium existence. -/
theorem uzawa_smd_compact {f : (Fin n → ℝ) → Fin n → ℝ} (hf : ContinuousOn f (priceSimplex n))
    (hm : Set.MapsTo f (priceSimplex n) (priceSimplex n)) {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hKS : K ⊆ priceSimplexInt n) :
    ∃ Ec : Economy (Fin n) n, (∀ i, RegularPref (Ec.pref i)) ∧
      (∀ i, StrictlyPositive (Ec.endow i)) ∧ ∀ p ∈ K, (Ec.IsEquilibriumPrice p ↔ f p = p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0,
      fun i => i.elim0, fun p hp => ?_⟩
    have := (hKS hp).2
    simp at this
  set N : (Fin n → ℝ) → Fin n → ℝ := fun p => (√(p ⬝ᵥ p))⁻¹ • p with hN
  have hNc : ContinuousOn N K :=
    ((Real.continuous_sqrt.comp continuous_dot_self).continuousOn.inv₀ fun p hp =>
      (inv_pos.1 (normalize_sphere hn (hKS hp).1).1).ne').smul continuousOn_id
  have hback : ∀ p ∈ K, (∑ l, N p l)⁻¹ • N p = p := by
    intro p hp
    have h1 := (normalize_sphere hn (hKS hp).1).1
    have h2 : ∑ l, N p l = (√(p ⬝ᵥ p))⁻¹ := by
      simp only [hN, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hKS hp).2, mul_one]
    rw [h2, hN, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
  have hNK : N '' K ⊆ priceSphereInt n := by
    rintro _ ⟨p, hp, rfl⟩
    exact (normalize_sphere hn (hKS hp).1).2
  have hsum : Continuous fun p : Fin n → ℝ => ∑ l, p l := by fun_prop
  have hMc : ContinuousOn (fun p : Fin n → ℝ => (∑ l, p l)⁻¹ • p) (N '' K) :=
    (hsum.continuousOn.inv₀ fun p hp =>
      (inv_pos.1 (normalize_simplex hn (hNK hp).1).1).ne').smul continuousOn_id
  have hKΔ := hKS.trans priceSimplexInt_subset
  obtain ⟨Ec, hR, hω, -, hval⟩ := sonnenschein_mantel_debreu_on (hK.image_of_continuousOn hNc) hNK
    (Z := fun p => uzawaZ f ((∑ l, p l)⁻¹ • p))
    ((uzawaZ_continuousOn hKΔ (hf.mono hKΔ)).comp hMc (by
      rintro _ ⟨p, hp, rfl⟩
      simp only [hback p hp]
      exact hp)) (by
      rintro _ ⟨p, hp, rfl⟩
      simp only [hback p hp]
      rw [hN, smul_dotProduct, uzawaZ_walras f (hKΔ hp), smul_zero])
  refine ⟨Ec, hR, hω, fun p hp => ?_⟩
  have h1 : Ec.excess p = uzawaZ f p := by
    rw [← claim_9_0_excess_homogeneous Ec p (normalize_sphere hn (hKS hp).1).1]
    have h2 := hval ⟨p, hp, rfl⟩
    simp only [hback p hp] at h2
    exact h2
  rw [Economy.IsEquilibriumPrice, h1, (uzawaZ_nonpos_iff (hKΔ hp) (hm (hKΔ hp))).2]
  exact ⟨fun h => h.2, fun h => ⟨(hKS hp).1, h⟩⟩

/-! ### The three statements are true -/

/-- All three statements hold for `n ≥ 1`, by Brouwer's theorem in the library `LeanEconomics`. -/
theorem uzawa_all_true (hn : 0 < n) :
    BrouwerSimplex n ∧ ExcessZeros n ∧ EquilibriumExistence n := by
  have h1 : BrouwerSimplex n := fun f hf hm => by
    obtain ⟨b, hb⟩ := simplexInt_nonempty hn
    exact LeanEconomics.FixedPoint.brouwer
      (MWG.PositiveEquilibriumTheory.isCompact_priceSimplex n)
      (MWG.PositiveEquilibriumTheory.convex_priceSimplex n)
      ⟨b, priceSimplexInt_subset hb⟩ hf hm
  exact ⟨h1, excessZeros_of_brouwer h1,
    equilibriumExistence_of_excessZeros hn (excessZeros_of_brouwer h1)⟩

/-- **The empty set is not an equilibrium price set** (compare Chambers-Echenique, pp. 132 and 141,
"any compact set"): an economy of `n ≥ 1` consumers with continuous, strictly convex, monotonic
preferences and strictly positive endowments has an equilibrium price in `S`. -/
theorem mas_colell_empty_false (hn : 0 < n) :
    ¬ ∃ Ec : Economy (Fin n) n, (∀ i, RegularPref (Ec.pref i)) ∧
      (∀ i, StrictlyPositive (Ec.endow i)) ∧
        {p | p ∈ priceSphere n ∧ Ec.IsEquilibriumPrice p} = ∅ := by
  rintro ⟨Ec, hR, hω, he⟩
  obtain ⟨p, hp, hz⟩ := (uzawa_all_true hn).2.2 Ec hR hω
  obtain ⟨ht, hS⟩ := normalize_sphere hn hp
  have h1 : (√(p ⬝ᵥ p))⁻¹ • p ∈ {p | p ∈ priceSphere n ∧ Ec.IsEquilibriumPrice p} :=
    ⟨priceSphereInt_subset hS, hS.1, by rw [claim_9_0_excess_homogeneous Ec p ht, hz]⟩
  rw [he] at h1
  exact h1

/-- **The equilibrium price sets are exactly the nonempty compact subsets of `int S`**, for
economies of `n ≥ 1` consumers with continuous, strictly convex, monotonic preferences and strictly
positive endowments (Mas-Colell, 1977; Chambers-Echenique, pp. 132 and 141). -/
theorem mas_colell_iff (hn : 0 < n) (K : Set (Fin n → ℝ)) :
    (∃ Ec : Economy (Fin n) n, (∀ i, RegularPref (Ec.pref i)) ∧
      (∀ i, StrictlyPositive (Ec.endow i)) ∧
        {p | p ∈ priceSphere n ∧ Ec.IsEquilibriumPrice p} = K) ↔
      IsCompact K ∧ K.Nonempty ∧ K ⊆ priceSphereInt n := by
  constructor
  · rintro ⟨Ec, hR, hω, rfl⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨h1, h2⟩ := equilibrium_set_isCompact hR hω
    exact ⟨h1, Set.nonempty_iff_ne_empty.2 fun h =>
      mas_colell_empty_false hn ⟨Ec, hR, hω, h⟩, h2⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨Ec, hR, hω, h, -⟩ := mas_colell_equilibrium_set h1 h2 h3
    exact ⟨Ec, hR, hω, h⟩

end CE.CitedResults
