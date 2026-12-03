/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.DifferentialPrerequisites
import EfficiencyAndCore.Redistribution

/-!
# The coalition in the differential alternative proof

Kreps I, pp. 378–379. Remove one copy of an overcompensated type and divide its net
trade equally among everyone remaining. Taylor's theorem supplies strict improvement
for sufficiently large replicas. Feasibility permits disposal, as in the main chapter.
The construction adapts MWG Chapter 18 `DebreuScarfSpecial.lean` at commit `1d3b13b`.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- Exact coalition arithmetic: all copies except one type `j` consume their original
bundles plus an equal share of that excluded consumer's net trade. -/
theorem differential_coalition_blocks [DecidableEq H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k) (j : H) {N : ℕ} (hN : 1 ≤ N)
    (hD : (N : ℝ) * Fintype.card H - 1 ≠ 0) {x : H → Fin k → ℝ}
    (hx : SociallyFeasible E x)
    (hm : ∀ h, x h + ((N : ℝ) * Fintype.card H - 1)⁻¹ •
      (x j - E.endowment j) ∈ nonnegOrthant k)
    (hg : ∀ h, E.utility h (x h) < E.utility h
      (x h + ((N : ℝ) * Fintype.card H - 1)⁻¹ • (x j - E.endowment j))) :
    Blocks (replica E N) (fun _ => Empty.elim) (Finset.univ.erase (j, ⟨0, hN⟩))
      (typeAllocation x N) := by
  classical
  let S := Finset.univ.erase ((j, ⟨0, hN⟩) : H × Fin N)
  have hcoal : ∀ f : H → Fin k → ℝ, (∑ i ∈ S, f i.1) =
      ∑ h, ((N : ℝ) - if h = j then 1 else 0) • f h := by
    intro f
    have h1 := Finset.add_sum_erase Finset.univ (fun i : H × Fin N => f i.1)
      (Finset.mem_univ (j, ⟨0, hN⟩))
    have h2 : ∑ i : H × Fin N, f i.1 = (N : ℝ) • ∑ h, f h := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← h2, ← h1]
    change (∑ i ∈ S, f i.1) = _
    abel
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hH : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨j⟩
    have hHN : 1 ≤ Fintype.card H * N := Nat.mul_pos hH hN
    by_contra hn
    have he : Fintype.card H * N = 1 := by omega
    have he' : (Fintype.card H : ℝ) * N = 1 := by exact_mod_cast he
    exact hD (by nlinarith)
  let y : H → Fin k → ℝ := fun h => x h + ((N : ℝ) * Fintype.card H - 1)⁻¹ •
    (x j - E.endowment j)
  obtain ⟨i₀, hi₀⟩ := hSne
  refine ⟨⟨i₀, hi₀⟩, (fun i => y i.1), ?_, fun i _ => (hg i.1).le, i₀, hi₀, hg i₀.1⟩
  apply (exchangeCoalitionFeasible_iff _ _ _).mpr
  refine ⟨fun i _ => (hX i.1).symm ▸ hm i.1, fun l => ?_⟩
  have hid := special_coalition_identity j N (x := x) (ω := E.endowment)
    (y := (∑ h, x h) - ∑ h, E.endowment h) (by abel) hD
  rw [← hcoal, ← hcoal] at hid
  have hid' := congrFun hid l
  simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hid'
  obtain ⟨z, _, hc⟩ := hx.2
  have hle : ∑ h, x h l ≤ ∑ h, E.endowment h l := by simpa using hc l
  have hn := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    (sub_nonpos.mpr hle)
  change (∑ i ∈ S, y i.1 l) ≤ ∑ i ∈ S, E.endowment i.1 l
  dsimp only [y]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linarith

/-- The literal large-replica blocking construction of pp. 378–379, derived from positive
directional derivatives and interior consumption, with no assumed improvement conclusion. -/
theorem differential_large_replica [DecidableEq H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    {x : H → Fin k → ℝ} (hx : SociallyFeasible E x) (hpos : ∀ h i, 0 < x h i)
    (j : H) (u' : H → (Fin k → ℝ) →L[ℝ] ℝ)
    (hd : ∀ h, HasFDerivAt (E.utility h) (u' h) (x h))
    (hg : ∀ h, 0 < u' h (x j - E.endowment j)) :
    ∃ N : ℕ, ∃ hN : 1 ≤ N,
      Blocks (replica E N) (fun _ => Empty.elim) (Finset.univ.erase (j, ⟨0, hN⟩))
        (typeAllocation x N) := by
  classical
  have hTay := fun h => exercise_18_B_4 (hd h) (hg h)
  choose abar habar hgt using hTay
  have hne : (Finset.univ : Finset H).Nonempty := ⟨j, Finset.mem_univ _⟩
  let A := Finset.univ.inf' hne abar
  have hA0 : 0 < A := (Finset.lt_inf'_iff hne).mpr fun h _ => habar h
  have hAle : ∀ h, A ≤ abar h := fun h => Finset.inf'_le _ (Finset.mem_univ h)
  obtain ⟨N₀, hN₀⟩ := special_nonneg_eventually (ω := E.endowment) j hpos
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / A)
  let N := max (max N₀ 2) (M + 2)
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNM : M + 2 ≤ N := le_max_right _ _
  have hH : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  have hDge : (N : ℝ) - 1 ≤ (N : ℝ) * Fintype.card H - 1 := by
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hNM' : (M : ℝ) + 2 ≤ N := by exact_mod_cast hNM
  have hD0 : 0 < (N : ℝ) * Fintype.card H - 1 := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hDA : ((N : ℝ) * Fintype.card H - 1)⁻¹ < A := by
    rw [inv_lt_comm₀ hD0 hA0]
    have : 1 / A = A⁻¹ := one_div A
    linarith
  refine ⟨N, le_trans one_le_two hN2,
    differential_coalition_blocks hX j (le_trans one_le_two hN2) hD0.ne' hx
      (hN₀ N (le_trans (le_max_left _ _) (le_max_left _ _))) (fun h => ?_)⟩
  exact hgt h _ (inv_pos.mpr hD0) (hDA.trans_le (hAle h))

/-- Every fixed direction remains feasible for a short interval at an interior bundle. -/
theorem interior_direction_feasible {x : Fin k → ℝ} (hx : ∀ i, 0 < x i) (v : Fin k → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → x + t • v ∈ nonnegOrthant k := by
  have ho : IsOpen {t : ℝ | ∀ i, 0 < (x + t • v) i} := by
    have he : {t : ℝ | ∀ i, 0 < (x + t • v) i} =
        ⋂ i, {t : ℝ | 0 < (x + t • v) i} := by ext t; simp
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho 0 (by simpa using hx)
  refine ⟨δ, hδ, fun t ht htd i => (hb ?_ i).le⟩
  simpa [Real.dist_eq, abs_of_pos ht] using htd

/-- At an interior budget optimum, the utility derivative annihilates every zero-cost direction. -/
theorem optimal_derivative_kernel {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) →L[ℝ] ℝ}
    {x p : Fin k → ℝ} (hd : HasFDerivAt u g x) (hx : ∀ i, 0 < x i)
    (ho : ∀ y ∈ nonnegOrthant k, p ⬝ᵥ y ≤ p ⬝ᵥ x → u y ≤ u x)
    {v : Fin k → ℝ} (hv : p ⬝ᵥ v = 0) : g v = 0 := by
  have hnonpos : ∀ w : Fin k → ℝ, p ⬝ᵥ w = 0 → g w ≤ 0 := by
    intro w hw
    by_contra hn
    obtain ⟨a, ha, hgain⟩ := exercise_18_B_4 hd (lt_of_not_ge hn)
    obtain ⟨b, hb, hfeas⟩ := interior_direction_feasible hx w
    let t := min a b / 2
    have ht : 0 < t := half_pos (lt_min ha hb)
    have hta : t < a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _)
    have htb : t < b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)
    have hcost : p ⬝ᵥ (x + t • w) ≤ p ⬝ᵥ x := by
      simp [dotProduct_add, dotProduct_smul, hw]
    exact (not_lt_of_ge (ho _ (hfeas t ht htb) hcost)) (hgain t ht hta)
  have h1 := hnonpos v hv
  have h2 := hnonpos (-v) (by simp [hv])
  rw [map_neg] at h2
  linarith

/-- Strictly positive marginal utilities force positive prices and the common-price
first-order condition at an interior optimum. No multiplier conclusion is assumed. -/
theorem interior_optimal_marginals {u : (Fin k → ℝ) → ℝ}
    {g : (Fin k → ℝ) →L[ℝ] ℝ} {x p : Fin k → ℝ} (j : Fin k)
    (hd : HasFDerivAt u g x) (hx : ∀ i, 0 < x i) (hp : 0 ≤ p)
    (hg : ∀ i, 0 < g (Pi.single i 1))
    (ho : ∀ y ∈ nonnegOrthant k, p ⬝ᵥ y ≤ p ⬝ᵥ x → u y ≤ u x) :
    (∀ i, 0 < p i) ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ v, g v = μ * (p ⬝ᵥ v) := by
  have hpos : ∀ i, 0 < p i := by
    intro i
    by_contra hn
    have hi : p i = 0 := le_antisymm (le_of_not_gt hn) (hp i)
    have hh := optimal_derivative_kernel hd hx ho (v := Pi.single i 1) (by simp [hi])
    linarith [hg i]
  refine ⟨hpos, g (Pi.single j 1) / p j, div_pos (hg j) (hpos j), fun v => ?_⟩
  have hz : p ⬝ᵥ (v - (p ⬝ᵥ v / p j) • Pi.single j 1) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
      div_mul_cancel₀ _ (hpos j).ne', sub_self]
  have hh := optimal_derivative_kernel hd hx ho hz
  rw [map_sub, map_smul, smul_eq_mul] at hh
  calc g v = (p ⬝ᵥ v / p j) * g (Pi.single j 1) := sub_eq_zero.mp hh
    _ = (g (Pi.single j 1) / p j) * (p ⬝ᵥ v) := by ring

/-- Pareto efficiency, convex preferences and the chapter's regularity assumptions derive
common marginal-utility prices at an interior allocation. Multipliers and prices are outputs. -/
theorem efficient_common_marginals [Nonempty H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hconv : ∀ h, ClassicalDemand.PrefConvex (E.consumption h)
      (ClassicalDemand.utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hpe : ParetoEfficient E x) (hpos : ∀ h i, 0 < x h i)
    (j : Fin k) (u' : H → (Fin k → ℝ) →L[ℝ] ℝ)
    (hd : ∀ h, HasFDerivAt (E.utility h) (u' h) (x h))
    (hg : ∀ h i, 0 < u' h (Pi.single i 1)) :
    ∃ p : Fin k → ℝ, (∀ i, 0 < p i) ∧
      (∑ h, p ⬝ᵥ x h) = (∑ h, p ⬝ᵥ E.endowment h) ∧
      (∀ h y, y ∈ E.consumption h → p ⬝ᵥ y ≤ p ⬝ᵥ x h →
        E.utility h y ≤ E.utility h (x h)) ∧
      ∃ μ : H → ℝ, (∀ h, 0 < μ h) ∧ ∀ h v, u' h v = μ h * (p ⬝ᵥ v) := by
  obtain ⟨p, z, hpne, hp, _, _, _, hs, htotal⟩ :=
    efficient_supporting_prices (E := E) (fun f => nomatch f) hconv hu hpe
  have ho : ∀ h y, y ∈ E.consumption h → p ⬝ᵥ y ≤ p ⬝ᵥ x h →
      E.utility h y ≤ E.utility h (x h) := by
    intro h y hy hb
    by_contra hn
    have hbetter : E.utility h (x h) < E.utility h y := lt_of_not_ge hn
    obtain ⟨a, ha0, ha1, hau⟩ := scale_down_improvement (hX h ▸ hc h) (hX h ▸ hy) hbetter
    have ham : a • y ∈ E.consumption h := by
      rw [hX h]
      exact fun i => mul_nonneg ha0.le ((hX h ▸ hy) i)
    have hv := hs h (a • y) ham hau
    have hcost := positive_bundle_value hp hpne (hpos h)
    rw [dotProduct_smul, smul_eq_mul] at hv
    nlinarith
  have hmarg : ∀ h, (∀ i, 0 < p i) ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ v, u' h v = μ * (p ⬝ᵥ v) := by
    intro h
    exact interior_optimal_marginals j (hd h) (hpos h) hp (hg h)
      (fun y hy hb => ho h y ((hX h).symm ▸ hy) hb)
  have hprices := (hmarg (Classical.arbitrary H)).1
  choose μ hμ hrep using fun h => (hmarg h).2
  exact ⟨p, hprices, by simpa using htotal, ho, μ, hμ, hrep⟩

/-- **Differential alternative proof, pp. 378–379:** at an interior efficient allocation,
strictly positive marginal utilities and all replica-core constraints force the common
marginal-utility prices to support the original endowments. The excluded-consumer coalition
is constructed by `differential_large_replica`, not assumed. -/
theorem differential_core_convergence [Nonempty H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hconv : ∀ h, ClassicalDemand.PrefConvex (E.consumption h)
      (ClassicalDemand.utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hpe : ParetoEfficient E x) (hpos : ∀ h i, 0 < x h i)
    (j : Fin k) (u' : H → (Fin k → ℝ) →L[ℝ] ℝ)
    (hd : ∀ h, HasFDerivAt (E.utility h) (u' h) (x h))
    (hg : ∀ h i, 0 < u' h (Pi.single i 1))
    (hx : ∀ N, 1 ≤ N → ExchangeCore (replica E N) (typeAllocation x N)) :
    ∃ p : Fin k → ℝ, (∀ i, 0 < p i) ∧ WalrasianEquilibrium E p x Empty.elim := by
  classical
  obtain ⟨p, hp, htotal, ho, μ, hμ, hrep⟩ :=
    efficient_common_marginals hX hc hconv hu hpe hpos j u' hd hg
  have hbud : ∀ h, p ⬝ᵥ x h ≤ p ⬝ᵥ E.endowment h := by
    intro h
    by_contra hn
    have hfav : 0 < p ⬝ᵥ (x h - E.endowment h) := by
      rw [dotProduct_sub]
      linarith
    have hgain : ∀ h', 0 < u' h' (x h - E.endowment h) := by
      intro h'
      rw [hrep]
      exact mul_pos (hμ h') hfav
    obtain ⟨N, hN, hb⟩ := differential_large_replica hX hpe.1 hpos h u' hd hgain
    exact (hx N hN).2 _ hb
  have hrev : ∀ h, p ⬝ᵥ E.endowment h ≤ p ⬝ᵥ x h :=
    budgets_of_aggregate hbud htotal.ge
  refine ⟨p, hp, hpe.1.1, ?_, ?_, (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro h
    simpa [wealth] using hbud h
  · intro h y hy hb
    apply ho h y hy
    exact (by simpa [wealth] using hb : p ⬝ᵥ y ≤ p ⬝ᵥ E.endowment h).trans (hrev h)
  · obtain ⟨z, _, hclear⟩ := hpe.1.2
    simpa using hclear

end Kreps.EfficiencyAndCore
