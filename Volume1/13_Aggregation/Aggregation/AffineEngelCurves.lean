/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.ConsumerChoice.Aggregation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Distribution independence and affine Engel curves

Kreps I, equation (13.1) and the argument on pp. 312–313. On a product of open
convex income ranges, distribution-independent aggregate demand forces all
individual Engel curves to be affine with a common slope. At least two consumers
are needed. The derivative equality is derived from feasible income transfers;
neither equal derivatives nor affinity is assumed. The converse, vector-valued
form, Walras normalization and zero-income-limit intercept are also proved.

Prices are held fixed in this local argument, so the resulting coefficients may
depend on prices. The product/convex-domain hypotheses make explicit the local
connected region on which the argument applies; no global assertion across
disconnected domains is made. Problem 13.2's integrability and Gorman indirect
utility characterization are separate obligations.
-/

namespace Kreps.Aggregation
open Filter Topology

/-- A transfer preserving total income and aggregate demand equates the two marginal demands. -/
theorem transfer_invariance_derivatives {f g : ℝ → ℝ} {A B : Set ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hf : DifferentiableOn ℝ f A)
    (hg : DifferentiableOn ℝ g B)
    (hinv : ∀ x ∈ A, ∀ y ∈ B, ∀ t, x + t ∈ A → y - t ∈ B →
      f (x + t) + g (y - t) = f x + g y)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ B) : deriv f x = deriv g y := by
  have hdf := (hf x hx).differentiableAt (hA.mem_nhds hx) |>.hasDerivAt
  have hdg := (hg y hy).differentiableAt (hB.mem_nhds hy) |>.hasDerivAt
  have hxmap : HasDerivAt (fun t : ℝ => x + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have hymap : HasDerivAt (fun t : ℝ => y - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub y
  have hpath : HasDerivAt (fun t => f (x + t) + g (y - t))
      (deriv f x - deriv g y) 0 := by
    have hdg' : HasDerivAt g (deriv g y) (y - 0) := by simpa using hdg
    have hdf' : HasDerivAt f (deriv f x) (x + 0) := by simpa using hdf
    convert (hdf'.comp 0 hxmap).add (hdg'.comp 0 hymap) using 1
    · rfl
    · ring
  have heq : (fun t => f (x + t) + g (y - t)) =ᶠ[𝓝 0] fun _ => f x + g y := by
    have hxa : ∀ᶠ t : ℝ in 𝓝 0, x + t ∈ A :=
      hxmap.continuousAt.eventually (by simpa using hA.mem_nhds hx)
    have hyb : ∀ᶠ t : ℝ in 𝓝 0, y - t ∈ B :=
      hymap.continuousAt.eventually (by simpa using hB.mem_nhds hy)
    filter_upwards [hxa, hyb] with t ht ht'
    exact hinv x hx y hy t ht ht'
  have hc : HasDerivAt (fun t => f (x + t) + g (y - t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (f x + g y)).congr_of_eventuallyEq heq
  have h := hpath.unique hc
  linarith

/-- A constant derivative on an open convex income range integrates to the affine formula. -/
theorem affine_of_constant_derivative {f : ℝ → ℝ} {A : Set ℝ} {b : ℝ}
    (hA : IsOpen A) (hAc : Convex ℝ A) (hf : DifferentiableOn ℝ f A)
    (hb : ∀ x ∈ A, deriv f x = b) {x0 : ℝ} (hx0 : x0 ∈ A) :
    ∀ x ∈ A, f x = (f x0 - b * x0) + b * x := by
  have hd : DifferentiableOn ℝ (fun x => f x - b * x) A :=
    hf.sub (differentiable_id.const_mul b).differentiableOn
  have hz : ∀ x ∈ A, deriv (fun x => f x - b * x) x = 0 := by
    intro x hx
    have hh := ((hf x hx).differentiableAt (hA.mem_nhds hx)).hasDerivAt
    have h := hh.sub ((hasDerivAt_id x).const_mul b)
    change deriv (f - fun x => b * x) x = 0
    simpa [hb x hx] using h.deriv
  intro x hx
  have h := hA.is_const_of_deriv_eq_zero hAc.isPreconnected hd hz hx hx0
  linarith

/-- Two consumers with transfer-invariant aggregate demand have affine Engel curves with a
common slope. -/
theorem two_consumer_affine {f g : ℝ → ℝ} {A B : Set ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hcA : Convex ℝ A) (hcB : Convex ℝ B)
    (hf : DifferentiableOn ℝ f A) (hg : DifferentiableOn ℝ g B)
    (hinv : ∀ x ∈ A, ∀ y ∈ B, ∀ t, x + t ∈ A → y - t ∈ B →
      f (x + t) + g (y - t) = f x + g y)
    {x0 y0 : ℝ} (hx0 : x0 ∈ A) (hy0 : y0 ∈ B) :
    ∃ a c b : ℝ, (∀ x ∈ A, f x = a + b * x) ∧ (∀ y ∈ B, g y = c + b * y) := by
  let b := deriv g y0
  have hfb : ∀ x ∈ A, deriv f x = b :=
    fun x hx => transfer_invariance_derivatives hA hB hf hg hinv hx hy0
  have hgb : ∀ y ∈ B, deriv g y = b := by
    intro y hy
    exact (transfer_invariance_derivatives hA hB hf hg hinv hx0 hy).symm.trans (hfb x0 hx0)
  exact ⟨f x0 - b * x0, g y0 - b * y0, b,
    affine_of_constant_derivative hA hcA hf hfb hx0,
    affine_of_constant_derivative hB hcB hg hgb hy0⟩

/-- At fixed prices, aggregate scalar demand depends only on total income within the specified
income ranges. -/
def DistributionIndependent {ι : Type*} [Fintype ι] (d : ι → ℝ → ℝ) (A : ι → Set ℝ) :
    Prop := ∀ y z : ι → ℝ, (∀ i, y i ∈ A i) → (∀ i, z i ∈ A i) →
      (∑ i, y i) = (∑ i, z i) → (∑ i, d i (y i)) = ∑ i, d i (z i)

/-- Changing one consumer's income changes aggregate demand by exactly that consumer's demand
difference. -/
theorem sum_demand_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ → ℝ) (y : ι → ℝ)
    (i : ι) (t : ℝ) :
    (∑ j, d j (Function.update y i t j)) = (∑ j, d j (y j)) - d i (y i) + d i t := by
  classical
  have he : (fun j => d j (Function.update y i t j)) =
      Function.update (fun j => d j (y j)) i (d i t) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ _)]
  rw [Finset.sdiff_singleton_eq_erase]
  have h := Finset.sum_erase_add Finset.univ (fun j => d j (y j)) (Finset.mem_univ i)
  linarith

/-- Changing two incomes changes only their two contributions to aggregate demand. -/
theorem sum_demand_two_updates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ → ℝ) (θ : ι → ℝ)
    {i j : ι} (hij : i ≠ j) (x y : ℝ) :
    (∑ h, d h (Function.update (Function.update θ i x) j y h)) =
      (∑ h, d h (θ h)) - d i (θ i) - d j (θ j) + d i x + d j y := by
  classical
  rw [sum_demand_update, sum_demand_update, Function.update_of_ne hij.symm]
  ring

/-- Full distribution independence implies the pairwise income-transfer equation inside the
product domain. -/
theorem distribution_pair_transfer {ι : Type*} [Fintype ι]
    {d : ι → ℝ → ℝ} {A : ι → Set ℝ} (hd : DistributionIndependent d A)
    {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ A i) {i j : ι} (hij : i ≠ j)
    {x y t : ℝ} (hx : x ∈ A i) (hy : y ∈ A j)
    (hxt : x + t ∈ A i) (hyt : y - t ∈ A j) :
    d i (x + t) + d j (y - t) = d i x + d j y := by
  classical
  let v := Function.update (Function.update θ i x) j y
  let w := Function.update (Function.update θ i (x + t)) j (y - t)
  have hv : ∀ h, v h ∈ A h := by
    intro h
    by_cases hj : h = j
    · subst h
      simpa [v] using hy
    by_cases hi : h = i
    · subst h
      simpa [v, hij] using hx
    · simpa [v, Function.update_of_ne hj, Function.update_of_ne hi] using hθ h
  have hw : ∀ h, w h ∈ A h := by
    intro h
    by_cases hj : h = j
    · subst h
      simpa [w] using hyt
    by_cases hi : h = i
    · subst h
      simpa [w, hij] using hxt
    · simpa [w, Function.update_of_ne hj, Function.update_of_ne hi] using hθ h
  have he : (∑ h, v h) = ∑ h, w h := by
    have h1 := sum_demand_two_updates (fun _ z => z) θ hij x y
    have h2 := sum_demand_two_updates (fun _ z => z) θ hij (x + t) (y - t)
    dsimp [v, w]
    linarith
  have h := hd v w hv hw he
  have h1 := sum_demand_two_updates d θ hij x y
  have h2 := sum_demand_two_updates d θ hij (x + t) (y - t)
  dsimp [v, w] at h
  linarith

/-- Equation (13.1), p. 312: for at least two consumers, primitive distribution independence
forces affine Engel curves with a common slope on the open convex ranges. -/
theorem distribution_independent_affine {ι : Type*} [Fintype ι] [Nontrivial ι]
    {d : ι → ℝ → ℝ} {A : ι → Set ℝ} (hA : ∀ i, IsOpen (A i))
    (hc : ∀ i, Convex ℝ (A i)) (hd : ∀ i, DifferentiableOn ℝ (d i) (A i))
    (hinv : DistributionIndependent d A) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ A i) :
    ∃ a : ι → ℝ, ∃ b : ℝ, ∀ i x, x ∈ A i → d i x = a i + b * x := by
  obtain ⟨i0, j0, hij⟩ := exists_pair_ne ι
  have hp : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, deriv (d i) x = deriv (d j) y := by
    intro i j hne x hx y hy
    apply transfer_invariance_derivatives (hA i) (hA j) (hd i) (hd j) ?_ hx hy
    intro s hs t ht z hz hz'
    exact distribution_pair_transfer hinv hθ hne hs ht hz hz'
  let b := deriv (d j0) (θ j0)
  have he : ∀ i x, x ∈ A i → deriv (d i) x = b := by
    intro i x hx
    by_cases hi : i = j0
    · subst i
      exact (hp i0 j0 hij (θ i0) (hθ i0) x hx).symm.trans
        (hp i0 j0 hij (θ i0) (hθ i0) (θ j0) (hθ j0))
    · exact hp i j0 hi x hx (θ j0) (hθ j0)
  exact ⟨fun i => d i (θ i) - b * θ i, b, fun i =>
    affine_of_constant_derivative (hA i) (hc i) (hd i) (he i) (hθ i)⟩

/-- The converse on p. 312: common affine slopes make aggregate demand independent of income
distribution. -/
theorem affine_distribution_independent {ι : Type*} [Fintype ι]
    {d : ι → ℝ → ℝ} {A : ι → Set ℝ} {a : ι → ℝ} {b : ℝ}
    (hd : ∀ i x, x ∈ A i → d i x = a i + b * x) : DistributionIndependent d A := by
  intro y z hy hz hsum
  simp only [hd _ _ (hy _), hd _ _ (hz _), Finset.sum_add_distrib, ← Finset.mul_sum, hsum]

/-- The commodity-vector form of equation (13.1), with consumer-specific intercepts and a common
slope vector. -/
theorem distribution_independent_vector_affine {ι : Type*} [Fintype ι] [Nontrivial ι]
    {k : ℕ} {d : ι → ℝ → Fin k → ℝ} {A : ι → Set ℝ}
    (hA : ∀ i, IsOpen (A i)) (hc : ∀ i, Convex ℝ (A i))
    (hd : ∀ i j, DifferentiableOn ℝ (fun y => d i y j) (A i))
    (hinv : ∀ y z : ι → ℝ, (∀ i, y i ∈ A i) → (∀ i, z i ∈ A i) →
      (∑ i, y i) = (∑ i, z i) → (∑ i, d i (y i)) = ∑ i, d i (z i))
    {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ A i) :
    ∃ a : ι → Fin k → ℝ, ∃ b : Fin k → ℝ, ∀ i y, y ∈ A i → d i y = a i + y • b := by
  have he : ∀ j : Fin k, ∃ a : ι → ℝ, ∃ b : ℝ,
      ∀ i y, y ∈ A i → d i y j = a i + b * y := by
    intro j
    apply distribution_independent_affine hA hc (fun i => hd i j) ?_ hθ
    intro y z hy hz hsum
    simpa only [Finset.sum_apply] using congrFun (hinv y z hy hz hsum) j
  choose a b hab using he
  refine ⟨fun i j => a j i, b, fun i y hy => ?_⟩
  funext j
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hab j i y hy

/-- Walras' law forces the common slope to cost one and each affine intercept to cost zero. -/
theorem affine_walras_slope {k : ℕ} {d : ℝ → Fin k → ℝ} {A : Set ℝ}
    {p a b : Fin k → ℝ} (hA : IsOpen A) {x0 : ℝ} (hx0 : x0 ∈ A)
    (hd : ∀ y ∈ A, d y = a + y • b) (hW : ∀ y ∈ A, p ⬝ᵥ d y = y) :
    p ⬝ᵥ b = 1 ∧ p ⬝ᵥ a = 0 := by
  have he : (fun y : ℝ => p ⬝ᵥ a + y * (p ⬝ᵥ b)) =ᶠ[𝓝 x0] fun y => y := by
    filter_upwards [hA.mem_nhds hx0] with y hy
    have h := hW y hy
    rw [hd y hy, dotProduct_add, dotProduct_smul, smul_eq_mul] at h
    exact h
  have hd1 := ((hasDerivAt_id x0).mul_const (p ⬝ᵥ b)).const_add (p ⬝ᵥ a)
  have hd2 := (hasDerivAt_id x0).congr_of_eventuallyEq he
  have hb : p ⬝ᵥ b = 1 := by simpa using hd1.unique hd2
  refine ⟨hb, ?_⟩
  have h := hW x0 hx0
  rw [hd x0 hx0, dotProduct_add, dotProduct_smul, smul_eq_mul, hb, mul_one] at h
  linarith

/-- If the affine formula holds for all positive incomes and demand tends to zero at zero
income, its intercept vanishes. -/
theorem affine_zero_limit_intercept {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ y : ℝ, 0 < y → f y = a + b * y)
    (hzero : Tendsto f (𝓝[>] 0) (𝓝 0)) : a = 0 := by
  have ha : Tendsto (fun y : ℝ => a + b * y) (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous (fun y : ℝ => a + b * y) := by fun_prop
    simpa using hc.continuousWithinAt.tendsto (s := Set.Ioi (0 : ℝ)) (x := 0)
  have he : f =ᶠ[𝓝[>] 0] fun y => a + b * y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hf y hy
  exact tendsto_nhds_unique ha (hzero.congr' he)

end Kreps.Aggregation
