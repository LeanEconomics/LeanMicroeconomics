/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.CorrelationLimits
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Full extraction in Bayesian-Nash equilibrium

Krishna, *Auction Theory*, chapter notes to Chapter 10, p. 154: Crémer and McLean (1988) extract the
surplus in Bayesian-Nash equilibrium. The condition on beliefs is weaker than full rank, and the
single crossing condition is not needed.

* `ConvexlyIndependent`: no row of `Π_i` is an average of the other rows.
  `convexlyIndependent_of_rank`: full row rank implies this.
* `exists_penalty`: a payment `c(x_{-i})` that is zero on average for one signal and positive on
  average for the others.
* `cremer_mcLean_bayesian`: every allocation rule can be carried out in a Bayesian-Nash equilibrium
  with zero expected payoffs. `cremer_mcLean_bayesian_revenue`: with an efficient rule the seller
  earns the expected highest value.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  {P : SignalLaw X}

variable (P) in
/-- No row of the matrix `Π_i` is a convex combination of the other rows. -/
def ConvexlyIndependent (i : ι) : Prop :=
  ∀ s, P.beliefs i s ∉ convexHull ℝ (P.beliefs i '' {z | z ≠ s})

/-- Full row rank implies that no row is a convex combination of the others. -/
theorem convexlyIndependent_of_rank {i : ι} (h : (P.beliefs i).rank = Fintype.card (X i)) :
    ConvexlyIndependent P i := by
  classical
  intro s hs
  obtain ⟨c, hc⟩ := exists_lottery h fun t => if t = s then 1 else 0
  let f : (OthersSignals X i → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ c
  have hf : ∀ g, f g = ∑ y, g y * c y := fun g => rfl
  have hsub : convexHull ℝ (P.beliefs i '' {z | z ≠ s}) ⊆ {g | f g = 0} := by
    refine convexHull_min ?_ (convex_hyperplane f.isLinear 0)
    rintro _ ⟨z, hz, rfl⟩
    change f _ = 0
    rw [hf, hc]
    exact ite_eq_right hz
  have h1 : f (P.beliefs i s) = 0 := hsub hs
  rw [hf, hc, ite_eq_left rfl] at h1
  exact one_ne_zero h1

/-- **A payment that punishes false reports of `s`.** If the row of `s` is not a convex combination
of the other rows, there are payments `c(x_{-i})` with expected value zero for a buyer with the
signal `s` and positive expected value for every other signal. -/
theorem exists_penalty {i : ι} (hpos : ∀ s, 0 < P.marginal i s) (h : ConvexlyIndependent P i)
    (s : X i) : ∃ c : OthersSignals X i → ℝ, ∑ y, P.beliefs i s y * c y = 0 ∧
      ∀ z, z ≠ s → 0 < ∑ y, P.beliefs i z y * c y := by
  classical
  have hfin : (P.beliefs i '' {z | z ≠ s}).Finite := (Set.toFinite _).image _
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed (h s)
  let e : OthersSignals X i → ℝ := fun y => f fun y' => if y = y' then 1 else 0
  have hf : ∀ g : OthersSignals X i → ℝ, f g = ∑ y, g y * e y := fun g =>
    f.toLinearMap.pi_apply_eq_sum_univ g
  have hsum : ∀ z, ∑ y, P.beliefs i z y * (e y - f (P.beliefs i s)) =
      f (P.beliefs i z) - f (P.beliefs i s) := by
    intro z
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_beliefs (hpos z).ne', one_mul, ← hf]
  refine ⟨fun y => e y - f (P.beliefs i s), by rw [hsum, sub_self], fun z hz => ?_⟩
  rw [hsum]
  linarith [h2 _ (subset_convexHull ℝ _ ⟨z, hz, rfl⟩)]

/-- **Crémer and McLean (1988)** (see Krishna, p. 154). Let all signals have positive probability,
and let no row of any matrix of beliefs be a convex combination of the other rows. Then for all
values `v` and every allocation rule `Q` there is a direct mechanism with allocation `Q` in which
truth-telling is a Bayesian-Nash equilibrium and all expected payoffs are zero. -/
theorem cremer_mcLean_bayesian (hpos : ∀ i s, 0 < P.marginal i s)
    (h : ∀ i, ConvexlyIndependent P i) (v : ι → (∀ j, X j) → ℝ) (Q : (∀ j, X j) → ι → ℝ) :
    ∃ K : Mechanism X, K.alloc = Q ∧ IsBayesEq P K v (truthful X) ∧
      ∀ i s, interimPayoff P K v (truthful X) i s s = 0 := by
  classical
  choose c hc0 hc using fun i => exists_penalty (hpos i) (h i)
  -- the expected value of the object to `i` with the signal `s` who reports `z`
  let A : ∀ i, X i → X i → ℝ := fun i s z => ∑ y, P.beliefs i s y *
    (Q (glue i z y) i * v i (glue i s y))
  let gap : ∀ i, X i → X i → ℝ := fun i s z => ∑ y, P.beliefs i s y * c i z y
  -- large enough multiples of the penalties
  let k : ∀ i, X i → ℝ := fun i z => ∑ s, |A i s z - A i z z| / gap i s z
  let K : Mechanism X :=
    { alloc := Q
      pay := fun x i => A i (x i) (x i) + k i (x i) * c i (x i) fun j => x j }
  have hpay : ∀ i s z, interimPayoff P K v (truthful X) i s z =
      A i s z - A i z z - k i z * gap i s z := by
    intro i s z
    have h1 : ∀ y, outcomePayoff K v i (Function.update (playAt (truthful X) (glue i s y)) i z)
        (glue i s y) = Q (glue i z y) i * v i (glue i s y) - (A i z z + k i z * c i z y) := by
      intro y
      have h2 : Function.update (playAt (truthful X) (glue i s y)) i z = glue i z y :=
        glue_update i s z y
      have h3 : (fun j : {j // j ≠ i} => glue i z y j) = y := funext fun j => glue_ne i z y j
      have h4 : K.pay (glue i z y) i = A i z z + k i z * c i z y := by
        change A i (glue i z y i) (glue i z y i) + k i (glue i z y i) *
          c i (glue i z y i) (fun j : {j // j ≠ i} => glue i z y j) = _
        rw [h3, glue_self]
      rw [h2, outcomePayoff, h4]
    rw [interimPayoff, Finset.sum_congr rfl fun y _ => by rw [h1 y]]
    have h5 : ∑ y, P.beliefs i s y * A i z z = A i z z := by
      rw [← Finset.sum_mul, P.sum_beliefs (hpos i s).ne', one_mul]
    have h6 : ∑ y, P.beliefs i s y * (k i z * c i z y) = k i z * gap i s z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    simp only [mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h5, h6]
    change A i s z - _ = _
    ring
  have hgap : ∀ i s, gap i s s = 0 := fun i s => hc0 i s
  have hself : ∀ i s, interimPayoff P K v (truthful X) i s s = 0 := fun i s => by
    rw [hpay, hgap, mul_zero, sub_self, sub_zero]
  refine ⟨K, rfl, fun i s z => ?_, hself⟩
  refine le_of_le_of_eq ?_ (hself i s).symm
  by_cases hz : z = s
  · rw [hz, hself]
  rw [hpay]
  have hg : 0 < gap i s z := hc i z s (Ne.symm hz)
  have hterm : |A i s z - A i z z| / gap i s z ≤ k i z := by
    refine Finset.single_le_sum (f := fun s => |A i s z - A i z z| / gap i s z)
      (fun t _ => div_nonneg (abs_nonneg _) ?_) (Finset.mem_univ s)
    by_cases ht : t = z
    · rw [ht, hgap]
    · exact (hc i z t ht).le
  have h7 := (div_le_iff₀ hg).1 hterm
  linarith [le_abs_self (A i s z - A i z z)]

/-- **Full extraction in Bayesian-Nash equilibrium** (see Krishna, p. 154), without a single
crossing condition: under the assumptions of `cremer_mcLean_bayesian` some direct mechanism has a
truthful Bayesian-Nash equilibrium that allocates efficiently and leaves every buyer an expected
payoff of zero. Its revenue is the expected highest value. -/
theorem cremer_mcLean_bayesian_revenue [Nonempty ι] (hpos : ∀ i s, 0 < P.marginal i s)
    (h : ∀ i, ConvexlyIndependent P i) (v : ι → (∀ j, X j) → ℝ) :
    ∃ K : Mechanism X, EfficientRule v K.alloc ∧ IsBayesEq P K v (truthful X) ∧
      (∀ i s, interimPayoff P K v (truthful X) i s s = 0) ∧
      revenue P K (truthful X) = surplus P v := by
  obtain ⟨K, h1, h2, h3⟩ := cremer_mcLean_bayesian hpos h v (equalShare v)
  have he : EfficientRule v K.alloc := h1 ▸ efficientRule_equalShare v
  exact ⟨K, he, h2, h3, revenue_eq_surplus he h3⟩

end Krishna.InterdependentMechanisms
