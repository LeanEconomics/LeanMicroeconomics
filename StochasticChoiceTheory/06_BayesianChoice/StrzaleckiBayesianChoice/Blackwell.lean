/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.LinearAlternative
import Mathlib.Analysis.Convex.Jensen
import StrzaleckiBayesianChoice.Experiments

/-!
# Blackwell's theorem for finite signal spaces

Strzalecki, *Stochastic Choice Theory*, Appendix A.6.2 (pp. 171-173): garblings, dilations,
achievable payoff profiles and Theorem A.6.4. The set `S` of states is finite, as in the book. The
sets of messages are finite and distributions over posteriors have finite support; this is our
restriction, the book allows all Borel measures.

* Everything is reduced to one linear problem, `exists_stochastic_matrix`, which is solved with
  Farkas' lemma from `CEFoundations`: a garbling and the inverse of a dilation are both stochastic
  matrices with prescribed images.
* Decision problems have finite nonempty menus `A` in an arbitrary type `X : Type`, and arbitrary
  payoffs `v`.
* No information is the point mass at the prior and full information splits the prior into the
  vertices of the simplex; these are the least and the greatest element (p. 173).
-/

namespace Strzalecki.BayesianChoice

variable {S M M' X : Type*}

/-! ### Definitions -/

/-- **Definition A.6.1** (Strzalecki, p. 172): `β'` is a **garbling** of `β` if it is obtained from
`β` by a kernel `G` that does not depend on the state, `β'(m'|s) = ∑_m G(m'|m) β(m|s)`. -/
def IsGarbling [Fintype M] [Fintype M'] (β' : S → M' → ℝ) (β : S → M → ℝ) : Prop :=
  ∃ G : M → M' → ℝ, IsExperiment G ∧ ∀ s m', β' s m' = ∑ m, G m m' * β s m

/-- **Definition A.6.2** (Strzalecki, p. 172): `μ'` is a **dilation** of `μ` if there is a kernel
`D` from beliefs to distributions over posteriors such that `D q` has the mean `q` and
`μ'(r) = ∫ D(r|q) μ(dq)`. -/
def IsDilation [Fintype S] (μ' μ : (S → ℝ) →₀ ℝ) : Prop :=
  ∃ D : (S → ℝ) → (S → ℝ) →₀ ℝ, (∀ q ∈ beliefSet S, IsBeliefLaw (D q) ∧ lawMean (D q) = q) ∧
    ∀ r, μ' r = lawIntegral μ fun q => D q r

/-- A **behavioral strategy** (Definition A.6.3, p. 172): a mixed action in the menu `A` for every
message. -/
def IsStrategy (A : Finset X) (σ : M → X → ℝ) : Prop :=
  ∀ m, (∀ x ∈ A, 0 ≤ σ m x) ∧ ∑ x ∈ A, σ m x = 1

/-- The expected payoff of the strategy `σ` in the state `s` (Definition A.6.3, p. 172). -/
def strategyPayoff [Fintype M] (v : X → S → ℝ) (A : Finset X) (β : S → M → ℝ) (σ : M → X → ℝ)
    (s : S) : ℝ := ∑ m, (∑ x ∈ A, v x s * σ m x) * β s m

/-- **Definition A.6.3** (Strzalecki, p. 172): the set `AEP(β)` of **achievable expected payoff
profiles** in the decision problem `A`, `v`. -/
def achievablePayoffs [Fintype M] (v : X → S → ℝ) (A : Finset X) (β : S → M → ℝ) : Set (S → ℝ) :=
  {u | ∃ σ : M → X → ℝ, IsStrategy A σ ∧ u = strategyPayoff v A β σ}

/-- **The set of behavioral strategies is convex** (Strzalecki, p. 172). -/
theorem claim_A_6_strategies_convex (A : Finset X) :
    Convex ℝ {σ : M → X → ℝ | IsStrategy A σ} := by
  intro σ hσ τ hτ a b ha hb hab m
  refine ⟨fun x hx => add_nonneg (mul_nonneg ha ((hσ m).1 x hx)) (mul_nonneg hb ((hτ m).1 x hx)),
    ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hσ m).2, (hτ m).2, mul_one,
    mul_one, hab]

/-- The set of achievable payoff profiles is convex. -/
theorem convex_achievablePayoffs [Fintype M] (v : X → S → ℝ) (A : Finset X) (β : S → M → ℝ) :
    Convex ℝ (achievablePayoffs v A β) := by
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ a b ha hb hab
  refine ⟨a • σ + b • τ, claim_A_6_strategies_convex A hσ hτ ha hb hab, ?_⟩
  funext s
  simp only [strategyPayoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-! ### The linear problem -/

/-- **The linear core of Blackwell's theorem.** The vectors `c j`, `j ∈ J`, are obtained from the
vectors `a i`, `i ∈ I`, by a stochastic matrix `G` iff no system of payoffs `w` gives more under `c`
than the best use of `a`; here the direction that needs Farkas' lemma. -/
theorem exists_stochastic_matrix {I J : Type*} [Fintype S] [Fintype I] [Fintype J] [Nonempty J]
    (a : I → S → ℝ) (c : J → S → ℝ) (h : ∀ w : J → S → ℝ, ∑ j, ∑ s, c j s * w j s ≤
      ∑ i, Finset.univ.sup' Finset.univ_nonempty fun j => ∑ s, a i s * w j s) :
    ∃ G : I → J → ℝ, IsExperiment G ∧ ∀ j s, c j s = ∑ i, G i j * a i s := by
  classical
  let B : I ⊕ J × S → I × J → ℝ := fun e k => Sum.elim (fun i => if k.1 = i then 1 else 0)
    (fun l => if k.2 = l.1 then a k.1 l.2 else 0) e
  let b : I ⊕ J × S → ℝ := Sum.elim (fun _ => 1) fun l => c l.1 l.2
  obtain ⟨x, hx, hB⟩ := (CE.Foundations.farkas_equations B b).2 fun y hy => by
    have h1 : ∀ i j, 0 ≤ y (Sum.inl i) + ∑ s, y (Sum.inr (j, s)) * a i s := by
      intro i j
      have h2 := hy (i, j)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h2
      simp only [B, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_one, mul_zero] at h2
      rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i)] at h2
      rw [Finset.sum_comm] at h2
      simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h2
    have h3 := h fun j s => -y (Sum.inr (j, s))
    have h4 : ∑ i, Finset.univ.sup' Finset.univ_nonempty
        (fun j => ∑ s, a i s * -y (Sum.inr (j, s))) ≤ ∑ i, y (Sum.inl i) := by
      refine Finset.sum_le_sum fun i _ => Finset.sup'_le _ _ fun j _ => ?_
      have h5 := h1 i j
      have h6 : ∑ s, a i s * -y (Sum.inr (j, s)) = -∑ s, y (Sum.inr (j, s)) * a i s := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [h6]
      linarith
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [b, Sum.elim_inl, Sum.elim_inr, mul_one]
    have h7 : ∑ j, ∑ s, c j s * -y (Sum.inr (j, s)) = -∑ j, ∑ s, y (Sum.inr (j, s)) * c j s := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h7] at h3
    linarith
  refine ⟨fun i j => x (i, j), fun i => ⟨fun j => hx _, ?_⟩, fun j s => ?_⟩
  · have h1 := hB (Sum.inl i)
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm] at h1
    simpa [B, b] using h1
  · have h1 := hB (Sum.inr (j, s))
    rw [dotProduct, Fintype.sum_prod_type] at h1
    simp only [B, b, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ### Values -/

variable [Fintype S]

/-- Payoffs indexed by any finite type can be turned into a decision problem in `Type`. -/
theorem menuValue_equiv {J : Type*} [Fintype J] [Nonempty J] {n : ℕ} (e : J ≃ Fin n)
    (hn : (Finset.univ : Finset (Fin n)).Nonempty) (w : J → S → ℝ) (q : S → ℝ) :
    menuValue (fun i => w (e.symm i)) Finset.univ hn q =
      Finset.univ.sup' Finset.univ_nonempty fun j => ∑ s, q s * w j s := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (Finset.sup'_le _ _ fun j _ => ?_)
  · exact Finset.le_sup' (fun j => ∑ s, q s * w j s) (Finset.mem_univ (e.symm i))
  · have h := Finset.le_sup' (expectedUtility (fun i => w (e.symm i)) q) (Finset.mem_univ (e j))
    simp only [expectedUtility, Equiv.symm_apply_apply] at h
    exact h

/-- **The value of an experiment is the maximum of the prior expectation over the achievable payoff
profiles**; mixed actions are not better than pure ones. -/
theorem isGreatest_experimentValue [Fintype M] {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {β : S → M → ℝ}
    (hβ : ∀ s m, 0 ≤ β s m) (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    IsGreatest ((fun u : S → ℝ => ∑ s, p s * u s) '' achievablePayoffs v A β)
      (experimentValue v A hA p β) := by
  classical
  have key : ∀ σ : M → X → ℝ, ∑ s, p s * strategyPayoff v A β σ s =
      ∑ m, ∑ x ∈ A, σ m x * ∑ s, p s * β s m * v x s := by
    intro σ
    simp only [strategyPayoff, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => by ring
  have hval : experimentValue v A hA p β =
      ∑ m, A.sup' hA fun x => ∑ s, p s * β s m * v x s :=
    Finset.sum_congr rfl fun m _ => messageProb_mul_menuValue hp (fun s => hβ s m) v A hA
  constructor
  · choose t ht h1 using fun m => A.exists_max_image (fun x => ∑ s, p s * β s m * v x s) hA
    let σ : M → X → ℝ := fun m x => if x = t m then 1 else 0
    refine ⟨_, ⟨σ, fun m => ⟨fun x _ => ?_, ?_⟩, rfl⟩, ?_⟩
    · simp only [σ]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    · simp only [σ]
      rw [Finset.sum_ite_eq' A, ite_eq_left (ht m)]
    · simp only
      rw [key, hval]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [σ, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' A, ite_eq_left (ht m)]
      exact le_antisymm (Finset.le_sup' (fun x => ∑ s, p s * β s m * v x s) (ht m))
        (Finset.sup'_le _ _ (h1 m))
  · rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    simp only
    rw [key, hval]
    refine Finset.sum_le_sum fun m _ => ?_
    calc ∑ x ∈ A, σ m x * ∑ s, p s * β s m * v x s
        ≤ ∑ x ∈ A, σ m x * A.sup' hA fun x => ∑ s, p s * β s m * v x s :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun x => ∑ s, p s * β s m * v x s) hx) ((hσ m).1 x hx)
      _ = _ := by rw [← Finset.sum_mul, (hσ m).2, one_mul]

/-! ### Theorem A.6.4 (2): distributions over posteriors -/

/-- A dilation raises the integral of every convex function (Jensen's inequality). -/
theorem IsDilation.lawIntegral_le {μ μ' : (S → ℝ) →₀ ℝ} (hμ' : IsBeliefLaw μ')
    (h : IsDilation μ μ') {φ : (S → ℝ) → ℝ} (hφ : ConvexOn ℝ (beliefSet S) φ) :
    lawIntegral μ' φ ≤ lawIntegral μ φ := by
  classical
  obtain ⟨D, hD, hμ⟩ := h
  have h1 : ∀ q ∈ μ'.support, φ q ≤ lawIntegral (D q) φ := by
    intro q hq
    obtain ⟨h2, h3⟩ := hD q (hμ'.mem q hq)
    have h4 := hφ.map_sum_le (t := (D q).support) (w := D q) (p := id) (fun r _ => h2.nonneg r)
      h2.sum_eq_one fun r hr => h2.mem r hr
    have h5 : ∑ r ∈ (D q).support, D q r • id r = q := by
      conv_rhs => rw [← h3]
      funext s
      rw [Finset.sum_apply]
      rfl
    rw [h5] at h4
    exact h4
  have h2 : lawIntegral μ φ = ∑ q ∈ μ'.support, μ' q * lawIntegral (D q) φ := by
    have h3 : μ = ∑ q ∈ μ'.support, μ' q • D q := by
      ext r
      rw [hμ, lawIntegral_eq_sum, Finsupp.finsetSum_apply]
      rfl
    rw [lawIntegral]
    conv_lhs => rw [h3]
    rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finsupp.sum_smul_index fun _ => zero_mul _, lawIntegral, Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _
  rw [h2, lawIntegral_eq_sum]
  exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (h1 q hq) (hμ'.nonneg q)

/-- A distribution over posteriors that is better in every decision problem is a dilation. -/
theorem isDilation_of_lawValue_le {μ μ' : (S → ℝ) →₀ ℝ} (hμ : IsBeliefLaw μ)
    (hμ' : IsBeliefLaw μ') (h : ∀ (X : Type) (A : Finset X) (hA : A.Nonempty) (v : X → S → ℝ),
      lawValue v A hA μ' ≤ lawValue v A hA μ) : IsDilation μ μ' := by
  classical
  have hne : Nonempty μ'.support := by
    by_contra hn
    rw [nonempty_subtype, not_exists] at hn
    have h1 := hμ'.sum_eq_one
    rw [Finset.sum_eq_zero fun q hq => absurd hq (hn q)] at h1
    exact zero_ne_one h1
  obtain ⟨G, hG, hc⟩ := exists_stochastic_matrix
    (fun (q : μ.support) s => μ q * (q : S → ℝ) s)
    (fun (q : μ'.support) s => μ' q * (q : S → ℝ) s) fun w => by
      let e := Fintype.equivFin μ'.support
      have hn : (Finset.univ : Finset (Fin (Fintype.card μ'.support))).Nonempty :=
        ⟨e hne.some, Finset.mem_univ _⟩
      have h1 := h _ Finset.univ hn fun i => w (e.symm i)
      rw [lawValue, lawValue, lawIntegral_eq_sum, lawIntegral_eq_sum] at h1
      simp only [menuValue_equiv e hn w] at h1
      rw [← Finset.sum_coe_sort μ'.support, ← Finset.sum_coe_sort μ.support] at h1
      refine le_trans (Finset.sum_le_sum fun q _ => ?_) (h1.trans (Finset.sum_le_sum fun q _ => ?_))
      · simp only [mul_assoc]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : μ'.support =>
          ∑ s, (q : S → ℝ) s * w j s) (Finset.mem_univ q)) (hμ'.nonneg q)
      · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := μ'.support))
          fun j => ∑ s, (q : S → ℝ) s * w j s
        rw [hj, Finset.mul_sum]
        simp only [← mul_assoc]
        exact Finset.le_sup' (fun j : μ'.support => ∑ s, μ q * (q : S → ℝ) s * w j s)
          (Finset.mem_univ j)
  have hmass : ∀ q' : μ'.support, ∑ q, G q q' * μ q = μ' q' := by
    intro q'
    have h1 : ∑ s, μ' q' * (q' : S → ℝ) s = ∑ s, ∑ q, G q q' * (μ q * (q : S → ℝ) s) :=
      Finset.sum_congr rfl fun s _ => hc q' s
    rw [← Finset.mul_sum, (hμ'.mem q' q'.2).2, mul_one, Finset.sum_comm] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [← mul_assoc]
    rw [← Finset.mul_sum, (hμ.mem q q.2).2, mul_one]
  have hpos : ∀ q' : μ'.support, 0 < μ' q' := fun q' =>
    lt_of_le_of_ne (hμ'.nonneg _) (Finsupp.mem_support_iff.1 q'.2).symm
  let D : (S → ℝ) → (S → ℝ) →₀ ℝ := fun q' => if h : q' ∈ μ'.support then
    ∑ q : μ.support, Finsupp.single (q : S → ℝ) (G q ⟨q', h⟩ * μ q / μ' q') else
      Finsupp.single q' 1
  refine ⟨D, fun q' hq' => ?_, fun r => ?_⟩
  · by_cases hs : q' ∈ μ'.support
    · simp only [D, dite_eq_left hs]
      refine ⟨isBeliefLaw_sum_single (fun q _ => ?_) ?_ fun q _ => hμ.mem q q.2, ?_⟩
      · exact div_nonneg (mul_nonneg ((hG q).1 _) (hμ.nonneg _)) (hμ'.nonneg _)
      · rw [← Finset.sum_div, hmass ⟨q', hs⟩]
        exact div_self (hpos ⟨q', hs⟩).ne'
      · funext s
        rw [lawMean, lawIntegral_sum_single]
        have h1 := hc ⟨q', hs⟩ s
        have h2 : ∀ q : μ.support, G q ⟨q', hs⟩ * μ q / μ' q' * (q : S → ℝ) s =
            G q ⟨q', hs⟩ * (μ q * (q : S → ℝ) s) / μ' q' := fun q => by ring
        simp only [h2]
        rw [← Finset.sum_div, ← h1]
        exact mul_div_cancel_left₀ _ (hpos ⟨q', hs⟩).ne'
    · simp only [D, dite_eq_right hs]
      have h1 := isBeliefLaw_sum_single (T := {()}) (q := fun _ => q') (w := fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) (Finset.sum_singleton _ _) fun _ _ => hq'
      rw [Finset.sum_singleton] at h1
      refine ⟨h1, funext fun s => ?_⟩
      rw [lawMean, lawIntegral, Finsupp.sum_single_index (zero_mul _), one_mul]
  · rw [lawIntegral_eq_sum, ← Finset.sum_coe_sort]
    have h1 : ∀ q' : μ'.support, μ' q' * D q' r =
        ∑ q : μ.support, G q q' * Finsupp.single (q : S → ℝ) (μ q) r := by
      intro q'
      simp only [D, dite_eq_left q'.2]
      rw [Finsupp.finsetSum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split_ifs
      · exact mul_div_cancel₀ _ (hpos q').ne'
      · rw [mul_zero, mul_zero]
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (hG _).2, one_mul]
    rw [Finset.sum_coe_sort μ.support fun q => Finsupp.single q (μ q) r, ← Finsupp.finsetSum_apply]
    exact (DFunLike.congr_fun μ.sum_single r).symm

/-- **Theorem A.6.4 (2), Blackwell** (Strzalecki, p. 173), for finite support. For two
distributions over posteriors the following are equivalent: (i) `μ` is a dilation of `μ'`; (ii)
`V^A(μ) ≥ V^A(μ')` for every decision problem `A`, `v`; (iii) `∫ φ dμ ≥ ∫ φ dμ'` for every convex
and continuous function `φ` on the set of beliefs. -/
theorem theorem_A_6_4_2 {μ μ' : (S → ℝ) →₀ ℝ} (hμ : IsBeliefLaw μ) (hμ' : IsBeliefLaw μ') :
    List.TFAE [IsDilation μ μ',
      ∀ (X : Type) (A : Finset X) (hA : A.Nonempty) (v : X → S → ℝ),
        lawValue v A hA μ' ≤ lawValue v A hA μ,
      ∀ φ : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) φ → ContinuousOn φ (beliefSet S) →
        lawIntegral μ' φ ≤ lawIntegral μ φ] := by
  tfae_have 1 → 3 := fun h φ hφ _ => h.lawIntegral_le hμ' hφ
  tfae_have 3 → 2 := fun h X A hA v =>
    h _ (convexOn_menuValue v A hA (convex_beliefSet S)) (continuous_menuValue v A hA).continuousOn
  tfae_have 2 → 1 := isDilation_of_lawValue_le hμ hμ'
  tfae_finish

/-! ### Theorem A.6.4 (1) and (3): experiments -/

variable [Fintype M] [Fintype M']

omit [Fintype S] in
/-- Every payoff profile that is achievable with a garbling of `β` is achievable with `β`. -/
theorem IsGarbling.achievablePayoffs_subset {β : S → M → ℝ} {β' : S → M' → ℝ}
    (h : IsGarbling β' β) (v : X → S → ℝ) (A : Finset X) :
    achievablePayoffs v A β' ⊆ achievablePayoffs v A β := by
  obtain ⟨G, hG, hβ⟩ := h
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨fun m x => ∑ m', G m m' * σ m' x, fun m => ⟨fun x hx => Finset.sum_nonneg fun m' _ =>
    mul_nonneg ((hG m).1 m') ((hσ m').1 x hx), ?_⟩, funext fun s => ?_⟩
  · rw [Finset.sum_comm, ← (hG m).2]
    exact Finset.sum_congr rfl fun m' _ => by rw [← Finset.mul_sum, (hσ m').2, mul_one]
  · simp only [strategyPayoff, hβ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m' _ => by ring

/-- An experiment that is better in every decision problem for one prior with full support is more
informative. -/
theorem isGarbling_of_experimentValue_le {p : S → ℝ} (hp : p ∈ beliefSet S) (hp0 : ∀ s, 0 < p s)
    {β : S → M → ℝ} {β' : S → M' → ℝ} (hβ : IsExperiment β) (hβ' : IsExperiment β')
    (h : ∀ (X : Type) (A : Finset X) (hA : A.Nonempty) (v : X → S → ℝ),
      experimentValue v A hA p β' ≤ experimentValue v A hA p β) : IsGarbling β' β := by
  classical
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 := hp.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hne : Nonempty M' := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 := (hβ' hS.some).2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨G, hG, hc⟩ := exists_stochastic_matrix (fun m s => p s * β s m)
    (fun m' s => p s * β' s m') fun w => by
      let e := Fintype.equivFin M'
      have hn : (Finset.univ : Finset (Fin (Fintype.card M'))).Nonempty :=
        ⟨e hne.some, Finset.mem_univ _⟩
      have h1 := h _ Finset.univ hn fun i => w (e.symm i)
      rw [experimentValue, experimentValue] at h1
      simp only [messageProb_mul_menuValue hp.1 fun s => (hβ s).1 _,
        messageProb_mul_menuValue hp.1 fun s => (hβ' s).1 _] at h1
      refine le_trans (Finset.sum_le_sum fun m' _ => ?_)
        (h1.trans (Finset.sum_le_sum fun m _ => Finset.sup'_le _ _ fun i _ => ?_))
      · have h2 := Finset.le_sup' (fun i => ∑ s, p s * β' s m' * w (e.symm i) s)
          (Finset.mem_univ (e m'))
        simpa only [Equiv.symm_apply_apply] using h2
      · exact Finset.le_sup' (fun j => ∑ s, p s * β s m * w j s) (Finset.mem_univ (e.symm i))
  refine ⟨G, hG, fun s m' => mul_left_cancel₀ (hp0 s).ne' ?_⟩
  rw [hc m' s, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- A garbling is worth less in every decision problem, for every prior. -/
theorem IsGarbling.experimentValue_le {β : S → M → ℝ} {β' : S → M' → ℝ} (h : IsGarbling β' β)
    (hβ : IsExperiment β) (hβ' : IsExperiment β') {p : S → ℝ} (hp : ∀ s, 0 ≤ p s)
    (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    experimentValue v A hA p β' ≤ experimentValue v A hA p β := by
  obtain ⟨u, hu, he⟩ := (isGreatest_experimentValue hp (fun s => (hβ' s).1) v A hA).1
  rw [← he]
  exact (isGreatest_experimentValue hp (fun s => (hβ s).1) v A hA).2
    ⟨u, h.achievablePayoffs_subset v A hu, rfl⟩

/-- For every prior, the distribution over posteriors of an experiment is a dilation of the one of
each garbling. -/
theorem IsGarbling.isDilation {β : S → M → ℝ} {β' : S → M' → ℝ} (h : IsGarbling β' β)
    (hβ : IsExperiment β) (hβ' : IsExperiment β') {p : S → ℝ} (hp : p ∈ beliefSet S) :
    IsDilation (inducedLaw p β) (inducedLaw p β') :=
  isDilation_of_lawValue_le (isBeliefLaw_inducedLaw hp hβ) (isBeliefLaw_inducedLaw hp hβ')
    fun X A hA v => by
      rw [← experimentValue_eq_lawValue, ← experimentValue_eq_lawValue]
      exact h.experimentValue_le hβ hβ' hp.1 v A hA

/-- The integral in condition (1)(iv) is an integral with respect to the induced distribution over
posteriors. -/
theorem sum_state_message (p : S → ℝ) (β : S → M → ℝ) (φ : (S → ℝ) → ℝ) :
    ∑ s, ∑ m, φ (posterior p β m) * β s m * p s = lawIntegral (inducedLaw p β) φ := by
  rw [lawIntegral_inducedLaw, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [messageProb, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Theorem A.6.4 (1), Blackwell** (Strzalecki, pp. 172-173), for finite sets of messages. For two
experiments the following are equivalent definitions of `β ≥ β'`: (i) `β'` is a garbling of `β`;
(ii) `V^A_p(β) ≥ V^A_p(β')` for every decision problem `A`, `v`, `p`; (iii)
`AEP(β) ⊇ AEP(β')` for every decision problem; (iv)
`∑_s ∑_m φ(q_m) β(m|s) p(s) ≥ ∑_s ∑_m φ(q_m) β'(m|s) p(s)` for every convex and continuous `φ` and
every prior `p`. -/
theorem theorem_A_6_4_1 [Nonempty S] {β : S → M → ℝ} {β' : S → M' → ℝ} (hβ : IsExperiment β)
    (hβ' : IsExperiment β') :
    List.TFAE [IsGarbling β' β,
      ∀ (X : Type) (A : Finset X) (hA : A.Nonempty) (v : X → S → ℝ), ∀ p ∈ beliefSet S,
        experimentValue v A hA p β' ≤ experimentValue v A hA p β,
      ∀ (X : Type) (A : Finset X) (v : X → S → ℝ),
        achievablePayoffs v A β' ⊆ achievablePayoffs v A β,
      ∀ φ : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) φ → ContinuousOn φ (beliefSet S) →
        ∀ p ∈ beliefSet S, ∑ s, ∑ m, φ (posterior p β' m) * β' s m * p s ≤
          ∑ s, ∑ m, φ (posterior p β m) * β s m * p s] := by
  tfae_have 1 → 3 := fun h X A v => h.achievablePayoffs_subset v A
  tfae_have 3 → 2 := by
    intro h X A hA v p hp
    obtain ⟨u, hu, he⟩ := (isGreatest_experimentValue hp.1 (fun s => (hβ' s).1) v A hA).1
    rw [← he]
    exact (isGreatest_experimentValue hp.1 (fun s => (hβ s).1) v A hA).2 ⟨u, h X A v hu, rfl⟩
  tfae_have 2 → 1 := fun h => isGarbling_of_experimentValue_le (uniform_mem S).1
    (fun _ => (uniform_mem S).2) hβ hβ' fun X A hA v => h X A hA v _ (uniform_mem S).1
  tfae_have 1 → 4 := by
    intro h φ hφ _ p hp
    rw [sum_state_message, sum_state_message]
    exact (h.isDilation hβ hβ' hp).lawIntegral_le (isBeliefLaw_inducedLaw hp hβ') hφ
  tfae_have 4 → 2 := by
    intro h X A hA v p hp
    rw [experimentValue_eq_lawValue, experimentValue_eq_lawValue, lawValue, lawValue,
      ← sum_state_message, ← sum_state_message]
    exact h _ (convexOn_menuValue v A hA (convex_beliefSet S))
      (continuous_menuValue v A hA).continuousOn p hp
  tfae_finish

/-- **Theorem A.6.4 (3), Blackwell** (Strzalecki, p. 173), for finite sets of messages. The
following are equivalent: (i) `β ≥ β'`; (ii) `p ⊕ β ≥ p ⊕ β'` for some prior `p` with full support;
(iii) `p ⊕ β ≥ p ⊕ β'` for all priors with full support. -/
theorem theorem_A_6_4_3 [Nonempty S] {β : S → M → ℝ} {β' : S → M' → ℝ} (hβ : IsExperiment β)
    (hβ' : IsExperiment β') :
    List.TFAE [IsGarbling β' β,
      ∃ p ∈ beliefSet S, (∀ s, 0 < p s) ∧ IsDilation (inducedLaw p β) (inducedLaw p β'),
      ∀ p ∈ beliefSet S, (∀ s, 0 < p s) → IsDilation (inducedLaw p β) (inducedLaw p β')] := by
  tfae_have 1 → 3 := fun h p hp _ => h.isDilation hβ hβ' hp
  tfae_have 3 → 2 := fun h => ⟨_, (uniform_mem S).1, fun _ => (uniform_mem S).2,
    h _ (uniform_mem S).1 fun _ => (uniform_mem S).2⟩
  tfae_have 2 → 1 := by
    rintro ⟨p, hp, hp0, h⟩
    refine isGarbling_of_experimentValue_le hp hp0 hβ hβ' fun X A hA v => ?_
    rw [experimentValue_eq_lawValue, experimentValue_eq_lawValue]
    exact h.lawIntegral_le (isBeliefLaw_inducedLaw hp hβ')
      (convexOn_menuValue v A hA (convex_beliefSet S))
  tfae_finish

/-! ### The least and the greatest element -/

/-- **No information is a point mass at the prior** (Strzalecki, p. 173). -/
theorem claim_A_6_no_information {p : S → ℝ} (hp : p ∈ beliefSet S) {b : M → ℝ}
    (hb : b ∈ beliefSet M) : inducedLaw p (fun _ => b) = Finsupp.single p 1 := by
  rw [inducedLaw]
  simp only [claim_5_1_uninformative hp]
  rw [← Finsupp.single_finsetSum, sum_messageProb hp fun _ => hb]

omit [Fintype M] [Fintype M'] in
/-- Every distribution over posteriors is a dilation of the point mass at its mean: adding
information splits this mass (Strzalecki, p. 173). -/
theorem claim_A_6_least {μ : (S → ℝ) →₀ ℝ} (hμ : IsBeliefLaw μ) :
    IsDilation μ (Finsupp.single (lawMean μ) 1) := by
  classical
  refine ⟨fun q => if q = lawMean μ then μ else Finsupp.single q 1, fun q hq => ?_, fun r => ?_⟩
  · by_cases h : q = lawMean μ
    · simp only [ite_eq_left h]
      exact ⟨hμ, h.symm⟩
    · simp only [ite_eq_right h]
      have h1 := isBeliefLaw_sum_single (T := {()}) (q := fun _ => q) (w := fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) (Finset.sum_singleton _ _) fun _ _ => hq
      rw [Finset.sum_singleton] at h1
      refine ⟨h1, funext fun s => ?_⟩
      rw [lawMean, lawIntegral, Finsupp.sum_single_index (zero_mul _), one_mul]
  · rw [lawIntegral, Finsupp.sum_single_index (zero_mul _), one_mul]
    simp only [↓reduceIte]

/-- **A perfectly informative experiment splits the prior into the vertices of the simplex**
(Strzalecki, p. 173). -/
theorem claim_A_6_full_information (p : S → ℝ) :
    inducedLaw p (fun s => certainty s) = ∑ s, Finsupp.single (certainty s) (p s) := by
  classical
  have h1 : ∀ s, messageProb p (fun s => certainty s) s = p s := by
    intro s
    simp [messageProb, certainty]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h1]
  by_cases h : p s = 0
  · rw [h, Finsupp.single_zero, Finsupp.single_zero]
  · congr 1
    funext s'
    rw [posterior, h1, ite_eq_right h, certainty, certainty]
    by_cases h2 : s' = s
    · rw [ite_eq_left h2.symm, ite_eq_left h2, h2, mul_one, div_self h]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2, mul_zero, zero_div]

omit [Fintype M] [Fintype M'] in
/-- Full information is a dilation of every distribution over posteriors with the same mean. -/
theorem claim_A_6_greatest (μ : (S → ℝ) →₀ ℝ) :
    IsDilation (∑ s, Finsupp.single (certainty s) (lawMean μ s)) μ := by
  classical
  refine ⟨fun q => ∑ s, Finsupp.single (certainty s) (q s), fun q hq => ⟨?_, ?_⟩, fun r => ?_⟩
  · exact isBeliefLaw_sum_single (fun s _ => hq.1 s) hq.2 fun s _ => certainty_mem s
  · funext s
    rw [lawMean, lawIntegral_sum_single]
    simp [certainty]
  · simp only [Finsupp.finsetSum_apply, lawIntegral_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finsupp.single_apply, lawMean, lawIntegral_eq_sum]
    split_ifs
    · rfl
    · simp

omit [Fintype S] [Fintype M'] in
/-- Every experiment is a garbling of the perfectly informative one, and every uninformative
experiment is a garbling of every experiment. -/
theorem claim_A_6_extremes [Fintype S] {β : S → M → ℝ} (hβ : IsExperiment β) {b : M' → ℝ}
    [Fintype M'] (hb : b ∈ beliefSet M') :
    IsGarbling β (fun s => certainty s) ∧ IsGarbling (fun _ => b) β := by
  classical
  refine ⟨⟨β, hβ, fun s m => ?_⟩, ⟨fun _ => b, fun _ => hb, fun s m' => ?_⟩⟩
  · simp [certainty]
  · rw [← Finset.mul_sum, (hβ s).2, mul_one]

end Strzalecki.BayesianChoice
