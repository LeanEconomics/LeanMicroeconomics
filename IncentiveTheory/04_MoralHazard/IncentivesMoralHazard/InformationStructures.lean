/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.Signals
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Comparison of information structures

Laffont and Martimort, Section 4.7.2 (pp. 169-171).

* `Blackwell` (**Definition 4.3**), `WeaklyMoreEfficient` (**Definition 4.4**),
  `proposition_4_8`: Blackwell sufficiency lowers the cost of effort, for every utility.
* `claim_4_blackwell_decision`: Blackwell's theorem for two states (p. 170): sufficiency is
  equivalent to a higher value in every finite decision problem.
* `kim_tfae`: with two effort levels and all outcomes possible with effort, Blackwell sufficiency is
  **equivalent** to the likelihood ratio being more dispersed, as a mean-preserving spread
  (`LRSpread`) or in the convex order (`LRConvexOrder`).
* `kim_ranking`: Kim's theorem with the correct direction: the structure whose likelihood ratio is
  *more* dispersed is more efficient. `kim_direction_printed_false`, `kim_formula_printed_false`:
  both the direction and the formula printed on p. 171 are wrong.
* `claim_4_8_converse_false`: a lower cost for one agent does not imply Blackwell sufficiency.
-/

namespace Incentives.MoralHazard

namespace InfoStructure

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Definition 4.3** (Laffont-Martimort, p. 169). `P` is sufficient for `Q` in the sense of
Blackwell: some transition matrix `k`, independent of effort, turns the outcomes of `P` into those
of `Q`. (`k i j` is the probability of moving from `i` to `j`; the sets may differ.) -/
def Blackwell (P : InfoStructure ι) (Q : InfoStructure κ) : Prop :=
  ∃ k : ι → κ → ℝ, (∀ i j, 0 ≤ k i j) ∧ (∀ i, ∑ j, k i j = 1) ∧
    (∀ j, Q.p0 j = ∑ i, P.p0 i * k i j) ∧ ∀ j, Q.p1 j = ∑ i, P.p1 i * k i j

/-- **Definition 4.4** (Laffont-Martimort, p. 170). `P` is weakly more efficient than `Q` for an
agent if `C^SB(P) ≤ C^SB(Q)`; the costs are infima (`implementationCost`). -/
def WeaklyMoreEfficient (P : InfoStructure ι) (Q : InfoStructure κ) (U : Utility)
    (U0 psi : ℝ) : Prop := P.implementationCost U U0 psi ≤ Q.implementationCost U U0 psi

variable {P : InfoStructure ι} {Q : InfoStructure κ} {U : Utility} {U0 psi : ℝ}

/-- Reversing the order of summation, as in (4.54)-(4.56). -/
theorem garble_sum {p : ι → ℝ} {q : κ → ℝ} {k : ι → κ → ℝ} (h : ∀ j, q j = ∑ i, p i * k i j)
    (x : κ → ℝ) : ∑ j, q j * x j = ∑ i, p i * ∑ j, k i j * x j := by
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **(4.54)-(4.56)** (pp. 170-171). If `P` is sufficient for `Q`, every profile that induces effort
under `Q` gives a profile `ũₖ = ∑ pᵢₖ uᵢ` that induces effort under `P` at no higher cost. -/
theorem equation_4_54 (h : P.Blackwell Q) {v : κ → ℝ} (hv : Q.LevelFeasible U U0 psi v) :
    ∃ w, P.LevelFeasible U U0 psi w ∧ P.levelCost U w ≤ Q.levelCost U v := by
  obtain ⟨k, hk0, hk1, h0, h1⟩ := h
  refine ⟨fun i => ∑ j, k i j * v j, ⟨fun i => ?_, ?_, ?_⟩, ?_⟩
  · exact U.levels_convex.sum_mem (fun j _ => hk0 i j) (hk1 i) fun j _ => hv.1 j
  · rw [← garble_sum h0, ← garble_sum h1]; exact hv.2.1
  · rw [← garble_sum h1]; exact hv.2.2
  · unfold levelCost
    rw [garble_sum h1 fun j => U.h (v j)]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.p1_nonneg i)
    exact U.h_convex.map_sum_le (fun j _ => hk0 i j) (hk1 i) fun j _ => hv.1 j

/-- **Proposition 4.8** (Laffont-Martimort, p. 170; Gjesdal, Grossman and Hart). If `P` is
sufficient for `Q` in the sense of Blackwell and effort can be induced under `Q`, it can be induced
under `P` and `C^SB(P) ≤ C^SB(Q)`. Zero probabilities are allowed, and optimal contracts need not
exist; the only regularity is that `h(U₀ + ψ)` is defined. -/
theorem proposition_4_8 (h : P.Blackwell Q) (hl : U0 + psi ∈ U.levels)
    (hf : ∃ v, Q.LevelFeasible U U0 psi v) :
    (∃ v, P.LevelFeasible U U0 psi v) ∧ P.WeaklyMoreEfficient Q U U0 psi := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw, -⟩ := equation_4_54 h hv
  refine ⟨⟨w, hw⟩, le_csInf ⟨_, v, hv, rfl⟩ ?_⟩
  rintro K ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := equation_4_54 h hx
  exact (csInf_le (costs_bddBelow hl) ⟨y, hy, rfl⟩).trans hyx

/-- **Proposition 4.8 for optimal contracts**: the optimal expected payment under `P` is at most
that under `Q`. -/
theorem proposition_4_8_optimal (h : P.Blackwell Q) {s : ι → ℝ} {t : κ → ℝ}
    (hs : P.IsCostMin U U0 psi s) (ht : Q.IsCostMin U U0 psi t) :
    ∑ i, P.p1 i * s i ≤ ∑ j, Q.p1 j * t j := by
  obtain ⟨w, hw, hle⟩ := equation_4_54 h ht.1.levels
  have := ((isCostMin_iff hs.1.1).1 hs).2 w hw
  rw [levelCost_u hs.1.1] at this
  rw [levelCost_u ht.1.1] at hle
  exact this.trans hle

/-- The value of an information structure in a decision problem with two states (effort or none) and
actions `a`: `w0 a`, `w1 a` are the payoffs in the two states, times their prior probabilities, and
the action is chosen after the outcome is observed. -/
noncomputable def decisionValue {α : Type*} [Fintype α] [Nonempty α] (P : InfoStructure ι)
    (w0 w1 : α → ℝ) : ℝ :=
  ∑ i, Finset.univ.sup' Finset.univ_nonempty fun a => w0 a * P.p0 i + w1 a * P.p1 i

/-- A sufficient structure has a higher value in every decision problem (p. 170). -/
theorem decisionValue_le (h : P.Blackwell Q) {α : Type*} [Fintype α] [Nonempty α]
    (w0 w1 : α → ℝ) : Q.decisionValue w0 w1 ≤ P.decisionValue w0 w1 := by
  obtain ⟨k, hk0, hk1, h0, h1⟩ := h
  set M : ι → ℝ := fun i =>
    Finset.univ.sup' Finset.univ_nonempty fun a => w0 a * P.p0 i + w1 a * P.p1 i with hM
  have h2 : Q.decisionValue w0 w1 ≤ ∑ j, ∑ i, k i j * M i := by
    refine Finset.sum_le_sum fun j _ => Finset.sup'_le _ _ fun a _ => ?_
    rw [h0, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun a => w0 a * P.p0 i + w1 a * P.p1 i) (Finset.mem_univ a)) (hk0 i j)
    simp only [hM]; linarith
  refine h2.trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hk1, one_mul]

/-- The probability vectors on a finite set. -/
def probVectors (κ : Type*) [Fintype κ] : Set (κ → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}

theorem probVectors_convex (κ : Type*) [Fintype κ] : Convex ℝ (probVectors κ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

theorem probVectors_compact (κ : Type*) [Fintype κ] : IsCompact (probVectors κ) := by
  have h1 : IsClosed (probVectors κ) := by
    refine IsClosed.inter ?_ ?_
    · have : {x : κ → ℝ | ∀ j, 0 ≤ x j} = ⋂ j, {x | 0 ≤ x j} := by ext x; simp
      change IsClosed {x : κ → ℝ | ∀ j, 0 ≤ x j}
      rw [this]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    · have c : Continuous fun x : κ → ℝ => ∑ j, x j := by fun_prop
      exact isClosed_eq c continuous_const
  refine (isCompact_univ_pi fun _ : κ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    h1 fun x hx j _ => ⟨hx.1 j, ?_⟩
  rw [← hx.2]
  exact Finset.single_le_sum (fun l _ => hx.1 l) (Finset.mem_univ j)

/-- The outcome distributions that can be obtained from `P` by garbling form a compact convex
set. -/
theorem garblings_closed_convex (P : InfoStructure ι) (κ : Type*) [Fintype κ] :
    let T : (ι → κ → ℝ) → (κ → ℝ) × (κ → ℝ) := fun k =>
      (fun j => ∑ i, P.p0 i * k i j, fun j => ∑ i, P.p1 i * k i j)
    let A := T '' Set.univ.pi fun _ : ι => probVectors κ
    IsClosed A ∧ Convex ℝ A := by
  intro T A
  have hc : IsCompact (Set.univ.pi fun _ : ι => probVectors κ) :=
    isCompact_univ_pi fun _ => probVectors_compact κ
  have hT : Continuous T := by fun_prop
  refine ⟨(hc.image hT).isClosed, ?_⟩
  refine (convex_pi fun _ _ => probVectors_convex κ).is_linear_image ⟨fun x y => ?_, fun c x => ?_⟩
  · ext j <;> simp [T, mul_add, Finset.sum_add_distrib]
  · ext j <;> simp only [T, Pi.smul_apply, smul_eq_mul, Prod.smul_mk, Finset.mul_sum] <;>
      exact Finset.sum_congr rfl fun i _ => by ring

/-- **Blackwell's theorem for two states** (p. 170). `P` is sufficient for `Q` if and only if `P`
has at least the value of `Q` in every finite decision problem; decision problems with one action
per outcome of `Q` are enough. -/
theorem claim_4_blackwell_decision [Nonempty κ] :
    P.Blackwell Q ↔ ∀ w0 w1 : κ → ℝ, Q.decisionValue w0 w1 ≤ P.decisionValue w0 w1 := by
  classical
  refine ⟨fun h w0 w1 => decisionValue_le h w0 w1, fun h => ?_⟩
  obtain ⟨hclosed, hconv⟩ := garblings_closed_convex P κ
  set T : (ι → κ → ℝ) → (κ → ℝ) × (κ → ℝ) := fun k =>
    (fun j => ∑ i, P.p0 i * k i j, fun j => ∑ i, P.p1 i * k i j) with hTdef
  by_cases hmem : (Q.p0, Q.p1) ∈ T '' Set.univ.pi fun _ : ι => probVectors κ
  · obtain ⟨k, hk, hkT⟩ := hmem
    rw [Prod.ext_iff] at hkT
    exact ⟨k, fun i j => (hk i (Set.mem_univ i)).1 j, fun i => (hk i (Set.mem_univ i)).2,
      fun j => (congrFun hkT.1 j).symm, fun j => (congrFun hkT.2 j).symm⟩
  · exfalso
    obtain ⟨f, c, hfA, hfQ⟩ := geometric_hahn_banach_closed_point hconv hclosed hmem
    set w0 : κ → ℝ := fun j => f (fun l => if j = l then 1 else 0, 0) with hw0
    set w1 : κ → ℝ := fun j => f (0, fun l => if j = l then 1 else 0) with hw1
    have hf : ∀ q0 q1 : κ → ℝ, f (q0, q1) = ∑ j, (w0 j * q0 j + w1 j * q1 j) := by
      intro q0 q1
      have e : ((q0, q1) : (κ → ℝ) × (κ → ℝ)) = (q0, 0) + (0, q1) := by simp
      have e0 := ((f : (κ → ℝ) × (κ → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
        LinearMap.inl ℝ (κ → ℝ) (κ → ℝ)).pi_apply_eq_sum_univ q0
      have e1 := ((f : (κ → ℝ) × (κ → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
        LinearMap.inr ℝ (κ → ℝ) (κ → ℝ)).pi_apply_eq_sum_univ q1
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
        ContinuousLinearMap.coe_coe, smul_eq_mul] at e0 e1
      rw [e, map_add, e0, e1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [hw0, hw1]; ring
    -- the best garbling follows the best action
    have hbest : ∀ i, ∃ a, Finset.univ.sup' Finset.univ_nonempty
        (fun a => w0 a * P.p0 i + w1 a * P.p1 i) = w0 a * P.p0 i + w1 a * P.p1 i := by
      intro i
      obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a => w0 a * P.p0 i + w1 a * P.p1 i)
      exact ⟨a, ha⟩
    choose a ha using hbest
    let k : ι → κ → ℝ := fun i j => if a i = j then 1 else 0
    have hk : k ∈ Set.univ.pi fun _ : ι => probVectors κ := fun i _ =>
      ⟨fun j => by by_cases hj : a i = j <;> simp [k, hj], by simp [k]⟩
    have h1 := hfA _ ⟨k, hk, rfl⟩
    have hval : f (T k) = P.decisionValue w0 w1 := by
      simp only [hTdef]
      rw [hf]
      unfold decisionValue
      simp only [ha, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (a i)]
      · simp [k]
      · intro j _ hj; simp [k, hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : f (Q.p0, Q.p1) ≤ Q.decisionValue w0 w1 := by
      rw [hf]
      exact Finset.sum_le_sum fun j _ => Finset.le_sup'
        (fun a => w0 a * Q.p0 j + w1 a * Q.p1 j) (Finset.mem_univ j)
    have := h w0 w1
    linarith

/-- **The likelihood ratio of `P` is a mean-preserving spread of that of `Q`**, both distributed as
with effort: there is a joint distribution of the outcomes of `P` and `Q` under which the
likelihood ratio of `P` has conditional mean equal to that of `Q`. This is what
"`ratio of P = ratio of Q + z`, with `E[z | outcome of Q] = 0`" means (p. 171). -/
def LRSpread (P : InfoStructure ι) (Q : InfoStructure κ) : Prop :=
  ∃ m : ι → κ → ℝ, (∀ i j, 0 ≤ m i j) ∧ (∀ i, ∑ j, m i j = P.p1 i) ∧
    (∀ j, ∑ i, m i j = Q.p1 j) ∧ ∀ j, ∑ i, m i j * (P.lr i - Q.lr j) = 0

/-- The same ordering through expectations of convex functions. -/
def LRConvexOrder (P : InfoStructure ι) (Q : InfoStructure κ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
    ∑ j, Q.p1 j * φ (Q.lr j) ≤ ∑ i, P.p1 i * φ (P.lr i)

theorem p1_mul_one_sub_lr (P : InfoStructure ι) {i : ι} (h : 0 < P.p1 i) :
    P.p1 i * (1 - P.lr i) = P.p0 i := by
  rw [mul_sub, P.p1_mul_lr h]; unfold dp; ring

/-- The value of an information structure in terms of its likelihood ratio: the expectation of a
convex function of it. -/
theorem decisionValue_eq_lr {α : Type*} [Fintype α] [Nonempty α] (P : InfoStructure ι)
    (hP : ∀ i, 0 < P.p1 i) (w0 w1 : α → ℝ) :
    P.decisionValue w0 w1 = ∑ i, P.p1 i *
      Finset.univ.sup' Finset.univ_nonempty fun a => w0 a * (1 - P.lr i) + w1 a := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ a, w0 a * P.p0 i + w1 a * P.p1 i =
      P.p1 i * (w0 a * (1 - P.lr i) + w1 a) := fun a => by
    rw [← P.p1_mul_one_sub_lr (hP i)]; ring
  simp only [e]
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · exact mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun a => w0 a * (1 - P.lr i) + w1 a) (Finset.mem_univ a)) (hP i).le
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a => w0 a * (1 - P.lr i) + w1 a)
    rw [ha]
    exact Finset.le_sup' (fun a => P.p1 i * (w0 a * (1 - P.lr i) + w1 a)) (Finset.mem_univ a)

/-- **With two effort levels Kim's criterion is Blackwell's** (p. 171). When all outcomes are
possible with effort, the following are equivalent: `P` is sufficient for `Q`; the likelihood ratio
of `P` is a mean-preserving spread of that of `Q`; it is larger in the convex order. In particular
Blackwell sufficiency **does** imply the spread property, contrary to the remark on p. 171. -/
theorem kim_tfae (hP : ∀ i, 0 < P.p1 i) (hQ : ∀ j, 0 < Q.p1 j) :
    (P.Blackwell Q ↔ P.LRSpread Q) ∧ (P.LRSpread Q ↔ P.LRConvexOrder Q) := by
  have hκ : Nonempty κ := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have := Q.p1_sum
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  have h12 : P.Blackwell Q → P.LRSpread Q := by
    rintro ⟨k, hk0, hk1, h0, h1⟩
    refine ⟨fun i j => P.p1 i * k i j, fun i j => mul_nonneg (hP i).le (hk0 i j), fun i => ?_,
      fun j => (h1 j).symm, fun j => ?_⟩
    · rw [← Finset.mul_sum, hk1, mul_one]
    · have e : ∀ i, P.p1 i * k i j * (P.lr i - Q.lr j) =
          (1 - Q.lr j) * (P.p1 i * k i j) - P.p0 i * k i j := fun i => by
        rw [← P.p1_mul_one_sub_lr (hP i)]; ring
      simp only [e]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, ← h0, mul_comm,
        Q.p1_mul_one_sub_lr (hQ j), sub_self]
  have h23 : P.LRSpread Q → P.LRConvexOrder Q := by
    rintro ⟨m, hm0, hm1, hm2, hm3⟩ φ hφ
    have h1 : ∀ j, Q.p1 j * φ (Q.lr j) ≤ ∑ i, m i j * φ (P.lr i) := by
      intro j
      have hw : ∑ i, m i j / Q.p1 j = 1 := by
        rw [← Finset.sum_div, hm2, div_self (hQ j).ne']
      have hmean : ∑ i, m i j / Q.p1 j * P.lr i = Q.lr j := by
        have := hm3 j
        simp only [mul_sub, Finset.sum_sub_distrib] at this
        rw [← Finset.sum_mul, hm2] at this
        have e : ∑ i, m i j / Q.p1 j * P.lr i = (∑ i, m i j * P.lr i) / Q.p1 j := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [e, div_eq_iff (hQ j).ne']; linarith
      have hj := hφ.map_sum_le (t := Finset.univ) (w := fun i => m i j / Q.p1 j)
        (p := fun i => P.lr i) (fun i _ => div_nonneg (hm0 i j) (hQ j).le) hw
        fun i _ => Set.mem_univ _
      simp only [smul_eq_mul] at hj
      rw [hmean] at hj
      have := mul_le_mul_of_nonneg_left hj (hQ j).le
      refine this.trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hQ j).ne'
      field_simp
    refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hm1]
  have h31 : P.LRConvexOrder Q → P.Blackwell Q := by
    intro h
    refine claim_4_blackwell_decision.2 fun w0 w1 => ?_
    let φ : ℝ → ℝ := fun x =>
      Finset.univ.sup' Finset.univ_nonempty fun a : κ => w0 a * (1 - x) + w1 a
    have hφ : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => Finset.sup'_le _ _ fun c _ => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (Finset.le_sup'
        (fun a : κ => w0 a * (1 - x) + w1 a) (Finset.mem_univ c)) ha
      have h2 := mul_le_mul_of_nonneg_left (Finset.le_sup'
        (fun a : κ => w0 a * (1 - y) + w1 a) (Finset.mem_univ c)) hb
      have hb' : b = 1 - a := by linarith
      simp only [smul_eq_mul, φ]
      refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
      rw [hb']; ring
    have h1 := h φ hφ
    rw [Q.decisionValue_eq_lr hQ, P.decisionValue_eq_lr hP]; exact h1
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-- **Kim's ranking** (p. 171), in the correct direction. If the likelihood ratio of `P` is a
mean-preserving spread of that of `Q`, then `P` is weakly more efficient than `Q`, for every
utility function, reservation utility and disutility of effort. -/
theorem kim_ranking (hP : ∀ i, 0 < P.p1 i) (hQ : ∀ j, 0 < Q.p1 j) (h : P.LRSpread Q)
    (hl : U0 + psi ∈ U.levels) (hf : ∃ v, Q.LevelFeasible U U0 psi v) :
    P.WeaklyMoreEfficient Q U U0 psi :=
  (proposition_4_8 ((kim_tfae hP hQ).1.2 h) hl hf).2

end InfoStructure

/-- The cost of effort in the two-outcome model, as the cost of an information structure. -/
theorem Binary.implementationCost_eq {B : Binary} {U : Utility} {U0 : ℝ}
    (hb : (B.binding U0).InSet U.levels) :
    B.toInfo.implementationCost U U0 B.psi = B.secondBestCost U U0 := by
  rw [(Binary.isCostMin_iff_info.1 (Binary.binding_isCostMin hb)).cost_eq, B.toInfo_sum1]; rfl

/-- Two-outcome technologies used in the counterexamples: `(π₀, π₁, ψ)`. -/
def Binary.of (a b c : ℝ) (h0 : 0 ≤ a) (h1 : a < b) (h2 : b < 1) (h3 : 0 < c) : Binary :=
  ⟨a, b, c, h0, h1, h2, h3⟩

/-- `exp (n log x) = x ^ n`, for the numerical comparisons. -/
theorem exp_nat_mul_log {x : ℝ} (hx : 0 < x) (n : ℕ) : Real.exp (n * Real.log x) = x ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

/-- **The direction of the comparison on p. 171 is wrong.** The book says that `π` is more
efficient than `π̂` if the likelihood ratio of `π̂` is a mean-preserving spread of that of `π`.
Here `π̂ = (1/4, 1/2)` and `π = (3/8, 1/2)`, a garbling of it: the ratio of `π̂` is a
mean-preserving spread of that of `π`, and `π` is strictly **less** efficient
(`u(t) = log(1 + t)`, `ψ = log 2`). -/
theorem kim_direction_printed_false :
    ∃ P Q : InfoStructure Bool, (∀ i, 0 < P.p1 i) ∧ (∀ i, 0 < Q.p1 i) ∧ Q.LRSpread P ∧
      Q.implementationCost logUtility 0 (Real.log 2) <
        P.implementationCost logUtility 0 (Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := Binary.of (3 / 8) (1 / 2) (Real.log 2) (by norm_num) (by norm_num) (by norm_num) hl
  let B' := Binary.of (1 / 4) (1 / 2) (Real.log 2) (by norm_num) (by norm_num) (by norm_num) hl
  have hu : ∀ x : Pair, x.InSet logUtility.levels := fun x => ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨B.toInfo, B'.toInfo, B.toInfo_p1_pos, B'.toInfo_p1_pos, ?_, ?_⟩
  · refine (InfoStructure.kim_tfae B'.toInfo_p1_pos B.toInfo_p1_pos).1.1
      ⟨fun i j => if i = j then 3 / 4 else 1 / 4, fun i j => ?_, fun i => ?_, fun j => ?_,
        fun j => ?_⟩
    · cases i <;> cases j <;> norm_num
    · cases i <;> norm_num
    · cases j <;> norm_num [B, B', Binary.of, Binary.toInfo]
    · cases j <;> norm_num [B, B', Binary.of, Binary.toInfo]
  · change B'.toInfo.implementationCost logUtility 0 B'.psi <
      B.toInfo.implementationCost logUtility 0 B.psi
    rw [Binary.implementationCost_eq (hu _), Binary.implementationCost_eq (hu _),
      secondBestCost_log, secondBestCost_log]
    have e1 : (B.binding 0).hi = (5 : ℕ) * Real.log 2 := by
      simp only [B, Binary.binding, Binary.of, Binary.dp]; push_cast; ring
    have e2 : (B'.binding 0).hi = (3 : ℕ) * Real.log 2 := by
      simp only [B', Binary.binding, Binary.of, Binary.dp]; push_cast; ring
    have e3 : (B'.binding 0).lo ≤ 0 := by
      have : (B'.binding 0).lo = -Real.log 2 := by
        simp only [B', Binary.binding, Binary.of, Binary.dp]; ring
      linarith
    rw [e1, e2, exp_nat_mul_log (by norm_num), exp_nat_mul_log (by norm_num)]
    have h1 := Real.exp_le_one_iff.2 e3
    have h2 := Real.exp_pos (B.binding 0).lo
    simp only [B, B', Binary.of] at h1 h2 ⊢
    norm_num
    linarith

/-- The two technologies `(1/2, 3/4)` and `(1/6, 1/2)` with `ψ = 2 log (11/10)`: the second is
cheaper when `u(t) = log(1 + t)`. -/
theorem cost_example (h : 0 < 2 * Real.log (11 / 10)) :
    (Binary.of (1 / 6) (1 / 2) _ (by norm_num) (by norm_num) (by norm_num) h).secondBestCost
        logUtility 0 <
      (Binary.of (1 / 2) (3 / 4) _ (by norm_num) (by norm_num) (by norm_num) h).secondBestCost
        logUtility 0 := by
  set B := Binary.of (1 / 2) (3 / 4) _ (by norm_num) (by norm_num) (by norm_num) h
  set B' := Binary.of (1 / 6) (1 / 2) _ (by norm_num) (by norm_num) (by norm_num) h
  have hx : (0 : ℝ) < 11 / 10 := by norm_num
  rw [secondBestCost_log, secondBestCost_log]
  have e1 : (B.binding 0).hi = (4 : ℕ) * Real.log (11 / 10) := by
    simp only [B, Binary.binding, Binary.of, Binary.dp]; push_cast; ring
  have e2 : (B.binding 0).lo = -((4 : ℕ) * Real.log (11 / 10)) := by
    simp only [B, Binary.binding, Binary.of, Binary.dp]; push_cast; ring
  have e3 : (B'.binding 0).hi = (5 : ℕ) * Real.log (11 / 10) := by
    simp only [B', Binary.binding, Binary.of, Binary.dp]; push_cast; ring
  have e4 : (B'.binding 0).lo = -((1 : ℕ) * Real.log (11 / 10)) := by
    simp only [B', Binary.binding, Binary.of, Binary.dp]; push_cast; ring
  rw [e1, e2, e3, e4, Real.exp_neg, Real.exp_neg, exp_nat_mul_log hx, exp_nat_mul_log hx,
    exp_nat_mul_log hx]
  simp only [B, B', Binary.of]
  norm_num

/-- **The formula on p. 171 is wrong as printed.** It asks that
`(π̂ᵢ₁ - π̂ᵢ₀) / π̂ᵢ₁ = (πᵢ₁ - πᵢ₀) / πᵢ₀ + zᵢ` with `∑ zᵢ = 0` (denominator `πᵢ₀`, and an
unweighted sum), and concludes that `π` is more efficient. With `π = (1/2, 3/4)` and
`π̂ = (1/6, 1/2)` the condition holds, but `π̂` is strictly more efficient. -/
theorem kim_formula_printed_false :
    ∃ (P Q : InfoStructure Bool) (z : Bool → ℝ) (psi : ℝ), 0 < psi ∧ (∀ i, 0 < P.p1 i) ∧
      (∀ i, 0 < P.p0 i) ∧ (∀ i, 0 < Q.p1 i) ∧
      (∀ i, Q.lr i = (P.p1 i - P.p0 i) / P.p0 i + z i) ∧ ∑ i, z i = 0 ∧
      Q.implementationCost logUtility 0 psi < P.implementationCost logUtility 0 psi := by
  have h : 0 < 2 * Real.log (11 / 10) := mul_pos two_pos (Real.log_pos (by norm_num))
  let B := Binary.of (1 / 2) (3 / 4) _ (by norm_num) (by norm_num) (by norm_num) h
  let B' := Binary.of (1 / 6) (1 / 2) _ (by norm_num) (by norm_num) (by norm_num) h
  have hu : ∀ x : Pair, x.InSet logUtility.levels := fun x => ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨B.toInfo, B'.toInfo, fun i => B'.toInfo.lr i -
    (B.toInfo.p1 i - B.toInfo.p0 i) / B.toInfo.p0 i, _, h, B.toInfo_p1_pos, fun i => ?_,
    B'.toInfo_p1_pos, fun i => by ring, ?_, ?_⟩
  · cases i <;> norm_num [B, Binary.of, Binary.toInfo]
  · rw [Fintype.sum_bool]
    norm_num [B, B', InfoStructure.lr, Binary.of, Binary.toInfo]
  · change B'.toInfo.implementationCost logUtility 0 B'.psi <
      B.toInfo.implementationCost logUtility 0 B.psi
    rw [Binary.implementationCost_eq (hu _), Binary.implementationCost_eq (hu _)]
    exact cost_example h

/-- **The converse of Proposition 4.8 fails** (p. 171, "the reverse is not true"): for the agent
`u(t) = log(1 + t)` with `ψ = 2 log (11/10)`, `(1/6, 1/2)` is strictly more efficient than
`(1/2, 3/4)` but not sufficient for it. -/
theorem claim_4_8_converse_false :
    ∃ (P Q : InfoStructure Bool) (psi : ℝ), 0 < psi ∧ (∀ i, 0 < P.p1 i) ∧ (∀ i, 0 < Q.p1 i) ∧
      P.implementationCost logUtility 0 psi < Q.implementationCost logUtility 0 psi ∧
      ¬ P.Blackwell Q := by
  have h : 0 < 2 * Real.log (11 / 10) := mul_pos two_pos (Real.log_pos (by norm_num))
  let B := Binary.of (1 / 2) (3 / 4) _ (by norm_num) (by norm_num) (by norm_num) h
  let B' := Binary.of (1 / 6) (1 / 2) _ (by norm_num) (by norm_num) (by norm_num) h
  have hu : ∀ x : Pair, x.InSet logUtility.levels := fun x => ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨B'.toInfo, B.toInfo, _, h, B'.toInfo_p1_pos, B.toInfo_p1_pos, ?_, ?_⟩
  · change B'.toInfo.implementationCost logUtility 0 B'.psi <
      B.toInfo.implementationCost logUtility 0 B.psi
    rw [Binary.implementationCost_eq (hu _), Binary.implementationCost_eq (hu _)]
    exact cost_example h
  · rintro ⟨k, hk0, -, h0, h1⟩
    have e0 := h0 false
    have e1 := h1 false
    rw [Fintype.sum_bool] at e0 e1
    norm_num [B, B', Binary.of, Binary.toInfo] at e0 e1
    linarith [hk0 true false, hk0 false false]

end Incentives.MoralHazard
