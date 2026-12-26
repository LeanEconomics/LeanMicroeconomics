/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.EventsHedging
import GilboaChoquetUtility.ProbabilityDistortion

/-!
# Rank-dependent utility

Gilboa, *Theory of Decision under Uncertainty*, Section 17.4 (pp. 222-224).

For a lottery `(x₁, p₁; ...; xₙ, pₙ)` with `x₁ ≥ ... ≥ xₙ`, rank-dependent utility applies the
distortion `f` to the decumulative probabilities `p₁ + ... + pᵢ` (`rankDependentValue`).

* The second form of `U` and `V` on p. 223 uses the convention `xₙ₊₁ = 0`. It needs `u 0 = 0`,
  which the text assumes on p. 221 but not here; otherwise the two sides differ by `u 0`.
* `V` is an expected utility with the probability vector `decisionWeight f p`, which depends on
  the outcomes only through their ranking.
* If `μ` is the underlying probability on a state space, `V` is the Choquet integral of `u` for the
  capacity `f ∘ μ`. Hence `V` does not depend on the representation of the lottery, and it is
  continuous and respects first order stochastic dominance.
* Some capacities are not of the form `f ∘ μ`.
-/

namespace Gilboa.ChoquetUtility

open Topkis.ConvexGames

/-- The decumulative probability `p₁ + ... + pₖ` (Gilboa, p. 223). -/
def cumulative {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter fun i : Fin n => (i : ℕ) < k, p i

theorem cumulative_zero {n : ℕ} (p : Fin n → ℝ) : cumulative p 0 = 0 := by simp [cumulative]

theorem cumulative_top {n : ℕ} (p : Fin n → ℝ) : cumulative p n = ∑ i, p i := by
  simp [cumulative]

theorem cumulative_succ {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    cumulative p (i + 1) = cumulative p i + p i := by
  have e : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i + 1) =
      insert i (Finset.univ.filter fun j : Fin n => (j : ℕ) < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [cumulative, e, Finset.sum_insert (by simp), add_comm]
  rfl

theorem cumulative_mono {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) : Monotone (cumulative p) :=
  fun _ _ hkl => Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans_le hkl) fun i _ _ => hp i

theorem cumulative_mem_Icc {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVector p) (k : ℕ) :
    cumulative p k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun i _ => hp.nonneg i, hp.total ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hp.nonneg i⟩

/-- **Rank-dependent utility** (Gilboa, p. 223): `∑ᵢ f(p₁ + ... + pᵢ) [u(xᵢ) - u(xᵢ₊₁)]` with the
convention `xₙ₊₁ = 0`. The outcomes are listed in non-increasing order. -/
def rankDependentValue {n : ℕ} (f u : ℝ → ℝ) (x p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, f (cumulative p (i + 1)) * (u (x i) - u (nextValue x i))

/-- The weight `qᵢ = f(p₁ + ... + pᵢ) - f(p₁ + ... + pᵢ₋₁)` (Gilboa, p. 223). -/
def decisionWeight {n : ℕ} (f : ℝ → ℝ) (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  f (cumulative p (i + 1)) - f (cumulative p i)

/-- **The second form of `V`** (Gilboa, p. 223): `V = ∑ᵢ [f(p₁ + ... + pᵢ) - f(p₁ + ... + pᵢ₋₁)]
u(xᵢ)`. The condition `u 0 = 0` is needed because of the convention `xₙ₊₁ = 0`. -/
theorem claim_17_4_weights {f u : ℝ → ℝ} (hf : f 0 = 0) (hu : u 0 = 0) {n : ℕ}
    (x p : Fin n → ℝ) :
    rankDependentValue f u x p = ∑ i, decisionWeight f p i * u (x i) := by
  have h1 := sum_by_parts (fun i => u (x i)) (W := fun k => f (cumulative p k))
    (by rw [cumulative_zero, hf])
  have h2 : ∀ i, u (nextValue x i) = nextValue (fun i => u (x i)) i := fun i => by
    unfold nextValue
    split_ifs
    · rfl
    · exact hu
  rw [rankDependentValue]
  simp only [h2]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, h1]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Expected utility by decumulative probabilities** (Gilboa, p. 223):
`∑ᵢ pᵢ u(xᵢ) = ∑ᵢ (p₁ + ... + pᵢ) [u(xᵢ) - u(xᵢ₊₁)]` with `xₙ₊₁ = 0`, if `u 0 = 0`. -/
theorem claim_17_4_expected_utility {u : ℝ → ℝ} (hu : u 0 = 0) {n : ℕ} (x p : Fin n → ℝ) :
    ∑ i, p i * u (x i) =
      ∑ i : Fin n, cumulative p (i + 1) * (u (x i) - u (nextValue x i)) := by
  have h := claim_17_4_weights (f := id) rfl hu x p
  simp only [rankDependentValue, decisionWeight, id_eq, cumulative_succ, add_sub_cancel_left] at h
  simp only [cumulative_succ]
  exact h.symm

/-- Without `u 0 = 0` the two sides differ by `(∑ᵢ pᵢ) u 0`. -/
theorem claim_17_4_expected_utility_general (u : ℝ → ℝ) {n : ℕ} (x p : Fin n → ℝ) :
    ∑ i, p i * u (x i) =
      ∑ i : Fin n, cumulative p (i + 1) * (u (x i) - u (nextValue x i)) + (∑ i, p i) * u 0 := by
  have h := claim_17_4_expected_utility (u := fun y => u y - u 0) (sub_self _) x p
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h ⊢
  linarith

/-- **The formula of p. 223 is false without `u 0 = 0`**: for a sure outcome `1` and `u = 1` the
expected utility is `1`, but the sum over decumulative probabilities is `0`. The same example with
`f p = p` refutes the second form of `V`. -/
theorem claim_17_4_expected_utility_printed_false : ∃ (u : ℝ → ℝ) (x p : Fin 1 → ℝ),
    Monotone u ∧ IsProbVector p ∧ Antitone x ∧ (∀ i, 0 ≤ x i) ∧
    ∑ i, p i * u (x i) ≠
      ∑ i : Fin 1, cumulative p (i + 1) * (u (x i) - u (nextValue x i)) ∧
    rankDependentValue id u x p ≠ ∑ i, decisionWeight id p i * u (x i) := by
  have h1 : cumulative (fun _ : Fin 1 => (1 : ℝ)) 1 = 1 := by
    rw [cumulative_top]
    simp
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ _ _ => le_rfl, ⟨fun _ => zero_le_one, by simp⟩,
    fun _ _ _ => le_rfl, fun _ => zero_le_one, by simp, ?_⟩
  simp [rankDependentValue, decisionWeight, h1, cumulative_zero]

/-- **The weights are a probability vector** (Gilboa, p. 223). -/
theorem claim_17_4_weights_prob {f : ℝ → ℝ} (hf : IsDistortion f) {n : ℕ} {p : Fin n → ℝ}
    (hp : IsProbVector p) : IsProbVector (decisionWeight f p) := by
  refine ⟨fun i => sub_nonneg.2 (hf.mono (cumulative_mem_Icc hp _) (cumulative_mem_Icc hp _)
    (cumulative_mono hp.nonneg (Nat.le_succ _))), ?_⟩
  simp only [decisionWeight]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (cumulative p (i + 1)) - f (cumulative p i)) n,
    Finset.sum_range_sub (fun i => f (cumulative p i)), cumulative_top, cumulative_zero, hp.total,
    hf.one, hf.zero, sub_zero]

/-! ### Rank-dependent utility as a Choquet integral -/

variable {S : Type*} [Fintype S]

/-- The capacity `f ∘ μ` (Gilboa, p. 224). -/
def distortedSet (f : ℝ → ℝ) (μ : S → ℝ) (A : Finset S) : ℝ := f (probSet μ A)

theorem distortedSet_isCapacity {f : ℝ → ℝ} (hf : IsDistortion f) {μ : S → ℝ}
    (hμ : IsProbVector μ) : IsCapacity (distortedSet f μ) :=
  ⟨by rw [distortedSet, hμ.isCapacity.empty, hf.zero], fun A B hAB =>
    hf.mono (hμ.isCapacity.mem_Icc A) (hμ.isCapacity.mem_Icc B) (hμ.isCapacity.mono A B hAB),
    by rw [distortedSet, hμ.isCapacity.univ, hf.one]⟩

omit [Fintype S] in
/-- The probability of the first events is the decumulative probability. -/
theorem probSet_firstEvents [DecidableEq S] (μ : S → ℝ) {n : ℕ} {E : Fin n → Finset S}
    (hE : ∀ i j, i ≠ j → Disjoint (E i) (E j)) (k : ℕ) :
    probSet μ (firstEvents E k) = cumulative (fun i => probSet μ (E i)) k :=
  Finset.sum_biUnion fun i _ j _ hij => hE i j hij

/-- **Rank-dependent utility is Choquet expected utility** (Gilboa, p. 224): let `μ` be the
probability on the states and let the random variable `Y = (x₁, E₁; ...; xₙ, Eₙ)` have the
distribution `(x₁, p₁; ...; xₙ, pₙ)`, that is `pᵢ = μ(Eᵢ)`. For `v = f ∘ μ` and non-decreasing `u`
with `u 0 = 0`, `∫ u(Y) dv` is the rank-dependent utility defined by `f`. -/
theorem claim_17_4_choquet {f u : ℝ → ℝ} (hf : f 0 = 0) (hu : Monotone u)
    (hu0 : u 0 = 0) (μ : S → ℝ) {Y : S → ℝ} {n : ℕ} {x : Fin n → ℝ} {E : Fin n → Finset S}
    (h : IsRepresentation x E Y) (hx : Antitone x) :
    choquet (distortedSet f μ) (fun s => u (Y s)) =
      rankDependentValue f u x fun i => probSet μ (E i) := by
  classical
  have h1 : IsRepresentation (fun i => u (x i)) E fun s => u (Y s) :=
    ⟨h.disjoint, h.cover, fun j s hs => by rw [h.value j s hs]⟩
  have h0 : distortedSet f μ ∅ = 0 := by simp [distortedSet, probSet, hf]
  rw [claim_16_3_increments h0 h1 fun i j hij => hu (hx hij), claim_17_4_weights hf hu0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [decisionWeight, distortedSet, distortedSet, probSet_firstEvents μ h.disjoint,
    probSet_firstEvents μ h.disjoint, mul_comm]

/-- Every lottery in decreasing order has the rank-dependent utility of a Choquet integral, on the
states `1, ..., n` with the probabilities `pᵢ` (Gilboa, p. 224). -/
theorem claim_17_4_choquet_canonical {f u : ℝ → ℝ} (hf : f 0 = 0) (hu : Monotone u)
    (hu0 : u 0 = 0) {n : ℕ} {x : Fin n → ℝ} (hx : Antitone x) (p : Fin n → ℝ) :
    choquet (distortedSet f p) (fun i => u (x i)) = rankDependentValue f u x p := by
  have h : IsRepresentation x (fun i => ({i} : Finset (Fin n))) x :=
    ⟨fun i j hij => Finset.disjoint_singleton.2 hij, fun i => ⟨i, Finset.mem_singleton_self i⟩,
      fun j s hs => by rw [Finset.mem_singleton.1 hs]⟩
  rw [claim_17_4_choquet hf hu hu0 p h hx]
  simp [probSet]

omit [Fintype S] in
/-- **No ambiguity** (Gilboa, pp. 221-224): two ways to write the same random variable, for
instance with equal outcomes merged or split, have the same rank-dependent utility. -/
theorem claim_17_4_representations [Finite S] {f u : ℝ → ℝ} (hf : f 0 = 0) (hu : Monotone u)
    (hu0 : u 0 = 0) (μ : S → ℝ) {Y : S → ℝ} {n m : ℕ} {x : Fin n → ℝ} {E : Fin n → Finset S}
    {y : Fin m → ℝ} {F : Fin m → Finset S} (h : IsRepresentation x E Y) (hx : Antitone x)
    (h' : IsRepresentation y F Y) (hy : Antitone y) :
    rankDependentValue f u x (fun i => probSet μ (E i)) =
      rankDependentValue f u y fun i => probSet μ (F i) := by
  have := Fintype.ofFinite S
  rw [← claim_17_4_choquet hf hu hu0 μ h hx, ← claim_17_4_choquet hf hu hu0 μ h' hy]

/-- The prospect of p. 221 in its two forms: both have the value `f (p + q) u(a)`. -/
theorem claim_17_4_merged {f u : ℝ → ℝ} (hf : f 0 = 0) (hu0 : u 0 = 0) (a p q : ℝ) :
    rankDependentValue f u ![a, a, 0] ![p, q, 1 - p - q] = f (p + q) * u a ∧
    rankDependentValue f u ![a, 0] ![p + q, 1 - p - q] = f (p + q) * u a := by
  constructor
  · rw [claim_17_4_weights hf hu0, Fin.sum_univ_three]
    have h0 : cumulative ![p, q, 1 - p - q] 1 = p := by
      have := cumulative_succ ![p, q, 1 - p - q] 0
      rw [Fin.val_zero, cumulative_zero, zero_add, zero_add] at this
      exact this
    have h1 : cumulative ![p, q, 1 - p - q] 2 = p + q := by
      have := cumulative_succ ![p, q, 1 - p - q] 1
      rw [Fin.val_one, h0] at this
      exact this
    simp only [decisionWeight, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, h0, h1,
      cumulative_zero, hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hu0]
    ring
  · rw [claim_17_4_weights hf hu0, Fin.sum_univ_two]
    have h0 : cumulative ![p + q, 1 - p - q] 1 = p + q := by
      have := cumulative_succ ![p + q, 1 - p - q] 0
      rw [Fin.val_zero, cumulative_zero, zero_add, zero_add] at this
      exact this
    simp only [decisionWeight, Fin.val_zero, zero_add, h0, cumulative_zero, hf,
      Matrix.cons_val_zero, Matrix.cons_val_one, hu0]
    ring

/-- **Continuity** (Gilboa, p. 222): the rank-dependent utility of a random variable is continuous
in the outcomes, for a continuous utility. -/
theorem claim_17_4_continuous {f u : ℝ → ℝ} (hf : IsDistortion f) (hu : Continuous u) {μ : S → ℝ}
    (hμ : IsProbVector μ) :
    Continuous fun Y : S → ℝ => choquet (distortedSet f μ) fun s => u (Y s) :=
  (claim_16_3_continuous (distortedSet_isCapacity hf hμ)).comp
    (continuous_pi fun s => hu.comp (continuous_apply s))

/-- **First order stochastic dominance** (Gilboa, p. 222 and footnote 118): if `Y` gives at least
every level `t` with weakly higher probability than `Z`, then its rank-dependent utility is weakly
higher. The two random variables may live on different state spaces. -/
theorem claim_17_4_dominance {T : Type*} [Fintype T] {f u : ℝ → ℝ} (hf : IsDistortion f)
    (hu : Monotone u) {μ : S → ℝ} {ν : T → ℝ} (hμ : IsProbVector μ) (hν : IsProbVector ν)
    {Y : S → ℝ} {Z : T → ℝ} (h : ∀ t, probSet ν (upperLevel Z t) ≤ probSet μ (upperLevel Y t)) :
    choquet (distortedSet f ν) (fun s => u (Z s)) ≤
      choquet (distortedSet f μ) fun s => u (Y s) := by
  classical
  have cμ := distortedSet_isCapacity hf hμ
  have cν := distortedSet_isCapacity hf hν
  -- the events `{u(Y) ≥ t}` are events `{Y ≥ c}`
  have key : ∀ t, distortedSet f ν (upperLevel (fun s => u (Z s)) t) ≤
      distortedSet f μ (upperLevel (fun s => u (Y s)) t) := by
    intro t
    let V : Finset ℝ :=
      (Finset.univ.image Y ∪ Finset.univ.image Z).filter fun r => t ≤ u r
    by_cases hV : V.Nonempty
    · have hmin := V.min'_mem hV
      have e1 : upperLevel (fun s => u (Y s)) t = upperLevel Y (V.min' hV) := by
        ext s
        rw [mem_upperLevel, mem_upperLevel]
        exact ⟨fun hs => V.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ s)), hs⟩),
          fun hs => (Finset.mem_filter.1 hmin).2.trans (hu hs)⟩
      have e2 : upperLevel (fun s => u (Z s)) t = upperLevel Z (V.min' hV) := by
        ext s
        rw [mem_upperLevel, mem_upperLevel]
        exact ⟨fun hs => V.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ s)), hs⟩),
          fun hs => (Finset.mem_filter.1 hmin).2.trans (hu hs)⟩
      rw [e1, e2]
      exact hf.mono (hν.isCapacity.mem_Icc _) (hμ.isCapacity.mem_Icc _) (h _)
    · have e2 : upperLevel (fun s => u (Z s)) t = ∅ :=
        Finset.eq_empty_iff_forall_notMem.2 fun s hs => hV ⟨Z s, Finset.mem_filter.2
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)),
            (mem_upperLevel (f := fun s => u (Z s))).1 hs⟩⟩
      rw [e2, cν.empty]
      exact (cμ.mem_Icc _).1
  obtain ⟨m, M, hmM, hY, hZ⟩ := exists_bounds (fun s => u (Y s)) fun s => u (Z s)
  rw [choquet_eq_integral cν.empty (fun s => (hZ s).1) fun s => (hZ s).2,
    choquet_eq_integral cμ.empty (fun s => (hY s).1) fun s => (hY s).2, cν.univ, cμ.univ,
    add_le_add_iff_left]
  exact intervalIntegral.integral_mono_on hmM
    (claim_16_2_level_antitone cν.mono _).intervalIntegrable
    (claim_16_2_level_antitone cμ.mono _).intervalIntegrable fun t _ => key t

/-- **The weights depend on the outcomes only through their ranking** (Gilboa, p. 224): two random
variables that are ranked in the same way have a common probability vector `q` on the states. -/
theorem claim_17_4_rank_only {f u : ℝ → ℝ} (hf : IsDistortion f) (hu : Monotone u) {μ : S → ℝ}
    (hμ : IsProbVector μ) {Y Z : S → ℝ} (h : Comonotonic Y Z) :
    ∃ q : S → ℝ, IsProbVector q ∧
      choquet (distortedSet f μ) (fun s => u (Y s)) = ∑ s, q s * u (Y s) ∧
      choquet (distortedSet f μ) (fun s => u (Z s)) = ∑ s, q s * u (Z s) := by
  have hc := distortedSet_isCapacity hf hμ
  obtain ⟨π, hY, hZ⟩ := claim_16_3_common_perm.2 h
  exact ⟨greedy (distortedSet f μ) π, (claim_16_3_perm_prob hc π).1,
    choquet_eq_greedy hc.empty fun i j hij => hu (hY hij),
    choquet_eq_greedy hc.empty fun i j hij => hu (hZ hij)⟩

/-- **Different rankings give different weights** (Gilboa, p. 224): for `f p = p²` and two equally
likely states no vector `q` gives the rank-dependent utility of all random variables. -/
theorem claim_17_4_rank_dependence :
    IsDistortion (fun p => p ^ 2) ∧ IsProbVector (fun _ : Fin 2 => (1 / 2 : ℝ)) ∧
    ¬ ∃ q : Fin 2 → ℝ, ∀ Y : Fin 2 → ℝ,
      choquet (distortedSet (fun p => p ^ 2) fun _ => 1 / 2) Y = ∑ s, q s * Y s := by
  have h0 : distortedSet (fun p => p ^ 2) (fun _ : Fin 2 => (1 / 2 : ℝ)) ∅ = 0 := by
    simp [distortedSet, probSet]
  refine ⟨⟨fun a ha b _ hab => pow_le_pow_left₀ ha.1 hab 2, by norm_num, by norm_num⟩,
    ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩, fun h => ?_⟩
  have h1 := (claim_16_3_perm_dependence h0).1 h {0} {1} (by decide)
  have h2 : (({0} : Finset (Fin 2)) ∪ {1}) = Finset.univ := by decide
  rw [h2] at h1
  norm_num [distortedSet, probSet, Fin.sum_univ_two] at h1

/-- **Rank-dependent utility is a special case** (Gilboa, p. 224): there is a capacity that is not
`f ∘ μ` for any probability `μ` and non-decreasing `f`; `urnCapacity` violates cancellation. -/
theorem claim_17_4_special_case : IsCapacity urnCapacity ∧
    ¬ ∃ (f : ℝ → ℝ) (μ : Fin 3 → ℝ), IsDistortion f ∧ IsProbVector μ ∧
      urnCapacity = distortedSet f μ := by
  obtain ⟨h, h1, h2, -⟩ := claim_16_1_cancellation_fails
  refine ⟨h, fun ⟨f, μ, hf, hμ, he⟩ => ?_⟩
  have hc := hμ.isCapacity
  rw [he] at h1 h2
  have h3 : probSet μ {1} < probSet μ {0} := by
    by_contra hn
    exact not_le.2 h1 (hf.mono (hc.mem_Icc _) (hc.mem_Icc _) (not_lt.1 hn))
  have h4 : probSet μ ({0} ∪ {2}) < probSet μ ({1} ∪ {2}) := by
    by_contra hn
    exact not_le.2 h2 (hf.mono (hc.mem_Icc _) (hc.mem_Icc _) (not_lt.1 hn))
  rw [probSet_additive μ _ _ (by decide), probSet_additive μ _ _ (by decide)] at h4
  linarith

end Gilboa.ChoquetUtility
