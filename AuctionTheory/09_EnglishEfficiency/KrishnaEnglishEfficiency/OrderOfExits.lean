/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.BreakEvenStrategies
import KrishnaEnglishEfficiency.ValuationExamples
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The order in which bidders drop out

Krishna, *Auction Theory*, Section 9.6, p. 141. In general the bidder who drops out first need not
have the lowest value (Example 9.2). He does have the lowest value among the active bidders, at
every stage of the break-even equilibrium,

* if values are separable into private and common components (`claim_9_6_separable`), and
* in the symmetric model (`claim_9_6_symmetric`): `v_i(x)` depends on `x_i` and symmetrically on the
  signals of the others, and a signal affects its owner more than the others, at every profile.
  Such valuations satisfy the average crossing condition (`symmetric_averageCrossing`).
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At every stage of the break-even equilibrium, those who leave are the active bidders with the
lowest exit prices on the break-even path that ends at the signals `x`. -/
theorem leavers_lowest_exit {V : Valuations ι} (H : HasBreakEvenPaths V) {x : ι → ℝ}
    (hx : x ∈ V.box) (n : ℕ) {i k : ι}
    (hi : i ∈ leavers (plansAt (breakEvenStrategy V) x)
      (clockStage (plansAt (breakEvenStrategy V) x) n))
    (hk : k ∈ (clockStage (plansAt (breakEvenStrategy V) x) n).active) :
    exitTime V x i (x i) ≤ exitTime V x k (x k) := by
  have hreg : RegularPlans ∅ (fun i => exitTime V x i (x i)) (plansAt (breakEvenStrategy V) x) := by
    have := breakEvenStrategy_regular H (J := ∅) hx
      (s := plansAt (breakEvenStrategy V) x) fun i _ => rfl
    rwa [capsWith_empty] at this
  have hσ := (hreg.stage (fun i => exitTime_nonneg i _) (by simp) n).resolve_right
    fun h => h (Finset.empty_subset _)
  by_cases hc : 2 ≤ (clockStage (plansAt (breakEvenStrategy V) x) n).active.card
  · obtain ⟨hmin, hiff⟩ := hreg.leavers hσ hc (by simp) fun i _ => Finset.notMem_empty i
    exact ((hiff i).1 hi).2.trans_le (hmin k (Finset.mem_sdiff.2 ⟨hk, Finset.notMem_empty k⟩))
  · rw [Finset.card_le_one.1 (by omega) i (leavers_subset _ _ hi) k hk]

omit [DecidableEq ι] in
/-- When the path with caps `x` reaches the exit price `p` of bidder `i`, the values of `i` and of
every bidder `k` with a later exit equal `p`, and `i` has reached his signal. -/
theorem values_at_exit {V : Valuations ι} (H : HasBreakEvenPaths V) {x : ι → ℝ} (hx : x ∈ V.box)
    {i k : ι} (h : exitTime V x i (x i) ≤ exitTime V x k (x k)) :
    ∃ z ∈ V.box, z ≤ x ∧ z i = x i ∧ V.v i z = exitTime V x i (x i) ∧
      V.v k z = exitTime V x i (x i) ∧ ∀ l, V.v l z ≤ exitTime V x i (x i) := by
  have h0 := exitTime_nonneg (V := V) (c := x) i (x i)
  have hs := breakEvenPath_spec H hx h0
  refine ⟨_, breakEvenPath_mem H hx h0, hs.2.1, breakEvenPath_exitTime H hx (hx.1 i) le_rfl,
    v_exitTime H hx le_rfl, ?_, fun l => (hs.2.2 l).1⟩
  rcases h.lt_or_eq with hlt | heq
  · exact (hs.2.2 k).2 ((lt_exitTime_iff H hx le_rfl h0).1 hlt)
  · rw [heq]; exact v_exitTime H hx le_rfl

/-! ### Separable values -/

/-- **Separable values: bidders drop out in the order of their values** (Krishna, p. 141). -/
theorem claim_9_6_separable (V : Valuations ι) {u u' : ι → ℝ → ℝ} {w : (ι → ℝ) → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i) + w x)
    (hu : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), HasDerivWithinAt (u i) (u' i t) (Set.Icc 0 (V.ω i)) t)
    (hpos : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), 0 < u' i t) {x : ι → ℝ} (hx : x ∈ V.box) (n : ℕ)
    {i k : ι}
    (hi : i ∈ leavers (plansAt (breakEvenStrategy V) x)
      (clockStage (plansAt (breakEvenStrategy V) x) n))
    (hk : k ∈ (clockStage (plansAt (breakEvenStrategy V) x) n).active) :
    V.v i x ≤ V.v k x := by
  have H := averageCrossing_hasBreakEvenPaths (separable_averageCrossing V hv hu hpos)
  obtain ⟨z, hz, hzx, hzi, h1, h2, -⟩ := values_at_exit H hx (leavers_lowest_exit H hx n hi hk)
  have hmono : MonotoneOn (u k) (Set.Icc 0 (V.ω k)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := u' k) (convex_Icc _ _)
      (fun t ht => (hu k t ht).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · exact (hu k t (interior_subset ht)).mono interior_subset
    · exact (hpos k t (interior_subset ht)).le
  have h3 := hmono ⟨hz.1 k, hz.2 k⟩ ⟨hx.1 k, hx.2 k⟩ (hzx k)
  rw [hv i z hz, hzi] at h1
  rw [hv k z hz] at h2
  rw [hv i x hx, hv k x hx]
  linarith

/-! ### The symmetric model -/

/-- **Symmetric valuations** (Krishna, p. 141): signals have the same range, and renaming the
bidders renames the values: `v_{e(i)}(x) = v_i(x ∘ e)` for every permutation `e`. Equivalently,
`v_i(x) = u(x_i, x_{-i})` with the same `u` for all, symmetric in `x_{-i}`. -/
def IsSymmetric (V : Valuations ι) : Prop :=
  (∀ i j, V.ω i = V.ω j) ∧
    ∀ (e : Equiv.Perm ι) (i : ι), ∀ x ∈ V.box, V.v (e i) x = V.v i (x ∘ e)

/-- Strict single crossing at all signal profiles, not only where the values are maximal. -/
def CrossingEverywhere (V : Valuations ι) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ V.box, V.dv i j x < V.dv j j x

omit [Fintype ι] in
/-- Exchanging two equal coordinates changes nothing. -/
theorem comp_swap_eq {x : ι → ℝ} {i k : ι} (h : x i = x k) : x ∘ Equiv.swap i k = x := by
  funext l
  rw [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

omit [DecidableEq ι] in
/-- Equal signals give equal values. -/
theorem IsSymmetric.eq_of_eq {V : Valuations ι} (hS : IsSymmetric V) {x : ι → ℝ} (hx : x ∈ V.box)
    {i k : ι} (h : x i = x k) : V.v k x = V.v i x := by
  classical
  have := hS.2 (Equiv.swap i k) i x hx
  rwa [Equiv.swap_apply_left, comp_swap_eq h] at this

omit [DecidableEq ι] in
/-- The bidder with the higher signal has the higher value. -/
theorem IsSymmetric.lt_of_lt {V : Valuations ι} (hS : IsSymmetric V) (hC : CrossingEverywhere V)
    {x : ι → ℝ} (hx : x ∈ V.box) {i k : ι} (h : x i < x k) : V.v i x < V.v k x := by
  classical
  have hik : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
  have hmem : ∀ t ∈ Set.Icc (x i) (x k), t ∈ Set.Icc 0 (V.ω k) := fun t ht =>
    ⟨(hx.1 i).trans ht.1, ht.2.trans (hx.2 k)⟩
  have hbox : ∀ t ∈ Set.Icc (x i) (x k), Function.update x k t ∈ V.box := fun t ht =>
    Valuations.update_mem_Icc hx (hmem t ht)
  have hder : ∀ l, ∀ t ∈ Set.Icc (x i) (x k), HasDerivWithinAt
      (fun t => V.v l (Function.update x k t)) (V.dv l k (Function.update x k t))
      (Set.Icc 0 (V.ω k)) t := by
    intro l t ht
    have := V.equation_9_2 l k (hbox t ht)
    simpa using this
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope
    (fun t => V.v k (Function.update x k t) - V.v i (Function.update x k t))
    (fun t => V.dv k k (Function.update x k t) - V.dv i k (Function.update x k t)) h
    (fun t ht => ((hder k t ht).sub (hder i t ht)).continuousWithinAt.mono hmem) fun t ht => by
      have ht' := Set.Ioo_subset_Icc_self ht
      refine ((hder k t ht').sub (hder i t ht')).hasDerivAt (Icc_mem_nhds ?_ ?_)
      · exact (hx.1 i).trans_lt ht.1
      · exact ht.2.trans_le (hx.2 k)
  have hpos := sub_pos.2 (hC i k hik _ (hbox c (Set.Ioo_subset_Icc_self hc)))
  rw [hc', lt_div_iff₀ (sub_pos.2 h), zero_mul] at hpos
  have heq := hS.eq_of_eq (hbox (x i) ⟨le_rfl, h.le⟩) (i := i) (k := k) (by
    rw [Function.update_of_ne hik, Function.update_self])
  rw [Function.update_eq_self] at hpos
  linarith

omit [DecidableEq ι] in
/-- **The symmetric model satisfies the average crossing condition**, provided a signal always
affects its owner more than the others. -/
theorem symmetric_averageCrossing {V : Valuations ι} (hS : IsSymmetric V)
    (hC : CrossingEverywhere V) : V.AverageCrossing := by
  classical
  intro A x hx hA i hi j hj hij
  rw [lt_average_iff ⟨i, hi⟩, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  have hsig : ∀ k ∈ A, x i = x k := by
    intro k hk
    rcases lt_trichotomy (x i) (x k) with h | h | h
    · exact absurd (hA i hi k) (not_le.2 (hS.lt_of_lt hC hx h))
    · exact h
    · exact absurd (hA k hk i) (not_le.2 (hS.lt_of_lt hC hx h))
  refine Finset.sum_lt_sum (fun k hk => ?_) ⟨j, hj, hC i j hij x hx⟩
  by_cases hkj : k = j
  · rw [hkj]; exact (hC i j hij x hx).le
  refine le_of_eq (V.dv_unique hx ?_)
  refine (V.equation_9_2 k j hx).congr (fun t ht => ?_) ?_
  · refine (hS.eq_of_eq (Valuations.update_mem_Icc hx ht) ?_).symm
    rw [Function.update_of_ne hij, Function.update_of_ne hkj, hsig k hk]
  · rw [Function.update_eq_self]
    exact (hS.eq_of_eq hx (hsig k hk)).symm

/-- **The symmetric model: bidders drop out in the order of their values** (Krishna, p. 141). -/
theorem claim_9_6_symmetric {V : Valuations ι} (hS : IsSymmetric V) (hC : CrossingEverywhere V)
    {x : ι → ℝ} (hx : x ∈ V.box) (n : ℕ) {i k : ι}
    (hi : i ∈ leavers (plansAt (breakEvenStrategy V) x)
      (clockStage (plansAt (breakEvenStrategy V) x) n))
    (hk : k ∈ (clockStage (plansAt (breakEvenStrategy V) x) n).active) :
    V.v i x ≤ V.v k x := by
  have hV := symmetric_averageCrossing hS hC
  have H := averageCrossing_hasBreakEvenPaths hV
  obtain ⟨z, hz, hzx, hzi, h1, h2, -⟩ := values_at_exit H hx (leavers_lowest_exit H hx n hi hk)
  have hzk : z i = z k := by
    rcases lt_trichotomy (z i) (z k) with h | h | h
    · exact absurd (h1.trans h2.symm) (hS.lt_of_lt hC hz h).ne
    · exact h
    · exact absurd (h2.trans h1.symm) (hS.lt_of_lt hC hz h).ne
  rcases (hzi ▸ hzk ▸ hzx k : x i ≤ x k).lt_or_eq with h | h
  · exact (hS.lt_of_lt hC hx h).le
  · exact (hS.eq_of_eq hx h).ge

/-- Three bidders with `v_i(x) = x_i + (1/3) (x_1 + x_2 + x_3)`: a symmetric model with
interdependent values. -/
noncomputable def symmetricValuations : Valuations (Fin 3) :=
  Valuations.linear (fun i j => (if i = j then 1 else 0) + 1/3) (fun _ => 1) (fun _ => one_pos)
    (fun i j => by split_ifs <;> norm_num) (fun i => by simp; norm_num)

/-- The hypotheses of `claim_9_6_symmetric` can be satisfied. -/
theorem symmetricValuations_symmetric :
    IsSymmetric symmetricValuations ∧ CrossingEverywhere symmetricValuations := by
  refine ⟨⟨fun _ _ => rfl, fun e i x _ => ?_⟩, fun i j hij x _ => ?_⟩
  · simp only [symmetricValuations, Valuations.linear, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply]
    rw [Equiv.sum_comp e fun j => 1/3 * x j]
  · simp only [symmetricValuations, Valuations.linear, hij, ↓reduceIte]
    norm_num

end Krishna.EnglishEfficiency
