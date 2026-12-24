/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TopkisDynamicStochastic.MyopicGeneral

/-!
# Myopic decisions and the dynamic program (Topkis, Subsection 3.8.1, pp. 152-154)

The random element of period `i` has the distribution `law i`.

* `boundValue M law n i y`: the maximal expected present value in period `1` of the profits of the
  periods `i, …, i + n`, given the lower bound `y` in period `i`.
* `decisionValue M law n i x`: the same given the decision `x` in period `i`. For `m = i + n`
  this is the function `g_i(x)` of the book.
* `claim_3_8_deterministic`: with deterministic lower bounds and finite sets of decisions the
  recursion gives the maximum of the present value over all feasible sequences.
* `theorem_3_8_1_recursion`, `theorem_3_8_1_recursion_finite`, `theorem_3_8_1_recursion_compact`:
  **Theorem 3.8.1** for the dynamic program: the greatest myopic decisions maximize `g_i`
  subject to the lower bound in each period and for each realization.
* `theorem_3_8_1_expected`: the greatest myopic decisions have the maximal expected present value
  among all random feasible sequences, in particular among those chosen by decision rules.
* `theorem_3_8_1_instance`: concrete data with a random lower bound.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {α Ω : Type*}

/-- The present value of the profits of the periods `i, …, i + n`. -/
noncomputable def tailProfit (M : MyopicModel α Ω) : ℕ → ℕ → (ℕ → α) → ℝ
  | 0, i, x => M.disc i * M.f (x i) i
  | n + 1, i, x => M.disc i * M.f (x i) i + tailProfit M n (i + 1) x

/-- `tailProfit` as a sum. -/
theorem tailProfit_eq_sum (M : MyopicModel α Ω) (x : ℕ → α) (n i : ℕ) :
    tailProfit M n i x = ∑ j ∈ Finset.Icc i (i + n), M.disc j * M.f (x j) j := by
  induction n generalizing i with
  | zero => rw [tailProfit, add_zero, Finset.Icc_self, Finset.sum_singleton]
  | succ n ih =>
    have h : Finset.Icc i (i + (n + 1)) = insert i (Finset.Icc (i + 1) (i + 1 + n)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [tailProfit, ih, h, Finset.sum_insert (by simp)]

/-- The present value of all profits is the present value from period `1` on. -/
theorem profit_eq_tailProfit (M : MyopicModel α Ω) (x : ℕ → α) (n : ℕ) :
    M.profit (1 + n) x = tailProfit M n 1 x :=
  (tailProfit_eq_sum M x n 1).symm

variable (M : MyopicModel α Ω) (ζ : ℕ → α → α)

/-- A sequence is feasible from period `i` to period `i + n` given the lower bound `y` in period `i`
and the deterministic lower bounds `ζ`. -/
structure IsFeasibleTail [Preorder α] (n i : ℕ) (y : α) (x : ℕ → α) : Prop where
  mem : ∀ j, i ≤ j → j ≤ i + n → x j ∈ M.X j
  initial : y ≤ x i
  lower : ∀ j, i ≤ j → j < i + n → ζ (j + 1) (x j) ≤ x (j + 1)

variable [MeasurableSpace Ω]

/-- The maximal expected present value of the profits of the periods `i, …, i + n` given the lower
bound `y` in period `i` (Topkis, p. 153). -/
noncomputable def boundValue [Preorder α] (M : MyopicModel α Ω) (law : ℕ → Measure Ω) :
    ℕ → ℕ → α → ℝ
  | 0, i, y => sSup ((fun x => M.disc i * M.f x i) '' (M.X i ∩ Set.Ici y))
  | n + 1, i, y => sSup ((fun x => M.disc i * M.f x i +
      ∫ ω, boundValue M law n (i + 1) (M.z (i + 1) x ω) ∂law (i + 1)) '' (M.X i ∩ Set.Ici y))

/-- The maximal expected present value of the profits of the periods `i, …, i + n` given the
decision `x` in period `i`: the function `g_i(x)` of the book for `m = i + n`
(Topkis, pp. 152-153). -/
noncomputable def decisionValue [Preorder α] (M : MyopicModel α Ω) (law : ℕ → Measure Ω) :
    ℕ → ℕ → α → ℝ
  | 0, i, x => M.disc i * M.f x i
  | n + 1, i, x => M.disc i * M.f x i +
      ∫ ω, boundValue M law n (i + 1) (M.z (i + 1) x ω) ∂law (i + 1)

/-- The value given the lower bound is the supremum of the values given the decision. -/
theorem boundValue_eq [Preorder α] (M : MyopicModel α Ω) (law : ℕ → Measure Ω) (n i : ℕ) (y : α) :
    boundValue M law n i y = sSup (decisionValue M law n i '' (M.X i ∩ Set.Ici y)) := by
  cases n <;> rfl

/-- If a decision maximizes the value given the decision, it attains the value given the bound. -/
theorem boundValue_eq_of_argmax [Preorder α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω} {n i : ℕ}
    {x y : α} (hx : x ∈ argmaxOn (decisionValue M law n i) (M.X i ∩ Set.Ici y)) :
    boundValue M law n i y = decisionValue M law n i x := by
  rw [boundValue_eq]
  refine IsGreatest.csSup_eq ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hx.2 w hw

/-- The value functions are **integrable** with respect to the distributions of the random elements
(assumed on p. 152). -/
def IntegrableBounds [Preorder α] (M : MyopicModel α Ω) (law : ℕ → Measure Ω) (m : ℕ) : Prop :=
  ∀ ⦃n i⦄, 1 ≤ i → i + (n + 1) = m → ∀ x ∈ M.X i,
    Integrable (fun ω => boundValue M law n (i + 1) (M.z (i + 1) x ω)) (law (i + 1))

/-! ### Deterministic lower bounds -/

/-- **Deterministic lower bounds** (Topkis, p. 153): if the lower bounds do not depend on the random
elements, the sets of decisions are finite, and each decision leaves some feasible decision in the
next period, the dynamic program computes the maximum of the present value over the feasible
sequences. -/
theorem claim_3_8_deterministic [Preorder α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {ζ : ℕ → α → α} (hz : ∀ i x ω, M.z i x ω = ζ i x)
    (hfin : ∀ i, (M.X i).Finite) (hnext : ∀ i, ∀ x ∈ M.X i,
      (M.X (i + 1) ∩ Set.Ici (ζ (i + 1) x)).Nonempty) (n i : ℕ) {y : α}
    (hy : (M.X i ∩ Set.Ici y).Nonempty) :
    IsGreatest ((tailProfit M n i) '' {x | IsFeasibleTail M ζ n i y x})
      (boundValue M law n i y) := by
  have hint : ∀ n i x, ∫ ω, boundValue M law n (i + 1) (M.z (i + 1) x ω) ∂law (i + 1) =
      boundValue M law n (i + 1) (ζ (i + 1) x) := fun n i x => by
    simp only [hz, integral_const, probReal_univ, one_smul]
  have hatt : ∀ n i y, (M.X i ∩ Set.Ici y).Nonempty →
      ∃ x, x ∈ argmaxOn (decisionValue M law n i) (M.X i ∩ Set.Ici y) := fun n i y h => by
    obtain ⟨x, hx, hx'⟩ := Set.exists_max_image _ (decisionValue M law n i)
      ((hfin i).subset Set.inter_subset_left) h
    exact ⟨x, hx, hx'⟩
  induction n generalizing i y with
  | zero =>
    obtain ⟨x, hx⟩ := hatt 0 i y hy
    rw [boundValue_eq_of_argmax hx]
    refine ⟨⟨fun _ => x, ⟨fun j h1 h2 => ?_, hx.1.2, fun j h1 h2 => by omega⟩, rfl⟩, ?_⟩
    · obtain rfl : j = i := by omega
      exact hx.1.1
    · rintro _ ⟨p, hp', rfl⟩
      have hp : IsFeasibleTail M ζ 0 i y p := hp'
      exact hx.2 (p i) ⟨hp.mem i le_rfl (by omega), hp.initial⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := hatt (n + 1) i y hy
    rw [boundValue_eq_of_argmax hx]
    constructor
    · obtain ⟨⟨p, hp', he⟩, -⟩ := ih (i + 1) (hnext i x hx.1.1)
      have hp : IsFeasibleTail M ζ n (i + 1) (ζ (i + 1) x) p := hp'
      let q : ℕ → α := fun j => if j = i then x else p j
      have hqi : q i = x := by simp only [q, ↓reduceIte]
      have hq : ∀ j, i + 1 ≤ j → q j = p j := fun j hj => by
        simp only [q, show j ≠ i by omega, ↓reduceIte]
      refine ⟨q, ⟨fun j h1 h2 => ?_, by rw [hqi]; exact hx.1.2, fun j h1 h2 => ?_⟩, ?_⟩
      · rcases h1.eq_or_lt with rfl | h1
        · rw [hqi]
          exact hx.1.1
        · rw [hq j h1]
          exact hp.mem j h1 (by omega)
      · rw [hq (j + 1) (by omega)]
        rcases h1.eq_or_lt with rfl | h1
        · rw [hqi]
          exact hp.initial
        · rw [hq j h1]
          exact hp.lower j h1 (by omega)
      · have ht : tailProfit M n (i + 1) q = tailProfit M n (i + 1) p := by
          rw [tailProfit_eq_sum, tailProfit_eq_sum]
          exact Finset.sum_congr rfl fun j hj => by rw [hq j (Finset.mem_Icc.1 hj).1]
        rw [tailProfit, decisionValue, hint, hqi, ht, he]
    · rintro _ ⟨p, hp', rfl⟩
      have hp : IsFeasibleTail M ζ (n + 1) i y p := hp'
      have hpi := hp.mem i le_rfl (by omega)
      refine le_trans ?_ (hx.2 (p i) ⟨hpi, hp.initial⟩)
      rw [tailProfit, decisionValue, hint]
      exact add_le_add le_rfl ((ih (i + 1) (hnext i _ hpi)).2 ⟨p,
        ⟨fun j h1 h2 => hp.mem j (by omega) (by omega), hp.lower i le_rfl (by omega),
          fun j h1 h2 => hp.lower j (by omega) (by omega)⟩, rfl⟩)

/-! ### Theorem 3.8.1 for the dynamic program -/

/-- Under the hypotheses of Theorem 3.8.1 no decision gives a greater value of the dynamic program
than the sum of the maximal profits of the single periods. -/
theorem decisionValue_le [Lattice α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {m : ℕ} (h : MyopicConditions M m)
    (hint : IntegrableBounds M law m) {g : ℕ → α} (hg : IsMyopicPath M m g) :
    ∀ (n i : ℕ), 1 ≤ i → i + n = m → ∀ x ∈ M.X i,
      decisionValue M law n i x ≤ tailProfit M n i g := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2 x hx
    exact mul_le_mul_of_nonneg_left ((hg i ⟨h1, by omega⟩).2 x hx)
      (h.disc_nonneg i ⟨h1, by omega⟩)
  | succ n ih =>
    intro i h1 h2 x hx
    refine add_le_add (mul_le_mul_of_nonneg_left ((hg i ⟨h1, by omega⟩).2 x hx)
      (h.disc_nonneg i ⟨h1, by omega⟩)) ?_
    have hle : ∀ ω, boundValue M law n (i + 1) (M.z (i + 1) x ω) ≤ tailProfit M n (i + 1) g := by
      intro ω
      obtain ⟨w, hw⟩ := h.nonempty (i + 1) ⟨by omega, by omega⟩
      have hw' := (h.increasing (s := i) ⟨h1, by omega⟩ (t := i + 1) ⟨by omega, by omega⟩
        (Nat.le_succ i) hx hw).2
      rw [boundValue_eq]
      refine csSup_le ⟨_, x ⊔ w, ⟨hw', (h.lower i h1 (by omega) x hx ω).trans le_sup_left⟩, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact ih (i + 1) (by omega) (by omega) v hv.1
    calc ∫ ω, boundValue M law n (i + 1) (M.z (i + 1) x ω) ∂law (i + 1)
        ≤ ∫ _, tailProfit M n (i + 1) g ∂law (i + 1) :=
          integral_mono (hint h1 h2 x hx) (integrable_const _) hle
      _ = tailProfit M n (i + 1) g := by
          rw [integral_const, probReal_univ, one_smul]

/-- A myopic sequence that is feasible for all realizations attains the bound of
`decisionValue_le`. -/
theorem decisionValue_eq [Lattice α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {m : ℕ} (h : MyopicConditions M m)
    (hint : IntegrableBounds M law m) {g : ℕ → α} (hg : IsMyopicPath M m g)
    (hf : ∀ i, 1 ≤ i → i < m → ∀ ω, M.z (i + 1) (g i) ω ≤ g (i + 1)) :
    ∀ (n i : ℕ), 1 ≤ i → i + n = m → decisionValue M law n i (g i) = tailProfit M n i g := by
  intro n
  induction n with
  | zero => exact fun i _ _ => rfl
  | succ n ih =>
    intro i h1 h2
    have he : ∀ ω, boundValue M law n (i + 1) (M.z (i + 1) (g i) ω) = tailProfit M n (i + 1) g := by
      intro ω
      have hi := ih (i + 1) (by omega) (by omega)
      rw [← hi]
      refine boundValue_eq_of_argmax ⟨⟨(hg (i + 1) ⟨by omega, by omega⟩).1,
        hf i h1 (by omega) ω⟩, fun w hw => ?_⟩
      rw [hi]
      exact decisionValue_le h hint hg n (i + 1) (by omega) (by omega) w hw.1
    rw [decisionValue, tailProfit]
    simp only [he, integral_const, probReal_univ, one_smul]

/-- **Theorem 3.8.1 for the dynamic program** (Topkis, p. 154): a myopic sequence that is feasible
for all realizations solves the dynamic program. The decision of period `1` maximizes `g_1` subject
to the initial lower bound, the decision of each later period maximizes `g_i` subject to each
possible lower bound, and the optimal value is the present value of the sequence. -/
theorem theorem_3_8_1_recursion [Lattice α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {m : ℕ} (h : MyopicConditions M m)
    (hint : IntegrableBounds M law m) {g : ℕ → α} (hg : IsMyopicPath M m g) (h1 : M.z₁ ≤ g 1)
    (hf : ∀ i, 1 ≤ i → i < m → ∀ ω, M.z (i + 1) (g i) ω ≤ g (i + 1)) :
    g 1 ∈ argmaxOn (decisionValue M law (m - 1) 1) (M.X 1 ∩ Set.Ici M.z₁) ∧
      (∀ i, 1 ≤ i → i < m → ∀ ω, g (i + 1) ∈
        argmaxOn (decisionValue M law (m - (i + 1)) (i + 1))
          (M.X (i + 1) ∩ Set.Ici (M.z (i + 1) (g i) ω))) ∧
      boundValue M law (m - 1) 1 M.z₁ = M.profit m g := by
  have hm := h.periods
  have key : ∀ i ∈ Set.Icc 1 m, ∀ y ≤ g i,
      g i ∈ argmaxOn (decisionValue M law (m - i) i) (M.X i ∩ Set.Ici y) := by
    rintro i ⟨hi1, hi2⟩ y hy
    refine ⟨⟨(hg i ⟨hi1, hi2⟩).1, hy⟩, fun w hw => ?_⟩
    rw [decisionValue_eq h hint hg hf (m - i) i hi1 (by omega)]
    exact decisionValue_le h hint hg (m - i) i hi1 (by omega) w hw.1
  refine ⟨key 1 ⟨le_rfl, hm⟩ _ h1, fun i hi1 hi2 ω => key (i + 1) ⟨by omega, hi2⟩ _
    (hf i hi1 hi2 ω), ?_⟩
  rw [boundValue_eq_of_argmax (key 1 ⟨le_rfl, hm⟩ _ h1),
    decisionValue_eq h hint hg hf (m - 1) 1 le_rfl (by omega), ← profit_eq_tailProfit]
  congr 1
  omega

omit [MeasurableSpace Ω] in
/-- The greatest myopic decisions are feasible for all realizations. -/
theorem greatest_path_feasible [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {g : ℕ → α}
    (hg : ∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (g i)) :
    M.z₁ ≤ g 1 ∧ ∀ i, 1 ≤ i → i < m → ∀ ω, M.z (i + 1) (g i) ω ≤ g (i + 1) := by
  obtain ⟨y, hy1, hy2⟩ := h.initial
  exact ⟨le_trans hy1 ((hg 1 ⟨le_rfl, h.periods⟩).2 hy2), fun i h1 h2 ω =>
    (myopic_greatest_optimal h hE hg fun _ => ω).1.lower i h1 h2⟩

/-- **Theorem 3.8.1 for the dynamic program**, finite case (Topkis, p. 154): the greatest myopic
decisions exist in each period and solve the dynamic program. -/
theorem theorem_3_8_1_recursion_finite [Lattice α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {m : ℕ} (h : MyopicConditions M m)
    (hint : IntegrableBounds M law m) (hfin : ∀ i ∈ Set.Icc 1 m, (M.X i).Finite) :
    ∃ g : ℕ → α, (∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (g i)) ∧
      g 1 ∈ argmaxOn (decisionValue M law (m - 1) 1) (M.X 1 ∩ Set.Ici M.z₁) ∧
      (∀ i, 1 ≤ i → i < m → ∀ ω, g (i + 1) ∈
        argmaxOn (decisionValue M law (m - (i + 1)) (i + 1))
          (M.X (i + 1) ∩ Set.Ici (M.z (i + 1) (g i) ω))) ∧
      boundValue M law (m - 1) 1 M.z₁ = M.profit m g := by
  have hE := myopic_extremes_finite h hfin
  obtain ⟨g, hg⟩ := exists_greatest_path hE
  have hf := greatest_path_feasible h hE hg
  exact ⟨g, hg, theorem_3_8_1_recursion h hint (fun i hi => (hg i hi).1) hf.1 hf.2⟩

/-- **Theorem 3.8.1 for the dynamic program**, compact case (Topkis, p. 154): the greatest myopic
decisions exist in each period and solve the dynamic program. -/
theorem theorem_3_8_1_recursion_compact [Lattice α] [TopologicalSpace α] [ClosedIciTopology α]
    [ClosedIicTopology α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {m : ℕ} (h : MyopicConditions M m)
    (hint : IntegrableBounds M law m) (hc : ∀ i ∈ Set.Icc 1 m, IsCompact (M.X i))
    (husc : ∀ i ∈ Set.Icc 1 m, UpperSemicontinuousOn (fun x => M.f x i) (M.X i)) :
    ∃ g : ℕ → α, (∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (g i)) ∧
      g 1 ∈ argmaxOn (decisionValue M law (m - 1) 1) (M.X 1 ∩ Set.Ici M.z₁) ∧
      (∀ i, 1 ≤ i → i < m → ∀ ω, g (i + 1) ∈
        argmaxOn (decisionValue M law (m - (i + 1)) (i + 1))
          (M.X (i + 1) ∩ Set.Ici (M.z (i + 1) (g i) ω))) ∧
      boundValue M law (m - 1) 1 M.z₁ = M.profit m g := by
  have hE := myopic_extremes_compact h hc husc
  obtain ⟨g, hg⟩ := exists_greatest_path hE
  have hf := greatest_path_feasible h hE hg
  exact ⟨g, hg, theorem_3_8_1_recursion h hint (fun i hi => (hg i hi).1) hf.1 hf.2⟩

omit [MeasurableSpace Ω] in
/-- **Theorem 3.8.1 in expectation** (Topkis, p. 154): let the realizations `W s` and the decisions
`y s` depend on a random element `s`, with `y s` feasible for `W s`. The expected present value of
`y` is at most that of the greatest myopic decisions, which are feasible for each `W s`. -/
theorem theorem_3_8_1_expected {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] [Lattice α] {M : MyopicModel α Ω} {m : ℕ} (h : MyopicConditions M m)
    (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {g : ℕ → α}
    (hg : ∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (g i)) (W : S → ℕ → Ω) :
    (∀ s, IsFeasiblePath M m (W s) g) ∧ ∀ y : S → ℕ → α,
      (∀ᵐ s ∂μ, IsFeasiblePath M m (W s) (y s)) → Integrable (fun s => M.profit m (y s)) μ →
        ∫ s, M.profit m (y s) ∂μ ≤ M.profit m g := by
  refine ⟨fun s => (myopic_greatest_optimal h hE hg (W s)).1, fun y hy hi => ?_⟩
  calc ∫ s, M.profit m (y s) ∂μ ≤ ∫ _, M.profit m g ∂μ :=
        integral_mono_ae hi (integrable_const _) (by
          filter_upwards [hy] with s hs using (myopic_greatest_optimal h hE hg (W s)).2 _ hs)
    _ = M.profit m g := by rw [integral_const, probReal_univ, one_smul]

/-! ### Concrete data -/

/-- Data with a random lower bound: `X_i = [0, i]`, `f_i(x) = i x - x²`, the discount factors
`(1/2) ^ i`, and a lower bound in period `i` that is the previous decision or `0`. -/
noncomputable def randomBoundModel : MyopicModel ℝ Bool where
  X i := Set.Icc 0 (i : ℝ)
  f x i := i * x - x ^ 2
  disc i := (1 / 2) ^ i
  z₁ := 0
  z _ x ω := if ω then x else 0

/-- The myopic decision of `randomBoundModel` in period `i` is `i / 2`. -/
theorem randomBoundModel_myopic (i : ℕ) : randomBoundModel.myopic i = {(i : ℝ) / 2} := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hm : (i : ℝ) / 2 ∈ randomBoundModel.X i := ⟨by linarith, by linarith⟩
  ext x
  constructor
  · rintro ⟨-, h⟩
    have h1 := h _ hm
    simp only [randomBoundModel] at h1
    have h2 : (x - i / 2) ^ 2 ≤ 0 := by nlinarith
    have h3 : x - i / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    exact sub_eq_zero.1 h3
  · rintro rfl
    refine ⟨hm, fun y _ => ?_⟩
    simp only [randomBoundModel]
    nlinarith [sq_nonneg (y - i / 2)]

/-- **An instance of Theorem 3.8.1**, compact case, with a random lower bound, for each number
`m ≥ 1` of periods: `randomBoundModel` with a fair coin satisfies all hypotheses, and the greatest
myopic decision in period `i` is `i / 2`. -/
theorem theorem_3_8_1_instance {m : ℕ} (hm : 1 ≤ m) {law : ℕ → Measure Bool}
    (hlaw : ∀ i, law i =
      (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false) :
    MyopicConditions randomBoundModel m ∧ (∀ i, IsProbabilityMeasure (law i)) ∧
      IntegrableBounds randomBoundModel law m ∧
      (∀ i ∈ Set.Icc 1 m, IsCompact (randomBoundModel.X i)) ∧
      (∀ i ∈ Set.Icc 1 m,
        UpperSemicontinuousOn (fun x => randomBoundModel.f x i) (randomBoundModel.X i)) ∧
      ∀ i, IsGreatest (randomBoundModel.myopic i) ((i : ℝ) / 2) := by
  have hprob : ∀ i, IsProbabilityMeasure (law i) := fun i => ⟨by
    rw [hlaw]
    simp [ENNReal.inv_two_add_inv_two]⟩
  refine ⟨⟨hm, fun i _ => by simp only [randomBoundModel]; positivity, ⟨(1 : ℕ) / 2, ?_, ?_⟩,
    ?_, fun i _ => ⟨0, le_rfl, Nat.cast_nonneg i⟩, ?_, ?_⟩, hprob, ?_, fun i _ => isCompact_Icc,
    fun i _ => ?_, fun i => ?_⟩
  · simp [randomBoundModel]
  · rw [randomBoundModel_myopic]
    rfl
  · intro i _ _ x hx ω
    cases ω
    · exact hx.1
    · exact le_rfl
  · intro i _ j _ hij x hx y hy
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    exact ⟨⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩,
      ⟨hx.1.trans le_sup_left, sup_le (hx.2.trans hij') hy.2⟩⟩
  · refine supermodularOn_of_unordered ?_
    rintro ⟨x, i⟩ - ⟨y, j⟩ - h1 h2
    rcases le_total x y with hxy | hxy
    · have hji : j ≤ i := (le_total j i).resolve_right fun h => h1 ⟨hxy, h⟩
      have hji' : (j : ℝ) ≤ i := Nat.cast_le.2 hji
      simp only [randomBoundModel, Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy,
        inf_eq_left.2 hxy, sup_eq_left.2 hji, inf_eq_right.2 hji]
      linarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hji')]
    · have hij : i ≤ j := (le_total i j).resolve_right fun h => h2 ⟨hxy, h⟩
      have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
      simp only [randomBoundModel, Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy,
        inf_eq_right.2 hxy, sup_eq_right.2 hij, inf_eq_left.2 hij]
      linarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hij')]
  · intro n i _ _ x _
    have := hprob (i + 1)
    exact Integrable.of_finite
  · have hc : Continuous fun x => randomBoundModel.f x i := by
      simp only [randomBoundModel]
      fun_prop
    exact hc.upperSemicontinuous.upperSemicontinuousOn _
  · rw [randomBoundModel_myopic]
    exact isGreatest_singleton

end Topkis.DynamicStochastic
