/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.UtilityRepresentation
import CEGames.BargainingSupergradients
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Proposition 12.2: Nash bargaining with varying disagreement points

Chambers and Echenique, *Revealed Preference Theory*, §12.2.1, pp. 181-183. A dataset consists of
divisions `x k` and disagreement points `d k`, `x k ≫ d k ≥ 0`. It is Nash bargaining
rationalizable if every `x k` maximizes the Nash product at `d k` for one profile of concave,
strictly increasing utilities.

`proposition_12_2` characterizes these datasets by a finite system of polynomial equations and
inequalities. The proposition is false as printed (`proposition_12_2_printed_false`), and stays
false after the misprinted inequality `z < z'` is turned round
(`proposition_12_2_printed_false_values`): the marginal utilities at `x k i` must be allowed to
depend on the observation `k` and not only on the value `x k i`, since a concave function has
several supergradients at a kink. "Monotonic" has to mean strictly increasing
(`claim_12_2_weakly_monotonic_trivial`, `claim_12_2_weakly_monotonic_printed_false`).
-/

namespace CE.Games

variable {ι κ : Type*} [Fintype ι]

/-- A dataset is Nash bargaining rationalizable, p. 182, with strictly increasing utilities. -/
def NashBargainingRationalizable (x d : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) ∧ (∀ i, StrictMonoOn (u i) (Set.Ici 0)) ∧
    ∀ k, MaximizesNashProduct u (d k) (x k)

/-- The same notion with weakly increasing utilities. -/
def WeaklyNashBargainingRationalizable (x d : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) ∧ (∀ i, MonotoneOn (u i) (Set.Ici 0)) ∧
    ∀ k, MaximizesNashProduct u (d k) (x k)

/-- The amounts of money of agent `i` that occur in the data: `x k i` and `d k i`. -/
def bargainingPoint (x d : κ → ι → ℝ) (i : ι) : κ ⊕ κ → ℝ :=
  Sum.elim (fun k => x k i) (fun k => d k i)

omit [Fintype ι] in
/-- The system of Proposition 12.2, corrected: numbers `U i a` and `M i a` for every agent `i` and
every occurrence `a` of an amount in the data (`4 |N| K` unknowns). `Sum.inl k` stands for `x k i`,
`Sum.inr k` for `d k i`. The utility levels depend only on the value of the amount, by the last
inequalities. -/
def BargainingSystem (x d : κ → ι → ℝ) : Prop :=
  ∃ U M : ι → κ ⊕ κ → ℝ,
    (∀ i j k, M i (Sum.inl k) / (U i (Sum.inl k) - U i (Sum.inr k)) =
      M j (Sum.inl k) / (U j (Sum.inl k) - U j (Sum.inr k))) ∧
    ∀ i a b, (bargainingPoint x d i b < bargainingPoint x d i a → 0 < U i a - U i b) ∧
      U i a - U i b ≤ M i b * (bargainingPoint x d i a - bargainingPoint x d i b)

omit [Fintype ι] in
/-- The system as printed on p. 182: `U i` and `M i` are functions of the amount, and `U i` is
decreasing. -/
def PrintedBargainingSystem (x d : κ → ι → ℝ) : Prop :=
  ∃ U M : ι → ℝ → ℝ,
    (∀ i j k, M i (x k i) / (U i (x k i) - U i (d k i)) =
      M j (x k j) / (U j (x k j) - U j (d k j))) ∧
    ∀ i, ∀ z ∈ Set.range (bargainingPoint x d i), ∀ z' ∈ Set.range (bargainingPoint x d i),
      (z < z' → 0 < U i z - U i z') ∧ U i z - U i z' ≤ M i z' * (z - z')

omit [Fintype ι] in
/-- The printed system with the inequality `z < z'` turned round, still with marginal utilities that
are functions of the amount. -/
def ValueBargainingSystem (x d : κ → ι → ℝ) : Prop :=
  ∃ U M : ι → ℝ → ℝ,
    (∀ i j k, M i (x k i) / (U i (x k i) - U i (d k i)) =
      M j (x k j) / (U j (x k j) - U j (d k j))) ∧
    ∀ i, ∀ z ∈ Set.range (bargainingPoint x d i), ∀ z' ∈ Set.range (bargainingPoint x d i),
      (z' < z → 0 < U i z - U i z') ∧ U i z - U i z' ≤ M i z' * (z - z')

/-- At finitely many nonnegative points the inequalities of a supergradient can be satisfied also at
the end point `0`, where a concave function may have no supergradient. -/
theorem exists_finite_supergradient {J : Type*} [Finite J] {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) {q : J → ℝ} (hq : ∀ a, 0 ≤ q a) {p : ℝ} (hp : 0 ≤ p) :
    ∃ μ, ∀ a, f (q a) - f p ≤ μ * (q a - p) := by
  have := Fintype.ofFinite J
  rcases hp.eq_or_lt with rfl | hp
  · refine ⟨∑ a, |f (q a) - f 0| / q a, fun a => ?_⟩
    rcases (hq a).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 : |f (q a) - f 0| / q a ≤ ∑ a, |f (q a) - f 0| / q a :=
        Finset.single_le_sum (f := fun a => |f (q a) - f 0| / q a)
          (fun a _ => div_nonneg (abs_nonneg _) (hq a)) (Finset.mem_univ a)
      rw [div_le_iff₀ h] at h1
      rw [sub_zero]
      exact (le_abs_self _).trans h1
  · obtain ⟨μ, hμ⟩ := exists_halfLineSupergradient hf hp
    exact ⟨μ, fun a => by linarith [hμ (q a) (hq a)]⟩

omit [Fintype ι] in
/-- Every amount in the data is nonnegative. -/
theorem bargainingPoint_nonneg {x d : κ → ι → ℝ} (hd : ∀ k i, 0 ≤ d k i)
    (hx : ∀ k i, d k i < x k i) (i : ι) (a : κ ⊕ κ) : 0 ≤ bargainingPoint x d i a := by
  cases a with
  | inl k => exact (hd k i).trans (hx k i).le
  | inr k => exact hd k i

omit [Fintype ι] in
/-- The number `M i a` is positive unless `a` is the largest amount of agent `i`. -/
theorem system_marginal_pos_of_lt {x d : κ → ι → ℝ} {U M : ι → κ ⊕ κ → ℝ}
    (h : ∀ i a b, (bargainingPoint x d i b < bargainingPoint x d i a → 0 < U i a - U i b) ∧
      U i a - U i b ≤ M i b * (bargainingPoint x d i a - bargainingPoint x d i b)) {i : ι}
    {a b : κ ⊕ κ} (hab : bargainingPoint x d i b < bargainingPoint x d i a) : 0 < M i b :=
  pos_of_mul_pos_left (((h i a b).1 hab).trans_le (h i a b).2) (sub_pos.2 hab).le

omit [Fintype ι] in
/-- The system does not say that the numbers `M` are positive, and they need not be: at an
observation that gives every agent the largest amount in the data they may be zero or negative. A
solution can always be replaced by one with positive numbers. -/
theorem BargainingSystem.exists_pos [Finite ι] [Finite κ] {x d : κ → ι → ℝ}
    (hx : ∀ k i, d k i < x k i) (h : BargainingSystem x d) : ∃ U M : ι → κ ⊕ κ → ℝ,
      (∀ i j k, M i (Sum.inl k) / (U i (Sum.inl k) - U i (Sum.inr k)) =
        M j (Sum.inl k) / (U j (Sum.inl k) - U j (Sum.inr k))) ∧
      (∀ i a b, (bargainingPoint x d i b < bargainingPoint x d i a → 0 < U i a - U i b) ∧
        U i a - U i b ≤ M i b * (bargainingPoint x d i a - bargainingPoint x d i b)) ∧
      ∀ i a, 0 < M i a := by
  obtain ⟨U, M, heq, hsys⟩ := h
  have hG : ∀ i k, 0 < U i (Sum.inl k) - U i (Sum.inr k) := fun i k =>
    (hsys i (Sum.inl k) (Sum.inr k)).1 (hx k i)
  have hex : ∀ k, ∃ m : ι → ℝ, (∀ i, 0 < m i) ∧
      (∀ i j, m i / (U i (Sum.inl k) - U i (Sum.inr k)) =
        m j / (U j (Sum.inl k) - U j (Sum.inr k))) ∧
      ∀ i a, U i a - U i (Sum.inl k) ≤
        m i * (bargainingPoint x d i a - bargainingPoint x d i (Sum.inl k)) := by
    intro k
    by_cases hpos : ∃ i, 0 < M i (Sum.inl k)
    · obtain ⟨i0, hi0⟩ := hpos
      refine ⟨fun i => M i (Sum.inl k), fun i => ?_, fun i j => heq i j k,
        fun i a => (hsys i a (Sum.inl k)).2⟩
      have := div_pos hi0 (hG i0 k)
      rw [heq i0 i k] at this
      exact (div_pos_iff_of_pos_right (hG i k)).1 this
    · push Not at hpos
      have hev : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ q : ι × (κ ⊕ κ),
          bargainingPoint x d q.1 q.2 < bargainingPoint x d q.1 (Sum.inl k) →
          c < (U q.1 (Sum.inl k) - U q.1 q.2) / ((U q.1 (Sum.inl k) - U q.1 (Sum.inr k)) *
            (bargainingPoint x d q.1 (Sum.inl k) - bargainingPoint x d q.1 q.2)) := by
        refine Filter.eventually_all.2 fun q => ?_
        by_cases hq : bargainingPoint x d q.1 q.2 < bargainingPoint x d q.1 (Sum.inl k)
        · have := div_pos ((hsys q.1 _ _).1 hq) (mul_pos (hG q.1 k) (sub_pos.2 hq))
          filter_upwards [Ioo_mem_nhdsGT this] with c hc _
          exact hc.2
        · exact Filter.Eventually.of_forall fun c h => absurd h hq
      obtain ⟨c, hc, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
      refine ⟨fun i => c * (U i (Sum.inl k) - U i (Sum.inr k)),
        fun i => mul_pos hc0 (hG i k), fun i j => ?_, fun i a => ?_⟩
      · rw [mul_div_cancel_right₀ _ (hG i k).ne', mul_div_cancel_right₀ _ (hG j k).ne']
      · rcases lt_trichotomy (bargainingPoint x d i a) (bargainingPoint x d i (Sum.inl k))
          with hlt | hlt | hlt
        · have h1 := hc (i, a) hlt
          rw [lt_div_iff₀ (mul_pos (hG i k) (sub_pos.2 hlt))] at h1
          simp only at h1
          linarith
        · have h1 := (hsys i a (Sum.inl k)).2
          rw [hlt, sub_self, mul_zero] at h1 ⊢
          exact h1
        · exact absurd (system_marginal_pos_of_lt hsys hlt) (not_lt.2 (hpos i))
  choose m h1 h2 h3 using hex
  refine ⟨U, fun i => Sum.elim (fun k => m k i) (fun k => M i (Sum.inr k)), fun i j k => h2 k i j,
    fun i a b => ⟨(hsys i a b).1, ?_⟩, fun i a => ?_⟩
  · cases b with
    | inl k => exact h3 k i a
    | inr k => exact (hsys i a (Sum.inr k)).2
  · cases a with
    | inl k => exact h1 k i
    | inr k => exact system_marginal_pos_of_lt hsys (a := Sum.inl k) (b := Sum.inr k) (hx k i)

/-- **The utilities constructed from a solution** (p. 183): the lower envelope of finitely many
increasing affine functions is concave and strictly increasing, takes the prescribed values, and
has the prescribed supergradients. -/
theorem exists_envelope {J : Type*} [Finite J] [Nonempty J] {q U M : J → ℝ} (hM : ∀ a, 0 < M a)
    (h : ∀ a b, U a - U b ≤ M b * (q a - q b)) :
    ∃ f : ℝ → ℝ, ConcaveOn ℝ Set.univ f ∧ StrictMono f ∧ (∀ a, f (q a) = U a) ∧
      ∀ a z, f z ≤ U a + M a * (z - q a) := by
  have := Fintype.ofFinite J
  let f : ℝ → ℝ := fun z => Finset.univ.inf' Finset.univ_nonempty fun a => U a + M a * (z - q a)
  have hle : ∀ a z, f z ≤ U a + M a * (z - q a) := fun a z =>
    Finset.inf'_le (fun a => U a + M a * (z - q a)) (Finset.mem_univ a)
  refine ⟨f, ⟨convex_univ, fun y _ z _ s t hs ht hst => ?_⟩, fun y z hyz => ?_, fun a => ?_, hle⟩
  · refine Finset.le_inf' _ _ fun a _ => ?_
    simp only [smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hle a y) hs
    have h2 := mul_le_mul_of_nonneg_left (hle a z) ht
    calc s * f y + t * f z ≤ s * (U a + M a * (y - q a)) + t * (U a + M a * (z - q a)) :=
          add_le_add h1 h2
      _ = (s + t) * U a + M a * (s * y + t * z - (s + t) * q a) := by ring
      _ = _ := by rw [hst]; ring
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      fun a => U a + M a * (z - q a)
    have h1 : f z = U a + M a * (z - q a) := ha
    rw [h1]
    refine (hle a y).trans_lt ?_
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right hyz (q a)) (hM a)
    linarith
  · refine le_antisymm ((hle a (q a)).trans (by simp)) (Finset.le_inf' _ _ fun b _ => ?_)
    linarith [h a b]

/-- **Proposition 12.2** (Chambers-Echenique, p. 182), corrected: a finite dataset with
`x k ≫ d k ≥ 0` is Nash bargaining rationalizable, by concave and strictly increasing utilities, iff
the polynomial system `BargainingSystem` has a solution. -/
theorem proposition_12_2 [Finite κ] {x d : κ → ι → ℝ} (hd : ∀ k i, 0 ≤ d k i)
    (hx : ∀ k i, d k i < x k i) : NashBargainingRationalizable x d ↔ BargainingSystem x d := by
  constructor
  · rintro ⟨u, hcu, hu, hmax⟩
    have hfoc := fun k => (claim_12_2_first_order hcu hu (hd k) (hx k)).1 (hmax k)
    choose μ hμ heq using hfoc
    have hfin : ∀ i k, ∃ m, ∀ a : κ ⊕ κ, u i (bargainingPoint x d i a) - u i (d k i) ≤
        m * (bargainingPoint x d i a - d k i) := fun i k =>
      exists_finite_supergradient (hcu i) (bargainingPoint_nonneg hd hx i) (hd k i)
    choose m hm using hfin
    refine ⟨fun i a => u i (bargainingPoint x d i a),
      fun i => Sum.elim (fun k => μ k i) (fun k => m i k), fun i j k => heq k i j,
        fun i a b => ⟨fun hab => ?_, ?_⟩⟩
    · exact sub_pos.2 (hu i (bargainingPoint_nonneg hd hx i b) (bargainingPoint_nonneg hd hx i a)
        hab)
    · cases b with
      | inl k =>
        have := hμ k i _ (bargainingPoint_nonneg hd hx i a)
        simp only [Sum.elim_inl, bargainingPoint] at this ⊢
        linarith
      | inr k => exact hm i k a
  · intro hsol
    obtain ⟨U, M, heq, h, hpos⟩ := hsol.exists_pos hx
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨fun _ z => z, fun i => concaveOn_id (convex_Ici 0),
        fun i => strictMono_id.strictMonoOn _, fun k => (hκ.false k).elim⟩
    · choose u h1 h2 h3 h4 using fun i => exists_envelope (q := bargainingPoint x d i)
        (hpos i) fun a b => (h i a b).2
      have hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i) := fun i =>
        (h1 i).subset (Set.subset_univ _) (convex_Ici 0)
      have hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0) := fun i => (h2 i).strictMonoOn _
      refine ⟨u, hcu, hu, fun k => (claim_12_2_first_order hcu hu (hd k) (hx k)).2
        ⟨fun i => M i (Sum.inl k), fun i z _ => ?_, fun i j => ?_⟩⟩
      · have e1 : u i (x k i) = U i (Sum.inl k) := h3 i (Sum.inl k)
        rw [e1]
        exact h4 i (Sum.inl k) z
      · have e1 : ∀ i, u i (x k i) = U i (Sum.inl k) := fun i => h3 i (Sum.inl k)
        have e2 : ∀ i, u i (d k i) = U i (Sum.inr k) := fun i => h3 i (Sum.inr k)
        rw [e1, e1, e2, e2]
        exact heq i j k

/-- The utility of the counterexamples: slope `1` up to `1` and slope `1/4` afterwards. -/
noncomputable def kinkedUtility (z : ℝ) : ℝ := min z (3 / 4 + z / 4)

theorem kinkedUtility_concave : ConcaveOn ℝ (Set.Ici 0) kinkedUtility := by
  refine ⟨convex_Ici 0, fun y _ z _ s t hs ht hst => ?_⟩
  simp only [kinkedUtility, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (min_le_left y (3 / 4 + y / 4)) hs
  have h2 := mul_le_mul_of_nonneg_left (min_le_right y (3 / 4 + y / 4)) hs
  have h3 := mul_le_mul_of_nonneg_left (min_le_left z (3 / 4 + z / 4)) ht
  have h4 := mul_le_mul_of_nonneg_left (min_le_right z (3 / 4 + z / 4)) ht
  refine le_min (by linarith) ?_
  have : (3 : ℝ) / 4 = s * (3 / 4) + t * (3 / 4) := by rw [← add_mul, hst, one_mul]
  linarith

theorem kinkedUtility_strictMono : StrictMono kinkedUtility := by
  intro y z hyz
  exact lt_min ((min_le_left _ _).trans_lt hyz) ((min_le_right _ _).trans_lt (by linarith))

/-- At the kink every number between `1/4` and `1` is a supergradient. -/
theorem kinkedUtility_supergradient {μ : ℝ} (h1 : 1 / 4 ≤ μ) (h2 : μ ≤ 1) :
    IsHalfLineSupergradient kinkedUtility 1 μ := by
  intro z _
  have h0 : kinkedUtility 1 = 1 := by unfold kinkedUtility; norm_num
  rw [h0]
  rcases le_total z 1 with h | h
  · refine (min_le_left _ _).trans ?_
    nlinarith
  · refine (min_le_right _ _).trans ?_
    nlinarith

/-- The divisions of the counterexample: `(1, 1)` twice, and `(2, 2)`. -/
def kinkDivision : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![1, 1], ![2, 2]]

/-- The disagreement points of the counterexample: `(0, 0)`, `(0, 1/2)` and `(0, 0)`. -/
noncomputable def kinkDisagreement : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![0, 1 / 2], ![0, 0]]

/-- The data of the counterexample satisfy the assumptions on a dataset. -/
theorem kink_data : (∀ k i, 0 ≤ kinkDisagreement k i) ∧
    ∀ k i, kinkDisagreement k i < kinkDivision k i := by
  constructor <;> intro k i <;> fin_cases k <;> fin_cases i <;>
    norm_num [kinkDisagreement, kinkDivision]

/-- The data of the counterexample are Nash bargaining rationalizable. This is also a concrete
instance of the assumptions of `proposition_12_2`. -/
theorem kink_rationalizable : NashBargainingRationalizable kinkDivision kinkDisagreement := by
  refine ⟨fun _ => kinkedUtility, fun _ => kinkedUtility_concave,
    fun _ => kinkedUtility_strictMono.strictMonoOn _, fun k => ?_⟩
  refine (claim_12_2_first_order (fun _ => kinkedUtility_concave)
    (fun _ => kinkedUtility_strictMono.strictMonoOn _) (kink_data.1 k) (kink_data.2 k)).2 ?_
  have h1 : kinkedUtility 1 = 1 := by unfold kinkedUtility; norm_num
  have h0 : kinkedUtility 0 = 0 := by unfold kinkedUtility; norm_num
  have h2 : kinkedUtility (1 / 2) = 1 / 2 := by unfold kinkedUtility; norm_num
  have h3 : kinkedUtility 2 = 5 / 4 := by unfold kinkedUtility; norm_num
  have h4 : IsHalfLineSupergradient kinkedUtility 2 (1 / 4) := by
    intro z _
    rw [h3]
    refine (min_le_right _ _).trans ?_
    linarith
  fin_cases k
  · refine ⟨![1, 1], fun i => ?_, fun i j => ?_⟩
    · have := kinkedUtility_supergradient (μ := 1) (by norm_num) le_rfl
      fin_cases i <;> exact this
    · fin_cases i <;> fin_cases j <;> simp [kinkDivision, kinkDisagreement]
  · refine ⟨![1, 1 / 2], fun i => ?_, fun i j => ?_⟩
    · have e1 := kinkedUtility_supergradient (μ := 1) (by norm_num) le_rfl
      have e2 := kinkedUtility_supergradient (μ := 1 / 2) (by norm_num) (by norm_num)
      fin_cases i
      · exact e1
      · exact e2
    · have h2' : kinkedUtility 2⁻¹ = 2⁻¹ := by simpa using h2
      fin_cases i <;> fin_cases j <;> simp [kinkDivision, kinkDisagreement, h0, h1, h2'] <;>
        norm_num
  · refine ⟨![1 / 4, 1 / 4], fun i => ?_, fun i j => ?_⟩
    · fin_cases i <;> exact h4
    · fin_cases i <;> fin_cases j <;> simp [kinkDivision, kinkDisagreement]

/-- With marginal utilities that are functions of the amount only, the equalities for the first two
observations of the counterexample would give agent 2 the same utility at `0` and at `1/2`. -/
theorem kink_no_value_solution {U M : Fin 2 → ℝ → ℝ}
    (heq : ∀ i j k, M i (kinkDivision k i) /
      (U i (kinkDivision k i) - U i (kinkDisagreement k i)) =
        M j (kinkDivision k j) / (U j (kinkDivision k j) - U j (kinkDisagreement k j)))
    (hM : M 1 1 ≠ 0) (h0 : U 1 1 - U 1 0 ≠ 0) (h1 : U 1 1 - U 1 (1 / 2) ≠ 0) :
    U 1 0 = U 1 (1 / 2) := by
  have e1 := heq 0 1 0
  have e2 := heq 0 1 1
  simp only [kinkDivision, kinkDisagreement, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
  have e3 := e1.symm.trans e2
  rw [div_eq_div_iff h0 h1] at e3
  have := mul_left_cancel₀ hM e3
  linarith

/-- The amounts `0`, `1/2`, `1` and `2` occur in the data of agent 2 in the counterexample. -/
theorem kink_points : (0 : ℝ) ∈ Set.range (bargainingPoint kinkDivision kinkDisagreement 1) ∧
    (1 / 2 : ℝ) ∈ Set.range (bargainingPoint kinkDivision kinkDisagreement 1) ∧
      (1 : ℝ) ∈ Set.range (bargainingPoint kinkDivision kinkDisagreement 1) ∧
        (2 : ℝ) ∈ Set.range (bargainingPoint kinkDivision kinkDisagreement 1) :=
  ⟨⟨Sum.inr 0, rfl⟩, ⟨Sum.inr 1, rfl⟩, ⟨Sum.inl 0, rfl⟩, ⟨Sum.inl 2, rfl⟩⟩

/-- **Proposition 12.2 is false as printed.** -/
theorem proposition_12_2_printed_false :
    ¬ ∀ x d : Fin 3 → Fin 2 → ℝ, (∀ k i, 0 ≤ d k i) → (∀ k i, d k i < x k i) →
      (NashBargainingRationalizable x d ↔ PrintedBargainingSystem x d) := by
  intro h
  obtain ⟨U, M, heq, hsys⟩ := (h _ _ kink_data.1 kink_data.2).1 kink_rationalizable
  obtain ⟨p0, p1, p2, -⟩ := kink_points
  have h1 := (hsys 1 0 p0 1 p2).1 one_pos
  have h2 := (hsys 1 (1 / 2) p1 1 p2).1 (by norm_num)
  have h3 := (hsys 1 0 p0 (1 / 2) p1).1 (by norm_num)
  have h4 := (hsys 1 0 p0 1 p2).2
  have := kink_no_value_solution heq (fun h => by rw [h] at h4; linarith) (by linarith)
    (by linarith)
  linarith

/-- **Proposition 12.2 stays false when only the misprinted inequality is corrected**: the marginal
utilities must depend on the observation. (The third observation makes the marginal utility of agent
2 at `1` positive.) -/
theorem proposition_12_2_printed_false_values :
    ¬ ∀ x d : Fin 3 → Fin 2 → ℝ, (∀ k i, 0 ≤ d k i) → (∀ k i, d k i < x k i) →
      (NashBargainingRationalizable x d ↔ ValueBargainingSystem x d) := by
  intro h
  obtain ⟨U, M, heq, hsys⟩ := (h _ _ kink_data.1 kink_data.2).1 kink_rationalizable
  obtain ⟨p0, p1, p2, p3⟩ := kink_points
  have h1 := (hsys 1 1 p2 0 p0).1 one_pos
  have h2 := (hsys 1 1 p2 (1 / 2) p1).1 (by norm_num)
  have h3 := (hsys 1 (1 / 2) p1 0 p0).1 (by norm_num)
  have h4 := (hsys 1 2 p3 1 p2).2
  have h5 := (hsys 1 2 p3 1 p2).1 (by norm_num)
  have := kink_no_value_solution heq (fun h => by rw [h] at h4; linarith) (by linarith)
    (by linarith)
  linarith

omit [Fintype ι] in
/-- A solution of the system with values is a solution of the corrected system, so that the test
with values is sufficient but not necessary. -/
theorem ValueBargainingSystem.bargainingSystem {x d : κ → ι → ℝ} (h : ValueBargainingSystem x d) :
    BargainingSystem x d := by
  obtain ⟨U, M, h1, h2⟩ := h
  exact ⟨fun i a => U i (bargainingPoint x d i a), fun i a => M i (bargainingPoint x d i a), h1,
    fun i a b => h2 i _ ⟨a, rfl⟩ _ ⟨b, rfl⟩⟩

/-- The numbers `M` in a solution of the system can be negative: one observation, `(1, 1)` with
disagreement point `(0, 0)`. -/
theorem claim_12_2_marginal_can_be_negative : ∃ U M : Fin 2 → Fin 1 ⊕ Fin 1 → ℝ,
    (∀ i j k, M i (Sum.inl k) / (U i (Sum.inl k) - U i (Sum.inr k)) =
      M j (Sum.inl k) / (U j (Sum.inl k) - U j (Sum.inr k))) ∧
    (∀ i a b, (bargainingPoint (fun _ _ => 1) (fun _ _ => 0) i b <
        bargainingPoint (fun _ _ => 1) (fun _ _ => 0) i a → 0 < U i a - U i b) ∧
      U i a - U i b ≤ M i b * (bargainingPoint (fun _ _ => 1) (fun _ _ => 0) i a -
        bargainingPoint (fun _ _ => 1) (fun _ _ => 0) i b)) ∧
    ∀ i k, M i (Sum.inl k) < 0 := by
  refine ⟨fun _ => Sum.elim (fun _ => 1) (fun _ => 0), fun _ => Sum.elim (fun _ => -1) (fun _ => 1),
    fun _ _ _ => rfl, ?_, fun _ _ => by simp⟩
  rintro i (a | a) (b | b) <;> norm_num [bargainingPoint]

/-- With weakly increasing utilities every dataset is rationalizable, by constant utilities. -/
theorem claim_12_2_weakly_monotonic_trivial [Nonempty ι] (x d : κ → ι → ℝ) :
    WeaklyNashBargainingRationalizable x d :=
  ⟨fun _ _ => 0, fun _ => concaveOn_const 0 (convex_Ici 0), fun _ => monotoneOn_const,
    fun _ _ _ _ => by simp⟩

/-- Two divisions, `(1, 2)` and `(2, 1)`, with the same disagreement point `0`, are not
rationalizable. -/
theorem claim_12_2_not_rationalizable :
    ¬ BargainingSystem (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) (fun _ _ => 0) := by
  intro hsol
  have hx : ∀ k i, (0 : ℝ) < (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) k i := by
    intro k i
    fin_cases k <;> fin_cases i <;> norm_num
  obtain ⟨U, M, heq, hsys, hM⟩ := hsol.exists_pos hx
  have key : ∀ i k l, bargainingPoint (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) (fun _ _ => 0) i
      (Sum.inl k) < bargainingPoint ![![1, 2], ![2, 1]] (fun _ _ => 0) i (Sum.inl l) →
        M i (Sum.inl l) / (U i (Sum.inl l) - U i (Sum.inr l)) <
          M i (Sum.inl k) / (U i (Sum.inl k) - U i (Sum.inr k)) := by
    intro i k l hkl
    have h1 := (hsys i (Sum.inl l) (Sum.inl k)).1 hkl
    have h2 := (hsys i (Sum.inl l) (Sum.inl k)).2
    have h3 := (hsys i (Sum.inl k) (Sum.inl l)).2
    have h4 := (hsys i (Sum.inr k) (Sum.inr l)).2
    have h5 := (hsys i (Sum.inr l) (Sum.inr k)).2
    have h6 : 0 < U i (Sum.inl k) - U i (Sum.inr k) := (hsys i _ _).1 (hx k i)
    have h7 : 0 < U i (Sum.inl l) - U i (Sum.inr l) := (hsys i _ _).1 (hx l i)
    have h0 : ∀ k : Fin 2, bargainingPoint (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ)
        (fun _ _ => 0) i (Sum.inr k) = 0 := fun _ => rfl
    rw [h0, h0, sub_zero, mul_zero] at h4 h5
    have h8 : M i (Sum.inl l) ≤ M i (Sum.inl k) := by
      refine le_of_mul_le_mul_right ?_ (sub_pos.2 hkl)
      linarith
    exact (div_le_div_of_nonneg_right h8 h7.le).trans_lt
      (div_lt_div_of_pos_left (hM i (Sum.inl k)) h6 (by linarith))
  have k1 := key 0 0 1 (by norm_num [bargainingPoint])
  have k2 := key 1 1 0 (by norm_num [bargainingPoint])
  rw [heq 0 1 0, heq 0 1 1] at k1
  exact lt_asymm k1 k2

/-- Hence even the corrected system does not characterize rationalizability by weakly increasing
utilities: "monotonic" on p. 182 must mean strictly increasing. -/
theorem claim_12_2_weakly_monotonic_printed_false :
    ¬ ∀ x d : Fin 2 → Fin 2 → ℝ, (∀ k i, 0 ≤ d k i) → (∀ k i, d k i < x k i) →
      (WeaklyNashBargainingRationalizable x d ↔ BargainingSystem x d) := by
  intro h
  refine claim_12_2_not_rationalizable ((h _ _ (fun _ _ => le_rfl) fun k i => ?_).1
    (claim_12_2_weakly_monotonic_trivial _ _))
  fin_cases k <;> fin_cases i <;> norm_num

/-- **"Because `f` is strictly convex"** (p. 182) is wrong: the product of two positive numbers is
not even a convex function. -/
theorem claim_12_2_product_not_convex :
    ¬ ConvexOn ℝ {y : Fin 2 → ℝ | ∀ i, 0 < y i} fun y => ∏ i, y i := by
  intro h
  have := h.2 (x := ![1, 3]) (y := ![3, 1]) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp [Fin.prod_univ_two] at this
  norm_num at this

/-- What the proof needs: the product of positive numbers is strictly quasiconcave. -/
theorem claim_12_2_product_strictQuasiconcave :
    CE.Foundations.StrictQuasiconcaveOn {y : ι → ℝ | ∀ i, 0 < y i} fun y => ∏ i, y i := by
  have hmix : ∀ {a b t : ℝ}, 0 < a → 0 < b → 0 < t → t < 1 → 0 < t * a + (1 - t) * b := by
    intro a b t ha hb ht ht1
    have := mul_pos ht ha
    have := mul_pos (sub_pos.2 ht1) hb
    linarith
  refine ⟨fun y hy z hz s t hs ht hst i => ?_, fun y hy z hz hne t ht ht1 => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hs.eq_or_lt with rfl | hs'
    · have : t = 1 := by linarith
      simpa [this] using hz i
    · have h1 := mul_pos hs' (hy i)
      have h2 := mul_nonneg ht (hz i).le
      linarith
  · obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hne
    have hpy : 0 < ∏ i, y i := Finset.prod_pos fun i _ => hy i
    have hpz : 0 < ∏ i, z i := Finset.prod_pos fun i _ => hz i
    have hw : ∀ i, 0 < (t • y + (1 - t) • z) i := fun i => hmix (hy i) (hz i) ht ht1
    have hpw : 0 < ∏ i, (t • y + (1 - t) • z) i := Finset.prod_pos fun i _ => hw i
    have hlog : t * Real.log (∏ i, y i) + (1 - t) * Real.log (∏ i, z i) <
        Real.log (∏ i, (t • y + (1 - t) • z) i) := by
      rw [Real.log_prod (fun i _ => (hy i).ne'), Real.log_prod (fun i _ => (hz i).ne'),
        Real.log_prod (fun i _ => (hw i).ne'), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
      · exact strictConcaveOn_log_Ioi.concaveOn.2 (hy i) (hz i) ht.le (sub_pos.2 ht1).le (by ring)
      · exact strictConcaveOn_log_Ioi.2 (hy i0) (hz i0) hi0 ht (sub_pos.2 ht1) (by ring)
    rw [min_lt_iff]
    by_contra hcon
    push Not at hcon
    have h1 := Real.log_le_log hpw hcon.1
    have h2 := Real.log_le_log hpw hcon.2
    have h3 := mul_le_mul_of_nonneg_left h1 ht.le
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 ht1).le
    linarith

/-- The set of utility gains from divisions of `m`, p. 182, with "the sum of the `x i` equals `m`"
as printed. -/
def UtilityGainsExact (u : ι → ℝ → ℝ) (d : ι → ℝ) (m : ℝ) : Set (ι → ℝ) :=
  {v | ∃ y : ι → ℝ, (∀ i, d i ≤ y i) ∧ ∑ i, y i = m ∧ ∀ i, v i = u i (y i) - u i (d i)}

/-- The set of utility gains from divisions of at most `m`. -/
def UtilityGains (u : ι → ℝ → ℝ) (d : ι → ℝ) (m : ℝ) : Set (ι → ℝ) :=
  {v | ∃ y : ι → ℝ, (∀ i, d i ≤ y i) ∧ ∑ i, y i ≤ m ∧ ∀ i, v i = u i (y i) - u i (d i)}

/-- **"Since `𝒰` is convex"** (p. 182) is wrong for the printed set, in which the whole amount is
distributed: with the utility `kinkedUtility` for both agents and `m = 2` the set contains
`(5/4, 0)` and `(0, 5/4)` but not their midpoint. -/
theorem claim_12_2_gains_not_convex :
    ¬ Convex ℝ (UtilityGainsExact (fun _ : Fin 2 => kinkedUtility) 0 2) := by
  have h0 : kinkedUtility 0 = 0 := by unfold kinkedUtility; norm_num
  have h2 : kinkedUtility 2 = 5 / 4 := by unfold kinkedUtility; norm_num
  intro h
  have := h (x := ![5 / 4, 0]) (y := ![0, 5 / 4])
    ⟨![2, 0], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two],
      fun i => by fin_cases i <;> simp [h0, h2]⟩
    ⟨![0, 2], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two],
      fun i => by fin_cases i <;> simp [h0, h2]⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨y, hy, hs, hv⟩ := this
  rw [Fin.sum_univ_two] at hs
  have h58 : kinkedUtility (5 / 8) = 5 / 8 := by unfold kinkedUtility; norm_num
  have hy' : ∀ i, y i = 5 / 8 := by
    intro i
    refine kinkedUtility_strictMono.injective ?_
    have := hv i
    simp only [Pi.zero_apply, h0, sub_zero] at this
    rw [h58, ← this]
    fin_cases i <;> norm_num
  rw [hy', hy'] at hs
  norm_num at hs

/-- With "at most `m`" and continuous utilities the set of utility gains is convex. -/
theorem claim_12_2_gains_convex {u : ι → ℝ → ℝ} {d : ι → ℝ} {m : ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hcont : ∀ i, ContinuousOn (u i) (Set.Ici 0)) (hd : ∀ i, 0 ≤ d i) :
    Convex ℝ (UtilityGains u d m) := by
  rintro v ⟨y, hy, hys, hyv⟩ w ⟨z, hz, hzs, hzw⟩ s t hs ht hst
  have hy0 : ∀ i, 0 ≤ y i := fun i => (hd i).trans (hy i)
  have hz0 : ∀ i, 0 ≤ z i := fun i => (hd i).trans (hz i)
  have hdm : ∀ i, d i ≤ s * y i + t * z i := fun i => by
    have h1 := mul_le_mul_of_nonneg_left (hy i) hs
    have h2 := mul_le_mul_of_nonneg_left (hz i) ht
    have h3 : s * d i + t * d i = d i := by rw [← add_mul, hst, one_mul]
    linarith
  have hex : ∀ i, ∃ q, d i ≤ q ∧ q ≤ s * y i + t * z i ∧
      u i q = u i (d i) + (s * v i + t * w i) := by
    intro i
    have h1 := (hcu i).2 (hy0 i) (hz0 i) hs ht hst
    simp only [smul_eq_mul] at h1
    have h2 : 0 ≤ s * v i := mul_nonneg hs (by
      rw [hyv]; exact sub_nonneg.2 ((hu i).monotoneOn (hd i) (hy0 i) (hy i)))
    have h3 : 0 ≤ t * w i := mul_nonneg ht (by
      rw [hzw]; exact sub_nonneg.2 ((hu i).monotoneOn (hd i) (hz0 i) (hz i)))
    have h4 : u i (d i) + (s * v i + t * w i) = s * u i (y i) + t * u i (z i) := by
      rw [hyv, hzw]
      have : s * u i (d i) + t * u i (d i) = u i (d i) := by rw [← add_mul, hst, one_mul]
      linarith
    obtain ⟨q, hq, hq'⟩ := intermediate_value_Icc (hdm i)
      ((hcont i).mono fun r hr => (hd i).trans hr.1)
      (show u i (d i) + (s * v i + t * w i) ∈ Set.Icc _ _ from
        ⟨by linarith, by rw [h4]; exact h1⟩)
    exact ⟨q, hq.1, hq.2, hq'⟩
  choose q h1 h2 h3 using hex
  refine ⟨q, h1, (Finset.sum_le_sum fun i _ => h2 i).trans ?_, fun i => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc s * ∑ i, y i + t * ∑ i, z i ≤ s * m + t * m :=
          add_le_add (mul_le_mul_of_nonneg_left hys hs) (mul_le_mul_of_nonneg_left hzs ht)
      _ = m := by rw [← add_mul, hst, one_mul]
  · rw [h3]
    simp

end CE.Games
