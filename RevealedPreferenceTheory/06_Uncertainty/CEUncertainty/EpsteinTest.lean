/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEUncertainty.ObjectiveData

/-!
# Probabilistic sophistication and Epstein's test

Chambers and Echenique, *Revealed Preference Theory*, Section 8.2.1 (pp. 121-122): first-order
stochastic dominance on a finite state space, probabilistically sophisticated preferences, and
Theorem 8.5. Also the claim of p. 122 that a subjective expected utility maximizer is
probabilistically sophisticated.

Strict dominance is dominance that does not hold in the other direction. The bundles, like the
preference, live on `ℝ₊^Ω`.
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

variable {κ Ω : Type*} [Fintype Ω]

open Classical in
/-- The probability `μ {ω | a ≤ x ω}`. -/
noncomputable def upperProb (μ : Ω → ℝ) (x : Ω → ℝ) (a : ℝ) : ℝ := ∑ ω with a ≤ x ω, μ ω

/-- **First-order stochastic dominance** of `x` over `y` on the probability space `(Ω, μ)`
(footnote 2, p. 121). -/
def FirstOrderDominates (μ : Ω → ℝ) (x y : Ω → ℝ) : Prop :=
  ∀ a, upperProb μ y a ≤ upperProb μ x a

/-- Strict first-order stochastic dominance. -/
def StrictlyFirstOrderDominates (μ : Ω → ℝ) (x y : Ω → ℝ) : Prop :=
  FirstOrderDominates μ x y ∧ ¬ FirstOrderDominates μ y x

/-- Binary relations on the state-contingent bundles `ℝ₊^Ω`. -/
abbrev BundleRelation (Ω : Type*) := {x : Ω → ℝ | 0 ≤ x} → {x : Ω → ℝ | 0 ≤ x} → Prop

/-- A preference on `ℝ₊^Ω` is **probabilistically sophisticated** with the measure `μ` (p. 121):
it respects first-order stochastic dominance, weakly and strictly. -/
structure SophisticatedFor (μ : Ω → ℝ) (R : BundleRelation Ω) : Prop where
  preference : IsPreference R
  prob : μ ∈ probSimplex Ω
  weak : ∀ x y : {x : Ω → ℝ | 0 ≤ x}, FirstOrderDominates μ x y → R x y
  strict : ∀ x y : {x : Ω → ℝ | 0 ≤ x}, StrictlyFirstOrderDominates μ x y → StrictPart R x y

/-- A preference is **probabilistically sophisticated** if it is so for some probability measure
(p. 121). -/
def ProbabilisticallySophisticated (R : BundleRelation Ω) : Prop :=
  ∃ μ, SophisticatedFor μ R

variable {μ : Ω → ℝ}

omit [Fintype Ω] in
/-- An indicator sum as a sum over all states. -/
theorem upperProb_eq [Fintype Ω] (μ x : Ω → ℝ) (a : ℝ) :
    upperProb μ x a = ∑ ω, if a ≤ x ω then μ ω else 0 := by
  classical
  unfold upperProb
  rw [Finset.sum_filter]

/-- Statewise dominance implies stochastic dominance. -/
theorem firstOrderDominates_of_le (hμ : ∀ ω, 0 ≤ μ ω) {x y : Ω → ℝ} (h : y ≤ x) :
    FirstOrderDominates μ x y := by
  intro a
  rw [upperProb_eq, upperProb_eq]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans (h ω)) h2
  · exact hμ ω
  · exact le_rfl

/-- Dominance is transitive. -/
theorem FirstOrderDominates.trans {x y z : Ω → ℝ} (h : FirstOrderDominates μ x y)
    (h' : FirstOrderDominates μ y z) : FirstOrderDominates μ x z := fun a => (h' a).trans (h a)

/-- Adding a positive constant in every state gives strict dominance. -/
theorem strictlyDominates_add_const (hμ : μ ∈ probSimplex Ω) (x : Ω → ℝ) {ε : ℝ} (hε : 0 < ε) :
    StrictlyFirstOrderDominates μ (fun ω => x ω + ε) x := by
  classical
  refine ⟨firstOrderDominates_of_le hμ.1 fun ω => by linarith, fun h => ?_⟩
  obtain ⟨ω₀, -, h0⟩ : ∃ ω ∈ Finset.univ, 0 < μ ω :=
    Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by rw [hμ.2]; simp)
  obtain ⟨ω₁, h1, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun ω => 0 < μ ω) x
    ⟨ω₀, by simpa using h0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 hmax
  have h2 := h (x ω₁ + ε)
  rw [upperProb_eq, upperProb_eq] at h2
  have h3 : ∑ ω, (if x ω₁ + ε ≤ x ω then μ ω else 0) = 0 := by
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with h4
    · rcases (hμ.1 ω).eq_or_lt with h5 | h5
      · exact h5.symm
      · linarith [hmax ω h5]
    · rfl
  have h4 : 0 < ∑ ω, (if x ω₁ + ε ≤ x ω + ε then μ ω else 0) := by
    refine Finset.sum_pos' (fun ω _ => ?_) ⟨ω₁, Finset.mem_univ _, by simpa using h1⟩
    split_ifs
    exacts [hμ.1 ω, le_rfl]
  linarith

/-- Strictness is preserved by weak dominance below. -/
theorem StrictlyFirstOrderDominates.trans_weak {x y z : Ω → ℝ}
    (h : StrictlyFirstOrderDominates μ x y) (h' : FirstOrderDominates μ y z) :
    StrictlyFirstOrderDominates μ x z :=
  ⟨h.1.trans h', fun h2 => h.2 (h'.trans h2)⟩

/-- Exchanging consumption between two states so that the larger quantity comes to the state that is
at least as probable gives a stochastically dominating bundle, strictly if the state is more
probable, p. 122. -/
theorem dominates_swap {x y : Ω → ℝ} {ω ω' : Ω} (hne : ω ≠ ω') (h1 : y ω = x ω') (h2 : y ω' = x ω)
    (hy : ∀ i, i ≠ ω → i ≠ ω' → y i = x i) (hx : x ω < x ω') (hμ : μ ω' ≤ μ ω) :
    FirstOrderDominates μ y x ∧ (μ ω' < μ ω → StrictlyFirstOrderDominates μ y x) := by
  have key : ∀ a, upperProb μ y a - upperProb μ x a =
      if x ω < a ∧ a ≤ x ω' then μ ω - μ ω' else 0 := by
    intro a
    rw [upperProb_eq, upperProb_eq,
      sum_two_change hne (fun i z => if a ≤ z then μ i else 0) hy, h1, h2]
    split_ifs <;> first | linarith | (exfalso; grind)
  refine ⟨fun a => ?_, fun hlt => ⟨fun a => ?_, fun h => ?_⟩⟩
  · have := key a
    split_ifs at this <;> linarith
  · have := key a
    split_ifs at this <;> linarith
  · have h3 := key (x ω')
    simp only [hx, le_refl, and_self, ↓reduceIte] at h3
    linarith [h (x ω')]

variable {D : StateDataset κ Ω} {R : BundleRelation Ω}

/-- At an optimum no affordable bundle strictly dominates the demanded one. -/
theorem SophisticatedFor.not_dominated (hR : SophisticatedFor μ R) (h : D.WeaklyRationalizes R)
    {k : κ} {y : Ω → ℝ} (hy : 0 ≤ y) (hp : D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k) :
    ¬ StrictlyFirstOrderDominates μ y (D.x k) := fun hd =>
  (hR.strict ⟨y, hy⟩ ⟨D.x k, D.mem k⟩ hd).2 (h k ⟨y, hy⟩ hp)

/-- The first case in the proof of Theorem 8.5 (p. 121): if consumption is larger in state `ω'`,
which is at least as expensive, then `ω'` is at least as probable as `ω`. -/
theorem claim_8_2_reveals_weak (hR : SophisticatedFor μ R) (h : D.WeaklyRationalizes R) {k : κ}
    {ω ω' : Ω} (hp : D.p k ω ≤ D.p k ω') (hx : D.x k ω < D.x k ω') : μ ω ≤ μ ω' := by
  by_contra hn
  have hne : ω ≠ ω' := fun h => hx.ne (h ▸ rfl)
  obtain ⟨y, h1, h2, hy⟩ := exists_two_change hne (D.x k) (D.x k ω') (D.x k ω)
  refine hR.not_dominated h (y := y) (fun i => ?_) ?_
    ((dominates_swap hne h1 h2 hy hx (not_le.1 hn).le).2 (not_le.1 hn))
  · by_cases hi : i = ω
    · rw [hi, h1]
      exact D.mem k ω'
    · by_cases hi' : i = ω'
      · rw [hi', h2]
        exact D.mem k ω
      · rw [hy i hi hi']
        exact D.mem k i
  · have h3 := sum_two_change hne (fun i z => D.p k i * z) hy
    simp only [h1, h2] at h3
    unfold dotProduct
    nlinarith

/-- **Epstein's idea** (p. 121): if prices and consumption are higher in state `ω` than in state
`ω'`, then every probabilistically sophisticated rationalization has `μ ω > μ ω'`. -/
theorem claim_8_2_reveals_strict (hR : SophisticatedFor μ R) (h : D.WeaklyRationalizes R) {k : κ}
    {ω ω' : Ω} (hp : D.p k ω' < D.p k ω) (hx : D.x k ω' < D.x k ω) : μ ω' < μ ω := by
  by_contra hn
  have hne : ω' ≠ ω := fun h => hx.ne (h ▸ rfl)
  obtain ⟨y, h1, h2, hy⟩ := exists_two_change hne (D.x k) (D.x k ω) (D.x k ω')
  have hy0 : (0 : Ω → ℝ) ≤ y := by
    intro i
    by_cases hi : i = ω'
    · rw [hi, h1]
      exact D.mem k ω
    · by_cases hi' : i = ω
      · rw [hi', h2]
        exact D.mem k ω'
      · rw [hy i hi hi']
        exact D.mem k i
  have hcost : D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k := by
    have h3 := sum_two_change hne (fun i z => D.p k i * z) hy
    simp only [h1, h2] at h3
    unfold dotProduct
    nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 hx)]
  have hP : 0 < ∑ i, D.p k i :=
    Finset.sum_pos (fun i _ => D.price_pos k i) ⟨ω, Finset.mem_univ _⟩
  have hε : 0 < (D.p k ⬝ᵥ D.x k - D.p k ⬝ᵥ y) / ∑ i, D.p k i := div_pos (sub_pos.2 hcost) hP
  refine hR.not_dominated h (y := fun i => y i + (D.p k ⬝ᵥ D.x k - D.p k ⬝ᵥ y) / ∑ i, D.p k i)
    (fun i => add_nonneg (hy0 i) hε.le) ?_
    ((strictlyDominates_add_const hR.prob y hε).trans_weak
      (dominates_swap hne h1 h2 hy hx (not_lt.1 hn)).1)
  refine le_of_eq ?_
  calc ∑ i, D.p k i * (y i + (D.p k ⬝ᵥ D.x k - D.p k ⬝ᵥ y) / ∑ i, D.p k i)
      = D.p k ⬝ᵥ y + (∑ i, D.p k i) * ((D.p k ⬝ᵥ D.x k - D.p k ⬝ᵥ y) / ∑ i, D.p k i) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, dotProduct]
    _ = D.p k ⬝ᵥ D.x k := by
        rw [mul_div_cancel₀ _ hP.ne']
        ring

/-- **Theorem 8.5** (Chambers-Echenique, p. 121; Epstein). If a dataset has observations `l`, `m`
and states `ω`, `ω'` with `p^l_ω > p^l_ω'`, `p^m_ω ≤ p^m_ω'`, `x^l_ω > x^l_ω'` and
`x^m_ω' > x^m_ω`, then no probabilistically sophisticated preference weakly rationalizes it. -/
theorem theorem_8_5 {l m : κ} {ω ω' : Ω} (hpl : D.p l ω' < D.p l ω) (hpm : D.p m ω ≤ D.p m ω')
    (hxl : D.x l ω' < D.x l ω) (hxm : D.x m ω < D.x m ω') :
    ¬ ∃ R, ProbabilisticallySophisticated R ∧ D.WeaklyRationalizes R := by
  rintro ⟨R, ⟨μ, hR⟩, h⟩
  exact absurd (claim_8_2_reveals_strict hR h hpl hxl)
    (not_lt.2 (claim_8_2_reveals_weak hR h hpm hxm))

/-- A dataset to which Epstein's test applies: `(2, 1)` at prices `(2, 1)` and `(10, 20)` at
prices `(1, 2)`. -/
def epsteinData : StateDataset (Fin 2) (Fin 2) where
  x := ![![2, 1], ![10, 20]]
  p := ![![2, 1], ![1, 2]]
  mem := by
    intro k ω
    fin_cases k <;> fin_cases ω <;> norm_num
  price_pos := by
    intro k ω
    fin_cases k <;> fin_cases ω <;> norm_num

/-- The hypotheses of Theorem 8.5 can be satisfied. The dataset of the example satisfies the
generalized axiom of revealed preference, so the test is not implied by utility maximization. -/
theorem theorem_8_5_instance :
    epsteinData.GARP ∧
      ¬ ∃ R, ProbabilisticallySophisticated R ∧ epsteinData.WeaklyRationalizes R := by
  refine ⟨?_, theorem_8_5 (l := 0) (m := 1) (ω := 0) (ω' := 1) ?_ ?_ ?_ ?_⟩
  · rw [Dataset.garp_iff_matrixGARP]
    have ht : TransitiveRel fun k l : Fin 2 => l ≤ k := fun _ _ _ h h' => h'.trans h
    refine ht.acyclicPair.of_extends ⟨fun k l h => ?_, fun k l h => ?_⟩ <;> revert h <;>
      fin_cases k <;> fin_cases l <;>
      norm_num [epsteinData, Dataset.excess, dotProduct, Fin.sum_univ_two, StrictPart]
  all_goals norm_num [epsteinData]

/-- A strictly increasing function on a finite set of reals is a constant plus a positive
combination of the indicators of the upper half lines. -/
theorem exists_step_weights {u : ℝ → ℝ} (V : Finset ℝ) (hu : StrictMonoOn u V) :
    ∃ (c : ℝ) (w : ℝ → ℝ), (∀ v ∈ V, 0 < w v) ∧
      ∀ z ∈ V, u z = c + ∑ v ∈ V, if v ≤ z then w v else 0 := by
  classical
  induction V using Finset.induction_on_max with
  | empty => exact ⟨0, fun _ => 1, by simp, by simp⟩
  | insert a V hlt ih =>
    obtain ⟨c, w, hw, hz⟩ := ih (hu.mono (by simp))
    have ha : a ∉ V := fun h => (hlt a h).false
    obtain ⟨c', hc', hlast⟩ : ∃ c' : ℝ, (V.Nonempty → c' = c) ∧ c' + ∑ v ∈ V, w v < u a := by
      rcases V.eq_empty_or_nonempty with rfl | hne
      · exact ⟨u a - 1, fun h => absurd h (by simp), by simp⟩
      · refine ⟨c, fun _ => rfl, ?_⟩
        have h1 := hz _ (V.max'_mem hne)
        have h2 : ∑ v ∈ V, (if v ≤ V.max' hne then w v else 0) = ∑ v ∈ V, w v :=
          Finset.sum_congr rfl fun v hv => by simp only [V.le_max' v hv, ↓reduceIte]
        rw [h2] at h1
        rw [← h1]
        exact hu (by simp [V.max'_mem hne]) (by simp) (hlt _ (V.max'_mem hne))
    have hwV : ∀ v ∈ V, Function.update w a (u a - (c' + ∑ v ∈ V, w v)) v = w v :=
      fun v hv => Function.update_of_ne (hlt v hv).ne _ _
    refine ⟨c', Function.update w a (u a - (c' + ∑ v ∈ V, w v)), fun v hv => ?_, fun z hz' => ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [Function.update_self]
        linarith
      · rw [hwV v hv]
        exact hw v hv
    · rw [Finset.sum_insert ha, Function.update_self]
      rcases Finset.mem_insert.1 hz' with rfl | hzV
      · have h1 : ∑ v ∈ V, (if v ≤ z then Function.update w z (u z - (c' + ∑ v ∈ V, w v)) v
            else 0) = ∑ v ∈ V, w v :=
          Finset.sum_congr rfl fun v hv => by simp only [(hlt v hv).le, ↓reduceIte, hwV v hv]
        rw [h1]
        simp only [le_refl, ↓reduceIte]
        ring
      · have h1 : ∑ v ∈ V, (if v ≤ z then Function.update w a (u a - (c' + ∑ v ∈ V, w v)) v
            else 0) = ∑ v ∈ V, if v ≤ z then w v else 0 :=
          Finset.sum_congr rfl fun v hv => by rw [hwV v hv]
        rw [h1, hc' ⟨z, hzV⟩, hz z hzV]
        simp only [not_le.2 (hlt z hzV), ↓reduceIte, zero_add]

/-- Expected utility differences as positive combinations of differences of upper probabilities. -/
theorem expectedUtility_sub {u : ℝ → ℝ} (hu : StrictMonoOn u (Set.Ici 0))
    (hμ : μ ∈ probSimplex Ω) {x y : Ω → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ (V : Finset ℝ) (w : ℝ → ℝ), (∀ v ∈ V, 0 < w v) ∧ (∀ ω, x ω ∈ V ∧ y ω ∈ V) ∧
      expectedUtility μ u x - expectedUtility μ u y =
        ∑ v ∈ V, w v * (upperProb μ x v - upperProb μ y v) := by
  classical
  let V := Finset.univ.image x ∪ Finset.univ.image y
  have hV : ∀ ω, x ω ∈ V ∧ y ω ∈ V := fun ω => by simp [V]
  obtain ⟨c, w, hw, hz⟩ := exists_step_weights V (hu.mono (by
    intro v hv
    simp only [V, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hv
    rcases hv with ⟨ω, rfl⟩ | ⟨ω, rfl⟩
    exacts [hx ω, hy ω]))
  have key : ∀ t : Ω → ℝ, (∀ ω, t ω ∈ V) →
      expectedUtility μ u t = c + ∑ v ∈ V, w v * upperProb μ t v := by
    intro t ht
    unfold expectedUtility
    have h1 : ∀ ω, μ ω * u (t ω) = μ ω * c + ∑ v ∈ V, w v * if v ≤ t ω then μ ω else 0 := by
      intro ω
      rw [hz _ (ht ω), mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul]
    rw [Finset.sum_comm]
    simp only [upperProb_eq, Finset.mul_sum]
  refine ⟨V, w, hw, hV, ?_⟩
  rw [key x fun ω => (hV ω).1, key y fun ω => (hV ω).2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Claim** (p. 122): the subjective expected utility model is a special case of the
probabilistically sophisticated model. A preference given by expected utility with a strictly
increasing utility function is probabilistically sophisticated. -/
theorem claim_8_2_seu_sophisticated {u : ℝ → ℝ} (hu : StrictMonoOn u (Set.Ici 0))
    (hμ : μ ∈ probSimplex Ω) :
    SophisticatedFor μ fun x y : {x : Ω → ℝ | 0 ≤ x} =>
      expectedUtility μ u y ≤ expectedUtility μ u x := by
  classical
  have hweak : ∀ x y : {x : Ω → ℝ | 0 ≤ x}, FirstOrderDominates μ x y →
      expectedUtility μ u y ≤ expectedUtility μ u x := by
    intro x y h
    obtain ⟨V, w, hw, -, he⟩ := expectedUtility_sub hu hμ x.2 y.2
    refine sub_nonneg.1 (he ▸ Finset.sum_nonneg fun v hv => ?_)
    exact mul_nonneg (hw v hv).le (sub_nonneg.2 (h v))
  refine ⟨⟨fun x y => le_total _ _, fun x y z h h' => h'.trans h⟩, hμ, hweak, fun x y h => ?_⟩
  refine ⟨hweak x y h.1, fun hle => h.2 fun a => ?_⟩
  obtain ⟨V, w, hw, hV, he⟩ := expectedUtility_sub hu hμ x.2 y.2
  have hterm : ∀ v ∈ V, 0 ≤ w v * (upperProb μ x v - upperProb μ y v) := fun v hv =>
    mul_nonneg (hw v hv).le (sub_nonneg.2 (h.1 v))
  have h0 : ∑ v ∈ V, w v * (upperProb μ x v - upperProb μ y v) = 0 :=
    le_antisymm (he ▸ sub_nonpos.2 hle) (Finset.sum_nonneg hterm)
  have h1 : ∀ v ∈ V, upperProb μ x v = upperProb μ y v := fun v hv => by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0 v hv
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (hw v hv).ne')
  rcases (V.filter fun v => a ≤ v).eq_empty_or_nonempty with hne | hne
  · have h3 : ∀ v ∈ V, ¬ a ≤ v := fun v hv h =>
      Finset.notMem_empty v (hne ▸ Finset.mem_filter.2 ⟨hv, h⟩)
    simp only [upperProb_eq, h3 _ (hV _).1, h3 _ (hV _).2, ↓reduceIte, le_refl]
  · obtain ⟨hvV, hav⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
    have h3 : ∀ z ∈ V, (a ≤ z ↔ (V.filter fun v => a ≤ v).min' hne ≤ z) := fun z hz =>
      ⟨fun h => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hz, h⟩), fun h => hav.trans h⟩
    have h4 : ∀ t : Ω → ℝ, (∀ ω, t ω ∈ V) →
        upperProb μ t a = upperProb μ t ((V.filter fun v => a ≤ v).min' hne) := fun t ht => by
      simp only [upperProb_eq, h3 _ (ht _)]
    rw [h4 _ fun ω => (hV ω).1, h4 _ fun ω => (hV ω).2, h1 _ hvV]

/-- Risk neutrality with equal probabilities on two states is probabilistically sophisticated. -/
theorem sophisticated_instance : ProbabilisticallySophisticated
    fun x y : {x : Fin 2 → ℝ | 0 ≤ x} =>
      expectedUtility (fun _ : Fin 2 => 1 / 2) (fun z => z) y ≤
        expectedUtility (fun _ : Fin 2 => 1 / 2) (fun z => z) x :=
  ⟨_, claim_8_2_seu_sophisticated isRiskAverseUtility_id.strictMono
    ⟨fun _ => by norm_num, by norm_num⟩⟩

/-- **Claim** (p. 122) for datasets: a weakly SEU rationalizable dataset is weakly rationalizable by
a probabilistically sophisticated preference. -/
theorem claim_8_2_seu_sophisticated_data (h : SEURationalizable D) :
    ∃ R, ProbabilisticallySophisticated R ∧ D.WeaklyRationalizes R := by
  obtain ⟨μ, hμ, u, hu, hD⟩ := h
  exact ⟨_, ⟨μ, claim_8_2_seu_sophisticated hu.strictMono hμ⟩, fun k y hy => hD k y y.2 hy⟩

end CE.Uncertainty
