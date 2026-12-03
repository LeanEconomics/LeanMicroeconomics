/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.HullUtility

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ClosedHull.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Closed comprehensive convex hulls and expenditure equivalence

Kreps I, Proposition 10.9 and Propositions 10.11–10.12, pp. 241–244.
Carathéodory embeds every convex mixture into a fixed family of dimension plus one.
Weights and weighted bundles have compact bounds. A closed perspective treats vanishing
weights correctly, yielding closedness and a parameterized closed-graph theorem.
Positive-price separation then recovers each hull, including empty sets via extended costs.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open Filter Topology
variable {k : ℕ}

/-- The closed perspective permits nonnegative residual vectors at zero weight. -/
def HullPerspective (X : Set (Fin k → ℝ)) : Set (ℝ × (Fin k → ℝ)) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.1 ≠ 0 → q.1⁻¹ • q.2 ∈ X)}

/-- Closedness of the perspective includes limits where the mixing weight vanishes. -/
theorem hullPerspective_closed {X : Set (Fin k → ℝ)} (hX : IsClosed X) :
    IsClosed (HullPerspective X) := by
  apply isSeqClosed_iff_isClosed.mp
  intro q q₀ hq ht
  have ha := continuous_fst.tendsto q₀ |>.comp ht
  have hv := continuous_snd.tendsto q₀ |>.comp ht
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ha
      (Eventually.of_forall fun n => (hq n).1),
    le_of_tendsto_of_tendsto tendsto_const_nhds hv
      (Eventually.of_forall fun n => (hq n).2.1), ?_⟩
  intro hn
  have hn' : ∀ᶠ n in atTop, (q n).1 ≠ 0 :=
    ha.eventually (eventually_ne_nhds hn)
  apply hX.mem_of_tendsto (ha.inv₀ hn |>.smul hv)
  exact hn'.mono fun n h => (hq n).2.2 h

/-- Carathéodory embeds every hull witness into a fixed family of dimension plus one terms. -/
theorem comprehensiveConvexHull_fixed_perspective {X : Set (Fin k → ℝ)}
    (hX : ∀ z ∈ X, 0 ≤ z) {x : Fin k → ℝ} (hx : x ∈ ComprehensiveConvexHull X) :
    ∃ (a : Fin (k + 1) → ℝ) (v : Fin (k + 1) → Fin k → ℝ),
      (∀ i, (a i, v i) ∈ HullPerspective X) ∧ ∑ i, a i = 1 ∧ ∑ i, v i ≤ x := by
  classical
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hc : Fintype.card ι ≤ Fintype.card (Fin (k + 1)) := by
    have hc := hai.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
    simpa using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let a : Fin (k + 1) → ℝ := fun j => ∑ i, if e i = j then w i else 0
  let v : Fin (k + 1) → Fin k → ℝ := fun j => ∑ i, if e i = j then w i • z i else 0
  have ha (i : ι) : a (e i) = w i := by simp [a, e.injective.eq_iff]
  have hv (i : ι) : v (e i) = w i • z i := by simp [v, e.injective.eq_iff]
  refine ⟨a, v, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [ha, hv]
      refine ⟨(hw i).le, fun l => mul_nonneg (hw i).le (hX (z i) (hz ⟨i, rfl⟩) l), ?_⟩
      intro hi
      simpa [smul_smul, hi] using hz ⟨i, rfl⟩
    · have hnot : ∀ i, e i ≠ j := by simpa using hj
      have ha0 : a j = 0 := by simp [a, hnot]
      have hv0 : v j = 0 := by simp [v, hnot]
      simp only [HullPerspective, Set.mem_ofPred_eq, ha0, hv0, le_refl, ne_eq, not_true_eq_false,
        false_implies, and_self]
  · dsimp [a]
    rw [Finset.sum_comm]
    simpa using hw1
  · dsimp [v]
    rw [Finset.sum_comm]
    simpa [hwz] using hyx

/-- Conversely, zero-weight residuals only add a comprehensive upward displacement. -/
theorem comprehensiveConvexHull_of_fixed_perspective {X : Set (Fin k → ℝ)}
    {x : Fin k → ℝ} (a : Fin (k + 1) → ℝ) (v : Fin (k + 1) → Fin k → ℝ)
    (hp : ∀ i, (a i, v i) ∈ HullPerspective X)
    (ha : ∑ i, a i = 1) (hv : ∑ i, v i ≤ x) : x ∈ ComprehensiveConvexHull X := by
  classical
  have hi : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    have hz : ∑ i, a i = 0 := Finset.sum_eq_zero fun i _ => h i
    linarith
  obtain ⟨i₀, hi₀⟩ := hi
  let z₀ := (a i₀)⁻¹ • v i₀
  have hz₀ : z₀ ∈ X := (hp i₀).2.2 hi₀
  let z := fun i => if a i = 0 then z₀ else (a i)⁻¹ • v i
  have hz : ∀ i, z i ∈ X := by
    intro i
    dsimp [z]
    split_ifs with hi
    · exact hz₀
    · exact (hp i).2.2 hi
  have hsum : ∑ i, a i • z i ≤ ∑ i, v i := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : a i = 0
    · simp only [hi, zero_smul]
      exact (hp i).2.1
    · simp [z, hi, smul_smul]
  exact ⟨_, mem_convexHull_of_exists_fintype a z (fun i => (hp i).1) ha hz rfl, hsum.trans hv⟩

/-- **Proposition 10.9:** a closed nonnegative set has a closed comprehensive convex hull. -/
theorem proposition_10_9 {X : Set (Fin k → ℝ)} (hclosed : IsClosed X)
    (hX : ∀ z ∈ X, 0 ≤ z) : IsClosed (ComprehensiveConvexHull X) := by
  classical
  apply isSeqClosed_iff_isClosed.mp
  intro x x₀ hx ht
  choose a v hp ha hv using fun n => comprehensiveConvexHull_fixed_perspective hX (hx n)
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  have hxm (n : ℕ) (j : Fin k) : x n j ≤ M j := hM ⟨n, rfl⟩ j
  let q := fun n => (a n, v n)
  let K := Set.Icc (0 : (Fin (k + 1) → ℝ) × (Fin (k + 1) → Fin k → ℝ))
    ((1 : Fin (k + 1) → ℝ), fun _ => M)
  have hq : ∀ n, q n ∈ K := by
    intro n
    refine ⟨⟨fun i => (hp n i).1, fun i => (hp n i).2.1⟩, ?_, ?_⟩
    · intro i
      change a n i ≤ 1
      have h := Finset.single_le_sum (fun j _ => (hp n j).1) (Finset.mem_univ i)
      simpa only [ha n] using h
    · intro i j
      have h : v n i ≤ ∑ t, v n t :=
        Finset.single_le_sum (fun t _ => (hp n t).2.1) (Finset.mem_univ i)
      exact (h j).trans ((hv n j).trans (hxm n j))
  obtain ⟨q₀, _, φ, hφ, hqt⟩ := (isCompact_Icc : IsCompact K).tendsto_subseq hq
  have hpers : ∀ i, (q₀.1 i, q₀.2 i) ∈ HullPerspective X := by
    intro i
    have hc : Continuous (fun q : (Fin (k + 1) → ℝ) ×
        (Fin (k + 1) → Fin k → ℝ) => (q.1 i, q.2 i)) := by fun_prop
    exact (hullPerspective_closed hclosed).mem_of_tendsto
      (hc.continuousAt.tendsto.comp hqt) (Eventually.of_forall fun n => hp (φ n) i)
  have hac : Continuous (fun q : (Fin (k + 1) → ℝ) ×
      (Fin (k + 1) → Fin k → ℝ) => ∑ i, q.1 i) := by fun_prop
  have hvc : Continuous (fun q : (Fin (k + 1) → ℝ) ×
      (Fin (k + 1) → Fin k → ℝ) => ∑ i, q.2 i) := by fun_prop
  have ha₀ : ∑ i, q₀.1 i = 1 := by
    have hlim := hac.continuousAt.tendsto.comp hqt
    have hconst : Tendsto (fun n => ∑ i, a (φ n) i) atTop (𝓝 (1 : ℝ)) := by
      simpa only [ha] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    exact tendsto_nhds_unique hlim hconst
  have hv₀ : ∑ i, q₀.2 i ≤ x₀ :=
    le_of_tendsto_of_tendsto (hvc.continuousAt.tendsto.comp hqt)
      (ht.comp hφ.tendsto_atTop) (Eventually.of_forall fun n => hv (φ n))
  exact comprehensiveConvexHull_of_fixed_perspective q₀.1 q₀.2 hpers ha₀ hv₀

open ClassicalDemand ConsumerChoice

/-- Positive-price cost inequalities recover the comprehensive convex hull of a closed set. -/
theorem comprehensiveConvexHull_recovered {X : Set (Fin k → ℝ)} (hclosed : IsClosed X)
    (hX : ∀ z ∈ X, 0 ≤ z) (x : Fin k → ℝ) :
    x ∈ ComprehensiveConvexHull X ↔ ∀ p : Fin k → ℝ, StrictlyPositive p →
      supportFnE X p ≤ ((p ⬝ᵥ x : ℝ) : EReal) := by
  rw [vcost_iii (proposition_10_9 hclosed hX) (comprehensiveConvexHull_convex X)
    (fun _ hx _ hxy => comprehensiveConvexHull_upward hx hxy)
    (comprehensiveConvexHull_nonnegative hX)]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [comprehensiveConvexHull_extendedExpenditure hX hp]

/-- **Proposition 10.11:** equality of expenditure at a target is equivalent to equality
of its comprehensive convex upper contours. Empty contours use infinite expenditure. -/
theorem proposition_10_11_iff {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k)) (v : ℝ) :
    ComprehensiveConvexHull (empConstraintSet u v) =
      ComprehensiveConvexHull (empConstraintSet w v) ↔
        ∀ p, StrictlyPositive p → ExtendedExpenditure u p v = ExtendedExpenditure w p v := by
  constructor
  · exact fun h _ hp => proposition_10_11_forward h hp
  · intro he
    ext x
    rw [comprehensiveConvexHull_recovered (isClosed_empConstraintSet hu v) (fun _ hx => hx.1),
      comprehensiveConvexHull_recovered (isClosed_empConstraintSet hw v) (fun _ hx => hx.1)]
    exact forall_congr' fun p => forall_congr' fun hp => by
      change (ExtendedExpenditure u p v ≤ _) ↔ (ExtendedExpenditure w p v ≤ _)
      rw [he p hp]

/-- **Corollary 10.12:** the expenditure functions agree exactly when all their hulls agree. -/
theorem corollary_10_12 {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k)) :
    (∀ p, StrictlyPositive p → ∀ v, ExtendedExpenditure u p v = ExtendedExpenditure w p v) ↔
      ∀ v, ComprehensiveConvexHull (empConstraintSet u v) =
        ComprehensiveConvexHull (empConstraintSet w v) :=
  ⟨fun h v => (proposition_10_11_iff hu hw v).mpr fun p hp => h p hp v,
    fun h p hp v => (proposition_10_11_iff hu hw v).mp (h v) p hp⟩

/-- A closed parameterized constraint graph has a closed perspective graph. -/
theorem hullPerspective_closed_graph {X : ℝ → Set (Fin k → ℝ)}
    (hX : IsClosed {q : ℝ × (Fin k → ℝ) | q.2 ∈ X q.1}) :
    IsClosed {q : ℝ × (ℝ × (Fin k → ℝ)) | q.2 ∈ HullPerspective (X q.1)} := by
  apply isSeqClosed_iff_isClosed.mp
  intro q q₀ hq ht
  have hr := continuous_fst.tendsto q₀ |>.comp ht
  have ha := (continuous_fst.comp continuous_snd).tendsto q₀ |>.comp ht
  have hv := (continuous_snd.comp continuous_snd).tendsto q₀ |>.comp ht
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ha
      (Eventually.of_forall fun n => (hq n).1),
    le_of_tendsto_of_tendsto tendsto_const_nhds hv
      (Eventually.of_forall fun n => (hq n).2.1), ?_⟩
  intro hn
  have hn' : ∀ᶠ n in atTop, (q n).2.1 ≠ 0 := ha.eventually (eventually_ne_nhds hn)
  exact hX.mem_of_tendsto (hr.prodMk_nhds (ha.inv₀ hn |>.smul hv))
    (hn'.mono fun n h => (hq n).2.2 h)

/-- Comprehensive convexification preserves a closed graph of nonnegative constraint sets. -/
theorem comprehensiveConvexHull_closed_graph {X : ℝ → Set (Fin k → ℝ)}
    (hclosed : IsClosed {q : ℝ × (Fin k → ℝ) | q.2 ∈ X q.1})
    (hX : ∀ r z, z ∈ X r → 0 ≤ z) :
    IsClosed {q : ℝ × (Fin k → ℝ) | q.2 ∈ ComprehensiveConvexHull (X q.1)} := by
  classical
  apply isSeqClosed_iff_isClosed.mp
  intro t t₀ ht hlim
  have hxt := continuous_snd.tendsto t₀ |>.comp hlim
  choose a v hp ha hv using fun n => comprehensiveConvexHull_fixed_perspective
    (hX (t n).1) (ht n)
  obtain ⟨M, hM⟩ := hxt.bddAbove_range
  let q := fun n => (a n, v n)
  let K := Set.Icc (0 : (Fin (k + 1) → ℝ) × (Fin (k + 1) → Fin k → ℝ))
    ((1 : Fin (k + 1) → ℝ), fun _ => M)
  have hq : ∀ n, q n ∈ K := by
    intro n
    refine ⟨⟨fun i => (hp n i).1, fun i => (hp n i).2.1⟩, ?_, ?_⟩
    · intro i
      change a n i ≤ 1
      have h := Finset.single_le_sum (fun j _ => (hp n j).1) (Finset.mem_univ i)
      simpa only [ha n] using h
    · intro i j
      have h : v n i ≤ ∑ t, v n t :=
        Finset.single_le_sum (fun t _ => (hp n t).2.1) (Finset.mem_univ i)
      exact (h j).trans ((hv n j).trans (hM ⟨n, rfl⟩ j))
  obtain ⟨q₀, _, φ, hφ, hqt⟩ := (isCompact_Icc : IsCompact K).tendsto_subseq hq
  have hpers : ∀ i, (q₀.1 i, q₀.2 i) ∈ HullPerspective (X t₀.1) := by
    intro i
    have hc : Continuous (fun q : (Fin (k + 1) → ℝ) ×
        (Fin (k + 1) → Fin k → ℝ) => (q.1 i, q.2 i)) := by fun_prop
    exact (hullPerspective_closed_graph hclosed).mem_of_tendsto
      (((continuous_fst.tendsto t₀).comp (hlim.comp hφ.tendsto_atTop)).prodMk_nhds
        (hc.continuousAt.tendsto.comp hqt)) (Eventually.of_forall fun n => hp (φ n) i)
  have hac : Continuous (fun q : (Fin (k + 1) → ℝ) ×
      (Fin (k + 1) → Fin k → ℝ) => ∑ i, q.1 i) := by fun_prop
  have hvc : Continuous (fun q : (Fin (k + 1) → ℝ) ×
      (Fin (k + 1) → Fin k → ℝ) => ∑ i, q.2 i) := by fun_prop
  have ha₀ : ∑ i, q₀.1 i = 1 := by
    have hlim := hac.continuousAt.tendsto.comp hqt
    have hconst : Tendsto (fun n => ∑ i, a (φ n) i) atTop (𝓝 (1 : ℝ)) := by
      simpa only [ha] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    exact tendsto_nhds_unique hlim hconst
  have hv₀ : ∑ i, q₀.2 i ≤ t₀.2 :=
    le_of_tendsto_of_tendsto (hvc.continuousAt.tendsto.comp hqt)
      (hxt.comp hφ.tendsto_atTop) (Eventually.of_forall fun n => hv (φ n))
  exact comprehensiveConvexHull_of_fixed_perspective q₀.1 q₀.2 hpers ha₀ hv₀

end Kreps.ClassicDemandTheory.Expenditure
