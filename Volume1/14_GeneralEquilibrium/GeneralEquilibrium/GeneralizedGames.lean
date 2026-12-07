/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.Appendix8
import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Generalized games

Kreps I, Definition 14.7 and Proposition 14.8, pp. 339–341. The strategy spaces may have
different finite dimensions. The constraints and the own-action objective use a full-profile
parameter; the theorem also allows dependence on its own component, and thus applies to the
book's special case where the parameter matters only through the other players' actions.
The lower-continuity hypothesis is the companion-sequence definition from Appendix 4.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- The finite product of the players' strategy sets. -/
def strategySet {I : Type*} {k : I → ℕ} (A : ∀ i, Set (Fin (k i) → ℝ)) :
    Set (∀ i, Fin (k i) → ℝ) := Set.univ.pi A

/-- Definition 14.7(d–e): every player chooses a feasible own-utility maximizer. -/
def GeneralizedNash {I : Type*} {k : I → ℕ}
    (A : ∀ i, Set (Fin (k i) → ℝ))
    (C : ∀ i, (∀ j, Fin (k j) → ℝ) → Set (Fin (k i) → ℝ))
    (u : ∀ i, (∀ j, Fin (k j) → ℝ) → (Fin (k i) → ℝ) → ℝ)
    (a : ∀ i, Fin (k i) → ℝ) : Prop :=
  a ∈ strategySet A ∧ ∀ i, a i ∈ C i a ∧ ∀ b ∈ C i a, u i a b ≤ u i a (a i)

/-- Problem 14.6: component best-response graphs combine into a closed product graph. -/
theorem productCorrespondence_closedGraph {I : Type*} {k : I → ℕ}
    {S : Set (∀ i, Fin (k i) → ℝ)} (hS : IsClosed S)
    {B : ∀ i, (∀ j, Fin (k j) → ℝ) → Set (Fin (k i) → ℝ)}
    (hB : ∀ i, IsClosed {v : (∀ j, Fin (k j) → ℝ) × (Fin (k i) → ℝ) |
      v.1 ∈ S ∧ v.2 ∈ B i v.1}) :
    IsClosed (FixedPoint.graphOn S (fun a => Set.univ.pi (fun i => B i a))) := by
  have heq : FixedPoint.graphOn S (fun a => Set.univ.pi (fun i => B i a)) =
      {v : (∀ i, Fin (k i) → ℝ) × (∀ i, Fin (k i) → ℝ) | v.1 ∈ S} ∩
        ⋂ i, (fun v => (v.1, v.2 i)) ⁻¹' {w | w.1 ∈ S ∧ w.2 ∈ B i w.1} := by
    ext v
    simp only [FixedPoint.graphOn, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩,
      fun h => ⟨h.1, fun i => (h.2 i).2⟩⟩
  rw [heq]
  exact (hS.preimage continuous_fst).inter (isClosed_iInter fun i =>
    (hB i).preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))

/-- Problem 14.6: the pasted correspondence is nonempty valued, convex valued and has
closed graph, given those properties for each component correspondence. -/
theorem problem_14_6 {I : Type*} {k : I → ℕ}
    {S : Set (∀ i, Fin (k i) → ℝ)} (hS : IsClosed S)
    {B : ∀ i, (∀ j, Fin (k j) → ℝ) → Set (Fin (k i) → ℝ)}
    (hne : ∀ i a, a ∈ S → (B i a).Nonempty)
    (hv : ∀ i a, a ∈ S → Convex ℝ (B i a))
    (hg : ∀ i, IsClosed {v : (∀ j, Fin (k j) → ℝ) × (Fin (k i) → ℝ) |
      v.1 ∈ S ∧ v.2 ∈ B i v.1}) :
    (∀ a ∈ S, (Set.univ.pi (fun i => B i a)).Nonempty) ∧
      (∀ a ∈ S, Convex ℝ (Set.univ.pi (fun i => B i a))) ∧
      IsClosed (FixedPoint.graphOn S (fun a => Set.univ.pi (fun i => B i a))) := by
  classical
  refine ⟨?_, ?_, productCorrespondence_closedGraph hS hg⟩
  · intro a ha
    exact ⟨fun i => (hne i a ha).choose, fun i _ => (hne i a ha).choose_spec⟩
  · intro a ha
    exact convex_pi fun i _ => hv i a ha

/-- Proposition 14.8: a generalized game satisfying compactness, convexity, continuity of
constraints, and continuous quasi-concave utility has an equilibrium. The correspondence
continuity is stated as closed graph and the book's feasible companion-sequence condition. -/
theorem proposition_14_8 {I : Type*} [Finite I] {k : I → ℕ}
    (A : ∀ i, Set (Fin (k i) → ℝ))
    (C : ∀ i, (∀ j, Fin (k j) → ℝ) → Set (Fin (k i) → ℝ))
    (u : ∀ i, (∀ j, Fin (k j) → ℝ) → (Fin (k i) → ℝ) → ℝ)
    (hAne : ∀ i, (A i).Nonempty) (hAc : ∀ i, IsCompact (A i))
    (hAv : ∀ i, Convex ℝ (A i))
    (hCm : ∀ i a, a ∈ strategySet A → C i a ⊆ A i)
    (hCne : ∀ i a, a ∈ strategySet A → (C i a).Nonempty)
    (hCv : ∀ i a, a ∈ strategySet A → Convex ℝ (C i a))
    (hCg : ∀ i, IsClosed {v : (∀ j, Fin (k j) → ℝ) × (Fin (k i) → ℝ) |
      v.1 ∈ strategySet A ∧ v.2 ∈ C i v.1})
    (hCl : ∀ i (a : ℕ → ∀ j, Fin (k j) → ℝ) a₀,
      (∀ n, a n ∈ strategySet A) → a₀ ∈ strategySet A → Tendsto a atTop (𝓝 a₀) →
      ∀ b ∈ C i a₀, ∃ bs : ℕ → Fin (k i) → ℝ,
        (∀ᶠ n in atTop, bs n ∈ C i (a n)) ∧ Tendsto bs atTop (𝓝 b))
    (huc : ∀ i, ContinuousOn (fun v => u i v.1 v.2) (strategySet A ×ˢ A i))
    (huv : ∀ i a, a ∈ strategySet A → QuasiconcaveOn ℝ (A i) (u i a)) :
    ∃ a, GeneralizedNash A C u a := by
  classical
  let _ := Fintype.ofFinite I
  let S := strategySet A
  have hSc : IsCompact S := isCompact_univ_pi hAc
  have hSne : S.Nonempty := ⟨fun i => (hAne i).choose, fun i _ => (hAne i).choose_spec⟩
  have hSv : Convex ℝ S := convex_pi fun i _ => hAv i
  let B : ∀ i, (∀ j, Fin (k j) → ℝ) → Set (Fin (k i) → ℝ) :=
    fun i a => {b | b ∈ C i a ∧ ∀ y ∈ C i a, u i a y ≤ u i a b}
  have hBne : ∀ i a, a ∈ S → (B i a).Nonempty := by
    intro i a ha
    have hclosed : IsClosed (C i a) := by
      have heq : C i a = (fun b => (a, b)) ⁻¹' {v | v.1 ∈ S ∧ v.2 ∈ C i v.1} := by
        ext b; simp [ha]
      rw [heq]
      exact (hCg i).preimage (continuous_const.prodMk continuous_id)
    have hCc := (hAc i).of_isClosed_subset hclosed (hCm i a ha)
    have hcont : ContinuousOn (u i a) (C i a) :=
      (huc i).comp (continuousOn_const.prodMk continuousOn_id)
        (fun b hb => ⟨ha, hCm i a ha hb⟩)
    exact hCc.exists_isMaxOn (hCne i a ha) hcont
  have hBv : ∀ i a, a ∈ S → Convex ℝ (B i a) := by
    intro i a ha b hb c hc r s hr hs hrs
    refine ⟨hCv i a ha hb.1 hc.1 hr hs hrs, fun y hy => ?_⟩
    exact (le_min (hb.2 y hy) (hc.2 y hy)).trans
      ((quasiconcaveOn_iff_min_le.mp (huv i a ha)).2
        (hCm i a ha hb.1) (hCm i a ha hc.1) hr hs hrs)
  have hBg : ∀ i, IsClosed {v : (∀ j, Fin (k j) → ℝ) × (Fin (k i) → ℝ) |
      v.1 ∈ S ∧ v.2 ∈ B i v.1} := by
    intro i
    refine IsSeqClosed.isClosed fun v w hv hw => ?_
    have hpa := (continuous_fst.tendsto w).comp hw
    have hwa := hSc.isClosed.mem_of_tendsto hpa (Eventually.of_forall fun n => (hv n).1)
    have hwb := (hCg i).mem_of_tendsto hw
      (Eventually.of_forall fun n => ⟨(hv n).1, (hv n).2.1⟩)
    refine ⟨hwa, hwb.2, fun y hy => ?_⟩
    obtain ⟨ys, hys, hylim⟩ := hCl i (fun n => (v n).1) w.1 (fun n => (hv n).1)
      hwa hpa y hy
    have hlim1 : Tendsto (fun n => u i (v n).1 (ys n)) atTop (𝓝 (u i w.1 y)) := by
      apply ((huc i) (w.1, y) ⟨hwa, hCm i w.1 hwa hy⟩).tendsto.comp (f := fun n => ((v n).1, ys n))
      refine tendsto_nhdsWithin_iff.mpr ⟨hpa.prodMk_nhds hylim, ?_⟩
      exact hys.mono fun n hn => ⟨(hv n).1, hCm i _ (hv n).1 hn⟩
    have hlim2 : Tendsto (fun n => u i (v n).1 (v n).2) atTop (𝓝 (u i w.1 w.2)) := by
      apply ((huc i) w ⟨hwa, hCm i w.1 hwa hwb.2⟩).tendsto.comp
      exact tendsto_nhdsWithin_iff.mpr ⟨hw,
        Eventually.of_forall fun n => ⟨(hv n).1, hCm i _ (hv n).1 (hv n).2.1⟩⟩
    exact le_of_tendsto_of_tendsto hlim1 hlim2 (hys.mono fun n hn => (hv n).2.2 _ hn)
  obtain ⟨a, ha, hfix⟩ := FixedPoint.kakutani
    (F := fun a => Set.univ.pi (fun i => B i a)) hSc hSv hSne
    (fun a ha => ⟨fun i => (hBne i a ha).choose,
      fun i _ => (hBne i a ha).choose_spec⟩)
    (fun a ha => convex_pi fun i _ => hBv i a ha)
    (fun a ha b hb i _ => hCm i a ha (hb i (Set.mem_univ i)).1)
    (productCorrespondence_closedGraph hSc.isClosed hBg)
  exact ⟨a, ha, fun i => hfix i (Set.mem_univ i)⟩

/-- The literal two-player heads/tails feasibility pathology on pp. 339–340: player one's
choice must equal player two's, while player two's must differ from player one's. -/
theorem headsTails_no_feasible_profile :
    ¬ ∃ a b : Bool, a ∈ ({b} : Set Bool) ∧ b ∈ ({!a} : Set Bool) := by
  rintro ⟨a, b, hab, hba⟩
  simp only [Set.mem_singleton_iff] at hab hba
  subst b
  cases a <;> simp at hba

end Kreps.GeneralEquilibrium
