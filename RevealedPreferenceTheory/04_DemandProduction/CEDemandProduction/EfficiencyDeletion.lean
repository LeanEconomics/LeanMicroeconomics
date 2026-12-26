/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.EfficiencyIndex

/-!
# The smallest number of deleted observations

Chambers and Echenique, *Revealed Preference Theory*, p. 81: the measure of Houtman and Maks (1985),
the smallest number of observations one has to delete for the data to satisfy GARP.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} [Fintype ι]

/-- The data without the observations in `S`. -/
def deleteObservations (D : Dataset κ (Orthant ι)) (S : Finset κ) :
    Dataset {k // k ∉ S} (Orthant ι) where
  x k := D.x k
  p k := D.p k
  mem k := D.mem k
  price_pos k := D.price_pos k

/-- The numbers of observations whose deletion can lead to GARP. -/
def deletionNumbers (D : Dataset κ (Orthant ι)) : Set ℕ :=
  {n | ∃ S : Finset κ, S.card = n ∧ (deleteObservations D S).GARP}

/-- The **Houtman-Maks measure** (p. 81). -/
noncomputable def houtmanMaks (D : Dataset κ (Orthant ι)) : ℕ := sInf (deletionNumbers D)

/-- Data with at most one observation satisfy GARP. -/
theorem deletion_garp_of_subsingleton [Subsingleton κ] (D : Dataset κ (Orthant ι)) : D.GARP := by
  rw [Dataset.garp_iff_matrixGARP]
  intro k l _ h
  rw [Subsingleton.elim l k, Dataset.excess_self] at h
  exact h.false

/-- Deleting observations keeps GARP. -/
theorem deletion_garp {D : Dataset κ (Orthant ι)} (h : D.GARP) (S : Finset κ) :
    (deleteObservations D S).GARP :=
  AcyclicPair.of_extends h ⟨fun _ _ ⟨k, hk, hy⟩ => ⟨k, hk, hy⟩, fun _ _ ⟨k, hk, hy⟩ => ⟨k, hk, hy⟩⟩

/-- **The measure is well defined and attained** for finite data, and at most `K - 1`. -/
theorem claim_5_4_houtman_maks [Fintype κ] [Nonempty κ] (D : Dataset κ (Orthant ι)) :
    houtmanMaks D ∈ deletionNumbers D ∧ houtmanMaks D ≤ Fintype.card κ - 1 := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have h : Fintype.card κ - 1 ∈ deletionNumbers D := by
    refine ⟨Finset.univ.erase k₀, by simp, ?_⟩
    have : Subsingleton {k // k ∉ Finset.univ.erase k₀} := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : a.1 = k₀ := by simpa using a.2
      have hb : b.1 = k₀ := by simpa using b.2
      rw [ha, hb]
    exact deletion_garp_of_subsingleton _
  exact ⟨Nat.sInf_mem ⟨_, h⟩, Nat.sInf_le h⟩

/-- **The measure is zero iff the data satisfy GARP.** -/
theorem claim_5_4_houtman_maks_zero [Finite κ] [Nonempty κ] (D : Dataset κ (Orthant ι)) :
    houtmanMaks D = 0 ↔ D.GARP := by
  have := Fintype.ofFinite κ
  constructor
  · intro h
    obtain ⟨S, hS, hG⟩ := (claim_5_4_houtman_maks D).1
    rw [h, Finset.card_eq_zero] at hS
    subst hS
    rw [Dataset.garp_iff_matrixGARP] at hG ⊢
    intro k l hkl hlk
    refine hG ⟨k, Finset.notMem_empty k⟩ ⟨l, Finset.notMem_empty l⟩ ?_ hlk
    exact ReflTransGen.lift (fun k => (⟨k, Finset.notMem_empty k⟩ : {k // k ∉ (∅ : Finset κ)}))
      (fun _ _ => id) _ _ hkl
  · exact fun h => Nat.le_zero.1 (Nat.sInf_le ⟨∅, Finset.card_empty, deletion_garp h ∅⟩)

/-- For two observations that violate GARP, as in Figure 5.2, the measure is one. -/
theorem claim_5_4_houtman_maks_figure_5_2 : houtmanMaks figure_5_2_x = 1 := by
  have h1 := (claim_5_4_houtman_maks figure_5_2_x).2
  have h2 : houtmanMaks figure_5_2_x ≠ 0 := by
    intro h
    have h3 := claim_5_1_1_garp_one ((claim_5_4_houtman_maks_zero _).1 h)
    rw [claim_5_1_3_figure_5_2_indices.1.1] at h3
    norm_num at h3
  rw [Fintype.card_bool] at h1
  lia

end CE.DemandProduction
