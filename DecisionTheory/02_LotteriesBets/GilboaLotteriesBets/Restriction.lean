/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.SegmentFacts

/-!
# Lotteries on a subset of the outcomes, and patching of utilities

Gilboa, pp. 120-122. A preference on all lotteries is restricted to the lotteries whose support
lies in a given set of outcomes. The axioms V1-V3 pass to the restriction, representations are
unique on it, and representations on all finite sets of outcomes can be patched together. The
algebraic and the geometric proof of Theorem 3 both end with this step.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {X Y : Type*}

/-- The preference between lotteries on `Y` obtained by carrying them to `X`. -/
def PullPref (f : Y → X) (r : SimpleLottery X → SimpleLottery X → Prop)
    (P Q : SimpleLottery Y) : Prop :=
  r (P.map f) (Q.map f)

/-- Relabelling outcomes commutes with mixing. -/
theorem restrict_map_mix (f : Y → X) (a : Weight) (P Q : SimpleLottery Y) :
    (Mix a P Q).map f = Mix a (P.map f) (Q.map f) :=
  (StdSimplex.isAffineMap_map ℝ f).map_convexCombPair ..

/-- Relabelling a sure outcome. -/
theorem restrict_map_pure (f : Y → X) (y : Y) :
    (PureLottery y).map f = PureLottery (f y) :=
  StdSimplex.map_single y f

/-- Expected utility after relabelling is the expectation of the composed utility. -/
theorem restrict_expectedUtility_map (f : Y → X) (u : X → ℝ) (P : SimpleLottery Y) :
    ExpectedUtility u (P.map f) = ExpectedUtility (u ∘ f) P := by
  unfold ExpectedUtility
  rw [StdSimplex.weights_map, Finsupp.sum_mapDomain_index]
  · rfl
  · intro x
    exact zero_mul _
  · intro x a b
    exact add_mul a b _

/-- V1-V3 pass to lotteries on a smaller or relabelled set of outcomes. -/
theorem restrict_vnmAxioms (f : Y → X) {r : SimpleLottery X → SimpleLottery X → Prop}
    (h : VNMAxioms r) : VNMAxioms (PullPref f r) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨fun P Q => h1 _ _, fun P Q R => h2 _ _ _⟩, ?_, ?_⟩
  · intro P Q R hPQ hQR
    obtain ⟨a, b, ha, hb, h5, h6⟩ := h3 _ _ _ hPQ hQR
    refine ⟨a, b, ha, hb, ?_, ?_⟩
    · simpa only [Strict, PullPref, restrict_map_mix] using h5
    · simpa only [Strict, PullPref, restrict_map_mix] using h6
  · intro P Q R a h0 h5
    simpa only [PullPref, restrict_map_mix] using h4 (P.map f) (Q.map f) (R.map f) a h0 h5

/-- The utility `u` represents the preference on the lotteries with support in `S`. -/
def RepOn (S : Set X) (u : X → ℝ) (r : SimpleLottery X → SimpleLottery X → Prop) : Prop :=
  ∀ P Q : SimpleLottery X, ↑P.weights.support ⊆ S → ↑Q.weights.support ⊆ S →
    (r P Q ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)

/-- The support of a lottery carried from a subset lies in the subset. -/
theorem restrict_support_map (S : Set X) (P : SimpleLottery S) :
    ↑(P.map Subtype.val).weights.support ⊆ S := by
  classical
  intro x hx
  rw [StdSimplex.weights_map] at hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  exact y.2

/-- A lottery with support in a set comes from a lottery on that set. -/
theorem restrict_exists_map (S : Set X) (P : SimpleLottery X) (h : ↑P.weights.support ⊆ S) :
    ∃ P' : SimpleLottery S, P'.map Subtype.val = P := by
  apply (StdSimplex.mem_range_map_iff (R := ℝ) (Subtype.val : S → X) P).mpr
  intro x hx
  by_contra hn
  exact hx ⟨⟨x, h (Finsupp.mem_support_iff.mpr hn)⟩, rfl⟩

/-- Representation on a set of outcomes is representation of the restricted preference. -/
theorem repOn_iff (S : Set X) (u : X → ℝ) (r : SimpleLottery X → SimpleLottery X → Prop) :
    RepOn S u r ↔ Represents (ExpectedUtility (u ∘ Subtype.val)) (PullPref (Subtype.val : S → X) r)
    := by
  constructor
  · intro h P Q
    rw [← restrict_expectedUtility_map, ← restrict_expectedUtility_map]
    exact h _ _ (restrict_support_map S P) (restrict_support_map S Q)
  · intro h P Q hP hQ
    obtain ⟨P, rfl⟩ := restrict_exists_map S P hP
    obtain ⟨Q, rfl⟩ := restrict_exists_map S Q hQ
    rw [restrict_expectedUtility_map, restrict_expectedUtility_map]
    exact h P Q

/-- A representation on a set is one on every subset. -/
theorem repOn_mono {S T : Set X} (hST : S ⊆ T) {u : X → ℝ}
    {r : SimpleLottery X → SimpleLottery X → Prop} (h : RepOn T u r) : RepOn S u r :=
  fun P Q hP hQ => h P Q (hP.trans hST) (hQ.trans hST)

/-- Two representations on the same set of outcomes agree on it up to a positive affine
transformation (Gilboa, pp. 120-121). -/
theorem repOn_unique {S : Set X} {u v : X → ℝ} {r : SimpleLottery X → SimpleLottery X → Prop}
    (hu : RepOn S u r) (hv : RepOn S v r) :
    ∃ A > 0, ∃ B : ℝ, ∀ x ∈ S, v x = A * u x + B := by
  obtain ⟨A, hA, B, h⟩ := proposition_5_3_unique ((repOn_iff S u r).mp hu)
    ((repOn_iff S v r).mp hv)
  exact ⟨A, hA, B, fun x hx => h ⟨x, hx⟩⟩

/-- A positive affine transformation of a representation on a set is a representation there. -/
theorem repOn_affine {S : Set X} {u : X → ℝ} {r : SimpleLottery X → SimpleLottery X → Prop}
    (hu : RepOn S u r) (A B : ℝ) (hA : 0 < A) : RepOn S (fun x => A * u x + B) r := by
  rw [repOn_iff] at hu ⊢
  exact (theorem_3_unique hu _).mpr ⟨A, hA, B, fun _ => rfl⟩

/-- A representation on a set can be normalised at two outcomes that are strictly ranked. -/
theorem repOn_normalised {S : Set X} {u : X → ℝ} {r : SimpleLottery X → SimpleLottery X → Prop}
    (hu : RepOn S u r) {g b : X} (hg : g ∈ S) (hb : b ∈ S)
    (hgb : Strict r (PureLottery g) (PureLottery b)) :
    ∃ v, RepOn S v r ∧ v g = 1 ∧ v b = 0 := by
  have hs (x : X) (hx : x ∈ S) : ↑(PureLottery x).weights.support ⊆ S := by
    intro y hy
    have : y = x := by simpa [PureLottery, Finsupp.single_apply, eq_comm] using hy
    exact this ▸ hx
  have h1 : u b < u g := by
    have h := hgb.2
    rw [hu _ _ (hs b hb) (hs g hg), expectedUtility_pure, expectedUtility_pure] at h
    exact not_le.mp h
  have h2 : 0 < u g - u b := sub_pos.mpr h1
  refine ⟨_, repOn_affine hu (u g - u b)⁻¹ (-((u g - u b)⁻¹ * u b)) (inv_pos.mpr h2), ?_, ?_⟩
  · rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ h2.ne']
  · exact add_neg_cancel _

/-- Two representations on a set that agree at two strictly ranked outcomes agree on the whole
set. -/
theorem repOn_agree {S : Set X} {u v : X → ℝ} {r : SimpleLottery X → SimpleLottery X → Prop}
    (hu : RepOn S u r) (hv : RepOn S v r) {g b : X} (hg : g ∈ S) (hb : b ∈ S)
    (h1 : u g = 1) (h2 : u b = 0) (h3 : v g = 1) (h4 : v b = 0) : ∀ x ∈ S, v x = u x := by
  obtain ⟨A, _, B, h⟩ := repOn_unique hu hv
  have h5 := h g hg
  have h6 := h b hb
  rw [h1, h3] at h5
  rw [h2, h4] at h6
  have hB : B = 0 := by linarith
  have hA : A = 1 := by linarith
  intro x hx
  rw [h x hx, hA, hB]
  ring

/-- **Patching** (Gilboa, pp. 120-122). If the preference has an expected-utility representation
on the lotteries over every finite set of outcomes, then it has one on all lotteries. -/
theorem claim_9_3_patching {r : SimpleLottery X → SimpleLottery X → Prop}
    (h : ∀ F : Finset X, ∃ u, RepOn (F : Set X) u r) :
    ∃ u : X → ℝ, Represents (ExpectedUtility u) r := by
  classical
  by_cases hex : ∃ g b, Strict r (PureLottery g) (PureLottery b)
  · obtain ⟨g, b, hgb⟩ := hex
    have h' (F : Finset X) : ∃ u, RepOn (↑(insert g (insert b F)) : Set X) u r ∧
        u g = 1 ∧ u b = 0 := by
      obtain ⟨u, hu⟩ := h (insert g (insert b F))
      exact repOn_normalised hu (by simp) (by simp) hgb
    choose U hU hg hb using h'
    refine ⟨fun x => U {x} x, fun P Q => ?_⟩
    let F := P.weights.support ∪ Q.weights.support
    have he (x : X) (hx : x ∈ F) : U F x = U {x} x := by
      refine repOn_agree (S := ↑(insert g (insert b ({x} : Finset X)))) (g := g) (b := b)
        (hU {x}) (repOn_mono ?_ (hU F)) (by simp) (by simp) (hg _) (hb _) (hg _) (hb _) x
        (by simp)
      intro y hy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · simp
      · simp
      · simp [hx]
    have hEU (R : SimpleLottery X) (hR : R.weights.support ⊆ F) :
        ExpectedUtility (fun x => U {x} x) R = ExpectedUtility (U F) R :=
      Finset.sum_congr rfl fun x hx => congrArg (R.weights x * ·) (he x (hR hx)).symm
    have hP : P.weights.support ⊆ F := Finset.subset_union_left
    have hQ : Q.weights.support ⊆ F := Finset.subset_union_right
    rw [hEU P hP, hEU Q hQ]
    refine hU F P Q ?_ ?_
    · intro y hy
      simp [hP hy]
    · intro y hy
      simp [hQ hy]
  · refine ⟨fun _ => 0, fun P Q => ?_⟩
    obtain ⟨u, hu⟩ := h (P.weights.support ∪ Q.weights.support)
    have hP : (↑P.weights.support : Set X) ⊆ ↑(P.weights.support ∪ Q.weights.support) := by simp
    have hQ : (↑Q.weights.support : Set X) ⊆ ↑(P.weights.support ∪ Q.weights.support) := by simp
    have hs (x : X) (hx : x ∈ P.weights.support ∪ Q.weights.support) :
        ↑(PureLottery x).weights.support ⊆
          (↑(P.weights.support ∪ Q.weights.support) : Set X) := by
      intro y hy
      have : y = x := by simpa [PureLottery, Finsupp.single_apply, eq_comm] using hy
      exact this ▸ hx
    have hle (x y : X) (hx : x ∈ P.weights.support ∪ Q.weights.support)
        (hy : y ∈ P.weights.support ∪ Q.weights.support) : u x ≤ u y := by
      by_contra hn
      apply hex
      refine ⟨x, y, ?_, ?_⟩
      · rw [hu _ _ (hs x hx) (hs y hy), expectedUtility_pure, expectedUtility_pure]
        exact (not_le.mp hn).le
      · rw [hu _ _ (hs y hy) (hs x hx), expectedUtility_pure, expectedUtility_pure]
        exact hn
    obtain ⟨z, hz⟩ := P.support_weights_nonempty
    have hz' : z ∈ P.weights.support ∪ Q.weights.support := Finset.mem_union_left _ hz
    have hc (R : SimpleLottery X) (hR : R.weights.support ⊆ P.weights.support ∪ Q.weights.support) :
        ExpectedUtility u R = u z := by
      calc ExpectedUtility u R = ∑ x ∈ R.weights.support, R.weights x * u z :=
            Finset.sum_congr rfl fun x hx => congrArg (R.weights x * ·)
              (le_antisymm (hle x z (hR hx) hz') (hle z x hz' (hR hx)))
        _ = (R.weights.sum fun _ a => a) * u z := by rw [Finsupp.sum, Finset.sum_mul]
        _ = u z := by rw [R.total, one_mul]
    rw [hu P Q hP hQ, hc P Finset.subset_union_left, hc Q Finset.subset_union_right]
    simp [ExpectedUtility]

end Gilboa.LotteriesBets
