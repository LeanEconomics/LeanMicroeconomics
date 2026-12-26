/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularGames.EquilibriumExistence

/-!
# Parameterized supermodular games: Theorem 4.2.2

Topkis, *Supermodularity and Complementarity*, pp. 183-184.

The theorem as printed is false. Its conditions on the payoffs are too weak when the feasible sets
`S^t` differ, for two separate reasons:

* the increasing differences in `(yᵢ, x₋ᵢ)` hold within each game only
  (`theorem_4_2_2_printed_false`);
* the supermodularity in `yᵢ` holds on `Sᵢ^t` only, not on the union of these sets
  (`theorem_4_2_2_printed_false_one_player`, with a single player).

Correct versions, all with greatest and least equilibrium points that increase with `t`:

* `theorem_4_2_2`: for each `t` supermodularity in `yᵢ` on `⋃ₜ Sᵢ^t`, and increasing differences in
  `yᵢ` and the pair `(x₋ᵢ, t)`;
* `theorem_4_2_2_union`: the printed conditions, imposed on the unions of the sets `Sᵢ^t` and
  `S₋ᵢ^t`;
* `theorem_4_2_2_common`: the printed conditions, if `S` does not depend on `t`;
* `theorem_4_2_2_feasible`: conditions at feasible joint strategies only (the weakest);
* `theorem_4_2_2_quasi`: quasisupermodular games with an arbitrary set of players.

The proof in the book applies Theorem 2.5.2, which has one domain for all `t`. Here
`fixedPoint_family` is used, which allows the domain `S^t` to vary.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
  [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] {τ : Type*} [Preorder τ]

omit [DecidableEq ι] [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- From nonempty complete lattices in the weak order to increasing greatest and least elements. -/
theorem parametric_extremes {E : τ → Set (∀ i, X i)}
    (h : (∀ t, (E t).Nonempty ∧ IsCompleteLatticeOn (E t)) ∧
      ∀ ⦃s t⦄, s ≤ t → WeakInducedLE (E s) (E t)) :
    (∀ t, (∃ g, IsGreatest (E t) g) ∧ ∃ l, IsLeast (E t) l) ∧
      (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest (E t) (g t)) → Monotone g) ∧
      ∀ l : τ → ∀ i, X i, (∀ t, IsLeast (E t) (l t)) → Monotone l :=
  ⟨fun t => ⟨(h.1 t).2.exists_isGreatest (h.1 t).1, (h.1 t).2.exists_isLeast (h.1 t).1⟩,
    fun _ hg _ _ hst => (weakInducedLE_extremes (h.2 hst)).1 (hg _) (hg _),
    fun _ hl _ _ hst => (weakInducedLE_extremes (h.2 hst)).2 (hl _) (hl _)⟩

/-- **Theorem 4.2.2** with conditions at feasible joint strategies only. -/
theorem theorem_4_2_2_feasible [Finite ι] {G : τ → Game ι X}
    (hG : ∀ ⦃s t⦄, s ≤ t → (G s).IsCrossSupermodular (G t)) (hne : ∀ t, (G t).S.Nonempty)
    (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x)) :
    (∀ t, (∃ g, IsGreatest {x | (G t).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G t).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) → Monotone g) ∧
    ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l :=
  parametric_extremes (equilibria_family hG hne hc husc)

/-- **Theorem 4.2.2, corrected** (Topkis, p. 183). Let `S^t` be nonempty, compact and increasing in
`t`, and let each payoff function be upper semicontinuous in the own strategy. For each `t` and each
`x₋ᵢ` in `S₋ᵢ^t` let `fᵢ^t(yᵢ, x₋ᵢ)` be supermodular in `yᵢ` on `⋃ₜ Sᵢ^t`, and let `fᵢ^t(yᵢ, x₋ᵢ)`
have increasing differences in `yᵢ` in that union and the pair `(x₋ᵢ, t)` with `x₋ᵢ` in `S₋ᵢ^t`.
Then each game has a greatest and a least equilibrium point and both increase with `t`. -/
theorem theorem_4_2_2 [Finite ι] {G : τ → Game ι X}
    (hS : IncreasingCorrOn (fun t => (G t).S) Set.univ) (hne : ∀ t, (G t).S.Nonempty)
    (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x))
    (hsm : ∀ t i, ∀ x ∈ (G t).others i, SupermodularOn
      (fun y => (G t).f i (Function.update x i y)) (⋃ s, (G s).strategies i))
    (hd : ∀ i, ∀ a ∈ ⋃ s, (G s).strategies i, ∀ b ∈ ⋃ s, (G s).strategies i, a ≤ b →
      ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ (G s).others i, ∀ z ∈ (G t).others i, (∀ j, j ≠ i → x j ≤ z j) →
        (G s).f i (Function.update x i b) - (G s).f i (Function.update x i a) ≤
          (G t).f i (Function.update z i b) - (G t).f i (Function.update z i a)) :
    (∀ t, (∃ g, IsGreatest {x | (G t).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G t).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) → Monotone g) ∧
    ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l :=
  theorem_4_2_2_feasible (fun s t hst => Game.isCrossSupermodular_of
    (U := fun i => ⋃ s, (G s).strategies i) (hS trivial trivial hst)
    (fun i => Set.subset_iUnion (fun s => (G s).strategies i) s)
    (fun i => Set.subset_iUnion (fun s => (G s).strategies i) t) (hsm t)
    fun i a ha b hb hab => hd i a ha b hb hab hst) hne hc husc

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- Under the conditions of `theorem_4_2_2` each game is a supermodular game. -/
theorem claim_4_2_2_supermodular {G : τ → Game ι X}
    (hS : IncreasingCorrOn (fun t => (G t).S) Set.univ)
    (hsm : ∀ t i, ∀ x ∈ (G t).others i, SupermodularOn
      (fun y => (G t).f i (Function.update x i y)) (⋃ s, (G s).strategies i))
    (hd : ∀ i, ∀ a ∈ ⋃ s, (G s).strategies i, ∀ b ∈ ⋃ s, (G s).strategies i, a ≤ b →
      ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ (G s).others i, ∀ z ∈ (G t).others i, (∀ j, j ≠ i → x j ≤ z j) →
        (G s).f i (Function.update x i b) - (G s).f i (Function.update x i a) ≤
          (G t).f i (Function.update z i b) - (G t).f i (Function.update z i a)) (t : τ) :
    (G t).IsSupermodular :=
  have hU := fun i => Set.subset_iUnion (fun s => (G s).strategies i) t
  ⟨hS.isSublattice trivial, fun i x hx _ ha _ hb => hsm t i x hx (hU i ha) (hU i hb),
    fun i a ha b hb hab => hd i a (hU i ha) b (hU i hb) hab le_rfl⟩

/-- **Theorem 4.2.2** with the printed conditions imposed on the unions: for each `t`, `fᵢ^t` is
supermodular in `yᵢ` on `⋃ₜ Sᵢ^t` and has increasing differences in `(yᵢ, x₋ᵢ)` on
`(⋃ₜ Sᵢ^t) × (⋃ₜ S₋ᵢ^t)`, and `fᵢ^t(yᵢ, x₋ᵢ)` has increasing differences in `(yᵢ, t)` on
`(⋃ₜ Sᵢ^t) × T` for each `x₋ᵢ` in `⋃ₜ S₋ᵢ^t`. -/
theorem theorem_4_2_2_union [Finite ι] {G : τ → Game ι X}
    (hS : IncreasingCorrOn (fun t => (G t).S) Set.univ) (hne : ∀ t, (G t).S.Nonempty)
    (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x))
    (hsm : ∀ t i, ∀ x ∈ ⋃ s, (G s).others i, SupermodularOn
      (fun y => (G t).f i (Function.update x i y)) (⋃ s, (G s).strategies i))
    (hd : ∀ t i, ∀ a ∈ ⋃ s, (G s).strategies i, ∀ b ∈ ⋃ s, (G s).strategies i, a ≤ b →
      ∀ x ∈ ⋃ s, (G s).others i, ∀ z ∈ ⋃ s, (G s).others i, (∀ j, j ≠ i → x j ≤ z j) →
        (G t).f i (Function.update x i b) - (G t).f i (Function.update x i a) ≤
          (G t).f i (Function.update z i b) - (G t).f i (Function.update z i a))
    (hdt : ∀ i, ∀ x ∈ ⋃ s, (G s).others i, IncreasingDiffOn
      (fun y t => (G t).f i (Function.update x i y)) ((⋃ s, (G s).strategies i) ×ˢ Set.univ)) :
    (∀ t, (∃ g, IsGreatest {x | (G t).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G t).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) → Monotone g) ∧
    ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l := by
  have hV := fun t i => Set.subset_iUnion (fun s => (G s).others i) t
  refine theorem_4_2_2 hS hne hc husc (fun t i x hx => hsm t i x (hV t i hx)) ?_
  intro i a ha b hb hab s t hst x hx z hz hxz
  have h1 := hd s i a ha b hb hab x (hV s i hx) z (hV t i hz) hxz
  have h2 := hdt i z (hV t i hz) hab hst ⟨ha, trivial⟩ ⟨hb, trivial⟩ ⟨ha, trivial⟩ ⟨hb, trivial⟩
  simp only at h2
  linarith

/-- **Theorem 4.2.2** as printed, for a set `S` of feasible joint strategies that is the same for
all `t` (Topkis, p. 183): each game is supermodular, `S` is nonempty and compact, and
`fᵢ^t(yᵢ, x₋ᵢ)` is upper semicontinuous in `yᵢ` and has increasing differences in `(yᵢ, t)` on
`Sᵢ × T`. -/
theorem theorem_4_2_2_common [Finite ι] {S : Set (∀ i, X i)} {f : τ → ι → (∀ i, X i) → ℝ}
    (hG : ∀ t, (Game.mk S (f t)).IsSupermodular) (hne : S.Nonempty) (hc : IsCompact S)
    (husc : ∀ t i, ∀ x ∈ (Game.mk S (f t)).others i, UpperSemicontinuousOn
      (fun y => f t i (Function.update x i y)) ((Game.mk S (f t)).feasible i x))
    (hdt : ∀ t i, ∀ x ∈ (Game.mk S (f t)).others i, IncreasingDiffOn
      (fun y t => f t i (Function.update x i y))
      ((Game.mk S (f t)).strategies i ×ˢ Set.univ)) :
    (∀ t, (∃ g, IsGreatest {x | (Game.mk S (f t)).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (Game.mk S (f t)).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (Game.mk S (f t)).IsEquilibrium x} (g t)) →
      Monotone g) ∧
    ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (Game.mk S (f t)).IsEquilibrium x} (l t)) →
      Monotone l := by
  refine theorem_4_2_2_feasible (G := fun t => Game.mk S (f t)) (fun s t hst => ?_)
    (fun _ => hne) (fun _ => hc) husc
  refine Game.isCrossSupermodular_of (U := (Game.mk S (f t)).strategies)
    (inducedLE_self_iff.2 (hG t).sublattice) (fun _ => subset_rfl) (fun _ => subset_rfl)
    (hG t).supermodular ?_
  intro i a ha b hb hab x hx z hz hxz
  have h1 := (hG s).increasingDiff i a ha b hb hab x hx z hz hxz
  have h2 := hdt t i z hz hab hst ⟨ha, trivial⟩ ⟨hb, trivial⟩ ⟨ha, trivial⟩ ⟨hb, trivial⟩
  simp only at h1 h2 ⊢
  linarith

/-- **Theorem 4.2.2, corrected**, for quasisupermodular games with an arbitrary set of players,
where each `S^t` is a product (Topkis, p. 184): `fᵢ^t(yᵢ, x₋ᵢ)` is quasisupermodular in `yᵢ` on
`⋃ₜ Sᵢ^t` and has the single crossing property in `yᵢ` and the pair `(x₋ᵢ, t)`. -/
theorem theorem_4_2_2_quasi {G : τ → Game ι X}
    (hS : IncreasingCorrOn (fun t => (G t).S) Set.univ) (hP : ∀ t, (G t).IsProduct)
    (hne : ∀ t, (G t).S.Nonempty) (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x))
    (hsm : ∀ t i, ∀ x ∈ (G t).others i, QuasisupermodularOn
      (fun y => (G t).f i (Function.update x i y)) (⋃ s, (G s).strategies i))
    (hd : ∀ i, ∀ a ∈ ⋃ s, (G s).strategies i, ∀ b ∈ ⋃ s, (G s).strategies i, a ≤ b →
      ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ (G s).others i, ∀ z ∈ (G t).others i, (∀ j, j ≠ i → x j ≤ z j) →
        ((G s).f i (Function.update x i a) ≤ (G s).f i (Function.update x i b) →
          (G t).f i (Function.update z i a) ≤ (G t).f i (Function.update z i b)) ∧
        ((G s).f i (Function.update x i a) < (G s).f i (Function.update x i b) →
          (G t).f i (Function.update z i a) < (G t).f i (Function.update z i b))) :
    (∀ t, (∃ g, IsGreatest {x | (G t).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G t).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) → Monotone g) ∧
    ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l :=
  parametric_extremes (equilibria_family_quasi (fun s t hst =>
    Game.isCrossQuasisupermodular_of (U := fun i => ⋃ s, (G s).strategies i)
    (hS trivial trivial hst) (fun i => Set.subset_iUnion (fun s => (G s).strategies i) s)
    (fun i => Set.subset_iUnion (fun s => (G s).strategies i) t) (hsm t)
    fun i a ha b hb hab => hd i a ha b hb hab hst) hP hne hc husc)

/-- **Theorem 4.2.2, corrected**, in the book's setting: finitely many players, strategies in
`ℝ^{mᵢ}` and a partially ordered set of parameters (Topkis, p. 183). -/
theorem theorem_4_2_2_euclidean {ι τ : Type*} [DecidableEq ι] [Finite ι] [PartialOrder τ]
    {κ : ι → Type*} {G : τ → Game ι fun i => κ i → ℝ}
    (hS : IncreasingCorrOn (fun t => (G t).S) Set.univ) (hne : ∀ t, (G t).S.Nonempty)
    (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x))
    (hsm : ∀ t i, ∀ x ∈ (G t).others i, SupermodularOn
      (fun y => (G t).f i (Function.update x i y)) (⋃ s, (G s).strategies i))
    (hd : ∀ i, ∀ a ∈ ⋃ s, (G s).strategies i, ∀ b ∈ ⋃ s, (G s).strategies i, a ≤ b →
      ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ (G s).others i, ∀ z ∈ (G t).others i, (∀ j, j ≠ i → x j ≤ z j) →
        (G s).f i (Function.update x i b) - (G s).f i (Function.update x i a) ≤
          (G t).f i (Function.update z i b) - (G t).f i (Function.update z i a)) :
    (∀ t, (∃ g, IsGreatest {x | (G t).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G t).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, κ i → ℝ, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) →
      Monotone g) ∧
    ∀ l : τ → ∀ i, κ i → ℝ, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l :=
  theorem_4_2_2 hS hne hc husc hsm hd

/-! ### Counterexamples to the printed statement -/

/-- The games of `theorem_4_2_2_printed_false`: `S^t = {0, 1} × {t}`, `f₁(x) = x₁ (1 - 2 x₂)` and
`f₂ = 0`, for `t = 0, 1`. -/
abbrev printedGame (t : Fin 2) : Game (Fin 2) fun _ => ℝ where
  S := {x | (x 0 = 0 ∨ x 0 = 1) ∧ x 1 = (t : ℝ)}
  f i x := if i = 0 then x 0 * (1 - 2 * x 1) else 0

/-- **Theorem 4.2.2 is false as printed** (Topkis, p. 183). Two players with `m₁ = m₂ = 1` and
`T = {0, 1}`. Each game is supermodular, `S^t` is nonempty, compact and increasing in `t`, the
payoffs are continuous, and they do not depend on `t`, so they have increasing differences in
`(yᵢ, t)` for every `x₋ᵢ`. The unique equilibrium points are `(1, 0)` for `t = 0` and `(0, 1)`
for `t = 1`. -/
theorem theorem_4_2_2_printed_false :
    (∀ t, (printedGame t).IsSupermodular) ∧ (∀ t, (printedGame t).S.Nonempty) ∧
    (∀ t, IsCompact (printedGame t).S) ∧
    IncreasingCorrOn (fun t => (printedGame t).S) Set.univ ∧
    (∀ t i, Continuous ((printedGame t).f i)) ∧
    (∀ i, ∀ x : Fin 2 → ℝ, IncreasingDiffOn
      (fun y t => (printedGame t).f i (Function.update x i y)) Set.univ) ∧
    {x | (printedGame 0).IsEquilibrium x} = {![1, 0]} ∧
    {x | (printedGame 1).IsEquilibrium x} = {![0, 1]} ∧
    ¬ (![1, 0] : Fin 2 → ℝ) ≤ ![0, 1] := by
  have hS : IncreasingCorrOn (fun t => (printedGame t).S) Set.univ := by
    rintro s - t - hst p ⟨h1, h2⟩ q ⟨k1, k2⟩
    have hst' : ((s : ℕ) : ℝ) ≤ ((t : ℕ) : ℝ) := Nat.cast_le.2 hst
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · simpa [h2, k2] using hst'
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · simpa [h2, k2] using hst'
  have hf : ∀ t i, Continuous ((printedGame t).f i) := by
    intro t i
    fin_cases i
    · exact (continuous_apply 0).mul (continuous_const.sub
        (continuous_const.mul (continuous_apply 1)))
    · exact continuous_const
  refine ⟨fun t => ⟨hS.isSublattice trivial, ?_, ?_⟩, fun t => ⟨![0, t], by simp⟩, fun t => ?_,
    hS, hf, fun i x a b s t _ _ _ _ _ _ => by simp, ?_, ?_, fun h => ?_⟩
  · intro i x _ a _ b _
    rcases le_total a b with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · rw [Fin.forall_fin_two]
    refine ⟨fun a _ b _ _ x hx z hz _ => ?_, fun a _ b _ _ x _ z _ _ => by simp⟩
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hz
    have h1 : x 1 = t := by simpa using hu.2
    have h2 : z 1 = t := by simpa using hv.2
    simp [h1, h2]
  · refine (Set.toFinite {![0, (t : ℝ)], ![1, (t : ℝ)]}).isCompact.of_isClosed_subset ?_ ?_
    · exact ((isClosed_eq (continuous_apply 0) continuous_const).union
        (isClosed_eq (continuous_apply 0) continuous_const)).inter
          (isClosed_eq (continuous_apply 1) continuous_const)
    · rintro x ⟨h1 | h1, h2⟩
      · refine Or.inl ?_
        funext i
        fin_cases i
        · exact h1
        · exact h2
      · refine Or.inr ?_
        funext i
        fin_cases i
        · exact h1
        · exact h2
  · ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      have h3 := h 0 1 (by simpa [Game.feasible] using h2)
      have h2' : x 1 = 0 := by simpa using h2
      simp only [↓reduceIte, Function.update_self, h2', ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne] at h3
      funext i
      fin_cases i
      · rcases h1 with h1 | h1
        · norm_num [h1] at h3
        · exact h1
      · exact h2'
    · rintro rfl
      refine ⟨by simp, Fin.forall_fin_two.2 ⟨fun y hy => ?_, fun y _ => by simp⟩⟩
      rcases hy.1 with h | h
      · have h' : y = 0 := by simpa using h
        simp [h']
      · have h' : y = 1 := by simpa using h
        simp [h']
  · ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      have h3 := h 0 0 (by simpa [Game.feasible] using h2)
      have h2' : x 1 = 1 := by simpa using h2
      simp only [↓reduceIte, Function.update_self, h2', ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne] at h3
      funext i
      fin_cases i
      · rcases h1 with h1 | h1
        · exact h1
        · norm_num [h1] at h3
      · exact h2'
    · rintro rfl
      refine ⟨by simp, Fin.forall_fin_two.2 ⟨fun y hy => ?_, fun y _ => by simp⟩⟩
      rcases hy.1 with h | h
      · have h' : y = 0 := by simpa using h
        simp [h']
      · have h' : y = 1 := by simpa using h
        norm_num [h']
  · have := h 0
    norm_num at this

/-- The games of `theorem_4_2_2_printed_false_one_player`: one player with `m₁ = 2`,
`S^t = {0, 1} × {t}` and `f(a, s) = a + s - 2as`, for `t = 0, 1`. -/
abbrev printedGameOne (t : Fin 2) : Game (Fin 1) fun _ => Fin 2 → ℝ where
  S := {x | (x 0 0 = 0 ∨ x 0 0 = 1) ∧ x 0 1 = (t : ℝ)}
  f _ x := x 0 0 + x 0 1 - 2 * x 0 0 * x 0 1

/-- Theorem 4.2.2 as printed is false also for a single player, where the condition of increasing
differences in `(yᵢ, x₋ᵢ)` is empty (Topkis, p. 183): each game is supermodular because `S^t` is a
chain, but `f` is not supermodular on the union of the sets `S^t`. The payoff function does not
depend on `t`, and the maximizer is `(1, 0)` for `t = 0` and `(0, 1)` for `t = 1`. -/
theorem theorem_4_2_2_printed_false_one_player :
    (∀ t, (printedGameOne t).IsSupermodular) ∧ (∀ t, (printedGameOne t).S.Nonempty) ∧
    (∀ t, IsCompact (printedGameOne t).S) ∧
    IncreasingCorrOn (fun t => (printedGameOne t).S) Set.univ ∧
    (∀ t i, Continuous ((printedGameOne t).f i)) ∧
    (∀ i, ∀ x : Fin 1 → Fin 2 → ℝ, IncreasingDiffOn
      (fun y t => (printedGameOne t).f i (Function.update x i y)) Set.univ) ∧
    {x | (printedGameOne 0).IsEquilibrium x} = {![![1, 0]]} ∧
    {x | (printedGameOne 1).IsEquilibrium x} = {![![0, 1]]} ∧
    ¬ (![![1, 0]] : Fin 1 → Fin 2 → ℝ) ≤ ![![0, 1]] := by
  have hS : IncreasingCorrOn (fun t => (printedGameOne t).S) Set.univ := by
    rintro s - t - hst p ⟨h1, h2⟩ q ⟨k1, k2⟩
    have hst' : ((s : ℕ) : ℝ) ≤ ((t : ℕ) : ℝ) := Nat.cast_le.2 hst
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · simpa [h2, k2] using hst'
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · simpa [h2, k2] using hst'
  have c0 : Continuous fun x : Fin 1 → Fin 2 → ℝ => x 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  have c1 : Continuous fun x : Fin 1 → Fin 2 → ℝ => x 0 1 :=
    (continuous_apply 1).comp (continuous_apply 0)
  have hext : ∀ (x : Fin 1 → Fin 2 → ℝ) (a b : ℝ), x 0 0 = a → x 0 1 = b → x = ![![a, b]] := by
    intro x a b ha hb
    funext i j
    obtain rfl := Subsingleton.elim 0 i
    fin_cases j
    · exact ha
    · exact hb
  refine ⟨fun t => ⟨hS.isSublattice trivial, ?_, ?_⟩, fun t => ⟨![![0, t]], by simp⟩, fun t => ?_,
    hS, fun t i => (c0.add c1).sub ((continuous_const.mul c0).mul c1),
    fun i x a b s t _ _ _ _ _ _ => by simp, ?_, ?_, fun h => ?_⟩
  · intro i x _ a ha b hb
    obtain rfl := Subsingleton.elim 0 i
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    simp only [Function.update_self, Pi.sup_apply, Pi.inf_apply, hu.2, hv.2, sup_idem, inf_idem]
    rcases le_total (u 0 0) (v 0 0) with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · intro i a _ b _ _ x _ z _ _
    obtain rfl := Subsingleton.elim 0 i
    simp
  · refine (Set.toFinite {![![0, (t : ℝ)]], ![![1, (t : ℝ)]]}).isCompact.of_isClosed_subset ?_ ?_
    · exact ((isClosed_eq c0 continuous_const).union
        (isClosed_eq c0 continuous_const)).inter (isClosed_eq c1 continuous_const)
    · rintro x ⟨h1 | h1, h2⟩
      · exact Or.inl (hext x _ _ h1 h2)
      · exact Or.inr (hext x _ _ h1 h2)
  · rw [claim_4_2_one_player]
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      have h3 := h ![![1, 0]] (by simp)
      have h2' : x 0 1 = 0 := by simpa using h2
      rcases h1 with h1 | h1
      · norm_num [h1, h2'] at h3
      · exact hext x _ _ h1 h2'
    · rintro rfl
      refine ⟨by simp, fun y hy => ?_⟩
      have h2' : y 0 1 = 0 := by simpa using hy.2
      rcases hy.1 with h | h <;> simp [h, h2']
  · rw [claim_4_2_one_player]
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      have h3 := h ![![0, 1]] (by simp)
      have h2' : x 0 1 = 1 := by simpa using h2
      rcases h1 with h1 | h1
      · exact hext x _ _ h1 h2'
      · norm_num [h1, h2'] at h3
    · rintro rfl
      refine ⟨by simp, fun y hy => ?_⟩
      have h2' : y 0 1 = 1 := by simpa using hy.2
      rcases hy.1 with h | h <;> norm_num [h, h2']
  · have := h 0 0
    norm_num at this

end Topkis.SupermodularGames
