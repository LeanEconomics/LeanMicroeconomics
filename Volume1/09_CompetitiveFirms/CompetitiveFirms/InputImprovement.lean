/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.VaryingOutputCosts

/-!
# Local input improvements and correspondence continuity

Kreps, Chapter 9, p. 228, challenge 1. Nesting identifies lower hemicontinuity
on Y° with arbitrarily nearby inputs capable of strictly greater output in every
coordinate. The improving output can itself be chosen in Y° by interpolation.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- Every relative neighborhood contains an output vector strictly larger in every coordinate. -/
def LocallyHigherOutputs {m : ℕ} (D : Set (Fin m → ℝ)) (y : Fin m → ℝ) : Prop :=
  ∀ U ∈ 𝓝[D] y, ∃ z ∈ U ∩ D, ∀ i, y i < z i

/-- A downward feasible domain admits nearby strict improvements below any dominating point. -/
theorem locallyHigherOutputs_of_dominated {m : ℕ} {D : Set (Fin m → ℝ)}
    (hD : ∀ z ∈ D, ∀ w, 0 ≤ w → w ≤ z → w ∈ D)
    {y : Fin m → ℝ} (hy : 0 ≤ y)
    (hdom : ∃ z ∈ D, ∀ i, y i < z i) : LocallyHigherOutputs D y := by
  obtain ⟨z, hz, hyz⟩ := hdom
  let l := fun t : ℝ => y + t • (z - y)
  have hlmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, l t ∈ D := by
    intro t ht
    apply hD z hz
    · intro i
      dsimp [l]
      exact add_nonneg (hy i) (mul_nonneg ht.1 (sub_nonneg.mpr (hyz i).le))
    · intro i
      dsimp [l]
      nlinarith [hyz i, ht.1, ht.2]
  have hl : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝[D] y) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous l := by dsimp [l]; fun_prop
      have h' : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 (l 0)) :=
        (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [l, zero_smul, add_zero] using h'
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
        with t ht ht1
      exact hlmem t ⟨ht.le, ht1.le⟩
  intro U hU
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hUt, ht1⟩ :=
    (hpos.and ((hl.eventually hU).and
      ((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds))).exists
  refine ⟨l t, ⟨hUt, hlmem t ⟨ht.le, ht1.le⟩⟩, ?_⟩
  intro i
  dsimp [l]
  have htpos : (0 : ℝ) < t := ht
  nlinarith [hyz i]

/-- Nested input requirements are lower hemicontinuous exactly when local improvements exist. -/
theorem nested_input_local_improvement_iff {m n : ℕ}
    {D : Set (Fin m → ℝ)} {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hn : ∀ y ∈ D, ∀ y' ∈ D, y' ≤ y → V y ⊆ V y')
    {y : Fin m → ℝ} (hup : LocallyHigherOutputs D y) :
    LowerHemicontinuousWithinAt V D y ↔
      ∀ x ∈ V y, ∀ U ∈ 𝓝 x, ∃ z ∈ D, ∃ x' ∈ V z ∩ U, ∀ i, y i < z i := by
  constructor
  · intro hl x hx U hU
    obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
    have h := (lowerHemicontinuousWithinAt_iff.mp hl) W hWo ⟨x, hx, hxW⟩
    obtain ⟨z, hz, hyz⟩ := hup {z | (V z ∩ W).Nonempty} h
    obtain ⟨x', hx', hx'W⟩ := hz.1
    exact ⟨z, hz.2, x', ⟨hx', hWU hx'W⟩, hyz⟩
  · intro hi
    apply lowerHemicontinuousWithinAt_iff.mpr
    intro U hU hhit
    obtain ⟨x, hx, hxU⟩ := hhit
    obtain ⟨z, hz, x', hx', hyz⟩ := hi x hx U (hU.mem_nhds hxU)
    have hbelow : ∀ᶠ q in 𝓝 y, q ≤ z := by
      change ∀ᶠ q in 𝓝 y, ∀ i, q i ≤ z i
      rw [eventually_all]
      intro i
      have h := (continuous_apply i).continuousAt.eventually (eventually_lt_nhds (hyz i))
      exact h.mono fun _ hq => hq.le
    filter_upwards [hbelow.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqD
    exact ⟨x', hn z hz q hqD hq hx'.1, hx'.2⟩

/-- The domain Y° of Proposition 9.26: nonnegative outputs strictly dominated by feasible
outputs. -/
def InteriorFeasibleOutputs {m n : ℕ} (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    Set (Fin m → ℝ) := {y | 0 ≤ y ∧ ∃ z, (V z).Nonempty ∧ ∀ i, y i < z i}

/-- The domain Y° has arbitrarily nearby coordinatewise strict output improvements. -/
theorem interiorFeasibleOutputs_locallyHigher {m n : ℕ}
    (V : (Fin m → ℝ) → Set (Fin n → ℝ)) {y : Fin m → ℝ}
    (hy : y ∈ InteriorFeasibleOutputs V) :
    LocallyHigherOutputs (InteriorFeasibleOutputs V) y := by
  apply locallyHigherOutputs_of_dominated
  · intro z hz w hw hwz
    obtain ⟨z', hz', hzz'⟩ := hz.2
    exact ⟨hw, z', hz', fun i => (hwz i).trans_lt (hzz' i)⟩
  · exact hy.1
  · obtain ⟨z, hz, hyz⟩ := hy.2
    let w : Fin m → ℝ := fun i => (y i + z i) / 2
    refine ⟨w, ⟨?_, z, hz, ?_⟩, ?_⟩
    · intro i
      have h := hy.1 i
      change 0 ≤ (y i + z i) / 2
      change 0 ≤ y i at h
      linarith [hyz i]
    · intro i
      dsimp [w]
      linarith [hyz i]
    · intro i
      dsimp [w]
      linarith [hyz i]

/-- Challenge 1, p. 228, with the improving output chosen inside Y°. -/
theorem input_challenge_1 {m n : ℕ}
    {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hn : ∀ y y', 0 ≤ y' → y' ≤ y → V y ⊆ V y')
    {y : Fin m → ℝ} (hy : y ∈ InteriorFeasibleOutputs V) :
    LowerHemicontinuousWithinAt V (InteriorFeasibleOutputs V) y ↔
      ∀ x ∈ V y, ∀ U ∈ 𝓝 x, ∃ z ∈ InteriorFeasibleOutputs V,
        ∃ x' ∈ V z ∩ U, ∀ i, y i < z i :=
  nested_input_local_improvement_iff (fun z _ w hw hle => hn z w hw.1 hle)
    (interiorFeasibleOutputs_locallyHigher V hy)

/-- Challenge 1, p. 228: nesting makes lower hemicontinuity equivalent to local strict output
improvement. -/
theorem input_challenge_1_literal {m n : ℕ}
    {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hn : ∀ y y', 0 ≤ y' → y' ≤ y → V y ⊆ V y')
    {y : Fin m → ℝ} (hy : y ∈ InteriorFeasibleOutputs V) :
    LowerHemicontinuousWithinAt V (InteriorFeasibleOutputs V) y ↔
      ∀ x ∈ V y, ∀ U ∈ 𝓝 x, ∃ z, ∃ x' ∈ V z ∩ U, ∀ i, y i < z i := by
  rw [input_challenge_1 hn hy]
  constructor
  · intro h x hx U hU
    obtain ⟨z, _, x', hx', hlt⟩ := h x hx U hU
    exact ⟨z, x', hx', hlt⟩
  · intro h x hx U hU
    obtain ⟨z, x', hx', hlt⟩ := h x hx U hU
    let w : Fin m → ℝ := fun i => (y i + z i) / 2
    have hw : 0 ≤ w := by
      intro i
      have h := hy.1 i
      change 0 ≤ y i at h
      change 0 ≤ (y i + z i) / 2
      linarith [hlt i]
    have hwz : ∀ i, w i < z i := fun i => by dsimp [w]; linarith [hlt i]
    have hyw : ∀ i, y i < w i := fun i => by dsimp [w]; linarith [hlt i]
    refine ⟨w, ⟨hw, z, ⟨x', hx'.1⟩, hwz⟩, x', ?_, hyw⟩
    exact ⟨hn z w hw (fun i => (hwz i).le) hx'.1, hx'.2⟩

/-- Lower hemicontinuity is exactly Definition A4.2b in first-countable spaces.
The converse uses the eventual-membership version of the Mathlib sequence criterion. -/
theorem lowerHemicontinuous_iff_sequentialLower {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [FirstCountableTopology P]
    [FirstCountableTopology X] (V : P → Set X) :
    LowerHemicontinuous V ↔ Consumer.SequentialLower V := by
  constructor
  · intro h p p0 hp x hx
    exact LowerHemicontinuousAt.exists_seq_tendsto (h p0) hp hx
  · intro h p0
    apply lowerHemicontinuousAt_iff.mpr
    intro U hU hhit
    obtain ⟨x, hx, hxU⟩ := hhit
    by_contra hn
    obtain ⟨p, hp, hpU⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
    obtain ⟨xs, hxs, hlim⟩ := h p p0 hp x hx
    obtain ⟨j, hj, hjU⟩ := (hxs.and (hlim.eventually (hU.mem_nhds hxU))).exists
    exact hpU j ⟨xs j, hj, hjU⟩

/-- Restricting to the output domain converts relative lower hemicontinuity to an ordinary one. -/
theorem lowerHemicontinuousWithinAt_iff_subtype {m n : ℕ}
    (V : (Fin m → ℝ) → Set (Fin n → ℝ)) {D : Set (Fin m → ℝ)} {y : Fin m → ℝ}
    (hy : y ∈ D) : LowerHemicontinuousWithinAt V D y ↔
      LowerHemicontinuousAt (fun z : D => V z.val) ⟨y, hy⟩ := by
  simp only [lowerHemicontinuousWithinAt_iff, lowerHemicontinuousAt_iff,
    nhdsWithin_eq_map_subtype_coe hy, eventually_map]

/-- Challenge 1, p. 228, in the exact sequential convention of Definition A4.2b on Y°. -/
theorem input_challenge_1_book {m n : ℕ}
    {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hn : ∀ y y', 0 ≤ y' → y' ≤ y → V y ⊆ V y') :
    Consumer.SequentialLower (fun y : InteriorFeasibleOutputs V => V y.val) ↔
      ∀ y ∈ InteriorFeasibleOutputs V, ∀ x ∈ V y, ∀ U ∈ 𝓝 x,
        ∃ z, ∃ x' ∈ V z ∩ U, ∀ i, y i < z i := by
  rw [← lowerHemicontinuous_iff_sequentialLower]
  constructor
  · intro h y hy
    exact (input_challenge_1_literal hn hy).mp
      ((lowerHemicontinuousWithinAt_iff_subtype V hy).mpr (h ⟨y, hy⟩))
  · intro h y
    exact (lowerHemicontinuousWithinAt_iff_subtype V y.property).mp
      ((input_challenge_1_literal hn y.property).mpr (h y y.property))

end Kreps.CompetitiveFirms
