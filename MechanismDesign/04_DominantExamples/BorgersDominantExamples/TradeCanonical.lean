/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.TradeUniform
import BorgersDominantExamples.TradeDominant

/-!
# Canonical mechanisms for bilateral trade

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.4.3 (pp. 91-92).

* `IsCanonicalTrade` (Definition 4.5); `canonicalTrade` is the canonical mechanism for given
  functions `ψ_S`, `ψ_B`: the maximum and the minimum of the definition exist
  (`canonicalTrade_spec`) and determine the mechanism (`claim_4_4_canonical_unique`).
* `proposition_4_11`: a canonical mechanism is dominant strategy incentive-compatible and ex post
  individually rational, the highest type of the seller has the utility `hi_S`, the lowest type of
  the buyer the utility zero.
* Canonical mechanisms among those of Chapter 3 (p. 91): the pivot mechanism
  (`claim_4_4_canonical_pivot`, `tradePivot_transfers`), a second-best mechanism
  (`claim_4_4_canonical_second_best`) and a profit-maximising
  mechanism (`claim_4_4_canonical_profit`), for continuous densities.
* `gapTrade s`: with types in `[0, 1]`, trade iff `θ_B - θ_S ≥ s`. For uniform types it is a second
  best if `s = 1/4` and maximises profit if `s = 1/2` (`claim_4_4_gapTrade_uniform`).
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter
open Borgers.BayesianExamples (TradeMechanism prior IsProfile discountedTrade virtualGain
  profitTrade Assumption33 uniformTrade tradePivot efficientTrade)
open MWG.MechanismDesign (TypeDensity)

variable {lo hi : Fin 2 → ℝ} {M : TradeMechanism}

/-! ### Definition 4.5 -/

/-- The formulas of Definition 4.5 (Börgers, p. 92) for the functions `ψ 0 = ψ_S`, `ψ 1 = ψ_B`. -/
structure HasCanonicalForm (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) (M : TradeMechanism) : Prop where
  trade : ∀ θ, IsTypeProfile lo hi θ → ψ 0 (θ 0) ≤ ψ 1 (θ 1) → M.q θ = 1 ∧
    IsGreatest {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ ψ 0 x ≤ ψ 1 (θ 1)} (M.tS θ) ∧
    IsLeast {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ ψ 0 (θ 0) ≤ ψ 1 x} (M.tB θ)
  no_trade : ∀ θ, IsTypeProfile lo hi θ → ψ 1 (θ 1) < ψ 0 (θ 0) →
    M.q θ = 0 ∧ M.tS θ = 0 ∧ M.tB θ = 0

/-- The conditions of Definition 4.5 on the functions `ψ_S`, `ψ_B`: they are strictly increasing and
continuous on the type intervals. -/
def IsCanonicalPair (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) : Prop :=
  ∀ i, StrictMonoOn (ψ i) (Set.Icc (lo i) (hi i)) ∧ ContinuousOn (ψ i) (Set.Icc (lo i) (hi i))

/-- **Definition 4.5** (Börgers, p. 92). The mechanism is canonical: for strictly increasing and
continuous functions `ψ_S`, `ψ_B` there is trade iff `ψ_B(θ_B) ≥ ψ_S(θ_S)`; if there is trade, the
seller receives the highest of her types, and the buyer pays the lowest of his types, at which there
would still be trade; without trade there are no transfers. -/
def IsCanonicalTrade (lo hi : Fin 2 → ℝ) (M : TradeMechanism) : Prop :=
  ∃ ψ, IsCanonicalPair lo hi ψ ∧ HasCanonicalForm lo hi ψ M

/-- A canonical mechanism is determined by the functions `ψ_S`, `ψ_B`. -/
theorem claim_4_4_canonical_unique {ψ : Fin 2 → ℝ → ℝ} {M' : TradeMechanism}
    (h : HasCanonicalForm lo hi ψ M) (h' : HasCanonicalForm lo hi ψ M') {θ : Fin 2 → ℝ}
    (hθ : IsTypeProfile lo hi θ) : M.q θ = M'.q θ ∧ M.tS θ = M'.tS θ ∧ M.tB θ = M'.tB θ := by
  rcases le_or_gt (ψ 0 (θ 0)) (ψ 1 (θ 1)) with h1 | h1
  · obtain ⟨a1, a2, a3⟩ := h.trade θ hθ h1
    obtain ⟨b1, b2, b3⟩ := h'.trade θ hθ h1
    exact ⟨a1.trans b1.symm, a2.unique b2, a3.unique b3⟩
  · obtain ⟨a1, a2, a3⟩ := h.no_trade θ hθ h1
    obtain ⟨b1, b2, b3⟩ := h'.no_trade θ hθ h1
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩

/-- A real number is moved to the nearest type of agent `i`. -/
noncomputable def nearType (lo hi : Fin 2 → ℝ) (i : Fin 2) (x : ℝ) : ℝ := max (lo i) (min (hi i) x)

theorem nearType_of_mem {i : Fin 2} {x : ℝ} (h : x ∈ Set.Icc (lo i) (hi i)) :
    nearType lo hi i x = x := by
  rw [nearType, min_eq_right h.2, max_eq_right h.1]

theorem nearType_mem (hl : ∀ i, lo i ≤ hi i) (i : Fin 2) (x : ℝ) :
    nearType lo hi i x ∈ Set.Icc (lo i) (hi i) :=
  ⟨le_max_left _ _, max_le (hl i) (min_le_left _ _)⟩

theorem nearType_mono (lo hi : Fin 2 → ℝ) (i : Fin 2) : Monotone (nearType lo hi i) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

/-- The price for the seller in a canonical mechanism if the buyer has type `y`. The lowest type is
included for the case that there is no trade. -/
noncomputable def canonicalReceipt (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ (x = lo 0 ∨ ψ 0 x ≤ ψ 1 (nearType lo hi 1 y))}

/-- The price for the buyer in a canonical mechanism if the seller has type `y`. The highest type is
included for the case that there is no trade. -/
noncomputable def canonicalPayment (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ (x = hi 1 ∨ ψ 0 (nearType lo hi 0 y) ≤ ψ 1 x)}

/-- The pairs of types that trade in the canonical mechanism. -/
def canonicalTradeSet (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  {θ | ψ 0 (nearType lo hi 0 (θ 0)) ≤ ψ 1 (nearType lo hi 1 (θ 1))}

/-- The canonical mechanism for the functions `ψ_S`, `ψ_B`, defined for all pairs of reports. -/
noncomputable def canonicalTrade (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) : TradeMechanism where
  q := (canonicalTradeSet lo hi ψ).indicator 1
  tS := (canonicalTradeSet lo hi ψ).indicator fun θ => canonicalReceipt lo hi ψ (θ 1)
  tB := (canonicalTradeSet lo hi ψ).indicator fun θ => canonicalPayment lo hi ψ (θ 0)

theorem canonicalTradeSet_iff {ψ : Fin 2 → ℝ → ℝ} {θ : Fin 2 → ℝ} (hθ : IsTypeProfile lo hi θ) :
    θ ∈ canonicalTradeSet lo hi ψ ↔ ψ 0 (θ 0) ≤ ψ 1 (θ 1) := by
  rw [canonicalTradeSet, Set.mem_ofPred_eq, nearType_of_mem (hθ 0), nearType_of_mem (hθ 1)]

theorem canonicalTrade_of_mem {ψ : Fin 2 → ℝ → ℝ} {θ : Fin 2 → ℝ}
    (h : θ ∈ canonicalTradeSet lo hi ψ) : (canonicalTrade lo hi ψ).q θ = 1 ∧
      (canonicalTrade lo hi ψ).tS θ = canonicalReceipt lo hi ψ (θ 1) ∧
      (canonicalTrade lo hi ψ).tB θ = canonicalPayment lo hi ψ (θ 0) :=
  ⟨Set.indicator_of_mem h _,
    Set.indicator_of_mem h fun θ : Fin 2 → ℝ => canonicalReceipt lo hi ψ (θ 1),
    Set.indicator_of_mem h fun θ : Fin 2 → ℝ => canonicalPayment lo hi ψ (θ 0)⟩

theorem canonicalTrade_of_notMem {ψ : Fin 2 → ℝ → ℝ} {θ : Fin 2 → ℝ}
    (h : θ ∉ canonicalTradeSet lo hi ψ) : (canonicalTrade lo hi ψ).q θ = 0 ∧
      (canonicalTrade lo hi ψ).tS θ = 0 ∧ (canonicalTrade lo hi ψ).tB θ = 0 :=
  ⟨Set.indicator_of_notMem h _,
    Set.indicator_of_notMem h fun θ : Fin 2 → ℝ => canonicalReceipt lo hi ψ (θ 1),
    Set.indicator_of_notMem h fun θ : Fin 2 → ℝ => canonicalPayment lo hi ψ (θ 0)⟩

/-- The maximum and the minimum in Definition 4.5 exist, because the functions are continuous. So
there is a canonical mechanism for every pair of functions. -/
theorem canonicalTrade_spec {ψ : Fin 2 → ℝ → ℝ}
    (hψ : ∀ i, ContinuousOn (ψ i) (Set.Icc (lo i) (hi i))) :
    HasCanonicalForm lo hi ψ (canonicalTrade lo hi ψ) := by
  refine ⟨fun θ hθ h => ?_, fun θ hθ h => ?_⟩
  · have hmem := (canonicalTradeSet_iff hθ).2 h
    refine ⟨Set.indicator_of_mem hmem _, ?_, ?_⟩
    · have e : {x | x ∈ Set.Icc (lo 0) (hi 0) ∧
          (x = lo 0 ∨ ψ 0 x ≤ ψ 1 (nearType lo hi 1 (θ 1)))} =
          {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ (x = lo 0 ∨ ψ 0 x ≤ ψ 1 (θ 1))} := by
        rw [nearType_of_mem (hθ 1)]
      have hc : IsCompact {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ ψ 0 x ≤ ψ 1 (θ 1)} :=
        isCompact_Icc.of_isClosed_subset
          ((hψ 0).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun x hx => hx.1
      have hg := hc.isGreatest_sSup ⟨θ 0, hθ 0, h⟩
      have hg' : IsGreatest {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ (x = lo 0 ∨ ψ 0 x ≤ ψ 1 (θ 1))}
          (sSup {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ ψ 0 x ≤ ψ 1 (θ 1)}) := by
        refine ⟨⟨hg.1.1, Or.inr hg.1.2⟩, ?_⟩
        rintro x ⟨hx, hx' | hx'⟩
        · rw [hx']; exact hg.1.1.1
        · exact hg.2 ⟨hx, hx'⟩
      have : (canonicalTrade lo hi ψ).tS θ =
          sSup {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ ψ 0 x ≤ ψ 1 (θ 1)} := by
        rw [(canonicalTrade_of_mem hmem).2.1, canonicalReceipt, e, hg'.csSup_eq]
      rw [this]
      exact hg
    · have e : {x | x ∈ Set.Icc (lo 1) (hi 1) ∧
          (x = hi 1 ∨ ψ 0 (nearType lo hi 0 (θ 0)) ≤ ψ 1 x)} =
          {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ (x = hi 1 ∨ ψ 0 (θ 0) ≤ ψ 1 x)} := by
        rw [nearType_of_mem (hθ 0)]
      have hc : IsCompact {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ ψ 0 (θ 0) ≤ ψ 1 x} :=
        isCompact_Icc.of_isClosed_subset
          ((hψ 1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) fun x hx => hx.1
      have hg := hc.isLeast_sInf ⟨θ 1, hθ 1, h⟩
      have hg' : IsLeast {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ (x = hi 1 ∨ ψ 0 (θ 0) ≤ ψ 1 x)}
          (sInf {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ ψ 0 (θ 0) ≤ ψ 1 x}) := by
        refine ⟨⟨hg.1.1, Or.inr hg.1.2⟩, ?_⟩
        rintro x ⟨hx, hx' | hx'⟩
        · rw [hx']; exact hg.1.1.2
        · exact hg.2 ⟨hx, hx'⟩
      have : (canonicalTrade lo hi ψ).tB θ =
          sInf {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ ψ 0 (θ 0) ≤ ψ 1 x} := by
        rw [(canonicalTrade_of_mem hmem).2.2, canonicalPayment, e, hg'.csInf_eq]
      rw [this]
      exact hg
  · have hmem : θ ∉ canonicalTradeSet lo hi ψ := by
      rw [canonicalTradeSet_iff hθ]; exact h.not_ge
    exact canonicalTrade_of_notMem hmem

theorem canonicalTrade_isCanonical {ψ : Fin 2 → ℝ → ℝ} (hψ : IsCanonicalPair lo hi ψ) :
    IsCanonicalTrade lo hi (canonicalTrade lo hi ψ) :=
  ⟨ψ, hψ, canonicalTrade_spec fun i => (hψ i).2⟩

theorem HasCanonicalForm.isDeterministic {ψ : Fin 2 → ℝ → ℝ} (h : HasCanonicalForm lo hi ψ M) :
    IsDeterministicTrade lo hi M := fun θ hθ => by
  rcases le_or_gt (ψ 0 (θ 0)) (ψ 1 (θ 1)) with h1 | h1
  · exact Or.inr (h.trade θ hθ h1).1
  · exact Or.inl (h.no_trade θ hθ h1).1

/-! ### Proposition 4.11 -/

/-- **Proposition 4.11** (Börgers, p. 92; stated there without proof). Every canonical mechanism is
dominant strategy incentive-compatible and ex post individually rational. Moreover
`u_S(hi_S, θ_B) = hi_S` for every type `θ_B` of the buyer and `u_B(θ_S, lo_B) = 0` for every type
`θ_S` of the seller. -/
theorem proposition_4_11 (hl : ∀ i, lo i ≤ hi i) (h : IsCanonicalTrade lo hi M) :
    IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect ∧
      (∀ b ∈ Set.Icc (lo 1) (hi 1),
        M.tS ![hi 0, b] + (1 - M.q ![hi 0, b]) * hi 0 = hi 0) ∧
      ∀ s ∈ Set.Icc (lo 0) (hi 0), lo 1 * M.q ![s, lo 1] - M.tB ![s, lo 1] = 0 := by
  obtain ⟨ψ, hψ, h⟩ := h
  have h1 : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), ψ 0 s ≤ ψ 1 b →
      M.q ![s, b] = 1 ∧
      IsGreatest {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ ψ 0 x ≤ ψ 1 b} (M.tS ![s, b]) ∧
      IsLeast {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ ψ 0 s ≤ ψ 1 x} (M.tB ![s, b]) :=
    fun s hs b hb => h.trade ![s, b] (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
  have h2 : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), ψ 1 b < ψ 0 s →
      M.q ![s, b] = 0 ∧ M.tS ![s, b] = 0 ∧ M.tB ![s, b] = 0 :=
    fun s hs b hb => h.no_trade ![s, b] (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
  have hir : IsExPostIR lo hi M.toDirect := by
    refine isExPostIR_trade_iff.2 fun s hs b hb => ?_
    rcases le_or_gt (ψ 0 s) (ψ 1 b) with h' | h'
    · obtain ⟨a1, a2, a3⟩ := h1 s hs b hb h'
      rw [a1, mul_one, mul_one]
      exact ⟨a2.2 ⟨hs, h'⟩, a3.2 ⟨hb, h'⟩⟩
    · obtain ⟨a1, a2, a3⟩ := h2 s hs b hb h'
      simp [a1, a2, a3]
  refine ⟨isDSIC_trade_iff.2 ⟨fun b hb x hx z hz => ?_, fun s hs x hx z hz => ?_⟩, hir,
    fun b hb => ?_, fun s hs => ?_⟩
  · have hx0 := (isExPostIR_trade_iff.1 hir x hx b hb).1
    rcases le_or_gt (ψ 0 z) (ψ 1 b) with hz' | hz'
    · obtain ⟨a1, a2, -⟩ := h1 z hz b hb hz'
      rw [a1]
      rcases le_or_gt (ψ 0 x) (ψ 1 b) with hx' | hx'
      · obtain ⟨b1, b2, -⟩ := h1 x hx b hb hx'
        rw [b1, a2.unique b2]
      · have : M.tS ![z, b] < x := by
          by_contra hcon
          have := (hψ 0).1.monotoneOn hx a2.1.1 (not_lt.1 hcon)
          linarith [a2.1.2]
        linarith
    · obtain ⟨a1, a2, -⟩ := h2 z hz b hb hz'
      rw [a1, a2]
      linarith
  · have hx0 := (isExPostIR_trade_iff.1 hir s hs x hx).2
    rcases le_or_gt (ψ 0 s) (ψ 1 z) with hz' | hz'
    · obtain ⟨a1, -, a2⟩ := h1 s hs z hz hz'
      rw [a1]
      rcases le_or_gt (ψ 0 s) (ψ 1 x) with hx' | hx'
      · obtain ⟨b1, -, b2⟩ := h1 s hs x hx hx'
        rw [b1, a2.unique b2]
      · have : x < M.tB ![s, z] := by
          by_contra hcon
          have := (hψ 1).1.monotoneOn a2.1.1 hx (not_lt.1 hcon)
          linarith [a2.1.2]
        linarith
    · obtain ⟨a1, -, a2⟩ := h2 s hs z hz hz'
      rw [a1, a2]
      linarith
  · have hi0 : hi 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨hl 0, le_rfl⟩
    rcases le_or_gt (ψ 0 (hi 0)) (ψ 1 b) with h' | h'
    · obtain ⟨a1, a2, -⟩ := h1 _ hi0 b hb h'
      have : M.tS ![hi 0, b] = hi 0 := le_antisymm a2.1.1.2 (a2.2 ⟨hi0, h'⟩)
      rw [a1, this]; ring
    · obtain ⟨a1, a2, -⟩ := h2 _ hi0 b hb h'
      rw [a1, a2]; ring
  · have lo1 : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hl 1⟩
    rcases le_or_gt (ψ 0 s) (ψ 1 (lo 1)) with h' | h'
    · obtain ⟨a1, -, a2⟩ := h1 s hs _ lo1 h'
      have : M.tB ![s, lo 1] = lo 1 := le_antisymm (a2.2 ⟨lo1, h'⟩) a2.1.1.1
      rw [a1, this]; ring
    · obtain ⟨a1, -, a2⟩ := h2 s hs _ lo1 h'
      rw [a1, a2]; ring

/-! ### Canonical mechanisms of Chapter 3 -/

/-- The canonical mechanism is measurable and bounded, so that all expectations exist. -/
theorem canonicalTrade_isAdmissible (D : Fin 2 → TypeDensity) {ψ : Fin 2 → ℝ → ℝ}
    (hψ : ∀ i, MonotoneOn (ψ i) (Set.Icc (D i).lo (D i).hi)) :
    (canonicalTrade (fun i => (D i).lo) (fun i => (D i).hi) ψ).IsAdmissible D := by
  set lo : Fin 2 → ℝ := fun i => (D i).lo with hlo
  set hi : Fin 2 → ℝ := fun i => (D i).hi with hhi
  have hl : ∀ i, lo i ≤ hi i := fun i => (D i).lo_lt_hi.le
  have hm : ∀ i, Monotone fun x => ψ i (nearType lo hi i x) := fun i x y h =>
    hψ i (nearType_mem hl i x) (nearType_mem hl i y) (nearType_mono lo hi i h)
  have hS : MeasurableSet (canonicalTradeSet lo hi ψ) :=
    measurableSet_le ((hm 0).measurable.comp (measurable_pi_apply 0))
      ((hm 1).measurable.comp (measurable_pi_apply 1))
  have r1 : ∀ y, canonicalReceipt lo hi ψ y ∈ Set.Icc (lo 0) (hi 0) := fun y =>
    ⟨le_csSup ⟨hi 0, fun x hx => hx.1.2⟩ ⟨⟨le_rfl, hl 0⟩, Or.inl rfl⟩,
      csSup_le ⟨lo 0, ⟨le_rfl, hl 0⟩, Or.inl rfl⟩ fun x hx => hx.1.2⟩
  have r2 : ∀ y, canonicalPayment lo hi ψ y ∈ Set.Icc (lo 1) (hi 1) := fun y =>
    ⟨le_csInf ⟨hi 1, ⟨hl 1, le_rfl⟩, Or.inl rfl⟩ fun x hx => hx.1.1,
      csInf_le ⟨lo 1, fun x hx => hx.1.1⟩ ⟨⟨hl 1, le_rfl⟩, Or.inl rfl⟩⟩
  have m1 : Monotone (canonicalReceipt lo hi ψ) := fun y y' h =>
    csSup_le_csSup ⟨hi 0, fun x hx => hx.1.2⟩ ⟨lo 0, ⟨le_rfl, hl 0⟩, Or.inl rfl⟩
      fun x hx => ⟨hx.1, hx.2.imp id fun h' => h'.trans (hm 1 h)⟩
  have m2 : Monotone (canonicalPayment lo hi ψ) := fun y y' h =>
    csInf_le_csInf ⟨lo 1, fun x hx => hx.1.1⟩ ⟨hi 1, ⟨hl 1, le_rfl⟩, Or.inl rfl⟩
      fun x hx => ⟨hx.1, hx.2.imp id fun h' => (hm 0 h).trans h'⟩
  refine TradeMechanism.isAdmissible_of_bdd (BayesianExamples.isTradeRule_indicator hS).1
    ((m1.measurable.comp (measurable_pi_apply 1)).indicator hS)
    ((m2.measurable.comp (measurable_pi_apply 0)).indicator hS)
    (B := (|lo 0| + |hi 0|) + (|lo 1| + |hi 1|)) fun θ _ => ?_
  have h0 := MWG.MechanismDesign.re_abs_le_of_mem (r1 (θ 1))
  have h1 := MWG.MechanismDesign.re_abs_le_of_mem (r2 (θ 0))
  have p0 := abs_nonneg (canonicalReceipt lo hi ψ (θ 1))
  have p1 := abs_nonneg (canonicalPayment lo hi ψ (θ 0))
  by_cases h : θ ∈ canonicalTradeSet lo hi ψ
  · rw [(canonicalTrade_of_mem h).2.1, (canonicalTrade_of_mem h).2.2]
    exact ⟨by linarith, by linarith⟩
  · rw [(canonicalTrade_of_notMem h).2.1, (canonicalTrade_of_notMem h).2.2, abs_zero]
    exact ⟨by linarith, by linarith⟩

/-- A canonical mechanism has the payment formulas (iii) of Propositions 3.13 and 3.14. -/
theorem IsCanonicalTrade.bayesian {D : Fin 2 → TypeDensity} (hM : M.IsAdmissible D)
    (h : IsCanonicalTrade (fun i => (D i).lo) (fun i => (D i).hi) M) :
    M.IsIC D ∧ M.IsIR D ∧ M.HasTightPayments D := by
  obtain ⟨h1, h2, h3, h4⟩ := proposition_4_11 (fun i => (D i).lo_lt_hi.le) h
  obtain ⟨h5, h6⟩ := claim_4_4_bayesian D hM h1 h2
  have := BayesianExamples.isProbabilityMeasure_prior D
  refine ⟨h5, h6, (TradeMechanism.hasTightPayments_iff h5).2 ⟨?_, ?_⟩⟩
  · have e := (TradeMechanism.seller_utility hM (D 0).hi (BayesianExamples.hi_mem (D 0))).2
    rw [integral_congr_ae (g := fun _ => (D 0).hi)
      ((BayesianExamples.ae_isProfile D).mono fun y hy => by
        have := h3 _ (hy 1)
        simp only at this ⊢
        linarith)] at e
    rw [TradeMechanism.US]
    simp only [integral_const, probReal_univ, one_smul] at e
    linarith
  · have e := (TradeMechanism.buyer_utility hM (D 1).lo (BayesianExamples.lo_mem (D 1))).2
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))
      ((BayesianExamples.ae_isProfile D).mono fun y hy => h4 _ (hy 0)), integral_zero] at e
    rw [TradeMechanism.UB]
    linarith

/-- The transfers of the pivot mechanism of Definition 3.10 if there is trade: the seller receives
`min {hi_S, θ_B}` and the buyer pays `max {lo_B, θ_S}`. -/
theorem tradePivot_transfers (D : Fin 2 → TypeDensity) {θ : Fin 2 → ℝ} (h : θ 0 ≤ θ 1) :
    (tradePivot D).tS θ = min (D 0).hi (θ 1) ∧ (tradePivot D).tB θ = max (D 1).lo (θ 0) := by
  constructor
  · simp only [tradePivot, BayesianExamples.efficientTrade_of_le h]
    rcases le_or_gt (D 0).hi (θ 1) with h' | h'
    · rw [BayesianExamples.efficientTrade_of_le (by simpa using h'), min_eq_left h']; ring
    · rw [BayesianExamples.efficientTrade_of_lt (by simpa using h'), min_eq_right h'.le]; ring
  · simp only [tradePivot, BayesianExamples.efficientTrade_of_le h]
    rcases le_or_gt (θ 0) (D 1).lo with h' | h'
    · rw [BayesianExamples.efficientTrade_of_le (by simpa using h'), max_eq_left h']; ring
    · rw [BayesianExamples.efficientTrade_of_lt (by simpa using h'), max_eq_right h'.le]; ring

/-- Börgers, p. 91: the pivot mechanism of Definition 3.10 is canonical, with
`ψ_S(x) = ψ_B(x) = x`. -/
theorem claim_4_4_canonical_pivot (D : Fin 2 → TypeDensity) :
    IsCanonicalTrade (fun i => (D i).lo) (fun i => (D i).hi) (tradePivot D) := by
  refine ⟨fun _ x => x, fun i => ⟨strictMono_id.strictMonoOn _, continuousOn_id⟩, ⟨?_, ?_⟩⟩
  · intro θ hθ h
    replace h : θ 0 ≤ θ 1 := h
    have h0 : (D 0).lo ≤ θ 0 ∧ θ 0 ≤ (D 0).hi := hθ 0
    have h1 : (D 1).lo ≤ θ 1 ∧ θ 1 ≤ (D 1).hi := hθ 1
    rw [(tradePivot_transfers D h).1, (tradePivot_transfers D h).2]
    exact ⟨BayesianExamples.efficientTrade_of_le h,
      ⟨⟨⟨le_min (D 0).lo_lt_hi.le (h0.1.trans h), min_le_left _ _⟩, min_le_right _ _⟩,
        fun x hx => le_min hx.1.2 hx.2⟩,
      ⟨⟨⟨le_max_left _ _, max_le (D 1).lo_lt_hi.le (h.trans h1.2)⟩, le_max_right _ _⟩,
        fun x hx => max_le hx.1.1 hx.2⟩⟩
  · intro θ hθ h
    have h2 := (BayesianExamples.lemma_3_11_cases D θ hθ).1
      (BayesianExamples.efficientTrade_of_lt h)
    exact ⟨BayesianExamples.efficientTrade_of_lt h, h2.2, h2.1⟩

/-- The functions of the second-best rule (3.70), Section 3.4.3: `ψ_S(x) = x + m F_S(x) / f_S(x)`,
`ψ_B(x) = x - m (1 - F_B(x)) / f_B(x)`. For `m = 1` they are those of the profit-maximising rule. -/
noncomputable def discountedPair (D : Fin 2 → TypeDensity) (m : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun x => x + m * ((D 0).cdf x / (D 0).dens x),
    fun x => x - m * ((1 - (D 1).cdf x) / (D 1).dens x)]

theorem discountedPair_continuousOn {D : Fin 2 → TypeDensity}
    (hc : ∀ i, ContinuousOn (D i).dens (Set.Icc (D i).lo (D i).hi)) (m : ℝ) (i : Fin 2) :
    ContinuousOn (discountedPair D m i) (Set.Icc (D i).lo (D i).hi) := by
  have h1 : ∀ i, ContinuousOn (D i).cdf (Set.Icc (D i).lo (D i).hi) := fun i =>
    (D i).continuous_cdf.continuousOn
  have h2 : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, (D i).dens x ≠ 0 := fun i x hx =>
    ((D i).dens_pos x hx).ne'
  fin_cases i
  · exact continuousOn_id.add (((h1 0).div (hc 0) (h2 0)).const_smul m)
  · exact continuousOn_id.sub (((continuousOn_const.sub (h1 1)).div (hc 1) (h2 1)).const_smul m)

theorem discountedPair_isCanonicalPair {D : Fin 2 → TypeDensity} (hD : Assumption33 D)
    (hc : ∀ i, ContinuousOn (D i).dens (Set.Icc (D i).lo (D i).hi)) {m : ℝ} (h0 : 0 ≤ m)
    (h1 : m < 1) :
    IsCanonicalPair (fun i => (D i).lo) (fun i => (D i).hi) (discountedPair D m) := by
  refine fun i => ⟨?_, discountedPair_continuousOn hc m i⟩
  fin_cases i
  · intro x hx y hy hxy
    have h2 := mul_le_mul_of_nonneg_left (hD.seller hx hy hxy.le) h0
    have h3 := mul_lt_mul_of_pos_left hxy (sub_pos.2 h1)
    rw [TypeDensity.virtualCost, TypeDensity.virtualCost] at h2
    change x + m * _ < y + m * _
    linarith
  · intro x hx y hy hxy
    have h2 := hD.buyer_strictMonoOn h0 h1 hx hy hxy
    simp only [TypeDensity.virtualValue] at h2
    change x - m * _ < y - m * _
    linarith

/-- Börgers, p. 91: some canonical mechanisms maximise expected welfare under the budget constraint
of Section 3.4.3. If the intervals of types overlap, the distributions are regular and the densities
are continuous, there is a canonical mechanism with the rule (3.70) that is a second best: it has
the highest expected welfare among all Bayesian incentive-compatible and individually rational
mechanisms with an ex ante balanced budget. Its budget is not balanced at every type vector, see
`claim_4_4_canonical_balanced`. -/
theorem claim_4_4_canonical_second_best {D : Fin 2 → TypeDensity} (hD : Assumption33 D)
    (hc : ∀ i, ContinuousOn (D i).dens (Set.Icc (D i).lo (D i).hi))
    (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi) :
    ∃ (l : ℝ) (M : TradeMechanism), 0 < l ∧
      IsCanonicalTrade (fun i => (D i).lo) (fun i => (D i).hi) M ∧ M.IsAdmissible D ∧
      (∀ θ, IsProfile D θ → M.q θ = discountedTrade D l θ) ∧ M.IsSecondBest D := by
  obtain ⟨l, hl, hb⟩ := BayesianExamples.proposition_3_13_multiplier h1 h2 hD
  have hp : 0 < 1 + l := by linarith
  have hψ := discountedPair_isCanonicalPair hD hc (m := l / (1 + l)) (div_nonneg hl.le hp.le)
    ((div_lt_one hp).2 (by linarith))
  have hC := canonicalTrade_isCanonical hψ
  have hA := canonicalTrade_isAdmissible D fun i => (hψ i).1.monotoneOn
  have hq : ∀ θ, IsProfile D θ → (canonicalTrade (fun i => (D i).lo) (fun i => (D i).hi)
      (discountedPair D (l / (1 + l)))).q θ = discountedTrade D l θ := fun θ hθ => by
    have h3 := canonicalTradeSet_iff (ψ := discountedPair D (l / (1 + l))) (θ := θ)
      (lo := fun i => (D i).lo) (hi := fun i => (D i).hi) hθ
    by_cases h : θ ∈ canonicalTradeSet (fun i => (D i).lo) (fun i => (D i).hi)
        (discountedPair D (l / (1 + l)))
    · rw [(canonicalTrade_of_mem h).1, discountedTrade, Set.indicator_of_mem]
      · rfl
      · exact h3.1 h
    · rw [(canonicalTrade_of_notMem h).1, discountedTrade, Set.indicator_of_notMem]
      exact fun h' => h (h3.2 h')
  refine ⟨l, _, hl, hC, hA, hq, TradeMechanism.proposition_3_13_if hD hA hl hq ?_
    (hC.bayesian hA).2.2⟩
  rw [BayesianExamples.claim_3_4_K_zero, ← hb]
  exact integral_congr_ae ((BayesianExamples.ae_isProfile D).mono fun θ hθ => by
    simp only [hq θ hθ])

/-- Börgers, p. 91: some canonical mechanisms maximise expected profit. If the functions
`θ_S + F_S / f_S` and `θ_B - (1 - F_B) / f_B` are strictly increasing and the densities are
continuous, the canonical mechanism for these functions maximises the designer's expected profit
among all Bayesian incentive-compatible and individually rational mechanisms. -/
theorem claim_4_4_canonical_profit {D : Fin 2 → TypeDensity}
    (h0 : StrictMonoOn (D 0).virtualCost (Set.Icc (D 0).lo (D 0).hi))
    (h1 : StrictMonoOn (D 1).virtualValue (Set.Icc (D 1).lo (D 1).hi))
    (hc : ∀ i, ContinuousOn (D i).dens (Set.Icc (D i).lo (D i).hi)) :
    ∃ M : TradeMechanism, IsCanonicalTrade (fun i => (D i).lo) (fun i => (D i).hi) M ∧
      M.IsAdmissible D ∧ M.IsProfitMax D := by
  have e0 : discountedPair D 1 0 = (D 0).virtualCost := by
    funext x; simp [discountedPair, TypeDensity.virtualCost]
  have e1 : discountedPair D 1 1 = (D 1).virtualValue := by
    funext x; simp [discountedPair, TypeDensity.virtualValue]
  have hψ : IsCanonicalPair (fun i => (D i).lo) (fun i => (D i).hi) (discountedPair D 1) := by
    refine fun i => ⟨?_, discountedPair_continuousOn hc 1 i⟩
    fin_cases i
    · change StrictMonoOn (discountedPair D 1 0) _
      rw [e0]; exact h0
    · change StrictMonoOn (discountedPair D 1 1) _
      rw [e1]; exact h1
  have hC := canonicalTrade_isCanonical hψ
  have hA := canonicalTrade_isAdmissible D fun i => (hψ i).1.monotoneOn
  obtain ⟨h2, -, h3⟩ := hC.bayesian hA
  refine ⟨_, hC, hA, (TradeMechanism.proposition_3_14 ⟨h0.monotoneOn, h1.monotoneOn⟩ hA h2).2
    ⟨(BayesianExamples.ae_isProfile D).mono fun θ hθ hne => ?_, h3⟩⟩
  have hiff := canonicalTradeSet_iff (ψ := discountedPair D 1) (θ := θ)
    (lo := fun i => (D i).lo) (hi := fun i => (D i).hi) hθ
  rw [e0, e1] at hiff
  rcases lt_or_gt_of_ne hne with h | h
  · rw [(canonicalTrade_of_notMem fun h' => (hiff.1 h').not_gt h).1, profitTrade,
      Set.indicator_of_notMem]
    exact fun h' => lt_asymm h h'
  · rw [(canonicalTrade_of_mem (hiff.2 h.le)).1, profitTrade, Set.indicator_of_mem]
    · rfl
    · exact h

/-! ### Types in the unit interval -/

/-- With types in `[0, 1]`: the good is traded iff the gains from trade are at least `s`; then the
seller receives `θ_B - s` and the buyer pays `θ_S + s`. -/
noncomputable def gapTrade (s : ℝ) : TradeMechanism where
  q := {θ | s ≤ θ 1 - θ 0}.indicator 1
  tS := {θ : Fin 2 → ℝ | s ≤ θ 1 - θ 0}.indicator fun θ => θ 1 - s
  tB := {θ : Fin 2 → ℝ | s ≤ θ 1 - θ 0}.indicator fun θ => θ 0 + s

theorem gapTrade_of_le {s : ℝ} {θ : Fin 2 → ℝ} (h : s ≤ θ 1 - θ 0) : (gapTrade s).q θ = 1 ∧
    (gapTrade s).tS θ = θ 1 - s ∧ (gapTrade s).tB θ = θ 0 + s := by
  have h' : θ ∈ {θ : Fin 2 → ℝ | s ≤ θ 1 - θ 0} := h
  simp [gapTrade, Set.indicator_of_mem h']

theorem gapTrade_of_lt {s : ℝ} {θ : Fin 2 → ℝ} (h : θ 1 - θ 0 < s) : (gapTrade s).q θ = 0 ∧
    (gapTrade s).tS θ = 0 ∧ (gapTrade s).tB θ = 0 := by
  have h' : θ ∉ {θ : Fin 2 → ℝ | s ≤ θ 1 - θ 0} := not_le.2 h
  simp [gapTrade, Set.indicator_of_notMem h']

/-- `gapTrade s` is canonical, with `ψ_S(x) = x + s` and `ψ_B(x) = x`. This is a concrete instance
of Definition 4.5. -/
theorem gapTrade_isCanonical {s : ℝ} (hs : 0 ≤ s) :
    IsCanonicalTrade (fun _ => 0) (fun _ => 1) (gapTrade s) := by
  refine ⟨![fun x => x + s, fun x => x], fun i => ?_, ⟨fun θ hθ h => ?_, fun θ hθ h => ?_⟩⟩
  · fin_cases i
    · exact ⟨fun x _ y _ hxy => by simpa using hxy, by
        simpa using (by fun_prop : Continuous fun x : ℝ => x + s).continuousOn⟩
    · exact ⟨strictMono_id.strictMonoOn _, continuousOn_id⟩
  · have h0 := hθ 0
    have h1 := hθ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h h0 h1 ⊢
    obtain ⟨a1, a2, a3⟩ := gapTrade_of_le (s := s) (θ := θ) (by linarith)
    rw [a1, a2, a3]
    refine ⟨rfl, ⟨⟨⟨by linarith [h0.1], by linarith [h1.2]⟩, by linarith⟩, fun x hx => ?_⟩,
      ⟨⟨⟨by linarith [h0.1], by linarith [h1.2]⟩, le_rfl⟩, fun x hx => hx.2⟩⟩
    linarith [hx.2]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    exact gapTrade_of_lt (by linarith)

/-- The surplus of the buyer's payment over the seller's receipt under `gapTrade s` is
`2 s - (θ_B - θ_S)` if there is trade. So the budget is not balanced, and for types in `[0, 1]`
there is never a deficit iff `s ≥ 1/2` (or never trade, `s > 1`). -/
theorem gapTrade_surplus (s : ℝ) : (∀ θ : Fin 2 → ℝ, s ≤ θ 1 - θ 0 →
      (gapTrade s).tB θ - (gapTrade s).tS θ = 2 * s - (θ 1 - θ 0)) ∧
    ((∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ → (gapTrade s).tS θ ≤ (gapTrade s).tB θ) ↔
      1 / 2 ≤ s) := by
  have h1 : ∀ θ : Fin 2 → ℝ, s ≤ θ 1 - θ 0 →
      (gapTrade s).tB θ - (gapTrade s).tS θ = 2 * s - (θ 1 - θ 0) := fun θ h => by
    obtain ⟨-, a2, a3⟩ := gapTrade_of_le h
    rw [a2, a3]; ring
  refine ⟨h1, fun h => ?_, fun h θ hθ => ?_⟩
  · by_contra hs
    have h2 := h ![0, 1] (trade_isTypeProfile_mk.2 (by simp))
    have h3 := h1 ![0, 1] (by simp; linarith)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h3
    linarith
  · rcases le_or_gt s (θ 1 - θ 0) with h2 | h2
    · have h3 := h1 θ h2
      have h4 : θ 1 - θ 0 ≤ 1 := by
        have a := (hθ 0).1
        have b := (hθ 1).2
        simp only at a b
        linarith
      linarith
    · obtain ⟨-, a2, a3⟩ := gapTrade_of_lt h2
      rw [a2, a3]

theorem gapTrade_isAdmissible (D : Fin 2 → TypeDensity) (s : ℝ) :
    (gapTrade s).IsAdmissible D := by
  have hS : MeasurableSet {θ : Fin 2 → ℝ | s ≤ θ 1 - θ 0} :=
    measurableSet_le measurable_const ((measurable_pi_apply 1).sub (measurable_pi_apply 0))
  have m1 : Measurable fun θ : Fin 2 → ℝ => θ 1 - s := by fun_prop
  have m0 : Measurable fun θ : Fin 2 → ℝ => θ 0 + s := by fun_prop
  refine TradeMechanism.isAdmissible_of_bdd (BayesianExamples.isTradeRule_indicator hS).1
    (m1.indicator hS) (m0.indicator hS)
    (B := (|(D 0).lo| + |(D 0).hi|) + (|(D 1).lo| + |(D 1).hi|) + |s|) fun θ hθ => ?_
  have h0 := MWG.MechanismDesign.re_abs_le_of_mem (hθ 0)
  have h1 := MWG.MechanismDesign.re_abs_le_of_mem (hθ 1)
  have p0 := abs_nonneg (θ 0)
  have p1 := abs_nonneg (θ 1)
  have p2 := abs_nonneg s
  rcases le_or_gt s (θ 1 - θ 0) with h | h
  · obtain ⟨-, a2, a3⟩ := gapTrade_of_le h
    rw [a2, a3]
    exact ⟨(abs_sub _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩
  · obtain ⟨-, a2, a3⟩ := gapTrade_of_lt h
    rw [a2, a3, abs_zero]
    exact ⟨by linarith, by linarith⟩

/-- For uniform types on `[0, 1]` (Example 3.4) the canonical mechanism `gapTrade (1/4)` is a second
best and `gapTrade (1/2)` maximises expected profit. The second one never has a deficit, the first
one has a deficit at some type vectors. -/
theorem claim_4_4_gapTrade_uniform : (gapTrade (1 / 4)).IsSecondBest uniformTrade ∧
    (gapTrade (1 / 2)).IsProfitMax uniformTrade := by
  have hae : ∀ s : ℝ, (gapTrade s).q =ᵐ[prior uniformTrade] BayesianExamples.thresholdTrade s := by
    intro s
    have m0 : Measurable fun θ : Fin 2 → ℝ => θ 0 + s := by fun_prop
    filter_upwards [BayesianExamples.ae_type_ne uniformTrade 1 (g := fun θ => θ 0 + s)
      m0 fun θ z => by simp] with θ hne
    rw [BayesianExamples.thresholdTrade_apply]
    rcases lt_trichotomy s (θ 1 - θ 0) with h | h | h
    · rw [(gapTrade_of_le h.le).1]; simp [h]
    · exact absurd (by linarith) hne
    · rw [(gapTrade_of_lt h).1]; simp [h.not_gt]
  have h1 := fun (s : ℝ) (hs : 0 ≤ s) => IsCanonicalTrade.bayesian (D := uniformTrade)
    (gapTrade_isAdmissible uniformTrade s) (gapTrade_isCanonical hs)
  obtain ⟨a1, -, a2⟩ := h1 (1 / 4) (by norm_num)
  obtain ⟨b1, -, b2⟩ := h1 (1 / 2) (by norm_num)
  exact ⟨(TradeMechanism.proposition_3_15 (gapTrade_isAdmissible _ _) a1).2 ⟨hae _, a2⟩,
    (TradeMechanism.proposition_3_16 (gapTrade_isAdmissible _ _) b1).2 ⟨hae _, b2⟩⟩

end Borgers.DominantExamples
