/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.PublicGoods
import BorgersDominantExamples.CanonicalAuctions

/-!
# Dominant strategy mechanisms for a public good

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 4.3.1-4.3.4 (pp. 84-88) and
Problem (b) of Section 4.6 (p. 94).

* A direct mechanism is a `BayesianExamples.PublicMechanism` (Definition 3.4); `M.toDirect` gives
  every agent the common decision `q θ` as allocation. `IsZeroOne` is the restriction to
  deterministic decisions.
* `proposition_4_5`: the threshold form of dominant strategy incentive-compatible deterministic
  mechanisms; `claim_4_3_cutoff_outside` (the note after the proposition). `proposition_4_6`.
* `canonicalPublic lo hi ψ c`, `IsCanonicalPublic` (Definition 4.4), `definition_4_4_pay`,
  `proposition_4_7`; `claim_4_3_canonical_deficit`: canonical mechanisms need not cover the cost.
* `problem_4_b`: for random decisions Proposition 4.2 is the characterisation;
  `problem_4_b_special` derives the threshold form of Proposition 4.5 from it directly, by computing
  the integral in the payment formula.

The type interval may depend on the agent, and its ends may be negative.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism PublicMechanism)

variable {ι : Type*} {lo hi : ι → ℝ} {M : PublicMechanism ι}

/-- The decision about the public good is deterministic: `q θ ∈ {0, 1}` (Börgers, p. 85). -/
def IsZeroOne (lo hi : ι → ℝ) (M : PublicMechanism ι) : Prop :=
  ∀ θ, IsTypeProfile lo hi θ → M.q θ = 0 ∨ M.q θ = 1

/-- Two public good mechanisms agree at all possible type vectors. -/
def AgreesOn (lo hi : ι → ℝ) (M M' : PublicMechanism ι) : Prop :=
  ∀ θ, IsTypeProfile lo hi θ → M.q θ = M'.q θ ∧ ∀ i, M.t θ i = M'.t θ i

variable [DecidableEq ι]

/-- **Proposition 4.5** (Börgers, p. 86). A deterministic direct mechanism is dominant strategy
incentive-compatible iff for every agent `i` and all types of the others there are a cutoff `p` and
payments `τ₀`, `τ₁` with `τ₁ - τ₀ = p`, such that types below `p` do not get the public good and
pay `τ₀`, types above `p` get it and pay `τ₁`, and for type `p` one of the two is the case. -/
theorem proposition_4_5 (hM : IsZeroOne lo hi M) : IsDSIC lo hi M.toDirect ↔
    ∀ i θ, IsTypeProfile lo hi θ → ∃ p τ₀ τ₁ : ℝ,
      (∀ x ∈ Set.Icc (lo i) (hi i), x < p →
        M.q (Function.update θ i x) = 0 ∧ M.t (Function.update θ i x) i = τ₀) ∧
      (∀ x ∈ Set.Icc (lo i) (hi i), p < x →
        M.q (Function.update θ i x) = 1 ∧ M.t (Function.update θ i x) i = τ₁) ∧
      (∀ x ∈ Set.Icc (lo i) (hi i), x = p →
        (M.q (Function.update θ i x) = 0 ∧ M.t (Function.update θ i x) i = τ₀) ∨
        (M.q (Function.update θ i x) = 1 ∧ M.t (Function.update θ i x) i = τ₁)) ∧
      τ₁ - τ₀ = p :=
  forall_congr' fun i => forall₂_congr fun θ hθ =>
    isIC_iff_threshold (S := agentView M.toDirect i θ) fun _ hx => hM _ (isTypeProfile_update hθ hx)

/-- The note after Proposition 4.5 (Börgers, p. 86): if the cutoff is below the lowest type, the
good is always produced, and if it is above the highest type, the good is never produced. -/
theorem claim_4_3_cutoff_outside {i : ι} {θ : ι → ℝ} {p τ₀ τ₁ : ℝ}
    (h : IsThresholdForm (agentView M.toDirect i θ) (Set.Icc (lo i) (hi i)) p τ₀ τ₁) :
    (p < lo i → ∀ x ∈ Set.Icc (lo i) (hi i), M.q (Function.update θ i x) = 1) ∧
      (hi i < p → ∀ x ∈ Set.Icc (lo i) (hi i), M.q (Function.update θ i x) = 0) :=
  ⟨fun hp x hx => (h.2.1 x hx (hp.trans_le hx.1)).1, fun hp x hx =>
    (h.1 x hx (hx.2.trans_lt hp)).1⟩

/-- **Proposition 4.6** (Börgers, p. 87). A dominant strategy incentive-compatible mechanism is ex
post individually rational iff for every agent `i` and all types of the others
`t_i(lo) ≤ lo q(lo)`. The decision may be random. -/
theorem proposition_4_6 (h : IsDSIC lo hi M.toDirect)
    (hq : ∀ θ, IsTypeProfile lo hi θ → 0 ≤ M.q θ) :
    IsExPostIR lo hi M.toDirect ↔ ∀ i θ, IsTypeProfile lo hi θ →
      M.t (Function.update θ i (lo i)) i ≤ lo i * M.q (Function.update θ i (lo i)) :=
  proposition_4_3 h fun θ hθ _ => hq θ hθ

omit [DecidableEq ι] in
theorem IsZeroOne.nonneg {θ : ι → ℝ} (hM : IsZeroOne lo hi M) (hθ : IsTypeProfile lo hi θ) :
    0 ≤ M.q θ := by
  rcases hM θ hθ with h | h <;> rw [h]
  exact zero_le_one

/-! ### Canonical mechanisms -/

variable [Fintype ι]

/-- The sum of the scores of the agents other than `i`. -/
def othersScore (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) : ℝ := ∑ j ∈ Finset.univ.erase i, ψ j (θ j)

theorem othersScore_add (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) :
    ψ i (θ i) + othersScore ψ θ i = ∑ j, ψ j (θ j) :=
  Finset.add_sum_erase Finset.univ (fun j => ψ j (θ j)) (Finset.mem_univ i)

theorem othersScore_update (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) (x : ℝ) :
    othersScore ψ (Function.update θ i x) i = othersScore ψ θ i :=
  Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem sum_score_update (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) (x : ℝ) :
    ∑ j, ψ j (Function.update θ i x j) = ψ i x + othersScore ψ θ i := by
  rw [← othersScore_add ψ _ i, othersScore_update, Function.update_self]

/-- The types with which agent `i` makes the sum of the scores at least `c`. -/
def producingTypes (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (c : ℝ) (θ : ι → ℝ) (i : ι) : Set ℝ :=
  {x | x ∈ Set.Icc (lo i) (hi i) ∧ c ≤ ψ i x + othersScore ψ θ i}

open Classical in
/-- **Definition 4.4** (Börgers, p. 87). The public good is produced iff `∑ ψ_i(θ_i) ≥ c`. If it is
produced, agent `i` pays the lowest type with which it would still have been produced; otherwise
nobody pays. -/
noncomputable def canonicalPublic (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (c : ℝ) : PublicMechanism ι where
  q θ := if c ≤ ∑ i, ψ i (θ i) then 1 else 0
  t θ i := if c ≤ ∑ i, ψ i (θ i) then sInf (producingTypes lo hi ψ c θ i) else 0

/-- A direct mechanism is canonical (Definition 4.4) if it agrees at all possible type vectors with
`canonicalPublic lo hi ψ c` for some scores `ψ`. -/
def IsCanonicalPublic (lo hi : ι → ℝ) (c : ℝ) (M : PublicMechanism ι) : Prop :=
  ∃ ψ, IsScore lo hi ψ ∧ AgreesOn lo hi M (canonicalPublic lo hi ψ c)

variable {ψ : ι → ℝ → ℝ} {c : ℝ} {θ : ι → ℝ} {i : ι}

theorem canonicalPublic_of_le (h : c ≤ ∑ i, ψ i (θ i)) :
    (canonicalPublic lo hi ψ c).q θ = 1 ∧
      (canonicalPublic lo hi ψ c).t θ i = sInf (producingTypes lo hi ψ c θ i) := by
  simp [canonicalPublic, h]

theorem canonicalPublic_of_lt (h : ∑ i, ψ i (θ i) < c) :
    (canonicalPublic lo hi ψ c).q θ = 0 ∧ (canonicalPublic lo hi ψ c).t θ i = 0 := by
  simp [canonicalPublic, h.not_ge]

/-- The decision of a canonical mechanism in terms of the sum of the scores. -/
theorem canonicalPublic_q_iff : ((canonicalPublic lo hi ψ c).q θ = 1 ↔ c ≤ ∑ i, ψ i (θ i)) ∧
    ((canonicalPublic lo hi ψ c).q θ = 0 ↔ ∑ i, ψ i (θ i) < c) := by
  rcases le_or_gt c (∑ i, ψ i (θ i)) with h | h
  · simp [canonicalPublic, h]
  · simp [canonicalPublic, h, h.not_ge]

theorem canonicalPublic_zeroOne (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (c : ℝ) :
    IsZeroOne lo hi (canonicalPublic lo hi ψ c) := fun θ _ => by
  rcases le_or_gt c (∑ i, ψ i (θ i)) with h | h
  · exact Or.inr (by simp [canonicalPublic, h])
  · exact Or.inl (by simp [canonicalPublic, h.not_ge])

theorem producingTypes_update (x : ℝ) :
    producingTypes lo hi ψ c (Function.update θ i x) i = producingTypes lo hi ψ c θ i := by
  unfold producingTypes; rw [othersScore_update]

/-- The minimum in Definition 4.4 exists because `ψ_i` is continuous. -/
theorem producingTypes_isLeast (hψ : IsScore lo hi ψ)
    (h : (producingTypes lo hi ψ c θ i).Nonempty) :
    IsLeast (producingTypes lo hi ψ c θ i) (sInf (producingTypes lo hi ψ c θ i)) := by
  have h1 : IsClosed (producingTypes lo hi ψ c θ i) :=
    ((hψ.continuousOn i).add continuousOn_const).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  exact (isCompact_Icc.of_isClosed_subset h1 fun _ hx => hx.1).isLeast_sInf h

/-- **Definition 4.4** (Börgers, p. 87), the payment as printed, with a minimum that exists. -/
theorem definition_4_4_pay (hψ : IsScore lo hi ψ) (hθ : IsTypeProfile lo hi θ) (i : ι) :
    ((canonicalPublic lo hi ψ c).q θ = 1 →
      IsLeast {x | x ∈ Set.Icc (lo i) (hi i) ∧ c ≤ ψ i x + ∑ j ∈ Finset.univ.erase i, ψ j (θ j)}
        ((canonicalPublic lo hi ψ c).t θ i)) ∧
      ((canonicalPublic lo hi ψ c).q θ = 0 → (canonicalPublic lo hi ψ c).t θ i = 0) := by
  rcases le_or_gt c (∑ i, ψ i (θ i)) with h | h
  · rw [(canonicalPublic_of_le (lo := lo) (hi := hi) (i := i) h).1,
      (canonicalPublic_of_le (lo := lo) (hi := hi) (i := i) h).2]
    refine ⟨fun _ => producingTypes_isLeast hψ ⟨θ i, hθ i, ?_⟩, fun h' => absurd h' one_ne_zero⟩
    rwa [othersScore_add]
  · rw [(canonicalPublic_of_lt (lo := lo) (hi := hi) (i := i) h).1,
      (canonicalPublic_of_lt (lo := lo) (hi := hi) (i := i) h).2]
    exact ⟨fun h' => absurd h' zero_ne_one, fun _ => rfl⟩

/-- What agent `i` gets with the report `z` against `θ`. -/
theorem canonicalPublic_report (hψ : IsScore lo hi ψ) {z : ℝ} (hz : z ∈ Set.Icc (lo i) (hi i)) :
    ((canonicalPublic lo hi ψ c).q (Function.update θ i z) = 1 ∧
        (canonicalPublic lo hi ψ c).t (Function.update θ i z) i =
          sInf (producingTypes lo hi ψ c θ i) ∧ sInf (producingTypes lo hi ψ c θ i) ≤ z) ∨
      ((canonicalPublic lo hi ψ c).q (Function.update θ i z) = 0 ∧
        (canonicalPublic lo hi ψ c).t (Function.update θ i z) i = 0 ∧
        ((producingTypes lo hi ψ c θ i).Nonempty → z < sInf (producingTypes lo hi ψ c θ i))) := by
  rcases le_or_gt c (∑ j, ψ j (Function.update θ i z j)) with h | h
  · have h1 := canonicalPublic_of_le (lo := lo) (hi := hi) (i := i) h
    rw [producingTypes_update] at h1
    rw [sum_score_update] at h
    exact Or.inl ⟨h1.1, h1.2, (producingTypes_isLeast hψ ⟨z, hz, h⟩).2 ⟨hz, h⟩⟩
  · have h1 := canonicalPublic_of_lt (lo := lo) (hi := hi) (i := i) h
    rw [sum_score_update] at h
    refine Or.inr ⟨h1.1, h1.2, fun hne => not_le.1 fun hle => ?_⟩
    have h2 := (producingTypes_isLeast hψ hne).1
    have h3 := (hψ.strictMono i).monotoneOn h2.1 hz hle
    linarith [h2.2]

/-- In a canonical mechanism truth telling is optimal whatever the others report, and it never gives
a negative utility. -/
theorem canonicalPublic_isDSIC (hψ : IsScore lo hi ψ) (c : ℝ) :
    IsDSIC lo hi (canonicalPublic lo hi ψ c).toDirect ∧
      IsExPostIR lo hi (canonicalPublic lo hi ψ c).toDirect := by
  have key : ∀ i θ, ∀ x ∈ Set.Icc (lo i) (hi i), ∀ z ∈ Set.Icc (lo i) (hi i),
      x * (canonicalPublic lo hi ψ c).q (Function.update θ i z) -
          (canonicalPublic lo hi ψ c).t (Function.update θ i z) i ≤
        x * (canonicalPublic lo hi ψ c).q (Function.update θ i x) -
          (canonicalPublic lo hi ψ c).t (Function.update θ i x) i ∧
      0 ≤ x * (canonicalPublic lo hi ψ c).q (Function.update θ i x) -
          (canonicalPublic lo hi ψ c).t (Function.update θ i x) i := by
    intro i θ x hx z hz
    rcases canonicalPublic_report (c := c) (θ := θ) hψ hx with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
      rcases canonicalPublic_report (c := c) (θ := θ) hψ hz with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
      rw [a1, a2, b1, b2]
    · constructor <;> linarith
    · constructor <;> linarith
    · have hne : (producingTypes lo hi ψ c θ i).Nonempty := by
        by_contra hc
        have h1 := canonicalPublic_of_lt (lo := lo) (hi := hi) (i := i) (c := c)
          (θ := Function.update θ i z) (ψ := ψ) (by
            rw [sum_score_update]
            exact not_le.1 fun h => hc ⟨z, hz, h⟩)
        rw [h1.1] at b1
        exact zero_ne_one b1
      constructor <;> linarith [a3 hne]
    · constructor <;> linarith
  refine ⟨fun i θ _ x hx z hz => (key i θ x hx z hz).1, fun θ hθ i => ?_⟩
  have := (key i θ _ (hθ i) _ (hθ i)).2
  rwa [Function.update_eq_self] at this

/-- The lowest type of every agent has utility zero in a canonical mechanism. -/
theorem canonicalPublic_lowest (hψ : IsScore lo hi ψ) (c : ℝ) (hθ : IsTypeProfile lo hi θ)
    (i : ι) :
    expostUtility (canonicalPublic lo hi ψ c).toDirect (Function.update θ i (lo i)) i = 0 := by
  have hl : lo i ∈ Set.Icc (lo i) (hi i) := ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩
  change Function.update θ i (lo i) i * (canonicalPublic lo hi ψ c).q _ -
    (canonicalPublic lo hi ψ c).t _ i = 0
  rw [Function.update_self]
  rcases canonicalPublic_report (c := c) (θ := θ) hψ hl with ⟨a1, a2, a3⟩ | ⟨a1, a2, -⟩
  · have h1 : lo i ≤ sInf (producingTypes lo hi ψ c θ i) := by
      by_cases hne : (producingTypes lo hi ψ c θ i).Nonempty
      · exact (producingTypes_isLeast hψ hne).1.1.1
      · exfalso
        have h1 := canonicalPublic_of_lt (lo := lo) (hi := hi) (i := i) (c := c)
          (θ := Function.update θ i (lo i)) (ψ := ψ) (by
            rw [sum_score_update]
            exact not_le.1 fun h => hne ⟨lo i, hl, h⟩)
        rw [h1.1] at a1
        exact zero_ne_one a1
    rw [a1, a2, le_antisymm a3 h1]; ring
  · rw [a1, a2]; ring

omit [Fintype ι] in
theorem AgreesOn.dominant {M' : PublicMechanism ι} (h : AgreesOn lo hi M M')
    (h1 : IsDSIC lo hi M'.toDirect) (h2 : IsExPostIR lo hi M'.toDirect) :
    IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect :=
  dominant_congr (K := M.toDirect) (K' := M'.toDirect)
    (fun θ hθ i => ⟨(h θ hθ).1, (h θ hθ).2 i⟩) h1 h2

/-- **Proposition 4.7** (Börgers, pp. 87-88). Every canonical mechanism is dominant strategy
incentive-compatible and ex post individually rational. Moreover, for every agent `i` the lowest
type has utility zero, whatever the types of the others. -/
theorem proposition_4_7 (hM : IsCanonicalPublic lo hi c M) :
    IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect ∧ ∀ i θ, IsTypeProfile lo hi θ →
      expostUtility M.toDirect (Function.update θ i (lo i)) i = 0 := by
  obtain ⟨ψ, hψ, h⟩ := hM
  have h1 := canonicalPublic_isDSIC hψ c
  have h2 := h.dominant h1.1 h1.2
  refine ⟨h2.1, h2.2, fun i θ hθ => ?_⟩
  have h3 := h _ (isTypeProfile_update hθ (i := i) ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩)
  rw [← canonicalPublic_lowest hψ c hθ i]
  simp only [expostUtility, PublicMechanism.toDirect, h3.1, h3.2]

/-- Börgers, p. 87: in general canonical mechanisms do not balance the budget. With two agents,
types in `[0, 1]`, `ψ_i(x) = x` and `c = 1`, the good is produced at the types `(1, 1)` and nobody
pays anything. -/
theorem claim_4_3_canonical_deficit :
    IsScore (fun _ : Fin 2 => 0) (fun _ => 1) (fun _ x => x) ∧
      (canonicalPublic (fun _ : Fin 2 => 0) (fun _ => 1) (fun _ x => x) 1).q (fun _ => 1) = 1 ∧
      ∀ i, (canonicalPublic (fun _ : Fin 2 => 0) (fun _ => 1) (fun _ x => x) 1).t
        (fun _ => 1) i = 0 := by
  refine ⟨⟨fun _ _ _ _ _ h => h, fun _ => continuousOn_id⟩, ?_, fun i => ?_⟩
  · exact (canonicalPublic_of_le (i := 0) (by simp)).1
  · rw [(canonicalPublic_of_le (by simp)).2]
    refine IsLeast.csInf_eq ⟨⟨⟨le_rfl, zero_le_one⟩, ?_⟩, fun x hx => hx.1.1⟩
    simp [othersScore]

/-! ### Problem (b): random decisions -/

omit [Fintype ι] in
/-- **Problem 4 (b)** (Börgers, p. 94), first part. A public good mechanism with random decisions is
dominant strategy incentive-compatible iff for every agent `i` and all types of the others (i) the
probability `q` is increasing in `θ_i` and (ii) the payments satisfy
`t_i(x) = t_i(lo) + (x q(x) - lo q(lo)) - ∫_{lo}^{x} q(s) ds`. -/
theorem problem_4_b : IsDSIC lo hi M.toDirect ↔ ∀ i θ, IsTypeProfile lo hi θ →
    MonotoneOn (fun x => M.q (Function.update θ i x)) (Set.Icc (lo i) (hi i)) ∧
      ∀ x ∈ Set.Icc (lo i) (hi i), M.t (Function.update θ i x) i =
        M.t (Function.update θ i (lo i)) i +
          (x * M.q (Function.update θ i x) - lo i * M.q (Function.update θ i (lo i))) -
          ∫ s in lo i..x, M.q (Function.update θ i s) := proposition_4_2

omit [Fintype ι] [DecidableEq ι] in
/-- The integral of an increasing function with values in `{0, 1}` that jumps at `p`. -/
theorem integral_step {q : ℝ → ℝ} {a x p : ℝ} (hap : a ≤ p) (hax : a ≤ x)
    (h0 : ∀ s ∈ Set.Icc a x, s < p → q s = 0) (h1 : ∀ s ∈ Set.Icc a x, p < s → q s = 1) :
    ∫ s in a..x, q s = max (x - p) 0 := by
  have h : ∀ᵐ s, s ∈ Set.uIoc a x → q s = Set.indicator (Set.Ioi p) (fun _ => (1 : ℝ)) s := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton p)] with s hs hsm
    rw [Set.uIoc_of_le hax] at hsm
    have hs' : s ∈ Set.Icc a x := ⟨hsm.1.le, hsm.2⟩
    rcases lt_or_gt_of_ne (show s ≠ p from hs) with h | h
    · rw [h0 s hs' h, Set.indicator_of_notMem (by simpa using h.le)]
    · rw [h1 s hs' h, Set.indicator_of_mem (by simpa using h)]
  rw [intervalIntegral.integral_congr_ae h, intervalIntegral.integral_of_le hax,
    setIntegral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    Set.Ioc_inter_Ioi, max_eq_right hap, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal']

omit [Fintype ι] in
/-- **Problem 4 (b)** (Börgers, p. 94), second part: Proposition 4.5 is a special case. If `q` has
the values `0` and `1` only, conditions (i) and (ii) of `problem_4_b` for agent `i` and given types
of the others imply the threshold form of Proposition 4.5. The proof computes the integral in
(ii). The converse is `proposition_4_5` with `problem_4_b`. -/
theorem problem_4_b_special (hM : IsZeroOne lo hi M) (h : ∀ i θ, IsTypeProfile lo hi θ →
    MonotoneOn (fun x => M.q (Function.update θ i x)) (Set.Icc (lo i) (hi i)) ∧
      ∀ x ∈ Set.Icc (lo i) (hi i), M.t (Function.update θ i x) i =
        M.t (Function.update θ i (lo i)) i +
          (x * M.q (Function.update θ i x) - lo i * M.q (Function.update θ i (lo i))) -
          ∫ s in lo i..x, M.q (Function.update θ i s)) :
    ∀ i θ, IsTypeProfile lo hi θ → ∃ p ∈ Set.Icc (lo i) (hi i), ∃ τ₀ τ₁,
      IsThresholdForm (agentView M.toDirect i θ) (Set.Icc (lo i) (hi i)) p τ₀ τ₁ := by
  intro i θ hθ
  obtain ⟨hm, ht⟩ := h i θ hθ
  have hle : lo i ≤ hi i := (hθ i).1.trans (hθ i).2
  have h01 : ∀ x ∈ Set.Icc (lo i) (hi i), M.q (Function.update θ i x) = 0 ∨
      M.q (Function.update θ i x) = 1 := fun x hx => hM _ (isTypeProfile_update hθ hx)
  set A : Set ℝ := insert (hi i) {x | x ∈ Set.Icc (lo i) (hi i) ∧ M.q (Function.update θ i x) = 1}
  have hA : ∀ x ∈ A, x ∈ Set.Icc (lo i) (hi i) := by
    rintro x (rfl | hx)
    · exact ⟨hle, le_rfl⟩
    · exact hx.1
  have hbd : BddBelow A := ⟨lo i, fun x hx => (hA x hx).1⟩
  have hpA : sInf A ∈ Set.Icc (lo i) (hi i) :=
    ⟨le_csInf (Set.insert_nonempty _ _) fun x hx => (hA x hx).1, csInf_le hbd (Set.mem_insert _ _)⟩
  set p := sInf A
  have h0 : ∀ x ∈ Set.Icc (lo i) (hi i), x < p → M.q (Function.update θ i x) = 0 :=
    fun x hx hlt => (h01 x hx).resolve_right fun h1 =>
      hlt.not_ge (csInf_le hbd (Set.mem_insert_of_mem _ ⟨hx, h1⟩))
  have h1 : ∀ x ∈ Set.Icc (lo i) (hi i), p < x → M.q (Function.update θ i x) = 1 := by
    intro x hx hlt
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) hlt
    rcases hy with rfl | hy
    · exact absurd hyx hx.2.not_gt
    · refine (h01 x hx).resolve_left fun h2 => ?_
      have : M.q (Function.update θ i y) ≤ M.q (Function.update θ i x) := hm hy.1 hx hyx.le
      rw [hy.2, h2] at this
      exact absurd this (by norm_num)
  set τ₀ := M.t (Function.update θ i (lo i)) i - lo i * M.q (Function.update θ i (lo i))
  have hpay : ∀ x ∈ Set.Icc (lo i) (hi i), M.t (Function.update θ i x) i =
      τ₀ + x * M.q (Function.update θ i x) - max (x - p) 0 := fun x hx => by
    rw [ht x hx, integral_step (p := p) hpA.1 hx.1
      (fun s hs hsp => h0 s ⟨hs.1, hs.2.trans hx.2⟩ hsp)
      fun s hs hsp => h1 s ⟨hs.1, hs.2.trans hx.2⟩ hsp]
    ring
  refine ⟨p, hpA, τ₀, τ₀ + p, fun x hx hlt => ⟨h0 x hx hlt, ?_⟩, fun x hx hlt =>
    ⟨h1 x hx hlt, ?_⟩, fun x hx he => ?_, by ring⟩
  · change M.t (Function.update θ i x) i = τ₀
    rw [hpay x hx, h0 x hx hlt, max_eq_right (by linarith)]; ring
  · change M.t (Function.update θ i x) i = τ₀ + p
    rw [hpay x hx, h1 x hx hlt, max_eq_left (by linarith)]; ring
  · rcases h01 x hx with h2 | h2
    · refine Or.inl ⟨h2, ?_⟩
      change M.t (Function.update θ i x) i = τ₀
      rw [hpay x hx, h2, he, sub_self, max_self]; ring
    · refine Or.inr ⟨h2, ?_⟩
      change M.t (Function.update θ i x) i = τ₀ + p
      rw [hpay x hx, h2, he, sub_self, max_self]; ring

end Borgers.DominantExamples
