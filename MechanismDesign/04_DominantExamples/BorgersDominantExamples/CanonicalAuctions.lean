/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantExamples.DominantSetup

/-!
# Canonical auctions

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.2.4 (pp. 81-84).

* `IsScore lo hi ψ`: strictly increasing and continuous functions `ψ_i` on the type intervals.
  `canonicalAuction lo hi ψ`, `IsCanonicalAuction` (Definition 4.3); `definition_4_3_alloc` and
  `definition_4_3_pay` give the formulas of the book, with a minimum that exists.
* `scoreToBeat ψ θ i`: the maximum of `0` and the scores of the others. Buyer `i` wins with positive
  probability iff his score is at least this number.
* `proposition_4_4`: canonical auctions are dominant strategy incentive-compatible and ex post
  individually rational, and the lowest types have utility zero.
* `claim_4_2_price`: the price of a winner. Printed on p. 83: it is the type at which the winner
  would have tied, or the lowest type. The case `ψ_i(p) = 0` is missing
  (`claim_4_2_price_printed_false`).
* `claim_4_2_winner_utility`: a winner with probability one has a positive utility iff his type is
  above the price; the proof on p. 83 calls the utility always strictly positive
  (`claim_4_2_winner_utility_printed_false`).
* `claim_4_2_not_all_canonical`: there are deterministic dominant strategy incentive-compatible, ex
  post individually rational auctions in which losers pay nothing and the lowest types have utility
  zero, and which are not canonical.

The type interval may depend on the buyer, and its ends may be negative.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism)
open Krishna.MechanismDesign (saleAlloc)
open Krishna.PrivateValues (winProb winners)

variable {ι : Type*}

/-- The functions `ψ_i` of Definitions 4.3 and 4.4 (Börgers, pp. 82, 87): strictly increasing and
continuous on the type intervals. -/
structure IsScore (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) : Prop where
  strictMono : ∀ i, StrictMonoOn (ψ i) (Set.Icc (lo i) (hi i))
  continuousOn : ∀ i, ContinuousOn (ψ i) (Set.Icc (lo i) (hi i))

variable [Fintype ι] [DecidableEq ι]

/-- **Definition 4.3** (Börgers, p. 82). The good goes to a buyer with the highest score
`ψ_i(θ_i)` if it is nonnegative, with equal probabilities in a tie. A buyer who wins with
probability `1/n` pays `1/n` times the lowest type with which he would win with positive
probability. -/
noncomputable def canonicalAuction (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) : DirectMechanism ι where
  q θ i := winProb 0 (fun j => ψ j (θ j)) i
  t θ i := winProb 0 (fun j => ψ j (θ j)) i * sInf {x | x ∈ Set.Icc (lo i) (hi i) ∧
    0 < winProb 0 (fun j => ψ j (Function.update θ i x j)) i}

/-- A direct mechanism is a canonical auction if it agrees at all possible type vectors with
`canonicalAuction lo hi ψ` for some scores `ψ`. -/
def IsCanonicalAuction (lo hi : ι → ℝ) (K : DirectMechanism ι) : Prop :=
  ∃ ψ, IsScore lo hi ψ ∧ ∀ θ, IsTypeProfile lo hi θ → ∀ i,
    K.q θ i = (canonicalAuction lo hi ψ).q θ i ∧ K.t θ i = (canonicalAuction lo hi ψ).t θ i

/-- The score that buyer `i` has to reach: the maximum of `0` and the scores of the others. -/
noncomputable def scoreToBeat (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨i⟩) fun j => if j = i then 0 else max 0 (ψ j (θ j))

theorem scoreToBeat_le_iff {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι} {y : ℝ} :
    scoreToBeat ψ θ i ≤ y ↔ 0 ≤ y ∧ ∀ j, j ≠ i → ψ j (θ j) ≤ y := by
  rw [scoreToBeat, Finset.sup'_le_iff]
  constructor
  · intro h
    exact ⟨by simpa using h i (Finset.mem_univ i), fun j hj =>
      (le_max_right 0 _).trans (by simpa [hj] using h j (Finset.mem_univ j))⟩
  · rintro ⟨h0, h⟩ j -
    by_cases hj : j = i
    · simpa [hj] using h0
    · simp only [hj, ↓reduceIte]; exact max_le h0 (h j hj)

theorem scoreToBeat_eq (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) :
    scoreToBeat ψ θ i = 0 ∨ ∃ j, j ≠ i ∧ scoreToBeat ψ θ i = ψ j (θ j) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    (Finset.univ_nonempty_iff.2 ⟨i⟩) fun j => if j = i then 0 else max 0 (ψ j (θ j))
  change scoreToBeat ψ θ i = _ at hj
  by_cases h : j = i
  · exact Or.inl (by simpa [h] using hj)
  · simp only [h, ↓reduceIte] at hj
    rcases max_choice 0 (ψ j (θ j)) with h' | h'
    · exact Or.inl (hj.trans h')
    · exact Or.inr ⟨j, h, hj.trans h'⟩

theorem scoreToBeat_update (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) (x : ℝ) :
    scoreToBeat ψ (Function.update θ i x) i = scoreToBeat ψ θ i := by
  unfold scoreToBeat
  congr 1
  funext j
  by_cases h : j = i
  · simp [h]
  · simp [h]

theorem scoreToBeat_measurable {ψ : ι → ℝ → ℝ} (hψ : ∀ i, Measurable (ψ i)) (i : ι) :
    Measurable fun θ : ι → ℝ => scoreToBeat ψ θ i := by
  have e : (fun θ : ι → ℝ => scoreToBeat ψ θ i) = Finset.univ.sup'
      (Finset.univ_nonempty_iff.2 ⟨i⟩) fun j θ => if j = i then 0 else max 0 (ψ j (θ j)) := by
    funext θ
    rw [Finset.sup'_apply, scoreToBeat]
  rw [e]
  refine Finset.measurable_sup' _ fun j _ => ?_
  by_cases h : j = i
  · simp only [h, ↓reduceIte]; exact measurable_const
  · simp only [h, ↓reduceIte]
    exact measurable_const.max ((hψ j).comp (measurable_pi_apply j))

/-- Buyer `i` wins with positive probability iff his score reaches `scoreToBeat`. -/
theorem canonicalAuction_pos_iff {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι} :
    0 < (canonicalAuction lo hi ψ).q θ i ↔ scoreToBeat ψ θ i ≤ ψ i (θ i) := by
  change 0 < winProb 0 _ i ↔ _
  rw [Krishna.PrivateValues.winProb_pos_iff, Krishna.PrivateValues.mem_winners,
    scoreToBeat_le_iff]
  refine and_congr_right fun _ => ⟨fun h j _ => h j, fun h j => ?_⟩
  by_cases hj : j = i
  · rw [hj]
  · exact h j hj

theorem canonicalAuction_eq_one {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι}
    (h : scoreToBeat ψ θ i < ψ i (θ i)) : (canonicalAuction lo hi ψ).q θ i = 1 := by
  have h1 := scoreToBeat_le_iff.1 (le_refl (scoreToBeat ψ θ i))
  exact Krishna.PrivateValues.winProb_of_forall_lt (h1.1.trans h.le)
    fun j hj => (h1.2 j hj).trans_lt h

theorem canonicalAuction_q_mem (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ)
    (i : ι) : (canonicalAuction lo hi ψ).q θ i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Krishna.PrivateValues.winProb_nonneg _ _ _, Krishna.PrivateValues.winProb_le_one _ _ _⟩

theorem canonicalAuction_eq_zero {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι}
    (h : ψ i (θ i) < scoreToBeat ψ θ i) : (canonicalAuction lo hi ψ).q θ i = 0 := by
  by_contra hc
  exact h.not_ge (canonicalAuction_pos_iff.1
    (lt_of_le_of_ne (canonicalAuction_q_mem lo hi ψ θ i).1 (Ne.symm hc)))

/-- The types with which buyer `i` wins with positive probability against `θ`. -/
def winningTypes (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) : Set ℝ :=
  {x | x ∈ Set.Icc (lo i) (hi i) ∧ scoreToBeat ψ θ i ≤ ψ i x}

theorem winningTypes_eq (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) :
    winningTypes lo hi ψ θ i = {x | x ∈ Set.Icc (lo i) (hi i) ∧
      0 < (canonicalAuction lo hi ψ).q (Function.update θ i x) i} := by
  ext x
  refine and_congr_right fun _ => ?_
  rw [canonicalAuction_pos_iff, scoreToBeat_update, Function.update_self]

theorem canonicalAuction_t (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) :
    (canonicalAuction lo hi ψ).t θ i =
      (canonicalAuction lo hi ψ).q θ i * sInf (winningTypes lo hi ψ θ i) := by
  rw [winningTypes_eq]; rfl

theorem winningTypes_update (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) (x : ℝ) :
    winningTypes lo hi ψ (Function.update θ i x) i = winningTypes lo hi ψ θ i := by
  unfold winningTypes; rw [scoreToBeat_update]

variable {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι}

/-- The minimum in Definition 4.3 exists because `ψ_i` is continuous (Börgers, p. 83). -/
theorem winningTypes_isLeast (hψ : IsScore lo hi ψ) (h : (winningTypes lo hi ψ θ i).Nonempty) :
    IsLeast (winningTypes lo hi ψ θ i) (sInf (winningTypes lo hi ψ θ i)) := by
  have h1 : IsClosed (winningTypes lo hi ψ θ i) :=
    (hψ.continuousOn i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  exact (isCompact_Icc.of_isClosed_subset h1 fun _ hx => hx.1).isLeast_sInf h

theorem mem_winningTypes (hθ : θ i ∈ Set.Icc (lo i) (hi i)) :
    θ i ∈ winningTypes lo hi ψ θ i ↔ 0 < (canonicalAuction lo hi ψ).q θ i := by
  rw [canonicalAuction_pos_iff]
  exact and_iff_right hθ

/-! ### The formulas of Definition 4.3 -/

/-- **Definition 4.3** (Börgers, p. 82), the allocation as printed: `1/n` if `ψ_i(θ_i) ≥ 0` and
`ψ_i(θ_i) ≥ ψ_j(θ_j)` for all `j ≠ i`, where `n` is the number of agents with the score
`ψ_i(θ_i)`, and `0` otherwise. -/
theorem definition_4_3_alloc (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) :
    ((0 ≤ ψ i (θ i) ∧ ∀ j, j ≠ i → ψ j (θ j) ≤ ψ i (θ i)) → (canonicalAuction lo hi ψ).q θ i =
        1 / (Finset.univ.filter fun k => ψ k (θ k) = ψ i (θ i)).card) ∧
      (¬(0 ≤ ψ i (θ i) ∧ ∀ j, j ≠ i → ψ j (θ j) ≤ ψ i (θ i)) →
        (canonicalAuction lo hi ψ).q θ i = 0) := by
  rw [← scoreToBeat_le_iff]
  refine ⟨fun h => ?_, fun h => canonicalAuction_eq_zero (not_le.1 h)⟩
  have h1 : i ∈ winners 0 fun j => ψ j (θ j) :=
    Krishna.PrivateValues.winProb_pos_iff.1 (canonicalAuction_pos_iff (lo := lo) (hi := hi).2 h)
  have h2 : (winners 0 fun j => ψ j (θ j)) =
      Finset.univ.filter fun k => ψ k (θ k) = ψ i (θ i) := by
    have h3 := Krishna.PrivateValues.mem_winners.1 h1
    ext k
    rw [Krishna.PrivateValues.mem_winners, Finset.mem_filter]
    constructor
    · exact fun h4 => ⟨Finset.mem_univ k, le_antisymm (h3.2 k) (h4.2 i)⟩
    · rintro ⟨-, h4⟩
      rw [h4]; exact h3
  change winProb 0 _ i = _
  rw [Krishna.PrivateValues.winProb_of_mem h1, h2, one_div]

/-- **Definition 4.3** (Börgers, p. 82), the payment as printed: a buyer who wins with probability
`q_i(θ) > 0` pays `q_i(θ)` times the smallest type with which he would have won with positive
probability, and this minimum exists; a buyer who does not win pays nothing. -/
theorem definition_4_3_pay (hψ : IsScore lo hi ψ) (hθ : IsTypeProfile lo hi θ) (i : ι) :
    (0 < (canonicalAuction lo hi ψ).q θ i → ∃ p, IsLeast {x | x ∈ Set.Icc (lo i) (hi i) ∧
        0 < (canonicalAuction lo hi ψ).q (Function.update θ i x) i} p ∧
        (canonicalAuction lo hi ψ).t θ i = (canonicalAuction lo hi ψ).q θ i * p) ∧
      ((canonicalAuction lo hi ψ).q θ i = 0 → (canonicalAuction lo hi ψ).t θ i = 0) := by
  refine ⟨fun h => ⟨_, ?_, canonicalAuction_t lo hi ψ θ i⟩, fun h => ?_⟩
  · rw [← winningTypes_eq]
    exact winningTypes_isLeast hψ ⟨_, (mem_winningTypes (hθ i)).2 h⟩
  · rw [canonicalAuction_t, h, zero_mul]

/-! ### Proposition 4.4 -/

/-- What buyer `i` gets with the report `z`: nothing below the price, the good for sure above. -/
theorem canonicalAuction_report (hψ : IsScore lo hi ψ) {z : ℝ} (hz : z ∈ Set.Icc (lo i) (hi i)) :
    (z < sInf (winningTypes lo hi ψ θ i) →
        (canonicalAuction lo hi ψ).q (Function.update θ i z) i = 0) ∧
      ((winningTypes lo hi ψ θ i).Nonempty → sInf (winningTypes lo hi ψ θ i) < z →
        (canonicalAuction lo hi ψ).q (Function.update θ i z) i = 1) := by
  constructor
  · intro h
    refine canonicalAuction_eq_zero ?_
    rw [scoreToBeat_update, Function.update_self]
    by_contra hc
    exact h.not_ge (csInf_le ⟨lo i, fun _ hx => hx.1.1⟩ ⟨hz, not_lt.1 hc⟩)
  · intro hne h
    have h1 := (winningTypes_isLeast hψ hne).1
    refine canonicalAuction_eq_one ?_
    rw [scoreToBeat_update, Function.update_self]
    exact h1.2.trans_lt (hψ.strictMono i h1.1 hz h)

/-- The utility of type `x` of buyer `i` from the report `z` is `q_i (x - p)` with the price `p`. -/
theorem canonicalAuction_utility (x z : ℝ) :
    x * (canonicalAuction lo hi ψ).q (Function.update θ i z) i -
        (canonicalAuction lo hi ψ).t (Function.update θ i z) i =
      (canonicalAuction lo hi ψ).q (Function.update θ i z) i *
        (x - sInf (winningTypes lo hi ψ θ i)) := by
  rw [canonicalAuction_t, winningTypes_update]; ring

/-- If buyer `i` cannot win against `θ`, he does not win with any report. -/
theorem canonicalAuction_of_empty (h : ¬(winningTypes lo hi ψ θ i).Nonempty) {z : ℝ}
    (hz : z ∈ Set.Icc (lo i) (hi i)) :
    (canonicalAuction lo hi ψ).q (Function.update θ i z) i = 0 := by
  refine canonicalAuction_eq_zero ?_
  rw [scoreToBeat_update, Function.update_self]
  by_contra hc
  exact h ⟨z, hz, not_lt.1 hc⟩

/-- In a canonical auction truth telling is optimal whatever the others report, and it never gives
a negative utility. -/
theorem canonicalAuction_dominant (hψ : IsScore lo hi ψ) {x z : ℝ}
    (hx : x ∈ Set.Icc (lo i) (hi i)) (hz : z ∈ Set.Icc (lo i) (hi i)) :
    x * (canonicalAuction lo hi ψ).q (Function.update θ i z) i -
        (canonicalAuction lo hi ψ).t (Function.update θ i z) i ≤
      x * (canonicalAuction lo hi ψ).q (Function.update θ i x) i -
        (canonicalAuction lo hi ψ).t (Function.update θ i x) i ∧
    0 ≤ x * (canonicalAuction lo hi ψ).q (Function.update θ i x) i -
        (canonicalAuction lo hi ψ).t (Function.update θ i x) i := by
  rw [canonicalAuction_utility, canonicalAuction_utility]
  by_cases hne : (winningTypes lo hi ψ θ i).Nonempty
  · have hm := canonicalAuction_q_mem lo hi ψ (Function.update θ i z) i
    rcases lt_trichotomy x (sInf (winningTypes lo hi ψ θ i)) with h | h | h
    · rw [(canonicalAuction_report hψ hx).1 h, zero_mul]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos hm.1 (by linarith), le_rfl⟩
    · rw [← h, sub_self, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
    · rw [(canonicalAuction_report hψ hx).2 hne h]
      exact ⟨mul_le_mul_of_nonneg_right hm.2 (by linarith), by linarith⟩
  · rw [canonicalAuction_of_empty hne hz, canonicalAuction_of_empty hne hx]
    simp

/-- The lowest type has utility zero. -/
theorem canonicalAuction_lowest (hθ : IsTypeProfile lo hi θ) (i : ι) :
    expostUtility (canonicalAuction lo hi ψ) (Function.update θ i (lo i)) i = 0 := by
  have hle : lo i ∈ Set.Icc (lo i) (hi i) := ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩
  rw [expostUtility, Function.update_self, canonicalAuction_utility]
  by_cases h : lo i ∈ winningTypes lo hi ψ θ i
  · have : sInf (winningTypes lo hi ψ θ i) = lo i :=
      IsLeast.csInf_eq ⟨h, fun _ hx => hx.1.1⟩
    rw [this, sub_self, mul_zero]
  · rw [canonicalAuction_eq_zero, zero_mul]
    rw [scoreToBeat_update, Function.update_self]
    by_contra hc
    exact h ⟨hle, not_lt.1 hc⟩

omit [Fintype ι] in
/-- Two mechanisms that agree at all possible type vectors have the same properties. -/
theorem dominant_congr {K K' : DirectMechanism ι} (h : ∀ θ, IsTypeProfile lo hi θ → ∀ i,
    K.q θ i = K'.q θ i ∧ K.t θ i = K'.t θ i) (h1 : IsDSIC lo hi K') (h2 : IsExPostIR lo hi K') :
    IsDSIC lo hi K ∧ IsExPostIR lo hi K := by
  constructor
  · intro i θ hθ x hx z hz
    have a := h _ (isTypeProfile_update hθ hx) i
    have b := h _ (isTypeProfile_update hθ hz) i
    rw [a.1, a.2, b.1, b.2]
    exact h1 i θ hθ x hx z hz
  · intro θ hθ i
    rw [expostUtility, (h θ hθ i).1, (h θ hθ i).2]
    exact h2 θ hθ i

theorem canonicalAuction_isDSIC (hψ : IsScore lo hi ψ) :
    IsDSIC lo hi (canonicalAuction lo hi ψ) ∧ IsExPostIR lo hi (canonicalAuction lo hi ψ) := by
  refine ⟨fun i θ _ x hx z hz => (canonicalAuction_dominant hψ hx hz).1, fun θ hθ i => ?_⟩
  have := (canonicalAuction_dominant (θ := θ) hψ (hθ i) (hθ i)).2
  rwa [Function.update_eq_self] at this

/-- **Proposition 4.4** (Börgers, p. 83). Every canonical auction is dominant strategy
incentive-compatible and ex post individually rational. Moreover, for every buyer `i` the lowest
type has utility zero, whatever the types of the others. -/
theorem proposition_4_4 {K : DirectMechanism ι} (hK : IsCanonicalAuction lo hi K) :
    IsDSIC lo hi K ∧ IsExPostIR lo hi K ∧ ∀ i θ, IsTypeProfile lo hi θ →
      expostUtility K (Function.update θ i (lo i)) i = 0 := by
  obtain ⟨ψ, hψ, h⟩ := hK
  have h1 := canonicalAuction_isDSIC hψ
  have h2 := dominant_congr h h1.1 h1.2
  refine ⟨h2.1, h2.2, fun i θ hθ => ?_⟩
  have h3 := h _ (isTypeProfile_update hθ (i := i) ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩) i
  rw [expostUtility, h3.1, h3.2]
  exact canonicalAuction_lowest hθ i

/-! ### The price of a winner -/

/-- Börgers, p. 83, corrected. Suppose that buyer `i` wins with positive probability. His price `p`
is the lowest type with which he would have won with positive probability. It is the lowest type
`lo i`, or the type whose score is zero, or the type at which he would have tied with another buyer.
If he ties, the price is his own type. -/
theorem claim_4_2_price (hψ : IsScore lo hi ψ) (hθ : IsTypeProfile lo hi θ)
    (hw : 0 < (canonicalAuction lo hi ψ).q θ i) :
    ∃ p ∈ Set.Icc (lo i) (θ i),
      (canonicalAuction lo hi ψ).t θ i = (canonicalAuction lo hi ψ).q θ i * p ∧
      (p = lo i ∨ ψ i p = 0 ∨ ∃ j, j ≠ i ∧ ψ j (θ j) = ψ i p) ∧
      ((∃ j, j ≠ i ∧ ψ j (θ j) = ψ i (θ i)) → p = θ i) := by
  have hmem := (mem_winningTypes (ψ := ψ) (hθ i)).2 hw
  have hl := winningTypes_isLeast hψ ⟨_, hmem⟩
  set p := sInf (winningTypes lo hi ψ θ i)
  have hple := hl.2 hmem
  refine ⟨p, ⟨hl.1.1.1, hple⟩, canonicalAuction_t lo hi ψ θ i, ?_, ?_⟩
  · by_cases h0 : p = lo i
    · exact Or.inl h0
    refine Or.inr ?_
    have hlo : lo i ∈ Set.Icc (lo i) (hi i) := ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩
    have h1 : ψ i (lo i) < scoreToBeat ψ θ i := by
      by_contra hc
      exact h0 (le_antisymm (hl.2 ⟨hlo, not_lt.1 hc⟩) hl.1.1.1)
    have h2 : scoreToBeat ψ θ i ∈ Set.Icc (ψ i (lo i)) (ψ i p) := ⟨h1.le, hl.1.2⟩
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hl.1.1.1
      ((hψ.continuousOn i).mono (Set.Icc_subset_Icc_right hl.1.1.2)) h2
    have h3 : x = p := le_antisymm hx.2 (hl.2 ⟨⟨hx.1, hx.2.trans hl.1.1.2⟩, hxe.ge⟩)
    rw [h3] at hxe
    rcases scoreToBeat_eq ψ θ i with h4 | ⟨j, hj, h4⟩
    · exact Or.inl (hxe.trans h4)
    · exact Or.inr ⟨j, hj, (hxe.trans h4).symm⟩
  · rintro ⟨j, hj, hjt⟩
    refine le_antisymm hple (not_lt.1 fun hlt => ?_)
    have h1 := hψ.strictMono i hl.1.1 (hθ i) hlt
    have h2 := (scoreToBeat_le_iff.1 hl.1.2).2 j hj
    linarith

/-- Börgers, proof of Proposition 4.4 (p. 83), corrected. A buyer who wins with probability one has
a nonnegative utility; it is positive iff his type is above his payment. -/
theorem claim_4_2_winner_utility (hψ : IsScore lo hi ψ) (hθ : IsTypeProfile lo hi θ)
    (hw : (canonicalAuction lo hi ψ).q θ i = 1) :
    0 ≤ expostUtility (canonicalAuction lo hi ψ) θ i ∧
      (0 < expostUtility (canonicalAuction lo hi ψ) θ i ↔
        (canonicalAuction lo hi ψ).t θ i < θ i) := by
  refine ⟨(canonicalAuction_isDSIC hψ).2 θ hθ i, ?_⟩
  rw [expostUtility, hw, mul_one, sub_pos]

/-- The scores `ψ_i(x) = x - 1/2`, with which the good is sold only to a type of at least `1/2`. -/
noncomputable def halfScore : Fin 2 → ℝ → ℝ := fun _ x => x - 1 / 2

theorem halfScore_isScore : IsScore (fun _ => 0) (fun _ => 1) halfScore :=
  ⟨fun _ _ _ _ _ h => sub_lt_sub_right h _,
    fun _ => (continuous_id.sub continuous_const).continuousOn⟩

/-- With the scores `halfScore` a buyer with a type of at least `1/2` who faces the type `0` wins
with probability one and pays `1/2`. -/
theorem halfScore_auction {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).q ![x, 0] 0 = 1 ∧
      (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).t ![x, 0] 0 = 1 / 2 := by
  have h1 : (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).q ![x, 0] 0 = 1 := by
    refine Krishna.PrivateValues.winProb_of_forall_lt ?_ fun j hj => ?_
    · simp only [halfScore, Matrix.cons_val_zero]; linarith [hx.1]
    · rw [Fin.eq_one_of_ne_zero j hj]
      simp only [halfScore, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [hx.1]
  have hθ : IsTypeProfile (fun _ => 0) (fun _ => 1) ![x, 0] := fun j => by
    fin_cases j
    · exact ⟨by simpa using (by linarith [hx.1] : 0 ≤ x), by simpa using hx.2⟩
    · simp
  have h2 : scoreToBeat halfScore ![x, 0] 0 = 0 := by
    refine le_antisymm (scoreToBeat_le_iff.2 ⟨le_rfl, fun j hj => ?_⟩)
      (scoreToBeat_le_iff.1 le_rfl).1
    rw [Fin.eq_one_of_ne_zero j hj]
    simp [halfScore]
  refine ⟨h1, ?_⟩
  rw [canonicalAuction_t, h1, one_mul]
  refine IsLeast.csInf_eq ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, fun y hy => ?_⟩
  · rw [h2]; simp [halfScore]
  · have := hy.2
    rw [h2] at this
    simp only [halfScore] at this
    linarith

/-- **The description of the price on p. 83 is incomplete**: a winner with probability one need not
pay the type with which he would have tied, or the lowest type if there is no such type. With
types in `[0, 1]` and `ψ_i(x) = x - 1/2` the type `1` who faces the type `0` pays `1/2`, but with
the type `1/2` he would have won for sure. -/
theorem claim_4_2_price_printed_false :
    IsScore (fun _ => 0) (fun _ => 1) halfScore ∧
      IsTypeProfile (fun _ => (0 : ℝ)) (fun _ => 1) ![1, 0] ∧
      (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).q ![1, 0] 0 = 1 ∧
      (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).t ![1, 0] 0 = 1 / 2 ∧
      ∀ j, j ≠ 0 → halfScore j ((![1, 0] : Fin 2 → ℝ) j) ≠ halfScore 0 (1 / 2) := by
  have h := halfScore_auction (x := 1) ⟨by norm_num, le_rfl⟩
  refine ⟨halfScore_isScore, fun j => by fin_cases j <;> simp, h.1, h.2, fun j hj => ?_⟩
  rw [Fin.eq_one_of_ne_zero j hj]
  simp [halfScore]

/-- **The strict inequality in the proof of Proposition 4.4 (p. 83) is false**: a buyer who wins
with probability one can have utility zero. With types in `[0, 1]` and `ψ_i(x) = x - 1/2` the type
`1/2` who faces the type `0` wins for sure and pays `1/2`. -/
theorem claim_4_2_winner_utility_printed_false :
    (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).q ![1 / 2, 0] 0 = 1 ∧
      expostUtility (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore) ![1 / 2, 0] 0 = 0 := by
  have h := halfScore_auction (x := 1 / 2) ⟨le_rfl, by norm_num⟩
  refine ⟨h.1, ?_⟩
  rw [expostUtility, h.1, h.2]
  simp

/-! ### Auctions that are not canonical -/

/-- Buyer `0` gets the good iff the sum of the two reports is at least `1`, and then he pays one
minus the report of buyer `1`. Buyer `1` never gets the good and pays nothing. -/
noncomputable def sumAuction : DirectMechanism (Fin 2) where
  q θ i := if i = 0 ∧ 1 ≤ θ 0 + θ 1 then 1 else 0
  t θ i := if i = 0 ∧ 1 ≤ θ 0 + θ 1 then 1 - θ 1 else 0

/-- Börgers, p. 81: canonical auctions are not the only dominant strategy incentive-compatible and
ex post individually rational mechanisms. For types in `[0, 1]` the mechanism `sumAuction` is a
counterexample that is deterministic, in which losers pay nothing, and in which the lowest types
have utility zero. -/
theorem claim_4_2_not_all_canonical :
    IsDSIC (fun _ => 0) (fun _ => 1) sumAuction ∧
      IsExPostIR (fun _ => 0) (fun _ => 1) sumAuction ∧
      (∀ θ i, sumAuction.q θ i = 0 ∨ sumAuction.q θ i = 1) ∧
      (∀ θ, sumAuction.q θ ∈ saleAlloc (Fin 2)) ∧
      (∀ θ i, sumAuction.q θ i = 0 → sumAuction.t θ i = 0) ∧
      (∀ i θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
        expostUtility sumAuction (Function.update θ i 0) i = 0) ∧
      ¬IsCanonicalAuction (fun _ => 0) (fun _ => 1) sumAuction := by
  have hq : ∀ θ i, sumAuction.q θ i = 0 ∨ sumAuction.q θ i = 1 := fun θ i => by
    simp only [sumAuction]; split_ifs <;> simp
  refine ⟨fun i θ _ x _ z _ => ?_, fun θ _ i => ?_, hq, fun θ => ⟨fun i => ?_, ?_⟩,
    fun θ i h => ?_, fun i θ hθ => ?_, ?_⟩
  · fin_cases i
    · simp only [sumAuction, Fin.zero_eta, true_and, Function.update_self, ne_eq, one_ne_zero,
        not_false_eq_true, Function.update_of_ne]
      split_ifs <;> linarith
    · simp [sumAuction]
  · simp only [expostUtility, sumAuction]
    split_ifs with h
    · rw [h.1]; linarith [h.2]
    · simp
  · rcases hq θ i with h | h <;> rw [h]
    exact zero_le_one
  · rw [Fin.sum_univ_two]
    simp only [sumAuction]
    split_ifs <;> simp_all
  · simp only [sumAuction] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  · fin_cases i
    · have h1 : θ 1 ≤ 1 := (hθ 1).2
      simp only [expostUtility, sumAuction, Fin.zero_eta, true_and, Function.update_self, ne_eq,
        one_ne_zero, not_false_eq_true, Function.update_of_ne, zero_add, zero_mul, zero_sub]
      split_ifs <;> linarith
    · simp [expostUtility, sumAuction]
  · rintro ⟨ψ, hψ, h⟩
    have hp : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        IsTypeProfile (fun _ => (0 : ℝ)) (fun _ => 1) ![x, y] := fun x y hx hy j => by
      fin_cases j
      · simpa using hx
      · simpa using hy
    have h2 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h4 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e1 := (h _ (hp _ _ h2 h2) 0).1
    have e2 := (h _ (hp _ _ h2 h4) 0).1
    have e3 : sumAuction.q ![1 / 2, 1 / 2] 0 = 1 := by simp [sumAuction]; norm_num
    have e4 : sumAuction.q ![1 / 2, 1 / 4] 0 = 0 := by simp [sumAuction]; norm_num
    rw [e3] at e1
    rw [e4] at e2
    have w1 := scoreToBeat_le_iff.1 (canonicalAuction_pos_iff.1 (e1 ▸ one_pos))
    refine absurd e2 (ne_of_lt (canonicalAuction_pos_iff.2 (scoreToBeat_le_iff.2
      ⟨by simpa using w1.1, fun j hj => ?_⟩)))
    rw [Fin.eq_one_of_ne_zero j hj]
    have w2 := w1.2 1 one_ne_zero
    have w3 := hψ.strictMono 1 h4 h2 (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at w2 ⊢
    linarith

end Borgers.DominantExamples
