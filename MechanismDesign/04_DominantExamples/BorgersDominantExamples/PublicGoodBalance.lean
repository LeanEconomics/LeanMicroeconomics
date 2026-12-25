/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantExamples.PublicGoodMechanisms

/-!
# Exact budget balance for a public good

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.3.5 (pp. 88-90).

* `fixedShares τ`: the good is produced iff every agent `i` has a value of at least `τ_i`, and then
  agent `i` pays `τ_i`. `fixedShares_facts`: for every number of agents these mechanisms are
  dominant strategy incentive-compatible, ex post individually rational, and exactly budget balanced
  if `∑ τ_i` is the cost.
* `proposition_4_8`: with two agents, and a closed set of type vectors at which the good is
  produced, there are no others. The proof shows first that the payments are the same at all type
  vectors at which the good is produced (`claim_4_3_constant_payments`).
* `claim_4_3_closed_needed`: without closedness the proposition is false.
* `claim_4_3_cutoff_payment`: when the payment of an agent is his cutoff. The proof on p. 89 uses
  this under the condition `θ̂_i > 0`; the correct condition is that the cutoff is above the lowest
  type (`claim_4_3_cutoff_payment_printed_false`). The proposition itself is true as printed.
* `claim_4_3_pledges`: the indirect implementation in which every agent is asked for a pledge.
* `claim_4_3_steg`: Steg's example (p. 90) of a mechanism for three agents that is not of the form
  of Proposition 4.8 (called Proposition 4.5 on p. 90). It needs `b < 2 hi`; if `b ≥ 2 hi` the
  mechanism has this form (`claim_4_3_steg_degenerate`).
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism PublicMechanism)

variable {ι : Type*}

/-! ### Fixed cost shares -/

open Classical in
/-- The mechanism of Proposition 4.8 (Börgers, p. 88), for any number of agents: the good is
produced iff `θ_i ≥ τ_i` for all agents, and then every agent pays his share `τ_i`. -/
noncomputable def fixedShares (τ : ι → ℝ) : PublicMechanism ι where
  q θ := if ∀ i, τ i ≤ θ i then 1 else 0
  t θ i := if ∀ i, τ i ≤ θ i then τ i else 0

theorem fixedShares_of_le {τ θ : ι → ℝ} (h : ∀ i, τ i ≤ θ i) :
    (fixedShares τ).q θ = 1 ∧ ∀ i, (fixedShares τ).t θ i = τ i := by
  simp [fixedShares, h]

theorem fixedShares_of_not {τ θ : ι → ℝ} (h : ¬∀ i, τ i ≤ θ i) :
    (fixedShares τ).q θ = 0 ∧ ∀ i, (fixedShares τ).t θ i = 0 := by
  simp only [fixedShares, h, ↓reduceIte, implies_true, and_self]

/-- The displayed formulas of Proposition 4.8. -/
theorem agreesOn_fixedShares_iff {lo hi : ι → ℝ} {M : PublicMechanism ι} {τ : ι → ℝ} :
    AgreesOn lo hi M (fixedShares τ) ↔ ∀ θ, IsTypeProfile lo hi θ →
      ((∀ i, τ i ≤ θ i) → M.q θ = 1 ∧ ∀ i, M.t θ i = τ i) ∧
        (¬(∀ i, τ i ≤ θ i) → M.q θ = 0 ∧ ∀ i, M.t θ i = 0) := by
  refine forall₂_congr fun θ _ => ?_
  by_cases h : ∀ i, τ i ≤ θ i
  · rw [(fixedShares_of_le h).1]
    simp only [(fixedShares_of_le h).2]
    exact ⟨fun h' => ⟨fun _ => h', fun h'' => absurd h h''⟩, fun h' => h'.1 h⟩
  · rw [(fixedShares_of_not h).1]
    simp only [(fixedShares_of_not h).2]
    exact ⟨fun h' => ⟨fun h'' => absurd h'' h, fun _ => h'⟩, fun h' => h'.2 h⟩

theorem fixedShares_zeroOne (lo hi τ : ι → ℝ) : IsZeroOne lo hi (fixedShares τ) := fun θ _ => by
  by_cases h : ∀ i, τ i ≤ θ i
  · exact Or.inr (fixedShares_of_le h).1
  · exact Or.inl (fixedShares_of_not h).1

/-- The utility of agent `i` with value `x` who reports `z`, in a mechanism with fixed shares. -/
theorem fixedShares_dominant [DecidableEq ι] (τ θ : ι → ℝ) (i : ι) (x z : ℝ) :
    x * (fixedShares τ).q (Function.update θ i z) - (fixedShares τ).t (Function.update θ i z) i ≤
      x * (fixedShares τ).q (Function.update θ i x) -
        (fixedShares τ).t (Function.update θ i x) i ∧
    0 ≤ x * (fixedShares τ).q (Function.update θ i x) -
        (fixedShares τ).t (Function.update θ i x) i := by
  have key : ∀ w, (∀ j, τ j ≤ Function.update θ i w j) ↔
      τ i ≤ w ∧ ∀ j, j ≠ i → τ j ≤ θ j := fun w => by
    constructor
    · intro h
      exact ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h1
      · simpa [hj] using h2 j hj
  by_cases hx : ∀ j, τ j ≤ Function.update θ i x j <;>
    by_cases hz : ∀ j, τ j ≤ Function.update θ i z j
  · rw [(fixedShares_of_le hx).1, (fixedShares_of_le hx).2, (fixedShares_of_le hz).1,
      (fixedShares_of_le hz).2]
    exact ⟨le_rfl, by linarith [((key x).1 hx).1]⟩
  · rw [(fixedShares_of_le hx).1, (fixedShares_of_le hx).2, (fixedShares_of_not hz).1,
      (fixedShares_of_not hz).2]
    constructor <;> linarith [((key x).1 hx).1]
  · rw [(fixedShares_of_not hx).1, (fixedShares_of_not hx).2, (fixedShares_of_le hz).1,
      (fixedShares_of_le hz).2]
    have : x < τ i := not_le.1 fun h => hx ((key x).2 ⟨h, ((key z).1 hz).2⟩)
    constructor <;> linarith
  · rw [(fixedShares_of_not hx).1, (fixedShares_of_not hx).2, (fixedShares_of_not hz).1,
      (fixedShares_of_not hz).2]
    simp

/-- For every number of agents, a mechanism with fixed cost shares is dominant strategy
incentive-compatible, ex post individually rational, and exactly budget balanced if the shares add
up to the cost. The good is produced on a closed set of type vectors. -/
theorem fixedShares_facts [Fintype ι] [DecidableEq ι] (lo hi : ι → ℝ) {τ : ι → ℝ} {c : ℝ}
    (hτ : ∑ i, τ i = c) :
    IsDSIC lo hi (fixedShares τ).toDirect ∧ IsExPostIR lo hi (fixedShares τ).toDirect ∧
      IsExactlyBalanced lo hi (fixedShares τ).toDirect (fun θ => c * (fixedShares τ).q θ) ∧
      IsClosed {θ | IsTypeProfile lo hi θ ∧ (fixedShares τ).q θ = 1} := by
  refine ⟨fun i θ _ x _ z _ => (fixedShares_dominant τ θ i x z).1, fun θ _ i => ?_,
    fun θ _ => ?_, ?_⟩
  · have := (fixedShares_dominant τ θ i (θ i) (θ i)).2
    rwa [Function.update_eq_self] at this
  · change ∑ i, (fixedShares τ).t θ i = c * (fixedShares τ).q θ
    by_cases h : ∀ i, τ i ≤ θ i
    · simp only [(fixedShares_of_le h).1, (fixedShares_of_le h).2, hτ, mul_one]
    · simp only [(fixedShares_of_not h).1, (fixedShares_of_not h).2, Finset.sum_const_zero,
        mul_zero]
  · have e : {θ : ι → ℝ | IsTypeProfile lo hi θ ∧ (fixedShares τ).q θ = 1} =
        (Set.univ.pi fun i => Set.Icc (lo i) (hi i)) ∩ Set.univ.pi fun i => Set.Ici (τ i) := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Ici]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => (fixedShares_of_le h).1⟩
      by_contra hc
      rw [(fixedShares_of_not hc).1] at h
      exact zero_ne_one h
    rw [e]
    exact (isClosed_set_pi fun _ _ => isClosed_Icc).inter (isClosed_set_pi fun _ _ => isClosed_Ici)

/-! ### Two agents -/

variable {lo hi : Fin 2 → ℝ} {M : PublicMechanism (Fin 2)} {c : ℝ}

/-- If the good is produced at `θ`, it is produced when the value of agent `i` is raised to its
maximum, and agent `i` pays the same. -/
theorem raise_type {ι : Type*} [DecidableEq ι] {lo hi : ι → ℝ} {M : PublicMechanism ι}
    (hM : IsZeroOne lo hi M) (h : IsDSIC lo hi M.toDirect) {θ : ι → ℝ}
    (hθ : IsTypeProfile lo hi θ) (h1 : M.q θ = 1) (i : ι) :
    IsTypeProfile lo hi (Function.update θ i (hi i)) ∧ M.q (Function.update θ i (hi i)) = 1 ∧
      M.t (Function.update θ i (hi i)) i = M.t θ i := by
  have hh : hi i ∈ Set.Icc (lo i) (hi i) := ⟨(hθ i).1.trans (hθ i).2, le_rfl⟩
  have h2 := (proposition_4_2.1 h i θ hθ).1 (hθ i) hh (hθ i).2
  have h3 := isTypeProfile_update hθ hh
  have h4 : M.q (Function.update θ i (θ i)) ≤ M.q (Function.update θ i (hi i)) := h2
  rw [Function.update_eq_self, h1] at h4
  have h5 : M.q (Function.update θ i (hi i)) = 1 := (hM _ h3).resolve_left fun h6 => by
    rw [h6] at h4; exact absurd h4 (by norm_num)
  refine ⟨h3, h5, ?_⟩
  have h6 := h.payment_eq hθ hh (hθ i) (by
    change M.q _ = M.q _
    rw [Function.update_eq_self, h1, h5])
  rwa [Function.update_eq_self] at h6

/-- Ex post budget balance and individual rationality: nobody pays if the good is not produced. -/
theorem no_payment {ι : Type*} [Fintype ι] {lo hi : ι → ℝ} {M : PublicMechanism ι} {c : ℝ}
    (hI : IsExPostIR lo hi M.toDirect)
    (hB : IsExactlyBalanced lo hi M.toDirect fun θ => c * M.q θ) {θ : ι → ℝ}
    (hθ : IsTypeProfile lo hi θ) (h0 : M.q θ = 0) (i : ι) : M.t θ i = 0 := by
  have h1 : ∀ i ∈ Finset.univ, M.t θ i ≤ 0 := fun i _ => by
    have h2 : 0 ≤ θ i * M.q θ - M.t θ i := hI θ hθ i
    rw [h0] at h2; linarith
  have h2 : ∑ i, M.t θ i = 0 := by
    have : ∑ i, M.t θ i = c * M.q θ := hB θ hθ
    rw [this, h0, mul_zero]
  exact (Finset.sum_eq_zero_iff_of_nonpos h1).1 h2 i (Finset.mem_univ i)

/-- With two agents, dominant strategy incentive compatibility and exact budget balance make the
payments independent of the types, as long as the good is produced: they are the payments of the
highest types. -/
theorem claim_4_3_constant_payments (hM : IsZeroOne lo hi M) (h : IsDSIC lo hi M.toDirect)
    (hB : IsExactlyBalanced lo hi M.toDirect fun θ => c * M.q θ) {θ : Fin 2 → ℝ}
    (hθ : IsTypeProfile lo hi θ) (h1 : M.q θ = 1) :
    M.q hi = 1 ∧ ∀ i, M.t θ i = M.t hi i := by
  have hs : ∀ η, IsTypeProfile lo hi η → M.q η = 1 → M.t η 0 + M.t η 1 = c := fun η hη hq => by
    have h2 : ∑ i, M.t η i = c * M.q η := hB η hη
    rwa [Fin.sum_univ_two, hq, mul_one] at h2
  obtain ⟨a1, a2, a3⟩ := raise_type hM h hθ h1 0
  obtain ⟨b1, b2, b3⟩ := raise_type hM h hθ h1 1
  obtain ⟨-, c2, c3⟩ := raise_type hM h a1 a2 1
  obtain ⟨-, -, d3⟩ := raise_type hM h b1 b2 0
  have e1 : Function.update (Function.update θ 0 (hi 0)) 1 (hi 1) = hi := by
    funext j; fin_cases j <;> simp
  have e2 : Function.update (Function.update θ 1 (hi 1)) 0 (hi 0) = hi := by
    funext j; fin_cases j <;> simp
  rw [e1] at c2 c3
  rw [e2] at d3
  have s1 := hs _ hθ h1
  have s2 := hs _ a1 a2
  have s3 := hs _ b1 b2
  refine ⟨c2, fun i => ?_⟩
  fin_cases i
  · change M.t θ 0 = M.t hi 0; linarith
  · change M.t θ 1 = M.t hi 1; linarith

/-- **Proposition 4.8** (Börgers, pp. 88-90). Suppose that there are two agents and that the set of
type vectors at which the public good is produced is closed. A deterministic direct mechanism is
dominant strategy incentive-compatible, ex post individually rational and exactly budget balanced
iff there are `τ_1 + τ_2 = c` such that the good is produced, and the agents pay `τ_1` and `τ_2`, if
`θ_1 ≥ τ_1` and `θ_2 ≥ τ_2`, and otherwise the good is not produced and nobody pays. -/
theorem proposition_4_8 (hle : ∀ i, lo i ≤ hi i) (hM : IsZeroOne lo hi M)
    (hcl : IsClosed {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1}) :
    (IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect ∧
        IsExactlyBalanced lo hi M.toDirect fun θ => c * M.q θ) ↔
      ∃ τ : Fin 2 → ℝ, τ 0 + τ 1 = c ∧ ∀ θ, IsTypeProfile lo hi θ →
        ((∀ i, τ i ≤ θ i) → M.q θ = 1 ∧ ∀ i, M.t θ i = τ i) ∧
          (¬(∀ i, τ i ≤ θ i) → M.q θ = 0 ∧ ∀ i, M.t θ i = 0) := by
  refine Iff.trans ?_ (exists_congr fun τ => and_congr_right fun _ => agreesOn_fixedShares_iff)
  constructor
  · rintro ⟨h, hI, hB⟩
    by_cases hne : ∃ θ, IsTypeProfile lo hi θ ∧ M.q θ = 1
    · obtain ⟨θ₀, hθ₀, hq₀⟩ := hne
      have hhi : IsTypeProfile lo hi hi := fun i => ⟨hle i, le_rfl⟩
      have h1 := (claim_4_3_constant_payments hM h hB hθ₀ hq₀).1
      have hc := fun θ hθ hq => (claim_4_3_constant_payments (θ := θ) hM h hB hθ hq).2
      -- the good is produced if every value is above the payment or maximal
      have key : ∀ θ, IsTypeProfile lo hi θ → (∀ i, M.t hi i < θ i ∨ θ i = hi i) →
          M.q θ = 1 := by
        intro θ hθ hθ'
        by_contra hq
        have hq0 := (hM θ hθ).resolve_right hq
        have ha := isTypeProfile_update hθ (i := 0) ⟨hle 0, le_rfl⟩
        have step : ∀ η, IsTypeProfile lo hi η → M.q η = 0 → ∀ i,
            M.q (Function.update η i (hi i)) = 1 → η i ≤ M.t hi i := by
          intro η hη hη0 i hη1
          have h2 := h.report_le hη i ⟨hle i, le_rfl⟩
          have h3 := hc _ (isTypeProfile_update hη ⟨hle i, le_rfl⟩) hη1 i
          change η i * M.q _ - M.t _ i ≤ η i * M.q η - M.t η i at h2
          rw [hη1, hη0, no_payment hI hB hη hη0, h3] at h2
          linarith
        rcases hM _ ha with h2 | h2
        · have e : Function.update (Function.update θ 0 (hi 0)) 1 (hi 1) = hi := by
            funext j; fin_cases j <;> simp
          have h3 := step _ ha h2 1 (by rw [e]; exact h1)
          rw [Function.update_of_ne one_ne_zero] at h3
          have h4 := (hθ' 1).resolve_left h3.not_gt
          have e' : Function.update θ 0 (hi 0) = hi := by
            funext j; fin_cases j
            · simp
            · simpa using h4
          rw [e', h1] at h2
          exact one_ne_zero h2
        · have h3 := step θ hθ hq0 0 h2
          have h4 := (hθ' 0).resolve_left h3.not_gt
          rw [← h4, Function.update_eq_self] at h2
          exact hq h2
      refine ⟨M.t hi, ?_, agreesOn_fixedShares_iff.2 fun θ hθ => ?_⟩
      · have h2 : ∑ i, M.t hi i = c * M.q hi := hB hi hhi
        rwa [Fin.sum_univ_two, h1, mul_one] at h2
      · have hprod : (∀ i, M.t hi i ≤ θ i) → M.q θ = 1 := by
          intro hle'
          set s : ℕ → Fin 2 → ℝ := fun n i => θ i + 1 / ((n : ℝ) + 1) * (hi i - θ i)
          have hs : Tendsto s atTop (𝓝 θ) := by
            refine tendsto_pi_nhds.2 fun i => ?_
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (hi i - θ i)
            simpa [s] using this.const_add (θ i)
          have hmem : ∀ n, s n ∈ {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1} := by
            intro n
            have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            have hp1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
            have h2 : ∀ i, 0 ≤ 1 / ((n : ℝ) + 1) * (hi i - θ i) := fun i =>
              mul_nonneg hp.le (sub_nonneg.2 (hθ i).2)
            have h3 : ∀ i, 1 / ((n : ℝ) + 1) * (hi i - θ i) ≤ hi i - θ i := fun i =>
              mul_le_of_le_one_left (sub_nonneg.2 (hθ i).2) hp1
            have h4 : IsTypeProfile lo hi (s n) := fun i =>
              ⟨(hθ i).1.trans (le_add_of_nonneg_right (h2 i)), by
                change θ i + _ ≤ _; linarith [h3 i]⟩
            refine ⟨h4, key _ h4 fun i => ?_⟩
            rcases (hθ i).2.eq_or_lt with h5 | h5
            · right; change θ i + _ = _; rw [h5]; ring
            · left
              have := mul_pos hp (sub_pos.2 h5)
              change _ < θ i + _
              linarith [hle' i]
          exact (hcl.mem_of_tendsto hs (Eventually.of_forall hmem)).2
        refine ⟨fun h2 => ⟨hprod h2, hc θ hθ (hprod h2)⟩, fun h2 => ?_⟩
        have h3 : M.q θ = 0 := (hM θ hθ).resolve_right fun h3 => h2 fun i => by
          have h4 : 0 ≤ θ i * M.q θ - M.t θ i := hI θ hθ i
          rw [h3, hc θ hθ h3 i] at h4
          linarith
        exact ⟨h3, no_payment hI hB hθ h3⟩
    · push Not at hne
      refine ⟨![hi 0 + 1, c - (hi 0 + 1)], by simp, agreesOn_fixedShares_iff.2 fun θ hθ => ?_⟩
      have h0 := (hM θ hθ).resolve_right (hne θ hθ)
      refine ⟨fun h2 => ?_, fun _ => ⟨h0, no_payment hI hB hθ h0⟩⟩
      have h3 := h2 0
      simp only [Matrix.cons_val_zero] at h3
      linarith [(hθ 0).2]
  · rintro ⟨τ, hτ, hag⟩
    obtain ⟨h1, h2, h3, -⟩ := fixedShares_facts lo hi (τ := τ) (c := c) (by
      rw [Fin.sum_univ_two, hτ])
    obtain ⟨h4, h5⟩ := hag.dominant h1 h2
    refine ⟨h4, h5, fun θ hθ => ?_⟩
    have h6 : ∑ i, (fixedShares τ).t θ i = c * (fixedShares τ).q θ := h3 θ hθ
    change ∑ i, M.t θ i = c * M.q θ
    rw [(hag θ hθ).1, ← h6]
    exact Finset.sum_congr rfl fun i _ => (hag θ hθ).2 i

/-- The mechanism that produces the good iff both values are above `1/2` and then charges `1/2`. -/
noncomputable def openShares : PublicMechanism (Fin 2) where
  q θ := if 1 / 2 < θ 0 ∧ 1 / 2 < θ 1 then 1 else 0
  t θ _ := if 1 / 2 < θ 0 ∧ 1 / 2 < θ 1 then 1 / 2 else 0

/-- The assumption of Proposition 4.8 that the good is produced on a closed set cannot be dropped:
for types in `[0, 1]` and the cost `1` the mechanism `openShares` has the three properties, but it
is not of the form of the proposition. -/
theorem claim_4_3_closed_needed :
    IsZeroOne (fun _ => 0) (fun _ => 1) openShares ∧
      IsDSIC (fun _ => 0) (fun _ => 1) openShares.toDirect ∧
      IsExPostIR (fun _ => 0) (fun _ => 1) openShares.toDirect ∧
      IsExactlyBalanced (fun _ => 0) (fun _ => 1) openShares.toDirect
        (fun θ => 1 * openShares.q θ) ∧
      ¬∃ τ, AgreesOn (fun _ => 0) (fun _ => 1) openShares (fixedShares τ) := by
  refine ⟨fun θ _ => ?_, fun i θ _ x _ z _ => ?_, fun θ _ i => ?_, fun θ _ => ?_, ?_⟩
  · simp only [openShares]; split_ifs <;> simp
  · fin_cases i <;> simp only [openShares, PublicMechanism.toDirect, Fin.zero_eta, Fin.mk_one,
      Function.update_self, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true,
      Function.update_of_ne] <;> split_ifs with h1 h2 h2 <;> first
        | linarith
        | linarith [h1.1, h1.2]
        | (rcases not_and_or.1 h2 with h3 | h3
           · linarith [h1.1, h1.2]
           · linarith [h1.1, h1.2])
  · change 0 ≤ θ i * openShares.q θ - openShares.t θ i
    simp only [openShares]
    split_ifs with h
    · fin_cases i
      · change 0 ≤ θ 0 * 1 - 1 / 2; linarith [h.1]
      · change 0 ≤ θ 1 * 1 - 1 / 2; linarith [h.2]
    · simp
  · change ∑ i, openShares.t θ i = 1 * openShares.q θ
    rw [Fin.sum_univ_two]
    simp only [openShares]
    split_ifs <;> norm_num
  · rintro ⟨τ, h⟩
    rw [agreesOn_fixedShares_iff] at h
    have p1 : IsTypeProfile (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 1) fun _ => 1 := fun _ =>
      ⟨zero_le_one, le_rfl⟩
    have p2 : IsTypeProfile (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 1) fun _ => 1 / 2 := fun _ =>
      ⟨by norm_num, by norm_num⟩
    have q1 : openShares.q (fun _ => 1) = 1 := by simp [openShares]; norm_num
    have q2 : openShares.q (fun _ => 1 / 2) = 0 := by simp [openShares]
    have h1 : ∀ i, τ i ≤ 1 := by
      by_contra hc
      rw [((h _ p1).2 hc).1] at q1
      exact zero_ne_one q1
    have h2 : ∀ i, τ i = 1 / 2 := fun i => by
      rw [← ((h _ p1).1 h1).2 i]
      simp [openShares]; norm_num
    have h3 := ((h _ p2).1 fun i => (h2 i).le).1
    rw [q2] at h3
    exact zero_ne_one h3

/-! ### Payments and cutoffs -/

/-- The step "the payment of each agent `i` must be `θ̂_i` whenever the public good is produced"
of the proof of Proposition 4.8 (Börgers, p. 89), corrected and for any number of agents. In a
dominant strategy incentive-compatible deterministic mechanism let `p` be the lowest type of agent
`i` with which the good is produced, given the types of the others, and suppose that `p` is above
the lowest type `lo i`. If agent `i` pays nothing when the good is not produced, he pays `p` when it
is produced. -/
theorem claim_4_3_cutoff_payment [DecidableEq ι] {lo hi : ι → ℝ} {M : PublicMechanism ι}
    (hM : IsZeroOne lo hi M) (h : IsDSIC lo hi M.toDirect) {θ : ι → ℝ}
    (hθ : IsTypeProfile lo hi θ) {i : ι} {p : ℝ}
    (hp : IsLeast {x | x ∈ Set.Icc (lo i) (hi i) ∧ M.q (Function.update θ i x) = 1} p)
    (hlo : lo i < p) (h0 : M.t (Function.update θ i (lo i)) i = 0) (h1 : M.q θ = 1) :
    M.t θ i = p := by
  have hq0 : ∀ y ∈ Set.Icc (lo i) (hi i), y < p → M.q (Function.update θ i y) = 0 :=
    fun y hy hlt => (hM _ (isTypeProfile_update hθ hy)).resolve_right fun h2 =>
      hlt.not_ge (hp.2 ⟨hy, h2⟩)
  have hl : lo i ∈ Set.Icc (lo i) (hi i) := ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩
  have ht : M.t θ i = M.t (Function.update θ i p) i := by
    have := h.payment_eq hθ (hθ i) hp.1.1 (by
      change M.q _ = M.q _
      rw [Function.update_eq_self, h1, hp.1.2])
    rwa [Function.update_eq_self] at this
  rw [ht]
  refine le_antisymm ?_ (le_of_forall_lt fun y hy => ?_)
  · have h2 := h i θ hθ p hp.1.1 _ hl
    change p * M.q _ - M.t _ i ≤ p * M.q _ - M.t _ i at h2
    rw [hq0 _ hl hlo, h0, hp.1.2] at h2
    linarith
  · obtain ⟨y', h3, h4⟩ := exists_between (max_lt hy hlo)
    have hy' : y' ∈ Set.Icc (lo i) (hi i) :=
      ⟨(le_max_right _ _).trans h3.le, h4.le.trans hp.1.1.2⟩
    have h5 := h i θ hθ y' hy' p hp.1.1
    have h6 : M.t (Function.update θ i y') i = 0 := by
      rw [← h0]
      exact h.payment_eq hθ hy' hl (by
        change M.q _ = M.q _
        rw [hq0 _ hy' h4, hq0 _ hl hlo])
    change y' * M.q _ - M.t _ i ≤ y' * M.q _ - M.t _ i at h5
    rw [hq0 _ hy' h4, h6, hp.1.2] at h5
    linarith [(le_max_left _ _).trans_lt h3]

/-- **The case distinction in the proof of Proposition 4.8 (p. 89) is wrong if the lowest type is
positive.** The proof claims that agent `i` pays his lowest type `θ̂_i` with which the good is
produced whenever `θ̂_i > 0`. For types in `[1, 2]`, the cost `1` and equal shares `1/2` the good is
always produced, `θ̂_i = 1 > 0`, but the agents pay `1/2`. -/
theorem claim_4_3_cutoff_payment_printed_false :
    IsDSIC (fun _ : Fin 2 => 1) (fun _ => 2) (fixedShares fun _ => 1 / 2).toDirect ∧
      IsExPostIR (fun _ : Fin 2 => 1) (fun _ => 2) (fixedShares fun _ => 1 / 2).toDirect ∧
      IsExactlyBalanced (fun _ : Fin 2 => 1) (fun _ => 2) (fixedShares fun _ => 1 / 2).toDirect
        (fun θ => 1 * (fixedShares fun _ => 1 / 2).q θ) ∧
      (∀ i : Fin 2, IsLeast {x | ∃ θ, IsTypeProfile (fun _ : Fin 2 => 1) (fun _ => 2) θ ∧
        θ i = x ∧ (fixedShares fun _ => 1 / 2).q θ = 1} (1 : ℝ)) ∧
      ∀ θ, IsTypeProfile (fun _ : Fin 2 => 1) (fun _ => 2) θ → ∀ i,
        (fixedShares fun _ => 1 / 2).t θ i = 1 / 2 := by
  have h1 : ∀ θ, IsTypeProfile (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 2) θ →
      ∀ i, (1 / 2 : ℝ) ≤ θ i := fun θ hθ i => by
    have : (1 : ℝ) ≤ θ i := (hθ i).1
    linarith
  obtain ⟨a, b, c, -⟩ := fixedShares_facts (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 2)
    (τ := fun _ => 1 / 2) (c := 1) (by simp)
  have p1 : IsTypeProfile (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 2) fun _ => 1 := fun _ =>
    ⟨le_rfl, by norm_num⟩
  refine ⟨a, b, c, fun i => ⟨⟨fun _ => 1, p1, rfl, (fixedShares_of_le (h1 _ p1)).1⟩, ?_⟩,
    fun θ hθ i => (fixedShares_of_le (h1 θ hθ)).2 i⟩
  rintro x ⟨θ, hθ, rfl, -⟩
  exact (hθ i).1

/-! ### The indirect implementation -/

open Classical in
/-- The indirect mechanism of p. 88: every agent is asked whether he is willing to contribute his
share `τ_i`. If all agree, the good is produced and everybody pays his share; otherwise nothing
happens. -/
noncomputable def pledgeGame (τ : ι → ℝ) : Krishna.MechanismDesign.Mechanism fun _ : ι => Bool where
  alloc s _ := if ∀ i, s i = true then 1 else 0
  pay s i := if ∀ i, s i = true then τ i else 0

open Classical in
/-- Börgers, p. 88. In the mechanism `pledgeGame τ` it is a dominant strategy to agree iff the
value is at least the share, participation is a dominant strategy, and the result is the mechanism
`fixedShares τ`. The number of agents is arbitrary. -/
theorem claim_4_3_pledges [DecidableEq ι] (τ : ι → ℝ) :
    (∀ i x (s : ι → Bool) (a : Bool),
      strategyPayoff (pledgeGame τ) i x (Function.update s i a) ≤
          strategyPayoff (pledgeGame τ) i x (Function.update s i (decide (τ i ≤ x))) ∧
        0 ≤ strategyPayoff (pledgeGame τ) i x (Function.update s i (decide (τ i ≤ x)))) ∧
      ∀ θ i, (pledgeGame τ).alloc (fun j => decide (τ j ≤ θ j)) i = (fixedShares τ).q θ ∧
        (pledgeGame τ).pay (fun j => decide (τ j ≤ θ j)) i = (fixedShares τ).t θ i := by
  constructor
  · intro i x s a
    have key : ∀ b, (∀ j, Function.update s i b j = true) ↔
        b = true ∧ ∀ j, j ≠ i → s j = true := fun b => by
      constructor
      · intro h
        exact ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j = i
        · subst hj; simpa using h1
        · simpa [hj] using h2 j hj
    have hyes : ∀ b, (∀ j, Function.update s i b j = true) →
        strategyPayoff (pledgeGame τ) i x (Function.update s i b) = x - τ i := fun b hb => by
      change x * (if _ then _ else _) - (if _ then _ else _) = _
      rw [ite_eq_left hb, ite_eq_left hb, mul_one]
    have hno : ∀ b, ¬(∀ j, Function.update s i b j = true) →
        strategyPayoff (pledgeGame τ) i x (Function.update s i b) = 0 := fun b hb => by
      change x * (if _ then _ else _) - (if _ then _ else _) = _
      rw [ite_eq_right hb, ite_eq_right hb, mul_zero, sub_zero]
    by_cases h : ∀ j, j ≠ i → s j = true
    · by_cases hx : τ i ≤ x
      · rw [hyes (decide (τ i ≤ x)) ((key _).2 ⟨decide_eq_true hx, h⟩)]
        refine ⟨?_, sub_nonneg.2 hx⟩
        by_cases ha : ∀ j, Function.update s i a j = true
        · exact (hyes a ha).le
        · rw [hno a ha]; exact sub_nonneg.2 hx
      · rw [hno (decide (τ i ≤ x)) fun h' => hx (of_decide_eq_true ((key _).1 h').1)]
        refine ⟨?_, le_rfl⟩
        by_cases ha : ∀ j, Function.update s i a j = true
        · rw [hyes a ha]; linarith
        · exact (hno a ha).le
    · rw [hno _ fun h' => h ((key _).1 h').2, hno _ fun h' => h ((key _).1 h').2]
      exact ⟨le_rfl, le_rfl⟩
  · intro θ i
    by_cases h : ∀ j, τ j ≤ θ j
    · rw [(fixedShares_of_le h).1, (fixedShares_of_le h).2]
      exact ⟨ite_eq_left fun j => decide_eq_true (h j), ite_eq_left fun j => decide_eq_true (h j)⟩
    · rw [(fixedShares_of_not h).1, (fixedShares_of_not h).2]
      have h' : ¬∀ j, decide (τ j ≤ θ j) = true := fun h' => h fun j => of_decide_eq_true (h' j)
      exact ⟨ite_eq_right h', ite_eq_right h'⟩

/-! ### Steg's example -/

open Classical in
/-- Steg's mechanism for three agents (Börgers, p. 90): the good is produced iff
`θ_1 + θ_2 ≥ b`; then agent `1` pays `b - θ_2`, agent `2` pays `b - θ_1`, and agent `3` gets what
the two payments exceed the cost `c`. -/
noncomputable def stegMechanism (b c : ℝ) : PublicMechanism (Fin 3) where
  q θ := if b ≤ θ 0 + θ 1 then 1 else 0
  t θ := if b ≤ θ 0 + θ 1 then ![b - θ 1, b - θ 0, c - (b - θ 1 + (b - θ 0))] else 0

theorem stegMechanism_of_le {b c : ℝ} {θ : Fin 3 → ℝ} (h : b ≤ θ 0 + θ 1) :
    (stegMechanism b c).q θ = 1 ∧ (stegMechanism b c).t θ 0 = b - θ 1 ∧
      (stegMechanism b c).t θ 1 = b - θ 0 ∧
      (stegMechanism b c).t θ 2 = c - (b - θ 1 + (b - θ 0)) := by
  simp [stegMechanism, h]

theorem stegMechanism_of_lt {b c : ℝ} {θ : Fin 3 → ℝ} (h : θ 0 + θ 1 < b) :
    (stegMechanism b c).q θ = 0 ∧ ∀ i, (stegMechanism b c).t θ i = 0 := by
  simp [stegMechanism, h.not_ge]

/-- Steg's mechanism has the three properties if `2 (b - H) ≥ c`, where `H` is the highest type and
the lowest type `L` is not negative. The good is produced on a closed set of type vectors. -/
theorem stegMechanism_facts {L H b c : ℝ} (hL : 0 ≤ L) (hb : c ≤ 2 * (b - H)) :
    IsZeroOne (fun _ => L) (fun _ => H) (stegMechanism b c) ∧
      IsDSIC (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect ∧
      IsExPostIR (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect ∧
      IsExactlyBalanced (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect
        (fun θ => c * (stegMechanism b c).q θ) ∧
      IsClosed {θ | IsTypeProfile (fun _ : Fin 3 => L) (fun _ => H) θ ∧
        (stegMechanism b c).q θ = 1} := by
  have hq : ∀ θ, (stegMechanism b c).q θ = 1 ↔ b ≤ θ 0 + θ 1 := fun θ => by
    simp [stegMechanism]
  refine ⟨fun θ _ => ?_, fun i θ _ x _ z _ => ?_, fun θ hθ i => ?_, fun θ _ => ?_, ?_⟩
  · simp only [stegMechanism]; split_ifs <;> simp
  · change x * (stegMechanism b c).q _ - (stegMechanism b c).t _ i ≤
      x * (stegMechanism b c).q _ - (stegMechanism b c).t _ i
    rcases le_or_gt b (Function.update θ i z 0 + Function.update θ i z 1) with h1 | h1 <;>
      rcases le_or_gt b (Function.update θ i x 0 + Function.update θ i x 1) with h2 | h2
    · obtain ⟨a1, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h1
      obtain ⟨b1, b2, b3, b4⟩ := stegMechanism_of_le (c := c) h2
      rw [a1, b1]
      fin_cases i
      · change _ - (stegMechanism b c).t _ 0 ≤ _ - (stegMechanism b c).t _ 0
        rw [a2, b2]; simp
      · change _ - (stegMechanism b c).t _ 1 ≤ _ - (stegMechanism b c).t _ 1
        rw [a3, b3]; simp
      · change _ - (stegMechanism b c).t _ 2 ≤ _ - (stegMechanism b c).t _ 2
        rw [a4, b4]; simp
    · obtain ⟨a1, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h1
      obtain ⟨b1, b2⟩ := stegMechanism_of_lt (c := c) h2
      rw [a1, b1, b2]
      fin_cases i
      · change _ - (stegMechanism b c).t _ 0 ≤ _
        rw [a2]
        simp only [Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne] at h1 h2 ⊢
        linarith
      · change _ - (stegMechanism b c).t _ 1 ≤ _
        rw [a3]
        simp only [Fin.mk_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
          Function.update_of_ne] at h1 h2 ⊢
        linarith
      · simp only [Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
          Function.update_of_ne] at h1 h2
        linarith
    · obtain ⟨a1, a2⟩ := stegMechanism_of_lt (c := c) h1
      obtain ⟨b1, b2, b3, b4⟩ := stegMechanism_of_le (c := c) h2
      rw [a1, b1, a2]
      fin_cases i
      · change _ ≤ _ - (stegMechanism b c).t _ 0
        rw [b2]
        simp only [Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne] at h1 h2 ⊢
        linarith
      · change _ ≤ _ - (stegMechanism b c).t _ 1
        rw [b3]
        simp only [Fin.mk_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
          Function.update_of_ne] at h1 h2 ⊢
        linarith
      · simp only [Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
          Function.update_of_ne] at h1 h2
        linarith
    · rw [(stegMechanism_of_lt h1).1, (stegMechanism_of_lt h1).2, (stegMechanism_of_lt h2).1,
        (stegMechanism_of_lt h2).2]
  · change 0 ≤ θ i * (stegMechanism b c).q θ - (stegMechanism b c).t θ i
    rcases le_or_gt b (θ 0 + θ 1) with h | h
    · obtain ⟨a1, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h
      have t0 : θ 0 ≤ H := (hθ 0).2
      have t1 : θ 1 ≤ H := (hθ 1).2
      have t2 : L ≤ θ 2 := (hθ 2).1
      rw [a1]
      fin_cases i
      · change 0 ≤ θ 0 * 1 - (stegMechanism b c).t θ 0
        rw [a2]; linarith
      · change 0 ≤ θ 1 * 1 - (stegMechanism b c).t θ 1
        rw [a3]; linarith
      · change 0 ≤ θ 2 * 1 - (stegMechanism b c).t θ 2
        rw [a4]; linarith
    · rw [(stegMechanism_of_lt h).1, (stegMechanism_of_lt h).2]; simp
  · change ∑ i, (stegMechanism b c).t θ i = c * (stegMechanism b c).q θ
    rcases le_or_gt b (θ 0 + θ 1) with h | h
    · obtain ⟨a1, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h
      rw [Fin.sum_univ_three, a1, a2, a3, a4]; ring
    · simp only [(stegMechanism_of_lt (c := c) h).1, (stegMechanism_of_lt (c := c) h).2,
        Finset.sum_const_zero, mul_zero]
  · have e : {θ : Fin 3 → ℝ | IsTypeProfile (fun _ => L) (fun _ => H) θ ∧
        (stegMechanism b c).q θ = 1} =
        (Set.univ.pi fun _ => Set.Icc L H) ∩ {θ | b ≤ θ 0 + θ 1} := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_ofPred_eq, hq]
      rfl
    rw [e]
    exact (isClosed_set_pi fun _ _ => isClosed_Icc).inter
      (isClosed_le continuous_const ((continuous_apply 0).add (continuous_apply 1)))

/-- Börgers, p. 90: if the good is produced, the payments of agents `1` and `2` cover the cost, so
that agent `3` pays nothing and receives the surplus. -/
theorem claim_4_3_steg_surplus {L H b c : ℝ} (hb : c ≤ 2 * (b - H)) {θ : Fin 3 → ℝ}
    (hθ : IsTypeProfile (fun _ => L) (fun _ => H) θ) (h : (stegMechanism b c).q θ = 1) :
    c ≤ (stegMechanism b c).t θ 0 + (stegMechanism b c).t θ 1 ∧ (stegMechanism b c).t θ 2 ≤ 0 := by
  have t0 : θ 0 ≤ H := (hθ 0).2
  have t1 : θ 1 ≤ H := (hθ 1).2
  rcases le_or_gt b (θ 0 + θ 1) with h1 | h1
  · obtain ⟨-, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h1
    rw [a2, a3, a4]
    constructor <;> linarith
  · rw [(stegMechanism_of_lt h1).1] at h
    exact absurd h zero_ne_one

/-- Börgers, p. 90 (example by Steg): for three agents Proposition 4.8 is not true. If
`c ≤ 2 (b - H)` and `b < 2 H`, Steg's mechanism is dominant strategy incentive-compatible, ex post
individually rational and exactly budget balanced, the good is produced on a closed set, but there
are no fixed cost shares: the payment of agent `1` changes with the type of agent `2`. -/
theorem claim_4_3_steg {L H b c : ℝ} (hL : 0 ≤ L) (hLH : L < H) (hb : c ≤ 2 * (b - H))
    (hb' : b < 2 * H) :
    (IsZeroOne (fun _ => L) (fun _ => H) (stegMechanism b c) ∧
      IsDSIC (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect ∧
      IsExPostIR (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect ∧
      IsExactlyBalanced (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect
        (fun θ => c * (stegMechanism b c).q θ) ∧
      IsClosed {θ | IsTypeProfile (fun _ : Fin 3 => L) (fun _ => H) θ ∧
        (stegMechanism b c).q θ = 1}) ∧
      ¬∃ τ, AgreesOn (fun _ => L) (fun _ => H) (stegMechanism b c) (fixedShares τ) := by
  refine ⟨stegMechanism_facts hL hb, ?_⟩
  rintro ⟨τ, h⟩
  rw [agreesOn_fixedShares_iff] at h
  have hpay : ∀ y ∈ Set.Icc L H, b ≤ H + y → b - y = τ 0 := by
    intro y hy hby
    have hp : IsTypeProfile (fun _ : Fin 3 => L) (fun _ => H) ![H, y, H] := fun i => by
      fin_cases i
      · exact ⟨hLH.le, le_rfl⟩
      · exact hy
      · exact ⟨hLH.le, le_rfl⟩
    obtain ⟨a1, a2, -⟩ := stegMechanism_of_le (b := b) (c := c) (θ := ![H, y, H])
      (by simpa using hby)
    have h1 : ∀ i, τ i ≤ ![H, y, H] i := by
      by_contra hc
      rw [((h _ hp).2 hc).1] at a1
      exact zero_ne_one a1
    rw [((h _ hp).1 h1).2 0] at a2
    simpa using a2.symm
  have h1 := hpay H ⟨hLH.le, le_rfl⟩ (by linarith)
  have h2 := hpay (max L (b - H)) ⟨le_max_left _ _, max_le hLH.le (by linarith)⟩
    (by linarith [le_max_right L (b - H)])
  have h3 : max L (b - H) < H := max_lt hLH (by linarith)
  linarith

/-- The conditions of `claim_4_3_steg` hold for types in `[0, 1]`, `b = 3/2` and the cost `1`. -/
theorem claim_4_3_steg_instance : ¬∃ τ, AgreesOn (fun _ => 0) (fun _ => 1)
    (stegMechanism (3 / 2) 1) (fixedShares τ) :=
  (claim_4_3_steg le_rfl one_pos (by norm_num) (by norm_num)).2

/-- The condition `b < 2 H` in Steg's example is needed: if `b ≥ 2 H` the good is produced at most
when agents `1` and `2` have the highest type, and the mechanism has fixed cost shares. -/
theorem claim_4_3_steg_degenerate {L H b c : ℝ} (hL : 0 ≤ L) (hb : c ≤ 2 * (b - H))
    (hb' : 2 * H ≤ b) : ∃ τ : Fin 3 → ℝ, ∑ i, τ i = c ∧
      AgreesOn (fun _ => L) (fun _ => H) (stegMechanism b c) (fixedShares τ) := by
  refine ⟨![b / 2, b / 2, c - b], by rw [Fin.sum_univ_three]; simp, fun θ hθ => ?_⟩
  have t0 : θ 0 ≤ H := (hθ 0).2
  have t1 : θ 1 ≤ H := (hθ 1).2
  have t2 : L ≤ θ 2 := (hθ 2).1
  rcases le_or_gt b (θ 0 + θ 1) with h | h
  · obtain ⟨a1, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h
    have h1 : ∀ i, ![b / 2, b / 2, c - b] i ≤ θ i := fun i => by
      fin_cases i
      · change b / 2 ≤ θ 0; linarith
      · change b / 2 ≤ θ 1; linarith
      · change c - b ≤ θ 2; linarith
    refine ⟨by rw [a1, (fixedShares_of_le h1).1], fun i => ?_⟩
    rw [(fixedShares_of_le h1).2]
    fin_cases i
    · change (stegMechanism b c).t θ 0 = b / 2; rw [a2]; linarith
    · change (stegMechanism b c).t θ 1 = b / 2; rw [a3]; linarith
    · change (stegMechanism b c).t θ 2 = c - b; rw [a4]; linarith
  · have h1 : ¬∀ i, ![b / 2, b / 2, c - b] i ≤ θ i := fun h1 => by
      have h2 : b / 2 ≤ θ 0 := h1 0
      have h3 : b / 2 ≤ θ 1 := h1 1
      linarith
    exact ⟨by rw [(stegMechanism_of_lt h).1, (fixedShares_of_not h1).1], fun i => by
      rw [(stegMechanism_of_lt h).2, (fixedShares_of_not h1).2]⟩

end Borgers.DominantExamples
