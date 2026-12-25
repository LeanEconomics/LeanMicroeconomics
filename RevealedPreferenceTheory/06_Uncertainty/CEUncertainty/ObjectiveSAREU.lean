/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEUncertainty.ObjectiveFirstOrder

/-!
# Expected utility with a known probability measure

Chambers and Echenique, *Revealed Preference Theory*, Section 8.1.3 (pp. 116-121): Theorem 8.3, the
equivalence of expected utility rationalization, multipliers with monotone marginal utilities, and
the axiom SAREU; Remark 8.4, the version with Afriat inequalities; SAREU as an axiom on cycles; and
the construction of the multipliers in the proof.

The proof in the book puts `λ^l = 1` for every observation that reaches the largest quantity `y_n`.
That choice does not solve the system in general (`claim_8_1_multipliers_printed_false`). The
construction works when `λ^l` is the largest product of the bounds `η` over all walks that end at
`l`, from any starting point and including the walk of length zero (`claim_8_1_multipliers`).
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

variable {κ Ω : Type*}

/-- The numbers of Theorem 8.3 (II), p. 118: positive multipliers `lam` and marginal utilities `v`
with `μ ω * v k ω = lam k * p k ω`, where marginal utility is monotone in consumption. -/
def ExpectedMultipliers (μ : Ω → ℝ) (D : StateDataset κ Ω) (lam : κ → ℝ) (v : κ → Ω → ℝ) : Prop :=
  (∀ k, 0 < lam k) ∧ (∀ k ω, 0 < v k ω) ∧ (∀ k ω, μ ω * v k ω = lam k * D.p k ω) ∧
    ∀ k ω k' ω', D.x k' ω' < D.x k ω → v k ω ≤ v k' ω'

/-- The Afriat inequalities of Remark 8.4 (p. 118) and of Theorem 8.6 (II) (p. 123). -/
def StateAfriat (μ : Ω → ℝ) (D : StateDataset κ Ω) (lam : κ → ℝ) (U : κ → Ω → ℝ) : Prop :=
  (∀ k, 0 < lam k) ∧ ∀ k l ω ω',
    U k ω' ≤ U l ω + lam l * (D.p l ω / μ ω) * (D.x k ω' - D.x l ω)

/-- SAREU written for cycles of observations (p. 118): in a cycle `s 0, …, s n = s 0` with
`x^{s i}_{a i} > x^{s (i+1)}_{b i}` the product of relative risk-neutral prices is at most one. -/
def SAREUCycles (μ : Ω → ℝ) (D : StateDataset κ Ω) : Prop :=
  ∀ (n : ℕ) (s : ℕ → κ) (a b : ℕ → Ω), s n = s 0 →
    (∀ i < n, D.x (s (i + 1)) (b i) < D.x (s i) (a i)) →
    ∏ i ∈ Finset.range n, riskNeutral μ D (s i) (a i) / riskNeutral μ D (s (i + 1)) (b i) ≤ 1

/-- The bounds `η(k, l)` in the proof of Theorem 8.3, p. 119: the largest ratio of risk-neutral
prices over the pairs of states with `x^k_ω > x^l_ω'`, and zero if there is none. -/
noncomputable def ratioBound (μ : Ω → ℝ) (D : StateDataset κ Ω) (k l : κ) : ℝ :=
  sSup {r | ∃ ω ω', D.x l ω' < D.x k ω ∧ r = riskNeutral μ D k ω / riskNeutral μ D l ω'}

/-- The product `η(s 0, s 1) ⋯ η(s (n-1), s n)` along a walk. -/
noncomputable def walkValue (μ : Ω → ℝ) (D : StateDataset κ Ω) (s : ℕ → κ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, ratioBound μ D (s i) (s (i + 1))

variable {D : StateDataset κ Ω} {μ : Ω → ℝ}

/-- Risk-neutral prices are positive. -/
theorem riskNeutral_pos (hpos : ∀ ω, 0 < μ ω) (k : κ) (ω : Ω) : 0 < riskNeutral μ D k ω :=
  div_pos (D.price_pos k ω) (hpos ω)

/-- (II) implies (III) in Theorem 8.3, p. 120. -/
theorem ExpectedMultipliers.sareu (hpos : ∀ ω, 0 < μ ω) {lam : κ → ℝ} {v : κ → Ω → ℝ}
    (h : ExpectedMultipliers μ D lam v) : SAREU μ D := by
  obtain ⟨hl, hv, he, hm⟩ := h
  intro n s hb hd
  rw [prod_div_le_one_iff (fun i => riskNeutral_pos hpos _ _) fun i => riskNeutral_pos hpos _ _]
  have hlog : ∀ k ω, Real.log (riskNeutral μ D k ω) = Real.log (v k ω) - Real.log (lam k) := by
    intro k ω
    have h1 : riskNeutral μ D k ω = v k ω / lam k := by
      have := (hpos ω).ne'
      have := (hl k).ne'
      unfold riskNeutral
      field_simp
      linarith [he k ω]
    rw [h1, Real.log_div (hv k ω).ne' (hl k).ne']
  simp only [hlog, Finset.sum_sub_distrib]
  rw [sum_eq_of_card_eq hb fun k => Real.log (lam k)]
  exact sub_le_sub_right (Finset.sum_le_sum fun i _ =>
    Real.log_le_log (hv _ _) (hm _ _ _ _ (hd i))) _

/-- A cycle of observations gives a balanced sequence, so SAREU rules out the cycles, p. 118. -/
theorem SAREU.cycles (h : SAREU μ D) : SAREUCycles μ D := by
  classical
  intro n s a b hs hd
  have h1 := h n (fun i => ((s i, a i), (s (i + 1), b i))) (fun k => ?_) fun i => hd i i.2
  · rwa [Fin.prod_univ_eq_prod_range (fun i => riskNeutral μ D (s i) (a i) /
      riskNeutral μ D (s (i + 1)) (b i)) n] at h1
  · have h2 : (Nat.card {i : Fin n // s i = k} : ℝ) = Nat.card {i : Fin n // s (i + 1) = k} := by
      rw [card_eq_sum_indicator, card_eq_sum_indicator,
        Fin.sum_univ_eq_sum_range (fun i => if s i = k then (1 : ℝ) else 0) n,
        Fin.sum_univ_eq_sum_range (fun i => if s (i + 1) = k then (1 : ℝ) else 0) n]
      have h3 := Finset.sum_range_succ (fun i => if s i = k then (1 : ℝ) else 0) n
      have h4 := Finset.sum_range_succ' (fun i => if s i = k then (1 : ℝ) else 0) n
      rw [hs] at h3
      linarith
    exact_mod_cast h2

/-- The bounds `η` are nonnegative. -/
theorem ratioBound_nonneg (hpos : ∀ ω, 0 < μ ω) (k l : κ) : 0 ≤ ratioBound μ D k l := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨ω, ω', -, rfl⟩
  exact (div_pos (riskNeutral_pos hpos _ _) (riskNeutral_pos hpos _ _)).le

/-- The set of ratios in the definition of `η` is finite. -/
theorem ratioBound_finite [Finite Ω] (μ : Ω → ℝ) (D : StateDataset κ Ω) (k l : κ) :
    {r | ∃ ω ω', D.x l ω' < D.x k ω ∧
      r = riskNeutral μ D k ω / riskNeutral μ D l ω'}.Finite := by
  refine (Set.finite_range fun q : Ω × Ω =>
    riskNeutral μ D k q.1 / riskNeutral μ D l q.2).subset ?_
  rintro _ ⟨ω, ω', -, rfl⟩
  exact ⟨(ω, ω'), rfl⟩

/-- `η(k, l)` bounds the ratios. -/
theorem le_ratioBound [Finite Ω] {k l : κ} {ω ω' : Ω} (h : D.x l ω' < D.x k ω) :
    riskNeutral μ D k ω / riskNeutral μ D l ω' ≤ ratioBound μ D k l :=
  le_csSup (ratioBound_finite μ D k l).bddAbove ⟨ω, ω', h, rfl⟩

/-- A nonzero `η(k, l)` is one of the ratios. -/
theorem ratioBound_attained [Finite Ω] {k l : κ} (h : ratioBound μ D k l ≠ 0) :
    ∃ ω ω', D.x l ω' < D.x k ω ∧
      ratioBound μ D k l = riskNeutral μ D k ω / riskNeutral μ D l ω' := by
  refine Set.Nonempty.csSup_mem ?_ (ratioBound_finite μ D k l)
  by_contra hne
  refine h ?_
  unfold ratioBound
  rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]

/-- **Claim** (p. 119): SAREU implies `η(k₁, k₂) η(k₂, k₃) ⋯ η(k_m, k₁) ≤ 1`. -/
theorem claim_8_1_eta_cycle [Finite Ω] (h : SAREUCycles μ D) {n : ℕ} {s : ℕ → κ}
    (hs : s n = s 0) : walkValue μ D s n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [walkValue]
  by_cases h0 : ∃ i ∈ Finset.range n, ratioBound μ D (s i) (s (i + 1)) = 0
  · obtain ⟨i, hi, h0⟩ := h0
    exact (Finset.prod_eq_zero hi h0).le.trans zero_le_one
  · push Not at h0
    have key : ∀ i, ∃ q : Ω × Ω, i < n → D.x (s (i + 1)) q.2 < D.x (s i) q.1 ∧
        ratioBound μ D (s i) (s (i + 1)) =
          riskNeutral μ D (s i) q.1 / riskNeutral μ D (s (i + 1)) q.2 := by
      intro i
      by_cases hi : i < n
      · obtain ⟨ω, ω', h1, h2⟩ := ratioBound_attained (h0 i (Finset.mem_range.2 hi))
        exact ⟨(ω, ω'), fun _ => ⟨h1, h2⟩⟩
      · obtain ⟨ω, ω', -⟩ := ratioBound_attained (h0 0 (Finset.mem_range.2 hn))
        exact ⟨(ω, ω'), fun h => absurd h hi⟩
    choose q hq using key
    refine le_of_eq_of_le (Finset.prod_congr rfl fun i hi => (hq i (Finset.mem_range.1 hi)).2)
      (h n s (fun i => (q i).1) (fun i => (q i).2) hs fun i hi => (hq i hi).1)

/-- **Equation (8.3)** (p. 119): deleting a cycle from a walk does not decrease the product. -/
theorem claim_8_1_cycle_deletion [Finite Ω] (hpos : ∀ ω, 0 < μ ω) (h : SAREUCycles μ D)
    {s : ℕ → κ} {i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m) (hs : s i = s j) :
    walkValue μ D s m ≤ walkValue μ D s i *
      ∏ t ∈ Finset.Ico j m, ratioBound μ D (s t) (s (t + 1)) := by
  have hnn : ∀ t, 0 ≤ ratioBound μ D (s t) (s (t + 1)) := fun t => ratioBound_nonneg hpos _ _
  have h1 : ∏ t ∈ Finset.Ico i j, ratioBound μ D (s t) (s (t + 1)) ≤ 1 := by
    have h2 := claim_8_1_eta_cycle h (n := j - i) (s := fun t => s (i + t)) (by
      simp only [Nat.add_sub_cancel' hij, Nat.add_zero, hs])
    rwa [Finset.prod_Ico_eq_prod_range]
  unfold walkValue
  rw [← Finset.prod_range_mul_prod_Ico _ (hij.trans hjm), ← Finset.prod_Ico_consecutive _ hij hjm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun t _ => hnn t)
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun t _ => hnn t) h1

/-- Every walk is dominated by a walk with the same end and fewer steps than observations: the
reduction to finitely many sequences on p. 119. -/
theorem walkValue_short [Finite Ω] [Fintype κ] (hpos : ∀ ω, 0 < μ ω) (h : SAREUCycles μ D) :
    ∀ (n : ℕ) (s : ℕ → κ), ∃ (n' : ℕ) (s' : ℕ → κ), n' < Fintype.card κ ∧ s' n' = s n ∧
      walkValue μ D s n ≤ walkValue μ D s' n' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s
  by_cases hn : n < Fintype.card κ
  · exact ⟨n, s, hn, rfl, le_rfl⟩
  · obtain ⟨a, b, hab, hsab⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (n + 1) => s i) (by simpa using by omega)
    obtain ⟨i, j, hij, hjn, hs⟩ : ∃ i j : ℕ, i < j ∧ j ≤ n ∧ s i = s j := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h1
      · exact ⟨a, b, h1, Nat.lt_succ_iff.1 b.2, hsab⟩
      · exact ⟨b, a, h1, Nat.lt_succ_iff.1 a.2, hsab.symm⟩
    let s₁ : ℕ → κ := fun t => if t ≤ i then s t else s (t + (j - i))
    obtain ⟨n', s', h1, h2, h3⟩ := ih (n - (j - i)) (by omega) s₁
    have hs₁ : ∀ t, i ≤ t → s₁ t = s (t + (j - i)) := by
      intro t ht
      rcases ht.eq_or_lt with rfl | hlt
      · simp only [s₁, le_refl, ↓reduceIte, Nat.add_sub_cancel' hij.le, hs]
      · simp only [s₁, not_le.2 hlt, ↓reduceIte]
    refine ⟨n', s', h1, ?_, ?_⟩
    · rw [h2, hs₁ _ (by omega)]
      congr 1
      omega
    · refine (claim_8_1_cycle_deletion hpos h hij.le hjn hs).trans (le_of_eq_of_le ?_ h3)
      unfold walkValue
      rw [← Finset.prod_range_mul_prod_Ico _ (show i ≤ n - (j - i) by omega)]
      congr 1
      · refine Finset.prod_congr rfl fun t ht => ?_
        have ht' := Finset.mem_range.1 ht
        simp only [s₁, ht'.le, Nat.succ_le_of_lt ht', ↓reduceIte]
      · rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range]
        refine Finset.prod_congr (by congr 1; omega) fun t _ => ?_
        rw [hs₁ _ (by omega), hs₁ _ (by omega)]
        congr 2 <;> omega

/-- The largest product over the walks that end at `l` exists, p. 119. -/
theorem exists_max_walk [Finite Ω] [Finite κ] (hpos : ∀ ω, 0 < μ ω) (h : SAREUCycles μ D)
    (l : κ) : ∃ r, IsGreatest {r | ∃ (n : ℕ) (s : ℕ → κ), s n = l ∧ r = walkValue μ D s n} r := by
  classical
  cases nonempty_fintype κ
  let N := Fintype.card κ
  let e : (Fin (N + 1) → κ) → ℕ → κ := fun f t => f (Fin.ofNat (N + 1) t)
  obtain ⟨⟨n, f⟩, h1, h2⟩ := Finset.exists_max_image
    (Finset.univ.filter fun q : Fin (N + 1) × (Fin (N + 1) → κ) => e q.2 q.1 = l)
    (fun q => walkValue μ D (e q.2) q.1) ⟨(0, fun _ => l), by simp [e]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  refine ⟨walkValue μ D (e f) n, ⟨n, e f, h1, rfl⟩, ?_⟩
  rintro _ ⟨m, s, hs, rfl⟩
  obtain ⟨n', s', h3, h4, h5⟩ := walkValue_short hpos h m s
  have h6 : ∀ t ≤ N, e (fun i => s' i) t = s' t := by
    intro t ht
    simp only [e, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht)]
  have h7 := h2 (⟨n', Nat.lt_succ_of_lt h3⟩, fun i => s' i) (by
    rw [h6 _ h3.le, h4, hs])
  refine h5.trans (le_of_eq_of_le (Finset.prod_congr rfl fun t ht => ?_) h7)
  have ht' := Finset.mem_range.1 ht
  rw [h6 t (by omega), h6 (t + 1) (by omega)]

/-- **The construction in the proof of Theorem 8.3, corrected** (p. 119). Let `lam l` be the largest
product `η(k₁, k₂) ⋯ η(k_m, l)` over all sequences of observations that end at `l`, the empty
product included. Then `lam` and `v = lam ρ` solve the system (8.1)-(8.2). -/
theorem claim_8_1_multipliers [Finite Ω] [Finite κ] (hpos : ∀ ω, 0 < μ ω)
    (h : SAREUCycles μ D) :
    ∃ lam : κ → ℝ, (∀ l, IsGreatest
        {r | ∃ (n : ℕ) (s : ℕ → κ), s n = l ∧ r = walkValue μ D s n} (lam l)) ∧
      ExpectedMultipliers μ D lam fun k ω => lam k * riskNeutral μ D k ω := by
  choose lam hlam using fun l => exists_max_walk hpos h (D := D) l
  have hone : ∀ l, 1 ≤ lam l := fun l => (hlam l).2 ⟨0, fun _ => l, rfl, by simp [walkValue]⟩
  have hl : ∀ l, 0 < lam l := fun l => one_pos.trans_le (hone l)
  have hstep : ∀ k l, lam k * ratioBound μ D k l ≤ lam l := by
    intro k l
    obtain ⟨n, s, hs, hr⟩ := (hlam k).1
    refine (hlam l).2 ⟨n + 1, fun t => if t ≤ n then s t else l, by simp, ?_⟩
    unfold walkValue
    rw [Finset.prod_range_succ, hr, walkValue]
    congr 1
    · refine Finset.prod_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.1 ht
      simp only [ht'.le, Nat.succ_le_of_lt ht', ↓reduceIte]
    · simp [hs]
  refine ⟨lam, hlam, hl, fun k ω => mul_pos (hl k) (riskNeutral_pos hpos k ω), fun k ω => ?_,
    fun k ω k' ω' hlt => ?_⟩
  · have := (hpos ω).ne'
    unfold riskNeutral
    field_simp
  · have h1 := (mul_le_mul_of_nonneg_left (le_ratioBound (μ := μ) hlt) (hl k).le).trans
      (hstep k k')
    rwa [mul_div_assoc', div_le_iff₀ (riskNeutral_pos hpos _ _)] at h1

/-- The equivalence of (I) and (II) in Theorem 8.3, pp. 120-121. -/
theorem eu_iff_multipliers [Fintype Ω] [Finite κ] (hμ : μ ∈ probSimplex Ω)
    (hpos : ∀ ω, 0 < μ ω) :
    (∃ u, EURationalizes μ u D) ↔ ∃ lam v, ExpectedMultipliers μ D lam v := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨lam, hl, hm⟩ := first_multipliers hμ hu
    refine ⟨lam, fun k ω => lam k * D.p k ω / μ ω, hl,
      fun k ω => div_pos (mul_pos (hl k) (D.price_pos k ω)) (hpos ω),
      fun k ω => mul_div_cancel₀ _ (hpos ω).ne', fun k ω k' ω' hlt => ?_⟩
    rw [div_le_div_iff₀ (hpos ω) (hpos ω')]
    exact hm k ω k' ω' hlt
  · rintro ⟨lam, v, hl, hv, he, hm⟩
    obtain ⟨u, hu, hs⟩ := first_utility (ι := κ × Ω) (x := fun q => D.x q.1 q.2)
      (v := fun q => v q.1 q.2) (fun q => hv _ _) fun q r => hm _ _ _ _
    exact ⟨u, first_sufficient (fun ω => (hpos ω).le) (fun k => (hl k).le) he hu
      fun k ω y _ => hs (k, ω) y⟩

/-- **Theorem 8.3** (Chambers-Echenique, p. 118; Kubler, Selden and Wei). For a known probability
measure with full support the following are equivalent: (I) the dataset is weakly expected-utility
rationalizable; (II) there are `lam k > 0` and `v k ω > 0` with `μ ω * v k ω = lam k * p k ω` such
that `x k ω > x k' ω'` implies `v k ω ≤ v k' ω'`; (III) the dataset satisfies SAREU. -/
theorem theorem_8_3 [Fintype Ω] [Finite κ] (hμ : μ ∈ probSimplex Ω) (hpos : ∀ ω, 0 < μ ω) :
    [∃ u, EURationalizes μ u D, ∃ lam v, ExpectedMultipliers μ D lam v, SAREU μ D].TFAE := by
  tfae_have 1 ↔ 2 := eu_iff_multipliers hμ hpos
  tfae_have 2 → 3 := fun ⟨_, _, h⟩ => h.sareu hpos
  tfae_have 3 → 2 := fun h =>
    let ⟨lam, _, h'⟩ := claim_8_1_multipliers hpos h.cycles
    ⟨lam, _, h'⟩
  tfae_finish

/-- **Claim** (p. 118): SAREU can be written so that it rules out certain cycles. -/
theorem claim_8_1_sareu_iff_cycles [Finite Ω] [Finite κ] (hpos : ∀ ω, 0 < μ ω) :
    SAREU μ D ↔ SAREUCycles μ D :=
  ⟨SAREU.cycles, fun h =>
    let ⟨_, _, h'⟩ := claim_8_1_multipliers hpos h
    h'.sareu hpos⟩

/-- **Remark 8.4** (Chambers-Echenique, p. 118): for given multipliers, marginal utilities as in
Theorem 8.3 (II) exist iff there are numbers `U k ω` that satisfy the Afriat inequalities. -/
theorem remark_8_4_multipliers [Finite Ω] [Finite κ] (hpos : ∀ ω, 0 < μ ω) (lam : κ → ℝ) :
    (∃ v, ExpectedMultipliers μ D lam v) ↔ ∃ U, StateAfriat μ D lam U := by
  constructor
  · rintro ⟨v, hl, hv, he, hm⟩
    obtain ⟨u, -, hs⟩ := first_utility (ι := κ × Ω) (x := fun q => D.x q.1 q.2)
      (v := fun q => v q.1 q.2) (fun q => hv _ _) fun q r => hm _ _ _ _
    refine ⟨fun k ω => u (D.x k ω), hl, fun k l ω ω' => ?_⟩
    have h1 : lam l * (D.p l ω / μ ω) = v l ω := by
      rw [mul_div_assoc', ← he, mul_div_cancel_left₀ _ (hpos ω).ne']
    rw [h1]
    exact hs (l, ω) (D.x k ω')
  · rintro ⟨U, hl, hU⟩
    refine ⟨fun k ω => lam k * (D.p k ω / μ ω), hl,
      fun k ω => mul_pos (hl k) (div_pos (D.price_pos k ω) (hpos ω)), fun k ω => ?_,
      fun k ω k' ω' hlt => ?_⟩
    · have := (hpos ω).ne'
      field_simp
    · have h1 := hU k k' ω' ω
      have h2 := hU k' k ω ω'
      by_contra hn
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hn)) (sub_pos.2 hlt)]

/-- **Remark 8.4** (Chambers-Echenique, p. 118): Statement (II) of Theorem 8.3 is equivalent to the
existence of a solution of the Afriat inequalities. -/
theorem remark_8_4 [Finite Ω] [Finite κ] (hpos : ∀ ω, 0 < μ ω) :
    (∃ lam v, ExpectedMultipliers μ D lam v) ↔ ∃ lam U, StateAfriat μ D lam U :=
  exists_congr (remark_8_4_multipliers hpos)

/-- In Remark 8.4 the number `U k ω` can depend on the state only through consumption: at equal
quantities the Afriat inequalities force equal numbers. -/
theorem remark_8_4_state_independent {lam : κ → ℝ} {U : κ → Ω → ℝ} (h : StateAfriat μ D lam U)
    {k l : κ} {ω ω' : Ω} (he : D.x k ω' = D.x l ω) : U k ω' = U l ω := by
  have h1 := h.2 k l ω ω'
  have h2 := h.2 l k ω' ω
  rw [he, sub_self, mul_zero, add_zero] at h1 h2
  exact le_antisymm h1 h2

/-- Two observations in which the largest quantity `5` is bought at different risk-neutral prices:
`x = (5, 5)` at `p = (5, 5)` and `x = (5, 3)` at `p = (1/2, 1)`. With probabilities `(1/2, 1/2)` the
risk-neutral prices are `(10, 10)` and `(1, 2)`. -/
noncomputable def topData : StateDataset (Fin 2) (Fin 2) where
  x := ![![5, 5], ![5, 3]]
  p := ![![5, 5], ![1 / 2, 1]]
  mem := by
    intro k ω
    fin_cases k <;> fin_cases ω <;> norm_num
  price_pos := by
    intro k ω
    fin_cases k <;> fin_cases ω <;> norm_num

/-- The multipliers `(1, 5)` solve the system for `topData`, so the hypotheses of Theorem 8.3 hold
for a dataset with several observations and quantities. -/
theorem topData_multipliers : ExpectedMultipliers (fun _ => 1 / 2) topData ![1, 5]
    ![![10, 10], ![5, 10]] := by
  refine ⟨fun k => ?_, fun k ω => ?_, fun k ω => ?_, fun k ω k' ω' h => ?_⟩
  · fin_cases k <;> norm_num
  · fin_cases k <;> fin_cases ω <;> norm_num
  · fin_cases k <;> fin_cases ω <;> norm_num [topData]
  · revert h
    fin_cases k <;> fin_cases ω <;> fin_cases k' <;> fin_cases ω' <;> norm_num [topData]

/-- The multipliers in the proof on p. 119 are wrong as printed: `topData` satisfies SAREU and both
of its observations reach the largest quantity, but `λ = 1` for these observations does not solve
the system (8.1)-(8.2). -/
theorem claim_8_1_multipliers_printed_false :
    ∃ (μ : Fin 2 → ℝ) (D : StateDataset (Fin 2) (Fin 2)), μ ∈ probSimplex (Fin 2) ∧
      (∀ ω, 0 < μ ω) ∧ SAREU μ D ∧ (∀ k, ∃ ω, ∀ l ω', D.x l ω' ≤ D.x k ω) ∧
      ¬ ∃ lam v, ExpectedMultipliers μ D lam v ∧
        ∀ k, (∃ ω, ∀ l ω', D.x l ω' ≤ D.x k ω) → lam k = 1 := by
  have hp : ∀ ω : Fin 2, (0 : ℝ) < (fun _ => 1 / 2 : Fin 2 → ℝ) ω := fun _ => by norm_num
  have htop : ∀ k, ∃ ω, ∀ l ω', topData.x l ω' ≤ topData.x k ω := by
    refine fun k => ⟨0, fun l ω' => ?_⟩
    fin_cases k <;> fin_cases l <;> fin_cases ω' <;> norm_num [topData]
  refine ⟨fun _ => 1 / 2, topData, ⟨fun ω => (hp ω).le, by norm_num⟩, hp,
    topData_multipliers.sareu hp, htop, ?_⟩
  rintro ⟨lam, v, ⟨-, -, he, hm⟩, hl⟩
  have h1 := hm 0 0 1 1 (by norm_num [topData])
  have h2 := he 0 0
  have h3 := he 1 1
  rw [hl _ (htop _)] at h2 h3
  norm_num [topData] at h2 h3
  linarith

end CE.Uncertainty
