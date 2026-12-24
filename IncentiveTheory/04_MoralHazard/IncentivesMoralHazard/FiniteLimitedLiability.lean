/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.Finite

/-!
# Many outcomes with limited liability

Laffont and Martimort, Section 4.6.1 (pp. 163-165) and Appendix 4.3 (p. 182). The agent is risk
neutral, transfers must be nonnegative and `n` outcomes are possible.

* `lln_participation`: participation is implied by the other constraints.
* `lln_isCostMin_iff`: **all** optimal contracts: positive payments only at outcomes with the
  highest likelihood ratio, and a binding incentive constraint. `lln_bang_bang` treats a unique such
  outcome; `equation_4_43` gives the multipliers.
* `MLRP` (**Definition 4.2**), `footnote_4_9`.
* `proposition_4_6`: under MLRP some optimal contract is nondecreasing, and every one is when the
  likelihood ratio has a unique maximum; `proposition_4_6_printed_false`: with ties an optimal
  contract can be non-monotone.
* `example_4_6_*`: the example of p. 165. Optimal payments at the two equally informative outputs
  need not be equal, and one optimal contract is monotone although MLRP fails.
-/

namespace Incentives.MoralHazard

namespace InfoStructure

variable {ι : Type*} [Fintype ι] {P : InfoStructure ι} {psi : ℝ}

/-- The constraints (4.40)-(4.42) (pp. 163-164). -/
theorem lln_feasible_iff {t : ι → ℝ} :
    P.IncentiveFeasible (limitedLiability 0) 0 psi t ↔
      0 ≤ ∑ i, P.p1 i * t i - psi ∧ psi ≤ ∑ i, P.dp i * t i ∧ ∀ i, 0 ≤ t i := by
  rw [P.sum_dp_mul]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h3, ?_, fun i => by simpa using (h1 i).2⟩
    change ∑ i, P.p0 i * t i ≤ ∑ i, P.p1 i * t i - psi at h2
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ⟨Set.mem_univ _, by simpa using h3 i⟩, ?_, h1⟩
    change ∑ i, P.p0 i * t i ≤ ∑ i, P.p1 i * t i - psi
    linarith

/-- **Participation (4.40) follows from (4.41) and (4.42)** (p. 164). -/
theorem lln_participation {t : ι → ℝ} (h1 : psi ≤ ∑ i, P.dp i * t i) (h2 : ∀ i, 0 ≤ t i) :
    0 ≤ ∑ i, P.p1 i * t i - psi := by
  rw [P.sum_dp_mul] at h1
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (P.p0_nonneg i) (h2 i)
  linarith

/-- Effort can be induced only if it changes the distribution of outcomes; then some outcome has a
positive likelihood ratio. -/
theorem exists_dp_pos (h : P.p0 ≠ P.p1) : ∃ i, 0 < P.dp i := by
  by_contra hcon
  have h' : ∀ i, P.dp i ≤ 0 := fun i => not_lt.1 fun hi => hcon ⟨i, hi⟩
  have := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => h' i).1 P.dp_sum
  apply h
  funext i
  have := this i (Finset.mem_univ i)
  unfold dp at this; linarith

/-- The likelihood ratio at `i` is positive exactly when effort makes `i` more likely. -/
theorem lr_pos_iff {i : ι} (h : 0 < P.p1 i) : 0 < P.lr i ↔ 0 < P.dp i := by
  rw [← P.p1_mul_lr h]; exact (mul_pos_iff_of_pos_left h).symm

/-- **All optimal contracts with limited liability** (p. 164 and Appendix 4.3, p. 182). Let every
outcome be possible with effort, let `j` have the highest likelihood ratio, and let it be positive.
A contract is optimal among all contracts satisfying (4.40)-(4.42) if and only if payments are
nonnegative, they are zero wherever the likelihood ratio is below the maximum, and the incentive
constraint binds. The least expected payment is `ψ` divided by the highest likelihood ratio. -/
theorem lln_isCostMin_iff (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {j : ι}
    (hj : ∀ i, P.lr i ≤ P.lr j) (hpos : 0 < P.dp j) (t : ι → ℝ) :
    (P.IsCostMin (limitedLiability 0) 0 psi t ↔
      (∀ i, 0 ≤ t i) ∧ (∀ i, P.lr i < P.lr j → t i = 0) ∧ ∑ i, P.dp i * t i = psi) ∧
    (P.IsCostMin (limitedLiability 0) 0 psi t → ∑ i, P.p1 i * t i = psi / P.lr j) := by
  classical
  have hM : 0 < P.lr j := (lr_pos_iff (hp j)).2 hpos
  set M := P.lr j with hMdef
  -- the weighted slack
  have key : ∀ s : ι → ℝ, M * ∑ i, P.p1 i * s i - ∑ i, P.dp i * s i =
      ∑ i, P.p1 i * (M - P.lr i) * s i := by
    intro s
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← P.p1_mul_lr (hp i)]; ring
  have hterm : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → ∀ i, 0 ≤ P.p1 i * (M - P.lr i) * s i :=
    fun s hs i => mul_nonneg (mul_nonneg (hp i).le (sub_nonneg.2 (hj i))) (hs i)
  have lower : ∀ s : ι → ℝ, P.IncentiveFeasible (limitedLiability 0) 0 psi s →
      psi / M ≤ ∑ i, P.p1 i * s i := by
    intro s hs
    obtain ⟨-, h2, h3⟩ := lln_feasible_iff.1 hs
    rw [div_le_iff₀ hM]
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm s h3 i
    rw [← key] at this
    linarith
  -- the bang-bang contract attains the bound
  let b : ι → ℝ := fun i => if i = j then psi / P.dp j else 0
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    by_cases h : i = j <;> simp [b, h, (div_pos hpsi hpos).le]
  have hbic : ∑ i, P.dp i * b i = psi := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [b, hi])
      fun h => absurd (Finset.mem_univ j) h]
    simp only [b, ite_true]; exact mul_div_cancel₀ _ hpos.ne'
  have hbf : P.IncentiveFeasible (limitedLiability 0) 0 psi b :=
    lln_feasible_iff.2 ⟨lln_participation hbic.ge hb0, hbic.ge, hb0⟩
  have hbc : ∑ i, P.p1 i * b i = psi / M := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [b, hi])
      fun h => absurd (Finset.mem_univ j) h]
    simp only [b, ite_true]
    rw [hMdef, ← P.p1_mul_lr (hp j)]
    have := (hp j).ne'
    have := hM.ne'
    field_simp
  have cost : P.IsCostMin (limitedLiability 0) 0 psi t → ∑ i, P.p1 i * t i = psi / M :=
    fun h => le_antisymm (hbc ▸ h.2 b hbf) (lower t h.1)
  refine ⟨⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩, cost⟩
  · obtain ⟨-, h2, h3⟩ := lln_feasible_iff.1 h.1
    have hc := cost h
    have hs := key t
    rw [hc, mul_div_cancel₀ _ hM.ne'] at hs
    have hnn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm t h3 i
    have hz : ∑ i, P.p1 i * (M - P.lr i) * t i = 0 := le_antisymm (by linarith) hnn
    refine ⟨h3, fun i hi => ?_, by linarith⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm t h3 i).1 hz i (Finset.mem_univ i)
    exact (mul_eq_zero.1 this).resolve_left (mul_pos (hp i) (sub_pos.2 hi)).ne'
  · refine ⟨lln_feasible_iff.2 ⟨lln_participation h3.ge h1, h3.ge, h1⟩, fun s hs => ?_⟩
    refine le_trans (le_of_eq ?_) (lower s hs)
    have hz : ∑ i, P.p1 i * (M - P.lr i) * t i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases (hj i).lt_or_eq with hi | hi
      · rw [h2 i hi, mul_zero]
      · rw [hi, sub_self, mul_zero, zero_mul]
    have := key t
    rw [hz, h3] at this
    rw [eq_div_iff hM.ne']; linarith

/-- **Bang-bang payments** (p. 164). If one outcome `j` has the strictly highest likelihood ratio,
the unique optimal contract pays `ψ / (πⱼ₁ - πⱼ₀)` after `j` and nothing otherwise, and the
agent's rent is `πⱼ₀ ψ / (πⱼ₁ - πⱼ₀)`, positive when `πⱼ₀ > 0`. -/
theorem lln_bang_bang [DecidableEq ι] (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {j : ι}
    (hj : ∀ i, i ≠ j → P.lr i < P.lr j) (hpos : 0 < P.dp j) (t : ι → ℝ) :
    (P.IsCostMin (limitedLiability 0) 0 psi t ↔
      t = fun i => if i = j then psi / (P.p1 j - P.p0 j) else 0) ∧
    (P.IsCostMin (limitedLiability 0) 0 psi t →
      ∑ i, P.p1 i * t i - psi = P.p0 j * psi / (P.p1 j - P.p0 j)) := by
  have hj' : ∀ i, P.lr i ≤ P.lr j := fun i => by
    by_cases h : i = j
    · rw [h]
    · exact (hj i h).le
  obtain ⟨h1, h2⟩ := lln_isCostMin_iff hp hpsi hj' hpos t
  have hd : P.p1 j - P.p0 j ≠ 0 := hpos.ne'
  refine ⟨h1.trans ⟨fun ⟨_, a2, a3⟩ => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have hz : ∀ i, i ≠ j → t i = 0 := fun i hi => a2 i (hj i hi)
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hz i hi, mul_zero])
      fun h => absurd (Finset.mem_univ j) h] at a3
    funext i
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      rw [eq_div_iff hd, mul_comm]; exact a3
    · simp only [h, ite_false]; exact hz i h
  · subst h
    refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
    · by_cases h : i = j
      · simp only [h, ite_true]; exact (div_pos hpsi hpos).le
      · simp only [h, ite_false, le_refl]
    · have : i ≠ j := fun h => by rw [h] at hi; exact lt_irrefl _ hi
      simp only [this, ite_false]
    · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi])
        fun h => absurd (Finset.mem_univ j) h]
      simp only [ite_true]; exact mul_div_cancel₀ _ hd
  · rw [h2 h]
    unfold lr
    have := (hp j).ne'
    field_simp
    ring

/-- **The first-order conditions (4.43)** (p. 164): `λ = 1 / max ratio > 0` and
`ξᵢ = πᵢ₁ - λ Δπᵢ ≥ 0` satisfy `-πᵢ₁ + λ Δπᵢ + ξᵢ = 0` and `ξᵢ tᵢ = 0` at every optimal contract;
at an outcome with a positive payment `λ = πᵢ₁ / (πᵢ₁ - πᵢ₀)`. -/
theorem equation_4_43 (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {j : ι}
    (hj : ∀ i, P.lr i ≤ P.lr j) (hpos : 0 < P.dp j) {t : ι → ℝ}
    (ht : P.IsCostMin (limitedLiability 0) 0 psi t) :
    ∃ (lam : ℝ) (xi : ι → ℝ), 0 < lam ∧ (∀ i, 0 ≤ xi i) ∧
      (∀ i, -P.p1 i + lam * P.dp i + xi i = 0) ∧ (∀ i, xi i * t i = 0) ∧
      ∀ i, 0 < t i → lam = P.p1 i / (P.p1 i - P.p0 i) := by
  have hM : 0 < P.lr j := (lr_pos_iff (hp j)).2 hpos
  obtain ⟨-, h2, -⟩ := (lln_isCostMin_iff hp hpsi hj hpos t).1.1 ht
  have hx : ∀ i, P.p1 i - 1 / P.lr j * P.dp i = P.p1 i * (P.lr j - P.lr i) / P.lr j := by
    intro i
    rw [← P.p1_mul_lr (hp i)]
    field_simp
  refine ⟨1 / P.lr j, fun i => P.p1 i - 1 / P.lr j * P.dp i, one_div_pos.2 hM, fun i => ?_,
    fun i => by ring, fun i => ?_, fun i hi => ?_⟩
  · simp only; rw [hx]
    exact div_nonneg (mul_nonneg (hp i).le (sub_nonneg.2 (hj i))) hM.le
  · simp only
    rcases (hj i).lt_or_eq with h | h
    · rw [h2 i h, mul_zero]
    · rw [hx, h, sub_self, mul_zero, zero_div, zero_mul]
  · have h : P.lr i = P.lr j := by
      rcases (hj i).lt_or_eq with h | h
      · exact absurd (h2 i h) hi.ne'
      · exact h
    rw [← h]; unfold lr; rw [one_div_div]

/-- **Definition 4.2** (Laffont-Martimort, p. 165), the monotone likelihood ratio property:
`(πᵢ₁ - πᵢ₀) / πᵢ₁` is nondecreasing in `i`. -/
def MLRP {κ : Type*} [Fintype κ] [Preorder κ] (Q : InfoStructure κ) : Prop := Monotone Q.lr

/-- **Proposition 4.6** (Laffont-Martimort, p. 165; proof in Appendix 4.3, p. 182), made precise.
Outcomes are ordered, `q₁ < ... < qₙ`, all possible with effort, and effort changes their
distribution. Under MLRP:

(i) there is an optimal contract with nondecreasing payments; it pays only on the set `J` of
outcomes with the highest likelihood ratio, and there its payments are positive and strictly
increasing;

(ii) if the highest outcome alone has the highest likelihood ratio, the optimal contract is unique,
it pays `ψ / (πₙ₁ - πₙ₀)` at the top and nothing below, and is nondecreasing. -/
theorem proposition_4_6 {n : ℕ} {Q : InfoStructure (Fin (n + 1))} (hp : ∀ i, 0 < Q.p1 i)
    (hpsi : 0 < psi) (hne : Q.p0 ≠ Q.p1) (hmlr : Q.MLRP) :
    (∃ t, Q.IsCostMin (limitedLiability 0) 0 psi t ∧ Monotone t ∧
      (∀ i, 0 < t i ↔ Q.lr i = Q.lr (Fin.last n)) ∧
      StrictMonoOn t {i | Q.lr i = Q.lr (Fin.last n)}) ∧
    ((∀ i, i ≠ Fin.last n → Q.lr i < Q.lr (Fin.last n)) →
      ∀ t, Q.IsCostMin (limitedLiability 0) 0 psi t →
        (t = fun i => if i = Fin.last n then
          psi / (Q.p1 (Fin.last n) - Q.p0 (Fin.last n)) else 0) ∧ Monotone t) := by
  classical
  have hj : ∀ i, Q.lr i ≤ Q.lr (Fin.last n) := fun i => hmlr (Fin.le_last i)
  have hpos : 0 < Q.dp (Fin.last n) := by
    obtain ⟨i, hi⟩ := exists_dp_pos hne
    rw [← lr_pos_iff (hp _)] at hi ⊢
    exact hi.trans_le (hj i)
  have hMpos := (lr_pos_iff (hp _)).2 hpos
  constructor
  · let g : Fin (n + 1) → ℝ := fun i =>
      if Q.lr i = Q.lr (Fin.last n) then ((i : ℕ) : ℝ) + 1 else 0
    have hg0 : ∀ i, 0 ≤ g i := fun i => by
      by_cases h : Q.lr i = Q.lr (Fin.last n)
      · simp only [g, h, ite_true]; positivity
      · simp only [g, h, ite_false, le_refl]
    have hgl : 0 < Q.dp (Fin.last n) * g (Fin.last n) := by
      refine mul_pos hpos ?_
      simp only [g, ite_true]; positivity
    have hterm : ∀ i ∈ Finset.univ, 0 ≤ Q.dp i * g i := fun i _ => by
      by_cases h : Q.lr i = Q.lr (Fin.last n)
      · refine mul_nonneg ((lr_pos_iff (hp i)).1 ?_).le (hg0 i)
        rw [h]; exact hMpos
      · simp only [g, h, ite_false, mul_zero, le_refl]
    have hsum : 0 < ∑ i, Q.dp i * g i :=
      Finset.sum_pos' hterm ⟨_, Finset.mem_univ (Fin.last n), hgl⟩
    set K := psi / ∑ i, Q.dp i * g i with hK
    have hK0 : 0 < K := div_pos hpsi hsum
    refine ⟨fun i => K * g i, (lln_isCostMin_iff hp hpsi hj hpos _).1.2
      ⟨fun i => mul_nonneg hK0.le (hg0 i), fun i hi => ?_, ?_⟩, fun a b hab => ?_, fun i => ?_,
      fun a ha b hb hab => ?_⟩
    · simp only [g, hi.ne, ite_false, mul_zero]
    · have : ∀ i, Q.dp i * (K * g i) = K * (Q.dp i * g i) := fun i => by ring
      simp only [this]
      rw [← Finset.mul_sum, hK, div_mul_cancel₀ _ hsum.ne']
    · refine mul_le_mul_of_nonneg_left ?_ hK0.le
      by_cases h : Q.lr a = Q.lr (Fin.last n)
      · have h' : Q.lr b = Q.lr (Fin.last n) := le_antisymm (hj b) (h ▸ hmlr hab)
        simp only [g, h, h', ite_true]
        have : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_le.2 hab
        linarith
      · have : g a = 0 := by simp only [g, h, ite_false]
        rw [this]; exact hg0 b
    · constructor
      · intro h
        by_contra hcon
        simp only [g, hcon, ite_false, mul_zero, lt_irrefl] at h
      · intro h
        refine mul_pos hK0 ?_
        simp only [g, h, ite_true]; positivity
    · refine mul_lt_mul_of_pos_left ?_ hK0
      have ha' : Q.lr a = Q.lr (Fin.last n) := ha
      have hb' : Q.lr b = Q.lr (Fin.last n) := hb
      simp only [g, ha', hb', ite_true]
      have : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_lt.2 hab
      linarith
  · intro hlt t ht
    have h := (lln_bang_bang hp hpsi hlt hpos t).1.1 ht
    refine ⟨h, fun a b hab => ?_⟩
    have hv : 0 ≤ psi / (Q.p1 (Fin.last n) - Q.p0 (Fin.last n)) := (div_pos hpsi hpos).le
    rw [h]; simp only
    by_cases ha : a = Fin.last n
    · have hb : b = Fin.last n := Fin.last_le_iff.1 (ha ▸ hab)
      rw [ha, hb]
    · by_cases hb : b = Fin.last n
      · simp only [ha, hb, ite_true, ite_false]; exact hv
      · simp only [ha, hb, ite_false, le_refl]

/-- **Footnote 9** (p. 165): with two outcomes MLRP is the assumption `π₁ ≥ π₀` of Section 4.2
(there with strict inequality). -/
theorem footnote_4_9 {Q : InfoStructure (Fin 2)} (hp : ∀ i, 0 < Q.p1 i) :
    Q.MLRP ↔ Q.p0 1 ≤ Q.p1 1 := by
  have h0 := Q.p0_sum
  have h1 := Q.p1_sum
  rw [Fin.sum_univ_two] at h0 h1
  have key : Q.lr 0 ≤ Q.lr 1 ↔ Q.p0 1 ≤ Q.p1 1 := by
    unfold lr
    rw [div_le_div_iff₀ (hp 0) (hp 1)]
    have e0 : Q.p1 0 = 1 - Q.p1 1 := by linarith
    have e1 : Q.p0 0 = 1 - Q.p0 1 := by linarith
    rw [e0, e1]
    constructor <;> intro h <;> nlinarith
  rw [← key]
  constructor
  · exact fun h => h (Fin.zero_le 1)
  · intro h a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact h
    · exact absurd hab (by decide)
    · exact le_rfl

/-- An information structure with three outcomes satisfying MLRP with a tie at the top:
`π(1) = (1/3, 1/3, 1/3)`, `π(0) = (1/2, 1/4, 1/4)`. -/
noncomputable def tieExample : InfoStructure (Fin 3) where
  p0 := ![1 / 2, 1 / 4, 1 / 4]
  p1 := ![1 / 3, 1 / 3, 1 / 3]
  p0_nonneg := by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  p1_nonneg := by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  p0_sum := by rw [Fin.sum_univ_three]; norm_num
  p1_sum := by rw [Fin.sum_univ_three]; norm_num

/-- **Proposition 4.6 as printed is false when the highest likelihood ratio is shared** (p. 165;
Appendix 4.3 concedes the indifference). In `tieExample` MLRP holds, and paying `12 ψ` after the
middle output and nothing after the highest one is optimal. -/
theorem proposition_4_6_printed_false (hpsi : 0 < psi) :
    tieExample.MLRP ∧ (∀ i, 0 < tieExample.p1 i) ∧
      tieExample.IsCostMin (limitedLiability 0) 0 psi ![0, 12 * psi, 0] ∧
      ¬ Monotone ![0, 12 * psi, 0] := by
  have hp : ∀ i, 0 < tieExample.p1 i := by
    intro i; fin_cases i <;> norm_num [tieExample]
  have l0 : tieExample.lr 0 = -1 / 2 := by norm_num [lr, tieExample]
  have l1 : tieExample.lr 1 = 1 / 4 := by norm_num [lr, tieExample]
  have l2 : tieExample.lr 2 = 1 / 4 := by norm_num [lr, tieExample]
  refine ⟨fun a b hab => ?_, hp, ?_, fun h => ?_⟩
  · fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, l0, l1, l2]; norm_num)
  · refine (lln_isCostMin_iff (j := 1) hp hpsi (fun i => ?_) ?_ _).1.2
      ⟨fun i => ?_, fun i => ?_, ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, l0, l1, l2] <;> norm_num
    · norm_num [dp, tieExample]
    · fin_cases i
      · simp
      · simp; linarith
      · simp
    · fin_cases i <;> simp [l1, l2]
    · rw [Fin.sum_univ_three]
      simp [dp, tieExample]; ring
  · have := h (show (1 : Fin 3) ≤ 2 by decide)
    simp at this; linarith

/-- The example of p. 165: `π(0) = (1/6, 2/3, 1/6)` and `π(1) = (1/3, 1/3, 1/3)`. -/
noncomputable def nonMonotoneExample : InfoStructure (Fin 3) where
  p0 := ![1 / 6, 2 / 3, 1 / 6]
  p1 := ![1 / 3, 1 / 3, 1 / 3]
  p0_nonneg := by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  p1_nonneg := by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  p0_sum := by rw [Fin.sum_univ_three]; norm_num
  p1_sum := by rw [Fin.sum_univ_three]; norm_num

theorem nonMonotoneExample_p1_pos (i : Fin 3) : 0 < nonMonotoneExample.p1 i := by
  fin_cases i <;> norm_num [nonMonotoneExample]

/-- The likelihood ratios of the example (p. 165) are `1/2, -1, 1/2`, so MLRP fails. -/
theorem example_4_6_not_mlrp :
    nonMonotoneExample.lr 0 = 1 / 2 ∧ nonMonotoneExample.lr 1 = -1 ∧
      nonMonotoneExample.lr 2 = 1 / 2 ∧ ¬ nonMonotoneExample.MLRP := by
  have l0 : nonMonotoneExample.lr 0 = 1 / 2 := by norm_num [lr, nonMonotoneExample]
  have l1 : nonMonotoneExample.lr 1 = -1 := by norm_num [lr, nonMonotoneExample]
  have l2 : nonMonotoneExample.lr 2 = 1 / 2 := by norm_num [lr, nonMonotoneExample]
  refine ⟨l0, l1, l2, fun h => ?_⟩
  have := h (show (0 : Fin 3) ≤ 1 by decide)
  rw [l0, l1] at this; norm_num at this

/-- **All optimal contracts of the example** (p. 165): nothing after the middle output, and
nonnegative payments after the other two outputs that add up to `6 ψ`. Effort is worth inducing
when `(S₁ + S₃) / 6 - S₂ / 3 ≥ 2 ψ`, in particular when `S₃` is large. -/
theorem example_4_6_optimal (hpsi : 0 < psi) (t S : Fin 3 → ℝ) :
    (nonMonotoneExample.IsCostMin (limitedLiability 0) 0 psi t ↔
      0 ≤ t 0 ∧ t 1 = 0 ∧ 0 ≤ t 2 ∧ t 0 + t 2 = 6 * psi) ∧
    (nonMonotoneExample.IsCostMin (limitedLiability 0) 0 psi t →
      (∑ i, nonMonotoneExample.p0 i * (S i - 0) ≤ ∑ i, nonMonotoneExample.p1 i * (S i - t i) ↔
        2 * psi ≤ (S 0 + S 2) / 6 - S 1 / 3)) := by
  obtain ⟨l0, l1, l2, -⟩ := example_4_6_not_mlrp
  have h := lln_isCostMin_iff (P := nonMonotoneExample) (j := 0) nonMonotoneExample_p1_pos hpsi
    (fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, l0, l1, l2] <;>
        norm_num)
    (by norm_num [dp, nonMonotoneExample]) t
  have hd : ∀ x : Fin 3 → ℝ, ∑ i, nonMonotoneExample.dp i * x i =
      (x 0 + x 2) / 6 - x 1 / 3 := by
    intro x
    rw [Fin.sum_univ_three]
    simp [dp, nonMonotoneExample]; ring
  constructor
  · rw [h.1, hd]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := h2 1 (by rw [l0, l1]; norm_num)
      exact ⟨h1 0, h4, h1 2, by rw [h4] at h3; linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun i => ?_, fun i hi => ?_, by rw [h2]; linarith⟩
      · fin_cases i
        · exact h1
        · exact h2.ge
        · exact h3
      · fin_cases i
        · exact absurd hi (lt_irrefl _)
        · exact h2
        · exact absurd hi (by
            simp only [Fin.reduceFinMk, l0, l2]; norm_num)
  · intro ht
    rw [effort_choice_iff, h.2 ht, hd, l0, sub_zero, show psi / (1 / 2) = 2 * psi by ring]

/-- **"The agent must receive the same transfer in both states"** (p. 165) does not follow with a
risk-neutral agent: paying `6 ψ` after the highest output only is optimal too, and this contract is
nondecreasing although MLRP fails. (With a risk-averse agent the claim is true:
`InfoStructure.example_4_6_risk_averse`.) -/
theorem example_4_6_printed_false (hpsi : 0 < psi) :
    nonMonotoneExample.IsCostMin (limitedLiability 0) 0 psi ![0, 0, 6 * psi] ∧
      (![0, 0, 6 * psi] : Fin 3 → ℝ) 0 ≠ (![0, 0, 6 * psi] : Fin 3 → ℝ) 2 ∧
      Monotone ![0, 0, 6 * psi] := by
  refine ⟨(example_4_6_optimal hpsi _ 0).1.2 (by simp; linarith), by simp; linarith,
    fun a b hab => ?_⟩
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide)
    | (simp; try linarith)

end InfoStructure

end Incentives.MoralHazard
