/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.FiniteRiskAversion
import MWGPrincipalAgent.Signal

/-!
# Informative signals

Laffont and Martimort, Section 4.7.1 (pp. 167-169). Besides output `i : ι` a signal `s : κ` is
verifiable; both sets are finite.

* `InfoStructure.withSignal` (the table of p. 168: a signal that depends only on effort),
  `InfoStructure.withNoise` (a signal that, given output, does not depend on effort),
  `InfoStructure.marginal` (output alone).
* `proposition_4_7_iff`: the optimal payment does not depend on the signal **if and only if** the
  likelihood ratio does not, if and only if output is a sufficient statistic.
* `proposition_4_7`: a signal depending only on effort is used exactly when it is informative.
* `proposition_4_7_value`: an informative signal strictly lowers the cost of effort;
  `equation_4_53`, `uninformative_no_value`: an uninformative one (or a random transfer) does not.
* `proposition_4_7_marginal_reading_false`: a signal correlated with effort need not be used when
  its information is already in output. `proposition_4_7_needs_risk_aversion`: with a risk-neutral
  agent no signal has value.
-/

namespace Incentives.MoralHazard

namespace InfoStructure

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Output and a signal that depends on effort only, independent of output given effort: the table
of p. 168. -/
def withSignal (P : InfoStructure ι) (N : InfoStructure κ) : InfoStructure (ι × κ) where
  p0 := fun y => P.p0 y.1 * N.p0 y.2
  p1 := fun y => P.p1 y.1 * N.p1 y.2
  p0_nonneg := fun y => mul_nonneg (P.p0_nonneg _) (N.p0_nonneg _)
  p1_nonneg := fun y => mul_nonneg (P.p1_nonneg _) (N.p1_nonneg _)
  p0_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, N.p0_sum, mul_one, P.p0_sum]
  p1_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, N.p1_sum, mul_one, P.p1_sum]

/-- Output and a signal whose distribution `g i` given output does not depend on effort. A contract
on this structure can be read as a contract with random transfers. -/
def withNoise (P : InfoStructure ι) (g : ι → κ → ℝ) (hg0 : ∀ i s, 0 ≤ g i s)
    (hg1 : ∀ i, ∑ s, g i s = 1) : InfoStructure (ι × κ) where
  p0 := fun y => P.p0 y.1 * g y.1 y.2
  p1 := fun y => P.p1 y.1 * g y.1 y.2
  p0_nonneg := fun y => mul_nonneg (P.p0_nonneg _) (hg0 _ _)
  p1_nonneg := fun y => mul_nonneg (P.p1_nonneg _) (hg0 _ _)
  p0_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hg1, mul_one, P.p0_sum]
  p1_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hg1, mul_one, P.p1_sum]

/-- The information structure in which only output is observed. -/
def marginal (Q : InfoStructure (ι × κ)) : InfoStructure ι where
  p0 := fun i => ∑ s, Q.p0 (i, s)
  p1 := fun i => ∑ s, Q.p1 (i, s)
  p0_nonneg := fun _ => Finset.sum_nonneg fun _ _ => Q.p0_nonneg _
  p1_nonneg := fun _ => Finset.sum_nonneg fun _ _ => Q.p1_nonneg _
  p0_sum := by rw [← Fintype.sum_prod_type' (f := fun i s => Q.p0 (i, s))]; exact Q.p0_sum
  p1_sum := by rw [← Fintype.sum_prod_type' (f := fun i s => Q.p1 (i, s))]; exact Q.p1_sum

variable {U : Utility} {U0 psi : ℝ}

theorem marginal_sum (Q : InfoStructure (ι × κ)) (x : ι → ℝ) :
    ∑ y, Q.p0 y * x y.1 = ∑ i, Q.marginal.p0 i * x i ∧
      ∑ y, Q.p1 y * x y.1 = ∑ i, Q.marginal.p1 i * x i := by
  constructor <;>
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [marginal]
    rw [Finset.sum_mul]

/-- A profile that ignores the signal is feasible with the signal exactly when it is without. -/
theorem levelFeasible_ignore_iff [Nonempty κ] (Q : InfoStructure (ι × κ)) {v : ι → ℝ} :
    Q.LevelFeasible U U0 psi (fun y => v y.1) ↔ Q.marginal.LevelFeasible U U0 psi v := by
  unfold LevelFeasible
  rw [(Q.marginal_sum v).1, (Q.marginal_sum v).2]
  refine and_congr_left fun _ => ⟨fun h i => ?_, fun h y => h y.1⟩
  obtain ⟨s⟩ := ‹Nonempty κ›
  exact h (i, s)

theorem levelCost_ignore (Q : InfoStructure (ι × κ)) (v : ι → ℝ) :
    Q.levelCost U (fun y => v y.1) = Q.marginal.levelCost U v :=
  (Q.marginal_sum fun i => U.h (v i)).2

/-- **Proposition 4.7, the exact equivalence** (Laffont-Martimort, p. 169; Holmstrom's sufficient
statistic theorem) for any signal, correlated with output or not. At an interior optimum of a
strictly risk-averse agent, the payment after output `i` does not depend on the signal if and only
if the likelihood ratio at `i` does not. -/
theorem proposition_4_7_iff [Nonempty ι] [Nonempty κ] {Q : InfoStructure (ι × κ)}
    (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hp : ∀ y, 0 < Q.p1 y)
    (hpsi : 0 < psi) {t : ι × κ → ℝ} (ht : Q.IsCostMin U U0 psi t)
    (hint : ∀ y, U.u (t y) ∈ interior U.levels) (i : ι) :
    (∀ s s', t (i, s) = t (i, s')) ↔ ∀ s s', Q.lr (i, s) = Q.lr (i, s') :=
  forall₂_congr fun s s' => (claim_4_payment_order hU hdu hp hpsi ht hint (i, s) (i, s')).2

/-- **Sufficient statistics**: the likelihood ratio does not depend on the signal exactly when
output is sufficient, that is, when the distribution of the signal given output is the same with and
without effort: `π(i, s | e) = π(i | e) g(s | i)`. -/
theorem lr_indep_iff_sufficient {Q : InfoStructure (ι × κ)} [Nonempty κ]
    (hp : ∀ y, 0 < Q.p1 y) :
    (∀ i s s', Q.lr (i, s) = Q.lr (i, s')) ↔
      ∃ g : ι → κ → ℝ, (∀ i, ∑ s, g i s = 1) ∧
        ∀ i s, Q.p0 (i, s) = Q.marginal.p0 i * g i s ∧ Q.p1 (i, s) = Q.marginal.p1 i * g i s := by
  have hm : ∀ i, 0 < Q.marginal.p1 i := fun i =>
    Finset.sum_pos (fun s _ => hp (i, s)) Finset.univ_nonempty
  have hlr : ∀ y, Q.lr y = 1 - Q.p0 y / Q.p1 y := fun y => by
    unfold lr; rw [sub_div, div_self (hp y).ne']
  constructor
  · intro h
    refine ⟨fun i s => Q.p1 (i, s) / Q.marginal.p1 i, fun i => ?_, fun i s => ⟨?_, ?_⟩⟩
    · rw [← Finset.sum_div]; exact div_self (hm i).ne'
    · have h1 : ∀ s', Q.p0 (i, s') = Q.p0 (i, s) / Q.p1 (i, s) * Q.p1 (i, s') := by
        intro s'
        have h2 := h i s s'
        rw [hlr, hlr] at h2
        rw [show Q.p0 (i, s) / Q.p1 (i, s) = Q.p0 (i, s') / Q.p1 (i, s') by linarith,
          div_mul_cancel₀ _ (hp _).ne']
      have h2 : Q.marginal.p0 i = Q.p0 (i, s) / Q.p1 (i, s) * Q.marginal.p1 i := by
        change ∑ s', Q.p0 (i, s') = _ * ∑ s', Q.p1 (i, s')
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s' _ => h1 s'
      rw [h2]
      have := (hm i).ne'
      have := (hp (i, s)).ne'
      field_simp
    · exact (mul_div_cancel₀ _ (hm i).ne').symm
  · rintro ⟨g, -, hg⟩ i s s'
    have key : ∀ s, Q.p0 (i, s) / Q.p1 (i, s) = Q.marginal.p0 i / Q.marginal.p1 i := by
      intro s
      have hgs : g i s ≠ 0 := fun h0 => by
        have := hp (i, s)
        rw [(hg i s).2, h0, mul_zero] at this; exact lt_irrefl _ this
      rw [(hg i s).1, (hg i s).2]
      exact MWG.PrincipalAgent.signal_ratio_indep _ _ _ hgs
    rw [hlr, hlr, key, key]

/-- For a signal that depends on effort only, the likelihood ratio is independent of the signal at
an output possible without effort exactly when the signal is uninformative. -/
theorem withSignal_lr_iff {P : InfoStructure ι} {N : InfoStructure κ} (hP : ∀ i, 0 < P.p1 i)
    (hN : ∀ s, 0 < N.p1 s) {i : ι} (hi : 0 < P.p0 i) :
    (∀ s s', (P.withSignal N).lr (i, s) = (P.withSignal N).lr (i, s')) ↔ N.p0 = N.p1 := by
  have hlr : ∀ s, (P.withSignal N).lr (i, s) = 1 - P.p0 i / P.p1 i * (N.p0 s / N.p1 s) := by
    intro s
    have h1 := (hP i).ne'
    have h2 := (hN s).ne'
    simp only [lr, withSignal]
    field_simp
  have hr : 0 < P.p0 i / P.p1 i := div_pos hi (hP i)
  constructor
  · intro h
    funext s
    have hc : ∀ s', N.p0 s' = N.p0 s / N.p1 s * N.p1 s' := by
      intro s'
      have h1 := h s s'
      rw [hlr, hlr] at h1
      have h2 := mul_left_cancel₀ hr.ne' (by linarith : P.p0 i / P.p1 i * (N.p0 s / N.p1 s) =
        P.p0 i / P.p1 i * (N.p0 s' / N.p1 s'))
      rw [h2, div_mul_cancel₀ _ (hN s').ne']
    have h3 : (1 : ℝ) = N.p0 s / N.p1 s := by
      have := N.p0_sum
      rw [Finset.sum_congr rfl fun s' _ => hc s', ← Finset.mul_sum, N.p1_sum, mul_one] at this
      exact this.symm
    rw [eq_div_iff (hN s).ne', one_mul] at h3
    exact h3.symm
  · intro h s s'
    rw [hlr, hlr, h, div_self (hN s).ne', div_self (hN s').ne']

/-- **Proposition 4.7** (Laffont-Martimort, p. 169), in the model of pp. 167-168 (with any finite
numbers of outputs and signal values). Let the signal depend on effort only. At an interior optimum
the payment ignores the signal, at every output, if and only if the signal is uninformative
(`ν₀ = ν₁`); and an informative signal changes the payment after **every** output that is possible
without effort. -/
theorem proposition_4_7 [Nonempty ι] [Nonempty κ] {P : InfoStructure ι} {N : InfoStructure κ}
    (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hP : ∀ i, 0 < P.p1 i)
    (hN : ∀ s, 0 < N.p1 s) (hpsi : 0 < psi) {t : ι × κ → ℝ}
    (ht : (P.withSignal N).IsCostMin U U0 psi t)
    (hint : ∀ y, U.u (t y) ∈ interior U.levels) :
    ((∀ i s s', t (i, s) = t (i, s')) ↔ N.p0 = N.p1) ∧
      (N.p0 ≠ N.p1 → ∀ i, 0 < P.p0 i → ∃ s s', t (i, s) ≠ t (i, s')) := by
  have hp : ∀ y, 0 < (P.withSignal N).p1 y := fun y => mul_pos (hP _) (hN _)
  have key := proposition_4_7_iff hU hdu hp hpsi ht hint
  have hex : ∃ i, 0 < P.p0 i := by
    by_contra hcon
    push Not at hcon
    have := P.p0_sum
    rw [Finset.sum_eq_zero fun i _ => le_antisymm (hcon i) (P.p0_nonneg i)] at this
    exact zero_ne_one this
  refine ⟨⟨fun h => ?_, fun h i => ?_⟩, fun hne i hi => ?_⟩
  · obtain ⟨i, hi⟩ := hex
    exact (withSignal_lr_iff hP hN hi).1 ((key i).1 (h i))
  · refine (key i).2 fun s s' => ?_
    have h1 : ∀ s, (P.withSignal N).lr (i, s) = P.lr i := fun s => by
      have := (hN s).ne'
      have := (hP i).ne'
      simp only [lr, withSignal, h]
      field_simp
    rw [h1, h1]
  · by_contra hcon
    push Not at hcon
    exact hne ((withSignal_lr_iff hP hN hi).1 ((key i).1 hcon))

/-- **The value of an informative signal** (p. 169: the principal strictly prefers `{q̃, σ̃}`
to `{q̃}`). If the likelihood ratio depends on the signal at some output, the optimal contract that
uses the signal costs strictly less than the optimal contract based on output alone. -/
theorem proposition_4_7_value [Nonempty ι] [Nonempty κ] {Q : InfoStructure (ι × κ)}
    (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hp : ∀ y, 0 < Q.p1 y)
    (hpsi : 0 < psi) {t : ι × κ → ℝ} (ht : Q.IsCostMin U U0 psi t)
    (hint : ∀ y, U.u (t y) ∈ interior U.levels) {t1 : ι → ℝ}
    (ht1 : Q.marginal.IsCostMin U U0 psi t1) (hdep : ∃ i s s', Q.lr (i, s) ≠ Q.lr (i, s')) :
    ∑ y, Q.p1 y * t y < ∑ i, Q.marginal.p1 i * t1 i := by
  have hf : Q.IncentiveFeasible U U0 psi fun y => t1 y.1 := by
    have h1 := (levelFeasible_ignore_iff Q).2 ht1.1.levels
    exact ⟨fun y => ht1.1.1 y.1, h1.2⟩
  have hc := (Q.marginal_sum t1).2
  refine lt_of_le_of_ne (hc ▸ ht.2 _ hf) fun heq => ?_
  have hopt : Q.IsCostMin U U0 psi fun y => t1 y.1 :=
    ⟨hf, fun t' ht' => by rw [hc, ← heq]; exact ht.2 t' ht'⟩
  have he := isCostMin_unique hU hp ht hopt
  obtain ⟨i, s, s', hne⟩ := hdep
  exact hne ((claim_4_payment_order hU hdu hp hpsi ht hint (i, s) (i, s')).2.1 (by rw [he]))

/-- **(4.53)** (pp. 168-169), corrected. Let the signal, given output, not depend on effort. For any
contract `t(σ, q)` the payment `t̂(q) = h(E[u(t(σ, q)) | q])` gives the agent the same expected
utility under both efforts, so the constraints are unchanged, and costs no more; it costs
**strictly** less exactly when, after some possible output, `t` really varies with the signal. (The
book prints a strict inequality for every contract.) With `σ` a randomization device this shows
that random transfers are useless. -/
theorem equation_4_53 (P : InfoStructure ι) {g : ι → κ → ℝ} (hg0 : ∀ i s, 0 ≤ g i s)
    (hg1 : ∀ i, ∑ s, g i s = 1) {t : ι × κ → ℝ} (ht : ∀ y, t y ∈ U.transfers) :
    let th : ι → ℝ := fun i => U.h (∑ s, g i s * U.u (t (i, s)))
    (∀ i, th i ∈ U.transfers) ∧
    ∑ i, P.p0 i * U.u (th i) = ∑ y, (P.withNoise g hg0 hg1).p0 y * U.u (t y) ∧
    ∑ i, P.p1 i * U.u (th i) = ∑ y, (P.withNoise g hg0 hg1).p1 y * U.u (t y) ∧
    ∑ i, P.p1 i * th i ≤ ∑ y, (P.withNoise g hg0 hg1).p1 y * t y ∧
    (U.RiskAverse → (∀ i s, 0 < g i s) →
      ((∃ i s s', 0 < P.p1 i ∧ t (i, s) ≠ t (i, s')) ↔
        ∑ i, P.p1 i * th i < ∑ y, (P.withNoise g hg0 hg1).p1 y * t y)) := by
  intro th
  let G : ι → InfoStructure κ := fun i => ⟨g i, g i, hg0 i, hg0 i, hg1 i, hg1 i⟩
  have hv : ∀ i s, U.u (t (i, s)) ∈ U.levels := fun i s => U.u_mem _ (ht _)
  have hj : ∀ i, ∑ s, g i s * U.u (t (i, s)) ∈ U.levels ∧
      U.h (∑ s, g i s * U.u (t (i, s))) ≤ ∑ s, g i s * t (i, s) := by
    intro i
    have := jensen (P := G i) (hv i)
    rwa [levelCost_u fun s => ht (i, s)] at this
  have hsum : ∀ (p : ι → ℝ) (x : ι × κ → ℝ),
      ∑ y : ι × κ, p y.1 * g y.1 y.2 * x y = ∑ i, p i * ∑ s, g i s * x (i, s) := by
    intro p x
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have hu : ∀ i, U.u (th i) = ∑ s, g i s * U.u (t (i, s)) := fun i => U.u_h _ (hj i).1
  have hterm : ∀ i ∈ Finset.univ, P.p1 i * th i ≤ P.p1 i * ∑ s, g i s * t (i, s) :=
    fun i _ => mul_le_mul_of_nonneg_left (hj i).2 (P.p1_nonneg i)
  refine ⟨fun i => U.h_mem _ (hj i).1, ?_, ?_, ?_, fun hU hg => ⟨?_, fun hlt => ?_⟩⟩
  · simp only [hu, withNoise]; exact (hsum P.p0 fun y => U.u (t y)).symm
  · simp only [hu, withNoise]; exact (hsum P.p1 fun y => U.u (t y)).symm
  · simp only [withNoise]; rw [hsum]; exact Finset.sum_le_sum hterm
  · rintro ⟨i, s, s', hi, hne⟩
    simp only [withNoise]; rw [hsum]
    refine Finset.sum_lt_sum hterm ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left ?_ hi⟩
    by_contra hcon
    have h1 := jensen_eq (P := G i) hU (hg i) (hv i)
      (by rw [levelCost_u fun s => ht (i, s)]; exact not_lt.1 hcon)
    apply hne
    rw [← U.h_u _ (ht (i, s)), ← U.h_u _ (ht (i, s')), h1 s, h1 s']
  · by_contra hcon
    push Not at hcon
    refine absurd hlt (not_lt.2 (le_of_eq ?_))
    simp only [withNoise]; rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (P.p1_nonneg i).lt_or_eq with hi | hi
    · congr 1
      have hκ : Nonempty κ := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        have := hg1 i
        rw [Finset.univ_eq_empty, Finset.sum_empty] at this
        exact zero_ne_one this
      obtain ⟨s0⟩ := hκ
      have e1 : ∑ s, g i s * t (i, s) = t (i, s0) := by
        rw [Finset.sum_congr rfl fun s _ => by rw [hcon i s s0 hi], ← Finset.sum_mul, hg1,
          one_mul]
      have e2 : ∑ s, g i s * U.u (t (i, s)) = U.u (t (i, s0)) := by
        rw [Finset.sum_congr rfl fun s _ => by rw [hcon i s s0 hi], ← Finset.sum_mul, hg1,
          one_mul]
      change ∑ s, g i s * t (i, s) = U.h (∑ s, g i s * U.u (t (i, s)))
      rw [e1, e2, U.h_u _ (ht _)]
    · rw [← hi, zero_mul, zero_mul]

/-- **An uninformative signal has no value** (p. 168), and neither have random transfers: if the
signal, given output, does not depend on effort, a contract that is optimal when only output is
used remains optimal among all contracts that may also use the signal. -/
theorem uninformative_no_value {P : InfoStructure ι} {g : ι → κ → ℝ} (hg0 : ∀ i s, 0 ≤ g i s)
    (hg1 : ∀ i, ∑ s, g i s = 1) {t : ι → ℝ} (ht : P.IsCostMin U U0 psi t) :
    (P.withNoise g hg0 hg1).IsCostMin U U0 psi (fun y => t y.1) ∧
      ∑ y, (P.withNoise g hg0 hg1).p1 y * t y.1 = ∑ i, P.p1 i * t i := by
  have hm0 : (P.withNoise g hg0 hg1).marginal.p0 = P.p0 := by
    funext i; simp only [marginal, withNoise]; rw [← Finset.mul_sum, hg1, mul_one]
  have hm1 : (P.withNoise g hg0 hg1).marginal.p1 = P.p1 := by
    funext i; simp only [marginal, withNoise]; rw [← Finset.mul_sum, hg1, mul_one]
  have hc : ∑ y, (P.withNoise g hg0 hg1).p1 y * t y.1 = ∑ i, P.p1 i * t i := by
    rw [(marginal_sum _ t).2, hm1]
  refine ⟨⟨⟨fun y => ht.1.1 y.1, ?_, ?_⟩, fun t' ht' => ?_⟩, hc⟩
  · rw [(marginal_sum _ fun i => U.u (t i)).1, (marginal_sum _ fun i => U.u (t i)).2, hm0, hm1]
    exact ht.1.2.1
  · rw [(marginal_sum _ fun i => U.u (t i)).2, hm1]; exact ht.1.2.2
  · obtain ⟨h1, h2, h3, h4, -⟩ := equation_4_53 P hg0 hg1 ht'.1
    rw [hc]
    refine (ht.2 _ ⟨h1, ?_, ?_⟩).trans h4
    · rw [h2, h3]; exact ht'.2.1
    · rw [h3]; exact ht'.2.2

/-- **Strict risk aversion is needed in Proposition 4.7.** With a risk-neutral agent and two
outputs, the contract (4.12)-(4.13), which ignores the signal, attains the first-best cost
`U₀ + ψ` and is optimal among all contracts that use the signal, informative or not. -/
theorem proposition_4_7_needs_risk_aversion (B : Binary) (N : InfoStructure κ) (U0 : ℝ) :
    (B.toInfo.withSignal N).IsCostMin riskNeutral U0 B.psi (fun y => (B.binding U0).toFun y.1) ∧
      ∑ y, (B.toInfo.withSignal N).p1 y * (B.binding U0).toFun y.1 = U0 + B.psi := by
  have hm0 : (B.toInfo.withSignal N).marginal.p0 = B.toInfo.p0 := by
    funext i; simp only [marginal, withSignal]; rw [← Finset.mul_sum, N.p0_sum, mul_one]
  have hm1 : (B.toInfo.withSignal N).marginal.p1 = B.toInfo.p1 := by
    funext i; simp only [marginal, withSignal]; rw [← Finset.mul_sum, N.p1_sum, mul_one]
  obtain ⟨b1, b2⟩ := B.binding_constraints U0
  have e1 : ∑ y, (B.toInfo.withSignal N).p1 y * (B.binding U0).toFun y.1 = U0 + B.psi := by
    rw [(marginal_sum _ _).2, hm1, B.toInfo_sum1, B.binding_mean]
  have e0 : ∑ y, (B.toInfo.withSignal N).p0 y * (B.binding U0).toFun y.1 = U0 := by
    rw [(marginal_sum _ _).1, hm0, B.toInfo_sum0, b1, b2]
  refine ⟨⟨⟨fun _ => Set.mem_univ _, ?_, ?_⟩, fun t' ht' => ?_⟩, e1⟩
  · change ∑ y : Bool × κ, _ * (B.binding U0).toFun y.1 ≤
      ∑ y : Bool × κ, _ * (B.binding U0).toFun y.1 - _
    rw [e1, e0]; linarith
  · change U0 ≤ ∑ y : Bool × κ, _ * (B.binding U0).toFun y.1 - _
    rw [e1]; linarith
  · rw [e1]
    have := ht'.2.2
    change U0 ≤ ∑ y : Bool × κ, _ * t' y - _ at this
    linarith

end InfoStructure

/-- The binary signal of p. 167: `σ₁` has probability `n0` without effort and `n1` with effort. -/
def binarySignal (n0 n1 : ℝ) (h0 : 0 ≤ n0) (h0' : n0 ≤ 1) (h1 : 0 ≤ n1) (h1' : n1 ≤ 1) :
    InfoStructure Bool where
  p0 := fun b => if b then n0 else 1 - n0
  p1 := fun b => if b then n1 else 1 - n1
  p0_nonneg := fun b => by cases b <;> simp [h0, h0']
  p1_nonneg := fun b => by cases b <;> simp [h1, h1']
  p0_sum := by simp
  p1_sum := by simp

open InfoStructure in
/-- **(4.49)-(4.52) and the discussion of p. 168**, for two outputs, the binary signal of p. 167
with `0 < ν₀`, `0 < ν₁ < 1`, `0 < π₀`, and `u(t) = log(1 + t)` (so `1/u'(t) = 1 + t`). The optimal
contract exists and is unique, the four first-order conditions hold with positive multipliers, the
payment depends on the signal exactly when `ν₀ ≠ ν₁`, and if `σ₁` is good news, `ν₀ < ν₁`, it is
rewarded after both outputs. -/
theorem equation_4_49_4_52 (B : Binary) (hp0 : 0 < B.p0) {n0 n1 : ℝ} (h0 : 0 < n0) (h0' : n0 ≤ 1)
    (h1 : 0 < n1) (h1' : n1 < 1) (U0 : ℝ) :
    let Q := B.toInfo.withSignal (binarySignal n0 n1 h0.le h0' h1.le h1'.le)
    (∃! t, Q.IsCostMin logUtility U0 B.psi t) ∧ ∀ t, Q.IsCostMin logUtility U0 B.psi t →
      (∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
        1 + t (true, true) = mu + lam * ((B.p1 * n1 - B.p0 * n0) / (B.p1 * n1)) ∧
        1 + t (true, false) =
          mu + lam * ((B.p1 * (1 - n1) - B.p0 * (1 - n0)) / (B.p1 * (1 - n1))) ∧
        1 + t (false, true) =
          mu + lam * (((1 - B.p1) * n1 - (1 - B.p0) * n0) / ((1 - B.p1) * n1)) ∧
        1 + t (false, false) = mu + lam *
          (((1 - B.p1) * (1 - n1) - (1 - B.p0) * (1 - n0)) / ((1 - B.p1) * (1 - n1)))) ∧
      ((t (true, true) = t (true, false) ∧ t (false, true) = t (false, false)) ↔ n0 = n1) ∧
      (n0 < n1 → t (true, false) < t (true, true) ∧ t (false, false) < t (false, true)) := by
  intro Q
  set N := binarySignal n0 n1 h0.le h0' h1.le h1'.le with hN
  have hN1 : ∀ s, 0 < N.p1 s := fun s => by
    cases s
    · simpa [hN, binarySignal] using h1'
    · simpa [hN, binarySignal] using h1
  have hQ : ∀ y, 0 < Q.p1 y := fun y => mul_pos (B.toInfo_p1_pos _) (hN1 _)
  have hint : ∀ x : ℝ, x ∈ interior logUtility.levels := fun x => by
    change x ∈ interior Set.univ; simp
  have hne : Q.p0 ≠ Q.p1 := fun h => by
    have h2 := congrFun h (true, true)
    have h3 := congrFun h (true, false)
    simp only [Q, withSignal, binarySignal, Binary.toInfo, ite_true, Bool.false_eq_true,
      ite_false] at h2 h3
    linarith [B.p0_lt_p1]
  have hfeas := (feasible_iff_of_univ (P := Q) (U := logUtility) (U0 := U0) rfl B.psi_pos).2 hne
  obtain ⟨v, hv⟩ := hfeas
  refine ⟨exists_isCostMin logUtility_riskAverse logUtility_closed hQ B.psi_pos
    ⟨_, hv.contract⟩, fun t ht => ?_⟩
  have hm := (isCostMin_iff_levelMin ht.1.1).1 ht
  obtain ⟨lam, mu, l1, l2, l3, -, -⟩ := equation_4_46_4_48 logUtility_riskAverse
    logUtility_marginal hQ B.psi_pos hm fun i => hint _
  have l4 : ∀ y, 1 + t y = mu + lam * Q.lr y := fun y => by
    have := l3 y
    rwa [logUtility.h_u _ (ht.1.1 y), one_div_one_div] at this
  have hord := claim_4_payment_order logUtility_riskAverse logUtility_marginal hQ B.psi_pos ht
    fun i => hint _
  have hq1 := sub_pos.2 B.p1_lt_one
  have hq0 := sub_pos.2 B.p0_lt_one
  have hp1 := B.p1_pos
  have hn1 := sub_pos.2 h1'
  refine ⟨⟨lam, mu, l1, l2, ?_, ?_, ?_, ?_⟩, ?_, fun hlt => ⟨?_, ?_⟩⟩
  · rw [l4]; simp [lr, Q, withSignal, binarySignal, Binary.toInfo]
  · rw [l4]; simp [lr, Q, withSignal, binarySignal, Binary.toInfo]
  · rw [l4]; simp [lr, Q, withSignal, binarySignal, Binary.toInfo]
  · rw [l4]; simp [lr, Q, withSignal, binarySignal, Binary.toInfo]
  · have h7 := (proposition_4_7 logUtility_riskAverse logUtility_marginal B.toInfo_p1_pos hN1
      B.psi_pos ht fun i => hint _).1
    have e1 : (N.p0 = N.p1) ↔ n0 = n1 := by
      constructor
      · intro h
        have := congrFun h true
        simpa [hN, binarySignal] using this
      · intro h
        funext s; cases s <;> simp [hN, binarySignal, h]
    rw [← e1, ← h7]
    constructor
    · rintro ⟨a1, a2⟩ i s s'
      cases i <;> cases s <;> cases s' <;> first | rfl | exact a1 | exact a1.symm | exact a2 |
        exact a2.symm
    · exact fun h => ⟨h _ _ _, h _ _ _⟩
  · refine (hord _ _).1.2 ?_
    simp only [lr, Q, withSignal, binarySignal, Binary.toInfo, ite_true, Bool.false_eq_true,
      ite_false]
    rw [div_lt_div_iff₀ (mul_pos hp1 hn1) (mul_pos hp1 h1)]
    have := mul_pos (mul_pos hp1 hp0) (sub_pos.2 hlt)
    nlinarith
  · refine (hord _ _).1.2 ?_
    simp only [lr, Q, withSignal, binarySignal, Binary.toInfo, ite_true, Bool.false_eq_true,
      ite_false]
    rw [div_lt_div_iff₀ (mul_pos hq1 hn1) (mul_pos hq1 h1)]
    have := mul_pos (mul_pos hq1 hq0) (sub_pos.2 hlt)
    nlinarith

open InfoStructure in
/-- **"Any signal informative on effort should be used" fails for signals correlated with output**
(p. 169, read outside the model of p. 167). With `(π₀, π₁) = (1/4, 1/2)`, let the signal be a noisy
copy of output, equal to it with probability `3/4`. The signal is informative: `σ₁` has probability
`1/2` with effort and `3/8` without. But the unique optimal contract ignores it, because the
likelihood ratio given output does not depend on it. -/
theorem proposition_4_7_marginal_reading_false (U0 : ℝ) :
    ∃ Q : InfoStructure (Bool × Bool), (∀ y, 0 < Q.p1 y) ∧ (∀ y, 0 < Q.p0 y) ∧
      ∑ i, Q.p1 (i, true) = 1 / 2 ∧ ∑ i, Q.p0 (i, true) = 3 / 8 ∧
      ∃ t, Q.IsCostMin logUtility U0 1 t ∧ (∀ t', Q.IsCostMin logUtility U0 1 t' → t' = t) ∧
        ∀ i s s', t (i, s) = t (i, s') := by
  let B := Binary.instanceA
  let g : Bool → Bool → ℝ := fun i s => if i = s then 3 / 4 else 1 / 4
  have hg : ∀ i s, 0 < g i s := fun i s => by cases i <;> cases s <;> norm_num [g]
  have hg1 : ∀ i, ∑ s, g i s = 1 := fun i => by cases i <;> norm_num [g]
  let Q := B.toInfo.withNoise g (fun i s => (hg i s).le) hg1
  have hQ : ∀ y, 0 < Q.p1 y := fun y => mul_pos (B.toInfo_p1_pos _) (hg _ _)
  have hQ0 : ∀ y, 0 < Q.p0 y := fun y => by
    refine mul_pos ?_ (hg _ _)
    obtain ⟨i, s⟩ := y
    cases i <;> norm_num [B, Binary.instanceA, Binary.toInfo]
  have h0 := (proposition_4_4_instance B U0).2.2
  have h1 := Binary.isCostMin_iff_info.1 h0
  have h2 := (uninformative_no_value (fun i s => (hg i s).le) hg1 h1).1
  refine ⟨Q, hQ, hQ0, ?_, ?_, _, h2, fun t' ht' =>
    isCostMin_unique logUtility_riskAverse hQ ht' h2, fun _ _ _ => rfl⟩
  · norm_num [Q, withNoise, g, B, Binary.instanceA, Binary.toInfo]
  · norm_num [Q, withNoise, g, B, Binary.instanceA, Binary.toInfo]

end Incentives.MoralHazard
