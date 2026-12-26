/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import StrzaleckiDiscreteChoice.WDZTheorem

/-!
# Logit, and where Theorem 10.5 fails as printed

Strzalecki, *Stochastic Choice Theory*, Theorem 10.5 (p. 143) and footnote 8 (p. 144).

* Logit satisfies all conditions; its mixed partial derivatives are
  `(-1)^k k! ρ_{x₀} ρ_{x₁} ⋯ ρ_{x_k}`.
* **The printed "if" is false for three or more goods.** Let one good `o` be available only half of
  the time and let the choice from the available goods be logit. Conditions (i)-(v) hold, but the
  share of `o` never exceeds `1/2`, while in simple IARU it goes to one.
* **The printed "only if" is false.** A smooth distribution of the shocks may have bounded support,
  and then the partial derivatives vanish at some `v`; and with one good condition (ii) fails.
* Footnote 8: conditions (i)-(v) do not imply finite means of the shocks.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Mixed partial derivatives of logit -/

omit [Fintype X] in
/-- The derivative of a logit share in the utility of another good of the menu. -/
theorem softmax_hasDerivAt {A : Finset X} (v : X → ℝ) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) : HasDerivAt (fun t => softmax (Function.update v y t) A x)
      (-(softmax v A x * softmax v A y)) (v y) := by
  have h0 : 0 < ∑ z ∈ A, Real.exp (v z) := softmax_den_pos v ⟨x, hx⟩
  have h1 : HasDerivAt (fun t => ∑ z ∈ A, Real.exp (Function.update v y t z))
      (∑ z ∈ A, if z = y then Real.exp (v y) else 0) (v y) := by
    refine HasDerivAt.fun_sum fun z _ => ?_
    by_cases hz : z = y
    · subst hz
      simpa using Real.hasDerivAt_exp (v z)
    · simpa [Function.update_of_ne hz, hz] using hasDerivAt_const (v y) (Real.exp (v z))
  rw [Finset.sum_ite_eq' , ite_eq_left hy] at h1
  have h2 := (hasDerivAt_const (v y) (Real.exp (v x))).div h1 (by
    rw [Function.update_eq_self]
    exact h0.ne')
  rw [Function.update_eq_self] at h2
  have e : (fun t => softmax (Function.update v y t) A x) =
      (fun _ => Real.exp (v x)) / fun t => ∑ z ∈ A, Real.exp (Function.update v y t z) :=
    funext fun t => by simp [softmax, Function.update_of_ne hxy]
  rw [e]
  convert h2 using 1
  simp only [softmax]
  field_simp
  ring

omit [Fintype X] in
/-- Utilities of goods outside the menu do not matter. -/
theorem softmax_update_of_notMem {A : Finset X} (v : X → ℝ) {x y : X} (hx : x ∈ A) (hy : y ∉ A)
    (t : ℝ) : softmax (Function.update v y t) A x = softmax v A x := by
  have h1 : ∀ z ∈ A, Function.update v y t z = v z := fun z hz =>
    Function.update_of_ne (fun e => hy (by rwa [← e])) _ _
  simp only [softmax, h1 x hx]
  rw [Finset.sum_congr rfl fun z hz => by rw [h1 z hz]]

omit [Fintype X] in
/-- The derivative of a product of logit shares in the utility of a further good. -/
theorem prod_softmax_hasDerivAt {A : Finset X} (v : X → ℝ) {y : X} (hy : y ∈ A) : ∀ m : List X,
    y ∉ m → (∀ z ∈ m, z ∈ A) →
      HasDerivAt (fun t => (m.map (softmax (Function.update v y t) A)).prod)
        (-(m.length * (m.map (softmax v A)).prod * softmax v A y)) (v y)
  | [], _, _ => by simpa using hasDerivAt_const (v y) (1 : ℝ)
  | x :: m, h, hA => by
    have h' := not_or.1 (mt List.mem_cons.2 h)
    have h1 := softmax_hasDerivAt v (hA x List.mem_cons_self) hy (Ne.symm h'.1)
    have h2 := h1.mul (prod_softmax_hasDerivAt v hy m h'.2 fun z hz =>
      hA z (List.mem_cons_of_mem _ hz))
    simp only [Function.update_eq_self] at h2
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine h2.congr_deriv ?_
    push_cast
    ring

omit [Fintype X] in
/-- **The mixed partial derivatives of logit**: along distinct other goods `x₁, …, x_k` of the menu
the derivative of the share of `x₀` is `(-1)^k k! ρ_{x₀} ρ_{x₁} ⋯ ρ_{x_k}`. -/
theorem mixedPartial_softmax {A : Finset X} {x₀ : X} : ∀ (l : List X), (x₀ :: l).Nodup →
    (∀ z ∈ x₀ :: l, z ∈ A) → ∀ v : X → ℝ, mixedPartial (fun w => softmax w A x₀) l v =
      (-1) ^ l.length * (l.length.factorial * ((x₀ :: l).map (softmax v A)).prod)
  | [], _, _, v => by simp [mixedPartial]
  | y :: l, hl, hA, v => by
    have hl' : (x₀ :: l).Nodup ∧ y ∉ x₀ :: l := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hl ⊢
      exact ⟨⟨hl.1.2, hl.2.2⟩, ⟨Ne.symm hl.1.1, hl.2.1⟩⟩
    have hA' : ∀ z ∈ x₀ :: l, z ∈ A := fun z hz => hA z (by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    have hy : y ∈ A := hA y (List.mem_cons_of_mem _ List.mem_cons_self)
    have h1 := ((prod_softmax_hasDerivAt v hy (x₀ :: l) hl'.2 hA').const_mul
      ((-1 : ℝ) ^ l.length * l.length.factorial)).deriv
    have e : (fun t => mixedPartial (fun w => softmax w A x₀) l (Function.update v y t)) =
        fun t => (-1 : ℝ) ^ l.length * l.length.factorial *
          ((x₀ :: l).map (softmax (Function.update v y t) A)).prod := funext fun t => by
      rw [mixedPartial_softmax l hl'.1 hA', mul_assoc]
    rw [mixedPartial, e, h1]
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, Nat.factorial_succ]
    push_cast
    ring

omit [Fintype X] in
/-- The mixed partial derivative along a good outside the menu is zero. -/
theorem mixedPartial_softmax_zero {A : Finset X} {x₀ : X} (hx : x₀ ∈ A) : ∀ (l : List X),
    l.Nodup → (∃ y ∈ l, y ∉ A) → ∀ v : X → ℝ, mixedPartial (fun w => softmax w A x₀) l v = 0
  | [], _, h, _ => by simp at h
  | y :: l, hl, h, v => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.1 hl
    by_cases hyA : y ∈ A
    · have h1 : ∃ z ∈ l, z ∉ A := by
        obtain ⟨z, hz, hzA⟩ := h
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hyA hzA
        · exact ⟨z, hz, hzA⟩
      rw [mixedPartial]
      simp only [mixedPartial_softmax_zero hx l hl h1, deriv_const]
    · have h1 : ∀ t, mixedPartial (fun w => softmax w A x₀) l (Function.update v y t) =
          mixedPartial (fun w => softmax w A x₀) l v := fun t => by
        rw [← mixedPartial_update t l hy]
        simp only [softmax_update_of_notMem _ hx hyA]
      rw [mixedPartial]
      simp only [h1, deriv_const]

omit [Fintype X] in
/-- The mixed partial derivatives of logit have the sign `(-1)^k`. -/
theorem mixedPartial_softmax_pos {A : Finset X} {x₀ : X} {l : List X} (hl : (x₀ :: l).Nodup)
    (hA : ∀ z ∈ x₀ :: l, z ∈ A) (v : X → ℝ) :
    0 < (-1 : ℝ) ^ l.length * mixedPartial (fun w => softmax w A x₀) l v := by
  rw [mixedPartial_softmax l hl hA, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  refine mul_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) (List.prod_pos fun r hr => ?_)
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
  exact softmax_pos v (hA z hz)

omit [DecidableEq X] in
/-- Logit shares are smooth functions of the utilities. -/
theorem contDiff_softmax {n : WithTop ℕ∞} (A : Finset X) {x : X} (hx : x ∈ A) :
    ContDiff ℝ n fun v : X → ℝ => softmax v A x := by
  unfold softmax
  exact (contDiff_apply ℝ ℝ x).exp.div
    (ContDiff.sum fun y _ => (contDiff_apply ℝ ℝ y).exp) fun v => (softmax_den_pos v ⟨x, hx⟩).ne'

/-- **Logit satisfies all conditions of Theorem 10.5**, in the printed and in the corrected form
(with two or more goods for zero limit demand); in particular the conditions are consistent. -/
theorem claim_10_5_logit [Nonempty X] : ContDiff ℝ ⊤ (logitDemand X).P ∧
    TranslationInvariance (logitDemand X) ∧ FullLimitDemand (logitDemand X) ∧
    SymmetricPartials (logitDemand X) ∧ GrossSubstitutes (logitDemand X) ∧
    AlternatingSigns (logitDemand X) ∧ (Nontrivial X → ZeroLimitDemand (logitDemand X)) := by
  have hC : ContDiff ℝ ⊤ (logitDemand X).P :=
    contDiff_pi.2 fun x => contDiff_softmax Finset.univ (Finset.mem_univ x)
  obtain ⟨Ω, _, P, ε, h⟩ := logitDemand_hasSimpleIARU (X := X)
  obtain ⟨h1, h2⟩ := (signs_iff (ρ := logitDemand X)).2 fun v x₀ l hl _ => by
    exact mixedPartial_softmax_pos hl (fun z _ => Finset.mem_univ z) v
  exact ⟨hC, h.translationInvariance, h.fullLimitDemand,
    claim_10_4_logit.symmetricPartials (hC.differentiable (by simp)), h1, h2,
    fun _ => h.zeroLimitDemand⟩

/-! ### The printed conditions are not sufficient -/

/-- Logit among the available goods, when the good `o` is available with probability `1/2` and all
others always are. -/
noncomputable def halfLogit (o : X) (h : 1 < Fintype.card X) : DemandSystem X where
  P v x := (softmax v Finset.univ x +
    if x ∈ Finset.univ.erase o then softmax v (Finset.univ.erase o) x else 0) / 2
  nonneg v x := by
    have h1 := softmax_nonneg v Finset.univ x
    have h2 := softmax_nonneg v (Finset.univ.erase o) x
    split_ifs <;> positivity
  sum_eq_one v := by
    have h1 : (Finset.univ.erase o).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ]
      omega
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_softmax v ⟨o, Finset.mem_univ o⟩,
      Finset.sum_ite_mem, Finset.univ_inter, sum_softmax v h1]
    norm_num

/-- The good that is available half of the time has a share of at most `1/2`. -/
theorem halfLogit_le (o : X) (h : 1 < Fintype.card X) (v : X → ℝ) :
    (halfLogit o h).P v o ≤ 1 / 2 := by
  have h1 := softmax_le_one v (Finset.mem_univ o)
  simp only [halfLogit, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  linarith

/-- The good that is available half of the time violates full limit demand. -/
theorem halfLogit_not_fullLimit (o : X) (h : 1 < Fintype.card X) :
    ¬ FullLimitDemand (halfLogit o h) := fun hF => by
  have h1 := le_of_tendsto (hF 0 o) (Eventually.of_forall fun t => halfLogit_le o h _)
  norm_num at h1

omit [Fintype X] in
/-- The share of a good in a logit menu with another good vanishes as its utility falls. -/
theorem softmax_tendsto_zero {A : Finset X} {x y : X} (hy : y ∈ A)
    (hxy : x ≠ y) (v : X → ℝ) :
    Tendsto (fun t => softmax (Function.update v x t) A x) atBot (𝓝 0) := by
  have h1 : Tendsto (fun t => Real.exp t / Real.exp (v y)) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.div_const (Real.exp (v y))
  refine squeeze_zero (fun t => softmax_nonneg _ _ _) (fun t => ?_) h1
  rw [softmax, Function.update_self]
  refine div_le_div_of_nonneg_left (Real.exp_pos t).le (Real.exp_pos _) ?_
  have h2 := Finset.single_le_sum (f := fun z => Real.exp (Function.update v x t z))
    (fun z _ => (Real.exp_pos _).le) hy
  rwa [Function.update_of_ne hxy.symm] at h2

/-- **The system `halfLogit` satisfies conditions (i)-(v) as printed**, for three or more goods, and
is infinitely often differentiable. -/
theorem halfLogit_conditions (o : X) (h : 3 ≤ Fintype.card X) :
    ContDiff ℝ ⊤ (halfLogit o (by omega)).P ∧ TranslationInvariance (halfLogit o (by omega)) ∧
      ZeroLimitDemand (halfLogit o (by omega)) ∧ SymmetricPartials (halfLogit o (by omega)) ∧
      GrossSubstitutes (halfLogit o (by omega)) ∧ AlternatingSigns (halfLogit o (by omega)) := by
  have hX : Nonempty X := ⟨o⟩
  set B : Finset X := Finset.univ.erase o with hB
  have hBn : B.Nonempty := by
    rw [← Finset.card_pos, hB, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ]
    omega
  have hBC : ∀ x, ContDiff ℝ ⊤ fun v : X → ℝ => if x ∈ B then softmax v B x else 0 := fun x => by
    by_cases hx : x ∈ B
    · simpa [hx] using contDiff_softmax B hx
    · simpa [hx] using contDiff_const
  have hUC : ∀ x, ContDiff ℝ ⊤ fun v : X → ℝ => softmax v Finset.univ x := fun x =>
    contDiff_softmax Finset.univ (Finset.mem_univ x)
  have hC : ContDiff ℝ ⊤ (halfLogit o (by omega)).P :=
    contDiff_pi.2 fun x => ((hUC x).add (hBC x)).div_const 2
  -- the potential
  have hgrad : IsGradient (fun v => (Real.log (∑ x, Real.exp (v x)) +
      Real.log (∑ x ∈ B, Real.exp (v x))) / 2) (halfLogit o (by omega)) := by
    intro v
    have h0 : 0 < ∑ x ∈ B, Real.exp (v x) := softmax_den_pos v hBn
    have h1 : HasFDerivAt (fun v : X → ℝ => ∑ x ∈ B, Real.exp (v x))
        (∑ x ∈ B, Real.exp (v x) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) v :=
      HasFDerivAt.fun_sum fun x _ => (hasFDerivAt_apply x v).exp
    have h2 := ((claim_10_4_logit v).add (h1.log h0.ne')).mul_const (2 : ℝ)⁻¹
    refine HasFDerivAt.congr_fderiv (h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)) ?_
    · simp [div_eq_mul_inv]
    · ext w
      simp only [pairing, logitDemand, halfLogit, ← hB, smul_apply, add_apply, sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have h3 : ∑ x, (if x ∈ B then softmax v B x else 0) * w x =
          (∑ x ∈ B, Real.exp (v x))⁻¹ * ∑ x ∈ B, Real.exp (v x) * w x := by
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by
          rw [softmax]
          ring
      rw [← h3, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
  have hd := hC.differentiable (by simp)
  -- the signs
  obtain ⟨h4, h5⟩ := (signs_iff (ρ := halfLogit o (by omega))).2 fun v x₀ l hl _ => by
    have hlC : ∀ {f : (X → ℝ) → ℝ}, ContDiff ℝ ⊤ f →
        ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) f := fun hf => hf.of_le le_top
    have hprod : ∀ A : Finset X, (∀ z ∈ x₀ :: l, z ∈ A) →
        0 < (-1 : ℝ) ^ l.length * mixedPartial (fun w => softmax w A x₀) l v := fun A hA =>
      mixedPartial_softmax_pos hl hA v
    have hpos := hprod Finset.univ fun z _ => Finset.mem_univ z
    have hnn : 0 ≤ (-1 : ℝ) ^ l.length *
        mixedPartial (fun w => if x₀ ∈ B then softmax w B x₀ else 0) l v := by
      by_cases hx : x₀ ∈ B
      · simp only [hx, ↓reduceIte]
        by_cases hz : ∃ z ∈ l, z ∉ B
        · rw [mixedPartial_softmax_zero hx l (List.nodup_cons.1 hl).2 hz, mul_zero]
        · push Not at hz
          exact (hprod B fun z hzl => (List.mem_cons.1 hzl).elim (fun e => e ▸ hx) (hz z)).le
      · simp only [hx, ↓reduceIte]
        have h6 : ∀ (m : List X) (w : X → ℝ),
            mixedPartial (fun _ : X → ℝ => (0 : ℝ)) m w = 0 := fun m => by
          induction m with
          | nil => exact fun _ => rfl
          | cons y m ih => exact fun w => by simp [mixedPartial, ih]
        rw [h6, mul_zero]
    have e1 : (fun w => (halfLogit o (by omega)).P w x₀) = fun w =>
        1 / 2 * softmax w Finset.univ x₀ + 1 / 2 * if x₀ ∈ B then softmax w B x₀ else 0 := by
      funext w
      simp only [halfLogit, ← hB]
      ring
    rw [e1, mixedPartial_linear _ _ l (hlC (hUC x₀)) (hlC (hBC x₀))]
    linarith
  refine ⟨hC, hgrad.translationInvariance, fun v x => ?_, hgrad.symmetricPartials hd, h4, h5⟩
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ B, y ≠ x := by
    by_contra hne
    push Not at hne
    have h6 : B ⊆ {x} := fun z hz => Finset.mem_singleton.2 (hne z hz)
    have h7 := Finset.card_le_card h6
    rw [hB, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ,
      Finset.card_singleton] at h7
    omega
  have h8 := softmax_tendsto_zero (Finset.mem_univ y) hyx.symm v
  have h9 : Tendsto (fun t => if x ∈ B then softmax (Function.update v x t) B x else 0)
      atBot (𝓝 0) := by
    by_cases hx : x ∈ B
    · simpa only [hx, ↓reduceIte] using softmax_tendsto_zero hy hyx.symm v
    · simpa only [hx, ↓reduceIte] using tendsto_const_nhds
  have h10 := (h8.add h9).div_const 2
  rw [add_zero, zero_div] at h10
  exact h10

/-- **Theorem 10.5, "if", is false as printed for every set with three or more goods** (Strzalecki,
p. 143): some infinitely often differentiable `ρ` satisfies conditions (i)-(v) but is not a simple
IARU. -/
theorem theorem_10_5_printed_false_if (h : 3 ≤ Fintype.card X) : ∃ ρ : DemandSystem X,
    ContDiff ℝ ⊤ ρ.P ∧ (TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧ SymmetricPartials ρ ∧
      GrossSubstitutes ρ ∧ AlternatingSigns ρ) ∧ ¬ HasSimpleIARU ρ := by
  obtain ⟨o⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨h1, h2⟩ := halfLogit_conditions o h
  exact ⟨_, h1, h2, fun ⟨_, _, _, _, hr⟩ => halfLogit_not_fullLimit o _ hr.fullLimitDemand⟩

/-! ### Two goods, and the printed conditions are not necessary -/

/-- The demand system for two goods in which the share of good `0` is `h(v₀ - v₁)`. -/
def binaryDemand (h : ℝ → ℝ) (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1) : DemandSystem (Fin 2) where
  P v := ![h (v 0 - v 1), 1 - h (v 0 - v 1)]
  nonneg v x := by
    fin_cases x
    · exact h0 _
    · exact sub_nonneg.2 (h1 _)
  sum_eq_one v := by simp [Fin.sum_univ_two]

/-- The partial derivatives of a demand system for two goods. -/
theorem binaryDemand_partial {h h' : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1)
    (hd : ∀ t, HasDerivAt h (h' t) t) (v : Fin 2 → ℝ) :
    sharePartial (binaryDemand h h0 h1) 0 1 v = -h' (v 0 - v 1) ∧
      sharePartial (binaryDemand h h0 h1) 1 0 v = -h' (v 0 - v 1) := by
  constructor
  · have h2 : HasDerivAt (fun a => h (v 0 - a)) (h' (v 0 - v 1) * -1) (v 1) :=
      (hd _).comp (v 1) ((hasDerivAt_id (v 1)).const_sub (v 0))
    rw [mul_neg_one] at h2
    rw [← h2.deriv]
    simp [sharePartial, binaryDemand]
  · have h2 : HasDerivAt (fun a => 1 - h (a - v 1)) (-(h' (v 0 - v 1) * 1)) (v 0) :=
      ((hd _).comp (v 0) ((hasDerivAt_id (v 0)).sub_const (v 1))).const_sub 1
    rw [mul_one] at h2
    rw [← h2.deriv]
    simp [sharePartial, binaryDemand]

/-- **Demand for two goods from a distribution function**: if `h` is twice continuously
differentiable with `h' ≥ 0` and limits `0` and `1`, then `(h(v₀ - v₁), 1 - h(v₀ - v₁))` satisfies
the conditions of the corrected Theorem 10.5, and zero limit demand. -/
theorem binaryDemand_conditions {h h' : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1)
    (hC : ContDiff ℝ 2 h) (hd : ∀ t, HasDerivAt h (h' t) t) (hd0 : ∀ t, 0 ≤ h' t)
    (hbot : Tendsto h atBot (𝓝 0)) (htop : Tendsto h atTop (𝓝 1)) :
    ContDiff ℝ 2 (binaryDemand h h0 h1).P ∧ TranslationInvariance (binaryDemand h h0 h1) ∧
      ZeroLimitDemand (binaryDemand h h0 h1) ∧ FullLimitDemand (binaryDemand h h0 h1) ∧
      SymmetricPartials (binaryDemand h h0 h1) ∧ WeakGrossSubstitutes (binaryDemand h h0 h1) ∧
      AlternatingSigns (binaryDemand h h0 h1) := by
  have e1 : ContDiff ℝ 2 fun v : Fin 2 → ℝ => h (v 0 - v 1) :=
    hC.comp ((contDiff_apply ℝ ℝ 0).sub (contDiff_apply ℝ ℝ 1))
  have hlim : ∀ (v : Fin 2 → ℝ), Tendsto (fun t => t - v 1) atBot atBot ∧
      Tendsto (fun t => t - v 1) atTop atTop ∧ Tendsto (fun t => v 0 - t) atBot atTop ∧
      Tendsto (fun t => v 0 - t) atTop atBot := fun v =>
    ⟨tendsto_atBot_add_const_right _ _ tendsto_id, tendsto_atTop_add_const_right _ _ tendsto_id,
      tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop,
      tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot⟩
  refine ⟨contDiff_pi.2 fun x => ?_, fun v k => ?_, fun v x => ?_, fun v x => ?_,
    fun v x y hxy => ?_, fun v x y hxy => ?_, fun v x₀ l _ h2 h3 => ?_⟩
  · fin_cases x
    · exact e1
    · exact contDiff_const.sub e1
  · have e2 : v 0 + k - (v 1 + k) = v 0 - v 1 := by ring
    simp only [binaryDemand, e2]
  · fin_cases x
    · exact hbot.comp (hlim v).1
    · simpa [binaryDemand] using (htop.comp (hlim v).2.2.1).const_sub 1
  · fin_cases x
    · exact htop.comp (hlim v).2.1
    · simpa [binaryDemand] using (hbot.comp (hlim v).2.2.2).const_sub 1
  · obtain ⟨h2, h3⟩ := binaryDemand_partial h0 h1 hd v
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact h2.trans h3.symm
    · exact h3.trans h2.symm
    · exact absurd rfl hxy
  · obtain ⟨h2, h3⟩ := binaryDemand_partial h0 h1 hd v
    have h4 := hd0 (v 0 - v 1)
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact h2.trans_le (by linarith)
    · exact h3.trans_le (by linarith)
    · exact absurd rfl hxy
  · rw [Fintype.card_fin] at h3
    omega

/-- Such a demand system for two goods is a simple IARU. -/
theorem binaryDemand_hasSimpleIARU {h h' : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1)
    (hC : ContDiff ℝ 2 h) (hd : ∀ t, HasDerivAt h (h' t) t) (hd0 : ∀ t, 0 ≤ h' t)
    (hbot : Tendsto h atBot (𝓝 0)) (htop : Tendsto h atTop (𝓝 1)) :
    HasSimpleIARU (binaryDemand h h0 h1) := by
  obtain ⟨c1, c2, -, c4, c5, c6, c7⟩ := binaryDemand_conditions h0 h1 hC hd hd0 hbot htop
  exact (theorem_10_5 (by rw [Fintype.card_fin]; exact_mod_cast c1)).2 ⟨c2, c4, c5, c6, c7.weak⟩

/-- **Theorem 10.5, "only if", is false as printed** (Strzalecki, p. 143): some simple IARU for two
goods is twice continuously differentiable, but `∂ρ₀/∂v₁ = 0` at some `v`, so that condition (iv)
fails. The difference of the shocks has a smooth density on a bounded interval. -/
theorem theorem_10_5_printed_false_only_if : ∃ ρ : DemandSystem (Fin 2), ContDiff ℝ 2 ρ.P ∧
    HasSimpleIARU ρ ∧ (∃ v, sharePartial ρ 0 1 v = 0) ∧ ¬ GrossSubstitutes ρ := by
  have hC : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : ∀ t, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t := fun t =>
    (hC.differentiable (by norm_num) t).hasDerivAt
  have hd0 : ∀ t, 0 ≤ deriv Real.smoothTransition t := fun t =>
    Real.smoothTransition.monotone.deriv_nonneg
  have hbot : Tendsto Real.smoothTransition atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    exact (Real.smoothTransition.zero_of_nonpos ht).symm
  have htop : Tendsto Real.smoothTransition atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact (Real.smoothTransition.one_of_one_le ht).symm
  have h0 := Real.smoothTransition.nonneg
  have h1 := Real.smoothTransition.le_one
  have h2 : sharePartial (binaryDemand Real.smoothTransition h0 h1) 0 1 ![5, 0] = 0 := by
    rw [(binaryDemand_partial h0 h1 hd _).1]
    have h3 : Real.smoothTransition =ᶠ[𝓝 5] fun _ => 1 := by
      filter_upwards [lt_mem_nhds (by norm_num : (1 : ℝ) < 5)] with t ht
      exact Real.smoothTransition.one_of_one_le ht.le
    have h4 := h3.deriv_eq
    simp [h4]
  exact ⟨_, (binaryDemand_conditions h0 h1 hC hd hd0 hbot htop).1,
    binaryDemand_hasSimpleIARU h0 h1 hC hd hd0 hbot htop, ⟨_, h2⟩,
    fun hg => (hg ![5, 0] 0 1 (by decide)).ne h2⟩

/-- **With a single good condition (ii) of Theorem 10.5 fails** (Strzalecki, p. 143): the only good
is always chosen, so that its share does not go to zero. -/
theorem theorem_10_5_printed_false_one_good (h : Fintype.card X = 1) (ρ : DemandSystem X) :
    ¬ ZeroLimitDemand ρ := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h
  intro hz
  have h1 : ∀ v, ρ.P v x = 1 := fun v => by
    rw [← ρ.sum_eq_one v, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
      fun y _ hy => absurd (hx y) hy]
  have h2 := hz 0 x
  simp only [h1] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-! ### Footnote 8: infinite moments -/

/-- **Conditions (i)-(v) do not imply finite means of the shocks** (Strzalecki, footnote 8, p. 144).
The demand system `ρ₀ = 1/2 + arctan(v₀ - v₁)/π` satisfies all of them, also full limit demand, and
is a simple IARU, but in every representation some shock has no finite mean. (The difference of
the shocks has a Cauchy distribution.) -/
theorem claim_10_5_infinite_moments : ∃ ρ : DemandSystem (Fin 2), ContDiff ℝ 2 ρ.P ∧
    (TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧ SymmetricPartials ρ ∧ GrossSubstitutes ρ ∧
      AlternatingSigns ρ) ∧ HasSimpleIARU ρ ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin 2 → ℝ),
      SimpleIARURep P ε ρ → ¬ ∀ x, Integrable (fun ω => ε ω x) P := by
  let h : ℝ → ℝ := fun t => 1 / 2 + Real.arctan t / Real.pi
  have hpi := Real.pi_pos
  have hb : ∀ t, -(1 / 2) < Real.arctan t / Real.pi ∧ Real.arctan t / Real.pi < 1 / 2 := fun t => by
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    constructor
    · rw [lt_div_iff₀ hpi]
      linarith
    · rw [div_lt_iff₀ hpi]
      linarith
  have h0 : ∀ t, 0 ≤ h t := fun t => by
    simp only [h]
    linarith [(hb t).1]
  have h1 : ∀ t, h t ≤ 1 := fun t => by
    simp only [h]
    linarith [(hb t).2]
  have hC : ContDiff ℝ 2 h := contDiff_const.add (Real.contDiff_arctan.div_const _)
  have hd : ∀ t, HasDerivAt h (1 / (1 + t ^ 2) / Real.pi) t := fun t =>
    ((Real.hasDerivAt_arctan t).div_const _).const_add _
  have hd1 : ∀ t : ℝ, 0 < 1 / (1 + t ^ 2) / Real.pi := fun t => by positivity
  have hbot : Tendsto h atBot (𝓝 0) := by
    have h2 := ((tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atBot).1.div_const Real.pi).const_add
      (1 / 2)
    have e : (1 : ℝ) / 2 + -(Real.pi / 2) / Real.pi = 0 := by field_simp; ring
    rwa [e] at h2
  have htop : Tendsto h atTop (𝓝 1) := by
    have h2 := ((tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atTop).1.div_const Real.pi).const_add
      (1 / 2)
    have e : (1 : ℝ) / 2 + Real.pi / 2 / Real.pi = 1 := by field_simp; ring
    rwa [e] at h2
  obtain ⟨c1, c2, c3, -, c5, -, c7⟩ :=
    binaryDemand_conditions h0 h1 hC hd (fun t => (hd1 t).le) hbot htop
  refine ⟨binaryDemand h h0 h1, c1, ⟨c2, c3, c5, fun v x y hxy => ?_, c7⟩,
    binaryDemand_hasSimpleIARU h0 h1 hC hd (fun t => (hd1 t).le) hbot htop, ?_⟩
  · obtain ⟨h2, h3⟩ := binaryDemand_partial h0 h1 hd v
    have h4 := hd1 (v 0 - v 1)
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact h2.trans_lt (by linarith)
    · exact h3.trans_lt (by linarith)
    · exact absurd rfl hxy
  · intro Ω _ P ε hr hint
    have := hr.isProb
    obtain ⟨hfin, -, hgrad⟩ := lemma_10_4 hr hint
    set V : (Fin 2 → ℝ) → ℝ := fun v =>
      socialSurplus P (fun ω x => v x + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩ with hV
    let k : ℝ → ℝ := fun t =>
      t / 2 + (t * Real.arctan t - Real.log (1 + t ^ 2) / 2) / Real.pi
    have hk : ∀ t, HasDerivAt k (h t) t := fun t => by
      have h2 : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have h3 := (((hasDerivAt_id t).mul (Real.hasDerivAt_arctan t)).sub
        ((((hasDerivAt_pow 2 t).const_add 1).log h2.ne').div_const 2)).div_const Real.pi
      refine (((hasDerivAt_id t).div_const 2).add h3).congr_deriv ?_
      simp only [h, id]
      field_simp
      ring
    have hg : ∀ t, HasDerivAt (fun s => V (Function.update 0 0 s)) (h t) t := fun t => by
      have h2 := hgrad.hasDerivAt_update 0 0 t
      simpa [binaryDemand] using h2
    have hconst : ∀ t, V (Function.update 0 0 t) - k t = V (Function.update 0 0 0) - k 0 :=
      fun t => is_const_of_deriv_eq_zero (f := fun s => V (Function.update 0 0 s) - k s)
        (fun s => ((hg s).sub (hk s)).differentiableAt)
        (fun s => ((hg s).sub (hk s)).deriv.trans (sub_self _)) t 0
    have hlow : ∀ t, t + ∫ ω, ε ω 0 ∂P ≤ V (Function.update 0 0 t) := fun t => by
      have h2 : t + ∫ ω, ε ω 0 ∂P = ∫ ω, (t + ε ω 0) ∂P := by
        rw [integral_add (integrable_const t) (hint 0)]
        simp
      rw [h2]
      refine integral_mono ((integrable_const t).add (hint 0)) (hfin _) fun ω => ?_
      simp
    let C : ℝ := V (Function.update 0 0 0) - k 0 - ∫ ω, ε ω 0 ∂P
    have hbound : ∀ t : ℝ, 0 ≤ t → Real.log (1 + t ^ 2) ≤ 2 * Real.pi * C := fun t ht => by
      have h2 := hlow t
      have h3 := hconst t
      have h4 : t * (Real.arctan t / Real.pi) ≤ t * (1 / 2) :=
        mul_le_mul_of_nonneg_left (hb t).2.le ht
      have h5 : k t = t / 2 + t * (Real.arctan t / Real.pi) -
          Real.log (1 + t ^ 2) / (2 * Real.pi) := by
        simp only [k]
        field_simp
        ring
      have h6 : Real.log (1 + t ^ 2) / (2 * Real.pi) ≤ C := by
        simp only [C]
        linarith
      rw [div_le_iff₀ (by positivity)] at h6
      linarith
    have h2 := hbound (Real.exp (Real.pi * |C| + 1)) (Real.exp_pos _).le
    have h3 : 2 * (Real.pi * |C| + 1) ≤ Real.log (1 + Real.exp (Real.pi * |C| + 1) ^ 2) := by
      rw [Real.le_log_iff_exp_le (by positivity), two_mul, Real.exp_add]
      nlinarith [Real.exp_pos (Real.pi * |C| + 1)]
    have h4 : Real.pi * C ≤ Real.pi * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hpi.le
    linarith

end Strzalecki.DiscreteChoice
