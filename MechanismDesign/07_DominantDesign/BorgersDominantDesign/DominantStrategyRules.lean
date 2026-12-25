/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.Definitions
import BorgersIncentiveCompatibility.AppliedModels
import BorgersIncentiveCompatibility.DirectMechanisms
import BorgersIncentiveCompatibility.PaymentScheme

/-!
# Dominant strategy incentive compatibility

Börgers, Sections 7.1 and 7.2 (pp. 130-132): the revelation principle, dominant strategy mechanisms
are Bayesian incentive-compatible for every prior, deterministic payments, and Propositions 7.1
(cyclical monotonicity) and 7.2 (one-dimensional type spaces). Proposition 7.3 is in
`TransferEquivalence`.

The propositions of Chapter 5 are applied to every agent and every vector of types of the others;
`dsImplementable_iff_sections` puts the transfers together.
-/

universe w

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*} [DecidableEq ι]

/-! ## The revelation principle -/

/-- **Text of Section 7.2** (Börgers, p. 131), the revelation principle. In a mechanism with
strategy sets `S i`, outcome function `g` and payments `p`, let `σ i` prescribe a dominant strategy
to every type of every agent `i`. Then the direct mechanism which carries out these strategies is
dominant strategy incentive-compatible. -/
theorem claim_7_2_revelation_principle {S : ι → Type*} (u : (i : ι) → A → Θ i → ℝ)
    (g : ((i : ι) → S i) → A) (p : ι → ((i : ι) → S i) → ℝ) (σ : (i : ι) → Θ i → S i)
    (hσ : ∀ i (x : Θ i) (s : (j : ι) → S j), u i (g s) x - p i s ≤
      u i (g (Function.update s i (σ i x))) x - p i (Function.update s i (σ i x))) :
    IsDSIC u (fun θ => g fun j => σ j (θ j)) (fun i θ => p i fun j => σ j (θ j)) := by
  intro θ i x
  have h1 := hσ i (θ i) (fun j => σ j (Function.update θ i x j))
  have h2 : Function.update (fun j => σ j (Function.update θ i x j)) i (σ i (θ i)) =
      fun j => σ j (θ j) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rwa [h2] at h1

/-- The revelation principle as an equivalence (Börgers, p. 131): the decision rules and transfers
which dominant strategies generate in some mechanism are exactly the dominant strategy
incentive-compatible direct mechanisms. -/
theorem claim_7_2_revelation_principle_iff {κ : Type*} {T : κ → Type w} [DecidableEq κ]
    (u : (i : κ) → A → T i → ℝ) (q : ((i : κ) → T i) → A) (t : κ → ((i : κ) → T i) → ℝ) :
    IsDSIC u q t ↔ ∃ (S : κ → Type w) (g : ((i : κ) → S i) → A) (p : κ → ((i : κ) → S i) → ℝ)
      (σ : (i : κ) → T i → S i),
      (∀ i (x : T i) (s : (j : κ) → S j), u i (g s) x - p i s ≤
        u i (g (Function.update s i (σ i x))) x - p i (Function.update s i (σ i x))) ∧
      (∀ θ, g (fun j => σ j (θ j)) = q θ) ∧ ∀ i θ, p i (fun j => σ j (θ j)) = t i θ := by
  constructor
  · intro h
    refine ⟨T, q, t, fun _ => id, fun i x s => ?_, fun _ => rfl, fun _ _ => rfl⟩
    simpa using h (Function.update s i x) i (s i)
  · rintro ⟨S, g, p, σ, hσ, hq, ht⟩
    have h := claim_7_2_revelation_principle u g p σ hσ
    simpa only [hq, ht] using h

/-! ## Bayesian incentive compatibility and random payments -/

/-- **Text of Section 7.1** (Börgers, p. 130). A dominant strategy incentive-compatible mechanism is
Bayesian incentive-compatible for every prior: for every belief `μ` about the type vector (only the
types of the others matter), possibly dependent on the own type `x`, the expected utility of the
report `x` is at least that of any report `y`. -/
theorem claim_7_1_bayesian [∀ i, MeasurableSpace (Θ i)] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} (h : IsDSIC u q t) (i : ι)
    (x y : Θ i) (μ : MeasureTheory.Measure ((i : ι) → Θ i))
    (hint : ∀ z : Θ i, MeasureTheory.Integrable (fun θ => u i (q (Function.update θ i z)) x -
      t i (Function.update θ i z)) μ) :
    ∫ θ, (u i (q (Function.update θ i y)) x - t i (Function.update θ i y)) ∂μ ≤
      ∫ θ, (u i (q (Function.update θ i x)) x - t i (Function.update θ i x)) ∂μ :=
  MeasureTheory.integral_mono (hint y) (hint x) fun θ => by
    simpa using h (Function.update θ i x) i y

/-- **Text after Definition 7.1** (Börgers, p. 131). With random payments of finite mean, incentive
compatibility and individual rationality in expected payments hold if and only if they hold for the
direct mechanism that charges the mean payments. -/
theorem claim_7_2_deterministic_payments (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (a : ι → A) (μ : ι → ((i : ι) → Θ i) → MeasureTheory.Measure ℝ)
    [∀ i θ, MeasureTheory.IsProbabilityMeasure (μ i θ)]
    (hμ : ∀ i θ, MeasureTheory.Integrable (fun s : ℝ => s) (μ i θ)) :
    ((∀ θ i (x : Θ i), ∫ s, (u i (q (Function.update θ i x)) (θ i) - s) ∂μ i (Function.update θ i x)
        ≤ ∫ s, (u i (q θ) (θ i) - s) ∂μ i θ) ↔ IsDSIC u q fun i θ => ∫ s, s ∂μ i θ) ∧
      ((∀ i θ, u i (a i) (θ i) ≤ ∫ s, (u i (q θ) (θ i) - s) ∂μ i θ) ↔
        IsExPostIR u q (fun i θ => ∫ s, s ∂μ i θ) a) := by
  have key : ∀ i θ (c : ℝ), ∫ s, (c - s) ∂μ i θ = c - ∫ s, s ∂μ i θ := fun i θ c => by
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _) (hμ i θ)]
    simp
  simp only [key]
  exact ⟨Iff.rfl, Iff.rfl⟩

omit [DecidableEq ι] in
/-- **Text after Definition 7.1** (Börgers, p. 131), on budget balance with random payments. If
random payments add up to zero with probability one, then the mean payments add up to zero. -/
theorem claim_7_2_mean_balance [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (t : ι → ((i : ι) → Θ i) → Ω → ℝ)
    (hint : ∀ i θ, MeasureTheory.Integrable (t i θ) μ)
    (hbal : ∀ θ, ∀ᵐ ω ∂μ, ∑ i, t i θ ω = 0) :
    IsBudgetBalanced fun i θ => ∫ ω, t i θ ω ∂μ := by
  intro θ
  simp only
  rw [← MeasureTheory.integral_finsetSum _ fun i _ => hint i θ,
    MeasureTheory.integral_congr_ae (hbal θ)]
  simp

/-- The converse of `claim_7_2_mean_balance` fails, so for budget balance random payments matter:
two fair coins, one for each agent, give payments with mean zero which do not add up to zero. This
is the reason why the text calls budget balance more delicate (Börgers, p. 131). -/
theorem claim_7_2_balance_delicate :
    ∃ t : Fin 2 → Bool × Bool → ℝ, (∀ i, ∑ ω, (1 / 4 : ℝ) * t i ω = 0) ∧
      ∃ ω, ∑ i, t i ω ≠ 0 := by
  refine ⟨![fun ω => if ω.1 then 1 else -1, fun ω => if ω.2 then 1 else -1], fun i => ?_,
    (true, true), ?_⟩
  · fin_cases i <;> simp [Fintype.sum_prod_type]
  · simp [Fin.sum_univ_two]

/-! ## Propositions 7.1 and 7.2 -/

/-- **Proposition 7.1** (Börgers, p. 131). The decision rule `q` is part of a dominant strategy
incentive-compatible direct mechanism if and only if, for every agent `i` and all types `θ₋ᵢ` of the
others, it is cyclically monotone in the type of `i`. The sum of the book is written out in
`proposition_7_1_sum`. -/
theorem proposition_7_1 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} :
    DSImplementable u q ↔
      ∀ i θ, IncentiveCompatibility.CyclicallyMonotone (u i) (sectionRule q i θ) :=
  dsImplementable_iff_sections.trans
    (forall₂_congr fun i _ => IncentiveCompatibility.proposition_5_2 (u i) _)

/-- **Proposition 7.1** (Börgers, p. 131), with the sum written out: `x 0, …, x k` with
`x k = x 0` is a sequence of types of agent `i`, and `q (xκ, θ₋ᵢ)` is the alternative `a^κ`. -/
theorem proposition_7_1_sum {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} :
    DSImplementable u q ↔ ∀ i (θ : (i : ι) → Θ i) (k : ℕ) (x : ℕ → Θ i), x k = x 0 →
      ∑ κ ∈ Finset.range k, (u i (q (Function.update θ i (x κ))) (x (κ + 1)) -
        u i (q (Function.update θ i (x κ))) (x κ)) ≤ 0 :=
  proposition_7_1

/-- An implementable rule is weakly monotone in the type of every agent: Proposition 5.1 for every
agent (Börgers, p. 136). -/
theorem DSImplementable.weaklyMonotoneInEach {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} (h : DSImplementable u q) : WeaklyMonotoneInEach u q :=
  fun i θ => IncentiveCompatibility.proposition_5_1 (dsImplementable_iff_sections.1 h i θ)

/-- Proposition 7.2 without finiteness of `A` and boundedness of the type spaces. -/
theorem proposition_7_2_general {u : (i : ι) → A → Θ i → ℝ} {R : ι → A → A → Prop}
    (hR : ∀ i, IncentiveCompatibility.IsCompleteTransitive (R i))
    (h1 : ∀ i, IncentiveCompatibility.OneDimensional (u i) (R i)) (q : ((i : ι) → Θ i) → A) :
    (∃ t, IsDSIC u q t) ↔
      ∀ i θ, IncentiveCompatibility.MonotoneWrt (u i) (R i) (sectionRule q i θ) :=
  dsImplementable_iff_sections.trans (forall₂_congr fun i _ =>
    (IncentiveCompatibility.claim_5_6_equivalences (hR i) (h1 i) _).1)

/-- **Proposition 7.2** (Börgers, p. 132). Let `A` be finite and let every type space be bounded and
one-dimensional with respect to the order `R i` of the alternatives. There are transfers which make
`q` dominant strategy incentive-compatible if and only if, for every agent `i` and all types of the
others, `q` is monotone in the type of `i` with respect to `R i`. -/
theorem proposition_7_2 [Finite A] {u : (i : ι) → A → Θ i → ℝ} {R : ι → A → A → Prop}
    (hR : ∀ i, IncentiveCompatibility.IsCompleteTransitive (R i))
    (_hb : ∀ i, IncentiveCompatibility.BoundedTypeSpace (u i))
    (h1 : ∀ i, IncentiveCompatibility.OneDimensional (u i) (R i)) (q : ((i : ι) → Θ i) → A) :
    (∃ t, IsDSIC u q t) ↔
      ∀ i θ, IncentiveCompatibility.MonotoneWrt (u i) (R i) (sectionRule q i θ) :=
  proposition_7_2_general hR h1 q

/-! ## An instance: a public project -/

open Classical in
/-- An instance of Proposition 7.2 with two agents: types in `[0, 1]`, a project worth `θᵢ` to agent
`i`, carried out if the sum of the types is at least one. The hypotheses hold with the order
"project above no project", the rule is monotone and not constant, so that it is implementable. -/
theorem proposition_7_2_instance :
    let v : Bool → ℝ := fun a => if a = true then 1 else 0
    let u : (i : Fin 2) → Bool → Set.Icc (0 : ℝ) 1 → ℝ := fun _ =>
      IncentiveCompatibility.scaledUtility (Set.Icc 0 1) v
    let R : Fin 2 → Bool → Bool → Prop := fun _ a b => v b ≤ v a
    let q : (Fin 2 → Set.Icc (0 : ℝ) 1) → Bool := fun θ => decide ((1 : ℝ) ≤ θ 0 + θ 1)
    (∀ i, IncentiveCompatibility.IsCompleteTransitive (R i)) ∧
      (∀ i, IncentiveCompatibility.BoundedTypeSpace (u i)) ∧
      (∀ i, IncentiveCompatibility.OneDimensional (u i) (R i)) ∧
      (∀ i θ, IncentiveCompatibility.MonotoneWrt (u i) (R i) (sectionRule q i θ)) ∧
      Function.Surjective q ∧ DSImplementable u q := by
  intro v u R q
  have hR : ∀ i, IncentiveCompatibility.IsCompleteTransitive (R i) :=
    fun _ => IncentiveCompatibility.isCompleteTransitive_of_function v
  have h1 : ∀ i, IncentiveCompatibility.OneDimensional (u i) (R i) :=
    fun _ => IncentiveCompatibility.claim_5_6_linear_oneDimensional _ v
  have hm : ∀ i θ, IncentiveCompatibility.MonotoneWrt (u i) (R i) (sectionRule q i θ) := by
    intro i θ
    refine IncentiveCompatibility.claim_5_6_linear_monotone.2 fun x y hxy => ?_
    have hxy' : (x : ℝ) ≤ y := hxy
    have key : sectionRule q i θ x = true → sectionRule q i θ y = true := by
      fin_cases i <;> simp only [q, sectionRule, decide_eq_true_eq] <;> intro h
      · simp at h ⊢; linarith
      · simp at h ⊢; linarith
    by_cases hx : sectionRule q i θ x = true
    · simp [v, hx, key hx]
    · simp only [v, hx, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
  refine ⟨hR, fun _ => ⟨2, two_pos, fun a a' θ => ?_⟩, h1, hm, fun b => ?_,
    (proposition_7_2_general hR h1 q).2 hm⟩
  · have h0 := θ.2.1
    have h2 := θ.2.2
    cases a <;> cases a' <;> simp [u, v, IncentiveCompatibility.scaledUtility] <;>
      constructor <;> linarith
  · cases b
    · exact ⟨fun _ => ⟨0, by norm_num⟩, by simp [q]⟩
    · exact ⟨fun _ => ⟨1, by norm_num⟩, by simp [q]⟩

end Borgers.DominantDesign
