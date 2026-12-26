/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.LinearAlternative
import StrzaleckiDynamicChoice.JointChoice

/-!
# Joint revealed stochastic preference and joint Coherency

Strzalecki, *Stochastic Choice Theory*, Section 7.2 (p. 103): dynamic random utility is
characterized by a joint version of ARSP (Axiom 2.10) and by a joint version of Coherency (Axiom
2.11), for finite sets `X₁`, `X₂` of any size and any collection of observed pairs of menus. The
book cites this from Chambers, Masatlioglu and Turansick and from Li; here it is proved
(`claim_7_2_joint_arsp`).

The proof is a statement about finite linear systems (`linear_system_tfae`): Farkas' lemma gives
Coherency, and rounding the weights to natural numbers gives ARSP.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility
open CE.StochasticChoice (StrictUtility)

universe u v

/-! ### Finite linear systems -/

/-- **A finite system `p = W ν`, `ν ≥ 0`, `∑ ν = 1`**, where `W ≥ 0`, `p ≥ 0` and all columns of `W`
and the vector `p` have the same sum `K ≠ 0`. It is solvable iff `λ · W ≥ 0` implies `λ · p ≥ 0` for
all real weights `λ`, and iff for all natural weights `m` some column `θ` has
`m · p ≤ m · W^θ`. -/
theorem linear_system_tfae {I Θ : Type*} [Fintype I] [Fintype Θ] [Nonempty Θ] {W : I → Θ → ℝ}
    {p : I → ℝ} (hW : ∀ i θ, 0 ≤ W i θ) (hp : ∀ i, 0 ≤ p i) {K : ℝ} (hK : K ≠ 0)
    (hWK : ∀ θ, ∑ i, W i θ = K) (hpK : ∑ i, p i = K) :
    List.TFAE [∃ ν : Θ → ℝ, (∀ θ, 0 ≤ ν θ) ∧ ∑ θ, ν θ = 1 ∧ ∀ i, p i = ∑ θ, ν θ * W i θ,
      ∀ l : I → ℝ, (∀ θ, 0 ≤ ∑ i, l i * W i θ) → 0 ≤ ∑ i, l i * p i,
      ∀ m : I → ℕ, ∃ θ, ∑ i, (m i : ℝ) * p i ≤ ∑ i, (m i : ℝ) * W i θ] := by
  have key : ∀ ν : Θ → ℝ, (∀ i, p i = ∑ θ, ν θ * W i θ) → ∀ l : I → ℝ,
      ∑ i, l i * p i = ∑ θ, ν θ * ∑ i, l i * W i θ := by
    intro ν h l
    simp only [h, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun i _ => by ring
  tfae_have 1 → 3 := by
    rintro ⟨ν, h0, h1, h⟩ m
    obtain ⟨θ, hθ⟩ := Finite.exists_max fun θ => ∑ i, (m i : ℝ) * W i θ
    refine ⟨θ, ?_⟩
    rw [key ν h]
    calc _ ≤ ∑ θ', ν θ' * ∑ i, (m i : ℝ) * W i θ :=
          Finset.sum_le_sum fun θ' _ => mul_le_mul_of_nonneg_left (hθ θ') (h0 θ')
      _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
  tfae_have 3 → 2 := by
    intro h l hl
    by_contra hneg
    rw [not_le] at hneg
    let C : ℝ := ∑ i, |l i|
    have hC : ∀ i, 0 ≤ C - l i := fun i => by
      have h1 : |l i| ≤ C := Finset.single_le_sum (f := fun j => |l j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [le_abs_self (l i)]
    let S : ℝ := ∑ i, l i * p i
    have hS : S < 0 := hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (K / (-S))
    rw [div_lt_iff₀ (by linarith)] at hn
    obtain ⟨θ, hθ⟩ := h fun i => ⌊(n : ℝ) * (C - l i)⌋₊
    have h1 : ∑ i, (⌊(n : ℝ) * (C - l i)⌋₊ : ℝ) * W i θ ≤ n * (C * K) := by
      have h2 : ∑ i, (⌊(n : ℝ) * (C - l i)⌋₊ : ℝ) * W i θ ≤ ∑ i, n * (C - l i) * W i θ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hC i))) (hW i θ)
      have h3 : ∑ i, n * (C - l i) * W i θ = n * (C * K - ∑ i, l i * W i θ) := by
        rw [← hWK θ, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith [hl θ]) (Nat.cast_nonneg n))
    have h4 : n * (C * K - S) - K ≤ ∑ i, (⌊(n : ℝ) * (C - l i)⌋₊ : ℝ) * p i := by
      have h5 : n * (C * K - S) - K = ∑ i, (n * (C - l i) - 1) * p i := by
        simp only [S]
        rw [← hpK, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h5]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (by linarith [Nat.lt_floor_add_one ((n : ℝ) * (C - l i))]) (hp i)
    have h6 := h4.trans (hθ.trans h1)
    nlinarith
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨ν, h0, h1⟩ := (CE.Foundations.farkas_equations (K := ℝ) W p).2 h
    have h2 : ∀ i, p i = ∑ θ, ν θ * W i θ := fun i => (h1 i).symm.trans
      (Finset.sum_congr rfl fun θ _ => mul_comm _ _)
    refine ⟨ν, h0, ?_, h2⟩
    have h3 := key ν h2 fun _ => 1
    simp only [one_mul, hWK, hpK] at h3
    rw [← Finset.sum_mul] at h3
    exact mul_right_cancel₀ hK (h3.symm.trans (one_mul K).symm)
  tfae_finish

/-! ### Data on a family of pairs of menus -/

/-- Joint choice probabilities observed for the pairs of menus in `D` only. -/
structure JointBudgetData (X₁ : Type u) (X₂ : Type v) (D : Set (Finset X₁ × Finset X₂)) where
  /-- the observed probability `ρ(x₁, x₂; A₁, A₂)` for `(A₁, A₂) ∈ D` -/
  P : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ
  nonneg : ∀ A₁ A₂, (A₁, A₂) ∈ D → ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, 0 ≤ P A₁ A₂ x₁ x₂
  sum_eq_one : ∀ A₁ A₂, (A₁, A₂) ∈ D → A₁.Nonempty → A₂.Nonempty →
    ∑ x₁ ∈ A₁, ∑ x₂ ∈ A₂, P A₁ A₂ x₁ x₂ = 1

variable {X₁ : Type u} {X₂ : Type v}

/-- The restriction of joint choice probabilities to a family of pairs of menus. -/
def JointSCF.restrict (ρ : JointSCF X₁ X₂) (D : Set (Finset X₁ × Finset X₂)) :
    JointBudgetData X₁ X₂ D where
  P := ρ.P
  nonneg _ _ _ _ _ _ _ := ρ.nonneg _ _ _ _
  sum_eq_one A₁ A₂ _ h₁ h₂ := ρ.sum_eq_one A₁ A₂ h₁ h₂

/-- **Dynamic random utility for data on the pairs of menus in `D`**: Definition 7.3 with an
arbitrary domain (Strzalecki, p. 103). -/
def HasDRUOn (D : Set (Finset X₁ × Finset X₂)) (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) : Prop :=
  ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (Q : Measure Ω) (U₁ : Ω → X₁ → ℝ)
    (U₂ : Ω → X₂ → ℝ), IsProbabilityMeasure Q ∧ Measurable U₁ ∧ Measurable U₂ ∧
      ∀ A₁ A₂, (A₁, A₂) ∈ D → ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂,
        p A₁ A₂ x₁ x₂ = Q.real (argmaxEvent U₁ A₁ x₁ ∩ argmaxEvent U₂ A₂ x₂)

/-- On the full domain this is Definition 7.3. -/
theorem hasDRUOn_univ (ρ : JointSCF X₁ X₂) : HasDRUOn Set.univ ρ.P ↔ HasDRU ρ :=
  ⟨fun ⟨Ω, m, Q, U₁, U₂, h1, h2, h3, h4⟩ => ⟨Ω, m, Q, U₁, U₂, h1, h2, h3,
      fun A₁ A₂ x₁ hx₁ x₂ hx₂ => h4 A₁ A₂ trivial x₁ hx₁ x₂ hx₂⟩,
    fun ⟨Ω, m, Q, U₁, U₂, h⟩ => ⟨Ω, m, Q, U₁, U₂, h.isProb, h.measurable₁, h.measurable₂,
      fun A₁ A₂ _ => h.prob_eq A₁ A₂⟩⟩

/-- **A joint distribution over pairs of strict preferences** `κ` represents the data: `κ ≥ 0` has
total mass one, and `ρ(x₁, x₂; A₁, A₂)` is the probability that the first preference chooses `x₁`
from `A₁` and the second one chooses `x₂` from `A₂`. -/
def JointPreferenceRepOn [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (D : Set (Finset X₁ × Finset X₂)) (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ)
    (κ : StrictUtility X₁ × StrictUtility X₂ → ℝ) : Prop :=
  (∀ o, 0 ≤ κ o) ∧ ∑ o, κ o = 1 ∧
    ∀ A₁ A₂, (A₁, A₂) ∈ D → ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, p A₁ A₂ x₁ x₂ =
      ∑ o, κ o * (choiceIndicator o.1 A₁ x₁ * choiceIndicator o.2 A₂ x₂)

/-- **Joint Coherency** (Strzalecki, p. 103; Axiom 2.11 for pairs of choices), for data on `D`: for
all finite sequences of observations `(x₁, x₂; A₁, A₂)` and real numbers `λᵢ`, if the sum
`∑ λᵢ p(x₁, x₂; A₁, A₂)` is nonnegative for every pair of strict preferences, then it is nonnegative
for the data. -/
def JointCoherency [Fintype X₁] [Fintype X₂] (D : Set (Finset X₁ × Finset X₂))
    (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) : Prop :=
  ∀ (k : ℕ) (x₁ : Fin k → X₁) (x₂ : Fin k → X₂) (A₁ : Fin k → Finset X₁) (A₂ : Fin k → Finset X₂)
    (l : Fin k → ℝ), (∀ i, (A₁ i, A₂ i) ∈ D ∧ x₁ i ∈ A₁ i ∧ x₂ i ∈ A₂ i) →
      (∀ (o₁ : StrictUtility X₁) (o₂ : StrictUtility X₂), 0 ≤
        ∑ i, l i * (choiceIndicator o₁ (A₁ i) (x₁ i) * choiceIndicator o₂ (A₂ i) (x₂ i))) →
      0 ≤ ∑ i, l i * p (A₁ i) (A₂ i) (x₁ i) (x₂ i)

/-- **The joint axiom of revealed stochastic preference** (Strzalecki, p. 103; Axiom 2.10 for pairs
of choices), for data on `D`: for all finite sequences of observations, repetitions allowed, the sum
of the choice probabilities is at most the maximum over all pairs of strict preferences of the
number of these choices that the pair makes. -/
def JointARSP [Fintype X₁] [Fintype X₂] (D : Set (Finset X₁ × Finset X₂))
    (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) : Prop :=
  ∀ (k : ℕ) (x₁ : Fin k → X₁) (x₂ : Fin k → X₂) (A₁ : Fin k → Finset X₁) (A₂ : Fin k → Finset X₂),
    (∀ i, (A₁ i, A₂ i) ∈ D ∧ x₁ i ∈ A₁ i ∧ x₂ i ∈ A₂ i) →
      ∃ m, IsGreatest (Set.range fun o : StrictUtility X₁ × StrictUtility X₂ =>
        ∑ i, choiceIndicator o.1 (A₁ i) (x₁ i) * choiceIndicator o.2 (A₂ i) (x₂ i)) m ∧
        ∑ i, p (A₁ i) (A₂ i) (x₁ i) (x₂ i) ≤ m

/-- If finitely many events cover the space and their probabilities sum to one, then with
probability one only one of them occurs. -/
theorem ae_unique_of_cover {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {J : Type*} {s : Finset J} {E : J → Set Ω} (hE : ∀ j, MeasurableSet (E j))
    (hc : ∀ ω, ∃ j ∈ s, ω ∈ E j) (h : ∑ j ∈ s, Q.real (E j) = 1) :
    ∀ᵐ ω ∂Q, ∀ i ∈ s, ∀ j ∈ s, ω ∈ E i → ω ∈ E j → i = j := by
  classical
  let f : Ω → ℝ := fun ω => ∑ j ∈ s, (E j).indicator 1 ω
  have hint : ∀ j, Integrable ((E j).indicator (1 : Ω → ℝ)) Q := fun j =>
    (integrable_const (1 : ℝ)).indicator (hE j)
  have hfi : Integrable f Q := integrable_finsetSum s fun j _ => hint j
  have hn : ∀ ω, ∀ j ∈ s, 0 ≤ (E j).indicator (1 : Ω → ℝ) ω := fun ω j _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hf1 : ∀ ω, 1 ≤ f ω := by
    intro ω
    obtain ⟨j, hj, hω⟩ := hc ω
    have h1 : (E j).indicator (1 : Ω → ℝ) ω = 1 := Set.indicator_of_mem hω _
    rw [← h1]
    exact Finset.single_le_sum (hn ω) hj
  have hf2 : ∫ ω, f ω ∂Q = 1 := by
    rw [← h, integral_finsetSum s fun j _ => hint j]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one (hE j)
  have h2 : ∫ ω, (f ω - 1) ∂Q = 0 := by
    rw [integral_sub hfi (integrable_const 1), hf2]
    simp
  have h3 := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (hf1 ω))
    (hfi.sub (integrable_const 1))).1 h2
  filter_upwards [h3] with ω hω i hi j hj hiω hjω
  by_contra hne
  have h4 : f ω = 1 := sub_eq_zero.1 hω
  have h5 : ∑ z ∈ ({i, j} : Finset J), (E z).indicator (1 : Ω → ℝ) ω ≤ f ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hi
      · exact Finset.mem_singleton.1 hz ▸ hj) fun z hz _ => hn ω z hz
  rw [Finset.sum_pair hne, Set.indicator_of_mem hiω, Set.indicator_of_mem hjω, h4] at h5
  norm_num at h5

/-- `p_≽(x, A) = 1` if `x` is best in `A`. -/
theorem choiceIndicator_eq_one {X : Type*} [Fintype X] {o : StrictUtility X} {A : Finset X} {x : X}
    (h : ∀ y ∈ A, o y ≤ o x) : choiceIndicator o A x = 1 := ite_eq_left h

/-- `p_≽(x, A) = 0` if `x` is not best in `A`. -/
theorem choiceIndicator_eq_zero {X : Type*} [Fintype X] {o : StrictUtility X} {A : Finset X} {x : X}
    (h : ¬ ∀ y ∈ A, o y ≤ o x) : choiceIndicator o A x = 0 := ite_eq_right h

/-- If `p_≽(x, A) ≠ 0`, then `x` is the best element of `A`. -/
theorem eq_of_choiceIndicator_ne_zero {X : Type*} [Fintype X] {o : StrictUtility X} {A : Finset X}
    {x w : X} (hx : x ∈ A) (hw : w ∈ A) (hmax : ∀ y ∈ A, o y ≤ o w)
    (h : choiceIndicator o A x ≠ 0) : x = w := by
  have h1 : ∀ y ∈ A, o y ≤ o x := by_contra fun h1 => h (choiceIndicator_eq_zero h1)
  exact o.injective (le_antisymm (hmax x hx) (h1 w hw))

/-- **Dynamic random utility implies joint Coherency**, on an arbitrary family of pairs of menus. -/
theorem HasDRUOn.jointCoherency [Fintype X₁] [Fintype X₂] {D : Set (Finset X₁ × Finset X₂)}
    (d : JointBudgetData X₁ X₂ D) (h : HasDRUOn D d.P) : JointCoherency D d.P := by
  classical
  obtain ⟨Ω, m, Q, U₁, U₂, hQ, hU₁, hU₂, h⟩ := h
  intro k x₁ x₂ A₁ A₂ l hA hl
  let E : Fin k → X₁ × X₂ → Set Ω := fun i y =>
    argmaxEvent U₁ (A₁ i) y.1 ∩ argmaxEvent U₂ (A₂ i) y.2
  have hE : ∀ i y, MeasurableSet (E i y) := fun i y =>
    (measurableSet_argmaxEvent hU₁ _ _).inter (measurableSet_argmaxEvent hU₂ _ _)
  have hu : ∀ᵐ ω ∂Q, ∀ i, ∀ y ∈ A₁ i ×ˢ A₂ i, ∀ z ∈ A₁ i ×ˢ A₂ i,
      ω ∈ E i y → ω ∈ E i z → y = z := by
    refine ae_all_iff.2 fun i => ae_unique_of_cover (hE i) (fun ω => ?_) ?_
    · obtain ⟨y, hy, hy'⟩ := (A₁ i).exists_max_image (U₁ ω) ⟨_, (hA i).2.1⟩
      obtain ⟨z, hz, hz'⟩ := (A₂ i).exists_max_image (U₂ ω) ⟨_, (hA i).2.2⟩
      exact ⟨(y, z), Finset.mem_product.2 ⟨hy, hz⟩, hy', hz'⟩
    · rw [Finset.sum_product,
        ← d.sum_eq_one (A₁ i) (A₂ i) (hA i).1 ⟨_, (hA i).2.1⟩ ⟨_, (hA i).2.2⟩]
      exact Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz =>
        (h _ _ (hA i).1 y hy z hz).symm
  have hint : ∀ i, Integrable
      (fun ω => l i * (E i (x₁ i, x₂ i)).indicator (1 : Ω → ℝ) ω) Q := fun i =>
    ((integrable_const (1 : ℝ)).indicator (hE _ _)).const_mul _
  have h1 : ∑ i, l i * d.P (A₁ i) (A₂ i) (x₁ i) (x₂ i) =
      ∫ ω, ∑ i, l i * (E i (x₁ i, x₂ i)).indicator (1 : Ω → ℝ) ω ∂Q := by
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_indicator_one (hE _ _),
      h _ _ (hA i).1 _ (hA i).2.1 _ (hA i).2.2]
  rw [h1]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu] with ω hω
  obtain ⟨o₁, ho₁⟩ := exists_strictUtility_refining (U₁ ω)
  obtain ⟨o₂, ho₂⟩ := exists_strictUtility_refining (U₂ ω)
  refine (hl o₁ o₂).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  obtain ⟨y, hy, hy'⟩ := (A₁ i).exists_max_image o₁ ⟨_, (hA i).2.1⟩
  obtain ⟨z, hz, hz'⟩ := (A₂ i).exists_max_image o₂ ⟨_, (hA i).2.2⟩
  have hyz : ω ∈ E i (y, z) :=
    ⟨fun w hw => not_lt.1 fun hlt => absurd (ho₁ _ _ hlt) (not_lt.2 (hy' w hw)),
      fun w hw => not_lt.1 fun hlt => absurd (ho₂ _ _ hlt) (not_lt.2 (hz' w hw))⟩
  have hmem : (y, z) ∈ A₁ i ×ˢ A₂ i := Finset.mem_product.2 ⟨hy, hz⟩
  have hmem' : (x₁ i, x₂ i) ∈ A₁ i ×ˢ A₂ i := Finset.mem_product.2 (hA i).2
  by_cases hp : ω ∈ E i (x₁ i, x₂ i)
  · have he := hω i _ hmem' _ hmem hp hyz
    rw [Set.indicator_of_mem hp, choiceIndicator_eq_one, choiceIndicator_eq_one]
    · simp
    · rw [(Prod.mk.inj he).2]
      exact hz'
    · rw [(Prod.mk.inj he).1]
      exact hy'
  · rw [Set.indicator_of_notMem hp]
    by_contra hne
    have h3 : choiceIndicator o₁ (A₁ i) (x₁ i) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
    have h4 : choiceIndicator o₂ (A₂ i) (x₂ i) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    refine hp ?_
    rw [eq_of_choiceIndicator_ne_zero (hA i).2.1 hy hy' h3,
      eq_of_choiceIndicator_ne_zero (hA i).2.2 hz hz' h4]
    exact hyz

/-- A distribution over pairs of strict preferences gives dynamic random utility. -/
theorem JointPreferenceRepOn.hasDRUOn [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    {D : Set (Finset X₁ × Finset X₂)} {p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ}
    {κ : StrictUtility X₁ × StrictUtility X₂ → ℝ} (h : JointPreferenceRepOn D p κ) :
    HasDRUOn D p := by
  classical
  let _ : MeasurableSpace (StrictUtility X₁ × StrictUtility X₂) := ⊤
  have : MeasurableSingletonClass (StrictUtility X₁ × StrictUtility X₂) := ⟨fun _ => trivial⟩
  refine ⟨StrictUtility X₁ × StrictUtility X₂, ⊤, finiteLaw κ, fun o x => ((o.1 x : ℕ) : ℝ),
    fun o x => ((o.2 x : ℕ) : ℝ), isProbabilityMeasure_finiteLaw h.1 h.2.1,
    fun _ _ => trivial, fun _ _ => trivial, fun A₁ A₂ hA x₁ hx₁ x₂ hx₂ => ?_⟩
  rw [h.2.2 A₁ A₂ hA x₁ hx₁ x₂ hx₂, finiteLaw_real h.1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h1 : o ∈ argmaxEvent (fun (o : StrictUtility X₁ × StrictUtility X₂) x =>
      ((o.1 x : ℕ) : ℝ)) A₁ x₁ ∩ argmaxEvent (fun (o : StrictUtility X₁ × StrictUtility X₂) x =>
      ((o.2 x : ℕ) : ℝ)) A₂ x₂ ↔ (∀ y ∈ A₁, o.1 y ≤ o.1 x₁) ∧ ∀ y ∈ A₂, o.2 y ≤ o.2 x₂ := by
    simp only [argmaxEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_le, Fin.val_fin_le]
  by_cases h2 : ∀ y ∈ A₁, o.1 y ≤ o.1 x₁
  · by_cases h3 : ∀ y ∈ A₂, o.2 y ≤ o.2 x₂
    · rw [choiceIndicator_eq_one h2, choiceIndicator_eq_one h3, ite_eq_left (h1.2 ⟨h2, h3⟩),
        mul_one, mul_one]
    · rw [choiceIndicator_eq_zero h3, ite_eq_right fun h => h3 (h1.1 h).2, mul_zero, mul_zero]
  · rw [choiceIndicator_eq_zero h2, ite_eq_right fun h => h2 (h1.1 h).1, zero_mul, mul_zero]

/-- The numbers `p_≽(x, A)`, `x ∈ A`, sum to one. -/
theorem sum_choiceIndicator {X : Type*} [Fintype X] (o : StrictUtility X) {A : Finset X}
    (hA : A.Nonempty) : ∑ x ∈ A, choiceIndicator o A x = 1 := by
  classical
  rw [← CE.StochasticChoice.sum_best_indicator o hA]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∀ y ∈ A, o y ≤ o x
  · rw [choiceIndicator_eq_one h, ite_eq_left h]
  · rw [choiceIndicator_eq_zero h, ite_eq_right h]

/-- The numbers `p_≽(x, A)` are nonnegative. -/
theorem choiceIndicator_nonneg {X : Type*} [Fintype X] (o : StrictUtility X) (A : Finset X)
    (x : X) : 0 ≤ choiceIndicator o A x := by
  rw [choiceIndicator]
  split_ifs <;> norm_num

/-- **Joint ARSP and joint Coherency characterize dynamic random utility** (Strzalecki, p. 103;
Chambers, Masatlioglu and Turansick; Li), for finite sets `X₁` and `X₂` of any size and data on an
arbitrary collection `D` of pairs of menus. -/
theorem claim_7_2_joint_arsp [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    {D : Set (Finset X₁ × Finset X₂)}
    (d : JointBudgetData X₁ X₂ D) : List.TFAE [HasDRUOn D d.P,
      ∃ κ, JointPreferenceRepOn D d.P κ, JointARSP D d.P, JointCoherency D d.P] := by
  classical
  have : Nonempty (StrictUtility X₁) := CE.StochasticChoice.strictUtility_nonempty
  have : Nonempty (StrictUtility X₂) := CE.StochasticChoice.strictUtility_nonempty
  let I := Σ c : {c : Finset X₁ × Finset X₂ // c ∈ D}, {x // x ∈ c.1.1} × {x // x ∈ c.1.2}
  let Θ := StrictUtility X₁ × StrictUtility X₂
  let W : I → Θ → ℝ := fun i o =>
    choiceIndicator o.1 i.1.1.1 i.2.1.1 * choiceIndicator o.2 i.1.1.2 i.2.2.1
  let q : I → ℝ := fun i => d.P i.1.1.1 i.1.1.2 i.2.1.1 i.2.2.1
  let K : ℝ := ∑ c : {c : Finset X₁ × Finset X₂ // c ∈ D},
    if c.1.1.Nonempty ∧ c.1.2.Nonempty then 1 else 0
  have hsum : ∀ g : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ, (∀ A₁ A₂, (A₁, A₂) ∈ D → A₁.Nonempty →
      A₂.Nonempty → ∑ x₁ ∈ A₁, ∑ x₂ ∈ A₂, g A₁ A₂ x₁ x₂ = 1) →
      ∑ i : I, g i.1.1.1 i.1.1.2 i.2.1.1 i.2.2.1 = K := by
    intro g hg
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type]
    have h1 : ∑ x : {x // x ∈ c.1.1}, ∑ y : {x // x ∈ c.1.2}, g c.1.1 c.1.2 x.1 y.1 =
        ∑ x₁ ∈ c.1.1, ∑ x₂ ∈ c.1.2, g c.1.1 c.1.2 x₁ x₂ := by
      rw [← Finset.sum_coe_sort c.1.1]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_coe_sort c.1.2 fun y => g c.1.1 c.1.2 x.1 y
    refine h1.trans ?_
    split_ifs with h
    · exact hg _ _ c.2 h.1 h.2
    · rcases not_and_or.1 h with h | h
      · rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
      · refine Finset.sum_eq_zero fun x _ => ?_
        rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
  have hWK : ∀ o, ∑ i, W i o = K := fun o =>
    hsum (fun A₁ A₂ x₁ x₂ => choiceIndicator o.1 A₁ x₁ * choiceIndicator o.2 A₂ x₂)
      fun A₁ A₂ _ h₁ h₂ => by
        simp only [← Finset.mul_sum, sum_choiceIndicator o.2 h₂, mul_one]
        exact sum_choiceIndicator o.1 h₁
  have hqK : ∑ i, q i = K := hsum d.P d.sum_eq_one
  have hW : ∀ i o, 0 ≤ W i o := fun i o =>
    mul_nonneg (choiceIndicator_nonneg _ _ _) (choiceIndicator_nonneg _ _ _)
  have hq : ∀ i, 0 ≤ q i := fun i => d.nonneg _ _ i.1.2 _ i.2.1.2 _ i.2.2.2
  have hrep : (∃ ν : Θ → ℝ, (∀ θ, 0 ≤ ν θ) ∧ ∑ θ, ν θ = 1 ∧ ∀ i, q i = ∑ θ, ν θ * W i θ) →
      ∃ κ, JointPreferenceRepOn D d.P κ := fun ⟨ν, h0, h1, h2⟩ =>
    ⟨ν, h0, h1, fun A₁ A₂ hA x₁ hx₁ x₂ hx₂ => h2 ⟨⟨(A₁, A₂), hA⟩, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩⟩
  have hsys : IsEmpty I ∨ List.TFAE [
      ∃ ν : Θ → ℝ, (∀ θ, 0 ≤ ν θ) ∧ ∑ θ, ν θ = 1 ∧ ∀ i, q i = ∑ θ, ν θ * W i θ,
      ∀ l : I → ℝ, (∀ θ, 0 ≤ ∑ i, l i * W i θ) → 0 ≤ ∑ i, l i * q i,
      ∀ m : I → ℕ, ∃ θ, ∑ i, (m i : ℝ) * q i ≤ ∑ i, (m i : ℝ) * W i θ] := by
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
    · exact Or.inl hI
    · refine Or.inr (linear_system_tfae hW hq (K := K) ?_ hWK hqK)
      have h1 : (1 : ℝ) ≤ K := by
        have h2 := Finset.single_le_sum
          (f := fun c : {c : Finset X₁ × Finset X₂ // c ∈ D} =>
            if c.1.1.Nonempty ∧ c.1.2.Nonempty then (1 : ℝ) else 0)
          (fun c _ => by split_ifs <;> norm_num) (Finset.mem_univ i.1)
        rwa [ite_eq_left ⟨⟨_, i.2.1.2⟩, ⟨_, i.2.2.2⟩⟩] at h2
      linarith
  have hempty : IsEmpty I → ∃ κ, JointPreferenceRepOn D d.P κ := fun hI => hrep
    ⟨fun _ => (Fintype.card Θ : ℝ)⁻¹, fun _ => by positivity, by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), fun i => hI.elim i⟩
  tfae_have 2 → 1 := fun ⟨_, h⟩ => h.hasDRUOn
  tfae_have 1 → 4 := HasDRUOn.jointCoherency d
  tfae_have 4 → 2 := by
    intro h
    rcases hsys with hI | hsys
    · exact hempty hI
    · refine hrep ((hsys.out 1 2).2 fun l hl => ?_)
      let e := (Fintype.equivFin I).symm
      have h1 := h _ (fun j => (e j).2.1.1) (fun j => (e j).2.2.1) (fun j => (e j).1.1.1)
        (fun j => (e j).1.1.2) (fun j => l (e j))
        (fun j => ⟨(e j).1.2, (e j).2.1.2, (e j).2.2.2⟩) fun o₁ o₂ =>
          (hl (o₁, o₂)).trans_eq (e.sum_comp fun i => l i * W i (o₁, o₂)).symm
      exact h1.trans_eq (e.sum_comp fun i => l i * q i)
  tfae_have 2 → 3 := by
    rintro ⟨κ, h⟩ k x₁ x₂ A₁ A₂ hA
    obtain ⟨o, ho⟩ := Finite.exists_max fun o : Θ =>
      ∑ i, choiceIndicator o.1 (A₁ i) (x₁ i) * choiceIndicator o.2 (A₂ i) (x₂ i)
    refine ⟨_, ⟨⟨o, rfl⟩, by rintro _ ⟨τ, rfl⟩; exact ho τ⟩, ?_⟩
    rw [Finset.sum_congr rfl fun i _ => h.2.2 _ _ (hA i).1 _ (hA i).2.1 _ (hA i).2.2,
      Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (ho τ) (h.1 τ)).trans ?_
    rw [← Finset.sum_mul, h.2.1, one_mul]
  tfae_have 3 → 2 := by
    intro h
    rcases hsys with hI | hsys
    · exact hempty hI
    · refine hrep ((hsys.out 1 3).2 fun m => ?_)
      let J := Σ i : I, Fin (m i)
      let e := (Fintype.equivFin J).symm
      obtain ⟨M, ⟨⟨o, rfl⟩, -⟩, hle⟩ := h _ (fun j => (e j).1.2.1.1) (fun j => (e j).1.2.2.1)
        (fun j => (e j).1.1.1.1) (fun j => (e j).1.1.1.2)
        (fun j => ⟨(e j).1.1.2, (e j).1.2.1.2, (e j).1.2.2.2⟩)
      have hJ : ∀ f : I → ℝ, ∑ j, f (e j).1 = ∑ i, (m i : ℝ) * f i := by
        intro f
        rw [e.sum_comp fun j : J => f j.1, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (Finset.sum_const (f i)).trans (by simp)
      exact ⟨o, (hJ q).symm.trans_le (hle.trans_eq (hJ fun i => W i o))⟩
  tfae_finish

/-- Definition 7.3 for finite sets, in terms of a distribution over pairs of strict preferences. -/
theorem hasDRU_iff_jointPreferenceRep [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (ρ : JointSCF X₁ X₂) :
    HasDRU ρ ↔ ∃ κ, JointPreferenceRepOn Set.univ ρ.P κ :=
  (hasDRUOn_univ ρ).symm.trans ((claim_7_2_joint_arsp (ρ.restrict Set.univ)).out 1 2)

/-- **The characterization by joint ARSP and joint Coherency on the full domain** (Strzalecki,
p. 103). -/
theorem claim_7_2_joint_arsp_full [Fintype X₁] [Fintype X₂] (ρ : JointSCF X₁ X₂) :
    List.TFAE [HasDRU ρ, JointARSP Set.univ ρ.P, JointCoherency Set.univ ρ.P] := by
  classical
  have h := claim_7_2_joint_arsp (ρ.restrict Set.univ)
  tfae_have 1 ↔ 2 := (hasDRUOn_univ ρ).symm.trans (h.out 1 3)
  tfae_have 1 ↔ 3 := (hasDRUOn_univ ρ).symm.trans (h.out 1 4)
  tfae_finish

end Strzalecki.DynamicChoice
