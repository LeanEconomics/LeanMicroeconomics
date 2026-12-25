/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiPerturbedUtility.Acyclicity
import StrzaleckiPerturbedUtility.CostInterpolation

/-!
# Acyclicity characterizes additive perturbed utility

Strzalecki, *Stochastic Choice Theory*, Theorem 3.39 (p. 43; Fudenberg, Iijima and Strzalecki) and
the text around it.

* Necessity of Acyclicity (`claim_3_8_steep_acyclicity`) holds for every set `X`. One-element menus
  are outside the first-order condition, since `ρ(x, {x}) = 1`; in a given cycle they are given a
  weight above all the others.
* Sufficiency for a finite `X`: the additive representation of `Acyclicity` prescribes `φ'` at the
  finitely many choice probabilities, and `φ'` is then interpolated. The cost that is found is
  real-valued and continuous on `[0, 1]`.
* "Positivity can be dropped by weakening Acyclicity" (p. 43): the book gives no axiom. In our
  `WeakAcyclicity` a weak step with equal probabilities counts only if they are in `(0, 1)`.
-/

namespace Strzalecki.PerturbedUtility

open Filter Topology Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u}

/-! ### Multipliers -/

/-- **Lagrange multipliers without Positivity**: `v(x) + l` lies between the marginal costs to the
left and to the right of `p(x)`. -/
theorem IsBest.exists_multiplier {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) {A : Finset X}
    {p : X → ℝ} (h : IsBest v φ A p) (hA : 1 < A.card) : ∃ l : ℝ, ∀ x ∈ A,
      (∀ q ∈ Set.Ioo (0 : ℝ) 1, p x < q → v x + l ≤ marginal φ q) ∧
        ∀ q ∈ Set.Ioo (0 : ℝ) 1, q < p x → marginal φ q ≤ v x + l := by
  let S : Set ℝ := {t | ∃ x ∈ A, ∃ q ∈ Set.Ioo (0 : ℝ) 1, q < p x ∧ t = marginal φ q - v x}
  let T : Set ℝ := {t | ∃ x ∈ A, ∃ q ∈ Set.Ioo (0 : ℝ) 1, p x < q ∧ t = marginal φ q - v x}
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ A, 0 < p y := by
    by_contra hc
    have h1 : ∑ z ∈ A, p z ≤ 0 := Finset.sum_nonpos fun z hz => not_lt.1 fun h => hc ⟨z, hz, h⟩
    rw [h.prob.sum_eq_one] at h1
    linarith
  obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne hA y
  have hz1 : p z < 1 := by
    have := prob_pair_le h.prob hz hy hzy
    linarith
  have hy1 := prob_le_one h.prob y
  have hz0 := h.prob.nonneg z
  have hS : S.Nonempty := ⟨_, y, hy, p y / 2, ⟨by linarith, by linarith⟩, by linarith, rfl⟩
  have hT : T.Nonempty := ⟨_, z, hz, (p z + 1) / 2, ⟨by linarith, by linarith⟩, by linarith, rfl⟩
  obtain ⟨l, h1, h2⟩ := exists_between_of_forall_le hS hT (by
    rintro s ⟨a, ha, q, hq, hqa, rfl⟩ t ⟨b, hb, r, hr, hrb, rfl⟩
    by_cases hab : b = a
    · subst hab
      have := hφ.strictMonoOn_marginal hq hr (hqa.trans hrb)
      linarith
    · obtain ⟨δ, d0, d1⟩ := exists_between
        (show (0 : ℝ) < min (r - p b) (p a - q) from lt_min (by linarith) (by linarith))
      have d2 := d1.trans_le (min_le_left _ _)
      have d3 := d1.trans_le (min_le_right _ _)
      have hb0 := h.prob.nonneg b
      have ha1 := prob_le_one h.prob a
      have h3 := h.exchange hφ hb ha hab d0 (by linarith [hq.1])
      have h4 := hφ.strictMonoOn_marginal (a := p b + δ) (b := r)
        ⟨by linarith, by linarith [hr.2]⟩ hr (by linarith)
      have h5 := hφ.strictMonoOn_marginal (a := q) (b := p a - δ) hq
        ⟨by linarith [hq.1], by linarith⟩ (by linarith)
      linarith)
  refine ⟨l, fun x hx => ⟨fun q hq hlt => ?_, fun q hq hlt => ?_⟩⟩
  · have := h2 ⟨x, hx, q, hq, hlt, rfl⟩
    linarith
  · have := h1 ⟨x, hx, q, hq, hlt, rfl⟩
    linarith

/-- For a probability in `(0, 1)` the two bounds give the first-order condition. -/
theorem eq_marginal_of_bounds {φ : ℝ → EReal} (hφ : IsCost φ) {p c : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (h1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, p < q → c ≤ marginal φ q)
    (h2 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, q < p → marginal φ q ≤ c) : c = marginal φ p := by
  have hc : ContinuousAt (marginal φ) p :=
    hφ.continuousOn_marginal.continuousAt (isOpen_Ioo.mem_nhds hp)
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi p))) ?_
    filter_upwards [Ioo_mem_nhdsGT hp.2] with q hq
    exact h1 q ⟨hp.1.trans hq.1, hq.2⟩ hq.1
  · refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio p))) ?_
    filter_upwards [Ioo_mem_nhdsLT hp.1] with q hq
    exact h2 q ⟨hq.1, hq.2.trans hp.2⟩ hq.2

/-! ### Necessity -/

/-- A weak step between probabilities `s` and `t`: `s > t`, or `s = t` and this number is in
`(0, 1)`. -/
def StepAbove (s t : ℝ) : Prop := t < s ∨ (s = t ∧ 0 < s ∧ s < 1)

/-- A one-element menu `A ∋ x` is `{x}`. -/
theorem eq_singleton_of_card {A : Finset X} (hA : ¬ 1 < A.card) {x : X} (hx : x ∈ A) :
    A = {x} := Finset.eq_singleton_iff_unique_mem.2
  ⟨hx, fun _ hy => Finset.card_le_one.1 (not_lt.1 hA) _ hy _ hx⟩

/-- **There are no cycles in an additive perturbed utility model.** The set `X` is arbitrary. A step
is allowed if it is a step in the sense of `StepAbove` or if both menus have one element. -/
theorem APURep.no_cycle {v : X → ℝ} {φ : ℝ → EReal} {ρ : SCF X} (h : APURep v φ ρ) {n : ℕ}
    {x : Fin n → X} {A : Fin n → Finset X} {f g : Equiv.Perm (Fin n)}
    (hm : ∀ k, x k ∈ A k ∧ x (f k) ∈ A (g k))
    (hk : ∀ k, StepAbove (ρ.P (A k) (x k)) (ρ.P (A (g k)) (x (f k))) ∨
      (¬ 1 < (A k).card ∧ ¬ 1 < (A (g k)).card)) (k₀ : Fin n) :
    ¬ ρ.P (A (g k₀)) (x (f k₀)) < ρ.P (A k₀) (x k₀) := by
  classical
  have hφ := h.cost
  have hex : ∀ B : Finset X, ∃ l : ℝ, 1 < B.card → ∀ y ∈ B,
      (∀ q ∈ Set.Ioo (0 : ℝ) 1, ρ.P B y < q → v y + l ≤ marginal φ q) ∧
        ∀ q ∈ Set.Ioo (0 : ℝ) 1, q < ρ.P B y → marginal φ q ≤ v y + l := by
    intro B
    by_cases hB : 1 < B.card
    · obtain ⟨y, hy⟩ := Finset.card_pos.1 (zero_lt_one.trans hB)
      obtain ⟨l, hl⟩ := (h.isBest hy).exists_multiplier hφ hB
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hB⟩
  choose l hl using hex
  let M : ℝ := 1 + ∑ k, |v (x (f k)) + l (A (g k))|
  have hM : ∀ k, v (x (f k)) + l (A (g k)) < M := fun k => by
    have h1 := Finset.single_le_sum (f := fun k => |v (x (f k)) + l (A (g k))|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 := le_abs_self (v (x (f k)) + l (A (g k)))
    simp only [M]
    linarith
  let l' : Finset X → ℝ := fun B => if 1 < B.card then l B else M - ∑ z ∈ B, v z
  have hl1 : ∀ B : Finset X, 1 < B.card → l' B = l B := fun B hB => ite_eq_left hB
  have hl2 : ∀ B : Finset X, ¬ 1 < B.card → ∀ y ∈ B, v y + l' B = M := fun B hB y hy => by
    have h1 : l' B = M - ∑ z ∈ B, v z := ite_eq_right hB
    rw [h1, eq_singleton_of_card hB hy, Finset.sum_singleton]
    ring
  have hone : ∀ B : Finset X, ¬ 1 < B.card → ∀ y ∈ B, ρ.P B y = 1 := fun B hB y hy => by
    rw [eq_singleton_of_card hB hy]
    exact ρ.singleton y
  have hstrict : ∀ k, ρ.P (A (g k)) (x (f k)) < ρ.P (A k) (x k) →
      v (x (f k)) + l' (A (g k)) < v (x k) + l' (A k) := by
    intro k hlt
    by_cases hB : 1 < (A (g k)).card
    · rw [hl1 _ hB]
      by_cases hA : 1 < (A k).card
      · rw [hl1 _ hA]
        obtain ⟨r₁, a1, a2⟩ := exists_between hlt
        obtain ⟨r₂, a3, a4⟩ := exists_between a2
        have b1 := ρ.nonneg (A (g k)) (x (f k))
        have b2 := ρ.le_one (A k) (x k)
        have m1 : r₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have m2 : r₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        exact ((hl _ hB _ (hm k).2).1 r₁ m1 a1).trans_lt
          ((hφ.strictMonoOn_marginal m1 m2 a3).trans_le ((hl _ hA _ (hm k).1).2 r₂ m2 a4))
      · rw [hl2 _ hA _ (hm k).1]
        exact hM k
    · rw [hone _ hB _ (hm k).2] at hlt
      exact absurd hlt (not_lt.2 (ρ.le_one _ _))
  have hweak : ∀ k, v (x (f k)) + l' (A (g k)) ≤ v (x k) + l' (A k) := by
    intro k
    rcases hk k with (h1 | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩
    · exact (hstrict k h1).le
    · have hA : 1 < (A k).card := by
        by_contra hA
        exact h3.ne (hone _ hA _ (hm k).1)
      have hB : 1 < (A (g k)).card := by
        by_contra hB
        exact h3.ne (h1.trans (hone _ hB _ (hm k).2))
      rw [hl1 _ hA, hl1 _ hB,
        eq_marginal_of_bounds hφ ⟨h2, h3⟩ (hl _ hA _ (hm k).1).1 (hl _ hA _ (hm k).1).2,
        eq_marginal_of_bounds hφ (h1 ▸ ⟨h2, h3⟩) (hl _ hB _ (hm k).2).1 (hl _ hB _ (hm k).2).2, h1]
    · rw [hl2 _ h1 _ (hm k).1, hl2 _ h2 _ (hm k).2]
  exact fun hlt => no_cycle_of_weights hweak k₀ (hstrict k₀ hlt)

/-- Under Positivity every additive perturbed utility model satisfies Acyclicity; the cost need not
be steep and `X` is arbitrary. -/
theorem claim_3_8_positive_acyclicity {ρ : SCF X} (hpos : Positivity ρ) (h : HasAPU ρ) :
    Acyclicity ρ := by
  obtain ⟨v, φ, h⟩ := h
  intro n x A f g hm h0 hk
  by_contra hn
  refine h.no_cycle hm (fun k => ?_) 0 h0
  have h1 : ρ.P (A (g k)) (x (f k)) ≤ ρ.P (A k) (x k) := by
    by_cases hk0 : k = 0
    · rw [hk0]; exact h0.le
    by_cases hkn : k = Fin.last n
    · rw [hkn]; exact not_lt.1 hn
    exact hk k hk0 hkn
  rcases h1.lt_or_eq with h2 | h2
  · exact .inl (.inl h2)
  by_cases hA : 1 < (A k).card
  · have h3 := positivity_mem_Ioo hpos hA (hm k).1
    exact .inl (.inr ⟨h2.symm, h3.1, h3.2⟩)
  · refine .inr ⟨hA, fun hB => ?_⟩
    have h3 := positivity_mem_Ioo hpos hB (hm k).2
    rw [h2, eq_singleton_of_card hA (hm k).1, ρ.singleton] at h3
    exact lt_irrefl _ h3.2

/-- **Steep additive perturbed utility implies Acyclicity**, the "only if" part of Theorem 3.39, for
every set `X`. -/
theorem claim_3_8_steep_acyclicity {ρ : SCF X} (h : HasSteepAPU ρ) : Acyclicity ρ := by
  have hpos := claim_3_8_steep_positivity h
  obtain ⟨v, φ, h, -⟩ := h
  exact claim_3_8_positive_acyclicity hpos ⟨v, φ, h⟩

/-! ### Sufficiency -/

/-- From an additive representation to a steep cost, with a continuous real-valued `φ` and the same
utility `v`. -/
theorem exists_steep_of_additive [Finite X] {ρ : SCF X} (hpos : Positivity ρ) {v : X → ℝ}
    {l : Finset X → ℝ} (h : ∀ (A B : Finset X) (x y : X), x ∈ A → y ∈ B →
      (ρ.P B y ≤ ρ.P A x ↔ v y + l B ≤ v x + l A)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ IsSteep (fun q => (f q : EReal)) ∧
      APURep v (fun q => (f q : EReal)) ρ := by
  classical
  have := Fintype.ofFinite X
  let P : Finset (X × Finset X) := Finset.univ.filter fun a => a.1 ∈ a.2 ∧ 1 < a.2.card
  have hP : ∀ {a : X × Finset X}, a ∈ P ↔ a.1 ∈ a.2 ∧ 1 < a.2.card := by simp [P]
  have hex : ∀ q : ℝ, ∃ W : ℝ, ∀ a ∈ P, ρ.P a.2 a.1 = q → v a.1 + l a.2 = W := by
    intro q
    by_cases hq : ∃ a ∈ P, ρ.P a.2 a.1 = q
    · obtain ⟨a, ha, haq⟩ := hq
      refine ⟨v a.1 + l a.2, fun b hb hbq => ?_⟩
      have h1 := h _ _ _ _ (hP.1 ha).1 (hP.1 hb).1
      have h2 := h _ _ _ _ (hP.1 hb).1 (hP.1 ha).1
      rw [haq, hbq] at h1 h2
      exact le_antisymm (h1.1 le_rfl) (h2.1 le_rfl)
    · exact ⟨0, fun a ha haq => absurd ⟨a, ha, haq⟩ hq⟩
  choose w hw using hex
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_steep_cost w (P.image fun a => ρ.P a.2 a.1)
    (fun q hq => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
      exact positivity_mem_Ioo hpos (hP.1 ha).2 (hP.1 ha).1)
    (fun q hq r hr hqr => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hr
      rw [← hw _ a ha rfl, ← hw _ b hb rfl, ← not_le,
        ← h _ _ _ _ (hP.1 ha).1 (hP.1 hb).1]
      exact not_le.2 hqr)
  refine ⟨f, h1, h3, (claim_3_8_foc h2 h3 ρ).2 ⟨hpos, l, fun A hA x hx => ?_⟩⟩
  have ha : (x, A) ∈ P := hP.2 ⟨hx, hA⟩
  rw [h4 _ (Finset.mem_image.2 ⟨_, ha, rfl⟩)]
  exact hw _ _ ha rfl

/-- **Theorem 3.39, "if", with a continuous real-valued cost.** -/
theorem theorem_3_39_cost [Finite X] {ρ : SCF X} (hpos : Positivity ρ) (h : Acyclicity ρ) :
    ∃ (v : X → ℝ) (f : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) ∧
      IsSteep (fun q => (f q : EReal)) ∧ APURep v (fun q => (f q : EReal)) ρ := by
  obtain ⟨v, l, h1⟩ := (claim_3_8_additive_iff ρ).1 h
  exact ⟨v, exists_steep_of_additive hpos h1⟩

/-- **Theorem 3.39** (Fudenberg, Iijima and Strzalecki; Strzalecki, p. 43). Let `X` be finite and
let `ρ` satisfy Positivity. Then `ρ` has an additive perturbed utility representation with steep
cost iff it satisfies Acyclicity. -/
theorem theorem_3_39 [Finite X] {ρ : SCF X} (hpos : Positivity ρ) :
    HasSteepAPU ρ ↔ Acyclicity ρ := by
  refine ⟨claim_3_8_steep_acyclicity, fun h => ?_⟩
  obtain ⟨v, f, -, h1, h2⟩ := theorem_3_39_cost hpos h
  exact ⟨v, _, h2, h1⟩

/-- Under Positivity it does not matter whether the cost is required to be steep. -/
theorem theorem_3_39_not_steep [Finite X] {ρ : SCF X} (hpos : Positivity ρ) :
    HasAPU ρ ↔ Acyclicity ρ :=
  ⟨claim_3_8_positive_acyclicity hpos, fun h => by
    obtain ⟨v, φ, h, -⟩ := (theorem_3_39 hpos).2 h
    exact ⟨v, φ, h⟩⟩

/-- **The first-order condition as an additive representation** (Strzalecki, p. 42): for a finite
set `X`, `ρ` satisfies APU with steep costs iff it satisfies Positivity and `≽*` has an additive
representation. The book does not mention Positivity here; see
`claim_3_8_additive_printed_false`. -/
theorem claim_3_8_additive [Finite X] (ρ : SCF X) :
    HasSteepAPU ρ ↔ Positivity ρ ∧ HasAdditiveRep ρ := by
  rw [← claim_3_8_additive_iff]
  exact ⟨fun h => ⟨claim_3_8_steep_positivity h, claim_3_8_steep_acyclicity h⟩,
    fun h => (theorem_3_39 h.1).2 h.2⟩

/-- **Positivity is needed on p. 42**: the choice of alternative `0` whenever it is available has an
additive representation, but it is not an additive perturbed utility model with steep cost. -/
theorem claim_3_8_additive_printed_false :
    ∃ ρ : SCF (Fin 2), HasAdditiveRep ρ ∧ ¬ HasSteepAPU ρ := by
  let v : Fin 2 → ℝ := ![1, 0]
  let l : Finset (Fin 2) → ℝ := fun A => if A = {1} then 1 else 0
  have hA : ∀ A : Finset (Fin 2), A.Nonempty → A = {0} ∨ A = {1} ∨ A = {0, 1} := by decide
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have h02 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  let ρ : SCF (Fin 2) := SCF.mk' (fun A x => v x + l A)
    (fun A x _ => by
      have h1 : 0 ≤ v x := by fin_cases x <;> simp [v]
      have h2 : 0 ≤ l A := by simp only [l]; split_ifs <;> norm_num
      exact add_nonneg h1 h2)
    fun A h => by
      rcases hA A h with rfl | rfl | rfl
      · simp [v, l, h01]
      · simp [v, l]
      · rw [Finset.sum_pair (by decide)]
        simp [v, l, h02]
  have hρ : ∀ A : Finset (Fin 2), ∀ x ∈ A, ρ.P A x = v x + l A := fun A x hx => SCF.mk'_apply hx
  refine ⟨ρ, ⟨v, l, fun A B x y hx hy => by rw [hρ A x hx, hρ B y hy]⟩, fun h => ?_⟩
  have h1 := claim_3_8_steep_positivity h {0, 1} 1 (by decide)
  rw [hρ _ _ (by decide)] at h1
  simp [v, l, h02] at h1

/-! ### Without Positivity -/

/-- **Weak Acyclicity**, our version of the axiom that the book only mentions (Strzalecki, p. 43):
Acyclicity in which a step with equal probabilities counts only if they are in `(0, 1)`. -/
def WeakAcyclicity (ρ : SCF X) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → X) (A : Fin (n + 1) → Finset X) (f g : Equiv.Perm (Fin (n + 1))),
    (∀ k, x k ∈ A k ∧ x (f k) ∈ A (g k)) →
    ρ.P (A (g 0)) (x (f 0)) < ρ.P (A 0) (x 0) →
    (∀ k, k ≠ 0 → k ≠ Fin.last n →
      StepAbove (ρ.P (A k) (x k)) (ρ.P (A (g k)) (x (f k)))) →
    ¬ StepAbove (ρ.P (A (Fin.last n)) (x (Fin.last n)))
      (ρ.P (A (g (Fin.last n))) (x (f (Fin.last n))))

/-- Weak Acyclicity is weaker than Acyclicity. -/
theorem Acyclicity.weak {ρ : SCF X} (h : Acyclicity ρ) : WeakAcyclicity ρ := by
  intro n x A f g hm h0 hk hn
  have hle : ∀ {s t : ℝ}, StepAbove s t → t ≤ s := fun h => h.elim le_of_lt fun h => h.1.ge
  exact absurd (h n x A f g hm h0 fun k h1 h2 => hle (hk k h1 h2)) (not_lt.2 (hle hn))

/-- **Theorem 3.39 without Positivity** (Strzalecki, p. 43, "Positivity can be dropped by weakening
Acyclicity"; the weaker axiom is ours). For a finite set `X`, `ρ` has an additive perturbed utility
representation, with steep cost or not, iff it satisfies Weak Acyclicity. -/
theorem claim_3_8_without_positivity [Finite X] (ρ : SCF X) : HasAPU ρ ↔ WeakAcyclicity ρ := by
  classical
  have := Fintype.ofFinite X
  constructor
  · rintro ⟨v, φ, h⟩ n x A f g hm h0 hk hn
    refine h.no_cycle hm (fun k => .inl ?_) 0 h0
    by_cases hk0 : k = 0
    · rw [hk0]; exact .inl h0
    by_cases hkn : k = Fin.last n
    · rw [hkn]; exact hn
    exact hk k hk0 hkn
  · intro h
    obtain ⟨v, l, h1⟩ := exists_additive_of_noCycle (𝒜 := Set.univ)
      (ge := fun a b => StepAbove (ρ.P a.2 a.1) (ρ.P b.2 b.1))
      (gt := fun a b => ρ.P b.2 b.1 < ρ.P a.2 a.1) (fun _ _ h => .inl h)
      fun n x A f g _ hm hk h0 => h n x A f g hm h0 (fun k _ _ => hk k) (hk (Fin.last n))
    let P : Finset (X × Finset X) := Finset.univ.filter fun a => a.1 ∈ a.2
    have hP : ∀ {a : X × Finset X}, a ∈ P ↔ a.1 ∈ a.2 := by simp [P]
    let u : X × Finset X → ℝ := fun a => v a.1 + l a.2
    have hlt : ∀ a ∈ P, ∀ b ∈ P, ρ.P b.2 b.1 < ρ.P a.2 a.1 → u b < u a := fun a ha b hb =>
      (h1 a.2 trivial b.2 trivial a.1 (hP.1 ha) b.1 (hP.1 hb)).2
    have heq : ∀ a ∈ P, ∀ b ∈ P, ρ.P a.2 a.1 = ρ.P b.2 b.1 → 0 < ρ.P a.2 a.1 →
        ρ.P a.2 a.1 < 1 → u b ≤ u a := fun a ha b hb e e0 e1 =>
      (h1 a.2 trivial b.2 trivial a.1 (hP.1 ha) b.1 (hP.1 hb)).1 (.inr ⟨e, e0, e1⟩)
    have hex : ∀ q : ℝ, ∃ W : ℝ, (∃ a ∈ P, ρ.P a.2 a.1 = q) →
        (∃ a ∈ P, ρ.P a.2 a.1 = q ∧ u a = W) ∧
          (q < 1 → ∀ b ∈ P, ρ.P b.2 b.1 = q → u b ≤ W) ∧
            (0 < q → ∀ b ∈ P, ρ.P b.2 b.1 = q → W ≤ u b) := by
      intro q
      by_cases hq : ∃ a ∈ P, ρ.P a.2 a.1 = q
      · obtain ⟨a₀, ha₀, he₀⟩ := hq
        have hne : (P.filter fun a => ρ.P a.2 a.1 = q).Nonempty :=
          ⟨a₀, Finset.mem_filter.2 ⟨ha₀, he₀⟩⟩
        by_cases hq0 : 0 < q
        · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ u hne
          obtain ⟨ha, hea⟩ := Finset.mem_filter.1 ha
          refine ⟨u a, fun _ => ⟨⟨a, ha, hea, rfl⟩, fun hq1 b hb heb => ?_, fun _ b hb heb =>
            hmin b (Finset.mem_filter.2 ⟨hb, heb⟩)⟩⟩
          exact heq a ha b hb (hea.trans heb.symm) (hea ▸ hq0) (hea ▸ hq1)
        · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ u hne
          obtain ⟨ha, hea⟩ := Finset.mem_filter.1 ha
          exact ⟨u a, fun _ => ⟨⟨a, ha, hea, rfl⟩, fun _ b hb heb =>
            hmax b (Finset.mem_filter.2 ⟨hb, heb⟩), fun h => absurd h hq0⟩⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose w hw using hex
    obtain ⟨f, hc, hf, hs⟩ := exists_cost_support w (P.image fun a => ρ.P a.2 a.1)
      (fun q hq r hr hqr => by
        obtain ⟨a, ha, he⟩ := Finset.mem_image.1 hq
        obtain ⟨b, hb, he'⟩ := Finset.mem_image.1 hr
        obtain ⟨a', ha', h2, h3⟩ := (hw q ⟨a, ha, he⟩).1
        obtain ⟨b', hb', h4, h5⟩ := (hw r ⟨b, hb, he'⟩).1
        rw [← h3, ← h5]
        exact hlt b' hb' a' ha' (by rw [h2, h4]; exact hqr))
    refine ⟨v, fun q => (f q : EReal), apuRep_iff.2 ⟨hf, fun A hA => ?_⟩⟩
    refine isBest_of_support hf (isProbOn_scf ρ hA) (fun x _ => EReal.coe_ne_top _) (l A)
      fun x hx r hr _ => ?_
    rw [EReal.toReal_coe, EReal.toReal_coe]
    have ha : (x, A) ∈ P := hP.2 hx
    obtain ⟨-, h2, h3⟩ := hw (ρ.P A x) ⟨_, ha, rfl⟩
    refine le_trans ?_ (hs _ (Finset.mem_image.2 ⟨_, ha, rfl⟩) r)
    have h4 : (v x + l A) * (r - ρ.P A x) ≤ w (ρ.P A x) * (r - ρ.P A x) := by
      rcases lt_trichotomy r (ρ.P A x) with h5 | h5 | h5
      · exact mul_le_mul_of_nonpos_right (h3 (hr.1.trans_lt h5) _ ha rfl) (by linarith)
      · rw [h5, sub_self, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (h2 (h5.trans_le hr.2) _ ha rfl) (by linarith)
    linarith

end Strzalecki.PerturbedUtility
