/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Order.Interval.Finset.Fin
import StrzaleckiRandomUtility.AxiomsCoherency

/-!
# Identification of the distribution over preferences

Strzalecki, *Stochastic Choice Theory*, Section 2.4.1 (pp. 26-27): Example 2.14 (Fishburn), that two
distributions with disjoint supports can give the same choice probabilities; Proposition 2.15, that
the distribution of the rank of every alternative is identified; the probabilities of all events
`N*(x, A)` are identified; and footnote 3, which cites three results without precise statements:
non-uniqueness for full support (McClellon), a characterization of uniqueness, and that the
distribution is unique iff its support is unique (Turansick). All three are proved here.

Our characterization: the distribution is unique iff no two preferences in its support *cross*. Two
strict preferences cross if for some `k` they have the same set of `k` worst alternatives, but
rank both this set and its complement differently. Then the lower parts can be exchanged without
any effect on choice.
-/

namespace Strzalecki.RandomUtility

open CE.StochasticChoice (StrictUtility strictlyAbove IsPreferenceDistribution)

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- Conditional expressions with equivalent conditions, for any decision procedures. -/
theorem ite_eq_ite_of_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) (a b : ℝ) :
    (if p then a else b) = if q then a else b := if_congr h rfl rfl

/-! ### What is identified -/

/-- **The probabilities of all events `N*(x, A)` are identified** (Strzalecki, p. 27). -/
theorem claim_2_4_star_identified {ρ : SCF X} {μ₁ μ₂ : StrictUtility X → ℝ}
    (h₁ : PreferenceRep μ₁ ρ) (h₂ : PreferenceRep μ₂ ρ) (x : X) (A : Finset X) :
    ∑ o ∈ starEvent A x, μ₁ o = ∑ o ∈ starEvent A x, μ₂ o := by
  by_cases hx : x ∈ A
  · rw [equation_2_1 h₁ hx, equation_2_1 h₂ hx]
  · have h : starEvent A x = ∅ := Finset.filter_eq_empty_iff.2 fun o _ ho =>
      lt_irrefl _ (ho.1 x (Finset.mem_compl.2 hx))
    rw [h, Finset.sum_empty, Finset.sum_empty]

/-- The event that `x` is the `k`-th best alternative in `X`: exactly `k - 1` alternatives are
better. -/
def kthBestEvent (k : ℕ) (x : X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun o => (strictlyAbove o x).card + 1 = k

/-- **The event that `x` is `k`-th best** (Strzalecki, p. 27) is the disjoint union of the events
`N*(x, A)` over the menus `A` that contain `x` and have `|X| - k + 1` elements. -/
theorem claim_2_4_kth_best {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ Fintype.card X) (x : X) :
    kthBestEvent k x = (Finset.univ.filter fun A : Finset X =>
      x ∈ A ∧ A.card = Fintype.card X - k + 1).biUnion fun A => starEvent A x := by
  ext o
  simp only [kthBestEvent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    mem_starEvent]
  constructor
  · intro h
    refine ⟨(strictlyAbove o x)ᶜ, ⟨by simp [strictlyAbove], ?_⟩, (compl_compl _).symm⟩
    rw [Finset.card_compl]
    omega
  · rintro ⟨A, ⟨-, hA⟩, ho⟩
    rw [ho, Finset.card_compl]
    omega

/-- **Proposition 2.15** (Strzalecki, p. 27; Falmagne): if `μ₁` and `μ₂` are distributions over
preferences that represent the same `ρ`, then the probability that `x` is `k`-th best in `X` is the
same, for all `x` and all `k = 1, …, |X|`. -/
theorem proposition_2_15 {ρ : SCF X} {μ₁ μ₂ : StrictUtility X → ℝ} (h₁ : PreferenceRep μ₁ ρ)
    (h₂ : PreferenceRep μ₂ ρ) (x : X) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ Fintype.card X) :
    ∑ o ∈ kthBestEvent k x, μ₁ o = ∑ o ∈ kthBestEvent k x, μ₂ o := by
  have hd := (claim_2_3_star_events (∅ : Finset X) x).2.2
  rw [claim_2_4_kth_best h1 hk, Finset.sum_biUnion fun A _ B _ hAB => hd A B hAB,
    Finset.sum_biUnion fun A _ B _ hAB => hd A B hAB]
  exact Finset.sum_congr rfl fun A _ => claim_2_4_star_identified h₁ h₂ x A

/-! ### Example 2.14 -/

/-- The four strict preferences of **Example 2.14** (Strzalecki, p. 27, Figure 2.2) on
`{x, y, z, w} = {0, 1, 2, 3}`: `y ≻ x ≻ w ≻ z`, `x ≻ y ≻ z ≻ w`, `y ≻ x ≻ z ≻ w` and
`x ≻ y ≻ w ≻ z`. -/
def fishburnOrder : Fin 4 → StrictUtility (Fin 4) :=
  ![⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun x => by revert x; decide,
      fun x => by revert x; decide⟩,
    ⟨![3, 2, 1, 0], ![3, 2, 1, 0], fun x => by revert x; decide,
      fun x => by revert x; decide⟩,
    ⟨![2, 3, 1, 0], ![3, 2, 0, 1], fun x => by revert x; decide,
      fun x => by revert x; decide⟩,
    ⟨![3, 2, 0, 1], ![2, 3, 1, 0], fun x => by revert x; decide,
      fun x => by revert x; decide⟩]

/-- The distribution `μ₁` of Example 2.14: probability `1/2` for `y ≻ x ≻ w ≻ z` and for
`x ≻ y ≻ z ≻ w`. -/
noncomputable def fishburnLaw₁ : StrictUtility (Fin 4) → ℝ :=
  mixPreference (fun _ : Fin 2 => 1 / 2) ![fishburnOrder 0, fishburnOrder 1]

/-- The distribution `μ₂` of Example 2.14: probability `1/2` for `y ≻ x ≻ z ≻ w` and for
`x ≻ y ≻ w ≻ z`. -/
noncomputable def fishburnLaw₂ : StrictUtility (Fin 4) → ℝ :=
  mixPreference (fun _ : Fin 2 => 1 / 2) ![fishburnOrder 2, fishburnOrder 3]

/-- The four orders of Example 2.14 are those of Figure 2.2. -/
theorem fishburnOrder_spec :
    (fishburnOrder 0 2 < fishburnOrder 0 3 ∧ fishburnOrder 0 3 < fishburnOrder 0 0 ∧
      fishburnOrder 0 0 < fishburnOrder 0 1) ∧
    (fishburnOrder 1 3 < fishburnOrder 1 2 ∧ fishburnOrder 1 2 < fishburnOrder 1 1 ∧
      fishburnOrder 1 1 < fishburnOrder 1 0) ∧
    (fishburnOrder 2 3 < fishburnOrder 2 2 ∧ fishburnOrder 2 2 < fishburnOrder 2 0 ∧
      fishburnOrder 2 0 < fishburnOrder 2 1) ∧
    (fishburnOrder 3 2 < fishburnOrder 3 3 ∧ fishburnOrder 3 3 < fishburnOrder 3 1 ∧
      fishburnOrder 3 1 < fishburnOrder 3 0) := by decide

/-- **Example 2.14** (Strzalecki, p. 27, "why?"; Fishburn): `μ₁` and `μ₂` are distributions over
strict preferences that represent the same stochastic choice function, their supports are disjoint,
and the event "`y ≻ x` and `w ≻ z`" has probability `1/2` under `μ₁` and zero under `μ₂`. -/
theorem example_2_14 : (∃ ρ : SCF (Fin 4), PreferenceRep fishburnLaw₁ ρ ∧
      PreferenceRep fishburnLaw₂ ρ) ∧
    (∀ o, fishburnLaw₁ o = 0 ∨ fishburnLaw₂ o = 0) ∧ fishburnLaw₁ ≠ fishburnLaw₂ ∧
    ∑ o with o 0 < o 1 ∧ o 2 < o 3, fishburnLaw₁ o = 1 / 2 ∧
    ∑ o with o 0 < o 1 ∧ o 2 < o 3, fishburnLaw₂ o = 0 := by
  have hd : ∀ i j : Fin 2, (![fishburnOrder 0, fishburnOrder 1] : Fin 2 → StrictUtility (Fin 4)) i ≠
      (![fishburnOrder 2, fishburnOrder 3] : Fin 2 → StrictUtility (Fin 4)) j := by decide
  have d1 : IsPreferenceDistribution fishburnLaw₁ :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have d2 : IsPreferenceDistribution fishburnLaw₂ :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have e1 : ∑ o with o 0 < o 1 ∧ o 2 < o 3, fishburnLaw₁ o = 1 / 2 := by
    rw [fishburnLaw₁, sum_mixPreference, Finset.sum_filter, Fin.sum_univ_two,
      ite_eq_left (by decide), ite_eq_right (by decide), add_zero]
  have e2 : ∑ o with o 0 < o 1 ∧ o 2 < o 3, fishburnLaw₂ o = 0 := by
    rw [fishburnLaw₂, sum_mixPreference, Finset.sum_filter, Fin.sum_univ_two,
      ite_eq_right (by decide), ite_eq_right (by decide), add_zero]
  refine ⟨⟨CE.StochasticChoice.inducedSystem fishburnLaw₁ d1,
    CE.StochasticChoice.inducedSystem_rationalizes _ d1, d2, fun A _ x hx => ?_⟩, fun o => ?_,
    fun h => ?_, e1, e2⟩
  · refine ((CE.StochasticChoice.inducedSystem_rationalizes _ d1).2 A trivial x hx).trans ?_
    rw [fishburnLaw₁, fishburnLaw₂, sum_mixPreference, sum_mixPreference, Finset.sum_filter,
      Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    have key : ∀ (A : Finset (Fin 4)), ∀ x ∈ A,
        ((∀ y ∈ A, fishburnOrder 0 y ≤ fishburnOrder 0 x) ↔
            ∀ y ∈ A, fishburnOrder 2 y ≤ fishburnOrder 2 x) ∧
          ((∀ y ∈ A, fishburnOrder 1 y ≤ fishburnOrder 1 x) ↔
            ∀ y ∈ A, fishburnOrder 3 y ≤ fishburnOrder 3 x) ∨
        ((∀ y ∈ A, fishburnOrder 0 y ≤ fishburnOrder 0 x) ↔
            ∀ y ∈ A, fishburnOrder 3 y ≤ fishburnOrder 3 x) ∧
          ((∀ y ∈ A, fishburnOrder 1 y ≤ fishburnOrder 1 x) ↔
            ∀ y ∈ A, fishburnOrder 2 y ≤ fishburnOrder 2 x) := by decide
    rcases key A x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg₂ (· + ·) (ite_eq_ite_of_iff h1 _ _) (ite_eq_ite_of_iff h2 _ _)
    · rw [add_comm]
      exact congrArg₂ (· + ·) (ite_eq_ite_of_iff h2 _ _) (ite_eq_ite_of_iff h1 _ _)
  · by_cases ho : ∃ i : Fin 2,
        (![fishburnOrder 0, fishburnOrder 1] : Fin 2 → StrictUtility (Fin 4)) i = o
    · obtain ⟨i, rfl⟩ := ho
      exact Or.inr (by
        rw [fishburnLaw₂, mixPreference]
        exact Finset.sum_eq_zero fun j _ => ite_eq_right (hd i j).symm)
    · exact Or.inl (by
        rw [fishburnLaw₁, mixPreference]
        exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ho ⟨i, h⟩)
  · rw [h, e2] at e1
    norm_num at e1

/-- **What can be determined and what cannot** (Strzalecki, p. 27): the probability that `x` is
better than `y` is `ρ(x, {x, y})`. -/
theorem claim_2_4_pairs {ρ : SCF X} {μ : StrictUtility X → ℝ} (h : PreferenceRep μ ρ) {x y : X}
    (hxy : x ≠ y) : ∑ o with o y < o x, μ o = ρ.P {x, y} x := by
  rw [h.eq_sum_bestEvent (by simp)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext o
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_bestEvent, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl]
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle fun he => hxy (o.injective he).symm⟩

/-! ### Crossing preferences -/

/-- Two strict preferences **cross** if for some `k` they have the same `k` worst alternatives, but
rank the others differently and rank these `k` alternatives differently. -/
def Crossing (o τ : StrictUtility X) : Prop := ∃ k : ℕ,
  (∀ x, k ≤ (o x : ℕ) ↔ k ≤ (τ x : ℕ)) ∧ (∃ x, k ≤ (o x : ℕ) ∧ o x ≠ τ x) ∧
    ∃ x, (o x : ℕ) < k ∧ o x ≠ τ x

omit [DecidableEq X] in
/-- The preference that ranks the alternatives with rank at least `k` as `o` does, and the others as
`τ` does. -/
theorem exists_splice {o τ : StrictUtility X} {k : ℕ}
    (h : ∀ x, k ≤ (o x : ℕ) ↔ k ≤ (τ x : ℕ)) : ∃ σ : StrictUtility X,
      (∀ x, k ≤ (o x : ℕ) → σ x = o x) ∧ ∀ x, (o x : ℕ) < k → σ x = τ x := by
  let f : X → Fin (Fintype.card X) := fun x => if k ≤ (o x : ℕ) then o x else τ x
  have h1 : ∀ x, k ≤ (o x : ℕ) → f x = o x := fun x hx => ite_eq_left hx
  have h2 : ∀ x, ¬ k ≤ (o x : ℕ) → f x = τ x := fun x hx => ite_eq_right hx
  have hf : Function.Injective f := by
    intro x y hxy
    by_cases hx : k ≤ (o x : ℕ) <;> by_cases hy : k ≤ (o y : ℕ)
    · rw [h1 x hx, h1 y hy] at hxy
      exact o.injective hxy
    · rw [h1 x hx, h2 y hy] at hxy
      exact absurd ((h y).2 (hxy ▸ hx)) hy
    · rw [h2 x hx, h1 y hy] at hxy
      exact absurd ((h x).2 (hxy ▸ hy)) hx
    · rw [h2 x hx, h2 y hy] at hxy
      exact τ.injective hxy
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩),
    h1, fun x hx => h2 x (not_le.2 hx)⟩

omit [DecidableEq X] in
/-- If two preferences agree on the alternatives of rank at least `k`, then they choose the same
from a menu that contains one of these. -/
theorem choiceIndicator_eq_of_top {o τ : StrictUtility X} {k : ℕ}
    (h : ∀ x, k ≤ (o x : ℕ) ↔ k ≤ (τ x : ℕ)) (hs : ∀ x, k ≤ (o x : ℕ) → o x = τ x)
    {A : Finset X} (hA : ∃ a ∈ A, k ≤ (o a : ℕ)) (x : X) :
    choiceIndicator o A x = choiceIndicator τ A x := by
  have key : ∀ {o τ : StrictUtility X}, (∀ x, k ≤ (o x : ℕ) ↔ k ≤ (τ x : ℕ)) →
      (∀ x, k ≤ (o x : ℕ) → o x = τ x) → (∃ a ∈ A, k ≤ (o a : ℕ)) →
        (∀ y ∈ A, o y ≤ o x) → ∀ y ∈ A, τ y ≤ τ x := by
    intro o τ h hs hA hb y hy
    obtain ⟨a, ha, hka⟩ := hA
    have hx : k ≤ (o x : ℕ) := hka.trans (hb a ha)
    by_cases hy' : k ≤ (o y : ℕ)
    · rw [← hs x hx, ← hs y hy']
      exact hb y hy
    · have h1 : (τ y : ℕ) < k := not_le.1 fun h2 => hy' ((h y).2 h2)
      exact (h1.trans_le ((h x).1 hx)).le
  obtain ⟨a, ha, hka⟩ := hA
  have h1 : (∀ y ∈ A, o y ≤ o x) ↔ ∀ y ∈ A, τ y ≤ τ x :=
    ⟨key h hs ⟨a, ha, hka⟩, key (fun x => (h x).symm) (fun x hx => (hs x ((h x).2 hx)).symm)
      ⟨a, ha, (h a).1 hka⟩⟩
  simp only [choiceIndicator]
  exact ite_eq_ite_of_iff h1 _ _

omit [DecidableEq X] in
/-- Two preferences that agree on a menu choose the same from it. -/
theorem choiceIndicator_eq_of_eq {o τ : StrictUtility X} {A : Finset X}
    (hs : ∀ x ∈ A, o x = τ x) {x : X} (hx : x ∈ A) :
    choiceIndicator o A x = choiceIndicator τ A x := by
  have h1 : (∀ y ∈ A, o y ≤ o x) ↔ ∀ y ∈ A, τ y ≤ τ x :=
    forall₂_congr fun y hy => by rw [hs x hx, hs y hy]
  simp only [choiceIndicator]
  exact ite_eq_ite_of_iff h1 _ _

omit [DecidableEq X] in
/-- **Exchange of the lower parts**: for two crossing preferences there are two others which
together make the same choices. -/
theorem Crossing.exchange {o τ : StrictUtility X} (h : Crossing o τ) :
    ∃ σ₁ σ₂ : StrictUtility X, σ₁ ≠ o ∧ σ₁ ≠ τ ∧ σ₂ ≠ o ∧ σ₂ ≠ τ ∧
      ∀ A : Finset X, ∀ x ∈ A, choiceIndicator o A x + choiceIndicator τ A x =
        choiceIndicator σ₁ A x + choiceIndicator σ₂ A x := by
  obtain ⟨k, hk, ⟨a, ha, hne⟩, b, hb, hne'⟩ := h
  obtain ⟨σ₁, h1, h2⟩ := exists_splice hk
  obtain ⟨σ₂, h3, h4⟩ := exists_splice fun x => (hk x).symm
  have hb' : (τ b : ℕ) < k := not_le.1 fun h => absurd ((hk b).2 h) (not_le.2 hb)
  refine ⟨σ₁, σ₂, fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_, fun A x hx => ?_⟩
  · exact hne' (by rw [← h2 b hb, he])
  · exact hne (by rw [← h1 a ha, he])
  · exact hne (by rw [← h3 a ((hk a).1 ha), he])
  · exact hne' (by rw [← h4 b hb', he])
  · have e1 : ∀ x, k ≤ (o x : ℕ) ↔ k ≤ (σ₁ x : ℕ) := fun x => by
      by_cases hx : k ≤ (o x : ℕ)
      · rw [h1 x hx]
      · rw [h2 x (not_le.1 hx), hk]
    have e2 : ∀ x, k ≤ (τ x : ℕ) ↔ k ≤ (σ₂ x : ℕ) := fun x => by
      by_cases hx : k ≤ (τ x : ℕ)
      · rw [h3 x hx]
      · rw [h4 x (not_le.1 hx), ← hk]
    by_cases hA : ∃ a ∈ A, k ≤ (o a : ℕ)
    · obtain ⟨c, hc, hkc⟩ := hA
      rw [choiceIndicator_eq_of_top e1 (fun x hx => (h1 x hx).symm) ⟨c, hc, hkc⟩,
        choiceIndicator_eq_of_top e2 (fun x hx => (h3 x hx).symm) ⟨c, hc, (hk c).1 hkc⟩]
    · push Not at hA
      rw [choiceIndicator_eq_of_eq (τ := σ₂) (fun y hy => (h4 y
          (not_le.1 fun h => absurd ((hk y).2 h) (not_le.2 (hA y hy)))).symm) hx,
        choiceIndicator_eq_of_eq (o := τ) (τ := σ₁) (fun y hy => (h2 y (hA y hy)).symm) hx,
        add_comm]

/-- `PreferenceRep` with the numbers `p_≽(x, A)`. -/
theorem preferenceRep_iff_choiceIndicator {μ : StrictUtility X → ℝ} {ρ : SCF X} :
    PreferenceRep μ ρ ↔ IsPreferenceDistribution μ ∧
      ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∑ o, μ o * choiceIndicator o A x := by
  rw [PreferenceRep, CE.StochasticChoice.rationalizes_iff_indicator]
  refine and_congr_right fun _ => ⟨fun h A x hx => (h A trivial x hx).trans ?_,
    fun h A _ x hx => (h A x hx).trans ?_⟩ <;>
  · refine Finset.sum_congr rfl fun o _ => ?_
    simp only [choiceIndicator]
    exact congrArg (μ o * ·) (ite_eq_ite_of_iff Iff.rfl _ _)

/-- If two preferences with positive probability cross, then there is another representation of the
same `ρ`, and its support is different: one of the two preferences has probability zero. -/
theorem exists_other_rep {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : PreferenceRep μ ρ)
    {o τ : StrictUtility X} (ho : 0 < μ o) (hτ : 0 < μ τ) (hc : Crossing o τ) :
    ∃ μ' : StrictUtility X → ℝ, PreferenceRep μ' ρ ∧ (μ' o = 0 ∨ μ' τ = 0) := by
  have hne : o ≠ τ := by
    rintro rfl
    obtain ⟨k, -, ⟨x, -, hx⟩, -⟩ := hc
    exact hx rfl
  obtain ⟨σ₁, σ₂, a1, a2, b1, b2, hex⟩ := hc.exchange
  rw [preferenceRep_iff_choiceIndicator] at h
  let e : ℝ := min (μ o) (μ τ)
  have he : 0 < e := lt_min ho hτ
  let δ : StrictUtility X → StrictUtility X → ℝ := fun σ ω => if ω = σ then 1 else 0
  have hδ : ∀ σ ω, 0 ≤ δ σ ω := fun σ ω => by
    simp only [δ]
    split_ifs <;> norm_num
  let μ' : StrictUtility X → ℝ := fun ω => μ ω + e * (δ σ₁ ω + δ σ₂ ω - δ o ω - δ τ ω)
  have hsum : ∀ f : StrictUtility X → ℝ,
      ∑ ω, μ' ω * f ω = ∑ ω, μ ω * f ω + e * (f σ₁ + f σ₂ - f o - f τ) := by
    intro f
    have h1 : ∀ σ, ∑ ω, δ σ ω * f ω = f σ := fun σ => by simp [δ]
    rw [← h1 σ₁, ← h1 σ₂, ← h1 o, ← h1 τ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [μ']
    ring
  have ho' : μ' o = μ o - e := by
    simp [μ', δ, a1.symm, b1.symm, hne]
    ring
  have hτ' : μ' τ = μ τ - e := by
    simp [μ', δ, a2.symm, b2.symm, hne.symm]
    ring
  refine ⟨μ', preferenceRep_iff_choiceIndicator.2 ⟨⟨fun ω => ?_, ?_⟩, fun A x hx => ?_⟩, ?_⟩
  · by_cases h1 : ω = o
    · rw [h1, ho']
      exact sub_nonneg.2 (min_le_left _ _)
    by_cases h2 : ω = τ
    · rw [h2, hτ']
      exact sub_nonneg.2 (min_le_right _ _)
    have h3 : μ' ω = μ ω + e * (δ σ₁ ω + δ σ₂ ω) := by simp [μ', δ, h1, h2]
    rw [h3]
    exact add_nonneg (h.1.1 ω) (mul_nonneg he.le (add_nonneg (hδ _ _) (hδ _ _)))
  · have h1 := hsum fun _ => 1
    simp only [mul_one] at h1
    rw [h1, h.1.2]
    ring
  · rw [hsum, h.2 A x hx]
    have h1 := hex A x hx
    have h2 : choiceIndicator σ₁ A x + choiceIndicator σ₂ A x - choiceIndicator o A x -
        choiceIndicator τ A x = 0 := by linarith
    rw [h2, mul_zero, add_zero]
  · rw [ho', hτ']
    rcases min_choice (μ o) (μ τ) with h1 | h1
    · exact Or.inl (sub_eq_zero.2 h1.symm)
    · exact Or.inr (sub_eq_zero.2 h1.symm)

/-! ### Uniqueness -/

omit [DecidableEq X] in
/-- The number of alternatives above `x` determines the rank of `x`. -/
theorem card_strictlyAbove (o : StrictUtility X) (x : X) :
    (strictlyAbove o x).card = Fintype.card X - 1 - (o x : ℕ) := by
  have h : strictlyAbove o x = (Finset.Ioi (o x)).map o.symm.toEmbedding := by
    ext y
    simp [strictlyAbove]
  rw [h, Finset.card_map, Fin.card_Ioi]

omit [DecidableEq X] in
/-- If the same alternatives are above `x`, then `x` has the same rank and the same alternatives
have at least any rank `k` from the rank of `x` to the next one. -/
theorem rank_of_strictlyAbove_eq {o τ : StrictUtility X} {x : X}
    (h : strictlyAbove o x = strictlyAbove τ x) : o x = τ x ∧
      (∀ y, (o x : ℕ) + 1 ≤ (o y : ℕ) ↔ (o x : ℕ) + 1 ≤ (τ y : ℕ)) ∧
        ∀ y, (o x : ℕ) ≤ (o y : ℕ) ↔ (o x : ℕ) ≤ (τ y : ℕ) := by
  have h1 : (o x : ℕ) = τ x := by
    have h2 := congrArg Finset.card h
    rw [card_strictlyAbove, card_strictlyAbove] at h2
    have := (o x).isLt
    have := (τ x).isLt
    omega
  have h3 : ∀ y, o x < o y ↔ τ x < τ y := fun y => by
    have := Finset.ext_iff.1 h y
    simpa [strictlyAbove] using this
  have h4 : ∀ y, (o x : ℕ) + 1 ≤ (o y : ℕ) ↔ (o x : ℕ) + 1 ≤ (τ y : ℕ) := fun y => by
    have := h3 y
    rw [Fin.lt_def, Fin.lt_def, ← h1] at this
    exact this
  refine ⟨Fin.ext h1, h4, fun y => ?_⟩
  by_cases hy : y = x
  · rw [hy, ← h1]
  · have h5 : (o y : ℕ) ≠ o x := fun h => hy (o.injective (Fin.ext h))
    have h6 : (τ y : ℕ) ≠ o x := fun h => hy (τ.injective (Fin.ext (h.trans h1)))
    have := h4 y
    omega

omit [DecidableEq X] in
/-- If no two preferences in `S` cross, then every preference in `S` is the only element of `S` in
one of the events `N*`. -/
theorem exists_isolating [Nonempty X] {S : Set (StrictUtility X)}
    (hS : ∀ o ∈ S, ∀ τ ∈ S, ¬ Crossing o τ) {o : StrictUtility X} (ho : o ∈ S) :
    ∃ x, ∀ τ ∈ S, strictlyAbove o x = strictlyAbove τ x → τ = o := by
  classical
  let p : ℕ → Prop := fun k => ∀ τ ∈ S, (∀ x, k ≤ (o x : ℕ) ↔ k ≤ (τ x : ℕ)) →
    ∀ x, k ≤ (o x : ℕ) → o x = τ x
  have hp : ∃ k, p k := ⟨Fintype.card X, fun τ _ _ x hx =>
    absurd (o x).isLt (not_lt.2 hx)⟩
  have hspec := Nat.find_spec hp
  by_cases h0 : Nat.find hp = 0
  · obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨x, fun τ hτ _ => Equiv.ext fun y => ?_⟩
    rw [h0] at hspec
    exact (hspec τ hτ (fun _ => by simp) y (Nat.zero_le _)).symm
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hj] at hspec
    have hmin : ¬ p j := Nat.find_min hp (by omega)
    simp only [p] at hmin
    push Not at hmin
    obtain ⟨τ₀, hτ₀, hag, y, hy, hne⟩ := hmin
    have hjn : j < Fintype.card X := hy.trans_lt (o y).isLt
    let x := o.symm ⟨j, hjn⟩
    have hx : (o x : ℕ) = j := by simp [x]
    refine ⟨x, fun τ hτ hab => ?_⟩
    obtain ⟨r1, r2, r3⟩ := rank_of_strictlyAbove_eq hab
    rw [hx] at r2 r3
    have htop : ∀ z, j ≤ (o z : ℕ) → o z = τ z := by
      intro z hz
      rcases hz.eq_or_lt with h1 | h1
      · have h2 : z = x := o.injective (Fin.ext (by rw [hx, ← h1]))
        rw [h2, r1]
      · exact hspec τ hτ r2 z h1
    have hlow1 : ∀ z, (o z : ℕ) < j → o z = τ₀ z := by
      intro z hz
      by_contra hn
      exact hS o ho τ₀ hτ₀ ⟨j, hag, ⟨y, hy, hne⟩, z, hz, hn⟩
    refine Equiv.ext fun z => ?_
    by_cases hz : j ≤ (o z : ℕ)
    · exact (htop z hz).symm
    · have hz' : ¬ j ≤ (τ z : ℕ) := fun h => hz ((r3 z).2 h)
      by_contra hn
      refine hS τ hτ τ₀ hτ₀ ⟨j, fun w => (r3 w).symm.trans (hag w), ⟨y, (r3 y).1 hy, ?_⟩, z,
        not_le.1 hz', ?_⟩
      · rw [← htop y hy]
        exact hne
      · rw [← hlow1 z (not_le.1 hz)]
        exact hn

omit [DecidableEq X] in
/-- If no two preferences in `S` cross, then a preference that is in the same event `N*(x, ·)` as
some element of `S`, for every `x`, belongs to `S`. -/
theorem mem_of_strictlyAbove {S : Set (StrictUtility X)} (hne : S.Nonempty)
    (hS : ∀ o ∈ S, ∀ τ ∈ S, ¬ Crossing o τ) {o : StrictUtility X}
    (h : ∀ x, ∃ τ ∈ S, strictlyAbove o x = strictlyAbove τ x) : o ∈ S := by
  have key : ∀ m ≤ Fintype.card X, ∃ q ∈ S, ∀ x, Fintype.card X - m ≤ (o x : ℕ) → o x = q x := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨q, hq⟩ := hne
      exact ⟨q, hq, fun x hx => absurd (o x).isLt (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨q, hq, hqo⟩ := ih (by omega)
      let j := Fintype.card X - (m + 1)
      have hj : Fintype.card X - m = j + 1 := by omega
      have hjn : j < Fintype.card X := by omega
      let x := o.symm ⟨j, hjn⟩
      have hx : (o x : ℕ) = j := by simp [x]
      obtain ⟨r, hr, hor⟩ := h x
      obtain ⟨r1, r2, -⟩ := rank_of_strictlyAbove_eq hor
      rw [hx] at r2
      rw [hj] at hqo
      have hqo' : ∀ y, j + 1 ≤ (o y : ℕ) ↔ j + 1 ≤ (q y : ℕ) := by
        intro y
        refine ⟨fun hy => hqo y hy ▸ hy, fun hy => ?_⟩
        have h1 := hqo (o.symm (q y)) (by simpa using hy)
        rw [Equiv.apply_symm_apply] at h1
        have h2 := q.injective h1
        rw [h2, Equiv.apply_symm_apply]
        exact hy
      have hqr : ∀ y, j + 1 ≤ (q y : ℕ) ↔ j + 1 ≤ (r y : ℕ) := fun y => (hqo' y).symm.trans (r2 y)
      have hstep : ∀ y, j ≤ (o y : ℕ) → j + 1 ≤ (o y : ℕ) ∨ y = x := by
        intro y hy
        rcases hy.eq_or_lt with h1 | h1
        · exact Or.inr (o.injective (Fin.ext (by rw [hx, ← h1])))
        · exact Or.inl h1
      by_cases htop : ∀ y, j + 1 ≤ (q y : ℕ) → q y = r y
      · refine ⟨r, hr, fun y hy => ?_⟩
        rcases hstep y hy with h1 | rfl
        · exact (hqo y h1).trans (htop y ((hqo' y).1 h1))
        · exact r1
      · push Not at htop
        obtain ⟨y₀, hy₀, hne₀⟩ := htop
        refine ⟨q, hq, fun y hy => ?_⟩
        rcases hstep y hy with h1 | rfl
        · exact hqo y h1
        · by_contra hn
          refine hS q hq r hr ⟨j + 1, hqr, ⟨y₀, hy₀, hne₀⟩, x, ?_, fun h1 => hn (r1.trans h1.symm)⟩
          exact not_le.1 fun h1 => absurd ((hqo' x).2 h1) (by omega)
  obtain ⟨q, hq, h1⟩ := key (Fintype.card X) le_rfl
  have h2 : o = q := Equiv.ext fun x => h1 x (by omega)
  exact h2 ▸ hq

/-- **Characterization of uniqueness** (Strzalecki, p. 27, footnote 3; Turansick): the distribution
`μ` over strict preferences that represents `ρ` is unique iff no two preferences in the support of
`μ` cross. The condition is stated in our own form. -/
theorem footnote_3_characterization {μ : StrictUtility X → ℝ} {ρ : SCF X}
    (h : PreferenceRep μ ρ) : (∀ μ' : StrictUtility X → ℝ, PreferenceRep μ' ρ → μ' = μ) ↔
      ∀ o τ, 0 < μ o → 0 < μ τ → ¬ Crossing o τ := by
  constructor
  · intro hu o τ ho hτ hc
    obtain ⟨μ', h1, h2⟩ := exists_other_rep h ho hτ hc
    rw [hu μ' h1] at h2
    exact h2.elim ho.ne' hτ.ne'
  · intro hc μ' h'
    cases isEmpty_or_nonempty X with
    | inl hX =>
      have h1 : ∀ o τ : StrictUtility X, o = τ := fun o τ => Equiv.ext fun x => hX.elim x
      funext o
      have h2 : (Finset.univ : Finset (StrictUtility X)) = {o} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ o, fun τ _ => h1 τ o⟩
      have h3 := h.1.2
      have h4 := h'.1.2
      rw [h2, Finset.sum_singleton] at h3 h4
      rw [h3, h4]
    | inr hX =>
      let S : Set (StrictUtility X) := {o | 0 < μ o}
      have hS : ∀ o ∈ S, ∀ τ ∈ S, ¬ Crossing o τ := fun o ho τ hτ => hc o τ ho hτ
      have hpos : ∀ {ν : StrictUtility X → ℝ}, PreferenceRep ν ρ → ∀ o, ¬ 0 < ν o → ν o = 0 :=
        fun hν o ho => le_antisymm (not_lt.1 ho) (hν.1.1 o)
      have hne : S.Nonempty := by
        by_contra hn
        have h1 := h.1.2
        rw [Finset.sum_eq_zero fun o _ => hpos h o fun ho => hn ⟨o, ho⟩] at h1
        exact zero_ne_one h1
      have hmem : ∀ (o τ : StrictUtility X) x, τ ∈ starEvent (strictlyAbove o x)ᶜ x ↔
          strictlyAbove o x = strictlyAbove τ x := fun o τ x => by
        rw [mem_starEvent, compl_compl, eq_comm]
      have hsub : ∀ o, 0 < μ' o → o ∈ S := by
        intro o ho
        refine mem_of_strictlyAbove hne hS fun x => ?_
        by_contra hn
        push Not at hn
        have h1 := claim_2_4_star_identified h h' x (strictlyAbove o x)ᶜ
        rw [Finset.sum_eq_zero fun τ hτ => hpos h τ fun h2 => hn τ h2 ((hmem o τ x).1 hτ)] at h1
        have h2 := Finset.single_le_sum (f := μ') (fun τ _ => h'.1.1 τ) ((hmem o o x).2 rfl)
        linarith
      funext o
      by_cases ho : 0 < μ o
      · obtain ⟨x, hx⟩ := exists_isolating hS (o := o) ho
        have h1 := claim_2_4_star_identified h h' x (strictlyAbove o x)ᶜ
        rw [Finset.sum_eq_single_of_mem o ((hmem o o x).2 rfl) fun τ hτ hne' =>
            hpos h τ fun h2 => hne' (hx τ h2 ((hmem o τ x).1 hτ)),
          Finset.sum_eq_single_of_mem o ((hmem o o x).2 rfl) fun τ hτ hne' =>
            hpos h' τ fun h2 => hne' (hx τ (hsub τ h2) ((hmem o τ x).1 hτ))] at h1
        exact h1.symm
      · rw [hpos h o ho]
        exact hpos h' o fun h1 => ho (hsub o h1)

/-- **The distribution is unique iff its support is unique** (Strzalecki, p. 27, footnote 3;
Turansick): all representations of `ρ` are equal to `μ` iff they all have the support of `μ`. -/
theorem footnote_3_support {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : PreferenceRep μ ρ) :
    (∀ μ' : StrictUtility X → ℝ, PreferenceRep μ' ρ → μ' = μ) ↔
      ∀ μ' : StrictUtility X → ℝ, PreferenceRep μ' ρ → ∀ o, 0 < μ' o ↔ 0 < μ o := by
  constructor
  · intro hu μ' h' o
    rw [hu μ' h']
  · intro hs
    refine (footnote_3_characterization h).2 fun o τ ho hτ hc => ?_
    obtain ⟨μ', h1, h2 | h2⟩ := exists_other_rep h ho hτ hc
    · exact absurd ((hs μ' h1 o).2 ho) (h2 ▸ lt_irrefl _)
    · exact absurd ((hs μ' h1 τ).2 hτ) (h2 ▸ lt_irrefl _)

/-- Exchange of the ranks `0` and `1` and of the two highest ranks. -/
def endSwap {n : ℕ} (hn : 4 ≤ n) (v : Fin n) : Fin n :=
  ⟨if (v : ℕ) = 0 then 1 else if (v : ℕ) = 1 then 0 else if (v : ℕ) = n - 1 then n - 2
    else if (v : ℕ) = n - 2 then n - 1 else v, by
      have := v.isLt
      split_ifs <;> omega⟩

theorem endSwap_involutive {n : ℕ} (hn : 4 ≤ n) : Function.Involutive (endSwap hn) := by
  intro v
  have := v.isLt
  refine Fin.ext ?_
  simp only [endSwap]
  split_ifs <;> first | contradiction | omega

omit [DecidableEq X] in
/-- With at least four alternatives every strict preference is crossed by another one. -/
theorem exists_crossing (hX : 4 ≤ Fintype.card X) (o : StrictUtility X) :
    ∃ τ : StrictUtility X, Crossing o τ := by
  let τ : StrictUtility X := o.trans (endSwap_involutive hX).toPerm
  have hτ : ∀ x, (τ x : ℕ) = (endSwap hX (o x) : ℕ) := fun _ => rfl
  refine ⟨τ, 2, fun x => ?_, ⟨o.symm ⟨Fintype.card X - 1, by omega⟩, ?_, fun he => ?_⟩,
    o.symm ⟨0, by omega⟩, by simp, fun he => ?_⟩
  · have := (o x).isLt
    rw [hτ]
    simp only [endSwap]
    split_ifs <;> omega
  · simp only [Equiv.apply_symm_apply]
    omega
  · have h1 := congrArg Fin.val he
    rw [hτ] at h1
    simp only [Equiv.apply_symm_apply, endSwap] at h1
    split_ifs at h1 <;> omega
  · have h1 := congrArg Fin.val he
    rw [hτ] at h1
    simp [endSwap] at h1

/-- **No uniqueness for full support** (Strzalecki, p. 27, footnote 3; McClellon): if `|X| ≥ 4` and
`μ` represents `ρ` and gives positive probability to every strict preference, then there is another
distribution over strict preferences that represents `ρ`. -/
theorem footnote_3_full_support (hX : 4 ≤ Fintype.card X) {μ : StrictUtility X → ℝ} {ρ : SCF X}
    (h : PreferenceRep μ ρ) (hpos : ∀ o, 0 < μ o) :
    ∃ μ' : StrictUtility X → ℝ, PreferenceRep μ' ρ ∧ μ' ≠ μ := by
  obtain ⟨o⟩ := CE.StochasticChoice.strictUtility_nonempty (X := X)
  obtain ⟨τ, hτ⟩ := exists_crossing hX o
  by_contra hn
  push Not at hn
  exact (footnote_3_characterization h).1 hn o τ (hpos o) (hpos τ) hτ

/-- Representations with full support exist on every finite set. -/
theorem footnote_3_full_support_instance : ∃ (ρ : SCF X) (μ : StrictUtility X → ℝ),
    PreferenceRep μ ρ ∧ ∀ o, 0 < μ o := by
  have h := CE.StochasticChoice.uniform_isPreferenceDistribution (X := X)
  have : Nonempty (StrictUtility X) := CE.StochasticChoice.strictUtility_nonempty
  exact ⟨_, _, CE.StochasticChoice.inducedSystem_rationalizes _ h,
    fun _ => inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)⟩

/-- **No single preference is isolated** (Strzalecki, p. 23): with more than three
alternatives no event `N(x, A)` and no event `N*(x, A)` consists of exactly one strict
preference. -/
theorem claim_2_3_no_isolation (hX : 4 ≤ Fintype.card X) (A : Finset X) (x : X) :
    (starEvent A x).card ≠ 1 ∧ (bestEvent A x).card ≠ 1 := by
  have key : ∀ o : StrictUtility X, ∃ τ : StrictUtility X, τ ≠ o ∧
      strictlyAbove τ x = strictlyAbove o x := by
    intro o
    by_cases hx : 2 ≤ (o x : ℕ)
    · refine ⟨o.trans (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩), fun he => ?_, ?_⟩
      · have h1 := congrArg (fun τ : StrictUtility X => (τ (o.symm ⟨0, by omega⟩) : ℕ)) he
        simp at h1
      · ext y
        simp only [strictlyAbove, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
          Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff]
        split_ifs <;> simp only <;> omega
    · refine ⟨o.trans (Equiv.swap ⟨Fintype.card X - 1, by omega⟩ ⟨Fintype.card X - 2, by omega⟩),
        fun he => ?_, ?_⟩
      · have h1 := congrArg (fun τ : StrictUtility X =>
          (τ (o.symm ⟨Fintype.card X - 1, by omega⟩) : ℕ)) he
        simp at h1
        omega
      · ext y
        simp only [strictlyAbove, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
          Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff]
        split_ifs <;> simp only <;> omega
  constructor
  · intro h
    obtain ⟨o, ho⟩ := Finset.card_eq_one.1 h
    obtain ⟨τ, hne, h1⟩ := key o
    have h2 : o ∈ starEvent A x := ho ▸ Finset.mem_singleton_self o
    have h3 : τ ∈ starEvent A x := mem_starEvent.2 (h1.trans (mem_starEvent.1 h2))
    rw [ho] at h3
    exact hne (Finset.mem_singleton.1 h3)
  · intro h
    obtain ⟨o, ho⟩ := Finset.card_eq_one.1 h
    obtain ⟨τ, hne, h1⟩ := key o
    have h2 : o ∈ bestEvent A x := ho ▸ Finset.mem_singleton_self o
    have h3 : τ ∈ bestEvent A x := by
      have h4 := CE.StochasticChoice.best_compl_iff (x := x) (A := Aᶜ) (ω := o)
      have h5 := CE.StochasticChoice.best_compl_iff (x := x) (A := Aᶜ) (ω := τ)
      rw [compl_compl] at h4 h5
      exact mem_bestEvent.2 (h5.2 (h1 ▸ h4.1 (mem_bestEvent.1 h2)))
    rw [ho] at h3
    exact hne (Finset.mem_singleton.1 h3)

end Strzalecki.RandomUtility
