/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRationalInattention.LogitRule
import StrzaleckiRationalInattention.MessageLaws

/-!
# Lemma 6.6: optimal choice with mutual information

Strzalecki, *Stochastic Choice Theory*, Section 6.3 (p. 89). The agent chooses any experiment, with
arbitrary messages, pays mutual information and chooses optimally after the message
(`ActiveMenuRep`).

* `lemma_6_6`: the average choice probabilities solve (6.5), the choice probabilities are (6.6), and
  the posterior after a recommendation is as printed.
* `lemma_6_6_recipe`: every solution of (6.5) gives optimal choice probabilities by (6.6), with the
  solution as their average; `lemma_6_6_exists`.
* `lemma_6_6_printed_false`: the solution is not unique in general, for example if two alternatives
  have the same payoffs. `lemma_6_6_unique` is uniqueness under a condition of independence, which
  is not in the book.
* `lemma_6_6_log_base_printed_false`: with the logarithm to the base 2 of Definition 6.5, formula
  (6.6) is false. The lemma holds for natural logarithms, so for Definition 6.5 with `κ / log 2` in
  the place of the parameter (`lemma_6_6_base_two`).
-/

namespace Strzalecki.RationalInattention

open MeasureTheory BayesianChoice RandomUtility
open scoped ENNReal

universe u

variable {X : Type u} {S : Type*} [Fintype S] {κ : ℝ} {p : beliefSet S} {v : X → S → ℝ}
  {A : Finset X} {hA : A.Nonempty} {r : S → X → ℝ}

/-! ### Following recommendations -/

theorem recommendedValue_eq (p : S → ℝ) (v : X → S → ℝ) (A : Finset X) (r : S → X → ℝ) :
    recommendedValue p (fun x : A => v x) (recommendation A r) =
      ∑ x : A, ∑ s, p s * r s x * v x s := rfl

/-- To follow the recommendations is never better than to choose optimally. -/
theorem recommendedValue_le (v : X → S → ℝ) (hA : A.Nonempty)
    (hr : IsExperiment (recommendation A r)) :
    recommendedValue (p : S → ℝ) (fun x : A => v x) (recommendation A r) ≤
      informedValue v A hA (experimentLaw p (recommendation A r) hr) := by
  rw [claim_6_2_value_forms]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [messageProb_mul_menuValue p.2.1 fun s => (hr s).1 x]
  exact Finset.le_sup' (fun y => ∑ s, (p : S → ℝ) s * recommendation A r s x * v y s) x.2

/-- **Obedience** holds iff it is optimal to follow the recommendations. -/
theorem recommendedValue_eq_iff (v : X → S → ℝ) (hA : A.Nonempty)
    (hr : IsExperiment (recommendation A r)) :
    recommendedValue (p : S → ℝ) (fun x : A => v x) (recommendation A r) =
      informedValue v A hA (experimentLaw p (recommendation A r) hr) ↔
        Obedience (p : S → ℝ) v A r := by
  rw [obedience_iff_joint p.2.1 v fun s x hx => (hr s).1 ⟨x, hx⟩, claim_6_2_value_forms,
    recommendedValue, experimentValue, Finset.sum_eq_sum_iff_of_le]
  · constructor
    · intro h x hx y hy
      have h1 := h ⟨x, hx⟩ (Finset.mem_univ _)
      rw [messageProb_mul_menuValue p.2.1 fun s => (hr s).1 ⟨x, hx⟩] at h1
      exact (Finset.le_sup' (fun y => ∑ s, (p : S → ℝ) s * recommendation A r s ⟨x, hx⟩ * v y s)
        hy).trans h1.ge
    · intro h x _
      rw [messageProb_mul_menuValue p.2.1 fun s => (hr s).1 x]
      exact le_antisymm (Finset.le_sup'
        (fun y => ∑ s, (p : S → ℝ) s * recommendation A r s x * v y s) x.2)
        (Finset.sup'_le _ _ fun y hy => h x x.2 y hy)
  · intro x _
    rw [messageProb_mul_menuValue p.2.1 fun s => (hr s).1 x]
    exact Finset.le_sup' (fun y => ∑ s, (p : S → ℝ) s * recommendation A r s x * v y s) x.2

theorem miCost_ne_top (κ : ℝ) (μ : Law S) : miCost κ μ ≠ ⊤ := ENNReal.ofReal_ne_top

theorem blackwellMonotone_miCost (hκ : 0 ≤ κ) : BlackwellMonotone (miCost (S := S) κ) :=
  (isUPS_miCost hκ).isPS.properties.2.1

/-- The value minus the cost of recommendations, if they are followed. -/
theorem netPayoff_le_netValue (hκ : 0 ≤ κ) (v : X → S → ℝ) (hA : A.Nonempty)
    (hr : IsExperiment (recommendation A r)) :
    (netPayoff κ (p : S → ℝ) (fun x : A => v x) (recommendation A r) : EReal) ≤
      netValue (informedValue v A hA (experimentLaw p (recommendation A r) hr))
        (miCost κ (experimentLaw p (recommendation A r) hr)) := by
  rw [netValue_of_ne_top _ (miCost_ne_top κ _), toReal_miCost_experimentLaw hκ,
    EReal.coe_le_coe_iff]
  exact sub_le_sub_right (recommendedValue_le v hA hr) _

theorem netPayoff_eq_netValue (hκ : 0 ≤ κ) (hA : A.Nonempty)
    (hr : IsExperiment (recommendation A r)) (ho : Obedience (p : S → ℝ) v A r) :
    (netPayoff κ (p : S → ℝ) (fun x : A => v x) (recommendation A r) : EReal) =
      netValue (informedValue v A hA (experimentLaw p (recommendation A r) hr))
        (miCost κ (experimentLaw p (recommendation A r) hr)) := by
  rw [netValue_of_ne_top _ (miCost_ne_top κ _), toReal_miCost_experimentLaw hκ,
    ← (recommendedValue_eq_iff v hA hr).2 ho]
  rfl

open Classical in
/-- Recommendations with messages in `A` as a rule on `X`. -/
noncomputable def extendRule (A : Finset X) (r : S → A → ℝ) (s : S) (x : X) : ℝ :=
  if h : x ∈ A then r s ⟨x, h⟩ else 0

omit [Fintype S] in
theorem recommendation_extendRule (r : S → A → ℝ) : recommendation A (extendRule A r) = r :=
  funext fun _ => funext fun x => dite_eq_left x.2

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Choice probabilities with an active learning representation are an optimal rule. -/
theorem ActiveMenuRep.isOptimalRule (hκ : 0 ≤ κ) (h : ActiveMenuRep (miCost κ) p v A hA r) :
    IsOptimalRule κ (p : S → ℝ) (fun x : A => v x) (recommendation A r) := by
  obtain ⟨hr, ho, hopt⟩ := claim_6_2_optimal_experiment_is_choice (blackwellMonotone_miCost hκ) h
  refine ⟨hr, fun r' hr' => ?_⟩
  rw [← recommendation_extendRule r'] at hr' ⊢
  rw [← EReal.coe_le_coe_iff, netPayoff_eq_netValue hκ hA hr ho]
  exact (netPayoff_le_netValue hκ v hA hr').trans (hopt.2 _ (barycenter_experimentLaw p hr'))

/-- **An optimal rule has an active learning representation.** The prior has full support, as in
Proposition 5.6. -/
theorem IsOptimalRule.activeMenuRep (hκ : 0 ≤ κ) (hp : FullSupport p) (hA : A.Nonempty)
    (h : IsOptimalRule κ (p : S → ℝ) (fun x : A => v x) (recommendation A r)) :
    ActiveMenuRep (miCost κ) p v A hA r := by
  have hr := h.1
  have key : ∀ ν : Law S, barycenter ν = p →
      netValue (informedValue v A hA ν) (miCost κ ν) ≤
        (netPayoff κ (p : S → ℝ) (fun x : A => v x) (recommendation A r) : EReal) := by
    intro ν hν
    obtain ⟨M, _, β, q, _, _, hq, rfl⟩ := claim_6_2_every_law hν
    obtain ⟨r', hr', ho, h1⟩ :=
      claim_6_2_recommendations (blackwellMonotone_miCost hκ) hq v A hA
    refine h1.trans ?_
    rw [← netPayoff_eq_netValue hκ hA hr' ho, EReal.coe_le_coe_iff]
    exact h.2 _ hr'
  have h1 := le_antisymm (netPayoff_le_netValue hκ v hA hr) (key _ (barycenter_experimentLaw p hr))
  have ho : Obedience (p : S → ℝ) v A r := by
    refine (recommendedValue_eq_iff v hA hr).1 ?_
    rw [netValue_of_ne_top _ (miCost_ne_top κ _), toReal_miCost_experimentLaw hκ,
      EReal.coe_eq_coe_iff] at h1
    exact sub_left_inj.1 h1
  exact activeMenuRep_of_recommendation hp hr ho ⟨barycenter_experimentLaw p hr, fun ν hν =>
    (key ν hν).trans h1.le⟩

/-! ### Lemma 6.6 -/

/-- **Lemma 6.6** (Strzalecki, p. 89), for natural logarithms: if `r` are optimal choice
probabilities with the prior `p` and mutual information times `κ` as the cost, and `ρ*` is their
average, then `ρ*` solves (6.5), in every state of positive probability the choice probabilities are
(6.6), and the posterior after a recommendation `x` with `ρ*(x) > 0` is as printed. -/
theorem lemma_6_6 (hκ : 0 < κ) (h : ActiveMenuRep (miCost κ) p v A hA r) :
    IsSolution κ (p : S → ℝ) (fun x : A => v x) (fun x : A => messageProb (p : S → ℝ) r x) ∧
    (∀ s, 0 < (p : S → ℝ) s → ∀ x ∈ A, r s x =
      messageProb (p : S → ℝ) r x * Real.exp (v x s / κ) /
        ∑ y ∈ A, messageProb (p : S → ℝ) r y * Real.exp (v y s / κ)) ∧
    ∀ x ∈ A, 0 < messageProb (p : S → ℝ) r x → ∀ s, posterior (p : S → ℝ) r x s =
      (p : S → ℝ) s * Real.exp (v x s / κ) /
        ∑ y ∈ A, messageProb (p : S → ℝ) r y * Real.exp (v y s / κ) := by
  have h1 := h.isOptimalRule hκ.le
  have h2 : ∀ s, 0 < (p : S → ℝ) s → ∀ x ∈ A, r s x =
      messageProb (p : S → ℝ) r x * Real.exp (v x s / κ) /
        ∑ y ∈ A, messageProb (p : S → ℝ) r y * Real.exp (v y s / κ) := by
    intro s hs x hx
    have h3 := congrFun (h1.eq_logitRule hκ p.2 hs) ⟨x, hx⟩
    rw [← Finset.sum_coe_sort A fun y => messageProb (p : S → ℝ) r y * Real.exp (v y s / κ)]
    exact h3
  refine ⟨h1.average_isSolution hκ p.2, h2, fun x hx h0 s => ?_⟩
  rw [posterior_eq_div h0.ne']
  rcases (p.2.1 s).eq_or_lt with h4 | h4
  · rw [← h4, zero_mul, zero_mul, zero_div, zero_div]
  · rw [h2 s h4 x hx]
    field_simp

/-- **The recipe of Lemma 6.6** (Strzalecki, p. 89): a solution `w` of (6.5), plugged into (6.6),
gives optimal choice probabilities, and `w` is their average. -/
theorem lemma_6_6_recipe (hκ : 0 < κ) (hp : FullSupport p) (hA : A.Nonempty) {w : A → ℝ}
    (hw : IsSolution κ (p : S → ℝ) (fun x : A => v x) w) :
    ActiveMenuRep (miCost κ) p v A hA (extendRule A (logitRule κ (fun x : A => v x) w)) ∧
      ∀ x : A, messageProb (p : S → ℝ) (extendRule A (logitRule κ (fun x : A => v x) w)) x =
        w x := by
  constructor
  · refine IsOptimalRule.activeMenuRep hκ.le hp hA ?_
    rw [recommendation_extendRule]
    exact isOptimalRule_logitRule hκ p.2 hw
  · intro x
    have h := congrFun (average_logitRule hκ p.2 hw) x
    rw [← recommendation_extendRule (logitRule κ (fun x : A => v x) w)] at h
    exact h

/-- **The agent does not pay attention to payoff-irrelevant features of the state** (Strzalecki,
p. 88), here for mutual information: if all alternatives have the same payoffs in two states of
positive probability, then the choice probabilities are the same in the two states. -/
theorem claim_6_3_payoff_irrelevant (hκ : 0 < κ) (h : ActiveMenuRep (miCost κ) p v A hA r)
    {s s' : S} (hs : 0 < (p : S → ℝ) s) (hs' : 0 < (p : S → ℝ) s')
    (hv : ∀ x ∈ A, v x s = v x s') : ∀ x ∈ A, r s x = r s' x := by
  intro x hx
  obtain ⟨-, h2, -⟩ := lemma_6_6 hκ h
  rw [h2 s hs x hx, h2 s' hs' x hx, hv x hx]
  congr 1
  exact Finset.sum_congr rfl fun y hy => by rw [hv y hy]

/-- Optimal choice probabilities exist for mutual information. -/
theorem lemma_6_6_exists (hκ : 0 < κ) (hp : FullSupport p) (v : X → S → ℝ) (hA : A.Nonempty) :
    ∃ r, ActiveMenuRep (miCost κ) p v A hA r := by
  have : Nonempty A := hA.to_subtype
  obtain ⟨w, hw⟩ := exists_isSolution κ (p : S → ℝ) fun x : A => v x
  exact ⟨_, (lemma_6_6_recipe hκ hp hA hw).1⟩

/-- **Uniqueness in Lemma 6.6, corrected** (Strzalecki, p. 89). The condition is ours: the vectors
`(exp (v x s / κ))_s` for `x ∈ A`, with `s` in the support of the prior, are affinely independent.
Then the solution of (6.5) and the optimal choice probabilities are unique. -/
theorem lemma_6_6_unique (hκ : 0 < κ)
    (hi : ∀ d : A → ℝ, ∑ x, d x = 0 →
      (∀ s, 0 < (p : S → ℝ) s → ∑ x, d x * Real.exp (v x s / κ) = 0) → d = 0)
    {r' : S → X → ℝ} (h : ActiveMenuRep (miCost κ) p v A hA r)
    (h' : ActiveMenuRep (miCost κ) p v A hA r') :
    (∀ w, IsSolution κ (p : S → ℝ) (fun x : A => v x) w →
      w = fun x : A => messageProb (p : S → ℝ) r x) ∧
    ∀ s, 0 < (p : S → ℝ) s → ∀ x ∈ A, r s x = r' s x := by
  obtain ⟨h1, h2, -⟩ := lemma_6_6 hκ h
  obtain ⟨h1', h2', -⟩ := lemma_6_6 hκ h'
  refine ⟨fun w hw => eq_of_isSolution p.2.1 hi hw h1, fun s hs x hx => ?_⟩
  have h3 := eq_of_isSolution p.2.1 hi h1 h1'
  have h4 : ∀ y ∈ A, messageProb (p : S → ℝ) r y = messageProb (p : S → ℝ) r' y := fun y hy =>
    congrFun h3 ⟨y, hy⟩
  rw [h2 s hs x hx, h2' s hs x hx, h4 x hx]
  congr 1
  exact Finset.sum_congr rfl fun y hy => by rw [h4 y hy]

/-- What is unique without the condition: the denominators of (6.6). -/
theorem lemma_6_6_unique_denominator (hκ : 0 < κ) {r' : S → X → ℝ}
    (h : ActiveMenuRep (miCost κ) p v A hA r) (h' : ActiveMenuRep (miCost κ) p v A hA r') {s : S}
    (hs : 0 < (p : S → ℝ) s) :
    ∑ y ∈ A, messageProb (p : S → ℝ) r y * Real.exp (v y s / κ) =
      ∑ y ∈ A, messageProb (p : S → ℝ) r' y * Real.exp (v y s / κ) := by
  have h1 := partition_eq_of_isSolution p.2.1 (lemma_6_6 hκ h).1 (lemma_6_6 hκ h').1 hs
  simp only [partition] at h1
  rwa [Finset.sum_coe_sort A fun y => messageProb (p : S → ℝ) r y * Real.exp (v y s / κ),
    Finset.sum_coe_sort A fun y => messageProb (p : S → ℝ) r' y * Real.exp (v y s / κ)] at h1

/-- **Lemma 6.6 for Definition 6.5 as printed**, with the logarithm to the base 2: the parameter in
(6.5) and (6.6) must be `κ / log 2`. -/
theorem lemma_6_6_base_two (hκ : 0 < κ) (h : ActiveMenuRep (definition_6_5 κ) p v A hA r) :
    IsSolution (κ / Real.log 2) (p : S → ℝ) (fun x : A => v x)
      (fun x : A => messageProb (p : S → ℝ) r x) ∧
    ∀ s, 0 < (p : S → ℝ) s → ∀ x ∈ A, r s x =
      messageProb (p : S → ℝ) r x * Real.exp (v x s / (κ / Real.log 2)) /
        ∑ y ∈ A, messageProb (p : S → ℝ) r y * Real.exp (v y s / (κ / Real.log 2)) := by
  rw [definition_6_5_eq hκ.le] at h
  have h1 := lemma_6_6 (div_pos hκ (Real.log_pos one_lt_two)) h
  exact ⟨h1.1, h1.2.1⟩

/-! ### Lemma 6.6 as printed is false -/

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- If two alternatives have the same payoffs, then probability can be moved from one to the
other in a solution of (6.5). -/
theorem isSolution_move {K : Type*} [Fintype K] [DecidableEq K] {p : S → ℝ} {u : K → S → ℝ}
    {x y : K} (hxy : x ≠ y) (h : ∀ s, u x s = u y s) {w : K → ℝ} (hw : IsSolution κ p u w) :
    IsSolution κ p u (Function.update (Function.update w x 0) y (w x + w y)) := by
  have key : ∀ g : K → ℝ, g x = g y →
      ∑ z, Function.update (Function.update w x 0) y (w x + w y) z * g z = ∑ z, w z * g z := by
    intro g hg
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y),
      ← Finset.sum_erase_add _ (fun z => w z * g z) (Finset.mem_univ y),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hxy, Finset.mem_univ x⟩),
      ← Finset.sum_erase_add _ (fun z => w z * g z) (Finset.mem_erase.2 ⟨hxy, Finset.mem_univ x⟩)]
    have h1 : ∑ z ∈ (Finset.univ.erase y).erase x,
        Function.update (Function.update w x 0) y (w x + w y) z * g z =
          ∑ z ∈ (Finset.univ.erase y).erase x, w z * g z := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hz
      rw [Function.update_of_ne hz.2.1, Function.update_of_ne hz.1]
    rw [h1, Function.update_self, Function.update_of_ne hxy, Function.update_self, hg]
    ring
  refine ⟨⟨fun z => ?_, ?_⟩, fun w' hw' => (hw.2 w' hw').trans (le_of_eq ?_)⟩
  · by_cases hz : z = y
    · rw [hz, Function.update_self]
      exact add_nonneg (hw.1.1 x) (hw.1.1 y)
    · rw [Function.update_of_ne hz]
      by_cases hz' : z = x
      · rw [hz', Function.update_self]
      · rw [Function.update_of_ne hz']
        exact hw.1.1 z
  · have h1 := key (fun _ => 1) rfl
    simp only [mul_one] at h1
    rw [h1, hw.1.2]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [key (fun z => Real.exp (u z s / κ)) (by rw [h s])]

/-- The payoff of matching the state: one for the correct and zero for the wrong alternative. -/
noncomputable def match2 (x : Fin 2) (s : Fin 2) : ℝ := if x = s then 1 else 0

/-- Three alternatives: the third is a copy of the second. -/
noncomputable def match3 (x : Fin 3) (s : Fin 2) : ℝ := if x = 0 then 1 - s else s

theorem fullSupport_halfBelief : FullSupport halfBelief := fun _ => one_half_pos

/-- **Uniqueness in Lemma 6.6 is false as printed** (Strzalecki, p. 89): with two equally likely
states and three alternatives, of which the second and the third have the same payoffs, there are
two different solutions of (6.5) and two different optimal choice probabilities. The payoffs are
not trivial: in every state there is a strictly best and a strictly worst alternative. -/
theorem lemma_6_6_printed_false : ∃ (w w' : ↥(Finset.univ : Finset (Fin 3)) → ℝ)
    (r r' : Fin 2 → Fin 3 → ℝ), w ≠ w' ∧
      IsSolution 1 (halfBelief : Fin 2 → ℝ)
        (fun x : ↥(Finset.univ : Finset (Fin 3)) => match3 x) w ∧
      IsSolution 1 (halfBelief : Fin 2 → ℝ)
        (fun x : ↥(Finset.univ : Finset (Fin 3)) => match3 x) w' ∧
      ActiveMenuRep (miCost 1) halfBelief match3 Finset.univ Finset.univ_nonempty r ∧
      ActiveMenuRep (miCost 1) halfBelief match3 Finset.univ Finset.univ_nonempty r' ∧
      ∃ x, messageProb (halfBelief : Fin 2 → ℝ) r x ≠
        messageProb (halfBelief : Fin 2 → ℝ) r' x := by
  classical
  let U : Finset (Fin 3) := Finset.univ
  let a : U := ⟨0, Finset.mem_univ _⟩
  let b : U := ⟨1, Finset.mem_univ _⟩
  let c : U := ⟨2, Finset.mem_univ _⟩
  have hbc : b ≠ c := fun h => by
    have := congrArg Subtype.val h
    exact absurd this (by decide)
  have : Nonempty U := ⟨a⟩
  obtain ⟨w, hw⟩ := exists_isSolution 1 (halfBelief : Fin 2 → ℝ) fun x : U => match3 x
  have hp : ∀ s, match3 b s = match3 c s := fun s => by
    simp [match3, b, c]
  have h1 := isSolution_move (u := fun x : U => match3 x) hbc hp hw
  have h2 := isSolution_move (u := fun x : U => match3 x) hbc.symm (fun s => (hp s).symm) hw
  -- the solution gives a positive probability to the copies
  have h3 : 0 < w b + w c := by
    by_contra hn
    have hb := hw.1.1 b
    have hc := hw.1.1 c
    have hb0 : w b = 0 := by linarith
    have hc0 : w c = 0 := by linarith
    have hsum : ∀ g : U → ℝ, ∑ z, g z = g a + g b + g c := by
      intro g
      have := Finset.sum_coe_sort U fun z => g ⟨z, Finset.mem_univ z⟩
      refine this.trans ?_
      rw [Fin.sum_univ_three]
    have ha : w a = 1 := by
      have := hw.1.2
      rw [hsum, hb0, hc0] at this
      linarith
    let w' : U → ℝ := fun z => if z = a then 1 / 2 else 1 / 4
    have hba : b ≠ a := fun h => absurd (congrArg Subtype.val h) (by decide)
    have hca : c ≠ a := fun h => absurd (congrArg Subtype.val h) (by decide)
    have hw' : w' ∈ beliefSet U := by
      refine ⟨fun z => ?_, ?_⟩
      · by_cases hz : z = a <;> simp [w', hz]
      · rw [hsum]
        simp only [w', ↓reduceIte, ite_eq_right hba, ite_eq_right hca]
        norm_num
    have h4 := hw.2 w' hw'
    simp only [logObjective, Fin.sum_univ_two, hsum, w', ↓reduceIte, ite_eq_right hba,
      ite_eq_right hca, hb0, hc0, ha] at h4
    have e1 : match3 a 0 = 1 := by simp [match3, a]
    have e2 : match3 a 1 = 0 := by simp [match3, a]
    have e3 : match3 b 0 = 0 := by simp [match3, b]
    have e4 : match3 b 1 = 1 := by simp [match3, b]
    have e5 : match3 c 0 = 0 := by simp [match3, c]
    have e6 : match3 c 1 = 1 := by simp [match3, c]
    have e7 : ∀ s, (halfBelief : Fin 2 → ℝ) s = 1 / 2 := fun _ => rfl
    simp only [e1, e2, e3, e4, e5, e6, e7, div_one, Real.exp_zero, zero_mul, add_zero, one_mul,
      Real.log_exp, mul_one, Real.log_one] at h4
    have h5 := Real.add_one_lt_exp (x := 1) one_ne_zero
    have h6 : 1 / 2 * Real.exp 1 + 1 / 4 + 1 / 4 = (Real.exp 1 + 1) / 2 := by ring
    have h7 : 1 / 2 + 1 / 4 * Real.exp 1 + 1 / 4 * Real.exp 1 = (Real.exp 1 + 1) / 2 := by ring
    rw [h6, h7] at h4
    have h8 : 1 < Real.log ((Real.exp 1 + 1) / 2) * 2 := by
      have h9 : Real.exp 1 < ((Real.exp 1 + 1) / 2) ^ 2 := by nlinarith
      have h10 := Real.log_lt_log (Real.exp_pos 1) h9
      rw [Real.log_exp, Real.log_pow] at h10
      push_cast at h10
      linarith
    linarith
  have hne : (Function.update (Function.update w b 0) c (w b + w c)) b ≠
      (Function.update (Function.update w c 0) b (w c + w b)) b := by
    rw [Function.update_of_ne hbc, Function.update_self, Function.update_self]
    linarith
  obtain ⟨r1, r2⟩ := lemma_6_6_recipe one_pos fullSupport_halfBelief Finset.univ_nonempty h1
  obtain ⟨r3, r4⟩ := lemma_6_6_recipe one_pos fullSupport_halfBelief Finset.univ_nonempty h2
  refine ⟨_, _, _, _, fun h => hne (congrFun h b), h1, h2, r1, r3, 1, ?_⟩
  rw [r2 b, r4 b]
  exact hne

/-- **Lemma 6.6 is false as printed for Definition 6.5** (Strzalecki, pp. 88-89), where the
entropy has the logarithm to the base 2: with two equally likely states, a payoff of one for the
choice that matches the state and the parameter one, formula (6.6) fails for all optimal choice
probabilities. The correct probability of a match is `2/3`, not `e / (e + 1)`. -/
theorem lemma_6_6_log_base_printed_false :
    ∃ r : Fin 2 → Fin 2 → ℝ, ActiveMenuRep (definition_6_5 1) halfBelief match2 Finset.univ
      Finset.univ_nonempty r ∧ ¬ ∀ s, ∀ x, r s x =
        messageProb (halfBelief : Fin 2 → ℝ) r x * Real.exp (match2 x s / 1) /
          ∑ y, messageProb (halfBelief : Fin 2 → ℝ) r y * Real.exp (match2 y s / 1) := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hκ : 0 < 1 / Real.log 2 := one_div_pos.2 h2
  obtain ⟨r, hr⟩ := lemma_6_6_exists hκ fullSupport_halfBelief match2 Finset.univ_nonempty
  refine ⟨r, by rwa [definition_6_5_eq zero_le_one], fun hf => ?_⟩
  obtain ⟨hs, h3, -⟩ := lemma_6_6 hκ hr
  have hexp1 : Real.exp (1 / (1 / Real.log 2)) = 2 := by
    rw [one_div_one_div, Real.exp_log two_pos]
  have hsum : ∀ g : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
      ∑ z, g z = g ⟨0, Finset.mem_univ _⟩ + g ⟨1, Finset.mem_univ _⟩ := by
    intro g
    refine (Finset.sum_coe_sort Finset.univ fun z => g ⟨z, Finset.mem_univ z⟩).trans ?_
    rw [Fin.sum_univ_two]
  set a := messageProb (halfBelief : Fin 2 → ℝ) r 0 with ha
  set b := messageProb (halfBelief : Fin 2 → ℝ) r 1 with hb
  have hab : a + b = 1 := by
    have h4 := hs.1.2
    rw [hsum] at h4
    exact h4
  have ha0 : 0 ≤ a := hs.1.1 ⟨0, Finset.mem_univ _⟩
  have hb0 : 0 ≤ b := hs.1.1 ⟨1, Finset.mem_univ _⟩
  have e : ∀ s, (halfBelief : Fin 2 → ℝ) s = 1 / 2 := fun _ => rfl
  have h4 := hs.2 (fun _ => 1 / 2) ⟨fun _ => by norm_num, by rw [hsum]; norm_num⟩
  simp only [logObjective, Fin.sum_univ_two, hsum, ← ha, ← hb, e, match2, ↓reduceIte,
    zero_ne_one, one_ne_zero, hexp1, zero_div, Real.exp_zero, mul_one] at h4
  -- the solution is interior
  have h5 : Real.log 2 < Real.log (1 / 2 * 2 + 1 / 2) + Real.log (1 / 2 + 1 / 2 * 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log two_pos (by norm_num)
  have ha1 : 0 < a := by
    refine lt_of_le_of_ne ha0 fun h6 => ?_
    have h7 : b = 1 := by linarith
    rw [← h6, h7] at h4
    norm_num at h4 h5
    linarith
  have hb1 : 0 < b := by
    refine lt_of_le_of_ne hb0 fun h6 => ?_
    have h7 : a = 1 := by linarith
    rw [← h6, h7] at h4
    norm_num at h4 h5
    linarith
  have h6 := hf 0 0
  rw [h3 0 one_half_pos 0 (Finset.mem_univ _)] at h6
  simp only [Fin.sum_univ_two, ← ha, ← hb, match2, ↓reduceIte, one_ne_zero, hexp1, zero_div,
    Real.exp_zero, mul_one, div_one] at h6
  have h7 : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at h6
  have h8 : a * b * (Real.exp 1 - 2) = 0 := by linear_combination -h6
  exact (mul_pos (mul_pos ha1 hb1) (sub_pos.2 h7)).ne' h8

end Strzalecki.RationalInattention
