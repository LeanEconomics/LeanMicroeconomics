/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.UtilityPossibilities

/-!
# Syndicate sharing rules and optional constraints

Kreps I, pp. 184–188, Proposition 8.11 and Problem 8.7. Allocations are indexed
first by state, then by household. They represent net-of-endowment consumption.
Each of the three optional constraint families is selected by a proposition, so the
convexity theorem applies to all eight combinations, including empty feasible sets.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S X : Type*} [Fintype H] [Fintype S]

/-- A net-of-endowment allocation, with one consumption amount per household and state. -/
abbrev SyndicateAllocation (H S : Type*) := S → H → ℝ

/-- Subjective expected utility of a sharing rule. -/
def SyndicateUtility (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (h : H) (x : SyndicateAllocation H S) : ℝ := ∑ s, π h s * U h (x s h)

/-- Weighted social utility, with welfare weights fixed across states. -/
def SyndicateWelfare (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (a : H → ℝ) (x : SyndicateAllocation H S) : ℝ :=
  ∑ h, a h * SyndicateUtility U π h x

/-- Adding-up constraints require consumption to fit within the state's total endowment. -/
def SyndicateResources (w : S → ℝ) : Set (SyndicateAllocation H S) :=
  {x | ∀ s, ∑ h, x s h ≤ w s}

/-- All optional constraints in pp. 185–187, expressed using net consumption. -/
def SyndicateFeasible (w : S → ℝ) (e : SyndicateAllocation H S)
    (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (privateBounds nonnegativeNet participation : Prop) : Set (SyndicateAllocation H S) :=
  {x | x ∈ SyndicateResources w ∧
    (privateBounds → ∀ s h, e s h ≤ x s h) ∧
    (nonnegativeNet → ∀ s h, 0 ≤ x s h) ∧
    (participation → ∀ h, SyndicateUtility U π h e ≤ SyndicateUtility U π h x)}

omit [Fintype S] in
/-- Aggregate resource feasibility after the change from shares to net consumption. -/
theorem syndicate_change_of_variables (y e : SyndicateAllocation H S) (z : S → ℝ) :
    (∀ s, ∑ h, y s h ≤ z s) ↔
      (fun s h => y s h + e s h) ∈ SyndicateResources (fun s => z s + ∑ h, e s h) := by
  simp [SyndicateResources, Finset.sum_add_distrib]

omit [Fintype H] [Fintype S] in
/-- Nonnegative shares are exactly net consumption above the private endowment. -/
theorem syndicate_private_bounds (y e : SyndicateAllocation H S) :
    (∀ s h, 0 ≤ y s h) ↔ ∀ s h, e s h ≤ y s h + e s h := by
  simp

omit [Fintype H] in
/-- Expected utility is concave in the full allocation when each prize utility is concave. -/
theorem syndicateUtility_concave (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hU : ∀ h, ConcaveOn ℝ Set.univ (U h)) (hπ : ∀ h s, 0 ≤ π h s) (h : H) :
    ConcaveOn ℝ Set.univ (SyndicateUtility U π h) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [SyndicateUtility, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  have hc := (hU h).2 (Set.mem_univ (x s h)) (Set.mem_univ (y s h)) ha hb hab
  have := mul_le_mul_of_nonneg_left hc (hπ h s)
  dsimp only [smul_eq_mul] at this
  nlinarith

omit [Fintype H] in
/-- Continuous prize utilities give continuous expected utility over allocations. -/
theorem syndicateUtility_continuous (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hU : ∀ h, Continuous (U h)) (h : H) : Continuous (SyndicateUtility U π h) := by
  unfold SyndicateUtility
  fun_prop

/-- **Proposition 8.11 / Problem 8.7**, convexity for every subset of optional constraints. -/
theorem proposition_8_11 (w : S → ℝ) (e : SyndicateAllocation H S)
    (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hU : ∀ h, ConcaveOn ℝ Set.univ (U h)) (hπ : ∀ h s, 0 ≤ π h s)
    (privateBounds nonnegativeNet participation : Prop) :
    Convex ℝ (SyndicateFeasible w e U π privateBounds nonnegativeNet participation) ∧
      ∀ h, ConcaveOn ℝ (SyndicateFeasible w e U π
        privateBounds nonnegativeNet participation) (SyndicateUtility U π h) := by
  have hc : Convex ℝ (SyndicateFeasible w e U π
      privateBounds nonnegativeNet participation) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun s => ?_, fun hp s h => ?_, fun hn s h => ?_, fun hp h => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc
        a * ∑ h, x s h + b * ∑ h, y s h ≤ a * w s + b * w s :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.1 s) ha)
            (mul_le_mul_of_nonneg_left (hy.1 s) hb)
        _ = w s := by rw [← add_mul, hab, one_mul]
    · change e s h ≤ a * x s h + b * y s h
      have h1 := mul_le_mul_of_nonneg_left (hx.2.1 hp s h) ha
      have h2 := mul_le_mul_of_nonneg_left (hy.2.1 hp s h) hb
      have he : a * e s h + b * e s h = e s h := by rw [← add_mul, hab, one_mul]
      linarith
    · exact add_nonneg (mul_nonneg ha (hx.2.2.1 hn s h))
        (mul_nonneg hb (hy.2.2.1 hn s h))
    · have hconc := (syndicateUtility_concave U π hU hπ h).2
        (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have h1 := mul_le_mul_of_nonneg_left (hx.2.2.2 hp h) ha
      have h2 := mul_le_mul_of_nonneg_left (hy.2.2.2 hp h) hb
      dsimp only [smul_eq_mul] at hconc
      have he : a * SyndicateUtility U π h e + b * SyndicateUtility U π h e =
          SyndicateUtility U π h e := by rw [← add_mul, hab, one_mul]
      linarith
  exact ⟨hc, fun h => (syndicateUtility_concave U π hU hπ h).subset
    (Set.subset_univ _) hc⟩

/-- Primitive-assumption support theorem for every efficient constrained sharing rule. -/
theorem syndicate_efficient_weights [Nonempty H] (w : S → ℝ)
    (e : SyndicateAllocation H S) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hU : ∀ h, ConcaveOn ℝ Set.univ (U h)) (hπ : ∀ h s, 0 ≤ π h s)
    (privateBounds nonnegativeNet participation : Prop) {x : SyndicateAllocation H S}
    (hx : ParetoEfficient (fun h => UtilityPref (SyndicateUtility U π h))
      (SyndicateFeasible w e U π privateBounds nonnegativeNet participation) x) :
    ∃ a : H → ℝ, (∀ h, 0 ≤ a h) ∧ a ≠ 0 ∧
      ∀ y ∈ SyndicateFeasible w e U π privateBounds nonnegativeNet participation,
        SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x := by
  obtain ⟨hc, hu⟩ := proposition_8_11 w e U π hU hπ privateBounds nonnegativeNet participation
  exact proposition_8_10_weights (proposition_8_10_convex hc hu) hx

omit [Fintype H] [Fintype S] in
/-- Participation constraints select a subset of the original Pareto frontier exactly. -/
theorem efficient_participation_iff {A : Set X} {u : H → X → ℝ} (v : H → ℝ) {x : X}
    (hx : x ∈ A) (hv : ∀ h, v h ≤ u h x) :
    ParetoEfficient (fun h => UtilityPref (u h)) {y ∈ A | ∀ h, v h ≤ u h y} x ↔
      ParetoEfficient (fun h => UtilityPref (u h)) A x := by
  constructor
  · intro he
    refine ⟨hx, fun y hy hdom => ?_⟩
    exact he.2 y ⟨hy, fun h => (hv h).trans (hdom.1 h)⟩ hdom
  · intro he
    exact ⟨⟨hx, hv⟩, fun y hy => he.2 y hy.1⟩

end Kreps.SocialChoiceEfficiency
