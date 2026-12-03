/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.Menus

/-!
# Literal menus and meals

Kreps I, §§7.1 and 7.4, pp. 149–150 and 156–159. The three outcomes are chicken,
steak and fish. The numerical valuations below realize every displayed menu ranking,
including the stronger-willed consumer's cost of resisting temptation and the consumer
who pays for flexibility. The stated examples require particular rankings, not a
particular cardinal normalization.
-/

namespace Kreps.DynamicChoice

/-- Chicken, steak and fish have indices zero, one and two. -/
abbrev Meal := Fin 3

/-- The chicken-only menu. -/
def chickenMenu : Menu Meal := singletonMenu 0

/-- The steak-only menu. -/
def steakMenu : Menu Meal := singletonMenu 1

/-- The fish-only menu. -/
def fishMenu : Menu Meal := singletonMenu 2

/-- The chicken-and-steak menu. -/
def chickenSteak : Menu Meal := ⟨{0, 1}, by simp⟩

/-- The fish-and-chicken menu. -/
def fishChicken : Menu Meal := ⟨{2, 0}, by simp⟩

/-- The fish-and-steak menu. -/
def fishSteak : Menu Meal := ⟨{2, 1}, by simp⟩

/-- The complete menu containing all three meals. -/
def allMeals : Menu Meal := ⟨{2, 1, 0}, by simp⟩

/-- The exact outcome utilities in the strategic example on p. 149. -/
def strategicMealUtility (x : Meal) : ℝ := if x = 2 then 2 else if x = 0 then 1 else 0

/-- All seven possible nonempty menus are present. -/
theorem seven_menus : Fintype.card (Menu Meal) = 7 := by decide

/-- The four available menus permit eight menu/outcome plans, as stated on pp. 149–150. -/
theorem eight_outcome_plans :
    chickenSteak.1.card + fishChicken.1.card + fishMenu.1.card + allMeals.1.card = 8 := by
  decide

/-- Specifying second-stage behavior at all four menus yields 48 complete strategies. -/
theorem forty_eight_complete_plans :
    4 * (chickenSteak.1.card * fishChicken.1.card * fishMenu.1.card * allMeals.1.card) =
      48 := by
  decide

/-- The four available menus in their printed order. -/
def exampleMenu (i : Fin 4) : Menu Meal :=
  ![chickenSteak, fishChicken, fishMenu, allMeals] i

/-- A condensed plan specifies the initial menu and the meal ultimately consumed. -/
abbrev CondensedMealPlan := (i : Fin 4) × {x : Meal // x ∈ (exampleMenu i).1}

/-- A complete contingent plan specifies a choice at all menus, including unchosen menus. -/
abbrev CompleteMealPlan := Fin 4 × ((i : Fin 4) → {x : Meal // x ∈ (exampleMenu i).1})

/-- The eight plans are counted directly as a dependent sum over available menus. -/
theorem condensed_plan_card : Fintype.card CondensedMealPlan = 8 := by decide

/-- The 48 strategies are counted directly as complete contingent plans. -/
theorem complete_plan_card : Fintype.card CompleteMealPlan = 48 := by decide

/-- Exactly three condensed plans deliver fish. -/
theorem fish_plan_card : Fintype.card {p : CondensedMealPlan // p.2.1 = 2} = 3 := by decide

/-- The four menus' values, with the three fish-containing menus tied for the best value. -/
theorem strategic_menu_values :
    menuValue strategicMealUtility chickenSteak = 1 ∧
      menuValue strategicMealUtility fishChicken = 2 ∧
      menuValue strategicMealUtility fishMenu = 2 ∧
      menuValue strategicMealUtility allMeals = 2 := by
  norm_num [menuValue, strategicMealUtility, chickenSteak, fishChicken, fishMenu,
    singletonMenu, allMeals, Finset.sup'_insert]

/-- The future self chooses steak if available, then fish, then chicken. -/
def temptedMeal (s : Menu Meal) : Meal := if 1 ∈ s.1 then 1 else if 2 ∈ s.1 then 2 else 0

/-- The anticipated future choice is feasible on every nonempty menu. -/
theorem temptedMeal_mem (s : Menu Meal) : temptedMeal s ∈ s.1 := by
  by_cases hs : 1 ∈ s.1
  · simp [temptedMeal, hs]
  · by_cases hf : 2 ∈ s.1
    · simp [temptedMeal, hs, hf]
    · obtain ⟨x, hx⟩ := s.2
      fin_cases x <;> simp_all [temptedMeal]

/-- The future self's utility ranks steak above fish above chicken. -/
def laterMealUtility (x : Meal) : ℝ := if x = 1 then 2 else if x = 2 then 1 else 0

/-- The anticipated choice maximizes the future self's utility on every menu. -/
theorem temptedMeal_maximizes (s : Menu Meal) {x : Meal} (hx : x ∈ s.1) :
    laterMealUtility x ≤ laterMealUtility (temptedMeal s) := by
  by_cases hs : 1 ∈ s.1 <;> by_cases hf : 2 ∈ s.1 <;>
    fin_cases x <;> norm_num [temptedMeal, laterMealUtility, hs, hf] at *

/-- First-stage utility of the outcome chosen by the future self. -/
def changingTasteValue (s : Menu Meal) : ℝ := strategicMealUtility (temptedMeal s)

/-- The complete first displayed ranking on p. 156. -/
theorem changing_tastes_literal_values :
    changingTasteValue fishMenu = 2 ∧ changingTasteValue fishChicken = 2 ∧
      changingTasteValue chickenMenu = 1 ∧ changingTasteValue allMeals = 0 ∧
      changingTasteValue fishSteak = 0 ∧ changingTasteValue chickenSteak = 0 ∧
      changingTasteValue steakMenu = 0 := by
  norm_num [changingTasteValue, strategicMealUtility, temptedMeal, fishMenu, fishChicken,
    chickenMenu, allMeals, fishSteak, chickenSteak, steakMenu, singletonMenu]

/-- Current utility for the stronger-willed consumer, normalized to fish three and chicken two. -/
def selfControlUtility (x : Meal) : ℝ := if x = 2 then 3 else if x = 0 then 2 else 0

/-- The consumer chooses her preferred outcome, paying a cost when resisting available steak. -/
noncomputable def selfControlValue (s : Menu Meal) : ℝ :=
  menuValue selfControlUtility s - if 1 ∈ s.1 ∧ (2 ∈ s.1 ∨ 0 ∈ s.1) then 3 / 2 else 0

/-- The complete second displayed ranking on p. 157. -/
theorem self_control_literal_values :
    selfControlValue fishMenu = 3 ∧ selfControlValue fishChicken = 3 ∧
      selfControlValue chickenMenu = 2 ∧ selfControlValue allMeals = 3 / 2 ∧
      selfControlValue fishSteak = 3 / 2 ∧ selfControlValue chickenSteak = 1 / 2 ∧
      selfControlValue steakMenu = 0 := by
  norm_num [selfControlValue, selfControlUtility, menuValue, fishMenu, fishChicken,
    chickenMenu, allMeals, fishSteak, chickenSteak, steakMenu, singletonMenu, Finset.sup'_insert]

/-- The anticipated state favors fish, while another state favors steak and never chicken. -/
def flexibilityStateUtility (unexpected : Bool) (x : Meal) : ℝ :=
  if unexpected then (if x = 1 then 1 else 0) else (if x = 2 then 2 else 0)

/-- Adding the two statewise optimal utilities represents the flexibility example. -/
noncomputable def flexibilityExampleValue (s : Menu Meal) : ℝ :=
  menuValue (flexibilityStateUtility false) s + menuValue (flexibilityStateUtility true) s

/-- The complete displayed preference-for-flexibility ranking on p. 158. -/
theorem flexibility_literal_values :
    flexibilityExampleValue allMeals = 3 ∧ flexibilityExampleValue fishSteak = 3 ∧
      flexibilityExampleValue fishChicken = 2 ∧ flexibilityExampleValue fishMenu = 2 ∧
      flexibilityExampleValue chickenSteak = 1 ∧ flexibilityExampleValue steakMenu = 1 ∧
      flexibilityExampleValue chickenMenu = 0 := by
  norm_num [flexibilityExampleValue, flexibilityStateUtility, menuValue, fishMenu, fishChicken,
    chickenMenu, allMeals, fishSteak, chickenSteak, steakMenu, singletonMenu, Finset.sup'_insert]

/-- The first-stage choices in all three examples are complete and transitive. -/
theorem alternative_examples_rational :
    Rational (UtilityPref changingTasteValue) ∧ Rational (UtilityPref selfControlValue) ∧
      Rational (UtilityPref flexibilityExampleValue) :=
  ⟨proposition_1_3a _, proposition_1_3a _, proposition_1_3a _⟩

/-- The changing-tastes consumer strictly prefers committing to fish over retaining steak. -/
theorem changing_tastes_not_standard : ¬ StandardMenuModel (UtilityPref changingTasteValue) := by
  intro h
  have ha := standardModel_axiom h fishMenu steakMenu
  have hi := ha (by norm_num [UtilityPref, changingTasteValue, strategicMealUtility, temptedMeal,
    fishMenu, steakMenu, singletonMenu])
  norm_num [Indifferent, UtilityPref, changingTasteValue, strategicMealUtility, temptedMeal,
    fishMenu, steakMenu, singletonMenu, menuUnion] at hi

/-- Costly self-control also violates the standard-model union axiom. -/
theorem self_control_not_standard : ¬ StandardMenuModel (UtilityPref selfControlValue) := by
  intro h
  have ha := standardModel_axiom h fishMenu steakMenu
  have hi := ha (by norm_num [UtilityPref, selfControlValue, selfControlUtility, menuValue,
    fishMenu, steakMenu, singletonMenu])
  norm_num [Indifferent, UtilityPref, selfControlValue, selfControlUtility, menuValue,
    fishMenu, steakMenu, singletonMenu, menuUnion, Finset.sup'_insert] at hi

/-- Strict preference for flexibility violates the axiom by raising the union value. -/
theorem flexibility_not_standard :
    ¬ StandardMenuModel (UtilityPref flexibilityExampleValue) := by
  intro h
  have ha := standardModel_axiom h fishMenu steakMenu
  have hi := ha (by norm_num [UtilityPref, flexibilityExampleValue, flexibilityStateUtility,
    menuValue, fishMenu, steakMenu, singletonMenu])
  norm_num [Indifferent, UtilityPref, flexibilityExampleValue, flexibilityStateUtility, menuValue,
    fishMenu, steakMenu, singletonMenu, menuUnion, Finset.sup'_insert] at hi

end Kreps.DynamicChoice
