/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.ThreeBiddersSecondPrice
import KrishnaEnglishEfficiency.ValuationExamples
import KrishnaEnglishEfficiency.PrivateBidders

/-!
# Example 8.1: the English auction with three asymmetric bidders

Krishna, *Auction Theory*, pp. 115-116. The values are those of the second-price auction in
`ThreeBiddersSecondPrice`. Bidders are numbered `0, 1, 2` here.

* `threeValuations`, `tablePlan`: the values and the strategies of the table on p. 115. A strategy
  gives the exit price for every set of active bidders and every history of exits.
* `example_8_1_english_equilibrium`: they form an ex post equilibrium: at no signals and against no
  other contingent plan does a bidder have regrets. `claim_8_1_break_even`: the exit prices are the
  break-even prices.
* `example_8_1_english_outcome`: who wins, and at what price (Figure 8.1).
* `example_8_1_english_payments`: the expected payments `11/96`, `11/96` and `5/24`, also as the
  iterated integrals in the text.
* `example_8_1`: the expected revenue is `7/16`, less than the `175/384` of the second-price
  auction.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues
open Krishna.EnglishEfficiency (Valuations ExitPlan plansAt salePrice RegularPlans
  IsExPostEquilibrium stay_until_value_optimal winners_nonempty)

/-- The other bidder who shares the common value. -/
def partner : Fin 3 → Fin 3 := ![1, 0, 2]

/-- The values of Example 8.1 with signals in `[0, 1]`, in the form used for the English auction. -/
noncomputable def threeValuations : Valuations (Fin 3) :=
  Valuations.linear ![![1 / 2, 1 / 2, 0], ![1 / 2, 1 / 2, 0], ![0, 0, 1]] (fun _ => 1)
    (fun _ => one_pos) (fun i j => by fin_cases i <;> fin_cases j <;> simp)
    (fun i => by fin_cases i <;> simp)

theorem threeValuations_v (i : Fin 3) (x : Fin 3 → ℝ) :
    threeValuations.v i x = threeValue i x := by
  fin_cases i <;> simp [threeValuations, Valuations.linear, Fin.sum_univ_three, threeValue]

/-- **The strategies of the table on p. 115** (Krishna). Bidder 3 drops out at her value `x₃`.
Bidder 1 drops out at `x₁` while bidder 2 is active, and at `x₁/2 + p₂/2` if bidder 2 dropped out at
the price `p₂`, which is `x₂` in equilibrium. Bidder 2 does the same with the names exchanged. -/
noncomputable def tablePlan (i : Fin 3) (t : ℝ) : ExitPlan (Fin 3) := fun A q =>
  if i = 2 then t else if partner i ∈ A then t else 1 / 2 * t + 1 / 2 * q (partner i)

/-- **The entries of the table**: the exit prices for each set of active bidders. -/
theorem example_8_1_table (x₁ x₂ x₃ : ℝ) (q : Fin 3 → ℝ) :
    (tablePlan 0 x₁ {0, 1, 2} q = x₁ ∧ tablePlan 1 x₂ {0, 1, 2} q = x₂ ∧
      tablePlan 2 x₃ {0, 1, 2} q = x₃) ∧
    (tablePlan 0 x₁ {0, 1} q = x₁ ∧ tablePlan 1 x₂ {0, 1} q = x₂) ∧
    (tablePlan 0 x₁ {0, 2} q = 1 / 2 * x₁ + 1 / 2 * q 1 ∧ tablePlan 2 x₃ {0, 2} q = x₃) ∧
    (tablePlan 1 x₂ {1, 2} q = 1 / 2 * x₂ + 1 / 2 * q 0 ∧ tablePlan 2 x₃ {1, 2} q = x₃) := by
  simp [tablePlan, partner]

/-- **The exit prices are break-even prices** (Krishna, p. 115). While bidder 2 is active, `p = x₁`
is the only price at which bidder 1 breaks even if all others drop out at `p`, so that bidder 2 has
the signal `p`; after bidder 2 has left at `x₂`, the only such price is `x₁/2 + x₂/2`. -/
theorem claim_8_1_break_even (x₁ x₂ p : ℝ) :
    (threeValue 0 ![x₁, p, p] = p ↔ p = x₁) ∧
      (threeValue 0 ![x₁, x₂, p] = p ↔ p = 1 / 2 * x₁ + 1 / 2 * x₂) := by
  simp only [threeValue, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor <;> constructor <;> intro h <;> linarith

/-- The bidders in terms of one of the two who share the common value, and his partner. -/
theorem partner_cases {i : Fin 3} (hi : i ≠ 2) :
    partner i ≠ 2 ∧ partner i ≠ i ∧ partner (partner i) = i ∧
      ∀ k : Fin 3, k = i ∨ k = partner i ∨ k = 2 := by
  revert i; decide

theorem threeValue_partner {i : Fin 3} (hi : i ≠ 2) (x : Fin 3 → ℝ) :
    threeValue i x = 1 / 2 * x i + 1 / 2 * x (partner i) := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · simp [threeValue, partner]
  · simp [threeValue, partner]; ring

/-- The price at which each bidder leaves on the equilibrium path, if he does leave. -/
noncomputable def pathExit (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if i = 2 then x 2 else if (x 2 < x 0 ∧ x 2 < x 1) ∨ x i ≤ x (partner i) then x i
    else 1 / 2 * x i + 1 / 2 * x (partner i)

/-- While bidder `i ≠ 2` stays, the exit prices of the others are their signals. -/
theorem tablePlan_regular_common {x : Fin 3 → ℝ} {i : Fin 3} (hi : i ≠ 2)
    {s : Fin 3 → ExitPlan (Fin 3)} (hs : ∀ k, k ≠ i → s k = tablePlan k (x k)) :
    RegularPlans {i} x s := by
  intro A q _ hJ _ _ _ t _ _ k hk
  have hk' : k ≠ i := by simpa using (Finset.mem_sdiff.1 hk).2
  have hiA : i ∈ A := hJ (Finset.mem_singleton_self i)
  obtain ⟨h1, h2, h3, h4⟩ := partner_cases hi
  have : s k A q = x k := by
    rw [hs k hk']
    rcases h4 k with h | h | h
    · exact absurd h hk'
    · subst h; simp [tablePlan, h1, h3, hiA]
    · subst h; simp [tablePlan]
  rw [this]
  exact ⟨id, id⟩

/-- While bidder 3 stays, the exit prices of the others are the lower signal and the average. -/
theorem tablePlan_regular_private {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)}
    (hs : ∀ k, k ≠ 2 → s k = tablePlan k (x k)) :
    RegularPlans {2} (fun k => if x k ≤ x (partner k) then x k else
      1 / 2 * x k + 1 / 2 * x (partner k)) s := by
  intro A q _ hJ hq _ hord t hmin hex k hk
  obtain ⟨hkA, hk2⟩ := Finset.mem_sdiff.1 hk
  have hk' : k ≠ 2 := by simpa using hk2
  obtain ⟨h1, h2, h3, h4⟩ := partner_cases hk'
  rw [hs k hk']
  by_cases hp : partner k ∈ A
  · have e : tablePlan k (x k) A q = x k := by simp [tablePlan, hk', hp]
    have m1 := hmin k hk
    have m2 := hmin (partner k) (Finset.mem_sdiff.2 ⟨hp, by simpa using h1⟩)
    simp only [h3] at m2
    rw [e]
    obtain ⟨l, hl, hlt⟩ := hex
    have hlt' : t = (if x k ≤ x (partner k) then x k else 1 / 2 * x k + 1 / 2 * x (partner k)) ∨
        t = if x (partner k) ≤ x k then x (partner k) else
          1 / 2 * x (partner k) + 1 / 2 * x k := by
      rcases h4 l with h | h | h
      · left; rw [hlt, h]
      · right; rw [hlt, h]; simp only [h3]
      · exact absurd h (by simpa using (Finset.mem_sdiff.1 hl).2)
    simp only
    split_ifs at * with a b <;> constructor <;> intro h <;> rcases hlt' with h' | h' <;> linarith
  · have e : tablePlan k (x k) A q = 1 / 2 * x k + 1 / 2 * q (partner k) := by
      simp [tablePlan, hk', hp]
    have h5 := hord (partner k) hp k hk
    have h6 := hq (partner k) hp
    simp only [h3] at h5 h6
    rw [e, h6]
    simp only
    split_ifs at * with a b <;> constructor <;> intro h <;> linarith

/-- On the equilibrium path. -/
theorem tablePlan_regular (x : Fin 3 → ℝ) :
    RegularPlans ∅ (pathExit x) (plansAt tablePlan x) := by
  intro A q hc _ hq _ hord t hmin _ k hk
  have hkA := (Finset.mem_sdiff.1 hk).1
  by_cases hk2 : k = 2
  · subst hk2
    simp only [plansAt, tablePlan, pathExit, ↓reduceIte]
    exact ⟨id, id⟩
  obtain ⟨h1, h2, h3, h4⟩ := partner_cases hk2
  have hmem : ∀ l ∈ A, l ∈ A \ ∅ := fun l hl => by simpa using hl
  have ek : pathExit x k = if (x 2 < x 0 ∧ x 2 < x 1) ∨ x k ≤ x (partner k) then x k
      else 1 / 2 * x k + 1 / 2 * x (partner k) := by simp only [pathExit, hk2, ↓reduceIte]
  have ep : pathExit x (partner k) = if (x 2 < x 0 ∧ x 2 < x 1) ∨ x (partner k) ≤ x k then
      x (partner k) else 1 / 2 * x (partner k) + 1 / 2 * x k := by
    simp only [pathExit, h1, h3, ↓reduceIte]
  have e2 : pathExit x 2 = x 2 := by simp only [pathExit, ↓reduceIte]
  have hboth : x 2 < x 0 ∧ x 2 < x 1 → x 2 < x (partner k) := fun h => by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact h.2
    · exact h.1
  by_cases hp : partner k ∈ A
  · have e : plansAt tablePlan x k A q = x k := by simp [plansAt, tablePlan, hk2, hp]
    have m2 := hmin _ (hmem _ hp)
    rw [e, ek]
    rw [ep] at m2
    split_ifs at * with a b
    · exact ⟨id, id⟩
    · exact ⟨id, id⟩
    · constructor <;> intro h <;> [skip; skip] <;> push Not at a <;> linarith [a.2]
    · exfalso
      grind
  · have e : plansAt tablePlan x k A q = 1 / 2 * x k + 1 / 2 * q (partner k) := by
      simp [plansAt, tablePlan, hk2, hp]
    have h5 := hord _ hp k hk
    have h2A : 2 ∈ A := by
      by_contra h2A
      have : A ⊆ {k} := fun l hl => by
        rcases h4 l with h | h | h
        · simp [h]
        · exact absurd (h ▸ hl) hp
        · exact absurd (h ▸ hl) h2A
      have := Finset.card_le_card this
      simp at this
      omega
    have h6 := hord _ hp 2 (hmem _ h2A)
    have hC : ¬ (x 2 < x 0 ∧ x 2 < x 1) := fun hC => by
      rw [ep, e2] at h6
      simp only [hC, and_self, true_or, ↓reduceIte] at h6
      exact lt_asymm h6 (hboth hC)
    rw [e, hq _ hp]
    rw [ek, ep] at h5
    rw [ek, ep]
    simp only [hC, false_or] at h5 ⊢
    split_ifs at * with a b <;> constructor <;> intro h <;> linarith

/-- **Who wins and what he pays** (Krishna, pp. 115-116, Figure 8.1), for the two bidders with a
common value `V`. Let `P` be the higher signal of the two rivals. If `V > P`, bidder `i` wins alone
and pays `P`; if `V < P` he does not win; and if he wins, then `V ≥ P`. -/
theorem english_outcome_common {x : Fin 3 → ℝ} (hx : ∀ k, 0 ≤ x k) {i : Fin 3} (hi : i ≠ 2) :
    (max (x (partner i)) (x 2) < threeValue i x →
        EnglishEfficiency.winners (plansAt tablePlan x) = {i} ∧
          salePrice (plansAt tablePlan x) = max (x (partner i)) (x 2)) ∧
      (i ∈ EnglishEfficiency.winners (plansAt tablePlan x) →
        max (x (partner i)) (x 2) ≤ threeValue i x) := by
  obtain ⟨h1, h2, h3, h4⟩ := partner_cases hi
  have hreg : RegularPlans {i} x (plansAt tablePlan x) :=
    tablePlan_regular_common hi fun k _ => rfl
  rw [threeValue_partner hi]
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := max_lt_iff.1 h
    have hw : EnglishEfficiency.winners (plansAt tablePlan x) = {i} := by
      refine hreg.wins hx fun A q _ _ hq _ _ t hmin hex => ?_
      by_cases hp : partner i ∈ A
      · have : t ≤ x (partner i) := hmin _ (Finset.mem_sdiff.2 ⟨hp, by simpa using h2⟩)
        have e : plansAt tablePlan x i A q = x i := by simp [plansAt, tablePlan, hi, hp]
        rw [e]; linarith
      · obtain ⟨l, hl, rfl⟩ := hex
        have : l = 2 := by
          obtain ⟨hlA, hli⟩ := Finset.mem_sdiff.1 hl
          rcases h4 l with h | h | h
          · exact absurd h (by simpa using hli)
          · exact absurd (h ▸ hlA) hp
          · exact h
        subst this
        have e : plansAt tablePlan x i A q = 1 / 2 * x i + 1 / 2 * x (partner i) := by
          simp [plansAt, tablePlan, hi, hp, hq _ hp]
        rw [e]; exact hb
    refine ⟨hw, ?_⟩
    obtain ⟨p1, l, hl, p2⟩ := hreg.price hx (by simp) (by rw [hw]; simp)
    refine le_antisymm ?_ (max_le (p1 _ h2) (p1 _ hi.symm))
    rw [p2]
    rcases h4 l with h | h | h
    · exact absurd h hl
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _
  · intro hw
    have hpos : ∀ k, 0 ≤ pathExit x k := fun k => by
      unfold pathExit
      split_ifs
      · exact hx _
      · exact hx _
      · linarith [hx k, hx (partner k)]
    have hm := ((tablePlan_regular x).winners hpos hw).1
    have m1 := hm (partner i)
    have m2 := hm 2
    have e2 : pathExit x 2 = x 2 := by simp only [pathExit, ↓reduceIte]
    simp only [e2] at m2
    simp only [pathExit, hi, h1, h3, ↓reduceIte] at m1 m2
    have hC : (x 2 < x 0 ∧ x 2 < x 1) ↔ (x 2 < x i ∧ x 2 < x (partner i)) := by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · simp [partner]
      · simp [partner, and_comm]
    simp only [hC] at m1 m2
    refine max_le ?_ ?_
    · split_ifs at m1 with a b b <;> first | linarith | grind
    · split_ifs at m1 m2 with a b b <;> first | linarith | grind

/-- **Bidder 3 wins** if and only if her value exceeds the common value, and then she pays the
common value (Krishna, p. 116). -/
theorem english_outcome_private {x : Fin 3 → ℝ} (hx : ∀ k, 0 ≤ x k) :
    (1 / 2 * x 0 + 1 / 2 * x 1 < x 2 →
        EnglishEfficiency.winners (plansAt tablePlan x) = {2} ∧
          salePrice (plansAt tablePlan x) = 1 / 2 * x 0 + 1 / 2 * x 1) ∧
      (2 ∈ EnglishEfficiency.winners (plansAt tablePlan x) →
        1 / 2 * x 0 + 1 / 2 * x 1 ≤ x 2) := by
  have hpos : ∀ k, 0 ≤ pathExit x k := fun k => by
    unfold pathExit
    split_ifs
    · exact hx _
    · exact hx _
    · linarith [hx k, hx (partner k)]
  have e0 : pathExit x 0 = if (x 2 < x 0 ∧ x 2 < x 1) ∨ x 0 ≤ x 1 then x 0
      else 1 / 2 * x 0 + 1 / 2 * x 1 := by simp [pathExit, partner]
  have e1 : pathExit x 1 = if (x 2 < x 0 ∧ x 2 < x 1) ∨ x 1 ≤ x 0 then x 1
      else 1 / 2 * x 1 + 1 / 2 * x 0 := by simp [pathExit, partner]
  have e2 : pathExit x 2 = x 2 := by simp only [pathExit, ↓reduceIte]
  have hreg : RegularPlans {2} (fun k => if x k ≤ x (partner k) then x k else
      1 / 2 * x k + 1 / 2 * x (partner k)) (plansAt tablePlan x) :=
    tablePlan_regular_private fun k _ => rfl
  constructor
  · intro h
    have hC : ¬ (x 2 < x 0 ∧ x 2 < x 1) := fun hc => by linarith [hc.1, hc.2]
    simp only [hC, false_or] at e0 e1
    have hw : EnglishEfficiency.winners (plansAt tablePlan x) = {2} := by
      have hlt : ∀ k, k ≠ 2 → pathExit x k < pathExit x 2 := fun k hk => by
        have : k = 0 ∨ k = 1 := by omega
        rw [e2]
        rcases this with rfl | rfl
        · rw [e0]; split_ifs <;> linarith
        · rw [e1]; split_ifs <;> linarith
      obtain ⟨w, hw⟩ := winners_nonempty (plansAt tablePlan x)
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
      · refine (tablePlan_regular x).mem_winners hpos fun k => ?_
        by_cases hk : k = 2
        · rw [hk]
        · exact (hlt k hk).le
      · intro k hk
        by_contra hk2
        exact absurd (((tablePlan_regular x).winners hpos hk).1 2) (not_le.2 (hlt k hk2))
    refine ⟨hw, ?_⟩
    have hpos' : ∀ k, 0 ≤ (if x k ≤ x (partner k) then x k else
        1 / 2 * x k + 1 / 2 * x (partner k)) := fun k => by
      split_ifs
      · exact hx _
      · linarith [hx k, hx (partner k)]
    obtain ⟨p1, l, hl, p2⟩ := hreg.price hpos' (by simp) (by rw [hw]; simp)
    have q0 := p1 0 (by decide)
    have q1 := p1 1 (by decide)
    have hl' : l = 0 ∨ l = 1 := by omega
    have r0 : partner 0 = 1 := rfl
    have r1 : partner 1 = 0 := rfl
    simp only [r0, r1] at q0 q1
    rcases hl' with rfl | rfl <;> simp only [r0, r1] at p2 <;> split_ifs at * <;> linarith
  · intro hw
    have hm := ((tablePlan_regular x).winners hpos hw).1
    have m0 := hm 0
    have m1 := hm 1
    rw [e0, e2] at m0
    rw [e1, e2] at m1
    split_ifs at m0 m1 <;> linarith

/-- **Example 8.1: equilibrium of the English auction** (Krishna, p. 115). The strategies of the
table form an ex post equilibrium: at every signal profile no bidder gains by any other contingent
plan, that is, by any other choice of exit prices after the possible histories. -/
theorem example_8_1_english_equilibrium : IsExPostEquilibrium threeValuations tablePlan := by
  intro x hx i d
  have hx0 : ∀ k, 0 ≤ x k := hx.1
  by_cases hi : i = 2
  · subst hi
    refine stay_until_value_optimal threeValuations (hx0 2) ?_ ?_ d
    · rw [threeValuations_v]; simp [threeValue]
    · funext A q; simp [plansAt, tablePlan]
  obtain ⟨h1, h2, h3, h4⟩ := partner_cases hi
  set P := max (x (partner i)) (x 2) with hP
  obtain ⟨o1, o2⟩ := english_outcome_common hx0 hi
  have hprice : ∀ d, i ∈ EnglishEfficiency.winners (Function.update (plansAt tablePlan x) i d) →
      P ≤ salePrice (Function.update (plansAt tablePlan x) i d) := fun d hw => by
    have hreg : RegularPlans {i} x (Function.update (plansAt tablePlan x) i d) :=
      tablePlan_regular_common hi fun k hk => Function.update_of_ne hk _ _
    obtain ⟨p1, -⟩ := hreg.price hx0 (by simp) hw
    exact max_le (p1 _ h2) (p1 _ (Ne.symm hi))
  have hup : EnglishEfficiency.englishPayoff threeValuations x
      (Function.update (plansAt tablePlan x) i d) i ≤
      max 0 (threeValue i x - P) := by
    unfold EnglishEfficiency.englishPayoff
    split_ifs with hw
    · have hc : (1 : ℝ) ≤ ((EnglishEfficiency.winners
          (Function.update (plansAt tablePlan x) i d)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 ⟨i, hw⟩
      rw [threeValuations_v]
      have h5 := hprice d hw
      rw [div_le_iff₀ (by linarith)]
      have h6 := le_max_left 0 (threeValue i x - P)
      have h7 := le_max_right 0 (threeValue i x - P)
      nlinarith
    · exact le_max_left _ _
  refine hup.trans ?_
  rcases lt_or_ge P (threeValue i x) with h | h
  · obtain ⟨hw, hp⟩ := o1 h
    rw [max_eq_right (sub_nonneg.2 h.le)]
    unfold EnglishEfficiency.englishPayoff
    simp [hw, hp, threeValuations_v, hP]
  · rw [max_eq_left (sub_nonpos.2 h)]
    unfold EnglishEfficiency.englishPayoff
    split_ifs with hw
    · have h5 := o2 hw
      have hreg : RegularPlans {i} x (plansAt tablePlan x) :=
        tablePlan_regular_common hi fun k _ => rfl
      obtain ⟨-, l, hl, p2⟩ := hreg.price hx0 (by simp) hw
      have h6 : salePrice (plansAt tablePlan x) ≤ P := by
        rw [p2]
        rcases h4 l with h | h | h
        · exact absurd h hl
        · rw [h]; exact le_max_left _ _
        · rw [h]; exact le_max_right _ _
      rw [threeValuations_v]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    · exact le_rfl

/-- The equilibrium is an ex post equilibrium for every distribution of the signals. -/
theorem example_8_1_english_noRegret
    (S : SignalStructure fun i => Set.Icc (0 : ℝ) (threeValuations.ω i)) :
    (EnglishEfficiency.englishGame threeValuations S).NoRegret fun i t => tablePlan i t :=
  (EnglishEfficiency.isExPostEquilibrium_iff_noRegret _ _ S).1 example_8_1_english_equilibrium

/-! ### Expected payments -/

/-- What bidder `i` pays in the English auction, on average over a random draw. -/
noncomputable def englishPayment (s : Fin 3 → ExitPlan (Fin 3)) (i : Fin 3) : ℝ :=
  if i ∈ EnglishEfficiency.winners s then
    salePrice s / ((EnglishEfficiency.winners s).card : ℝ) else 0

/-- The payments add up to the price. -/
theorem sum_englishPayment (s : Fin 3 → ExitPlan (Fin 3)) :
    ∑ i, englishPayment s i = salePrice s := by
  have hc : ((EnglishEfficiency.winners s).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 (winners_nonempty s)).ne'
  simp only [englishPayment]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **Example 8.1: outcomes of the English auction** (Krishna, pp. 115-116, Figure 8.1). With
probability one: bidder 1 pays the higher of `x₂` and `x₃` if this is less than `x₁/2 + x₂/2`, and
nothing otherwise; the same holds for bidder 2 with the names exchanged; and bidder 3 pays
`x₁/2 + x₂/2` if this is less than `x₃`, and nothing otherwise. -/
theorem example_8_1_english_outcome : ∀ᵐ x ∂(cubeLaw 3),
    (∀ i, i ≠ 2 → englishPayment (plansAt tablePlan x) i =
      if max (x (partner i)) (x 2) < 1 / 2 * x 0 + 1 / 2 * x 1 then max (x (partner i)) (x 2)
        else 0) ∧
      englishPayment (plansAt tablePlan x) 2 =
        if 1 / 2 * x 0 + 1 / 2 * x 1 < x 2 then 1 / 2 * x 0 + 1 / 2 * x 1 else 0 := by
  have l1 : (![1, -1, 0] : Fin 3 → ℝ) ≠ 0 := fun h => by
    simpa using congrFun h 0
  have l2 : (![1, 1, -2] : Fin 3 → ℝ) ≠ 0 := fun h => by
    simpa using congrFun h 0
  filter_upwards [ae_cubeLaw_mem 3, ae_cubeLaw_linear l1, ae_cubeLaw_linear l2] with x hx h1 h2
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h1 h2
  have h1' : x 0 - x 1 ≠ 0 := fun h => h1 (by linarith)
  have h2' : x 0 + x 1 - 2 * x 2 ≠ 0 := fun h => h2 (by linarith)
  have hx0 : ∀ k, 0 ≤ x k := fun k => (hx k).1
  constructor
  · intro i hi
    obtain ⟨o1, o2⟩ := english_outcome_common hx0 hi
    have hv : threeValue i x = 1 / 2 * x 0 + 1 / 2 * x 1 := by simp [threeValue, hi]
    rw [hv] at o1 o2
    unfold englishPayment
    by_cases h : max (x (partner i)) (x 2) < 1 / 2 * x 0 + 1 / 2 * x 1
    · obtain ⟨hw, hp⟩ := o1 h
      simp only [h, hw, hp, Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
        div_one]
    · have hn : i ∉ EnglishEfficiency.winners (plansAt tablePlan x) := fun hw => by
        have he := le_antisymm (o2 hw) (not_lt.1 h)
        have : i = 0 ∨ i = 1 := by omega
        rcases max_choice (x (partner i)) (x 2) with hm | hm <;> rw [hm] at he
        · rcases this with rfl | rfl
          · exact h1' (by simp only [partner, Matrix.cons_val_zero] at he; linarith)
          · exact h1' (by simp only [partner, Matrix.cons_val_one, Matrix.cons_val_zero] at he
                          linarith)
        · exact h2' (by linarith)
      simp only [hn, h, ↓reduceIte]
  · obtain ⟨o1, o2⟩ := english_outcome_private hx0
    unfold englishPayment
    by_cases h : 1 / 2 * x 0 + 1 / 2 * x 1 < x 2
    · obtain ⟨hw, hp⟩ := o1 h
      simp only [h, hw, hp, Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
        div_one]
    · have hn : 2 ∉ EnglishEfficiency.winners (plansAt tablePlan x) := fun hw =>
        h2' (by linarith [o2 hw, not_lt.1 h])
      simp only [hn, h, ↓reduceIte]

/-- The integral of the higher of `c` and a uniform signal. -/
theorem integral_max' {c A : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ A) :
    ∫ z in (0 : ℝ)..A, max c z = (A ^ 2 + c ^ 2) / 2 := by
  rw [integral_two_quartics h0 h1 c 0 0 0 0 0 1 0 0 0
    (fun x _ hx => by rw [max_eq_left hx.le]; ring) fun x hx _ => by rw [max_eq_right hx.le]; ring]
  ring

/-- The payment of bidder 1 for given signals of the bidders with the common value. -/
theorem integral_payment_common {a b : ℝ} (ha : a < 1) (hb0 : 0 < b) :
    ∫ c in (0 : ℝ)..1, (if max b c < 1 / 2 * a + 1 / 2 * b then max b c else 0) =
      if b < a then ((1 / 2 * a + 1 / 2 * b) ^ 2 + b ^ 2) / 2 else 0 := by
  by_cases h : b < a
  · simp only [h, ↓reduceIte]
    rw [← integral_max' hb0.le (A := 1 / 2 * a + 1 / 2 * b) (by linarith)]
    refine integral_cut (by linarith) (by linarith) (fun c _ hc => ?_) fun c hc _ => ?_
    · simp only [max_lt (show b < 1 / 2 * a + 1 / 2 * b by linarith) hc, ↓reduceIte]
    · simp only [not_lt.2 (hc.le.trans (le_max_right b c)), ↓reduceIte]
  · have h2 : ∀ c, ¬ max b c < 1 / 2 * a + 1 / 2 * b := fun c =>
      not_lt.2 ((by linarith : 1 / 2 * a + 1 / 2 * b ≤ b).trans (le_max_left _ _))
    simp only [h2, h, ↓reduceIte, intervalIntegral.integral_zero]

/-- The expectation of a payment that is given by a bounded formula. -/
theorem integral_payment {i : Fin 3} {g : (Fin 3 → ℝ) → ℝ} (hm : Measurable g)
    (hC : ∀ x, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → |g x| ≤ 1)
    (h : ∀ᵐ x ∂(cubeLaw 3), englishPayment (plansAt tablePlan x) i = g x) :
    Integrable (fun x => englishPayment (plansAt tablePlan x) i) (cubeLaw 3) ∧
      ∫ x, englishPayment (plansAt tablePlan x) i ∂(cubeLaw 3) =
        ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, g ![a, b, c] := by
  have hg := integrable_cubeLaw hm hC
  exact ⟨hg.congr (h.mono fun x hx => hx.symm), by rw [integral_congr_ae h, integral_cube hg]⟩

theorem abs_ite_le {p : Prop} [Decidable p] {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |if p then t else 0| ≤ 1 := by
  split_ifs
  · rw [abs_of_nonneg h0]; exact h1
  · simp

/-- Two iterated integrals over the unit square agree if the integrands do in the interior. -/
theorem integral_square_congr {f g : ℝ → ℝ → ℝ}
    (h : ∀ a b, 0 < a → a < 1 → 0 < b → b < 1 → f a b = g a b) :
    ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, f a b = ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, g a b := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun b hb => h a b ha.1 ha.2 hb.1 hb.2

/-- **Example 8.1: expected payments in the English auction** (Krishna, p. 116): `11/96` for bidder
1, the same for bidder 2, and `5/24` for bidder 3. -/
theorem example_8_1_english_payments :
    ∫ x, englishPayment (plansAt tablePlan x) 0 ∂(cubeLaw 3) = 11 / 96 ∧
      ∫ x, englishPayment (plansAt tablePlan x) 1 ∂(cubeLaw 3) = 11 / 96 ∧
      ∫ x, englishPayment (plansAt tablePlan x) 2 ∂(cubeLaw 3) = 5 / 24 ∧
      ∀ i, Integrable (fun x => englishPayment (plansAt tablePlan x) i) (cubeLaw 3) := by
  have hp : ∀ i : Fin 3, i ≠ 2 → Measurable (fun x : Fin 3 → ℝ =>
      if max (x (partner i)) (x 2) < 1 / 2 * x 0 + 1 / 2 * x 1 then max (x (partner i)) (x 2)
        else 0) ∧ ∀ x : Fin 3 → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
      |if max (x (partner i)) (x 2) < 1 / 2 * x 0 + 1 / 2 * x 1 then max (x (partner i)) (x 2)
        else 0| ≤ 1 := fun i _ =>
    ⟨Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const,
      fun x hx => abs_ite_le ((hx 2).1.trans (le_max_right _ _)) (max_le (hx _).2 (hx 2).2)⟩
  obtain ⟨i0, e0⟩ := integral_payment (hp 0 (by decide)).1 (hp 0 (by decide)).2
    (example_8_1_english_outcome.mono fun x hx => hx.1 0 (by decide))
  obtain ⟨i1, e1⟩ := integral_payment (hp 1 (by decide)).1 (hp 1 (by decide)).2
    (example_8_1_english_outcome.mono fun x hx => hx.1 1 (by decide))
  obtain ⟨i2, e2⟩ := integral_payment (i := 2)
    (g := fun x => if 1 / 2 * x 0 + 1 / 2 * x 1 < x 2 then 1 / 2 * x 0 + 1 / 2 * x 1 else 0)
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const)
    (fun x hx => abs_ite_le (by linarith [(hx 0).1, (hx 1).1]) (by linarith [(hx 0).2, (hx 1).2]))
    (example_8_1_english_outcome.mono fun x hx => hx.2)
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · rw [e0]
    refine (integral_square_congr (g := fun a b =>
      if b < a then ((1 / 2 * a + 1 / 2 * b) ^ 2 + b ^ 2) / 2 else 0)
      fun a b h1 h2 h3 h4 => integral_payment_common h2 h3).trans ?_
    rw [integral_eq_quartic zero_le_one 0 0 0 (11 / 24) 0 fun a h0 h1 => ?_]
    · norm_num
    · rw [integral_two_quartics h0.le h1.le (a ^ 2 / 8) (a / 4) (5 / 8) 0 0 0 0 0 0 0
        (fun b _ hb => by simp only [hb, ↓reduceIte]; ring)
        fun b hb _ => by simp only [not_lt.2 hb.le, ↓reduceIte]; ring]
      ring
  · rw [e1]
    refine (integral_square_congr (g := fun a b =>
      if a < b then ((1 / 2 * b + 1 / 2 * a) ^ 2 + a ^ 2) / 2 else 0)
      fun a b h1 h2 h3 h4 => ?_).trans ?_
    · rw [← integral_payment_common h4 h1, add_comm (1 / 2 * b)]
      rfl
    · rw [integral_eq_quartic zero_le_one (1 / 24) (1 / 8) (5 / 8) (-(19 / 24)) 0 fun a h0 h1 => ?_]
      · norm_num
      · rw [integral_two_quartics h0.le h1.le 0 0 0 0 0 (5 * a ^ 2 / 8) (a / 4) (1 / 8) 0 0
          (fun b _ hb => by simp only [not_lt.2 hb.le, ↓reduceIte]; ring)
          fun b hb _ => by simp only [hb, ↓reduceIte]; ring]
        ring
  · rw [e2]
    refine (integral_square_congr (g := fun a b =>
      (1 / 2 * a + 1 / 2 * b) * (1 - (1 / 2 * a + 1 / 2 * b))) fun a b h1 h2 h3 h4 => ?_).trans ?_
    · rw [integral_two_quartics (m := 1 / 2 * a + 1 / 2 * b) (by linarith) (by linarith)
        0 0 0 0 0 (1 / 2 * a + 1 / 2 * b) 0 0 0 0]
      · ring
      · intro c _ hc
        change (if 1 / 2 * a + 1 / 2 * b < c then 1 / 2 * a + 1 / 2 * b else 0) = _
        simp only [not_lt.2 hc.le, ↓reduceIte]; ring
      · intro c hc _
        change (if 1 / 2 * a + 1 / 2 * b < c then 1 / 2 * a + 1 / 2 * b else 0) = _
        simp only [hc, ↓reduceIte]; ring
    · rw [integral_eq_quartic zero_le_one (1 / 6) (1 / 4) (-(1 / 4)) 0 0 fun a h0 h1 => ?_]
      · norm_num
      · rw [integral_eq_quartic zero_le_one (a / 2 - a ^ 2 / 4) (1 / 2 - a / 2) (-(1 / 4)) 0 0
          fun b _ _ => by ring]
        ring
  · fin_cases i
    · exact i0
    · exact i1
    · exact i2

/-- **The iterated integrals on p. 116** (Krishna) have the values stated there. -/
theorem example_8_1_english_integrals :
    ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..x₁, ((∫ _x₃ in (0 : ℝ)..x₂, x₂) +
        ∫ x₃ in x₂..(1 / 2 * x₁ + 1 / 2 * x₂), x₃) = 11 / 96 ∧
      2 * ∫ x₃ in (0 : ℝ)..1, ((∫ x₁ in (0 : ℝ)..x₃, ∫ x₂ in (0 : ℝ)..x₁,
          (1 / 2 * x₁ + 1 / 2 * x₂)) +
        ∫ x₁ in x₃..(min (2 * x₃) 1), ∫ x₂ in (0 : ℝ)..(2 * x₃ - x₁),
          (1 / 2 * x₁ + 1 / 2 * x₂)) = 5 / 24 := by
  constructor
  · rw [integral_eq_quartic zero_le_one 0 0 0 (11 / 24) 0 fun a h0 h1 => ?_]
    · norm_num
    · rw [integral_eq_quartic h0.le (a ^ 2 / 8) (a / 4) (5 / 8) 0 0 fun b hb0 hb => ?_]
      · ring
      · rw [intervalIntegral.integral_const, integral_id, smul_eq_mul]; ring
  · have h1 : ∀ z : ℝ, 0 < z → ∫ x₁ in (0 : ℝ)..z, ∫ x₂ in (0 : ℝ)..x₁,
        (1 / 2 * x₁ + 1 / 2 * x₂) = z ^ 3 / 4 := fun z hz => by
      rw [integral_eq_quartic hz.le 0 0 (3 / 4) 0 0 fun a h0 _ => ?_]
      · ring
      · rw [integral_eq_quartic h0.le (a / 2) (1 / 2) 0 0 0 fun b _ _ => by ring]; ring
    have h2 : ∀ z m : ℝ, z ≤ m → m ≤ 2 * z → ∫ x₁ in z..m, ∫ x₂ in (0 : ℝ)..(2 * z - x₁),
        (1 / 2 * x₁ + 1 / 2 * x₂) = z ^ 2 * (m - z) - (m ^ 3 - z ^ 3) / 12 := fun z m hzm hm => by
      rw [integral_eq_quartic hzm (z ^ 2) 0 (-(1 / 4)) 0 0 fun a _ ha => ?_]
      · ring
      · rw [integral_eq_quartic (by linarith) (a / 2) (1 / 2) 0 0 0 fun b _ _ => by ring]; ring
    rw [integral_two_quartics (m := 1 / 2) (by norm_num) (by norm_num) 0 0 0 (2 / 3) 0
      (-(1 / 12)) 0 1 (-(2 / 3)) 0 (fun z h0 hz => ?_) fun z hz h3 => ?_]
    · norm_num
    · rw [h1 z h0, min_eq_left (by linarith), h2 z _ (by linarith) le_rfl]; ring
    · rw [h1 z (by linarith), min_eq_right (by linarith), h2 z _ h3.le (by linarith)]; ring

/-- **Example 8.1** (Krishna, pp. 113-116). With asymmetric bidders the expected revenue of a
second-price auction may exceed that of an English auction: in the equilibria above the expected
revenue of the English auction is `7/16`, and that of the second-price auction is `175/384`. -/
theorem example_8_1 :
    ∫ x, salePrice (plansAt tablePlan x) ∂(cubeLaw 3) = 7 / 16 ∧
      ∫ x, threePrice (7 / 8) x ∂(cubeLaw 3) = 175 / 384 ∧
      ∫ x, salePrice (plansAt tablePlan x) ∂(cubeLaw 3) <
        ∫ x, threePrice (7 / 8) x ∂(cubeLaw 3) := by
  obtain ⟨m0, m1, m2, hi⟩ := example_8_1_english_payments
  have h1 : ∫ x, salePrice (plansAt tablePlan x) ∂(cubeLaw 3) = 7 / 16 := by
    simp only [← sum_englishPayment]
    rw [integral_finsetSum _ fun i _ => hi i, Fin.sum_univ_three, m0, m1, m2]
    norm_num
  have h2 : ∫ x, threePrice (7 / 8) x ∂(cubeLaw 3) = 175 / 384 :=
    (example_8_1_revenue (k := 7 / 8) (by norm_num) (by norm_num)).2.2
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end Krishna.Asymmetries
