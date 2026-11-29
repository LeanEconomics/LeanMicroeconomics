/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The firm as a static synergy: returns to scale and scope

Tirole, *The Theory of the Firm*, §1.2, pp. 18-21, with footnotes 15-17.

A single-product cost function is `C(q) = F + ∫₀^q C'(x) dx` for `q > 0` and `C(0) = 0`. We write
the integral as a variable cost `V` with `V(0) = 0`, continuous on `[0, ∞)` and with derivative
`C'` on `(0, ∞)` (this is the integral form by the fundamental theorem of calculus).

* `footnote_15`: strictly decreasing marginal cost implies strictly decreasing average cost.
* `footnote_16`: strictly decreasing average cost implies strict subadditivity.
* `figure_2a`, `claim_1_2_a`: the first converse is false (`C = F + cq`).
* `claim_1_2_b`: the second converse is false (Tirole cites Baumol et al.; our own
  counterexample `C(q) = 1 + q⁸/(1 + q⁸)`, twice differentiable).
* `figure_2b`: `C = F + aq²` has a U-shaped average cost with minimum at the most efficient
  scale `√(F/a)`, where marginal and average cost meet.
* `claim_1_2_c`, `footnote_17`: natural monopoly and natural duopoly.
* `claim_1_2_d`, `claim_1_2_e`: the multiproduct definition, its single-product special case,
  and economies of scope.
* `claim_1_2_f`: a firm that may operate any number of independent divisions has a subadditive
  cost function (p. 21).

Departures (docs/corrections.md): the printed definitions of strict subadditivity
(single- and multiproduct) are unsatisfiable for a one-element tuple; we require at least two
nonzero outputs (`printed_subadditivity_impossible`).
-/

namespace TIO.TheoryOfTheFirm

/-- The single-product cost function of §1.2 (Tirole, p. 19): `C(q) = F + V(q)` for `q > 0`
and `C(0) = 0`, where `V(q) = ∫₀^q C'(x) dx` is the variable cost. -/
noncomputable def costOf (F : ℝ) (V : ℝ → ℝ) (q : ℝ) : ℝ := if 0 < q then F + V q else 0

/-- **Definition** (Tirole, §1.2, p. 19). Average cost is strictly decreasing:
`C(q₂)/q₂ < C(q₁)/q₁` whenever `0 < q₁ < q₂`. -/
def ACStrictAnti (C : ℝ → ℝ) : Prop :=
  ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < q₂ → C q₂ / q₂ < C q₁ / q₁

/-- **Definition** (Tirole, §1.2, p. 19), corrected: strict subadditivity,
`∑ C(qᵢ) > C(∑ qᵢ)` for every tuple of at least two positive outputs. -/
def StrictSubadditive (C : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℝ), 2 ≤ n → (∀ i, 0 < q i) → C (∑ i, q i) < ∑ i, C (q i)

/-- The printed definition of strict subadditivity, "for any `n`-tuple of outputs". -/
def PrintedStrictSubadditive (C : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℝ), C (∑ i, q i) < ∑ i, C (q i)

/-- **Correction** (Tirole, §1.2, p. 19). The printed definition can never hold: a one-element
tuple gives `C(q₁) > C(q₁)`. -/
theorem printed_subadditivity_impossible (C : ℝ → ℝ) : ¬ PrintedStrictSubadditive C := by
  intro h
  have := h 1 (fun _ => 1)
  simp at this

/-- **Footnote 15** (Tirole, p. 19). If marginal cost is strictly decreasing on `(0, ∞)` and
`F ≥ 0`, average cost is strictly decreasing. -/
theorem footnote_15 {F : ℝ} (hF : 0 ≤ F) {V m : ℝ → ℝ} (hV0 : V 0 = 0)
    (hVc : ContinuousOn V (Set.Ici 0)) (hVd : ∀ q, 0 < q → HasDerivAt V (m q) q)
    (hm : StrictAntiOn m (Set.Ioi 0)) : ACStrictAnti (costOf F V) := by
  intro q₁ q₂ h₁ h₁₂
  have h₂ : 0 < q₂ := h₁.trans h₁₂
  have hderiv : Set.EqOn (deriv V) m (Set.Ioi 0) := fun q hq => (hVd q hq).deriv
  have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hconc : StrictConcaveOn ℝ (Set.Ici 0) V := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hVc ?_
    rw [hint]
    intro a ha b hb hab
    rw [hderiv ha, hderiv hb]
    exact hm ha hb hab
  have key := hconc.secant_strict_mono (a := 0) (x := q₁) (y := q₂) (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 h₁.le) (Set.mem_Ici.2 h₂.le) h₁.ne' h₂.ne' h₁₂
  simp only [hV0, sub_zero] at key
  have hF' : F / q₂ ≤ F / q₁ := div_le_div_of_nonneg_left hF h₁ h₁₂.le
  unfold costOf
  simp only [h₁, h₂, ↓reduceIte, add_div]
  linarith

/-- **Footnote 16** (Tirole, p. 19). Strictly decreasing average cost implies strict
subadditivity: for `q = ∑ qᵢ`, `C(qᵢ)/qᵢ > C(q)/q`, so `∑ C(qᵢ) > ∑ qᵢ C(q)/q = C(q)`. -/
theorem footnote_16 {C : ℝ → ℝ} (hC : ACStrictAnti C) : StrictSubadditive C := by
  intro n q hn hq
  set Q := ∑ i, q i with hQ
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hQpos : 0 < Q := Finset.sum_pos (fun i _ => hq i) hne
  have hlt : ∀ i, q i < Q := by
    intro i
    have h0 : (⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩ : Fin n) ≠ i := by
      intro h
      have := congrArg Fin.val h
      simp only at this
      split_ifs at this with h' <;> omega
    have hrest : 0 < ∑ k ∈ Finset.univ.erase i, q k :=
      Finset.sum_pos (fun k _ => hq k) ⟨_, Finset.mem_erase.2 ⟨h0, Finset.mem_univ _⟩⟩
    have := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
    rw [hQ]
    linarith
  have key : ∀ i, q i * (C Q / Q) < C (q i) := by
    intro i
    have := hC (q i) Q (hq i) (hlt i)
    rw [lt_div_iff₀ (hq i)] at this
    linarith [mul_comm (C Q / Q) (q i)]
  calc C Q = ∑ i, q i * (C Q / Q) := by
          rw [← Finset.sum_mul, ← hQ]; field_simp
    _ < ∑ i, C (q i) := Finset.sum_lt_sum_of_nonempty hne (fun i _ => key i)

/-- **Figure 2a** (Tirole, p. 19). The cost function `C(q) = F + cq` with `F > 0` has strictly
decreasing average cost and constant marginal cost `c`. -/
theorem figure_2a {F : ℝ} (hF : 0 < F) (c : ℝ) :
    ACStrictAnti (costOf F (fun q => c * q)) ∧
      ∀ q, HasDerivAt (fun q => F + c * q) c q := by
  refine ⟨?_, fun q => by simpa using ((hasDerivAt_id q).const_mul c).const_add F⟩
  intro q₁ q₂ h₁ h₁₂
  have h₂ : 0 < q₂ := h₁.trans h₁₂
  unfold costOf
  simp only [h₁, h₂, ↓reduceIte, add_div, mul_div_assoc, div_self h₁.ne', div_self h₂.ne']
  have : F / q₂ < F / q₁ := div_lt_div_of_pos_left hF h₁ h₁₂
  linarith

/-- **Claim** (Tirole, §1.2, p. 19): the converse of footnote 15 is false. With `F > 0` and
constant marginal cost, average cost is strictly decreasing although marginal cost is not. -/
theorem claim_1_2_a : ∃ (F : ℝ) (V m : ℝ → ℝ), 0 ≤ F ∧ V 0 = 0 ∧
    ContinuousOn V (Set.Ici 0) ∧ (∀ q, 0 < q → HasDerivAt V (m q) q) ∧
    ACStrictAnti (costOf F V) ∧ ¬ StrictAntiOn m (Set.Ioi 0) := by
  refine ⟨1, fun q => q, fun _ => 1, zero_le_one, rfl, continuousOn_id,
    fun q _ => hasDerivAt_id q, ?_, ?_⟩
  · simpa using (figure_2a one_pos 1).1
  · intro h
    have := h (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num)
    exact lt_irrefl _ this

/-- The variable cost `q⁸/(1 + q⁸)` of the counterexample `claim_1_2_b`. -/
noncomputable def tofVarCost (q : ℝ) : ℝ := q ^ 8 / (1 + q ^ 8)

/-- **Claim** (Tirole, §1.2, p. 19): the converse of footnote 16 is false (Tirole cites
Baumol et al. 1982, Proposition 2A1). The cost function `C(q) = 1 + q⁸/(1 + q⁸)` for `q > 0`,
`C(0) = 0`, is twice continuously differentiable away from zero and strictly subadditive, but its
average cost rises between `q = 9/10` and `q = 11/10`. -/
theorem claim_1_2_b :
    ContDiff ℝ 2 tofVarCost ∧ tofVarCost 0 = 0 ∧ StrictSubadditive (costOf 1 tofVarCost) ∧
      ¬ ACStrictAnti (costOf 1 tofVarCost) := by
  have hden : ∀ q : ℝ, 1 + q ^ 8 ≠ 0 := fun q => by positivity
  refine ⟨?_, by simp [tofVarCost], ?_, ?_⟩
  · unfold tofVarCost
    exact (contDiff_id.pow 8).div (contDiff_const.add (contDiff_id.pow 8)) hden
  · intro n q hn hq
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hQ : 0 < ∑ i, q i := Finset.sum_pos (fun i _ => hq i) hne
    have hlt : ∀ x : ℝ, tofVarCost x < 1 := fun x => by
      unfold tofVarCost; rw [div_lt_one (by positivity)]; linarith
    have hpos : ∀ x : ℝ, 0 < x → 0 < tofVarCost x := fun x hx => by
      unfold tofVarCost; positivity
    unfold costOf
    simp only [hQ, ↓reduceIte]
    have h1 : ∀ i, 1 < (if 0 < q i then 1 + tofVarCost (q i) else 0) := fun i => by
      simp only [hq i, ↓reduceIte]; linarith [hpos _ (hq i)]
    calc 1 + tofVarCost (∑ i, q i) < 2 := by linarith [hlt (∑ i, q i)]
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact_mod_cast hn
      _ ≤ ∑ i, (if 0 < q i then 1 + tofVarCost (q i) else 0) :=
          Finset.sum_le_sum (fun i _ => (h1 i).le)
  · intro h
    have := h (9 / 10) (11 / 10) (by norm_num) (by norm_num)
    unfold costOf tofVarCost at this
    norm_num at this

/-- **Figure 2b** (Tirole, p. 19). For `C(q) = F + aq²` with `F, a > 0` the average cost
`F/q + aq` is strictly decreasing below the most efficient scale `MES = √(F/a)` and strictly
increasing above it, and marginal cost `2aq` equals average cost at `MES`. -/
theorem figure_2b {F a : ℝ} (hF : 0 < F) (ha : 0 < a) :
    let mes := Real.sqrt (F / a)
    let ac := fun q : ℝ => costOf F (fun q => a * q ^ 2) q / q
    (∀ q₁ q₂, 0 < q₁ → q₁ < q₂ → q₂ ≤ mes → ac q₂ < ac q₁) ∧
      (∀ q₁ q₂, mes ≤ q₁ → q₁ < q₂ → ac q₁ < ac q₂) ∧ 2 * a * mes = ac mes := by
  intro mes ac
  have hmes : 0 < mes := Real.sqrt_pos.2 (div_pos hF ha)
  have hsq : mes ^ 2 = F / a := Real.sq_sqrt (div_pos hF ha).le
  have hac : ∀ q, 0 < q → ac q = F / q + a * q := by
    intro q hq
    simp only [ac, costOf, hq, ↓reduceIte]
    field_simp
  have key : ∀ q₁ q₂, 0 < q₁ → 0 < q₂ →
      ac q₂ - ac q₁ = (q₂ - q₁) * (a * q₁ * q₂ - F) / (q₁ * q₂) := by
    intro q₁ q₂ h₁ h₂
    rw [hac q₁ h₁, hac q₂ h₂]
    field_simp
    ring
  have hF' : F = a * mes ^ 2 := by rw [hsq]; field_simp
  refine ⟨fun q₁ q₂ h₁ h₁₂ h₂m => ?_, fun q₁ q₂ h₁m h₁₂ => ?_, ?_⟩
  · have h₂ : 0 < q₂ := h₁.trans h₁₂
    have hprod : a * q₁ * q₂ < F := by
      rw [hF']
      have : q₁ * q₂ < mes * mes :=
        calc q₁ * q₂ ≤ q₁ * mes := mul_le_mul_of_nonneg_left h₂m h₁.le
          _ < mes * mes := mul_lt_mul_of_pos_right (h₁₂.trans_le h₂m) hmes
      nlinarith
    have := key q₁ q₂ h₁ h₂
    have hneg : (q₂ - q₁) * (a * q₁ * q₂ - F) / (q₁ * q₂) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (mul_pos h₁ h₂)
    linarith
  · have h₁ : 0 < q₁ := hmes.trans_le h₁m
    have h₂ : 0 < q₂ := h₁.trans h₁₂
    have hprod : F < a * q₁ * q₂ := by
      rw [hF']
      have : mes * mes < q₁ * q₂ :=
        calc mes * mes ≤ q₁ * mes := mul_le_mul_of_nonneg_right h₁m hmes.le
          _ < q₁ * q₂ := mul_lt_mul_of_pos_left (h₁m.trans_lt h₁₂) h₁
      nlinarith
    have := key q₁ q₂ h₁ h₂
    have hpos : 0 < (q₂ - q₁) * (a * q₁ * q₂ - F) / (q₁ * q₂) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos h₁ h₂)
    linarith
  · rw [hac mes hmes, hF']
    field_simp
    ring

/-- **Definition** (Tirole, §1.2, p. 20). An industry is a natural monopoly if one firm is
viable but two are not: `Π(1) > 0 > Π(2)`. -/
def NaturalMonopoly (profit : ℕ → ℝ) : Prop := 0 < profit 1 ∧ profit 2 < 0

/-- **Footnote 17** (Tirole, p. 20). A natural duopoly: `Π(2) > 0 > Π(3)`. -/
def NaturalDuopoly (profit : ℕ → ℝ) : Prop := 0 < profit 2 ∧ profit 3 < 0

/-- **Claim** (Tirole, §1.2, p. 20). If per-firm profit `Π(n)` decreases with `n`, a natural
monopoly is an industry in which one firm is viable "but not two or more". -/
theorem claim_1_2_c {profit : ℕ → ℝ} (hanti : Antitone profit) (h : NaturalMonopoly profit) :
    0 < profit 1 ∧ ∀ n, 2 ≤ n → profit n < 0 :=
  ⟨h.1, fun _ hn => (hanti hn).trans_lt h.2⟩

/-- **Footnote 17** (Tirole, p. 20). With decreasing per-firm profit, in a natural duopoly two
firms are viable but no larger number is. -/
theorem footnote_17 {profit : ℕ → ℝ} (hanti : Antitone profit) (h : NaturalDuopoly profit) :
    0 < profit 2 ∧ 0 < profit 1 ∧ ∀ n, 3 ≤ n → profit n < 0 :=
  ⟨h.1, h.1.trans_le (hanti (by norm_num)), fun _ hn => (hanti hn).trans_lt h.2⟩

/-- **Definition** (Tirole, §1.2, p. 20), corrected: a multiproduct cost function on
`ℝᵐ` is strictly subadditive if `∑ C(qⁱ) > C(∑ qⁱ)` for every tuple of at least two nonzero
nonnegative production plans. (The printed condition `∑ qⁱ ≠ 0` admits one-element tuples, for
which the inequality is impossible.) -/
def StrictSubadditiveM {m : ℕ} (C : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ (n : ℕ) (q : Fin n → Fin m → ℝ), 2 ≤ n → (∀ i, 0 ≤ q i) → (∀ i, q i ≠ 0) →
    C (∑ i, q i) < ∑ i, C (q i)

/-- **Claim** (Tirole, §1.2, p. 20): the multiproduct definition "applies to the single-product
cost function as a special case (let the `m` goods be homogeneous)". If the `m` goods are the same
good, `C_m(q) = C(∑ⱼ qⱼ)`, then `C_m` is strictly subadditive exactly when `C` is. -/
theorem claim_1_2_d {m : ℕ} (hm : 0 < m) (C : ℝ → ℝ) :
    StrictSubadditiveM (fun q : Fin m → ℝ => C (∑ j, q j)) ↔ StrictSubadditive C := by
  constructor
  · intro h n q hn hq
    let e : Fin m := ⟨0, hm⟩
    have := h n (fun i => Pi.single e (q i)) hn
      (fun i => by
        intro j
        by_cases hj : j = e
        · subst hj; simp [(hq i).le]
        · simp [hj])
      (fun i hi => by
        exact (hq i).ne' (by simpa using congrFun hi e))
    simpa [Finset.sum_apply, Pi.single_apply, Finset.sum_comm (γ := Fin m)] using this
  · intro h n q hn hq0 hqne
    have hpos : ∀ i, 0 < ∑ j, q i j := by
      intro i
      have hnn : ∀ j, 0 ≤ q i j := fun j => hq0 i j
      refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hnn j) (fun h0 => hqne i ?_)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).1 h0.symm
      exact funext fun j => hall j (Finset.mem_univ j)
    have := h n (fun i => ∑ j, q i j) hn hpos
    simpa [Finset.sum_apply, Finset.sum_comm (γ := Fin m)] using this

/-- **Claim** (Tirole, §1.2, p. 20): strict subadditivity gives economies of scope,
`C(q₁, 0) + C(0, q₂) > C(q₁, q₂)` (stand-alone costs exceed the joint cost) for `q₁, q₂ > 0`. -/
theorem claim_1_2_e {C : (Fin 2 → ℝ) → ℝ} (hC : StrictSubadditiveM C) {q₁ q₂ : ℝ}
    (h₁ : 0 < q₁) (h₂ : 0 < q₂) : C ![q₁, q₂] < C ![q₁, 0] + C ![0, q₂] := by
  have := hC 2 ![![q₁, 0], ![0, q₂]] le_rfl
    (fun i => by
      intro j
      fin_cases i <;> fin_cases j <;> simp [h₁.le, h₂.le])
    (fun i hi => by
      fin_cases i
      · exact h₁.ne' (by simpa using congrFun hi 0)
      · exact h₂.ne' (by simpa using congrFun hi 1))
  have hsum : (∑ i, ![![q₁, 0], ![0, q₂]] i) = ![q₁, q₂] := by
    funext j; fin_cases j <;> simp
  simpa [hsum, Fin.sum_univ_two] using this

/-- The costs at which output `q` can be produced by independent divisions ("quasi-firms") with
positive outputs, each with cost function `C` (Tirole, §1.2, p. 21). -/
def divisionCosts (C : ℝ → ℝ) (q : ℝ) : Set ℝ :=
  {s | ∃ l : List ℝ, (∀ x ∈ l, 0 < x) ∧ l.sum = q ∧ s = (l.map C).sum}

/-- The cost function of a firm that may organize production of `q` in any number of independent
divisions. -/
noncomputable def firmCost (C : ℝ → ℝ) (q : ℝ) : ℝ := sInf (divisionCosts C q)

/-- Division costs are nonnegative when `C` is. -/
theorem divisionCosts_nonneg {C : ℝ → ℝ} (hC : ∀ q, 0 ≤ C q) {q s : ℝ}
    (hs : s ∈ divisionCosts C q) : 0 ≤ s := by
  obtain ⟨l, -, -, rfl⟩ := hs
  exact List.sum_nonneg (fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact hC y)

/-- **Claim** (Tirole, §1.2, p. 21). "If producing `q₁ + q₂` were to cost more than producing
`q₁` and `q₂` separately, a firm … could set up two independent divisions": the cost function of
a firm with divisions never exceeds `C` and is subadditive, so it exhibits no diseconomies of
scale of this kind. -/
theorem claim_1_2_f {C : ℝ → ℝ} (hC : ∀ q, 0 ≤ C q) :
    (∀ q, 0 < q → firmCost C q ≤ C q) ∧
      ∀ q₁ q₂, 0 < q₁ → 0 < q₂ → firmCost C (q₁ + q₂) ≤ firmCost C q₁ + firmCost C q₂ := by
  have hbdd : ∀ q, BddBelow (divisionCosts C q) :=
    fun q => ⟨0, fun s hs => divisionCosts_nonneg hC hs⟩
  have hmem : ∀ q, 0 < q → C q ∈ divisionCosts C q :=
    fun q hq => ⟨[q], by simpa using hq, by simp, by simp⟩
  have hne : ∀ q, 0 < q → (divisionCosts C q).Nonempty := fun q hq => ⟨_, hmem q hq⟩
  refine ⟨fun q hq => csInf_le (hbdd q) (hmem q hq), fun q₁ q₂ h₁ h₂ => ?_⟩
  have step : ∀ s₁ ∈ divisionCosts C q₁, ∀ s₂ ∈ divisionCosts C q₂,
      firmCost C (q₁ + q₂) ≤ s₁ + s₂ := by
    rintro s₁ ⟨l₁, hp₁, hs₁, rfl⟩ s₂ ⟨l₂, hp₂, hs₂, rfl⟩
    refine csInf_le (hbdd _) ⟨l₁ ++ l₂, ?_, by simp [hs₁, hs₂], by simp⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hp₁ x hx
    · exact hp₂ x hx
  have h1 : ∀ s₂ ∈ divisionCosts C q₂, firmCost C (q₁ + q₂) - s₂ ≤ firmCost C q₁ :=
    fun s₂ hs₂ => le_csInf (hne q₁ h₁) (fun s₁ hs₁ => by linarith [step s₁ hs₁ s₂ hs₂])
  have h2 : firmCost C (q₁ + q₂) - firmCost C q₁ ≤ firmCost C q₂ :=
    le_csInf (hne q₂ h₂) (fun s₂ hs₂ => by linarith [h1 s₂ hs₂])
  linarith

end TIO.TheoryOfTheFirm
