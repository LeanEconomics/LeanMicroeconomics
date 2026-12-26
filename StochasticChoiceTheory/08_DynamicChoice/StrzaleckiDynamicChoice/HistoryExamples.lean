/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRandomUtility.Regularity
import StrzaleckiDynamicChoice.SmallPeriods
import StrzaleckiDynamicChoice.StateDependence

/-!
# Examples of spurious and structural state dependence

Strzalecki, *Stochastic Choice Theory*, Sections 7.4 and 7.5 (pp. 106-110).

* Example 7.15, cognitive dissonance: conditioning on an earlier choice raises the probability of
  `z ≻ y` from `1/2` to `2/3`.
* Example 7.16, experience goods: the optimal strategies are to stay with a match and to leave a
  mismatch, and they give (7.2). The book assumes that a match has probability `α > 1/2`; the
  optimal strategies are the same for all `0 < α < 1`, and the inequality in (7.2) needs only
  `α > 1/3`.
* Example 7.18, two supermarkets: self-selection into menus looks like a violation of Regularity.
* The numbers of the left panel of Figure 7.5 (Example 7.20) and what they say about the choices
  that are not observed.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

/-! ### Example 7.15 -/

/-- **Example 7.15** (Strzalecki, p. 106; Chen 2008). Three items `x = 0`, `y = 1`, `z = 2`, with
all six rankings equally likely and the same in both periods. The control group chooses `z` over `y`
with probability `1/2`; those who chose `x` over `y` before choose `z` over `y` with probability
`2/3`. -/
theorem example_7_15 : ∃ d : DynamicSCF (Fin 3) (Fin 3), HasDRU d.joint ∧
    (d.joint.snd ⟨{0}, Finset.singleton_nonempty 0⟩).P {1, 2} 2 = 1 / 2 ∧
      d.first.P {0, 1} 0 = 1 / 2 ∧ (d.second {0, 1} 0).P {1, 2} 2 = 2 / 3 := by
  obtain ⟨ρ, hρ, h⟩ := exists_finite_dru (ι := Equiv.Perm (Fin 3)) (w := fun _ => 1 / 6)
    (fun _ => by norm_num) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm]
      norm_num [Nat.factorial]) (fun s x => (s x).1) (fun s x => (s x).1)
    (fun s x y hxy => s.injective (Fin.ext hxy)) (fun s x y hxy => s.injective (Fin.ext hxy))
  obtain ⟨d, rfl⟩ := hρ.exists_dynamic
  have hc : ∀ (A₁ A₂ : Finset (Fin 3)) (x₁ x₂ : Fin 3) (n : ℕ), x₁ ∈ A₁ → x₂ ∈ A₂ →
      (Finset.univ.filter fun s : Equiv.Perm (Fin 3) => (∀ y ∈ A₁, (s y).1 ≤ (s x₁).1) ∧
        ∀ y ∈ A₂, (s y).1 ≤ (s x₂).1).card = n → d.joint.P A₁ A₂ x₁ x₂ = n * (1 / 6) := by
    intro A₁ A₂ x₁ x₂ n h₁ h₂ hn
    rw [h A₁ A₂ x₁ h₁ x₂ h₂, Finset.sum_const, nsmul_eq_mul, ← hn]
    congr
  have f0 : d.first.P {0, 1} 0 = 1 / 2 := by
    rw [d.first_eq_pair _ _ (a := 1) (b := 2) (by decide),
      hc {0, 1} {1, 2} 0 1 1 (by decide) (by decide) (by decide +kernel),
      hc {0, 1} {1, 2} 0 2 2 (by decide) (by decide) (by decide +kernel)]
    norm_num
  refine ⟨d, hρ, ?_, f0, ?_⟩
  · rw [JointSCF.snd_apply]
    refine (Finset.sum_singleton _ _).trans ?_
    rw [hc {0} {1, 2} 0 2 3 (by decide) (by decide) (by decide +kernel)]
    norm_num
  · rw [d.second_eq_div (by rw [f0]; norm_num), f0,
      hc {0, 1} {1, 2} 0 2 2 (by decide) (by decide) (by decide +kernel)]
    norm_num

/-! ### Example 7.16 -/

/-- The probability that exactly the products `x` with `t x = true` are a match, if the matches are
independent with probability `α`. -/
noncomputable def matchWeight (α : ℝ) (t : Fin 3 → Bool) : ℝ :=
  ∏ x, if t x then α else 1 - α

/-- The expected number of matches in two periods of the strategy that starts with product `a` and
continues with product `s true` after a match and with `s false` after a mismatch. -/
noncomputable def strategyValue (α : ℝ) (a : Fin 3) (s : Bool → Fin 3) : ℝ :=
  ∑ t, matchWeight α t * ((if t a then 1 else 0) + if t (s (t a)) then 1 else 0)

/-- Sums over the eight match profiles. -/
theorem sum_profiles (F : (Fin 3 → Bool) → ℝ) : ∑ t, F t =
    F ![true, true, true] + F ![true, true, false] + F ![true, false, true] +
      F ![true, false, false] + F ![false, true, true] + F ![false, true, false] +
        F ![false, false, true] + F ![false, false, false] := by
  rw [Finset.sum_eq_multiset_sum, show (Finset.univ : Finset (Fin 3 → Bool)).val =
    {![true, true, true], ![true, true, false], ![true, false, true], ![true, false, false],
      ![false, true, true], ![false, true, false], ![false, false, true],
        ![false, false, false]} by decide +kernel]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, add_assoc]

/-- The value of a strategy: `α` in the first period; after a match `1` for the same product and `α`
for a new one; after a mismatch `0` for the same product and `α` for a new one. -/
theorem strategyValue_eq (α : ℝ) (a : Fin 3) (s : Bool → Fin 3) : strategyValue α a s =
    α + α * (if s true = a then 1 else α) + (1 - α) * (if s false = a then 0 else α) := by
  obtain ⟨b, hb⟩ : ∃ b, s true = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, s false = c := ⟨_, rfl⟩
  have hs : s = fun i => if i then b else c := by
    funext i
    cases i <;> simp [hb, hc]
  subst hs
  rw [strategyValue, sum_profiles]
  simp only [matchWeight, Fin.prod_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> ring

/-- **Example 7.16, the optimal strategy** (Strzalecki, pp. 106-107): for `0 < α < 1` the largest
value is `2 α + (1 - α) α`, and it is attained exactly by the strategies that keep a match and
replace a mismatch, whatever the first product is. -/
theorem example_7_16_optimal {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (a : Fin 3) (s : Bool → Fin 3) :
    strategyValue α a s ≤ 2 * α + (1 - α) * α ∧
      (strategyValue α a s = 2 * α + (1 - α) * α ↔ s true = a ∧ s false ≠ a) := by
  have h2 : 0 < α * (1 - α) := mul_pos h0 (by linarith)
  rw [strategyValue_eq]
  by_cases ht : s true = a <;> by_cases hf : s false = a
  · rw [ite_eq_left ht, ite_eq_left hf]
    exact ⟨by nlinarith, fun h => by nlinarith, fun h => absurd hf h.2⟩
  · rw [ite_eq_left ht, ite_eq_right hf]
    exact ⟨by nlinarith, fun _ => ⟨ht, hf⟩, fun _ => by ring⟩
  · rw [ite_eq_right ht, ite_eq_left hf]
    exact ⟨by nlinarith, fun h => by nlinarith, fun h => absurd h.1 ht⟩
  · rw [ite_eq_right ht, ite_eq_right hf]
    exact ⟨by nlinarith, fun h => by nlinarith, fun h => absurd h.1 ht⟩

/-- **Example 7.16, the choices** (Strzalecki, p. 107, (7.2)). The first product is random (each has
probability `1/3`), a match is kept and a mismatch is replaced by each of the other products with
probability `1/2`. An agent is described by the first product `i.1`, the outcome of a coin `i.2.1`,
and whether the first product is a match `i.2.2`; the first choice is independent of the rest. The
choices have a state-dependent representation and `ρ₂(x | x) = α`, `ρ₂(x | y) = (1 - α) / 2` for
`y ≠ x`; the first number is larger for `α > 1/3`, in particular for `α > 1/2`. -/
theorem example_7_16 {α : ℝ} (h0 : 1 / 3 < α) (h1 : α ≤ 1) :
    ∃ d : DynamicSCF (Fin 3) (Fin 3), HasSDRU d.joint ∧ (∀ x, d.first.P Finset.univ x = 1 / 3) ∧
      (∀ x, (d.second Finset.univ x).P Finset.univ x = α) ∧
      (∀ x y, x ≠ y → (d.second Finset.univ y).P Finset.univ x = (1 - α) / 2) ∧
      (1 - α) / 2 < α := by
  let w : Fin 3 × Bool × Bool → ℝ := fun i => 1 / 6 * if i.2.2 then α else 1 - α
  let u₁ : Fin 3 × Bool × Bool → Fin 3 → ℕ := fun i x => (x - i.1 + 2 : Fin 3).1
  let u₂ : Fin 3 × Bool × Bool → Fin 3 → Fin 3 → ℕ := fun i a x =>
    if x = a then (if i.2.2 then 3 else 0) else if (x = a + 1 ↔ i.2.1 = true) then 2 else 1
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    refine mul_nonneg (by norm_num) ?_
    split_ifs <;> linarith
  have hw1 : ∑ i, w i = 1 := by
    simp only [w, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, ite_true]
    norm_num
    ring
  obtain ⟨ρ, hρ, h⟩ := exists_finite_sdru hw0 hw1 u₁ u₂ (by decide) (by decide +kernel)
  have hxx : ∀ x, ρ.P Finset.univ Finset.univ x x = α / 3 := by
    intro x
    rw [h _ _ x (Finset.mem_univ x) x (Finset.mem_univ x)]
    refine (Finset.sum_congr (s₂ := {(x, true, true), (x, false, true)})
      (by revert x; decide +kernel) fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by simp)]
    simp only [w, ite_true]
    ring
  have hxy : ∀ x y, x ≠ y → ρ.P Finset.univ Finset.univ y x = (1 - α) / 6 := by
    intro x y hne
    rw [h _ _ y (Finset.mem_univ y) x (Finset.mem_univ x)]
    refine (Finset.sum_congr (s₂ := {(y, decide (x = y + 1), false)})
      (by revert x y; decide +kernel) fun _ _ => rfl).trans ?_
    rw [Finset.sum_singleton]
    simp only [w, Bool.false_eq_true, ite_false]
    ring
  obtain ⟨d, rfl⟩ := (claim_7_1_dynamic_scf ρ).2 hρ.firstMarginality
  have hf : ∀ x, d.first.P Finset.univ x = 1 / 3 := by
    intro x
    rw [← d.sum_joint Finset.univ ⟨Finset.univ, Finset.univ_nonempty⟩ x,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hxx,
      Finset.sum_congr rfl fun y hy => hxy y x (Finset.ne_of_mem_erase hy), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  refine ⟨d, hρ, hf, fun x => ?_, fun x y hne => ?_, by linarith⟩
  · rw [d.second_eq_div (by rw [hf]; norm_num), hf, hxx]
    ring
  · rw [d.second_eq_div (by rw [hf]; norm_num), hf, hxy x y hne]
    ring

/-! ### Example 7.18 -/

/-- **Example 7.18** (Strzalecki, pp. 108-109, Figure 7.4). Every customer has a utility over
premium `0`, medium `1` and cheap `2` products that does not change, and chooses between a
conventional supermarket `0`, which sells medium and cheap products, and a premium supermarket `1`,
which sells all three. The choices are those of the figure: in the conventional supermarket `20` and
`80` percent, in the premium supermarket `60`, `25` and `15` percent; so medium products are chosen
less often from the smaller menu. The coding of the data as one stochastic choice function violates
Regularity and has no random utility representation, although the population has a dynamic one; the
customers of each of the two supermarkets satisfy Regularity. -/
theorem example_7_18 : ∃ d : DynamicSCF (Fin 2) (Fin 3), HasDRU d.joint ∧
    (d.second {0, 1} 0).P {1, 2} 1 = 20 / 100 ∧ (d.second {0, 1} 0).P {1, 2} 2 = 80 / 100 ∧
    (d.second {0, 1} 1).P Finset.univ 0 = 60 / 100 ∧
    (d.second {0, 1} 1).P Finset.univ 1 = 25 / 100 ∧
    (d.second {0, 1} 1).P Finset.univ 2 = 15 / 100 ∧
    (∀ x, Regularity (d.second {0, 1} x)) ∧
    ∀ ρ : SCF (Fin 3), ρ.P {1, 2} 1 = (d.second {0, 1} 0).P {1, 2} 1 →
      ρ.P Finset.univ 1 = (d.second {0, 1} 1).P Finset.univ 1 → ¬ Regularity ρ ∧ ¬ HasRU ρ := by
  let w : Fin 5 → ℝ := ![1 / 10, 4 / 10, 3 / 10, 1 / 8, 3 / 40]
  have hw0 : ∀ i, 0 ≤ w i := fun i => by fin_cases i <;> norm_num [w]
  have hw1 : ∑ i, w i = 1 := by norm_num [w, Fin.sum_univ_five]
  obtain ⟨ρ, hρ, h⟩ := exists_finite_dru hw0 hw1
    (![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![0, 1]] : Fin 5 → Fin 2 → ℕ)
    (![![0, 2, 1], ![0, 1, 2], ![2, 1, 0], ![1, 2, 0], ![0, 1, 2]] : Fin 5 → Fin 3 → ℕ)
    (by decide) (by decide)
  obtain ⟨d, rfl⟩ := hρ.exists_dynamic
  have a1 : d.joint.P {0, 1} {1, 2} 0 1 = 1 / 10 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact (Finset.sum_congr (s₂ := {0}) (by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  have a2 : d.joint.P {0, 1} {1, 2} 0 2 = 4 / 10 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact (Finset.sum_congr (s₂ := {1}) (by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  have b0 : d.joint.P {0, 1} Finset.univ 1 0 = 3 / 10 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact (Finset.sum_congr (s₂ := {2}) (by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  have b1 : d.joint.P {0, 1} Finset.univ 1 1 = 1 / 8 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact (Finset.sum_congr (s₂ := {3}) (by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  have b2 : d.joint.P {0, 1} Finset.univ 1 2 = 3 / 40 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact (Finset.sum_congr (s₂ := {4}) (by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  have f0 : d.first.P {0, 1} 0 = 1 / 2 := by
    rw [d.first_eq_pair _ _ (a := 1) (b := 2) (by decide), a1, a2]
    norm_num
  have f1 : d.first.P {0, 1} 1 = 1 / 2 := by
    have h1 := d.first.sum_eq_one {0, 1} (Finset.insert_nonempty _ _)
    rw [Finset.sum_pair (by decide), f0] at h1
    linarith
  have c1 : (d.second {0, 1} 0).P {1, 2} 1 = 20 / 100 := by
    rw [d.second_eq_div (by rw [f0]; norm_num), f0, a1]
    norm_num
  have c2 : (d.second {0, 1} 1).P Finset.univ 1 = 25 / 100 := by
    rw [d.second_eq_div (by rw [f1]; norm_num), f1, b1]
    norm_num
  refine ⟨d, hρ, c1, ?_, ?_, c2, ?_, fun x => ?_, fun ρ h1 h2 => ?_⟩
  · rw [d.second_eq_div (by rw [f0]; norm_num), f0, a2]
    norm_num
  · rw [d.second_eq_div (by rw [f1]; norm_num), f1, b0]
    norm_num
  · rw [d.second_eq_div (by rw [f1]; norm_num), f1, b2]
    norm_num
  · have h3 := (regularAfter_iff d).1
      ((proposition_7_7_regular (by simp) (by simp) d.joint).1 hρ).2.2.2 {0, 1} x
    fin_cases x
    · exact h3 (f0.symm ▸ by norm_num)
    · exact h3 (f1.symm ▸ by norm_num)
  · have h3 : ρ.P {1, 2} 1 < ρ.P Finset.univ 1 := by
      rw [h1, h2, c1, c2]
      norm_num
    exact claim_2_2_refutation (Finset.subset_univ _) (by decide) h3

/-! ### Example 7.20: limited observability -/

/-- **Limited observability** (Strzalecki, pp. 110-111, Example 7.20, left panel of Figure 7.5).
Schools `1` and `2` are `0` and `1`; home, high quality and basic care are `0`, `1`, `2`. The figure
says that of those who choose school 1 (with the menu of all three) `10`, `30` and `60` percent
choose home, high quality and basic, and of those who choose school 2 `80` and `20` percent choose
home and high quality. Then the share `q` of the parents at school 1 who would choose home without
the basic option is between `10` and `70` percent, and all these numbers are possible. -/
theorem example_7_20_limited (q : ℝ) :
    (∃ d : DynamicSCF (Fin 2) (Fin 3), HasDRU d.joint ∧ 0 < d.first.P {0, 1} 0 ∧
      0 < d.first.P {0, 1} 1 ∧ (d.second {0, 1} 0).P Finset.univ 0 = 10 / 100 ∧
      (d.second {0, 1} 0).P Finset.univ 1 = 30 / 100 ∧
      (d.second {0, 1} 0).P Finset.univ 2 = 60 / 100 ∧
      (d.second {0, 1} 1).P {0, 1} 0 = 80 / 100 ∧ (d.second {0, 1} 1).P {0, 1} 1 = 20 / 100 ∧
      (d.second {0, 1} 0).P {0, 1} 0 = q) ↔ 10 / 100 ≤ q ∧ q ≤ 70 / 100 := by
  constructor
  · rintro ⟨d, hρ, hpos, -, h0, h1, -, -, -, hq⟩
    have hr := (regularAfter_iff d).1
      ((proposition_7_7_regular (by simp) (by simp) d.joint).1 hρ).2.2.2 {0, 1} 0 hpos
    have e0 := hr {0, 1} Finset.univ (Finset.subset_univ _) 0 (by decide)
    have e1 := hr {0, 1} Finset.univ (Finset.subset_univ _) 1 (by decide)
    have hs := (d.second {0, 1} 0).sum_eq_one {0, 1} (Finset.insert_nonempty _ _)
    rw [Finset.sum_pair (by decide)] at hs
    constructor <;> linarith
  · rintro ⟨hq0, hq1⟩
    let w : Fin 6 → ℝ :=
      ![1 / 20, 3 / 20, (q - 1 / 10) / 2, (7 / 10 - q) / 2, 4 / 10, 1 / 10]
    have hw0 : ∀ i, 0 ≤ w i := fun i => by
      fin_cases i <;> simp [w] <;> linarith
    have hw1 : ∑ i, w i = 1 := by
      simp only [w, Fin.sum_univ_six, Matrix.cons_val]
      ring
    obtain ⟨ρ, hρ, h⟩ := exists_finite_dru hw0 hw1
      (![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ)
      (![![2, 1, 0], ![1, 2, 0], ![1, 0, 2], ![0, 1, 2], ![2, 1, 0], ![1, 2, 0]] :
        Fin 6 → Fin 3 → ℕ) (by decide) (by decide)
    obtain ⟨d, rfl⟩ := hρ.exists_dynamic
    have a0 : d.joint.P {0, 1} Finset.univ 0 0 = 1 / 20 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {0}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_singleton _ _)
    have a1 : d.joint.P {0, 1} Finset.univ 0 1 = 3 / 20 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {1}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_singleton _ _)
    have a2 : d.joint.P {0, 1} Finset.univ 0 2 = (q - 1 / 10) / 2 + (7 / 10 - q) / 2 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {2, 3}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_pair (by decide))
    have b0 : d.joint.P {0, 1} {0, 1} 1 0 = 4 / 10 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {4}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_singleton _ _)
    have b1 : d.joint.P {0, 1} {0, 1} 1 1 = 1 / 10 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {5}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_singleton _ _)
    have c0 : d.joint.P {0, 1} {0, 1} 0 0 = 1 / 20 + (q - 1 / 10) / 2 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {0, 2}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_pair (by decide))
    have f1 : d.first.P {0, 1} 1 = 1 / 2 := by
      rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), b0, b1]
      norm_num
    have f0 : d.first.P {0, 1} 0 = 1 / 2 := by
      have h1 := d.first.sum_eq_one {0, 1} (Finset.insert_nonempty _ _)
      rw [Finset.sum_pair (by decide), f1] at h1
      linarith
    have n0 : d.first.P {0, 1} 0 ≠ 0 := by rw [f0]; norm_num
    have n1 : d.first.P {0, 1} 1 ≠ 0 := by rw [f1]; norm_num
    refine ⟨d, hρ, by rw [f0]; norm_num, by rw [f1]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [d.second_eq_div n0, f0, a0]; norm_num
    · rw [d.second_eq_div n0, f0, a1]; norm_num
    · rw [d.second_eq_div n0, f0, a2]; ring
    · rw [d.second_eq_div n1, f1, b0]; norm_num
    · rw [d.second_eq_div n1, f1, b1]; norm_num
    · rw [d.second_eq_div n0, f0, c0]; ring

end Strzalecki.DynamicChoice
