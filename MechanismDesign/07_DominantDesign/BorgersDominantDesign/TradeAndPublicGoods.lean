/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.BudgetBalance
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Budget balance in the trade and public goods models

Börgers, Section 7.5 (pp. 137, 139-140), and Problem (c) of Section 7.7 (p. 140).

* Bilateral trade: agent `0` is the seller, agent `1` the buyer, and alternative `true` is trade. No
  efficient rule has a budget balanced VCG mechanism if the type intervals overlap
  (`claim_7_5_trade`), nor any budget balanced dominant strategy mechanism
  (`claim_7_5_trade_any_mechanism`); `claim_7_5_trade_iff` is the exact condition.
* Individually rational VCG mechanisms never have a surplus in the bilateral trade model
  (`claim_7_5_trade_no_surplus`) and in the public goods model (`claim_7_5_public_no_surplus`).
* `problem_7_c`: no budget balanced dominant strategy mechanism gives a good to the one of two
  agents with the higher value, however ties are resolved.
-/

namespace Borgers.DominantDesign

/-! ## Bilateral trade -/

/-- The utilities in the bilateral trade model: the seller `0` keeps the good, which is worth his
type to him, unless there is trade; the buyer `1` gets it if there is trade. -/
def tradeUtility (i : Fin 2) (a : Bool) (x : ℝ) : ℝ :=
  if i = 0 then (if a = true then 0 else x) else (if a = true then x else 0)

variable {lo hi : Fin 2 → ℝ}

/-- The maximal welfare in the bilateral trade model is `max {θ_S, θ_B}` (Börgers, p. 139). -/
theorem trade_welfare {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q)
    (θ : (i : Fin 2) → Set.Icc (lo i) (hi i)) :
    ∑ i, tradeUtility i (q θ) (θ i) = max (θ 0 : ℝ) (θ 1) := by
  have h1 := hq θ true
  have h2 := hq θ false
  simp only [Fin.sum_univ_two, tradeUtility, ↓reduceIte, one_ne_zero, Bool.false_eq_true] at h1 h2 ⊢
  cases h : q θ <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; ring

theorem tradeUtility_convexOn (S : Set ℝ) (hS : Convex ℝ S) (i : Fin 2) (a : Bool) :
    ConvexOn ℝ S (tradeUtility i a) := by
  fin_cases i <;> cases a
  · exact convexOn_id hS
  · exact convexOn_const 0 hS
  · exact convexOn_const 0 hS
  · exact convexOn_id hS

theorem tradeUtility_continuous (i : Fin 2) (a : Bool) : Continuous (tradeUtility i a) := by
  fin_cases i <;> cases a
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id

/-- **Display (7.9)** (Börgers, p. 139): if two different numbers are possible types of both agents,
then `max {θ_S, θ_B}` is not the sum of a function of `θ_B` and a function of `θ_S`. -/
theorem equation_7_9 {θ θ' : ℝ} (h : θ < θ') (fB fS : ℝ → ℝ) :
    ¬ (max θ θ = fB θ + fS θ ∧ max θ θ' = fB θ + fS θ' ∧ max θ' θ = fB θ' + fS θ ∧
      max θ' θ' = fB θ' + fS θ') := by
  rintro ⟨h1, h2, h3, h4⟩
  rw [max_self] at h1 h4
  rw [max_eq_right h.le] at h2
  rw [max_eq_left h.le] at h3
  linarith

/-- The exact condition for budget balance in the bilateral trade model with type
intervals: an efficient rule has a budget balanced VCG mechanism if and only if the intervals have
at most one common point. -/
theorem claim_7_5_trade_iff
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q) :
    (∃ t, IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t ∧
      IsBudgetBalanced t) ↔ min (hi 0) (hi 1) ≤ max (lo 0) (lo 1) := by
  rw [proposition_7_10 (by simp) hq]
  simp only [trade_welfare hq, Fin.sum_univ_two]
  constructor
  · rintro ⟨f, hf⟩
    by_contra hlt
    rw [not_le] at hlt
    -- the two ends of the intersection of the intervals are types of both agents
    let x : (i : Fin 2) → Set.Icc (lo i) (hi i) := fun i => ⟨max (lo 0) (lo 1), by
      have := le_max_left (lo 0) (lo 1); have := le_max_right (lo 0) (lo 1)
      have := min_le_left (hi 0) (hi 1); have := min_le_right (hi 0) (hi 1)
      fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith⟩
    let y : (i : Fin 2) → Set.Icc (lo i) (hi i) := fun i => ⟨min (hi 0) (hi 1), by
      have := le_max_left (lo 0) (lo 1); have := le_max_right (lo 0) (lo 1)
      have := min_le_left (hi 0) (hi 1); have := min_le_right (hi 0) (hi 1)
      fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith⟩
    have e1 : others 0 (Function.update x 1 (y 1)) = others 0 y := by
      funext ⟨j, hj⟩
      have : j = 1 := by omega
      subst this; simp
    have e2 : others 1 (Function.update x 0 (y 0)) = others 1 y := by
      funext ⟨j, hj⟩
      have : j = 0 := by omega
      subst this; simp
    have h1 := hf x
    have h2 := hf (Function.update x 0 (y 0))
    have h3 := hf (Function.update x 1 (y 1))
    have h4 := hf y
    rw [others_update, e2] at h2
    rw [others_update, e1] at h3
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, zero_ne_one,
      Function.update_of_ne, x, y] at h1 h2 h3 h4
    rw [max_self] at h1 h4
    rw [max_eq_left hlt.le] at h2
    rw [max_eq_right hlt.le] at h3
    linarith
  · intro h
    -- one of the two types determines the welfare
    have hcase : (∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i), (θ 0 : ℝ) ≤ θ 1) ∨
        (∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i), (θ 1 : ℝ) ≤ θ 0) ∨
        (∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i), (θ 0 : ℝ) = lo 0) ∨
        ∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i), (θ 1 : ℝ) = lo 1 := by
      rcases min_le_iff.1 h with h | h <;> rcases le_max_iff.1 h with h | h
      · exact Or.inr (Or.inr (Or.inl fun θ => le_antisymm ((θ 0).2.2.trans h) (θ 0).2.1))
      · exact Or.inl fun θ => ((θ 0).2.2.trans h).trans (θ 1).2.1
      · exact Or.inr (Or.inl fun θ => ((θ 1).2.2.trans h).trans (θ 0).2.1)
      · exact Or.inr (Or.inr (Or.inr fun θ => le_antisymm ((θ 1).2.2.trans h) (θ 1).2.1))
    have mk : ∀ g₀ g₁ : ℝ → ℝ, (∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i),
        max (θ 0 : ℝ) (θ 1) = g₀ (θ 1) + g₁ (θ 0)) →
        ∃ f : (i : Fin 2) → Others (fun i => Set.Icc (lo i) (hi i)) i → ℝ,
          ∀ θ, max (θ 0 : ℝ) (θ 1) = f 0 (others 0 θ) + f 1 (others 1 θ) := by
      intro g₀ g₁ hg
      refine ⟨fun i η => if h : i = 0 then g₀ (η ⟨1, by simp [h]⟩)
        else g₁ (η ⟨0, fun e => h e.symm⟩), fun θ => ?_⟩
      simpa using hg θ
    rcases hcase with h | h | h | h
    · exact mk (fun x => x) (fun _ => 0) fun θ => by rw [max_eq_right (h θ), add_zero]
    · exact mk (fun _ => 0) (fun x => x) fun θ => by rw [max_eq_left (h θ), zero_add]
    · exact mk (fun x => max (lo 0) x) (fun _ => 0) fun θ => by rw [h θ, add_zero]
    · exact mk (fun _ => 0) (fun x => max x (lo 1)) fun θ => by rw [h θ, zero_add]

/-- If the intersection of two intervals has an interior point, it has two different points. -/
theorem trade_overlap (h : (interior (Set.Icc (lo 0) (hi 0) ∩ Set.Icc (lo 1) (hi 1))).Nonempty) :
    max (lo 0) (lo 1) < min (hi 0) (hi 1) := by
  rw [Set.Icc_inter_Icc, interior_Icc] at h
  exact Set.nonempty_Ioo.1 h

/-- **Text of Section 7.5** (Börgers, p. 139). In the bilateral trade model, let the intersection of
the two type intervals have a nonempty interior. Then no efficient rule has a budget balanced VCG
mechanism. -/
theorem claim_7_5_trade
    (h : (interior (Set.Icc (lo 0) (hi 0) ∩ Set.Icc (lo 1) (hi 1))).Nonempty)
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q) :
    ¬ ∃ t, IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t ∧
      IsBudgetBalanced t := by
  rw [claim_7_5_trade_iff hq, not_le]
  exact trade_overlap h

/-- **Text of Section 7.5** (Börgers, p. 140). In the bilateral trade model with overlapping type
intervals no budget balanced dominant strategy incentive-compatible mechanism has an efficient rule.
Individual rationality is not assumed, so this does not follow from Proposition 4.12. -/
theorem claim_7_5_trade_any_mechanism
    (h : (interior (Set.Icc (lo 0) (hi 0) ∩ Set.Icc (lo 1) (hi 1))).Nonempty)
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q) :
    ¬ ∃ t, IsDSIC (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t ∧
      IsBudgetBalanced t := by
  rintro ⟨t, hIC, hb⟩
  exact claim_7_5_trade h hq ⟨t, corollary_7_1 (fun _ => convex_Icc _ _)
    (fun i a => tradeUtility_convexOn _ (convex_Icc _ _) i a)
    (fun i a => (tradeUtility_continuous i a).continuousOn) hIC hq, hb⟩

/-- **Text before Proposition 7.9** (Börgers, p. 137). In the bilateral trade model a dominant
strategy mechanism is ex post individually rational, with no trade as the outside option, if and
only if the constraints hold for the highest type of the seller and for the lowest type of the
buyer. -/
theorem claim_7_5_trade_individually_rational (hlh : ∀ i, lo i ≤ hi i)
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    {t : Fin 2 → ((i : Fin 2) → Set.Icc (lo i) (hi i)) → ℝ}
    (hIC : IsDSIC (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t) :
    IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t (fun _ => false) ↔
      ∀ θ : (i : Fin 2) → Set.Icc (lo i) (hi i),
        (θ 0 = ⟨hi 0, hlh 0, le_rfl⟩ → hi 0 ≤ tradeUtility 0 (q θ) (hi 0) - t 0 θ) ∧
        (θ 1 = ⟨lo 1, le_rfl, hlh 1⟩ → 0 ≤ tradeUtility 1 (q θ) (lo 1) - t 1 θ) := by
  have hworst : ∀ b : Bool, b ≠ false → (fun a b : Bool => b ≤ a) b false :=
    fun b _ => Bool.false_le b
  have hs := proposition_7_9 hIC 0 (R := fun a b : Bool => b ≤ a) (low := ⟨hi 0, hlh 0, le_rfl⟩)
    (alow := false) (fun x hx => by
      have hlt : (x : ℝ) < hi 0 := lt_of_le_of_ne x.2.2 fun e => hx (Subtype.ext e)
      constructor
      · rintro (_ | _) (_ | _) ⟨h1, h2⟩ <;> simp_all [tradeUtility]
      · rintro (_ | _) (_ | _) ⟨h1, h2⟩
        · simp
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · simp) hworst
  have hb := proposition_7_9 hIC 1 (R := fun a b : Bool => b ≤ a) (low := ⟨lo 1, le_rfl, hlh 1⟩)
    (alow := false) (fun x hx => by
      have hlt : lo 1 < (x : ℝ) := lt_of_le_of_ne x.2.1 fun e => hx (Subtype.ext e.symm)
      constructor
      · rintro (_ | _) (_ | _) ⟨h1, h2⟩ <;> simp_all [tradeUtility]
      · rintro (_ | _) (_ | _) ⟨h1, h2⟩
        · simp
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · simp) hworst
  have hsplit : IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t
      (fun _ => false) ↔
      IsExPostIRFor (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t 0 false ∧
      IsExPostIRFor (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t 1 false :=
    Fin.forall_fin_two
  rw [hsplit, hs, hb]
  constructor
  · rintro ⟨h0, h1⟩ θ
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := h0 θ
      rw [← e, Function.update_eq_self] at this
      simpa [e, tradeUtility] using this
    · have := h1 θ
      rw [← e, Function.update_eq_self] at this
      simpa [e, tradeUtility] using this
  · intro h
    refine ⟨fun θ => ?_, fun θ => ?_⟩
    · simpa [tradeUtility] using (h (Function.update θ 0 ⟨hi 0, hlh 0, le_rfl⟩)).1 (by simp)
    · simpa [tradeUtility] using (h (Function.update θ 1 ⟨lo 1, le_rfl, hlh 1⟩)).2 (by simp)

/-- Individually rational VCG mechanisms exist in the bilateral trade model with nonnegative values:
take `τᵢ = 0`. So the hypotheses of `claim_7_5_trade_no_surplus` can be satisfied. -/
theorem trade_individually_rational_vcg (h0 : 0 ≤ lo 0)
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q) :
    ∃ t, IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t ∧
      IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t
        (fun _ => false) := by
  refine ⟨_, isVCG_of_efficient hq fun _ _ => 0, fun i θ => ?_⟩
  have h1 := sum_split_type
    (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a (x : ℝ)) θ i (q θ)
  rw [trade_welfare hq] at h1
  have h2 : tradeUtility i false (θ i) ≤ max (θ 0 : ℝ) (θ 1) := by
    fin_cases i
    · simp [tradeUtility]
    · simpa [tradeUtility] using Or.inl (h0.trans (θ 0).2.1)
  linarith

/-- **Text at the end of Section 7.5** (Börgers, p. 140), for bilateral trade: if trade is not
always efficient (the lowest type of the buyer is at most the highest type of the seller), then
every VCG mechanism that is ex post individually rational has zero or negative revenue at every type
vector. -/
theorem claim_7_5_trade_no_surplus (hlh : ∀ i, lo i ≤ hi i) (h : lo 1 ≤ hi 0)
    {q : ((i : Fin 2) → Set.Icc (lo i) (hi i)) → Bool}
    {t : Fin 2 → ((i : Fin 2) → Set.Icc (lo i) (hi i)) → ℝ}
    (hv : IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t)
    (hIR : IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) q t
      (fun _ => false)) (θ : (i : Fin 2) → Set.Icc (lo i) (hi i)) : ∑ i, t i θ ≤ 0 := by
  let x : (i : Fin 2) → Set.Icc (lo i) (hi i) :=
    Fin.cons ⟨hi 0, hlh 0, le_rfl⟩ (Fin.cons ⟨lo 1, le_rfl, hlh 1⟩ finZeroElim)
  have hx0 : (x 0 : ℝ) = hi 0 := rfl
  have hx1 : (x 1 : ℝ) = lo 1 := rfl
  have key := claim_7_5_individually_rational_deficit hv hIR θ x
  simp only [trade_welfare hv.1] at key
  have hu0 : tradeUtility 0 false (x 0) = hi 0 := by simp [tradeUtility, hx0]
  have hu1 : tradeUtility 1 false (x 1) = 0 := by simp [tradeUtility]
  rw [Fin.sum_univ_two (f := fun i => max ((Function.update θ i (x i) 0 : Set.Icc (lo 0) (hi 0)) :
ℝ) (Function.update θ i (x i) 1) - tradeUtility i false (x i)), hu0, hu1] at key
  simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, zero_ne_one,
    Function.update_of_ne, hx0, hx1, Fintype.card_fin, Nat.cast_ofNat] at key
  refine key.trans ?_
  have h0 := (θ 0).2.2
  have h1 := (θ 1).2.1
  rcases le_total (hi 0) (θ 1 : ℝ) with h2 | h2
  · rw [max_eq_right h2, max_eq_right (h0.trans h2)]
    have : max (θ 0 : ℝ) (lo 1) ≤ hi 0 := max_le h0 h
    linarith
  · rw [max_eq_left h2]
    have : max (θ 0 : ℝ) (lo 1) ≤ max (θ 0 : ℝ) (θ 1) := max_le_max le_rfl h1
    linarith

/-- The condition of `claim_7_5_trade_no_surplus` is needed. If every type of the buyer is higher
than every type of the seller, then the rule "always trade" is efficient, and the mechanism in which
the buyer pays his lowest type and the seller receives his highest type is an ex post individually
rational VCG mechanism with positive revenue. -/
theorem trade_surplus_if_always_efficient (h : hi 0 < lo 1) :
    ∃ t : Fin 2 → ((i : Fin 2) → Set.Icc (lo i) (hi i)) → ℝ,
      IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) (fun _ => true) t ∧
        IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => tradeUtility i a x) (fun _ => true) t
          (fun _ => false) ∧ ∀ θ, 0 < ∑ i, t i θ := by
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine ⟨fun i _ => if i = 0 then -hi 0 else lo 1, ⟨fun θ a => ?_, fun i => ?_⟩,
    fun i θ => ?_, fun θ => ?_⟩
  · have h0 := (θ 0).2.2
    have h1 := (θ 1).2.1
    cases a <;> simp [Fin.sum_univ_two, tradeUtility]
    linarith
  · fin_cases i
    · refine ⟨fun η => (η ⟨1, by simp⟩ : ℝ) - hi 0, fun θ => ?_⟩
      simp only [Fin.zero_eta, ↓reduceIte, e0, Finset.sum_singleton, tradeUtility, one_ne_zero,
        others_apply]
      ring
    · exact ⟨fun _ => lo 1, fun θ => by simp [e1, tradeUtility]⟩
  · have h0 := (θ 0).2.2
    have h1 := (θ 1).2.1
    fin_cases i
    · simpa [tradeUtility] using h0
    · simpa [tradeUtility] using h1
  · simp only [Fin.sum_univ_two, ↓reduceIte, one_ne_zero]
    linarith

/-! ## Public goods -/

/-- The utilities in the public goods model with cost `c` of the good, of which every one of the `N`
agents bears the same share (Börgers, p. 138, on costs). -/
noncomputable def publicUtility (N : ℕ) (c : ℝ) (_ : Fin N) (a : Bool) (x : ℝ) : ℝ :=
  if a = true then x - c / N else 0

/-- The maximal welfare in the public goods model. -/
theorem public_welfare {N : ℕ} (hN : 0 < N) {c : ℝ} {lo hi : Fin N → ℝ}
    {q : ((i : Fin N) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q)
    (θ : (i : Fin N) → Set.Icc (lo i) (hi i)) :
    ∑ i, publicUtility N c i (q θ) (θ i) = max 0 (∑ i, (θ i : ℝ) - c) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : ∑ i, publicUtility N c i true (θ i) = ∑ i, (θ i : ℝ) - c := by
    simp only [publicUtility, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN']
  have hf : ∑ i, publicUtility N c i false (θ i) = 0 := by simp [publicUtility]
  have h1 := hq θ true
  have h2 := hq θ false
  cases h : q θ
  · rw [h, hf, ht] at h1
    rw [hf, max_eq_left h1]
  · rw [h, hf, ht] at h2
    rw [ht, max_eq_right h2]

/-- Individually rational VCG mechanisms exist in the public goods model: take `τᵢ = 0`. So the
hypotheses of `claim_7_5_public_no_surplus` can be satisfied. -/
theorem public_individually_rational_vcg {N : ℕ} (hN : 0 < N) {c : ℝ} {lo hi : Fin N → ℝ}
    {q : ((i : Fin N) → Set.Icc (lo i) (hi i)) → Bool}
    (hq : IsEfficient (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q) :
    ∃ t, IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q t ∧
      IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q t
        (fun _ => false) := by
  refine ⟨_, isVCG_of_efficient hq fun _ _ => 0, fun i θ => ?_⟩
  have h1 := sum_split_type
    (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a (x : ℝ)) θ i (q θ)
  rw [public_welfare hN hq] at h1
  have h2 : publicUtility N c i false (θ i) ≤ max 0 (∑ i, (θ i : ℝ) - c) := by
    simp [publicUtility]
  linarith

/-- **Text at the end of Section 7.5** (Börgers, p. 140), for the public goods model with `N`
agents: if the good is not always worth its cost (the lowest valuations add up to at most `c`), then
every VCG mechanism that is ex post individually rational, with "no public good" as the outside
option, has zero or negative revenue net of the cost at every type vector. -/
theorem claim_7_5_public_no_surplus {N : ℕ} (hN : 0 < N) {c : ℝ} {lo hi : Fin N → ℝ}
    (hlh : ∀ i, lo i ≤ hi i) (hc : ∑ i, lo i ≤ c)
    {q : ((i : Fin N) → Set.Icc (lo i) (hi i)) → Bool}
    {t : Fin N → ((i : Fin N) → Set.Icc (lo i) (hi i)) → ℝ}
    (hv : IsVCG (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q t)
    (hIR : IsExPostIR (fun i a (x : Set.Icc (lo i) (hi i)) => publicUtility N c i a x) q t
      (fun _ => false)) (θ : (i : Fin N) → Set.Icc (lo i) (hi i)) : ∑ i, t i θ ≤ 0 := by
  let x : (i : Fin N) → Set.Icc (lo i) (hi i) := fun i => ⟨lo i, le_rfl, hlh i⟩
  have key := claim_7_5_individually_rational_deficit hv hIR θ x
  simp only [public_welfare hN hv.1] at key
  refine key.trans ?_
  set y : ℝ := ∑ i, (θ i : ℝ) - c with hy
  have hupd : ∀ i, ∑ j, ((Function.update θ i (x i) j : Set.Icc (lo j) (hi j)) : ℝ) - c =
      y - (θ i - lo i) := by
    intro i
    have h1 := sum_update_type (A := Unit) (fun j _ (z : Set.Icc (lo j) (hi j)) => (z : ℝ)) θ i
      (x i) ()
    have h2 := sum_split_type (A := Unit) (fun j _ (z : Set.Icc (lo j) (hi j)) => (z : ℝ)) θ i ()
    have h3 : ((x i : Set.Icc (lo i) (hi i)) : ℝ) = lo i := rfl
    linarith
  simp only [hupd, publicUtility, Bool.false_eq_true, ↓reduceIte, sub_zero, Fintype.card_fin]
  have hd : ∀ i, 0 ≤ (θ i : ℝ) - lo i := fun i => sub_nonneg.2 (θ i).2.1
  have hsum : y ≤ ∑ i, ((θ i : ℝ) - lo i) := by
    rw [Finset.sum_sub_distrib]
    linarith
  rw [sub_nonpos]
  rcases le_total y 0 with h0 | h0
  · rw [max_eq_left h0, mul_zero]
    exact (Finset.sum_eq_zero fun i _ => max_eq_left (by linarith [hd i])).le
  · rw [max_eq_right h0]
    by_cases hex : ∃ i, y ≤ (θ i : ℝ) - lo i
    · obtain ⟨i, hi⟩ := hex
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), max_eq_left (by linarith), zero_add]
      refine (Finset.sum_le_sum fun j _ => max_le h0 (sub_le_self y (hd j))).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred hN]
    · have : ∀ i, max 0 (y - ((θ i : ℝ) - lo i)) = y - (θ i - lo i) := fun i =>
        max_eq_right (sub_nonneg.2 (not_le.1 fun h => hex ⟨i, h⟩).le)
      simp only [this]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith

/-! ## Problem (c) -/

/-- **Problem (c)** (Börgers, p. 140). One good is to be allocated to one of two agents with values
in `[lo, hi]`. The answer is no: there is no budget balanced dominant strategy incentive-compatible
mechanism which gives the good to the agent with the higher value. The alternatives are the vectors
of the probabilities of getting the good; nothing is assumed about the allocation in case of a tie,
and individual rationality is not required. -/
theorem problem_7_c {lo hi : ℝ} (hlh : lo < hi) {q : (Fin 2 → Set.Icc lo hi) → Fin 2 → ℝ}
    (hq : ∀ θ i j, (θ j : ℝ) < θ i → q θ i = 1 ∧ q θ j = 0)
    {t : Fin 2 → (Fin 2 → Set.Icc lo hi) → ℝ}
    (hIC : IsDSIC (fun i (a : Fin 2 → ℝ) (x : Set.Icc lo hi) => a i * x) q t) :
    ¬ IsBudgetBalanced t := by
  intro hb
  have hd : 0 < hi - lo := sub_pos.2 hlh
  -- six types `z 0 < z 1 < … < z 5`
  let z : Fin 6 → Set.Icc lo hi := fun k => ⟨lo + (k : ℝ) / 5 * (hi - lo), by
    have h1 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h2 : (k : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.1 k.2
    constructor <;> nlinarith⟩
  have hz : ∀ k l, k < l → (z k : ℝ) < z l := by
    intro k l hkl
    have : (k : ℝ) < l := by exact_mod_cast hkl
    simp only [z]
    nlinarith
  let P : Fin 6 → Fin 6 → Fin 2 → Set.Icc lo hi := fun k l => ![z k, z l]
  have up0 : ∀ k l m, Function.update (P k l) 0 (z m) = P m l := by
    intro k l m; funext i; fin_cases i <;> simp [P]
  have up1 : ∀ k l m, Function.update (P k l) 1 (z m) = P k m := by
    intro k l m; funext i; fin_cases i <;> simp [P]
  have win0 : ∀ k l, l < k → q (P k l) 0 = 1 ∧ q (P k l) 1 = 0 :=
    fun k l h => hq (P k l) 0 1 (hz l k h)
  have win1 : ∀ k l, k < l → q (P k l) 1 = 1 ∧ q (P k l) 0 = 0 :=
    fun k l h => hq (P k l) 1 0 (hz k l h)
  have ic0 : ∀ k l m, q (P m l) 0 * z k - t 0 (P m l) ≤ q (P k l) 0 * z k - t 0 (P k l) := by
    intro k l m
    have := hIC (P k l) 0 (z m)
    rwa [up0] at this
  have ic1 : ∀ k l m, q (P k m) 1 * z l - t 1 (P k m) ≤ q (P k l) 1 * z l - t 1 (P k l) := by
    intro k l m
    have := hIC (P k l) 1 (z m)
    rwa [up1] at this
  have a1 := ic0 2 1 0
  have a2 := ic0 4 1 2
  have a3 := ic0 0 5 4
  have a4 := ic1 0 5 1
  have a5 := ic1 4 3 5
  have a6 := ic1 4 1 3
  rw [(win1 0 1 (by decide)).2, (win0 2 1 (by decide)).1] at a1
  rw [(win0 4 1 (by decide)).1, (win0 2 1 (by decide)).1] at a2
  rw [(win1 0 5 (by decide)).2, (win1 4 5 (by decide)).2] at a3
  rw [(win1 0 5 (by decide)).1, (win1 0 1 (by decide)).1] at a4
  rw [(win0 4 3 (by decide)).2, (win1 4 5 (by decide)).1] at a5
  rw [(win0 4 3 (by decide)).2, (win0 4 1 (by decide)).2] at a6
  have b1 := hb (P 0 1)
  have b2 := hb (P 4 1)
  have b3 := hb (P 0 5)
  have b4 := hb (P 4 5)
  rw [Fin.sum_univ_two] at b1 b2 b3 b4
  linarith [hz 2 3 (by decide)]

/-- **Problem (c)** for deterministic allocations, where the alternative is the agent who gets the
good. -/
theorem problem_7_c_deterministic {lo hi : ℝ} (hlh : lo < hi)
    {q : (Fin 2 → Set.Icc lo hi) → Fin 2} (hq : ∀ θ i j, (θ j : ℝ) < θ i → q θ = i) :
    ¬ ∃ t, IsDSIC (fun i a (x : Set.Icc lo hi) => goodUtility i a x) q t ∧
      IsBudgetBalanced t := by
  rintro ⟨t, hIC, hb⟩
  refine problem_7_c hlh (q := fun θ i => if q θ = i then 1 else 0) (t := t) (fun θ i j h => ?_)
    (fun θ i x => ?_) hb
  · have hij : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ h
    simp [hq θ i j h, hij]
  · simpa [goodUtility] using hIC θ i x

/-- The hypotheses of Problem (c) without budget balance can be satisfied: the second price auction
with values in `[0, 1]`. -/
theorem problem_7_c_instance :
    ∃ (q : (Fin 2 → Set.Icc (0 : ℝ) 1) → Fin 2) (t : Fin 2 → (Fin 2 → Set.Icc (0 : ℝ) 1) → ℝ),
      (∀ θ i j, (θ j : ℝ) < θ i → q θ = i) ∧
        IsDSIC (fun i a (x : Set.Icc (0 : ℝ) 1) => goodUtility i a x) q t := by
  classical
  have hmax : ∀ θ : Fin 2 → Set.Icc (0 : ℝ) 1, ∃ i, ∀ j, (θ j : ℝ) ≤ θ i :=
    fun θ => Finite.exists_max fun i => (θ i : ℝ)
  choose q hq using hmax
  refine ⟨q, _, fun θ i j h => ?_, proposition_7_4 (isVCG_of_efficient (fun θ a => ?_)
    fun _ _ => 0)⟩
  · have h1 := hq θ i
    by_contra hne
    have : q θ = j := by
      have hij : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ h
      omega
    rw [this] at h1
    linarith
  · rw [sum_goodUtility (fun i => (θ i : ℝ)), sum_goodUtility (fun i => (θ i : ℝ))]
    exact hq θ a

end Borgers.DominantDesign
