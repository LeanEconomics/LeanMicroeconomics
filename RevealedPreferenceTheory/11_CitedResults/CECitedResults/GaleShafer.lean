/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CECitedResults.ShaferCycle
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Gale (1960) and Shafer (1977): demand functions without short cycles that are not rational

Chambers and Echenique, *Revealed Preference Theory*, §3.4, p. 55. The book cites

* Gale (1960) for a continuous, almost everywhere differentiable demand function that satisfies
  WARP but not GARP: `claim_3_4_gale`, with the explicit function `galeDemand`;
* Shafer (1977) for demand functions of three goods, one for every `n`, that have no cycles of
  length `n` but are not rationalizable: `claim_3_4_shafer`;
* the "natural conjecture" that for `n` goods the absence of cycles of length `n` is sufficient:
  false for every number of goods from three on, also for demand functions
  (`claim_3_4_natural_conjecture_false`); for two goods it is true
  (`claim_3_4_conjecture_two_goods`).

The functions of Gale and Shafer are not given in the book. Those used here are different ones, and
are infinitely often differentiable at all strictly positive prices and incomes.
-/

namespace CE.CitedResults

open CE.Foundations CE.RationalDemand CE.DemandProduction Relation

variable {ι : Type*} [Fintype ι]

/-- The absence of cycles of length two of distinct bundles gives WARP. -/
theorem shafer_warp_of_no_cycle {x : (ι → ℝ) → ℝ → ι → ℝ} (h : IsIncomeDemand x)
    (hc : ∀ y, ¬ IsCycle (incomeDemandData x h).Revealed (incomeDemandData x h).StrongStrict 2 y) :
    (incomeDemandData x h).WARP := by
  intro k l hkl hlk
  have hne : (incomeDemandData x h).x l ≠ (incomeDemandData x h).x k := by
    intro he
    rw [he] at hlk
    exact lt_irrefl _ hlk
  refine hc (fun n => if n = 0 then (incomeDemandData x h).x k else (incomeDemandData x h).x l)
    ⟨by lia, fun i hi => ?_, ⟨l, rfl, hlk.le⟩, hne⟩
  obtain rfl : i = 0 := by lia
  exact ⟨k, rfl, hkl⟩

/-- Without the twist, that is for Cobb-Douglas demand with equal shares, there are no cycles of any
length, and the demand function is rational: an instance of the definitions and of the hypothesis
of `claim_3_4_conjecture_two_goods`. -/
theorem shaferDemand_zero_rational [DecidableEq ι] (a b c : ι) :
    ∃ h : IsIncomeDemand (shaferDemand 0 a b c),
      (∀ L y, ¬ IsCycle (incomeDemandData _ h).Revealed (incomeDemandData _ h).StrongStrict L y) ∧
      IncomeRational (shaferDemand 0 a b c) := by
  have : Nonempty ι := ⟨a⟩
  have h := shaferDemand_isIncomeDemand le_rfl zero_le_one a b c
  have hc : ∀ L y, ¬ IsCycle (incomeDemandData _ h).Revealed
      (incomeDemandData _ h).StrongStrict L y :=
    fun L => shaferDemand_no_cycle le_rfl zero_le_one (by simp)
  exact ⟨h, hc, (incomeRational_iff_sarp h).2
    (claim_1_3_acyclic_iff_no_cycle.2 fun ⟨L, y, hy⟩ => hc L y hy)⟩

/-- **Shafer (1977)** (Chambers-Echenique, p. 55), for any finite number of goods from three on.
For every `n` there is a demand function of all strictly positive prices and incomes (nonnegative,
with the budget identity, homogeneous of degree zero, continuous, even infinitely often
differentiable) such that the revealed preference pair of all its demands has no cycle of length at
most `n`, where the links are weak comparisons and the two bundles of the closing link are
distinct; in particular none with a strict closing link. Yet the demands violate GARP, by a cycle
longer than `n`, so that no locally nonsatiated preference generates the function. -/
theorem claim_3_4_shafer_goods (hι : 3 ≤ Fintype.card ι) (n : ℕ) :
    ∃ (x : (ι → ℝ) → ℝ → ι → ℝ) (h : IsIncomeDemand x),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun a : (ι → ℝ) × ℝ => x a.1 a.2) (positivePriceIncome ι) ∧
      (∀ L ≤ n, ∀ y,
        ¬ IsCycle (incomeDemandData x h).Revealed (incomeDemandData x h).StrongStrict L y) ∧
      (∀ L ≤ n, ∀ y,
        ¬ IsCycle (incomeDemandData x h).Revealed (incomeDemandData x h).StrictlyRevealed L y) ∧
      (∃ L > n, ∃ y,
        IsCycle (incomeDemandData x h).Revealed (incomeDemandData x h).StrictlyRevealed L y) ∧
      ¬ (incomeDemandData x h).GARP ∧ ¬ IncomeRational x := by
  classical
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hι)
  have hne : Nonempty ι := ⟨f 0⟩
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Fintype.card ι * (n + 1) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (64 * M) := ⟨_, rfl⟩
  have h0 : 0 < ε := hε ▸ by positivity
  have h2 : 32 * ε * M = 1 / 2 := by
    rw [hε]
    field_simp
    norm_num
  have h1 : ε ≤ 1 := by nlinarith
  have hd := shaferDemand_isIncomeDemand h0.le h1 (f 0) (f 1) (f 2)
  have hs : ∀ L ≤ n, ∀ y, ¬ IsCycle (incomeDemandData _ hd).Revealed
      (incomeDemandData _ hd).StrongStrict L y := by
    intro L hL
    refine shaferDemand_no_cycle h0.le h1 ?_
    have h3 : (L : ℝ) ≤ n := by exact_mod_cast hL
    have h4 : 32 * ε * (Fintype.card ι * L) ≤ 32 * ε * M := by
      rw [hM]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hN.le)
        (by positivity)
    linarith
  have hs' : ∀ L ≤ n, ∀ y, ¬ IsCycle (incomeDemandData _ hd).Revealed
      (incomeDemandData _ hd).StrictlyRevealed L y := by
    rintro L hL y ⟨h3, h4, k, hk, hlt⟩
    refine hs L hL y ⟨h3, h4, ⟨k, hk, hlt.le⟩, fun he => ?_⟩
    rw [← hk, he] at hlt
    exact lt_irrefl _ hlt
  have hG : ¬ (incomeDemandData _ hd).GARP :=
    shaferDemand_not_garp h0 h1 (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide))
  refine ⟨_, hd, shaferDemand_contDiffOn ε _ _ _, hs, hs', ?_, hG,
    not_incomeRational_of_not_garp hd hG⟩
  have h3 : ∃ L y, IsCycle (incomeDemandData _ hd).Revealed
      (incomeDemandData _ hd).StrictlyRevealed L y := by
    by_contra h4
    exact hG (claim_1_3_acyclic_iff_no_cycle.2 h4)
  obtain ⟨L, y, hy⟩ := h3
  exact ⟨L, not_le.1 fun hL => hs' L hL y hy, y, hy⟩

/-- **Shafer (1977)** (Chambers-Echenique, p. 55): for three goods and every `n` there is a
continuous (even smooth) demand function without cycles of length at most `n` that is not
rational. -/
theorem claim_3_4_shafer (n : ℕ) :
    ∃ (x : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (h : IsIncomeDemand x),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun a : (Fin 3 → ℝ) × ℝ => x a.1 a.2)
        (positivePriceIncome (Fin 3)) ∧
      (∀ L ≤ n, ∀ y,
        ¬ IsCycle (incomeDemandData x h).Revealed (incomeDemandData x h).StrongStrict L y) ∧
      (∀ L ≤ n, ∀ y,
        ¬ IsCycle (incomeDemandData x h).Revealed (incomeDemandData x h).StrictlyRevealed L y) ∧
      (∃ L > n, ∃ y,
        IsCycle (incomeDemandData x h).Revealed (incomeDemandData x h).StrictlyRevealed L y) ∧
      ¬ (incomeDemandData x h).GARP ∧ ¬ IncomeRational x :=
  claim_3_4_shafer_goods (by simp) n

/-- **The natural conjecture of p. 55 is false for demand functions**, for every number of goods
from three on: the absence of cycles of length at most the number of goods does not imply that the
demand function is rational. -/
theorem claim_3_4_natural_conjecture_false (hι : 3 ≤ Fintype.card ι) :
    ¬ ∀ (x : (ι → ℝ) → ℝ → ι → ℝ) (h : IsIncomeDemand x),
      (∀ L ≤ Fintype.card ι, ∀ y,
        ¬ IsCycle (incomeDemandData x h).Revealed (incomeDemandData x h).StrongStrict L y) →
      IncomeRational x := by
  intro hall
  obtain ⟨x, h, -, h1, -, -, -, h2⟩ := claim_3_4_shafer_goods hι (Fintype.card ι)
  exact h2 (hall x h h1)

/-- An explicit demand function for three goods, in the role of Gale's: the income shares are
`(1 + s) / 3`, `(1 - s) / 3`, `1 / 3` with `s = p₂ / (200 (m + p₂))`. -/
noncomputable def galeDemand (p : Fin 3 → ℝ) (m : ℝ) : Fin 3 → ℝ :=
  ![m * (1 + p 2 / (200 * (m + p 2))) / (3 * p 0), m * (1 - p 2 / (200 * (m + p 2))) / (3 * p 1),
    m / (3 * p 2)]

theorem galeDemand_eq : galeDemand = shaferDemand (1 / 200) 0 1 2 := by
  funext p m i
  have h : p 2 / (200 * (m + p 2)) = 1 / 200 * (p 2 / (m + p 2)) := by
    rw [div_mul_div_comm, one_mul]
  fin_cases i
  · simp [galeDemand, shaferDemand, shaferSign, h]
  · simp [galeDemand, shaferDemand, shaferSign, h, sub_eq_add_neg]
  · simp [galeDemand, shaferDemand, shaferSign]

theorem galeDemand_isIncomeDemand : IsIncomeDemand galeDemand :=
  galeDemand_eq ▸ shaferDemand_isIncomeDemand (by norm_num) (by norm_num) 0 1 2

/-- **Gale (1960)** (Chambers-Echenique, p. 55; the function here is a different one). The function
`galeDemand` is defined at all strictly positive prices of three goods and incomes, nonnegative,
continuous and homogeneous of degree zero, and it satisfies the budget identity. It is
differentiable almost everywhere, in fact infinitely often differentiable everywhere. It satisfies
WARP, also in the strong form that two different demands are never both affordable at the prices
and income of each other. It violates GARP, and no locally nonsatiated preference generates it. -/
theorem claim_3_4_gale :
    IsIncomeDemand galeDemand ∧
      (∀ᵐ a ∂MeasureTheory.volume.restrict (positivePriceIncome (Fin 3)),
        DifferentiableAt ℝ (fun a : (Fin 3 → ℝ) × ℝ => galeDemand a.1 a.2) a) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun a : (Fin 3 → ℝ) × ℝ => galeDemand a.1 a.2)
        (positivePriceIncome (Fin 3)) ∧
      (incomeDemandData galeDemand galeDemand_isIncomeDemand).WARP ∧
      (∀ p q m m', (∀ i, 0 < p i) → (∀ i, 0 < q i) → 0 < m → 0 < m' →
        p ⬝ᵥ galeDemand q m' ≤ m → q ⬝ᵥ galeDemand p m ≤ m' →
          galeDemand p m = galeDemand q m') ∧
      ¬ (incomeDemandData galeDemand galeDemand_isIncomeDemand).GARP ∧
      ¬ IncomeRational galeDemand := by
  have hd := galeDemand_isIncomeDemand
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun a : (Fin 3 → ℝ) × ℝ => galeDemand a.1 a.2)
      (positivePriceIncome (Fin 3)) := by
    rw [galeDemand_eq]
    exact shaferDemand_contDiffOn _ _ _ _
  have hopen : IsOpen (positivePriceIncome (Fin 3)) := by
    have h1 : positivePriceIncome (Fin 3) =
        (⋂ i, {a : (Fin 3 → ℝ) × ℝ | 0 < a.1 i}) ∩ {a | 0 < a.2} := by
      ext a
      simp [positivePriceIncome]
    rw [h1]
    exact (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt continuous_const continuous_snd)
  have hc : ∀ y, ¬ IsCycle (incomeDemandData _ hd).Revealed
      (incomeDemandData _ hd).StrongStrict 2 y := by
    have key := shaferDemand_no_cycle (ε := 1 / 200) (by norm_num) (by norm_num)
      (a := (0 : Fin 3)) (b := 1) (c := 2) (L := 2) (by norm_num)
    simpa only [← galeDemand_eq] using key
  have hG : ¬ (incomeDemandData _ hd).GARP := by
    have key := shaferDemand_not_garp (ε := 1 / 200) (by norm_num) (by norm_num)
      (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) (by decide) (by decide)
    simpa only [← galeDemand_eq] using key
  refine ⟨hd, ?_, hsm, shafer_warp_of_no_cycle hd hc, ?_, hG,
    not_incomeRational_of_not_garp hd hG⟩
  · refine MeasureTheory.ae_restrict_of_forall_mem hopen.measurableSet fun a ha => ?_
    exact ((hsm.contDiffAt (hopen.mem_nhds ha)).differentiableAt (by simp))
  · intro p q m m' hp hq hm hm' h1 h2
    by_contra hne
    refine hc (fun n => if n = 0 then galeDemand p m else galeDemand q m')
      ⟨by lia, fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by lia
      exact ⟨⟨⟨p, m⟩, hp, hm⟩, rfl, h1.trans (hd.budget p m hp hm).ge⟩
    · exact ⟨⟨⟨⟨q, m'⟩, hq, hm'⟩, rfl, h2.trans (hd.budget q m' hq hm').ge⟩, Ne.symm hne⟩

end CE.CitedResults
