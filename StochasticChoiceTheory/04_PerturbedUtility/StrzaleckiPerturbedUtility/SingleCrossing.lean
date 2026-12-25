/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Finset.Sort
import StrzaleckiRandomUtility.IdentificationPreferences
import StrzaleckiRandomUtility.Regularity

/-!
# Single-crossing random utility: definition, necessity and uniqueness

Strzalecki, *Stochastic Choice Theory*, Section 3.9 (p. 43): single-crossing random utility (SCRU),
Axiom 3.40 (Centrality), and the "only if" and uniqueness parts of Theorem 3.41.

* `X` is finite and linearly ordered. A strict preference is stored as its rank function, so
  `x ≽ y` is `o y ≤ o x`.
* `scruRep_iff_chain`: that the preferences in the support can be listed in a single-crossing order
  means that any two of them are comparable in the order `Shifts`.
* The uniqueness is among SCRU representations. The same `ρ` can have other random utility
  representations: `claim_3_9_other_representation` shows this with Example 2.14.
-/

namespace Strzalecki.PerturbedUtility

open Strzalecki.RandomUtility
open CE.StochasticChoice (StrictUtility IsPreferenceDistribution)

universe u

variable {X : Type u} [Fintype X] [LinearOrder X]

/-! ### Definitions -/

/-- The preferences `P 0, P 1, …` are in **single-crossing order** (Strzalecki, p. 43): for all
`x > y`, if `x ≽_n y` then `x ≽_{n+1} y`. -/
def SingleCrossing {m : ℕ} (P : Fin m → StrictUtility X) : Prop :=
  ∀ (n : ℕ) (h : n + 1 < m) (x y : X), y < x →
    P ⟨n, Nat.lt_of_succ_lt h⟩ y ≤ P ⟨n, Nat.lt_of_succ_lt h⟩ x → P ⟨n + 1, h⟩ y ≤ P ⟨n + 1, h⟩ x

/-- **Single-crossing random utility, SCRU** (Strzalecki, p. 43): a distribution `μ` over strict
preferences represents `ρ`, and with probability one the preference belongs to a finite list of
preferences in single-crossing order. -/
structure SCRURep (μ : StrictUtility X → ℝ) (ρ : SCF X) : Prop where
  rep : PreferenceRep μ ρ
  crossing : ∃ (m : ℕ) (P : Fin m → StrictUtility X), SingleCrossing P ∧
    ∀ o, μ o ≠ 0 → ∃ n, P n = o

/-- **Axiom 3.40, Centrality** (Strzalecki, p. 43): if `x > y > z` and `ρ(y, {x, y, z}) > 0`, then
`ρ(x, {x, y, z}) = ρ(x, {x, y})` and `ρ(z, {x, y, z}) = ρ(z, {y, z})`. -/
def Centrality (ρ : SCF X) : Prop := ∀ x y z : X, y < x → z < y → 0 < ρ.P {x, y, z} y →
  ρ.P {x, y, z} x = ρ.P {x, y} x ∧ ρ.P {x, y, z} z = ρ.P {y, z} z

/-! ### The order on preferences -/

/-- `τ` likes higher alternatives more than `o`: whenever `x > y` and `o` prefers `x` to `y`, so
does `τ`. -/
def Shifts (o τ : StrictUtility X) : Prop := ∀ x y : X, y < x → o y < o x → τ y < τ x

/-- The number of pairs that `o` ranks as the order of `X` does. -/
def agreement (o : StrictUtility X) : ℕ :=
  (Finset.univ.filter fun p : X × X => p.2 < p.1 ∧ o p.2 < o p.1).card

theorem Shifts.agreement_le {o τ : StrictUtility X} (h : Shifts o τ) :
    agreement o ≤ agreement τ := Finset.card_le_card fun p hp => by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨hp.1, h _ _ hp.1 hp.2⟩

omit [LinearOrder X] in
theorem not_rank_lt_iff {o : StrictUtility X} {x y : X} (h : x ≠ y) :
    ¬ o y < o x ↔ o x < o y :=
  ⟨fun h1 => lt_of_le_of_ne (not_lt.1 h1) fun he => h (o.injective he), fun h1 => h1.asymm⟩

/-- Two preferences that agree on all pairs `x > y` are equal. -/
theorem eq_of_agree {o τ : StrictUtility X} (h : ∀ x y : X, y < x → (o y < o x ↔ τ y < τ x)) :
    o = τ := by
  refine CE.StochasticChoice.strictUtility_ext_of_lt fun x y => ?_
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact h y x h1
  · subst h1
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · rw [← not_rank_lt_iff h1.ne', ← not_rank_lt_iff h1.ne', h x y h1]

theorem Shifts.eq_of_agreement {o τ : StrictUtility X} (h : Shifts o τ)
    (he : agreement τ ≤ agreement o) : o = τ := by
  have hsub : (Finset.univ.filter fun p : X × X => p.2 < p.1 ∧ o p.2 < o p.1) ⊆
      Finset.univ.filter fun p : X × X => p.2 < p.1 ∧ τ p.2 < τ p.1 := fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, h _ _ hp.1 hp.2⟩
  have h1 := Finset.eq_of_subset_of_card_le hsub he
  refine eq_of_agree fun x y hxy => ⟨h x y hxy, fun hτ => ?_⟩
  have h2 : (x, y) ∈ Finset.univ.filter fun p : X × X => p.2 < p.1 ∧ τ p.2 < τ p.1 := by
    simp [hxy, hτ]
  rw [← h1] at h2
  exact (Finset.mem_filter.1 h2).2.2

theorem shifts_refl (o : StrictUtility X) : Shifts o o := fun _ _ _ h => h

/-- For comparable preferences the order can be read off from the number of agreements. -/
theorem shifts_of_agreement_le {o τ : StrictUtility X} (h : Shifts o τ ∨ Shifts τ o)
    (hle : agreement o ≤ agreement τ) : Shifts o τ := by
  rcases h with h | h
  · exact h
  · rw [h.eq_of_agreement hle]
    exact shifts_refl _

/-- In a single-crossing list all later preferences are higher in the order `Shifts`. -/
theorem SingleCrossing.shifts {m : ℕ} {P : Fin m → StrictUtility X} (h : SingleCrossing P) :
    ∀ i j : Fin m, i ≤ j → Shifts (P i) (P j) := by
  have key : ∀ (d i : ℕ) (hi : i + d < m), Shifts (P ⟨i, by omega⟩) (P ⟨i + d, hi⟩) := by
    intro d
    induction d with
    | zero => exact fun i hi => shifts_refl _
    | succ d ih =>
      intro i hi x y hxy ho
      have h1 := ih i (by omega) x y hxy ho
      exact lt_of_le_of_ne (h (i + d) hi x y hxy h1.le) fun he =>
        hxy.ne ((P _).injective he)
  intro i j hij
  have h1 := key (j - i) i (by omega)
  have h2 : (⟨(i : ℕ) + (j - i), by omega⟩ : Fin m) = j := Fin.ext (by simp only; omega)
  rwa [h2] at h1

/-- **The support is a chain.** A representation is single-crossing iff any two preferences with
positive probability are comparable. -/
theorem scruRep_iff_chain {μ : StrictUtility X → ℝ} {ρ : SCF X} :
    SCRURep μ ρ ↔ PreferenceRep μ ρ ∧
      ∀ o τ, μ o ≠ 0 → μ τ ≠ 0 → Shifts o τ ∨ Shifts τ o := by
  classical
  constructor
  · rintro ⟨h, m, P, hP, hs⟩
    refine ⟨h, fun o τ ho hτ => ?_⟩
    obtain ⟨i, rfl⟩ := hs o ho
    obtain ⟨j, rfl⟩ := hs τ hτ
    exact (le_total i j).imp (hP.shifts i j) (hP.shifts j i)
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    let S : Finset (StrictUtility X) := Finset.univ.filter fun o => μ o ≠ 0
    have hS : ∀ {o}, o ∈ S ↔ μ o ≠ 0 := by simp [S]
    let T : Finset ℕ := S.image agreement
    let e : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
    have hex : ∀ n, ∃ o ∈ S, agreement o = e n := fun n =>
      Finset.mem_image.1 (T.orderEmbOfFin_mem rfl n)
    choose P hPS hPe using hex
    refine ⟨T.card, P, fun n hn x y hxy ho => ?_, fun o ho => ?_⟩
    · have hlt : e ⟨n, Nat.lt_of_succ_lt hn⟩ < e ⟨n + 1, hn⟩ :=
        e.lt_iff_lt.2 (Fin.mk_lt_mk.2 (Nat.lt_succ_self n))
      have h1 := shifts_of_agreement_le (hc _ _ (hS.1 (hPS ⟨n, Nat.lt_of_succ_lt hn⟩))
        (hS.1 (hPS ⟨n + 1, hn⟩))) (by rw [hPe, hPe]; exact hlt.le)
      exact (h1 x y hxy (lt_of_le_of_ne ho fun he => hxy.ne (Equiv.injective _ he))).le
    · have h1 : agreement o ∈ T := Finset.mem_image_of_mem _ (hS.2 ho)
      have h2 : agreement o ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact h1
      obtain ⟨n, hn⟩ := h2
      refine ⟨n, ?_⟩
      have h3 : agreement (P n) = agreement o := (hPe n).trans hn
      exact (shifts_of_agreement_le (hc _ _ (hS.1 (hPS n)) ho) h3.le).eq_of_agreement h3.ge

/-! ### Necessity -/

/-- Two events have the same probability if they agree on the support. -/
theorem sum_filter_congr_support (μ : StrictUtility X → ℝ) (p q : StrictUtility X → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ o, μ o ≠ 0 → (p o ↔ q o)) :
    ∑ o with p o, μ o = ∑ o with q o, μ o := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases ho : μ o = 0
  · simp [ho]
  · exact if_congr (h o ho) rfl rfl

theorem best_pair {o : StrictUtility X} {x y : X} :
    (∀ w ∈ ({x, y} : Finset X), o w ≤ o x) ↔ o y ≤ o x := by simp

theorem best_pair_right {o : StrictUtility X} {x y : X} :
    (∀ w ∈ ({x, y} : Finset X), o w ≤ o y) ↔ o x ≤ o y := by simp

theorem best_triple {o : StrictUtility X} {x y z a : X} :
    (∀ w ∈ ({x, y, z} : Finset X), o w ≤ o a) ↔ o x ≤ o a ∧ o y ≤ o a ∧ o z ≤ o a := by simp

/-- **SCRU implies Regularity** (as every random utility model). -/
theorem SCRURep.regularity {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : SCRURep μ ρ) :
    Regularity ρ := CE.StochasticChoice.observation_7_1 ⟨μ, h.rep⟩

/-- **SCRU implies Centrality**, the "only if" part of Theorem 3.41. -/
theorem SCRURep.centrality {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : SCRURep μ ρ) :
    Centrality ρ := by
  obtain ⟨hr, hc⟩ := scruRep_iff_chain.1 h
  intro x y z hyx hzy hpos
  have h1 : ∑ o : StrictUtility X with ∀ w ∈ ({x, y, z} : Finset X), o w ≤ o y, μ o ≠ 0 := by
    rw [← hr.2 _ trivial y (by simp)]
    exact hpos.ne'
  obtain ⟨σ, hσ, hσ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  rw [Finset.mem_filter, best_triple] at hσ
  have s1 : σ x < σ y := lt_of_le_of_ne hσ.2.1 fun he => hyx.ne' (σ.injective he)
  have s2 : σ z < σ y := lt_of_le_of_ne hσ.2.2.2 fun he => hzy.ne (σ.injective he)
  have key : ∀ o, μ o ≠ 0 → (o y ≤ o x → o z ≤ o y) ∧ (o y ≤ o z → o x ≤ o y) := by
    intro o ho
    rcases hc o σ ho hσ0 with hs | hs
    · have h2 : ¬ o y < o x := fun h2 => absurd (hs x y hyx h2) (not_lt.2 s1.le)
      exact ⟨fun hle => absurd (o.injective (le_antisymm hle (not_lt.1 h2))) hyx.ne,
        fun _ => not_lt.1 h2⟩
    · have h2 := hs y z hzy s2
      exact ⟨fun _ => h2.le, fun hle => absurd h2 (not_lt.2 hle)⟩
  constructor
  · rw [hr.2 _ trivial x (by simp), hr.2 _ trivial x (by simp)]
    refine sum_filter_congr_support μ _ _ fun o ho => ?_
    rw [best_triple, best_pair]
    exact ⟨fun h => h.2.1, fun h => ⟨le_rfl, h, ((key o ho).1 h).trans h⟩⟩
  · rw [hr.2 _ trivial z (by simp), hr.2 _ trivial z (by simp)]
    refine sum_filter_congr_support μ _ _ fun o ho => ?_
    rw [best_triple, best_pair_right]
    exact ⟨fun h => h.2.1, fun h => ⟨((key o ho).2 h).trans h, h, le_rfl⟩⟩

/-! ### Uniqueness -/

/-- In a single-crossing model, if a preference of the support ranks `x > y` in this order but not
`x' > y'`, then `ρ(x', y') < ρ(x, y)`. -/
theorem SCRURep.pair_lt {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : SCRURep μ ρ)
    {o : StrictUtility X} (ho : μ o ≠ 0) {x y x' y' : X} (hxy : y < x) (hxy' : y' < x')
    (h1 : o y < o x) (h2 : ¬ o y' < o x') : ρ.P {x', y'} x' < ρ.P {x, y} x := by
  obtain ⟨hr, hc⟩ := scruRep_iff_chain.1 h
  rw [← claim_2_4_pairs hr hxy.ne', ← claim_2_4_pairs hr hxy'.ne', Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_lt_sum (fun σ _ => ?_) ⟨o, Finset.mem_univ _, ?_⟩
  · by_cases h3 : σ y' < σ x'
    · rw [ite_eq_left h3]
      by_cases hσ : μ σ = 0
      · simp [hσ]
      · have h4 : σ y < σ x := by
          rcases hc o σ ho hσ with hs | hs
          · exact hs x y hxy h1
          · exact absurd (hs x' y' hxy' h3) h2
        rw [ite_eq_left h4]
    · rw [ite_eq_right h3]
      split_ifs
      · exact hr.1.1 σ
      · exact le_rfl
  · rw [ite_eq_right h2, ite_eq_left h1]
    exact lt_of_le_of_ne (hr.1.1 o) (Ne.symm ho)

/-- **Theorem 3.41, uniqueness** (Apesteguia, Ballester and Lu; Strzalecki, p. 43): two
single-crossing random utility representations of the same `ρ` are equal. -/
theorem theorem_3_41_unique {μ₁ μ₂ : StrictUtility X → ℝ} {ρ : SCF X} (h₁ : SCRURep μ₁ ρ)
    (h₂ : SCRURep μ₂ ρ) : μ₁ = μ₂ := by
  classical
  obtain ⟨r1, c1⟩ := scruRep_iff_chain.1 h₁
  obtain ⟨r2, c2⟩ := scruRep_iff_chain.1 h₂
  have not_shifts : ∀ {o τ : StrictUtility X}, ¬ Shifts o τ →
      ∃ x y : X, y < x ∧ o y < o x ∧ ¬ τ y < τ x := by
    intro o τ h
    simp only [Shifts, not_forall] at h
    obtain ⟨x, y, h1, h2, h3⟩ := h
    exact ⟨x, y, h1, h2, h3⟩
  have cross : ∀ o τ, μ₁ o ≠ 0 → μ₂ τ ≠ 0 → Shifts o τ ∨ Shifts τ o := by
    intro o τ ho hτ
    by_contra hn
    obtain ⟨hn1, hn2⟩ := not_or.1 hn
    obtain ⟨x, y, a1, a2, a3⟩ := not_shifts hn1
    obtain ⟨x', y', b1, b2, b3⟩ := not_shifts hn2
    exact lt_asymm (h₁.pair_lt ho a1 b1 a2 b3) (h₂.pair_lt hτ b1 a1 b2 a3)
  let ν : StrictUtility X → ℝ := fun o => μ₁ o - μ₂ o
  have hν : ∀ o, ν o ≠ 0 → μ₁ o ≠ 0 ∨ μ₂ o ≠ 0 := by
    intro o h
    by_contra hn
    obtain ⟨h1, h2⟩ := not_or.1 hn
    exact h (by simp only [ν]; rw [not_not.1 h1, not_not.1 h2, sub_zero])
  have chain : ∀ o τ, ν o ≠ 0 → ν τ ≠ 0 → Shifts o τ ∨ Shifts τ o := by
    intro o τ ho hτ
    rcases hν o ho with h1 | h1 <;> rcases hν τ hτ with h2 | h2
    · exact c1 o τ h1 h2
    · exact cross o τ h1 h2
    · exact (cross τ o h2 h1).symm
    · exact c2 o τ h1 h2
  have tot : ∑ o, ν o = 0 := by
    rw [Finset.sum_sub_distrib, r1.1.2, r2.1.2, sub_self]
  have pairs : ∀ x y : X, y < x → ∑ o with o y < o x, ν o = 0 := by
    intro x y hxy
    rw [Finset.sum_sub_distrib, claim_2_4_pairs r1 hxy.ne', claim_2_4_pairs r2 hxy.ne', sub_self]
  by_contra hne
  obtain ⟨o₀, ho₀⟩ : ∃ o, ν o ≠ 0 := by
    by_contra hn
    exact hne (funext fun o => sub_eq_zero.1 (not_not.1 fun h => hn ⟨o, h⟩))
  let S : Finset (StrictUtility X) := Finset.univ.filter fun o => ν o ≠ 0
  have hS : ∀ {o}, o ∈ S ↔ ν o ≠ 0 := by simp [S]
  obtain ⟨o, ho, hmin⟩ := S.exists_min_image agreement ⟨o₀, hS.2 ho₀⟩
  have ho' := hS.1 ho
  by_cases hE : (S.erase o).Nonempty
  · obtain ⟨σ, hσ, hmin'⟩ := (S.erase o).exists_min_image agreement hE
    obtain ⟨hσo, hσS⟩ := Finset.mem_erase.1 hσ
    have h1 : ¬ Shifts σ o := fun h => hσo (h.eq_of_agreement (hmin σ hσS))
    obtain ⟨x, y, a1, a2, a3⟩ := not_shifts h1
    have h2 := pairs x y a1
    have h3 : ∑ τ with τ y < τ x, ν τ = ∑ τ, ν τ - ν o := by
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ o), Finset.sum_filter,
        ← Finset.add_sum_erase Finset.univ (fun τ => if τ y < τ x then ν τ else 0)
          (Finset.mem_univ o), ite_eq_right a3, zero_add]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      by_cases h0 : ν τ = 0
      · simp [h0]
      · have h4 := shifts_of_agreement_le (chain σ τ (hS.1 hσS) h0)
          (hmin' τ (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hτ).1, hS.2 h0⟩))
        exact ite_eq_left (h4 x y a1 a2)
    rw [h2, tot] at h3
    exact ho' (by linarith)
  · have h1 : ∑ τ, ν τ = ν o := Finset.sum_eq_single_of_mem o (Finset.mem_univ o) fun τ _ hτ => by
      by_contra h0
      exact hE ⟨τ, Finset.mem_erase.2 ⟨hτ, hS.2 h0⟩⟩
    exact ho' (h1.symm.trans tot)

/-! ### Example 2.14 again -/

/-- **The uniqueness is among SCRU representations only.** With the natural order on four
alternatives the first distribution of Example 2.14 is a SCRU representation of `ρ`; the second one
is another random utility representation of the same `ρ`, and it is not single-crossing. -/
theorem claim_3_9_other_representation : ∃ ρ : SCF (Fin 4), SCRURep fishburnLaw₁ ρ ∧
    PreferenceRep fishburnLaw₂ ρ ∧ fishburnLaw₁ ≠ fishburnLaw₂ ∧ ¬ SCRURep fishburnLaw₂ ρ := by
  obtain ⟨⟨ρ, h1, h2⟩, -, hne, -⟩ := example_2_14
  have h3 : SCRURep fishburnLaw₁ ρ := by
    refine ⟨h1, 2, ![fishburnOrder 1, fishburnOrder 0], ?_, fun o ho => ?_⟩
    · intro n hn
      obtain rfl : n = 0 := by omega
      change ∀ x y : Fin 4, y < x → fishburnOrder 1 y ≤ fishburnOrder 1 x →
        fishburnOrder 0 y ≤ fishburnOrder 0 x
      decide
    · have ho1 : ∑ i : Fin 2, (if (![fishburnOrder 0, fishburnOrder 1] :
          Fin 2 → StrictUtility (Fin 4)) i = o then (1 / 2 : ℝ) else 0) ≠ 0 := ho
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho1
      have hi' : (![fishburnOrder 0, fishburnOrder 1] : Fin 2 → StrictUtility (Fin 4)) i = o := by
        by_contra hc
        exact hi (ite_eq_right hc)
      rw [← hi']
      fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  exact ⟨ρ, h3, h2, hne, fun h => hne (theorem_3_41_unique h3 h)⟩

end Strzalecki.PerturbedUtility
