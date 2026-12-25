/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.CyclicalMonotonicity
import BorgersIncentiveCompatibility.DirectMechanisms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FinCases

/-!
# Rich type spaces: weak monotonicity suffices

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 5.7 (pp. 108-109):
Definition 5.10 and Proposition 5.7 (Bikhchandani, Chatterji, Lavi, Mu'alem, Nisan and Sen 2006).

* `proposition_5_7_printed_false`: with Definition 5.10 as printed the proposition is false, because
  the definition allows types whose utility does not represent the order `R`.
* `proposition_5_7`: the proposition holds if the utility functions of the types are exactly the
  functions representing `R`. The book gives no proof. The one below is direct: from a cycle of
  types violating cyclical monotonicity it builds one utility function representing `R` at which no
  alternative at all can be chosen without violating weak monotonicity.
* `proposition_5_7_dense`: it is enough that the types come uniformly close, up to additive
  constants, to every function representing `R`. This covers types that represent `R` strictly
  (`proposition_5_7_strict`) and types normalised to be zero at one alternative
  (`proposition_5_7_normalized`).

Departure: the book assumes `A` finite; the proof does not need it.
-/

namespace Borgers.IncentiveCompatibility

variable {A Θ : Type*}

/-! ## Rochet's theorem in the form needed here -/

/-! ## Definition 5.10 -/

/-- The utility function `v` represents the possibly incomplete order `R` in the sense of
Definition 5.10 (p. 108): `a R b` implies `v a ≥ v b`. Strict preference in `R` need not be strict
in `v`, and `R`-indifferent alternatives have the same utility. -/
def Represents (R : A → A → Prop) (v : A → ℝ) : Prop :=
  ∀ a b, R a b → v b ≤ v a

/-- **Definition 5.10** (Börgers, p. 108), for a given order `R`: every utility function that
represents `R` is the utility function of some type. -/
def IsRichFor (u : A → Θ → ℝ) (R : A → A → Prop) : Prop :=
  ∀ v : A → ℝ, Represents R v → ∃ θ, ∀ a, u a θ = v a

/-- **Definition 5.10** (Börgers, p. 108), as printed. The type space is rich: for some reflexive
and transitive `R` every utility function representing `R` occurs. -/
def IsRich (u : A → Θ → ℝ) : Prop :=
  ∃ R : A → A → Prop, (∀ a, R a a) ∧ (∀ a b c, R a b → R b c → R a c) ∧ IsRichFor u R

/-- Definition 5.10 as it must be read for Proposition 5.7: for some reflexive and transitive `R`
the utility functions of the types are *exactly* those that represent `R`. -/
def IsRichDomain (u : A → Θ → ℝ) : Prop :=
  ∃ R : A → A → Prop, (∀ a, R a a) ∧ (∀ a b c, R a b → R b c → R a c) ∧
    IsRichFor u R ∧ ∀ θ, Represents R (fun a => u a θ)

/-- A rich domain is rich in the printed sense. -/
theorem IsRichDomain.isRich {u : A → Θ → ℝ} (h : IsRichDomain u) : IsRich u :=
  let ⟨R, h1, h2, h3, _⟩ := h
  ⟨R, h1, h2, h3⟩

/-- **Section 5.7** (Börgers, p. 109). Dropping comparisons from the order makes the richness
condition more restrictive: if `R'` contains fewer comparisons than `R`, then every function
representing `R` represents `R'`, and richness for `R'` implies richness for `R`. -/
theorem claim_5_7_fewer_comparisons {u : A → Θ → ℝ} {R R' : A → A → Prop}
    (hR : ∀ a b, R' a b → R a b) :
    (∀ v, Represents R v → Represents R' v) ∧ (IsRichFor u R' → IsRichFor u R) :=
  ⟨fun _ hv a b hab => hv a b (hR a b hab),
    fun h v hv => h v fun a b hab => hv a b (hR a b hab)⟩

/-- The converse of the preceding claim fails: constant utilities are rich for universal
indifference but not for equality on a set with two elements. -/
theorem claim_5_7_fewer_comparisons_strict :
    IsRichFor (fun (_ : Bool) (θ : ℝ) => θ) (fun _ _ => True) ∧
      ¬ IsRichFor (fun (_ : Bool) (θ : ℝ) => θ) (fun a b => a = b) := by
  refine ⟨fun v hv => ⟨v true, fun a => le_antisymm (hv a true trivial) (hv true a trivial)⟩,
    fun h => ?_⟩
  obtain ⟨θ, hθ⟩ := h (fun b => if b then 1 else 0) (by rintro a b rfl; exact le_rfl)
  have h1 := hθ true
  have h2 := hθ false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  linarith

/-! ## The main argument -/

/-- The construction behind Proposition 5.7. If the types of a cycle represent `R` and violate
cyclical monotonicity, then there is a function `v` representing `R` such that a weakly monotone
rule can choose nothing at a type whose utility is within `η` of `v` up to a constant. -/
theorem rich_blocking_utility {u : A → Θ → ℝ} {q : Θ → A} {R : A → A → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hrep : ∀ θ, Represents R (fun a => u a θ)) (hq : WeaklyMonotone u q)
    {k : ℕ} {c : ℕ → Θ} (hk : c k = c 0)
    (hpos : 0 < ∑ i ∈ Finset.range k, (u (q (c i)) (c (i + 1)) - u (q (c i)) (c i))) :
    ∃ v : A → ℝ, Represents R v ∧ ∃ η > 0, ¬ ∃ (θ : Θ) (d : ℝ), ∀ a, |u a θ - (v a + d)| ≤ η := by
  classical
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hpos
    · exact h
  -- what type `c (i+1)` would gain from the alternative of `c i` instead of its own
  let D : ℕ → ℝ := fun i => u (q (c i)) (c (i + 1)) - u (q (c (i + 1))) (c (i + 1))
  have hD : ∑ i ∈ Finset.range k, D i
      = ∑ i ∈ Finset.range k, (u (q (c i)) (c (i + 1)) - u (q (c i)) (c i)) := by
    have h0 : ∑ i ∈ Finset.range k, (u (q (c (i + 1))) (c (i + 1)) - u (q (c i)) (c i)) = 0 := by
      rw [Finset.sum_range_sub (fun i => u (q (c i)) (c i)), hk, sub_self]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← h0]
    exact Finset.sum_congr rfl fun i _ => by simp only [D]; ring
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  obtain ⟨ε, hε, hεk⟩ : ∃ ε > 0, ∑ i ∈ Finset.range k, D i = k * ε :=
    ⟨(∑ i ∈ Finset.range k, D i) / k, div_pos (hD ▸ hpos) hkR, by field_simp⟩
  let V : ℕ → ℝ := fun i => -∑ l ∈ Finset.range i, (D l - ε)
  have hV0 : V 0 = 0 := by simp [V]
  have hVk : V k = 0 := by
    simp only [V, Finset.sum_sub_distrib, hεk, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sub_self, neg_zero]
  have hVs : ∀ i, V i - V (i + 1) = D i - ε := fun i => by
    simp only [V, Finset.sum_range_succ]; ring
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.2 hk0⟩
  obtain ⟨m, hm⟩ : ∃ m, ∀ i ∈ Finset.range k, m ≤ V i :=
    ⟨(Finset.range k).inf' hne V, fun i hi => Finset.inf'_le _ hi⟩
  let K : ℝ := u (q (c 0)) (c 0) + ε
  let low : A → ℝ := fun x => min (u x (c 0) - K) m
  let f : A → ℕ → ℝ := fun x i => if R x (q (c i)) then V i else low x
  let v : A → ℝ := fun x => (Finset.range k).sup' hne (f x)
  have hvrep : Represents R v := by
    intro x y hxy
    refine Finset.sup'_le hne _ fun i hi => le_trans ?_ (Finset.le_sup' (f x) hi)
    simp only [f]
    by_cases hy : R y (q (c i))
    · simp only [hy, htrans _ _ _ hxy hy, ↓reduceIte, le_refl]
    · simp only [hy, ↓reduceIte]
      split_ifs
      · exact (min_le_right _ _).trans (hm i hi)
      · exact min_le_min (sub_le_sub_right (hrep (c 0) x y hxy) K) le_rfl
  have hva : ∀ i ∈ Finset.range k, V i ≤ v (q (c i)) := fun i hi => by
    have := Finset.le_sup' (f (q (c i))) hi
    simpa only [f, hrefl, ↓reduceIte] using this
  have hva' : ∀ i ∈ Finset.range k, V (i + 1) ≤ v (q (c (i + 1))) := fun i hi => by
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · exact hva _ (Finset.mem_range.2 h)
    · have h1 : i + 1 = k := le_antisymm (Finset.mem_range.1 hi) h
      have h2 := hva 0 (Finset.mem_range.2 hk0)
      rw [h1, hVk, hk, ← hV0]
      exact h2
  refine ⟨v, hvrep, ε / 4, by positivity, ?_⟩
  rintro ⟨θ, d, hθ⟩
  obtain ⟨i, hi, hvi⟩ := Finset.exists_mem_eq_sup' hne (f (q θ))
  have hvi : v (q θ) = f (q θ) i := hvi
  have hb := abs_le.1 (hθ (q θ))
  by_cases hR : R (q θ) (q (c i))
  · -- the alternative lies above one of the cycle: compare with the next type of the cycle
    simp only [f, hR, ↓reduceIte] at hvi
    have h1 := hq (c (i + 1)) θ
    have h2 := hrep (c (i + 1)) _ _ hR
    have h3 := hva' i hi
    have h4 := hVs i
    have h5 := abs_le.1 (hθ (q (c (i + 1))))
    simp only [D] at h4 h2
    linarith [hb.1, hb.2, h5.1, h5.2]
  · -- the alternative lies above none: its utility is too low
    simp only [f, hR, ↓reduceIte] at hvi
    have h1 := hq (c 0) θ
    have h2 : low (q θ) ≤ u (q θ) (c 0) - K := min_le_left _ _
    have h3 := hva 0 (Finset.mem_range.2 hk0)
    have h5 := abs_le.1 (hθ (q (c 0)))
    simp only [K] at h2
    linarith [hb.1, hb.2, h5.1, h5.2]

/-! ## Proposition 5.7 -/

/-- **Proposition 5.7** (Börgers, p. 109), a general form. Every type represents the reflexive and
transitive relation `R`, and every function representing `R` is approximated by types, uniformly
on `A` and up to an additive constant. Then every weakly monotone decision rule is implementable.
`A` need not be finite. -/
theorem proposition_5_7_dense {u : A → Θ → ℝ} {q : Θ → A} {R : A → A → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hrep : ∀ θ, Represents R (fun a => u a θ))
    (hdense : ∀ v, Represents R v → ∀ η > 0, ∃ (θ : Θ) (d : ℝ), ∀ a, |u a θ - (v a + d)| ≤ η)
    (hq : WeaklyMonotone u q) : Implementable u q := by
  refine (proposition_5_2 u q).2 fun k c hk => ?_
  by_contra hpos
  obtain ⟨v, hv, η, hη, hno⟩ := rich_blocking_utility hrefl htrans hrep hq hk (not_le.1 hpos)
  exact hno (hdense v hv η hη)

/-- **Proposition 5.7** (Börgers, p. 109; Bikhchandani et al. 2006, Theorem 1), corrected. If the
utility functions of the types are exactly those that represent some reflexive and transitive
order of `A`, then every weakly monotone decision rule is implementable. -/
theorem proposition_5_7 {u : A → Θ → ℝ} {q : Θ → A} (hu : IsRichDomain u)
    (hq : WeaklyMonotone u q) : Implementable u q := by
  obtain ⟨R, hrefl, htrans, hrich, hrep⟩ := hu
  refine proposition_5_7_dense hrefl htrans hrep (fun v hv η hη => ?_) hq
  obtain ⟨θ, hθ⟩ := hrich v hv
  exact ⟨θ, 0, fun a => by simpa [hθ a] using hη.le⟩

/-- **Section 5.7** (Börgers, p. 108). On a rich domain weak monotonicity, cyclical monotonicity and
implementability are equivalent. -/
theorem claim_5_7_equivalence {u : A → Θ → ℝ} (hu : IsRichDomain u) (q : Θ → A) :
    (WeaklyMonotone u q ↔ Implementable u q) ∧
      (WeaklyMonotone u q ↔ CyclicallyMonotone u q) :=
  ⟨⟨proposition_5_7 hu, proposition_5_1⟩,
    ⟨fun h => (proposition_5_2 _ _).1 (proposition_5_7 hu h),
      fun h => proposition_5_1 ((proposition_5_2 _ _).2 h)⟩⟩

/-- The unrestricted domain, in which every function on `A` is the utility function of a type, is
rich (take equality for `R`), so weak monotonicity suffices there. -/
theorem proposition_5_7_unrestricted {u : A → Θ → ℝ} (hu : ∀ v : A → ℝ, ∃ θ, ∀ a, u a θ = v a)
    {q : Θ → A} (hq : WeaklyMonotone u q) : Implementable u q :=
  proposition_5_7 ⟨fun a b => a = b, fun _ => rfl, fun _ _ _ h h' => h.trans h',
    fun v _ => hu v, fun _ _ _ h => by subst h; exact le_rfl⟩ hq

/-- Proposition 5.7 when "represents" is read strictly: the types are the functions that represent
`R` and are strictly larger at `a` than at `b` whenever `a R b` but not `b R a`. -/
theorem proposition_5_7_strict {u : A → Θ → ℝ} {q : Θ → A} {R : A → A → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hu : ∀ v : A → ℝ, (Represents R v ∧ ∀ a b, R a b → ¬ R b a → v b < v a) ↔
      ∃ θ, ∀ a, u a θ = v a)
    (hq : WeaklyMonotone u q) : Implementable u q := by
  rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ₀⟩⟩
  · exact ⟨fun _ => 0, fun θ => (hΘ.false θ).elim⟩
  have hs : ∀ θ, Represents R (fun a => u a θ) ∧ ∀ a b, R a b → ¬ R b a → u b θ < u a θ :=
    fun θ => (hu fun a => u a θ).2 ⟨θ, fun _ => rfl⟩
  refine proposition_5_7_dense hrefl htrans (fun θ => (hs θ).1) (fun v hv η hη => ?_) hq
  -- add a small strictly increasing and bounded function of the utility of one type
  obtain ⟨θ, hθ⟩ := (hu fun a => v a + η / 2 * Real.arctan (u a θ₀)).1
    ⟨fun a b hab => add_le_add (hv a b hab) (mul_le_mul_of_nonneg_left
        (Real.arctan_strictMono.monotone ((hs θ₀).1 a b hab)) (by positivity)),
      fun a b hab hba => add_lt_add_of_le_of_lt (hv a b hab) (mul_lt_mul_of_pos_left
        (Real.arctan_strictMono ((hs θ₀).2 a b hab hba)) (by positivity))⟩
  refine ⟨θ, 0, fun a => ?_⟩
  have h1 := Real.arctan_lt_pi_div_two (u a θ₀)
  have h2 := Real.neg_pi_div_two_lt_arctan (u a θ₀)
  have h3 := Real.pi_le_four
  rw [hθ a, abs_le]
  constructor <;> nlinarith

/-- Proposition 5.7 for normalised utilities: the types are the functions that represent `R` and
vanish at the alternative `a₀`. -/
theorem proposition_5_7_normalized {u : A → Θ → ℝ} {q : Θ → A} {R : A → A → Prop} (a₀ : A)
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hu : ∀ v : A → ℝ, (Represents R v ∧ v a₀ = 0) ↔ ∃ θ, ∀ a, u a θ = v a)
    (hq : WeaklyMonotone u q) : Implementable u q := by
  refine proposition_5_7_dense hrefl htrans
    (fun θ => ((hu fun a => u a θ).2 ⟨θ, fun _ => rfl⟩).1) (fun v hv η hη => ?_) hq
  obtain ⟨θ, hθ⟩ := (hu fun a => v a - v a₀).1
    ⟨fun a b hab => sub_le_sub_right (hv a b hab) _, sub_self _⟩
  refine ⟨θ, -v a₀, fun a => ?_⟩
  rw [hθ a, ← sub_eq_add_neg, sub_self, abs_zero]
  exact hη.le

/-! ## The printed statement fails -/

/-- Utilities of the counterexample to the printed Proposition 5.7. The alternatives `0, 1, 2` and
the first three types are Figure 5.1 (p. 98); alternative `3` is very bad for these types; the
remaining types are indifferent between all alternatives. -/
def richCounterUtility (a : Fin 4) : Fin 3 ⊕ ℝ → ℝ
  | Sum.inl i => (![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0], ![-10, -10, -10]] :
      Fin 4 → Fin 3 → ℝ) a i
  | Sum.inr x => x

/-- The decision rule of the counterexample: type `i` of Figure 5.1 gets alternative `i`, the
indifferent types get alternative `3`. -/
def richCounterRule : Fin 3 ⊕ ℝ → Fin 4
  | Sum.inl i => i.castSucc
  | Sum.inr _ => 3

/-- The type space of the counterexample is rich in the printed sense, for universal
indifference. -/
theorem richCounter_isRich : IsRich richCounterUtility :=
  ⟨fun _ _ => True, fun _ => trivial, fun _ _ _ _ _ => trivial, fun v hv =>
    ⟨Sum.inr (v 0), fun a => le_antisymm (hv a 0 trivial) (hv 0 a trivial)⟩⟩

/-- The rule of the counterexample is weakly monotone. -/
theorem richCounter_weaklyMonotone : WeaklyMonotone richCounterUtility richCounterRule := by
  rintro (i | x) (j | y)
  · fin_cases i <;> fin_cases j <;> norm_num [richCounterUtility, richCounterRule]
  · fin_cases i <;> norm_num [richCounterUtility, richCounterRule]
  · fin_cases j <;> norm_num [richCounterUtility, richCounterRule]
  · simp [richCounterUtility]

/-- The rule of the counterexample is not implementable. -/
theorem richCounter_not_implementable : ¬ Implementable richCounterUtility richCounterRule := by
  rintro ⟨t, ht⟩
  have h1 := ht (Sum.inl 1) (Sum.inl 0)
  have h2 := ht (Sum.inl 2) (Sum.inl 1)
  have h3 := ht (Sum.inl 0) (Sum.inl 2)
  norm_num [richCounterUtility, richCounterRule] at h1 h2 h3
  linarith

/-- **Proposition 5.7** (Börgers, p. 109) is false as printed: on a finite set of alternatives and a
type space that is rich in the sense of Definition 5.10, a weakly monotone rule need not be
implementable. -/
theorem proposition_5_7_printed_false :
    ¬ ∀ (A Θ : Type) [Finite A] (u : A → Θ → ℝ) (q : Θ → A),
      IsRich u → WeaklyMonotone u q → Implementable u q :=
  fun h => richCounter_not_implementable
    (h _ _ _ _ richCounter_isRich richCounter_weaklyMonotone)

/-! ## An instance -/

/-- The types of the instance: utility functions on three alternatives of which `1` and `2` are both
at least as good as `0`, while `1` and `2` are not comparable. -/
def RichInstanceType : Type :=
  {v : Fin 3 → ℝ // v 0 ≤ v 1 ∧ v 0 ≤ v 2}

/-- The type space of the instance is a rich domain for an incomplete order. -/
theorem richInstance_isRichDomain :
    IsRichDomain (fun (a : Fin 3) (θ : RichInstanceType) => θ.1 a) := by
  refine ⟨fun a b => a = b ∨ b = 0, fun _ => Or.inl rfl, ?_, ?_, ?_⟩
  · rintro a b c (rfl | rfl) (rfl | rfl) <;> simp
  · exact fun v hv => ⟨⟨v, hv 1 0 (Or.inr rfl), hv 2 0 (Or.inr rfl)⟩, fun _ => rfl⟩
  · rintro ⟨v, h1, h2⟩ a b (rfl | rfl)
    · exact le_rfl
    · fin_cases a
      · exact le_rfl
      · exact h1
      · exact h2

open Classical in
/-- A non-constant decision rule on the instance: alternative `1` if it is worth at least one unit
more than alternative `0`, otherwise alternative `0`. -/
noncomputable def richInstanceRule (θ : RichInstanceType) : Fin 3 :=
  if 1 ≤ θ.1 1 - θ.1 0 then 1 else 0

/-- The rule of the instance takes two values, is weakly monotone, and is therefore implementable by
Proposition 5.7. -/
theorem richInstance_implementable :
    (∃ θ, richInstanceRule θ = 1) ∧ (∃ θ, richInstanceRule θ = 0) ∧
      WeaklyMonotone (fun (a : Fin 3) (θ : RichInstanceType) => θ.1 a) richInstanceRule ∧
      Implementable (fun (a : Fin 3) (θ : RichInstanceType) => θ.1 a) richInstanceRule := by
  have hW : WeaklyMonotone (fun (a : Fin 3) (θ : RichInstanceType) => θ.1 a)
      richInstanceRule := by
    intro θ θ'
    simp only [richInstanceRule]
    split_ifs with h h'
    · linarith
    · linarith
    · linarith
    · linarith
  refine ⟨⟨⟨![0, 1, 0], by simp⟩, by simp [richInstanceRule]⟩,
    ⟨⟨![0, 0, 0], by simp⟩, by simp [richInstanceRule]⟩, hW,
    proposition_5_7 richInstance_isRichDomain hW⟩

end Borgers.IncentiveCompatibility
