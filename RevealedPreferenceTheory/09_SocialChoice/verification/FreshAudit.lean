import CEFoundations.OrderPairs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Finset
import MWGSocialChoice.TwoAlternatives
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import CEFoundations.IntegerAlternative
import CEFoundations.UtilityRepresentation
import Mathlib.Data.Fin.Tuple.Sort
import MWGSocialChoice.Euclidean
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import CEFoundations.Supergradients
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic
import CEFoundations.LinearAlternative
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.Module.Cardinality
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Preference aggregation and McGarvey's theorem

Chambers and Echenique, *Revealed Preference Theory*, §11.1, pp. 158-160: the majority rule, the
unanimity rule, rationalization by a finite group of agents with linear orders, Remark 11.1 and
McGarvey's theorem.

A profile is a family `P : N → X → X → Prop` of linear orders over a finite type `N` of agents. The
rationalizability notions quantify over `N = Fin n`, which loses nothing
(`majorityRationalizable_of_fintype`).

McGarvey's theorem is printed without the hypothesis, used in its proof, that `X` is finite. It is
false on every infinite `X` (`mcgarvey_infinite_false`), so finiteness is exactly the right
hypothesis (`mcgarvey_iff_finite`). The size of the group in the book's proof is confirmed
(`mcgarvey_theorem_size`).
-/

namespace CE.SocialChoice

open CE.Foundations

variable {X N : Type*}

/-! ### The two rules -/

/-- A profile of strict preferences: every agent has a linear order. -/
def IsProfile (P : N → X → X → Prop) : Prop := ∀ i, IsStrictPreference (P i)

open Classical in
/-- The number of agents with `(x, y) ∈ ≽ᵢ`. -/
noncomputable def supportCount [Fintype N] (P : N → X → X → Prop) (x y : X) : ℕ :=
  (Finset.univ.filter fun i => P i x y).card

/-- The majority rule `f_m`, p. 159: `x` is related to `y` when at least half of the agents rank `x`
at least as high as `y`. -/
def MajorityRule [Fintype N] (P : N → X → X → Prop) (x y : X) : Prop :=
  (Fintype.card N : ℝ) / 2 ≤ supportCount P x y

/-- The unanimity rule `f_u`, p. 159: `x` is related to `y` when some agent ranks `x` at least as
high as `y`. -/
def UnanimityRule (P : N → X → X → Prop) (x y : X) : Prop := ∃ i, P i x y

/-- `R` is the image under the majority rule of a profile of `n` strict preferences, p. 161. -/
def NMajorityRationalizable (n : ℕ) (R : X → X → Prop) : Prop :=
  ∃ P : Fin n → X → X → Prop, IsProfile P ∧ ∀ x y, R x y ↔ MajorityRule P x y

/-- `R` is the image under the unanimity rule of a profile of `n` strict preferences, p. 160. -/
def NUnanimityRationalizable (n : ℕ) (R : X → X → Prop) : Prop :=
  ∃ P : Fin n → X → X → Prop, IsProfile P ∧ ∀ x y, R x y ↔ UnanimityRule P x y

/-- `R` is majority rationalizable, p. 159: by some finite group of agents. -/
def MajorityRationalizable (R : X → X → Prop) : Prop := ∃ n, NMajorityRationalizable n R

/-- `R` is unanimity rationalizable (Pareto rationalizable), p. 159: by some finite group. -/
def UnanimityRationalizable (R : X → X → Prop) : Prop := ∃ n, NUnanimityRationalizable n R

/-- The majority rule in whole numbers. -/
theorem majorityRule_iff [Fintype N] {P : N → X → X → Prop} {x y : X} :
    MajorityRule P x y ↔ Fintype.card N ≤ 2 * supportCount P x y := by
  unfold MajorityRule
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact_mod_cast Iff.rfl

theorem supportCount_self [Fintype N] {P : N → X → X → Prop} (hP : IsProfile P) (x : X) :
    supportCount P x x = Fintype.card N := by
  classical
  unfold supportCount
  rw [Finset.filter_true_of_mem fun i _ => claim_1_1_complete_reflexive (hP i).complete x,
    Finset.card_univ]

/-- Between two distinct alternatives every agent takes exactly one side. -/
theorem supportCount_add [Fintype N] {P : N → X → X → Prop} (hP : IsProfile P) {x y : X}
    (hne : x ≠ y) : supportCount P x y + supportCount P y x = Fintype.card N := by
  classical
  unfold supportCount
  have h : (Finset.univ.filter fun i => P i y x) = Finset.univ.filter fun i => ¬ P i x y :=
    Finset.filter_congr fun i _ => ⟨fun h h' => (hP i).antisymm x y hne h' h,
      fun h => ((hP i).complete x y).resolve_left h⟩
  rw [h, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- The majority rule takes values in the complete relations `C(X)`, p. 159; a group without agents
is allowed. -/
theorem claim_11_1_majority_complete [Fintype N] {P : N → X → X → Prop} (hP : IsProfile P) :
    CompleteRel (MajorityRule P) := by
  intro x y
  simp only [majorityRule_iff]
  rcases eq_or_ne x y with rfl | hne
  · rw [supportCount_self hP]
    lia
  · have := supportCount_add hP hne
    lia

/-- The unanimity rule takes values in `C(X)`, p. 159, when there is at least one agent. -/
theorem claim_11_1_unanimity_complete [Nonempty N] {P : N → X → X → Prop} (hP : IsProfile P) :
    CompleteRel (UnanimityRule P) := by
  intro x y
  obtain ⟨i⟩ := ‹Nonempty N›
  exact ((hP i).complete x y).imp (fun h => ⟨i, h⟩) fun h => ⟨i, h⟩

/-- For a group without agents the unanimity rule returns the empty relation, which is not in
`C(X)`. The book's finite set of agents has to be nonempty for this rule. -/
theorem claim_11_1_unanimity_needs_agent [IsEmpty N] [Nonempty X] (P : N → X → X → Prop) :
    ¬ CompleteRel (UnanimityRule P) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  rcases h x x with ⟨i, -⟩ | ⟨i, -⟩ <;> exact isEmptyElim i

/-- Under the majority rule `x ≻ y` iff a strict majority strictly prefers `x` to `y`, p. 159. -/
theorem claim_11_1_majority_strict [Fintype N] {P : N → X → X → Prop} (hP : IsProfile P)
    (x y : X) : StrictPart (MajorityRule P) x y ↔
      (Fintype.card N : ℝ) / 2 < supportCount (fun i => StrictPart (P i)) x y := by
  classical
  have h : (Fintype.card N : ℝ) / 2 < supportCount (fun i => StrictPart (P i)) x y ↔
      Fintype.card N < 2 * supportCount (fun i => StrictPart (P i)) x y := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact_mod_cast Iff.rfl
  rw [h, (claim_11_1_majority_complete hP).strictPart_iff, majorityRule_iff, not_le]
  rcases eq_or_ne x y with rfl | hne
  · have e : supportCount (fun i => StrictPart (P i)) x x = 0 := by
      unfold supportCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ => strictPart_irrefl x
    rw [supportCount_self hP, e]
    lia
  · have e : supportCount (fun i => StrictPart (P i)) x y = supportCount P x y := by
      unfold supportCount
      exact congrArg Finset.card (Finset.filter_congr fun i _ =>
        ⟨fun h => h.1, (hP i).strict_of_ne hne⟩)
    have := supportCount_add hP hne
    rw [e]
    lia

/-- Under the unanimity rule `x ≻ y` iff all agents strictly prefer `x` to `y`, p. 159. -/
theorem claim_11_1_unanimity_strict [Nonempty N] {P : N → X → X → Prop} (hP : IsProfile P)
    (x y : X) : StrictPart (UnanimityRule P) x y ↔ ∀ i, StrictPart (P i) x y := by
  rw [(claim_11_1_unanimity_complete hP).strictPart_iff]
  unfold UnanimityRule
  push Not
  exact forall_congr' fun i => (hP i).complete.strictPart_iff.symm

/-- If a group is split evenly on two distinct alternatives its size is even: with an odd number of
agents the majority rule never declares distinct alternatives indifferent. -/
theorem majority_indiff_even [Fintype N] {P : N → X → X → Prop} (hP : IsProfile P) {x y : X}
    (hne : x ≠ y) (h : IndiffPart (MajorityRule P) x y) : Even (Fintype.card N) := by
  obtain ⟨h1, h2⟩ := h
  rw [majorityRule_iff] at h1 h2
  have := supportCount_add hP hne
  exact ⟨supportCount P x y, by lia⟩

open Classical in
/-- Between two alternatives the majority rule is the functional `majorityVoting` of Mas-Colell,
Whinston and Green (p. 791), where an agent votes `1` for `x` and `-1` for `y`. -/
theorem majorityRule_iff_majorityVoting [Fintype N] {P : N → X → X → Prop} {x y : X} :
    MajorityRule P x y ↔
      0 ≤ MWG.SocialChoice.majorityVoting fun i => if P i x y then 1 else -1 := by
  have h : ∑ i, (if P i x y then (1 : ℤ) else -1) = 2 * supportCount P x y - Fintype.card N := by
    have e : ∀ i, (if P i x y then (1 : ℤ) else -1) = 2 * (if P i x y then 1 else 0) - 1 := by
      intro i
      split_ifs <;> norm_num
    unfold supportCount
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.card_filter]
    simp
  rw [majorityRule_iff, MWG.SocialChoice.majorityVoting, h, Int.sign_nonneg_iff]
  lia

/-! ### The names of the agents do not matter -/

theorem supportCount_equiv {M : Type*} [Fintype N] [Fintype M] (e : M ≃ N)
    (P : N → X → X → Prop) (x y : X) :
    supportCount (fun i => P (e i)) x y = supportCount P x y := by
  classical
  unfold supportCount
  refine Finset.card_equiv e fun i => ?_
  simp

/-- Any finite set of agents may be used, of whatever type. -/
theorem nMajorityRationalizable_of_fintype [Fintype N] {R : X → X → Prop} {P : N → X → X → Prop}
    (hP : IsProfile P) (h : ∀ x y, R x y ↔ MajorityRule P x y) :
    NMajorityRationalizable (Fintype.card N) R := by
  let e := (Fintype.equivFin N).symm
  refine ⟨fun i => P (e i), fun i => hP _, fun x y => ?_⟩
  rw [h, majorityRule_iff, majorityRule_iff, supportCount_equiv, Fintype.card_fin]

theorem majorityRationalizable_of_fintype [Fintype N] {R : X → X → Prop}
    {P : N → X → X → Prop} (hP : IsProfile P) (h : ∀ x y, R x y ↔ MajorityRule P x y) :
    MajorityRationalizable R := ⟨_, nMajorityRationalizable_of_fintype hP h⟩

theorem nUnanimityRationalizable_of_fintype [Fintype N] {R : X → X → Prop}
    {P : N → X → X → Prop} (hP : IsProfile P) (h : ∀ x y, R x y ↔ UnanimityRule P x y) :
    NUnanimityRationalizable (Fintype.card N) R := by
  let e := (Fintype.equivFin N).symm
  refine ⟨fun i => P (e i), fun i => hP _, fun x y => (h x y).trans ?_⟩
  exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩

/-! ### Linear orders from scores -/

/-- An injective real-valued score gives a linear order. -/
theorem isStrictPreference_of_score {α : Type*} [LinearOrder α] {s : X → α}
    (hs : Function.Injective s) : IsStrictPreference fun a b => s b ≤ s a :=
  ⟨fun a b => le_total (s b) (s a), fun _ _ _ h h' => h'.trans h,
    fun _ _ hne h h' => hne (hs (le_antisymm h' h))⟩

/-- On every set there are two exactly opposed linear orders. -/
theorem exists_opposed_orders (X : Type*) : ∃ L : X → X → Prop,
    IsStrictPreference L ∧ IsStrictPreference fun x y => L y x := by
  obtain ⟨L, hL, -⟩ := theorem_1_4 (R := fun x y : X => x = y)
    ⟨fun _ => rfl, fun _ _ _ h h' => h.trans h', fun _ _ hne h => absurd h hne⟩
  exact ⟨L, hL, fun x y => hL.complete y x, fun x y z h h' => hL.trans z y x h' h,
    fun x y hne h h' => hL.antisymm x y hne h' h⟩

/-- Two agents with exactly opposed preferences produce complete indifference, p. 159. -/
theorem claim_11_1_opposed (X : Type*) :
    NMajorityRationalizable 2 (fun _ _ : X => True) := by
  classical
  obtain ⟨L, hL, hL'⟩ := exists_opposed_orders X
  refine ⟨![L, fun x y => L y x], fun i => ?_, fun x y => ?_⟩
  · fin_cases i
    · exact hL
    · exact hL'
  · rw [majorityRule_iff, true_iff]
    unfold supportCount
    rw [Finset.card_filter, Fin.sum_univ_two, Fintype.card_fin]
    rcases hL.complete x y with h | h
    · simp [h]
    · simp [h]

/-! ### McGarvey's theorem -/

/-- The score of the first agent of the pair `(x, y)`: `x`, then `y`, then the others by decreasing
index. -/
def mcgarveyTop {m : ℕ} [DecidableEq X] (e : X → Fin m) (x y a : X) : ℤ :=
  if a = x then m + 1 else if a = y then m else (e a).val

/-- The score of the second agent of the pair `(x, y)`: the others by increasing index, then `x`,
then `y`. -/
def mcgarveyBottom {m : ℕ} [DecidableEq X] (e : X → Fin m) (x y a : X) : ℤ :=
  if a = x then -1 else if a = y then -2 else (m : ℤ) - (e a).val

theorem mcgarveyTop_injective {m : ℕ} [DecidableEq X] {e : X → Fin m}
    (he : Function.Injective e) (x y : X) : Function.Injective (mcgarveyTop e x y) := by
  intro a b h
  have ha := (e a).isLt
  have hb := (e b).isLt
  unfold mcgarveyTop at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
    | (subst_vars; rfl)
    | (exfalso; lia)
    | exact he (Fin.ext (by exact_mod_cast h))

theorem mcgarveyBottom_injective {m : ℕ} [DecidableEq X] {e : X → Fin m}
    (he : Function.Injective e) (x y : X) : Function.Injective (mcgarveyBottom e x y) := by
  intro a b h
  have ha := (e a).isLt
  have hb := (e b).isLt
  unfold mcgarveyBottom at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
    | (subst_vars; rfl)
    | (exfalso; lia)
    | exact he (Fin.ext (by lia))

/-- The two agents of the pair `(x, y)` disagree about every pair other than `(x, y)`, on which they
agree. -/
theorem mcgarvey_pair_count {m : ℕ} [DecidableEq X] {e : X → Fin m}
    (he : Function.Injective e) {x y a b : X} (hxy : x ≠ y) (hab : a ≠ b) :
    ((if mcgarveyTop e x y b ≤ mcgarveyTop e x y a then 1 else 0) +
      if mcgarveyBottom e x y b ≤ mcgarveyBottom e x y a then 1 else 0) +
        (if (x, y) = (b, a) then 1 else 0) = 1 + if (x, y) = (a, b) then 1 else 0 := by
  have ha := (e a).isLt
  have hb := (e b).isLt
  have hne : (e a).val ≠ (e b).val := fun h => hab (he (Fin.ext h))
  unfold mcgarveyTop mcgarveyBottom
  simp only [Prod.mk.injEq]
  by_cases h1 : a = x <;> by_cases h2 : b = x <;> by_cases h3 : a = y <;> by_cases h4 : b = y <;>
    first
    | (exfalso; subst_vars; tauto)
    | (simp only [h1, h2, h3, h4, eq_comm, ↓reduceIte, and_true, true_and]
       split_ifs <;> first | rfl | (exfalso; lia))

/-- **McGarvey's theorem**, with the number of agents of the book's proof (pp. 159-160): two agents
for every pair with `x ≻₀ y`. -/
theorem mcgarvey_theorem_size [Finite X] {R : X → X → Prop} (hR : CompleteRel R) :
    NMajorityRationalizable (2 * Nat.card {p : X × X // StrictPart R p.1 p.2}) R := by
  classical
  cases nonempty_fintype X
  let e := Fintype.equivFin X
  let S := {p : X × X // StrictPart R p.1 p.2}
  let s : S × Bool → X → ℤ := fun q => if q.2 then mcgarveyTop e q.1.1.1 q.1.1.2 else
    mcgarveyBottom e q.1.1.1 q.1.1.2
  have hs : ∀ q, Function.Injective (s q) := by
    rintro ⟨q, _ | _⟩
    · exact mcgarveyBottom_injective e.injective _ _
    · exact mcgarveyTop_injective e.injective _ _
  have hcard : Fintype.card (S × Bool) = 2 * Nat.card S := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm, Nat.card_eq_fintype_card]
  have hP : IsProfile fun (q : S × Bool) a b => s q b ≤ s q a :=
    fun q => isStrictPreference_of_score (hs q)
  have key := nMajorityRationalizable_of_fintype (R := R) hP
  rw [hcard] at key
  refine key fun a b => ?_
  rw [majorityRule_iff]
  rcases eq_or_ne a b with rfl | hab
  · rw [supportCount_self hP]
    exact ⟨fun _ => by lia, fun _ => claim_1_1_complete_reflexive hR a⟩
  have hind : ∀ c d : X, ∑ p : S, (if p.1 = (c, d) then 1 else 0) =
      if StrictPart R c d then 1 else 0 := by
    intro c d
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨(c, d), h⟩ : S)]
      · simp
      · intro p _ hp
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        exact fun h' => hp (Subtype.ext h')
      · simp
    · refine Finset.sum_eq_zero fun p _ => ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro h'
      have := p.2
      rw [h'] at this
      exact h this
  have hne : ∀ p : S, p.1.1 ≠ p.1.2 := by
    rintro ⟨⟨u, v⟩, hp⟩ h
    simp only at h
    subst h
    exact hp.2 hp.1
  have hcount : supportCount (fun (q : S × Bool) a b => s q b ≤ s q a) a b +
      (if StrictPart R b a then 1 else 0) =
        Nat.card S + if StrictPart R a b then 1 else 0 := by
    unfold supportCount
    rw [Finset.card_filter, Fintype.sum_prod_type, ← hind b a, ← hind a b,
      ← Finset.sum_add_distrib, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_bool]
    convert mcgarvey_pair_count e.injective (hne p) hab <;> simp [s]
  rw [hcard]
  by_cases h1 : StrictPart R b a
  · have h2 : ¬ StrictPart R a b := strictPart_asymm _ _ h1
    simp only [h1, h2, ↓reduceIte] at hcount
    exact ⟨fun h => absurd h h1.2, fun h => by lia⟩
  · simp only [h1, ↓reduceIte] at hcount
    exact ⟨fun _ => by lia, fun _ => hR.not_strictPart_iff.1 h1⟩

/-- **McGarvey's theorem** (Chambers-Echenique, p. 159): every complete binary relation on a finite
set is the majority relation of some nonempty finite group of agents with strict preferences. -/
theorem mcgarvey_theorem [Finite X] {R : X → X → Prop} (hR : CompleteRel R) :
    ∃ n, 0 < n ∧ NMajorityRationalizable n R := by
  rcases Nat.eq_zero_or_pos (Nat.card {p : X × X // StrictPart R p.1 p.2}) with h | h
  · refine ⟨2, by norm_num, ?_⟩
    have hall : R = fun _ _ => True := by
      funext x y
      refine eq_true (hR.not_strictPart_iff.1 fun hs => ?_)
      have : 0 < Nat.card {p : X × X // StrictPart R p.1 p.2} :=
        Nat.card_pos_iff.2 ⟨⟨⟨(y, x), hs⟩⟩, inferInstance⟩
      lia
    rw [hall]
    exact claim_11_1_opposed X
  · exact ⟨_, by lia, mcgarvey_theorem_size hR⟩

/-- McGarvey's theorem in the words of p. 159. -/
theorem mcgarvey_theorem_rationalizable [Finite X] {R : X → X → Prop} (hR : CompleteRel R) :
    MajorityRationalizable R :=
  let ⟨n, _, h⟩ := mcgarvey_theorem hR
  ⟨n, h⟩

/-- The remark after the theorem, p. 159: majority rule stays untestable when only some comparisons
are observed. Every binary relation on a finite set, complete or not, is extended, weak and strict
comparisons alike, by the majority relation of some group. -/
theorem claim_11_1_incomplete [Finite X] (R : X → X → Prop) :
    ∃ (n : ℕ) (P : Fin n → X → X → Prop), 0 < n ∧ IsProfile P ∧ IsExtension (MajorityRule P) R := by
  have hc : CompleteRel fun x y => ¬ StrictPart R y x := fun x y => by
    by_contra h
    push Not at h
    exact strictPart_asymm _ _ h.1 h.2
  obtain ⟨n, hn, P, hP, h⟩ := mcgarvey_theorem hc
  refine ⟨n, P, hn, hP, fun x y hxy => (h x y).1 fun hs => hs.2 hxy, fun x y hxy => ?_⟩
  exact ⟨(h x y).1 fun hs => hs.2 hxy.1, fun h' => (h y x).2 h' hxy⟩

/-! ### Infinite sets of alternatives -/

/-- A rationalization restricts to a smaller set of alternatives. -/
theorem NMajorityRationalizable.comap {Y : Type*} {R : X → X → Prop} {n : ℕ}
    (h : NMajorityRationalizable n R) {e : Y → X} (he : Function.Injective e) :
    NMajorityRationalizable n fun a b => R (e a) (e b) := by
  obtain ⟨P, hP, h⟩ := h
  refine ⟨fun i a b => P i (e a) (e b), fun i => ⟨fun a b => (hP i).complete _ _,
    fun a b c => (hP i).trans _ _ _, fun a b hab => (hP i).antisymm _ _ (he.ne hab)⟩,
    fun a b => h _ _⟩

/-- A complete relation on a subset extends to a complete relation on the whole set without any new
strict comparison. -/
theorem exists_complete_extension {Y : Type*} {R : Y → Y → Prop} (hR : CompleteRel R) {e : Y → X}
    (he : Function.Injective e) :
    ∃ R' : X → X → Prop, CompleteRel R' ∧ (∀ a b, R' (e a) (e b) ↔ R a b) ∧
      ∀ u v, StrictPart R' u v → ∃ a b, u = e a ∧ v = e b ∧ StrictPart R a b := by
  have hc : CompleteRel fun u v => ∀ a b, u = e a → v = e b → R a b := fun u v => by
    by_contra h
    push Not at h
    obtain ⟨⟨a, b, rfl, rfl, h1⟩, c, d, hc, hd, h2⟩ := h
    rw [← he hc, ← he hd] at h2
    exact (hR a b).elim h1 h2
  refine ⟨_, hc, fun a b =>
    ⟨fun h => h a b rfl rfl, fun h c d hc hd => he hc ▸ he hd ▸ h⟩, fun u v h => ?_⟩
  have h' := h.2
  push Not at h'
  obtain ⟨b, a, rfl, rfl, hba⟩ := h'
  exact ⟨a, b, rfl, rfl, hR.strictPart_iff.2 hba⟩

/-- The relation used on infinite sets: a number `k` beats a finite set `S` of numbers when `k ∈ S`
and loses otherwise; all other comparisons are ties. -/
def membershipRel : ℕ ⊕ Finset ℕ → ℕ ⊕ Finset ℕ → Prop
  | Sum.inl k, Sum.inr S => k ∈ S
  | Sum.inr S, Sum.inl k => k ∉ S
  | Sum.inl _, Sum.inl _ => True
  | Sum.inr _, Sum.inr _ => True

theorem membershipRel_complete : CompleteRel membershipRel := by
  rintro (k | S) (l | T)
  · exact Or.inl trivial
  · exact Classical.em (k ∈ T)
  · exact (Classical.em (l ∈ S)).symm
  · exact Or.inl trivial

/-- Two upper sets of a linear order with equally many members of a finite set `A` contain the same
members of `A`. -/
theorem upperSet_eq_of_card {Y : Type*} {L : Y → Y → Prop} (hL : IsStrictPreference L)
    {A U V : Finset Y} (hU : ∀ a ∈ U, ∀ b ∈ A, L b a → b ∈ U)
    (hV : ∀ a ∈ V, ∀ b ∈ A, L b a → b ∈ V) (hUA : U ⊆ A) (hVA : V ⊆ A) (hc : U.card = V.card) :
    U = V := by
  by_cases h : U ⊆ V
  · exact Finset.eq_of_subset_of_card_le h hc.ge
  · obtain ⟨a, haU, haV⟩ := Finset.not_subset.1 h
    refine (Finset.eq_of_subset_of_card_le (fun b hb => ?_) hc.le).symm
    refine hU a haU b (hVA hb) ((hL.complete b a).resolve_right fun hab => ?_)
    exact haV (hV b hb a (hUA haU) hab)

/-- `n` linear orders realise at most `(m + 1)ⁿ` majority patterns of a further alternative against
`m` given ones, whereas `membershipRel` has `2ᵐ` patterns. -/
theorem membershipRel_bound {n : ℕ} (h : NMajorityRationalizable n membershipRel) (m : ℕ) :
    2 ^ m ≤ (m + 1) ^ n := by
  classical
  obtain ⟨P, hP, h⟩ := h
  let U : Fin n → Finset ℕ → Finset ℕ := fun i S =>
    (Finset.range m).filter fun k => P i (Sum.inl k) (Sum.inr S)
  have hUcard : ∀ i S, (U i S).card < m + 1 := fun i S =>
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_range m).le)
  let g : Finset ℕ → Fin n → Fin (m + 1) := fun S i => ⟨(U i S).card, hUcard i S⟩
  have hg : Set.InjOn g ((Finset.range m).powerset : Finset (Finset ℕ)) := by
    intro S hS T hT hST
    have hU : ∀ i, U i S = U i T := by
      intro i
      have hL : IsStrictPreference fun a b : ℕ => P i (Sum.inl a) (Sum.inl b) :=
        ⟨fun a b => (hP i).complete _ _, fun a b c => (hP i).trans _ _ _,
          fun a b hab => (hP i).antisymm _ _ (Sum.inl_injective.ne hab)⟩
      have hup : ∀ Z, ∀ a ∈ U i Z, ∀ b ∈ Finset.range m, P i (Sum.inl b) (Sum.inl a) →
          b ∈ U i Z := fun Z a ha b hb hba =>
        Finset.mem_filter.2 ⟨hb, (hP i).trans _ _ _ hba (Finset.mem_filter.1 ha).2⟩
      exact upperSet_eq_of_card hL (hup S) (hup T) (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (congrArg Fin.val (congrFun hST i))
    have hmem : ∀ k ∈ Finset.range m, (k ∈ S ↔ k ∈ T) := by
      intro k hk
      have h1 := h (Sum.inl k) (Sum.inr S)
      have h2 := h (Sum.inl k) (Sum.inr T)
      have e : supportCount P (Sum.inl k) (Sum.inr S) =
          supportCount P (Sum.inl k) (Sum.inr T) := by
        unfold supportCount
        refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
        have := Finset.ext_iff.1 (hU i) k
        simpa [U, Finset.mem_range.1 hk] using this
      rw [majorityRule_iff, e, ← majorityRule_iff] at h1
      exact h1.trans h2.symm
    ext k
    constructor
    · exact fun hk => (hmem k (Finset.mem_powerset.1 (Finset.mem_coe.1 hS) hk)).1 hk
    · exact fun hk => (hmem k (Finset.mem_powerset.1 (Finset.mem_coe.1 hT) hk)).2 hk
  have := Finset.card_le_card_of_injOn (t := Finset.univ) g (fun _ _ => Finset.mem_univ _) hg
  simpa using this

/-- No finite number of agents produces `membershipRel` by majority rule. -/
theorem membershipRel_not_majorityRationalizable : ¬ MajorityRationalizable membershipRel := by
  rintro ⟨n, h⟩
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt n
    (by norm_num : (1 : ℝ) < 2)).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨m, hm⟩ := (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists
  have hb : ((2 : ℝ) ^ m) ≤ ((m + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast membershipRel_bound h m
  simp only [Function.comp_apply] at hm
  rw [div_lt_iff₀ (by positivity), pow_succ] at hm
  linarith

/-- **McGarvey's theorem fails on every infinite set** (p. 159, as printed): some complete binary
relation is not majority rationalizable. -/
theorem mcgarvey_infinite_false (X : Type*) [Infinite X] :
    ∃ R : X → X → Prop, CompleteRel R ∧ ¬ MajorityRationalizable R := by
  let e : ℕ ⊕ Finset ℕ → X := fun a => Infinite.natEmbedding X (Encodable.encode a)
  have he : Function.Injective e :=
    (Infinite.natEmbedding X).injective.comp Encodable.encode_injective
  obtain ⟨R, hR, h, -⟩ := exists_complete_extension membershipRel_complete he
  refine ⟨R, hR, fun ⟨n, hn⟩ => membershipRel_not_majorityRationalizable ⟨n, ?_⟩⟩
  have := hn.comap he
  simpa only [h] using this

/-- McGarvey's theorem holds for `X` iff `X` is finite. -/
theorem mcgarvey_iff_finite (X : Type*) :
    (∀ R : X → X → Prop, CompleteRel R → MajorityRationalizable R) ↔ Finite X := by
  constructor
  · intro h
    by_contra hf
    have := not_finite_iff_infinite.1 hf
    obtain ⟨R, hR, hn⟩ := mcgarvey_infinite_false X
    exact hn (h R hR)
  · exact fun _ R hR => mcgarvey_theorem_rationalizable hR

/-! ### Condorcet's paradox -/

/-- **Condorcet's paradox**, p. 158: three agents with strict preferences over three alternatives
whose majority relation is a cycle. -/
theorem claim_11_1_condorcet :
    ∃ P : Fin 3 → Fin 3 → Fin 3 → Prop, IsProfile P ∧
      ∀ x : Fin 3, StrictPart (MajorityRule P) x (x + 1) := by
  have key : ∀ x : Fin 3, 2 * (∑ i : Fin 3, if x + 1 + i ≤ x + i then 1 else 0) < 3 := by decide
  have hinj : ∀ i : Fin 3, Function.Injective fun x : Fin 3 => x + i :=
    fun i => add_left_injective i
  have hP : IsProfile fun (i x y : Fin 3) => x + i ≤ y + i := fun i =>
    ⟨fun x y => le_total _ _, fun _ _ _ h h' => le_trans h h',
      fun x y hne h h' => hne (hinj i (le_antisymm h h'))⟩
  refine ⟨_, hP, fun x => ?_⟩
  rw [(claim_11_1_majority_complete hP).strictPart_iff, majorityRule_iff, not_le]
  unfold supportCount
  rw [Finset.card_filter, Fintype.card_fin]
  convert key x

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Unanimity rationalization

Chambers and Echenique, *Revealed Preference Theory*, §11.1, pp. 160-161: Theorem 11.2 (a complete
relation is unanimity rationalizable iff it is quasitransitive) and Theorem 11.3 (Dushnik and
Miller: two agents suffice iff, moreover, the indifference part is oriented by a partial order).

Theorem 11.2 needs a finite set of alternatives, as does McGarvey's theorem: on every infinite set
some quasitransitive complete relation is not unanimity rationalizable
(`theorem_11_2_infinite_false`, `theorem_11_2_iff_finite`). Theorem 11.3 holds on every set.

The relation used for the failure is the crown: `inl i` is strictly above `inr j` for `i ≠ j` and
everything else is a tie. With `m` pairs it cannot be produced by fewer than `m` agents
(`crownRel_card_le`), so there is no bound on the size of the group that Theorem 11.2 requires.
-/

namespace CE.SocialChoice

open CE.Foundations

variable {X : Type*}

/-! ### Theorem 11.2 -/

/-- The easy half of Theorem 11.2, on any set: a unanimity relation is quasitransitive. -/
theorem NUnanimityRationalizable.quasitransitive {n : ℕ} {R : X → X → Prop}
    (h : NUnanimityRationalizable n R) : Quasitransitive R := by
  obtain ⟨P, hP, h⟩ := h
  obtain rfl : R = UnanimityRule P := by
    funext x y
    exact propext (h x y)
  intro x y z hxy hyz
  obtain ⟨i, -⟩ := hxy.1
  have : Nonempty (Fin n) := ⟨i⟩
  rw [claim_11_1_unanimity_strict hP] at hxy hyz ⊢
  exact fun j => (hP j).trans.quasitransitive _ _ _ (hxy j) (hyz j)

/-- The step left out on p. 160. If `x` and `y` are unranked by `≻₀`, the transitive closure of
`≻₀ ∪ = ∪ {(x, y)}` is a partial order. Transitivity is immediate and antisymmetry needs the
argument; the book says the opposite. -/
theorem claim_11_2_closure {R : X → X → Prop} (hq : Quasitransitive R) {x y : X}
    (hyx : ¬ StrictPart R y x) :
    IsPartialOrderRel
      (Relation.TransGen fun a b => StrictPart R a b ∨ a = b ∨ (a = x ∧ b = y)) := by
  let W : X → X → Prop := fun a b => StrictPart R a b ∨ a = b
  have hW : ∀ {a b c}, W a b → W b c → W a c := by
    rintro a b c (h | rfl) (h' | rfl)
    · exact Or.inl (hq _ _ _ h h')
    · exact Or.inl h
    · exact Or.inl h'
    · exact Or.inr rfl
  have hWW : ∀ {a b}, W a b → W b a → a = b := by
    rintro a b (h | rfl) h'
    · exact h'.elim (fun h' => absurd h' (strictPart_asymm _ _ h)) Eq.symm
    · rfl
  have hWyx : W y x → x = y := fun h => h.elim (fun h => absurd h hyx) Eq.symm
  have key : ∀ {a b}, Relation.TransGen
      (fun a b => StrictPart R a b ∨ a = b ∨ (a = x ∧ b = y)) a b → W a b ∨ (W a x ∧ W y b) := by
    intro a b h
    have step : ∀ {a b}, (StrictPart R a b ∨ a = b ∨ (a = x ∧ b = y)) →
        W a b ∨ (W a x ∧ W y b) := by
      rintro a b (h | h | ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨Or.inr rfl, Or.inr rfl⟩
    induction h with
    | single h => exact step h
    | tail _ h ih =>
      rcases ih with h1 | ⟨h1, h2⟩ <;> rcases step h with h3 | ⟨h3, h4⟩
      · exact Or.inl (hW h1 h3)
      · exact Or.inr ⟨hW h1 h3, h4⟩
      · exact Or.inr ⟨h1, hW h2 h3⟩
      · exact Or.inr ⟨h1, h4⟩
  refine ⟨fun a => Relation.TransGen.single (Or.inr (Or.inl rfl)),
    claim_1_3_transGen_transitive _, fun a b hne h h' => hne ?_⟩
  rcases key h with h1 | ⟨h1, h2⟩ <;> rcases key h' with h3 | ⟨h3, h4⟩
  · exact hWW h1 h3
  · obtain rfl := hWyx (hW h4 (hW h1 h3))
    exact hWW h1 (hW h3 h4)
  · obtain rfl := hWyx (hW h2 (hW h3 h1))
    exact hWW (hW h1 h2) h3
  · obtain rfl := hWyx (hW h2 h3)
    exact hWW (hW h1 h2) (hW h3 h4)

/-- If `y ≻₀ x` fails, some linear order extends `≻₀` and ranks `x` at least as high as `y`. -/
theorem exists_linear_extension {R : X → X → Prop} (hq : Quasitransitive R) {x y : X}
    (hyx : ¬ StrictPart R y x) : ∃ L : X → X → Prop, IsStrictPreference L ∧
      (∀ a b, StrictPart R a b → StrictPart L a b) ∧ L x y := by
  obtain ⟨L, hL, he⟩ := theorem_1_4 (claim_11_2_closure hq hyx)
  refine ⟨L, hL, fun a b h => hL.strict_of_ne ?_ (he.1 a b (Relation.TransGen.single (Or.inl h))),
    he.1 x y (Relation.TransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  rintro rfl
  exact strictPart_irrefl _ h

/-- The construction in the proof of Theorem 11.2 for a set `T` of unranked pairs that contains all
unranked pairs of distinct alternatives and is nonempty when `X` is: two agents for each pair. -/
theorem nUnanimityRationalizable_of_pairs [Finite X] {R : X → X → Prop} (hR : CompleteRel R)
    (hq : Quasitransitive R) (T : X × X → Prop)
    (hT : ∀ p, T p → ¬ StrictPart R p.1 p.2 ∧ ¬ StrictPart R p.2 p.1)
    (hT' : ∀ x y, x ≠ y → ¬ StrictPart R x y → ¬ StrictPart R y x → T (x, y))
    (hne : Nonempty X → ∃ p, T p) :
    NUnanimityRationalizable (2 * Nat.card {p : X × X // T p}) R := by
  classical
  cases nonempty_fintype X
  choose L hL hLs hLp using fun p : {p : X × X // T p} =>
    exists_linear_extension hq (hT p.1 p.2).2
  choose L' hL' hLs' hLp' using fun p : {p : X × X // T p} =>
    exists_linear_extension hq (hT p.1 p.2).1
  let P : {p : X × X // T p} × Bool → X → X → Prop := fun q => if q.2 then L q.1 else L' q.1
  have hP : IsProfile P := by
    rintro ⟨q, _ | _⟩
    · exact hL' q
    · exact hL q
  have hPs : ∀ q a b, StrictPart R a b → StrictPart (P q) a b := by
    rintro ⟨q, _ | _⟩
    · exact hLs' q
    · exact hLs q
  have key := nUnanimityRationalizable_of_fintype (R := R) hP
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm, ← Nat.card_eq_fintype_card] at key
  refine key fun a b => ⟨fun h => ?_, fun ⟨q, hqab⟩ => ?_⟩
  · by_cases hs : StrictPart R a b
    · obtain ⟨p, hp⟩ := hne ⟨a⟩
      exact ⟨(⟨p, hp⟩, true), (hPs _ a b hs).1⟩
    · rcases eq_or_ne a b with rfl | hab
      · obtain ⟨p, hp⟩ := hne ⟨a⟩
        exact ⟨(⟨p, hp⟩, true), claim_1_1_complete_reflexive (hP _).complete a⟩
      · exact ⟨(⟨(a, b), hT' a b hab hs fun h' => h'.2 h⟩, true), hLp _⟩
  · by_contra h
    exact (hPs q b a (hR.strictPart_iff.2 h)).2 hqab

/-- **Theorem 11.2** with the size of the group of the book's proof, p. 160: two agents for every
ordered pair that `≻₀` leaves unranked, the pairs `(x, x)` included. -/
theorem theorem_11_2_size [Finite X] {R : X → X → Prop} (hR : CompleteRel R)
    (hq : Quasitransitive R) : NUnanimityRationalizable
      (2 * Nat.card {p : X × X // ¬ StrictPart R p.1 p.2 ∧ ¬ StrictPart R p.2 p.1}) R :=
  nUnanimityRationalizable_of_pairs hR hq _ (fun _ h => h) (fun _ _ _ h h' => ⟨h, h'⟩)
    fun ⟨x⟩ => ⟨(x, x), strictPart_irrefl x, strictPart_irrefl x⟩

/-- The pairs `(x, x)` may be left out of the count when some two distinct alternatives are
unranked. -/
theorem theorem_11_2_size_distinct [Finite X] {R : X → X → Prop} (hR : CompleteRel R)
    (hq : Quasitransitive R) (hne : ∃ x y, x ≠ y ∧ IndiffPart R x y) : NUnanimityRationalizable
      (2 * Nat.card {p : X × X // p.1 ≠ p.2 ∧ IndiffPart R p.1 p.2}) R := by
  refine nUnanimityRationalizable_of_pairs hR hq _
    (fun _ h => ⟨fun h' => h'.2 h.2.2, fun h' => h'.2 h.2.1⟩)
    (fun x y hxy h h' => ⟨hxy, hR.not_strictPart_iff.1 h', hR.not_strictPart_iff.1 h⟩) ?_
  obtain ⟨x, y, h⟩ := hne
  exact fun _ => ⟨(x, y), h⟩

/-- When `≻₀` ranks all distinct alternatives there is no unranked pair of distinct ones. The count
without the pairs `(x, x)` is then zero, and a group without agents does not rationalize `≽₀`. -/
theorem claim_11_2_size_distinct_false [Nonempty X] {R : X → X → Prop}
    (hR : IsStrictPreference R) :
    Nat.card {p : X × X // p.1 ≠ p.2 ∧ IndiffPart R p.1 p.2} = 0 ∧
      ¬ NUnanimityRationalizable 0 R := by
  constructor
  · have : IsEmpty {p : X × X // p.1 ≠ p.2 ∧ IndiffPart R p.1 p.2} :=
      ⟨fun p => hR.antisymm _ _ p.2.1 p.2.2.1 p.2.2.2⟩
    exact Nat.card_of_isEmpty
  · rintro ⟨P, -, h⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨i, -⟩ := (h x x).1 (claim_1_1_complete_reflexive hR.complete x)
    exact i.elim0

/-- **Theorem 11.2** (Chambers-Echenique, p. 160): on a finite set a complete relation is unanimity
rationalizable iff it is quasitransitive. -/
theorem theorem_11_2 [Finite X] {R : X → X → Prop} (hR : CompleteRel R) :
    UnanimityRationalizable R ↔ Quasitransitive R :=
  ⟨fun ⟨_, h⟩ => h.quasitransitive, fun h => ⟨_, theorem_11_2_size hR h⟩⟩

/-! ### The number of agents -/

/-- One agent rationalizes exactly the linear orders. -/
theorem nUnanimityRationalizable_one_iff {R : X → X → Prop} :
    NUnanimityRationalizable 1 R ↔ IsStrictPreference R := by
  constructor
  · rintro ⟨P, hP, h⟩
    obtain rfl : R = P 0 := by
      funext x y
      refine propext ((h x y).trans ⟨fun ⟨i, hi⟩ => ?_, fun h => ⟨0, h⟩⟩)
      rwa [Subsingleton.elim i 0] at hi
    exact hP 0
  · exact fun h => ⟨fun _ => R, fun _ => h, fun x y => ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- More agents can always be added, by repeating a preference: `n` agents are also an upper bound,
p. 160. -/
theorem NUnanimityRationalizable.mono {R : X → X → Prop} {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (h : NUnanimityRationalizable n R) : NUnanimityRationalizable m R := by
  obtain ⟨P, hP, h⟩ := h
  refine ⟨fun i => P ⟨min i.val (n - 1), by lia⟩, fun i => hP _, fun x y => (h x y).trans ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.val, i.isLt.trans_le hnm⟩, ?_⟩
    have e : min i.val (n - 1) = i.val := by lia
    simpa only [e] using hi
  · rintro ⟨i, hi⟩
    exact ⟨_, hi⟩

/-! ### The crown -/

/-- The crown over `I`: `inl i` is strictly above `inr j` for `i ≠ j`, all else is a tie. -/
def crownRel {I : Type*} : I ⊕ I → I ⊕ I → Prop
  | Sum.inr j, Sum.inl i => i = j
  | Sum.inl _, Sum.inl _ => True
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inr _ => True

theorem crownRel_complete {I : Type*} : CompleteRel (crownRel (I := I)) := by
  rintro (i | i) (j | j)
  · exact Or.inl trivial
  · exact Or.inl trivial
  · exact Or.inr trivial
  · exact Or.inl trivial

theorem crownRel_strict {I : Type*} {u v : I ⊕ I} (h : StrictPart crownRel u v) :
    ∃ i j, i ≠ j ∧ u = Sum.inl i ∧ v = Sum.inr j := by
  obtain ⟨-, h⟩ := h
  rcases u with i | i <;> rcases v with j | j
  · exact absurd trivial h
  · exact ⟨i, j, h, rfl, rfl⟩
  · exact absurd trivial h
  · exact absurd trivial h

theorem crownRel_quasitransitive {I : Type*} : Quasitransitive (crownRel (I := I)) := by
  intro u v w h h'
  obtain ⟨-, j, -, -, rfl⟩ := crownRel_strict h
  obtain ⟨i, -, -, h, -⟩ := crownRel_strict h'
  exact absurd h (by simp)

/-- In a unanimity rationalization of the crown no agent reverses two of the pairs `(i, i)`. -/
theorem crownRel_injection {I : Type*} {n : ℕ}
    (h : NUnanimityRationalizable n (crownRel (I := I))) :
    ∃ f : I → Fin n, Function.Injective f := by
  obtain ⟨P, hP, h⟩ := h
  have h1 : ∀ i : I, ∃ k, P k (Sum.inr i) (Sum.inl i) := fun i =>
    (h (Sum.inr i) (Sum.inl i)).1 (rfl : i = i)
  choose f hf using h1
  refine ⟨f, fun i j hij => ?_⟩
  by_contra hne
  have h2 : ∀ {a b : I}, a ≠ b → ¬ P (f i) (Sum.inr b) (Sum.inl a) := fun hab hp =>
    hab ((h (Sum.inr _) (Sum.inl _)).2 ⟨_, hp⟩)
  have h3 : P (f i) (Sum.inl j) (Sum.inr i) :=
    ((hP (f i)).complete _ _).resolve_right (h2 (Ne.symm hne))
  have h4 : P (f i) (Sum.inr j) (Sum.inl j) := hij ▸ hf j
  exact h2 hne ((hP (f i)).trans _ _ _ h4 ((hP (f i)).trans _ _ _ h3 (hf i)))

/-- The crown over `m` pairs needs at least `m` agents: the groups in Theorem 11.2 have to be
large, as remarked on p. 160. -/
theorem crownRel_card_le {m n : ℕ} (h : NUnanimityRationalizable n (crownRel (I := Fin m))) :
    m ≤ n := by
  obtain ⟨f, hf⟩ := crownRel_injection h
  simpa using Fintype.card_le_of_injective f hf

/-- **Theorem 11.2 fails on every infinite set** (p. 160, as printed): some complete
quasitransitive relation is not unanimity rationalizable. -/
theorem theorem_11_2_infinite_false (X : Type*) [Infinite X] :
    ∃ R : X → X → Prop, CompleteRel R ∧ Quasitransitive R ∧ ¬ UnanimityRationalizable R := by
  let e : ℕ ⊕ ℕ → X := fun a => Infinite.natEmbedding X (Encodable.encode a)
  have he : Function.Injective e :=
    (Infinite.natEmbedding X).injective.comp Encodable.encode_injective
  obtain ⟨R, hR, h, hs⟩ := exists_complete_extension (crownRel_complete (I := ℕ)) he
  refine ⟨R, hR, fun u v w huv hvw => ?_, ?_⟩
  · obtain ⟨a, b, rfl, rfl, hab⟩ := hs _ _ huv
    obtain ⟨b', c, hb, rfl, hbc⟩ := hs _ _ hvw
    obtain rfl := he hb
    have := crownRel_quasitransitive _ _ _ hab hbc
    exact ⟨(h _ _).2 this.1, fun h' => this.2 ((h _ _).1 h')⟩
  · rintro ⟨n, P, hP, hn⟩
    obtain ⟨f, hf⟩ := crownRel_injection (I := ℕ) (n := n)
      ⟨fun i a b => P i (e a) (e b), fun i => ⟨fun a b => (hP i).complete _ _,
        fun a b c => (hP i).trans _ _ _, fun a b hab => (hP i).antisymm _ _ (he.ne hab)⟩,
        fun a b => (h a b).symm.trans (hn _ _)⟩
    exact not_injective_infinite_finite f hf

/-- Theorem 11.2 holds for `X` iff `X` is finite. -/
theorem theorem_11_2_iff_finite (X : Type*) :
    (∀ R : X → X → Prop, CompleteRel R → (UnanimityRationalizable R ↔ Quasitransitive R)) ↔
      Finite X := by
  constructor
  · intro h
    by_contra hf
    have := not_finite_iff_infinite.1 hf
    obtain ⟨R, hR, hq, hn⟩ := theorem_11_2_infinite_false X
    exact hn ((h R hR).2 hq)
  · exact fun _ R hR => theorem_11_2 hR

/-! ### Theorem 11.3 -/

/-- The linear order built in the proof of Theorem 11.3, p. 161: `≻₀`, completed by `≽*` on the
pairs that `≽₀` leaves indifferent. -/
theorem theorem_11_3_order {R Q : X → X → Prop} (hR : CompleteRel R) (hq : Quasitransitive R)
    (hQ : IsPartialOrderRel Q) (h : ∀ x y, IndiffPart R x y ↔ Q x y ∨ Q y x) :
    IsStrictPreference fun x y => StrictPart R x y ∨ Q x y := by
  have hex : ∀ {x y}, StrictPart R x y → ¬ Q x y ∧ ¬ Q y x := fun {x y} hs => by
    have : ¬ IndiffPart R x y := fun hi => hs.2 hi.2
    rw [h] at this
    exact not_or.1 this
  have hc : ∀ x y, (StrictPart R x y ∨ Q x y) ∨ (StrictPart R y x ∨ Q y x) := by
    intro x y
    by_cases h1 : StrictPart R x y
    · exact Or.inl (Or.inl h1)
    by_cases h2 : StrictPart R y x
    · exact Or.inr (Or.inl h2)
    rcases (h x y).1 ⟨hR.not_strictPart_iff.1 h2, hR.not_strictPart_iff.1 h1⟩ with h3 | h3
    · exact Or.inl (Or.inr h3)
    · exact Or.inr (Or.inr h3)
  refine ⟨hc, ?_, ?_⟩
  · rintro x y z (h1 | h1) (h2 | h2)
    · exact Or.inl (hq _ _ _ h1 h2)
    · refine (hc x z).resolve_right ?_
      rintro (h3 | h3)
      · exact (hex (hq _ _ _ h3 h1)).2 h2
      · exact (hex h1).2 (hQ.trans _ _ _ h2 h3)
    · refine (hc x z).resolve_right ?_
      rintro (h3 | h3)
      · exact (hex (hq _ _ _ h2 h3)).2 h1
      · exact (hex h2).2 (hQ.trans _ _ _ h3 h1)
    · exact Or.inr (hQ.trans _ _ _ h1 h2)
  · rintro x y hne (h1 | h1) (h2 | h2)
    · exact strictPart_asymm _ _ h1 h2
    · exact (hex h1).2 h2
    · exact (hex h2).2 h1
    · exact hQ.antisymm x y hne h1 h2

/-- **Theorem 11.3** (Dushnik and Miller; Chambers-Echenique, p. 161): a complete relation, on any
set, is unanimity rationalizable by two agents iff it is quasitransitive and there is a partial
order `≽*` with `x ∼₀ y` iff `x ≽* y` or `y ≽* x`. -/
theorem theorem_11_3 {R : X → X → Prop} (hR : CompleteRel R) :
    NUnanimityRationalizable 2 R ↔ Quasitransitive R ∧
      ∃ Q : X → X → Prop, IsPartialOrderRel Q ∧ ∀ x y, IndiffPart R x y ↔ Q x y ∨ Q y x := by
  constructor
  · intro h
    refine ⟨h.quasitransitive, ?_⟩
    obtain ⟨P, hP, h⟩ := h
    have h' : ∀ x y, R x y ↔ P 0 x y ∨ P 1 x y := fun x y =>
      (h x y).trans ⟨fun ⟨i, hi⟩ => by fin_cases i <;> simp_all, fun h =>
        h.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩⟩
    refine ⟨fun x y => P 0 x y ∧ P 1 y x, ⟨fun x =>
      ⟨claim_1_1_complete_reflexive (hP 0).complete x,
        claim_1_1_complete_reflexive (hP 1).complete x⟩,
      fun x y z h h' => ⟨(hP 0).trans _ _ _ h.1 h'.1, (hP 1).trans _ _ _ h'.2 h.2⟩,
      fun x y hne h h' => (hP 0).antisymm x y hne h.1 h'.1⟩, fun x y => ?_⟩
    unfold IndiffPart
    rw [h', h']
    rcases eq_or_ne x y with rfl | hne
    · have h0 := claim_1_1_complete_reflexive (hP 0).complete x
      have h1 := claim_1_1_complete_reflexive (hP 1).complete x
      tauto
    · have h0 := (hP 0).antisymm x y hne
      have h1 := (hP 1).antisymm x y hne
      tauto
  · rintro ⟨hq, Q, hQ, h⟩
    have hQ' : IsPartialOrderRel fun x y => Q y x :=
      ⟨hQ.refl, fun x y z h h' => hQ.trans z y x h' h, fun x y hne h h' =>
        hQ.antisymm x y hne h' h⟩
    refine ⟨![fun x y => StrictPart R x y ∨ Q x y, fun x y => StrictPart R x y ∨ Q y x],
      fun i => ?_, fun x y => ?_⟩
    · fin_cases i
      · exact theorem_11_3_order hR hq hQ h
      · exact theorem_11_3_order hR hq hQ' fun x y => (h x y).trans or_comm
    · constructor
      · intro hxy
        by_cases hyx : R y x
        · rcases (h x y).1 ⟨hxy, hyx⟩ with h1 | h1
          · exact ⟨0, Or.inr h1⟩
          · exact ⟨1, Or.inr h1⟩
        · exact ⟨0, Or.inl ⟨hxy, hyx⟩⟩
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact hi.elim (fun h => h.1) fun h1 => ((h x y).2 (Or.inl h1)).1
        · exact hi.elim (fun h => h.1) fun h1 => ((h x y).2 (Or.inr h1)).1

/-- The end of the proof of Theorem 11.3, p. 161: for two agents and distinct alternatives, `x ≻ y`
iff both strictly prefer `x`, and `x ∼ y` iff they disagree. -/
theorem claim_11_3_disagree {P : Fin 2 → X → X → Prop} (hP : IsProfile P) {x y : X}
    (hne : x ≠ y) :
    (StrictPart (UnanimityRule P) x y ↔ StrictPart (P 0) x y ∧ StrictPart (P 1) x y) ∧
      (IndiffPart (UnanimityRule P) x y ↔ (StrictPart (P 0) x y ∧ StrictPart (P 1) y x) ∨
        (StrictPart (P 0) y x ∧ StrictPart (P 1) x y)) := by
  have h0 := (hP 0).complete x y
  have h1 := (hP 1).complete x y
  have h2 := (hP 0).antisymm x y hne
  have h3 := (hP 1).antisymm x y hne
  have hex : ∀ a b, UnanimityRule P a b ↔ P 0 a b ∨ P 1 a b := fun a b =>
    ⟨fun ⟨i, hi⟩ => by fin_cases i <;> simp_all, fun h =>
      h.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩⟩
  constructor
  · rw [claim_11_1_unanimity_strict hP]
    exact ⟨fun h => ⟨h 0, h 1⟩, fun h i => by fin_cases i <;> simp [h.1, h.2]⟩
  · simp only [IndiffPart, StrictPart, hex]
    tauto

/-- The crown over two pairs is rationalized by two agents, with the rankings
`l₀, r₁, l₁, r₀` and `l₁, r₀, l₀, r₁`: an instance of Theorem 11.3 with strict comparisons and
ties. -/
theorem crownRel_two_instance : NUnanimityRationalizable 2 (crownRel (I := Fin 2)) := by
  let s : Fin 2 → Fin 2 ⊕ Fin 2 → ℕ :=
    ![Sum.elim ![3, 1] ![0, 2], Sum.elim ![1, 3] ![2, 0]]
  have hs : ∀ i, Function.Injective (s i) := by decide
  refine ⟨fun i x y => s i y ≤ s i x, fun i => isStrictPreference_of_score (hs i), ?_⟩
  have key : ∀ i j : Fin 2, i = j ↔ ∃ k, s k (Sum.inl i) ≤ s k (Sum.inr j) := by decide
  have h1 : ∀ i j : Fin 2, ∃ k, s k (Sum.inl i) ≤ s k (Sum.inl j) := by decide
  have h2 : ∀ i j : Fin 2, ∃ k, s k (Sum.inr j) ≤ s k (Sum.inl i) := by decide
  have h3 : ∀ i j : Fin 2, ∃ k, s k (Sum.inr i) ≤ s k (Sum.inr j) := by decide
  rintro (i | i) (j | j)
  · exact ⟨fun _ => h1 j i, fun _ => trivial⟩
  · exact ⟨fun _ => h2 i j, fun _ => trivial⟩
  · exact key j i
  · exact ⟨fun _ => h3 j i, fun _ => trivial⟩

/-- Theorem 11.3 is a real restriction: the crown over three pairs is unanimity rationalizable, but
not by two agents. -/
theorem claim_11_3_restriction : UnanimityRationalizable (crownRel (I := Fin 3)) ∧
    ¬ NUnanimityRationalizable 2 (crownRel (I := Fin 3)) :=
  ⟨(theorem_11_2 crownRel_complete).2 crownRel_quasitransitive,
    fun h => absurd (crownRel_card_le h) (by norm_num)⟩

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Transitive orientations of graphs

The graph theorem behind Theorem 11.4 of Chambers and Echenique, *Revealed Preference Theory*,
pp. 161-162. The book proves the easy half and cites Ghouila-Houri (1962) and Gilmore and Hoffman
(1964) for the other half; a full proof is given here.

A graph has a transitive orientation iff every closed walk of odd length has a triangular chord,
that is, an edge joining two vertices at distance two along the walk
(`orientation_iff_oddCycles`). The vertex set is arbitrary, finite or not. It is enough to look at
closed walks that use no edge twice in the same direction (`orientation_iff_oddCycles_simple`),
which is the form of Gilmore and Hoffman.

The proof of sufficiency. An oriented edge forces another one when they share their first vertex or
share their second vertex and the two other ends are not adjacent. If a chain of forcings leads from
an oriented edge to its reverse, the chain unfolds to an odd closed walk without triangular chords.
Otherwise well-order the vertices, order the oriented edges lexicographically, and in each forcing
class or its reverse choose the one that contains the smallest edge of the two. The choice is
transitive: a cyclic triangle of chosen edges can be moved, by Golumbic's triangle lemma, to one
that contains the smallest edge of its three classes, and there it contradicts itself.
-/

namespace CE.SocialChoice

variable {X : Type*} {G : SimpleGraph X}

/-- `F` is a transitive orientation of the graph `G`: it orients every edge in exactly one
direction, orients nothing else, and is transitive. -/
structure IsTransitiveOrientation (G : SimpleGraph X) (F : X → X → Prop) : Prop where
  adj_iff : ∀ x y, G.Adj x y ↔ F x y ∨ F y x
  asymm : ∀ x y, F x y → ¬ F y x
  trans : ∀ x y z, F x y → F y z → F x z

/-- `x` is a closed walk of length `k` in `G`; indices are taken modulo `k` and vertices may be
repeated. -/
def IsClosedWalk (G : SimpleGraph X) (k : ℕ) (x : ZMod k → X) : Prop :=
  ∀ i, G.Adj (x i) (x (i + 1))

/-- The closed walk `x` has a triangular chord: an edge joining `x i` and `x (i + 2)`. -/
def HasTriangularChord (G : SimpleGraph X) (k : ℕ) (x : ZMod k → X) : Prop :=
  ∃ i, G.Adj (x i) (x (i + 2))

/-- The closed walk `x` uses no edge twice in the same direction. -/
def EdgeSimple (k : ℕ) (x : ZMod k → X) : Prop :=
  ∀ i j, x i = x j → x (i + 1) = x (j + 1) → i = j

/-! ### Necessity -/

/-- A property that alternates along the integers cannot have an odd period. -/
theorem orientation_no_odd_alternation {f : ℕ → Prop} {k : ℕ} (hk : Odd k)
    (h : ∀ n, f (n + 1) ↔ ¬ f n) (hp : f k ↔ f 0) : False := by
  have h2 : ∀ m, f (2 * m) ↔ f 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, h, h, not_not, ih]
  obtain ⟨m, rfl⟩ := hk
  rw [h, h2] at hp
  tauto

/-- In a graph with a transitive orientation every odd closed walk has a triangular chord. -/
theorem IsTransitiveOrientation.hasTriangularChord {F : X → X → Prop}
    (hF : IsTransitiveOrientation G F) {k : ℕ} (hk : Odd k) {x : ZMod k → X}
    (hx : IsClosedWalk G k x) : HasTriangularChord G k x := by
  by_contra hc
  have hc' : ∀ i, ¬ G.Adj (x i) (x (i + 2)) := fun i hi => hc ⟨i, hi⟩
  refine orientation_no_odd_alternation
    (f := fun n => F (x (n : ZMod k)) (x ((n : ZMod k) + 1))) hk (fun n => ?_) (by simp)
  have h1 := (hF.adj_iff _ _).1 (hx (n : ZMod k))
  have h2 := (hF.adj_iff _ _).1 (hx ((n : ZMod k) + 1))
  have h3 := hc' (n : ZMod k)
  rw [hF.adj_iff] at h3
  have e : (n : ZMod k) + 1 + 1 = n + 2 := by ring
  rw [e] at h2
  push_cast
  rw [e]
  constructor
  · exact fun h h' => h3 (Or.inl (hF.trans _ _ _ h' h))
  · intro h
    refine h2.resolve_right fun h' => h3 (Or.inr (hF.trans _ _ _ h' (h1.resolve_left h)))

/-! ### Forcing -/

/-- The oriented edge `p` forces the oriented edge `q`: they share the first or the second vertex
and the other two ends are not adjacent (possibly equal). -/
def Forces (G : SimpleGraph X) (p q : X × X) : Prop :=
  G.Adj p.1 p.2 ∧ G.Adj q.1 q.2 ∧
    ((p.1 = q.1 ∧ ¬ G.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ ¬ G.Adj p.1 q.1))

/-- `q` lies in the forcing class of `p`. -/
def SameClass (G : SimpleGraph X) : X × X → X × X → Prop := Relation.ReflTransGen (Forces G)

theorem Forces.symm {p q : X × X} (h : Forces G p q) : Forces G q p :=
  ⟨h.2.1, h.1, h.2.2.imp (fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩)
    fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩

theorem Forces.swap {p q : X × X} (h : Forces G p q) : Forces G p.swap q.swap :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem SameClass.symm {p q : X × X} (h : SameClass G p q) : SameClass G q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.head h.symm ih

theorem SameClass.swap {p q : X × X} (h : SameClass G p q) : SameClass G p.swap q.swap :=
  Relation.ReflTransGen.lift Prod.swap (fun _ _ => Forces.swap) _ _ h

theorem SameClass.trans {p q r : X × X} (h : SameClass G p q) (h' : SameClass G q r) :
    SameClass G p r := Relation.ReflTransGen.trans h h'

theorem SameClass.adj {p q : X × X} (h : SameClass G p q) (hp : G.Adj p.1 p.2) :
    G.Adj q.1 q.2 := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, _, h⟩
  · exact hp
  · exact h.2.1

/-! ### Closed walks from integer-indexed ones -/

/-- An integer-indexed walk without triangular chords that returns to its first two vertices after
`d` steps is a closed walk of length `d` without triangular chords. -/
theorem closedWalk_of_seq {y : ℕ → X} {d : ℕ} (hd : 0 < d) (h0 : y d = y 0)
    (h1 : y (d + 1) = y 1) (hadj : ∀ i, G.Adj (y i) (y (i + 1)))
    (hc : ∀ i, ¬ G.Adj (y i) (y (i + 2))) :
    IsClosedWalk G d (fun i => y i.val) ∧ ¬ HasTriangularChord G d (fun i => y i.val) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hmod : ∀ n, n ≤ d + 1 → y (n % d) = y n := by
    intro n hn
    rcases lt_trichotomy n d with h | rfl | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_self, h0]
    · obtain rfl : n = d + 1 := by lia
      rw [h1, Nat.add_mod_left]
      rcases Nat.lt_or_ge 1 d with h | h
      · rw [Nat.mod_eq_of_lt h]
      · obtain rfl : d = 1 := by lia
        rw [Nat.mod_self, h0]
  have hval : ∀ (i : ZMod d) (c : ℕ), c ≤ 2 → y (i + (c : ZMod d)).val = y (i.val + c) := by
    intro i c hc
    have hi := i.val_lt
    have e : i + (c : ZMod d) = ((i.val + c : ℕ) : ZMod d) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [e, ZMod.val_natCast, hmod _ (by lia)]
  constructor
  · intro i
    have := hval i 1 (by norm_num)
    rw [Nat.cast_one] at this
    simp only [this]
    exact hadj _
  · rintro ⟨i, hi⟩
    have := hval i 2 le_rfl
    rw [Nat.cast_ofNat] at this
    simp only [this] at hi
    exact hc _ hi

/-- One step along a walk without triangular chords, seen on its oriented edges. -/
def WalkStep (G : SimpleGraph X) (p q : X × X) : Prop :=
  G.Adj p.1 p.2 ∧ q.1 = p.2 ∧ G.Adj q.1 q.2 ∧ ¬ G.Adj p.1 q.2

/-- A forcing is a pair of steps along a walk without triangular chords. -/
theorem Forces.walkStep {p q : X × X} (h : Forces G p q) :
    ∃ r, WalkStep G p r ∧ WalkStep G r q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨h1, h2, ⟨rfl, h3⟩ | ⟨rfl, h3⟩⟩ := h
  · exact ⟨(b, a), ⟨h1, rfl, h1.symm, G.irrefl⟩, h1.symm, rfl, h2, h3⟩
  · exact ⟨(b, c), ⟨h1, rfl, h2.symm, h3⟩, h2.symm, rfl, h2, G.irrefl⟩

/-- A chain of forcings unfolds to a walk of even length without triangular chords. -/
theorem SameClass.exists_seq {p q : X × X} (h : SameClass G p q) :
    ∃ (m : ℕ) (s : ℕ → X × X), s 0 = p ∧ s (2 * m) = q ∧
      ∀ i, i < 2 * m → WalkStep G (s i) (s (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => q, rfl, rfl, fun i hi => absurd hi (by simp)⟩
  | @head a c hac _ ih =>
    obtain ⟨m, s, h0, hm, hs⟩ := ih
    obtain ⟨r, h1, h2⟩ := hac.walkStep
    refine ⟨m + 1, fun i => match i with
      | 0 => a
      | 1 => r
      | (i + 2) => s i, rfl, hm, ?_⟩
    rintro (_ | _ | i) hi
    · exact h1
    · simpa [h0] using h2
    · exact hs i (by lia)

/-- If an oriented edge is linked by forcings to its reverse, there is an odd closed walk without
triangular chords. -/
theorem exists_oddCycle_of_sameClass_swap {a b : X} (hab : G.Adj a b)
    (h : SameClass G (a, b) (b, a)) :
    ∃ (k : ℕ) (x : ZMod k → X), Odd k ∧ IsClosedWalk G k x ∧ ¬ HasTriangularChord G k x := by
  obtain ⟨m, s, h0, hm, hs⟩ := h.exists_seq
  have hd : 0 < 2 * m + 1 := by lia
  have hstep : ∀ n, WalkStep G (s (n % (2 * m + 1))) (s ((n + 1) % (2 * m + 1))) := by
    intro n
    have hr := Nat.mod_lt n hd
    rw [Nat.add_mod n 1, Nat.add_mod_mod]
    rcases Nat.lt_or_ge (n % (2 * m + 1)) (2 * m) with h' | h'
    · rw [Nat.mod_eq_of_lt (a := n % (2 * m + 1) + 1) (by lia)]
      exact hs _ h'
    · have e : n % (2 * m + 1) = 2 * m := by lia
      rw [e, Nat.mod_self, h0, hm]
      exact ⟨hab.symm, rfl, hab, G.irrefl⟩
  refine ⟨2 * m + 1, _, ⟨m, rfl⟩, closedWalk_of_seq (y := fun n => (s (n % (2 * m + 1))).1) hd
    (by simp) (by simp) (fun i => ?_) fun i => ?_⟩
  · have h1 := hstep i
    simp only [h1.2.1]
    exact h1.1
  · have h1 := hstep i
    have h2 := hstep (i + 1)
    have e := h2.2.1
    rw [show i + 1 + 1 = i + 2 by ring] at e
    simp only [e]
    exact h1.2.2.2

/-! ### Sufficiency -/

/-- **Triangle lemma** (Golumbic). Let `a` be adjacent to `b` and `c`, and let the class of `(b, c)`
contain neither `(b, a)` nor `(a, c)`. Then every edge `q` of that class forms a triangle with `a`,
whose two other sides lie in the classes of `(a, b)` and `(c, a)`. -/
theorem triangle_lemma {a b c : X} (hab : G.Adj a b) (hca : G.Adj c a)
    (h1 : ¬ SameClass G (b, c) (b, a)) (h2 : ¬ SameClass G (b, c) (a, c)) {q : X × X}
    (hq : SameClass G (b, c) q) :
    SameClass G (a, b) (a, q.1) ∧ SameClass G (c, a) (q.2, a) := by
  induction hq with
  | refl => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @tail q r hq hqr ih =>
    obtain ⟨u, v⟩ := q
    obtain ⟨w, z⟩ := r
    have hr : SameClass G (b, c) (w, z) := Relation.ReflTransGen.tail hq hqr
    have hau : G.Adj a u := ih.1.adj hab
    have hva : G.Adj v a := ih.2.adj hca
    obtain ⟨huv, hwz, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩ := hqr
    · refine ⟨ih.1, ?_⟩
      have haz : G.Adj z a := by
        by_contra hza
        have h3 : Forces G (u, z) (u, a) := ⟨hwz, hau.symm, Or.inl ⟨rfl, hza⟩⟩
        exact h1 ((Relation.ReflTransGen.tail hr h3).trans ih.1.symm.swap)
      exact Relation.ReflTransGen.tail ih.2 ⟨hva, haz, Or.inr ⟨rfl, hn⟩⟩
    · refine ⟨?_, ih.2⟩
      have haw : G.Adj a w := by
        by_contra hwa
        have h3 : Forces G (w, v) (a, v) :=
          ⟨hwz, hva.symm, Or.inr ⟨rfl, fun h => hwa h.symm⟩⟩
        exact h2 ((Relation.ReflTransGen.tail hr h3).trans ih.2.symm.swap)
      exact Relation.ReflTransGen.tail ih.1 ⟨hau, haw, Or.inl ⟨rfl, hn⟩⟩

/-- The chosen edges: `p` is chosen when the lexicographically smallest edge of its class and of the
reversed class lies in its class. -/
def Chosen (G : SimpleGraph X) [LinearOrder X] (p : X × X) : Prop :=
  G.Adj p.1 p.2 ∧ ∃ m, SameClass G p m ∧
    ∀ q, SameClass G p q ∨ SameClass G p q.swap → toLex m ≤ toLex q

theorem Chosen.of_sameClass [LinearOrder X] {p q : X × X} (h : Chosen G p)
    (hpq : SameClass G p q) : Chosen G q := by
  obtain ⟨hp, m, hm, hmin⟩ := h
  exact ⟨hpq.adj hp, m, hpq.symm.trans hm, fun r hr =>
    hmin r (hr.imp hpq.trans hpq.trans)⟩

theorem chosen_or_swap [LinearOrder X] [WellFoundedLT X] {p : X × X} (hp : G.Adj p.1 p.2) :
    Chosen G p ∨ Chosen G p.swap := by
  obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := X ×ₗ X))
    {q | SameClass G p (ofLex q) ∨ SameClass G p (ofLex q).swap}
    ⟨toLex p, Or.inl Relation.ReflTransGen.refl⟩
  rcases hm with hm | hm
  · exact Or.inl ⟨hp, ofLex m, hm, fun q hq => not_lt.1 (hmin (toLex q) hq)⟩
  · refine Or.inr ⟨hp.symm, ofLex m, by simpa using hm.swap, fun q hq =>
      not_lt.1 (hmin (toLex q) ?_)⟩
    exact hq.symm.imp (fun h => by simpa using h.swap) fun h => by simpa using h.swap

theorem Chosen.not_swap [LinearOrder X]
    (hG : ∀ a b, G.Adj a b → ¬ SameClass G (a, b) (b, a)) {p : X × X} (h : Chosen G p) :
    ¬ Chosen G p.swap := by
  rintro ⟨-, m', hm', hmin'⟩
  obtain ⟨hp, m, hm, hmin⟩ := h
  have h1 := hmin m' (Or.inr (by simpa using hm'.swap))
  have h2 := hmin' m (Or.inr hm.swap)
  obtain rfl : m = m' := toLex.injective (le_antisymm h1 h2)
  exact hG p.1 p.2 hp (hm.trans hm'.symm)

/-- No cyclic triangle of chosen edges contains the smallest edge of its three classes. -/
theorem no_cyclic_triangle_min [LinearOrder X]
    (hG : ∀ a b, G.Adj a b → ¬ SameClass G (a, b) (b, a)) {a b c : X}
    (hab : Chosen G (a, b)) (hbc : Chosen G (b, c)) (hca : Chosen G (c, a)) {m : X × X}
    (hm : SameClass G (b, c) m)
    (h1 : ∀ q, SameClass G (a, b) q ∨ SameClass G (a, b) q.swap → toLex m ≤ toLex q)
    (h2 : ∀ q, SameClass G (b, c) q ∨ SameClass G (b, c) q.swap → toLex m ≤ toLex q)
    (h3 : ∀ q, SameClass G (c, a) q ∨ SameClass G (c, a) q.swap → toLex m ≤ toLex q) :
    False := by
  have key : ∀ {a b c : X}, Chosen G (a, b) → Chosen G (b, c) → Chosen G (c, a) →
      ∀ {q : X × X}, SameClass G (b, c) q →
        SameClass G (a, b) (a, q.1) ∧ SameClass G (c, a) (q.2, a) :=
    fun hab hbc hca _ hq => triangle_lemma hab.1 hca.1
      (fun h => hab.not_swap hG (hbc.of_sameClass h))
      (fun h => hca.not_swap hG (hbc.of_sameClass h)) hq
  obtain ⟨u, v⟩ := m
  obtain ⟨hau, hva⟩ := key hab hbc hca hm
  have cau := hab.of_sameClass hau
  have cva := hca.of_sameClass hva
  have cuv := hbc.of_sameClass hm
  simp only at hau hva cau cva
  have huv : u ≤ v := by
    have := h2 (v, u) (Or.inr hm)
    rcases (Prod.Lex.toLex_le_toLex).1 this with h | h
    · exact h.le
    · exact h.1.le
  have hva' : v ≤ a := by
    have := h1 (u, a) (Or.inr hau)
    rcases (Prod.Lex.toLex_le_toLex).1 this with h | h
    · exact absurd h (lt_irrefl _)
    · exact h.2
  obtain ⟨-, ⟨p, q⟩, hpq, hmin⟩ := cau
  have h4 := h1 (p, q) (Or.inl (hau.trans hpq))
  have h5 := hmin (u, a) (Or.inr Relation.ReflTransGen.refl)
  obtain rfl : p = u := by
    refine le_antisymm ?_ ?_
    · rcases (Prod.Lex.toLex_le_toLex).1 h5 with h | h
      · exact h.le
      · exact h.1.le
    · rcases (Prod.Lex.toLex_le_toLex).1 h4 with h | h
      · exact h.le
      · exact h.1.le
  have h6 := (key cva (hab.of_sameClass hau) cuv hpq).1
  exact cuv.not_swap hG (cva.of_sameClass h6)

/-- If no oriented edge is linked by forcings to its reverse, the graph has a transitive
orientation. -/
theorem exists_orientation_of_forcing (hG : ∀ a b, G.Adj a b → ¬ SameClass G (a, b) (b, a)) :
    ∃ F, IsTransitiveOrientation G F := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT (α := X)
  refine ⟨fun x y => Chosen G (x, y), fun x y => ⟨fun h => chosen_or_swap (p := (x, y)) h, ?_⟩,
    fun x y h => h.not_swap hG, fun a b c hab hbc => ?_⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1.symm
  · by_contra hac
    have hadj : G.Adj a c := by
      by_contra hn
      exact hab.not_swap hG
        (hbc.of_sameClass (Relation.ReflTransGen.single
          ⟨hbc.1, hab.1.symm, Or.inl ⟨rfl, fun h => hn h.symm⟩⟩))
    have hca : Chosen G (c, a) := (chosen_or_swap (p := (a, c)) hadj).resolve_left hac
    obtain ⟨-, m1, hm1, hmin1⟩ := id hab
    obtain ⟨-, m2, hm2, hmin2⟩ := id hbc
    obtain ⟨-, m3, hm3, hmin3⟩ := id hca
    rcases le_total (toLex m1) (toLex m2) with h12 | h12
    · rcases le_total (toLex m1) (toLex m3) with h13 | h13
      · exact no_cyclic_triangle_min hG hca hab hbc hm1 (fun q hq => h13.trans (hmin3 q hq))
          hmin1 fun q hq => h12.trans (hmin2 q hq)
      · exact no_cyclic_triangle_min hG hbc hca hab hm3
          (fun q hq => (h13.trans h12).trans (hmin2 q hq)) hmin3
          fun q hq => h13.trans (hmin1 q hq)
    · rcases le_total (toLex m2) (toLex m3) with h23 | h23
      · exact no_cyclic_triangle_min hG hab hbc hca hm2 (fun q hq => h12.trans (hmin1 q hq))
          hmin2 fun q hq => h23.trans (hmin3 q hq)
      · exact no_cyclic_triangle_min hG hbc hca hab hm3 (fun q hq => h23.trans (hmin2 q hq))
          hmin3 fun q hq => (h23.trans h12).trans (hmin1 q hq)

/-- **Transitive orientation theorem** (Ghouila-Houri 1962; Gilmore and Hoffman 1964). A graph, on
any set of vertices, has a transitive orientation iff every closed walk of odd length has a
triangular chord. -/
theorem orientation_iff_oddCycles :
    (∃ F, IsTransitiveOrientation G F) ↔
      ∀ (k : ℕ) (x : ZMod k → X), Odd k → IsClosedWalk G k x → HasTriangularChord G k x := by
  refine ⟨fun ⟨F, hF⟩ k x hk hx => hF.hasTriangularChord hk hx, fun h => ?_⟩
  refine exists_orientation_of_forcing fun a b hab hs => ?_
  obtain ⟨k, x, hk, hx, hc⟩ := exists_oddCycle_of_sameClass_swap hab hs
  exact hc (h k x hk hx)

/-! ### Closed walks without repeated edges -/

/-- A shortest odd closed walk without triangular chords uses no edge twice in the same
direction. -/
theorem exists_edgeSimple_of_oddCycle {k : ℕ} {x : ZMod k → X} (hk : Odd k)
    (hx : IsClosedWalk G k x) (hc : ¬ HasTriangularChord G k x) :
    ∃ (k' : ℕ) (x' : ZMod k' → X), Odd k' ∧ IsClosedWalk G k' x' ∧
      ¬ HasTriangularChord G k' x' ∧ EdgeSimple k' x' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hs : EdgeSimple k x
    · exact ⟨k, x, hk, hx, hc, hs⟩
    unfold EdgeSimple at hs
    push Not at hs
    obtain ⟨i, j, h0, h1, hij⟩ := hs
    have hkpos : 0 < k := hk.pos
    have : NeZero k := ⟨hkpos.ne'⟩
    have hadj : ∀ n : ℕ, G.Adj (x (i + (n : ZMod k))) (x (i + ((n + 1 : ℕ) : ZMod k))) := by
      intro n
      have := hx (i + n)
      rwa [add_assoc, ← Nat.cast_succ] at this
    have hch : ∀ n : ℕ, ¬ G.Adj (x (i + (n : ZMod k))) (x (i + ((n + 2 : ℕ) : ZMod k))) := by
      intro n h
      refine hc ⟨i + n, ?_⟩
      rw [add_assoc]
      push_cast at h
      exact h
    set d := (j - i).val with hd
    have hdk : d < k := ZMod.val_lt _
    have hdc : (d : ZMod k) = j - i := ZMod.natCast_zmod_val _
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, Nat.cast_zero] at hdc
        exact absurd (sub_eq_zero.1 hdc.symm).symm hij
      · exact h
    have hyd : x (i + (d : ZMod k)) = x i := by rw [hdc, add_sub_cancel, h0]
    have hyd1 : x (i + ((d + 1 : ℕ) : ZMod k)) = x (i + 1) := by
      rw [Nat.cast_succ, hdc, ← add_assoc, add_sub_cancel, h1]
    rcases Nat.even_or_odd d with he | ho
    · have hodd : Odd (k - d) := Nat.Odd.sub_even hdk.le hk he
      have hkd : d + (k - d) = k := by lia
      obtain ⟨hw, hw'⟩ := closedWalk_of_seq (G := G)
        (y := fun n : ℕ => x (i + ((d + n : ℕ) : ZMod k))) (d := k - d) (by lia)
        (by simp only [hkd, hyd, ZMod.natCast_self, add_zero])
        (by
          simp only [hyd1, ← add_assoc, hkd]
          rw [Nat.cast_succ, ZMod.natCast_self, zero_add])
        (fun n => hadj (d + n)) fun n => hch (d + n)
      exact ih (k - d) (by lia) hodd hw hw'
    · obtain ⟨hw, hw'⟩ := closedWalk_of_seq (G := G)
        (y := fun n : ℕ => x (i + (n : ZMod k))) (d := d) hdpos
        (by simpa using hyd) (by simpa using hyd1) hadj hch
      exact ih d hdk ho hw hw'

/-- The orientation theorem in the form of Gilmore and Hoffman: only closed walks that use no edge
twice in the same direction need to be inspected. -/
theorem orientation_iff_oddCycles_simple :
    (∃ F, IsTransitiveOrientation G F) ↔
      ∀ (k : ℕ) (x : ZMod k → X), Odd k → IsClosedWalk G k x → EdgeSimple k x →
        HasTriangularChord G k x := by
  rw [orientation_iff_oddCycles]
  refine ⟨fun h k x hk hx _ => h k x hk hx, fun h k x hk hx => ?_⟩
  by_contra hc
  obtain ⟨k', x', hk', hx', hc', hs⟩ := exists_edgeSimple_of_oddCycle hk hx hc
  exact hc' (h k' x' hk' hx' hs)

/-- In a finite graph a closed walk without repeated edges has at most `|X|²` steps, so the
condition of `orientation_iff_oddCycles_simple` is a finite check. -/
theorem edgeSimple_card_le [Finite X] {k : ℕ} [NeZero k] {x : ZMod k → X}
    (h : EdgeSimple k x) : k ≤ Nat.card X * Nat.card X := by
  have hinj : Function.Injective fun i => (x i, x (i + 1)) := fun i j hij =>
    h i j (congrArg Prod.fst hij) (congrArg Prod.snd hij)
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_prod, Nat.card_zmod] at this

/-- Every order is a transitive orientation of its comparability graph; here the order of `Fin 3`
orients the triangle. -/
theorem orientation_triangle_instance :
    IsTransitiveOrientation (⊤ : SimpleGraph (Fin 3)) (fun x y => x < y) :=
  ⟨fun _ _ => by rw [SimpleGraph.top_adj]; exact lt_or_lt_iff_ne.symm, fun _ _ => lt_asymm,
    fun _ _ _ => lt_trans⟩

/-- The pentagon has no transitive orientation: running once around it is an odd closed walk without
triangular chords. -/
theorem orientation_pentagon_instance {C : SimpleGraph (ZMod 5)}
    (hC : ∀ x y, C.Adj x y ↔ y = x + 1 ∨ x = y + 1) : ¬ ∃ F, IsTransitiveOrientation C F := by
  rw [orientation_iff_oddCycles]
  intro h
  obtain ⟨i, hi⟩ := h 5 id (by decide) fun i => (hC _ _).2 (Or.inl rfl)
  rw [hC] at hi
  revert i
  decide

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two agents and odd cycles of indifference

Chambers and Echenique, *Revealed Preference Theory*, §11.1, pp. 161-162: Theorem 11.4, due to
Ghouila-Houri and to Gilmore and Hoffman.

The book defines an odd `∼₀` cycle as `x₁, …, x_k` with `k` odd and `x_i ∼₀ x_{i+1}` modulo `k`,
vertices possibly repeated, and calls it triangulated when `x_i ∼₀ x_{i+2}` for some `i`. As `∼₀` is
reflexive, a cycle that turns back, `x_{i+2} = x_i`, counts as triangulated. With this definition
the condition of Theorem 11.4 is necessary (`theorem_11_4_necessity`) but not sufficient
(`theorem_11_4_printed_false`): the crown over three pairs, the standard partial order of dimension
three, satisfies it and needs three agents.

The theorem is true when consecutive members of a cycle are distinct and the chord joins distinct
alternatives (`theorem_11_4`). Repetitions, in particular turning back, must stay allowed. The set
of alternatives is arbitrary. For the sufficiency, which the book omits, see the module
`TransitiveOrientation`.
-/

namespace CE.SocialChoice

open CE.Foundations

variable {X : Type*}

/-- An odd `∼₀` cycle as defined on p. 161: indices are modulo `k`, repetitions are allowed. -/
def IsOddIndiffCycle (R : X → X → Prop) (k : ℕ) (x : ZMod k → X) : Prop :=
  Odd k ∧ ∀ i, IndiffPart R (x i) (x (i + 1))

/-- The cycle is triangulated as defined on p. 161. -/
def IsTriangulated (R : X → X → Prop) (k : ℕ) (x : ZMod k → X) : Prop :=
  ∃ i, IndiffPart R (x i) (x (i + 2))

/-- The cycle is triangulated by a chord with two different ends: the corrected definition. -/
def IsProperlyTriangulated (R : X → X → Prop) (k : ℕ) (x : ZMod k → X) : Prop :=
  ∃ i, x i ≠ x (i + 2) ∧ IndiffPart R (x i) (x (i + 2))

/-- The indifference graph: distinct alternatives joined when `x ∼₀ y`. -/
def indiffGraph (R : X → X → Prop) : SimpleGraph X where
  Adj x y := x ≠ y ∧ IndiffPart R x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem indiffGraph_adj {R : X → X → Prop} {x y : X} :
    (indiffGraph R).Adj x y ↔ x ≠ y ∧ IndiffPart R x y := Iff.rfl

/-- The condition of Theorem 11.3 says that the indifference graph has a transitive orientation. -/
theorem partialOrder_iff_orientation {R : X → X → Prop} (hR : CompleteRel R) :
    (∃ Q : X → X → Prop, IsPartialOrderRel Q ∧ ∀ x y, IndiffPart R x y ↔ Q x y ∨ Q y x) ↔
      ∃ F, IsTransitiveOrientation (indiffGraph R) F := by
  constructor
  · rintro ⟨Q, hQ, h⟩
    refine ⟨fun x y => x ≠ y ∧ Q x y, fun x y => ?_, fun x y h1 h2 =>
      hQ.antisymm x y h1.1 h1.2 h2.2, fun x y z h1 h2 => ⟨?_, hQ.trans _ _ _ h1.2 h2.2⟩⟩
    · rw [indiffGraph_adj, h, ne_comm (a := y)]
      tauto
    · rintro rfl
      exact hQ.antisymm x y h1.1 h1.2 h2.2
  · rintro ⟨F, hF⟩
    refine ⟨fun x y => x = y ∨ F x y, ⟨fun _ => Or.inl rfl, ?_, ?_⟩, fun x y => ?_⟩
    · rintro x y z (rfl | h1) (rfl | h2)
      · exact Or.inl rfl
      · exact Or.inr h2
      · exact Or.inr h1
      · exact Or.inr (hF.trans _ _ _ h1 h2)
    · rintro x y hne (h1 | h1) (h2 | h2)
      · exact hne h1
      · exact hne h1
      · exact hne h2.symm
      · exact hF.asymm _ _ h1 h2
    · rcases eq_or_ne x y with rfl | hne
      · have := claim_1_1_complete_reflexive hR x
        exact ⟨fun _ => Or.inl (Or.inl rfl), fun _ => ⟨this, this⟩⟩
      · have := hF.adj_iff x y
        rw [indiffGraph_adj, and_iff_right hne] at this
        rw [this]
        simp only [hne, hne.symm, false_or]

/-- **Theorem 11.4** (Ghouila-Houri; Gilmore and Hoffman; Chambers-Echenique, p. 161), corrected. A
complete relation, on any set, is unanimity rationalizable by two agents iff it is quasitransitive
and every odd `∼₀` cycle whose consecutive members are distinct has a chord `x_i ∼₀ x_{i+2}` with
`x_i ≠ x_{i+2}`. -/
theorem theorem_11_4 {R : X → X → Prop} (hR : CompleteRel R) :
    NUnanimityRationalizable 2 R ↔ Quasitransitive R ∧
      ∀ (k : ℕ) (x : ZMod k → X), IsOddIndiffCycle R k x → (∀ i, x i ≠ x (i + 1)) →
        IsProperlyTriangulated R k x := by
  rw [theorem_11_3 hR, partialOrder_iff_orientation hR, orientation_iff_oddCycles]
  refine and_congr_right fun _ => ⟨fun h k x hx hne => ?_, fun h k x hk hx => ?_⟩
  · exact h k x hx.1 fun i => ⟨hne i, hx.2 i⟩
  · exact h k x ⟨hk, fun i => (hx i).2⟩ fun i => (hx i).1

/-- Theorem 11.4, corrected, inspecting only cycles that use no ordered pair `(x_i, x_{i+1})` twice.
On a finite set these are finitely many (`edgeSimple_card_le`), so the condition can be checked in
finitely many steps. -/
theorem theorem_11_4_simple {R : X → X → Prop} (hR : CompleteRel R) :
    NUnanimityRationalizable 2 R ↔ Quasitransitive R ∧
      ∀ (k : ℕ) (x : ZMod k → X), IsOddIndiffCycle R k x → (∀ i, x i ≠ x (i + 1)) →
        EdgeSimple k x → IsProperlyTriangulated R k x := by
  rw [theorem_11_3 hR, partialOrder_iff_orientation hR, orientation_iff_oddCycles_simple]
  refine and_congr_right fun _ => ⟨fun h k x hx hne => ?_, fun h k x hk hx => ?_⟩
  · exact h k x hx.1 fun i => ⟨hne i, hx.2 i⟩
  · exact h k x ⟨hk, fun i => (hx i).2⟩ fun i => (hx i).1

/-- The half of **Theorem 11.4** that the book proves, p. 162, with the printed definitions: if two
agents rationalize `≽₀` then it is quasitransitive and every odd `∼₀` cycle is triangulated. -/
theorem theorem_11_4_necessity {R : X → X → Prop} (hR : CompleteRel R)
    (h : NUnanimityRationalizable 2 R) : Quasitransitive R ∧
      ∀ (k : ℕ) (x : ZMod k → X), IsOddIndiffCycle R k x → IsTriangulated R k x := by
  obtain ⟨hq, hc⟩ := (theorem_11_4 hR).1 h
  refine ⟨hq, fun k x hx => ?_⟩
  by_cases hne : ∀ i, x i ≠ x (i + 1)
  · obtain ⟨i, -, hi⟩ := hc k x hx hne
    exact ⟨i, hi⟩
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, ?_⟩
    have := hx.2 (i + 1)
    rwa [← hi, add_assoc, one_add_one_eq_two] at this

/-- In a crown every odd `∼₀` cycle is triangulated in the printed sense: otherwise ties within a
side and ties across the sides would alternate around a cycle of odd length. -/
theorem crownRel_isTriangulated {I : Type*} {k : ℕ} {x : ZMod k → I ⊕ I}
    (hx : IsOddIndiffCycle crownRel k x) : IsTriangulated crownRel k x := by
  by_contra hc
  have hside : ∀ i, (x i).isLeft ≠ (x (i + 2)).isLeft := by
    intro i h
    refine hc ⟨i, ?_⟩
    rcases hu : x i with a | a <;> rcases hv : x (i + 2) with b | b <;>
      simp only [hu, hv, Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false,
        Bool.false_eq_true] at h
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  refine orientation_no_odd_alternation (k := k)
    (f := fun n => (x (n : ZMod k)).isLeft = (x ((n : ZMod k) + 1)).isLeft) hx.1
    (fun n => ?_) (by simp)
  have h := hside n
  push_cast
  rw [add_assoc, one_add_one_eq_two]
  revert h
  cases (x (n : ZMod k)).isLeft <;> cases (x ((n : ZMod k) + 1)).isLeft <;>
    cases (x ((n : ZMod k) + 2)).isLeft <;> decide

/-- **Theorem 11.4 is false as printed**, p. 161. On six alternatives the crown over three pairs is
complete and quasitransitive, every odd `∼₀` cycle is triangulated in the sense of the book, and no
two agents rationalize it. (Some larger group does.) -/
theorem theorem_11_4_printed_false :
    ∃ R : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Prop, CompleteRel R ∧ Quasitransitive R ∧
      (∀ (k : ℕ) (x : ZMod k → Fin 3 ⊕ Fin 3), IsOddIndiffCycle R k x → IsTriangulated R k x) ∧
      ¬ NUnanimityRationalizable 2 R ∧ UnanimityRationalizable R :=
  ⟨crownRel, crownRel_complete, crownRel_quasitransitive, fun _ _ => crownRel_isTriangulated,
    claim_11_3_restriction.2, claim_11_3_restriction.1⟩

/-- An odd cycle in that crown that is not properly triangulated. It has nine steps and turns back
at both ends of each tie across the sides. -/
theorem crownRel_cycle_instance :
    ∃ x : ZMod 9 → Fin 3 ⊕ Fin 3, IsOddIndiffCycle crownRel 9 x ∧ (∀ i, x i ≠ x (i + 1)) ∧
      ¬ IsProperlyTriangulated crownRel 9 x := by
  let x : Fin 9 → Fin 3 ⊕ Fin 3 := ![Sum.inl 0, Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1,
    Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inl 2]
  have hdec : ∀ u v : Fin 3 ⊕ Fin 3, IndiffPart crownRel u v ↔
      (u.isLeft = v.isLeft ∨ Sum.elim id id u = Sum.elim id id v) := by
    rintro (i | i) (j | j)
    · simp [IndiffPart, crownRel]
    · simp [IndiffPart, crownRel]
    · simp [IndiffPart, crownRel, eq_comm]
    · simp [IndiffPart, crownRel]
  have h1 : ∀ i, (x i).isLeft = (x (i + 1)).isLeft ∨
      Sum.elim id id (x i) = Sum.elim id id (x (i + 1)) := by decide
  have h2 : ∀ i, x i ≠ x (i + 1) := by decide
  have h3 : ∀ i, x i ≠ x (i + 2) → ¬ ((x i).isLeft = (x (i + 2)).isLeft ∨
      Sum.elim id id (x i) = Sum.elim id id (x (i + 2))) := by decide
  exact ⟨x, ⟨by decide, fun i => (hdec _ _).2 (h1 i)⟩, h2,
    fun ⟨i, hi, hi'⟩ => h3 i hi ((hdec _ _).1 hi')⟩

/-- The distinctness of consecutive members cannot be dropped in the corrected statement: a constant
sequence is an odd `∼₀` cycle without a chord between distinct alternatives, for every complete
relation. -/
theorem theorem_11_4_needs_distinct {R : X → X → Prop} (hR : CompleteRel R) (a : X) :
    IsOddIndiffCycle R 3 (fun _ => a) ∧ ¬ IsProperlyTriangulated R 3 (fun _ => a) :=
  have h := claim_1_1_complete_reflexive hR a
  ⟨⟨by decide, fun _ => ⟨h, h⟩⟩, fun ⟨_, hi, _⟩ => hi rfl⟩

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Utilitarian rationalizability

Chambers and Echenique, *Revealed Preference Theory*, §11.1.1, pp. 162-164: Theorem 11.5, due to
Fishburn. Given preferences `≽ᵢ` of finitely many agents over a finite set and a transitive relation
`≽₀`, there are utility representations `uᵢ` whose sum increases strictly along `≻₀` and is constant
along `∼₀` iff no finite family of comparisons of `≽₀` between two disjoint lists of alternatives is
matched the other way round by every agent, unless all comparisons involved are indifferences.

The proof follows the book: the theorem of the alternative in integers, cancellation of an
alternative that appears in both lists by the transitivity of `≽₀`, and a matching of the lists for
each agent, here obtained by sorting them. The relation `≽₀` may be incomplete; its transitivity
cannot be dropped (`theorem_11_5_needs_transitive`). Real utilities may be replaced by utilities in
any ordered field, for instance the rationals (`claim_11_5_rational`).
-/

namespace CE.SocialChoice

open CE.Foundations

variable {X N : Type*}

/-- `≽₀` is utilitarian rationalizable by the profile `R` with utilities in the ordered field
`K`. -/
def UtilitarianRationalizableIn (K : Type*) [Field K] [LinearOrder K] [Fintype N]
    (R₀ : X → X → Prop) (R : N → X → X → Prop) : Prop :=
  ∃ u : N → X → K, (∀ i x y, R i x y ↔ u i y ≤ u i x) ∧
    (∀ x y, StrictPart R₀ x y → ∑ i, u i y < ∑ i, u i x) ∧
    ∀ x y, IndiffPart R₀ x y → ∑ i, u i x = ∑ i, u i y

/-- `≽₀` is utilitarian rationalizable by `≽₁, …, ≽ₙ`, p. 162: there are real utility
representations `uᵢ` of the `≽ᵢ` such that `x ≻₀ y` implies `∑ uᵢ(x) > ∑ uᵢ(y)` and `x ∼₀ y` implies
`∑ uᵢ(x) = ∑ uᵢ(y)`. -/
def UtilitarianRationalizable [Fintype N] (R₀ : X → X → Prop) (R : N → X → X → Prop) : Prop :=
  ∃ u : N → X → ℝ, (∀ i, Represents (u i) (R i)) ∧
    (∀ x y, StrictPart R₀ x y → ∑ i, u i y < ∑ i, u i x) ∧
    ∀ x y, IndiffPart R₀ x y → ∑ i, u i x = ∑ i, u i y

/-- The condition of Theorem 11.5, p. 162: for all finite disjoint lists `x`, `y` of equal length,
repetitions allowed, and all permutations `σᵢ`, if `x_j ≽₀ y_j` and `y_j ≽ᵢ x_{σᵢ(j)}` throughout
then all these comparisons are indifferences. -/
def FishburnCondition (R₀ : X → X → Prop) (R : N → X → X → Prop) : Prop :=
  ∀ (K : ℕ) (x y : Fin K → X) (σ : N → Equiv.Perm (Fin K)), (∀ k l, x k ≠ y l) →
    (∀ j, R₀ (x j) (y j)) → (∀ i j, R i (y j) (x (σ i j))) →
      (∀ j, IndiffPart R₀ (x j) (y j)) ∧ ∀ i j, IndiffPart (R i) (y j) (x (σ i j))

theorem utilitarianRationalizable_iff_real [Fintype N] {R₀ : X → X → Prop}
    {R : N → X → X → Prop} :
    UtilitarianRationalizable R₀ R ↔ UtilitarianRationalizableIn ℝ R₀ R := Iff.rfl

/-! ### Remarks in the text -/

/-- If `≽₀` is complete, the two conditions say that `u₀ = ∑ uᵢ` is a utility representation of
`≽₀`, p. 162. -/
theorem claim_11_5_complete [Fintype N] {R₀ : X → X → Prop} (hR₀ : CompleteRel R₀)
    (u : N → X → ℝ) :
    ((∀ x y, StrictPart R₀ x y → ∑ i, u i y < ∑ i, u i x) ∧
      ∀ x y, IndiffPart R₀ x y → ∑ i, u i x = ∑ i, u i y) ↔
      Represents (fun x => ∑ i, u i x) R₀ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine (represents_iff_of_complete hR₀).2 ⟨fun x y hxy => ?_, h1⟩
    by_cases hyx : R₀ y x
    · exact (h2 x y ⟨hxy, hyx⟩).ge
    · exact (h1 x y ⟨hxy, hyx⟩).le
  · exact fun h => ⟨fun x y => h.strict_iff.1, fun x y => h.indiff_iff.1⟩

/-- The system of inequalities (I)-(IV) in the proof, p. 163. -/
theorem claim_11_5_system [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (hR : ∀ i, IsPreference (R i)) :
    UtilitarianRationalizable R₀ R ↔ ∃ u : N → X → ℝ,
      (∀ x y, R₀ x y → ∑ i, u i y ≤ ∑ i, u i x) ∧
      (∀ x y, StrictPart R₀ x y → ∑ i, u i y < ∑ i, u i x) ∧
      (∀ i x y, R i x y → u i y ≤ u i x) ∧ ∀ i x y, StrictPart (R i) x y → u i y < u i x := by
  constructor
  · rintro ⟨u, h1, h2, h3⟩
    refine ⟨u, fun x y hxy => ?_, h2, fun i x y => (h1 i x y).1, fun i x y => (h1 i).strict_iff.1⟩
    by_cases hyx : R₀ y x
    · exact (h3 x y ⟨hxy, hyx⟩).ge
    · exact (h2 x y ⟨hxy, hyx⟩).le
  · rintro ⟨u, h1, h2, h3, h4⟩
    exact ⟨u, fun i => (represents_iff_of_complete (hR i).complete).2 ⟨h3 i, h4 i⟩, h2,
      fun x y h => le_antisymm (h1 y x h.2) (h1 x y h.1)⟩

/-! ### Necessity -/

/-- Necessity in Theorem 11.5. The lists need not be disjoint, the set of alternatives need not be
finite and `≽₀` need not be transitive. -/
theorem utilitarian_necessity {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (h : UtilitarianRationalizableIn K R₀ R) {L : ℕ} {x y : Fin L → X}
    {σ : N → Equiv.Perm (Fin L)} (h0 : ∀ j, R₀ (x j) (y j))
    (hi : ∀ i j, R i (y j) (x (σ i j))) :
    (∀ j, IndiffPart R₀ (x j) (y j)) ∧ ∀ i j, IndiffPart (R i) (y j) (x (σ i j)) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  have hle0 : ∀ j ∈ Finset.univ, ∑ i, u i (y j) ≤ ∑ i, u i (x j) := by
    intro j _
    by_cases hyx : R₀ (y j) (x j)
    · exact (h3 _ _ ⟨h0 j, hyx⟩).ge
    · exact (h2 _ _ ⟨h0 j, hyx⟩).le
  have hlei : ∀ i, ∀ j ∈ Finset.univ, u i (x (σ i j)) ≤ u i (y j) :=
    fun i j _ => (h1 i _ _).1 (hi i j)
  have hperm : ∀ i, ∑ j, u i (x (σ i j)) = ∑ j, u i (x j) := fun i =>
    Equiv.sum_comp (σ i) fun j => u i (x j)
  have hsi : ∀ i ∈ Finset.univ, ∑ j, u i (x j) ≤ ∑ j, u i (y j) := fun i _ =>
    (hperm i).symm.le.trans (Finset.sum_le_sum (hlei i))
  have hs0 := Finset.sum_le_sum hle0
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => u i (x j))] at hs0
  have heq := le_antisymm hs0 (Finset.sum_le_sum hsi)
  have heqi := (Finset.sum_eq_sum_iff_of_le hsi).1 heq.symm
  constructor
  · rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => u i (x j))] at heq
    have := (Finset.sum_eq_sum_iff_of_le hle0).1 heq
    intro j
    refine ⟨h0 j, ?_⟩
    by_contra hyx
    exact (h2 _ _ ⟨h0 j, hyx⟩).ne (this j (Finset.mem_univ j))
  · intro i j
    have h4 := (Finset.sum_eq_sum_iff_of_le (hlei i)).1
      ((hperm i).trans (heqi i (Finset.mem_univ i)))
    exact ⟨hi i j, (h1 i _ _).2 (h4 j (Finset.mem_univ j)).ge⟩

/-! ### Matching two lists -/

/-- If every function that increases along the preference `R` has a sum over the list `y` at least
as large as over the list `x`, then the two lists can be matched so that each `y j` is weakly
preferred to its partner. -/
theorem exists_matching [Finite X] {R : X → X → Prop} (hR : IsPreference R) {L : ℕ}
    {x y : Fin L → X}
    (h : ∀ f : X → ℚ, (∀ a b, R a b → f b ≤ f a) → ∑ j, f (x j) ≤ ∑ j, f (y j)) :
    ∃ σ : Equiv.Perm (Fin L), ∀ j, R (y j) (x (σ j)) := by
  classical
  obtain ⟨v, hv⟩ := theorem_1_1_countable hR
  let s := Tuple.sort fun j => v (x j)
  let t := Tuple.sort fun j => v (y j)
  have hs : Monotone fun j => v (x (s j)) := Tuple.monotone_sort fun j => v (x j)
  have ht : Monotone fun j => v (y (t j)) := Tuple.monotone_sort fun j => v (y j)
  have key : ∀ k, v (x (s k)) ≤ v (y (t k)) := by
    intro k
    by_contra hk
    rw [not_le] at hk
    let f : X → ℚ := fun a => if v (x (s k)) ≤ v a then 1 else 0
    have hf := h f fun a b hab => by
      have := (hv a b).1 hab
      simp only [f]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans this) h2
      · exact zero_le_one
      · exact le_rfl
    rw [← Equiv.sum_comp s, ← Equiv.sum_comp t fun j => f (y j)] at hf
    refine absurd hf (not_le.2 (Finset.sum_lt_sum (fun j _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩))
    · simp only [f]
      split_ifs with h1 h2
      · exact le_rfl
      · refine absurd (hs ?_) h2
        by_contra hj
        exact absurd (h1.trans (ht (not_le.1 hj).le)) (not_le.2 hk)
      · exact zero_le_one
      · exact le_rfl
    · simp only [f, not_le.2 hk, le_refl, ↓reduceIte, zero_lt_one]
  refine ⟨t.symm.trans s, fun j => (hv _ _).2 ?_⟩
  simpa using key (t.symm j)

/-! ### Cancellation -/

/-- The condition of Theorem 11.5 applied to a multiset of comparisons in which an alternative may
occur on both sides: such alternatives are cancelled with the transitivity of `≽₀`. -/
theorem FishburnCondition.multiset [Finite X] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (hc : FishburnCondition R₀ R) (ht : TransitiveRel R₀) (hR : ∀ i, IsPreference (R i))
    (M : Multiset (X × X)) (hM : ∀ p ∈ M, R₀ p.1 p.2)
    (hd : ∀ i, ∀ f : X → ℚ, (∀ a b, R i a b → f b ≤ f a) →
      (M.map fun p => f p.1).sum ≤ (M.map fun p => f p.2).sum) :
    (∀ p ∈ M, IndiffPart R₀ p.1 p.2) ∧ ∀ i, ∀ f : X → ℚ, (∀ a b, R i a b → f b ≤ f a) →
      (M.map fun p => f p.1).sum = (M.map fun p => f p.2).sum := by
  induction hn : M.card using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hdis : ∀ p ∈ M, ∀ q ∈ M, p.1 ≠ q.2
    · obtain ⟨l, rfl⟩ := Quot.exists_rep M
      have hsum : ∀ g : X × X → ℚ, ∑ j : Fin l.length, g (l.get j) =
          (Multiset.map g (l : Multiset (X × X))).sum := fun g => by
        rw [Multiset.map_coe, Multiset.sum_coe]
        exact Fin.sum_univ_fun_getElem l g
      have hmem : ∀ j, l.get j ∈ (l : Multiset (X × X)) := fun j => List.get_mem l j
      have hmatch : ∀ i, ∃ σ : Equiv.Perm (Fin l.length),
          ∀ j, R i (l.get j).2 (l.get (σ j)).1 := fun i =>
        exists_matching (hR i) (x := fun j => (l.get j).1) (y := fun j => (l.get j).2)
          fun f hf => by
            rw [hsum fun p => f p.1, hsum fun p => f p.2]
            exact hd i f hf
      choose σ hσ using hmatch
      obtain ⟨h1, h2⟩ := hc l.length (fun j => (l.get j).1) (fun j => (l.get j).2) σ
        (fun k m => hdis _ (hmem k) _ (hmem m)) (fun j => hM _ (hmem j)) hσ
      refine ⟨fun p hp => ?_, fun i f hf => ?_⟩
      · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (Multiset.mem_coe.1 hp)
        exact h1 j
      · have e1 := hsum fun p => f p.1
        have e2 := hsum fun p => f p.2
        refine e1.symm.trans (Eq.trans ?_ e2)
        rw [← Equiv.sum_comp (σ i)]
        exact Finset.sum_congr rfl fun j _ =>
          le_antisymm (hf _ _ (h2 i j).1) (hf _ _ (h2 i j).2)
    · push Not at hdis
      obtain ⟨⟨z, y⟩, hp, ⟨x, z'⟩, hq, hz⟩ := hdis
      obtain rfl : z = z' := hz
      obtain ⟨M₁, rfl⟩ := Multiset.exists_cons_of_mem hp
      rcases Multiset.mem_cons.1 hq with he | hq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨h1, h2⟩ := ih M₁.card (by rw [← hn, Multiset.card_cons]; lia) M₁
          (fun p hp => hM p (Multiset.mem_cons_of_mem hp))
          (fun i f hf => by simpa using hd i f hf) rfl
        have h0 := hM _ hp
        refine ⟨fun p hp => ?_, fun i f hf => by simpa using h2 i f hf⟩
        rcases Multiset.mem_cons.1 hp with rfl | hp
        · exact ⟨h0, h0⟩
        · exact h1 p hp
      · obtain ⟨M₂, rfl⟩ := Multiset.exists_cons_of_mem hq
        have h0 := hM _ hp
        have h0' := hM _ (Multiset.mem_cons_of_mem hq)
        simp only at h0 h0'
        obtain ⟨h1, h2⟩ := ih ((x, y) ::ₘ M₂).card
          (by rw [← hn]; simp only [Multiset.card_cons]; lia) ((x, y) ::ₘ M₂)
          (fun p hp => by
            rcases Multiset.mem_cons.1 hp with rfl | hp
            · exact ht _ _ _ h0' h0
            · exact hM p (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hp)))
          (fun i f hf => by
            have := hd i f hf
            simp only [Multiset.map_cons, Multiset.sum_cons] at this ⊢
            linarith) rfl
        have h3 := h1 (x, y) (Multiset.mem_cons_self _ _)
        refine ⟨fun p hp => ?_, fun i f hf => ?_⟩
        · rcases Multiset.mem_cons.1 hp with rfl | hp
          · exact ⟨h0, ht _ _ _ h3.2 h0'⟩
          · rcases Multiset.mem_cons.1 hp with rfl | hp
            · exact ⟨h0', ht _ _ _ h0 h3.2⟩
            · exact h1 p (Multiset.mem_cons_of_mem hp)
        · have := h2 i f hf
          simp only [Multiset.map_cons, Multiset.sum_cons] at this ⊢
          linarith

/-! ### Sufficiency -/

/-- The rows of the matrix in the proof, p. 163: `1_{N×{x}} - 1_{N×{y}}` for `x ≽₀ y` and
`1_{(i,x)} - 1_{(i,y)}` for `x ≽ᵢ y`. -/
def utilitarianRow [DecidableEq X] [DecidableEq N] (R₀ : X → X → Prop) (R : N → X → X → Prop) :
    {p : X × X // R₀ p.1 p.2} ⊕ {q : N × X × X // R q.1 q.2.1 q.2.2} → N × X → ℚ
  | Sum.inl p, k => (if p.1.1 = k.2 then 1 else 0) - if p.1.2 = k.2 then 1 else 0
  | Sum.inr q, k => if q.1.1 = k.1 then
      (if q.1.2.1 = k.2 then 1 else 0) - (if q.1.2.2 = k.2 then 1 else 0) else 0

/-- The rows of types (II) and (IV), those of strict comparisons. -/
def utilitarianStrict (R₀ : X → X → Prop) (R : N → X → X → Prop) :
    {p : X × X // R₀ p.1 p.2} ⊕ {q : N × X × X // R q.1 q.2.1 q.2.2} → Prop
  | Sum.inl p => StrictPart R₀ p.1.1 p.1.2
  | Sum.inr q => StrictPart (R q.1.1) q.1.2.1 q.1.2.2

/-- Sufficiency in Theorem 11.5, with utilities in an arbitrary ordered field. -/
theorem utilitarian_sufficiency (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite X] [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop} (ht : TransitiveRel R₀)
    (hR : ∀ i, IsPreference (R i)) (hc : FishburnCondition R₀ R) :
    UtilitarianRationalizableIn K R₀ R := by
  classical
  cases nonempty_fintype X
  have hrow0 : ∀ (θ : N × X → K) (p : {p : X × X // R₀ p.1 p.2}),
      (fun k => (utilitarianRow R₀ R (Sum.inl p) k : K)) ⬝ᵥ θ =
        ∑ i, θ (i, p.1.1) - ∑ i, θ (i, p.1.2) := by
    intro θ p
    simp only [dotProduct, utilitarianRow, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sub_mul, Finset.sum_sub_distrib, apply_ite (Rat.cast (K := K))]
  have hrowi : ∀ (θ : N × X → K) (q : {q : N × X × X // R q.1 q.2.1 q.2.2}),
      (fun k => (utilitarianRow R₀ R (Sum.inr q) k : K)) ⬝ᵥ θ =
        θ (q.1.1, q.1.2.1) - θ (q.1.1, q.1.2.2) := by
    intro θ q
    simp only [dotProduct, utilitarianRow, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q.1.1]
    · simp [sub_mul, Finset.sum_sub_distrib, apply_ite (Rat.cast (K := K))]
    · intro i _ hi
      simp [hi.symm]
    · simp
  by_contra hno
  have hcert := (integer_marked K (utilitarianRow R₀ R) (utilitarianStrict R₀ R)).not.1 (by
    rintro ⟨θ, h1, h2⟩
    have h3 : ∀ r, 0 ≤ (fun k => (utilitarianRow R₀ R r k : K)) ⬝ᵥ θ := fun r => by
      by_cases hs : utilitarianStrict R₀ R r
      · exact (h2 r hs).le
      · exact h1 r hs
    refine hno ⟨fun i x => θ (i, x), fun i x y => ⟨fun h => ?_, fun h => ?_⟩, fun x y h => ?_,
      fun x y h => ?_⟩
    · have := h3 (Sum.inr ⟨(i, x, y), h⟩)
      rw [hrowi] at this
      exact sub_nonneg.1 this
    · by_contra hn
      have hs := (hR i).complete.strictPart_iff.2 hn
      have := h2 (Sum.inr ⟨(i, y, x), hs.1⟩) hs
      rw [hrowi] at this
      exact absurd h (not_le.2 (sub_pos.1 this))
    · have := h2 (Sum.inl ⟨(x, y), h.1⟩) h
      rw [hrow0] at this
      exact sub_pos.1 this
    · have h4 := h3 (Sum.inl ⟨(x, y), h.1⟩)
      have h5 := h3 (Sum.inl ⟨(y, x), h.2⟩)
      rw [hrow0] at h4 h5
      exact le_antisymm (sub_nonneg.1 h5) (sub_nonneg.1 h4))
  rw [not_not] at hcert
  obtain ⟨z, hz, r, hr, hzr⟩ := hcert
  -- the certificate, tested against a function `f` for agent `i`
  have htest : ∀ (i : N) (f : X → ℚ),
      ∑ p : {p : X × X // R₀ p.1 p.2}, (z (Sum.inl p) : ℚ) * (f p.1.1 - f p.1.2) +
        ∑ q : {q : N × X × X // R q.1 q.2.1 q.2.2}, (z (Sum.inr q) : ℚ) *
          (if q.1.1 = i then f q.1.2.1 - f q.1.2.2 else 0) = 0 := by
    intro i f
    have h1 : ∑ c, f c * ∑ r, (z r : ℚ) * utilitarianRow R₀ R r (i, c) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hz, mul_zero]
    simp only [Finset.mul_sum] at h1
    rw [Finset.sum_comm, Fintype.sum_sum_type] at h1
    refine Eq.trans ?_ h1
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
      (Finset.sum_congr rfl fun q _ => ?_)
    · simp only [utilitarianRow, mul_left_comm (f _), ← Finset.mul_sum]
      simp [mul_sub, Finset.sum_sub_distrib]
    · simp only [utilitarianRow, mul_left_comm (f _), ← Finset.mul_sum]
      split_ifs with h
      · simp [mul_sub, Finset.sum_sub_distrib]
      · simp
  let M : Multiset (X × X) := ∑ p : {p : X × X // R₀ p.1 p.2}, z (Sum.inl p) • {p.1}
  have hMsum : ∀ g : X × X → ℚ, (M.map g).sum =
      ∑ p : {p : X × X // R₀ p.1 p.2}, (z (Sum.inl p) : ℚ) * g p.1 := by
    intro g
    let φ : Multiset (X × X) →+ ℚ :=
      Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom g)
    have hφ : ∀ m, φ m = (m.map g).sum := fun _ => rfl
    rw [← hφ, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_nsmul, hφ, Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul]
  have hMR : ∀ p ∈ M, R₀ p.1 p.2 := by
    intro p hp
    obtain ⟨q, -, hq⟩ := Multiset.mem_sum.1 hp
    obtain rfl := Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul hq)
    exact q.2
  have hterm : ∀ (i : N) (f : X → ℚ), (∀ a b, R i a b → f b ≤ f a) →
      ∀ q ∈ (Finset.univ : Finset {q : N × X × X // R q.1 q.2.1 q.2.2}),
        0 ≤ (z (Sum.inr q) : ℚ) * (if q.1.1 = i then f q.1.2.1 - f q.1.2.2 else 0) := by
    intro i f hf q _
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    split_ifs with h
    · exact sub_nonneg.2 (hf _ _ (h ▸ q.2))
    · exact le_rfl
  have hdiff : ∀ f : X → ℚ, (M.map fun p => f p.1).sum - (M.map fun p => f p.2).sum =
      ∑ p : {p : X × X // R₀ p.1 p.2}, (z (Sum.inl p) : ℚ) * (f p.1.1 - f p.1.2) := by
    intro f
    rw [hMsum fun p => f p.1, hMsum fun p => f p.2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => (mul_sub _ _ _).symm
  obtain ⟨h1, h2⟩ := hc.multiset ht hR M hMR fun i f hf => by
    have h3 := htest i f
    have h4 := Finset.sum_nonneg (hterm i f hf)
    have h5 := hdiff f
    linarith
  rcases r with p | ⟨⟨i, a, b⟩, hab⟩
  · have hp : p.1 ∈ M := Multiset.mem_sum.2 ⟨p, Finset.mem_univ p,
      Multiset.mem_nsmul.2 ⟨hzr.ne', Multiset.mem_singleton_self _⟩⟩
    exact hr.2 (h1 _ hp).2
  · let f : X → ℚ := fun c => if R i c a then 1 else 0
    have hf : ∀ c d, R i c d → f d ≤ f c := by
      intro c d hcd
      simp only [f]
      split_ifs with h3 h4
      · exact le_rfl
      · exact absurd ((hR i).trans _ _ _ hcd h3) h4
      · exact zero_le_one
      · exact le_rfl
    have h3 := htest i f
    rw [← hdiff f, h2 i f hf, sub_self, zero_add,
      Finset.sum_eq_zero_iff_of_nonneg (hterm i f hf)] at h3
    have h4 := h3 ⟨(i, a, b), hab⟩ (Finset.mem_univ _)
    have h5 : ¬ R i b a := hr.2
    simp only [f, (hR i).refl a, h5, ↓reduceIte, sub_zero, mul_one, Nat.cast_eq_zero] at h4
    exact hzr.ne' h4

/-- Theorem 11.5 with utilities in an arbitrary ordered field `K`. -/
theorem theorem_11_5_field (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite X] [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop} (ht : TransitiveRel R₀)
    (hR : ∀ i, IsPreference (R i)) :
    UtilitarianRationalizableIn K R₀ R ↔ FishburnCondition R₀ R :=
  ⟨fun h _ _ _ _ _ h0 hi => utilitarian_necessity h h0 hi,
    utilitarian_sufficiency K ht hR⟩

/-- **Theorem 11.5** (Fishburn; Chambers-Echenique, pp. 162-163). Let `X` be finite, `≽₀` a
transitive relation and `≽₁, …, ≽ₙ` preference relations on `X`. Then `≽₀` is utilitarian
rationalizable by `≽₁, …, ≽ₙ` iff for all finite disjoint sequences `x`, `y` of equal length and all
permutations `σᵢ` with `x_j ≽₀ y_j` and `y_j ≽ᵢ x_{σᵢ(j)}` for all `i`, `j`, all these comparisons
are indifferences. -/
theorem theorem_11_5 [Finite X] [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (ht : TransitiveRel R₀) (hR : ∀ i, IsPreference (R i)) :
    UtilitarianRationalizable R₀ R ↔ FishburnCondition R₀ R := theorem_11_5_field ℝ ht hR

/-- Rational utilities are enough: a relation that is utilitarian rationalizable with real utilities
is so with rational ones. -/
theorem claim_11_5_rational [Finite X] [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (ht : TransitiveRel R₀) (hR : ∀ i, IsPreference (R i)) :
    UtilitarianRationalizable R₀ R ↔ UtilitarianRationalizableIn ℚ R₀ R :=
  (theorem_11_5 ht hR).trans (theorem_11_5_field ℚ ht hR).symm

/-- The same characterization without the word disjoint: the condition then ranges over more
sequences but is equivalent. -/
theorem theorem_11_5_all_sequences [Finite X] [Fintype N] {R₀ : X → X → Prop}
    {R : N → X → X → Prop} (ht : TransitiveRel R₀) (hR : ∀ i, IsPreference (R i)) :
    UtilitarianRationalizable R₀ R ↔
      ∀ (K : ℕ) (x y : Fin K → X) (σ : N → Equiv.Perm (Fin K)), (∀ j, R₀ (x j) (y j)) →
        (∀ i j, R i (y j) (x (σ i j))) →
          (∀ j, IndiffPart R₀ (x j) (y j)) ∧ ∀ i j, IndiffPart (R i) (y j) (x (σ i j)) :=
  ⟨fun h _ _ _ _ h0 hi => utilitarian_necessity (K := ℝ) h h0 hi,
    fun h => (theorem_11_5 ht hR).2 fun K x y σ _ => h K x y σ⟩

/-! ### Examples -/

/-- The sequences of length one: a utilitarian society never goes against a unanimous strict
opinion, nor against a unanimous weak one that is strict for somebody. -/
theorem utilitarian_pareto [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (h : UtilitarianRationalizable R₀ R) {x y : X} (hall : ∀ i, R i y x) :
    ¬ StrictPart R₀ x y ∧ ((∃ i, StrictPart (R i) y x) → ¬ R₀ x y) := by
  have key : R₀ x y → IndiffPart R₀ x y ∧ ∀ i, IndiffPart (R i) y x := fun h0 => by
    obtain ⟨h1, h2⟩ := utilitarian_necessity (K := ℝ) h (L := 1) (x := fun _ => x)
      (y := fun _ => y) (σ := fun _ => Equiv.refl _) (fun _ => h0) fun i _ => hall i
    exact ⟨h1 0, fun i => h2 i 0⟩
  exact ⟨fun hs => hs.2 (key hs.1).1.2, fun ⟨i, hi⟩ h0 => hi.2 ((key h0).2 i).2⟩

/-- An instance of Theorem 11.5: two agents with exactly opposed strict preferences over three
alternatives and the society `1 ∼ 2 ≻ 0`. -/
theorem utilitarian_instance :
    ∃ (R₀ : Fin 3 → Fin 3 → Prop) (R : Fin 2 → Fin 3 → Fin 3 → Prop), IsPreference R₀ ∧
      (∀ i, IsStrictPreference (R i)) ∧ (∀ x y, R 0 x y ↔ R 1 y x) ∧ StrictPart R₀ 1 0 ∧
      IndiffPart R₀ 1 2 ∧ UtilitarianRationalizable R₀ R ∧ FishburnCondition R₀ R := by
  let v : Fin 2 → Fin 3 → ℕ := ![![0, 2, 3], ![2, 1, 0]]
  let w : Fin 3 → ℕ := ![2, 3, 3]
  have hw : ∀ x, w x = ∑ i, v i x := by decide
  have hinj : ∀ i x y, v i x = v i y → x = y := by decide
  have h0 : IsPreference fun x y => w y ≤ w x :=
    ⟨fun x y => le_total _ _, fun _ _ _ h h' => h'.trans h⟩
  have h1 : ∀ i, IsStrictPreference fun x y => v i y ≤ v i x := fun i =>
    ⟨fun x y => le_total _ _, fun _ _ _ h h' => h'.trans h,
      fun x y hne h h' => hne (hinj i x y (le_antisymm h' h))⟩
  have h2 : UtilitarianRationalizable (fun x y => w y ≤ w x) fun i x y => v i y ≤ v i x := by
    have hs : ∀ x, ∑ i, (v i x : ℝ) = (w x : ℝ) := fun x => by
      rw [hw]
      push_cast
      rfl
    refine ⟨fun i x => (v i x : ℝ), fun i x y => Nat.cast_le.symm, fun x y h => ?_,
      fun x y h => ?_⟩
    · rw [hs, hs]
      exact Nat.cast_lt.2 (not_le.1 h.2)
    · rw [hs, hs]
      exact congrArg _ (le_antisymm h.2 h.1)
  exact ⟨_, _, h0, h1, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, h2,
    (theorem_11_5 h0.trans fun i => (h1 i).isPreference).1 h2⟩

/-- The transitivity of `≽₀` cannot be dropped in Theorem 11.5: a cycle `0 ≻₀ 1 ≻₀ 2 ≻₀ 0` with two
agents ranking `0, 1, 2` and `2, 0, 1` satisfies the condition on disjoint sequences and is not
utilitarian rationalizable. -/
theorem theorem_11_5_needs_transitive :
    ∃ (R₀ : Fin 3 → Fin 3 → Prop) (R : Fin 2 → Fin 3 → Fin 3 → Prop), CompleteRel R₀ ∧
      (∀ i, IsPreference (R i)) ∧ FishburnCondition R₀ R ∧ ¬ UtilitarianRationalizable R₀ R := by
  let v : Fin 2 → Fin 3 → ℕ := ![![2, 1, 0], ![1, 0, 2]]
  refine ⟨fun x y => y ≠ x + 2, fun i x y => v i y ≤ v i x, by unfold CompleteRel; decide,
    fun i => ⟨fun x y => le_total _ _, fun _ _ _ h h' => h'.trans h⟩, ?_, ?_⟩
  · intro K x y σ hdis h0 hi
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · exact ⟨fun j => j.elim0, fun _ j => j.elim0⟩
    · exfalso
      have h1 : ∀ a b : Fin 3, b ≠ a + 2 → a ≠ b → b = a + 1 := by decide
      have h2 : ∀ a b : Fin 3, a ≠ b + 1 → b ≠ a + 1 → a = b := by decide
      have h3 : ∀ a : Fin 3, ∃ i, ¬ v i a ≤ v i (a + 1) := by decide
      have hy : ∀ j, y j = x j + 1 := fun j => h1 _ _ (h0 j) (hdis j j)
      have hx : ∀ j k, x j = x k := fun j k =>
        h2 _ _ (hy k ▸ hdis j k) (hy j ▸ hdis k j)
      obtain ⟨i, hn⟩ := h3 (x ⟨0, hK⟩)
      have := hi i ⟨0, hK⟩
      rw [hy, hx (σ i ⟨0, hK⟩) ⟨0, hK⟩] at this
      exact hn this
  · rintro ⟨u, -, h, -⟩
    have h1 := h 0 1 ⟨by decide, by decide⟩
    have h2 := h 1 2 ⟨by decide, by decide⟩
    have h3 := h 2 0 ⟨by decide, by decide⟩
    exact lt_asymm (h1.trans h3) h2

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Euclidean rationalizable profiles: the two constructions

Chambers and Echenique, *Revealed Preference Theory*, §11.2.1, pp. 164-166: policy positions are
points of `ℝᵈ`, a voter with ideal point `y` ranks positions by their distance to `y`
(`MWG.SocialChoice.euclidPref y`), and a profile on an abstract set `X` is Euclidean rationalizable
when alternatives and ideal points can be placed in `ℝᵈ` accordingly.

This module has the "if" half of Theorem 11.6: every profile is rationalizable when
`d ≥ |X| - 1` (`rationalizable_of_card_alternatives`, with one placement of the alternatives for all
profiles) and when `d ≥ |N|` (`rationalizable_of_card_agents`).

Departures. The book places the alternatives of the first construction on the unit vectors of
`ℝᵈ⁺¹` and identifies a hyperplane with `ℝᵈ`; we place them at the origin and the unit vectors of
`ℝᵈ` (the book's version is `claim_11_2_simplex` and `claim_11_2_simplex_ideal_point`). The printed
ideal point has the wrong sign (`claim_11_2_simplex_ideal_point_printed_false`). For the second
construction the book uses the implicit function theorem; the same equation is quadratic along a
line, and the intermediate value theorem is enough (`claim_11_2_perturbation`).
-/

namespace CE.SocialChoice

open CE.Foundations

/-- The space `ℝᵈ` of policy positions with its Euclidean norm, p. 164. -/
abbrev PolicySpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

variable {N X : Type*}

/-- A profile `R` of relations on `X` is Euclidean rationalizable in dimension `d`, p. 164: there
are a placement `ρ` (not necessarily one-to-one) and ideal points `y` such that agent `i` ranks
alternatives by the distance of their positions to `y i`. -/
def EuclideanRationalizable (d : ℕ) (R : N → X → X → Prop) : Prop :=
  ∃ (ρ : X → PolicySpace d) (y : N → PolicySpace d),
    ∀ i x z, R i x z ↔ MWG.SocialChoice.euclidPref (y i) (ρ x) (ρ z)

/-- Euclidean preferences compare squared distances. -/
theorem euclidPref_iff_sq {E : Type*} [NormedAddCommGroup E] (y a b : E) :
    MWG.SocialChoice.euclidPref y a b ↔ ‖a - y‖ ^ 2 ≤ ‖b - y‖ ^ 2 :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- If squared distances are a constant minus a utility, the distance represents the preference. -/
theorem euclidPref_iff_of_sq {E : Type*} [NormedAddCommGroup E] {R : X → X → Prop} {u : X → ℝ}
    (hu : Represents u R) {ρ : X → E} {y : E} {c : ℝ} (h : ∀ x, ‖ρ x - y‖ ^ 2 = c - u x) (x z : X) :
    R x z ↔ MWG.SocialChoice.euclidPref y (ρ x) (ρ z) := by
  rw [euclidPref_iff_sq, h, h, hu x z]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Rationalizable profiles consist of preference relations. -/
theorem EuclideanRationalizable.isPreference {d : ℕ} {R : N → X → X → Prop}
    (h : EuclideanRationalizable d R) (i : N) : IsPreference (R i) := by
  obtain ⟨ρ, y, h⟩ := h
  refine ⟨fun x z => ?_, fun a b c hab hbc => ?_⟩
  · rw [h, h]
    exact le_total _ _
  · rw [h] at hab hbc ⊢
    exact le_trans hab hbc

/-- Restricting a rationalizable profile to some agents and alternatives, with repetitions allowed,
keeps it rationalizable. -/
theorem EuclideanRationalizable.comp {N' X' : Type*} {d : ℕ} {R : N → X → X → Prop}
    (h : EuclideanRationalizable d R) (g : N' → N) (f : X' → X) :
    EuclideanRationalizable d fun i x z => R (g i) (f x) (f z) := by
  obtain ⟨ρ, y, h⟩ := h
  exact ⟨fun x => ρ (f x), fun i => y (g i), fun i x z => h _ _ _⟩

/-! ### At most `d + 1` alternatives -/

/-- Expansion of the squared distance. -/
theorem euclidean_dist_sq {d : ℕ} (a y : PolicySpace d) :
    ‖a - y‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a y + ‖y‖ ^ 2 := norm_sub_sq_real a y

/-- At most `d + 1` alternatives can be placed in `ℝᵈ` once and for all: whatever the utility `u`,
some ideal point has squared distances equal to a constant minus `u`. -/
theorem euclidean_common_placement [Fintype X] {d : ℕ} (h : Fintype.card X ≤ d + 1) :
    ∃ ρ : X → PolicySpace d, ∀ u : X → ℝ, ∃ (y : PolicySpace d) (c : ℝ),
      ∀ x, ‖ρ x - y‖ ^ 2 = c - u x := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, fun u => ⟨0, 0, fun x => (hX.false x).elim⟩⟩
  have hc : Fintype.card {x : X // x ≠ x₀} ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    lia
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun x => if hx : x = x₀ then 0 else EuclideanSpace.single (g ⟨x, hx⟩) 1, fun u => ?_⟩
  let y : PolicySpace d := WithLp.toLp 2
    (Function.extend g (fun x => (u x - u x₀ + 1) / 2) 0)
  refine ⟨y, ‖y‖ ^ 2 + u x₀, fun x => ?_⟩
  rw [euclidean_dist_sq]
  by_cases hx : x = x₀
  · simp only [hx, ↓reduceDIte, norm_zero, inner_zero_left]
    ring
  · have hy : y (g ⟨x, hx⟩) = (u x - u x₀ + 1) / 2 :=
      g.injective.extend_apply (fun x => (u x - u x₀ + 1) / 2) 0 ⟨x, hx⟩
    simp only [hx, ↓reduceDIte, PiLp.norm_single, EuclideanSpace.inner_single_left,
      map_one, one_mul, norm_one, hy]
    ring

/-- **Theorem 11.6**, "if" with `d ≥ |X| - 1` (Chambers-Echenique, p. 165), for any set of agents:
one placement of the alternatives serves every profile of preference relations. -/
theorem rationalizable_of_card_alternatives [Fintype X] {d : ℕ} (h : Fintype.card X - 1 ≤ d) :
    ∃ ρ : X → PolicySpace d, ∀ R : N → X → X → Prop, (∀ i, IsPreference (R i)) →
      ∃ y : N → PolicySpace d,
        ∀ i x z, R i x z ↔ MWG.SocialChoice.euclidPref (y i) (ρ x) (ρ z) := by
  obtain ⟨ρ, hρ⟩ := euclidean_common_placement (X := X) (d := d) (by lia)
  refine ⟨ρ, fun R hR => ?_⟩
  choose u hu using fun i => theorem_1_1_countable (hR i)
  choose y c hy using fun i => hρ (u i)
  exact ⟨y, fun i => euclidPref_iff_of_sq (hu i) (hy i)⟩

/-- In the simplex construction of p. 165, the unit vector `1ₘ` is weakly closer than `1ₗ` to `y`
iff `yₘ ≥ yₗ`, and strictly closer iff `yₘ > yₗ`. -/
theorem claim_11_2_simplex {ι : Type*} [Fintype ι] [DecidableEq ι] (y : EuclideanSpace ℝ ι)
    (m l : ι) :
    (‖EuclideanSpace.single m (1 : ℝ) - y‖ ≤ ‖EuclideanSpace.single l (1 : ℝ) - y‖ ↔ y l ≤ y m) ∧
    (‖EuclideanSpace.single m (1 : ℝ) - y‖ < ‖EuclideanSpace.single l (1 : ℝ) - y‖ ↔
      y l < y m) := by
  have key : ∀ m l : ι,
      (‖EuclideanSpace.single m (1 : ℝ) - y‖ ≤ ‖EuclideanSpace.single l (1 : ℝ) - y‖ ↔
        y l ≤ y m) := by
    intro m l
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real]
    simp only [PiLp.norm_single, EuclideanSpace.inner_single_left, map_one, one_mul, norm_one]
    constructor <;> intro h <;> linarith
  exact ⟨key m l, by rw [← not_le, ← not_le, key l m]⟩

/-- The corrected ideal point of p. 165: with `yₗ = α (u l + λ)` and `α > 0`, the preference with
utility `u` is the Euclidean one. Suitable `λ > 0` and `α` put `y` in the simplex. -/
theorem claim_11_2_simplex_ideal_point {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (u : ι → ℝ) : ∃ α lam : ℝ, 0 < α ∧ 0 < lam ∧ (∀ l, 0 < α * (u l + lam)) ∧
      ∑ l, α * (u l + lam) = 1 ∧
      ∀ m l, u l ≤ u m ↔ MWG.SocialChoice.euclidPref (WithLp.toLp 2 fun l => α * (u l + lam))
        (EuclideanSpace.single m (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) := by
  let lam : ℝ := ∑ l, |u l| + 1
  have hl : ∀ l, 0 < u l + lam := fun l => by
    have h1 : |u l| ≤ ∑ l, |u l| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (u i)) (Finset.mem_univ l)
    have h2 := neg_abs_le (u l)
    simp only [lam]
    linarith
  have hS : 0 < ∑ l, (u l + lam) := Finset.sum_pos (fun l _ => hl l) Finset.univ_nonempty
  refine ⟨(∑ l, (u l + lam))⁻¹, lam, inv_pos.2 hS, ?_, fun l => mul_pos (inv_pos.2 hS) (hl l),
    ?_, fun m l => ?_⟩
  · have : 0 ≤ ∑ l, |u l| := Finset.sum_nonneg fun l _ => abs_nonneg _
    simp only [lam]
    linarith
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']
  · refine Iff.trans ?_ (claim_11_2_simplex _ m l).1.symm
    simp only [mul_le_mul_iff_right₀ (inv_pos.2 hS), add_le_add_iff_right]

/-- The ideal point printed on p. 165, `yₗ = α (-u l + λ)`, ranks the alternatives in the opposite
way, whatever `α > 0` and `λ`. -/
theorem claim_11_2_simplex_ideal_point_reversed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {α : ℝ} (hα : 0 < α) (lam : ℝ) (m l : ι) :
    MWG.SocialChoice.euclidPref (WithLp.toLp 2 fun l => α * (-u l + lam))
        (EuclideanSpace.single m (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) ↔ u m ≤ u l := by
  refine (claim_11_2_simplex _ m l).1.trans ?_
  simp only [mul_le_mul_iff_right₀ hα, add_le_add_iff_right, neg_le_neg_iff]

/-- With two alternatives and utility `(1, 0)` no choice of `α > 0` and `λ` makes the ideal point
printed on p. 165 represent the preference. -/
theorem claim_11_2_simplex_ideal_point_printed_false :
    ∃ u : Fin 2 → ℝ, ∀ α lam : ℝ, 0 < α →
      ¬ ∀ m l, u l ≤ u m ↔ MWG.SocialChoice.euclidPref (WithLp.toLp 2 fun l => α * (-u l + lam))
        (EuclideanSpace.single m (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) := by
  refine ⟨![1, 0], fun α lam hα h => ?_⟩
  have := (h 0 1).trans (claim_11_2_simplex_ideal_point_reversed _ hα lam 0 1)
  norm_num at this

/-! ### At most `d` agents -/

/-- The perturbation argument of pp. 165-166 without the implicit function theorem: for some
`α > 0` every alternative has a point `z = ρ x` that solves `-α (z · z) + zᵢ = uᵢ x` for all `i`. -/
theorem claim_11_2_perturbation [Finite X] {d : ℕ} (u : Fin d → X → ℝ) :
    ∃ α : ℝ, 0 < α ∧ ∃ ρ : X → PolicySpace d, ∀ i x, -α * ‖ρ x‖ ^ 2 + ρ x i = u i x := by
  have := Fintype.ofFinite X
  let B : ℝ := 1 + ∑ x, ∑ i, (u i x + 1) ^ 2
  have hS : ∀ x, ∑ i, (u i x + 1) ^ 2 ≤ B := fun x => by
    have h := Finset.single_le_sum (f := fun x => ∑ i, (u i x + 1) ^ 2)
      (fun x _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ x)
    simp only [B]
    linarith
  have hB : 0 < B := by
    have : 0 ≤ ∑ x, ∑ i, (u i x + 1) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [B]
    linarith
  have hex : ∀ x, ∃ t : ℝ, B⁻¹ * ∑ i, (u i x + t) ^ 2 = t := by
    intro x
    have hf : ContinuousOn (fun t : ℝ => t - B⁻¹ * ∑ i, (u i x + t) ^ 2) (Set.Icc 0 1) := by
      fun_prop
    have h0 : (0 : ℝ) ∈ Set.Icc ((0 : ℝ) - B⁻¹ * ∑ i, (u i x + 0) ^ 2)
        (1 - B⁻¹ * ∑ i, (u i x + 1) ^ 2) := by
      constructor
      · have : 0 ≤ B⁻¹ * ∑ i, (u i x + 0) ^ 2 :=
          mul_nonneg (inv_pos.2 hB).le (Finset.sum_nonneg fun i _ => sq_nonneg _)
        linarith
      · have := mul_le_mul_of_nonneg_left (hS x) (inv_pos.2 hB).le
        rw [inv_mul_cancel₀ hB.ne'] at this
        linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hf h0
    exact ⟨t, by simp only at ht; linarith⟩
  choose t ht using hex
  refine ⟨B⁻¹, inv_pos.2 hB, fun x => WithLp.toLp 2 fun i => u i x + t x, fun i x => ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination -ht x

/-- For `α > 0` the function `z ↦ -α (z · z) + zᵢ` represents the Euclidean preference with ideal
point `1ᵢ / (2 α)`, p. 166. -/
theorem claim_11_2_quadratic_euclidean {d : ℕ} {α : ℝ} (hα : 0 < α) (i : Fin d) :
    Represents (fun z : PolicySpace d => -α * ‖z‖ ^ 2 + z i)
      (MWG.SocialChoice.euclidPref (EuclideanSpace.single i (1 / (2 * α)))) := by
  intro a b
  rw [euclidPref_iff_sq, euclidean_dist_sq, euclidean_dist_sq]
  simp only [EuclideanSpace.inner_single_right, conj_trivial]
  have h : ∀ s : ℝ, 2 * (1 / (2 * α) * s) = α⁻¹ * s := fun s => by field_simp
  rw [h, h, ← mul_le_mul_iff_right₀ hα]
  have h2 : ∀ s t : ℝ, α * (s - α⁻¹ * t + ‖EuclideanSpace.single i (1 / (2 * α))‖ ^ 2) =
      α * s - t + α * ‖EuclideanSpace.single i (1 / (2 * α))‖ ^ 2 := fun s t => by field_simp
  rw [h2, h2]
  constructor <;> intro h <;> linarith

/-- **Theorem 11.6**, "if" with `d ≥ |N|` (Chambers-Echenique, pp. 165-166). -/
theorem rationalizable_of_card_agents [Finite X] [Fintype N] {d : ℕ} (h : Fintype.card N ≤ d)
    (R : N → X → X → Prop) (hR : ∀ i, IsPreference (R i)) : EuclideanRationalizable d R := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (h.trans_eq (Fintype.card_fin d).symm)
  choose u hu using fun i => theorem_1_1_countable (hR i)
  obtain ⟨α, hα, ρ, hρ⟩ := claim_11_2_perturbation (Function.extend e u 0)
  refine ⟨ρ, fun i => EuclideanSpace.single (e i) (1 / (2 * α)), fun i x z => ?_⟩
  refine Iff.trans ?_ (claim_11_2_quadratic_euclidean hα (e i) (ρ x) (ρ z)).symm
  simp only [hρ, e.injective.extend_apply]
  exact hu i x z

/-- **Theorem 11.6**, the "if" half: no profile of preference relations refutes the Euclidean model
in dimension `d ≥ min (|X| - 1) |N|`. -/
theorem theorem_11_6_sufficiency [Fintype X] [Fintype N] {d : ℕ}
    (h : min (Fintype.card X - 1) (Fintype.card N) ≤ d) (R : N → X → X → Prop)
    (hR : ∀ i, IsPreference (R i)) : EuclideanRationalizable d R := by
  rcases min_le_iff.1 h with h | h
  · obtain ⟨ρ, hρ⟩ := rationalizable_of_card_alternatives (N := N) h
    exact ⟨ρ, hρ R hR⟩
  · exact rationalizable_of_card_agents h R hR

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# When the Euclidean model can be refuted: Theorem 11.6

Chambers and Echenique, *Revealed Preference Theory*, §11.2.1, pp. 165-168 and 173: all profiles of
preference relations on `X` are Euclidean rationalizable in dimension `d` iff
`d ≥ min (|X| - 1) |N|` (`theorem_11_6`). The refuting profile is the book's: `d + 1` agents,
`d + 2` alternatives `x₀, …, x_{d+1}`, and agent `i` likes `x_i` best and is indifferent between all
others (`topProfile`).

Preferences are weak orders, as in Chapter 1. For profiles of strict preferences the theorem is
false: `claim_11_2_strict_profiles`.

The proof of non-representability is not the book's. The book maps spheres to hyperplanes by an
inversion (`CESocialChoice.EuclideanInversion`); here an affine dependence `μ` of the `d + 2`
positions is used directly, which needs no separate case `d = 1`, and which also covers agents with
linear preferences, as claimed on p. 173 (`claim_11_3_linear_preferences`). The other remark on
p. 173, on placements that depend on the profile, is `claim_11_3_common_placement`.
-/

namespace CE.SocialChoice

open CE.Foundations

variable {N X : Type*}

/-! ### Affine dependence -/

/-- More than `d + 1` points of `ℝᵈ` are affinely dependent. The dependence can be oriented so that
the weighted sum of squared lengths is at most zero. -/
theorem euclidean_affine_dependence [Fintype X] {d : ℕ} (h : d + 1 < Fintype.card X)
    (p : X → PolicySpace d) : ∃ μ : X → ℝ, (∃ x, μ x ≠ 0) ∧ ∑ x, μ x = 0 ∧ ∑ x, μ x • p x = 0 ∧
      ∑ x, μ x * ‖p x‖ ^ 2 ≤ 0 := by
  have hn : ¬ LinearIndependent ℝ fun x => ((p x, 1) : PolicySpace d × ℝ) := fun hl => by
    have := hl.fintype_card_le_finrank
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] at this
    lia
  obtain ⟨g, hg, hne⟩ := Fintype.not_linearIndependent_iff.1 hn
  have h1 : ∑ x, g x = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hg
  have h2 : ∑ x, g x • p x = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hg
  rcases le_total (∑ x, g x * ‖p x‖ ^ 2) 0 with hc | hc
  · exact ⟨g, hne, h1, h2, hc⟩
  · refine ⟨fun x => -g x, ?_, ?_, ?_, ?_⟩
    · simpa using hne
    · simp [h1]
    · simp [h2]
    · simpa using hc

/-- Along an affine dependence the weighted sum of `a ‖p x‖² + ⟪q, p x⟫ + c` depends on the squared
lengths only. -/
theorem euclidean_dependence_sum [Fintype X] {d : ℕ} {p : X → PolicySpace d} {μ : X → ℝ}
    (h1 : ∑ x, μ x = 0) (h2 : ∑ x, μ x • p x = 0) (a c : ℝ) (q : PolicySpace d) :
    ∑ x, μ x * (a * ‖p x‖ ^ 2 + inner ℝ q (p x) + c) = a * ∑ x, μ x * ‖p x‖ ^ 2 := by
  have h3 : ∑ x, μ x * inner ℝ q (p x) = 0 := by
    have := congrArg (inner ℝ q) h2
    simpa [inner_sum, inner_smul_right] using this
  have : ∀ x, μ x * (a * ‖p x‖ ^ 2 + inner ℝ q (p x) + c) =
      a * (μ x * ‖p x‖ ^ 2) + μ x * inner ℝ q (p x) + μ x * c := fun x => by ring
  simp only [this, Finset.sum_add_distrib, h3, ← Finset.mul_sum, ← Finset.sum_mul, h1]
  ring

/-- Along an affine dependence the weighted sum of squared distances to a point does not depend on
the point. -/
theorem euclidean_dependence_dist [Fintype X] {d : ℕ} {p : X → PolicySpace d} {μ : X → ℝ}
    (h1 : ∑ x, μ x = 0) (h2 : ∑ x, μ x • p x = 0) (y : PolicySpace d) :
    ∑ x, μ x * ‖p x - y‖ ^ 2 = ∑ x, μ x * ‖p x‖ ^ 2 := by
  rw [← one_mul (∑ x, μ x * ‖p x‖ ^ 2),
    ← euclidean_dependence_sum h1 h2 1 (‖y‖ ^ 2) ((-2 : ℝ) • y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [euclidean_dist_sq, inner_smul_left, real_inner_comm]
  simp only [conj_trivial]
  ring

/-! ### The refuting profile -/

/-- The profile of p. 166: agent `i` ranks alternative `i + 1` strictly above all others and is
indifferent between the others. Alternative `0` is nobody's favourite. -/
def topProfile (d : ℕ) (i : Fin (d + 1)) (x z : Fin (d + 2)) : Prop := z = i.succ → x = i.succ

/-- The refuting profile consists of preference relations. -/
theorem topProfile_isPreference (d : ℕ) (i : Fin (d + 1)) : IsPreference (topProfile d i) := by
  refine ⟨fun x z => ?_, fun x y z hxy hyz hz => hxy (hyz hz)⟩
  by_cases hx : x = i.succ
  · exact Or.inl fun _ => hx
  · exact Or.inr fun h => (hx h).elim

/-- The comparisons of the refuting profile, as described on p. 166. -/
theorem topProfile_spec (d : ℕ) (i : Fin (d + 1)) :
    (∀ x, x ≠ i.succ → StrictPart (topProfile d i) i.succ x) ∧
      ∀ x z, x ≠ i.succ → z ≠ i.succ → IndiffPart (topProfile d i) x z :=
  ⟨fun _ hx => ⟨fun _ => rfl, fun h => hx (h rfl)⟩,
    fun _ _ hx hz => ⟨fun h => (hz h).elim, fun h => (hx h).elim⟩⟩

/-- Core of the proof: `d + 2` points of `ℝᵈ` and `d + 1` agents, each of whom minimises a function
`a ‖z‖² + ⟪q, z⟫` with `a ≥ 0`, cannot produce the refuting profile. -/
theorem euclidean_no_representation {d : ℕ} (p : Fin (d + 2) → PolicySpace d)
    (a : Fin (d + 1) → ℝ) (q : Fin (d + 1) → PolicySpace d) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i x z, topProfile d i x z ↔
      a i * ‖p x‖ ^ 2 + inner ℝ (q i) (p x) ≤ a i * ‖p z‖ ^ 2 + inner ℝ (q i) (p z)) : False := by
  obtain ⟨μ, hne, h1, h2, hc⟩ := euclidean_affine_dependence (d := d) (by simp) p
  let f : Fin (d + 1) → Fin (d + 2) → ℝ := fun i x => a i * ‖p x‖ ^ 2 + inner ℝ (q i) (p x)
  have hlt : ∀ i, f i i.succ < f i 0 := fun i => by
    have := (topProfile_spec d i).1 0 (Fin.succ_ne_zero i).symm
    exact not_le.1 fun hle => this.2 ((h i _ _).2 hle)
  have heq : ∀ i x, x ≠ i.succ → f i x = f i 0 := fun i x hx => by
    have := (topProfile_spec d i).2 x 0 hx (Fin.succ_ne_zero i).symm
    exact le_antisymm ((h i _ _).1 this.1) ((h i _ _).1 this.2)
  have key : ∀ i, μ i.succ * (f i i.succ - f i 0) = a i * ∑ x, μ x * ‖p x‖ ^ 2 := fun i => by
    rw [← euclidean_dependence_sum h1 h2 (a i) (-f i 0) (q i),
      Finset.sum_eq_single i.succ (fun x _ hx => ?_) (fun hx => (hx (Finset.mem_univ _)).elim)]
    · ring
    · have := heq i x hx
      simp only [f] at this ⊢
      rw [this]
      ring
  have hpos : ∀ i : Fin (d + 1), 0 ≤ μ i.succ := fun i => by
    by_contra hn
    have h3 := mul_pos_of_neg_of_neg (not_le.1 hn) (sub_neg.2 (hlt i))
    rw [key i] at h3
    exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (ha i) hc))
  have hc0 : ∑ x, μ x * ‖p x‖ ^ 2 = 0 := by
    refine le_antisymm hc ?_
    rw [← euclidean_dependence_dist h1 h2 (p 0), Fin.sum_univ_succ]
    simp only [sub_self, norm_zero]
    have := Finset.sum_nonneg fun (i : Fin (d + 1)) (_ : i ∈ Finset.univ) =>
      mul_nonneg (hpos i) (sq_nonneg ‖p i.succ - p 0‖)
    linarith
  have hz : ∀ i : Fin (d + 1), μ i.succ = 0 := fun i => by
    have h3 := key i
    rw [hc0, mul_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right (sub_neg.2 (hlt i)).ne
  obtain ⟨x, hx⟩ := hne
  refine hx ?_
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => hz i, add_zero] at h1
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
  · exact h1
  · exact hz i

/-- **The refutation of the Euclidean model** (p. 166): for every `d` the profile `topProfile d`,
with `d + 1` agents and `d + 2` alternatives, is not Euclidean rationalizable in dimension `d`. -/
theorem claim_11_2_topProfile_not_rationalizable (d : ℕ) :
    ¬ EuclideanRationalizable d (topProfile d) := by
  rintro ⟨ρ, y, h⟩
  refine euclidean_no_representation ρ (fun _ => 1) (fun i => (-2 : ℝ) • y i)
    (fun _ => zero_le_one) fun i x z => ?_
  rw [h i x z, euclidPref_iff_sq, euclidean_dist_sq, euclidean_dist_sq, inner_smul_left,
    inner_smul_left, real_inner_comm, real_inner_comm (y i)]
  simp only [conj_trivial]
  constructor <;> intro h <;> linarith

/-- The case `d = 1` treated first on p. 166: two agents and three alternatives on a line. -/
theorem claim_11_2_line_refutation :
    ¬ ∃ (ρ : Fin 3 → ℝ) (y : Fin 2 → ℝ), ∀ i x z,
      topProfile 1 i x z ↔ MWG.SocialChoice.euclidPref (y i) (ρ x) (ρ z) := by
  rintro ⟨ρ, y, h⟩
  refine claim_11_2_topProfile_not_rationalizable 1
    ⟨fun x => EuclideanSpace.single 0 (ρ x), fun i => EuclideanSpace.single 0 (y i),
      fun i x z => (h i x z).trans ?_⟩
  simp only [MWG.SocialChoice.euclidPref, ← PiLp.single_sub, PiLp.norm_single]

/-- In every Euclidean rationalization of the refuting profile, in whatever dimension, the placement
is one-to-one, p. 166. -/
theorem claim_11_2_placement_injective {d D : ℕ} {ρ : Fin (d + 2) → PolicySpace D}
    {y : Fin (d + 1) → PolicySpace D}
    (h : ∀ i x z, topProfile d i x z ↔ MWG.SocialChoice.euclidPref (y i) (ρ x) (ρ z)) :
    Function.Injective ρ := by
  have key : ∀ (i : Fin (d + 1)) x, x ≠ i.succ → ρ x ≠ ρ i.succ := fun i x hx he => by
    refine ((topProfile_spec d i).1 x hx).2 ((h i _ _).2 ?_)
    rw [he]
    exact le_refl _
  intro x z hxz
  by_contra hne
  rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨i, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
    · exact hne rfl
    · exact key i 0 (Fin.succ_ne_zero i).symm hxz.symm
  · exact key i x hne hxz

/-- One more dimension is enough for the refuting profile, so the previous statement is not void. -/
theorem claim_11_2_topProfile_rationalizable (d : ℕ) :
    EuclideanRationalizable (d + 1) (topProfile d) :=
  theorem_11_6_sufficiency (by simp) _ (topProfile_isPreference d)

/-! ### Theorem 11.6 -/

/-- The refuting profile spread over larger sets of agents and alternatives: other agents are
indifferent between everything, other alternatives are treated like `x₀`. -/
def spreadProfile {d : ℕ} (g : Fin (d + 1) → N) (f : Fin (d + 2) → X) (n : N) (x z : X) : Prop :=
  ∀ i, g i = n → z = f i.succ → x = f i.succ

/-- The spread profile consists of preference relations. -/
theorem spreadProfile_isPreference {d : ℕ} {g : Fin (d + 1) → N} (hg : Function.Injective g)
    (f : Fin (d + 2) → X) (n : N) : IsPreference (spreadProfile g f n) := by
  refine ⟨fun x z => ?_, fun x y z hxy hyz i hi hz => hxy i hi (hyz i hi hz)⟩
  by_cases h : ∃ i, g i = n ∧ x = f i.succ
  · obtain ⟨i, hi, hx⟩ := h
    refine Or.inl fun j hj _ => ?_
    rw [hg (hj.trans hi.symm)]
    exact hx
  · exact Or.inr fun i hi hx => (h ⟨i, hi, hx⟩).elim

/-- The spread profile restricts to the refuting profile. -/
theorem spreadProfile_comp {d : ℕ} {g : Fin (d + 1) → N} (hg : Function.Injective g)
    {f : Fin (d + 2) → X} (hf : Function.Injective f) :
    (fun i x z => spreadProfile g f (g i) (f x) (f z)) = topProfile d := by
  funext i x z
  refine propext ⟨fun h hz => hf (h i rfl (congrArg f hz)), fun h j hj hz => ?_⟩
  obtain rfl := hg hj
  exact congrArg f (h (hf hz))

/-- **Theorem 11.6** (Chambers-Echenique, p. 165; Bogomolnaia and Laslier). For finite sets `X` of
alternatives and `N` of agents, all profiles of preference relations are Euclidean rationalizable in
dimension `d` iff `d ≥ min (|X| - 1) |N|`. The cases `d = 0`, `N = ∅` and `X = ∅` are included. -/
theorem theorem_11_6 [Fintype X] [Fintype N] (d : ℕ) :
    (∀ R : N → X → X → Prop, (∀ i, IsPreference (R i)) → EuclideanRationalizable d R) ↔
      min (Fintype.card X - 1) (Fintype.card N) ≤ d := by
  refine ⟨fun h => ?_, fun h R hR => theorem_11_6_sufficiency h R hR⟩
  by_contra hn
  rw [not_le, lt_min_iff] at hn
  obtain ⟨g⟩ : Nonempty (Fin (d + 1) ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn.2)
  obtain ⟨f⟩ : Nonempty (Fin (d + 2) ↪ X) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; lia)
  refine claim_11_2_topProfile_not_rationalizable d ?_
  rw [← spreadProfile_comp g.injective f.injective]
  exact (h _ (spreadProfile_isPreference g.injective f)).comp g f

/-- "Rationalization by Euclidean preferences may require many dimensions", p. 168: no dimension is
enough for all finite profiles. -/
theorem claim_11_2_many_dimensions (d : ℕ) : ∃ (n m : ℕ) (R : Fin n → Fin m → Fin m → Prop),
    (∀ i, IsPreference (R i)) ∧ ¬ EuclideanRationalizable d R :=
  ⟨d + 1, d + 2, topProfile d, topProfile_isPreference d,
    claim_11_2_topProfile_not_rationalizable d⟩

/-! ### Linear preferences, p. 173 -/

/-- A profile is rationalizable by Euclidean or linear preferences, p. 173: each agent has either an
ideal point `y` or a linear utility `⟪q, ·⟫`. -/
def EuclideanOrLinearRationalizable (d : ℕ) (R : N → X → X → Prop) : Prop :=
  ∃ ρ : X → PolicySpace d, ∀ i,
    (∃ y, ∀ x z, R i x z ↔ MWG.SocialChoice.euclidPref y (ρ x) (ρ z)) ∨
      ∃ q : PolicySpace d, Represents (fun x => inner ℝ q (ρ x)) (R i)

/-- Euclidean rationalizable profiles are rationalizable in the larger class. -/
theorem EuclideanRationalizable.orLinear {d : ℕ} {R : N → X → X → Prop}
    (h : EuclideanRationalizable d R) : EuclideanOrLinearRationalizable d R :=
  let ⟨ρ, y, h⟩ := h
  ⟨ρ, fun i => Or.inl ⟨y i, h i⟩⟩

/-- **The remark of p. 173 on Theorem 11.6** (Bogomolnaia and Laslier): the result does not change
when agents may also have linear preferences. -/
theorem claim_11_3_linear_preferences [Fintype X] [Fintype N] (d : ℕ) :
    (∀ R : N → X → X → Prop, (∀ i, IsPreference (R i)) → EuclideanOrLinearRationalizable d R) ↔
      min (Fintype.card X - 1) (Fintype.card N) ≤ d := by
  refine ⟨fun h => ?_, fun h R hR => (theorem_11_6_sufficiency h R hR).orLinear⟩
  by_contra hn
  rw [not_le, lt_min_iff] at hn
  obtain ⟨g⟩ : Nonempty (Fin (d + 1) ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn.2)
  obtain ⟨f⟩ : Nonempty (Fin (d + 2) ↪ X) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; lia)
  obtain ⟨ρ, hρ⟩ := h _ (spreadProfile_isPreference g.injective f)
  have key : ∀ i, ∃ (a : ℝ) (q : PolicySpace d), 0 ≤ a ∧ ∀ x z, topProfile d i x z ↔
      a * ‖ρ (f x)‖ ^ 2 + inner ℝ q (ρ (f x)) ≤ a * ‖ρ (f z)‖ ^ 2 + inner ℝ q (ρ (f z)) := by
    intro i
    have hs : ∀ x z, topProfile d i x z ↔ spreadProfile g f (g i) (f x) (f z) := fun x z =>
      iff_of_eq (congrFun (congrFun (congrFun (spreadProfile_comp g.injective f.injective) i) x)
        z).symm
    rcases hρ (g i) with ⟨y, hy⟩ | ⟨q, hq⟩
    · refine ⟨1, (-2 : ℝ) • y, zero_le_one, fun x z => ?_⟩
      rw [hs, hy, euclidPref_iff_sq, euclidean_dist_sq, euclidean_dist_sq, inner_smul_left,
        inner_smul_left, real_inner_comm, real_inner_comm y]
      simp only [conj_trivial]
      constructor <;> intro h <;> linarith
    · refine ⟨0, -q, le_refl _, fun x z => ?_⟩
      rw [hs, hq (f x) (f z)]
      simp only [inner_neg_left]
      constructor <;> intro h <;> linarith
  choose a q ha haq using key
  exact euclidean_no_representation (fun x => ρ (f x)) a q ha haq

/-! ### Placements that do not depend on the profile, p. 173 -/

/-- Page 173 notes that the placement `ρ` in Theorem 11.6 may depend on the profile. If one
placement has to serve all profiles, the number of agents does not help: this is possible iff
`d ≥ |X| - 1`. -/
theorem claim_11_3_common_placement [Fintype X] [Nonempty N] (d : ℕ) :
    (∃ ρ : X → PolicySpace d, ∀ R : N → X → X → Prop, (∀ i, IsPreference (R i)) →
      ∃ y : N → PolicySpace d,
        ∀ i x z, R i x z ↔ MWG.SocialChoice.euclidPref (y i) (ρ x) (ρ z)) ↔
      Fintype.card X - 1 ≤ d := by
  refine ⟨?_, rationalizable_of_card_alternatives⟩
  rintro ⟨ρ, h⟩
  by_contra hn
  obtain ⟨μ, ⟨x₀, hx₀⟩, h1, h2, hc⟩ := euclidean_affine_dependence (d := d) (by lia) ρ
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  obtain ⟨y, hy⟩ := h (fun _ x z => 0 < μ x → 0 < μ z) fun _ => ⟨fun x z => by
    by_cases hx : 0 < μ x
    · exact Or.inr fun _ => hx
    · exact Or.inl fun h => (hx h).elim, fun x y z hxy hyz hx => hyz (hxy hx)⟩
  replace hy := hy i
  simp only [euclidPref_iff_sq] at hy
  obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, 0 < μ a :=
    Finset.exists_pos_of_sum_zero_of_exists_nonzero μ h1 ⟨x₀, Finset.mem_univ _, hx₀⟩
  obtain ⟨b, hb⟩ : ∃ b, ¬ 0 < μ b := by
    by_contra hall
    push Not at hall
    exact (Finset.sum_pos (fun x _ => hall x) ⟨a, Finset.mem_univ _⟩).ne' h1
  have hab : ‖ρ b - y i‖ ^ 2 < ‖ρ a - y i‖ ^ 2 := not_le.1 fun hle => hb ((hy a b).2 hle ha)
  have hsum := euclidean_dependence_dist h1 h2 (y i)
  have hpos : 0 < ∑ x, μ x * (‖ρ x - y i‖ ^ 2 - ‖ρ b - y i‖ ^ 2) := by
    refine Finset.sum_pos' (fun x _ => ?_)
      ⟨a, Finset.mem_univ _, mul_pos ha (sub_pos.2 hab)⟩
    by_cases hx : 0 < μ x
    · exact mul_nonneg hx.le (sub_nonneg.2 ((hy b x).1 fun h => (hb h).elim))
    · have : ‖ρ x - y i‖ ^ 2 = ‖ρ b - y i‖ ^ 2 :=
        le_antisymm ((hy x b).1 fun h => (hx h).elim) ((hy b x).1 fun h => (hb h).elim)
      rw [this, sub_self, mul_zero]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, zero_mul, sub_zero] at hpos
  rw [hsum] at hpos
  exact absurd hpos (not_lt.2 hc)

/-! ### Strict preferences -/

/-- For strict preferences the bound in Theorem 11.6 is not necessary: with three alternatives and
two agents, `min (|X| - 1) |N| = 2`, but every profile of strict preferences is Euclidean
rationalizable on a line. "Preference relation" has to mean weak order. -/
theorem claim_11_2_strict_profiles (R : Fin 2 → Fin 3 → Fin 3 → Prop)
    (hR : ∀ i, IsStrictPreference (R i)) : EuclideanRationalizable 1 R := by
  have hc : ∀ i x z, ¬ R i x z → R i z x := fun i x z h => ((hR i).complete x z).resolve_left h
  have hr : ∀ i x, R i x x := fun i x => ((hR i).complete x x).elim id id
  have ht : ∀ i x y z, R i x y → R i y z → R i x z := fun i => (hR i).trans
  have hs : ∀ i x z, x ≠ z → R i x z → ¬ R i z x := fun i => (hR i).antisymm
  obtain ⟨b, hb⟩ : ∃ b, ∀ i, ∃ w, w ≠ b ∧ R i b w := by
    by_contra hn
    push Not at hn
    choose l hl using hn
    obtain ⟨x, z, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt l (by simp)
    refine hl x z hne.symm (hc _ _ _ ?_)
    rw [he]
    exact hl z x hne
  obtain ⟨a, c, hab, hcb, hac, hall⟩ : ∃ a c : Fin 3, a ≠ b ∧ c ≠ b ∧ a ≠ c ∧
      ∀ x, x = a ∨ x = b ∨ x = c := by
    have hd : ∀ b : Fin 3, ∃ a c : Fin 3, a ≠ b ∧ c ≠ b ∧ a ≠ c ∧
        ∀ x, x = a ∨ x = b ∨ x = c := by decide
    exact hd b
  let r : Fin 3 → ℝ := fun x => if x = b then 0 else if x = a then -1 else 1
  have ra : r a = -1 := by simp [r, hab]
  have rb : r b = 0 := by simp [r]
  have rc : r c = 1 := by simp [r, hcb, hac.symm]
  have key : ∀ i, ∃ y : ℝ, ∀ x z, R i x z ↔ (r x - y) ^ 2 ≤ (r z - y) ^ 2 := by
    intro i
    obtain ⟨w, hw, hbw⟩ := hb i
    by_cases h1 : R i a c
    · have hbc : R i b c := by
        rcases hall w with rfl | rfl | rfl
        · exact ht _ _ _ _ hbw h1
        · exact (hw rfl).elim
        · exact hbw
      have n1 := hs i _ _ hac h1
      have n2 := hs i _ _ hcb.symm hbc
      by_cases h2 : R i b a
      · have n3 := hs i _ _ hab.symm h2
        refine ⟨-1 / 4, fun x z => ?_⟩
        rcases hall x with rfl | rfl | rfl <;> rcases hall z with rfl | rfl | rfl <;>
          simp only [ra, rb, rc, hr, h1, h2, hbc, n1, n2, n3, true_iff, false_iff] <;> norm_num
      · have n3 := hc i _ _ h2
        refine ⟨-3 / 4, fun x z => ?_⟩
        rcases hall x with rfl | rfl | rfl <;> rcases hall z with rfl | rfl | rfl <;>
          simp only [ra, rb, rc, hr, h1, h2, hbc, n1, n2, n3, true_iff, false_iff] <;> norm_num
    · have n1 := hc i _ _ h1
      have hba : R i b a := by
        rcases hall w with rfl | rfl | rfl
        · exact hbw
        · exact (hw rfl).elim
        · exact ht _ _ _ _ hbw n1
      have n2 := hs i _ _ hab.symm hba
      by_cases h2 : R i b c
      · have n3 := hs i _ _ hcb.symm h2
        refine ⟨1 / 4, fun x z => ?_⟩
        rcases hall x with rfl | rfl | rfl <;> rcases hall z with rfl | rfl | rfl <;>
          simp only [ra, rb, rc, hr, h1, h2, hba, n1, n2, n3, true_iff, false_iff] <;> norm_num
      · have n3 := hc i _ _ h2
        refine ⟨3 / 4, fun x z => ?_⟩
        rcases hall x with rfl | rfl | rfl <;> rcases hall z with rfl | rfl | rfl <;>
          simp only [ra, rb, rc, hr, h1, h2, hba, n1, n2, n3, true_iff, false_iff] <;> norm_num
  choose y hy using key
  refine ⟨fun x => EuclideanSpace.single 0 (r x), fun i => EuclideanSpace.single 0 (y i),
    fun i x z => (hy i x z).trans ?_⟩
  rw [euclidPref_iff_sq, ← PiLp.single_sub, ← PiLp.single_sub, PiLp.norm_single,
    PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The inversion behind the proof of Theorem 11.6

Chambers and Echenique, *Revealed Preference Theory*, §11.2.1, pp. 166-167: the properties of the
inversion `ψ x = x / ‖x‖²` listed in the text, and footnotes 2 and 3 on affine hulls. The book uses
them to show that the profile of p. 166 is not Euclidean rationalizable; our proof of that fact
(`CESocialChoice.EuclideanRefutation`) does not need them.

The statements about spheres and hyperplanes hold in every real inner product space. "Sphere
containing the origin" is a sphere with centre `c ≠ 0` and radius `‖c‖`, and the origin itself is
removed before `ψ` is applied.
-/

namespace CE.SocialChoice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inversion `ψ x = x / ‖x‖²` of p. 166. At the origin, where the book leaves it undefined, the
value is `0`. -/
noncomputable def policyInversion (x : E) : E := (‖x‖ ^ 2)⁻¹ • x

/-- The inversion is an involution, p. 166. -/
theorem claim_11_2_inversion_involutive (x : E) : policyInversion (policyInversion x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [policyInversion]
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp only [policyInversion, norm_smul, norm_inv, norm_pow, norm_norm, smul_smul]
  have : ((‖x‖ ^ 2)⁻¹ * ‖x‖) ^ 2 = (‖x‖ ^ 2)⁻¹ := by field_simp
  rw [this, inv_inv, mul_inv_cancel₀ (pow_ne_zero 2 h), one_smul]

/-- Only the origin is mapped to the origin. -/
theorem policyInversion_eq_zero {x : E} : policyInversion x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← claim_11_2_inversion_involutive x, h]
    simp [policyInversion]
  · rintro rfl
    simp [policyInversion]

/-- Images under the inversion are preimages. -/
theorem policyInversion_image (S : Set E) : policyInversion '' S = policyInversion ⁻¹' S :=
  congrFun (Set.image_eq_preimage_of_inverse claim_11_2_inversion_involutive
    claim_11_2_inversion_involutive) S

/-- Membership in a ball bounded by a sphere through the origin, in terms of the inversion. -/
theorem policyInversion_ball_iff {x : E} (hx : x ≠ 0) (c : E) :
    (‖x - c‖ = ‖c‖ ↔ inner ℝ ((2 : ℝ) • c) (policyInversion x) = 1) ∧
      (‖x - c‖ < ‖c‖ ↔ 1 < inner ℝ ((2 : ℝ) • c) (policyInversion x)) := by
  have h : 0 < ‖x‖ ^ 2 := by positivity
  have e : inner ℝ ((2 : ℝ) • c) (policyInversion x) = (2 * inner ℝ x c) / ‖x‖ ^ 2 := by
    rw [policyInversion, inner_smul_left, inner_smul_right, real_inner_comm, conj_trivial]
    field_simp
  have hs : ‖x - c‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x c + ‖c‖ ^ 2 := norm_sub_sq_real x c
  rw [e, div_eq_one_iff_eq h.ne', one_lt_div h]
  constructor
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hs]
    constructor <;> intro h <;> linarith
  · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hs]
    constructor <;> intro h <;> linarith

/-- The inversion maps a sphere through the origin (without the origin) onto a hyperplane that does
not contain the origin, p. 166. -/
theorem claim_11_2_inversion_sphere (c : E) :
    policyInversion '' ({x | ‖x - c‖ = ‖c‖} \ {0}) = {z | inner ℝ ((2 : ℝ) • c) z = 1} ∧
      (0 : E) ∉ {z : E | inner ℝ ((2 : ℝ) • c) z = 1} := by
  refine ⟨?_, by simp⟩
  rw [policyInversion_image]
  ext z
  simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, h0⟩
    rw [(policyInversion_ball_iff h0 c).1, claim_11_2_inversion_involutive] at h
    exact h
  · intro h
    have h0 : policyInversion z ≠ 0 := fun hz => by
      rw [policyInversion_eq_zero.1 hz, inner_zero_right] at h
      exact zero_ne_one h
    refine ⟨?_, h0⟩
    rw [(policyInversion_ball_iff h0 c).1, claim_11_2_inversion_involutive]
    exact h

/-- The inversion maps a hyperplane that does not contain the origin onto a sphere through the
origin (without the origin), p. 166. -/
theorem claim_11_2_inversion_hyperplane (p : E) {α : ℝ} (hα : α ≠ 0) :
    policyInversion '' {z | inner ℝ p z = α} =
      {x | ‖x - (2 * α)⁻¹ • p‖ = ‖(2 * α)⁻¹ • p‖} \ {0} := by
  have h : {z : E | inner ℝ p z = α} =
      {z | inner ℝ ((2 : ℝ) • (2 * α)⁻¹ • p) z = 1} := by
    ext z
    simp only [Set.mem_ofPred_eq, inner_smul_left, conj_trivial]
    constructor
    · intro h
      rw [h]
      field_simp
    · intro h
      field_simp at h
      exact h
  rw [h, ← (claim_11_2_inversion_sphere _).1, Set.image_image]
  simp only [claim_11_2_inversion_involutive, Set.image_id']

/-- The inversion maps a hyperplane through the origin (without the origin) to itself, p. 166. -/
theorem claim_11_2_inversion_hyperplane_origin (p : E) :
    policyInversion '' ({z | inner ℝ p z = 0} \ {0}) = {z | inner ℝ p z = 0} \ {0} := by
  rw [policyInversion_image]
  ext z
  simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    policyInversion_eq_zero, and_congr_left_iff]
  intro hz
  rw [policyInversion, inner_smul_right, mul_eq_zero, or_iff_right (by simpa using hz)]

/-- A point inside a sphere through the origin is mapped beyond the image hyperplane, seen from the
origin, p. 166. -/
theorem claim_11_2_inversion_interior {x c : E} (hx : x ≠ 0) (h : ‖x - c‖ < ‖c‖) :
    inner ℝ ((2 : ℝ) • c) (0 : E) < 1 ∧ 1 < inner ℝ ((2 : ℝ) • c) (policyInversion x) :=
  ⟨by simp, (policyInversion_ball_iff hx c).2.1 h⟩

/-- A concrete sphere, plane and inner point on the line: centre `1`, radius `1`, point `1/2`. -/
theorem claim_11_2_inversion_instance :
    ‖(1 / 2 : ℝ) - 1‖ < ‖(1 : ℝ)‖ ∧ policyInversion (1 / 2 : ℝ) = 2 := by
  constructor
  · norm_num
  · norm_num [policyInversion]

/-- Footnote 2, p. 167: the points contained in all hyperplanes through `v₁, …, v_m` are the affine
combinations of `v₁, …, v_m`. -/
theorem claim_11_2_affine_hull {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E] (v : ι → E)
    (w : E) : (∃ lam : ι → ℝ, ∑ i, lam i = 1 ∧ w = ∑ i, lam i • v i) ↔
      ∀ (p : E) (α : ℝ), (∀ i, inner ℝ p (v i) = α) → inner ℝ p w = α := by
  constructor
  · rintro ⟨lam, h1, rfl⟩ p α h
    simp only [inner_sum, inner_smul_right, h, ← Finset.sum_mul, h1, one_mul]
  · intro h
    by_contra hn
    have hw : ((w, 1) : E × ℝ) ∉ Submodule.span ℝ (Set.range fun i => ((v i, 1) : E × ℝ)) := by
      intro hm
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hm
      refine hn ⟨c, ?_, ?_⟩
      · simpa [Prod.snd_sum] using congrArg Prod.snd hc
      · simpa [Prod.fst_sum] using (congrArg Prod.fst hc).symm
    obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
    have h0 : ∀ i, f (v i, 1) = 0 := fun i => by
      have : f (v i, 1) ∈ (Submodule.span ℝ (Set.range fun i => ((v i, 1) : E × ℝ))).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
      rw [hS] at this
      exact this
    let g : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (f ∘ₗ LinearMap.inl ℝ E ℝ)
    let p : E := (InnerProductSpace.toDual ℝ E).symm g
    have hp : ∀ x, inner ℝ p x = f (x, 1) - f (0, 1) := fun x => by
      have h1 : inner ℝ p x = f (x, 0) := InnerProductSpace.toDual_symm_apply
      rw [h1, ← map_sub]
      simp
    have := h p (-f (0, 1)) fun i => by rw [hp, h0, zero_sub]
    rw [hp] at this
    exact hf (by linarith)

/-- Footnote 3, p. 167: `d + 1` vectors of `ℝᵈ` are linearly dependent, and if no vector is an
affine combination of the others, then every nontrivial dependence has weights with nonzero sum;
hence the origin is an affine combination of the vectors. -/
theorem claim_11_2_origin_in_hull {d : ℕ} (v : Fin (d + 1) → PolicySpace d)
    (h : ∀ i, ¬ ∃ lam : Fin (d + 1) → ℝ, lam i = 0 ∧ ∑ j, lam j = 1 ∧ v i = ∑ j, lam j • v j) :
    (∃ μ : Fin (d + 1) → ℝ, μ ≠ 0 ∧ ∑ j, μ j • v j = 0) ∧
      (∀ μ : Fin (d + 1) → ℝ, μ ≠ 0 → ∑ j, μ j • v j = 0 → ∑ j, μ j ≠ 0) ∧
      ∃ lam : Fin (d + 1) → ℝ, ∑ j, lam j = 1 ∧ ∑ j, lam j • v j = 0 := by
  have h1 : ∃ μ : Fin (d + 1) → ℝ, μ ≠ 0 ∧ ∑ j, μ j • v j = 0 := by
    have hn : ¬ LinearIndependent ℝ v := fun hl => by
      have := hl.fintype_card_le_finrank
      simp at this
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hn
    exact ⟨g, fun h => hi (congrFun h i), hg⟩
  have h2 : ∀ μ : Fin (d + 1) → ℝ, μ ≠ 0 → ∑ j, μ j • v j = 0 → ∑ j, μ j ≠ 0 := by
    intro μ hne h0 hs
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    rw [Pi.zero_apply] at hi
    refine h i ⟨fun j => if j = i then 0 else -(μ i)⁻¹ * μ j, by simp, ?_, ?_⟩
    · have : ∀ j, (if j = i then 0 else -(μ i)⁻¹ * μ j) =
          -(μ i)⁻¹ * μ j + if j = i then 1 else 0 := fun j => by
        split_ifs with hj
        · rw [hj]
          field_simp
          ring
        · ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
      simp
    · have : ∀ j, (if j = i then 0 else -(μ i)⁻¹ * μ j) • v j =
          -(μ i)⁻¹ • μ j • v j + if j = i then v j else 0 := fun j => by
        split_ifs with hj
        · rw [hj, smul_smul, neg_mul, inv_mul_cancel₀ hi]
          simp
        · rw [smul_smul, add_zero]
      simp only [this, Finset.sum_add_distrib, ← Finset.smul_sum, h0]
      simp
  obtain ⟨μ, hμ, h0⟩ := h1
  refine ⟨⟨μ, hμ, h0⟩, h2, fun j => (∑ j, μ j)⁻¹ * μ j, ?_, ?_⟩
  · rw [← Finset.mul_sum, inv_mul_cancel₀ (h2 μ hμ h0)]
  · simp only [mul_smul, ← Finset.smul_sum, h0, smul_zero]

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Convex rationalizable profiles: Theorem 11.7

Chambers and Echenique, *Revealed Preference Theory*, §11.2.1, p. 168: when `d > 1`, `|X| = 2` or
`|N| = 1`, every profile of preference relations on `X` can be represented by convex preferences on
`ℝᵈ`. The book omits the proof and gives the idea; this is a complete proof along that idea.

If no alternative lies in the convex hull of other alternatives, the sets
`U(x) = conv {ρ y : y ≽ᵢ x}` are nested and `a ≽* b` iff every `U(c)` that contains `b` contains `a`
is a convex preference whose upper contour set at `ρ x` is `U(x)`
(`convexRationalizable_of_extreme`); this needs no finiteness. For `d ≥ 2` the alternatives are
placed on the vertices of a regular polygon.

**Departure.** The last two cases need `d ≥ 1`, which the book leaves implicit: in dimension `0`
only complete indifference is representable (`claim_11_2_convex_dimension_zero`). One dimension is
not enough in general (`claim_11_2_convex_line_refutation`).
-/

namespace CE.SocialChoice

open CE.Foundations

variable {N X : Type*} {ι : Type*}

/-- A profile is convex rationalizable in dimension `d`, p. 168: `R i` is the restriction, along a
placement `ρ`, of a convex preference relation on `ℝᵈ`. Convexity is `ConvexPref` of Chapter 1 on
the whole space. -/
def ConvexRationalizable (d : ℕ) (R : N → X → X → Prop) : Prop :=
  ∃ (ρ : X → Fin d → ℝ) (P : N → (Fin d → ℝ) → (Fin d → ℝ) → Prop),
    (∀ i, IsPreference (P i) ∧
      ConvexPref (S := (Set.univ : Set (Fin d → ℝ))) fun a b => P i a b) ∧
      ∀ i x z, R i x z ↔ P i (ρ x) (ρ z)

/-- On the whole space a relation is convex iff its upper contour sets are convex. -/
theorem convexPref_univ_iff (P : (ι → ℝ) → (ι → ℝ) → Prop) :
    ConvexPref (S := (Set.univ : Set (ι → ℝ))) (fun a b => P a b) ↔
      ∀ b, Convex ℝ (UpperContour P b) := by
  rw [claim_1_2_convex_iff_upperContour convex_univ]
  have h : ∀ b : (Set.univ : Set (ι → ℝ)), Subtype.val '' UpperContour
      (fun a b : (Set.univ : Set (ι → ℝ)) => P a b) b = UpperContour P (b : ι → ℝ) := fun b => by
    ext a
    simp [UpperContour]
  simp only [h]
  exact ⟨fun h b => h ⟨b, Set.mem_univ b⟩, fun h b => h b⟩

/-! ### The preference built from nested hulls -/

/-- The set `U(x) = conv {ρ y : y ≽ x}` of p. 168. -/
def upperHull (ρ : X → ι → ℝ) (R : X → X → Prop) (x : X) : Set (ι → ℝ) :=
  convexHull ℝ (ρ '' UpperContour R x)

/-- The preference `≽*` on `ℝᵈ`: `a ≽* b` iff every set `U(c)` containing `b` contains `a`. -/
def hullPref (ρ : X → ι → ℝ) (R : X → X → Prop) (a b : ι → ℝ) : Prop :=
  ∀ c, b ∈ upperHull ρ R c → a ∈ upperHull ρ R c

/-- The sets `U(x)` are nested, p. 168. -/
theorem claim_11_2_upperHull_nested (ρ : X → ι → ℝ) {R : X → X → Prop} (hR : IsPreference R)
    {x z : X} (h : R x z) : upperHull ρ R x ⊆ upperHull ρ R z :=
  convexHull_mono (Set.image_mono fun _ hy => hR.trans _ _ _ hy h)

/-- `≽*` is a preference relation. -/
theorem hullPref_isPreference (ρ : X → ι → ℝ) {R : X → X → Prop} (hR : IsPreference R) :
    IsPreference (hullPref ρ R) := by
  refine ⟨fun a b => ?_, fun a b c hab hbc d hd => hab d (hbc d hd)⟩
  by_contra hn
  simp only [hullPref] at hn
  push Not at hn
  obtain ⟨⟨c, hb, ha⟩, c', ha', hb'⟩ := hn
  rcases hR.complete c c' with h | h
  · exact hb' (claim_11_2_upperHull_nested ρ hR h hb)
  · exact ha (claim_11_2_upperHull_nested ρ hR h ha')

/-- `≽*` is convex. -/
theorem hullPref_convex (ρ : X → ι → ℝ) (R : X → X → Prop) :
    ConvexPref (S := (Set.univ : Set (ι → ℝ))) fun a b => hullPref ρ R a b := by
  refine (convexPref_univ_iff _).2 fun b a₁ h₁ a₂ h₂ s t hs ht hst c hc => ?_
  exact convex_convexHull ℝ _ (h₁ c hc) (h₂ c hc) hs ht hst

/-- `ρ` puts the alternatives in extreme position: none is in the convex hull of others. -/
def ExtremePlacement (ρ : X → ι → ℝ) : Prop :=
  ∀ (A : Set X) (x : X), ρ x ∈ convexHull ℝ (ρ '' A) → x ∈ A

/-- For a placement in extreme position, `≽*` restricts to the given preference and its upper
contour set at `ρ x` is `U(x)`, p. 168. -/
theorem claim_11_2_hullPref_spec {ρ : X → ι → ℝ} (hρ : ExtremePlacement ρ) {R : X → X → Prop}
    (hR : IsPreference R) : (∀ x z, R x z ↔ hullPref ρ R (ρ x) (ρ z)) ∧
      ∀ x, UpperContour (hullPref ρ R) (ρ x) = upperHull ρ R x := by
  have hr : ∀ x, R x x := fun x => (hR.complete x x).elim id id
  have hm : ∀ x c, ρ x ∈ upperHull ρ R c ↔ R x c := fun x c =>
    ⟨fun h => hρ (UpperContour R c) x h, fun h => subset_convexHull ℝ _ ⟨x, h, rfl⟩⟩
  refine ⟨fun x z => ⟨fun h c hc => ?_, fun h => (hm x z).1 (h z ((hm z z).2 (hr z)))⟩,
    fun x => ?_⟩
  · exact (hm x c).2 (hR.trans _ _ _ h ((hm z c).1 hc))
  · ext a
    refine ⟨fun h => h x ((hm x x).2 (hr x)), fun h c hc => ?_⟩
    exact claim_11_2_upperHull_nested ρ hR ((hm x c).1 hc) h

/-- A placement in extreme position rationalizes every profile by convex preferences, for arbitrary
sets of agents and alternatives. -/
theorem convexRationalizable_of_extreme {d : ℕ} {ρ : X → Fin d → ℝ} (hρ : ExtremePlacement ρ)
    (R : N → X → X → Prop) (hR : ∀ i, IsPreference (R i)) : ConvexRationalizable d R :=
  ⟨ρ, fun i => hullPref ρ (R i), fun i => ⟨hullPref_isPreference ρ (hR i), hullPref_convex ρ (R i)⟩,
    fun i => (claim_11_2_hullPref_spec hρ (hR i)).1⟩

/-- The book's hint, p. 168: any one-to-one map to vertices (extreme points) of a convex set is a
placement in extreme position. The polytope does not have to be regular. -/
theorem claim_11_2_vertices_extreme {ρ : X → ι → ℝ} (hi : Function.Injective ρ)
    {P : Set (ι → ℝ)} (hP : Convex ℝ P) (hv : ∀ x, ρ x ∈ P.extremePoints ℝ) :
    ExtremePlacement ρ := by
  intro A x hx
  have hsub : convexHull ℝ (ρ '' A) ⊆ P := convexHull_min
    (Set.image_subset_iff.2 fun y _ => (hv y).1) hP
  have := extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hx, hv x⟩)
  obtain ⟨y, hy, he⟩ := this
  exact hi he ▸ hy

/-- A placement where each alternative is the unique maximiser of some linear function is in extreme
position. -/
theorem extremePlacement_of_exposed {ρ : X → ι → ℝ}
    (h : ∀ x, ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ z, z ≠ x → f (ρ z) < f (ρ x)) : ExtremePlacement ρ := by
  intro A x hx
  by_contra hn
  obtain ⟨f, hf⟩ := h x
  have hsub : convexHull ℝ (ρ '' A) ⊆ {a | f a < f (ρ x)} := convexHull_min
    (Set.image_subset_iff.2 fun z hz => hf z fun he => hn (he ▸ hz))
    (convex_halfSpace_lt f.isLinear _)
  exact lt_irrefl (f (ρ x)) (hsub hx)

/-! ### Placements -/

/-- The vertices of a regular polygon with `n` corners in the first two coordinates of `ℝᵈ`. -/
noncomputable def polygonPlacement (d n : ℕ) (k : Fin n) (j : Fin d) : ℝ :=
  if (j : ℕ) = 0 then Real.cos (2 * Real.pi * k / n)
  else if (j : ℕ) = 1 then Real.sin (2 * Real.pi * k / n) else 0

/-- The vertices of a regular polygon are in extreme position. -/
theorem polygonPlacement_extreme {d : ℕ} (hd : 1 < d) (n : ℕ) :
    ExtremePlacement (polygonPlacement d n) := by
  refine extremePlacement_of_exposed fun k => ?_
  let j₀ : Fin d := ⟨0, by lia⟩
  let j₁ : Fin d := ⟨1, hd⟩
  let θ : Fin n → ℝ := fun k => 2 * Real.pi * k / n
  refine ⟨Real.cos (θ k) • LinearMap.proj j₀ + Real.sin (θ k) • LinearMap.proj j₁,
    fun l hl => ?_⟩
  have key : ∀ l, (Real.cos (θ k) • LinearMap.proj j₀ + Real.sin (θ k) • LinearMap.proj j₁ :
      (Fin d → ℝ) →ₗ[ℝ] ℝ) (polygonPlacement d n l) = Real.cos (θ k - θ l) := fun l => by
    rw [Real.cos_sub]
    simp [polygonPlacement, j₀, j₁, θ]
  rw [key, key, sub_self, Real.cos_zero]
  refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => ?_
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos k)
  have hpi := Real.pi_pos
  have h0 : ∀ m : Fin n, 0 ≤ θ m ∧ θ m < 2 * Real.pi := fun m => by
    refine ⟨by positivity, ?_⟩
    have : (m : ℝ) < n := Nat.cast_lt.2 m.2
    rw [div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left this (by positivity)
  have h2 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h0 k, h0 l])
    (by linarith [h0 k, h0 l])).1 h1
  have h3 : 2 * Real.pi * (k : ℝ) / n = 2 * Real.pi * (l : ℝ) / n := sub_eq_zero.1 h2
  rw [div_left_inj' hn.ne', mul_right_inj' (by positivity), Nat.cast_inj] at h3
  exact hl (Fin.ext h3.symm)

/-- Two alternatives on a line are in extreme position. -/
theorem twoPlacement_extreme {d : ℕ} (hd : 1 ≤ d) :
    ExtremePlacement fun (k : Fin 2) (_ : Fin d) => (k : ℝ) := by
  refine extremePlacement_of_exposed fun k => ?_
  let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj ⟨0, hd⟩
  fin_cases k
  · refine ⟨-f, fun z hz => ?_⟩
    obtain rfl : z = 1 := by lia
    simp [f]
  · refine ⟨f, fun z hz => ?_⟩
    obtain rfl : z = 0 := by lia
    simp [f]

/-- Extreme position is inherited by one-to-one reparametrizations. -/
theorem ExtremePlacement.comp {X' : Type*} {ρ : X → ι → ℝ} (hρ : ExtremePlacement ρ) {e : X' → X}
    (he : Function.Injective e) : ExtremePlacement fun x => ρ (e x) := by
  intro A x hx
  have h : (fun x => ρ (e x)) '' A = ρ '' (e '' A) := (Set.image_image ρ e A).symm
  rw [h] at hx
  obtain ⟨y, hy, hxy⟩ := hρ _ _ hx
  exact he hxy ▸ hy

/-! ### Theorem 11.7 -/

/-- **Theorem 11.7** (Chambers-Echenique, p. 168; Bogomolnaia and Laslier). If `d > 1`, or `|X| = 2`
or `|N| = 1` (and `d ≥ 1`), then every profile of preference relations on a finite set is convex
rationalizable in dimension `d`. -/
theorem theorem_11_7 [Fintype X] [Fintype N] {d : ℕ} (hd : 1 ≤ d)
    (h : 1 < d ∨ Fintype.card X = 2 ∨ Fintype.card N = 1) (R : N → X → X → Prop)
    (hR : ∀ i, IsPreference (R i)) : ConvexRationalizable d R := by
  rcases h with h | h | h
  · exact convexRationalizable_of_extreme
      ((polygonPlacement_extreme h _).comp (Fintype.equivFin X).injective) R hR
  · exact convexRationalizable_of_extreme
      ((twoPlacement_extreme hd).comp (Fintype.equivFinOfCardEq h).injective) R hR
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 h
    obtain ⟨u, hu⟩ := theorem_1_1_countable (hR i₀)
    refine ⟨fun x _ => u x, fun _ a b => b ⟨0, hd⟩ ≤ a ⟨0, hd⟩, fun i => ⟨?_, ?_⟩, fun i x z => ?_⟩
    · exact ⟨fun a b => le_total _ _, fun a b c hab hbc => le_trans hbc hab⟩
    · refine (convexPref_univ_iff fun a b : Fin d → ℝ => b ⟨0, hd⟩ ≤ a ⟨0, hd⟩).2 fun b => ?_
      exact convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ)
        (⟨0, hd⟩ : Fin d)).isLinear _
    · rw [hi₀ i]
      exact hu x z

/-- One placement serves all profiles when `d > 1`, and the set of agents may be infinite. -/
theorem theorem_11_7_common_placement [Finite X] {d : ℕ} (hd : 1 < d) :
    ∃ ρ : X → Fin d → ℝ, ∀ R : N → X → X → Prop, (∀ i, IsPreference (R i)) →
      ∃ P : N → (Fin d → ℝ) → (Fin d → ℝ) → Prop, (∀ i, IsPreference (P i) ∧
        ConvexPref (S := (Set.univ : Set (Fin d → ℝ))) fun a b => P i a b) ∧
        ∀ i x z, R i x z ↔ P i (ρ x) (ρ z) := by
  have := Fintype.ofFinite X
  have hρ := (polygonPlacement_extreme hd _).comp (Fintype.equivFin X).injective
  exact ⟨_, fun R hR => ⟨fun i => hullPref _ (R i),
    fun i => ⟨hullPref_isPreference _ (hR i), hullPref_convex _ (R i)⟩,
    fun i => (claim_11_2_hullPref_spec hρ (hR i)).1⟩⟩

/-- In dimension `0` the last two cases of Theorem 11.7 fail: one agent with a strict preference
between two alternatives. -/
theorem claim_11_2_convex_dimension_zero : ∃ R : Fin 1 → Fin 2 → Fin 2 → Prop,
    (∀ i, IsPreference (R i)) ∧ ¬ ConvexRationalizable 0 R := by
  refine ⟨fun _ x z => x ≤ z, fun _ => ⟨le_total, fun _ _ _ => le_trans⟩, ?_⟩
  rintro ⟨ρ, P, hP, h⟩
  have h1 := (h 0 0 1).1 (by decide)
  rw [Subsingleton.elim (ρ 0) (ρ 1)] at h1
  have h2 := (h 0 1 0).2 (by rwa [Subsingleton.elim (ρ 0) (ρ 1)])
  exact absurd h2 (by decide)

/-- One dimension is not enough: with three alternatives and three agents, each of whom likes a
different alternative least and the other two equally, no placement on a line admits convex
preferences, because one alternative lies between the two others. -/
theorem claim_11_2_convex_line_refutation : ∃ R : Fin 3 → Fin 3 → Fin 3 → Prop,
    (∀ i, IsPreference (R i)) ∧ ¬ ConvexRationalizable 1 R := by
  refine ⟨fun i x z => x = i → z = i, fun i => ⟨fun x z => ?_, fun x y z hxy hyz hx =>
    hyz (hxy hx)⟩, ?_⟩
  · by_cases hx : x = i
    · exact Or.inr fun _ => hx
    · exact Or.inl fun h => (hx h).elim
  rintro ⟨ρ, P, hP, h⟩
  have mid : ∀ a m b : Fin 3, a ≠ m → b ≠ m → ρ a 0 ≤ ρ m 0 → ρ m 0 ≤ ρ b 0 → False := by
    intro a m b ham hbm h1 h2
    have hconv := (convexPref_univ_iff _).1 (hP m).2 (ρ a)
    have ha : ρ a ∈ UpperContour (P m) (ρ a) := (h m a a).1 fun h => h
    have hb : ρ b ∈ UpperContour (P m) (ρ a) := (h m b a).1 fun h => (hbm h).elim
    have hseg : ρ m 0 ∈ segment ℝ (ρ a 0) (ρ b 0) := by
      rw [segment_eq_Icc (h1.trans h2)]
      exact ⟨h1, h2⟩
    obtain ⟨s, t, hs, ht, hst, he⟩ := hseg
    have hm : s • ρ a + t • ρ b = ρ m := by
      funext j
      rw [Subsingleton.elim j 0]
      exact he
    have hma : P m (ρ m) (ρ a) := hm ▸ hconv ha hb hs ht hst
    exact ham ((h m m a).2 hma rfl)
  rcases le_total (ρ 0 0) (ρ 1 0) with h1 | h1 <;> rcases le_total (ρ 1 0) (ρ 2 0) with h2 | h2 <;>
    rcases le_total (ρ 0 0) (ρ 2 0) with h3 | h3
  · exact mid 0 1 2 (by decide) (by decide) h1 h2
  · exact mid 0 1 2 (by decide) (by decide) h1 h2
  · exact mid 0 2 1 (by decide) (by decide) h3 h2
  · exact mid 2 0 1 (by decide) (by decide) h3 h1
  · exact mid 1 0 2 (by decide) (by decide) h1 h3
  · exact mid 1 2 0 (by decide) (by decide) h2 h3
  · exact mid 2 1 0 (by decide) (by decide) h2 h1
  · exact mid 2 1 0 (by decide) (by decide) h2 h1

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Voting records and Proposition 11.8

Chambers and Echenique, *Revealed Preference Theory*, §11.2.2, pp. 168-169: a voting record is a
finite set of pairs `(y, n)` with `y ≠ n`, where `y` was chosen over `n`. Every record is weakly
rationalizable; it is strongly pair rationalizable iff the relation "chosen over" is acyclic, iff no
nonempty subrecord has the same winners and losers (Proposition 11.8).

Nothing here uses the structure of `ℝᵈ`, so records live on an arbitrary type of alternatives. The
condition `y ≠ n` is part of the definition but follows from each of the equivalent conditions, so
the theorems only use finiteness, which cannot be dropped (`claim_11_2_infinite_record`).
-/

namespace CE.SocialChoice

open CE.Foundations

variable {A : Type*}

/-- A voting record, p. 168: a finite set of pairs (chosen, rejected) of different alternatives. -/
structure IsVotingRecord (V : Set (A × A)) : Prop where
  finite : V.Finite
  ne : ∀ v ∈ V, v.1 ≠ v.2

/-- `Y(V)`, the alternatives chosen in some pair of `V`, p. 169. -/
def votedYes (V : Set (A × A)) : Set A := Prod.fst '' V

/-- `N(V)`, the alternatives rejected in some pair of `V`, p. 169. -/
def votedNo (V : Set (A × A)) : Set A := Prod.snd '' V

/-- `X(V) = Y(V) ∪ N(V)`, p. 169. -/
def votedItems (V : Set (A × A)) : Set A := votedYes V ∪ votedNo V

/-- `u` strongly pair rationalizes `V`, p. 168: chosen alternatives have higher utility. -/
def StronglyPairRationalizes (u : A → ℝ) (V : Set (A × A)) : Prop := ∀ v ∈ V, u v.2 < u v.1

/-- `V` is strongly pair rationalizable, p. 168. -/
def StronglyPairRationalizable (V : Set (A × A)) : Prop := ∃ u : A → ℝ, StronglyPairRationalizes u V

/-- The strict revealed preference relation of a record, p. 168. -/
def VotedOver (V : Set (A × A)) (x y : A) : Prop := (x, y) ∈ V

/-- The weak revealed preference relation of a record: the strict one together with equality,
p. 168. -/
def VotedWeakly (V : Set (A × A)) (x y : A) : Prop := VotedOver V x y ∨ x = y

/-- The items of a voting record form a finite set. -/
theorem votedItems_finite {V : Set (A × A)} (hV : V.Finite) : (votedItems V).Finite :=
  (hV.image _).union (hV.image _)

/-- Every voting record is weakly rationalizable, by complete indifference, p. 168. -/
theorem claim_11_2_weakly_rationalizable (V : Set (A × A)) (c : ℝ) :
    ∀ v ∈ V, (fun _ : A => c) v.2 ≤ (fun _ : A => c) v.1 := fun _ _ => le_refl c

/-- Acyclicity of the revealed preference pair is acyclicity of its strict part, p. 168. -/
theorem claim_11_2_acyclic_pair_iff (V : Set (A × A)) :
    AcyclicPair (VotedWeakly V) (VotedOver V) ↔ AcyclicRel (VotedOver V) := by
  constructor
  · exact fun h x y hxy => h x y (Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ hxy)
  · intro h x y hxy
    refine h x y ?_
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with hbc | rfl
      · exact ih.tail hbc
      · exact ih

/-- If every nonempty part of a finite record has different sets of winners and losers, the record
is acyclic: a cycle would give a part with equal sets. -/
theorem acyclic_of_votedYes_ne {V : Set (A × A)}
    (h : ∀ V' ⊆ V, V'.Nonempty → votedYes V' ≠ votedNo V') : AcyclicRel (VotedOver V) := by
  intro x y hxy hyx
  let C : Set A := {z | Relation.ReflTransGen (VotedOver V) x z ∧
    Relation.ReflTransGen (VotedOver V) z y}
  have hx : x ∈ C := ⟨Relation.ReflTransGen.refl, hxy⟩
  have hy : y ∈ C := ⟨hxy, Relation.ReflTransGen.refl⟩
  let W : Set (A × A) := {v ∈ V | v.1 ∈ C ∧ v.2 ∈ C}
  have h0 : ((y, x) : A × A) ∈ W := ⟨hyx, hy, hx⟩
  refine h W (fun _ hv => hv.1) ⟨_, h0⟩ ?_
  have h1 : votedYes W = C := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv.2.1
    · intro hz
      rcases Relation.ReflTransGen.cases_head hz.2 with rfl | ⟨w, hzw, hwy⟩
      · exact ⟨_, h0, rfl⟩
      · exact ⟨(z, w), ⟨hzw, hz, hz.1.tail hzw, hwy⟩, rfl⟩
  have h2 : votedNo W = C := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv.2.2
    · intro hz
      rcases Relation.ReflTransGen.cases_tail hz.1 with rfl | ⟨w, hxw, hwz⟩
      · exact ⟨_, h0, rfl⟩
      · exact ⟨(w, z), ⟨hwz, ⟨hxw, Relation.ReflTransGen.head hwz hz.2⟩, hz⟩, rfl⟩
  rw [h1, h2]

/-- An acyclic finite record has a utility: count the alternatives that are, directly or
indirectly, revealed worse. -/
theorem exists_utility_of_acyclic_record {V : Set (A × A)} (hV : V.Finite)
    (h : AcyclicRel (VotedOver V)) : StronglyPairRationalizable V := by
  let S : A → Set A := fun x => {z | Relation.TransGen (VotedOver V) x z}
  have hS : ∀ x, (S x).Finite := fun x => (hV.image Prod.snd).subset fun z hz => by
    obtain ⟨w, -, hw⟩ := Relation.TransGen.tail'_iff.1 hz
    exact ⟨_, hw, rfl⟩
  refine ⟨fun x => ((S x).ncard : ℝ), fun v hv => Nat.cast_lt.2 (Set.ncard_lt_ncard ?_ (hS _))⟩
  have h1 : VotedOver V v.1 v.2 := hv
  refine ⟨fun z hz => Relation.TransGen.head h1 hz, fun hsub => ?_⟩
  have h2 : Relation.TransGen (VotedOver V) v.2 v.2 := hsub (Relation.TransGen.single h1)
  obtain ⟨w, hw, hw'⟩ := Relation.TransGen.tail'_iff.1 h2
  exact h _ _ hw hw'

/-- **Proposition 11.8** (Chambers-Echenique, p. 169; Kalandrakis). A voting record is strongly pair
rationalizable iff no nonempty subrecord has the same set of winners as of losers. -/
theorem proposition_11_8 {V : Set (A × A)} (hV : IsVotingRecord V) :
    StronglyPairRationalizable V ↔
      ∀ V' ⊆ V, V'.Nonempty → votedYes V' ≠ votedNo V' := by
  refine ⟨?_, fun h => exists_utility_of_acyclic_record hV.finite (acyclic_of_votedYes_ne h)⟩
  rintro ⟨u, hu⟩ V' hsub hne he
  obtain ⟨y, ⟨v, hv, rfl⟩, hmin⟩ := Set.exists_min_image (votedYes V') u
    ((hV.finite.subset hsub).image _) (hne.image _)
  have : v.2 ∈ votedYes V' := he ▸ ⟨v, hv, rfl⟩
  exact absurd (hu v (hsub hv)) (not_lt.2 (hmin _ this))

/-- A voting record is strongly rationalizable iff its revealed preference pair has no cycles,
p. 168. -/
theorem claim_11_2_strongly_iff_acyclic {V : Set (A × A)} (hV : IsVotingRecord V) :
    StronglyPairRationalizable V ↔ AcyclicPair (VotedWeakly V) (VotedOver V) := by
  rw [claim_11_2_acyclic_pair_iff]
  exact ⟨fun h => acyclic_of_votedYes_ne ((proposition_11_8 hV).1 h),
    exists_utility_of_acyclic_record hV.finite⟩

/-- Finiteness of the record is needed in Proposition 11.8: on the line, "`n + 1` beats `n` for all
integers `n`" is rationalized by the identity, but every integer is a winner and a loser. -/
theorem claim_11_2_infinite_record : ∃ V : Set (ℝ × ℝ), V.Nonempty ∧ (∀ v ∈ V, v.1 ≠ v.2) ∧
    StronglyPairRationalizable V ∧ votedYes V = votedNo V := by
  refine ⟨Set.range fun n : ℤ => ((n : ℝ) + 1, (n : ℝ)), Set.range_nonempty _, ?_, ⟨id, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    simp
  · rintro _ ⟨n, rfl⟩
    simp
  · ext x
    simp only [votedYes, votedNo, ← Set.range_comp, Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by push_cast; rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n - 1, by push_cast; ring⟩

/-- A concrete voting record that is not strongly pair rationalizable: a cycle of length three. -/
theorem claim_11_2_cyclic_record : ∃ V : Set (Fin 3 × Fin 3), IsVotingRecord V ∧
    ¬ StronglyPairRationalizable V := by
  refine ⟨{(0, 1), (1, 2), (2, 0)}, ⟨Set.toFinite _, ?_⟩, ?_⟩
  · rintro v (rfl | rfl | rfl) <;> decide
  · rintro ⟨u, hu⟩
    have h1 : u 1 < u 0 := hu (0, 1) (by simp)
    have h2 : u 2 < u 1 := hu (1, 2) (by simp)
    have h3 : u 0 < u 2 := hu (2, 0) (by simp)
    exact lt_irrefl _ (h1.trans (h3.trans h2))

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Voting records and concave utility: Theorem 11.9

Chambers and Echenique, *Revealed Preference Theory*, §11.2.2, pp. 169-171: a voting record is
strongly pair rationalizable by a concave utility iff every nonempty subrecord `V'` has an extreme
point of `X(V')` that was never chosen in `V'`; strictly concave and quasiconcave utilities give the
same condition (`theorem_11_9`). Example 11.10 is a rationalizable record that violates it.

The book proves (I) and (II) equivalent and does not discuss (III) and (IV). Its proof of (I) ⟹ (II)
uses the theorem of the alternative; ours is an induction. An extreme point that is never chosen is
taken out, the remaining record is rationalized, and the utility is cut by an affine function that
is very low at the point taken out and large elsewhere on the finite set `X(V)`. For (III) a small
multiple of `‖x‖²` is subtracted. The results hold in every real inner product space.
-/

namespace CE.SocialChoice

open CE.Foundations Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `E(X)`, the extreme points of an arbitrary set `X`, p. 169: points of `X` that are not convex
combinations of other points of `X`. -/
def votingExtreme (X : Set E) : Set E := {x ∈ X | x ∉ convexHull ℝ (X \ {x})}

/-- Condition (I) of Theorem 11.9. -/
def ExtremeLoser (V : Set (E × E)) : Prop :=
  ∀ V' ⊆ V, V'.Nonempty → ∃ x, x ∈ votingExtreme (votedItems V') \ votedYes V'

/-- The extreme points of the convex hull of `X` are extreme points of `X` in the book's sense. -/
theorem extremePoints_subset_votingExtreme (X : Set E) :
    (convexHull ℝ X).extremePoints ℝ ⊆ votingExtreme X := by
  intro x hx
  refine ⟨extremePoints_convexHull_subset hx, fun hn => ?_⟩
  have := extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono (Set.sdiff_subset : X \ {x} ⊆ X)) ⟨hn, hx⟩)
  exact this.2 rfl

/-- A finite set lies in the convex hull of its extreme points. -/
theorem subset_convexHull_votingExtreme {X : Set E} (hX : X.Finite) :
    X ⊆ convexHull ℝ (votingExtreme X) := by
  have h1 := closure_convexHull_extremePoints (hX.isCompact_convexHull ℝ) (convex_convexHull ℝ X)
  have h2 : ((convexHull ℝ X).extremePoints ℝ).Finite := hX.subset extremePoints_convexHull_subset
  rw [(h2.isClosed_convexHull ℝ).closure_eq] at h1
  exact ((subset_convexHull ℝ X).trans h1.ge).trans
    (convexHull_mono (extremePoints_subset_votingExtreme X))

/-- The fact used on p. 170: on a nonempty finite set, a concave function, and even a quasiconcave
one, attains its minimum at an extreme point. -/
theorem claim_11_2_minimizer_extreme {X : Set E} (hX : X.Finite) (hne : X.Nonempty) {u : E → ℝ}
    (hu : QuasiconcaveOn ℝ Set.univ u) : ∃ x ∈ votingExtreme X, ∀ z ∈ X, u x ≤ u z := by
  have hE : (votingExtreme X).Nonempty := by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact hne.mono (subset_convexHull_votingExtreme hX)
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image (votingExtreme X) u (hX.subset fun _ h => h.1) hE
  refine ⟨x, hx, fun z hz => ?_⟩
  by_contra hlt
  have hsub : convexHull ℝ (votingExtreme X) ⊆ {w ∈ Set.univ | u z < u w} := convexHull_min
    (fun w hw => ⟨Set.mem_univ w, (not_le.1 hlt).trans_le (hmin w hw)⟩) (hu.convex_gt (u z))
  exact lt_irrefl _ (hsub (subset_convexHull_votingExtreme hX hz)).2

/-- (IV) implies (I) in Theorem 11.9. -/
theorem extremeLoser_of_quasiconcave {V : Set (E × E)} (hV : V.Finite) {u : E → ℝ}
    (hu : QuasiconcaveOn ℝ Set.univ u) (hr : StronglyPairRationalizes u V) : ExtremeLoser V := by
  intro V' hsub ⟨v, hv⟩
  obtain ⟨x, hx, hmin⟩ := claim_11_2_minimizer_extreme (votedItems_finite (hV.subset hsub))
    ⟨v.1, Or.inl ⟨v, hv, rfl⟩⟩ hu
  refine ⟨x, hx, ?_⟩
  rintro ⟨w, hw, rfl⟩
  exact absurd (hr w (hsub hw)) (not_lt.2 (hmin _ (Or.inr ⟨w, hw, rfl⟩)))

/-- The cutting step: a concave `u` can be lowered at a point `x` outside the convex hull of a
finite set `S`, below all values on `S`, without changing it on `S`. -/
theorem exists_concave_cut {S : Set E} (hS : S.Finite) {x : E} (hx : x ∉ convexHull ℝ S)
    {u : E → ℝ} (hu : ConcaveOn ℝ Set.univ u) :
    ∃ w : E → ℝ, ConcaveOn ℝ Set.univ w ∧ (∀ z ∈ S, w z = u z) ∧ ∀ z ∈ S, w x < w z := by
  obtain ⟨f, s, hfx, hfS⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
    (hS.isClosed_convexHull ℝ) hx
  have hev : ∀ᶠ M : ℝ in atTop, ∀ z ∈ S, u z ≤ M * (f z - s) ∧ M * (f x - s) < u z := by
    refine (eventually_all_finite hS).2 fun z hz => ?_
    have h1 : 0 < f z - s := sub_pos.2 (hfS z (subset_convexHull ℝ S hz))
    have h2 : f x - s < 0 := sub_neg.2 hfx
    filter_upwards [eventually_ge_atTop (u z / (f z - s)), eventually_gt_atTop (u z / (f x - s))]
      with M hM1 hM2
    exact ⟨(div_le_iff₀ h1).1 hM1, (div_lt_iff_of_neg h2).1 hM2⟩
  obtain ⟨M, hM⟩ := hev.exists
  have hg : ConcaveOn ℝ Set.univ fun z => M * (f z - s) := by
    refine ⟨convex_univ, fun a _ b _ α β _ _ hαβ => le_of_eq ?_⟩
    simp only [smul_eq_mul, map_add, map_smul]
    linear_combination (-(M * s)) * hαβ
  refine ⟨u ⊓ fun z => M * (f z - s), hu.inf hg, fun z hz => ?_, fun z hz => ?_⟩
  · exact min_eq_left (hM z hz).1
  · have : (u ⊓ fun z => M * (f z - s)) z = u z := min_eq_left (hM z hz).1
    rw [this]
    exact (min_le_right _ _).trans_lt (hM z hz).2

/-- (I) implies (II) in Theorem 11.9. -/
theorem exists_concave_of_extremeLoser {V : Set (E × E)} (hV : V.Finite) (h : ExtremeLoser V) :
    ∃ u : E → ℝ, ConcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u V := by
  induction hn : V.ncard using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases V.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, concaveOn_const 0 convex_univ, fun v hv => hv.elim⟩
    obtain ⟨x, ⟨hxV, hxE⟩, hxY⟩ := h V subset_rfl hne
    have hy : ∀ v ∈ V, v.1 ≠ x := fun v hv he => hxY ⟨v, hv, he⟩
    obtain ⟨v₀, hv₀, hv₀x⟩ : x ∈ votedNo V := hxV.resolve_left hxY
    let W : Set (E × E) := {v ∈ V | v.2 ≠ x}
    have hWV : W ⊂ V := ⟨fun _ hv => hv.1, fun hs => (hs hv₀).2 hv₀x⟩
    obtain ⟨u, hu, hr⟩ := ih W.ncard (hn ▸ Set.ncard_lt_ncard hWV hV) (hV.subset hWV.1)
      (fun V' hV' => h V' (hV'.trans hWV.1)) rfl
    obtain ⟨w, hw, h1, h2⟩ := exists_concave_cut
      ((votedItems_finite hV).subset (Set.sdiff_subset : votedItems V \ {x} ⊆ _)) hxE hu
    refine ⟨w, hw, fun v hv => ?_⟩
    have hv1 : v.1 ∈ votedItems V \ {x} := ⟨Or.inl ⟨v, hv, rfl⟩, hy v hv⟩
    by_cases hvx : v.2 = x
    · rw [hvx]
      exact h2 _ hv1
    · rw [h1 _ hv1, h1 _ ⟨Or.inr ⟨v, hv, rfl⟩, hvx⟩]
      exact hr v ⟨hv, hvx⟩

/-- The squared length is strictly convex: the exact defect. -/
theorem norm_sq_mixture (x y : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, conj_trivial]
  obtain rfl : b = 1 - a := by linarith
  ring

/-- (II) implies (III) in Theorem 11.9: a concave utility that rationalizes a finite record can be
made strictly concave. -/
theorem exists_strictConcave_of_concave {V : Set (E × E)} (hV : V.Finite) {u : E → ℝ}
    (hu : ConcaveOn ℝ Set.univ u) (hr : StronglyPairRationalizes u V) :
    ∃ w : E → ℝ, StrictConcaveOn ℝ Set.univ w ∧ StronglyPairRationalizes w V := by
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ v ∈ V, u v.2 - ε * ‖v.2‖ ^ 2 < u v.1 - ε * ‖v.1‖ ^ 2 := by
    refine (eventually_all_finite hV).2 fun v hv => ?_
    have h1 : Continuous fun ε : ℝ => u v.2 - ε * ‖v.2‖ ^ 2 := by fun_prop
    have h2 : Continuous fun ε : ℝ => u v.1 - ε * ‖v.1‖ ^ 2 := by fun_prop
    exact h1.continuousAt.eventually_lt h2.continuousAt (by simpa using hr v hv)
  obtain ⟨ε, hε, hpos⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  refine ⟨fun z => u z - ε * ‖z‖ ^ 2, ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩, hε⟩
  have h1 := hu.2 (Set.mem_univ x) (Set.mem_univ y) ha.le hb.le hab
  have h2 : 0 < ε * (a * b * ‖x - y‖ ^ 2) := by
    have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have : (0 : ℝ) < ε := hpos
    positivity
  simp only [smul_eq_mul] at h1 ⊢
  rw [norm_sq_mixture x y hab]
  linarith

/-- **Theorem 11.9** (Chambers-Echenique, p. 169; Kalandrakis). For a voting record the following
are equivalent: (I) every nonempty subrecord has an extreme point of its set of items that was never
chosen in it; strong pair rationalizability by (II) a concave, (III) a strictly concave, (IV) a
quasiconcave utility function. -/
theorem theorem_11_9 {V : Set (E × E)} (hV : IsVotingRecord V) :
    List.TFAE [ExtremeLoser V,
      ∃ u : E → ℝ, ConcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u V,
      ∃ u : E → ℝ, StrictConcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u V,
      ∃ u : E → ℝ, QuasiconcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u V] := by
  tfae_have 1 → 2 := exists_concave_of_extremeLoser hV.finite
  tfae_have 2 → 3 := fun ⟨_, hu, hr⟩ => exists_strictConcave_of_concave hV.finite hu hr
  tfae_have 3 → 4 := fun ⟨u, hu, hr⟩ => ⟨u, hu.concaveOn.quasiconcaveOn, hr⟩
  tfae_have 4 → 1 := fun ⟨_, hu, hr⟩ => extremeLoser_of_quasiconcave hV.finite hu hr
  tfae_finish

/-- The system of inequalities in the proof on p. 170: a finite record on `ℝᵈ` has a concave strong
rationalization iff there are numbers `U x` and vectors `p x` with `U y > U n` for all votes
`(y, n)` and `U y ≤ U x + p x · (y - x)` for all items `x`, `y`. The utility is the book's
`u z = min_x (U x + p x · (z - x))`. -/
theorem claim_11_2_afriat_numbers {κ : Type*} [Fintype κ] {V : Set ((κ → ℝ) × (κ → ℝ))}
    (hV : V.Finite) : (∃ u, ConcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u V) ↔
      ∃ (U : (κ → ℝ) → ℝ) (p : (κ → ℝ) → κ → ℝ), StronglyPairRationalizes U V ∧
        ∀ x ∈ votedItems V, ∀ y ∈ votedItems V, U y ≤ U x + p x ⬝ᵥ (y - x) := by
  constructor
  · rintro ⟨u, hu, hr⟩
    choose p hp using fun x => proposition_1_11 hu (x := x) (by simp)
    exact ⟨u, p, hr, fun x _ y _ => hp x y (Set.mem_univ y)⟩
  · rintro ⟨U, p, hr, hp⟩
    rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · exact ⟨fun _ => 0, concaveOn_const 0 convex_univ, fun v hv => hv.elim⟩
    let S := (votedItems_finite hV).toFinset
    have hS : ∀ {x}, x ∈ S ↔ x ∈ votedItems V := (votedItems_finite hV).mem_toFinset
    have hne : S.Nonempty := ⟨v₀.1, hS.2 (Or.inl ⟨v₀, hv₀, rfl⟩)⟩
    let u : (κ → ℝ) → ℝ := fun z => S.inf' hne fun x => U x + p x ⬝ᵥ (z - x)
    have hu : ∀ x ∈ votedItems V, u x = U x := fun x hx => by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun y hy => hp y (hS.1 hy) x hx)
      refine (Finset.inf'_le _ (hS.2 hx)).trans ?_
      simp
    refine ⟨u, ⟨convex_univ, fun y _ z _ a b ha hb hab => Finset.le_inf' _ _ fun x hx => ?_⟩,
      fun v hv => ?_⟩
    · have h1 : u y ≤ U x + p x ⬝ᵥ (y - x) := Finset.inf'_le _ hx
      have h2 : u z ≤ U x + p x ⬝ᵥ (z - x) := Finset.inf'_le _ hx
      have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at h3 ⊢
      refine h3.trans (le_of_eq ?_)
      linear_combination (U x - p x ⬝ᵥ x) * hab
    · rw [hu _ (Or.inl ⟨v, hv, rfl⟩), hu _ (Or.inr ⟨v, hv, rfl⟩)]
      exact hr v hv

/-- Condition (I) implies that winners and losers never coincide, p. 169. -/
theorem claim_11_2_extremeLoser_ne {V : Set (E × E)} (h : ExtremeLoser V) :
    ∀ V' ⊆ V, V'.Nonempty → votedYes V' ≠ votedNo V' := by
  intro V' hsub hne he
  obtain ⟨x, hx, hxY⟩ := h V' hsub hne
  exact hxY (hx.1.elim id fun hN => he ▸ hN)

/-- The record of Example 11.10. -/
def lineRecord : Set (ℝ × ℝ) := {(0, 1), (2, 1)}

/-- The data of Example 11.10 form a voting record. -/
theorem lineRecord_isVotingRecord : IsVotingRecord lineRecord := by
  refine ⟨(Set.finite_singleton _).insert _, ?_⟩
  rintro v (rfl | rfl) <;> norm_num

/-- **Example 11.10** (Chambers-Echenique, p. 169): the extreme points of the items `{0, 1, 2}` of
the record are `0` and `2`, and both were chosen. -/
theorem example_11_10_extreme :
    votingExtreme (votedItems lineRecord) = {0, 2} ∧ votedYes lineRecord = {0, 2} := by
  have hY : votedYes lineRecord = {0, 2} := by simp [votedYes, lineRecord]
  have hN : votedNo lineRecord = {1} := by simp [votedNo, lineRecord]
  refine ⟨?_, hY⟩
  rw [votedItems, hY, hN]
  ext x
  constructor
  · rintro ⟨(h | h), hx⟩
    · exact h
    · obtain rfl : x = 1 := h
      refine (hx ?_).elim
      have h1 : segment ℝ (0 : ℝ) 2 ⊆ convexHull ℝ (({0, 2} ∪ {1} : Set ℝ) \ {1}) :=
        segment_subset_convexHull (by norm_num) (by norm_num)
      refine h1 ?_
      rw [segment_eq_Icc (by norm_num)]
      norm_num
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, fun h => ?_⟩
      have h1 : convexHull ℝ (({0, 2} ∪ {1} : Set ℝ) \ {0}) ⊆ Set.Ici 1 := by
        refine convexHull_min ?_ (convex_Ici 1)
        rintro y ⟨((rfl | rfl) | rfl), hy⟩
        · exact (hy rfl).elim
        · norm_num
        · norm_num
      have := h1 h
      norm_num at this
    · refine ⟨by norm_num, fun h => ?_⟩
      have h1 : convexHull ℝ (({0, 2} ∪ {1} : Set ℝ) \ {2}) ⊆ Set.Iic 1 := by
        refine convexHull_min ?_ (convex_Iic 1)
        rintro y ⟨((rfl | rfl) | rfl), hy⟩
        · norm_num
        · exact (hy rfl).elim
        · norm_num
      have := h1 h
      norm_num at this

/-- **Example 11.10** (Chambers-Echenique, p. 169). The record `{(0, 1), (2, 1)}` on the line is
strongly pair rationalizable, but by no concave and by no quasiconcave utility function. -/
theorem example_11_10 : StronglyPairRationalizable lineRecord ∧ ¬ ExtremeLoser lineRecord ∧
    (¬ ∃ u : ℝ → ℝ, ConcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u lineRecord) ∧
    ¬ ∃ u : ℝ → ℝ, QuasiconcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u lineRecord := by
  have hI : ¬ ExtremeLoser lineRecord := fun h => by
    obtain ⟨x, hx, hxY⟩ := h lineRecord subset_rfl ⟨(0, 1), by simp [lineRecord]⟩
    rw [example_11_10_extreme.1] at hx
    rw [example_11_10_extreme.2] at hxY
    exact hxY hx
  have hT := theorem_11_9 lineRecord_isVotingRecord
  refine ⟨⟨fun x => |x - 1|, ?_⟩, hI, fun h => hI ((hT.out 1 2).2 h), fun h =>
    hI ((hT.out 1 4).2 h)⟩
  rintro v (rfl | rfl) <;> norm_num

/-- Condition (I) is strictly stronger than the condition of Proposition 11.8, p. 169. -/
theorem claim_11_2_extremeLoser_strictly_stronger : ∃ V : Set (ℝ × ℝ), IsVotingRecord V ∧
    (∀ V' ⊆ V, V'.Nonempty → votedYes V' ≠ votedNo V') ∧ ¬ ExtremeLoser V :=
  ⟨lineRecord, lineRecord_isVotingRecord,
    (proposition_11_8 lineRecord_isVotingRecord).1 example_11_10.1, example_11_10.2.1⟩

/-- A record that satisfies the four conditions of Theorem 11.9: on the line, `1` beats `0` and
`2`. -/
theorem theorem_11_9_instance : IsVotingRecord ({(1, 0), (1, 2)} : Set (ℝ × ℝ)) ∧
    ExtremeLoser ({(1, 0), (1, 2)} : Set (ℝ × ℝ)) := by
  have hV : IsVotingRecord ({(1, 0), (1, 2)} : Set (ℝ × ℝ)) := by
    refine ⟨Set.toFinite _, ?_⟩
    rintro v (rfl | rfl) <;> norm_num
  refine ⟨hV, extremeLoser_of_quasiconcave (u := fun x => -‖x - 1‖) hV.finite
    (ConcaveOn.quasiconcaveOn ?_) ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h1 : a • x + b • y - 1 = a • (x - 1) + b • (y - 1) := by
      simp only [smul_eq_mul]
      linear_combination hab
    have h2 := norm_add_le (a • (x - 1)) (b • (y - 1))
    rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb] at h2
    simp only [h1]
    simp only [smul_eq_mul] at h2 ⊢
    linarith
  · rintro v (rfl | rfl) <;> norm_num

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Voting records and Euclidean or linear preferences: Theorem 11.11, Remark 11.12

Chambers and Echenique, *Revealed Preference Theory*, §11.2.2, pp. 171-172: when policy positions
are observed, a voting record `(y₁, n₁), …, (y_K, n_K)` is strongly rationalized by a Euclidean
preference iff, whenever a weighted average of the `y_k` equals the same weighted average of the
`n_k`, the weighted average of `‖y_k‖²` is less than that of `‖n_k‖²` (`theorem_11_11`). For linear
preferences the two weighted averages must never coincide (`remark_11_12`).

Records are families indexed by `k = 1, …, K` here, as in the book, because the conditions sum over
`k`. The assumption `y_k ≠ n_k` is not needed: both sides fail without it. Both results follow from
the theorem of the alternative of Chapter 1.
-/

namespace CE.SocialChoice

open CE.Foundations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean preference with ideal point `b` strongly rationalizes the record `V`, p. 171:
every chosen position is strictly closer to `b` than the rejected one. -/
def EuclideanRationalizesRecord (b : E) (V : Set (E × E)) : Prop :=
  ∀ v ∈ V, ‖v.1 - b‖ < ‖v.2 - b‖

/-- The linear preference with utility `⟪p, ·⟫` strongly rationalizes the record `V`, p. 172. -/
def LinearRationalizesRecord (p : E) (V : Set (E × E)) : Prop :=
  ∀ v ∈ V, inner ℝ p v.2 < inner ℝ p v.1

omit [InnerProductSpace ℝ E] in
/-- In terms of the Euclidean preference relation: chosen positions are strictly preferred. -/
theorem euclideanRationalizesRecord_iff_strict (b : E) (V : Set (E × E)) :
    EuclideanRationalizesRecord b V ↔
      ∀ v ∈ V, StrictPart (MWG.SocialChoice.euclidPref b) v.1 v.2 :=
  forall₂_congr fun _ _ => ⟨fun h => ⟨h.le, not_le.2 h⟩, fun h => not_le.1 h.2⟩

/-- The calculation of pp. 171-172: for `λ = x - z` and `c = (x·x - z·z) / 2` the Euclidean
preference with ideal point `y` ranks `x` above `z` iff `λ·y > c`, below iff `λ·y < c`, and is
indifferent iff `λ·y = c`. -/
theorem claim_11_2_election_halfspace (x z y : E) :
    (‖x - y‖ < ‖z - y‖ ↔ (inner ℝ x x - inner ℝ z z) / 2 < inner ℝ (x - z) y) ∧
      (‖z - y‖ < ‖x - y‖ ↔ inner ℝ (x - z) y < (inner ℝ x x - inner ℝ z z) / 2) ∧
      (‖x - y‖ = ‖z - y‖ ↔ inner ℝ (x - z) y = (inner ℝ x x - inner ℝ z z) / 2) := by
  have hx : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hz : ‖z - y‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z y + ‖y‖ ^ 2 := norm_sub_sq_real z y
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hx, hz, inner_sub_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

/-- The linear functional `⟪p, ·⟫`. -/
noncomputable def innerFunctional (p : E) : E →ₗ[ℝ] ℝ := (innerₛₗ ℝ) p

/-- Its values. -/
theorem innerFunctional_apply (p x : E) : innerFunctional p x = inner ℝ p x := rfl

/-- A combination of inner products vanishes identically iff the combination of vectors is zero. -/
theorem inner_combination_eq_zero {κ : Type*} [Fintype κ] (η : κ → ℝ) (w : κ → E) :
    (∀ x, ∑ k, η k * inner ℝ (w k) x = 0) ↔ ∑ k, η k • w k = 0 := by
  have h : ∀ x, ∑ k, η k * inner ℝ (w k) x = inner ℝ (∑ k, η k • w k) x := fun x => by
    simp [sum_inner, inner_smul_left]
  simp only [h]
  exact ⟨fun h => inner_self_eq_zero.1 (h _), fun h x => by rw [h, inner_zero_left]⟩

variable {κ : Type*} [Fintype κ]

omit [Fintype κ] in
/-- The homogeneous system on p. 172: an ideal point exists iff there are `b` and `α > 0` with
`b·(y_k - n_k) - α (y_k·y_k - n_k·n_k)/2 > 0` for all `k`. -/
theorem claim_11_2_homogeneous_system (y n : κ → E) :
    (∃ b, ∀ k, ‖y k - b‖ < ‖n k - b‖) ↔ ∃ (b : E) (α : ℝ), 0 < α ∧ ∀ k,
      0 < inner ℝ b (y k - n k) - α * ((inner ℝ (y k) (y k) - inner ℝ (n k) (n k)) / 2) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, 1, one_pos, fun k => ?_⟩
    have := (claim_11_2_election_halfspace _ _ _).1.1 (hb k)
    rw [real_inner_comm b (y k - n k)] at this
    linarith
  · rintro ⟨b, α, hα, hb⟩
    refine ⟨α⁻¹ • b, fun k => (claim_11_2_election_halfspace _ _ _).1.2 ?_⟩
    rw [inner_smul_right, real_inner_comm b (y k - n k), inv_mul_eq_div, lt_div_iff₀ hα]
    linarith [hb k]

/-- **Theorem 11.11** for records indexed by any finite set, in any real inner product space. -/
theorem euclidean_record_iff (y n : κ → E) :
    (∃ b, ∀ k, ‖y k - b‖ < ‖n k - b‖) ↔ ∀ lam : κ → ℝ, (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
      ∑ k, lam k • y k = ∑ k, lam k • n k →
        ∑ k, lam k * inner ℝ (y k) (y k) < ∑ k, lam k * inner ℝ (n k) (n k) := by
  have hsub : ∀ lam : κ → ℝ, ∑ k, lam k • y k = ∑ k, lam k • n k ↔
      ∑ k, lam k • (y k - n k) = 0 := fun lam => by
    simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  have hval : ∀ lam : κ → ℝ,
      ∑ k, lam k * ((inner ℝ (y k) (y k) - inner ℝ (n k) (n k)) / 2) =
        (∑ k, lam k * inner ℝ (y k) (y k) - ∑ k, lam k * inner ℝ (n k) (n k)) / 2 := fun lam => by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have key := motzkin_functional_affine (K := ℝ) (V := E) (fun k => innerFunctional (y k - n k))
    (fun l : Empty => l.elim) (fun l : Empty => l.elim)
    (fun k => (inner ℝ (y k) (y k) - inner ℝ (n k) (n k)) / 2) (fun l => l.elim) fun l => l.elim
  simp only [innerFunctional_apply, IsEmpty.forall_iff, and_true, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, true_and, hval, inner_combination_eq_zero] at key
  have h1 : (∃ b, ∀ k, ‖y k - b‖ < ‖n k - b‖) ↔ ∃ b, ∀ k,
      (inner ℝ (y k) (y k) - inner ℝ (n k) (n k)) / 2 < inner ℝ (y k - n k) b :=
    exists_congr fun b => forall_congr' fun k => (claim_11_2_election_halfspace _ _ _).1
  rw [h1, key]
  constructor
  · intro h lam hlam hs he
    by_contra hlt
    refine h ⟨lam, fun l => l.elim, fun l => l.elim, hlam, (hsub lam).1 he, Or.inr ⟨?_, ?_⟩⟩
    · by_contra hz
      push Not at hz
      have := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hz k
      linarith
    · linarith [not_lt.1 hlt]
  · rintro h ⟨η, -, -, hη, h0, hs⟩
    have hle : ∑ k, η k * inner ℝ (n k) (n k) ≤ ∑ k, η k * inner ℝ (y k) (y k) := by
      rcases hs with hs | ⟨-, hs⟩ <;> linarith
    have hpos : 0 < ∑ k, η k := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hη k) fun h00 => ?_
      have hz : ∀ k, η k = 0 := fun k =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hη k).1 h00.symm k (Finset.mem_univ k)
      rcases hs with hs | ⟨⟨k, hk⟩, -⟩
      · simp [hz] at hs
      · exact hk.ne' (hz k)
    have h2 := h (fun k => (∑ k, η k)⁻¹ * η k) (fun k => mul_nonneg (inv_pos.2 hpos).le (hη k))
      (by rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne'])
      (by simp only [mul_smul, ← Finset.smul_sum, (hsub η).2 h0])
    simp only [mul_assoc, ← Finset.mul_sum] at h2
    exact absurd ((mul_lt_mul_iff_right₀ (inv_pos.2 hpos)).1 h2) (not_lt.2 hle)

/-- **Theorem 11.11** (Chambers-Echenique, p. 171). The voting record `(y₁, n₁), …, (y_K, n_K)` in
`ℝᵈ` is strongly rationalized by a Euclidean preference iff for all weights `λ ≥ 0` with sum `1`,
`∑ λ_k y_k = ∑ λ_k n_k` implies `∑ λ_k (y_k · y_k) < ∑ λ_k (n_k · n_k)`. -/
theorem theorem_11_11 {d K : ℕ} (y n : Fin K → PolicySpace d) :
    (∃ b, EuclideanRationalizesRecord b (Set.range fun k => (y k, n k))) ↔
      ∀ lam : Fin K → ℝ, (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
        ∑ k, lam k • y k = ∑ k, lam k • n k →
          ∑ k, lam k * inner ℝ (y k) (y k) < ∑ k, lam k * inner ℝ (n k) (n k) := by
  rw [← euclidean_record_iff]
  simp only [EuclideanRationalizesRecord, Set.forall_mem_range]

/-- **Remark 11.12**, first sentence, for records indexed by any finite set in any real inner
product space. -/
theorem linear_record_iff (y n : κ → E) :
    (∃ p : E, ∀ k, inner ℝ p (n k) < inner ℝ p (y k)) ↔ ∀ lam : κ → ℝ, (∀ k, 0 ≤ lam k) →
      ∑ k, lam k = 1 → ∑ k, lam k • y k ≠ ∑ k, lam k • n k := by
  constructor
  · rintro ⟨p, hp⟩ lam hlam hs he
    have h1 : ∑ k, lam k * (inner ℝ p (y k) - inner ℝ p (n k)) = 0 := by
      have := congrArg (inner ℝ p) he
      simp only [inner_sum, inner_smul_right] at this
      simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hlam k) (sub_pos.2 (hp k)).le).1 h1
    have h3 : ∀ k, lam k = 0 := fun k =>
      (mul_eq_zero.1 (h2 k (Finset.mem_univ k))).resolve_right (sub_pos.2 (hp k)).ne'
    simp [h3] at hs
  · intro h
    have key := motzkin_functional (K := ℝ) (V := E) (fun k => innerFunctional (y k - n k))
      (fun l : Empty => l.elim) (fun l : Empty => l.elim)
    simp only [innerFunctional_apply, IsEmpty.forall_iff, and_true, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, true_and, inner_combination_eq_zero] at key
    obtain ⟨p, hp⟩ := key.2 (by
      rintro ⟨η, -, -, hη, ⟨k₀, hk₀⟩, h0⟩
      have hpos : 0 < ∑ k, η k := Finset.sum_pos' (fun k _ => hη k) ⟨k₀, Finset.mem_univ _, hk₀⟩
      refine h (fun k => (∑ k, η k)⁻¹ * η k) (fun k => mul_nonneg (inv_pos.2 hpos).le (hη k))
        (by rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']) ?_
      simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h0
      simp only [mul_smul, ← Finset.smul_sum, h0])
    refine ⟨p, fun k => ?_⟩
    have := hp k
    rw [real_inner_comm, inner_sub_right] at this
    linarith

/-- **Remark 11.12** (Chambers-Echenique, p. 172). The voting record is strongly rationalized by a
linear preference iff `∑ λ_k y_k ≠ ∑ λ_k n_k` for all weights `λ ≥ 0` with sum `1`. -/
theorem remark_11_12 {d K : ℕ} (y n : Fin K → PolicySpace d) :
    (∃ p, LinearRationalizesRecord p (Set.range fun k => (y k, n k))) ↔
      ∀ lam : Fin K → ℝ, (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
        ∑ k, lam k • y k ≠ ∑ k, lam k • n k := by
  rw [← linear_record_iff]
  simp only [LinearRationalizesRecord, Set.forall_mem_range]

/-- **Remark 11.12**: a linear preference is like a Euclidean preference with an ideal point at
infinity. If `⟪p, ·⟫` strongly rationalizes a finite record, so do the Euclidean preferences with
ideal points `t p` for all large `t`. -/
theorem remark_11_12_ideal_point_at_infinity {V : Set (E × E)} (hV : V.Finite) {p : E}
    (hp : LinearRationalizesRecord p V) :
    ∀ᶠ t : ℝ in Filter.atTop, EuclideanRationalizesRecord (t • p) V := by
  refine (Filter.eventually_all_finite hV).2 fun v hv => ?_
  have h : 0 < inner ℝ (v.1 - v.2) p := by
    rw [inner_sub_left, real_inner_comm, real_inner_comm p v.2]
    exact sub_pos.2 (hp v hv)
  filter_upwards [Filter.eventually_gt_atTop
    ((inner ℝ v.1 v.1 - inner ℝ v.2 v.2) / 2 / inner ℝ (v.1 - v.2) p)] with t ht
  rw [(claim_11_2_election_halfspace _ _ _).1, inner_smul_right]
  exact (div_lt_iff₀ h).1 ht

/-- **Remark 11.12**: Euclidean rationalizability is weaker than linear rationalizability. -/
theorem remark_11_12_weaker {V : Set (E × E)} (hV : V.Finite)
    (h : ∃ p, LinearRationalizesRecord p V) : ∃ b, EuclideanRationalizesRecord b V :=
  let ⟨_, hp⟩ := h
  let ⟨t, ht⟩ := (remark_11_12_ideal_point_at_infinity hV hp).exists
  ⟨t • _, ht⟩

/-- **Remark 11.12**: it is strictly weaker. In every dimension `d ≥ 1` some voting record is
strongly rationalized by a Euclidean but by no linear preference: the ideal point `0` beats a point
and its negative. -/
theorem remark_11_12_strictly_weaker {d : ℕ} (hd : 1 ≤ d) :
    ∃ V : Set (PolicySpace d × PolicySpace d), IsVotingRecord V ∧
      (∃ b, EuclideanRationalizesRecord b V) ∧ ¬ ∃ p, LinearRationalizesRecord p V := by
  let e : PolicySpace d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  refine ⟨{(0, e), (0, -e)}, ⟨Set.toFinite _, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · rintro v (rfl | rfl)
    · exact he0.symm
    · exact fun h => he0 (neg_eq_zero.1 h.symm)
  · rintro v (rfl | rfl) <;> simp [he]
  · rintro ⟨p, hp⟩
    have h1 := hp (0, e) (by simp)
    have h2 := hp (0, -e) (by simp)
    simp only [inner_zero_right, inner_neg_right] at h1 h2
    linarith

/-- **Remark 11.12**, last sentence: with indifference in the data the comparison breaks down. In
the plane, "`(0,1)` is better than `(0,0)`, and `(0,0)`, `(1,0)`, `(2,0)` are indifferent" is
generated by a linear preference and by no Euclidean preference. -/
theorem remark_11_12_indifference : ∃ a b c e : PolicySpace 2,
    (∃ p : PolicySpace 2, inner ℝ p a < inner ℝ p e ∧ inner ℝ p a = inner ℝ p b ∧
      inner ℝ p b = inner ℝ p c) ∧
      ¬ ∃ y : PolicySpace 2, ‖e - y‖ < ‖a - y‖ ∧ ‖a - y‖ = ‖b - y‖ ∧ ‖b - y‖ = ‖c - y‖ := by
  refine ⟨!₂[0, 0], !₂[1, 0], !₂[2, 0], !₂[0, 1], ⟨!₂[0, 1], ?_⟩, ?_⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_two]
  · rintro ⟨y, -, h1, h2⟩
    rw [(claim_11_2_election_halfspace _ _ _).2.2] at h1 h2
    simp only [PiLp.inner_apply, Fin.sum_univ_two] at h1 h2
    simp at h1 h2
    linarith

end CE.SocialChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Elections and the content of the Euclidean model: Theorem 11.13

Chambers and Echenique, *Revealed Preference Theory*, §11.2.2, pp. 172-173 (Degan and Merlo): an
election is a pair of different positions in `ℝᵈ`, and a voting record is consistent with a sequence
of elections when it contains exactly one vote for each of them. If `k ≤ d`, an open and dense set
of sequences of `k` elections cannot refute the Euclidean model (`theorem_11_13_generic`); if
`d < k`, every sequence of `k` *different* elections admits a consistent record that does
(`theorem_11_13_refutation`). Both halves follow from an exact criterion: for different elections
`{xᵢ, zᵢ}`, all consistent records are Euclidean rationalizable iff the vectors `xᵢ - zᵢ` are
linearly independent (`theorem_11_13_criterion`).

**Corrections.** "Either `(x, z) ∈ V` or `(z, x) ∈ V`" has to be exclusive: a record with both votes
is never rationalizable, and the first half would fail for every `k ≥ 1`
(`theorem_11_13_inclusive_false`). With the exclusive reading the second half needs the elections to
be different (`theorem_11_13_printed_false`: `d = 1` and the same election twice). "An open and
dense set" cannot be replaced by all sequences of different elections
(`claim_11_2_generic_needed`).

Elections are unordered pairs in the book and are given here by ordered pairs `(xᵢ, zᵢ)`. The open
dense set of the first half does not depend on the order in the pairs.
-/

namespace CE.SocialChoice

open Topology

/-- Sequences of `k` elections in `ℝᵈ`, p. 172: pairs of different positions. The topology is the
one of `(ℝᵈ × ℝᵈ)ᵏ`. -/
abbrev ElectionSequence (d k : ℕ) : Type :=
  {e : Fin k → PolicySpace d × PolicySpace d // ∀ i, (e i).1 ≠ (e i).2}

/-- The election as an unordered pair. -/
def electionSet {A : Type*} (e : A × A) : Set A := {e.1, e.2}

/-- `V` is consistent with the elections `e i`, p. 172: every vote belongs to an election, and in
every election exactly one of the two votes was cast. -/
structure ConsistentRecord {A ι : Type*} (e : ι → A × A) (V : Set (A × A)) : Prop where
  covered : ∀ v ∈ V, ∃ i, electionSet v = electionSet (e i)
  voted : ∀ i, (e i ∈ V ∧ (e i).swap ∉ V) ∨ (e i ∉ V ∧ (e i).swap ∈ V)

/-- The two orders of a pair give the same election. -/
theorem electionSet_swap {A : Type*} (e : A × A) : electionSet e.swap = electionSet e :=
  Set.pair_comm _ _

/-- Two pairs give the same election iff they are equal up to order. -/
theorem electionSet_eq_iff {A : Type*} {v e : A × A} :
    electionSet v = electionSet e ↔ v = e ∨ v = e.swap := by
  constructor
  · intro h
    rcases Set.pair_eq_pair_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (rfl | rfl)
    · rfl
    · exact electionSet_swap e

/-- For different elections `e i`, any choice of one vote in each of them is a consistent record. -/
theorem consistentRecord_range {A ι : Type*} {e w : ι → A × A} (hne : ∀ i, (e i).1 ≠ (e i).2)
    (hinj : Function.Injective fun i => electionSet (e i))
    (hw : ∀ i, w i = e i ∨ w i = (e i).swap) :
    ConsistentRecord e (Set.range w) := by
  have hs : ∀ i, electionSet (w i) = electionSet (e i) := fun i => electionSet_eq_iff.2 (hw i)
  have hmem : ∀ i v, electionSet v = electionSet (e i) → v ∈ Set.range w → v = w i := by
    rintro i _ hv ⟨j, rfl⟩
    rw [hinj ((hs j).symm.trans hv)]
  have hsw : ∀ i, (e i).swap ≠ e i := fun i h => hne i (congrArg Prod.snd h)
  refine ⟨?_, fun i => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, hs i⟩
  · rcases hw i with h | h
    · refine Or.inl ⟨⟨i, h⟩, fun hm => hsw i ?_⟩
      exact (hmem i _ (electionSet_swap _) hm).trans h
    · refine Or.inr ⟨fun hm => hsw i ?_, ⟨i, h⟩⟩
      exact ((hmem i _ rfl hm).trans h).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If the vectors `λᵢ` are linearly independent, `y ↦ (λᵢ · y)ᵢ` maps onto `ℝᵏ`, p. 173. -/
theorem claim_11_2_range_full {κ : Type*} [Finite κ] {w : κ → E} (hw : LinearIndependent ℝ w)
    (c : κ → ℝ) : ∃ y, ∀ i, inner ℝ (w i) y = c i := by
  have := Fintype.ofFinite κ
  have key := CE.Foundations.motzkin_functional_affine (K := ℝ) (V := E)
    (fun l : Empty => l.elim) (fun l : Empty => l.elim) (fun i => innerFunctional (w i))
    (fun l => l.elim) (fun l => l.elim) c
  simp only [innerFunctional_apply, IsEmpty.forall_iff, Finset.univ_eq_empty,
    Finset.sum_empty, zero_add, true_and, inner_combination_eq_zero] at key
  refine key.2 ?_
  rintro ⟨_, _, ν, h0, hs⟩
  have hz := Fintype.linearIndependent_iff.1 hw ν h0
  rcases hs with hs | ⟨⟨l, -⟩, -⟩
  · simp [hz] at hs
  · exact l.elim

/-- If the vectors `xᵢ - zᵢ` are linearly independent, every consistent record is rationalized by a
Euclidean preference. -/
theorem rationalizable_of_linearIndependent {κ : Type*} [Finite κ] {e : κ → E × E}
    (hl : LinearIndependent ℝ fun i => (e i).1 - (e i).2) {V : Set (E × E)}
    (hV : ConsistentRecord e V) : ∃ b, EuclideanRationalizesRecord b V := by
  classical
  let c : κ → ℝ := fun i => (inner ℝ (e i).1 (e i).1 - inner ℝ (e i).2 (e i).2) / 2
  obtain ⟨b, hb⟩ := claim_11_2_range_full hl fun i => if e i ∈ V then c i + 1 else c i - 1
  refine ⟨b, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ := hV.covered v hv
  have hbi := hb i
  rcases electionSet_eq_iff.1 hi with rfl | rfl
  · simp only [hv, ↓reduceIte] at hbi
    rw [(claim_11_2_election_halfspace _ _ _).1, hbi]
    exact lt_add_one (c i)
  · have hn : e i ∉ V := by
      rcases hV.voted i with h | h
      · exact (h.2 hv).elim
      · exact h.1
    simp only [hn, ↓reduceIte] at hbi
    refine (claim_11_2_election_halfspace (e i).1 (e i).2 b).2.1.2 ?_
    rw [hbi]
    exact sub_one_lt (c i)

/-- If the vectors `xᵢ - zᵢ` of different elections are linearly dependent, some consistent record
is not Euclidean rationalizable. -/
theorem refutation_of_not_linearIndependent {κ : Type*} [Finite κ] {e : κ → E × E}
    (hne : ∀ i, (e i).1 ≠ (e i).2) (hinj : Function.Injective fun i => electionSet (e i))
    (hl : ¬ LinearIndependent ℝ fun i => (e i).1 - (e i).2) :
    ∃ V, ConsistentRecord e V ∧ ¬ ∃ b, EuclideanRationalizesRecord b V := by
  classical
  have := Fintype.ofFinite κ
  let c : κ → ℝ := fun i => (inner ℝ (e i).1 (e i).1 - inner ℝ (e i).2 (e i).2) / 2
  obtain ⟨α, h0, ⟨j, hj⟩, hc⟩ : ∃ α : κ → ℝ, ∑ i, α i • ((e i).1 - (e i).2) = 0 ∧
      (∃ j, α j ≠ 0) ∧ 0 ≤ ∑ i, α i * c i := by
    obtain ⟨g, hg, hj⟩ := Fintype.not_linearIndependent_iff.1 hl
    rcases le_total 0 (∑ i, g i * c i) with h | h
    · exact ⟨g, hg, hj, h⟩
    · refine ⟨fun i => -g i, ?_, by simpa using hj, ?_⟩
      · simp only [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
      · simpa only [neg_mul, Finset.sum_neg_distrib, Left.nonneg_neg_iff] using h
  let w : κ → E × E := fun i => if 0 ≤ α i then e i else (e i).swap
  refine ⟨Set.range w, consistentRecord_range hne hinj fun i => ?_, ?_⟩
  · by_cases h : 0 ≤ α i
    · exact Or.inl (by simp only [w, h, ↓reduceIte])
    · exact Or.inr (by simp only [w, h, ↓reduceIte])
  rintro ⟨b, hb⟩
  have hterm : ∀ i, 0 ≤ α i * (inner ℝ ((e i).1 - (e i).2) b - c i) ∧
      (α i ≠ 0 → 0 < α i * (inner ℝ ((e i).1 - (e i).2) b - c i)) := by
    intro i
    have hbi := hb (w i) ⟨i, rfl⟩
    by_cases h : 0 ≤ α i
    · simp only [w, h, ↓reduceIte] at hbi
      have h1 : 0 < inner ℝ ((e i).1 - (e i).2) b - c i :=
        sub_pos.2 ((claim_11_2_election_halfspace _ _ _).1.1 hbi)
      exact ⟨mul_nonneg h h1.le, fun h2 => mul_pos (lt_of_le_of_ne h h2.symm) h1⟩
    · simp only [w, h, ↓reduceIte, Prod.fst_swap, Prod.snd_swap] at hbi
      have h1 : inner ℝ ((e i).1 - (e i).2) b - c i < 0 :=
        sub_neg.2 ((claim_11_2_election_halfspace _ _ _).2.1.1 hbi)
      have h2 := mul_pos_of_neg_of_neg (not_le.1 h) h1
      exact ⟨h2.le, fun _ => h2⟩
  have hpos := Finset.sum_pos' (fun i (_ : i ∈ Finset.univ) => (hterm i).1)
    ⟨j, Finset.mem_univ j, (hterm j).2 hj⟩
  simp only [mul_sub, Finset.sum_sub_distrib, (inner_combination_eq_zero α _).2 h0 b] at hpos
  linarith

/-- **The criterion behind Theorem 11.13.** For finitely many different elections `{xᵢ, zᵢ}`, in any
real inner product space, every consistent voting record is Euclidean rationalizable iff the vectors
`xᵢ - zᵢ` are linearly independent. -/
theorem theorem_11_13_criterion {κ : Type*} [Finite κ] {e : κ → E × E}
    (hne : ∀ i, (e i).1 ≠ (e i).2) (hinj : Function.Injective fun i => electionSet (e i)) :
    (∀ V, ConsistentRecord e V → ∃ b, EuclideanRationalizesRecord b V) ↔
      LinearIndependent ℝ fun i => (e i).1 - (e i).2 := by
  refine ⟨fun h => ?_, fun hl V hV => rationalizable_of_linearIndependent hl hV⟩
  by_contra hl
  obtain ⟨V, hV, hn⟩ := refutation_of_not_linearIndependent hne hinj hl
  exact hn (h V hV)

/-- Records consistent with elections between different positions are voting records. -/
theorem ConsistentRecord.isVotingRecord {A κ : Type*} [Finite κ] {e : κ → A × A}
    (hne : ∀ i, (e i).1 ≠ (e i).2) {V : Set (A × A)} (hV : ConsistentRecord e V) :
    IsVotingRecord V := by
  refine ⟨((Set.finite_range e).union (Set.finite_range fun i => (e i).swap)).subset fun v hv => ?_,
    fun v hv => ?_⟩ <;> obtain ⟨i, hi⟩ := hV.covered v hv <;>
    rcases electionSet_eq_iff.1 hi with rfl | rfl
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact hne i
  · exact (hne i).symm

/-! ### Genericity -/

/-- For `k ≤ d` vectors, a perturbation along the first `k` unit vectors makes them linearly
independent, except for finitely many sizes of the perturbation. -/
theorem finite_dependent_perturbations {d k : ℕ} (h : k ≤ d) (w : Fin k → PolicySpace d) :
    {t : ℝ | ¬ LinearIndependent ℝ fun i =>
      w i + t • (EuclideanSpace.single (Fin.castLE h i) 1 : PolicySpace d)}.Finite := by
  let f : Module.End ℝ (Fin k → ℝ) :=
    { toFun := fun g j => ∑ i, g i * w i (Fin.castLE h j)
      map_add' := fun a b => by
        funext j
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a => by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  refine (f.finite_hasEigenvalue.preimage neg_injective.injOn).subset fun t ht => ?_
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.1 ht
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := g)
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_,
      fun h0 => hj (congrFun h0 j)⟩)
  funext l
  have h1 := congrArg (fun v : PolicySpace d => v (Fin.castLE h l)) hg
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.add_apply,
    PiLp.single_apply, PiLp.zero_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Fin.castLE_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at h1
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  linarith

/-- The sequences of `k ≤ d` elections with linearly independent `xᵢ - zᵢ` form an open and dense
set. -/
theorem generic_elections {d k : ℕ} (h : k ≤ d) :
    IsOpen {e : ElectionSequence d k | LinearIndependent ℝ fun i => (e.1 i).1 - (e.1 i).2} ∧
      Dense {e : ElectionSequence d k |
        LinearIndependent ℝ fun i => (e.1 i).1 - (e.1 i).2} := by
  have hcont : Continuous fun (e : Fin k → PolicySpace d × PolicySpace d) i =>
      (e i).1 - (e i).2 := by fun_prop
  have hopen : IsOpen {e : Fin k → PolicySpace d × PolicySpace d | ∀ i, (e i).1 ≠ (e i).2} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hdense : Dense {e : Fin k → PolicySpace d × PolicySpace d |
      LinearIndependent ℝ fun i => (e i).1 - (e i).2} := by
    intro e
    let u : Fin k → PolicySpace d := fun i => EuclideanSpace.single (Fin.castLE h i) 1
    let γ : ℝ → Fin k → PolicySpace d × PolicySpace d := fun t i => ((e i).1 + t • u i, (e i).2)
    have hγ : Continuous γ := by fun_prop
    have hF := finite_dependent_perturbations h fun i => (e i).1 - (e i).2
    have h0 : γ 0 = e := by
      funext i
      simp [γ]
    rw [← h0]
    refine map_mem_closure hγ (hF.countable.dense_compl ℝ 0) fun t ht => ?_
    have h1 := not_not.1 ht
    have h2 : (fun i => (γ t i).1 - (γ t i).2) = fun i => (e i).1 - (e i).2 + t • u i := by
      funext i
      simp only [γ]
      abel
    change LinearIndependent ℝ fun i => (γ t i).1 - (γ t i).2
    rw [h2]
    exact h1
  exact ⟨isOpen_setOfPred_linearIndependent.preimage (hcont.comp continuous_subtype_val),
    hdense.preimage hopen.isOpenMap_subtype_val⟩

/-! ### Theorem 11.13 -/

/-- **Theorem 11.13**, first half (Chambers-Echenique, p. 172; Degan and Merlo). If `k ≤ d`, there
is an open and dense set `O` of sequences of `k` elections in `ℝᵈ` such that every voting record
consistent with a sequence in `O` is rationalized by a Euclidean preference. Whether a sequence
belongs to `O` depends only on the elections as unordered pairs. -/
theorem theorem_11_13_generic {d k : ℕ} (h : k ≤ d) :
    ∃ O : Set (ElectionSequence d k), IsOpen O ∧ Dense O ∧
      (∀ e e' : ElectionSequence d k, (∀ i, electionSet (e.1 i) = electionSet (e'.1 i)) →
        (e ∈ O ↔ e' ∈ O)) ∧
      ∀ e ∈ O, ∀ V, ConsistentRecord e.1 V → ∃ b, EuclideanRationalizesRecord b V := by
  refine ⟨_, (generic_elections h).1, (generic_elections h).2, ?_,
    fun e he V hV => rationalizable_of_linearIndependent he hV⟩
  have key : ∀ e e' : ElectionSequence d k, (∀ i, electionSet (e.1 i) = electionSet (e'.1 i)) →
      LinearIndependent ℝ (fun i => (e.1 i).1 - (e.1 i).2) →
        LinearIndependent ℝ fun i => (e'.1 i).1 - (e'.1 i).2 := by
    intro e e' hee hl
    rw [Fintype.linearIndependent_iff] at hl ⊢
    intro g hg i
    have hs : ∀ i, ∃ s : ℝ, s ≠ 0 ∧ (e'.1 i).1 - (e'.1 i).2 = s • ((e.1 i).1 - (e.1 i).2) := by
      intro i
      rcases electionSet_eq_iff.1 (hee i) with h | h
      · exact ⟨1, one_ne_zero, by rw [h, one_smul]⟩
      · exact ⟨-1, neg_ne_zero.2 one_ne_zero, by simp [h]⟩
    choose s hs0 hs using hs
    have := hl (fun i => g i * s i) (by simpa only [mul_smul, ← hs] using hg) i
    exact (mul_eq_zero.1 this).resolve_right (hs0 i)
  exact fun e e' hee => ⟨key e e' hee, key e' e fun i => (hee i).symm⟩

/-- **Theorem 11.13**, second half, corrected (Chambers-Echenique, pp. 172-173). If `d < k`, then
for every sequence of `k` different elections in `ℝᵈ` some consistent voting record is not
rationalizable by Euclidean preferences. -/
theorem theorem_11_13_refutation {d k : ℕ} (h : d < k) (e : ElectionSequence d k)
    (hinj : Function.Injective fun i => electionSet (e.1 i)) :
    ∃ V, ConsistentRecord e.1 V ∧ ¬ ∃ b, EuclideanRationalizesRecord b V := by
  refine refutation_of_not_linearIndependent e.2 hinj fun hl => ?_
  have := hl.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at this
  exact absurd this (not_le.2 h)

/-- The second half of Theorem 11.13 is false as printed, for all election sequences: on the line,
when the same election is held twice, both consistent records are Euclidean rationalizable. -/
theorem theorem_11_13_printed_false : ∃ e : ElectionSequence 1 2,
    ∀ V, ConsistentRecord e.1 V → ∃ b, EuclideanRationalizesRecord b V := by
  let u : PolicySpace 1 := EuclideanSpace.single 0 1
  have hu : u ≠ 0 := fun h => by
    have : ‖u‖ = 1 := by simp [u]
    simp [h] at this
  refine ⟨⟨fun _ => (u, 0), fun _ => hu⟩, fun V hV => ?_⟩
  refine rationalizable_of_linearIndependent (κ := Fin 1) (e := fun _ => (u, 0)) ?_
    ⟨fun v hv => ?_, fun _ => hV.voted 0⟩
  · exact linearIndependent_unique_iff.2 (by simpa using hu)
  · obtain ⟨_, hi⟩ := hV.covered v hv
    exact ⟨0, hi⟩

/-- If "either ... or" in the definition of consistency is read inclusively, the first half of
Theorem 11.13 fails for every `k ≥ 1`: every sequence of elections has a record, with both votes in
every election, that no utility function rationalizes. -/
theorem theorem_11_13_inclusive_false {d k : ℕ} (hk : 1 ≤ k) (e : ElectionSequence d k) :
    ∃ V : Set (PolicySpace d × PolicySpace d), IsVotingRecord V ∧
      (∀ v ∈ V, ∃ i, electionSet v = electionSet (e.1 i)) ∧
      (∀ i, e.1 i ∈ V ∨ (e.1 i).swap ∈ V) ∧ ¬ StronglyPairRationalizable V ∧
      ¬ ∃ b, EuclideanRationalizesRecord b V := by
  refine ⟨Set.range e.1 ∪ Set.range fun i => (e.1 i).swap,
    ⟨(Set.finite_range _).union (Set.finite_range _), ?_⟩, ?_, fun i => Or.inl (Or.inl ⟨i, rfl⟩),
    ?_, ?_⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact e.2 i
    · exact (e.2 i).symm
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨i, electionSet_swap _⟩
  · rintro ⟨u, hu⟩
    exact lt_asymm (hu (e.1 ⟨0, hk⟩) (Or.inl ⟨_, rfl⟩))
      (hu (e.1 ⟨0, hk⟩).swap (Or.inr ⟨_, rfl⟩))
  · rintro ⟨b, hb⟩
    have h1 := hb (e.1 ⟨0, hk⟩) (Or.inl ⟨_, rfl⟩)
    have h2 := hb (e.1 ⟨0, hk⟩).swap (Or.inr ⟨_, rfl⟩)
    exact lt_asymm h1 h2

/-- The restriction to an open and dense set in the first half of Theorem 11.13 is needed: in every
dimension there are two different elections, between points on one line, with a consistent record
that is not Euclidean rationalizable. -/
theorem claim_11_2_generic_needed {d : ℕ} (hd : 2 ≤ d) : ∃ e : ElectionSequence d 2,
    Function.Injective (fun i => electionSet (e.1 i)) ∧
      ∃ V, ConsistentRecord e.1 V ∧ ¬ ∃ b, EuclideanRationalizesRecord b V := by
  let u : PolicySpace d := EuclideanSpace.single ⟨0, by lia⟩ 1
  have hu : u ≠ 0 := fun h => by
    have : ‖u‖ = 1 := by simp [u]
    simp [h] at this
  have h2 : (2 : ℝ) • u ≠ 0 := smul_ne_zero two_ne_zero hu
  have hne : ∀ i, ((![(u, 0), ((2 : ℝ) • u, 0)] : Fin 2 → PolicySpace d × PolicySpace d) i).1 ≠
      ((![(u, 0), ((2 : ℝ) • u, 0)] : Fin 2 → PolicySpace d × PolicySpace d) i).2 := by
    intro i
    fin_cases i
    · exact hu
    · exact h2
  have h12 : (u, (0 : PolicySpace d)) ≠ ((2 : ℝ) • u, 0) := fun h => by
    have h3 : u = (2 : ℝ) • u := congrArg Prod.fst h
    have h4 : (1 : ℝ) • u = (2 : ℝ) • u := by rwa [one_smul]
    exact absurd (smul_left_injective ℝ hu h4) (by norm_num)
  have hs : electionSet (u, (0 : PolicySpace d)) ≠ electionSet ((2 : ℝ) • u, 0) := fun h => by
    rcases electionSet_eq_iff.1 h with h | h
    · exact h12 h
    · exact hu (congrArg Prod.fst h)
  have hinj : Function.Injective fun i =>
      electionSet ((![(u, 0), ((2 : ℝ) • u, 0)] : Fin 2 → PolicySpace d × PolicySpace d) i) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hs hij).elim
    · exact (hs hij.symm).elim
    · rfl
  refine ⟨⟨_, hne⟩, hinj, refutation_of_not_linearIndependent hne hinj fun hl => ?_⟩
  have := Fintype.linearIndependent_iff.1 hl ![2, -1] (by simp [Fin.sum_univ_two]) 1
  norm_num at this

/-- Concrete elections in general position: in `ℝᵈ` the elections between the unit vectors and the
origin are different, and every consistent record is Euclidean rationalizable. -/
theorem theorem_11_13_instance (d : ℕ) : ∃ e : ElectionSequence d d,
    Function.Injective (fun i => electionSet (e.1 i)) ∧ (∃ V, ConsistentRecord e.1 V) ∧
      ∀ V, ConsistentRecord e.1 V → ∃ b, EuclideanRationalizesRecord b V := by
  let u : Fin d → PolicySpace d := fun i => EuclideanSpace.single i 1
  have hl : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun v : PolicySpace d => v i) hg
    simpa [u, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply] using this
  have hne : ∀ i, u i ≠ 0 := hl.ne_zero
  have hinj : Function.Injective fun i => electionSet (u i, (0 : PolicySpace d)) := by
    intro i j hij
    rcases electionSet_eq_iff.1 hij with h | h
    · exact hl.injective (congrArg Prod.fst h)
    · exact (hne i (congrArg Prod.fst h)).elim
  refine ⟨⟨fun i => (u i, 0), hne⟩, hinj, ⟨_, consistentRecord_range hne hinj fun i => Or.inl rfl⟩,
    fun V hV => rationalizable_of_linearIndependent (by simpa using hl) hV⟩

end CE.SocialChoice

set_option linter.style.longLine false
#print axioms CE.SocialChoice.IsProfile
#print axioms CE.SocialChoice.supportCount
#print axioms CE.SocialChoice.MajorityRule
#print axioms CE.SocialChoice.UnanimityRule
#print axioms CE.SocialChoice.NMajorityRationalizable
#print axioms CE.SocialChoice.NUnanimityRationalizable
#print axioms CE.SocialChoice.MajorityRationalizable
#print axioms CE.SocialChoice.UnanimityRationalizable
#print axioms CE.SocialChoice.majorityRule_iff
#print axioms CE.SocialChoice.supportCount_self
#print axioms CE.SocialChoice.supportCount_add
#print axioms CE.SocialChoice.claim_11_1_majority_complete
#print axioms CE.SocialChoice.claim_11_1_unanimity_complete
#print axioms CE.SocialChoice.claim_11_1_unanimity_needs_agent
#print axioms CE.SocialChoice.claim_11_1_majority_strict
#print axioms CE.SocialChoice.claim_11_1_unanimity_strict
#print axioms CE.SocialChoice.majority_indiff_even
#print axioms CE.SocialChoice.majorityRule_iff_majorityVoting
#print axioms CE.SocialChoice.supportCount_equiv
#print axioms CE.SocialChoice.nMajorityRationalizable_of_fintype
#print axioms CE.SocialChoice.majorityRationalizable_of_fintype
#print axioms CE.SocialChoice.nUnanimityRationalizable_of_fintype
#print axioms CE.SocialChoice.isStrictPreference_of_score
#print axioms CE.SocialChoice.exists_opposed_orders
#print axioms CE.SocialChoice.claim_11_1_opposed
#print axioms CE.SocialChoice.mcgarveyTop
#print axioms CE.SocialChoice.mcgarveyBottom
#print axioms CE.SocialChoice.mcgarveyTop_injective
#print axioms CE.SocialChoice.mcgarveyBottom_injective
#print axioms CE.SocialChoice.mcgarvey_pair_count
#print axioms CE.SocialChoice.mcgarvey_theorem_size
#print axioms CE.SocialChoice.mcgarvey_theorem
#print axioms CE.SocialChoice.mcgarvey_theorem_rationalizable
#print axioms CE.SocialChoice.claim_11_1_incomplete
#print axioms CE.SocialChoice.NMajorityRationalizable.comap
#print axioms CE.SocialChoice.exists_complete_extension
#print axioms CE.SocialChoice.membershipRel
#print axioms CE.SocialChoice.membershipRel_complete
#print axioms CE.SocialChoice.upperSet_eq_of_card
#print axioms CE.SocialChoice.membershipRel_bound
#print axioms CE.SocialChoice.membershipRel_not_majorityRationalizable
#print axioms CE.SocialChoice.mcgarvey_infinite_false
#print axioms CE.SocialChoice.mcgarvey_iff_finite
#print axioms CE.SocialChoice.claim_11_1_condorcet
#print axioms CE.SocialChoice.NUnanimityRationalizable.quasitransitive
#print axioms CE.SocialChoice.claim_11_2_closure
#print axioms CE.SocialChoice.exists_linear_extension
#print axioms CE.SocialChoice.nUnanimityRationalizable_of_pairs
#print axioms CE.SocialChoice.theorem_11_2_size
#print axioms CE.SocialChoice.theorem_11_2_size_distinct
#print axioms CE.SocialChoice.claim_11_2_size_distinct_false
#print axioms CE.SocialChoice.theorem_11_2
#print axioms CE.SocialChoice.nUnanimityRationalizable_one_iff
#print axioms CE.SocialChoice.NUnanimityRationalizable.mono
#print axioms CE.SocialChoice.crownRel
#print axioms CE.SocialChoice.crownRel_complete
#print axioms CE.SocialChoice.crownRel_strict
#print axioms CE.SocialChoice.crownRel_quasitransitive
#print axioms CE.SocialChoice.crownRel_injection
#print axioms CE.SocialChoice.crownRel_card_le
#print axioms CE.SocialChoice.theorem_11_2_infinite_false
#print axioms CE.SocialChoice.theorem_11_2_iff_finite
#print axioms CE.SocialChoice.theorem_11_3_order
#print axioms CE.SocialChoice.theorem_11_3
#print axioms CE.SocialChoice.claim_11_3_disagree
#print axioms CE.SocialChoice.crownRel_two_instance
#print axioms CE.SocialChoice.claim_11_3_restriction
#print axioms CE.SocialChoice.IsTransitiveOrientation
#print axioms CE.SocialChoice.IsTransitiveOrientation.mk
#print axioms CE.SocialChoice.IsTransitiveOrientation.adj_iff
#print axioms CE.SocialChoice.IsTransitiveOrientation.asymm
#print axioms CE.SocialChoice.IsTransitiveOrientation.trans
#print axioms CE.SocialChoice.IsClosedWalk
#print axioms CE.SocialChoice.HasTriangularChord
#print axioms CE.SocialChoice.EdgeSimple
#print axioms CE.SocialChoice.orientation_no_odd_alternation
#print axioms CE.SocialChoice.IsTransitiveOrientation.hasTriangularChord
#print axioms CE.SocialChoice.Forces
#print axioms CE.SocialChoice.SameClass
#print axioms CE.SocialChoice.Forces.symm
#print axioms CE.SocialChoice.Forces.swap
#print axioms CE.SocialChoice.SameClass.symm
#print axioms CE.SocialChoice.SameClass.swap
#print axioms CE.SocialChoice.SameClass.trans
#print axioms CE.SocialChoice.SameClass.adj
#print axioms CE.SocialChoice.closedWalk_of_seq
#print axioms CE.SocialChoice.WalkStep
#print axioms CE.SocialChoice.Forces.walkStep
#print axioms CE.SocialChoice.SameClass.exists_seq
#print axioms CE.SocialChoice.exists_oddCycle_of_sameClass_swap
#print axioms CE.SocialChoice.triangle_lemma
#print axioms CE.SocialChoice.Chosen
#print axioms CE.SocialChoice.Chosen.of_sameClass
#print axioms CE.SocialChoice.chosen_or_swap
#print axioms CE.SocialChoice.Chosen.not_swap
#print axioms CE.SocialChoice.no_cyclic_triangle_min
#print axioms CE.SocialChoice.exists_orientation_of_forcing
#print axioms CE.SocialChoice.orientation_iff_oddCycles
#print axioms CE.SocialChoice.exists_edgeSimple_of_oddCycle
#print axioms CE.SocialChoice.orientation_iff_oddCycles_simple
#print axioms CE.SocialChoice.edgeSimple_card_le
#print axioms CE.SocialChoice.orientation_triangle_instance
#print axioms CE.SocialChoice.orientation_pentagon_instance
#print axioms CE.SocialChoice.IsOddIndiffCycle
#print axioms CE.SocialChoice.IsTriangulated
#print axioms CE.SocialChoice.IsProperlyTriangulated
#print axioms CE.SocialChoice.indiffGraph
#print axioms CE.SocialChoice.indiffGraph_adj
#print axioms CE.SocialChoice.partialOrder_iff_orientation
#print axioms CE.SocialChoice.theorem_11_4
#print axioms CE.SocialChoice.theorem_11_4_simple
#print axioms CE.SocialChoice.theorem_11_4_necessity
#print axioms CE.SocialChoice.crownRel_isTriangulated
#print axioms CE.SocialChoice.theorem_11_4_printed_false
#print axioms CE.SocialChoice.crownRel_cycle_instance
#print axioms CE.SocialChoice.theorem_11_4_needs_distinct
#print axioms CE.SocialChoice.UtilitarianRationalizableIn
#print axioms CE.SocialChoice.UtilitarianRationalizable
#print axioms CE.SocialChoice.FishburnCondition
#print axioms CE.SocialChoice.utilitarianRationalizable_iff_real
#print axioms CE.SocialChoice.claim_11_5_complete
#print axioms CE.SocialChoice.claim_11_5_system
#print axioms CE.SocialChoice.utilitarian_necessity
#print axioms CE.SocialChoice.exists_matching
#print axioms CE.SocialChoice.FishburnCondition.multiset
#print axioms CE.SocialChoice.utilitarianRow
#print axioms CE.SocialChoice.utilitarianStrict
#print axioms CE.SocialChoice.utilitarian_sufficiency
#print axioms CE.SocialChoice.theorem_11_5_field
#print axioms CE.SocialChoice.theorem_11_5
#print axioms CE.SocialChoice.claim_11_5_rational
#print axioms CE.SocialChoice.theorem_11_5_all_sequences
#print axioms CE.SocialChoice.utilitarian_pareto
#print axioms CE.SocialChoice.utilitarian_instance
#print axioms CE.SocialChoice.theorem_11_5_needs_transitive
#print axioms CE.SocialChoice.PolicySpace
#print axioms CE.SocialChoice.EuclideanRationalizable
#print axioms CE.SocialChoice.euclidPref_iff_sq
#print axioms CE.SocialChoice.euclidPref_iff_of_sq
#print axioms CE.SocialChoice.EuclideanRationalizable.isPreference
#print axioms CE.SocialChoice.EuclideanRationalizable.comp
#print axioms CE.SocialChoice.euclidean_dist_sq
#print axioms CE.SocialChoice.euclidean_common_placement
#print axioms CE.SocialChoice.rationalizable_of_card_alternatives
#print axioms CE.SocialChoice.claim_11_2_simplex
#print axioms CE.SocialChoice.claim_11_2_simplex_ideal_point
#print axioms CE.SocialChoice.claim_11_2_simplex_ideal_point_reversed
#print axioms CE.SocialChoice.claim_11_2_simplex_ideal_point_printed_false
#print axioms CE.SocialChoice.claim_11_2_perturbation
#print axioms CE.SocialChoice.claim_11_2_quadratic_euclidean
#print axioms CE.SocialChoice.rationalizable_of_card_agents
#print axioms CE.SocialChoice.theorem_11_6_sufficiency
#print axioms CE.SocialChoice.euclidean_affine_dependence
#print axioms CE.SocialChoice.euclidean_dependence_sum
#print axioms CE.SocialChoice.euclidean_dependence_dist
#print axioms CE.SocialChoice.topProfile
#print axioms CE.SocialChoice.topProfile_isPreference
#print axioms CE.SocialChoice.topProfile_spec
#print axioms CE.SocialChoice.euclidean_no_representation
#print axioms CE.SocialChoice.claim_11_2_topProfile_not_rationalizable
#print axioms CE.SocialChoice.claim_11_2_line_refutation
#print axioms CE.SocialChoice.claim_11_2_placement_injective
#print axioms CE.SocialChoice.claim_11_2_topProfile_rationalizable
#print axioms CE.SocialChoice.spreadProfile
#print axioms CE.SocialChoice.spreadProfile_isPreference
#print axioms CE.SocialChoice.spreadProfile_comp
#print axioms CE.SocialChoice.theorem_11_6
#print axioms CE.SocialChoice.claim_11_2_many_dimensions
#print axioms CE.SocialChoice.EuclideanOrLinearRationalizable
#print axioms CE.SocialChoice.EuclideanRationalizable.orLinear
#print axioms CE.SocialChoice.claim_11_3_linear_preferences
#print axioms CE.SocialChoice.claim_11_3_common_placement
#print axioms CE.SocialChoice.claim_11_2_strict_profiles
#print axioms CE.SocialChoice.policyInversion
#print axioms CE.SocialChoice.claim_11_2_inversion_involutive
#print axioms CE.SocialChoice.policyInversion_eq_zero
#print axioms CE.SocialChoice.policyInversion_image
#print axioms CE.SocialChoice.policyInversion_ball_iff
#print axioms CE.SocialChoice.claim_11_2_inversion_sphere
#print axioms CE.SocialChoice.claim_11_2_inversion_hyperplane
#print axioms CE.SocialChoice.claim_11_2_inversion_hyperplane_origin
#print axioms CE.SocialChoice.claim_11_2_inversion_interior
#print axioms CE.SocialChoice.claim_11_2_inversion_instance
#print axioms CE.SocialChoice.claim_11_2_affine_hull
#print axioms CE.SocialChoice.claim_11_2_origin_in_hull
#print axioms CE.SocialChoice.ConvexRationalizable
#print axioms CE.SocialChoice.convexPref_univ_iff
#print axioms CE.SocialChoice.upperHull
#print axioms CE.SocialChoice.hullPref
#print axioms CE.SocialChoice.claim_11_2_upperHull_nested
#print axioms CE.SocialChoice.hullPref_isPreference
#print axioms CE.SocialChoice.hullPref_convex
#print axioms CE.SocialChoice.ExtremePlacement
#print axioms CE.SocialChoice.claim_11_2_hullPref_spec
#print axioms CE.SocialChoice.convexRationalizable_of_extreme
#print axioms CE.SocialChoice.claim_11_2_vertices_extreme
#print axioms CE.SocialChoice.extremePlacement_of_exposed
#print axioms CE.SocialChoice.polygonPlacement
#print axioms CE.SocialChoice.polygonPlacement_extreme
#print axioms CE.SocialChoice.twoPlacement_extreme
#print axioms CE.SocialChoice.ExtremePlacement.comp
#print axioms CE.SocialChoice.theorem_11_7
#print axioms CE.SocialChoice.theorem_11_7_common_placement
#print axioms CE.SocialChoice.claim_11_2_convex_dimension_zero
#print axioms CE.SocialChoice.claim_11_2_convex_line_refutation
#print axioms CE.SocialChoice.IsVotingRecord
#print axioms CE.SocialChoice.IsVotingRecord.mk
#print axioms CE.SocialChoice.IsVotingRecord.finite
#print axioms CE.SocialChoice.IsVotingRecord.ne
#print axioms CE.SocialChoice.votedYes
#print axioms CE.SocialChoice.votedNo
#print axioms CE.SocialChoice.votedItems
#print axioms CE.SocialChoice.StronglyPairRationalizes
#print axioms CE.SocialChoice.StronglyPairRationalizable
#print axioms CE.SocialChoice.VotedOver
#print axioms CE.SocialChoice.VotedWeakly
#print axioms CE.SocialChoice.votedItems_finite
#print axioms CE.SocialChoice.claim_11_2_weakly_rationalizable
#print axioms CE.SocialChoice.claim_11_2_acyclic_pair_iff
#print axioms CE.SocialChoice.acyclic_of_votedYes_ne
#print axioms CE.SocialChoice.exists_utility_of_acyclic_record
#print axioms CE.SocialChoice.proposition_11_8
#print axioms CE.SocialChoice.claim_11_2_strongly_iff_acyclic
#print axioms CE.SocialChoice.claim_11_2_infinite_record
#print axioms CE.SocialChoice.claim_11_2_cyclic_record
#print axioms CE.SocialChoice.votingExtreme
#print axioms CE.SocialChoice.ExtremeLoser
#print axioms CE.SocialChoice.extremePoints_subset_votingExtreme
#print axioms CE.SocialChoice.subset_convexHull_votingExtreme
#print axioms CE.SocialChoice.claim_11_2_minimizer_extreme
#print axioms CE.SocialChoice.extremeLoser_of_quasiconcave
#print axioms CE.SocialChoice.exists_concave_cut
#print axioms CE.SocialChoice.exists_concave_of_extremeLoser
#print axioms CE.SocialChoice.norm_sq_mixture
#print axioms CE.SocialChoice.exists_strictConcave_of_concave
#print axioms CE.SocialChoice.theorem_11_9
#print axioms CE.SocialChoice.claim_11_2_afriat_numbers
#print axioms CE.SocialChoice.claim_11_2_extremeLoser_ne
#print axioms CE.SocialChoice.lineRecord
#print axioms CE.SocialChoice.lineRecord_isVotingRecord
#print axioms CE.SocialChoice.example_11_10_extreme
#print axioms CE.SocialChoice.example_11_10
#print axioms CE.SocialChoice.claim_11_2_extremeLoser_strictly_stronger
#print axioms CE.SocialChoice.theorem_11_9_instance
#print axioms CE.SocialChoice.EuclideanRationalizesRecord
#print axioms CE.SocialChoice.LinearRationalizesRecord
#print axioms CE.SocialChoice.euclideanRationalizesRecord_iff_strict
#print axioms CE.SocialChoice.claim_11_2_election_halfspace
#print axioms CE.SocialChoice.innerFunctional
#print axioms CE.SocialChoice.innerFunctional_apply
#print axioms CE.SocialChoice.inner_combination_eq_zero
#print axioms CE.SocialChoice.claim_11_2_homogeneous_system
#print axioms CE.SocialChoice.euclidean_record_iff
#print axioms CE.SocialChoice.theorem_11_11
#print axioms CE.SocialChoice.linear_record_iff
#print axioms CE.SocialChoice.remark_11_12
#print axioms CE.SocialChoice.remark_11_12_ideal_point_at_infinity
#print axioms CE.SocialChoice.remark_11_12_weaker
#print axioms CE.SocialChoice.remark_11_12_strictly_weaker
#print axioms CE.SocialChoice.remark_11_12_indifference
#print axioms CE.SocialChoice.ElectionSequence
#print axioms CE.SocialChoice.electionSet
#print axioms CE.SocialChoice.ConsistentRecord
#print axioms CE.SocialChoice.ConsistentRecord.mk
#print axioms CE.SocialChoice.ConsistentRecord.covered
#print axioms CE.SocialChoice.ConsistentRecord.voted
#print axioms CE.SocialChoice.electionSet_swap
#print axioms CE.SocialChoice.electionSet_eq_iff
#print axioms CE.SocialChoice.consistentRecord_range
#print axioms CE.SocialChoice.claim_11_2_range_full
#print axioms CE.SocialChoice.rationalizable_of_linearIndependent
#print axioms CE.SocialChoice.refutation_of_not_linearIndependent
#print axioms CE.SocialChoice.theorem_11_13_criterion
#print axioms CE.SocialChoice.ConsistentRecord.isVotingRecord
#print axioms CE.SocialChoice.finite_dependent_perturbations
#print axioms CE.SocialChoice.generic_elections
#print axioms CE.SocialChoice.theorem_11_13_generic
#print axioms CE.SocialChoice.theorem_11_13_refutation
#print axioms CE.SocialChoice.theorem_11_13_printed_false
#print axioms CE.SocialChoice.theorem_11_13_inclusive_false
#print axioms CE.SocialChoice.claim_11_2_generic_needed
#print axioms CE.SocialChoice.theorem_11_13_instance
