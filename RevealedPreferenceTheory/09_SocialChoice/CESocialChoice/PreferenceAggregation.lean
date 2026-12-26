/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.OrderPairs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Finset
import MWGSocialChoice.TwoAlternatives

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
