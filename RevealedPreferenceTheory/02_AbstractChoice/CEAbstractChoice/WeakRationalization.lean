/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.Definitions
import Mathlib.Data.Set.Countable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.TFAE

/-!
# Weak rationalization

Chambers and Echenique, *Revealed Preference Theory*, §2.3, pp. 24-28: Theorem 2.18, the revealed
preference pair `⟨≽ᴿ, ≻ᴿ⟩` relative to an order pair `⟨≥, >⟩`, the generalized axiom of revealed
preference, Theorem 2.19 with its utility representation, footnote 3, Proposition 2.20,
Theorem 2.21 and the remarks after it. The set of alternatives and the family of budgets are
arbitrary: infinitely many observations are allowed.

`⟨≥, >⟩` is given by two relations `ge` and `gt`; the first member `≽ᴿ` of the revealed pair is
`c.Revealed`, the second is `c.StrictlyRevealedWrt gt`.

Departures. Each theorem carries only the hypotheses it uses. In Theorem 2.19 "rationalization
implies the axiom" holds for every pair `⟨≥, >⟩` and all budgets. Proposition 2.20 and
Theorem 2.21 hold without the condition `x > y ≥ z → x > z` except for quasitransitivity, and
Theorem 2.21 does not need comprehensive budgets.
-/

namespace CE.AbstractChoice

open CE.Foundations Relation

variable {X : Type*} {c : ChoiceFunction X} {R ge gt : X → X → Prop}

/-- `x ≻ᴿ y` relative to `>` (p. 25): `x` is chosen from a budget that contains `y` and some
`z > y`. -/
def ChoiceFunction.StrictlyRevealedWrt (c : ChoiceFunction X) (gt : X → X → Prop) (x y : X) :
    Prop :=
  ∃ B ∈ c.budgets, x ∈ B ∧ y ∈ B ∧ x ∈ c.choice B ∧ ∃ z ∈ B, gt z y

/-- The **generalized axiom of revealed preference** relative to `>` (p. 25): the pair `⟨≽ᴿ, ≻ᴿ⟩`
is acyclic. -/
def ChoiceFunction.GeneralizedAxiom (c : ChoiceFunction X) (gt : X → X → Prop) : Prop :=
  AcyclicPair c.Revealed (c.StrictlyRevealedWrt gt)

/-- `x > y ≥ z` implies `x > z`: the condition on `⟨≥, >⟩` in Theorem 2.19 (p. 26). -/
def StrictWeakTrans (ge gt : X → X → Prop) : Prop := ∀ x y z, gt x y → ge y z → gt x z

/-- The relation `>⁻¹` of p. 27: `x` is related to `y` when `y > x` is false. -/
def NotBelow (gt : X → X → Prop) (x y : X) : Prop := ¬ gt y x

/-- `⟨≽ᴿ, ≻ᴿ⟩` is an order pair (p. 25). -/
theorem claim_2_3_revealed_isOrderPair (c : ChoiceFunction X) (gt : X → X → Prop) :
    IsOrderPair c.Revealed (c.StrictlyRevealedWrt gt) :=
  fun _ _ ⟨B, hB, hx, hy, hc, _⟩ => ⟨B, hB, hx, hy, hc⟩

/-- Complete indifference weakly rationalizes every choice function (p. 25). -/
theorem claim_2_3_indifference_rationalizes (c : ChoiceFunction X) :
    ChoiceFunction.WeaklyRationalizes (fun _ _ => True) c :=
  fun B hB _ hx => ⟨c.choice_subset B hB hx, fun _ _ => trivial⟩

/-- **Theorem 2.18** (Chambers-Echenique, p. 25): a binary relation weakly rationalizes `c` iff it
contains the revealed preference relation. -/
theorem theorem_2_18 (R : X → X → Prop) (c : ChoiceFunction X) :
    ChoiceFunction.WeaklyRationalizes R c ↔ ∀ x y, c.Revealed x y → R x y :=
  ⟨fun h _ y ⟨B, hB, _, hy, hc⟩ => (h B hB hc).2 y hy, fun h B hB x hx =>
    ⟨c.choice_subset B hB hx, fun y hy => h x y ⟨B, hB, c.choice_subset B hB hx, hy, hx⟩⟩⟩

/-! ### The three observations in the proof of Theorem 2.19 -/

/-- First observation (p. 26): `x ≽ᴿ y ≥ z` implies `x ≽ᴿ z`. -/
theorem claim_2_3_observation_a (hB : ∀ B ∈ c.budgets, Comprehensive ge B) {x y z : X}
    (hxy : c.Revealed x y) (hyz : ge y z) : c.Revealed x z := by
  obtain ⟨B, hBc, hx, hy, hc⟩ := hxy
  exact ⟨B, hBc, hx, hB B hBc y hy z hyz, hc⟩

/-- Second observation (p. 26): `x ≽ᴿ y > z` implies `x ≻ᴿ z`. -/
theorem claim_2_3_observation_b (hp : IsOrderPair ge gt)
    (hB : ∀ B ∈ c.budgets, Comprehensive ge B) {x y z : X}
    (hxy : c.Revealed x y) (hyz : gt y z) : c.StrictlyRevealedWrt gt x z := by
  obtain ⟨B, hBc, hx, hy, hc⟩ := hxy
  exact ⟨B, hBc, hx, hB B hBc y hy z (hp y z hyz), hc, y, hy, hyz⟩

/-- Third observation (p. 26): `x ≻ᴿ y ≥ z` implies `x ≻ᴿ z`. -/
theorem claim_2_3_observation_c (ht : StrictWeakTrans ge gt)
    (hB : ∀ B ∈ c.budgets, Comprehensive ge B) {x y z : X}
    (hxy : c.StrictlyRevealedWrt gt x y) (hyz : ge y z) : c.StrictlyRevealedWrt gt x z := by
  obtain ⟨B, hBc, hx, hy, hc, w, hw, hwy⟩ := hxy
  exact ⟨B, hBc, hx, hB B hBc y hy z hyz, hc, w, hw, ht w y z hwy hyz⟩

/-- The normal form (2.1) on p. 26: a chain of comparisons `≽ᴿ` or `≥` is a chain of `≥`, or a
chain of `≥` followed by a nonempty chain of `≽ᴿ`. -/
theorem claim_2_3_normal_form (hB : ∀ B ∈ c.budgets, Comprehensive ge B) {x y : X}
    (h : ReflTransGen (fun a b => c.Revealed a b ∨ ge a b) x y) :
    ReflTransGen ge x y ∨
      ∃ a b, ReflTransGen ge x a ∧ ReflTransGen c.Revealed a b ∧ c.Revealed b y := by
  induction h with
  | refl => exact Or.inl ReflTransGen.refl
  | @tail y z _ hyz ih =>
    rcases ih with ih | ⟨a, b, hxa, hab, hby⟩ <;> rcases hyz with hyz | hyz
    · exact Or.inr ⟨y, y, ih, ReflTransGen.refl, hyz⟩
    · exact Or.inl (ih.tail hyz)
    · exact Or.inr ⟨a, y, hxa, hab.tail hby, hyz⟩
    · exact Or.inr ⟨a, b, hxa, hab, claim_2_3_observation_a hB hby hyz⟩

/-- The main step in the proof of Theorem 2.19 (p. 26): `⟨≽ᴿ ∪ ≥, >⟩` is an acyclic order pair. -/
theorem claim_2_3_union_acyclic (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) (hB : ∀ B ∈ c.budgets, Comprehensive ge B)
    (hg : c.GeneralizedAxiom gt) :
    IsOrderPair (fun x y => c.Revealed x y ∨ ge x y) gt ∧
      AcyclicPair (fun x y => c.Revealed x y ∨ ge x y) gt := by
  refine ⟨fun x y h => Or.inr (hp x y h), fun x y hxy hyx => ?_⟩
  rcases claim_2_3_normal_form hB hxy with h | ⟨a, b, hxa, hab, hby⟩
  · exact ha x y h hyx
  · refine hg a b hab ?_
    have hbx := claim_2_3_observation_b hp hB hby hyx
    clear hxy hab
    induction hxa with
    | refl => exact hbx
    | tail _ hst ih =>
      exact claim_2_3_observation_c ht hB ih hst

/-- Footnote 3 (p. 26): `⟨≽ᴿ ∪ ≥, ≻ᴿ ∪ >⟩` is an acyclic order pair too. -/
theorem claim_2_3_footnote_3 (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) (hB : ∀ B ∈ c.budgets, Comprehensive ge B)
    (hg : c.GeneralizedAxiom gt) :
    IsOrderPair (fun x y => c.Revealed x y ∨ ge x y)
        (fun x y => c.StrictlyRevealedWrt gt x y ∨ gt x y) ∧
      AcyclicPair (fun x y => c.Revealed x y ∨ ge x y)
        (fun x y => c.StrictlyRevealedWrt gt x y ∨ gt x y) := by
  have hU := (claim_2_3_union_acyclic hp ha ht hB hg).2
  refine ⟨fun x y h => h.imp (claim_2_3_revealed_isOrderPair c gt x y) (hp x y),
    fun x y hxy hyx => ?_⟩
  rcases hyx with ⟨B, hBc, hy, _, hc, z, hz, hzx⟩ | hyx
  · exact hU x z (hxy.tail (Or.inl ⟨B, hBc, hy, hz, hc⟩)) hzx
  · exact hU x y hxy hyx

/-! ### Theorem 2.19 -/

/-- Theorem 2.19, necessity (p. 26), for every pair `⟨≥, >⟩` and every family of budgets: weak
rationalization by a transitive monotonic relation implies the generalized axiom. -/
theorem theorem_2_19_necessity (hR : TransitiveRel R) (hm : MonotonicWrt R ge gt)
    (hw : ChoiceFunction.WeaklyRationalizes R c) : c.GeneralizedAxiom gt := by
  refine hR.acyclicPair.of_extends ⟨(theorem_2_18 R c).1 hw, ?_⟩
  rintro x y ⟨B, hBc, _, _, hc, z, hz, hzy⟩
  exact hR.weak_strict ((hw B hBc hc).2 z hz) (hm.2 z y hzy)

/-- **Theorem 2.19** (Chambers-Echenique, p. 26). Let `⟨≥, >⟩` be an acyclic order pair such that
`x > y ≥ z` implies `x > z`, and let all budgets be comprehensive. A preference relation that is
monotonic with respect to `⟨≥, >⟩` and weakly rationalizes `c` exists iff `c` satisfies the
generalized axiom of revealed preference. -/
theorem theorem_2_19 (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) (hB : ∀ B ∈ c.budgets, Comprehensive ge B) :
    (∃ R : X → X → Prop, IsPreference R ∧ MonotonicWrt R ge gt ∧
      ChoiceFunction.WeaklyRationalizes R c) ↔ c.GeneralizedAxiom gt := by
  constructor
  · rintro ⟨R, hR, hm, hw⟩
    exact theorem_2_19_necessity hR.trans hm hw
  · intro hg
    obtain ⟨hpU, haU⟩ := claim_2_3_union_acyclic hp ha ht hB hg
    obtain ⟨R, hR, he⟩ := (theorem_1_5 hpU).2 haU
    exact ⟨R, hR, ⟨fun x y h => he.1 x y (Or.inr h), he.2⟩,
      (theorem_2_18 R c).2 fun x y h => he.1 x y (Or.inl h)⟩

/-- The relation `x ≽ y ↔ u(x) ≥ u(y)` of a utility function is a preference relation. -/
theorem weak_utility_isPreference (u : X → ℝ) : IsPreference fun x y => u y ≤ u x :=
  ⟨fun _ _ => le_total _ _, fun _ _ _ h h' => h'.trans h⟩

/-- The relation `U` of p. 27: chains of `S`-comparisons, one of which at least is a
`T`-comparison. -/
def ChainThrough (S T : X → X → Prop) (x y : X) : Prop :=
  ∃ a b, ReflTransGen S x a ∧ T a b ∧ ReflTransGen S b y

/-- `U` is transitive when `T ⊆ S` (p. 27). -/
theorem claim_2_3_chainThrough_transitive {S T : X → X → Prop} (h : IsOrderPair S T) :
    TransitiveRel (ChainThrough S T) := by
  rintro x y z ⟨a, b, hxa, hab, hby⟩ ⟨a', b', hya, hab', hbz⟩
  exact ⟨a', b', ((hxa.tail (h a b hab)).trans hby).trans hya, hab', hbz⟩

/-- The utility `u(x) = ∑ {2⁻ᵏ : x U yₖ}` of p. 27, for a relation `U` and a sequence `y`. -/
noncomputable def seriesUtility (U : X → X → Prop) (y : ℕ → X) (x : X) : ℝ :=
  ∑' k, Set.indicator {k | U x (y k)} (fun k => (1 / 2 : ℝ) ^ k) k

theorem weak_series_summable (s : Set ℕ) :
    Summable (Set.indicator s fun k => (1 / 2 : ℝ) ^ k) :=
  summable_geometric_two.indicator s

/-- The utility `u` increases with the set of `yₖ` below `x`. -/
theorem weak_seriesUtility_le {U : X → X → Prop} {y : ℕ → X} {a b : X}
    (h : ∀ k, U b (y k) → U a (y k)) : seriesUtility U y b ≤ seriesUtility U y a :=
  (weak_series_summable _).tsum_le_tsum
    (Set.indicator_le_indicator_of_subset h fun _ => by positivity) (weak_series_summable _)

/-- The utility `u` increases strictly when some `yₖ` is added. -/
theorem weak_seriesUtility_lt {U : X → X → Prop} {y : ℕ → X} {a b : X}
    (h : ∀ k, U b (y k) → U a (y k)) {k : ℕ} (ha : U a (y k)) (hb : ¬ U b (y k)) :
    seriesUtility U y b < seriesUtility U y a := by
  refine Summable.tsum_lt_tsum (i := k)
    (Set.indicator_le_indicator_of_subset h fun _ => by positivity) ?_
    (weak_series_summable _) (weak_series_summable _)
  rw [Set.indicator_of_notMem (show k ∉ {k | U b (y k)} from hb),
    Set.indicator_of_mem (show k ∈ {k | U a (y k)} from ha)]
  positivity

/-- An acyclic order pair `⟨S, T⟩` has a utility function when a countable set separates the pairs
of a relation `gt ⊆ T`: `u` is weakly increasing along `S` and strictly increasing along `gt`. This
is the construction on p. 27, for arbitrary pairs. -/
theorem weak_exists_utility {S T gt : X → X → Prop} (hST : IsOrderPair S T)
    (ha : AcyclicPair S T) (hgt : ∀ x y, gt x y → T x y) {Y : Set X} (hY : Y.Countable)
    (hd : ∀ x z, gt x z → ∃ y ∈ Y, gt x y ∧ gt y z) :
    ∃ u : X → ℝ, (∀ x y, S x y → u y ≤ u x) ∧ ∀ x y, gt x y → u y < u x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ => 0, fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩
  obtain ⟨y, hy⟩ := Set.countable_iff_exists_subset_range.1 hY
  have hmono : ∀ a b, S a b → ∀ k, ChainThrough S T b (y k) → ChainThrough S T a (y k) :=
    fun a b hab k ⟨p, q, hbp, hpq, hq⟩ => ⟨p, q, ReflTransGen.head hab hbp, hpq, hq⟩
  refine ⟨seriesUtility (ChainThrough S T) y, fun a b hab => weak_seriesUtility_le (hmono a b hab),
    fun a b hab => ?_⟩
  obtain ⟨w, hw, haw, hwb⟩ := hd a b hab
  obtain ⟨k, rfl⟩ := hy hw
  refine weak_seriesUtility_lt (hmono a b (hST _ _ (hgt _ _ hab))) (k := k)
    ⟨a, y k, ReflTransGen.refl, hgt _ _ haw, ReflTransGen.refl⟩ ?_
  rintro ⟨p, q, hbp, hpq, hq⟩
  exact ha q p ((hq.tail (hST _ _ (hgt _ _ hwb))).trans hbp) hpq

/-- **Theorem 2.19** (Chambers-Echenique, p. 26), utility representation. If moreover there is a
countable set `Y` such that `x > z` implies `x > y > z` for some `y ∈ Y`, the generalized axiom is
equivalent to weak rationalization by a utility function `u` whose preference relation is monotonic
with respect to `⟨≥, >⟩`. -/
theorem theorem_2_19_utility (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) (hB : ∀ B ∈ c.budgets, Comprehensive ge B) {Y : Set X}
    (hY : Y.Countable) (hd : ∀ x z, gt x z → ∃ y ∈ Y, gt x y ∧ gt y z) :
    (∃ u : X → ℝ, MonotonicWrt (fun x y => u y ≤ u x) ge gt ∧
      ChoiceFunction.WeaklyRationalizes (fun x y => u y ≤ u x) c) ↔ c.GeneralizedAxiom gt := by
  constructor
  · rintro ⟨u, hm, hw⟩
    exact theorem_2_19_necessity (weak_utility_isPreference u).trans hm hw
  · intro hg
    obtain ⟨hpU, haU⟩ := claim_2_3_footnote_3 hp ha ht hB hg
    obtain ⟨u, hu, hlt⟩ := weak_exists_utility hpU haU (fun _ _ => Or.inr) hY hd
    exact ⟨u, ⟨fun x y h => hu x y (Or.inr h), fun x y h => ⟨(hlt x y h).le, (hlt x y h).not_ge⟩⟩,
      (theorem_2_18 _ c).2 fun x y h => hu x y (Or.inl h)⟩

/-! ### Proposition 2.20 and Theorem 2.21 -/

/-- The strict part of `>⁻¹` is `>` when `⟨≥, >⟩` is an acyclic order pair. -/
theorem weak_strictPart_notBelow (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt) (x y : X) :
    StrictPart (NotBelow gt) x y ↔ gt x y :=
  ⟨fun h => not_not.1 h.2, fun h => ⟨ha x y (ReflTransGen.single (hp x y h)), not_not.2 h⟩⟩

/-- `>⁻¹` is complete (Proposition 2.20, p. 27). -/
theorem proposition_2_20_complete (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt) :
    CompleteRel (NotBelow gt) := by
  intro x y
  by_contra h
  rw [not_or] at h
  exact ha y x (ReflTransGen.single (hp y x (not_not.1 h.1))) (not_not.1 h.2)

/-- `>⁻¹` is monotonic with respect to `⟨≥, >⟩` (Proposition 2.20, p. 27). -/
theorem proposition_2_20_monotonic (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt) :
    MonotonicWrt (NotBelow gt) ge gt :=
  ⟨fun x y h => ha x y (ReflTransGen.single h), fun x y => (weak_strictPart_notBelow hp ha x y).2⟩

/-- **Proposition 2.20** (Chambers-Echenique, p. 27): for an acyclic order pair such that
`x > y ≥ z` implies `x > z`, the relation `>⁻¹` is complete, quasitransitive and monotonic with
respect to `⟨≥, >⟩`. -/
theorem proposition_2_20 (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) :
    CompleteRel (NotBelow gt) ∧ Quasitransitive (NotBelow gt) ∧
      MonotonicWrt (NotBelow gt) ge gt := by
  refine ⟨proposition_2_20_complete hp ha, fun x y z hxy hyz => ?_,
    proposition_2_20_monotonic hp ha⟩
  rw [weak_strictPart_notBelow hp ha] at hxy hyz ⊢
  exact ht x y z hxy (hp y z hyz)

/-- **Theorem 2.21** (Chambers-Echenique, p. 27): for an acyclic order pair `⟨≥, >⟩`, weak
rationalization by some complete monotonic relation, irreflexivity of `≻ᴿ`, and weak
rationalization by `>⁻¹` are equivalent. The two further assumptions of the book (`x > y ≥ z`
implies `x > z`, comprehensive budgets) are not needed. -/
theorem theorem_2_21 (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt) (c : ChoiceFunction X) :
    List.TFAE [
      ∃ R : X → X → Prop, CompleteRel R ∧ MonotonicWrt R ge gt ∧
        ChoiceFunction.WeaklyRationalizes R c,
      ∀ x, ¬ c.StrictlyRevealedWrt gt x x,
      ChoiceFunction.WeaklyRationalizes (NotBelow gt) c] := by
  tfae_have 1 → 2 := by
    rintro ⟨R, -, hm, hw⟩ x ⟨B, hB, _, _, hc, y, hy, hyx⟩
    exact (hm.2 y x hyx).2 ((hw B hB hc).2 y hy)
  tfae_have 2 → 3 := fun h B hB x hx =>
    have hxB := c.choice_subset B hB hx
    ⟨hxB, fun y hy hyx => h x ⟨B, hB, hxB, hxB, hx, y, hy, hyx⟩⟩
  tfae_have 3 → 1 := fun h =>
    ⟨_, proposition_2_20_complete hp ha, proposition_2_20_monotonic hp ha, h⟩
  tfae_finish

/-- The remark after Theorem 2.21 (p. 28): the empirical content of condition (II) is that chosen
elements lie on the boundary of the budget, that is, nothing in the budget is `>` them. -/
theorem claim_2_3_boundary (c : ChoiceFunction X) (gt : X → X → Prop) :
    (∀ x, ¬ c.StrictlyRevealedWrt gt x x) ↔
      ∀ B ∈ c.budgets, ∀ x ∈ c.choice B, ¬ ∃ y ∈ B, gt y x :=
  ⟨fun h B hB x hx hy => h x ⟨B, hB, c.choice_subset B hB hx, c.choice_subset B hB hx, hx, hy⟩,
    fun h x ⟨B, hB, _, _, hx, hy⟩ => h B hB x hx hy⟩

/-- The remark after Theorem 2.21 (p. 28): among complete monotonic relations, quasitransitivity
adds no empirical content to weak rationalization. -/
theorem claim_2_3_quasitransitivity_no_content (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) (c : ChoiceFunction X) :
    (∃ R : X → X → Prop, CompleteRel R ∧ MonotonicWrt R ge gt ∧
      ChoiceFunction.WeaklyRationalizes R c) ↔
    ∃ R : X → X → Prop, CompleteRel R ∧ Quasitransitive R ∧ MonotonicWrt R ge gt ∧
      ChoiceFunction.WeaklyRationalizes R c := by
  constructor
  · intro h
    have hw := ((theorem_2_21 hp ha c).out 1 3).1 h
    obtain ⟨h1, h2, h3⟩ := proposition_2_20 hp ha ht
    exact ⟨_, h1, h2, h3, hw⟩
  · rintro ⟨R, h1, -, h3, h4⟩
    exact ⟨R, h1, h3, h4⟩

/-- The generalized axiom implies condition (II) of Theorem 2.21. The converse fails:
`claim_2_3_preference_has_content`. -/
theorem claim_2_3_axiom_implies_boundary (h : c.GeneralizedAxiom gt) (x : X) :
    ¬ c.StrictlyRevealedWrt gt x x := h x x ReflTransGen.refl

end CE.AbstractChoice
