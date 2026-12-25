/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEUncertainty.ActBasics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Prod.Lex

/-!
# Börgers' theorem: one choice cannot separate monotonicity from expected utility

Chambers and Echenique, *Revealed Preference Theory*, Section 8.3, pp. 124-125, and the reference
remark on p. 128: Theorem 8.7, and the stronger claim that the expected utility preference can be
chosen with the same null states and the same ranking of constant acts.

The proof here is direct instead of by induction on the number of states. Let `V` be a function of
payoffs that rises by at least one whenever a payoff of the chosen act `f*` is compared with a
strictly worse payoff, and let `L = log (|Ω| + 1)`. With `u = -exp (-L V)` and a prior proportional
to `exp (L V (f* ω))` every state contributes `-1` to the (unnormalised) utility of `f*`, and any
`g` that is worse in one state contributes less than `-|Ω|` there. For `V` one can take the number
of states whose payoff under `f*` is weakly below the given payoff, plus any function that is
weakly increasing in the ranking of payoffs. So the budget need not be finite, and the payoff set
is arbitrary.

The state space must be nonempty (`theorem_8_7_no_states`). The same null states can always be had;
the same ranking of constant acts exactly when that ranking has a utility
(`claim_8_5_same_constants_iff`), so not always when the payoff set is uncountable
(`claim_8_5_same_constants_printed_false`).
-/

namespace CE.Uncertainty

open CE.Foundations

variable {Ω X : Type*} [Fintype Ω]

/-! ### The direct construction -/

/-- The unnormalised prior: `exp (L V (f* ω))` on the states in `N`, zero elsewhere. -/
noncomputable def completeWeight (N : Set Ω) (a : Ω → ℝ) (ω : Ω) : ℝ := by
  classical exact if ω ∈ N then Real.exp (Real.log (Fintype.card Ω + 1) * a ω) else 0

theorem completeWeight_nonneg (N : Set Ω) (a : Ω → ℝ) (ω : Ω) : 0 ≤ completeWeight N a ω := by
  unfold completeWeight
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem completeWeight_eq_zero (N : Set Ω) (a : Ω → ℝ) (ω : Ω) :
    completeWeight N a ω = 0 ↔ ω ∉ N := by
  unfold completeWeight
  split_ifs with h
  · simp [h, (Real.exp_pos _).ne']
  · simp [h]

theorem completeWeight_sum_pos {N : Set Ω} (hN : N.Nonempty) (a : Ω → ℝ) :
    0 < ∑ ω, completeWeight N a ω := by
  obtain ⟨ω, hω⟩ := hN
  refine Finset.sum_pos' (fun ω _ => completeWeight_nonneg N a ω) ⟨ω, Finset.mem_univ ω, ?_⟩
  exact lt_of_le_of_ne (completeWeight_nonneg N a ω)
    (Ne.symm fun h => (completeWeight_eq_zero N a ω).1 h hω)

/-- The numerical core: if `b` is lower than `a` by at least one at some state of `N`, the expected
value of `-exp (-L b)` is below that of `-exp (-L a)`. -/
theorem completeWeight_lt (N : Set Ω) (a b : Ω → ℝ) {ω₀ : Ω} (h₀ : ω₀ ∈ N)
    (h : b ω₀ + 1 ≤ a ω₀) :
    ∑ ω, -Real.exp (-(Real.log (Fintype.card Ω + 1) * b ω)) * completeWeight N a ω <
      ∑ ω, -Real.exp (-(Real.log (Fintype.card Ω + 1) * a ω)) * completeWeight N a ω := by
  have hK : (0 : ℝ) < Fintype.card Ω + 1 := by positivity
  have hL : 0 ≤ Real.log (Fintype.card Ω + 1) := Real.log_nonneg (by simp)
  have h1 : ∑ ω, -Real.exp (-(Real.log (Fintype.card Ω + 1) * b ω)) * completeWeight N a ω ≤
      -(Fintype.card Ω + 1 : ℝ) := by
    have h2 : -Real.exp (-(Real.log (Fintype.card Ω + 1) * b ω₀)) * completeWeight N a ω₀ ≤
        -(Fintype.card Ω + 1 : ℝ) := by
      rw [completeWeight, ite_eq_left h₀, neg_mul, ← Real.exp_add, neg_le_neg_iff]
      calc (Fintype.card Ω + 1 : ℝ) = Real.exp (Real.log (Fintype.card Ω + 1)) :=
            (Real.exp_log hK).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    refine le_trans ?_ h2
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω₀)]
    refine add_le_of_nonpos_right (Finset.sum_nonpos fun ω _ => ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.exp_pos _).le)
      (completeWeight_nonneg N a ω)
  have h3 : -(Fintype.card Ω : ℝ) ≤
      ∑ ω, -Real.exp (-(Real.log (Fintype.card Ω + 1) * a ω)) * completeWeight N a ω := by
    have : ∀ ω ∈ Finset.univ, (-1 : ℝ) ≤
        -Real.exp (-(Real.log (Fintype.card Ω + 1) * a ω)) * completeWeight N a ω := by
      intro ω _
      unfold completeWeight
      split_ifs
      · rw [neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      · simp
    calc -(Fintype.card Ω : ℝ) = ∑ _ω : Ω, (-1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum this
  linarith

/-- The construction as a statement about expected utility: `V` ranks payoffs, and every act in `F`
other than `f*` is worse than `f*` by at least one unit of `V` in some state of `N`. Then an
increasing transform of `V` and a prior with support `N` make `f*` the unique best act of `F`. -/
theorem complete_class_core {N : Set Ω} (hN : N.Nonempty) (V : X → ℝ) (fs : Ω → X)
    (F : Set (Ω → X)) (h : ∀ g ∈ F, g ≠ fs → ∃ ω ∈ N, V (g ω) + 1 ≤ V (fs ω)) :
    ∃ (u : X → ℝ) (p : Ω → ℝ), p ∈ probSimplex Ω ∧ (∀ ω, p ω = 0 ↔ ω ∉ N) ∧
      (∀ x y, u y ≤ u x ↔ V y ≤ V x) ∧
      ∀ g ∈ F, g ≠ fs → StrictPart (seuRel u p) fs g := by
  obtain ⟨ω₁, -⟩ := id hN
  have hL : 0 < Real.log (Fintype.card Ω + 1) := by
    refine Real.log_pos ?_
    have : 0 < Fintype.card Ω := Fintype.card_pos_iff.2 ⟨ω₁⟩
    have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast this
    linarith
  set q := completeWeight N fun ω => V (fs ω) with hq
  have hZ : 0 < ∑ ω, q ω := completeWeight_sum_pos hN _
  refine ⟨fun x => -Real.exp (-(Real.log (Fintype.card Ω + 1) * V x)),
    fun ω => q ω / ∑ ω', q ω', ⟨fun ω => div_nonneg (completeWeight_nonneg _ _ _) hZ.le, ?_⟩,
    fun ω => ?_, fun x y => ?_, fun g hg hne => ?_⟩
  · rw [← Finset.sum_div, div_self hZ.ne']
  · rw [div_eq_zero_iff, or_iff_left hZ.ne']
    exact completeWeight_eq_zero N _ ω
  · rw [neg_le_neg_iff, Real.exp_le_exp, neg_le_neg_iff, mul_le_mul_iff_right₀ hL]
  · obtain ⟨ω, hω, hlt⟩ := h g hg hne
    refine (seuRel_represents _ _).strict_iff.2 ?_
    unfold seuValue
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div, ← Finset.sum_div]
    exact div_lt_div_of_pos_right
      (completeWeight_lt N (fun ω => V (fs ω)) (fun ω => V (g ω)) hω hlt) hZ

/-- The number of states whose payoff under `fs` is weakly below `x`. -/
noncomputable def payoffRank (Q : X → X → Prop) (fs : Ω → X) (x : X) : ℝ := by
  classical exact ((Finset.univ.filter fun ω => Q x (fs ω)).card : ℝ)

theorem payoffRank_mono {Q : X → X → Prop} (hQ : IsPreference Q) (fs : Ω → X) {x y : X}
    (h : Q x y) : payoffRank Q fs y ≤ payoffRank Q fs x := by
  classical
  unfold payoffRank
  refine Nat.cast_le.2 (Finset.card_le_card fun ω hω => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact hQ.trans _ _ _ h hω

theorem payoffRank_strict {Q : X → X → Prop} (hQ : IsPreference Q) (fs : Ω → X) {x : X} {ω : Ω}
    (h : StrictPart Q (fs ω) x) : payoffRank Q fs x + 1 ≤ payoffRank Q fs (fs ω) := by
  classical
  unfold payoffRank
  have : (Finset.univ.filter fun ω' => Q x (fs ω')) ⊂
      Finset.univ.filter fun ω' => Q (fs ω) (fs ω') := by
    refine Finset.ssubset_iff_of_subset (fun ω' hω' => ?_) |>.2 ⟨ω, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω' ⊢
      exact hQ.trans _ _ _ h.1 hω'
    · simpa using hQ.refl _
    · simpa using h.2
  exact_mod_cast Finset.card_lt_card this

/-- The stronger induction hypothesis in the proof of Theorem 8.7 (p. 124), without its unnecessary
finiteness: only a ranking `Q` of payoffs is used, and `f*` need only be strictly better than each
other act in some state. The prior can be taken with full support. -/
theorem claim_8_3_induction_hypothesis [Nonempty Ω] {Q : X → X → Prop} (hQ : IsPreference Q)
    {G : Set (Ω → X)} {gs : Ω → X} (h : ∀ g ∈ G \ {gs}, ∃ ω, StrictPart Q (gs ω) (g ω)) :
    ∃ (u : X → ℝ) (p : Ω → ℝ), p ∈ probSimplex Ω ∧ (∀ ω, 0 < p ω) ∧
      ∀ g ∈ G \ {gs}, seuValue u p g < seuValue u p gs := by
  obtain ⟨u, p, hp, hp0, -, hb⟩ := complete_class_core (N := Set.univ) Set.univ_nonempty
    (payoffRank Q gs) gs G fun g hg hne => by
      obtain ⟨ω, hω⟩ := h g ⟨hg, hne⟩
      exact ⟨ω, Set.mem_univ ω, payoffRank_strict hQ gs hω⟩
  refine ⟨u, p, hp, fun ω => lt_of_le_of_ne (hp.1 ω) (Ne.symm fun h0 => (hp0 ω).1 h0 trivial),
    fun g hg => (seuRel_represents u p).strict_iff.1 (hb g hg.1 hg.2)⟩

/-! ### Theorem 8.7 and the remark on p. 128 -/

variable [DecidableEq Ω] {R : (Ω → X) → (Ω → X) → Prop}

/-- The general form of Theorem 8.7 and of the remark on p. 128. Let `R` be a monotonic preference
for which `f*` is strictly better than all other acts of `F`, where `F` and the payoff set are
arbitrary, and let `w` be weakly increasing in the ranking of payoffs. Then there are `u` and `p`
whose expected utility makes `f*` the unique best act of `F`, has the same null states as `R`,
never reverses the ranking of constant acts, and is strict wherever `w` is. -/
theorem complete_class_general [Nonempty Ω] (hR : IsPreference R) (hm : MonotoneActs R)
    {F : Set (Ω → X)} {fs : Ω → X} (h : ∀ g ∈ F, g ≠ fs → StrictPart R fs g)
    {w : X → ℝ} (hw : ∀ x y, constRank R x y → w y ≤ w x) :
    ∃ (u : X → ℝ) (p : Ω → ℝ), p ∈ probSimplex Ω ∧
      (∀ g ∈ F, g ≠ fs → StrictPart (seuRel u p) fs g) ∧
      (∀ ω, NullState (seuRel u p) ω ↔ NullState R ω) ∧
      (∀ x y, constRank R x y → u y ≤ u x) ∧ ∀ x y, w y < w x → u y < u x := by
  classical
  have hQ := (constRank_isPreference hR)
  by_cases hN : ∃ ω, ¬ NullState R ω
  · obtain ⟨x₀, y₀, h₀⟩ := claim_8_3_exists_better_payoff hR hm hN.choose_spec
    let bit : X → ℝ := fun x => if constRank R x x₀ then 1 else 0
    have hbit : ∀ x y, constRank R x y → bit y ≤ bit x := by
      intro x y hxy
      simp only [bit]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (hQ.trans _ _ _ hxy h1) h2
      · exact zero_le_one
      · exact le_rfl
    let V : X → ℝ := fun x => payoffRank (constRank R) fs x + bit x + w x
    have hV : ∀ x y, constRank R x y → V y ≤ V x := fun x y hxy =>
      add_le_add (add_le_add (payoffRank_mono hQ fs hxy) (hbit x y hxy)) (hw x y hxy)
    obtain ⟨u, p, hp, hp0, hu, hb⟩ := complete_class_core (N := {ω | ¬ NullState R ω}) hN V fs F
      fun g hg hne => by
        obtain ⟨ω, hω, hs⟩ := claim_8_3_exists_better_state hR hm (h g hg hne)
        refine ⟨ω, hω, ?_⟩
        have h1 := payoffRank_strict hQ fs hs
        have h2 := hbit _ _ hs.1
        have h3 := hw _ _ hs.1
        simp only [V]
        linarith
    refine ⟨u, p, hp, hb, fun ω => ?_, fun x y hxy => (hu x y).2 (hV x y hxy), fun x y hxy => ?_⟩
    · rw [claim_8_3_seu_null_iff, hp0, or_iff_left]
      · simp
      · intro hc
        have h1 : V x₀ ≤ V y₀ := (hu y₀ x₀).1 (hc x₀ y₀).le
        have h2 := payoffRank_mono hQ fs h₀.1
        have h3 := hw _ _ h₀.1
        have h4 : bit x₀ = 1 := ite_eq_left (hQ.refl x₀)
        have h5 : bit y₀ = 0 := ite_eq_right h₀.2
        simp only [V] at h1
        linarith
    · rw [← not_le, hu, not_le]
      have hyx : constRank R x y := by
        by_contra hn
        exact absurd (hw y x ((hQ.complete x y).resolve_left hn)) (not_le.2 hxy)
      have h2 := payoffRank_mono hQ fs hyx
      have h3 := hbit _ _ hyx
      simp only [V]
      linarith
  · push Not at hN
    have hall := (claim_8_3_all_null_iff hR).1 hN
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    refine ⟨fun _ => 0, Pi.single ω₀ 1, single_mem_probSimplex ω₀,
      fun g hg hne => absurd (hall g fs) (h g hg hne).2,
      fun ω => iff_of_true ((claim_8_3_seu_null_iff ω).2 (Or.inr fun _ _ => rfl)) (hN ω),
      fun _ _ _ => le_rfl, fun x y hxy => absurd (hw y x (hall _ _)) (not_le.2 hxy)⟩

/-- **Theorem 8.7** (Börgers; Chambers-Echenique, p. 124). If a monotonic preference relation ranks
`f*` strictly above all other acts of the finite set `F`, then so does some subjective expected
utility preference. -/
theorem theorem_8_7 [Nonempty Ω] (hR : IsPreference R) (hm : MonotoneActs R) {F : Set (Ω → X)}
    (_hF : F.Finite) {fs : Ω → X} (_hfs : fs ∈ F) (h : ∀ g ∈ F \ {fs}, StrictPart R fs g) :
    ∃ R' : (Ω → X) → (Ω → X) → Prop, IsSEUPreference R' ∧ ∀ g ∈ F \ {fs}, StrictPart R' fs g := by
  obtain ⟨u, p, hp, hb, -⟩ := complete_class_general hR hm (F := F) (fs := fs)
    (fun g hg hne => h g ⟨hg, hne⟩) (w := fun _ => 0) fun _ _ _ => le_rfl
  exact ⟨_, ⟨u, p, hp, fun _ _ => Iff.rfl⟩, fun g hg => hb g hg.1 hg.2⟩

/-- Theorem 8.7 without finiteness of `F`. -/
theorem theorem_8_7_infinite [Nonempty Ω] (hR : IsPreference R) (hm : MonotoneActs R)
    {F : Set (Ω → X)} {fs : Ω → X} (h : ∀ g ∈ F \ {fs}, StrictPart R fs g) :
    ∃ R' : (Ω → X) → (Ω → X) → Prop, IsSEUPreference R' ∧ ∀ g ∈ F \ {fs}, StrictPart R' fs g := by
  obtain ⟨u, p, hp, hb, -⟩ := complete_class_general hR hm (F := F) (fs := fs)
    (fun g hg hne => h g ⟨hg, hne⟩) (w := fun _ => 0) fun _ _ _ => le_rfl
  exact ⟨_, ⟨u, p, hp, fun _ _ => Iff.rfl⟩, fun g hg => hb g hg.1 hg.2⟩

/-- **Reference to Theorem 8.7** (p. 128), null states: for arbitrary payoffs the expected utility
preference can be chosen with the same null states, and without reversing any comparison of
constant acts. -/
theorem claim_8_5_same_null_states [Nonempty Ω] (hR : IsPreference R) (hm : MonotoneActs R)
    {F : Set (Ω → X)} {fs : Ω → X} (h : ∀ g ∈ F \ {fs}, StrictPart R fs g) :
    ∃ R' : (Ω → X) → (Ω → X) → Prop, IsSEUPreference R' ∧ (∀ g ∈ F \ {fs}, StrictPart R' fs g) ∧
      (∀ ω, NullState R' ω ↔ NullState R ω) ∧ ∀ x y, constRank R x y → constRank R' x y := by
  obtain ⟨u, p, hp, hb, hn, hc, -⟩ := complete_class_general hR hm (F := F) (fs := fs)
    (fun g hg hne => h g ⟨hg, hne⟩) (w := fun _ => 0) fun _ _ _ => le_rfl
  exact ⟨_, ⟨u, p, hp, fun _ _ => Iff.rfl⟩, fun g hg => hb g hg.1 hg.2, hn,
    fun x y hxy => (seuRel_constRank hp x y).2 (hc x y hxy)⟩

/-- **Reference to Theorem 8.7** (p. 128), corrected: the expected utility preference can be chosen
with the same null states *and* the same ranking of constant acts iff that ranking has a utility
function. -/
theorem claim_8_5_same_constants_iff [Nonempty Ω] (hR : IsPreference R) (hm : MonotoneActs R)
    {F : Set (Ω → X)} {fs : Ω → X} (h : ∀ g ∈ F \ {fs}, StrictPart R fs g) :
    (∃ R' : (Ω → X) → (Ω → X) → Prop, IsSEUPreference R' ∧ (∀ g ∈ F \ {fs}, StrictPart R' fs g) ∧
      (∀ ω, NullState R' ω ↔ NullState R ω) ∧ ∀ x y, constRank R' x y ↔ constRank R x y) ↔
      ∃ v : X → ℝ, Represents v (constRank R) := by
  constructor
  · rintro ⟨R', ⟨u, p, hp, hu⟩, -, -, hc⟩
    refine ⟨u, fun x y => ?_⟩
    rw [← hc, constRank, hu]
    exact seuRel_constRank hp x y
  · rintro ⟨v, hv⟩
    obtain ⟨u, p, hp, hb, hn, hc, hs⟩ := complete_class_general hR hm (F := F) (fs := fs)
      (fun g hg hne => h g ⟨hg, hne⟩) (w := v) fun x y => (hv x y).1
    refine ⟨_, ⟨u, p, hp, fun _ _ => Iff.rfl⟩, fun g hg => hb g hg.1 hg.2, hn, fun x y => ?_⟩
    rw [seuRel_constRank hp x y]
    refine ⟨fun hu => ?_, hc x y⟩
    by_contra hxy
    have hyx := (constRank_isPreference hR).complete.strictPart_iff.2 hxy
    exact absurd hu (not_le.2 (hs y x (hv.strict_iff.1 hyx)))

/-- **Reference to Theorem 8.7** (p. 128) for a finite or countable set of payoffs, where it holds
as printed. -/
theorem claim_8_5_same_constants [Nonempty Ω] [Countable X] (hR : IsPreference R)
    (hm : MonotoneActs R) {F : Set (Ω → X)} {fs : Ω → X}
    (h : ∀ g ∈ F \ {fs}, StrictPart R fs g) :
    ∃ R' : (Ω → X) → (Ω → X) → Prop, IsSEUPreference R' ∧ (∀ g ∈ F \ {fs}, StrictPart R' fs g) ∧
      (∀ ω, NullState R' ω ↔ NullState R ω) ∧ ∀ x y, constRank R' x y ↔ constRank R x y :=
  (claim_8_5_same_constants_iff hR hm h).2 (theorem_1_1_countable (constRank_isPreference hR))

/-! ### What fails -/

/-- The lexicographic order of the plane has no utility function. -/
theorem lexOrder_no_utility : ¬ ∃ v : ℝ ×ₗ ℝ → ℝ, Represents v fun x y => y ≤ x := by
  rintro ⟨v, hv⟩
  have hlt : ∀ x y : ℝ ×ₗ ℝ, y < x → v y < v x := fun x y hxy =>
    hv.strict_iff.1 ((strictPart_ge x y).2 hxy)
  have hq : ∀ a : ℝ, ∃ q : ℚ, v (toLex (a, 0)) < q ∧ (q : ℝ) < v (toLex (a, 1)) := fun a =>
    exists_rat_btwn (hlt _ _ (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, zero_lt_one⟩)))
  choose q hq1 hq2 using hq
  have hmono : StrictMono q := by
    intro a b hab
    have h1 : v (toLex (a, 1)) < v (toLex (b, 0)) :=
      hlt _ _ (Prod.Lex.toLex_lt_toLex.2 (Or.inl hab))
    exact_mod_cast (hq2 a).trans (h1.trans (hq1 b))
  exact not_countable (α := ℝ) hmono.injective.countable

/-- For one state, the preference on acts that compares payoffs in a linear order. -/
def lexActs (f g : Unit → ℝ ×ₗ ℝ) : Prop := g () ≤ f ()

theorem lexActs_isPreference : IsPreference lexActs :=
  ⟨fun f g => le_total (g ()) (f ()), fun _ _ _ hfg hgh => le_trans hgh hfg⟩

theorem lexActs_monotone : MonotoneActs lexActs :=
  fun _ _ h => ⟨h (), fun ⟨_, _, hs⟩ => hs⟩

/-- The remark on p. 128 is false as printed when the payoff set is uncountable: for lexicographic
payoffs the ranking of constant acts is not that of any subjective expected utility preference,
although the preference is monotonic and `f*` is strictly best in a set of two acts. -/
theorem claim_8_5_same_constants_printed_false :
    ∃ (R : (Unit → ℝ ×ₗ ℝ) → (Unit → ℝ ×ₗ ℝ) → Prop) (F : Set (Unit → ℝ ×ₗ ℝ))
      (fs : Unit → ℝ ×ₗ ℝ), IsPreference R ∧ MonotoneActs R ∧ F.Finite ∧ fs ∈ F ∧
        (F \ {fs}).Nonempty ∧ (∀ g ∈ F \ {fs}, StrictPart R fs g) ∧
        ¬ ∃ R' : (Unit → ℝ ×ₗ ℝ) → (Unit → ℝ ×ₗ ℝ) → Prop, IsSEUPreference R' ∧
          ∀ x y, constRank R' x y ↔ constRank R x y := by
  have hlt : (toLex (0, 0) : ℝ ×ₗ ℝ) < toLex (1, 0) :=
    Prod.Lex.toLex_lt_toLex.2 (Or.inl zero_lt_one)
  refine ⟨lexActs, {fun _ => toLex (1, 0), fun _ => toLex (0, 0)}, fun _ => toLex (1, 0),
    lexActs_isPreference, lexActs_monotone, Set.toFinite _, Or.inl rfl,
    ⟨fun _ => toLex (0, 0), Or.inr rfl, fun h => hlt.ne (congrFun h ())⟩, ?_, ?_⟩
  · rintro g ⟨rfl | rfl, hg⟩
    · exact absurd rfl hg
    · exact ⟨hlt.le, not_le.2 hlt⟩
  · rintro ⟨R', ⟨u, p, hp, hu⟩, hc⟩
    refine lexOrder_no_utility ⟨u, fun x y => ?_⟩
    have h1 := hc x y
    rw [constRank, hu] at h1
    exact h1.symm.trans (seuRel_constRank hp x y)

/-- Theorem 8.7 needs a state: without states all its hypotheses can hold, but there is no
subjective expected utility preference at all. -/
theorem theorem_8_7_no_states : ∃ (R : (Empty → Bool) → (Empty → Bool) → Prop)
    (F : Set (Empty → Bool)) (fs : Empty → Bool), IsPreference R ∧ MonotoneActs R ∧ F.Finite ∧
      fs ∈ F ∧ (∀ g ∈ F \ {fs}, StrictPart R fs g) ∧
        ¬ ∃ R' : (Empty → Bool) → (Empty → Bool) → Prop, IsSEUPreference R' :=
  ⟨fun _ _ => True, Set.univ, fun e => e.elim, isPreference_true _, monotoneActs_total.1,
    Set.toFinite _, trivial, fun _ hg => absurd (Subsingleton.elim _ _) hg.2,
    fun ⟨_, h⟩ => claim_8_3_no_states _ h⟩

/-- In the last step of the proof (p. 125) the prior is said to be arbitrary. It must have full
support: for a constant `g*` and a prior that vanishes in the state where `g` is worse, no utility
function works. -/
theorem claim_8_3_arbitrary_prior_printed_false :
    ∃ (gs g : Bool → ℕ) (p : Bool → ℝ), (∀ ω ω', gs ω = gs ω') ∧ g true < gs true ∧
      p ∈ probSimplex Bool ∧ ∀ u : ℕ → ℝ, ¬ seuValue u p g < seuValue u p gs := by
  refine ⟨fun _ => 1, fun b => if b then 0 else 1, fun b => if b then 0 else 1,
    fun _ _ => rfl, by simp, ⟨fun b => by cases b <;> simp, by simp⟩, fun u => ?_⟩
  simp [seuValue]

/-- In the induction step (p. 125) large `δ` helps only if the prior `π*` on the states outside
`Ω*` has full support, which the induction hypothesis does not say. Here `g*` pays `0, 1, 1`, so
`Ω*` is the first state, `u*` is the identity, `π*` is concentrated on the second state, and `g`
pays `5, 5, -1`. The act `g` is worse than `X* = {0}` in the third state, but no `ε` and `δ` make
`g*` better than `g`. -/
theorem claim_8_3_zero_prior_printed_false (ε δ : ℝ) (_h0 : 0 < ε) (h1 : ε < 1) :
    ¬ seuValue (fun x : ℝ => if 0 ≤ x then x else x - δ) ![ε, (1 - ε) * 1, (1 - ε) * 0]
        ![5, 5, -1] <
      seuValue (fun x : ℝ => if 0 ≤ x then x else x - δ) ![ε, (1 - ε) * 1, (1 - ε) * 0]
        ![0, 1, 1] := by
  norm_num [seuValue, Fin.sum_univ_three]
  linarith

/-- A concrete case of Theorem 8.7 and the remark on p. 128: a monotonic preference on acts with
two states and three payoffs that is not an expected utility preference (`(1, 0) ≻ (0, 1)`, but
`(0, 2) ≻ (2, 0)`), and a choice from four acts. -/
theorem theorem_8_7_instance : ∃ (R : (Bool → Fin 3) → (Bool → Fin 3) → Prop)
    (F : Set (Bool → Fin 3)) (fs : Bool → Fin 3), IsPreference R ∧ MonotoneActs R ∧
      F.Finite ∧ fs ∈ F ∧ (F \ {fs}).Nonempty ∧ (∀ g ∈ F \ {fs}, StrictPart R fs g) ∧
      ¬ IsSEUPreference R := by
  let U : (Bool → Fin 3) → ℕ := fun f =>
    10 * min (f true).val (f false).val + 3 * ((f true).val + (f false).val) +
      (if f true = 1 ∧ f false = 0 then 1 else 0) + if f true = 0 ∧ f false = 2 then 1 else 0
  have hU : ∀ f g, (∀ ω, U (constAct Bool (g ω)) ≤ U (constAct Bool (f ω))) →
      U g ≤ U f ∧ ((∃ ω, U (constAct Bool (g ω)) < U (constAct Bool (f ω))) → U g < U f) := by
    decide
  refine ⟨fun f g => U g ≤ U f, {f | f = (fun _ => 1) ∨ f = (fun b => if b then 2 else 0) ∨
    f = (fun b => if b then 0 else 2) ∨ f = fun _ => 0}, fun _ => 1,
    ⟨fun f g => le_total _ _, fun _ _ _ h h' => le_trans h' h⟩, fun f g h => ?_, Set.toFinite _,
    Or.inl rfl, ⟨fun _ => 0, by simp, by simp [funext_iff]⟩, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hU f g h
    refine ⟨h1, fun ⟨ω, _, hs⟩ => ?_⟩
    have := h2 ⟨ω, not_le.1 hs.2⟩
    exact ⟨this.le, not_le.2 this⟩
  · rintro g ⟨rfl | rfl | rfl | rfl, hg⟩
    · exact absurd rfl hg
    all_goals exact ⟨by decide, by decide⟩
  · rintro ⟨u, p, hp, h⟩
    have key : ∀ f g, U g < U f → seuValue u p g < seuValue u p f :=
      fun f g hfg => not_le.1 fun hn => absurd ((h g f).2 hn) (not_le.2 hfg)
    have h1 := key (fun b => if b then 1 else 0) (fun b => if b then 0 else 1) (by decide)
    have h2 := key (fun b => if b then 0 else 2) (fun b => if b then 2 else 0) (by decide)
    have h3 := key (constAct Bool 1) (constAct Bool 0) (by decide)
    have h4 := key (constAct Bool 2) (constAct Bool 0) (by decide)
    rw [seuValue_constAct hp, seuValue_constAct hp] at h3 h4
    simp only [seuValue, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    have h5 : 0 < (u 1 - u 0) * (p true - p false) := by linarith
    have h6 : 0 < (u 2 - u 0) * (p false - p true) := by linarith
    have h7 := (pos_iff_pos_of_mul_pos h5).1 (sub_pos.2 h3)
    have h8 := (pos_iff_pos_of_mul_pos h6).1 (sub_pos.2 h4)
    linarith

end CE.Uncertainty
