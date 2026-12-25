/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiCitedResults.ActChoice

/-!
# Lexicographic choice over acts

A deterministic choice rule over acts that satisfies all axioms of Theorem 5.18 of Strzalecki,
*Stochastic Choice Theory* (p. 76), with Mixture Continuity, and that agrees with a given Bernoulli
utility on constant acts (`exists_tieBreaker`). It is used to break ties, and it shows that the
axioms are consistent.

The rule maximizes a finite list of linear functionals lexicographically. The first functionals
compare the averages over the states of a lexicographic order of lotteries, whose first criterion is
the given utility; the last ones are the probabilities of all prizes in all states, so that there is
no indifference.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

/-! ### Lexicographic comparison by linear functionals -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `x` is **lexicographically smaller** than `y` for a list of linear functionals. -/
def LexLT : List (E →ₗ[ℝ] ℝ) → E → E → Prop
  | [], _, _ => False
  | l :: L, x, y => l x < l y ∨ (l x = l y ∧ LexLT L x y)

theorem lexLT_irrefl (L : List (E →ₗ[ℝ] ℝ)) (x : E) : ¬ LexLT L x x := by
  induction L with
  | nil => exact id
  | cons l L ih => exact fun h => h.elim (lt_irrefl _) fun h => ih h.2

theorem lexLT_asymm {L : List (E →ₗ[ℝ] ℝ)} {x y : E} (h : LexLT L x y) : ¬ LexLT L y x := by
  induction L with
  | nil => exact h.elim
  | cons l L ih =>
    rintro (h' | h')
    · rcases h with h | h
      exacts [lt_asymm h h', h'.ne h.1.symm]
    · rcases h with h | h
      exacts [h.ne h'.1.symm, ih h.2 h'.2]

theorem lexLT_total (L : List (E →ₗ[ℝ] ℝ)) (x y : E) :
    (∀ l ∈ L, l x = l y) ∨ LexLT L x y ∨ LexLT L y x := by
  induction L with
  | nil => exact Or.inl (by simp)
  | cons l L ih =>
    rcases lt_trichotomy (l x) (l y) with h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · rcases ih with ih | ih | ih
      · exact Or.inl (by simpa [h] using ih)
      · exact Or.inr (Or.inl (Or.inr ⟨h, ih⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, ih⟩))
    · exact Or.inr (Or.inr (Or.inl h))

theorem lexLT_append {L : List (E →ₗ[ℝ] ℝ)} (L' : List (E →ₗ[ℝ] ℝ)) {x y : E}
    (h : LexLT L x y) : LexLT (L ++ L') x y := by
  induction L with
  | nil => exact h.elim
  | cons l L ih => exact h.imp id fun h => ⟨h.1, ih h.2⟩

/-- Lexicographic comparisons can be added with nonnegative weights. -/
theorem lexLT_combination {L : List (E →ₗ[ℝ] ℝ)} {x y x' y' : E} {a b : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (h : LexLT L x y) (h' : x' = y' ∨ LexLT L x' y') :
    LexLT L (a • x + b • x') (a • y + b • y') := by
  induction L generalizing x' y' with
  | nil => exact h.elim
  | cons l L ih =>
    have hle : l x' ≤ l y' := by
      rcases h' with h' | h' | h'
      exacts [h' ▸ le_rfl, h'.le, h'.1.le]
    simp only [LexLT, map_add, map_smul, smul_eq_mul]
    rcases h with h | h
    · exact Or.inl (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
        (mul_le_mul_of_nonneg_left hle hb))
    · rcases (mul_le_mul_of_nonneg_left hle hb).lt_or_eq with h1 | h1
      · exact Or.inl (by rw [h.1]; linarith)
      · refine Or.inr ⟨by rw [h.1, h1], ?_⟩
        rcases h' with h' | h' | h'
        · exact ih h.2 (Or.inl h')
        · rcases hb.eq_or_lt with hb0 | hb0
          · have := ih (x' := y') h.2 (Or.inl rfl)
            simp only [← hb0, zero_smul, add_zero] at this ⊢
            exact this
          · exact absurd h1 (mul_lt_mul_of_pos_left h' hb0).ne
        · exact ih h.2 (Or.inr h'.2)

/-- Every nonempty finite set has a lexicographic maximum. -/
theorem exists_lexMax {X : Type*} (e : X → E) (L : List (E →ₗ[ℝ] ℝ)) {A : Finset X}
    (hA : A.Nonempty) : ∃ x ∈ A, ∀ y ∈ A, ¬ LexLT L (e x) (e y) := by
  classical
  induction L generalizing A with
  | nil => exact hA.imp fun x hx => ⟨hx, fun _ _ => id⟩
  | cons l L ih =>
    obtain ⟨m, hm, hmax⟩ := A.exists_max_image (fun x => l (e x)) hA
    obtain ⟨x, hx, h⟩ := ih (A := A.filter fun x => l (e x) = l (e m))
      ⟨m, Finset.mem_filter.2 ⟨hm, rfl⟩⟩
    obtain ⟨hxA, hxm⟩ := Finset.mem_filter.1 hx
    refine ⟨x, hxA, fun y hy => ?_⟩
    rintro (h1 | h1)
    · exact absurd (hmax y hy) (not_le.2 (hxm ▸ h1))
    · exact h y (Finset.mem_filter.2 ⟨hy, h1.1.symm.trans hxm⟩) h1.2

/-! ### Choice rules -/

variable {S Z : Type*}

/-- The list `L` distinguishes all acts. -/
def Separates (L : List ((S → Z →₀ ℝ) →ₗ[ℝ] ℝ)) : Prop :=
  ∀ f g : Act S Z, (∀ l ∈ L, l (actVec f) = l (actVec g)) → f = g

/-- `f` is the lexicographic maximum of the menu `A`. -/
def IsLexBest (L : List ((S → Z →₀ ℝ) →ₗ[ℝ] ℝ)) (A : Finset (Act S Z)) (f : Act S Z) : Prop :=
  f ∈ A ∧ ∀ g ∈ A, g ≠ f → LexLT L (actVec g) (actVec f)

variable {L : List ((S → Z →₀ ℝ) →ₗ[ℝ] ℝ)}

theorem Separates.total (hL : Separates L) {f g : Act S Z} (h : f ≠ g) :
    LexLT L (actVec f) (actVec g) ∨ LexLT L (actVec g) (actVec f) :=
  (lexLT_total L _ _).resolve_left fun h' => h (hL f g h')

theorem Separates.exists_best (hL : Separates L) {A : Finset (Act S Z)} (hA : A.Nonempty) :
    ∃ f, IsLexBest L A f := by
  obtain ⟨f, hf, h⟩ := exists_lexMax actVec L hA
  exact ⟨f, hf, fun g hg hne => (hL.total hne).resolve_right (h g hg)⟩

theorem IsLexBest.unique {A : Finset (Act S Z)} {f g : Act S Z} (hf : IsLexBest L A f)
    (hg : IsLexBest L A g) : f = g := by
  by_contra h
  exact lexLT_asymm (hf.2 g hg.1 (Ne.symm h)) (hg.2 f hf.1 h)

open Classical in
/-- The stochastic choice function that chooses the lexicographic maximum for sure. -/
noncomputable def lexSCF (hL : Separates L) : SCF (Act S Z) where
  P A f := if IsLexBest L A f then 1 else 0
  nonneg A f := by split_ifs <;> norm_num
  eq_zero A f hf := ite_eq_right fun h => hf h.1
  sum_eq_one A hA := by
    obtain ⟨f, hf⟩ := hL.exists_best hA
    rw [Finset.sum_eq_single_of_mem f hf.1 fun g _ hne => ite_eq_right fun h => hne (h.unique hf),
      ite_eq_left hf]

theorem lexSCF_one (hL : Separates L) {A : Finset (Act S Z)} {f : Act S Z}
    (h : IsLexBest L A f) : (lexSCF hL).P A f = 1 := by
  classical
  exact ite_eq_left h

theorem lexSCF_zero (hL : Separates L) {A : Finset (Act S Z)} {f : Act S Z}
    (h : ¬ IsLexBest L A f) : (lexSCF hL).P A f = 0 := by
  classical
  exact ite_eq_right h

theorem isLexBest_of_one (hL : Separates L) {A : Finset (Act S Z)} {f : Act S Z}
    (h : (lexSCF hL).P A f = 1) : IsLexBest L A f := by
  by_contra h'
  rw [lexSCF_zero hL h'] at h
  exact zero_ne_one h

theorem lexSCF_regularity (hL : Separates L) : Regularity (lexSCF hL) := by
  intro A B hAB f hf
  by_cases h : IsLexBest L B f
  · rw [lexSCF_one hL h, lexSCF_one hL (A := A) ⟨hf, fun g hg => h.2 g (hAB hg)⟩]
  · rw [lexSCF_zero hL h]
    exact (lexSCF hL).nonneg _ _

/-- The mixture of two lexicographic maxima is the lexicographic maximum of the mixture. -/
theorem IsLexBest.mix {A B : Finset (Act S Z)} {f g : Act S Z} (hf : IsLexBest L A f)
    (hg : IsLexBest L B g) (a : unitInterval) :
    IsLexBest L (mixActMenus a A B) (mixAct a f g) := by
  refine ⟨mixAct_mem a hf.1 hg.1, fun h hh hne => ?_⟩
  obtain ⟨f', hf', g', hg', rfl⟩ := mem_mixActMenus.1 hh
  have h1 : actVec f' = actVec f ∨ LexLT L (actVec f') (actVec f) := by
    by_cases h : f' = f
    exacts [Or.inl (by rw [h]), Or.inr (hf.2 f' hf' h)]
  have h2 : actVec g' = actVec g ∨ LexLT L (actVec g') (actVec g) := by
    by_cases h : g' = g
    exacts [Or.inl (by rw [h]), Or.inr (hg.2 g' hg' h)]
  have h3 : actVec (mixAct a f' g') ≠ actVec (mixAct a f g) := fun h => hne (actVec_injective h)
  rw [actVec_mix, actVec_mix] at h3 ⊢
  have ha : (0 : ℝ) ≤ a := a.2.1
  have hb : (0 : ℝ) ≤ 1 - a := sub_nonneg.2 a.2.2
  by_cases h4 : LexLT L (actVec f') (actVec f) ∧ 0 < (a : ℝ)
  · exact lexLT_combination h4.2 hb h4.1 h2
  by_cases h5 : LexLT L (actVec g') (actVec g) ∧ 0 < 1 - (a : ℝ)
  · rw [add_comm, add_comm ((a : ℝ) • actVec f)]
    exact lexLT_combination h5.2 ha h5.1 h1
  refine absurd ?_ h3
  have h6 : (a : ℝ) • actVec f' = (a : ℝ) • actVec f := by
    rcases h1 with h1 | h1
    · rw [h1]
    · rw [le_antisymm (not_lt.1 fun h => h4 ⟨h1, h⟩) ha, zero_smul, zero_smul]
  have h7 : (1 - (a : ℝ)) • actVec g' = (1 - (a : ℝ)) • actVec g := by
    rcases h2 with h2 | h2
    · rw [h2]
    · rw [le_antisymm (not_lt.1 fun h => h5 ⟨h2, h⟩) hb, zero_smul, zero_smul]
  rw [h6, h7]

theorem lexSCF_linearity (hL : Separates L) : ActLinearity (lexSCF hL) := by
  intro a h0 _ A f hf h
  have hh : IsLexBest L {h} h := ⟨Finset.mem_singleton_self h, fun g hg hne =>
    absurd (Finset.mem_singleton.1 hg) hne⟩
  by_cases h1 : IsLexBest L A f
  · rw [lexSCF_one hL h1, lexSCF_one hL (h1.mix hh a)]
  · rw [lexSCF_zero hL h1, lexSCF_zero hL fun h2 => h1 ?_]
    obtain ⟨g, hg⟩ := hL.exists_best ⟨f, hf⟩
    have := mixAct_left_injective h0 (h2.unique (hg.mix hh a))
    rwa [this]

theorem lexSCF_extremeness (hL : Separates L) : ActExtremeness (lexSCF hL) := by
  refine (actExtremeness_iff _).2 fun A f _ hne => lexSCF_zero hL fun h => hne ⟨h.1, fun hc => ?_⟩
  have h1 : convexHull ℝ (actVec '' {g : Act S Z | g ∈ A ∧ g ≠ f}) ⊆
      {x | LexLT L x (actVec f)} := by
    refine convexHull_min ?_ fun x hx y hy a b ha hb hab => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact h.2 g hg.1 hg.2
    · have e : actVec f = a • actVec f + b • actVec f :=
        (Convex.combo_self hab _).symm
      change LexLT L _ _
      rw [e]
      rcases ha.eq_or_lt with h0 | h0
      · have hb1 : b = 1 := by linarith
        rw [← h0, hb1, zero_smul, zero_add, one_smul, zero_smul, zero_add, one_smul]
        exact hy
      · exact lexLT_combination h0 hb hx (Or.inr hy)
  exact lexLT_irrefl L _ (h1 hc)

theorem lexSCF_expect [Fintype Z] (hL : Separates L) {A : Finset (Act S Z)} {f : Act S Z}
    (h : IsLexBest L A f) (φ : (S → ProbVector Z) → ℝ) :
    actExpect (lexSCF hL) A φ = φ (actPoint f) := by
  rw [actExpect, Finset.sum_eq_single_of_mem f h.1 fun g _ hne => by
    rw [lexSCF_zero hL fun h' => hne (h'.unique h), zero_mul], lexSCF_one hL h, one_mul]

theorem lexSCF_mixtureContinuity [Fintype Z] (hL : Separates L) :
    ActMixtureContinuity (lexSCF hL) := by
  intro A B hA hB φ hφ
  obtain ⟨f, hf⟩ := hL.exists_best hA
  obtain ⟨g, hg⟩ := hL.exists_best hB
  simp only [fun a : unitInterval => lexSCF_expect hL (hf.mix hg a) φ]
  exact hφ.comp (continuous_actPoint_mix f g)

theorem lexSCF_tastes (hL : Separates L) : DeterministicTastes (lexSCF hL) := by
  intro A hA _
  obtain ⟨f, hf⟩ := hL.exists_best hA
  exact ⟨f, hf.1, lexSCF_one hL hf⟩

/-! ### The list of functionals -/

variable [Fintype S]

/-- The sum over the states of a linear functional of lotteries. -/
noncomputable def stateSum (k : (Z →₀ ℝ) →ₗ[ℝ] ℝ) : (S → Z →₀ ℝ) →ₗ[ℝ] ℝ :=
  ∑ s, k.comp (LinearMap.proj s)

theorem stateSum_apply (k : (Z →₀ ℝ) →ₗ[ℝ] ℝ) (x : S → Z →₀ ℝ) :
    stateSum k x = ∑ s, k (x s) := by
  simp [stateSum]

/-- If `x` is lexicographically not larger than `y` in every state and `x ≠ y`, then `x` is
lexicographically smaller for the sums over the states. -/
theorem lexLT_of_states (K : List ((Z →₀ ℝ) →ₗ[ℝ] ℝ)) {x y : S → Z →₀ ℝ} (hne : x ≠ y)
    (h : ∀ s, x s = y s ∨ LexLT K (x s) (y s)) : LexLT (K.map stateSum) x y := by
  induction K with
  | nil => exact hne (funext fun s => (h s).resolve_right id)
  | cons k K ih =>
    have hle : ∀ s, k (x s) ≤ k (y s) := fun s => by
      rcases h s with h | h | h
      exacts [h ▸ le_rfl, h.le, h.1.le]
    simp only [List.map_cons, LexLT, stateSum_apply]
    by_cases hlt : ∃ s, k (x s) < k (y s)
    · obtain ⟨s, hs⟩ := hlt
      exact Or.inl (Finset.sum_lt_sum (fun s _ => hle s) ⟨s, Finset.mem_univ s, hs⟩)
    · have he : ∀ s, k (x s) = k (y s) := fun s =>
        le_antisymm (hle s) (not_lt.1 fun h => hlt ⟨s, h⟩)
      refine Or.inr ⟨Finset.sum_congr rfl fun s _ => he s, ih fun s => ?_⟩
      rcases h s with h | h | h
      exacts [Or.inl h, absurd (he s) h.ne, Or.inr h.2]

variable [Fintype Z]

/-- Lotteries are compared first by the utility `v`, then by the probabilities of the prizes. -/
noncomputable def prizeList (v : Z → ℝ) : List ((Z →₀ ℝ) →ₗ[ℝ] ℝ) :=
  Finsupp.linearCombination ℝ v :: (Finset.univ : Finset Z).toList.map fun z => Finsupp.lapply z

/-- Acts are compared first by the sums over the states of `prizeList v`, then by all
probabilities. -/
noncomputable def actList (S : Type*) [Fintype S] (v : Z → ℝ) : List ((S → Z →₀ ℝ) →ₗ[ℝ] ℝ) :=
  (prizeList v).map stateSum ++ (Finset.univ : Finset (S × Z)).toList.map fun i =>
    (Finsupp.lapply i.2).comp (LinearMap.proj i.1)

theorem separates_actList (v : Z → ℝ) : Separates (actList S v) := by
  intro f g h
  refine funext fun s => lottery_ext fun z => ?_
  exact h ((Finsupp.lapply z).comp (LinearMap.proj s)) (List.mem_append_right _
    (List.mem_map.2 ⟨(s, z), by simp, rfl⟩))

theorem prizeList_total (v : Z → ℝ) {p q : Lottery Z} (h : p ≠ q) :
    LexLT (prizeList v) p.weights q.weights ∨ LexLT (prizeList v) q.weights p.weights := by
  refine (lexLT_total _ _ _).resolve_left fun h' => h (lottery_ext fun z => ?_)
  exact h' (Finsupp.lapply z) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨z, by simp, rfl⟩))

theorem actList_of_states (v : Z → ℝ) {f g : Act S Z} (hne : f ≠ g)
    (h : ∀ s, f s = g s ∨ LexLT (prizeList v) (f s).weights (g s).weights) :
    LexLT (actList S v) (actVec f) (actVec g) :=
  lexLT_append _ (lexLT_of_states _ (fun e => hne (actVec_injective e)) fun s =>
    (h s).imp (fun e => by simp only [actVec, e]) id)

theorem lexSCF_dominance (v : Z → ℝ) : StateDominance (lexSCF (separates_actList (S := S) v)) := by
  intro A f hf h
  refine lexSCF_one _ ⟨hf, fun g hg hne => actList_of_states v hne fun s => ?_⟩
  by_cases he : g s = f s
  · exact Or.inl he
  right
  refine (prizeList_total v he).resolve_right fun h1 => ?_
  have : Nonempty S := ⟨s⟩
  have hne' : constAct S (g s) ≠ constAct S (f s) := constAct_injective.ne he
  have h2 := (isLexBest_of_one _ (h s)).2 _ (constMenu_mem hg s) hne'
  exact lexLT_asymm h2 (actList_of_states v hne'.symm fun _ => Or.inr h1)

/-- `τ` is a **tie-breaker** for the utility `v`, our convention: it satisfies the axioms of Theorem
5.18 with Mixture Continuity, and among constant acts it never chooses one with a lower utility
`v`. -/
structure IsTieBreaker (v : Z → ℝ) (τ : SCF (Act S Z)) : Prop where
  axioms : LuAxioms τ
  respects : ∀ p q : Lottery Z, EU v q < EU v p → ∀ A : Finset (Act S Z),
    constAct S p ∈ A → constAct S q ∈ A → τ.P A (constAct S q) = 0

omit [Fintype S] in
/-- **Tie-breakers exist** for every utility: a lexicographic rule. In particular the axioms of
Theorem 5.18, with Mixture Continuity, are consistent for every finite set of prizes. -/
theorem exists_tieBreaker [Finite S] [Nonempty S] (v : Z → ℝ) :
    ∃ τ : SCF (Act S Z), IsTieBreaker v τ := by
  have := Fintype.ofFinite S
  have hL := separates_actList (S := S) v
  refine ⟨lexSCF hL, ⟨lexSCF_regularity hL, lexSCF_linearity hL, lexSCF_extremeness hL,
    lexSCF_mixtureContinuity hL, lexSCF_dominance v, lexSCF_tastes hL⟩, ?_⟩
  intro p q hpq A hp hq
  have hne : constAct S q ≠ constAct S p := constAct_injective.ne fun e => hpq.ne (by rw [e])
  refine lexSCF_zero hL fun h => lexLT_asymm (h.2 _ hp hne.symm) ?_
  exact actList_of_states v hne fun _ => Or.inr (Or.inl hpq)

end Strzalecki.CitedResults
