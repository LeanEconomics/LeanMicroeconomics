/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.RobertsReduction
import BorgersRobertsHylland.RobertsCone
import BorgersRobertsHylland.RobertsDifferences

/-!
# Roberts' theorem

Börgers, Propositions 7.6 and 7.7 (pp. 135-136). The book cites Proposition 7.7 (Roberts, 1979)
without proof. It is proved here in the corrected form of `BorgersDominantDesign`, in which the
weights are nonnegative and not all zero and the maximum is over the range of the rule.

* `roberts_exists_weights`: a flexible rule on the unrestricted domain which satisfies PAD
  maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over its range. The set of alternatives may be infinite, but
  the range is then still finite (`roberts_range_finite`).
* `robertsStatement`, `robertsSurjectiveStatement`: the two statements which are hypotheses in
  `BorgersDominantDesign`.
* `proposition_7_7`, `proposition_7_6`, `proposition_7_6_influential`: the corrected propositions
  without the hypothesis that Roberts' theorem holds.
* `roberts_of_weaklyMonotone`, `roberts_of_implementable`: the theorem for rules which are weakly
  monotone in every type or implementable in dominant strategies.
* `proposition_7_7_two_alternatives_false`: with two alternatives the theorem fails, also for
  implementable rules.

## Proof

For different alternatives `a`, `b` in the range let `D(a, b)` be the set `forcingDiff u q a b` of
difference vectors. The set `S = D(a, b) + D(b, a)` satisfies the assumptions of
`robertsCone_exists_weights`, and for fixed `a` it does not depend on `b`. This gives the weights.
For a fixed alternative `a₀` the bias `F(b)` is the infimum of `∑ᵢ kᵢ βᵢ` over `β ∈ D(a₀, b)`.
-/

namespace Borgers.RobertsHylland

open DominantDesign (SatisfiesPAD UnrestrictedDomain IsFlexible IsAffineMaximizerOn weightedWelfare
  RobertsStatement RobertsSurjectiveStatement IsInfluential IsDSIC DSImplementable
  WeaklyMonotoneInEach affineTransfer sectionRule valueUtility)

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι]

/-! ## The bias -/

/-- If the weights `k` are positive on all loops through `a₀`, then there is a bias `F` with
`F(b) - F(a) ≤ ∑ᵢ kᵢ βᵢ` for all `β` in `forcingDiff u q a b`. -/
theorem roberts_exists_bias {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q) {a₀ : A} (ha₀ : a₀ ∈ Set.range q)
    {k : ι → ℝ} (hk : ∀ b, a₀ ≠ b → ∀ x ∈ loopDiff u q a₀ b, 0 < ∑ i, k i * x i) :
    ∃ F : A → ℝ, ∀ a b, a ≠ b → b ∈ Set.range q → ∀ β ∈ forcingDiff u q a b,
      F b - F a ≤ ∑ i, k i * β i := by
  classical
  let V : A → Set ℝ := fun b => (fun β : ι → ℝ => ∑ i, k i * β i) '' forcingDiff u q a₀ b
  have hloop : ∀ b, a₀ ≠ b → ∀ α ∈ forcingDiff u q a₀ b, ∀ β ∈ forcingDiff u q b a₀,
      -∑ i, k i * β i ≤ ∑ i, k i * α i := by
    intro b hb α hα β hβ
    have h := hk b hb _ ⟨α, hα, β, hβ, fun _ => rfl⟩
    simp only [mul_add, Finset.sum_add_distrib] at h
    linarith
  have hne : ∀ b, (V b).Nonempty := fun b => (forcingDiff_nonempty ha₀ b).image _
  have hbdd : ∀ b, a₀ ≠ b → b ∈ Set.range q → BddBelow (V b) := by
    intro b hb hbr
    obtain ⟨β, hβ⟩ := forcingDiff_nonempty (u := u) hbr a₀
    refine ⟨-∑ i, k i * β i, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    exact hloop b hb α hα β hβ
  refine ⟨fun b => if b = a₀ then 0 else sInf (V b), fun a b hab hb β hβ => ?_⟩
  by_cases ha : a = a₀
  · subst ha
    simp only [hab.symm, ↓reduceIte, sub_zero]
    exact csInf_le (hbdd b hab hb) ⟨β, hβ, rfl⟩
  · simp only [ha, ↓reduceIte]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_csInf (hne a) ?_
    rintro _ ⟨α, hα, rfl⟩
    rw [sub_le_iff_le_add]
    split_ifs with hb0
    · subst hb0
      linarith [hloop a (Ne.symm ha) α hα β hβ]
    · refine csInf_le (hbdd b (Ne.symm hb0) hb) ⟨fun i => α i + β i,
        forcingDiff_add hu hpad (Ne.symm ha) hab (Ne.symm hb0) hα hβ fun _ => rfl, ?_⟩
      simp only [mul_add, Finset.sum_add_distrib]

/-! ## The theorem -/

/-- **Roberts' theorem** (Börgers, Proposition 7.7, p. 136), from PAD to the maximisation. Let the
domain be unrestricted and let `q` be flexible and satisfy PAD. Then there are weights `kᵢ ≥ 0`, not
all zero, and a bias `F` such that `q θ` maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over the range of `q`,
for every `θ`. The set of alternatives need not be finite. -/
theorem roberts_exists_weights {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u)
    {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q) (hpad : SatisfiesPAD u q) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F := by
  obtain ⟨s, hs, hs3⟩ := Set.exists_subset_encard_eq hq
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.encard_eq_three.1 hs3
  have ha : a ∈ Set.range q := hs (by simp)
  have hb : b ∈ Set.range q := hs (by simp)
  have hc : c ∈ Set.range q := hs (by simp)
  obtain ⟨k, hk, hpos, hkS⟩ := robertsCone_exists_weights (S := loopDiff u q a b)
    (loopDiff_zero_notMem hu hpad hab) (fun _ hx _ hy => loopDiff_mono hx hy)
    (fun _ hx => loopDiff_exists_sub hx)
    (fun _ hx _ hy => loopDiff_add hu hpad hab hbc hac hc hx hy)
    fun _ hx _ hε => loopDiff_compl hu hpad hab ha hb hx hε
  obtain ⟨F, hF⟩ := roberts_exists_bias hu hpad ha (k := k) fun d hd x hx => by
    by_cases hdb : d = b
    · subst hdb
      exact hkS x hx
    · exact hkS x (loopDiff_subset hu hpad hd hdb hab hb hx)
  refine ⟨k, F, hk, hpos, fun θ d hd => ?_⟩
  by_cases hne : q θ = d
  · rw [hne]
  have hK : 0 < ∑ i, k i :=
    Finset.sum_pos' (fun i _ => hk i) (hpos.imp fun i hi => ⟨Finset.mem_univ i, hi⟩)
  have key : F d - F (q θ) ≤ ∑ i, k i * (u i (q θ) (θ i) - u i d (θ i)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := hF (q θ) d hne hd (fun i => u i (q θ) (θ i) - u i d (θ i) + ε / ∑ i, k i)
      ⟨_, ⟨θ, rfl, fun _ => rfl⟩, fun i => lt_add_of_pos_right _ (div_pos hε hK)⟩
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    rwa [mul_div_cancel₀ _ hK.ne'] at h
  have := DominantDesign.weightedWelfare_sub u k F θ (q θ) d
  linarith

/-- The corrected statement of Roberts' theorem, which is a hypothesis in `BorgersDominantDesign`,
holds for all utilities. -/
theorem robertsStatement (u : (i : ι) → A → Θ i → ℝ) : RobertsStatement u :=
  fun _ hu _ hq hpad => roberts_exists_weights hu hq hpad

omit [Fintype ι] in
/-- A surjective rule is flexible if there are at least three alternatives. -/
theorem isFlexible_of_surjective {q : ((i : ι) → Θ i) → A} (h3 : 3 ≤ ENat.card A)
    (hq : Function.Surjective q) : IsFlexible q := by
  unfold IsFlexible
  rwa [hq.range_eq, Set.encard_univ]

/-- **Roberts' theorem for surjective rules**: if every alternative is chosen for some types, then
the maximum is over all alternatives. The set of alternatives need not be finite. -/
theorem roberts_of_surjective {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u)
    (h3 : 3 ≤ ENat.card A) {q : ((i : ι) → Θ i) → A} (hq : Function.Surjective q)
    (hpad : SatisfiesPAD u q) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q Set.univ k F := by
  have h := roberts_exists_weights hu (isFlexible_of_surjective h3 hq) hpad
  rwa [hq.range_eq] at h

/-- The classical case of Roberts' theorem, in which the types are the utility functions on `B` and
every element of `B` is chosen for some types. -/
theorem robertsSurjectiveStatement (ι : Type*) [Fintype ι] (B : Type*) :
    RobertsSurjectiveStatement ι B :=
  fun _ h3 _ hq hpad => roberts_of_surjective
    (DominantDesign.valueUtility_unrestricted ι B) h3 hq hpad

/-! ## The number of alternatives -/

omit [Fintype ι] in
/-- **Finiteness of the range.** A flexible rule on the unrestricted domain which satisfies PAD
takes only finitely many values: for an infinite range there are utilities for which the weighted
criterion is unbounded, and it has no maximum. In Roberts' theorem the finiteness of the set of
alternatives is therefore not needed as an assumption. -/
theorem roberts_range_finite [Finite ι] {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u)
    {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q) (hpad : SatisfiesPAD u q) :
    (Set.range q).Finite := by
  have := Fintype.ofFinite ι
  by_contra hinf
  obtain ⟨k, F, hk, hpos, h⟩ := roberts_exists_weights hu hq hpad
  have hK : 0 < ∑ i, k i :=
    Finset.sum_pos' (fun i _ => hk i) (hpos.imp fun i hi => ⟨Finset.mem_univ i, hi⟩)
  let f : ℕ → A := fun n => Set.Infinite.natEmbedding _ hinf n
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Set.Infinite.natEmbedding _ hinf).injective
  have hfr : ∀ n, f n ∈ Set.range q := fun n => (Set.Infinite.natEmbedding _ hinf n).2
  choose θ hθ using fun i => hu i fun a =>
    (Function.extend f (fun n => (n : ℝ)) 0 a - F a) / ∑ i, k i
  have hW : ∀ n, weightedWelfare u k F θ (f n) = n := fun n => by
    simp only [weightedWelfare, hθ, hf.extend_apply, ← Finset.sum_mul]
    rw [mul_div_cancel₀ _ hK.ne']
    ring
  obtain ⟨n, hn⟩ := exists_nat_gt (weightedWelfare u k F θ (q θ))
  have := h θ (f n) (hfr n)
  rw [hW] at this
  linarith

omit [Fintype ι] in
/-- On the unrestricted domain over an infinite set of alternatives no surjective rule satisfies
PAD. -/
theorem roberts_infinite_not_surjective [Finite ι] [Infinite A]
    {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A}
    (hpad : SatisfiesPAD u q) : ¬ Function.Surjective q := by
  intro hq
  have h3 : 3 ≤ ENat.card A := by
    rw [ENat.card_eq_top_of_infinite]
    exact le_top
  have := roberts_range_finite hu (isFlexible_of_surjective h3 hq) hpad
  rw [hq.range_eq] at this
  exact Set.infinite_univ this

/-! ## Propositions 7.7 and 7.6 -/

/-- **Proposition 7.7** (Börgers, p. 136), corrected: Roberts' theorem as an equivalence. A flexible
rule on the unrestricted domain satisfies PAD if and only if there are weights `kᵢ ≥ 0`, not all
zero, and a bias `F` such that it maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over its range. The book
requires `kᵢ > 0` and the maximum over all alternatives, which is false
(`Borgers.DominantDesign.proposition_7_7_printed_false`). -/
theorem proposition_7_7 {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u)
    {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q) :
    SatisfiesPAD u q ↔ ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F :=
  ⟨roberts_exists_weights hu hq, fun ⟨_, _, hk, hpos, h⟩ =>
    DominantDesign.proposition_7_7_converse hk hpos h⟩

omit [Fintype ι] in
/-- **Proposition 7.6** (Börgers, p. 135), corrected. A flexible rule on the unrestricted domain is
implementable in dominant strategies if and only if it satisfies PAD and is weakly monotone in the
type of every agent who is not influential. The second condition is missing in the book, and it is
needed (`Borgers.DominantDesign.proposition_7_6_printed_false`). -/
theorem proposition_7_6 [Finite ι] [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q) :
    (∃ t, IsDSIC u q t) ↔ SatisfiesPAD u q ∧ ∀ i, ¬ IsInfluential u q i →
      ∀ θ, IncentiveCompatibility.WeaklyMonotone (u i) (sectionRule q i θ) := by
  have := Fintype.ofFinite ι
  constructor
  · intro h
    exact ⟨DominantDesign.claim_7_4_pad_necessary h,
      fun i _ => DominantDesign.DSImplementable.weaklyMonotoneInEach h i⟩
  · rintro ⟨hpad, hw⟩
    obtain ⟨k, F, hk, hpos, h⟩ := roberts_exists_weights hu hq hpad
    refine (DominantDesign.proposition_7_8_iff_unrestricted hu hk h).2 fun i hi =>
      hw i fun hinf => ?_
    exact (hinf.weight_pos hk hpos h).ne' hi

/-- **Proposition 7.6** (Börgers, p. 135) with its printed conclusion, if every agent is
influential: PAD suffices for implementability, all weights are positive, and the payments can be
taken from (7.2). -/
theorem proposition_7_6_influential [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q)
    (hpad : SatisfiesPAD u q) (hinf : ∀ i, IsInfluential u q i) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F ∧ IsDSIC u q (affineTransfer u q k F) := by
  obtain ⟨k, F, hk, hpos, h⟩ := roberts_exists_weights hu hq hpad
  have hk' : ∀ i, 0 < k i := fun i => (hinf i).weight_pos hk hpos h
  exact ⟨k, F, hk', h, DominantDesign.proposition_7_8 hk' h⟩

/-! ## Weak monotonicity and implementability in place of PAD -/

/-- Roberts' theorem for rules which are weakly monotone in the type of every agent; by Proposition
7.5 they satisfy PAD. -/
theorem roberts_of_weaklyMonotone [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q)
    (h : WeaklyMonotoneInEach u q) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F :=
  roberts_exists_weights hu hq (DominantDesign.proposition_7_5 h)

/-- Roberts' theorem for implementable rules: on the unrestricted domain every flexible rule which
is implementable in dominant strategies maximises a weighted utilitarian criterion with bias over
its range. -/
theorem roberts_of_implementable [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q)
    (h : DSImplementable u q) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F :=
  roberts_exists_weights hu hq (DominantDesign.claim_7_4_pad_necessary h)

/-! ## Two alternatives -/

/-- The unanimity rule for two agents and two alternatives: alternative `0` is chosen if both agents
strictly prefer it, and otherwise alternative `1`. -/
noncomputable def unanimityRule (θ : Fin 2 → Fin 2 → ℝ) : Fin 2 :=
  open Classical in if θ 0 1 < θ 0 0 ∧ θ 1 1 < θ 1 0 then 0 else 1

theorem unanimityRule_surjective : Function.Surjective unanimityRule := by
  intro a
  fin_cases a
  · exact ⟨fun _ => ![1, 0], by simp [unanimityRule]⟩
  · exact ⟨fun _ => ![0, 0], by simp [unanimityRule]⟩

/-- The unanimity rule is weakly monotone in the type of every agent. -/
theorem unanimityRule_weaklyMonotone :
    WeaklyMonotoneInEach (valueUtility (Fin 2) (Fin 2)) unanimityRule := by
  intro i θ x y
  fin_cases i <;>
  · simp only [sectionRule, unanimityRule, valueUtility, Function.update_apply]
    by_cases hx : x 1 < x 0 <;> by_cases hy : y 1 < y 0 <;> by_cases h0 : θ 0 1 < θ 0 0 <;>
      by_cases h1 : θ 1 1 < θ 1 0 <;> simp [hx, hy, h0, h1] <;> linarith

/-- **Proposition 7.7** (Börgers, p. 136) needs three alternatives in the range of the rule. With
two agents and two alternatives, the unanimity rule is surjective, satisfies PAD and is
implementable in dominant strategies, but it maximises no weighted criterion with nonnegative
weights that are not all zero. -/
theorem proposition_7_7_two_alternatives_false :
    ∃ q : (Fin 2 → Fin 2 → ℝ) → Fin 2, Function.Surjective q ∧
      SatisfiesPAD (valueUtility (Fin 2) (Fin 2)) q ∧
      DSImplementable (valueUtility (Fin 2) (Fin 2)) q ∧
      ∀ (k : Fin 2 → ℝ) (F : Fin 2 → ℝ), (∀ i, 0 ≤ k i) → (∃ i, 0 < k i) →
        ¬ IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 2)) q Set.univ k F := by
  refine ⟨unanimityRule, unanimityRule_surjective,
    DominantDesign.proposition_7_5 unanimityRule_weaklyMonotone,
    (DominantDesign.dsImplementable_iff_weaklyMonotoneInEach
      (DominantDesign.valueUtility_unrestricted _ _) _).2 unanimityRule_weaklyMonotone, ?_⟩
  rintro k F hk ⟨i₀, hi₀⟩ h
  -- agent `i₀` gains `M` from alternative `0` and the other agent is indifferent
  let M : ℝ := (|F 1 - F 0| + 1) / k i₀
  have hM : k i₀ * M = |F 1 - F 0| + 1 := by simp only [M]; field_simp
  have hF := le_abs_self (F 1 - F 0)
  let θ : Fin 2 → Fin 2 → ℝ := fun i a => if i = i₀ ∧ a = 0 then M else 0
  have hq : unanimityRule θ = 1 := by
    fin_cases i₀ <;> simp [unanimityRule, θ]
  have h1 := h θ 0 (Set.mem_univ _)
  rw [hq] at h1
  have e0 : weightedWelfare (valueUtility (Fin 2) (Fin 2)) k F θ 0 = k i₀ * M + F 0 := by
    fin_cases i₀ <;> simp [weightedWelfare, valueUtility, θ]
  have e1 : weightedWelfare (valueUtility (Fin 2) (Fin 2)) k F θ 1 = F 1 := by
    simp [weightedWelfare, valueUtility, θ]
  rw [e0, e1, hM] at h1
  linarith

/-! ## An instance -/

/-- An instance of the hypotheses of Roberts' theorem and of the corrected Propositions 7.6 and 7.7,
with two agents, three alternatives and the unrestricted domain. The first rule maximises the sum of
the utilities; all agents are influential, it has a representation with positive weights and it is
implementable with the payments (7.2). The second rule is a dictatorship; it has a representation
with nonnegative weights, but it is not implementable. -/
theorem proposition_7_7_instance :
    (∃ q : (Fin 2 → Fin 3 → ℝ) → Fin 3, Function.Surjective q ∧
      SatisfiesPAD (valueUtility (Fin 2) (Fin 3)) q ∧
      ∃ (k : Fin 2 → ℝ) (F : Fin 3 → ℝ), (∀ i, 0 < k i) ∧
        IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 3)) q Set.univ k F ∧
        IsDSIC (valueUtility (Fin 2) (Fin 3)) q
          (affineTransfer (valueUtility (Fin 2) (Fin 3)) q k F)) ∧
    ∃ q : (Fin 2 → Fin 3 → ℝ) → Fin 3, Function.Surjective q ∧
      SatisfiesPAD (valueUtility (Fin 2) (Fin 3)) q ∧
      (∃ (k : Fin 2 → ℝ) (F : Fin 3 → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
        IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 3)) q Set.univ k F) ∧
      ¬ DSImplementable (valueUtility (Fin 2) (Fin 3)) q := by
  have hu := DominantDesign.valueUtility_unrestricted (Fin 2) (Fin 3)
  have hrange : ∀ q : (Fin 2 → Fin 3 → ℝ) → Fin 3, IsFlexible q → Function.Surjective q := by
    intro q hq
    rw [← Set.range_eq_univ]
    refine Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) (Set.subset_univ _) ?_
    have h3 : 3 ≤ (Set.range q).encard := hq
    rw [Set.encard_univ]
    simpa using h3
  constructor
  · obtain ⟨q, -, hq, hpad, -, hinf, -⟩ := DominantDesign.proposition_7_6_instance
    obtain ⟨k, F, hk, h, ht⟩ := proposition_7_6_influential hu hq hpad hinf
    rw [(hrange q hq).range_eq] at h
    exact ⟨q, hrange q hq, hpad, k, F, hk, h, ht⟩
  · obtain ⟨q, hq, hpad, hnot⟩ := DominantDesign.claim_7_4_pad_weaker
    have h := roberts_exists_weights hu hq hpad
    rw [(hrange q hq).range_eq] at h
    exact ⟨q, hrange q hq, hpad, h, fun hi =>
      hnot (DominantDesign.DSImplementable.weaklyMonotoneInEach hi)⟩

end Borgers.RobertsHylland
