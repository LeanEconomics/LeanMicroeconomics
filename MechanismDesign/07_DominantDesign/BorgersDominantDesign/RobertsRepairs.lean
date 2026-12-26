/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.PositiveAssociation
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Finite.Lattice

/-!
# Roberts' theorem: the printed statements and their repair

Börgers, Propositions 7.6 and 7.7 (pp. 135-136).

* `dictatorRule`: agent `0` chooses from a set `B` of alternatives and his ties are broken against
  agent `1`. It satisfies PAD, is flexible if `B` has three elements, and is not implementable.
* `proposition_7_6_printed_false`, `proposition_7_7_printed_false`: hence both propositions are
  false as printed. The weights cannot all be positive (`proposition_7_7_positive_weights_false`),
  and the maximum has to be taken over the range of the rule (`proposition_7_7_range_needed`).
* `proposition_7_6`: the corrected Proposition 7.6, for utilities for which Roberts' theorem in its
  corrected form `RobertsStatement` holds. A flexible rule is implementable if and only if it
  satisfies PAD and is weakly monotone in the type of every agent who is not influential.
* `proposition_7_6_influential`: PAD suffices if every agent is influential.

Agent `i` is influential (`IsInfluential`) if a change of the types can overturn the decision for
`a` in favour of `b` although all other agents move in favour of `a` against `b`. For affine
maximisers on the unrestricted domain this means that the weight of `i` is positive
(`isInfluential_iff`).
-/

namespace Borgers.DominantDesign

/-! ## Influential agents -/

variable {ι A : Type*} {Θ : ι → Type*}

/-- Agent `i` is influential for the rule `q`: there are type vectors `θ` and `θ'` with different
decisions `a = q θ` and `b = q θ'`, although for every other agent the utility difference between
`a` and `b` is strictly larger at `θ'` than at `θ`. Only agent `i` can be the cause of the
change. -/
def IsInfluential (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (i : ι) : Prop :=
  ∃ θ θ', q θ' ≠ q θ ∧ ∀ j, j ≠ i →
    u j (q θ) (θ j) - u j (q θ') (θ j) < u j (q θ) (θ' j) - u j (q θ') (θ' j)

/-- In every representation of the rule as an affine maximiser over its range, an influential agent
has a positive weight. -/
theorem IsInfluential.weight_pos [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {i : ι} (hi : IsInfluential u q i) {k : ι → ℝ} {F : A → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hpos : ∃ i, 0 < k i)
    (h : IsAffineMaximizerOn u q (Set.range q) k F) : 0 < k i := by
  obtain ⟨θ, θ', -, hd⟩ := hi
  by_contra hki
  have hki : k i = 0 := le_antisymm (not_lt.1 hki) (hk i)
  have h1 := h θ (q θ') ⟨θ', rfl⟩
  have h2 := h θ' (q θ) ⟨θ, rfl⟩
  have e1 := weightedWelfare_sub u k F θ (q θ) (q θ')
  have e2 := weightedWelfare_sub u k F θ' (q θ) (q θ')
  obtain ⟨i₀, hi₀⟩ := hpos
  have hne : i₀ ≠ i := by
    rintro rfl
    exact hi₀.ne' hki
  have h3 : ∑ j, k j * (u j (q θ) (θ j) - u j (q θ') (θ j)) <
      ∑ j, k j * (u j (q θ) (θ' j) - u j (q θ') (θ' j)) := by
    refine Finset.sum_lt_sum (fun j _ => ?_)
      ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hd i₀ hne) hi₀⟩
    by_cases hj : j = i
    · subst hj; simp [hki]
    · exact mul_le_mul_of_nonneg_left (hd j hj).le (hk j)
  linarith

/-- On the unrestricted domain with finitely many alternatives, an agent with positive weight is
influential, provided that the rule is not constant. -/
theorem isInfluential_of_weight_pos [Finite A] [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} {i : ι} {k : ι → ℝ} {F : A → ℝ}
    (h : IsAffineMaximizerOn u q (Set.range q) k F) (hi : 0 < k i) {θ : (i : ι) → Θ i} {b : A}
    (hb : b ∈ Set.range q) (hne : b ≠ q θ) : IsInfluential u q i := by
  classical
  -- the other agents move by one unit in favour of `q θ`, agent `i` moves by `M` in favour of `b`
  let w : ι → A → ℝ := fun j c => u j c (θ j) + if c = q θ then 1 else 0
  let G : A → ℝ := fun c => ∑ j ∈ Finset.univ.erase i, k j * w j c + F c
  obtain ⟨C, hC⟩ := (Set.finite_range fun c => G c - G b).bddAbove
  have hC' : ∀ c, G c - G b ≤ C := fun c => hC ⟨c, rfl⟩
  let M : ℝ := (C + 1) / k i
  have hM : k i * M = C + 1 := by simp only [M]; field_simp
  choose θ' hθ' using fun j => hu j (if j = i then fun c => if c = b then M else 0 else w j)
  have hW : ∀ c, weightedWelfare u k F θ' c = (k i * if c = b then M else 0) + G c := by
    intro c
    rw [weightedWelfare, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hθ' i c]
    have : ∑ j ∈ Finset.univ.erase i, k j * u j c (θ' j) =
        ∑ j ∈ Finset.univ.erase i, k j * w j c :=
      Finset.sum_congr rfl fun j hj => by simp [hθ' j c, Finset.ne_of_mem_erase hj]
    rw [this]
    simp only [↓reduceIte, G]
    ring
  have hq : q θ' = b := by
    by_contra hc
    have h1 := h θ' b hb
    rw [hW, hW] at h1
    simp only [↓reduceIte, hc, mul_zero, hM] at h1
    linarith [hC' (q θ')]
  refine ⟨θ, θ', by rwa [hq], fun j hj => ?_⟩
  rw [hq, hθ' j, hθ' j]
  simp only [hj, ↓reduceIte, w, hne]
  linarith

/-- For a rule which maximises a weighted criterion over its range, on the unrestricted domain with
finitely many alternatives, the influential agents are exactly those with positive weight. -/
theorem isInfluential_iff [Finite A] [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} {k : ι → ℝ} {F : A → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hpos : ∃ i, 0 < k i) (h : IsAffineMaximizerOn u q (Set.range q) k F)
    (hq : IsFlexible q) (i : ι) : IsInfluential u q i ↔ 0 < k i := by
  refine ⟨fun hi => hi.weight_pos hk hpos h, fun hi => ?_⟩
  choose θ _ using fun j => hu j fun _ => 0
  obtain ⟨b, hb, hne⟩ := hq.exists_ne (q θ)
  exact isInfluential_of_weight_pos hu h hi hb hne

/-! ## The corrected Proposition 7.6 -/

/-- **Proposition 7.7** (Börgers, p. 136), corrected, as an equivalence. The hypothesis `hR` is the
corrected statement of Roberts' theorem, which the book cites without proof. A flexible rule on the
unrestricted domain satisfies PAD if and only if it maximises, over its range, a weighted criterion
with weights that are nonnegative and not all zero. -/
theorem proposition_7_7_of_roberts [Finite A] [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    (hR : RobertsStatement u) (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A}
    (hq : IsFlexible q) :
    SatisfiesPAD u q ↔ ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F :=
  ⟨hR inferInstance hu q hq, fun ⟨_, _, hk, hpos, h⟩ => proposition_7_7_converse hk hpos h⟩

/-- **Proposition 7.6** (Börgers, p. 135), corrected. Let there be finitely many alternatives and an
unrestricted domain. The hypothesis `hR` is the corrected statement of Roberts' theorem. A flexible
rule is implementable in dominant strategies if and only if it satisfies PAD and is weakly monotone
in the type of every agent who is not influential, that is, of every agent whose report matters only
for ties. -/
theorem proposition_7_6 [Finite A] [Fintype ι] [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hR : RobertsStatement u) (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A}
    (hq : IsFlexible q) :
    (∃ t, IsDSIC u q t) ↔ SatisfiesPAD u q ∧ ∀ i, ¬ IsInfluential u q i →
      ∀ θ, IncentiveCompatibility.WeaklyMonotone (u i) (sectionRule q i θ) := by
  constructor
  · intro h
    exact ⟨claim_7_4_pad_necessary h, fun i _ => DSImplementable.weaklyMonotoneInEach h i⟩
  · rintro ⟨hpad, hw⟩
    obtain ⟨k, F, hk, hpos, h⟩ := hR inferInstance hu q hq hpad
    refine (proposition_7_8_iff_unrestricted hu hk h).2 fun i hi => hw i fun hinf => ?_
    exact (hinf.weight_pos hk hpos h).ne' hi

/-- **Proposition 7.6** (Börgers, p. 135) with its printed conclusion, under the additional
hypothesis that every agent is influential; `hR` is the corrected statement of Roberts' theorem.
Then PAD suffices, the weights are positive and the payments can be taken from (7.2). -/
theorem proposition_7_6_influential [Finite A] [Fintype ι] [DecidableEq ι]
    {u : (i : ι) → A → Θ i → ℝ} (hR : RobertsStatement u) (hu : UnrestrictedDomain u)
    {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q) (hpad : SatisfiesPAD u q)
    (hinf : ∀ i, IsInfluential u q i) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F ∧ IsDSIC u q (affineTransfer u q k F) := by
  obtain ⟨k, F, hk, hpos, h⟩ := hR inferInstance hu q hq hpad
  have hk' : ∀ i, 0 < k i := fun i => (hinf i).weight_pos hk hpos h
  exact ⟨k, F, hk', h, proposition_7_8 hk' h⟩

/-! ## The unrestricted domain and the dictatorship -/

/-- The unrestricted domain in its simplest form: the type of an agent is his utility function. -/
def valueUtility (ι A : Type*) (_ : ι) (a : A) (v : A → ℝ) : ℝ := v a

theorem valueUtility_unrestricted (ι A : Type*) : UnrestrictedDomain (valueUtility ι A) :=
  fun _ v => ⟨v, fun _ => rfl⟩

/-- On a finite nonempty set there is a point which maximises `f` and among the maximisers of `f`
minimises `g`. -/
theorem exists_lexicographic_choice [Finite A] {B : Set A} (hB : B.Nonempty) (f g : A → ℝ) :
    ∃ a ∈ B, (∀ b ∈ B, f b ≤ f a) ∧ ∀ b ∈ B, f b = f a → g a ≤ g b := by
  obtain ⟨a₀, ha₀, h₀⟩ := Set.exists_max_image B f B.toFinite hB
  obtain ⟨a, ha, h⟩ := Set.exists_min_image {b ∈ B | f b = f a₀} g (Set.toFinite _) ⟨a₀, ha₀, rfl⟩
  exact ⟨a, ha.1, fun b hb => (h₀ b hb).trans ha.2.ge, fun b hb e => h b ⟨hb, e.trans ha.2⟩⟩

/-- The dictatorship of the counterexamples: agent `0` gets his best alternative in `B`, and among
several best alternatives the one which is worst for agent `1` is taken. -/
noncomputable def dictatorRule [Finite A] {B : Set A} (hB : B.Nonempty) (θ : Fin 2 → A → ℝ) : A :=
  (exists_lexicographic_choice hB (θ 0) (θ 1)).choose

theorem dictatorRule_spec [Finite A] {B : Set A} (hB : B.Nonempty) (θ : Fin 2 → A → ℝ) :
    dictatorRule hB θ ∈ B ∧ (∀ b ∈ B, θ 0 b ≤ θ 0 (dictatorRule hB θ)) ∧
      ∀ b ∈ B, θ 0 b = θ 0 (dictatorRule hB θ) → θ 1 (dictatorRule hB θ) ≤ θ 1 b :=
  (exists_lexicographic_choice hB (θ 0) (θ 1)).choose_spec

/-- The dictator gets an alternative which is strictly best for him. -/
theorem dictatorRule_eq [Finite A] {B : Set A} (hB : B.Nonempty) {θ : Fin 2 → A → ℝ} {a : A}
    (ha : a ∈ B) (h : ∀ b ∈ B, b ≠ a → θ 0 b < θ 0 a) : dictatorRule hB θ = a := by
  obtain ⟨h1, h2, -⟩ := dictatorRule_spec hB θ
  by_contra hne
  exact absurd (h2 a ha) (not_le.2 (h _ h1 hne))

theorem dictatorRule_range [Finite A] {B : Set A} (hB : B.Nonempty) :
    Set.range (dictatorRule hB) = B := by
  classical
  ext b
  constructor
  · rintro ⟨θ, rfl⟩
    exact (dictatorRule_spec hB θ).1
  · intro hb
    refine ⟨fun _ c => if c = b then 1 else 0, dictatorRule_eq hB hb fun c _ hc => ?_⟩
    simp [hc]

theorem dictatorRule_isFlexible [Finite A] {B : Set A} (hB : B.Nonempty) (h3 : 3 ≤ B.encard) :
    IsFlexible (dictatorRule hB) := by
  unfold IsFlexible
  rwa [dictatorRule_range]

/-- The dictatorship maximises the criterion with weights `1` and `0` over its range, in agreement
with the corrected statement of Roberts' theorem. -/
theorem dictatorRule_affine [Finite A] {B : Set A} (hB : B.Nonempty) :
    IsAffineMaximizerOn (valueUtility (Fin 2) A) (dictatorRule hB) (Set.range (dictatorRule hB))
      ![1, 0] (fun _ => 0) := by
  intro θ a ha
  rw [dictatorRule_range] at ha
  simpa [weightedWelfare, valueUtility, Fin.sum_univ_two] using (dictatorRule_spec hB θ).2.1 a ha

/-- The dictatorship satisfies PAD. -/
theorem dictatorRule_pad [Finite A] {B : Set A} (hB : B.Nonempty) :
    SatisfiesPAD (valueUtility (Fin 2) A) (dictatorRule hB) :=
  proposition_7_7_converse (fun i => by fin_cases i <;> simp) ⟨0, by simp⟩ (dictatorRule_affine hB)

/-- The dictatorship is not weakly monotone in the type of agent `1` and therefore not
implementable: at a tie between two alternatives of the dictator, agent `1` gets the one that he
likes less. -/
theorem dictatorRule_not_weaklyMonotone [Finite A] {B : Set A} {a b : A} (ha : a ∈ B) (hb : b ∈ B)
    (hab : a ≠ b) (hB : B.Nonempty) :
    ¬ WeaklyMonotoneInEach (valueUtility (Fin 2) A) (dictatorRule hB) := by
  classical
  intro h
  -- the dictator is indifferent between `a` and `b` and prefers them to all others
  let v₀ : A → ℝ := fun c => if c = a ∨ c = b then 1 else 0
  let one : A → A → ℝ := fun x c => if c = x then 1 else 0
  let θ : Fin 2 → A → ℝ := ![v₀, one a]
  have key : ∀ x y, x ≠ y → (x = a ∨ x = b) → (y = a ∨ y = b) → x ∈ B → y ∈ B →
      dictatorRule hB (Function.update θ 1 (one x)) = y := by
    intro x y hxy hx hy hxB hyB
    obtain ⟨-, h2, h3⟩ := dictatorRule_spec hB (Function.update θ 1 (one x))
    set c := dictatorRule hB (Function.update θ 1 (one x))
    have e0 : Function.update θ 1 (one x) 0 = v₀ := by simp [θ]
    rw [e0] at h2 h3
    rw [Function.update_self] at h3
    have hc : c = a ∨ c = b := by
      by_contra hc
      have := h2 x hxB
      simp only [v₀, hx, hc, ↓reduceIte] at this
      norm_num at this
    have hcx : c ≠ x := by
      intro hcx
      have := h3 y hyB (by simp [v₀, hy, hc])
      simp only [one, hcx, hxy.symm, ↓reduceIte] at this
      norm_num at this
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hc.resolve_left hcx
    · exact hc.resolve_right hcx
    · exact absurd rfl hxy
  have h1 := h 1 θ (one a) (one b)
  simp only [sectionRule, key a b hab (Or.inl rfl) (Or.inr rfl) ha hb,
    key b a hab.symm (Or.inr rfl) (Or.inl rfl) hb ha, valueUtility, one, hab, hab.symm,
    ↓reduceIte] at h1
  norm_num at h1

/-! ## The printed statements fail -/

/-- Three alternatives have three elements. -/
theorem three_le_encard_univ : 3 ≤ (Set.univ : Set (Fin 3)).encard := by
  rw [Set.encard_univ]
  simp

/-- **Proposition 7.6** (Börgers, p. 135) is false as printed: with two agents, three alternatives
and an unrestricted domain, a flexible rule which satisfies PAD need not be implementable. The rule
is the dictatorship of agent `0` with ties broken against agent `1`. -/
theorem proposition_7_6_printed_false :
    ¬ ∀ (A : Type) [Finite A] (Θ : Fin 2 → Type) (u : (i : Fin 2) → A → Θ i → ℝ),
      UnrestrictedDomain u → ∀ q : ((i : Fin 2) → Θ i) → A, IsFlexible q → SatisfiesPAD u q →
        ∃ t, IsDSIC u q t := by
  intro h
  have := h (Fin 3) (fun _ => Fin 3 → ℝ) (valueUtility (Fin 2) (Fin 3))
    (valueUtility_unrestricted _ _) (dictatorRule Set.univ_nonempty)
    (dictatorRule_isFlexible _ three_le_encard_univ) (dictatorRule_pad _)
  exact dictatorRule_not_weaklyMonotone (Set.mem_univ 0) (Set.mem_univ 1) (by decide) _
    (DSImplementable.weaklyMonotoneInEach this)

/-- **Text after Proposition 7.5** (Börgers, p. 135): PAD is weaker than weak monotonicity in every
type, also for flexible rules on the unrestricted domain. -/
theorem claim_7_4_pad_weaker :
    ∃ q : (Fin 2 → Fin 3 → ℝ) → Fin 3, IsFlexible q ∧
      SatisfiesPAD (valueUtility (Fin 2) (Fin 3)) q ∧
      ¬ WeaklyMonotoneInEach (valueUtility (Fin 2) (Fin 3)) q :=
  ⟨dictatorRule Set.univ_nonempty, dictatorRule_isFlexible _ three_le_encard_univ,
    dictatorRule_pad _,
    dictatorRule_not_weaklyMonotone (Set.mem_univ 0) (Set.mem_univ 1) (by decide) _⟩

/-- **Proposition 7.7** (Börgers, p. 136): the weights cannot be required to be positive. The
dictatorship of agent `0` is flexible and satisfies PAD, but it maximises no weighted criterion in
which agent `1` has a positive weight, not even over its range. -/
theorem proposition_7_7_positive_weights_false [Finite A] {B : Set A} (hB : B.Nonempty) {a b : A}
    (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) (k : Fin 2 → ℝ) (F : A → ℝ) (hk : 0 < k 1) :
    ¬ IsAffineMaximizerOn (valueUtility (Fin 2) A) (dictatorRule hB)
      (Set.range (dictatorRule hB)) k F := by
  classical
  intro h
  let M : ℝ := (|k 0| + |F a - F b| + 1) / k 1
  have hM : k 1 * M = |k 0| + |F a - F b| + 1 := by simp only [M]; field_simp
  let θ : Fin 2 → A → ℝ := ![fun c => if c = a then 1 else 0, fun c => if c = b then M else 0]
  have hq : dictatorRule hB θ = a := dictatorRule_eq hB ha fun c _ hc => by simp [θ, hc]
  have h1 := h θ b (by rwa [dictatorRule_range])
  rw [hq] at h1
  simp only [weightedWelfare, valueUtility, Fin.sum_univ_two, θ, Matrix.cons_val_zero,
    Matrix.cons_val_one, hab, hab.symm, ↓reduceIte, mul_zero, mul_one, hM] at h1
  linarith [le_abs_self (k 0), le_abs_self (F a - F b)]

/-- **Proposition 7.7** (Börgers, p. 136): the maximum has to be taken over the range of the rule.
With four alternatives and a dictator who chooses from the first three, the rule is flexible and
satisfies PAD, but it maximises no weighted criterion over all alternatives, for any nonnegative
weights that are not all zero and any real-valued bias. -/
theorem proposition_7_7_range_needed :
    ∃ q : (Fin 2 → Fin 4 → ℝ) → Fin 4, IsFlexible q ∧
      SatisfiesPAD (valueUtility (Fin 2) (Fin 4)) q ∧
      ∀ (k : Fin 2 → ℝ) (F : Fin 4 → ℝ), (∀ i, 0 ≤ k i) → (∃ i, 0 < k i) →
        ¬ IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 4)) q Set.univ k F := by
  have hB : ({0, 1, 2} : Set (Fin 4)).Nonempty := ⟨0, by simp⟩
  have h3 : ({0, 1, 2} : Set (Fin 4)).encard = 3 :=
    Set.encard_eq_three.2 ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
  refine ⟨dictatorRule hB, dictatorRule_isFlexible hB h3.ge, dictatorRule_pad hB, ?_⟩
  intro k F hk ⟨i₀, hi₀⟩ h
  have hs : 0 < k 0 + k 1 := by
    have h0 := hk 0
    have h1 := hk 1
    fin_cases i₀
    · exact add_pos_of_pos_of_nonneg hi₀ h1
    · exact add_pos_of_nonneg_of_pos h0 hi₀
  obtain ⟨C, hC⟩ := (Set.finite_range fun c => F c - F 3).bddAbove
  let M : ℝ := (C + 1) / (k 0 + k 1)
  have hM : (k 0 + k 1) * M = C + 1 := by simp only [M]; field_simp
  let θ : Fin 2 → Fin 4 → ℝ := fun _ c => if c = 3 then M else 0
  have hne : dictatorRule hB θ ≠ 3 := by
    intro e
    have := (dictatorRule_spec hB θ).1
    rw [e] at this
    simp at this
  have h1 := h θ 3 (Set.mem_univ _)
  simp only [weightedWelfare, valueUtility, Fin.sum_univ_two, θ, hne, ↓reduceIte, mul_zero] at h1
  have h2 : F (dictatorRule hB θ) - F 3 ≤ C := hC ⟨_, rfl⟩
  linarith

/-- **Proposition 7.7** (Börgers, p. 136) is false as printed, with weights `kᵢ > 0` and the maximum
over all alternatives. -/
theorem proposition_7_7_printed_false :
    ¬ ∀ (A : Type) [Finite A] (Θ : Fin 2 → Type) (u : (i : Fin 2) → A → Θ i → ℝ),
      UnrestrictedDomain u → ∀ q : ((i : Fin 2) → Θ i) → A, IsFlexible q →
        (SatisfiesPAD u q ↔ ∃ (k : Fin 2 → ℝ) (F : A → ℝ), (∀ i, 0 < k i) ∧
          IsAffineMaximizerOn u q Set.univ k F) := by
  intro h
  obtain ⟨k, F, hk, hF⟩ := (h (Fin 3) (fun _ => Fin 3 → ℝ) (valueUtility (Fin 2) (Fin 3))
    (valueUtility_unrestricted _ _) (dictatorRule Set.univ_nonempty)
    (dictatorRule_isFlexible _ three_le_encard_univ)).1 (dictatorRule_pad _)
  exact proposition_7_7_positive_weights_false Set.univ_nonempty (Set.mem_univ 0) (Set.mem_univ 1)
    (by decide) k F (hk 1) fun θ a _ => hF θ a (Set.mem_univ a)

/-- **Proposition 7.8** needs the positive weights which the book assumes: with weights `1` and `0`,
which the corrected Proposition 7.7 allows, a maximiser of the criterion need not be
implementable. -/
theorem proposition_7_8_zero_weight_fails :
    ∃ q : (Fin 2 → Fin 3 → ℝ) → Fin 3,
      IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 3)) q Set.univ ![1, 0] (fun _ => 0) ∧
        ¬ DSImplementable (valueUtility (Fin 2) (Fin 3)) q := by
  refine ⟨dictatorRule Set.univ_nonempty, ?_, fun h =>
    dictatorRule_not_weaklyMonotone (Set.mem_univ 0) (Set.mem_univ 1) (by decide) _
      h.weaklyMonotoneInEach⟩
  have := dictatorRule_affine (A := Fin 3) Set.univ_nonempty
  rwa [dictatorRule_range] at this

/-! ## An instance of the corrected statements -/

/-- An instance of the hypotheses of the corrected Propositions 7.6-7.8, with three alternatives,
two agents and the unrestricted domain: a rule which maximises the sum of the utilities is flexible,
satisfies PAD, has only influential agents and is implementable. -/
theorem proposition_7_6_instance :
    ∃ q : (Fin 2 → Fin 3 → ℝ) → Fin 3, IsEfficient (valueUtility (Fin 2) (Fin 3)) q ∧
      IsFlexible q ∧ SatisfiesPAD (valueUtility (Fin 2) (Fin 3)) q ∧
      IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 3)) q (Set.range q) (fun _ => 1)
        (fun _ => 0) ∧
      (∀ i, IsInfluential (valueUtility (Fin 2) (Fin 3)) q i) ∧
      DSImplementable (valueUtility (Fin 2) (Fin 3)) q := by
  have hmax : ∀ θ : Fin 2 → Fin 3 → ℝ, ∃ a, ∀ b, ∑ i, θ i b ≤ ∑ i, θ i a :=
    fun θ => Finite.exists_max fun a => ∑ i, θ i a
  choose q hq using hmax
  have hsurj : ∀ b, b ∈ Set.range q := by
    intro b
    refine ⟨fun _ c => if c = b then 1 else 0, ?_⟩
    by_contra hne
    have := hq (fun _ c => if c = b then 1 else 0) b
    simp only [hne, ↓reduceIte, Finset.sum_const_zero, Finset.sum_const] at this
    norm_num at this
  have hflex : IsFlexible q := isFlexible_of_three (hsurj 0) (hsurj 1) (hsurj 2) (by decide)
    (by decide) (by decide)
  have haff : IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 3)) q (Set.range q) (fun _ => 1)
      (fun _ => 0) := fun θ a _ => by simpa [weightedWelfare, valueUtility] using hq θ a
  exact ⟨q, hq, hflex, proposition_7_7_converse (fun _ => zero_le_one) ⟨0, one_pos⟩ haff, haff,
    fun i => (isInfluential_iff (valueUtility_unrestricted _ _) (fun _ => zero_le_one)
      ⟨0, one_pos⟩ haff hflex i).2 one_pos, _, proposition_7_8 (fun _ => one_pos) haff⟩

end Borgers.DominantDesign
