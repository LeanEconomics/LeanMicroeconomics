/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import StrzaleckiRandomUtility.RandomUtilityForms
import StrzaleckiRandomUtility.TieBreaking

/-!
# Elimination by aspects

Strzalecki, *Stochastic Choice Theory*, Section 11.4 (p. 156): Tversky's model of elimination by
aspects. Every alternative has a set of aspects. The agent draws an aspect that some but not all
remaining alternatives have, with probability proportional to its weight, and eliminates the
alternatives without it; if all remaining alternatives have the same aspects, the agent chooses one
of them at random. The book states without proof that the model is a special case of random utility;
this is `claim_11_4_eba_random_utility`, for a finite set `X`.

* The process is described by its recursion on the menu, `IsEBA`. The recursion has exactly one
  solution (`claim_11_4_eba_exists_unique`).
* Aspects that all or none of the remaining alternatives have are not drawn. An aspect that all of
  them have would eliminate nothing, and the agent would draw again, which gives the same
  probabilities; an aspect that none of them has would eliminate everything.
* The proof is by induction on the set of aspects: draw one aspect from all of them, rank the
  alternatives with this aspect above the others, and break ties by the model for the remaining
  aspects.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u

variable {X : Type u} {S : Type*}

open Classical in
/-- The aspects in `T` that some but not all alternatives of `A` have. Here `H a` is the set of the
alternatives with aspect `a`. -/
noncomputable def usefulAspects (H : S → Set X) (T : Finset S) (A : Finset X) : Finset S :=
  T.filter fun a => (∃ x ∈ A, x ∈ H a) ∧ ∃ x ∈ A, x ∉ H a

theorem mem_usefulAspects {H : S → Set X} {T : Finset S} {A : Finset X} {a : S} :
    a ∈ usefulAspects H T A ↔ a ∈ T ∧ (∃ x ∈ A, x ∈ H a) ∧ ∃ x ∈ A, x ∉ H a := by
  classical
  exact Finset.mem_filter

open Classical in
/-- The alternatives of `A` with aspect `a`. -/
noncomputable def withAspect (H : S → Set X) (A : Finset X) (a : S) : Finset X :=
  A.filter (· ∈ H a)

theorem mem_withAspect {H : S → Set X} {A : Finset X} {a : S} {x : X} :
    x ∈ withAspect H A a ↔ x ∈ A ∧ x ∈ H a := by
  classical
  exact Finset.mem_filter

/-- The recursion of elimination by aspects at the menu `A`, for the set `T` of aspects with weights
`w`. -/
def IsEBAAt (H : S → Set X) (w : S → ℝ) (T : Finset S) (ρ : SCF X) (A : Finset X) : Prop :=
  (usefulAspects H T A = ∅ → ∀ x ∈ A, ρ.P A x = (A.card : ℝ)⁻¹) ∧
    (usefulAspects H T A ≠ ∅ → ∀ x ∈ A, ρ.P A x = ∑ a ∈ usefulAspects H T A,
      w a / (∑ b ∈ usefulAspects H T A, w b) * ρ.P (withAspect H A a) x)

/-- **Elimination by aspects** (Strzalecki, p. 156; Tversky, 1972): the choice probabilities satisfy
the recursion on every menu. -/
def IsEBA (H : S → Set X) (w : S → ℝ) (T : Finset S) (ρ : SCF X) : Prop :=
  ∀ A : Finset X, A.Nonempty → IsEBAAt H w T ρ A

/-- A useful aspect leaves a nonempty proper subset of the menu. -/
theorem withAspect_ssubset {H : S → Set X} {T : Finset S} {A : Finset X} {a : S}
    (ha : a ∈ usefulAspects H T A) : withAspect H A a ⊂ A ∧ (withAspect H A a).Nonempty := by
  obtain ⟨-, ⟨x, hx, hxa⟩, ⟨y, hy, hya⟩⟩ := mem_usefulAspects.1 ha
  refine ⟨Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => (mem_withAspect.1 hz).1, fun he => ?_⟩,
    x, mem_withAspect.2 ⟨hx, hxa⟩⟩
  rw [← he] at hy
  exact hya (mem_withAspect.1 hy).2

/-- **The recursion determines the choice probabilities**, also for two different sets of aspects,
as long as the useful aspects are the same on all smaller menus. -/
theorem eba_unique {H : S → Set X} {w : S → ℝ} {T T' : Finset S} {ρ τ : SCF X} :
    ∀ A : Finset X, (∀ B ⊆ A, B.Nonempty → IsEBAAt H w T ρ B) →
      (∀ B ⊆ A, B.Nonempty → IsEBAAt H w T' τ B) →
        (∀ B ⊆ A, usefulAspects H T B = usefulAspects H T' B) → ∀ x, ρ.P A x = τ.P A x := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro h1 h2 h3 x
    by_cases hx : x ∈ A
    · have hA : A.Nonempty := ⟨x, hx⟩
      have e := h3 A subset_rfl
      by_cases hD : usefulAspects H T A = ∅
      · rw [(h1 A subset_rfl hA).1 hD x hx, (h2 A subset_rfl hA).1 (e ▸ hD) x hx]
      · rw [(h1 A subset_rfl hA).2 hD x hx, (h2 A subset_rfl hA).2 (e ▸ hD) x hx, ← e]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hs := (withAspect_ssubset ha).1
        rw [ih _ hs (fun B hB => h1 B (hB.trans hs.subset)) (fun B hB => h2 B (hB.trans hs.subset))
          (fun B hB => h3 B (hB.trans hs.subset)) x]
    · rw [ρ.eq_zero A x hx, τ.eq_zero A x hx]

/-! ### Operations on random utility models -/

/-- A mixture of random utility models is a random utility model. -/
theorem hasUtilityRep_mixture {T : Finset S} {c : S → ℝ} (h0 : ∀ a ∈ T, 0 ≤ c a)
    (h1 : ∑ a ∈ T, c a = 1) {τ : S → SCF X} (hτ : ∀ a ∈ T, HasUtilityRep (τ a)) {ρ : SCF X}
    (hρ : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∑ a ∈ T, c a * (τ a).P A x) : HasUtilityRep ρ := by
  choose! μ hμ hrep using hτ
  let ν : Measure (X → ℝ) := ∑ a ∈ T, ENNReal.ofReal (c a) • μ a
  have hν : ∀ s, ν s = ∑ a ∈ T, ENNReal.ofReal (c a) * μ a s := by
    intro s
    simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine ⟨ν, ⟨?_⟩, fun A x hx => ?_⟩
  · rw [hν]
    have h2 : ∀ a ∈ T, ENNReal.ofReal (c a) * μ a Set.univ = ENNReal.ofReal (c a) := by
      intro a ha
      have := hμ a ha
      rw [measure_univ, mul_one]
    rw [Finset.sum_congr rfl h2, ← ENNReal.ofReal_sum_of_nonneg h0, h1, ENNReal.ofReal_one]
  · have h2 : ∀ a ∈ T, ENNReal.ofReal (c a) * μ a (utilityEvent A x) =
        ENNReal.ofReal (c a * (τ a).P A x) := by
      intro a ha
      have := hμ a ha
      rw [hrep a ha A x hx, ENNReal.ofReal_mul (h0 a ha), ofReal_measureReal]
    have h3 : ∀ a ∈ T, 0 ≤ c a * (τ a).P A x := fun a ha =>
      mul_nonneg (h0 a ha) ((τ a).nonneg A x)
    rw [hρ A x hx, measureReal_def, hν, Finset.sum_congr rfl h2,
      ← ENNReal.ofReal_sum_of_nonneg h3, ENNReal.toReal_ofReal (Finset.sum_nonneg h3)]

open Classical in
/-- The alternatives of `A` with the aspect `G` if there are any, and all of `A` otherwise. -/
noncomputable def firstAspect (G : Set X) (A : Finset X) : Finset X :=
  if (A.filter (· ∈ G)).Nonempty then A.filter (· ∈ G) else A

theorem firstAspect_spec (G : Set X) {A : Finset X} (hA : A.Nonempty) :
    (firstAspect G A).Nonempty ∧ firstAspect G A ⊆ A := by
  classical
  rw [firstAspect]
  split_ifs with h
  · exact ⟨h, Finset.filter_subset _ _⟩
  · exact ⟨hA, subset_rfl⟩

/-- **Ranking the alternatives with a given aspect first**: if `τ` is a random utility model, then
so is the rule that first eliminates the alternatives without the aspect `G` (if some have it) and
then applies `τ`. -/
theorem exists_firstAspect {τ : SCF X} (hτ : HasUtilityRep τ) (G : Set X) :
    ∃ ρ : SCF X, HasUtilityRep ρ ∧ ∀ A x, ρ.P A x = τ.P (firstAspect G A) x := by
  classical
  let ρ : SCF X :=
    { P := fun A x => τ.P (firstAspect G A) x
      nonneg := fun A x => τ.nonneg _ x
      eq_zero := fun A x hx => by
        refine τ.eq_zero _ x fun h => hx ?_
        rw [firstAspect] at h
        split_ifs at h
        · exact (Finset.mem_filter.1 h).1
        · exact h
      sum_eq_one := fun A hA => by
        obtain ⟨h1, h2⟩ := firstAspect_spec G hA
        rw [← τ.sum_eq_one _ h1]
        exact (Finset.sum_subset h2 fun x _ hx => τ.eq_zero _ x hx).symm }
  refine ⟨ρ, ?_, fun _ _ => rfl⟩
  obtain ⟨μ, hμ, hrep⟩ := hτ
  let f : (X → ℝ) → X → ℝ := fun u x => Real.arctan (u x) + if x ∈ G then 4 else 0
  have hf : Measurable f := measurable_pi_iff.2 fun x =>
    (Real.continuous_arctan.measurable.comp (measurable_pi_apply x)).add_const _
  have hb : ∀ s t : ℝ, Real.arctan s < Real.arctan t + 4 := fun s t => by
    linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two s, Real.pi_le_four]
  refine ⟨μ.map f, inferInstance, fun A x hx => ?_⟩
  rw [map_measureReal_apply hf (measurableSet_utilityEvent A x)]
  change τ.P (firstAspect G A) x = _
  by_cases hG : (A.filter (· ∈ G)).Nonempty
  · have hfa : firstAspect G A = A.filter (· ∈ G) := by rw [firstAspect, ite_eq_left hG]
    rw [hfa]
    by_cases hxG : x ∈ G
    · rw [hrep _ x (Finset.mem_filter.2 ⟨hx, hxG⟩)]
      congr 1
      ext u
      simp only [utilityEvent, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_filter, f]
      constructor
      · intro h y hy
        by_cases hyG : y ∈ G
        · simp only [hxG, hyG, ↓reduceIte]
          exact add_le_add (Real.arctan_strictMono.monotone (h y ⟨hy, hyG⟩)) le_rfl
        · simp only [hxG, hyG, ↓reduceIte, add_zero]
          exact (hb _ _).le
      · rintro h y ⟨hy, hyG⟩
        have h1 := h y hy
        simp only [hxG, hyG, ↓reduceIte] at h1
        exact Real.arctan_strictMono.le_iff_le.1 (by linarith)
    · rw [τ.eq_zero _ x fun h => hxG (Finset.mem_filter.1 h).2]
      obtain ⟨y, hy⟩ := hG
      obtain ⟨hyA, hyG⟩ := Finset.mem_filter.1 hy
      have h1 : f ⁻¹' utilityEvent A x = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro h
        have h2 := h y hyA
        simp only [f, hxG, hyG, ↓reduceIte, add_zero] at h2
        exact absurd (hb (u x) (u y)) (not_lt.2 h2)
      rw [h1, measureReal_empty]
  · have hfa : firstAspect G A = A := by rw [firstAspect, ite_eq_right hG]
    rw [hfa, hrep A x hx]
    have hno : ∀ y ∈ A, y ∉ G := fun y hy hyG => hG ⟨y, Finset.mem_filter.2 ⟨hy, hyG⟩⟩
    congr 1
    ext u
    simp only [utilityEvent, Set.mem_ofPred_eq, Set.mem_preimage, f]
    refine forall₂_congr fun y hy => ?_
    simp only [hno y hy, hno x hx, ↓reduceIte, add_zero]
    exact Real.arctan_strictMono.le_iff_le.symm

/-- Choosing uniformly at random from every menu is a random utility model, for a finite set
`X`. -/
theorem exists_uniform_scf [Finite X] : ∃ ρ : SCF X, HasUtilityRep ρ ∧
    ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = (A.card : ℝ)⁻¹ := by
  obtain ⟨ρ, h⟩ := claim_1_6_uniform_well_defined (Measure.dirac PUnit.unit)
    (U := fun (_ : PUnit.{u + 1}) (_ : X) => (0 : ℝ)) measurable_const
  obtain ⟨Ψ, m, Q, W, hW⟩ := h.exists_tieBreaker
  refine ⟨ρ, (hasUtilityRep_iff_hasRU ρ).2 hW.hasRU, fun A x hx => ?_⟩
  have h1 : maximizers (fun _ : X => (0 : ℝ)) A = A := by
    ext y
    simp [mem_maximizers]
  rw [h.prob_eq A x hx]
  simp [uniformChoice, h1, hx]

/-! ### Elimination by aspects is random utility -/

/-- The recursion of elimination by aspects has a solution, which is a random utility model. -/
theorem exists_eba [Finite X] (H : S → Set X) (w : S → ℝ) :
    ∀ T : Finset S, (∀ a ∈ T, 0 < w a) → ∃ ρ : SCF X, HasUtilityRep ρ ∧ IsEBA H w T ρ := by
  classical
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hw
  rcases T.eq_empty_or_nonempty with rfl | hT
  · obtain ⟨ρ, h1, h2⟩ := exists_uniform_scf (X := X)
    refine ⟨ρ, h1, fun A _ => ⟨fun _ => h2 A, fun hD => absurd ?_ hD⟩⟩
    ext a
    simp [mem_usefulAspects]
  · have hne : Nonempty (SCF X) := ⟨(exists_uniform_scf (X := X)).choose⟩
    have hih : ∀ a ∈ T, ∃ ρ : SCF X, HasUtilityRep ρ ∧ IsEBA H w (T.erase a) ρ := fun a ha =>
      ih _ (Finset.erase_ssubset ha) fun b hb => hw b (Finset.mem_of_mem_erase hb)
    choose! τ hτru hτ using hih
    have hσ : ∀ a ∈ T, ∃ ρ : SCF X, HasUtilityRep ρ ∧
        ∀ A x, ρ.P A x = (τ a).P (firstAspect (H a) A) x := fun a ha =>
      exists_firstAspect (hτru a ha) (H a)
    choose! σ hσru hσ using hσ
    let W := ∑ a ∈ T, w a
    have hW : 0 < W := Finset.sum_pos hw hT
    have hc0 : ∀ a ∈ T, 0 ≤ w a / W := fun a ha => (div_pos (hw a ha) hW).le
    have hc1 : ∑ a ∈ T, w a / W = 1 := by
      rw [← Finset.sum_div]
      exact div_self hW.ne'
    let ρ : SCF X := SCF.mk' (fun A x => ∑ a ∈ T, w a / W * (σ a).P A x)
      (fun A x _ => Finset.sum_nonneg fun a ha => mul_nonneg (hc0 a ha) ((σ a).nonneg A x))
      fun A hA => by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, (σ _).sum_eq_one A hA, mul_one]
        exact hc1
    have hρ : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∑ a ∈ T, w a / W * (σ a).P A x :=
      fun A x hx => SCF.mk'_apply hx
    refine ⟨ρ, hasUtilityRep_mixture hc0 hc1 hσru hρ, fun A => ?_⟩
    induction A using Finset.strongInduction with
    | H A ihA =>
    intro hA
    have hskip : ∀ a ∈ T, a ∉ usefulAspects H T A → firstAspect (H a) A = A := by
      intro a ha hna
      rw [firstAspect]
      split_ifs with hne
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨hxA, hxa⟩ := Finset.mem_filter.1 hx
        refine Finset.filter_true_of_mem fun y hy => ?_
        by_contra hya
        exact hna (mem_usefulAspects.2 ⟨ha, ⟨x, hxA, hxa⟩, y, hy, hya⟩)
      · rfl
    have huse : ∀ a ∈ usefulAspects H T A, firstAspect (H a) A = withAspect H A a := by
      intro a ha
      have h1 := (withAspect_ssubset ha).2
      rw [firstAspect, withAspect]
      exact ite_eq_left h1
    -- removing an aspect that is not useful on `B` does not change the useful aspects below `B`
    have herase : ∀ (B : Finset X) (a : S), a ∉ usefulAspects H T B → a ∈ T → ∀ C ⊆ B,
        usefulAspects H (T.erase a) C = usefulAspects H T C := by
      intro B a hna haT C hCB
      ext b
      simp only [mem_usefulAspects, Finset.mem_erase]
      refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun he => hna ?_, h.1⟩, h.2⟩⟩
      obtain ⟨-, ⟨x, hx, hxa⟩, ⟨y, hy, hya⟩⟩ := h
      rw [he] at hxa hya
      exact mem_usefulAspects.2 ⟨haT, ⟨x, hCB hx, hxa⟩, y, hCB hy, hya⟩
    have hsmall : ∀ (a : S), a ∈ T → ∀ b ∈ usefulAspects H T A,
        a ∉ usefulAspects H T (withAspect H A b) → ∀ x,
          (τ a).P (withAspect H A b) x = ρ.P (withAspect H A b) x := by
      intro a ha b hb hna x
      have hs := (withAspect_ssubset hb).1
      exact eba_unique _ (fun B _ hBne => hτ a ha B hBne)
        (fun B hB hBne => ihA B (Finset.ssubset_of_subset_of_ssubset hB hs) hBne)
        (herase _ a hna ha) x
    refine ⟨fun hD x hx => ?_, fun hD x hx => ?_⟩
    · have h1 : ∀ a ∈ T, w a / W * (σ a).P A x = w a / W * (A.card : ℝ)⁻¹ := by
        intro a ha
        have hna : a ∉ usefulAspects H T A := hD ▸ Finset.notMem_empty a
        rw [hσ a ha, hskip a ha hna,
          (hτ a ha A hA).1 ((herase A a hna ha A subset_rfl).trans hD) x hx]
      rw [hρ A x hx, Finset.sum_congr rfl h1, ← Finset.sum_mul, hc1, one_mul]
    · let D := usefulAspects H T A
      let R := ∑ b ∈ D, w b / (∑ b ∈ D, w b) * ρ.P (withAspect H A b) x
      have hDT : D ⊆ T := fun a ha => (mem_usefulAspects.1 ha).1
      have hD' : D.Nonempty := Finset.nonempty_iff_ne_empty.2 hD
      have hWD : 0 < ∑ b ∈ D, w b := Finset.sum_pos (fun b hb => hw b (hDT hb)) hD'
      have h1 : ∀ a ∈ D, (σ a).P A x = ρ.P (withAspect H A a) x := by
        intro a ha
        have hna : a ∉ usefulAspects H T (withAspect H A a) := by
          intro h
          obtain ⟨-, -, y, hy, hya⟩ := mem_usefulAspects.1 h
          exact hya (mem_withAspect.1 hy).2
        rw [hσ a (hDT ha), huse a ha, hsmall a (hDT ha) a ha hna]
      have h2 : ∀ a ∈ T \ D, (σ a).P A x = R := by
        intro a ha
        obtain ⟨haT, hna⟩ := Finset.mem_sdiff.1 ha
        have h3 := herase A a hna haT A subset_rfl
        rw [hσ a haT, hskip a haT hna, (hτ a haT A hA).2 (h3 ▸ hD) x hx, h3]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hsmall a haT b hb fun h => ?_]
        obtain ⟨h4, ⟨y, hy, hya⟩, z, hz, hza⟩ := mem_usefulAspects.1 h
        exact hna (mem_usefulAspects.2 ⟨h4, ⟨y, (mem_withAspect.1 hy).1, hya⟩, z,
          (mem_withAspect.1 hz).1, hza⟩)
      have h5 : ∑ a ∈ D, w a / W * ρ.P (withAspect H A a) x = (∑ b ∈ D, w b) / W * R := by
        simp only [R, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp
      have h6 : ∑ a ∈ T \ D, w a / W = 1 - (∑ b ∈ D, w b) / W := by
        rw [← hc1, ← Finset.sum_sdiff hDT, Finset.sum_div]
        ring
      change ρ.P A x = R
      have h7 : ∑ a ∈ T \ D, w a / W * (σ a).P A x = ∑ a ∈ T \ D, w a / W * R :=
        Finset.sum_congr rfl fun a ha => by rw [h2 a ha]
      have h8 : ∑ a ∈ D, w a / W * (σ a).P A x =
          ∑ a ∈ D, w a / W * ρ.P (withAspect H A a) x :=
        Finset.sum_congr rfl fun a ha => by rw [h1 a ha]
      rw [hρ A x hx, ← Finset.sum_sdiff hDT, h7, h8, ← Finset.sum_mul, h6, h5]
      ring

/-- **The process of elimination by aspects is well defined** (Strzalecki, p. 156): for positive
weights there is exactly one stochastic choice function that satisfies its recursion. The set `X` is
finite. -/
theorem claim_11_4_eba_exists_unique [Finite X] (H : S → Set X) (w : S → ℝ) (T : Finset S)
    (hw : ∀ a ∈ T, 0 < w a) : ∃! ρ : SCF X, IsEBA H w T ρ := by
  obtain ⟨ρ, -, h⟩ := exists_eba H w T hw
  exact ⟨ρ, h, fun τ hτ => SCF.ext_of_mem fun A x _ => eba_unique A (fun B _ => hτ B)
    (fun B _ => h B) (fun _ _ => rfl) x⟩

/-- **Elimination by aspects is a special case of random utility** (Strzalecki, p. 156; Tversky,
1972), for a finite set `X`. -/
theorem claim_11_4_eba_random_utility [Finite X] {H : S → Set X} {w : S → ℝ} {T : Finset S}
    (hw : ∀ a ∈ T, 0 < w a) {ρ : SCF X} (h : IsEBA H w T ρ) : HasRU ρ := by
  obtain ⟨τ, hτ, h'⟩ := exists_eba H w T hw
  have h1 : ρ = τ := SCF.ext_of_mem fun A x _ => eba_unique A (fun B _ => h B) (fun B _ => h' B)
    (fun _ _ => rfl) x
  rw [h1]
  exact (hasUtilityRep_iff_hasRU τ).1 hτ

end Strzalecki.ConsiderationDynamic
