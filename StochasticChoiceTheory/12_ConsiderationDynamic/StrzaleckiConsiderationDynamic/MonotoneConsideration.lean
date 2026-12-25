/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Order.Extension.Linear
import StrzaleckiConsiderationDynamic.ConsiderationRelations

/-!
# Monotone random consideration and revealed preference

Strzalecki, *Stochastic Choice Theory*, Section 11.2 (p. 154), on Cattaneo, Ma, Masatlioglu and
Suleymanov (2020): `x ≻* y` if adding `y` to a menu causes `x` to be chosen strictly more often.
The book states two results without proof; both are proved here for a finite set `X`.

* The model has no status quo: the menus are all nonempty finite sets, and the consideration sets
  are nonempty. The preference is deterministic and strict (a one-to-one utility).
* The monotone class is characterised by acyclicity of `≻*` (`claim_11_2_mrc_iff_acyclic`).
* The book says that `x ≻* y` iff the utility of `x` is above that of `y` in all monotone
  representations. "Only if" is true. "If" is false (`claim_11_2_mrc_identified_printed_false`): the
  correct relation is the transitive closure of `≻*` (`claim_11_2_mrc_identified`).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u

variable {X : Type u} [DecidableEq X]

omit [DecidableEq X] in
/-- All nonempty finite menus: the collection of menus if there is no status quo (Strzalecki,
p. 154). -/
def allMenus (X : Type*) : Set (Finset X) := {A | A.Nonempty}

/-- **Revealed preference** (Strzalecki, p. 154): `x ≻* y` if adding `y` to some menu causes `x` to
be chosen strictly more often. -/
def RevealedPreferred (ρ : SCF X) (x y : X) : Prop :=
  ∃ A : Finset X, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ ρ.P (A.erase y) x < ρ.P A x

/-- The utility `v` belongs to a monotone random consideration representation of `ρ`, on the
collection `𝒜` of menus. -/
def IsMRCUtility (𝒜 : Set (Finset X)) (ρ : SCF X) (v : X → ℝ) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → Finset X → Finset X),
    RCRep 𝒜 P Γ (fun _ => v) ρ ∧ Function.Injective v ∧ MonotoneLaw 𝒜 (considerationLaw P Γ)

/-- `ρ ∼ MRC` iff some utility belongs to a monotone representation. -/
theorem hasMRC_iff (𝒜 : Set (Finset X)) (ρ : SCF X) :
    HasMRC 𝒜 ρ ↔ ∃ v, IsMRCUtility 𝒜 ρ v :=
  ⟨fun ⟨Ω, m, P, Γ, v, h⟩ => ⟨v, Ω, m, P, Γ, h⟩, fun ⟨v, Ω, m, P, Γ, h⟩ => ⟨Ω, m, P, Γ, v, h⟩⟩

/-- **Revealed preference is preference** (Strzalecki, p. 154): in every monotone random
consideration representation `x ≻* y` implies that the utility of `x` is above that of `y`. The set
`X` is arbitrary. -/
theorem claim_11_2_mrc_revealed {ρ : SCF X} {v : X → ℝ} (h : IsMRCUtility (allMenus X) ρ v)
    {x y : X} (hxy : RevealedPreferred ρ x y) : v y < v x := by
  classical
  obtain ⟨Ω, m, P, Γ, hr, hinj, hmono⟩ := h
  obtain ⟨A, hx, hy, hne, hlt⟩ := hxy
  by_contra hle
  have hvxy : v x < v y := lt_of_le_of_ne (not_lt.1 hle) fun he => hne (hinj he)
  have hA : A ∈ allMenus X := ⟨x, hx⟩
  have hx' : x ∈ A.erase y := Finset.mem_erase.2 ⟨hne, hx⟩
  have hA' : A.erase y ∈ allMenus X := ⟨x, hx'⟩
  refine absurd hlt (not_lt.2 ?_)
  have hmem : ∀ C ∈ A.powerset.filter (fun C => x ∈ C ∧ ∀ z ∈ C, v z ≤ v x), y ∉ C := by
    intro C hC hyC
    simp only [Finset.mem_filter] at hC
    exact absurd (hC.2.2 y hyC) (not_le.2 hvxy)
  have hstep : ∑ C ∈ A.powerset with x ∈ C ∧ ∀ z ∈ C, v z ≤ v x, considerationLaw P Γ A C ≤
      ∑ C ∈ A.powerset with x ∈ C ∧ ∀ z ∈ C, v z ≤ v x, considerationLaw P Γ (A.erase y) C := by
    refine Finset.sum_le_sum fun C hC => ?_
    have hyC := hmem C hC
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC
    exact hmono A hA C ⟨x, hC.2.1⟩ hC.1 y (Finset.mem_sdiff.2 ⟨hy, hyC⟩)
  have hsub : ∑ C ∈ A.powerset with x ∈ C ∧ ∀ z ∈ C, v z ≤ v x,
      considerationLaw P Γ (A.erase y) C ≤ ∑ C ∈ (A.erase y).powerset with
        x ∈ C ∧ ∀ z ∈ C, v z ≤ v x, considerationLaw P Γ (A.erase y) C := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun C hC => ?_) fun C _ _ =>
      considerationLaw_nonneg P Γ _ C
    have hyC := hmem C hC
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC ⊢
    exact ⟨fun z hz => Finset.mem_erase.2 ⟨fun he => hyC (he ▸ hz), hC.1 hz⟩, hC.2⟩
  have e1 := hr.det hA hx
  have e2 := hr.det hA' hx'
  have e3 := hstep.trans hsub
  calc ρ.P A x = _ := e1
    _ = _ := Finset.sum_congr (by ext; simp) fun _ _ => rfl
    _ ≤ _ := e3
    _ = _ := Finset.sum_congr (by ext; simp) fun _ _ => rfl
    _ = _ := e2.symm

/-- The alternatives of `A` that are not better than `x`. -/
noncomputable def notBetter (v : X → ℝ) (A : Finset X) (x : X) : Finset X :=
  A.filter fun y => v y ≤ v x

/-- **Construction of a monotone representation** (Cattaneo et al., 2020): a strict utility that
agrees with `≻*` belongs to a monotone random consideration representation, in which the agent
considers the alternatives that are not better than `x` with probability `ρ(x, A)`. The set `X` is
arbitrary. -/
theorem isMRCUtility_of_agrees {ρ : SCF X} {v : X → ℝ} (hinj : Function.Injective v)
    (h : ∀ x y, RevealedPreferred ρ x y → v y < v x) : IsMRCUtility (allMenus X) ρ v := by
  classical
  have hself : ∀ (A : Finset X), ∀ x ∈ A, x ∈ notBetter v A x := fun A x hx =>
    Finset.mem_filter.2 ⟨hx, le_rfl⟩
  have huniq : ∀ (A : Finset X), ∀ x ∈ A, ∀ y ∈ A, notBetter v A x = notBetter v A y → x = y := by
    intro A x hx y hy he
    have h1 := hself A x hx
    have h2 := hself A y hy
    rw [he] at h1
    rw [← he] at h2
    exact hinj (le_antisymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)
  let m : Finset X → Finset X → ℝ := fun A C =>
    ∑ x ∈ A, if C = notBetter v A x then ρ.P A x else 0
  have hnn : ∀ A C, 0 ≤ m A C := fun A C => Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact ρ.nonneg A x
    · exact le_rfl
  have hswap : ∀ (A : Finset X) (q : Finset X → Prop),
      ∑ C ∈ A.powerset with q C, m A C = ∑ x ∈ A with q (notBetter v A x), ρ.P A x := by
    intro A q
    simp only [m]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_ite_eq' _ (notBetter v A x)]
    have h1 : notBetter v A x ∈ A.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    simp only [Finset.mem_filter, h1, true_and]
  obtain ⟨Ψ, mΨ, Q, Γ, hr, hlaw⟩ := exists_rcRep_det (𝒜 := allMenus X) m
    (fun A _ C => hnn A C)
    (fun A hA => by
      have h3 := hswap A fun _ => True
      simp only [Finset.filter_true] at h3
      rw [h3, ρ.sum_eq_one A hA])
    (fun A _ C hC => Finset.sum_eq_zero fun x hx => ite_eq_right fun he =>
      hC ⟨x, by rw [he]; exact hself A x hx⟩) v ρ fun A hA x hx => by
        refine Eq.trans ?_ ((Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans
          (hswap A fun C => x ∈ C ∧ ∀ y ∈ C, v y ≤ v x)).symm
        have h3 : (A.filter fun z => x ∈ notBetter v A z ∧
            ∀ y ∈ notBetter v A z, v y ≤ v x) = {x} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨h4, h5, h6⟩
            exact hinj (le_antisymm (h6 z (hself A z h4)) (Finset.mem_filter.1 h5).2)
          · rintro rfl
            exact ⟨hx, hself A z hx, fun y hy => (Finset.mem_filter.1 hy).2⟩
        refine Eq.trans ?_ (Finset.sum_congr (h3.symm.trans (by ext; simp)) fun _ _ => rfl)
        rw [Finset.sum_singleton]
  refine ⟨Ψ, mΨ, Q, Γ, hr, hinj, fun A hA C hC hCA z hz => ?_⟩
  obtain ⟨hzA, hzC⟩ := Finset.mem_sdiff.1 hz
  have hCA' : C ⊆ A.erase z := fun y hy => Finset.mem_erase.2 ⟨fun he => hzC (he ▸ hy), hCA hy⟩
  have hA' : A.erase z ∈ allMenus X := hC.mono hCA'
  rw [hlaw A hA C (Finset.mem_powerset.2 hCA), hlaw _ hA' C (Finset.mem_powerset.2 hCA')]
  by_cases hex : ∃ x ∈ A, C = notBetter v A x
  · obtain ⟨x, hx, hCx⟩ := hex
    have h1 : m A C = ρ.P A x := by
      simp only [m]
      rw [Finset.sum_eq_single_of_mem x hx, ite_eq_left hCx]
      exact fun y hy hne => ite_eq_right fun he => hne (huniq A y hy x hx (he.symm.trans hCx))
    have hvz : v x < v z := by
      refine not_le.1 fun h2 => hzC ?_
      rw [hCx]
      exact Finset.mem_filter.2 ⟨hzA, h2⟩
    have hne : x ≠ z := fun he => absurd hvz (he ▸ lt_irrefl _)
    have hx' : x ∈ A.erase z := Finset.mem_erase.2 ⟨hne, hx⟩
    have hCx' : C = notBetter v (A.erase z) x := by
      rw [hCx]
      ext y
      simp only [notBetter, Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun h2 => ⟨⟨fun he => ?_, h2.1⟩, h2.2⟩, fun h2 => ⟨h2.1.2, h2.2⟩⟩
      exact absurd (he ▸ h2.2) (not_le.2 hvz)
    have h2 : ρ.P (A.erase z) x ≤ m (A.erase z) C := by
      have h3 := Finset.single_le_sum
        (f := fun y => if C = notBetter v (A.erase z) y then ρ.P (A.erase z) y else 0)
        (fun y _ => by
          split_ifs
          · exact ρ.nonneg _ y
          · exact le_rfl) hx'
      simp only [← hCx', ↓reduceIte] at h3
      exact h3
    rw [h1]
    refine le_trans (not_lt.1 fun h3 => ?_) h2
    exact absurd (h x z ⟨A, hx, hzA, hne, h3⟩) hvz.asymm
  · have h1 : m A C = 0 := Finset.sum_eq_zero fun x hx => ite_eq_right fun he => hex ⟨x, hx, he⟩
    rw [h1]
    exact hnn _ C

omit [DecidableEq X] in
/-- An acyclic relation on a finite set is contained in the strict order of a one-to-one utility. -/
theorem exists_utility_of_acyclic [Finite X] {R : X → X → Prop}
    (h : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ v : X → ℝ, Function.Injective v ∧ ∀ x y, R x y → v y < v x := by
  classical
  have := Fintype.ofFinite X
  let r : X → X → Prop := fun x y => Relation.ReflTransGen R y x
  have hr : IsPartialOrder X r :=
    { refl := fun x => Relation.ReflTransGen.refl
      trans := fun x y z h1 h2 => h2.trans h1
      antisymm := fun x y h1 h2 => by
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 h1 with h3 | h3
        · exact h3
        · exact absurd (h3.trans_left h2) (h y) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  let v : X → ℝ := fun x => ((Finset.univ.filter fun z => s z x).card : ℝ)
  have hlt : ∀ x y, s x y → x ≠ y → v x < v y := by
    intro x y hxy hne
    refine Nat.cast_lt.2 (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, ?_⟩))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hs.trans _ _ _ hz hxy
    · intro he
      have h1 : y ∈ Finset.univ.filter fun z => s z y := by
        simpa using hs.refl y
      rw [← he] at h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact hne (hs.antisymm _ _ hxy h1)
  refine ⟨v, fun x y he => ?_, fun x y hxy => ?_⟩
  · by_contra hne
    rcases hs.total x y with h1 | h1
    · exact (hlt x y h1 hne).ne he
    · exact (hlt y x h1 (Ne.symm hne)).ne he.symm
  · refine hlt y x (hrs _ _ (Relation.ReflTransGen.single hxy)) ?_
    rintro rfl
    exact h y (Relation.TransGen.single hxy)

omit [DecidableEq X] in
/-- If `a` is not above `b` in the transitive closure of an acyclic relation, then `b` can be put
above `a` without creating a cycle. -/
theorem acyclic_insert {R : X → X → Prop} (h : ∀ x, ¬ Relation.TransGen R x x) {a b : X}
    (hne : a ≠ b) (hab : ¬ Relation.TransGen R a b) :
    ∀ x, ¬ Relation.TransGen (fun x y => R x y ∨ (x = b ∧ y = a)) x x := by
  have key : ∀ x y, Relation.TransGen (fun x y => R x y ∨ (x = b ∧ y = a)) x y →
      Relation.TransGen R x y ∨ (Relation.ReflTransGen R x b ∧ Relation.ReflTransGen R a y) := by
    intro x y hxy
    induction hxy with
    | single h1 =>
      rcases h1 with h1 | ⟨rfl, rfl⟩
      · exact Or.inl (Relation.TransGen.single h1)
      · exact Or.inr ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | tail _ h1 ih =>
      rcases h1 with h1 | ⟨rfl, rfl⟩
      · rcases ih with h2 | ⟨h2, h3⟩
        · exact Or.inl (h2.tail h1)
        · exact Or.inr ⟨h2, h3.tail h1⟩
      · refine Or.inr ⟨?_, Relation.ReflTransGen.refl⟩
        rcases ih with h2 | ⟨h2, -⟩
        · exact h2.to_reflTransGen
        · exact h2
  intro x hx
  rcases key x x hx with h1 | ⟨h1, h2⟩
  · exact h x h1
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 (h2.trans h1) with h3 | h3
    · exact hne h3.symm
    · exact hab h3

/-- Along the transitive closure of `≻*` the utility of every monotone representation falls. -/
theorem mrc_transGen {ρ : SCF X} {v : X → ℝ} (h : IsMRCUtility (allMenus X) ρ v) {x y : X}
    (hxy : Relation.TransGen (RevealedPreferred ρ) x y) : v y < v x := by
  induction hxy with
  | single h1 => exact claim_11_2_mrc_revealed h h1
  | tail _ h1 ih => exact (claim_11_2_mrc_revealed h h1).trans ih

/-- **The monotone class is characterised by acyclicity of `≻*`** (Strzalecki, p. 154; Cattaneo et
al., 2020), for a finite set `X`. -/
theorem claim_11_2_mrc_iff_acyclic [Finite X] (ρ : SCF X) :
    HasMRC (allMenus X) ρ ↔ ∀ x, ¬ Relation.TransGen (RevealedPreferred ρ) x x := by
  rw [hasMRC_iff]
  constructor
  · rintro ⟨v, hv⟩ x hx
    exact lt_irrefl _ (mrc_transGen hv hx)
  · intro h
    obtain ⟨v, hinj, hv⟩ := exists_utility_of_acyclic h
    exact ⟨v, isMRCUtility_of_agrees hinj hv⟩

/-- **What monotone consideration reveals, corrected** (Strzalecki, p. 154; Cattaneo et al., 2020),
for a finite set `X`: if `ρ` belongs to the monotone class, then the utility of `x` is above that of
`y` in all monotone representations iff `x` is above `y` in the transitive closure of `≻*`. -/
theorem claim_11_2_mrc_identified [Finite X] {ρ : SCF X} (h : HasMRC (allMenus X) ρ) (x y : X) :
    (∀ v, IsMRCUtility (allMenus X) ρ v → v y < v x) ↔
      Relation.TransGen (RevealedPreferred ρ) x y := by
  have hac := (claim_11_2_mrc_iff_acyclic ρ).1 h
  refine ⟨fun hall => ?_, fun hxy v hv => mrc_transGen hv hxy⟩
  by_contra hxy
  have hne : x ≠ y := by
    rintro rfl
    obtain ⟨v, hv⟩ := (hasMRC_iff _ ρ).1 h
    exact lt_irrefl _ (hall v hv)
  obtain ⟨v, hinj, hv⟩ := exists_utility_of_acyclic (acyclic_insert hac hne hxy)
  have h1 := hall v (isMRCUtility_of_agrees hinj fun a b hab => hv a b (Or.inl hab))
  exact lt_asymm h1 (hv y x (Or.inr ⟨rfl, rfl⟩))

/-- The choice probabilities of the counterexample on p. 154: `.9` and `.1` from `{0, 1}`, `.2` and
`.8` from `{0, 2}`, `.5` and `.5` from `{1, 2}`, and `.5`, `.3`, `.2` from `{0, 1, 2}`. -/
def chainProbabilities (A : Finset (Fin 3)) (x : Fin 3) : ℚ :=
  if x ∉ A then 0
  else if A = {0, 1} then ![9 / 10, 1 / 10, 0] x
  else if A = {0, 2} then ![1 / 5, 0, 4 / 5] x
  else if A = {1, 2} then ![0, 1 / 2, 1 / 2] x
  else if A = {0, 1, 2} then ![1 / 2, 3 / 10, 1 / 5] x
  else 1

/-- The stochastic choice function of the counterexample on p. 154. -/
noncomputable def chainChoice : SCF (Fin 3) where
  P A x := (chainProbabilities A x : ℝ)
  nonneg A x := by
    have h : ∀ A x, 0 ≤ chainProbabilities A x := by decide +kernel
    exact_mod_cast h A x
  eq_zero A x hx := by
    have h : ∀ A x, x ∉ A → chainProbabilities A x = 0 := by decide +kernel
    exact_mod_cast h A x hx
  sum_eq_one A hA := by
    have h : ∀ A : Finset (Fin 3), A.Nonempty → ∑ x ∈ A, chainProbabilities A x = 1 := by
      decide +kernel
    exact_mod_cast h A hA

/-- **The statement on p. 154 is false as printed**: `x ≻* y` is not implied if the utility of `x`
is above that of `y` in all monotone representations. In the example `0 ≻* 1` and `1 ≻* 2`, so every
monotone representation ranks `0` above `2`, but `0 ≻* 2` does not hold. -/
theorem claim_11_2_mrc_identified_printed_false : HasMRC (allMenus (Fin 3)) chainChoice ∧
    (∀ v, IsMRCUtility (allMenus (Fin 3)) chainChoice v → v 2 < v 0) ∧
      ¬ RevealedPreferred chainChoice 0 2 := by
  have hiff : ∀ x y, RevealedPreferred chainChoice x y ↔ ∃ A : Finset (Fin 3), x ∈ A ∧ y ∈ A ∧
      x ≠ y ∧ chainProbabilities (A.erase y) x < chainProbabilities A x := by
    intro x y
    refine exists_congr fun A => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    exact Rat.cast_lt
  have h01 : RevealedPreferred chainChoice 0 1 := (hiff 0 1).2 ⟨{0, 1, 2}, by decide +kernel⟩
  have h12 : RevealedPreferred chainChoice 1 2 := (hiff 1 2).2 ⟨{0, 1, 2}, by decide +kernel⟩
  have hinj : Function.Injective fun x : Fin 3 => -((x : ℕ) : ℝ) := fun x y hxy =>
    Fin.ext (Nat.cast_injective (neg_injective hxy))
  have hrep : IsMRCUtility (allMenus (Fin 3)) chainChoice fun x => -((x : ℕ) : ℝ) := by
    refine isMRCUtility_of_agrees hinj fun x y hxy => ?_
    have h : ∀ x y : Fin 3, (∃ A : Finset (Fin 3), x ∈ A ∧ y ∈ A ∧ x ≠ y ∧
        chainProbabilities (A.erase y) x < chainProbabilities A x) → (x : ℕ) < y := by
      decide +kernel
    exact neg_lt_neg (Nat.cast_lt.2 (h x y ((hiff x y).1 hxy)))
  refine ⟨(hasMRC_iff _ _).2 ⟨_, hrep⟩, fun v hv => mrc_transGen hv
    ((Relation.TransGen.single h01).tail h12), fun h => ?_⟩
  have h1 : ¬ ∃ A : Finset (Fin 3), (0 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A ∧ (0 : Fin 3) ≠ 2 ∧
      chainProbabilities (A.erase 2) 0 < chainProbabilities A 0 := by
    decide +kernel
  exact h1 ((hiff 0 2).1 h)

end Strzalecki.ConsiderationDynamic
