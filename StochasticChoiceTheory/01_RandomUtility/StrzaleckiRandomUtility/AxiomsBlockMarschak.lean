/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.RevealedStochastic
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import StrzaleckiRandomUtility.RandomUtilityForms
import StrzaleckiRandomUtility.Regularity

/-!
# Supermodularity and the Block-Marschak polynomials

Strzalecki, *Stochastic Choice Theory*, Section 2.3 (pp. 23-25): the partitions of the set of strict
preferences by the events `N(x, A)`, Axiom 2.6 (Supermodularity) and its equivalent form, Axiom 2.8
(Block and Marschak) with the recursive form of the polynomials `q(x, A)`, Möbius inversion, the
events `N*(x, A)`, equation (2.1), and Theorem 2.9.

The polynomials are those of Chambers and Echenique, `CE.StochasticChoice.blockMarschak`, indexed by
the menu instead of its complement: `q(x, A) = K_{x, Aᶜ}` (`bmPolynomial_eq_blockMarschak`).
Falmagne's theorem, that their nonnegativity is sufficient for random utility, is used by import.

A strict preference is stored as its rank function `o`, where `o y < o x` means `x ≻ y`.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory
open CE.StochasticChoice (StrictUtility blockMarschak rankedAfter strictlyAbove
  IsPreferenceDistribution)

variable {X : Type*}

/-! ### The events `N(x, A)` -/

/-- The event `N(x, A)` of strict preferences that rank `x` highest in `A` (Strzalecki, pp. 11,
23). -/
def bestEvent [Fintype X] [DecidableEq X] (A : Finset X) (x : X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun o => ∀ y ∈ A, o y ≤ o x

theorem mem_bestEvent [Fintype X] [DecidableEq X] {A : Finset X} {x : X} {o : StrictUtility X} :
    o ∈ bestEvent A x ↔ ∀ y ∈ A, o y ≤ o x := by simp [bestEvent]

/-- **The sets `N(x, A)`, `x ∈ A`, form a partition of the set of strict preferences** (Strzalecki,
p. 23, "why?"), for every menu `A`: they are nonempty, disjoint, and cover everything. -/
theorem claim_2_3_partition [Fintype X] [DecidableEq X] {A : Finset X} (hA : A.Nonempty) :
    (∀ x ∈ A, (bestEvent A x).Nonempty) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (bestEvent A x) (bestEvent A y)) ∧
        A.biUnion (bestEvent A) = Finset.univ := by
  refine ⟨fun x _ => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · obtain ⟨o, ho⟩ := exists_top_strictUtility x
    exact ⟨o, mem_bestEvent.2 fun y _ => ho y⟩
  · refine Finset.disjoint_left.2 fun o h1 h2 => hxy (o.injective (le_antisymm ?_ ?_))
    · exact mem_bestEvent.1 h2 x hx
    · exact mem_bestEvent.1 h1 y hy
  · refine Finset.eq_univ_of_forall fun o => ?_
    obtain ⟨x, ⟨hx, h⟩, -⟩ := CE.StochasticChoice.existsUnique_best o hA
    exact Finset.mem_biUnion.2 ⟨x, hx, mem_bestEvent.2 h⟩

/-- `ρ(x, A) = μ(N(x, A))` in terms of `bestEvent`. -/
theorem PreferenceRep.eq_sum_bestEvent [Fintype X] [DecidableEq X] {μ : StrictUtility X → ℝ}
    {ρ : SCF X} (h : PreferenceRep μ ρ) {A : Finset X} {x : X} (hx : x ∈ A) :
    ρ.P A x = ∑ o ∈ bestEvent A x, μ o := h.2 A trivial x hx

/-! ### Supermodularity -/

/-- **Axiom 2.6, Supermodularity** (Strzalecki, p. 23): if `x ∈ A ∩ B`, then
`ρ(x, A) + ρ(x, B) ≤ ρ(x, A ∪ B) + ρ(x, A ∩ B)`. -/
def Supermodularity [DecidableEq X] (ρ : SCF X) : Prop :=
  ∀ A B : Finset X, ∀ x ∈ A ∩ B, ρ.P A x + ρ.P B x ≤ ρ.P (A ∪ B) x + ρ.P (A ∩ B) x

/-- **Supermodularity means that the effect of adding the options `G` is smaller in a larger menu**
(Strzalecki, p. 23): for disjoint `E`, `F`, `G` and `x ∈ F`,
`ρ(x, E ∪ F) - ρ(x, E ∪ F ∪ G) ≤ ρ(x, F) - ρ(x, F ∪ G)`. -/
theorem claim_2_3_supermodular_form [DecidableEq X] (ρ : SCF X) :
    Supermodularity ρ ↔ ∀ E F G : Finset X, Disjoint E F → Disjoint F G → Disjoint E G →
      ∀ x ∈ F, ρ.P (E ∪ F) x - ρ.P (E ∪ F ∪ G) x ≤ ρ.P F x - ρ.P (F ∪ G) x := by
  constructor
  · intro h E F G _ _ hEG x hx
    have h1 := h (E ∪ F) (F ∪ G) x (by simp [hx])
    have h2 : (E ∪ F) ∪ (F ∪ G) = E ∪ F ∪ G := by
      ext a
      simp only [Finset.mem_union]
      tauto
    have h3 : (E ∪ F) ∩ (F ∪ G) = F := by
      ext a
      have : a ∈ E → a ∉ G := fun h1 => Finset.disjoint_left.1 hEG h1
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
    rw [h2, h3] at h1
    linarith
  · intro h A B x hx
    have h1 := h (A \ B) (A ∩ B) (B \ A)
      (Finset.disjoint_left.2 fun a h1 h2 => by simp at h1 h2; tauto)
      (Finset.disjoint_left.2 fun a h1 h2 => by simp at h1 h2; tauto)
      (Finset.disjoint_left.2 fun a h1 h2 => by simp at h1 h2; tauto) x hx
    have h2 : A \ B ∪ A ∩ B = A := Finset.sdiff_union_inter A B
    have h3 : A ∩ B ∪ B \ A = B := by
      rw [Finset.inter_comm, Finset.union_comm]
      exact Finset.sdiff_union_inter B A
    have h4 : A ∪ B \ A = A ∪ B := Finset.union_sdiff_self_eq_union
    rw [h2, h3, h4] at h1
    linarith

/-- **Random utility implies Supermodularity** (Strzalecki, p. 23), for an arbitrary set `X`. -/
theorem claim_2_3_supermodularity [DecidableEq X] {ρ : SCF X} (h : HasRU ρ) :
    Supermodularity ρ := by
  obtain ⟨Ω, m, P, U, h⟩ := h
  have := h.isProb
  intro A B x hx
  obtain ⟨hA, hB⟩ := Finset.mem_inter.1 hx
  rw [h.prob_eq A x hA, h.prob_eq B x hB, h.prob_eq _ x hx,
    h.prob_eq _ x (Finset.mem_union_left B hA)]
  rw [← measureReal_union_add_inter (μ := P) (s := argmaxEvent U A x)
    (measurableSet_argmaxEvent h.measurable B x), add_comm]
  have h1 : argmaxEvent U A x ∩ argmaxEvent U B x = argmaxEvent U (A ∪ B) x := by
    ext ω
    simp only [argmaxEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    exact ⟨fun h y hy => hy.elim (h.1 y) (h.2 y), fun h => ⟨fun y hy => h y (Or.inl hy),
      fun y hy => h y (Or.inr hy)⟩⟩
  rw [h1]
  refine add_le_add le_rfl (measureReal_mono (Set.union_subset ?_ ?_))
  · exact claim_2_2_event_antitone U Finset.inter_subset_left x
  · exact claim_2_2_event_antitone U Finset.inter_subset_right x

/-! ### Möbius inversion -/

variable [Fintype X] [DecidableEq X]

/-- The alternating sum `∑_{B ⊇ A} (-1)^{|B \ A|} F(B)`. -/
def moebiusSum (F : Finset X → ℝ) (A : Finset X) : ℝ :=
  ∑ B with A ⊆ B, (-1) ^ (B \ A).card * F B

/-- The alternating sum over supersets as a sum over subsets of the complement. -/
theorem moebiusSum_eq (F : Finset X → ℝ) (A : Finset X) :
    moebiusSum F A = ∑ C ∈ Aᶜ.powerset, (-1) ^ (Aᶜ.card - C.card) * F Cᶜ := by
  refine Finset.sum_nbij' compl compl ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simpa using hB
  · intro C hC
    simpa [Finset.subset_compl_comm] using hC
  · simp
  · simp
  · intro B hB
    have h1 : A ⊆ B := by simpa using hB
    have h2 : B \ A = Aᶜ \ Bᶜ := by
      ext a
      simp [and_comm]
    rw [h2, Finset.card_sdiff_of_subset (Finset.compl_subset_compl.2 h1), compl_compl]

/-- Sums over supersets as sums over subsets of the complement. -/
theorem sum_supersets_eq (g : Finset X → ℝ) (A : Finset X) :
    ∑ B with A ⊆ B, g B = ∑ C ∈ Aᶜ.powerset, g Cᶜ := by
  refine Finset.sum_nbij' compl compl ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simpa using hB
  · intro C hC
    simpa [Finset.subset_compl_comm] using hC
  · simp
  · simp
  · simp

/-- Summing the alternating sums recovers the function. -/
theorem sum_moebiusSum (F : Finset X → ℝ) (A : Finset X) :
    ∑ B with A ⊆ B, moebiusSum F B = F A := by
  rw [sum_supersets_eq]
  simp only [moebiusSum_eq, compl_compl]
  have h := CE.StochasticChoice.moebius_sum Aᶜ fun C => F Cᶜ
  simpa using h

/-- Splitting off the smallest set. -/
theorem sum_supersets_split (g : Finset X → ℝ) (A : Finset X) :
    ∑ B with A ⊆ B, g B = g A + ∑ B with A ⊂ B, g B := by
  have h : (Finset.univ.filter fun B => A ⊆ B) = insert A (Finset.univ.filter fun B => A ⊂ B) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h => (eq_or_ssubset_of_subset h).imp Eq.symm id,
      fun h => h.elim (fun h => h ▸ subset_rfl) fun h => h.subset⟩
  rw [h, Finset.sum_insert (by simp)]

/-- Two functions with the same sums over supersets are equal. -/
theorem eq_of_sum_supersets {f g : Finset X → ℝ}
    (h : ∀ A : Finset X, ∑ B with A ⊆ B, f B = ∑ B with A ⊆ B, g B) : f = g := by
  have h1 : ∀ n, ∀ A : Finset X, Aᶜ.card = n → f A = g A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA
      have h2 := h A
      rw [sum_supersets_split, sum_supersets_split] at h2
      have h3 : ∑ B with A ⊂ B, f B = ∑ B with A ⊂ B, g B := by
        refine Finset.sum_congr rfl fun B hB => ih _ ?_ B rfl
        rw [← hA]
        exact Finset.card_lt_card (Finset.compl_ssubset_compl.2 (Finset.mem_filter.1 hB).2)
      linarith
  exact funext fun A => h1 _ A rfl

/-- **Möbius inversion on the lattice of subsets** (Strzalecki, p. 24): `F(A) = ∑_{B ⊇ A} f(B)` for
all `A` iff `f(A) = ∑_{B ⊇ A} (-1)^{|B \ A|} F(B)` for all `A`. -/
theorem claim_2_3_moebius (f F : Finset X → ℝ) :
    (∀ A, F A = ∑ B with A ⊆ B, f B) ↔ ∀ A, f A = ∑ B with A ⊆ B, (-1) ^ (B \ A).card * F B := by
  constructor
  · intro h
    exact congrFun (eq_of_sum_supersets fun A => (h A).symm.trans (sum_moebiusSum F A).symm)
  · intro h A
    have h1 : f = moebiusSum F := funext h
    rw [h1, sum_moebiusSum]

omit [Fintype X] [DecidableEq X] in
open Classical in
/-- **Möbius inversion on a finite partially ordered set** (Strzalecki, p. 24): there is a function
`m : T × T → ℝ` such that `F(t) = ∑_{s ≥ t} f(s)` for all `t` implies
`f(t) = ∑_{s ≥ t} m(t, s) F(s)`. -/
theorem claim_2_3_moebius_poset (T : Type*) [Fintype T] [PartialOrder T] :
    ∃ m : T → T → ℝ, ∀ f F : T → ℝ, (∀ t, F t = ∑ s with t ≤ s, f s) →
      ∀ t, f t = ∑ s with t ≤ s, m t s * F s := by
  let _ : Fintype (WithTop T) := inferInstanceAs (Fintype (Option T))
  let _ : LocallyFiniteOrder (WithTop T) := Fintype.toLocallyFiniteOrder
  refine ⟨fun t s => IncidenceAlgebra.mu ℝ (t : WithTop T) (s : WithTop T), fun f F h t => ?_⟩
  have hI : ∀ (t : T) (g : WithTop T → ℝ), g ⊤ = 0 →
      ∑ s ∈ Finset.Ici (t : WithTop T), g s = ∑ s with t ≤ s, g (s : WithTop T) := by
    intro t g hg
    have h1 : Finset.Ici (t : WithTop T) = Finset.univ.filter fun s => (t : WithTop T) ≤ s := by
      ext s
      simp
    rw [h1, Finset.sum_filter, Finset.sum_filter]
    have h2 : (if (t : WithTop T) ≤ (⊤ : WithTop T) then g ⊤ else 0) = 0 := by
      split_ifs
      · exact hg
      · rfl
    refine (Fintype.sum_option (α := T) _).trans ((congrArg₂ (· + ·) h2 ?_).trans (zero_add _))
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : t ≤ s
    · exact (ite_eq_left (WithTop.coe_le_coe.2 hs)).trans (ite_eq_left hs).symm
    · exact (ite_eq_right fun h => hs (WithTop.coe_le_coe.1 h)).trans (ite_eq_right hs).symm
  have key := IncidenceAlgebra.moebius_inversion_top (𝕜 := ℝ) (α := WithTop T)
    (fun s => s.recTopCoe 0 f) (fun s => s.recTopCoe 0 F) (fun s => ?_) (t : WithTop T)
  · rw [hI t _ (by simp)] at key
    simpa using key
  · induction s using WithTop.recTopCoe with
    | top => simp
    | coe s =>
      rw [hI s _ (by simp)]
      simpa using h s

/-! ### Block-Marschak polynomials -/

/-- The **Block-Marschak polynomial** `q(x, A) = ∑_{B ⊇ A} (-1)^{|B \ A|} ρ(x, B)` (Strzalecki,
p. 24). -/
def bmPolynomial (P : Finset X → X → ℝ) (x : X) (A : Finset X) : ℝ :=
  ∑ B with A ⊆ B, (-1) ^ (B \ A).card * P B x

/-- The polynomials of Strzalecki are those of Chambers and Echenique for the complement of the
menu. -/
theorem bmPolynomial_eq_blockMarschak (P : Finset X → X → ℝ) (x : X) (A : Finset X) :
    bmPolynomial P x A = blockMarschak P x Aᶜ := by
  rw [CE.StochasticChoice.blockMarschak_eq_sum_powerset]
  exact moebiusSum_eq (fun B => P B x) A

/-- **Axiom 2.8, Block and Marschak** (Strzalecki, p. 24): `q(x, A) ≥ 0` for all `x ∈ A`. -/
def BlockMarschakAxiom (ρ : SCF X) : Prop := ∀ A : Finset X, ∀ x ∈ A, 0 ≤ bmPolynomial ρ.P x A

/-- Axiom 2.8 in terms of the polynomials of Chambers and Echenique. -/
theorem blockMarschakAxiom_iff (ρ : SCF X) :
    BlockMarschakAxiom ρ ↔ ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak ρ.P x A := by
  simp only [BlockMarschakAxiom, bmPolynomial_eq_blockMarschak]
  exact ⟨fun h A x hx => by simpa using h Aᶜ x hx, fun h A x hx => h Aᶜ x (by simpa using hx)⟩

/-- **The recursive definition of the polynomials** (Strzalecki, p. 24):
`q(x, A) = ρ(x, A) - ∑_{B ⊋ A} q(x, B)`, in particular `q(x, X) = ρ(x, X)`, and this recursion has
no other solution. -/
theorem claim_2_3_recursive (P : Finset X → X → ℝ) (x : X) :
    bmPolynomial P x Finset.univ = P Finset.univ x ∧
      ∀ q : Finset X → ℝ, (∀ A, q A = P A x - ∑ B with A ⊂ B, q B) ↔ q = bmPolynomial P x := by
  have h1 : ∀ A, ∑ B with A ⊆ B, bmPolynomial P x B = P A x := sum_moebiusSum fun B => P B x
  have h2 : ∀ q : Finset X → ℝ,
      (∀ A, q A = P A x - ∑ B with A ⊂ B, q B) ↔ q = bmPolynomial P x := by
    intro q
    constructor
    · intro h
      refine eq_of_sum_supersets fun A => ?_
      rw [h1, sum_supersets_split, h A]
      ring
    · rintro rfl A
      rw [← h1 A, sum_supersets_split]
      ring
  refine ⟨?_, h2⟩
  have h3 := (h2 _).2 rfl Finset.univ
  have h4 : (Finset.univ.filter fun B : Finset X => Finset.univ ⊂ B) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun B _ hB => hB.2 (Finset.subset_univ B)
  rwa [h4, Finset.sum_empty, sub_zero] at h3

/-! ### The events `N*(x, A)` and equation (2.1) -/

/-- The event `N*(x, A)` (Strzalecki, p. 24): `z ≻ x ≻ y` for all `z ∉ A` and all `y ∈ A`,
`y ≠ x`. -/
def starEvent (A : Finset X) (x : X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun o => (∀ z ∈ Aᶜ, o x < o z) ∧ ∀ y ∈ A, y ≠ x → o y < o x

/-- `N*(x, A)` is the event `M_{x, Aᶜ}` of Chambers and Echenique. -/
theorem starEvent_eq_rankedAfter (A : Finset X) (x : X) :
    starEvent A x = rankedAfter x Aᶜ := by
  ext o
  simp only [starEvent, rankedAfter, Finset.mem_filter, Finset.mem_univ, true_and, compl_compl]
  refine and_congr_right fun _ => ⟨fun h y hy => ?_, fun h y hy hne => ?_⟩
  · by_cases hne : y = x
    · rw [hne]
    · exact (h y hy hne).le
  · exact lt_of_le_of_ne (h y hy) fun he => hne (o.injective he)

/-- `N*(x, A)` consists of the preferences for which the options better than `x` are exactly those
outside `A`. -/
theorem mem_starEvent {A : Finset X} {x : X} {o : StrictUtility X} :
    o ∈ starEvent A x ↔ strictlyAbove o x = Aᶜ := by
  rw [starEvent_eq_rankedAfter, CE.StochasticChoice.mem_rankedAfter_iff]

/-- **The events `N*`** (Strzalecki, p. 24): `N*(x, A) ⊆ N(x, A)`, and `N(x, A)` is the union of the
events `N*(x, B)`, `B ⊇ A`, which are disjoint. -/
theorem claim_2_3_star_events (A : Finset X) (x : X) :
    starEvent A x ⊆ bestEvent A x ∧
      bestEvent A x = (Finset.univ.filter fun B => A ⊆ B).biUnion (fun B => starEvent B x) ∧
        ∀ B C : Finset X, B ≠ C → Disjoint (starEvent B x) (starEvent C x) := by
  have h : ∀ o : StrictUtility X, o ∈ bestEvent A x ↔ A ⊆ (strictlyAbove o x)ᶜ := by
    intro o
    rw [mem_bestEvent, Finset.subset_compl_comm, ← CE.StochasticChoice.best_compl_iff, compl_compl]
  refine ⟨fun o ho => ?_, ?_, fun B C hBC => ?_⟩
  · rw [h, mem_starEvent.1 ho, compl_compl]
  · ext o
    simp only [h, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_starEvent]
    exact ⟨fun ho => ⟨_, ho, (compl_compl _).symm⟩, fun ⟨B, hB, ho⟩ => by rwa [ho, compl_compl]⟩
  · refine Finset.disjoint_left.2 fun o h1 h2 => hBC (compl_injective ?_)
    exact (mem_starEvent.1 h1).symm.trans (mem_starEvent.1 h2)

/-- **Equation (2.1)** (Strzalecki, p. 24): if the distribution `μ` over strict preferences
represents `ρ`, then `μ(N*(x, A)) = q(x, A)` for `x ∈ A`. -/
theorem equation_2_1 {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : PreferenceRep μ ρ) {A : Finset X}
    {x : X} (hx : x ∈ A) : ∑ o ∈ starEvent A x, μ o = bmPolynomial ρ.P x A := by
  rw [bmPolynomial_eq_blockMarschak, starEvent_eq_rankedAfter]
  exact ((CE.StochasticChoice.proposition_7_3 ρ h.1).1 h Aᶜ x (by simpa using hx)).symm

/-- **Equation (2.1) characterizes the representations** (Strzalecki, p. 25; Proposition 7.3 of
Chambers and Echenique): the distribution `μ` over strict preferences represents `ρ` iff (2.1)
holds, and so `ρ ∼ RU` iff there is a `μ` with (2.1). -/
theorem claim_2_3_equation_2_1_iff (ρ : SCF X) :
    (∀ μ : StrictUtility X → ℝ, IsPreferenceDistribution μ → (PreferenceRep μ ρ ↔
      ∀ A : Finset X, ∀ x ∈ A, ∑ o ∈ starEvent A x, μ o = bmPolynomial ρ.P x A)) ∧
    (HasRU ρ ↔ ∃ μ : StrictUtility X → ℝ, IsPreferenceDistribution μ ∧
      ∀ A : Finset X, ∀ x ∈ A, ∑ o ∈ starEvent A x, μ o = bmPolynomial ρ.P x A) := by
  have h : ∀ μ : StrictUtility X → ℝ, IsPreferenceDistribution μ → (PreferenceRep μ ρ ↔
      ∀ A : Finset X, ∀ x ∈ A, ∑ o ∈ starEvent A x, μ o = bmPolynomial ρ.P x A) := by
    refine fun μ hμ => ⟨fun h A x hx => equation_2_1 h hx, fun h => ?_⟩
    refine (CE.StochasticChoice.proposition_7_3 ρ hμ).2 fun A x hx => ?_
    have h1 := h Aᶜ x hx
    rw [bmPolynomial_eq_blockMarschak, starEvent_eq_rankedAfter, compl_compl] at h1
    exact h1.symm
  refine ⟨h, ?_⟩
  rw [← hasPreferenceRep_iff_hasRU]
  exact ⟨fun ⟨μ, hμ⟩ => ⟨μ, hμ.1, (h μ hμ.1).1 hμ⟩, fun ⟨μ, hμ, he⟩ => ⟨μ, (h μ hμ).2 he⟩⟩

/-- **Theorem 2.9** (Strzalecki, p. 24; Block and Marschak): for a finite set `X`, if `ρ ∼ RU`, then
all Block-Marschak polynomials `q(x, A)`, `x ∈ A`, are nonnegative. -/
theorem theorem_2_9 {ρ : SCF X} (h : HasRU ρ) : BlockMarschakAxiom ρ := by
  obtain ⟨μ, hμ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 h
  intro A x hx
  rw [← equation_2_1 hμ hx]
  exact Finset.sum_nonneg fun o _ => hμ.1.1 o

/-- **Axiom 2.8 characterizes random utility** (Theorem 2.12, (i) iff (ii); Falmagne): this is
`CE.StochasticChoice.theorem_7_2_I_III` with Proposition 1.9. -/
theorem blockMarschakAxiom_iff_hasRU (ρ : SCF X) : BlockMarschakAxiom ρ ↔ HasRU ρ := by
  rw [blockMarschakAxiom_iff, ← hasPreferenceRep_iff_hasRU]
  exact (CE.StochasticChoice.theorem_7_2_I_III ρ).symm

end Strzalecki.RandomUtility
