/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.Definitions
import CERationalDemand.Definitions

/-!
# Strong rationalization and the strong axiom

Chambers and Echenique, *Revealed Preference Theory*, §3.2, pp. 47-48: strong rationalization, the
strong revealed preference pair, SARP, Theorem 3.9, Remark 3.10 and Lemma 3.11, and the remarks on
single-valued demand.

Theorem 3.9 and Remark 3.10 hold for any set `X` of bundles and any family of observations, finite
or not. The proof of Lemma 3.11, which the book omits, is `strong_dominance_acyclic`: it is stated
for any order pair that is stable under lowering the second bundle, so that it also covers the pair
of GARP.
-/

namespace CE.RationalDemand

open CE.Foundations
open Relation (ReflTransGen)

namespace Dataset

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The second member `≻ˢ` of the strong revealed preference pair (Chambers-Echenique, p. 48). The
first member `≽ˢ` is the same relation as `≽ᴿ`, that is `Revealed`. -/
def StrongStrict (D : Dataset κ X) (x y : ι → ℝ) : Prop := D.Revealed x y ∧ x ≠ y

/-- The **strong axiom of revealed preference** (p. 48). -/
def SARP (D : Dataset κ X) : Prop := AcyclicPair D.Revealed D.StrongStrict

/-- `R` **strongly rationalizes** the dataset (p. 47): the observed bundle is strictly better than
every other affordable bundle. -/
def StronglyRationalizes (R : X → X → Prop) (D : Dataset κ X) : Prop :=
  ∀ k, ∀ y : X, D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k → (y : ι → ℝ) ≠ D.x k →
    StrictPart R ⟨D.x k, D.mem k⟩ y

/-- The dataset is **strongly rationalizable** (p. 47). -/
def StronglyRationalizable (D : Dataset κ X) : Prop :=
  ∃ R : X → X → Prop, IsPreference R ∧ StronglyRationalizes R D

/-- The utility `u` **strongly rationalizes** the dataset. -/
def UtilityStronglyRationalizes (u : (ι → ℝ) → ℝ) (D : Dataset κ X) : Prop :=
  ∀ k, ∀ y ∈ X, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ≠ D.x k → u y < u (D.x k)

end Dataset

/-! ### Prices and dominance -/

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

theorem strong_dot_le {p x y : ι → ℝ} (hp : ∀ i, 0 < p i) (h : x ≤ y) : p ⬝ᵥ x ≤ p ⬝ᵥ y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i).le

theorem strong_dot_lt {p x y : ι → ℝ} (hp : ∀ i, 0 < p i) (h : x < y) : p ⬝ᵥ x < p ⬝ᵥ y := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hp j).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (hp i)⟩

theorem Dataset.strong_isOrderPair (D : Dataset κ X) : IsOrderPair D.Revealed D.StrongStrict :=
  fun _ _ h => h.1

theorem Dataset.garp_isOrderPair (D : Dataset κ X) :
    IsOrderPair D.Revealed D.StrictlyRevealed :=
  fun _ _ ⟨k, hk, h⟩ => ⟨k, hk, h.le⟩

theorem Dataset.revealed_of_le (D : Dataset κ X) {x y z : ι → ℝ} (h : D.Revealed x y)
    (hz : z ≤ y) : D.Revealed x z :=
  let ⟨k, hk, hy⟩ := h
  ⟨k, hk, (strong_dot_le (D.price_pos k) hz).trans hy⟩

theorem Dataset.strictlyRevealed_of_lt (D : Dataset κ X) {x y z : ι → ℝ} (h : D.Revealed x y)
    (hz : z < y) : D.StrictlyRevealed x z :=
  let ⟨k, hk, hy⟩ := h
  ⟨k, hk, (strong_dot_lt (D.price_pos k) hz).trans_le hy⟩

/-- Strict revealed preference is part of the strong strict relation: the strong pair extends the
revealed preference pair, so SARP implies GARP. -/
theorem Dataset.strongStrict_of_strictlyRevealed (D : Dataset κ X) {x y : ι → ℝ}
    (h : D.StrictlyRevealed x y) : D.StrongStrict x y := by
  obtain ⟨k, rfl, h⟩ := h
  exact ⟨⟨k, rfl, h.le⟩, fun he => (he ▸ h).false⟩

/-- SARP implies GARP. -/
theorem Dataset.SARP.garp {D : Dataset κ X} (h : D.SARP) : D.GARP :=
  h.of_extends ⟨fun _ _ => id, fun _ _ => D.strongStrict_of_strictlyRevealed⟩

/-! ### Lemma 3.11 -/

/-- The argument behind Lemma 3.11. Let `⟨S, P⟩` be acyclic, let `S` be stable under lowering the
second alternative, and let lowering it strictly in `S`, or weakly in `P`, give `P`. Then adding the
order of the space keeps the pair acyclic. -/
theorem strong_dominance_acyclic {A : Type*} [Preorder A] {S P : A → A → Prop}
    (h : AcyclicPair S P) (h1 : ∀ x y z, S x y → z ≤ y → S x z)
    (h2 : ∀ x y z, S x y → z < y → P x z) (h3 : ∀ x y z, P x y → z ≤ y → P x z) :
    AcyclicPair (fun x y => S x y ∨ y ≤ x) (fun x y => P x y ∨ y < x) := by
  have key : ∀ x y, ReflTransGen (fun x y => S x y ∨ y ≤ x) x y →
      y ≤ x ∨ ∃ a b, a ≤ x ∧ ReflTransGen S a b ∧ S b y := by
    intro x y hxy
    induction hxy with
    | refl => exact Or.inl le_rfl
    | @tail y c _ hyc ih =>
      rcases hyc with hyc | hyc
      · rcases ih with ih | ⟨a, b, ha, hab, hby⟩
        · exact Or.inr ⟨y, y, ih, ReflTransGen.refl, hyc⟩
        · exact Or.inr ⟨a, y, ha, hab.tail hby, hyc⟩
      · rcases ih with ih | ⟨a, b, ha, hab, hby⟩
        · exact Or.inl (hyc.trans ih)
        · exact Or.inr ⟨a, b, ha, hab, h1 b y c hby hyc⟩
  intro x y hxy hyx
  rcases key x y hxy with hle | ⟨a, b, ha, hab, hby⟩
  · rcases hyx with hyx | hyx
    · exact h y y ReflTransGen.refl (h3 y x y hyx hle)
    · exact (hyx.trans_le hle).false
  · rcases hyx with hyx | hyx
    · exact h a y (hab.tail hby) (h3 y x a hyx ha)
    · exact h a b hab (h2 b y a hby (ha.trans_lt hyx))

/-- **Lemma 3.11** (Chambers-Echenique, p. 48): if the strong revealed preference pair is acyclic,
so is the pair `⟨≽ˢ ∪ ≥, ≻ˢ ∪ >⟩`. -/
theorem lemma_3_11 (D : Dataset κ X) (h : D.SARP) :
    AcyclicPair (fun x y => D.Revealed x y ∨ y ≤ x) (fun x y => D.StrongStrict x y ∨ y < x) := by
  refine strong_dominance_acyclic h (fun x y z hxy hz => D.revealed_of_le hxy hz)
    (fun x y z hxy hz => D.strongStrict_of_strictlyRevealed (D.strictlyRevealed_of_lt hxy hz))
    fun x y z hxy hz => ⟨D.revealed_of_le hxy.1 hz, fun he => ?_⟩
  obtain ⟨⟨k, rfl, hk⟩, hne⟩ := hxy
  subst he
  exact ((strong_dot_lt (D.price_pos k) (lt_of_le_of_ne hz hne)).trans_le hk).false

/-- The same for the pair of GARP. -/
theorem garp_dominance_acyclic (D : Dataset κ X) (h : D.GARP) :
    AcyclicPair (fun x y => D.Revealed x y ∨ y ≤ x)
      (fun x y => D.StrictlyRevealed x y ∨ y < x) :=
  strong_dominance_acyclic h (fun _ _ _ hxy hz => D.revealed_of_le hxy hz)
    (fun _ _ _ hxy hz => D.strictlyRevealed_of_lt hxy hz)
    fun _ _ _ ⟨k, hk, hy⟩ hz => ⟨k, hk, (strong_dot_le (D.price_pos k) hz).trans_lt hy⟩

omit [Fintype ι] in
/-- From an acyclic pair that contains dominance to a strictly monotonic preference on `X`. -/
theorem strong_exists_preference {S P : (ι → ℝ) → (ι → ℝ) → Prop} (hSP : IsOrderPair S P)
    (h : AcyclicPair (fun x y => S x y ∨ y ≤ x) (fun x y => P x y ∨ y < x))
    (X : Set (ι → ℝ)) :
    ∃ B : X → X → Prop, IsPreference B ∧ StrictlyMonotonicPref B ∧
      (∀ x y : X, S x y → B x y) ∧ ∀ x y : X, P x y → StrictPart B x y := by
  have hop : IsOrderPair (fun x y : X => S x y ∨ (y : ι → ℝ) ≤ x)
      (fun x y : X => P x y ∨ (y : ι → ℝ) < x) :=
    fun x y hxy => hxy.imp (hSP _ _) le_of_lt
  have hac : AcyclicPair (fun x y : X => S x y ∨ (y : ι → ℝ) ≤ x)
      (fun x y : X => P x y ∨ (y : ι → ℝ) < x) :=
    fun x y hxy => h x y (ReflTransGen.lift Subtype.val (fun _ _ => id) _ _ hxy)
  obtain ⟨B, hB, h1, h2⟩ := (theorem_1_5 hop).2 hac
  exact ⟨B, hB, fun x y hxy => h2 x y (Or.inr hxy), fun x y hxy => h1 x y (Or.inl hxy),
    fun x y hxy => h2 x y (Or.inl hxy)⟩

/-- On a consumption space with at least one good, strictly monotonic preferences are locally
nonsatiated. -/
theorem strong_locallyNonsatiated [Nonempty ι] (hX : IsConsumptionSpace X) {R : X → X → Prop}
    (hR : StrictlyMonotonicPref R) : LocallyNonsatiated R := by
  intro x ε hε
  obtain ⟨δ, h0, h1, h2⟩ := hX.add_mem x x.2 ε hε
  refine ⟨⟨_, h2⟩, (dist_pi_lt_iff hε).2 fun i => ?_, hR _ _ ?_⟩
  · simpa [Real.dist_eq, abs_of_pos h0] using h1
  · exact lt_of_strongLT fun i => by simpa using h0

/-! ### Theorem 3.9 and Remark 3.10 -/

/-- A strong rationalization is a weak one. -/
theorem Dataset.StronglyRationalizes.weakly {D : Dataset κ X} {R : X → X → Prop}
    (hR : IsPreference R) (h : D.StronglyRationalizes R) : D.WeaklyRationalizes R := by
  intro k y hy
  by_cases hne : (y : ι → ℝ) = D.x k
  · obtain rfl : y = ⟨D.x k, D.mem k⟩ := Subtype.ext hne
    exact hR.refl _
  · exact (h k y hy hne).1

/-- Chains of revealed preference comparisons that end in `X` are respected by every weak
rationalization. -/
theorem strong_chain {D : Dataset κ X} {R : X → X → Prop} (hR : IsPreference R)
    (h : D.WeaklyRationalizes R) {x y : ι → ℝ} (hxy : ReflTransGen D.Revealed x y) (hy : y ∈ X) :
    ∃ hx : x ∈ X, R ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction hxy using ReflTransGen.head_induction_on with
  | refl => exact ⟨hy, hR.refl _⟩
  | head hab _ ih =>
    obtain ⟨hb, hby⟩ := ih
    obtain ⟨k, rfl, hk⟩ := hab
    exact ⟨D.mem k, hR.trans _ _ _ (h k ⟨_, hb⟩ hk) hby⟩

/-- Necessity in Theorem 3.9. -/
theorem Dataset.StronglyRationalizes.sarp {D : Dataset κ X} {R : X → X → Prop}
    (hR : IsPreference R) (h : D.StronglyRationalizes R) : D.SARP := by
  rintro x y hxy ⟨⟨k, rfl, hk⟩, hne⟩
  obtain ⟨hx, hxk⟩ := strong_chain hR (h.weakly hR) hxy (D.mem k)
  exact (h k ⟨x, hx⟩ hk hne.symm).2 hxk

/-- **Remark 3.10** (Chambers-Echenique, p. 48): the dataset satisfies SARP iff it has a strictly
monotonic strong rationalization. -/
theorem remark_3_10 (D : Dataset κ X) :
    (∃ R : X → X → Prop, IsPreference R ∧ StrictlyMonotonicPref R ∧ D.StronglyRationalizes R) ↔
      D.SARP := by
  constructor
  · rintro ⟨R, hR, -, h⟩
    exact h.sarp hR
  · intro h
    obtain ⟨B, hB, hm, -, hs⟩ := strong_exists_preference D.strong_isOrderPair (lemma_3_11 D h) X
    exact ⟨B, hB, hm, fun k y hy hne => hs _ _ ⟨⟨k, rfl, hy⟩, fun he => hne he.symm⟩⟩

/-- **Theorem 3.9** (Chambers-Echenique, p. 48): a dataset is strongly rationalizable iff it
satisfies SARP. -/
theorem theorem_3_9 (D : Dataset κ X) : D.StronglyRationalizable ↔ D.SARP :=
  ⟨fun ⟨_, hR, h⟩ => h.sarp hR, fun h =>
    let ⟨R, hR, _, hs⟩ := (remark_3_10 D).2 h
    ⟨R, hR, hs⟩⟩

/-! ### Single-valued demand -/

/-- Strong rationalization means that the observed bundle is the whole demand set at the observed
prices and income: strong rationalization extends the data to a demand function, p. 47. -/
theorem claim_3_2_demand_singleton (D : Dataset κ X) {R : X → X → Prop} (hR : IsPreference R) :
    D.StronglyRationalizes R ↔ ∀ k, {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k ∧
      ∀ z : X, StrictPart R z y → D.p k ⬝ᵥ D.x k < D.p k ⬝ᵥ (z : ι → ℝ)} =
        {⟨D.x k, D.mem k⟩} := by
  constructor
  · intro h k
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨le_rfl, fun z hz => ?_⟩, fun y hy => ?_⟩
    · by_contra hle
      have hne : (z : ι → ℝ) ≠ D.x k := by
        intro he
        obtain rfl : z = ⟨D.x k, D.mem k⟩ := Subtype.ext he
        exact hz.2 hz.1
      exact hz.2 (h k z (not_lt.1 hle) hne).1
    · by_contra hne
      exact (hy.2 _ (h k y hy.1 fun he => hne (Subtype.ext he))).false
  · intro h k y hy hne
    have hk : (⟨D.x k, D.mem k⟩ : X) ∈ {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k ∧
        ∀ z : X, StrictPart R z y → D.p k ⬝ᵥ D.x k < D.p k ⬝ᵥ (z : ι → ℝ)} := by
      rw [h k]
      rfl
    have hge : R ⟨D.x k, D.mem k⟩ y := by
      by_contra hn
      exact absurd hy (not_le.2 (hk.2 y (hR.complete.strictPart_iff.2 hn)))
    refine ⟨hge, fun hyk => hne ?_⟩
    have hmem : y ∈ {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k ∧
        ∀ z : X, StrictPart R z y → D.p k ⬝ᵥ D.x k < D.p k ⬝ᵥ (z : ι → ℝ)} :=
      ⟨hy, fun z hz => hk.2 z (hR.trans.strict_weak hz hyk)⟩
    rw [h k] at hmem
    exact congrArg Subtype.val hmem

/-- The choice function of a dataset (pp. 36, 47): the budgets are the observed budget sets, and
the bundles bought at a budget are chosen from it. -/
def strongChoice (D : Dataset κ X) : CE.AbstractChoice.ChoiceFunction X where
  budgets := {B | ∃ k, B = {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k}}
  choice B := {x | ∃ k, B = {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k} ∧
    (x : ι → ℝ) = D.x k}
  budget_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨D.x k, D.mem k⟩, le_refl (D.p k ⬝ᵥ D.x k)⟩
  choice_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨D.x k, D.mem k⟩, k, rfl, rfl⟩
  choice_subset := by
    rintro _ - x ⟨k, rfl, hx⟩
    exact (congrArg (D.p k ⬝ᵥ ·) hx).le

/-- When the choice is single-valued, strong rationalization is the notion of Section 2.1,
p. 47. -/
theorem claim_3_2_consistent_with_2_1 (D : Dataset κ X) {R : X → X → Prop} (hR : IsPreference R)
    (hs : (strongChoice D).SingleValued) :
    D.StronglyRationalizes R ↔
      CE.AbstractChoice.ChoiceFunction.StronglyRationalizes R (strongChoice D) := by
  constructor
  · rintro h _ ⟨k, rfl⟩
    ext z
    constructor
    · rintro ⟨j, hB, hz⟩
      obtain rfl : z = ⟨D.x j, D.mem j⟩ := Subtype.ext hz
      rw [hB]
      exact ⟨le_refl (D.p j ⬝ᵥ D.x j), fun y hy => h.weakly hR j y hy⟩
    · rintro ⟨hz, hbest⟩
      refine ⟨k, rfl, ?_⟩
      by_contra hne
      exact (h k z hz hne).2 (hbest ⟨D.x k, D.mem k⟩ (le_refl (D.p k ⬝ᵥ D.x k)))
  · intro h k y hy hne
    have hB := h _ ⟨k, rfl⟩
    have hk : (⟨D.x k, D.mem k⟩ : X) ∈ (strongChoice D).choice
        {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k} := ⟨k, rfl, rfl⟩
    have hk' := hk
    rw [hB] at hk'
    refine ⟨hk'.2 y hy, fun hyk => hne ?_⟩
    have hmem : y ∈ (strongChoice D).choice
        {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k} := by
      rw [hB]
      exact ⟨hy, fun z hz => hR.trans _ _ _ hyk (hk'.2 z hz)⟩
    obtain ⟨w, hw⟩ := hs _ ⟨k, rfl⟩
    rw [hw] at hk hmem
    exact congrArg Subtype.val (hmem.trans hk.symm)

/-- The dataset with two different bundles bought at the same prices and income, p. 47: a strictly
monotonic preference that is indifferent between the two weakly rationalizes it, but it is not
strongly rationalizable. -/
theorem claim_3_2_weak_not_strong (D : Dataset Bool X) (hp : D.p true = D.p false)
    (hx : D.x true ≠ D.x false) (hm : D.p true ⬝ᵥ D.x true = D.p false ⬝ᵥ D.x false) :
    (∃ R : X → X → Prop, IsPreference R ∧ StrictlyMonotonicPref R ∧ D.WeaklyRationalizes R ∧
      IndiffPart R ⟨D.x true, D.mem true⟩ ⟨D.x false, D.mem false⟩) ∧
    ¬ D.StronglyRationalizable := by
  constructor
  · have hu := represents_self (fun y : X => D.p true ⬝ᵥ (y : ι → ℝ))
    refine ⟨_, hu.isPreference, fun x y hxy => hu.strict_iff.2
      (strong_dot_lt (D.price_pos true) hxy), fun k y hy => ?_, hu.indiff_iff.2 ?_⟩
    · cases k
      · rwa [← hp] at hy
      · exact hy
    · change D.p true ⬝ᵥ D.x true = D.p true ⬝ᵥ D.x false
      rw [hm, hp]
  · rintro ⟨R, -, h⟩
    refine (h true ⟨D.x false, D.mem false⟩ ?_ hx.symm).2
      (h false ⟨D.x true, D.mem true⟩ ?_ hx).1
    · exact (hm.trans (by rw [hp])).ge
    · change D.p false ⬝ᵥ D.x true ≤ _
      rw [← hp, hm, hp]

/-- A strictly quasiconcave utility has at most one maximiser on a budget, p. 48. -/
theorem claim_3_2_strictQuasiconcave_single {u : (ι → ℝ) → ℝ} (hu : StrictQuasiconcaveOn X u)
    {p : ι → ℝ} {m : ℝ} {x y : ι → ℝ} (hx : x ∈ X) (hy : y ∈ X) (hpx : p ⬝ᵥ x ≤ m)
    (hpy : p ⬝ᵥ y ≤ m) (hxm : ∀ z ∈ X, p ⬝ᵥ z ≤ m → u z ≤ u x)
    (hym : ∀ z ∈ X, p ⬝ᵥ z ≤ m → u z ≤ u y) : x = y := by
  by_contra hne
  have h := hu.2 x hx y hy hne (1 / 2) (by norm_num) (by norm_num)
  have hz : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y ∈ X :=
    hu.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hpz : p ⬝ᵥ ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y) ≤ m := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith
  exact absurd h (not_lt.2 (le_min (hxm _ hz hpz) (hym _ hz hpz)))

/-- Under a strictly quasiconcave utility, weak and strong rationalization are the same, p. 48. -/
theorem claim_3_2_strictQuasiconcave_strong (D : Dataset κ X) {u : (ι → ℝ) → ℝ}
    (hu : StrictQuasiconcaveOn X u) :
    D.UtilityRationalizes u ↔ D.UtilityStronglyRationalizes u := by
  constructor
  · intro h k y hy hle hne
    refine lt_of_le_of_ne (h k y hy hle) fun he => hne ?_
    exact claim_3_2_strictQuasiconcave_single hu hy (D.mem k) hle le_rfl
      (fun z hz hzm => he ▸ h k z hz hzm) (h k)
  · intro h k y hy hle
    rcases eq_or_ne y (D.x k) with rfl | hne
    · exact le_rfl
    · exact (h k y hy hle hne).le

omit [Fintype ι] in
/-- A strictly concave function is strictly quasiconcave, p. 48. -/
theorem strong_strictQuasiconcaveOn {u : (ι → ℝ) → ℝ} (hu : StrictConcaveOn ℝ X u) :
    StrictQuasiconcaveOn X u := by
  refine ⟨hu.1, fun y hy z hz hyz t h0 h1 => ?_⟩
  have h := hu.2 hy hz hyz h0 (sub_pos.2 h1) (by ring)
  refine lt_of_le_of_lt ?_ h
  rw [smul_eq_mul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left (u y) (u z)) h0.le,
    mul_le_mul_of_nonneg_left (min_le_right (u y) (u z)) (sub_pos.2 h1).le]

/-- A utility that strongly rationalizes the data gives a strong rationalization. -/
theorem Dataset.UtilityStronglyRationalizes.preference {D : Dataset κ X} {u : (ι → ℝ) → ℝ}
    (h : D.UtilityStronglyRationalizes u) :
    D.StronglyRationalizes (fun x y : X => u y ≤ u x) := fun k y hy hne =>
  (represents_self (fun y : X => u y)).strict_iff.2 (h k y y.2 hy hne)

/-- A utility strongly rationalizes only data that satisfy SARP. -/
theorem Dataset.UtilityStronglyRationalizes.sarp {D : Dataset κ X} {u : (ι → ℝ) → ℝ}
    (h : D.UtilityStronglyRationalizes u) : D.SARP :=
  h.preference.sarp (represents_self (fun y : X => u y)).isPreference

/-- The nonnegative orthant `ℝⁿ₊` is a consumption space. -/
theorem strong_orthant (ι : Type*) : IsConsumptionSpace (Set.Ici (0 : ι → ℝ)) :=
  ⟨fun _ hx => hx, fun _ hx ε hε => ⟨ε / 2, half_pos hε, half_lt_self hε,
    Set.mem_Ici.2 (add_nonneg hx fun _ => (half_pos hε).le)⟩⟩

end CE.RationalDemand
