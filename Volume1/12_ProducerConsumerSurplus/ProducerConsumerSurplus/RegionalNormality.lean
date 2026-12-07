/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.Variations

/-!
# Regional normal and inferior demand

Kreps I, Assumption 12.12, Definition 12.13 and Lemma 12.14, pp. 301–302.
The utility region corresponding to an income region is its image under indirect
utility, separately at each price. Thus the theorem includes income zero and never
requires utility targets below the zero-income utility to have an inverse income.

The definitions compare all projected quantities at strictly ordered parameters.
Under Assumption 12.12 these are exactly the book's function definitions. The main
equivalence also holds for this explicit extension to multivalued correspondences.
Only the selected good, not the entire bundle, must be unique in the singleton bridge.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- Marshallian demand projected onto a single good. -/
def MarshallianGood (u : (Fin k → ℝ) → ℝ) (i : Fin k) (p : Fin k → ℝ)
    (y : ℝ) : Set ℝ := (fun x => x i) '' walrasianDemand u p y

/-- Hicksian demand projected onto a single good, with the full price vector explicit. -/
def HicksianQuantity (u : (Fin k → ℝ) → ℝ) (i : Fin k) (p : Fin k → ℝ)
    (v : ℝ) : Set ℝ := (fun x => x i) '' hicksianDemand u p v

/-- **Assumption 12.12:** only the relevant projected quantities must be singleton-valued. -/
def SingleQuantityOn {Price : Type*} (D : Price → ℝ → Set ℝ)
    (P : Set Price) (W : Price → Set ℝ) : Prop :=
  ∀ p ∈ P, ∀ y ∈ W p, ∃ q, D p y = {q}

/-- Compare all quantities at two strictly ordered income or utility arguments in a region. -/
def QuantityOrderedOn {Price : Type*} (R : ℝ → ℝ → Prop) (D : Price → ℝ → Set ℝ)
    (P : Set Price) (W : Price → Set ℝ) : Prop :=
  ∀ p ∈ P, ∀ y ∈ W p, ∀ y' ∈ W p, y < y' →
    ∀ x ∈ D p y, ∀ x' ∈ D p y', R x x'

/-- **Definition 12.13:** regional normal demand, with an explicit correspondence extension. -/
def NormalGoodOn (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    (P : Set (Fin k → ℝ)) (W : (Fin k → ℝ) → Set ℝ) : Prop :=
  QuantityOrderedOn (· ≤ ·) (MarshallianGood u i) P W

/-- **Definition 12.13:** regional inferior demand. -/
def InferiorGoodOn (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    (P : Set (Fin k → ℝ)) (W : (Fin k → ℝ) → Set ℝ) : Prop :=
  QuantityOrderedOn (fun x x' => x' ≤ x) (MarshallianGood u i) P W

/-- **Definition 12.13:** regional Hicks-normal demand. -/
def HicksNormalGoodOn (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    (P : Set (Fin k → ℝ)) (V : (Fin k → ℝ) → Set ℝ) : Prop :=
  QuantityOrderedOn (· ≤ ·) (HicksianQuantity u i) P V

/-- **Definition 12.13:** regional Hicks-inferior demand. -/
def HicksInferiorGoodOn (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    (P : Set (Fin k → ℝ)) (V : (Fin k → ℝ) → Set ℝ) : Prop :=
  QuantityOrderedOn (fun x x' => x' ≤ x) (HicksianQuantity u i) P V

/-- The precise corresponding utility region in Lemma 12.14, allowing a different income
region at each price. In particular, every included utility is achievable at nonnegative income. -/
def CorrespondingUtilities (u : (Fin k → ℝ) → ℝ)
    (W : (Fin k → ℝ) → Set ℝ) (p : Fin k → ℝ) : Set ℝ :=
  indirectUtility u p '' W p

/-- At matched income and utility, the full projected demand sets agree, including income zero. -/
theorem marshallianGood_eq_hicksianQuantity {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (i : Fin k)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    MarshallianGood u i p y = HicksianQuantity u i p (indirectUtility u p y) := by
  unfold MarshallianGood HicksianQuantity
  rw [equation_3_E_4_right (representsOn_utilityPref _ u) hu hl hp hy]

/-- Projected uniqueness transfers exactly between corresponding income and utility regions. -/
theorem singleQuantityOn_corresponding_iff {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (i : Fin k)
    (P : Set (Fin k → ℝ)) (W : (Fin k → ℝ) → Set ℝ)
    (hp : ∀ p ∈ P, StrictlyPositive p) (hw : ∀ p ∈ P, W p ⊆ Set.Ici 0) :
    SingleQuantityOn (MarshallianGood u i) P W ↔
      SingleQuantityOn (HicksianQuantity u i) P (CorrespondingUtilities u W) := by
  constructor
  · intro hs p hpP v hv
    obtain ⟨y, hy, rfl⟩ := hv
    rw [← marshallianGood_eq_hicksianQuantity hu hl i (hp p hpP) (hw p hpP hy)]
    exact hs p hpP y hy
  · intro hs p hpP y hy
    rw [marshallianGood_eq_hicksianQuantity hu hl i (hp p hpP) (hw p hpP hy)]
    exact hs p hpP _ ⟨y, hy, rfl⟩

/-- A strictly increasing reparameterization transports any pairwise quantity comparison. -/
theorem quantityOrderedOn_image_iff {Price : Type*} (R : ℝ → ℝ → Prop)
    (D H : Price → ℝ → Set ℝ) (P : Set Price) (W : Price → Set ℝ)
    (f : Price → ℝ → ℝ) (hf : ∀ p ∈ P, StrictMonoOn (f p) (W p))
    (hmatch : ∀ p ∈ P, ∀ y ∈ W p, D p y = H p (f p y)) :
    QuantityOrderedOn R D P W ↔ QuantityOrderedOn R H P (fun p => f p '' W p) := by
  constructor
  · intro hd p hp v hv v' hv' hvv x hx x' hx'
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨y', hy', rfl⟩ := hv'
    have hyy : y < y' := (hf p hp).lt_iff_lt hy hy' |>.mp hvv
    rw [← hmatch p hp y hy] at hx
    rw [← hmatch p hp y' hy'] at hx'
    exact hd p hp y hy y' hy' hyy x hx x' hx'
  · intro hh p hp y hy y' hy' hyy x hx x' hx'
    rw [hmatch p hp y hy] at hx
    rw [hmatch p hp y' hy'] at hx'
    exact hh p hp _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ (hf p hp hy hy' hyy) x hx x' hx'

/-- **Lemma 12.14:** both normality and inferiority transfer to the corresponding utility
region under continuous, locally insatiable preferences. Income zero is included. -/
theorem lemma_12_14 {u : (Fin k → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (i : Fin k)
    (P : Set (Fin k → ℝ)) (W : (Fin k → ℝ) → Set ℝ)
    (hp : ∀ p ∈ P, StrictlyPositive p) (hw : ∀ p ∈ P, W p ⊆ Set.Ici 0) :
    (NormalGoodOn u i P W ↔ HicksNormalGoodOn u i P (CorrespondingUtilities u W)) ∧
      (InferiorGoodOn u i P W ↔ HicksInferiorGoodOn u i P (CorrespondingUtilities u W)) := by
  have hf : ∀ p ∈ P, StrictMonoOn (indirectUtility u p) (W p) := by
    intro p hpP y hy y' _ hyy
    exact proposition_3_D_3_ii_wealth (representsOn_utilityPref _ u) hu hl
      (hp p hpP) (hw p hpP hy) hyy
  have hm : ∀ p ∈ P, ∀ y ∈ W p,
      MarshallianGood u i p y = HicksianQuantity u i p (indirectUtility u p y) := by
    intro p hpP y hy
    exact marshallianGood_eq_hicksianQuantity hu hl i (hp p hpP) (hw p hpP hy)
  exact ⟨quantityOrderedOn_image_iff _ _ _ P W _ hf hm,
    quantityOrderedOn_image_iff _ _ _ P W _ hf hm⟩

/-- Under singleton demand, the correspondence definition is precisely ordinary monotonicity
of the demand function on each income or utility region. -/
theorem quantityOrderedOn_singleton_iff_monotoneOn {Price : Type*}
    (D : Price → ℝ → Set ℝ) (d : Price → ℝ → ℝ) (P : Set Price) (W : Price → Set ℝ)
    (hs : ∀ p ∈ P, ∀ y ∈ W p, D p y = {d p y}) :
    QuantityOrderedOn (· ≤ ·) D P W ↔ ∀ p ∈ P, MonotoneOn (d p) (W p) := by
  constructor
  · intro ho p hp y hy y' hy' hyy
    rcases hyy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ho p hp y hy y' hy' hlt _ (by rw [hs p hp y hy]; rfl)
        _ (by rw [hs p hp y' hy']; rfl)
  · intro hm p hp y hy y' hy' hyy x hx x' hx'
    rw [hs p hp y hy] at hx
    rw [hs p hp y' hy'] at hx'
    rcases hx with rfl
    rcases hx' with rfl
    exact hm p hp hy hy' hyy.le

/-- Under singleton demand, regional inferiority is ordinary antitonicity. -/
theorem quantityOrderedOn_singleton_iff_antitoneOn {Price : Type*}
    (D : Price → ℝ → Set ℝ) (d : Price → ℝ → ℝ) (P : Set Price) (W : Price → Set ℝ)
    (hs : ∀ p ∈ P, ∀ y ∈ W p, D p y = {d p y}) :
    QuantityOrderedOn (fun x x' => x' ≤ x) D P W ↔ ∀ p ∈ P, AntitoneOn (d p) (W p) := by
  constructor
  · intro ho p hp y hy y' hy' hyy
    rcases hyy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ho p hp y hy y' hy' hlt _ (by rw [hs p hp y hy]; rfl)
        _ (by rw [hs p hp y' hy']; rfl)
  · intro hm p hp y hy y' hy' hyy x hx x' hx'
    rw [hs p hp y hy] at hx
    rw [hs p hp y' hy'] at hx'
    rcases hx with rfl
    rcases hx' with rfl
    exact hm p hp hy hy' hyy.le

end Kreps.ProducerConsumerSurplus
