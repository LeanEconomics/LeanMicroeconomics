/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.Equivalences

/-!
# Complementarity equivalences: implications that fail

Topkis, *Supermodularity and Complementarity*, Section 2.9, pp. 92-93. The book omits technical
details in this section. These examples show what its statements need.

* `claim_2_9_A_not_imp_B`: (A) does not imply (B) on a sublattice that is not a box.
* `claim_2_9_whole_set_not_enough`: with *linear* perturbations, the properties (C), (E) and (F) are
  strictly weaker than (B) if they are stated for the whole feasible set only.
* `claim_2_9_IJ_not_imp_G`: (I) and (J) together do not imply (G); and (H) must include monotonicity
  in the feasible set, because monotonicity in the levels of other products does not imply (G).
* `claim_2_9_G_strictly_weaker`: (G) does not imply (B), not even for a strictly increasing
  transformation of the utility function.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### (A) without (B) on a sublattice that is not a box -/

/-- The sublattice `{x : x₁ = x₂}` of `{0, 1}³`. -/
def tiedProducts : Set (Fin 3 → ℝ) := {x | (∀ i, x i = 0 ∨ x i = 1) ∧ x 0 = x 1}

/-- The set `tiedProducts` is a sublattice. -/
theorem tiedProducts_isSublattice : IsSublattice tiedProducts := by
  constructor
  · intro a ha b hb
    refine ⟨fun i => ?_, ?_⟩
    · rcases max_choice (a i) (b i) with h | h
      · rw [Pi.sup_apply, h]
        exact ha.1 i
      · rw [Pi.sup_apply, h]
        exact hb.1 i
    · rw [Pi.sup_apply, Pi.sup_apply, ha.2, hb.2]
  · intro a ha b hb
    refine ⟨fun i => ?_, ?_⟩
    · rcases min_choice (a i) (b i) with h | h
      · rw [Pi.inf_apply, h]
        exact ha.1 i
      · rw [Pi.inf_apply, h]
        exact hb.1 i
    · rw [Pi.inf_apply, Pi.inf_apply, ha.2, hb.2]

/-- **(A) does not imply (B) on a sublattice that is not a box** (compare Topkis, p. 93). On the
four points of `{0, 1}³` with `x₁ = x₂`, where no single level can be changed except the third, each
function has increasing differences, but `x₁ (1 - x₃)` is not supermodular. -/
theorem claim_2_9_A_not_imp_B : IsSublattice tiedProducts ∧
    PropertyA (fun x : Fin 3 → ℝ => x 0 * (1 - x 2)) tiedProducts ∧
    ¬PropertyB (fun x : Fin 3 → ℝ => x 0 * (1 - x 2)) tiedProducts := by
  refine ⟨tiedProducts_isSublattice, ?_, fun h => ?_⟩
  · intro i j hij z x y s t _ _ h1 h2 h3 h4
    have a1 := h1.2
    have a2 := h2.2
    have a3 := h3.2
    have a4 := h4.2
    have key : x = y ∨ s = t := by
      fin_cases i <;> fin_cases j <;> simp_all [Function.update]
    rcases key with rfl | rfl
    · exact le_rfl
    · simp
  · have h1 := h (x := ![1, 1, 0]) ⟨fun i => by fin_cases i <;> simp, by simp⟩
      (y := ![0, 0, 1]) ⟨fun i => by fin_cases i <;> simp, by simp⟩
    norm_num [Pi.sup_apply, Pi.inf_apply] at h1

/-! ### Linear perturbations on the whole feasible set -/

/-- The grid `{0, 1, 2}²`. -/
def threeByThree : Set (Fin 2 → ℝ) := {x | ∀ i, x i = 0 ∨ x i = 1 ∨ x i = 2}

/-- The utility function on `{0, 1, 2}²` that is `1` at the four corners, `-1/2` at the centre and
`0` at the other points. -/
noncomputable def cornerUtility (x : Fin 2 → ℝ) : ℝ :=
  (if x 0 = 1 then -1 / 2 else 1 / 2) + (if x 1 = 1 then -1 / 2 else 1 / 2) +
    if x 0 = 1 ∧ x 1 = 1 then 1 / 2 else 0

/-- The maximizers of a linear perturbation of `cornerUtility`, with some levels fixed: each free
level is `0` or `2`, and it maximizes `p i * x i` on `{0, 2}`. -/
theorem cornerUtility_argmax (p : Fin 2 → ℝ) (I : Set (Fin 2)) (y : Fin 2 → ℝ) :
    argmaxOn (fun x => cornerUtility x + ∑ i, p i * x i) (fixedChoices threeByThree I y) =
      {x | x ∈ fixedChoices threeByThree I y ∧
        ∀ i ∈ I, (x i = 0 ∧ p i ≤ 0) ∨ (x i = 2 ∧ 0 ≤ p i)} := by
  ext x
  simp only [Fin.sum_univ_two]
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun i hi => ?_⟩
    have hx0 := hx.1 0
    have hx1 := hx.1 1
    fin_cases i
    · have hc : ∀ v : ℝ, v = 0 ∨ v = 1 ∨ v = 2 → ![v, x 1] ∈ fixedChoices threeByThree I y :=
        fun v hv => ⟨fun k => by fin_cases k; exacts [hv, hx1], fun k hk => by
          fin_cases k
          exacts [absurd hi hk, hx.2 1 hk]⟩
      have h0 := hm _ (hc 0 (by simp))
      have h2 := hm _ (hc 2 (by simp))
      dsimp only [cornerUtility] at h0 h2
      rcases hx0 with e | e | e <;> by_cases e1 : x 1 = 1 <;>
        norm_num [e, e1] at h0 h2 ⊢ <;> linarith
    · have hc : ∀ v : ℝ, v = 0 ∨ v = 1 ∨ v = 2 → ![x 0, v] ∈ fixedChoices threeByThree I y :=
        fun v hv => ⟨fun k => by fin_cases k; exacts [hx0, hv], fun k hk => by
          fin_cases k
          exacts [hx.2 0 hk, absurd hi hk]⟩
      have h0 := hm _ (hc 0 (by simp))
      have h2 := hm _ (hc 2 (by simp))
      dsimp only [cornerUtility] at h0 h2
      rcases hx1 with e | e | e <;> by_cases e1 : x 0 = 1 <;>
        norm_num [e, e1] at h0 h2 ⊢ <;> linarith
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun z hz => ?_⟩
    have hout : ∀ i ∉ I, z i = x i := fun i hi => (hz.2 i hi).trans (hx.2 i hi).symm
    have hin : ∀ i ∈ I, (if z i = 1 then (-1 / 2 : ℝ) else 1 / 2) + p i * z i +
        (if z i = 1 then 1 / 2 else 0) ≤
          (if x i = 1 then (-1 / 2 : ℝ) else 1 / 2) + p i * x i := by
      intro i hi
      rcases hm i hi with ⟨e, hp⟩ | ⟨e, hp⟩ <;> rcases hz.1 i with e' | e' | e' <;>
        norm_num [e, e'] <;> linarith
    have hhalf : ∀ i, (0 : ℝ) ≤ if z i = 1 then 1 / 2 else 0 := fun i => by
      split_ifs <;> norm_num
    have hz0 : (if z 0 = 1 ∧ z 1 = 1 then (1 / 2 : ℝ) else 0) ≤ if z 0 = 1 then 1 / 2 else 0 := by
      by_cases h0 : z 0 = 1 <;> by_cases h1 : z 1 = 1 <;> norm_num [h0, h1]
    have hz1 : (if z 0 = 1 ∧ z 1 = 1 then (1 / 2 : ℝ) else 0) ≤ if z 1 = 1 then 1 / 2 else 0 := by
      by_cases h0 : z 0 = 1 <;> by_cases h1 : z 1 = 1 <;> norm_num [h0, h1]
    have hxc : (0 : ℝ) ≤ if x 0 = 1 ∧ x 1 = 1 then 1 / 2 else 0 := by split_ifs <;> norm_num
    dsimp only [cornerUtility]
    by_cases i0 : (0 : Fin 2) ∈ I <;> by_cases i1 : (1 : Fin 2) ∈ I
    · linarith [hin 0 i0, hin 1 i1, hhalf 1]
    · have := hin 0 i0
      rw [hout 1 i1] at hz0 ⊢
      linarith
    · have := hin 1 i1
      rw [hout 0 i0] at hz1 ⊢
      linarith
    · rw [hout 0 i0, hout 1 i1]

/-- **Linear perturbations on the whole feasible set are not enough** (compare Topkis, p. 93, and
Example 2.8.5). On the box `X = {0, 1, 2}²` the function `cornerUtility` is not supermodular, but

* the maximizers of `f x - p · x` on `X` exist and are decreasing in the price vector `p`;
* for each linear perturbation, the optimal levels of any set of products are increasing in the
  levels of the other products;
* for each linear perturbation the maximizers on `X` form a sublattice.

So (C) must be read for all sublattices of `X`, and in (E) and (F) one needs either all sublattices
or all separable perturbations. -/
theorem claim_2_9_whole_set_not_enough :
    threeByThree = Set.univ.pi (fun _ => {0, 1, 2}) ∧ ¬PropertyB cornerUtility threeByThree ∧
    (∀ p : Fin 2 → ℝ,
      (argmaxOn (fun x => cornerUtility x - ∑ i, p i * x i) threeByThree).Nonempty) ∧
    DecreasingCorrOn (fun p : Fin 2 → ℝ =>
      argmaxOn (fun x => cornerUtility x - ∑ i, p i * x i) threeByThree) Set.univ ∧
    (∀ p : Fin 2 → ℝ,
      SolutionsIncreaseInFixedLevels (fun x => cornerUtility x + ∑ i, p i * x i) threeByThree) ∧
    ∀ p : Fin 2 → ℝ, PropertyJ (fun x => cornerUtility x + ∑ i, p i * x i) threeByThree := by
  have hbox : threeByThree = Set.univ.pi (fun _ => {0, 1, 2}) := by
    ext x
    simp [threeByThree, Set.mem_pi]
  have hX : IsSublattice threeByThree := by
    rw [hbox]
    exact isSublattice_box fun _ => ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  have hall : fixedChoices threeByThree Set.univ 0 = threeByThree := by
    ext x
    simp [fixedChoices]
  have harg : ∀ p : Fin 2 → ℝ, argmaxOn (fun x => cornerUtility x + ∑ i, p i * x i) threeByThree =
      {x | x ∈ threeByThree ∧ ∀ i, (x i = 0 ∧ p i ≤ 0) ∨ (x i = 2 ∧ 0 ≤ p i)} := fun p => by
    have h := cornerUtility_argmax p Set.univ 0
    rw [hall] at h
    simpa using h
  have hneg : ∀ p x : Fin 2 → ℝ, cornerUtility x - ∑ i, p i * x i =
      cornerUtility x + ∑ i, (-p) i * x i := fun p x => by simp [sub_eq_add_neg]
  have hinc : ∀ q r : Fin 2 → ℝ, q ≤ r →
      InducedLE (argmaxOn (fun x => cornerUtility x + ∑ i, q i * x i) threeByThree)
        (argmaxOn (fun x => cornerUtility x + ∑ i, r i * x i) threeByThree) := by
    intro q r hqr
    rw [harg, harg]
    intro a ha b hb
    refine ⟨⟨hX.infClosed ha.1 hb.1, fun i => ?_⟩, hX.supClosed ha.1 hb.1, fun i => ?_⟩
    · have := hqr i
      rw [Pi.inf_apply]
      rcases ha.2 i with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases hb.2 i with ⟨e', h'⟩ | ⟨e', h'⟩ <;>
        rw [e, e'] <;> norm_num <;> linarith
    · have := hqr i
      rw [Pi.sup_apply]
      rcases ha.2 i with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases hb.2 i with ⟨e', h'⟩ | ⟨e', h'⟩ <;>
        rw [e, e'] <;> norm_num <;> linarith
  refine ⟨hbox, fun h => ?_, fun p => ?_, fun s _ t _ hst => ?_, fun p I s _ t _ hst => ?_,
    fun p => inducedLE_self_iff.1 (hinc p p le_rfl)⟩
  · have h1 := h (x := ![1, 1]) (fun i => by fin_cases i <;> simp) (y := ![2, 0])
      (fun i => by fin_cases i <;> simp)
    norm_num [cornerUtility, Pi.sup_apply, Pi.inf_apply] at h1
  · simp only [hneg]
    rw [harg]
    refine ⟨fun i => if (-p) i ≤ 0 then 0 else 2, fun i => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs <;> simp
    · dsimp only
      split_ifs with h
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, (not_le.1 h).le⟩
  · simp only [hneg]
    exact hinc _ _ (neg_le_neg hst)
  · dsimp only
    rw [cornerUtility_argmax, cornerUtility_argmax]
    intro a ha b hb
    obtain ⟨h1, h2⟩ := equivalences_fixedChoices_increasing hX I (Set.mem_univ s) (Set.mem_univ t)
      hst ha.1 hb.1
    refine ⟨⟨h1, fun i hi => ?_⟩, h2, fun i hi => ?_⟩
    · rcases min_choice (a i) (b i) with e | e
      · rw [Pi.inf_apply, e]
        exact ha.2 i hi
      · rw [Pi.inf_apply, e]
        exact hb.2 i hi
    · rcases max_choice (a i) (b i) with e | e
      · rw [Pi.sup_apply, e]
        exact ha.2 i hi
      · rw [Pi.sup_apply, e]
        exact hb.2 i hi

/-! ### (I) and (J) without (G) -/

/-- The grid `{0, 1, 2} × {0, 1}`. -/
def threeByTwo : Set (Fin 2 → ℝ) := {x | (x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2) ∧ (x 1 = 0 ∨ x 1 = 1)}

/-- A utility function on `{0, 1, 2} × {0, 1}` with values `3, 1, 2` for `x₂ = 0` and `13, 12, 11`
for `x₂ = 1`. The preference between `x₁ = 1` and `x₁ = 2`, which are never optimal, is reversed. -/
noncomputable def reversalUtility (x : Fin 2 → ℝ) : ℝ :=
  if x 1 = 1 then (if x 0 = 0 then 13 else if x 0 = 1 then 12 else 11)
  else if x 0 = 0 then 3 else if x 0 = 1 then 1 else 2

/-- The maximizers of `reversalUtility` with some levels fixed. -/
theorem reversalUtility_argmax (I : Set (Fin 2)) (y : Fin 2 → ℝ) :
    argmaxOn reversalUtility (fixedChoices threeByTwo I y) =
      {x | x ∈ fixedChoices threeByTwo I y ∧ (0 ∈ I → x 0 = 0) ∧ (1 ∈ I → x 1 = 1)} := by
  ext x
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun hi => ?_, fun hi => ?_⟩
    · have h0 := hm ![0, x 1] ⟨⟨by simp, by simpa using hx.1.2⟩, fun k hk => by
        fin_cases k
        exacts [absurd hi hk, hx.2 1 hk]⟩
      rcases hx.1.1 with e | e | e <;> rcases hx.1.2 with e1 | e1 <;>
        first | assumption | exact absurd h0 (by norm_num [reversalUtility, e, e1])
    · have h0 := hm ![x 0, 1] ⟨⟨by simpa using hx.1.1, by simp⟩, fun k hk => by
        fin_cases k
        exacts [hx.2 0 hk, absurd hi hk]⟩
      rcases hx.1.1 with e | e | e <;> rcases hx.1.2 with e1 | e1 <;>
        first | assumption | exact absurd h0 (by norm_num [reversalUtility, e, e1])
  · rintro ⟨hx, h0, h1⟩
    refine ⟨hx, fun z hz => ?_⟩
    have hout : ∀ i ∉ I, z i = x i := fun i hi => (hz.2 i hi).trans (hx.2 i hi).symm
    simp only [reversalUtility]
    by_cases i0 : (0 : Fin 2) ∈ I <;> by_cases i1 : (1 : Fin 2) ∈ I
    · simp only [h0 i0, h1 i1, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h0 i0, hout 1 i1, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h1 i1, hout 0 i0, ↓reduceIte]
      split_ifs <;> norm_num
    · rw [hout 0 i0, hout 1 i1]

/-- **(I) and (J) do not imply (G)** (compare Topkis, pp. 92-93). On the box `{0, 1, 2} × {0, 1}`
the function `reversalUtility` has the properties (I) and (J), and the optimal levels of any set of
products are increasing in the levels of the other products; but it is not quasisupermodular, so by
`claim_2_9_G_iff_H` it does not have property (H). The part of (H) in which the feasible set is the
parameter cannot be left out. -/
theorem claim_2_9_IJ_not_imp_G :
    IsSublattice threeByTwo ∧ PropertyI reversalUtility threeByTwo ∧
    PropertyJ reversalUtility threeByTwo ∧
    SolutionsIncreaseInFixedLevels reversalUtility threeByTwo ∧
    ¬PropertyG reversalUtility threeByTwo ∧ ¬PropertyH reversalUtility threeByTwo := by
  have hbox : threeByTwo = Set.univ.pi ![{0, 1, 2}, {0, 1}] := by
    ext x
    simp [threeByTwo, Set.mem_pi, Fin.forall_fin_two]
  have hX : IsSublattice threeByTwo := by
    rw [hbox]
    exact isSublattice_box fun _ => ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  have hfin : threeByTwo.Finite := by
    rw [hbox]
    refine Set.Finite.pi fun i => ?_
    fin_cases i <;> simp
  have hinc : SolutionsIncreaseInFixedLevels reversalUtility threeByTwo := by
    intro I s _ t _ hst
    dsimp only
    rw [reversalUtility_argmax, reversalUtility_argmax]
    intro a ha b hb
    obtain ⟨h1, h2⟩ := equivalences_fixedChoices_increasing hX I (Set.mem_univ s) (Set.mem_univ t)
      hst ha.1 hb.1
    refine ⟨⟨h1, fun hi => ?_, fun hi => ?_⟩, h2, fun hi => ?_, fun hi => ?_⟩
    · rw [Pi.inf_apply, ha.2.1 hi, hb.2.1 hi, inf_idem]
    · rw [Pi.inf_apply, ha.2.2 hi, hb.2.2 hi, inf_idem]
    · rw [Pi.sup_apply, ha.2.1 hi, hb.2.1 hi, sup_idem]
    · rw [Pi.sup_apply, ha.2.2 hi, hb.2.2 hi, sup_idem]
  have hG : ¬PropertyG reversalUtility threeByTwo := by
    intro h
    have h1 := (h (x := ![2, 0]) ⟨by simp, by simp⟩ (y := ![1, 1]) ⟨by simp, by simp⟩).1
    norm_num [reversalUtility, Pi.sup_apply, Pi.inf_apply] at h1
  refine ⟨hX, (claim_2_9_I_iff hX hfin.isCompact
    (hfin.continuousOn _).upperSemicontinuousOn).2 fun j => hinc _, ?_, hinc, hG,
    fun h => hG ((claim_2_9_G_iff_H hX).2 h)⟩
  have hall : fixedChoices threeByTwo Set.univ 0 = threeByTwo := by
    ext x
    simp [fixedChoices]
  have h1 := hinc Set.univ (s := 0) (t := 0)
  have h2 : (argmaxOn reversalUtility (fixedChoices threeByTwo Set.univ 0)).Nonempty := by
    rw [reversalUtility_argmax, hall]
    exact ⟨![0, 1], ⟨by simp, by simp⟩, by simp, by simp⟩
  have h3 := h1 h2 h2 le_rfl
  dsimp only at h3
  rw [hall] at h3
  exact inducedLE_self_iff.1 h3

/-! ### (G) is strictly weaker than (B) -/

/-- The embedding of the lattice `{0, 1} × {0, 1, 2, 3}` of Example 2.6.6 in the plane. -/
def gridEmbedding (q : Fin 2 × Fin 4) : Fin 2 → ℝ := ![((q.1 : ℕ) : ℝ), ((q.2 : ℕ) : ℝ)]

/-- The embedding is injective. -/
theorem gridEmbedding_injective : Function.Injective gridEmbedding := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [gridEmbedding, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

/-- The embedding preserves joins and meets. -/
theorem gridEmbedding_sup_inf (a b : Fin 2 × Fin 4) :
    gridEmbedding a ⊔ gridEmbedding b = gridEmbedding (a ⊔ b) ∧
      gridEmbedding a ⊓ gridEmbedding b = gridEmbedding (a ⊓ b) := by
  constructor
  · ext i
    fin_cases i
    · simp [gridEmbedding, Fin.coe_max]
    · simp [gridEmbedding, Fin.coe_max]
  · ext i
    fin_cases i
    · simp [gridEmbedding, Fin.coe_min]
    · simp [gridEmbedding, Fin.coe_min]

/-- **(G) is strictly weaker than (B), and than any strictly increasing transformation of (B)**
(Topkis, pp. 92-93, from Example 2.6.6). There are a finite sublattice `X` of the plane, a product
of two sets of numbers, and a function `f` that is quasisupermodular on `X`, such that `f` is not
`h (u x)` on `X` for any `u` supermodular on `X` and any `h` strictly increasing on the values of
`u`. In particular `f` is not supermodular. -/
theorem claim_2_9_G_strictly_weaker : ∃ (X : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ),
    IsSublattice X ∧ X.Finite ∧ (∃ C : Fin 2 → Set ℝ, X = Set.univ.pi C) ∧
    PropertyG f X ∧ ¬PropertyB f X ∧
    ¬∃ (u : (Fin 2 → ℝ) → ℝ) (h : ℝ → ℝ), PropertyB u X ∧ StrictMonoOn h (u '' X) ∧
      ∀ x ∈ X, f x = h (u x) := by
  let m : Fin 2 × Fin 4 → ℝ := fun q => ((milgromShannonExample q : ℕ) : ℝ)
  let f : (Fin 2 → ℝ) → ℝ := Function.extend gridEmbedding m 0
  have hf : ∀ q, f (gridEmbedding q) = m q := gridEmbedding_injective.extend_apply m 0
  have hnot : ¬∃ (u : (Fin 2 → ℝ) → ℝ) (h : ℝ → ℝ), PropertyB u (Set.range gridEmbedding) ∧
      StrictMonoOn h (u '' Set.range gridEmbedding) ∧
      ∀ x ∈ Set.range gridEmbedding, f x = h (u x) := by
    rintro ⟨u, h, hu, hh, huh⟩
    have hsurj : ∀ c : Fin 5, ∃ x, milgromShannonExample x = c := by decide
    choose s hs using hsurj
    have hmem : ∀ q, u (gridEmbedding q) ∈ u '' Set.range gridEmbedding := fun q =>
      ⟨_, ⟨q, rfl⟩, rfl⟩
    have hval : ∀ q, h (u (gridEmbedding q)) = m q := fun q => by rw [← huh _ ⟨q, rfl⟩, hf]
    refine example_2_6_6 (fun c => u (gridEmbedding (s c))) (fun c d hcd => ?_) fun a _ b _ => ?_
    · refine (hh.lt_iff_lt (hmem _) (hmem _)).1 ?_
      rw [hval, hval]
      dsimp only [m]
      rw [hs, hs]
      exact Nat.cast_lt.2 hcd
    · have e : ∀ q, u (gridEmbedding (s (milgromShannonExample q))) = u (gridEmbedding q) :=
        fun q => hh.injOn (hmem _) (hmem _) (by
          rw [hval, hval]
          dsimp only [m]
          rw [hs])
      simp only [e]
      rw [← (gridEmbedding_sup_inf a b).1, ← (gridEmbedding_sup_inf a b).2]
      exact hu ⟨a, rfl⟩ ⟨b, rfl⟩
  refine ⟨Set.range gridEmbedding, f, ⟨?_, ?_⟩, Set.finite_range _,
    ⟨![Set.range fun a : Fin 2 => ((a : ℕ) : ℝ), Set.range fun a : Fin 4 => ((a : ℕ) : ℝ)], ?_⟩,
    ?_, fun h => hnot ⟨f, id, h, strictMonoOn_id, fun _ _ => rfl⟩, hnot⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a ⊔ b, (gridEmbedding_sup_inf a b).1.symm⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a ⊓ b, (gridEmbedding_sup_inf a b).2.symm⟩
  · ext x
    rw [Set.mem_univ_pi, Fin.forall_fin_two]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a.1, rfl⟩, ⟨a.2, rfl⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨(a, b), funext fun i => ?_⟩
      fin_cases i
      exacts [ha, hb]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [(gridEmbedding_sup_inf a b).1, (gridEmbedding_sup_inf a b).2, hf, hf, hf, hf]
    have h1 := example_2_6_6_quasisupermodular (Set.mem_univ a) (Set.mem_univ b)
    exact ⟨fun h => Nat.cast_le.2 (h1.1 (Nat.cast_le.1 h)),
      fun h => Nat.cast_lt.2 (h1.2 (Nat.cast_lt.1 h))⟩

end Topkis.ComparativeStatics
