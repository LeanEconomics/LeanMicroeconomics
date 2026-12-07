/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStableSetsNucleolus.Nucleolus
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Existence and uniqueness of the nucleolus (O&R, §14.3.3, pp. 288–289)

* **Equation (288.2)** (p. 288): the `k`-th coordinate of `E(x)` is
  `E_k(x) = min_{T ∈ C^{k-1}} max_{S ∈ C \ T} e(S, x)`, the minimum over collections `T` of
  `k - 1` coalitions (`eq_288_2`, with `maxExcessOutside`; coordinates are 0-indexed, so
  `excessCoord G x k` is the book's `E_{k+1}(x)` and `T` ranges over collections of `k`
  coalitions). The two halves are `eq_288_2_le` (every `C \ T` contains a coalition with excess
  `≥ E_k(x)`) and `eq_288_2_attained` (some `T` leaves only excesses `≤ E_k(x)`). Hence every
  coordinate `E_k` is continuous (`continuous_excessCoord`).
* **Proposition 288.1** (p. 288): if the game has imputations, its nucleolus is nonempty
  (`proposition_288_1`; `proposition_288_1_cohesive` under the chapter's standing cohesiveness
  assumption). The book's nested argmins `X₁ ⊇ X₂ ⊇ ⋯` are `nestedArgmin`, taken inside the
  compact slice `imputationSlice` of imputations vanishing off `N` (profiles are unconstrained
  off `N`, so the set of imputations itself is compact only on `N`): each is nonempty and
  compact (`nestedArgmin_isCompact_nonempty`), and the last one consists of lexicographic
  minimisers: it is the nucleolus within the slice (`nestedArgmin_subset_nucleolus`,
  `nestedArgmin_eq_nucleolus_inter`).
* **Corollary 288.3** (p. 288): the bargaining set and the kernel are then nonempty
  (`corollary_288_3`).
* **Proposition 288.4** (pp. 288–289): the nucleolus is a singleton: any two of its points agree
  on `N` (`proposition_288_4`, `nucleolus_eq_on_N`), and when `N` is the whole player type it is
  literally a singleton (`proposition_288_4_univ`).
* **Claim 14.3 o** (p. 288): the kernel may contain many imputations: the kernel of the market of
  Exercise 283.1 is infinite (`claim_14_3_o`).

Correction (E4): the book states Proposition 288.1, Corollary 288.3 and Proposition 288.4 for
"any" game; they need the set of imputations to be nonempty (guaranteed by the chapter's
standing cohesiveness assumption). Without it all three fail
(`proposition_288_1_printed_false`, `corollary_288_3_printed_false`,
`proposition_288_4_printed_false`: the game `nucexEmptyGame` on two players with
`v({1}) = v({2}) = v(N) = 1` has no imputations).
-/

namespace OR.StableSetsNucleolus

open OR.Core

variable {U : Type*}

/-! ### Order statistics of a nonincreasing list -/

/-- In a nonincreasing list, at least `k + 1` entries are `≥` the `k`-th one (0-indexed). -/
theorem nucex_countP_ge_getD {l : List ℝ} (hl : l.Pairwise (· ≥ ·)) {k : ℕ}
    (hk : k < l.length) : k + 1 ≤ l.countP (fun r => decide (l.getD k 0 ≤ r)) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons c l' ih =>
    rw [List.pairwise_cons] at hl
    cases k with
    | zero =>
      rw [List.getD_cons_zero, List.countP_cons]
      simp
    | succ k =>
      simp only [List.length_cons] at hk
      have hk' : k < l'.length := by omega
      have h := ih hl.2 hk'
      have hget : l'.getD k 0 = l'[k] := by simp [List.getD_eq_getElem?_getD, hk']
      have hle : l'.getD k 0 ≤ c := by
        rw [hget]
        exact hl.1 _ (List.getElem_mem hk')
      rw [List.getD_cons_succ, List.countP_cons]
      simp only [hle, decide_true, ↓reduceIte]
      omega

/-- In a nonincreasing list, at most `k` entries are `>` the `k`-th one (0-indexed). -/
theorem nucex_countP_gt_getD {l : List ℝ} (hl : l.Pairwise (· ≥ ·)) {k : ℕ}
    (hk : k < l.length) : l.countP (fun r => decide (l.getD k 0 < r)) ≤ k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons c l' ih =>
    rw [List.pairwise_cons] at hl
    cases k with
    | zero =>
      rw [List.getD_cons_zero, List.countP_cons]
      have h0 : l'.countP (fun r => decide (c < r)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        simpa using hl.1 a ha
      simp [h0]
    | succ k =>
      simp only [List.length_cons] at hk
      have hk' : k < l'.length := by omega
      have h := ih hl.2 hk'
      rw [List.getD_cons_succ, List.countP_cons]
      split_ifs <;> omega

/-- Counting the entries `> t` of `E(x)`. -/
theorem nucex_countP_lt_sortedExcess (G : TUGame U) (x : U → ℝ) (t : ℝ) :
    (sortedExcess G x).countP (fun r => decide (t < r)) =
      ((coalitions G.N).filter (fun S => t < excess G S x)).card := by
  rw [← Multiset.coe_countP, sortedExcess_coe, Multiset.countP_map]
  rfl

/-! ### Equation (288.2) -/

/-- **Equation (288.2)** (O&R, p. 288), the inner maximum: `max_{S ∈ C \ T} e(S, x)` for a
collection `T` of coalitions (`0` if `T` contains every coalition). -/
noncomputable def maxExcessOutside [DecidableEq U] (G : TUGame U) (x : U → ℝ)
    (T : Finset (Finset U)) : ℝ :=
  if h : (coalitions G.N \ T).Nonempty then (coalitions G.N \ T).sup' h (fun S => excess G S x)
  else 0

/-- **Equation (288.2)** (O&R, p. 288), first half: for every collection `T` of `k` coalitions,
some coalition outside `T` has excess at least `E_{k+1}(x)` (0-indexed `excessCoord G x k`). -/
theorem eq_288_2_le [DecidableEq U] (G : TUGame U) (x : U → ℝ) {k : ℕ}
    (hk : k < 2 ^ G.N.card - 1) {T : Finset (Finset U)}
    (hT : T ∈ (coalitions G.N).powersetCard k) :
    ∃ S ∈ coalitions G.N \ T, excessCoord G x k ≤ excess G S x := by
  have hl : k < (sortedExcess G x).length := by rw [length_sortedExcess]; exact hk
  have hc := nucex_countP_ge_getD (sortedExcess_pairwise G x) hl
  rw [countP_sortedExcess] at hc
  have hc' : k + 1 ≤ ((coalitions G.N).filter
      (fun S => excessCoord G x k ≤ excess G S x)).card := hc
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨S, hS, hST⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T)
    (t := (coalitions G.N).filter (fun S => excessCoord G x k ≤ excess G S x))
    (by rw [hT.2]; omega)
  obtain ⟨hSC, hSle⟩ := Finset.mem_filter.1 hS
  exact ⟨S, Finset.mem_sdiff.2 ⟨hSC, hST⟩, hSle⟩

/-- **Equation (288.2)** (O&R, p. 288), second half: some collection `T` of `k` coalitions
leaves only coalitions with excess at most `E_{k+1}(x)` (0-indexed `excessCoord G x k`). -/
theorem eq_288_2_attained [DecidableEq U] (G : TUGame U) (x : U → ℝ) {k : ℕ}
    (hk : k < 2 ^ G.N.card - 1) :
    ∃ T ∈ (coalitions G.N).powersetCard k, ∀ S ∈ coalitions G.N \ T,
      excess G S x ≤ excessCoord G x k := by
  have hl : k < (sortedExcess G x).length := by rw [length_sortedExcess]; exact hk
  have hc := nucex_countP_gt_getD (sortedExcess_pairwise G x) hl
  rw [nucex_countP_lt_sortedExcess] at hc
  have hc' : ((coalitions G.N).filter (fun S => excessCoord G x k < excess G S x)).card ≤ k :=
    hc
  have hkC : k ≤ (coalitions G.N).card := by rw [card_coalitions]; omega
  obtain ⟨T, hHT, hTC, hTk⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.filter_subset _ _) hc' hkC
  refine ⟨T, Finset.mem_powersetCard.2 ⟨hTC, hTk⟩, fun S hS => ?_⟩
  obtain ⟨hSC, hST⟩ := Finset.mem_sdiff.1 hS
  by_contra hlt
  exact hST (hHT (Finset.mem_filter.2 ⟨hSC, not_le.1 hlt⟩))

/-- **Equation (288.2)** (O&R, p. 288). The `(k+1)`-th coordinate of `E(x)` (0-indexed
`excessCoord G x k`) is `min_{T ∈ C^k} max_{S ∈ C \ T} e(S, x)`, the minimum over all
collections `T` of `k` coalitions (`C^0 = {∅}`). -/
theorem eq_288_2 [DecidableEq U] (G : TUGame U) (x : U → ℝ) {k : ℕ}
    (hk : k < 2 ^ G.N.card - 1) :
    excessCoord G x k = ((coalitions G.N).powersetCard k).inf'
      (Finset.powersetCard_nonempty.2 (by rw [card_coalitions]; omega))
      (fun T => maxExcessOutside G x T) := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro T hT
    obtain ⟨S, hS, hle⟩ := eq_288_2_le G x hk hT
    have hne : (coalitions G.N \ T).Nonempty := ⟨S, hS⟩
    simp only [maxExcessOutside, hne, ↓reduceDIte]
    exact hle.trans (Finset.le_sup' (fun S => excess G S x) hS)
  · obtain ⟨T, hT, hmax⟩ := eq_288_2_attained G x hk
    refine (Finset.inf'_le _ hT).trans ?_
    by_cases hne : (coalitions G.N \ T).Nonempty
    · simp only [maxExcessOutside, hne, ↓reduceDIte]
      exact Finset.sup'_le hne _ hmax
    · obtain ⟨S, hS, -⟩ := eq_288_2_le G x hk hT
      exact absurd ⟨S, hS⟩ hne

/-- The excess of a coalition is continuous in the payoff profile. -/
theorem continuous_excess (G : TUGame U) (S : Finset U) :
    Continuous (fun x : U → ℝ => excess G S x) := by
  unfold excess
  exact continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)

/-- **Proposition 288.1** (O&R, p. 288), first step of the proof: each coordinate `E_k` of the
sorted excess vector is continuous (by (288.2), a minimum of maxima of continuous functions). -/
theorem continuous_excessCoord (G : TUGame U) {k : ℕ} (hk : k < 2 ^ G.N.card - 1) :
    Continuous (fun x => excessCoord G x k) := by
  classical
  rw [show (fun x => excessCoord G x k) = _ from funext fun x => eq_288_2 G x hk]
  refine Continuous.finset_inf'_apply (f := fun T x => maxExcessOutside G x T) _ ?_
  intro T _
  by_cases hne : (coalitions G.N \ T).Nonempty
  · simp only [maxExcessOutside, hne, ↓reduceDIte]
    exact Continuous.finset_sup'_apply (f := fun S x => excess G S x) hne
      fun S _ => continuous_excess G S
  · simp only [maxExcessOutside, hne, ↓reduceDIte]
    exact continuous_const

/-! ### Proposition 288.1: existence -/

/-- The imputations vanishing off `N`: a compact set (`isCompact_imputationSlice`) meeting every
class of imputations that agree on `N`. -/
def imputationSlice (G : TUGame U) : Set (U → ℝ) :=
  {x | x ∈ imputations G ∧ ∀ i, i ∉ G.N → x i = 0}

/-- The slice of imputations vanishing off `N` is compact (closed and inside a product of
compact intervals). -/
theorem isCompact_imputationSlice (G : TUGame U) : IsCompact (imputationSlice G) := by
  classical
  let B : U → Set ℝ := fun i =>
    if i ∈ G.N then Set.Icc (G.v {i}) (G.v {i} + (G.v G.N - ∑ j ∈ G.N, G.v {j})) else {0}
  have hB : IsCompact (Set.univ.pi B) := isCompact_univ_pi fun i => by
    by_cases hi : i ∈ G.N
    · simp only [B, hi, ↓reduceIte]
      exact isCompact_Icc
    · simp only [B, hi, ↓reduceIte]
      exact isCompact_singleton
  refine hB.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {x : U → ℝ | ∑ i ∈ G.N, x i = G.v G.N} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have h2 : IsClosed {x : U → ℝ | ∀ i ∈ G.N, G.v {i} ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply i)
    have h3 : IsClosed {x : U → ℝ | ∀ i, i ∉ G.N → x i = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have heq : imputationSlice G = ({x : U → ℝ | ∑ i ∈ G.N, x i = G.v G.N} ∩
        {x | ∀ i ∈ G.N, G.v {i} ≤ x i}) ∩ {x | ∀ i, i ∉ G.N → x i = 0} := by
      ext x
      simp [imputationSlice, imputations]
    rw [heq]
    exact (h1.inter h2).inter h3
  · intro x hx
    rw [Set.mem_univ_pi]
    intro i
    by_cases hi : i ∈ G.N
    · simp only [B, hi, ↓reduceIte, Set.mem_Icc]
      refine ⟨hx.1.2 i hi, ?_⟩
      have h := Finset.single_le_sum (f := fun j => x j - G.v {j})
        (fun j hj => sub_nonneg.2 (hx.1.2 j hj)) hi
      rw [Finset.sum_sub_distrib, hx.1.1] at h
      linarith
    · simp only [B, hi, ↓reduceIte, Set.mem_singleton_iff]
      exact hx.2 i hi

/-- The excess of a coalition `S ⊆ N` does not depend on payoffs off `N`. -/
theorem excess_indicator (G : TUGame U) {S : Finset U} (hS : S ⊆ G.N) (y : U → ℝ) :
    excess G S ((↑G.N : Set U).indicator y) = excess G S y := by
  unfold excess
  congr 1
  exact Finset.sum_congr rfl fun i hi => Set.indicator_of_mem (Finset.mem_coe.2 (hS hi)) y

/-- `E(x)` depends only on the excesses of the coalitions. -/
theorem sortedExcess_congr {G : TUGame U} {x y : U → ℝ}
    (h : ∀ S, IsCoalition G.N S → excess G S x = excess G S y) :
    sortedExcess G x = sortedExcess G y := by
  unfold sortedExcess
  congr 1
  exact Multiset.map_congr rfl fun S hS => h S (mem_coalitions.1 hS)

/-- Setting the payoffs off `N` to zero maps imputations into the slice. -/
theorem indicator_mem_imputationSlice {G : TUGame U} {y : U → ℝ} (hy : y ∈ imputations G) :
    (↑G.N : Set U).indicator y ∈ imputationSlice G := by
  refine ⟨⟨?_, fun i hi => ?_⟩, fun i hi => Set.indicator_of_notMem (by simpa using hi) y⟩
  · rw [← hy.1]
    exact Finset.sum_congr rfl fun i hi => Set.indicator_of_mem (Finset.mem_coe.2 hi) y
  · rw [Set.indicator_of_mem (Finset.mem_coe.2 hi)]
    exact hy.2 i hi

/-- **Proposition 288.1** (O&R, p. 288), the sets of the proof: `X₀` is the slice of imputations
vanishing off `N`, and `X_{k+1} = argmin_{x ∈ X_k} E_{k+1}(x)` (0-indexed: the minimisers over
`X_k` of `excessCoord · k`). -/
def nestedArgmin (G : TUGame U) : ℕ → Set (U → ℝ)
  | 0 => imputationSlice G
  | k + 1 => {x | x ∈ nestedArgmin G k ∧
      ∀ y ∈ nestedArgmin G k, excessCoord G x k ≤ excessCoord G y k}

/-- The nested argmins decrease. -/
theorem nestedArgmin_antitone (G : TUGame U) : Antitone (nestedArgmin G) :=
  antitone_nat_of_succ_le fun _ _ hy => hy.1

/-- **Proposition 288.1** (O&R, p. 288), the induction of the proof: if there are imputations,
each `X_k` (`k ≤ 2^|N| - 1`) is nonempty and compact. -/
theorem nestedArgmin_isCompact_nonempty {G : TUGame U} (hX : (imputations G).Nonempty) {k : ℕ}
    (hk : k ≤ 2 ^ G.N.card - 1) :
    IsCompact (nestedArgmin G k) ∧ (nestedArgmin G k).Nonempty := by
  induction k with
  | zero =>
    obtain ⟨y, hy⟩ := hX
    exact ⟨isCompact_imputationSlice G, _, indicator_mem_imputationSlice hy⟩
  | succ k ih =>
    obtain ⟨hc, hne⟩ := ih (by omega)
    have hcont := continuous_excessCoord G (k := k) (by omega)
    have heq : nestedArgmin G (k + 1) = nestedArgmin G k ∩
        ⋂ y ∈ nestedArgmin G k, {x | excessCoord G x k ≤ excessCoord G y k} := by
      ext x
      simp [nestedArgmin]
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact hc.inter_right (isClosed_biInter fun y _ => isClosed_le hcont continuous_const)
    · obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
      exact ⟨x, hx, fun y hy => isMinOn_iff.1 hmin y hy⟩

/-- **Proposition 288.1** (O&R, p. 288), last step of the proof: `X_{2^|N| - 1}` consists of
lexicographic minimisers of `E` over the imputations. -/
theorem isLexMin_of_mem_nestedArgmin {G : TUGame U} {x : U → ℝ}
    (hx : x ∈ nestedArgmin G (2 ^ G.N.card - 1)) : IsLexMin G x := by
  have hanti := nestedArgmin_antitone G
  have hx0 : x ∈ imputations G := (hanti (Nat.zero_le _) hx).1
  refine ⟨hx0, fun y hy hlt => ?_⟩
  have hE : sortedExcess G ((↑G.N : Set U).indicator y) = sortedExcess G y :=
    sortedExcess_congr fun S hS => excess_indicator G hS.2 y
  have hlt' : LexLt G ((↑G.N : Set U).indicator y) x := by
    unfold LexLt
    rw [hE]
    exact hlt
  obtain ⟨k, hk, heq, hklt⟩ := lexLt_iff_exists_index.1 hlt'
  have hmem : ∀ l ≤ k, (↑G.N : Set U).indicator y ∈ nestedArgmin G l := by
    intro l hl
    induction l with
    | zero => exact indicator_mem_imputationSlice hy
    | succ l ih =>
      refine ⟨ih (by omega), fun z hz => ?_⟩
      have hxl : x ∈ nestedArgmin G (l + 1) := hanti (by omega) hx
      rw [heq l (by omega)]
      exact hxl.2 z hz
  have hxk : x ∈ nestedArgmin G (k + 1) := hanti (by omega) hx
  have := hxk.2 _ (hmem k le_rfl)
  linarith

/-- **Proposition 288.1** (O&R, p. 288): "`X_{2^|N| - 1}` is the nucleolus" — every point of the
last nested argmin is in the nucleolus. -/
theorem nestedArgmin_subset_nucleolus (G : TUGame U) :
    nestedArgmin G (2 ^ G.N.card - 1) ⊆ nucleolus G :=
  fun _ hx => mem_nucleolus_iff.2 (isLexMin_of_mem_nestedArgmin hx)

/-- Points of `X_k` share the coordinates `E_1, …, E_k` (0-indexed `l < k`). -/
theorem nestedArgmin_coord_eq {G : TUGame U} {k : ℕ} {y z : U → ℝ} (hy : y ∈ nestedArgmin G k)
    (hz : z ∈ nestedArgmin G k) {l : ℕ} (hl : l < k) : excessCoord G y l = excessCoord G z l := by
  have hanti := nestedArgmin_antitone G
  have hy' : y ∈ nestedArgmin G (l + 1) := hanti (by omega) hy
  have hz' : z ∈ nestedArgmin G (l + 1) := hanti (by omega) hz
  exact le_antisymm (hy'.2 z hz'.1) (hz'.2 y hy'.1)

/-- **Proposition 288.1** (O&R, p. 288): "`X_{2^|N| - 1}` is the nucleolus" — within the slice of
imputations vanishing off `N`, the last nested argmin is exactly the nucleolus. -/
theorem nestedArgmin_eq_nucleolus_inter (G : TUGame U) :
    nestedArgmin G (2 ^ G.N.card - 1) = nucleolus G ∩ imputationSlice G := by
  refine Set.Subset.antisymm (fun x hx => ⟨nestedArgmin_subset_nucleolus G hx,
    nestedArgmin_antitone G (Nat.zero_le _) hx⟩) ?_
  rintro x ⟨hxn, hxs⟩
  rw [mem_nucleolus_iff] at hxn
  have key : ∀ k ≤ 2 ^ G.N.card - 1, x ∈ nestedArgmin G k := by
    intro k hk
    induction k with
    | zero => exact hxs
    | succ k ih =>
      have hxk := ih (by omega)
      refine ⟨hxk, fun y hy => ?_⟩
      by_contra hlt
      have hyimp : y ∈ imputations G := (nestedArgmin_antitone G (Nat.zero_le _) hy).1
      refine hxn.2 y hyimp (lexLt_iff_exists_index.2 ⟨k, by omega, fun l hl => ?_, not_le.1 hlt⟩)
      exact nestedArgmin_coord_eq hy hxk hl
  exact key _ le_rfl

/-- **Proposition 288.1** (O&R, p. 288), corrected (E4): the nucleolus of a game with
transferable payoff that has imputations is nonempty. -/
theorem proposition_288_1 {G : TUGame U} (hX : (imputations G).Nonempty) :
    (nucleolus G).Nonempty := by
  obtain ⟨x, hx⟩ := (nestedArgmin_isCompact_nonempty hX le_rfl).2
  exact ⟨x, nestedArgmin_subset_nucleolus G hx⟩

/-- **Proposition 288.1** (O&R, p. 288), under the chapter's standing assumption: the nucleolus
of a cohesive game is nonempty. -/
theorem proposition_288_1_cohesive [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive) :
    (nucleolus G).Nonempty :=
  proposition_288_1 (imputations_nonempty_of_cohesive hG)

/-! ### The printed statements fail without imputations (E4) -/

/-- A two-player game without imputations: `v({1}) = v({2}) = v(N) = 1`. -/
noncomputable def nucexEmptyGame : TUGame (Fin 2) where
  N := Finset.univ
  v S := if S = ∅ then 0 else 1
  v_empty := by simp

/-- The game `nucexEmptyGame` has no imputations (`v({1}) + v({2}) > v(N)`). -/
theorem nucexEmptyGame_imputations : imputations nucexEmptyGame = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hs, hi⟩
  have h0 := hi 0 (Finset.mem_univ _)
  have h1 := hi 1 (Finset.mem_univ _)
  have hne : (Finset.univ : Finset (Fin 2)) ≠ ∅ := Finset.univ_nonempty.ne_empty
  simp [nucexEmptyGame, Fin.sum_univ_two, hne] at hs h0 h1
  linarith

/-- **Proposition 288.1** (O&R, p. 288) as printed ("the nucleolus of any coalitional game with
transferable payoff is nonempty") is false: `nucexEmptyGame` has an empty nucleolus. -/
theorem proposition_288_1_printed_false :
    ¬ ∀ G : TUGame (Fin 2), (nucleolus G).Nonempty := by
  intro h
  obtain ⟨x, hx⟩ := h nucexEmptyGame
  have := nucleolus_subset_imputations _ hx
  rw [nucexEmptyGame_imputations] at this
  exact this

/-! ### Corollary 288.3 -/

/-- **Corollary 288.3** (O&R, p. 288), corrected (E4): if the game has imputations, its
bargaining set and its kernel are nonempty (nucleolus ⊆ kernel ⊆ bargaining set). -/
theorem corollary_288_3 {G : TUGame U} (hX : (imputations G).Nonempty) :
    (bargainingSet G).Nonempty ∧ (kernel G).Nonempty := by
  obtain ⟨x, hx⟩ := proposition_288_1 hX
  have hk := lemma_287_1 G hx
  exact ⟨⟨x, lemma_285_1 G hk⟩, ⟨x, hk⟩⟩

/-- **Corollary 288.3** (O&R, p. 288), under the chapter's standing assumption: a cohesive game
has a nonempty bargaining set and a nonempty kernel (claims 14.3 d and 14.3 j). -/
theorem corollary_288_3_cohesive [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive) :
    (bargainingSet G).Nonempty ∧ (kernel G).Nonempty :=
  corollary_288_3 (imputations_nonempty_of_cohesive hG)

/-- **Corollary 288.3** (O&R, p. 288) as printed ("of any coalitional game") is false: the
bargaining set and the kernel of `nucexEmptyGame` are empty. -/
theorem corollary_288_3_printed_false :
    bargainingSet nucexEmptyGame = ∅ ∧ kernel nucexEmptyGame = ∅ := by
  constructor
  · exact Set.subset_empty_iff.1 fun x hx => by
      have := bargainingSet_subset_imputations _ hx
      rwa [nucexEmptyGame_imputations] at this
  · exact Set.subset_empty_iff.1 fun x hx => by
      have := kernel_subset_imputations _ hx
      rwa [nucexEmptyGame_imputations] at this

/-! ### Proposition 288.4: uniqueness -/

/-- **Proposition 288.4** (O&R, pp. 288–289), the proof: two points of the nucleolus have the same
excess for every coalition (else their midpoint is lexicographically better), hence agree on
every player in `N`. -/
theorem nucleolus_eq_on_N {G : TUGame U} {x y : U → ℝ} (hx : x ∈ nucleolus G)
    (hy : y ∈ nucleolus G) : ∀ i ∈ G.N, x i = y i := by
  rw [mem_nucleolus_iff] at hx hy
  have hE := sortedExcess_eq_of_not_lexLt (hy.2 x hx.1) (hx.2 y hy.1)
  have hall : ∀ S, IsCoalition G.N S → excess G S x = excess G S y := by
    by_contra hne
    push Not at hne
    exact hx.2 _ (midpoint_mem_imputations hx.1 hy.1) (lexLt_midpoint hE hne)
  intro i hi
  have := hall {i} ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩
  simp only [excess, Finset.sum_singleton] at this
  linarith

/-- **Proposition 288.4** (O&R, pp. 288–289), corrected (E4): if the game has imputations, its
nucleolus is a singleton — it is nonempty and any two of its points agree on `N` (payoff
profiles are unconstrained off `N`). -/
theorem proposition_288_4 {G : TUGame U} (hX : (imputations G).Nonempty) :
    ∃ x ∈ nucleolus G, ∀ y ∈ nucleolus G, ∀ i ∈ G.N, y i = x i := by
  obtain ⟨x, hx⟩ := proposition_288_1 hX
  exact ⟨x, hx, fun y hy => nucleolus_eq_on_N hy hx⟩

/-- **Proposition 288.4** (O&R, pp. 288–289), when `N` is the whole (finite) player type: the
nucleolus is literally a singleton. -/
theorem proposition_288_4_univ [Fintype U] {G : TUGame U} (hN : G.N = Finset.univ)
    (hX : (imputations G).Nonempty) : ∃ x, nucleolus G = {x} := by
  obtain ⟨x, hx⟩ := proposition_288_1 hX
  refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => funext fun i => ?_⟩⟩
  exact nucleolus_eq_on_N hy hx i (hN ▸ Finset.mem_univ i)

/-- **Proposition 288.4** (O&R, pp. 288–289), under the chapter's standing assumption: the
nucleolus of a cohesive game is a singleton (on `N`). -/
theorem proposition_288_4_cohesive [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive) :
    ∃ x ∈ nucleolus G, ∀ y ∈ nucleolus G, ∀ i ∈ G.N, y i = x i :=
  proposition_288_4 (imputations_nonempty_of_cohesive hG)

/-- **Proposition 288.4** (O&R, pp. 288–289) as printed ("of any coalitional game") is false:
the nucleolus of `nucexEmptyGame` is empty, not a singleton. -/
theorem proposition_288_4_printed_false : ¬ ∃ x, nucleolus nucexEmptyGame = {x} := by
  rintro ⟨x, hx⟩
  have hmem : x ∈ nucleolus nucexEmptyGame := hx ▸ Set.mem_singleton x
  have := nucleolus_subset_imputations _ hmem
  rw [nucexEmptyGame_imputations] at this
  exact this

/-! ### Claim 14.3 o: the kernel may contain many imputations -/

/-- The symmetric imputations `(α, α, β, β, β)` of the market of Exercise 283.1 used for
claim 14.3 o (`α = 1/(n+1)`, `β = (3 - 2α)/3`). -/
noncomputable def nucexMarketPoint (n : ℕ) : Fin 5 → ℝ :=
  ![1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1), (3 - 2 / ((n : ℝ) + 1)) / 3,
    (3 - 2 / ((n : ℝ) + 1)) / 3, (3 - 2 / ((n : ℝ) + 1)) / 3]

/-- **Claim** (O&R, §14.3.3, p. 288). "As we have seen above the bargaining set of a game may
contain many imputations; the same is true of the kernel." The book gives no kernel example:
in the market of Exercise 283.1 the kernel equals the bargaining set (`market_kernel_eq`), and
both are infinite. -/
theorem claim_14_3_o :
    (kernel exercise265Market.game).Infinite ∧ (bargainingSet exercise265Market.game).Infinite := by
  have hmem : ∀ n : ℕ, nucexMarketPoint n ∈ bargainingSet exercise265Market.game := by
    intro n
    rw [exercise_283_1_a]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine ⟨1 / ((n : ℝ) + 1), (3 - 2 / ((n : ℝ) + 1)) / 3, by positivity, by linarith, ?_, rfl⟩
    have : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    rw [this]
    ring
  have hinj : Function.Injective nucexMarketPoint := by
    intro m n h
    have h0 := congrFun h 0
    simp only [nucexMarketPoint, Matrix.cons_val_zero] at h0
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hm.ne' hn.ne'] at h0
    have : (m : ℝ) = n := by linarith
    exact_mod_cast this
  have hbs : (bargainingSet exercise265Market.game).Infinite :=
    Set.infinite_of_injective_forall_mem hinj hmem
  exact ⟨market_kernel_eq ▸ hbs, hbs⟩

end OR.StableSetsNucleolus
