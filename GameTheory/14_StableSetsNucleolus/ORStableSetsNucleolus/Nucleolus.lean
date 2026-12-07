/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStableSetsNucleolus.Kernel
import ORCore.Balanced
import Mathlib.Data.Finset.Sort

/-!
# The nucleolus (O&R, §14.3.3, pp. 285–287)

* **Definition 286.1** (pp. 285–286), the primary definition: objections `(S, y)` to `x`
  (`IsNObjection`: `S` a coalition, `y` an imputation, `e(S, y) < e(S, x)`), counterobjections
  `T` (`IsNCounterobjection`: `e(T, y) > e(T, x)` and `e(T, y) ≥ e(S, x)`) and the nucleolus
  (`nucleolus`, `definition_286_1`). The "put differently" reformulation is `claim_14_3_k`.
* **The sorted excess vector** (p. 286): `E(x)` (`sortedExcess`), the excesses of all
  `2^|N| - 1` coalitions (nonempty subsets of `N`, `N` included; ORCore's `coalitions`) in
  nonincreasing order, as a list (`length_sortedExcess`). It does not depend on how ties are
  broken (`claim_14_3_m`, `claim_14_3_m_exists`); the levels `e₁(x) > ⋯ > e_K(x)`
  (`excessLevels`) and cells `Bₖ(x)` (`excessCell`) partition the coalitions
  (`claim_14_3_m_cells`, `excessCell_nonempty`). Lexicographic order (`LexLt`, `List.Lex`) and
  lexicographic minimality over the imputations (`IsLexMin`). The two formulations of the
  order agree (`claim_14_3_n`, through the cell profile `excessProfile`).
* **Counting form** of the order (`lexLt_iff_count`): `E(x) <_lex E(y)` iff for some `t` fewer
  coalitions have excess `≥ t` at `x` than at `y`, the counts agreeing above `t`. Consequences:
  asymmetry, irreflexivity, transitivity, trichotomy (`sortedExcess_eq_of_not_lexLt`), the
  criterion `lexLt_of_subset`, the coordinate form
  `lexLt_iff_exists_index` (via `excessCoord`), and the midpoint step `lexLt_midpoint`.
* **Lemma 286.2** (p. 286): the nucleolus is the set of imputations with lexicographically
  minimal `E(x)` (`lemma_286_2`, `mem_nucleolus_iff`; this is also claim 14.3 l). The second
  half of the book's proof has a non sequitur (correction): we take `S` maximising `e(S, x)`
  among the coalitions with `e(S, y) < e(S, x)`.
* **Lemma 287.1** (p. 287): the nucleolus is a subset of the kernel (`lemma_287_1`). The book
  states the sign facts for `y = x + ε1_i - ε1_j` reversed (correction; correct versions
  `lemma_287_1_excess_lt_iff`, `lemma_287_1_excess_gt_iff`); the lexicographic step is
  `lemma_287_1_lexLt`.

Verbal (source map): the interpretation of objections and counterobjections (p. 286).
-/

namespace OR.StableSetsNucleolus

open OR.Core

variable {U : Type*}

/-! ### Definition 286.1 -/

/-- **Definition 286.1** (O&R, pp. 285–286). The pair `(S, y)` (a coalition `S` and an
imputation `y`) is an objection to `x`: `e(S, x) > e(S, y)`. -/
def IsNObjection (G : TUGame U) (x : U → ℝ) (S : Finset U) (y : U → ℝ) : Prop :=
  IsCoalition G.N S ∧ y ∈ imputations G ∧ excess G S y < excess G S x

/-- **Definition 286.1** (O&R, p. 286). The coalition `T` is a counterobjection to the objection
`(S, y)` to `x`: `e(T, y) > e(T, x)` and `e(T, y) ≥ e(S, x)`. -/
def IsNCounterobjection (G : TUGame U) (x : U → ℝ) (S : Finset U) (y : U → ℝ) (T : Finset U) :
    Prop :=
  IsCoalition G.N T ∧ excess G T x < excess G T y ∧ excess G S x ≤ excess G T y

/-- **Definition 286.1** (O&R, p. 286). The nucleolus: the imputations `x` such that every
objection to `x` has a counterobjection. -/
def nucleolus (G : TUGame U) : Set (U → ℝ) :=
  {x | x ∈ imputations G ∧ ∀ S y, IsNObjection G x S y → ∃ T, IsNCounterobjection G x S y T}

/-- **Definition 286.1** (O&R, p. 286), name of the book item, unfolded. -/
theorem definition_286_1 (G : TUGame U) (x : U → ℝ) :
    x ∈ nucleolus G ↔ x ∈ imputations G ∧ ∀ (S : Finset U) (y : U → ℝ),
      (IsCoalition G.N S ∧ y ∈ imputations G ∧ excess G S y < excess G S x) →
      ∃ T : Finset U, IsCoalition G.N T ∧ excess G T x < excess G T y ∧
        excess G S x ≤ excess G T y :=
  Iff.rfl

/-- The nucleolus consists of imputations. -/
theorem nucleolus_subset_imputations (G : TUGame U) : nucleolus G ⊆ imputations G :=
  fun _ hx => hx.1

/-- **Definition 286.1** (O&R, p. 285): the parenthetical "i.e.": `e(S, x) > e(S, y)` iff
`y(S) > x(S)`. -/
theorem excess_lt_excess_iff (G : TUGame U) (S : Finset U) (x y : U → ℝ) :
    excess G S y < excess G S x ↔ ∑ i ∈ S, x i < ∑ i ∈ S, y i := by
  unfold excess
  constructor <;> intro h <;> linarith

/-- **Claim** (O&R, §14.3.3, p. 286), "Put differently": an imputation is outside the nucleolus
iff the excess of some coalition `S` can be reduced (an objection `(S, y)`) such that every
coalition whose excess increases ends up with an excess below the original excess of `S`. -/
theorem claim_14_3_k {G : TUGame U} {x : U → ℝ} (hx : x ∈ imputations G) :
    x ∉ nucleolus G ↔ ∃ S y, IsNObjection G x S y ∧ ∀ T, IsCoalition G.N T →
      excess G T x < excess G T y → excess G T y < excess G S x := by
  constructor
  · intro h
    by_contra hno
    refine h ⟨hx, fun S y hobj => ?_⟩
    by_contra hT
    refine hno ⟨S, y, hobj, fun T hTc hTlt => ?_⟩
    by_contra hle
    exact hT ⟨T, hTc, hTlt, not_lt.1 hle⟩
  · rintro ⟨S, y, hobj, hno⟩ ⟨-, h⟩
    obtain ⟨T, hTc, hTlt, hTle⟩ := h S y hobj
    exact absurd hTle (not_le.2 (hno T hTc hTlt))

/-! ### Coalitions and the sorted excess vector `E(x)` -/

/-- **Remark** (O&R, p. 286): there are `2^|N| - 1` coalitions (ORCore's `coalitions N`). -/
theorem card_coalitions (N : Finset U) : (coalitions N).card = 2 ^ N.card - 1 := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := N.powerset)
    (fun S : Finset U => S.Nonempty)
  have h2 : N.powerset.filter (fun S => ¬ S.Nonempty) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨Finset.empty_subset _, rfl⟩
  rw [h2, Finset.card_singleton, Finset.card_powerset] at h
  unfold coalitions
  omega

/-- **Definition** (O&R, §14.3.3, p. 286). The vector `E(x)` of excesses of all coalitions, sorted
in nonincreasing order (as a list of length `2^|N| - 1`, `length_sortedExcess`; independent of
how ties are broken, `claim_14_3_m`). -/
noncomputable def sortedExcess (G : TUGame U) (x : U → ℝ) : List ℝ :=
  ((coalitions G.N).val.map (fun S => excess G S x)).sort (· ≥ ·)

/-- `E(x)` is nonincreasing. -/
theorem sortedExcess_pairwise (G : TUGame U) (x : U → ℝ) :
    (sortedExcess G x).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- `E(x)` lists the excesses of the coalitions, with multiplicity. -/
theorem sortedExcess_coe (G : TUGame U) (x : U → ℝ) :
    (sortedExcess G x : Multiset ℝ) = (coalitions G.N).val.map (fun S => excess G S x) :=
  Multiset.sort_eq _ _

/-- `E(x)` has `2^|N| - 1` coordinates. -/
theorem length_sortedExcess (G : TUGame U) (x : U → ℝ) :
    (sortedExcess G x).length = 2 ^ G.N.card - 1 := by
  rw [sortedExcess, Multiset.length_sort, Multiset.card_map, ← card_coalitions G.N]
  rfl

/-- **Definition** (O&R, §14.3.3, p. 286). `E(x)` is lexicographically less than `E(y)`: at the
first coordinate where they differ, `E(x)` is smaller. -/
def LexLt (G : TUGame U) (x y : U → ℝ) : Prop :=
  List.Lex (· < ·) (sortedExcess G x) (sortedExcess G y)

/-- **Definition** (O&R, §14.3.3, p. 286). `E(x)` is lexicographically minimal (over the
imputations). -/
def IsLexMin (G : TUGame U) (x : U → ℝ) : Prop :=
  x ∈ imputations G ∧ ∀ y ∈ imputations G, ¬ LexLt G y x

/-! ### Counting form of the lexicographic order -/

/-- The number of coalitions whose excess at `x` is at least `t`. -/
noncomputable def excessCount (G : TUGame U) (x : U → ℝ) (t : ℝ) : ℕ :=
  ((coalitions G.N).filter (fun S => t ≤ excess G S x)).card

/-- In a nonincreasing list headed by `c`, no entry is above `c`. -/
theorem countP_cons_eq_zero {c s : ℝ} {l : List ℝ} (hl : (c :: l).Pairwise (· ≥ ·))
    (hs : c < s) : (c :: l).countP (fun r => decide (s ≤ r)) = 0 := by
  rw [List.countP_eq_zero]
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · simpa using hs
  · have := List.rel_of_pairwise_cons hl hr
    simp only [decide_eq_true_eq, not_le]
    exact lt_of_le_of_lt this hs

/-- A list headed by `c` has an entry `≥ s` when `s ≤ c`. -/
theorem countP_cons_pos {c s : ℝ} {l : List ℝ} (hs : s ≤ c) :
    0 < (c :: l).countP (fun r => decide (s ≤ r)) :=
  List.countP_pos_iff.2 ⟨c, List.mem_cons_self, by simpa using hs⟩

/-- Lexicographic order of nonincreasing real lists in counting form: `a` is lexicographically
less than `b` iff, at some threshold `t`, `a` has fewer entries `≥ t` than `b`, and the same
number of entries `≥ s` for every `s > t`. -/
theorem lex_lt_iff_countP {a b : List ℝ} (ha : a.Pairwise (· ≥ ·)) (hb : b.Pairwise (· ≥ ·)) :
    List.Lex (· < ·) a b ↔ ∃ t : ℝ, a.countP (fun r => decide (t ≤ r)) <
      b.countP (fun r => decide (t ≤ r)) ∧ ∀ s : ℝ, t < s →
        a.countP (fun r => decide (s ≤ r)) = b.countP (fun r => decide (s ≤ r)) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons d b' =>
      simp only [List.nil_lex_cons', true_iff, List.countP_nil]
      exact ⟨d, countP_cons_pos le_rfl, fun s hs => (countP_cons_eq_zero hb hs).symm⟩
  | cons c a' ih =>
    cases b with
    | nil => simp
    | cons d b' =>
      rw [List.cons_lex_cons_iff, ih ha.of_cons hb.of_cons]
      constructor
      · rintro (hcd | ⟨rfl, t, ht, hts⟩)
        · refine ⟨d, ?_, fun s hs => ?_⟩
          · rw [countP_cons_eq_zero ha hcd]
            exact countP_cons_pos le_rfl
          · rw [countP_cons_eq_zero ha (hcd.trans hs), countP_cons_eq_zero hb hs]
        · refine ⟨t, ?_, fun s hs => ?_⟩
          · rw [List.countP_cons, List.countP_cons]
            omega
          · rw [List.countP_cons, List.countP_cons, hts s hs]
      · rintro ⟨t, ht, hts⟩
        rcases lt_trichotomy c d with hcd | rfl | hdc
        · exact Or.inl hcd
        · refine Or.inr ⟨rfl, t, ?_, fun s hs => ?_⟩
          · rw [List.countP_cons, List.countP_cons] at ht
            omega
          · have h := hts s hs
            rw [List.countP_cons, List.countP_cons] at h
            omega
        · exfalso
          rcases lt_or_ge t c with htc | hct
          · have h := hts c htc
            rw [countP_cons_eq_zero hb hdc] at h
            exact (countP_cons_pos (l := a') le_rfl).ne' h
          · rw [countP_cons_eq_zero hb (lt_of_lt_of_le hdc hct)] at ht
            omega

/-- Counting the entries `≥ t` of `E(x)`. -/
theorem countP_sortedExcess (G : TUGame U) (x : U → ℝ) (t : ℝ) :
    (sortedExcess G x).countP (fun r => decide (t ≤ r)) = excessCount G x t := by
  rw [← Multiset.coe_countP, sortedExcess_coe, Multiset.countP_map]
  rfl

/-- **Lexicographic order in counting form.** `E(x)` is lexicographically less than `E(y)` iff
for some threshold `t` fewer coalitions have excess `≥ t` at `x` than at `y`, while for every
`s > t` the numbers of coalitions with excess `≥ s` agree. -/
theorem lexLt_iff_count {G : TUGame U} {x y : U → ℝ} :
    LexLt G x y ↔ ∃ t : ℝ, excessCount G x t < excessCount G y t ∧
      ∀ s : ℝ, t < s → excessCount G x s = excessCount G y s := by
  simp only [LexLt, lex_lt_iff_countP (sortedExcess_pairwise G x) (sortedExcess_pairwise G y),
    countP_sortedExcess]

/-- The lexicographic order is asymmetric. -/
theorem lexLt_asymm {G : TUGame U} {x y : U → ℝ} (h₁ : LexLt G x y) : ¬ LexLt G y x := by
  intro h₂
  obtain ⟨t₁, h₁, e₁⟩ := lexLt_iff_count.1 h₁
  obtain ⟨t₂, h₂, e₂⟩ := lexLt_iff_count.1 h₂
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · have := e₁ t₂ h
    omega
  · omega
  · have := e₂ t₁ h
    omega

/-- The lexicographic order is irreflexive. -/
theorem lexLt_irrefl (G : TUGame U) (x : U → ℝ) : ¬ LexLt G x x :=
  fun h => lexLt_asymm h h

/-- The lexicographic order is transitive. -/
theorem lexLt_trans {G : TUGame U} {x y z : U → ℝ} (h₁ : LexLt G x y) (h₂ : LexLt G y z) :
    LexLt G x z := by
  obtain ⟨t₁, h₁, e₁⟩ := lexLt_iff_count.1 h₁
  obtain ⟨t₂, h₂, e₂⟩ := lexLt_iff_count.1 h₂
  rw [lexLt_iff_count]
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · refine ⟨t₂, ?_, fun s hs => (e₁ s (h.trans hs)).trans (e₂ s hs)⟩
    have := e₁ t₂ h
    omega
  · exact ⟨t₁, h₁.trans h₂, fun s hs => (e₁ s hs).trans (e₂ s hs)⟩
  · refine ⟨t₁, ?_, fun s hs => (e₁ s hs).trans (e₂ s (h.trans hs))⟩
    have := e₂ t₁ h
    omega

/-- **Key criterion.** If, above the level `t`, no coalition's excess at `y` exceeds its excess
at `x` (`e(S, y) ≥ t ⇒ e(S, y) ≤ e(S, x)`), and some coalition with `e(S, x) ≥ t` has
`e(S, y) < e(S, x)`, then `E(y)` is lexicographically less than `E(x)`. -/
theorem lexLt_of_subset {G : TUGame U} {x y : U → ℝ} {t : ℝ}
    (hsub : ∀ S, IsCoalition G.N S → t ≤ excess G S y → excess G S y ≤ excess G S x)
    (hw : ∃ S, IsCoalition G.N S ∧ t ≤ excess G S x ∧ excess G S y < excess G S x) :
    LexLt G y x := by
  classical
  obtain ⟨S, hS, htS, hlt⟩ := hw
  set W := (coalitions G.N).filter (fun S => t ≤ excess G S x ∧ excess G S y < excess G S x)
    with hW
  have hWne : W.Nonempty := ⟨S, Finset.mem_filter.2 ⟨mem_coalitions.2 hS, htS, hlt⟩⟩
  obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image W (fun S => excess G S x) hWne
  obtain ⟨hT₀C, htT₀, hltT₀⟩ := Finset.mem_filter.1 hT₀
  rw [lexLt_iff_count]
  refine ⟨excess G T₀ x, ?_, fun s hs => ?_⟩
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨T₀, Finset.mem_filter.2 ⟨hT₀C, le_rfl⟩, fun h => ?_⟩
      exact absurd (Finset.mem_filter.1 h).2 (not_le.2 hltT₀)
    · intro R hR
      obtain ⟨hRC, hR'⟩ := Finset.mem_filter.1 hR
      exact Finset.mem_filter.2 ⟨hRC, hR'.trans (hsub R (mem_coalitions.1 hRC) (htT₀.trans hR'))⟩
  · unfold excessCount
    congr 1
    apply Finset.filter_congr
    intro R hRC
    constructor
    · intro h
      exact h.trans (hsub R (mem_coalitions.1 hRC) (by linarith))
    · intro h
      by_contra hcon
      have hRW : R ∈ W := Finset.mem_filter.2 ⟨hRC, by linarith, by linarith [not_le.1 hcon]⟩
      have := hmax R hRW
      linarith

/-! ### Claim 14.3 m: `E(x)` is well defined; the cells `B_k(x)` -/

/-- **Claim** (O&R, §14.3.3, p. 286). `E(x)` is well defined: for every enumeration
`S₁, …, S_{2^|N|-1}` of the coalitions (each exactly once) with
`e(S_ℓ, x) ≥ e(S_{ℓ+1}, x)`, the vector `(e(S_ℓ, x))_ℓ` is `E(x)`, whatever the tie-breaking. -/
theorem claim_14_3_m (G : TUGame U) (x : U → ℝ) (L : List (Finset U))
    (hL : (L : Multiset (Finset U)) = (coalitions G.N).val)
    (hsort : L.Pairwise (fun S T => excess G T x ≤ excess G S x)) :
    L.map (fun S => excess G S x) = sortedExcess G x := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · exact List.pairwise_map.2 hsort
  · exact sortedExcess_pairwise G x
  · rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, hL, sortedExcess_coe]

/-- **Claim** (O&R, §14.3.3, p. 286). An ordering `S₁, …, S_{2^|N|-1}` of the coalitions with
nonincreasing excesses exists. -/
theorem claim_14_3_m_exists (G : TUGame U) (x : U → ℝ) :
    ∃ L : List (Finset U), (L : Multiset (Finset U)) = (coalitions G.N).val ∧
      L.Pairwise (fun S T => excess G T x ≤ excess G S x) := by
  refine ⟨(coalitions G.N).toList.mergeSort (fun S T => decide (excess G T x ≤ excess G S x)),
    ?_, ?_⟩
  · rw [Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _), Finset.coe_toList]
  · have h := List.pairwise_mergeSort (le := fun S T => decide (excess G T x ≤ excess G S x))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        linarith)
      (fun a b => by simpa using le_total _ _) (coalitions G.N).toList
    simpa using h

/-- **Definition** (O&R, §14.3.3, p. 286). The distinct excess levels `e₁(x) > e₂(x) > ⋯ > e_K(x)`
of the coalitions at `x`. -/
noncomputable def excessLevels (G : TUGame U) (x : U → ℝ) : List ℝ :=
  ((coalitions G.N).image (fun S => excess G S x)).sort (· ≥ ·)

/-- **Claim 14.3 m** (O&R, p. 286): `e₁(x) > e₂(x) > ⋯ > e_K(x)`. -/
theorem excessLevels_pairwise (G : TUGame U) (x : U → ℝ) :
    (excessLevels G x).Pairwise (· > ·) :=
  (Finset.sortedGT_sort _).pairwise

/-- The excess levels are the excesses of coalitions. -/
theorem mem_excessLevels {G : TUGame U} {x : U → ℝ} {r : ℝ} :
    r ∈ excessLevels G x ↔ ∃ S, IsCoalition G.N S ∧ excess G S x = r := by
  simp only [excessLevels, Finset.mem_sort, Finset.mem_image, mem_coalitions]

/-- **Definition** (O&R, §14.3.3, p. 286). The cell of the level `r`: the coalitions with excess
`r` at `x` (so `B_k(x) = excessCell G x (eₖ(x))`). -/
noncomputable def excessCell (G : TUGame U) (x : U → ℝ) (r : ℝ) : Finset (Finset U) :=
  (coalitions G.N).filter (fun S => excess G S x = r)

/-- **Claim 14.3 m** (O&R, p. 286): the cells `B₁(x), …, B_K(x)` partition the coalitions: every
coalition lies in the cell of exactly one level. -/
theorem claim_14_3_m_cells (G : TUGame U) (x : U → ℝ) {S : Finset U} (hS : IsCoalition G.N S) :
    ∃! r, r ∈ excessLevels G x ∧ S ∈ excessCell G x r := by
  refine ⟨excess G S x, ⟨mem_excessLevels.2 ⟨S, hS, rfl⟩,
    Finset.mem_filter.2 ⟨mem_coalitions.2 hS, rfl⟩⟩, fun r ⟨_, hr⟩ => ?_⟩
  exact (Finset.mem_filter.1 hr).2.symm

/-- **Claim 14.3 m** (O&R, p. 286): every cell is nonempty. -/
theorem excessCell_nonempty {G : TUGame U} {x : U → ℝ} {r : ℝ} (hr : r ∈ excessLevels G x) :
    (excessCell G x r).Nonempty := by
  obtain ⟨S, hS, rfl⟩ := mem_excessLevels.1 hr
  exact ⟨S, Finset.mem_filter.2 ⟨mem_coalitions.2 hS, rfl⟩⟩

/-! ### Claim 14.3 n: lexicographic order via the cells -/

/-- The levels `eₖ(x)` with the cell sizes `|Bₖ(x)|`, `k = 1, …, K`. -/
noncomputable def excessProfile (G : TUGame U) (x : U → ℝ) : List (ℝ × ℕ) :=
  (excessLevels G x).map (fun r => (r, (excessCell G x r).card))

/-- The total size of the cells of levels `≥ t` in a list of (level, size) pairs. -/
noncomputable def profileCount (l : List (ℝ × ℕ)) (t : ℝ) : ℕ :=
  ((l.filter (fun q => decide (t ≤ q.1))).map Prod.snd).sum

/-- `profileCount` of a cons. -/
theorem profileCount_cons (p : ℝ × ℕ) (l : List (ℝ × ℕ)) (t : ℝ) :
    profileCount (p :: l) t = (if t ≤ p.1 then p.2 else 0) + profileCount l t := by
  by_cases h : t ≤ p.1 <;> simp [profileCount, h]

/-- `profileCount` vanishes above every level. -/
theorem profileCount_eq_zero {l : List (ℝ × ℕ)} {s : ℝ} (h : ∀ q ∈ l, q.1 < s) :
    profileCount l s = 0 := by
  unfold profileCount
  rw [List.filter_eq_nil_iff.2 (fun q hq => by simpa using h q hq)]
  rfl

/-- In a list with strictly decreasing levels headed by `p`, the tail has levels below `p.1`. -/
theorem profileCount_tail_eq_zero {p : ℝ × ℕ} {l : List (ℝ × ℕ)}
    (hl : (p :: l).Pairwise (fun p q => q.1 < p.1)) {s : ℝ} (hs : p.1 ≤ s) :
    profileCount l s = 0 :=
  profileCount_eq_zero fun _ hq => lt_of_lt_of_le (List.rel_of_pairwise_cons hl hq) hs

/-- In a list with strictly decreasing levels headed by `p`, nothing lies above `p.1`. -/
theorem profileCount_head_eq_zero {p : ℝ × ℕ} {l : List (ℝ × ℕ)}
    (hl : (p :: l).Pairwise (fun p q => q.1 < p.1)) {s : ℝ} (hs : p.1 < s) :
    profileCount (p :: l) s = 0 := by
  rw [profileCount_cons, profileCount_tail_eq_zero hl hs.le]
  simp [not_le.2 hs]

/-- At its own head level, a list with strictly decreasing levels counts exactly the head size. -/
theorem profileCount_head {p : ℝ × ℕ} {l : List (ℝ × ℕ)}
    (hl : (p :: l).Pairwise (fun p q => q.1 < p.1)) :
    profileCount (p :: l) p.1 = p.2 := by
  rw [profileCount_cons, profileCount_tail_eq_zero hl le_rfl]
  simp

/-- The book's second formulation of the lexicographic order (lists of levels with cell sizes,
compared by: smaller level, or equal level and smaller cell) in counting form. -/
theorem lex_profile_iff {l₁ l₂ : List (ℝ × ℕ)} (h₁ : l₁.Pairwise (fun p q => q.1 < p.1))
    (h₂ : l₂.Pairwise (fun p q => q.1 < p.1)) (p₁ : ∀ p ∈ l₁, 0 < p.2)
    (p₂ : ∀ p ∈ l₂, 0 < p.2) :
    List.Lex (fun p q : ℝ × ℕ => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) l₁ l₂ ↔
      ∃ t : ℝ, profileCount l₁ t < profileCount l₂ t ∧
        ∀ s : ℝ, t < s → profileCount l₁ s = profileCount l₂ s := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [profileCount]
    | cons q l₂' =>
      simp only [List.nil_lex_cons', true_iff]
      refine ⟨q.1, ?_, fun s hs => ?_⟩
      · rw [profileCount_head h₂]
        exact p₂ q List.mem_cons_self
      · rw [profileCount_head_eq_zero h₂ hs]
        rfl
  | cons p l₁' ih =>
    cases l₂ with
    | nil => simp [profileCount]
    | cons q l₂' =>
      rw [List.cons_lex_cons_iff, ih h₁.of_cons h₂.of_cons
        (fun r hr => p₁ r (List.mem_cons_of_mem _ hr))
        (fun r hr => p₂ r (List.mem_cons_of_mem _ hr))]
      constructor
      · rintro ((hlt | ⟨heq, hlt⟩) | ⟨rfl, t, ht, hts⟩)
        · refine ⟨q.1, ?_, fun s hs => ?_⟩
          · rw [profileCount_head_eq_zero h₁ hlt, profileCount_head h₂]
            exact p₂ q List.mem_cons_self
          · rw [profileCount_head_eq_zero h₁ (hlt.trans hs), profileCount_head_eq_zero h₂ hs]
        · refine ⟨p.1, ?_, fun s hs => ?_⟩
          · rw [profileCount_head h₁, heq, profileCount_head h₂]
            exact hlt
          · rw [profileCount_head_eq_zero h₁ hs, profileCount_head_eq_zero h₂ (heq ▸ hs)]
        · refine ⟨t, ?_, fun s hs => ?_⟩
          · rw [profileCount_cons, profileCount_cons]
            omega
          · rw [profileCount_cons, profileCount_cons, hts s hs]
      · rintro ⟨t, ht, hts⟩
        rcases lt_trichotomy p.1 q.1 with h | h | h
        · exact Or.inl (Or.inl h)
        · rcases lt_trichotomy p.2 q.2 with h' | h' | h'
          · exact Or.inl (Or.inr ⟨h, h'⟩)
          · have hpq : p = q := Prod.ext h h'
            subst hpq
            refine Or.inr ⟨rfl, t, ?_, fun s hs => ?_⟩
            · rw [profileCount_cons, profileCount_cons] at ht
              omega
            · have h2 := hts s hs
              rw [profileCount_cons, profileCount_cons] at h2
              omega
          · exfalso
            rcases lt_trichotomy t p.1 with htp | rfl | htp
            · have h2 := hts p.1 htp
              rw [profileCount_head h₁, h, profileCount_head h₂] at h2
              omega
            · rw [profileCount_head h₁, h, profileCount_head h₂] at ht
              omega
            · rw [profileCount_head_eq_zero h₂ (h ▸ htp)] at ht
              omega
        · exfalso
          rcases lt_or_ge t p.1 with htp | htp
          · have h2 := hts p.1 htp
            rw [profileCount_head h₁, profileCount_head_eq_zero h₂ h] at h2
            exact (p₁ p List.mem_cons_self).ne' h2
          · rw [profileCount_head_eq_zero h₂ (lt_of_lt_of_le h htp)] at ht
            omega

/-- The profile lists strictly decreasing levels. -/
theorem excessProfile_pairwise (G : TUGame U) (x : U → ℝ) :
    (excessProfile G x).Pairwise (fun p q => q.1 < p.1) :=
  List.pairwise_map.2 (excessLevels_pairwise G x)

/-- The profile lists nonempty cells. -/
theorem excessProfile_pos {G : TUGame U} {x : U → ℝ} :
    ∀ p ∈ excessProfile G x, 0 < p.2 := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  exact Finset.card_pos.2 (excessCell_nonempty hr)

/-- Counting coalitions through the profile. -/
theorem profileCount_excessProfile (G : TUGame U) (x : U → ℝ) (t : ℝ) :
    profileCount (excessProfile G x) t = excessCount G x t := by
  classical
  unfold profileCount excessProfile excessLevels excessCount
  rw [List.filter_map, List.map_map,
    ← List.sum_toFinset _ ((Finset.sort_nodup _ _).filter _), List.toFinset_filter,
    Finset.sort_toFinset]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun S => excess G S x)
    (t := ((coalitions G.N).image (fun S => excess G S x)).filter (fun r => decide (t ≤ r)))]
  · apply Finset.sum_congr rfl
    intro r hr
    simp only [Finset.mem_filter, Function.comp_apply, decide_eq_true_eq] at hr
    simp only [Function.comp_apply, excessCell, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro S _
    constructor
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact hr.2
    · intro h
      exact h.2
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS
    simp only [Finset.coe_filter, Finset.mem_image, decide_eq_true_eq, Set.mem_ofPred_eq]
    exact ⟨⟨S, hS.1, rfl⟩, hS.2⟩

/-- **Claim** (O&R, §14.3.3, p. 286). The two formulations of "`E(x)` is lexicographically less
than `E(y)`" agree: the first differing coordinate of `E(x)` is smaller iff, comparing the levels
`eₖ` with their cell sizes `|Bₖ|` in order, at the first difference either
`e_{k*}(x) < e_{k*}(y)`, or `e_{k*}(x) = e_{k*}(y)` and `|B_{k*}(x)| < |B_{k*}(y)|`. -/
theorem claim_14_3_n (G : TUGame U) (x y : U → ℝ) :
    LexLt G x y ↔ List.Lex (fun p q : ℝ × ℕ => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))
      (excessProfile G x) (excessProfile G y) := by
  rw [lexLt_iff_count, lex_profile_iff (excessProfile_pairwise G x) (excessProfile_pairwise G y)
    excessProfile_pos excessProfile_pos]
  simp only [profileCount_excessProfile]

/-! ### Coordinates of `E(x)` (for Section 14.3.3's existence and uniqueness results) -/

/-- The `k`-th coordinate `E_{k+1}(x)` of `E(x)` (0-indexed; `0` beyond the length). -/
noncomputable def excessCoord (G : TUGame U) (x : U → ℝ) (k : ℕ) : ℝ :=
  (sortedExcess G x).getD k 0

/-- Lexicographic order of lists of equal length via indices. -/
theorem lex_iff_exists_index {a b : List ℝ} (hab : a.length = b.length) :
    List.Lex (· < ·) a b ↔ ∃ k < a.length, (∀ l < k, a.getD l 0 = b.getD l 0) ∧
      a.getD k 0 < b.getD k 0 := by
  induction a generalizing b with
  | nil => cases b with
    | nil => simp
    | cons d b' => simp at hab
  | cons c a' ih =>
    cases b with
    | nil => simp at hab
    | cons d b' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hab
      rw [List.cons_lex_cons_iff, ih hab]
      constructor
      · rintro (h | ⟨rfl, k, hk, hl, hlt⟩)
        · exact ⟨0, by simp, fun l hl => absurd hl (Nat.not_lt_zero _), by simpa using h⟩
        · refine ⟨k + 1, by simpa using hk, fun l hl' => ?_, by simpa using hlt⟩
          cases l with
          | zero => rfl
          | succ l => simpa using hl l (by omega)
      · rintro ⟨k, hk, hl, hlt⟩
        cases k with
        | zero => exact Or.inl (by simpa using hlt)
        | succ k =>
          refine Or.inr ⟨by simpa using hl 0 (by omega), k, by simpa using hk,
            fun l hl' => by simpa using hl (l + 1) (by omega), by simpa using hlt⟩

/-- **Lexicographic order by coordinates.** `E(x)` is lexicographically less than `E(y)` iff at
some coordinate `k < 2^|N| - 1` they first differ and `E_k(x) < E_k(y)`. -/
theorem lexLt_iff_exists_index {G : TUGame U} {x y : U → ℝ} :
    LexLt G x y ↔ ∃ k < 2 ^ G.N.card - 1, (∀ l < k, excessCoord G x l = excessCoord G y l) ∧
      excessCoord G x k < excessCoord G y k := by
  rw [LexLt, lex_iff_exists_index (by rw [length_sortedExcess, length_sortedExcess]),
    length_sortedExcess]
  rfl

/-- Trichotomy for lists of equal length: neither lexicographically less means equal. -/
theorem eq_of_not_lex {a b : List ℝ} (hab : a.length = b.length)
    (h₁ : ¬ List.Lex (· < ·) a b) (h₂ : ¬ List.Lex (· < ·) b a) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons d b' => simp at hab
  | cons c a' ih =>
    cases b with
    | nil => simp at hab
    | cons d b' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hab
      rw [List.cons_lex_cons_iff] at h₁ h₂
      rcases lt_trichotomy c d with h | rfl | h
      · exact absurd (Or.inl h) h₁
      · rw [ih hab (fun h => h₁ (Or.inr ⟨rfl, h⟩)) (fun h => h₂ (Or.inr ⟨rfl, h⟩))]
      · exact absurd (Or.inl h) h₂

/-- If neither `E(x) <_lex E(y)` nor `E(y) <_lex E(x)`, then `E(x) = E(y)`. -/
theorem sortedExcess_eq_of_not_lexLt {G : TUGame U} {x y : U → ℝ} (h₁ : ¬ LexLt G x y)
    (h₂ : ¬ LexLt G y x) : sortedExcess G x = sortedExcess G y :=
  eq_of_not_lex (by rw [length_sortedExcess, length_sortedExcess]) h₁ h₂

/-! ### Convex combinations -/

/-- The excess is affine: `e(R, (x + y)/2) = (e(R, x) + e(R, y))/2`. -/
theorem excess_midpoint (G : TUGame U) (R : Finset U) (x y : U → ℝ) :
    excess G R (fun i => (x i + y i) / 2) = (excess G R x + excess G R y) / 2 := by
  unfold excess
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  ring

/-- The midpoint of two imputations is an imputation. -/
theorem midpoint_mem_imputations {G : TUGame U} {x y : U → ℝ} (hx : x ∈ imputations G)
    (hy : y ∈ imputations G) : (fun i => (x i + y i) / 2) ∈ imputations G := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← Finset.sum_div, Finset.sum_add_distrib, hx.1, hy.1]
    ring
  · have h1 := hx.2 i hi
    have h2 := hy.2 i hi
    dsimp only
    linarith

/-- Equal sorted excess vectors have equal counts. -/
theorem excessCount_eq_of_sortedExcess_eq {G : TUGame U} {x y : U → ℝ}
    (hE : sortedExcess G x = sortedExcess G y) (t : ℝ) :
    excessCount G x t = excessCount G y t := by
  rw [← countP_sortedExcess, hE, countP_sortedExcess]

/-- **Midpoint step** (O&R, proof of Proposition 288.4, p. 289). If `E(x) = E(y)` but some
coalition has different excesses at `x` and `y`, then `E((x + y)/2)` is lexicographically less
than `E(x)`. -/
theorem lexLt_midpoint {G : TUGame U} {x y : U → ℝ} (hE : sortedExcess G x = sortedExcess G y)
    (hS : ∃ S, IsCoalition G.N S ∧ excess G S x ≠ excess G S y) :
    LexLt G (fun i => (x i + y i) / 2) x := by
  classical
  obtain ⟨S, hSc, hSne⟩ := hS
  set D := (coalitions G.N).filter (fun S => excess G S x ≠ excess G S y) with hD
  have hDne : D.Nonempty := ⟨S, Finset.mem_filter.2 ⟨mem_coalitions.2 hSc, hSne⟩⟩
  obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image D
    (fun S => max (excess G S x) (excess G S y)) hDne
  obtain ⟨hT₀C, hT₀ne⟩ := Finset.mem_filter.1 hT₀
  set m := max (excess G T₀ x) (excess G T₀ y) with hm
  have hsame : ∀ R ∈ coalitions G.N, m ≤ excess G R (fun i => (x i + y i) / 2) →
      excess G R x = excess G R y := by
    intro R hR h
    by_contra hne
    have h1 := hmax R (Finset.mem_filter.2 ⟨hR, hne⟩)
    have h2 := le_max_left (excess G R x) (excess G R y)
    have h3 := le_max_right (excess G R x) (excess G R y)
    rw [excess_midpoint] at h
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> linarith
  rw [lexLt_iff_count]
  refine ⟨m, ?_, fun s hs => ?_⟩
  · have hzx : (coalitions G.N).filter (fun R => m ≤ excess G R (fun i => (x i + y i) / 2)) ⊆
        (coalitions G.N).filter (fun R => m ≤ excess G R x) := by
      intro R hR
      obtain ⟨hRC, hR'⟩ := Finset.mem_filter.1 hR
      have h' := hsame R hRC hR'
      rw [excess_midpoint, h'] at hR'
      exact Finset.mem_filter.2 ⟨hRC, by rw [h']; linarith⟩
    have hzy : (coalitions G.N).filter (fun R => m ≤ excess G R (fun i => (x i + y i) / 2)) ⊆
        (coalitions G.N).filter (fun R => m ≤ excess G R y) := by
      intro R hR
      obtain ⟨hRC, hR'⟩ := Finset.mem_filter.1 hR
      have h' := hsame R hRC hR'
      rw [excess_midpoint, h'] at hR'
      exact Finset.mem_filter.2 ⟨hRC, by linarith⟩
    have hT₀z : T₀ ∉ (coalitions G.N).filter
        (fun R => m ≤ excess G R (fun i => (x i + y i) / 2)) :=
      fun h => hT₀ne (hsame T₀ hT₀C (Finset.mem_filter.1 h).2)
    rcases max_choice (excess G T₀ x) (excess G T₀ y) with h | h
    · apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hzx]
      exact ⟨T₀, Finset.mem_filter.2 ⟨hT₀C, by rw [hm, h]⟩, hT₀z⟩
    · rw [excessCount_eq_of_sortedExcess_eq hE m]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hzy]
      exact ⟨T₀, Finset.mem_filter.2 ⟨hT₀C, by rw [hm, h]⟩, hT₀z⟩
  · unfold excessCount
    congr 1
    apply Finset.filter_congr
    intro R hR
    rw [excess_midpoint]
    by_cases hR' : excess G R x = excess G R y
    · rw [hR']
      constructor <;> intro h <;> linarith
    · have h1 := hmax R (Finset.mem_filter.2 ⟨hR, hR'⟩)
      have h2 := le_max_left (excess G R x) (excess G R y)
      have h3 := le_max_right (excess G R x) (excess G R y)
      constructor <;> intro h <;> linarith

/-! ### Lemma 286.2 -/

/-- **Lemma 286.2** (O&R, p. 286). The nucleolus (Definition 286.1) is the set of imputations
`x` for which `E(x)` is lexicographically minimal. The second half of the book's proof has a non
sequitur (correction): here the objection is built on a coalition `S` maximising `e(S, x)` among
those with `e(S, y) < e(S, x)`. -/
theorem lemma_286_2 (G : TUGame U) : nucleolus G = {x | IsLexMin G x} := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hnuc⟩
    refine ⟨hx, fun y hy hlt => ?_⟩
    have hD : ∃ S, IsCoalition G.N S ∧ excess G S y < excess G S x := by
      by_contra hno
      obtain ⟨t, ht, -⟩ := lexLt_iff_count.1 hlt
      refine absurd ht (not_lt.2 (Finset.card_le_card fun R hR => ?_))
      obtain ⟨hRC, hR'⟩ := Finset.mem_filter.1 hR
      exact Finset.mem_filter.2
        ⟨hRC, hR'.trans (not_lt.1 fun h => hno ⟨R, mem_coalitions.1 hRC, h⟩)⟩
    obtain ⟨S, hS, hSlt⟩ := hD
    obtain ⟨S₀, hS₀, hmax⟩ := Finset.exists_max_image
      ((coalitions G.N).filter (fun S => excess G S y < excess G S x)) (fun S => excess G S x)
      ⟨S, Finset.mem_filter.2 ⟨mem_coalitions.2 hS, hSlt⟩⟩
    obtain ⟨hS₀C, hS₀lt⟩ := Finset.mem_filter.1 hS₀
    have hI : ∀ T, IsCoalition G.N T → excess G T x < excess G T y →
        excess G T y ≤ excess G S₀ x := by
      intro T hT hTlt
      by_contra hcon
      have hsub : ∀ R, IsCoalition G.N R → excess G T y ≤ excess G R x →
          excess G R x ≤ excess G R y := by
        intro R hR hRt
        by_contra h2
        have := hmax R (Finset.mem_filter.2 ⟨mem_coalitions.2 hR, not_le.1 h2⟩)
        linarith [not_le.1 hcon]
      exact lexLt_asymm hlt (lexLt_of_subset hsub ⟨T, hT, le_rfl, hTlt⟩)
    obtain ⟨T, hT, hTx, hTS⟩ := hnuc S₀ (fun i => (x i + y i) / 2)
      ⟨mem_coalitions.1 hS₀C, midpoint_mem_imputations hx hy, by rw [excess_midpoint]; linarith⟩
    rw [excess_midpoint] at hTx hTS
    have := hI T hT (by linarith)
    linarith
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun S y ⟨hS, hy, hSlt⟩ => ?_⟩
    by_contra hno
    refine hmin y hy (lexLt_of_subset (t := excess G S x) (fun R hR hRt => ?_)
      ⟨S, hS, le_rfl, hSlt⟩)
    by_contra h2
    exact hno ⟨R, hR, not_le.1 h2, hRt⟩

/-- Membership form of Lemma 286.2. -/
theorem mem_nucleolus_iff {G : TUGame U} {x : U → ℝ} : x ∈ nucleolus G ↔ IsLexMin G x := by
  rw [lemma_286_2]
  rfl

/-! ### Lemma 287.1 -/

/-- Transferring `ε` from `j` to `i` (the profile `x + ε 1_{i} - ε 1_{j}` of the proof of
Lemma 287.1) lowers the excess of coalitions containing `i` and raises that of coalitions
containing `j` (each by `ε`). -/
theorem excess_shift [DecidableEq U] (G : TUGame U) (x : U → ℝ) (i j : U) (ε : ℝ)
    (S : Finset U) :
    excess G S (fun k => x k + (if k = i then ε else 0) - (if k = j then ε else 0)) =
      excess G S x - (if i ∈ S then ε else 0) + (if j ∈ S then ε else 0) := by
  simp only [excess, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  ring

/-- **Lemma 287.1, proof** (O&R, p. 287), corrected sign facts: for `ε > 0` and
`y = x + ε 1_{i} - ε 1_{j}` (`i ≠ j`), `e(S, y) < e(S, x)` iff `S` contains `i` but not `j`
(the book has this reversed). -/
theorem lemma_287_1_excess_lt_iff [DecidableEq U] (G : TUGame U) (x : U → ℝ) {i j : U}
    {ε : ℝ} (hε : 0 < ε) (S : Finset U) :
    excess G S (fun k => x k + (if k = i then ε else 0) - (if k = j then ε else 0)) <
      excess G S x ↔ i ∈ S ∧ j ∉ S := by
  rw [excess_shift]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp only [hi, hj, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_false, and_true,
      iff_false, iff_true, not_lt] <;> linarith

/-- **Lemma 287.1, proof** (O&R, p. 287), corrected sign facts: for `ε > 0` and
`y = x + ε 1_{i} - ε 1_{j}`, `e(S, y) > e(S, x)` iff `S` contains `j` but not `i`. -/
theorem lemma_287_1_excess_gt_iff [DecidableEq U] (G : TUGame U) (x : U → ℝ) {i j : U}
    {ε : ℝ} (hε : 0 < ε) (S : Finset U) :
    excess G S x <
      excess G S (fun k => x k + (if k = i then ε else 0) - (if k = j then ε else 0)) ↔
      j ∈ S ∧ i ∉ S := by
  rw [excess_shift]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp only [hi, hj, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_false, and_true,
      iff_false, iff_true, not_lt] <;> linarith

/-- **Lemma 287.1, proof** (O&R, p. 287). If `s_ij(x) > s_ji(x)` and
`0 < ε < s_ij(x) - s_ji(x)`, then for `y = x + ε 1_{i} - ε 1_{j}` the vector `E(y)` is
lexicographically less than `E(x)`. -/
theorem lemma_287_1_lexLt [DecidableEq U] {G : TUGame U} {x : U → ℝ} {i j : U} (hi : i ∈ G.N)
    (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) (hε' : ε < maxExcess G i j x - maxExcess G j i x) :
    LexLt G (fun k => x k + (if k = i then ε else 0) - (if k = j then ε else 0)) x := by
  obtain ⟨S, hS, hiS, hjS, hSe⟩ := exists_maxExcess_eq x hi hij
  refine lexLt_of_subset (t := maxExcess G i j x) (fun T hT hTt => ?_) ⟨S, hS, hSe.ge, ?_⟩
  · rw [excess_shift] at hTt ⊢
    by_cases hiT : i ∈ T
    · by_cases hjT : j ∈ T <;> simp only [hiT, hjT, ↓reduceIte] <;> linarith
    · by_cases hjT : j ∈ T
      · have := le_maxExcess (x := x) hT hjT hiT
        simp only [hiT, hjT, ↓reduceIte] at hTt
        linarith
      · simp only [hiT, hjT, ↓reduceIte]
        linarith
  · rw [excess_shift]
    simp only [hiS, hjS, ↓reduceIte]
    linarith

/-- **Lemma 287.1** (O&R, p. 287). The nucleolus is a subset of the kernel. As in the book: if
`x` is not in the kernel, some `i ≠ j` have `s_ij(x) > s_ji(x)` and `xⱼ > v({j})`; moving a small
`ε` from `j` to `i` gives an imputation `y` with `E(y)` lexicographically less than `E(x)`
(`lemma_287_1_lexLt`), so `x` is not in the nucleolus by Lemma 286.2. -/
theorem lemma_287_1 (G : TUGame U) : nucleolus G ⊆ kernel G := by
  classical
  intro x hx
  by_contra hk
  obtain ⟨i, hi, j, hj, hij, hlt, hv⟩ := (not_mem_kernel_iff hx.1).1 hk
  set ε := min (x j - G.v {j}) ((maxExcess G i j x - maxExcess G j i x) / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεj : ε ≤ x j - G.v {j} := min_le_left _ _
  have hε' : ε < maxExcess G i j x - maxExcess G j i x :=
    (min_le_right _ _).trans_lt (by linarith)
  have hy : (fun k => x k + (if k = i then ε else 0) - (if k = j then ε else 0)) ∈
      imputations G := by
    refine ⟨?_, fun k hk => ?_⟩
    · have h := excess_shift G x i j ε G.N
      simp only [hi, hj, ↓reduceIte, excess] at h
      have h1 := hx.1.1
      linarith
    · have h0 := hx.1.2 k hk
      dsimp only
      split_ifs with h1 h2 h3
      · exact absurd (h1.symm.trans h2) hij
      · linarith
      · subst h3
        linarith
      · linarith
  have hmin : IsLexMin G x := mem_nucleolus_iff.1 hx
  exact hmin.2 _ hy (lemma_287_1_lexLt hi hij hε hε')

end OR.StableSetsNucleolus
