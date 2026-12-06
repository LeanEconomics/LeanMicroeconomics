/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectInformation.Extensions
import MWGSimultaneousMoveGames.Examples8B
import ORRationalizability.WeakDominance

/-!
# Iterated elimination of weakly dominated strategies (O&R §6.6, pp. 108-114)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.6 "Iterated Elimination of
Weakly Dominated Strategies": §6.6.1 the relation with subgame perfect equilibrium, §6.6.2
forward induction (Examples 110.1, 111.1, Exercises 114.1, 114.2).

## O&R's procedure

Iterated elimination is O&R's own (§4.3, claim 4.3 (d), with weak domination by MIXED
strategies, Definition 62.1), from project 03 (`ORRationalizability`): `IsIEWDAStep`,
`IsIEWDATerminal`, `SurvivesIEWDAFamily`, `IsWeaklyDominatedIn`. Bridges:
`isWeaklyDominatedIn_of_isWDominatedIn` (MWG's pure domination implies O&R's) and
`survivesIEWDAFamily_of_reflTransGen` turn MWG's pure procedure (Exercise 9.D.1) into O&R
chains. For integer tables (`iwdGame`, states `iwdFam P`), pure domination is decidable
(`IwdRowDom`, `IwdColDom`; bridges `iwd_isWeaklyDominatedIn_row`, `_col`), and the absence of
mixed domination is certified by a best reply to a belief with full support (`IwdRowFree`,
`IwdColFree`; `iwd_not_dom_row`, `iwd_not_dom_col`). `iwd_survives_of_path` gives a surviving
family from an explicit order; `iwd_chain_mem` and `iwd_survives_final` cover EVERY order from a
certified list of states (entries `IwdEntry`, conditions checked by `decide`).

## Results

* `claim_6_6_d`, `claim_6_6_d_pref`: in a finite game without indifference, some surviving
  family contains the unique subgame perfect equilibrium and only profiles with its outcome
  (MWG's Exercise 9.D.1 through `bridge_dominanceBI`).
* `claim_6_6_a_printed_false`: the parenthesis "a weakly dominated action is a best response to
  some belief" fails for strictly dominated actions; `claim_6_6_a` is the corrected statement
  (weakly but not strictly dominated), through Lemma 60.1.
* `claim_6_6_e` (Figure 109.1), `claim_6_6_f`, `claim_6_6_g` (Figure 110.1 and its modification).
* `example_110_1` (BoS with an outside option, `figure_111_1`), `example_111_1` and
  `example_111_1_mixed` (burning money, `figure_112_1`; mixed domination eliminates more than
  pure domination there), `claim_6_6_h`, `claim_6_6_j`, `claim_6_6_k`, `claim_6_6_l`.
* `exercise_114_1_1`, `exercise_114_1_2` (both players may burn; the `8 × 16` reduced strategic
  form `exercise_114_1_table`), `exercise_114_2` (burning money before a coordination game).
For Examples 110.1, 111.1, Exercise 114.2 and claim 6.6 (g) every order of O&R's procedure is
covered; for Exercise 114.1 one order is given here and every order in
`IteratedDominanceOrders` (`exercise_114_1_1_every_order`).
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function
open MWG.NoncooperativeGames MWG.DynamicGames MWG.SimultaneousMoveGames OR.Rationalizability

/-! ### O&R's iterated elimination in any game: bridges from MWG's pure procedure -/

/-- **Bridge** (pure ⇒ mixed). A strategy weakly dominated by a remaining PURE strategy in MWG's
sense (`IsWDominatedIn`, Chapter 9) is weakly dominated in O&R's sense (Definition 62.1 in the
game restricted to the remaining sets, `IsWeaklyDominatedIn` of project 03), by the degenerate
mixed strategy. -/
theorem isWeaklyDominatedIn_of_isWDominatedIn {J : Type*} {S : J → Type*} [DecidableEq J]
    (Nf : NormalForm J S) (T : (i : J) → Set (S i)) (i : J) (s : S i)
    (h : IsWDominatedIn Nf T i s) : IsWeaklyDominatedIn Nf T i s := by
  obtain ⟨s', hs', hle, r, hr, hlt⟩ := h
  refine isWeaklyDominatedIn_of_pure Nf hs' (fun b hb => ?_) ⟨others r i, fun k => hr k k.2, ?_⟩
  · have := hle (combine b s) fun j hj => by
      rw [combine_of_ne b s hj]
      exact hb ⟨j, hj⟩
    simpa only [update_combine] using this
  · simpa only [combine_others] using hlt

/-- A sequence of stages of O&R's procedure (any relation `R` whose steps are stages of the
procedure of O&R §4.3) from the full game to a family at which nothing is weakly dominated is a
chain of O&R's iterated elimination of weakly dominated actions. -/
theorem survivesIEWDAFamily_of_reflTransGen {J : Type*} {S : J → Type*} [DecidableEq J]
    (Nf : NormalForm J S) {R : ((i : J) → Set (S i)) → ((i : J) → Set (S i)) → Prop}
    (hR : ∀ X Y, R X Y → IsIEWDAStep Nf X Y) {X : (i : J) → Set (S i)}
    (hX : Relation.ReflTransGen R (fun _ => Set.univ) X) (hT : IsIEWDATerminal Nf X) :
    SurvivesIEWDAFamily Nf X := by
  have key : ∃ (T : ℕ) (Xs : ℕ → (i : J) → Set (S i)), Xs 0 = (fun _ => Set.univ) ∧
      (∀ t < T, IsIEWDAStep Nf (Xs t) (Xs (t + 1))) ∧ Xs T = X := by
    clear hT
    induction hX with
    | refl => exact ⟨0, fun _ _ => Set.univ, rfl, fun t ht => absurd ht (Nat.not_lt_zero t), rfl⟩
    | @tail Y Z _ hYZ ih =>
      obtain ⟨T, Xs, h0, hs, hXT⟩ := ih
      refine ⟨T + 1, fun t => if t ≤ T then Xs t else Z, by simp [h0], fun t ht => ?_,
        by simp⟩
      rcases Nat.lt_or_ge t T with h | h
      · simp only [show t ≤ T from h.le, show t + 1 ≤ T from h, ↓reduceIte]
        exact hs t h
      · obtain rfl : t = T := by omega
        simp only [le_refl, show ¬t + 1 ≤ t by omega, ↓reduceIte]
        rw [hXT]
        exact hR _ _ hYZ
  obtain ⟨T, Xs, h0, hs, hXT⟩ := key
  exact ⟨T, Xs, ⟨fun j => by rw [h0], hs, hXT ▸ hT⟩, hXT⟩

/-- If, within the remaining sets, every player's payoff does not depend on his own remaining
strategy, nothing remaining is weakly dominated in O&R's sense (no mixed strategy does better
anywhere). -/
theorem isIEWDATerminal_of_payoff_eq {J : Type*} {S : J → Type*} [DecidableEq J]
    (Nf : NormalForm J S) (T : (i : J) → Set (S i))
    (h : ∀ i, ∀ b ∈ othersSet T i, ∀ y ∈ T i, ∀ x ∈ T i,
      Nf.payoff i (combine b y) = Nf.payoff i (combine b x)) :
    IsIEWDATerminal Nf T := by
  rintro i x hx ⟨α, hα, -, b, hb, hlt⟩
  have e : ∀ y, (α y).toReal * Nf.payoff i (combine b y) =
      (α y).toReal * Nf.payoff i (combine b x) := by
    intro y
    by_cases hy : α y = 0
    · simp [hy]
    · rw [h i b hb y (hα ((PMF.mem_support_iff _ _).mpr hy)) x hx]
  have hv : mixedValue Nf i α b = Nf.payoff i (combine b x) := by
    unfold mixedValue
    rw [tsum_congr e, tsum_mul_right,
      ← ENNReal.tsum_toReal_eq (fun y => PMF.apply_ne_top α y), PMF.tsum_coe,
      ENNReal.toReal_one, one_mul]
  rw [hv] at hlt
  exact lt_irrefl _ hlt

/-! ### Claim 6.6 (d): backward induction and iterated weak dominance -/

/-- **Claim** (O&R, §6.6.1, pp. 108-109). Let `Γ` be a finite extensive game with perfect
information in which no player is indifferent between two terminal histories, with payoff
representation `u`. Then `Γ` has a unique subgame perfect equilibrium `s*`, and some family
`(Xⱼ)` of sets of strategies survives O&R's iterated elimination of weakly dominated actions
(§4.3, Definition 62.1: domination by mixed strategies, `SurvivesIEWDAFamily` of project 03) in
its strategic form, contains `s*`, and every profile in it generates the outcome `O(s*)`. The
order is MWG's (Exercise 9.D.1, through `bridge_dominanceBI`): it removes the deviations at
histories from the longest back to `∅` (the book orders by the length `ℓ(Γ(h))` of the
subgame); each of its steps removes strategies weakly dominated by pure strategies, hence a
stage of O&R's procedure (`isWeaklyDominatedIn_of_isWDominatedIn`), and at the end nothing is
weakly dominated even by mixed strategies, since all remaining profiles have the same
outcome. -/
theorem claim_6_6_d {N A : Type*} [DecidableEq N] [Finite A] (G : ExtensiveGame N A)
    (hfin : G.form.H.Finite) (u : N → G.form.Terminal → ℝ) (hu : G.IsPayoffRep u)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') :
    ∃ s, G.IsSubgamePerfect s ∧ (∀ t, G.IsSubgamePerfect t → t = s) ∧
      ∃ X : (i : N) → Set (G.form.Strategy i),
        SurvivesIEWDAFamily (G.form.outcomeNormalForm u) X ∧ (∀ i, s i ∈ X i) ∧
        ∀ t : Profile G.form.Strategy, (∀ i, t i ∈ X i) →
          G.form.outcome t = G.form.outcome s := by
  obtain ⟨s, hs, X, hX, hsX, hall⟩ := G.bridge_dominanceBI hfin u hu hni
  refine ⟨s, hs, fun t ht => G.bridge_isSubgamePerfect_unique hfin hni ht hs, X, ?_, hsX,
    hall⟩
  refine survivesIEWDAFamily_of_reflTransGen _ (fun Y Z hYZ => ⟨hYZ.1, fun j x hx hx' =>
    isWeaklyDominatedIn_of_isWDominatedIn _ _ _ _ (hYZ.2 j x hx hx')⟩) hX
    (isIEWDATerminal_of_payoff_eq _ _ fun i b hb y hy x hx => ?_)
  have hmem : ∀ z ∈ X i, ∀ j, combine b z j ∈ X j := fun z hz j => by
    by_cases hj : j = i
    · subst hj
      rw [combine_self]
      exact hz
    · rw [combine_of_ne b z hj]
      exact hb ⟨j, hj⟩
  change u i (G.form.outcome (combine b y)) = u i (G.form.outcome (combine b x))
  rw [hall _ (hmem y hy), hall _ (hmem x hx)]

/-- **Claim** (O&R, §6.6.1, pp. 108-109), with the preferences as primitive: some payoff
representation exists (the game is finite) and the conclusion of `claim_6_6_d` holds for it. -/
theorem claim_6_6_d_pref {N A : Type*} [DecidableEq N] [Finite A] (G : ExtensiveGame N A)
    (hfin : G.form.H.Finite) (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') :
    ∃ u, G.IsPayoffRep u ∧ ∃ s, G.IsSubgamePerfect s ∧ (∀ t, G.IsSubgamePerfect t → t = s) ∧
      ∃ X : (i : N) → Set (G.form.Strategy i),
        SurvivesIEWDAFamily (G.form.outcomeNormalForm u) X ∧ (∀ i, s i ∈ X i) ∧
        ∀ t : Profile G.form.Strategy, (∀ i, t i ∈ X i) →
          G.form.outcome t = G.form.outcome s := by
  have : Finite G.form.Terminal := G.form.finite_terminal (G.form.isFinite_iff.mpr hfin)
  obtain ⟨u, hu⟩ := G.exists_isPayoffRep
  exact ⟨u, hu, claim_6_6_d G hfin u hu hni⟩

/-! ### Finite tables: O&R's procedure, decidable certificates -/

/-- An integer payoff table read as a real one. -/
def iwdTable {m n : ℕ} (U : Fin m → Fin n → ℤ) : Fin m → Fin n → ℝ := fun a b => (U a b : ℝ)

/-- The two-player strategic game of a pair of integer tables. -/
abbrev iwdGame {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) : NormalForm (Fin 2) (S2 m n) :=
  bimatrix (iwdTable U₁) (iwdTable U₂)

/-- The family `(X₁, X₂)` of a finite state `P` (remaining rows `P.1`, columns `P.2`). -/
def iwdFam {m n : ℕ} (P : Finset (Fin m) × Finset (Fin n)) : (j : Fin 2) → Set (S2 m n j) :=
  sets2 (P.1 : Set (Fin m)) (P.2 : Set (Fin n))

/-- Row `a` is weakly dominated by a remaining row, within the remaining rows `A` and columns
`B` (pure domination, decidable). -/
abbrev IwdRowDom {m n : ℕ} (U : Fin m → Fin n → ℤ) (A : Finset (Fin m)) (B : Finset (Fin n))
    (a : Fin m) : Prop :=
  ∃ a' ∈ A, (∀ b ∈ B, U a b ≤ U a' b) ∧ ∃ b ∈ B, U a b < U a' b

/-- Column `b` is weakly dominated by a remaining column, within `A × B`. -/
abbrev IwdColDom {m n : ℕ} (U : Fin m → Fin n → ℤ) (A : Finset (Fin m)) (B : Finset (Fin n))
    (b : Fin n) : Prop :=
  ∃ b' ∈ B, (∀ a ∈ A, U a b ≤ U a b') ∧ ∃ a ∈ A, U a b < U a b'

/-- The rows weakly dominated by remaining rows in the remaining game `A × B`. -/
abbrev iwdDomRows {m n : ℕ} (U : Fin m → Fin n → ℤ) (P : Finset (Fin m) × Finset (Fin n)) :
    Finset (Fin m) :=
  P.1.filter (IwdRowDom U P.1 P.2)

/-- The columns weakly dominated by remaining columns in the remaining game `A × B`. -/
abbrev iwdDomCols {m n : ℕ} (U : Fin m → Fin n → ℤ) (P : Finset (Fin m) × Finset (Fin n)) :
    Finset (Fin n) :=
  P.2.filter (IwdColDom U P.1 P.2)

/-- Player 1's payoff in the game of a pair of integer tables. -/
theorem iwd_payoff_zero {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (b : OthersProfile (S2 m n) 0)
    (x : Fin m) : (iwdGame U₁ U₂).payoff 0 (combine b x) = (U₁ x (b ⟨1, by decide⟩) : ℝ) :=
  bimatrix_payoff_combine_zero _ _ b x

/-- Player 2's payoff in the game of a pair of integer tables. -/
theorem iwd_payoff_one {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (b : OthersProfile (S2 m n) 1)
    (y : Fin n) : (iwdGame U₁ U₂).payoff 1 (combine b y) = (U₂ (b ⟨0, by decide⟩) y : ℝ) :=
  bimatrix_payoff_combine_one _ _ b y

/-- Player 1's expected payoff from a mixed strategy. -/
theorem iwd_mixedValue_zero {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (α : PMF (S2 m n 0))
    (b : OthersProfile (S2 m n) 0) :
    mixedValue (iwdGame U₁ U₂) 0 α b =
      ∑ y : Fin m, (α y).toReal * (U₁ y (b ⟨1, by decide⟩) : ℝ) :=
  bimatrix_mixedValue_zero _ _ α b

/-- Player 2's expected payoff from a mixed strategy. -/
theorem iwd_mixedValue_one {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (α : PMF (S2 m n 1))
    (b : OthersProfile (S2 m n) 1) :
    mixedValue (iwdGame U₁ U₂) 1 α b =
      ∑ z : Fin n, (α z).toReal * (U₂ (b ⟨0, by decide⟩) z : ℝ) := by
  rw [mixedValue_eq_sum]
  exact Finset.sum_congr rfl fun z _ => congrArg _ (iwd_payoff_one U₁ U₂ b z)

/-- Membership in the family of a finite state (rows). -/
theorem mem_iwdFam_zero {m n : ℕ} (P : Finset (Fin m) × Finset (Fin n)) (x : Fin m) :
    x ∈ iwdFam P 0 ↔ x ∈ P.1 :=
  Iff.rfl

/-- Membership in the family of a finite state (columns). -/
theorem mem_iwdFam_one {m n : ℕ} (P : Finset (Fin m) × Finset (Fin n)) (y : Fin n) :
    y ∈ iwdFam P 1 ↔ y ∈ P.2 :=
  Iff.rfl

/-! ### Claim 6.6 (a): the parenthesis on p. 108 -/

/-- **Claim** (O&R, §6.6.1, p. 108), as printed: "a weakly dominated action is a best response
to some belief". FALSE: in the two-player table in which player 1's row `T` gives `1` and row
`B` gives `0` against both columns, `B` is weakly dominated (Definition 62.1) but, being
strictly dominated, is a never-best response (Lemma 60.1 of project 03). -/
theorem claim_6_6_a_printed_false :
    ∃ (N : NormalForm (Fin 2) (S2 2 2)) (x : Fin 2),
      IsWeaklyDominated N 0 x ∧ ¬∃ μ : Belief (S2 2 2) 0, IsBRToBelief N 0 μ x := by
  refine ⟨iwdGame (fun a _ => if a = 0 then 1 else 0) 0, 1, ?_, ?_⟩
  · refine claim_4_3_a (y := (0 : Fin 2)) ⟨fun b => ?_, others (pp (0 : Fin 2) (0 : Fin 2)) 0, ?_⟩
    · rw [iwd_payoff_zero, iwd_payoff_zero]
      norm_num
    · rw [iwd_payoff_zero, iwd_payoff_zero]
      norm_num
  · intro h
    refine (lemma_60_1_exists_belief _ _ _).mp h (isStrictlyDominated_of_lt (0 : Fin 2) fun b => ?_)
    rw [iwd_payoff_zero, iwd_payoff_zero]
    norm_num

/-- **Claim** (O&R, §6.6.1, p. 108), corrected through Lemma 60.1 (project 03's
`claim_4_3_b`): in a finite strategic game an action that is weakly dominated but NOT strictly
dominated is a best response to some belief. -/
theorem claim_6_6_a {ι : Type*} {A : ι → Type*} [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {i : ι} {x : A i} (hw : IsWeaklyDominated N i x)
    (hs : ¬IsStrictlyDominated N i x) : ∃ μ : Belief A i, IsBRToBelief N i μ x :=
  claim_4_3_b hw hs

/-- **Bridge** (pure ⇒ mixed, tables): a row weakly dominated by a remaining row is weakly
dominated in O&R's sense in the remaining game. -/
theorem iwd_isWeaklyDominatedIn_row {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n)) (x : Fin m) (h : IwdRowDom U₁ P.1 P.2 x) :
    IsWeaklyDominatedIn (iwdGame U₁ U₂) (iwdFam P) 0 x := by
  obtain ⟨a', ha', hle, c, hc, hlt⟩ := h
  exact isWeaklyDominatedIn_bimatrix_zero _ _ _ x a' ((mem_iwdFam_zero P a').mpr ha')
    (fun c hc => by simp only [iwdTable]; exact_mod_cast hle c hc) x c
    ((mem_iwdFam_one P c).mpr hc)
    (by simp only [iwdTable]; exact_mod_cast hlt)

/-- **Bridge** (pure ⇒ mixed, tables): a column weakly dominated by a remaining column is weakly
dominated in O&R's sense in the remaining game. -/
theorem iwd_isWeaklyDominatedIn_col {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n)) (y : Fin n) (h : IwdColDom U₂ P.1 P.2 y) :
    IsWeaklyDominatedIn (iwdGame U₁ U₂) (iwdFam P) 1 y := by
  obtain ⟨b', hb', hle, r, hr, hlt⟩ := h
  exact isWeaklyDominatedIn_bimatrix_one _ _ _ y b' ((mem_iwdFam_one P b').mpr hb')
    (fun r hr => by simp only [iwdTable]; exact_mod_cast hle r hr) r y
    ((mem_iwdFam_zero P r).mpr hr)
    (by simp only [iwdTable]; exact_mod_cast hlt)

/-- Row `x` is a best reply, among the remaining rows, to the belief over the remaining
columns with positive integer weights `w` (a certificate that it is not weakly dominated). -/
abbrev IwdRowFree {m n : ℕ} (U : Fin m → Fin n → ℤ) (P : Finset (Fin m) × Finset (Fin n))
    (x : Fin m) (w : Fin n → ℕ) : Prop :=
  (∀ c ∈ P.2, 0 < w c) ∧
    ∀ y ∈ P.1, ∑ c ∈ P.2, (w c : ℤ) * U y c ≤ ∑ c ∈ P.2, (w c : ℤ) * U x c

/-- Column `y` is a best reply, among the remaining columns, to the belief over the remaining
rows with positive integer weights `w`. -/
abbrev IwdColFree {m n : ℕ} (U : Fin m → Fin n → ℤ) (P : Finset (Fin m) × Finset (Fin n))
    (y : Fin n) (w : Fin m → ℕ) : Prop :=
  (∀ r ∈ P.1, 0 < w r) ∧
    ∀ z ∈ P.2, ∑ r ∈ P.1, (w r : ℤ) * U r z ≤ ∑ r ∈ P.1, (w r : ℤ) * U r y

/-- A row that is a best reply to a belief with full support on the remaining columns is not
weakly dominated (Definition 62.1) by any mixed strategy over the remaining rows. -/
theorem iwd_not_dom_row {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n)) (x : Fin m) (w : Fin n → ℕ)
    (h : IwdRowFree U₁ P x w) : ¬IsWeaklyDominatedIn (iwdGame U₁ U₂) (iwdFam P) 0 x := by
  rintro ⟨α, hα, hle, b, hb, hlt⟩
  obtain ⟨hw, hbest⟩ := h
  have hcol : ∀ c ∈ P.2, (U₁ x c : ℝ) ≤ ∑ y : Fin m, (α y).toReal * (U₁ y c : ℝ) := by
    intro c hc
    have := hle (others (pp x c) 0)
      (others_pp_mem_zero (iwdFam P) x c ((mem_iwdFam_one P c).mpr hc))
    rw [iwd_payoff_zero, iwd_mixedValue_zero] at this
    exact this
  have hc0 : b ⟨1, by decide⟩ ∈ P.2 := (mem_iwdFam_one P _).mp (hb ⟨1, by decide⟩)
  have hstrict : (U₁ x (b ⟨1, by decide⟩) : ℝ) <
      ∑ y : Fin m, (α y).toReal * (U₁ y (b ⟨1, by decide⟩) : ℝ) := by
    rw [iwd_payoff_zero, iwd_mixedValue_zero] at hlt
    exact hlt
  have hsum : ∑ c ∈ P.2, (w c : ℝ) * U₁ x c <
      ∑ c ∈ P.2, (w c : ℝ) * ∑ y : Fin m, (α y).toReal * (U₁ y c : ℝ) :=
    Finset.sum_lt_sum (fun c hc => mul_le_mul_of_nonneg_left (hcol c hc) (Nat.cast_nonneg _))
      ⟨_, hc0, mul_lt_mul_of_pos_left hstrict (Nat.cast_pos.mpr (hw _ hc0))⟩
  have hswap : ∑ c ∈ P.2, (w c : ℝ) * ∑ y : Fin m, (α y).toReal * (U₁ y c : ℝ) =
      ∑ y : Fin m, (α y).toReal * ∑ c ∈ P.2, (w c : ℝ) * U₁ y c := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => by ring
  have hle2 : ∑ y : Fin m, (α y).toReal * ∑ c ∈ P.2, (w c : ℝ) * U₁ y c ≤
      ∑ y : Fin m, (α y).toReal * ∑ c ∈ P.2, (w c : ℝ) * U₁ x c := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : α y = 0
    · simp [hy]
    · have hyP : y ∈ P.1 := (mem_iwdFam_zero P y).mp (hα ((PMF.mem_support_iff _ _).mpr hy))
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact_mod_cast hbest y hyP
  have hone : ∑ y : Fin m, (α y).toReal = 1 := sum_toReal_pmf α
  rw [← Finset.sum_mul, hone, one_mul] at hle2
  linarith

/-- A column that is a best reply to a belief with full support on the remaining rows is not
weakly dominated by any mixed strategy over the remaining columns. -/
theorem iwd_not_dom_col {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n)) (y : Fin n) (w : Fin m → ℕ)
    (h : IwdColFree U₂ P y w) : ¬IsWeaklyDominatedIn (iwdGame U₁ U₂) (iwdFam P) 1 y := by
  rintro ⟨α, hα, hle, b, hb, hlt⟩
  obtain ⟨hw, hbest⟩ := h
  have hrow : ∀ r ∈ P.1, (U₂ r y : ℝ) ≤ ∑ z : Fin n, (α z).toReal * (U₂ r z : ℝ) := by
    intro r hr
    have := hle (others (pp r y) 1)
      (others_pp_mem_one (iwdFam P) r y ((mem_iwdFam_zero P r).mpr hr))
    rw [iwd_payoff_one, iwd_mixedValue_one] at this
    exact this
  have hr0 : b ⟨0, by decide⟩ ∈ P.1 := (mem_iwdFam_zero P _).mp (hb ⟨0, by decide⟩)
  have hstrict : (U₂ (b ⟨0, by decide⟩) y : ℝ) <
      ∑ z : Fin n, (α z).toReal * (U₂ (b ⟨0, by decide⟩) z : ℝ) := by
    rw [iwd_payoff_one, iwd_mixedValue_one] at hlt
    exact hlt
  have hsum : ∑ r ∈ P.1, (w r : ℝ) * U₂ r y <
      ∑ r ∈ P.1, (w r : ℝ) * ∑ z : Fin n, (α z).toReal * (U₂ r z : ℝ) :=
    Finset.sum_lt_sum (fun r hr => mul_le_mul_of_nonneg_left (hrow r hr) (Nat.cast_nonneg _))
      ⟨_, hr0, mul_lt_mul_of_pos_left hstrict (Nat.cast_pos.mpr (hw _ hr0))⟩
  have hswap : ∑ r ∈ P.1, (w r : ℝ) * ∑ z : Fin n, (α z).toReal * (U₂ r z : ℝ) =
      ∑ z : Fin n, (α z).toReal * ∑ r ∈ P.1, (w r : ℝ) * U₂ r z := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun r _ => by ring
  have hle2 : ∑ z : Fin n, (α z).toReal * ∑ r ∈ P.1, (w r : ℝ) * U₂ r z ≤
      ∑ z : Fin n, (α z).toReal * ∑ r ∈ P.1, (w r : ℝ) * U₂ r y := by
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : α z = 0
    · simp [hz]
    · have hzP : z ∈ P.2 := (mem_iwdFam_one P z).mp (hα ((PMF.mem_support_iff _ _).mpr hz))
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact_mod_cast hbest z hzP
  have hone : ∑ z : Fin n, (α z).toReal = 1 := sum_toReal_pmf α
  rw [← Finset.sum_mul, hone, one_mul] at hle2
  linarith

/-- A step between finite states, checked by `decide`: `R ⊆ Q`, and every removed row (column) is
weakly dominated by a remaining row (column) in `Q`. -/
abbrev IwdStepOK {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (Q R : Finset (Fin m) × Finset (Fin n)) :
    Prop :=
  R.1 ⊆ Q.1 ∧ R.2 ⊆ Q.2 ∧ Q.1 \ R.1 ⊆ iwdDomRows U₁ Q ∧ Q.2 \ R.2 ⊆ iwdDomCols U₂ Q

/-- A checked step is a stage of O&R's procedure (claim 4.3 (d) of project 03). -/
theorem iwd_isIEWDAStep {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (Q R : Finset (Fin m) × Finset (Fin n)) (h : IwdStepOK U₁ U₂ Q R) :
    IsIEWDAStep (iwdGame U₁ U₂) (iwdFam Q) (iwdFam R) := by
  obtain ⟨h₁, h₂, hd₁, hd₂⟩ := h
  refine ⟨Fin.forall_fin_two.mpr ⟨Finset.coe_subset.mpr h₁, Finset.coe_subset.mpr h₂⟩,
    Fin.forall_fin_two.mpr ⟨fun x hx hx' => ?_, fun y hy hy' => ?_⟩⟩
  · have hm := hd₁ (Finset.mem_sdiff.mpr ⟨(mem_iwdFam_zero Q x).mp hx,
      fun h => hx' ((mem_iwdFam_zero R x).mpr h)⟩)
    exact iwd_isWeaklyDominatedIn_row U₁ U₂ Q x (Finset.mem_filter.mp hm).2
  · have hm := hd₂ (Finset.mem_sdiff.mpr ⟨(mem_iwdFam_one Q y).mp hy,
      fun h => hy' ((mem_iwdFam_one R y).mpr h)⟩)
    exact iwd_isWeaklyDominatedIn_col U₁ U₂ Q y (Finset.mem_filter.mp hm).2

/-- Certificates for every remaining row and column give O&R's terminal condition. -/
theorem iwd_isIEWDATerminal {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n)) (W₁ : Fin m → Fin n → ℕ) (W₂ : Fin n → Fin m → ℕ)
    (h₁ : ∀ x ∈ P.1, IwdRowFree U₁ P x (W₁ x)) (h₂ : ∀ y ∈ P.2, IwdColFree U₂ P y (W₂ y)) :
    IsIEWDATerminal (iwdGame U₁ U₂) (iwdFam P) :=
  Fin.forall_fin_two.mpr
    ⟨fun x hx => iwd_not_dom_row U₁ U₂ P x _ (h₁ x ((mem_iwdFam_zero P x).mp hx)),
      fun y hy => iwd_not_dom_col U₁ U₂ P y _ (h₂ y ((mem_iwdFam_one P y).mp hy))⟩

/-- A state with a row or column weakly dominated by a remaining one is not terminal. -/
theorem iwd_not_terminal {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n))
    (h : (iwdDomRows U₁ P).Nonempty ∨ (iwdDomCols U₂ P).Nonempty) :
    ¬IsIEWDATerminal (iwdGame U₁ U₂) (iwdFam P) := by
  intro hT
  rcases h with ⟨x, hx⟩ | ⟨y, hy⟩
  · obtain ⟨hxP, hd⟩ := Finset.mem_filter.mp hx
    exact hT 0 x ((mem_iwdFam_zero P x).mpr hxP) (iwd_isWeaklyDominatedIn_row U₁ U₂ P x hd)
  · obtain ⟨hyP, hd⟩ := Finset.mem_filter.mp hy
    exact hT 1 y ((mem_iwdFam_one P y).mpr hyP) (iwd_isWeaklyDominatedIn_col U₁ U₂ P y hd)

/-- **Existence of a surviving family** from an explicit path of checked steps
`path[0] = (Aᵢ), path[1], …, P` with certificates at the end `P`. -/
theorem iwd_survives_of_path {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (path : List (Finset (Fin m) × Finset (Fin n))) (P : Finset (Fin m) × Finset (Fin n))
    (h0 : path.getD 0 P = (Finset.univ, Finset.univ))
    (hs : ∀ t < path.length, IwdStepOK U₁ U₂ (path.getD t P) (path.getD (t + 1) P))
    (W₁ : Fin m → Fin n → ℕ) (W₂ : Fin n → Fin m → ℕ)
    (h₁ : ∀ x ∈ P.1, IwdRowFree U₁ P x (W₁ x)) (h₂ : ∀ y ∈ P.2, IwdColFree U₂ P y (W₂ y)) :
    SurvivesIEWDAFamily (iwdGame U₁ U₂) (iwdFam P) := by
  have hend : path.getD path.length P = P := List.getD_eq_default _ _ le_rfl
  refine ⟨path.length, fun t => iwdFam (path.getD t P), ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    fun t ht => iwd_isIEWDAStep U₁ U₂ _ _ (hs t ht), ?_⟩, ?_⟩
  · simp only [h0]
    exact Finset.coe_univ
  · simp only [h0]
    exact Finset.coe_univ
  · simp only [hend]
    exact iwd_isIEWDATerminal U₁ U₂ P W₁ W₂ h₁ h₂
  · simp only [hend]

/-- An entry of a certified list of states: a state `P`, sets `D₁`, `D₂` containing every row
and column that may be weakly dominated in `P`, and best-reply weights (certificates) for the
other rows and columns. -/
abbrev IwdEntry (m n : ℕ) : Type :=
  (Finset (Fin m) × Finset (Fin n)) × (Finset (Fin m) × Finset (Fin n)) ×
    (Fin m → Fin n → ℕ) × (Fin n → Fin m → ℕ)

/-- **All orders of elimination at once.** Let `L` be a list of states containing the full game
in which every row (column) outside `D₁` (`D₂`) has a best-reply certificate, and removing any
subsets of `D₁` and `D₂` leads to a state of the list (all checked by `decide`). Then every
family of every chain of O&R's iterated elimination of weakly dominated actions (domination by
mixed strategies, any order, any number of actions at each stage) is a state of the list. -/
theorem iwd_chain_mem {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (L : List (IwdEntry m n))
    (hL₁ : ∀ e ∈ L, ∀ x ∈ e.1.1, x ∉ e.2.1.1 → IwdRowFree U₁ e.1 x (e.2.2.1 x))
    (hL₂ : ∀ e ∈ L, ∀ y ∈ e.1.2, y ∉ e.2.1.2 → IwdColFree U₂ e.1 y (e.2.2.2 y))
    (hL₃ : ∀ e ∈ L, ∀ D₁ ∈ e.2.1.1.powerset, ∀ D₂ ∈ e.2.1.2.powerset,
      ∃ e' ∈ L, e'.1 = (e.1.1 \ D₁, e.1.2 \ D₂))
    (h₀ : ∃ e ∈ L, e.1 = (Finset.univ, Finset.univ)) {T : ℕ}
    {Xs : ℕ → (j : Fin 2) → Set (S2 m n j)} (hc : IsIEWDAChain (iwdGame U₁ U₂) T Xs) :
    ∀ t ≤ T, ∃ e ∈ L, Xs t = iwdFam e.1 := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨e, he, he1⟩ := h₀
    refine ⟨e, he, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · rw [hc.start 0, he1]
      exact Finset.coe_univ.symm
    · rw [hc.start 1, he1]
      exact Finset.coe_univ.symm
  | succ t ih =>
    intro ht
    obtain ⟨e, he, hXt⟩ := ih (by omega)
    have hst := hc.step t (by omega)
    rw [hXt] at hst
    obtain ⟨hsub, hdom⟩ := hst
    have := Classical.decPred (fun x : Fin m => x ∈ Xs (t + 1) 0)
    have := Classical.decPred (fun y : Fin n => y ∈ Xs (t + 1) 1)
    set D₁ := e.1.1.filter (fun x : Fin m => x ∉ Xs (t + 1) 0) with hD₁def
    set D₂ := e.1.2.filter (fun y : Fin n => y ∉ Xs (t + 1) 1) with hD₂def
    have hD₁ : D₁ ∈ e.2.1.1.powerset :=
      Finset.mem_powerset.mpr fun x hx => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        by_contra hn
        exact iwd_not_dom_row U₁ U₂ e.1 x _ (hL₁ e he x hx1 hn)
          (hdom 0 x ((mem_iwdFam_zero e.1 x).mpr hx1) hx2)
    have hD₂ : D₂ ∈ e.2.1.2.powerset :=
      Finset.mem_powerset.mpr fun y hy => by
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        by_contra hn
        exact iwd_not_dom_col U₁ U₂ e.1 y _ (hL₂ e he y hy1 hn)
          (hdom 1 y ((mem_iwdFam_one e.1 y).mpr hy1) hy2)
    obtain ⟨e', he', he'1⟩ := hL₃ e he _ hD₁ _ hD₂
    refine ⟨e', he', funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · rw [he'1]
      ext x
      refine ⟨fun hx => (mem_iwdFam_zero (e.1.1 \ D₁, e.1.2 \ D₂) x).mpr
        (Finset.mem_sdiff.mpr ⟨(mem_iwdFam_zero e.1 x).mp (hsub 0 hx),
          fun hD => (Finset.mem_filter.mp hD).2 hx⟩), fun hx => ?_⟩
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ((mem_iwdFam_zero (e.1.1 \ D₁, e.1.2 \ D₂) x).mp hx)
      by_contra hn
      exact h2 (Finset.mem_filter.mpr ⟨h1, hn⟩)
    · rw [he'1]
      ext y
      refine ⟨fun hy => (mem_iwdFam_one (e.1.1 \ D₁, e.1.2 \ D₂) y).mpr
        (Finset.mem_sdiff.mpr ⟨(mem_iwdFam_one e.1 y).mp (hsub 1 hy),
          fun hD => (Finset.mem_filter.mp hD).2 hy⟩), fun hy => ?_⟩
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ((mem_iwdFam_one (e.1.1 \ D₁, e.1.2 \ D₂) y).mp hy)
      by_contra hn
      exact h2 (Finset.mem_filter.mpr ⟨h1, hn⟩)

/-- **The surviving families, for every order.** With a list of states as in `iwd_chain_mem`,
in which every state outside the list `F` has a row or column weakly dominated by a remaining
one, every family that survives O&R's iterated elimination of weakly dominated actions (any
order) is a state of `F`. -/
theorem iwd_survives_final {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (L : List (IwdEntry m n))
    (hL₁ : ∀ e ∈ L, ∀ x ∈ e.1.1, x ∉ e.2.1.1 → IwdRowFree U₁ e.1 x (e.2.2.1 x))
    (hL₂ : ∀ e ∈ L, ∀ y ∈ e.1.2, y ∉ e.2.1.2 → IwdColFree U₂ e.1 y (e.2.2.2 y))
    (hL₃ : ∀ e ∈ L, ∀ D₁ ∈ e.2.1.1.powerset, ∀ D₂ ∈ e.2.1.2.powerset,
      ∃ e' ∈ L, e'.1 = (e.1.1 \ D₁, e.1.2 \ D₂))
    (h₀ : ∃ e ∈ L, e.1 = (Finset.univ, Finset.univ))
    (F : List (Finset (Fin m) × Finset (Fin n)))
    (hF : ∀ e ∈ L, e.1 ∈ F ∨ (iwdDomRows U₁ e.1).Nonempty ∨ (iwdDomCols U₂ e.1).Nonempty)
    {X : (j : Fin 2) → Set (S2 m n j)} (hX : SurvivesIEWDAFamily (iwdGame U₁ U₂) X) :
    ∃ P ∈ F, X = iwdFam P := by
  obtain ⟨T, Xs, hc, rfl⟩ := hX
  obtain ⟨e, he, hXe⟩ := iwd_chain_mem U₁ U₂ L hL₁ hL₂ hL₃ h₀ hc T le_rfl
  have hT := hc.terminal
  rw [hXe] at hT ⊢
  rcases hF e he with h | h | h
  · exact ⟨e.1, h, rfl⟩
  · exact absurd hT (iwd_not_terminal U₁ U₂ e.1 (Or.inl h))
  · exact absurd hT (iwd_not_terminal U₁ U₂ e.1 (Or.inr h))

/-! ### Rows and columns of the `4 × 2` tables of Figures 109.1 and 110.1 -/

/-- The row of a strategy of player 1 that chooses `A` (if `x`) and the action `E`/`C` (if `y`):
`0 = AE/AC`, `1 = AF/AD`, `2 = BE/BC`, `3 = BF/BD`. -/
def iwdRow (x y : Bool) : Fin 4 := if x then (if y then 0 else 1) else (if y then 2 else 3)

/-- The column of player 2's strategy: `0` for `C`/`L` (if `c`), `1` for `D`/`R`. -/
def iwdCol (c : Bool) : Fin 2 := if c then 0 else 1

/-! ### Figure 109.1 (claim 6.6 (e)) -/

/-- The payoffs of Figure 109.1 (the tree of Figure 93.1) by outcome label: `(A, C, E) ↦ (2, 0)`,
`(A, C, F) ↦ (0, 2)`, `(A, D) ↦ (1, 1)`, `B ↦ (3, 3)`. -/
def fig109_1Pay (i : Fin 2) (l : Fin 4) : ℝ :=
  (![![2, 0], ![0, 2], ![1, 1], ![3, 3]] : Fin 4 → Fin 2 → ℝ) l i

/-- The game of Figure 109.1. -/
abbrev fig109_1Game : ExtensiveGame (Fin 2) (Fin 6) :=
  fig93_1Game (fun i a b => fig109_1Pay i b ≤ fig109_1Pay i a)
    fun i => isPreference_of_represents (u := fig109_1Pay i) fun _ _ => Iff.rfl

theorem fig93_1_H_finite : fig93_1Form.H.Finite :=
  fig93_1Form.isFinite_iff.mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

/-- The terminal histories of Figure 93.1 are `B`, `(A, D)`, `(A, C, E)` and `(A, C, F)`. -/
theorem fig93_1_terminal_cases (z : fig93_1Form.Terminal) :
    z.1 = Sum.inl [1] ∨ z.1 = Sum.inl [0, 3] ∨ z.1 = Sum.inl [0, 2, 4] ∨
      z.1 = Sum.inl [0, 2, 5] := by
  obtain ⟨z, hz⟩ := z
  cases z with
  | inl k =>
    have key : ∀ k ∈ fig93_1Histories, (∀ a : Fin 6, ¬∃ y ∈ fig93_1Histories, k ++ [a] = y) →
        k = [1] ∨ k = [0, 3] ∨ k = [0, 2, 4] ∨ k = [0, 2, 5] := by decide
    rcases key k (ExtensiveGameForm.mem_ofList.mp hz.1) hz.2 with h | h | h | h <;> simp [h]
  | inr x =>
    exact absurd hz (fig93_1Form.not_isInfiniteHistory_of_hasFiniteHorizon
      (fig93_1Form.hasFiniteHorizon_of_isFinite
        (fig93_1Form.isFinite_iff.mpr fig93_1_H_finite)) x)

/-- No player of Figure 109.1 is indifferent between two distinct terminal histories. -/
theorem fig109_1_no_indifference (i : Fin 2) (z z' : fig93_1Form.Terminal)
    (h1 : fig109_1Game.pref i z z') (h2 : fig109_1Game.pref i z' z) : z = z' := by
  have he : fig109_1Pay i (fig93_1Label z.1) = fig109_1Pay i (fig93_1Label z'.1) :=
    le_antisymm h2 h1
  apply Subtype.ext
  rcases fig93_1_terminal_cases z with hz | hz | hz | hz <;>
    rcases fig93_1_terminal_cases z' with hz' | hz' | hz' | hz' <;>
    rw [hz, hz'] at he ⊢ <;> fin_cases i <;> norm_num [fig109_1Pay, fig93_1Label] at he

theorem fig93_1_t_B : fig93_1Form.IsFiniteTerminal [1] :=
  fig93_1Path_isFiniteTerminal false true false

theorem fig93_1_t_AD : fig93_1Form.IsFiniteTerminal [0, 3] :=
  fig93_1Path_isFiniteTerminal true true false

theorem fig93_1_t_ACE : fig93_1Form.IsFiniteTerminal [0, 2, 4] :=
  fig93_1Path_isFiniteTerminal true true true

theorem fig93_1_t_ACF : fig93_1Form.IsFiniteTerminal [0, 2, 5] :=
  fig93_1Path_isFiniteTerminal true false true

/-- In Figure 109.1, `(BE, D)` is a subgame perfect equilibrium (one deviation property). -/
theorem fig109_1_isSubgamePerfect_BE_D :
    fig109_1Game.IsSubgamePerfect (prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false)) := by
  set s := prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false)
  have eE : fig93_1Form.outcomeFrom s [0, 2] fig93_1_nt_AC.1 =
      ⟨Sum.inl [0, 2, 4], fig93_1_t_ACE⟩ := by
    rw [fig93_1Form.outcomeFrom_eq_append_act s fig93_1_nt_AC]
    exact fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_ACE
  have eA : fig93_1Form.outcomeFrom s [0] fig93_1_nt_A.1 = ⟨Sum.inl [0, 3], fig93_1_t_AD⟩ := by
    rw [fig93_1Form.outcomeFrom_eq_append_act s fig93_1_nt_A]
    exact fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_AD
  have eN : fig93_1Form.outcomeFrom s [] fig93_1_nt_nil.1 = ⟨Sum.inl [1], fig93_1_t_B⟩ := by
    rw [fig93_1Form.outcomeFrom_eq_append_act s fig93_1_nt_nil]
    exact fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_B
  refine (fig109_1Game.bridge_isSubgamePerfect_iff_oneDeviation fig93_1_H_finite s).mpr ?_
  intro h hh a ha
  rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
  · have key : ∀ a, (∃ y ∈ fig93_1Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
    rcases key a ha with rfl | rfl
    · change fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [0] fig93_1_nt_A.1).1) ≤
        fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [] fig93_1_nt_nil.1).1)
      rw [eA, eN]
      norm_num [fig109_1Pay, fig93_1Label]
    · change fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [1] fig93_1_t_B.1).1) ≤
        fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [] fig93_1_nt_nil.1).1)
      rw [eN, fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_B]
  · have key : ∀ a, (∃ y ∈ fig93_1Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
    rcases key a ha with rfl | rfl
    · change fig109_1Pay 1 (fig93_1Label (fig93_1Form.outcomeFrom s [0, 2] fig93_1_nt_AC.1).1) ≤
        fig109_1Pay 1 (fig93_1Label (fig93_1Form.outcomeFrom s [0] fig93_1_nt_A.1).1)
      rw [eA, eE]
      norm_num [fig109_1Pay, fig93_1Label]
    · change fig109_1Pay 1 (fig93_1Label (fig93_1Form.outcomeFrom s [0, 3] fig93_1_t_AD.1).1) ≤
        fig109_1Pay 1 (fig93_1Label (fig93_1Form.outcomeFrom s [0] fig93_1_nt_A.1).1)
      rw [eA, fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_AD]
  · have key : ∀ a, (∃ y ∈ fig93_1Histories, [0, 2] ++ [a] = y) → a = 4 ∨ a = 5 := by decide
    rcases key a ha with rfl | rfl
    · change fig109_1Pay 0
          (fig93_1Label (fig93_1Form.outcomeFrom s [0, 2, 4] fig93_1_t_ACE.1).1) ≤
        fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [0, 2] fig93_1_nt_AC.1).1)
      rw [eE, fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_ACE]
    · change fig109_1Pay 0
          (fig93_1Label (fig93_1Form.outcomeFrom s [0, 2, 5] fig93_1_t_ACF.1).1) ≤
        fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [0, 2] fig93_1_nt_AC.1).1)
      rw [eE, fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_ACF]
      norm_num [fig109_1Pay, fig93_1Label]

/-- Player 1's payoffs in the strategic form of Figure 109.1 (rows `AE, AF, BE, BF`, columns
`C, D`). -/
def fig109_1U₁ : Fin 4 → Fin 2 → ℤ := ![![2, 1], ![0, 1], ![3, 3], ![3, 3]]

/-- Player 2's payoffs in the strategic form of Figure 109.1. -/
def fig109_1U₂ : Fin 4 → Fin 2 → ℤ := ![![0, 1], ![2, 1], ![3, 3], ![3, 3]]

/-- **Figure 109.1** (O&R, p. 109), right: the strategic form of the game. The payoffs of the
outcome of `(x y, c)` are the entries of the tables `fig109_1U₁`, `fig109_1U₂`. -/
theorem figure_109_1 (x y c : Bool) :
    fig109_1Pay 0 (fig93_1Label
        (fig93_1Form.outcome (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c))).1) =
      iwdTable fig109_1U₁ (iwdRow x y) (iwdCol c) ∧
    fig109_1Pay 1 (fig93_1Label
        (fig93_1Form.outcome (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c))).1) =
      iwdTable fig109_1U₂ (iwdRow x y) (iwdCol c) := by
  rw [figure_96_1]
  cases x <;> cases y <;> cases c <;>
    norm_num [fig96_1Table, fig109_1Pay, iwdTable, fig109_1U₁, fig109_1U₂, iwdRow, iwdCol]

set_option maxRecDepth 20000 in
/-- **Claim** (O&R, §6.6.1, p. 109; Figure 109.1). The unique subgame perfect equilibrium is
`(BE, D)`. In the strategic form (O&R's iterated elimination of weakly dominated actions,
Definition 62.1 with mixed dominators): `AE` is weakly dominated; `D` is not weakly dominated
in the full game, but once `AE` is eliminated it is; once `D` is eliminated `AF` is; the family
`{BE, BF} × {C}` survives (nothing in it is weakly dominated), and neither `(BE, C)` nor
`(BF, C)` is a subgame perfect equilibrium: this order of elimination removes the subgame
perfect equilibrium. -/
theorem claim_6_6_e :
    fig109_1Game.IsSubgamePerfect (prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false)) ∧
    (∀ s, fig109_1Game.IsSubgamePerfect s →
      s = prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false)) ∧
    IsIEWDAStep (iwdGame fig109_1U₁ fig109_1U₂) (iwdFam (Finset.univ, Finset.univ))
      (iwdFam ({1, 2, 3}, Finset.univ)) ∧
    ¬IsWeaklyDominatedIn (iwdGame fig109_1U₁ fig109_1U₂) (iwdFam (Finset.univ, Finset.univ)) 1
      (1 : Fin 2) ∧
    IsIEWDAStep (iwdGame fig109_1U₁ fig109_1U₂) (iwdFam ({1, 2, 3}, Finset.univ))
      (iwdFam ({1, 2, 3}, {0})) ∧
    IsIEWDAStep (iwdGame fig109_1U₁ fig109_1U₂) (iwdFam ({1, 2, 3}, {0}))
      (iwdFam ({2, 3}, {0})) ∧
    SurvivesIEWDAFamily (iwdGame fig109_1U₁ fig109_1U₂) (iwdFam ({2, 3}, {0})) ∧
    ¬fig109_1Game.IsSubgamePerfect (prof2 (fig93_1Strat1 false true) (fig93_1Strat2 true)) ∧
    ¬fig109_1Game.IsSubgamePerfect (prof2 (fig93_1Strat1 false false) (fig93_1Strat2 true)) := by
  have hspe := fig109_1_isSubgamePerfect_BE_D
  have huniq : ∀ s, fig109_1Game.IsSubgamePerfect s →
      s = prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false) := fun s hs =>
    fig109_1Game.bridge_isSubgamePerfect_unique fig93_1_H_finite fig109_1_no_indifference hs hspe
  have hne : ∀ y, prof2 (fig93_1Strat1 false y) (fig93_1Strat2 true) ≠
      prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false) := fun y e => by
    have := fig93_1Strat2_bijective.1 (congrArg (fun t : Profile fig93_1Form.Strategy => t 1) e)
    exact absurd this (by decide)
  refine ⟨hspe, huniq, iwd_isIEWDAStep _ _ _ _ (by decide),
    iwd_not_dom_col _ _ _ (1 : Fin 2) (fun _ => 1) (by decide),
    iwd_isIEWDAStep _ _ _ _ (by decide), iwd_isIEWDAStep _ _ _ _ (by decide),
    iwd_survives_of_path _ _ [(Finset.univ, Finset.univ), ({1, 2, 3}, Finset.univ),
      ({1, 2, 3}, {0})] _ rfl (by decide) (fun _ _ => 1) (fun _ _ => 1) (by decide) (by decide),
    fun h => hne true (huniq _ h), fun h => hne false (huniq _ h)⟩

/-! ### Figure 110.1 (claims 6.6 (f), (g)) -/

/-- The histories of Figure 110.1, actions coded `A = 0`, `B = 1`, `L = 2`, `R = 3`, `C = 4`,
`D = 5`. -/
def fig110_1Histories : List (List (Fin 6)) :=
  [[], [0], [1], [0, 2], [0, 3], [1, 4], [1, 5]]

/-- The player function of Figure 110.1: player 2 (`1`) after `A`, player 1 (`0`) at `∅` and
after `B`. -/
def fig110_1Player (h : List (Fin 6)) : Fin 2 := if h = [0] then 1 else 0

/-- The game form of Figure 110.1. -/
abbrev fig110_1Form : ExtensiveGameForm (Fin 2) (Fin 6) :=
  ExtensiveGameForm.ofList fig110_1Histories (by decide) (by decide) fig110_1Player

/-- The outcome labels of Figure 110.1: `(A, L) = 0`, `(A, R) = 1`, `(B, C) = 2`, `(B, D) = 3`. -/
def fig110_1Label (z : ActionSeq (Fin 6)) : Fin 4 :=
  Sum.elim (fun k => if k = [0, 2] then 0 else if k = [0, 3] then 1 else
    if k = [1, 4] then 2 else 3) (fun _ => 3) z

/-- The payoffs of Figure 110.1 by outcome label: `(A, L) ↦ (0, 0)`, `(A, R) ↦ (1, 2)`,
`(B, C) ↦ (1, 1)`, `(B, D) ↦ (0, 0)`; in the modified game (`v = true`) `(A, R) ↦ (2, 0)`. -/
def fig110_1Pay (v : Bool) (i : Fin 2) (l : Fin 4) : ℝ :=
  if v then (![![0, 0], ![2, 0], ![1, 1], ![0, 0]] : Fin 4 → Fin 2 → ℝ) l i
  else (![![0, 0], ![1, 2], ![1, 1], ![0, 0]] : Fin 4 → Fin 2 → ℝ) l i

/-- The game of Figure 110.1 (`v = false`) and its modification with `(1, 2)` replaced by
`(2, 0)` (`v = true`). -/
abbrev fig110_1Game (v : Bool) : ExtensiveGame (Fin 2) (Fin 6) where
  form := fig110_1Form
  pref i z z' := fig110_1Pay v i (fig110_1Label z'.1) ≤ fig110_1Pay v i (fig110_1Label z.1)
  isPreference i := (claim_2_1_b (fun z : fig110_1Form.Terminal => fig110_1Label z.1)
    (isPreference_of_represents (u := fig110_1Pay v i) fun _ _ => Iff.rfl)).1

theorem fig110_1_isNonterminal_iff {h : List (Fin 6)} :
    fig110_1Form.IsNonterminal h ↔ h = [] ∨ h = [0] ∨ h = [1] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ fig110_1Histories, ∀ a, (∃ y ∈ fig110_1Histories, k ++ [a] = y) →
        k = [] ∨ k = [0] ∨ k = [1] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (fig110_1Form.mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩

theorem fig110_1_nt_nil : fig110_1Form.IsNonterminal [] :=
  fig110_1_isNonterminal_iff.mpr (Or.inl rfl)

theorem fig110_1_nt_A : fig110_1Form.IsNonterminal [0] :=
  fig110_1_isNonterminal_iff.mpr (Or.inr (Or.inl rfl))

theorem fig110_1_nt_B : fig110_1Form.IsNonterminal [1] :=
  fig110_1_isNonterminal_iff.mpr (Or.inr (Or.inr rfl))

theorem fig110_1_H_finite : fig110_1Form.H.Finite :=
  fig110_1Form.isFinite_iff.mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

/-- Player 1's strategy in Figure 110.1 choosing `A` (if `x`) or `B` at `∅`, and `C` (if `y`)
or `D` after `B`: `AC, AD, BC, BD`. -/
def fig110_1Strat1 (x y : Bool) : fig110_1Form.Strategy 0 :=
  fig110_1Form.ofChoice (fun h => if h = [] then (if x then 0 else 1) else (if y then 4 else 5))
    fun h hh hp => by
      rcases fig110_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
      · revert x y
        decide
      · exact absurd hp (by decide)
      · revert x y
        decide

/-- Player 2's strategy in Figure 110.1 choosing `L` (if `l`) or `R` after `A`. -/
def fig110_1Strat2 (l : Bool) : fig110_1Form.Strategy 1 :=
  fig110_1Form.ofChoice (fun _ => if l then 2 else 3) fun h hh hp => by
    rcases fig110_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · revert l
      decide
    · exact absurd hp (by decide)

/-- Every profile of Figure 110.1 is `(x y, l)` for some `x y l`. -/
theorem fig110_1_profile_cases (s : Profile fig110_1Form.Strategy) :
    ∃ x y l, s = prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l) := by
  have key0 : ∀ a, (∃ y ∈ fig110_1Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
  have key1 : ∀ a, (∃ y ∈ fig110_1Histories, [1] ++ [a] = y) → a = 4 ∨ a = 5 := by decide
  have key2 : ∀ a, (∃ y ∈ fig110_1Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
  obtain ⟨x, hx⟩ : ∃ x : Bool, (s 0 ⟨[], fig110_1_nt_nil, rfl⟩).1 = if x then 0 else 1 := by
    rcases key0 _ (s 0 ⟨[], fig110_1_nt_nil, rfl⟩).2 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨y, hy⟩ : ∃ y : Bool, (s 0 ⟨[1], fig110_1_nt_B, rfl⟩).1 = if y then 4 else 5 := by
    rcases key1 _ (s 0 ⟨[1], fig110_1_nt_B, rfl⟩).2 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨l, hl⟩ : ∃ l : Bool, (s 1 ⟨[0], fig110_1_nt_A, rfl⟩).1 = if l then 2 else 3 := by
    rcases key2 _ (s 1 ⟨[0], fig110_1_nt_A, rfl⟩).2 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  refine ⟨x, y, l, ?_⟩
  rw [eq_prof2 s]
  congr 1
  · refine fig110_1Form.strategy_ext fun k hk hp => ?_
    rcases fig110_1_isNonterminal_iff.mp hk with rfl | rfl | rfl
    · exact hx
    · exact absurd hp (by decide)
    · exact hy
  · refine fig110_1Form.strategy_ext fun k hk hp => ?_
    rcases fig110_1_isNonterminal_iff.mp hk with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · exact hl
    · exact absurd hp (by decide)

/-- The terminal history reached under `(x y, l)` in Figure 110.1. -/
def fig110_1Path (x y l : Bool) : List (Fin 6) :=
  if x then [0, if l then 2 else 3] else [1, if y then 4 else 5]

theorem fig110_1Path_isFiniteTerminal (x y l : Bool) :
    fig110_1Form.IsFiniteTerminal (fig110_1Path x y l) := by
  refine ⟨?_, fun a => ?_⟩
  · change ∃ k ∈ fig110_1Histories, fig110_1Path x y l = k
    revert x y l
    decide
  · change ¬∃ k ∈ fig110_1Histories, fig110_1Path x y l ++ [a] = k
    revert x y l a
    decide

/-- The outcome of `(x y, l)` in Figure 110.1. -/
theorem fig110_1_outcome (x y l : Bool) :
    fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) =
      ⟨.inl (fig110_1Path x y l), fig110_1Path_isFiniteTerminal x y l⟩ := by
  apply fig110_1Form.outcome_eq_of_isOutcome
  intro j hj
  cases x <;> cases y <;> cases l <;>
    simp only [fig110_1Path, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] at hj <;> interval_cases j <;>
    exact ⟨fig110_1_isNonterminal_iff.mpr (by decide), rfl⟩

/-- The terminal histories reached from `A`, from `B` and from `∅` under `(x y, l)`. -/
theorem fig110_1_outcomeFrom (x y l : Bool) :
    (fig110_1Form.outcomeFrom (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) [0]
        fig110_1_nt_A.1).1 = .inl [0, if l then 2 else 3] ∧
    (fig110_1Form.outcomeFrom (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) [1]
        fig110_1_nt_B.1).1 = .inl [1, if y then 4 else 5] ∧
    (fig110_1Form.outcomeFrom (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) []
        fig110_1_nt_nil.1).1 = .inl (fig110_1Path x y l) := by
  set s := prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)
  refine ⟨?_, ?_, congrArg Subtype.val (fig110_1_outcome x y l)⟩
  · rw [fig110_1Form.outcomeFrom_eq_append_act s fig110_1_nt_A]
    exact congrArg Subtype.val (fig110_1Form.outcomeFrom_of_isFiniteTerminal s
      (fig110_1Path_isFiniteTerminal true y l))
  · rw [fig110_1Form.outcomeFrom_eq_append_act s fig110_1_nt_B]
    exact congrArg Subtype.val (fig110_1Form.outcomeFrom_of_isFiniteTerminal s
      (fig110_1Path_isFiniteTerminal false y l))

/-- The terminal histories `(h, a)` for `h = A` or `B`. -/
theorem fig110_1_outcomeFrom_terminal (s : Profile fig110_1Form.Strategy) (h : List (Fin 6))
    (a : Fin 6) (ha : h ++ [a] ∈ fig110_1Form.H) (hh : h = [0] ∨ h = [1]) :
    (fig110_1Form.outcomeFrom s (h ++ [a]) ha).1 = .inl (h ++ [a]) := by
  have ht : fig110_1Form.IsFiniteTerminal (h ++ [a]) := by
    refine ⟨ha, fun b hb => ?_⟩
    have key : ∀ k ∈ fig110_1Histories, ∀ a b, k = [0] ∨ k = [1] →
        (∃ y ∈ fig110_1Histories, k ++ [a] = y) → ¬∃ y ∈ fig110_1Histories, k ++ [a] ++ [b] = y :=
      by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (fig110_1Form.mem_of_append_mem h [a] ha))
      a b hh ha hb
  exact congrArg Subtype.val (fig110_1Form.outcomeFrom_of_isFiniteTerminal s ht)

/-- Subgame perfection in Figure 110.1 (both versions): after `A` player 2's action is a best
one, after `B` player 1's action is, and at `∅` player 1's choice is a best one given the
continuation. -/
theorem fig110_1_isSubgamePerfect_iff (v x y l : Bool) :
    (fig110_1Game v).IsSubgamePerfect (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) ↔
      (fig110_1Pay v 1 0 ≤ fig110_1Pay v 1 (if l then 0 else 1) ∧
        fig110_1Pay v 1 1 ≤ fig110_1Pay v 1 (if l then 0 else 1)) ∧
      (fig110_1Pay v 0 2 ≤ fig110_1Pay v 0 (if y then 2 else 3) ∧
        fig110_1Pay v 0 3 ≤ fig110_1Pay v 0 (if y then 2 else 3)) ∧
      (fig110_1Pay v 0 (if l then 0 else 1) ≤
          fig110_1Pay v 0 (if x then (if l then 0 else 1) else (if y then 2 else 3)) ∧
        fig110_1Pay v 0 (if y then 2 else 3) ≤
          fig110_1Pay v 0 (if x then (if l then 0 else 1) else (if y then 2 else 3))) := by
  set s := prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)
  obtain ⟨eA, eB, eN⟩ := fig110_1_outcomeFrom x y l
  have lA : fig110_1Label (fig110_1Form.outcomeFrom s [0] fig110_1_nt_A.1).1 =
      if l then 0 else 1 := by
    rw [eA]
    cases l <;> decide
  have lB : fig110_1Label (fig110_1Form.outcomeFrom s [1] fig110_1_nt_B.1).1 =
      if y then 2 else 3 := by
    rw [eB]
    cases y <;> decide
  have lN : fig110_1Label (fig110_1Form.outcomeFrom s [] fig110_1_nt_nil.1).1 =
      if x then (if l then 0 else 1) else (if y then 2 else 3) := by
    rw [eN]
    cases x <;> cases y <;> cases l <;> decide
  have lT : ∀ h a (ha : h ++ [a] ∈ fig110_1Form.H), (h = [0] ∨ h = [1]) →
      fig110_1Label (fig110_1Form.outcomeFrom s (h ++ [a]) ha).1 =
        fig110_1Label (.inl (h ++ [a])) :=
    fun h a ha hh => by rw [fig110_1_outcomeFrom_terminal s h a ha hh]
  rw [fig110_1Game v |>.bridge_isSubgamePerfect_iff_oneDeviation fig110_1_H_finite s]
  have m : ∀ h a, (∃ y ∈ fig110_1Histories, h ++ [a] = y) → h ++ [a] ∈ fig110_1Form.H :=
    fun _ _ h => h
  constructor
  · intro hd
    have d1 := hd [0] fig110_1_nt_A 2 (m _ _ (by decide))
    have d2 := hd [0] fig110_1_nt_A 3 (m _ _ (by decide))
    have d3 := hd [1] fig110_1_nt_B 4 (m _ _ (by decide))
    have d4 := hd [1] fig110_1_nt_B 5 (m _ _ (by decide))
    have d5 := hd [] fig110_1_nt_nil 0 (m _ _ (by decide))
    have d6 := hd [] fig110_1_nt_nil 1 (m _ _ (by decide))
    change fig110_1Pay v 1 (fig110_1Label (fig110_1Form.outcomeFrom s _ _).1) ≤
      fig110_1Pay v 1 (fig110_1Label (fig110_1Form.outcomeFrom s [0] _).1) at d1 d2
    change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s _ _).1) ≤
      fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [1] _).1) at d3 d4
    change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [0] _).1) ≤
      fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [] _).1) at d5
    change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [1] _).1) ≤
      fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [] _).1) at d6
    rw [lT [0] 2 _ (Or.inl rfl), lA] at d1
    rw [lT [0] 3 _ (Or.inl rfl), lA] at d2
    rw [lT [1] 4 _ (Or.inr rfl), lB] at d3
    rw [lT [1] 5 _ (Or.inr rfl), lB] at d4
    rw [lA, lN] at d5
    rw [lB, lN] at d6
    exact ⟨⟨d1, d2⟩, ⟨d3, d4⟩, ⟨d5, d6⟩⟩
  · rintro ⟨⟨d1, d2⟩, ⟨d3, d4⟩, ⟨d5, d6⟩⟩ h hh a ha
    rcases fig110_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · have key : ∀ a, (∃ y ∈ fig110_1Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
      rcases key a ha with rfl | rfl
      · change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [0] _).1) ≤
          fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [] _).1)
        rw [lA, lN]
        exact d5
      · change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [1] _).1) ≤
          fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [] _).1)
        rw [lB, lN]
        exact d6
    · have key : ∀ a, (∃ y ∈ fig110_1Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
      change fig110_1Pay v 1 (fig110_1Label (fig110_1Form.outcomeFrom s _ _).1) ≤
        fig110_1Pay v 1 (fig110_1Label (fig110_1Form.outcomeFrom s [0] _).1)
      rw [lT [0] a ha (Or.inl rfl), lA]
      rcases key a ha with rfl | rfl
      · exact d1
      · exact d2
    · have key : ∀ a, (∃ y ∈ fig110_1Histories, [1] ++ [a] = y) → a = 4 ∨ a = 5 := by decide
      change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s _ _).1) ≤
        fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [1] _).1)
      rw [lT [1] a ha (Or.inr rfl), lB]
      rcases key a ha with rfl | rfl
      · exact d3
      · exact d4

/-! ### Figure 110.1: strategic form and claims 6.6 (f), (g) -/

/-- Player 1's payoffs in the strategic form of Figure 110.1 (rows `AC, AD, BC, BD`, columns
`L, R`); `v = true` is the modified game with `(1, 2)` replaced by `(2, 0)`. -/
def fig110_1U₁ (v : Bool) : Fin 4 → Fin 2 → ℤ :=
  if v then ![![0, 2], ![0, 2], ![1, 1], ![0, 0]] else ![![0, 1], ![0, 1], ![1, 1], ![0, 0]]

/-- Player 2's payoffs in the strategic form of Figure 110.1. -/
def fig110_1U₂ (v : Bool) : Fin 4 → Fin 2 → ℤ :=
  if v then ![![0, 0], ![0, 0], ![1, 1], ![0, 0]] else ![![0, 2], ![0, 2], ![1, 1], ![0, 0]]

/-- **Figure 110.1** (O&R, p. 110), right: the strategic form of the game (and of its
modification). The payoffs of the outcome of `(x y, l)` are the entries of the tables. -/
theorem figure_110_1 (v x y l : Bool) :
    fig110_1Pay v 0 (fig110_1Label
        (fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l))).1) =
      iwdTable (fig110_1U₁ v) (iwdRow x y) (iwdCol l) ∧
    fig110_1Pay v 1 (fig110_1Label
        (fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l))).1) =
      iwdTable (fig110_1U₂ v) (iwdRow x y) (iwdCol l) := by
  rw [fig110_1_outcome]
  cases v <;> cases x <;> cases y <;> cases l <;>
    norm_num [fig110_1Pay, fig110_1Label, fig110_1Path, iwdTable, fig110_1U₁, fig110_1U₂, iwdRow,
      iwdCol]

/-- The row `iwdRow x y` is `BC` only for `x = B`, `y = C`. -/
theorem iwdRow_eq_two (x y : Bool) : iwdRow x y = 2 ↔ x = false ∧ y = true := by
  cases x <;> cases y <;> decide

set_option maxRecDepth 20000 in
/-- **Claim** (O&R, §6.6.1, pp. 109-110; Figure 110.1 (i)). Player 1 is indifferent between
`(A, R)` and `(B, C)`. The subgame perfect equilibria are the profiles `(xC, R)`, so both `(A, R)`
and `(B, C)` are subgame perfect equilibrium outcomes. The strategies `AC`, `AD` and `BD` of
player 1 are weakly dominated by `BC`; eliminating them is a stage of O&R's procedure, the
family `{BC} × {L, R}` survives (nothing in it is weakly dominated), and no remaining profile
yields the subgame perfect equilibrium outcome `(A, R)`: this order of elimination removes a
subgame perfect equilibrium outcome. -/
theorem claim_6_6_f :
    (∀ x y l, (fig110_1Game false).IsSubgamePerfect
        (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) ↔ y = true ∧ l = false) ∧
    (∃ s, (fig110_1Game false).IsSubgamePerfect s ∧ (fig110_1Form.outcome s).1 = .inl [0, 3]) ∧
    (∃ s, (fig110_1Game false).IsSubgamePerfect s ∧ (fig110_1Form.outcome s).1 = .inl [1, 4]) ∧
    (∀ a ∈ ({0, 1, 3} : Finset (Fin 4)), (∀ b, fig110_1U₁ false a b ≤ fig110_1U₁ false 2 b) ∧
      ∃ b, fig110_1U₁ false a b < fig110_1U₁ false 2 b) ∧
    IsIEWDAStep (iwdGame (fig110_1U₁ false) (fig110_1U₂ false))
      (iwdFam (Finset.univ, Finset.univ)) (iwdFam ({2}, Finset.univ)) ∧
    SurvivesIEWDAFamily (iwdGame (fig110_1U₁ false) (fig110_1U₂ false))
      (iwdFam ({2}, Finset.univ)) ∧
    ∀ x y l, iwdRow x y ∈ ({2} : Finset (Fin 4)) →
      (fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l))).1 ≠ .inl [0, 3] := by
  have hspe : ∀ x y l, (fig110_1Game false).IsSubgamePerfect
      (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) ↔ y = true ∧ l = false := by
    intro x y l
    rw [fig110_1_isSubgamePerfect_iff]
    cases x <;> cases y <;> cases l <;> norm_num [fig110_1Pay]
  refine ⟨hspe, ⟨_, (hspe true true false).mpr ⟨rfl, rfl⟩, ?_⟩,
    ⟨_, (hspe false true false).mpr ⟨rfl, rfl⟩, ?_⟩, by decide,
    iwd_isIEWDAStep _ _ _ _ (by decide),
    iwd_survives_of_path _ _ [(Finset.univ, Finset.univ)] _ rfl (by decide) (fun _ _ => 1)
      (fun _ _ => 1)
      (by decide) (by decide), fun x y l hx => ?_⟩
  · rw [fig110_1_outcome]
    rfl
  · rw [fig110_1_outcome]
    rfl
  · obtain ⟨rfl, rfl⟩ := (iwdRow_eq_two x y).mp (Finset.mem_singleton.mp hx)
    rw [fig110_1_outcome]
    cases l <;> simp [fig110_1Path]

/-- The states reachable by O&R's iterated elimination in the modified Figure 110.1 (ii), with
the rows and columns that may be weakly dominated and best-reply certificates for the others. -/
def fig110iiMReach : List (IwdEntry 4 2) :=
  [((Finset.univ, Finset.univ), ({3}, ∅),
      ![![1, 1], ![1, 1], ![1, 1], ![1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, Finset.univ), (∅, ∅),
      ![![1, 1], ![1, 1], ![1, 1], ![1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1]])]

/-- In the modified game of Figure 110.1, `(A, L)` is not a Nash equilibrium outcome. -/
theorem fig110_1_not_nash_AL (s : Profile fig110_1Form.Strategy)
    (hs : (fig110_1Game true).IsNashEquilibrium s) : (fig110_1Form.outcome s).1 ≠ .inl [0, 2] := by
  obtain ⟨x, y, l, rfl⟩ := fig110_1_profile_cases s
  rw [ExtensiveGame.claim_6_1_l, StrategicGame.isNashEquilibrium_prof2_iff] at hs
  have h := hs.1 (fig110_1Strat1 false true)
  change fig110_1Pay true 0 (fig110_1Label
      (fig110_1Form.outcome (prof2 (fig110_1Strat1 false true) (fig110_1Strat2 l))).1) ≤
    fig110_1Pay true 0 (fig110_1Label
      (fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l))).1) at h
  rw [fig110_1_outcome, fig110_1_outcome] at h
  rw [fig110_1_outcome]
  revert h
  cases x <;> cases y <;> cases l <;> norm_num [fig110_1Path, fig110_1Label, fig110_1Pay]

set_option maxRecDepth 20000 in
/-- **Claim** (O&R, §6.6.1, p. 110; Figure 110.1 (ii)). In the game of Figure 110.1 with the
payoff `(1, 2)` replaced by `(2, 0)`, the outcome `(A, L)` is not a Nash equilibrium outcome
(hence not a subgame perfect equilibrium outcome), but it survives EVERY order of elimination:
the only family that survives O&R's iterated elimination of weakly dominated actions (mixed
dominators, any order, any number of actions at each stage) is `{AC, AD, BC} × {L, R}`, which
contains `(AC, L)` with outcome `(A, L)`. Hence no order of elimination leaves only profiles
that generate subgame perfect equilibrium outcomes. -/
theorem claim_6_6_g :
    (∀ s, (fig110_1Game true).IsNashEquilibrium s → (fig110_1Form.outcome s).1 ≠ .inl [0, 2]) ∧
    (fig110_1Form.outcome (prof2 (fig110_1Strat1 true true) (fig110_1Strat2 true))).1 =
      .inl [0, 2] ∧
    SurvivesIEWDAFamily (iwdGame (fig110_1U₁ true) (fig110_1U₂ true))
      (iwdFam ({0, 1, 2}, Finset.univ)) ∧
    (∀ X, SurvivesIEWDAFamily (iwdGame (fig110_1U₁ true) (fig110_1U₂ true)) X →
      X = iwdFam ({0, 1, 2}, Finset.univ)) ∧
    ∀ X, SurvivesIEWDAFamily (iwdGame (fig110_1U₁ true) (fig110_1U₂ true)) X →
      ∃ x y l, iwdRow x y ∈ X 0 ∧ iwdCol l ∈ X 1 ∧ ∀ s, (fig110_1Game true).IsSubgamePerfect s →
        fig110_1Form.outcome s ≠
          fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) := by
  have hout : (fig110_1Form.outcome (prof2 (fig110_1Strat1 true true) (fig110_1Strat2 true))).1 =
      .inl [0, 2] := by
    rw [fig110_1_outcome]
    rfl
  have hall : ∀ X, SurvivesIEWDAFamily (iwdGame (fig110_1U₁ true) (fig110_1U₂ true)) X →
      X = iwdFam ({0, 1, 2}, Finset.univ) := by
    intro X hX
    obtain ⟨P, hP, rfl⟩ := iwd_survives_final _ _ fig110iiMReach (by decide) (by decide)
      (by decide) (by decide)
      [({0, 1, 2}, Finset.univ)] (by decide) hX
    rw [List.mem_singleton.mp hP]
  refine ⟨fig110_1_not_nash_AL, hout,
    iwd_survives_of_path _ _ [(Finset.univ, Finset.univ)] _ rfl (by decide) (fun _ _ => 1)
      (fun _ _ => 1)
      (by decide) (by decide), hall, fun X hX => ⟨true, true, true, ?_, ?_, fun s hs e => ?_⟩⟩
  · rw [hall X hX]
    exact (mem_iwdFam_zero _ _).mpr (by decide)
  · rw [hall X hX]
    exact (mem_iwdFam_one _ _).mpr (by decide)
  · exact fig110_1_not_nash_AL s (hs.isNashEquilibrium) (by rw [e]; exact hout)

/-! ### Forward induction: the extensive games of Examples 110.1, 111.1 and Exercise 114.2 -/

/-- BoS with the payoffs of Figures 111.1 and 112.1 (`true` = `B`, `false` = `S`):
`(B, B) ↦ (3, 1)`, `(S, S) ↦ (1, 3)`, otherwise `(0, 0)`. -/
def bos3Pay (i : Fin 2) (z : Bool × Bool) : ℝ :=
  if z.1 = z.2 then (if z.1 = (i = 0) then 3 else 1) else 0

/-- The coordination game of Figure 114.1 (`true` = `A`, `false` = `B`): `(A, A) ↦ (2, 2)`,
`(B, B) ↦ (1, 1)`, otherwise `(0, 0)`. -/
def coordPay (_ : Fin 2) (z : Bool × Bool) : ℝ :=
  if z.1 = z.2 then (if z.1 then 2 else 1) else 0

/-! #### Example 110.1: BoS with an outside option (Figure 111.1) -/

theorem ex110HTS : ({true} : Set Bool) ⊆ Set.univ := Set.subset_univ _

/-- The game form of Figure 111.1: player 1 chooses Book (`false`) or Concert (`true`); after
Concert the players play BoS simultaneously (`true` = `B`, `false` = `S`). -/
abbrev ex110Form : SimultaneousGameForm (Fin 2) (Bool ⊕ (Bool × Bool)) (fun _ => Bool ⊕ Bool) :=
  twoStageForm Set.univ {true} ex110HTS 0 Set.univ (fun _ y => Sum.inl y)
    (fun i z => Sum.inr (if i = 0 then z.1 else z.2)) (fun _ _ e => Sum.inl_injective e)
    (fun z z' hc => Prod.ext (by simpa using hc 0 trivial) (by simpa using hc 1 trivial))
    (fun x hx => by
      obtain ⟨z₀, h₀⟩ := hx 0 trivial
      obtain ⟨z₁, h₁⟩ := hx 1 trivial
      refine ⟨(z₀.1, z₁.2), fun i _ => ?_⟩
      fin_cases i
      · simpa using h₀
      · simpa using h₁)

/-- The payoffs of Figure 111.1: `Book ↦ (2, 2)`; after Concert the BoS payoffs `bos3Pay`. -/
def ex110Pay (i : Fin 2) : List (Bool ⊕ (Bool × Bool)) → ℝ
  | [Sum.inl false] => 2
  | [Sum.inl true, Sum.inr z] => bos3Pay i z
  | _ => 0

/-- The game of Figure 111.1 (Example 110.1). -/
abbrev ex110Game : SimultaneousGame (Fin 2) (Bool ⊕ (Bool × Bool)) (fun _ => Bool ⊕ Bool) where
  form := ex110Form
  pref i := UtilityPref fun z => Sum.elim (ex110Pay i) (fun _ => 0) z.1
  isPreference i := isPreference_of_represents
    (u := fun z : ex110Form.form.Terminal => Sum.elim (ex110Pay i) (fun _ => 0) z.1)
    fun _ _ => Iff.rfl

theorem ex110_nt_nil : ex110Form.form.IsNonterminal [] :=
  (twoStageTree_isNonterminal_iff ex110HTS).mpr (Or.inl ⟨rfl, true, trivial⟩)

theorem ex110_nt_concert : ex110Form.form.IsNonterminal [Sum.inl true] :=
  (twoStageTree_isNonterminal_iff ex110HTS).mpr (Or.inr ⟨true, Set.mem_singleton true, rfl⟩)

theorem ex110_term2 (z : Bool × Bool) :
    ex110Form.form.IsFiniteTerminal [Sum.inl true, Sum.inr z] :=
  twoStageTree_isFiniteTerminal_two ex110HTS (Set.mem_singleton true) z

theorem ex110_book_terminal : ex110Form.form.IsFiniteTerminal [Sum.inl false] :=
  twoStageTree_isFiniteTerminal_one ex110HTS trivial (by simp)

/-- The profile in which player 1 chooses Concert (`y = true`) or Book, and after Concert player
1 plays `x` and player 2 plays `c`. -/
abbrev ex110Prof (y x c : Bool) : Profile ex110Form.Strategy :=
  twoStageProfile y trivial fun _ => (x, c)

theorem ex110Prof_concert (y x c : Bool) :
    ex110Form.outcomeFrom (ex110Prof y x c) [Sum.inl true] ex110_nt_concert.1 =
      ⟨Sum.inl [Sum.inl true, Sum.inr (x, c)], ex110_term2 (x, c)⟩ := by
  rw [ex110Form.outcomeFrom_eq_append' _ ex110_nt_concert (ex110_term2 (x, c)).1
    (twoStageProfile_jointAct_single _ _ _ (Set.mem_singleton true) _)]
  exact ex110Form.outcomeFrom_of_isFiniteTerminal _ (ex110_term2 (x, c))

theorem ex110Prof_book (x c : Bool) :
    ex110Form.outcomeFrom (ex110Prof false x c) [] ex110_nt_nil.1 =
      ⟨Sum.inl [Sum.inl false], ex110_book_terminal⟩ := by
  exact (ex110Form.outcomeFrom_eq_append' _ ex110_nt_nil ex110_book_terminal.1
    (twoStageProfile_jointAct_nil _ _ _ _)).trans
    (ex110Form.outcomeFrom_of_isFiniteTerminal _ ex110_book_terminal)

theorem ex110Prof_nil_concert (x c : Bool) :
    ex110Form.outcomeFrom (ex110Prof true x c) [] ex110_nt_nil.1 =
      ⟨Sum.inl [Sum.inl true, Sum.inr (x, c)], ex110_term2 (x, c)⟩ := by
  exact (ex110Form.outcomeFrom_eq_append' _ ex110_nt_nil ex110_nt_concert.1
    (twoStageProfile_jointAct_nil _ _ _ _)).trans (ex110Prof_concert true x c)

/-- The outcome of `ex110Prof y x c`: Book, or Concert followed by `(x, c)`. -/
theorem ex110Prof_outcome (y x c : Bool) :
    (ex110Form.outcome (ex110Prof y x c)).1 =
      if y then Sum.inl [Sum.inl true, Sum.inr (x, c)] else Sum.inl [Sum.inl false] := by
  cases y
  · exact congrArg Subtype.val (ex110Prof_book x c)
  · exact congrArg Subtype.val (ex110Prof_nil_concert x c)

theorem ex110Prof_concert' (y x c : Bool) (hb : [] ++ [Sum.inl true] ∈ ex110Form.form.H) :
    ex110Form.outcomeFrom (ex110Prof y x c) ([] ++ [Sum.inl true]) hb =
      ⟨Sum.inl [Sum.inl true, Sum.inr (x, c)], ex110_term2 (x, c)⟩ :=
  ex110Prof_concert y x c

theorem ex110_outcome_book (s : Profile ex110Form.Strategy)
    (hb : [] ++ [Sum.inl false] ∈ ex110Form.form.H) :
    ex110Form.outcomeFrom s ([] ++ [Sum.inl false]) hb =
      ⟨Sum.inl [Sum.inl false], ex110_book_terminal⟩ :=
  ex110Form.outcomeFrom_of_isFiniteTerminal s ex110_book_terminal

theorem ex110_outcome_two (s : Profile ex110Form.Strategy) (z : Bool × Bool)
    (hb : [Sum.inl true] ++ [Sum.inr z] ∈ ex110Form.form.H) :
    ex110Form.outcomeFrom s ([Sum.inl true] ++ [Sum.inr z]) hb =
      ⟨Sum.inl [Sum.inl true, Sum.inr z], ex110_term2 z⟩ :=
  ex110Form.outcomeFrom_of_isFiniteTerminal s (ex110_term2 z)

/-- The row of Figure 111.1 (right) of player 1's (reduced) strategy: `0 = Book`, `1 = B`
(Concert, then `B`), `2 = S`. -/
def ex110Row (y x : Bool) : Fin 3 := if y then (if x then 1 else 2) else 0

/-- Player 1's payoffs in the reduced strategic form of Figure 111.1 (rows `Book, B, S`,
columns `B, S`). -/
def ex110U₁ : Fin 3 → Fin 2 → ℤ := ![![2, 2], ![3, 0], ![0, 1]]

/-- Player 2's payoffs in the reduced strategic form of Figure 111.1. -/
def ex110U₂ : Fin 3 → Fin 2 → ℤ := ![![2, 2], ![1, 0], ![0, 3]]

/-- **Figure 111.1** (O&R, p. 111), right: the reduced strategic form of BoS with an outside
option. The payoffs of the outcome of the profile in which player 1 chooses Concert (`y`) or
Book, then `x`, and player 2 chooses `c` are the entries of the `3 × 2` tables. -/
theorem figure_111_1 (y x c : Bool) :
    Sum.elim (ex110Pay 0) (fun _ => 0) (ex110Form.outcome (ex110Prof y x c)).1 =
      iwdTable ex110U₁ (ex110Row y x) (iwdCol c) ∧
    Sum.elim (ex110Pay 1) (fun _ => 0) (ex110Form.outcome (ex110Prof y x c)).1 =
      iwdTable ex110U₂ (ex110Row y x) (iwdCol c) := by
  rw [ex110Prof_outcome]
  cases y <;> cases x <;> cases c <;>
    norm_num [ex110Pay, bos3Pay, iwdTable, ex110U₁, ex110U₂, ex110Row, iwdCol]

/-- **Claim** (O&R, §6.6.2, p. 110; Example 110.1). The payoffs of Figure 111.1 agree with the
verbal description: each player prefers hearing the music of his favourite composer (`B` for
player 1, `S` for player 2) in the company of the other player to staying at home, and prefers
staying at home to every other outcome of the concert (going alone, or hearing the music of his
less-preferred composer). -/
theorem claim_6_6_h (i : Fin 2) :
    ex110Pay i [Sum.inl false] <
      ex110Pay i [Sum.inl true, Sum.inr (decide (i = 0), decide (i = 0))] ∧
    ∀ z : Bool × Bool, z ≠ (decide (i = 0), decide (i = 0)) →
      ex110Pay i [Sum.inl true, Sum.inr z] < ex110Pay i [Sum.inl false] := by
  refine ⟨?_, fun ⟨z₁, z₂⟩ hz => ?_⟩
  · fin_cases i <;> norm_num [ex110Pay, bos3Pay]
  · fin_cases i <;> cases z₁ <;> cases z₂ <;> simp_all [ex110Pay, bos3Pay]

/-- In Example 110.1 the profile in which player 1 chooses Book and both players choose `S`
after Concert is a subgame perfect equilibrium (with outcome Book). -/
theorem ex110_book_isSubgamePerfect : ex110Game.IsSubgamePerfect (ex110Prof false false false) := by
  refine (ex110Game.exercise_103_3_1 (twoStageTree_hasFiniteHorizon _ _ ex110HTS) _).mpr ?_
  intro h hh i hi b hb hoth
  change Sum.elim (ex110Pay i) (fun _ => 0) (ex110Form.outcomeFrom _ _ _).1 ≤
    Sum.elim (ex110Pay i) (fun _ => 0) (ex110Form.outcomeFrom _ _ _).1
  rcases twoStageTree_isNonterminal_cases ex110HTS hh with ⟨rfl, -⟩ | ⟨y, hy, rfl⟩
  · have e : ex110Form.outcomeFrom (ex110Prof false false false) [] hh.1 =
        ⟨Sum.inl [Sum.inl false], ex110_book_terminal⟩ := ex110Prof_book false false
    rw [e]
    have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨y', -, rfl⟩ := (twoStageTree_mem_nil_append ex110HTS).mp hb
    cases y'
    · rw [ex110_outcome_book]
    · rw [ex110Prof_concert']
      norm_num [ex110Pay, bos3Pay]
  · have hyt : y = true := hy
    subst hyt
    obtain ⟨-, ⟨z₁, z₂⟩, rfl⟩ := (twoStageTree_mem_single_append ex110HTS).mp hb
    rw [ex110_outcome_two, ex110Prof_concert]
    have hj := twoStageProfile_jointAct_single (B := fun _ => Bool ⊕ Bool) false (Set.mem_univ _)
      (fun _ => (false, false)) (Set.mem_singleton true) ex110_nt_concert
    simp only [Sum.elim_inl, ex110Pay]
    fin_cases i
    · have := hoth 1 trivial (by decide)
      rw [hj] at this
      have h2 : z₂ = false := by simpa using this
      subst h2
      cases z₁ <;> norm_num [bos3Pay]
    · have := hoth 0 trivial (by decide)
      rw [hj] at this
      have h1 : z₁ = false := by simpa using this
      subst h1
      cases z₂ <;> norm_num [bos3Pay]

/-! #### Burning money (Example 111.1, Exercise 114.2) -/

/-- The payoffs of the burning-money game built on a two-player game `g` with actions
`Bool × Bool` (O&R, Example 111.1 and Exercise 114.2): player 1 first burns a dollar (`true` =
`D`) or not (`false` = `0`), then the players play `g`; player 1's payoff is reduced by `1` if
she burned the dollar. The game form is the cheap-talk form with messages `Bool`. -/
def burnPay (g : Fin 2 → Bool × Bool → ℝ) (i : Fin 2) : List (Bool ⊕ (Bool × Bool)) → ℝ
  | [Sum.inl y, Sum.inr z] => g i z - if y ∧ i = 0 then 1 else 0
  | _ => 0

/-- The burning-money game built on `g` (Figure 112.1 for `g = bos3Pay`; Exercise 114.2 for
`g = coordPay`). -/
abbrev burnGame (g : Fin 2 → Bool × Bool → ℝ) :
    SimultaneousGame (Fin 2) (Bool ⊕ (Bool × Bool)) (fun _ => Bool ⊕ Bool) where
  form := cheapTalkForm Bool
  pref i := UtilityPref fun z => Sum.elim (burnPay g i) (fun _ => 0) z.1
  isPreference i := isPreference_of_represents
    (u := fun z : (cheapTalkForm Bool).form.Terminal => Sum.elim (burnPay g i) (fun _ => 0) z.1)
    fun _ _ => Iff.rfl

/-- The profile in which player 1 burns (`y`) or not and plays `x` in the second stage, and
player 2 plays `c₀` after `0` and `c₁` after `D`. -/
abbrev burnProf (y x c₀ c₁ : Bool) : Profile (cheapTalkForm Bool).Strategy :=
  twoStageProfile y (Set.mem_univ y) fun y' => (x, if y' then c₁ else c₀)

theorem burnProf_single (y x c₀ c₁ y' : Bool) :
    (cheapTalkForm Bool).outcomeFrom (burnProf y x c₀ c₁) [Sum.inl y']
        (cheapTalk_nt_single y').1 =
      ⟨Sum.inl [Sum.inl y', Sum.inr (x, if y' then c₁ else c₀)], cheapTalk_term2 y' _⟩ :=
  ((cheapTalkForm Bool).outcomeFrom_eq_append' _ (cheapTalk_nt_single y')
    (cheapTalk_term2 y' _).1
    (twoStageProfile_jointAct_single _ _ _ (Set.mem_univ y') _)).trans
    ((cheapTalkForm Bool).outcomeFrom_of_isFiniteTerminal _ (cheapTalk_term2 y' _))

theorem burn_nt_nil : (cheapTalkForm Bool).form.IsNonterminal [] :=
  (twoStageTree_isNonterminal_iff (cheapTalkHTS (M := Bool))).mpr
    (Or.inl ⟨rfl, true, Set.mem_univ _⟩)

theorem burnProf_nil (y x c₀ c₁ : Bool) :
    (cheapTalkForm Bool).outcomeFrom (burnProf y x c₀ c₁) [] burn_nt_nil.1 =
      ⟨Sum.inl [Sum.inl y, Sum.inr (x, if y then c₁ else c₀)], cheapTalk_term2 y _⟩ :=
  ((cheapTalkForm Bool).outcomeFrom_eq_append' _ burn_nt_nil (cheapTalk_nt_single y).1
    (twoStageProfile_jointAct_nil _ _ _ _)).trans (burnProf_single y x c₀ c₁ y)

/-- The outcome of `burnProf y x c₀ c₁`. -/
theorem burnProf_outcome (y x c₀ c₁ : Bool) :
    ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
      Sum.inl [Sum.inl y, Sum.inr (x, if y then c₁ else c₀)] :=
  congrArg Subtype.val (burnProf_nil y x c₀ c₁)

/-- **Claim** (O&R, §6.6.2, p. 111; Example 111.1). The two subgames that follow player 1's
initial move are strategically identical: after `D` player 1's payoffs are those after `0`
minus `1`, player 2's are the same, so both players have the same preferences over the outcomes
of BoS after `D` as after `0` (for any base game `g`). -/
theorem claim_6_6_j (g : Fin 2 → Bool × Bool → ℝ) (i : Fin 2) (z z' : Bool × Bool) :
    burnPay g i [Sum.inl true, Sum.inr z] =
        burnPay g i [Sum.inl false, Sum.inr z] - (if i = 0 then 1 else 0) ∧
      (burnPay g i [Sum.inl true, Sum.inr z] ≤ burnPay g i [Sum.inl true, Sum.inr z'] ↔
        burnPay g i [Sum.inl false, Sum.inr z] ≤ burnPay g i [Sum.inl false, Sum.inr z']) := by
  fin_cases i <;> simp [burnPay]

/-- In Example 111.1 the profile in which player 1 does not burn and both players play `S` after
either first move is a subgame perfect equilibrium, with outcome `(0, (S, S))`. -/
theorem burn_SS_isSubgamePerfect :
    (burnGame bos3Pay).IsSubgamePerfect (burnProf false false false false) := by
  refine ((burnGame bos3Pay).exercise_103_3_1
    (twoStageTree_hasFiniteHorizon _ _ (cheapTalkHTS (M := Bool))) _).mpr ?_
  intro h hh i hi b hb hoth
  change Sum.elim (burnPay bos3Pay i) (fun _ => 0) ((cheapTalkForm Bool).outcomeFrom _ _ _).1 ≤
    Sum.elim (burnPay bos3Pay i) (fun _ => 0) ((cheapTalkForm Bool).outcomeFrom _ _ _).1
  rcases twoStageTree_isNonterminal_cases (cheapTalkHTS (M := Bool)) hh with
    ⟨rfl, -⟩ | ⟨m, -, rfl⟩
  · have e : (cheapTalkForm Bool).outcomeFrom (burnProf false false false false) [] hh.1 =
        _ := burnProf_nil false false false false
    rw [e]
    have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨m, -, rfl⟩ := (twoStageTree_mem_nil_append (cheapTalkHTS (M := Bool))).mp hb
    have e' : (cheapTalkForm Bool).outcomeFrom (burnProf false false false false)
        ([] ++ [Sum.inl m]) hb = _ := burnProf_single false false false false m
    rw [e']
    cases m <;> norm_num [burnPay, bos3Pay]
  · obtain ⟨-, ⟨z₁, z₂⟩, rfl⟩ := (twoStageTree_mem_single_append (cheapTalkHTS (M := Bool))).mp hb
    rw [cheapTalk_outcome_two, burnProf_single]
    have hj := twoStageProfile_jointAct_single (B := fun _ => Bool ⊕ Bool)
      (hTS := cheapTalkHTS (M := Bool)) (Q := Set.univ) false (Set.mem_univ false)
      (fun y' => (false, if y' then false else false)) (Set.mem_univ m) (cheapTalk_nt_single m)
    simp only [Sum.elim_inl, burnPay]
    fin_cases i
    · have := hoth 1 trivial (by decide)
      rw [hj] at this
      have h2 : z₂ = false := by simpa using this
      subst h2
      cases z₁ <;> cases m <;> norm_num [bos3Pay]
    · have := hoth 0 trivial (by decide)
      rw [hj] at this
      have h1 : z₁ = false := by simpa using this
      subst h1
      cases z₂ <;> cases m <;> norm_num [bos3Pay]

/-! #### Example 110.1: iterated elimination in the reduced strategic form -/

/-- The states reachable by O&R's iterated elimination in Figure 111.1 (Example 110.1), with
certificates. -/
def ex110MReach : List (IwdEntry 3 2) :=
  [((Finset.univ, Finset.univ), ({2}, ∅),
      ![![1, 1], ![2, 1], ![1, 1]],
      ![![1, 3, 1], ![1, 1, 1]]),
    (({0, 1}, Finset.univ), (∅, {1}),
      ![![1, 1], ![2, 1], ![1, 1]],
      ![![1, 1, 1], ![1, 1, 1]]),
    (({0, 1}, {0}), ({0}, ∅),
      ![![1, 1], ![1, 1], ![1, 1]],
      ![![1, 1, 1], ![1, 1, 1]]),
    (({1}, {0}), (∅, ∅),
      ![![1, 1], ![1, 1], ![1, 1]],
      ![![1, 1, 1], ![1, 1, 1]])]

set_option maxRecDepth 20000 in
/-- **Example 110.1** (O&R, pp. 110-111). In the reduced strategic form of BoS with an outside
option (rows `Book, B, S`, columns `B, S`; `figure_111_1`): `S` is strictly dominated for
player 1 by `Book`; once it is eliminated, `S` is weakly dominated for player 2 by `B`; then
`Book` is strictly dominated for player 1 by `B`, leaving `(B, B)`. Each elimination is a stage
of O&R's iterated elimination of weakly dominated actions, and `{B} × {B}` survives. At the
start only player 1's `S` is weakly dominated (even allowing mixed dominators: player 2's
columns and player 1's `Book` and `B` have best-reply certificates), and EVERY order of O&R's
procedure ends at `{B} × {B}`; its outcome is Concert followed by `(B, B)`. -/
theorem example_110_1 :
    (∀ b, ex110U₁ 2 b < ex110U₁ 0 b) ∧
    iwdDomRows ex110U₁ (Finset.univ, Finset.univ) = {2} ∧
    iwdDomCols ex110U₂ (Finset.univ, Finset.univ) = ∅ ∧
    (∀ a ∈ ({0, 1} : Finset (Fin 3)), ex110U₂ a 1 ≤ ex110U₂ a 0) ∧ ex110U₂ 1 1 < ex110U₂ 1 0 ∧
    ex110U₁ 0 0 < ex110U₁ 1 0 ∧
    IsIEWDAStep (iwdGame ex110U₁ ex110U₂) (iwdFam (Finset.univ, Finset.univ))
      (iwdFam ({0, 1}, Finset.univ)) ∧
    IsIEWDAStep (iwdGame ex110U₁ ex110U₂) (iwdFam ({0, 1}, Finset.univ))
      (iwdFam ({0, 1}, {0})) ∧
    IsIEWDAStep (iwdGame ex110U₁ ex110U₂) (iwdFam ({0, 1}, {0})) (iwdFam ({1}, {0})) ∧
    SurvivesIEWDAFamily (iwdGame ex110U₁ ex110U₂) (iwdFam ({1}, {0})) ∧
    (∀ X, SurvivesIEWDAFamily (iwdGame ex110U₁ ex110U₂) X → X = iwdFam ({1}, {0})) ∧
    (ex110Form.outcome (ex110Prof true true true)).1 = Sum.inl [Sum.inl true, Sum.inr (true, true)]
    := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    iwd_isIEWDAStep _ _ _ _ (by decide), iwd_isIEWDAStep _ _ _ _ (by decide),
    iwd_isIEWDAStep _ _ _ _ (by decide),
    iwd_survives_of_path _ _ [(Finset.univ, Finset.univ), ({0, 1}, Finset.univ), ({0, 1}, {0})]
      _ rfl (by decide) (fun _ _ => 1) (fun _ _ => 1) (by decide) (by decide), fun X hX => ?_, ?_⟩
  · obtain ⟨P, hP, rfl⟩ := iwd_survives_final _ _ ex110MReach (by decide) (by decide)
      (by decide) (by decide)
      [({1}, {0})] (by decide) hX
    rw [List.mem_singleton.mp hP]
  · rw [ex110Prof_outcome]
    rfl

/-! #### Example 111.1 and Exercise 114.2: the reduced strategic forms -/

/-- The row of player 1's reduced strategy in Figures 112.1 and 114.1 (burning money): burn
`y` (`true` = `D`), then `x` in the second stage; rows `0X, 0Y, DX, DY` with `X = B` (or `A`)
coded `true`. -/
def burnRow (y x : Bool) : Fin 4 := if y then (if x then 2 else 3) else (if x then 0 else 1)

/-- The column of player 2's strategy: `c₀` after `0`, `c₁` after `D`; columns `XX, XY, YX, YY`
(the first letter after `0`), `X` coded `true`. -/
def burnCol (c₀ c₁ : Bool) : Fin 4 :=
  if c₀ then (if c₁ then 0 else 1) else (if c₁ then 2 else 3)

/-- Player 1's payoffs in the reduced strategic form of Figure 112.1 (Example 111.1). -/
def burnU₁ : Fin 4 → Fin 4 → ℤ :=
  ![![3, 3, 0, 0], ![0, 0, 1, 1], ![2, -1, 2, -1], ![-1, 0, -1, 0]]

/-- Player 2's payoffs in the reduced strategic form of Figure 112.1. -/
def burnU₂ : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 0, 0], ![0, 0, 3, 3], ![1, 0, 1, 0], ![0, 3, 0, 3]]

/-- Player 1's payoffs in the reduced strategic form of the game of Exercise 114.2. -/
def coordU₁ : Fin 4 → Fin 4 → ℤ :=
  ![![2, 2, 0, 0], ![0, 0, 1, 1], ![1, -1, 1, -1], ![-1, 0, -1, 0]]

/-- Player 2's payoffs in the reduced strategic form of the game of Exercise 114.2. -/
def coordU₂ : Fin 4 → Fin 4 → ℤ :=
  ![![2, 2, 0, 0], ![0, 0, 1, 1], ![2, 0, 2, 0], ![0, 1, 0, 1]]

/-- **Figure 112.1** (O&R, p. 112), bottom: the reduced strategic form of the burning-money
game. The payoffs of the outcome of `burnProf y x c₀ c₁` are the entries of the `4 × 4`
tables `burnU₁`, `burnU₂`. -/
theorem figure_112_1 (y x c₀ c₁ : Bool) :
    Sum.elim (burnPay bos3Pay 0) (fun _ => 0)
        ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
      iwdTable burnU₁ (burnRow y x) (burnCol c₀ c₁) ∧
    Sum.elim (burnPay bos3Pay 1) (fun _ => 0)
        ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
      iwdTable burnU₂ (burnRow y x) (burnCol c₀ c₁) := by
  rw [burnProf_outcome]
  cases y <;> cases x <;> cases c₀ <;> cases c₁ <;>
    norm_num [burnPay, bos3Pay, iwdTable, burnU₁, burnU₂, burnRow, burnCol]

/-- The reduced strategic form of the game of Exercise 114.2 (burning money before the
coordination game of Figure 114.1). -/
theorem figure_114_1_reduced (y x c₀ c₁ : Bool) :
    Sum.elim (burnPay coordPay 0) (fun _ => 0)
        ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
      iwdTable coordU₁ (burnRow y x) (burnCol c₀ c₁) ∧
    Sum.elim (burnPay coordPay 1) (fun _ => 0)
        ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
      iwdTable coordU₂ (burnRow y x) (burnCol c₀ c₁) := by
  rw [burnProf_outcome]
  cases y <;> cases x <;> cases c₀ <;> cases c₁ <;>
    norm_num [burnPay, coordPay, iwdTable, coordU₁, coordU₂, burnRow, burnCol]

/-- The states reachable by O&R's iterated elimination in Figure 112.1 (Example 111.1), with
certificates. -/
def burnMReach : List (IwdEntry 4 4) :=
  [((Finset.univ, Finset.univ), ({3}, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 5], ![1, 1, 3, 1], ![1, 1, 1, 1]],
      ![![3, 1, 3, 1], ![3, 1, 1, 1], ![1, 1, 3, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, Finset.univ), (∅, {1, 3}),
      ![![1, 1, 1, 1], ![1, 1, 1, 5], ![1, 1, 3, 1], ![1, 1, 1, 1]],
      ![![3, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 2, 3}), (∅, {3}),
      ![![1, 1, 1, 1], ![1, 1, 1, 2], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![3, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 1, 2}), ({1}, {1}),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 3, 1], ![1, 1, 1, 1]],
      ![![3, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 2}), ({1}, ∅),
      ![![2, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![3, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0, 1, 2}), (∅, {1, 2}),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 3, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0, 2}), (∅, {2}),
      ![![2, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0, 1}), ({2}, {1}),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0}), ({2}, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0}, {0, 1}), (∅, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0}, {0}), (∅, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]])]

/-- The states reachable by O&R's iterated elimination in the reduced strategic form of
Exercise 114.2, with certificates. -/
def coordMReach : List (IwdEntry 4 4) :=
  [((Finset.univ, Finset.univ), ({3}, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 3], ![3, 1, 7, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 2], ![1, 2, 1, 1], ![1, 2, 1, 2]]),
    (({0, 1, 2}, Finset.univ), (∅, {1, 3}),
      ![![1, 1, 1, 1], ![1, 1, 1, 3], ![3, 1, 7, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 2, 3}), (∅, {3}),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![2, 1, 3, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 1, 2}), (∅, {1}),
      ![![1, 1, 1, 1], ![1, 1, 4, 1], ![1, 1, 4, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 2}), ({1}, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0, 2}), (∅, {2}),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0}), ({2}, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0}, {0}), (∅, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]])]

/-- Only the profiles `burnProf false true c₀ c₁` with `c₀ = true` occupy the cells `(0, 0)` and
`(0, 1)`. -/
theorem burnRowCol_zero (y x c₀ c₁ : Bool) (hr : burnRow y x = 0)
    (hc : burnCol c₀ c₁ = 0 ∨ burnCol c₀ c₁ = 1) : y = false ∧ x = true ∧ c₀ = true := by
  revert hr hc
  cases y <;> cases x <;> cases c₀ <;> cases c₁ <;> decide

set_option maxRecDepth 20000 in
/-- **Example 111.1** (O&R, pp. 111-112; burning money). In the reduced strategic form
(`figure_112_1`; rows `0B, 0S, DB, DS`, columns `BB, BS, SB, SS`): 1. `DS` is weakly dominated
by `0B`; 2. `SS` is weakly dominated by `SB`; 3. `BS` by `BB`; 4. `0S` is strictly dominated
by `DB`; 5. `SB` is weakly dominated by `BB`; 6. `DB` is strictly dominated by `0B`. These are
stages of O&R's iterated elimination of weakly dominated actions, and `{0B} × {BB}` survives;
its outcome is `(0, (B, B))` with payoffs `(3, 1)`, player 1's favourite outcome. For EVERY
order of O&R's procedure the surviving family is `{0B} × {BB}` or `{0B} × {BB, BS}` (the latter
after an order that eliminates `0S` by the mixed strategy `⅓ 0B + ⅔ DB` before `BS` is
eliminated: `example_111_1_mixed`), and every surviving profile has the outcome `(0, (B, B))`. -/
theorem example_111_1 :
    ((∀ b, burnU₁ 3 b ≤ burnU₁ 0 b) ∧ ∃ b, burnU₁ 3 b < burnU₁ 0 b) ∧
    ((∀ a ∈ ({0, 1, 2} : Finset (Fin 4)), burnU₂ a 3 ≤ burnU₂ a 2) ∧
      ∃ a ∈ ({0, 1, 2} : Finset (Fin 4)), burnU₂ a 3 < burnU₂ a 2) ∧
    ((∀ a ∈ ({0, 1, 2} : Finset (Fin 4)), burnU₂ a 1 ≤ burnU₂ a 0) ∧
      ∃ a ∈ ({0, 1, 2} : Finset (Fin 4)), burnU₂ a 1 < burnU₂ a 0) ∧
    (∀ b ∈ ({0, 2} : Finset (Fin 4)), burnU₁ 1 b < burnU₁ 2 b) ∧
    ((∀ a ∈ ({0, 2} : Finset (Fin 4)), burnU₂ a 2 ≤ burnU₂ a 0) ∧
      ∃ a ∈ ({0, 2} : Finset (Fin 4)), burnU₂ a 2 < burnU₂ a 0) ∧
    burnU₁ 2 0 < burnU₁ 0 0 ∧
    SurvivesIEWDAFamily (iwdGame burnU₁ burnU₂) (iwdFam ({0}, {0})) ∧
    (∀ X, SurvivesIEWDAFamily (iwdGame burnU₁ burnU₂) X →
      X = iwdFam ({0}, {0}) ∨ X = iwdFam ({0}, {0, 1})) ∧
    (∀ y x c₀ c₁, burnRow y x = 0 → (burnCol c₀ c₁ = 0 ∨ burnCol c₀ c₁ = 1) →
      ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
        Sum.inl [Sum.inl false, Sum.inr (true, true)]) ∧
    (∀ a b, burnU₁ a b ≤ burnU₁ 0 0) ∧ burnU₁ 0 0 = 3 ∧ burnU₂ 0 0 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    iwd_survives_of_path _ _ [(Finset.univ, Finset.univ), ({0, 1, 2}, Finset.univ),
      ({0, 1, 2}, {0, 1, 2}), ({0, 1, 2}, {0, 2}), ({0, 2}, {0, 2}), ({0, 2}, {0})] _ rfl
      (by decide) (fun _ _ => 1) (fun _ _ => 1) (by decide) (by decide), fun X hX => ?_,
    fun y x c₀ c₁ hr hc => ?_, by decide, by decide, by decide⟩
  · obtain ⟨P, hP, rfl⟩ := iwd_survives_final _ _ burnMReach (by decide) (by decide)
      (by decide) (by decide)
      [({0}, {0}), ({0}, {0, 1})] (by decide) hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨rfl, rfl, rfl⟩ := burnRowCol_zero y x c₀ c₁ hr hc
    rw [burnProf_outcome]
    rfl

/-- The mixed strategy `⅓ 0B + ⅔ DB` of player 1 in Figure 112.1. -/
noncomputable def burnMix : PMF (Fin 4) :=
  vecToPMF ![1 / 3, 0, 2 / 3, 0] ⟨fun y => by fin_cases y <;> norm_num,
    by simp only [Fin.sum_univ_four]; norm_num⟩

/-- **Example 111.1** (O&R, pp. 111-112), mixed domination matters: after `DS`, `SS` and `SB`
have been eliminated (rows `0B, 0S, DB`, columns `BB, BS, SB`), the row `0S` is weakly dominated
by no remaining PURE strategy, but it is strictly (hence weakly) dominated by the mixed strategy
`⅓ 0B + ⅔ DB`. So the pure-dominance procedure and O&R's differ in this game; both end with the
outcome `(0, (B, B))` (`example_111_1`). -/
theorem example_111_1_mixed :
    ¬IwdRowDom burnU₁ {0, 1, 2} {0, 1, 2} 1 ∧
    IsStrictlyDominatedIn (iwdGame burnU₁ burnU₂) (iwdFam ({0, 1, 2}, {0, 1, 2})) 0 (1 : Fin 4) ∧
    IsWeaklyDominatedIn (iwdGame burnU₁ burnU₂) (iwdFam ({0, 1, 2}, {0, 1, 2})) 0 (1 : Fin 4) := by
  have hsupp : burnMix.support ⊆
      iwdFam (({0, 1, 2}, {0, 1, 2}) : Finset (Fin 4) × Finset (Fin 4)) 0 := by
    have key : ∀ y : Fin 4, burnMix y ≠ 0 → y ∈ ({0, 1, 2} : Finset (Fin 4)) := by
      intro y hy
      have ht : (burnMix y).toReal = ![1 / 3, 0, 2 / 3, 0] y := vecToPMF_apply_toReal _ _ y
      fin_cases y
      · decide
      · decide
      · decide
      · exfalso
        refine hy ((ENNReal.toReal_eq_zero_iff _).mp ?_ |>.resolve_right (PMF.apply_ne_top _ _))
        simpa using ht
    exact fun y hy => (mem_iwdFam_zero _ y).mpr (key y ((PMF.mem_support_iff _ _).mp hy))
  have hs : IsStrictlyDominatedIn (iwdGame burnU₁ burnU₂) (iwdFam ({0, 1, 2}, {0, 1, 2})) 0
      (1 : Fin 4) :=
    isStrictlyDominatedIn_bimatrix_zero _ _ _ _ burnMix hsupp ![1 / 3, 0, 2 / 3, 0]
      (vecToPMF_apply_toReal _ _) fun c hc => by
        have hc' : c ∈ ({0, 1, 2} : Finset (Fin 4)) := (mem_iwdFam_one _ c).mp hc
        simp only [Fin.sum_univ_four]
        fin_cases c <;> simp_all <;> norm_num [iwdTable, burnU₁]
  obtain ⟨α, hα, h⟩ := hs
  refine ⟨by decide, ⟨α, hα, h⟩, α, hα, fun b hb => (h b hb).le,
    others (pp (1 : Fin 4) (0 : Fin 4)) 0,
    others_pp_mem_zero _ _ _ ((mem_iwdFam_one _ _).mpr (by decide)), h _
    (others_pp_mem_zero _ _ _ ((mem_iwdFam_one _ _).mpr (by decide)))⟩

set_option maxRecDepth 20000 in
/-- **Exercise 114.2** (O&R, p. 114). Burning money before the coordination game of
Figure 114.1. In the reduced strategic form (`figure_114_1_reduced`; rows `0A, 0B, DA, DB`,
columns `AA, AB, BA, BB`) O&R's iterated elimination of weakly dominated actions can proceed to
`{0A} × {AA}`, which survives, and EVERY order (mixed dominators, any number of actions at each
stage) ends there. The set of surviving outcomes is the single outcome `(0, (A, A))`: no money
is burned and the players coordinate on `A`, payoffs `(2, 2)`. -/
theorem exercise_114_2 :
    SurvivesIEWDAFamily (iwdGame coordU₁ coordU₂) (iwdFam ({0}, {0})) ∧
    (∀ X, SurvivesIEWDAFamily (iwdGame coordU₁ coordU₂) X → X = iwdFam ({0}, {0})) ∧
    (∀ y x c₀ c₁, burnRow y x = 0 → burnCol c₀ c₁ = 0 →
      ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
        Sum.inl [Sum.inl false, Sum.inr (true, true)]) ∧
    coordU₁ 0 0 = 2 ∧ coordU₂ 0 0 = 2 := by
  refine ⟨iwd_survives_of_path _ _ [(Finset.univ, Finset.univ), ({0, 1, 2}, Finset.univ),
      ({0, 1, 2}, {0, 1, 2}), ({0, 1, 2}, {0, 2}), ({0, 2}, {0, 2}), ({0, 2}, {0})] _ rfl
      (by decide) (fun _ _ => 1) (fun _ _ => 1) (by decide) (by decide), fun X hX => ?_,
    fun y x c₀ c₁ hr hc => ?_, by decide, by decide⟩
  · obtain ⟨P, hP, rfl⟩ := iwd_survives_final _ _ coordMReach (by decide) (by decide)
      (by decide) (by decide)
      [({0}, {0})] (by decide) hX
    rw [List.mem_singleton.mp hP]
  · obtain ⟨rfl, rfl, rfl⟩ := burnRowCol_zero y x c₀ c₁ hr (Or.inl hc)
    rw [burnProf_outcome]
    rfl

/-! #### Claims 6.6 (k), (l): the intuitive argument and the other subgame perfect equilibria -/

/-- **Claim** (O&R, §6.6.2, p. 112; Example 111.1). The bounds used in the intuitive argument:
after `0`, against every belief `p` that player 2 plays `B`, player 1 has an action with
expected payoff at least `3/4` (`max (3p, 1 - p) ≥ 3/4`, with equality at `p = 1/4`); after
`D`, the action `S` yields at most `0` (the book: "not in excess of 3/4"); after `D`, against
`B` the action `B` yields `2`; after `0`, the action `S` yields at most `1 < 2`. -/
theorem claim_6_6_k :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      3 / 4 ≤ max (p * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, true)] +
          (1 - p) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, false)])
        (p * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, true)] +
          (1 - p) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, false)])) ∧
    max ((1 / 4 : ℝ) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, true)] +
          (1 - 1 / 4) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, false)])
        ((1 / 4 : ℝ) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, true)] +
          (1 - 1 / 4) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, false)]) = 3 / 4 ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      p * burnPay bos3Pay 0 [Sum.inl true, Sum.inr (false, true)] +
        (1 - p) * burnPay bos3Pay 0 [Sum.inl true, Sum.inr (false, false)] ≤ 0) ∧
    burnPay bos3Pay 0 [Sum.inl true, Sum.inr (true, true)] = 2 ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      p * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, true)] +
        (1 - p) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, false)] ≤ 1) ∧
    (1 : ℝ) < 2 := by
  have e1 : burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, true)] = 3 := by
    norm_num [burnPay, bos3Pay]
  have e2 : burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, false)] = 0 := by
    norm_num [burnPay, bos3Pay]
  have e3 : burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, true)] = 0 := by
    norm_num [burnPay, bos3Pay]
  have e4 : burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, false)] = 1 := by
    norm_num [burnPay, bos3Pay]
  have e5 : burnPay bos3Pay 0 [Sum.inl true, Sum.inr (false, true)] = -1 := by
    norm_num [burnPay, bos3Pay]
  have e6 : burnPay bos3Pay 0 [Sum.inl true, Sum.inr (false, false)] = 0 := by
    norm_num [burnPay, bos3Pay]
  have e7 : burnPay bos3Pay 0 [Sum.inl true, Sum.inr (true, true)] = 2 := by
    norm_num [burnPay, bos3Pay]
  rw [e1, e2, e3, e4, e5, e6, e7]
  refine ⟨fun p _ _ => ?_, by norm_num, fun p hp _ => by linarith, rfl,
    fun p hp _ => by linarith, by norm_num⟩
  rcases le_or_gt p (1 / 4) with h | h
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

/-- **Claim** (O&R, §6.6.2, pp. 112-113). The outcomes excluded by the forward-induction
argument are subgame perfect equilibrium outcomes: Book in Example 110.1 (player 1 chooses Book,
both play `S` after Concert) and `(0, (S, S))` in Example 111.1. -/
theorem claim_6_6_l :
    ex110Game.IsSubgamePerfect (ex110Prof false false false) ∧
    (ex110Form.outcome (ex110Prof false false false)).1 = Sum.inl [Sum.inl false] ∧
    (burnGame bos3Pay).IsSubgamePerfect (burnProf false false false false) ∧
    ((cheapTalkForm Bool).outcome (burnProf false false false false)).1 =
      Sum.inl [Sum.inl false, Sum.inr (false, false)] := by
  refine ⟨ex110_book_isSubgamePerfect, ?_, burn_SS_isSubgamePerfect, ?_⟩
  · rw [ex110Prof_outcome]
    rfl
  · rw [burnProf_outcome]
    rfl

/-! #### Exercise 114.1: both players may burn a dollar -/

/-- Integer BoS payoffs of Figure 112.1 (`true` = `B`). -/
def b114Bos (i : Fin 2) (z : Bool × Bool) : ℤ :=
  if z.1 = z.2 then (if z.1 = decide (i = 0) then 3 else 1) else 0

/-- The outcome of a pair of reduced strategies in the game of Exercise 114.1. Player 1 burns
(`b₁`), then plays `x₀` in BoS if player 2 did not burn and `x₁` if he did; player 2 burns
`c₀` after `0` and `c₁` after `D`, and plays `y₀` in BoS after `0` and `y₁` after `D` (player 1's
strategies are reduced over her unreached first move, player 2's over his unreached burning
decision). The outcome is (player 1 burns, player 2 burns, BoS profile). -/
def b114Outcome (b₁ x₀ x₁ c₀ c₁ y₀ y₁ : Bool) : Bool × Bool × (Bool × Bool) :=
  (b₁, (if b₁ then c₁ else c₀),
    ((if (if b₁ then c₁ else c₀) then x₁ else x₀), (if b₁ then y₁ else y₀)))

/-- The payoffs of an outcome of Exercise 114.1: BoS payoffs, minus one for a player who burned
a dollar. -/
def b114Pay (i : Fin 2) (o : Bool × Bool × (Bool × Bool)) : ℤ :=
  b114Bos i o.2.2 - (if i = 0 then (if o.1 then 1 else 0) else (if o.2.1 then 1 else 0))

/-- The row of player 1's reduced strategy `(b₁, x₀, x₁)` (`8` rows). -/
def b114Row (b₁ x₀ x₁ : Bool) : Fin 8 :=
  (if b₁ then 4 else 0) + (if x₀ then 0 else 2) + (if x₁ then 0 else 1)

/-- The column of player 2's reduced strategy `(c₀, c₁, y₀, y₁)` (`16` columns). -/
def b114Col (c₀ c₁ y₀ y₁ : Bool) : Fin 16 :=
  (if c₀ then 8 else 0) + (if c₁ then 4 else 0) + (if y₀ then 0 else 2) + (if y₁ then 0 else 1)

/-- Player 1's payoffs in the `8 × 16` reduced strategic form of Exercise 114.1. -/
def b114U₁ : Fin 8 → Fin 16 → ℤ :=
  ![![3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0],
    ![3, 3, 0, 0, 3, 3, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 1, 1, 0, 0, 1, 1, 3, 3, 0, 0, 3, 3, 0, 0],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![2, -1, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1],
    ![2, -1, 2, -1, -1, 0, -1, 0, 2, -1, 2, -1, -1, 0, -1, 0],
    ![-1, 0, -1, 0, 2, -1, 2, -1, -1, 0, -1, 0, 2, -1, 2, -1],
    ![-1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0]]

/-- Player 2's payoffs in the `8 × 16` reduced strategic form of Exercise 114.1. -/
def b114U₂ : Fin 8 → Fin 16 → ℤ :=
  ![![1, 1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1],
    ![1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 2, 2, -1, -1, 2, 2],
    ![0, 0, 3, 3, 0, 0, 3, 3, 0, 0, -1, -1, 0, 0, -1, -1],
    ![0, 0, 3, 3, 0, 0, 3, 3, -1, -1, 2, 2, -1, -1, 2, 2],
    ![1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1],
    ![1, 0, 1, 0, -1, 2, -1, 2, 1, 0, 1, 0, -1, 2, -1, 2],
    ![0, 3, 0, 3, 0, -1, 0, -1, 0, 3, 0, 3, 0, -1, 0, -1],
    ![0, 3, 0, 3, -1, 2, -1, 2, 0, 3, 0, 3, -1, 2, -1, 2]]

/-- The reduced strategic form of Exercise 114.1: the payoffs of the outcome of every pair of
reduced strategies are the entries of `b114U₁`, `b114U₂`. -/
theorem exercise_114_1_table (b₁ x₀ x₁ c₀ c₁ y₀ y₁ : Bool) :
    b114Pay 0 (b114Outcome b₁ x₀ x₁ c₀ c₁ y₀ y₁) = b114U₁ (b114Row b₁ x₀ x₁) (b114Col c₀ c₁ y₀ y₁) ∧
    b114Pay 1 (b114Outcome b₁ x₀ x₁ c₀ c₁ y₀ y₁) =
      b114U₂ (b114Row b₁ x₀ x₁) (b114Col c₀ c₁ y₀ y₁) := by
  revert b₁ x₀ x₁ c₀ c₁ y₀ y₁
  decide

set_option maxRecDepth 20000 in
/-- **Exercise 114.1** (O&R, p. 114), first part. When player 1 may burn a dollar, then player 2
(having observed her choice) may burn a dollar, and then they play BoS, O&R's iterated
elimination of weakly dominated actions in the `8 × 16` reduced strategic form can proceed in
five stages (each removing actions weakly dominated by remaining pure strategies) to
`{(0, S, S)} × {(0, 1, S, S)}` (player 1 does not burn and plays `S`; player 2 does not burn
after `0` and plays `S`), which survives. Every profile remaining has the outcome "nobody burns,
then `(S, S)`", with payoffs `(1, 3)`. (Every order ends with this outcome:
`exercise_114_1_1_every_order_outcome` in `IteratedDominanceOrders`.) -/
theorem exercise_114_1_1 :
    SurvivesIEWDAFamily (iwdGame b114U₁ b114U₂) (iwdFam ({3}, {7})) ∧
    (∀ b₁ x₀ x₁ c₀ c₁ y₀ y₁, b114Row b₁ x₀ x₁ = 3 → b114Col c₀ c₁ y₀ y₁ = 7 →
      b114Outcome b₁ x₀ x₁ c₀ c₁ y₀ y₁ = (false, false, (false, false))) ∧
    b114Pay 0 (false, false, (false, false)) = 1 ∧ b114Pay 1 (false, false, (false, false)) = 3
    := by
  refine ⟨iwd_survives_of_path _ _ [(Finset.univ, Finset.univ),
      ({0, 1, 2, 3, 4, 5, 6}, {0, 1, 2, 3, 5, 7, 10, 11, 15}),
      ({1, 3, 5}, {0, 1, 2, 3, 5, 7, 10, 11, 15}), ({1, 3, 5}, {7, 15}), ({3}, {7, 15})] _ rfl
      (by decide) (fun _ _ => 1) (fun _ _ => 1) (by decide) (by decide), ?_, by decide, by decide⟩
  intro b₁ x₀ x₁ c₀ c₁ y₀ y₁
  revert b₁ x₀ x₁ c₀ c₁ y₀ y₁
  decide

/-- **Exercise 114.1** (O&R, p. 114), second part: the comparison. In Example 111.1 the
surviving outcome `(0, (B, B))` gives player 1 her highest payoff (`3`) among all outcomes; in
the game in which both players may burn, the surviving outcome (nobody burns, `(S, S)`) gives
player 2 his highest payoff (`3`) among all outcomes: the advantage passes to the player who
moves last before BoS. -/
theorem exercise_114_1_2 :
    (∀ a b, burnU₁ a b ≤ burnU₁ 0 0) ∧ burnU₁ 0 0 = 3 ∧
    (∀ a b, b114U₂ a b ≤ b114U₂ 3 7) ∧ b114U₂ 3 7 = 3 ∧
    (∀ o, b114Pay 1 o ≤ b114Pay 1 (false, false, (false, false))) ∧
    b114Pay 0 (false, false, (false, false)) < b114Pay 0 (false, false, (true, true)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  rintro ⟨b₁, b₂, z₁, z₂⟩
  revert b₁ b₂ z₁ z₂
  decide

end OR.PerfectInformation
