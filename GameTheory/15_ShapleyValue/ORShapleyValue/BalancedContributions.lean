/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORShapleyValue.Basic

/-!
# Balanced contributions characterise the Shapley value (O&R, §14.4.1, pp. 291–292)

**Proposition 291.3**: the unique value with the balanced contributions property is the Shapley
value.

* Uniqueness (`proposition_291_3_unique`), by induction on `|N|` with efficiency, as in the book:
  two values with balanced contributions agree on the players of every game. (Values are maps
  on all games `TUGame U → U → ℝ`; off `N` they are unconstrained, so agreement is stated for
  `i ∈ N`.)
* The Shapley value has balanced contributions (`proposition_291_3_shapley`), directly from the
  book's identities: the split of the subset formula (claim 14.4 j), the subset formula in the
  two subgames (claim 14.4 k), and `Δᵢ(S) − Δⱼ(S) = Δᵢ(S ∪ {j}) − Δⱼ(S ∪ {i})`,
  `α_S + β_S = γ_S` (claim 14.4 l).
* `proposition_291_3`: a map is a value with balanced contributions iff it agrees with `φ` on the
  players of every game.
* Claim 14.4 m (balanced contributions link a game only with its subgames): two maps that are
  efficient and have balanced contributions on the subgames of one game `⟨N, v⟩` agree on
  `⟨N, v⟩` (`claim_14_4_m`). This is obtained through a bridge to MWG 18's
  `IsEgalitarianSolution` (`isEgalitarianSolution_bcFamily`) and `egalitarian_unique`.
* Bridge to MWG 18's Shapley family: `φᵢ(S, v^S) = shapleyFamily (v') S' k` and
  `= Sh_k(v'_{S'})`, where MWG's subgame keeps all players and makes outsiders dummies
  (`v'_{S'}(T) = v'(T ∩ S')`), unlike O&R's subgame, which removes them
  (`shapley_subgame_eq_shapleyFamily`, `shapley_subgame_eq_mwg_subgame`).
-/

namespace OR.ShapleyValue

universe u

open OR.Core

variable {U : Type u} [DecidableEq U]

/-! ### The coefficients of the proof (O&R, p. 292) -/

/-- `α_S = |S|!(|N| − |S| − 1)!/|N|!` with `n = |N|`, `s = |S|` (O&R, p. 292). -/
noncomputable def bcAlpha (n s : ℕ) : ℝ :=
  (s.factorial : ℝ) * ((n - s - 1).factorial : ℝ) / (n.factorial : ℝ)

/-- `β_S = (|S| + 1)!(|N| − |S| − 2)!/|N|!` with `n = |N|`, `s = |S|` (O&R, p. 292). -/
noncomputable def bcBeta (n s : ℕ) : ℝ :=
  ((s + 1).factorial : ℝ) * ((n - s - 2).factorial : ℝ) / (n.factorial : ℝ)

/-- `γ_S = |S|!(|N| − |S| − 2)!/(|N| − 1)!` with `n = |N|`, `s = |S|` (O&R, p. 292). -/
noncomputable def bcGamma (n s : ℕ) : ℝ :=
  (s.factorial : ℝ) * ((n - s - 2).factorial : ℝ) / ((n - 1).factorial : ℝ)

/-! ### Claims 14.4 j–l -/

/-- Splitting the subsets of `N ∖ {i}` according to whether they contain `j`. -/
theorem bc_sum_powerset_erase_split (N : Finset U) {i j : U} (hj : j ∈ N) (hij : i ≠ j)
    (f : Finset U → ℝ) :
    ∑ T ∈ (N.erase i).powerset, f T =
      ∑ S ∈ ((N.erase i).erase j).powerset, (f S + f (insert j S)) := by
  have hj' : j ∈ N.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
  conv_lhs => rw [← Finset.insert_erase hj']
  rw [Finset.sum_powerset_insert (Finset.notMem_erase j _), Finset.sum_add_distrib]

/-- The subset formula for `φᵢ(N, v)` with the subsets of `N ∖ {i}` split by `j`:
`φᵢ = ∑_{S ⊆ N∖{i,j}} α_S Δᵢ(S) + β_S Δᵢ(S ∪ {j})`. -/
theorem shapley_eq_sum_split (G : TUGame U) {i j : U} (hi : i ∈ G.N) (hj : j ∈ G.N)
    (hij : i ≠ j) :
    shapley G i = ∑ S ∈ ((G.N.erase i).erase j).powerset,
      (bcAlpha G.N.card S.card * margContrib G S i +
        bcBeta G.N.card S.card * margContrib G (insert j S) i) := by
  rw [shapley_eq_sum_subsets G hi, bc_sum_powerset_erase_split G.N hj hij]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hjS : j ∉ S := fun h => (Finset.notMem_erase j _) (Finset.mem_powerset.1 hS h)
  have e : G.N.card - (S.card + 1) - 1 = G.N.card - S.card - 2 := by omega
  rw [Finset.card_insert_of_notMem hjS, e]
  rfl

/-- **Claim** (O&R, §14.4.1, p. 292). `φᵢ(N, v) − φⱼ(N, v) = ∑_{S ⊆ N∖{i,j}} α_S[Δᵢ(S) − Δⱼ(S)]
+ β_S[Δᵢ(S ∪ {j}) − Δⱼ(S ∪ {i})]` for `i, j ∈ N` (for `i = j` both sides are `0`). -/
theorem claim_14_4_j (G : TUGame U) {i j : U} (hi : i ∈ G.N) (hj : j ∈ G.N) :
    shapley G i - shapley G j = ∑ S ∈ ((G.N.erase i).erase j).powerset,
      (bcAlpha G.N.card S.card * (margContrib G S i - margContrib G S j) +
        bcBeta G.N.card S.card *
          (margContrib G (insert j S) i - margContrib G (insert i S) j)) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  have e : (G.N.erase j).erase i = (G.N.erase i).erase j := Finset.erase_right_comm
  rw [shapley_eq_sum_split G hi hj hij, shapley_eq_sum_split G hj hi (Ne.symm hij), e,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- **Claim** (O&R, §14.4.1, p. 292). `φᵢ(N∖{j}, v^{N∖{j}}) − φⱼ(N∖{i}, v^{N∖{i}}) =
∑_{S ⊆ N∖{i,j}} γ_S[Δᵢ(S) − Δⱼ(S)]` for `i, j ∈ N` (for `i = j` both sides are `0`). -/
theorem claim_14_4_k (G : TUGame U) {i j : U} (hi : i ∈ G.N) (hj : j ∈ G.N) :
    shapley (subgame G (G.N.erase j)) i - shapley (subgame G (G.N.erase i)) j =
      ∑ S ∈ ((G.N.erase i).erase j).powerset,
        bcGamma G.N.card S.card * (margContrib G S i - margContrib G S j) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  have hi' : i ∈ (subgame G (G.N.erase j)).N := Finset.mem_erase.2 ⟨hij, hi⟩
  have hj' : j ∈ (subgame G (G.N.erase i)).N := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
  rw [shapley_eq_sum_subsets _ hi', shapley_eq_sum_subsets _ hj']
  simp only [subgame_N, Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hj]
  have e : (G.N.erase j).erase i = (G.N.erase i).erase j := Finset.erase_right_comm
  rw [e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h2 : G.N.card - 1 - S.card - 1 = G.N.card - S.card - 2 := by omega
  simp only [margContrib, subgame_v, h2, bcGamma]
  ring

/-- **Claim** (O&R, §14.4.1, p. 292), first part. `Δᵢ(S) − Δⱼ(S) = Δᵢ(S ∪ {j}) − Δⱼ(S ∪ {i})`
(both are `v(S ∪ {i}) − v(S ∪ {j})`). -/
theorem claim_14_4_l_delta (G : TUGame U) (S : Finset U) (i j : U) :
    margContrib G S i - margContrib G S j =
      margContrib G (insert j S) i - margContrib G (insert i S) j := by
  simp only [margContrib]
  rw [Finset.insert_comm i j S]
  ring

/-- **Claim** (O&R, §14.4.1, p. 292), second part. `α_S + β_S = γ_S` whenever
`|S| ≤ |N| − 2`. -/
theorem claim_14_4_l_coef {n s : ℕ} (h : s + 2 ≤ n) : bcAlpha n s + bcBeta n s = bcGamma n s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = s + m + 2 := ⟨n - s - 2, by omega⟩
  have e1 : s + m + 2 - s - 1 = m + 1 := by omega
  have e2 : s + m + 2 - s - 2 = m := by omega
  have e3 : s + m + 2 - 1 = s + m + 1 := by omega
  have f1 : (s + m + 2).factorial = (s + m + 2) * (s + m + 1).factorial :=
    Nat.factorial_succ (s + m + 1)
  have f2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have f3 : (s + 1).factorial = (s + 1) * s.factorial := Nat.factorial_succ s
  simp only [bcAlpha, bcBeta, bcGamma, e1, e2, e3, f1, f2, f3]
  have hs : (s.factorial : ℝ) ≠ 0 := by positivity
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hsm : ((s + m + 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Claim** (O&R, §14.4.1, p. 292). For `i ≠ j` in `N` and `S ⊆ N ∖ {i, j}`:
`Δᵢ(S) − Δⱼ(S) = Δᵢ(S ∪ {j}) − Δⱼ(S ∪ {i})` and `α_S + β_S = γ_S`. -/
theorem claim_14_4_l (G : TUGame U) {i j : U} (hi : i ∈ G.N) (hj : j ∈ G.N) (hij : i ≠ j)
    {S : Finset U} (hS : S ⊆ (G.N.erase i).erase j) :
    margContrib G S i - margContrib G S j =
        margContrib G (insert j S) i - margContrib G (insert i S) j ∧
      bcAlpha G.N.card S.card + bcBeta G.N.card S.card = bcGamma G.N.card S.card := by
  refine ⟨claim_14_4_l_delta G S i j, claim_14_4_l_coef ?_⟩
  have hj' : j ∈ G.N.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
  have h1 := Finset.card_le_card hS
  rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi] at h1
  have h2 : 0 < (G.N.erase i).card := Finset.card_pos.2 ⟨j, hj'⟩
  rw [Finset.card_erase_of_mem hi] at h2
  omega

/-! ### Proposition 291.3 -/

/-- **Proposition 291.3** (O&R, p. 291), existence part: the Shapley value has the balanced
contributions property. -/
theorem proposition_291_3_shapley : HasBalancedContributions (shapley (U := U)) := by
  intro G i hi j hj
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hJ := claim_14_4_j G hi hj
  have hK := claim_14_4_k G hi hj
  have hsum : ∑ S ∈ ((G.N.erase i).erase j).powerset,
      (bcAlpha G.N.card S.card * (margContrib G S i - margContrib G S j) +
        bcBeta G.N.card S.card *
          (margContrib G (insert j S) i - margContrib G (insert i S) j)) =
      ∑ S ∈ ((G.N.erase i).erase j).powerset,
        bcGamma G.N.card S.card * (margContrib G S i - margContrib G S j) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨hd, hc⟩ := claim_14_4_l G hi hj hij (Finset.mem_powerset.1 hS)
    rw [← hd, ← hc]
    ring
  rw [hsum, ← hK] at hJ
  linarith

/-- **Proposition 291.3** (O&R, p. 291), uniqueness part, by induction on the number of players
as in the book: two values with balanced contributions assign the same payoff to every player
of every game. -/
theorem proposition_291_3_unique {ψ ψ' : TUGame U → U → ℝ} (hψ : IsValue ψ)
    (hψ' : IsValue ψ') (hbc : HasBalancedContributions ψ)
    (hbc' : HasBalancedContributions ψ') :
    ∀ G : TUGame U, ∀ i ∈ G.N, ψ G i = ψ' G i := by
  suffices h : ∀ n, ∀ G : TUGame U, G.N.card = n → ∀ i ∈ G.N, ψ G i = ψ' G i from
    fun G => h _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn i hi
  have hpos : 0 < G.N.card := Finset.card_pos.2 ⟨i, hi⟩
  have hd : ∀ j ∈ G.N, ψ G j - ψ' G j = ψ G i - ψ' G i := by
    intro j hj
    rcases eq_or_ne i j with rfl | hij
    · rfl
    have h1 := hbc G i hi j hj
    have h2 := hbc' G i hi j hj
    have hc1 : (subgame G (G.N.erase j)).N.card < n := by
      rw [subgame_N, Finset.card_erase_of_mem hj, ← hn]
      omega
    have hc2 : (subgame G (G.N.erase i)).N.card < n := by
      rw [subgame_N, Finset.card_erase_of_mem hi, ← hn]
      omega
    have e1 := ih _ hc1 _ rfl i (Finset.mem_erase.2 ⟨hij, hi⟩)
    have e2 := ih _ hc2 _ rfl j (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩)
    linarith
  have hsum : ∑ j ∈ G.N, (ψ G j - ψ' G j) = 0 := by
    rw [Finset.sum_sub_distrib, hψ G, hψ' G, sub_self]
  rw [Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul] at hsum
  have hne : (G.N.card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have := (mul_eq_zero.1 hsum).resolve_left hne
  linarith

/-- **Proposition 291.3** (O&R, p. 291). A map from games to payoff profiles is a value with
the balanced contributions property iff it coincides with the Shapley value on the players of
every game. -/
theorem proposition_291_3 (ψ : TUGame U → U → ℝ) :
    (IsValue ψ ∧ HasBalancedContributions ψ) ↔
      ∀ G : TUGame U, ∀ i ∈ G.N, ψ G i = shapley G i := by
  constructor
  · rintro ⟨hψ, hbc⟩
    exact proposition_291_3_unique hψ shapley_isValue hbc proposition_291_3_shapley
  · intro h
    refine ⟨fun G => ?_, fun G i hi j hj => ?_⟩
    · rw [Finset.sum_congr rfl (h G)]
      exact shapley_efficient G
    · rcases eq_or_ne i j with rfl | hij
      · rfl
      rw [h G i hi, h G j hj, h _ i (Finset.mem_erase.2 ⟨hij, hi⟩),
        h _ j (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩)]
      exact proposition_291_3_shapley G i hi j hj

/-- **Proposition 291.3** (O&R, p. 291), in "unique value" form: there is a value with balanced
contributions, and any two such values agree on the players of every game. -/
theorem proposition_291_3_existsUnique :
    (IsValue (shapley (U := U)) ∧ HasBalancedContributions (shapley (U := U))) ∧
      ∀ ψ ψ' : TUGame U → U → ℝ, IsValue ψ → HasBalancedContributions ψ → IsValue ψ' →
        HasBalancedContributions ψ' → ∀ G : TUGame U, ∀ i ∈ G.N, ψ G i = ψ' G i :=
  ⟨⟨shapley_isValue, proposition_291_3_shapley⟩,
    fun _ _ hψ hbc hψ' hbc' => proposition_291_3_unique hψ hψ' hbc hbc'⟩

/-! ### Claim 14.4 m: subgames of one game, and the bridge to MWG 18 -/

omit [DecidableEq U] in
/-- A subgame of a subgame is a subgame. -/
theorem subgame_subgame (G : TUGame U) (S T : Finset U) :
    subgame (subgame G S) T = subgame G T := rfl

omit [DecidableEq U] in
/-- The subgame on the whole player set is the game. -/
theorem subgame_self (G : TUGame U) : subgame G G.N = G := rfl

/-- Efficiency on the subgames of `⟨N, v⟩`: `∑_{i∈S} ψᵢ(S, v^S) = v(S)` for every `S ⊆ N`. -/
def IsValueOnSubgames (ψ : TUGame U → U → ℝ) (G : TUGame U) : Prop :=
  ∀ S ⊆ G.N, ∑ i ∈ S, ψ (subgame G S) i = G.v S

/-- Balanced contributions on the subgames of `⟨N, v⟩`. -/
def BalancedContributionsOnSubgames (ψ : TUGame U → U → ℝ) (G : TUGame U) : Prop :=
  ∀ S ⊆ G.N, BalancedContributionsAt ψ (subgame G S)

omit [DecidableEq U] in
/-- A value is efficient on the subgames of every game. -/
theorem IsValue.onSubgames {ψ : TUGame U → U → ℝ} (hψ : IsValue ψ) (G : TUGame U) :
    IsValueOnSubgames ψ G :=
  fun S _ => hψ (subgame G S)

/-- Balanced contributions on all games give balanced contributions on the subgames. -/
theorem HasBalancedContributions.onSubgames {ψ : TUGame U → U → ℝ}
    (h : HasBalancedContributions ψ) (G : TUGame U) : BalancedContributionsOnSubgames ψ G :=
  fun S _ => h (subgame G S)

/-- The payoffs a map `ψ` assigns to the subgames of `G`, relabelled for MWG 18:
`S ↦ k ↦ ψ_{ℓ(k)}(ℓ(S), v^{ℓ(S)})` with `ℓ` the labelling of `N` by `Fin |N|`. -/
noncomputable def bcFamily (ψ : TUGame U → U → ℝ) (G : TUGame U) :
    Finset (Fin G.N.card) → Fin G.N.card → ℝ :=
  fun S k => ψ (subgame G (S.map (labelEmb G.N))) (labelEmb G.N k)

/-- **Bridge** (O&R Definition 291.1 ↔ MWG 18.AA). A map that is efficient and has balanced
contributions on the subgames of `⟨N, v⟩` gives, relabelled, an egalitarian solution
(MWG's `IsEgalitarianSolution`) of the relabelled game. -/
theorem isEgalitarianSolution_bcFamily {ψ : TUGame U → U → ℝ} {G : TUGame U}
    (hv : IsValueOnSubgames ψ G) (hbc : BalancedContributionsOnSubgames ψ G) :
    MWG.CoreFoundations.IsEgalitarianSolution G.toMWG (bcFamily ψ G) := by
  refine ⟨fun S k hk h hh => ?_, fun S _ => ?_⟩
  · have := hbc _ (map_labelEmb_subset G.N S) (labelEmb G.N k) (Finset.mem_map_of_mem _ hk)
      (labelEmb G.N h) (Finset.mem_map_of_mem _ hh)
    simp only [subgame_subgame, subgame_N] at this
    simp only [bcFamily, Finset.map_erase]
    exact this
  · simp only [bcFamily, TUGame.toMWG]
    rw [← Finset.sum_map S (labelEmb G.N) (fun x => ψ (subgame G (S.map (labelEmb G.N))) x)]
    exact hv _ (map_labelEmb_subset G.N S)

/-- **Claim** (O&R, §14.4.1, p. 292). The balanced contributions property links a game only with
its subgames: two maps that are efficient and have balanced contributions on the subgames of
`⟨N, v⟩` agree on `⟨N, v⟩` (via MWG 18's `egalitarian_unique`). -/
theorem claim_14_4_m {ψ ψ' : TUGame U → U → ℝ} {G : TUGame U} (hv : IsValueOnSubgames ψ G)
    (hbc : BalancedContributionsOnSubgames ψ G) (hv' : IsValueOnSubgames ψ' G)
    (hbc' : BalancedContributionsOnSubgames ψ' G) : ∀ i ∈ G.N, ψ G i = ψ' G i := by
  intro i hi
  have h := MWG.CoreFoundations.egalitarian_unique (isEgalitarianSolution_bcFamily hv hbc)
    (isEgalitarianSolution_bcFamily hv' hbc') Finset.univ (G.N.equivFin ⟨i, hi⟩)
    (Finset.mem_univ _)
  simp only [bcFamily, univ_map_labelEmb, labelEmb_apply, Equiv.symm_apply_apply,
    subgame_self] at h
  exact h

/-- **Claim** (O&R, §14.4.1, p. 292), Shapley form: a map that is efficient and has balanced
contributions on the subgames of `⟨N, v⟩` gives the Shapley value of `⟨N, v⟩`. -/
theorem claim_14_4_m_shapley {ψ : TUGame U → U → ℝ} {G : TUGame U} (hv : IsValueOnSubgames ψ G)
    (hbc : BalancedContributionsOnSubgames ψ G) : ∀ i ∈ G.N, ψ G i = shapley G i :=
  claim_14_4_m hv hbc (shapley_isValue.onSubgames G) (proposition_291_3_shapley.onSubgames G)

/-- **Bridge** (O&R ↔ MWG 18.AA). The relabelled family of Shapley values of the O&R subgames
of `⟨N, v⟩` is an egalitarian solution of the relabelled game. -/
theorem shapley_bcFamily_isEgalitarian (G : TUGame U) :
    MWG.CoreFoundations.IsEgalitarianSolution G.toMWG (bcFamily shapley G) :=
  isEgalitarianSolution_bcFamily (shapley_isValue.onSubgames G)
    (proposition_291_3_shapley.onSubgames G)

/-- **Bridge** (O&R ↔ MWG 18.AA). The Shapley value of the O&R subgame `⟨S, v^S⟩` is MWG 18's
`shapleyFamily` of the relabelled game at the relabelled coalition. -/
theorem shapley_subgame_eq_shapleyFamily (G : TUGame U) (S : Finset (Fin G.N.card))
    {k : Fin G.N.card} (hk : k ∈ S) :
    shapley (subgame G (S.map (labelEmb G.N))) (labelEmb G.N k) =
      MWG.CoreFoundations.shapleyFamily G.toMWG S k :=
  MWG.CoreFoundations.egalitarian_unique (shapley_bcFamily_isEgalitarian G)
    (MWG.CoreFoundations.shapleyFamily_isEgalitarian _ (toMWG_empty G)) S k hk

/-- **Bridge** (O&R subgame ↔ MWG 18 subgame). O&R's subgame `⟨S, v^S⟩` removes the players
outside `S`; MWG 18's `subgame v S` keeps them as dummies (`T ↦ v(T ∩ S)`). The two give the
same Shapley value to the members of `S`. -/
theorem shapley_subgame_eq_mwg_subgame (G : TUGame U) (S : Finset (Fin G.N.card))
    {k : Fin G.N.card} (hk : k ∈ S) :
    shapley (subgame G (S.map (labelEmb G.N))) (labelEmb G.N k) =
      MWG.WelfareBargaining.shapley (MWG.CoreFoundations.subgame G.toMWG S) k := by
  rw [shapley_subgame_eq_shapleyFamily G S hk,
    MWG.CoreFoundations.shapley_subgame _ (toMWG_empty G)]

end OR.ShapleyValue
