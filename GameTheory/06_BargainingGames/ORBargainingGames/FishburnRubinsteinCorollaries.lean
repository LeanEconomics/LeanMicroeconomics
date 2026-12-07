/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORBargainingGames.FishburnRubinsteinRep
import ORBargainingGames.SplitThePie

/-!
# Corollaries of Fishburn and Rubinstein's representation theorem (O&R §7.2-7.3, pp. 119-125)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, §7.2 (claim 7.2.f, p. 119,
Example 120.1, p. 120) and §7.3.1 (pp. 122-125). The representation theorem itself (corrected:
under full stationarity, or when `D ∼ᵢ (x₀, 0)` for some agreement) is in
`ORBargainingGames.FishburnRubinstein` and `ORBargainingGames.FishburnRubinsteinRep`; this module
draws the consequences that earlier modules took as hypotheses.

* `claim_7_2_f_of_isFullyStationary` and `claim_7_2_f_corrected`: for every `δ ∈ (0, 1)` a
  continuous `u ≥ 0` with `δᵗ u(x)` (and `D ↦ 0`) representing `≿ᵢ`, on a compact connected
  separable first countable `X`; `claim_7_2_f_corrected_euclidean` for the book's `X`, a compact
  connected subset of a Euclidean space `ι → ℝ`.
* A common `δ` for both players (`exists_commonRep_of_indifferent_disagreement`,
  `exists_commonRep_of_assumptionA2`), the standing hypotheses of Proposition 122.1 without a
  representation hypothesis (`exists_rubinsteinHyp_of_assumptions`), and Proposition 122.1 and
  claim 7.3.s stated without it (`proposition_122_1_of_topology`, `claim_7_3_s_of_topology`).
* Example 120.1: every split-the-pie preference is `δᵗ w(xᵢ)` for every `δ ∈ (0, 1)`
  (`example_120_1_exists`, `example_120_1_eq`), and every split-the-pie game is a
  `splitThePieGame` for every pair of discount factors (`example_120_1_game`); split-the-pie
  results without a representation hypothesis (`splitThePie_exists_rubinsteinHyp`,
  `splitThePie_spe_iff_of_isSplitThePiePref`).
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation

variable {X : Type*} [TopologicalSpace X]

/-! ### Claim 7.2.f, corrected (p. 119) -/

/-- **Claim 7.2.f**, full-stationarity correction (O&R, §7.2, p. 119; the theorem of Fishburn
and Rubinstein). If `X` is compact, connected, separable and first countable and `≿ᵢ` satisfies
C1-C4 and Fishburn and Rubinstein's stationarity (`IsFullyStationary`), then for every `δ ∈ (0, 1)`
there is a continuous `u ≥ 0` with `δᵗ u(x)` representing `≿ᵢ` (with `D` valued `0`). -/
theorem claim_7_2_f_of_isFullyStationary [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X]
    {r : Option (X × ℕ) → Option (X × ℕ) → Prop} (hb : IsBargainingPref r)
    (hfs : IsFullyStationary r) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧
      IsDiscountedRepD δ u r ∧ IsDiscountedRep δ u r := by
  intro δ hδ0 hδ1
  obtain ⟨u, hu, hu0, hr⟩ := exists_isDiscountedRepD_of_isFullyStationary hb hfs hδ0 hδ1
  exact ⟨u, hu, hu0, hr, hr.isDiscountedRep⟩

/-- **Claim 7.2.f**, corrected (O&R, §7.2, p. 119; Fishburn and Rubinstein's theorem). If `X` is
compact, connected, separable and first countable, `≿ᵢ` satisfies C1-C4, and `D ∼ᵢ (x₀, 0)` for
some agreement `x₀` (Fishburn and Rubinstein's condition; it holds under A2 and in split-the-pie),
then for every `δ ∈ (0, 1)` there is a continuous `u ≥ 0` with `δᵗ u(x)` representing `≿ᵢ` (with
`D` valued `0`). Without such a condition the printed claim is false
(`claim_7_2_f_printed_false`). -/
theorem claim_7_2_f_corrected [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X]
    {r : Option (X × ℕ) → Option (X × ℕ) → Prop} (hb : IsBargainingPref r) {x₀ : X}
    (hx₀ : Indifferent r none (some (x₀, 0))) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧
      IsDiscountedRepD δ u r ∧ IsDiscountedRep δ u r :=
  claim_7_2_f_of_isFullyStationary hb (isFullyStationary_of_indifferent_disagreement hb hx₀)

/-- **Claim 7.2.f**, corrected, for the book's set of agreements (O&R, §7.2, p. 119): `X` a
compact connected subset of a Euclidean space `ι → ℝ` (`ι` finite), with the subspace topology,
and `D ∼ᵢ (x₀, 0)` for some agreement `x₀`. -/
theorem claim_7_2_f_corrected_euclidean {ι : Type*} [Finite ι] {S : Set (ι → ℝ)}
    (hS : IsCompact S) (hSc : IsConnected S) {r : Option (S × ℕ) → Option (S × ℕ) → Prop}
    (hb : IsBargainingPref r) {x₀ : S} (hx₀ : Indifferent r none (some (x₀, 0))) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ u : S → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧
      IsDiscountedRepD δ u r ∧ IsDiscountedRep δ u r := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hSc
  exact claim_7_2_f_corrected hb hx₀

/-- **Claim 7.2.f**, full-stationarity correction, for the book's set of agreements (O&R, §7.2,
p. 119): `X` a compact connected subset of a Euclidean space `ι → ℝ` (`ι` finite). -/
theorem claim_7_2_f_of_isFullyStationary_euclidean {ι : Type*} [Finite ι] {S : Set (ι → ℝ)}
    (hS : IsCompact S) (hSc : IsConnected S) {r : Option (S × ℕ) → Option (S × ℕ) → Prop}
    (hb : IsBargainingPref r) (hfs : IsFullyStationary r) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ u : S → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧
      IsDiscountedRepD δ u r ∧ IsDiscountedRep δ u r := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hSc
  exact claim_7_2_f_of_isFullyStationary hb hfs

/-! ### A common discount factor for both players (pp. 119, 122-123) -/

/-- A common discount factor (O&R, §7.2, p. 119, and the choice on p. 123): if each player has
an agreement `x₀ⁱ` with `D ∼ᵢ (x₀ⁱ, 0)`, then for every `δ ∈ (0, 1)` both preferences are
represented by `δᵗ uᵢ(x)` (with `D` valued `0`), `uᵢ` continuous and nonnegative. -/
theorem exists_commonRep_of_indifferent_disagreement [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] (G : AlternatingOffersGame X)
    (hz : ∀ i, ∃ x₀ : X, Indifferent (G.pref i) none (some (x₀, 0))) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ u : Fin 2 → X → ℝ, (∀ i, Continuous (u i)) ∧ (∀ i x, 0 ≤ u i x) ∧
      ∀ i, IsDiscountedRepD δ (u i) (G.pref i) := by
  choose x₀ hx₀ using hz
  choose u hu using fun i => claim_7_2_f_corrected (G.isBargainingPref i) (hx₀ i) δ hδ0 hδ1
  exact ⟨u, fun i => (hu i).1, fun i => (hu i).2.1, fun i => (hu i).2.2.1⟩

/-- Under assumption A2 (O&R, §7.3.1, p. 122) each player `j` has an agreement indifferent to
disagreement: `(bⁱ, 0) ∼ⱼ D` for `i ≠ j`. -/
theorem AssumptionA2.exists_indifferent_disagreement {G : AlternatingOffersGame X}
    (hA2 : AssumptionA2 G) (j : Fin 2) : ∃ x₀ : X, Indifferent (G.pref j) none (some (x₀, 0)) := by
  rcases fin_two_cases j with rfl | rfl
  · obtain ⟨b, -, hb⟩ := hA2 1
    exact ⟨b, (hb 0 (by decide)).2.2, (hb 0 (by decide)).2.1⟩
  · obtain ⟨b, -, hb⟩ := hA2 0
    exact ⟨b, (hb 1 (by decide)).2.2, (hb 1 (by decide)).2.1⟩

/-- A common discount factor under A2 (O&R, pp. 119, 122-123): for every `δ ∈ (0, 1)` both
players' preferences are represented by `δᵗ uᵢ(x)` (with `D` valued `0`), `uᵢ` continuous and
nonnegative, on a compact connected separable first countable `X`. -/
theorem exists_commonRep_of_assumptionA2 [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] {G : AlternatingOffersGame X}
    (hA2 : AssumptionA2 G) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ u : Fin 2 → X → ℝ, (∀ i, Continuous (u i)) ∧ (∀ i x, 0 ≤ u i x) ∧
      ∀ i, IsDiscountedRepD δ (u i) (G.pref i) :=
  exists_commonRep_of_indifferent_disagreement G hA2.exists_indifferent_disagreement hδ0 hδ1

/-- The standing hypotheses of the proof of Proposition 122.1 (O&R, pp. 122-123) follow from
A2, A3 and the frontier hypothesis alone on a compact connected separable first countable `X`:
the representation `δᵗ uᵢ` is supplied by Fishburn and Rubinstein's theorem, for every `δ`. -/
theorem exists_rubinsteinHyp_of_assumptions [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] {G : AlternatingOffersGame X}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G)
    (hFA : FrontierAttains G) : ∃ u b, RubinsteinHyp G δ u b := by
  obtain ⟨u, hc, -, hr⟩ := exists_commonRep_of_assumptionA2 hA2 hδ0 hδ1
  obtain ⟨b, H⟩ := rubinsteinHyp_of_assumptions hδ0 hδ1 hr hc hA2 hA3 hFA
  exact ⟨u, b, H⟩

/-- **Proposition 122.1** (O&R, p. 122) without a representation hypothesis: on a compact
connected separable first countable `X` with two distinct agreements, A2-A4 and the frontier
hypothesis give the conclusions of `proposition_122_1` (the representation `δᵗ uᵢ` the book's
proof uses is supplied by Fishburn and Rubinstein's theorem, `exists_commonRep_of_assumptionA2`). -/
theorem proposition_122_1_of_topology [Nontrivial X] [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] {G : AlternatingOffersGame X}
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) {xstar ystar : X} (hp : IsRubinsteinPair G xstar ystar) :
    G.toExtensiveGame.IsSubgamePerfect (rubinsteinProfile G xstar ystar) ∧
    ∀ s : Profile (altOffersForm X).Strategy, G.toExtensiveGame.IsSubgamePerfect s →
      ∀ xs : List X,
        (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs xstar) =
          Sum.inl (eqProposal xstar ystar xs.length) ∧
        (altOffersForm X).act s (rounds xs ++ [Sum.inl (eqProposal xstar ystar xs.length)])
          (isNonterminal_rounds_propose _ _) = Sum.inr true ∧
        (∀ y, Strict (G.pref (responderAt xs.length)) (some (y, 0))
            (some (eqProposal xstar ystar xs.length, 0)) →
          (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
            (isNonterminal_rounds_propose xs y) = Sum.inr true) ∧
        (∀ y, Strict (G.pref (responderAt xs.length))
            (some (eqProposal xstar ystar xs.length, 0)) (some (y, 0)) →
          (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
            (isNonterminal_rounds_propose xs y) = Sum.inr false) := by
  obtain ⟨u, hc, -, hr⟩ := exists_commonRep_of_assumptionA2 hA2 (δ := 1 / 2) (by norm_num)
    (by norm_num)
  exact proposition_122_1 (by norm_num) (by norm_num) hr hc hA2 hA3 hA4 hFA hp

/-- **Claim 7.3.s** (O&R, p. 125) without a representation hypothesis: on a compact connected
separable first countable `X` with two distinct agreements, A2-A4, the frontier hypothesis and
every agreement efficient give a unique subgame perfect equilibrium (`claim_7_3_s`). -/
theorem claim_7_3_s_of_topology [Nontrivial X] [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] {G : AlternatingOffersGame X}
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) (hall : ∀ x, IsEfficient G x) :
    ∃! s : Profile (altOffersForm X).Strategy, G.toExtensiveGame.IsSubgamePerfect s := by
  obtain ⟨u, hc, -, hr⟩ := exists_commonRep_of_assumptionA2 hA2 (δ := 1 / 2) (by norm_num)
    (by norm_num)
  exact claim_7_3_s (by norm_num) (by norm_num) hr hc hA2 hA3 hA4 hFA hall

/-! ### Example 120.1: split-the-pie (p. 120) -/

/-- The divisions of the pie form a compact space (O&R, Example 120.1, p. 120). -/
theorem compactSpace_pie : CompactSpace Pie := isCompact_iff_compactSpace.mp isCompact_pieSet

/-- The divisions of the pie form a connected space (O&R, Example 120.1, p. 120). -/
theorem connectedSpace_pie : ConnectedSpace Pie :=
  isConnected_iff_connectedSpace.mp isConnected_pieSet

/-- **Example 120.1** (O&R, p. 120), "thus `≿ᵢ` can be represented by `δᵢᵗ wᵢ(xᵢ)`": every
preference relation satisfying C1-C4 and the split-the-pie properties of player `i` is, for every
`δ ∈ (0, 1)`, represented by `δᵗ w(xᵢ)` (with `D` valued `0`) for some `w` increasing on
`[0, 1]`, continuous, with `w(0) = 0`. -/
theorem example_120_1_exists {i : Fin 2} {r : Option (Pie × ℕ) → Option (Pie × ℕ) → Prop}
    (hb : IsBargainingPref r) (hs : IsSplitThePiePref i r) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ w : ℝ → ℝ, StrictMonoOn w (Set.Icc 0 1) ∧ Continuous w ∧
      w 0 = 0 ∧ IsDiscountedRepD δ (fun x : Pie => w (x.1 i)) r := by
  intro δ hδ0 hδ1
  have := compactSpace_pie
  have := connectedSpace_pie
  obtain ⟨u, hu, -, hr, -⟩ := claim_7_2_f_corrected hb hs.disagreement δ hδ0 hδ1
  obtain ⟨w, hw, hwc, hw0, hux⟩ := example_120_1_rep hu hs hr
  have he : u = fun x : Pie => w (x.1 i) := funext hux
  exact ⟨w, hw, hwc, hw0, he ▸ hr⟩

/-- **Example 120.1** (O&R, p. 120): every preference relation satisfying C1-C4 and the
split-the-pie properties of player `i` IS, for every `δ ∈ (0, 1)`, the relation
`splitPiePref δ w i` of some `w` increasing on `[0, 1]`, continuous, with `w(0) = 0`. -/
theorem example_120_1_eq {i : Fin 2} {r : Option (Pie × ℕ) → Option (Pie × ℕ) → Prop}
    (hb : IsBargainingPref r) (hs : IsSplitThePiePref i r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ w : ℝ → ℝ, StrictMonoOn w (Set.Icc 0 1) ∧ Continuous w ∧ w 0 = 0 ∧
      r = splitPiePref δ w i := by
  obtain ⟨w, hw, hwc, hw0, hr⟩ := example_120_1_exists hb hs δ hδ0 hδ1
  exact ⟨w, hw, hwc, hw0, funext fun a => funext fun b => propext (hr a b)⟩

/-- **Example 120.1** (O&R, p. 120), both players: every bargaining game of alternating offers
on the pie whose preferences have the split-the-pie properties is, for every pair of discount
factors `δ₁, δ₂ ∈ (0, 1)`, the game `splitThePieGame δ w` (`≿ᵢ` represented by `δᵢᵗ wᵢ(xᵢ)`) of
some `wᵢ` increasing and continuous on `[0, 1]` with `wᵢ(0) = 0`. -/
theorem example_120_1_game (G : AlternatingOffersGame Pie)
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) (δ : Fin 2 → ℝ) (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) :
    ∃ (w : Fin 2 → ℝ → ℝ) (hw : ∀ i, StrictMonoOn (w i) (Set.Icc 0 1))
      (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) (hw0 : ∀ i, w i 0 = 0),
      G = splitThePieGame δ w hδ0 hδ1 hw hwc hw0 := by
  rcases G with ⟨pref, hpref⟩
  choose w hw hwc hw0 heq using fun i => example_120_1_eq (hpref i) (hs i) (hδ0 i) (hδ1 i)
  refine ⟨w, hw, fun i => (hwc i).continuousOn, hw0, ?_⟩
  unfold splitThePieGame
  congr 1
  exact funext heq

/-- The standing hypotheses of Proposition 122.1 for every split-the-pie game (O&R, pp. 120,
122) and every common `δ ∈ (0, 1)`, with no representation hypothesis
(cf. `splitThePie_rubinsteinHyp`): the representation is supplied by the theorem of Fishburn
and Rubinstein. -/
theorem splitThePie_exists_rubinsteinHyp {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ u : Fin 2 → Pie → ℝ, RubinsteinHyp G δ u (fun i => pieOf i 1) := by
  have := compactSpace_pie
  have := connectedSpace_pie
  obtain ⟨u, hc, -, hr⟩ :=
    exists_commonRep_of_indifferent_disagreement G (fun i => ⟨_, (hs i).disagreement⟩) hδ0 hδ1
  exact ⟨u, splitThePie_rubinsteinHyp hs hδ0 hδ1 hr hc⟩

/-- Proposition 122.1 for split-the-pie (O&R, pp. 120, 122) with no representation hypothesis
(cf. `splitThePie_spe_iff`): for every split-the-pie game satisfying A4 with the pair
`(x*, y*)`, the stationary profile is the unique subgame perfect equilibrium. -/
theorem splitThePie_spe_iff_of_isSplitThePiePref {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) (hA4 : AssumptionA4 G) {xstar ystar : Pie}
    (hp : IsRubinsteinPair G xstar ystar) (s : Profile (altOffersForm Pie).Strategy) :
    G.toExtensiveGame.IsSubgamePerfect s ↔ s = rubinsteinProfile G xstar ystar := by
  obtain ⟨u, H⟩ := splitThePie_exists_rubinsteinHyp hs (δ := 1 / 2) (by norm_num) (by norm_num)
  exact splitThePie_spe_iff hs H.delta_pos H.delta_lt_one H.rep H.cont hA4 hp s

end OR.BargainingGames
