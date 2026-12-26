# Source map: Social choice and political science (Chapter 11)

Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016), Chapter 11 (pp. 158-174). Lean names are relative to `CE.SocialChoice`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 11.1 Testable implications of preference aggregation functions (pp. 158-162)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 158 | Three interpretations of the results | Not formalised: verbal |
| p. 158 | Condorcet's paradox: a majority cycle on three alternatives | `claim_11_1_condorcet` |
| pp. 158-159 | Complete relations `C(X)`, linear orders `L(X)`, profiles, aggregation rules | `CompleteRel` and `IsStrictPreference` of `CEFoundations`; `IsProfile` |
| p. 159 | The majority rule takes values in `C(X)` | `MajorityRule`, `supportCount`, `majorityRule_iff`, `claim_11_1_majority_complete`; link with Mas-Colell, Whinston and Green: `majorityRule_iff_majorityVoting` |
| p. 159 | Majority rule: `x ≻ y` iff a strict majority strictly prefers `x` | `claim_11_1_majority_strict`; ties need an even group: `majority_indiff_even` |
| p. 159 | The unanimity rule takes values in `C(X)` | `UnanimityRule`, `claim_11_1_unanimity_complete`; an agent is needed: `claim_11_1_unanimity_needs_agent` |
| p. 159 | Unanimity rule: `x ≻ y` iff all agents strictly prefer `x` | `claim_11_1_unanimity_strict` |
| p. 159 | Majority and unanimity rationalizable relations | `MajorityRationalizable`, `UnanimityRationalizable`; any finite type of agents may be used: `majorityRationalizable_of_fintype`, `nUnanimityRationalizable_of_fintype` |
| Remark 11.1, p. 159 | The number of agents is free | Built into `MajorityRationalizable` and `UnanimityRationalizable` |
| McGarvey's Theorem, p. 159 | Every complete relation is majority rationalizable (finite `X`) | `mcgarvey_theorem`, `mcgarvey_theorem_rationalizable` |
| McGarvey's Theorem, p. 159, as printed | The same for every `X` | False: `mcgarvey_infinite_false`; exactly for finite `X`: `mcgarvey_iff_finite` |
| p. 159 | Majority rule stays untestable with fewer observed comparisons | `claim_11_1_incomplete` |
| Proof, p. 159 | Two opposed agents give complete indifference | `claim_11_1_opposed` |
| Proof, p. 160 | Two agents for each pair `x ≻₀ y` suffice | `mcgarvey_theorem_size`, `mcgarvey_pair_count` |
| Theorem 11.2, p. 160 | Unanimity rationalizable iff quasitransitive (finite `X`) | `theorem_11_2` |
| Theorem 11.2, p. 160, as printed | The same for every `X` | False: `theorem_11_2_infinite_false`; exactly for finite `X`: `theorem_11_2_iff_finite` |
| Proof, p. 160 | Two agents for each unranked pair suffice | `theorem_11_2_size`, `theorem_11_2_size_distinct`, `claim_11_2_size_distinct_false` |
| Proof, p. 160 | The closure of `≻₀ ∪ = ∪ {(x, y)}` is a partial order and extends to a linear order | `claim_11_2_closure`, `exists_linear_extension` |
| p. 160 | The groups can be quite large | `crownRel_card_le` |
| p. 160 | `n`-unanimity rationalizable; `n` as the size of the group or an upper bound | `NUnanimityRationalizable`, `NUnanimityRationalizable.mono`, `nUnanimityRationalizable_one_iff` |
| p. 161 | The related notion for majority rule | `NMajorityRationalizable`; no result is stated in the book |
| Theorem 11.3, p. 161 | Two agents suffice iff quasitransitive and `∼₀` is oriented by a partial order (any `X`) | `theorem_11_3`, `theorem_11_3_order`; instance `crownRel_two_instance` |
| Proof, p. 161 | `x ≻₀ y` iff both agents agree, `x ∼₀ y` iff they disagree | `claim_11_3_disagree` |
| p. 161 | The condition is a restriction in addition to unanimity rationalizability | `claim_11_3_restriction` |
| p. 161 | The orientation condition is difficult to falsify, the next one is falsifiable | Not formalised: verbal; the corrected condition is a finite check on a finite set: `theorem_11_4_simple`, `edgeSimple_card_le` |
| p. 161 | Odd `∼₀` cycles and triangulated cycles | `IsOddIndiffCycle`, `IsTriangulated`; corrected: `IsProperlyTriangulated` |
| Theorem 11.4, p. 161, as printed | Two agents suffice iff quasitransitive and every odd `∼₀` cycle is triangulated | False: `theorem_11_4_printed_false` |
| Theorem 11.4, p. 161, necessity | The half proved in the book, with the printed definitions | `theorem_11_4_necessity` |
| Theorem 11.4, p. 161, corrected | Two agents suffice iff quasitransitive and every odd `∼₀` cycle with distinct neighbours has a chord with distinct ends (any `X`) | `theorem_11_4`, `theorem_11_4_simple`; also `theorem_11_4_needs_distinct`, `crownRel_cycle_instance` |
| Theorem 11.4, p. 162, sufficiency | Omitted in the book: a graph without chordless odd closed walks has a transitive orientation | `orientation_iff_oddCycles`, `orientation_iff_oddCycles_simple`, `triangle_lemma`, `exists_orientation_of_forcing`; instances `orientation_triangle_instance`, `orientation_pentagon_instance` |
| p. 162 | No characterizations are known for other groups and rules | Not formalised: state of the literature |
| p. 162 | Complexity: given a quasitransitive relation, deciding whether `n` agents rationalize it by unanimity rule is NP-complete for every `n ≥ 3` | Not formalised: computational complexity |

## 11.1.1 Utilitarian rationalizability (pp. 162-164)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 162 | Utilitarian rationalizable relations | `UtilitarianRationalizable`; in an ordered field: `UtilitarianRationalizableIn`; instance `utilitarian_instance` |
| p. 162 | For complete `≽₀` the conditions say that `∑ uᵢ` represents `≽₀` | `claim_11_5_complete` |
| Theorem 11.5, pp. 162-163 | Fishburn's characterization | `theorem_11_5`, `FishburnCondition`; in any ordered field: `theorem_11_5_field`; all sequences: `theorem_11_5_all_sequences` |
| Theorem 11.5, hypothesis | Transitivity of `≽₀` is needed | `theorem_11_5_needs_transitive` |
| Proof, p. 163 | The system (I)-(IV) | `claim_11_5_system` |
| Proof, p. 163 | Integer certificate, real and rational solvability agree | `utilitarian_sufficiency` (with `integer_marked` of `CEFoundations`), `claim_11_5_rational` |
| Proof, p. 163 | Overlapping elements of the two sequences can be cancelled | `FishburnCondition.multiset` |
| Proof, pp. 163-164 | A bijection matches the two sequences for each agent | `exists_matching` |
| Theorem 11.5, `K = 1` | A utilitarian society respects unanimous opinions | `utilitarian_pareto` |

## 11.3 Chapter references for Section 11.1 (p. 173)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 173 | Attributions of McGarvey's Theorem and Theorems 11.2-11.5 | Not formalised: historical |
| p. 173 | NP-completeness due to Yannakakis (1982) | Not formalised: computational complexity, see p. 162 |
| p. 173 | Deb (1976), Kalai (2004), Sprumont (2001), Fishburn (1973a), Knoblauch (2005) on related problems | Not formalised: surveyed papers without a precise statement |

## 11.2.1 Refuting Euclidean preferences (pp. 164-168)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 164 | policy space, Euclidean preference with ideal point `y` | `PolicySpace`, `MWG.SocialChoice.euclidPref`, `euclidPref_iff_sq` |
| p. 164 | Euclidean rationalizable profile; the placement need not be one-to-one | `EuclideanRationalizable`, `EuclideanRationalizable.isPreference`, `EuclideanRationalizable.comp` |
| Theorem 11.6, p. 165 | all profiles are Euclidean rationalizable iff `d ≥ min (\|X\| - 1) \|N\|` | `theorem_11_6` |
| Theorem 11.6, "if" | `d ≥ \|X\| - 1`; `d ≥ \|N\|` | `rationalizable_of_card_alternatives`, `rationalizable_of_card_agents`, `theorem_11_6_sufficiency` |
| Theorem 11.6 | preferences are weak orders; with strict preferences the bound is not necessary | `claim_11_2_strict_profiles` |
| p. 165, proof | in the simplex, `1ₘ` is closer to `y` than `1ₗ` iff `yₘ > yₗ` | `claim_11_2_simplex` |
| p. 165, proof | ideal point in the simplex built from a utility (wrong sign as printed) | `claim_11_2_simplex_ideal_point`, `claim_11_2_simplex_ideal_point_reversed`, `claim_11_2_simplex_ideal_point_printed_false` |
| pp. 165-166, proof | solutions of `-α (z · z) + zᵢ = uᵢ x` for a small `α > 0` | `claim_11_2_perturbation` |
| p. 166, proof | `-α (z · z) + zᵢ` represents the Euclidean preference with ideal point `1ᵢ / (2 α)` | `claim_11_2_quadratic_euclidean` |
| p. 166 | the refuting profile with `d + 1` agents and `d + 2` alternatives | `topProfile`, `topProfile_spec`, `topProfile_isPreference`, `claim_11_2_topProfile_not_rationalizable`, `claim_11_2_topProfile_rationalizable` |
| p. 166 | `ρ` is one-to-one for this profile | `claim_11_2_placement_injective` |
| p. 166 | the case `d = 1` | `claim_11_2_line_refutation` |
| p. 166 | the inversion is an involution | `policyInversion`, `claim_11_2_inversion_involutive` |
| p. 166 | spheres through the origin and hyperplanes off the origin are exchanged | `claim_11_2_inversion_sphere`, `claim_11_2_inversion_hyperplane` |
| p. 166 | hyperplanes through the origin are mapped to themselves | `claim_11_2_inversion_hyperplane_origin` |
| p. 166 | interior points go to the other side of the image hyperplane | `claim_11_2_inversion_interior`, `claim_11_2_inversion_instance` |
| p. 167, proof | the case distinction on the affine hulls | not formalised: replaced by one affine dependence of the positions, `euclidean_no_representation`, `euclidean_affine_dependence` |
| Footnote 2, p. 167 | the affine hull is the intersection of the hyperplanes through the points | `claim_11_2_affine_hull` |
| Footnote 3, p. 167 | dependence with nonzero sum of weights; the origin is in the affine hull | `claim_11_2_origin_in_hull` |
| p. 168 | Euclidean rationalization may require many dimensions | `claim_11_2_many_dimensions` |
| p. 168 | convex rationalizable profile | `ConvexRationalizable`, `convexPref_univ_iff` |
| Theorem 11.7, p. 168 | convex rationalization if `d > 1`, `\|X\| = 2` or `\|N\| = 1` | `theorem_11_7`, `theorem_11_7_common_placement` |
| Theorem 11.7 | the last two cases need `d ≥ 1` | `claim_11_2_convex_dimension_zero` |
| p. 168, sketch | the sets `U(x)` are nested; the preference `≽*` and its upper contour sets | `upperHull`, `claim_11_2_upperHull_nested`, `hullPref`, `claim_11_2_hullPref_spec`, `convexRationalizable_of_extreme` |
| p. 168, sketch | any one-to-one map to vertices will do | `claim_11_2_vertices_extreme`, `polygonPlacement`, `polygonPlacement_extreme` |
| p. 168 | two dimensions suffice; one does not | `theorem_11_7`, `claim_11_2_convex_line_refutation` |

## 11.2.2 Rational voting when policy positions are known (pp. 168-173)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 168 | voting record | `IsVotingRecord` |
| p. 168 | every record is weakly rationalizable | `claim_11_2_weakly_rationalizable` |
| p. 168, footnote 4 | revealed preference pair of a record; its acyclicity is that of the strict part | `VotedOver`, `VotedWeakly`, `claim_11_2_acyclic_pair_iff` |
| p. 168 | strongly pair rationalizable iff no cycles | `StronglyPairRationalizable`, `claim_11_2_strongly_iff_acyclic`, `claim_11_2_cyclic_record` |
| p. 169 | `Y(V)`, `N(V)`, `X(V)` | `votedYes`, `votedNo`, `votedItems` |
| Proposition 11.8, p. 169 | strongly pair rationalizable iff `Y(V') ≠ N(V')` for all nonempty `V' ⊆ V` | `proposition_11_8`, `claim_11_2_infinite_record` |
| p. 169 | extreme points of an arbitrary set | `votingExtreme`, `extremePoints_subset_votingExtreme` |
| Theorem 11.9, p. 169 | (I), (II), (III), (IV) are equivalent | `ExtremeLoser`, `theorem_11_9`, `theorem_11_9_instance` |
| p. 169 | condition (I) is stronger than acyclicity, strictly | `claim_11_2_extremeLoser_ne`, `claim_11_2_extremeLoser_strictly_stronger` |
| Example 11.10, p. 169 | `{(0, 1), (2, 1)}`: rationalizable, but by no concave or quasiconcave utility | `lineRecord`, `example_11_10`, `example_11_10_extreme` |
| p. 170 | concavity is testable here, in contrast with Afriat's theorem | `example_11_10`; the contrast is verbal |
| p. 170, proof | a concave function has a minimiser at an extreme point (finite sets) | `claim_11_2_minimizer_extreme` |
| p. 170, proof | the numbers `u_x` and vectors `p_x`; the utility as a minimum | `claim_11_2_afriat_numbers` |
| pp. 170-171, proof | the matrix `B` and equations (11.1), (11.2) | not formalised: steps of the book's proof, replaced by an induction, `exists_concave_cut`, `exists_concave_of_extremeLoser` |
| Theorem 11.11, p. 171 | records rationalizable by Euclidean preferences | `EuclideanRationalizesRecord`, `theorem_11_11`, `euclidean_record_iff` |
| p. 172, proof | the homogeneous system with `α > 0` | `claim_11_2_homogeneous_system` |
| Remark 11.12, p. 172 | records rationalizable by linear preferences | `LinearRationalizesRecord`, `remark_11_12`, `linear_record_iff` |
| Remark 11.12 | the Euclidean condition is strictly weaker | `remark_11_12_weaker`, `remark_11_12_strictly_weaker` |
| Remark 11.12 | linear preferences have their ideal point at infinity | `remark_11_12_ideal_point_at_infinity` |
| Remark 11.12 | the comparison changes when indifference is allowed | `remark_11_12_indifference` |
| p. 172 | elections, consistent voting records | `ElectionSequence`, `electionSet`, `ConsistentRecord`, `ConsistentRecord.isVotingRecord` |
| p. 172, proof | `x ≻ z` iff `λ · y > c`, `z ≻ x` iff `λ · y < c` | `claim_11_2_election_halfspace` |
| Theorem 11.13, p. 172 | `k ≤ d`: an open and dense set of sequences without refutation | `theorem_11_13_generic`, `generic_elections`, `claim_11_2_generic_needed`, `theorem_11_13_instance` |
| Theorem 11.13, p. 172 | `d < k`: every sequence of different elections can be refuted | `theorem_11_13_refutation`, `theorem_11_13_printed_false`, `theorem_11_13_inclusive_false` |
| Theorem 11.13, sharper | no refutation iff the vectors `xᵢ - zᵢ` are linearly independent | `theorem_11_13_criterion` |
| p. 173, proof | the range of `y ↦ Λ y - c` is `k`-dimensional | `claim_11_2_range_full` |
| p. 173 | the message of Theorem 11.13 is similar to that of 11.6 | not formalised: verbal |

## 11.3 Chapter references on Section 11.2 (pp. 173-174)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 173 | Theorem 11.6 does not change when linear preferences are admitted | `EuclideanOrLinearRationalizable`, `claim_11_3_linear_preferences` |
| p. 173 | the placement in Theorem 11.6 may depend on the profile | `claim_11_3_common_placement` |
| p. 173 | Theorem 11.7 can be proved with the construction of Richter and Wong | not formalised: bibliographical; a proof is `theorem_11_7` |
| p. 173 | complexity: Knoblauch (2010) has a polynomial-time algorithm that decides whether a profile is Euclidean rationalizable for `d = 1` and constructs a rationalization | not formalised: computational complexity |
| p. 173 | valence dimensions (Azrieli), single-peaked profiles (Ballester and Haeringer) | not formalised: surveyed papers without a precise statement |
| p. 174 | Richter and Wong: when does a preference on a finite set have an extension with a concave utility? | not formalised: the book poses the question and gives no answer |
| p. 174 | group behaviour and scoring rules (Gomberg) | not formalised: surveyed papers without a precise statement |
