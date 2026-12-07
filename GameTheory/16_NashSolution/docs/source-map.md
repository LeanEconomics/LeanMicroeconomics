# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Chapter 15,
"The Nash Solution", pp. 299-312, with the chapter's Notes (p. 312). Printed pages; Lean names
relative to `OR.NashSolution`. Every numbered item (Definitions 300.1, 301.1, 301.2 and 305.1,
Propositions 302.1, 304.1, 307.2, 310.3 and 312.1, Lemmas 306.1 and 307.1), every exercise
(309.1, 309.2, 310.1, 310.2 and 312.2, each implicit subpart separately) and every unnumbered
claim with mathematical content (`claim_15_1_a` to `claim_15_N_b`) has a row. The preferences of
Definition 300.1 are represented by continuous von Neumann-Morgenstern utilities taken as data
(correction 1); the vNM representation claim of p. 300 is proved for simple (finitely
supported) lotteries (`claim_15_1_b`, from Kreps's mixture-space theorem through MWG Chapter 6),
with its uniqueness half on two-point lotteries (`samePrefs_iff_affine`). The general theory is imported: the NTU coalitional
game from `ORCore` (project 13), the breakdown game of alternating offers and Exercise 130.2 from
`ORBargainingGames` (project 06), SPE implementation from `ORImplementation` (project 09), the
risk-aversion comparison and the expected utility theorem from `MWGChoiceUnderUncertainty` (MWG Chapter 6, with Kreps's `ChoiceUnderUncertainty` through it) and, through project
06, Nash and Kalai-Smorodinsky points from `MWGWelfareBargaining` (MWG Chapter 22). The converse
half of `claim_15_N_b` (the Kalai 1977 / Roth 1979 characterisation of asymmetric Nash
solutions, cited only) is proved in MWG's ⟨U, d⟩ model (`claim_15_N_b_roth`; correction 25).
No item is OPEN. Items marked verbal are listed only (verbal, graphical,
bibliographic or cited); departures and book errors are in [corrections](corrections.md).

## §15.1 Bargaining problems; §15.2.1 Definition (pp. 299-302) — module `ORNashSolution/BargainingProblem.lean`

| Source | Claim | Lean |
| --- | --- | --- |
| Ch. 15 opening, p. 299 | Purpose of the chapter | verbal |
| fn 1, p. 299 | Only connection between Nash solution and Nash equilibrium is John Nash | verbal |
| §15.1, p. 299 | Bargaining problem identified with the NTU game ⟨{1,2}, L(X), V, (≿ᵢ)⟩, V({1,2}) = X, V({i}) = {D} (Def 268.2) | `claim_15_1_a`, `BargainingProblem.toNTU` (project 13 `OR.Core.CoalitionalGame`); its core = weakly Pareto efficient agreements: `toNTU_core` |
| §15.1, pp. 299-300 | Members of X deterministic; preferences on L(X) encode risk attitudes | verbal |
| p. 300 | Notation p · x ⊕ (1 − p) · y and p · x | `Lottery2`, `mix`, `sure`, `Lottery2.eu`, `eu_mix`, `eu_sure`, `BargainingProblem.pD`, `BargainingProblem.eu_pD`; relations `EUPref`, `EUStrict`, `EUIndiff`, `euStrict_iff`, `euIndiff_iff`, `euPref_total`, `euPref_trans`, `BargainingProblem.Pref`/`Strict`/`Indiff` (`pref_iff`, `strict_iff`, `indiff_iff`) |
| Definition 300.1, p. 300 | Bargaining problem ⟨X, D, ≿₁, ≿₂⟩ (compact X, D ∈ X, continuous vNM prefs, D worst + non-degenerate, convexity, non-redundancy, unique best agreements, Bᵢ ∼ⱼ D) | `BargainingProblem` (utilities as data, see corrections), `IsBargainingData` (bullets in preference language), `definition_300_1`; best agreements `BargainingProblem.B`, `u_le_B`, `eq_B_of_best`, `u_B_other`; equality `BargainingProblem.ext_of`; instance `trianglePie` |
| p. 300 | First three assumptions ⇒ each ≿ᵢ on L(X) is represented by the expectation of a continuous uᵢ (vNM) | `claim_15_1_b` (L(X) the simple lotteries, `Kreps.ChoiceUnderUncertainty.SimpleLottery X`; rational + MWG continuity + independence + continuity in the sure prize ⇒ EU of a continuous U; via Kreps `proposition_5_3` and MWG `mixtureAxioms_of_mwg`), `claim_15_1_b_iff` (characterisation with Kreps's `MixtureAxioms`), `claim_15_1_b_lottery2` (bridge to `Lottery2.eu`), `continuous_of_isClosed_levels`, `isClosed_le_of_sections`, `exists_simpleLottery_expectedUtility`; uniqueness half on two-point lotteries `samePrefs_iff_affine` (correction 1). The version for all Borel probability measures on a second-countable metric X is Kreps's `proposition_5_10` (Volume 1, Chapter 5), not imported here |
| p. 300 | Fourth assumption: disagreement worst; problem non-degenerate | verbal (fields `disagree_le`, `exists_gt`) |
| p. 300 | Convexity ⇒ every lottery is equivalent for both players to some agreement | `claim_15_1_c` (finite-support lotteries) |
| p. 300 | Last three assumptions for convenience; non-redundancy identifies agreements | verbal |
| p. 300 | Unique best agreements ⇒ Bᵢ strongly Pareto efficient | `claim_15_1_d`, `BargainingProblem.IsStronglyEfficient` |
| pp. 300-301 | Last assumption: i indifferent between D and j's favourite agreement | verbal (field `best_other`, `u_B_other`) |
| p. 301 | ⟨U, d⟩ from vNM utilities; utilities can be chosen with d = (0, 0) | `BargainingProblem.uvec`, `U`, `d`; `claim_15_1_e`, `BargainingProblem.normalize`, `normalize_u`, `normalize_u_D`, `BargainingProblem.affine`, `affine_u`, `samePrefs_affine`, `SamePrefs`, `samePrefs_iff_affine` |
| p. 301 | U compact, convex, contains y with yᵢ > dᵢ | `claim_15_1_f`, `BargainingProblem.convex_U`, `BargainingProblem.isCompact_U` |
| p. 301 | Problems with different agreement sets/preferences can give the same ⟨U, d⟩ | `claim_15_1_g` (different preferences on the same X: `trianglePie` and `trianglePie.swap`); `BargainingProblem.swap`, `swap_u` |
| p. 301 | Bargaining solution as systematic description; other theories change primitives | verbal |
| Definition 301.1, p. 301 | Bargaining solution: assigns to every bargaining problem a unique member of X | `BargainingSolution`, `IsBargainingSolution` (depends only on the preferences), `definition_301_1`, `isBargainingSolution_iff_affine`; instance `disagreementSolution`, `disagreementSolution_isBargainingSolution` |
| Definition 301.2, (301.3), p. 301 | Nash solution: p · x ≻ᵢ x* ⇒ p · x* ≿ⱼ x | `IsNashSolution`, `definition_301_2` (utility form), `isNashSolution_congr`, `IsNashBargainingSolution` (well-definedness: Prop 302.1(b), module Characterization); concrete instance `trianglePie_isNashSolution` (`triangleHalf`) |
| p. 302 | Objection (x, p) of i: p · x ≻ᵢ x*; counterobjection of j: p · x* ≿ⱼ x | `IsObjection`, `IsCounterobjection` |
| p. 302 | Def 301.2 ⇔ every objection has a counterobjection | `claim_15_2_a` |
| p. 302 | Interpretation of objections (threats) and counterobjections | verbal |
| (aux) | Triangle pie problem X = {v ≥ 0, v₀ + v₁ ≤ 1}, D = 0, uᵢ(v) = vᵢ | `triangle`, `isCompact_triangle`, `triangleVertex`, `trianglePie`, `trianglePie_u`, `triangleHalf` |

## §15.2.2 Characterization; §15.2.3 Comparative statics of risk aversion (pp. 302-304) — modules `ORNashSolution/Characterization.lean`, `ORNashSolution/RiskAversionExample.lean`

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 302.1(a), p. 302 | With uᵢ vNM utilities representing ≿ᵢ and uᵢ(D) = 0: x* is a Nash solution iff u₁(x*)u₂(x*) ≥ u₁(x)u₂(x) for all x ∈ X | `proposition_302_1_a` (every representation `Q` of the problem with uᵢ(D) = 0); for arbitrary utilities `isNashSolution_iff_isMax` (Nash product of gains); `BargainingProblem.gain`, `gain_nonneg`, `nashProduct`, `nashProduct_eq`, `continuous_nashProduct`, `gain_pos_of_nashProduct_pos`, `exists_nashProduct_pos`, `isNashSolution_iff_gain`; book gap (positivity of uⱼ(x*)): `IsNashSolution.gain_pos` |
| Proposition 302.1(b), p. 302 | The Nash solution is well defined (exactly one x* satisfies (301.3); independent of the representing utilities) | `proposition_302_1_b`; `BargainingProblem.existsUnique_isNashSolution`, `BargainingProblem.eq_of_isMax` (unique maximiser: strict quasi-concavity, convexity, non-redundancy), `nashSolution_congr`, `BargainingProblem.convex_range_u` |
| Definition 301.2 (completed by 302.1(b)) | The Nash solution as a function / bargaining solution | `BargainingProblem.nashSolution`, `nashSolution_spec`, `eq_nashSolution`, `isNashSolution_iff_eq`, `nashProduct_le_nashSolution`; `nashBargainingSolution`, instance `nashBargainingSolution_isNash` of `IsNashBargainingSolution`, uniqueness `isNashBargainingSolution_iff` |
| p. 303 | Product maximisation a "technical device"; Nash's original definition; Def 301.2 preferable | verbal |
| Figure 304.1, pp. 303-304 | u(x*) maximises v₁v₂ on U; U lies below the hyperbola through u(x*), touching it only there; the tangent line v₁/u₁(x*) + v₂/u₂(x*) = 2 supports U | `claim_15_2_b` (with d general: four conjuncts, incl. u(x*) ≫ d) |
| §15.2.3, p. 303 | Purpose: relation between risk attitudes and the outcome | verbal |
| pp. 303-304 | Definition: ≿′₁ at least as risk-averse as ≿₁ (agree on X; x ∼₁ L ⇒ x ≿′₁ L) | `AtLeastAsRiskAverse` (two-point lotteries); `atLeastAsRiskAverse_refl`; strict instance `trianglePie_sqrt_atLeastAsRiskAverse`, `trianglePie_not_atLeastAsRiskAverse` |
| p. 304 | The definition is equivalent to the standard one in terms of utility representations | `claim_15_2_c` (u′₁ = ψ ∘ u₁, ψ strictly increasing and concave on u₁(X), when u₁(X) is convex); bridge to MWG 6 `MWG.ChoiceUnderUncertainty.MoreRiskAverseII`: `atLeastAsRiskAverse_iff_moreRiskAverseII` |
| Proposition 304.1, p. 304 | x, x′ Nash solutions of ⟨X,D,≿₁,≿₂⟩, ⟨X,D,≿′₁,≿₂⟩, ≿′₁ at least as risk-averse as ≿₁ ⇒ x ≿₁ x′ | `proposition_304_1` (book gap filled); reflexive instance `proposition_304_1_instance`; strict instance (module `RiskAversionExample`): `proposition_304_1_strict_instance` (triangle pie vs `sqrtPie`, u′₁ = √v₁: ≿′₁ strictly more risk-averse, Nash solutions (1/2, 1/2) and (1/3, 2/3), player 1 strictly worse, player 2 strictly better), `proposition_304_1_sqrtPie` (the proposition applied); `sqrtPieU`, `sqrtPieU_zero`, `sqrtPieU_one`, `continuous_sqrtPieU`, `sqrtPieU_le_iff`, `sqrtPieU_convex`, `sqrtPie`, `sqrtPie_u`, `sqrtPie_D`, `sqrtPie_u_zero`, `sqrtPie_u_one`, `sqrtThird`, `trianglePie_u_sqrtThird_zero`, `trianglePie_u_sqrtThird_one`, `sqrtPie_isNashSolution` |

## §15.3.1 Axioms; §15.3.2 Characterization to p. 308 (pp. 305-308) — module `ORNashSolution/Axioms.lean`

| Source | Claim | Lean |
| --- | --- | --- |
| §15.3.1, p. 305 | The Nash solution is uniquely characterized by three axioms (introduction) | verbal (made precise by `proposition_307_2`) |
| PAR, p. 305 | No agreement `x ≿ᵢ F(X, D, ≿₁, ≿₂)` for both players, strictly for one | `SatisfiesPAR` (preference language), `satisfiesPAR_iff` (utility form: `BargainingProblem.IsStronglyEfficient`) |
| p. 305 | Justification of PAR (renegotiation) | verbal |
| p. 305 | The Nash solution satisfies PAR (immediate from Prop 302.1a) | `claim_15_3_a`, `BargainingProblem.nashSolution_isStronglyEfficient` |
| p. 305 | Informal description of symmetry (relabelling; formulas in the language of preferences and D) | verbal |
| Definition 305.1, p. 305 | Symmetric problem: φ : X → X, φ(D) = D, φ(x) = y ⇔ φ(y) = x, L₁ ≿ᵢ L₂ ⇔ φ(L₁) ≿ⱼ φ(L₂) | `IsSymmetryFunction`, `IsSymmetric`, `definition_305_1`; `Lottery2.map` (φ(L)), `Lottery2.eu_map`, `Lottery2.map_sure`, `BargainingProblem.map_pD`, `IsSymmetryFunction.involutive`; instance `claim_15_3_b`; the two-point form is the book's (uⱼ ∘ φ positive affine in uᵢ, so all lotteries): `isSymmetryFunction_iff_affine`, `BargainingProblem.affine_of_pref_iff` (module `IndividualRationality`) |
| p. 305 | Pie splitting with risk-neutral players obtaining nothing on disagreement is symmetric with φ(x₁, x₂) = (x₂, x₁) | `claim_15_3_b` (agreement set the triangle `{x ≥ 0, x₁ + x₂ ≤ 1}`, `triangleSwap`), `trianglePie_isSymmetric`, `trianglePie_nashSolution_swap` |
| SYM, p. 305 | If the problem is symmetric with symmetry function φ then φ(F(X, D, ≿₁, ≿₂)) = F(X, D, ≿₁, ≿₂) | `SatisfiesSYM` |
| pp. 305-306 | Justification of SYM | verbal |
| Lemma 306.1, p. 306 | The Nash solution satisfies SYM | `lemma_306_1`; key step (book error corrected) `IsSymmetryFunction.isNashSolution` |
| IIA, p. 306 | x* = F(X, D, ≿ᵢ, ≿ⱼ); ≿'ᵢ agrees with ≿ᵢ on X, (x ≿ᵢ x*, p·x ∼ᵢ x* ⇒ p·x ≾'ᵢ x*), (x ≾ᵢ x*, x ∼ᵢ p·x* ⇒ x ∼'ᵢ p·x*) ⇒ F(X, D, ≿ᵢ, ≿ⱼ) = F(X, D, ≿'ᵢ, ≿ⱼ) | `IsIIAModification` (the modified tuple a bargaining problem: book gap), `SatisfiesIIA`, `BargainingProblem.pD_eq`; utility form (normalised gains of i pushed down above x*, unchanged below): `isIIAModification_gain_le` (module `IndividualRationality`) |
| p. 306 | ≿'ᵢ more apprehensive above x*, same attitudes below; interpretation | verbal |
| p. 306 | Fewer pairs (x, p) are objections of i under ≿'ᵢ | `claim_15_3_c` |
| p. 306 | i's ability to counterobject (to j's objections) is unchanged | `claim_15_3_d` (for x ≾ᵢ x*, given x* ≻ᵢ D) |
| pp. 306-307 | Name of IIA; IIA compares problems, PAR and SYM do not | verbal |
| Lemma 307.1, p. 307 | The Nash solution satisfies IIA | `lemma_307_1`; for one problem `nashSolution_eq_of_isIIAModification` (index slip corrected); `fin2_eq_of_ne` |
| Proposition 307.2, p. 307 | The Nash solution is the only bargaining solution satisfying PAR, SYM and IIA | `proposition_307_2` (both directions), `nashBargainingSolution_axioms` |
| Prop 307.2 Step 1, p. 307 | With uᵢ(x*) = 1, uᵢ(D) = 0: u₁(y) + u₂(y) ≤ 2; hence x ∼ᵢ p·x* ⇒ [1/(2 − p)]·x ≾ⱼ x* | `proposition_307_2_step1_sum`, `proposition_307_2_step1`; `stepOneProb`, `stepOneProb_val`; normalised form `BargainingProblem.normU_sum_le` |
| Prop 307.2 Step 2, p. 308 | Any bargaining solution satisfying PAR, SYM and IIA is the Nash solution | `proposition_307_2_step2` |
| p. 308 | The conditions on ≿'₁, ≿'₂ completely describe vNM preferences, since every x is ∼ᵢ to some Pareto efficient x' | `claim_15_3_e` (existence of x', the constructed problem satisfies the conditions, uniqueness up to `SamePrefs`); `IsStep2Modification`, `BargainingProblem.exists_efficient_indiff`, `BargainingProblem.step2Problem_isStep2Modification`, `BargainingProblem.samePrefs_step2Problem` |
| p. 308 | ⟨X, D, ≿'₁, ≿'₂⟩ is convex; its utility set is the triangle {v ≥ 0, v₁ + v₂ ≤ 2}; uⱼ(Bᵢ) = 0, uᵢ(Bᵢ) = 2; u₁ + u₂ = 2 on efficient agreements | `claim_15_3_f`; `BargainingProblem.step2Problem`, `step2Problem_u`, `step2U`, `step2Util`, `step2U_surj`, `step2U_surj_of_one_le` (IVT on the frontier), `step2U_sum_le`, `step2U_convex` |
| p. 308 | φ (utilities (v₁, v₂) ↦ (v₂, v₁)) is a symmetry function of ⟨X, D, ≿'₁, ≿'₂⟩ (the book's definition via p·B₁, q·B₂); an efficient fixed point is x* | `claim_15_3_g`; `BargainingProblem.step2Swap`, `step2Swap_spec`, `step2Swap_u` |
| p. 308 | The pairs (⟨≿'₁, ≿'₂⟩, ⟨≿₁, ≿'₂⟩) and (⟨≿₁, ≿'₂⟩, ⟨≿₁, ≿₂⟩) satisfy the hypotheses of IIA (by Step 1) | `claim_15_3_h` (with book gap: ⟨X, D, ≿₁, ≿'₂⟩ is a bargaining problem, `BargainingProblem.step2Mid`, `mid_convex`, `midBound`, `midBound_concave`, `mid_surj`); `BargainingProblem.isIIAModification_step2` |
| (aux) | Normalised utilities and the efficient frontier | `BargainingProblem.normU` (`normU_D`, `normU_nash`, `normU_le_iff`, `normU_convex`, `pref_iff_normU`, `indiff_iff_normU`, `strict_sure_iff_normU`, `indiff_pD_nash_iff`), `normB`, `isStronglyEfficient_iff_normU`, `paretoFrontier` (`paretoFrontier_spec`, `paretoFrontier_concave`, `paretoFrontier_strictAnti`, `paretoFrontier_attained`, `paretoFrontier_of_efficient`, `efficient_of_paretoFrontier`, `continuousOn_paretoFrontier`), `normU_lower`, `normU_comprehensive`, `ofOrderEquiv` |

## §15.3.2 Nash's ⟨U, d⟩ model and Exercise 309.1 (pp. 308-309) — module `ORNashSolution/NashModel.lean`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 308 | Nash's model: a bargaining problem is ⟨U, d⟩ with U ⊆ ℝ² compact convex and d ∈ U; a bargaining solution assigns a point of U to every problem | `NashProblem` (non-degeneracy `∃ v ∈ U, v ≫ d` added, book gap), `IsNMSolution`; instances `belowExample`, `symBox`, `BargainingProblem.toNashProblem` (every problem of Definition 300.1); without non-degeneracy the product maximiser is not unique: `nashModel_degenerate` |
| pp. 308-309 | Nash showed that a unique solution satisfies axioms similar to PAR, SYM, IIA, and that it assigns the pair in U with the highest (v₁ − d₁)(v₂ − d₂) | the uniqueness is Exercise 309.1; the solution maximises the product over U ∩ {v ≥ d}: `IsNashPt`, `isNashPt_iff`, `nashPt`, `nashPt_spec`, `nashPt_eq`, `nashPt_d_lt`; the printed description (maximiser over all of U) is refuted: `exercise_309_1_printed_false` (`belowVertices`, `half_mem_belowHull`, `zero_mem_belowHull`, `belowExample_sum_le`); bridge from O&R's model: `uvec_nashSolution` |
| (aux, MWG 22 bridge) | Weighted Nash points of ⟨U, d⟩ exist and are unique | `wprod` (`wprod_one`, `wprod_pos`, `wprod_nonneg`, `wprod_eq_zero`, `wprod_le_wprod`, `log_wprod`), `IsWPoint`, `NashProblem.hull` (comprehensive hull U + ℝ²₋, an MWG `BargainingProblem`; `hull_d`, `mem_hull_iff`, `subset_hull`), bridges `isWPoint_of_isNashPoint`, `isNashPoint_of_isWPoint`; `exists_isWPoint`, `isWPoint_unique` (via MWG `exists_nashPoint`, `nashPoint_unique`), `wPoint`, `wPoint_spec`, `wPoint_eq`, `IsWPoint.d_lt` |
| Exercise 309.1, p. 309 | Analogs of PAR and SYM; covariance with positive affine transformations; IIA (U ⊆ U', f(U', d) ∈ U ⇒ f(U', d) = f(U, d)) | `NMPareto` (strong Pareto, as O&R's PAR), `NMSymmetric`, `NMCovariant` (`NashProblem.affine`, `isNashPt_affine`), `NMIIA` |
| Exercise 309.1 (i), p. 309 | The Nash solution satisfies the four axioms | `exercise_309_1_a` (`nashPt_isNMSolution`, `nashPt_pareto`, `nashPt_symmetric`, `nashPt_covariant`, `nashPt_IIA`) |
| Exercise 309.1 (ii), p. 309 | It is the only bargaining solution satisfying them ("following the line of the proof of Prop 307.2") | `exercise_309_1_b` (normalise, supporting line by MWG `nash_foc`, symmetric compact `symBox` in place of the triangle, PAR + SYM there, covariance, IIA back; core `nm_eq_nashPt_of_symBox`); both parts: `exercise_309_1` |
| p. 309 | Roth (1977): in the ⟨U, d⟩ model SYM, IIA and strict individual rationality characterise the Nash solution | `claim_15_3_j` (with covariance, part of the model of Exercise 309.1; proved) |

## §15.3.3 PAR is not superfluous; Exercise 309.2 (p. 309) — module `ORNashSolution/IndividualRationality.lean`

| Source | Claim | Lean |
| --- | --- | --- |
| §15.3.3, p. 309 | None of PAR, SYM, IIA is superfluous: for each axiom a solution different from Nash satisfying the other two | verbal (made precise by `claim_15_3_i`, `claim_15_3_k`) |
| p. 309 | F(X, D, ≿₁, ≿₂) = D satisfies SYM and IIA and differs from the Nash solution | `claim_15_3_i` (also: violates PAR), `disagreementSolution_SYM`, `disagreementSolution_IIA`, `trianglePie_nashSolution` |
| Exercise 309.2 (i), p. 309 | There is a solution F different from the Nash solution satisfying SYM, IIA and strict individual rationality | **printed claim false** (independent audit, correction 17: the definitions are the book's, `isSymmetryFunction_iff_affine`, `isIIAModification_gain_le`): `exercise_309_2_printed_false`; SYM + IIA + strict IR characterise the Nash solution: `strictIR_characterization` (`step2Problem_eq_of_strictIR`; construction `kapG`, `kapH` (`kapG_kapH`, `kapH_kapG`, `kapG_strictMono`, `kapH_strictMono`, `kapG_le`, `kapG_of_le`, `kapG_nonneg`, `kapH_nonneg`, `kapG_zero`, `kapH_zero`, `kapG_two_sub`, `kapG_concave`), `BargainingProblem.kapU`, `kapProblem`, `kapSwap`, `kapSwap_isSymmetryFunction`, `kap_isIIAModification`, `step2U_eq_of`, `eu_const_mul`); corrected statement `exercise_309_2` (with weak IR, F ≡ D works; with strict IR only Nash); `SatisfiesStrictIR`, `nashBargainingSolution_strictIR` |
| Exercise 309.2 (ii), p. 309 | Account for the difference with Roth (1977) | verbal (there is no difference: `strictIR_characterization` is Roth's theorem in O&R's model, `claim_15_3_j` in Nash's; why Roth's argument transfers: correction 17, `isIIAModification_gain_le`) |

## §15.3.3 SYM and IIA are not superfluous (pp. 309-310) — module `ORNashSolution/AxiomIndependence.lean`

| Source | Claim | Lean |
| --- | --- | --- |
| (aux) | Equivalent utilities have proportional gains; symmetry functions and IIA modifications in gain form | `gain_cross_of_euPref`, `IsSymmetryFunction.gain_map`, `IsIIAModification.gain_le`, `IsIIAModification.gain_other` |
| p. 309 | Asymmetric Nash solution (α ∈ (0, 1)): x* with u₁(x*)^α u₂(x*)^{1−α} ≥ u₁(x)^α u₂(x)^{1−α}, uᵢ(D) = 0 | `BargainingProblem.asymProduct`, `IsAsymNash`, `asymNash`, `asymNash_spec`, `eq_asymNash`, `gain_asymNash_pos`, `asymNashSolution`, `asymW`, `asymW_pos`; bridge to MWG 22 `nashSol (α, 1 − α)`: `uvec_asymNash`, `asymProduct_eq_wprod`, `isAsymNash_iff_isWPoint` |
| Exercise 310.1 (i), p. 310 | Every asymmetric Nash solution is well defined (does not depend on the representing utilities) | `exercise_310_1_i` (`existsUnique_isAsymNash` via MWG weighted Nash points, `asymProduct_samePrefs`) |
| Exercise 310.1 (ii), p. 310 | … satisfies PAR | `exercise_310_1_ii` |
| Exercise 310.1 (iii), p. 310 | … satisfies IIA | `exercise_310_1_iii` (O&R's IIA, proved directly) |
| Exercise 310.1 (iv), p. 310 | … for α ≠ ½ differs from the Nash solution | `exercise_310_1_iv` (`triangleAsym`, `trianglePie_asymProduct`, `half_lt_asym`, `trianglePie_asymNash_ne`); all parts: `exercise_310_1` |
| p. 310 | Kalai–Smorodinsky solution: the Pareto efficient x with u₁(x)/u₂(x) = u₁(B₁)/u₂(B₂), uᵢ(D) = 0 | `BargainingProblem.IsKS` (cross-multiplied in gains), `ksPoint`, `ksPoint_spec`, `eq_ksPoint`, `ksSolution`, `gain_B_pos`; bridge to MWG 22 `ks`: `uvec_ksPoint`, `exists_isKS_uvec`, `ideal_hull`, `idealGap_hull` |
| Exercise 310.2 (i), p. 310 | The Kalai–Smorodinsky solution is well defined | `exercise_310_2_i` (`existsUnique_isKS`, `isKS_unique`, `isKS_congr`, `isStronglyEfficient_congr`) |
| Exercise 310.2 (ii), p. 310 | … satisfies SYM | `exercise_310_2_ii` |
| Exercise 310.2 (iii), p. 310 | … satisfies PAR | `exercise_310_2_iii` |
| Exercise 310.2 (iv), p. 310 | … differs from the Nash solution | `exercise_310_2_iv` (problem `kite`, `kitePie`, `isCompact_kite`, `kiteB0`, `kiteB1`, `kite_le`, `kite_best0`, `kite_best1`, `kitePie_u`, `kitePie_gain`, `kitePie_B0`, `kitePie_B1`, `kiteOne`, `kiteKS`, `kitePie_nashSolution`, `kitePie_ksPoint`); all parts: `exercise_310_2` |
| pp. 309-310 | Each alternative violates the omitted axiom: asymmetric Nash (α ≠ ½) violates SYM, Kalai–Smorodinsky violates IIA | `claim_15_3_k` (from Proposition 307.2) |
| p. 310 | Close relationship despite different methods (lead-in to §15.4) | verbal |

## §15.4 The Nash solution and the bargaining game of alternating offers (pp. 310-311) — module `ORNashSolution/AlternatingOffers.lean`

| Source | Claim | Lean |
| --- | --- | --- |
| §15.4, p. 310 | The bargaining game of alternating offers with breakdown probability α (Ch. 7, §7.4.4) played on ⟨X, D, ≿₁, ≿₂⟩ | project 06 `OR.BargainingGames.BkIsSPE`, `BkProb`, `BkEq130`, `BkEfficient` with the gains `BargainingProblem.gain` (uᵢ − uᵢ(D); breakdown valued 0 in project 06); (130.1) in normalised utilities and in O&R's preference form: `bkEq130_iff_normU`, `bkEq130_iff_indiff`, `contProb`, `gain_eq_normU_mul`, `gain_lt_gain_iff`, `gain_eq_gain_iff` |
| p. 310 (gap) | "Under assumptions analogous to A1–A4" — these hold for every bargaining problem | `BargainingProblem.bkHyp` (project 06 `BkHyp`), `bkEfficient_gain_iff` (weak = strong efficiency), `preconnectedSpace` (via `isClosedEmbedding_uvec`, `continuous_uvec`, `uvec_injective`, `convex_U`), `nontrivial`, `continuous_gain`; hypothesis `hA4`: `bkHyp_unique_pair` |
| p. 310 | Exactly one pair of efficient agreements (x*(α), y*(α)) with (1 − α) · x*(α) ∼₁ y*(α), (1 − α) · y*(α) ∼₂ x*(α) (implicit "the pair") | `claim_15_4_b` (`exists_bkPair` by the IVT on the frontier, `bkPair_unique` by its concavity: `frontier_root_unique`, `frontier_root_lt_false`, `frontier_three`, `frontier_zero_pos`, `normU_one_eq_frontier`); the pair `BargainingProblem.bkPair`, `bkPair_spec` |
| p. 310 | The game has a unique SPE outcome: player 1 proposes x*(α), player 2 accepts (Exercise 130.2) | `claim_15_4_a` (project 06 `exercise_130_2`: SPE `bkRubProfile`, and every SPE proposes x*(α)/y*(α) after every history of rejections and accepts it), `claim_15_4_a_start` (existence; at the start x*(α) is proposed and accepted) |
| Proposition 310.3, p. 310 | x*(α) and y*(α) converge to the Nash solution as α → 0 | `proposition_310_3` (filter `comap Subtype.val (𝓝 0)` on α ∈ (0, 1), proper: `bkProb_comap_neBot`); utilities squeezed in [1 − α, 1/(1 − α)]: `bkPair_normU_mem`, `bkPair_bounds`; homeomorphism step (gap): `BargainingProblem.tendsto_nash_of_normU` |
| pp. 310-311 (proof, Fig. 311.1) | u₁(x*)u₂(x*) = u₁(y*)u₂(y*), x*(α) ≻₁ y*(α), x*(α) ≿₁ z* ≿₁ y*(α) | `claim_15_4_c` (ordering from convexity: `one_le_normU_of_pair`); "for all α ∈ [0, 1)" false at α = 0: `claim_15_4_c_printed_false` |

## §15.5 An exact implementation of the Nash solution (pp. 311-312) — modules `ORNashSolution/AlternatingOffers.lean`, `ORNashSolution/Implementation.lean`

| Source | Claim | Lean |
| --- | --- | --- |
| §15.5, p. 311 | The breakdown game approximately SPE-implements the Nash solution (byproduct of Proposition 310.3) | `claim_15_5_a`: for every neighbourhood N of z* there is α₀ > 0 such that for α ∈ (0, α₀) an SPE exists and in every SPE player 1 proposes at the start an agreement in N, which player 2 accepts |
| p. 311 | Howard's game is simpler (few stages) but remote from familiar procedures | verbal |
| pp. 311-312 | Howard's game form: 1 chooses y; 2 chooses x and p; chance ends with D w.p. 1 − p; 1 chooses x or the lottery p · y | `howardForm` (reading: chance before 1's last choice, outcomes p · x and p² · y; see corrections), tree `howardTree`, `HowardAct`, `howardGameForm`, `howardOutcome`, `howardOut`, `sqProb`; consequences = lotteries q · z: `lotCanon`, `lotProb`, `lotCanon_eq_iff`, `lotCanon_one`; preferences by expected utility `howardPrefs`, `howardPrefs_iff`, `howardPrefs_isPrefProfile`, `lotEU`, `lotEU_eq`, `lotEU_canon`; the domain `howardProfiles`; the Nash solution as a choice rule `nashRule`, `nashRule_howardPrefs`; backward induction `howard_isSPE_iff` (one deviation property, project 05), `howard_isSPE_iff_gain`, `howardForm_isSPE_iff` |
| Proposition 312.1, p. 312 | Howard's game form SPE-implements the Nash solution on all (≿₁, ≿₂) for which ⟨X, D, ≿₁, ≿₂⟩ is a bargaining problem (stated without proof) | `proposition_312_1` (project 09 `OR.Implementation.ExtSImplements` with `spe`) |
| Exercise 312.2, p. 312 | If x* is the Nash solution, it is the unique SPE outcome of Howard's game form under (≿₁, ≿₂) | `exercise_312_2` (existence: `BargainingProblem.howardSPE` = `howardProfile x* howardR₀ howardC₀`, `howardC₀_stage3`, `howardC₀_stage2`, `exists_bestOffer`, `bestOffer`, `acceptProb` and lemmas; every SPE: `howard_continuation`, `howard_continuation_nash`, `howard_offer_nash`, `howard_bound_le`, `howard_bound_gt`, `howard_sup_le`, `eq_nash_of_le_nashProduct`) |
| pp. 311-312 (reading) | Under the other reading (no chance move before 1's last choice: outcomes x and p · y) the implementation fails | `howardAlt_spe_outcome` (an SPE with outcome B₂ ≠ x*), `howardAlt_not_implements`, instance `howardAlt_not_implements_trianglePie`; `howardFormAlt`, `howardOutAlt`, `howardGainAlt`, `howardAltSPE` |

## Notes (p. 312) — cited results in modules `ORNashSolution/AxiomIndependence.lean`, `ORNashSolution/AsymmetricNash.lean` and `ORNashSolution/AsymmetricNashDictators.lean`

| Source | Claim | Lean |
| --- | --- | --- |
| Notes, p. 312 | Kalai and Smorodinsky (1975) axiomatise the Kalai–Smorodinsky solution | `claim_15_N_a` (MWG 22 `exercise_22_E_6`, `example_22_E_4`, `ks_partiallyMonotone`, in the ⟨U, d⟩ model) |
| Notes, p. 312 | Asymmetric Nash solutions are axiomatised (Kalai 1977; Roth 1979) | `claim_15_N_b`: the weighted Nash solution satisfies IUO, IUU, Pareto, IR, IIA (MWG setting). Converse, module `ORNashSolution/AsymmetricNash.lean`: `claim_15_N_b_roth` (IUO, IUU, weak Pareto, **strong** IR `StrongIRBS`, IIA ⟺ `nashSol (asymW α)` for some α ∈ (0, 1); key step `eq_nashSol_asymW_of_unitHalfSpace` on the half-space `unitHalfSpace` = {u₀ + u₁ ≤ 1}, value `exists_unitHalfSpace_eq`), `claim_15_N_b_roth_strongPareto` (same with `StrongParetoBS`; `nashSol_asymW_strongIR`, `nashSol_asymW_strongPareto`); Kalai's version with weak IR: `claim_15_N_b_kalai` (asymmetric Nash or dictatorial on `unitHalfSpace`), `claim_15_N_b_kalai_iff` (asymmetric Nash ⟺ axioms + non-dictatorial on `unitHalfSpace`). Strong IR cannot be weakened (correction 25), module `ORNashSolution/AsymmetricNashDictators.lean`: `claim_15_N_b_weakIR_dictator` (`dictWeak`), `claim_15_N_b_strongPareto_dictator` (`dictLex`), `claim_15_N_b_dictators_ne` (both value (1, 0) on `unitHalfSpace`, differ on `unitBox`), `ne_nashSol_asymW_of_unitHalfSpace` |
| Notes, p. 312 | Exercise 309.2 is based on Roth (1977) | verbal |
| Notes, p. 312 | Attributions (Nash 1950b; Rubinstein, Safra and Thomson 1992; Zeuthen; Binmore; Binmore, Rubinstein and Wolinsky 1986; Howard 1992; Kalai–Smorodinsky; Harsanyi–Selten; Roemer; surveys) | verbal |
