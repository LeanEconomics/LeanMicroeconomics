# ORNashSolution

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 15, "The Nash Solution" (pp. 299-312), with the Notes (p. 312). Bargaining
problems ⟨X, D, ≿₁, ≿₂⟩ (Definition 300.1) with continuous von Neumann-Morgenstern utilities as
data, and their identification with NTU coalitional games; bargaining solutions and the Nash
solution by objections and counterobjections (Definitions 301.1-301.2); its characterization as
the maximiser of the Nash product and its well-definedness (Proposition 302.1), Figure 304.1 and
the comparative statics of risk aversion (Proposition 304.1); the axioms PAR, SYM and IIA
(Definition 305.1, Lemmas 306.1 and 307.1) and the axiomatic characterization (Proposition
307.2, both steps, with the constructed preferences of Step 2); Nash's ⟨U, d⟩ model and Exercise
309.1; the independence of the axioms, Exercise 309.2, asymmetric Nash and Kalai-Smorodinsky
solutions (Exercises 310.1-310.2); the bargaining game of alternating offers with breakdown and
the convergence of its equilibrium agreements to the Nash solution (Proposition 310.3); and
Howard's game form, which SPE-implements the Nash solution (Proposition 312.1, Exercise 312.2).
The audit passed **466 theorems and 629 declarations across 11 modules**. Every numbered item,
exercise subpart and claim has a row in the [source map](docs/source-map.md); verbal and cited
items are listed as such. The vNM representation claim of p. 300 is proved for simple lotteries
(`claim_15_1_b`); no item is OPEN: the Kalai (1977) / Roth (1979) characterisation of
asymmetric Nash solutions cited in the Notes is proved in MWG's ⟨U, d⟩ model with strong
individual rationality (`claim_15_N_b_roth`), and dictatorial solutions show that weak
individual rationality does not suffice (`claim_15_N_b_weakIR_dictator`). Departures from the printed text are in
[corrections](docs/corrections.md): among them Exercise 309.2(i), false as printed (SYM, IIA and
strict individual rationality characterise the Nash solution, `exercise_309_2_printed_false`;
the definitions are checked to be the book's, `isSymmetryFunction_iff_affine`,
`isIIAModification_gain_le`),
the description of Nash's solution as the product maximiser over all of U
(`exercise_309_1_printed_false`), "for all α ∈ [0, 1)" in the proof of Proposition 310.3
(`claim_15_4_c_printed_false`), and the reading of Howard's game form under which Proposition
312.1 holds (`howardAlt_not_implements`).

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) O&R Chapter 13, `ORCore` (project 13: the NTU coalitional game
`CoalitionalGame` and its core), O&R Chapter 7, `ORBargainingGames` (project 06: the bargaining
game of alternating offers with breakdown, `BkHyp`, `BkIsSPE` and Exercise 130.2), O&R Chapter
10, `ORImplementation` (project 09: extensive game forms and SPE implementation,
`ExtSImplements`), and MWG Chapter 6, `MWGChoiceUnderUncertainty` (`MoreRiskAverseII`,
`mixtureAxioms_of_mwg`), Kreps Volume 1 Chapter 5, `ChoiceUnderUncertainty` (the mixture-space
theorem `proposition_5_3`), MWG Chapter 22, `MWGWelfareBargaining` (Nash points, weighted Nash
points, the Kalai-Smorodinsky solution, `proposition_22_E_1`, `exercise_22_E_6`) and O&R
Chapter 6, `ORPerfectInformation` (project 05: the one deviation property). See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [BargainingProblem](ORNashSolution/BargainingProblem.lean) | 46 | §15.1-15.2.1: two-point lotteries, Definition 300.1, NTU bridge, claims 15.1 a-g (15.1 b: vNM representation on simple lotteries), Definitions 301.1-301.2, objections, claim 15.2 a |
| [Characterization](ORNashSolution/Characterization.lean) | 28 | §15.2.2-15.2.3: Proposition 302.1(a)-(b), the Nash solution as a function, Figure 304.1, risk aversion (MWG 6 bridge), Proposition 304.1 |
| [Axioms](ORNashSolution/Axioms.lean) | 102 | §15.3.1-15.3.2: PAR, Definition 305.1, SYM, IIA, Lemmas 306.1 and 307.1, Proposition 307.2 Steps 1-2, claims 15.3 a-h |
| [RiskAversionExample](ORNashSolution/RiskAversionExample.lean) | 14 | §15.2.3: strict instance of Proposition 304.1 (triangle pie vs player 1 with utility √v₁; Nash solutions (1/2, 1/2) and (1/3, 2/3)) |
| [NashModel](ORNashSolution/NashModel.lean) | 37 | Nash's ⟨U, d⟩ model (MWG 22 bridge), Exercise 309.1 (i)-(ii), Roth's theorem (claim 15.3 j) |
| [IndividualRationality](ORNashSolution/IndividualRationality.lean) | 37 | F ≡ D (claim 15.3 i), Exercise 309.2 (false as printed; SYM + IIA + strict IR characterise Nash; faithfulness of SYM and IIA) |
| [AxiomIndependence](ORNashSolution/AxiomIndependence.lean) | 50 | Asymmetric Nash (Exercise 310.1 (i)-(iv)), Kalai-Smorodinsky (Exercise 310.2 (i)-(iv)), claim 15.3 k, Notes claims |
| [AsymmetricNash](ORNashSolution/AsymmetricNash.lean) | 13 | Notes: Roth (1979) characterisation of asymmetric Nash solutions (strong IR), Kalai (1977) version with weak IR (asymmetric Nash or dictatorial) |
| [AsymmetricNashDictators](ORNashSolution/AsymmetricNashDictators.lean) | 46 | Notes: weak and lexicographic dictatorial solutions satisfy the weak-IR axioms (strong IR is needed); they differ |
| [AlternatingOffers](ORNashSolution/AlternatingOffers.lean) | 34 | §15.4: A1-A4 for bargaining problems, claims 15.4 a-c, Proposition 310.3, claim 15.5 a |
| [Implementation](ORNashSolution/Implementation.lean) | 59 | §15.5: Howard's game form, Proposition 312.1, Exercise 312.2, the alternative reading |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
