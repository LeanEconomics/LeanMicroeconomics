# Contributing

Fixes, examples and clearer statements are welcome. Contribute only material you have
the right to contribute. Original contributions use the repository's Apache License 2.0;
identify third-party material and preserve its copyright and license notices.

Read the repository [working guidance](../../AGENTS.md) (including its MWG and Osborne and
Rubinstein sections) and [convention provenance](../../PROVENANCE.md). This project formalises
Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, ISBN
0-262-65040-1, Chapter 15, "The Nash Solution", pp. 299-312, with its Notes. It is an
independent Lake project pinned to Lean and Mathlib `v4.34.0`. It depends, through Lake `path`
requirements, on the O&R projects `ORCore` (project 13, Chapter 13), `ORBargainingGames`
(project 06, Chapter 7) and `ORImplementation` (project 09, Chapter 10) and on MWG Chapter 6
(`MWGChoiceUnderUncertainty`) and, through them, on MWG Chapter 22 (`MWGWelfareBargaining`),
Kreps Volume 1 Chapter 5 (`ChoiceUnderUncertainty`),
`ORPerfectInformation` (project 05) and the other chapter projects they require. It uses their
results by import rather than by copying. Check a dependency's hypotheses against O&R before
using it; where O&R's setting differs (a compact, non-comprehensive utility set with d on its
boundary rather than MWG's comprehensive problems; strong rather than weak Pareto efficiency;
IIA as a modification of preferences rather than a contraction of the set; breakdown valued 0
rather than D ∈ X; game forms with a chance move), state O&R's definition and prove a bridge
theorem, as `NashModel`, `AxiomIndependence`, `AlternatingOffers` and `Implementation` do
(`isWPoint_of_isNashPoint`, `uvec_ksPoint`, `BargainingProblem.bkHyp`, `howardForm_isSPE_iff`).

Use explicit hypotheses and the book's domains, including boundary and empty-set cases.
Connect each source result to its Lean name and printed page. Preserve the distinction
between a full source theorem, a supporting lemma and an unresolved obligation (the OPEN items
of `docs/source-map.md`: the vNM representation of preferences on lotteries over a compact X,
and the Kalai-Roth characterisation of asymmetric Nash solutions). If the printed statement
needs correction, explain it in `docs/corrections.md` and prove the corrected statement or an
appropriate counterexample.

Search the pinned local Mathlib before adding a general result. Verify lemma names and
hypotheses, use focused imports, and keep useful mathematics separate from the economic
specialization. Each Lean file needs its Apache header, module documentation, UTF-8/LF
format and lines no longer than 100 characters.

Do not introduce proof placeholders, new axioms, `unsafe` shortcuts or `native_decide`.
Keep the verifier and its failure-path tests unchanged. The allowed transitive axioms are
`propext`, `Classical.choice`, and `Quot.sound`; warnings also fail verification.

From this project directory, use `lake build ORNashSolution.ModuleName` while developing.
Before reporting an audited contribution, run:

```sh
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

Update the root Lean module, `proof-manifest.json`, README library map,
`docs/source-map.md` and `docs/corrections.md` with mathematical changes. A passing Lean
check establishes the encoded statements; source review establishes their correspondence to
Osborne and Rubinstein. Describe the checks actually performed, and disclose AI assistance
accurately: this project is developed with Claude Code under the user's direction.
