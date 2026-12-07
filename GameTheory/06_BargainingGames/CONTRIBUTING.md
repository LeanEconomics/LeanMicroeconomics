# Contributing

Fixes, examples and clearer statements are welcome. Contribute only material you have
the right to contribute. Original contributions use the repository's Apache License 2.0;
identify third-party material and preserve its copyright and license notices.

Read the repository [working guidance](../../AGENTS.md) (including its MWG and Osborne and
Rubinstein sections) and [convention provenance](../../PROVENANCE.md). This project formalises
Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, ISBN
0-262-65040-1, Chapter 7. It is an independent Lake project pinned to Lean and Mathlib
`v4.34.0`. It depends, through Lake `path` requirements, on project 05 (`ORPerfectInformation`,
O&R Chapter 6) and MWG Chapter 22 (`MWGWelfareBargaining`) and, through them, on projects 01-03
(`ORStrategicGames`, `ORMixedCorrelatedEvolutionary`, `ORRationalizability`), MWG Chapters 21,
10, 9, 8 and 7 (`MWGSocialChoice`, `MWGCompetitiveMarkets`, `MWGDynamicGames`,
`MWGSimultaneousMoveGames`, `MWGNoncooperativeGames`), the earlier MWG and Kreps chapters they
require and LeanEconomics. It uses their results by import rather than by copying. Check a
dependency's hypotheses against O&R before using it; where O&R's setting differs (preference
relations over agreements in time rather than discounted payoffs, a general set of agreements
rather than split-the-pie, infinite histories rather than MWG's stationary offer strategies),
state O&R's definition and prove a bridge theorem, as `SplitThePie` does for MWG Chapters 9
and 22.

The core definitions of this project (`AlternatingOffersGame`, `IsBargainingPref`,
`IsDiscountedRepD`, `RubinsteinHyp`, `rubinsteinProfile` and the one deviation property for
games continuous at infinity) are intended for the later O&R projects (repeated games, the Nash
solution of Chapter 15); change them only with care and rebuild the projects that depend on
them.

Use explicit hypotheses and the book's domains, including boundary and empty-set cases.
Connect each source result to its Lean name and printed page. Preserve the distinction
between a full source theorem, a supporting lemma and an unresolved obligation. If the
printed statement needs correction, explain it in `docs/corrections.md` and prove the
corrected statement or an appropriate counterexample.

Search the pinned local Mathlib before adding a general result. Verify lemma names and
hypotheses, use focused imports, and keep useful mathematics separate from the economic
specialization. Each Lean file needs its Apache header, module documentation, UTF-8/LF
format and lines no longer than 100 characters.

Do not introduce proof placeholders, new axioms, `unsafe` shortcuts or `native_decide`.
Keep the verifier and its failure-path tests unchanged. The allowed transitive axioms are
`propext`, `Classical.choice`, and `Quot.sound`; warnings also fail verification.

From this project directory, use `lake build ORBargainingGames.ModuleName` while
developing. Before reporting an audited contribution, run:

```sh
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

Update the root Lean module, `proof-manifest.json`, README library map,
`docs/source-map.md` and `docs/corrections.md` with mathematical changes. A passing Lean
check establishes the encoded statements; source review establishes their correspondence to
Osborne and Rubinstein. Describe the checks actually performed, and disclose AI assistance
accurately: this project is developed with Claude Code under the user's direction.
