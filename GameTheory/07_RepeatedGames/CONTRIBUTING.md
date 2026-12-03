# Contributing

Fixes, examples and clearer statements are welcome. Contribute only material you have
the right to contribute. Original contributions use the repository's Apache License 2.0;
identify third-party material and preserve its copyright and license notices.

Read the repository [working guidance](../../AGENTS.md) (including its MWG and Osborne and
Rubinstein sections) and [convention provenance](../../PROVENANCE.md). This project formalises
Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, ISBN
0-262-65040-1, Chapter 8. It is an independent Lake project pinned to Lean and Mathlib
`v4.34.0`. It depends, through Lake `path` requirements, on project 05 (`ORPerfectInformation`,
O&R Chapter 6), project 02 (`ORMixedCorrelatedEvolutionary`, O&R Chapter 3) and MWG Chapter 12
(`MWGMarketPower`) and, through them, on projects 01 and 03 (`ORStrategicGames`,
`ORRationalizability`), MWG Chapters 10, 9, 8 and 7 (`MWGCompetitiveMarkets`,
`MWGDynamicGames`, `MWGSimultaneousMoveGames`, `MWGNoncooperativeGames`), the earlier MWG and
Kreps chapters they require and LeanEconomics. It uses their results by import rather than by
copying. Check a dependency's hypotheses against O&R before using it; where O&R's setting
differs (histories in book order rather than MWG's latest-first histories, normalised
discounted payoffs, criteria other than discounting, `n` players rather than two), state O&R's
definition and prove a bridge theorem, as `RepeatedGame` does for project 05
(`isSPE_disc_iff_isSubgamePerfect`) and MWG Chapters 9 and 12 (`isSPE_disc_iff_isRepeatedSPNE`).

The core definitions of this project are intended for the later O&R projects: the machines of
`Machines` (`Machine`, `Machine.state`, `Machine.act`, `Machine.Executes`,
`Machine.numStates`, `opponentMachine`) for project 08 (Chapter 9, complexity considerations in
repeated games), and the repeated-game API of `RepeatedGame` (`RHist`, `RStrategy`,
`pathFrom`, `outcome`, `stream`, `IsNE`, `IsSPE`, `cont`) and of `FinitelyRepeated` (`finVal`,
`IsFinNE`, `IsFinSPE`, `isFinSPE_iff_oneShot`). Change them only with care and rebuild the
projects that depend on them.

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

From this project directory, use `lake build ORRepeatedGames.ModuleName` while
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
