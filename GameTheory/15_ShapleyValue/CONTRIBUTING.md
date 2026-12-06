# Contributing

Fixes, examples and clearer statements are welcome. Contribute only material you have
the right to contribute. Original contributions use the repository's Apache License 2.0;
identify third-party material and preserve its copyright and license notices.

Read the repository [working guidance](../../AGENTS.md) (including its MWG and Osborne and
Rubinstein sections) and [convention provenance](../../PROVENANCE.md). This project formalises
Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, ISBN
0-262-65040-1, Chapter 14, "Stable Sets, the Bargaining Set, and the Shapley Value", Section
14.4 (the Shapley value: balanced contributions, the axiomatic characterization and
cost-sharing), pp. 289-297, with the corresponding sentences of the Notes (pp. 297-298). It is an
independent Lake project pinned to Lean and Mathlib `v4.34.0`. It depends, through Lake `path`
requirements, on O&R Chapter 14, §14.1-14.3 (`ORStableSetsNucleolus`,
`../14_StableSetsNucleolus`: weighted majority games, the aunt game, the nucleolus of the
production economy) and, through it, on O&R Chapter 13 (`ORCore`, `../13_Core`: TU games, the
core, the production and indivisible-good games, convex games) and the MWG chapter projects
ORCore requires, among them MWG Chapter 18's `MWGCoreFoundations` (egalitarian solutions, the
subset formula, convex games) and Chapter 22's `MWGWelfareBargaining` (the Shapley value on
`Fin n`). The lakefile also declares O&R Chapter 7 (`ORBargainingGames`, `../06_BargainingGames`),
which no module imports at present. Results are used by import rather than by copying.
Check a dependency's hypotheses against O&R before using it; where the setting differs (MWG's
dummy is a null player, MWG's symmetry is anonymity, MWG's subgame keeps outsiders as dummies),
state O&R's definition and prove a bridge theorem, as `shapley_eq_mwg`,
`shapley_subgame_eq_mwg_subgame` and `mwgORDum_strictly_stronger` do.

Use explicit hypotheses and the book's domains, including boundary and empty-set cases.
Connect each source result to its Lean name and printed page. Preserve the distinction
between a full source theorem, a supporting lemma and an unresolved obligation (the OPEN items
of `docs/source-map.md`: subgame perfection in the random-proposer game of Exercise 296.1, which
needs an extensive game with chance moves). If the printed statement needs correction, explain
it in `docs/corrections.md` and prove the corrected statement or an appropriate counterexample.

Search the pinned local Mathlib before adding a general result. Verify lemma names and
hypotheses, use focused imports, and keep useful mathematics separate from the economic
specialization. Each Lean file needs its Apache header, module documentation, UTF-8/LF
format and lines no longer than 100 characters.

Do not introduce proof placeholders, new axioms, `unsafe` shortcuts or `native_decide`.
Keep the verifier and its failure-path tests unchanged. The allowed transitive axioms are
`propext`, `Classical.choice`, and `Quot.sound`; warnings also fail verification.

From this project directory, use `lake build ORShapleyValue.ModuleName` while developing.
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
