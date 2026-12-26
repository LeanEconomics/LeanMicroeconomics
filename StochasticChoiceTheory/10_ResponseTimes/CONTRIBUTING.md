# Contributing

Fixes, examples and clearer statements are welcome. Contribute only material you have
the right to contribute. Original contributions use the repository's Apache License 2.0;
identify third-party material and preserve its copyright and license notices.

Read the repository [working guidance](../../AGENTS.md) (including its MWG and Strzalecki sections)
and [convention provenance](../../PROVENANCE.md). This is an independent Lake project pinned to
Lean and Mathlib `v4.34.0`.

It depends on Mathlib and on the projects listed in `lakefile.toml`. The modules
`BrownianSchauder`, `BrownianUnit`, `BrownianExist` and `BrownianTools` are an exception to the
next sentence: they are copied from the repository LeanMonetaryEconomics (Copyright (c) 2026
Robert Kirkby, Apache License 2.0), as each of them states. For the other projects: Results are
used by import rather than by copying. Check a dependency's hypotheses against the book before
using it.

Use explicit hypotheses and the book's domains, including boundary cases. Connect each source
claim to its Lean name and printed page. Preserve the distinction between a full source result,
a supporting lemma and an unresolved obligation. If the printed statement needs correction or
is informal, explain it in `docs/corrections.md` and prove the corrected or precise statement,
or an appropriate counterexample.

Search the pinned local Mathlib before adding a general result. Verify lemma names and
hypotheses, use focused imports, and keep useful mathematics separate from the economic
specialization. Each Lean file needs its Apache header, module documentation, UTF-8/LF
format and lines no longer than 100 characters.

Do not introduce proof placeholders, new axioms, `unsafe` shortcuts or `native_decide`.
Keep the verifier and its failure-path tests unchanged. The allowed transitive axioms are
`propext`, `Classical.choice`, and `Quot.sound`; warnings also fail verification.

From this chapter directory, use `lake build StrzaleckiResponseTimes.ModuleName` while
developing. Before reporting an audited contribution, run:

```sh
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

Update the root Lean module, `proof-manifest.json`, README library map,
`docs/source-map.md` and `docs/corrections.md` with mathematical changes. A passing Lean
check establishes the encoded statements; source review establishes their correspondence to
Tirole. Describe the checks actually performed, and disclose AI assistance accurately.

The source is Jean Tirole, *The Theory of Industrial Organization*, MIT Press, 1988, ISBN
0-262-20071-6, Chapter 11, cited by printed page. This project is developed with Claude Code under
the user's direction.
