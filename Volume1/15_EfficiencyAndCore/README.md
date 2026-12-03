# General Equilibrium, Efficiency, and the Core

This independent package develops Chapter 15 of Kreps I, pp. 358–385. Work is in progress.
The checkpoint contains 160 theorems and 324 declarations across 15 modules: 63 new
Chapter 15 results and 97 attributed prerequisites. The [source map](docs/source-map.md)
records every numbered result, example and problem, including the remaining obligations.

The first welfare theorem, quasi-equilibrium qualifications, weak-blocking core membership,
all five production-rights cases, equal treatment and Lindahl efficiency are formalized.
The literal Alice–Bob example includes the unique equilibrium allocation, a feasible strict
Pareto improvement, and Bob's failure of local insatiability. The second welfare theorem
and Debreu–Scarf results remain pending. A [source correction](docs/corrections.md) records
the omitted nonzero-price qualification in Proposition 15.4.

The Lake package and Lean library are `EfficiencyAndCore`; chapter numbers appear only in
the outer directory. Run from this directory using the pinned toolchain:

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The full build, fresh source compilation, all 324 declaration axiom audits and all 14 verifier
tests passed on 2026-12-03. Only `propext`, `Classical.choice` and `Quot.sound` occur in
transitive proof dependencies. The verification record identifies the exact checked snapshot.

| Module | Theorems | Contents |
| --- | --- | --- |
| `Welfare` | 10 | First welfare theorem, value separation and the two local-insatiability bridges |
| `QuasiEquilibrium` | 12 | Definition 15.3, both directions of corrected 15.4, all of 15.5 and the zero-price counterexample |
| `Core` | 16 | Weak blocking, exchange core, individual rationality, all five production rights and 15.8–15.9 |
| `Replicas` | 7 | Exact 15.10, identical-budget uniqueness, Problems 15.8–15.9 and equilibrium replication |
| `Lindahl` | 6 | Full-plan budgets, transfer cancellation and Proposition 15.13 |
| `SatiationExample` | 13 | Literal square-root/cubic Alice–Bob example and unique equilibrium allocation |
| `Averaging` | 4 | Attributed finite-averaging proofs supporting exact equal treatment |
| `GeneralEquilibrium/Basic` | 10 | Attributed Chapter 14 economy and equilibrium foundations |
| `ClassicalDemand/Basic` | 18 | Attributed preference and Euclidean-distance interfaces |
| `ConsumerChoice/` | 45 | Attributed commodities, budgets and demand foundations |
| `ConsumerDemand/` | 14 | Attributed Chapter 3 orthant and budget foundations |
| `PreferenceProperties/Basic` | 5 | Attributed preference foundations |

The economy and equilibrium objects are local copies of Chapter 14. Explicit theorems connect
its metric local insatiability to the Euclidean convention used in earlier demand theory.
All copied material is compiled and audited in this package; there is no cross-chapter Lake
dependency. Provenance is recorded in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
