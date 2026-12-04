# Cross-chapter consistency

Chapters 1–16 form a mathematical dependency chain while remaining independent Lake
projects, following the DynamicProgramming structure. Later chapters contain attributed
local copies of the earlier foundations they need. An earlier edit therefore does not
automatically update every copy; the checks here detect divergence and verify composition.

The 2026-12-03 audit passed 302 complete-copy checks, 74 compatibility theorems and
joint fresh compilation of sixteen libraries. All 12,781 named declarations passed
the axiom audit, using only `propext`, `Classical.choice` and `Quot.sound`. All nine
consistency regression tests passed, including original-source hashing for MWG copies. These counts include the chapter declarations
and the additional bridge theorems; see the generated [record](verification.json).

## What is checked

| Connection | Evidence |
| --- | --- |
| Chapter 1 → Chapter 2 | All 12 complete prerequisite modules match their current originals after only declared namespace/import substitutions, comments and layout are normalized. |
| Chapter 2 → Chapter 3 | All 11 complete `Representation*` modules match their originals. Chapter 2's actual continuous-representation theorem also produces Chapter 3 demand in a joint proof. |
| Chapters 1–2 → Chapter 5 | The two Chapter 1 preference modules match their originals. On finite state spaces Lean proves the equivalence of Chapter 2's strong separability and Savage's Sure-Thing Principle. |
| Chapters 3–4 → Chapter 6 | Six modules connect the actual Chapter 3 budget problem to income risk. Chapter 4's finite-minimum theorem supplies the concave utility used in the coupling proof. All seven complete copies match their originals. |
| Chapter 5 → Chapter 6 | The 16 copied lottery and probability modules match Chapter 5. The original expected-utility theorem composes with the original budget problem and Chapter 6's optimal selection result to derive preferences over immediately resolved income lotteries. |
| Shared economic definitions | Lean proves agreement of rationality, choice, utility representation, strict preference, indifference, nonnegative domains, continuity, local insatiability, convexity and homotheticity across the applicable chapters. |
| Chapter 2 convexity → Chapter 3 choice | The independent Chapter 3 API derives convex choice sets and uniqueness from primitive preference assumptions, using budget convexity and proved existence. |
| Chapter 3 budgets → Chapter 4 observations | Lean proves equality of the budgets after packaging Chapter 4's sign proofs, and equivalence of rationalization with observed membership in Marshallian demand. |
| Chapter 4 → Chapter 3 consumer theory | The actual Afriat construction supplies utility that rationalizes observations and gives nonempty convex demand on every budget, upper semicontinuity, local compact bounds and continuous indirect utility. |
| Chapter 1 → Chapters 7–8 | Rationality has the same definition. The original rationality hypothesis supplies Chapter 7's menu representation and Chapter 8's finite efficient-frontier theorem. |
| Chapter 6 → Chapter 8 | The original exponential utility and strict-concavity theorem supply the CARA risk-sharing utility. |
| Chapters 9 ↔ 10 | Firm costs and consumer expenditure use identical minimization definitions. Chapter 9 supplies nonconvex Shephard differentiation and attained candidate-cost contours. Chapter 10 proves closedness of Chapter 9's actual nonnegative input hull. |
| Chapter 3 → Chapter 10 | The indirect utility in the expenditure chapter equals Chapter 3's original value function. Spending to attain that utility recovers the original income, including zero income. |
| Chapter 10 → Chapter 11 | The actual nonconvex expenditure theorem provides the derivative used in classical demand theory. The weaker upper-semicontinuous duality pair applies to the same original demand and value definitions. The original Chapter 10 hull utility preserves Chapter 11 indirect utility, including income zero. |
| Chapters 10–11 → Chapter 12 | Expenditure duality proves both surplus variation identities using the same indirect utility, including zero income. |
| Chapter 9 → Chapter 12 | Producer supply is the original Chapter 9 correspondence. Primitive recession assumptions yield exact surplus integrals equal to changes in the original Chapter 9 profit function. |
| Chapter 9 → Chapter 13 | Industry profit aggregation and simultaneous attainment apply directly to the original firm profit and supply definitions. |
| Chapter 14 → Chapter 15 | An explicit transport between independent economy structures applies both the first welfare theorem and the actual endowment/share redistribution theorem to Chapter 14 economies. |
| Chapter 8 → Chapter 15 | Pareto efficiency uses the same all-weak/some-strict convention. |
| Chapter 10 → equilibrium | Utility constructed from primitive candidate expenditures supplies equilibrium local insatiability and the convex preferences required for the welfare theorem. The explicit Figure 10.2 utility witnesses these interfaces despite its discontinuity. |
| Demand → equilibrium → contingent consumption | The Euclidean and ambient local-insatiability conventions are proved equivalent; contingent bundle values equal the finite product-space dot product. |
| Chapter 14 → dynamic firms | The full production EPPPE allocation correspondence uses the original Chapter 14 economy, including initial ownership and endogenous profit income. Both directions are composed with the existing economy transport in a joint bridge theorem. |
| Environment and proof policy | All sixteen projects have identical Lean/Mathlib pins, transitive dependency revisions, Lean options and unchanged verifier scripts. All chapter sources and bridge proofs are freshly elaborated together and every named declaration's axioms are checked. |

Chapters 8–10, 12 and 15 have completed source inventories.
Chapters 7, 11, 13, 14 and 16 remain
partial developments; their source maps identify the remaining coverage. The joint audit
checks the implemented interfaces and copied foundations in every chapter.

Five additional fixed-point proof files from the pinned external LeanEconomics repository
have separately verified original/adapted hashes and normalized proof bodies, documented
in Chapter 14's provenance ledger. They are included in the fresh declaration audit but
not counted among the 302 in-repository copies.

The complete-copy inventory is [copies.json](copies.json). Selected definitions adapted
into shorter prerequisite modules are checked through the semantic equalities in
[ChapterBridges.lean](ChapterBridges.lean), rather than falsely claiming their entire
files are identical. The joint checker reads current source files, not previously built
chapter proof objects. It records source hashes and rejects changes made during its run.

These checks preserve meaningful differences in scope. Demand is a full correspondence;
observing one chosen bundle does not imply it was the unique maximizer. Afriat's finite
minimum of affine utilities is concave and continuous but need not be strictly concave
or differentiable. The bridge therefore does not claim unique or smooth demand. Zero
income and boundary bundles remain included; positivity of commodity dimension is used
only in the results that require it, such as local insatiability.

## Reproduce

First fetch the union of the sixteen chapters' external Mathlib imports in the
`Volume1/04_RevealedPreference` dependency environment, as the CI workflow does. Then run
from the repository root:

```sh
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify_consistency.py
```

The checker uses RevealedPreference's pinned Lake environment for external dependencies;
there is no root Lake package or added chapter-to-chapter Lake dependency. `--lake` may
select the pinned Lake executable explicitly. `--generate-only` prepares the ignored
joint source for inspection without claiming a successful audit.

The [verification record](verification.json) stores the checked source hashes, including
MWG originals used for attributed copies, the copy count,
joint declaration count and bridge axiom results. Generated `FreshAudit.lean` and the raw
log are ignored and reproducible. Individual chapter builds and audits remain required;
the joint check supplements them. CI runs both the regression tests (including deliberate
copy and dependency mutations) and the joint proof audit in its RevealedPreference job.

Source correspondence and chapter coverage remain documented in the chapter source maps.
The check proves the specified interfaces compose; future APIs should add their own bridge
statements and copy mappings when they reuse or adapt these foundations.

The Chapter 14 exchange-core and exchange-efficiency notions are explicitly bridged
to Chapter 15, using the existing economy transport and its coalition-blocking convention.

Four further bridges identify Chapter 16 production wealth, equilibrium, feasibility
and Pareto efficiency with the original Chapters 14–15 definitions. The two additional
whole-module copies preserve Chapter 14 production primitives and price properties.

The production aggregation checkpoint explicitly connects Chapters 3, 9, 13, 14 and 16.
Six Chapter 3 consumer modules and Chapter 13's finite aggregation topology are copied
without changing their mathematical bodies. Additional compatibility theorems check
the exact Marshallian correspondence, the Chapter 9 recession condition, and the
equivalence of nonpositive production excess demand with the economy transported to
Chapter 16, preserving ownership and distributed profits.

The dynamic-firms bridge additionally composes the complete-market production
EPPPE correspondence with the Chapter 14 economy transport. It keeps original
consumption domains, utilities, endowments, technologies and ownership shares,
and compares the full dynamic allocation predicate to the original Walrasian
predicate. Joint consumer/firm financial clearing and actual equity supply one
are part of the dynamic definition; they are not replaced by assumed budgets.

The Chapter 10 figure construction is now copied into Chapter 11 with three
additional whole-file parity checks. A joint bridge identifies the Chapter 11
indirect-utility recovery with the original Chapter 10 figure utility exactly.
