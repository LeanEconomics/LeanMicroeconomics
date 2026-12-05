# ORSequentialEquilibrium

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 12, "Sequential Equilibrium", Sections 12.1-12.2 (pp. 219-231), Section 12.5
(pp. 246-253) and the Notes (p. 254); Sections 12.3-12.4 are a separate project. Assessments
with beliefs per information set (Definition 222.1), the conditional outcome `O(β, μ | I)`,
sequential rationality (Definition 224.1), consistency (Definition 224.2) and sequential
equilibrium (Definition 225.1), each proved equivalent to MWG's notion on project 10's tree; the
examples of Figures 219.1, 220.1, 224.1 (Example 223.1), 225.1 (Selten's horse, Example 225.2),
226.1 (Exercise 226.1) and 227.1 (Example 226.2, coalescing); sequential equilibrium implies Nash
equilibrium, existence, the perfect-information case (claim 12.2.m) and the one deviation
property (Exercise 227.1); structural consistency (Definition 228.1) with Examples 228.2, 229.2
and 230.1 (Kohlberg-Reny) and Exercise 229.1 (§§12.1-12.2); trembling hand perfect equilibrium
of strategic games (Definition 248.1, bridged to MWG and Tirole), Propositions 248.2 and 249.1
and Figures 248.1 and 249.1 (§12.5.1); the agent strategic form, trembling hand perfection of
extensive games (Definition 251.1), Proposition 251.2, Example 252.1, Exercises 252.2 and 253.1
(Mertens' game) and Corollary 253.2 (§12.5.2). The audit passed **720 theorems and
991 declarations across 14 modules**. Every numbered item and exercise subpart is
formalised except the verbal Exercises 229.1 (b) and 253.1 (b); of the 54 unnumbered claims 36
are formalised, 17 are verbal and 1 is OPEN in its general form: claim 12.5.q (Kreps-Wilson: for almost every game
almost every sequential equilibrium is trembling hand perfect), a genericity theorem over payoff
space, stated as `KrepsWilsonGenericity`; that the genericity qualifier is needed and that a
perturbation of Figure 248.1 restores the conclusion are proved (`claim_12_5_q`); see the [source map](docs/source-map.md). Departures from the printed text are in
[corrections](docs/corrections.md): consistency, Proposition 251.2 and the sequential-equilibrium
part of Corollary 253.2 (hence the existence claim 12.2.k) need chance moves of full support
(`ChanceFullSupport`; counterexamples `proposition_251_2_printed_false`,
`corollary_253_2_printed_false`); the printed consistency sequences for Figure 220.1 and
Selten's horse fail (`claim_12_2_n_printed_false`, `example_225_2_printed_false`, corrected
`claim_12_2_n`, `example_225_2_type2`).

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) project 10, `ORImperfectInformation` (O&R Chapter 11:
`ImperfectGameForm`, behavioral strategies and outcomes, perfect recall, coalescing of moves,
behavioral Nash equilibrium, and the bridge `toMWG` to MWG's extensive forms), and through it
project 05, `ORPerfectInformation` (subgame perfection with chance moves), project 03,
`ORRationalizability` (weak domination, Exercise 64.2), project 02,
`ORMixedCorrelatedEvolutionary` (mixed extensions and mixed Nash equilibria), MWG Chapter 8,
`MWGSimultaneousMoveGames` (trembling hand perfection in normal form, Proposition 8.F.1, the
two-player converse, existence) and MWG Chapter 9, `MWGDynamicGames` (beliefs, consistency,
sequential equilibrium, the agent normal form, extensive-form trembling hand perfection and
existence); and Tirole Chapter 11, `TIOGameTheoryManual` (Tirole's trembling hand perfect
equilibrium, `IsTTHP`). The other O&R, MWG and Kreps chapter projects these require, and
LeanEconomics, come in transitively. See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Assessment](ORSequentialEquilibrium/Assessment.lean) | 51 | §§12.1-12.2: Definitions 222.1, 224.1, 224.2, 225.1 with MWG bridges, `O(β, μ \| I)`, `ChanceFullSupport`, claims 12.1.i, 12.2.c-f, i, k, l |
| [Examples](ORSequentialEquilibrium/Examples.lean) | 82 | §§12.1-12.2: the game form of Figures 219.1, 220.1, 226.1, 227.1; claims 12.1.b, c, e-g, k, 12.2.n, o |
| [Examples2](ORSequentialEquilibrium/Examples2.lean) | 38 | §12.2: Exercise 226.1, Example 226.2 (`Γ₁`, `Γ₂`, coalescing) |
| [Examples3](ORSequentialEquilibrium/Examples3.lean) | 69 | §12.2: Example 223.1 (Figure 224.1), Example 225.2 (Selten's horse) |
| [OneDeviation](ORSequentialEquilibrium/OneDeviation.lean) | 26 | §12.2: claim 12.2.m (perfect information: SE ⇔ SPE), Exercise 227.1 (a), (b) |
| [StructuralConsistency](ORSequentialEquilibrium/StructuralConsistency.lean) | 62 | §12.2: Definition 228.1, Example 228.2 (Figure 228.1), claim 12.2.s |
| [StructuralConsistency2](ORSequentialEquilibrium/StructuralConsistency2.lean) | 57 | §12.2: Exercise 229.1 (a) (Figure 229.1) |
| [StructuralConsistency3](ORSequentialEquilibrium/StructuralConsistency3.lean) | 77 | §12.2: Example 229.2 (Figure 230.1), Example 230.1 (Kohlberg-Reny), claims 12.2.r, t |
| [TremblingStrategic](ORSequentialEquilibrium/TremblingStrategic.lean) | 33 | §12.5.1: Definition 248.1 (MWG, Tirole bridges), Propositions 248.2, 249.1, Figures 248.1, 249.1, claims 12.5.b-i |
| [TremblingExtensive](ORSequentialEquilibrium/TremblingExtensive.lean) | 49 | §12.5.2: agent strategic form (claim 12.5.m), Definition 251.1, Proposition 251.2, claim 12.5.o, Corollary 253.2 |
| [TremblingExtensive2](ORSequentialEquilibrium/TremblingExtensive2.lean) | 69 | §12.5.2: Figure 250.1 (claims 12.5.j, k, n), Figure 248.1 as a simultaneous-move game (claim 12.5.p), counterexamples to Proposition 251.2 and Corollary 253.2 as printed |
| [TremblingExtensive3](ORSequentialEquilibrium/TremblingExtensive3.lean) | 33 | §12.5.2: Example 252.1 (Selten's horse), Figure 253.1 (claims 12.5.r, s) |
| [KrepsWilson](ORSequentialEquilibrium/KrepsWilson.lean) | 11 | §12.5.2: claim 12.5.q (Kreps-Wilson genericity stated, OPEN; fails at Figure 248.1, holds for its perturbations `ε > 0`) |
| [Mertens](ORSequentialEquilibrium/Mertens.lean) | 63 | §12.5.2: Exercise 252.2 (coalescing), Exercise 253.1 (a) (Mertens' game) |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
