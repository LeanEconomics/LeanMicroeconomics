# TIOResearchDevelopment

Formalization of Jean Tirole, *The Theory of Industrial Organization*, Chapter 10, "Research
and Development and the Adoption of New Technologies", pp. 389-422, with the chapter's Answers
and Hints (pp. 415-418): the value of innovation under different market structures, the
replacement and efficiency effects, equation (10.1) (§10.1); patent races with exponential
hazards and the discussion of technology choice and experience (§10.2), with the verbal
welfare analysis and alternative inducements (§10.3-§10.4); strategic adoption of new
technologies, preemption and delayed joint adoption (§10.5); network externalities,
standardization and compatibility, equations (10.2)-(10.3) (§10.6-§10.7); and patent licensing
and research joint ventures (§10.8), with every in-text exercise (10.1-10.10) and equations
(10.4)-(10.5) of the Answers. No Review Exercise has `[10]` as its first tag. The audit passed
**317 theorems and 467 declarations across 7 modules**. Verbal, graphical and
cited items are listed in the [source map](docs/source-map.md); departures and book errors are
in [corrections](docs/corrections.md). Page 422 (end of the references) is not in the source
copy and carries no mathematics; results Tirole only cites are recorded as OPEN in the source
map.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirement, no copies) Tirole Chapter 8 (`TIOEntryAccommodationExit`: present values of flows,
the efficiency effect, linear Cournot) and, through it, Tirole Chapter 7
(`TIOProductDifferentiation`: the linear city) and Chapter 5 (`TIOShortRunPriceCompetition`:
Nash pairs, Bertrand with a drastic innovation, Cournot best responses and equilibria), and
Chapter 1 (`TIOMonopoly`: monopoly pricing). See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ValueOfInnovation](TIOResearchDevelopment/ValueOfInnovation.lean) | 53 | Introduction, §10.1: value of innovation to a planner, a monopolist and a competitive firm, envelope theorem (Danskin form), replacement effect, efficiency effect (10.1) with Bertrand and Cournot instances, Gilbert-Newbery, footnotes 4-6, Figure 10.3, Exercises 10.1-10.4 |
| [PatentRaces](TIOResearchDevelopment/PatentRaces.lean) | 65 | §10.2.1: memoryless patent race, survival probability, discounted values as integrals, Nash equilibrium with global best responses, replacement effect, Reinganum x₁* < x₂*, footnote 13, the large-scale family for h = √ (claim 10.2.i), Exercise 10.5 with (10.4)-(10.5) |
| [PatentRacesDiscussion](TIOResearchDevelopment/PatentRacesDiscussion.lean) | 36 | §10.2.2-§10.4: safe versus risky technologies, footnotes 15 and 24, experience in races, Exercise 10.6(i)-(ii) with counterexamples |
| [TechnologyAdoption](TIOResearchDevelopment/TechnologyAdoption.lean) | 72 | §10.5: preemption and rent dissipation, t^c and t^m, Figure 10.1, quick imitation and delayed joint adoption (discrete-time SPE), footnote 36, Exercises 10.7-10.8 (10.8(iv) false as printed, corrected) |
| [NetworkExternalities](TIOResearchDevelopment/NetworkExternalities.lean) | 43 | §10.6-§10.7: coordination game, footnotes 43-44, excess inertia and momentum, the bandwagon model (10.2)-(10.3), Figure 10.2, Katz-Shapiro fulfilled expectations, footnote 50 |
| [Licensing](TIOResearchDevelopment/Licensing.lean) | 32 | §10.8: two-part tariff licensing, Exercise 10.9, drastic transfer, royalty and fixed-fee licensing under Cournot, Exercise 10.10, welfare and footnote 55, almost-drastic continuity, ex ante licensing, research joint ventures, footnote 56 |
| [AdoptionEntrantFirst](TIOResearchDevelopment/AdoptionEntrantFirst.lean) | 16 | Exercise 10.8 (v), open-ended part: gains from leading and the faster-second handicap, who adopts first; drastic innovation: the entrant is first iff the efficiency effect fails; nondrastic: exact dominance threshold, entrant first without an efficiency effect; instances (the Answer's c̄ case, drastic, nondrastic with either firm first) |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
