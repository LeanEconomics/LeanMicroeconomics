# Source map: Perturbed utility and single-crossing random utility (Sections 3.8 and 3.9)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Sections 3.8 and 3.9 (pp. 41-43). Lean names are relative to `Strzalecki.PerturbedUtility`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 3.8: perturbed utility (pp. 41-42)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 3.34 | perturbed utility | `LogitMixtures.PURep` (project 02); with a cost that depends on the menu: `MenuPURep`, `puRep_iff_menu` |
| p. 41 | the cost as a trembling hand (van Damme) | not formalised: interpretation |
| Definition 3.35 | entropy | `LogitMixtures.entropy` (project 02) |
| p. 41 | the uniform distribution has the highest entropy | `LogitMixtures.claim_3_8_uniform` (project 02) |
| Proposition 3.36 | logit iff perturbed utility with cost `-H` | `LogitMixtures.proposition_3_36` (project 02) |
| Definition 3.37 | additive perturbed utility (APU), steep cost | `IsCost`, `marginal`, `IsSteep`, `APURep`, `HasAPU`, `HasSteepAPU`, `apuRep_iff` |
| p. 42 | APU generalises the entropy model | `claim_3_8_logit`, `claim_3_8_entropy_steep` |
| Definition 3.37, addition | every `v` and every lower semicontinuous `φ` define exactly one APU model | `claim_3_8_exists`, `claim_3_8_solution_unique` |
| p. 42 | APU always satisfies Regularity (any `X`) | `claim_3_8_regularity` |
| p. 42 | APU and ARU are different classes | `claim_3_8_aru_not_apu`, `claim_3_8_apu_not_aru` |
| p. 42 | logit is in the intersection | `claim_3_8_logit_intersection` |
| p. 42 | steep cost implies Positivity (any `X`) | `claim_3_8_steep_positivity` |
| p. 42 | the entropy cost is steep | `claim_3_8_entropy_steep` |
| p. 42 | logarithmic costs are steep (Harsanyi) | `claim_3_8_log_steep`, `claim_3_8_log_instance` |
| p. 42 | quadratic costs are not steep | `claim_3_8_quadratic_not_steep`, `claim_3_8_quadratic_exists` |
| p. 42 | with quadratic costs Positivity can fail | `claim_3_8_quadratic_positivity`, `claim_3_8_quadratic_zero` |
| p. 42 | quadratic cost is sparsemax (projection on the simplex) | `claim_3_8_sparsemax` |
| p. 42 | the first-order condition | `claim_3_8_foc`; without steepness `IsBest.exists_multiplier` |
| p. 42 | the relation on item-menu pairs has an additive representation iff APU with steep cost | `HasAdditiveRep`, `claim_3_8_additive` (with Positivity); false as printed: `claim_3_8_additive_printed_false` |

## Section 3.8: Acyclicity (pp. 42-43)

| Source | Claim | Lean |
| --- | --- | --- |
| Axiom 3.38 | Acyclicity | `Acyclicity`; for a family of menus `AcyclicOn`, `acyclicity_iff_univ` |
| p. 42 | Acyclicity guarantees an additive representation | `claim_3_8_additive_iff`, `HasAdditiveRep.acyclicity` |
| p. 43 | xylophones and accordions: the sum of the weights does not depend on the pairing | `claim_3_8_instruments` |
| p. 43 | `ρ(x, A) ≥ ρ(y, A)` iff `ρ(x, B) ≥ ρ(y, B)`; Example 2.5 | `claim_3_8_no_reversal`, `claim_3_8_example_2_5` |
| p. 43 | `ρ(x, A) ≥ ρ(x, B)` iff `ρ(y, A) ≥ ρ(y, B)` | `claim_3_8_menu_ranking` |
| p. 43 | the two rankings are represented by `v` and by the multipliers | `claim_3_8_rankings` |
| Theorem 3.39 | `X` finite, Positivity: APU with steep cost iff Acyclicity | `theorem_3_39`; necessity for any `X`: `claim_3_8_steep_acyclicity`; with a continuous real-valued cost: `theorem_3_39_cost`; steepness is free: `theorem_3_39_not_steep` |
| p. 43 | Positivity can be dropped by weakening Acyclicity | `WeakAcyclicity` (our axiom), `claim_3_8_without_positivity` |
| p. 43 | finiteness of `X` can be relaxed by adding continuity and richness | not formalised: the book gives no statement |
| p. 43 | on binary menus Acyclicity holds iff there is a Fechnerian representation | `IsFechnerian`, `claim_3_8_binary_acyclicity` (finite `X`, no further condition) |
| p. 43 | the Fechnerian property of APU | `claim_3_8_apu_fechnerian`, `claim_3_8_fechnerian_instance` |
| p. 43 | the uniqueness properties are inherited from the Fechnerian model | only the reduction: the utility of an APU model with Positivity is a Fechnerian utility (`claim_3_8_apu_fechnerian`); uniqueness of Fechnerian utilities is Theorem 3.21 |
| p. 43 | APU does not explain the blue bus and the red bus | `claim_3_8_buses`, `claim_3_8_bus_shares` |
| p. 43 | coordination games (Flynn and Sastry), models with attributes | not formalised: references |

## Section 3.9: single crossing (p. 43)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 43 | preferences in single-crossing order, SCRU | `SingleCrossing`, `SCRURep`, `scruRep_iff_chain` |
| Axiom 3.40 | Centrality | `Centrality` |
| Theorem 3.41 | SCRU iff Regularity and Centrality | `theorem_3_41`; the parts `SCRURep.regularity`, `SCRURep.centrality`, `theorem_3_41_exists` |
| Theorem 3.41 | the distribution is unique | `theorem_3_41_unique`, `theorem_3_41_existsUnique`; only among SCRU representations: `claim_3_9_other_representation` |
| p. 43 | without the premise `ρ(y, {x, y, z}) > 0` the axiom characterizes random utility with single-peaked preferences | `StrongCentrality`, `SinglePeaked`, `singlePeaked_iff`, `claim_3_9_single_peaked`, `claim_3_9_single_peaked_instance` |
| p. 43 | that axiom is stronger than Centrality | `StrongCentrality.centrality`, `claim_3_9_strong_is_stronger` |

Chapter 3 ends on p. 43. These sections make no claim on computational complexity or on the
correctness of an algorithm.
