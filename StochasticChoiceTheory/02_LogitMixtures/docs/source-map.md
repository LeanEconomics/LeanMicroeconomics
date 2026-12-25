# Source map: Logit, mixed logit and nested logit (Chapter 3, first part)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Sections 3.1-3.5 except 3.2.2, Proposition 3.36 (pp. 29-41) and Appendix A.3.1 (pp. 167-168). Lean names are relative to `Strzalecki.LogitMixtures`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 3.1.1-3.1.2: logit and Luce (p. 29)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 29 | logit is ARU with i.i.d. TIEV shocks (any set `X`, noise parameter `lam`) | `IsIIDGumbel`, `HasLogit`, `hasLogitRep_iff` |
| Theorem 3.1 | the logit formula | `theorem_3_1` |
| p. 29 | logit exists for every `v` and every set `X` | `claim_3_1_logit_exists` |
| Definition 3.2 | Luce representation | `IsLuceRep`, `isLuceRep_iff` |
| p. 29 | `w` is unique up to a positive factor | `claim_3_1_luce_unique` |
| p. 29 | `v` in logit is unique up to a constant | `claim_3_1_logit_unique` |
| p. 29, fn 1 | models that build on Luce | not formalised: list of references |

## Section 3.1.3: axioms (p. 30)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 30 | the distribution on `A` is the conditional of the distribution on `X` | `claim_3_1_conditional` |
| Axiom 3.3 | Luce's IIA | `LuceIIA`; without division `LuceIIACross`, `luceIIA_iff_cross` |
| p. 30 | the test of Hausman and McFadden | not formalised: statistical remark |
| Axiom 3.4 | Luce's choice axiom, `ρ(A, B)` | `ChoiceAxiom`, `chosenFrom` |
| p. 30, fn 2 | the two axioms are equivalent with or without positivity | `claim_3_1_axioms_equivalent` (product form); false as printed: `claim_3_1_footnote_2_printed_false` |
| Theorem 3.5 | (i)-(iv) are equivalent, any `X` | `theorem_3_5`; with the functions: `theorem_3_5_log`, `hasLogit_iff_isLuceRep` |

## Section 3.1.4: the noise parameter (pp. 30-31)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.1) | logit with noise parameter, and the converse | `equation_3_1` |
| p. 31 | `lam → 0`: argmax with ties broken uniformly | `claim_3_1_noise_zero`, `tendsto_softmax_zero` |
| p. 31 | `lam → ∞`: uniform choice | `claim_3_1_noise_infinity` |
| p. 31 | instance of the families in the two limits | `claim_3_1_noise_instance` |

## Section 3.1.5: social surplus (p. 31)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 3.6, (3.2) | log-sum formula, corrected by `lam γ` | `proposition_3_6`; centred shocks: `proposition_3_6_centred`; `proposition_3_6_printed_false` |
| p. 31 | welfare grows without bound with the number of goods | `claim_3_1_welfare_bound`, `claim_3_1_welfare_unbounded`; needs a lower bound on `v`: `claim_3_1_welfare_printed_false` |

## Section 3.1.6: another form of IIA (p. 31)

| Source | Claim | Lean |
| --- | --- | --- |
| Axiom 3.7 | GNP's IIA | `GNPIIA` |
| Theorem 3.8 | Luce implies the axiom (no richness) | `theorem_3_8_necessity` |
| Theorem 3.8 | the axiom implies Luce, with our richness condition `IsRich` | `theorem_3_8_sufficiency`, `theorem_3_8`; instance `theorem_3_8_instance` |
| Theorem 3.8 | some richness is needed | `theorem_3_8_richness_needed` |

## Section 3.2.1: i.i.d. ARU (pp. 31-32)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 3.9 | i.i.d. ARU (joint independence) | `IIDShocks`, `IIDARURep`, `HasIIDARU`, `HasIIDARU.hasARU` |
| p. 31 | every distribution with a density gives such a model, for every `v` and `X` | `exists_iidARU` |
| p. 31 | logit is a special case | `claim_3_2_logit` |
| p. 31 | i.i.d. normal shocks | `claim_3_2_probit` |
| p. 31 | axiomatizing the class is an open question | not formalised: remark |
| (3.3) | `ρ(x, y) = F(v(x) - v(y))`, the same `F` for all pairs | `equation_3_3`, `differenceCDF`, `differenceCDF_mono` |
| p. 32 | the difference of the shocks is symmetric | `claim_3_2_symmetric`, `differenceCDF_zero` |

## Section 3.2.2: identification (p. 32)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 3.10, fn 4 | identification of i.i.d. ARU | not here: project 03 |

## Section 3.2.3: blue bus-red bus (pp. 32-33)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 3.11 | fifty-fifty pairs imply equal `v` and `ρ(t, X) = 1/3` | `example_3_11`, `claim_3_2_half`, `claim_3_2_equal_shares` |
| p. 33 | `n` colours: the share of the train goes to zero | `claim_3_2_many_buses`; instance `claim_3_2_buses_instance` |
| Axiom 3.12 | Interchangeability | `Interchangeability` |
| p. 33 | i.i.d. ARU satisfies it (any density) | `claim_3_2_interchangeability`, `difference_small_pos`, `differenceCDF_eq_half` |
| Example 3.13 | four orders with weight 1/4: RU (and ARU) with `ρ(t, X) = 1/2` | `busOrder`, `busOrder_spec`, `busLaw`, `BusShares`, `example_3_13` |
| p. 33 | these probabilities are not i.i.d. ARU | `claim_3_2_paradox` |
| p. 33 | independent shocks `±10`, `±1`, `0` (discrete) | `example_3_13_printed` |
| p. 33 | "explained by ARU with independent but not identical" shocks | `example_3_13_independent` (smooth shocks), `claim_3_2_independent` |

## Section 3.3: mixed logit (pp. 33-34)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 3.14 | mixed logit | `MixedLogitRep`, `HasMixedLogit`, `claim_3_3_exists`, `claim_3_3_logit` |
| p. 34 | every mixed logit is RU (also ARU), with `U = v + ε` | `claim_3_3_ru` |
| Proposition 3.15 | mixed logit is dense in RU, any `X` | `proposition_3_15` |
| p. 34 | the same for mixed i.i.d. probit and any i.i.d. ARU | `proposition_3_15_general`, `claim_3_3_mixed_probit`, `MixedShockRep` |
| p. 34 | the random `v` is not an RU representation of `ρ` | `claim_3_3_not_ru`; not always: `claim_3_3_not_ru_printed_false` |
| p. 34 | mixture models (finite) | `mixSCF`, `IsMixture` |
| p. 34 | mixtures of deterministic Sen-α rules = RU (finite `X`) | `claim_3_3_sen` |
| p. 34 | mixtures of logits are mixed logit | `claim_3_3_logit_mixture` |
| p. 34 | RU is closed under mixtures, any `X` | `claim_3_3_ru_closed` |
| p. 34 | logit and i.i.d. ARU are not | `claim_3_3_not_closed` |
| p. 35 | mixed logit in the bus example: as close to `1/2` as desired, never `1/2` | `claim_3_3_buses`, `claim_3_3_buses_limit`, `claim_3_3_strictly_regular` |

## Section 3.4: nested logit (p. 35)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 35 | inclusive value `V_lam(A)`; the display omits `lam γ` | `inclusiveValue`, `proposition_3_6`; harmless: `claim_3_4_constant` |
| p. 35 | nested logit, two stages | `nestedProb`, `nestedLogit`, `claim_3_4_two_stages`, closed form `nestedProb_eq` |
| p. 35 | equal noise parameters, or one nest: logit | `claim_3_4_equal_noise`, `claim_3_4_one_nest` |
| p. 35, fn 5 | RU if `lam₁ ≥ lam₂` (any `X`, any `v`) | `claim_3_4_nested_hasRU` |
| p. 35, fn 5 | RU for all `v` iff `lam₁ ≥ lam₂` | `footnote_5`; for one `v`: `footnote_5_printed_false` |
| p. 35 | shocks correlated within a nest, not across nests | `claim_3_4_correlated_within`, `claim_3_4_independent_across` |
| p. 35 | social surplus of nested logit | `claim_3_4_surplus` |
| p. 35 | nested logit and the buses | `claim_3_4_buses`, `claim_3_4_buses_limit` |
| pp. 35-36 | other approaches, axioms for nested logit | not formalised: references |

## Section 3.5: other models with correlated shocks (p. 36)

| Source | Claim | Lean |
| --- | --- | --- |
| Figure 3.2 | RU = ARU = closure(mixed logit), finite `X` | `claim_3_5_closure`, `claim_3_5_ru_closed` |
| Figure 3.2 | logit and i.i.d. probit are i.i.d. ARU, logit is nested logit, nested logit is not i.i.d. | `claim_3_2_logit`, `claim_3_2_probit`, `claim_3_4_equal_noise`, `claim_3_4_not_iid` |
| Figure 3.2 | the other regions of the figure | not formalised: informal picture |
| 3.5.1 | multivariate probit | not formalised: definition and remark on simulation; i.i.d. case `claim_3_2_probit` |
| 3.5.2 | nested logit is ARU with correlated shocks | `claim_3_5_nested_shocks`, `exists_stable` |
| 3.5.2 | GEV is dense in RU (Dagsvik) | not formalised: out of scope |

## Section 3.8: perturbed utility, the entropy cost (pp. 41-42)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 3.34 | perturbed utility | `IsProbOn`, `PURep` |
| Definition 3.35 | entropy | `entropy`, `entropy_eq_sum` |
| p. 41 | the uniform distribution has the highest entropy | `claim_3_8_uniform` |
| Proposition 3.36 | logit iff PU with cost `-H`, any `X` | `proposition_3_36`; instance `claim_3_8_entropy_instance` |
| Proposition 3.36 | with a noise parameter; the optimal value is the log-sum | `proposition_3_36_noise`, `entropy_bound` |
| Definition 3.37 onwards | additive perturbed utility | not here: project 04 |

## Appendix A.3.1: GEV (pp. 167-168)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 167 | the distribution function `exp(-H(e^{-ε}))`, homogeneity | `IsGEV`, `IsHomogeneousOn` |
| p. 167 | such a function is a distribution function with a density for every admissible `H` | not formalised: out of scope; proved for logit and nested logit (`claim_A_3_1_nested`) |
| p. 168 | `ρ(x, X) = α⁻¹ ∂ log H(e^v)/∂v_x` | `claim_A_3_1_choice` |
| p. 168 | consumer surplus, corrected | `claim_A_3_1_surplus`; `claim_A_3_1_surplus_printed_false`, `claim_A_3_1_printed_gradient` |
| p. 168 | the choice probabilities are the gradient of the surplus | `surplus_hasDerivAt` |
| p. 168 | logit: `H = ∑ t^α` | `claim_A_3_1_logit` |
| p. 168 | the nested `H` is homogeneous and coercive | `claim_A_3_1_homogeneous`, `claim_A_3_1_coercive` |
| pp. 167-168 | signs of the mixed partial derivatives, corrected | `mixedPartial_nestedH`, `claim_A_3_1_signs`; `claim_A_3_1_signs_printed_false`, `claim_A_3_1_cross_nests`, `claim_A_3_1_logit_partials`; `α₁ > α₂`: `claim_A_3_1_reversed` |
| p. 168 | nested logit is GEV and has an RU representation for `α₁ < α₂` | `claim_A_3_1_nested` (`α₁ ≤ α₂`) |
