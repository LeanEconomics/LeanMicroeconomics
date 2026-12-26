# Source map: Fechnerian models and stochastic transitivity (Sections 3.2.2, 3.6 and 3.7)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Sections 3.2.2, 3.6 and 3.7 (pp. 32, 36-41) and Appendix A.3.2-A.3.4 (pp. 168-170). Lean names are relative to `Strzalecki.FechnerTransitivity`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 3.2.2: identification of i.i.d. ARU (p. 32)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 32 | positive density of the shocks | `PositiveDensity`, `positiveDensity_iff`, `hasPositiveDensity_iff_law` |
| Proposition 3.10 | `v₂ = α v₁ + β` and `F₂(t) = F₁(α⁻¹ t)` | `proposition_3_10`; uniqueness of `α`, `β`: `proposition_3_10_scale`; instance `proposition_3_10_instance` |
| p. 32 | "unique up to": the affine transformations are possible; the mean of the shocks cancels out | `claim_3_2_affine` |
| p. 32 | `(v, ε)` is not identified within ARU | project 01: `RandomUtility.claim_2_4_utility_not_identified` |
| p. 32 | within the normal distributions `F` gives the shocks up to the mean | `claim_3_2_normal` |
| p. 32, fn 4 | not in general; an example with positive densities | `claim_3_2_not_identified`, `differenceCDF_eq_iff`, `exists_charFun_bounded_support` |
| p. 32, fn 4 | the example in Feller's book; the exact uniqueness properties of the shocks | not formalised: reference and open question |

## Section 3.6: Fechnerian models (pp. 36-39)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 36 | only the restriction to binary menus matters | `claim_3_6_binary`, `exists_scf_of_binary` |
| Definition 3.16 | Fechnerian representation | `utilityDifferences`, `FechnerRep`, `HasFechnerRep`, `exists_fechnerian`; instance `fechnerRep_instance` |
| p. 37 | an S-shaped `F` gives an S-shaped psychometric function | `claim_3_6_s_shape` (linear `v`) |
| p. 37 | i.i.d. ARU with positive density is Fechnerian | `claim_3_6_iid_fechnerian`, `claim_3_6_iid_instance`; positivity is needed: `claim_3_6_positive_density_needed` |
| p. 37 | for finite `X` every Fechnerian model is of this form | false: `claim_3_6_finite_printed_false`; two alternatives: `claim_3_6_two_options` |
| p. 37, fn 7 | the uniform distribution is not decomposable | `footnote_7` |
| p. 37 | for infinite `X` the class is richer | `example_A_2` |
| p. 37 | RU is not Fechnerian in general | `claim_3_6_ru_not_fechnerian` |
| p. 37, fn 6 | names in the early literature | not formalised: historical remark |
| Example 3.17 | just-noticeable difference | `jndF`, `claim_3_6_jnd_exists`, `example_3_17`, `example_3_17_instance`, `example_3_17_degenerate` |
| p. 37 | semiorders | `claim_3_6_semiorder` |
| p. 37 | interval orders | `claim_3_6_interval_order` |
| p. 37 | Weber's law; just-noticeable differences that depend on the size of the menu | not formalised: references |
| Example 3.18 | constant-error model | `constantErrorF`, `claim_3_6_constant_error_exists`, `example_3_18`, `example_3_18_instance`, `example_3_18_two_levels` |
| Figure 3.3 | graphs of the two step functions | not formalised: figure |
| Axiom 3.19 | Quadruple condition; it is necessary | `QuadrupleCondition`, `claim_3_6_quadruple_necessary` |
| Axiom 3.20 | Richness | `Richness` |
| p. 38 | Richness implies that `X` is infinite | `claim_3_6_richness_infinite`; `claim_3_6_richness_infinite_printed_false` |
| p. 38 | convention `ρ(x, x) = 1/2` | `SCF.binary_self` (project 01) |
| Theorem 3.21 | under Richness: continuous Fechnerian representation iff Quadruple condition | `theorem_3_21` |
| Theorem 3.21 | uniqueness | `theorem_3_21_unique`; converse `FechnerRep.affine` |
| Axiom 3.22 | Acyclicity | `Acyclicity` |
| p. 39 | Acyclicity is necessary, any `X` | `claim_3_6_acyclicity_necessary` |
| Theorem 3.23 | finite `X`: Fechnerian iff Quadruple condition and Acyclicity | `theorem_3_23`; without finiteness: `theorem_3_23_printed_false` |
| Theorem 3.23 | the Quadruple condition is redundant | `claim_3_6_acyclicity_quadruple`, `theorem_3_23_acyclicity` |

## Appendix A.3.2: proof of Proposition 3.10 and Example A.2 (pp. 168-169)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 168 | the two representations are Fechnerian and satisfy Richness | `claim_3_6_iid_fechnerian`, `FechnerRep.richness` |
| p. 168 | `F` is strictly increasing if the density is positive ("why?") | `claim_A_3_2_strictMono` |
| p. 168 (i) | same `F`: `v` is unique up to a constant | `claim_A_3_2_same_shocks` |
| p. 168 (ii) | same `v`: `F₁ = F₂` on the utility differences | `claim_A_3_2_same_utility` |
| p. 168 | for finite `X` there is no uniqueness as in Theorem 3.21 | `claim_A_3_2_finite_not_unique` |
| p. 169 | the characteristic function of a difference is `|φ|²` | `charFun_differenceLaw` |
| p. 169 | the characteristic function of the uniform distribution is `sin(t)/t`, which takes negative values | `claim_A_3_2_sinc`, `sinc_neg` |
| Example A.2 | Fechnerian, satisfies Richness, not i.i.d. ARU | `example_A_2`, `differenceRep_of_iid`, `uniform_scaled_not_difference` |

## Appendix A.3.3: proof of Theorem 3.21 (pp. 169-170)

| Source | Claim | Lean |
| --- | --- | --- |
| (A.1) | Debreu's theorem: existence of `v` | `DifferenceRep`, `claim_A_3_3_debreu` |
| p. 169 | the function `F` from ordinal uniqueness | `DifferenceRep.exists_fechnerRep`, `differenceRep_iff` |
| p. 169 | Debreu's theorem: `v₂ = α v₁ + β` | `claim_A_3_3_debreu_unique` |
| p. 169 | an increasing function with the intermediate value property is continuous | `claim_A_3_3_monotone_continuous` |
| pp. 169-170 | the four cases: the values of `F` form an interval | `claim_A_3_3_interval`, `FechnerRep.continuousOn` |

## Appendix A.3.4: proof of Theorem 3.23 (p. 170)

| Source | Claim | Lean |
| --- | --- | --- |
| (A.2) | Scott's theorem: existence of `v`, finite `X` | `claim_A_3_4_scott`, `Acyclicity.balanced` |
| p. 170 | the function `F` | `DifferenceRep.exists_fechnerRep` |

## Section 3.7: stochastic transitivity (pp. 39-41)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 39 | stochastic preference `x ≽* y` iff `ρ(x, y) ≥ 1/2` | `Strzalecki.StochasticRisk.StochPref`; `stochPref_refl`, `stochPref_total`, `not_stochPref_iff` |
| p. 39 | weak, moderate and strong stochastic transitivity | `Strzalecki.StochasticRisk.WST`, `MST`, `Strzalecki.StochasticRisk.SST` |
| p. 39 | the three notions are ordered by strength (implicit in their names) | `claim_3_7_sst_mst`, `claim_3_7_mst_wst`; not conversely: `claim_3_7_mstPlus_not_sst`, `claim_3_7_wst_not_mst` |
| p. 39 | WST is transitivity of `≽*` | `claim_3_7_wst_iff_transitive` |
| p. 39 | WST does not imply RU | `claim_3_7_wst_not_ru` |
| p. 39 | RU can violate WST | `claim_3_7_ru_not_wst` |
| Example 3.24 | Condorcet paradox: `ρ(x, y) = ρ(y, z) = ρ(z, x) = 2/3`, WST fails | `example_3_24`, `exists_condorcet`, `condorcetLaw`, `condorcetOrder_spec` |
| Example 3.24 | reading as vote shares in a population | not formalised: interpretation of `μ` |
| Example 3.25 | intransitive dice: the probabilities are `5/9`, not `2/3`; WST fails | `example_3_25`, `exists_dice`, `diceSides`, `diceUtility`, `diceLaw`; `example_3_25_printed_false` |
| p. 40 | Fechnerian models satisfy WST | `claim_3_7_fechner_wst` |
| p. 40 | Fechnerian models satisfy SST ("why?") | `claim_3_7_fechner_sst` |
| p. 40 | SST is satisfied by a wider class than the Fechnerian models | `claim_3_7_wider_class` |
| Definition 3.26 | simple scalability | `SimpleScalabilityRep`, `HasSimpleScalability`, `SimpleScalabilityRep.half_le_iff` |
| p. 40 | Fechnerian representations are a special case | `claim_3_7_fechner_scalable` |
| Axiom 3.27 | SST⁺, a strengthening of SST | `SSTPlus`, `SSTPlus.sst`, `claim_3_7_sst_not_sstPlus` |
| Axiom 3.28 | Substitutability | `Substitutability` |
| Axiom 3.29 | Tversky's IIA | `TverskyIIA` |
| p. 40 | Tversky's IIA is a singleton version of GNP's IIA (Axiom 3.7) | `claim_3_7_gnp_singleton` |
| Proposition 3.30 | SST⁺, Substitutability, Tversky's IIA and simple scalability are equivalent | `proposition_3_30`; steps `SSTPlus.substitutability`, `Substitutability.tverskyIIA`, `TverskyIIA.simpleScalability`, `SimpleScalabilityRep.sstPlus` |
| p. 40 | moderate utility | `ModerateUtilityRep`, `HasModerateUtilityRep`, `RatioRep`, `IsDistanceMetric`, `utilityRatios`; `moderateUtilityRep_instance` |
| p. 40 | `F` is "defined on an appropriate domain" | `claim_3_7_domain_needed`; the whole real line if all probabilities are positive: `proposition_3_32_positive` |
| Axiom 3.31 | MST⁺ | `MSTPlus` |
| p. 40 | MST⁺ is slightly stronger than MST | `claim_3_7_mstPlus_mst`, `claim_3_7_mst_not_mstPlus`; implied by SST: `claim_3_7_sst_mstPlus` |
| Proposition 3.32 | `X` finite: MST⁺ iff moderate utility | `proposition_3_32`; `proposition_3_32_necessary` (any `X`), `proposition_3_32_sufficient`; the restriction on `X` matters: `proposition_3_32_infinite_fails` |
| p. 41 | a representation of WST with a semimetric | `claim_3_7_wst_semimetric`, `IsDistanceSemimetric` |
| Axiom 3.33 | Triangle | `TriangleAxiom` |
| p. 41 | Triangle is necessary for RU on binary menus | `claim_3_7_triangle_necessary`, `claim_3_7_regularity_triangle` |
| p. 41 | Triangle is not sufficient for RU on binary menus | `claim_3_7_triangle_not_sufficient`; sufficient for at most three alternatives: `claim_3_7_triangle_three` |
| p. 41 | Triangle gives an extension to all menus with Regularity: false as printed | `claim_3_7_regular_extension_printed_false`; corrected: `claim_3_7_regular_extension` |
| p. 41 | experimental evidence; when transitivity is to be expected; blue bus-red bus | not formalised: informal remarks |
