# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative
to `OR.NashSolution`). Page references are to the printed book (Martin J. Osborne and Ariel
Rubinstein, *A Course in Game Theory*, MIT Press, 1994). Items marked "false as printed" are
errors in the printed text; the others are departures that make an informal claim precise, fill
a gap in a proof or state hypotheses explicitly.

## §15.1-§15.2.1: bargaining problems, Definitions 300.1-301.2 (pp. 299-302)

1. **Representation of preferences (Definition 300.1).** The book's
   primitive is a pair of continuous preference relations on the set L(X) of all lotteries over
   X satisfying the von Neumann–Morgenstern assumptions, and it asserts (p. 300) that these are
   represented by expected values of continuous uᵢ : X → ℝ. Here the continuous vNM utilities
   uᵢ are taken as data (`BargainingProblem.u`, `BargainingProblem.continuous`) and the
   preferences are the expected-utility relations they induce on two-point lotteries
   p · x ⊕ (1 − p) · y (`Lottery2`, `EUPref`, `BargainingProblem.Pref`); the chapter never
   compares any other lotteries. The book's justification, the vNM representation theorem, is
   proved separately for simple (finitely supported) lotteries over a topological X
   (`claim_15_1_b`, `claim_15_1_b_iff`, bridge `claim_15_1_b_lottery2`): MWG's axioms
   (rationality, continuity, independence) give an expected utility representation (Kreps's
   mixture-space theorem), and continuity in the sure prize ({x | x ≿ L}, {x | L ≿ x} closed,
   implied by continuity on L(X) in the weak topology) makes U continuous. Compactness of X is
   not needed. Lotteries with infinite support are not used.
   A problem is the tuple ⟨X, D, ≿₁, ≿₂⟩, not the utilities: two `BargainingProblem`s are
   identified by `SamePrefs` (same D, same relations on two-point lotteries), which holds iff
   the utilities differ by positive affine transformations (`samePrefs_iff_affine`, the vNM
   uniqueness theorem on two-point lotteries, proved here). Accordingly a bargaining solution
   (Definition 301.1) is required to take equal values on `SamePrefs` problems
   (`IsBargainingSolution`, `isBargainingSolution_iff_affine`), and (301.3) depends only on
   the preferences (`isNashSolution_congr`). The book's bullets in preference language are
   `IsBargainingData`, equivalent to the structure's utility-form fields (`definition_300_1`).
   X is a compact topological space (the field `compact`), the agreement set itself rather
   than a subset of a Euclidean space; a sure agreement x is the degenerate lottery `sure x`.
2. **Claim of p. 301 (claim_15_1_g).** The book says problems with "different agreement sets
   and preference relations" can give the same ⟨U, d⟩; the instance proved has the same
   agreement set and different preference relations (`claim_15_1_g`: the triangle pie and the
   same problem with the players' roles exchanged). Not an error.
3. **Definition 301.2 presupposes existence and uniqueness.** "The Nash solution is a
   bargaining solution that assigns … an agreement x* for which (301.3)" is well-defined only
   once exactly one x* satisfies (301.3); this is Proposition 302.1(b). Here (301.3) is the
   predicate `IsNashSolution`, and `IsNashBargainingSolution` is the property of a bargaining
   solution; its instance (`nashBargainingSolution_isNash`) comes with Proposition 302.1(b).
4. **Claim of p. 300 (claim_15_1_c).** "Every lottery is equivalent for both players to some
   agreement" is proved for lotteries with finite support (`claim_15_1_c`), the lotteries that
   can be formed from the two-point lotteries of the convexity assumption.

## §15.2.2-§15.2.3: characterization, risk aversion (pp. 302-304)

5. **Proposition 302.1(a), positivity of uⱼ(x*) (p. 303).** In the second direction the
   proof divides by uⱼ(x*) without showing uⱼ(x*) > 0. True and proved first
   (`IsNashSolution.gain_pos`): if uⱼ(x*) = uⱼ(D), take y with uₖ(y) > uₖ(D) for both k; for
   every p > 0, (y, p) is an objection of j, so i's counterobjection gives uᵢ(y) − uᵢ(D) ≤
   p (uᵢ(x*) − uᵢ(D)) for all p ∈ (0, 1], false for p = gᵢ(y)/(gᵢ(y) + gᵢ(x*)). The book's
   passage from "for all p > uᵢ(x*)/uᵢ(x)" to the ratio inequality (a limit) is replaced by
   an explicit p strictly between the two ratios (`isNashSolution_iff_isMax`). The theorem is
   stated for every representation with uᵢ(D) = 0 (`proposition_302_1_a`) and, without
   normalisation, with the gains uᵢ − uᵢ(D) (`isNashSolution_iff_isMax`).
6. **Proposition 304.1, continuity step (p. 304).** From z* ≻₁ p · x′ the book infers
   z* ≻′₁ p · x′ "since ≿′₁ is at least as risk-averse as ≿₁", but the definition only transfers
   indifferences x ∼₁ L. The proof (`proposition_304_1`) takes q = (u₁(z) − u₁(D))/(u₁(x′) −
   u₁(D)) ∈ (p, 1), so z ∼₁ q · x′, hence z ≿′₁ q · x′, and q · x′ ≻′₁ p · x′ because x′ ≻′₁ D
   (x′ is the Nash solution of the second problem, `IsNashSolution.gain_pos`). The proof also
   uses the midpoint agreement z directly (z ≺₁ x′ already), so the book's Pareto-efficient
   z* ≿ᵢ z is not needed; the strict inequality u₁(x)u₂(x) > u₁(x′)u₂(x′) uses the uniqueness of
   the maximiser (Proposition 302.1(b)), and the strict quasi-concavity step is the AM-GM
   inequality (a b′ + a′ b)² ≥ 4 a b a′ b′.
7. **"At least as risk-averse" on two-point lotteries (pp. 303-304).** The book quantifies over
   all L ∈ L(X); with the representation of correction 1 it quantifies over two-point
   lotteries (`AtLeastAsRiskAverse`). The claimed equivalence with the standard definition
   (`claim_15_2_c`) holds in this form, given that u₁(X) is convex (true for a bargaining problem,
   `BargainingProblem.convex_range_u`); the "standard definition" is made precise as
   u′₁ = ψ ∘ u₁ with ψ strictly increasing and concave on u₁(X), and bridged to MWG's
   Proposition 6.C.2(ii) (`atLeastAsRiskAverse_iff_moreRiskAverseII`, with S = u₁(X) and the
   identity as the less risk-averse utility). In Proposition 304.1 the second problem is a
   `BargainingProblem` with the same D and the same ≿₂ (relation equality on two-point
   lotteries), as the book states.

## §15.3.1-§15.3.2: axioms, Lemmas 306.1 and 307.1, Proposition 307.2 (pp. 305-308)

8. **Lemma 306.1, proof (p. 306).** The proof supposes that "φ(x*) is not the Nash solution
   of ⟨X, D, ≿₂, ≿₁⟩", but the objection (x, p) it then uses (p · x ≻ᵢ φ(x*), p · φ(x*) ≺ⱼ x) is
   one in the original problem ⟨X, D, ≿₁, ≿₂⟩. Proved as corrected: φ(x*) satisfies (301.3)
   for ⟨X, D, ≿₁, ≿₂⟩ (`IsSymmetryFunction.isNashSolution`); the conclusion φ(x*) = x* then
   needs the uniqueness half of Proposition 302.1(b), which the book uses without citing it
   (`lemma_306_1`, via `BargainingProblem.eq_nashSolution`).
9. **IIA must assume a bargaining problem (p. 306).** A bargaining solution is defined only
   on bargaining problems, so F(X, D, ≿'ᵢ, ≿ⱼ) is meaningful only if ⟨X, D, ≿'ᵢ, ≿ⱼ⟩ is one;
   an arbitrary modification ≿'ᵢ need not be convex. In `IsIIAModification` the modified tuple
   is a `BargainingProblem` with the same D and the same ≿ⱼ (as relations on two-point
   lotteries). The proof of Lemma 307.1 also uses, without comment, a q ≥ p with q · x ∼ᵢ x* and
   a q with x ∼ᵢ q · x*; they are given explicitly as utility ratios (`claim_15_3_c`,
   `claim_15_3_d`). `claim_15_3_d` needs x* ≻ᵢ D (true for the Nash solution,
   `IsNashSolution.gain_pos`). In the second half of the proof, x ≾ᵢ x* follows from the
   counterobjection p · x* ≿ᵢ x itself; Pareto efficiency of x* is not needed.
10. **Lemma 307.1, index slip (p. 307).** "for every objection of either i or j to x* in
   ⟨X, D, ≿'₁, ≿₂⟩" should read ⟨X, D, ≿'ᵢ, ≿ⱼ⟩. The lemma is proved for a general player i
   (`nashSolution_eq_of_isIIAModification`, `lemma_307_1`).
11. **Proposition 307.2 Step 2: the intermediate problem (p. 308).** IIA is applied through
    ⟨X, D, ≿₁, ≿'₂⟩, but only ⟨X, D, ≿'₁, ≿'₂⟩ is checked to be a bargaining problem. True and
    proved (`BargainingProblem.step2Mid`, `claim_15_3_h`): in the coordinates (v₁, u'₂) its
    utility set is {w ≥ 0 : w₁ ≤ v₁(B₁), w₂ ≤ g(w₁)} with g(a) = 2 − a for a ≤ 1 and g = the
    efficient frontier for a ≥ 1; g is concave because the frontier is concave and lies below
    2 − a with equality at a = 1 (Step 1) (`midBound_concave`, `mid_convex`, `mid_surj`).
    Direction of the two IIA applications: the first has base ⟨X, D, ≿'₁, ≿'₂⟩ with ≿₁ as the
    modified relation of player 1, the second base ⟨X, D, ≿₁, ≿'₂⟩ with ≿₂ as the modified
    relation of player 2 (the book lists the second pair in the other order).
12. **Proposition 307.2 Step 2: the preferences ≿'₁, ≿'₂ (p. 308).** The book specifies ≿'ᵢ by
    conditions on efficient agreements and asserts that they "completely describe" vNM
    preferences and that the problem is "easy to verify" convex. Here they are constructed
    explicitly, u'ᵢ = ψᵢ ∘ vᵢ with vᵢ the normalised utilities and ψᵢ(s) = s (s ≤ 1),
    2 − f(s) (s ≥ 1), f the efficient frontier (`BargainingProblem.step2Util`, `step2U`,
    `paretoFrontier`). Facts the book does not mention are proved: continuity of the frontier
    on [0, vᵢ(Bᵢ)] (needed for the continuity of u'ᵢ in Definition 300.1;
    `continuousOn_paretoFrontier`), its strict monotonicity and concavity, and that the
    triangle is filled (intermediate value theorem on the frontier, `step2U_surj`). The
    construction satisfies the book's conditions and any problem satisfying them has the same
    preferences (`claim_15_3_e`); the book's φ is shown to be the utility swap
    (`claim_15_3_g`). Proposition 307.2 is stated for bargaining solutions
    (`IsBargainingSolution F`), as in the book; Step 2 does not use that hypothesis.
13. **Symmetry and lotteries (Definition 305.1, p. 305).** The condition L₁ ≿ᵢ L₂ ⇔
    φ(L₁) ≿ⱼ φ(L₂) is imposed on two-point lotteries, the lotteries of the representation
    (correction 1). This is not weaker than the book's condition on all of L(X): on two-point
    lotteries it already forces uⱼ ∘ φ = a uᵢ + b with a > 0 (`isSymmetryFunction_iff_affine`,
    via `BargainingProblem.affine_of_pref_iff`), which transfers to lotteries of any support. PAR is stated in the book's preference language (`SatisfiesPAR`) and
    shown equal to strong Pareto efficiency in utilities (`satisfiesPAR_iff`).
14. **Pie example (claim_15_3_b, p. 305).** "Two risk-neutral players split a pie": with the
    agreement set the efficient frontier {x₁ + x₂ = 1} plus D the convexity of Definition 300.1
    fails, so the example is taken with the triangle {x ≥ 0, x₁ + x₂ ≤ 1} (`trianglePie`); the
    symmetry function is φ(x₁, x₂) = (x₂, x₁) as stated.

## §15.3.2-§15.3.3: Nash's model, Exercises 309.1-310.2; Notes (pp. 308-310, 312)

15. **Nash's model needs non-degeneracy (p. 308).** The book's ⟨U, d⟩ model has only "U
    compact convex, d ∈ U". Then the maximiser of (v₁ − d₁)(v₂ − d₂) need not be unique: for
    U = {(t, 0) : t ∈ [0, 1]}, d = 0 the product vanishes on U (`nashModel_degenerate`).
    `NashProblem` adds a point v ∈ U with v ≫ d (true for every problem from Definition 300.1,
    `BargainingProblem.toNashProblem`, `claim_15_1_f`).
16. **The description of Nash's solution (pp. 308-309).** "The pair (v₁, v₂) of payoffs in U for
    which (v₁ − d₁)(v₂ − d₂) is highest" is false in Nash's model, where U may contain points
    below d in both coordinates: for U = conv{(−2, −2), (1, 0), (0, 1)}, d = 0, the point
    (−2, −2) has product 4, more than the solution characterised by the axioms
    (`exercise_309_1_printed_false`). The solution maximises the product over U ∩ {v ≥ d}
    (`IsNashPt`, `nashPt`, `exercise_309_1`). For the same reason the uniqueness proof cannot use
    the triangle {v ≥ 0, v₁ + v₂ ≤ 2} of Proposition 307.2 (U need not lie in it); it uses
    {v₁ + v₂ ≤ 2, vᵢ ≥ c} with c below U (`symBox`, `exercise_309_1_b`).
17. **Exercise 309.2(i) is false as printed (p. 309).** No bargaining solution different from
    the Nash solution satisfies SYM, IIA and strict individual rationality: these three axioms
    characterise the Nash solution in O&R's model too (`strictIR_characterization`,
    `exercise_309_2_printed_false`).

    *Audit of the formalisation.* The refutation is due to the mathematics, not to a
    formalisation narrower than the book. (a) Domain: a solution is any map from problems on
    every compact X to agreements (`BargainingSolution`); `exercise_309_2_printed_false` does not
    even require invariance under rescaling of utilities (`IsBargainingSolution`), so it rules
    out more maps than the book's solutions; SYM and IIA only relate problems on one and the
    same X, so the size of the domain plays no role. (b) Preferences: vNM utilities as data with
    `SamePrefs` = positive affine rescaling (correction 1) is the book's ⟨X, D, ≿₁, ≿₂⟩. (c) SYM:
    symmetry functions tested on two-point lotteries are exactly the book's
    (`isSymmetryFunction_iff_affine`, correction 13); φ is an arbitrary function, as in the book.
    (d) IIA: `IsIIAModification` is the two bullets of p. 306 word for word, with ≿ⱼ, D and the
    ranking of X unchanged and the modified tuple a bargaining problem (correction 9, needed for
    F to be defined there). (e) Strict IR: F ≻ᵢ D for both players. The physical set X, which
    O&R's model has and Nash's lacks, cannot be exploited: non-redundancy makes x ↦ u(x) a
    homeomorphism of X onto U (`BargainingProblem.isClosedEmbedding_uvec`), so a problem is ⟨U, d⟩ up to
    relabelling and rescaling. Candidates such as "the agreement z ∼ᵢ ½ · x*" satisfy SYM and
    strict IR but not IIA (IIA is checked at F's own value z, below x*).

    *Proof.* Let F satisfy the three axioms and take the problem ⟨X, D, ≿'₁, ≿'₂⟩ of Proposition
    307.2, Step 2 (utility set {w ≥ 0, w₁ + w₂ ≤ 2}). SYM (with the swap of `claim_15_3_g`) gives
    u'(z) = (t, t) for z = F(⟨X, D, ≿'₁, ≿'₂⟩), and strict IR gives t > 0. If t < 1, put
    κ = (1 + t)/2 and change player 2's utility to κ g_κ(u'₂), g_κ(b) = min(b/κ, 2 − κ(2 − b)):
    it equals u'₂ below z (t(1 + κ) ≤ 2κ) and is lower above, so it is an IIA modification at z
    (`kap_isIIAModification`) and F does not move; but the modified problem is symmetric under
    φ(a, b) = (g_κ(b), h_κ(a)) (h_κ = g_κ⁻¹; `kapSwap_isSymmetryFunction`), and φ(z) has
    u'₁ = t/κ ≠ t, contradicting SYM. So t = 1 and z = x* (`step2Problem_eq_of_strictIR`); the two
    IIA steps of Step 2 (`claim_15_3_h`) give F = Nash on every problem. PAR is never used.

    *Why Roth's theorem transfers (part (ii)).* O&R's IIA looks weaker than Nash's, but in
    utilities it is a special case of it: an IIA modification at x* pushes player i's normalised
    utility down above x* and leaves it unchanged below (`isIIAModification_gain_le`), so for a
    comprehensive utility set it is a contraction U' ⊆ U with u(x*) ∈ U', which is exactly the
    kind of contraction Roth's argument uses; and O&R's SYM is "symmetric up to rescaling", which
    is Nash's SYM combined with covariance, also an axiom in Roth's setting (`claim_15_3_j`). The
    κ-problem above is the O&R form of Roth's step: a contraction of the symmetric triangle above
    an inefficient symmetric point that is itself symmetric after rescaling, with the old point
    off its axis. So there is no difference to account for.

    Corrected statement (`exercise_309_2`): with weak individual rationality (F ≿ᵢ D) the
    solution F ≡ D is an example; with strict individual rationality only the Nash solution
    qualifies.
18. **Kalai–Smorodinsky solution, ratio form (p. 310).** u₁(x)/u₂(x) = u₁(B₁)/u₂(B₂) (uᵢ(D) = 0)
    is stated cross-multiplied in gains over D (`BargainingProblem.IsKS`); for Pareto efficient
    x the two forms agree (u₂(x) = 0 only at x = B₁, where the ratio is undefined and the
    cross-multiplied equation fails since u₁(B₁) u₂(B₂) > 0).
19. **Universes of the negative statements.** "Differs from the Nash solution" and "violates an
    axiom" (`claim_15_3_i`, `exercise_310_1_iv`, `exercise_310_2_iv`, `claim_15_3_k`) are witnessed
    by problems on subsets of ℝ² (`trianglePie`, `kitePie`) and are stated for solutions on
    `Type`; the positive statements hold for solutions on every universe.

## §15.4-§15.5: alternating offers, Howard's game form (pp. 310-312)

20. **The hypotheses of Exercise 130.2 are not checked (p. 310).** "Under assumptions
    analogous to A1–A4 this game has a unique subgame perfect equilibrium outcome": the book does
    not verify them for a bargaining problem in the sense of Definition 300.1, and assumes the
    pair (x*(α), y*(α)) exists and is unique. Both hold: project 06's `BkHyp` for the gains
    uᵢ − uᵢ(D) (`BargainingProblem.bkHyp`; project 06 values breakdown at 0, here D ∈ X with
    gain 0; weak and strong efficiency coincide, `bkEfficient_gain_iff`), X is preconnected
    (`preconnectedSpace`) and nontrivial (`nontrivial`), and exactly one efficient pair satisfies
    (130.1) (`claim_15_4_b`, `bkHyp_unique_pair`: existence by the intermediate value theorem on
    the efficient frontier, uniqueness by its concavity, `frontier_root_unique`). Then
    `claim_15_4_a` is project 06's `exercise_130_2`.
21. **"α ∈ [0, 1)" should be "α ∈ (0, 1)" (p. 310).** At α = 0 the conditions on the pair
    are met by x = y = z*, so "x*(α) ≻₁ y*(α) for all α ∈ [0, 1)" is false
    (`claim_15_4_c_printed_false`); for α ∈ (0, 1) it holds (`claim_15_4_c`). The step
    "x*(α) ≿₁ z* ≿₁ y*(α)", read off Figure 311.1, is proved from convexity of U
    (`one_le_normU_of_pair`, `bkPair_bounds`).
22. **Missing step in the proof of Proposition 310.3 (p. 311).** "x*(α_k) converge to z*
    (using non-redundancy)" needs that the utility map X → U is a homeomorphism (a continuous
    injection of the compact X into ℝ², `isClosedEmbedding_uvec`), and the convergence of
    utilities: in normalised utilities (vᵢ(z*) = 1) all four utilities of the pair lie in
    [1 − α, 1/(1 − α)] (`bkPair_normU_mem`), so they converge to 1
    (`BargainingProblem.tendsto_nash_of_normU`, `proposition_310_3`).
23. **The reading of Howard's game form (pp. 311-312).** The chance move precedes player
    1's last choice, so the outcomes are p · x and p · (p · y) = p² · y (`howardOut`,
    `howardForm`); this is the reading under which Proposition 312.1 holds (`proposition_312_1`).
    Under the reading with chance only inside the lottery p · y (outcomes x and p · y) the
    implementation fails: player 2 offers (B₂, 0), player 1 is indifferent between B₂ and D, and
    there is a subgame perfect equilibrium with outcome B₂ ≠ x* (`howardAlt_spe_outcome`,
    `howardAlt_not_implements`, instance `howardAlt_not_implements_trianglePie`).
24. **Howard's game form in project 09's framework; Proposition 312.1 has no proof (p. 312).**
    Project 09's extensive game forms have no chance moves and deterministic consequences. The
    chance move is folded into the consequences, which are the lotteries q · z = q · z ⊕ (1 − q) · D
    in canonical form (`lotCanon`, `lotCanon_eq_iff`) with expected-utility preferences
    (`howardPrefs`); player 1's last choice is made at the history (y, (x, p)) itself, which
    changes no outcome (for p > 0 his comparison after the chance move is that of p · x and
    p² · y; for p = 0 both choices give D). The Nash solution is the choice rule `nashRule`
    (condition (301.3) in the profile's preferences), equal to {x*} on every profile of a
    bargaining problem (`nashRule_howardPrefs`). The proof of Proposition 312.1 is Exercise 312.2
    (`exercise_312_2`: existence of a subgame perfect equilibrium and outcome x* in every one),
    by backward induction over the continuum of actions done directly (`howard_isSPE_iff`,
    `howard_continuation`, `howard_continuation_nash`).

## Notes (p. 312): asymmetric Nash solutions

25. **The axiomatisation of asymmetric Nash solutions needs strong individual rationality
    (Notes, p. 312).** O&R cite Kalai (1977) and Roth (1979) without statement. In MWG's
    ⟨U, d⟩ model (where the forward half `claim_15_N_b` is stated) the characterisation is
    proved with Roth's strong individual rationality f(U, d) ≫ d: IUO, IUU, weak Pareto,
    strong IR and IIA hold exactly for `nashSol (asymW α)`, α ∈ (0, 1) (`claim_15_N_b_roth`;
    with strong Pareto, `claim_15_N_b_roth_strongPareto`). With weak IR (Kalai's axioms
    without symmetry) the axioms only force f to be an asymmetric Nash solution or
    dictatorial on the half-space {u₀ + u₁ ≤ 1} (`claim_15_N_b_kalai`, `claim_15_N_b_kalai_iff`),
    and the dictatorial case occurs: the solution giving player 1 his best individually
    rational utility and player 2 her disagreement utility satisfies every axiom but is no
    asymmetric Nash solution (`claim_15_N_b_weakIR_dictator`); so does the lexicographic
    dictatorial solution, which is moreover strongly Pareto efficient
    (`claim_15_N_b_strongPareto_dictator`). The two differ (on the box u ≤ (1, 1)) although
    both give (1, 0) on the half-space (`claim_15_N_b_dictators_ne`): with weak Pareto the
    weight α = 1 does not determine a unique "dictatorial asymmetric Nash solution". A full
    classification of the dictatorial solutions satisfying the weak axioms is not attempted
    (O&R make no claim about it).
