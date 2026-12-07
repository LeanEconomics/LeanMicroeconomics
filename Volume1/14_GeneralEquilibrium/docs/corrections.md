# Source qualifications

## Proposition 14.10: closed consumption spaces

The printed statement on p. 345 permits convex consumption subsets of the
nonnegative orthant, with interior endowments and continuous semi-strictly convex
preferences. It does not say that these subsets are closed. The proof intersects
them with a closed ball and invokes the compactness required by 14.9. Convexity
alone does not supply that compactness. This wording was checked on the rendered page.

Under the literal allowance of nonclosed consumption subsets, the conclusion is
false. Let two consumers each own `(1,1)` and require both coordinates of consumption
to be strictly positive. Consumer 1 values only good 1 and consumer 2 only good 2.
Their utility functions are continuous and linear; their preferences satisfy the
stated convexity and semi-strict improvement conditions. There are no firms, so the
production-resource bound is automatic. Each endowment is interior.

Any equilibrium would give strictly positive prices to both desirable goods. But
consumer 1 could halve her positive holding of good 2 and spend the saving on good 1,
strictly improving at unchanged cost. This contradicts optimality. The assumptions
and nonexistence are proved in `ResourceBoundedExamples.lean`.

`proposition_14_10_closed_consumption` proves the intended general result with closed
consumption spaces explicit. It constructs a common bounded auxiliary economy, derives
all 14.9 hypotheses, obtains its equilibrium, proves that all its consumption and
production bounds are slack, and uses semi-strict preferences and linear profit to
extend optimality to the original sets. The production bound retains the source's
Euclidean length. Truncation uses the equivalent finite-coordinate norm with a
sufficiently large radius; its relation to the Euclidean resource bound is proved.

If Assumption 14.1 is instead read as retaining the full nonnegative orthant throughout
14.10, closedness is automatic and this correction adds no restriction. The explicit
qualification resolves the broader consumption-subset reading of part (a). The
pure-exchange specialization and a closed-orthant witness are also proved.

## Proposition 14.14 and Problem 14.11: price and wealth limits

Definition 14.2 (p. 330) permits a price vector in the full commodity space, and the
remarks on p. 332 explicitly do not impose nonzero prices as part of the definition.
Proposition 14.4(a) gives positive homogeneity. Proposition 14.14 (p. 354) assumes
that equilibrium prices must be nonzero and nonnegative, but does not normalize them
or exclude zero from the correspondence's codomain. The printed wording was checked
on the rendered source page, not inferred from OCR.

Under that literal codomain, its sequential upper-semicontinuity claim is false.
Take a one-good pure-exchange economy with one consumer, consumption space `ℝ₊`,
continuous utility `u(x)=x` and endowment `e>0`. For every positive price `p`, consuming
`e` is optimal and clears the market. Every equilibrium price must be positive.
Nevertheless, `pₙ=1/(n+1)` tends to zero while the endowment and allocation remain
constant. At zero prices the consumer has no maximizer.

`CorrespondenceCounterexample.lean` defines these economic primitives and proves
these claims, including nonclosedness of the resulting equilibrium-price set. It
therefore supplies a counterexample to the unqualified claim, not a purported proof.
Normalization removes that particular obstruction, but is not sufficient on the
source's full domain. The printed page specifies nonnegative endowments, including
zero coordinates. Consider one consumer, two goods, continuous utility `u(x)=x₂`,
and fixed endowment `(0,1)`. For every nonnegative first price and positive second
price, keeping the endowment is optimal and clears the market. All equilibria in
this family, for every admissible endowment, have nonnegative prices and a strictly
positive second price. Thus the book's hypothesis on equilibrium prices holds.

Nevertheless, normalized prices `(1-1/(n+1), 1/(n+1))` converge to `(1,0)`, while
the allocation and endowment stay fixed. At the limit the desirable second good
is free, so there is no maximizer. `NormalizedCounterexample.lean` proves these
claims and nonclosedness even of the normalized equilibrium-price set. Limiting
wealth is zero; excluding only the zero price vector does not repair this failure.

`EquilibriumContinuity.lean` proves a qualified correction. Closed convex consumption
sets, continuous utilities and closed technologies preserve convergent equilibria
if every consumer has a strictly affordable bundle at the limit. The companion
budget sequence, consumer optimality, profit optimality and clearing are all derived;
no equilibrium conclusion or demand continuity is assumed. The theorem permits
endowments, prices, allocations and production plans to vary simultaneously.

On the source's orthant domains, positive limiting wealth supplies strict feasibility
via the zero bundle (`proposition_14_14_positive_wealth`). A primitive sufficient
condition is strictly positive limiting endowments, feasible zero production, and
nonzero nonnegative limiting prices (`proposition_14_14_positive_endowments`): the
proof derives nonnegative limiting profits and positive wealth. These are explicit
additional conditions, not claims about the unqualified printed statement. Positive
wealth is a sufficient condition; it is not asserted to be necessary in every economy.
The one-good economy with positive endowment already formalized in
`CorrespondenceCounterexample.lean` supplies a nonvacuous instance at any positive
limit price.

## Corollary A8.4: nonemptiness

The printed corollary (p. 537) says that a space homeomorphic to a compact convex
Euclidean subset has a fixed point for every continuous self-map. As with the preceding
Brouwer theorem, nonemptiness is needed: the empty space and its unique self-map give
an immediate counterexample. `corollary_A8_4` makes this hypothesis explicit.

## Domain and metric conventions

Finite commodity spaces use the standard Lean finite-product norm. Compactness,
continuity and the existence results are invariant under equivalence with the
Euclidean norm. Problem 14.10 uses `euclideanDistanceTo`, which transports coordinate
vectors to the canonical ℓ² space before taking distance to the closed set. Its
literal Euclidean distance-times-ratio formula is retained.
Proposition 14.12 similarly uses `euclideanBundleNorm` for its boundary-divergence
condition. The truncated-simplex proof uses compactness in the coordinate topology;
the canonical homeomorphism transports convergent vectors to their Euclidean realization.
Banach and Nadler are stated on arbitrary complete metric spaces, not just finite
dimensional spaces. Real contraction constants below one are accepted; the proofs
replace negative constants by zero when constructing the nonnegative estimates.

The heads/tails feasibility example and Leontief endpoint allocations retain the
literal source domains. No extra convexity, positive-price or uniqueness assumption
is silently added to these examples.
