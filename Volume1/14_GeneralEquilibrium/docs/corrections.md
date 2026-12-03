# Source qualifications

## Proposition 14.14 and Problem 14.11: zero-price limits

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
Normalizing prices to the unit simplex, or stating the limit conclusion only for
nonzero limiting prices, removes this obstruction. The general corrected result
from primitive economy assumptions remains open in this checkpoint.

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
