# Chapter 11 conventions and qualifications

## Scope

This checkpoint does not complete Chapter 11. The source map enumerates the
outstanding numbered statements, literal examples and problems. Imported MWG
propositions with stronger assumptions are not substituted for Kreps' local results.
Proposition 11.1 now follows from primitive smoothness and local uniqueness; the
bordered-Hessian theorem in Proposition 11.10 remains open.

## Local demand and derivative assumptions

Prices are strictly positive. Roy's identity and the Slutsky results use strictly
positive income, as in the interior portion of the chapter. Zero-income relative
derivatives in Problem 11.2 remain open. A singleton equality asserts uniqueness of
the entire optimum correspondence, not merely selection of one optimum.

The book's local `C¹` assumptions imply the differentiability-at-the-base-point
assumptions of the checked local identities. Proposition 11.12 is proved under
continuity and local nonsatiation of primitive utility, local uniqueness of CP and
EMP solutions, and differentiability of Marshallian demand at the base point.
The Hicksian derivative follows from these assumptions and the Slutsky chain rule.
No convexity assumption is needed for the nonconvex envelope proof.

## Roy's identity at a zero income derivative

The displayed ratio requires a nonzero income derivative. Kreps discusses the
zero-over-zero case on p. 263. `roys_identity_local` states the cross-multiplied
identity without division, then supplies the ratio only under the nonzero condition.
Thus a representation change that makes marginal utility zero does not silently
produce an invalid division. The primitive derivative formula and Corollaries
11.2–11.3 are now proved; the literal representation examples remain open.

## Slutsky matrix orientation

The reused derivative convention writes matrix entry `(i,j)` as the derivative of
output good `i` with respect to input price `j`. The displayed Kreps convention
orders the price index first. The two matrices are transposes. Proposition 11.12
proves symmetry, and the quadratic inequality for negative semidefiniteness is
unchanged by transpose. The derivative composition and compensated demand terms
are explicitly connected by `jacobian_slutsky_comp`.

## Problem 11.7

The two exhibited utility functions are globally continuous and locally nonsatiated
on the nonnegative orthant. The alternative utility is not assumed nondecreasing
coordinatewise; the chapter's primitive consumer model allows this. The example
proves nonidentification of preferences without a further monotonicity restriction.
It also proves the full maximizing correspondence is a singleton, matching the
question's strict preference for the demanded bundle over every affordable rival.
The formal result extends the stated strictly positive income domain to zero income.

## Appendix 7

The formal statement uses the Fréchet derivative restricted to the unknown-variable
factor. In finite dimensions its invertibility is equivalent to nonsingularity of
the book's square partial-derivative matrix. The implicit function is defined on the
ambient space, but its smoothness, range, equation and uniqueness are asserted on
the constructed smaller open domains, exactly where the theorem supplies them.
The nearby reference printed as “A6.1” on p. 534 is read as A7.1.

## Reuse and audit totals

The total theorem count includes 644 theorems in 53 whole-module prerequisite copies
and five selected existing envelope proofs. The other 101 theorems establish the
chapter results and supporting arguments described in the source map. These counts
measure Lean declarations rather than textbook propositions. Complete copy provenance
and the exact source revision are recorded in the third-party notices.


## Indirect utility and the zero-income boundary

Proposition 11.4 uses strictly positive prices and nonnegative income. Its continuity
and quasiconvexity are proved on that entire domain, including zero income, rather
than merely on the strictly positive price-income domain used by the related MWG
prerequisite. The limiting utility is an extended-real supremum: this handles bounded
utility and unbounded utility uniformly. Income tends to infinity within `ℝ≥0`, the
economic income domain. No boundedness assumption is imposed on primitive utility.

Propositions 11.5–11.7 require continuity, but not local nonsatiation. Their proofs
include all real target levels and empty upper contours through extended expenditure.
Corollary 11.6 constructs the actual supremum-based `HullUtility` of Chapter 10 and
separately proves preservation of local nonsatiation when present. Proposition 11.7
states an attained maximum (`IsGreatest`), not just an equality of formal suprema.


## Boundary smoothness and the envelope

Proposition 11.1 assumes `ContDiffOn ℝ 1` on the entire nonnegative orthant. The
within-domain derivative is unique, including at a boundary optimum. A convex-domain
mean-value estimate supplies the two-point little-o remainder; no differentiable
ambient extension is assumed. The proof repairs budgets by adjusting a positively
consumed coordinate and uses continuity, not differentiability, of local demand.
Corollary 11.2 identifies every multiplier satisfying the consumed-good first-order
conditions; it does not postulate the desired income derivative as a hypothesis.

## Candidate normalization, exact Jackson condition, and Problem 11.5

`CandidateIndirect` includes normalization at zero and unbounded income utility,
matching Proposition 11.8. The inverse expenditure is defined by a real infimum;
its inverse identities, monotonicity, continuity, concavity and homogeneity are proved.
Recovered utility is the actual attained maximum in (11.6), including all real target
levels. The budget maximum is attained even before continuity is established.

`IndirectJacksonCondition` states (11.7) with `v ≥ 0` and a strict final inequality.
A separate lemma proves equivalence to a positive-target weak-inequality formulation
by splitting the positive slack in half. The exact printed condition is used in the
numbered theorem. Problem 11.5 additionally proves local nonsatiation and exact range
`[0,∞)` for recovered utility, and proves both inverse identities. Restricting the
primitive side to monotone quasiconcave utilities is necessary for identification;
the full primitive class only identifies its comprehensive convex contours.

## Ordinary logarithms in Problem 11.1

The literal utility requires positive first and second consumptions, while the
third quantity may be zero. `problem111Demand` restricts the economic menu
accordingly, as in Chapter 3's logarithmic examples. It is empty at zero income;
Lean's total-function value for `Real.log 0` is never used as economic utility.
All positive incomes, both sides of 120, and the threshold itself are covered.

## The domain in the Hessian characterization

The mathematical facts following Definition 11.11 (p. 280) mention an open domain.
The global concavity characterization also needs the domain to be convex, as in
the standard definition of a concave function on a set. Our theorem states this
assumption explicitly. `open_domain_needs_convexity` proves that constant utility
on the punctured real line is smooth with zero second derivative, while it is
not concave on that nonconvex domain. Symmetry of the Hessian only requires
openness; the convexity assumption is used for global concavity.
