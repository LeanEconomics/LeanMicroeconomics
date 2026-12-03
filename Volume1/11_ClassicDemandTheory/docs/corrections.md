# Chapter 11 conventions and qualifications

## Scope

This checkpoint does not complete Chapter 11. The source map enumerates the
outstanding numbered statements, literal examples and problems. Imported MWG
propositions with stronger assumptions are not substituted for Kreps' local results.
In particular, the local identities do not prove the primitive differentiability
theorem in Proposition 11.1 or the bordered-Hessian theorem in Proposition 11.10.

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
produce an invalid division. Proving the chapter's primitive derivative formula and
its literal representation examples remains separate work.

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

The total theorem count includes 568 theorems in 45 whole-module prerequisite copies
and five selected existing envelope proofs. The other 33 theorems are the chapter's
indirect-utility, local-demand, Slutsky, implicit-function and literal-example proofs. These counts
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
