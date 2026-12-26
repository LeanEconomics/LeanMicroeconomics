# Corrections and departures: Maxmin expected utility (Chapter 18)

Page and item numbers refer to Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008).

1. **P. 228, the set `C₃`.** The set is printed with the bound `.1` on the sum of the squared
   distances to `(.5, .5, 0)` and `(0, .5, .5)`. That sum is at least `1/4` for every vector, so
   the printed set is empty, and finitely many inequalities do describe it
   (`claim_18_2_C3_printed_false`). With a bound `b` between `1/4` and `3/8`, for example `.3`,
   the claim of the text is true (`claim_18_2_C3`).
2. **P. 228, the sets `C₂` and `C₃`.** They are printed with strict inequalities, but the maxmin
   rule on p. 227 and Theorem 9 need closed sets; the printed `C₂` is not closed
   (`claim_18_2_C2_not_closed`). The claims about finitely many inequalities and cores are proved
   for the strict and for the weak inequality; the maxmin preferences use the closed sets.
3. **P. 229, Theorem 9.** The set `C` must be nonempty, which is not printed. This is part of
   `IsPriorSet` and so of the representation in `theorem_9`. "Positive linear transformation"
   means a positive affine transformation.
4. **P. 232, Section 18.5.** The cost function of Maccheroni, Marinacci and Rustichini is called
   concave. It has to be convex: the cost with values `0` and `∞` of a convex set of priors is
   convex (`claim_18_5_cost_convex`), and for a single prior on two states it is not concave
   (`claim_18_5_concave_printed_false`).
5. **P. 232, Section 18.6.** "If `C` is not a singleton, this defines a partial order". The strict
   relation is a strict partial order for every `C` (`IsBewleyRep.axioms`). The weak relation (26)
   is reflexive and transitive, but acts with the same expected values for all priors are
   equivalent, so it is a preorder and not antisymmetric. What needs more than one prior is
   incompleteness (`claim_18_6_complete_iff`).
6. **P. 233, Section 18.7.** The reading of `f ≽* g` as "one can prove that `g` is better than
   `f`" has the two acts in the wrong order; it should be that `f` is at least as good as `g`, as
   the next sentence of the text says.
