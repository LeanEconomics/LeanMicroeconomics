# Source conventions and corrections

No correction is needed for the implemented Proposition 7.1 or Problem 7.3.

The utilities used for the literal alternative-menu examples provide cardinal
normalizations of the printed ordinal rankings. The standard strategic example uses
the exact printed numbers, fish 2, chicken 1 and steak 0.

Problem 7.3 includes the book's extra singleton antisymmetry assumption. Its proof
therefore establishes the statement of that problem. The general representation without
singleton antisymmetry cited to Gul and Pesendorfer requires separate work.

Problem 7.1 permits nonnegative consumption but writes logarithms. We use the conventional
extension of logarithmic utility to negative infinity whenever a consumption coordinate is
zero. This preserves the feasible boundary and avoids giving zero consumption Lean's
totalized real value `Real.log 0 = 0`. On every positive feasible plan the utility is
exactly the displayed real logarithmic expression. The acquired-taste and sophisticated
solutions are exact constructed roots with proven global optimality; no numerical
first-order estimate is substituted for an existence or optimization argument.

Problem 7.4 asks for an aggregator strictly increasing on the range of the statewise
maximum map. `StrictMonoOn` records precisely this qualification. The separate additive
representation remark is still pending and is not included in the completed claim.

Appendix 6's unrestricted signed/quasi-integrable theory is not identified with the
nonnegative discrete interface. The source inventory records each restriction and the
remaining history/path-measure construction. Its broader source statements remain under review.
