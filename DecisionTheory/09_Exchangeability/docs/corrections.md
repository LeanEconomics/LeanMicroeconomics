# Corrections and departures: Exchangeability (Section 6.3.3)

Page and item numbers refer to Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008).

1. **p. 65, de Finetti's theorem: 0-1 variables.** The book states the theorem for exchangeable
   sequences in general. Here it is proved for variables with the values 0 and 1
   (`claim_6_3_3_de_finetti`), the case of the book's examples, where the parameter is a number in
   `[0, 1]`. The easy direction (`claim_6_3_3_mixture_exchangeable`) is proved for variables and
   parameters in arbitrary measurable spaces.
2. **p. 65, the sequence must be infinite.** The book's definition is for an infinite sequence, and
   the theorem fails for a finite exchangeable family: two draws without replacement from an urn
   with one 0 and one 1 are exchangeable (`claim_6_3_3_urn_exchangeable`), but are not a mixture of
   i.i.d. pairs (`claim_6_3_3_urn_not_mixture`). This is not an error of the book.
3. **p. 65, "i.i.d. given some parameter".** The parameter is constructed on the given probability
   space, as the limit of the sample averages (`parameter`), and the statement is an equality of the
   joint law of the parameter and the sequence with the law in which `p` is drawn first
   (`IIDGiven`). Conditional probabilities of finite-dimensional events are then products, almost
   surely. The version with Mathlib's `iCondIndepFun` (`claim_6_3_3_iCondIndepFun`) needs a standard
   Borel probability space; the others do not.
4. **p. 66, the law of large numbers.** For exchangeable sequences it is proved for 0-1 variables
   (`claim_6_3_3_lln_condExp`). For integrable real variables it is proved when the variables are
   i.i.d. given a parameter in some measurable space (`claim_6_3_3_lln_given_parameter`); that every
   exchangeable real sequence has this form is the general theorem of item 1, not formalised.
5. **p. 65, "all correlations are due to the parameter".** Stated as: the covariance of two
   different variables is the variance of the parameter (`claim_6_3_3_covariance`), together with
   independence given the parameter.
6. **Indices and measurability.** Sequences are indexed from 0. The variables are assumed
   measurable, and "0-1 variables" means that the values are 0 or 1 with probability one
   (`ZeroOneValued`).
