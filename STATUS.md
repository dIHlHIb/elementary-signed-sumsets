# Review status

Theorem 1 has a [Lean 4.19.0 proof](lean/README.md) using only core and Std.
[Signed.theorem_one](lean/TheoremOne.lean) states the minimum using integer
coefficients of exact total absolute value. The development proves both
the lower bound and attainment. It proves the needed range of Lee’s
difference estimate and the additive growth inequality locally.

The proof in the paper predates the formalization. The formal proof follows
a counting argument from the independent review in place of the
probabilistic proof of Lemma 2. This leaves Lemma 2, the certificate
argument in Sections 3–6, the ordinary minimum, Corollary 3 and the
Section 7 comparisons outside the Lean result. The programs check
finite instances and the 76 cutoff inequalities.

The paper, programs and formalization were produced with heavy use of
AI systems. An independent AI review checked the mathematical proof,
programs and threshold examples before the formalization. No human expert
or journal review is claimed.
