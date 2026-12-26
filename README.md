# Minimum signed sumsets in elementary abelian groups

GitHub user dIHlHIb · 26 December 2026 · Research draft

[Paper](paper.pdf) · [TeX source](paper.tex) · [Certificate](certificate.csv) · [Lean proof](lean/README.md) · [Original plan](LEAN_PLAN.md)

## Prior work

[Bajnok and Matzke, Conjecture 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p50/pdf#page=14)
proposed the formula for finite abelian groups. Their
[elementary abelian paper](https://arxiv.org/pdf/1412.1609#page=4)
restates it as Conjecture 5. Propositions 11–13 already compare the
ordinary minimum with their signed upper bound. Theorem 8 and
Conjecture 9 give the two directions of a proposed threshold for
equality of the actual minima.

[Lee, Theorems 7–8 and Lemma 15](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i3p19/pdf#page=11)
established the difference minimum in all ranks and treated signed
doubles in rank two. The order-two argument extends directly to every
rank. [Corollary D.27 in Bajnok's book manuscript](https://arxiv.org/pdf/1705.07444v2#page=211)
states the rank-two conclusion without an order restriction. The
calculation leading to it treats order two. See also [Bajnok's 2022
survey, p. 7](https://arxiv.org/pdf/2211.01893#page=7) on equality.
[Mistri and Prajapati, Lemma 2.8](https://arxiv.org/pdf/2605.03483#page=7)
give the symmetrization identity when A meets its negative. We prove
the higher-order lower bound for the remaining sets by selecting signs.

## Result

Let p be prime and r ≥ 1. In the r-dimensional vector space over the
field of order p take any set A of m distinct vectors, 1 ≤ m ≤ p^r.
The set need not generate the group, be symmetric or avoid zero.
A signed sum of order h has integer coefficients whose **absolute
values sum to h**. An index used once positively and once negatively
cannot supply two units of length.

For 2 ≤ m ≤ p^r and h ≥ 2 let P be the largest power of p strictly
below m. Write m = cP + v, with 1 ≤ v ≤ P. The minimum number of
distinct signed sums over all A is

**P min(p, hc + 1)**, with one subtracted exactly when h = 2,
2c = p − 1 and 2m < pP.

For m = 1 the minimum is 1. At h = 1 it is m. At h = 0 the only
sum is zero. This proves the full elementary abelian case of the
proposed formula.

The main new step is a choice of signs for a set disjoint from its
negative. Let P = p^t for 1 ≤ t < r and let c ≥ 1 satisfy 3c < p.
One can sign cP + 1 such vectors so that their ordinary double sumset
has at least (2c + 1)P elements.
Lee's theorem supplies the support bounds, and the proof controls the
loss when one sign per opposite pair must be fixed. Kneser's theorem
then handles every higher order.

Section 7 gives the equality test for m,h ≥ 2. If P = 1 or hc ≥ p
the minima agree. Otherwise put w = v − 1. The minima agree exactly
when the applicable inequality holds.

* hw ≥ P − 1 if h divides p − 1,
* w ≥ (P/p) ceil((p − 1)/h) otherwise.

This formulation corrects both directions of the proposed threshold in
the cited arXiv versions. At p = 5, r = 2, h = 3 and m = 2 both minima are 4.
At the same prime and order, m = 35 in rank three gives 100 signed
sums at minimum and 95 ordinary sums. The conjectured strict implication
does hold for m > p in its stated range 2 ≤ h < p.

## Using the formula

For given p, r, m and positive h in the stated domain, the function
`values(p,r,m,h)` in [test.py](test.py) returns the predicted signed
minimum, ordinary minimum and equality flag. It assumes valid inputs.
For example, `values(5,2,6,3)` gives `(20,16,False)`. Every six-point
set in that plane has at least 20 signed triples, counting distinct
outputs. A particular set may have more. This calculation neither
enumerates the sums of an input set nor finds signs for Lemma 2.

## Lean proof of Theorem 1

[TheoremOne.lean](lean/TheoremOne.lean) proves the signed minimum with
the exact integer-coefficient definition in [Defs.lean](lean/Defs.lean).
The proof uses only Lean 4.19.0 core and Std. It obtains the asymmetric
higher-order bound by a counting and padding argument. See the
[build instructions and proof guide](lean/README.md).

## Reproduction

From this directory run the following command with Python 3.10 or newer.
It uses one process and only the standard library.

```sh
python3 -B test.py
```

* [check.py](check.py) evaluates all eight certificate rows in integers.
  It checks 76 cutoffs and the smallest scaled surplus is 1728.
* [verify.py](verify.py) independently bounds avoidance by recursively
  allocating path sizes. It uses fractions to check each position in
  the sorted list and verifies the general estimates. It does not
  import the direct checker.
* [test.py](test.py) runs both programs, enumerates signed coefficients
  in three small groups, checks every one of the 924 sign-selection
  inputs in the plane over the field of five elements, and compares
  the equality test with the divisor minimum on a finite grid.

The TeX file can be typeset with pdfLaTeX. The supplied PDF uses
a separate typesetting of the same source.

## Limits and review

The finite certificate proves numerical inequalities in the sign-selection
lemma. The general reduction, graph arguments and imported theorems
remain mathematical proofs to review. This work does not settle the
formula for all finite abelian groups, classify all extremizers or
require distinct summand indices. The Lean proof covers Theorem 1.
Lemma 2, the ordinary minimum, Corollary 3 and the threshold comparisons
remain outside its scope. The proof in the paper predates this
development and takes another route.

The proofs, programs and text were produced with heavy use of AI systems.
An independent AI review rederived the results and checked the proof
and programs. No human expert or journal has reviewed this work.
See [status](STATUS.md).

The code and numeric data use the MIT license. The text uses CC BY 4.0.
See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).
