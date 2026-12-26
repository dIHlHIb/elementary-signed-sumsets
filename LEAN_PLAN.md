# Lean 4.19.0 plan with Std only

This is the original proposal. For the completed proof of Theorem 1,
its build instructions and the exact scope, see the [Lean guide](lean/README.md).
The additional results proposed below remain outside that proof.

## Data and definitions

Use `import Std`. A vector `V p r` is `Fin r → Fin p`. Use extensional
equality, with decidability by checking all indices. Work under
`Prime p := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p`. Take a proof
of `0 < p` or install `NeZero p` locally. Define addition at each index
as the sum of the two natural residues modulo p. Negation maps x to
(p−x) modulo p. Define scalar multiplication by a natural as repeated
addition, and by an integer via its sign and natAbs. Prove the abelian
group laws, injectivity of doubling for p odd, and order p for nonzero
vectors. Do not rely on a field library.

Implement finite sets as lists without duplicates, with membership,
extensional equality, card = length, union, image, pairwise sum, difference,
filter and Cartesian product. For this plan write `FS α` for such a type.
Define `univ p r` by iterating all p choices for each coordinate and prove
its length is p^r. Define `A ⊆ B` pointwise and `neg A` as the image.
Base all counting on bijections or disjoint unions. In particular list
order must not enter the definition of a sumset.

* `coeff A` ranges over assignments from members of A to Int. For
  enumeration use lists zipped with A, of exactly A.length entries in
  [−h,h]. Keep only assignments with sum of natAbs exactly h.
* `signed h A` is the image of these assignments under the sum of the
  integer scalar multiples. Equivalently, take the union over all signs
  per index of the ordinary h-fold sums on the sign-chosen vectors.
  Prove this equivalence, allowing collisions of chosen vectors by
  choosing a representative original index for each distinct image.
* `ordinary 0 A = {0}`, `ordinary (h+1) A = ordinary h A + A`.
* `MinAt f m n` means every A of card m has `n ≤ card (f A)` and there
  exists such an A with equality. This avoids a default minimum.
* `top p r m` is the largest p^i for 0 ≤ i < r with p^i < m, default 1.
  For m>1 write P=top, c=(m−1)/P and w=(m−1)%P in Nat. Let
  `loss` be 1 if h=2 and 2*c+1=p and 2*m<p*P, and 0 otherwise.
  Define `ans p r m h` as 1 if m=1, m if h=1, and
  `P * min p (h*c+1) - loss` otherwise.
* Define `ord p r m h` by folding min over i=0,...,r on
  `p^i * (h * ((m-1) / p^i) + 1)`, starting at p^r.
* Define `eqCase p r m h` as the disjunction of m=1, h=1, P=1,
  h*c≥p, or the following test. When h divides p−1, test h*w≥P−1.
  Otherwise test w≥(P/p)*((p−2)/h+1).

## Statements

All variables in these signatures are universally quantified. Where a
map takes an FS, instantiate its hidden group parameters with p,r.

```lean
theorem signed_min (p r m h : Nat) (hp : Prime p) (hr : 1 ≤ r)
    (hm : 1 ≤ m) (hmr : m ≤ p^r) (hh : 1 ≤ h) :
    MinAt (fun A : FS (V p r) => signed h A) m (ans p r m h)

theorem ordinary_min (p r m h : Nat) (hp : Prime p) (hr : 1 ≤ r)
    (hm : 1 ≤ m) (hmr : m ≤ p^r) (hh : 1 ≤ h) :
    MinAt (fun A : FS (V p r) => ordinary h A) m (ord p r m h)

theorem compare_min (p r m h : Nat) (hp : Prime p) (hr : 1 ≤ r)
    (hm : 1 ≤ m) (hmr : m ≤ p^r) (hh : 1 ≤ h) :
    ans p r m h = ord p r m h ↔ eqCase p r m h

theorem select_signs (p r t c : Nat) (hp : Prime p) (hp5 : 5 ≤ p)
    (ht : 1 ≤ t) (htr : t < r) (hc : 1 ≤ c) (hsmall : 3*c < p)
    (X : FS (V p r)) (hs : neg X =ₛ X) (hz : 0 ∉ X)
    (hn : card X = 2*c*p^t + 2) :
    ∃ B : FS (V p r), B ∪ neg B =ₛ X ∧ Disjoint B (neg B) ∧
      (2*c+1)*p^t ≤ card (B + B)
```

Here =ₛ denotes extensional equality of lists. Parenthesize binary
operations explicitly in the eventual syntax. As an additional theorem,
assume p prime, r≥2, p<m≤p^r and 2≤h<p. Set f=h*(m−1)+1, δ the
indicator that h does not divide p−1, K the largest p-power ≤f−δ, j=((f−δ)/K−1)/h. Prove
`(j+1)*K < m → ord p r m h < ans p r m h`. Include the two evaluations
at (5,2,2,3) and (5,3,35,3) in (p,r,m,h) order from section 7.
Check the proposed cutoffs (K,j)=(1,0) and (25,1), respectively, as
well as the two minima. Rank two puts the first instance inside the
domain of the original conjecture.

## Lemma sequence

1. Prove counting primitives, opposite pair partition, selection of
   sublists of prescribed sizes, translation invariance, quotient coset
   counting by a transversal and the fact that a subgroup size divides
   p^r and is a power of p. Give coordinate flags of each size p^i.
2. Formalize finite Kneser for a pair of nonempty finite sets in a finite
   abelian group. A possible source is the aperiodic form and proof in
   M. DeVos, [A short proof of Kneser's addition theorem for abelian
   groups](https://arxiv.org/abs/1303.3539). Prove aperiodicity of each
   partial sum in the quotient by the final stabilizer. Deduce the exact
   list inequality of section 2. For the ordinary upper bound take an
   initial segment in base p with coordinates added without carries.
   Alternatively lift a minimizing divisor d. If k=ceil(m/d) satisfies
   h(k−1)+1≤p use k consecutive cosets. Otherwise prove the initial
   segment bound by induction in quotient dimension. At the top digit
   split into full blocks and one partial block. With block size B and
   k−1=aB+b, top sums below ha cost at most ha full blocks and top ha
   costs at most hb+1 by induction. If ha≥p the ambient cap suffices.
   Apply this to k points of the quotient and pull back, then trim to m.
3. Prove Lee's lower bound `card Y > b*p^t → card (Y−Y) ≥
   min p (2*b+1)*p^t` for 1≤b<p and t<r. Follow [Lee, Theorem 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i3p19/pdf)
   in the published numbering. Needed sublemmas include Cauchy–Davenport
   over residues, dimension reduction by an injective projection if a
   line is missing from the nonzero differences (Lemma 11), the planar
   fiber estimates of Lemma 12 and the hyperplane count of Lemma 14.
   In the sequence induction of Lee's Appendix A, keep both maxima
   capped at p when comparing tails. When the first two terms saturate
   and n=1, use μ₃≥λ₁ and μ₄≥λ₂ together with λ₁+λ₂≥p+1.
   This closes the case without invoking induction at n=0.
   For the hyperplane count, double count codimension-two spaces and nonzero vectors
   to choose one small intersection. Sum over its p+1 containing
   hyperplanes. For induction intersect with a largest parallel slice
   in each direction and apply the preceding rank to that slice.
4. For symmetric X excluding 0, enumerate all bit strings of length
   card X/2. Prove that summing card(B+B) over choices equals the sum
   over nonzero y of hit counts. For each y partition the representing
   vectors into unordered edges and a possible diagonal. Prove the
   ordered multiplicity identities of section 3 and
   `r(u−v)+M ≥ r(u)+r(v)`. Include 0 as a shift of multiplicity M.
5. Split one pair of complementary bits into independent bits at a time.
   Conditional on all other bits, the avoidance count with independent
   bits is at least twice the old count. Deduce the miss bound
   (3/4)^floor(s/2) times 1/2 for odd s. Use (3/4)^ceil(s/2) as a
   weaker rational upper bound. For the chord argument avoid real powers.
   The polygon through the even integer values of 1−(3/4)^(s/2)
   has decreasing slopes by geometric summation. At real cutoff R use
   linear interpolation with rational coordinates. Its height there
   is at least the preceding even height. Odd hits dominate the polygon.
6. Apply Lee to X and to D in the large branch. Clear denominators in
   section 4. For the two chord identities normalize the expanded integer
   expressions by hand via distributivity. The first numerator is positive
   for P≥17 by writing P=17+x. The second has z≥2P. Derive a strict
   excess over (T−1)*2^m0, then extract an orientation by counting.
7. In the four small cases show p does not divide M, so every nonzero
   multiplicity is at most M−1. Construct the degree-two graph of the
   paper. Trace each component to a path or cycle, the latter of length
   p by following the departing vectors. Count orientations of paths
   by the cut between left and right choices, deal separately with a
   mark and with a cycle. Prove balancing by replacing sizes i,j with
   i+1,j−1 for j≥i+2, decreasing the sum of squares. Conclude F(s).
8. Sort all r values at nonzero sums. Pair symmetry forces q in both
   positions p,p+1. Use the shift intersection bound and Lee to obtain
   the four intervals. Define the CSV rows as eight literal tuples.
   Prove for each p and each q in 1,...,2*p+1 the fourth minimum is
   nonnegative and W is positive by reducing the closed Int expressions
   with kernel `decide`, splitting the 76 checks as needed. Prove coverage
   and derive the expectation lower bound by summing the affine
   inequalities, keeping the possibly negative corrections in Int.
9. Prove the word cancellation and padding lemma, the asymmetric
   identity at order two, and signed inclusion of hB for a selection.
   Use the construction and case split in section 2. For the exceptional
   construction, count available opposite pairs as (p*P−1)/2. Derive
   the equality test from the divisor minimum by integer arithmetic.
10. Test that the hypotheses are inhabited using p=5, r=2, t=c=1
    and six opposite pairs. Changing 100 to 99 in the second threshold
    evaluation or changing the exceptional answer at p=3, r=2, m=4,
    h=2 from 8 to 9 must fail. Print axioms for all final theorems.
    No native evaluation or unproved axioms are needed for this plan.

The external theorems in steps 2 and 3 are substantial projects with Std
alone. A conditional reduction to their statements must be distinguished
from a completed proof of the unconditional results.
