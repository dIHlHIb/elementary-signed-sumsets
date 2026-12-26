# Theorem 1 in Lean 4.19.0

Read [Defs.lean](Defs.lean) and [TheoremOne.lean](TheoremOne.lean) first.
The final declaration is `Signed.theorem_one`. Its hypotheses are a prime
`p`, positive rank and order, and `1 ≤ m ≤ p^r`. The instance
`[NeZero p]` supplies modular zero and subtraction. It is automatic for
every prime.

* `V p r` consists of functions from `Fin r` to `Fin p`, with pointwise
  modular operations. A set is a predicate, so the quantifiers range
  over all subsets. [VectorCard.lean](VectorCard.lean) proves the size of
  the whole space.
* `integerSums h A` uses a list of pairs. The first entries enumerate
  exactly A, with no duplicates. The second entries are integers whose
  absolute values sum to h. The output is the sum of the integer multiples.
  The cardinality counts distinct outputs.
* `MinAt` requires a lower bound for every m-set and an m-set with equality.
  `answer` includes the singleton, order-one and one-point-loss cases.
  [TopSpec.lean](TopSpec.lean) and [LeadingDigit.lean](LeadingDigit.lean)
  verify the strict power cutoff and the digit computed from m − 1.

## Build

From this directory run `sh build.sh` with Lean 4.19.0 as `lean` on the
search path, or `LEAN=/path/to/lean-4.19.0/bin/lean sh build.sh`. For
per-unit timings add `MEASURE=1`. The script stops if the version differs.
It runs one Lean process at a time with one worker.
The script stops before another unit if available disk space drops to
3 GiB or less.

The only library import is `Std`. There is no Lake step, dependency
download, Python input or numerical certificate in the proof.
[modules.txt](modules.txt) lists the compilation units in order. The
first name on each line is the unit name. The remaining names identify
its sources in order. Each lemma has its own source file. The script
verifies the chain of imports and groups consecutive sources under
`build/` to reduce startup overhead. It replaces the internal imports
with a single import of the preceding unit. Edit the original files.
The script recreates the units and checks all of them on every run.

[Checks.lean](Checks.lean) checks formula values with kernel reduction.
[Audit.lean](Audit.lean) prints the statement and its axiom dependencies.
The expected dependencies of `theorem_one` are `propext`,
`Classical.choice` and `Quot.sound`.

## Proof guide

1. [SignedEquiv.lean](SignedEquiv.lean) identifies integer sums with
   ordinary h-fold sums after choosing one sign per index.
   [SplitFirst.lean](SplitFirst.lean) handles collisions of signed
   images by assigning all uses of an image to one index. Unused indices
   receive coefficient zero.
2. [GrowthLemma.lean](GrowthLemma.lean) proves the consequence of
   Kneser's inequality needed here. If A has more than cP points and B
   is nonempty, then B + A has at least min(pP, |B| + cP) points.
   [MinSubgroup.lean](MinSubgroup.lean) finds a subgroup attaining the
   minimum increase in a proper sumset. The order of that subgroup
   supplies the rounding step. This also gives Cauchy–Davenport on lines.
3. [VectorLee.lean](VectorLee.lean) proves Lee's difference estimate in
   the range 2c + 1 ≤ p. [ThinSubgroup.lean](ThinSubgroup.lean) controls
   intersections by counting subgroups one dimension above a given one.
   [LeeStep.lean](LeeStep.lean) applies induction to parallel slices.
   [Projection.lean](Projection.lean) reduces the first positive exponent
   to a plane. [PlaneBound.lean](PlaneBound.lean) counts points on full
   lines, with [PlaneSequence.lean](PlaneSequence.lean) covering
   intermediate fibre sizes, including the endpoint c = 1.
4. [MainLower.lean](MainLower.lean) separates the ordinary growth cases,
   [symmetric padding](PadSym.lean), [asymmetric doubles](SkewTwo.lean)
   and [higher asymmetric orders](SkewLong.lean). The last argument
   follows the independent counting proof from the prior review.
   If all orientations have too few double sums, a
   [collision](Collision.lean) replaces a letter by three legal letters
   of equal total. [FlipGain.lean](FlipGain.lean) treats the tight case
   with P − 1 unused pairs. At most one opposite pair is bad.
   [HardPad.lean](HardPad.lean) restores the required length, including
   the empty and single-letter starts. [HardInclusion.lean](HardInclusion.lean)
   then lets the ordinary growth estimate finish the proof.
5. [UpperBound.lean](UpperBound.lean) uses a subgroup, a symmetric band
   of cosets or an asymmetric set missing zero at order two. The band
   in [BandWitness.lean](BandWitness.lean) is indexed by the c-fold sums
   of an opposite pair on a complementary line. [FirstOrder.lean](FirstOrder.lean)
   constructs symmetric sets of every allowed size.
6. [SignedMin.lean](SignedMin.lean) combines the bounds for all parameters.
   [TheoremOne.lean](TheoremOne.lean) transfers the result to integer
   coefficients.

## Scope

This proves the signed minimum formula. The stronger sign-selection
lemma, its probabilistic and graph estimates, and the finite certificate
in Sections 3–6 remain on paper and in the original programs. The
ordinary minimum, Corollary 3 and the Section 7 threshold discussion
also remain outside this development. No full general Kneser theorem
or claim of priority is made here.
