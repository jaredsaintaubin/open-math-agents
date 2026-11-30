# Repeated odd primes of a unitary perfect number

These Lean files give partial results for Erdős problem 1052.
They do not prove that the unitary perfect numbers are finite.
That question is open.

Lean 4.33.1 checks each file against the pinned `formal-conjectures` commit `9097e2f90e66`.
Each main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Notation

Let `n` be a unitary perfect number and let `a` be the exponent of 2 in `n`.
An odd prime `q` is *repeated* if `q^2` divides `n`. It is *simple* if it divides `n` one time only.
Write `e(q)` for the exponent of `q` in `n`, and `R` for the set of the repeated odd primes.
A *hub end* is a simple prime `p` such that the least odd prime factor of `p + 1` is repeated.
A repeated prime `q` is *tall at level `b`* if `e(q) > q^b`.
Each theorem below has the hypothesis `a ≥ 10`.

## New results (file `HubMassLower1052.lean`)

The binary exponent `a` is not in these bounds.

1. `hubMassLower`. There is an absolute constant `A`. Some repeated prime `r` satisfies
   `log r ≤ A (1 + Σ_{q ∈ R} 1/q)`.
2. `tallMassUniform`. There is an absolute constant `A`. For each level `b`, some repeated prime `r` satisfies
   `log r ≤ A (1 + log (b + 2)) (1 + Σ 1/q)`. The sum is over the primes that are tall at level `b`.
3. `boundedRatio`. If `e(q) ≤ q^b` for each repeated prime `q`, then some repeated prime is at most `(3 (b + 2))^A`.
4. `repeatedCountLower`. Some repeated prime `r` satisfies `r log r ≤ A (r + #R)`. The proof uses the least one.
5. `rawProfile`. There are absolute constants `B` and `c > 0`. Assume that each repeated prime is above `B`.
   For a dyadic block `j`, let `D_j` be the product of `1 - 1/q` over the odd primes
   `q ≤ 2^⌊j / (4 (b + 2))⌋` that are not tall at level `b`. Then `c ≤ Σ_j D_j / (j + 1)`.
   The sum is over the blocks `j = ⌊log₂ p⌋` of the hub ends `p`. The constants do not depend on `b`.

6. `finite_iff_fixed_and_tallBounded` (file `TallMassFiniteness1052.lean`). The finiteness of the unitary perfect
   numbers is equivalent to two statements together. The first is the finiteness, for each odd prime `p`, of the
   unitary perfect numbers divisible by `p^2`. The second is a uniform bound, at some level `b`, for the reciprocal
   sum of the primes that are tall at level `b`. Both statements are open.

7. `leastRepeatedByCount` (file `RepeatedCountPolylog1052.lean`). There is an absolute `K`. Some repeated prime is
   at most `(⌊log₂ (#R + 2)⌋ + 2)^K`. Thus a number with least repeated prime `r` has at least
   `2^(r^(1/K) - 2) - 2` repeated primes.
8. `leastRepeatedByTallCount` (same file). Let `m` be the number of the primes that are tall at level `b`.
   Some repeated prime is at most `(⌊log₂ (m + 2)⌋ + 2)^(K (⌊log₂ (b + 2)⌋ + 1))`.


## Parity of the tall exponents (file `OddExponentSieve1052.lean`)

Let `q` be a repeated prime with odd exponent `e`. Then `q + 1` divides `q^e + 1`.
Thus `q` supplies each odd prime factor of `q + 1`, as a simple prime does. The sieve for the simple primes applies to `q`.

P1. `oddTallBounded`. The tall primes with odd exponent have reciprocal sum at most 1, if the least repeated prime
    is large in terms of the reciprocal sum of the tall primes with even exponent.
P2. `evenTallMass`. There is an absolute constant `A`. For each level `b`, some repeated prime `r` satisfies
    `log r ≤ A (1 + log (b + 2)) (1 + Σ 1/q)`. The sum is over the primes `q` that are tall at level `b`
    and have an even exponent. This statement is stronger than result 2.
P3. `oddTallRatio`. Assume that each repeated prime `q` with `e(q) > q^b` has odd exponent.
    Then some repeated prime is at most `(3 (b + 2))^A`.

P3b. `evenExponentLarge`. If each even exponent of a repeated prime is at most `M`, then some repeated prime is at
    most `(3 (⌊log₂ M⌋ + 3))^A`. Thus a number with least repeated prime `r` has a repeated prime with an even
    exponent more than `2^(r^(1/A)/3 - 3)`. A number whose repeated primes all have odd exponents has a repeated
    prime below `9^A`.
P4. `finite_iff_fixed_and_evenTallBounded` (file `EvenTallFiniteness1052.lean`). The finiteness of the unitary perfect
    numbers is equivalent to two statements together. The first is the finiteness, for each odd prime `p`, of the
    unitary perfect numbers divisible by `p^2`. The second is a uniform bound, at some level `b`, for the reciprocal
    sum of the primes that are tall at level `b` and have an even exponent. Both statements are open.

The block lemmas `rawBlock`, `highBlock` and `highMassLocal` of `HubMassLower1052.lean` hold for each set of
odd primes of `n` with odd exponent. The proof of P1 is an induction on the dyadic blocks.


## The 2-adic hierarchy (files `TwoAdicBlocks1052.lean`, `TwoAdicHierarchy1052.lean`)

Let `q` be a repeated prime and let `t` be the 2-adic valuation of `e(q)`. Then `q^(2^t) + 1` divides `q^e(q) + 1`.
Let `ℓ ≡ 1 (mod 2^(t+1))` be a prime and `ρ` a residue with `ρ^(2^t) ≡ -1 (mod ℓ)`.
If `q ≡ ρ (mod ℓ)`, then `q` supplies `ℓ`. A sieve by the classes `ρ` applies to these primes `q`.

H1. `twoAdicWitness`. Fix `s`, `b` and `H`. If the primes that are tall at level `b` and have `2^(s+1) | e(q)` have
    reciprocal sum at most `H`, then some repeated prime is at most `B(s, b, H)`.
H2. `boundedValuation`. If no repeated prime has an exponent divisible by `2^(s+1)`, then some repeated prime is at
    most `B(s)`.
H3. `finite_iff_fixed_and_deepBounded`. The finiteness of the unitary perfect numbers is equivalent to two statements
    together. The first is the finiteness, for each odd prime `p`, of the unitary perfect numbers divisible by `p^2`.
    The second is a uniform bound, for some `s` and `b`, for the reciprocal sum of the primes that are tall at
    level `b` and have `2^(s+1) | e(q)`. Both statements are open.

Thus a family with unbounded least repeated prime has, for each fixed `s`, unbounded reciprocal mass on the tall
primes whose exponents are divisible by `2^(s+1)`. The bound `B` is not explicit, and the dependence on `H` is not
linear here.

Tools, each of independent use:

- `logSum_lower` (`APMertens1052.lean`, Mathlib only). For an invertible class `a` modulo `q` there are `c > 0` and `C`
  such that the sum of `log p / p` over the primes `p ≤ X` in the class is at least `c log X - C`.
  The proof uses the lower bound of Mathlib for the Dirichlet series of the von Mangoldt function on a residue class,
  and the Chebyshev bound for `ψ`.
- `tower` (`TowerMertens1052.lean`). The primes `ℓ ≡ 1 (mod m)` up to `X₀^(M^k)` have reciprocal sum at least `k / M`.
- `sieveUpperClass` (`ClassSieve1052.lean`). The upper-bound sieve for the primes of a dyadic block that avoid one
  arbitrary residue class modulo each prime of a set.
- `exists_root` (`ClassResidue1052.lean`). A prime `ℓ ≡ 1 (mod 2^(t+1))` has a residue `ρ` with `ρ^(2^t) ≡ -1`.

Result 3 gives this consequence. Let `r` be the least repeated prime.
Then some repeated prime `q` has `e(q) > q^b` for each `b` with `(3 (b + 2))^A < r`.

## Earlier local results in this directory

9. `leastRepeatedPolylog` (`PolylogRepeatedPrime1052.lean`). There is an absolute `K`.
   Some repeated prime is at most `(⌊log₂ (a + 2)⌋ + 2)^K`. Result 7 is stronger, because `#R ≤ a + 1`.
10. `leastRepeatedHubCount` (`HubCountCutoff1052.lean`). The same bound holds with `max(M, 2)` in the place of `a + 2`,
   where `M` is the number of hub ends.
11. `leastRepeatedBound` (`LeastRepeatedMass1052.lean`). If `Σ_{q ∈ R} 1/q ≤ H`, then some repeated prime is at most `B(H)`.
12. `finiteness_iff_mass_and_fixed` (`HarmonicFiniteness1052.lean`). The finiteness of the unitary perfect numbers is
   equivalent to two statements together. The first is a uniform bound for `Σ_{q ∈ R} 1/q`.
   The second is the finiteness, for each odd prime `p`, of the unitary perfect numbers divisible by `p^2`.
13. `finite_iff_dense_exceptional` (`DenseExceptionalReduction1052.lean`). A version of result 12 for the numbers
    that admit no elementary component removal. The second class has a large reciprocal sum of tall primes
    below a power of `log a`.

Results 1 to 8 use the certificate `gap_leastRepeatedBound` (`PointwiseHubGap1052.lean`) and the upper-bound sieve
`sieveUpper` (`VerifiedUpperSieve1052.lean`).
The certificate states this: if each repeated prime is large, then the product of `1 + q^(-e(q))` over `R`
and of `(p + 1)/(p - 1)` over the hub ends is more than `1 + 10^(-25)`.

## The proof of results 1 to 5

A hub end `p` has `p + 1` free of each odd prime below the least repeated prime.
Sort the hub ends into dyadic blocks. In block `j`, sieve `p + 1` by the odd primes up to `2^⌊j / (4 (b + 2))⌋`
that are not tall. A prime `q` in the sieve divides `p + 1` for at most `e(q)` simple primes `p`.
Thus the sieve loses at most `2^(j/4)` primes of the block. The other primes of the block number at most
`C 2^j D_j / (j + 1)`. The Mertens bound gives `D_j ≤ C (b + 2) exp(G) / j`, where `G` is the reciprocal sum of the tall primes.
Thus the blocks above a level `J` have total reciprocal mass at most `C (b + 2) exp(G) / J`.
For the blocks below `J`, sieve by each odd prime up to a fourth root of half the least repeated prime `r`.
Their mass is at most `C (1 + log J) / log r`.
Take `J` near `(b + 2) exp(G)`. The certificate needs a fixed mass. Thus `log r ≤ A (1 + log (b + 2)) (1 + G)`.

## Build

Run `bash build.sh` in WSL or Linux. The script compiles the 136 modules of `order.txt` in dependency order.
It needs the pinned checkout with the merged LeftToSolve reductions built as the package `OMAReductions`.
Set `OMA_FC` to the checkout. Set `OUT` to keep the oleans.
The script stops at the first error, at `sorryAx`, and at a `sorry` warning.

## Credits

`FablePrefixGap1052.lean` and `FableTwoModFour1052.lean` copy lemmas from the accepted proof of step `R1.H1` by @adammcarter.
`VerifiedBaseTwoBang1052.lean` is the accepted proof of step `R5.H1` by @Hankyone, with lemmas from @JamesSlash and @sebastianbachmaier.
The imported reductions are by @adammcarter (`R1`), @ubuwaits (`R2`) and later authors of the steps below them.
The other files are by @jaredsaintaubin with Claude.
