# Kline's sieve conjecture for OEIS A005563

For every integer n ≥ 1, the number of composites in [n+1, n(n+2)] is at most n²−1. The ordinary Sieve of Eratosthenes uses divisors starting at 2. Equivalently, π(n²+2n) − π(n) ≥ n+1, where π counts primes at most its argument.

The elementary proof bounds a central binomial coefficient between 2^m and (2m)^π(2m), then handles finitely many small indices. [PROOF.md](PROOF.md) gives the complete proof and an independent derivation from Rosser–Schoenfeld. [Kline.lean](Kline.lean) proves the sieve statement and its equivalence in Lean. See [VERIFY.md](VERIFY.md) for reproduction and [AI_ASSISTANCE.md](AI_ASSISTANCE.md) for provenance.

The original 2016 conjecture by Fred Daniel Kline appears in [OEIS A005563](https://oeis.org/A005563). Cite this repository using its repository URL using [CITATION.cff](CITATION.cff).
