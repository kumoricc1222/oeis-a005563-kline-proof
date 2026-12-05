# Proof of Kline's sieve conjecture

Write a(n)=n(n+2), let n ≥ 1, and let π(x) count primes at most x. The interval [n+1,a(n)] contains n²+n integers. Every composite u in it has a least prime factor p with p² ≤ u ≤ n²+2n < (n+1)², so p ≤ n. Conversely, any number in the interval divisible by d with 2 ≤ d ≤ n is composite. Thus the standard sieve, which starts at 2, finds exactly the composites. Their number is n²+n−[π(n²+2n)−π(n)]. As a(n−1)=n²−1, Kline's bound is equivalent to

    π(n²+2n) − π(n) ≥ n+1.                           (1)

For m ≥ 1, the product formula gives C(2m,m) ≥ 2^m. Legendre's formula expresses the exponent of any prime p in C(2m,m) as the sum over j ≥ 1 of floor(2m/p^j)−2 floor(m/p^j). Each summand is 0 or 1 and vanishes when p^j > 2m. Hence p raised to that exponent is at most 2m. Multiplying over the primes up to 2m gives

    2^m ≤ C(2m,m) ≤ (2m)^π(2m).                       (2)

For n ≥ 64 put x=n²+2n and m=floor(x/2). We have x ≤ 2^floor(n/4). For 64 ≤ n ≤ 67 this follows from x ≤ 4623 < 2^16. For larger n, induction in steps of four works because (n+4)²+2(n+4) ≤ 2(n²+2n), as n²−6n−24 ≥ 0. Also 2n floor(n/4) ≤ floor(x/2). By (2) and monotonicity of π,

    x^(2n) ≤ 2^[2n floor(n/4)] ≤ 2^m
           ≤ (2m)^π(2m) ≤ x^π(x).

Since x > 1, π(x) ≥ 2n. Since π(n) ≤ n−1, (1) follows.

For 1 ≤ n ≤ 7, the values of π(n²+2n)−π(n) are 2, 3, 4, 7, 8, 12, 14. For the remaining finite cases, monotonicity gives the following lower bounds throughout each interval [a,b], using t ≤ a²+2a.

| [a,b] | t | π(t)−π(b) | b+1 |
|---|---:|---:|---:|
| [8,15] | 80 | 16 | 16 |
| [16,31] | 288 | 50 | 32 |
| [32,63] | 512 | 79 | 64 |

These counts complete the proof. Lean verifies the finite arithmetic directly.

## Alternative proof using Rosser–Schoenfeld

Rosser and Schoenfeld, equation (3.5), prove π(x)>x/log x for x≥17, with natural logarithm. For n≥8, f(n)=n+2−2 log(n²+2n)>0. Indeed f(8)>0 and f'(n)=1−4(n+1)/(n(n+2))>0 for n≥8. Consequently π(n²+2n)>2n, and π(n)≤n−1 implies (1). The seven cases n≤7 are listed above.

J. B. Rosser and L. Schoenfeld, “Approximate formulas for some functions of prime numbers,” Illinois Journal of Mathematics 6 (1962), 64–94, equation (3.5). https://doi.org/10.1215/ijm/1255631807
