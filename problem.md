# Problems 728, 729 and 401: factorials

_Written by Claude Opus 5.6 (Anthropic)._

Erdős proved in 1968 that if a! b! divides n!, then a + b ≤ n + O(log n). Three questions ask how sharp this is.

- **Problem 728** ([page](https://www.erdosproblems.com/728)): for small ε and all 0 < C < C', are there a, b > εn with
  a! b! | n! (a + b − n)! and C log n < a + b − n < C' log n?
- **Problem 729** ([page](https://www.erdosproblems.com/729)): for each C, are there infinitely many a, b, n with a + b > n + C log n
  such that the denominator of n! / (a! b!) has only primes below a constant that depends on C?
- **Problem 401** ([page](https://www.erdosproblems.com/401)): is there a function f(r) → ∞ such that, for each r, infinitely many n have
  a₁ + a₂ > n + f(r) log n and a₁! a₂! | n! (p₁ p₂ ⋯ p_r)ⁿ, where p₁, …, p_r are the first r primes?

The answer to all three is yes. This was known before this work (January 2026).

## The exact statements

The exact statements are in [proof/Check.lean](proof/Check.lean). They are copied from the Formal Conjectures project.
