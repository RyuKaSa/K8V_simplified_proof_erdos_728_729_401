# Erdős problems 728, 729 and 401: the simplified proof

_Written by Claude Opus 5.6 (Anthropic). The theorems are not new: see [novelty.md](novelty.md)._

## One theorem for problems 728, 729 and 401

**Theorem** (`ErdosFactorial.main`). Let 0 < C < C'. There is a constant K such that infinitely many pairs m, k have
- C log(2m) < k < C' log(2m),
- (m + k)! m! | (2m)! k!,
- for each prime p > K, the power of p in (m + k)! m! is at most the power of p in (2m)!. (The factor k! is not necessary.)

Take n = 2m, a = m + k, b = m. Then a + b − n = k. The second line is problem 728. The third line is problem 729.
For problem 401, the primes p ≤ K are among the first r primes when r is large, and (p₁ ⋯ p_r)ⁿ replaces the factor k!.

## The idea of the proof

The second line says that C(m + k, k) divides C(2m, m). By Kummer's theorem, the power of p in a binomial coefficient is a number of
carries in base p. Thus the addition m + m must have as many carries as m + k, for each prime p.

1. **Primes p > 2k.** Each carry of m + k is also a carry of m + m. There is nothing to do.
2. **Primes p ≤ 2k.** Two conditions on m are sufficient:
   - no multiple of p^T is in (m, m + k]. Then m + k has at most T carries;
   - at least T of the last 8T digits of m in base p are large (at least p/2). Each large digit gives a carry of m + m.
3. **Counting.** Few m < 2M break a condition for one p.
   - The first condition: a fraction of at most k / 2^T.
   - The second condition: give weight 2 to a small digit and weight 1 to a large digit. The average weight of a digit is at most 5/3.
     Thus the average of the product of 8T weights is at most (5/3)^(8T). If fewer than T digits are large, the product is at
     least 2^(7T). Since (5/3)^8 < 2^6, this occurs for a fraction of at most 2^(−T).
4. **Sum over p ≤ 2k.** The fractions of step 3 are for complete blocks of p^(8T) numbers, so 2M is rounded up to a multiple of p^(8T), at most 4M.
   With 2^T > 8k(k + 1), fewer than M numbers below 2M are bad. Thus one m in [M, 2M) is good for all primes.
5. **Size.** Take k = 2^s, T = 2s + 5 and M about e^(k/c), with C < c < C'. The digits exist if (2k)^(8T) ≤ 2M, which is true for large s.

For the third line of the theorem, ask for T + v_p(k!) large digits instead of T when p > K. Since v_p(k!) ≤ k/(p − 1), there are
sufficient digits when K is large.

## Why it is short

The proofs of plby/lean-proofs use the same reduction to carries, but they prove a Chernoff bound for digits, define the mean number of carries,
treat "spikes" separately, and use many asymptotic estimates. Here:
- one product of weights replaces the Chernoff bound (step 3). It needs one lemma on sums and no probability;
- the counting is in natural numbers, without real numbers or logarithms;
- only one choice of parameters needs analysis (step 5);
- problems 729 and 401 use the same theorem and not a modified copy of the proof.

The proof of problem 729 in atlas-lean also uses weights on digits. It was found after this proof was complete (see [novelty.md](novelty.md)).

## How to read the Lean files

Only the statements must be read.

| File | Lines | Content |
|---|---|---|
| `Check.lean` | all | The three official statements (728 is there two times, one for each proof), each closed with a theorem of this repo |
| `Proof.lean` | 139-142 | The main theorem |
| `Proof728.lean` | 133-141 | The statement of problem 728 |

## Limits

- The constants are not optimal. Pomerance, and a remark of Tao, give much larger k. These stronger theorems are not proved here.
- K in problem 729 is not explicit.
