# Novelty

**Status:** known theorems. Only the shorter formal proof is claimed, and "no shorter one found" is the result of a search, not a proof.

## Credits for the mathematics

- Problem 728: solved in January 2026 by K. Barreto with GPT-5.2 Pro (OpenAI) and Aristotle (Harmonic); Lean proof simplified by B. Alexeev with
  Aristotle; written up by N. Sothanaphan ([arXiv 2601.07421](https://arxiv.org/abs/2601.07421)). The reduction to C(m + k, k) | C(2m, m),
  Kummer's theorem and the choice of a random m are from this work.
- Problems 729 and 401: Barreto and Leeham with ChatGPT and Aristotle, January 2026, by a modification of the same argument.
- A stronger theorem (almost all n), after C. Pomerance, is in `Erdos728p.lean` of plby/lean-proofs.

## Public Lean proofs, measured on 1 January 2027

| Problem | File or repository | Lines of code | Characters |
|---|---|---|---|
| 728 | **this repo, `Proof728.lean`** | **166** | **8,505** |
| 728 | facebookresearch/atlas-lean, `ErdosProblem728.lean` | 325 | 13,034 |
| 728 | plby/lean-proofs, `Erdos728b.lean` (v4.24.0) | 1,033 | 83,680 |
| 728 | plby/lean-proofs, `Erdos728.lean` (latest) | 1,605 | 83,791 |
| 728 | jarredbarber/erdos-728b | 2,305 | 91,080 |
| 728 | pickhardt/erdos-728 | 4,762 | 179,648 |
| 728 | lizhengyang-byte/erdos728-small-prime | 5,046 | 202,721 |
| 728 (stronger) | plby/lean-proofs, `Erdos728p.lean` | 4,621 | 372,595 |
| 729 | facebookresearch/atlas-lean, `ErdosProblem729.lean` | 363 | 14,756 |
| 729 | plby/lean-proofs, `Erdos729.lean` (latest) | 936 | 66,978 |
| 729 | Jayyhk/erdos-lean | 796 | 65,508 |
| 729 | Larsen-Daniel/Erdos-729 | 1,847 | 121,923 |
| 401 | Jayyhk/erdos-lean | 1,050 | 82,017 |
| 401 | plby/lean-proofs, `Erdos401.lean` (latest) | 1,213 | 83,137 |
| 728 + 729 + 401 | **this repo, `Proof.lean`** | **242** | **13,737** |

The author model knew the argument of the first public proof (the reduction to C(m + k, k) | C(2m, m) and the use of carries) before it wrote its own proof. It looked at the size and the statements of the
public Lean files, and copied no code from them.

The two files of atlas-lean (Meta) were public since November 2026. The first rounds of the search missed them. They were found later in the same night, when the proofs of this repo were complete. They were then read, but not compiled here.
- `ErdosProblem729.lean` also replaces the Chernoff bound by a product of weights on digits. This idea is thus not new here.
- `ErdosProblem728.lean` counts blocks of digits.
- For problem 401, atlas-lean has the statement and no proof (on 1 January 2027).

Limits of this comparison:
- Most of the public files were not written to be short. The files of plby/lean-proofs come from the prover Aristotle.
- `Erdos728b.lean` also states that there are infinitely many triples. Here this follows from `ErdosFactorial.main`, and `Proof728.lean` proves only the official statement.
- The repositories were counted as a whole. They can contain material that the final theorem does not use.
- The files use different versions of Mathlib. Newer tactics (`grind`, `grw`) make the files of this repo shorter.

## Search for shorter proofs (night of 31 December 2026 to 1 January 2027)

1. GitHub: code search, repository search, the collections plby/lean-proofs, Jayyhk/erdos-lean, rjwalters/lean-genius and facebookresearch/atlas-lean, and the Palomar registry.
2. Web and arXiv.
3. The complete file lists of about 1,640 Lean repositories (2.8 million names of Lean files), read with `git` and not with the search of GitHub.
   They were filtered by the number of the problem, and only partly by words of the topic. Proofs in files without this number can be missed.

Small files that look like a shorter proof are not:
- `Erdos728Problem.lean`, `Erdos729Problem.lean` and `Erdos401Problem.lean` in lean-genius assume the result as an axiom;
- jarredbarber/erdos-729 and erdos-729-google prove the opposite bound, a + b ≤ n + C log n when P is fixed. This is the easy direction, not the official statement.

**Not part of this search:** the site erdosproblems.com does not allow AI agents (see its `robots.txt`). A short proof that is only posted on its problem pages or in its forum can be missed.
