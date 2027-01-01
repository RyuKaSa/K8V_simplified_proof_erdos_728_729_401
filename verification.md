# Verification

Three separate levels. A higher level does not replace a lower level.

## Level 1: Lean kernel

- **Status:** passed, 2027-01-01.
- **Command:** `lake build` in `proof/`, with Lean 4.36.0 and Mathlib v4.36.0 (arm64 macOS). All files build without errors.
- **Output:** the 8 theorems listed in [README.md](README.md) depend only on `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean.
- **Replay:** `leanchecker` (part of the Lean toolchain) replayed the modules `Proof`, `Proof728`, `Check` in the kernel without errors, one module in each call. It trusts Mathlib.
- **Search of the files:** no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe`.

## Level 2: statement fidelity (Claude, AI review)

- **Status:** passed, 2027-01-01. This first check was done by the model that wrote the proof, in the same session. It is not an independent review.
- **Method:** a script copied the statements from the files 728, 729 and 401 of google-deepmind/formal-conjectures (version of 1 January 2027) into `proof/Check.lean`.
  In the statements, only `sorry` was replaced, by the name of a theorem of this repo. Lean accepts all of them.
- **Differences from the original file:** it imports `FormalConjecturesUtil`; `proof/Check.lean` imports only the proof and Mathlib. The name of the namespace is different,
  and the attributes (`@[category ...]`), the docstrings and the module header are left out. This does not change the meaning.
- **Trust in the official statements:** whether these statements say what Erdős asked is decided by the Formal Conjectures project. Its file for problem 728 says that the website showed a simpler (trivial) version, and its file for problem 401 says that the quantifiers of the original are ambiguous.

### Second AI review (Claude Opus 5.6, 2027-01-01)

RyuKaSa left the review to Claude. This is a second AI review in a new session, which had not seen the session that wrote the proof. It is not a human review.

- **Statements:** the official files 728, 729 and 401 were downloaded again. A script compared the statements without comments and spaces: they are identical. For 728 and 729, Lean also accepts the theorems
  for a version where each conversion, logarithm and factorial is written in full.
- **Meaning:** not empty. In 728, a + b > n + C log n makes a + b − n a true subtraction. 728 asks for one triple for each pair C < C'; smaller intervals inside (C, C') give infinitely many.
  In 401, f may be 0 for small r, and the proof uses this.
- **Lean:** all proof files were read. They contain no macro, new notation, `set_option` or axiom, and nothing that hides a name of Mathlib. The build passes. `leanchecker` passes, and a separate test file gives the same axioms.
- **Written proof:** each step of [solution.md](solution.md) is correct. Step 4 now says how 2M is rounded, and one line number was corrected.
- **New numerical test** (written from the definitions, not from this repo; the script is not in the repo): 1,440 pairs m ≤ 120, k ≤ 12 agree with the count of carries. The largest average weight of a digit is 5/3 (at p = 3).
  The fractions of step 3 were never above k/2^T and 2^(−T). Of 6,000 random m with the parameters of the proof for k = 2, 4, 8, 16, 5,885 were good, and each of these satisfies the condition on the carries.
- **Numbers:** the line counts of this repo and of the cited files of atlas-lean, plby/lean-proofs and Jayyhk/erdos-lean were counted again. They agree. The other repositories were not counted again.

## Level 3: human review (RyuKaSa)

- **Status:** not done. RyuKaSa left this review to Claude (see "Second AI review" above).
- **To read:** `proof/Check.lean`, next to the official statements and the problem pages.
- **Expert review:** not yet.
