# Provenance

- **Source of the problems:** erdosproblems.com 728, 729 and 401; formal statements of google-deepmind/formal-conjectures.
- **Date:** night of 31 December 2026 to 1 January 2027.
- **Model:** Claude Opus 5.6 (Anthropic), Claude Code, local session. Tokens and cost were not recorded.
- **Directed and curated by:** RyuKaSa, who asked for solved problems with a large Lean proof and for a shorter version. The model chose the problems.
- **Tools:** Lean 4.36.0, Mathlib v4.36.0, Python (counting of lines), GitHub and web search.
- **Contamination:** these are known theorems. The idea of the public proofs was known (see [novelty.md](novelty.md)). Their code was measured, not copied.
- **Prediction before the attempt:** yes, recorded in the private log before the first Lean proof. Problem 728: complete 0.93, at most 200 lines 0.85,
  at most 120 lines 0.60, at most 80 lines 0.20. Problem 729: 0.65. Problem 401: 0.60.
  **Result:** all three complete; problem 728 has 166 lines, so the predictions "at most 120" and "at most 80" failed.
- **Same night:** this proof is one of a group of simplified proofs of solved Erdős problems in the ProofArchive collection.
