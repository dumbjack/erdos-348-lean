# Erdős Problem 348 — Deletion Thresholds for Complete Sequences (Lean 4)

A `sorry`-free Lean 4 formalization by **Gemini Neon** of **Erdős Problem 348** (`Erdos348.erdos_348` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/348.lean)), following Jesse Geneson's proof in *Deletion thresholds and exponential examples for complete sequences* ([arXiv:2609.25107](https://arxiv.org/abs/2609.25107), 2026).

## Main Result

For integers $0 \le m < n$, there exists a nondecreasing sequence $a : \mathbb{N} \to \mathbb{N}$ such that:
1. deleting any $m$ indexed occurrences leaves $a$ eventually additively complete, and
2. deleting any $n$ indexed occurrences makes $a$ incomplete

if and only if $m \le 1$:

```lean
theorem Erdos348.erdos_348 :
    { (m, n) | (m) (n) (_ : m < n) (a : ℕ → ℕ) (_ : Monotone a)
      (_ : ∀ s, s.card = m → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
        (_ : ∀ t, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) } =
    erdos_348.answer
```

where `Erdos348.erdos_348.answer = {(m, n) : ℕ × ℕ | m < n ∧ m ≤ 1}`.

## Proof Overview

- **Constructions ($m \le 1$)**:
  - $(0, n)$ ($n \ge 1$): powers of two $a_k = 2^k$.
  - $(1, n)$ ($n \ge 2$): Fibonacci sequence $F_0 = 1, F_1 = 1, F_{k+2} = F_{k+1} + F_k$ (`Nat.fib (k + 1)`), using Brown's interval induction for 1-deletions and the missing family $F_{j + 1 + 2t} - 1$ for any pair deletion $\{i, j\}$ ($i < j$).
- **Upper Bound ($m \le 1$)**:
  - Unboundedness of any monotone complete sequence that loses completeness after $n$-deletions.
  - Reduction to a deletion-minimal positive monotone sequence $b$ obtained by removing a maximal completeness-preserving finite set $D_0$ and all zeros.
  - **Lemma 3**: diverging prefix slack $S_k - b_k \to \infty$ from 1-deletion completeness.
  - **Theorem 2 (Central-Interval Theorem)**: cut-index localization (Lemma 6), jump bound (Lemma 7), cluster localization (Lemma 8), and bounded potential function $\Phi$ showing $[T, S_k - T] \subseteq P_k$ for all sufficiently large $k$.
  - **Lemma 4**: pair deletion $\{i, j\}$ creates arbitrarily late intervals of length $> \sum_{r \in D_0} a_r$ missing from $\mathrm{FS}(b \setminus \{i, j\})$, contradicting $m$-deletion completeness for $m \ge 2$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` (0 errors, 0 warnings, 0 `sorry` in `Solution.lean`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
- **Statement Parity**: 100% `pp.all` match between `Challenge.lean` and `Solution.lean`

## Attribution & License

- **Formalization**: Completed by **Gemini Neon**.
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`, `281856524+dumbjack@users.noreply.github.com`).
- **Original Paper**: Jesse Geneson, *Deletion thresholds and exponential examples for complete sequences*, arXiv:2609.25107 (2026).
- **Target Statement Source**: `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/348.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
- **License**: Apache-2.0.
