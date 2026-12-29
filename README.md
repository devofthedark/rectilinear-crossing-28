# The rectilinear crossing number of $K_{28}$ is at least 7234

A Lean 4 proof that every drawing of the complete graph $K_{28}$ with straight edges, its vertices in general position, has at least $7234$ crossings. Drawings with $7234$ crossings [are known](https://leapsinbounds.org/families/rectilinear-crossing/), so $\overline{\mathrm{cr}}(K_{28})=7234$. The literature since 2008 leaves $7233$ and $7234$ as the possible values.

- **Statement:** [`Challenge.lean`](Challenge.lean), which imports only Mathlib. Read this file to see what is proved.
- **Proof:** [`K28/Main.lean`](K28/Main.lean), with the theorem `K28.lower_28`. [`Solution.lean`](Solution.lean) applies it to the statement.
- **Axioms:** `propext`, `Classical.choice` and `Quot.sound` only.
- Lean 4.37.0, Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.

## The proof

A $k$-edge of a set of 28 points is a segment between two of them with exactly $k$ of the others on one side of its line, where $k\le13$. Let $E_k$ be the number of $j$-edges with $j\le k$. Then

$$\overline{\mathrm{cr}}\ \ge\ -2457+\sum_{k=0}^{12}(25-2k)\,E_k .$$

1. For $k\le11$ the values of $E_k$ are at least $3,9,18,30,45,63,84,108,135,167,205,249$. This is a theorem of Ábrego, Balogh, Fernández-Merchant, Leaños and Salazar.
2. The $13$-edges are the halving lines. There are at most $63$ of them, a theorem of the project *Halving Lines on 28 Points*. All other pairs of points are $j$-edges with $j\le12$, so $E_{12}\ge\binom{28}2-63=315$.
3. With these numbers the right-hand side is $-2457+9691=7234$.

The bound in step 1 also holds for $k=12$ and gives $E_{12}\ge299$ there, for a total of $7218$.

## Where the parts come from

| Folder | What it proves | Origin |
| --- | --- | --- |
| `H28/` | 28 points have at most 63 halving lines | [jiangshengdev/halving-lines-28](https://github.com/jiangshengdev/halving-lines-28) at `3e0b0de`, by Jiang Sheng and OpenAI Codex. Described in [their preprint](https://hexagonmath.org/2612.09142v1) |
| `LeapsInBounds/` | The formula for the crossings and the bounds of step 1 | [daniel-munro/leaps-in-bounds](https://github.com/daniel-munro/leaps-in-bounds) at `ef7439a`. The two proof files were contributed by pinetail-a, made with Google Gemini |
| `K28/` | The connection between the two, and the final sum | New here, written by Claude, directed by devofthedark |

The copied files are unchanged. `tools/check_sources.sh` compares them with the originals, and [`copied-files.sha256`](copied-files.sha256) lists their hashes. Of the halving-lines project only the files that the upper bound needs are here.

The two libraries describe the same object in different ways. In both, the points are projected onto a rotating line and the order of the projections changes by swaps of neighbours. `LeapsInBounds` has a list of permutations for half a turn, and `H28` a periodic family of orders. [`K28/Bridge.lean`](K28/Bridge.lean) turns the first into the second and shows that the swaps in the middle are counted in the same way.

No human has refereed this proof. The preprint on halving lines says the same of itself. What a reader has to trust is the statement in `Challenge.lean`, Lean and Mathlib's definitions.

## Checking it

On Linux with [elan](https://github.com/leanprover/elan) and [bubblewrap](https://github.com/containers/bubblewrap), as an ordinary user, in a fresh clone:

```bash
./verify.sh
```

This downloads the compiled Mathlib, builds everything else from source, and runs Lean's Comparator with `--paranoid`: the theorem in `Solution.lean` has the statement in `Challenge.lean`, uses only the three axioms above, and is accepted by Lean's kernel and by independent ones. It then checks that the statement is that of [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/blob/ef7439afce8cf73d070e6bfe2a234f56e1e12de5/formal/LeapsInBounds/Statements/RectilinearCrossing.lean) by `Iff.rfl` ([`K28/Match.lean`](K28/Match.lean)), and that the same proof is refused for $7235$.

## Licence

[MIT](LICENSE). The licences of the two projects that files were copied from are in [`licenses/`](licenses).

## References

- B. M. Ábrego, J. Balogh, S. Fernández-Merchant, J. Leaños, G. Salazar, *An extended lower bound on the number of $(\le k)$-edges to generalized configurations of points and the pseudolinear crossing number of $K_n$*, J. Combin. Theory Ser. A 115 (2008), 1257–1264.
- B. M. Ábrego, S. Fernández-Merchant, J. Leaños, G. Salazar, *The maximum number of halving lines and the rectilinear crossing number of $K_n$ for $n\le27$*, Electron. Notes Discrete Math. 30 (2008), 261–266.
- Halving Lines on 28 Points, *The maximum number of halving lines on 28 points*, 23 December 2026.
