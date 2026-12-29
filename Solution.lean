module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic
import K28.Main

/-!
# Every straight-line drawing of `K₂₈` has at least 7234 crossings

The vertices are 28 distinct points `p i` of the plane, no three on a line, and the edges are the
segments between them. Two edges cross if they share no vertex and their segments meet. The set in the
statement lists each pair of crossing edges `{a, b}`, `{c, d}` once, as `(a, b, c, d)` with `a < b`,
`c < d` and `a < c`. In other words, the rectilinear crossing number of `K₂₈` is at least 7234.
-/

public theorem RectilinearCrossingK28.lower_bound :
    ∀ p : Fin 28 → ℝ × ℝ,
      (Function.Injective p ∧
        ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear ℝ ({p i, p j, p k} : Set (ℝ × ℝ))) →
      7234 ≤ Set.ncard {q : Fin 28 × Fin 28 × Fin 28 × Fin 28 |
        q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.1 < q.2.2.1 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
        (segment ℝ (p q.1) (p q.2.1) ∩ segment ℝ (p q.2.2.1) (p q.2.2.2)).Nonempty} := 
  K28.lower_28
