module

public import LeapsInBounds.Statements.RectilinearCrossing

/-!
# The statement of `Challenge.lean` is the statement of Leaps in Bounds

`LeapsInBounds/Statements/RectilinearCrossing.lean` is an unchanged copy of the trusted statement
file of Leaps in Bounds. Its `LowerBound 28 7234` and the statement of `Challenge.lean` are the same by
definition.
-/

example : LeapsInBounds.RectilinearCrossing.LowerBound 28 7234 ↔
    ∀ p : Fin 28 → ℝ × ℝ,
      (Function.Injective p ∧
        ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear ℝ ({p i, p j, p k} : Set (ℝ × ℝ))) →
      7234 ≤ Set.ncard {q : Fin 28 × Fin 28 × Fin 28 × Fin 28 |
        q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.1 < q.2.2.1 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
        (segment ℝ (p q.1) (p q.2.1) ∩ segment ℝ (p q.2.2.1) (p q.2.2.2)).Nonempty} :=
  Iff.rfl
