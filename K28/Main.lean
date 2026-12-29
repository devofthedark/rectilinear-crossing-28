module

public import LeapsInBounds.Statements.RectilinearCrossing
import LeapsInBounds.Proofs.RectilinearCrossingABFLS
import H28.Reduction
import H28.Finite.Terminal
import K28.Bridge
import Mathlib.Tactic

/-!
# The rectilinear crossing number of `K₂₈` is at least 7234

The number of `(≤ k)`-edges of 28 points in general position is at least
`3, 9, 18, 30, 45, 63, 84, 108, 135, 167, 205, 249` for `k = 0, …, 11` (Ábrego, Balogh,
Fernández-Merchant, Leaños and Salazar 2007, proved in Leaps in Bounds). All `378` pairs of points that
are not halving lines are `(≤ 12)`-edges. There are at most 63 halving lines (Jiang Sheng and OpenAI
Codex 2026, proved in `H28`), so there are at least `378 - 63 = 315` of them. The crossing number is
`-2457 + ∑ k ≤ 12, (25 - 2 k) E_k`, where `E_k` is the number of `(≤ k)`-edges, which is at least `7234`.
-/

namespace K28

open Finset LeapsInBounds LeapsInBounds.RectilinearCrossing
open LeapsInBounds.Proofs.RectilinearCrossingKEdge LeapsInBounds.Proofs.RectilinearCrossingABFLS

/-- At most 63 swaps are in the middle column of a half-period on 28 elements. -/
theorem middle_le (S : HalfPeriod 28) (hN : 0 < S.N) : S.ch 13 ≤ 63 := by
  rw [← count_sweep S hN 13]
  exact H28.word_upper_of_finite H28.Finite.terminal (sweep S hN) (by simp)

/-- Every swap is in one of the columns `0, …, 26`. -/
theorem sum_ch (S : HalfPeriod 28) : ∑ c ∈ range 27, S.ch c = S.N := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin S.N))) (t := range 27) (f := S.col)
    (fun t _ => by have := S.hcol t; simp; omega)
  rw [card_univ, Fintype.card_fin] at h
  exact h.symm

/-- The lower bounds on the number of `(≤ k)`-edges, with the new value for `k = 12`. -/
def E (k : ℕ) : ℕ := if k = 12 then 315 else E_thm2 28 k

theorem edges_ge (S : HalfPeriod 28) (hN : S.N = Nat.choose 28 2) {k : ℕ} (hk : k < 13) :
    E k ≤ ∑ c ∈ range (k + 1), (S.ch c + S.ch (28 - 2 - c)) := by
  unfold E
  split_ifs with h
  · subst h
    have all := sum_ch S
    have mid := middle_le S (by rw [hN]; decide)
    rw [hN, show Nat.choose 28 2 = 378 by decide] at all
    simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero] at all ⊢
    omega
  · exact S.abfls_k_edge_bound (by omega)

/-- Every straight-line drawing of `K₂₈` with its vertices in general position has at least 7234
crossings. -/
public theorem lower_28 : LowerBound 28 7234 := by
  intro p hp
  obtain ⟨r, hy, hgp, hsep⟩ := exists_sorted_config p hp
  obtain ⟨S, hN, hcol⟩ := halfPeriod_of_sorted r hy hgp
  have hcr := crossings_add_sep_ge p hp
  rw [← hsep, ← hcol] at hcr
  have hcr' : 3 * (Nat.choose 28 4 : ℤ) ≤ (crossings p : ℤ) +
      ∑ t : Fin S.N, ((S.col t * (28 - 2 - S.col t) : ℕ) : ℤ) := by exact_mod_cast hcr
  have hw := sum_weighted_bound_gen (by norm_num) S hN E (fun k hk => edges_ge S hN hk)
  have total : ∑ k ∈ range 13, (((28 - 2 * k - 3 : ℕ) : ℤ) * (E k : ℤ)) = 9691 := by decide +kernel
  have c2 : Nat.choose 28 2 = 378 := by decide
  have c4 : Nat.choose 28 4 = 20475 := by decide +kernel
  dsimp only at hw
  rw [show (28 - 2) / 2 = 13 from rfl, total, c2] at hw
  rw [c4] at hcr'
  norm_num at hw hcr'
  have : (7234 : ℤ) ≤ crossings p := by linarith
  exact_mod_cast this

end K28
