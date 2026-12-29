module

public import LeapsInBounds.Proofs.RectilinearCrossingKEdge
public import H28.Events
import Mathlib.Tactic

/-!
# From half-periods to sweeps

The `k`-edge library describes the circular sequence of a point set by a `HalfPeriod n`: a list of
permutations from the identity to its reverse, each obtained from the one before by exchanging two
neighbours. The `h(28)` library uses a `Sweep`: a periodic family of strict orders, indexed by all
natural numbers, in which every order is reversed after `L` ticks.

This file turns a `HalfPeriod` into a `Sweep` by repeating it, reversed in every other half-period.
A swap in column `c` (counted from 0) is a swap at gate `c + 1`.
-/

namespace K28

open Finset LeapsInBounds.Proofs.RectilinearCrossingKEdge

variable {n : ℕ} (S : HalfPeriod n)

/-- Position of `x` after `r` swaps, for `r ≤ S.N`. -/
@[expose] public def place (r : ℕ) (x : Fin n) : ℕ := (S.pos ⟨min r S.N, by omega⟩ x).val

private theorem place_inj {r : ℕ} {x y : Fin n} (h : place S r x = place S r y) : x = y :=
  (S.perm _).symm.injective (Fin.ext h)

private theorem place_zero (x : Fin n) : place S 0 x = x.val := by
  have h := S.pos_start x
  have e : (⟨min 0 S.N, by omega⟩ : Fin (S.N + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
  rw [place, e, h]

private theorem place_end (x : Fin n) : place S S.N x = n - 1 - x.val := by
  have h := S.pos_end x
  have e : (⟨min S.N S.N, by omega⟩ : Fin (S.N + 1)) = ⟨S.N, by omega⟩ := Fin.ext (by simp)
  rw [place, e, h, Fin.val_rev]
  omega

private theorem place_succ {r : ℕ} (hr : r < S.N) (x : Fin n) :
    place S (r + 1) x = if place S r x = S.col ⟨r, hr⟩ then S.col ⟨r, hr⟩ + 1
      else if place S r x = S.col ⟨r, hr⟩ + 1 then S.col ⟨r, hr⟩ else place S r x := by
  have h := S.pos_step ⟨r, hr⟩ x
  have e₀ : (⟨min r S.N, by omega⟩ : Fin (S.N + 1)) = (⟨r, hr⟩ : Fin S.N).castSucc :=
    Fin.ext (by simp; omega)
  have e₁ : (⟨min (r + 1) S.N, by omega⟩ : Fin (S.N + 1)) = (⟨r, hr⟩ : Fin S.N).succ :=
    Fin.ext (by simp; omega)
  rw [place, place, e₀, e₁, h, Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

/-- The pair that is exchanged at tick `r`. -/
private def Front (r : ℕ) (x y : Fin n) : Prop :=
  ∃ hr : r < S.N, place S r x = S.col ⟨r, hr⟩ ∧ place S r y = S.col ⟨r, hr⟩ + 1

private theorem front_iff {r : ℕ} (hr : r < S.N) (x y : Fin n) :
    (place S r x < place S r y ∧ place S (r + 1) y < place S (r + 1) x) ↔ Front S r x y := by
  have hx := place_succ S hr x
  have hy := place_succ S hr y
  constructor
  · rintro ⟨h, k⟩
    refine ⟨hr, ?_⟩
    rw [hx, hy] at k
    split_ifs at k <;> omega
  · rintro ⟨_, h, k⟩
    rw [hx, hy, ite_eq_left h, ite_eq_right (by omega), ite_eq_left k]
    omega

/-- Every exchange moves the smaller label back. -/
private theorem front_lt {r : ℕ} {x y : Fin n} (h : Front S r x y) : x < y := by
  obtain ⟨hr, hx, hy⟩ := h
  have k := (S.hstep ⟨r, hr⟩).1
  have e₀ : (⟨min r S.N, by omega⟩ : Fin (S.N + 1)) = (⟨r, hr⟩ : Fin S.N).castSucc :=
    Fin.ext (by simp; omega)
  have at_ : ∀ {z : Fin n} {c : ℕ} (hc : c < n), place S r z = c →
      S.perm (⟨r, hr⟩ : Fin S.N).castSucc ⟨c, hc⟩ = z := by
    intro z c hc e
    rw [place, e₀] at e
    have : S.pos (⟨r, hr⟩ : Fin S.N).castSucc z = ⟨c, hc⟩ := Fin.ext e
    rw [← this]
    exact Equiv.apply_symm_apply _ _
  have hc := S.hcol ⟨r, hr⟩
  have a := at_ (by omega) hx
  have b := at_ hc hy
  exact lt_of_eq_of_lt a.symm (lt_of_lt_of_eq k b)

/-- Two labels that have been exchanged stay exchanged until the end of the half-period. -/
private theorem stays {x y : Fin n} (xy : x < y) {r u : ℕ} (ru : r ≤ u) (hu : u ≤ S.N)
    (h : place S r y < place S r x) : place S u y < place S u x := by
  induction u, ru using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    have now := ih (by omega)
    by_contra k
    have ne : place S (u + 1) x ≠ place S (u + 1) y := fun e => xy.ne (place_inj S e)
    exact absurd (front_lt S ((front_iff S (by omega) y x).mp ⟨now, by omega⟩)) (by omega)

/-- The order at tick `t`: that of the half-period, reversed in every other half-period. -/
@[expose] public def Order (t : ℕ) (x y : Fin n) : Prop :=
  if t / S.N % 2 = 0 then place S (t % S.N) x < place S (t % S.N) y
  else place S (t % S.N) y < place S (t % S.N) x

private theorem order_at (hN : 0 < S.N) (q : ℕ) {r : ℕ} (hr : r ≤ S.N) (x y : Fin n) :
    Order S (S.N * q + r) x y ↔
      if q % 2 = 0 then place S r x < place S r y else place S r y < place S r x := by
  rcases hr.lt_or_eq with h | rfl
  · rw [Order, Nat.mul_add_div hN, Nat.div_eq_of_lt h, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.add_zero]
  · have e : S.N * q + S.N = S.N * (q + 1) := by ring
    rw [Order, e, Nat.mul_div_cancel_left _ hN, Nat.mul_mod_right]
    simp only [place_zero, place_end]
    have := x.isLt
    have := y.isLt
    split_ifs <;> omega

private theorem switch_at (hN : 0 < S.N) (q : ℕ) {r : ℕ} (hr : r < S.N) (x y : Fin n) :
    H28.Switch (Order S) (S.N * q + r) x y ↔ if q % 2 = 0 then Front S r x y else Front S r y x := by
  rw [H28.Switch, order_at S hN q hr.le, Nat.add_assoc, order_at S hN q (Nat.succ_le_of_lt hr)]
  split_ifs
  · exact front_iff S hr x y
  · exact front_iff S hr y x

/-- The periodic sweep of a half-period. -/
@[expose] public def sweep (hN : 0 < S.N) : H28.Sweep (univ : Finset (Fin n)) where
  L := S.N
  length := hN
  R := Order S
  domain _ := ⟨mem_univ _, mem_univ _⟩
  asymm {t x y} h k := by
    unfold Order at h k
    split_ifs at h k <;> omega
  trans {t x y z} h k := by
    unfold Order at h k ⊢
    split_ifs at h k ⊢ <;> omega
  total t {x y} _ _ ne := by
    have : place S (t % S.N) x ≠ place S (t % S.N) y := fun e => ne (place_inj S e)
    unfold Order
    split_ifs <;> omega
  antipode t x y := by
    unfold Order
    rw [Nat.add_div_right _ hN, Nat.add_mod_right]
    split_ifs <;> first | rfl | omega
  single {t x y z p} h k := by
    rw [← Nat.div_add_mod t S.N, switch_at S hN _ (Nat.mod_lt _ hN)] at h k
    split_ifs at h k <;> obtain ⟨_, a, b⟩ := h <;> obtain ⟨_, c, d⟩ := k
    · exact ⟨place_inj S (a.trans c.symm), place_inj S (b.trans d.symm)⟩
    · exact ⟨place_inj S (b.trans d.symm), place_inj S (a.trans c.symm)⟩
  reduced {t u x y} tu ut h k := by
    have dt := Nat.div_add_mod t S.N
    have du := Nat.div_add_mod u S.N
    have rt := Nat.mod_lt t hN
    have ru := Nat.mod_lt u hN
    have key : ∀ {a b : Fin n}, Front S (t % S.N) a b → Front S (u % S.N) a b → u % S.N < t % S.N →
        False := by
      intro a b f g lt
      have s := ((front_iff S ru a b).mpr g).2
      have s' := stays S (front_lt S f) (Nat.succ_le_of_lt lt) rt.le s
      have := ((front_iff S rt a b).mpr f).1
      omega
    have lo : t / S.N ≤ u / S.N := Nat.div_le_div_right tu.le
    have hi : u / S.N ≤ t / S.N + 1 := by
      rw [← Nat.add_div_right _ hN]
      exact Nat.div_le_div_right ut.le
    rw [← dt, switch_at S hN _ rt] at h
    rw [← du, switch_at S hN _ ru] at k
    rcases Nat.lt_or_eq_of_le lo with lt | eq
    · have e : u / S.N = t / S.N + 1 := by omega
      have less : u % S.N < t % S.N := by
        rw [e, Nat.mul_add, Nat.mul_one] at du
        omega
      rw [e] at k
      split_ifs at h k
      · omega
      · exact key h k less
      · exact key h k less
      · omega
    · rw [← eq] at k
      split_ifs at h k <;> exact absurd (front_lt S h) (not_lt.mpr (front_lt S k).le)

private theorem card_place_lt (r : ℕ) (y : Fin n) :
    (univ.filter fun z => place S r z < place S r y).card = place S r y := by
  have e : (univ.filter fun z => place S r z < place S r y) =
      (univ.filter fun i : Fin n => i < S.pos ⟨min r S.N, by omega⟩ y).map
        (S.perm ⟨min r S.N, by omega⟩).toEmbedding := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv]
    exact Iff.rfl
  rw [e, card_map, show (univ.filter fun i : Fin n => i < S.pos ⟨min r S.N, by omega⟩ y) =
    Iio (S.pos ⟨min r S.N, by omega⟩ y) by ext; simp, Fin.card_Iio]
  rfl

private theorem event_eq (hN : 0 < S.N) (g : ℕ) {t : ℕ} (ht : t < S.N) :
    (sweep S hN).event (fun i => i = g + 1) t = H28.hit (S.col ⟨t, ht⟩ = g) := by
  classical
  have hc := S.hcol ⟨t, ht⟩
  have order0 : ∀ x y, (sweep S hN).R t x y ↔ place S t x < place S t y := by
    intro x y
    have h := order_at S hN 0 ht.le x y
    rw [Nat.mul_zero, Nat.zero_add] at h
    exact h
  have step0 : ∀ x y, (sweep S hN).step t x y ↔ Front S t x y := by
    intro x y
    have h := switch_at S hN 0 ht x y
    rw [Nat.mul_zero, Nat.zero_add] at h
    exact h
  have rank0 : ∀ y, (sweep S hN).rank t y = place S t y := by
    intro y
    refine Eq.trans ?_ (card_place_lt S t y)
    refine congrArg Finset.card (Finset.ext fun z => ?_)
    rw [H28.Word.mem_below, order0]
    simp
  unfold H28.Word.event H28.Word.score
  congr 1
  apply propext
  constructor
  · rintro ⟨x, y, st, e⟩
    obtain ⟨_, _, hy⟩ := (step0 x y).mp st
    rw [rank0, hy] at e
    omega
  · intro e
    have at_ : ∀ c (hc : c < n), ∃ x, place S t x = c := fun c hc =>
      ⟨S.perm ⟨min t S.N, by omega⟩ ⟨c, hc⟩, by simp [place, HalfPeriod.pos]⟩
    obtain ⟨x, hx⟩ := at_ (S.col ⟨t, ht⟩) (by omega)
    obtain ⟨y, hy⟩ := at_ (S.col ⟨t, ht⟩ + 1) hc
    exact ⟨x, y, (step0 x y).mpr ⟨ht, hx, hy⟩, by rw [rank0, hy, e]⟩

private theorem accum_eq (f : ℕ → ℕ) (m : ℕ) : H28.accum f m = ∑ t ∈ range m, f t := by
  induction m with
  | zero => rfl
  | succ m ih => rw [H28.accum, ih, sum_range_succ]

/-- The sweep has as many swaps at gate `g + 1` as the half-period has in column `g`. -/
public theorem count_sweep (hN : 0 < S.N) (g : ℕ) :
    (sweep S hN).count (fun i => i = g + 1) = S.ch g := by
  classical
  have h : (sweep S hN).count (fun i => i = g + 1) =
      ∑ t ∈ range S.N, (sweep S hN).event (fun i => i = g + 1) t := by
    unfold H28.Word.count H28.span
    rw [accum_eq, accum_eq, sum_range_zero, Nat.sub_zero]
    rfl
  rw [h, HalfPeriod.ch, card_filter, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun t _ => ?_
  rw [event_eq S hN g t.isLt]
  unfold H28.hit
  congr

end K28
