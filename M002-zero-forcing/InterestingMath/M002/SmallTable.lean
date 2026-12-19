import InterestingMath.M002.SmallBalance

/-!
# Small deficit table

The deficit of a profile is three times its cost minus its number of leaves.
After the local moves, every surviving group with a long leg contributes at
least three to this deficit, and all other groups contribute nonnegatively.
There are therefore at most two such groups in the range considered here.
-/

open Polynomial Multiset

namespace InterestingMath.M002.Small

/-- Extremal profiles for deficits 3 through 6. -/
def top (d : ℕ) : ℕ → Profile
  | 3 => (2,1) ::ₘ replicate (d - 2) (3,0)
  | 4 => (2,1) ::ₘ (2,0) ::ₘ replicate (d - 3) (3,0)
  | 5 => (2,2) ::ₘ replicate (d - 3) (3,0)
  | _ => (2,1) ::ₘ (2,1) ::ₘ replicate (d - 4) (3,0)

private theorem good_cons {v : ℕ × ℕ} {L : Profile} (hv : 2 ≤ v.1 + v.2) (h : Good L) :
    Good (v ::ₘ L) := by
  intro w hw
  rcases mem_cons.mp hw with rfl | hm
  · exact hv
  · exact h w hm

theorem top_data {d p δ : ℕ} (hp : 6 ≤ p) (hr : p + δ = 3 * d)
    (hl : 3 ≤ δ) (hu : δ ≤ 6) :
    leaves (top d δ) = p ∧ cost (top d δ) = d ∧ Good (top d δ) := by
  obtain rfl | rfl | rfl | rfl : δ = 3 ∨ δ = 4 ∨ δ = 5 ∨ δ = 6 := by omega
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · simp only [top, leaves_cons, copies_leaves]; omega
    · simp only [top, cost_cons, copies_cost]; omega
    · simp only [top]
      repeat' refine good_cons (by decide) ?_
      exact copies_good _ _ (by decide)

/-- A certificate for one row of the comparison. `P` collects the groups
with long legs and `R` gives the nonnegative margin after balancing the rest. -/
private theorem row {L : Profile} {P Q : ℕ[X]} (h : OnlyShort L)
    (k a b : ℕ) (R : ℕ[X]) (hd : cost L = a + b)
    (hp : leaves L = k * cost L + b)
    (eq : Q = P * (F k 0 ^ a * F (k + 1) 0 ^ b) + R) :
    Below (P * poly L) Q :=
  trans (times_left (balance h k a b hd hp) P) (Below.of_add eq)

private theorem pure_table {L : Profile} (h : OnlyShort L) {d δ : ℕ}
    (hd : cost L = d) (hp : 6 ≤ leaves L) (hr : leaves L + δ = 3 * d)
    (hl : 3 ≤ δ) (hu : δ ≤ 6) : Below (poly L) (poly (top d δ)) := by
  rw [← one_mul (poly L)]
  obtain rfl | rfl | rfl | rfl : δ = 3 ∨ δ = 4 ∨ δ = 5 ∨ δ = 6 := by omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = t + 3 := ⟨d - 3, by omega⟩
    refine row h 2 3 t ((X + 3)^t) (by omega) (by omega) ?_
    norm_num [top, F, show t + 3 - 2 = t + 1 by omega, pow_succ]
    ring
  · obtain ⟨t, rfl⟩ : ∃ t, d = t + 4 := ⟨d - 4, by omega⟩
    refine row h 2 4 t ((X + 2) * (X + 3)^t) (by omega) (by omega) ?_
    norm_num [top, F, show t + 4 - 3 = t + 1 by omega, pow_succ]
    ring
  · by_cases hd4 : d = 4
    · rw [hd4]
      refine row h 1 1 3 (X^2 + 5*X + 4) (by omega) (by omega) ?_
      simp only [top, poly_cons, copies_poly]
      norm_num [F]
      ring
    obtain ⟨t, rfl⟩ : ∃ t, d = t + 5 := ⟨d - 5, by omega⟩
    refine row h 2 5 t ((2*X^2 + 7*X + 4) * (X + 3)^t) (by omega) (by omega) ?_
    norm_num [top, F, show t + 5 - 3 = t + 2 by omega, pow_succ]
    ring
  · by_cases hd4 : d = 4
    · rw [hd4]
      refine row h 1 2 2 (2*X^2 + 6*X + 5) (by omega) (by omega) ?_
      simp only [top, poly_cons, copies_poly]
      norm_num [F]
      ring
    by_cases hd5 : d = 5
    · rw [hd5]
      refine row h 1 1 4 (X^3 + 7*X^2 + 15*X + 11) (by omega) (by omega) ?_
      simp only [top, poly_cons, copies_poly]
      norm_num [F]
      ring
    obtain ⟨t, rfl⟩ : ∃ t, d = t + 6 := ⟨d - 6, by omega⟩
    refine row h 2 6 t ((2*X^3 + 12*X^2 + 24*X + 17) * (X + 3)^t) (by omega) (by omega) ?_
    norm_num [top, F, show t + 6 - 4 = t + 2 by omega, pow_succ]
    ring

/-- When the head is the sole group containing a long leg, its parameters
and the total deficit determine the number of copies of each linear factor. -/
private theorem one_table {L : Profile} (h : OnlyShort L) {d δ s b : ℕ}
    (hd : 1 + b + cost L = d) (hp : 6 ≤ s + b + leaves L)
    (hr : s + b + leaves L + δ = 3 * d)
    (hu : δ ≤ 6) (hs : s ≤ 2) (hb : 1 ≤ b) (hm : leaves L ≤ 3 * cost L) :
    Below (F s b * poly L) (poly (top d δ)) := by
  obtain rfl | rfl | rfl | rfl : δ = 3 ∨ δ = 4 ∨ δ = 5 ∨ δ = 6 := by omega
  · obtain ⟨rfl, rfl⟩ : s = 2 ∧ b = 1 := by omega
    obtain ⟨t, rfl⟩ : ∃ t, d = t + 3 := ⟨d - 3, by omega⟩
    refine row h 2 0 (t + 1) 0 (by omega) (by omega) ?_
    simp only [top, poly_cons, copies_poly]
    rw [show t + 3 - 2 = t + 1 by omega, pow_zero, one_mul, add_zero]
  · obtain rfl : b = 1 := by omega
    obtain ⟨t, rfl⟩ : ∃ t, d = t + 4 := ⟨d - 4, by omega⟩
    obtain rfl | rfl : s = 1 ∨ s = 2 := by omega
    · refine row h 2 0 (t + 2) ((X^2 + 3*X) * (X + 3)^t) (by omega) (by omega) ?_
      norm_num [top, F, show t + 4 - 3 = t + 1 by omega, pow_succ]
      ring
    · refine row h 2 1 (t + 1) 0 (by omega) (by omega) ?_
      simp only [top, poly_cons, copies_poly]
      rw [show t + 4 - 3 = t + 1 by omega, pow_one, add_zero]
  · obtain ⟨t, rfl⟩ : ∃ t, d = t + 4 := ⟨d - 4, by omega⟩
    obtain rfl | rfl : b = 1 ∨ b = 2 := by omega
    · obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      · refine row h 2 0 (t + 2) ((3*X^2 + 10*X + 3) * (X + 3)^t) (by omega) (by omega) ?_
        norm_num [top, F, show t + 4 - 3 = t + 1 by omega, pow_succ]
        ring
      · refine row h 2 1 (t + 1) ((X^2 + 3*X) * (X + 3)^t) (by omega) (by omega) ?_
        norm_num [top, F, show t + 4 - 3 = t + 1 by omega, pow_succ]
        ring
      · refine row h 2 2 t (X * (X + 3)^t) (by omega) (by omega) ?_
        norm_num [top, F, show t + 4 - 3 = t + 1 by omega, pow_succ]
        ring
    · obtain rfl : s = 2 := by omega
      refine row h 2 0 (t + 1) 0 (by omega) (by omega) ?_
      simp only [top, poly_cons, copies_poly]
      rw [show t + 4 - 3 = t + 1 by omega, pow_zero, one_mul, add_zero]
  · obtain ⟨t, rfl⟩ : ∃ t, d = t + 4 := ⟨d - 4, by omega⟩
    obtain rfl | rfl : b = 1 ∨ b = 2 := by omega
    · obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      · refine row h 2 1 (t + 1) ((3*X^2 + 7*X + 3) * (X + 3)^t) (by omega) (by omega) ?_
        norm_num [top, F, pow_succ]
        ring
      · refine row h 2 2 t ((X^2 + 2*X + 1) * (X + 3)^t) (by omega) (by omega) ?_
        norm_num [top, F]
        ring
      · cases t with
        | zero =>
          refine row h 1 1 1 (X^2 + 3*X + 3) (by omega) (by omega) ?_
          simp only [top, poly_cons, copies_poly]
          norm_num [F]
          ring
        | succ k =>
          refine row h 2 3 k ((X^2 + 3*X + 3) * (X + 3)^k) (by omega) (by omega) ?_
          norm_num [top, F, pow_succ]
          ring
    · obtain rfl | rfl : s = 1 ∨ s = 2 := by omega
      · refine row h 2 0 (t + 1) (X^2 * (X + 3)^t) (by omega) (by omega) ?_
        norm_num [top, F, pow_succ]
        ring
      · refine row h 2 1 t ((X + 3)^t) (by omega) (by omega) ?_
        norm_num [top, F]
        ring

theorem long_deficit {L : Profile} (ht : Tight L) (hl : ¬ OnlyShort L) :
    leaves L + 3 ≤ 3 * cost L := by
  obtain ⟨s, b, R, rfl⟩ := find_long hl
  have hs := (ht s (b + 1) (mem_cons_self _ _)).2 (by omega)
  have hr := three_bound (tight_tail ht)
  simp only [leaves_cons, cost_cons]
  omega

theorem table {L : Profile} (h : OnlyShort L ∨ Tight L) {d δ : ℕ}
    (hd : cost L = d) (hp : 6 ≤ leaves L) (hr : leaves L + δ = 3 * d)
    (hl : 3 ≤ δ) (hu : δ ≤ 6) : Below (poly L) (poly (top d δ)) := by
  by_cases hs : OnlyShort L
  · exact pure_table hs hd hp hr hl hu
  have ht := h.resolve_left hs
  obtain ⟨s, b, R, rfl⟩ := find_long hs
  have hs₂ := (ht s (b + 1) (mem_cons_self _ _)).2 (by omega)
  have htR := tight_tail ht
  simp only [leaves_cons, cost_cons] at hd hp hr
  rw [poly_cons]
  by_cases hR : OnlyShort R
  · exact one_table hR hd hp hr hu hs₂ (by omega) (three_bound htR)
  obtain ⟨u, v, S, rfl⟩ := find_long hR
  have hu₂ := (htR u (v + 1) (mem_cons_self _ _)).2 (by omega)
  have htS := tight_tail htR
  have hm := three_bound htS
  simp only [leaves_cons, cost_cons] at hd hp hr
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
      s = 2 ∧ b = 0 ∧ u = 2 ∧ v = 0 ∧ δ = 6 := by omega
  have hS : OnlyShort S := by
    by_contra hn
    have := long_deficit htS hn
    omega
  simp only [poly_cons, top, copies_poly]
  have hq := balance hS 2 0 (d - 4) (by omega) (by omega)
  rw [pow_zero, one_mul] at hq
  exact times_left (times_left hq _) _

end InterestingMath.M002.Small
