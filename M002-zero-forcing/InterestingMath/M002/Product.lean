import InterestingMath.M002.Basic

/-!
# Integer partitions forced by the constant coefficient

Cubing each part lets us compare products with powers of three over the naturals.
A part 2 loses a factor 8/9, a part 4 loses two such factors, and a part
outside {2,3,4} loses strictly more than two. A partition into threes and one
part from {2,3,4} realizes at least (8/9) ^ 2 of the cubed-product bound.
-/

open Polynomial

namespace InterestingMath.M002

/-- Count each part 2 once, each 3 zero times, and all other parts twice. -/
def penalty (L : Profile) : ℕ :=
  (L.map (fun v ↦ if v.1 + v.2 = 3 then 0 else if v.1 + v.2 = 2 then 1 else 2)).sum

private def loss (n : ℕ) := if n = 3 then 0 else if n = 2 then 1 else 2

private theorem loss_cons (v : ℕ × ℕ) (L : Profile) :
    penalty (v ::ₘ L) = loss (v.1 + v.2) + penalty L := by simp [penalty, loss]

private theorem factor_zero (s b : ℕ) : (F s b).coeff 0 = s + b := by
  change constantCoeff (F s b) = _
  simp only [F, map_add, map_mul, map_pow]
  simp

private theorem product_zero (v : ℕ × ℕ) (L : Profile) :
    (poly (v ::ₘ L)).coeff 0 = (v.1 + v.2) * (poly L).coeff 0 := by
  rw [poly_cons, mul_coeff_zero, factor_zero]

private theorem big_part (k : ℕ) : 81 * (5 + k) ^ 3 < 64 * 3 ^ (5 + k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc 5 k 1, pow_succ 3 (5 + k)]
    calc
      _ ≤ 81 * (5 + k) ^ 3 * 3 := by ring_nf; omega
      _ < _ := by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

private theorem bad_part {n : ℕ} (h : ¬ (2 ≤ n ∧ n ≤ 4)) :
    81 * n ^ 3 < 64 * 3 ^ n := by
  have : n = 0 ∨ n = 1 ∨ 5 ≤ n := by omega
  rcases this with rfl | rfl | hn
  · decide
  · decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact big_part k

private theorem part_bound (n : ℕ) : 9 ^ (loss n) * n ^ 3 ≤ 8 ^ (loss n) * 3 ^ n := by
  by_cases h : 2 ≤ n ∧ n ≤ 4
  · have : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · rw [show loss n = 2 by simp [loss, show n ≠ 3 by omega, show n ≠ 2 by omega]]
    exact (bad_part h).le

private theorem weighted_bound (L : Profile) :
    9 ^ (penalty L) * ((poly L).coeff 0) ^ 3 ≤ 8 ^ (penalty L) * 3 ^ (leaves L) := by
  induction L using Multiset.induction_on with
  | empty => simp [penalty]
  | cons v L ih =>
    rw [loss_cons, product_zero, leaves_cons, pow_add, pow_add, pow_add, mul_pow,
      mul_mul_mul_comm, mul_mul_mul_comm (8 ^ _)]
    exact Nat.mul_le_mul (part_bound _) ih

private theorem plain_bound (L : Profile) : ((poly L).coeff 0) ^ 3 ≤ 3 ^ (leaves L) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 ^ (penalty L) by positivity)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 8 ≤ 9) _)).trans
    (weighted_bound L)

/-- Realize q triples and one remaining group. Allocate b long legs among them. -/
private theorem realize (q r b : ℕ) (hr : 2 ≤ r) (hb : b ≤ q * 3 + r) :
    ∃ M : Profile, leaves M = q * 3 + r ∧ cost M = q + 1 + b ∧ Good M ∧
      (poly M).coeff 0 = 3 ^ q * r := by
  induction q generalizing b with
  | zero =>
    refine ⟨(r - b, b) ::ₘ 0, ?_, ?_, ?_, ?_⟩
    · rw [leaves_cons, leaves_zero]
      dsimp
      omega
    · rw [cost_cons, cost_zero]
      simp
    · simp [Good]; omega
    · rw [product_zero, poly_zero]
      simp
      omega
  | succ q ih =>
    let t := min b 3
    have ht : 3 - t + t = 3 := by unfold t; omega
    obtain ⟨M, hl, hc, hg, hm⟩ := ih (b - t) (by unfold t; omega)
    refine ⟨(3 - t, t) ::ₘ M, ?_, ?_, ?_, ?_⟩
    · simp only [leaves_cons, ht, hl]; omega
    · simp only [cost_cons, hc]; unfold t; omega
    · intro v hv
      rcases Multiset.mem_cons.mp hv with rfl | hv
      · change 2 ≤ 3 - t + t
        omega
      · exact hg v hv
    · simp only [product_zero, ht, hm, pow_succ]
      ring

private theorem attainable {p d : ℕ} (hp : 6 ≤ p) (hd : 3 * d > p + 6) (hdp : d < p) :
    ∃ M : Profile, leaves M = p ∧ cost M = d ∧ Good M ∧
      64 * 3 ^ p ≤ 81 * ((poly M).coeff 0) ^ 3 := by
  let q := (p - 2) / 3
  let r := p - q * 3
  have hqr : q * 3 + r = p := by unfold r q; omega
  have hr : 2 ≤ r ∧ r ≤ 4 := by unfold r q; omega
  have hdq : q + 1 ≤ d := by unfold q; omega
  obtain ⟨M, hl, hc, hg, hm⟩ := realize q r (d - (q + 1)) hr.1 (by omega)
  refine ⟨M, hl.trans hqr, by omega, hg, ?_⟩
  have hpart : 64 * 3 ^ r ≤ 81 * r ^ 3 := by
    have : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  rw [hm, ← hqr, Nat.pow_add, Nat.pow_mul, Nat.mul_pow]
  calc
    _ = (3 ^ q) ^ 3 * (64 * 3 ^ r) := by ring
    _ ≤ (3 ^ q) ^ 3 * (81 * r ^ 3) := Nat.mul_le_mul_left _ hpart
    _ = _ := by ring

private theorem penalty_le {L : Profile}
    (h : 64 * 3 ^ (leaves L) ≤ 81 * ((poly L).coeff 0) ^ 3) : penalty L ≤ 2 := by
  by_contra hn
  have hs : 81 * 8 ^ (penalty L) < 64 * 9 ^ (penalty L) := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 3 ≤ penalty L by omega)
    rw [ht, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_left (by decide) t)
      (by positivity)
  apply absurd (Nat.mul_le_mul_left (9 ^ (penalty L)) h)
  apply not_le.mpr
  calc
    _ = 81 * (9 ^ (penalty L) * ((poly L).coeff 0) ^ 3) := by ring
    _ ≤ 81 * (8 ^ (penalty L) * 3 ^ (leaves L)) := Nat.mul_le_mul_left _ (weighted_bound L)
    _ = 81 * 8 ^ (penalty L) * 3 ^ (leaves L) := by ring
    _ < 64 * 9 ^ (penalty L) * 3 ^ (leaves L) :=
      Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = _ := by ring

private theorem part_range {L : Profile}
    (h : 64 * 3 ^ (leaves L) ≤ 81 * ((poly L).coeff 0) ^ 3) (v : ℕ × ℕ) (hv : v ∈ L) :
    2 ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ 4 := by
  obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [leaves_cons, product_zero, Nat.pow_add, Nat.mul_pow, ← Nat.mul_assoc,
    ← Nat.mul_assoc] at h
  by_contra hn
  exact (Nat.not_lt.mpr h)
    (Nat.mul_lt_mul_of_lt_of_le (bad_part hn) (plain_bound M) (by positivity))

/-- Necessity of the integer-product extremizers when the cost exceeds the threshold. -/
theorem product_bound {p d : ℕ} {L : Profile} (hp : 6 ≤ p) (hd : 3 * d > p + 6)
    (hdp : d < p) (hl : leaves L = p) (hc : cost L = d)
    (h : ∀ M : Profile, leaves M = p → cost M = d → Good M → Below (poly M) (poly L)) :
    Good L ∧ (∀ v ∈ L, v.1 + v.2 ≤ 4) ∧ penalty L ≤ 2 := by
  subst d
  obtain ⟨M, hm, hd', hg, hw⟩ := attainable hp hd hdp
  have h0 := h M hm hd' hg 0
  have hb : 64 * 3 ^ (leaves L) ≤ 81 * ((poly L).coeff 0) ^ 3 := by
    rw [hl]
    exact hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h0 3))
  exact ⟨fun v hv ↦ (part_range hb v hv).1,
    fun v hv ↦ (part_range hb v hv).2, penalty_le hb⟩

end InterestingMath.M002
