import InterestingMath.M002.LongDefs

/-!
# A single stem vertex loses on the smallest sets

With `p` leaves this vertex gives only `p` smallest sets. A split into two
stem vertices supporting two and `p - 2` legs gives `2(p - 2)`.
-/

open Polynomial

namespace InterestingMath.M002.Long

theorem seg_coeff (n i : ℕ) : (seg n).coeff i = if i ≤ n then 1 else 0 := by
  induction n with
  | zero => simp [seg, coeff_one]
  | succ n ih =>
    rw [seg, coeff_add, ih, coeff_X_pow]
    split_ifs <;> omega

theorem seg_deg (n : ℕ) : (seg n).natDegree ≤ n := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    rw [seg]
    exact natDegree_add_le_of_degree_le (by omega) (natDegree_X_pow _).le

theorem tight_deg (L : List ℕ) : (tight L).natDegree ≤ L.sum := by
  induction L with
  | nil => simp [tight]
  | cons k L ih =>
    rw [tight, List.sum_cons]
    exact natDegree_mul_le.trans (Nat.add_le_add (seg_deg k) ih)

theorem tight_top (L : List ℕ) : (tight L).coeff L.sum = 1 := by
  induction L with
  | nil => simp [tight]
  | cons k L ih =>
    rw [tight, List.sum_cons, coeff_mul_add_eq_of_natDegree_le (seg_deg k) (tight_deg L)]
    simp [seg_coeff, ih]

theorem factor_deg (L : List ℕ) : (factor L).natDegree ≤ L.sum + 1 := by
  induction L with
  | nil => simp [factor]
  | cons k L ih =>
    rw [factor, List.sum_cons]
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_le.trans (Nat.add_le_add (seg_deg k) ih)).trans (by omega)
    · apply natDegree_mul_le.trans
      rw [natDegree_X_pow]
      have := tight_deg L
      omega

theorem factor_top (L : List ℕ) : (factor L).coeff (L.sum + 1) = L.length := by
  induction L with
  | nil => simp [factor, coeff_one]
  | cons k L ih =>
    rw [factor, List.sum_cons, coeff_add, Nat.add_assoc,
      coeff_mul_add_eq_of_natDegree_le (seg_deg k) (factor_deg L), ih,
      show k + (L.sum + 1) = L.sum + (k + 1) by omega, coeff_X_pow_mul, tight_top]
    simp [seg_coeff]

theorem one_stem {p d : ℕ} (hp : 6 ≤ p) (hd : p ≤ d)
    (L : List ℕ) (hl : L.length = p) (hs : L.sum + 1 = d) :
    ∃ U : Tree, leaves U = p ∧ cost U = d ∧ Good U ∧ ¬ Below (poly U) (poly [L]) := by
  let A := [d - 2, 0]
  let B := List.replicate (p - 2) 0
  have ha : A.length = 2 := rfl
  have hb : B.length = p - 2 := by simp [B]
  have hsa : A.sum = d - 2 := by simp [A]
  have hsb : B.sum = 0 := by simp [B]
  refine ⟨[A, B], ?_, ?_, ?_, ?_⟩
  · simp [leaves, ha, hb]
    omega
  · simp [cost, hsa, hsb]
    omega
  · simp [Good, ha, hb]
    omega
  · intro h
    have hx := h d
    simp only [poly, mul_one] at hx
    have eq : d = (A.sum + 1) + (B.sum + 1) := by omega
    have hc : (factor L).coeff d = p := hs ▸ (factor_top L).trans hl
    rw [hc, eq, coeff_mul_add_eq_of_natDegree_le (factor_deg A) (factor_deg B),
      factor_top, factor_top, ha, hb] at hx
    omega

end InterestingMath.M002.Long
