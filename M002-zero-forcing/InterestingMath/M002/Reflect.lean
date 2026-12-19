import InterestingMath.M002.LongDefs

/-!
# Relating the two polynomial conventions

A short leg is recorded as 0 and a long leg as 1. Every list of these
entries is compressed to its two counts. The reflection uses the cost,
including for a bare stem vertex where the omitted-vertex factor is 1.
-/

open Polynomial

namespace InterestingMath.M002

private theorem binom_degree (b : ℕ) : ((X + 1 : ℕ[X]) ^ b).natDegree ≤ b := by
  apply natDegree_pow_le.trans
  have h : (X + 1 : ℕ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℕ)
  simp [h]

private theorem local_degree (s b : ℕ) : (F s b).natDegree ≤ 1 + b := by
  unfold F
  apply natDegree_add_le_of_degree_le
  · exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_add_C s).le (binom_degree b))
  · apply natDegree_mul_le.trans
    rw [natDegree_C]
    have := binom_degree (b - 1)
    omega

private theorem profile_degree (L : Profile) : (poly L).natDegree ≤ cost L := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons v L ih =>
    rw [cost_cons, poly_cons]
    exact natDegree_mul_le.trans (Nat.add_le_add (local_degree _ _) ih)

private theorem binom_reflect (b : ℕ) :
    reflect b ((X + 1 : ℕ[X]) ^ b) = (X + 1) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hd : (X + 1 : ℕ[X]).natDegree ≤ 1 := by simpa using (binom_degree 1)
    rw [pow_succ, reflect_mul _ _ (binom_degree b) hd, ih]
    simp [add_comm]

private theorem shift_reflect (k b : ℕ) :
    reflect (k + b) ((X + 1 : ℕ[X]) ^ b) = X ^ k * (X + 1) ^ b := by
  conv_lhs => rw [← one_mul ((X + 1 : ℕ[X]) ^ b)]
  rw [reflect_mul _ _ (by simp : (1 : ℕ[X]).natDegree ≤ k) (binom_degree b),
    reflect_one, binom_reflect]

private theorem short_step (s b : ℕ) :
    reflect (1 + b) (F (s + 1) b) =
      reflect (1 + b) (F s b) + X * (X + 1) ^ b := by
  have he : F (s + 1) b = F s b + (X + 1) ^ b := by
    simp only [F, map_add, map_one]
    ring
  rw [he, reflect_add, shift_reflect, pow_one]

private theorem long_step (s b : ℕ) :
    reflect (1 + (b + 1)) (F s (b + 1)) =
      (X + 1) * reflect (1 + b) (F s b) + X ^ 2 * (X + 1) ^ b := by
  have he : F s (b + 1) = (X + 1) * F s b + (X + 1) ^ b := by
    cases b with
    | zero => simp [F]; ring
    | succ b =>
      simp only [F, map_add, map_one, Nat.add_sub_cancel, pow_succ]
      ring
  have hy : reflect 1 (X + 1 : ℕ[X]) = X + 1 := by simp [add_comm]
  have hd : (X + 1 : ℕ[X]).natDegree ≤ 1 := by simpa using (binom_degree 1)
  rw [he, reflect_add, Nat.add_comm b 1, reflect_mul _ _ hd (local_degree s b), hy,
    ← Nat.add_assoc, shift_reflect]

private theorem group_reflect (A : List ℕ) (h : ∀ k ∈ A, k ≤ 1) :
    A.sum ≤ A.length ∧ Long.tight A = (X + 1) ^ A.sum ∧
      Long.factor A = reflect (1 + A.sum) (F (A.length - A.sum) A.sum) := by
  induction A with
  | nil => simp [Long.factor, Long.tight, F]
  | cons k A ih =>
    obtain ⟨hb, ht, hf⟩ := ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
    have hk := h k List.mem_cons_self
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp only [List.sum_cons, List.length_cons, Long.tight, Long.factor, Long.seg, ht,
        hf, pow_one, one_mul, zero_add]
      rw [show A.length + 1 - A.sum = A.length - A.sum + 1 by omega, short_step]
      exact ⟨by omega, trivial, rfl⟩
    · simp only [List.sum_cons, List.length_cons, Long.tight, Long.factor, Long.seg, ht,
        hf, Nat.zero_add, pow_one]
      rw [add_comm (1 : ℕ[X]) X, Nat.add_comm 1 A.sum, Nat.add_sub_add_right, long_step,
        pow_succ' (X + 1 : ℕ[X]) A.sum]
      rw [Nat.add_comm 1 A.sum]
      exact ⟨by omega, rfl, rfl⟩

private def compress : Long.Tree → Profile
  | [] => 0
  | A :: T => (A.length - A.sum, A.sum) ::ₘ compress T

private theorem compress_spec (T : Long.Tree) (h : ∀ k ∈ T.flatten, k ≤ 1) :
    leaves (compress T) = Long.leaves T ∧ cost (compress T) = Long.cost T ∧
      Long.poly T = reflect (cost (compress T)) (poly (compress T)) := by
  induction T with
  | nil => simp [compress, Long.leaves, Long.cost, Long.poly]
  | cons A T ih =>
    simp only [List.flatten_cons, List.mem_append] at h
    obtain ⟨hl, hc, hp⟩ := ih (fun k hk ↦ h k (Or.inr hk))
    obtain ⟨hb, _, hf⟩ := group_reflect A (fun k hk ↦ h k (Or.inl hk))
    refine ⟨?_, ?_, ?_⟩
    · simp only [compress, leaves_cons, Nat.sub_add_cancel hb, hl, Long.leaves,
        List.flatten_cons, List.length_append]
    · simp only [compress, cost_cons, hc, Long.cost, List.length_cons,
        List.flatten_cons, List.sum_append]
      omega
    · rw [Long.poly, hf, hp, compress, cost_cons, poly_cons,
        reflect_mul _ _ (local_degree _ _) (profile_degree _)]

private theorem expand_profile (L : Profile) (hg : Good L) :
    ∃ T : Long.Tree, compress T = L ∧ Long.Good T ∧ ∀ k ∈ T.flatten, k ≤ 1 := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨[], rfl, by simp [Long.Good], by simp⟩
  | cons v L ih =>
    obtain ⟨T, he, ht, hh⟩ := ih (fun w hw ↦ hg w (Multiset.mem_cons.mpr (Or.inr hw)))
    let A := List.replicate v.1 0 ++ List.replicate v.2 1
    have hs : A.sum = v.2 := by simp [A]
    have hl : A.length = v.1 + v.2 := by simp [A]
    refine ⟨A :: T, ?_, ?_, ?_⟩
    · simp [compress, hs, hl, he]
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · rw [hl]
        exact hg v (Multiset.mem_cons.mpr (Or.inl rfl))
      · exact ht B hB
    · intro k hk
      rw [List.flatten_cons, List.mem_append] at hk
      rcases hk with hk | hk
      · simp only [A, List.mem_append, List.mem_replicate] at hk
        omega
      · exact hh k hk

/-- Realize a good short-leg profile on a path stem and reverse the exponents. -/
theorem from_profile (L : Profile) (hg : Good L) :
    ∃ T : Long.Tree, Long.leaves T = leaves L ∧ Long.cost T = cost L ∧ Long.Good T ∧
      Long.poly T = Polynomial.reflect (cost L) (poly L) := by
  obtain ⟨T, rfl, ht, hh⟩ := expand_profile L hg
  obtain ⟨hl, hc, hp⟩ := compress_spec T hh
  exact ⟨T, hl.symm, hc.symm, ht, hp⟩

/-- Compress a tree with lengths one and two, allowing empty and singleton groups. -/
theorem to_profile (T : Long.Tree) (h : ∀ k ∈ T.flatten, k ≤ 1) :
    ∃ L : Profile, leaves L = Long.leaves T ∧ cost L = Long.cost T ∧
      Long.poly T = Polynomial.reflect (Long.cost T) (poly L) := by
  obtain ⟨hl, hc, hp⟩ := compress_spec T h
  exact ⟨compress T, hl, hc, hc ▸ hp⟩

end InterestingMath.M002
