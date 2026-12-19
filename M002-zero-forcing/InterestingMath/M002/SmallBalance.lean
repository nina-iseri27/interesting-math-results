import InterestingMath.M002.SmallMoves

/-!
# Equalizing the groups with only short legs
-/

open Polynomial Multiset
namespace InterestingMath.M002.Small

private theorem pure_tail {L : Profile} {v : ℕ × ℕ} (h : OnlyShort (v ::ₘ L)) :
    OnlyShort L := fun s b hm ↦ h s b (mem_cons.mpr (.inr hm))

private theorem cut {L : Profile} (h : OnlyShort L) (k : ℕ) :
    ((∀ j, (j, 0) ∈ L → j ≤ k) → leaves L ≤ k * cost L) ∧
    ((∀ j, (j, 0) ∈ L → k ≤ j) → k * cost L ≤ leaves L) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons v L ih =>
    obtain ⟨s, b⟩ := v
    obtain rfl := h s b (mem_cons_self _ _)
    specialize ih (pure_tail h)
    simp only [leaves_cons, cost_cons, add_zero, mul_add, mul_one]
    constructor
    · intro hu
      exact Nat.add_le_add (hu s (mem_cons_self _ _))
        (ih.1 fun j hj ↦ hu j (mem_cons.mpr (.inr hj)))
    · intro hl
      exact Nat.add_le_add (hl s (mem_cons_self _ _))
        (ih.2 fun j hj ↦ hl j (mem_cons.mpr (.inr hj)))

private theorem near_product {L : Profile} (h : OnlyShort L) (k : ℕ)
    (hb : ∀ s, (s, 0) ∈ L → s = k ∨ s = k + 1) :
    ∃ a b, cost L = a + b ∧ leaves L = k * cost L + b ∧
      poly L = F k 0 ^ a * F (k + 1) 0 ^ b := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | cons v L ih =>
    obtain ⟨s, b⟩ := v
    obtain rfl := h s b (mem_cons_self _ _)
    obtain ⟨i, j, hd, hp, hq⟩ := ih (pure_tail h) fun t ht ↦ hb t (mem_cons.mpr (.inr ht))
    rcases hb s (mem_cons_self _ _) with rfl | rfl
    · refine ⟨i + 1, j, ?_, ?_, ?_⟩
      · simp only [cost_cons]; omega
      · simp only [cost_cons, leaves_cons, add_zero, mul_add, mul_one]; omega
      · rw [poly_cons, hq, pow_succ]
        ring
    · refine ⟨i, j + 1, ?_, ?_, ?_⟩
      · simp only [cost_cons]; omega
      · simp only [cost_cons, leaves_cons, add_zero, mul_add, mul_one]; omega
      · rw [poly_cons, hq, pow_succ _ j]
        ring

private def squares (L : Profile) : ℕ := (L.map fun v ↦ v.1 ^ 2).sum

private theorem squares_cons (v : ℕ × ℕ) (L : Profile) :
    squares (v ::ₘ L) = v.1 ^ 2 + squares L := by simp [squares]

private theorem pure_move (i j : ℕ) (h : i + 2 ≤ j) :
    Below (F i 0 * F j 0) (F (i + 1) 0 * F (j - 1) 0) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  apply Below.of_add (R := C (t + 1))
  rw [show i + 2 + t - 1 = i + 1 + t by omega]
  norm_num [F]
  ring

/-- With a fixed number of groups and fixed total number of short legs,
the balanced allocation dominates every allocation coefficientwise. -/
theorem balance {L : Profile} (h : OnlyShort L) (k a b : ℕ)
    (hd : cost L = a + b) (hp : leaves L = k * cost L + b) :
    Below (poly L) (F k 0 ^ a * F (k + 1) 0 ^ b) := by
  by_cases he : ∃ i j M, L = (i,0) ::ₘ (j,0) ::ₘ M ∧ i + 2 ≤ j
  · obtain ⟨i, j, M, hL, hij⟩ := he
    subst L
    have hm := pure_tail (pure_tail h)
    have hg : OnlyShort ((i + 1,0) ::ₘ (j - 1,0) ::ₘ M) := by
      intro s b hb
      simp only [mem_cons, Prod.mk.injEq] at hb
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ht
      · rfl
      · rfl
      · exact hm s b ht
    refine trans ?_ (balance hg k a b ?_ ?_)
    · simpa only [poly_cons, mul_assoc] using times (pure_move i j hij) (poly M)
    · simpa only [cost_cons] using hd
    · simp only [leaves_cons, cost_cons] at hp ⊢
      omega
  have hb : ∀ i, (i,0) ∈ L → i = k ∨ i = k + 1 := by
    intro i hi
    obtain ⟨M, rfl⟩ := exists_cons_of_mem hi
    simp only [leaves_cons, cost_cons, add_zero, mul_add, mul_one] at hp hd
    by_cases hl : i < k
    · have hup : ∀ j, (j,0) ∈ M → j ≤ k := by
        intro j hj
        obtain ⟨N, rfl⟩ := exists_cons_of_mem hj
        by_contra hj
        exact he ⟨i, j, N, rfl, by omega⟩
      have := (cut (pure_tail h) k).1 hup
      omega
    by_cases hu : k + 1 < i
    · have hlo : ∀ j, (j,0) ∈ M → k + 1 ≤ j := by
        intro j hj
        obtain ⟨N, rfl⟩ := exists_cons_of_mem hj
        by_contra hj
        exact he ⟨j, i, N, cons_swap _ _ _, by omega⟩
      have := (cut (pure_tail h) (k + 1)).2 hlo
      rw [add_mul, one_mul] at this
      omega
    omega
  obtain ⟨u, v, hm, hn, hq⟩ := near_product h k hb
  obtain ⟨rfl, rfl⟩ : u = a ∧ v = b := by omega
  rw [hq]
  exact refl _
termination_by squares L
decreasing_by
  simp only [hL, squares_cons]
  have hj : j = (j - 1) + 1 := by omega
  nlinarith [show i < j - 1 by omega, congrArg (fun x : ℕ ↦ x^2) hj]

@[simp] theorem copies_cost (j n : ℕ) : cost (replicate n (j,0)) = n := by
  simp [cost]

@[simp] theorem copies_leaves (j n : ℕ) : leaves (replicate n (j,0)) = j * n := by
  simp [leaves, mul_comm]

@[simp] theorem copies_poly (j n : ℕ) : poly (replicate n (j,0)) = F j 0 ^ n := by
  simp [poly]

theorem copies_good (j n : ℕ) (hj : 2 ≤ j) : Good (replicate n (j,0)) := by
  intro v hv
  rw [eq_of_mem_replicate hv]
  exact hj

end InterestingMath.M002.Small
