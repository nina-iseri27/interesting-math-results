import InterestingMath.M002.Basic

/-!
# Local coefficient comparisons for the small side

A pair `(s,b)` has `s` short and `b` long legs. With at most six units of
deficit, these moves eventually leave either only short legs, or at most
three short legs per group and at most two when the group has a long leg.
-/

open Polynomial Multiset

namespace InterestingMath.M002.Small

theorem refl (p : ℕ[X]) : Below p p := fun _ ↦ le_rfl

theorem trans {p q r : ℕ[X]} (h : Below p q) (g : Below q r) : Below p r :=
  fun i ↦ (h i).trans (g i)

theorem times {p q : ℕ[X]} (h : Below p q) (r : ℕ[X]) : Below (p * r) (q * r) := by
  intro i
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun t _ ↦ Nat.mul_le_mul_right _ (h t.1)

theorem times_left {p q : ℕ[X]} (h : Below p q) (r : ℕ[X]) : Below (r * p) (r * q) := by
  rw [mul_comm r, mul_comm r]
  exact times h r

@[simp] theorem pureF (i : ℕ) : F i 0 = X + C i := by simp [F]

private theorem quadratic (s b : ℕ) :
    F s (b + 1) = (X^2 + (C s + 1) * X + C (s + (b + 1))) * (X + 1)^b := by
  norm_num [F, pow_succ]
  ring

/-- A long leg and three short legs suffice to split a group in two. -/
private theorem split_group (s b : ℕ) :
    Below (F (s + 3) (b + 1)) (F 2 0 * F (s + 2) b) := by
  cases b with
  | zero =>
    apply Below.of_add (R := C s)
    norm_num [F]
    ring
  | succ b =>
    apply Below.of_add (R := (C s * (X + 1) + C (b + 1)) * (X + 1)^b)
    norm_num [quadratic, pureF, pow_succ]
    ring

/-- Move a long leg into a large pure group and split the latter. -/
private theorem move_split (s b z : ℕ) (hz : s + (b + 1) ≤ z + 4) :
    Below (F s (b + 1) * F (z + 4) 0)
      (F (s + 1) b * (F 2 0 * F (z + 2) 0)) := by
  refine trans (q := F (s + 1) b * F (z + 3) 1) ?_ (times_left (split_group z 0) _)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hz
  have hk' : z + 3 = s + b + k := by omega
  rw [show z + 4 = s + b + k + 1 by omega, hk']
  cases b with
  | zero =>
    apply Below.of_add (R := X * C k)
    norm_num [F]
    ring
  | succ b =>
    apply Below.of_add (R := X * (C k * (X + 1) + C (b + 1) * X) * (X + 1)^b)
    norm_num [quadratic, pureF, pow_succ]
    ring

private theorem exceptional :
    Below (F 2 3 * F 4 0) (F 2 2 * (F 2 0 * F 3 0)) := by
  apply Below.of_add (R := X^3 + 2*X^2 + 5*X + 4)
  norm_num [F]
  ring

/-- Redistribute two large pure groups and use up one long leg. Here
`s + b + 3 = a + 5` is the size of the group with long legs. -/
private theorem move_two (s b a u v : ℕ) (ha : s + (b + 3) = a + 5) :
    Below (F s (b + 3) * F (u + 4) 0 * F (v + 4) 0)
      (F s (b + 2) * F (u + 3) 0 * F (v + 3) 0 * F 3 0) := by
  let h₀ : ℕ[X] := 2*X^4 + (3*C s+7)*X^3 + (14*C s+3*C a+4)*X^2 +
    (11*C s+14*C a+27)*X + 28+11*C a
  let h₁ : ℕ[X] := X^3 + (C s+5)*X^2 + (5*C s+4+C a)*X + 16+5*C a
  let h₂ : ℕ[X] := 2*X^2 + (2*C s+1)*X + 7+2*C a
  apply Below.of_add (R :=
    (h₀ + (X+1) * ((C u + C v) * h₁ + C u * C v * h₂)) * (X+1)^b)
  rw [quadratic s (b + 2), quadratic s (b + 1), ha, show s + (b + 2) = a + 4 by omega]
  dsimp [h₀, h₁, h₂]
  norm_num [pureF, pow_succ]
  ring

/-- All groups have only short legs. Empty groups are allowed. -/
def OnlyShort (L : Profile) : Prop := ∀ s b, (s, b) ∈ L → b = 0

/-- Each group has at most three short legs, at most two if it has a long leg. -/
def Tight (L : Profile) : Prop :=
  ∀ s b, (s, b) ∈ L → s ≤ 3 ∧ (0 < b → s ≤ 2)

theorem find_long {L : Profile} (h : ¬ OnlyShort L) :
    ∃ s b M, L = (s, b + 1) ::ₘ M := by
  by_contra hn
  apply h
  rintro s (_ | b) hm
  · rfl
  · exact (hn ⟨s, b, exists_cons_of_mem hm⟩).elim

theorem tight_tail {L : Profile} {v : ℕ × ℕ} (h : Tight (v ::ₘ L)) : Tight L :=
  fun s b hm ↦ h s b (mem_cons.mpr (.inr hm))

theorem three_bound {L : Profile} (h : Tight L) : leaves L ≤ 3 * cost L := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons v L ih =>
    obtain ⟨s, b⟩ := v
    have := (h s b (mem_cons_self _ _)).1
    specialize ih (tight_tail h)
    simp only [leaves_cons, cost_cons]
    omega

private theorem tight_or_large {L : Profile}
    (h : ∀ s b, (s, b + 1) ∈ L → s ≤ 2) :
    Tight L ∨ ∃ z M, L = (z + 4, 0) ::ₘ M := by
  by_cases he : ∃ z M, L = (z + 4, 0) ::ₘ M
  · exact .inr he
  left
  rintro s (_ | b) hm
  · have hs : s ≤ 3 := by
      by_contra hn
      rw [show s = s - 4 + 4 by omega] at hm
      exact he ⟨s - 4, exists_cons_of_mem hm⟩
    exact ⟨hs, by omega⟩
  · specialize h s b hm
    omega

/-- A simultaneous step preserves both totals and increases the number of groups.
The total number of long legs therefore decreases. -/
private theorem step (L : Profile) (hs : 3 * cost L ≤ leaves L + 6)
    (hn : ¬ OnlyShort L) (ht : ¬ Tight L) :
    ∃ M, leaves M = leaves L ∧ cost M = cost L ∧
      Below (poly L) (poly M) ∧ L.card < M.card := by
  by_cases he : ∃ s b, (s + 3, b + 1) ∈ L
  · obtain ⟨s, b, hm⟩ := he
    obtain ⟨R, rfl⟩ := exists_cons_of_mem hm
    refine ⟨(2, 0) ::ₘ (s + 2, b) ::ₘ R, ?_, ?_, ?_, ?_⟩
    · simp only [leaves_cons]; omega
    · simp only [cost_cons]; omega
    · simp only [poly_cons, ← mul_assoc]
      exact times (split_group s b) _
    · simp
  have h : ∀ s b, (s, b + 1) ∈ L → s ≤ 2 := by
    intro s b hm
    by_contra hh
    rw [show s = s - 3 + 3 by omega] at hm
    exact he ⟨s - 3, b, hm⟩
  obtain ⟨s, b, R, rfl⟩ := find_long hn
  have h₂ := h s b (mem_cons_self _ _)
  have hr : ∀ i j, (i, j + 1) ∈ R → i ≤ 2 :=
    fun i j hm ↦ h i j (mem_cons.mpr (.inr hm))
  have hnR : ¬ Tight R := by
    intro hR
    apply ht
    intro i j hm
    rcases mem_cons.mp hm with heq | hmem
    · simp only [Prod.mk.injEq] at heq
      omega
    exact hR i j hmem
  obtain ⟨z, S, rfl⟩ := (tight_or_large hr).resolve_left hnR
  by_cases hz : s + (b + 1) ≤ z + 4
  · refine ⟨(s + 1, b) ::ₘ (2, 0) ::ₘ (z + 2, 0) ::ₘ S, ?_, ?_, ?_, ?_⟩
    · simp only [leaves_cons]; omega
    · simp only [cost_cons]; omega
    · simpa only [poly_cons, mul_assoc] using times (move_split s b z hz) (poly S)
    · simp
  have htS : ∀ i j, (i, j + 1) ∈ S → i ≤ 2 :=
    fun i j hm ↦ hr i j (mem_cons.mpr (.inr hm))
  rcases tight_or_large htS with hS | ⟨w, T, rfl⟩
  · have hbound := three_bound hS
    simp only [leaves_cons, cost_cons] at hs
    obtain ⟨rfl, rfl, rfl⟩ : s = 2 ∧ b = 2 ∧ z = 0 := by omega
    refine ⟨(2, 2) ::ₘ (2, 0) ::ₘ (3, 0) ::ₘ S, ?_, ?_, ?_, ?_⟩
    · simp only [leaves_cons]; omega
    · simp only [cost_cons]; omega
    · simpa only [poly_cons, mul_assoc] using times exceptional (poly S)
    · simp
  · refine ⟨(s, b) ::ₘ (z + 3, 0) ::ₘ (w + 3, 0) ::ₘ (3, 0) ::ₘ T, ?_, ?_, ?_, ?_⟩
    · simp only [leaves_cons]; omega
    · simp only [cost_cons]; omega
    · have ha : s + (b - 2 + 3) = s + b - 4 + 5 := by omega
      have hx := times (move_two s (b - 2) (s + b - 4) z w ha) (poly T)
      rw [show b - 2 + 3 = b + 1 by omega, show b - 2 + 2 = b by omega] at hx
      simpa only [poly_cons, mul_assoc] using hx
    · simp

private theorem card_bound (L : Profile) : L.card ≤ cost L := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons v L ih =>
    simp only [card_cons, cost_cons]
    omega

theorem reduce (L : Profile) (hs : 3 * cost L ≤ leaves L + 6) :
    ∃ M, leaves M = leaves L ∧ cost M = cost L ∧
      Below (poly L) (poly M) ∧ (OnlyShort M ∨ Tight M) := by
  by_cases he : OnlyShort L ∨ Tight L
  · exact ⟨L, rfl, rfl, refl _, he⟩
  obtain ⟨M, hp, hd, hle, hc⟩ := step L hs (fun h ↦ he (.inl h)) (fun h ↦ he (.inr h))
  obtain ⟨N, hn, hm, hq, ht⟩ := reduce M (by omega)
  exact ⟨N, hn.trans hp, hm.trans hd, trans hle hq, ht⟩
termination_by cost L - L.card
decreasing_by
  have := card_bound M
  omega

end InterestingMath.M002.Small
