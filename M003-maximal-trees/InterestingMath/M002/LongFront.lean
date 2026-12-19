import InterestingMath.M002.LongTop

/-!
# Small omission counts

Dropping the restriction on fully omitted legs gives an upper bound. At the
first degree affected by leg lengths, each shortest leg forbids exactly one
choice. If no two legs fit together in the omission budget the bound is exact.
-/

open Polynomial

namespace InterestingMath.M002.Long

/-- Allow any number of legs to be omitted in their entirety. -/
noncomputable def loose : List ℕ → ℕ[X]
  | [] => 1
  | k::L => seg (k + 1) * loose L

private theorem loose_append (A B : List ℕ) : loose (A ++ B) = loose A * loose B := by
  induction A with
  | nil => simp [loose]
  | cons k A ih => simp only [List.cons_append, loose, ih, mul_assoc]

private theorem loose_const (L : List ℕ) : (loose L).coeff 0 = 1 := by
  induction L with
  | nil => simp [loose]
  | cons k L ih => simp [loose, coeff_mul, seg_coeff, ih]

private theorem le_mul {P P' Q Q' : ℕ[X]} (h : Below P P') (g : Below Q Q') :
    Below (P * Q) (P' * Q') := by
  intro i
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum (fun x _ ↦ Nat.mul_le_mul (h x.1) (g x.2))

private theorem tight_le (L : List ℕ) : Below (tight L) (loose L) := by
  induction L with
  | nil => exact fun i ↦ le_rfl
  | cons k L ih =>
    rw [tight, loose]
    exact le_mul (Below.of_add (seg.eq_2 k)) ih

private theorem factor_le (L : List ℕ) : Below (factor L) (loose L) := by
  induction L with
  | nil => exact fun i ↦ le_rfl
  | cons k L ih =>
    rw [factor, loose, seg.eq_2 k, add_mul]
    intro i
    rw [coeff_add, coeff_add]
    exact Nat.add_le_add (le_mul (fun _ ↦ le_rfl) ih i) (le_mul (fun _ ↦ le_rfl) (tight_le L) i)

theorem poly_le (T : Tree) : Below (poly T) (loose T.flatten) := by
  induction T with
  | nil => exact fun i ↦ le_rfl
  | cons L T ih =>
    rw [poly, List.flatten_cons, loose_append]
    exact le_mul (factor_le L) ih

private def Agree (d : ℕ) (P Q : ℕ[X]) : Prop := ∀ i ≤ d, P.coeff i = Q.coeff i

namespace Agree

variable {d : ℕ} {P P' Q Q' : ℕ[X]}

private theorem refl (d : ℕ) (P : ℕ[X]) : Agree d P P := fun _ _ ↦ rfl

private theorem trans (h : Agree d P P') (g : Agree d P' Q) : Agree d P Q :=
  fun i hi ↦ (h i hi).trans (g i hi)

private theorem add (h : Agree d P P') (g : Agree d Q Q') : Agree d (P + Q) (P' + Q') := by
  intro i hi
  rw [coeff_add, coeff_add, h i hi, g i hi]

private theorem mul (h : Agree d P P') (g : Agree d Q Q') : Agree d (P * Q) (P' * Q') := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [Finset.mem_antidiagonal] at hx
  rw [h x.1 (by omega), g x.2 (by omega)]

private theorem shift (d a : ℕ) (h : P.coeff 0 = 1) :
    Agree d (C a * X ^ d) (C a * X ^ d * P) := by
  intro i hi
  rw [coeff_C_mul_X_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases e : i = d
  · simp [e, h]
  · simp [e, not_le.mpr (lt_of_le_of_ne hi e)]

private theorem deficit {x y : ℕ}
    (h : Agree d (P + C x * X ^ d) P') (g : Agree d (Q + C y * X ^ d) Q')
    (hp : P'.coeff 0 = 1) (hq : Q.coeff 0 = 1) :
    Agree d (P * Q + C (x + y) * X ^ d) (P' * Q') := by
  rw [map_add, add_mul, ← add_assoc]
  have h₁ : Agree d (P * Q + C x * X ^ d) (P' * Q) := by
    refine trans ?_ (h.mul (refl d Q))
    rw [add_mul]
    exact add (refl d _) (shift d x hq)
  refine trans (h₁.add (shift d y hp)) ?_
  rw [mul_comm (C y * X ^ d), ← mul_add]
  exact mul (refl d _) g

end Agree

private theorem tight_agree (d : ℕ) (L : List ℕ) (h : ∀ x ∈ L, d ≤ x) :
    Agree d (tight L) (loose L) := by
  induction L with
  | nil => exact Agree.refl _ _
  | cons k L ih =>
    rw [tight, loose]
    simp only [List.forall_mem_cons] at h
    refine Agree.mul ?_ (ih h.2)
    intro i hi
    simp [seg_coeff, hi.trans h.1, hi.trans (h.1.trans (Nat.le_succ k))]

private theorem factor_agree (d : ℕ) (L : List ℕ)
    (h : L.Pairwise (fun x y ↦ d < (x + 1) + (y + 1))) :
    Agree d (factor L) (loose L) := by
  induction L with
  | nil => exact Agree.refl _ _
  | cons k L ih =>
    rw [factor, loose, seg.eq_2 k, add_mul]
    rw [List.pairwise_cons] at h
    refine Agree.add (Agree.mul (Agree.refl _ _) (ih h.2)) ?_
    intro i hi
    rw [coeff_X_pow_mul', coeff_X_pow_mul']
    split
    · exact tight_agree (i - (k + 1)) L (fun x hx ↦ by have := h.1 x hx; omega) _ le_rfl
    · rfl

private theorem loose_agree (k : ℕ) (L : List ℕ) (h : ∀ x ∈ L, k ≤ x) :
    Agree (k + 2) (loose L + C (L.count k) * X ^ (k + 2)) ((seg (k + 2)) ^ L.length) := by
  induction L with
  | nil => simp [loose, Agree.refl]
  | cons x L ih =>
    rw [List.count_cons, add_comm (L.count k), loose, List.length_cons, pow_succ' (seg (k + 2))]
    rw [List.forall_mem_cons] at h
    have hs : Agree (k + 2) (seg (x + 1) + C (if x == k then 1 else 0) * X ^ (k + 2))
        (seg (k + 2)) := by
      intro i hi
      rw [coeff_add, coeff_C_mul_X_pow, seg_coeff, seg_coeff, if_pos hi]
      by_cases hix : x = k
      · subst x
        simp
        split_ifs <;> omega
      · simp [hix, show i ≤ x + 1 by omega]
    have hconst : (seg (k + 2)).coeff 0 = 1 := by simp [seg_coeff]
    exact Agree.deficit hs (ih h.2) hconst (loose_const L)

/-- At the first degree sensitive to lengths, the unrestricted omission count
is reduced by the number of shortest legs. -/
theorem loose_front (k : ℕ) (L : List ℕ) (h : ∀ x ∈ L, k ≤ x) :
    (loose L).coeff (k + 2) + L.count k = ((seg (k + 2)) ^ L.length).coeff (k + 2) := by
  simpa [coeff_C_mul_X_pow] using loose_agree k L h (k + 2) le_rfl

/-- A single group attains this bound whenever no two whole legs fit. -/
theorem factor_front (k : ℕ) (L : List ℕ) (h : ∀ x ∈ L, k ≤ x)
    (hp : L.Pairwise (fun x y ↦ k + 2 < (x + 1) + (y + 1))) :
    (factor L).coeff (k + 2) + L.count k = ((seg (k + 2)) ^ L.length).coeff (k + 2) := by
  rw [factor_agree _ L hp (k + 2) le_rfl, loose_front k L h]

end InterestingMath.M002.Long
