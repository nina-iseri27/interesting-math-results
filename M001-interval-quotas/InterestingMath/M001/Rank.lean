import InterestingMath.M001.Alternating
import Mathlib.Algebra.Order.Chebyshev

/-!
# Rank inequalities from alternating allocation

We fix a core R of mandatory points throughout the induction. This keeps all
weights on the original ground set and avoids renumbering the remaining points.
-/

open Finset

namespace InterestingMath.M001

noncomputable section

/-- Weight of a single set in the layer of size m with mandatory points R. -/
def layer (w : Finset ℕ → ℝ) (R : Finset ℕ) (m : ℕ) (s : Finset ℕ) : ℝ :=
  if R ⊆ s ∧ s.card = m then w s else 0

/-- Total weight of a layer inside the ground set E. -/
def rank (E : Finset ℕ) (w : Finset ℕ → ℝ) (R : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ s ∈ E.powerset, layer w R m s

/-- The product of the two weights cannot decrease when a pair at distance
two in size is redistributed alternately. -/
def SortableWeight (w : Finset ℕ → ℝ) : Prop :=
  ∀ ⦃i s t u v⦄, Merge i s t u v → s.card = t.card + 2 → w s * w t ≤ w u * w v

variable {E R : Finset ℕ} {w : Finset ℕ → ℝ} {m i : ℕ}

private theorem sum_marked :
    (∑ i ∈ E \ R, rank E w (insert i R) m) = ((m - R.card : ℕ) : ℝ) * rank E w R m := by
  unfold rank
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro s hs
  have hse := mem_powerset.mp hs
  by_cases h : R ⊆ s ∧ s.card = m
  · have e : (E \ R) ∩ s = s \ R := by
      ext j
      simp only [mem_sdiff, mem_inter]
      exact ⟨fun h' ↦ ⟨h'.2, h'.1.2⟩, fun h' ↦ ⟨⟨hse h'.1, h'.2⟩, h'.1⟩⟩
    simp only [layer, insert_subset_iff, h.1, h.2, and_true, and_self, if_true]
    rw [sum_ite_mem, e, sum_const, nsmul_eq_mul, card_sdiff_of_subset h.1, h.2]
  · have hz (i : ℕ) : ¬(insert i R ⊆ s ∧ s.card = m) :=
      fun hj ↦ h ⟨(insert_subset_iff.mp hj.1).2, hj.2⟩
    simp [layer, h, hz]

private theorem layer_nonneg (hw : ∀ s, 0 ≤ w s) (R : Finset ℕ) (m : ℕ) (s : Finset ℕ) :
    0 ≤ layer w R m s := by
  unfold layer
  split
  · exact hw _
  · exact le_rfl

private theorem layer_diff (i : ℕ) (R : Finset ℕ) (m : ℕ) (s : Finset ℕ) :
    layer w R m s - layer w (insert i R) m s =
      if i ∉ s ∧ R ⊆ s ∧ s.card = m then w s else 0 := by
  by_cases h : i ∈ s <;> simp [layer, insert_subset_iff, h]

/-- Compare a marked upper layer and an unmarked lower layer with the two
parts of the middle layer. -/
theorem marked_comparison (hw : ∀ s, 0 ≤ w s) (hsort : SortableWeight w)
    (hm : 0 < m) (E R : Finset ℕ) (i : ℕ) :
    rank E w (insert i R) (m + 1) * (rank E w R (m - 1) - rank E w (insert i R) (m - 1)) ≤
      (rank E w R m - rank E w (insert i R) m) * rank E w (insert i R) m := by
  unfold rank
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  have hdiff (k : ℕ) (s : Finset ℕ) : 0 ≤ layer w R k s - layer w (insert i R) k s := by
    rw [layer_diff]
    split
    · exact hw _
    · exact le_rfl
  refine alternating_sum E i _ _ _ _ (layer_nonneg hw _ _) (hdiff _) (hdiff _)
    (layer_nonneg hw _ _) ?_
  intro s t u v h _ _ _ _
  by_cases hs : insert i R ⊆ s ∧ s.card = m + 1
  · by_cases ht : i ∉ t ∧ R ⊆ t ∧ t.card = m - 1
    · have hmark := h.mark (insert_subset_iff.mp hs.1).1 ht.1
      have core (j : ℕ) (hj : j ∈ R) : j ∈ u ∧ j ∈ v := by
        have hb := h.bit j
        have js := (insert_subset_iff.mp hs.1).2 hj
        have jt := ht.2.1 hj
        by_cases ju : j ∈ u <;> by_cases jv : j ∈ v <;> simp [js, jt, ju, jv] at hb ⊢
      have htot := h.total
      have hu : i ∉ u ∧ R ⊆ u ∧ u.card = m :=
        ⟨hmark.1, fun j hj ↦ (core j hj).1, by omega⟩
      have hv : insert i R ⊆ v ∧ v.card = m :=
        ⟨insert_subset hmark.2 (fun j hj ↦ (core j hj).2), by omega⟩
      rw [layer_diff, layer_diff, layer, layer, if_pos ht, if_pos hs, if_pos hu, if_pos hv]
      exact hsort h (by omega)
    · rw [layer_diff, if_neg ht, mul_zero]
      exact mul_nonneg (hdiff _ _) (layer_nonneg hw _ _ _)
  · rw [layer, if_neg hs, zero_mul]
    exact mul_nonneg (hdiff _ _) (layer_nonneg hw _ _ _)

/-- Retaining the Cauchy-Schwarz remainder gives a quantitative strengthening. -/
theorem rank_remainder {D : Finset ℕ} {A B C k d : ℝ} {x y z : ℕ → ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (hD : (D.card : ℝ) = k + d)
    (hy : ∑ i ∈ D, y i = k * B) (hz : ∑ i ∈ D, z i = (k + 1) * C)
    (hc : ∀ i ∈ D, z i * (A - x i) ≤ (B - y i) * y i)
    (hr : ∀ i ∈ D, k * (d + 1) * (x i * z i) ≤ (k - 1) * d * (y i) ^ 2) :
    (D.card * (∑ i ∈ D, (y i) ^ 2) - (k * B) ^ 2 ≤
      k * (k * d * B ^ 2 - (k + 1) * (d + 1) * (A * C))) ∧
    ((k + 1) * (d + 1) * (A * C) = k * d * B ^ 2 →
      ∀ i ∈ D, (k + d) * y i = k * B ∧
        k * (d + 1) * (x i * z i) = (k - 1) * d * (y i) ^ 2) := by
  have local_le : ∀ i ∈ D, k * (d + 1) * A * z i + (D.card : ℝ) * (y i) ^ 2 ≤
      k * (d + 1) * B * y i := by
    intro i hi
    rw [hD]
    have hx := mul_le_mul_of_nonneg_left (hc i hi) (show 0 ≤ k * (d + 1) by positivity)
    linarith only [hx, hr i hi]
  have h := sum_le_sum local_le
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hy, hz] at h
  have rem : D.card * (∑ i ∈ D, (y i) ^ 2) - (k * B) ^ 2 ≤
      k * (k * d * B ^ 2 - (k + 1) * (d + 1) * (A * C)) := by linarith only [h]
  refine ⟨rem, ?_⟩
  intro eq i hi
  rw [eq, sub_self, mul_zero] at rem
  have cs := sq_sum_le_card_mul_sum_sq (f := y) (s := D)
  rw [hy] at cs
  have tight := le_antisymm (sub_nonpos.mp rem) cs
  have hl := (sum_eq_sum_iff_of_le local_le).mp (by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hy, hz, tight]
    linarith only [congrArg (fun t : ℝ ↦ k * t) eq]) i hi
  constructor
  · have zero : ∑ j ∈ D, ((D.card : ℝ) * y j - k * B) ^ 2 = 0 := by
      have expand (j : ℕ) : ((D.card : ℝ) * y j - k * B) ^ 2 =
          (D.card : ℝ) * ((D.card : ℝ) * (y j) ^ 2) -
          (2 * D.card * k * B) * y j + (k * B) ^ 2 := by ring
      simp_rw [expand]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_const,
        nsmul_eq_mul, hy, tight]
      ring
    rw [← hD]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp zero i hi))
  · rw [hD] at hl
    have hx := mul_le_mul_of_nonneg_left (hc i hi) (show 0 ≤ k * (d + 1) by positivity)
    linarith only [hx, hl, hr i hi]

/-- In every contraction, equality forces constant weight on the middle layer. -/
theorem rank_core (hw : ∀ s, 0 ≤ w s) (hsort : SortableWeight w)
    (hm : 0 < m) (k d : ℕ) (hd : E.card = m + d)
    (hR : R ⊆ E) (hk : R.card + k = m) :
    (((k : ℝ) + 1) * ((d : ℝ) + 1) * (rank E w R (m - 1) * rank E w R (m + 1)) ≤
      (k : ℝ) * d * rank E w R m ^ 2) ∧
    (((k : ℝ) + 1) * ((d : ℝ) + 1) * (rank E w R (m - 1) * rank E w R (m + 1)) =
      (k : ℝ) * d * rank E w R m ^ 2 →
      ∀ s ⊆ E, R ⊆ s → s.card = m → ((k + d).choose k : ℝ) * w s = rank E w R m) := by
  induction k generalizing R with
  | zero =>
    have hz : rank E w R (m - 1) = 0 := by
      apply sum_eq_zero
      intro s _
      exact if_neg (fun h ↦ by have := card_le_card h.1; omega)
    constructor
    · simp [hz]
    intro _ s hs hrs hsm
    have he := eq_of_subset_of_card_le hrs (by omega)
    subst s
    have e (t : Finset ℕ) : layer w R m t = if R = t then w R else 0 := by
      unfold layer
      split
      next h =>
        have heq := eq_of_subset_of_card_le h.1 (by omega)
        rw [if_pos heq, heq]
      next h =>
        rw [if_neg]
        intro h'
        subst t
        exact h ⟨by simp, by omega⟩
    simp [rank, e, hR]
  | succ k ih =>
    let D := E \ R
    let middle (i : ℕ) := rank E w (insert i R) m
    have hn : (D.card : ℝ) = ((k + 1 : ℕ) : ℝ) + d := by
      have hc : D.card = k + 1 + d := by
        rw [show D = E \ R by rfl, card_sdiff_of_subset hR]
        omega
      exact_mod_cast hc
    have hy : (∑ i ∈ D, middle i) = ((k + 1 : ℕ) : ℝ) * rank E w R m := by
      rw [← show m - R.card = k + 1 by omega]
      exact sum_marked
    have hz : (∑ i ∈ D, rank E w (insert i R) (m + 1)) =
        (((k + 1 : ℕ) : ℝ) + 1) * rank E w R (m + 1) := by
      rw [sum_marked, show m + 1 - R.card = k + 1 + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hc := rank_remainder (x := fun i ↦ rank E w (insert i R) (m - 1))
      (A := rank E w R (m - 1)) (by positivity) (by positivity) hn hy hz
      (fun i _ ↦ marked_comparison hw hsort hm E R i) (by
        intro i hi
        obtain ⟨he, hne⟩ := mem_sdiff.mp hi
        have hr := ih (insert_subset he hR) (by rw [card_insert_of_notMem hne]; omega)
        simpa [middle, Nat.cast_add] using hr.1)
    have hcs := sq_sum_le_card_mul_sum_sq (s := D) (f := middle)
    rw [hy] at hcs
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((sub_nonneg.mpr hcs).trans hc.1) (by positivity)), ?_⟩
    intro eq s hs hrs hsm
    obtain ⟨i, his, hiR⟩ := exists_mem_notMem_of_card_lt_card
      (show R.card < s.card by omega)
    obtain ⟨hi, hsub⟩ := hc.2 eq i (mem_sdiff.mpr ⟨hs his, hiR⟩)
    have hrec := (ih (insert_subset (hs his) hR)
      (by rw [card_insert_of_notMem hiR]; omega)).2
      (by simpa [middle] using hsub) s hs (insert_subset his hrs) hsm
    have hbin : ((k + 1 : ℕ) : ℝ) * ((k + 1 + d).choose (k + 1) : ℝ) =
        (((k + 1 : ℕ) : ℝ) + d) * ((k + d).choose k : ℝ) := by
      exact_mod_cast (by rw [show k + 1 + d = k + d + 1 by omega, Nat.add_one_mul_choose_eq,
        mul_comm] : (k + 1) * (k + 1 + d).choose (k + 1) = (k + 1 + d) * (k + d).choose k)
    apply mul_left_cancel₀ (show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity)
    rw [← mul_assoc, hbin, mul_assoc, hrec]
    exact hi

/-- Ultra-log-concavity in cross-multiplied form, with d = n - k. -/
theorem rank_ulc (hw : ∀ s, 0 ≤ w s) (hsort : SortableWeight w)
    (E : Finset ℕ) (k d : ℕ) (hk : 0 < k) (he : E.card = k + d) :
    ((k : ℝ) + 1) * ((d : ℝ) + 1) * (rank E w ∅ (k - 1) * rank E w ∅ (k + 1)) ≤
      (k : ℝ) * d * rank E w ∅ k ^ 2 :=
  (rank_core hw hsort hk k d he (empty_subset E) (by simp)).1

end

end InterestingMath.M001
