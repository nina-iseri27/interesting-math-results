import InterestingMath.M001.Arcs

/-!
# Normalization and equality cases

The mean weight includes zero-weight sets. Equality at a positive mean
requires three constant layers whose successive values form a geometric progression.
-/

open Finset

namespace InterestingMath.M001

noncomputable section

/-- The average over all m-subsets, including those of weight zero. -/
def meanWeight (E : Finset ℕ) (w : Finset ℕ → ℝ) (m : ℕ) : ℝ :=
  rank E w ∅ m / E.card.choose m

variable {w : Finset ℕ → ℝ} {E s t : Finset ℕ} {k d m : ℕ}

private theorem rank_as_sum (E : Finset ℕ) (w : Finset ℕ → ℝ) (m : ℕ) :
    rank E w ∅ m = ∑ s ∈ E.powersetCard m, w s := by
  simp [rank, powersetCard_eq_filter, sum_filter, layer]

private theorem choose_pos_real {n : ℕ} (h : m ≤ n) : 0 < (n.choose m : ℝ) :=
  by exact_mod_cast Nat.choose_pos h

private theorem mean_mul (hm : m ≤ E.card) :
    meanWeight E w m * (E.card.choose m : ℝ) = rank E w ∅ m :=
  div_mul_cancel₀ _ (choose_pos_real hm).ne'

private theorem scales (hk : 0 < k) (hd : 0 < d) (he : E.card = k + d)
    (w : Finset ℕ → ℝ) :
    let a := rank E w ∅
    let b := meanWeight E w
    let c := (k : ℝ) * d * (E.card.choose k : ℝ) ^ 2
    0 < c ∧
    c * (b (k - 1) * b (k + 1)) =
      ((k : ℝ) + 1) * ((d : ℝ) + 1) * (a (k - 1) * a (k + 1)) ∧
    c * b k ^ 2 = (k : ℝ) * d * a k ^ 2 := by
  dsimp only
  have left : (E.card.choose k : ℝ) * k =
      (E.card.choose (k - 1) : ℝ) * ((d : ℝ) + 1) := by
    have h := Nat.choose_succ_right_eq E.card (k - 1)
    rw [show k - 1 + 1 = k by omega, show E.card - (k - 1) = d + 1 by omega] at h
    exact_mod_cast h
  have right : (E.card.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (E.card.choose k : ℝ) * d := by
    have h := Nat.choose_succ_right_eq E.card k
    rw [show E.card - k = d by omega] at h
    exact_mod_cast h
  have e : (k : ℝ) * d * (E.card.choose k : ℝ) ^ 2 =
      ((k : ℝ) + 1) * ((d : ℝ) + 1) *
        ((E.card.choose (k - 1) : ℝ) * E.card.choose (k + 1)) := by
    calc
      _ = ((E.card.choose k : ℝ) * k) * ((E.card.choose k : ℝ) * d) := by ring
      _ = _ := by rw [left, ← right]; ring
  refine ⟨by have := choose_pos_real (show k ≤ E.card by omega); positivity, ?_, ?_⟩
  · rw [e, ← mean_mul (show k - 1 ≤ E.card by omega), ← mean_mul (show k + 1 ≤ E.card by omega)]
    ring
  · rw [← mean_mul (show k ≤ E.card by omega)]
    ring

/-- Division by the binomial coefficient gives the usual log-concavity inequality. -/
theorem mean_log_concave (hw : ∀ s, 0 ≤ w s) (hsort : SortableWeight w)
    (hk : 0 < k) (hkn : k < E.card) :
    meanWeight E w (k - 1) * meanWeight E w (k + 1) ≤ meanWeight E w k ^ 2 := by
  have he : E.card = k + (E.card - k) := by omega
  obtain ⟨hp, hl, hr⟩ := scales hk (by omega) he w
  apply le_of_mul_le_mul_left _ hp
  rw [hl, hr]
  exact rank_ulc hw hsort E k _ hk he

private theorem exists_merge (hs : s ⊆ E) (ht : t ⊆ E) :
    ∃ u ⊆ E, ∃ v ⊆ E, Merge 0 s t u v := by
  by_contra h
  have bad := alternating_sum E 0
    (fun a ↦ if s = a then 1 else 0) (fun b ↦ if t = b then 1 else 0)
    (fun _ ↦ 0) (fun _ ↦ 0) (by intro a; split <;> simp) (by intro b; split <;> simp)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (by
      intro a b u v hm _ _ hu hv
      by_cases h₁ : s = a
      · by_cases h₂ : t = b
        · subst a b
          exact (h ⟨u, hu, v, hv, hm⟩).elim
        · simp [h₂]
      · simp [h₁])
  have impossible : (1 : ℝ) ≤ 0 := by simpa [hs, ht] using bad
  exact (not_le.mpr zero_lt_one) impossible

private theorem mean_of_constant (hm : m ≤ E.card) {c : ℝ}
    (h : ∀ s ∈ E.powersetCard m, w s = c) : meanWeight E w m = c := by
  apply mul_right_cancel₀ (choose_pos_real hm).ne'
  rw [mean_mul hm, rank_as_sum, sum_congr rfl h, sum_const, nsmul_eq_mul, card_powersetCard,
    mul_comm]

private theorem mean_nonneg (hw : ∀ s, 0 ≤ w s) (E : Finset ℕ) (m : ℕ) :
    0 ≤ meanWeight E w m := by
  rw [meanWeight, rank_as_sum]
  exact div_nonneg (sum_nonneg fun _ _ ↦ hw _) (Nat.cast_nonneg _)

/-- If all cross products are bounded by their average and the opposite
mean is positive, the first layer must be constant. -/
private theorem constant_of_products {r l : ℕ} (hr : r ≤ E.card) (hl : l ≤ E.card)
    (hp : 0 < meanWeight E w l)
    (h : ∀ s ∈ E.powersetCard r, ∀ t ∈ E.powersetCard l,
      w s * w t ≤ meanWeight E w r * meanWeight E w l) :
    ∀ s ∈ E.powersetCard r, w s = meanWeight E w r := by
  have upper (s : Finset ℕ) (hs : s ∈ E.powersetCard r) : w s ≤ meanWeight E w r := by
    have hsum := sum_le_sum (h s hs)
    rw [← mul_sum, ← rank_as_sum, ← mean_mul hl, sum_const, nsmul_eq_mul,
      card_powersetCard] at hsum
    apply le_of_mul_le_mul_right _ (mul_pos hp (choose_pos_real hl))
    linarith only [hsum]
  apply (sum_eq_sum_iff_of_le upper).mp
  rw [sum_const, nsmul_eq_mul, card_powersetCard, ← rank_as_sum, mul_comm, mean_mul hr]

/-- Equality with positive middle weight is equivalent to three constant
layers with positive weights in geometric progression. -/
theorem mean_equality_iff (hw : ∀ s, 0 ≤ w s) (hsort : SortableWeight w)
    (hk : 0 < k) (hkn : k < E.card) (hpos : 0 < meanWeight E w k) :
    meanWeight E w (k - 1) * meanWeight E w (k + 1) = meanWeight E w k ^ 2 ↔
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a * c = b ^ 2 ∧
      (∀ s ∈ E.powersetCard (k - 1), w s = a) ∧ (∀ s ∈ E.powersetCard k, w s = b) ∧
      (∀ s ∈ E.powersetCard (k + 1), w s = c) := by
  constructor
  · intro heq
    have he : E.card = k + (E.card - k) := by omega
    have hu : ∀ s ∈ E.powersetCard k, w s = meanWeight E w k := by
      obtain ⟨_, hl, hr⟩ := scales hk (by omega) he w
      have hcore := (rank_core hw hsort hk k _ he (empty_subset E) (by simp)).2
        (by rw [← hl, ← hr, heq])
      intro s hs
      obtain ⟨hsE, hsk⟩ := mem_powersetCard.mp hs
      have hs' := hcore s hsE (empty_subset _) hsk
      rw [← he] at hs'
      apply mul_right_cancel₀ (choose_pos_real hkn.le).ne'
      rw [mean_mul hkn.le, mul_comm, hs']
    have hp : 0 < meanWeight E w (k - 1) * meanWeight E w (k + 1) :=
      heq.symm ▸ sq_pos_of_pos hpos
    have hp₁ := pos_of_mul_pos_left hp (mean_nonneg hw _ _)
    have hp₂ := pos_of_mul_pos_right hp (mean_nonneg hw _ _)
    have pair : ∀ s ∈ E.powersetCard (k - 1), ∀ t ∈ E.powersetCard (k + 1),
        w s * w t ≤ meanWeight E w (k - 1) * meanWeight E w (k + 1) := by
      intro s hs t ht
      obtain ⟨hsE, hsk⟩ := mem_powersetCard.mp hs
      obtain ⟨htE, htk⟩ := mem_powersetCard.mp ht
      obtain ⟨u, huE, v, hvE, hm⟩ := exists_merge htE hsE
      have := hm.total
      rw [heq, sq, mul_comm (w s)]
      apply (hsort hm (by omega)).trans
      rw [hu u (mem_powersetCard.mpr ⟨huE, by omega⟩),
        hu v (mem_powersetCard.mpr ⟨hvE, by omega⟩)]
    refine ⟨_, _, _, hp₁, hpos, hp₂, heq, constant_of_products (by omega) (by omega) hp₂ pair,
      hu, constant_of_products (by omega) (by omega) hp₁ ?_⟩
    intro t ht s hs
    rw [mul_comm, mul_comm (meanWeight _ _ (k + 1))]
    exact pair s hs t ht
  · rintro ⟨a, b, c, _, _, _, h, ha, hb, hc⟩
    rw [mean_of_constant (by omega) ha, mean_of_constant (by omega) hb,
      mean_of_constant (by omega) hc, h]

/-- Equality for products of log-concave arc factors. -/
theorem arc_equality_iff {ι : Type*} (I : Finset ι) (J : ι → Arc) (F : ι → ℕ → ℝ)
    (hf : ∀ j ∈ I, LogFactor (F j)) (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    let g := arcWeight I J F
    let p := meanWeight (range n) g
    0 < p k → (p (k - 1) * p (k + 1) = p k ^ 2 ↔
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a * c = b ^ 2 ∧
        (∀ s ∈ (range n).powersetCard (k - 1), g s = a) ∧
        (∀ s ∈ (range n).powersetCard k, g s = b) ∧
        (∀ s ∈ (range n).powersetCard (k + 1), g s = c)) :=
  mean_equality_iff (E := range n) (fun _ ↦ prod_nonneg fun j hj ↦ (hf j hj).nonneg _)
    (arcWeight_sortable I J F hf) hk (by simpa using hkn)

end

end InterestingMath.M001
