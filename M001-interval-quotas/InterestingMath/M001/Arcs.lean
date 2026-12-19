import InterestingMath.M001.Rank

/-!
# Ultra-log-concavity for circular interval factors

We number points from 0. An arc is a half-open interval or its complement.
A finite factor sequence may always be extended by zero to the naturals.
-/

open Finset

namespace InterestingMath.M001

/-- A circular interval, specified by two cuts and a choice of side. -/
structure Arc where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi
  outside : Bool

/-- Selected points on the arc. Use the outside flag for a wrap-around constraint. -/
def Arc.count (J : Arc) (s : Finset ℕ) : ℕ :=
  if J.outside then s.card - (pref s J.hi - pref s J.lo) else pref s J.hi - pref s J.lo

theorem pref_le_card (s : Finset ℕ) (a : ℕ) : pref s a ≤ s.card :=
  card_le_card (filter_subset _ _)

theorem pref_mono (s : Finset ℕ) {a b : ℕ} (hab : a ≤ b) : pref s a ≤ pref s b :=
  card_le_card (fun _ hx ↦ mem_filter.mpr
    ⟨(mem_filter.mp hx).1, lt_of_lt_of_le (mem_filter.mp hx).2 hab⟩)

theorem Merge.arc {i : ℕ} {s t u v : Finset ℕ} (h : Merge i s t u v)
    (hs : s.card = t.card + 2) (J : Arc) :
    J.count s + J.count t = J.count u + J.count v ∧
    J.count u ≤ J.count v + 1 ∧ J.count v ≤ J.count u + 1 := by
  have h₁ := h.mass J.lo
  have h₂ := h.mass J.hi
  have h₃ := h.bal J.lo
  have h₄ := h.bal J.hi
  have h₅ := h.total
  have bound (r : Finset ℕ) := And.intro (pref_mono r J.ordered) (pref_le_card r J.hi)
  have bs := bound s
  have bt := bound t
  have bu := bound u
  have bv := bound v
  unfold Arc.count
  split <;> omega

/-- Ordinary nonnegative log-concavity, including the interval support condition. -/
structure LogFactor (f : ℕ → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ f a
  support : ∀ a b c, a ≤ b → b ≤ c → 0 < f a → 0 < f c → 0 < f b
  adjacent : ∀ a, f a * f (a + 2) ≤ f (a + 1) ^ 2

variable {f : ℕ → ℝ}

private theorem LogFactor.step (hf : LogFactor f) (a b : ℕ) (hab : a ≤ b) :
    f a * f (b + 1) ≤ f (a + 1) * f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ b hab ih =>
    by_cases ha : f a = 0
    · rw [ha, zero_mul]
      exact mul_nonneg (hf.nonneg _) (hf.nonneg _)
    by_cases hb : f (b + 2) = 0
    · rw [hb, mul_zero]
      exact mul_nonneg (hf.nonneg _) (hf.nonneg _)
    have hp := hf.support a (b + 1) (b + 2) (by omega) (by omega)
      (lt_of_le_of_ne (hf.nonneg _) (Ne.symm ha)) (lt_of_le_of_ne (hf.nonneg _) (Ne.symm hb))
    apply le_of_mul_le_mul_right _ hp
    have h₁ := mul_le_mul_of_nonneg_right ih (hf.nonneg (b + 2))
    have h₂ := mul_le_mul_of_nonneg_left (hf.adjacent b) (hf.nonneg (a + 1))
    linarith only [h₁, h₂]

private theorem LogFactor.balanceOrdered (hf : LogFactor f) {a b c d : ℕ}
    (hab : a ≤ b) (hm : a + b = c + d) (hc : c ≤ d + 1) (hd : d ≤ c + 1) :
    f a * f b ≤ f c * f d := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases he : b ≤ a + 1
    · have : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mul_comm]
    have hs := hf.step a (b - 1) (by omega)
    rw [show b - 1 + 1 = b by omega] at hs
    exact hs.trans (ih (b - 1) (by omega) (a := a + 1) (by omega) (by omega))

theorem LogFactor.balance (hf : LogFactor f) {a b c d : ℕ}
    (hm : a + b = c + d) (hc : c ≤ d + 1) (hd : d ≤ c + 1) :
    f a * f b ≤ f c * f d := by
  rcases le_total a b with h | h
  · exact hf.balanceOrdered h hm hc hd
  · rw [mul_comm]
    exact hf.balanceOrdered h (by omega) hc hd

variable {ι : Type*}

/-- A product of factors indexed by a finite family of arcs. -/
noncomputable def arcWeight (I : Finset ι) (J : ι → Arc) (F : ι → ℕ → ℝ)
    (s : Finset ℕ) : ℝ := ∏ j ∈ I, F j ((J j).count s)

theorem arcWeight_sortable (I : Finset ι) (J : ι → Arc) (F : ι → ℕ → ℝ)
    (hf : ∀ j ∈ I, LogFactor (F j)) : SortableWeight (arcWeight I J F) := by
  intro i s t u v h hs
  unfold arcWeight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod
  · exact fun j hj ↦ mul_nonneg ((hf j hj).nonneg _) ((hf j hj).nonneg _)
  intro j hj
  obtain ⟨hm, h₁, h₂⟩ := h.arc hs (J j)
  exact (hf j hj).balance hm h₁ h₂

/-- Weighted ultra-log-concavity. The ground set is the first k+d points. -/
theorem arc_ulc (I : Finset ι) (J : ι → Arc) (F : ι → ℕ → ℝ)
    (hf : ∀ j ∈ I, LogFactor (F j)) (k d : ℕ) (hk : 0 < k) :
    let a := rank (range (k + d)) (arcWeight I J F) ∅
    ((k : ℝ) + 1) * ((d : ℝ) + 1) * (a (k - 1) * a (k + 1)) ≤
      (k : ℝ) * d * a k ^ 2 :=
  rank_ulc (fun _ ↦ prod_nonneg fun j hj ↦ (hf j hj).nonneg _)
    (arcWeight_sortable I J F hf) _ k d hk (card_range _)

/-- Indicator of an integer interval. -/
def quota (l r a : ℕ) : ℝ := if l ≤ a ∧ a ≤ r then 1 else 0

theorem quota_factor (l r : ℕ) : LogFactor (quota l r) where
  nonneg := by intro a; unfold quota; split <;> simp
  support := by
    intro a b c hab hbc ha hc
    simp only [quota] at *
    split_ifs at ha hc ⊢ <;> simp_all only [lt_self_iff_false, zero_lt_one]
    omega
  adjacent := by
    intro a
    unfold quota
    split_ifs <;> first | omega | norm_num

/-- Number of subsets with simultaneous lower and upper quotas on the given arcs. -/
def quotaCount (I : Finset ι) (J : ι → Arc) (L U : ι → ℕ) (n k : ℕ) : ℕ :=
  ((range n).powerset.filter fun s ↦
    s.card = k ∧ ∀ j ∈ I, L j ≤ (J j).count s ∧ (J j).count s ≤ U j).card

theorem quotaCount_eq (I : Finset ι) (J : ι → Arc) (L U : ι → ℕ) (n k : ℕ) :
    (quotaCount I J L U n k : ℝ) =
      rank (range n) (arcWeight I J (fun j ↦ quota (L j) (U j))) ∅ k := by
  unfold quotaCount rank
  rw [← sum_boole]
  apply sum_congr rfl
  intro s _
  simp only [layer, empty_subset, true_and, arcWeight, quota, prod_boole]
  by_cases h : s.card = k <;> simp [h]

/-- The quota inequality as a statement about natural numbers, without division. -/
theorem quota_ulc (I : Finset ι) (J : ι → Arc) (L U : ι → ℕ) (k d : ℕ) (hk : 0 < k) :
    let a := quotaCount I J L U (k + d)
    (k + 1) * (d + 1) * (a (k - 1) * a (k + 1)) ≤ k * d * a k ^ 2 := by
  have h := arc_ulc I J (fun j ↦ quota (L j) (U j)) (fun _ _ ↦ quota_factor _ _) k d hk
  dsimp only at h ⊢
  simp only [← quotaCount_eq] at h
  exact_mod_cast h

end InterestingMath.M001
