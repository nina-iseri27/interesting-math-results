import InterestingMath.M002.Product
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases

/-!
# Incompatible maximizers in the short-leg regime

A coefficientwise maximum would maximize the value at *each* positive argument.
At 10 and at 1/2 this gives conflicting local conditions on the maximizers
of the constant coefficient.
-/

open Polynomial Multiset

namespace InterestingMath.M002.Short

noncomputable section

private def score (x : ℚ) (L : Profile) := (poly L).eval₂ (Nat.castRingHom ℚ) x

private def f (x : ℚ) (s b : ℕ) : ℚ :=
  (x + s) * (x + 1)^b + b * (x + 1)^(b - 1)

private theorem score_cons (x : ℚ) (v : ℕ × ℕ) (L : Profile) :
    score x (v ::ₘ L) = f x v.1 v.2 * score x L := by
  simp [score, poly_cons, F, f, eval₂_mul, eval₂_pow]

private theorem score_pos {x : ℚ} (hx : 0 < x) (L : Profile) : 0 < score x L := by
  induction L using Multiset.induction with
  | empty => simp [score]
  | cons v L ih =>
    rw [score_cons]
    unfold f
    positivity

private theorem score_le {x : ℚ} (hx : 0 ≤ x) {M L : Profile}
    (h : Below (poly M) (poly L)) : score x M ≤ score x L := by
  let n := (poly M).natDegree + (poly L).natDegree + 1
  have hm : (poly M).natDegree < n := by unfold n; omega
  have hl : (poly L).natDegree < n := by unfold n; omega
  unfold score
  rw [eval₂_eq_sum_range' _ hm, eval₂_eq_sum_range' _ hl]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx i)
  change ((poly M).coeff i : ℚ) ≤ ((poly L).coeff i : ℚ)
  exact Nat.cast_le.mpr (h i)

private def Wins (L : Profile) : Prop :=
  ∀ M : Profile, leaves M = leaves L → cost M = cost L → Good M → Below (poly M) (poly L)

private theorem good_step (v : ℕ × ℕ) (L : Profile) :
    Good (v ::ₘ L) ↔ 2 ≤ v.1 + v.2 ∧ Good L := by
  simp [Good]

set_option maxHeartbeats 800000 in
-- Check all small integer configurations of the two groups at x = 10.
/-- Joining two groups frees one stem vertex, which lengthens a short leg. -/
private theorem merge_score (s b t c : ℕ) (hs : s ≤ 1) (ht : 2 ≤ t)
    (hu : 2 ≤ s + b) (hv : s + b ≤ 4) (hw : t + c ≤ 4) :
    f 10 s b * f 10 t c < f 10 (s + t - 1) (b + c + 1) := by
  have : b ≤ 4 := by omega
  have : t ≤ 4 := by omega
  have : c ≤ 2 := by omega
  interval_cases s <;> interval_cases b <;> interval_cases t <;> interval_cases c <;>
    first | omega | norm_num [f]

private theorem no_merge {s b t c : ℕ} {L : Profile}
    (hs : s ≤ 1) (ht : 2 ≤ t) (hu : 2 ≤ s + b) (hv : s + b ≤ 4) (hw : t + c ≤ 4)
    (hg : Good L) (h : Wins ((s, b) ::ₘ (t, c) ::ₘ L)) : False := by
  have h' := h ((s + t - 1, b + c + 1) ::ₘ L) (by simp; omega) (by simp; omega)
    (by rw [good_step]; exact ⟨by dsimp; omega, hg⟩)
  have he := score_le (x := 10) (by norm_num) h'
  simp only [score_cons, ← mul_assoc] at he
  exact (not_lt_of_ge he) (mul_lt_mul_of_pos_right (merge_score s b t c hs ht hu hv hw)
    (score_pos (by norm_num) _))

private theorem has_two_short (L : Profile) (h : cost L < leaves L) :
    ∃ v ∈ L, 2 ≤ v.1 := by
  induction L using Multiset.induction with
  | empty => simp at h
  | cons v L ih =>
    by_cases hv : 2 ≤ v.1
    · exact ⟨v, mem_cons_self _ _, hv⟩
    obtain ⟨w, hw, ht⟩ := ih (by simp only [leaves_cons, cost_cons] at h; omega)
    exact ⟨w, mem_cons_of_mem hw, ht⟩

private def Limited (L : Profile) : Prop := ∀ v ∈ L, v.1 + v.2 ≤ 4

private theorem short_ge_two {L : Profile} (h : Wins L) (hg : Good L)
    (hl : Limited L) (hlt : cost L < leaves L) : ∀ v ∈ L, 2 ≤ v.1 := by
  rintro ⟨s, b⟩ hv
  by_contra! hs
  obtain ⟨⟨t, c⟩, hw, ht⟩ := has_two_short L hlt
  have hu := hg _ hv
  have hm := hl _ hv
  have hn := hl _ hw
  obtain ⟨R, rfl⟩ := exists_cons_of_mem hv
  have hw' : (t, c) ∈ R := (mem_cons.mp hw).resolve_left (by
    dsimp at hs ht
    simp only [Prod.mk.injEq]
    omega)
  obtain ⟨K, rfl⟩ := exists_cons_of_mem hw'
  exact no_merge (Nat.le_of_lt_succ hs) ht hu hm hn ((good_step _ _).mp
    ((good_step _ _).mp hg).2).2 h

private theorem no_four {s b : ℕ} {L : Profile} (hs : 2 ≤ s) (he : s + b = 4)
    (hg : Good L) (h : Wins ((2, 1) ::ₘ (s, b) ::ₘ L)) : False := by
  have h' := h ((3, 0) ::ₘ (s - 1, b + 1) ::ₘ L) (by simp; omega) (by simp; omega)
    (by simp only [good_step]; exact ⟨by decide, by omega, hg⟩)
  have e := score_le (x := 1 / 2) (by norm_num) h'
  simp only [score_cons, ← mul_assoc] at e
  refine (not_lt_of_ge e) (mul_lt_mul_of_pos_right ?_ (score_pos (by norm_num) _))
  have : b ≤ 2 := by omega
  rw [show s = 4 - b by omega]
  interval_cases b <;> norm_num [f]

private theorem no_triple {L : Profile} (hg : Good L)
    (h : Wins ((2, 1) ::ₘ (2, 1) ::ₘ (2, 1) ::ₘ L)) : False := by
  have h' := h ((3, 0) ::ₘ (2, 4) ::ₘ L) (by simp; omega) (by simp; omega)
    (by simp only [good_step]; exact ⟨by decide, by decide, hg⟩)
  have e := score_le (x := 10) (by norm_num) h'
  simp only [score_cons, ← mul_assoc] at e
  exact (not_lt_of_ge e) (mul_lt_mul_of_pos_right (by norm_num [f]) (score_pos (by norm_num) _))

private theorem no_pair {L : Profile} (hg : Good L)
    (h : Wins ((2, 1) ::ₘ (2, 1) ::ₘ (2, 0) ::ₘ L)) : False := by
  have h' := h ((3, 0) ::ₘ (2, 3) ::ₘ L) (by simp; omega) (by simp; omega)
    (by simp only [good_step]; exact ⟨by decide, by decide, hg⟩)
  have e := score_le (x := 10) (by norm_num) h'
  simp only [score_cons, ← mul_assoc] at e
  exact (not_lt_of_ge e) (mul_lt_mul_of_pos_right (by norm_num [f]) (score_pos (by norm_num) _))


private def Restricted (m : ℕ) (L : Profile) : Prop :=
  ∀ v ∈ L, 2 ≤ v.1 ∧ v.1 + v.2 ≤ m

private theorem restricted_step (m : ℕ) (v : ℕ × ℕ) (L : Profile) :
    Restricted m (v ::ₘ L) ↔ (2 ≤ v.1 ∧ v.1 + v.2 ≤ m) ∧ Restricted m L := by
  simp only [Restricted, mem_cons, forall_eq_or_imp]

private theorem good_of_restricted {m : ℕ} {L : Profile} (h : Restricted m L) : Good L :=
  fun v hv ↦ (h v hv).1.trans (Nat.le_add_right _ _)

private theorem excess_bound {m : ℕ} (hm : m = 3 ∨ m = 4)
    {L : Profile} (h : Restricted m L) (hn : (2, 1) ∉ L) :
    3 * cost L ≤ leaves L + (if m = 4 then 3 else 1) * penalty L := by
  induction L using Multiset.induction with
  | empty => simp
  | cons v L ih =>
    obtain ⟨⟨ha, hb⟩, ht⟩ := (restricted_step _ _ _).mp h
    rw [mem_cons, not_or] at hn
    have hi := ih ht hn.2
    obtain ⟨s, b⟩ := v
    have hh := hn.1
    simp only [Prod.mk.injEq] at hh
    have hp : penalty ((s, b) ::ₘ L) =
        (if s + b = 3 then 0 else if s + b = 2 then 1 else 2) + penalty L := by
      simp [penalty]
    simp only [cost_cons, leaves_cons, hp]
    dsimp at ha hb
    rcases hm with rfl | rfl <;> simp only [↓reduceIte, Nat.reduceEqDiff] at hi ⊢ <;>
      split_ifs <;> omega

private theorem weight_of_threes {L : Profile} (h : Restricted 3 L)
    (hn : (2, 1) ∉ L) (ha : (2, 0) ∉ L) : 3 * cost L = leaves L := by
  induction L using Multiset.induction with
  | empty => simp
  | cons v L ih =>
    obtain ⟨⟨hb, hc⟩, ht⟩ := (restricted_step _ _ _).mp h
    rw [mem_cons, not_or] at hn ha
    have hi := ih ht hn.2 ha.2
    obtain ⟨s, b⟩ := v
    have h1 := hn.1
    have h0 := ha.1
    simp only [Prod.mk.injEq] at h1 h0
    dsimp at hb hc
    simp only [leaves_cons, cost_cons]
    omega

/-- No formal short profile can dominate even the realizable profiles with
at least two legs in each group, strictly beyond the threshold. -/
theorem impossible {p d : ℕ} {L : Profile} (hp : 6 ≤ p) (hd : 3 * d > p + 6)
    (hdp : d < p) (hl : leaves L = p) (hc : cost L = d)
    (h : ∀ M : Profile, leaves M = p → cost M = d → Good M → Below (poly M) (poly L)) :
    False := by
  subst p d
  obtain ⟨hg, hl, hp'⟩ := product_bound hp hd hdp rfl rfl h
  have hr : Restricted 4 L :=
    fun v hv ↦ ⟨short_ge_two h hg hl hdp v hv, hl v hv⟩
  have hm : (2, 1) ∈ L := by
    by_contra hn
    have he := excess_bound (.inr rfl) hr hn
    norm_num at he
    omega
  obtain ⟨R, rfl⟩ := exists_cons_of_mem hm
  have ht := ((restricted_step _ _ _).mp hr).2
  have hu : Restricted 3 R := by
    rintro ⟨s, b⟩ hv
    obtain ⟨hs, hm⟩ := ht _ hv
    refine ⟨hs, ?_⟩
    by_contra! hn
    have he : s + b = 4 := by dsimp at hm hn; omega
    obtain ⟨K, rfl⟩ := exists_cons_of_mem hv
    exact no_four hs he (good_of_restricted ((restricted_step _ _ _).mp ht).2) h
  have ht' : penalty R ≤ 2 := by simpa [penalty] using hp'
  simp only [cost_cons, leaves_cons] at hd
  have hm' : (2, 1) ∈ R := by
    by_contra hn
    have he := excess_bound (.inl rfl) hu hn
    norm_num at he
    omega
  obtain ⟨K, rfl⟩ := exists_cons_of_mem hm'
  have hk := ((restricted_step _ _ _).mp hu).2
  by_cases hx : (2, 1) ∈ K
  · obtain ⟨S, rfl⟩ := exists_cons_of_mem hx
    exact no_triple (good_of_restricted ((restricted_step _ _ _).mp hk).2) h
  by_cases hy : (2, 0) ∈ K
  · obtain ⟨S, rfl⟩ := exists_cons_of_mem hy
    exact no_pair (good_of_restricted ((restricted_step _ _ _).mp hk).2) h
  have he := weight_of_threes hk hx hy
  simp only [cost_cons, leaves_cons] at hd
  omega

end
end InterestingMath.M002.Short
