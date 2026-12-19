import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Data.Nat.Find

/-!
# Records for the product of integer parts

Among all nonnegative partitions of p into at most g parts, every maximizer
uses all g slots if 3g ≤ p + 1. A shorter partition would either have a
part a ≥ 5 (split off 2) or two parts of size at least 4 (replace 4,4 by
3,3,2 when no part is larger). Both changes strictly improve a positive product.
-/

namespace InterestingMath.M003

private theorem product_le_pow (L : Multiset ℕ) : L.prod ≤ 2 ^ L.sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    rw [Multiset.prod_cons, Multiset.sum_cons, pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le ih

private theorem large_part {L : Multiset ℕ} {k : ℕ} (h : k * L.card < L.sum) :
    ∃ a R, L = a ::ₘ R ∧ k < a := by
  induction L using Multiset.induction_on with
  | empty => simp at h
  | cons a L ih =>
    by_cases ha : k < a
    · exact ⟨a, L, rfl, ha⟩
    rw [Multiset.card_cons, Multiset.sum_cons, Nat.mul_succ] at h
    obtain ⟨b, R, rfl, hb⟩ := ih (by omega)
    exact ⟨b, a ::ₘ R, Multiset.cons_swap .., hb⟩

private theorem full_length {p g : ℕ} (hp : 3 * g ≤ p + 1) {L : Multiset ℕ}
    (hs : L.sum = p) (hl : L.card ≤ g) (hpos : 0 < L.prod)
    (hmax : ∀ M : Multiset ℕ, M.sum = p → M.card ≤ g → M.prod ≤ L.prod) :
    L.card = g := by
  by_contra hn
  have hsmall : L.card < g := by omega
  by_cases hbig : ∃ a ∈ L, 5 ≤ a
  · obtain ⟨a, ha, h5⟩ := hbig
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.prod_cons] at hpos
    rw [Multiset.card_cons] at hsmall
    rw [Multiset.sum_cons] at hs
    have h := hmax (2 ::ₘ (a - 2) ::ₘ R)
      (by simp only [Multiset.sum_cons]; omega)
      (by simp only [Multiset.card_cons]; omega)
    simp only [Multiset.prod_cons, ← Nat.mul_assoc] at h
    exact (Nat.not_lt.mpr h)
      (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_mul_pos_left hpos))
  obtain ⟨a, R, rfl, ha⟩ := large_part (L := L) (k := 3) (by omega)
  have he : a = 4 := by
    have : ¬5 ≤ a := fun h ↦ hbig ⟨a, by simp, h⟩
    omega
  subst a
  rw [Multiset.sum_cons] at hs
  rw [Multiset.card_cons] at hsmall
  obtain ⟨b, S, rfl, hb⟩ := large_part (L := R) (k := 3) (by omega)
  have he : b = 4 := by
    have : ¬5 ≤ b := fun h ↦ hbig ⟨b, by simp, h⟩
    omega
  subst b
  rw [Multiset.sum_cons] at hs
  rw [Multiset.card_cons] at hsmall
  have h := hmax (3 ::ₘ 3 ::ₘ 2 ::ₘ S)
    (by simp only [Multiset.sum_cons]; omega)
    (by simp only [Multiset.card_cons]; omega)
  simp only [Multiset.prod_cons] at h hpos
  omega

/-- A partition of p into g parts, all at least two, which strictly beats
every partition with fewer parts. The competitors may contain zeros. -/
theorem parts {p g : ℕ} (hg : 0 < g) (hp : 3 * g ≤ p + 1) :
    ∃ L : List ℕ, L.length = g ∧ L.sum = p ∧ (∀ a ∈ L, 2 ≤ a) ∧
      ∀ M : List ℕ, M.sum = p → M.length < g → M.prod < L.prod := by
  classical
  let P := fun k : ℕ ↦ ∃ L : Multiset ℕ, L.sum = p ∧ L.card ≤ g ∧ L.prod = k
  have hp' : P p := ⟨{p}, by simp, by simp; omega, by simp⟩
  obtain ⟨L, hs, hl, he⟩ := Nat.findGreatest_spec (n := 2 ^ p) Nat.lt_two_pow_self.le hp'
  have hmax (M : Multiset ℕ) (hm : M.sum = p) (hm' : M.card ≤ g) : M.prod ≤ L.prod := by
    rw [he]
    exact Nat.le_findGreatest (hm ▸ product_le_pow M) ⟨M, hm, hm', rfl⟩
  have hpos : 0 < L.prod := by
    have h : p ≤ L.prod := by simpa using hmax {p} (by simp) (by simp; omega)
    omega
  have hc := full_length hp hs hl hpos hmax
  refine ⟨L.toList, L.length_toList.trans hc, L.sum_toList.trans hs, ?_, ?_⟩
  · intro a ha
    by_contra hn
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toList.mp ha)
    rw [Multiset.prod_cons] at hpos
    have ha' := Nat.pos_of_mul_pos_right hpos
    have hae : a = 1 := by omega
    subst a
    rw [Multiset.sum_cons] at hs
    obtain ⟨b, S, rfl, _⟩ := large_part (L := R) (k := 0) (by omega)
    rw [Multiset.sum_cons] at hs
    simp only [Multiset.card_cons] at hl
    have h := hmax ((b + 1) ::ₘ S)
      (by simp only [Multiset.sum_cons]; omega)
      (by simp only [Multiset.card_cons]; omega)
    simp only [Multiset.prod_cons, one_mul] at h hpos
    exact (Nat.not_lt.mpr h)
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) (Nat.pos_of_mul_pos_left hpos))
  · intro M hm hm'
    have hm₁ : (M : Multiset ℕ).sum = p := by simpa using hm
    have hm₂ : (M : Multiset ℕ).card < g := by simpa using hm'
    rw [Multiset.prod_toList, ← Multiset.prod_coe]
    by_contra! hn
    have h := full_length hp hm₁ hm₂.le (hpos.trans_le hn)
      (fun R h₁ h₂ ↦ (hmax R h₁ h₂).trans hn)
    omega

end InterestingMath.M003
