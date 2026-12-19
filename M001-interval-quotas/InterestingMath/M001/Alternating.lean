import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Alternating two subsets

Read the points starting at a marked cut, growing the scanned interval at either end.
A mixed input bit goes to one of the outputs according to the previous discrepancy.
A two-point four-functions inequality lets us sum even though this map loses information.
-/

open Finset

namespace InterestingMath.M001

/-- Number of selected points strictly before the cut. -/
def pref (s : Finset ℕ) (a : ℕ) : ℕ := (s.filter (· < a)).card

@[simp] theorem pref_zero (s : Finset ℕ) : pref s 0 = 0 := by simp [pref]

theorem pref_full {s : Finset ℕ} {a : ℕ} (h : ∀ j ∈ s, j < a) :
    pref s a = s.card := by rw [pref, filter_true_of_mem h]

theorem pref_none {s : Finset ℕ} {a : ℕ} (h : ∀ j ∈ s, a ≤ j) :
    pref s a = 0 := by
  simp [pref, filter_eq_empty_iff.mpr (fun j hj ↦ not_lt.mpr (h j hj))]

theorem pref_succ (s : Finset ℕ) (a : ℕ) :
    pref s (a + 1) = pref s a + if a ∈ s then 1 else 0 := by
  have e : s.filter (· < a + 1) =
      if a ∈ s then insert a (s.filter (· < a)) else s.filter (· < a) := by
    ext b
    split <;> simp only [mem_filter, mem_insert] <;> grind
  unfold pref
  rw [e]
  split <;> simp [card_insert_of_notMem]

private theorem pref_insert {s : Finset ℕ} {j : ℕ} (hj : j ∉ s) (a : ℕ) :
    pref (insert j s) a = pref s a + if j < a then 1 else 0 := by
  unfold pref
  rw [filter_insert]
  split <;> simp [hj, card_insert_of_notMem]

/-- Prefix multiplicities are conserved. Relative to cut i, the discrepancy is 0 or 1. -/
structure Merge (i : ℕ) (s t u v : Finset ℕ) : Prop where
  mass : ∀ a, pref s a + pref t a = pref u a + pref v a
  bal : ∀ a, pref u a + pref v i ≤ pref v a + pref u i ∧
    pref v a + pref u i ≤ pref u a + pref v i + 1

variable {i j : ℕ} {s t u v E : Finset ℕ}

theorem Merge.bit (h : Merge i s t u v) (a : ℕ) :
    (if a ∈ s then 1 else 0 : ℕ) + (if a ∈ t then 1 else 0) =
    (if a ∈ u then 1 else 0) + (if a ∈ v then 1 else 0) := by
  have h₀ := h.mass a
  have h₁ := h.mass (a + 1)
  simp only [pref_succ] at h₁
  omega

theorem Merge.mark (h : Merge i s t u v) (hs : i ∈ s) (ht : i ∉ t) :
    i ∉ u ∧ i ∈ v := by
  have hb := h.bit i
  have hc := h.bal (i + 1)
  simp only [pref_succ, if_pos hs, if_neg ht] at hb hc
  by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;>
    simp [hu, hv] at hb hc ⊢
  omega

theorem Merge.total (h : Merge i s t u v) :
    s.card + t.card = u.card + v.card ∧
    u.card ≤ v.card + 1 ∧ v.card ≤ u.card + 1 := by
  let a := (s ∪ t ∪ u ∪ v).sup id + 1
  have ha : ∀ j ∈ s ∪ t ∪ u ∪ v, j < a :=
    fun _ hj ↦ Nat.lt_succ_of_le (le_sup (f := id) hj)
  have hm := h.mass a
  have hb := h.bal a
  have hz := h.bal 0
  simp only [pref_zero] at hz
  rw [pref_full (s := s) (a := a) (fun j hj ↦ ha j (by simp [hj])),
      pref_full (s := t) (a := a) (fun j hj ↦ ha j (by simp [hj]))] at hm
  rw [pref_full (s := u) (a := a) (fun j hj ↦ ha j (by simp [hj])),
      pref_full (s := v) (a := a) (fun j hj ↦ ha j (by simp [hj]))] at hm hb
  omega

private theorem two_bits {a b c d e f g r : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (h₀ : a * c ≤ e * g) (h₁ : b * d ≤ f * r)
    (hm : a * d ≤ e * r ∧ b * c ≤ e * r ∨ a * d ≤ f * g ∧ b * c ≤ f * g) :
    (a + b) * (c + d) ≤ (e + f) * (g + r) := by
  have small {x y M N : ℝ} (hx : x ≤ M) (hy : y ≤ M) (hn : 0 ≤ N)
      (hm' : 0 ≤ M) (hp : x * y ≤ M * N) : x + y ≤ M + N := by
    rcases hm'.eq_or_lt with h | h
    · linarith
    apply le_of_mul_le_mul_left _ h
    nlinarith only [hp, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hp := mul_le_mul h₀ h₁ (mul_nonneg hb hd) (mul_nonneg he hg)
  rcases hm with h | h
  · have := small h.1 h.2 (mul_nonneg hf hg) (mul_nonneg he hr) (by linarith only [hp])
    linarith only [this, h₀, h₁]
  · have := small h.1 h.2 (mul_nonneg he hr) (mul_nonneg hf hg) (by linarith only [hp])
    linarith only [this, h₀, h₁]

/-- An outermost point can be assigned without changing earlier assignments. -/
private theorem extend_merge (h : Merge i s t u v)
    (hs : j ∉ s) (ht : j ∉ t) (hu : j ∉ u) (hv : j ∉ v)
    (he : ∀ a, ¬ (j < a ↔ j < i) → pref u a = pref u j ∧ pref v a = pref v j) :
    Merge i (insert j s) (insert j t) (insert j u) (insert j v) ∧
    ((Merge i s (insert j t) u (insert j v) ∧ Merge i (insert j s) t u (insert j v)) ∨
     (Merge i s (insert j t) (insert j u) v ∧ Merge i (insert j s) t (insert j u) v)) := by
  have hb : (∀ a, pref u a + pref (insert j v) i ≤ pref (insert j v) a + pref u i ∧
      pref (insert j v) a + pref u i ≤ pref u a + pref (insert j v) i + 1) ∨
      (∀ a, pref (insert j u) a + pref v i ≤ pref v a + pref (insert j u) i ∧
      pref v a + pref (insert j u) i ≤ pref (insert j u) a + pref v i + 1) := by
    have hj := h.bal j
    by_cases e : pref v j + pref u i = pref u j + pref v i + if j < i then 1 else 0
    · left
      intro a
      simp only [pref_insert hv]
      have := h.bal a
      by_cases h' : j < a ↔ j < i
      · simp only [h']
        omega
      · obtain ⟨_, _⟩ := he a h'
        split_ifs at e ⊢ <;> omega
    · right
      intro a
      simp only [pref_insert hu]
      have := h.bal a
      by_cases h' : j < a ↔ j < i
      · simp only [h']
        omega
      · obtain ⟨_, _⟩ := he a h'
        split_ifs at e ⊢ <;> omega
  constructor
  · constructor
    · intro a
      simp only [pref_insert hs, pref_insert ht, pref_insert hu, pref_insert hv]
      have := h.mass a
      omega
    · intro a
      simp only [pref_insert hu, pref_insert hv]
      have := h.bal a
      omega
  · rcases hb with hb | hb
    · left
      exact ⟨⟨fun a ↦ by rw [pref_insert ht, pref_insert hv]; have := h.mass a; omega, hb⟩,
        ⟨fun a ↦ by rw [pref_insert hs, pref_insert hv]; have := h.mass a; omega, hb⟩⟩
    · right
      exact ⟨⟨fun a ↦ by rw [pref_insert ht, pref_insert hu]; have := h.mass a; omega, hb⟩,
        ⟨fun a ↦ by rw [pref_insert hs, pref_insert hu]; have := h.mass a; omega, hb⟩⟩

private theorem outer_point (i : ℕ) (h : E.Nonempty) :
    ∃ j ∈ E, ∀ s ⊆ E.erase j, ∀ a, ¬ (j < a ↔ j < i) → pref s a = pref s j := by
  by_cases e : E.max' h < i
  · refine ⟨E.min' h, min'_mem E h, ?_⟩
    intro s hs a ha
    have hi := (le_max' E _ (min'_mem E h)).trans_lt e
    have low : ∀ b ∈ s, E.min' h ≤ b :=
      fun b hb ↦ min'_le E b (mem_erase.mp (hs hb)).2
    rw [pref_none low, pref_none (a := a) (fun b hb ↦ le_trans (by omega) (low b hb))]
  · refine ⟨E.max' h, max'_mem E h, ?_⟩
    intro s hs a ha
    have high : ∀ b ∈ s, b < E.max' h := by
      intro b hb
      obtain ⟨hne, hm⟩ := mem_erase.mp (hs hb)
      exact lt_of_le_of_ne (le_max' E b hm) hne
    rw [pref_full high, pref_full (a := a) (fun b hb ↦ lt_trans (high b hb) (by omega))]

/-- A four-functions inequality for a marked alternating allocation on finite sets. -/
theorem alternating_sum (E : Finset ℕ) (i : ℕ) (f g p q : Finset ℕ → ℝ)
    (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s) (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (h : ∀ s t u v, Merge i s t u v → s ⊆ E → t ⊆ E → u ⊆ E → v ⊆ E →
      f s * g t ≤ p u * q v) :
    (∑ s ∈ E.powerset, f s) * (∑ t ∈ E.powerset, g t) ≤
      (∑ u ∈ E.powerset, p u) * (∑ v ∈ E.powerset, q v) := by
  induction E using Finset.strongInductionOn generalizing f g p q with
  | _ E ih =>
    rcases eq_empty_or_nonempty E with rfl | hn
    · have hm : Merge i ∅ ∅ ∅ ∅ := ⟨by simp, by simp⟩
      simpa using h ∅ ∅ ∅ ∅ hm (by simp) (by simp) (by simp) (by simp)
    obtain ⟨j, hj, he⟩ := outer_point i hn
    have sum_eq (F : Finset ℕ → ℝ) : ∑ s ∈ E.powerset, F s =
        ∑ s ∈ (E.erase j).powerset, (F s + F (insert j s)) := by
      rw [sum_add_distrib, ← sum_powerset_insert (notMem_erase j E), insert_erase hj]
    simp only [sum_eq]
    apply ih _ (erase_ssubset hj) _ _ _ _
      (fun _ ↦ add_nonneg (hf _) (hf _)) (fun _ ↦ add_nonneg (hg _) (hg _))
      (fun _ ↦ add_nonneg (hp _) (hp _)) (fun _ ↦ add_nonneg (hq _) (hq _))
    intro s t u v hm hs ht hu hv
    have sub {r : Finset ℕ} (hr : r ⊆ E.erase j) : r ⊆ E := hr.trans (erase_subset _ _)
    have ins {r : Finset ℕ} (hr : r ⊆ E.erase j) : insert j r ⊆ E :=
      insert_subset hj (sub hr)
    have out {r : Finset ℕ} (hr : r ⊆ E.erase j) : j ∉ r :=
      fun hjr ↦ notMem_erase _ _ (hr hjr)
    obtain ⟨hall, hmixed⟩ := extend_merge hm (out hs) (out ht) (out hu) (out hv)
      (fun a ha ↦ ⟨he _ hu a ha, he _ hv a ha⟩)
    refine two_bits (hf _) (hg _) (hp _) (hp _) (hq _) (hq _)
      (h _ _ _ _ hm (sub hs) (sub ht) (sub hu) (sub hv))
      (h _ _ _ _ hall (ins hs) (ins ht) (ins hu) (ins hv)) ?_
    rcases hmixed with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨h _ _ _ _ h₁ (sub hs) (ins ht) (sub hu) (ins hv),
        h _ _ _ _ h₂ (ins hs) (sub ht) (sub hu) (ins hv)⟩
    · exact .inr ⟨h _ _ _ _ h₁ (sub hs) (ins ht) (ins hu) (sub hv),
        h _ _ _ _ h₂ (ins hs) (sub ht) (ins hu) (sub hv)⟩

end InterestingMath.M001
