import InterestingMath.M001.Arcs

/-!
# No internal zeros

Round a convex combination of the two prefix paths down. Their total is chosen
to be an integer, so taking the complement of an interval also respects the bounds.
-/

open Finset

namespace InterestingMath.M001

private def mix (p q a b : ℕ) : ℕ := (p * a + q * b) / (p + q)

variable {p q a b c d n : ℕ} {s t : Finset ℕ}

private theorem mix_mono (p q : ℕ) (ha : a ≤ c) (hb : b ≤ d) :
    mix p q a b ≤ mix p q c d :=
  Nat.div_le_div_right (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb))

private theorem mix_add (hp : 0 < p + q) (a b k : ℕ) :
    mix p q (a + k) (b + k) = mix p q a b + k := by
  unfold mix
  rw [show p * (a + k) + q * (b + k) = p * a + q * b + (p + q) * k by ring,
    Nat.add_mul_div_left _ _ hp]

private theorem mix_shift (hp : 0 < p + q) {r l k : ℕ}
    (hk : p * r + q * l = (p + q) * k) (a b : ℕ) :
    mix p q (a + r) (b + l) = mix p q a b + k := by
  unfold mix
  rw [show p * (a + r) + q * (b + l) = p * a + q * b + (p * r + q * l) by ring,
    hk, Nat.add_mul_div_left _ _ hp]

private theorem mix_diff (hp : 0 < p + q) (ha : a ≤ c) (hb : b ≤ d) :
    min (c - a) (d - b) ≤ mix p q c d - mix p q a b ∧
      mix p q c d - mix p q a b ≤ max (c - a) (d - b) := by
  have hl := mix_mono p q (a := a + min (c - a) (d - b)) (b := b + min (c - a) (d - b))
    (c := c) (d := d) (by omega) (by omega)
  have hu := mix_mono p q (c := a + max (c - a) (d - b)) (d := b + max (c - a) (d - b))
    (a := c) (b := d) (by omega) (by omega)
  rw [mix_add hp] at hl hu
  omega

private theorem rounded_path (hp : 0 < p + q) (hs : s ⊆ range n) (ht : t ⊆ range n) :
    ∃ u ⊆ range n, ∀ a, pref u a = mix p q (pref s a) (pref t a) := by
  let f := fun a ↦ mix p q (pref s a) (pref t a)
  let u := (range n).filter (fun a ↦ f a < f (a + 1))
  refine ⟨u, filter_subset _ _, ?_⟩
  intro a
  induction a with
  | zero => simp [mix]
  | succ a ih =>
    have hm : f a ≤ f (a + 1) :=
      mix_mono _ _ (pref_mono _ (by omega)) (pref_mono _ (by omega))
    have hu : f (a + 1) ≤ f a + 1 := by
      unfold f
      rw [← mix_add hp]
      apply mix_mono <;> rw [pref_succ] <;> split <;> omega
    have he : a ∈ u ↔ f a < f (a + 1) := by
      simp only [u, mem_filter, mem_range, and_iff_right_iff_imp]
      intro h
      by_contra hna
      have sn : a ∉ s := fun ha ↦ hna (mem_range.mp (hs ha))
      have tn : a ∉ t := fun ha ↦ hna (mem_range.mp (ht ha))
      simp [f, pref_succ, sn, tn] at h
    rw [pref_succ, ih, if_congr he rfl rfl]
    change f a + (if f a < f (a + 1) then 1 else 0) = f (a + 1)
    split <;> omega

/-- A single interpolant works for every arc, even for arcs crossing the cut. -/
theorem interpolate (hs : s ⊆ range n) (ht : t ⊆ range n)
    (k : ℕ) (h₁ : s.card ≤ k) (h₂ : k ≤ t.card) :
    ∃ u ⊆ range n, u.card = k ∧ ∀ J : Arc,
      min (J.count s) (J.count t) ≤ J.count u ∧ J.count u ≤ max (J.count s) (J.count t) := by
  by_cases he : k = s.card
  · exact ⟨s, hs, he.symm, fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩⟩
  let p := t.card - k
  let q := k - s.card
  have hp : 0 < p + q := by unfold p q; omega
  have hk : p * s.card + q * t.card = (p + q) * k := by
    have e₁ : t.card = k + p := by unfold p; omega
    have e₂ : s.card + q = k := by unfold q; omega
    calc
      _ = p * (s.card + q) + q * k := by rw [e₁]; ring
      _ = _ := by rw [e₂]; ring
  obtain ⟨u, hu, h⟩ := rounded_path hp hs ht
  have full {v : Finset ℕ} (hv : v ⊆ range n) : pref v n = v.card :=
    pref_full (fun _ hj ↦ mem_range.mp (hv hj))
  have size := h n
  rw [full hu, full hs, full ht, mix, hk, Nat.mul_div_cancel_left _ hp] at size
  refine ⟨u, hu, size, ?_⟩
  intro J
  have hc (v : Finset ℕ) : pref v J.hi ≤ pref v J.lo + v.card :=
    le_trans (pref_le_card _ _) (Nat.le_add_left _ _)
  have out (v : Finset ℕ) :
      v.card - (pref v J.hi - pref v J.lo) = pref v J.lo + v.card - pref v J.hi := by
    have := pref_mono v J.ordered
    omega
  unfold Arc.count
  split
  · rw [out s, out t, out u, size, h, h, ← mix_shift hp hk]
    exact mix_diff hp (hc s) (hc t)
  · rw [h, h]
    exact mix_diff hp (pref_mono s J.ordered) (pref_mono t J.ordered)

variable {ι : Type*} {I : Finset ι} {J : ι → Arc} {F : ι → ℕ → ℝ}

private theorem arc_positive (hf : ∀ j ∈ I, LogFactor (F j)) (r : ℕ) :
    0 < rank (range n) (arcWeight I J F) ∅ r ↔
      ∃ s ⊆ range n, s.card = r ∧ ∀ j ∈ I, 0 < F j ((J j).count s) := by
  have hn (s : Finset ℕ) : 0 ≤ layer (arcWeight I J F) ∅ r s := by
    unfold layer
    split
    · exact prod_nonneg fun j hj ↦ (hf j hj).nonneg _
    · exact le_rfl
  unfold rank
  rw [sum_pos_iff_of_nonneg (fun s _ ↦ hn s)]
  simp only [mem_powerset, layer, empty_subset, true_and, arcWeight]
  constructor
  · rintro ⟨s, hs, hpos⟩
    split at hpos
    next h =>
      refine ⟨s, hs, h, fun j hj ↦ ?_⟩
      exact lt_of_le_of_ne ((hf j hj).nonneg _)
        (fun e ↦ hpos.ne (prod_eq_zero hj e.symm).symm)
    next => exact False.elim ((lt_irrefl _) hpos)
  · rintro ⟨s, hs, hsize, hpos⟩
    exact ⟨s, hs, by rw [if_pos hsize]; exact prod_pos hpos⟩

/-- Weighted circular interval counts have no internal zeros. -/
theorem arc_support (I : Finset ι) (J : ι → Arc) (F : ι → ℕ → ℝ)
    (hf : ∀ j ∈ I, LogFactor (F j)) (n r k l : ℕ) (hr : r ≤ k) (hl : k ≤ l) :
    let a := rank (range n) (arcWeight I J F) ∅
    0 < a r → 0 < a l → 0 < a k := by
  intro a h₁ h₂
  obtain ⟨s, hs, es, ps⟩ := (arc_positive (J := J) hf r).mp h₁
  obtain ⟨t, ht, et, pt⟩ := (arc_positive (J := J) hf l).mp h₂
  obtain ⟨u, hu, eu, pu⟩ := interpolate hs ht k (by omega) (by omega)
  apply (arc_positive hf k).mpr
  refine ⟨u, hu, eu, fun j hj ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := pu (J j)
  rcases le_total ((J j).count s) ((J j).count t) with h | h
  · rw [min_eq_left h] at hlo
    rw [max_eq_right h] at hhi
    exact (hf j hj).support _ _ _ hlo hhi (ps j hj) (pt j hj)
  · rw [min_eq_right h] at hlo
    rw [max_eq_left h] at hhi
    exact (hf j hj).support _ _ _ hlo hhi (pt j hj) (ps j hj)

/-- Feasible subset sizes form an interval, possibly empty. -/
theorem quota_support (I : Finset ι) (J : ι → Arc) (L U : ι → ℕ)
    (n r k l : ℕ) (hr : r ≤ k) (hl : k ≤ l) :
    let a := quotaCount I J L U n
    0 < a r → 0 < a l → 0 < a k := by
  have h := arc_support I J (fun j ↦ quota (L j) (U j)) (fun _ _ ↦ quota_factor _ _)
    n r k l hr hl
  dsimp only at h ⊢
  simp only [← quotaCount_eq] at h
  exact_mod_cast h

end InterestingMath.M001
