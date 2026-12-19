import InterestingMath.M002.LongFront

/-!
# A bound on the number of stem vertices of a dominating tree

Prescribe the sizes of the leg groups. For n ≥ 2p one can balance the leg
lengths and distribute legs of length one among distinct groups. At the first
omission count that detects the shortest leg of any putative dominator,
the only loss from unrestricted compositions then comes from length caps.
-/

open Polynomial InterestingMath.M002 InterestingMath.M002.Long

namespace InterestingMath.M003

private theorem loose_append (L M : List ℕ) : loose (L ++ M) = loose L * loose M := by
  induction L with
  | nil => simp [loose]
  | cons k L ih => simp only [List.cons_append, loose, ih, mul_assoc]

private theorem mul_eq_at {P P' Q Q' : ℕ[X]} {d : ℕ}
    (h : ∀ i ≤ d, P.coeff i = P'.coeff i) (g : ∀ i ≤ d, Q.coeff i = Q'.coeff i) :
    (P * Q).coeff d = (P' * Q').coeff d := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [Finset.mem_antidiagonal] at hx
  rw [h x.1 (by omega), g x.2 (by omega)]

private theorem tight_at (L : List ℕ) (d : ℕ) (h : ∀ x ∈ L, d ≤ x) :
    (tight L).coeff d = (loose L).coeff d := by
  induction L generalizing d with
  | nil => rfl
  | cons k L ih =>
    rw [tight, loose]
    rw [List.forall_mem_cons] at h
    apply mul_eq_at
    · intro i hi
      simp [seg_coeff, hi.trans h.1, hi.trans (h.1.trans (Nat.le_succ k))]
    · exact fun i hi ↦ ih i (fun x hx ↦ hi.trans (h.2 x hx))

private theorem factor_at (L : List ℕ) (d : ℕ)
    (h : L.Pairwise (fun x y ↦ d < (x + 1) + (y + 1))) :
    (factor L).coeff d = (loose L).coeff d := by
  induction L generalizing d with
  | nil => rfl
  | cons k L ih =>
    rw [List.pairwise_cons] at h
    rw [factor, loose, seg.eq_2 k, add_mul, coeff_add, coeff_add]
    congr 1
    · apply mul_eq_at (fun _ _ ↦ rfl)
      exact fun i hi ↦ ih i (h.2.imp (fun hxy ↦ lt_of_le_of_lt hi hxy))
    · rw [coeff_X_pow_mul', coeff_X_pow_mul']
      split
      · exact tight_at _ _ (fun x hx ↦ by have := h.1 x hx; omega)
      · rfl

/-- Up to a budget that cannot omit two whole legs at any one vertex, the
restrictions at the vertices have no effect. -/
theorem poly_at (T : Tree) (d : ℕ)
    (h : ∀ L ∈ T, L.Pairwise (fun x y ↦ d < (x + 1) + (y + 1))) :
    (Long.poly T).coeff d = (loose T.flatten).coeff d := by
  induction T generalizing d with
  | nil => rfl
  | cons L T ih =>
    rw [List.forall_mem_cons] at h
    rw [Long.poly, List.flatten_cons, loose_append]
    apply mul_eq_at
    · exact fun i hi ↦ factor_at L i (h.1.imp (fun hxy ↦ lt_of_le_of_lt hi hxy))
    · exact fun i hi ↦ ih i (fun A ha ↦ (h.2 A ha).imp (fun hxy ↦ lt_of_le_of_lt hi hxy))

private theorem groups_le_legs (L : List ℕ) (h2 : ∀ a ∈ L, 2 ≤ a) :
    L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.forall_mem_cons] at h2
    have := ih h2.2
    rw [List.length_cons, List.sum_cons]
    omega

/-- Allocate s legs of excess length q and the rest of excess length q + 1.
When q is zero, put at most one of the short legs in each group. -/
private theorem allocate (L : List ℕ) (h2 : ∀ a ∈ L, 2 ≤ a)
    (q s : ℕ) (hs : s ≤ L.sum) (hz : q = 0 → s ≤ L.length) :
    ∃ T : Tree, T.map List.length = L ∧ (∀ x ∈ T.flatten, q ≤ x ∧ x ≤ q + 1) ∧
      T.flatten.count q = s ∧
      ∀ A ∈ T, A.Pairwise (fun x y ↦ q + 2 < (x + 1) + (y + 1)) := by
  induction L generalizing s with
  | nil =>
    simp only [List.sum_nil] at hs
    exact ⟨[], by simp [show s = 0 by omega]⟩
  | cons a L ih =>
    rw [List.forall_mem_cons] at h2
    rw [List.sum_cons] at hs
    rw [List.length_cons] at hz
    let b := min s (if q = 0 then 1 else a)
    have hb : b ≤ a ∧ b ≤ s ∧ s - b ≤ L.sum ∧ (q = 0 → b ≤ 1 ∧ s - b ≤ L.length) := by
      have := groups_le_legs L h2.2
      dsimp [b]
      split_ifs <;> omega
    obtain ⟨T, hlen, hr, hc, hp⟩ :=
      ih h2.2 (s - b) hb.2.2.1 (fun h ↦ (hb.2.2.2 h).2)
    let A := List.replicate b q ++ List.replicate (a - b) (q + 1)
    refine ⟨A :: T, ?_, ?_, ?_, ?_⟩
    · simp [A, hlen]
      omega
    · intro x hx
      simp only [List.flatten_cons, A, List.mem_append, List.mem_replicate] at hx
      rcases hx with (h|h)|h
      · omega
      · omega
      · exact hr x h
    · simp [A, hc, List.count_replicate]
      omega
    · rw [List.forall_mem_cons]
      refine ⟨?_, hp⟩
      unfold A
      rw [List.pairwise_append, List.pairwise_replicate, List.pairwise_replicate]
      refine ⟨by omega, by omega, ?_⟩
      intro x hx y hy
      rw [List.mem_replicate] at hx hy
      omega

private theorem count_bound (L : List ℕ) (k : ℕ) (h : ∀ x ∈ L, k ≤ x) :
    L.length * k + L.length ≤ L.sum + L.count k ∧
    ((∀ x ∈ L, x ≤ k + 1) → L.length * k + L.length = L.sum + L.count k) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.forall_mem_cons] at h
    have ⟨hl, he⟩ := ih h.2
    rw [List.length_cons, List.sum_cons, Nat.succ_mul, List.count_cons, List.forall_mem_cons]
    constructor
    · by_cases e : x = k <;> simp [e] <;> omega
    · intro hx
      have := he hx.2
      by_cases e : x = k <;> simp [e] <;> omega

private theorem stem_bound {p g d q : ℕ} (hp : 0 < p)
    (T : Tree) (ht : Long.leaves T = p) (hs : T.flatten.sum + g = d)
    (hr : ∀ x ∈ T.flatten, q ≤ x ∧ x ≤ q + 1)
    (hpairs : ∀ A ∈ T, A.Pairwise (fun x y ↦ q + 2 < (x + 1) + (y + 1)))
    (U : Tree) (hu : Long.leaves U = p) (hc : Long.cost U = d)
    (h : Below (Long.poly T) (Long.poly U)) : U.length ≤ g := by
  unfold Long.leaves at ht hu
  unfold Long.cost at hc
  by_contra! hgt
  cases he : U.flatten.min? with
  | none =>
    rw [List.min?_eq_none_iff] at he
    rw [he, List.length_nil] at hu
    omega
  | some k =>
    obtain ⟨hmem, hm⟩ := List.min?_eq_some_iff.mp he
    have huc := (count_bound U.flatten k hm).1
    have hul : U.flatten.count k ≤ U.flatten.length := List.count_le_length
    have htc := (count_bound T.flatten q (fun x hx ↦ (hr x hx).1)).2
      (fun x hx ↦ (hr x hx).2)
    rw [hu] at huc
    rw [ht] at htc
    have hk : k ≤ q := by
      by_contra! hq
      have := Nat.mul_le_mul_left p hq
      rw [Nat.mul_succ] at this
      omega
    have hcount : T.flatten.count k < U.flatten.count k := by
      by_cases heq : k = q
      · subst k
        omega
      · have hne : k ∉ T.flatten := fun hx ↦ by have := hr k hx; omega
        rw [List.count_eq_zero_of_not_mem hne]
        exact List.count_pos_iff.mpr hmem
    have hx := (h (k + 2)).trans (poly_le U (k + 2))
    rw [poly_at T _ (fun A ha ↦ (hpairs A ha).imp (fun hxy ↦ by omega))] at hx
    have htf := loose_front k T.flatten (fun x hx ↦ hk.trans (hr x hx).1)
    have huf := loose_front k U.flatten hm
    rw [ht] at htf
    rw [hu] at huf
    omega

/-- For n ≥ 2p every prescribed profile with at least two legs per group has
a realization which cannot be dominated by a tree with more stem vertices. -/
theorem uniform_tree {p g d : ℕ} (hp : 0 < p) (hd : p ≤ d) (hg : g ≤ p)
    (L : List ℕ) (hl : L.length = g) (hs : L.sum = p) (h2 : ∀ a ∈ L, 2 ≤ a) :
    ∃ T : Tree, T.map List.length = L ∧ Long.leaves T = p ∧ Long.cost T = d ∧
      Long.Good T ∧ ∀ U : Tree, Long.leaves U = p → Long.cost U = d →
      Below (Long.poly T) (Long.poly U) → U.length ≤ g := by
  let q := (d - g) / p
  let r := (d - g) % p
  have hr : r < p := Nat.mod_lt _ hp
  have he : p * q + r = d - g := Nat.div_add_mod _ _
  have hz : q = 0 → p - r ≤ L.length := by
    intro h
    rw [h, Nat.mul_zero] at he
    omega
  obtain ⟨T, hm, hrange, hcount, hpairs⟩ := allocate L h2 q (p - r) (by omega) hz
  have hlen : T.length = g := by simpa [← hm] using hl
  have ht : T.flatten.length = p := by rw [List.length_flatten, hm, hs]
  have hsum : T.flatten.sum + g = d := by
    have h := (count_bound T.flatten q (fun x hx ↦ (hrange x hx).1)).2
      (fun x hx ↦ (hrange x hx).2)
    rw [ht, hcount] at h
    omega
  refine ⟨T, hm, ht, ?_, ?_, stem_bound hp T ht hsum hrange hpairs⟩
  · rw [Long.cost, hlen, Nat.add_comm]
    exact hsum
  · intro A ha
    exact h2 A.length (hm ▸ List.mem_map_of_mem ha)

end InterestingMath.M003
