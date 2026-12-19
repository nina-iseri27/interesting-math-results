import InterestingMath.M002.LongFront

/-!
# No greatest polynomial when the number of nonleaves is at least the number of leaves

For more than one stem vertex, compare with a single stem vertex and lengths
as equal as possible. A single stem vertex already loses at the other end
of the distribution by the two-group construction in LongTop.
-/

open Polynomial

namespace InterestingMath.M002.Long

private theorem count_bound (L : List ℕ) (k : ℕ) (h : ∀ x ∈ L, k ≤ x) :
    L.length * k + L.length ≤ L.sum + L.count k := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.forall_mem_cons] at h
    have := ih h.2
    rw [List.length_cons, List.sum_cons, Nat.succ_mul, List.count_cons]
    by_cases e : x = k
    · simp [e]
      omega
    · simp [e]
      omega

/-- Balance the excess length `d - 1` over the p legs of one stem vertex. -/
private def balanced (p q r : ℕ) : List ℕ :=
  List.replicate (p - r) q ++ List.replicate r (q + 1)

private theorem balanced_pair {k p q r : ℕ} (hk : k ≤ q) (h : p ≤ p * q + r + 1) :
    (balanced p q r).Pairwise (fun x y ↦ k + 2 < (x + 1) + (y + 1)) := by
  rw [balanced, List.pairwise_append, List.pairwise_replicate, List.pairwise_replicate]
  refine ⟨?_, by omega, ?_⟩
  · by_cases hq : q = 0
    · rw [hq, Nat.mul_zero] at h
      omega
    · omega
  · intro x hx y hy
    rw [List.mem_replicate] at hx hy
    omega

/-- With more than one stem vertex, the balanced star has fewer legs
of the original minimum length. -/
private theorem balance {p d : ℕ} (hp : 0 < p) (hd : p ≤ d)
    (L : List ℕ) (hl : L.length = p) (hs : L.sum + 1 < d)
    (k : ℕ) (hmem : k ∈ L) (hmin : ∀ x ∈ L, k ≤ x) :
    ∃ S : List ℕ, S.length = p ∧ 1 + S.sum = d ∧ S.count k < L.count k ∧
      (∀ x ∈ S, k ≤ x) ∧ S.Pairwise (fun x y ↦ k + 2 < (x + 1) + (y + 1)) := by
  let q := (d - 1) / p
  let r := (d - 1) % p
  have hr : r < p := Nat.mod_lt _ hp
  have he : p * q + r = d - 1 := Nat.div_add_mod _ _
  have hc := count_bound L k hmin
  have hcl : L.count k ≤ L.length := List.count_le_length
  rw [hl] at hc
  have hk : k ≤ q := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_comm]
    omega
  refine ⟨balanced p q r, ?_, ?_, ?_, ?_, balanced_pair hk (by omega)⟩
  · simp [balanced]
    omega
  · simp only [balanced, List.sum_append, List.sum_replicate, smul_eq_mul]
    rw [Nat.sub_mul, Nat.mul_succ]
    have := Nat.mul_le_mul_right q hr.le
    omega
  · rw [balanced, List.count_append, List.count_replicate, List.count_replicate]
    have hne : q + 1 ≠ k := by omega
    by_cases e : q = k
    · rw [e] at he
      simp [e]
      omega
    · have := List.count_pos_iff.mpr hmem
      simp [e, hne, this]
  · intro x hx
    rw [balanced, List.mem_append, List.mem_replicate, List.mem_replicate] at hx
    omega

private theorem many_stems {p d : ℕ} (hp : 6 ≤ p) (hd : p ≤ d)
    (T : Tree) (htp : leaves T = p) (htd : cost T = d) (ht : 2 ≤ T.length) :
    ∃ U : Tree, leaves U = p ∧ cost U = d ∧ Good U ∧ ¬ Below (poly U) (poly T) := by
  unfold leaves at htp
  unfold cost at htd
  cases he : T.flatten.min? with
  | none =>
    rw [List.min?_eq_none_iff] at he
    rw [he, List.length_nil] at htp
    omega
  | some k =>
    obtain ⟨hmem, hmin⟩ := List.min?_eq_some_iff.mp he
    obtain ⟨S, hlen, hsum, hlt, hmin', hpair⟩ :=
      balance (by omega) hd T.flatten htp (by omega) k hmem hmin
    refine ⟨[S], ?_, ?_, ?_, ?_⟩
    · simp [leaves, hlen]
    · simpa [cost] using hsum
    · simp [Good, hlen]
      omega
    · intro h
      have hx := (h (k + 2)).trans (poly_le T (k + 2))
      simp only [poly, mul_one] at hx
      have hu := factor_front k S hmin' hpair
      have ht' := loose_front k T.flatten hmin
      rw [hlen] at hu
      rw [htp] at ht'
      omega

/-- Even an arbitrary grouping cannot dominate all the groups with
at least two legs per vertex. In particular, empty groups cause no exception. -/
theorem long_strong {p d : ℕ} (hp : 6 ≤ p) (hd : p ≤ d)
    (T : Tree) (htp : leaves T = p) (htd : cost T = d) :
    ∃ U : Tree, leaves U = p ∧ cost U = d ∧ Good U ∧ ¬ Below (poly U) (poly T) := by
  match T with
  | [] =>
    simp [leaves] at htp
    omega
  | [L] =>
    apply one_stem hp hd L
    · simpa [leaves] using htp
    · simpa [cost, add_comm] using htd
  | A :: B :: T => exact many_stems hp hd _ htp htd (by simp)

theorem long {p d : ℕ} (hp : 6 ≤ p) (hd : p ≤ d) : ¬ HasGreatest p d := by
  rintro ⟨T, htp, htd, _, h⟩
  obtain ⟨U, hup, hud, hg, hn⟩ := long_strong hp hd T htp htd
  exact hn (h U hup hud (hg.realizable (by omega)))

end InterestingMath.M002.Long
