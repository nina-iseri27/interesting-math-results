import InterestingMath.M002.LongDefs

/-!
# Balancing short and long legs

In the range d < p, there must be a unit leg. Transfer one vertex to a
unit leg from a leg of length at least three until all lengths are at most
two. The coefficientwise comparison uses only the reversed group factors.
-/

open Polynomial

namespace InterestingMath.M002.Long.Balance

private theorem decompose (L : List ℕ) : ∃ E, factor L = tight L + E := by
  induction L with
  | nil => exact ⟨0, by simp [tight, factor]⟩
  | cons k L ih =>
    obtain ⟨E, he⟩ := ih
    exact ⟨seg k * E + X ^ (k + 1) * tight L, by rw [factor, tight, he]; ring⟩

private theorem telescope (n : ℕ) : 1 + (X : ℕ[X]) * seg n = seg n + X ^ (n + 1) := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    rw [seg, mul_add, ← add_assoc, ih]
    ring

private theorem attach {L : List ℕ} {E : ℕ[X]} (he : factor L = tight L + E) (n : ℕ) :
    factor (n :: L) = tight L + seg n * (E + X * tight L) := by
  rw [factor, he]
  calc
    _ = seg n * E + (seg n + X ^ (n + 1)) * tight L := by ring
    _ = _ := by rw [← telescope]; ring

private theorem cancel (R : ℕ[X]) {P Q : ℕ[X]} (h : P + R = Q + R) : P = Q := by
  ext i
  have hi := congrArg (fun f : ℕ[X] ↦ f.coeff i) h
  simpa using hi

private theorem same (n : ℕ) (L : List ℕ) :
    ∃ R, factor (1 :: (n + 1) :: L) = factor (0 :: (n + 2) :: L) + R := by
  obtain ⟨E, he⟩ := decompose L
  refine ⟨X * seg n * (E + X * tight L), ?_⟩
  conv_rhs => lhs; rw [factor]
  rw [factor, attach he, attach he, tight, tight]
  simp only [seg]
  apply cancel (X * tight L * (seg n + X ^ (n + 1)))
  conv_rhs => rhs; rw [← telescope]
  ring

private theorem separate (n : ℕ) (L M : List ℕ) :
    ∃ R, factor (1 :: L) * factor ((n + 1) :: M) =
      factor (0 :: L) * factor ((n + 2) :: M) + R := by
  obtain ⟨E, he⟩ := decompose L
  obtain ⟨G, hg⟩ := decompose M
  have ht : ∃ H, seg n = X ^ n + H := by
    cases n with
    | zero => exact ⟨0, by simp [seg]⟩
    | succ n => exact ⟨seg n, by rw [seg, add_comm]⟩
  obtain ⟨H, hh⟩ := ht
  refine ⟨X * (E + X * tight L) * tight M +
    (X * seg n * E + X ^ 2 * H * tight L) * (G + X * tight M), ?_⟩
  rw [attach he, attach hg, attach he, attach hg]
  simp only [seg, hh]
  ring

private theorem inner_perm {L M : List ℕ} (h : L.Perm M) :
    tight L = tight M ∧ factor L = factor M := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons a h ih => simp [factor, tight, ih.1, ih.2]
  | swap a b L => constructor <;> simp only [factor, tight] <;> ring
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

private theorem outer_perm {T U : Tree} (h : T.Perm U) : poly T = poly U := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [poly, ih]
  | swap a b L => simp only [poly]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem pull {T : Tree} {k : ℕ} (h : k ∈ T.flatten) :
    ∃ (L : List ℕ) (U : Tree), T.length = U.length + 1 ∧
      T.flatten.Perm (k :: (L ++ U.flatten)) ∧ poly T = factor (k :: L) * poly U := by
  obtain ⟨L, hl, hk⟩ := List.mem_flatten.mp h
  have ho := List.perm_cons_erase hl
  have hi := List.perm_cons_erase hk
  refine ⟨L.erase k, T.erase L, ho.length_eq, ?_, ?_⟩
  · exact ho.flatten.trans (hi.append_right _)
  · rw [outer_perm ho, poly, (inner_perm hi).2]

private def Step (T U : Tree) : Prop :=
  leaves U = leaves T ∧ cost U = cost T ∧ U.flatten.count 0 < T.flatten.count 0 ∧
    Below (poly T) (poly U)

private theorem transfer {T : Tree} {n : ℕ} (h0 : 0 ∈ T.flatten) (hn : n + 2 ∈ T.flatten) :
    ∃ U, Step T U := by
  obtain ⟨L, V, hlen, hp, he⟩ := pull h0
  have hk := hp.mem_iff.mp hn
  simp only [List.mem_cons, List.mem_append] at hk
  rcases hk with h | h | h
  · omega
  · let M := L.erase (n + 2)
    have hl : L.Perm ((n + 2) :: M) := List.perm_cons_erase h
    have hh := hp.trans (List.Perm.cons 0 (hl.append_right V.flatten))
    refine ⟨(1 :: (n + 1) :: M) :: V, ?_, ?_, ?_, ?_⟩
    · unfold leaves
      rw [hh.length_eq]
      simp
    · unfold cost
      rw [hh.sum_eq, hlen]
      simp
      omega
    · rw [hh.count_eq]
      simp
    · obtain ⟨R, hr⟩ := same n M
      rw [he, (inner_perm (hl.cons 0)).2, poly, hr, add_mul]
      exact Below.of_add rfl
  · obtain ⟨M, W, hw, hq, he'⟩ := pull h
    have hh := hp.trans (List.Perm.cons 0 (hq.append_left L))
    refine ⟨(1 :: L) :: ((n + 1) :: M) :: W, ?_, ?_, ?_, ?_⟩
    · unfold leaves
      rw [hh.length_eq]
      simp
    · unfold cost
      rw [hh.sum_eq, hlen, hw]
      simp
      omega
    · rw [hh.count_eq]
      simp
    · obtain ⟨R, hr⟩ := separate n L M
      rw [he, he', poly, poly, ← mul_assoc, ← mul_assoc, hr, add_mul]
      exact Below.of_add rfl

private theorem all_pos {L : List ℕ} (h : 0 ∉ L) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons n L ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih h.2
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Cofinality of the profiles of lengths one and two when d < p.
We only require the new formal profile to preserve the two parameters. -/
theorem normalize (T : Tree) (h : cost T < leaves T) :
    ∃ U : Tree, leaves U = leaves T ∧ cost U = cost T ∧
      (∀ k ∈ U.flatten, k ≤ 1) ∧ Below (poly T) (poly U) := by
  by_cases hn : ∀ k ∈ T.flatten, k ≤ 1
  · exact ⟨T, rfl, rfl, hn, fun _ ↦ le_rfl⟩
  have h0 : 0 ∈ T.flatten := by
    by_contra hz
    have := all_pos hz
    unfold cost leaves at h
    omega
  push Not at hn
  obtain ⟨k, hk, hgt⟩ := hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
  obtain ⟨V, hv, hc, hlt, he⟩ := transfer h0 hk
  obtain ⟨U, hu, hu', hu'', hm⟩ := normalize V (by rw [hv, hc]; exact h)
  exact ⟨U, hu.trans hv, hu'.trans hc, hu'', fun i ↦ (he i).trans (hm i)⟩
termination_by T.flatten.count 0

end InterestingMath.M002.Long.Balance
