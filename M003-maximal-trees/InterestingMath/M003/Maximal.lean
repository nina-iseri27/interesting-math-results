import InterestingMath.M002.Count
import InterestingMath.M002.LongTop
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-!
# Distinct maximal connected zero forcing polynomials

We use the stem and leg coordinates of M002. The entry on a leg is its
length minus one. The coefficient at j counts sets omitting j vertices.
-/

open InterestingMath.M002 InterestingMath.M002.Long Polynomial

namespace InterestingMath.M003

def Valid (p n : ℕ) (T : Tree) : Prop :=
  Long.leaves T = p ∧ p + Long.cost T = n ∧ Realizable T

def MaxTree (p n : ℕ) (T : Tree) : Prop :=
  Valid p n T ∧ ∀ U, Valid p n U → (∀ j, countMissing T j ≤ countMissing U j) →
    ∀ j, countMissing U j = countMissing T j

/-- Using functions of j identifies precisely those trees with equal counts. -/
def vectors (p n : ℕ) : Set (ℕ → ℕ) := countMissing '' {T | MaxTree p n T}

noncomputable def maximalCount (p n : ℕ) : ℕ := (vectors p n).ncard

private theorem finite_lists {α : Type} {s : Set α} (hs : s.Finite) (k : ℕ) :
    {L : List α | L.length ≤ k ∧ ∀ x ∈ L, x ∈ s}.Finite := by
  induction k with
  | zero =>
    apply (Set.finite_singleton ([] : List α)).subset
    intro L hL
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hL.1)
  | succ k ih =>
    apply ((Set.finite_singleton ([] : List α)).union
      ((hs.prod ih).image (fun t ↦ t.1 :: t.2))).subset
    rintro (_ | ⟨a, L⟩) h
    · exact Or.inl rfl
    · obtain ⟨hl, hm⟩ := h
      rw [List.length_cons] at hl
      rw [List.forall_mem_cons] at hm
      exact Or.inr ⟨(a, L), ⟨hm.1, Nat.le_of_succ_le_succ hl, hm.2⟩, rfl⟩

theorem valid_finite (p n : ℕ) : {T | Valid p n T}.Finite := by
  apply (finite_lists (finite_lists (Set.finite_Iic n) p) n).subset
  intro T hT
  obtain ⟨hl, hc, _⟩ := hT
  unfold Long.leaves at hl
  unfold Long.cost at hc
  refine ⟨by omega, fun L hL ↦ ⟨?_, ?_⟩⟩
  · rw [List.length_flatten] at hl
    exact hl ▸ List.le_sum_of_mem (List.mem_map.mpr ⟨L, hL, rfl⟩)
  · intro a ha
    exact (List.le_sum_of_mem (List.mem_flatten.mpr ⟨L, hL, ha⟩)).trans
      (show T.flatten.sum ≤ n by omega)

theorem vectors_finite (p n : ℕ) : (vectors p n).Finite :=
  ((valid_finite p n).subset (show {T | MaxTree p n T} ⊆ _ from fun _ h ↦ h.1)).image _

private theorem cost_cons (L : List ℕ) (T : Tree) :
    Long.cost (L :: T) = (L.sum + 1) + Long.cost T := by
  simp only [Long.cost, List.flatten_cons, List.sum_append, List.length_cons]
  omega

theorem poly_degree (T : Tree) : (Long.poly T).natDegree ≤ Long.cost T := by
  induction T with
  | nil => simp [Long.poly, Long.cost]
  | cons L T ih =>
    rw [Long.poly, cost_cons]
    exact natDegree_mul_le.trans (Nat.add_le_add (factor_deg L) ih)

theorem smallest_count (T : Tree) :
    countMissing T (Long.cost T) = (T.map List.length).prod := by
  simp only [count_eq_coeff]
  induction T with
  | nil => simp [Long.poly, Long.cost]
  | cons L T ih =>
    rw [Long.poly, cost_cons, coeff_mul_add_eq_of_natDegree_le (factor_deg L) (poly_degree T),
      factor_top, ih, List.map_cons, List.prod_cons]

private theorem outside {p n : ℕ} {T : Tree} (hT : Valid p n T) {j : ℕ} (h : n < j) :
    countMissing T j = 0 := by
  rw [count_eq_coeff]
  have := hT.2.1
  exact coeff_eq_zero_of_natDegree_lt ((poly_degree T).trans_lt (by omega))

/-- Maximize the total count among the trees dominating the given tree. -/
theorem above_maximal {p n : ℕ} {T : Tree} (hT : Valid p n T) :
    ∃ U, MaxTree p n U ∧ ∀ j, countMissing T j ≤ countMissing U j := by
  classical
  let s := {U | Valid p n U ∧ ∀ j, countMissing T j ≤ countMissing U j}
  have hs : s.Finite := (valid_finite p n).subset (fun _ h ↦ h.1)
  let w := fun U ↦ ∑ j ∈ Finset.range (n + 1), countMissing U j
  obtain ⟨U, hu, hw⟩ := hs.toFinset.exists_max_image w
    ⟨T, hs.mem_toFinset.mpr ⟨hT, fun _ ↦ le_rfl⟩⟩
  obtain ⟨hU, hTU⟩ := hs.mem_toFinset.mp hu
  refine ⟨U, ⟨hU, ?_⟩, hTU⟩
  intro V hV hUV j
  have hle := hw V (hs.mem_toFinset.mpr ⟨hV, fun k ↦ (hTU k).trans (hUV k)⟩)
  by_cases hj : n < j
  · rw [outside hV hj, outside hU hj]
  have he : w U = w V := le_antisymm (Finset.sum_le_sum (fun k _ ↦ hUV k)) hle
  exact ((Finset.sum_eq_sum_iff_of_le (s := Finset.range (n + 1))
    (fun k _ ↦ hUV k)).mp he j (Finset.mem_range.mpr (by omega))).symm

end InterestingMath.M003
