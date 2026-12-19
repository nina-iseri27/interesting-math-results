import InterestingMath.M003.Parts
import InterestingMath.M003.Front
import InterestingMath.M003.Maximal

/-!
# A linear lower bound for the number of incomparable maximal trees

Mukherjee and Ray, arXiv:2611.10985v4, Conjecture 6.5. We quantify growth
by a lower bound valid simultaneously for every order n ≥ 2p.
-/

open InterestingMath.M002 InterestingMath.M002.Long

namespace InterestingMath.M003

/-- Both ends of the coefficient vector force the same number of groups.
The tree attaining this vector can be chosen maximal in the full order. -/
theorem forced_stem {p n g : ℕ} (hp : 5 ≤ p) (hn : 2 * p ≤ n)
    (hg : 0 < g) (hb : 3 * g ≤ p + 1) :
    ∃ v ∈ vectors p n, ∀ U, Valid p n U → (∀ j, v j ≤ countMissing U j) → U.length = g := by
  obtain ⟨L, hl, hs, h2, hprod⟩ := parts hg hb
  obtain ⟨T, hm, ht, hc, htgood, hu⟩ := uniform_tree (p := p) (d := n - p)
    (by omega) (by omega) (by omega) L hl hs h2
  have hT : Valid p n T := ⟨ht, by omega, htgood.realizable (by omega)⟩
  obtain ⟨V, hv, hv'⟩ := above_maximal hT
  refine ⟨countMissing V, ⟨V, hv, rfl⟩, ?_⟩
  intro U hU hUV
  obtain ⟨hleaf, hcost, _⟩ := hU
  have hdom : ∀ j, countMissing T j ≤ countMissing U j :=
    fun j ↦ (hv' j).trans (hUV j)
  have he : Long.cost U = Long.cost T := by omega
  refine le_antisymm (hu U hleaf (he.trans hc) ?_) ?_
  · simpa only [count_eq_coeff, Below] using hdom
  · by_contra! hshort
    have hlt := hprod (U.map List.length) (by rw [← List.length_flatten]; exact hleaf)
      (by simpa using hshort)
    have h := hdom (Long.cost T)
    rw [smallest_count, hm, ← he, smallest_count] at h
    exact hlt.not_ge h

/-- Distinct maximal polynomials, with equal vectors counted only once. -/
theorem growth {p n : ℕ} (hp : 5 ≤ p) (hn : 2 * p ≤ n) :
    (p + 1) / 3 ≤ maximalCount p n := by
  classical
  have h (i : Fin ((p + 1) / 3)) := forced_stem hp hn (g := i.val + 1) (by omega) (by omega)
  choose f hf hforce using h
  have hinj : Function.Injective f := by
    intro i j hij
    obtain ⟨U, hU, hu⟩ := hf i
    have hv : Valid p n U := hU.1
    have h₁ := hforce i U hv (fun k ↦ by rw [← hu])
    have h₂ := hforce j U hv (fun k ↦ by rw [← hij, ← hu])
    exact Fin.ext (by omega)
  have hsub : Set.range f ⊆ vectors p n := by
    rintro _ ⟨i, rfl⟩
    exact hf i
  simpa only [maximalCount, Set.ncard_range_of_injective hinj, Nat.card_fin] using
    Set.ncard_le_ncard hsub (vectors_finite p n)

/-- For any target k this holds uniformly in p ≥ 3k - 1 and n ≥ 2p. -/
theorem unbounded {k p n : ℕ} (hp : 5 ≤ p) (hk : 3 * k ≤ p + 1) (hn : 2 * p ≤ n) :
    k ≤ maximalCount p n := by
  have := growth hp hn
  omega

end InterestingMath.M003
