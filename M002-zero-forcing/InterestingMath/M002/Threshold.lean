import InterestingMath.M002.Balance
import InterestingMath.M002.Count
import InterestingMath.M002.Long
import InterestingMath.M002.Reflect
import InterestingMath.M002.Short
import InterestingMath.M002.Small

/-!
# The exact threshold for a coefficientwise greatest tree

Conjectures 6.1 and 6.2 in S. Mukherjee and P. Ray, *On the connected zero
forcing polynomial of finite trees*, arXiv:2611.10985v4. We use their §3
coordinates: group the lengths of the legs by attachment vertex on the stem.
See Count.lean for the individual sets and LongDefs.lean for realizability.
-/

open Polynomial

namespace InterestingMath.M002

private theorem reverse_order {P Q : ℕ[X]} (d : ℕ) (h : Below P Q) :
    Below (reflect d P) (reflect d Q) := by
  intro i
  simpa only [coeff_reflect] using show P.coeff (revAt d i) ≤ Q.coeff (revAt d i) from h _

private theorem compress_upper {p d : ℕ} (hd : d < p) (T : Long.Tree)
    (hp : Long.leaves T = p) (hc : Long.cost T = d) :
    ∃ L : Profile, leaves L = p ∧ cost L = d ∧ Below (Long.poly T) (reflect d (poly L)) := by
  obtain ⟨U, hl, hu, hh, hb⟩ := Long.Balance.normalize T (by omega)
  obtain ⟨L, h₁, h₂, h₃⟩ := to_profile U hh
  rw [h₃, hu, hc] at hb
  exact ⟨L, by omega, by omega, hb⟩

theorem exists_of_small {p d : ℕ} (hp : 6 ≤ p) (hd : 1 ≤ d) (hs : 3 * d ≤ p + 6) :
    Long.HasGreatest p d := by
  obtain ⟨M, hm, hc, hg, h⟩ := small hp hd hs
  obtain ⟨T, ht, hu, hr, he⟩ := from_profile M hg
  refine ⟨T, ht.trans hm, hu.trans hc, hr.realizable (by omega), ?_⟩
  intro U hl hd' _
  obtain ⟨L, hl', hc', hb⟩ := compress_upper (by omega : d < p) U hl hd'
  rw [he, hc]
  exact fun i ↦ (hb i).trans (reverse_order d (h L hl' hc') i)

theorem absent_of_large {p d : ℕ} (hp : 6 ≤ p) (hd : p + 6 < 3 * d) :
    ¬ Long.HasGreatest p d := by
  rcases le_or_gt p d with hle | hlt
  · exact Long.long hp hle
  rintro ⟨T, hl, hc, _, h⟩
  obtain ⟨L, hl', hc', hb⟩ := compress_upper hlt T hl hc
  apply Short.impossible hp hd hlt hl' hc'
  intro M hm hm' hg
  obtain ⟨U, hu, hv, hr, he⟩ := from_profile M hg
  have ha := h U (hu.trans hm) (hv.trans hm') (hr.realizable (by omega))
  rw [he, hm'] at ha
  have hf : Below (reflect d (poly M)) (reflect d (poly L)) :=
    fun i ↦ (ha i).trans (hb i)
  simpa only [reflect_reflect] using reverse_order d hf

/-- The full range, including the star at n = p + 1. -/
theorem maximum_iff {p n : ℕ} (hp : 6 ≤ p) (hn : p < n) :
    Maximum p n ↔ n < p + 3 + p / 3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn.le
  rw [maximum_iff_poly]
  constructor
  · intro h
    by_contra! he
    exact absent_of_large hp (by omega) h
  · intro h
    exact exists_of_small hp (by omega) (by omega)

/-- Mukherjee–Ray, Conjecture 6.1: absence is permanent. -/
theorem no_return {p m n : ℕ} (hp : 6 ≤ p) (hm : p + 2 ≤ m) (hn : m ≤ n)
    (h : ¬ Maximum p m) : ¬ Maximum p n := by
  rw [maximum_iff hp (by omega)] at h ⊢
  omega

/-- Mukherjee–Ray, Conjecture 6.2: the first order from which absence is permanent. -/
theorem exact_threshold (p : ℕ) (hp : 6 ≤ p) :
    IsLeast {N : ℕ | ∀ n ≥ N, ¬ Maximum p n} (p + 3 + p / 3) := by
  constructor
  · intro n hn
    rw [maximum_iff hp (by omega)]
    omega
  · intro N hN
    by_contra! h
    exact hN (p + 2 + p / 3) (by omega) ((maximum_iff hp (by omega)).mpr (by omega))

end InterestingMath.M002
