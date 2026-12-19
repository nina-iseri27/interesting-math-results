import InterestingMath.M002.SmallTable

/-!
# A greatest profile up to and including the last order before the threshold

For `p ≥ 6` and `1 ≤ d ≤ p / 3 + 2` we give a single profile dominating all
profiles with `p` leaves and `d` non-leaves. Its groups have at least two
legs each, so it is realized by a tree with a path stem. The polynomial
here is the connected zero forcing polynomial with the common factor
`X ^ p` omitted, in the short-leg model.
-/

open Multiset

namespace InterestingMath.M002
open Small

private theorem balanced_data (k a b : ℕ) (hk : 2 ≤ k) :
    let M := replicate a (k, 0) + replicate b (k + 1, 0)
    leaves M = k * (a + b) + b ∧ cost M = a + b ∧ Good M ∧
    poly M = F k 0 ^ a * F (k + 1) 0 ^ b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [leaves]
    ring
  · simp [cost]
  · intro v hv
    rcases mem_add.mp hv with h | h
    · exact copies_good _ _ hk v h
    · exact copies_good _ _ (by omega) v h
  · simp [poly]

theorem small {p d : ℕ} (hp : 6 ≤ p) (hd : 1 ≤ d) (hs : 3 * d ≤ p + 6) :
    ∃ M : Profile, leaves M = p ∧ cost M = d ∧ Good M ∧
      ∀ L : Profile, leaves L = p → cost L = d → Below (poly L) (poly M) := by
  by_cases he : 3 * d ≤ p + 2
  · let k := p / d
    let b := p % d
    let a := d - b
    have hb : b < d := Nat.mod_lt p hd
    have ha : d = a + b := by dsimp [a]; omega
    have hk : 2 ≤ k := (Nat.le_div_iff_mul_le hd).2 (by omega)
    have hpk : p = k * d + b := by
      rw [mul_comm, add_comm]
      exact (Nat.mod_add_div p d).symm
    obtain ⟨hm, hn, hg, hq⟩ := balanced_data k a b hk
    refine ⟨_, hm.trans ?_, hn.trans ha.symm, hg, ?_⟩
    · rw [← ha, ← hpk]
    intro L hl hc
    obtain ⟨N, hu, hv, hw, ht⟩ := reduce L (by omega)
    have hN : OnlyShort N := by
      by_contra hf
      have := long_deficit (ht.resolve_left hf) hf
      omega
    rw [hq]
    exact trans hw (balance hN k a b (by omega) (by rw [hv, hc, hu, hl, ← hpk]))
  · let δ := 3 * d - p
    have hr : p + δ = 3 * d := by dsimp [δ]; omega
    have hl : 3 ≤ δ := by omega
    have hu : δ ≤ 6 := by omega
    obtain ⟨hm, hn, hg⟩ := top_data hp hr hl hu
    refine ⟨top d δ, hm, hn, hg, ?_⟩
    intro L hL hc
    obtain ⟨N, hv, hw, hq, ht⟩ := reduce L (by omega)
    exact trans hq (table ht (hw.trans hc) (by omega) (by omega) hl hu)

end InterestingMath.M002
