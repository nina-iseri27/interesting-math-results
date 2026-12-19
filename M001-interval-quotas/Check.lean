import InterestingMath

/-! Run with lake env lean Check.lean. -/

open Finset InterestingMath.M001

-- Five closed neighborhoods of the 5-cycle. The final two wrap around the cut.
private def cycleArc : ℕ → Arc
  | 0 => ⟨0, 3, by decide, false⟩
  | 1 => ⟨1, 4, by decide, false⟩
  | 2 => ⟨2, 5, by decide, false⟩
  | 3 => ⟨1, 3, by decide, true⟩
  | _ => ⟨2, 4, by decide, true⟩

#guard (List.range 6).map (quotaCount (range 5) cycleArc (fun _ ↦ 1) (fun _ ↦ 3) 5)
  == [0, 0, 5, 10, 5, 1]

-- Three pairs meeting at point 0 cannot all be arcs in a single four-point circle.
private def star (k : ℕ) : ℕ :=
  ((range 4).powerset.filter fun s ↦
    s.card = k ∧ ∀ j ∈ Icc 1 3, (s ∩ {0, j}).card = 1).card

#guard (List.range 5).map star == [0, 1, 0, 1, 0]

#print axioms InterestingMath.M001.alternating_sum
#print axioms InterestingMath.M001.marked_comparison
#print axioms InterestingMath.M001.rank_remainder
#print axioms InterestingMath.M001.rank_core
#print axioms InterestingMath.M001.rank_ulc
#print axioms InterestingMath.M001.arcWeight_sortable
#print axioms InterestingMath.M001.arc_ulc
#print axioms InterestingMath.M001.quota_ulc
#print axioms InterestingMath.M001.interpolate
#print axioms InterestingMath.M001.arc_support
#print axioms InterestingMath.M001.quota_support
#print axioms InterestingMath.M001.mean_log_concave
#print axioms InterestingMath.M001.mean_equality_iff
#print axioms InterestingMath.M001.arc_equality_iff
