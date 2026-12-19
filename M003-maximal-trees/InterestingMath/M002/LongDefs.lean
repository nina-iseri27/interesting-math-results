import InterestingMath.M002.Basic

/-!
# Arbitrary leg lengths for the connected zero forcing polynomial

Each stem vertex has a list of legs. Store the number of vertices on each leg
*other than* its pendant vertex, so that an entry `k` represents length `k + 1`.
The exponent of the generating polynomial counts the number of omitted vertices.
-/

open Polynomial

namespace InterestingMath.M002.Long

abbrev Tree := List (List ℕ)

def leaves (T : Tree) : ℕ := T.flatten.length

def cost (T : Tree) : ℕ := T.length + T.flatten.sum

/-- A convenient subclass of trees whose stems can be chosen to be paths. -/
def Good (T : Tree) : Prop := ∀ L ∈ T, 2 ≤ L.length

/-- With at least three leaves, a nontrivial path stem requires two end groups
with two or more legs each. Put all remaining groups in the interior. -/
def Realizable (T : Tree) : Prop :=
  T.length = 1 ∨ 2 ≤ (T.filter (fun L ↦ decide (2 ≤ L.length))).length

/-- The choices of a terminal segment of length at most `k`. -/
noncomputable def seg : ℕ → ℕ[X]
  | 0 => 1
  | k + 1 => seg k + X ^ (k + 1)

/-- No leg in this group is omitted entirely. -/
noncomputable def tight : List ℕ → ℕ[X]
  | [] => 1
  | k::L => seg k * tight L

/-- At most one leg in this group is omitted entirely. -/
noncomputable def factor : List ℕ → ℕ[X]
  | [] => 1
  | k::L => seg k * factor L + X ^ (k + 1) * tight L

/-- The reversed connected zero forcing polynomial, by Mukherjee–Ray (3). -/
noncomputable def poly : Tree → ℕ[X]
  | [] => 1
  | L::T => factor L * poly T

def HasGreatest (p d : ℕ) : Prop :=
  ∃ T : Tree, leaves T = p ∧ cost T = d ∧ Realizable T ∧
    ∀ U : Tree, leaves U = p → cost U = d → Realizable U → Below (poly U) (poly T)

theorem Good.realizable {T : Tree} (h : Good T) (hp : 0 < leaves T) : Realizable T := by
  have hne : T ≠ [] := by
    intro he
    simp [he, leaves] at hp
  have ht := List.length_pos_of_ne_nil hne
  have hf : T.filter (fun L ↦ decide (2 ≤ L.length)) = T := by
    exact List.filter_eq_self.mpr (fun L hl ↦ decide_eq_true (h L hl))
  unfold Realizable
  rw [hf]
  omega

end InterestingMath.M002.Long
