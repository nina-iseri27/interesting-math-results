import InterestingMath.M002.LongDefs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Counting individual sets in the stem and leg encoding

Every set must contain the stem. On each leg it omits a terminal segment,
possibly empty. At any one stem vertex at most one leg can be omitted
entirely. These are the tree coordinates in Mukherjee–Ray, §3.
Here we count the actual tuples of segments, keeping legs distinguishable.
-/

open Polynomial

namespace InterestingMath.M002

/-- A finite family of choices with the number of omitted vertices recorded. -/
structure Choices where
  Carrier : Type
  finite : Fintype Carrier
  missing : Carrier → ℕ

attribute [instance] Choices.finite

namespace Choices

def trivialChoice : Choices := ⟨Unit, inferInstance, fun _ ↦ 0⟩

def segment (k : ℕ) : Choices := ⟨Fin (k + 1), inferInstance, Fin.val⟩

def pair (A B : Choices) : Choices :=
  ⟨A.Carrier × B.Carrier, inferInstance, fun t ↦ A.missing t.1 + B.missing t.2⟩

def either (A B : Choices) : Choices :=
  ⟨A.Carrier ⊕ B.Carrier, inferInstance, Sum.elim A.missing B.missing⟩

def shift (k : ℕ) (A : Choices) : Choices :=
  ⟨A.Carrier, A.finite, fun a ↦ k + A.missing a⟩

noncomputable def enumerator (A : Choices) : ℕ[X] :=
  ∑ a : A.Carrier, X ^ A.missing a

theorem pair_enum (A B : Choices) :
    (pair A B).enumerator = A.enumerator * B.enumerator := by
  change (∑ t : A.Carrier × B.Carrier, (X : ℕ[X]) ^ (A.missing t.1 + B.missing t.2)) = _
  rw [Fintype.sum_prod_type]
  simp only [enumerator, pow_add, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem either_enum (A B : Choices) :
    (either A B).enumerator = A.enumerator + B.enumerator := by
  change (∑ t : A.Carrier ⊕ B.Carrier, (X : ℕ[X]) ^ Sum.elim A.missing B.missing t) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem shift_enum (k : ℕ) (A : Choices) :
    (shift k A).enumerator = X ^ k * A.enumerator := by
  change (∑ a : A.Carrier, (X : ℕ[X]) ^ (k + A.missing a)) = _
  simp only [enumerator, pow_add, Finset.mul_sum]

theorem segment_enum (k : ℕ) : (segment k).enumerator = Long.seg k := by
  change (∑ i : Fin (k + 1), (X : ℕ[X]) ^ i.val) = _
  induction k with
  | zero => simp [Long.seg]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Long.seg, ← ih]
    rfl

theorem trivial_enum : trivialChoice.enumerator = 1 := by
  change (∑ _ : Unit, (X : ℕ[X]) ^ 0) = _
  simp

/-- A group in which every leg must have a nonempty selected prefix. -/
def nonemptyLegs : List ℕ → Choices
  | [] => trivialChoice
  | k :: L => pair (segment k) (nonemptyLegs L)

/-- Either keep a nonempty prefix on the current leg, or leave this leg
empty and require a nonempty prefix on each remaining leg. -/
def group : List ℕ → Choices
  | [] => trivialChoice
  | k :: L => either (pair (segment k) (group L)) (shift (k + 1) (nonemptyLegs L))

def sets : Long.Tree → Choices
  | [] => trivialChoice
  | L :: T => pair (group L) (sets T)

private theorem nonempty_enum (L : List ℕ) : (nonemptyLegs L).enumerator = Long.tight L := by
  induction L with
  | nil => exact trivial_enum
  | cons k L ih => rw [nonemptyLegs, pair_enum, segment_enum, ih, Long.tight]

private theorem group_enum (L : List ℕ) : (group L).enumerator = Long.factor L := by
  induction L with
  | nil => exact trivial_enum
  | cons k L ih =>
    rw [group, either_enum, shift_enum, nonempty_enum, pair_enum, segment_enum, ih, Long.factor]

theorem sets_enum (T : Long.Tree) : (sets T).enumerator = Long.poly T := by
  induction T with
  | nil => exact trivial_enum
  | cons L T ih => rw [sets, pair_enum, group_enum, ih, Long.poly]

end Choices

/-- Number of connected zero forcing sets with exactly j missing vertices. -/
def countMissing (T : Long.Tree) (j : ℕ) : ℕ :=
  Fintype.card {a : (Choices.sets T).Carrier // j = (Choices.sets T).missing a}

theorem count_eq_coeff (T : Long.Tree) (j : ℕ) :
    countMissing T j = (Long.poly T).coeff j := by
  rw [countMissing, Fintype.card_subtype, ← Choices.sets_enum, Choices.enumerator,
    finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_boole, Nat.cast_id]

/-- A maximum attains the largest count at every size simultaneously.
The order of the tree is p plus its cost. -/
def Maximum (p n : ℕ) : Prop :=
  ∃ T : Long.Tree, Long.leaves T = p ∧ p + Long.cost T = n ∧ Long.Realizable T ∧
    ∀ U : Long.Tree, Long.leaves U = p → p + Long.cost U = n → Long.Realizable U →
      ∀ j, countMissing U j ≤ countMissing T j

theorem maximum_iff_poly (p d : ℕ) : Maximum p (p + d) ↔ Long.HasGreatest p d := by
  simp only [Maximum, Long.HasGreatest, Nat.add_right_inj, count_eq_coeff, Below]

end InterestingMath.M002
