import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Short legs in the connected zero forcing polynomial

For legs of length one or two, a pair records (# short, # long) at a stem vertex.
The weight is the factor in Mukherjee–Ray (3), with the global factor X^p removed.
-/

open Polynomial

namespace InterestingMath.M002

abbrev Profile := Multiset (ℕ × ℕ)

noncomputable def F (s b : ℕ) : Polynomial ℕ :=
  (X + C s) * (X + 1)^b + C b * (X + 1)^(b - 1)

def leaves (L : Profile) : ℕ := (L.map (fun v ↦ v.1 + v.2)).sum
def cost (L : Profile) : ℕ := (L.map (fun v ↦ 1 + v.2)).sum

noncomputable def poly (L : Profile) : Polynomial ℕ :=
  (L.map (fun v ↦ F v.1 v.2)).prod

def Below (P Q : Polynomial ℕ) : Prop := ∀ i, P.coeff i ≤ Q.coeff i

/-- Such a profile with at least six leaves always gives a tree on a path stem. -/
def Good (L : Profile) : Prop := ∀ v ∈ L, 2 ≤ v.1 + v.2

@[simp] theorem leaves_cons (v : ℕ × ℕ) (L : Profile) :
    leaves (v ::ₘ L) = (v.1 + v.2) + leaves L := by simp [leaves]
@[simp] theorem cost_cons (v : ℕ × ℕ) (L : Profile) :
    cost (v ::ₘ L) = (1 + v.2) + cost L := by simp [cost]
@[simp] theorem poly_cons (v : ℕ × ℕ) (L : Profile) :
    poly (v ::ₘ L) = F v.1 v.2 * poly L := by simp [poly]

@[simp] theorem leaves_zero : leaves 0 = 0 := by simp [leaves]
@[simp] theorem cost_zero : cost 0 = 0 := by simp [cost]
@[simp] theorem poly_zero : poly 0 = 1 := by simp [poly]

theorem Below.of_add {P Q R : Polynomial ℕ} (h : Q = P + R) : Below P Q := by
  intro i
  simp [h]

end InterestingMath.M002
