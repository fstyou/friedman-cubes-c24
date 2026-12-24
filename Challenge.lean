module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Equal numbers of cubes of sides 2, 3 and 4

Erich Friedman, Math Magic, May 2005, cube table, row 2 and column 4.
https://erich-friedman.github.io/mathmagic/0505.html

Choose coordinates along the rectangular box. Its side lengths are real.
Placements are independent Euclidean isometries. Boundary contacts are allowed.
The second result concerns all multiplicities, including those above the minimum.
-/

namespace C24

/-- Three indices, used for the box axes and for the three size classes. -/
abbrev A := Fin 3

/-- An ordered triple of real numbers, used for the box lengths. -/
abbrev V := A → ℝ

/-- The first index selects the size and the second selects a copy. -/
abbrev Tile (k : ℕ) := A × Fin k

/-- Size classes zero, one and two give edge lengths two, three and four. -/
def side {k : ℕ} (i : Tile k) : ℕ := i.1.val + 2

/-- Ambient real three-space with its Euclidean metric. -/
abbrev E := EuclideanSpace ℝ A

/-- The closed coordinate box from the origin to the opposite corner d. -/
def eBox (d : V) : Set E := {x | ∀ a, 0 ≤ x a ∧ x a ≤ d a}

/-- Each closed cube is placed by its own distance-preserving bijection of Euclidean
three-space. The tiles cover the closed box exactly and have pairwise disjoint interiors. -/
def EuclideanFeasible (k : ℕ) (d : V) : Prop :=
  0 < k ∧ (∀ a, 0 < d a) ∧
    ∃ f : Tile k → (E ≃ᵢ E),
      (⋃ i, f i '' eBox (fun _ => (side i : ℝ))) = eBox d ∧
      Pairwise (fun i j => Disjoint
        (interior (f i '' eBox (fun _ => (side i : ℝ))))
        (interior (f j '' eBox (fun _ => (side j : ℝ)))))

/-- Attainment, minimality and classification of the optimal box dimensions. -/
theorem friedman_c24 :
    IsLeast {k : ℕ | ∃ d : V, EuclideanFeasible k d} 16 ∧
    ∀ d : V, EuclideanFeasible 16 d ↔
      d = ![11,12,12] ∨ d = ![12,11,12] ∨ d = ![12,12,11] := by
  sorry

/-- Every side is at least eleven. Equality forces both other sides to be multiples of three. -/
theorem side_constraints {k : ℕ} {d : V} (h : EuclideanFeasible k d) :
    ∀ a : A, 11 ≤ d a ∧
      (d a = 11 → ∀ b : A, a ≠ b → ∃ m : ℕ, d b = 3 * (m : ℝ)) := by
  sorry

end C24
