module

public import C24.Euclidean
public import C24.Alignment
public import C24.Rect
public import C24.Integral
public import C24.Rigidity
public import C24.Witness

@[expose] public section

/-! Erich Friedman, Math Magic, May 2005, cube table, row 2 column 4.
The outer dimensions are real. Every tile has its own Euclidean isometry. -/

namespace C24

/-- The three orderings of the unique optimal dimensions. -/
def OptimalSides (d : V) : Prop :=
  d = ![11,12,12] ∨ d = ![12,11,12] ∨ d = ![12,12,11]

/-- Reduction through alignment and integrality, with neither as an input. -/
theorem rigid {k : ℕ} {d : V} (h : EuclideanFeasible k d) (hle : k ≤ 16) :
    k = 16 ∧ OptimalSides d := by
  obtain ⟨hk, q, ht⟩ := euclidean_iff.mp h
  obtain ⟨p, hp⟩ := toAligned ht (alignment ht)
  obtain ⟨D, P, g, hd, _⟩ := toGrid hp
  obtain ⟨he, hD⟩ := gridRigid g hk hle
  refine ⟨he, ?_⟩
  have eq3 {x y z : ℝ} (hx : d 0 = x) (hy : d 1 = y) (hz : d 2 = z) :
      d = ![x,y,z] := by
    funext a
    fin_cases a
    · exact hx
    · exact hy
    · exact hz
  rcases hD with ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
  · left
    apply eq3 <;> norm_num [hd, h₀, h₁, h₂]
  · right; left
    apply eq3 <;> norm_num [hd, h₀, h₁, h₂]
  · right; right
    apply eq3 <;> norm_num [hd, h₀, h₁, h₂]

theorem lower_bound {k : ℕ} {d : V} (h : EuclideanFeasible k d) : 16 ≤ k := by
  by_contra! hlt
  exact hlt.ne (rigid h hlt.le).1

theorem optimal_dimensions (d : V) : EuclideanFeasible 16 d ↔ OptimalSides d := by
  refine ⟨fun h => (rigid h le_rfl).2, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact euclidean_iff.mpr witness
  · apply euclidean_iff.mpr
    convert permutedWitness (Equiv.swap 0 1) using 1
    ext a
    fin_cases a <;> rfl
  · apply euclidean_iff.mpr
    convert permutedWitness (Equiv.swap 0 2) using 1
    ext a
    fin_cases a <;> rfl

end C24
