module

public import C24.Results

@[expose] public section

namespace C24

/-- Every side is at least eleven. Equality forces both other sides to be multiples of three. -/
theorem side_constraints {k : ℕ} {d : V} (h : EuclideanFeasible k d) :
    ∀ a : A, 11 ≤ d a ∧
      (d a = 11 → ∀ b : A, a ≠ b → ∃ m : ℕ, d b = 3 * (m : ℝ)) := by
  obtain ⟨hk, q, ht⟩ := euclidean_iff.mp h
  obtain ⟨p, hp⟩ := toAligned ht (alignment ht)
  obtain ⟨D, P, g, hd, _⟩ := toGrid hp
  have pos (a : A) : 0 < D a := by
    have hpos := ht.pos a
    rw [hd] at hpos
    exact_mod_cast hpos
  have axes (a b : A) (hab : a ≠ b) : 11 ≤ D a ∧ (D a = 11 → 3 ∣ D b) := by
    have third : ∀ i j : A, i ≠ j → ∃ l : A, i ≠ l ∧ l ≠ j := by decide
    obtain ⟨c, ac, cb⟩ := third a b hab
    exact (statsBounds (gridStats g a c b ac hab cb).some hk (pos c) (pos b)).2
  simp only [hd]
  intro a
  constructor
  · have other : ∀ i : A, ∃ j : A, i ≠ j := by decide
    obtain ⟨b, ab⟩ := other a
    exact_mod_cast (axes a b ab).1
  · intro ha b hab
    obtain ⟨m, hm⟩ := (axes a b hab).2 (by exact_mod_cast ha)
    exact ⟨m, by exact_mod_cast hm⟩

/-- Attainment, minimality and classification of the optimal box dimensions. -/
theorem friedman_c24 :
    IsLeast {k : ℕ | ∃ d : V, EuclideanFeasible k d} 16 ∧
    ∀ d : V, EuclideanFeasible 16 d ↔
      d = ![11,12,12] ∨ d = ![12,11,12] ∨ d = ![12,12,11] := by
  refine ⟨⟨⟨_, euclidean_iff.mpr witness⟩, ?_⟩, optimal_dimensions⟩
  rintro k ⟨d, h⟩
  exact lower_bound h

/-- The least positive common multiplicity for sides 2 through 4. -/
noncomputable def c24 : ℕ := sInf {k : ℕ | ∃ d : V, EuclideanFeasible k d}

theorem c24_eq : c24 = 16 := friedman_c24.1.csInf_eq

end C24
