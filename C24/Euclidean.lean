module

public import C24.Base
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.MazurUlam

@[expose] public section

/-! Formulation with arbitrary ambient Euclidean isometries for the individual cubes. -/

namespace C24

abbrev E := EuclideanSpace ℝ A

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

noncomputable section

private abbrev coords : E ≃L[ℝ] V := EuclideanSpace.equiv A ℝ

private theorem inner_coords (x y : E) :
    inner ℝ x y = ∑ a, coords x a * coords y a := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  rfl

/-- The inverse placement gives the local coordinates of a point of the ambient space. -/
private def Matches (f : E ≃ᵢ E) (q : Pose) : Prop :=
  ∀ x, coords (f.symm x) = q.T (coords x) - q.p

private theorem pose_of_isometry (f : E ≃ᵢ E) : ∃ q, Matches f q := by
  -- Mazur–Ulam applied to the inverse makes the placement linear after recentering.
  let L := f.symm.toRealLinearIsometryEquiv
  let T := (coords.symm.toLinearEquiv.trans L.toLinearEquiv).trans coords.toLinearEquiv
  have orth : ∀ x y : V, ∑ a, T x a * T y a = ∑ a, x a * y a := by
    intro x y
    have h := L.inner_map_map (coords.symm x) (coords.symm y)
    rw [inner_coords, inner_coords, coords.apply_symm_apply, coords.apply_symm_apply] at h
    exact h
  refine ⟨⟨T, orth, -coords (f.symm 0)⟩, ?_⟩
  intro x
  change coords (f.symm x) = coords (L (coords.symm (coords x))) - -coords (f.symm 0)
  rw [coords.symm_apply_apply, IsometryEquiv.toRealLinearIsometryEquiv_apply, map_sub,
    sub_neg_eq_add, sub_add_cancel]

private theorem isometry_of_pose (q : Pose) : ∃ f, Matches f q := by
  let T := (coords.toLinearEquiv.trans q.T).trans coords.symm.toLinearEquiv
  have hT : ∀ x y : E, inner ℝ (T x) (T y) = inner ℝ x y := by
    intro x y
    rw [inner_coords, inner_coords]
    exact q.orth (coords x) (coords y)
  let L := T.isometryOfInner hT
  refine ⟨(L.toIsometryEquiv.trans (IsometryEquiv.addRight (-coords.symm q.p))).symm, ?_⟩
  intro x
  change coords (coords.symm (q.T (coords x)) + -coords.symm q.p) = _
  rw [← sub_eq_add_neg, map_sub, coords.apply_symm_apply, coords.apply_symm_apply]

private theorem Matches.image {f : E ≃ᵢ E} {q : Pose} (h : Matches f q) (s : ℕ) :
    f '' eBox (fun _ => (s : ℝ)) = coords.toHomeomorph ⁻¹' cube q s := by
  ext x
  refine (Set.mem_image_equiv (f := f.toEquiv)).trans ?_
  change (∀ a, 0 ≤ coords (f.symm x) a ∧ coords (f.symm x) a ≤ (s : ℝ)) ↔
    ∀ a, q.p a ≤ q.T (coords x) a ∧ q.T (coords x) a ≤ q.p a + (s : ℝ)
  rw [h x]
  simp only [Pi.sub_apply, sub_nonneg, sub_le_iff_le_add, add_comm (s : ℝ)]

private theorem Matches.interior_iff {f : E ≃ᵢ E} {q : Pose} (h : Matches f q) (s : ℕ)
    (x : E) : x ∈ interior (f '' eBox (fun _ => (s : ℝ))) ↔
      coords x ∈ interior (cube q s) := by
  rw [h.image, ← Homeomorph.preimage_interior]
  rfl

/-- The coordinate description allows exactly the same tilings as arbitrary Euclidean
isometries. The coordinate homeomorphism transports interiors in both directions. -/
theorem euclidean_iff {k : ℕ} {d : V} : EuclideanFeasible k d ↔ Feasible k d := by
  constructor
  · rintro ⟨hk, hd, f, cover, sep⟩
    choose q h using fun i => pose_of_isometry (f i)
    refine ⟨hk, q, hd, ?_, ?_⟩
    · intro v
      obtain ⟨x, rfl⟩ := coords.surjective v
      have hx := (Set.ext_iff.mp cover x).symm
      simp only [Set.mem_iUnion, fun i => (h i).image (side i), Set.mem_preimage] at hx
      exact hx
    · intro i j v hi hj
      obtain ⟨x, rfl⟩ := coords.surjective v
      by_contra hij
      exact Set.disjoint_left.mp (sep hij) (((h i).interior_iff _ x).mpr hi)
        (((h j).interior_iff _ x).mpr hj)
  · rintro ⟨hk, q, t⟩
    choose f h using fun i => isometry_of_pose (q i)
    refine ⟨hk, t.pos, f, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, fun i => (h i).image (side i), Set.mem_preimage]
      exact (t.cover (coords x)).symm
    · intro i j hij
      refine Set.disjoint_left.mpr ?_
      intro x hi hj
      exact hij (t.sep i j (coords x) (((h i).interior_iff _ x).mp hi)
        (((h j).interior_iff _ x).mp hj))

end

end C24
