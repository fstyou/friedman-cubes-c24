module

public import C24.Base

@[expose] public section

/-! Convert signed coordinate frames into lower corners in the ambient frame. -/
namespace C24

private theorem signedPerm (q : Pose) (ha : ∀ a, Axial (row q a)) :
    ∃ e : A ≃ A, ∀ a, (∀ x : V, q.T x a = x (e a)) ∨
      (∀ x : V, q.T x a = -x (e a)) := by
  unfold Axial at ha
  obtain ⟨f, hf⟩ := Classical.skolem.mp ha
  simp only [row_apply] at hf
  -- An omitted coordinate would give a nonzero vector in the kernel.
  have hs : Function.Surjective f := by
    intro b
    by_contra hb
    let x : V := fun a => if a = b then 1 else 0
    have hz : q.T x = q.T 0 := by
      rw [map_zero]
      funext a
      have hn : f a ≠ b := fun h => hb ⟨a, h⟩
      rcases hf a with h | h <;> simp [h, x, hn]
    have := congrFun (q.T.injective hz) b
    simp [x] at this
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, hf⟩

private theorem cube_eq_rect (q : Pose) (s : ℕ) (ha : ∀ a, Axial (row q a)) :
    ∃ p : V, cube q s = rect p s := by
  obtain ⟨e, he⟩ := signedPerm q ha
  have hl : ∀ a, ∃ l : ℝ, ∀ x : V,
      (q.p a ≤ q.T x a ∧ q.T x a ≤ q.p a + s) ↔
      (l ≤ x (e a) ∧ x (e a) ≤ l + s) := by
    intro a
    rcases he a with h | h
    · exact ⟨q.p a, fun x => by rw [h]⟩
    · refine ⟨-q.p a - s, fun x => ?_⟩
      rw [h]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  obtain ⟨l, hl⟩ := Classical.skolem.mp hl
  refine ⟨fun b => l (e.symm b), ?_⟩
  ext x
  simp only [cube, rect, Set.mem_ofPred_eq]
  apply e.forall_congr
  intro a
  rw [e.symm_apply_apply]
  exact hl a x

private theorem strict_mem_interior_rect {p x : V} {s : ℕ}
    (h : ∀ a, p a < x a ∧ x a < p a + s) : x ∈ interior (rect p s) := by
  let U (a : A) := {y : V | p a < y a ∧ y a < p a + s}
  have ho : IsOpen (⋂ a, U a) := by
    apply isOpen_iInter_of_finite
    intro a
    exact (isOpen_lt continuous_const (continuous_apply a)).inter
      (isOpen_lt (continuous_apply a) continuous_const)
  have hs : (⋂ a, U a) ⊆ rect p s := by
    intro y hy a
    obtain ⟨h₁, h₂⟩ := Set.mem_iInter.mp hy a
    exact ⟨h₁.le, h₂.le⟩
  exact interior_maximal hs ho (Set.mem_iInter.mpr h)

theorem toAligned {k : ℕ} {d : V} {q : Tile k → Pose} (h : Tiling d q)
    (ha : ∀ i a, Axial (row (q i) a)) : ∃ p : Tile k → V, Aligned d p := by
  obtain ⟨p, hp⟩ := Classical.skolem.mp (fun i => cube_eq_rect (q i) (side i) (ha i))
  refine ⟨p, h.pos, ?_, ?_⟩
  · intro x
    simpa only [hp] using h.cover x
  · intro i j x hi hj
    apply h.sep i j x
    · rw [hp]
      exact strict_mem_interior_rect hi
    · rw [hp]
      exact strict_mem_interior_rect hj

end C24
