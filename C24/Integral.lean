module

public import C24.Base

@[expose] public section

/-! Integrality of all face coordinates in a finite axis-aligned tiling. -/

namespace C24

variable {k : ℕ} {d : V} {p : Tile k → V}

private theorem rectBounds (h : Aligned d p) (i : Tile k) (a : A) :
    0 ≤ p i a ∧ p i a + (side i : ℝ) ≤ d a := by
  have hlo : p i ∈ box d := (h.cover _).mpr ⟨i, fun _ => ⟨le_rfl, by simp⟩⟩
  have hhi : (fun b => p i b + (side i : ℝ)) ∈ box d :=
    (h.cover _).mpr ⟨i, fun _ => ⟨by simp, le_rfl⟩⟩
  exact ⟨(hlo a).1, (hhi a).2⟩

/-- Choose a point immediately below a positive coordinate, skipping no endpoint. -/
private theorem gapBelow (f : Tile k → ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ u, 0 < u ∧ u < t ∧ ∀ j, u ≤ f j → t ≤ f j := by
  classical
  let s := insert (0 : ℝ) ((Finset.univ.image f).filter (· < t))
  have hz : 0 ∈ s := Finset.mem_insert_self _ _
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image id ⟨0, hz⟩
  have hmt : m < t := by
    rcases Finset.mem_insert.mp hm with h0 | h'
    · exact h0 ▸ ht
    · exact (Finset.mem_filter.mp h').2
  obtain ⟨u, hmu, hut⟩ := exists_between hmt
  refine ⟨u, lt_of_le_of_lt (hmax 0 hz) hmu, hut, ?_⟩
  intro j hj
  by_contra! hlt
  have hmem : f j ∈ s := Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), hlt⟩)
  exact (not_lt_of_ge (hmax (f j) hmem)) (hmu.trans_le hj)

private theorem overlapEq (h : Aligned d p) (i j : Tile k)
    (hover : ∀ b, p i b < p j b + (side j : ℝ) ∧ p j b < p i b + (side i : ℝ)) :
    i = j := by
  have hi : 0 < (side i : ℝ) := by exact_mod_cast side_pos i
  have hj : 0 < (side j : ℝ) := by exact_mod_cast side_pos j
  have hex (b : A) := exists_between
    (show max (p i b) (p j b) < min (p i b + (side i : ℝ)) (p j b + (side j : ℝ)) from
      lt_min_iff.mpr ⟨max_lt_iff.mpr ⟨lt_add_of_pos_right _ hi, (hover b).2⟩,
        max_lt_iff.mpr ⟨(hover b).1, lt_add_of_pos_right _ hj⟩⟩)
  choose x hx hy using hex
  exact h.sep i j x
    (fun b => ⟨(max_lt_iff.mp (hx b)).1, (lt_min_iff.mp (hy b)).1⟩)
    (fun b => ⟨(max_lt_iff.mp (hx b)).2, (lt_min_iff.mp (hy b)).2⟩)

/-- Just below the center of a lower face, a tile must end exactly at the face.
The sampled point may lie on a transverse boundary of the adjoining tile. -/
private theorem predecessor (h : Aligned d p) (i : Tile k) (a : A) (ht : 0 < p i a) :
    ∃ j, p i a = p j a + (side j : ℝ) := by
  obtain ⟨u, hu, hut, hgap⟩ := gapBelow (fun j => p j a + (side j : ℝ)) ht
  have hs : 0 < (side i : ℝ) := by exact_mod_cast side_pos i
  let x : V := fun b => if b = a then u else p i b + (side i : ℝ) / 2
  have hxa : x a = u := ite_eq_left rfl
  have hxb (b : A) (hb : b ≠ a) : p i b < x b ∧ x b < p i b + (side i : ℝ) := by
    simp only [x, ite_eq_right hb]
    constructor <;> linarith
  have hx : x ∈ box d := by
    intro b
    by_cases hb : b = a
    · subst b
      rw [hxa]
      exact ⟨hu.le, by linarith [(rectBounds h i a).2]⟩
    · exact ⟨(rectBounds h i b).1.trans (hxb b hb).1.le,
        (hxb b hb).2.le.trans (rectBounds h i b).2⟩
  obtain ⟨j, hj⟩ := (h.cover x).mp hx
  have hja := hj a
  rw [hxa] at hja
  refine ⟨j, le_antisymm (hgap j hja.2) ?_⟩
  by_contra! hlt
  have hji : p j a < p i a := hja.1.trans_lt hut
  have heq : i = j := by
    apply overlapEq h
    intro b
    by_cases hb : b = a
    · subst b
      exact ⟨hlt, hji.trans (lt_add_of_pos_right _ hs)⟩
    · exact ⟨(hxb b hb).1.trans_le (hj b).2, (hj b).1.trans_lt (hxb b hb).2⟩
  exact hji.ne (congrArg (fun l => p l a) heq.symm)

private theorem lowerIntegral (h : Aligned d p) (i : Tile k) (a : A) :
    ∃ n : ℕ, p i a = (n : ℝ) := by
  classical
  by_contra hbad
  let s := Finset.univ.filter (fun j => ¬∃ n : ℕ, p j a = (n : ℝ))
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
  obtain ⟨m, hm, hmin⟩ := s.exists_min_image (fun j => p j a) ⟨i, hi⟩
  have hnot := (Finset.mem_filter.mp hm).2
  have ht : 0 < p m a := lt_of_le_of_ne (rectBounds h m a).1 (by
    intro heq
    exact hnot ⟨0, by simpa using heq.symm⟩)
  obtain ⟨j, hj⟩ := predecessor h m a ht
  have hjm : p j a < p m a := by
    rw [hj]
    exact lt_add_of_pos_right _ (by exact_mod_cast side_pos j)
  have hmem : j ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨n, hn⟩
    exact hnot ⟨n + side j, by rw [hj, hn, Nat.cast_add]⟩
  exact (not_lt_of_ge (hmin j hmem)) hjm

private theorem hitOfCenter {u s t : ℕ}
    (h : (u : ℝ) ≤ (t : ℝ) + 1 / 2 ∧ (t : ℝ) + 1 / 2 ≤ (u : ℝ) + (s : ℝ)) :
    Hits u s t := by
  constructor
  · apply Nat.lt_succ_iff.mp
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_succ]
    linarith [h.1]
  · apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_add]
    linarith [h.2]

private theorem centerOfHit {u s t : ℕ} (h : Hits u s t) :
    (u : ℝ) < (t : ℝ) + 1 / 2 ∧ (t : ℝ) + 1 / 2 < (u : ℝ) + (s : ℝ) := by
  have hlo := (Nat.cast_le (α := ℝ)).mpr h.1
  have hhi := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt h.2)
  rw [Nat.cast_succ, Nat.cast_add] at hhi
  constructor <;> linarith

/-- Integer face coordinates induce a partition by unit cells, witnessed by their centers. -/
private theorem gridOfCasts (h : Aligned d p) {D : N} {P : Tile k → N}
    (hD : ∀ a, d a = (D a : ℝ)) (hP : ∀ i a, p i a = (P i a : ℝ)) : Grid D P where
  fits i a := by
    have hfit := (rectBounds h i a).2
    rw [hP, hD] at hfit
    exact_mod_cast hfit
  cover x hx := by
    let y : V := fun a => (x a : ℝ) + 1 / 2
    have hy : y ∈ box d := by
      intro a
      have hlt := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt (hx a))
      rw [Nat.cast_succ] at hlt
      rw [hD]
      dsimp only [y]
      exact ⟨by positivity, by linarith⟩
    obtain ⟨i, hi⟩ := (h.cover y).mp hy
    have hix (a : A) : Hits (P i a) (side i) (x a) := by
      have hia := hi a
      rw [hP] at hia
      exact hitOfCenter hia
    refine ⟨i, hix, ?_⟩
    intro j hj
    apply h.sep j i y
    · intro a
      rw [hP]
      exact centerOfHit (hj a)
    · intro a
      rw [hP]
      exact centerOfHit (hix a)

/-- Axis alignment alone forces both the outer lengths and every tile origin onto the grid. -/
theorem toGrid {k : ℕ} {d : V} {p : Tile k → V} (h : Aligned d p) :
    ∃ (D : N) (P : Tile k → N), Grid D P ∧ (∀ a, d a = (D a : ℝ)) ∧
      ∀ i a, p i a = (P i a : ℝ) := by
  choose P hP using lowerIntegral h
  obtain ⟨i, hi⟩ := (h.cover d).mp (fun a => ⟨(h.pos a).le, le_rfl⟩)
  let D : N := fun a => P i a + side i
  have hD (a : A) : d a = (D a : ℝ) := by
    rw [le_antisymm (hi a).2 (rectBounds h i a).2, hP]
    exact (Nat.cast_add _ _).symm
  exact ⟨D, P, gridOfCasts h hD hP, hD, hP⟩

end C24
