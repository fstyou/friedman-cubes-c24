module

public import C24.Stats

@[expose] public section

/-! Double counting incidences between tiles, cells and axis-parallel columns. -/
namespace C24
open Finset

variable {k : ℕ} {d : N} {p : Tile k → N}

/-- Indicator for a single coordinate of a unit cell lying in a tile. -/
private def axisHit (p : Tile k → N) (i : Tile k) (a : A) (x : ℕ) : ℕ :=
  if p i a ≤ x ∧ x < p i a + side i then 1 else 0

private theorem sum_axisHit (g : Grid d p) (i : Tile k) (a : A) :
    (∑ x ∈ range (d a), axisHit p i a x) = side i := by
  have h : {x ∈ range (d a) | p i a ≤ x ∧ x < p i a + side i} =
      Ico (p i a) (p i a + side i) := by
    ext x
    rw [mem_filter, mem_range, mem_Ico]
    exact ⟨And.right, fun hx => ⟨lt_of_lt_of_le hx.2 (g.fits i a), hx⟩⟩
  unfold axisHit
  rw [sum_boole, h, Nat.card_Ico, Nat.add_sub_cancel_left, Nat.cast_id]

private theorem cell_sum (g : Grid d p) (a b c : A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x y z : ℕ} (hx : x < d a) (hy : y < d b) (hz : z < d c) :
    (∑ i, axisHit p i a x * (axisHit p i b y * axisHit p i c z)) = 1 := by
  let q : N := fun u => if u = a then x else if u = b then y else z
  have qa : q a = x := by simp [q]
  have qb : q b = y := by simp [q, hab.symm]
  have qc : q c = z := by simp [q, hac.symm, hbc.symm]
  have axes (P : A → Prop) : (∀ u, P u) ↔ P a ∧ P b ∧ P c := by
    refine ⟨fun h => ⟨h a, h b, h c⟩, ?_⟩
    rintro ⟨ha, hb, hc⟩ u
    have h : ({a, b, c} : Finset A) = univ := eq_univ_of_card _ (by simp [hab, hac, hbc, A])
    have hu := mem_univ u
    rw [← h, mem_insert, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hq : ∀ u, q u < d u := by
    rw [axes, qa, qb, qc]
    exact ⟨hx, hy, hz⟩
  have h := g.cover q hq
  simp only [axes, qa, qb, qc, Hits] at h
  obtain ⟨i, hi, hu⟩ := h
  simp only [axisHit, ite_mul, one_mul, zero_mul, ← ite_and]
  rw [Fintype.sum_eq_single i]
  · exact ite_eq_left hi
  · exact fun j hne => ite_eq_right fun hj => hne (hu j hj)

/-- Number of tiles of size t + 2 whose transverse projection contains (y,z). -/
private def columnCount (p : Tile k → N) (b c t : A) (y z : ℕ) : ℕ :=
  ∑ j : Fin k, axisHit p (t, j) b y * axisHit p (t, j) c z

private theorem line_length (g : Grid d p) (a b c : A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {y z : ℕ} (hy : y < d b) (hz : z < d c) :
    2 * columnCount p b c 0 y z + 3 * columnCount p b c 1 y z +
      4 * columnCount p b c 2 y z = d a := by
  calc
    _ = ∑ i, side i * (axisHit p i b y * axisHit p i c z) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_three]
      simp only [columnCount, mul_sum]
      rfl
    _ = ∑ x ∈ range (d a), ∑ i,
        axisHit p i a x * (axisHit p i b y * axisHit p i c z) := by
      rw [sum_comm (s := range (d a))]
      simp only [← sum_mul, sum_axisHit g]
    _ = ∑ _x ∈ range (d a), 1 := by
      exact sum_congr rfl fun _ hx => cell_sum g a b c hab hac hbc (mem_range.mp hx) hy hz
    _ = d a := by simp

private theorem row_count (g : Grid d p) (b c t : A) (y : ℕ) :
    (∑ z ∈ range (d c), columnCount p b c t y z) =
      (∑ j : Fin k, axisHit p (t, j) b y) * (t.val + 2) := by
  unfold columnCount
  rw [sum_comm, sum_mul]
  simp only [← mul_sum, sum_axisHit g, side]

private theorem total_count (g : Grid d p) (b c t : A) :
    (∑ y ∈ range (d b), ∑ z ∈ range (d c), columnCount p b c t y z) =
      ((t.val + 2) * (t.val + 2)) * k := by
  simp only [row_count g, ← sum_mul]
  rw [sum_comm]
  simp only [sum_axisHit g, side, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Counting a grid along any chosen ordering of the three axes gives the column statistics. -/
theorem gridStats {k : ℕ} {d : N} {p : Tile k → N} (g : Grid d p) (a b c : A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Nonempty (Stats k (d a) (d b) (d c)) := by
  refine ⟨⟨columnCount p b c 0, columnCount p b c 1, columnCount p b c 2,
    fun _ hy _ hz => line_length g a b c hab hac hbc hy hz,
    total_count g b c 0, total_count g b c 1, total_count g b c 2, ?_⟩⟩
  intro y _
  rw [row_count g]
  exact dvd_mul_left _ _

end C24
