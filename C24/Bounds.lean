module

public import C24.Stats

@[expose] public section

namespace C24
open Finset

/-- Summing the lengths of all columns counts each cube by its volume. -/
private theorem volume {k D B C : ℕ} (h : Stats k D B C) : D * B * C = 99*k := by
  calc
    D * B * C = ∑ _y ∈ range B, ∑ _z ∈ range C, D := by
      simp only [sum_const, card_range, smul_eq_mul]
      ring
    _ = ∑ y ∈ range B, ∑ z ∈ range C,
          (2*h.n2 y z + 3*h.n3 y z + 4*h.n4 y z) := by
      refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
      exact (h.line y (mem_range.mp hy) z (mem_range.mp hz)).symm
    _ = 99*k := by
      simp only [sum_add_distrib, ← mul_sum, h.total2, h.total3, h.total4]
      ring

/-- An odd column has at least one segment of length three. Equality in
the resulting area bound forces the same minimum in each row. -/
private theorem oddColumn {k D B C : ℕ} (h : Stats k D B C) (hB : 0 < B)
    (hC : 0 < C) (ho : D % 2 = 1) : 11 ≤ D ∧ (D = 11 → 3 ∣ C) := by
  have rows : ∀ y ∈ range B, C ≤ ∑ z ∈ range C, h.n3 y z := by
    intro y hy
    calc
      C = ∑ _z ∈ range C, (1 : ℕ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun z hz => ?_
        have := h.line y (mem_range.mp hy) z (mem_range.mp hz)
        omega
  have area := sum_le_sum rows
  rw [sum_const, card_range, smul_eq_mul, h.total3] at area
  have vol := volume h
  rw [Nat.mul_assoc] at vol
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hB hC)
    omega
  · intro hd
    rw [hd] at vol
    have eq : (∑ _y ∈ range B, C) = ∑ y ∈ range B, ∑ z ∈ range C, h.n3 y z := by
      rw [sum_const, card_range, smul_eq_mul, h.total3]
      omega
    rw [(sum_eq_sum_iff_of_le rows).mp eq 0 (mem_range.mpr hB)]
    exact h.row3 0 hB

/-- In every feasible box all sides are at least eleven, even at large
multiplicities. At eleven the transverse side C is a multiple of three. -/
theorem statsBounds {k D B C : ℕ} (s : Stats k D B C) (hk : 0 < k)
    (hB : 0 < B) (hC : 0 < C) :
    D * B * C = 99*k ∧ 11 ≤ D ∧ (D = 11 → 3 ∣ C) := by
  have vs := volume s
  refine ⟨vs, ?_⟩
  by_cases odd : D % 2 = 1
  · exact oddColumn s hB hC odd
  refine ⟨?_, by omega⟩
  by_contra! hsmall
  have vol : 99 * k ≤ 10 * (B*C) := by
    rw [← vs, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases div4 : D % 4 = 0
  · have bound : (∑ y ∈ range B, ∑ z ∈ range C, s.n3 y z) ≤
        ∑ y ∈ range B, ∑ z ∈ range C, 2 * s.n2 y z := by
      refine sum_le_sum fun y hy => sum_le_sum fun z hz => ?_
      have := s.line y (mem_range.mp hy) z (mem_range.mp hz)
      omega
    simp only [← mul_sum, s.total2, s.total3] at bound
    omega
  · have bound : (∑ _ ∈ range B, ∑ _ ∈ range C, (2 : ℕ)) ≤
        ∑ y ∈ range B, ∑ z ∈ range C, (2 * s.n2 y z + s.n3 y z) := by
      refine sum_le_sum fun y hy => sum_le_sum fun z hz => ?_
      have := s.line y (mem_range.mp hy) z (mem_range.mp hz)
      omega
    simp only [sum_const, card_range, smul_eq_mul, sum_add_distrib, ← mul_sum,
      s.total2, s.total3] at bound
    rw [← Nat.mul_assoc] at bound
    omega

end C24
