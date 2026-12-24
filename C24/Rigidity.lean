module

public import C24.Bounds
public import C24.Columns

@[expose] public section

/-! The factor eleven singles out an axis without sorting or enumerating boxes. -/
namespace C24

private theorem elevenAxis {k D B C : ℕ} (hD : 11 ≤ D) (hk' : k ≤ 16)
    (hd : 11 ∣ D) (hv : D * B * C = 99*k)
    (hB : 11 ≤ B) (hC : 11 ≤ C)
    (h3B : D = 11 → 3 ∣ B) (h3C : D = 11 → 3 ∣ C) :
    k = 16 ∧ D = 11 ∧ B = 12 ∧ C = 12 := by
  rw [Nat.mul_assoc] at hv
  have he : D = 11 := by
    by_contra hne
    have h22 : 22 ≤ D := by omega
    have area : B * C ≤ 72 := by
      have := Nat.mul_le_mul_right (B * C) h22
      omega
    have := Nat.mul_le_mul hB hC
    omega
  have h12b : 12 ≤ B := by have := h3B he; omega
  have h12c : 12 ≤ C := by have := h3C he; omega
  rw [he] at hv
  have := Nat.mul_le_mul_left B h12c
  have := Nat.mul_le_mul_right C h12b
  have := Nat.mul_le_mul h12b h12c
  omega

theorem gridRigid {k : ℕ} {d : N} {p : Tile k → N} (g : Grid d p)
    (hk : 0 < k) (hk' : k ≤ 16) :
    k = 16 ∧ ((d 0 = 11 ∧ d 1 = 12 ∧ d 2 = 12) ∨
      (d 0 = 12 ∧ d 1 = 11 ∧ d 2 = 12) ∨ (d 0 = 12 ∧ d 1 = 12 ∧ d 2 = 11)) := by
  have pos (a : A) : 0 < d a := by
    let i : Tile k := (0, ⟨0, hk⟩)
    exact (Nat.add_pos_right _ (side_pos i)).trans_le (g.fits i a)
  have H (a b c : A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :=
    statsBounds (gridStats g a b c ab ac bc).some hk (pos b) (pos c)
  obtain ⟨vol, h₀, dz⟩ := H 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨vol', h₁, dx⟩ := H 1 2 0 (by decide) (by decide) (by decide)
  obtain ⟨vol'', h₂, dy⟩ := H 2 0 1 (by decide) (by decide) (by decide)
  have pp : Nat.Prime 11 := by decide
  have dv : 11 ∣ d 0 * d 1 * d 2 := by rw [vol]; exact dvd_mul_of_dvd_left (by decide) _
  rw [pp.dvd_mul, pp.dvd_mul] at dv
  rcases dv with (h | h) | h
  · have dy' := (H 0 2 1 (by decide) (by decide) (by decide)).2.2
    obtain ⟨e, x, y, z⟩ := elevenAxis h₀ hk' h vol h₁ h₂ dy' dz
    exact ⟨e, .inl ⟨x,y,z⟩⟩
  · have dz' := (H 1 0 2 (by decide) (by decide) (by decide)).2.2
    obtain ⟨e, y, z, x⟩ := elevenAxis h₁ hk' h vol' h₂ h₀ dz' dx
    exact ⟨e, .inr (.inl ⟨x,y,z⟩)⟩
  · have dx' := (H 2 1 0 (by decide) (by decide) (by decide)).2.2
    obtain ⟨e, z, x, y⟩ := elevenAxis h₂ hk' h vol'' h₀ h₁ dx' dy
    exact ⟨e, .inr (.inr ⟨x,y,z⟩)⟩

end C24
