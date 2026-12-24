module

public import C24.Base

@[expose] public section

namespace C24
open Finset

/-- Counts on lines parallel to the dimension D, indexed by transverse cells. -/
structure Stats (k D B C : ℕ) where
  n2 : ℕ → ℕ → ℕ
  n3 : ℕ → ℕ → ℕ
  n4 : ℕ → ℕ → ℕ
  line : ∀ y < B, ∀ z < C, 2*n2 y z + 3*n3 y z + 4*n4 y z = D
  total2 : (∑ y ∈ range B, ∑ z ∈ range C, n2 y z) = 4*k
  total3 : (∑ y ∈ range B, ∑ z ∈ range C, n3 y z) = 9*k
  total4 : (∑ y ∈ range B, ∑ z ∈ range C, n4 y z) = 16*k
  row3 : ∀ y < B, 3 ∣ ∑ z ∈ range C, n3 y z

end C24
