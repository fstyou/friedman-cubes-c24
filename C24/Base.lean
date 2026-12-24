module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum.DivMod

@[expose] public section

/-! Real closed cubes, with a separate coordinate frame for every tile. -/
namespace C24

abbrev A := Fin 3
abbrev V := A → ℝ
abbrev N := A → ℕ
abbrev Tile (k : ℕ) := A × Fin k
def side {k : ℕ} (i : Tile k) : ℕ := i.1.val + 2
theorem side_pos {k : ℕ} (i : Tile k) : 0 < side i := by unfold side; omega

structure Pose where
  T : V ≃ₗ[ℝ] V
  orth : ∀ x y : V, ∑ a, T x a * T y a = ∑ a, x a * y a
  p : V

def box (d : V) : Set V := {x | ∀ a, 0 ≤ x a ∧ x a ≤ d a}
def cube (q : Pose) (s : ℕ) : Set V :=
  {x | ∀ a, q.p a ≤ q.T x a ∧ q.T x a ≤ q.p a + (s : ℝ)}

structure Tiling {k : ℕ} (d : V) (q : Tile k → Pose) : Prop where
  pos : ∀ a, 0 < d a
  cover : ∀ x, x ∈ box d ↔ ∃ i, x ∈ cube (q i) (side i)
  sep : ∀ i j x, x ∈ interior (cube (q i) (side i)) →
    x ∈ interior (cube (q j) (side j)) → i = j

def Feasible (k : ℕ) (d : V) : Prop := 0 < k ∧ ∃ q : Tile k → Pose, Tiling d q

def rect (p : V) (s : ℕ) : Set V := {x | ∀ a, p a ≤ x a ∧ x a ≤ p a + (s : ℝ)}

structure Aligned {k : ℕ} (d : V) (p : Tile k → V) : Prop where
  pos : ∀ a, 0 < d a
  cover : ∀ x, x ∈ box d ↔ ∃ i, x ∈ rect (p i) (side i)
  sep : ∀ i j (x : V), (∀ a, p i a < x a ∧ x a < p i a + (side i : ℝ)) →
    (∀ a, p j a < x a ∧ x a < p j a + (side j : ℝ)) → i = j

def Hits (p s t : ℕ) : Prop := p ≤ t ∧ t < p + s

structure Grid {k : ℕ} (d : N) (p : Tile k → N) : Prop where
  fits : ∀ i a, p i a + side i ≤ d a
  cover : ∀ x : N, (∀ a, x a < d a) → ∃! i, ∀ a, Hits (p i a) (side i) (x a)

def Axial (f : V →ₗ[ℝ] ℝ) : Prop :=
    ∃ b : A, (∀ x : V, f x = x b) ∨ (∀ x : V, f x = -x b)

def row (q : Pose) (a : A) : V →ₗ[ℝ] ℝ :=
  (LinearMap.proj a).comp q.T.toLinearMap
@[simp] theorem row_apply (q : Pose) (a : A) (x : V) : row q a x = q.T x a := rfl

end C24
