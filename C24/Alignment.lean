module

public import C24.Support
public import C24.Generic

@[expose] public section

/-! Follow the direction of one tile normal to an extreme parallel face.
The argument uses only finite closed covers and disjoint open interiors. -/
namespace C24
open Set Filter Topology

private def unitVec (a : A) : V := fun b => if b = a then 1 else 0

/-- A coordinate functional proportional to an orthogonal row agrees up to sign. -/
private theorem axial_of_parallel (q : Pose) (a b : A) (v : V) (hv : q.T v = unitVec a)
    (h : ∀ y : V, y b = v b * row q a y) : Axial (row q a) := by
  have he : q.T (unitVec b) a = v b := by
    have := q.orth v (unitVec b)
    rw [hv] at this
    simpa [unitVec] using this
  have hu := h (unitVec b)
  rw [row_apply, he] at hu
  have hvb : v b * v b = 1 := by simpa [unitVec] using hu.symm
  refine ⟨b, ?_⟩
  rcases mul_self_eq_one_iff.mp hvb with hp | hn
  · left
    intro y
    simpa [hp] using (h y).symm
  · right
    intro y
    simpa [hn] using congrArg Neg.neg (h y).symm

/-- Move just beyond a supporting plane without entering a tile
that does not also contain the initial point. -/
private theorem beyond {k : ℕ} {d : V} {q : Tile k → Pose} (h : Tiling d q)
    (f : V →ₗ[ℝ] ℝ) (v : V) (hv : f v = 1) (x : V)
    (hx : ∀ a, 0 < x a ∧ x a < d a) :
    ∃ j, x ∈ cube (q j) (side j) ∧ ∃ y ∈ cube (q j) (side j), f x < f y := by
  let J := {j : Tile k // x ∉ cube (q j) (side j)}
  let U : Set V := ⋂ j : J, (cube (q j.val) (side j.val))ᶜ
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ => (closedCube _ _).isOpen_compl
  have hu : x ∈ U := mem_iInter.mpr fun j => j.property
  let W : Set V := {z | ∀ a, 0 < z a ∧ z a < d a}
  have hw : IsOpen W := by
    dsimp [W]
    rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro a
    exact (isOpen_lt continuous_const (continuous_apply a)).inter
      (isOpen_lt (continuous_apply a) continuous_const)
  have hc : Continuous (fun r : ℝ => x + r • v) := by fun_prop
  have he : ∀ᶠ r : ℝ in 𝓝 0, x + r • v ∈ U ∩ W :=
    ((ho.inter hw).preimage hc).mem_nhds (by simpa using And.intro hu (show x ∈ W from hx))
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrU, hrW⟩ := (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨j, hj⟩ := (h.cover (x + r • v)).mp (fun a => ⟨(hrW a).1.le, (hrW a).2.le⟩)
  refine ⟨j, ?_, _, hj, by simp [hv, hr]⟩
  by_contra hn
  exact (mem_iInter.mp hrU (⟨j, hn⟩ : J)) hj

private abbrev Plane (k : ℕ) := Option (Tile k) × A × Bool
private def form {k : ℕ} (q : Tile k → Pose) : Plane k → V →ₗ[ℝ] ℝ
  | (none, a, _) => LinearMap.proj a
  | (some j, a, _) => row (q j) a
private noncomputable def level {k : ℕ} (d : V) (q : Tile k → Pose) : Plane k → ℝ
  | (none, a, up) => if up then d a else 0
  | (some j, a, up) => if up then (q j).p a + side j else (q j).p a

/-- Every local coordinate of every tile is a signed ambient coordinate. -/
theorem alignment {k : ℕ} {d : V} {q : Tile k → Pose} (h : Tiling d q)
    (i₀ : Tile k) (a₀ : A) : Axial (row (q i₀) a₀) := by
  classical
  let f := row (q i₀) a₀
  let v := (q i₀).T.symm (unitVec a₀)
  have ht : (q i₀).T v = unitVec a₀ := (q i₀).T.apply_symm_apply _
  have hv : f v = 1 := by simp [f, ht, unitVec]
  let J := {j : Tile k // ∃ (a : A) (r : ℝ), ∀ y, (q j).T y a = r * f y}
  let start : J := ⟨i₀, a₀, 1, by intro y; simp [f]⟩
  have patches (j : J) : ∃ t : ℝ, (∀ y ∈ cube (q j.val) (side j.val), f y ≤ t) ∧
      ∃ U : Set V, IsOpen U ∧ (∃ x ∈ U, f x = t) ∧
        ∀ x ∈ U, f x = t → x ∈ cube (q j.val) (side j.val) := by
    obtain ⟨a, r, hr⟩ := j.property
    exact supportPatch _ _ (side_pos _) f a r hr
  choose t prop using patches
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image t ⟨start, Finset.mem_univ _⟩
  obtain ⟨U, ho, hne, hface⟩ := (prop i).2
  obtain ⟨x, hx, he, hplanes⟩ :=
    genericPoint f v hv (t i) U ho hne (form q) (level d q)
  have hi := hface x hx he
  have hbox := (h.cover x).mpr ⟨i.val, hi⟩
  by_contra hna
  have hstrict : ∀ b, 0 < x b ∧ x b < d b := by
    intro b
    constructor
    · exact (hbox b).1.lt_of_ne fun hzero =>
        hna (axial_of_parallel _ _ b v ht (hplanes (none, b, false) hzero.symm))
    · exact (hbox b).2.lt_of_ne fun htop =>
        hna (axial_of_parallel _ _ b v ht (hplanes (none, b, true) htop))
  obtain ⟨j, hj, y, hy, hxy⟩ := beyond h f v hv x hstrict
  have hjn : j ≠ i.val := by
    rintro rfl'
    rw [rfl'] at hy
    exact hxy.not_ge (he.symm ▸ (prop i).1 y hy : f y ≤ f x)
  have hjbd : ∃ a, (q j).T x a = (q j).p a ∨ (q j).T x a = (q j).p a + side j := by
    by_contra! hn
    have hji := strictInterior (q j) (side j) x fun a =>
      ⟨(hj a).1.lt_of_ne (hn a).1.symm, (hj a).2.lt_of_ne (hn a).2⟩
    obtain ⟨z, hzj, hzi⟩ := meetsInterior (side_pos _) hi isOpen_interior hji
    exact hjn (h.sep _ _ z hzj hzi)
  obtain ⟨a, ha⟩ := hjbd
  have par : ∀ z, (q j).T z a = (q j).T v a * f z := by
    rcases ha with hl | hu
    · exact hplanes (some j, a, false) hl
    · exact hplanes (some j, a, true) hu
  let j' : J := ⟨j, a, _, par⟩
  exact hxy.not_ge (((prop j').1 y hy).trans ((hmax j' (Finset.mem_univ _)).trans he.ge))

end C24
