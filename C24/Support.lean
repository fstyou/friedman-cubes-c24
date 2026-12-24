module

public import C24.Base

@[expose] public section

/-! Supporting faces, without assuming any alignment. -/
namespace C24
open Set Filter Topology

theorem closedCube (q : Pose) (s : ℕ) : IsClosed (cube q s) := by
  unfold cube
  rw [ofPred_forall]
  apply isClosed_iInter
  intro a
  have hc : Continuous (fun x => q.T x a) :=
    (row q a).continuous_of_finiteDimensional
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem strictInterior (q : Pose) (s : ℕ) (x : V)
    (h : ∀ a, q.p a < q.T x a ∧ q.T x a < q.p a + s) :
    x ∈ interior (cube q s) := by
  let W : Set V := {y | ∀ a, q.p a < q.T y a ∧ q.T y a < q.p a + s}
  have ho : IsOpen W := by
    dsimp [W]
    rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro a
    have hc : Continuous (fun y => q.T y a) :=
      (row q a).continuous_of_finiteDimensional
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds h)
    fun y hy a => ⟨(hy a).1.le, (hy a).2.le⟩)

/-- Any open neighborhood of a point of a closed cube meets its interior. -/
theorem meetsInterior {q : Pose} {s : ℕ} (hs : 0 < s) {x : V}
    (hx : x ∈ cube q s) {W : Set V} (ho : IsOpen W) (hw : x ∈ W) :
    ∃ y ∈ W, y ∈ interior (cube q s) := by
  let z := q.T.symm (fun a => q.p a + s / (2 : ℝ))
  let L : ℝ → V := fun r => (1-r) • x + r • z
  have hc : Continuous L := by unfold L; fun_prop
  have hl : L 0 ∈ W := by simpa [L] using hw
  have hu : ∀ᶠ r in 𝓝[>] (0 : ℝ), L r ∈ W :=
    nhdsWithin_le_nhds (hc.continuousAt (ho.mem_nhds hl))
  have ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, h₁, h₀⟩ := (hu.and (ht.and hp)).exists
  refine ⟨L r, hr, strictInterior _ _ _ ?_⟩
  intro a
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hmid : q.T z a = q.p a + s / (2 : ℝ) := by simp [z]
  have he : q.T (L r) a = (1-r) * q.T x a + r * (q.p a + s / (2 : ℝ)) := by
    simp [L, hmid]
  rw [he]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (hx a).1 (sub_nonneg.mpr h₁.le),
      mul_pos h₀ hs']
  · nlinarith [mul_le_mul_of_nonneg_left (hx a).2 (sub_nonneg.mpr h₁.le),
      mul_pos h₀ hs']

/-- A row proportional to f provides a whole relatively open top patch. -/
theorem supportPatch (q : Pose) (s : ℕ) (hs : 0 < s) (f : V →ₗ[ℝ] ℝ)
    (a : A) (r : ℝ) (hr : ∀ x, q.T x a = r * f x) :
    ∃ t : ℝ, (∀ y ∈ cube q s, f y ≤ t) ∧
      ∃ U : Set V, IsOpen U ∧ (∃ x ∈ U, f x = t) ∧
        ∀ x ∈ U, f x = t → x ∈ cube q s := by
  have rn : r ≠ 0 := by
    intro e
    have ht := hr (q.T.symm (fun _ => 1))
    simp [e] at ht
  let u := if 0 < r then q.p a + s else q.p a
  let w : V := fun b => if b = a then u else q.p b + s / (2 : ℝ)
  let z := q.T.symm w
  have hz : q.T z = w := q.T.apply_symm_apply _
  have hza : q.T z a = u := by rw [hz]; simp [w]
  let U : Set V := {x | ∀ b : A, b ≠ a → q.p b < q.T x b ∧ q.T x b < q.p b + s}
  have ho : IsOpen U := by
    dsimp [U]
    rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro b
    rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro _
    have hc : Continuous (fun x => q.T x b) :=
      (row q b).continuous_of_finiteDimensional
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  refine ⟨f z, ?_, U, ho, ⟨z, ?_, rfl⟩, ?_⟩
  · intro y hy
    rcases lt_or_gt_of_ne rn with hn | hp
    · have hb := (hy a).1
      have he : q.T z a = q.p a := by simpa [u, not_lt.mpr hn.le] using hza
      rw [← he, hr, hr] at hb
      by_contra! hlt
      exact (not_lt_of_ge hb) (mul_lt_mul_of_neg_left hlt hn)
    · have hb := (hy a).2
      have he : q.T z a = q.p a + s := by simpa [u, hp] using hza
      rw [← he, hr, hr] at hb
      exact le_of_mul_le_mul_left hb hp
  · intro b hb
    rw [hz]
    have h : (0 : ℝ) < s := by exact_mod_cast hs
    simp only [w, ite_eq_right hb]
    constructor <;> linarith
  · intro x hx he b
    by_cases hb : b = a
    · subst b
      rw [hr, he, ← hr, hza]
      dsimp [u]
      split <;> constructor <;> simp
    · exact ⟨(hx b hb).1.le, (hx b hb).2.le⟩

end C24
