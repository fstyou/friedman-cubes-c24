module

public import C24.Base

@[expose] public section

/-! Avoid a finite collection of transverse planes inside a relatively open face. -/
namespace C24

open Filter Topology

/-- A nonproportional functional varies along some line in the chosen level plane. -/
private theorem avoidPlane (f g : V →ₗ[ℝ] ℝ) (v : V) (hv : f v = 1) (t b : ℝ)
    (U : Set V) (hU : IsOpen U) (hne : ∃ x ∈ U, f x = t)
    (hg : ¬ ∀ y, g y = g v * f y) :
    ∃ x ∈ U ∩ {x | g x ≠ b}, f x = t := by
  obtain ⟨x, hx, ht⟩ := hne
  by_cases hb : g x = b
  · obtain ⟨y, hy⟩ := not_forall.mp hg
    let w := y - f y • v
    have hw : f w = 0 := by simp [w, hv]
    have hgw : g w ≠ 0 := by
      simpa [w, sub_eq_zero, mul_comm] using hy
    have hc : Continuous (fun r : ℝ => x + r • w) := by fun_prop
    have hr : ∀ᶠ r : ℝ in 𝓝 0, x + r • w ∈ U :=
      (hU.preimage hc).mem_nhds (by simpa using hx)
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hrpos, hxr⟩ := (hpos.and (hr.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨x + r • w, ⟨hxr, ?_⟩, by simp [ht, hw]⟩
    change g (x + r • w) ≠ b
    simp [hb, hrpos.ne', hgw]
  · exact ⟨x, ⟨hx, hb⟩, ht⟩

/-- Inside the level plane of `f`, choose a point where all incident planes
have defining functionals proportional to `f`. -/
theorem genericPoint {ι : Type} [Fintype ι] (f : V →ₗ[ℝ] ℝ) (v : V) (hv : f v = 1)
    (t : ℝ) (U : Set V) (hU : IsOpen U) (hne : ∃ x ∈ U, f x = t)
    (g : ι → V →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    ∃ x ∈ U, f x = t ∧ ∀ i, g i x = b i → ∀ y, g i y = g i v * f y := by
  classical
  suffices h : ∀ s : Finset ι, ∃ x ∈ U, f x = t ∧
      ∀ i ∈ s, g i x = b i → ∀ y, g i y = g i v * f y by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on generalizing U with
  | empty => simpa using hne
  | @insert i s _ ih =>
    by_cases hi : ∀ y, g i y = g i v * f y
    · obtain ⟨x, hx, ht, hs⟩ := ih U hU hne
      refine ⟨x, hx, ht, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact fun _ => hi
      · exact hs j hjs
    · have ho : IsOpen {x | g i x ≠ b i} :=
        isOpen_ne.preimage (g i).continuous_of_finiteDimensional
      obtain ⟨x, ⟨hx, hxi⟩, ht, hs⟩ := ih _ (hU.inter ho)
        (avoidPlane f (g i) v hv t (b i) U hU hne hi)
      refine ⟨x, hx, ht, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact fun he => (hxi he).elim
      · exact hs j hjs

end C24
