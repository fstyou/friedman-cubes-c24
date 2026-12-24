module

public import C24.Base

@[expose] public section

/-! An explicit tiling at multiplicity sixteen. -/

namespace C24

private noncomputable def translate (p : N) : Pose where
  T := LinearEquiv.refl ℝ V
  orth := by intros; rfl
  p := fun a => (p a : ℝ)

private theorem strict_inside {p : N} {s : ℕ} {x : V}
    (hx : x ∈ interior (cube (translate p) s)) :
    ∀ a, (p a : ℝ) < x a ∧ x a < (p a : ℝ) + s := by
  have eq : cube (translate p) s =
      Set.univ.pi (fun a => Set.Icc (p a : ℝ) ((p a : ℝ) + s)) := by
    ext y
    exact ⟨fun h a _ => h a, fun h a => h a (Set.mem_univ a)⟩
  rw [eq, interior_pi_set Set.finite_univ] at hx
  intro a
  simpa only [interior_Icc, Set.mem_Ioo] using (Set.mem_pi.mp hx a (Set.mem_univ a))

/-- A closed box includes the outer endpoints, so the cell at an upper endpoint
is the last cell inside the box. -/
private theorem cell_of_point {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ d) :
    ∃ n : ℕ, n < d ∧ (n : ℝ) ≤ x ∧ x ≤ n + 1 := by
  rcases hx.2.eq_or_lt with he | hl
  · refine ⟨d - 1, by omega, ?_⟩
    rw [he, Nat.cast_sub hd, Nat.cast_one]
    constructor <;> linarith
  · exact ⟨⌊x⌋₊, (Nat.floor_lt hx.1).mpr hl, Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩

private theorem realize_grid {k : ℕ} {d : N} {p : Tile k → N} (hk : 0 < k)
    (hd : ∀ a, 0 < d a) (g : Grid d p) : Feasible k (fun a => (d a : ℝ)) := by
  refine ⟨hk, fun i => translate (p i), ?_, ?_, ?_⟩
  · intro a
    exact_mod_cast hd a
  · intro x
    constructor
    · intro hx
      choose n hn hl hu using fun a => cell_of_point (hd a) (hx a)
      obtain ⟨i, hi, _⟩ := g.cover n hn
      refine ⟨i, ?_⟩
      intro a
      change (p i a : ℝ) ≤ x a ∧ x a ≤ (p i a : ℝ) + side i
      refine ⟨(Nat.cast_le.mpr (hi a).1).trans (hl a), (hu a).trans ?_⟩
      exact_mod_cast Nat.succ_le_of_lt (hi a).2
    · rintro ⟨i, hi⟩ a
      have h : (p i a : ℝ) ≤ x a ∧ x a ≤ (p i a : ℝ) + side i := hi a
      refine ⟨(Nat.cast_nonneg _).trans h.1, h.2.trans ?_⟩
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr (g.fits i a)
  · intro i j x hi hj
    have cells : ∀ l, x ∈ interior (cube (translate (p l)) (side l)) →
        ∀ a, Hits (p l a) (side l) ⌊x a⌋₊ := by
      intro l h a
      obtain ⟨hl, hu⟩ := strict_inside h a
      refine ⟨Nat.le_floor hl.le, (Nat.floor_lt ((Nat.cast_nonneg _).trans hl.le)).mpr ?_⟩
      rwa [Nat.cast_add]
    have ix := cells i hi
    have jx := cells j hj
    exact (g.cover (fun a => ⌊x a⌋₊)
      (fun a => (ix a).2.trans_le (g.fits i a))).unique ix jx

/-- The first slab takes the side-three cubes. In the other two slabs of
thickness four, omit the first transverse square of each 3 by 3 array.
The resulting 8 by 4 by 4 space takes all the side-two cubes. -/
private def origin (i : Tile 16) : N :=
  let n := i.2.val
  match i.1 with
  | 0 => ![3 + 2 * (n / 4), 2 * (n % 4 / 2), 2 * (n % 2)]
  | 1 => ![0, 3 * (n / 4), 3 * (n % 4)]
  | 2 => ![3 + 4 * (n / 8), 4 * ((n % 8 + 1) / 3), 4 * ((n % 8 + 1) % 3)]

private theorem small (n : Fin 16) (x : N) :
    (∀ a, Hits (origin (0, n) a) (side (0, n)) (x a)) ↔
    3 ≤ x 0 ∧ x 0 < 11 ∧ x 1 < 4 ∧ x 2 < 4 ∧
    n.val = 4 * ((x 0 - 3) / 2) + 2 * (x 1 / 2) + x 2 / 2 := by
  simp [A, Fin.forall_fin_succ, Hits, origin, side]
  omega

private theorem middle (n : Fin 16) (x : N) :
    (∀ a, Hits (origin (1, n) a) (side (1, n)) (x a)) ↔
    x 0 < 3 ∧ x 1 < 12 ∧ x 2 < 12 ∧ n.val = 4 * (x 1 / 3) + x 2 / 3 := by
  simp [A, Fin.forall_fin_succ, Hits, origin, side]
  omega

private theorem large (n : Fin 16) (x : N) :
    (∀ a, Hits (origin (2, n) a) (side (2, n)) (x a)) ↔
    3 ≤ x 0 ∧ x 0 < 11 ∧ x 1 < 12 ∧ x 2 < 12 ∧ (4 ≤ x 1 ∨ 4 ≤ x 2) ∧
    n.val + 1 = 8 * ((x 0 - 3) / 4) + 3 * (x 1 / 4) + x 2 / 4 := by
  simp [A, Fin.forall_fin_succ, Hits, origin, side]
  constructor
  · omega
  · rintro ⟨hx, hx', hy, hz, hor, he⟩
    have hy' : x 1 / 4 ≤ 2 := by omega
    have hz' : x 2 / 4 ≤ 2 := by omega
    have hlo : 1 ≤ 3 * (x 1 / 4) + x 2 / 4 := by omega
    have ha : n.val / 8 = (x 0 - 3) / 4 := by omega
    have hb : (n.val % 8 + 1) / 3 = x 1 / 4 := by omega
    omega

private theorem witness_grid : Grid ![11, 12, 12] origin := by
  constructor
  · rintro ⟨r, n⟩ a
    fin_cases r <;> fin_cases a <;> simp [origin, side] <;> omega
  · intro x hx
    have h₀ : x 0 < 11 := hx 0
    have h₁ : x 1 < 12 := hx 1
    have h₂ : x 2 < 12 := hx 2
    by_cases h : x 0 < 3
    · let n : Fin 16 := ⟨4 * (x 1 / 3) + x 2 / 3, by omega⟩
      refine ⟨(1, n), (middle n x).mpr ⟨h, h₁, h₂, rfl⟩, ?_⟩
      rintro ⟨r, m⟩ hm
      fin_cases r
      · have := (small m x).mp hm
        omega
      · exact Prod.ext rfl (Fin.ext ((middle m x).mp hm).2.2.2)
      · have := (large m x).mp hm
        omega
    by_cases ht : x 1 < 4 ∧ x 2 < 4
    · let n : Fin 16 := ⟨4 * ((x 0 - 3) / 2) + 2 * (x 1 / 2) + x 2 / 2, by omega⟩
      refine ⟨(0, n), (small n x).mpr ⟨le_of_not_gt h, h₀, ht.1, ht.2, rfl⟩, ?_⟩
      rintro ⟨r, m⟩ hm
      fin_cases r
      · exact Prod.ext rfl (Fin.ext ((small m x).mp hm).2.2.2.2)
      · have := (middle m x).mp hm
        omega
      · have := (large m x).mp hm
        omega
    · let n : Fin 16 := ⟨8 * ((x 0 - 3) / 4) + 3 * (x 1 / 4) + x 2 / 4 - 1, by omega⟩
      refine ⟨(2, n), (large n x).mpr ⟨le_of_not_gt h, h₀, h₁, h₂, by omega, ?_⟩, ?_⟩
      · dsimp [n]
        omega
      rintro ⟨r, m⟩ hm
      fin_cases r
      · have := (small m x).mp hm
        omega
      · have := (middle m x).mp hm
        omega
      · have := (large m x).mp hm
        refine Prod.ext rfl (Fin.ext ?_)
        dsimp [n]
        omega

private theorem reindex {k : ℕ} {d : N} {p : Tile k → N} (g : Grid d p) (e : A ≃ A) :
    Grid (fun a => d (e a)) (fun i a => p i (e a)) where
  fits i a := g.fits i (e a)
  cover x hx := by
    obtain ⟨i, hi, hu⟩ := g.cover (fun a => x (e.symm a))
      (fun a => by simpa using hx (e.symm a))
    refine ⟨i, fun a => by simpa using hi (e a), ?_⟩
    intro j hj
    exact hu j fun a => by simpa using hj (e.symm a)

theorem permutedWitness (e : A ≃ A) : Feasible 16 (fun a => ![11, 12, 12] (e a)) := by
  have hp : ∀ a : A, 0 < (![11,12,12] : N) a := by intro a; fin_cases a <;> decide
  have h := realize_grid (by decide) (fun a => hp (e a)) (reindex witness_grid e)
  convert h using 1
  ext a
  generalize e a = b
  fin_cases b <;> norm_num

theorem witness : Feasible 16 ![11, 12, 12] := permutedWitness (Equiv.refl _)

end C24
