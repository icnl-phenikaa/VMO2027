import Mathlib

/-!
# Câu 2 of `Ngay_1.tex` — the smallest coverage radius

Conventions: space is `EuclideanSpace ℝ (Fin 3)` with coordinates `I 0, I 1, I 2` for `x, y, z`.
One coordinate unit is `10` metres; heights and radii are in metres, `D_A, D_B, D_C` are in
squared coordinate units, as in the tex.

Formalization notes. The tex calls the ground "một phần mặt phẳng `(Oxy)`" (a part of the plane).
Here `ground` is the whole plane, which is what the tex solution uses when it reads "`I` is `40`
metres from the ground" as `|z| = 4`.
-/

set_option autoImplicit false

open Metric

namespace VMO2027.Ngay1

/-- The space `Oxyz` of `cau2.def` of `Ngay_1.tex`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The receiver `A(4;6;0)` of `cau2.def` of `Ngay_1.tex`. -/
noncomputable def ptA : Space := !₂[4, 6, 0]

/-- The receiver `B(−3;5;0)` of `cau2.def` of `Ngay_1.tex`. -/
noncomputable def ptB : Space := !₂[-3, 5, 0]

/-- The receiver `C(1;−3;0)` of `cau2.def` of `Ngay_1.tex`. -/
noncomputable def ptC : Space := !₂[1, -3, 0]

/-- The point `H(1;2;0)` of `cau2.barycenter` of `Ngay_1.tex`. -/
noncomputable def ptH : Space := !₂[1, 2, 0]

/-- The ground, the plane `(Oxy)`, i.e. `z = 0`, of `cau2.def` of `Ngay_1.tex`. -/
def ground : Set Space := {M | M 2 = 0}

/-- The distance in metres between two points: `10` times the coordinate distance
(`cau2.def` of `Ngay_1.tex`: one unit is 10 metres). -/
noncomputable def distM (P Q : Space) : ℝ := 10 * dist P Q

/-- The distance in metres from a point to the ground (`cau2.def` of `Ngay_1.tex`). -/
noncomputable def height (I : Space) : ℝ := 10 * infDist I ground

/-- The coverage region of a station at `I` with radius `R` metres: all points `M` of space with
`IM ≤ R` (`cau2.def` of `Ngay_1.tex`). -/
def coverage (I : Space) (R : ℝ) : Set Space := {M | distM I M ≤ R}

/-- All three receivers lie in the coverage region (`cau2.def` of `Ngay_1.tex`). -/
def Covers (I : Space) (R : ℝ) : Prop :=
  ptA ∈ coverage I R ∧ ptB ∈ coverage I R ∧ ptC ∈ coverage I R

/-- `D_A`, the squared distance (in coordinate units) from `I` to `A`; `cau2.dist`. -/
noncomputable def DA (I : Space) : ℝ := dist I ptA ^ 2

/-- `D_B`, the squared distance (in coordinate units) from `I` to `B`; `cau2.dist`. -/
noncomputable def DB (I : Space) : ℝ := dist I ptB ^ 2

/-- `D_C`, the squared distance (in coordinate units) from `I` to `C`; `cau2.dist`. -/
noncomputable def DC (I : Space) : ℝ := dist I ptC ^ 2

/-- `max{D_A, D_B, D_C}` of `cau2.radius` of `Ngay_1.tex`. -/
noncomputable def Dmax (I : Space) : ℝ := max (DA I) (max (DB I) (DC I))

/-- Auxiliary for `cau2.height` and `cau2.dist` of `Ngay_1.tex`: the squared distance in
coordinates. -/
theorem dist_sq_coord (I : Space) (a b c : ℝ) :
    dist I !₂[a, b, c] ^ 2 = (I 0 - a) ^ 2 + (I 1 - b) ^ 2 + (I 2 - c) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

/-- Auxiliary for `cau2.main` and `cau2.symmetric` of `Ngay_1.tex`: a point is determined by its
three coordinates. -/
theorem eq_of_coords {I : Space} {a b c : ℝ} (h0 : I 0 = a) (h1 : I 1 = b) (h2 : I 2 = c) :
    I = !₂[a, b, c] := by
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- `cau2.height` of `Ngay_1.tex`: the distance from `I` to the ground is `10·|z|` metres. -/
theorem height_eq (I : Space) : height I = 10 * |I 2| := by
  unfold height
  congr 1
  apply le_antisymm
  · have hm : (!₂[I 0, I 1, 0] : Space) ∈ ground := by simp [ground]
    refine (infDist_le_dist_of_mem hm).trans
      (le_of_eq ((sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 ?_))
    rw [dist_sq_coord, sq_abs]
    ring
  · refine (le_infDist ⟨0, by simp [ground]⟩).2 fun M hM => ?_
    have hM' : M 2 = 0 := hM
    have h := PiLp.norm_apply_le (I - M) 2
    rw [dist_eq_norm]
    simpa [hM', Real.norm_eq_abs] using h

/-- `cau2.height` of `Ngay_1.tex`: the station is `40` metres from the ground iff `|z| = 4`. -/
theorem height_eq_forty_iff (I : Space) : height I = 40 ↔ |I 2| = 4 := by
  rw [height_eq]
  constructor <;> intro h <;> linarith

/-- `cau2.dist` of `Ngay_1.tex`: `D_A = (x−4)² + (y−6)² + 16` when `|z| = 4`. -/
theorem DA_eq {I : Space} (h : |I 2| = 4) : DA I = (I 0 - 4) ^ 2 + (I 1 - 6) ^ 2 + 16 := by
  have hz : I 2 ^ 2 = 16 := by rw [← sq_abs, h]; norm_num
  rw [DA, ptA, dist_sq_coord]
  linarith

/-- `cau2.dist` of `Ngay_1.tex`: `D_B = (x+3)² + (y−5)² + 16` when `|z| = 4`. -/
theorem DB_eq {I : Space} (h : |I 2| = 4) : DB I = (I 0 + 3) ^ 2 + (I 1 - 5) ^ 2 + 16 := by
  have hz : I 2 ^ 2 = 16 := by rw [← sq_abs, h]; norm_num
  rw [DB, ptB, dist_sq_coord]
  linarith

/-- `cau2.dist` of `Ngay_1.tex`: `D_C = (x−1)² + (y+3)² + 16` when `|z| = 4`. -/
theorem DC_eq {I : Space} (h : |I 2| = 4) : DC I = (I 0 - 1) ^ 2 + (I 1 + 3) ^ 2 + 16 := by
  have hz : I 2 ^ 2 = 16 := by rw [← sq_abs, h]; norm_num
  rw [DC, ptC, dist_sq_coord]
  linarith

/-- Auxiliary for `cau2.radius` of `Ngay_1.tex`: a station at `I` with radius `R` covers the three
receivers iff `10 √(max{D_A, D_B, D_C}) ≤ R`. -/
theorem covers_iff (I : Space) (R : ℝ) : Covers I R ↔ 10 * √(Dmax I) ≤ R := by
  have hs : √(Dmax I) = max (dist I ptA) (max (dist I ptB) (dist I ptC)) := by
    rw [Dmax, Real.sqrt_monotone.map_max, Real.sqrt_monotone.map_max, DA, DB, DC,
      Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg]
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 10), hs, max_le_iff, max_le_iff]
  simp only [le_div_iff₀' (by norm_num : (0 : ℝ) < 10)]
  rfl

/-- `cau2.radius` of `Ngay_1.tex`: for a fixed station `I`, the least radius (in metres) that
covers the three receivers is `10 √(max{D_A, D_B, D_C})`. -/
theorem isLeast_radius (I : Space) : IsLeast {R : ℝ | Covers I R} (10 * √(Dmax I)) :=
  ⟨(covers_iff I _).2 le_rfl, fun R hR => (covers_iff I R).1 hR⟩

/-- `cau2.equidistant` of `Ngay_1.tex`: `D_A = D_B = D_C` is equivalent to the linear system
`7x + y = 9`, `−x + 2y = 3`. -/
theorem equidistant_iff_system {I : Space} (h : |I 2| = 4) :
    (DA I = DB I ∧ DB I = DC I) ↔ (7 * I 0 + I 1 = 9 ∧ -I 0 + 2 * I 1 = 3) := by
  rw [DA_eq h, DB_eq h, DC_eq h]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- `cau2.equidistant` of `Ngay_1.tex`: the system `7x + y = 9`, `−x + 2y = 3` has the unique
solution `x = 1`, `y = 2`. -/
theorem system_iff (x y : ℝ) : (7 * x + y = 9 ∧ -x + 2 * y = 3) ↔ (x = 1 ∧ y = 2) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `cau2.equidistant` of `Ngay_1.tex`: at `x = 1`, `y = 2`, `D_A = D_B = D_C = 41`. -/
theorem D_at_center {I : Space} (h : |I 2| = 4) (hx : I 0 = 1) (hy : I 1 = 2) :
    DA I = 41 ∧ DB I = 41 ∧ DC I = 41 := by
  rw [DA_eq h, DB_eq h, DC_eq h, hx, hy]
  norm_num

/-- `cau2.barycenter` of `Ngay_1.tex`: `4 HA + 3 HB + 5 HC = 0` as vectors. -/
theorem barycenter :
    (4 : ℝ) • (ptA - ptH) + (3 : ℝ) • (ptB - ptH) + (5 : ℝ) • (ptC - ptH) = 0 := by
  ext i
  fin_cases i <;> simp [ptA, ptB, ptC, ptH] <;> norm_num

/-- `cau2.average` of `Ngay_1.tex`: `max{D_A, D_B, D_C} ≥ (4D_A + 3D_B + 5D_C)/12`. -/
theorem average_le_max (I : Space) : (4 * DA I + 3 * DB I + 5 * DC I) / 12 ≤ Dmax I := by
  have h1 : DA I ≤ Dmax I := le_max_left _ _
  have h2 : DB I ≤ Dmax I := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : DC I ≤ Dmax I := (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-- `cau2.average` of `Ngay_1.tex`: `(4D_A + 3D_B + 5D_C)/12 = 41 + (x−1)² + (y−2)²`. -/
theorem average_eq {I : Space} (h : |I 2| = 4) :
    (4 * DA I + 3 * DB I + 5 * DC I) / 12 = 41 + (I 0 - 1) ^ 2 + (I 1 - 2) ^ 2 := by
  rw [DA_eq h, DB_eq h, DC_eq h]
  ring

/-- `cau2.average` of `Ngay_1.tex`: `max{D_A, D_B, D_C} ≥ 41`. -/
theorem forty_one_le_max {I : Space} (h : |I 2| = 4) : 41 ≤ Dmax I := by
  have h1 := average_le_max I
  rw [average_eq h] at h1
  linarith [sq_nonneg (I 0 - 1), sq_nonneg (I 1 - 2)]

/-- `cau2.equality` of `Ngay_1.tex`: `max{D_A, D_B, D_C} = 41` iff `(x; y) = (1; 2)`. -/
theorem max_eq_forty_one_iff {I : Space} (h : |I 2| = 4) :
    Dmax I = 41 ↔ (I 0 = 1 ∧ I 1 = 2) := by
  constructor
  · intro hm
    have h1 := average_le_max I
    rw [average_eq h, hm] at h1
    have hx : (I 0 - 1) ^ 2 = 0 := by linarith [sq_nonneg (I 0 - 1), sq_nonneg (I 1 - 2)]
    have hy : (I 1 - 2) ^ 2 = 0 := by linarith [sq_nonneg (I 0 - 1), sq_nonneg (I 1 - 2)]
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hy)⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨ha, hb, hc⟩ := D_at_center h hx hy
    simp [Dmax, ha, hb, hc]

/-- Auxiliary for `cau2.main` and `cau2.symmetric` of `Ngay_1.tex`: a station at height `40` m that
covers the three receivers has radius at least `10√41` m. -/
theorem radius_ge_of_covers {I : Space} {R : ℝ} (h : height I = 40) (hc : Covers I R) :
    10 * √41 ≤ R := by
  have h1 := Real.sqrt_le_sqrt (forty_one_le_max ((height_eq_forty_iff I).1 h))
  linarith [(covers_iff I R).1 hc]

/-- Auxiliary for `cau2.main` and `cau2.symmetric` of `Ngay_1.tex`: at height `40` m, the radius
`10√41` m covers the three receivers iff `(x; y) = (1; 2)`. -/
theorem covers_min_iff {I : Space} (h : height I = 40) :
    Covers I (10 * √41) ↔ (I 0 = 1 ∧ I 1 = 2) := by
  have hz := (height_eq_forty_iff I).1 h
  rw [← max_eq_forty_one_iff hz, covers_iff, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 10),
    Real.sqrt_le_sqrt_iff (by norm_num : (0 : ℝ) ≤ 41)]
  exact ⟨fun h1 => le_antisymm h1 (forty_one_le_max hz), fun h1 => h1.le⟩

/-- **`cau2.main` of `Ngay_1.tex`** (Câu 2, station above the ground): among all stations at
height `40` m above the ground, the least radius covering the three receivers is `10√41` m, and
the only position that attains it is `I(1;2;4)`. -/
theorem cau2_above :
    IsLeast {R : ℝ | ∃ I : Space, height I = 40 ∧ 0 < I 2 ∧ Covers I R} (10 * √41) ∧
      ∀ I : Space, height I = 40 → 0 < I 2 →
        (Covers I (10 * √41) ↔ I = !₂[1, 2, 4]) := by
  have h4 : height !₂[1, 2, 4] = 40 := (height_eq_forty_iff _).2 (by simp)
  refine ⟨⟨⟨!₂[1, 2, 4], h4, by simp, (covers_min_iff h4).2 (by simp)⟩, ?_⟩, ?_⟩
  · rintro R ⟨I, hI, -, hc⟩
    exact radius_ge_of_covers hI hc
  · intro I hI hpos
    have hz := (height_eq_forty_iff I).1 hI
    rw [abs_of_pos hpos] at hz
    rw [covers_min_iff hI]
    constructor
    · rintro ⟨hx, hy⟩
      exact eq_of_coords hx hy hz
    · rintro rfl
      simp

/-- **`cau2.symmetric` of `Ngay_1.tex`** (Câu 2, both sides of the plane allowed): the least
radius is still `10√41` m, attained exactly at `I(1;2;4)` and `I'(1;2;−4)`. -/
theorem cau2_both_sides :
    IsLeast {R : ℝ | ∃ I : Space, height I = 40 ∧ Covers I R} (10 * √41) ∧
      ∀ I : Space, height I = 40 →
        (Covers I (10 * √41) ↔ I = !₂[1, 2, 4] ∨ I = !₂[1, 2, -4]) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨I, hI, -, hc⟩ := cau2_above.1.1
    exact ⟨I, hI, hc⟩
  · rintro R ⟨I, hI, hc⟩
    exact radius_ge_of_covers hI hc
  · intro I hI
    have hz := (height_eq_forty_iff I).1 hI
    rw [covers_min_iff hI]
    constructor
    · rintro ⟨hx, hy⟩
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 4)).1 hz with h | h
      · exact Or.inl (eq_of_coords hx hy h)
      · exact Or.inr (eq_of_coords hx hy h)
    · rintro (rfl | rfl) <;> simp

end VMO2027.Ngay1
