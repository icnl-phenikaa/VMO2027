import Mathlib

/-!
# Cube roots of nonnegative reals

`cbrt x = x ^ (1/3)`, the real cube root on `[0, ∞)`, with the small API used by `cau1` of
`Ngay_1.tex`. Reusable library file.
-/

set_option autoImplicit false

namespace VMO2027

/-- The real cube root `∛x`, for `x ≥ 0`, as the real power `x ^ (1/3)`. -/
noncomputable def cbrt (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

/-- Library lemma: `∛x ≥ 0` for `x ≥ 0`; used by `cau1.b.bound` of `Ngay_1.tex`. -/
lemma cbrt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cbrt x :=
  Real.rpow_nonneg hx _

/-- Library lemma: `(∛x)³ = x` for `x ≥ 0`. This certifies that `cbrt` is the cube root of
`cau1.def` of `Ngay_1.tex`. -/
lemma cbrt_pow_three {x : ℝ} (hx : 0 ≤ x) : cbrt x ^ 3 = x := by
  unfold cbrt
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Library lemma: `∛(u³) = u` for `u ≥ 0`; used by `cau1` of `Ngay_1.tex`. -/
lemma cbrt_of_pow_three {u : ℝ} (hu : 0 ≤ u) : cbrt (u ^ 3) = u :=
  (pow_left_inj₀ (cbrt_nonneg (by positivity)) hu (by norm_num)).1
    (cbrt_pow_three (by positivity))

/-- Library lemma: `∛0 = 0`; used by `cau1.a.table` of `Ngay_1.tex`. -/
@[simp] lemma cbrt_zero : cbrt 0 = 0 := by
  have h := cbrt_of_pow_three (u := 0) le_rfl
  norm_num at h
  exact h

/-- Library lemma: `∛1 = 1`; used by `cau1.a.table` of `Ngay_1.tex`. -/
@[simp] lemma cbrt_one : cbrt 1 = 1 := by
  have h := cbrt_of_pow_three (u := 1) zero_le_one
  norm_num at h
  exact h

/-- Library lemma: `∛27 = 3`; used by `cau1.b.attain` of `Ngay_1.tex`. -/
lemma cbrt_twentySeven : cbrt 27 = 3 := by
  have h := cbrt_of_pow_three (u := 3) (by norm_num)
  norm_num at h
  exact h

/-- Library lemma: the cube root is strictly increasing on `[0, ∞)`; used by `cau1.a.compare` of
`Ngay_1.tex`. -/
lemma cbrt_lt_cbrt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : cbrt x < cbrt y :=
  Real.rpow_lt_rpow hx hxy (by norm_num)

/-- Library lemma: tangent-line bound for the cube root at `a³`, `a > 0`:
`3a² ∛d ≤ d + 2a³` for `d ≥ 0`. For `a = 3` this is `cau1.b.cubic` of `Ngay_1.tex`. -/
lemma cbrt_tangent {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    3 * a ^ 2 * cbrt d ≤ d + 2 * a ^ 3 := by
  have h0 := cbrt_nonneg hd
  have h3 := cbrt_pow_three hd
  have h : 0 ≤ (cbrt d - a) ^ 2 * (cbrt d + 2 * a) := by positivity
  linarith [show (cbrt d - a) ^ 2 * (cbrt d + 2 * a)
    = cbrt d ^ 3 - 3 * a ^ 2 * cbrt d + 2 * a ^ 3 by ring]

/-- Library lemma: equality case of `cbrt_tangent`; used by `cau1.b.equality` of `Ngay_1.tex`. -/
lemma cbrt_tangent_eq_iff {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    3 * a ^ 2 * cbrt d = d + 2 * a ^ 3 ↔ d = a ^ 3 := by
  constructor
  · intro h
    have h0 := cbrt_nonneg hd
    have h3 := cbrt_pow_three hd
    have hz : (cbrt d - a) ^ 2 * (cbrt d + 2 * a) = 0 := by
      linarith [show (cbrt d - a) ^ 2 * (cbrt d + 2 * a)
        = cbrt d ^ 3 - 3 * a ^ 2 * cbrt d + 2 * a ^ 3 by ring]
    have hne : cbrt d + 2 * a ≠ 0 := by positivity
    have hu : cbrt d = a :=
      sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 ((mul_eq_zero.1 hz).resolve_right hne))
    rw [← h3, hu]
  · rintro rfl
    rw [cbrt_of_pow_three ha.le]
    ring

end VMO2027
