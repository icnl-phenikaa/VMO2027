import Mathlib

/-!
# Projections of a point onto a family of lines

Origin at `U`. For `n ≠ 0`, the line at `n` perpendicular to `n` contains `n`, the projection of the
origin; the projection of `p` onto it is `n + (p − ⟨n, p⟩/|n|² · n)`. Here `n` runs over a circle of
centre `k` whose interior contains the origin. The projections of `p` lie on one circle only for
`p = 0` and `p = 2k`, and that circle is the circle of the points `n`. This is the argument for
"there are no other points" in `cau6.b` of `Ngay_2.tex`. Reusable library file.
-/

set_option autoImplicit false

open ComplexConjugate

namespace VMO2027

/-- Library lemma, used by `cau6.b.two` of `Ngay_2.tex`: a line through the origin, which is inside
the circle of centre `k` and radius `ρ`, meets that circle in two different points `t₁ e ≠ t₂ e`,
with `t₁ + t₂ = 2⟨k, e⟩` and `t₁ t₂ = |k|² − ρ²`. -/
lemma exists_two_points {k e : ℂ} {ρ : ℝ} (hρ : ‖k‖ < ρ) (he : ‖e‖ = 1) :
    ∃ t₁ t₂ : ℝ, t₁ ≠ t₂ ∧ ‖(t₁ : ℂ) * e - k‖ = ρ ∧ ‖(t₂ : ℂ) * e - k‖ = ρ ∧
      t₁ + t₂ = 2 * inner ℝ k e ∧ t₁ * t₂ = ‖k‖ ^ 2 - ρ ^ 2 := by
  have hk := norm_nonneg k
  have hρ0 : 0 < ρ := lt_of_le_of_lt hk hρ
  set s : ℝ := inner ℝ k e with hs
  have hΔ : 0 < s ^ 2 + ρ ^ 2 - ‖k‖ ^ 2 := by nlinarith [sq_nonneg s]
  have hsq := Real.sq_sqrt hΔ.le
  have hpos := Real.sqrt_pos.2 hΔ
  set d := Real.sqrt (s ^ 2 + ρ ^ 2 - ‖k‖ ^ 2) with hd
  have key : ∀ t : ℝ, ‖(t : ℂ) * e - k‖ ^ 2 = t ^ 2 - 2 * t * s + ‖k‖ ^ 2 := by
    intro t
    have h1 : (t : ℂ) * e = t • e := by simp
    rw [h1, norm_sub_sq_real, norm_smul, he, real_inner_smul_left, real_inner_comm, ← hs]
    simp only [Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have fin : ∀ t : ℝ, t ^ 2 - 2 * t * s + ‖k‖ ^ 2 = ρ ^ 2 → ‖(t : ℂ) * e - k‖ = ρ := by
    intro t ht
    exact (sq_eq_sq₀ (norm_nonneg _) hρ0.le).1 ((key t).trans ht)
  refine ⟨s + d, s - d, ?_, fin _ ?_, fin _ ?_, ?_, ?_⟩
  · intro h; linarith
  · nlinarith
  · nlinarith
  · ring
  · nlinarith

/-- Auxiliary for `cau6.b.center` of `Ngay_2.tex`: the projection of `p` onto the line at `t e`,
for a unit vector `e` and `t ≠ 0`, written with `⟨e, p⟩`. -/
lemma pedal_smul_unit {e : ℂ} (he : ‖e‖ = 1) (p : ℂ) {t : ℝ} (ht : t ≠ 0) :
    (inner ℝ ((t : ℂ) * e) p / ‖(t : ℂ) * e‖ ^ 2) • ((t : ℂ) * e) = (inner ℝ e p : ℝ) • e := by
  have h1 : (t : ℂ) * e = t • e := by simp
  rw [h1, norm_smul, he, real_inner_smul_left, smul_smul]
  congr 1
  simp only [Real.norm_eq_abs, mul_one, sq_abs]
  field_simp

/-- Library lemma, used by `cau6.b.center`, `cau6.b.radius` and `cau6.b.main` of `Ngay_2.tex`: if
the projections of `p` onto all lines of the family lie on the circle with centre `j` and radius
`R`, then `j = k`, `R = ρ`, and `p` is `0` or `2k`. -/
lemma pedal_unique {k p j : ℂ} {ρ R : ℝ} (hρ : ‖k‖ < ρ)
    (h : ∀ n : ℂ, ‖n - k‖ = ρ → ‖n + (p - (inner ℝ n p / ‖n‖ ^ 2) • n) - j‖ = R) :
    j = k ∧ R = ρ ∧ (p = 0 ∨ p = 2 * k) := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg k) hρ
  -- the two parallel lines perpendicular to `e`
  have step : ∀ e : ℂ, ‖e‖ = 1 → inner ℝ e (j - k) = (0 : ℝ) ∧
      ∃ t : ℝ, ‖(t : ℂ) * e - k‖ = ρ ∧
        ‖(t : ℂ) * e + (p - (inner ℝ e p : ℝ) • e) - j‖ = R := by
    intro e he
    obtain ⟨t₁, t₂, hne, h1, h2, hsum, hprod⟩ := exists_two_points hρ he
    have hneg : t₁ * t₂ < 0 := by
      rw [hprod]; nlinarith [norm_nonneg k]
    have ht₁ : t₁ ≠ 0 := by rintro rfl; simp at hneg
    have ht₂ : t₂ ≠ 0 := by rintro rfl; simp at hneg
    have e1 := h _ h1
    have e2 := h _ h2
    rw [pedal_smul_unit he p ht₁] at e1
    rw [pedal_smul_unit he p ht₂] at e2
    refine ⟨?_, t₁, h1, e1⟩
    set q := (inner ℝ e p : ℝ) • e with hq
    have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    have ex : ∀ t : ℝ, ‖(t : ℂ) * e + (p - q) - j‖ ^ 2 =
        t ^ 2 - 2 * t * inner ℝ e j + ‖p - q - j‖ ^ 2 := by
      intro t
      have h3 : (t : ℂ) * e + (p - q) - j = t • e + (p - q - j) := by
        simp; ring
      rw [h3, norm_add_sq_real, norm_smul, he, real_inner_smul_left]
      have h4 : inner ℝ e (p - q - j) = -(inner ℝ e j : ℝ) := by
        rw [inner_sub_right, inner_sub_right, hq, real_inner_smul_right, hee]; ring
      rw [h4]
      simp only [Real.norm_eq_abs, mul_one, sq_abs]
      ring
    have e3 := ex t₁
    have e4 := ex t₂
    rw [e1] at e3
    rw [e2] at e4
    have h5 : (t₁ - t₂) * (t₁ + t₂ - 2 * inner ℝ e j) = 0 := by linarith
    have h6 := (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 hne)
    rw [inner_sub_right, real_inner_comm k e]
    linarith
  -- hence `j = k`
  have hjk : j = k := by
    by_contra hne
    have hd : j - k ≠ 0 := sub_ne_zero.2 hne
    have hn : ‖j - k‖ ≠ 0 := norm_ne_zero_iff.2 hd
    have := (step ((‖j - k‖⁻¹ : ℝ) • (j - k)) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])).1
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    have h7 : ‖j - k‖⁻¹ * ‖j - k‖ ^ 2 ≠ 0 := by positivity
    exact h7 this
  subst hjk
  -- the length of the component of `p` along the line
  have main : ∀ e : ℂ, ‖e‖ = 1 →
      ‖p - (inner ℝ e p : ℝ) • e‖ ^ 2 - 2 * inner ℝ j (p - (inner ℝ e p : ℝ) • e) =
        R ^ 2 - ρ ^ 2 := by
    intro e he
    obtain ⟨t, h1, h2⟩ := (step e he).2
    set q := (inner ℝ e p : ℝ) • e with hq
    have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    have h3 : (t : ℂ) * e + (p - q) - j = ((t : ℂ) * e - j) + (p - q) := by ring
    have h4 : inner ℝ e (p - q) = (0 : ℝ) := by
      rw [inner_sub_right, hq, real_inner_smul_right, hee]; ring
    have h5 : (t : ℂ) * e = t • e := by simp
    have h6 := norm_add_sq_real ((t : ℂ) * e - j) (p - q)
    rw [← h3, h2, h1, inner_sub_left, h5, real_inner_smul_left, h4] at h6
    linarith
  have hR0 : 0 ≤ R := by
    obtain ⟨t, -, h2⟩ := (step 1 (by simp)).2
    rw [← h2]; exact norm_nonneg _
  have hRρ : R = ρ := by
    have h1 : R ^ 2 - ρ ^ 2 = 0 := by
      by_cases hp : p = 0
      · rw [← main 1 (by simp)]; simp [hp]
      · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
        rw [← main ((‖p‖⁻¹ : ℝ) • p) (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])]
        have h2 : p - (inner ℝ ((‖p‖⁻¹ : ℝ) • p) p : ℝ) • ((‖p‖⁻¹ : ℝ) • p) = 0 := by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, smul_smul]
          have h3 : ‖p‖⁻¹ * ‖p‖ ^ 2 * ‖p‖⁻¹ = 1 := by field_simp
          rw [h3, one_smul, sub_self]
        rw [h2]; simp
    exact (sq_eq_sq₀ hR0 hρ0.le).1 (by linarith)
  refine ⟨rfl, hRρ, ?_⟩
  -- `⟨z, p⟩ ⟨z, p − 2k⟩ = 0` for all `z`, in coordinates
  have quad : ∀ x y : ℝ, (x * p.re + y * p.im) *
      (x * (p.re - 2 * j.re) + y * (p.im - 2 * j.im)) = 0 := by
    intro x y
    by_cases hz : x ^ 2 + y ^ 2 = 0
    · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      simp [hx, hy]
    · have hL : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
      set l := Real.sqrt (x ^ 2 + y ^ 2) with hl
      have hl0 : 0 < l := Real.sqrt_pos.2 hL
      have hl2 : l ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hL.le
      have hunit : (-(y / l)) ^ 2 + (x / l) ^ 2 = 1 := by
        field_simp; linarith
      have h1 := main ⟨-(y / l), x / l⟩ (by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
        linarith)
      rw [hRρ, sub_self, Complex.sq_norm, Complex.normSq_apply] at h1
      simp only [Complex.inner, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, smul_eq_mul] at h1
      have hx : x = l * (x / l) := by field_simp
      have hy : y = l * (y / l) := by field_simp
      set c := x / l
      set s := y / l
      have hs : s ^ 2 = 1 - c ^ 2 := by linarith
      have h8 : (c * p.re + s * p.im) *
          (c * (p.re - 2 * j.re) + s * (p.im - 2 * j.im)) = 0 := by
        have a1 : p.re - (p.re * -s - p.im * -c) * -s = c * (c * p.re + s * p.im) := by
          linear_combination (-p.re) * hs
        have a2 : p.im - (p.re * -s - p.im * -c) * c = s * (c * p.re + s * p.im) := by
          linear_combination (-p.im) * hs
        rw [a1, a2] at h1
        linear_combination h1 - (c * p.re + s * p.im) ^ 2 * hs
      rw [hx, hy]
      linear_combination l ^ 2 * h8
  have q1 := quad p.re p.im
  have q2 := quad (p.re - 2 * j.re) (p.im - 2 * j.im)
  have q3 := quad (p.re + (p.re - 2 * j.re)) (p.im + (p.im - 2 * j.im))
  have q4 : (p.re ^ 2 + p.im ^ 2) * ((p.re - 2 * j.re) ^ 2 + (p.im - 2 * j.im) ^ 2) = 0 := by
    have q5 : (p.re ^ 2 + p.im ^ 2) * ((p.re - 2 * j.re) ^ 2 + (p.im - 2 * j.im) ^ 2) +
        (p.re * (p.re - 2 * j.re) + p.im * (p.im - 2 * j.im)) ^ 2 = 0 := by
      linear_combination q3 - q1 - q2
    have q6 : 0 ≤ (p.re ^ 2 + p.im ^ 2) *
        ((p.re - 2 * j.re) ^ 2 + (p.im - 2 * j.im) ^ 2) := by positivity
    linarith [sq_nonneg (p.re * (p.re - 2 * j.re) + p.im * (p.im - 2 * j.im))]
  rcases mul_eq_zero.1 q4 with h0 | h0
  · left
    apply Complex.ext
    · simp only [Complex.zero_re]; nlinarith [sq_nonneg p.re, sq_nonneg p.im]
    · simp only [Complex.zero_im]; nlinarith [sq_nonneg p.re, sq_nonneg p.im]
  · right
    have h1 : p.re - 2 * j.re = 0 := by
      nlinarith [sq_nonneg (p.re - 2 * j.re), sq_nonneg (p.im - 2 * j.im)]
    have h2 : p.im - 2 * j.im = 0 := by
      nlinarith [sq_nonneg (p.re - 2 * j.re), sq_nonneg (p.im - 2 * j.im)]
    apply Complex.ext
    · simp; linarith
    · simp; linarith

end VMO2027
