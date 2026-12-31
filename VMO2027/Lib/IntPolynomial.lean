import Mathlib

/-!
# Integer polynomials: division with a common denominator, growth, congruences

General facts used by `cau5.b` of `Ngay_2.tex`. Reusable library file.
-/

set_option autoImplicit false

open Polynomial Filter

namespace VMO2027

/-- Library lemma, used by `cau5.b.division` of `Ngay_2.tex`: a rational polynomial has a positive
common denominator. -/
lemma exists_common_denominator (p : ℚ[X]) :
    ∃ (D : ℕ) (q : ℤ[X]), 0 < D ∧ C (D : ℚ) * p = q.map (Int.castRingHom ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D₁, a, h₁, ha⟩ := hp
    obtain ⟨D₂, b, h₂, hb⟩ := hq
    have hC : ∀ D : ℕ, (C (D : ℤ)).map (Int.castRingHom ℚ) = C (D : ℚ) := fun D => by simp
    refine ⟨D₁ * D₂, C (D₂ : ℤ) * a + C (D₁ : ℤ) * b, Nat.mul_pos h₁ h₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, ← ha, ← hb, hC, Nat.cast_mul, C_mul]
    ring
  | monomial n a =>
    refine ⟨a.den, monomial n a.num, a.den_pos, ?_⟩
    rw [C_mul_monomial, map_monomial, Rat.den_mul_eq_num]
    simp

/-- Library lemma, used by `cau5.b.division` of `Ngay_2.tex`: division with remainder in `ℚ[x]`,
with denominators cleared. For `g ≠ 0` there are `D ≥ 1` and `Q, R ∈ ℤ[x]` with `D f = g Q + R` and
`R = 0` or `deg R < deg g`. -/
lemma exists_int_division (f : ℤ[X]) {g : ℤ[X]} (hg : g ≠ 0) :
    ∃ (D : ℕ) (Q R : ℤ[X]), 0 < D ∧ C (D : ℤ) * f = g * Q + R ∧
      (R = 0 ∨ R.natDegree < g.natDegree) := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hG : g.map (Int.castRingHom ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hg
  have hdiv := EuclideanDomain.div_add_mod (f.map (Int.castRingHom ℚ))
    (g.map (Int.castRingHom ℚ))
  have hdeg := Polynomial.degree_mod_lt (f.map (Int.castRingHom ℚ)) hG
  obtain ⟨D₁, a, h₁, ha⟩ := exists_common_denominator
    (f.map (Int.castRingHom ℚ) / g.map (Int.castRingHom ℚ))
  obtain ⟨D₂, b, h₂, hb⟩ := exists_common_denominator
    (f.map (Int.castRingHom ℚ) % g.map (Int.castRingHom ℚ))
  have hC : ∀ D : ℕ, (C (D : ℤ)).map (Int.castRingHom ℚ) = C (D : ℚ) := fun D => by simp
  refine ⟨D₁ * D₂, C (D₂ : ℤ) * a, C (D₁ : ℤ) * b, Nat.mul_pos h₁ h₂, ?_, ?_⟩
  · apply Polynomial.map_injective _ hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, ← ha, ← hb, hC, Nat.cast_mul, C_mul]
    linear_combination (-(C (D₁ : ℚ) * C (D₂ : ℚ))) * hdiv
  · by_cases hR : C (D₁ : ℤ) * b = 0
    · exact Or.inl hR
    · refine Or.inr (natDegree_lt_natDegree hR ?_)
      rw [degree_C_mul (by exact_mod_cast h₁.ne'), ← degree_map_eq_of_injective hinj b, ← hb,
        degree_C_mul (by exact_mod_cast h₂.ne'), ← degree_map_eq_of_injective hinj g]
      exact hdeg

/-- Library lemma, used by `cau5.b.zero` of `Ngay_2.tex`: an integer polynomial that vanishes at
infinitely many natural numbers is `0`. -/
lemma eq_zero_of_infinite_nat_roots {R : ℤ[X]} (h : {n : ℕ | R.eval (n : ℤ) = 0}.Infinite) :
    R = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (h.image (f := fun n : ℕ => (n : ℤ)) Nat.cast_injective.injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  exact hn

/-- Library lemma, used by `cau5.b.start` of `Ngay_2.tex`: a nonzero integer polynomial has no
root among the large integers. -/
lemma eventually_eval_ne_zero {g : ℤ[X]} (hg : g ≠ 0) :
    ∀ᶠ n : ℕ in atTop, g.eval (n : ℤ) ≠ 0 := by
  by_contra h
  rw [not_eventually] at h
  simp only [not_not] at h
  exact hg (eq_zero_of_infinite_nat_roots (Nat.frequently_atTop_iff_infinite.1 h))

/-- Library lemma, used by `cau5.b.growth` of `Ngay_2.tex`: if `deg R < deg g` then
`|R(n)| < |g(n)|` for all large `n`. -/
lemma eventually_abs_eval_lt {R g : ℤ[X]} (h : R.natDegree < g.natDegree) :
    ∀ᶠ n : ℕ in atTop, |R.eval (n : ℤ)| < |g.eval (n : ℤ)| := by
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hg : g ≠ 0 := by rintro rfl; simp at h
  have hdeg : (R.map (Int.castRingHom ℝ)).degree < (g.map (Int.castRingHom ℝ)).degree := by
    rw [degree_map_eq_of_injective hinj, degree_map_eq_of_injective hinj]
    exact degree_lt_degree h
  have ht := ((Polynomial.div_tendsto_atTop_zero_of_degree_lt _ _ hdeg).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).abs
  rw [abs_zero] at ht
  filter_upwards [ht.eventually_lt_const one_pos, eventually_eval_ne_zero hg] with n hn hgn
  have hcast : ∀ p : ℤ[X], (p.map (Int.castRingHom ℝ)).eval (n : ℝ) = ((p.eval (n : ℤ) : ℤ) : ℝ) :=
    fun p => by simp
  have hpos : (0 : ℝ) < |((g.eval (n : ℤ) : ℤ) : ℝ)| := abs_pos.2 (by exact_mod_cast hgn)
  simp only [Function.comp_apply, hcast, abs_div] at hn
  rw [div_lt_one hpos] at hn
  exact_mod_cast hn

end VMO2027
