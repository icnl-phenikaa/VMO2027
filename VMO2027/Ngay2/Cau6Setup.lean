import VMO2027.Lib.Plane

/-!
# Câu 6 of `Ngay_2.tex` — the configuration

Conventions: the Euclidean plane is `ℂ`. The vector `AB` is `B - A`. `d₁, d₂` are affine lines. The
tex reflection `ρ` of vectors in the direction `d₁` is `d₁.direction.reflection`.
-/

set_option autoImplicit false

open EuclideanGeometry ComplexConjugate

namespace VMO2027.Ngay2

/-- The fixed triangle of `cau6.def` of `Ngay_2.tex`: `ABC` is a nondegenerate triangle with
`∠BAC < 90°`. -/
structure AcuteAtA (A B C : ℂ) : Prop where
  /-- `A, B, C` are not collinear -/
  indep : AffineIndependent ℝ ![A, B, C]
  /-- `∠BAC < 90°` -/
  acute : ∠ B A C < Real.pi / 2

/-- One position of the variable lines in `cau6.def` of `Ngay_2.tex`: `d₁ ⊥ d₂` are lines through
`A`; `X` is the second intersection of `d₁` with the circle of centre `B` and radius `BA`, and `Y`
that of `d₂` with the circle of centre `C` and radius `CA` (with `X = A`, `Y = A` in the tangent
case). -/
structure Config (A B C : ℂ) (d₁ d₂ : AffineSubspace ℝ ℂ) (X Y : ℂ) : Prop where
  /-- `d₁` is a line -/
  line₁ : Module.finrank ℝ d₁.direction = 1
  /-- `d₂` is a line -/
  line₂ : Module.finrank ℝ d₂.direction = 1
  /-- `d₁` passes through `A` -/
  mem₁ : A ∈ d₁
  /-- `d₂` passes through `A` -/
  mem₂ : A ∈ d₂
  /-- `d₁ ⊥ d₂` -/
  perp : d₁.direction ⟂ d₂.direction
  /-- `X` is the second intersection of `d₁` with the circle `(B; BA)` -/
  hX : IsSecondIntersection d₁ B A X
  /-- `Y` is the second intersection of `d₂` with the circle `(C; CA)` -/
  hY : IsSecondIntersection d₂ C A Y

/-- The midpoint `M` of `BC` of `cau6.a.U` of `Ngay_2.tex`. -/
noncomputable def ptM (B C : ℂ) : ℂ := midpoint ℝ B C

/-- The radius `r = MB = MC` of `cau6.a.U` of `Ngay_2.tex`. -/
noncomputable def rad (B C : ℂ) : ℝ := dist (ptM B C) B

/-- The point `U` of `cau6.a.U` of `Ngay_2.tex`: on the ray `MA`, with `MU · MA = r²`. See
`ptU_spec`. -/
noncomputable def ptU (A B C : ℂ) : ℂ :=
  ptM B C + ((rad B C ^ 2 / dist (ptM B C) A ^ 2 : ℝ) : ℂ) * (A - ptM B C)

/-- Auxiliary for `cau6.a.reflect` of `Ngay_2.tex`: `reflection_span_unit` for a subspace that is
only propositionally equal to a span. -/
lemma reflection_of_eq_span {S : Submodule ℝ ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (hS : S = Submodule.span ℝ {u}) (z : ℂ) : S.reflection z = u ^ 2 * conj z := by
  subst hS
  exact reflection_span_unit hu z

/-- Auxiliary for `cau6.a.reflect` of `Ngay_2.tex`: unit directions `u, v` of `d₁ ⊥ d₂` satisfy
`v² = −u²`. -/
lemma Config.exists_directions {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ}
    (hc : Config A B C d₁ d₂ X Y) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ d₁.direction = Submodule.span ℝ {u} ∧
      d₂.direction = Submodule.span ℝ {v} ∧ v ^ 2 = -u ^ 2 := by
  obtain ⟨u, hu, hd₁⟩ := exists_unit_direction hc.line₁
  obtain ⟨v, hv, hd₂⟩ := exists_unit_direction hc.line₂
  refine ⟨u, v, hu, hv, hd₁, hd₂, ?_⟩
  have h1 := re_sq_add_im_sq_of_norm_eq_one hu
  have h2 := re_sq_add_im_sq_of_norm_eq_one hv
  have hp := hc.perp
  rw [hd₁, hd₂, Submodule.isOrtho_span] at hp
  have h := hp (Set.mem_singleton u) (Set.mem_singleton v)
  rw [Complex.inner] at h
  simp at h
  apply Complex.ext
  · simp [pow_two]
    linear_combination (-v.re ^ 2 + v.im ^ 2) * h1 + 2 * (u.re * v.re - u.im * v.im) * h +
      (u.im ^ 2 - u.re ^ 2) * h2
  · simp [pow_two]
    linear_combination 2 * (u.re * v.im + u.im * v.re) * h - 2 * v.re * v.im * h1 -
      2 * u.re * u.im * h2

/-- `cau6.a.reflect` of `Ngay_2.tex`: the reflection of vectors in the direction `d₂` is `−ρ`. -/
theorem reflection_d₂ {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (hc : Config A B C d₁ d₂ X Y)
    (z : ℂ) : d₂.direction.reflection z = -d₁.direction.reflection z := by
  obtain ⟨u, v, hu, hv, hd₁, hd₂, huv⟩ := hc.exists_directions
  rw [reflection_of_eq_span hu hd₁, reflection_of_eq_span hv hd₂, huv]
  ring

/-- Auxiliary for `cau6.a.reflect` of `Ngay_2.tex`: the reflection of `A` in the line through `B`
perpendicular to the direction `S` is `B + ρ(B − A)`, where `ρ` is the vector reflection in `S`. -/
lemma reflection_mk'_orthogonal (S : Submodule ℝ ℂ) (A B : ℂ) :
    (EuclideanGeometry.reflection (AffineSubspace.mk' B Sᗮ) A : ℂ) = B + S.reflection (B - A) := by
  have h : ∀ T : Submodule ℝ ℂ, T = Sᗮ → T.reflection (A - B) = -S.reflection (A - B) := by
    rintro _ rfl
    exact Submodule.reflection_orthogonal_apply _ _
  rw [EuclideanGeometry.reflection_apply_of_mem _ _ (AffineSubspace.self_mem_mk' B Sᗮ),
    vsub_eq_sub, h _ (AffineSubspace.direction_mk' _ _), ← map_neg, neg_sub, vadd_eq_add, add_comm]

/-- `cau6.a.reflect` of `Ngay_2.tex`: `X` is the reflection of `A` in the line through `B`
perpendicular to `d₁`, and `Y` is the reflection of `A` in the line through `C` perpendicular to
`d₂`. This includes the tangent cases. -/
theorem X_Y_eq_reflection {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ}
    (hc : Config A B C d₁ d₂ X Y) :
    X = EuclideanGeometry.reflection (AffineSubspace.mk' B d₁.directionᗮ) A ∧
      Y = EuclideanGeometry.reflection (AffineSubspace.mk' C d₂.directionᗮ) A := by
  obtain ⟨u, v, hu, hv, hd₁, hd₂, -⟩ := hc.exists_directions
  rw [reflection_mk'_orthogonal, reflection_mk'_orthogonal, reflection_of_eq_span hu hd₁,
    reflection_of_eq_span hv hd₂]
  exact ⟨(secondIntersection_eq hu hd₁ hc.mem₁).1 hc.hX,
    (secondIntersection_eq hv hd₂ hc.mem₂).1 hc.hY⟩

/-- `cau6.eq1` of `Ngay_2.tex`, equation (1): `BX = ρ(AB)` and `CY = −ρ(AC)`, as vectors. -/
theorem eq_one {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (hc : Config A B C d₁ d₂ X Y) :
    X - B = d₁.direction.reflection (B - A) ∧ Y - C = -d₁.direction.reflection (C - A) := by
  obtain ⟨hX, hY⟩ := X_Y_eq_reflection hc
  rw [reflection_mk'_orthogonal] at hX hY
  rw [reflection_d₂ hc] at hY
  exact ⟨by rw [hX, add_sub_cancel_left], by rw [hY, add_sub_cancel_left]⟩

/-- Auxiliary for `cau6.eq1` of `Ngay_2.tex`: every position is given by a unit complex number `w`,
the reflection `ρ` being `z ↦ w z̄`. -/
theorem Config.param {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (hc : Config A B C d₁ d₂ X Y) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (∀ z, d₁.direction.reflection z = w * conj z) ∧
      X = B + w * conj (B - A) ∧ Y = C - w * conj (C - A) := by
  obtain ⟨u, v, hu, hv, hd₁, hd₂, -⟩ := hc.exists_directions
  obtain ⟨hX, hY⟩ := eq_one hc
  rw [reflection_of_eq_span hu hd₁] at hX hY
  exact ⟨u ^ 2, by rw [norm_pow, hu, one_pow], reflection_of_eq_span hu hd₁,
    by rw [← hX]; ring, by linear_combination hY⟩

/-- Non-vacuity check for `cau6.def` of `Ngay_2.tex`: positions of the lines `d₁, d₂` exist, one for
every unit complex number `w`. Also used by `cau6.b.circle`. -/
theorem exists_config (A B C : ℂ) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ d₁ d₂ : AffineSubspace ℝ ℂ,
      Config A B C d₁ d₂ (B + w * conj (B - A)) (C - w * conj (C - A)) := by
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
  have hu : ‖u‖ = 1 := by
    rw [norm_pow] at hw
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 hw
  have hv : ‖Complex.I * u‖ = 1 := by rw [norm_mul, Complex.norm_I, hu, one_mul]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hv0 : Complex.I * u ≠ 0 := mul_ne_zero Complex.I_ne_zero hu0
  have hd₁ := AffineSubspace.direction_mk' A (Submodule.span ℝ {u})
  have hd₂ := AffineSubspace.direction_mk' A (Submodule.span ℝ {Complex.I * u})
  refine ⟨AffineSubspace.mk' A (Submodule.span ℝ {u}),
    AffineSubspace.mk' A (Submodule.span ℝ {Complex.I * u}), ?_, ?_,
    AffineSubspace.self_mem_mk' _ _, AffineSubspace.self_mem_mk' _ _, ?_, ?_, ?_⟩
  · rw [hd₁]; exact finrank_span_singleton hu0
  · rw [hd₂]; exact finrank_span_singleton hv0
  · rw [hd₁, hd₂, Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    rw [Complex.inner]
    simp
    ring
  · exact (secondIntersection_eq hu hd₁ (AffineSubspace.self_mem_mk' _ _)).2 rfl
  · refine (secondIntersection_eq hv hd₂ (AffineSubspace.self_mem_mk' _ _)).2 ?_
    rw [mul_pow, Complex.I_sq]
    ring

/-- Auxiliary for `cau6.a.U` of `Ngay_2.tex`: `∠BAC < 90°` iff `AB · AC > 0`. -/
lemma angle_lt_pi_div_two_iff (A B C : ℂ) :
    ∠ B A C < Real.pi / 2 ↔
      0 < (B.re - A.re) * (C.re - A.re) + (B.im - A.im) * (C.im - A.im) := by
  have hi : inner ℝ (B - A) (C - A) =
      (B.re - A.re) * (C.re - A.re) + (B.im - A.im) * (C.im - A.im) := by
    rw [Complex.inner]
    simp
    ring
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, Real.arccos_lt_pi_div_two,
    vsub_eq_sub, vsub_eq_sub, hi]
  constructor
  · intro h
    by_contra hn
    exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (by positivity)))
  · intro h
    have hB : B - A ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hi
      exact h.ne hi
    have hC : C - A ≠ 0 := by
      intro h0
      rw [h0, inner_zero_right] at hi
      exact h.ne hi
    exact div_pos h (mul_pos (norm_pos_iff.2 hB) (norm_pos_iff.2 hC))

/-- Non-vacuity check for `cau6.def` of `Ngay_2.tex`: a triangle with `∠BAC < 90°` exists. -/
theorem exists_acuteAtA : ∃ A B C : ℂ, AcuteAtA A B C := by
  refine ⟨⟨0, 2⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ?_, ?_⟩
  · rw [affineIndependent_iff_not_collinear_set,
      collinear_iff_of_mem (p₀ := (⟨-1, 0⟩ : ℂ)) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv ⟨0, 2⟩ (by simp)
    obtain ⟨s, hs⟩ := hv ⟨1, 0⟩ (by simp)
    have h1 := congrArg Complex.im hr
    have h2 := congrArg Complex.re hs
    have h3 := congrArg Complex.im hs
    simp at h1 h2 h3
    rcases h3 with h3 | h3
    · rw [h3] at h2; norm_num at h2
    · rw [h3] at h1; norm_num at h1
  · rw [angle_lt_pi_div_two_iff]
    norm_num

/-- Auxiliary for `cau6.a.U` of `Ngay_2.tex`: squared distances in coordinates. -/
lemma dist_sq_eq (P Q : ℂ) : dist P Q ^ 2 = (P.re - Q.re) ^ 2 + (P.im - Q.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, pow_two]

/-- Auxiliary for `cau6.a.U` of `Ngay_2.tex`: `M = (B + C) / 2`, real part. -/
lemma ptM_re (B C : ℂ) : (ptM B C).re = (B.re + C.re) / 2 := by
  simp [ptM, midpoint_eq_smul_add]
  ring

/-- Auxiliary for `cau6.a.U` of `Ngay_2.tex`: `M = (B + C) / 2`, imaginary part. -/
lemma ptM_im (B C : ℂ) : (ptM B C).im = (B.im + C.im) / 2 := by
  simp [ptM, midpoint_eq_smul_add]
  ring

/-- `cau6.a.U` of `Ngay_2.tex`: `r = MB = MC`, and `r > 0`. -/
theorem rad_eq {A B C : ℂ} (h : AcuteAtA A B C) :
    rad B C = dist (ptM B C) B ∧ rad B C = dist (ptM B C) C ∧ 0 < rad B C := by
  have hBC : B ≠ C := fun h0 => by
    have := h.indep.injective (a₁ := 1) (a₂ := 2) (by simpa using h0)
    exact absurd this (by decide)
  have h2 : rad B C = dist (ptM B C) C := by
    rw [rad, ptM, dist_comm, dist_comm _ C]
    exact dist_left_midpoint_eq_dist_right_midpoint B C
  refine ⟨rfl, h2, lt_of_le_of_ne dist_nonneg fun h0 => hBC ?_⟩
  have h3 : ptM B C = B := dist_eq_zero.1 h0.symm
  have h4 : ptM B C = C := dist_eq_zero.1 (h2.symm.trans h0.symm)
  exact h3.symm.trans h4

/-- `cau6.a.U` of `Ngay_2.tex`: `A` is outside the circle with diameter `BC`, i.e. `MA > r`. -/
theorem rad_lt_dist {A B C : ℂ} (h : AcuteAtA A B C) : rad B C < dist (ptM B C) A := by
  have hi := (angle_lt_pi_div_two_iff A B C).1 h.acute
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [rad, dist_sq_eq, dist_sq_eq, ptM_re, ptM_im]
  linarith

/-- `cau6.a.U` of `Ngay_2.tex`: `U` lies on the segment `MA` and `MU · MA = r²`. -/
theorem ptU_spec {A B C : ℂ} (h : AcuteAtA A B C) :
    ptU A B C ∈ segment ℝ (ptM B C) A ∧
      dist (ptM B C) (ptU A B C) * dist (ptM B C) A = rad B C ^ 2 := by
  have hr := (rad_eq h).2.2
  have hlt := rad_lt_dist h
  have hd : 0 < dist (ptM B C) A := hr.trans hlt
  have ht : 0 ≤ rad B C ^ 2 / dist (ptM B C) A ^ 2 := by positivity
  constructor
  · rw [segment_eq_image']
    refine ⟨rad B C ^ 2 / dist (ptM B C) A ^ 2, ⟨ht, ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ hr.le hlt.le 2
    · simp only [ptU, Complex.real_smul]
  · have h1 : dist (ptM B C) (ptU A B C) =
        rad B C ^ 2 / dist (ptM B C) A ^ 2 * dist (ptM B C) A := by
      rw [dist_comm, Complex.dist_eq, ptU, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht, ← Complex.dist_eq, dist_comm A]
    rw [h1]
    field_simp

/-- `cau6.a.end` of `Ngay_2.tex`: `U ∉ BC`. -/
theorem ptU_notMem {A B C : ℂ} (h : AcuteAtA A B C) : ptU A B C ∉ line[ℝ, B, C] := by
  intro hU
  have hr := (rad_eq h).2.2
  have hd : 0 < dist (ptM B C) A := hr.trans (rad_lt_dist h)
  have hM : ptM B C ∈ line[ℝ, B, C] := AffineMap.lineMap_mem_affineSpan_pair _ B C
  have ht : rad B C ^ 2 / dist (ptM B C) A ^ 2 ≠ 0 := by positivity
  refine affineIndependent_iff_not_collinear_set.1 h.indep
    (collinear_insert_of_mem_affineSpan_pair ?_)
  have hA := AffineMap.lineMap_mem (rad B C ^ 2 / dist (ptM B C) A ^ 2)⁻¹ hM hU
  convert hA using 1
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ptU, add_sub_cancel_left,
    ← Complex.real_smul, smul_smul, inv_mul_cancel₀ ht, one_smul, sub_add_cancel]

end VMO2027.Ngay2
