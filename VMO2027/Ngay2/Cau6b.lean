import VMO2027.Ngay2.Cau6a
import VMO2027.Lib.PedalCircle

/-!
# Câu 6b of `Ngay_2.tex`

Conventions: see `Cau6Setup`. The line `ℓ = XY` is `line[ℝ, X, Y]`; `F_P`, the projection of `P` onto
`ℓ`, is described by `IsFoot F P line[ℝ, X, Y]`. Angles between lines, modulo `180°`, are compared
through `2 • ang`.
-/

set_option autoImplicit false

open EuclideanGeometry ComplexConjugate

namespace VMO2027.Ngay2

/-- The points `P` asked for in `cau6.b.def` of `Ngay_2.tex`: there is a fixed circle (centre `J`,
radius `R > 0`) that contains the projection of `P` onto `XY` for every position of `d₁, d₂`. -/
def IsGood (A B C P : ℂ) : Prop :=
  ∃ (J : ℂ) (R : ℝ), 0 < R ∧ ∀ (d₁ d₂ : AffineSubspace ℝ ℂ) (X Y : ℂ), Config A B C d₁ d₂ X Y →
    ∀ F, IsFoot F P line[ℝ, X, Y] → F ∈ Metric.sphere J R

/-- The point `V` of `cau6.b.V` of `Ngay_2.tex`: the reflection of `U` in the line `BC`. -/
noncomputable def ptV (A B C : ℂ) : ℂ := EuclideanGeometry.reflection line[ℝ, B, C] (ptU A B C)

/-- The midpoint `K` of `UV` of `cau6.b.V` of `Ngay_2.tex`. -/
noncomputable def ptK (A B C : ℂ) : ℂ := midpoint ℝ (ptU A B C) (ptV A B C)

/-- The angle `θ = (AM, BC)` of `cau6.eq2` of `Ngay_2.tex`, as a real number in `(−π, π]`. -/
noncomputable def theta (A B C : ℂ) : ℝ := Complex.arg (conj (ptM B C - A) * (C - B))

/-- The rotation `R` of vectors by the angle `2θ` of `cau6.b.rotation` of `Ngay_2.tex`. -/
noncomputable def rot (A B C z : ℂ) : ℂ := Complex.exp ((2 * theta A B C : ℝ) * Complex.I) * z

/-! ### Auxiliary: coordinates

Origin at `M`, `a = A − M` and `s = (C − M)/(A − M) = σ + δ i`. Then `U = M + |s|² a`,
`V = M + s² a`, `K = M + σ s a`, and the line `ℓ` of the position `w` has the direction
`u = s a + w ā` and contains `U + δ i u`, the projection of `U`. -/

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: the direction of the line `XY` in coordinates. -/
lemma mem_direction_iff {X Y v : ℂ} :
    v ∈ (line[ℝ, X, Y]).direction ↔ ∃ t : ℝ, v = t * (Y - X) := by
  rw [direction_affineSpan, mem_vectorSpan_pair_rev]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: the midpoint in coordinates. -/
lemma midpoint_eq (X Y : ℂ) : midpoint ℝ X Y = (X + Y) / 2 := by
  rw [midpoint_eq_smul_add]
  simp
  ring

/-- Auxiliary for `cau6.b.gamma` of `Ngay_2.tex`: the reflection in a line in terms of the
projection. -/
lemma reflection_eq_of_isFoot {F P X Y : ℂ} (hF : IsFoot F P line[ℝ, X, Y]) :
    EuclideanGeometry.reflection line[ℝ, X, Y] P = 2 * F - P := by
  rw [EuclideanGeometry.reflection_apply', ← (isFoot_iff_eq_orthogonalProjection F P _).1 hF]
  simp
  ring

/-- Auxiliary for `cau6.b.rotation` of `Ngay_2.tex`: `z ↦ i q` is perpendicular to `q`. -/
lemma inner_I_mul (q : ℂ) (r c : ℝ) : inner ℝ ((r : ℂ) * Complex.I * q) ((c : ℂ) * q) = 0 := by
  simp [Complex.inner]
  ring

/-- Auxiliary for `cau6.b.rotation` of `Ngay_2.tex`: the reflection `P'` of `P` in `XY` satisfies
`XP' / XY = conj (XP / XY)`. -/
lemma reflection_eq {X Y P P' : ℂ} (hXY : X ≠ Y)
    (H : (P' - X) * conj (Y - X) = (Y - X) * conj (P - X)) :
    EuclideanGeometry.reflection line[ℝ, X, Y] P = P' := by
  have hq : Y - X ≠ 0 := sub_ne_zero.2 hXY.symm
  have hq' : conj (Y - X) ≠ 0 := (map_ne_zero _).2 hq
  obtain ⟨z, hz⟩ : ∃ z : ℂ, P - X = z * (Y - X) := ⟨(P - X) / (Y - X), by field_simp⟩
  have hP' : P' - X = conj z * (Y - X) := by
    apply mul_right_cancel₀ hq'
    rw [H, hz, map_mul]
    ring
  have hF : IsFoot (X + (z.re : ℂ) * (Y - X)) P line[ℝ, X, Y] := by
    refine ⟨mem_line_iff.2 ⟨z.re, rfl⟩, fun v hv => ?_⟩
    obtain ⟨c, rfl⟩ := mem_direction_iff.1 hv
    rw [← inner_I_mul (Y - X) z.im c]
    congr 1
    linear_combination hz + (Y - X) * (Complex.re_add_im z).symm
  rw [reflection_eq_of_isFoot hF]
  have h1 : conj z = z.re - z.im * Complex.I := by
    apply Complex.ext <;> simp
  linear_combination -hz - hP' - (Y - X) * h1 - (Y - X) * (Complex.re_add_im z).symm

/-- Auxiliary for `cau6.b.two` of `Ngay_2.tex`: if `U + n ∈ XY` and `n ≠ 0` is perpendicular to
`XY`, then the projection of `P` is `U + n + ((P − U) − ⟨n, P − U⟩/|n|² · n)`. -/
lemma isFoot_iff_of_normal {X Y U n P F : ℂ} {c : ℝ} (hc : c ≠ 0) (hn : n ≠ 0)
    (hq : Y - X = c * Complex.I * n) (hm : U + n ∈ line[ℝ, X, Y]) :
    IsFoot F P line[ℝ, X, Y] ↔
      F = U + n + ((P - U) - (inner ℝ n (P - U) / ‖n‖ ^ 2) • n) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, P - U = z * n := ⟨(P - U) / n, by field_simp⟩
  have hin : inner ℝ n (P - U) / ‖n‖ ^ 2 = z.re := by
    have hn2 : ‖n‖ ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff hn2, hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.inner]
    ring
  have hG : IsFoot (U + n + ((P - U) - (inner ℝ n (P - U) / ‖n‖ ^ 2) • n)) P line[ℝ, X, Y] := by
    rw [hin, Complex.real_smul]
    constructor
    · obtain ⟨t, ht⟩ := mem_line_iff.1 hm
      refine mem_line_iff.2 ⟨t + z.im / c, ?_⟩
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
      push_cast
      have : (z.im / c : ℂ) * (Y - X) = z.im * Complex.I * n := by
        rw [hq]; field_simp
      linear_combination ht + hz - this + n * (Complex.re_add_im z).symm
    · intro v hv
      obtain ⟨e, rfl⟩ := mem_direction_iff.1 hv
      rw [hq]
      have h0 : P - (U + n + (P - U - (z.re : ℂ) * n)) = ((z.re - 1 : ℝ) : ℂ) * n := by
        push_cast; ring
      rw [h0]
      simp [Complex.inner]
      ring
  constructor
  · intro h
    rw [(isFoot_iff_eq_orthogonalProjection _ _ _).1 h]
    exact ((isFoot_iff_eq_orthogonalProjection _ _ _).1 hG).symm
  · rintro rfl
    exact hG

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: the coordinates `a = A − M`, `σ + δ i = (C − M)/a` of
the triangle. -/
structure NF (A B C M a : ℂ) (σ δ : ℝ) : Prop where
  /-- `a = A − M ≠ 0` -/
  ha : a ≠ 0
  /-- `A ∉ BC` -/
  hδ : δ ≠ 0
  /-- `r < MA` -/
  hlt : σ ^ 2 + δ ^ 2 < 1
  /-- the point `A` -/
  hA : A = M + a
  /-- the point `B` -/
  hB : B = M - (σ + δ * Complex.I) * a
  /-- the point `C` -/
  hC : C = M + (σ + δ * Complex.I) * a

section
variable {A B C M a : ℂ} {σ δ : ℝ}

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: the midpoint `M` in coordinates. -/
lemma NF.ptM_eq (h : NF A B C M a σ δ) : ptM B C = M := by
  rw [ptM, midpoint_eq, h.hB, h.hC]; ring

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: `|s|² = σ² + δ²`. -/
lemma normSq_s (σ δ : ℝ) : ‖(σ + δ * Complex.I : ℂ)‖ ^ 2 = σ ^ 2 + δ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: the radius `r` in coordinates. -/
lemma NF.rad_eq (h : NF A B C M a σ δ) : rad B C = ‖(σ + δ * Complex.I : ℂ)‖ * ‖a‖ := by
  rw [rad, h.ptM_eq, h.hB, dist_eq_norm, ← norm_mul]; congr 1; ring

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: the point `U` in coordinates. -/
lemma NF.ptU_eq (h : NF A B C M a σ δ) : ptU A B C = M + (σ ^ 2 + δ ^ 2 : ℝ) * a := by
  have ha : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 h.ha
  have : rad B C ^ 2 / dist (ptM B C) A ^ 2 = σ ^ 2 + δ ^ 2 := by
    rw [h.rad_eq, h.ptM_eq, h.hA, dist_eq_norm, mul_pow, normSq_s]
    rw [show M - (M + a) = -a by ring, norm_neg]
    field_simp
  rw [ptU, this, h.ptM_eq, h.hA]; ring

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: `s ≠ 0`. -/
lemma NF.s_ne (h : NF A B C M a σ δ) : (σ + δ * Complex.I : ℂ) ≠ 0 := by
  intro h0
  exact h.hδ (by simpa using congrArg Complex.im h0)

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: `s̄ ≠ 0`. -/
lemma NF.s_ne' (h : NF A B C M a σ δ) : (σ - δ * Complex.I : ℂ) ≠ 0 := by
  intro h0
  exact h.hδ (by simpa using congrArg Complex.im h0)

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: `B ≠ C`. -/
lemma NF.B_ne_C (h : NF A B C M a σ δ) : B ≠ C := by
  rw [h.hB, h.hC]
  intro h0
  have : (σ + δ * Complex.I : ℂ) * a = 0 := by linear_combination -h0 / 2
  exact mul_ne_zero h.s_ne h.ha this

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: the point `V` in coordinates. -/
lemma NF.ptV_eq (h : NF A B C M a σ δ) : ptV A B C = M + (σ + δ * Complex.I) ^ 2 * a := by
  rw [ptV]
  apply reflection_eq h.B_ne_C
  rw [h.ptU_eq, h.hB, h.hC]
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  linear_combination (-2 * a * conj a * (σ + δ * Complex.I) * δ ^ 2) * Complex.I_sq

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: the point `K` in coordinates. -/
lemma NF.ptK_eq (h : NF A B C M a σ δ) : ptK A B C = M + σ * (σ + δ * Complex.I) * a := by
  rw [ptK, midpoint_eq, h.ptU_eq, h.ptV_eq]
  push_cast
  linear_combination (δ ^ 2 * a / 2) * Complex.I_sq

/-- Auxiliary for `cau6.eq2` of `Ngay_2.tex`: the number whose argument is `θ`. -/
lemma NF.theta_eq (h : NF A B C M a σ δ) :
    conj (ptM B C - A) * (C - B) = ((2 * ‖a‖ ^ 2 : ℝ) : ℂ) * -(σ + δ * Complex.I) := by
  rw [h.ptM_eq, h.hA, h.hB, h.hC]
  push_cast
  rw [← Complex.mul_conj']
  simp only [map_add, map_sub]
  ring

/-- Auxiliary for `cau6.eq2` of `Ngay_2.tex`: `θ = arg(−s)`. -/
lemma NF.theta_eq' (h : NF A B C M a σ δ) :
    theta A B C = Complex.arg (-(σ + δ * Complex.I)) := by
  have ha : 0 < ‖a‖ := norm_pos_iff.2 h.ha
  rw [theta, h.theta_eq, Complex.arg_real_mul _ (by positivity)]

/-- Auxiliary for `cau6.b.gamma` of `Ngay_2.tex`: `r |sin θ| = |δ| |a|`. -/
lemma NF.radius (h : NF A B C M a σ δ) :
    rad B C * |Real.sin (theta A B C)| = |δ| * ‖a‖ := by
  have hs : ‖(σ + δ * Complex.I : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 h.s_ne
  rw [h.theta_eq', Complex.sin_arg, h.rad_eq, norm_neg, abs_div, abs_norm]
  have : (-(σ + δ * Complex.I : ℂ)).im = -δ := by simp
  rw [this, abs_neg]
  field_simp

/-- Auxiliary for `cau6.b.rotation` of `Ngay_2.tex`: the rotation by `2θ` is multiplication by
`s / s̄`. -/
lemma NF.rot_eq (h : NF A B C M a σ δ) (z z' : ℂ)
    (H : z' * (σ - δ * Complex.I) = (σ + δ * Complex.I) * z) : rot A B C z = z' := by
  set t := theta A B C with ht
  set e := Complex.exp (t * Complex.I) with he
  have h1 : (‖(σ + δ * Complex.I : ℂ)‖ : ℂ) * e = -(σ + δ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (-(σ + δ * Complex.I))
    rwa [norm_neg, ← h.theta_eq'] at this
  have h2 : (‖(σ + δ * Complex.I : ℂ)‖ : ℂ) * conj e = -(σ - δ * Complex.I) := by
    have := congrArg conj h1
    simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I] at this
    linear_combination this
  have h3 : e * conj e = 1 := by
    rw [Complex.mul_conj', he, Complex.norm_exp_ofReal_mul_I]; simp
  have h4 : Complex.exp ((2 * t : ℝ) * Complex.I) = e * e := by
    rw [he, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [rot, ← ht, h4]
  apply mul_right_cancel₀ h.s_ne'
  rw [H]
  linear_combination (e * e * z) * h2 - z * h1 -
    ((‖(σ + δ * Complex.I : ℂ)‖ : ℂ) * e * z) * h3

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: the direction `u = s a + w ā` of `ℓ` is not zero. -/
lemma NF.u_ne (h : NF A B C M a σ δ) {w : ℂ} (hw : ‖w‖ = 1) :
    (σ + δ * Complex.I) * a + w * conj a ≠ 0 := by
  intro h0
  have h1 : (σ + δ * Complex.I) * a = -(w * conj a) := by linear_combination h0
  have h2 := congrArg norm h1
  rw [norm_neg, norm_mul, norm_mul, hw, Complex.norm_conj] at h2
  have h3 : ‖(σ + δ * Complex.I : ℂ)‖ = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.2 h.ha) h2
  have h4 := normSq_s σ δ
  rw [h3] at h4
  linarith [h.hlt]

/-- Auxiliary for `cau6.b.circle` of `Ngay_2.tex`: a position of `d₁, d₂` in coordinates. -/
lemma NF.config (h : NF A B C M a σ δ) {d₁ d₂ : AffineSubspace ℝ ℂ} {X Y : ℂ}
    (hc : Config A B C d₁ d₂ X Y) : ∃ w u : ℂ, ‖w‖ = 1 ∧ u ≠ 0 ∧
      u = (σ + δ * Complex.I) * a + w * conj a ∧
      midpoint ℝ X Y = M - w * (σ - δ * Complex.I) * conj a ∧
      X = midpoint ℝ X Y - u ∧ Y = midpoint ℝ X Y + u := by
  obtain ⟨w, hw, -, hX, hY⟩ := hc.param
  refine ⟨w, _, hw, h.u_ne hw, rfl, ?_, ?_, ?_⟩ <;>
  · rw [midpoint_eq, hX, hY, h.hA, h.hB, h.hC]
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

/-- Auxiliary for `cau6.b.gamma` of `Ngay_2.tex`: the projection `F_P` for a position `w` of
`d₁, d₂`, with `n = UF_U = δ i u`. -/
lemma NF.isFoot_iff (h : NF A B C M a σ δ) {X Y w u : ℂ} (hu0 : u ≠ 0)
    (hu : u = (σ + δ * Complex.I) * a + w * conj a)
    (hN : midpoint ℝ X Y = M - w * (σ - δ * Complex.I) * conj a)
    (hX : X = midpoint ℝ X Y - u) (hY : Y = midpoint ℝ X Y + u) (P F : ℂ) :
    IsFoot F P line[ℝ, X, Y] ↔
      F = ptU A B C + δ * Complex.I * u + ((P - ptU A B C) -
        (inner ℝ (δ * Complex.I * u) (P - ptU A B C) / ‖δ * Complex.I * u‖ ^ 2) •
          (δ * Complex.I * u)) := by
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast h.hδ
  refine isFoot_iff_of_normal (c := -2 / δ) (div_ne_zero (by norm_num) h.hδ)
    (mul_ne_zero (mul_ne_zero hδ Complex.I_ne_zero) hu0) ?_ ?_
  · have h1 : Y - X = 2 * u := by linear_combination hY - hX
    rw [h1]
    push_cast
    field_simp
    linear_combination Complex.I_sq
  · refine mem_line_iff.2 ⟨(1 + σ) / 2, ?_⟩
    have h1 : Y - X = 2 * u := by linear_combination hY - hX
    rw [h1, h.ptU_eq]
    push_cast
    linear_combination -hX - hN + (δ * Complex.I - σ) * hu + (δ ^ 2 * a) * Complex.I_sq

/-- Auxiliary for `cau6.b.two` of `Ngay_2.tex`: every `n` with `|n − k| = |δ||a|`, where
`k = K − U`, is the vector `UF_U` of a position of `d₁, d₂`. -/
lemma NF.exists_config (h : NF A B C M a σ δ) {n : ℂ}
    (hn : ‖n - (ptK A B C - ptU A B C)‖ = |δ| * ‖a‖) :
    ∃ (d₁ d₂ : AffineSubspace ℝ ℂ) (X Y : ℂ) (c : ℝ), Config A B C d₁ d₂ X Y ∧ n ≠ 0 ∧ c ≠ 0 ∧
      Y - X = c * Complex.I * n ∧
      midpoint ℝ X Y = ptU A B C + (1 + (σ / δ : ℝ) * Complex.I) * n ∧
      ∀ P F, IsFoot F P line[ℝ, X, Y] ↔
        F = ptU A B C + n + ((P - ptU A B C) -
          (inner ℝ n (P - ptU A B C) / ‖n‖ ^ 2) • n) := by
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast h.hδ
  have ha' : conj a ≠ 0 := by simpa using h.ha
  have hI := Complex.I_ne_zero
  have hk : ptK A B C - ptU A B C = δ * Complex.I * ((σ + δ * Complex.I) * a) := by
    rw [h.ptK_eq, h.ptU_eq]; push_cast
    linear_combination (-(δ ^ 2 * a)) * Complex.I_sq
  rw [hk] at hn
  set w := (n - δ * Complex.I * ((σ + δ * Complex.I) * a)) / (δ * Complex.I * conj a) with hwdef
  have hd : δ * Complex.I * conj a ≠ 0 := mul_ne_zero (mul_ne_zero hδ hI) ha'
  have hw : ‖w‖ = 1 := by
    rw [hwdef, norm_div, hn, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
      Complex.norm_conj, Real.norm_eq_abs, mul_one, div_self]
    exact mul_ne_zero (abs_ne_zero.2 h.hδ) (norm_ne_zero_iff.2 h.ha)
  have hwn : w * (δ * Complex.I * conj a) = n - δ * Complex.I * ((σ + δ * Complex.I) * a) := by
    rw [hwdef, div_mul_cancel₀ _ hd]
  obtain ⟨d₁, d₂, hc⟩ := VMO2027.Ngay2.exists_config A B C hw
  set X := B + w * conj (B - A) with hXd
  set Y := C - w * conj (C - A) with hYd
  have hu0 := h.u_ne hw
  set u := (σ + δ * Complex.I) * a + w * conj a with hu
  have hnu : n = δ * Complex.I * u := by rw [hu]; linear_combination -hwn
  have hN : midpoint ℝ X Y = M - w * (σ - δ * Complex.I) * conj a := by
    rw [midpoint_eq, hXd, hYd, h.hA, h.hB, h.hC]
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hX : X = midpoint ℝ X Y - u := by
    rw [midpoint_eq, hXd, hYd, h.hA, h.hB, h.hC, hu]
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hY : Y = midpoint ℝ X Y + u := by
    rw [midpoint_eq, hXd, hYd, h.hA, h.hB, h.hC, hu]
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h1 : Y - X = 2 * u := by linear_combination hY - hX
  refine ⟨d₁, d₂, X, Y, -2 / δ, hc, ?_, div_ne_zero (by norm_num) h.hδ, ?_, ?_, ?_⟩
  · rw [hnu]; exact mul_ne_zero (mul_ne_zero hδ hI) hu0
  · rw [h1, hnu]
    push_cast
    field_simp
    linear_combination Complex.I_sq
  · have h2 : (1 + ((σ / δ : ℝ) : ℂ) * Complex.I) * n = (δ * Complex.I - σ) * u := by
      rw [hnu]
      push_cast
      field_simp
      linear_combination σ * Complex.I_sq
    rw [hN, h2, h.ptU_eq, hu]
    push_cast
    linear_combination (-(δ ^ 2 * a)) * Complex.I_sq
  · intro P F
    rw [hnu]
    exact h.isFoot_iff hu0 hu hN hX hY P F

end

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: every triangle with `∠BAC < 90°` has such
coordinates. -/
lemma AcuteAtA.nf {A B C : ℂ} (h : AcuteAtA A B C) : ∃ M a σ δ, NF A B C M a σ δ := by
  have h1 := rad_lt_dist h
  have h2 := ptU_notMem h
  have hr : 0 ≤ rad B C := dist_nonneg
  have ha : A - ptM B C ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0, dist_self] at h1
    exact absurd h1 (not_lt.2 hr)
  have hCB : ptM B C = (B + C) / 2 := midpoint_eq B C
  set M := ptM B C with hM
  set a := A - M with had
  set s := (C - M) / a with hs
  have hsa : s * a = C - M := by rw [hs, div_mul_cancel₀ _ ha]
  have hse : (s.re + s.im * Complex.I : ℂ) = s := Complex.re_add_im s
  have hB : B = M - s * a := by rw [hsa]; linear_combination -2 * hCB
  have hrad : rad B C = ‖s‖ * ‖a‖ := by
    rw [rad, ← hM, dist_eq_norm, ← norm_mul]; congr 1; linear_combination -hB
  have hdist : dist M A = ‖a‖ := by rw [dist_comm, dist_eq_norm]
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine ⟨M, a, s.re, s.im, ha, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply h2
    have hs' : s = (s.re : ℂ) := by rw [← hse, h0]; simp
    have hns : ‖s‖ ^ 2 = s.re ^ 2 := by
      have := normSq_s s.re s.im
      rw [hse, h0] at this
      simpa using this
    have hU : ptU A B C = M + ((s.re ^ 2 : ℝ) : ℂ) * a := by
      rw [ptU, ← hM, hrad, hdist, mul_pow, mul_div_assoc, div_self (by positivity), mul_one, hns]
    refine mem_line_iff.2 ⟨(s.re + 1) / 2, ?_⟩
    rw [hU]
    have hC : C = M + s * a := by linear_combination -hsa
    have h3 : C - B = 2 * (s * a) := by linear_combination hC - hB
    rw [h3]
    push_cast
    linear_combination -hB - (s.re * a) * hs'
  · rw [hrad, hdist] at h1
    have h3 : ‖s‖ < 1 := by
      by_contra h4
      nlinarith
    have h4 := normSq_s s.re s.im
    rw [hse] at h4
    rw [← h4]
    have := norm_nonneg s
    nlinarith
  · rw [had]; ring
  · rw [hse]; exact hB
  · rw [hse]; linear_combination -hsa

section
variable {A B C M a : ℂ} {σ δ : ℝ}

/-- Auxiliary for `cau6.b.two` of `Ngay_2.tex`: the vector `k = UK` in coordinates. -/
lemma NF.K_sub_U (h : NF A B C M a σ δ) :
    ptK A B C - ptU A B C = δ * Complex.I * ((σ + δ * Complex.I) * a) := by
  rw [h.ptK_eq, h.ptU_eq]
  push_cast
  linear_combination (-(δ ^ 2 * a)) * Complex.I_sq

/-- Auxiliary for `cau6.b.two` of `Ngay_2.tex`: `U` is inside `Γ`. -/
lemma NF.norm_k_lt (h : NF A B C M a σ δ) : ‖ptK A B C - ptU A B C‖ < |δ| * ‖a‖ := by
  have h1 := normSq_s σ δ
  have h2 : ‖(σ + δ * Complex.I : ℂ)‖ < 1 := by
    have := norm_nonneg (σ + δ * Complex.I : ℂ)
    have := h.hlt
    nlinarith
  have h3 : 0 < |δ| * ‖a‖ := mul_pos (abs_pos.2 h.hδ) (norm_pos_iff.2 h.ha)
  rw [h.K_sub_U, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, mul_one]
  nlinarith

/-- Auxiliary for `cau6.eq2` of `Ngay_2.tex`: `NU = s̄ u`. -/
lemma NF.U_sub_N (h : NF A B C M a σ δ) {N w u : ℂ}
    (hu : u = (σ + δ * Complex.I) * a + w * conj a)
    (hN : N = M - w * (σ - δ * Complex.I) * conj a) :
    ptU A B C - N = (σ - δ * Complex.I) * u := by
  rw [h.ptU_eq]
  push_cast
  linear_combination -hN - (σ - δ * Complex.I) * hu + (δ ^ 2 * a) * Complex.I_sq

/-- Auxiliary for `cau6.b.rotation` of `Ngay_2.tex`: `NU' = s u`. -/
lemma NF.reflection_U (h : NF A B C M a σ δ) {X Y N w u : ℂ} (hu0 : u ≠ 0)
    (hu : u = (σ + δ * Complex.I) * a + w * conj a)
    (hN : N = M - w * (σ - δ * Complex.I) * conj a) (hX : X = N - u) (hY : Y = N + u) :
    EuclideanGeometry.reflection line[ℝ, X, Y] (ptU A B C) = N + (σ + δ * Complex.I) * u := by
  have h0 := h.U_sub_N hu hN
  have e1 : ptU A B C - X = (1 + (σ - δ * Complex.I)) * u := by linear_combination h0 - hX
  have e2 : Y - X = 2 * u := by linear_combination hY - hX
  have e3 : N + (σ + δ * Complex.I) * u - X = (1 + (σ + δ * Complex.I)) * u := by
    linear_combination -hX
  apply reflection_eq
  · intro hXY
    rw [hXY, sub_self] at e2
    exact hu0 (by linear_combination -e2 / 2)
  · rw [e1, e2, e3]
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring

/-- Auxiliary for `cau6.b.V` of `Ngay_2.tex`: the vector `BC` in coordinates. -/
lemma NF.C_sub_B (h : NF A B C M a σ δ) : C - B = 2 * ((σ + δ * Complex.I) * a) := by
  rw [h.hB, h.hC]; ring

end

/-- Auxiliary for `cau6.b.gamma` of `Ngay_2.tex`: a midline is half of the third side. -/
lemma dist_midpoint_half (P Q S : ℂ) :
    dist (midpoint ℝ P Q) (midpoint ℝ P S) = dist Q S / 2 := by
  rw [midpoint_eq, midpoint_eq, dist_eq_norm, dist_eq_norm,
    show (P + Q) / 2 - (P + S) / 2 = (Q - S) / 2 by ring, norm_div]
  simp

/-! ### The motion of `N` and the constant angle -/

/-- `cau6.b.circle` of `Ngay_2.tex`: `MN = ½(BX + CY) = ½ρ(AB − AC) = ρ(MB)`, as vectors. -/
theorem MN_eq {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (hc : Config A B C d₁ d₂ X Y) :
    midpoint ℝ X Y - ptM B C = (1 / 2 : ℝ) • ((X - B) + (Y - C)) ∧
      midpoint ℝ X Y - ptM B C = (1 / 2 : ℝ) • d₁.direction.reflection ((B - A) - (C - A)) ∧
      midpoint ℝ X Y - ptM B C = d₁.direction.reflection (B - ptM B C) := by
  obtain ⟨w, -, hρ, hX, hY⟩ := hc.param
  refine ⟨?_, ?_, ?_⟩
  · rw [midpoint_eq, ptM, midpoint_eq, Complex.real_smul]
    push_cast
    ring
  · rw [midpoint_eq, ptM, midpoint_eq, hρ, Complex.real_smul, hX, hY]
    simp only [map_sub]
    push_cast
    ring
  · rw [midpoint_eq, ptM, midpoint_eq, hρ, hX, hY]
    simp only [map_sub, map_add, map_div₀, map_ofNat]
    ring

/-- `cau6.b.circle` of `Ngay_2.tex`: `N` runs over the whole circle `ω` with centre `M` and
radius `r`. -/
theorem N_range (A B C : ℂ) :
    {N : ℂ | ∃ (d₁ d₂ : AffineSubspace ℝ ℂ) (X Y : ℂ), Config A B C d₁ d₂ X Y ∧
      N = midpoint ℝ X Y} = Metric.sphere (ptM B C) (rad B C) := by
  have key : ∀ w : ℂ, midpoint ℝ (B + w * conj (B - A)) (C - w * conj (C - A)) =
      ptM B C + w * conj (B - ptM B C) := by
    intro w
    rw [midpoint_eq, ptM, midpoint_eq]
    simp only [map_sub, map_add, map_div₀, map_ofNat]
    ring
  ext N
  simp only [Set.mem_setOf_eq, Metric.mem_sphere]
  constructor
  · rintro ⟨d₁, d₂, X, Y, hc, rfl⟩
    rw [dist_eq_norm, (MN_eq hc).2.2, LinearIsometryEquiv.norm_map, rad, dist_comm, dist_eq_norm]
  · intro hN
    rw [rad, dist_comm (ptM B C) B, dist_eq_norm, dist_eq_norm] at hN
    by_cases h0 : B - ptM B C = 0
    · obtain ⟨d₁, d₂, hc⟩ := exists_config A B C (w := 1) (by simp)
      refine ⟨d₁, d₂, _, _, hc, ?_⟩
      rw [key, h0]
      rw [h0, norm_zero, norm_eq_zero] at hN
      simp only [map_zero, mul_zero, add_zero]
      exact sub_eq_zero.1 hN
    · have h1 : conj (B - ptM B C) ≠ 0 := (map_ne_zero _).2 h0
      have hw : ‖(N - ptM B C) / conj (B - ptM B C)‖ = 1 := by
        rw [norm_div, Complex.norm_conj, hN, div_self (norm_ne_zero_iff.2 h0)]
      obtain ⟨d₁, d₂, hc⟩ := exists_config A B C hw
      refine ⟨d₁, d₂, _, _, hc, ?_⟩
      rw [key, div_mul_cancel₀ _ h1]
      ring

/-- `cau6.eq2` of `Ngay_2.tex`: `Φ(M) = N`. -/
theorem Phi_M {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) : Phi A B C X (ptM B C) = midpoint ℝ X Y := by
  obtain ⟨-, h1, h2⟩ := Phi_C h hc
  have h3 : Phi A B C X (ptM B C) = (Phi A B C X B + Phi A B C X C) / 2 := by
    simp only [Phi, directSim, ptM, midpoint_eq]
    ring
  rw [h3, h1, h2, midpoint_eq]

/-- `cau6.eq2` of `Ngay_2.tex`, equation (2): `(NU, ℓ) ≡ (MU, BC) ≡ θ` modulo `180°`, where
`θ = (AM, BC)`. -/
theorem eq_two {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) :
    (2 : ℤ) • ang (ptU A B C - midpoint ℝ X Y) (Y - X) =
        (2 : ℤ) • ang (ptU A B C - ptM B C) (C - B) ∧
      (2 : ℤ) • ang (ptU A B C - ptM B C) (C - B) = (2 : ℤ) • (theta A B C : Real.Angle) ∧
      (theta A B C : Real.Angle) = ang (ptM B C - A) (C - B) := by
  have h3 : (theta A B C : Real.Angle) = ang (ptM B C - A) (C - B) := by rw [ang_eq_arg, theta]
  obtain ⟨M, a, σ, δ, nf⟩ := h.nf
  obtain ⟨w, u, -, hu0, hu, hN, hX, hY⟩ := nf.config hc
  have e2 : Y - X = 2 * u := by linear_combination hY - hX
  have hs : σ ^ 2 + δ ^ 2 ≠ 0 := by
    have := nf.hδ
    positivity
  have hs' : (σ ^ 2 + δ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hs
  have ha : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 nf.ha
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  have hu'' : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hu'
  have h4 : conj (ptU A B C - ptM B C) * (C - B) =
      2 * (σ ^ 2 + δ ^ 2) * ‖a‖ ^ 2 * (σ + δ * Complex.I) := by
    rw [nf.C_sub_B, nf.ptM_eq, nf.ptU_eq, add_sub_cancel_left, map_mul, Complex.conj_ofReal,
      ← Complex.mul_conj']
    push_cast
    ring
  have h5 : conj (ptU A B C - midpoint ℝ X Y) * (Y - X) =
      2 * ‖u‖ ^ 2 * (σ + δ * Complex.I) := by
    rw [nf.U_sub_N hu hN, e2, ← Complex.mul_conj']
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  refine ⟨?_, ?_, h3⟩
  · refine two_zsmul_ang_eq (r := (σ ^ 2 + δ ^ 2) * ‖a‖ ^ 2 / ‖u‖ ^ 2) (by positivity) ?_
    rw [h4, h5]
    push_cast
    field_simp
  · rw [h3]
    refine two_zsmul_ang_eq (r := -1 / (σ ^ 2 + δ ^ 2)) (div_ne_zero (by norm_num) hs) ?_
    rw [h4, nf.theta_eq]
    push_cast
    field_simp

/-- `cau6.b.two` of `Ngay_2.tex`: `θ ≢ 0` modulo `180°`, i.e. `sin θ ≠ 0`. -/
theorem sin_theta_ne_zero {A B C : ℂ} (h : AcuteAtA A B C) : Real.sin (theta A B C) ≠ 0 := by
  obtain ⟨M, a, σ, δ, nf⟩ := h.nf
  intro h0
  have h1 := nf.radius
  rw [h0, abs_zero, mul_zero] at h1
  exact mul_ne_zero (abs_ne_zero.2 nf.hδ) (norm_ne_zero_iff.2 nf.ha) h1.symm

/-! ### `U` and `V` have the required property -/

/-- `cau6.b.rotation` of `Ngay_2.tex`: `NU' = R(NU)` and `MV = R(MU)`, where `U'` is the reflection of
`U` in `ℓ`. -/
theorem rotation_eqs {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) :
    EuclideanGeometry.reflection line[ℝ, X, Y] (ptU A B C) - midpoint ℝ X Y =
        rot A B C (ptU A B C - midpoint ℝ X Y) ∧
      ptV A B C - ptM B C = rot A B C (ptU A B C - ptM B C) := by
  obtain ⟨M, a, σ, δ, nf⟩ := h.nf
  obtain ⟨w, u, -, hu0, hu, hN, hX, hY⟩ := nf.config hc
  constructor
  · rw [nf.reflection_U hu0 hu hN hX hY, nf.U_sub_N hu hN,
      nf.rot_eq _ ((σ + δ * Complex.I) * u) (by ring)]
    ring
  · symm
    apply nf.rot_eq
    rw [nf.ptV_eq, nf.ptU_eq, nf.ptM_eq]
    push_cast
    linear_combination (-(σ + δ * Complex.I) * a * δ ^ 2) * Complex.I_sq

/-- `cau6.b.rotation` of `Ngay_2.tex`: `VU' = MN + R(NU − MU) = MN − R(MN)`, as vectors. -/
theorem VU'_eq {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) :
    EuclideanGeometry.reflection line[ℝ, X, Y] (ptU A B C) - ptV A B C =
        (midpoint ℝ X Y - ptM B C) +
          rot A B C ((ptU A B C - midpoint ℝ X Y) - (ptU A B C - ptM B C)) ∧
      EuclideanGeometry.reflection line[ℝ, X, Y] (ptU A B C) - ptV A B C =
        (midpoint ℝ X Y - ptM B C) - rot A B C (midpoint ℝ X Y - ptM B C) := by
  obtain ⟨h1, h2⟩ := rotation_eqs h hc
  simp only [rot] at h1 h2 ⊢
  constructor <;> linear_combination h1 - h2

/-- `cau6.b.rotation` of `Ngay_2.tex`: a vector `z` and its image under the rotation by `2θ` differ
by a vector of length `2‖z‖|sin θ|`; the tex uses `‖z‖ = MN = r`. -/
theorem norm_sub_rot (A B C z : ℂ) :
    ‖z - rot A B C z‖ = 2 * ‖z‖ * |Real.sin (theta A B C)| := by
  have h1 := Complex.norm_exp_I_mul_ofReal_sub_one (2 * theta A B C)
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two, mul_comm Complex.I] at h1
  rw [rot, show z - Complex.exp ((2 * theta A B C : ℝ) * Complex.I) * z =
    -((Complex.exp ((2 * theta A B C : ℝ) * Complex.I) - 1) * z) by ring, norm_neg, norm_mul, h1]
  ring

/-- `cau6.b.rotation` of `Ngay_2.tex`: `UV' = VU' = 2r|sin θ|`, where `V'` is the reflection of `V`
in `ℓ`. -/
theorem UV'_eq {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) :
    dist (ptU A B C) (EuclideanGeometry.reflection line[ℝ, X, Y] (ptV A B C)) =
        dist (ptV A B C) (EuclideanGeometry.reflection line[ℝ, X, Y] (ptU A B C)) ∧
      dist (ptV A B C) (EuclideanGeometry.reflection line[ℝ, X, Y] (ptU A B C)) =
        2 * rad B C * |Real.sin (theta A B C)| := by
  constructor
  · rw [EuclideanGeometry.dist_reflection, dist_comm]
  · rw [dist_comm, dist_eq_norm, (VU'_eq h hc).2, norm_sub_rot, (MN_eq hc).2.2,
      LinearIsometryEquiv.norm_map, rad, dist_comm (ptM B C) B, dist_eq_norm]

/-- `cau6.b.gamma` of `Ngay_2.tex`: the projection `F_P` is the midpoint of `P` and its reflection
`P'` in `ℓ`. -/
theorem foot_eq_midpoint (F P X Y : ℂ) (hF : IsFoot F P line[ℝ, X, Y]) :
    F = midpoint ℝ P (EuclideanGeometry.reflection line[ℝ, X, Y] P) := by
  rw [reflection_eq_of_isFoot hF, midpoint_eq]
  ring

/-- `cau6.b.gamma` of `Ngay_2.tex`: `KF_U = ½VU' = r|sin θ| = ½UV' = KF_V`. So `F_U` and `F_V` lie on
the fixed circle `Γ` with centre `K` and radius `r|sin θ|`. -/
theorem dist_K_feet {A B C X Y FU FV : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) (hU : IsFoot FU (ptU A B C) line[ℝ, X, Y])
    (hV : IsFoot FV (ptV A B C) line[ℝ, X, Y]) :
    dist (ptK A B C) FU =
        dist (ptV A B C) (EuclideanGeometry.reflection line[ℝ, X, Y] (ptU A B C)) / 2 ∧
      dist (ptK A B C) FU = rad B C * |Real.sin (theta A B C)| ∧
      dist (ptK A B C) FV =
        dist (ptU A B C) (EuclideanGeometry.reflection line[ℝ, X, Y] (ptV A B C)) / 2 ∧
      dist (ptK A B C) FV = rad B C * |Real.sin (theta A B C)| := by
  obtain ⟨h1, h2⟩ := UV'_eq h hc
  have h3 : dist (ptK A B C) FU =
      dist (ptV A B C) (EuclideanGeometry.reflection line[ℝ, X, Y] (ptU A B C)) / 2 := by
    conv_lhs => rw [foot_eq_midpoint FU _ X Y hU, ptK, dist_midpoint_half]
  have h4 : dist (ptK A B C) FV =
      dist (ptU A B C) (EuclideanGeometry.reflection line[ℝ, X, Y] (ptV A B C)) / 2 := by
    conv_lhs => rw [foot_eq_midpoint FV _ X Y hV, ptK, midpoint_comm, dist_midpoint_half]
  refine ⟨h3, ?_, h4, ?_⟩
  · rw [h3, h2]; ring
  · rw [h4, h1, h2]; ring

/-- `cau6.b.gamma` of `Ngay_2.tex`: the radius of `Γ` is `r|sin θ| = d(B, AM) > 0`. -/
theorem radius_gamma {A B C : ℂ} (h : AcuteAtA A B C) :
    rad B C * |Real.sin (theta A B C)| = Metric.infDist B (line[ℝ, A, ptM B C] : Set ℂ) ∧
      0 < rad B C * |Real.sin (theta A B C)| := by
  obtain ⟨M, a, σ, δ, nf⟩ := h.nf
  rw [nf.radius]
  refine ⟨?_, mul_pos (abs_pos.2 nf.hδ) (norm_pos_iff.2 nf.ha)⟩
  have hB : B - (M - σ * a) = ((-δ : ℝ) : ℂ) * Complex.I * a := by
    rw [nf.hB]; push_cast; ring
  have hF : IsFoot (M - σ * a) B line[ℝ, A, ptM B C] := by
    rw [nf.ptM_eq]
    refine ⟨mem_line_iff.2 ⟨1 + σ, ?_⟩, fun v hv => ?_⟩
    · rw [nf.hA]; push_cast; ring
    · obtain ⟨c, rfl⟩ := mem_direction_iff.1 hv
      rw [hB, show (c : ℂ) * (M - A) = ((-c : ℝ) : ℂ) * a by rw [nf.hA]; push_cast; ring]
      exact inner_I_mul a (-δ) (-c)
  rw [← EuclideanGeometry.dist_orthogonalProjection_eq_infDist,
    ← (isFoot_iff_eq_orthogonalProjection _ _ _).1 hF, dist_eq_norm, hB, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_neg, mul_one]

/-- `cau6.b.gamma` of `Ngay_2.tex`: `U` and `V` have the required property. -/
theorem U_V_good {A B C : ℂ} (h : AcuteAtA A B C) :
    IsGood A B C (ptU A B C) ∧ IsGood A B C (ptV A B C) := by
  constructor
  · refine ⟨ptK A B C, _, (radius_gamma h).2, fun d₁ d₂ X Y hc F hF => ?_⟩
    obtain ⟨FV, hFV, -⟩ := existsUnique_isFoot (ptV A B C) line[ℝ, X, Y]
    rw [Metric.mem_sphere, dist_comm]
    exact (dist_K_feet h hc hF hFV).2.1
  · refine ⟨ptK A B C, _, (radius_gamma h).2, fun d₁ d₂ X Y hc F hF => ?_⟩
    obtain ⟨FU, hFU, -⟩ := existsUnique_isFoot (ptU A B C) line[ℝ, X, Y]
    rw [Metric.mem_sphere, dist_comm]
    exact (dist_K_feet h hc hFU hF).2.2.2

/-! ### There are no other points -/

/-- `cau6.b.two` of `Ngay_2.tex`: for every direction `e ≠ 0` there are two positions with different
`N ∈ ω` whose lines `ℓ` are different and both have direction `e`. -/
theorem two_parallel_lines {A B C : ℂ} (h : AcuteAtA A B C) {e : ℂ} (he : e ≠ 0) :
    ∃ (d₁ d₂ d₁' d₂' : AffineSubspace ℝ ℂ) (X Y X' Y' : ℂ),
      Config A B C d₁ d₂ X Y ∧ Config A B C d₁' d₂' X' Y' ∧
      midpoint ℝ X Y ≠ midpoint ℝ X' Y' ∧
      (line[ℝ, X, Y]).direction = Submodule.span ℝ {e} ∧
      (line[ℝ, X', Y']).direction = Submodule.span ℝ {e} ∧
      line[ℝ, X, Y] ≠ line[ℝ, X', Y'] := by
  obtain ⟨M, a, σ, δ, nf⟩ := h.nf
  have he' : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  have he'' : (‖e‖ : ℂ) ≠ 0 := by exact_mod_cast he'
  have hν : ‖Complex.I * e / ‖e‖‖ = 1 := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_norm, div_self he']
  obtain ⟨t₁, t₂, ht, h1, h2, -, -⟩ := exists_two_points nf.norm_k_lt hν
  obtain ⟨d₁, d₂, X, Y, c, hc, hn, hc0, hq, hm, hF⟩ := nf.exists_config h1
  obtain ⟨d₁', d₂', X', Y', c', hc', hn', hc0', hq', hm', hF'⟩ := nf.exists_config h2
  have hdir : ∀ (X Y : ℂ) (c t : ℝ), c ≠ 0 → (t : ℂ) * (Complex.I * e / ‖e‖) ≠ 0 →
      Y - X = c * Complex.I * ((t : ℂ) * (Complex.I * e / ‖e‖)) →
      (line[ℝ, X, Y]).direction = Submodule.span ℝ {e} := by
    intro X Y c t hc hn hq
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at hn
    have hq2 : Y - X = ((-(c * t) / ‖e‖ : ℝ) : ℂ) * e := by
      rw [hq]
      push_cast
      field_simp
      linear_combination (c * t) * Complex.I_sq
    have hr : (-(c * t) / ‖e‖ : ℝ) ≠ 0 := div_ne_zero (neg_ne_zero.2 (mul_ne_zero hc ht0)) he'
    have hr' : ((-(c * t) / ‖e‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr
    ext v
    rw [mem_direction_iff, Submodule.mem_span_singleton, hq2]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨s * (-(c * t) / ‖e‖), ?_⟩
      rw [Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    · rintro ⟨s, rfl⟩
      refine ⟨s / (-(c * t) / ‖e‖), ?_⟩
      rw [Complex.real_smul, Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hr']
  have hν0 : Complex.I * e / (‖e‖ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hν
    exact zero_ne_one hν
  have hne : (t₁ : ℂ) * (Complex.I * e / ‖e‖) ≠ (t₂ : ℂ) * (Complex.I * e / ‖e‖) := by
    intro h0
    exact ht (by exact_mod_cast mul_right_cancel₀ hν0 h0)
  refine ⟨d₁, d₂, d₁', d₂', X, Y, X', Y', hc, hc', ?_, hdir X Y c t₁ hc0 hn hq,
    hdir X' Y' c' t₂ hc0' hn' hq', ?_⟩
  · rw [hm, hm']
    intro h0
    have h3 : (1 + ((σ / δ : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h4
      simpa using congrArg Complex.re h4
    exact hne (mul_left_cancel₀ h3 (add_left_cancel h0))
  · intro h0
    have h3 := (hF (ptU A B C) _).2 rfl
    rw [h0, hF'] at h3
    simp only [sub_self, inner_zero_right, zero_div, zero_smul, add_zero] at h3
    exact hne (add_left_cancel h3)

/-- Auxiliary for `cau6.b.center`, `cau6.b.radius`, `cau6.b.tangent` and `cau6.b.last` of
`Ngay_2.tex`: `pedal_unique` applied to the projections of `P` onto the lines `ℓ`. -/
lemma good_aux {A B C P J : ℂ} {R : ℝ} (h : AcuteAtA A B C)
    (hP : ∀ (d₁ d₂ : AffineSubspace ℝ ℂ) (X Y : ℂ), Config A B C d₁ d₂ X Y →
      ∀ F, IsFoot F P line[ℝ, X, Y] → F ∈ Metric.sphere J R) :
    J = ptK A B C ∧ R = rad B C * |Real.sin (theta A B C)| ∧
      (P = ptU A B C ∨ P = ptV A B C) := by
  obtain ⟨M, a, σ, δ, nf⟩ := h.nf
  have key := pedal_unique (k := ptK A B C - ptU A B C) (p := P - ptU A B C)
    (j := J - ptU A B C) (ρ := |δ| * ‖a‖) (R := R) nf.norm_k_lt (by
      intro n hn
      obtain ⟨d₁, d₂, X, Y, c, hc, -, -, -, -, hF⟩ := nf.exists_config hn
      have h1 := hP d₁ d₂ X Y hc _ ((hF P _).2 rfl)
      rw [Metric.mem_sphere, dist_eq_norm] at h1
      rw [← h1]
      congr 1
      ring)
  obtain ⟨h1, h2, h3⟩ := key
  refine ⟨sub_left_injective h1, by rw [h2, nf.radius], ?_⟩
  rcases h3 with h3 | h3
  · exact Or.inl (sub_eq_zero.1 h3)
  · right
    rw [ptK, midpoint_eq] at h3
    linear_combination h3

/-- `cau6.b.center` of `Ngay_2.tex`: if the projections of `P` always lie on a circle with centre
`J`, then `J = K`. -/
theorem center_eq_K {A B C P J : ℂ} {R : ℝ} (h : AcuteAtA A B C)
    (hP : ∀ (d₁ d₂ : AffineSubspace ℝ ℂ) (X Y : ℂ), Config A B C d₁ d₂ X Y →
      ∀ F, IsFoot F P line[ℝ, X, Y] → F ∈ Metric.sphere J R) : J = ptK A B C :=
  (good_aux h hP).1

/-- `cau6.b.radius` of `Ngay_2.tex`: the circle of a point `P` is `Γ`: its radius is
`r|sin θ|`. The centre is `K` by `center_eq_K`.

Formalization notes. The tex takes `ℓ ⊥ PU` when `P ≠ U` (see `foot_eq_of_perp`); the proof here
uses `pedal_unique` and covers every `P`. -/
theorem radius_eq {A B C P J : ℂ} {R : ℝ} (h : AcuteAtA A B C)
    (hP : ∀ (d₁ d₂ : AffineSubspace ℝ ℂ) (X Y : ℂ), Config A B C d₁ d₂ X Y →
      ∀ F, IsFoot F P line[ℝ, X, Y] → F ∈ Metric.sphere J R) :
    R = rad B C * |Real.sin (theta A B C)| :=
  (good_aux h hP).2.1

/-- `cau6.b.tangent` of `Ngay_2.tex`: when `ℓ ∥ BC`, the line `ℓ` is tangent to `Γ` at `F_U`: `F_U`
is the only point of `ℓ` on `Γ`. -/
theorem tangent_of_parallel {A B C X Y FU : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) (hpar : (line[ℝ, X, Y]).direction = (line[ℝ, B, C]).direction)
    (hU : IsFoot FU (ptU A B C) line[ℝ, X, Y]) :
    (∀ v ∈ (line[ℝ, X, Y]).direction, inner ℝ (FU - ptK A B C) v = 0) ∧
      ∀ Z ∈ line[ℝ, X, Y],
        Z ∈ Metric.sphere (ptK A B C) (rad B C * |Real.sin (theta A B C)|) → Z = FU := by
  obtain ⟨M, a, σ, δ, nf⟩ := h.nf
  obtain ⟨w, u, -, hu0, hu, hN, hX, hY⟩ := nf.config hc
  have e2 : Y - X = 2 * u := by linear_combination hY - hX
  have hperp : ∀ v ∈ (line[ℝ, X, Y]).direction, inner ℝ (FU - ptK A B C) v = 0 := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, Y - X = t * (C - B) := by
      rw [← mem_direction_iff, ← hpar]
      exact mem_direction_iff.2 ⟨1, by simp⟩
    rw [e2, nf.C_sub_B] at ht
    have h1 := (nf.isFoot_iff hu0 hu hN hX hY _ _).1 hU
    simp only [sub_self, inner_zero_right, zero_div, zero_smul, add_zero] at h1
    have h2 : FU - ptK A B C =
        ((δ * (t - 1) : ℝ) : ℂ) * Complex.I * ((σ + δ * Complex.I) * a) := by
      have h3 := nf.K_sub_U
      push_cast
      linear_combination h1 - h3 + (δ * Complex.I / 2) * ht
    intro v hv
    rw [hpar] at hv
    obtain ⟨c, rfl⟩ := mem_direction_iff.1 hv
    rw [h2, nf.C_sub_B, show (c : ℂ) * (2 * ((σ + δ * Complex.I) * a)) =
      ((c * 2 : ℝ) : ℂ) * ((σ + δ * Complex.I) * a) by push_cast; ring]
    exact inner_I_mul _ _ _
  refine ⟨hperp, fun Z hZ hZ' => ?_⟩
  obtain ⟨FV, hFV, -⟩ := existsUnique_isFoot (ptV A B C) line[ℝ, X, Y]
  have h1 := (dist_K_feet h hc hU hFV).2.1
  rw [dist_comm, dist_eq_norm] at h1
  rw [Metric.mem_sphere, dist_eq_norm] at hZ'
  have h2 := hperp (Z - FU) (AffineSubspace.vsub_mem_direction hZ hU.1)
  have h3 := norm_add_sq_real (FU - ptK A B C) (Z - FU)
  rw [h2, show FU - ptK A B C + (Z - FU) = Z - ptK A B C by ring, h1, hZ'] at h3
  have h4 : ‖Z - FU‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))

/-- `cau6.b.tangent` of `Ngay_2.tex`: a point `P` with the required property lies on the line
`UV`. -/
theorem good_mem_line_UV {A B C P : ℂ} (h : AcuteAtA A B C) (hP : IsGood A B C P) :
    P ∈ line[ℝ, ptU A B C, ptV A B C] := by
  obtain ⟨J, R, -, hJ⟩ := hP
  rcases (good_aux h hJ).2.2 with rfl | rfl
  · exact left_mem_affineSpan_pair ℝ _ _
  · exact right_mem_affineSpan_pair ℝ _ _

/-- `cau6.b.last` of `Ngay_2.tex`: if `ℓ ⊥ BC` and `P ∈ UV`, then `KP² = KF_P² − d(K, ℓ)²`. -/
theorem dist_K_sq {A B C X Y P F : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) (hperp : (line[ℝ, X, Y]).direction ⟂ (line[ℝ, B, C]).direction)
    (hP : P ∈ line[ℝ, ptU A B C, ptV A B C]) (hF : IsFoot F P line[ℝ, X, Y]) :
    dist (ptK A B C) P ^ 2 =
      dist (ptK A B C) F ^ 2 - Metric.infDist (ptK A B C) (line[ℝ, X, Y] : Set ℂ) ^ 2 := by
  obtain ⟨M, a, σ, δ, nf⟩ := h.nf
  obtain ⟨w, u, -, hu0, hu, hN, hX, hY⟩ := nf.config hc
  have e2 : Y - X = 2 * u := by linear_combination hY - hX
  have hq0 : (σ + δ * Complex.I) * a ≠ 0 := mul_ne_zero nf.s_ne nf.ha
  have hk := nf.K_sub_U
  have hCB := nf.C_sub_B
  set q := (σ + δ * Complex.I) * a with hq
  -- `KP` is parallel to `ℓ`
  have hdir : ptK A B C - P ∈ (line[ℝ, X, Y]).direction := by
    obtain ⟨z, hz⟩ : ∃ z : ℂ, u = z * q := ⟨u / q, by rw [div_mul_cancel₀ _ hq0]⟩
    have h1 : inner ℝ (Y - X) (C - B) = 0 :=
      Submodule.isOrtho_iff_inner_eq.1 hperp _ (mem_direction_iff.2 ⟨1, by simp⟩) _
        (mem_direction_iff.2 ⟨1, by simp⟩)
    have h2 : z.re * Complex.normSq q = 0 := by
      rw [e2, hCB, hz] at h1
      rw [Complex.normSq_apply]
      simp [Complex.inner] at h1
      linarith
    have hz0 : z.re = 0 := (mul_eq_zero.1 h2).resolve_right (by simpa using hq0)
    have hz1 : z = z.im * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im z, hz0]
      simp
    have hz2 : (z.im : ℂ) ≠ 0 := by
      intro h3
      rw [h3, zero_mul] at hz1
      rw [hz1, zero_mul] at hz
      exact hu0 hz
    obtain ⟨t, ht⟩ := mem_line_iff.1 hP
    have hV : ptV A B C - ptU A B C = 2 * (ptK A B C - ptU A B C) := by
      rw [ptK, midpoint_eq]; ring
    refine mem_direction_iff.2 ⟨(1 - 2 * t) * δ / (2 * z.im), ?_⟩
    have h4 : ptK A B C - P = (1 - 2 * t) * (δ * Complex.I * q) := by
      linear_combination -ht - (t : ℂ) * hV + (1 - 2 * (t : ℂ)) * hk
    rw [h4, e2, hz]
    push_cast
    have h5 : (1 - 2 * (t : ℂ)) * δ / (2 * z.im) * (2 * (z * q)) =
        (1 - 2 * (t : ℂ)) * δ / (2 * z.im) * (2 * (z.im * Complex.I * q)) := by rw [← hz1]
    rw [h5]
    field_simp
  obtain ⟨G, hG, -⟩ := existsUnique_isFoot (ptK A B C) line[ℝ, X, Y]
  have hKG : Metric.infDist (ptK A B C) (line[ℝ, X, Y] : Set ℂ) = ‖ptK A B C - G‖ := by
    rw [← EuclideanGeometry.dist_orthogonalProjection_eq_infDist,
      ← (isFoot_iff_eq_orthogonalProjection _ _ _).1 hG, dist_eq_norm]
  have h1 : (P - F) - (ptK A B C - G) = 0 := by
    have hv : (P - F) - (ptK A B C - G) ∈ (line[ℝ, X, Y]).direction := by
      have h2 := Submodule.sub_mem _ (AffineSubspace.vsub_mem_direction hG.1 hF.1) hdir
      rw [vsub_eq_sub] at h2
      convert h2 using 1
      ring
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    conv_lhs => rw [inner_sub_left]
    rw [hF.2 _ hv, hG.2 _ hv, sub_zero]
  have h2 := norm_add_sq_real (P - F) (ptK A B C - P)
  rw [hF.2 _ hdir, show P - F + (ptK A B C - P) = ptK A B C - F by ring, sub_eq_zero.1 h1] at h2
  rw [hKG, dist_eq_norm, dist_eq_norm]
  linarith

/-- `cau6.b.last` of `Ngay_2.tex`: a point `P` with the required property satisfies `KP = KU`. -/
theorem good_dist_K {A B C P : ℂ} (h : AcuteAtA A B C) (hP : IsGood A B C P) :
    dist (ptK A B C) P = dist (ptK A B C) (ptU A B C) := by
  obtain ⟨J, R, -, hJ⟩ := hP
  rcases (good_aux h hJ).2.2 with rfl | rfl
  · rfl
  · rw [ptK, dist_midpoint_left, dist_midpoint_right]

/-- **`cau6.b.main` of `Ngay_2.tex`** (Câu 6b): the points `P` whose projection onto `XY` always lies
on a fixed circle are exactly the two different points `U` and `V`. -/
theorem cau6_b {A B C : ℂ} (h : AcuteAtA A B C) :
    {P : ℂ | IsGood A B C P} = {ptU A B C, ptV A B C} ∧ ptU A B C ≠ ptV A B C := by
  constructor
  · ext P
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨J, R, -, hJ⟩
      exact (good_aux h hJ).2.2
    · rintro (rfl | rfl)
      · exact (U_V_good h).1
      · exact (U_V_good h).2
  · intro h0
    apply ptU_notMem h
    have h1 : EuclideanGeometry.reflection line[ℝ, B, C] (ptU A B C) = ptU A B C := h0.symm
    exact (EuclideanGeometry.reflection_eq_self_iff _).1 h1

end VMO2027.Ngay2
