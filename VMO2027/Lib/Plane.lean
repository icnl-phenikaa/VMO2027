import Mathlib

/-!
# The Euclidean plane as `ℂ`: second intersections, feet of perpendiculars, oriented angles

`ℂ` with its real inner product is a Euclidean plane, and multiplication by a complex number is a
direct similarity. Used by `cau6` of `Ngay_2.tex`. Reusable library file.
-/

set_option autoImplicit false

open EuclideanGeometry ComplexConjugate

namespace VMO2027

attribute [local instance] Complex.finrank_real_complex_fact

/-- The oriented angle `(x, y)` between two vectors of the plane, modulo `360°`. The angle between
two lines, modulo `180°`, is compared through `2 • ang x y`. Used by `cau6` of `Ngay_2.tex`. -/
noncomputable def ang (x y : ℂ) : Real.Angle := Complex.orientation.oangle x y

/-- `X` is the second intersection of the line `ℓ`, which passes through `A`, with the circle of
centre `O` through `A`: `X` lies on both, and `X = A` only if `A` is their only common point (the
tangent case). Convention of `cau6.def` of `Ngay_2.tex`. The definition does not itself require
`A ∈ ℓ` or that `ℓ` is a line; its users assume both. -/
def IsSecondIntersection (ℓ : AffineSubspace ℝ ℂ) (O A X : ℂ) : Prop :=
  X ∈ ℓ ∧ X ∈ Metric.sphere O (dist A O) ∧
    (X = A → ∀ Z ∈ ℓ, Z ∈ Metric.sphere O (dist A O) → Z = A)

/-- `F` is the orthogonal projection of `P` onto the line `ℓ`; used by `cau6.b.def` of
`Ngay_2.tex`. -/
def IsFoot (F P : ℂ) (ℓ : AffineSubspace ℝ ℂ) : Prop :=
  F ∈ ℓ ∧ ∀ v ∈ ℓ.direction, inner ℝ (P - F) v = 0

/-- Library lemma, certifying `IsFoot` for `cau6.b.def` of `Ngay_2.tex`: the foot exists and is
unique. -/
lemma existsUnique_isFoot (P : ℂ) (ℓ : AffineSubspace ℝ ℂ) [Nonempty ℓ] :
    ∃! F, IsFoot F P ℓ := by
  refine ⟨(orthogonalProjection ℓ P : ℂ), ⟨orthogonalProjection_mem P, ?_⟩, ?_⟩
  · intro v hv
    exact (Submodule.mem_orthogonal' _ _).1
      (vsub_orthogonalProjection_mem_direction_orthogonal ℓ P) v hv
  · rintro G ⟨hG, hG'⟩
    set F : ℂ := (orthogonalProjection ℓ P : ℂ) with hF
    have hFm : F ∈ ℓ := orthogonalProjection_mem P
    have hd : G - F ∈ ℓ.direction := AffineSubspace.vsub_mem_direction hG hFm
    have h1 := hG' _ hd
    have h2 : inner ℝ (P - F) (G - F) = 0 := (Submodule.mem_orthogonal' _ _).1
      (vsub_orthogonalProjection_mem_direction_orthogonal ℓ P) _ hd
    have h3 : inner ℝ (G - F) (G - F) = 0 := by
      have : G - F = (P - F) - (P - G) := by ring
      conv_lhs => rw [this, inner_sub_left, ← this]
      rw [h1, h2, sub_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)

/-- Library lemma, certifying `IsFoot` for `cau6.b.def` of `Ngay_2.tex`: the foot is Mathlib's
orthogonal projection. -/
lemma isFoot_iff_eq_orthogonalProjection (F P : ℂ) (ℓ : AffineSubspace ℝ ℂ) [Nonempty ℓ] :
    IsFoot F P ℓ ↔ F = (orthogonalProjection ℓ P : ℂ) := by
  have h : IsFoot (orthogonalProjection ℓ P : ℂ) P ℓ :=
    ⟨orthogonalProjection_mem P, fun v hv => (Submodule.mem_orthogonal' _ _).1
      (vsub_orthogonalProjection_mem_direction_orthogonal ℓ P) v hv⟩
  exact ⟨fun hF => (existsUnique_isFoot P ℓ).unique hF h, fun hF => hF ▸ h⟩

/-- Library lemma, used by `cau6.a.reflect` of `Ngay_2.tex`: a line direction in `ℂ` is spanned by a
unit complex number. -/
lemma exists_unit_direction {S : Submodule ℝ ℂ} (h : Module.finrank ℝ S = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ S = Submodule.span ℝ {u} := by
  obtain ⟨⟨v, hvS⟩, hv0, hv⟩ := finrank_eq_one_iff'.1 h
  have hv0' : v ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0'
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], ?_⟩
  apply le_antisymm
  · intro w hw
    obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
    have hc' : c • v = w := congrArg Subtype.val hc
    refine Submodule.mem_span_singleton.2 ⟨c * ‖v‖, ?_⟩
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one, hc']
  · rw [Submodule.span_singleton_le_iff_mem]
    exact S.smul_mem _ hvS

/-- Library lemma, used by `cau6.a.reflect` of `Ngay_2.tex`: the coordinates of a unit complex
number satisfy `a² + b² = 1`. -/
lemma re_sq_add_im_sq_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u.re ^ 2 + u.im ^ 2 = 1 := by
  have h := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at h
  linarith

/-- Library lemma, used by `cau6.a.reflect` of `Ngay_2.tex`: the reflection of vectors in the
direction of a unit complex number `u` is `z ↦ u² z̄`. -/
lemma reflection_span_unit {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    (Submodule.span ℝ {u}).reflection z = u ^ 2 * conj z := by
  have h := re_sq_add_im_sq_of_norm_eq_one hu
  rw [Submodule.reflection_apply, Submodule.starProjection_unit_singleton ℝ hu, Complex.inner]
  apply Complex.ext
  · simp [pow_two]
    linear_combination z.re * h
  · simp [pow_two]
    linear_combination z.im * h

/-- Library lemma, used by `cau6.a.reflect` of `Ngay_2.tex`: the common points of the circle of
centre `O` through `A` and the line through `A` with unit direction `u` are `A` and
`O + u² conj(O − A)`. -/
lemma mem_line_and_mem_sphere_iff {ℓ : AffineSubspace ℝ ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (hd : ℓ.direction = Submodule.span ℝ {u}) {O A Z : ℂ} (hA : A ∈ ℓ) :
    (Z ∈ ℓ ∧ Z ∈ Metric.sphere O (dist A O)) ↔ (Z = A ∨ Z = O + u ^ 2 * conj (O - A)) := by
  have h := re_sq_add_im_sq_of_norm_eq_one hu
  have hs : Z ∈ Metric.sphere O (dist A O) ↔
      (Z.re - O.re) ^ 2 + (Z.im - O.im) ^ 2 = (A.re - O.re) ^ 2 + (A.im - O.im) ^ 2 := by
    rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg dist_nonneg, Complex.dist_eq, Complex.dist_eq,
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, pow_two]
  rw [hs, ← AffineSubspace.vsub_right_mem_direction_iff_mem hA, hd, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨t, ht⟩, hZ⟩
    have hre : Z.re = A.re + t * u.re := by
      have := congrArg Complex.re ht
      simp at this
      linarith
    have him : Z.im = A.im + t * u.im := by
      have := congrArg Complex.im ht
      simp at this
      linarith
    rw [hre, him] at hZ
    have hprod : t * (t + 2 * (u.re * (A.re - O.re) + u.im * (A.im - O.im))) = 0 := by
      linear_combination hZ - t ^ 2 * h
    rcases mul_eq_zero.1 hprod with h0 | h0
    · left
      apply Complex.ext
      · rw [hre, h0]; ring
      · rw [him, h0]; ring
    · right
      apply Complex.ext
      · rw [hre]
        simp [pow_two]
        linear_combination u.re * h0 + (O.re - A.re) * h
      · rw [him]
        simp [pow_two]
        linear_combination u.im * h0 + (O.im - A.im) * h
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by simp⟩, rfl⟩
    · refine ⟨⟨2 * (u.re * (O.re - A.re) + u.im * (O.im - A.im)), ?_⟩, ?_⟩
      · apply Complex.ext
        · simp [pow_two]
          linear_combination (O.re - A.re) * h
        · simp [pow_two]
          linear_combination (O.im - A.im) * h
      · simp [pow_two]
        linear_combination ((O.re - A.re) ^ 2 + (O.im - A.im) ^ 2) *
          (u.re ^ 2 + u.im ^ 2 + 1) * h

/-- Library lemma, used by `cau6.a.reflect` of `Ngay_2.tex`: the second intersection of the line
through `A` with unit direction `u` is `O + u² conj(O − A)`. -/
lemma secondIntersection_eq {ℓ : AffineSubspace ℝ ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (hd : ℓ.direction = Submodule.span ℝ {u}) {O A X : ℂ} (hA : A ∈ ℓ) :
    IsSecondIntersection ℓ O A X ↔ X = O + u ^ 2 * conj (O - A) := by
  have key := fun Z => mem_line_and_mem_sphere_iff (O := O) (Z := Z) hu hd hA
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases (key X).1 ⟨h1, h2⟩ with hX | hX
    · obtain ⟨h4, h5⟩ := (key _).2 (Or.inr rfl)
      rw [hX, h3 hX _ h4 h5]
    · exact hX
  · intro hX
    obtain ⟨h4, h5⟩ := (key X).2 (Or.inr hX)
    refine ⟨h4, h5, fun hXA Z hZ hZ' => ?_⟩
    rcases (key Z).1 ⟨hZ, hZ'⟩ with h | h
    · exact h
    · rw [h, ← hX, hXA]

/-- Library lemma, certifying the convention of `cau6.def` of `Ngay_2.tex`: a line through `A` has
exactly one second intersection with the circle of centre `O` through `A`. -/
lemma existsUnique_secondIntersection {ℓ : AffineSubspace ℝ ℂ}
    (h1 : Module.finrank ℝ ℓ.direction = 1) (O : ℂ) {A : ℂ} (hA : A ∈ ℓ) :
    ∃! X, IsSecondIntersection ℓ O A X := by
  obtain ⟨u, hu, hd⟩ := exists_unit_direction h1
  exact ⟨_, (secondIntersection_eq hu hd hA).2 rfl, fun _ hy =>
    (secondIntersection_eq hu hd hA).1 hy⟩

end VMO2027
