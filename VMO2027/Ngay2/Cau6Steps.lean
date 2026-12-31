import VMO2027.Ngay2.Cau6b

/-!
# Câu 6 of `Ngay_2.tex` — remaining steps of the written solution

Steps that the solution states or uses as reasons and that are not needed, in this form, for the
proofs of `cau6_a` and `cau6_b`. Conventions: see `Cau6Setup` and `Cau6b`.
-/

set_option autoImplicit false

open EuclideanGeometry ComplexConjugate

namespace VMO2027.Ngay2

/-- `cau6.a.angleU` and `cau6.a.oriented` of `Ngay_2.tex`: `B, C` are on opposite sides of `AM`,
`∠ABC + ∠ACB < 180°`, and `U, A` are on the same side of `BC`. -/
theorem sides {A B C : ℂ} (h : AcuteAtA A B C) :
    (line[ℝ, A, ptM B C]).SOppSide B C ∧ ∠ A B C + ∠ A C B < Real.pi ∧
      (line[ℝ, B, C]).SSameSide (ptU A B C) A := by
  have hn := affineIndependent_iff_not_collinear_set.mp h.indep
  have hA : A ∉ line[ℝ, B, C] := fun hA => hn (collinear_insert_of_mem_affineSpan_pair hA)
  have hBC : B ≠ C := ne₂₃_of_not_collinear hn
  have hMm : ptM B C ∈ line[ℝ, B, C] :=
    AffineMap.lineMap_mem_affineSpan_pair (⅟2 : ℝ) B C
  have hBM : B ∉ line[ℝ, A, ptM B C] := by
    intro hB
    obtain ⟨t, ht⟩ := mem_line_iff.mp hB
    have hM : ptM B C = (B + C) / 2 := Complex.ext
      (by rw [ptM_re]; simp) (by rw [ptM_im]; simp)
    rw [hM] at ht
    by_cases h1 : t = 1
    · rw [h1] at ht
      apply hBC
      push_cast at ht
      linear_combination 2 * ht
    · have h1' : (1 - t : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      have h1c : (1 - (t : ℂ)) ≠ 0 := by exact_mod_cast h1'
      refine hA (mem_line_iff.mpr ⟨-(t / 2) / (1 - t), ?_⟩)
      push_cast
      field_simp
      linear_combination -2 * ht
  refine ⟨(sbtw_midpoint_of_ne ℝ hBC).sOppSide_of_notMem_of_mem hBM
    (right_mem_affineSpan_pair ℝ _ _), ?_, ?_⟩
  · rw [(angle_BUC h).2.2]
    have h0 : ∠ B A C ≠ 0 := by
      intro h0
      apply hn
      have := collinear_of_angle_eq_zero h0
      rwa [Set.insert_comm] at this
    have := lt_of_le_of_ne (angle_nonneg B A C) h0.symm
    linarith
  · have hr := (rad_eq h).2.2
    have hd : 0 < dist (ptM B C) A := hr.trans (rad_lt_dist h)
    have hU : ptU A B C =
        AffineMap.lineMap (ptM B C) A (rad B C ^ 2 / dist (ptM B C) A ^ 2 : ℝ) := by
      rw [ptU, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, add_comm]
    rw [hU]
    exact AffineSubspace.sSameSide_lineMap_left hMm hA (by positivity)

/-- `cau6.b.circle` of `Ngay_2.tex`: when `d₁` has direction angle `t`, the vector `MN` is the fixed
vector `conj(MB)` turned by `2t`. So a half-turn of `d₁` is one full turn of `MN`. -/
theorem MN_param {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (hc : Config A B C d₁ d₂ X Y)
    {t : ℝ} (ht : d₁.direction = Submodule.span ℝ {Complex.exp ((t : ℂ) * Complex.I)}) :
    midpoint ℝ X Y - ptM B C =
      Complex.exp ((2 * t : ℝ) * Complex.I) * conj (B - ptM B C) := by
  rw [(MN_eq hc).2.2, reflection_of_eq_span (Complex.norm_exp_ofReal_mul_I t) ht,
    ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- `cau6.b.two` of `Ngay_2.tex`: `0 < MU < r`, so `U` is strictly inside `ω`. -/
theorem dist_M_ptU_lt {A B C : ℂ} (h : AcuteAtA A B C) :
    0 < dist (ptM B C) (ptU A B C) ∧ dist (ptM B C) (ptU A B C) < rad B C := by
  have hr := (rad_eq h).2.2
  have hlt := rad_lt_dist h
  have hp := (ptU_spec h).2
  constructor
  · refine lt_of_le_of_ne dist_nonneg fun h0 => ?_
    rw [← h0, zero_mul] at hp
    exact (pow_pos hr 2).ne hp
  · by_contra hge
    nlinarith [mul_lt_mul' (not_lt.1 hge) hlt hr.le (hr.trans_le (not_lt.1 hge))]

/-- Auxiliary for `cau6.b.two` of `Ngay_2.tex`: `N ≠ U`. -/
lemma U_sub_N_ne_zero {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) : ptU A B C - midpoint ℝ X Y ≠ 0 := by
  obtain ⟨l, hl, -, hPhi, -⟩ := exists_multiplier h hc
  have h1 := hPhi (ptM B C)
  rw [Phi_M h hc] at h1
  have h2 : ptM B C - ptU A B C ≠ 0 := sub_ne_zero.2 (dist_pos.1 (dist_M_ptU_lt h).1)
  have h3 : ptU A B C - midpoint ℝ X Y = -(l * (ptM B C - ptU A B C)) := by rw [h1]; ring
  rw [h3]
  exact neg_ne_zero.2 (mul_ne_zero hl h2)

/-- Auxiliary for `cau6.b.two` of `Ngay_2.tex`: the direction of the line `PQ` is spanned by the
vector `PQ`. -/
lemma direction_line (P Q : ℂ) : (line[ℝ, P, Q]).direction = Submodule.span ℝ {Q - P} := by
  rw [direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub]

attribute [local instance] Complex.finrank_real_complex_fact in
/-- Auxiliary for `cau6.b.two` of `Ngay_2.tex`: if `(x, y) ≡ (x, z)` modulo `180°`, then `z` is a
real multiple of `y`. -/
lemma smul_of_ang_left {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : (2 : ℤ) • ang x y = (2 : ℤ) • ang x z) : ∃ s : ℝ, z = s • y := by
  have h1 : ang x z - ang x y = ang y z := Complex.orientation.oangle_sub_left hx hy hz
  have h2 : (2 : ℤ) • ang y z = 0 := by rw [← h1, smul_sub, h, sub_self]
  exact (Complex.orientation.oangle_eq_zero_or_eq_pi_iff_right_eq_smul.1
    (Real.Angle.two_zsmul_eq_zero_iff.1 h2)).resolve_left hy

attribute [local instance] Complex.finrank_real_complex_fact in
/-- Auxiliary for `cau6.b.two` of `Ngay_2.tex`: if `(x, z) ≡ (y, z)` modulo `180°`, then `y` is a
real multiple of `x`. -/
lemma smul_of_ang_right {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : (2 : ℤ) • ang x z = (2 : ℤ) • ang y z) : ∃ s : ℝ, y = s • x := by
  have h1 : ang x z - ang y z = ang x y := Complex.orientation.oangle_sub_right hx hy hz
  have h2 : (2 : ℤ) • ang x y = 0 := by rw [← h1, smul_sub, h, sub_self]
  exact (Complex.orientation.oangle_eq_zero_or_eq_pi_iff_right_eq_smul.1
    (Real.Angle.two_zsmul_eq_zero_iff.1 h2)).resolve_left hx

/-- `cau6.b.two` of `Ngay_2.tex`: `ℓ` has direction `e` iff `(NU, e) ≡ θ` modulo `180°`. -/
theorem direction_iff {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) {e : ℂ} (he : e ≠ 0) :
    (line[ℝ, X, Y]).direction = Submodule.span ℝ {e} ↔
      (2 : ℤ) • ang (ptU A B C - midpoint ℝ X Y) e = (2 : ℤ) • (theta A B C : Real.Angle) := by
  have h2 := (eq_two h hc).1.trans (eq_two h hc).2.1
  have hq : Y - X ≠ 0 := sub_ne_zero.2 (Phi_line h hc).1.symm
  rw [direction_line]
  constructor
  · intro hs
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1
      (hs ▸ Submodule.mem_span_singleton_self e : e ∈ Submodule.span ℝ {Y - X})
    have hc0 : c ≠ 0 := by rintro rfl; exact he (by rw [← hc', zero_smul])
    rw [← h2]
    refine (two_zsmul_ang_eq hc0 ?_).symm
    rw [← hc', Complex.real_smul]
    ring
  · intro ha
    obtain ⟨s, hs⟩ := smul_of_ang_left (U_sub_N_ne_zero h hc) hq he (h2.trans ha.symm)
    have hs0 : s ≠ 0 := by rintro rfl; exact he (by rw [hs, zero_smul])
    rw [hs]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs0) _).symm

/-- `cau6.b.two` of `Ngay_2.tex`: the line through `U` at oriented angle `θ` with the direction `e`
meets `ω` in two different points `N ≠ N'`. -/
theorem two_points_on_omega {A B C : ℂ} (h : AcuteAtA A B C) {e : ℂ} (he : e ≠ 0) :
    ∃ N N' : ℂ, N ≠ N' ∧
      N ∈ Metric.sphere (ptM B C) (rad B C) ∧ N' ∈ Metric.sphere (ptM B C) (rad B C) ∧
      (2 : ℤ) • ang (ptU A B C - N) e = (2 : ℤ) • (theta A B C : Real.Angle) ∧
      (2 : ℤ) • ang (ptU A B C - N') e = (2 : ℤ) • (theta A B C : Real.Angle) ∧
      ptU A B C ∈ line[ℝ, N, N'] := by
  obtain ⟨d₁, d₂, d₁', d₂', X, Y, X', Y', hc, hc', hne, hd, hd', -⟩ := two_parallel_lines h he
  have ha := (direction_iff h hc he).1 hd
  have ha' := (direction_iff h hc' he).1 hd'
  refine ⟨midpoint ℝ X Y, midpoint ℝ X' Y', hne, ?_, ?_, ha, ha', ?_⟩
  · rw [← N_range A B C]
    exact ⟨d₁, d₂, X, Y, hc, rfl⟩
  · rw [← N_range A B C]
    exact ⟨d₁', d₂', X', Y', hc', rfl⟩
  · obtain ⟨s, hs⟩ := smul_of_ang_right (U_sub_N_ne_zero h hc) (U_sub_N_ne_zero h hc') he
      (ha.trans ha'.symm)
    rw [Complex.real_smul] at hs
    have hs1 : s ≠ 1 := by
      rintro rfl
      apply hne
      push_cast at hs
      linear_combination hs
    have hs' : (1 - (s : ℂ)) ≠ 0 := by
      exact_mod_cast (sub_ne_zero.2 (Ne.symm hs1) : (1 - s : ℝ) ≠ 0)
    refine mem_line_iff.mpr ⟨1 / (1 - s), ?_⟩
    push_cast
    field_simp
    linear_combination hs

/-- `cau6.b.center` of `Ngay_2.tex`: for two parallel positions of `ℓ`, the perpendicular bisector
of the two projections of `P` is that of the two projections of `U`, and it passes through `K`. -/
theorem perpBisector_feet {A B C X Y X' Y' P F F' G G' : ℂ}
    {d₁ d₂ d₁' d₂' : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) (hc' : Config A B C d₁' d₂' X' Y')
    (hpar : (line[ℝ, X, Y]).direction = (line[ℝ, X', Y']).direction)
    (hF : IsFoot F P line[ℝ, X, Y]) (hF' : IsFoot F' P line[ℝ, X', Y'])
    (hG : IsFoot G (ptU A B C) line[ℝ, X, Y]) (hG' : IsFoot G' (ptU A B C) line[ℝ, X', Y']) :
    AffineSubspace.perpBisector F F' = AffineSubspace.perpBisector G G' ∧
      ptK A B C ∈ AffineSubspace.perpBisector F F' := by
  -- both pairs of projections differ by the same vector, along the common direction
  have hw : F - G ∈ (line[ℝ, X, Y]).direction := AffineSubspace.vsub_mem_direction hF.1 hG.1
  have hw' : F' - G' ∈ (line[ℝ, X, Y]).direction := by
    rw [hpar]; exact AffineSubspace.vsub_mem_direction hF'.1 hG'.1
  have orth : ∀ v ∈ (line[ℝ, X, Y]).direction,
      inner ℝ (F' - F) v = 0 ∧ inner ℝ (G' - G) v = 0 := by
    intro v hv
    have hv' := hpar ▸ hv
    constructor
    · have : F' - F = (P - F) - (P - F') := by ring
      rw [this, inner_sub_left, hF.2 v hv, hF'.2 v hv', sub_zero]
    · have : G' - G = (ptU A B C - G) - (ptU A B C - G') := by ring
      rw [this, inner_sub_left, hG.2 v hv, hG'.2 v hv', sub_zero]
  have hd : (F' - F) - (G' - G) ∈ (line[ℝ, X, Y]).direction := by
    have : (F' - F) - (G' - G) = (F' - G') - (F - G) := by ring
    rw [this]; exact Submodule.sub_mem _ hw' hw
  have hz : (F' - F) - (G' - G) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rewrite 1 [inner_sub_left]
    rw [(orth _ hd).1, (orth _ hd).2, sub_zero]
  have hE : F' - F = G' - G := sub_eq_zero.1 hz
  have hbis : AffineSubspace.perpBisector F F' = AffineSubspace.perpBisector G G' := by
    ext c
    rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero,
      AffineSubspace.mem_perpBisector_iff_inner_eq_zero, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub,
      vsub_eq_sub, hE]
    have hm : c - midpoint ℝ F F' = (c - midpoint ℝ G G') - (F - G) := by
      simp only [midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
      push_cast
      linear_combination (-1 / 2 : ℂ) * hE
    rw [hm, inner_sub_left, real_inner_comm (G' - G) (F - G), (orth _ hw).2, sub_zero]
  refine ⟨hbis, ?_⟩
  rw [hbis, AffineSubspace.mem_perpBisector_iff_dist_eq]
  obtain ⟨FV, hFV, -⟩ := existsUnique_isFoot (ptV A B C) line[ℝ, X, Y]
  obtain ⟨FV', hFV', -⟩ := existsUnique_isFoot (ptV A B C) line[ℝ, X', Y']
  rw [(dist_K_feet h hc hG hFV).2.1, (dist_K_feet h hc' hG' hFV').2.1]

/-- `cau6.b.radius` of `Ngay_2.tex`: if `ℓ ⊥ PU` then `F_P = F_U`. -/
theorem foot_eq_of_perp {P U FP FU : ℂ} {ℓ : AffineSubspace ℝ ℂ}
    (hperp : ∀ v ∈ ℓ.direction, inner ℝ (P - U) v = 0)
    (hP : IsFoot FP P ℓ) (hU : IsFoot FU U ℓ) : FP = FU := by
  have hd : FP - FU ∈ ℓ.direction := AffineSubspace.vsub_mem_direction hP.1 hU.1
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have h1 : inner ℝ (FP - FU) (FP - FU) =
      inner ℝ ((P - U) - (P - FP) + (U - FU)) (FP - FU) := by
    congr 1; ring
  rw [h1, inner_add_left, inner_sub_left, hperp _ hd, hP.2 _ hd, hU.2 _ hd]
  norm_num

/-- `cau6.b.tangent` of `Ngay_2.tex`: if `ℓ ∥ BC` and `P` has the required property, then
`F_P = F_U`. -/
theorem good_foot_eq_of_parallel {A B C X Y P FP FU : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ}
    (h : AcuteAtA A B C) (hP : IsGood A B C P) (hc : Config A B C d₁ d₂ X Y)
    (hpar : (line[ℝ, X, Y]).direction = (line[ℝ, B, C]).direction)
    (hFP : IsFoot FP P line[ℝ, X, Y]) (hFU : IsFoot FU (ptU A B C) line[ℝ, X, Y]) : FP = FU := by
  obtain ⟨J, R, -, hJ⟩ := hP
  have h1 := hJ d₁ d₂ X Y hc FP hFP
  rw [center_eq_K h hJ, radius_eq h hJ] at h1
  exact (tangent_of_parallel h hc hpar hFU).2 FP hFP.1 h1

/-- `cau6.a.oriented` of `Ngay_2.tex`: the vector reflection `ρ` reverses oriented angles. -/
theorem ang_reflection {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (hc : Config A B C d₁ d₂ X Y)
    (x y : ℂ) : ang (d₁.direction.reflection x) (d₁.direction.reflection y) = -ang x y := by
  obtain ⟨w, hw, hρ, -⟩ := hc.param
  have hww : conj w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
  have h1 : conj (w * conj x) * (w * conj y) = conj (conj x * y) := by
    simp only [map_mul, Complex.conj_conj]
    linear_combination (x * conj y) * hww
  rw [hρ, hρ, ang_eq_arg, ang_eq_arg, h1, Complex.arg_conj_coe_angle]

/-- Auxiliary for `cau6.b.center` of `Ngay_2.tex`: the distance from a point to a line is the
distance to its projection. -/
lemma infDist_eq_of_isFoot {G Z : ℂ} {ℓ : AffineSubspace ℝ ℂ} (hG : IsFoot G Z ℓ) :
    Metric.infDist Z (ℓ : Set ℂ) = dist Z G := by
  haveI : Nonempty ℓ := ⟨⟨G, hG.1⟩⟩
  rw [(isFoot_iff_eq_orthogonalProjection _ _ _).1 hG, dist_orthogonalProjection_eq_infDist]

/-- Auxiliary for `cau6.b.center` of `Ngay_2.tex`: in the plane, a line direction orthogonal to
`v ≠ 0` is the whole orthogonal complement of `v`. -/
lemma eq_orthogonal_of_finrank {S : Submodule ℝ ℂ} (h1 : Module.finrank ℝ S = 1) {v : ℂ}
    (hv : v ≠ 0) (h : ∀ x ∈ S, inner ℝ v x = 0) : S = (Submodule.span ℝ {v})ᗮ := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  refine Submodule.eq_of_le_of_finrank_eq
    (fun x hx => Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h x hx)) ?_
  rw [h1, Submodule.finrank_orthogonal_span_singleton (n := 1) hv]

/-- `cau6.b.center` of `Ngay_2.tex`: the projections `F, F'` of `P` onto two different parallel
lines are different, so they are the ends of a chord of any circle through them. The perpendicular
bisector of `FF'` is parallel to the two lines, equidistant from them, and passes through the centre
`J` of every circle through `F` and `F'`. -/
theorem chord_feet {P F F' : ℂ} {ℓ ℓ' : AffineSubspace ℝ ℂ}
    (h1 : Module.finrank ℝ ℓ.direction = 1) (hpar : ℓ.direction = ℓ'.direction) (hne : ℓ ≠ ℓ')
    (hF : IsFoot F P ℓ) (hF' : IsFoot F' P ℓ') :
    F ≠ F' ∧ (AffineSubspace.perpBisector F F').direction = ℓ.direction ∧
      (∀ Z ∈ AffineSubspace.perpBisector F F',
        Metric.infDist Z (ℓ : Set ℂ) = Metric.infDist Z (ℓ' : Set ℂ)) ∧
      ∀ (J : ℂ) (R : ℝ), F ∈ Metric.sphere J R → F' ∈ Metric.sphere J R →
        J ∈ AffineSubspace.perpBisector F F' := by
  have hFF : F ≠ F' := fun h0 =>
    hne (AffineSubspace.ext_of_direction_eq hpar ⟨F, hF.1, h0 ▸ hF'.1⟩)
  have orth : ∀ v ∈ ℓ.direction, inner ℝ (F' - F) v = 0 := by
    intro v hv
    have : F' - F = (P - F) - (P - F') := by ring
    rw [this, inner_sub_left, hF.2 v hv, hF'.2 v (hpar ▸ hv), sub_zero]
  have hdir : (AffineSubspace.perpBisector F F').direction = ℓ.direction := by
    rw [AffineSubspace.direction_perpBisector, vsub_eq_sub]
    exact (eq_orthogonal_of_finrank h1 (sub_ne_zero.2 hFF.symm) orth).symm
  refine ⟨hFF, hdir, ?_, fun J R hJ hJ' => ?_⟩
  · intro Z hZ
    -- the projections of `Z` are `F + w` and `F' + w`, with `w = Z − midpoint`
    set m := midpoint ℝ F F' with hm
    have hw : Z - m ∈ ℓ.direction := by
      rw [← hdir]
      exact AffineSubspace.vsub_mem_direction hZ (AffineSubspace.midpoint_mem_perpBisector F F')
    have hm' : m = (F + F') / 2 := by
      rw [hm, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
      push_cast
      ring
    have g1 : IsFoot (F + (Z - m)) Z ℓ := by
      refine ⟨?_, fun v hv => ?_⟩
      · rw [add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction hw hF.1
      · have : Z - (F + (Z - m)) = (1 / 2 : ℝ) • (F' - F) := by
          rw [hm', Complex.real_smul]; push_cast; ring
        rw [this, real_inner_smul_left, orth v hv, mul_zero]
    have g2 : IsFoot (F' + (Z - m)) Z ℓ' := by
      refine ⟨?_, fun v hv => ?_⟩
      · rw [add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction (hpar ▸ hw) hF'.1
      · have : Z - (F' + (Z - m)) = (-1 / 2 : ℝ) • (F' - F) := by
          rw [hm', Complex.real_smul]; push_cast; ring
        rw [this, real_inner_smul_left, orth v (hpar ▸ hv), mul_zero]
    rw [infDist_eq_of_isFoot g1, infDist_eq_of_isFoot g2, Complex.dist_eq, Complex.dist_eq]
    have : Z - (F + (Z - m)) = -(Z - (F' + (Z - m))) := by rw [hm']; ring
    rw [this, norm_neg]
  · rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm J F, dist_comm J F',
      Metric.mem_sphere.1 hJ, Metric.mem_sphere.1 hJ']

/-- `cau6.b.last` of `Ngay_2.tex`: when `ℓ ⊥ BC`, the line `UV` is parallel to `ℓ`. -/
theorem UV_parallel {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) (hperp : (line[ℝ, X, Y]).direction ⟂ (line[ℝ, B, C]).direction) :
    (line[ℝ, ptU A B C, ptV A B C]).direction = (line[ℝ, X, Y]).direction := by
  have hUV : ptV A B C - ptU A B C ≠ 0 := sub_ne_zero.2 (cau6_b h).2.symm
  have hXY : Y - X ≠ 0 := sub_ne_zero.2 (Phi_line h hc).1.symm
  obtain ⟨-, -, hCB, -⟩ := ne_facts h
  have hBC : C - B ∈ (line[ℝ, B, C]).direction := by
    rw [direction_line]; exact Submodule.mem_span_singleton_self _
  obtain ⟨G, hG, -⟩ := existsUnique_isFoot (ptU A B C) line[ℝ, B, C]
  have hV : ptV A B C - ptU A B C = (-2 : ℝ) • (ptU A B C - G) := by
    have h1 := foot_eq_midpoint G (ptU A B C) B C hG
    rw [← ptV, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul] at h1
    rw [Complex.real_smul]
    push_cast at h1 ⊢
    linear_combination (-2 : ℂ) * h1
  have e1 : (line[ℝ, ptU A B C, ptV A B C]).direction = (Submodule.span ℝ {C - B})ᗮ := by
    refine eq_orthogonal_of_finrank (by rw [direction_line, finrank_span_singleton hUV]) hCB ?_
    intro x hx
    rw [direction_line] at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [hV, real_inner_smul_right, real_inner_smul_right, real_inner_comm, hG.2 _ hBC]
    ring
  have e2 : (line[ℝ, X, Y]).direction = (Submodule.span ℝ {C - B})ᗮ := by
    refine eq_orthogonal_of_finrank (by rw [direction_line, finrank_span_singleton hXY]) hCB ?_
    intro x hx
    rw [real_inner_comm]
    exact Submodule.isOrtho_iff_inner_eq.1 hperp x hx _ hBC
  rw [e1, e2]

/-- Non-vacuity check for `cau6.a.main` of `Ngay_2.tex`: all hypotheses of `cau6_a` hold for
`A = 2i`, `B = −1`, `C = 1`, `X = (−16 + 2i)/5`, `Y = 2 − 2i`, `D = −7/3`. -/
theorem exists_cau6_a_data : ∃ (A B C X Y D S : ℂ) (d₁ d₂ : AffineSubspace ℝ ℂ),
    AcuteAtA A B C ∧ Config A B C d₁ d₂ X Y ∧ D ∈ line[ℝ, B, C] ∧ D ∈ line[ℝ, X, Y] ∧
      D ≠ B ∧ D ≠ C ∧ D ≠ X ∧ D ≠ Y ∧ S ≠ D ∧
      Cospherical ({B, X, D, S} : Set ℂ) ∧ Cospherical ({C, Y, D, S} : Set ℂ) := by
  have h : AcuteAtA ⟨0, 2⟩ ⟨-1, 0⟩ ⟨1, 0⟩ := by
    refine ⟨?_, by rw [angle_lt_pi_div_two_iff]; norm_num⟩
    rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    have h0 : (⟨0, 2⟩ : ℂ) ∈ line[ℝ, (⟨-1, 0⟩ : ℂ), ⟨1, 0⟩] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
        (by intro h; have := congrArg Complex.re h; norm_num at this)
    obtain ⟨t, ht⟩ := mem_line_iff.1 h0
    have := congrArg Complex.im ht
    simp at this
  have hw : ‖(⟨3 / 5, 4 / 5⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    norm_num
  obtain ⟨d₁, d₂, hc⟩ := exists_config ⟨0, 2⟩ ⟨-1, 0⟩ ⟨1, 0⟩ hw
  have hX : (⟨-1, 0⟩ + ⟨3 / 5, 4 / 5⟩ * conj (⟨-1, 0⟩ - ⟨0, 2⟩) : ℂ) = ⟨-16 / 5, 2 / 5⟩ := by
    apply Complex.ext <;> simp <;> norm_num
  have hY : (⟨1, 0⟩ - ⟨3 / 5, 4 / 5⟩ * conj (⟨1, 0⟩ - ⟨0, 2⟩) : ℂ) = ⟨2, -2⟩ := by
    apply Complex.ext <;> simp <;> norm_num
  rw [hX, hY] at hc
  have a1 : (⟨-7 / 3, 0⟩ : ℂ) ∈ line[ℝ, (⟨-1, 0⟩ : ℂ), ⟨1, 0⟩] :=
    mem_line_iff.2 ⟨-2 / 3, by apply Complex.ext <;> simp; norm_num⟩
  have a2 : (⟨-7 / 3, 0⟩ : ℂ) ∈ line[ℝ, (⟨-16 / 5, 2 / 5⟩ : ℂ), ⟨2, -2⟩] :=
    mem_line_iff.2 ⟨1 / 6, by apply Complex.ext <;> simp <;> norm_num⟩
  have b1 : (⟨-7 / 3, 0⟩ : ℂ) ≠ ⟨-1, 0⟩ := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have b2 : (⟨-7 / 3, 0⟩ : ℂ) ≠ ⟨1, 0⟩ := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have b3 : (⟨-7 / 3, 0⟩ : ℂ) ≠ ⟨-16 / 5, 2 / 5⟩ := by
    intro h; have := congrArg Complex.im h; norm_num at this
  have b4 : (⟨-7 / 3, 0⟩ : ℂ) ≠ ⟨2, -2⟩ := by
    intro h; have := congrArg Complex.im h; norm_num at this
  obtain ⟨s1, s2, s3⟩ := (S_eq_U h hc a1 a2 b1 b2 b3 b4 _).2 rfl
  exact ⟨_, _, _, _, _, _, _, _, _, h, hc, a1, a2, b1, b2, b3, b4, s1, s2, s3⟩

end VMO2027.Ngay2
