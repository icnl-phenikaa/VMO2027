import VMO2027.Ngay2.Cau6Setup

/-!
# Câu 6a of `Ngay_2.tex`

Conventions: see `Cau6Setup`. "`S` is on the circumcircle of `BXD`" is
`Cospherical {B, X, D, S}`; in the plane this means concyclic, and `triangles_nondegenerate` shows
that `BXD` and `CYD` are true triangles, so their circumcircles are unique.
-/

set_option autoImplicit false

open EuclideanGeometry ComplexConjugate

namespace VMO2027.Ngay2

/-! ### Auxiliary lemmas in complex coordinates -/

/-- Auxiliary for `cau6.a.similar` of `Ngay_2.tex`: with `a = A − M` and `b = C − M`, the point `U` is
`M + b b̄ / ā`. -/
lemma coords {A B C : ℂ} (h : AcuteAtA A B C) :
    ∃ a b : ℂ, A - ptM B C = a ∧ B - ptM B C = -b ∧ C - ptM B C = b ∧ a ≠ 0 ∧ b ≠ 0 ∧
      ptU A B C - ptM B C = b * conj b / conj a ∧ rad B C = ‖b‖ ∧ dist (ptM B C) A = ‖a‖ ∧
      ‖b‖ < ‖a‖ := by
  obtain ⟨h1, h2, h3⟩ := rad_eq h
  have h4 := rad_lt_dist h
  have hM : ptM B C = (B + C) / 2 := by
    simp only [ptM, midpoint_eq_smul_add, Complex.real_smul, invOf_eq_inv]
    push_cast
    ring
  have hr : rad B C = ‖C - ptM B C‖ := by rw [h2, dist_comm, dist_eq_norm]
  have hd : dist (ptM B C) A = ‖A - ptM B C‖ := by rw [dist_comm, dist_eq_norm]
  have hb : C - ptM B C ≠ 0 := by
    rw [hr] at h3
    exact norm_pos_iff.mp h3
  have ha : A - ptM B C ≠ 0 := by
    rw [hd] at h4
    exact norm_pos_iff.mp (h3.trans h4)
  refine ⟨A - ptM B C, C - ptM B C, rfl, ?_, rfl, ha, hb, ?_, hr, hd, by rwa [hr, hd] at h4⟩
  · rw [hM]; ring
  · have ha' : conj (A - ptM B C) ≠ 0 := (map_ne_zero _).mpr ha
    unfold ptU
    rw [hr, hd]
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj']
    field_simp
    ring

/-- Auxiliary for `cau6.a.similar` and `cau6.a.oriented` of `Ngay_2.tex`: the relations between the
vectors `UB, UC` and `AB, AC`, with `k = r/MA`. -/
lemma vectors_U {A B C : ℂ} (h : AcuteAtA A B C) :
    0 < rad B C / dist (ptM B C) A ∧ rad B C / dist (ptM B C) A < 1 ∧
      ‖B - ptU A B C‖ = rad B C / dist (ptM B C) A * ‖B - A‖ ∧
      ‖C - ptU A B C‖ = rad B C / dist (ptM B C) A * ‖C - A‖ ∧
      (C - ptU A B C) * conj (B - A) = -conj (C - A) * (B - ptU A B C) ∧
      conj (B - ptU A B C) * (C - ptU A B C) =
        -(((rad B C / dist (ptM B C) A) ^ 2 : ℝ) : ℂ) * conj (conj (B - A) * (C - A)) := by
  obtain ⟨a, b, hA, hB, hC, ha, hb, hU, hr, hd, hlt⟩ := coords h
  have ha' : conj a ≠ 0 := (map_ne_zero _).mpr ha
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hBU : B - ptU A B C = -(b / conj a * conj (a + b)) := by
    have : B - ptU A B C = -b - b * conj b / conj a := by linear_combination hB - hU
    rw [this, map_add]; field_simp; ring
  have hCU : C - ptU A B C = b / conj a * conj (a - b) := by
    have : C - ptU A B C = b - b * conj b / conj a := by linear_combination hC - hU
    rw [this, map_sub]; field_simp
  have hBA : B - A = -(a + b) := by linear_combination hB - hA
  have hCA : C - A = -(a - b) := by linear_combination hC - hA
  rw [hr, hd, hBU, hCU, hBA, hCA]
  refine ⟨by positivity, (div_lt_one hna).mpr hlt, ?_, ?_, ?_, ?_⟩
  · rw [norm_neg, norm_neg, norm_mul, norm_div, Complex.norm_conj, Complex.norm_conj]
  · rw [norm_neg, norm_mul, norm_div, Complex.norm_conj, Complex.norm_conj]
  · simp only [map_neg]; ring
  · push_cast
    rw [div_pow, ← Complex.mul_conj', ← Complex.mul_conj']
    simp only [map_neg, map_mul, map_div₀, Complex.conj_conj, map_add, map_sub]
    field_simp

/-- Auxiliary for `cau6.a.phi` of `Ngay_2.tex`: the points of the triangle and `U` are distinct. -/
lemma ne_facts {A B C : ℂ} (h : AcuteAtA A B C) :
    B - A ≠ 0 ∧ C - A ≠ 0 ∧ C - B ≠ 0 ∧ B - ptU A B C ≠ 0 ∧ C - ptU A B C ≠ 0 := by
  have hn := affineIndependent_iff_not_collinear_set.mp h.indep
  have h1 := ne₁₂_of_not_collinear hn
  have h2 := ne₁₃_of_not_collinear hn
  have h3 := ne₂₃_of_not_collinear hn
  refine ⟨sub_ne_zero.mpr h1.symm, sub_ne_zero.mpr h2.symm, sub_ne_zero.mpr h3.symm, ?_, ?_⟩
  · intro h0
    apply ptU_notMem h
    rw [← sub_eq_zero.mp h0]
    exact left_mem_affineSpan_pair ℝ B C
  · intro h0
    apply ptU_notMem h
    rw [← sub_eq_zero.mp h0]
    exact right_mem_affineSpan_pair ℝ B C

/-- Auxiliary for `cau6.a.phi` of `Ngay_2.tex`: real parametrization of a line of the plane. -/
lemma mem_line_iff {P Q Z : ℂ} : Z ∈ line[ℝ, P, Q] ↔ ∃ t : ℝ, Z = P + t * (Q - P) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine exists_congr fun t => ?_
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, add_comm]
  exact eq_comm

/-- Auxiliary for `cau6.a.oriented` of `Ngay_2.tex`: `ang x y` is the argument of `x̄ y`. -/
lemma ang_eq_arg (x y : ℂ) : ang x y = (Complex.arg (conj x * y) : Real.Angle) :=
  Complex.oangle x y

/-- Auxiliary for `cau6.a.end` of `Ngay_2.tex`: angles between lines agree modulo `180°` when the
products `x̄ y` differ by a nonzero real factor. -/
lemma two_zsmul_ang_eq {x y x' y' : ℂ} {r : ℝ} (hr : r ≠ 0)
    (h : conj x' * y' = r * (conj x * y)) : (2 : ℤ) • ang x y = (2 : ℤ) • ang x' y' := by
  rw [ang_eq_arg, ang_eq_arg, h]
  rcases eq_or_ne (conj x * y) 0 with h0 | h0
  · rw [h0, mul_zero]
  rcases hr.lt_or_gt with hr | hr
  · have : (r : ℂ) * (conj x * y) = -(((-r : ℝ) : ℂ) * (conj x * y)) := by push_cast; ring
    have hr' : 0 < -r := by linarith
    rw [this, Complex.arg_neg_coe_angle
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr'.ne') h0), Complex.arg_real_mul _ hr', smul_add,
      Real.Angle.two_zsmul_coe_pi, add_zero]
  · rw [Complex.arg_real_mul _ hr]

/-- Auxiliary for `cau6.a.angleU` of `Ngay_2.tex`: supplementary angles from the product `x̄ y`. -/
lemma angle_eq_pi_sub {x y x' y' : ℂ} {k : ℝ} (hk : 0 < k) (hx : ‖x‖ = k * ‖x'‖)
    (hy : ‖y‖ = k * ‖y'‖) (h : conj x * y = -((k ^ 2 : ℝ) : ℂ) * conj (conj x' * y')) :
    InnerProductGeometry.angle x y = Real.pi - InnerProductGeometry.angle x' y' := by
  unfold InnerProductGeometry.angle
  rw [← Real.arccos_neg]
  congr 1
  have h1 : (conj x * y).re = k ^ 2 * -(conj x' * y').re := by
    rw [h, ← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.conj_re]
    ring
  rw [Complex.inner, Complex.inner, mul_comm y, mul_comm y', h1, hx, hy,
    show k * ‖x'‖ * (k * ‖y'‖) = k ^ 2 * (‖x'‖ * ‖y'‖) by ring,
    mul_div_mul_left _ _ (pow_pos hk 2).ne', neg_div]

/-! ### The point `U` satisfies the two equalities -/

/-- `cau6.a.similar` of `Ngay_2.tex`: `△MUB ∼ △MBA` and `△MUC ∼ △MCA`. -/
theorem similar_triangles {A B C : ℂ} (h : AcuteAtA A B C) :
    Similar ![ptM B C, ptU A B C, B] ![ptM B C, B, A] ∧
      Similar ![ptM B C, ptU A B C, C] ![ptM B C, C, A] := by
  obtain ⟨hk, -, hB, hC, -, -⟩ := vectors_U h
  obtain ⟨h1, h2, h3⟩ := rad_eq h
  have h4 := (ptU_spec h).2
  have hd : 0 < dist (ptM B C) A := h3.trans (rad_lt_dist h)
  have hMU : dist (ptM B C) (ptU A B C) = rad B C / dist (ptM B C) A * rad B C := by
    field_simp
    linarith
  have hMr : rad B C = rad B C / dist (ptM B C) A * dist (ptM B C) A := by field_simp
  have hMU' := hMU
  have hMr' := hMr
  rw [dist_comm] at hMU'
  have h1' := h1
  have h2' := h2
  rw [dist_comm] at h1' h2'
  have hBU : dist B (ptU A B C) = rad B C / dist (ptM B C) A * dist B A := by
    rw [dist_eq_norm, dist_eq_norm B A, hB]
  have hCU : dist C (ptU A B C) = rad B C / dist (ptM B C) A * dist C A := by
    rw [dist_eq_norm, dist_eq_norm C A, hC]
  constructor <;> rw [similar_iff_exists_pos_dist_eq] <;>
    refine ⟨rad B C / dist (ptM B C) A, hk, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dist_self, mul_zero]
    · rw [hMU, ← h1]
    · rw [← h1, ← hMr]
    · rw [hMU', ← h1']
    · rw [dist_comm, hBU]
    · rw [← h1', dist_comm A, ← hMr]
    · rw [hBU, dist_comm A]
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dist_self, mul_zero]
    · rw [hMU, ← h2]
    · rw [← h2, ← hMr]
    · rw [hMU', ← h2']
    · rw [dist_comm, hCU]
    · rw [← h2', dist_comm A, ← hMr]
    · rw [hCU, dist_comm A]

/-- `cau6.a.similar` of `Ngay_2.tex`: `UB/AB = UC/AC = r/MA < 1`. -/
theorem ratios_U {A B C : ℂ} (h : AcuteAtA A B C) :
    dist (ptU A B C) B / dist A B = rad B C / dist (ptM B C) A ∧
      dist (ptU A B C) C / dist A C = rad B C / dist (ptM B C) A ∧
      rad B C / dist (ptM B C) A < 1 := by
  obtain ⟨-, hk, hB, hC, -, -⟩ := vectors_U h
  obtain ⟨h1, h2, -⟩ := ne_facts h
  refine ⟨?_, ?_, hk⟩
  · rw [dist_comm, dist_comm A B, dist_eq_norm, dist_eq_norm, hB,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h1)]
  · rw [dist_comm, dist_comm A C, dist_eq_norm, dist_eq_norm, hC,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h2)]

/-- `cau6.a.similar` of `Ngay_2.tex`: `∠BUM = ∠ABC` and `∠MUC = ∠ACB`. -/
theorem angles_U {A B C : ℂ} (h : AcuteAtA A B C) :
    ∠ B (ptU A B C) (ptM B C) = ∠ A B C ∧ ∠ (ptM B C) (ptU A B C) C = ∠ A C B := by
  obtain ⟨a, b, -, hB, hC, -⟩ := coords h
  obtain ⟨s1, s2⟩ := similar_triangles h
  constructor
  · rw [angle_comm, s1.angle_eq, angle_comm]
    unfold EuclideanGeometry.angle
    have : C -ᵥ B = (2 : ℝ) • (ptM B C -ᵥ B) := by
      simp only [vsub_eq_sub, Complex.real_smul]
      push_cast
      linear_combination hB + hC
    rw [this, InnerProductGeometry.angle_smul_right_of_pos _ _ two_pos]
  · rw [s2.angle_eq, angle_comm]
    unfold EuclideanGeometry.angle
    have : B -ᵥ C = (2 : ℝ) • (ptM B C -ᵥ C) := by
      simp only [vsub_eq_sub, Complex.real_smul]
      push_cast
      linear_combination hB + hC
    rw [this, InnerProductGeometry.angle_smul_right_of_pos _ _ two_pos]

/-- `cau6.a.angleU` of `Ngay_2.tex`: `∠BUC = ∠BUM + ∠MUC = ∠ABC + ∠ACB = 180° − ∠BAC`. -/
theorem angle_BUC {A B C : ℂ} (h : AcuteAtA A B C) :
    ∠ B (ptU A B C) C = ∠ B (ptU A B C) (ptM B C) + ∠ (ptM B C) (ptU A B C) C ∧
      ∠ B (ptU A B C) (ptM B C) + ∠ (ptM B C) (ptU A B C) C = ∠ A B C + ∠ A C B ∧
      ∠ A B C + ∠ A C B = Real.pi - ∠ B A C := by
  obtain ⟨hk, -, hB, hC, -, hp⟩ := vectors_U h
  obtain ⟨h1, h2⟩ := angles_U h
  have h3 : ∠ B (ptU A B C) C = Real.pi - ∠ B A C := angle_eq_pi_sub hk hB hC hp
  have h4 := angle_add_angle_add_angle_eq_pi C (sub_ne_zero.mp (ne_facts h).1)
  rw [angle_comm B C A, angle_comm C A B] at h4
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- `cau6.a.angleU` of `Ngay_2.tex`: `U` satisfies both equalities of the problem. -/
theorem U_satisfies {A B C : ℂ} (h : AcuteAtA A B C) :
    dist (ptU A B C) B / dist (ptU A B C) C = dist A B / dist A C ∧
      ∠ B (ptU A B C) C = Real.pi - ∠ B A C := by
  obtain ⟨hk, -, hB, hC, -, hp⟩ := vectors_U h
  refine ⟨?_, angle_eq_pi_sub hk hB hC hp⟩
  rw [dist_comm, dist_comm _ C, dist_comm A B, dist_comm A C, dist_eq_norm, dist_eq_norm,
    dist_eq_norm, dist_eq_norm, hB, hC, mul_div_mul_left _ _ hk.ne']

/-! ### The direct similarities `Ψ` and `Φ` with centre `U` -/

/-- `cau6.a.oriented` of `Ngay_2.tex`: `(BX, CY) ≡ 180° − (AB, AC) ≡ (UB, UC)` modulo `360°`. -/
theorem oriented_angles {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) :
    ang (X - B) (Y - C) = (Real.pi : Real.Angle) - ang (B - A) (C - A) ∧
      (Real.pi : Real.Angle) - ang (B - A) (C - A) = ang (B - ptU A B C) (C - ptU A B C) := by
  obtain ⟨hk, -, -, -, -, hp⟩ := vectors_U h
  obtain ⟨h1, h2, -⟩ := ne_facts h
  obtain ⟨w, hw, -, hX, hY⟩ := hc.param
  have hw' : conj w * w = 1 := by rw [Complex.conj_mul', hw]; norm_num
  have h0 : conj (conj (B - A) * (C - A)) ≠ 0 :=
    (map_ne_zero _).mpr (mul_ne_zero ((map_ne_zero _).mpr h1) h2)
  have key : (Complex.arg (-conj (conj (B - A) * (C - A))) : Real.Angle) =
      (Real.pi : Real.Angle) - ang (B - A) (C - A) := by
    rw [Complex.arg_neg_coe_angle h0, Complex.arg_conj_coe_angle, ang_eq_arg]
    abel
  constructor
  · rw [← key, ang_eq_arg]
    congr 2
    have e1 : X - B = w * conj (B - A) := by rw [hX]; ring
    have e2 : Y - C = -(w * conj (C - A)) := by rw [hY]; ring
    rw [e1, e2, map_mul, map_mul]
    linear_combination (-(conj (conj (B - A)) * conj (C - A))) * hw'
  · rw [← key, ang_eq_arg, hp, neg_mul, ← mul_neg, Complex.arg_real_mul _ (pow_pos hk 2)]

/-- `cau6.a.oriented` of `Ngay_2.tex`: `CY/BX = AC/AB = UC/UB`. -/
theorem length_ratios {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) :
    dist C Y / dist B X = dist A C / dist A B ∧
      dist A C / dist A B = dist (ptU A B C) C / dist (ptU A B C) B := by
  obtain ⟨hk, -, hB, hC, -, -⟩ := vectors_U h
  obtain ⟨w, hw, -, hX, hY⟩ := hc.param
  constructor
  · have e1 : X - B = w * conj (B - A) := by rw [hX]; ring
    have e2 : Y - C = -(w * conj (C - A)) := by rw [hY]; ring
    rw [dist_comm C Y, dist_comm B X, dist_comm A C, dist_comm A B, dist_eq_norm, dist_eq_norm,
      dist_eq_norm, dist_eq_norm, e1, e2, norm_neg, norm_mul, norm_mul, hw, one_mul, one_mul,
      Complex.norm_conj, Complex.norm_conj]
  · rw [dist_comm _ C, dist_comm _ B, dist_comm (ptU A B C) C, dist_comm (ptU A B C) B,
      dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, hB, hC, mul_div_mul_left _ _ hk.ne']

/-- The direct similarity with centre `O` that sends `P` to `Q` (`P ≠ O`), used for `Ψ` and `Φ` in
`cau6.a.psi` and `cau6.a.phi` of `Ngay_2.tex`: `z ↦ O + (Q − O)/(P − O) · (z − O)`. -/
noncomputable def directSim (O P Q z : ℂ) : ℂ := O + (Q - O) / (P - O) * (z - O)

/-- `cau6.a.psi` of `Ngay_2.tex`: `directSim O P Q` fixes `O`, sends `P` to `Q`, and multiplies all
distances by `OQ/OP`. -/
theorem directSim_spec {O P : ℂ} (hP : P ≠ O) (Q : ℂ) :
    directSim O P Q O = O ∧ directSim O P Q P = Q ∧
      ∀ z z', dist (directSim O P Q z) (directSim O P Q z') = dist O Q / dist O P * dist z z' := by
  have hP' : P - O ≠ 0 := sub_ne_zero.mpr hP
  unfold directSim
  refine ⟨by ring, by field_simp; ring, fun z z' => ?_⟩
  rw [dist_comm O Q, dist_comm O P, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    ← norm_div, ← norm_mul]
  congr 1
  ring

/-- The similarity `Ψ` of `cau6.a.psi` of `Ngay_2.tex`: centre `U`, sending `B` to `C`. -/
noncomputable def Psi (A B C : ℂ) : ℂ → ℂ := directSim (ptU A B C) B C

/-- The similarity `Φ` of `cau6.a.phi` of `Ngay_2.tex`: centre `U`, sending `B` to `X`. -/
noncomputable def Phi (A B C X : ℂ) : ℂ → ℂ := directSim (ptU A B C) B X

/-- `cau6.a.psi` of `Ngay_2.tex`: `Ψ` sends the vector `BX` to the vector `CY`, and
`Ψ(X) = Y`. -/
theorem Psi_X {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) :
    Psi A B C X - Psi A B C B = Y - C ∧ Psi A B C X = Y := by
  obtain ⟨-, -, -, -, hr, -⟩ := vectors_U h
  obtain ⟨-, -, -, hBU, -⟩ := ne_facts h
  obtain ⟨w, -, -, hX, hY⟩ := hc.param
  have hB : Psi A B C B = C := (directSim_spec (sub_ne_zero.mp hBU) C).2.1
  have h1 : Psi A B C X - Psi A B C B = Y - C := by
    have : Psi A B C X - Psi A B C B = (C - ptU A B C) / (B - ptU A B C) * (X - B) := by
      unfold Psi directSim; ring
    rw [this, hX, hY, div_mul_eq_mul_div, div_eq_iff hBU]
    linear_combination w * hr
  refine ⟨h1, ?_⟩
  rw [hB] at h1
  linear_combination h1

/-- `cau6.a.phi` of `Ngay_2.tex`: `UB < AB = BX`, hence `X ≠ U`. -/
theorem X_ne_U {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) :
    dist (ptU A B C) B < dist A B ∧ dist A B = dist B X ∧ X ≠ ptU A B C := by
  obtain ⟨hk, hk1, hB, -, -, -⟩ := vectors_U h
  obtain ⟨h1, -⟩ := ne_facts h
  obtain ⟨w, hw, -, hX, -⟩ := hc.param
  have e1 : X - B = w * conj (B - A) := by rw [hX]; ring
  have l1 : dist (ptU A B C) B < dist A B := by
    rw [dist_comm, dist_comm A B, dist_eq_norm, dist_eq_norm, hB]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr h1) hk1
  have l2 : dist A B = dist B X := by
    rw [dist_comm A B, dist_comm B X, dist_eq_norm, dist_eq_norm, e1, norm_mul, hw, one_mul,
      Complex.norm_conj]
  refine ⟨l1, l2, ?_⟩
  rintro h0
  rw [l2, h0, dist_comm] at l1
  exact lt_irrefl _ l1

/-- `cau6.a.phi` of `Ngay_2.tex`: two direct similarities with the same centre commute. -/
theorem directSim_comm (O P Q P' Q' z : ℂ) :
    directSim O P Q (directSim O P' Q' z) = directSim O P' Q' (directSim O P Q z) := by
  unfold directSim
  ring

/-- `cau6.a.phi` of `Ngay_2.tex`: `Φ(C) = Y`. -/
theorem Phi_C {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) :
    Phi A B C X (ptU A B C) = ptU A B C ∧ Phi A B C X B = X ∧ Phi A B C X C = Y := by
  obtain ⟨-, -, -, hBU, -⟩ := ne_facts h
  have hB : Psi A B C B = C := (directSim_spec (sub_ne_zero.mp hBU) C).2.1
  obtain ⟨h1, h2, -⟩ := directSim_spec (sub_ne_zero.mp hBU) X
  refine ⟨h1, h2, ?_⟩
  calc Phi A B C X C = Phi A B C X (Psi A B C B) := by rw [hB]
    _ = Psi A B C (Phi A B C X B) := directSim_comm _ _ _ _ _ _
    _ = Psi A B C X := by rw [show Phi A B C X B = X from h2]
    _ = Y := (Psi_X h hc).2

/-- Auxiliary for `cau6.a.phi` of `Ngay_2.tex`: the multiplier `l` of `Φ`, with `l ≠ 0, 1`. -/
lemma exists_multiplier {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) :
    ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (∀ z, Phi A B C X z = ptU A B C + l * (z - ptU A B C)) ∧
      X - ptU A B C = l * (B - ptU A B C) ∧ Y - ptU A B C = l * (C - ptU A B C) := by
  obtain ⟨h1, -, -, hBU, -⟩ := ne_facts h
  obtain ⟨-, h2, h3⟩ := X_ne_U h hc
  obtain ⟨-, h4, h5⟩ := Phi_C h hc
  have hB : X - ptU A B C = (X - ptU A B C) / (B - ptU A B C) * (B - ptU A B C) := by field_simp
  refine ⟨(X - ptU A B C) / (B - ptU A B C), div_ne_zero (sub_ne_zero.mpr h3) hBU, ?_,
    fun z => rfl, hB, ?_⟩
  · intro h0
    rw [h0, one_mul] at hB
    have : X = B := by linear_combination hB
    rw [this, dist_self, dist_eq_zero] at h2
    exact h1 (sub_eq_zero.mpr h2.symm)
  · nth_rewrite 1 [← h5]
    unfold Phi directSim
    ring

/-- `cau6.a.phi` of `Ngay_2.tex`: `X ≠ Y`, so the line `XY` is well defined, and `Φ` maps the line
`BC` onto the line `XY`. -/
theorem Phi_line {A B C X Y : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) :
    X ≠ Y ∧ Phi A B C X '' (line[ℝ, B, C] : Set ℂ) = (line[ℝ, X, Y] : Set ℂ) := by
  obtain ⟨l, hl, -, hP, hX, hY⟩ := exists_multiplier h hc
  obtain ⟨-, -, h3, -⟩ := ne_facts h
  constructor
  · intro h0
    apply mul_ne_zero hl h3
    linear_combination hX - hY - h0
  · ext z
    simp only [Set.mem_image, SetLike.mem_coe, mem_line_iff]
    constructor
    · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
      refine ⟨t, ?_⟩
      rw [hP]
      linear_combination (t - 1) * hX - t * hY
    · rintro ⟨t, rfl⟩
      refine ⟨B + t * (C - B), ⟨t, rfl⟩, ?_⟩
      rw [hP]
      linear_combination (t - 1) * hX - t * hY

/-! ### Conclusion -/

/-- `cau6.a.end` of `Ngay_2.tex`: `∠UBD ≡ ∠UXD` and `∠UCD ≡ ∠UYD` modulo `180°`. -/
theorem angles_mod_pi {A B C X Y D : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) (hD : D ∈ line[ℝ, B, C]) (hD' : D ∈ line[ℝ, X, Y])
    (hB : D ≠ B) (hC : D ≠ C) (hX : D ≠ X) (hY : D ≠ Y) :
    (2 : ℤ) • ang (ptU A B C - B) (D - B) = (2 : ℤ) • ang (ptU A B C - X) (D - X) ∧
      (2 : ℤ) • ang (ptU A B C - C) (D - C) = (2 : ℤ) • ang (ptU A B C - Y) (D - Y) := by
  obtain ⟨l, hl, -, -, hlX, hlY⟩ := exists_multiplier h hc
  obtain ⟨s, hs⟩ := mem_line_iff.mp hD
  obtain ⟨t, ht⟩ := mem_line_iff.mp hD'
  have hs0 : s ≠ 0 := by rintro rfl; apply hB; rw [hs]; simp
  have ht0 : t ≠ 0 := by rintro rfl; apply hX; rw [ht]; simp
  have hs1 : s - 1 ≠ 0 := by
    intro h0
    have : s = 1 := by linarith
    subst this; apply hC; rw [hs]; simp
  have ht1 : t - 1 ≠ 0 := by
    intro h0
    have : t = 1 := by linarith
    subst this; apply hY; rw [ht]; simp
  have hs0' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hs1' : (s : ℂ) - 1 ≠ 0 := by exact_mod_cast hs1
  have hnl : ‖l‖ ≠ 0 := norm_ne_zero_iff.mpr hl
  have hYX : Y - X = l * (C - B) := by linear_combination hlY - hlX
  constructor
  · refine two_zsmul_ang_eq (r := ‖l‖ ^ 2 * t / s)
      (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hnl) ht0) hs0) ?_
    have e1 : ptU A B C - X = l * (ptU A B C - B) := by linear_combination -hlX
    have e2 : D - X = t * (l * (C - B)) := by rw [← hYX]; linear_combination ht
    have e3 : D - B = s * (C - B) := by linear_combination hs
    rw [e1, e2, e3, map_mul]
    push_cast
    rw [← Complex.mul_conj']
    field_simp
  · refine two_zsmul_ang_eq (r := ‖l‖ ^ 2 * (t - 1) / (s - 1))
      (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hnl) ht1) hs1) ?_
    have e1 : ptU A B C - Y = l * (ptU A B C - C) := by linear_combination -hlY
    have e2 : D - Y = (t - 1) * (l * (C - B)) := by rw [← hYX]; linear_combination ht
    have e3 : D - C = (s - 1) * (C - B) := by linear_combination hs
    rw [e1, e2, e3, map_mul]
    push_cast
    rw [← Complex.mul_conj']
    field_simp

/-- Auxiliary for `cau6.a.end` of `Ngay_2.tex`: if `z ↦ U + l (z − U)`, `l ≠ 1`, sends the line `BC`,
which does not contain `U`, to the line `XY`, then `B`, `X` and a common point `D ≠ B, X` of the two
lines are not collinear. -/
lemma not_collinear_aux {U B C X Y D l : ℂ} (hCB : C - B ≠ 0) (hU : U ∉ line[ℝ, B, C])
    (hl : l ≠ 1) (hlX : X - U = l * (B - U)) (hlY : Y - U = l * (C - U))
    (hD : D ∈ line[ℝ, B, C]) (hD' : D ∈ line[ℝ, X, Y]) (hB : D ≠ B) (hX : D ≠ X) :
    ¬ Collinear ℝ ({B, X, D} : Set ℂ) := by
  intro hcol
  have hXm : X ∈ line[ℝ, B, D] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hB.symm
  obtain ⟨x, hx⟩ := mem_line_iff.mp hXm
  obtain ⟨s, hs⟩ := mem_line_iff.mp hD
  obtain ⟨t, ht⟩ := mem_line_iff.mp hD'
  have ht0 : t ≠ 0 := by rintro rfl; apply hX; rw [ht]; simp
  have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hDB : D - B = s * (C - B) := by linear_combination hs
  have hYX : Y - X = l * (C - B) := by linear_combination hlY - hlX
  have h1 : (l * t - s * (1 - x)) * (C - B) = 0 := by
    linear_combination -ht - hx - t * hYX + (1 - x) * hDB
  have h2 : l = ((s * (1 - x) / t : ℝ) : ℂ) := by
    have := (mul_eq_zero.mp h1).resolve_right hCB
    push_cast
    rw [eq_div_iff ht0']
    linear_combination this
  generalize s * (1 - x) / t = m at h2
  subst h2
  have hm : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hl
  apply hU
  rw [mem_line_iff]
  refine ⟨-(x * s / (m - 1)), ?_⟩
  push_cast
  field_simp
  linear_combination hlX - hx - x * hDB

/-- `cau6.a.end` of `Ngay_2.tex`: `BXD` and `CYD` are nondegenerate triangles, so their circumcircles
exist and are unique. -/
theorem triangles_nondegenerate {A B C X Y D : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ}
    (h : AcuteAtA A B C) (hc : Config A B C d₁ d₂ X Y) (hD : D ∈ line[ℝ, B, C])
    (hD' : D ∈ line[ℝ, X, Y]) (hB : D ≠ B) (hC : D ≠ C) (hX : D ≠ X) (hY : D ≠ Y) :
    AffineIndependent ℝ ![B, X, D] ∧ AffineIndependent ℝ ![C, Y, D] := by
  obtain ⟨l, -, hl, -, hlX, hlY⟩ := exists_multiplier h hc
  obtain ⟨-, -, h3, -⟩ := ne_facts h
  have hU := ptU_notMem h
  rw [affineIndependent_iff_not_collinear_set, affineIndependent_iff_not_collinear_set]
  refine ⟨not_collinear_aux h3 hU hl hlX hlY hD hD' hB hX, ?_⟩
  rw [Set.pair_comm] at hU hD hD'
  exact not_collinear_aux (by rwa [← neg_sub, neg_ne_zero]) hU hl hlY hlX hD hD' hC hY

/-- Auxiliary for `cau6.a.end` of `Ngay_2.tex`: `B, D, U` are not collinear when `U` is not on the
line `BC` and `D ≠ B` is on it. -/
lemma not_collinear_UBD {U B C D : ℂ} (hU : U ∉ line[ℝ, B, C]) (hD : D ∈ line[ℝ, B, C])
    (hB : D ≠ B) : ¬ Collinear ℝ ({U, B, D} : Set ℂ) := by
  intro hcol
  have hUm : U ∈ line[ℝ, B, D] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hB.symm
  obtain ⟨x, hx⟩ := mem_line_iff.mp hUm
  obtain ⟨s, hs⟩ := mem_line_iff.mp hD
  apply hU
  rw [mem_line_iff]
  refine ⟨x * s, ?_⟩
  push_cast
  linear_combination hx + x * hs

attribute [local instance] Complex.finrank_real_complex_fact in
/-- Auxiliary for `cau6.a.end` of `Ngay_2.tex`: converse of the inscribed angle theorem, in terms of
`ang`. -/
lemma cospherical_of_ang {U B X D : ℂ}
    (h : (2 : ℤ) • ang (U - B) (D - B) = (2 : ℤ) • ang (U - X) (D - X))
    (hn : ¬ Collinear ℝ ({U, B, D} : Set ℂ)) : Cospherical ({B, X, D, U} : Set ℂ) := by
  letI : Module.Oriented ℝ ℂ (Fin 2) := ⟨Complex.orientation⟩
  refine (cospherical_of_two_zsmul_oangle_eq_of_not_collinear (p₁ := U) (p₂ := B) (p₃ := X)
    (p₄ := D) h hn).subset ?_
  intro z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- `cau6.a.end` of `Ngay_2.tex`: `U` lies on both circles `(BXD)` and `(CYD)`, and `U ≠ D`. -/
theorem U_mem_circles {A B C X Y D : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) (hD : D ∈ line[ℝ, B, C]) (hD' : D ∈ line[ℝ, X, Y])
    (hB : D ≠ B) (hC : D ≠ C) (hX : D ≠ X) (hY : D ≠ Y) :
    Cospherical ({B, X, D, ptU A B C} : Set ℂ) ∧ Cospherical ({C, Y, D, ptU A B C} : Set ℂ) ∧
      ptU A B C ≠ D := by
  obtain ⟨h1, h2⟩ := angles_mod_pi h hc hD hD' hB hC hX hY
  have hU := ptU_notMem h
  refine ⟨cospherical_of_ang h1 (not_collinear_UBD hU hD hB), ?_, fun h0 => hU (h0 ▸ hD)⟩
  rw [Set.pair_comm] at hU hD
  exact cospherical_of_ang h2 (not_collinear_UBD hU hD hC)

/-- Auxiliary for `cau6.a.end` of `Ngay_2.tex`: two spheres of the plane that share three distinct
points are equal. -/
lemma sphere_eq_of_three {s₁ s₂ : Sphere ℂ} {P Q R : ℂ} (hPQ : P ≠ Q) (hRP : R ≠ P) (hRQ : R ≠ Q)
    (hP₁ : P ∈ s₁) (hQ₁ : Q ∈ s₁) (hR₁ : R ∈ s₁) (hP₂ : P ∈ s₂) (hQ₂ : Q ∈ s₂) (hR₂ : R ∈ s₂) :
    s₁ = s₂ := by
  by_contra hs
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two Complex.finrank_real_complex hs hPQ
    hP₁ hQ₁ hR₁ hP₂ hQ₂ hR₂ with h | h
  · exact hRP h
  · exact hRQ h

/-- `cau6.a.end` of `Ngay_2.tex`: `S = U`. A point `S ≠ D` lies on both circles `(BXD)` and `(CYD)`
if and only if `S = U`; in particular `S` exists and is unique. -/
theorem S_eq_U {A B C X Y D : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) (hD : D ∈ line[ℝ, B, C]) (hD' : D ∈ line[ℝ, X, Y])
    (hB : D ≠ B) (hC : D ≠ C) (hX : D ≠ X) (hY : D ≠ Y) (S : ℂ) :
    (S ≠ D ∧ Cospherical ({B, X, D, S} : Set ℂ) ∧ Cospherical ({C, Y, D, S} : Set ℂ)) ↔
      S = ptU A B C := by
  obtain ⟨u1, u2, hUD⟩ := U_mem_circles h hc hD hD' hB hC hX hY
  constructor
  swap
  · rintro rfl
    exact ⟨hUD, u1, u2⟩
  rintro ⟨hSD, c1, c2⟩
  obtain ⟨n1, n2⟩ := triangles_nondegenerate h hc hD hD' hB hC hX hY
  have hBX := ne₁₂_of_not_collinear (affineIndependent_iff_not_collinear_set.mp n1)
  have hCY := ne₁₂_of_not_collinear (affineIndependent_iff_not_collinear_set.mp n2)
  have hBC : B ≠ C := (sub_ne_zero.mp (ne_facts h).2.2.1).symm
  rw [cospherical_iff_exists_sphere] at u1 u2 c1 c2
  obtain ⟨s1, u1⟩ := u1
  obtain ⟨s2, u2⟩ := u2
  obtain ⟨t1, c1⟩ := c1
  obtain ⟨t2, c2⟩ := c2
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Sphere.mem_coe] at u1 u2 c1 c2
  obtain ⟨b1, x1, d1, v1⟩ := u1
  obtain ⟨b2, x2, d2, v2⟩ := u2
  obtain ⟨b1', x1', d1', v1'⟩ := c1
  obtain ⟨b2', x2', d2', v2'⟩ := c2
  have e1 : t1 = s1 := sphere_eq_of_three hBX hB hX b1' x1' d1' b1 x1 d1
  have e2 : t2 = s2 := sphere_eq_of_three hCY hC hY b2' x2' d2' b2 x2 d2
  subst e1 e2
  have hne : t1 ≠ t2 := by
    rintro rfl
    have hcos : Cospherical ({D, B, C} : Set ℂ) := by
      rw [cospherical_iff_exists_sphere]
      refine ⟨t1, ?_⟩
      rintro z (rfl | rfl | rfl)
      exacts [d1, b1, b2]
    exact affineIndependent_iff_not_collinear_set.mp (hcos.affineIndependent_of_ne hB hC hBC)
      (collinear_insert_of_mem_affineSpan_pair hD)
  exact (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two Complex.finrank_real_complex hne
    hUD.symm d1 v1 v1' d2 v2 v2').resolve_left hSD

/-- **`cau6.a.main` of `Ngay_2.tex`** (Câu 6a): when the line `BC` meets the line `XY` at a point `D`
different from `B, C, X, Y`, and `S ≠ D` is the other common point of the circumcircles of `BXD` and
`CYD`, then `SB/SC = AB/AC` and `∠BSC = 180° − ∠BAC`. -/
theorem cau6_a {A B C X Y D S : ℂ} {d₁ d₂ : AffineSubspace ℝ ℂ} (h : AcuteAtA A B C)
    (hc : Config A B C d₁ d₂ X Y) (hD : D ∈ line[ℝ, B, C]) (hD' : D ∈ line[ℝ, X, Y])
    (hB : D ≠ B) (hC : D ≠ C) (hX : D ≠ X) (hY : D ≠ Y) (hS : S ≠ D)
    (hS₁ : Cospherical ({B, X, D, S} : Set ℂ)) (hS₂ : Cospherical ({C, Y, D, S} : Set ℂ)) :
    dist S B / dist S C = dist A B / dist A C ∧ ∠ B S C = Real.pi - ∠ B A C := by
  rw [(S_eq_U h hc hD hD' hB hC hX hY S).mp ⟨hS, hS₁, hS₂⟩]
  exact U_satisfies h

end VMO2027.Ngay2
