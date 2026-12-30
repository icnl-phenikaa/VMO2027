import VMO2027.Lib.SegmentMax

/-!
# Câu 3 of `Ngay_1.tex` — polynomials with equal maxima on given segments

Conventions: polynomials are `ℝ[X]`; "`max_{[a;b]} P = M`" is `IsMaxOnSegment P a b M` (attained
and an upper bound); "degree `n`" is `natDegree = n`.
-/

set_option autoImplicit false

open Polynomial

namespace VMO2027.Ngay1

/-! ### Part a) -/

/-- The polynomial `f(x) = 2x² + x + 5` of `cau3.def` of `Ngay_1.tex`. -/
noncomputable def f : ℝ[X] := 2 * X ^ 2 + X + 5

/-- The polynomial `g(x) = x² + 6x + 1` of `cau3.def` of `Ngay_1.tex`. -/
noncomputable def g : ℝ[X] := X ^ 2 + 6 * X + 1

/-- `cau3.a.deriv` of `Ngay_1.tex`: `f'(x) = 4x + 1 > 0` for `x ≥ 0`. -/
theorem f_deriv {x : ℝ} (hx : 0 ≤ x) :
    f.derivative.eval x = 4 * x + 1 ∧ 0 < f.derivative.eval x := by
  have h : f.derivative.eval x = 4 * x + 1 := by
    simp [f]; ring
  exact ⟨h, by rw [h]; positivity⟩

/-- `cau3.a.deriv` of `Ngay_1.tex`: `g'(x) = 2x + 6 > 0` for `x ≥ 0`. -/
theorem g_deriv {x : ℝ} (hx : 0 ≤ x) :
    g.derivative.eval x = 2 * x + 6 ∧ 0 < g.derivative.eval x := by
  have h : g.derivative.eval x = 2 * x + 6 := by
    simp [g]; norm_num
  exact ⟨h, by rw [h]; positivity⟩

/-- Auxiliary result used in the proof of `cau3.a.endpoint` of `Ngay_1.tex`: a polynomial with
positive derivative on `[0, ∞)` has its maximum on `[a; b]`, `0 ≤ a ≤ b`, at `b`. -/
lemma isMaxOnSegment_right_of_deriv_pos {P : ℝ[X]}
    (hP : ∀ x : ℝ, 0 ≤ x → 0 < P.derivative.eval x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IsMaxOnSegment P a b (P.eval b) := by
  have hmono : StrictMonoOn (fun x => P.eval x) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) P.continuous.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    rw [Polynomial.deriv]
    exact hP x (le_of_lt hx)
  refine ⟨⟨b, ⟨hab, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hmono.monotoneOn (ha.trans hx.1) (ha.trans hab) hx.2

/-- `cau3.a.endpoint` of `Ngay_1.tex`: on `[a; b]` with `0 ≤ a ≤ b`, the maximum of `f` is
`f(b)`. -/
theorem f_max_right {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IsMaxOnSegment f a b (f.eval b) :=
  isMaxOnSegment_right_of_deriv_pos (fun _ hx => (f_deriv hx).2) ha hab

/-- `cau3.a.endpoint` of `Ngay_1.tex`: on `[a; b]` with `0 ≤ a ≤ b`, the maximum of `g` is
`g(b)`. -/
theorem g_max_right {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IsMaxOnSegment g a b (g.eval b) :=
  isMaxOnSegment_right_of_deriv_pos (fun _ hx => (g_deriv hx).2) ha hab

/-- `cau3.a.main` of `Ngay_1.tex`, the boxed values: `f(1) = g(1) = 8`, `f(4) = g(4) = 41`. -/
theorem f_g_values :
    f.eval 1 = 8 ∧ g.eval 1 = 8 ∧ f.eval 4 = 41 ∧ g.eval 4 = 41 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [f, g]

/-- `cau3.a.main` of `Ngay_1.tex`: `max_{[0;1]} f = max_{[0;1]} g = 8` and
`max_{[2;4]} f = max_{[2;4]} g = 41`, with the maxima attained. -/
theorem cau3_a_values :
    (IsMaxOnSegment f 0 1 8 ∧ IsMaxOnSegment g 0 1 8) ∧
      (IsMaxOnSegment f 2 4 41 ∧ IsMaxOnSegment g 2 4 41) := by
  obtain ⟨h1, h2, h3, h4⟩ := f_g_values
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← h1]; exact f_max_right le_rfl zero_le_one
  · rw [← h2]; exact g_max_right le_rfl zero_le_one
  · rw [← h3]; exact f_max_right (by norm_num) (by norm_num)
  · rw [← h4]; exact g_max_right (by norm_num) (by norm_num)

/-- **`cau3.a.main` of `Ngay_1.tex`** (Câu 3a), literally: `max_{[0;1]} f = max_{[0;1]} g` and
`max_{[2;4]} f = max_{[2;4]} g`.

Formalization notes. `max` is written as `sSup` of the image. `cau3_a_values` shows that these
suprema are attained, so they are maxima. -/
theorem cau3_a :
    sSup ((fun x => f.eval x) '' Set.Icc 0 1) = sSup ((fun x => g.eval x) '' Set.Icc 0 1) ∧
      sSup ((fun x => f.eval x) '' Set.Icc 2 4) = sSup ((fun x => g.eval x) '' Set.Icc 2 4) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := cau3_a_values
  exact ⟨h1.sSup_eq.trans h2.sSup_eq.symm, h3.sSup_eq.trans h4.sSup_eq.symm⟩

/-! ### Part b) -/

/-- **`cau3.b.main` of `Ngay_1.tex`** (Câu 3b). The answer is yes: for every `n ≥ 2026`, all
pairwise disjoint segments `[a_1; b_1], …, [a_n; b_n]` and all real `M_1, …, M_n`, there are two
distinct real polynomials `P, Q`, both of degree `n`, with
`max_{[a_i; b_i]} P = max_{[a_i; b_i]} Q = M_i` for every `i`.

Formalization notes.
* The data `n, a, b, M` are universally quantified, as in the tex.
* Degenerate segments `a_i = b_i` are allowed, which is more general than the tex.
* The proof works for every `n` (`exists_two_polynomials_isMaxOnSegment`); `n ≥ 2026` is kept for
  faithfulness. -/
theorem cau3_b (n : ℕ) (_hn : 2026 ≤ n) (a b M : Fin n → ℝ) (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise fun i j => Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) :
    ∃ P Q : ℝ[X], P ≠ Q ∧ P.natDegree = n ∧ Q.natDegree = n ∧
      ∀ i, IsMaxOnSegment P (a i) (b i) (M i) ∧ IsMaxOnSegment Q (a i) (b i) (M i) :=
  exists_two_polynomials_isMaxOnSegment M hab hd

/-- **`cau3.b.main` of `Ngay_1.tex`, the boxed choice** (lines 213–237): for segments listed from
left to right, let `H = interp a b M`, `H − M_i = (x − c_i) H_i`, and let `K` be the maximum of all
`|H_i(x)/W_i(x)|` on the segments. Then `P = H + (K+1)W` and `Q = H + (K+2)W` are distinct, have
degree `n` with `x^n`-coefficients `K + 1` and `K + 2`, and have maximum `M_i` on `[a_i; b_i]`.

Formalization notes. The segments are assumed sorted, as after the relabelling in the tex;
`exists_sorting` provides it for arbitrary disjoint segments, and `cau3_b` does not assume it. -/
theorem cau3_b_boxed (n : ℕ) (hn : 2026 ≤ n) (a b M : Fin n → ℝ) (h : SortedSegments a b) :
    ∃ (Hi : Fin n → ℝ[X]) (K : ℝ),
      (∀ i, interp a b M - C (M i) = (X - C (node a b i)) * Hi i) ∧
      IsGreatest (ratioSet a b Hi) K ∧
      ∃ P Q : ℝ[X], P = interp a b M + C (K + 1) * nodeProd a b ∧
        Q = interp a b M + C (K + 2) * nodeProd a b ∧
        P ≠ Q ∧ P.natDegree = n ∧ Q.natDegree = n ∧
        P.coeff n = K + 1 ∧ Q.coeff n = K + 2 ∧
        ∀ i, IsMaxOnSegment P (a i) (b i) (M i) ∧ IsMaxOnSegment Q (a i) (b i) (M i) := by
  choose Hi hHi using interp_sub_eq h M
  obtain ⟨K, hK⟩ := exists_ratio_max (by omega) h Hi
  have hK0 : 0 ≤ K := by
    obtain ⟨i, x, _, hr⟩ := hK.1
    rw [hr]
    exact abs_nonneg _
  refine ⟨Hi, K, hHi, hK, perturb a b M (K + 1), perturb a b M (K + 2), rfl, rfl, fun hPQ => ?_,
    perturb_natDegree _ _ _ (by linarith), perturb_natDegree _ _ _ (by linarith),
    perturb_coeff _ _ _ _, perturb_coeff _ _ _ _, fun i =>
      ⟨perturb_isMax_of_bound h M hHi hK.2 (by linarith) i,
        perturb_isMax_of_bound h M hHi hK.2 (by linarith) i⟩⟩
  have h1 := congrArg (fun p => p.coeff n) hPQ
  simp only [perturb_coeff] at h1
  linarith

/-- Non-vacuity check for `cau3.b.main` of `Ngay_1.tex`: admissible data exist for every `n`, e.g.
`[a_i; b_i] = [2i; 2i + 1]`. -/
theorem cau3_b_data_exist (n : ℕ) : ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧
    Pairwise fun i j => Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)) := by
  refine ⟨fun i => 2 * (i : ℕ), fun i => 2 * (i : ℕ) + 1, fun i => by simp, fun i j hij => ?_⟩
  refine Set.disjoint_left.2 ?_
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  dsimp only at h1 h2 h3 h4
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    linarith
  · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
    linarith

end VMO2027.Ngay1
