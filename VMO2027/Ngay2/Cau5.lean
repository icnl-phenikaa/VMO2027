import VMO2027.Lib.IntPolynomial

/-!
# Câu 5 of `Ngay_2.tex` — divisibility of polynomial values

Conventions: `f, g ∈ ℤ[X]`; "nonconstant" is `0 < natDegree`; "`a ⋮ b`" is `ChiaHet a b`, which
requires `b ≠ 0`. `cond_iff_dvd` shows that condition `(*)` does not depend on that convention.
Sequences are indexed from `k = 1`.
-/

set_option autoImplicit false

open Polynomial

namespace VMO2027.Ngay2

/-- The relation `a ⋮ b` ("`a` is divisible by `b`", with `b ≠ 0`) of `cau5.def` of
`Ngay_2.tex`. -/
def ChiaHet (a b : ℤ) : Prop := b ≠ 0 ∧ b ∣ a

/-- Condition `(*)` of `cau5.def` of `Ngay_2.tex`: `f(n) ⋮ g(n)` for infinitely many positive
integers `n`. -/
def Cond (f g : ℤ[X]) : Prop :=
  {n : ℕ | 0 < n ∧ ChiaHet (f.eval (n : ℤ)) (g.eval (n : ℤ))}.Infinite

/-- `cau5.def` of `Ngay_2.tex`: for `g ≠ 0`, condition `(*)` is the same whether or not `0 ⋮ 0` is
allowed. -/
theorem cond_iff_dvd {f g : ℤ[X]} (hg : g ≠ 0) :
    Cond f g ↔ {n : ℕ | 0 < n ∧ g.eval (n : ℤ) ∣ f.eval (n : ℤ)}.Infinite := by
  constructor
  · exact fun h => h.mono fun n hn => ⟨hn.1, hn.2.2⟩
  · intro h
    refine Nat.frequently_atTop_iff_infinite.1 ?_
    exact ((Nat.frequently_atTop_iff_infinite.2 h).and_eventually
      (eventually_eval_ne_zero hg)).mono fun n hn => ⟨hn.1.1, hn.2, hn.1.2⟩

/-! ### Part a) -/

/-- The boxed choice `f(x) = x²` of `cau5.a.choice` of `Ngay_2.tex`. -/
noncomputable def fa : ℤ[X] := X ^ 2

/-- The boxed choice `g(x) = 2x` of `cau5.a.choice` of `Ngay_2.tex`. -/
noncomputable def ga : ℤ[X] := 2 * X

/-- `cau5.a.choice` of `Ngay_2.tex`: `f(n)/g(n) = n/2` for every positive integer `n`. -/
theorem fa_div_ga {n : ℕ} (hn : 0 < n) :
    ((fa.eval (n : ℤ) : ℤ) : ℚ) / ((ga.eval (n : ℤ) : ℤ) : ℚ) = (n : ℚ) / 2 := by
  have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [fa, ga, eval_pow, eval_X, eval_mul, eval_ofNat]
  push_cast
  field_simp

/-- `cau5.a.choice` of `Ngay_2.tex`: `f(n) ⋮ g(n)` for every even positive `n`. -/
theorem fa_chiaHet_ga {n : ℕ} (hn : 0 < n) (he : Even n) :
    ChiaHet (fa.eval (n : ℤ)) (ga.eval (n : ℤ)) := by
  obtain ⟨m, rfl⟩ := he
  simp only [ChiaHet, fa, ga, eval_pow, eval_X, eval_mul, eval_ofNat]
  exact ⟨by omega, m, by push_cast; ring⟩

/-- `cau5.a.choice` of `Ngay_2.tex`: `f(1) = 1`, `g(1) = 2`, and `1` is not divisible by `2`. -/
theorem fa_ga_one : fa.eval 1 = 1 ∧ ga.eval 1 = 2 ∧ ¬ ChiaHet (fa.eval 1) (ga.eval 1) := by
  have h1 : fa.eval 1 = 1 := by simp [fa]
  have h2 : ga.eval 1 = 2 := by simp [ga]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  rintro ⟨-, h⟩
  omega

/-- `cau5.a.main` of `Ngay_2.tex`, for the boxed polynomials: `x²` and `2x` are nonconstant,
satisfy `(*)`, and `f(m)` is not divisible by `g(m) ≠ 0` for some positive integer `m`. -/
theorem cau5_a_boxed :
    0 < fa.natDegree ∧ 0 < ga.natDegree ∧ Cond fa ga ∧
      ∃ m : ℕ, 0 < m ∧ ga.eval (m : ℤ) ≠ 0 ∧ ¬ ChiaHet (fa.eval (m : ℤ)) (ga.eval (m : ℤ)) := by
  refine ⟨by simp [fa], ?_, ?_, 1, one_pos, ?_, ?_⟩
  · have h : ga = C 2 * X := rfl
    rw [h, natDegree_C_mul_X _ two_ne_zero]
    exact one_pos
  · refine Set.infinite_of_forall_exists_gt fun N => ⟨2 * (N + 1), ⟨by omega, ?_⟩, by omega⟩
    exact fa_chiaHet_ga (by omega) (even_two_mul _)
  · rw [Nat.cast_one, fa_ga_one.2.1]
    exact two_ne_zero
  · rw [Nat.cast_one]
    exact fa_ga_one.2.2

/-- **`cau5.a.main` of `Ngay_2.tex`** (Câu 5a): there are nonconstant `f, g ∈ ℤ[x]` satisfying
`(*)` and a positive integer `m` such that `f(m)` is not divisible by `g(m)`.

Formalization notes. `g(m) ≠ 0` is included, so the failure is a true failure of divisibility. -/
theorem cau5_a : ∃ f g : ℤ[X], 0 < f.natDegree ∧ 0 < g.natDegree ∧ Cond f g ∧
    ∃ m : ℕ, 0 < m ∧ g.eval (m : ℤ) ≠ 0 ∧ ¬ ChiaHet (f.eval (m : ℤ)) (g.eval (m : ℤ)) :=
  ⟨fa, ga, cau5_a_boxed⟩

/-! ### Part b) -/

/-- `cau5.b.division` of `Ngay_2.tex`: `D f = g Q + R` with `D ∈ ℕ*`, `Q, R ∈ ℤ[x]`, and `R = 0` or
`deg R < deg g`. -/
theorem division_step (f : ℤ[X]) {g : ℤ[X]} (hg : 0 < g.natDegree) :
    ∃ (D : ℕ) (Q R : ℤ[X]), 0 < D ∧ C (D : ℤ) * f = g * Q + R ∧
      (R = 0 ∨ R.natDegree < g.natDegree) :=
  exists_int_division f (ne_zero_of_natDegree_gt hg)

/-- `cau5.b.multiple` of `Ngay_2.tex`: `R(n) = D f(n) − g(n) Q(n)` is a multiple of `g(n)` whenever
`f(n) ⋮ g(n)`. -/
theorem remainder_dvd {f g Q R : ℤ[X]} {D : ℕ} (h : C (D : ℤ) * f = g * Q + R) {n : ℤ}
    (hn : ChiaHet (f.eval n) (g.eval n)) :
    R.eval n = D * f.eval n - g.eval n * Q.eval n ∧ g.eval n ∣ R.eval n := by
  have he := congrArg (eval n) h
  rw [eval_mul, eval_C, eval_add, eval_mul] at he
  have hR : R.eval n = D * f.eval n - g.eval n * Q.eval n := by linarith
  refine ⟨hR, ?_⟩
  rw [hR]
  exact dvd_sub (hn.2.mul_left _) (dvd_mul_right _ _)

/-- `cau5.b.small` of `Ngay_2.tex`: the only multiple of `b` with absolute value below `|b|` is
`0`. -/
theorem eq_zero_of_dvd_of_abs_lt {a b : ℤ} (h : b ∣ a) (hlt : |a| < |b|) : a = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).2 h) hlt

/-- `cau5.b.zero` of `Ngay_2.tex` (Step 1): under `(*)` the remainder is `0`, so `D f = g Q`. -/
theorem remainder_eq_zero {f g Q R : ℤ[X]} {D : ℕ} (h : C (D : ℤ) * f = g * Q + R)
    (hR : R = 0 ∨ R.natDegree < g.natDegree) (hc : Cond f g) :
    R = 0 ∧ C (D : ℤ) * f = g * Q := by
  have hR0 : R = 0 := by
    rcases hR with hR | hR
    · exact hR
    · refine eq_zero_of_infinite_nat_roots (Nat.frequently_atTop_iff_infinite.1 ?_)
      exact ((Nat.frequently_atTop_iff_infinite.2 hc).and_eventually
        (eventually_abs_eval_lt hR)).mono fun n hn =>
          eq_zero_of_dvd_of_abs_lt (remainder_dvd h hn.1.2).2 hn.2
  exact ⟨hR0, by rw [h, hR0, add_zero]⟩

/-- `cau5.b.start` of `Ngay_2.tex`: under `(*)` there is a positive integer `n₀` with
`g(n₀) ∣ f(n₀)` and `g(n) ≠ 0` for all `n ≥ n₀`. -/
theorem exists_start {f g : ℤ[X]} (hg : 0 < g.natDegree) (hc : Cond f g) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ g.eval (n₀ : ℤ) ∣ f.eval (n₀ : ℤ) ∧
      ∀ n : ℤ, (n₀ : ℤ) ≤ n → g.eval n ≠ 0 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (eventually_eval_ne_zero (ne_zero_of_natDegree_gt hg))
  obtain ⟨n₀, hn₀, hlt⟩ := hc.exists_gt N
  refine ⟨n₀, hn₀.1, hn₀.2.2, fun n hn => ?_⟩
  lift n to ℕ using (by omega)
  exact hN n (by omega)

/-- `cau5.b.start` of `Ngay_2.tex`: `Q(n₀) = D f(n₀)/g(n₀)` is divisible by `D`. -/
theorem D_dvd_Q_start {f g Q : ℤ[X]} {D : ℕ} (h : C (D : ℤ) * f = g * Q) {n₀ : ℤ}
    (hn : g.eval n₀ ∣ f.eval n₀) (h0 : g.eval n₀ ≠ 0) :
    Q.eval n₀ = D * (f.eval n₀ / g.eval n₀) ∧ (D : ℤ) ∣ Q.eval n₀ := by
  have he := congrArg (eval n₀) h
  rw [eval_mul, eval_C, eval_mul] at he
  have hQ : Q.eval n₀ = D * (f.eval n₀ / g.eval n₀) := by
    apply mul_left_cancel₀ h0
    rw [← he, mul_left_comm, Int.mul_ediv_cancel' hn]
  exact ⟨hQ, hQ ▸ dvd_mul_right _ _⟩

/-- The boxed progression `a_k = n₀ + (k − 1) D` of `cau5.b.progression` of `Ngay_2.tex`. -/
def progression (n₀ D : ℕ) (k : ℕ) : ℤ := n₀ + ((k : ℤ) - 1) * D

/-- `cau5.b.progression` of `Ngay_2.tex`: `a_k ≡ n₀ (mod D)` and
`Q(a_k) ≡ Q(n₀) ≡ 0 (mod D)`. -/
theorem Q_progression_modEq (Q : ℤ[X]) {n₀ D : ℕ} (h : (D : ℤ) ∣ Q.eval (n₀ : ℤ)) (k : ℕ) :
    progression n₀ D k ≡ n₀ [ZMOD D] ∧
      Q.eval (progression n₀ D k) ≡ Q.eval (n₀ : ℤ) [ZMOD D] ∧
      Q.eval (progression n₀ D k) ≡ 0 [ZMOD D] := by
  have h1 : (D : ℤ) ∣ progression n₀ D k - n₀ := ⟨(k : ℤ) - 1, by rw [progression]; ring⟩
  have h2 : Q.eval (progression n₀ D k) ≡ Q.eval (n₀ : ℤ) [ZMOD D] :=
    (Int.modEq_iff_dvd.2 (h1.trans (sub_dvd_eval_sub _ _ Q))).symm
  exact ⟨(Int.modEq_iff_dvd.2 h1).symm, h2, h2.trans (Int.modEq_zero_iff_dvd.2 h)⟩

/-- `cau5.b.quotient` of `Ngay_2.tex`: `f(a)/g(a) = Q(a)/D` when `D f = g Q`, `g(a) ≠ 0`,
`D ≥ 1`. -/
theorem quotient_eq {f g Q : ℤ[X]} {D : ℕ} (hD : 0 < D) (h : C (D : ℤ) * f = g * Q) {a : ℤ}
    (ha : g.eval a ≠ 0) :
    ((f.eval a : ℤ) : ℚ) / ((g.eval a : ℤ) : ℚ) = ((Q.eval a : ℤ) : ℚ) / (D : ℚ) := by
  have he := congrArg (eval a) h
  rw [eval_mul, eval_C, eval_mul] at he
  rw [div_eq_div_iff (by exact_mod_cast ha) (by exact_mod_cast hD.ne')]
  have he' : (D : ℚ) * ((f.eval a : ℤ) : ℚ) = ((g.eval a : ℤ) : ℚ) * ((Q.eval a : ℤ) : ℚ) := by
    exact_mod_cast he
  linarith

/-- `cau5.b.progression` of `Ngay_2.tex`: `a_k ≥ n₀` for `k ≥ 1`. -/
theorem le_progression (n₀ D : ℕ) {k : ℕ} (hk : 1 ≤ k) : (n₀ : ℤ) ≤ progression n₀ D k := by
  have h : (0 : ℤ) ≤ ((k : ℤ) - 1) * D := mul_nonneg (by omega) (by omega)
  rw [progression]
  linarith

/-- `cau5.b.main` of `Ngay_2.tex`, the boxed progression: there are `n₀, D ≥ 1` such that
`a_k = n₀ + (k − 1)D` satisfies `f(a_k) ⋮ g(a_k)` for all `k ≥ 1`. -/
theorem cau5_b_boxed {f g : ℤ[X]} (_hf : 0 < f.natDegree) (hg : 0 < g.natDegree) (hc : Cond f g) :
    ∃ n₀ D : ℕ, 0 < n₀ ∧ 0 < D ∧ ∀ k : ℕ, 1 ≤ k →
      ChiaHet (f.eval (progression n₀ D k)) (g.eval (progression n₀ D k)) := by
  obtain ⟨D, Q, R, hD, h, hR⟩ := division_step f hg
  have hfg := (remainder_eq_zero h hR hc).2
  obtain ⟨n₀, hn₀, hdvd, hne⟩ := exists_start hg hc
  refine ⟨n₀, D, hn₀, hD, fun k hk => ?_⟩
  have ha := hne _ (le_progression n₀ D hk)
  refine ⟨ha, ?_⟩
  obtain ⟨c, hc'⟩ := Int.modEq_zero_iff_dvd.1
    (Q_progression_modEq Q (D_dvd_Q_start hfg hdvd (hne _ le_rfl)).2 k).2.2
  have hq := quotient_eq hD hfg ha
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [hc', Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hD',
    div_eq_iff (by exact_mod_cast ha)] at hq
  exact ⟨c, by rw [mul_comm]; exact_mod_cast hq⟩

/-- **`cau5.b.main` of `Ngay_2.tex`** (Câu 5b): if nonconstant `f, g ∈ ℤ[x]` satisfy `(*)`, there is
an arithmetic progression `(a_k)_{k ≥ 1}` with common difference `d > 0` and `f(a_k) ⋮ g(a_k)` for
every `k ≥ 1`.

Formalization notes. The terms are integers, and moreover positive. The value `a 0` is not used. -/
theorem cau5_b {f g : ℤ[X]} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) (hc : Cond f g) :
    ∃ (a : ℕ → ℤ) (d : ℤ), 0 < d ∧ (∀ k, 1 ≤ k → a (k + 1) = a k + d) ∧
      ∀ k, 1 ≤ k → 0 < a k ∧ ChiaHet (f.eval (a k)) (g.eval (a k)) := by
  obtain ⟨n₀, D, hn₀, hD, h⟩ := cau5_b_boxed hf hg hc
  refine ⟨progression n₀ D, D, by exact_mod_cast hD, fun k _ => ?_, fun k hk => ⟨?_, h k hk⟩⟩
  · simp only [progression]
    push_cast
    ring
  · exact lt_of_lt_of_le (by exact_mod_cast hn₀) (le_progression n₀ D hk)

end VMO2027.Ngay2
