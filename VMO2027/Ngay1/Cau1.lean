import VMO2027.Lib.Displacement

/-!
# Câu 1 of `Ngay_1.tex` — the maximum of `T(σ) = ∑ ∛|x_i − i|`

Conventions: `S_k` is `Equiv.Perm (Fin k)`; the permutation `(x_1; …; x_k)` has
`x_i = entry σ i = σ i + 1` at position `pos i = i + 1`. "The largest value of `T` is `M`" is
`IsGreatest (Set.range T) M`: `M` is attained and is an upper bound.
-/

set_option autoImplicit false

open Finset

namespace VMO2027.Ngay1

/-- The quantity `T(σ) = ∛|x_1 − 1| + ⋯ + ∛|x_k − k|` of `cau1.def` of `Ngay_1.tex`. -/
noncomputable def T {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℝ :=
  ∑ i, cbrt |entry σ i - pos i|

/-- `cau1.def` of `Ngay_1.tex`: `T(σ) = ∑ ∛(d_i)` with `d_i = |x_i − i|`. Unfolding lemma. -/
lemma T_eq_sum_disp {k : ℕ} (σ : Equiv.Perm (Fin k)) : T σ = ∑ i, cbrt (disp σ i) :=
  rfl

/-! ### Part a) -/

/-- Auxiliary for `cau1.a.table` of `Ngay_1.tex`: the six permutations of three symbols, listed by
their values. -/
lemma perm_three_cases : ∀ σ : Equiv.Perm (Fin 3),
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
    (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) ∨
    (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) := by
  decide

/-- `cau1.a.table` of `Ngay_1.tex`: the six values of `T` on `S_3`. For every permutation
`(x_1; x_2; x_3)`: `T(1;2;3) = 0`, `T(2;1;3) = T(1;3;2) = 2`, `T(3;2;1) = 2∛2`,
`T(2;3;1) = T(3;1;2) = 2 + ∛2`; and these six are all of `S_3`.

Formalization notes. A permutation is described by its list of values `σ 0, σ 1, σ 2`, which are
`x_1 − 1, x_2 − 1, x_3 − 1`. -/
theorem T_three_table (σ : Equiv.Perm (Fin 3)) :
    (![σ 0, σ 1, σ 2] = ![0, 1, 2] ∧ T σ = 0) ∨
    (![σ 0, σ 1, σ 2] = ![1, 0, 2] ∧ T σ = 2) ∨
    (![σ 0, σ 1, σ 2] = ![0, 2, 1] ∧ T σ = 2) ∨
    (![σ 0, σ 1, σ 2] = ![2, 1, 0] ∧ T σ = 2 * cbrt 2) ∨
    (![σ 0, σ 1, σ 2] = ![1, 2, 0] ∧ T σ = 2 + cbrt 2) ∨
    (![σ 0, σ 1, σ 2] = ![2, 0, 1] ∧ T σ = 2 + cbrt 2) := by
  have e1 : |(1 : ℝ) - 2| = 1 := by norm_num
  have e2 : |(1 : ℝ) - 3| = 2 := by norm_num
  have e3 : |(2 : ℝ) - 1| = 1 := by norm_num
  have e4 : |(2 : ℝ) - 3| = 1 := by norm_num
  have e5 : |(3 : ℝ) - 1| = 2 := by norm_num
  have e6 : |(3 : ℝ) - 2| = 1 := by norm_num
  have p0 : pos (0 : Fin 3) = 1 := by norm_num [pos]
  have p1 : pos (1 : Fin 3) = 2 := by norm_num [pos]
  have p2 : pos (2 : Fin 3) = 3 := by norm_num [pos]
  have hT : T σ = cbrt |pos (σ 0) - 1| + cbrt |pos (σ 1) - 2| + cbrt |pos (σ 2) - 3| := by
    simp only [T, Fin.sum_univ_three, entry, p0, p1, p2]
  rcases perm_three_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2, p0, p1, p2] at hT <;>
    simp only [e1, e2, e3, e4, e5, e6, sub_self, abs_zero, cbrt_zero, cbrt_one] at hT
  · exact Or.inl ⟨by rw [h0, h1, h2], by rw [hT]; ring⟩
  · exact Or.inr (Or.inl ⟨by rw [h0, h1, h2], by rw [hT]; ring⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [h0, h1, h2], by rw [hT]; ring⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h0, h1, h2], by rw [hT]; ring⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h0, h1, h2], by rw [hT]; ring⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [h0, h1, h2], by rw [hT]; ring⟩))))

/-- `cau1.a.table` of `Ngay_1.tex`, the count: `S_3` has exactly `3! = 6` elements. -/
theorem card_S_three : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

/-- `cau1.a.compare` of `Ngay_1.tex`: `∛2 < 2` and hence `2∛2 < 2 + ∛2`. -/
theorem two_mul_cbrt_two_lt : cbrt 2 < 2 ∧ 2 * cbrt 2 < 2 + cbrt 2 := by
  have h : cbrt 2 < 2 := by
    calc cbrt 2 < cbrt (2 ^ 3) := cbrt_lt_cbrt (by norm_num) (by norm_num)
      _ = 2 := cbrt_of_pow_three (by norm_num)
  exact ⟨h, by linarith⟩

/-- **`cau1.a.main` of `Ngay_1.tex`** (Câu 1a): `max_{σ ∈ S_3} T(σ) = 2 + ∛2`. -/
theorem cau1_a : IsGreatest (Set.range (T : Equiv.Perm (Fin 3) → ℝ)) (2 + cbrt 2) := by
  constructor
  · refine ⟨finRotate 3, ?_⟩
    rcases T_three_table (finRotate 3) with h | h | h | h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact h.2
    · exact h.2
  · rintro _ ⟨σ, rfl⟩
    have h0 : 0 ≤ cbrt 2 := cbrt_nonneg (by norm_num)
    have h1 := two_mul_cbrt_two_lt.2
    rcases T_three_table σ with h | h | h | h | h | h <;> rw [h.2] <;> linarith

/-! ### Part b) -/

/-- The half-swap `σ = (28; 29; …; 54; 1; 2; …; 27)` of `cau1.b.attain` of `Ngay_1.tex`: the
rotation of `Fin 54` by `27`. Its entries are computed in `halfSwap54_entry`. -/
def halfSwap54 : Equiv.Perm (Fin 54) := Equiv.addRight 27

/-- `cau1.b.attain` of `Ngay_1.tex`: `x_i = i + 27` for `i ≤ 27` and `x_i = i − 27` for `i ≥ 28`,
i.e. the half-swap is `(28; …; 54; 1; …; 27)`. -/
theorem halfSwap54_entry (i : Fin 54) :
    entry halfSwap54 i = if pos i ≤ 27 then pos i + 27 else pos i - 27 := by
  have hv : ((halfSwap54 i : Fin 54) : ℕ) = ((i : ℕ) + 27) % 54 := rfl
  have hi := i.isLt
  unfold entry pos
  by_cases h : (i : ℕ) ≤ 26
  · have h' : ((i : ℕ) : ℝ) ≤ 26 := by exact_mod_cast h
    have hw : ((halfSwap54 i : Fin 54) : ℕ) = (i : ℕ) + 27 := by omega
    rw [if_pos (by linarith), hw]
    push_cast
    ring
  · have h' : (27 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast (by omega : 27 ≤ (i : ℕ))
    have hw : ((halfSwap54 i : Fin 54) : ℕ) + 27 = (i : ℕ) := by omega
    have hw' : (((halfSwap54 i : Fin 54) : ℕ) : ℝ) + 27 = ((i : ℕ) : ℝ) := by exact_mod_cast hw
    rw [if_neg (by linarith)]
    linarith

/-- `cau1.b.attain` of `Ngay_1.tex`: the half-swap moves every number by exactly `27` places. -/
theorem disp_halfSwap54 (i : Fin 54) : disp halfSwap54 i = 27 := by
  unfold disp
  rw [halfSwap54_entry]
  split_ifs
  · rw [add_sub_cancel_left]
    norm_num
  · rw [sub_sub_cancel_left]
    norm_num

/-- `cau1.b.attain` of `Ngay_1.tex`: `T = 54 ∛27 = 162` for the half-swap. -/
theorem T_halfSwap54 : T halfSwap54 = 54 * cbrt 27 ∧ T halfSwap54 = 162 := by
  have h : T halfSwap54 = 54 * cbrt 27 := by
    rw [T_eq_sum_disp, sum_congr rfl fun i _ => by rw [disp_halfSwap54 i], sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨h, ?_⟩
  rw [h, cbrt_twentySeven]
  norm_num

/-- `cau1.b.triangle` of `Ngay_1.tex`: `d_i ≤ |x_i − 27| + |i − 27|`. -/
theorem disp_le (σ : Equiv.Perm (Fin 54)) (i : Fin 54) :
    disp σ i ≤ |entry σ i - 27| + |pos i - 27| :=
  disp_le_center σ 27 i

/-- `cau1.b.sum` of `Ngay_1.tex`: `∑_{i=1}^{54} |i − 27| = 26·27/2 + 27·28/2`. -/
theorem sum_abs_sub_27 :
    ∑ i : Fin 54, |pos i - 27| = (26 * 27 / 2 + 27 * 28 / 2 : ℝ) := by
  have h : ∑ i : Fin 54, |pos i - ((27 : ℕ) : ℝ)| = ((27 : ℕ) : ℝ) ^ 2 := sum_abs_pos_sub_half 27
  rw [Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- `cau1.b.sum` of `Ngay_1.tex`: `∑ d_i ≤ 2 ∑ |i − 27| = 1458`. -/
theorem sum_disp_le (σ : Equiv.Perm (Fin 54)) :
    ∑ i, disp σ i ≤ 2 * ∑ i : Fin 54, |pos i - 27| ∧
      2 * ∑ i : Fin 54, |pos i - 27| = 1458 := by
  refine ⟨sum_disp_le_center σ 27, ?_⟩
  rw [sum_abs_sub_27]
  norm_num

/-- `cau1.b.cubic` of `Ngay_1.tex`: `u³ − 27u + 54 = (u − 3)²(u + 6)`. -/
theorem cubic_identity (u : ℝ) : u ^ 3 - 27 * u + 54 = (u - 3) ^ 2 * (u + 6) := by
  ring

/-- `cau1.b.cubic` of `Ngay_1.tex`: `u³ − 27u + 54 ≥ 0` for `u ≥ 0`. -/
theorem cubic_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ u ^ 3 - 27 * u + 54 := by
  rw [cubic_identity]
  positivity

/-- Auxiliary for `cau1.b.bound` of `Ngay_1.tex`: the termwise bound `27 ∛(d_i) ≤ d_i + 54`,
from `cubic_nonneg` at `u = ∛(d_i)`. -/
lemma cbrt_disp_le (σ : Equiv.Perm (Fin 54)) (i : Fin 54) :
    27 * cbrt (disp σ i) ≤ disp σ i + 54 := by
  have h := cubic_nonneg (cbrt_nonneg (disp_nonneg σ i))
  rw [cbrt_pow_three (disp_nonneg σ i)] at h
  linarith

/-- `cau1.b.bound` of `Ngay_1.tex`: `27 T(σ) ≤ ∑ (d_i + 54) ≤ 1458 + 54² = 27·162`. -/
theorem T_bound (σ : Equiv.Perm (Fin 54)) :
    27 * T σ ≤ ∑ i, (disp σ i + 54) ∧
      ∑ i, (disp σ i + 54) ≤ 1458 + 54 ^ 2 ∧
      (1458 + 54 ^ 2 : ℝ) = 27 * 162 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [T_eq_sum_disp, mul_sum]
    exact sum_le_sum fun i _ => cbrt_disp_le σ i
  · have h := (sum_disp_le σ).1.trans_eq (sum_disp_le σ).2
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith

/-- `cau1.b.equality` of `Ngay_1.tex`: if `T(σ) = 162` then `d_i = 27` for every `i`. -/
theorem disp_eq_of_T_eq {σ : Equiv.Perm (Fin 54)} (h : T σ = 162) (i : Fin 54) :
    disp σ i = 27 := by
  obtain ⟨h1, h2, h3⟩ := T_bound σ
  have hsum : ∑ i, (disp σ i + 54 - 27 * cbrt (disp σ i)) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, ← T_eq_sum_disp]
    rw [h] at h1 ⊢
    linarith
  have hi := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (cbrt_disp_le σ i)).1 hsum i
    (mem_univ i)
  have := (cbrt_tangent_eq_iff (a := 3) (by norm_num) (disp_nonneg σ i)).1 (by linarith)
  rw [this]
  norm_num

/-- `cau1.b.equality` of `Ngay_1.tex`: `T(σ) = 162` exactly when `x_i = i + 27` for `i ≤ 27` and
`x_i = i − 27` for `i ≥ 28`, i.e. exactly for the half-swap. -/
theorem T_eq_162_iff (σ : Equiv.Perm (Fin 54)) : T σ = 162 ↔ σ = halfSwap54 := by
  constructor
  · intro h
    refine Equiv.ext fun i => pos_injective ?_
    change entry σ i = entry halfSwap54 i
    have hd := disp_eq_of_T_eq h i
    have hx : 1 ≤ entry σ i ∧ entry σ i ≤ ((54 : ℕ) : ℝ) := pos_mem (σ i)
    rw [Nat.cast_ofNat] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [halfSwap54_entry]
    unfold disp at hd
    rcases (abs_eq (by norm_num)).1 hd with hd | hd <;> split_ifs <;> linarith
  · rintro rfl
    exact T_halfSwap54.2

/-- **`cau1.b.main` of `Ngay_1.tex`** (Câu 1b): `max_{σ ∈ S_54} T(σ) = 162`, attained at
`σ = (28; 29; …; 54; 1; 2; …; 27)`. -/
theorem cau1_b :
    IsGreatest (Set.range (T : Equiv.Perm (Fin 54) → ℝ)) 162 ∧ T halfSwap54 = 162 := by
  refine ⟨⟨⟨halfSwap54, T_halfSwap54.2⟩, ?_⟩, T_halfSwap54.2⟩
  rintro _ ⟨σ, rfl⟩
  obtain ⟨h1, h2, h3⟩ := T_bound σ
  linarith

end VMO2027.Ngay1
