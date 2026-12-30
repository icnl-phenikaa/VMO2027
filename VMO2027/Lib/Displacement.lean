import VMO2027.Lib.Cbrt

/-!
# Displacement of a permutation of `1, …, k`

A permutation `x_1, …, x_k` of the first `k` positive integers is modelled by
`σ : Equiv.Perm (Fin k)`: position `i ∈ {1, …, k}` is `pos i = i + 1` and the entry is
`x_i = entry σ i = σ i + 1`. The displacement is `d_i = |x_i − i|`.
General form of the argument for `cau1.b` of `Ngay_1.tex`. Reusable library file.
-/

set_option autoImplicit false

open Finset

namespace VMO2027

/-- The position `i ∈ {1, …, k}` attached to an index of `Fin k`, as a real number. -/
def pos {k : ℕ} (i : Fin k) : ℝ := (i : ℕ) + 1

/-- The entry `x_i ∈ {1, …, k}` of the permutation `(x_1; …; x_k)`, as a real number. -/
def entry {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) : ℝ := pos (σ i)

/-- The displacement `d_i = |x_i − i|`. -/
def disp {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) : ℝ := |entry σ i - pos i|

/-- Library lemma: `d_i ≥ 0`; used by `cau1.b.bound` of `Ngay_1.tex`. -/
lemma disp_nonneg {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) : 0 ≤ disp σ i :=
  abs_nonneg _

/-- Library lemma: positions lie in `[1, k]`; used by `cau1.b.equality` of `Ngay_1.tex`. -/
lemma pos_mem {k : ℕ} (i : Fin k) : 1 ≤ pos i ∧ pos i ≤ k := by
  unfold pos
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  · exact_mod_cast i.isLt

/-- Library lemma: the map `i ↦ pos i` is injective; used by `cau1.b.equality` of `Ngay_1.tex`. -/
lemma pos_injective {k : ℕ} : Function.Injective (pos : Fin k → ℝ) := by
  intro i j h
  unfold pos at h
  have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective h')

/-- Library lemma: a permutation only reorders the sum, `∑ |x_i − c| = ∑ |i − c|`; used by
`cau1.b.sum` of `Ngay_1.tex`. -/
lemma sum_abs_entry_sub {k : ℕ} (σ : Equiv.Perm (Fin k)) (c : ℝ) :
    ∑ i, |entry σ i - c| = ∑ i : Fin k, |pos i - c| :=
  Equiv.sum_comp σ (fun i => |pos i - c|)

/-- Library lemma: triangle inequality `d_i ≤ |x_i − c| + |i − c|`; general form of
`cau1.b.triangle` of `Ngay_1.tex`. -/
lemma disp_le_center {k : ℕ} (σ : Equiv.Perm (Fin k)) (c : ℝ) (i : Fin k) :
    disp σ i ≤ |entry σ i - c| + |pos i - c| := by
  have h := abs_sub_le (entry σ i) c (pos i)
  rw [abs_sub_comm c] at h
  exact h

/-- Library lemma: `∑ d_i ≤ 2 ∑ |i − c|`; general form of `cau1.b.sum` of `Ngay_1.tex`. -/
lemma sum_disp_le_center {k : ℕ} (σ : Equiv.Perm (Fin k)) (c : ℝ) :
    ∑ i, disp σ i ≤ 2 * ∑ i : Fin k, |pos i - c| := by
  calc ∑ i, disp σ i ≤ ∑ i, (|entry σ i - c| + |pos i - c|) :=
        sum_le_sum fun i _ => disp_le_center σ c i
    _ = 2 * ∑ i : Fin k, |pos i - c| := by
        rw [sum_add_distrib, sum_abs_entry_sub]
        ring

/-- Library lemma: `∑_{i=1}^{2m} |i − m| = m²`; general form of `cau1.b.sum` of `Ngay_1.tex`. -/
lemma sum_abs_pos_sub_half (m : ℕ) : ∑ i : Fin (2 * m), |pos i - m| = (m : ℝ) ^ 2 := by
  have key : ∀ m : ℕ, ∑ n ∈ range (2 * m), |((n : ℝ) + 1) - m| = (m : ℝ) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hshift : ∀ n : ℕ, |((n : ℝ) + 1) - ((m + 1 : ℕ) : ℝ)| = |(n : ℝ) - m| := by
        intro n
        congr 1
        push_cast
        ring
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1 : |((2 * m : ℕ) : ℝ) + 1 - m| = m + 1 := by
        rw [abs_of_nonneg] <;> push_cast <;> linarith
      have h2 : |((0 : ℕ) : ℝ) - m| = m := by
        rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hm]
      rw [sum_congr rfl fun n _ => hshift n, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        sum_range_succ', h2]
      simp only [Nat.cast_add, Nat.cast_one] at ih ⊢
      rw [sum_range_succ, ih, h1]
      ring
  rw [← key m]
  exact Fin.sum_univ_eq_sum_range (fun n => |((n : ℝ) + 1) - m|) (2 * m)

end VMO2027
