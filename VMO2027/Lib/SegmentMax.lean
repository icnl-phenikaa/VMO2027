import Mathlib

/-!
# Polynomials with prescribed maxima on disjoint segments

General form of `cau3.b` of `Ngay_1.tex`, for `n` segments sorted from left to right, indexed by
`Fin n` (the tex index `i ∈ {1, …, n}` is `(i : ℕ) + 1`). The tex exponent `n − i` is therefore
`n - 1 - i` here: the number of segments to the right of the `i`-th one. Reusable library file.
-/

set_option autoImplicit false

open Finset Polynomial

namespace VMO2027

/-- "The maximum of `P` on the segment `[a; b]` is `M`": `M` is attained on `[a; b]` and is an
upper bound there. -/
def IsMaxOnSegment (P : ℝ[X]) (a b M : ℝ) : Prop :=
  IsGreatest ((fun x => P.eval x) '' Set.Icc a b) M

/-- Library lemma: `IsMaxOnSegment` agrees with the supremum notation `max_{[a;b]} P = M`; used to
certify the reading of `cau3.def` of `Ngay_1.tex`. -/
lemma IsMaxOnSegment.sSup_eq {P : ℝ[X]} {a b M : ℝ} (h : IsMaxOnSegment P a b M) :
    sSup ((fun x => P.eval x) '' Set.Icc a b) = M :=
  IsGreatest.csSup_eq h

/-- The segments `[a_i; b_i]` are nonempty and listed from left to right: `b_i < a_j` for `i < j`
(`cau3.b.order` of `Ngay_1.tex`). -/
structure SortedSegments {n : ℕ} (a b : Fin n → ℝ) : Prop where
  /-- each segment is nonempty -/
  le : ∀ i, a i ≤ b i
  /-- segments are strictly ordered from left to right -/
  lt : ∀ i j, i < j → b i < a j

/-- `cau3.b.order` of `Ngay_1.tex`: pairwise disjoint segments can be relabelled from left to
right. -/
lemma exists_sorting {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise fun i j => Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) :
    ∃ e : Equiv.Perm (Fin n), SortedSegments (a ∘ e) (b ∘ e) := by
  refine ⟨Tuple.sort a, fun i => hab _, fun i j hij => ?_⟩
  by_contra hcon
  have hle : a (Tuple.sort a i) ≤ a (Tuple.sort a j) := Tuple.monotone_sort a hij.le
  have hdis := hd ((Tuple.sort a).injective.ne hij.ne)
  exact Set.disjoint_left.1 hdis ⟨hle, not_lt.1 hcon⟩ ⟨le_rfl, hab _⟩

/-- The node `c_i` of `cau3.b.nodes` of `Ngay_1.tex`: `b_i` if the number `n − 1 − i` of segments
to the right is even, `a_i` if it is odd. -/
noncomputable def node {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) : ℝ :=
  if Even (n - 1 - (i : ℕ)) then b i else a i

/-- The polynomial `W(x) = ∏ (x − c_j)` of `cau3.b.nodes` of `Ngay_1.tex`. -/
noncomputable def nodeProd {n : ℕ} (a b : Fin n → ℝ) : ℝ[X] :=
  ∏ j, (X - C (node a b j))

/-- The polynomial `W_i(x) = ∏_{j ≠ i} (x − c_j)` of `cau3.b.nodes` of `Ngay_1.tex`. -/
noncomputable def nodeProdErase {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  ∏ j ∈ univ.erase i, (X - C (node a b j))

/-- Library lemma: `W = (x − c_i) W_i`, used in `cau3.b.sign` of `Ngay_1.tex`. -/
lemma nodeProd_eq_mul {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    nodeProd a b = (X - C (node a b i)) * nodeProdErase a b i :=
  (Finset.mul_prod_erase univ (fun j => X - C (node a b j)) (mem_univ i)).symm

/-- Library lemma: `c_i ∈ [a_i; b_i]`, used in `cau3.b.sign` of `Ngay_1.tex`. -/
lemma node_mem {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (i : Fin n) :
    node a b i ∈ Set.Icc (a i) (b i) := by
  unfold node
  split_ifs
  · exact ⟨h.le i, le_rfl⟩
  · exact ⟨le_rfl, h.le i⟩

/-- `cau3.b.interp` of `Ngay_1.tex`: the nodes `c_i` are pairwise distinct (increasing). -/
lemma node_strictMono {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) :
    StrictMono (node a b) := fun i j hij =>
  ((node_mem h i).2.trans_lt (h.lt i j hij)).trans_le (node_mem h j).1

/-- Auxiliary lemma for `cau3.b.sign` of `Ngay_1.tex`: for `x ∈ [a_i; b_i]` and `j < i`, the
factor `x − c_j` is positive. -/
lemma sub_node_pos_of_lt {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) {i j : Fin n}
    (hji : j < i) {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) : 0 < x - node a b j := by
  linarith [(node_mem h j).2, h.lt j i hji, hx.1]

/-- Auxiliary lemma for `cau3.b.sign` of `Ngay_1.tex`: for `x ∈ [a_i; b_i]` and `j > i`, the
factor `x − c_j` is negative. -/
lemma sub_node_neg_of_gt {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) {i j : Fin n}
    (hij : i < j) {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) : x - node a b j < 0 := by
  linarith [(node_mem h j).1, h.lt i j hij, hx.2]

/-- `cau3.b.sign` of `Ngay_1.tex`: exactly `n − i` factors of `W_i(x)` are negative and the others
are positive, for `x ∈ [a_i; b_i]`. -/
lemma card_neg_factors {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (i : Fin n)
    {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) :
    #{j ∈ univ.erase i | x - node a b j < 0} = n - 1 - (i : ℕ) ∧
      ∀ j ∈ univ.erase i, ¬ x - node a b j < 0 → 0 < x - node a b j := by
  constructor
  · rw [← Fin.card_Ioi i]
    congr 1
    ext j
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Ioi]
    constructor
    · rintro ⟨hne, hneg⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd (sub_node_pos_of_lt h hlt hx) hneg.not_gt
      · exact hgt
    · exact fun hij => ⟨hij.ne', sub_node_neg_of_gt h hij hx⟩
  · intro j hj hneg
    rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with hlt | hgt
    · exact sub_node_pos_of_lt h hlt hx
    · exact absurd (sub_node_neg_of_gt h hgt hx) hneg

/-- `cau3.b.sign` of `Ngay_1.tex`: on `[a_i; b_i]` the sign of `W_i` is `(−1)^{n−i}`, because
exactly the `n − i` factors with `j > i` are negative. -/
lemma nodeProdErase_sign {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (i : Fin n)
    {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) :
    0 < (-1 : ℝ) ^ (n - 1 - (i : ℕ)) * (nodeProdErase a b i).eval x := by
  obtain ⟨hcard, hpos⟩ := card_neg_factors h i hx
  have h1 : (-1 : ℝ) ^ (n - 1 - (i : ℕ)) =
      ∏ j ∈ univ.erase i, if x - node a b j < 0 then (-1 : ℝ) else 1 := by
    rw [Finset.prod_ite, prod_const, prod_const_one, mul_one, hcard]
  rw [h1, nodeProdErase, eval_prod, ← prod_mul_distrib]
  refine prod_pos fun j hj => ?_
  simp only [eval_sub, eval_X, eval_C]
  split_ifs with hneg
  · linarith
  · linarith [hpos j hj hneg]

/-- `cau3.b.sign` of `Ngay_1.tex`: if `n − i` is even then `W_i > 0` on `[a_i; b_i]`. -/
lemma nodeProdErase_pos {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (i : Fin n)
    (hi : Even (n - 1 - (i : ℕ))) {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) :
    0 < (nodeProdErase a b i).eval x := by
  have := nodeProdErase_sign h i hx
  rwa [hi.neg_one_pow, one_mul] at this

/-- `cau3.b.sign` of `Ngay_1.tex`: if `n − i` is odd then `W_i < 0` on `[a_i; b_i]`. -/
lemma nodeProdErase_neg {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (i : Fin n)
    (hi : ¬ Even (n - 1 - (i : ℕ))) {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) :
    (nodeProdErase a b i).eval x < 0 := by
  have := nodeProdErase_sign h i hx
  rw [(Nat.not_even_iff_odd.1 hi).neg_one_pow] at this
  linarith

/-- Auxiliary lemma for `cau3.b.K` of `Ngay_1.tex`: `W_i` does not vanish on `[a_i; b_i]`. -/
lemma nodeProdErase_ne_zero {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (i : Fin n)
    {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) : (nodeProdErase a b i).eval x ≠ 0 :=
  right_ne_zero_of_mul (nodeProdErase_sign h i hx).ne'

/-- `cau3.b.sign` of `Ngay_1.tex`: if `n − i` is even then `x − c_i ≤ 0` on `[a_i; b_i]`. -/
lemma sub_node_nonpos {n : ℕ} {a b : Fin n → ℝ} (i : Fin n)
    (hi : Even (n - 1 - (i : ℕ))) {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) :
    x - node a b i ≤ 0 := by
  rw [node, if_pos hi]
  exact sub_nonpos.2 hx.2

/-- `cau3.b.sign` of `Ngay_1.tex`: if `n − i` is odd then `x − c_i ≥ 0` on `[a_i; b_i]`. -/
lemma sub_node_nonneg {n : ℕ} {a b : Fin n → ℝ} (i : Fin n)
    (hi : ¬ Even (n - 1 - (i : ℕ))) {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) :
    0 ≤ x - node a b i := by
  rw [node, if_neg hi]
  exact sub_nonneg.2 hx.1

/-- Auxiliary lemma for `cau3.b.sign` of `Ngay_1.tex`: `W(x) = (x − c_i) W_i(x)`. -/
lemma nodeProd_eval {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    (nodeProd a b).eval x = (x - node a b i) * (nodeProdErase a b i).eval x := by
  rw [nodeProd_eq_mul a b i, eval_mul, eval_sub, eval_X, eval_C]

/-- `cau3.b.sign` of `Ngay_1.tex`: `W(x) ≤ 0` on every segment. -/
lemma nodeProd_nonpos {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (i : Fin n)
    {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) : (nodeProd a b).eval x ≤ 0 := by
  rw [nodeProd_eval a b i]
  by_cases hi : Even (n - 1 - (i : ℕ))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_node_nonpos i hi hx) (nodeProdErase_pos h i hi hx).le
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_node_nonneg i hi hx) (nodeProdErase_neg h i hi hx).le

/-- `cau3.b.sign` of `Ngay_1.tex`: on `[a_i; b_i]`, `W(x) = 0` only at `x = c_i`. -/
lemma nodeProd_eq_zero_iff {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (i : Fin n)
    {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) :
    (nodeProd a b).eval x = 0 ↔ x = node a b i := by
  rw [nodeProd_eval a b i, mul_eq_zero, or_iff_left (nodeProdErase_ne_zero h i hx), sub_eq_zero]

/-- The interpolation polynomial `H(x) = ∑ M_i ∏_{j≠i} (x − c_j)/(c_i − c_j)` of `cau3.b.interp`
of `Ngay_1.tex`. -/
noncomputable def interp {n : ℕ} (a b M : Fin n → ℝ) : ℝ[X] :=
  ∑ i, C (M i) * ∏ j ∈ univ.erase i, (C (node a b i - node a b j)⁻¹ * (X - C (node a b j)))

/-- `cau3.b.interp` of `Ngay_1.tex`: `H(c_i) = M_i`. -/
lemma interp_eval_node {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (M : Fin n → ℝ)
    (i : Fin n) : (interp a b M).eval (node a b i) = M i := by
  simp only [interp, eval_finset_sum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · rw [Finset.prod_eq_one, mul_one]
    intro j hj
    exact inv_mul_cancel₀
      (sub_ne_zero.2 ((node_strictMono h).injective.ne (ne_of_mem_erase hj).symm))
  · intro k _ hki
    rw [Finset.prod_eq_zero (mem_erase.2 ⟨hki.symm, mem_univ i⟩), mul_zero]
    rw [sub_self, mul_zero]
  · exact fun hi => absurd (mem_univ i) hi

/-- `cau3.b.interp` of `Ngay_1.tex`: `H(x) − M_i = (x − c_i) H_i(x)` for a polynomial `H_i`. -/
lemma interp_sub_eq {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (M : Fin n → ℝ)
    (i : Fin n) : ∃ Hi : ℝ[X], interp a b M - C (M i) = (X - C (node a b i)) * Hi := by
  refine dvd_iff_isRoot.2 ?_
  rw [IsRoot.def, eval_sub, eval_C, interp_eval_node h, sub_self]

/-- `cau3.b.degree` of `Ngay_1.tex`: `H` only contains powers of degree below `n`. -/
lemma interp_degree_lt {n : ℕ} (a b M : Fin n → ℝ) : (interp a b M).degree < n := by
  rw [← mem_degreeLT, interp]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mem_degreeLT]
  refine degree_le_natDegree.trans_lt ?_
  have hn : 0 < n := i.pos
  have h1 : (C (M i) * ∏ j ∈ univ.erase i,
      (C (node a b i - node a b j)⁻¹ * (X - C (node a b j)))).natDegree ≤ n - 1 := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans ?_
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
    · simp
  exact_mod_cast (by omega : _ < n)

/-- `cau3.b.K` of `Ngay_1.tex`: for any polynomials `H_i` (in particular those of
`interp_sub_eq`), there is a finite `K ≥ 0` with `|H_i(x)/W_i(x)| ≤ K` on every segment
`[a_i; b_i]`.

Formalization notes. The tex takes `K` to be the maximum of these ratios; that form is
`exists_ratio_max`. This bound also holds for `n = 0`. -/
lemma exists_ratio_bound {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b)
    (Hi : Fin n → ℝ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ∀ x ∈ Set.Icc (a i) (b i),
      |(Hi i).eval x / (nodeProdErase a b i).eval x| ≤ K := by
  have hb : ∀ i, ∃ B : ℝ, ∀ x ∈ Set.Icc (a i) (b i),
      ‖(Hi i).eval x / (nodeProdErase a b i).eval x‖ ≤ B := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn
      ((Hi i).continuous.continuousOn.div (nodeProdErase a b i).continuous.continuousOn
        fun x hx => nodeProdErase_ne_zero h i hx)
  choose B hB using hb
  refine ⟨∑ i, max (B i) 0, sum_nonneg fun i _ => le_max_right _ _, fun i x hx => ?_⟩
  exact ((hB i x hx).trans (le_max_left _ _)).trans
    (single_le_sum (f := fun i => max (B i) 0) (fun i _ => le_max_right _ _) (mem_univ i))

/-- `cau3.b.K` of `Ngay_1.tex`: the quotient `H_i/W_i` is continuous on the whole segment
`[a_i; b_i]`, including at `c_i`, because `W_i` has no zero there. -/
lemma ratio_continuousOn {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (i : Fin n)
    (Hi : ℝ[X]) :
    ContinuousOn (fun x => Hi.eval x / (nodeProdErase a b i).eval x) (Set.Icc (a i) (b i)) :=
  Hi.continuous.continuousOn.div (nodeProdErase a b i).continuous.continuousOn
    fun _ hx => nodeProdErase_ne_zero h i hx

/-- The set of all values `|H_i(x)/W_i(x)|`, `1 ≤ i ≤ n`, `x ∈ [a_i; b_i]`, whose maximum is the
constant `K` of `cau3.b.K` of `Ngay_1.tex`. -/
def ratioSet {n : ℕ} (a b : Fin n → ℝ) (Hi : Fin n → ℝ[X]) : Set ℝ :=
  {r | ∃ i, ∃ x ∈ Set.Icc (a i) (b i), r = |(Hi i).eval x / (nodeProdErase a b i).eval x|}

/-- `cau3.b.K` of `Ngay_1.tex`, literally:
`K = max_{1≤i≤n} max_{x∈[a_i;b_i]} |H_i(x)/W_i(x)|` exists (it is attained, hence finite). -/
lemma exists_ratio_max {n : ℕ} (hn : 0 < n) {a b : Fin n → ℝ} (h : SortedSegments a b)
    (Hi : Fin n → ℝ[X]) : ∃ K : ℝ, IsGreatest (ratioSet a b Hi) K := by
  have hset : ratioSet a b Hi = ⋃ i, (fun x => |(Hi i).eval x / (nodeProdErase a b i).eval x|) ''
      Set.Icc (a i) (b i) := by
    ext r
    simp only [ratioSet, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image, eq_comm]
  have hc : IsCompact (ratioSet a b Hi) := by
    rw [hset]
    exact isCompact_iUnion fun i =>
      isCompact_Icc.image_of_continuousOn (ratio_continuousOn h i (Hi i)).abs
  have hne : (ratioSet a b Hi).Nonempty :=
    ⟨_, ⟨0, hn⟩, a ⟨0, hn⟩, ⟨le_rfl, h.le _⟩, rfl⟩
  exact hc.exists_isGreatest hne

/-- The polynomial `P_λ = H + λ W` of `cau3.b.perturb` of `Ngay_1.tex`. -/
noncomputable def perturb {n : ℕ} (a b M : Fin n → ℝ) (lam : ℝ) : ℝ[X] :=
  interp a b M + C lam * nodeProd a b

/-- `cau3.b.perturb` of `Ngay_1.tex`: the factor `λ + H_i(x)/W_i(x)` is at least `λ − K > 0` when
`|H_i(x)/W_i(x)| ≤ K < λ`. -/
lemma factor_ge {r K lam : ℝ} (hr : |r| ≤ K) (hlam : K < lam) :
    0 < lam - K ∧ lam - K ≤ lam + r :=
  ⟨sub_pos.2 hlam, by linarith [(abs_le.1 hr).1]⟩

/-- `cau3.b.perturb` of `Ngay_1.tex`, the equality case: `P_λ(c_i) = M_i`. -/
lemma perturb_eval_node {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (M : Fin n → ℝ)
    (lam : ℝ) (i : Fin n) : (perturb a b M lam).eval (node a b i) = M i := by
  rw [perturb, eval_add, eval_mul, interp_eval_node h,
    (nodeProd_eq_zero_iff h i (node_mem h i)).2 rfl, mul_zero, add_zero]

/-- `cau3.b.perturb` of `Ngay_1.tex`: `P_λ(x) − M_i = W(x) (λ + H_i(x)/W_i(x))` on `[a_i; b_i]`. -/
lemma perturb_sub_eq {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (M : Fin n → ℝ)
    (lam : ℝ) (i : Fin n) {Hi : ℝ[X]}
    (hHi : interp a b M - C (M i) = (X - C (node a b i)) * Hi)
    {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) :
    (perturb a b M lam).eval x - M i =
      (nodeProd a b).eval x * (lam + Hi.eval x / (nodeProdErase a b i).eval x) := by
  have hW := nodeProdErase_ne_zero h i hx
  have h1 := congrArg (eval x) hHi
  simp only [eval_sub, eval_mul, eval_X, eval_C] at h1
  rw [perturb, eval_add, eval_mul, eval_C, nodeProd_eval a b i]
  field_simp
  linear_combination h1

/-- `cau3.b.perturb` of `Ngay_1.tex`: if `K` bounds every `|H_i(x)/W_i(x)|` on the segments and
`λ > K`, then the maximum of `P_λ = H + λW` on `[a_i; b_i]` is `M_i`. -/
lemma perturb_isMax_of_bound {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (M : Fin n → ℝ)
    {Hi : Fin n → ℝ[X]} (hHi : ∀ i, interp a b M - C (M i) = (X - C (node a b i)) * Hi i)
    {K : ℝ} (hK : K ∈ upperBounds (ratioSet a b Hi)) {lam : ℝ} (hlam : K < lam) (i : Fin n) :
    IsMaxOnSegment (perturb a b M lam) (a i) (b i) (M i) := by
  refine ⟨⟨node a b i, node_mem h i, perturb_eval_node h M lam i⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := perturb_sub_eq h M lam i (hHi i) hx
  have h2 := factor_ge (hK ⟨i, x, hx, rfl⟩) hlam
  have h3 := mul_nonpos_of_nonpos_of_nonneg (nodeProd_nonpos h i hx) (h2.1.le.trans h2.2)
  rw [← h1] at h3
  exact sub_nonpos.1 h3

/-- `cau3.b.perturb` of `Ngay_1.tex`: there is `K ≥ 0` such that for every `λ > K` the maximum of
`P_λ = H + λW` on each segment `[a_i; b_i]` is `M_i`. -/
lemma perturb_isMax {n : ℕ} {a b : Fin n → ℝ} (h : SortedSegments a b) (M : Fin n → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ lam, K < lam →
      ∀ i, IsMaxOnSegment (perturb a b M lam) (a i) (b i) (M i) := by
  choose Hi hHi using interp_sub_eq h M
  obtain ⟨K, hK0, hK⟩ := exists_ratio_bound h Hi
  refine ⟨K, hK0, fun lam hlam i => perturb_isMax_of_bound h M hHi ?_ hlam i⟩
  rintro _ ⟨j, x, hx, rfl⟩
  exact hK j x hx

/-- Auxiliary lemma for `cau3.b.degree` of `Ngay_1.tex`: `W` has degree `n`. -/
lemma nodeProd_natDegree {n : ℕ} (a b : Fin n → ℝ) : (nodeProd a b).natDegree = n := by
  rw [nodeProd, natDegree_finset_prod_X_sub_C_eq_card, card_univ, Fintype.card_fin]

/-- Auxiliary lemma for `cau3.b.degree` of `Ngay_1.tex`: the leading coefficient of `W`, that of
`x^n`, is `1`. -/
lemma nodeProd_coeff {n : ℕ} (a b : Fin n → ℝ) : (nodeProd a b).coeff n = 1 := by
  have h : (nodeProd a b).Monic := monic_prod_X_sub_C _ _
  have h1 := h.coeff_natDegree
  rwa [nodeProd_natDegree] at h1

/-- `cau3.b.degree` of `Ngay_1.tex`: the coefficient of `x^n` in `P_λ` is `λ`. -/
lemma perturb_coeff {n : ℕ} (a b M : Fin n → ℝ) (lam : ℝ) :
    (perturb a b M lam).coeff n = lam := by
  rw [perturb, coeff_add, coeff_C_mul, nodeProd_coeff,
    coeff_eq_zero_of_degree_lt (interp_degree_lt a b M), zero_add, mul_one]

/-- `cau3.b.degree` of `Ngay_1.tex`: `P_λ` has degree exactly `n` when `λ ≠ 0`. -/
lemma perturb_natDegree {n : ℕ} (a b M : Fin n → ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (perturb a b M lam).natDegree = n := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rwa [perturb_coeff]))
  exact natDegree_add_le_of_degree_le (natDegree_le_of_degree_le (interp_degree_lt a b M).le)
    ((natDegree_C_mul_le _ _).trans (nodeProd_natDegree a b).le)

/-- Library theorem, general form of `cau3.b.main` of `Ngay_1.tex` for any `n`: for pairwise
disjoint nonempty segments and any values `M_i`, there are two distinct real polynomials of
degree `n` whose maximum on `[a_i; b_i]` is `M_i` for every `i`. -/
theorem exists_two_polynomials_isMaxOnSegment {n : ℕ} {a b : Fin n → ℝ} (M : Fin n → ℝ)
    (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise fun i j => Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) :
    ∃ P Q : ℝ[X], P ≠ Q ∧ P.natDegree = n ∧ Q.natDegree = n ∧
      ∀ i, IsMaxOnSegment P (a i) (b i) (M i) ∧ IsMaxOnSegment Q (a i) (b i) (M i) := by
  obtain ⟨e, he⟩ := exists_sorting hab hd
  obtain ⟨K, hK0, hK⟩ := perturb_isMax he (M ∘ e)
  refine ⟨perturb (a ∘ e) (b ∘ e) (M ∘ e) (K + 1), perturb (a ∘ e) (b ∘ e) (M ∘ e) (K + 2),
    fun hPQ => ?_, perturb_natDegree _ _ _ (by linarith), perturb_natDegree _ _ _ (by linarith),
    fun i => ⟨?_, ?_⟩⟩
  · have h1 := congrArg (fun p => p.coeff n) hPQ
    simp only [perturb_coeff] at h1
    linarith
  · simpa using hK (K + 1) (by linarith) (e.symm i)
  · simpa using hK (K + 2) (by linarith) (e.symm i)

end VMO2027
