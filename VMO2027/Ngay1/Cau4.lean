import Mathlib

/-!
# Câu 4 of `Ngay_1.tex` — the game of number pairs

Conventions: a pair is an element of `ℤ × ℤ`; a board is the finite set of pairs written so far.
Pairs are never erased. The tex does not say whether the two pairs chosen by `T_2` must be
different, so the rules carry a parameter `distinct : Prop`; when it holds, `T_2` requires two
different pairs. Every theorem below holds for both readings.
-/

set_option autoImplicit false

namespace VMO2027.Ngay1

/-- The first form of `T_1` in `cau4.def` of `Ngay_1.tex`: `(x; y) ↦ (x + 2y; 7x + 8y)`. -/
def t1a (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 2 * p.2, 7 * p.1 + 8 * p.2)

/-- The second form of `T_1` in `cau4.def` of `Ngay_1.tex`: `(x; y) ↦ (−y; x + 4y)`. -/
def t1b (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1 + 4 * p.2)

/-- The operation `T_2` in `cau4.def` of `Ngay_1.tex`: `(x; y), (z; t) ↦ (x − z; y − t)`. -/
def t2 (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)

/-- One turn of the game (`cau4.def` of `Ngay_1.tex`): `Step distinct B B'` says that the board
`B'` is `B` with one more pair, produced by `T_1` or `T_2` from pairs already on `B`.

Formalization notes. Boards are sets: if the new pair is already on `B`, then `B' = B`. How often a
pair is written does not matter for either question. -/
inductive Step (distinct : Prop) (B : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) → Prop
  /-- `T_1`, first form -/
  | t1a {p : ℤ × ℤ} (hp : p ∈ B) : Step distinct B (insert (t1a p) B)
  /-- `T_1`, second form -/
  | t1b {p : ℤ × ℤ} (hp : p ∈ B) : Step distinct B (insert (t1b p) B)
  /-- `T_2` -/
  | t2 {p q : ℤ × ℤ} (hp : p ∈ B) (hq : q ∈ B) (hpq : distinct → p ≠ q) :
      Step distinct B (insert (t2 p q) B)

/-- The boards reachable in exactly `m` turns from the starting board `{(1; 15)}`
(`cau4.def` of `Ngay_1.tex`). -/
inductive ReachableIn (distinct : Prop) : ℕ → Finset (ℤ × ℤ) → Prop
  /-- the starting board -/
  | start : ReachableIn distinct 0 {(1, 15)}
  /-- one more turn -/
  | step {m : ℕ} {B B' : Finset (ℤ × ℤ)} (h : ReachableIn distinct m B)
      (hs : Step distinct B B') : ReachableIn distinct (m + 1) B'

/-- The boards reachable after finitely many turns (`cau4.def` of `Ngay_1.tex`). -/
def Reachable (distinct : Prop) (B : Finset (ℤ × ℤ)) : Prop := ∃ m, ReachableIn distinct m B

/-! ### Part a) -/

/-- `cau4.a.moves` of `Ngay_1.tex`, turn 1: `(1; 15) ↦ (31; 127)`. -/
theorem move1 : t1a (1, 15) = (31, 127) := by
  norm_num [t1a]

/-- `cau4.a.moves` of `Ngay_1.tex`, turn 2: `(31; 127) ↦ (−127; 539)`. -/
theorem move2 : t1b (31, 127) = (-127, 539) := by
  norm_num [t1b]

/-- `cau4.a.moves` of `Ngay_1.tex`, turn 3: `(1; 15) − (−127; 539) = (128; −524)`. -/
theorem move3 : t2 (1, 15) (-127, 539) = (128, -524) := by
  norm_num [t2]

/-- **`cau4.a.main` of `Ngay_1.tex`** (Câu 4a): three turns suffice to write `(128; −524)`. -/
theorem cau4_a (distinct : Prop) : ∃ B, ReachableIn distinct 3 B ∧ (128, -524) ∈ B := by
  have h1 : ReachableIn distinct 1 (insert (31, 127) {(1, 15)}) := by
    rw [← move1]
    exact .step .start (.t1a (by simp))
  have h2 : ReachableIn distinct 2 (insert (-127, 539) (insert (31, 127) {(1, 15)})) := by
    rw [← move2]
    exact .step h1 (.t1b (by simp))
  have h3 : ReachableIn distinct 3
      (insert (128, -524) (insert (-127, 539) (insert (31, 127) {(1, 15)}))) := by
    rw [← move3]
    exact .step h2 (.t2 (by simp) (by simp) (fun _ => by simp))
  exact ⟨_, h3, by simp⟩

/-! ### Part b) -/

/-- The expression `L(x; y) = 2x − y` of `cau4.b.L` of `Ngay_1.tex`. -/
def L (p : ℤ × ℤ) : ℤ := 2 * p.1 - p.2

/-- `cau4.b.L` of `Ngay_1.tex`: `L(1; 15) = −13`. -/
theorem L_start : L (1, 15) = -13 := by
  norm_num [L]

/-- `cau4.b.L` of `Ngay_1.tex`: `L(x + 2y; 7x + 8y) = −5x − 4y = 4L(x; y) − 13x`. -/
theorem L_t1a (x y : ℤ) :
    L (t1a (x, y)) = -5 * x - 4 * y ∧ -5 * x - 4 * y = 4 * L (x, y) - 13 * x := by
  constructor <;> simp only [L, t1a] <;> ring

/-- `cau4.b.L` of `Ngay_1.tex`: `L(−y; x + 4y) = −x − 6y = 6L(x; y) − 13x`. -/
theorem L_t1b (x y : ℤ) :
    L (t1b (x, y)) = -x - 6 * y ∧ -x - 6 * y = 6 * L (x, y) - 13 * x := by
  constructor <;> simp only [L, t1b] <;> ring

/-- `cau4.b.L` of `Ngay_1.tex`: `L(x − z; y − t) = L(x; y) − L(z; t)`. -/
theorem L_t2 (p q : ℤ × ℤ) : L (t2 p q) = L p - L q := by
  simp only [L, t2]; ring

/-- `cau4.b.invariant` of `Ngay_1.tex`: `13 ∣ L(x; y)` for every pair on every board reachable in
finitely many turns. -/
theorem thirteen_dvd_L {distinct : Prop} {B : Finset (ℤ × ℤ)} (h : Reachable distinct B)
    {p : ℤ × ℤ} (hp : p ∈ B) : 13 ∣ L p := by
  obtain ⟨m, hm⟩ := h
  induction hm generalizing p with
  | start =>
    rw [Finset.mem_singleton] at hp
    subst hp
    exact ⟨-1, by rw [L_start]; norm_num⟩
  | step _ hs ih =>
    cases hs with
    | @t1a q hq =>
      rcases Finset.mem_insert.1 hp with rfl | hp
      · obtain ⟨h1, h2⟩ := L_t1a q.1 q.2
        rw [show q = (q.1, q.2) from rfl, h1, h2]
        exact dvd_sub ((ih hq).mul_left 4) (dvd_mul_right 13 _)
      · exact ih hp
    | @t1b q hq =>
      rcases Finset.mem_insert.1 hp with rfl | hp
      · obtain ⟨h1, h2⟩ := L_t1b q.1 q.2
        rw [show q = (q.1, q.2) from rfl, h1, h2]
        exact dvd_sub ((ih hq).mul_left 6) (dvd_mul_right 13 _)
      · exact ih hp
    | t2 hq hr _ =>
      rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [L_t2]
        exact dvd_sub (ih hq) (ih hr)
      · exact ih hp

/-- `cau4.b.target` of `Ngay_1.tex`: `L(2026; 2030) = 2022 = 13·155 + 7`, which is not a multiple
of `13`. -/
theorem L_target : L (2026, 2030) = 2022 ∧ (2022 : ℤ) = 13 * 155 + 7 ∧ ¬ (13 : ℤ) ∣ 2022 := by
  refine ⟨by norm_num [L], by norm_num, by norm_num⟩

/-- **`cau4.b.main` of `Ngay_1.tex`** (Câu 4b): `(2026; 2030)` is on no board reachable after
finitely many turns. -/
theorem cau4_b (distinct : Prop) (B : Finset (ℤ × ℤ)) (h : Reachable distinct B) :
    (2026, 2030) ∉ B := by
  intro hmem
  have hdvd := thirteen_dvd_L h hmem
  rw [L_target.1] at hdvd
  exact L_target.2.2 hdvd

end VMO2027.Ngay1
