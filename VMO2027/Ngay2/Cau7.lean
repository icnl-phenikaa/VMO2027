import VMO2027.Lib.Degeneracy

/-!
# Câu 7 of `Ngay_2.tex` — splitting a one-way network into at most 58100 groups

Conventions: the marked points are the elements of a finite type `V` with `N = |V|`; `E u v` means
that there is a one-way edge from `u` to `v`. That the points lie in the plane plays no role;
`cau7_plane` states the result for a finite set of points of the Euclidean plane.
-/

set_option autoImplicit false

open Finset

namespace VMO2027.Ngay2

variable {V : Type*} [Fintype V]

/-- The hypotheses i) and ii) of `cau7.def` of `Ngay_2.tex`. Edges join two different points; two
points are joined by at most one one-way edge; exactly three edges leave each point.

Formalization notes. `E` is a relation, so two parallel edges `u → v` are excluded by the encoding;
together with `atMostOne` this is condition i). -/
structure IsNetwork (E : V → V → Prop) : Prop where
  /-- an edge joins two different points -/
  loopless : ∀ v, ¬ E v v
  /-- i) at most one one-way edge between two points -/
  atMostOne : ∀ u v, u ≠ v → ¬ (E u v ∧ E v u)
  /-- ii) exactly three edges leave each point -/
  out : ∀ v, {w | E v w}.ncard = 3

/-- The directed paths of length one or two from `u` to `v` of `cau7.graph` of `Ngay_2.tex`. -/
def Reach12 (E : V → V → Prop) (u v : V) : Prop := E u v ∨ ∃ w, E u w ∧ E w v

/-- The undirected graph `H` of `cau7.graph` of `Ngay_2.tex`: two different points are adjacent iff
they are the ends of a directed path of length one or two. -/
def H (E : V → V → Prop) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (Reach12 E u v ∨ Reach12 E v u)
  symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ### Step 1: colouring with 25 colours -/

open Classical in
/-- Auxiliary, for `cau7.edges` of `Ngay_2.tex`: condition ii) as the cardinality of a `Finset`. -/
theorem card_out {E : V → V → Prop} (hE : IsNetwork E) (v : V) :
    #(univ.filter (E v)) = 3 := by
  rw [← hE.out v, ← Set.ncard_coe_finset]
  simp

/-- `cau7.edges` of `Ngay_2.tex`: from each point there are `3 · 3 = 9` ways to go two steps. -/
theorem card_two_steps {E : V → V → Prop} (hE : IsNetwork E) (v : V) :
    {p : V × V | E v p.1 ∧ E p.1 p.2}.ncard = 9 := by
  classical
  have h : {p : V × V | E v p.1 ∧ E p.1 p.2} =
      ↑(((univ.filter (E v)).sigma fun u => univ.filter (E u)).map
        (Equiv.sigmaEquivProd V V).toEmbedding) := by
    ext ⟨a, b⟩
    simp
  rw [h, Set.ncard_coe_finset, card_map, card_sigma, sum_congr rfl (fun u _ => card_out hE u),
    sum_const, card_out hE v]
  rfl

/-- `cau7.edges` of `Ngay_2.tex`: at most `3 + 9 = 12` points are reached from `v` by a directed
path of length one or two. -/
theorem card_reach12_le {E : V → V → Prop} (hE : IsNetwork E) (v : V) :
    {w | Reach12 E v w}.ncard ≤ 12 := by
  classical
  have h : {w | Reach12 E v w} =
      {w | E v w} ∪ Prod.snd '' {p : V × V | E v p.1 ∧ E p.1 p.2} := by
    ext w
    simp [Reach12]
  have h1 := Set.ncard_union_le {w | E v w} (Prod.snd '' {p : V × V | E v p.1 ∧ E p.1 p.2})
  have h2 := Set.ncard_image_le (f := Prod.snd) (Set.toFinite {p : V × V | E v p.1 ∧ E p.1 p.2})
  rw [card_two_steps hE] at h2
  rw [hE.out] at h1
  rw [h]
  omega

/-- `cau7.edges` of `Ngay_2.tex`: at most `(3 + 9)|W| = 12|W|` edges of `H` have both ends in
`W`. -/
theorem edgesIn_H_le {E : V → V → Prop} (hE : IsNetwork E) (W : Finset V) :
    edgesIn (H E) W ≤ (3 + 9) * #W := by
  classical
  have hsub : {e | e ∈ (H E).edgeSet ∧ ∀ x ∈ e, x ∈ W} ⊆
      ↑(W.biUnion fun v => (univ.filter (Reach12 E v)).image fun w => s(v, w)) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rintro ⟨h1, h2⟩
      have ha : a ∈ W := h2 a (Sym2.mem_mk_left a b)
      have hb : b ∈ W := h2 b (Sym2.mem_mk_right a b)
      have h1' : a ≠ b ∧ (Reach12 E a b ∨ Reach12 E b a) := h1
      rw [mem_coe, mem_biUnion]
      rcases h1'.2 with h | h
      · exact ⟨a, ha, mem_image.mpr ⟨b, by simpa using h, rfl⟩⟩
      · exact ⟨b, hb, mem_image.mpr ⟨a, by simpa using h, Sym2.eq_swap⟩⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := card_biUnion_le_card_mul W
    (fun v => (univ.filter (Reach12 E v)).image fun w => s(v, w)) 12 (fun v _ => by
      refine card_image_le.trans ?_
      have := card_reach12_le hE v
      rwa [← Set.ncard_coe_finset, coe_filter_univ])
  unfold edgesIn
  omega

/-- `cau7.degree` of `Ngay_2.tex`: every nonempty `W` contains a point with at most `24` neighbours
of `H` in `W`. -/
theorem exists_low_degree {E : V → V → Prop} (hE : IsNetwork E) {W : Finset V}
    (hW : W.Nonempty) : ∃ v ∈ W, degIn (H E) W v ≤ 24 :=
  exists_degIn_le (m := 12) hW (edgesIn_H_le hE W)

/-- `cau7.color` of `Ngay_2.tex`: `H` has a proper colouring with `25` colours. -/
theorem H_colorable {E : V → V → Prop} (hE : IsNetwork E) : (H E).Colorable 25 :=
  colorable_of_degIn_le (d := 24) fun _ hW => exists_low_degree hE hW

omit [Fintype V] in
/-- `cau7.distinct` of `Ngay_2.tex`: by i), `u → v → w` implies `u ≠ w`. -/
theorem ne_of_path {E : V → V → Prop} (hE : IsNetwork E) {u v w : V} (h1 : E u v) (h2 : E v w) :
    u ≠ w := by
  rintro rfl
  have huv : u ≠ v := by
    rintro rfl
    exact hE.loopless _ h1
  exact hE.atMostOne u v huv ⟨h1, h2⟩

omit [Fintype V] in
/-- `cau7.three` of `Ngay_2.tex`, equation (3): for a proper colouring `c` of `H`, `u → v` implies
`c(u) ≠ c(v)`, and `u → v → w` implies `c(u) ≠ c(w)`. -/
theorem color_ne {E : V → V → Prop} (hE : IsNetwork E) (c : (H E).Coloring (Fin 25)) :
    (∀ u v, E u v → c u ≠ c v) ∧ ∀ u v w, E u v → E v w → c u ≠ c w := by
  refine ⟨fun u v h => c.valid ⟨?_, Or.inl (Or.inl h)⟩, fun u v w h1 h2 =>
    c.valid ⟨ne_of_path hE h1 h2, Or.inl (Or.inr ⟨v, h1, h2⟩)⟩⟩
  rintro rfl
  exact hE.loopless _ h

/-! ### Step 2: the groups -/

open Classical in
/-- The set `T(v) = {c(w) | v → w}` of `cau7.groups` of `Ngay_2.tex`. -/
noncomputable def outColors (E : V → V → Prop) (c : V → Fin 25) (v : V) : Finset (Fin 25) :=
  {i | ∃ w, E v w ∧ c w = i}

/-- The pair `(c(v), T(v))` of `cau7.groups` of `Ngay_2.tex`. Two points are in the same group iff
their pairs are equal. -/
noncomputable def groupKey (E : V → V → Prop) (c : V → Fin 25) (v : V) :
    Fin 25 × Finset (Fin 25) := (c v, outColors E c v)

/-- `cau7.direction` of `Ngay_2.tex`: the ends of an edge are in different groups. -/
theorem groupKey_ne {E : V → V → Prop} (hE : IsNetwork E) (c : (H E).Coloring (Fin 25)) {u v : V}
    (h : E u v) : groupKey E c u ≠ groupKey E c v :=
  fun hk => (color_ne hE c).1 u v h (congrArg Prod.fst hk)

/-- `cau7.direction` of `Ngay_2.tex`: `u → v` implies `c(u) ∉ T(v)`. -/
theorem color_notMem_outColors {E : V → V → Prop} (hE : IsNetwork E)
    (c : (H E).Coloring (Fin 25)) {u v : V} (h : E u v) : c u ∉ outColors E c v := by
  intro hm
  obtain ⟨w, hw, hcw⟩ : ∃ w, E v w ∧ c w = c u := by simpa [outColors] using hm
  exact (color_ne hE c).2 u v w h hw hcw.symm

/-- `cau7.direction` of `Ngay_2.tex`: if `u → v`, there is no edge `v' → u'` from the group of `v`
to the group of `u`. -/
theorem no_reverse_edge {E : V → V → Prop} (hE : IsNetwork E) (c : (H E).Coloring (Fin 25))
    {u v u' v' : V} (h : E u v) (hu : groupKey E c u' = groupKey E c u)
    (hv : groupKey E c v' = groupKey E c v) : ¬ E v' u' := by
  intro h'
  have h1 : c u' = c u := congrArg Prod.fst hu
  have h2 : outColors E c v' = outColors E c v := congrArg Prod.snd hv
  apply color_notMem_outColors hE c h
  rw [← h1, ← h2]
  simpa [outColors] using ⟨u', h', rfl⟩

/-! ### Step 3: counting the groups -/

/-- `cau7.count` of `Ngay_2.tex`: `T(v)` has from `1` to `3` colours, all different from `c(v)`. -/
theorem outColors_card {E : V → V → Prop} (hE : IsNetwork E) (c : (H E).Coloring (Fin 25))
    (v : V) : 1 ≤ #(outColors E c v) ∧ #(outColors E c v) ≤ 3 ∧ c v ∉ outColors E c v := by
  classical
  have h : outColors E c v = (univ.filter (E v)).image c := by
    ext i
    simp [outColors]
  have h3 := card_out hE v
  refine ⟨?_, ?_, ?_⟩
  · rw [h, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos, image_nonempty, ← card_pos]
    omega
  · rw [h]
    exact card_image_le.trans h3.le
  · intro hm
    obtain ⟨w, hw, hcw⟩ : ∃ w, E v w ∧ c w = c v := by simpa [outColors] using hm
    exact (color_ne hE c).1 v w hw hcw.symm

/-- The possible pairs `(i, T)` of `cau7.count` of `Ngay_2.tex`: a colour `i` and a set `T` of `1`
to `3` of the other `24` colours. -/
def possibleKeys : Finset (Fin 25 × Finset (Fin 25)) :=
  univ.sigma (fun i : Fin 25 => ((univ.erase i).powersetCard 1 ∪ (univ.erase i).powersetCard 2 ∪
    (univ.erase i).powersetCard 3)) |>.map (Equiv.sigmaEquivProd _ _).toEmbedding

/-- `cau7.count` of `Ngay_2.tex`: membership in `possibleKeys`. -/
theorem mem_possibleKeys (i : Fin 25) (S : Finset (Fin 25)) :
    (i, S) ∈ possibleKeys ↔ 1 ≤ #S ∧ #S ≤ 3 ∧ i ∉ S := by
  have h : (i, S) ∈ possibleKeys ↔ (i ∉ S ∧ #S = 1 ∨ i ∉ S ∧ #S = 2) ∨ i ∉ S ∧ #S = 3 := by
    simp only [possibleKeys, mem_map_equiv, mem_sigma, mem_univ, true_and, mem_union,
      mem_powersetCard, subset_erase, subset_univ, Equiv.sigmaEquivProd_symm_apply]
  rw [h]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [hi, not_false_eq_true, true_and, and_true]
    omega

/-- `cau7.count` of `Ngay_2.tex`, the boxed count:
`25 (C(24,1) + C(24,2) + C(24,3)) = 25 (24 + 276 + 2024) = 58100`. -/
theorem card_possibleKeys :
    #possibleKeys = 25 * (Nat.choose 24 1 + Nat.choose 24 2 + Nat.choose 24 3) ∧
      25 * (Nat.choose 24 1 + Nat.choose 24 2 + Nat.choose 24 3) = 25 * (24 + 276 + 2024) ∧
      25 * (24 + 276 + 2024) = 58100 := by
  refine ⟨?_, by norm_num [Nat.choose], by norm_num⟩
  have hfib : ∀ i ∈ (univ : Finset (Fin 25)),
      #((univ.erase i).powersetCard 1 ∪ (univ.erase i).powersetCard 2 ∪
        (univ.erase i).powersetCard 3) =
        Nat.choose 24 1 + Nat.choose 24 2 + Nat.choose 24 3 := by
    intro i _
    have hd := pairwise_disjoint_powersetCard (univ.erase i)
    have hc : #((univ : Finset (Fin 25)).erase i) = 24 := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    rw [card_union_of_disjoint (disjoint_union_left.mpr
        ⟨hd (by norm_num : (1 : ℕ) ≠ 3), hd (by norm_num : (2 : ℕ) ≠ 3)⟩),
      card_union_of_disjoint (hd (by norm_num : (1 : ℕ) ≠ 2)),
      card_powersetCard, card_powersetCard, card_powersetCard, hc]
  rw [possibleKeys, card_map, card_sigma, sum_congr rfl hfib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- `cau7.count` of `Ngay_2.tex`: the number of groups is at most `58100`. -/
theorem card_groups_le {E : V → V → Prop} (hE : IsNetwork E) (c : (H E).Coloring (Fin 25)) :
    (Set.range (groupKey E c)).ncard ≤ 58100 := by
  have hsub : Set.range (groupKey E c) ⊆ ↑possibleKeys := by
    rintro _ ⟨v, rfl⟩
    rw [mem_coe, groupKey, mem_possibleKeys]
    exact outColors_card hE c v
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  obtain ⟨h2, h3, h4⟩ := card_possibleKeys
  rwa [h2, h3, h4] at h1

/-- **`cau7.main` of `Ngay_2.tex`** (Câu 7): if `N ≥ 10⁷` points form a network satisfying i) and
ii), the points can be partitioned into at most `58100` groups such that every edge joins two
different groups and, for any two groups, all edges between them have the same direction.

Formalization notes.
* A partition into nonempty groups is a `Finpartition` of the set of all points.
* "All edges between `S` and `S'` have the same direction" says that there is no edge from `S'` to
  `S`, or no edge from `S` to `S'`.
* The hypothesis `N ≥ 10⁷` is kept for faithfulness; the proof does not need it. -/
theorem cau7 [DecidableEq V] {E : V → V → Prop} (_hN : 10 ^ 7 ≤ Fintype.card V) (hE : IsNetwork E) :
    ∃ P : Finpartition (univ : Finset V), #P.parts ≤ 58100 ∧
      (∀ S ∈ P.parts, ∀ u ∈ S, ∀ v ∈ S, ¬ E u v) ∧
      ∀ S ∈ P.parts, ∀ S' ∈ P.parts, S ≠ S' →
        (∀ u ∈ S, ∀ v ∈ S', ¬ E v u) ∨ (∀ u ∈ S, ∀ v ∈ S', ¬ E u v) := by
  obtain ⟨c⟩ := H_colorable hE
  let f : V → Fin 25 × Finset (Fin 25) := groupKey E c
  haveI : DecidableRel (Setoid.ker f).r := fun a b => decEq (f a) (f b)
  let P : Finpartition (univ : Finset V) := Finpartition.ofSetoid (Setoid.ker f)
  have hpart : ∀ u v, v ∈ P.part u ↔ f u = f v := fun u v =>
    Finpartition.mem_part_ofSetoid_iff_rel
  have hsame : ∀ S ∈ P.parts, ∀ u ∈ S, ∀ v ∈ S, f u = f v := by
    intro S hS u hu v hv
    rw [← hpart, P.part_eq_of_mem hS hu]
    exact hv
  refine ⟨P, ?_, ?_, ?_⟩
  · have hsub : P.parts ⊆ (univ.image f).image fun k => univ.filter fun v => k = f v := by
      intro S hS
      obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hS
      refine mem_image.mpr ⟨f u, mem_image_of_mem f (mem_univ u), ?_⟩
      rw [← P.part_eq_of_mem hS hu]
      ext v
      rw [hpart]
      simp
    have h1 := (card_le_card hsub).trans card_image_le
    have h2 := card_groups_le hE c
    have h3 : #(univ.image f) = (Set.range (groupKey E c)).ncard := by
      rw [← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ]
    omega
  · intro S hS u hu v hv h
    exact groupKey_ne hE c h (hsame S hS u hu v hv)
  · intro S hS S' hS' _
    by_contra! hcon
    obtain ⟨⟨u, hu, v, hv, h1⟩, u', hu', v', hv', h2⟩ := hcon
    exact no_reverse_edge hE c h2 (hsame S hS u hu u' hu') (hsame S' hS' v hv v' hv') h1

open Classical in
/-- `cau7.main` of `Ngay_2.tex` for `N` marked points of the Euclidean plane: the same statement
with `V` a finite set of points of the plane. -/
theorem cau7_plane (pts : Finset (EuclideanSpace ℝ (Fin 2))) (hN : 10 ^ 7 ≤ #pts)
    {E : pts → pts → Prop} (hE : IsNetwork E) :
    ∃ P : Finpartition (univ : Finset pts), #P.parts ≤ 58100 ∧
      (∀ S ∈ P.parts, ∀ u ∈ S, ∀ v ∈ S, ¬ E u v) ∧
      ∀ S ∈ P.parts, ∀ S' ∈ P.parts, S ≠ S' →
        (∀ u ∈ S, ∀ v ∈ S', ¬ E v u) ∨ (∀ u ∈ S, ∀ v ∈ S', ¬ E u v) :=
  cau7 (by rwa [Fintype.card_coe]) hE

/-- Non-vacuity check for `cau7.main` of `Ngay_2.tex`: networks satisfying i) and ii) exist on every
number `N ≥ 7` of points, e.g. `v → v + 1, v + 2, v + 3` modulo `N`. -/
theorem exists_network (N : ℕ) (hN : 7 ≤ N) : ∃ E : Fin N → Fin N → Prop, IsNetwork E := by
  -- `s k i` is `i + k` modulo `N`, for `k ≤ 3`
  have hs : ∀ (i : Fin N) (k : ℕ), k ≤ 3 → ∃ j : Fin N, j.val = i.val + k ∨ j.val + N = i.val + k := by
    intro i k hk
    have hi := i.isLt
    by_cases h : i.val + k < N
    · exact ⟨⟨i.val + k, h⟩, Or.inl rfl⟩
    · exact ⟨⟨i.val + k - N, by omega⟩, Or.inr (by simp only; omega)⟩
  refine ⟨fun i j => (i.val < j.val ∧ j.val ≤ i.val + 3) ∨ j.val + N ≤ i.val + 3, ?_, ?_, ?_⟩
  · intro v
    omega
  · intro u v _
    omega
  · intro v
    obtain ⟨a, ha⟩ := hs v 1 (by norm_num)
    obtain ⟨b, hb⟩ := hs v 2 (by norm_num)
    obtain ⟨d, hd⟩ := hs v 3 (by norm_num)
    have hv := v.isLt
    have ha' := a.isLt
    have hb' := b.isLt
    have hd' := d.isLt
    rw [Set.ncard_eq_three]
    refine ⟨a, b, d, ?_, ?_, ?_, ?_⟩
    · rw [Ne, Fin.ext_iff]; omega
    · rw [Ne, Fin.ext_iff]; omega
    · rw [Ne, Fin.ext_iff]; omega
    · ext w
      have hw := w.isLt
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
      omega

end VMO2027.Ngay2
