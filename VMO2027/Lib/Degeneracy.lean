import Mathlib

/-!
# Greedy colouring of graphs with few edges on every vertex set

If every nonempty vertex set `W` spans at most `m |W|` edges, then every such `W` has a vertex with
at most `2m` neighbours in `W`, and the graph is `(2m + 1)`-colourable. Used by `cau7.color` of
`Ngay_2.tex` with `m = 12`. Reusable library file.
-/

set_option autoImplicit false

open Finset

namespace VMO2027

variable {V : Type*} [Fintype V]

/-- The number of neighbours of `v` inside `W`; used by `cau7.degree` of `Ngay_2.tex`. -/
noncomputable def degIn (G : SimpleGraph V) (W : Finset V) (v : V) : ℕ :=
  {w | w ∈ W ∧ G.Adj v w}.ncard

/-- The number of edges of `G` with both ends in `W`; used by `cau7.edges` of `Ngay_2.tex`. -/
noncomputable def edgesIn (G : SimpleGraph V) (W : Finset V) : ℕ :=
  {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ W}.ncard

/-- Library lemma, used by `cau7.degree` of `Ngay_2.tex`: handshake lemma inside `W`. -/
lemma sum_degIn (G : SimpleGraph V) (W : Finset V) :
    ∑ v ∈ W, degIn G W v = 2 * edgesIn G W := by
  classical
  let K : SimpleGraph V :=
    { Adj := fun v w => v ∈ W ∧ w ∈ W ∧ G.Adj v w
      symm := fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩
      loopless := ⟨fun v h => G.irrefl h.2.2⟩ }
  have hK : ∀ v w, K.Adj v w ↔ v ∈ W ∧ w ∈ W ∧ G.Adj v w := fun _ _ => Iff.rfl
  have h1 : ∀ v ∈ W, degIn G W v = K.degree v := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree, degIn, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [hK, hv]
  have h2 : ∀ v ∉ W, K.degree v = 0 := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext w
    simp [hK, hv]
  have h3 : edgesIn G W = #K.edgeFinset := by
    rw [edgesIn, ← Set.ncard_coe_finset]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_setOf_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff, SimpleGraph.coe_edgeFinset,
        hK, forall_eq_or_imp, forall_eq]
      tauto
  rw [h3, ← K.sum_degrees_eq_twice_card_edges, sum_congr rfl h1]
  exact sum_subset (subset_univ _) (fun v _ hv => h2 v hv)

/-- Library lemma, used by `cau7.degree` of `Ngay_2.tex`: if `W ≠ ∅` spans at most `m|W|` edges,
some vertex of `W` has at most `2m` neighbours in `W`. -/
lemma exists_degIn_le {G : SimpleGraph V} {W : Finset V} (hW : W.Nonempty) {m : ℕ}
    (h : edgesIn G W ≤ m * #W) : ∃ v ∈ W, degIn G W v ≤ 2 * m := by
  apply Finset.exists_le_of_sum_le hW
  rw [sum_degIn, sum_const, smul_eq_mul]
  linarith

/-- Library lemma, used by `cau7.color` of `Ngay_2.tex`: greedy colouring. If every nonempty `W`
has a vertex with at most `d` neighbours in `W`, then `G` is `(d + 1)`-colourable. -/
lemma colorable_of_degIn_le {G : SimpleGraph V} {d : ℕ}
    (h : ∀ W : Finset V, W.Nonempty → ∃ v ∈ W, degIn G W v ≤ d) : G.Colorable (d + 1) := by
  classical
  have key : ∀ W : Finset V, ∃ c : V → Fin (d + 1),
      ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → c u ≠ c v := by
    intro W
    induction W using Finset.strongInduction with
    | H W ih =>
      rcases W.eq_empty_or_nonempty with rfl | hW
      · exact ⟨fun _ => 0, by simp⟩
      obtain ⟨v, hv, hd⟩ := h W hW
      obtain ⟨c, hc⟩ := ih (W.erase v) (erase_ssubset hv)
      have hd' : #(W.filter (G.Adj v)) ≤ d := by
        rw [← Set.ncard_coe_finset, coe_filter]
        exact hd
      obtain ⟨i, hi⟩ : ∃ i : Fin (d + 1), i ∉ (W.filter (G.Adj v)).image c := by
        by_contra! H
        have h1 : (univ : Finset (Fin (d + 1))) ⊆ (W.filter (G.Adj v)).image c := fun i _ => H i
        have h2 := card_le_card h1
        have h3 := card_image_le (s := W.filter (G.Adj v)) (f := c)
        rw [card_univ, Fintype.card_fin] at h2
        omega
      have hi' : ∀ w ∈ W, G.Adj v w → c w ≠ i := fun w hw hvw hci =>
        hi (mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, hvw⟩, hci⟩)
      refine ⟨Function.update c v i, fun a ha b hb hab => ?_⟩
      by_cases hav : a = v
      · subst hav
        rw [Function.update_self, Function.update_of_ne hab.ne']
        exact (hi' b hb hab).symm
      · by_cases hbv : b = v
        · subst hbv
          rw [Function.update_self, Function.update_of_ne hav]
          exact hi' a ha hab.symm
        · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
          exact hc a (mem_erase.mpr ⟨hav, ha⟩) b (mem_erase.mpr ⟨hbv, hb⟩) hab
  obtain ⟨c, hc⟩ := key univ
  exact ⟨SimpleGraph.Coloring.mk c (fun {u v} huv => hc u (mem_univ _) v (mem_univ _) huv)⟩

end VMO2027
