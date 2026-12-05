import OMAStatements.S_arxiv_2309_16624

namespace Src.S_arxiv_2309_16624
open scoped Classical

def Claim : Prop :=
    ∀ (k : ℤ), 2 ≤ k →
      ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
        k ^ (2 : ℕ) ≤ (G.minDegree : ℤ) →
        ∃ c : G.edgeSet → Fin (k.toNat + 1),
          ∀ (v : V) (i : Fin (k.toNat + 1)),
            k * ((Finset.univ.filter
              (fun e : G.edgeSet => v ∈ (e : Sym2 V) ∧ c e = i)).card : ℤ) ≤
              (G.degree v : ℤ) 

end Src.S_arxiv_2309_16624


open scoped Classical

noncomputable section

namespace Gupta

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [Fintype H.edgeSet]
variable {t : ℕ} {b : V → ℕ}

/-- Number of edges of colour `c` incident with `v`. -/
def colCount (φ : H.edgeSet → Fin t) (v : V) (c : Fin t) : ℕ :=
  (Finset.univ.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c)).card

/-- A colouring is bounded by `b` if each vertex sees at most `b v` edges of each colour. -/
def Bounded (φ : H.edgeSet → Fin t) : Prop :=
  ∀ v c, colCount φ v c ≤ b v

/-- A colour is free at `v` if it is used fewer than `b v` times. -/
def Free (φ : H.edgeSet → Fin t) (v : V) (c : Fin t) : Prop :=
  colCount φ v c < b v

/-- A colour is full at `v` if it is used exactly `b v` times (assuming bounded). -/
def Full (φ : H.edgeSet → Fin t) (v : V) (c : Fin t) : Prop :=
  colCount φ v c = b v


/-- Recolouring edges outside a finite set `F` does not affect counts; inside `F`, the
count changes by removing the old edges of colour `c` and adding the new ones. -/
theorem colCount_delta {H : SimpleGraph V} [Fintype H.edgeSet] {t : ℕ}
    (F : Finset H.edgeSet) (φ ψ : H.edgeSet → Fin t)
    (hF : ∀ e ∉ F, φ e = ψ e) (v : V) (c : Fin t) :
    colCount ψ v c = colCount φ v c - (F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c)).card
      + (F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ ψ e = c)).card := by
  classical
  let A := Finset.univ.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c)
  let Fc := F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c)
  let Fs := F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ ψ e = c)
  have hsub : Fc ⊆ A := by
    intro e he
    simp only [Fc, Finset.mem_filter] at he
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact he.2
  have hdisj : Disjoint (A \ Fc) Fs := by
    rw [Finset.disjoint_left]
    intro e heA heF
    simp only [A, Fc, Fs, Finset.mem_sdiff, Finset.mem_filter] at heA heF
    exact heA.2 ⟨heF.1, heA.1.2.1, heA.1.2.2⟩
  have hfilter : Finset.univ.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ ψ e = c) = (A \ Fc) ∪ Fs := by
    ext e
    by_cases heF : e ∈ F
    · simp [A, Fc, Fs, heF]
    · have heq := hF e heF
      simp [A, Fc, Fs, heF, heq]
  rw [colCount, colCount, hfilter, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub]

/-- The counts of all colours at a vertex sum to its degree. -/
theorem sum_colCount {H : SimpleGraph V} [Fintype H.edgeSet] {t : ℕ}
    (φ : H.edgeSet → Fin t) (v : V) :
    ∑ c : Fin t, colCount φ v c = H.degree v := by
  let S := Finset.univ.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V))
  have hsum := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ) (f := φ)
    (by intro e he; simp)
  have hfilter : ∀ c : Fin t, S.filter (fun e => φ e = c) =
      Finset.univ.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c) := by
    intro c
    ext e
    simp [S]
  have hScard : S.card = H.degree v := by
    rw [← Fintype.card_subtype (fun e : H.edgeSet => v ∈ (e : Sym2 V))]
    let eqv : {e : H.edgeSet // v ∈ (e : Sym2 V)} ≃ H.incidenceSet v :=
      { toFun := fun e => ⟨e.1.1, e.1.2, e.2⟩
        invFun := fun e => ⟨⟨e.1, e.2.1⟩, e.2.2⟩
        left_inv := fun e => rfl
        right_inv := fun e => rfl }
    have h1 := Fintype.card_congr eqv
    have h2 := Fintype.card_congr (H.incidenceSetEquivNeighborSet v)
    have h3 := H.card_neighborSet_eq_degree v
    omega
  rw [← hScard, hsum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [hfilter]
  rfl

/-- Recolour a single edge. -/
def recolor (e0 : H.edgeSet) (f : Fin t) (φ : H.edgeSet → Fin t) : H.edgeSet → Fin t :=
  Function.update φ e0 f

theorem recolor_apply_self (e0 : H.edgeSet) (f : Fin t) (φ : H.edgeSet → Fin t) :
    recolor e0 f φ e0 = f := by simp [recolor]

theorem recolor_apply_ne {e e0 : H.edgeSet} (h : e ≠ e0) (f : Fin t) (φ : H.edgeSet → Fin t) :
    recolor e0 f φ e = φ e := by simp [recolor, h]

/-- Recolouring an edge not incident with `v` does not change the count at `v`. -/
theorem colCount_recolor_of_not_mem {H : SimpleGraph V} [Fintype H.edgeSet] {t : ℕ}
    {e0 : H.edgeSet} {f : Fin t} {φ : H.edgeSet → Fin t} {v : V} (hv : v ∉ (e0 : Sym2 V)) (d : Fin t) :
    colCount (recolor e0 f φ) v d = colCount φ v d := by
  classical
  rw [colCount_delta {e0} φ (recolor e0 f φ) (fun e he => (recolor_apply_ne (by simpa using he) f φ).symm) v d]
  have h1 : ({e0} : Finset H.edgeSet).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = d) = ∅ := by
    rw [Finset.filter_singleton]; simp [hv]
  have h2 : ({e0} : Finset H.edgeSet).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ recolor e0 f φ e = d) = ∅ := by
    rw [Finset.filter_singleton]; simp [hv]
  rw [h1, h2]
  simp

/-- Recolouring an edge incident with `v`: the new colour gains one and the old loses one. -/
theorem colCount_recolor_of_mem {H : SimpleGraph V} [Fintype H.edgeSet] {t : ℕ}
    {e0 : H.edgeSet} {f : Fin t} {φ : H.edgeSet → Fin t} {v : V} (hv : v ∈ (e0 : Sym2 V))
    (hf : f ≠ φ e0) (d : Fin t) :
    colCount (recolor e0 f φ) v d =
      if d = f then colCount φ v d + 1
      else if d = φ e0 then colCount φ v d - 1
      else colCount φ v d := by
  classical
  rw [colCount_delta {e0} φ (recolor e0 f φ) (fun e he => (recolor_apply_ne (by simpa using he) f φ).symm) v d]
  have hfo : φ e0 ≠ f := fun h => hf h.symm
  by_cases hdf : d = f
  · subst d
    have hold : φ e0 ≠ f := hfo
    have h1 : ({e0} : Finset H.edgeSet).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = f) = ∅ := by
      rw [Finset.filter_singleton]; simp [hold]
    have h2 : ({e0} : Finset H.edgeSet).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ recolor e0 f φ e = f) = {e0} := by
      rw [Finset.filter_singleton]; simp [hv, recolor_apply_self]
    rw [h1, h2]
    simp
  · have hfd : f ≠ d := fun h => hdf h.symm
    by_cases hdold : d = φ e0
    · have h1 : ({e0} : Finset H.edgeSet).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = d) = {e0} := by
        rw [Finset.filter_singleton]; simp [hv, hdold]
      have h2 : ({e0} : Finset H.edgeSet).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ recolor e0 f φ e = d) = ∅ := by
        rw [Finset.filter_singleton]; simp [hfd, recolor_apply_self]
      rw [h1, h2]
      simp [hdf, hdold, hfo]
    · have h1 : ({e0} : Finset H.edgeSet).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = d) = ∅ := by
        rw [Finset.filter_singleton]
        have hne : φ e0 ≠ d := fun h => hdold h.symm
        simp [hne]
      have h2 : ({e0} : Finset H.edgeSet).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ recolor e0 f φ e = d) = ∅ := by
        rw [Finset.filter_singleton]; simp [hfd, recolor_apply_self]
      rw [h1, h2]
      simp [hdf, hdold, hfo]

variable {x : V} {φ : H.edgeSet → Fin t}

/-- In a simple graph, an edge has exactly the two endpoints `x` and `w` if both belong to it. -/
theorem mem_edge_iff {e : H.edgeSet} {x w v : V}
    (hx : x ∈ (e : Sym2 V)) (hw : w ∈ (e : Sym2 V)) (hne : x ≠ w) :
    v ∈ (e : Sym2 V) ↔ v = x ∨ v = w := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
      simp only [Sym2.mem_iff] at hx hw ⊢
      constructor
      · intro hv
        rcases hv with hv | hv <;> rcases hx with hx | hx <;> rcases hw with hw | hw <;>
          simp [hv, hx, hw] at hne ⊢ <;> tauto
      · intro hv
        rcases hv with hv | hv <;> simp [hv, hx, hw]

/-- Two edges of a simple graph with the same distinct endpoints are equal. -/
theorem edge_eq_of_mem {e e' : H.edgeSet} {x w : V} (hne : x ≠ w)
    (hx : x ∈ (e : Sym2 V)) (hw : w ∈ (e : Sym2 V))
    (hx' : x ∈ (e' : Sym2 V)) (hw' : w ∈ (e' : Sym2 V)) : e = e' := by
  apply Subtype.ext
  apply Sym2.ext
  intro v
  exact (mem_edge_iff hx hw hne).trans (mem_edge_iff hx' hw' hne).symm

theorem exists_other_mem {e : H.edgeSet} {w : V} (hw : w ∈ (e : Sym2 V)) :
    ∃ w', w' ∈ (e : Sym2 V) ∧ w ≠ w' := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
      have hab : a ≠ b := (SimpleGraph.mem_edgeSet H).mp he |>.ne
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact ⟨b, by simp, hab⟩
      · exact ⟨a, by simp, fun h => hab h.symm⟩


/-- An edge containing two distinct vertices joins them in the graph. -/
theorem adj_of_mem_edge {e : H.edgeSet} {x y : V}
    (hx : x ∈ (e : Sym2 V)) (hy : y ∈ (e : Sym2 V)) (hne : x ≠ y) : H.Adj x y := by
  have heq : (e : Sym2 V) = s(x, y) := by
    apply Sym2.ext
    intro v
    exact (mem_edge_iff hx hy hne).trans (by simp [Sym2.mem_iff])
  exact (SimpleGraph.mem_edgeSet H).mp (heq ▸ e.2)

/-- Recolouring a single edge preserves boundedness if the new colour is free at both endpoints. -/
theorem bounded_recolor {e0 : H.edgeSet} {f : Fin t} {φ : H.edgeSet → Fin t}
    (hb : Bounded (b:=b) φ) {x w : V}
    (hfx : Free (b:=b) φ x f) (hfw : Free (b:=b) φ w f) (hne : f ≠ φ e0)
    (hx : x ∈ (e0 : Sym2 V)) (hw : w ∈ (e0 : Sym2 V)) (hxw : x ≠ w) :
    Bounded (b:=b) (recolor e0 f φ) := by
  intro v c
  by_cases hv : v ∈ (e0 : Sym2 V)
  · have hvf : Free (b:=b) φ v f := by
      rcases (mem_edge_iff hx hw hxw).mp hv with rfl | rfl
      · exact hfx
      · exact hfw
    by_cases hcf : c = f
    · subst c
      have hc := colCount_recolor_of_mem hv hne f
      rw [if_pos rfl] at hc
      rw [hc]
      exact Nat.succ_le_of_lt hvf
    · by_cases hold : c = φ e0
      · have hc := colCount_recolor_of_mem hv hne c
        rw [if_neg hcf, if_pos hold] at hc
        rw [hc]
        exact le_trans (Nat.sub_le _ _) (hb v c)
      · have hc := colCount_recolor_of_mem hv hne c
        rw [if_neg hcf, if_neg hold] at hc
        rw [hc]
        exact hb v c
  · rw [colCount_recolor_of_not_mem hv]
    exact hb v c

/-- After recolouring an incident edge away from its old colour, the old colour becomes free. -/
theorem free_recolor_old {e0 : H.edgeSet} {f : Fin t} {φ : H.edgeSet → Fin t}
    (hb : Bounded (b:=b) φ) (hne : f ≠ φ e0) {v : V} (hv : v ∈ (e0 : Sym2 V))
    (hpos : 0 < b v) : Free (b:=b) (recolor e0 f φ) v (φ e0) := by
  unfold Free
  have hc := colCount_recolor_of_mem hv hne (φ e0)
  have hfold : φ e0 ≠ f := fun h => hne h.symm
  rw [if_neg hfold, if_pos rfl] at hc
  rw [hc]
  have hfilter : 0 < (Finset.univ.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = φ e0)).card := by
    apply Finset.card_pos.mpr
    exact ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩⟩
  have hlt := Nat.sub_lt hfilter (by norm_num : 0 < 1)
  exact lt_of_lt_of_le hlt (hb v (φ e0))

/-- The desired conclusion for extending a colouring of `H` to the missing edge `xy`:
some bounded colouring makes a colour free at both `x` and `y`. -/
def ExtColorable (H : SimpleGraph V) [Fintype H.edgeSet] (t : ℕ) (b : V → ℕ) (x y : V) : Prop :=
  ∃ ψ : H.edgeSet → Fin t, Bounded (b:=b) ψ ∧ ∃ c : Fin t, Free (b:=b) ψ x c ∧ Free (b:=b) ψ y c

/-- A fan at `x`, independent of any colouring.  A fan from `y₀` to `yₛ` records edges
`x y₁, ..., x yₛ` and colours `c₀, ..., cₛ₋₁`; the colouring predicate below requires
that `x yᵢ₊₁` have colour `cᵢ` and that `cᵢ` be free at `yᵢ`. -/
inductive Fan (H : SimpleGraph V) [Fintype H.edgeSet] (t : ℕ) (x : V) : V → V → Type u
  | nil {y : V} : Fan H t x y y
  | snoc {y z w : V} (F : Fan H t x y z) (e : H.edgeSet)
      (hex : x ∈ (e : Sym2 V)) (hew : w ∈ (e : Sym2 V)) (hne : x ≠ w)
      (c : Fin t) : Fan H t x y w

namespace Fan

/-- The vertices `y₀, ..., yₛ` of a fan. -/
def verts {x y w : V} : Fan H t x y w → List V
  | .nil => [y]
  | .snoc (w:=w) F _ _ _ _ _ => verts F ++ [w]

/-- The colours `c₀, ..., cₛ₋₁` of a fan. -/
def cs {x y w : V} : Fan H t x y w → List (Fin t)
  | .nil => []
  | .snoc (w:=w) F _ _ _ _ c => cs F ++ [c]

/-- The edges `x y₁, ..., x yₛ` of a fan. -/
def edges {x y w : V} : Fan H t x y w → List H.edgeSet
  | .nil => []
  | .snoc (w:=w) F e _ _ _ _ => edges F ++ [e]

@[simp] theorem verts_nil {x y : V} : (Fan.nil : Fan H t x y y).verts = [y] := rfl
@[simp] theorem verts_snoc {x y z w : V} (F : Fan H t x y z) (e : H.edgeSet)
    (hex : x ∈ (e : Sym2 V)) (hew : w ∈ (e : Sym2 V)) (hne : x ≠ w)
    (c : Fin t) :
    (Fan.snoc F e hex hew hne c).verts = F.verts ++ [w] := rfl
@[simp] theorem cs_nil {x y : V} : (Fan.nil : Fan H t x y y).cs = [] := rfl
@[simp] theorem cs_snoc {x y z w : V} (F : Fan H t x y z) (e : H.edgeSet)
    (hex : x ∈ (e : Sym2 V)) (hew : w ∈ (e : Sym2 V)) (hne : x ≠ w)
    (c : Fin t) :
    (Fan.snoc F e hex hew hne c).cs = F.cs ++ [c] := rfl
@[simp] theorem edges_nil {x y : V} : (Fan.nil : Fan H t x y y).edges = [] := rfl
@[simp] theorem edges_snoc {x y z w : V} (F : Fan H t x y z) (e : H.edgeSet)
    (hex : x ∈ (e : Sym2 V)) (hew : w ∈ (e : Sym2 V)) (hne : x ≠ w)
    (c : Fin t) :
    (Fan.snoc F e hex hew hne c).edges = F.edges ++ [e] := rfl

/-- Validity conditions for a fan: distinct vertices avoiding `x`, and distinct colours. -/
structure Valid {x y w : V} (F : Fan H t x y w) : Prop where
  nodup : F.verts.Nodup
  xnot : x ∉ F.verts
  csnodup : F.cs.Nodup

/-- Colouring conditions for a fan: each recorded edge has its recorded colour, and that
colour is free at the preceding vertex. -/
def Coloring (b : V → ℕ) (φ : H.edgeSet → Fin t) {x y w : V} : Fan H t x y w → Prop
  | .nil => True
  | .snoc (z:=z) F e _ _ _ c => Coloring b φ F ∧ φ e = c ∧ Free (b:=b) φ z c

@[simp] theorem coloring_nil {φ : H.edgeSet → Fin t} {x y : V} :
    (Fan.nil : Fan H t x y y).Coloring b φ := by trivial
@[simp] theorem coloring_snoc {φ : H.edgeSet → Fin t} {x y z w : V} {F : Fan H t x y z} {e : H.edgeSet}
    {hex : x ∈ (e : Sym2 V)} {hew : w ∈ (e : Sym2 V)} {hne : x ≠ w}
    {c : Fin t} :
    (Fan.snoc F e hex hew hne c).Coloring b φ ↔
      F.Coloring b φ ∧ φ e = c ∧ Free (b:=b) φ z c := Iff.rfl

/-- Fullness of all colours of a valid fan at `x`; kept separate from `Valid`. -/
def AllFull (b : V → ℕ) (φ : H.edgeSet → Fin t) {x y w : V} (F : Fan H t x y w) : Prop :=
  ∀ c ∈ F.cs, Full (b:=b) φ x c

theorem verts_length {x y w : V} (F : Fan H t x y w) : F.verts.length = F.cs.length + 1 := by
  induction F with
  | nil => rfl
  | snoc F e hex hew hne c ih => simp [ih]

theorem start_mem_verts {x y w : V} (F : Fan H t x y w) : y ∈ F.verts := by
  induction F with
  | nil => simp
  | snoc F e hex hew hne c ih => simp [ih]

theorem end_mem_verts {x y w : V} (F : Fan H t x y w) : w ∈ F.verts := by
  induction F with
  | nil => simp
  | snoc F e hex hew hne c ih => simp

theorem edges_length {x y w : V} (F : Fan H t x y w) : F.edges.length = F.cs.length := by
  induction F with
  | nil => rfl
  | snoc F e hex hew hne c ih => simp [ih]

theorem Valid.front {x y z w : V} {F : Fan H t x y z} {e : H.edgeSet}
    {hex : x ∈ (e : Sym2 V)} {hew : w ∈ (e : Sym2 V)} {hne : x ≠ w}
    {c : Fin t}
    (h : (Fan.snoc F e hex hew hne c).Valid) : F.Valid := by
  refine ⟨?_, ?_, ?_⟩
  · exact (List.nodup_append.mp h.nodup).1
  · intro hx; exact h.xnot (List.mem_append_left _ hx)
  · exact (List.nodup_append.mp h.csnodup).1

theorem Coloring.front {φ : H.edgeSet → Fin t} {x y z w : V} {F : Fan H t x y z} {e : H.edgeSet}
    {hex : x ∈ (e : Sym2 V)} {hew : w ∈ (e : Sym2 V)} {hne : x ≠ w}
    {c : Fin t}
    (h : (Fan.snoc F e hex hew hne c).Coloring b φ) : F.Coloring b φ := h.1

theorem AllFull.front {φ : H.edgeSet → Fin t} {x y z w : V} {F : Fan H t x y z} {e : H.edgeSet}
    {hex : x ∈ (e : Sym2 V)} {hew : w ∈ (e : Sym2 V)} {hne : x ≠ w}
    {c : Fin t}
    (h : (Fan.snoc F e hex hew hne c).AllFull b φ) : F.AllFull b φ := by
  intro d hd; exact h d (List.mem_append_left _ hd)

/-- Recolouring an edge disjoint from all fan vertices preserves the colouring predicate. -/
theorem Coloring.recolor_of_disjoint {φ : H.edgeSet → Fin t} {x y w : V} {F : Fan H t x y w}
    (hC : F.Coloring b φ) {e0 : H.edgeSet} {f : Fin t}
    (he : ∀ v ∈ F.verts, v ∉ (e0 : Sym2 V)) :
    F.Coloring b (recolor e0 f φ) := by
  induction F with
  | nil => trivial
  | snoc F e hex hew hne c ih =>
      rename_i z w
      rcases hC with ⟨hP, hec, hc⟩
      have heP : ∀ v ∈ F.verts, v ∉ (e0 : Sym2 V) := by
        intro v hv; exact he v (List.mem_append_left _ hv)
      refine ⟨ih hP heP, ?_, ?_⟩
      · have hne' : e ≠ e0 := by
          intro h
          have hwmem : w ∈ (e0 : Sym2 V) := by simpa [h] using hew
          exact he w (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hwmem
        rw [recolor_apply_ne hne']
        exact hec
      · have hznot : z ∉ (e0 : Sym2 V) := he z (List.mem_append_left _ (end_mem_verts F))
        unfold Free at hc ⊢
        rw [colCount_recolor_of_not_mem hznot]
        exact hc

/-- The position of a fan edge inside a fan: `FanEdge F e u w` says that `e` is one of the
edges of `F`, that `u` is the fan vertex immediately preceding it, and that `w` is its
other endpoint. -/
inductive FanEdge {x y : V} : {z : V} → Fan H t x y z → H.edgeSet → V → V → Prop
  | here {z w : V} {e : H.edgeSet} {hex : x ∈ (e : Sym2 V)} {hew : w ∈ (e : Sym2 V)}
      {hne : x ≠ w} {c : Fin t} {P : Fan H t x y z} :
      FanEdge (Fan.snoc P e hex hew hne c) e z w
  | there {z w w' u : V} {e e' : H.edgeSet} {hex' : x ∈ (e' : Sym2 V)} {hew' : w' ∈ (e' : Sym2 V)}
      {hne' : x ≠ w'} {c' : Fin t} {P : Fan H t x y z} :
      FanEdge P e u w → FanEdge (Fan.snoc P e' hex' hew' hne' c') e u w

/-- The colour of a fan edge is one of the fan colours. -/
theorem FanEdge.color_mem_cs {x y z u w : V} {F : Fan H t x y z} {e : H.edgeSet}
    (hFE : FanEdge F e u w) {φ : H.edgeSet → Fin t} (hC : F.Coloring b φ) : φ e ∈ F.cs := by
  induction hFE with
  | here =>
      rcases hC with ⟨hP, hec, hc⟩
      rw [hec]
      simp
  | there hFE ih =>
      rcases hC with ⟨hP, hec, hc⟩
      exact List.mem_append_left _ (ih hP)

/-- The vertex preceding a fan edge is free in its colour. -/
theorem FanEdge.free_preceding {x y z u w : V} {F : Fan H t x y z} {e : H.edgeSet}
    (hFE : FanEdge F e u w) {φ : H.edgeSet → Fin t} (hC : F.Coloring b φ)
    {c : Fin t} (hcol : φ e = c) : Free (b:=b) φ u c := by
  induction hFE with
  | here =>
      rcases hC with ⟨hP, hec, hc⟩
      have hfc : _ = c := hec.symm.trans hcol
      rwa [hfc] at hc
  | there hFE ih =>
      rcases hC with ⟨hP, hec, hc⟩
      exact ih hP hcol

/-- The vertex preceding a fan edge is one of the fan vertices. -/
theorem FanEdge.mem_verts {x y z u w : V} {F : Fan H t x y z} {e : H.edgeSet}
    (hFE : FanEdge F e u w) : u ∈ F.verts := by
  induction hFE with
  | here => exact List.mem_append_left _ (end_mem_verts _)
  | there hFE ih => exact List.mem_append_left _ ih

/-- The vertex preceding a fan edge is not the final vertex of a valid fan. -/
theorem FanEdge.ne_end {x y z u w : V} {F : Fan H t x y z} {e : H.edgeSet}
    (hFE : FanEdge F e u w) (hV : F.Valid) : u ≠ z := by
  induction hFE with
  | here =>
      rename_i z' w' e hex hew hne c' P
      intro h
      have hnd := (List.nodup_append.mp hV.nodup).2.2
      exact hnd z' (end_mem_verts P) w' (List.mem_singleton.mpr rfl) h
  | there hFE ih =>
      rename_i z' w' w'' u' e e' hex' hew' hne' c' P
      intro h
      have hnd := (List.nodup_append.mp hV.nodup).2.2
      exact hnd u' hFE.mem_verts w'' (List.mem_singleton.mpr rfl) h

/-- A fan edge contains its two endpoints. -/
theorem FanEdge.mem_edge {x y z u w : V} {F : Fan H t x y z} {e : H.edgeSet}
    (hFE : FanEdge F e u w) : x ∈ (e : Sym2 V) ∧ w ∈ (e : Sym2 V) := by
  induction hFE with
  | here =>
      rename_i z' w' e hex hew hne c' P
      exact ⟨hex, hew⟩
  | there hFE ih => exact ih

/-- The other endpoint of a fan edge is distinct from `x`. -/
theorem FanEdge.ne_center {x y z u w : V} {F : Fan H t x y z} {e : H.edgeSet}
    (hFE : FanEdge F e u w) (hV : F.Valid) : x ≠ w := by
  induction hFE with
  | here =>
      rename_i z' w' e hex hew hne c' P
      exact hne
  | there hFE ih => exact ih hV.front

/-- A fan edge determines a front fan ending at its preceding vertex.  The front inherits
validity, colouring and fullness; its colours are contained in the fan's colours; and if the
edge has colour `c`, then `c` is not a colour of the front. -/
theorem FanEdge.exists_front {x y z u w : V} {F : Fan H t x y z} {e : H.edgeSet}
    (hFE : FanEdge F e u w) {φ : H.edgeSet → Fin t}
    (hV : F.Valid) (hC : F.Coloring b φ) (hAF : F.AllFull b φ) {c : Fin t} (hcol : φ e = c) :
    ∃ P : Fan H t x y u, P.Valid ∧ P.Coloring b φ ∧ P.AllFull b φ ∧
      (∀ f ∈ P.cs, f ∈ F.cs) ∧ c ∉ P.cs := by
  induction hFE with
  | here =>
      rename_i z' w' e hex hew hne c' P
      rcases hC with ⟨hP, hec, hc⟩
      refine ⟨P, hV.front, hP, hAF.front, ?_, ?_⟩
      · intro f hf
        exact List.mem_append_left _ hf
      · have hfc : c' = c := hec.symm.trans hcol
        intro hmem
        have hnd := (List.nodup_append.mp hV.csnodup).2.2
        have hne'' : c ≠ c' := hnd c hmem c' (List.mem_singleton.mpr rfl)
        exact hne'' hfc.symm
  | there hFE ih =>
      rename_i z' w' w'' u' e e' hex' hew' hne' c' P
      obtain ⟨P', hP'V, hP'C, hP'A, hsub, hnot⟩ := ih hV.front hC.front hAF.front hcol
      refine ⟨P', hP'V, hP'C, hP'A, ?_, hnot⟩
      intro f hf
      exact List.mem_append_left _ (hsub f hf)

/-- Every fan colour occurs as the colour of a fan edge. -/
theorem exists_fanEdge_of_mem_cs {x y z : V} {F : Fan H t x y z} {φ : H.edgeSet → Fin t}
    (hC : F.Coloring b φ) {c : Fin t} (hc : c ∈ F.cs) :
    ∃ u w e, FanEdge F e u w ∧ φ e = c := by
  induction F with
  | nil => simp at hc
  | snoc F e hex hew hne c' ih =>
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨u, w, e0, hFE, hcol⟩ := ih hC.front hc
        exact ⟨u, w, e0, FanEdge.there hFE, hcol⟩
      · simp only [List.mem_singleton] at hc
        subst c'
        exact ⟨_, _, e, FanEdge.here, hC.2.1⟩

/-- A terminal fan: a valid coloured fan whose colours are all full at `x`,
ending at a vertex where some fan colour is free. -/
def Terminal (b : V → ℕ) (φ : H.edgeSet → Fin t) (x y : V) : Prop :=
  ∃ z, ∃ F : Fan H t x y z, F.Valid ∧ F.Coloring b φ ∧ F.AllFull b φ ∧
    ∃ c, c ∈ F.cs ∧ Free (b:=b) φ z c ∧ Full (b:=b) φ x c

/-- If every colour of a fan is full at `x`, a colour free at `x` is not in the fan. -/
theorem not_mem_cs_of_free_x {x z : V} {F : Fan H t x y z} {φ : H.edgeSet → Fin t}
    (hAF : F.AllFull b φ) {c : Fin t} (hcx : Free (b:=b) φ x c) : c ∉ F.cs := by
  intro h
  have hf := hAF c h
  unfold Full at hf
  unfold Free at hcx
  omega

/-- If a fan has as many colours as there are available, every colour is in it. -/
theorem mem_cs_of_length_eq {x y z : V} {F : Fan H t x y z}
    (hV : F.Valid) (hlen : F.cs.length = t) (c : Fin t) : c ∈ F.cs := by
  by_contra hnot
  have h := (List.nodup_cons.mpr ⟨hnot, hV.csnodup⟩).length_le_card
  rw [List.length_cons, hlen, Fintype.card_fin] at h
  omega

/-- The edge from `x` to a noninitial fan vertex is one of the fan edges; hence its colour
is one of the fan colours. -/
theorem color_mem_cs_of_mem_verts_of_ne {x y z u : V} (F : Fan H t x y z)
    (hV : F.Valid) {φ : H.edgeSet → Fin t} (hC : F.Coloring b φ) {e : H.edgeSet}
    (hex : x ∈ (e : Sym2 V)) (heu : u ∈ (e : Sym2 V)) (hne : x ≠ u)
    (hu : u ∈ F.verts) (huy : u ≠ y) : φ e ∈ F.cs := by
  induction F with
  | nil => simp at hu; exact absurd hu huy
  | snoc F e' hex' heu' hne' c ih =>
      rename_i z' w'
      rcases List.mem_append.mp hu with hu | hu
      · exact List.mem_append_left _ (ih hV.front hC.front hu)
      · simp only [List.mem_singleton] at hu
        subst u
        have heq : e = e' := edge_eq_of_mem hne hex heu hex' heu'
        rcases hC with ⟨hP, hec, hc⟩
        rw [heq, hec]
        simp

/-- Rotating a fan: if `f` is free at `x` and at the end `z` of a valid coloured fan from `y`,
then some bounded recolouring makes a colour free at both `x` and `y`. -/
theorem rotate_fan {y z : V} (F : Fan H t x y z) :
    F.Valid → ∀ {φ : H.edgeSet → Fin t}, Bounded (b:=b) φ → F.Coloring b φ →
      ∀ {f : Fin t}, f ∉ F.cs → Free (b:=b) φ x f → Free (b:=b) φ z f → ExtColorable H t b x y := by
  induction F with
  | nil =>
      intro hV φ hb hC f hf hfx hfz
      exact ⟨φ, hb, f, hfx, hfz⟩
  | snoc F e hex hew hne c ih =>
      rename_i z w
      intro hV φ hb hC f hf hfx hfz
      rcases hC with ⟨hP, hec, hc⟩
      have hfc : f ≠ c := by
        intro h
        apply hf
        simp [h]
      have hfe : f ≠ φ e := by rw [hec]; exact hfc
      have hcP : c ∉ F.cs := by
        intro hc0
        exact (List.nodup_append.mp hV.csnodup).2.2 c hc0 c (List.mem_singleton.mpr rfl) rfl
      have heP : ∀ v ∈ F.verts, v ∉ (e : Sym2 V) := by
        intro v hv hve
        have hvx : v ≠ x := by
          intro h
          exact hV.xnot (List.mem_append_left _ (h ▸ hv))
        have hvw : v ≠ w := by
          intro h
          exact (List.nodup_append.mp hV.nodup).2.2 v hv w (List.mem_singleton.mpr rfl) h
        rcases (mem_edge_iff hex hew hne).mp hve with h | h
        · exact hvx h
        · exact hvw h
      let ψ := recolor e f φ
      have hbψ : Bounded (b:=b) ψ := bounded_recolor hb hfx hfz hfe hex hew hne
      have hCψ : F.Coloring b ψ := Coloring.recolor_of_disjoint hP heP
      have hposx : 0 < b x := lt_of_le_of_lt (Nat.zero_le _) hfx
      have hcx : Free (b:=b) ψ x c := by
        have h := free_recolor_old hb hfe hex hposx
        rwa [hec] at h
      have hznot : z ∉ (e : Sym2 V) := heP z (end_mem_verts F)
      have hcz : Free (b:=b) ψ z c := by
        unfold Free at hc ⊢
        rw [colCount_recolor_of_not_mem hznot]
        exact hc
      exact ih hV.front hbψ hCψ hcP hcx hcz

/-- Growing a fan.  Starting from any valid coloured all-full fan whose length plus `n`
is the number of colours, either we can rotate to a desired colouring, or we reach a
terminal fan. -/
theorem fan_build {x y : V} {φ : H.edgeSet → Fin t}
    (hfree : ∀ v, ∃ c, Free (b:=b) φ v c) (hxy : ¬ H.Adj x y) (hb : Bounded (b:=b) φ)
    {n : ℕ} {z : V} (F : Fan H t x y z) (hV : F.Valid) (hC : F.Coloring b φ)
    (hAF : F.AllFull b φ) (hfuel : F.cs.length + n = t) :
    ExtColorable H t b x y ∨ Terminal b φ x y := by
  induction n generalizing z F with
  | zero =>
      have hlen : F.cs.length = t := by simpa using hfuel
      obtain ⟨c, hcfree⟩ := hfree z
      by_cases hcx : Free (b:=b) φ x c
      · exact Or.inl (rotate_fan F hV hb hC (not_mem_cs_of_free_x hAF hcx) hcx hcfree)
      · have hfull : Full (b:=b) φ x c := by
          unfold Full
          exact le_antisymm (hb x c) (Nat.le_of_not_lt hcx)
        exact Or.inr ⟨z, F, hV, hC, hAF, c, mem_cs_of_length_eq hV hlen c, hcfree, hfull⟩
  | succ n ih =>
      obtain ⟨c, hcfree⟩ := hfree z
      by_cases hcx : Free (b:=b) φ x c
      · exact Or.inl (rotate_fan F hV hb hC (not_mem_cs_of_free_x hAF hcx) hcx hcfree)
      · have hfull : Full (b:=b) φ x c := by
          unfold Full
          exact le_antisymm (hb x c) (Nat.le_of_not_lt hcx)
        by_cases hmem : c ∈ F.cs
        · exact Or.inr ⟨z, F, hV, hC, hAF, c, hmem, hcfree, hfull⟩
        · have hxpos : 0 < b x := by
            obtain ⟨d, hd⟩ := hfree x
            unfold Free at hd
            exact lt_of_le_of_lt (Nat.zero_le _) hd
          have hcard : (Finset.univ.filter (fun e : H.edgeSet => x ∈ (e : Sym2 V) ∧ φ e = c)).card = b x := by
            exact hfull
          have hne' : (Finset.univ.filter (fun e : H.edgeSet => x ∈ (e : Sym2 V) ∧ φ e = c)).Nonempty := by
            apply Finset.card_pos.mp
            rw [hcard]
            exact hxpos
          obtain ⟨e, he⟩ := hne'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          obtain ⟨hxe, hcol⟩ := he
          obtain ⟨w, hw, hne_xw⟩ := exists_other_mem hxe
          have hwnot : w ∉ F.verts := by
            intro hwmem
            by_cases hwy : w = y
            · subst w
              exact hxy (adj_of_mem_edge hxe hw hne_xw)
            · have hcm := color_mem_cs_of_mem_verts_of_ne F hV hC hxe hw hne_xw hwmem hwy
              rw [hcol] at hcm
              exact hmem hcm
          let F' := Fan.snoc F e hxe hw hne_xw c
          have hV' : F'.Valid := by
            refine ⟨?_, ?_, ?_⟩
            · rw [verts_snoc]
              apply List.nodup_append.mpr
              refine ⟨hV.nodup, by simp, ?_⟩
              intro v hv v' hv'
              simp only [List.mem_singleton] at hv'
              subst v'
              intro h
              exact hwnot (h ▸ hv)
            · intro hx
              rw [verts_snoc] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hV.xnot hx
              · simp only [List.mem_singleton] at hx
                exact hne_xw hx
            · rw [cs_snoc]
              apply List.nodup_append.mpr
              refine ⟨hV.csnodup, by simp, ?_⟩
              intro v hv v' hv'
              simp only [List.mem_singleton] at hv'
              subst v'
              intro h
              exact hmem (h ▸ hv)
          have hC' : F'.Coloring b φ := ⟨hC, hcol, hcfree⟩
          have hAF' : F'.AllFull b φ := by
            intro d hd
            rw [cs_snoc] at hd
            rcases List.mem_append.mp hd with hd | hd
            · exact hAF d hd
            · simp only [List.mem_singleton] at hd
              subst d
              exact hfull
          have hfuel' : F'.cs.length + n = t := by
            rw [cs_snoc, List.length_append, List.length_singleton]
            omega
          exact ih F' hV' hC' hAF' hfuel'


end Fan

/-- The colour expected next on an alternating `c`/`d` trail: `true` expects `d`, `false` expects `c`. -/
def colOf (c d : Fin t) : Bool → Fin t
  | true => d
  | false => c

/-- An alternating trail from `s`, initially expecting `d`.  The Boolean is the next expected colour. -/
inductive Trail (φ : H.edgeSet → Fin t) (c d : Fin t) (s : V) : V → Bool → Finset H.edgeSet → Prop
  | nil : Trail φ c d s s true ∅
  | snoc {w w' next F e} : Trail φ c d s w next F → e ∉ F →
      w ∈ (e : Sym2 V) → w' ∈ (e : Sym2 V) → w ≠ w' → φ e = colOf c d next →
      Trail φ c d s w' (!next) (insert e F)

namespace Trail

/-- Every edge of an alternating `c`/`d` trail has colour `c` or `d`. -/
theorem color_mem {φ : H.edgeSet → Fin t} {c d : Fin t} {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) : ∀ e ∈ F, φ e = c ∨ φ e = d := by
  induction P with
  | nil => intro e he; simp at he
  | snoc P hF hw hw' hne hcol ih =>
      rename_i w w' next F e
      intro e' he'
      rw [Finset.mem_insert] at he'
      rcases he' with rfl | he'
      · cases next <;> simp [colOf, hcol]
      · exact ih e' he'

/-- A trail is maximal inside `A` if no edge of `A` outside it can be appended at its end. -/
def Maximal {φ : H.edgeSet → Fin t} {c d : Fin t} {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (A : Finset H.edgeSet) (_P : Trail φ c d s w next F) : Prop :=
  ∀ e ∈ A, e ∉ F → w ∈ (e : Sym2 V) → φ e ≠ colOf c d next

/-- The signed imbalance of trail edges at `v`: number of `c`-edges minus number of `d`-edges. -/
def imbalance (φ : H.edgeSet → Fin t) (c d : Fin t) (F : Finset H.edgeSet) (v : V) : ℤ :=
  ((F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c)).card : ℤ) -
    ((F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = d)).card : ℤ)

/-- Appending one alternating edge changes the imbalance only at its two endpoints. -/
theorem imbalance_insert {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d)
    {w w' : V} {next : Bool} {F : Finset H.edgeSet} {e : H.edgeSet}
    (hw : w ∈ (e : Sym2 V)) (hw' : w' ∈ (e : Sym2 V)) (hne : w ≠ w')
    (hnot : e ∉ F) (hcol : φ e = colOf c d next) (v : V) :
    imbalance φ c d (insert e F) v = imbalance φ c d F v +
      (if v = w then (if next then -1 else 1) else 0) +
      (if v = w' then (if next then -1 else 1) else 0) := by
  have hnotc : e ∉ F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c) :=
    fun h => hnot (Finset.mem_filter.mp h).1
  have hnotd : e ∉ F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = d) :=
    fun h => hnot (Finset.mem_filter.mp h).1
  have hmem := mem_edge_iff hw hw' hne (v:=v)
  cases next with
  | true =>
      have hcold : φ e = d := by simpa [colOf] using hcol
      have hpc : ¬ (v ∈ (e : Sym2 V) ∧ φ e = c) := by
        intro h; exact hcd (h.2.symm.trans hcold)
      have hfc : (insert e F).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c) =
          F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c) := by
        rw [Finset.filter_insert]; simp [hpc]
      by_cases hve : v ∈ (e : Sym2 V)
      · rcases hmem.mp hve with hvw | hvw'
        · subst v
          have hpd : w ∈ (e : Sym2 V) ∧ φ e = d := ⟨hw, hcold⟩
          have hfd : (insert e F).filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = d) =
              insert e (F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = d)) := by
            rw [Finset.filter_insert]; simp [hpd]
          have hfcw : (insert e F).filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = c) =
              F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = c) := by
            rw [Finset.filter_insert]; simp [hpc]
          have hnotdw : e ∉ F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = d) :=
            fun h => hnot (Finset.mem_filter.mp h).1
          unfold imbalance
          rw [hfcw, hfd, Finset.card_insert_of_notMem hnotdw]
          simp [hne]
          push_cast
          ring
        · subst v
          have hpd : w' ∈ (e : Sym2 V) ∧ φ e = d := ⟨hw', hcold⟩
          have hfd : (insert e F).filter (fun e : H.edgeSet => w' ∈ (e : Sym2 V) ∧ φ e = d) =
              insert e (F.filter (fun e : H.edgeSet => w' ∈ (e : Sym2 V) ∧ φ e = d)) := by
            rw [Finset.filter_insert]; simp [hpd]
          have hfcw : (insert e F).filter (fun e : H.edgeSet => w' ∈ (e : Sym2 V) ∧ φ e = c) =
              F.filter (fun e : H.edgeSet => w' ∈ (e : Sym2 V) ∧ φ e = c) := by
            rw [Finset.filter_insert]; simp [hpc]
          have hnotdw : e ∉ F.filter (fun e : H.edgeSet => w' ∈ (e : Sym2 V) ∧ φ e = d) :=
            fun h => hnot (Finset.mem_filter.mp h).1
          unfold imbalance
          rw [hfcw, hfd, Finset.card_insert_of_notMem hnotdw]
          simp [hne, Ne.symm hne]
          push_cast
          ring
      · have hpd : ¬ (v ∈ (e : Sym2 V) ∧ φ e = d) := fun h => hve h.1
        have hfd : (insert e F).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = d) =
            F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = d) := by
          rw [Finset.filter_insert]; simp [hpd]
        unfold imbalance
        rw [hfc, hfd]
        have hvw : v ≠ w := fun h => hve (h ▸ hw)
        have hvw' : v ≠ w' := fun h => hve (h ▸ hw')
        simp [hvw, hvw']
  | false =>
      have hcolc : φ e = c := by simpa [colOf] using hcol
      have hpd : ¬ (v ∈ (e : Sym2 V) ∧ φ e = d) := by
        intro h; exact hcd (hcolc.symm.trans h.2)
      have hfd : (insert e F).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = d) =
          F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = d) := by
        rw [Finset.filter_insert]; simp [hpd]
      by_cases hve : v ∈ (e : Sym2 V)
      · rcases hmem.mp hve with hvw | hvw'
        · subst v
          have hpc : w ∈ (e : Sym2 V) ∧ φ e = c := ⟨hw, hcolc⟩
          have hfc : (insert e F).filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = c) =
              insert e (F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = c)) := by
            rw [Finset.filter_insert]; simp [hpc]
          have hfdw : (insert e F).filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = d) =
              F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = d) := by
            rw [Finset.filter_insert]; simp [hpd]
          have hnotcw : e ∉ F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = c) :=
            fun h => hnot (Finset.mem_filter.mp h).1
          unfold imbalance
          rw [hfc, hfdw, Finset.card_insert_of_notMem hnotcw]
          simp [hne]
          push_cast
          ring
        · subst v
          have hpc : w' ∈ (e : Sym2 V) ∧ φ e = c := ⟨hw', hcolc⟩
          have hfc : (insert e F).filter (fun e : H.edgeSet => w' ∈ (e : Sym2 V) ∧ φ e = c) =
              insert e (F.filter (fun e : H.edgeSet => w' ∈ (e : Sym2 V) ∧ φ e = c)) := by
            rw [Finset.filter_insert]; simp [hpc]
          have hfdw : (insert e F).filter (fun e : H.edgeSet => w' ∈ (e : Sym2 V) ∧ φ e = d) =
              F.filter (fun e : H.edgeSet => w' ∈ (e : Sym2 V) ∧ φ e = d) := by
            rw [Finset.filter_insert]; simp [hpd]
          have hnotcw : e ∉ F.filter (fun e : H.edgeSet => w' ∈ (e : Sym2 V) ∧ φ e = c) :=
            fun h => hnot (Finset.mem_filter.mp h).1
          unfold imbalance
          rw [hfc, hfdw, Finset.card_insert_of_notMem hnotcw]
          simp [hne, Ne.symm hne]
          push_cast
          ring
      · have hpc : ¬ (v ∈ (e : Sym2 V) ∧ φ e = c) := fun h => hve h.1
        have hfc : (insert e F).filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c) =
            F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c) := by
          rw [Finset.filter_insert]; simp [hpc]
        unfold imbalance
        rw [hfc, hfd]
        have hvw : v ≠ w := fun h => hve (h ▸ hw)
        have hvw' : v ≠ w' := fun h => hve (h ▸ hw')
        simp [hvw, hvw']

/-- Trail imbalance theorem: internal vertices are balanced; the start has imbalance `-1`
(the first edge is `d`); the end has imbalance `+1` if the last edge is `c`, `-1` if it is `d`. -/
theorem imbalance_eq {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) (hF : F.Nonempty) (v : V) :
    imbalance φ c d F v =
      (if v = s then -1 else 0) + (if v = w then (if next then 1 else -1) else 0) := by
  induction P generalizing v with
  | nil => simp at hF
  | snoc P hnot hw hw' hne hcol ih =>
      rename_i w w' next F e
      have hadd := imbalance_insert hcd hw hw' hne hnot hcol v
      by_cases hFempty : F = ∅
      · cases P with
        | nil =>
            have himb0 : imbalance φ c d (∅ : Finset H.edgeSet) v = 0 := by
              unfold imbalance; simp
            rw [hadd, himb0]
            clear hadd himb0
            split_ifs <;> simp_all [hne]
        | snoc P0 hnot0 hw0 hw0' hne0 hcol0 =>
            simp at hFempty
      · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFempty
        have ihw := ih hFne v
        rw [hadd, ihw]
        cases next <;> clear hadd ihw <;> split_ifs <;> simp_all [hne]

/-- Every trail can be extended to a trail maximal inside a finite edge set `A`. -/
theorem exists_maximal {φ : H.edgeSet → Fin t} {c d : Fin t} {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (A : Finset H.edgeSet) (P : Trail φ c d s w next F) (hFA : F ⊆ A) :
    ∃ w' next' F', ∃ Q : Trail φ c d s w' next' F',
      F ⊆ F' ∧ F' ⊆ A ∧ Q.Maximal A := by
  generalize hcard : A.card - F.card = n
  revert hcard hFA
  induction n generalizing w next F with
  | zero =>
      intro hFA hcard
      refine ⟨w, next, F, P, le_rfl, hFA, ?_⟩
      intro e heA heF hew hcol
      have hcardF : F.card = A.card := by
        have := Nat.sub_eq_zero_iff_le.mp hcard
        exact le_antisymm (Finset.card_le_card hFA) this
      have hFeq : F = A := Finset.eq_of_subset_of_card_le hFA (le_of_eq hcardF.symm)
      exact heF (hFeq.symm ▸ heA)
  | succ n ih =>
      intro hFA hcard
      by_cases hmax : P.Maximal A
      · exact ⟨w, next, F, P, le_rfl, hFA, hmax⟩
      · unfold Maximal at hmax
        push_neg at hmax
        obtain ⟨e, heA, heF, hew, hcol⟩ := hmax
        obtain ⟨w', hw', hne⟩ := exists_other_mem hew
        let Q := Trail.snoc P heF hew hw' hne hcol
        have hsub : insert e F ⊆ A := Finset.insert_subset heA hFA
        have hcard' : A.card - (insert e F).card = n := by
          rw [Finset.card_insert_of_notMem heF]
          omega
        obtain ⟨w'', next'', F'', Q', hFF', hF'A, hmax'⟩ := ih Q hsub hcard'
        exact ⟨w'', next'', F'', Q', (Finset.subset_insert e F).trans hFF', hF'A, hmax'⟩

/-- Swap colours `c` and `d` on a finite set of edges. -/
def swap (c d : Fin t) (F : Finset H.edgeSet) (φ : H.edgeSet → Fin t) : H.edgeSet → Fin t :=
  fun e => if e ∈ F then (if φ e = c then d else if φ e = d then c else φ e) else φ e

theorem swap_of_not_mem {c d : Fin t} {F : Finset H.edgeSet} {φ : H.edgeSet → Fin t}
    {e : H.edgeSet} (he : e ∉ F) : swap c d F φ e = φ e := by simp [swap, he]

theorem swap_filter_c {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) (v : V) :
    F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ swap c d F φ e = c) =
      F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = d) := by
  ext e
  by_cases he : e ∈ F
  · have hcol := P.color_mem e he
    rcases hcol with hc | hd
    · have hcd' : d ≠ c := fun h => hcd h.symm
      have hψ : swap c d F φ e = d := by simp [swap, he, hc]
      simp [he, hψ, hc, hcd', hcd]
    · have hcd' : d ≠ c := fun h => hcd h.symm
      have hψ : swap c d F φ e = c := by simp [swap, he, hd, hcd']
      simp [he, hψ, hd, hcd]
  · simp [he]

theorem swap_filter_d {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) (v : V) :
    F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ swap c d F φ e = d) =
      F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c) := by
  ext e
  by_cases he : e ∈ F
  · have hcol := P.color_mem e he
    rcases hcol with hc | hd
    · have hcd' : d ≠ c := fun h => hcd h.symm
      have hψ : swap c d F φ e = d := by simp [swap, he, hc]
      simp [he, hψ, hc, hcd]
    · have hcd' : d ≠ c := fun h => hcd h.symm
      have hψ : swap c d F φ e = c := by simp [swap, he, hd, hcd']
      simp [he, hψ, hd, hcd', hcd]
  · simp [he]

theorem swap_filter_of_ne {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) {q : Fin t} (hqc : q ≠ c) (hqd : q ≠ d) (v : V) :
    F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ swap c d F φ e = q) =
      F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = q) := by
  ext e
  by_cases he : e ∈ F
  · have hcol := P.color_mem e he
    rcases hcol with hc | hd
    · have h1 : d ≠ q := fun h => hqd h.symm
      have h2 : c ≠ q := fun h => hqc h.symm
      have hψ : swap c d F φ e = d := by simp [swap, he, hc]
      simp [he, hψ, hc, hqc, h1, h2]
    · have h1 : c ≠ q := fun h => hqc h.symm
      have h2 : d ≠ q := fun h => hqd h.symm
      have hcd' : d ≠ c := fun h => hcd h.symm
      have hψ : swap c d F φ e = c := by simp [swap, he, hd, hcd']
      simp [he, hψ, hd, hqd, h1, h2]
  · simp [he]

/-- Count of `c` after swapping equals old count minus trail imbalance. -/
theorem colCount_swap_c {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) (v : V) :
    (colCount (swap c d F φ) v c : ℤ) = colCount φ v c - imbalance φ c d F v := by
  have hout : ∀ e ∉ F, φ e = swap c d F φ e := fun e he => (swap_of_not_mem he).symm
  rw [colCount_delta F φ (swap c d F φ) hout v c]
  rw [swap_filter_c hcd P v]
  have hsub : (F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = c)).card ≤
      colCount φ v c := by
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    exact Finset.subset_univ F
  unfold imbalance
  push_cast [Nat.cast_sub hsub]
  ring

/-- Count of `d` after swapping equals old count plus trail imbalance. -/
theorem colCount_swap_d {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) (v : V) :
    (colCount (swap c d F φ) v d : ℤ) = colCount φ v d + imbalance φ c d F v := by
  have hout : ∀ e ∉ F, φ e = swap c d F φ e := fun e he => (swap_of_not_mem he).symm
  rw [colCount_delta F φ (swap c d F φ) hout v d]
  rw [swap_filter_d hcd P v]
  have hsub : (F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = d)).card ≤
      colCount φ v d := by
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    exact Finset.subset_univ F
  unfold imbalance
  push_cast [Nat.cast_sub hsub]
  ring

/-- If a trail is maximal in `univ`, every edge at its end of the next expected colour is already in it. -/
theorem filter_univ_eq_filter_of_maximal {φ : H.edgeSet → Fin t} {c d : Fin t} {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) (hmax : P.Maximal Finset.univ) :
    Finset.univ.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = colOf c d next) =
      F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = colOf c d next) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases heF : e ∈ F
    · exact ⟨heF, h⟩
    · exact False.elim (hmax e (Finset.mem_univ e) heF h.1 h.2)
  · intro h
    exact h.2

/-- Hence the number of edges of the next expected colour at the end equals the trail count. -/
theorem colCount_eq_filter_of_maximal {φ : H.edgeSet → Fin t} {c d : Fin t} {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) (hmax : P.Maximal Finset.univ) :
    colCount φ w (colOf c d next) =
      (F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = colOf c d next)).card := by
  unfold colCount
  rw [filter_univ_eq_filter_of_maximal P hmax]

/-- At the end of a maximal noncircuit trail, the colour opposite the last edge is free. -/
theorem free_end_of_maximal {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) (hF : F.Nonempty) (hmax : P.Maximal Finset.univ)
    (hb : Bounded (b:=b) φ) (hsw : s ≠ w) :
    Free (b:=b) φ w (colOf c d next) := by
  have hbal := imbalance_eq hcd P hF w
  have hws : w ≠ s := fun h => hsw h.symm
  have hfilter := colCount_eq_filter_of_maximal P hmax
  have hcf : ((F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = c)).card : ℤ) ≤ colCount φ w c := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ F))
  have hdf : ((F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = d)).card : ℤ) ≤ colCount φ w d := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ F))
  have hCb : (colCount φ w c : ℤ) ≤ b w := by exact_mod_cast hb w c
  have hDb : (colCount φ w d : ℤ) ≤ b w := by exact_mod_cast hb w d
  cases next with
  | true =>
      have hbal' : ((F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = c)).card : ℤ) -
          ((F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = d)).card : ℤ) = 1 := by
        simpa [imbalance, hws, colOf] using hbal
      have hfilter' : (colCount φ w d : ℤ) =
          ((F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = d)).card : ℤ) := by
        exact_mod_cast hfilter
      unfold Free
      have : (colCount φ w d : ℤ) < b w := by omega
      exact_mod_cast this
  | false =>
      have hbal' : ((F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = c)).card : ℤ) -
          ((F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = d)).card : ℤ) = -1 := by
        simpa [imbalance, hws, colOf] using hbal
      have hfilter' : (colCount φ w c : ℤ) =
          ((F.filter (fun e : H.edgeSet => w ∈ (e : Sym2 V) ∧ φ e = c)).card : ℤ) := by
        exact_mod_cast hfilter
      unfold Free
      have : (colCount φ w c : ℤ) < b w := by omega
      exact_mod_cast this

/-- On a maximal circuit whose last edge is `d`, the `c`-count at the start is at most `b-2`. -/
theorem circuit_c_add_two_le {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s : V} {F : Finset H.edgeSet}
    (P : Trail φ c d s s false F) (hF : F.Nonempty) (hmax : P.Maximal Finset.univ)
    (hb : Bounded (b:=b) φ) (hfull : Full (b:=b) φ s d) :
    colCount φ s c + 2 ≤ b s := by
  have hbal := imbalance_eq hcd P hF s
  have hfilter := colCount_eq_filter_of_maximal P hmax
  have hdf : ((F.filter (fun e : H.edgeSet => s ∈ (e : Sym2 V) ∧ φ e = d)).card : ℤ) ≤ colCount φ s d := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ F))
  have hbal' : ((F.filter (fun e : H.edgeSet => s ∈ (e : Sym2 V) ∧ φ e = c)).card : ℤ) -
      ((F.filter (fun e : H.edgeSet => s ∈ (e : Sym2 V) ∧ φ e = d)).card : ℤ) = -2 := by
    simpa [imbalance] using hbal
  have hfilter' : (colCount φ s c : ℤ) =
      ((F.filter (fun e : H.edgeSet => s ∈ (e : Sym2 V) ∧ φ e = c)).card : ℤ) := by
    exact_mod_cast hfilter
  have hD : (colCount φ s d : ℤ) = b s := by exact_mod_cast hfull
  have : (colCount φ s c : ℤ) + 2 ≤ b s := by omega
  exact_mod_cast this

/-- Colours other than `c,d` are unchanged by the swap. -/
theorem colCount_swap_of_ne {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) {q : Fin t} (hqc : q ≠ c) (hqd : q ≠ d) (v : V) :
    colCount (swap c d F φ) v q = colCount φ v q := by
  have hout : ∀ e ∉ F, φ e = swap c d F φ e := fun e he => (swap_of_not_mem he).symm
  rw [colCount_delta F φ (swap c d F φ) hout v q]
  rw [swap_filter_of_ne hcd P hqc hqd v]
  have hsub : (F.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ φ e = q)).card ≤
      colCount φ v q := by
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    exact Finset.subset_univ F
  exact Nat.sub_add_cancel hsub


/-- A maximal circuit whose last edge is `c` cannot occur when `d` is full and `c` is free
at its start: maximality forces all `d`-edges into the trail, and balance then forces the
`c`-edges to fill `c` as well. -/
theorem circuit_last_c_false {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s : V} {F : Finset H.edgeSet}
    (P : Trail φ c d s s true F) (hF : F.Nonempty) (hmax : P.Maximal Finset.univ)
    (hb : Bounded (b:=b) φ) (hfull : Full (b:=b) φ s d) (hfree : Free (b:=b) φ s c) : False := by
  have hbal := imbalance_eq hcd P hF s
  have hbal' : imbalance φ c d F s = 0 := by simpa using hbal
  have hfilter := colCount_eq_filter_of_maximal P hmax
  have hf : ((F.filter (fun e : H.edgeSet => s ∈ (e : Sym2 V) ∧ φ e = d)).card : ℤ) = colCount φ s d := by
    exact_mod_cast hfilter.symm
  have hcf : ((F.filter (fun e : H.edgeSet => s ∈ (e : Sym2 V) ∧ φ e = c)).card : ℤ) ≤ colCount φ s c := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ F))
  have hD : (colCount φ s d : ℤ) = b s := by exact_mod_cast hfull
  have hC : (colCount φ s c : ℤ) < b s := by exact_mod_cast hfree
  unfold imbalance at hbal'
  omega

/-- If a maximal noncircuit trail ends at `x` and its last edge is `d`, then `c` cannot be full
at `x` while `d` is free there: maximality puts all `c`-edges in the trail, and the imbalance
`-1` would force too many `d`-edges. -/
theorem not_last_d_end_x {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s x : V} {F : Finset H.edgeSet}
    (P : Trail φ c d s x false F) (hF : F.Nonempty) (hmax : P.Maximal Finset.univ)
    (hb : Bounded (b:=b) φ) (hfreeX : Free (b:=b) φ x d) (hfullX : Full (b:=b) φ x c)
    (hsx : s ≠ x) : False := by
  have hbal := imbalance_eq hcd P hF x
  have hxs : x ≠ s := fun h => hsx h.symm
  have hbal' : imbalance φ c d F x = -1 := by simpa [hxs] using hbal
  have hfilter := colCount_eq_filter_of_maximal P hmax
  have hf : ((F.filter (fun e : H.edgeSet => x ∈ (e : Sym2 V) ∧ φ e = c)).card : ℤ) = colCount φ x c := by
    exact_mod_cast hfilter.symm
  have hdf : ((F.filter (fun e : H.edgeSet => x ∈ (e : Sym2 V) ∧ φ e = d)).card : ℤ) ≤ colCount φ x d := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ F))
  have hC : (colCount φ x c : ℤ) = b x := by exact_mod_cast hfullX
  have hD : (colCount φ x d : ℤ) < b x := by exact_mod_cast hfreeX
  unfold imbalance at hbal'
  omega

/-- After swapping a maximal trail, `d` is free at the start: the trail contributes one more
`d`-edge than `c`-edge there (two more on a circuit whose last edge is `d`). -/
theorem free_swap_d_start {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) (hF : F.Nonempty) (hmax : P.Maximal Finset.univ)
    (hb : Bounded (b:=b) φ) (hfull : Full (b:=b) φ s d) (hfree : Free (b:=b) φ s c) :
    Free (b:=b) (swap c d F φ) s d := by
  have hbal := imbalance_eq hcd P hF s
  have hD : (colCount φ s d : ℤ) = b s := by exact_mod_cast hfull
  have hbpos : 0 < b s := lt_of_le_of_lt (Nat.zero_le _) hfree
  have hswd := colCount_swap_d hcd P s
  by_cases hsw : s = w
  · subst w
    cases next with
    | true => exact False.elim (circuit_last_c_false hcd P hF hmax hb hfull hfree)
    | false =>
        have hbal' : imbalance φ c d F s = -2 := by simpa using hbal
        have hlt : (colCount (swap c d F φ) s d : ℤ) < b s := by rw [hswd, hbal']; omega
        exact_mod_cast hlt
  · have hbal' : imbalance φ c d F s = -1 := by simpa [hsw] using hbal
    have hlt : (colCount (swap c d F φ) s d : ℤ) < b s := by rw [hswd, hbal']; omega
    exact_mod_cast hlt

/-- Swapping a maximal alternating trail preserves boundedness, provided `d` is full at the
start and `c` is free there. -/
theorem bounded_swap_of_maximal {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (P : Trail φ c d s w next F) (hF : F.Nonempty) (hmax : P.Maximal Finset.univ)
    (hb : Bounded (b:=b) φ) (hfull : Full (b:=b) φ s d) (hfree : Free (b:=b) φ s c) :
    Bounded (b:=b) (swap c d F φ) := by
  intro v q
  have hC : (colCount φ v c : ℤ) ≤ b v := by exact_mod_cast hb v c
  have hD : (colCount φ v d : ℤ) ≤ b v := by exact_mod_cast hb v d
  have hfreeC : (colCount φ s c : ℤ) < b s := by exact_mod_cast hfree
  have hboundC : (colCount (swap c d F φ) v c : ℤ) ≤ b v := by
    have hbal := imbalance_eq hcd P hF v
    by_cases hsw : s = w
    · subst w
      by_cases hvs : v = s
      · subst v
        cases next with
        | true =>
            have hbal' : imbalance φ c d F s = 0 := by simpa using hbal
            rw [colCount_swap_c hcd P s, hbal']
            exact hC
        | false =>
            have hbal' : imbalance φ c d F s = -2 := by simpa using hbal
            rw [colCount_swap_c hcd P s, hbal']
            have hle := circuit_c_add_two_le hcd P hF hmax hb hfull
            have hle' : (colCount φ s c : ℤ) + 2 ≤ b s := by exact_mod_cast hle
            omega
      · have hbal' : imbalance φ c d F v = 0 := by simpa [hvs] using hbal
        rw [colCount_swap_c hcd P v, hbal']
        exact hC
    · by_cases hvs : v = s
      · subst v
        have hbal' : imbalance φ c d F s = -1 := by simpa [hsw] using hbal
        rw [colCount_swap_c hcd P s, hbal']
        omega
      · by_cases hvw : v = w
        · subst v
          have hend := free_end_of_maximal hcd P hF hmax hb hsw
          have hws : w ≠ s := fun h => hsw h.symm
          cases next with
          | true =>
              have hbal' : imbalance φ c d F w = 1 := by simpa [hws] using hbal
              rw [colCount_swap_c hcd P w, hbal']
              omega
          | false =>
              have hbal' : imbalance φ c d F w = -1 := by simpa [hws] using hbal
              have hend' : (colCount φ w c : ℤ) < b w := by exact_mod_cast hend
              rw [colCount_swap_c hcd P w, hbal']
              omega
        · have hbal' : imbalance φ c d F v = 0 := by simpa [hvs, hvw] using hbal
          rw [colCount_swap_c hcd P v, hbal']
          exact hC
  have hboundD : (colCount (swap c d F φ) v d : ℤ) ≤ b v := by
    have hbal := imbalance_eq hcd P hF v
    by_cases hsw : s = w
    · subst w
      by_cases hvs : v = s
      · subst v
        cases next with
        | true =>
            have hbal' : imbalance φ c d F s = 0 := by simpa using hbal
            rw [colCount_swap_d hcd P s, hbal']
            exact hD
        | false =>
            have hbal' : imbalance φ c d F s = -2 := by simpa using hbal
            rw [colCount_swap_d hcd P s, hbal']
            omega
      · have hbal' : imbalance φ c d F v = 0 := by simpa [hvs] using hbal
        rw [colCount_swap_d hcd P v, hbal']
        exact hD
    · by_cases hvs : v = s
      · subst v
        have hbal' : imbalance φ c d F s = -1 := by simpa [hsw] using hbal
        rw [colCount_swap_d hcd P s, hbal']
        omega
      · by_cases hvw : v = w
        · subst v
          have hend := free_end_of_maximal hcd P hF hmax hb hsw
          have hws : w ≠ s := fun h => hsw h.symm
          cases next with
          | true =>
              have hbal' : imbalance φ c d F w = 1 := by simpa [hws] using hbal
              have hend' : (colCount φ w d : ℤ) < b w := by exact_mod_cast hend
              rw [colCount_swap_d hcd P w, hbal']
              omega
          | false =>
              have hbal' : imbalance φ c d F w = -1 := by simpa [hws] using hbal
              rw [colCount_swap_d hcd P w, hbal']
              omega
        · have hbal' : imbalance φ c d F v = 0 := by simpa [hvs, hvw] using hbal
          rw [colCount_swap_d hcd P v, hbal']
          exact hD
  by_cases hqc : q = c
  · subst q
    exact_mod_cast hboundC
  · by_cases hqd : q = d
    · subst q
      exact_mod_cast hboundD
    · rw [colCount_swap_of_ne hcd P hqc hqd v]
      exact hb v q


/-- Swapping leaves alone an edge whose colour is neither `c` nor `d`. -/
theorem swap_apply_of_not_c_d {φ : H.edgeSet → Fin t} {c d : Fin t} {F : Finset H.edgeSet}
    {e : H.edgeSet} (hec : φ e ≠ c) (hed : φ e ≠ d) : swap c d F φ e = φ e := by
  by_cases he : e ∈ F
  · simp [swap, he, hec, hed]
  · exact swap_of_not_mem he

/-- If none of the colours of a fan is `c` or `d`, swapping a trail preserves its colouring. -/
theorem front_coloring_swap {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (Q : Trail φ c d s w next F) {x y u : V} {P : Fan H t x y u}
    (hC : P.Coloring b φ) (hc : c ∉ P.cs) (hd : d ∉ P.cs) :
    P.Coloring b (swap c d F φ) := by
  induction P with
  | nil => trivial
  | snoc P e hex hew hne c' ih =>
      rename_i z' w'
      rcases hC with ⟨hP, hec, hfree⟩
      have hcc : c' ≠ c := by
        intro h
        apply hc
        simp [h]
      have hdd : c' ≠ d := by
        intro h
        apply hd
        simp [h]
      refine ⟨ih hP ?_ ?_, ?_, ?_⟩
      · intro hmem
        exact hc (List.mem_append_left _ hmem)
      · intro hmem
        exact hd (List.mem_append_left _ hmem)
      · rw [swap_apply_of_not_c_d (e:=e) ?_ ?_]
        · exact hec
        · intro h
          exact hcc (hec.symm.trans h)
        · intro h
          exact hdd (hec.symm.trans h)
      · unfold Free at hfree ⊢
        rw [colCount_swap_of_ne hcd Q hcc hdd]
        exact hfree

/-- Swapping a trail that avoids the repeated fan edge `e` preserves the colouring of the
whole fan, provided the colour `c` is still free at the vertex `u` preceding `e`. -/
theorem full_fan_coloring_swap {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s w : V} {next : Bool} {F : Finset H.edgeSet}
    (Q : Trail φ c d s w next F) {x y z u w0 : V} {Ffan : Fan H t x y z} {e : H.edgeSet}
    (hV : Ffan.Valid) (hC : Ffan.Coloring b φ) (hd : d ∉ Ffan.cs)
    (hFE : Fan.FanEdge Ffan e u w0) (hcol : φ e = c) (heT : e ∉ F)
    (hfreeU : Free (b:=b) (swap c d F φ) u c) :
    Ffan.Coloring b (swap c d F φ) := by
  induction Ffan with
  | nil => cases hFE
  | snoc F' e' hex' hew' hne' c' ih =>
      rename_i z' w'
      cases hFE with
      | here =>
          rcases hC with ⟨hP, hec, hfree⟩
          have hfc : c' = c := hec.symm.trans hcol
          have hcnot : c ∉ F'.cs := by
            intro hmem
            have hnd := (List.nodup_append.mp hV.csnodup).2.2
            exact hnd c hmem c' (List.mem_singleton.mpr rfl) hfc.symm
          have hdnot : d ∉ F'.cs := fun hmem => hd (List.mem_append_left _ hmem)
          have hPswap : F'.Coloring b (swap c d F φ) := front_coloring_swap hcd Q hP hcnot hdnot
          refine ⟨hPswap, ?_, ?_⟩
          · rw [swap_of_not_mem heT]
            exact hec
          · rw [hfc]
            exact hfreeU
      | there hFE' =>
          rcases hC with ⟨hP, hec, hfree⟩
          have hswapP : F'.Coloring b (swap c d F φ) :=
            ih hV.front hP (fun hmem => hd (List.mem_append_left _ hmem)) hFE'
          have hcmem : c ∈ F'.cs := by
            have := Fan.FanEdge.color_mem_cs hFE' hP
            rwa [hcol] at this
          have hcc : c' ≠ c := by
            intro h
            have hnd := (List.nodup_append.mp hV.csnodup).2.2
            exact hnd c hcmem c' (List.mem_singleton.mpr rfl) h.symm
          have hdd : c' ≠ d := by
            intro h
            apply hd
            rw [h]
            simp
          refine ⟨hswapP, ?_, ?_⟩
          · rw [swap_apply_of_not_c_d (e:=e') ?_ ?_]
            · exact hec
            · intro h
              exact hcc (hec.symm.trans h)
            · intro h
              exact hdd (hec.symm.trans h)
          · unfold Free at hfree ⊢
            rw [colCount_swap_of_ne hcd Q hcc hdd]
            exact hfree

/-- Lemma A.  Suppose a terminal fan has repeated fan edge `e`, whose colour is `c`, with `u`
the fan vertex preceding `e`; suppose `d` is another colour, full at the end `z` of the fan,
while `c` is free there; and let `Q` be a maximal alternating `c`/`d` trail from `z` avoiding
`e`.  If `d` is free at `x` and `c` is full at `x`, then swapping `Q` yields a colouring in
which some colour is free at both `x` and `y`. -/
theorem lemmaA {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {x y z u w0 w : V} {next : Bool}
    {Ffan : Fan H t x y z} {e : H.edgeSet} {T : Finset H.edgeSet}
    (hV : Ffan.Valid) (hC : Ffan.Coloring b φ) (hAF : Ffan.AllFull b φ)
    (hFE : Fan.FanEdge Ffan e u w0) (hcol : φ e = c) (heT : e ∉ T) (hd : d ∉ Ffan.cs)
    (Q : Trail φ c d z w next T) (hT : T.Nonempty) (hmax : Q.Maximal Finset.univ)
    (hb : Bounded (b:=b) φ) (hfullZ : Full (b:=b) φ z d) (hfreeZ : Free (b:=b) φ z c)
    (hfreeX : Free (b:=b) φ x d) (hfullX : Full (b:=b) φ x c) :
    ExtColorable H t b x y := by
  obtain ⟨P, hPV, hPC, hPAF, hPsub, hnotc⟩ := Fan.FanEdge.exists_front hFE hV hC hAF hcol
  have hbψ : Bounded (b:=b) (swap c d T φ) := bounded_swap_of_maximal hcd Q hT hmax hb hfullZ hfreeZ
  have hfreeDstart : Free (b:=b) (swap c d T φ) z d := free_swap_d_start hcd Q hT hmax hb hfullZ hfreeZ
  have hfreeUφ : Free (b:=b) φ u c := Fan.FanEdge.free_preceding hFE hC hcol
  have huverts : u ∈ Ffan.verts := Fan.FanEdge.mem_verts hFE
  have hus : u ≠ z := Fan.FanEdge.ne_end hFE hV
  have hzverts : z ∈ Ffan.verts := Fan.end_mem_verts Ffan
  have hxz : x ≠ z := fun h => hV.xnot (h ▸ hzverts)
  have hxu : x ≠ u := fun h => hV.xnot (h ▸ huverts)
  have hdP : d ∉ P.cs := fun hmem => hd (hPsub d hmem)
  have hPCψ : P.Coloring b (swap c d T φ) := front_coloring_swap hcd Q hPC hnotc hdP
  have hfreeXψ : w ≠ x → Free (b:=b) (swap c d T φ) x d := by
    intro hwx
    have hbalx := imbalance_eq hcd Q hT x
    have hxw : x ≠ w := fun h => hwx h.symm
    have hbalx' : imbalance φ c d T x = 0 := by simpa [hxz, hxw] using hbalx
    have hswx := colCount_swap_d hcd Q x
    have hlt : (colCount (swap c d T φ) x d : ℤ) < b x := by
      rw [hswx, hbalx']
      have : (colCount φ x d : ℤ) < b x := by exact_mod_cast hfreeX
      omega
    exact_mod_cast hlt
  have hfreeUψ : (w = u → next = true) → Free (b:=b) (swap c d T φ) u c := by
    intro hcond
    have hbalu := imbalance_eq hcd Q hT u
    by_cases hwu : w = u
    · have hnext := hcond hwu
      have hbalu' : imbalance φ c d T u = 1 := by simpa [hus, hwu, hnext] using hbalu
      have hswu := colCount_swap_c hcd Q u
      have hlt : (colCount (swap c d T φ) u c : ℤ) < b u := by
        rw [hswu, hbalu']
        have : (colCount φ u c : ℤ) < b u := by exact_mod_cast hfreeUφ
        omega
      exact_mod_cast hlt
    · have hbalu' : imbalance φ c d T u = 0 := by
        have huw : u ≠ w := fun h => hwu h.symm
        simpa [hus, huw] using hbalu
      have hswu := colCount_swap_c hcd Q u
      have hlt : (colCount (swap c d T φ) u c : ℤ) < b u := by
        rw [hswu, hbalu']
        have : (colCount φ u c : ℤ) < b u := by exact_mod_cast hfreeUφ
        omega
      exact_mod_cast hlt
  by_cases h1 : w = u ∧ next = false
  · rcases h1 with ⟨hwu, hnext⟩
    subst w
    subst next
    have hbalu := imbalance_eq hcd Q hT u
    have hbalu' : imbalance φ c d T u = -1 := by simpa [hus] using hbalu
    have hswu := colCount_swap_d hcd Q u
    have hDu : (colCount φ u d : ℤ) ≤ b u := by exact_mod_cast hb u d
    have hfreeUψd : Free (b:=b) (swap c d T φ) u d := by
      have hlt : (colCount (swap c d T φ) u d : ℤ) < b u := by rw [hswu, hbalu']; omega
      exact_mod_cast hlt
    exact Fan.rotate_fan P hPV hbψ hPCψ hdP (hfreeXψ (fun h => hxu h.symm)) hfreeUψd
  · by_cases hwx : w = x
    · subst w
      cases next with
      | false => exact False.elim (not_last_d_end_x hcd Q hT hmax hb hfreeX hfullX (fun h => hxz h.symm))
      | true =>
          have hbalx := imbalance_eq hcd Q hT x
          have hbalx' : imbalance φ c d T x = 1 := by simpa [hxz] using hbalx
          have hswx := colCount_swap_c hcd Q x
          have hbpos : 0 < b x := lt_of_le_of_lt (Nat.zero_le _) hfreeX
          have hCx : (colCount φ x c : ℤ) = b x := by exact_mod_cast hfullX
          have hfreeXψc : Free (b:=b) (swap c d T φ) x c := by
            have hlt : (colCount (swap c d T φ) x c : ℤ) < b x := by rw [hswx, hbalx']; omega
            exact_mod_cast hlt
          exact Fan.rotate_fan P hPV hbψ hPCψ hnotc hfreeXψc (hfreeUψ (fun h => False.elim (hxu h)))
    · have hfreeUψ' : Free (b:=b) (swap c d T φ) u c := by
        apply hfreeUψ
        intro hwu
        cases next with
        | true => rfl
        | false => exact False.elim (h1 ⟨hwu, rfl⟩)
      have hFCψ : Ffan.Coloring b (swap c d T φ) :=
        full_fan_coloring_swap hcd Q hV hC hd hFE hcol heT hfreeUψ'
      exact Fan.rotate_fan Ffan hV hbψ hFCψ hd (hfreeXψ hwx) hfreeDstart

/-- A trail from `s` to `x` whose last edge is `c` swaps to a bounded colouring, without any
maximality assumption, provided `d` is full and `c` is free at `s`, and `d` is free at `x`:
the only vertices whose counts change are `s` and `x`, and both changes are safe. -/
theorem bounded_swap_of_end_x {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {s x : V} {F : Finset H.edgeSet}
    (Q : Trail φ c d s x true F) (hF : F.Nonempty) (hxz : s ≠ x)
    (hb : Bounded (b:=b) φ) (hfullZ : Full (b:=b) φ s d) (hfreeZ : Free (b:=b) φ s c)
    (hfreeX : Free (b:=b) φ x d) :
    Bounded (b:=b) (swap c d F φ) := by
  intro v q
  have hC : (colCount φ v c : ℤ) ≤ b v := by exact_mod_cast hb v c
  have hD : (colCount φ v d : ℤ) ≤ b v := by exact_mod_cast hb v d
  have hbal := imbalance_eq hcd Q hF v
  have hboundC : (colCount (swap c d F φ) v c : ℤ) ≤ b v := by
    have hswc := colCount_swap_c hcd Q v
    by_cases hvs : v = s
    · subst v
      have hbal' : imbalance φ c d F s = -1 := by simpa [hxz] using hbal
      have hfreeZ' : (colCount φ s c : ℤ) < b s := by exact_mod_cast hfreeZ
      rw [hswc, hbal']
      omega
    · by_cases hvx : v = x
      · subst v
        have hxs : x ≠ s := fun h => hxz h.symm
        have hbal' : imbalance φ c d F x = 1 := by simpa [hxs] using hbal
        rw [hswc, hbal']
        omega
      · have hbal' : imbalance φ c d F v = 0 := by simpa [hvs, hvx] using hbal
        rw [hswc, hbal']
        exact hC
  have hboundD : (colCount (swap c d F φ) v d : ℤ) ≤ b v := by
    have hswd := colCount_swap_d hcd Q v
    by_cases hvs : v = s
    · subst v
      have hbal' : imbalance φ c d F s = -1 := by simpa [hxz] using hbal
      rw [hswd, hbal']
      omega
    · by_cases hvx : v = x
      · subst v
        have hxs : x ≠ s := fun h => hxz h.symm
        have hbal' : imbalance φ c d F x = 1 := by simpa [hxs] using hbal
        have hfreeX' : (colCount φ x d : ℤ) < b x := by exact_mod_cast hfreeX
        rw [hswd, hbal']
        omega
      · have hbal' : imbalance φ c d F v = 0 := by simpa [hvs, hvx] using hbal
        rw [hswd, hbal']
        exact hD
  by_cases hqc : q = c
  · subst q
    exact_mod_cast hboundC
  · by_cases hqd : q = d
    · subst q
      exact_mod_cast hboundD
    · rw [colCount_swap_of_ne hcd Q hqc hqd v]
      exact hb v q

/-- Rotating a front fan with `c` after swapping a trail that ends at `x` with last edge `c`. -/
theorem front_rotate_c {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {x y s u : V} {F : Finset H.edgeSet}
    (Q : Trail φ c d s x true F) (hF : F.Nonempty) (hxz : s ≠ x)
    (hb : Bounded (b:=b) φ) (hfullZ : Full (b:=b) φ s d) (hfreeZ : Free (b:=b) φ s c)
    (hfreeX : Free (b:=b) φ x d) (hfullX : Full (b:=b) φ x c)
    {P : Fan H t x y u} (hPV : P.Valid) (hPC : P.Coloring b φ)
    (hnotc : c ∉ P.cs) (hdP : d ∉ P.cs)
    (hfreeU : Free (b:=b) φ u c) (hux : u ≠ x) (hus : u ≠ s) :
    ExtColorable H t b x y := by
  have hbψ : Bounded (b:=b) (swap c d F φ) := bounded_swap_of_end_x hcd Q hF hxz hb hfullZ hfreeZ hfreeX
  have hPCψ : P.Coloring b (swap c d F φ) := front_coloring_swap hcd Q hPC hnotc hdP
  have hbalx := imbalance_eq hcd Q hF x
  have hxs : x ≠ s := fun h => hxz h.symm
  have hbalx' : imbalance φ c d F x = 1 := by simpa [hxs] using hbalx
  have hswx := colCount_swap_c hcd Q x
  have hbpos : 0 < b x := lt_of_le_of_lt (Nat.zero_le _) hfreeX
  have hCx : (colCount φ x c : ℤ) = b x := by exact_mod_cast hfullX
  have hfreeXψ : Free (b:=b) (swap c d F φ) x c := by
    have hlt : (colCount (swap c d F φ) x c : ℤ) < b x := by rw [hswx, hbalx']; omega
    exact_mod_cast hlt
  have hbalu := imbalance_eq hcd Q hF u
  have hbalu' : imbalance φ c d F u = 0 := by simpa [hus, hux] using hbalu
  have hswu := colCount_swap_c hcd Q u
  have hfreeUψ : Free (b:=b) (swap c d F φ) u c := by
    have hlt : (colCount (swap c d F φ) u c : ℤ) < b u := by
      rw [hswu, hbalu']
      have : (colCount φ u c : ℤ) < b u := by exact_mod_cast hfreeU
      omega
    exact_mod_cast hlt
  exact Fan.rotate_fan P hPV hbψ hPCψ hnotc hfreeXψ hfreeUψ

/-- The nonmaximal case of the avoiding-trail argument.  If `Q` is maximal among the trails
avoiding the repeated fan edge `e`, but not maximal among all trails, then the only edge that
can be appended is `e`; its colour is `c`, so the last edge of `Q` is `d`.  The end of `Q` cannot
be `x` (otherwise maximality away from `e` forces too many `d`-edges at `x`), so it is the other
endpoint `w0` of `e`.  Appending `e` gives a trail ending at `x` whose last edge is `c`, and we
rotate the front fan with `c`. -/
theorem nonmaximal_avoid_rotate {φ : H.edgeSet → Fin t} {c d : Fin t} (hcd : c ≠ d) {x y z u w0 w : V} {next : Bool}
    {Ffan : Fan H t x y z} {e : H.edgeSet} {T : Finset H.edgeSet}
    (hV : Ffan.Valid) (hC : Ffan.Coloring b φ) (hAF : Ffan.AllFull b φ)
    (hFE : Fan.FanEdge Ffan e u w0) (hcol : φ e = c) (hd : d ∉ Ffan.cs)
    (Q : Trail φ c d z w next T) (hT : T.Nonempty)
    (hTA : T ⊆ Finset.univ.erase e) (hmaxA : Q.Maximal (Finset.univ.erase e))
    (hnot : ¬ Q.Maximal Finset.univ)
    (hb : Bounded (b:=b) φ) (hfullZ : Full (b:=b) φ z d) (hfreeZ : Free (b:=b) φ z c)
    (hfreeX : Free (b:=b) φ x d) (hfullX : Full (b:=b) φ x c) :
    ExtColorable H t b x y := by
  obtain ⟨P, hPV, hPC, hPAF, hPsub, hnotc⟩ := Fan.FanEdge.exists_front hFE hV hC hAF hcol
  have hdP : d ∉ P.cs := fun hmem => hd (hPsub d hmem)
  have hfreeU : Free (b:=b) φ u c := Fan.FanEdge.free_preceding hFE hC hcol
  have huverts : u ∈ Ffan.verts := Fan.FanEdge.mem_verts hFE
  have hus : u ≠ z := Fan.FanEdge.ne_end hFE hV
  have hux : u ≠ x := fun h => hV.xnot (h ▸ huverts)
  have hzverts : z ∈ Ffan.verts := Fan.end_mem_verts Ffan
  have hxz : z ≠ x := fun h => hV.xnot (h ▸ hzverts)
  have heT : e ∉ T := fun h => (Finset.mem_erase.mp (hTA h)).1 rfl
  unfold Maximal at hnot
  push_neg at hnot
  obtain ⟨e', he'univ, he'T, he'w, he'col⟩ := hnot
  have hee : e' = e := by
    by_cases h : e' = e
    · exact h
    · have hA := hmaxA e' (Finset.mem_erase.mpr ⟨h, he'univ⟩) he'T he'w
      exact absurd he'col hA
  subst e'
  have hnext : next = false := by
    cases next with
    | true => exact absurd (hcol.symm.trans he'col) hcd
    | false => rfl
  subst next
  have hmem := hFE.mem_edge
  have hxw0 : x ≠ w0 := Fan.FanEdge.ne_center hFE hV
  have hwedge : w = x ∨ w = w0 := (mem_edge_iff hmem.1 hmem.2 hxw0).mp he'w
  have hwx : w ≠ x := by
    intro hwx
    subst w
    have hfilterEq : Finset.univ.filter (fun e' : H.edgeSet => x ∈ (e' : Sym2 V) ∧ φ e' = c) =
        insert e (T.filter (fun e' : H.edgeSet => x ∈ (e' : Sym2 V) ∧ φ e' = c)) := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h'
        by_cases hee' : e' = e
        · exact Or.inl hee'
        · right
          refine ⟨?_, h'⟩
          by_contra hT'
          have hA := hmaxA e' (Finset.mem_erase.mpr ⟨hee', Finset.mem_univ e'⟩) hT' h'.1
          exact hA h'.2
      · intro h'
        rcases h' with rfl | ⟨hT', hx', hc'⟩
        · exact ⟨hmem.1, hcol⟩
        · exact ⟨hx', hc'⟩
    have hcard : colCount φ x c =
        (T.filter (fun e' : H.edgeSet => x ∈ (e' : Sym2 V) ∧ φ e' = c)).card + 1 := by
      unfold colCount
      rw [hfilterEq]
      exact Finset.card_insert_of_notMem (fun h => heT (Finset.mem_filter.mp h).1)
    have hbal := imbalance_eq hcd Q hT x
    have hxs : x ≠ z := fun h => hxz h.symm
    have hbal' : imbalance φ c d T x = -1 := by simpa [hxs] using hbal
    have hCfull : (colCount φ x c : ℤ) = b x := by exact_mod_cast hfullX
    have hDfree : (colCount φ x d : ℤ) < b x := by exact_mod_cast hfreeX
    have hdf : ((T.filter (fun e' : H.edgeSet => x ∈ (e' : Sym2 V) ∧ φ e' = d)).card : ℤ) ≤ colCount φ x d := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))
    have hcard' : (colCount φ x c : ℤ) =
        ((T.filter (fun e' : H.edgeSet => x ∈ (e' : Sym2 V) ∧ φ e' = c)).card : ℤ) + 1 := by
      exact_mod_cast hcard
    unfold imbalance at hbal'
    omega
  have hww0 : w = w0 := by
    rcases hwedge with h | h
    · exact absurd h hwx
    · exact h
  subst w
  have hcolOf : φ e = colOf c d false := hcol
  let Q' := Trail.snoc Q heT hmem.2 hmem.1 (fun h => hxw0 h.symm) hcolOf
  have Q'' : Trail φ c d z x true (insert e T) := by simpa using Q'
  have hT' : (insert e T).Nonempty := ⟨e, Finset.mem_insert_self e T⟩
  exact front_rotate_c hcd Q'' hT' hxz hb hfullZ hfreeZ hfreeX hfullX
    hPV hPC hnotc hdP hfreeU hux hus

/-- Extending a bounded colouring across one deleted edge.  If `H'` is obtained from `H` by
deleting the edge `e0` between `x` and `y`, if `ψ` is bounded on `H'`, and if `c` is free at both
`x` and `y`, then colouring `e0` with `c` and keeping `ψ` elsewhere gives a bounded colouring of
`H`. -/
theorem bounded_extend_deleteEdges {H : SimpleGraph V} [Fintype H.edgeSet]
    {e0 : Sym2 V} {he0 : e0 ∈ H.edgeSet}
    {H' : SimpleGraph V} [Fintype H'.edgeSet]
    (hH' : H' = H.deleteEdges {e0})
    {t : ℕ} {b : V → ℕ} {ψ : H'.edgeSet → Fin t} (hbψ : Bounded (b:=b) ψ)
    {x y : V} (hx : x ∈ e0) (hy : y ∈ e0) (hne : x ≠ y)
    {c : Fin t} (hcx : Free (b:=b) ψ x c) (hcy : Free (b:=b) ψ y c) :
    ∃ χ : H.edgeSet → Fin t, Bounded (b:=b) χ := by
  have hset : H'.edgeSet = H.edgeSet \ {e0} := by
    rw [hH']
    exact SimpleGraph.edgeSet_deleteEdges _
  let e0' : H.edgeSet := ⟨e0, he0⟩
  have hmemH' : ∀ e : H.edgeSet, e ≠ e0' → e.1 ∈ H'.edgeSet := by
    intro e h
    rw [hset]
    refine ⟨e.2, ?_⟩
    intro hs
    apply h
    exact Subtype.ext (by simpa using hs)
  let emb : H'.edgeSet → H.edgeSet := fun e =>
    ⟨e.1, by
      rcases e with ⟨val, hval⟩
      have he : val ∈ H'.edgeSet := hval
      rw [hH', SimpleGraph.edgeSet_deleteEdges] at he
      exact he.1⟩
  have hemb_inj : Function.Injective emb := by
    intro a b' h
    apply Subtype.ext
    exact congrArg (fun e : H.edgeSet => e.1) h
  let χ : H.edgeSet → Fin t := fun e =>
    if h : e = e0' then c else ψ ⟨e.1, hmemH' e h⟩
  have hχ_self : χ e0' = c := by
    dsimp [χ]
    exact dif_pos rfl
  have hχ_ne : ∀ e : H.edgeSet, ∀ h : e ≠ e0', χ e = ψ ⟨e.1, hmemH' e h⟩ := by
    intro e h
    dsimp [χ]
    exact dif_neg h
  refine ⟨χ, ?_⟩
  intro v q
  have hχ_emb : ∀ e : H'.edgeSet, χ (emb e) = ψ e := by
    intro e
    rcases e with ⟨val, hval⟩
    have hne' : emb ⟨val, hval⟩ ≠ e0' := by
      intro h
      have he : val ∈ H'.edgeSet := hval
      rw [hH', SimpleGraph.edgeSet_deleteEdges] at he
      apply he.2
      have hval' := congrArg (fun e : H.edgeSet => e.1) h
      simpa using hval'
    rw [hχ_ne (emb ⟨val, hval⟩) hne']
  have hfilter_image :
      (Finset.univ.filter (fun e : H'.edgeSet => v ∈ (e : Sym2 V) ∧ ψ e = q)).image emb =
        (Finset.univ.erase e0').filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ χ e = q) := by
    ext e
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨e', he', rfl⟩
      rcases Finset.mem_filter.mp he' with ⟨_, hv, hq⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hv, ?_⟩
      · intro h
        rcases e' with ⟨val, hval⟩
        have he : val ∈ H'.edgeSet := hval
        rw [hH', SimpleGraph.edgeSet_deleteEdges] at he
        apply he.2
        have hval' := congrArg (fun e : H.edgeSet => e.1) h
        simpa using hval' 
      · rw [hχ_emb]
        exact hq
    · intro h
      rcases e with ⟨val, hval⟩
      rcases Finset.mem_filter.mp h with ⟨he, hv, hq⟩
      rcases Finset.mem_erase.mp he with ⟨hne0, _⟩
      apply Finset.mem_image.mpr
      refine ⟨⟨val, hmemH' ⟨val, hval⟩ hne0⟩, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, hv, ?_⟩
        rw [hχ_ne ⟨val, hval⟩ hne0] at hq
        exact hq
      · exact Subtype.ext rfl
  by_cases hp0 : v ∈ (e0' : Sym2 V) ∧ χ e0' = q
  · have hqc : q = c := hp0.2.symm.trans hχ_self
    have hsplit : Finset.univ.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ χ e = q) =
        insert e0' ((Finset.univ.erase e0').filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ χ e = q)) := by
      ext e
      by_cases he : e = e0'
      · simp [he, hp0]
      · simp [he]
    have hcard : colCount χ v q =
        (Finset.univ.filter (fun e : H'.edgeSet => v ∈ (e : Sym2 V) ∧ ψ e = q)).card + 1 := by
      unfold colCount
      rw [hsplit, Finset.card_insert_of_notMem (by simp), ← hfilter_image,
        Finset.card_image_of_injective _ hemb_inj]
    have hvf : Free (b:=b) ψ v c := by
      rcases (mem_edge_iff hx hy hne).mp hp0.1 with rfl | rfl
      · exact hcx
      · exact hcy
    have hcb : colCount ψ v q < b v := by rwa [hqc]
    rw [hcard]
    exact Nat.succ_le_of_lt hcb
  · have hsplit : Finset.univ.filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ χ e = q) =
        (Finset.univ.erase e0').filter (fun e : H.edgeSet => v ∈ (e : Sym2 V) ∧ χ e = q) := by
      ext e
      by_cases he : e = e0'
      · simp [he, hp0]
      · simp [he]
    have hcard : colCount χ v q =
        (Finset.univ.filter (fun e : H'.edgeSet => v ∈ (e : Sym2 V) ∧ ψ e = q)).card := by
      unfold colCount
      rw [hsplit, ← hfilter_image, Finset.card_image_of_injective _ hemb_inj]
    rw [hcard]
    exact hbψ v q

/-- The core fan lemma.  Let `H` be a finite simple graph, `φ` a bounded colouring such that
every vertex has some free colour, and let `x,y` be nonadjacent.  Then some bounded colouring
makes a colour free at both `x` and `y`. -/
theorem core {φ : H.edgeSet → Fin t} {x y : V}
    (hxy : ¬ H.Adj x y) (hfree : ∀ v, ∃ c, Free (b:=b) φ v c) (hb : Bounded (b:=b) φ) :
    ExtColorable H t b x y := by
  by_cases hxyne : x = y
  · subst y
    obtain ⟨c, hc⟩ := hfree x
    exact ⟨φ, hb, c, hc, hc⟩
  · let F0 : Fan H t x y y := Fan.nil
    have hV0 : F0.Valid := by
      refine ⟨?_, ?_, ?_⟩
      · simp [F0]
      · simp [F0, hxyne]
      · simp [F0]
    have hC0 : F0.Coloring b φ := by trivial
    have hAF0 : F0.AllFull b φ := by
      intro c hc
      simp [F0] at hc
    have hfuel : F0.cs.length + t = t := by simp [F0]
    rcases Fan.fan_build hfree hxy hb F0 hV0 hC0 hAF0 (n:=t) hfuel with hExt | hTerm
    · exact hExt
    · obtain ⟨z, F, hV, hC, hAF, c, hmem, hcfree, hfullX⟩ := hTerm
      obtain ⟨u, w0, e, hFE, hcol⟩ := Fan.exists_fanEdge_of_mem_cs hC hmem
      obtain ⟨d, hfreeX⟩ := hfree x
      have hcd : c ≠ d := by
        intro h
        subst d
        unfold Free at hfreeX
        unfold Full at hfullX
        omega
      have hd : d ∉ F.cs := Fan.not_mem_cs_of_free_x hAF hfreeX
      by_cases hdz : Free (b:=b) φ z d
      · exact Fan.rotate_fan F hV hb hC hd hfreeX hdz
      · have hfullZ : Full (b:=b) φ z d := by
          unfold Full
          exact le_antisymm (hb z d) (Nat.le_of_not_lt hdz)
        obtain ⟨w, next, T, Q, hFT, hTA, hmaxA⟩ :=
          exists_maximal (Finset.univ.erase e) (Trail.nil (φ:=φ) (c:=c) (d:=d) (s:=z))
            (Finset.empty_subset _)
        have hzpos : 0 < b z := lt_of_le_of_lt (Nat.zero_le _) hcfree
        have hcardD : (Finset.univ.filter (fun e' : H.edgeSet => z ∈ (e' : Sym2 V) ∧ φ e' = d)).card = b z := hfullZ
        have hneD : (Finset.univ.filter (fun e' : H.edgeSet => z ∈ (e' : Sym2 V) ∧ φ e' = d)).Nonempty := by
          apply Finset.card_pos.mp
          rw [hcardD]
          exact hzpos
        obtain ⟨e0, he0⟩ := hneD
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he0
        obtain ⟨he0z, he0col⟩ := he0
        have he0e : e0 ≠ e := by
          intro h
          subst e0
          exact hcd (hcol.symm.trans he0col)
        have he0A : e0 ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨he0e, Finset.mem_univ e0⟩
        have hTne : T.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          cases Q with
          | nil =>
              have hmax := hmaxA e0 he0A (by simp) he0z
              exact hmax he0col
          | snoc Q0 hnot hw hw' hne hcol' =>
              simp at hempty
        have heT : e ∉ T := fun h => (Finset.mem_erase.mp (hTA h)).1 rfl
        by_cases hmax : Q.Maximal Finset.univ
        · exact lemmaA hcd hV hC hAF hFE hcol heT hd Q hTne hmax hb hfullZ hcfree hfreeX hfullX
        · exact nonmaximal_avoid_rotate hcd hV hC hAF hFE hcol hd Q hTne hTA hmaxA hmax hb hfullZ hcfree hfreeX hfullX

end Trail



/-- If the total number of edges at `v` is less than `t` times the cap, some colour is free. -/
theorem exists_free_of_sum_lt {H : SimpleGraph V} [Fintype H.edgeSet] {t : ℕ} {b : V → ℕ}
    {φ : H.edgeSet → Fin t} {v : V} (h : ∑ c : Fin t, colCount φ v c < t * b v) :
    ∃ c, Free (b:=b) φ v c := by
  by_contra hnot
  push_neg at hnot
  have hle : ∀ c : Fin t, b v ≤ colCount φ v c := fun c => Nat.le_of_not_lt (hnot c)
  have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hle c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Gupta's theorem in the strict-slack form needed here: if every vertex of a finite simple
graph has degree strictly less than `(k+1)` times its cap, then its edges can be coloured with
`k+1` colours so that no vertex sees more than its cap of any colour. -/
theorem gupta {k : ℕ} {b : V → ℕ} :
    ∀ (n : ℕ) (H : SimpleGraph V) [Fintype H.edgeSet],
      Fintype.card H.edgeSet = n →
      (∀ v, H.degree v < (k + 1) * b v) →
      ∃ φ : H.edgeSet → Fin (k + 1), Bounded (b:=b) φ := by
  intro n
  induction n with
  | zero =>
      intro H _ hcard hslack
      haveI : IsEmpty H.edgeSet := Fintype.card_eq_zero_iff.mp hcard
      refine ⟨fun e => False.elim (IsEmpty.false e), ?_⟩
      intro v c
      unfold colCount
      rw [Finset.univ_eq_empty]
      simp
  | succ n ih =>
      intro H _ hcard hslack
      have hpos : 0 < Fintype.card H.edgeSet := by omega
      have hne : Nonempty H.edgeSet := Fintype.card_pos_iff.mp hpos
      obtain ⟨e0'⟩ := hne
      rcases e0' with ⟨e0, he0⟩
      induction e0 using Sym2.inductionOn with
      | _ x y =>
          classical
          have hxyadj : H.Adj x y := (SimpleGraph.mem_edgeSet H).mp he0
          have hnexy : x ≠ y := hxyadj.ne
          let H' : SimpleGraph V :=
            { Adj := fun v w => H.Adj v w ∧ s(v, w) ≠ s(x, y)
              symm := Std.Symm.mk (fun v w h => ⟨H.symm.symm v w h.1, fun hs => h.2 (Sym2.eq_swap.trans hs)⟩)
              loopless := Std.Irrefl.mk (fun v h => H.loopless.irrefl v h.1) }
          haveI : Fintype H'.edgeSet := by
            dsimp [H']
            infer_instance
          have hset : H'.edgeSet = H.edgeSet \ {s(x, y)} := by
            ext e
            induction e using Sym2.inductionOn with
            | _ a b =>
                simp only [Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
                constructor
                · intro h
                  exact ⟨h.1, h.2⟩
                · intro h
                  exact h
          have hAdj : ∀ v w, H'.Adj v w ↔ H.Adj v w ∧ s(v, w) ≠ s(x, y) :=
            fun v w => Iff.rfl
          clear_value H'
          have hcardF : H.edgeFinset.card = n + 1 := by
            rw [← SimpleGraph.card_edgeSet]
            exact hcard
          have hcard' : Fintype.card H'.edgeSet = n := by
            rw [SimpleGraph.card_edgeSet]
            have hF : H'.edgeFinset = H.edgeFinset \ {s(x, y)} := by
              ext e
              simp only [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, Finset.mem_singleton, hset, Set.mem_sdiff, Set.mem_singleton_iff]
            rw [hF, Finset.card_sdiff, Finset.inter_eq_left.mpr (by
              intro e he
              simp only [Finset.mem_singleton] at he
              subst e
              exact SimpleGraph.mem_edgeFinset.mpr he0), Finset.card_singleton]
            omega
          have hdeg : ∀ v, H'.degree v ≤ H.degree v := by
            intro v
            rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
            apply Set.card_le_card
            intro w hw
            exact ((hAdj v w).mp hw).1
          have hslack' : ∀ v, H'.degree v < (k + 1) * b v :=
            fun v => lt_of_le_of_lt (hdeg v) (hslack v)
          obtain ⟨ψ, hbψ⟩ := ih H' hcard' hslack'
          have hxy' : ¬ H'.Adj x y := by
            intro h
            exact ((hAdj x y).mp h).2 rfl
          have hfree' : ∀ v, ∃ c, Free (b:=b) ψ v c := by
            intro v
            apply exists_free_of_sum_lt
            rw [sum_colCount ψ v]
            exact hslack' v
          obtain ⟨ψ', hbψ', c, hcx, hcy⟩ := Trail.core hxy' hfree' hbψ
          have hH' : H' = H.deleteEdges {s(x, y)} := by
            ext v w
            rw [hAdj v w, SimpleGraph.deleteEdges_adj]
            simp
          exact Trail.bounded_extend_deleteEdges (he0 := he0) hH' hbψ' (by simp) (by simp) hnexy hcx hcy

end Gupta

/-- The claimed generalised majority edge-colouring theorem. -/
theorem Task.claim_holds : Src.S_arxiv_2309_16624.Claim := by
  intro k hk V _ G hmin
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have hknat : 2 ≤ k.toNat := by
    have : (2 : ℤ) ≤ (k.toNat : ℤ) := by rw [hcast]; exact hk
    exact_mod_cast this
  have hkpos : 0 < k.toNat := by omega
  let b : V → ℕ := fun v => G.degree v / k.toNat
  have hslack : ∀ v, G.degree v < (k.toNat + 1) * b v := by
    intro v
    have hminv : (k ^ 2 : ℤ) ≤ (G.degree v : ℤ) := by
      refine le_trans hmin ?_
      exact_mod_cast G.minDegree_le_degree v
    have hd2 : k.toNat * k.toNat ≤ G.degree v := by
      have hminv' : k * k ≤ (G.degree v : ℤ) := by simpa [pow_two] using hminv
      have : (k.toNat : ℤ) * k.toNat ≤ G.degree v := by
        rw [hcast]
        exact hminv'
      exact_mod_cast this
    have hq : k.toNat ≤ G.degree v / k.toNat :=
      (Nat.le_div_iff_mul_le hkpos).mpr hd2
    have hmod : G.degree v % k.toNat < k.toNat := Nat.mod_lt _ hkpos
    have hdiv : k.toNat * (G.degree v / k.toNat) + G.degree v % k.toNat = G.degree v :=
      Nat.div_add_mod _ _
    dsimp [b]
    nlinarith [hq, hmod, hdiv]
  obtain ⟨φ, hbφ⟩ := Gupta.gupta (n := Fintype.card G.edgeSet) G rfl hslack
  refine ⟨φ, ?_⟩
  intro v i
  have hcount : Gupta.colCount φ v i ≤ b v := hbφ v i
  have hmul : k * (Gupta.colCount φ v i : ℤ) ≤ k * (b v : ℤ) := by
    apply mul_le_mul_of_nonneg_left _ hk0
    exact_mod_cast hcount
  have hdle : k.toNat * (G.degree v / k.toNat) ≤ G.degree v := Nat.mul_div_le _ _
  have hkb : k * (b v : ℤ) ≤ G.degree v := by
    dsimp [b]
    rw [← hcast]
    exact_mod_cast hdle
  exact le_trans hmul hkb

namespace Src.S_arxiv_2309_16624

theorem card_filter_eq {n l : ℕ} (G : SimpleGraph (Fin n)) (c : G.edgeSet → Fin l)
    (c' : Sym2 (Fin n) → Fin l) (hc : ∀ e : G.edgeSet, c' e = c e) (v : Fin n) (i : Fin l) :
    ((G.neighborFinset v).filter fun w => c' s(v, w) = i).card =
      (Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)) ∧ c e = i)).card := by
  refine Finset.card_bij (fun w hw => ⟨s(v, w), G.mem_edgeSet.2
    ((G.mem_neighborFinset v w).1 (Finset.mem_filter.1 hw).1)⟩) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Sym2.mem_mk_left v w, ?_⟩
    rw [← hc]
    exact hw2
  · intro a _ b _ h
    exact Sym2.congr_right.1 (congrArg Subtype.val h)
  · intro e he
    obtain ⟨_, hv, hce⟩ := Finset.mem_filter.1 he
    obtain ⟨s, hs⟩ := e
    induction s using Sym2.inductionOn with
    | hf x y =>
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · refine ⟨y, Finset.mem_filter.2 ⟨(G.mem_neighborFinset _ y).2 hs, ?_⟩, rfl⟩
        rw [hc ⟨s(v, y), hs⟩]
        exact hce
      · refine ⟨x, Finset.mem_filter.2 ⟨(G.mem_neighborFinset _ x).2 (G.adj_symm hs), ?_⟩, ?_⟩
        · rw [hc ⟨s(v, x), G.mem_edgeSet.2 (G.adj_symm hs)⟩]
          have : (⟨s(v, x), G.mem_edgeSet.2 (G.adj_symm hs)⟩ : G.edgeSet) = ⟨s(x, v), hs⟩ :=
            Subtype.ext Sym2.eq_swap
          rw [this]
          exact hce
        · exact Subtype.ext Sym2.eq_swap

end Src.S_arxiv_2309_16624

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16624.main := by
  intro k n hk G inst hdeg
  have hinst : inst = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  subst hinst
  rcases isEmpty_or_nonempty (Fin n) with hV | hV
  · exact ⟨fun _ => 0, fun v => isEmptyElim v⟩
  have hmin : ((k : ℤ)) ^ (2 : ℕ) ≤ (G.minDegree : ℤ) := by
    exact_mod_cast G.le_minDegree_of_forall_le_degree _ hdeg
  obtain ⟨c, hc⟩ := Task.claim_holds (k : ℤ) (by exact_mod_cast hk) (Fin n) G hmin
  have hk' : (k : ℤ).toNat = k := Int.toNat_natCast k
  let c' : Sym2 (Fin n) → Fin (k + 1) := fun s =>
    if h : s ∈ G.edgeSet then Fin.cast (by rw [hk']) (c ⟨s, h⟩) else 0
  refine ⟨c', fun v i => ?_⟩
  have hcard := Src.S_arxiv_2309_16624.card_filter_eq G (fun e => Fin.cast (by rw [hk']) (c e)) c'
    (fun e => by simp [c', e.2]) v i
  rw [hcard]
  have h := hc v (Fin.cast (by rw [hk']) i)
  have hfilt : (Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)) ∧
      Fin.cast (by rw [hk']) (c e) = i)) =
      Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)) ∧
        c e = Fin.cast (by rw [hk']) i) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨h1, by simp⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h2]; simp⟩
  rw [hfilt]
  have h' : ((k : ℕ) : ℤ) * _ ≤ _ := h
  convert h' using 0
  norm_cast
  convert Iff.rfl
