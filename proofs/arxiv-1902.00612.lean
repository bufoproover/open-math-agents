import OMAStatements.S_arxiv_1902_00612

/-!
# Gallai-Ramsey numbers for rainbow paths

Source: https://arxiv.org/abs/1902.00612
Credit: @tbarton16

Conjecture 1: For every finite simple graph `H` with no isolated vertices
and every integer `k ≥ 3`, the Gallai-Ramsey number `gr_k(P₅ : H)` equals
the three-color Ramsey number `R₃(H)`. The graph `H` need not be connected.

For a positive integer `k`, the Gallai-Ramsey number `gr_k(G : H)` is the
least order `n` for which every edge coloring of `K_n` with at most `k`
colors contains a rainbow copy of `G` or a monochromatic copy of `H`.
The Ramsey number `R_k(H)` is the least order `n` for which every such
coloring contains a monochromatic copy of `H`.

Orders are natural numbers, allowing zero. The complete graph `K_n` has
vertices `Fin n`, and `P₅` is the path with vertices numbered from zero
through four and edges between consecutive vertices. An edge coloring
assigns a label from `Fin k` to each unordered edge; labels may be unused.
A copy is given by an injective adjacency-preserving vertex map and need
not be induced. Only the image edges of the copied graph count: they must
have pairwise distinct colors for a rainbow copy, or one common color
across the entire copy for a monochromatic copy. Having no isolated
vertices means that every vertex has a neighbor.
-/

namespace Src.S_arxiv_1902_00612

abbrev CompleteEdges (n : ℕ) :=
  ↥((SimpleGraph.completeGraph (Fin n)).edgeSet)

abbrev EdgeColoring (n k : ℕ) :=
  CompleteEdges n → Fin k

def copyEdges {V : Type*} {n : ℕ} {G : SimpleGraph V}
    (f : G.Copy (SimpleGraph.completeGraph (Fin n))) : Set (CompleteEdges n) :=
  {e | e.val ∈ Set.image (Sym2.map (fun v : V => f.toHom v)) G.edgeSet}

def HasMonochromaticCopy {V : Type*} {n k : ℕ}
    (H : SimpleGraph V) (c : EdgeColoring n k) : Prop :=
  ∃ f : H.Copy (SimpleGraph.completeGraph (Fin n)),
    ∃ a : Fin k, ∀ e ∈ copyEdges f, c e = a

def HasRainbowCopy {V : Type*} {n k : ℕ}
    (G : SimpleGraph V) (c : EdgeColoring n k) : Prop :=
  ∃ f : G.Copy (SimpleGraph.completeGraph (Fin n)),
    Set.InjOn c (copyEdges f)

noncomputable def ramseyNumber {V : Type*} (k : ℕ) (H : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∀ c : EdgeColoring n k, HasMonochromaticCopy H c}

noncomputable def gallaiRamseyNumber {V W : Type*}
    (k : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sInf {n : ℕ | ∀ c : EdgeColoring n k,
    HasRainbowCopy G c ∨ HasMonochromaticCopy H c}

def Claim : Prop :=
    ∀ (V : Type*) [Finite V] (H : SimpleGraph V) (k : ℕ),
      H.support = Set.univ → 3 ≤ k →
        gallaiRamseyNumber k (SimpleGraph.pathGraph 5) H = ramseyNumber 3 H 

end Src.S_arxiv_1902_00612

open SimpleGraph

namespace Src.S_arxiv_1902_00612

abbrev CE (V : Type) [Fintype V] := ↥((completeGraph V).edgeSet)

def copyEdgesG {U : Type} {V : Type} [Fintype V] {G : SimpleGraph U}
    (f : G.Copy (completeGraph V)) : Set (CE V) :=
  {e | e.val ∈ Set.image (Sym2.map (fun v : U => f.toHom v)) G.edgeSet}

def HasMonoG {U : Type} {V : Type} [Fintype V] {k : ℕ} (H : SimpleGraph U)
    (c : CE V → Fin k) : Prop :=
  ∃ f : H.Copy (completeGraph V), ∃ a : Fin k, ∀ e ∈ copyEdgesG f, c e = a

lemma copyEdgesG_eq_copyEdges {V : Type} {n : ℕ} {G : SimpleGraph V}
    (f : G.Copy (completeGraph (Fin n))) : copyEdgesG f = copyEdges f := rfl

lemma hasMonoG_iff {V : Type} {n k : ℕ} (H : SimpleGraph V) (c : EdgeColoring n k) :
    HasMonoG H c ↔ HasMonochromaticCopy H c := Iff.rfl

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

def selBound (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => k * selBound k s + 1

lemma select {V : Type} [Fintype V] [DecidableEq V] {k s : ℕ} (hk : 0 < k)
    (col : V → V → Fin k) (S : Finset V) (hS : selBound k s ≤ S.card) :
    ∃ v : Fin s → V, ∃ c : Fin s → Fin k, Function.Injective v ∧ (∀ i, v i ∈ S) ∧
      ∀ i j, i < j → col (v i) (v j) = c i := by
  induction s generalizing S with
  | zero =>
      refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ s ih =>
      have hcard : k * selBound k s + 1 ≤ S.card := by simpa [selBound] using hS
      have hne : S.Nonempty := by
        apply Finset.card_pos.mp
        omega
      obtain ⟨v0, hv0⟩ := hne
      let S' := S.erase v0
      have hS' : k * selBound k s ≤ S'.card := by
        have h := Finset.card_erase_of_mem hv0
        dsimp [S'] at h ⊢
        omega
      let F : V → Fin k := fun w => col v0 w
      have htne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      have hcardk : (Finset.univ : Finset (Fin k)).card * selBound k s ≤ S'.card := by
        simpa using hS'
      have hp := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := S') (t := Finset.univ)
        (f := F) (n := selBound k s) (fun w hw => Finset.mem_univ _) htne hcardk
      obtain ⟨c0, hc0, hFc⟩ := hp
      let Fiber := {w ∈ S' | F w = c0}
      have hFiber : selBound k s ≤ Fiber.card := by simpa [Fiber] using hFc
      obtain ⟨v', c', hv'inj, hv'mem, hv'col⟩ := ih Fiber hFiber
      refine ⟨Fin.cons v0 v', Fin.cons c0 c', ?_, ?_, ?_⟩
      · apply Fin.cons_injective_of_injective _ hv'inj
        intro hr
        obtain ⟨i, hi⟩ := hr
        have hmem := hv'mem i
        simp [Fiber, S'] at hmem
        exact hmem.1.1 hi
      · intro i
        cases i using Fin.cases with
        | zero => exact hv0
        | succ i =>
            have := hv'mem i
            simp [Fiber, S'] at this
            exact this.1.2
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact absurd hij (lt_irrefl _)
            | succ j =>
                have := hv'mem j
                simp [Fiber, S'] at this
                simpa [F] using this.2
        | succ i =>
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j =>
                have hij' : i < j := by simpa using hij
                simpa using hv'col i j hij'

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

lemma mem_copyEdgesG {U : Type} {V : Type} [Fintype V] {G : SimpleGraph U}
    (f : G.Copy (completeGraph V)) (e : CE V) :
    e ∈ copyEdgesG f ↔ ∃ u v, G.Adj u v ∧ e.val = Sym2.mk (f u) (f v) := by
  constructor
  · intro h
    obtain ⟨d, hd, hdeq⟩ := h
    revert hd hdeq
    refine Sym2.inductionOn d (fun u v hd hdeq => ?_)
    have hadj : G.Adj u v := by simpa using hd
    refine ⟨u, v, hadj, ?_⟩
    simpa using hdeq.symm
  · rintro ⟨u, v, hadj, he⟩
    refine ⟨Sym2.mk u v, ?_, ?_⟩
    · simpa using hadj
    · simpa using he.symm

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

lemma clique_ramsey {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    ∃ U, ∀ c : EdgeColoring U k, HasMonochromaticCopy (completeGraph (Fin r)) c := by
  let s := k * (r - 1) + 1
  refine ⟨selBound k s, ?_⟩
  intro c
  let col : Fin (selBound k s) → Fin (selBound k s) → Fin k := fun u v =>
    if h : u = v then ⟨0, hk⟩ else c ⟨Sym2.mk u v, by
      simp [h]⟩
  have hcol : ∀ u v, col u v = col v u := by
    intro u v
    by_cases h : u = v
    · simp [col, h]
    · have h' : v ≠ u := fun x => h x.symm
      simp [col, h, h', Sym2.eq_swap]
  obtain ⟨v, cs, hvinj, hvmem, hvcol⟩ := select (s := s) hk col Finset.univ (by simp)
  have hlt : (Finset.univ : Finset (Fin k)).card * (r - 1) < (Finset.univ : Finset (Fin s)).card := by
    simp [s]
  obtain ⟨a, ha, hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin s))) (t := (Finset.univ : Finset (Fin k))) (f := cs) (n := r - 1)
    (fun i hi => Finset.mem_univ _) hlt
  have hcard : r ≤ (Finset.filter (fun i : Fin s => cs i = a) Finset.univ).card := by
    have hf := hfiber
    omega
  let I : Finset (Fin s) := Finset.filter (fun i => cs i = a) Finset.univ
  have hIcard : Fintype.card (Fin r) ≤ Fintype.card {i // i ∈ I} := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hcard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hIcard
  let idx : Fin r → Fin s := fun i => (emb i).val
  have hidx : Function.Injective idx := by
    intro i j h
    apply emb.injective
    exact Subtype.ext h
  let w : Fin r → Fin (selBound k s) := fun i => v (idx i)
  have hwinj : Function.Injective w := hvinj.comp hidx
  let f : (completeGraph (Fin r)).Copy (completeGraph (Fin (selBound k s))) :=
    ⟨⟨w, fun {x y} h => by
        have hxy : x ≠ y := by simpa using h
        exact hwinj.ne hxy⟩, hwinj⟩
  refine ⟨f, a, ?_⟩
  intro e he
  have he' := (mem_copyEdgesG f e).mp he
  obtain ⟨i, j, hij, heq⟩ := he'
  have hfi : cs (idx i) = a := by
    have hmem := (emb i).property
    dsimp [I] at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hfj : cs (idx j) = a := by
    have hmem := (emb j).property
    dsimp [I] at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hneij : i ≠ j := by simpa using hij
  have hne : w i ≠ w j := hwinj.ne hneij
  have hce : c e = col (w i) (w j) := by
    unfold col
    rw [dif_neg hne]
    congr 1
    exact Subtype.ext heq
  rcases lt_or_gt_of_ne (hidx.ne hneij) with hlt' | hgt'
  · rw [hce, hvcol (idx i) (idx j) hlt', hfi]
  · rw [hce, hcol (w i) (w j), hvcol (idx j) (idx i) hgt', hfj]

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

abbrev HV (T : ℕ) := Fin 4 ⊕ (Fin T × Fin 2)

def Hgraph (T : ℕ) : SimpleGraph (HV T) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => a ≠ b
    | Sum.inr (p, i), Sum.inr (q, j) => p = q ∧ i ≠ j
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x with
    | inl a => cases y with
      | inl b => exact h.symm
      | inr b => exact h
    | inr a => cases y with
      | inl b => exact h
      | inr b =>
          rcases a with ⟨p, i⟩
          rcases b with ⟨q, j⟩
          exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl a => exact h rfl
    | inr a =>
        rcases a with ⟨p, i⟩
        exact h.2 rfl⟩

lemma Hgraph_adj_inl (T : ℕ) (a b : Fin 4) :
    (Hgraph T).Adj (Sum.inl a) (Sum.inl b) ↔ a ≠ b := Iff.rfl
lemma Hgraph_adj_inr (T : ℕ) (p q : Fin T) (i j : Fin 2) :
    (Hgraph T).Adj (Sum.inr (p, i)) (Sum.inr (q, j)) ↔ p = q ∧ i ≠ j := Iff.rfl
lemma Hgraph_adj_inl_inr (T : ℕ) (a : Fin 4) (b : Fin T × Fin 2) :
    ¬ (Hgraph T).Adj (Sum.inl a) (Sum.inr b) := fun h => h
lemma Hgraph_adj_inr_inl (T : ℕ) (a : Fin T × Fin 2) (b : Fin 4) :
    ¬ (Hgraph T).Adj (Sum.inr a) (Sum.inl b) := fun h => h

lemma Hgraph_card (T : ℕ) : Fintype.card (HV T) = 4 + 2 * T := by
  simp [HV]
  omega

lemma Hgraph_support (T : ℕ) : (Hgraph T).support = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [SimpleGraph.mem_support]
  cases x with
  | inl a =>
      obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin 4) (by simp) a
      exact ⟨Sum.inl b, (Hgraph_adj_inl T a b).mpr hb.symm⟩
  | inr a =>
      rcases a with ⟨p, i⟩
      obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin 2) (by simp) i
      exact ⟨Sum.inr (p, j), (Hgraph_adj_inr T p p i j).mpr ⟨rfl, hj.symm⟩⟩

lemma Hgraph_K4 (T : ℕ) : ∀ a b : Fin 4, a ≠ b → (Hgraph T).Adj (Sum.inl a) (Sum.inl b) := by
  intro a b h
  exact (Hgraph_adj_inl T a b).mpr h

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

lemma matching_or_cover {V : Type} [Fintype V] [DecidableEq V] (col : V → V → Fin 3)
    (c0 : Fin 3) (B : Finset V) {t : ℕ} (ht : 1 ≤ t) :
    (∃ M : Finset (V × V), M.card = t ∧
      (∀ p ∈ M, p.1 ≠ p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B ∧ col p.1 p.2 = c0) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)) ∨
    (∃ C : Finset V, C ⊆ B ∧ C.card ≤ 2 * (t - 1) ∧
      ∀ u v, u ∈ B → v ∈ B → u ∉ C → v ∉ C → u ≠ v → col u v ≠ c0) := by
  induction t, ht using Nat.le_induction with
  | base =>
      by_cases h : ∃ u v, u ∈ B ∧ v ∈ B ∧ u ≠ v ∧ col u v = c0
      · obtain ⟨u, v, hu, hv, hne, hcol⟩ := h
        left
        refine ⟨{(u, v)}, by simp, ?_, ?_⟩
        · intro p hp
          simp at hp
          subst hp
          exact ⟨hne, hu, hv, hcol⟩
        · intro p hp q hq hpq
          simp at hp hq
          subst hp; subst hq
          exact absurd rfl hpq
      · right
        refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
        intro u v hu hv huC hvC hne hcol
        exact h ⟨u, v, hu, hv, hne, hcol⟩
  | succ t ht ih =>
      rcases ih with hM | hC
      · obtain ⟨M, hMc, hMprop, hMdisj⟩ := hM
        let C := M.biUnion (fun p => {p.1, p.2})
        have hCcard : C.card ≤ 2 * t := by
          have h := Finset.card_biUnion_le_card_mul M (fun p => {p.1, p.2}) 2 (by
            intro p hp
            exact (Finset.card_insert_le _ _).trans (by simp))
          dsimp [C] at h ⊢
          omega
        by_cases hext : ∃ u v, u ∈ B ∧ v ∈ B ∧ u ∉ C ∧ v ∉ C ∧ u ≠ v ∧ col u v = c0
        · obtain ⟨u, v, hu, hv, huC, hvC, hne, hcol⟩ := hext
          left
          refine ⟨insert (u, v) M, ?_, ?_, ?_⟩
          · have hnot : (u, v) ∉ M := by
              intro hmem
              apply huC
              exact Finset.mem_biUnion.mpr ⟨(u, v), hmem, by simp⟩
            rw [Finset.card_insert_of_notMem hnot, hMc]
          · intro p hp
            simp at hp
            rcases hp with hp | hp
            · subst hp
              exact ⟨hne, hu, hv, hcol⟩
            · exact hMprop p hp
          · intro p hp q hq hpq
            simp at hp hq
            rcases hp with hp | hp <;> rcases hq with hq | hq
            · subst hp; subst hq
              exact absurd rfl hpq
            · subst hp
              have hqC : q.1 ∈ C := Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩
              have hqC2 : q.2 ∈ C := Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro h; dsimp at h; apply huC; rw [h]; exact hqC
              · intro h; dsimp at h; apply huC; rw [h]; exact hqC2
              · intro h; dsimp at h; apply hvC; rw [h]; exact hqC
              · intro h; dsimp at h; apply hvC; rw [h]; exact hqC2
            · subst hq
              have hpC : p.1 ∈ C := Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
              have hpC2 : p.2 ∈ C := Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro h; dsimp at h; apply huC; rw [← h]; exact hpC
              · intro h; dsimp at h; apply hvC; rw [← h]; exact hpC
              · intro h; dsimp at h; apply huC; rw [← h]; exact hpC2
              · intro h; dsimp at h; apply hvC; rw [← h]; exact hpC2
            · exact hMdisj p hp q hq hpq
        · right
          refine ⟨C, ?_, ?_, ?_⟩
          · intro x hx
            obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
            simp at hxp
            rcases hxp with hxp | hxp
            · exact hxp ▸ (hMprop p hp).2.1
            · exact hxp ▸ (hMprop p hp).2.2.1
          · simpa using hCcard
          · intro u v hu hv huC hvC hne hcol
            exact hext ⟨u, v, hu, hv, huC, hvC, hne, hcol⟩
      · right
        obtain ⟨C, hCB, hCcard, hCcover⟩ := hC
        refine ⟨C, hCB, ?_, hCcover⟩
        omega

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

lemma Hcopy {V : Type} [Fintype V] [DecidableEq V] {T : ℕ}
    (f4 : (completeGraph (Fin 4)).Copy (completeGraph V))
    (M : Finset (V × V)) (hMc : M.card = T)
    (hMprop : ∀ p ∈ M, p.1 ≠ p.2)
    (hMdisj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (hAB : ∀ p ∈ M, ∀ i, p.1 ≠ f4 i ∧ p.2 ≠ f4 i) :
    ∃ f : (Hgraph T).Copy (completeGraph V), ∃ mp : Fin T → V × V,
    (∀ p, mp p ∈ M) ∧ (∀ a, f (Sum.inl a) = f4 a) ∧
    (∀ p j, f (Sum.inr (p, j)) = if j = 0 then (mp p).1 else (mp p).2) := by
  have hcard : Fintype.card {p // p ∈ M} = T := by simpa using hMc
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let mq : Fin T → V × V := fun p => (e p).val
  have hmq : ∀ p, mq p ∈ M := fun p => (e p).property
  have hmqinj : Function.Injective mq := by
    intro p q h
    apply e.injective
    exact Subtype.ext h
  let hmap : HV T → V := fun x => match x with
    | Sum.inl a => f4 a
    | Sum.inr (p, j) => if j = 0 then (mq p).1 else (mq p).2
  have hmap_inl : ∀ a, hmap (Sum.inl a) = f4 a := fun a => rfl
  have hmap_inr : ∀ p j, hmap (Sum.inr (p, j)) = if j = 0 then (mq p).1 else (mq p).2 := fun p j => rfl
  refine ⟨⟨⟨hmap, ?_⟩, ?_⟩, mq, hmq, ?_, ?_⟩
  · intro x y hxy
    cases x with
    | inl a => cases y with
      | inl b =>
          have hab : a ≠ b := (Hgraph_adj_inl T a b).mp hxy
          have hne : f4 a ≠ f4 b := fun h => hab (f4.injective' h)
          exact hne
      | inr b => exact False.elim ((Hgraph_adj_inl_inr T a b) hxy)
    | inr a => cases y with
      | inl b => exact False.elim ((Hgraph_adj_inr_inl T a b) hxy)
      | inr b =>
          rcases a with ⟨p, i⟩
          rcases b with ⟨q, j⟩
          have hpq := (Hgraph_adj_inr T p q i j).mp hxy
          rcases hpq with ⟨hpq, hij⟩
          subst q
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · simpa [hmap] using hMprop (mq p) (hmq p)
          · simpa [hmap] using fun h => hMprop (mq p) (hmq p) h.symm
          · exact absurd rfl hij
  · intro x y hxy
    cases x with
    | inl a => cases y with
      | inl b =>
          exact congrArg Sum.inl (f4.injective' hxy)
      | inr b =>
          rcases b with ⟨p, j⟩
          exfalso
          by_cases hj : j = 0
          · exact (hAB (mq p) (hmq p) a).1 (by simpa [hmap, hj] using hxy.symm)
          · exact (hAB (mq p) (hmq p) a).2 (by simpa [hmap, hj] using hxy.symm)
    | inr a => cases y with
      | inl b =>
          rcases a with ⟨p, j⟩
          exfalso
          by_cases hj : j = 0
          · exact (hAB (mq p) (hmq p) b).1 (by simpa [hmap, hj] using hxy)
          · exact (hAB (mq p) (hmq p) b).2 (by simpa [hmap, hj] using hxy)
      | inr b =>
          rcases a with ⟨p, i⟩
          rcases b with ⟨q, j⟩
          by_cases hpq : p = q
          · subst q
            fin_cases i <;> fin_cases j
            · rfl
            · exfalso
              apply hMprop (mq p) (hmq p)
              simpa [hmap] using hxy
            · exfalso
              apply hMprop (mq p) (hmq p)
              exact (by simpa [hmap] using hxy : (mq p).2 = (mq p).1).symm
            · rfl
          · exfalso
            have hne : mq p ≠ mq q := fun h => hpq (hmqinj h)
            have hd := hMdisj (mq p) (hmq p) (mq q) (hmq q) hne
            fin_cases i <;> fin_cases j
            · exact hd.1 (by simpa [hmap] using hxy)
            · exact hd.2.1 (by simpa [hmap] using hxy)
            · exact hd.2.2.1 (by simpa [hmap] using hxy)
            · exact hd.2.2.2 (by simpa [hmap] using hxy)
  · intro a
    rfl
  · intro p j
    rfl

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

def edgeMap {V W : Type} [Fintype V] [Fintype W] (e : V ↪ W) : CE V → CE W := fun e0 =>
  ⟨Sym2.map e e0.val, by
    obtain ⟨val, prop⟩ := e0
    refine Sym2.inductionOn val (fun u v h => ?_) prop
    have hne : u ≠ v := by simpa using h
    exact e.injective.ne hne⟩

lemma HasMonoG_mono {U : Type} {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    {H : SimpleGraph U} {N : ℕ}
    (hU : ∀ c : EdgeColoring N k, HasMonochromaticCopy H c)
    (hcard : N ≤ Fintype.card V) (c : CE V → Fin k) : HasMonoG H c := by
  have hcard' : Fintype.card (Fin N) ≤ Fintype.card V := by simpa using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard'
  let c' : EdgeColoring N k := fun e0 => c (edgeMap e e0)
  obtain ⟨f', a, hf'⟩ := hU c'
  let f : H.Copy (completeGraph V) :=
    ⟨(Embedding.completeGraph e).toHom.comp f'.toHom,
      (Embedding.completeGraph e).injective.comp f'.injective'⟩
  refine ⟨f, a, ?_⟩
  intro e0 he0
  obtain ⟨u, v, hadj, heq⟩ := (mem_copyEdgesG f e0).mp he0
  have hmem : (⟨Sym2.mk (f' u) (f' v), by
      exact f'.injective'.ne hadj.ne⟩ : CE (Fin N)) ∈ copyEdgesG f' := by
    exact (mem_copyEdgesG f' _).mpr ⟨u, v, hadj, rfl⟩
  have hce : c e0 = c' ⟨Sym2.mk (f' u) (f' v), by
      exact f'.injective'.ne hadj.ne⟩ := by
    apply congrArg c
    apply Subtype.ext
    simpa [edgeMap, show ∀ u, f u = e (f' u) from fun u => rfl] using heq
  rw [hce]
  exact hf' _ hmem

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

lemma HasMonoG_map {U : Type} {V W : Type} [Fintype V] [Fintype W] {k : ℕ}
    {H : SimpleGraph U} (e : V ↪ W) (c : CE W → Fin k)
    (h : HasMonoG H (fun e0 => c (edgeMap e e0))) : HasMonoG H c := by
  obtain ⟨f', a, hf'⟩ := h
  let f : H.Copy (completeGraph W) :=
    ⟨(Embedding.completeGraph e).toHom.comp f'.toHom,
      (Embedding.completeGraph e).injective.comp f'.injective'⟩
  refine ⟨f, a, ?_⟩
  intro e0 he0
  obtain ⟨u, v, hadj, heq⟩ := (mem_copyEdgesG f e0).mp he0
  have hmem : (⟨Sym2.mk (f' u) (f' v), by
      exact f'.injective'.ne hadj.ne⟩ : CE V) ∈ copyEdgesG f' := by
    exact (mem_copyEdgesG f' _).mpr ⟨u, v, hadj, rfl⟩
  have hce : c e0 = c (edgeMap e ⟨Sym2.mk (f' u) (f' v), by
      exact f'.injective'.ne hadj.ne⟩) := by
    apply congrArg c
    apply Subtype.ext
    simpa [edgeMap, show ∀ u, f u = e (f' u) from fun u => rfl] using heq
  rw [hce]
  exact hf' _ hmem

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

lemma aux_n {T U : ℕ} (hT : 1 ≤ T)
    (hU : ∀ c : EdgeColoring U 3, HasMonochromaticCopy (completeGraph (Fin 4)) c)
    (n : ℕ) : ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Finset (Fin 3)),
    C.card = n → C.Nonempty →
    max (4 + 2 * T) U + (C.card - 1) * (2 * T + 2) ≤ Fintype.card V →
    ∀ c : CE V → Fin 3, (∀ e, c e ∈ C) → HasMonoG (Hgraph T) c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro V inst1 inst2 C hcard hC hN c hc
      by_cases hle : n ≤ 1
      · have hn1 : n = 1 := by
          have := Finset.card_pos.mpr hC
          omega
        have hm : 4 + 2 * T ≤ Fintype.card V := by
          have := le_max_left (4 + 2 * T) U
          omega
        have hcardHV : Fintype.card (HV T) = 4 + 2 * T := Hgraph_card T
        obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hcardHV.trans_le hm)
        let f : (Hgraph T).Copy (completeGraph V) :=
          ⟨⟨e, fun {x y} h => e.injective.ne h.ne⟩, e.injective⟩
        obtain ⟨c0, hCc⟩ := Finset.card_eq_one.mp (hcard.trans hn1)
        refine ⟨f, c0, ?_⟩
        intro e0 he0
        have := hc e0
        rw [hCc] at this
        exact Finset.mem_singleton.mp this
      · have hgt : 2 ≤ n := by omega
        let m := 4 + 2 * T
        let s := 2 * T + 2
        have hVU : U ≤ Fintype.card V := by
          have h1 := le_max_right m U
          have h2 := Nat.le_add_right (max m U) ((C.card - 1) * s)
          exact le_trans h1 (le_trans h2 hN)
        obtain ⟨f4, cF, hf4⟩ := HasMonoG_mono hU hVU c
        have hcF : cF ∈ C := by
          let e01 : CE V := ⟨Sym2.mk (f4 0) (f4 1), by
            exact f4.injective'.ne (by decide : (0 : Fin 4) ≠ 1)⟩
          have hmem : e01 ∈ copyEdgesG f4 := (mem_copyEdgesG f4 e01).mpr ⟨0, 1, by simp, rfl⟩
          have := hf4 e01 hmem
          rw [← this]
          exact hc e01
        let C' := C.erase cF
        have hcard' : C'.card = n - 1 := by rw [Finset.card_erase_of_mem hcF, hcard]
        have hC' : C'.Nonempty := by
          apply Finset.card_pos.mp
          omega
        let col : V → V → Fin 3 := fun u v => if h : u = v then cF else c ⟨Sym2.mk u v, by
          simp [h]⟩
        have hcol : ∀ u v, col u v = col v u := by
          intro u v
          by_cases h : u = v
          · simp [col, h]
          · have h' : v ≠ u := fun x => h x.symm
            simp [col, h, h', Sym2.eq_swap]
        let A := Finset.univ.image f4
        have hAcard : A.card = 4 := by
          dsimp [A]
          have hinj : Function.Injective (⇑f4) := f4.injective'
          rw [Finset.card_image_of_injective _ hinj]
          simp
        let B := Finset.univ \ A
        rcases matching_or_cover col cF B hT with hM | hCov
        · obtain ⟨M, hMc, hMprop, hMdisj⟩ := hM
          have hAB : ∀ p ∈ M, ∀ i, p.1 ≠ f4 i ∧ p.2 ≠ f4 i := by
            intro p hp i
            have hpB := (hMprop p hp).2
            have hpB1 := hpB.1
            have hpB2 := hpB.2.1
            simp [B] at hpB1 hpB2
            constructor
            · intro h
              apply hpB1
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩
            · intro h
              apply hpB2
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩
          obtain ⟨fH, mp, hmp, hf_inl, hf_inr⟩ :=
            Hcopy f4 M hMc (fun p hp => (hMprop p hp).1) hMdisj hAB
          refine ⟨fH, cF, ?_⟩
          intro e he
          obtain ⟨u, v, hadj, heq⟩ := (mem_copyEdgesG fH e).mp he
          cases u with
          | inl a => cases v with
            | inl b =>
                have hab := (Hgraph_adj_inl T a b).mp hadj
                let eF : CE V := ⟨Sym2.mk (f4 a) (f4 b), by
                  exact f4.injective'.ne hab⟩
                have hmemF : eF ∈ copyEdgesG f4 := (mem_copyEdgesG f4 eF).mpr ⟨a, b, by
                  simpa using hab, rfl⟩
                have hcF' := hf4 eF hmemF
                have hee : e = eF := by
                  apply Subtype.ext
                  simpa [eF, hf_inl] using heq
                rw [hee]
                exact hcF'
            | inr b => exact False.elim ((Hgraph_adj_inl_inr T a b) hadj)
          | inr a => cases v with
            | inl b => exact False.elim ((Hgraph_adj_inr_inl T a b) hadj)
            | inr b =>
                rcases a with ⟨p, i⟩
                rcases b with ⟨q, j⟩
                have hpq := (Hgraph_adj_inr T p q i j).mp hadj
                rcases hpq with ⟨hpq, hij⟩
                subst q
                have hmpM := hmp p
                have hcolM := (hMprop (mp p) hmpM).2.2.2
                have hneM := (hMprop (mp p) hmpM).1
                fin_cases i <;> fin_cases j
                · exact absurd rfl hij
                · have hce : c e = col (mp p).1 (mp p).2 := by
                    unfold col
                    rw [dif_neg hneM]
                    apply congrArg c
                    apply Subtype.ext
                    simpa [hf_inr] using heq
                  rw [hce, hcolM]
                · have hce : c e = col (mp p).2 (mp p).1 := by
                    unfold col
                    rw [dif_neg (fun h => hneM h.symm)]
                    apply congrArg c
                    apply Subtype.ext
                    simpa [hf_inr] using heq
                  rw [hce, hcol, hcolM]
                · exact absurd rfl hij
        · obtain ⟨C0, hC0B, hC0card, hC0cover⟩ := hCov
          let S := A ∪ C0
          have hScard : S.card ≤ s := by
            have hunion := Finset.card_union_le A C0
            dsimp [S, s]
            omega
          let D := {v // v ∉ S}
          let eD : D ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          have hDcard : Fintype.card D = Fintype.card V - S.card := by
            rw [Fintype.card_subtype]
            have hfilter : (Finset.univ.filter (fun v => v ∉ S)) = Finset.univ \ S := by
              ext x
              simp
            rw [hfilter, Finset.card_univ_sdiff]
          have hmul : (n - 1) * s = (n - 2) * s + s := by
            have : n - 1 = (n - 2) + 1 := by omega
            rw [this, Nat.add_mul, one_mul]
          have hN' : max m U + (C'.card - 1) * s ≤ Fintype.card D := by
            have hN2 : max m U + (n - 1) * s ≤ Fintype.card V := by
              rw [← hcard]
              exact hN
            have h1 : max m U + (n - 2) * s + s ≤ Fintype.card V := by
              dsimp [s] at hmul hN2 ⊢
              have hassoc : max m U + (n - 2) * s + s = max m U + ((n - 2) * s + s) := Nat.add_assoc _ _ _
              dsimp [s] at hassoc hmul hN2 ⊢
              rw [hassoc, ← hmul]
              exact hN2
            have hsub : max m U + (n - 2) * s ≤ Fintype.card V - S.card := by
              omega
            rw [hcard', hDcard]
            have hn2 : n - 1 - 1 = n - 2 := by omega
            rw [hn2]
            exact hsub
          let cD : CE D → Fin 3 := fun e => c (edgeMap eD e)
          have hcD : ∀ e, cD e ∈ C' := by
            intro e
            obtain ⟨val, prop⟩ := e
            refine Sym2.inductionOn val (fun x y h => ?_) prop
            have hne : x ≠ y := by simpa using h
            have hxS : x.val ∉ S := x.property
            have hyS : y.val ∉ S := y.property
            have hxB : x.val ∈ B := by
              simp [B]
              intro hxA
              exact hxS (Finset.mem_union_left _ hxA)
            have hyB : y.val ∈ B := by
              simp [B]
              intro hyA
              exact hyS (Finset.mem_union_left _ hyA)
            have hxC0 : x.val ∉ C0 := fun hh => hxS (Finset.mem_union_right _ hh)
            have hyC0 : y.val ∉ C0 := fun hh => hyS (Finset.mem_union_right _ hh)
            have hneV : x.val ≠ y.val := fun hxy => hne (Subtype.ext hxy)
            have hcov := hC0cover x.val y.val hxB hyB hxC0 hyC0 hneV
            have hcedge : cD ⟨Sym2.mk x y, h⟩ = col x.val y.val := by
              unfold col cD
              rw [dif_neg hneV]
              apply congrArg c
              apply Subtype.ext
              rfl
            have hnec : cD ⟨Sym2.mk x y, h⟩ ≠ cF := by
              intro he
              apply hcov
              rw [← hcedge]
              exact he
            exact Finset.mem_erase.mpr ⟨hnec, hc _⟩
          have hIH := ih (n - 1) (by omega) (V := D) (C := C') hcard' hC' hN' cD hcD
          exact HasMonoG_map eD c hIH

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

lemma path_edge_injective {V : Type} [Fintype V] [DecidableEq V] {f : Fin 5 → V}
    (hf : Function.Injective f) :
    Function.Injective (fun i : Fin 4 =>
      (⟨Sym2.mk (f i.castSucc) (f i.succ), by
        exact hf.ne (Fin.ne_of_lt ((Fin.castSucc_lt_succ (i := i))))⟩ : CE V)) := by
  intro i j hij
  have hval := congrArg Subtype.val hij
  dsimp at hval
  rw [Sym2.eq_iff] at hval
  rcases hval with h | h
  · apply Fin.castSucc_injective _
    apply hf
    exact h.1
  · have h1 := congrArg Fin.val (hf h.1)
    have h2 := congrArg Fin.val (hf h.2)
    dsimp at h1 h2
    omega

lemma exists_pair_of_unique_change {α : Type} (p : Fin 5 → α)
    (h : ∀ i j : Fin 4, p i.castSucc ≠ p i.succ → p j.castSucc ≠ p j.succ → i = j) :
    ∃ i j : Fin 4, i < j ∧ p i.castSucc = p i.succ ∧ p j.castSucc = p j.succ ∧
      p i.castSucc = p j.castSucc := by
  by_cases h01 : p (0 : Fin 5) = p (1 : Fin 5)
  · by_cases h12 : p (1 : Fin 5) = p (2 : Fin 5)
    · exact ⟨0, 1, by decide, h01, h12, h01⟩
    · have h23 : p (2 : Fin 5) = p (3 : Fin 5) := by
        by_contra hne
        have := h 1 2 h12 hne
        exact absurd this (by decide)
      have h34 : p (3 : Fin 5) = p (4 : Fin 5) := by
        by_contra hne
        have := h 1 3 h12 hne
        exact absurd this (by decide)
      exact ⟨2, 3, by decide, h23, h34, h23⟩
  · have h12 : p (1 : Fin 5) = p (2 : Fin 5) := by
      by_contra hne
      have := h 0 1 h01 hne
      exact absurd this (by decide)
    have h23 : p (2 : Fin 5) = p (3 : Fin 5) := by
      by_contra hne
      have := h 0 2 h01 hne
      exact absurd this (by decide)
    exact ⟨1, 2, by decide, h12, h23, h12⟩

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

lemma explicit_coloring {T R : ℕ} (hT : 1 ≤ T) (hR3p : R ≤ 3 * (2 * T + 3)) :
    ∃ c : EdgeColoring R 4, ¬ HasMonochromaticCopy (Hgraph T) c ∧
      ¬ HasRainbowCopy (pathGraph 5) c := by
  let p := 2 * T + 3
  have hp : 0 < p := by omega
  have hR3p' : R ≤ 3 * p := by simpa [p] using hR3p
  let part : Fin R → Fin 3 := fun v => ⟨v.val / p, by
    have hv := v.isLt
    have hlt : v.val < p * 3 := by omega
    exact Nat.div_lt_of_lt_mul hlt⟩
  let internal : Fin 3 → Fin 4 := fun r => ⟨r.val + 1, by omega⟩
  let cfun : Sym2 (Fin R) → Fin 4 := Sym2.lift
    ⟨fun u v => if part u = part v then internal (part u) else 0, by
      intro u v
      by_cases h : part u = part v
      · simp [h]
      · have h' : part v ≠ part u := fun x => h x.symm
        simp [h, h']⟩
  let c : EdgeColoring R 4 := fun e => cfun e.val
  have hcolor : ∀ u v (e : CompleteEdges R), e.val = Sym2.mk u v →
      c e = if part u = part v then internal (part u) else 0 := by
    intro u v e he
    dsimp [c]
    rw [he]
    simp [cfun]
  have hinternal : ∀ r : Fin 3, internal r ≠ 0 := by
    intro r
    simp [internal]
  have hpartcard : ∀ r : Fin 3, Fintype.card {v : Fin R // part v = r} ≤ p := by
    intro r
    let g : {v : Fin R // part v = r} → Fin p := fun v => ⟨v.val.val - r.val * p, by
      have hpart := congrArg Fin.val v.property
      dsimp [part] at hpart
      have hdiv := Nat.div_add_mod v.val.val p
      have hmod := Nat.mod_lt v.val.val hp
      have hpr : p * (v.val.val / p) = r.val * p := by
        rw [hpart]
        exact Nat.mul_comm _ _
      omega⟩
    have hcard := Fintype.card_le_of_injective g ?_
    simpa using hcard
    intro x y hxy
    apply Subtype.ext
    apply Fin.ext
    have hxpart := congrArg Fin.val x.property
    have hypart := congrArg Fin.val y.property
    dsimp [part] at hxpart hypart
    have hxdiv := Nat.div_add_mod x.val.val p
    have hydiv := Nat.div_add_mod y.val.val p
    have hxmod := Nat.mod_lt x.val.val hp
    have hymod := Nat.mod_lt y.val.val hp
    have hxle := Nat.div_mul_le_self x.val.val p
    have hyle := Nat.div_mul_le_self y.val.val p
    rw [hxpart] at hxle
    rw [hypart] at hyle
    have hxy' := congrArg Fin.val hxy
    dsimp [g] at hxy'
    omega
  refine ⟨c, ?_, ?_⟩
  · -- no monochromatic H
    intro hmono
    obtain ⟨f, a, hall⟩ := hmono
    by_cases ha0 : a = 0
    · have hdiff : ∀ u v, (Hgraph T).Adj u v → part (f u) ≠ part (f v) := by
        intro u v hadj hpeq
        let e : CompleteEdges R := ⟨Sym2.mk (f u) (f v), by
          exact f.injective'.ne hadj.ne⟩
        have hmem : e ∈ copyEdges f := (mem_copyEdgesG f e).mpr ⟨u, v, hadj, rfl⟩
        have hce := hall e hmem
        have hcol := hcolor (f u) (f v) e rfl
        rw [hcol] at hce
        simp [hpeq, ha0] at hce
        exact hinternal _ hce
      obtain ⟨i, j, hij, hpart⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin 4 => part (f (Sum.inl i))) (by simp)
      exact hdiff (Sum.inl i) (Sum.inl j) (Hgraph_K4 T i j hij) hpart
    · let r : Fin 3 := ⟨a.val - 1, by omega⟩
      have hvr : ∀ v, part (f v) = r := by
        intro v
        have hsupp : v ∈ (Hgraph T).support := by
          rw [Hgraph_support T]
          trivial
        rw [SimpleGraph.mem_support] at hsupp
        obtain ⟨w, hw⟩ := hsupp
        let e : CompleteEdges R := ⟨Sym2.mk (f v) (f w), by
          exact f.injective'.ne hw.ne⟩
        have hmem : e ∈ copyEdges f := (mem_copyEdgesG f e).mpr ⟨v, w, hw, rfl⟩
        have hce := hall e hmem
        have hcol := hcolor (f v) (f w) e rfl
        rw [hcol] at hce
        by_cases hpeq : part (f v) = part (f w)
        · have := congrArg Fin.val hce
          simp [hpeq, internal] at this
          apply Fin.ext
          dsimp [r]
          omega
        · simp [hpeq] at hce
          exact absurd hce.symm ha0
      let g : HV T → {v : Fin R // part v = r} := fun v => ⟨f v, hvr v⟩
      have hginj : Function.Injective g := by
        intro x y hxy
        apply f.injective'
        exact congrArg Subtype.val hxy
      have hcardle := Fintype.card_le_of_injective g hginj
      rw [Hgraph_card T] at hcardle
      have := hpartcard r
      omega
  · -- no rainbow P5
    intro hrain
    obtain ⟨f, hinj⟩ := hrain
    let p5 : Fin 5 → Fin R := fun i => f i
    have hf5inj : Function.Injective p5 := f.injective'
    have hedgeinj := path_edge_injective (f := p5) hf5inj
    let edge : Fin 4 → CompleteEdges R := fun i =>
      ⟨Sym2.mk (p5 i.castSucc) (p5 i.succ), by
        exact hf5inj.ne (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := i)))⟩
    have hedgemem : ∀ i, edge i ∈ copyEdges f := by
      intro i
      apply (mem_copyEdgesG f (edge i)).mpr
      refine ⟨i.castSucc, i.succ, ?_, rfl⟩
      simp [pathGraph_adj]
    have hunique : ∀ i j : Fin 4,
        part (p5 i.castSucc) ≠ part (p5 i.succ) →
        part (p5 j.castSucc) ≠ part (p5 j.succ) → i = j := by
      intro i j hi hj
      by_contra hij
      have hne : edge i ≠ edge j := fun h => hij (hedgeinj h)
      have hci : c (edge i) = 0 := by
        have hcol := hcolor (p5 i.castSucc) (p5 i.succ) (edge i) rfl
        rw [hcol]
        simp [hi]
      have hcj : c (edge j) = 0 := by
        have hcol := hcolor (p5 j.castSucc) (p5 j.succ) (edge j) rfl
        rw [hcol]
        simp [hj]
      exact hne (hinj (hedgemem i) (hedgemem j) (hci.trans hcj.symm))
    obtain ⟨i, j, hij, hi, hj, hpart⟩ := exists_pair_of_unique_change
      (fun i => part (p5 i)) hunique
    have hne : edge i ≠ edge j := fun h => (ne_of_lt hij) (hedgeinj h)
    have hci : c (edge i) = internal (part (p5 i.castSucc)) := by
      have hcol := hcolor (p5 i.castSucc) (p5 i.succ) (edge i) rfl
      rw [hcol]
      simp [hi]
    have hcj : c (edge j) = internal (part (p5 j.castSucc)) := by
      have hcol := hcolor (p5 j.castSucc) (p5 j.succ) (edge j) rfl
      rw [hcol]
      simp [hj]
    apply hne
    apply hinj (hedgemem i) (hedgemem j)
    rw [hci, hcj, hpart]

end Src.S_arxiv_1902_00612

namespace Src.S_arxiv_1902_00612

lemma cast_coloring {T n : ℕ} (c3 : EdgeColoring n 3)
    (hnoc : ¬ HasMonochromaticCopy (Hgraph T) c3) :
    ∃ c4 : EdgeColoring n 4, ¬ HasMonochromaticCopy (Hgraph T) c4 ∧
      ¬ HasRainbowCopy (pathGraph 5) c4 := by
  let c4 : EdgeColoring n 4 := fun e => ⟨(c3 e).val, by
    have := (c3 e).isLt
    omega⟩
  refine ⟨c4, ?_, ?_⟩
  · intro hmono
    obtain ⟨f, a4, hall⟩ := hmono
    let e01 : CompleteEdges n := ⟨Sym2.mk (f (Sum.inl 0)) (f (Sum.inl 1)), by
      exact f.injective'.ne (by
        have := (Hgraph_K4 T 0 1 (by decide)).ne
        exact this)⟩
    have hmem : e01 ∈ copyEdges f := (mem_copyEdgesG f e01).mpr ⟨Sum.inl 0, Sum.inl 1,
      Hgraph_K4 T 0 1 (by decide), by dsimp [e01]⟩
    have hce := hall e01 hmem
    have hlt : a4.val < 3 := by
      have := congrArg Fin.val hce
      dsimp [c4] at this
      rw [← this]
      exact (c3 e01).isLt
    let a3 : Fin 3 := ⟨a4.val, hlt⟩
    apply hnoc
    refine ⟨f, a3, ?_⟩
    intro e he
    have := hall e he
    apply Fin.ext
    have := congrArg Fin.val this
    dsimp [c4, a3] at this ⊢
    exact this
  · intro hrain
    obtain ⟨f, hinj⟩ := hrain
    let p5 : Fin 5 → Fin n := fun i => f i
    have hf5inj : Function.Injective p5 := f.injective'
    have hedgeinj := path_edge_injective (f := p5) hf5inj
    let edge : Fin 4 → CompleteEdges n := fun i =>
      ⟨Sym2.mk (p5 i.castSucc) (p5 i.succ), by
        exact hf5inj.ne (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := i)))⟩
    have hedgemem : ∀ i, edge i ∈ copyEdges f := by
      intro i
      apply (mem_copyEdgesG f (edge i)).mpr
      refine ⟨i.castSucc, i.succ, ?_, rfl⟩
      simp [pathGraph_adj]
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin 4 => c3 (edge i)) (by simp)
    have hne : edge i ≠ edge j := fun h => hij (hedgeinj h)
    apply hne
    apply hinj (hedgemem i) (hedgemem j)
    apply Fin.ext
    dsimp [c4]
    exact congrArg Fin.val heq

lemma copyEdges_comp_iso {α β : Type*} {H : SimpleGraph α} {H' : SimpleGraph β}
    (i : H ≃g H') {n : ℕ} (f : H'.Copy (completeGraph (Fin n))) :
    copyEdges (f.comp i.toCopy) = copyEdges f := by
  have hmap : Set.image (Sym2.map (fun v => (f.comp i.toCopy) v)) H.edgeSet =
      Set.image (Sym2.map (fun v => f v)) H'.edgeSet := by
    have hfun : (fun v => (f.comp i.toCopy) v) = (fun v => f (i v)) := rfl
    rw [hfun]
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      exact ⟨Sym2.map (i : α → β) e', i.map_mem_edgeSet_iff.mpr he', by
        simp [Sym2.map_map]⟩
    · rintro ⟨e', he', rfl⟩
      refine ⟨Sym2.map (i.symm : β → α) e', i.symm.map_mem_edgeSet_iff.mpr he', ?_⟩
      simp [Sym2.map_map]
  dsimp [copyEdges]
  rw [hmap]

lemma hasMono_congr_iso {α β : Type*} {H : SimpleGraph α} {H' : SimpleGraph β}
    (i : H ≃g H') {n k : ℕ} (c : EdgeColoring n k) :
    HasMonochromaticCopy H c ↔ HasMonochromaticCopy H' c := by
  constructor
  · rintro ⟨f, a, hf⟩
    exact ⟨f.comp i.symm.toCopy, a, by
      have := copyEdges_comp_iso i.symm f
      rwa [this]⟩
  · rintro ⟨f, a, hf⟩
    exact ⟨f.comp i.toCopy, a, by
      have := copyEdges_comp_iso i f
      rwa [this]⟩

lemma ramseyNumber_congr_iso {α β : Type*} {H : SimpleGraph α} {H' : SimpleGraph β}
    (i : H ≃g H') (k : ℕ) : ramseyNumber k H = ramseyNumber k H' := by
  dsimp [ramseyNumber]
  congr 1
  ext n
  dsimp
  constructor
  · intro h c
    exact (hasMono_congr_iso i c).mp (h c)
  · intro h c
    exact (hasMono_congr_iso i c).mpr (h c)

lemma gallaiRamseyNumber_congr_iso {α β γ : Type*} {H : SimpleGraph α} {H' : SimpleGraph β}
    (i : H ≃g H') (k : ℕ) (G : SimpleGraph γ) :
    gallaiRamseyNumber k G H = gallaiRamseyNumber k G H' := by
  dsimp [gallaiRamseyNumber]
  congr 1
  ext n
  dsimp
  constructor
  · intro h c
    rcases h c with hr | hm
    · exact Or.inl hr
    · exact Or.inr ((hasMono_congr_iso i c).mp hm)
  · intro h c
    rcases h c with hr | hm
    · exact Or.inl hr
    · exact Or.inr ((hasMono_congr_iso i c).mpr hm)

lemma support_iso {α β : Type*} {H : SimpleGraph α} {H' : SimpleGraph β}
    (i : H ≃g H') (hH : H.support = Set.univ) : H'.support = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  obtain ⟨u, rfl⟩ := i.surjective v
  rw [SimpleGraph.mem_support]
  have hu : u ∈ H.support := by
    rw [hH]
    trivial
  rw [SimpleGraph.mem_support] at hu
  obtain ⟨w, hw⟩ := hu
  exact ⟨i w, i.map_adj_iff.mpr hw⟩

end Src.S_arxiv_1902_00612

open Src.S_arxiv_1902_00612

theorem Task.claim_fails : ¬ Src.S_arxiv_1902_00612.Claim := by
  intro hclaim
  obtain ⟨U, hU⟩ := clique_ramsey (k := 3) (r := 4) (by decide) (by decide)
  let T := U + 10
  have hT : 1 ≤ T := by omega
  let m := 4 + 2 * T
  let s := 2 * T + 2
  let N := m + 2 * s
  have hmU : max m U = m := by
    apply max_eq_left
    dsimp [m, T]
    omega
  have hNmem : N ∈ {n : ℕ | ∀ c : EdgeColoring n 3, HasMonochromaticCopy (Hgraph T) c} := by
    intro c
    have hN : max m U + ((Finset.univ : Finset (Fin 3)).card - 1) * s ≤ Fintype.card (Fin N) := by
      rw [hmU]
      have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
      rw [hcard]
      have hcf : Fintype.card (Fin N) = N := Fintype.card_fin N
      rw [hcf]
    have h := aux_n hT hU 3 (V := Fin N) (C := (Finset.univ : Finset (Fin 3))) (by simp) (by simp) hN c (by simp)
    exact (hasMonoG_iff (Hgraph T) c).mp h
  have hRamseyNonempty : {n : ℕ | ∀ c : EdgeColoring n 3, HasMonochromaticCopy (Hgraph T) c}.Nonempty :=
    ⟨N, hNmem⟩
  set R := ramseyNumber 3 (Hgraph T) with hRdef
  have hRN : R ≤ N := by
    rw [hRdef]
    dsimp [ramseyNumber]
    exact Nat.sInf_le hNmem
  have hRmem : R ∈ {n : ℕ | ∀ c : EdgeColoring n 3, HasMonochromaticCopy (Hgraph T) c} := by
    rw [hRdef]
    dsimp [ramseyNumber]
    exact Nat.sInf_mem hRamseyNonempty
  have hRpos : 0 < R := by
    by_contra h
    have hR0 : R = 0 := Nat.eq_zero_of_not_pos h
    rw [hR0] at hRmem
    have hempty : IsEmpty (CompleteEdges 0) := by
      refine ⟨fun e => ?_⟩
      obtain ⟨val, prop⟩ := e
      exact Sym2.inductionOn val (fun u v h => Fin.elim0 u) prop
    let c0 : EdgeColoring 0 3 := isEmptyElim
    have := hRmem c0
    obtain ⟨f, a, hall⟩ := this
    exact Fin.elim0 (f (Sum.inl 0))
  have hR3p : R ≤ 3 * (2 * T + 3) := by
    have := hRN
    dsimp [N, m, s] at this ⊢
    omega
  obtain ⟨cR, hmonoR, hrainR⟩ := explicit_coloring hT hR3p
  have hlower : ∀ n, n < R → ∃ c3 : EdgeColoring n 3,
      ¬ HasMonochromaticCopy (Hgraph T) c3 := by
    intro n hn
    rw [hRdef] at hn
    dsimp [ramseyNumber] at hn
    have hnot : ¬ ∀ c : EdgeColoring n 3, HasMonochromaticCopy (Hgraph T) c := by
      intro h
      exact Nat.notMem_of_lt_sInf hn h
    exact not_forall.mp hnot
  have hgood : ∀ n, (∀ c : EdgeColoring n 4,
      HasRainbowCopy (pathGraph 5) c ∨ HasMonochromaticCopy (Hgraph T) c) → R < n := by
    intro n hng
    by_contra hle
    have hle' : n ≤ R := not_lt.mp hle
    rcases lt_or_eq_of_le hle' with hlt | heq
    · obtain ⟨c3, hnoc⟩ := hlower n hlt
      obtain ⟨c4, hmono4, hrain4⟩ := cast_coloring c3 hnoc
      rcases hng c4 with hrain | hmono
      · exact hrain4 hrain
      · exact hmono4 hmono
    · subst n
      rcases hng cR with hrain | hmono
      · exact hrainR hrain
      · exact hmonoR hmono
  have h0 : gallaiRamseyNumber 4 (pathGraph 5) (Hgraph T) ≠
      ramseyNumber 3 (Hgraph T) := by
    intro heq
    have hRne : ramseyNumber 3 (Hgraph T) ≠ 0 := by
      rw [← hRdef]
      exact ne_of_gt hRpos
    by_cases hGne : {n : ℕ | ∀ c : EdgeColoring n 4,
        HasRainbowCopy (pathGraph 5) c ∨ HasMonochromaticCopy (Hgraph T) c}.Nonempty
    · have hGmem := Nat.sInf_mem hGne
      have hlt := hgood _ hGmem
      dsimp [gallaiRamseyNumber] at heq
      rw [← hRdef] at heq
      exact ne_of_lt hlt heq.symm
    · have hGempty : {n : ℕ | ∀ c : EdgeColoring n 4,
          HasRainbowCopy (pathGraph 5) c ∨ HasMonochromaticCopy (Hgraph T) c} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hGne
      have hG0 : gallaiRamseyNumber 4 (pathGraph 5) (Hgraph T) = 0 := by
        dsimp [gallaiRamseyNumber]
        rw [hGempty]
        exact Nat.sInf_empty
      rw [hG0] at heq
      exact hRne heq.symm
  dsimp [Claim] at hclaim
  let V' : Type u_1 := ULift (HV T)
  let H' : SimpleGraph V' := (Hgraph T).comap (Equiv.ulift : V' ≃ HV T)
  let i : H' ≃g Hgraph T := SimpleGraph.Iso.comap (Equiv.ulift : V' ≃ HV T) (Hgraph T)
  have hsupp : H'.support = Set.univ := support_iso i.symm (Hgraph_support T)
  have hclaim' := hclaim V' H' 4 hsupp (by decide)
  have hgr := gallaiRamseyNumber_congr_iso i 4 (pathGraph 5)
  have hra := ramseyNumber_congr_iso i 3
  apply h0
  rw [← hgr, ← hra]
  exact hclaim'

namespace Src.S_arxiv_1902_00612.Bridge

open Src.S_arxiv_1902_00612

def monoW {m n k : ℕ} (H : SimpleGraph (Fin m)) (color : Sym2 (Fin n) → Fin k) : Prop :=
  ∃ (f : Fin m ↪ Fin n) (c : Fin k), ∀ i j, H.Adj i j → color s(f i, f j) = c

def rainbowW {n k : ℕ} (color : Sym2 (Fin n) → Fin k) : Prop :=
  ∃ f : Fin 5 ↪ Fin n, Function.Injective (fun i : Fin 4 => color s(f i.castSucc, f i.succ))

def MainW : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)), (∀ v, ∃ u, H.Adj v u) →
    ∀ n : ℕ,
      (∀ color : Sym2 (Fin n) → Fin 3, monoW H color) ↔
      (∀ k : ℕ, 0 < k → ∀ color : Sym2 (Fin n) → Fin k, monoW H color ∨ rainbowW color)

def extend {n k : ℕ} (hk : 0 < k) (c : EdgeColoring n k) : Sym2 (Fin n) → Fin k := fun z =>
  if h : z ∈ (completeGraph (Fin n)).edgeSet then c ⟨z, h⟩ else ⟨0, hk⟩

lemma extend_spec {n k : ℕ} (hk : 0 < k) (c : EdgeColoring n k) :
    ∀ x : CompleteEdges n, c x = extend hk c x.1 := by
  rintro ⟨z, hz⟩
  unfold extend
  rw [dif_pos hz]

lemma mono_iff {V : Type} (H : SimpleGraph V) {m : ℕ} (e : V ≃ Fin m) {n k : ℕ}
    (color : Sym2 (Fin n) → Fin k) (c : EdgeColoring n k) (hc : ∀ x, c x = color x.1) :
    HasMonochromaticCopy H c ↔ monoW (H.comap e.symm) color := by
  constructor
  · rintro ⟨F, a, hF⟩
    refine ⟨⟨fun i => F (e.symm i), fun i j hij => e.symm.injective (F.injective hij)⟩, a, ?_⟩
    intro i j hij
    rw [SimpleGraph.comap_adj] at hij
    have hne : F (e.symm i) ≠ F (e.symm j) := F.toHom.map_adj hij
    let x : CompleteEdges n := ⟨s(F (e.symm i), F (e.symm j)), hne⟩
    have hx : x ∈ copyEdges F := by
      rw [← copyEdgesG_eq_copyEdges, mem_copyEdgesG]
      exact ⟨_, _, hij, rfl⟩
    have h1 := hF x hx
    rw [hc] at h1
    exact h1
  · rintro ⟨f, a, hf⟩
    let F : H.Copy (completeGraph (Fin n)) :=
      ⟨⟨fun v => f (e v), fun {u v} huv heq => H.ne_of_adj huv (e.injective (f.injective heq))⟩,
        fun u v huv => e.injective (f.injective huv)⟩
    refine ⟨F, a, ?_⟩
    intro x hx
    rw [← copyEdgesG_eq_copyEdges, mem_copyEdgesG] at hx
    obtain ⟨u, v, huv, hxv⟩ := hx
    rw [hc, hxv]
    apply hf (e u) (e v)
    simpa using huv

lemma path_rep (u v : Fin 5) (h : (pathGraph 5).Adj u v) :
    ∃ i : Fin 4, s(u, v) = s(i.castSucc, i.succ) := by
  rw [pathGraph_adj] at h
  rcases h with h | h
  · refine ⟨⟨u.val, by omega⟩, ?_⟩
    rw [Sym2.eq_iff]
    left
    exact ⟨Fin.ext rfl, Fin.ext (by simp; omega)⟩
  · refine ⟨⟨v.val, by omega⟩, ?_⟩
    rw [Sym2.eq_iff]
    right
    exact ⟨Fin.ext (by simp; omega), Fin.ext rfl⟩

lemma rainbow_iff {n k : ℕ} (color : Sym2 (Fin n) → Fin k) (c : EdgeColoring n k)
    (hc : ∀ x, c x = color x.1) :
    HasRainbowCopy (pathGraph 5) c ↔ rainbowW color := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨⟨fun i => F i, F.injective⟩, ?_⟩
    intro i j hij
    have hne : ∀ t : Fin 4, F t.castSucc ≠ F t.succ := fun t =>
      F.injective.ne (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := t)))
    let ed : Fin 4 → CompleteEdges n := fun t => ⟨s(F t.castSucc, F t.succ), hne t⟩
    have hmem : ∀ t, ed t ∈ copyEdges F := by
      intro t
      rw [← copyEdgesG_eq_copyEdges, mem_copyEdgesG]
      exact ⟨t.castSucc, t.succ, by simp [pathGraph_adj], rfl⟩
    have h1 : ed i = ed j := hF (hmem i) (hmem j) (by rw [hc, hc]; exact hij)
    exact path_edge_injective (f := fun t => F t) F.injective h1
  · rintro ⟨f, hf⟩
    let F : (pathGraph 5).Copy (completeGraph (Fin n)) :=
      ⟨⟨fun v => f v, fun {u v} huv heq => (pathGraph 5).ne_of_adj huv (f.injective heq)⟩,
        fun u v huv => f.injective huv⟩
    refine ⟨F, ?_⟩
    intro x hx y hy hxy
    rw [← copyEdgesG_eq_copyEdges, mem_copyEdgesG] at hx hy
    obtain ⟨u, v, huv, hxv⟩ := hx
    obtain ⟨u', v', huv', hyv⟩ := hy
    obtain ⟨i, hi⟩ := path_rep u v huv
    obtain ⟨j, hj⟩ := path_rep u' v' huv'
    have hx' : x.1 = s(f i.castSucc, f i.succ) := by
      rw [hxv]
      change s(f u, f v) = _
      have h1 := congrArg (Sym2.map f) hi
      simpa using h1
    have hy' : y.1 = s(f j.castSucc, f j.succ) := by
      rw [hyv]
      change s(f u', f v') = _
      have h1 := congrArg (Sym2.map f) hj
      simpa using h1
    rw [hc, hc, hx', hy'] at hxy
    have hij : i = j := hf hxy
    apply Subtype.ext
    rw [hx', hy', hij]

lemma mono_cast {m n k : ℕ} (H : SimpleGraph (Fin m)) (hk : 3 ≤ k)
    (color3 : Sym2 (Fin n) → Fin 3) (h : monoW H (fun z => Fin.castLE hk (color3 z))) :
    monoW H color3 := by
  obtain ⟨f, a, hf⟩ := h
  by_cases hE : ∃ i j, H.Adj i j
  · obtain ⟨i, j, hij⟩ := hE
    refine ⟨f, color3 s(f i, f j), fun i' j' h' => ?_⟩
    apply Fin.ext
    have h1 := congrArg Fin.val (hf i' j' h')
    have h2 := congrArg Fin.val (hf i j hij)
    simp only [Fin.val_castLE] at h1 h2
    omega
  · push_neg at hE
    exact ⟨f, 0, fun i j h => absurd h (hE i j)⟩

lemma no_rainbow3 {n k : ℕ} (hk : 3 ≤ k) (color3 : Sym2 (Fin n) → Fin 3)
    (h : rainbowW (fun z => Fin.castLE hk (color3 z))) : False := by
  obtain ⟨f, hf⟩ := h
  have hinj : Function.Injective (fun i : Fin 4 => color3 s(f i.castSucc, f i.succ)) :=
    fun i j hij => hf (congrArg (Fin.castLE hk) hij)
  have := Fintype.card_le_of_injective _ hinj
  simp at this

lemma main_claim (hmain : MainW) : Src.S_arxiv_1902_00612.Claim.{0} := by
  unfold Src.S_arxiv_1902_00612.Claim
  intro V _ H k hsupp hk
  let e := Finite.equivFin V
  have hnb : ∀ v, ∃ u, (H.comap e.symm).Adj v u := by
    intro v
    have hv : e.symm v ∈ H.support := by
      rw [hsupp]
      trivial
    obtain ⟨w, hw⟩ := (SimpleGraph.mem_support H).1 hv
    exact ⟨e w, by simpa using hw⟩
  have hk0 : 0 < k := by omega
  have key : ∀ n, (∀ c : EdgeColoring n 3, HasMonochromaticCopy H c) ↔
      (∀ c : EdgeColoring n k, HasRainbowCopy (pathGraph 5) c ∨ HasMonochromaticCopy H c) := by
    intro n
    have A : (∀ c : EdgeColoring n 3, HasMonochromaticCopy H c) ↔
        ∀ color : Sym2 (Fin n) → Fin 3, monoW (H.comap e.symm) color := by
      constructor
      · intro h color
        exact (mono_iff H e color (fun x => color x.1) (fun _ => rfl)).1 (h _)
      · intro h c
        exact (mono_iff H e _ c (extend_spec (by norm_num) c)).2 (h _)
    have B : (∀ c : EdgeColoring n k, HasRainbowCopy (pathGraph 5) c ∨ HasMonochromaticCopy H c) ↔
        ∀ color : Sym2 (Fin n) → Fin k, monoW (H.comap e.symm) color ∨ rainbowW color := by
      constructor
      · intro h color
        rcases h (fun x => color x.1) with hr | hm
        · exact Or.inr ((rainbow_iff color _ (fun _ => rfl)).1 hr)
        · exact Or.inl ((mono_iff H e color _ (fun _ => rfl)).1 hm)
      · intro h c
        rcases h (extend hk0 c) with hm | hr
        · exact Or.inr ((mono_iff H e _ c (extend_spec hk0 c)).2 hm)
        · exact Or.inl ((rainbow_iff _ c (extend_spec hk0 c)).2 hr)
    rw [A, B]
    constructor
    · intro h color
      exact (hmain _ _ hnb n).1 h k hk0 color
    · intro h color3
      rcases h (fun z => Fin.castLE hk (color3 z)) with hm | hr
      · exact mono_cast _ hk color3 hm
      · exact (no_rainbow3 hk color3 hr).elim
  unfold gallaiRamseyNumber ramseyNumber
  congr 1
  ext n
  exact (key n).symm

end Src.S_arxiv_1902_00612.Bridge

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1902_00612.main) := fun h =>
  Task.claim_fails.{0} (Src.S_arxiv_1902_00612.Bridge.main_claim h)
