import OMAStatements.S_mo_380771

open OMA.S_mo_380771 SimpleGraph
namespace OMA.Mo380771

abbrev V := Fin 4

def edges : Finset (Sym2 V) := {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)}
def a : Finset (Sym2 V) := {s(0, 1), s(0, 2), s(0, 3)}
def d : Finset (Sym2 V) := {s(0, 1), s(1, 2), s(2, 3)}

def graph (F : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet F

lemma adj_graph (F : Finset (Sym2 V)) (x y : V) :
    (graph F).Adj x y ↔ s(x,y) ∈ F ∧ x ≠ y := Iff.rfl

lemma graph_data (G : SimpleGraph V) : graph G.edgeSet.toFinite.toFinset = G := by
  ext x y
  rw [adj_graph, Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet]
  exact ⟨And.left, fun h => ⟨h, h.ne⟩⟩

lemma card_tree {G : SimpleGraph V} (hG : G.IsTree) : G.edgeSet.toFinite.toFinset.card = 3 := by
  have h := @SimpleGraph.IsTree.card_edgeFinset V G inferInstance G.edgeSet.toFinite.fintype hG
  change G.edgeSet.toFinite.toFinset.card + 1 = Fintype.card V at h
  simp at h
  omega

lemma edgeSet_graph (F : Finset (Sym2 V)) (hn : ∀ e ∈ F, ¬ e.IsDiag) :
    (graph F).edgeSet = (F : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeSet, adj_graph, Finset.mem_coe]
    exact ⟨And.left, fun h => ⟨h, fun he => hn _ h (by simp [he])⟩⟩

lemma mk_tree (F : Finset (Sym2 V)) (hc : F.card = 3)
    (hn : ∀ e ∈ F, ¬ e.IsDiag) (hr : ∀ v : V, (graph F).Reachable 0 v) :
    (graph F).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨⟨fun x y => (hr x).symm.trans (hr y)⟩, ?_⟩
  rw [edgeSet_graph F hn]
  simp [hc]

lemma reached (F : Finset (Sym2 V)) (x y : V) (h : s(x,y) ∈ F ∧ x ≠ y) :
    (graph F).Reachable x y := (adj_graph F x y).mpr h |>.reachable

lemma tree_a : (graph a).IsTree := by
  apply mk_tree
  · decide
  · decide
  · intro v
    fin_cases v
    · exact .rfl
    all_goals exact reached _ _ _ (by decide)

lemma tree_d : (graph d).IsTree := by
  apply mk_tree
  · decide
  · decide
  · intro v
    have h₁ := reached d 0 1 (by decide)
    have h₂ := h₁.trans (reached d 1 2 (by decide))
    fin_cases v
    · exact .rfl
    · exact h₁
    · exact h₂
    · exact h₂.trans (reached _ _ _ (by decide))

def cost (e : Sym2 V) : ℕ :=
  if e = s(0,1) then 0 else if e = s(1,2) ∨ e = s(2,3) then 2
  else if e = s(1,3) then 5 else 3

def w (e : Sym2 V) : ℝ := cost e

lemma weight_eq (G : SimpleGraph V) : totalWeight w G = ↑(G.edgeSet.toFinite.toFinset.sum cost) := by
  simp only [totalWeight, Nat.cast_sum, w]

lemma weight_graph (F : Finset (Sym2 V)) (hn : ∀ e ∈ F, ¬ e.IsDiag) :
    totalWeight w (graph F) = ↑(F.sum cost) := by
  rw [weight_eq]
  congr 1
  congr 1
  ext e
  rw [Set.Finite.mem_toFinset, edgeSet_graph F hn, Finset.mem_coe]

lemma mem_all (x y : V) (h : x ≠ y) : s(x,y) ∈ edges := by
  fin_cases x <;> fin_cases y <;> first | contradiction | decide

abbrev choices := edges.powersetCard 3

lemma in_choices {G : SimpleGraph V} (hG : G.IsTree) : G.edgeSet.toFinite.toFinset ∈ choices := by
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_, card_tree hG⟩
  intro e
  induction e using Sym2.ind with
  | h x y =>
    intro h
    exact mem_all x y ((SimpleGraph.mem_edgeSet G).mp ((Set.Finite.mem_toFinset _).mp h)).ne

lemma no_isolated {G : SimpleGraph V} (hG : G.IsTree) (x : V) :
    ∃ y : V, x ≠ y ∧ s(x,y) ∈ G.edgeSet.toFinite.toFinset := by
  obtain ⟨p⟩ := hG.connected x (x + 1)
  generalize hy : x + 1 = y at p
  have hxy : x ≠ y := by rw [← hy]; fin_cases x <;> decide
  cases p with
  | nil => exact (hxy rfl).elim
  | cons ha p => exact ⟨_, ha.ne, (Set.Finite.mem_toFinset _).2 ha⟩

def Hub (G : SimpleGraph V) : Prop := ∃ x : V, ∀ y : V, x ≠ y → G.Adj x y

def HubF (F : Finset (Sym2 V)) : Prop := ∃ x : V, ∀ y : V, x ≠ y → s(x,y) ∈ F

instance (F : Finset (Sym2 V)) : Decidable (HubF F) := by unfold HubF; infer_instance

lemma hub_iso {G H : SimpleGraph V} (f : G ≃g H) : Hub G → Hub H := by
  rintro ⟨x, hx⟩
  refine ⟨f x, ?_⟩
  intro y h
  obtain ⟨z, rfl⟩ := f.toEquiv.surjective y
  exact f.map_rel_iff'.2 (hx z (fun e => h (congrArg f e)))

lemma hub_graph (F : Finset (Sym2 V)) : Hub (graph F) ↔ HubF F := by
  simp only [Hub, HubF, adj_graph]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, fun y h => (hx y h).1⟩,
    fun ⟨x, hx⟩ => ⟨x, fun y h => ⟨hx y h, h⟩⟩⟩

lemma iso_of_map {F H : Finset (Sym2 V)} (f : V → V) (hf : Function.Injective f)
    (hm : ∀ x y : V, (s(f x, f y) ∈ H ∧ f x ≠ f y) ↔ (s(x,y) ∈ F ∧ x ≠ y)) :
    Nonempty (graph F ≃g graph H) := by
  exact ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), hm _ _⟩⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma min_d : ∀ F : ↥choices, F.val = d ∨ d.sum cost < F.val.sum cost := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma min_a : ∀ F : ↥choices, HubF F.val → F.val = a ∨ a.sum cost < F.val.sum cost := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma shapes : ∀ F : ↥choices, (∀ x : V, ∃ y : V, x ≠ y ∧ s(x,y) ∈ F.val) →
    ∃ f : V → V, Function.Injective f ∧
        ∀ x y : V, (s(f x, f y) ∈ F.val ∧ f x ≠ f y) ↔
          (s(x,y) ∈ (if HubF F.val then a else d) ∧ x ≠ y) := by decide

lemma optimal_a : IsOptimal w (graph a) := by
  refine ⟨tree_a, ?_⟩
  rintro G hG ⟨f⟩
  have hh := hub_iso f ((hub_graph a).2 (by decide))
  rw [← graph_data G] at hh
  rw [weight_graph a (by decide), weight_eq]
  rcases min_a ⟨_, in_choices hG⟩ ((hub_graph _).1 hh) with h | h
  · change G.edgeSet.toFinite.toFinset = a at h
    rw [h]
  · exact_mod_cast h.le

lemma optimal_d : IsOptimal w (graph d) := by
  refine ⟨tree_d, ?_⟩
  intro G hG _
  rw [weight_graph d (by decide), weight_eq]
  rcases min_d ⟨_, in_choices hG⟩ with h | h
  · change G.edgeSet.toFinite.toFinset = d at h
    rw [h]
  · exact_mod_cast h.le

lemma only_optimal {G : SimpleGraph V} (hG : IsOptimal w G) : G = graph a ∨ G = graph d := by
  let F := G.edgeSet.toFinite.toFinset
  obtain ⟨f, hf, hm⟩ := shapes ⟨F, in_choices hG.1⟩ (no_isolated hG.1)
  have hrep : graph F = G := graph_data G
  by_cases hh : HubF F
  · simp only [show HubF (⟨F, in_choices hG.1⟩ : ↥choices).val from hh, if_true] at hm
    have ⟨i⟩ := iso_of_map (F := a) f hf hm
    rw [hrep] at i
    have hw := hG.2 _ tree_a ⟨i.symm⟩
    rw [weight_eq, weight_graph a (by decide)] at hw
    rcases min_a ⟨F, in_choices hG.1⟩ hh with he | hl
    · exact Or.inl (hrep.symm.trans (congrArg graph he))
    · exact False.elim ((not_lt_of_ge (by exact_mod_cast hw)) hl)
  · simp only [show ¬ HubF (⟨F, in_choices hG.1⟩ : ↥choices).val from hh, if_false] at hm
    have ⟨i⟩ := iso_of_map (F := d) f hf hm
    rw [hrep] at i
    have hw := hG.2 _ tree_d ⟨i.symm⟩
    rw [weight_eq, weight_graph d (by decide)] at hw
    rcases min_d ⟨F, in_choices hG.1⟩ with he | hl
    · exact Or.inr (hrep.symm.trans (congrArg graph he))
    · exact False.elim ((not_lt_of_ge (by exact_mod_cast hw)) hl)

lemma multiple_cycles : ¬ HasOneCycle (graph a ⊔ graph d) := by
  let G := graph a ⊔ graph d
  have h01 : G.Adj 0 1 := Or.inl ((adj_graph a 0 1).2 (by decide))
  have h02 : G.Adj 0 2 := Or.inl ((adj_graph a 0 2).2 (by decide))
  have h03 : G.Adj 0 3 := Or.inl ((adj_graph a 0 3).2 (by decide))
  have h12 : G.Adj 1 2 := Or.inr ((adj_graph d 1 2).2 (by decide))
  have h23 : G.Adj 2 3 := Or.inr ((adj_graph d 2 3).2 (by decide))
  let p : G.Walk 0 0 := .cons h01 (.cons h12 (.cons h02.symm .nil))
  let q : G.Walk 0 0 := .cons h02 (.cons h23 (.cons h03.symm .nil))
  have hp : p.IsCycle := by
    apply (Walk.isCycle_def p).2
    refine ⟨?_, ?_, ?_⟩
    · constructor
      change ([s(0,1), s(1,2), s(2,0)] : List (Sym2 V)).Nodup
      decide
    · intro he
      have he' : (3 : ℕ) = 0 := congrArg Walk.length he
      omega
    · change ([1,2,0] : List V).Nodup
      decide
  have hq : q.IsCycle := by
    apply (Walk.isCycle_def q).2
    refine ⟨?_, ?_, ?_⟩
    · constructor
      change ([s(0,2), s(2,3), s(3,0)] : List (Sym2 V)).Nodup
      decide
    · intro he
      have he' : (3 : ℕ) = 0 := congrArg Walk.length he
      omega
    · change ([2,3,0] : List V).Nodup
      decide
  rintro ⟨C, _, hu⟩
  have he := (hu {e | e ∈ p.edges} ⟨0, p, hp, rfl⟩).trans
    (hu {e | e ∈ q.edges} ⟨0, q, hq, rfl⟩).symm
  have hm : s((0 : V),1) ∈ p.edges := by
    change s((0 : V),1) ∈ ([s(0,1), s(1,2), s(2,0)] : List (Sym2 V))
    decide
  have hm' : s((0 : V),1) ∈ q.edges := by
    change s((0 : V),1) ∈ {e | e ∈ q.edges}
    rw [← he]
    exact hm
  exact (by decide : s((0 : V),1) ∉ ([s(0,2), s(2,3), s(3,0)] : List (Sym2 V))) hm'

lemma distinct_ad : graph a ≠ graph d := by
  intro h
  have had : (graph a).Adj 0 3 := (adj_graph a 0 3).2 (by decide)
  rw [h] at had
  exact (by decide : ¬ (s(0,3) ∈ d ∧ (0 : V) ≠ 3)) ((adj_graph d 0 3).1 had)

lemma isolated_unreachable {α : Type*} {G : SimpleGraph α} {x y : α}
    (hne : x ≠ y) (hi : ∀ z, ¬ G.Adj x z) : ¬ G.Reachable x y := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hne rfl
  | cons ha q => exact hi _ ha

end OMA.Mo380771

open OMA.Mo380771 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380771.main) := by
  intro h
  let A : {T : SimpleGraph V // IsOptimal w T} := ⟨graph a, optimal_a⟩
  let D : {T : SimpleGraph V // IsOptimal w T} := ⟨graph d, optimal_d⟩
  have han : A ≠ D := fun he => distinct_ad (congrArg Subtype.val he)
  have hiso : ∀ S, ¬ (optimalGraph w).Adj A S := by
    intro S hs
    rcases only_optimal S.property with he | he
    · exact hs.1 (Subtype.ext he.symm)
    · have hd : S = D := Subtype.ext he
      subst S
      exact multiple_cycles hs.2
  exact isolated_unreachable han hiso (h V w A D)
