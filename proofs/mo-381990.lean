import OMAStatements.S_mo_381990

namespace Comb381990
open SimpleGraph OMA.S_mo_381990
open scoped BigOperators

universe u v
abbrev V := ULift.{u} (Fin 12)
abbrev L := ULift.{v} (Fin 4)

instance (n : ℕ) : OfNat V.{u} n where
  ofNat := ⟨OfNat.ofNat n⟩

def decList (a : V.{u}) : (xs : List V.{u}) → Decidable (a ∈ xs)
  | [] => isFalse (by simp)
  | b :: xs =>
    letI := decList a xs
    decidable_of_iff (a = b ∨ a ∈ xs) List.mem_cons.symm

instance (a : V.{u}) (xs : List V.{u}) : Decidable (a ∈ xs) := decList a xs

def parent (v : V.{u}) : V.{u} :=
  if v.down.val < 8 then ⟨⟨v.down.val - 1, by have := v.down.isLt; omega⟩⟩
  else ⟨⟨2 * (v.down.val - 8) + 1, by have := v.down.isLt; omega⟩⟩

def G : SimpleGraph V.{u} where
  Adj u v := (u < v ∧ parent v = u) ∨ (v < u ∧ parent u = v)
  symm := ⟨by intro u v h; exact Or.symm h⟩
  loopless := ⟨by intro u; simp⟩

instance : DecidableRel G.{u}.Adj := fun u v =>
  inferInstanceAs (Decidable ((u < v ∧ parent v = u) ∨ (v < u ∧ parent u = v)))

def child (i : Fin 11) : V.{u} := ⟨i.succ⟩

lemma parent_lt : ∀ i : Fin 11, parent (child.{u} i) < child.{u} i := by decide

def edge (i : Fin 11) : G.{u}.edgeSet :=
  ⟨s(parent (child.{u} i), child.{u} i), Or.inl ⟨parent_lt i, rfl⟩⟩

lemma edge_sup (i : Fin 11) : (edge.{u} i).val.sup = child.{u} i := by
  exact max_eq_right (le_of_lt (parent_lt i))

lemma child_of_pos (w : V.{u}) (h : 0 < w.down.val) : ∃ i : Fin 11, child i = w := by
  have hw := w.down.isLt
  refine ⟨⟨w.down.val - 1, by omega⟩, ?_⟩
  apply ULift.ext
  apply Fin.ext
  change w.down.val - 1 + 1 = w.down.val
  omega

lemma edgeBij : Function.Bijective edge.{u} := by
  constructor
  · intro i j h
    have hh := congrArg (fun e : G.{u}.edgeSet => e.val.sup) h
    rw [edge_sup, edge_sup] at hh
    exact Fin.succ_injective _ (congrArg ULift.down hh)
  · rintro ⟨e, he⟩
    revert he
    induction e using Sym2.ind with
    | _ u v =>
      intro he
      change (u < v ∧ parent v = u) ∨ (v < u ∧ parent u = v) at he
      rcases he with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · obtain ⟨i, hi⟩ := child_of_pos v (Nat.zero_lt_of_lt h)
        exact ⟨i, Subtype.ext (by change s(parent (child i), child i) = _; rw [hi])⟩
      · obtain ⟨i, hi⟩ := child_of_pos u (Nat.zero_lt_of_lt h)
        exact ⟨i, Subtype.ext (by change s(parent (child i), child i) = _; rw [hi]; exact Sym2.eq_swap)⟩

def w1 : G.{u}.Walk 0 1 := Walk.cons (by decide) Walk.nil
def w2 : G.{u}.Walk 0 2 := w1.concat (by decide)
def w3 : G.{u}.Walk 0 3 := w2.concat (by decide)
def w4 : G.{u}.Walk 0 4 := w3.concat (by decide)
def w5 : G.{u}.Walk 0 5 := w4.concat (by decide)
def w6 : G.{u}.Walk 0 6 := w5.concat (by decide)
def w7 : G.{u}.Walk 0 7 := w6.concat (by decide)
def w8 : G.{u}.Walk 0 8 := w1.concat (by decide)
def w9 : G.{u}.Walk 0 9 := w3.concat (by decide)
def w10 : G.{u}.Walk 0 10 := w5.concat (by decide)
def w11 : G.{u}.Walk 0 11 := w7.concat (by decide)

def route : (v : V.{u}) → G.{u}.Walk 0 v
  | ⟨⟨0, _⟩⟩ => Walk.nil
  | ⟨⟨1, _⟩⟩ => w1
  | ⟨⟨2, _⟩⟩ => w2
  | ⟨⟨3, _⟩⟩ => w3
  | ⟨⟨4, _⟩⟩ => w4
  | ⟨⟨5, _⟩⟩ => w5
  | ⟨⟨6, _⟩⟩ => w6
  | ⟨⟨7, _⟩⟩ => w7
  | ⟨⟨8, _⟩⟩ => w8
  | ⟨⟨9, _⟩⟩ => w9
  | ⟨⟨10, _⟩⟩ => w10
  | ⟨⟨11, _⟩⟩ => w11
  | ⟨⟨n+12, h⟩⟩ => (by omega)

lemma routePath (v : V.{u}) : (route v).IsPath := by
  rw [Walk.isPath_def]
  exact (show ∀ x : V.{u}, (route x).support.Nodup from by decide) v

lemma tree : G.{u}.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · constructor
    intro u v
    exact ⟨(route u).reverse.append (route v)⟩
  · rw [← Nat.card_congr (Equiv.ofBijective edge edgeBij)]
    simp [Nat.card_eq_fintype_card]

lemma anc (u v : V.{u}) : IsAncestor G 0 u v ↔ u ≠ v ∧ u ∈ (route v).support := by
  constructor
  · rintro ⟨h, p, hp⟩
    refine ⟨h, ?_⟩
    rwa [(tree.existsUnique_path 0 v).unique p.2 (routePath v)] at hp
  · rintro ⟨h, hp⟩
    exact ⟨h, ⟨route v, routePath v⟩, hp⟩

lemma leaf (v : V.{u}) : IsRootedLeaf G 0 v ↔ 8 ≤ v.down.val := by
  simp only [IsRootedLeaf, anc]
  exact (show ∀ x : V.{u}, (x ≠ 0 ∧ ¬ ∃ w : V.{u}, G.Adj x w ∧
    x ≠ w ∧ x ∈ (route w).support) ↔ 8 ≤ x.down.val from by decide) v

lemma m_eq : Set.ncard {v : V.{u} | IsRootedLeaf G 0 v} = 4 := by
  let leaves : Finset V.{u} := {8, 9, 10, 11}
  have heq : {v : V.{u} | IsRootedLeaf G 0 v} = (leaves : Set V.{u}) := by
    ext v
    simp only [Set.mem_ofPred_eq, leaf, Finset.mem_coe]
    exact (show ∀ x : V.{u}, 8 ≤ x.down.val ↔ x ∈ leaves from by decide +revert) v
  rw [heq, Set.ncard_coe_finset]
  change ({8, 9, 10, 11} : Finset V.{u}).card = 4
  decide

def lab (e : G.{u}.edgeSet) : L.{v} × Bool :=
  let n := e.val.sup.down.val
  if h : n < 8 then ⟨⟨⟨(n-1)/2, by omega⟩⟩, n % 2 == 1⟩
  else ⟨⟨⟨n-8, by have := e.val.sup.down.isLt; omega⟩⟩, false⟩

def occ (i : L.{v}) : Finset (Fin 11) := Finset.univ.filter fun j => (lab.{u,v} (edge j)).1 = i

lemma occ_le : ∀ i : L.{v}, (occ.{u,v} i).card ≤ 3 := by decide

lemma occurrences (i : L.{v}) : Set.ncard {e : G.{u}.edgeSet | (lab e).1 = i} ≤ 3 := by
  have eq : {j : Fin 11 | (lab.{u,v} (edge j)).1 = i}.ncard =
      {e : G.{u}.edgeSet | (lab e).1 = i}.ncard :=
    Set.ncard_congr' ((Equiv.ofBijective edge edgeBij).subtypeEquiv (fun _ => Iff.rfl))
  rw [← eq, show {j : Fin 11 | (lab.{u,v} (edge j)).1 = i} = (occ.{u,v} i : Set (Fin 11)) by ext; simp [occ],
    Set.ncard_coe_finset]
  exact occ_le.{u,v} i

def coeff (v : V.{u}) (j : Fin 11) (l : L.{v}) : ℤ :=
  if (edge j).val ∈ (route v).edges then
    if (lab.{u,v} (edge j)).1 = l then (if (lab.{u,v} (edge j)).2 then 1 else -1) else 0
  else 0

lemma coeff_zero : ∀ (v : V.{u}) (l : L.{v}), 8 ≤ v.down.val → (∑ j : Fin 11, coeff v j l) = 0 := by
  decide

lemma path_zero {v : V.{u}} (hv : IsRootedLeaf G 0 v) (p : G.Path 0 v) : pathSum lab.{u,v} p = 0 := by
  classical
  have hp : p = ⟨route v, routePath v⟩ :=
    Subtype.ext ((tree.existsUnique_path 0 v).unique p.2 (routePath v))
  rw [hp]
  ext l
  have hz : ((∑ j : Fin 11, coeff v j l : ℤ) : ℚ) = 0 := by
    rw [coeff_zero v l ((leaf v).mp hv)]; norm_num
  unfold pathSum
  let := Fintype.ofFinite G.{u}.edgeSet
  rw [← (Equiv.ofBijective edge.{u} edgeBij).sum_comp, Finsupp.finsetSum_apply, Finsupp.zero_apply]
  push_cast at hz
  rw [← hz]
  apply Finset.sum_congr rfl
  intro j hj
  change (if (edge j).val ∈ (route v).edgeSet then
    Finsupp.single (lab (edge j)).1 (if (lab (edge j)).2 then (1 : ℚ) else -1)
    else (0 : L.{v} →₀ ℚ)) l = (coeff v j l : ℚ)
  unfold coeff
  by_cases he : (edge j).val ∈ (route v).edges
  · have he' : (edge j).val ∈ (route v).edgeSet := he
    simp only [if_pos he, if_pos he', Finsupp.single_apply]
    split_ifs <;> norm_num
  · have he' : (edge j).val ∉ (route v).edgeSet := he
    simp only [if_neg he, if_neg he', Finsupp.zero_apply, Int.cast_zero]

lemma span_zero : leafSpan G.{u} 0 lab.{u,v} = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro z ⟨v, hv, p, rfl⟩
  rw [path_zero hv p]
  exact Submodule.zero_mem _

lemma chain (u v : V.{u}) (hv : v.down.val < 8) (hu : u < v) : IsAncestor G 0 u v := by
  rw [anc]
  exact (show ∀ a b : V.{u}, b.down.val < 8 → a < b → a ≠ b ∧ a ∈ (route b).support from by decide) u v hv hu

lemma downAnc (a b : V.{u}) (h : G.Adj a b) (hab : a < b) : IsAncestor G 0 a b := by
  rw [anc]
  exact (show ∀ x y : V.{u}, G.{u}.Adj x y → x < y → x ≠ y ∧ x ∈ (route y).support from by decide) a b h hab

lemma adjParent (a b : V.{u}) (h : G.Adj a b) (hab : b ≤ a) : parent a = b := by
  change (a < b ∧ parent b = a) ∨ (b < a ∧ parent a = b) at h
  exact h.elim (fun h' => (not_lt_of_ge hab h'.1).elim) And.right

lemma fork (a u c : V.{u}) (ha : G.Adj a u) (hc : G.Adj u c) (hac : a ≠ c) :
    u.down.val < 8 ∧ (IsAncestor G 0 u a ∨ IsAncestor G 0 u c) := by
  have hsmall : ∀ x y : V.{u}, G.{u}.Adj x y → 8 ≤ x.down.val → y = parent x := by decide
  have h8 : u.down.val < 8 := by
    by_contra! h
    exact hac ((hsmall u a ha.symm h).trans (hsmall u c hc h).symm)
  refine ⟨h8, ?_⟩
  rcases lt_or_ge u a with h | h
  · exact Or.inl (downAnc u a ha.symm h)
  rcases lt_or_ge u c with hh | hh
  · exact Or.inr (downAnc u c hc hh)
  · exact (hac ((adjParent u a ha.symm h).symm.trans (adjParent u c hc hh))).elim

lemma internal {a b : V.{u}} (p : G.Path a b) {e f : Sym2 V.{u}} (hef : e ≠ f)
    (he : e ∈ p.val.edgeSet) (hf : f ∈ p.val.edgeSet) :
    ∃ u : V.{u}, u ∈ p.val.support ∧ u ≠ a ∧ u ≠ b ∧ u.down.val < 8 ∧
      ∃ v : V.{u}, v ∈ p.val.support ∧ IsAncestor G 0 u v := by
  rcases p with ⟨w, hw⟩
  cases w with
  | nil => simp at he
  | @cons a u b hau q =>
    cases q with
    | nil =>
      simp at he hf
      exact (hef (he.trans hf.symm)).elim
    | @cons u c b huc q =>
      have hn := (Walk.isPath_def _).mp hw
      simp only [Walk.support_cons, List.nodup_cons] at hn
      have hac : a ≠ c := by
        intro h
        exact hn.1 (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
      have hua : u ≠ a := by
        intro h
        exact hn.1 (h ▸ List.mem_cons_self)
      have hub : u ≠ b := by
        intro h
        exact hn.2.1 (h ▸ q.end_mem_support)
      obtain ⟨hu, hh | hh⟩ := fork a u c hau huc hac
      · exact ⟨u, by simp, hua, hub, hu, a, by simp, hh⟩
      · exact ⟨u, by simp, hua, hub, hu, c, by simp, hh⟩

lemma r_le : maxPathFamilySize G.{u} 0 lab.{u,v} ≤ 1 := by
  unfold maxPathFamilySize
  apply csSup_le'
  intro n hn
  by_contra! hn'
  rcases hn with ⟨a, b, p, hpair, hl⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  have fetch (t : Fin n) : ∃ u : V.{u}, u ∈ (p t).val.support ∧ u ≠ a t ∧ u ≠ b t ∧ u.down.val < 8 ∧
      ∃ v : V.{u}, v ∈ (p t).val.support ∧ IsAncestor G 0 u v := by
    obtain ⟨e, f, h, he, hf, _⟩ := hl t
    exact internal (p t) (fun h' => h (Subtype.ext h')) he hf
  obtain ⟨u, hu, hua, hub, hult, v, hv, huv⟩ := fetch i
  obtain ⟨u', hu', hua', hub', hult', v', hv', huv'⟩ := fetch j
  rcases lt_trichotomy u u' with hh | rfl | hh
  · exact (hpair i j hij).2 u u' hu hua hub hu' (chain u u' hult' hh)
  · exact (hpair i j hij).2 u v' hu hua hub hv' huv'
  · exact (hpair j i hij.symm).2 u' u hu' hua' hub' hu (chain u' u hult hh)

lemma impossible : ¬ ((4 : ℚ) / 3 - (maxPathFamilySize G.{u} 0 lab.{u,v} : ℚ) ≤
    (Module.finrank ℚ (leafSpan G.{u} 0 lab.{u,v}) : ℚ)) := by
  intro hh
  rw [span_zero, finrank_bot] at hh
  have hr : (maxPathFamilySize G.{u} 0 lab.{u,v} : ℚ) ≤ 1 := by exact_mod_cast r_le.{u,v}
  linarith

end Comb381990

open Comb381990 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381990.main) := by
  intro h
  have hh := h (α := V) (ι := L) G tree 0 lab 3 (by decide) occurrences
  dsimp only at hh
  rw [m_eq] at hh
  exact impossible hh