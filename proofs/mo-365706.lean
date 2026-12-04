import OMAStatements.S_mo_365706

namespace OMA.Counter365706

abbrev Edge := Fin 18 × Fin 18 × Fin 35

def allowed (x y z : ℕ) : Prop :=
  (x < 7 ∧ y < 6 ∧ 5 ≤ z ∧ y = (z-5)%6) ∨
  (x < 7 ∧ 6 ≤ y ∧ y < 11 ∧ z = y-6) ∨
  (7 ≤ x ∧ x < 12 ∧ y = x-1 ∧ z / 7 ≠ x-7) ∨
  (7 ≤ x ∧ x < 12 ∧ 11 ≤ y ∧ z = x-7) ∨
  (12 ≤ x ∧ 11 ≤ y ∧ 5 ≤ z ∧ x-12 = (z-5)%6)

instance (x y z : ℕ) : Decidable (allowed x y z) := by
  unfold allowed
  infer_instance

def edges : Finset Edge := Finset.univ.filter fun e =>
  allowed e.1.val e.2.1.val e.2.2.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degX (x : Fin 18) : (edges.filter fun e => e.1 = x).card = 35 := by
  fin_cases x <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degY (y : Fin 18) : (edges.filter fun e => e.2.1 = y).card = 35 := by
  fin_cases y <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degZ (z : Fin 35) : (edges.filter fun e => e.2.2 = z).card = 18 := by
  fin_cases z <;> decide

theorem noMatching (M : Finset Edge) (hs : M ⊆ edges) (hc : M.card = 18)
    (hm : OMA.S_mo_365706.IsMatching M) : False := by
  classical
  have hfull : M.image Prod.fst = (Finset.univ : Finset (Fin 18)) := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hm.1, hc]
    simp
  have hex (x : Fin 18) : ∃ e : Edge, e ∈ M ∧ e.1 = x := by
    have hh : x ∈ M.image Prod.fst := by rw [hfull]; exact Finset.mem_univ x
    exact Finset.mem_image.mp hh
  choose edge hmem hx using hex
  let lift (i : Fin 7) : Fin 18 := ⟨i.val, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 7, 6 ≤ (edge (lift i)).2.1.val := by
    by_contra! h
    let f (i : Fin 7) : Fin 6 := ⟨(edge (lift i)).2.1.val, h i⟩
    have hf : Function.Injective f := by
      intro i j hij
      have hxy : (edge (lift i)).2.1 = (edge (lift j)).2.1 :=
        Fin.ext (congrArg (fun t : Fin 6 => t.val) hij)
      have heq := hm.2.1 (hmem (lift i)) (hmem (lift j)) hxy
      have hh : lift i = lift j := (hx _).symm.trans ((congrArg Prod.fst heq).trans (hx _))
      exact Fin.ext (congrArg (fun t : Fin 18 => t.val) hh)
    have hh := Fintype.card_le_of_injective f hf
    simp at hh
  let a := edge (lift i)
  have ha : allowed a.1.val a.2.1.val a.2.2.val :=
    (Finset.mem_filter.mp (hs (hmem (lift i)))).2
  have hax : a.1.val < 7 := by
    change (edge (lift i)).1.val < 7
    rw [hx]
    exact i.isLt
  change 6 ≤ a.2.1.val at hi
  have hay : a.2.1.val < 11 := by unfold allowed at ha; omega
  have haz : a.2.2.val = a.2.1.val - 6 := by unfold allowed at ha; omega
  let j : Fin 18 := ⟨a.2.1.val + 1, by omega⟩
  let b := edge j
  have hb : allowed b.1.val b.2.1.val b.2.2.val :=
    (Finset.mem_filter.mp (hs (hmem j))).2
  have hbx : b.1.val = a.2.1.val + 1 := by
    change (edge j).1.val = _
    rw [hx]
  have hab : a ≠ b := by
    intro h
    have hh := congrArg (fun e : Edge => e.1.val) h
    change a.1.val = b.1.val at hh
    omega
  have hby : b.2.1.val ≠ a.2.1.val := by
    intro h
    exact hab (hm.2.1 (hmem (lift i)) (hmem j) (Fin.ext h.symm))
  have hbz : b.2.2.val = a.2.2.val := by unfold allowed at hb; omega
  exact hab (hm.2.2 (hmem (lift i)) (hmem j) (Fin.ext hbz.symm))

end OMA.Counter365706

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365706.main) := by
  intro h
  open OMA.Counter365706 in
  have he : edges.Nonempty := ⟨(0, 6, 0), by decide⟩
  open OMA.Counter365706 in
  obtain ⟨M, hs, hc, hm⟩ := h 18 (by decide) edges he
    (fun u v => (degX u).trans (degX v).symm)
    (fun u v => (degY u).trans (degY v).symm)
    (fun u v => (degZ u).trans (degZ v).symm)
  exact OMA.Counter365706.noMatching M hs hc hm