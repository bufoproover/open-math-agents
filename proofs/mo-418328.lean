import OMAStatements.S_mo_418328

open scoped BigOperators Matrix
open OMA.S_mo_418328

namespace LG

variable {n k : ℕ} (G : Digraph (Fin n))

noncomputable def row (v : Fin n) : Matrix (Fin n) (Fin n) (EdgeRing G) :=
  Matrix.of (fun i j => if i = v then adjacency G i j else 0)
noncomputable def step (v : Fin n) := 1 + row G v
noncomputable def op (k : ℕ) (l : List (Fin n)) :=
  (l.reverse.map (fun v => altRow k (step G v))).prod

lemma adjzero (u v : Fin n) (h : ¬ G.Adj u v) : adjacency G u v = 0 := by
  classical
  simp [adjacency, h]

lemma rowmul (h : ∀ ⦃u v⦄, G.Adj u v → u < v) {u v : Fin n} (hv : ¬ u < v) :
    row G u * row G v = 0 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.zero_apply, row, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro x hx
  by_cases e : x = v
  · subst x
    by_cases e : i = u
    · subst i
      simp [adjzero G u v (fun e => hv (h e))]
    · simp [e]
  · simp [e]

lemma leftsum (h : ∀ ⦃u v⦄, G.Adj u v → u < v) (v : Fin n)
    (l : List (Fin n)) (hl : ∀ u ∈ l, ¬ u < v) :
    (l.map (row G)).sum * row G v = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    rw [rowmul G h (hl a (by simp)), ih (fun u hu => hl u (by simp [hu])), add_zero]

lemma factor (h : ∀ ⦃u v⦄, G.Adj u v → u < v)
    (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    (1 - (l.map (row G)).sum) * (l.map (step G)).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    simp only [List.map_cons, List.sum_cons, List.prod_cons, ← mul_assoc]
    rw [show (1 - (row G a + (l.map (row G)).sum)) * step G a =
        1 - (l.map (row G)).sum by
      rw [step, mul_add, mul_one, sub_mul, one_mul, add_mul,
        rowmul G h (lt_irrefl a), leftsum G h a l (fun u hu => (ha u hu).not_gt)]
      abel]
    exact ih hl

lemma functor (l : List (Fin n)) (k : ℕ) :
    altRow k (l.map (step G)).prod = op G k l := by
  induction l with
  | nil =>
    simp [op, altRow, Matrix.toLin'_one, exteriorPower.map_id]
    rfl
  | cons a l ih =>
    have f (X Y : Matrix (Fin n) (Fin n) (EdgeRing G)) :
        altRow k (X * Y) = altRow k Y * altRow k X := by
      simp only [altRow, Matrix.transpose_mul, Matrix.toLin'_mul, exteriorPower.map_comp]
      rfl
    simp only [op, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, f]
    rw [ih]
    rfl

lemma allrows : ((List.finRange n).map (row G)).sum = adjacency G := by
  classical
  have e (l : List (Fin n)) (i j : Fin n) : (l.map (row G)).sum i j =
      (l.map (fun v => row G v i j)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  apply Matrix.ext
  intro i j
  rw [e]
  have h (l : List (Fin n)) (hl : l.Nodup) : (l.map (fun v => row G v i j)).sum =
      if i ∈ l then adjacency G i j else 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
      simp only [List.map_cons, List.sum_cons]
      rw [ih hl]
      by_cases e : i = a
      · subst i
        simp [ha, row]
      · simp [e, row]
  rw [h _ (List.nodup_finRange n)]
  simp

lemma first (h : ∀ ⦃u v⦄, G.Adj u v → u < v) (k : ℕ) :
    altRow k ((1 - adjacency G)⁻¹) = op G k (List.finRange n) := by
  rw [← functor, Matrix.inv_eq_right_inv (by simpa only [allrows] using factor G h _ (List.pairwise_lt_finRange n))]

noncomputable def ef (i : Fin n) : Fin n → EdgeRing G := Pi.single i 1
noncomputable def wedge (a : Fin k → Fin n) := exteriorPower.ιMulti (EdgeRing G) k (ef G ∘ a)
noncomputable def wt (v w : Fin n) : EdgeRing G := if v = w then 1 else adjacency G v w

lemma step_coord (v u j : Fin n) : Matrix.toLin' (step G v).transpose (ef G u) j = step G v u j := by
  rw [ef, Matrix.toLin'_apply, Matrix.mulVec_single]
  simp [Matrix.col]

lemma single_step (v u : Fin n) (e : u ≠ v) :
    Matrix.toLin' (step G v).transpose (ef G u) = ef G u := by
  funext j
  rw [step_coord]
  simp [step, row, ef, Matrix.one_apply, Pi.single_apply, e, e.symm, eq_comm]

lemma moving (v : Fin n) (h : ¬G.Adj v v) :
    Matrix.toLin' (step G v).transpose (ef G v) = ∑ w, wt G v w • ef G w := by
  funext j
  rw [step_coord]
  simp only [step, row, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply,
    Finset.sum_apply, Pi.smul_apply, ef, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, if_true]
  by_cases e : v = j
  · subst j
    simp [wt, adjzero G v v h]
  · simp [wt, e]

lemma wedge_dup (a : Fin k → Fin n) (h : ¬ Function.Injective a) : wedge G a = 0 := by
  classical
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i, j, e, ne⟩ := h
  exact (exteriorPower.ιMulti (EdgeRing G) k).map_eq_zero_of_eq _ (by simp [e]) ne

lemma wedge_step (a : Fin k → Fin n) (v : Fin n) (h : ¬G.Adj v v) (i : Fin k)
    (e : a i = v) (hne : ∀ j, j ≠ i → a j ≠ v) :
    altRow k (step G v) (wedge G a) = ∑ w, wt G v w • wedge G (Function.update a i w) := by
  let f := Matrix.toLin' (step G v).transpose
  let m := (exteriorPower.ιMulti (EdgeRing G) k (M := Fin n → EdgeRing G)).toMultilinearMap
  change exteriorPower.map k f _ = _
  rw [wedge, exteriorPower.map_apply_ιMulti]
  have H : (f ∘ (ef G ∘ a)) = Function.update (ef G ∘ a) i (∑ w, wt G v w • ef G w) := by
    funext j
    by_cases ej : j = i
    · subst j
      simpa [f, e] using moving G v h
    · simpa [f, Function.update_of_ne ej] using single_step G v (a j) (hne j ej)
  rw [H]
  change m _ = _
  rw [MultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [MultilinearMap.map_update_smul]
  change wt G v w • m _ = wt G v w • m (ef G ∘ Function.update a i w)
  congr 2
  funext j
  by_cases ej : j = i <;> simp [Function.comp_def, ej]

lemma wedge_stay (a : Fin k → Fin n) (v : Fin n) (hne : ∀ j, a j ≠ v) :
    altRow k (step G v) (wedge G a) = wedge G a := by
  simp only [altRow, wedge, exteriorPower.map_apply_ιMulti]
  congr 1
  funext j
  exact single_step G v (a j) (hne j)

lemma op_cons (v : Fin n) (l : List (Fin n)) :
    op G k (v :: l) = op G k l * altRow k (step G v) := by
  simp [op]

noncomputable def coeff (b : Fin k → Fin n) :
    ↥(ExteriorAlgebra.exteriorPower (EdgeRing G) k (Fin n → EdgeRing G)) →ₗ[EdgeRing G] EdgeRing G :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi (fun i => LinearMap.proj (b i))))

lemma ent (l : List (Fin n)) (a b : Fin k → Fin n) :
    exteriorEntry (op G k l) a b = coeff G b (op G k l (wedge G a)) := rfl

noncomputable def sg (σ : Equiv.Perm (Fin k)) : EdgeRing G := ↑(↑(Equiv.Perm.sign σ) : ℤ)

lemma base (a b : Fin k → Fin n) :
    exteriorEntry (op G k []) a b = ∑ σ : Equiv.Perm (Fin k),
      sg G σ * (if a = b ∘ σ then 1 else 0) := by
  classical
  simp only [op, List.reverse_nil, List.map_nil, List.prod_nil, exteriorEntry, Module.End.one_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.compLinearMap_apply]
  let M : Matrix (Fin k) (Fin k) (EdgeRing G) := Matrix.of (fun j i => ef G (a i) (b j))
  change M.transpose.det = _
  rw [Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ hσ
  change sg G σ * (∏ i, ef G (a i) (b (σ i))) = _
  congr 1
  split_ifs with h
  · subst a
    exact Finset.prod_eq_one fun i hi => by simp [ef]
  · have he : ∃ i, a i ≠ b (σ i) := by
      by_contra hh
      push Not at hh
      exact h (funext hh)
    obtain ⟨i, hi⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ef, Ne.symm hi])

section
variable {G} {u v w z x : Fin n} {s : Finset (Fin n)}

-- Only nonterminal vertices still have to be processed.
def Good (G : Digraph (Fin n)) (l : List (Fin n)) (u z : Fin n) (s : Finset (Fin n)) : Prop :=
  IsPathVertices G u z s ∧ ∀ x ∈ s, x ≠ z → x ∈ l

lemma hd (p : IsPathVertices G u z s) : u ∈ s := by
  unfold IsPathVertices at p
  simpa using List.mem_of_head? p.1

lemma lo (p : IsPathVertices G u z s) (hx : x ∈ s) : u ≤ x := by
  have hp := s.sortedLT_sort.pairwise
  have hx' : x ∈ s.sort (· ≤ ·) := by simpa
  unfold IsPathVertices at p
  revert p hp hx'
  cases s.sort (· ≤ ·) with
  | nil => simp
  | cons a l =>
    intro p hp hx'
    have e : a = u := by simpa using p.1
    subst a
    rcases List.mem_cons.mp hx' with rfl | hx'
    · rfl
    · exact ((List.pairwise_cons.mp hp).1 x hx').le

lemma hi (p : IsPathVertices G u z s) (hx : x ∈ s) : x ≤ z := by
  have hp := s.sortedLT_sort.pairwise
  have hx' : x ∈ (s.sort (· ≤ ·)).reverse := by simpa
  have hh : (s.sort (· ≤ ·)).reverse.head? = some z := by
    rw [List.head?_reverse]
    exact p.2.1
  rw [← List.pairwise_reverse] at hp
  revert hp hx' hh
  cases (s.sort (· ≤ ·)).reverse with
  | nil => simp
  | cons a l =>
    intro hp hx' hh
    have e : a = z := by simpa using hh
    subst a
    rcases List.mem_cons.mp hx' with rfl | hx'
    · rfl
    · exact ((List.pairwise_cons.mp hp).1 x hx').le

lemma eqsing (p : IsPathVertices G u u s) : s = {u} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  exact ⟨hd p, fun _ hx => le_antisymm (hi p hx) (lo p hx)⟩

lemma goodsing (l : List (Fin n)) (u : Fin n) : Good G l u u {u} := by
  simp [Good, IsPathVertices]

lemma wt_single (G : Digraph (Fin n)) (u : Fin n) : pathWeight G {u} = 1 := by
  simp [pathWeight]

lemma sort_erase (p : IsPathVertices G v z s) :
    s.sort (· ≤ ·) = v :: (s.erase v).sort (· ≤ ·) := by
  conv_lhs => rw [← Finset.insert_erase (hd p)]
  exact Finset.sort_insert _ (fun x hx => lo p (Finset.mem_of_mem_erase hx)) (by simp)

lemma front (p : IsPathVertices G w z s) (hv : v < w) :
    (IsPathVertices G v z (insert v s) ↔ G.Adj v w) ∧
    pathWeight G (insert v s) = adjacency G v w * pathWeight G s := by
  have e := Finset.sort_insert (· ≤ ·) (s := s) (a := v)
    (fun x hx => hv.le.trans (lo p hx)) (fun hv' => hv.not_ge (lo p hv'))
  unfold IsPathVertices at p
  unfold IsPathVertices pathWeight
  rw [e]
  cases he : s.sort (· ≤ ·) with
  | nil => simp [he] at p
  | cons a l =>
    have ea : a = w := by simpa [he] using p.1
    subst a
    simp only [he] at p
    simp [p.2.1, p.2.2, List.isChain_cons_cons]

lemma split (p : IsPathVertices G v z s) (h : v ≠ z) :
    ∃ w, v < w ∧ G.Adj v w ∧ IsPathVertices G w z (s.erase v) := by
  have hs := s.sortedLT_sort.pairwise
  have e := sort_erase p
  unfold IsPathVertices at p ⊢
  rw [e] at p hs
  cases he : (s.erase v).sort (· ≤ ·) with
  | nil => simp [he, h] at p
  | cons w l =>
    simp [he, List.isChain_cons_cons] at p
    exact ⟨w, (List.pairwise_cons.mp hs).1 w (by simp [he]), p.2.1, rfl, p.1, p.2.2⟩

lemma athead {l : List (Fin n)} (hl : ∀ x ∈ l, v < x)
    (p : Good G (v :: l) u z s) (hv : v ∈ s) : u = v := by
  by_contra h
  have huv := lt_of_le_of_ne (lo p.1 hv) h
  have huz : u ≠ z := by
    intro e
    subst z
    simp [eqsing p.1, Ne.symm h] at hv
  rcases List.mem_cons.mp (p.2 u (hd p.1) huz) with e | hu
  · exact h e
  · exact huv.not_gt (hl u hu)

lemma grow {l : List (Fin n)} (p : Good G l u z s) : Good G (v :: l) u z s :=
  ⟨p.1, fun x hx hxz => List.mem_cons_of_mem v (p.2 x hx hxz)⟩

lemma dropHead {l : List (Fin n)} (hl : ∀ x ∈ l, v < x) (h : u ≠ v) :
    Good G (v :: l) u z s ↔ Good G l u z s := by
  refine ⟨fun p => ⟨p.1, fun x hx hxz => ?_⟩, grow⟩
  rcases List.mem_cons.mp (p.2 x hx hxz) with rfl | hx'
  · exact (h (athead hl p hx)).elim
  · exact hx'

lemma term {l : List (Fin n)} (hv : v ∉ l) (p : Good G l v z s) : z = v ∧ s = {v} := by
  have e : v = z := by
    by_contra h
    exact hv (p.2 v (hd p.1) h)
  subst z
  exact ⟨rfl, eqsing p.1⟩

lemma extend {l : List (Fin n)} (h : ∀ ⦃u v⦄, G.Adj u v → u < v) (hv : v ∉ l)
    (e : w = v ∨ G.Adj v w) (p : Good G l w z s) :
    Good G (v :: l) v z (insert v s) ∧
    pathWeight G (insert v s) = wt G v w * pathWeight G s ∧
    ((insert v s : Finset (Fin n)).erase v |>.sort (· ≤ ·) |>.head?).getD v = w := by
  rcases e with rfl | e
  · obtain ⟨rfl, rfl⟩ := term hv p
    simp [goodsing, wt]
  · have hvw := h e
    have nmem : v ∉ s := fun hv' => hvw.not_ge (lo p.1 hv')
    obtain ⟨hp, hw⟩ := front p.1 hvw
    refine ⟨⟨hp.mpr e, fun x hx hxz => ?_⟩, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp
      · exact List.mem_cons_of_mem _ (p.2 x hx' hxz)
    · simpa [wt, hvw.ne] using hw
    · rw [Finset.erase_insert nmem]
      change ((s.sort (· ≤ ·)).head?).getD v = w
      rw [p.1.1]
      rfl

lemma unextend {l : List (Fin n)} (p : Good G (v :: l) v z s) :
    ∃ w q, (w = v ∨ G.Adj v w) ∧ Good G l w z q ∧ q ⊆ s ∧ insert v q = s := by
  by_cases e : v = z
  · subst z
    have hs := eqsing p.1
    exact ⟨v, {v}, Or.inl rfl, goodsing l v, by simp [hs], by simp [hs]⟩
  · obtain ⟨w, _, he, hp⟩ := split p.1 e
    refine ⟨w, s.erase v, Or.inr he, ⟨hp, ?_⟩, Finset.erase_subset _ _, Finset.insert_erase (hd p.1)⟩
    intro x hx hxz
    exact (List.mem_cons.mp (p.2 x (Finset.mem_of_mem_erase hx) hxz)).resolve_left
      (Finset.ne_of_mem_erase hx)

variable {l : List (Fin n)} {a c : Fin k → Fin n} {i : Fin k}

noncomputable def fam (G : Digraph (Fin n)) (l : List (Fin n)) (a c : Fin k → Fin n) :
    Finset (Fin k → Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun p => (∀ j, Good G l (a j) (c j) (p j)) ∧
    Pairwise (fun j j' => Disjoint (p j) (p j')))

@[simp] lemma mem_fam {p : Fin k → Finset (Fin n)} : p ∈ fam G l a c ↔
    (∀ j, Good G l (a j) (c j) (p j)) ∧ Pairwise (fun j j' => Disjoint (p j) (p j')) := by
  classical
  simp [fam]

noncomputable def value (G : Digraph (Fin n)) (l : List (Fin n)) (a c : Fin k → Fin n) : EdgeRing G :=
  ∑ p ∈ fam G l a c, ∏ j, pathWeight G (p j)

lemma vstay (hl : ∀ x ∈ l, v < x) (ha : ∀ j, a j ≠ v) :
    value G (v :: l) a c = value G l a c := by
  have hh : fam G (v :: l) a c = fam G l a c := by
    ext p
    simp only [mem_fam, dropHead hl (ha _)]
  simp only [value, hh]

lemma vnil : value G [] a c = if a = c ∧ Function.Injective a then 1 else 0 := by
  classical
  by_cases H : a = c ∧ Function.Injective a
  · obtain ⟨rfl, ha⟩ := H
    have hh : fam G [] a a = {fun j => {a j}} := by
      ext p
      simp only [mem_fam, Finset.mem_singleton]
      constructor
      · intro hp
        funext j
        exact (term (by simp) (hp.1 j)).2
      · rintro rfl
        exact ⟨fun j => goodsing [] (a j), fun j j' ne => by simpa using (ha.ne ne)⟩
    simp [value, hh, ha, wt_single]
  · have hh : fam G [] a c = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hdj⟩ := mem_fam.mp hp
      apply H
      exact ⟨funext (fun j => (term (by simp) (hp j)).1.symm), fun j j' h => by
        by_contra ne
        exact Finset.disjoint_left.mp (hdj ne) (hd (hp j).1) (h ▸ hd (hp j').1)⟩
    simp [value, hh, H]

lemma vdup (ha : ¬Function.Injective a) : value G l a c = 0 := by
  classical
  have hh : fam G l a c = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, hdj⟩ := mem_fam.mp hp
    apply ha
    intro j j' h
    by_contra ne
    exact Finset.disjoint_left.mp (hdj ne) (hd (hp j).1) (h ▸ hd (hp j').1)
  simp [value, hh]

lemma prod_insert_path (p : Fin k → Finset (Fin n)) (r : EdgeRing G)
    (h : pathWeight G (insert v (p i)) = r * pathWeight G (p i)) :
    (∏ j, pathWeight G (Function.update p i (insert v (p i)) j)) = r * ∏ j, pathWeight G (p j) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ (fun j => pathWeight G (p j)) (Finset.mem_univ i)]
  rw [Function.update_self, h, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

set_option maxHeartbeats 600000 in
lemma vstep (h : ∀ ⦃u v⦄, G.Adj u v → u < v) (hl : ∀ x ∈ l, v < x)
    (e : a i = v) (hne : ∀ j, j ≠ i → a j ≠ v) :
    value G (v :: l) a c = ∑ w, wt G v w * value G l (Function.update a i w) c := by
  classical
  have hv : v ∉ l := fun hm => (lt_irrefl v) (hl v hm)
  let S := (Finset.univ : Finset (Fin n)).filter (fun w => w = v ∨ G.Adj v w)
  let f := fun w => fam G l (Function.update a i w) c
  have hS (w : Fin n) : w ∈ S ↔ w = v ∨ G.Adj v w := by simp [S]
  symm
  calc
    _ = ∑ w ∈ S, wt G v w * value G l (Function.update a i w) c := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      have hh : ¬(w = v ∨ G.Adj v w) := fun p => hw ((hS w).2 p)
      simp [wt, Ne.symm (fun e => hh (Or.inl e)), adjzero G v w (fun e => hh (Or.inr e))]
    _ = (S.sigma f).sum (fun q => wt G v q.1 * ∏ j, pathWeight G (q.2 j)) := by
      simp only [value, Finset.mul_sum]
      exact Finset.sum_sigma' S f _
    _ = _ := by
      unfold value
      let lift : (_ : Fin n) × (Fin k → Finset (Fin n)) → Fin k → Finset (Fin n) :=
        fun q => Function.update q.2 i (insert v (q.2 i))
      have spec (q : (_ : Fin n) × (Fin k → Finset (Fin n))) (hq : q ∈ S.sigma f) :=
        Finset.mem_sigma.mp hq
      have paths (q : (_ : Fin n) × (Fin k → Finset (Fin n))) (hq : q ∈ S.sigma f) :=
        mem_fam.mp (spec q hq).2
      have extn (q : (_ : Fin n) × (Fin k → Finset (Fin n))) (hq : q ∈ S.sigma f) :=
        extend h hv ((hS q.1).1 (spec q hq).1) (show Good G l q.1 (c i) (q.2 i) from
          by simpa [Function.update_self] using (paths q hq).1 i)
      apply Finset.sum_nbij lift
      · intro q hq
        obtain ⟨hp, hdj⟩ := paths q hq
        have out (j : Fin k) (hj : j ≠ i) : Good G (v :: l) (a j) (c j) (q.2 j) :=
          grow (by simpa [Function.update_of_ne hj] using hp j)
        have avoid (j : Fin k) (hj : j ≠ i) : v ∉ q.2 j :=
          fun hm => hne j hj (athead hl (out j hj) hm)
        apply mem_fam.mpr
        constructor
        · intro j
          by_cases hj : j = i
          · subst j
            simpa [lift, e] using (extn q hq).1
          · simpa [lift, Function.update_of_ne hj] using out j hj
        · intro j j' ne
          by_cases hj : j = i
          · subst j
            simpa [lift, Function.update_of_ne ne.symm, Finset.disjoint_insert_left, avoid j' ne.symm] using hdj ne
          · by_cases hj' : j' = i
            · subst j'
              simpa [lift, Function.update_of_ne hj, Finset.disjoint_insert_right, avoid j hj] using hdj ne
            · simpa [lift, Function.update_of_ne hj, Function.update_of_ne hj'] using hdj ne
      · intro q hq q' hq' he
        have ei : insert v (q.2 i) = insert v (q'.2 i) := by
          simpa [lift] using congrFun he i
        have ew : q.1 = q'.1 := by
          rw [← (extn q hq).2.2, ← (extn q' hq').2.2, ei]
        have eqi : q.2 i = q'.2 i := by
          have P (r : (_ : Fin n) × (Fin k → Finset (Fin n))) (hr : r ∈ S.sigma f) :
              Good G l r.1 (c i) (r.2 i) := by simpa using (paths r hr).1 i
          by_cases ed : q.1 = v
          · have h1 := (term hv (ed ▸ P q hq)).2
            have h2 := (term hv ((ew.symm.trans ed) ▸ P q' hq')).2
            exact h1.trans h2.symm
          · have ne (r : (_ : Fin n) × (Fin k → Finset (Fin n))) (hr : r ∈ S.sigma f)
                (ed : r.1 ≠ v) : v ∉ r.2 i := by
              have hvw := h (((hS r.1).1 (spec r hr).1).resolve_left ed)
              exact fun hm => hvw.not_ge (lo (P r hr).1 hm)
            have er := congrArg (fun s : Finset (Fin n) => s.erase v) ei
            simpa [Finset.erase_insert (ne q hq ed), Finset.erase_insert (ne q' hq' (ew ▸ ed))] using er
        have ef : q.2 = q'.2 := by
          funext j
          by_cases hj : j = i
          · subst j; exact eqi
          · simpa [lift, Function.update_of_ne hj] using congrFun he j
        exact Sigma.ext ew (heq_of_eq ef)
      · intro p hp
        obtain ⟨hp, hdj⟩ := mem_fam.mp hp
        obtain ⟨w, q, hw, hq, hs, he⟩ := unextend (show Good G (v :: l) v (c i) (p i) from by simpa [e] using hp i)
        refine ⟨⟨w, Function.update p i q⟩, Finset.mem_sigma.mpr ⟨(hS w).2 hw, ?_⟩, ?_⟩
        · apply mem_fam.mpr
          constructor
          · intro j
            by_cases hj : j = i
            · subst j; simpa using hq
            · simpa [Function.update_of_ne hj] using (dropHead hl (hne j hj)).mp (hp j)
          · have sub (j : Fin k) : Function.update p i q j ⊆ p j := by
              by_cases hj : j = i
              · subst j; simpa using hs
              · simp [Function.update_of_ne hj]
            exact fun j j' ne => (hdj ne).mono (sub j) (sub j')
        · funext j
          by_cases hj : j = i
          · subst j; simpa [lift] using he
          · simp [lift, Function.update_of_ne hj]
      · intro q hq
        exact (prod_insert_path q.2 _ (extn q hq).2.1).symm
end

lemma secondAux (h : ∀ ⦃u v⦄, G.Adj u v → u < v) (l : List (Fin n)) (hl : l.Pairwise (· < ·))
    (a b : Fin k → Fin n) : exteriorEntry (op G k l) a b =
      ∑ σ : Equiv.Perm (Fin k), sg G σ * value G l a (b ∘ σ) := by
  classical
  induction l generalizing a with
  | nil =>
    by_cases ha : Function.Injective a
    · simp only [base, vnil, ha, and_true]
    · simp [ent, wedge_dup G a ha, vdup ha]
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := List.pairwise_cons.mp hl
    by_cases ha : Function.Injective a
    · by_cases ex : ∃ i, a i = v
      · obtain ⟨i, hi⟩ := ex
        have hne (j : Fin k) (hj : j ≠ i) : a j ≠ v := fun e => hj (ha (e.trans hi.symm))
        rw [ent, op_cons, Module.End.mul_apply, wedge_step G a v (fun e => (lt_irrefl v) (h e)) i hi hne]
        simp only [map_sum, map_smul, smul_eq_mul]
        simp only [← ent, ih hl, vstep h hv hi hne, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
      · have hne : ∀ j, a j ≠ v := fun j hj => ex ⟨j, hj⟩
        rw [ent, op_cons, Module.End.mul_apply, wedge_stay G a v hne, ← ent, ih hl]
        simp only [vstay hv hne]
    · simp [ent, wedge_dup G a ha, vdup ha]

lemma second (h : ∀ ⦃u v⦄, G.Adj u v → u < v) (a b : Fin k → Fin n) :
    exteriorEntry (op G k (List.finRange n)) a b = signedPathSum G a b := by
  classical
  rw [secondAux G h _ (List.pairwise_lt_finRange n)]
  simp [signedPathSum, value, fam, Good, sg, Function.comp_def]

end LG

theorem OMA.solution : type_of% @OMA.S_mo_418328.main := by
  intro n G h k
  exact ⟨LG.first G h k, LG.second G h⟩
