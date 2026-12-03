import OMAStatements.S_mo_372427

open OMA.S_mo_372427
open scoped BigOperators

namespace ResonanceCounter

def a : Finset (Fin 6) := {0, 3, 4}
def b : Finset (Fin 6) := {1, 3, 5}
def c : Finset (Fin 6) := {2, 4, 5}
def exc : Finset (Finset (Fin 6)) := {a, b, c}
def coords : Fin 6 → ℤ := ![-11, -101, -110, 1, 10, 100]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma coords_zero (s : Finset (Fin 6)) (hs : s.Nonempty) : (∑ i ∈ s, coords i) = 0 ↔ s ∈ exc := by
  revert s
  decide +revert

lemma mem_path {n : ℕ} (p : RootedTree n) (i j : Fin n) :
    j ∈ pathLabels p i ↔ ∃ k : ℕ, p.1^[k] i.succ = j.succ := by
  simp [pathLabels]

lemma self_path {n : ℕ} (p : RootedTree n) (i : Fin n) : i ∈ pathLabels p i :=
  (mem_path p i i).2 ⟨0, rfl⟩

lemma trans_path {n : ℕ} (p : RootedTree n) {i j k : Fin n}
    (h : j ∈ pathLabels p i) (g : k ∈ pathLabels p j) : k ∈ pathLabels p i := by
  obtain ⟨u, hu⟩ := (mem_path p i j).1 h
  obtain ⟨v, hv⟩ := (mem_path p j k).1 g
  exact (mem_path p i k).2 ⟨v + u, by rwa [Function.iterate_add_apply, hu]⟩

lemma compare_path {n : ℕ} (p : RootedTree n) {i j k : Fin n}
    (h : j ∈ pathLabels p i) (g : k ∈ pathLabels p i) : j ∈ pathLabels p k ∨ k ∈ pathLabels p j := by
  obtain ⟨u, hu⟩ := (mem_path p i j).1 h
  obtain ⟨v, hv⟩ := (mem_path p i k).1 g
  rcases Nat.le_total v u with hle | hle
  · left
    refine (mem_path p k j).2 ⟨u-v, ?_⟩
    rwa [← hv, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  · right
    refine (mem_path p j k).2 ⟨v-u, ?_⟩
    rwa [← hu, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]

lemma paths_inj {n : ℕ} (p : RootedTree n) : Function.Injective (pathLabels p) := by
  intro i j hij
  obtain ⟨u, hu⟩ := (mem_path p i j).1 (hij ▸ self_path p j)
  obtain ⟨v, hv⟩ := (mem_path p j i).1 (hij ▸ self_path p i)
  by_cases hz : u = 0
  · subst u
    exact Fin.succ_injective _ hu
  have hp : Function.IsPeriodicPt p.1 (v + u) i.succ := by
    change p.1^[v+u] i.succ = i.succ
    rwa [Function.iterate_add_apply, hu]
  obtain ⟨k, hk⟩ := p.2.2 i.succ
  have hmul : k ≤ (v+u)*k := by
    calc
      k = 1*k := by simp
      _ ≤ (v+u)*k := Nat.mul_le_mul_right k (by omega)
  have hroot : ∀ l : ℕ, p.1^[l] 0 = 0 := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ih, p.2.1]
  have heq := (hp.mul_const k).isFixedPt
  change p.1^[(v+u)*k] i.succ = i.succ at heq
  rw [← Nat.sub_add_cancel hmul, Function.iterate_add_apply, hk, hroot] at heq
  exact (Fin.succ_ne_zero _ heq.symm).elim

noncomputable def pathSet (p : RootedTree 6) : Finset (Finset (Fin 6)) := Finset.univ.image (pathLabels p)

lemma exc_not_subset (p : RootedTree 6) : ¬ exc ⊆ pathSet p := by
  intro h
  have ha : a ∈ pathSet p := h (by decide)
  have hb : b ∈ pathSet p := h (by decide)
  have hc : c ∈ pathSet p := h (by decide)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hc
  have h3 : (3 : Fin 6) ∈ pathLabels p j := by rw [hj]; decide
  have h5 : (5 : Fin 6) ∈ pathLabels p j := by rw [hj]; decide
  rcases compare_path p h3 h5 with h35 | h53
  · have h5k : (5 : Fin 6) ∈ pathLabels p k := by rw [hk]; decide
    have hh := trans_path p h5k h35
    rw [hk] at hh
    exact (by decide : (3 : Fin 6) ∉ c) hh
  · have h3i : (3 : Fin 6) ∈ pathLabels p i := by rw [hi]; decide
    have hh := trans_path p h3i h53
    rw [hi] at hh
    exact (by decide : (5 : Fin 6) ∉ a) hh

abbrev P := MvPolynomial (Fin 6) ℂ
abbrev F := RationalFunctions 6
noncomputable def ev : P →+* ℂ := MvPolynomial.eval fun i => (coords i : ℂ)
noncomputable def emb : P →+* F := algebraMap P F
noncomputable def lin (s : Finset (Fin 6)) : P := ∑ i ∈ s, MvPolynomial.X i
noncomputable def pr (s : Finset (Finset (Fin 6))) : P := ∏ t ∈ s, lin t

lemma ev_lin (s : Finset (Fin 6)) (hs : s.Nonempty) : ev (lin s) = 0 ↔ s ∈ exc := by
  rw [← coords_zero s hs]
  have he : ev (lin s) = ((∑ i ∈ s, coords i : ℤ) : ℂ) := by
    simp [ev, lin, map_sum]
  rw [he]
  exact Int.cast_eq_zero

lemma emb_inj : Function.Injective emb := IsFractionRing.injective P F

lemma emb_ne {x : P} (h : ev x ≠ 0) : emb x ≠ 0 := by
  intro hn
  have hx : x = 0 := emb_inj (by simpa using hn)
  simp [hx] at h

lemma lin_ne (s : Finset (Fin 6)) (h : s.Nonempty) : lin s ≠ 0 := by
  intro hz
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 6 => (1 : ℂ))) hz
  simp [lin, map_sum, Finset.card_ne_zero.mpr h] at he

noncomputable def cut (g : P) : Submodule ℂ F where
  carrier := {x | ∃ u v : P, ev u = 0 ∧ ev v ≠ 0 ∧ emb g * x = emb u / emb v}
  zero_mem' := ⟨0, 1, by simp, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨u, v, hu, hv, hx⟩ ⟨a, b, ha, hb, hy⟩
    refine ⟨u*b+a*v, v*b, by simp [hu, ha], by simp [hv, hb], ?_⟩
    rw [mul_add, hx, hy, map_add, map_mul, map_mul, map_mul]
    simpa only [mul_comm (emb v) (emb a)] using div_add_div (emb u) (emb a) (emb_ne hv) (emb_ne hb)
  smul_mem' := by
    rintro z x ⟨u, v, hu, hv, hx⟩
    refine ⟨MvPolynomial.C z * u, v, by simp [hu], hv, ?_⟩
    have hz : (algebraMap ℂ F) z = emb (MvPolynomial.C z) := IsScalarTower.algebraMap_apply ℂ P F z
    rw [Algebra.smul_def, mul_left_comm, hx, map_mul, hz, mul_div_assoc]

lemma cut_excludes (g v : P) (hv : ev v ≠ 0) (x : F) (hx : emb g * x = 1 / emb v) :
    x ∉ cut g := by
  rintro ⟨u, w, hu, hw, he⟩
  rw [hx] at he
  have he' := (div_eq_div_iff (emb_ne hv) (emb_ne hw)).mp he
  have hh : w = u * v := emb_inj (by simpa only [map_mul, one_mul] using he')
  exact hw (by rw [hh, map_mul, hu, zero_mul])

noncomputable def mat (I : Fin 6 → Finset (Fin 6)) : Matrix (Fin 6) (Fin 6) P :=
  Matrix.of (fun i j => if j ∈ I i then 1 else 0)

lemma wedge_eq (I : Fin 6 → Finset (Fin 6))
    (hI : Function.Injective I) : wedgeCoeff I = emb (mat I).det / emb (pr (Finset.univ.image I)) := by
  classical
  have hm : emb.mapMatrix (mat I) = Matrix.of (fun i j => if j ∈ I i then (1 : F) else 0) := by
    ext i j
    by_cases h : j ∈ I i <;> simp [mat, h]
  unfold wedgeCoeff
  rw [← hm, ← RingHom.map_det, pr, map_prod, Finset.prod_image (fun i _ j _ h => hI h)]
  rfl

lemma pr_split (s t : Finset (Finset (Fin 6))) : pr (s \ t) * pr (s ∩ t) = pr s := by
  simpa only [pr, Finset.sdiff_inter_self_left] using
    (Finset.prod_sdiff (f := lin) (Finset.inter_subset_left : s ∩ t ⊆ s))

lemma pr_emb_ne (s : Finset (Finset (Fin 6))) (hs : ∀ t ∈ s, t.Nonempty) : emb (pr s) ≠ 0 := by
  intro h
  have hp : pr s = 0 := emb_inj (by simpa using h)
  exact (Finset.prod_ne_zero_iff.mpr (fun t ht => lin_ne t (hs t ht))) hp

lemma cancel_pr (d : P) (s : Finset (Finset (Fin 6))) (hs : ∀ t ∈ s, t.Nonempty) :
    emb (pr exc) * (emb d / emb (pr s)) =
      emb (d * pr (exc \ s)) / emb (pr (s \ exc)) := by
  have hi : emb (pr (exc ∩ s)) ≠ 0 := pr_emb_ne _ (fun t ht => hs t (Finset.mem_inter.mp ht).2)
  have hd : emb (pr (s \ exc)) ≠ 0 := pr_emb_ne _ (fun t ht => hs t (Finset.mem_sdiff.mp ht).1)
  rw [← pr_split exc s, ← pr_split s exc, Finset.inter_comm s exc]
  simp only [map_mul]
  field_simp

lemma ev_pr_rem (s : Finset (Finset (Fin 6))) (hs : ∀ t ∈ s, t.Nonempty) : ev (pr (s \ exc)) ≠ 0 := by
  rw [pr, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  have h := Finset.mem_sdiff.mp ht
  exact fun hz => h.2 ((ev_lin t (hs t h.1)).1 hz)

lemma tree_in_cut (p : RootedTree 6) : wedgeCoeff (pathLabels p) ∈ cut (pr exc) := by
  have hs : ∀ t ∈ pathSet p, t.Nonempty := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨i, self_path p i⟩
  obtain ⟨t, ht, htp⟩ : ∃ t ∈ exc, t ∉ pathSet p := by
    classical
    by_contra hn
    apply exc_not_subset p
    intro t ht
    by_contra htp
    exact hn ⟨t, ht, htp⟩
  have hne : t.Nonempty := by
    have hh : ∀ s ∈ exc, (s : Finset (Fin 6)).Nonempty := by decide
    exact hh t ht
  have hzero : ev (pr (exc \ pathSet p)) = 0 := by
    rw [pr, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨ht, htp⟩) ((ev_lin t hne).2 ht)
  refine ⟨(mat (pathLabels p)).det * pr (exc \ pathSet p), pr (pathSet p \ exc),
    by simp [hzero], ev_pr_rem _ hs, ?_⟩
  rw [wedge_eq _ (paths_inj p)]
  exact cancel_pr _ (pathSet p) hs

def witness : Fin 6 → Finset (Fin 6) := ![a, b, c, {3}, {4}, {5}]
def witnessSet : Finset (Finset (Fin 6)) := Finset.univ.image witness

lemma witness_inj : Function.Injective witness := by
  change ∀ i j : Fin 6, witness i = witness j → i = j
  decide

lemma witness_det : (mat witness).det = 1 := by
  have htri : (mat witness).IsUpperTriangular := by
    have hn : ∀ i j : Fin 6, j < i → j ∉ witness i := by decide
    intro i j hij
    simp [mat, hn i j hij]
  have hd : ∀ i : Fin 6, i ∈ witness i := by decide
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [mat, hd]

lemma witness_out : wedgeCoeff witness ∉ cut (pr exc) := by
  have hsub : exc ⊆ witnessSet := by decide
  have hs : ∀ t ∈ witnessSet, (t : Finset (Fin 6)).Nonempty := by decide
  apply cut_excludes _ _ (ev_pr_rem witnessSet hs)
  rw [wedge_eq _ witness_inj]
  change emb (pr exc) * (emb (mat witness).det / emb (pr witnessSet)) = _
  rw [cancel_pr _ witnessSet hs, witness_det, Finset.sdiff_eq_empty_iff_subset.mpr hsub]
  simp [pr]

end ResonanceCounter

open ResonanceCounter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372427.main) := by
  intro h
  have htree : Submodule.span ℂ (Set.range (fun p : RootedTree 6 => wedgeCoeff (pathLabels p))) ≤ cut (pr exc) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact tree_in_cut p
  have hw : ∀ i : Fin 6, (witness i).Nonempty := by decide
  apply witness_out
  apply htree
  rw [← h 6]
  apply Submodule.subset_span
  exact ⟨fun i => ⟨witness i, hw i⟩, rfl⟩
