import OMAStatements.S_mo_236434

namespace OMA.MO236434

open Finset MeasureTheory ProbabilityTheory

abbrev label {P : ℕ} (v : Fin P) : ℤ := (v.val : ℤ) + 1

lemma label_bounds {P : ℕ} (v : Fin P) : 1 ≤ label v ∧ label v ≤ (P : ℤ) := by
  have := v.isLt
  dsimp [label]
  omega

lemma label_injective {P : ℕ} : Function.Injective (@label P) := by
  intro x y h
  apply Fin.ext
  dsimp [label] at h
  omega

lemma filter_ofFn {N : ℕ} (f : Fin N → ℤ) (p : ℤ → Prop) [DecidablePred p] :
    ((List.ofFn f).filter (fun z => decide (p z))).length =
      (univ.filter fun i => p (f i)).card := by
  first
  | simp only [← List.countP_eq_length_filter, List.countP_ofFn, decide_eq_true_eq]
  | induction N with
    | zero => simp
    | succ N ih =>
      rw [List.ofFn_succ, Fin.card_filter_univ_succ]
      by_cases h : p (f 0) <;> simp [h, ih]

lemma card_reindex {N : ℕ} (e : Equiv.Perm (Fin N)) (p : Fin N → Prop)
    [DecidablePred p] :
    (univ.filter p).card = (univ.filter fun i => p (e i)).card := by
  apply Finset.card_equiv e.symm
  intro i
  simp

lemma sorted_rank {P N : ℕ} (s : Fin N → Fin P) (j : Fin N) (z : ℤ) :
    label (s (Tuple.sort s j)) = z ↔
      ((List.ofFn fun i => label (s i)).filter (fun x => decide (x < z))).length ≤ j.val ∧
      j.val < ((List.ofFn fun i => label (s i)).filter (fun x => decide (x ≤ z))).length := by
  let f : Fin N → ℤ := fun i => label (s (Tuple.sort s i))
  have hf : Monotone f := by
    intro x y h
    have h' := Tuple.monotone_sort s h
    change (s (Tuple.sort s x)).val ≤ (s (Tuple.sort s y)).val at h'
    change label (s (Tuple.sort s x)) ≤ label (s (Tuple.sort s y))
    dsimp [label]
    omega
  rw [filter_ofFn, filter_ofFn]
  rw [card_reindex (Tuple.sort s) (fun i => label (s i) < z),
    card_reindex (Tuple.sort s) (fun i => label (s i) ≤ z)]
  change f j = z ↔ _
  rw [← Nat.not_lt, Tuple.lt_card_lt_iff_apply_lt_of_monotone hf,
    Tuple.lt_card_le_iff_apply_le_of_monotone hf]
  omega

def ranks {P n m : ℕ} (a b : Fin m → ℤ) (u : Fin n → Fin P) : Prop :=
  let values := List.ofFn (fun j => label (u j)) ++ List.ofFn a
  ∀ i : Fin m,
    (values.filter (fun z => decide (z < b i))).length ≤ n + i.val ∧
    n + i.val < (values.filter (fun z => decide (z ≤ b i))).length

def event {P t m : ℕ} (j : Fin m → Fin t) (a b : Fin m → ℤ) (s : Fin t → Fin P) : Prop :=
  ∀ i, label (s (j i)) = a i ∧ label (s (Tuple.sort s (j i))) = b i

lemma event_card {P n m : ℕ} (a b : Fin m → ℤ) :
    (@Finset.filter (Fin (n + m) → Fin P) (event (Fin.natAdd n) a b)
      (Classical.decPred _) univ).card = S_mo_236434.prefixCount P n a b := by
  classical
  let pre (s : Fin (n + m) → Fin P) (i : Fin n) := s (Fin.castAdd m i)
  have hr (s : Fin (n + m) → Fin P) (ha : ∀ i, label (s (Fin.natAdd n i)) = a i) :
      (∀ i, label (s (Tuple.sort s (Fin.natAdd n i))) = b i) ↔ ranks a b (pre s) := by
    have he : (fun i => label (s i)) = Fin.append (fun i => label (pre s i)) a := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [pre]
      · simpa using ha i
    unfold ranks
    apply forall_congr'
    intro i
    rw [sorted_rank, he, List.ofFn_fin_append, Fin.val_natAdd]
  unfold S_mo_236434.prefixCount
  refine Finset.card_bij (fun s _ => pre s) ?_ ?_ ?_
  · intro s hs
    have h := (Finset.mem_filter.mp hs).2
    have ha := fun i => (h i).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (hr s ha).mp (fun i => (h i).2)⟩
    intro i
    rw [← ha i]
    exact label_bounds _
  · intro s hs q hq he
    have hs' := (Finset.mem_filter.mp hs).2
    have hq' := (Finset.mem_filter.mp hq).2
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact congrFun he i
    · exact label_injective ((hs' i).1.trans (hq' i).1.symm)
  · intro u hu
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hu).2
    let v (i : Fin m) : Fin P := ⟨(a i - 1).toNat, by have := ha i; omega⟩
    let s := Fin.append u v
    have hs : ∀ i, label (s (Fin.natAdd n i)) = a i := by
      intro i
      change label (Fin.append u v (Fin.natAdd n i)) = a i
      rw [Fin.append_right]
      have := ha i
      change ((a i - 1).toNat : ℤ) + 1 = a i
      omega
    have hpre : pre s = u := by
      funext i
      exact Fin.append_left u v i
    have hb' : ranks a b u := hb
    have hsort := (hr s hs).mpr (hpre.symm ▸ hb')
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ⟨hs i, hsort i⟩⟩, hpre⟩

lemma event_card_cast {P n m t : ℕ} (h : n + m = t) (a b : Fin m → ℤ) :
    (@Finset.filter (Fin t → Fin P) (event (Fin.cast h ∘ Fin.natAdd n) a b)
      (Classical.decPred _) univ).card = S_mo_236434.prefixCount P n a b := by
  subst t
  exact event_card a b

end OMA.MO236434

open Finset MeasureTheory ProbabilityTheory OMA.MO236434

theorem OMA.solution : type_of% @OMA.S_mo_236434.main := by
  classical
  intro P t k hP hk a b
  let : MeasurableSpace (Fin t → Fin P) := ⊤
  let n := t - (k + 1)
  have hsum : n + (k + 1) = t := by dsimp [n]; omega
  let j : Fin (k + 1) → Fin t := Fin.cast hsum ∘ Fin.natAdd n
  let E : Finset (Fin t → Fin P) := univ.filter (event j a b)
  have hE : (E : Set (Fin t → Fin P)) = {s | event j a b s} := by
    ext s
    simp [E]
  change ((uniformOn (Set.univ : Set (Fin t → Fin P))) {s | event j a b s}).toReal = _
  rw [← hE, ← Finset.coe_univ, uniformOn_apply_finset'
    MeasurableSpace.measurableSet_top MeasurableSpace.measurableSet_top, univ_inter]
  have hc : E.card = OMA.S_mo_236434.prefixCount P n a b := event_card_cast hsum a b
  rw [ENNReal.toReal_div, hc]
  simp [n]
