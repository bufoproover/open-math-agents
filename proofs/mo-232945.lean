import OMAStatements.S_mo_232945

open scoped BigOperators
open OMA.S_mo_232945

namespace OMA

section
variable {V : Type}

def follows (P : V → V → Prop) {n : ℕ} (f : Fin (n + 1) → V) : Prop :=
  ∀ i : Fin n, P (f i.castSucc) (f i.succ)

instance (P : V → V → Prop) [DecidableRel P] {n : ℕ} (f : Fin (n + 1) → V) :
    Decidable (follows P f) := by
  unfold follows
  infer_instance

lemma follows_cons (P : V → V → Prop) {n : ℕ} (a : V) (f : Fin (n + 1) → V) :
    follows P (Fin.cons a f) ↔ P a (f 0) ∧ follows P f := by
  simp [follows, Fin.forall_fin_succ]

variable [Fintype V] [DecidableEq V]

lemma power_count (P : V → V → Prop) [DecidableRel P] (n : ℕ) (u v : V) :
    ((Matrix.of fun a b => if P a b then (1 : ℤ) else 0) ^ n) u v =
    ∑ f : Fin (n + 1) → V, if f 0 = u ∧ f (Fin.last n) = v ∧ follows P f then 1 else 0 := by
  classical
  induction n generalizing u v with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Finset.sum_eq_single (fun _ => u)]
    · simp [follows]
    · intro f _ hf
      have h : f 0 ≠ u := by
        intro he
        apply hf
        funext i
        have : i = 0 := Fin.eq_of_val_eq (by have := i.isLt; omega)
        simpa only [this] using he
      simp [h]
    · simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 2) => V)
    rw [← e.sum_comp (fun f => if f 0 = u ∧ f (Fin.last (n + 1)) = v ∧ follows P f then (1 : ℤ) else 0),
      Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
    rw [Finset.sum_eq_single u]
    · simp only [true_and]
      rw [pow_succ', Matrix.mul_apply]
      simp only [Matrix.of_apply, ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_eq_single (f 0)]
      · have hc : follows P (Fin.consEquiv (fun _ : Fin (n + 2) => V) (u, f)) ↔
            P u (f 0) ∧ follows P f := follows_cons P u f
        by_cases hp : P u (f 0) <;> by_cases h1 : f (Fin.last n) = v <;>
          by_cases h2 : follows P f <;> simp [hc, hp, h1, h2]
      · intro w _ hw
        simp [hw.symm]
      · simp
    · intro a _ ha
      simp [ha]
    · simp

lemma subset_sign (r : Finset V) :
    (∑ s ∈ (Finset.univ : Finset V).powerset,
      if r ⊆ s then (-1 : ℤ) ^ (Fintype.card V - s.card) else 0) =
    if r = Finset.univ then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  calc
    _ = ∑ t ∈ rᶜ.powerset, (-1 : ℤ) ^ t.card := by
      apply Finset.sum_nbij' (fun s => sᶜ) (fun t => tᶜ)
      · intro s hs
        apply Finset.mem_powerset.mpr
        intro x hx
        simp only [Finset.mem_compl] at hx ⊢
        exact fun hr => hx ((Finset.mem_filter.mp hs).2 hr)
      · intro t ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        intro x hx
        simp only [Finset.mem_compl]
        intro hxt
        exact (Finset.mem_compl.mp (Finset.mem_powerset.mp ht hxt)) hx
      · simp
      · simp
      · intro s _
        rw [Finset.card_compl]
    _ = _ := by rw [Finset.sum_powerset_neg_one_pow_card]; simp

def visits {I : Type} [Fintype I] (f : I → V) : Finset V := Finset.univ.image f

lemma visits_subset {I W : Type} [Fintype I] [DecidableEq W] (f : I → W) (s : Finset W) :
    visits f ⊆ s ↔ ∀ i, f i ∈ s := by
  simp [visits, Finset.image_subset_iff]

def maskRel (P : V → V → Prop) (s : Finset V) (a b : V) : Prop :=
  a ∈ s ∧ b ∈ s ∧ P a b

instance (P : V → V → Prop) [DecidableRel P] (s : Finset V) : DecidableRel (maskRel P s) :=
  fun a b => by unfold maskRel; infer_instance

lemma follows_mask (P : V → V → Prop) (s : Finset V) {n : ℕ} (f : Fin (n + 2) → V) :
    follows (maskRel P s) f ↔ visits f ⊆ s ∧ follows P f := by
  rw [visits_subset]
  constructor
  · intro h
    refine ⟨?_, fun i => (h i).2.2⟩
    intro i
    refine Fin.cases (motive := fun i => f i ∈ s) ?_ (fun j => (h j).2.1) i
    simpa using (h 0).1
  · rintro ⟨h, hp⟩ i
    exact ⟨h _, h _, hp i⟩

lemma masked_count (P : V → V → Prop) [DecidableRel P] (s : Finset V) (n : ℕ) :
    (∑ u ∈ s, ∑ v ∈ s,
      ((Matrix.of fun a b => if maskRel P s a b then (1 : ℤ) else 0) ^ (n + 1)) u v) =
    ∑ f : Fin (n + 2) → V, if visits f ⊆ s ∧ follows P f then 1 else 0 := by
  let g (u v : V) (f : Fin (n + 2) → V) : ℤ :=
    if f 0 = u ∧ f (Fin.last (n + 1)) = v ∧ follows (maskRel P s) f then 1 else 0
  simp_rw [power_count]
  change (∑ u ∈ s, ∑ v ∈ s, ∑ f, g u v f) = _
  calc
    _ = ∑ u ∈ s, ∑ f, ∑ v ∈ s, g u v f := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = ∑ f, ∑ u ∈ s, ∑ v ∈ s, g u v f := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_eq_single (f 0)]
      · rw [Finset.sum_eq_single (f (Fin.last (n + 1)))]
        · simp [g, follows_mask]
        · intro b _ hb
          simp [g, Ne.symm hb]
        · intro hb
          have h : ¬ visits f ⊆ s := fun hs => hb ((visits_subset f s).mp hs _)
          simp [g, follows_mask, h]
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        simp [g, Ne.symm ha]
      · intro ha
        have h : ¬ visits f ⊆ s := fun hs => ha ((visits_subset f s).mp hs _)
        simp [g, follows_mask, h]

lemma walk_ie (P : V → V → Prop) [DecidableRel P] (n : ℕ) :
    (∑ s ∈ (Finset.univ : Finset V).powerset, (-1 : ℤ) ^ (Fintype.card V - s.card) *
      (∑ u ∈ s, ∑ v ∈ s,
        ((Matrix.of fun a b => if maskRel P s a b then (1 : ℤ) else 0) ^ (n + 1)) u v)) =
    ∑ f : Fin (n + 2) → V, if visits f = Finset.univ ∧ follows P f then 1 else 0 := by
  simp_rw [masked_count, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : follows P f
  · simp only [h, and_true, mul_ite, mul_one, mul_zero]
    exact subset_sign _
  · simp [h]

lemma card_ind {W : Type} [Fintype W] (p : W → Prop) [DecidablePred p] :
    (Nat.card {x // p x} : ℤ) = ∑ x : W, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, ← Finset.sum_filter,
    Fintype.card_of_subtype (Finset.univ.filter p) (by simp)]
  simp
end

instance : DecidableRel hoffmanSingleton.Adj := decidableAdj

lemma vertex_card : Fintype.card Vertex = 50 := by
  simp [Vertex, Fintype.card_prod, ZMod.card]

lemma visits_full (f : Fin 50 → Vertex) : visits f = Finset.univ ↔ Function.Surjective f := by
  simp [visits, Finset.eq_univ_iff_forall, Function.Surjective]

lemma oriented_card : Nat.card OrientedHamiltonianPath =
    Nat.card {f : Fin 50 → Vertex // visits f = Finset.univ ∧ follows hoffmanSingleton.Adj f} := by
  apply Nat.card_congr
  refine {
    toFun := fun p => ⟨p.1, (visits_full _).mpr p.1.surjective, p.2⟩
    invFun := fun f => ⟨Equiv.ofBijective f.1 ((Fintype.bijective_iff_surjective_and_card f.1).mpr
      ⟨(visits_full _).mp f.2.1, by rw [vertex_card, Fintype.card_fin]⟩), f.2.2⟩
    left_inv := fun p => Subtype.ext (Equiv.ext fun _ => rfl)
    right_inv := fun f => Subtype.ext rfl }

lemma masked_eq (s : Finset Vertex) : maskedAdjMatrix s =
    Matrix.of (fun a b => if maskRel hoffmanSingleton.Adj s a b then (1 : ℤ) else 0) := by
  ext a b
  simp only [maskedAdjMatrix, Matrix.of_apply, SimpleGraph.adjMatrix_apply, maskRel]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp [ha, hb]
end OMA

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_232945.main := by
  rw [Int.natCast_ediv, oriented_card, card_ind]
  have h := walk_ie hoffmanSingleton.Adj 48
  rw [vertex_card] at h
  simp_rw [← masked_eq] at h
  rw [h] <;> rfl