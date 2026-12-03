import OMAStatements.S_mo_259513

namespace OMA.S_mo_259513

abbrev Row := List ℤ

def ed (x y : Row) : Bool :=
  (List.range x.length).any fun i =>
    !(decide (x[i]? = y[i]?)) &&
      (List.range x.length).all fun j => (decide (j = i)) || (decide (x[j]? = y[j]?))

def cuts (L : List Row) : List (List Row) :=
  L.foldr (fun x S => S ++ S.map (List.cons x)) [[]]

def inRows (s : List Row) (x : Row) : Bool :=
  s.any fun y => decide (x = y)

@[simp] theorem inRows_eq (s : List Row) (x : Row) : inRows s x = true ↔ x ∈ s := by
  simp [inRows]

def cutTest (L s : List Row) : Bool :=
  (L.all fun x => inRows s x) || (L.all fun x => !(inRows s x)) ||
    (s.any fun x => L.any fun y => !(inRows s y) && ed x y)

def latticeTest (L : List Row) : Bool := (cuts L).all (cutTest L)

theorem prim_all {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  refine (Primrec.list_foldr (σ := Bool) hf (Primrec.const true)
    (Primrec.and.comp₂ (hp.comp₂ Primrec₂.left (Primrec.fst.comp₂ Primrec₂.right))
      (Primrec.snd.comp₂ Primrec₂.right))).of_eq ?_
  intro a
  induction f a with
  | nil => rfl
  | cons b L ih => simp [ih]

theorem prim_any {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  refine (Primrec.list_foldr (σ := Bool) hf (Primrec.const false)
    (Primrec.or.comp₂ (hp.comp₂ Primrec₂.left (Primrec.fst.comp₂ Primrec₂.right))
      (Primrec.snd.comp₂ Primrec₂.right))).of_eq ?_
  intro a
  induction f a with
  | nil => rfl
  | cons b L ih => simp [ih]

theorem ed_prim : Primrec₂ ed := by
  have hr : Primrec (fun p : Row × Row => List.range p.1.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)
  have he : Primrec₂ (fun (p : Row × Row) (i : ℕ) => decide (p.1[i]? = p.2[i]?)) :=
    Primrec.beq.comp₂
      (Primrec.list_getElem?.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (Primrec.list_getElem?.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  unfold ed Primrec₂
  refine prim_any hr (Primrec.and.comp₂ (Primrec.not.comp₂ he) ?_)
  change Primrec (fun p : (Row × Row) × ℕ =>
    (List.range p.1.1.length).all fun j => decide (j = p.2) || decide (p.1.1[j]? = p.1.2[j]?))
  exact prim_all (hr.comp Primrec.fst) (Primrec.or.comp₂
    (Primrec.beq.comp₂ Primrec₂.right (Primrec.snd.comp₂ Primrec₂.left))
    (he.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right))

theorem cuts_prim : Primrec cuts := by
  unfold cuts
  refine Primrec.list_foldr (α := List Row)
    (h := fun _ (p : Row × List (List Row)) => p.2 ++ p.2.map (List.cons p.1))
    Primrec.id (Primrec.const [[]]) ?_
  change Primrec (fun p : List Row × (Row × List (List Row)) =>
    p.2.2 ++ p.2.2.map (List.cons p.2.1))
  have hs : Primrec (fun p : List Row × (Row × List (List Row)) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  exact Primrec.list_append.comp hs
    (Primrec.list_map hs
      (Primrec.list_cons.comp₂ (Primrec.fst.comp₂ (Primrec.snd.comp₂ Primrec₂.left)) Primrec₂.right))

theorem inRows_prim : Primrec₂ inRows := by
  unfold inRows Primrec₂
  exact prim_any Primrec.fst
    (Primrec.beq.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)

theorem cutTest_prim : Primrec₂ cutTest := by
  change Primrec (fun p : List Row × List Row =>
    (p.1.all fun x => inRows p.2 x) || (p.1.all fun x => !(inRows p.2 x)) ||
    (p.2.any fun x => p.1.any fun y => !(inRows p.2 y) && ed x y))
  have hm : Primrec₂ (fun (p : List Row × List Row) (x : Row) => inRows p.2 x) :=
    inRows_prim.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right
  refine Primrec.or.comp (Primrec.or.comp (prim_all Primrec.fst hm)
    (prim_all Primrec.fst (Primrec.not.comp₂ hm))) (prim_any Primrec.snd ?_)
  change Primrec (fun p : (List Row × List Row) × Row =>
    p.1.1.any fun y => !(inRows p.1.2 y) && ed p.2 y)
  exact prim_any (Primrec.fst.comp Primrec.fst) (Primrec.and.comp₂
    (Primrec.not.comp₂ (hm.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right))
    (ed_prim.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right))

theorem test_prim : Primrec latticeTest := prim_all cuts_prim cutTest_prim

theorem filter_in_cuts (p : Row → Bool) (L : List Row) : L.filter p ∈ cuts L := by
  induction L with
  | nil => simp [cuts]
  | cons x xs ih =>
    cases h : p x <;> simp [cuts, h] at ih ⊢
    · exact Or.inl ih
    · exact Or.inr ih

theorem cutTest_spec (L s : List Row) : cutTest L s = true ↔
    ((∀ x ∈ L, x ∈ s) ∨ (∀ x ∈ L, x ∉ s)) ∨
      ∃ x ∈ s, ∃ y ∈ L, y ∉ s ∧ ed x y = true := by
  simp [cutTest, List.all_eq_true, List.any_eq_true, ← Bool.not_eq_true]

theorem reach_preserve {V : Type} {G : SimpleGraph V} {P : V → Prop}
    (hp : ∀ u v, G.Adj u v → P u → P v) {u v : V}
    (h : G.Reachable u v) (hu : P u) : P v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ h ih => exact hp _ _ h ih

theorem test_correct {V : Type} (G : SimpleGraph V) (e : V → Row)
    (he : Function.Injective e) (L : List Row)
    (hL : ∀ x, x ∈ L ↔ ∃ v, e v = x)
    (hE : ∀ u v, ed (e u) (e v) = true ↔ G.Adj u v) :
    latticeTest L = true ↔ G.Preconnected := by
  classical
  simp only [latticeTest, List.all_eq_true, cutTest_spec]
  have hm (u : V) : e u ∈ L := (hL _).2 ⟨u, rfl⟩
  constructor
  · intro h u v
    let p (x : Row) : Bool := decide (∃ w, e w = x ∧ G.Reachable u w)
    let s := L.filter p
    have hs (w : V) : e w ∈ s ↔ G.Reachable u w := by
      simp only [s, List.mem_filter, hm, true_and, p, decide_eq_true_eq, he.eq_iff, exists_eq_left]
    by_contra huv
    have hu := (hs u).2 (SimpleGraph.Reachable.refl _)
    have hv : e v ∉ s := fun hh => huv ((hs v).1 hh)
    rcases h s (filter_in_cuts p L) with (hall | hnone) | ⟨x, hx, y, hy, hys, hxy⟩
    · exact hv (hall _ (hm v))
    · exact hnone _ (hm u) hu
    · obtain ⟨a, rfl⟩ := (hL x).1 (List.mem_filter.mp hx).1
      obtain ⟨b, rfl⟩ := (hL y).1 hy
      exact hys ((hs b).2 (((hs a).1 hx).trans ((hE a b).1 hxy).reachable))
  · intro h s _
    by_cases ha : ∀ x ∈ L, x ∈ s
    · exact Or.inl (Or.inl ha)
    by_cases hb : ∀ x ∈ L, x ∉ s
    · exact Or.inl (Or.inr hb)
    push Not at ha hb
    obtain ⟨x, hx, hxs⟩ := hb
    obtain ⟨y, hy, hys⟩ := ha
    obtain ⟨u, rfl⟩ := (hL x).1 hx
    obtain ⟨v, rfl⟩ := (hL y).1 hy
    refine Or.inr ?_
    by_contra hh
    apply hys
    refine reach_preserve (P := fun w => e w ∈ s) ?_ (h u v) hxs
    intro a b hab has
    by_contra hbs
    exact hh ⟨e a, has, e b, hm b, hbs, (hE a b).2 hab⟩

theorem box_exists {n : ℕ} {P : Set (Fin n → ℝ)} (h : Bornology.IsBounded P) :
    ∃ B : ℕ, fitsInBox P B := by
  obtain ⟨r, hr⟩ := h.subset_closedBall 0
  obtain ⟨B, hB⟩ := exists_nat_gt r
  refine ⟨B, fun x hx j => ?_⟩
  have hn : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hr hx
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x j).trans (hn.trans hB.le)

theorem feasible_mem {n m B : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hB : fitsInBox (polytope A b) B) (x : Row) :
    x ∈ feasibleBoxList A b B ↔ ∃ v : latticePoints A b, List.ofFn v.val = x := by
  classical
  unfold feasibleBoxList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨z, _, hz⟩
    split at hz
    · exact ⟨⟨z, by assumption⟩, Option.some.inj hz⟩
    · simp at hz
  · rintro ⟨⟨z, hz⟩, rfl⟩
    refine ⟨z, ?_, by simp [hz]⟩
    let w : Fin n → Fin (2 * B + 1) := fun j =>
      ⟨(z j + (B : ℤ)).toNat, by
        have h := abs_le.mp (hB _ hz j)
        have h₀ : -(B : ℤ) ≤ z j := by exact_mod_cast h.1
        have h₁ : z j ≤ (B : ℤ) := by exact_mod_cast h.2
        omega⟩
    rw [List.mem_ofFn]
    refine ⟨Fintype.equivFin _ w, ?_⟩
    simp only [Equiv.symm_apply_apply]
    funext j
    change ((z j + (B : ℤ)).toNat : ℤ) - (B : ℤ) = z j
    have h := (abs_le.mp (hB _ hz j)).1
    have h₀ : -(B : ℤ) ≤ z j := by exact_mod_cast h
    omega

theorem ed_ofFn {n : ℕ} (u v : Fin n → ℤ) :
    ed (List.ofFn u) (List.ofFn v) = true ↔ (latticeGraph n).Adj u v := by
  change _ ↔ ∃ i : Fin n, u i ≠ v i ∧ ∀ j : Fin n, j ≠ i → u j = v j
  simp [ed]
  constructor
  · rintro ⟨i, hi, huv, hrest⟩
    refine ⟨⟨i, hi⟩, by simpa [hi] using huv, ?_⟩
    intro j hj
    rcases hrest j.val j.isLt with h | h
    · exact False.elim (hj (Fin.ext h))
    · simpa [j.isLt] using h
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i.val, i.isLt, by simpa [i.isLt] using hi, ?_⟩
    intro j hj
    by_cases h : j = i.val
    · exact Or.inl h
    · exact Or.inr (by simpa [hj] using hrest ⟨j, hj⟩ (fun he => h (congrArg Fin.val he)))

end OMA.S_mo_259513

open OMA.S_mo_259513

theorem OMA.solution : type_of% @OMA.S_mo_259513.main := by
  refine ⟨latticeTest, test_prim.to_comp, ?_⟩
  intro n m A b _ hb
  refine ⟨box_exists hb, ?_⟩
  intro B hB
  apply test_correct _ (fun v : latticePoints A b => List.ofFn v.val)
  · intro u v huv
    exact Subtype.ext (List.ofFn_injective huv)
  · exact feasible_mem A b hB
  · intro u v
    exact ed_ofFn u.val v.val