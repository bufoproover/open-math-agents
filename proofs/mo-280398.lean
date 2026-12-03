import OMAStatements.S_mo_280398

namespace OMA.S_mo_280398
open FirstOrder ZFSet Language.BoundedFormula
universe u

instance pureStruct : membershipLang.Structure ZFSet.{u} where
  funMap f := Empty.elim f
  RelMap {n} _ xs := if h : n = 2 then xs ⟨0, by omega⟩ ∈ xs ⟨1, by omega⟩ else False

def valuation {n : ℕ} (xs : Fin n → ZFSet.{u}) (y : ZFSet.{u}) : Option (Fin n) → ZFSet.{u}
  | none => y
  | some i => xs i

def cutProp {n : ℕ} (φ : membershipLang.Formula (Option (Fin n))) (xs : Fin n → ZFSet.{u}) (x : ZFSet.{u}) :=
  ∀ y, y ∈ x ↔ φ.Realize (valuation xs y)

noncomputable def chosen {n : ℕ} (φ : membershipLang.Formula (Option (Fin n))) (xs : Fin n → ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ x, cutProp φ xs x then h.choose else ∅

lemma chosen_spec {n : ℕ} (φ : membershipLang.Formula (Option (Fin n))) (xs : Fin n → ZFSet.{u})
    (h : ∃ x, cutProp φ xs x) : cutProp φ xs (chosen φ xs) := by
  classical
  simpa only [chosen, dif_pos h] using h.choose_spec

abbrev Idx (a : ZFSet.{u}) := Σ n : ℕ, membershipLang.Formula (Option (Fin n)) × (Fin n → a)

noncomputable def special : ZFSet.{u} := {{∅}}

noncomputable def stepCut (o : Ordinal.{u}) : Ordinal.{u} :=
  Order.succ (max o (rank (ZFSet.range (fun i : Idx (vonNeumann o) => chosen i.2.1 (fun j => (i.2.2 j).val)))))

noncomputable def stage : ℕ → Ordinal.{u}
  | 0 => Order.succ (rank special)
  | n+1 => stepCut (stage n)

lemma stage_mono : Monotone (stage : ℕ → Ordinal.{u}) := by
  apply monotone_nat_of_le_succ
  intro n
  apply le_trans (le_max_left _ _)
  exact Order.le_succ _

noncomputable def cut : Ordinal.{u} := ⨆ n, stage n

lemma mem_cut {x : ZFSet.{u}} : x ∈ vonNeumann cut ↔ ∃ n, x ∈ vonNeumann (stage n) := by
  simp only [cut, mem_vonNeumann]
  exact Ordinal.lt_iSup_iff

lemma tuple_stage {n : ℕ} (xs : Fin n → ZFSet.{u}) (h : ∀ i, xs i ∈ vonNeumann cut) :
    ∃ k, ∀ i, xs i ∈ vonNeumann (stage k) := by
  classical
  choose f hf using fun i => mem_cut.mp (h i)
  refine ⟨Finset.univ.sup f, fun i => ?_⟩
  exact vonNeumann_subset_of_le (stage_mono (Finset.le_sup (f := f) (Finset.mem_univ i))) (hf i)

lemma chosen_in {n : ℕ} (φ : membershipLang.Formula (Option (Fin n))) (xs : Fin n → ZFSet.{u})
    (h : ∀ i, xs i ∈ vonNeumann cut) : chosen φ xs ∈ vonNeumann cut := by
  obtain ⟨k, hk⟩ := tuple_stage xs h
  apply mem_cut.mpr
  refine ⟨k+1, mem_vonNeumann.mpr ?_⟩
  have hm := rank_lt_of_mem (ZFSet.mem_range_self (f := fun i : Idx (vonNeumann (stage k)) =>
    chosen i.2.1 (fun j => (i.2.2 j).val)) ⟨n, φ, fun i => ⟨xs i, hk i⟩⟩)
  exact hm.trans_le (le_trans (le_max_right _ _) (Order.le_succ _))

noncomputable instance classStruct : classLang.Structure ZFSet.{u} where
  funMap _ _ := vonNeumann cut
  RelMap r xs := pureStruct.RelMap r xs

instance expStruct : includeMembership.IsExpansionOn ZFSet.{u} where
  map_onFunction f := Empty.elim f
  map_onRelation _ _ := rfl

abbrev Eval {n : ℕ} (φ : BFormula n) (xs : Fin n → ZFSet.{u}) := φ.Realize (default : Empty → ZFSet.{u}) xs

lemma eval_sentence (φ : classLang.Sentence) : ZFSet.{u} ⊨ φ ↔ Eval.{u} φ default := by
  unfold Language.Sentence.Realize Language.Formula.Realize Eval
  apply Iff.of_eq
  congr 1 <;> exact Subsingleton.elim _ _

@[local simp] lemma eval_alls {n : ℕ} (φ : BFormula n) (xs : Fin 0 → ZFSet.{u}) : Eval φ.alls xs ↔ ∀ ys : Fin n → ZFSet.{u}, Eval φ ys := by
  have h := realize_alls (φ := φ) (v := (default : Empty → ZFSet.{u}))
  unfold Language.Formula.Realize at h
  have he : (@default (Fin 0 → ZFSet.{u}) Unique.instInhabited) = xs := Subsingleton.elim _ _
  exact he ▸ h

@[local simp] lemma eval_bvar {n : ℕ} (i : Fin n) (xs : Fin n → ZFSet.{u}) (v : Empty → ZFSet.{u}) :
    (bvar i).realize (Sum.elim v xs) = xs i := rfl

@[local simp] lemma eval_weak {n : ℕ} (t : BTerm n) (xs : Fin n → ZFSet.{u}) (v : Empty → ZFSet.{u}) (a : ZFSet.{u}) :
    (weaken t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [weaken, Language.Term.realize_relabel]
  congr 1
  funext i
  cases i <;> simp

@[local simp] lemma eval_mem {n : ℕ} (t s : BTerm n) (xs : Fin n → ZFSet.{u}) (v : Empty → ZFSet.{u}) :
    (memF t s).Realize v xs ↔ t.realize (Sum.elim v xs) ∈ s.realize (Sum.elim v xs) := Iff.rfl

@[local simp] lemma eval_inV {n : ℕ} (t : BTerm n) (xs : Fin n → ZFSet.{u}) (v : Empty → ZFSet.{u}) :
    (inV t).Realize v xs ↔ t.realize (Sum.elim v xs) ∈ vonNeumann cut := Iff.rfl

@[local simp] lemma eval_sub {n : ℕ} (t s : BTerm n) (xs : Fin n → ZFSet.{u}) (v : Empty → ZFSet.{u}) :
    (subF t s).Realize v xs ↔ t.realize (Sum.elim v xs) ⊆ s.realize (Sum.elim v xs) := by
  simp [subF, subset_def]

@[local simp] lemma eval_trans {n : ℕ} (t : BTerm n) (xs : Fin n → ZFSet.{u}) (v : Empty → ZFSet.{u}) :
    (transitiveF t).Realize v xs ↔ (t.realize (Sum.elim v xs)).IsTransitive := by
  simp [transitiveF, ZFSet.IsTransitive]

@[local simp] lemma eval_tc {n : ℕ} (t s : BTerm n) (xs : Fin n → ZFSet.{u}) (v : Empty → ZFSet.{u}) :
    (inTC t s).Realize v xs ↔ ∀ c : ZFSet.{u}, s.realize (Sum.elim v xs) ⊆ c → c.IsTransitive → t.realize (Sum.elim v xs) ∈ c := by
  simp [inTC, and_imp]

@[local simp] lemma eval_at {n k : ℕ} (φ : classLang.Formula (Option (Fin n))) (p : Fin n → Fin k) (y : Fin k)
    (xs : Fin k → ZFSet.{u}) (v : Empty → ZFSet.{u}) :
    (atVars φ p y).Realize v xs ↔ φ.Realize (valuation (xs ∘ p) (xs y)) := by
  unfold atVars
  rw [realize_relabel, Language.Formula.Realize]
  apply Iff.of_eq
  congr 1
  · funext i
    cases i <;> rfl
  · exact Subsingleton.elim _ _

@[local simp] lemma eval_collect {n k : ℕ} (φ : classLang.Formula (Option (Fin n))) (p : Fin n → Fin k) (x : BTerm k)
    (xs : Fin k → ZFSet.{u}) (v : Empty → ZFSet.{u}) (b : Bool) :
    (collects φ b p x).Realize v xs ↔ ∀ y, y ∈ x.realize (Sum.elim v xs) ↔
      (if b then y ∈ vonNeumann cut ∧ φ.Realize (valuation (xs ∘ p) y) else φ.Realize (valuation (xs ∘ p) y)) := by
  cases b <;> simp [collects, Function.comp_def]

lemma eval_allInV {n : ℕ} (φ : BFormula n) : ZFSet.{u} ⊨ allInV φ ↔
    ∀ xs : Fin n → ZFSet.{u}, (∀ i, xs i ∈ vonNeumann cut) → Eval φ xs := by
  induction n with
  | zero =>
    rw [allInV, eval_sentence]
    exact ⟨fun h xs _ => Subsingleton.elim default xs ▸ h, fun h => h _ Fin.elim0⟩
  | succ n ih =>
    rw [allInV, ih]
    simp only [realize_all, realize_imp, eval_inV, eval_bvar, Fin.snoc_last]
    constructor
    · intro h xs hs
      rw [← Fin.snoc_init_self xs]
      exact h (Fin.init xs) (fun i => hs i.castSucc) (xs (Fin.last n)) (hs _)
    · intro h xs hs a ha
      apply h
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hs, ha]

lemma eval_ext : ZFSet.{u} ⊨ extensionality := by
  rw [eval_sentence]
  simp only [extensionality, eval_alls, realize_imp, realize_all, realize_iff, eval_mem, eval_bvar]
  intro xs
  change (∀ a, a ∈ xs 0 ↔ a ∈ xs 1) → xs 0 = xs 1
  exact ZFSet.ext

lemma eval_her : ZFSet.{u} ⊨ heredity := by
  rw [eval_sentence]
  simp only [heredity, eval_alls, realize_imp, realize_inf, realize_sup, eval_inV, eval_mem, eval_sub, eval_bvar]
  intro xs h
  exact h.2.elim ((isTransitive_vonNeumann _).mem_trans · h.1) (mem_vonNeumann_of_subset · h.1)

lemma eval_reg : ZFSet.{u} ⊨ regularity := by
  rw [eval_sentence]
  simp only [regularity, realize_all, realize_imp, eval_inV, eval_bvar, realize_ex, eval_mem, realize_inf, realize_not]
  change ∀ x : ZFSet.{u}, x ∈ vonNeumann cut → (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ w, w ∈ y → w ∉ x
  intro x _ ⟨y, hy⟩
  obtain ⟨z, hz, he⟩ := ZFSet.regularity x (by intro e; rw [e] at hy; exact ZFSet.notMem_empty y hy)
  exact ⟨z, hz, fun w hw hx => ZFSet.notMem_empty w (he ▸ ZFSet.mem_inter.mpr ⟨hx, hw⟩)⟩

lemma eval_comp {n : ℕ} (φ : classLang.Formula (Option (Fin n))) : ZFSet.{u} ⊨ ackermannClassComprehension φ := by
  rw [eval_sentence]
  simp [ackermannClassComprehension, Function.comp_def]
  intro xs
  exact ⟨ZFSet.sep (fun y => φ.Realize (valuation xs y)) (vonNeumann cut), fun y => ZFSet.mem_sep⟩

lemma eval_refl {n : ℕ} (φ : membershipLang.Formula (Option (Fin n))) : ZFSet.{u} ⊨ reflectionInstance φ := by
  rw [reflectionInstance, eval_allInV]
  intro xs hs
  simp [reflective, existsSetCollecting, Function.comp_def]
  intro hr
  refine ⟨chosen φ xs, chosen_in φ xs hs, chosen_spec φ xs ?_⟩
  exact ⟨ZFSet.sep (fun y => φ.Realize (valuation xs y)) (vonNeumann cut), fun y =>
    ZFSet.mem_sep.trans ⟨And.right, fun hy => ⟨hr y hy, hy⟩⟩⟩

lemma modelAck : ZFSet.{u} ⊨ ackermann := by
  constructor
  intro σ h
  rcases h with rfl | rfl | rfl | ⟨n, φ, rfl⟩ | ⟨n, φ, _, rfl⟩
  · exact eval_ext
  · exact eval_her
  · exact eval_reg
  · exact eval_comp φ
  · exact eval_refl φ

abbrev PureTerm (n : ℕ) := membershipLang.Term (Option (Fin 1) ⊕ Fin n)

def py {n : ℕ} : PureTerm n := .var (.inl none)
def pp {n : ℕ} : PureTerm n := .var (.inl (some 0))
def pb {n : ℕ} (i : Fin n) : PureTerm n := .var (.inr i)
def pm {n : ℕ} (x y : PureTerm n) : membershipLang.BoundedFormula (Option (Fin 1)) n := .rel memSymbol ![x,y]

def badFormula : membershipLang.Formula (Option (Fin 1)) :=
  (Language.BoundedFormula.equal py pp).not.imp
    (((pm (pb 0) (pb 1)).imp ((pm (pb 1) py).imp (pm (pb 0) py))).all.all ⊓ (pm pp py).not)

lemma badUses : usesAllVariables badFormula := by
  intro i h
  have h₁ := (Language.BoundedFormula.imp.inj h).1
  have h₂ := (Language.BoundedFormula.imp.inj h₁).1
  cases i with
  | none =>
    have hh := Language.Term.var.inj (Language.BoundedFormula.equal.inj h₂).1
    simp [relabelAux] at hh
  | some i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hh := Language.Term.var.inj (Language.BoundedFormula.equal.inj h₂).2
    simp [relabelAux] at hh

lemma badEval (xs : Fin 1 → ZFSet.{u}) (z : ZFSet.{u}) : badFormula.Realize (valuation xs z) ↔
    z = xs 0 ∨ (z.IsTransitive ∧ xs 0 ∉ z) := by
  classical
  have hp {n : ℕ} (x y : PureTerm n) (ys : Fin n → ZFSet.{u}) :
      (pm x y).Realize (valuation xs z) ys ↔ x.realize (Sum.elim (valuation xs z) ys) ∈
      y.realize (Sum.elim (valuation xs z) ys) := Iff.rfl
  simp only [badFormula, Language.Formula.Realize, realize_imp, realize_not, realize_inf, realize_all, hp]
  change ((z ≠ xs 0) → (∀ a b : ZFSet.{u}, a ∈ b → b ∈ z → a ∈ z) ∧ xs 0 ∉ z) ↔ _
  rw [isTransitive_iff_mem_trans]
  constructor
  · intro h
    by_cases hz : z = xs 0
    · exact Or.inl hz
    · exact Or.inr ⟨fun {_ _} ha hb => (h hz).1 _ _ ha hb, (h hz).2⟩
  · rintro (h | ⟨hz, hp⟩) hne
    · exact False.elim (hne h)
    · exact ⟨fun _ _ => hz, hp⟩

lemma special_not_trans : ¬ (special : ZFSet.{u}).IsTransitive := by
  intro h
  have hb : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := by simp
  have ha : (∅ : ZFSet.{u}) ∈ special := h.mem_trans hb (by simp [special])
  have he := ZFSet.mem_singleton.mp ha
  rw [← he] at hb
  exact ZFSet.notMem_empty _ hb

lemma badInstanceSem (h : ZFSet.{u} ⊨ acyclicInstance badFormula) : False := by
  let p : ZFSet.{u} := special
  let V : ZFSet.{u} := vonNeumann cut
  have hs : p ∈ V := mem_cut.mpr ⟨0, mem_vonNeumann.mpr (Order.lt_succ _)⟩
  rw [acyclicInstance, eval_allInV] at h
  have hh := h (fun _ => p) (fun _ => hs)
  simp [transpassing, existsSetCollecting, Function.comp_def, badEval] at hh
  change (∀ (x z : ZFSet.{u}), (∀ y, y ∈ x ↔ y ∈ V ∧ (y = p ∨ y.IsTransitive ∧ p ∉ y)) →
    (z = p ∨ z.IsTransitive ∧ p ∉ z) → ∃ a, a ∈ x ∧ ∃ c, z ⊆ c ∧ c.IsTransitive ∧ a ∉ c) →
    ∃ a ∈ V, ∀ y, y ∈ a ↔ y = p ∨ y.IsTransitive ∧ p ∉ y at hh
  obtain ⟨a, haV, ha⟩ := hh (by
    intro x z hx hz
    have hpx := (hx p).mpr ⟨hs, Or.inl rfl⟩
    rcases hz with rfl | ⟨ht, hp⟩
    · exact ⟨p, hpx, vonNeumann p.rank, subset_vonNeumann_self _, isTransitive_vonNeumann _,
        fun hm => (lt_irrefl _) (mem_vonNeumann.mp hm)⟩
    · exact ⟨p, hpx, z, fun _ hmem => hmem, ht, hp⟩)
  let w := (cut : Ordinal.{u}).toZFSet
  have ho : w.IsOrdinal := isOrdinal_toZFSet _
  have hpn : p ∉ w := fun hp => special_not_trans (ho.mem hp).isTransitive
  have hw := (ha w).mpr (Or.inr ⟨ho.isTransitive, hpn⟩)
  have hwV : w ∈ V := (isTransitive_vonNeumann _).mem_trans hw haV
  have hlt := mem_vonNeumann.mp hwV
  exact (lt_irrefl (cut : Ordinal.{u})) (by simpa [w] using hlt)

lemma smallTest (h : (∀ (M : Type u) [classLang.Structure M] [Nonempty M], M ⊨ ackermann → M ⊨ acyclicTheory))
    {M : Type*} [classLang.Structure M] [Nonempty M] (hm : M ⊨ ackermann) (hn : ¬ M ⊨ acyclicTheory) : False := by
  obtain ⟨S, hS⟩ := classLang.exists_small_elementarySubstructure (M := M)
  haveI : Small.{0} S := hS
  let e : S ≃ ULift.{u} (Shrink.{0} S) := (equivShrink S).trans Equiv.ulift.symm
  letI : classLang.Structure (ULift.{u} (Shrink.{0} S)) := e.inducedStructure
  haveI : Nonempty (ULift.{u} (Shrink.{0} S)) := ⟨e (Classical.choice inferInstance)⟩
  have he := Language.StrongHomClass.elementarilyEquivalent (e.inducedStructureEquiv (L := classLang))
  exact hn ((S.theory_model_iff _).mp (he.theory_model_iff.mpr (h _ (he.theory_model_iff.mp ((S.theory_model_iff _).mpr hm)))))

end OMA.S_mo_280398

open FirstOrder OMA.S_mo_280398

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280398.main) := by
  intro h
  exact smallTest h modelAck.{0} (fun hm => badInstanceSem (hm.realize_of_mem _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, badFormula, badUses, rfl⟩))))))
