import OMAStatements.S_mo_458084

namespace Mo458084Aux

open OMA.S_mo_458084 FirstOrder

inductive Obj : Type 1 where
  | node (t : Ordinal.{0}) (b : Bool) (I : Type) (f : I → Obj) : Obj

def Obj.idx : Obj → Type
  | .node _ _ I _ => I

def Obj.child : (a : Obj) → a.idx → Obj
  | .node _ _ _ f => f

def member (x a : Obj) : Prop := ∃ i : a.idx, a.child i = x

def pack {I : Type} (f : I → Obj) : Obj := .node 0 false I f

@[simp] lemma member_pack {I : Type} {f : I → Obj} {x : Obj} :
    member x (pack f) ↔ ∃ i, f i = x := Iff.rfl

noncomputable def pick (a : Obj) : Obj := by
  classical
  exact if h : Nonempty a.idx then a.child (Classical.choice h) else a

noncomputable instance : L.Structure Obj where
  funMap f x := pick (x ⟨0, Nat.zero_lt_of_lt (f.down ▸ Nat.zero_lt_one)⟩)
  RelMap r x := by
    cases r with
    | up h =>
      subst_vars
      exact member (x 0) (x 1)

@[simp] lemma mem_iff (x a : Obj) : mem x a ↔ member x a := Iff.rfl

lemma choose_eq (a : Obj) : choose a = pick a := rfl

lemma acc_member (a : Obj) : Acc member a := by
  induction a with
  | node t b I f ih =>
    refine ⟨_, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ih i

def nextObj (a : Obj) : Obj := pack (Option.elim · a a.child)

lemma member_next (x a : Obj) : member x (nextObj a) ↔ member x a ∨ x = a := by
  simp only [nextObj, member]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | none => exact Or.inr hi.symm
    | some j => exact Or.inl ⟨j, hi⟩
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨some i, rfl⟩
    · exact ⟨none, rfl⟩

def emptyObj : Obj := pack Empty.elim

def natObj : ℕ → Obj
  | 0 => emptyObj
  | n + 1 => nextObj (natObj n)

lemma obj_axioms : ModelsAxioms Obj := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨emptyObj, by simp [emptyObj]⟩
  · intro x y
    refine ⟨pack (fun b : Bool => if b then x else y), ?_⟩
    intro z
    simp [Bool.exists_bool, eq_comm, or_comm]
  · intro a
    refine ⟨pack (fun i : Σ i : a.idx, (a.child i).idx => (a.child i.1).child i.2), ?_⟩
    intro z
    simp only [mem_iff, member]
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨a.child i, ⟨i, rfl⟩, j, rfl⟩
    · rintro ⟨y, ⟨i, rfl⟩, j, rfl⟩
      exact ⟨⟨i, j⟩, rfl⟩
  · refine ⟨pack natObj, natObj 0, ?_, ?_, ?_⟩
    · exact ⟨(0 : ℕ), rfl⟩
    · simp [natObj, emptyObj]
    · simp only [mem_iff, member_pack]
      rintro x ⟨n, rfl⟩
      exact ⟨natObj (n + 1), ⟨n + 1, rfl⟩, fun _ => member_next _ _⟩
  · intro a h
    obtain ⟨y, hy, hmin⟩ := (show WellFounded member from ⟨acc_member⟩).has_min {x | mem x a} h
    exact ⟨y, hy, fun z hz => hmin z hz⟩
  · intro a
    let sub (S : Set a.idx) := pack (fun i : S => a.child i)
    refine ⟨pack sub, ?_⟩
    intro s hs
    let S : Set a.idx := {i | mem (a.child i) s}
    refine ⟨sub S, ⟨S, rfl⟩, ?_⟩
    intro z
    change (∃ i : S, a.child i = z) ↔ mem z s
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact hi
    · intro hz
      have h : member z a := hs z hz
      obtain ⟨i, rfl⟩ := h
      exact ⟨⟨i, hz⟩, rfl⟩
  · intro a
    simp only [mem_iff]
    constructor
    · rintro ⟨y, i, rfl⟩
      have h : Nonempty a.idx := ⟨i⟩
      rw [choose_eq, pick, dif_pos h]
      exact ⟨Classical.choice h, rfl⟩
    · intro he
      have h : ¬Nonempty a.idx := fun ⟨i⟩ => he (a.child i) ⟨i, rfl⟩
      rw [choose_eq, pick, dif_neg h]
  · intro n φ p a
    refine ⟨pack (fun i : {i : a.idx // φ.Realize (Sum.elim ![a.child i] p)} => a.child i), ?_⟩
    intro x
    simp only [mem_iff, member]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  · intro n φ p a h
    have hh (i : a.idx) := h (a.child i) ⟨i, rfl⟩
    choose f hf using hh
    refine ⟨pack f, ?_⟩
    simp only [mem_iff, member_pack]
    rintro x ⟨i, rfl⟩
    exact ⟨f i, ⟨i, rfl⟩, hf i⟩

noncomputable def bound : Obj → Ordinal.{0}
  | .node t _ _ f => max (Order.succ t) (⨆ i, bound (f i))

noncomputable def toggle (k t : Ordinal.{0}) (b : Bool) : Bool := by
  classical
  exact if t = k then !b else b

noncomputable def flip (k : Ordinal.{0}) : Obj → Obj :=
  fun a => a.rec (fun t b I _ g => .node t (toggle k t b) I g)

lemma flip_twice (k : Ordinal.{0}) : Function.Involutive (flip k) := by
  classical
  intro a
  induction a with
  | node t b I f ih =>
    change Obj.node t (toggle k t (toggle k t b)) I (fun i => flip k (flip k (f i))) = _
    rw [show (fun i => flip k (flip k (f i))) = f from funext ih]
    by_cases htk : t = k <;> simp [toggle, htk]

lemma flip_fixed (k : Ordinal.{0}) (a : Obj) (h : bound a ≤ k) : flip k a = a := by
  classical
  induction a with
  | node t b I f ih =>
    have hb : max (Order.succ t) (⨆ i, bound (f i)) ≤ k := by simpa only [bound] using h
    have htk : t ≠ k := ne_of_lt (lt_of_lt_of_le (Order.lt_succ t) ((le_max_left _ _).trans hb))
    have hf : (fun i => flip k (f i)) = f := funext (fun i => ih i ((Ordinal.le_iSup _ i).trans ((le_max_right _ _).trans hb)))
    change Obj.node t (toggle k t b) I (fun i => flip k (f i)) = _
    simp [toggle, htk, hf]

lemma flip_member (k : Ordinal.{0}) (x a : Obj) : member (flip k x) (flip k a) ↔ member x a := by
  have hinj : Function.Injective (flip k) := (flip_twice k).injective
  cases a with
  | node t b I f =>
    change (∃ i, flip k (f i) = flip k x) ↔ ∃ i, f i = x
    simp only [hinj.eq_iff]

lemma flip_pick (k : Ordinal.{0}) (a : Obj) : flip k (pick a) = pick (flip k a) := by
  cases a with
  | node t b I f =>
    classical
    change flip k (if h : Nonempty I then f (Classical.choice h) else Obj.node t b I f) =
      (if h : Nonempty I then flip k (f (Classical.choice h)) else flip k (Obj.node t b I f))
    by_cases h : Nonempty I <;> simp [h]

noncomputable def autom (k : Ordinal.{0}) : L.Equiv Obj Obj where
  toEquiv := ⟨flip k, flip k, flip_twice k, flip_twice k⟩
  map_fun' := by
    intro n f x
    exact flip_pick k _
  map_rel' := by
    intro n r x
    cases r with
    | up h =>
      subst_vars
      exact flip_member k _ _

lemma obj_bad_pair {n : ℕ} (φ : L.Formula (Fin 2 ⊕ Fin n)) (p : Fin n → Obj) :
    ∃ x y : Obj, x ≠ y ∧ (φ.Realize (Sum.elim ![x,y] p) ↔ φ.Realize (Sum.elim ![y,x] p)) := by
  classical
  let k : Ordinal.{0} := ⨆ i, bound (p i)
  let x := Obj.node k false Empty Empty.elim
  let y := Obj.node k true Empty Empty.elim
  refine ⟨x, y, by simp [x, y], ?_⟩
  have hx : flip k x = y := by
    simp [x, y, flip, toggle, funext_iff]
  have hy : flip k y = x := by
    simp [x, y, flip, toggle, funext_iff]
  have hp (i : Fin n) : flip k (p i) = p i := flip_fixed k _ (Ordinal.le_iSup _ i)
  have he : (autom k : Obj → Obj) ∘ Sum.elim ![x, y] p = Sum.elim ![y, x] p := by
    funext i
    rcases i with i | i
    · fin_cases i
      · exact hx
      · exact hy
    · exact hp i
  simpa only [he] using (Language.StrongHomClass.realize_formula (autom k) φ (v := Sum.elim ![x,y] p)).symm

noncomputable def qBind {α : Type} [DecidableEq α] (i : α) (φ : L.Formula α) : L.Formula (α ⊕ Unit) :=
  φ.relabel (fun j => if j = i then Sum.inr () else Sum.inl j)

noncomputable def qAll {α : Type} [DecidableEq α] (i : α) (φ : L.Formula α) : L.Formula α :=
  (qBind i φ).iAlls Unit

noncomputable def qEx {α : Type} [DecidableEq α] (i : α) (φ : L.Formula α) : L.Formula α :=
  (qBind i φ).iExs Unit

section
variable {α : Type} [DecidableEq α] {M : Type*}

lemma qBind_v (i : α) (v : α → M) (r : Unit → M) :
    Sum.elim v r ∘ (fun j => if j = i then Sum.inr () else Sum.inl j) = Function.update v i (r ()) := by
  funext j
  by_cases h : j = i <;> simp [h]

variable [L.Structure M]

@[simp] lemma realize_qAll (i : α) (φ : L.Formula α) (v : α → M) :
    (qAll i φ).Realize v ↔ ∀ x : M, φ.Realize (Function.update v i x) := by
  simp only [qAll, qBind, Language.Formula.realize_iAlls, Language.Formula.realize_relabel, qBind_v]
  exact ⟨fun h x => h (fun _ => x), fun h r => h (r ())⟩

@[simp] lemma realize_qEx (i : α) (φ : L.Formula α) (v : α → M) :
    (qEx i φ).Realize v ↔ ∃ x : M, φ.Realize (Function.update v i x) := by
  simp only [qEx, qBind, Language.Formula.realize_iExs, Language.Formula.realize_relabel, qBind_v]
  exact ⟨fun ⟨r, h⟩ => ⟨r (), h⟩, fun ⟨x, h⟩ => ⟨fun _ => x, h⟩⟩

end

def memSym : L.Relations 2 := ⟨rfl⟩
def chooseSym : L.Functions 1 := ⟨rfl⟩
def fMem {α : Type} (i j : α) : L.Formula α := memSym.formula₂ (.var i) (.var j)
def fEq {α : Type} (i j : α) : L.Formula α := Language.Term.equal (.var i) (.var j)
def fChoose {α : Type} (i j : α) : L.Formula α := Language.Term.equal (chooseSym.apply₁ (.var i)) (.var j)

@[simp] lemma realize_fMem {α : Type} {M : Type*} [L.Structure M] (i j : α) (v : α → M) :
    (fMem i j).Realize v ↔ mem (v i) (v j) := by
  rw [fMem, Language.Formula.realize_rel₂]
  rfl

@[simp] lemma realize_fEq {α : Type} {M : Type*} [L.Structure M] (i j : α) (v : α → M) :
    (fEq i j).Realize v ↔ v i = v j := by simp [fEq]

@[simp] lemma realize_fChoose {α : Type} {M : Type*} [L.Structure M] (i j : α) (v : α → M) :
    (fChoose i j).Realize v ↔ choose (v i) = v j := by
  rw [fChoose, Language.Formula.realize_equal, Language.Term.realize_functions_apply₁]
  rfl

abbrev reg {n : ℕ} (i : ℕ) : Fin n ⊕ ℕ := Sum.inr i

def plug {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) (is : Fin m → ℕ) : L.Formula (Fin n ⊕ ℕ) :=
  φ.relabel (Sum.elim (reg ∘ is) Sum.inl)

lemma realize_plug {m n : ℕ} {M : Type*} [L.Structure M]
    (φ : L.Formula (Fin m ⊕ Fin n)) (is : Fin m → ℕ) (v : Fin n ⊕ ℕ → M) :
    (plug φ is).Realize v ↔ φ.Realize (Sum.elim (v ∘ reg ∘ is) (v ∘ Sum.inl)) := by
  rw [plug, Language.Formula.realize_relabel]
  have eqn : v ∘ Sum.elim (reg ∘ is) Sum.inl = Sum.elim (v ∘ reg ∘ is) (v ∘ Sum.inl) := by
    funext i
    cases i <;> rfl
  rw [eqn]

@[simp] lemma realize_plug_one {n : ℕ} {M : Type*} [L.Structure M]
    (φ : L.Formula (Fin 1 ⊕ Fin n)) (i : ℕ) (v : Fin n ⊕ ℕ → M) :
    (plug φ ![i]).Realize v ↔ φ.Realize (Sum.elim ![v (reg i)] (v ∘ Sum.inl)) := by
  rw [realize_plug, show v ∘ reg ∘ ![i] = ![v (reg i)] from by
    funext j; fin_cases j; rfl]

@[simp] lemma realize_plug_two {n : ℕ} {M : Type*} [L.Structure M]
    (φ : L.Formula (Fin 2 ⊕ Fin n)) (i j : ℕ) (v : Fin n ⊕ ℕ → M) :
    (plug φ ![i,j]).Realize v ↔ φ.Realize (Sum.elim ![v (reg i), v (reg j)] (v ∘ Sum.inl)) := by
  rw [realize_plug, show v ∘ reg ∘ ![i,j] = ![v (reg i), v (reg j)] from by
    funext k; fin_cases k <;> rfl]

lemma transfer_axioms {M N : Type*} [L.Structure M] [L.Structure N]
    (f : L.ElementaryEmbedding M N) (d : M) (h : ModelsAxioms N) : ModelsAxioms M := by
  rcases h with ⟨he, hp, hu, hi, hf, hw, hc, hs, hl⟩
  have tr (φ : L.Formula ℕ) := (f.map_formula φ (fun _ => d)).mp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using tr (qEx 0 (qAll 1 (fMem 1 0).not)) (by simpa [-Language.ElementaryEmbedding.map_formula] using he)
  · simpa using tr (qAll 0 (qAll 1 (qEx 2 (qAll 3 ((fMem 3 2).iff ((fEq 3 0) ⊔ (fEq 3 1)))))))
      (by simpa [-Language.ElementaryEmbedding.map_formula] using hp)
  · simpa using tr (qAll 0 (qEx 1 (qAll 2 ((fMem 2 1).iff (qEx 3 (fMem 3 0 ⊓ fMem 2 3))))))
      (by simpa [-Language.ElementaryEmbedding.map_formula] using hu)
  · simpa using tr (qEx 0 (qEx 1 (fMem 1 0 ⊓ (qAll 2 (fMem 2 1).not ⊓
        qAll 3 ((fMem 3 0).imp (qEx 4 (fMem 4 0 ⊓ qAll 2 ((fMem 2 4).iff (fMem 2 3 ⊔ fEq 2 3)))))))))
      (by simpa [-Language.ElementaryEmbedding.map_formula] using hi)
  · simpa using tr (qAll 0 ((qEx 1 (fMem 1 0)).imp
        (qEx 1 (fMem 1 0 ⊓ qAll 2 ((fMem 2 0).imp (fMem 2 1).not)))))
      (by simpa [-Language.ElementaryEmbedding.map_formula] using hf)
  · simpa using tr (qAll 0 (qEx 1 (qAll 2 ((qAll 3 ((fMem 3 2).imp (fMem 3 0))).imp
        (qEx 4 (fMem 4 1 ⊓ qAll 3 ((fMem 3 4).iff (fMem 3 2))))))))
      (by simpa [-Language.ElementaryEmbedding.map_formula] using hw)
  · simpa using tr (qAll 0 (((qEx 1 (fMem 1 0)).imp (qEx 1 (fChoose 0 1 ⊓ fMem 1 0))) ⊓
        ((qAll 1 (fMem 1 0).not).imp (fChoose 0 0))))
      (by simpa [-Language.ElementaryEmbedding.map_formula] using hc)
  · intro n φ p a
    let v : Fin n ⊕ ℕ → M := Sum.elim p (fun _ => a)
    have t := (f.map_formula (qEx (reg 1) (qAll (reg 2)
        ((fMem (reg 2) (reg 1)).iff (fMem (reg 2) (reg 0) ⊓ plug φ ![2])))) v).mp
    simpa [v, reg, Function.comp_def, -Sum.elim_update_right, -Language.ElementaryEmbedding.map_formula] using t (by
      simpa [v, reg, Function.comp_def, -Language.ElementaryEmbedding.map_formula] using hs n φ (f ∘ p) (f a))
  · intro n φ p a
    let v : Fin n ⊕ ℕ → M := Sum.elim p (fun _ => a)
    let α := plug φ ![2,3]
    have t := (f.map_formula ((qAll (reg 2) ((fMem (reg 2) (reg 0)).imp (qEx (reg 3) α))).imp
        (qEx (reg 1) (qAll (reg 2) ((fMem (reg 2) (reg 0)).imp (qEx (reg 3) (fMem (reg 3) (reg 1) ⊓ α)))))) v).mp
    simpa [v, α, reg, Function.comp_def, -Sum.elim_update_right, -Language.ElementaryEmbedding.map_formula] using t (by
      simpa [v, α, reg, Function.comp_def, -Language.ElementaryEmbedding.map_formula] using hl n φ (f ∘ p) (f a))

lemma transfer_bad_pair {M : Type*} [L.Structure M] (f : L.ElementaryEmbedding M Obj) (d : M)
    {n : ℕ} (φ : L.Formula (Fin 2 ⊕ Fin n)) (p : Fin n → M) :
    ∃ x y : M, x ≠ y ∧ (φ.Realize (Sum.elim ![x,y] p) ↔ φ.Realize (Sum.elim ![y,x] p)) := by
  let v : Fin n ⊕ ℕ → M := Sum.elim p (fun _ => d)
  have t := (f.map_formula (qEx (reg 0) (qEx (reg 1)
      ((fEq (reg 0) (reg 1)).not ⊓ (plug φ ![0,1]).iff (plug φ ![1,0])))) v).mp
  simpa [v, reg, Function.comp_def, -Sum.elim_update_right, -Language.ElementaryEmbedding.map_formula] using t (by
    simpa [v, reg, Function.comp_def, -Language.ElementaryEmbedding.map_formula] using obj_bad_pair φ (f ∘ p))

universe u

lemma smallObj : ∃ (M : Type u) (_ : L.Structure M), Nonempty M ∧ Nonempty (L.ElementaryEmbedding M Obj) := by
  obtain ⟨S, hs⟩ := L.exists_small_elementarySubstructure Obj
  letI : Small.{0} S := hs
  letI : Nonempty Obj := ⟨emptyObj⟩
  let e : S ≃ ULift.{u} (Shrink.{0} S) := (equivShrink S).trans Equiv.ulift.symm
  letI : L.Structure (ULift.{u} (Shrink.{0} S)) := e.inducedStructure
  exact ⟨_, inferInstance, Nonempty.map e (inferInstance : Nonempty S),
    ⟨S.subtype.comp e.inducedStructureEquiv.symm.toElementaryEmbedding⟩⟩

lemma refute (h : ∃ (n : ℕ) (φ : L.Formula (Fin 2 ⊕ Fin n)),
    ∀ (M : Type u) [L.Structure M], ModelsAxioms M →
      ∃ p : Fin n → M, IsGlobalWellOrder (fun x y => φ.Realize (Sum.elim ![x,y] p))) : False := by
  classical
  obtain ⟨n, φ, h⟩ := h
  obtain ⟨M, str, ⟨d⟩, ⟨f⟩⟩ := smallObj.{u}
  obtain ⟨p, hp⟩ := @h M str (transfer_axioms f d obj_axioms)
  obtain ⟨x, y, hne, heq⟩ := transfer_bad_pair f d φ p
  let r : M → M → Prop := fun x y => φ.Realize (Sum.elim ![x,y] p)
  letI : IsStrictTotalOrder M r := hp.1
  have hxy : r x y ↔ r y x := heq
  have hn : ¬r x y := fun hr => (asymm_of r hr) (hxy.mp hr)
  exact hne (Std.Trichotomous.trichotomous x y hn (fun hr => hn (hxy.mpr hr)))

end Mo458084Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458084.main) := by
  exact Mo458084Aux.refute
