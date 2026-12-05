import OMAStatements.S_mo_462061

namespace OMAAux
open CategoryTheory Limits
universe u

structure Pres (T D : Type*) [Max T] [Min T] [Top T] [Bot T] [HImp T]
    [HeytingAlgebra D] where
  f : T → D
  sup' : ∀ a b, f (a ⊔ b) = f a ⊔ f b
  inf' : ∀ a b, f (a ⊓ b) = f a ⊓ f b
  top' : f ⊤ = ⊤
  bot' : f ⊥ = ⊥
  imp' : ∀ a b, f (a ⇨ b) = f a ⇨ f b

section
open Filter
variable {T I : Type*} [Max T] [Min T] [Top T] [Bot T] [HImp T]
  {D : I → Type*} [∀ k, HeytingAlgebra (D k)]
  (F : Filter I) (e : ∀ k, Pres T (D k))

def eqv : Setoid T where
  r a b := ∀ᶠ k in F, (e k).f a = (e k).f b
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ h => h.symm,
    fun h h' => (h.and h').mono fun _ h => h.1.trans h.2⟩

def Q := Quotient (eqv F e)
def mk (a : T) : Q F e := Quotient.mk _ a

lemma mk_eq {a b : T} : mk F e a = mk F e b ↔ ∀ᶠ k in F, (e k).f a = (e k).f b :=
  ⟨fun h => Quotient.exact h, fun h => @Quotient.sound _ (eqv F e) a b h⟩

lemma ind {p : Q F e → Prop} (h : ∀ a, p (mk F e a)) (x : Q F e) : p x :=
  Quotient.inductionOn x h

def liftOp (op : T → T → T) (o : ∀ k, D k → D k → D k)
    (h : ∀ k a b, (e k).f (op a b) = o k ((e k).f a) ((e k).f b)) : Q F e → Q F e → Q F e :=
  Quotient.lift₂ (fun a b => mk F e (op a b)) (by
    intro a b c d h₁ h₂
    apply (mk_eq F e).2
    change ∀ᶠ k in F, (e k).f a = (e k).f c at h₁
    change ∀ᶠ k in F, (e k).f b = (e k).f d at h₂
    filter_upwards [h₁, h₂] with k hk hl
    rw [h, h, hk, hl])

instance : Max (Q F e) := ⟨liftOp F e (· ⊔ ·) (fun _ => (· ⊔ ·)) fun k => (e k).sup'⟩
instance : Min (Q F e) := ⟨liftOp F e (· ⊓ ·) (fun _ => (· ⊓ ·)) fun k => (e k).inf'⟩
instance : HImp (Q F e) := ⟨liftOp F e (· ⇨ ·) (fun _ => (· ⇨ ·)) fun k => (e k).imp'⟩
instance : Top (Q F e) := ⟨mk F e ⊤⟩
instance : Bot (Q F e) := ⟨mk F e ⊥⟩
instance : Compl (Q F e) := ⟨fun x => x ⇨ ⊥⟩

instance : LE (Q F e) := ⟨Quotient.lift₂
  (fun a b => ∀ᶠ k in F, (e k).f a ≤ (e k).f b) (by
    intro a b c d h₁ h₂
    change ∀ᶠ k in F, (e k).f a = (e k).f c at h₁
    change ∀ᶠ k in F, (e k).f b = (e k).f d at h₂
    apply propext
    constructor <;> intro h <;> filter_upwards [h₁, h₂, h] with k hk hl hm <;> simpa only [hk, hl] using hm)⟩

lemma mk_sup (a b : T) : mk F e a ⊔ mk F e b = mk F e (a ⊔ b) := rfl
lemma mk_inf (a b : T) : mk F e a ⊓ mk F e b = mk F e (a ⊓ b) := rfl
lemma mk_imp (a b : T) : mk F e a ⇨ mk F e b = mk F e (a ⇨ b) := rfl
lemma mk_le (a b : T) : mk F e a ≤ mk F e b ↔ ∀ᶠ k in F, (e k).f a ≤ (e k).f b := Iff.rfl

instance : HeytingAlgebra (Q F e) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_refl := by
    intro x
    induction x using ind
    exact Eventually.of_forall fun _ => le_rfl
  le_trans := by
    intro x y z
    induction x using ind
    induction y using ind
    induction z using ind
    simp only [mk_le]
    intro h h'
    filter_upwards [h, h'] with k ha hb using ha.trans hb
  le_antisymm := by
    intro x y
    induction x using ind
    induction y using ind
    simp only [mk_le, mk_eq]
    intro h h'
    filter_upwards [h, h'] with k ha hb using le_antisymm ha hb
  le_sup_left := by
    intro x y
    induction x using ind
    induction y using ind
    simp only [mk_sup, mk_le, Pres.sup']
    exact Eventually.of_forall fun _ => le_sup_left
  le_sup_right := by
    intro x y
    induction x using ind
    induction y using ind
    simp only [mk_sup, mk_le, Pres.sup']
    exact Eventually.of_forall fun _ => le_sup_right
  sup_le := by
    intro x y z
    induction x using ind
    induction y using ind
    induction z using ind
    simp only [mk_sup, mk_le, Pres.sup']
    intro h h'
    filter_upwards [h, h'] with k ha hb using sup_le ha hb
  inf_le_left := by
    intro x y
    induction x using ind
    induction y using ind
    simp only [mk_inf, mk_le, Pres.inf']
    exact Eventually.of_forall fun _ => inf_le_left
  inf_le_right := by
    intro x y
    induction x using ind
    induction y using ind
    simp only [mk_inf, mk_le, Pres.inf']
    exact Eventually.of_forall fun _ => inf_le_right
  le_inf := by
    intro x y z
    induction x using ind
    induction y using ind
    induction z using ind
    simp only [mk_inf, mk_le, Pres.inf']
    intro h h'
    filter_upwards [h, h'] with k ha hb using le_inf ha hb
  le_top := by
    intro x
    induction x using ind
    exact Eventually.of_forall fun k => by rw [(e k).top']; exact le_top
  bot_le := by
    intro x
    induction x using ind
    exact Eventually.of_forall fun k => by rw [(e k).bot']; exact bot_le
  le_himp_iff := by
    intro x y z
    induction x using ind
    induction y using ind
    induction z using ind
    simp only [mk_imp, mk_inf, mk_le, Pres.imp', Pres.inf', le_himp_iff]
  himp_bot := by intros; rfl

end

inductive Term (A B : Type*)
  | left : A → Term A B
  | right : B → Term A B
  | top : Term A B
  | bot : Term A B
  | sup : Term A B → Term A B → Term A B
  | inf : Term A B → Term A B → Term A B
  | imp : Term A B → Term A B → Term A B

instance {A B : Type*} : Max (Term A B) := ⟨Term.sup⟩
instance {A B : Type*} : Min (Term A B) := ⟨Term.inf⟩
instance {A B : Type*} : HImp (Term A B) := ⟨Term.imp⟩
instance {A B : Type*} : Top (Term A B) := ⟨Term.top⟩
instance {A B : Type*} : Bot (Term A B) := ⟨Term.bot⟩

section
variable {A B D : Type u} [HeytingAlgebra A] [HeytingAlgebra B] [HeytingAlgebra D]

def Term.eval (f : HeytingHom A D) (g : HeytingHom B D) : Term A B → D
  | .left a => f a
  | .right b => g b
  | .top => ⊤
  | .bot => ⊥
  | .sup a b => Term.eval f g a ⊔ Term.eval f g b
  | .inf a b => Term.eval f g a ⊓ Term.eval f g b
  | .imp a b => Term.eval f g a ⇨ Term.eval f g b

abbrev Ix (A B : Type u) [HeytingAlgebra A] [HeytingAlgebra B] :=
  Σ D : HeytAlg.{u}, HeytingHom A D × HeytingHom B D

def evalPres (k : Ix A B) : Pres (Term A B) k.1 :=
  ⟨Term.eval k.2.1 k.2.2, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩

abbrev K (A B : Type u) [HeytingAlgebra A] [HeytingAlgebra B] :=
  Q (⊤ : Filter (Ix A B)) evalPres

def termMk (t : Term A B) : K A B := mk _ _ t

lemma term_eq {t s : Term A B} (h : ∀ k : Ix A B, (evalPres k).f t = (evalPres k).f s) :
    termMk t = termMk s := by
  exact (mk_eq _ _).2 (Filter.Eventually.of_forall h)

def inl : HeytingHom A (K A B) where
  toFun a := termMk (.left a)
  map_sup' a b := term_eq fun k => map_sup k.2.1 a b
  map_inf' a b := term_eq fun k => map_inf k.2.1 a b
  map_bot' := term_eq fun k => map_bot k.2.1
  map_himp' a b := term_eq fun k => map_himp k.2.1 a b

def inr : HeytingHom B (K A B) where
  toFun a := termMk (.right a)
  map_sup' a b := term_eq fun k => map_sup k.2.2 a b
  map_inf' a b := term_eq fun k => map_inf k.2.2 a b
  map_bot' := term_eq fun k => map_bot k.2.2
  map_himp' a b := term_eq fun k => map_himp k.2.2 a b

def fold (f : HeytingHom A D) (g : HeytingHom B D) : HeytingHom (K A B) D where
  toFun := Quotient.lift (Term.eval f g) (by
    intro a b h
    change ∀ᶠ k in (⊤ : Filter (Ix A B)), (evalPres k).f a = (evalPres k).f b at h
    exact (Filter.eventually_top.1 h) ⟨HeytAlg.of D, f, g⟩)
  map_sup' := by
    intro x y
    induction x using ind
    induction y using ind
    rfl
  map_inf' := by
    intro x y
    induction x using ind
    induction y using ind
    rfl
  map_bot' := rfl
  map_himp' := by
    intro x y
    induction x using ind
    induction y using ind
    rfl

lemma fold_unique (f : HeytingHom A D) (g : HeytingHom B D) (k : HeytingHom (K A B) D)
    (hf : ∀ a, k (inl a) = f a) (hg : ∀ b, k (inr b) = g b) : k = fold f g := by
  apply HeytingHom.ext
  intro x
  induction x using ind with
  | h t =>
    change k (termMk t) = fold f g (termMk t)
    induction t with
    | left a => exact hf a
    | right b => exact hg b
    | top => exact (map_top k).trans (map_top (fold f g)).symm
    | bot => exact (map_bot k).trans (map_bot (fold f g)).symm
    | sup a b ha hb =>
      change k (termMk a ⊔ termMk b) = fold f g (termMk a ⊔ termMk b)
      rw [map_sup, map_sup, ha, hb]
    | inf a b ha hb =>
      change k (termMk a ⊓ termMk b) = fold f g (termMk a ⊓ termMk b)
      rw [map_inf, map_inf, ha, hb]
    | imp a b ha hb =>
      change k (termMk a ⇨ termMk b) = fold f g (termMk a ⇨ termMk b)
      rw [map_himp, map_himp, ha, hb]

def cofan (A B : Type u) [HeytingAlgebra A] [HeytingAlgebra B] :
    BinaryCofan (HeytAlg.of A) (HeytAlg.of B) :=
  BinaryCofan.mk (HeytAlg.ofHom (inl : HeytingHom A (K A B))) (HeytAlg.ofHom inr)

def coproduct (A B : Type u) [HeytingAlgebra A] [HeytingAlgebra B] : IsColimit (cofan A B) := by
  refine BinaryCofan.IsColimit.mk (cofan A B) (fun f g => HeytAlg.ofHom (fold f.hom g.hom)) ?_ ?_ ?_
  · intros
    apply HeytAlg.ext
    intro a
    rfl
  · intros
    apply HeytAlg.ext
    intro b
    rfl
  · intro D f g m hf hg
    apply HeytAlg.hom_ext
    apply fold_unique
    · intro a
      exact congrArg (fun h : HeytAlg.of A ⟶ D => h a) hf
    · intro b
      exact congrArg (fun h : HeytAlg.of B ⟶ D => h b) hg
end

def N := ULift.{u} Nat
def val (a : N.{u}) : Nat := ULift.down a

def rel (a b : N.{u}) := val a = val b ∨ val a + 2 ≤ val b

instance : Preorder N.{u} where
  le := rel
  le_refl x := Or.inl rfl
  le_trans := by
    intro a b c ab bc
    change rel a b at ab
    change rel b c at bc
    unfold rel at *
    omega

abbrev H := LowerSet N.{u}

lemma rel_le {a b : N.{u}} (h : a ≤ b) : val a ≤ val b := by
  change rel a b at h
  unfold rel at h
  omega

lemma mem_imp (x : N.{u}) (a b : H.{u}) : x ∈ a ⇨ b ↔ ∀ y : N.{u}, y ≤ x → y ∈ a → y ∈ b := by
  have eq (t : H.{u}) : LowerSet.Iic x ≤ t ↔ x ∈ t := by
    exact ⟨fun h => h (show x ≤ x from le_rfl), fun h _ hy => t.lower' hy h⟩
  rw [← eq, le_himp_iff]
  exact ⟨fun h y hy ha => h (show y ∈ LowerSet.Iic x ⊓ a from ⟨hy, ha⟩),
    fun h y hy => h y hy.1 hy.2⟩

def pref (n : Nat) : H.{u} := ⟨{a | val a ≤ n}, fun _ _ h ht => (rel_le h).trans ht⟩

section
variable {A B : Type*} [HeytingAlgebra A] [HeytingAlgebra B]

def seq (p : A) : Nat → A × A
  | 0 => (p ⇨ ⊥, p)
  | n+1 => ((seq p n).1 ⇨ (seq p n).2, (seq p n).1 ⊔ (seq p n).2)

lemma seq_map (f : HeytingHom A B) (p : A) (n : Nat) :
    (f (seq p n).1, f (seq p n).2) = seq (f p) n := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    have h₁ := congrArg Prod.fst ih
    have h₂ := congrArg Prod.snd ih
    dsimp at h₁ h₂
    simp only [seq, map_himp, map_sup, h₁, h₂]
end

lemma seq_mem (n : Nat) :
    (∀ x : N.{u}, x ∈ (seq (pref 0) n).1 ↔ val x < n ∨ val x = n + 1) ∧
    (∀ x : N.{u}, x ∈ (seq (pref 0) n).2 ↔ val x ≤ n) := by
  induction n with
  | zero =>
    constructor
    · intro x
      simp only [seq, mem_imp]
      change (∀ y : N.{u}, rel y x → val y ≤ 0 → False) ↔ _
      unfold rel
      constructor
      · intro h
        have h' := h (ULift.up 0)
        change (0 = val x ∨ 0 + 2 ≤ val x) → 0 ≤ 0 → False at h'
        have hn : ¬(0 = val x ∨ 0 + 2 ≤ val x) := fun hh => h' hh (by omega)
        omega
      · intro h y hy h0
        omega
    · intro x
      rfl
  | succ n ih =>
    constructor
    · intro x
      simp only [seq, mem_imp, ih.1, ih.2]
      change (∀ y : N.{u}, rel y x → (val y < n ∨ val y = n + 1) → val y ≤ n) ↔ _
      unfold rel
      constructor
      · intro h
        have h' := h (ULift.up (n+1))
        change (n+1 = val x ∨ (n+1)+2 ≤ val x) → (n+1 < n ∨ n+1 = n+1) → n+1 ≤ n at h'
        omega
      · intro h y hy h'
        omega
    · intro x
      change (x ∈ (seq (pref 0) n).1 ∨ x ∈ (seq (pref 0) n).2) ↔ _
      rw [ih.1, ih.2]
      omega

lemma seq_pref (n : Nat) : (seq (pref.{u} 0) n).2 = pref n := by
  ext x
  exact (seq_mem n).2 x

section
variable {C : Type*} [HeytingAlgebra C]

lemma imp_cap_le {d x x' y y' : C} (hx : d ⊓ x = d ⊓ x') (hy : d ⊓ y = d ⊓ y') :
    d ⊓ (x ⇨ y) ≤ d ⊓ (x' ⇨ y') := by
  apply le_inf inf_le_left
  apply le_himp_iff.mpr
  calc
    (d ⊓ (x ⇨ y)) ⊓ x' = (d ⊓ x') ⊓ (x ⇨ y) := by ac_rfl
    _ = (d ⊓ x) ⊓ (x ⇨ y) := by rw [← hx]
    _ ≤ d ⊓ y := by
      apply le_inf (inf_le_left.trans inf_le_left)
      apply le_trans (inf_le_inf_right _ inf_le_right)
      rw [inf_comm]
      exact le_himp_iff.mp le_rfl
    _ = d ⊓ y' := hy
    _ ≤ y' := inf_le_right

lemma imp_cap {d x x' y y' : C} (hx : d ⊓ x = d ⊓ x') (hy : d ⊓ y = d ⊓ y') :
    d ⊓ (x ⇨ y) = d ⊓ (x' ⇨ y') :=
  le_antisymm (imp_cap_le hx hy) (imp_cap_le hx.symm hy.symm)

lemma seq_cap {d x y : C} (h : d ⊓ x = d ⊓ y) (n : Nat) :
    d ⊓ (seq x n).1 = d ⊓ (seq y n).1 ∧ d ⊓ (seq x n).2 = d ⊓ (seq y n).2 := by
  induction n with
  | zero => exact ⟨imp_cap h rfl, h⟩
  | succ n ih =>
    refine ⟨imp_cap ih.1 ih.2, ?_⟩
    simp only [seq, inf_sup_left, ih.1, ih.2]

def bi (x y : C) := (x ⇨ y) ⊓ (y ⇨ x)

lemma bi_cap {d x y : C} (h : d ≤ bi x y) : d ⊓ x = d ⊓ y :=
  le_antisymm (le_inf inf_le_left (le_himp_iff.mp (h.trans inf_le_left)))
    (le_inf inf_le_left (le_himp_iff.mp (h.trans inf_le_right)))
end

section
variable {A B C : Type u} [HeytingAlgebra A] [HeytingAlgebra B] [HeytingAlgebra C]

lemma left_obstruction (i : HeytingHom A C) (j : HeytingHom B C)
    (q : HeytingHom A B) (k : HeytingHom C B)
    (hi : ∀ a, k (i a) = q a) (hj : ∀ b, k (j b) = b) (p z : A)
    (hseq : ∀ n, (seq (q p) n).2 ≤ q z)
    (hbad : ∀ a : A, q a = ⊤ → (∀ n, a ≤ (seq p n).2 ⇨ z) → False)
    (l : C → A) (hl : GaloisConnection l (i : A → C)) : False := by
  let d := bi (i p) (j (q p)) ⊓ bi (i z) (j (q z))
  have hp : d ⊓ i p = d ⊓ j (q p) := bi_cap inf_le_left
  have hz : d ⊓ i z = d ⊓ j (q z) := bi_cap inf_le_right
  have hd (n : Nat) : d ≤ i ((seq p n).2 ⇨ z) := by
    have hi := congrArg Prod.snd (seq_map i p n)
    have hj := congrArg Prod.snd (seq_map j (q p) n)
    have he := imp_cap (seq_cap hp n).2 hz
    change i (seq p n).2 = (seq (i p) n).2 at hi
    change j (seq (q p) n).2 = (seq (j (q p)) n).2 at hj
    rw [← hi, ← hj, ← map_himp, ← map_himp] at he
    rw [himp_eq_top_iff.mpr (hseq n), map_top, inf_top_eq] at he
    rw [← he]
    exact inf_le_right
  have he : k d = ⊤ := by simp [d, bi, hi, hj]
  have htop : k d ≤ k (i (l d)) := OrderHomClass.mono k ((hl d (l d)).mp le_rfl)
  rw [he, hi] at htop
  exact hbad (l d) (top_le_iff.mp htop) (fun n => (hl _ _).mpr (hd n))
end

abbrev Arr := Nat → H.{u}

def atHom (k : Nat) : HeytingHom Arr.{u} H.{u} where
  toFun a := a k
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' _ _ := rfl

def atPres (k : Nat) : Pres Arr.{u} H.{u} :=
  ⟨atHom k, map_sup (atHom k), map_inf (atHom k), map_top (atHom k),
    map_bot (atHom k), map_himp (atHom k)⟩

abbrev Germ := Q Filter.atTop atPres.{u}

def qHom : HeytingHom Arr.{u} Germ.{u} where
  toFun := mk Filter.atTop atPres
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' _ _ := rfl

def p : Arr.{u} := fun _ => pref 0
def z : Arr.{u} := pref

lemma seq_at (n k : Nat) : (seq p.{u} n).2 k = pref n :=
  (congrArg Prod.snd (seq_map (atHom k) p n)).trans (seq_pref n)

lemma q_seq_le (n : Nat) : (seq (qHom.{u} p) n).2 ≤ qHom z := by
  rw [← show qHom ((seq p n).2) = (seq (qHom p) n).2 from congrArg Prod.snd (seq_map qHom p n)]
  change mk Filter.atTop atPres ((seq p n).2) ≤ mk Filter.atTop atPres z
  rw [mk_le, Filter.eventually_atTop]
  refine ⟨n, fun k hk => ?_⟩
  change (seq p n).2 k ≤ pref k
  rw [seq_at]
  exact fun _ hx => Nat.le_trans hx hk

lemma q_no_bound (a : Arr.{u}) (ha : qHom a = ⊤)
    (h : ∀ n, a ≤ (seq p n).2 ⇨ z) : False := by
  change mk Filter.atTop atPres a = mk Filter.atTop atPres ⊤ at ha
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ((mk_eq _ _).mp ha)
  have ht : a k = ⊤ := hk k le_rfl
  have h' : a k ≤ (seq p (k+1)).2 k ⇨ pref k := h (k+1) k
  rw [ht, seq_at, top_le_iff, himp_eq_top_iff] at h'
  have h'' := h' (show (ULift.up (k+1) : N.{u}) ∈ pref (k+1) from Nat.le_refl _)
  change k+1 ≤ k at h''
  omega
end OMAAux

open OMAAux CategoryTheory Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462061.main) := by
  intro h
  obtain ⟨⟨l, hl⟩, _⟩ := h (HeytAlg.of Arr) (HeytAlg.of Germ) (cofan Arr Germ) (coproduct Arr Germ)
  exact left_obstruction inl inr qHom (fold qHom (HeytingHom.id _))
    (fun _ => rfl) (fun _ => rfl) p z q_seq_le q_no_bound l hl
