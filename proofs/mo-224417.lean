import OMAStatements.S_mo_224417

universe u
namespace OMA.Counter

section
open FreeGroup
variable {α β : Type*}

structure RW (a b : α × Bool) where
  w : List (α × Bool)
  red : IsReduced w
  hd : w.head? = some a
  tl : w.getLast? = some b

abbrev flip (x : α × Bool) := (x.1, !x.2)

def lit (a : α × Bool) : RW a a := ⟨[a], List.isChain_singleton _, rfl, rfl⟩

def cat {a b c d : α × Bool} (x : RW a b) (y : RW c d) (h : b.1 ≠ c.1) : RW a d where
  w := x.w ++ y.w
  red := List.IsChain.append x.red y.red (by simpa [x.tl, y.hd] using fun e => (h e).elim)
  hd := by simp [List.head?_append, x.hd]
  tl := by simp [List.getLast?_append, y.tl]

def rev [DecidableEq α] {a b : α × Bool} (x : RW a b) : RW (flip b) (flip a) where
  w := invRev x.w
  red := by rw [isReduced_iff_reduce_eq, reduce_invRev, x.red.reduce_eq]
  hd := by simp [invRev, List.head?_reverse, x.tl]
  tl := by simp [invRev, List.getLast?_reverse, x.hd]

def withSign (f : α → β) (a : α × Bool) := (f a.1, a.2)

def rename (f : α → β) (hf : Function.Injective f) {a b : α × Bool} (x : RW a b) :
    RW (withSign f a) (withSign f b) where
  w := x.w.map (withSign f)
  red := (List.isChain_map (withSign f)).mpr (x.red.imp (fun _ _ h e => h (hf e)))
  hd := by simp [x.hd]
  tl := by simp [x.tl]

def reEnds {a b a' b' : α × Bool} (h : a = a') (h' : b = b') (w : RW a b) : RW a' b' :=
  ⟨w.w,w.red,w.hd.trans (congrArg some h),w.tl.trans (congrArg some h')⟩

lemma mk_subst (f : α → List (α × Bool)) (w : List (α × Bool)) :
    FreeGroup.lift (fun a => mk (f a)) (mk w) =
       mk (w.flatMap fun x => bif x.2 then f x.1 else invRev (f x.1)) := by
  induction w with
  | nil => exact _root_.map_one _
  | cons a w ih =>
    rw [show mk (a :: w) = mk [a] * mk w from rfl, _root_.map_mul, ih]
    cases a with
    | mk a b => cases b <;> simp [← mul_mk, ← inv_mk]

lemma red_subst {f : (x : α × Bool) → RW x x} {w : List (α × Bool)} (hw : IsReduced w) :
    IsReduced (w.flatMap fun x => (f x).w) := by
  induction w with
  | nil => exact List.isChain_nil
  | cons a w ih =>
    change IsReduced ((f a).w ++ w.flatMap fun x => (f x).w)
    change List.IsChain _ (a :: w) at hw
    apply List.IsChain.append (f a).red (ih hw.tail)
    cases w with
    | nil => simp
    | cons b w =>
      have hb : ((b :: w).flatMap fun x => (f x).w).head? = some b := by simp [List.head?_append, (f b).hd]
      rw [(f a).tl, hb]
      simpa using hw.rel_head? (y := b) (by simp)

abbrev B := ℤ × Option Bool
abbrev N := FreeGroup B
abbrev Z := Multiplicative ℤ

def shift (z : Z) : B ≃ B where
  toFun x := (z.toAdd + x.1, x.2)
  invFun x := (x.1 - z.toAdd, x.2)
  left_inv x := Prod.ext (by dsimp; omega) rfl
  right_inv x := Prod.ext (by dsimp; omega) rfl

abbrev c (i : ℤ) (s : Bool) : B × Bool := ((i, some true),s)
abbrev b (i : ℤ) (s : Bool) : B × Bool := ((i, some false),s)
abbrev m (i : ℤ) (s : Bool) : B × Bool := ((i, none),s)

def val {a b : B × Bool} (u : RW a b) : N := mk u.w

@[simp] lemma val_cat {a b c d : B × Bool} (u : RW a b) (v : RW c d) (h) :
    val (cat u v h) = val u * val v := rfl

@[simp] lemma val_rev {a b : B × Bool} (u : RW a b) : val (rev u) = (val u)⁻¹ := rfl

@[simp] lemma val_lit_true (x : B) : val (lit (x,true)) = of x := rfl
@[simp] lemma val_lit_false (x : B) : val (lit (x,false)) = (of x)⁻¹ := rfl

def evIndex (k : ℕ) (x : B) : B := if x.2 = some true then (x.1 + k, some false) else x

def evN (k : ℕ) : N →* N := FreeGroup.map (evIndex k)

abbrev kernelEnd : List ℕ → B × Bool
  | [] => c 0 true
  | _ :: l => m l.length false

lemma end_ne (l : List ℕ) : (kernelEnd l).1 ≠ (m l.length true).1 := by
  cases l <;> simp [kernelEnd]

def vWord (j : ℤ) (k : ℕ) : RW (m j true) (m j false) :=
  cat (cat (cat (lit (m j true)) (lit (c 0 true)) (by simp))
     (lit (b k false)) (by simp)) (lit (m j false)) (by simp)

def kerWord : (l : List ℕ) → RW (c 0 true) (kernelEnd l)
  | [] => lit _
  | k :: l =>
    let u := kerWord l
    let v := vWord l.length k
    cat (cat (cat u v (end_ne l)) (rev u) (Ne.symm (end_ne l)))
      (show RW (m l.length true) (m l.length false) from rev v) (by simp)

def middle (l : List ℕ) : RW (m l.length true) (m l.length false) :=
  cat (cat (lit (m l.length true)) (kerWord l) (by simp))
    (lit (m l.length false)) (end_ne l)

def pos0 (l : List ℕ) : RW (c 0 true) (c 0 true) :=
  cat (cat (cat (cat (lit (c 0 true)) (middle l) (by simp)) (lit (c 0 false))
    (by simp)) (middle l) (by simp)) (lit (c 0 true)) (by simp)

lemma v_ev (j : ℤ) (k : ℕ) : evN k (val (vWord j k)) = 1 := by
  simp [vWord, evN, evIndex, c,b,m]

lemma ker_ev (l : List ℕ) (k : ℕ) (hk : k ∈ l) : evN k (val (kerWord l)) = 1 := by
  induction l with
  | nil => simp at hk
  | cons j l ih =>
    simp only [kerWord, val_cat, val_rev, _root_.map_mul, _root_.map_inv]
    rcases List.mem_cons.mp hk with h | h
    · subst k
      simp [v_ev]
    · simp [ih h]

lemma middle_ev (l : List ℕ) (k : ℕ) (hk : k ∈ l) : evN k (val (middle l)) = 1 := by
  simp [middle,ker_ev l k hk]

lemma pos0_ev (l : List ℕ) (k : ℕ) (hk : k ∈ l) : evN k (val (pos0 l)) = evN k (of (c 0 true).1) := by
  simp [pos0,middle_ev l k hk]

def posWord (l : List ℕ) : (x : B) → RW (x,true) (x,true)
  | (i, some true) =>
    reEnds (by simp [withSign,shift]) (by simp [withSign,shift])
      (rename (shift (Multiplicative.ofAdd i)) (shift (Multiplicative.ofAdd i)).injective (pos0 l))
  | (i, some false) => lit _
  | (i, none) => lit _

def signedWord (l : List ℕ) : (x : B × Bool) → RW x x
  | (x,true) => posWord l x
  | (x,false) => rev (posWord l x)

def stepN (l : List ℕ) : N →* N := FreeGroup.lift (fun x => val (posWord l x))

lemma step_mk (l : List ℕ) (w : List (B × Bool)) : stepN l (mk w) = mk (w.flatMap fun x => (signedWord l x).w) := by
  change FreeGroup.lift (fun a => mk (posWord l a).w) (mk w) = _
  rw [mk_subst]
  congr 1
  apply List.flatMap_congr
  rintro ⟨x,s⟩ _
  cases s <;> rfl

lemma signed_ne_nil (l : List ℕ) (x : B × Bool) : (signedWord l x).w ≠ [] := by
  intro h
  have := (signedWord l x).hd
  simp [h] at this

lemma stepN_inj (l : List ℕ) : Function.Injective (stepN l) := by
  apply (injective_iff_map_eq_one _).2
  intro x hx
  have he := (mk_toWord (x := x)) ▸ step_mk l x.toWord
  rw [he] at hx
  have h := congrArg toWord hx
  rw [toWord_mk, (red_subst (f := signedWord l) (isReduced_toWord (x := x))).reduce_eq, toWord_one] at h
  cases ht : x.toWord with
  | nil => simpa using ht
  | cons y w =>
    simp only [ht, List.flatMap_cons, List.append_eq_nil_iff] at h
    exact (signed_ne_nil l y h.1).elim

lemma stepN_miss (l : List ℕ) (x : N) : stepN l x ≠ of (c 0 true).1 := by
  intro hx
  have he := (mk_toWord (x := x)) ▸ step_mk l x.toWord
  rw [he] at hx
  have h := congrArg toWord hx
  rw [toWord_mk, (red_subst (f := signedWord l) (isReduced_toWord (x := x))).reduce_eq] at h
  change x.toWord.flatMap (fun x => (signedWord l x).w) = reduce [c 0 true] at h
  rw [reduce_singleton] at h
  cases ht : x.toWord with
  | nil => simp [ht] at h
  | cons y w =>
    rw [ht, List.flatMap_cons] at h
    have hh := congrArg List.head? h
    simp [List.head?_append, (signedWord l y).hd] at hh
    subst y
    have hh := congrArg List.length h
    simp [signedWord, c, posWord, reEnds, rename, pos0, cat, lit] at hh

lemma ev_shift (k : ℕ) (z : Z) : (evN k).comp (FreeGroup.map (shift z)) = (FreeGroup.map (shift z)).comp (evN k) := by
  apply FreeGroup.ext_hom
  rintro ⟨i, _ | t⟩
  · simp [evN,evIndex,shift]
  · cases t <;> simp [evN,evIndex,shift,add_assoc]

lemma step_shift (l : List ℕ) (z : Z) : (stepN l).comp (FreeGroup.map (shift z)) = (FreeGroup.map (shift z)).comp (stepN l) := by
  apply FreeGroup.ext_hom
  rintro ⟨i, _ | t⟩
  · simp [stepN,shift,posWord]
  · cases t
    · simp [stepN,shift,posWord]
    · simp only [stepN, MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
      change val (posWord l (z.toAdd+i, some true)) = FreeGroup.map (shift z) (val (posWord l (i, some true)))
      change FreeGroup.map (shift (Multiplicative.ofAdd (z.toAdd+i))) (val (pos0 l)) = FreeGroup.map (shift z) (FreeGroup.map (shift (Multiplicative.ofAdd i)) (val (pos0 l)))
      rw [FreeGroup.map.comp]
      have he : ⇑(shift (Multiplicative.ofAdd (z.toAdd+i))) = (shift z) ∘ (shift (Multiplicative.ofAdd i)) := by
        funext x
        simp [shift,add_assoc]
      rw [he]

lemma step_ev (l : List ℕ) (k : ℕ) (hk : k ∈ l) : (evN k).comp (stepN l) = evN k := by
  apply FreeGroup.ext_hom
  rintro ⟨i, _ | t⟩
  · simp [stepN,posWord]
  · cases t
    · simp [stepN,posWord]
    · simp only [MonoidHom.comp_apply,stepN,FreeGroup.lift_apply_of]
      change evN k (FreeGroup.map (shift (Multiplicative.ofAdd i)) (val (pos0 l))) = _
      rw [← MonoidHom.comp_apply, ev_shift, MonoidHom.comp_apply, pos0_ev l k hk]
      have h := DFunLike.congr_fun (ev_shift k (Multiplicative.ofAdd i)) (of (c 0 true).1)
      simpa [shift] using h.symm

lemma bound_word (w : List (B × Bool)) : ∃ n : ℕ, ∀ a ∈ w, a.1.1.natAbs ≤ n := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons a w ih =>
    obtain ⟨n, h⟩ := ih
    refine ⟨max n a.1.1.natAbs, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_right ..
    · exact (h x hx).trans (le_max_left ..)

lemma evIndex_injOn (n k : ℕ) (hk : 2*n < k) (x y : B)
    (hx : x.1.natAbs ≤ n) (hy : y.1.natAbs ≤ n) (h : evIndex k x = evIndex k y) : x = y := by
  rcases x with ⟨x, a⟩
  rcases y with ⟨y, t⟩
  have hx' : -(n : ℤ) ≤ x ∧ x ≤ n := by simp at hx; omega
  have hy' : -(n : ℤ) ≤ y ∧ y ≤ n := by simp at hy; omega
  simp only [evIndex] at h
  split at h <;> split at h
  · simp at h
    simp_all
  · simp_all
    omega
  · simp_all
    omega
  · exact h

lemma ev_eventual (x : N) (hx : x ≠ 1) : ∃ n : ℕ, ∀ k ≥ n, evN k x ≠ 1 := by
  obtain ⟨n, hn⟩ := bound_word x.toWord
  refine ⟨2*n+1, fun k hk he => ?_⟩
  have hr : IsReduced (x.toWord.map (withSign (evIndex k))) := by
    apply (List.isChain_map _).mpr
    exact isReduced_toWord.imp_of_mem_imp (fun a b ha hb hab hab' => hab (evIndex_injOn n k (by omega) _ _ (hn a ha) (hn b hb) hab'))
  have hh := congrArg toWord he
  have heq : evN k x = mk (x.toWord.map (withSign (evIndex k))) := by
    conv_lhs => rw [← mk_toWord (x := x)]
    rfl
  rw [heq, toWord_mk, hr.reduce_eq, toWord_one] at hh
  exact hx (toWord_eq_nil_iff.mp (List.map_eq_nil_iff.mp hh))

end

abbrev A := Option (Option Bool)
abbrev F := FreeGroup A

def act : Z →* MulAut N where
  toFun z := FreeGroup.freeGroupCongr (shift z)
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro a
    change FreeGroup.map (shift 1) (FreeGroup.of a) = FreeGroup.of a
    simp [shift]
  map_mul' z w := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro x
    change FreeGroup.map (shift (z * w)) (FreeGroup.of x) = FreeGroup.map (shift z) (FreeGroup.map (shift w) (FreeGroup.of x))
    simp [shift, add_assoc]

abbrev S := SemidirectProduct N Z act

def into : F →* S := FreeGroup.lift fun
  | none => SemidirectProduct.inr (Multiplicative.ofAdd 1)
  | some a => SemidirectProduct.inl (FreeGroup.of (0, a))

def tp : Z →* F where
  toFun z := FreeGroup.of (none : A) ^ z.toAdd
  map_one' := zpow_zero _
  map_mul' _ _ := zpow_add ..

def lp : N →* F := FreeGroup.lift fun x => tp (Multiplicative.ofAdd x.1) * FreeGroup.of (some x.2) * (tp (Multiplicative.ofAdd x.1))⁻¹

def back : S →* F := SemidirectProduct.lift lp tp (by
  intro z
  change lp.comp (act z).toMonoidHom = (MulAut.conj (tp z)).toMonoidHom.comp lp
  apply FreeGroup.ext_hom
  intro a
  change lp (FreeGroup.map (shift z) (FreeGroup.of a)) = tp z * lp (FreeGroup.of a) * (tp z)⁻¹
  simp only [FreeGroup.map.of, lp, FreeGroup.lift_apply_of]
  change tp (z * Multiplicative.ofAdd a.1) * FreeGroup.of (some a.2) * (tp (z * Multiplicative.ofAdd a.1))⁻¹ = _
  simp only [map_mul, mul_inv_rev]
  group)

lemma pow_gen (z : Z) : (Multiplicative.ofAdd (1 : ℤ)) ^ z.toAdd = z := by
  apply Multiplicative.toAdd.injective
  change z.toAdd * 1 = z.toAdd
  simp

lemma into_tp (z : Z) : into (tp z) = SemidirectProduct.inr z := by
  change into (FreeGroup.of (none : A) ^ z.toAdd) = _
  rw [map_zpow]
  change (SemidirectProduct.inr (Multiplicative.ofAdd 1) : S) ^ z.toAdd = _
  rw [← map_zpow, pow_gen]

theorem into_back : into.comp back = MonoidHom.id S := by
  apply SemidirectProduct.hom_ext
  · apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply, back, SemidirectProduct.lift_inl, lp, FreeGroup.lift_apply_of,
      map_mul, map_inv, into_tp, MonoidHom.id_apply]
    change SemidirectProduct.inr (Multiplicative.ofAdd a.1) * SemidirectProduct.inl (FreeGroup.of (0,a.2)) *
      (SemidirectProduct.inr (Multiplicative.ofAdd a.1))⁻¹ = _
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    change SemidirectProduct.inl (FreeGroup.map (shift (Multiplicative.ofAdd a.1)) (FreeGroup.of (0,a.2))) = _
    simp [shift]
  · apply MonoidHom.ext
    intro z
    simp only [MonoidHom.comp_apply, back, SemidirectProduct.lift_inr, into_tp, MonoidHom.id_apply]

lemma into_surj : Function.Surjective into := fun x => ⟨back x, DFunLike.congr_fun into_back x⟩
lemma back_inj : Function.Injective back := Function.LeftInverse.injective (DFunLike.congr_fun into_back)

def extendN (f : N →* N) (h : ∀ z : Z, f.comp (FreeGroup.map (shift z)) = (FreeGroup.map (shift z)).comp f) : S →* S :=
  SemidirectProduct.map f (MonoidHom.id Z) h

def step (l : List ℕ) : S →* S := extendN (stepN l) (step_shift l)
def eval (k : ℕ) : S →* S := extendN (evN k) (ev_shift k)

lemma step_good (l : List ℕ) : Function.Injective (step l) ∧ ¬ Function.Surjective (step l) := by
  constructor
  · intro x y e
    have hr := congrArg (fun t : S => t.right) e
    exact SemidirectProduct.ext (stepN_inj l (congrArg SemidirectProduct.left e)) hr
  · intro hs
    obtain ⟨x,hx⟩ := hs (SemidirectProduct.inl (FreeGroup.of (c 0 true).1))
    exact stepN_miss l x.left (congrArg SemidirectProduct.left hx)

lemma eval_pres (l : List ℕ) (k : ℕ) (hk : k ∈ l) : (eval k).comp (step l) = eval k := by
  apply MonoidHom.ext
  intro x
  exact SemidirectProduct.ext (DFunLike.congr_fun (step_ev l k hk) x.left) rfl

lemma eval_detect (x : S) (hx : x ≠ 1) : ∃ n : ℕ, ∀ k ≥ n, eval k x ≠ 1 := by
  by_cases he : x.right = 1
  · have hl : x.left ≠ 1 := fun hl => hx (SemidirectProduct.ext hl he)
    obtain ⟨n,hn⟩ := ev_eventual x.left hl
    exact ⟨n,fun k hk H => hn k hk (congrArg SemidirectProduct.left H)⟩
  · exact ⟨0,fun k _ H => he (congrArg SemidirectProduct.right H)⟩

instance : Countable S := Function.Injective.countable back_inj

lemma eval_finite (l : List S) : ∃ k, ∀ x ∈ l, x ≠ 1 → eval k x ≠ 1 := by
  suffices ∃ n : ℕ, ∀ k ≥ n, ∀ x ∈ l, x ≠ 1 → eval k x ≠ 1 by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, hn n le_rfl⟩
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases ha : a = 1
    · refine ⟨n, fun k hk x hx he => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (he ha).elim
      · exact hn k hk x hx he
    · obtain ⟨m, hm⟩ := eval_detect a ha
      refine ⟨max n m, fun k hk x hx he => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hm k ((le_max_right ..).trans hk)
      · exact hn k ((le_max_left ..).trans hk) x hx he

section
variable {T : Type*} [Group T]

def tr (d : ℕ → T →* T) (i : ℕ) : ℕ → T →* T
  | 0 => MonoidHom.id T
  | n + 1 => if i ≤ n then (d n).comp (tr d i n) else MonoidHom.id T

lemma tr_self (d : ℕ → T →* T) (i : ℕ) : tr d i i = MonoidHom.id T := by
  cases i <;> simp [tr]

lemma tr_next (d : ℕ → T →* T) {i n : ℕ} (h : i ≤ n) : tr d i (n+1) = (d n).comp (tr d i n) := by simp [tr,h]

lemma tr_comp (d : ℕ → T →* T) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (tr d j k).comp (tr d i j) = tr d i k := by
  induction k, hjk using Nat.le_induction with
  | base => simp [tr_self]
  | succ k hjk ih => rw [tr_next d hjk, tr_next d (hij.trans hjk), MonoidHom.comp_assoc, ih]

lemma tr_inj (d : ℕ → T →* T) (hd : ∀ n, Function.Injective (d n)) (i n : ℕ) :
    Function.Injective (tr d i n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    by_cases h : i ≤ n
    · rw [tr_next d h]
      exact (hd n).comp ih
    · simp [tr,h,Function.Injective]

abbrev sys (d : ℕ → T →* T) (i j : ℕ) (_ : i ≤ j) := tr d i j

instance (d : ℕ → T →* T) : DirectedSystem (fun _ : ℕ => T) (fun i j h => ⇑(sys d i j h)) where
  map_self i x := DFunLike.congr_fun (tr_self d i) x
  map_map _ _ _ hij hjk x := DFunLike.congr_fun (tr_comp d hij hjk) x

abbrev Lim (d : ℕ → T →* T) := DirectLimit (fun _ : ℕ => T) (sys d)

noncomputable def incl (d : ℕ → T →* T) (i : ℕ) : T →* Lim d where
  toFun x := ⟦⟨i,x⟩⟧
  map_one' := (DirectLimit.one_def (f := sys d) i).symm
  map_mul' x y := (DirectLimit.mul_def (f := sys d) i x y).symm

lemma incl_comp (d : ℕ → T →* T) {i j : ℕ} (h : i ≤ j) (x : T) :
    incl d j (tr d i j x) = incl d i x := by
  symm
  exact DirectLimit.eq_of_le (f := sys d) (⟨i,x⟩ : Σ _ : ℕ, T) j h

lemma incl_inj (d : ℕ → T →* T) (hd : ∀ n, Function.Injective (d n)) (i : ℕ) :
    Function.Injective (incl d i) := DirectLimit.mk_injective (sys d) (fun i j _ => tr_inj d hd i j) i

lemma incl_cover (d : ℕ → T →* T) (x : Lim d) : ∃ n, x ∈ (incl d n).range := by
  obtain ⟨i,y,rfl⟩ := DirectLimit.exists_eq_mk (sys d) x
  exact ⟨i,y,by rfl⟩

lemma incl_mono (d : ℕ → T →* T) : Monotone (fun i => (incl d i).range) := by
  intro i j h x hx
  obtain ⟨y,rfl⟩ := hx
  exact ⟨tr d i j y, incl_comp d h y⟩

lemma incl_fin (d : ℕ → T →* T) (s : Set (Lim d)) (hs : s.Finite) :
    ∃ n, s ⊆ (incl d n).range := by
  classical
  choose n hn using incl_cover d
  refine ⟨hs.toFinset.sup n, fun x hx => ?_⟩
  exact incl_mono d (Finset.le_sup (f := n) (by simpa using hx)) (hn x)

lemma incl_notFG (d : ℕ → T →* T) (hd : ∀ n, Function.Injective (d n) ∧ ¬ Function.Surjective (d n)) :
    ¬ Group.FG (Lim d) := by
  intro h
  obtain ⟨s, hs⟩ := h.out
  obtain ⟨i, hi⟩ := incl_fin d s s.finite_toSet
  have htop : (incl d i).range = ⊤ := by
    apply top_le_iff.mp
    rw [← hs]
    exact (Subgroup.closure_le _).mpr hi
  obtain ⟨x,hx⟩ : ∃ x : T, x ∉ (d i).range := by
    simpa [Function.Surjective, MonoidHom.mem_range] using (hd i).2
  obtain ⟨y,hy⟩ : incl d (i+1) x ∈ (incl d i).range := htop ▸ Subgroup.mem_top _
  apply hx
  use y
  apply incl_inj d (fun n => (hd n).1) (i+1)
  have hh := incl_comp d (Nat.le_succ i) y
  rwa [tr_next d le_rfl, tr_self, MonoidHom.comp_id, hy] at hh

noncomputable def limOut (d : ℕ → T →* T) (v : ℕ → T →* T)
    (hv : ∀ i j, i ≤ j → ∀ x, v i x = v j (tr d i j x)) : Lim d →* T where
  toFun := DirectLimit.lift (sys d) (fun i => v i) hv
  map_one' := DirectLimit.lift_one v hv
  map_mul' := DirectLimit.lift_mul v hv

lemma limOut_incl (d : ℕ → T →* T) (v : ℕ → T →* T)
    (hv : ∀ i j, i ≤ j → ∀ x, v i x = v j (tr d i j x)) (i : ℕ) (x : T) :
    limOut d v hv (incl d i x) = v i x := rfl
end

noncomputable def enum : ℕ → S := Classical.choose (exists_surjective_nat S)
lemma enum_surj : Function.Surjective enum := Classical.choose_spec (exists_surjective_nat S)

noncomputable def pick (l : List S) : ℕ := Classical.choose (eval_finite l)
lemma pick_spec (l : List S) : ∀ x ∈ l, x ≠ 1 → eval (pick l) x ≠ 1 := Classical.choose_spec (eval_finite l)

noncomputable def samples (n : ℕ) (h : ℕ → S →* S) : List S :=
  (List.range (n+1)).flatMap (fun i => (List.range (n+1)).map (fun j => h i (enum j)))

noncomputable def build : ℕ → List ℕ × (ℕ → S →* S)
  | 0 => ([], fun _ => MonoidHom.id S)
  | n+1 =>
    let r := build n
    let l := pick (samples n r.2) :: r.1
    (l, fun i => if i ≤ n then (step l).comp (r.2 i) else MonoidHom.id S)

noncomputable def D (n : ℕ) : S →* S := step (build (n+1)).1

noncomputable def chosen (n : ℕ) : ℕ := pick (samples n (build n).2)

lemma build_list (n : ℕ) : (build (n+1)).1 = chosen n :: (build n).1 := rfl

lemma build_tr (i n : ℕ) : (build n).2 i = tr D i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if i ≤ n then (D n).comp ((build n).2 i) else MonoidHom.id S) = _
    rw [ih]
    rfl

lemma chosen_mem {n m : ℕ} (h : n ≤ m) : chosen n ∈ (build (m+1)).1 := by
  induction m, h using Nat.le_induction with
  | base => rw [build_list]; exact List.mem_cons_self
  | succ m _ ih => rw [build_list]; exact List.mem_cons_of_mem _ ih

noncomputable def atStage (n i : ℕ) : S →* S := if i ≤ n then (eval (chosen n)).comp (tr D i n) else eval (chosen n)

lemma at_next (n i : ℕ) : (atStage n (i+1)).comp (D i) = atStage n i := by
  by_cases h : i + 1 ≤ n
  · simp only [atStage, if_pos h, if_pos (by omega : i ≤ n)]
    have he := tr_comp D (Nat.le_succ i) h
    rw [tr_next D le_rfl, tr_self, MonoidHom.comp_id] at he
    rw [MonoidHom.comp_assoc, he]
  · have hn : n ≤ i := by omega
    have hp := eval_pres (build (i+1)).1 (chosen n) (chosen_mem hn)
    change (eval (chosen n)).comp (D i) = _ at hp
    rw [atStage, if_neg h, hp]
    by_cases he : i ≤ n
    · obtain rfl : i = n := le_antisymm he hn
      simp [atStage,tr_self]
    · simp [atStage,he]

lemma at_compat (n i j : ℕ) (h : i ≤ j) (x : S) :
    atStage n i x = atStage n j (tr D i j x) := by
  induction j, h using Nat.le_induction with
  | base => simp [tr_self]
  | succ j h ih =>
    rw [tr_next _ h]
    change atStage n i x = ((atStage n (j+1)).comp (D j)) (tr D i j x)
    rw [at_next]
    exact ih

lemma chosen_works (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hn : tr D i n (enum j) ≠ 1) :
    atStage n i (enum j) ≠ 1 := by
  simp only [atStage, if_pos hi, MonoidHom.comp_apply]
  apply pick_spec
  · rw [samples, List.mem_flatMap]
    refine ⟨i, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩⟩
    rw [build_tr]
  · exact hn

lemma lim_detect (s : Set (Lim D)) (hs : s.Finite) (h1 : 1 ∉ s) :
    ∃ f : Lim D →* S, ∀ x ∈ s, f x ≠ 1 := by
  classical
  obtain ⟨i, hi⟩ := incl_fin D s hs
  have hx (x : s) : ∃ j, incl D i (enum j) = x.val := by
    obtain ⟨y,hy⟩ := hi x.property
    obtain ⟨j,rfl⟩ := enum_surj y
    exact ⟨j,hy⟩
  choose j hj using hx
  let := hs.fintype
  let n := max i (Finset.univ.sup j)
  have hn : i ≤ n := le_max_left ..
  have hnj (x : s) : j x ≤ n := (Finset.le_sup (Finset.mem_univ x)).trans (le_max_right ..)
  refine ⟨limOut D (atStage n) (at_compat n), fun x hxs => ?_⟩
  let y : s := ⟨x,hxs⟩
  have hy := hj y
  change incl D i (enum (j y)) = x at hy
  rw [← hy, limOut_incl]
  apply chosen_works n i (j y) hn (hnj y)
  intro H
  have H' : enum (j y) = 1 := tr_inj D (fun k => (step_good _).1) i n (H.trans (map_one _).symm)
  rw [H', map_one] at hy
  exact h1 (hy.symm ▸ hxs)

section
open ProfiniteGrp.ProfiniteCompletion
open CategoryTheory

lemma pfin (G : Type u) [Group G] (α : Type) [Fintype α]
    (f : ℕ → FreeGroup α →* G) (h : Monotone (fun n => (f n).range))
    (hu : ∀ x : G, ∃ n, x ∈ (f n).range) :
    OMA.S_mo_224417.TopologicallyFinitelyGenerated (completion (GrpCat.of G)) := by
  classical
  let C := completion (GrpCat.of G)
  let e : G →* C := (eta (GrpCat.of G)).hom
  letI : OrderTop (FiniteIndexNormalSubgroup G) := {
    top := FiniteIndexNormalSubgroup.ofSubgroup ⊤
    le_top := fun _ y _ => Subgroup.mem_top y }
  let proj (q : FiniteIndexNormalSubgroup G) : C →ₜ* (diagram (GrpCat.of G)).obj q := {
    toFun := fun x => x.val q
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    continuous_toFun := (continuous_apply q).comp continuous_subtype_val }
  have hd (q : FiniteIndexNormalSubgroup G) : DiscreteTopology ((diagram (GrpCat.of G)).obj q) := ⟨rfl⟩
  have he (q : FiniteIndexNormalSubgroup G) : Function.Surjective (fun x : G => proj q (e x)) := QuotientGroup.mk'_surjective _
  let K (q : FiniteIndexNormalSubgroup G) : Set (α → C) := {t | (FreeGroup.lift (proj q ∘ t)).range = ⊤}
  have hk (q : FiniteIndexNormalSubgroup G) : IsClosed (K q) := by
    have := hd q
    change IsClosed ((fun (t : α → C) i => proj q (t i)) ⁻¹' {s | (FreeGroup.lift s).range = ⊤})
    apply IsClosed.preimage _ (isClosed_discrete _)
    exact continuous_pi fun i => (proj q).continuous.comp (continuous_apply i)
  have hn (q : FiniteIndexNormalSubgroup G) : ∃ n, Function.Surjective ((proj q).toMonoidHom.comp (e.comp (f n))) := by
    choose x hx using he q
    choose m hm using fun y => hu (x y)
    have : Finite ((diagram (GrpCat.of G)).obj q) := by
      change Finite (G ⧸ q.toSubgroup)
      infer_instance
    letI := Fintype.ofFinite ((diagram (GrpCat.of G)).obj q)
    refine ⟨Finset.univ.sup m, fun y => ?_⟩
    obtain ⟨z,hz⟩ := h (Finset.le_sup (f := m) (Finset.mem_univ y)) (hm y)
    refine ⟨z, ?_⟩
    change proj q (e (f _ z)) = y
    rw [hz]
    exact hx y
  have hne (q : FiniteIndexNormalSubgroup G) : (K q).Nonempty := by
    obtain ⟨n, hn⟩ := hn q
    refine ⟨fun i => e (f n (FreeGroup.of i)), ?_⟩
    change (FreeGroup.lift (fun i => proj q (e (f n (FreeGroup.of i))))).range = ⊤
    have hh : FreeGroup.lift (fun i => proj q (e (f n (FreeGroup.of i)))) = (proj q).toMonoidHom.comp (e.comp (f n)) := by
      apply FreeGroup.ext_hom
      intro i
      simp
    rw [hh, MonoidHom.range_eq_top]
    exact hn
  have hi {q r : FiniteIndexNormalSubgroup G} (qr : q ≤ r) (x : C) :
    proj r x = ((diagram (GrpCat.of G)).map qr.hom).hom (proj q x) := (x.property qr.hom).symm
  have hle {q r : FiniteIndexNormalSubgroup G} (qr : q ≤ r) : K q ⊆ K r := by
    intro t ht
    change (FreeGroup.lift (proj q ∘ t)).range = ⊤ at ht
    change (FreeGroup.lift (proj r ∘ t)).range = ⊤
    rw [MonoidHom.range_eq_top] at ht ⊢
    let g := ((diagram (GrpCat.of G)).map qr.hom).hom
    have hh : FreeGroup.lift (proj r ∘ t) = g.toMonoidHom.comp (FreeGroup.lift (proj q ∘ t)) := by
      apply FreeGroup.ext_hom
      intro i
      simpa using hi qr (t i)
    rw [hh]
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨x, hx⟩ := he r y
      exact ⟨proj q (e x), (hi qr (e x)).symm.trans hx⟩
    exact hg.comp ht
  have hdir : Directed (· ⊇ ·) K := fun i j => ⟨i ⊓ j, hle inf_le_left, hle inf_le_right⟩
  obtain ⟨t, ht⟩ : (⋂ q, K q).Nonempty := by
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed <;> first | exact hdir | exact hne | exact hk | exact fun q => (hk q).isCompact
  let g : FreeGroup α →* C := FreeGroup.lift t
  refine ⟨Finset.univ.image t, ?_⟩
  have hg : DenseRange g := by
    apply dense_iff_inter_open.mpr
    rintro U ⟨V, hV, rfl⟩ ⟨x, hx⟩
    obtain ⟨J, W, hW, hsub⟩ := (isOpen_pi_iff.mp hV) _ hx
    let q : FiniteIndexNormalSubgroup G := J.inf id
    have hsurj : Function.Surjective (FreeGroup.lift (proj q ∘ t)) :=
      MonoidHom.range_eq_top.mp (Set.mem_iInter.mp ht q)
    obtain ⟨a, ha⟩ := hsurj (proj q x)
    have hcomp : FreeGroup.lift (proj q ∘ t) = (proj q).toMonoidHom.comp g := by
      apply FreeGroup.ext_hom
      intro i
      simp [g]
    rw [hcomp] at ha
    refine ⟨g a, ?_, a, rfl⟩
    apply hsub
    intro j hj
    have hq : q ≤ j := Finset.inf_le (f := id) hj
    change proj j (g a) ∈ W j
    rw [hi hq (g a)]
    change proj q (g a) = proj q x at ha
    rw [ha, ← hi hq x]
    exact (hW j hj).2
  have hh : Subgroup.closure (↑(Finset.univ.image t) : Set C) = g.range := by
    rw [FreeGroup.range_lift_eq_closure]
    congr 1
    ext x
    simp
  rw [hh]
  apply SetLike.coe_injective
  exact hg.closure_range

end

lemma counter (h : ∀ (G : Type u) [Group G], OMA.S_mo_224417.FullyResiduallyFree G →
    OMA.S_mo_224417.TopologicallyFinitelyGenerated (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) → Group.FG G) : False := by
  classical
  let G := ULift.{u} (Lim D)
  let E : G ≃* Lim D := MulEquiv.ulift
  have hr : OMA.S_mo_224417.FullyResiduallyFree G := by
    intro s hs h1
    have hs' : (E '' s).Finite := hs.image E
    have h1' : 1 ∉ E '' s := by
      rintro ⟨x,hx,he⟩
      exact h1 (E.injective (he.trans (map_one E).symm) ▸ hx)
    obtain ⟨v,hv⟩ := lim_detect (E '' s) hs' h1'
    let j : F →* FreeGroup (ULift.{u} A) := FreeGroup.map ULift.up
    refine ⟨ULift.{u} A, j.comp (back.comp (v.comp E.toMonoidHom)), fun x hx H => ?_⟩
    have hj : Function.Injective j := FreeGroup.map_injective ULift.up_injective
    apply hv (E x) ⟨x,hx,rfl⟩
    apply back_inj
    apply hj
    simpa using H
  let f (n : ℕ) : F →* G := E.symm.toMonoidHom.comp ((incl D n).comp into)
  have hf (n : ℕ) (x : G) : x ∈ (f n).range ↔ E x ∈ (incl D n).range := by
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨into a, by simp [f]⟩
    · rintro ⟨y,hy⟩
      obtain ⟨a,rfl⟩ := into_surj y
      refine ⟨a,E.injective ?_⟩
      simpa [f] using hy
  have hc := pfin G A f (fun i j hij x hx => (hf j x).mpr (incl_mono D hij ((hf i x).mp hx))) (fun x => by
    obtain ⟨n, hn⟩ := incl_cover D (E x)
    exact ⟨n,(hf n x).mpr hn⟩)
  have : Group.FG G := h G hr hc
  exact incl_notFG D (fun _ => step_good _) (Group.fg_of_surjective (f := E.toMonoidHom) E.surjective)

end OMA.Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224417.main) := by
  intro h
  exact OMA.Counter.counter h