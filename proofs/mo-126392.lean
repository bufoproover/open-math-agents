import OMAStatements.S_mo_126392

open OMA.S_mo_126392
namespace OrbitConstruction
open Encodable Nat.Partrec
abbrev W (A : Type) := List (A × Bool)
lemma exists_mk {B : Type} (x : FreeGroup B) : ∃ w, FreeGroup.mk w = x := Quot.inductionOn x fun w => ⟨w,rfl⟩
section
variable {A B : Type} [Primcodable A] [Primcodable B]
lemma stage {p : A → Prop} (h : REPred p) : ∃ v : ℕ → A → Prop, PrimrecRel v ∧ (∀ x, p x ↔ ∃ k, v k x) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 h
  refine ⟨fun k x => (c.evaln k (encode x)).isSome, ?_, ?_⟩
  · exact Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.snd)))) (Primrec.const true)
  · intro x
    have e : (c.eval (encode x)).Dom ↔ p x := by simp [hc, Part.dom_iff_mem]
    rw [← e, Part.dom_iff_mem]; simp_rw [Code.evaln_complete]; rw [exists_comm]; simp [Option.isSome_iff_exists, Option.mem_def]
lemma projection_nat {v : ℕ → A → Prop} (hv : PrimrecRel v) : REPred (fun x => ∃ k, v k x) := by
  classical
  have f : Partrec (fun x : A => Nat.rfind fun k => Part.some (decide (v k x))) := Partrec.rfind hv.swap.decide.to_comp.partrec
  exact f.dom_re.of_eq fun x => (Nat.rfind_dom (p := fun k => Part.some (decide (v k x)))).trans (by simp)
lemma projection {p : A × B → Prop} [Inhabited B] (hp : REPred p) : REPred (fun x => ∃ y, p (x,y)) := by
  obtain ⟨v, hv, he⟩ := stage hp
  let b (k : ℕ) : B := (decode k).getD default
  have hb : Primrec b := Primrec.option_getD_default.comp Primrec.decode
  have hs : PrimrecRel (fun (k : ℕ) (x : A) => v k.unpair.1 (x, b k.unpair.2)) := (hv.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) (Primrec.snd.pair (hb.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))).primrecRel
  apply (projection_nat hs).of_eq
  intro x
  constructor
  · rintro ⟨k,hk⟩; exact ⟨_, (he _).2 ⟨_,hk⟩⟩
  · rintro ⟨y,hy⟩; obtain ⟨k,hk⟩ := (he _).1 hy; exact ⟨Nat.pair k (encode y), by simpa [b] using hk⟩
lemma inter {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred (fun x => p x ∧ q x) := by
  have h := hp.bind (hq.comp Computable.fst).to₂
  exact h.dom_re.of_eq fun x => by simp [Part.dom_iff_mem]
lemma pre {p : B → Prop} {f : A → B} (hp : REPred p) (hf : Primrec f) : REPred (fun x => p (f x)) := hp.comp hf.to_comp
lemma sup {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred (fun x => p x ∨ q x) := by
  obtain ⟨g,hg,he⟩ := Partrec.merge' hp hq
  exact hg.dom_re.of_eq fun a => by simpa [Part.dom_iff_mem] using (he a).2
lemma image [Inhabited A] {S : Set A} {f : A → B} (hS : REPred (· ∈ S)) (hf : Primrec f) : REPred (· ∈ f '' S) := by
  have h := inter (pre hS (Primrec.snd (α := B))) (Primrec.eq.comp (hf.comp Primrec.snd) Primrec.fst).computablePred.to_re
  exact projection h
lemma finite_all {ι : Type*} [Fintype ι] {p : ι → A → Prop} (hp : ∀ i, REPred (p i)) : REPred (fun x => ∀ i, p i x) := by
  classical
  have go (S : Finset ι) : REPred (fun x => ∀ i ∈ S, p i x) := by
    induction S using Finset.induction_on with
    | empty => apply (ComputablePred.to_re (p := fun (_ : A) => True) ⟨fun _ => isTrue trivial, Computable.const true⟩).of_eq; simp
    | insert i s hi ih => apply (inter (hp i) ih).of_eq; simp
  simpa using go Finset.univ
lemma prec_inv : Primrec (FreeGroup.invRev : W A → W A) := by
  unfold FreeGroup.invRev
  first | exact Primrec.list_map Primrec.list_reverse ((Primrec.fst.comp Primrec.snd).pair (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂ | exact Primrec.list_reverse.comp (Primrec.list_map Primrec.id ((Primrec.fst.comp Primrec.snd).pair (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂)
lemma prec_reduce [DecidableEq A] : Primrec (FreeGroup.reduce : W A → W A) := by
  let add (p : (A × Bool) × W A) : W A := List.casesOn p.2 [p.1] fun b t => if p.1.1 = b.1 ∧ p.1.2 = !b.2 then t else p.1 :: b :: t
  have hadd : Primrec add := by
    unfold add
    refine Primrec.list_casesOn (h := fun (p bt : (A × Bool) × W A) => if p.1.1 = bt.1.1 ∧ p.1.2 = !bt.1.2 then bt.2 else p.1 :: bt.1 :: bt.2) Primrec.snd (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) ?_
    unfold Primrec₂
    apply Primrec.ite
    · exact (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).and (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.not.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
    · exact Primrec.snd.comp Primrec.snd
    · exact Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have fold := @Primrec.list_foldr (W A) (A × Bool) (W A) _ _ _ id (fun _ => []) (fun _ => add) Primrec.id (Primrec.const []) (hadd.comp Primrec.snd).to₂
  apply fold.of_eq
  intro w; induction w with
  | nil => rfl
  | cons x w ih => simpa [add, FreeGroup.reduce.cons] using congrArg (fun v => add (x, v)) ih
end
abbrev Factor (A : Type) := W A × W A × Bool × ℕ
def piece {A : Type} (t : Factor A) : W A := t.1 ++ (if t.2.2.1 then t.2.1 else FreeGroup.invRev t.2.1) ++ FreeGroup.invRev t.1
def word {A : Type} (l : List (Factor A)) := l.flatMap piece
def Ok {A : Type} (v : ℕ → W A → Prop) (t : Factor A) := v t.2.2.2 t.2.1
lemma word_append {A : Type} (l m : List (Factor A)) : FreeGroup.mk (word (l++m)) = FreeGroup.mk (word l) * FreeGroup.mk (word m) := by simp [word, FreeGroup.mul_mk]
lemma mem_iff {A : Type} (R : Set (W A)) (v : ℕ → W A → Prop) (hv : ∀ r, r ∈ R ↔ ∃ k, v k r) (g : FreeGroup A) :
    g ∈ Subgroup.normalClosure (FreeGroup.mk '' R) ↔ ∃ l : List (Factor A), (∀ t ∈ l, Ok v t) ∧ FreeGroup.mk (word l) = g := by
  constructor
  · let E (x : FreeGroup A) := ∃ l : List (Factor A), (∀ t ∈ l, Ok v t) ∧ FreeGroup.mk (word l) = x
    have mul {x y} (hx : E x) (hy : E y) : E (x*y) := by
      obtain ⟨l,hl,rfl⟩ := hx; obtain ⟨m,hm,rfl⟩ := hy
      exact ⟨l++m, fun t ht => (List.mem_append.mp ht).elim (hl t) (hm t), word_append _ _⟩
    have one : E 1 := ⟨[], by simp, rfl⟩
    intro h
    refine (Subgroup.closure_induction (p := fun x _ => E x ∧ E x⁻¹) ?_ (by simpa using And.intro one one) ?_ ?_ h).1
    · intro x hx
      obtain ⟨_,⟨r,hr,rfl⟩,hh⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨k,hk⟩ := (hv r).mp hr
      obtain ⟨u,rfl⟩ := isConj_iff.mp hh
      obtain ⟨w,rfl⟩ := exists_mk u
      constructor
      · exact ⟨[(w,r,true,k)], by simpa [Ok] using hk, by simp [word, piece, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_assoc]⟩
      · exact ⟨[(w,r,false,k)], by simpa [Ok] using hk, by simp [word, piece, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_assoc]⟩
    · rintro x y _ _ ⟨hx,ix⟩ ⟨hy,iy⟩; exact ⟨mul hx hy, by simpa using mul iy ix⟩
    · rintro x _ ⟨hx,ix⟩; exact ⟨ix, by simpa using hx⟩
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact Subgroup.one_mem _
    | cons t l ih =>
      rw [show word (t::l) = piece t ++ word l from rfl, ← FreeGroup.mul_mk]
      apply Subgroup.mul_mem _ _ (ih (fun u hu => hl u (by simp [hu])))
      let N := Subgroup.normalClosure (FreeGroup.mk '' R)
      have hr : FreeGroup.mk t.2.1 ∈ N := Subgroup.subset_normalClosure ⟨t.2.1, (hv _).2 ⟨_, hl t (by simp)⟩, rfl⟩
      unfold piece
      simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
      split
      · exact (inferInstance : N.Normal).conj_mem _ hr _
      · exact (inferInstance : N.Normal).conj_mem _ (N.inv_mem hr) _
lemma prec_word {A : Type} [Primcodable A] : Primrec (word (A := A)) := by
  have hp : Primrec (piece (A := A)) := by
    apply Primrec.list_append.comp _ (prec_inv.comp Primrec.fst)
    apply Primrec.list_append.comp Primrec.fst
    apply Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const true)) (Primrec.fst.comp Primrec.snd) (prec_inv.comp (Primrec.fst.comp Primrec.snd))
  exact Primrec.list_flatMap Primrec.id (hp.comp Primrec.snd).to₂
lemma word_problem {A : Type} [Primcodable A] (R : Set (W A)) (hR : REPred (· ∈ R)) : REPred (fun w => PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) := by
  classical
  obtain ⟨v,hv,hm⟩ := stage hR
  let test (p : W A × List (Factor A)) := (∀ t ∈ p.2, Ok v t) ∧ FreeGroup.reduce (word p.2) = FreeGroup.reduce p.1
  have pr : PrimrecPred test := by
    refine PrimrecPred.and ?_ (Primrec.eq.comp (prec_reduce.comp (prec_word.comp Primrec.snd)) (prec_reduce.comp Primrec.fst))
    have hr : PrimrecRel (fun (t : Factor A) (_ : Unit) => Ok v t) := hv.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    exact hr.forall_mem_list.comp Primrec.snd (Primrec.const ())
  apply (projection pr.computablePred.to_re).of_eq
  intro w
  rw [PresentedGroup.mk_eq_one_iff, mem_iff R v hm]
  simp only [test, ← FreeGroup.toWord_mk, FreeGroup.toWord_inj]
lemma relEncode {A : Type} [Primcodable A] (R : Set (W A)) (h : REPred (· ∈ Encodable.encode '' R)) : REPred (· ∈ R) := (pre h Primrec.encode).of_eq (by simp)
lemma prep {A : Type} [Primcodable A] {H : Type*} [Group H] (h : HasRecursivePresentation H A) : ∃ π : FreeGroup A →* H, Function.Surjective π ∧ REPred (fun w => π (FreeGroup.mk w) = 1) := by
  obtain ⟨R,hr,⟨e⟩⟩ := h
  let π := e.toMonoidHom.comp (PresentedGroup.mk (FreeGroup.mk '' R))
  exact ⟨π,e.surjective.comp (QuotientGroup.mk'_surjective _), (word_problem _ (relEncode R hr)).of_eq (by simp [π])⟩

def shift {H : Type*} [Group H] (t x : H) (n : ℕ) := t^n*x*(t^n)⁻¹
@[simp] lemma map_shift {H J : Type*} [Group H] [Group J] (p : H →* J) (t x : H) (n : ℕ) : p (shift t x n) = shift (p t) (p x) n := by simp [shift]
def up {H : Type*} [Group H] (f : Fin 5 → H) (u : H) (j : Fin 5) := if j=3 then f j * u else f j
def Occurs {H : Type*} [Group H] (f : Fin 5 → H) (n : ℕ) := ∃ c : H, ∀ j, MulAut.conj c (f j) = up f (shift (f 0) (f 1) n) j
def wpow {A : Type} (w : W A) (n : ℕ) := (List.replicate n w).flatten
def shifted {A : Type} (t x : W A) (n : ℕ) := wpow t n ++ x ++ FreeGroup.invRev (wpow t n)
lemma shift_mk {A : Type} (t x : W A) (n : ℕ) : FreeGroup.mk (shifted t x n) = shift (FreeGroup.mk t) (FreeGroup.mk x) n := by simp [shifted,shift,wpow,FreeGroup.pow_mk,FreeGroup.mul_mk,FreeGroup.inv_mk]
lemma prec_wp {A : Type} [Primcodable A] (w : W A) : Primrec (wpow w) := by
  have hr := @Primrec.list_map ℕ ℕ (W A) _ _ _ List.range (fun _ _ => w) Primrec.list_range (Primrec₂.const w)
  exact (Primrec.list_flatten.comp hr).of_eq (fun n => by simp [wpow])
lemma prec_shifted {A : Type} [Primcodable A] (t x : W A) : Primrec (shifted t x) := Primrec.list_append.comp (Primrec.list_append.comp (prec_wp t) (Primrec.const x)) (prec_inv.comp (prec_wp t))
lemma occurs_re {A : Type} [Primcodable A] {H : Type*} [Group H] (f : Fin 5 → H) (h : HasRecursivePresentation H A) : REPred (Occurs f) := by
  obtain ⟨π,hπ,hr⟩ := prep h
  have surj : Function.Surjective (fun w => π (FreeGroup.mk w)) := hπ.comp exists_mk
  choose u hu using fun j => surj (f j)
  let v (j : Fin 5) (n : ℕ) := if j=3 then u j ++ shifted (u 0) (u 1) n else u j
  have hv (j) : Primrec (v j) := by
    by_cases e : j=3
    · simpa [v,e] using (Primrec.list_append.comp (Primrec.const (u j)) (prec_shifted (u 0) (u 1)))
    · simpa [v,e] using (Primrec.const (α := ℕ) (u j))
  have he (j n) : π (FreeGroup.mk (v j n)) = up f (shift (f 0) (f 1) n) j := by
    by_cases e : j=3 <;> simp only [v,up,e,if_true,if_false,← FreeGroup.mul_mk, shift_mk, map_shift, hu, map_mul]
  have htest (j : Fin 5) : REPred fun t : ℕ × W A => π (FreeGroup.mk t.2) * f j = up f (shift (f 0) (f 1) t.1) j * π (FreeGroup.mk t.2) := by
    let w (t : ℕ × W A) := (t.2 ++ u j) ++ FreeGroup.invRev (v j t.1 ++ t.2)
    have hw : Primrec w := Primrec.list_append.comp (Primrec.list_append.comp Primrec.snd (Primrec.const _)) (prec_inv.comp (Primrec.list_append.comp ((hv j).comp Primrec.fst) Primrec.snd))
    apply (pre hr hw).of_eq
    intro t
    simp only [w, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv, hu, he, mul_inv_eq_one]
  apply (projection (finite_all htest)).of_eq
  intro n
  constructor
  · rintro ⟨w,hw⟩; refine ⟨π (FreeGroup.mk w), fun j => ?_⟩
    simpa [MulAut.conj_apply, mul_assoc] using congrArg (fun a => a * (π (FreeGroup.mk w))⁻¹) (hw j)
  · rintro ⟨c,hc⟩; obtain ⟨w,rfl⟩ := surj c
    refine ⟨w, fun j => ?_⟩
    simpa [MulAut.conj_apply, mul_assoc] using congrArg (fun a => a * π (FreeGroup.mk w)) (hc j)

def K : Set ℕ := {n | ((Denumerable.ofNat Code n).eval 0).Dom}
lemma hK : REPred (· ∈ K) := by exact pre (f := Denumerable.ofNat Code) (ComputablePred.halting_problem_re 0) (Primrec.ofNat _)
lemma hK' : ¬ REPred (· ∉ K) := by intro h; exact ComputablePred.halting_problem_not_re 0 ((pre h Primrec.encode).of_eq (by simp [K]))
def letter (i : Fin 5) : W (Fin 5) := [(i,true)]
def comm {A : Type} (x y : W A) : W A := x ++ y ++ FreeGroup.invRev x ++ FreeGroup.invRev y
def rel (s : Set ℕ) : Set (W (Fin 5)) := {w | (∃ n m : ℕ, n ≠ m ∧ w = comm (shifted (letter 0) (letter 1) n) (shifted (letter 0) (letter 2) m)) ∨ (∃ n ∈ s, w = comm (letter 3) (shifted (letter 0) (letter 2) n))}
lemma rel_re : REPred (· ∈ rel K) := by
  have pc : Primrec₂ (comm (A := Fin 5)) := Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst Primrec.snd) (prec_inv.comp Primrec.fst)) (prec_inv.comp Primrec.snd)
  have h1 := @image (ℕ × ℕ) (W (Fin 5)) _ _ _ {p | p.1 ≠ p.2} _ ((Primrec.eq.comp Primrec.fst Primrec.snd).not.computablePred.to_re) (pc.comp ((prec_shifted (letter 0) (letter 1)).comp Primrec.fst) ((prec_shifted (letter 0) (letter 2)).comp Primrec.snd))
  have h2 := image hK (pc.comp (Primrec.const (letter 3)) (prec_shifted (letter 0) (letter 2)))
  apply (sup h1 h2).of_eq
  intro w
  constructor
  · rintro (⟨⟨i,j⟩,h,rfl⟩|⟨i,h,rfl⟩)
    · exact Or.inl ⟨i,j,h,rfl⟩
    · exact Or.inr ⟨i,h,rfl⟩
  · rintro (⟨i,j,h,rfl⟩|⟨i,h,rfl⟩)
    · exact Or.inl ⟨(i,j),h,rfl⟩
    · exact Or.inr ⟨i,h,rfl⟩
abbrev P (s : Set ℕ) := PresentedGroup (FreeGroup.mk '' rel s)
def X {s : Set ℕ} (i : Fin 5) : P s := PresentedGroup.of i
def Valid {H : Type*} [Group H] (s : Set ℕ) (f : Fin 5 → H) := (∀ n m : ℕ, n ≠ m → Commute (shift (f 0) (f 1) n) (shift (f 0) (f 2) m)) ∧ (∀ n ∈ s, Commute (f 3) (shift (f 0) (f 2) n))
lemma comm_mk {A : Type} (x y : W A) : FreeGroup.mk (comm x y) = FreeGroup.mk x * FreeGroup.mk y * (FreeGroup.mk x)⁻¹ * (FreeGroup.mk y)⁻¹ := by simp [comm, FreeGroup.inv_mk, FreeGroup.mul_mk]
lemma comm_one {H : Type*} [Group H] (x y : H) : x * y * x⁻¹ * y⁻¹ = 1 ↔ Commute x y := by
  change _ ↔ x*y=y*x
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
lemma lift_valid {H : Type*} [Group H] (s : Set ℕ) (f : Fin 5 → H) : (∀ r ∈ FreeGroup.mk '' rel s, FreeGroup.lift f r = 1) ↔ Valid s f := by
  have hgen (i : Fin 5) : FreeGroup.lift f (FreeGroup.mk (letter i)) = f i := FreeGroup.lift_apply_of
  constructor
  · intro h
    constructor
    · intro n m ne
      have := h _ ⟨_, Or.inl ⟨n,m,ne,rfl⟩,rfl⟩
      simpa only [comm_mk, shift_mk, map_mul, map_inv, map_shift, hgen, comm_one] using this
    · intro n hn
      have := h _ ⟨_, Or.inr ⟨n,hn,rfl⟩,rfl⟩
      simpa only [comm_mk, shift_mk, map_mul, map_inv, map_shift, hgen, comm_one] using this
  · rintro h _ ⟨_, (⟨n,m,hn,rfl⟩ | ⟨n,hn,rfl⟩), rfl⟩ <;> simp only [comm_mk, shift_mk, map_mul, map_inv, map_shift, hgen, comm_one]
    · apply h.1 _ _ hn
    · apply h.2 _ hn
lemma X_valid (s : Set ℕ) : Valid s (@X s) := by
  apply (lift_valid _ _).mp
  intro r hr
  have he : FreeGroup.lift (@X s) = PresentedGroup.mk _ := FreeGroup.ext_hom _ _ fun i => FreeGroup.lift_apply_of
  rw [he]; exact PresentedGroup.one_of_mem hr
def lift {s : Set ℕ} {H : Type*} [Group H] {f : Fin 5 → H} (hf : Valid s f) : P s →* H := PresentedGroup.toGroup ((lift_valid s f).mpr hf)
@[simp] lemma lift_X {s : Set ℕ} {H : Type*} [Group H] {f : Fin 5 → H} (hf : Valid s f) (i : Fin 5) : lift hf (X i) = f i := PresentedGroup.toGroup.of _
abbrev Perm := Equiv.Perm ℤ
def trans : Perm where
  toFun z := z + 3
  invFun z := z - 3
  left_inv z := by dsimp; omega
  right_inv z := by dsimp; omega
lemma trans_apply (n : ℕ) (z : ℤ) : (trans ^ n) z = z + 3 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; change _ + (3:ℤ) = _; push_cast; ring
def perms : Fin 5 → Perm := ![trans, Equiv.swap 0 1, Equiv.swap 1 2, 1, 1]
lemma shA (n : ℕ) : shift (perms 0) (perms 1) n = Equiv.swap (3*(n:ℤ)) (3*n+1) := by
  change trans ^ n * Equiv.swap (0:ℤ) 1 * (trans^n)⁻¹ = _
  rw [← Equiv.swap_apply_apply, trans_apply, trans_apply]; congr 1 <;> ring
lemma shB (n : ℕ) : shift (perms 0) (perms 2) n = Equiv.swap (3*(n:ℤ)+1) (3*n+2) := by
  change trans ^ n * Equiv.swap (1:ℤ) 2 * (trans^n)⁻¹ = _
  rw [← Equiv.swap_apply_apply, trans_apply, trans_apply]; congr 1 <;> ring
lemma fvalid (s : Set ℕ) : Valid s perms := by
  constructor
  · intro n m ne
    rw [shA, shB]; apply Equiv.Perm.Disjoint.commute; intro z
    by_cases h1 : z = 3 * (n:ℤ) <;> by_cases h2 : z = 3*n+1
    all_goals first | left; exact Equiv.swap_apply_of_ne_of_ne h1 h2 | right; apply Equiv.swap_apply_of_ne_of_ne <;> omega
  · intro n _; exact Commute.one_left _
lemma fbad (n : ℕ) : ¬ Commute (shift (perms 0) (perms 1) n) (shift (perms 0) (perms 2) n) := by
  rw [shA, shB]; intro h
  let x : ℤ := 3*n
  have eq := DFunLike.congr_fun h.eq x
  have hfix : Equiv.swap (x+1) (x+2) x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  change Equiv.swap x (x+1) (Equiv.swap (x+1) (x+2) x) = Equiv.swap (x+1) (x+2) (Equiv.swap x (x+1) x) at eq
  rw [hfix, Equiv.swap_apply_left, Equiv.swap_apply_left] at eq; omega
lemma X_bad (s : Set ℕ) (n : ℕ) : ¬Commute (shift (@X s 0) (X 1) n) (shift (X 0) (X 2) n) := by
  intro h; exact fbad n (by simpa only [map_shift, lift_X] using h.map (lift (fvalid s)))
lemma upvalid {H : Type*} [Group H] {s : Set ℕ} {f : Fin 5 → H} (hf : Valid s f) (u : H) (hu : ∀ m ∈ s, Commute u (shift (f 0) (f 2) m)) : Valid s (up f u) := by
  constructor
  · exact hf.1
  · intro m hm; simpa [up] using (hf.2 m hm).mul_left (hu m hm)
lemma realizes (s : Set ℕ) {n : ℕ} (hn : n ∉ s) : ∃ a : MulAut (P s), ∀ j, a (X j) = up (@X s) (shift (X 0) (X 1) n) j := by
  let f := @X s
  have hf := X_valid s
  let z := shift (f 0) (f 1) n
  have hz (m) (hm : m ∈ s) : Commute z (shift (f 0) (f 2) m) := hf.1 n m (fun eq => hn (eq ▸ hm))
  let a := lift (upvalid hf z hz)
  let b := lift (upvalid hf z⁻¹ (fun m hm => (hz m hm).inv_left))
  have ha (j) : a (f j) = up f z j := lift_X _ _
  have hb (j) : b (f j) = up f z⁻¹ j := lift_X _ _
  have haz : a z = z := by simp only [z,map_shift,ha]; rfl
  have hbz : b z = z := by simp only [z,map_shift,hb]; rfl
  refine ⟨MonoidHom.toMulEquiv a b (PresentedGroup.ext ?_) (PresentedGroup.ext ?_), ha⟩
  · intro j; change b (a (f j)) = f j
    by_cases e : j = 3 <;> simp [ha, hb, up, e, hbz, mul_assoc]
  · intro j; change a (b (f j)) = f j
    by_cases e : j = 3 <;> simp [ha, hb, up, e, haz, mul_assoc]
lemma occur_iff {Q : Type*} [Group Q] (s : Set ℕ) (p : P s →* Q) (hp : Function.Injective p) (hreal : ∀ a : MulAut (P s), ∃ c : Q, ∀ h : P s, c * p h = p (a h) * c) (n : ℕ) : Occurs (p ∘ @X s) n ↔ n ∉ s := by
  let f := @X s
  constructor
  · rintro ⟨c,hc⟩ hn
    let a := (MulAut.conj c).toMonoidHom.comp p
    have ea (i : Fin 5) : a (f i) = up (p ∘ f) (shift (p (f 0)) (p (f 1)) n) i := hc i
    let t := shift (f 0) (f 1) n
    let b := shift (f 0) (f 2) n
    have hb : a b = p b := by simp [b,ea,up]
    have e3 : a (f 3) = p (f 3) * p t := by simp [ea, up, t]
    have hf : Valid s f := X_valid s
    have h : Commute (a (f 3)) (a b) := (hf.2 n hn).map a
    rw [hb,e3] at h
    have hh := ((hf.2 n hn).map p).inv_left.mul_left h
    have he : p (t*b) = p (b*t) := by simpa [b,mul_assoc] using hh.eq
    exact X_bad s n (hp he)
  · intro hn
    obtain ⟨a, ha⟩ := realizes s hn
    obtain ⟨c,hc⟩ := hreal a
    refine ⟨c, fun j => ?_⟩
    have h := congrArg (fun x => x * c⁻¹) (hc (X j))
    rw [ha] at h
    by_cases e : j = 3 <;> simpa [Function.comp_def, MulAut.conj_apply, up, e, mul_assoc] using h

section
variable {H : Type*} [Group H]
abbrev Plus (H : Type*) [Group H] := Monoid.Coprod H (FreeGroup Unit)
def inc : H →* Plus H := Monoid.Coprod.inl
def z : Plus H := Monoid.Coprod.inr (FreeGroup.of ())
lemma plus_ext {J : Type*} [Group J] {f g : Plus H →* J} (h : ∀ x, f (inc x) = g (inc x)) (hz : f z = g z) : f = g := by
  apply Monoid.Coprod.hom_ext
  · exact MonoidHom.ext h
  · apply FreeGroup.ext_hom; rintro ⟨⟩; exact hz

def slide (h : H) : Plus H →* Plus H := Monoid.Coprod.lift inc (FreeGroup.lift fun _ => z * inc h)
@[simp] lemma slide_inc (h x : H) : slide h (inc x) = inc x := by simp [slide, inc]
@[simp] lemma slide_z (h : H) : slide h z = z * inc h := by simp [slide, z]
lemma slide_comp (g h : H) : (slide g).comp (slide h) = slide (g*h) := by apply plus_ext <;> simp [mul_assoc]
lemma slide_one : slide (1 : H) = MonoidHom.id _ := by apply plus_ext <;> simp
def slideAut (h : H) : MulAut (Plus H) := MonoidHom.toMulEquiv (slide h) (slide h⁻¹) (by rw [slide_comp, inv_mul_cancel, slide_one]) (by rw [slide_comp, mul_inv_cancel, slide_one])
def project : Plus H →* H := Monoid.Coprod.lift (MonoidHom.id _) 1
lemma slide_not_inner (h : H) (k : Plus H) (e : slideAut h = MulAut.conj k) : h = 1 := by
  have he := congrArg (fun a : MulAut (Plus H) => project (a z)) e
  change project (slide h z) = project (k * z * k⁻¹) at he
  rw [slide_z] at he; simpa [project, z, inc] using he
def slides : H →* MulAut (Plus H) where
  toFun := slideAut
  map_one' := by ext x; exact DFunLike.congr_fun slide_one x
  map_mul' g h := by ext x; exact (DFunLike.congr_fun (slide_comp g h) x).symm
abbrev inn (P : Type*) [Group P] := Subgroup.normalClosure (Set.range (fun g : P => MulAut.conj g))
lemma inn_eq (P : Type*) [Group P] : inn P = (MulAut.conj : P →* MulAut P).range := by
  let J := (MulAut.conj : P →* MulAut P).range
  have h : J.Normal := by
    constructor; rintro _ ⟨y,rfl⟩ a; refine ⟨a y, ?_⟩; ext x; simp [MulAut.conj_apply, MulAut.mul_apply]
  exact Subgroup.normalClosure_eq_self J
def outSlides : H →* OuterAut (Plus H) := (QuotientGroup.mk' _).comp slides
lemma outSlides_inj : Function.Injective (outSlides : H → OuterAut (Plus H)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  change (QuotientGroup.mk' (inn (Plus H))) (slideAut x) = 1 at hx
  have hmem := (QuotientGroup.eq_one_iff _).mp hx
  rw [inn_eq] at hmem
  obtain ⟨k, hk⟩ := hmem
  exact slide_not_inner x k hk.symm
def extend (a : MulAut H) := a.coprodCongr (MulEquiv.refl (FreeGroup Unit))
@[simp] lemma extend_inc (a : MulAut H) (h : H) : extend a (inc h) = inc (a h) := by simp [extend, inc]
@[simp] lemma extend_z (a : MulAut H) : extend a z = (z : Plus H) := by simp [extend, z]
lemma extend_slides (a : MulAut H) (h : H) : extend a * slides h = slides (a h) * extend a := by
  have he : (extend a).toMonoidHom.comp (slide h) = (slide (a h)).comp (extend a).toMonoidHom := by apply plus_ext <;> simp
  ext x; exact DFunLike.congr_fun he x
lemma conj_outSlides (a : MulAut H) : ∃ c : OuterAut (Plus H), ∀ h : H, c * outSlides h = outSlides (a h) * c := by
  refine ⟨QuotientGroup.mk' _ (extend a), fun h => ?_⟩
  exact congrArg (QuotientGroup.mk' (inn (Plus H))) (extend_slides a h)
end

def imb {n : ℕ} (w : W (Fin n)) := w.map (Prod.map Fin.succ id)
lemma primImb (n : ℕ) : Primrec (@imb n) := Primrec.list_map Primrec.id (((Primrec.dom_finite (Prod.map Fin.succ id : Fin n × Bool → Fin (n+1) × Bool))).comp Primrec.snd).to₂
lemma imbeq {n : ℕ} (w : W (Fin n)) : FreeGroup.mk (imb w) = FreeGroup.map Fin.succ (FreeGroup.mk w) := by simp [imb, FreeGroup.map.mk, Prod.map_def]
lemma extra {n : ℕ} (R : Set (W (Fin n))) : Nonempty (PresentedGroup (FreeGroup.mk '' (imb '' R)) ≃* Plus (PresentedGroup (FreeGroup.mk '' R))) := by
  let S := FreeGroup.mk '' R
  let T := FreeGroup.mk '' (imb '' R)
  let H := PresentedGroup S
  let G := PresentedGroup T
  let f : Fin (n+1) → Plus H := Fin.cases z (fun i => inc (PresentedGroup.of i))
  have good : ∀ r ∈ T, FreeGroup.lift f r = 1 := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩,rfl⟩
    have he : (FreeGroup.lift f).comp (FreeGroup.map Fin.succ) = inc.comp (PresentedGroup.mk S) := by
      apply FreeGroup.ext_hom; intro i; simp [f, PresentedGroup.of]
    rw [imbeq]
    have h := DFunLike.congr_fun he (FreeGroup.mk w)
    simpa [PresentedGroup.one_of_mem (rels := S) (Set.mem_image_of_mem _ hw)] using h
  let a : G →* Plus H := PresentedGroup.toGroup good
  have ha (j) : a (PresentedGroup.of j) = f j := PresentedGroup.toGroup.of _
  have rel' : ∀ r ∈ S, FreeGroup.lift (fun i : Fin n => (PresentedGroup.of i.succ : G)) r = 1 := by
    rintro _ ⟨w,hw,rfl⟩
    have he : FreeGroup.lift (fun i : Fin n => (PresentedGroup.of i.succ : G)) = (PresentedGroup.mk T).comp (FreeGroup.map Fin.succ) := by
      apply FreeGroup.ext_hom; intro; simp [PresentedGroup.of]
    rw [he, MonoidHom.comp_apply, ← imbeq]; exact PresentedGroup.one_of_mem ⟨_, ⟨w,hw,rfl⟩,rfl⟩
  let d : H →* G := PresentedGroup.toGroup rel'
  let b : Plus H →* G := Monoid.Coprod.lift d (FreeGroup.lift fun _ => PresentedGroup.of 0)
  have hd (i) : d (PresentedGroup.of i) = PresentedGroup.of i.succ := PresentedGroup.toGroup.of _
  have hb (x : H) : b (inc x) = d x := by simp [b,inc]
  have hz : b z = PresentedGroup.of 0 := by simp [b,z]
  refine ⟨MonoidHom.toMulEquiv a b ?_ ?_⟩
  · apply PresentedGroup.ext; intro j
    induction j using Fin.cases with
    | zero => exact (congrArg b (ha 0)).trans hz
    | succ i => exact (congrArg b (ha i.succ)).trans ((hb _).trans (hd _))
  · apply plus_ext
    · have he : a.comp d = inc := by apply PresentedGroup.ext; intro i; rw [MonoidHom.comp_apply, hd, ha]; rfl
      exact fun x => (congrArg a (hb x)).trans (DFunLike.congr_fun he x)
    · exact (congrArg a hz).trans (ha 0)
lemma outEq {H J : Type*} [Group H] [Group J] (e : H ≃* J) : Nonempty (OuterAut H ≃* OuterAut J) := by
  refine ⟨QuotientGroup.congr (inn H) (inn J) (MulAut.congr e) ?_⟩
  rw [inn_eq, inn_eq]
  have step (h : H) : (MulAut.congr e) (MulAut.conj h) = MulAut.conj (e h) := by ext x; simp [MulAut.congr_apply, MulAut.conj_apply]
  ext a
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩; exact ⟨e h,(step h).symm⟩
  · rintro ⟨h,rfl⟩; obtain ⟨y,rfl⟩ := e.surjective h; exact ⟨MulAut.conj y,⟨y,rfl⟩,step y⟩
lemma transfer {H J : Type*} [Group H] [Group J] {A : Type} [Encodable A] (e : H ≃* J) : HasRecursivePresentation H A → HasRecursivePresentation J A := by
  rintro ⟨R,hr,⟨p⟩⟩; exact ⟨R,hr,⟨p.trans e⟩⟩
universe u
lemma small (hyp : ∀ (G : Type u) [Group G], (∃ n, HasRecursivePresentation G (Fin n)) → (∃ n, HasRecursivePresentation (OuterAut G) (Fin n)) ∨ HasRecursivePresentation (OuterAut G) ℕ) (G : Type) [Group G] (h : ∃ n, HasRecursivePresentation G (Fin n)) : (∃ n, HasRecursivePresentation (OuterAut G) (Fin n)) ∨ HasRecursivePresentation (OuterAut G) ℕ := by
  obtain ⟨n,hn⟩ := h
  let e : ULift.{u} G ≃* G := MulEquiv.ulift
  obtain ⟨t⟩ := outEq e
  rcases hyp (ULift.{u} G) ⟨n,transfer e.symm hn⟩ with ⟨m,hm⟩|hr
  · exact Or.inl ⟨m,transfer t hm⟩
  · exact Or.inr (transfer t hr)
end OrbitConstruction
open OrbitConstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126392.main) := by
  intro hyp
  have pres : HasRecursivePresentation (Plus (P K)) (Fin 6) := ⟨imb '' rel K, image (image rel_re (primImb 5)) Primrec.encode, extra (rel K)⟩
  have h := small hyp (Plus (P K)) ⟨6,pres⟩
  let p : P K →* OuterAut (Plus (P K)) := outSlides
  have hr : REPred (Occurs (p ∘ @X K)) := by
    rcases h with ⟨m,hm⟩|hm
    · exact occurs_re _ hm
    · exact occurs_re _ hm
  exact hK' (hr.of_eq (occur_iff K p outSlides_inj conj_outSlides))