import OMAStatements.S_mo_455911

namespace OMA
open S_mo_455911
abbrev ggen : Fin 3 → G47 := PresentedGroup.of
lemma ggen_sq (i : Fin 3) : ggen i * ggen i = 1 := by
  unfold ggen PresentedGroup.of; rw [← map_mul, ← pow_two]; apply PresentedGroup.one_of_mem; fin_cases i <;> simp [S_mo_455911.rels,a,b,c]
lemma gen_ind (P : G47 → Prop) (h1 : P 1) (h : ∀ i x, P x → P (ggen i * x)) (x : G47) : P x := by
  let S : Subgroup G47 := {carrier := {y | ∀ x, P x ↔ P (y*x)}, one_mem' := by simp, mul_mem' := by intro a b ha hb x; exact (hb x).trans (by simpa [mul_assoc] using ha (b*x)), inv_mem' := by intro a ha x; simpa [mul_assoc] using (ha (a⁻¹*x)).symm}
  have hx := PresentedGroup.generated_by S_mo_455911.rels S (by intro i y; exact ⟨h i y,fun hy => by simpa [← mul_assoc,ggen_sq] using h i _ hy⟩) x
  simpa using (hx 1).mp h1
lemma grels {B : Type*} [Group B] (g : G47 →* B) : (∀ i, g (ggen i) ^ 2 = 1) ∧ (g (ggen 0) * g (ggen 1))^4 = 1 ∧ (g (ggen 1) * g (ggen 2))^4 = 1 ∧ (g (ggen 2) * g (ggen 0))^4=1 ∧ (g (ggen 0)*g (ggen 2)*g (ggen 1)*g (ggen 2))^7=1 ∧ (g (ggen 1)*g (ggen 0)*g (ggen 2)*g (ggen 0))^7=1 := by
  have eq (x : FreeGroup (Fin 3)) (hx : x ∈ S_mo_455911.rels) : g (PresentedGroup.mk S_mo_455911.rels x) = 1 := by simp [PresentedGroup.one_of_mem hx]
  constructor
  · intro i; fin_cases i <;> unfold ggen PresentedGroup.of <;> simp only [← map_pow] <;> apply eq <;> simp [S_mo_455911.rels,a,b,c]
  all_goals repeat' constructor
  all_goals unfold ggen PresentedGroup.of; simp only [← map_pow, ← map_mul]; apply eq; simp [S_mo_455911.rels,a,b,c]
lemma sign_constant (f : G47 →* ℤˣ) : ∀ i, f (ggen i) = f (ggen 0) := by
  obtain ⟨_,_,_,_,h,h'⟩ := grels f
  rcases Int.units_eq_one_or (f (ggen 0)) with e|e <;> rcases Int.units_eq_one_or (f (ggen 1)) with e'|e' <;> rcases Int.units_eq_one_or (f (ggen 2)) with e''|e'' <;> simp_all <;> intro i <;> fin_cases i <;> first | assumption | exact False.elim ((by decide : (-1:ℤˣ)^7 ≠ 1) (by assumption))
lemma mark_eq {ι : Type*} {M : CoxeterMatrix ι} (cs : CoxeterSystem M G47) (mark : ι → ℤˣ) (hm : M.IsLiftable mark) (i j : ι) : mark i = mark j := by
  let u := cs.lift ⟨mark,hm⟩
  let f : ι → ℤˣ := fun _ => -1
  have hf : M.IsLiftable f := by intro k l; simp [f]
  let s := cs.lift ⟨f,hf⟩
  have H (g : G47 →* ℤˣ) (e : g (ggen 0)=1) : g=1 := PresentedGroup.ext fun k => (sign_constant g k).trans e
  have sn : s (ggen 0) = -1 := by
    rcases Int.units_eq_one_or (s (ggen 0)) with h|h
    · have := DFunLike.congr_fun (H s h) (cs.simple i)
      change cs.lift ⟨f,hf⟩ (cs.simple i) = 1 at this
      rw [cs.lift_apply_simple hf] at this
      exact False.elim ((by decide : (-1:ℤˣ) ≠ 1) this)
    · exact h
  rcases Int.units_eq_one_or (u (ggen 0)) with h|h
  · have hi (k : ι) : mark k = 1 := by simpa [u] using DFunLike.congr_fun (H u h) (cs.simple k)
    exact (hi i).trans (hi j).symm
  · have he : u=s := PresentedGroup.ext fun k => (sign_constant u k).trans (h.trans (sn.symm.trans (sign_constant s k).symm))
    have hi (k : ι) : mark k = -1 := by
      have := DFunLike.congr_fun he (cs.simple k)
      change cs.lift ⟨mark,hm⟩ (cs.simple k) = cs.lift ⟨f,hf⟩ (cs.simple k) at this
      simpa only [cs.lift_apply_simple] using this
    exact (hi i).trans (hi j).symm
lemma n4 {B : Type*} [Monoid B] (f : G47 →* B) (hf : ∀ x : B, x^4=1 → x^2=1) (x : G47) : f x = 1 ∨ f x = f (ggen 0) := by
  let g := f.toHomUnits
  obtain ⟨hs,h01,h12,h20,h7,h7'⟩ := grels g
  have ci {x y : Bˣ} (hx : x^2=1) (hy : y^2=1) (h : (x*y)^4=1) : Commute x y := by
    have hi (a : Bˣ) (e : a^2=1) : a⁻¹=a := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using e)
    have hh : (x*y)^2=1 := Units.ext (hf _ (congrArg Units.val h))
    simpa [mul_inv_rev,hi x hx,hi y hy,Commute,SemiconjBy,eq_comm] using hi (x*y) hh
  have e01 := ci (hs 0) (hs 1) h01
  have e12 := ci (hs 1) (hs 2) h12
  have e20 := ci (hs 2) (hs 0) h20
  have sim {x y z : Bˣ} (hyz : Commute y z) (hz : z^2=1) (hxy : Commute x y) (hx : x^2=1) (hy : y^2=1) (h : (x*z*y*z)^7=1) : x=y := by
    rw [mul_assoc x z y, ← hyz.eq, ← mul_assoc, mul_assoc (x*y), ← pow_two, hz, mul_one] at h
    have h2 := hxy.mul_pow 2
    rw [hx,hy,one_mul] at h2
    rw [show (7:ℕ)=2*3+1 by decide,pow_add,pow_mul,h2,one_pow,one_mul,pow_one] at h
    exact mul_right_cancel (h.trans (show y*y=1 by simpa only [← pow_two] using hy).symm)
  have h := sim e12 (hs 2) e01 (hs 0) (hs 1) h7
  have h' := sim e20 (hs 0) e12 (hs 1) (hs 2) h7'
  have same (i : Fin 3) : f (ggen i) = f (ggen 0) := by
    fin_cases i
    · rfl
    · exact congrArg Units.val h.symm
    · exact congrArg Units.val (h.trans h').symm
  refine gen_ind (fun y => f y = 1 ∨ f y = f (ggen 0)) (Or.inl (map_one f)) ?_ x
  intro i y hy; rw [map_mul,same]; rcases hy with e|e <;> rw [e]
  · simp
  · exact Or.inl (by rw [← map_mul,ggen_sq,map_one])

abbrev R := ZMod 7
abbrev V := R × R × R
structure Mat where
  r : V × V × V
  deriving DecidableEq

def dot (a b : V) : R := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def cols (m : Mat) : V × V × V := ((m.r.1.1,m.r.2.1.1,m.r.2.2.1),(m.r.1.2.1,m.r.2.1.2.1,m.r.2.2.2.1),(m.r.1.2.2,m.r.2.1.2.2,m.r.2.2.2.2))
def rm (v : V) (c : V × V × V) : V := (dot v c.1,dot v c.2.1,dot v c.2.2)
def mm (m n : Mat) : Mat := let t := cols n; ⟨rm m.r.1 t,rm m.r.2.1 t,rm m.r.2.2 t⟩
def mi : Mat := ⟨(1,0,0),(0,1,0),(0,0,1)⟩
instance : Monoid Mat where
  one := mi
  mul := mm
  mul_assoc a b c := by change mm (mm a b) c = mm a (mm b c); simp [mm,rm,cols,dot]; and_intros <;> ring
  one_mul a := by cases a; change mm mi _ = _; simp [mm,rm,cols,dot,mi]
  mul_one a := by cases a; change mm _ mi = _; simp [mm,rm,cols,dot,mi]
def mv (m : Mat) (x : V) := rm x m.r
def dv (v : V) (m : Mat) := v - mv m v
lemma mv_mul (a b : Mat) (x : V) : mv (a*b) x = mv a (mv b x) := by change mv (mm a b) x = _; simp [mv,mm,rm,cols,dot]; and_intros <;> ring
lemma mv_one (v : V) : mv 1 v = v := by change mv mi v = v; simp [mv,mi,rm,dot]
lemma mv_lin (a : Mat) (v w : V) (k l : R) : mv a (k • v + l • w) = k • mv a v + l • mv a w := by apply Prod.ext <;> (try apply Prod.ext) <;> simp [mv,rm,dot] <;> ring
lemma dv_lin (a : Mat) (v w : V) (k l : R) : dv (k • v + l • w) a = k • dv v a + l • dv w a := by unfold dv; rw [mv_lin]; module

def bs : Fin 3 → Mat := ![⟨(6,3,3),(0,1,0),(0,0,1)⟩,⟨(1,0,0),(3,6,3),(0,0,1)⟩,⟨(1,0,0),(0,1,0),(3,3,6)⟩]
abbrev P := R × R × R × R
def orig : Fin 3 → P := ![(1,0,0,6),(2,1,4,5),(2,2,2,5)]
def pm (x y : P) : P := (x.1*y.1+x.2.1*y.2.2.1,x.1*y.2.1+x.2.1*y.2.2.2,x.2.2.1*y.1+x.2.2.2*y.2.2.1,x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
def det (x : P) : R := x.1*x.2.2.2-x.2.1*x.2.2.1
def adj (x : P) : P := (x.2.2.2,-x.2.1,-x.2.2.1,x.1)
def coords (x : P) : V := let z := (4*x.2.1-x.2.2.1)*6; let y := x.2.1-2*z; (x.1-2*y-2*z,y,z)
def act (x : P) : Mat :=
  let f (i : Fin 3) := let w := coords (pm (pm x (orig i)) (adj x)); let k := (det x)^2; (k*w.1,k*w.2.1,k*w.2.2)
  ⟨cols ⟨f 0,f 1,f 2⟩⟩
abbrev T := Fin 4 × Fin 7
def rootP (t : T) : P := let x : R := t.2; if t.1=0 then (1,0,x,-1) else (x,1,(![0,1,2,4] t.1) - x*x,-x)
def rt (t : T) := act (rootP t)
def d3 (m : Mat) := dot m.r.1 (m.r.2.1.2.1*m.r.2.2.2.2-m.r.2.1.2.2*m.r.2.2.2.1,m.r.2.1.2.2*m.r.2.2.1-m.r.2.1.1*m.r.2.2.2.2,m.r.2.1.1*m.r.2.2.2.1-m.r.2.1.2.1*m.r.2.2.1)
set_option maxHeartbeats 2000000 in
def dh : Mat →* R := ⟨⟨d3,by decide⟩,by intro a b; change d3 (mm a b) = _; simp [d3,mm,cols,rm,dot]; ring⟩
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma classify : ∀ p, act p * act p = 1 → d3 (act p) ≠ 1 → ∃ t : T, rt t = act p := by decide

def lab (t u : T) : Nat := let m := rt t * rt u; let n := m*m; if m=1 then 1 else if n=1 then 2 else if n*m = 1 then 3 else if n*n = 1 then 4 else 7
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma exact_lab : ∀ t u, (rt t * rt u) ^ (lab t u) = 1 ∧ ∀ n : Fin (lab t u), n.val ≠ 0 → (rt t * rt u) ^ n.val ≠ 1 := by decide
lemma orderlab (t u : T) : lab t u = orderOf (rt t * rt u) := by
  have pos : ∀ t u, 0 < lab t u := by decide
  exact ((orderOf_eq_iff (pos t u)).2 ⟨(exact_lab t u).1,fun n hn h0 => (exact_lab t u).2 ⟨n,hn⟩ h0.ne'⟩).symm
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma affine_move : ∀ t, (∃ v, dv v (rt t) = coords (rootP t)) ∧ ∀ u, t ≠ u → ∃ v : V, dv v (rt t) = coords (rootP t) ∧ dv v (rt u) = 0 := by decide
lemma bs_sq (i : Fin 3) : bs i * bs i = 1 := by revert i; decide
def ru (i : Fin 3) : Matˣ := ⟨_,_,bs_sq i,bs_sq i⟩
lemma ru_rel : ∀ r ∈ S_mo_455911.rels, FreeGroup.lift ru r = 1 := by
  intro r hr; simp only [S_mo_455911.rels,a,b,c,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h <;> subst r <;> simp only [map_pow,map_mul,FreeGroup.lift_apply_of] <;> apply Units.ext <;> decide
def q := (Units.coeHom Mat).comp (PresentedGroup.toGroup ru_rel)
lemma qgen (i : Fin 3) : q (ggen i) = bs i := by simp [q,ggen,ru]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma actgen : ∀ i p, bs i * act p = act (pm (orig i) p) := by decide
lemma q_act (x : G47) : ∃ p, q x = act p := by
  apply gen_ind _ _ _ x
  · exact ⟨(1,0,0,1), by rw [map_one]; decide⟩
  · rintro i y ⟨p,hp⟩; exact ⟨_,by rw [map_mul,qgen,hp,actgen]⟩
lemma simple_rt {ι : Type*} {M : CoxeterMatrix ι} (cs : CoxeterSystem M G47) (i : ι) : ∃ t, q (cs.simple i) = rt t := by
  let d := dh.comp q
  let f : ι → ℤˣ := fun j => if d (cs.simple j) = 1 then 1 else -1
  have hsq (j : ι) : d (cs.simple j) = 1 ∨ d (cs.simple j) = -1 := by
    apply (show ∀ x : R, x^2=1 → x=1 ∨ x = -1 by decide); rw [← map_pow,cs.simple_sq,map_one]
  have ne : (-1:R) ≠ 1 := by decide
  have lift : M.IsLiftable f := by
    intro j k; have h := congrArg d (cs.simple_mul_simple_pow j k)
    simp only [map_pow,map_mul,map_one] at h
    rcases hsq j with hj|hj <;> rcases hsq k with hk|hk <;> simp [f,hj,hk,ne] at *
    all_goals by_contra hh; have ho : Odd (M j k) := Nat.not_even_iff_odd.mp (fun he => hh he.neg_one_pow); rw [ho.neg_one_pow] at h; contradiction
  have odd : d (cs.simple i) ≠ 1 := by
    intro hh
    have h1 (j : ι) : d (cs.simple j) = 1 := by by_contra h; have e := mark_eq cs f lift i j; simp [f,hh,h] at e
    have all1 := cs.simple_induction (p := fun x => d x = 1) (ggen 0) h1 (map_one _) (by intro a b ha hb; simp [ha,hb])
    change dh (q (ggen 0)) = 1 at all1; rw [qgen] at all1; exact (by decide : dh (bs 0) ≠ 1) all1
  obtain ⟨p,hp⟩ := q_act (cs.simple i)
  obtain ⟨t,ht⟩ := classify p (by rw [← hp,← map_mul,cs.simple_mul_simple_self,map_one]) (by rw [← hp]; exact odd)
  exact ⟨t,hp.trans ht.symm⟩

structure AM where
  mat : Mat
  tr : V
lemma AM.ext {a b : AM} (h : a.mat=b.mat) (k : a.tr=b.tr) : a=b := by cases a; cases b; simp_all
lemma mv_add (a : Mat) (v w : V) : mv a (v+w) = mv a v + mv a w := by simpa using mv_lin a v w 1 1
lemma mv_zero (a : Mat) : mv a 0 = 0 := by simpa using mv_lin a 0 0 0 0
instance : Monoid AM where
  one := ⟨1,0⟩
  mul a b := ⟨a.mat*b.mat,mv a.mat b.tr+a.tr⟩
  mul_assoc a b c := AM.ext (mul_assoc ..) (by change mv (a.mat*b.mat) c.tr + (mv a.mat b.tr + a.tr) = mv a.mat (mv b.mat c.tr + b.tr) + a.tr; simp [mv_add,mv_mul,add_assoc])
  mul_one a := AM.ext (mul_one _) (by change mv a.mat 0 + a.tr = _; simp [mv_zero])
  one_mul a := AM.ext (one_mul _) (by change mv 1 a.tr + 0 = _; simp [mv_one])
def amLin : AM →* Mat := ⟨⟨AM.mat,rfl⟩,fun _ _ => rfl⟩
def off (v : V) : Mat →* AM := ⟨⟨fun m => ⟨m,dv v m⟩, AM.ext rfl (by change dv v 1 = 0; simp [dv,mv_one])⟩,fun a b => AM.ext rfl (by change dv v (a*b) = mv a (v-mv b v) + (v-mv a v); have H := mv_lin a v (mv b v) 1 (-1); rw [one_smul,neg_one_smul,← sub_eq_add_neg,one_smul,neg_one_smul,← sub_eq_add_neg] at H; rw [H,dv,mv_mul]; abel)⟩
def move (t : T) (k : R) : AM := ⟨rt t,k • coords (rootP t)⟩
lemma move_inj : ∀ t, Function.Injective (move t) := by
  have key : ∀ t (i j : R), i • coords (rootP t) = j • coords (rootP t) → i=j := by decide
  intro t i j h; exact key _ _ _ (congrArg AM.tr h)
lemma compat (t u : T) (k l : R) (hu : t=u → k=l) : ∃ v, move t k = off v (rt t) ∧ move u l = off v (rt u) := by
  by_cases he : t=u
  · subst u; have e := hu rfl; subst l; obtain ⟨v,h⟩ := (affine_move t).1
    refine ⟨k • v + (0:R) • v,?_⟩; constructor <;> refine AM.ext rfl ?_ <;> change _ = dv _ _ <;> rw [dv_lin,h,zero_smul,add_zero] <;> rfl
  · obtain ⟨v,ht,hv⟩ := (affine_move t).2 u he; obtain ⟨w,hu,hw⟩ := (affine_move u).2 t (Ne.symm he)
    refine ⟨k • v + l • w,?_,?_⟩ <;> refine AM.ext rfl ?_ <;> change _ = dv _ _ <;> simp [dv_lin,ht,hv,hu,hw,move]

def takeC (i : Fin 3) (v : V) : R := ![v.1,v.2.1,v.2.2] i
def putC (i : Fin 3) (x : R) : V := ![(x,0,0),(0,x,0),(0,0,x)] i
set_option maxRecDepth 10000 in
lemma fixedC : ∀ i v, mv (bs i) v + v = 0 → v = putC i (takeC i v) := by decide
lemma atMost {ι : Type*} {M : CoxeterMatrix ι} (cs : CoxeterSystem M G47) (t : ι → T) (ht : ∀ i, q (cs.simple i) = rt (t i)) [Fintype (Set.range t)] : Fintype.card (Set.range t) ≤ 3 := by
  classical
  by_contra! h
  let U := Set.range t
  let e : ι → U := Set.rangeFactorization t
  have onto : Function.Surjective e := Set.rangeFactorization_surjective
  let k : Fin 4 ↪ U := (Fin.castLEEmb (show 4 ≤ Fintype.card U from h)).trans (Fintype.equivFin U).symm.toEmbedding
  let idx j := (onto (k j)).choose
  have hi j : e (idx j) = k j := (onto (k j)).choose_spec
  let key (j : Fin 4) := t (idx j)
  have hinj : Function.Injective key := by intro a b hab; apply k.injective; rw [← hi,← hi]; exact Subtype.ext hab
  let u (v : Fin 4 → R) : T → R := Function.extend key v (fun _ => 0)
  have hu (v : Fin 4 → R) (j) : u v (key j) = v j := hinj.extend_apply ..
  let fn (v : Fin 4 → R) (i : ι) := move (t i) (u v (t i))
  have hl (v) : M.IsLiftable (fn v) := by
    intro i j
    obtain ⟨p,hi,hj⟩ := compat (t i) (t j) (u v (t i)) (u v (t j)) (congrArg _)
    simp only [fn,hi,hj,← map_mul,← map_pow,← ht,cs.simple_mul_simple_pow,map_one]
  let f (v : Fin 4 → R) := cs.lift ⟨fn v,hl v⟩
  have lin (v : Fin 4 → R) : amLin.comp (f v) = q := by
    apply cs.ext_simple; intro i; simp only [MonoidHom.comp_apply,f,cs.lift_apply_simple]; exact (ht i).symm
  have coord (v : Fin 4 → R) (i : Fin 3) : (f v (ggen i)).mat = bs i := (DFunLike.congr_fun (lin v) (ggen i)).trans (qgen i)
  let enc (v : Fin 4 → R) : Fin 3 → R := fun i => takeC i (f v (ggen i)).tr
  have inj : Function.Injective enc := by
    intro v w hv
    have Ht (v : Fin 4 → R) (i : Fin 3) : (f v (ggen i)).tr = putC i (enc v i) := by
      apply fixedC; rw [← coord v i]; exact congrArg AM.tr (show f v (ggen i) * f v (ggen i) = 1 by rw [← map_mul,ggen_sq,map_one])
    have H : (f v).toHomUnits = (f w).toHomUnits := by
      apply PresentedGroup.ext; intro i; apply Units.ext; apply AM.ext
      · exact (coord v i).trans (coord w i).symm
      · exact (Ht v i).trans ((congrArg (putC i) (congrFun hv i)).trans (Ht w i).symm)
    funext j; rw [← hu v j,← hu w j]; apply move_inj
    have := congrArg Units.val (DFunLike.congr_fun H (cs.simple (idx j))); simpa [f,fn,key] using this
  have := Fintype.card_le_of_injective _ inj
  simp at this

abbrev F := BitVec 3
def plus (x y : F) := x ^^^ y
def dbl (x : F) := (x <<< 1) ^^^ (if x.toNat ≥ 4 then 3 else 0)
def pro (x y : F) : F := (if y.getLsbD 0 then x else 0) ^^^ (if y.getLsbD 1 then dbl x else 0) ^^^ (if y.getLsbD 2 then dbl (dbl x) else 0)
structure BMat where
  a : F
  b : F
  c : F
  d : F
  deriving DecidableEq

def bm (x y : BMat) := BMat.mk (plus (pro x.a y.a) (pro x.b y.c)) (plus (pro x.a y.b) (pro x.b y.d)) (plus (pro x.c y.a) (pro x.d y.c)) (plus (pro x.c y.b) (pro x.d y.d))
def bi : BMat := ⟨1,0,0,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
instance : Monoid BMat where
  one := bi
  mul := bm
  mul_assoc x y z := by
    have A : ∀ a b c : F, pro (pro a b) c = pro a (pro b c) := by decide
    have L : ∀ a b c : F, pro (plus a b) c = plus (pro a c) (pro b c) := by decide
    have R : ∀ a b c : F, pro a (plus b c) = plus (pro a b) (pro a c) := by decide
    have X : ∀ a b c d : F, plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by decide
    change bm (bm x y) z = bm x (bm y z)
    simp only [bm,BMat.mk.injEq,L,R,A]; and_intros <;> exact X ..
  one_mul x := by obtain ⟨a,b,c,d⟩ := x; revert a b c d; decide
  mul_one x := by obtain ⟨a,b,c,d⟩ := x; revert a b c d; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma nofour (x : BMat) : x^4=1 → x^2=1 := by obtain ⟨a,b,c,d⟩ := x; revert a b c d; decide

def bitgen : Fin 3 → BMat := ![⟨1,1,0,1⟩,⟨1,3,0,1⟩,⟨1,0,1,1⟩]
def blab : Fin 3 → Fin 3 → Nat := ![![1,2,3],![2,1,7],![3,7,1]]
lemma bpow : ∀ i j, (bitgen i * bitgen j)^(blab i j) = 1 := by decide
lemma bdistinct : Function.Injective bitgen := by decide
def slabel (i j k : Fin 4) : Fin 3 → Fin 3 → Nat := let n := ![2,3,4,7]; ![![1,n i,n j],![n i,1,n k],![n j,n k,1]]
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
lemma color3 : ∀ i j k, ∃ c : Fin 3 → Fin 3, (∃ a b, c a ≠ c b) ∧ ∀ a b, blab (c a) (c b) ∣ slabel i j k a b := by decide
lemma color_small {U : Type*} [Fintype U] (l : U → U → ℕ) (ls : ∀ i j, l i j = l j i) (ld : ∀ i, l i i = 1) (lab : ∀ i j, i ≠ j → ∃ k : Fin 4, l i j = ![2,3,4,7] k) (h : Fintype.card U ≤ 3) (hn : 1 < Fintype.card U) : ∃ c : U → Fin 3, (∃ a b, c a ≠ c b) ∧ ∀ a b, blab (c a) (c b) ∣ l a b := by
  classical
  have gen {m : Fin 3 → Fin 3 → ℕ} (hs : ∀ i j, m i j = m j i) (h0 : ∀ i, m i i = 1) (hm : ∀ i j, i ≠ j → ∃ k : Fin 4, m i j = ![2,3,4,7] k) : ∃ c : Fin 3 → Fin 3, (∃ a b, c a ≠ c b) ∧ ∀ a b, blab (c a) (c b) ∣ m a b := by
    obtain ⟨i,hi⟩ := hm 0 1 (by decide); obtain ⟨j,hj⟩ := hm 0 2 (by decide); obtain ⟨k,hk⟩ := hm 1 2 (by decide)
    have H : m = slabel i j k := by
      funext x y; fin_cases x <;> fin_cases y <;> first | exact h0 _ | exact hi | exact hj | exact hk | exact (hs _ _).trans hi | exact (hs _ _).trans hj | exact (hs _ _).trans hk
    exact H ▸ color3 i j k
  by_cases h3 : Fintype.card U = 3
  · let e := Fintype.equivFinOfCardEq h3
    obtain ⟨c,⟨a,b,hab⟩,hc⟩ := gen (m:=fun x y => l (e.symm x) (e.symm y)) (by aesop) (by aesop) (by intro i j hij; apply lab; exact fun eq => hij (e.symm.injective eq))
    exact ⟨c ∘ e, ⟨e.symm a,e.symm b,by simpa using hab⟩,fun a b => by simpa using hc (e a) (e b)⟩
  · have h2 : Fintype.card U = 2 := by omega
    let e := Fintype.equivFinOfCardEq h2
    obtain ⟨k,hk⟩ := lab (e.symm 0) (e.symm 1) (by simp)
    have hpair : ∀ k : Fin 4, ∃ a b : Fin 3, a ≠ b ∧ blab a b ∣ ![2,3,4,7] k := by decide
    obtain ⟨a,b,hne,hdiv⟩ := hpair k
    let c : U → Fin 3 := fun t => if e t = 0 then a else b
    refine ⟨c,⟨e.symm 0,e.symm 1,by simpa [c] using hne⟩,?_⟩
    intro x y; obtain ⟨i,rfl⟩ := e.symm.surjective x; obtain ⟨j,rfl⟩ := e.symm.surjective y
    have symm : ∀ i j, blab i j = blab j i := by decide
    have diag : ∀ i, blab i i = 1 := by decide
    fin_cases i <;> fin_cases j <;> simp_all [c]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma labelFacts : (∀ i j, lab i j = lab j i) ∧ (∀ i, lab i i = 1) ∧ ∀ i j, i ≠ j → ∃ k : Fin 4, lab i j = ![2,3,4,7] k := by decide
lemma noncox {ι : Type*} {M : CoxeterMatrix ι} (cs : CoxeterSystem M G47) : False := by
  classical
  choose t ht using simple_rt cs
  let U := Set.range t
  letI : Fintype U := Fintype.ofFinite U
  let e : ι → U := Set.rangeFactorization t
  have onto : Function.Surjective e := Set.rangeFactorization_surjective
  have card : Fintype.card U ≤ 3 := atMost cs t ht
  have hn : 1 < Fintype.card U := by
    by_contra hh
    haveI : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have he (i j : ι) : q (cs.simple i) = q (cs.simple j) := (ht i).trans ((congrArg (fun x : U => rt x.val) (Subsingleton.elim (e i) (e j))).trans (ht j).symm)
    have h (i : ι) (x : G47) : Commute (q (cs.simple i)) (q x) := cs.simple_induction (p:=fun y => Commute (q (cs.simple i)) (q y)) x (fun j => he i j ▸ Commute.refl _) (by simp) (fun _ _ ha hb => by simpa using ha.mul_right hb)
    have H := cs.simple_induction (p:=fun x => Commute (q x) (q (ggen 1))) (ggen 0) (fun i => h i _) (by simp) (fun _ _ ha hb => by simpa using ha.mul_left hb)
    rw [qgen,qgen] at H; exact (by decide : bs 0 * bs 1 ≠ bs 1 * bs 0) H.eq
  obtain ⟨ls,ld,lo⟩ := labelFacts
  obtain ⟨c,⟨a,b,hne⟩,hc⟩ := color_small (fun x y : U => lab x.val y.val) (fun _ _ => ls _ _) (fun _ => ld _) (fun _ _ h => lo _ _ (fun eq => h (Subtype.ext eq))) card hn
  have lift : M.IsLiftable (fun i => bitgen (c (e i))) := by
    intro i j
    have l : lab (t i) (t j) ∣ M i j := by
      rw [orderlab,← ht,← ht]; apply orderOf_dvd_of_pow_eq_one; rw [← map_mul,← map_pow,cs.simple_mul_simple_pow,map_one]
    obtain ⟨n,hn⟩ := (hc (e i) (e j)).trans l; rw [hn,pow_mul,bpow,one_pow]
  let f := cs.lift ⟨_,lift⟩
  have HH (i : ι) : bitgen (c (e i)) = f (ggen 0) := by
    have H := n4 f nofour (cs.simple i); change cs.lift ⟨_,lift⟩ (cs.simple i) = 1 ∨ cs.lift ⟨_,lift⟩ (cs.simple i) = _ at H
    rw [cs.lift_apply_simple lift] at H; exact H.resolve_left ((by decide : ∀ p, bitgen p ≠ 1) _)
  obtain ⟨i,rfl⟩ := onto a; obtain ⟨j,rfl⟩ := onto b
  exact hne (bdistinct ((HH i).trans (HH j).symm))
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455911.main) := by
  rintro ⟨ι,M,⟨e⟩⟩
  exact OMA.noncox (M := M) ⟨e⟩
