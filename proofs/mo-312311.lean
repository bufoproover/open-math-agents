import OMAStatements.S_mo_312311

open CategoryTheory MulOpposite OMA.S_mo_312311
namespace OMA.Ex312311
universe u

lemma quotIso {R : Type u} [Ring R] {M I J : ModuleCat.{u} R}
    (a : M ⟶ I) (b : M ⟶ J) (ha : IsInjectiveEnvelope a) (hb : IsInjectiveEnvelope b) :
    Nonempty (ModuleCat.of R (I ⧸ a.hom.range) ≅ ModuleCat.of R (J ⧸ b.hom.range)) := by
  have hJ := (Module.injective_iff_injective_object R J).2 hb.1
  obtain ⟨g, hg⟩ := hJ.out a.hom ha.2.1 b.hom
  have essential {Y Z : ModuleCat.{u} R} (c : M ⟶ Y) (hc : IsInjectiveEnvelope c)
      (t : Y →ₗ[R] Z) (ht : Function.Injective (t.comp c.hom)) : Function.Injective t := by
    apply LinearMap.ker_eq_bot.mp
    apply hc.2.2
    apply le_antisymm _ bot_le
    rintro y ⟨hy, x, rfl⟩
    have hz : (t.comp c.hom) x = (t.comp c.hom) 0 := by
      rw [map_zero]
      exact LinearMap.mem_ker.mp hy
    simp [ht hz]
  have hgi : Function.Injective g := essential a ha g (by
    intro x y hxy
    apply hb.2.1
    simpa only [LinearMap.comp_apply, hg] using hxy)
  have hI := (Module.injective_iff_injective_object R I).2 ha.1
  obtain ⟨s, hs⟩ := hI.out g hgi (LinearMap.id : I →ₗ[R] I)
  have hl (y : I) : s (g y) = y := hs y
  have hf (x : M) : s (b.hom x) = a.hom x := by rw [← hg, hl]
  have hsi : Function.Injective s := essential b hb s (by
    intro x y hxy
    apply ha.2.1
    simpa only [LinearMap.comp_apply, hf] using hxy)
  let e := LinearEquiv.ofBijective g ⟨hgi, fun y => ⟨s y, hsi (hl (s y))⟩⟩
  have hr : a.hom.range.map e.toLinearMap = b.hom.range := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hg x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨a.hom x, ⟨x, rfl⟩, hg x⟩
  exact ⟨(Submodule.Quotient.equiv _ _ e hr).toModuleIso⟩

lemma dimIso {K R : Type u} [Field K] [Ring R] [Algebra K R]
    {X Y : ModuleCat.{u} R} (e : X ≅ Y) : vectorDimension K R X = vectorDimension K R Y := by
  letI : Module K X := Module.compHom X (algebraMap K R)
  letI : Module K Y := Module.compHom Y (algebraMap K R)
  let g : X ≃ₗ[K] Y := { e.toLinearEquiv.toAddEquiv with
    map_smul' := fun c x => e.toLinearEquiv.map_smul (algebraMap K R c) x }
  exact g.finrank_eq

section
variable (K : Type u) [Field K]
abbrev J := K × K × K
def lh : K × K →+* J K where
  toFun p := (p.1, p.2, p.2)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
def rh : (K × K)ᵐᵒᵖ →+* J K where
  toFun p := (p.unop.1, p.unop.1, p.unop.1)
  map_one' := rfl
  map_zero' := rfl
  map_mul' a b := by change (_,_,_) = (_,_,_); simp [unop_mul, mul_comm]
  map_add' _ _ := rfl
instance : Module (K × K) (J K) := Module.compHom (J K) (lh K)
instance : Module (K × K)ᵐᵒᵖ (J K) := Module.compHom (J K) (rh K)
instance : SMulCommClass (K × K) (K × K)ᵐᵒᵖ (J K) where
  smul_comm a b c := mul_left_comm (lh K a) (rh K b) c
abbrev A := TrivSqZeroExt (K × K) (J K)
instance : Algebra K (A K) where
  algebraMap := {
    toFun c := ⟨(c,c),0⟩
    map_one' := rfl
    map_zero' := rfl
    map_add' _ _ := by apply TrivSqZeroExt.ext; exact rfl; exact (zero_add (0 : J K)).symm
    map_mul' c d := by
      apply TrivSqZeroExt.ext
      · rfl
      · change 0 = lh K (c,c) * (0 : J K) + rh K (op (d,d)) * 0
        simp }
  commutes' c a := by
    apply TrivSqZeroExt.ext
    · exact mul_comm (c,c) a.fst
    · change lh K (c,c) * a.snd + rh K (op a.fst) * 0 = lh K a.fst * 0 + rh K (op (c,c)) * a.snd
      rw [mul_zero, mul_zero, add_zero, zero_add]
      rfl
  smul_def' c a := by
    apply TrivSqZeroExt.ext
    · rfl
    · change c • a.snd = lh K (c,c) * a.snd + rh K (op a.fst) * 0
      rw [mul_zero, add_zero]
      rfl
abbrev V := (K × K) × J K
abbrev R := (A K)ᵐᵒᵖ
def rv (a b x y z : K) : R K := op ⟨(a,b),(x,y,z)⟩
def rc (r : R K) : V K := (r.unop.fst, r.unop.snd)
@[simp] lemma rc_rv (a b x y z : K) : rc K (rv K a b x y z) = ((a,b),(x,y,z)) := rfl
lemma rc_inj : Function.Injective (rc K) := fun _ _ h => unop_injective (TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
@[simp] lemma rc_mul (r s : R K) : rc K (r*s) =
    (((rc K r).1.1*(rc K s).1.1, (rc K r).1.2*(rc K s).1.2),
      ((rc K r).1.1*(rc K s).2.1 + (rc K r).2.1*(rc K s).1.1,
       (rc K r).1.1*(rc K s).2.2.1 + (rc K r).2.2.1*(rc K s).1.2,
       (rc K r).1.1*(rc K s).2.2.2 + (rc K r).2.2.2*(rc K s).1.2)) := by
  rcases r with ⟨⟨⟨a,b⟩,x,y,z⟩⟩
  rcases s with ⟨⟨⟨c,d⟩,p,q,t⟩⟩
  change ((c*a,d*b),(c*x+a*p,d*y+a*q,d*z+a*t)) = ((a*c,b*d),(a*p+x*c,a*q+y*d,a*t+z*d))
  simp [mul_comm, add_comm]
@[simp] lemma rc_add (r s : R K) : rc K (r+s) = rc K r + rc K s := rfl
@[simp] lemma rc_one : rc K (1 : R K) = ((1,1),(0,0,0)) := rfl
@[simp] lemma rc_zero : rc K (0 : R K) = ((0,0),(0,0,0)) := rfl
abbrev cat (W : Type u) [AddCommGroup W] [Module (R K) W] := ModuleCat.of (R K) W
abbrev reg := cat K (R K)
noncomputable abbrev D := (ModuleCat.coextendScalars (algebraMap K (R K))).obj (ModuleCat.of K K)
noncomputable abbrev de := ModuleCat.CoextendScalars.equiv (algebraMap K (R K)) (ModuleCat.of K K)
lemma ai (c : K) : algebraMap K (R K) c = rv K c c 0 0 0 := rfl
noncomputable abbrev res (M : ModuleCat (R K)) := (ModuleCat.restrictScalars (algebraMap K (R K))).obj M
noncomputable def resE (W : Type u) [AddCommGroup W] [Module (R K) W] [Module K W]
    (h : ∀ (c : K) (p : W), (algebraMap K (R K) c) • p = c • p) : res K (cat K W) ≃ₗ[K] W where
  toFun p := p
  invFun p := p
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c p := h c p
noncomputable def re : res K (reg K) ≃ₗ[K] V K where
  toFun := rc K
  invFun p := op ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c r := by
    change rc K (algebraMap K (R K) c * (show R K from r)) = c • rc K (show R K from r)
    rw [ai K, rc_mul, rc_rv]
    change ((c*(rc K r).1.1,c*(rc K r).1.2),(c*(rc K r).2.1+0*(rc K r).1.1,c*(rc K r).2.2.1+0*(rc K r).1.2,c*(rc K r).2.2.2+0*(rc K r).1.2)) = _
    simp only [zero_mul, add_zero]
    rfl
lemma regScale (c : K) (r : R K) : (algebraMap K (R K) c) • r = c • r := (Algebra.smul_def c r).symm
noncomputable def re' : R K ≃ₗ[K] V K := (resE K (R K) (regScale K)).symm.trans (re K)
instance : FiniteDimensional K (R K) := LinearEquiv.finiteDimensional (re' K).symm

noncomputable def dualBridge : D K ≃ₗ[R K] regularDual K (R K) := by
  let e := resE K (R K) (regScale K)
  refine { toFun := fun f => (de K f).comp e.symm.toLinearMap
           invFun := fun f => (de K).symm (f.comp e.toLinearMap)
           left_inv := ?left, right_inv := ?right, map_add' := ?add, map_smul' := ?smul }
  case left =>
    intro f
    apply (de K).injective
    simp only [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    rfl
  case right =>
    intro f
    change ((de K) ((de K).symm ((show Module.Dual K (R K) from f).comp e.toLinearMap))).comp e.symm.toLinearMap = _
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    rfl
  case add =>
    intro f g
    apply LinearMap.ext
    intro x
    rfl
  case smul =>
    intro r f
    apply LinearMap.ext
    intro x
    rfl

lemma dinj : Module.Injective (R K) (D K) := by
  apply (Module.injective_iff_injective_object _ _).2
  change CategoryTheory.Injective (D K)
  have hI : CategoryTheory.Injective (ModuleCat.of K K) := (Module.injective_iff_injective_object _ _).1 (Module.Baer.injective (fun I f => by
    by_cases h : (1 : K) ∈ I
    · refine ⟨(LinearMap.id : K →ₗ[K] K).smulRight (f ⟨1,h⟩), ?_⟩
      intro r hr
      have hh := f.map_smul r (⟨1,h⟩ : I)
      simpa using hh.symm
    · refine ⟨0, fun r hr => ?_⟩
      have hr0 : r = 0 := by
        by_contra hn
        exact h (by simpa [smul_eq_mul, hn] using I.smul_mem r⁻¹ hr)
      subst r
      exact (map_zero f).symm))
  exact (ModuleCat.restrictCoextendScalarsAdj (algebraMap K (R K))).map_injective _ hI

def da (r : R K) (f : V K) : V K :=
  let q := rc K r
  ((q.1.1*f.1.1+q.2.1*f.2.1+q.2.2.1*f.2.2.1+q.2.2.2*f.2.2.2,q.1.2*f.1.2),
    (q.1.1*f.2.1,q.1.2*f.2.2.1,q.1.2*f.2.2.2))
set_option maxHeartbeats 600000 in
instance (priority := 2000) : Module (R K) (V K) where
  smul := da K
  one_smul f := by
    change da K 1 f = f
    rcases f with ⟨⟨a,b⟩,x,y,z⟩
    simp [da]
  mul_smul r s f := by
    change da K (r*s) f = da K r (da K s f)
    simp only [da, rc_mul, Prod.mk.injEq]
    refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> ring
  smul_zero r := by
    change da K r ((0,0),(0,0,0)) = ((0,0),(0,0,0))
    simp [da]
  smul_add r f g := by
    change da K r (f+g) = da K r f + da K r g
    simp only [da, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> ring
  zero_smul f := by
    change da K 0 f = ((0,0),(0,0,0))
    simp [da]
  add_smul r s f := by
    change da K (r+s) f = da K r f + da K s f
    simp only [da, rc_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> ring
instance (priority := 2000) : SMul (R K) (V K) := ⟨da K⟩
def dot (p q : V K) : K := p.1.1*q.1.1 + p.1.2*q.1.2 + p.2.1*q.2.1 + p.2.2.1*q.2.2.1 + p.2.2.2*q.2.2.2
noncomputable def ev (p : V K) : res K (reg K) →ₗ[K] K where
  toFun r := dot K p (re K r)
  map_add' r s := by
    simp only [dot, map_add, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' c r := by
    simp only [dot, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring
lemma eval_smul (r : R K) (f : D K) (t : res K (reg K)) : de K (r • f) t = de K f (show res K (reg K) from (show R K from t)*r) := rfl
noncomputable def dto : V K →ₗ[R K] D K where
  toFun p := (de K).symm (ev K p)
  map_add' p q := by
    rw [← map_add]
    congr 1
    ext r
    change dot K (p+q) (re K r) = dot K p (re K r) + dot K q (re K r)
    simp only [dot, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' r p := by
    apply (de K).injective
    apply LinearMap.ext
    intro t
    rw [eval_smul]
    change de K ((de K).symm (ev K (da K r p))) t = de K ((de K).symm (ev K p)) (show res K (reg K) from (show R K from t)*r)
    simp only [LinearEquiv.apply_symm_apply]
    generalize ht : (show R K from t) = t'
    change dot K (da K r p) (rc K t') = dot K p (rc K (t'*r))
    rw [rc_mul K]
    dsimp [da, dot]
    ring
lemma ev_to (p q : V K) : ev K p ((re K).symm q) = dot K p q := by
  change dot K p (re K ((re K).symm q)) = _
  rw [LinearEquiv.apply_symm_apply]
lemma dto_bij : Function.Bijective (dto K) := by
  constructor
  · intro p q h
    have e : ev K p = ev K q := (de K).symm.injective h
    have he (w : V K) : dot K p w = dot K q w := by
      simpa only [ev_to] using DFunLike.congr_fun e ((re K).symm w)
    simp only [Prod.ext_iff]
    refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
    · simpa [dot] using he ((1,0),(0,0,0))
    · simpa [dot] using he ((0,1),(0,0,0))
    · simpa [dot] using he ((0,0),(1,0,0))
    · simpa [dot] using he ((0,0),(0,1,0))
    · simpa [dot] using he ((0,0),(0,0,1))
  · intro f
    let g : V K →ₗ[K] K := (de K f).comp (re K).symm.toLinearMap
    let e0 : V K := ((1,0),(0,0,0))
    let e1 : V K := ((0,1),(0,0,0))
    let ex : V K := ((0,0),(1,0,0))
    let ey : V K := ((0,0),(0,1,0))
    let ez : V K := ((0,0),(0,0,1))
    let v : V K := ((g e0,g e1),(g ex,g ey,g ez))
    refine ⟨v, (de K).injective ?_⟩
    change de K ((de K).symm (ev K v)) = de K f
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro t
    change dot K v (re K t) = de K f t
    have hg : g (re K t) = de K f t := by simp [g]
    rw [← hg]
    generalize re K t = w
    rcases w with ⟨⟨a,b⟩,x,y,z⟩
    have hw : a • e0 + b • e1 + x • ex + y • ey + z • ez = (((a,b),(x,y,z)) : V K) := by
      simp [e0,e1,ex,ey,ez, smul_eq_mul]
    conv_rhs => rw [← hw]
    simp only [map_add, map_smul, smul_eq_mul]
    dsimp [dot,v]
    ring

abbrev P0 := K × K
abbrev P1 := J K
def p0act (r : R K) (p : P0 K) : P0 K := let q := rc K r; (q.1.1*p.1, q.1.1*p.2+q.2.1*p.1)
def p1act (r : R K) (p : P1 K) : P1 K := let q := rc K r; (q.1.2*p.1, q.1.1*p.2.1+q.2.2.1*p.1, q.1.1*p.2.2+q.2.2.2*p.1)
def i0 : P0 K →+ R K where
  toFun p := rv K p.1 0 p.2 0 0
  map_zero' := rfl
  map_add' p q := rc_inj K (by change rc K (rv K (p+q).1 0 (p+q).2 0 0) = rc K (rv K p.1 0 p.2 0 0 + rv K q.1 0 q.2 0 0); simp)
def i1 : P1 K →+ R K where
  toFun p := rv K 0 p.1 0 p.2.1 p.2.2
  map_zero' := rfl
  map_add' p q := rc_inj K (by change rc K (rv K 0 (p+q).1 0 (p+q).2.1 (p+q).2.2) = rc K (rv K 0 p.1 0 p.2.1 p.2.2 + rv K 0 q.1 0 q.2.1 q.2.2); simp <;> rfl)
lemma i0a (r : R K) (p : P0 K) : i0 K (p0act K r p) = r * i0 K p := by
  apply rc_inj K
  change rc K (rv K (p0act K r p).1 0 (p0act K r p).2 0 0) = rc K (r * rv K p.1 0 p.2 0 0)
  simp [p0act]
lemma i1a (r : R K) (p : P1 K) : i1 K (p1act K r p) = r * i1 K p := by
  apply rc_inj K
  change rc K (rv K 0 (p1act K r p).1 0 (p1act K r p).2.1 (p1act K r p).2.2) = rc K (r * rv K 0 p.1 0 p.2.1 p.2.2)
  simp [p1act]
instance : Module (R K) (P0 K) :=
  letI : SMul (R K) (P0 K) := ⟨p0act K⟩
  Function.Injective.module (R K) (i0 K)
    (fun _ _ h => congrArg (fun r => ((rc K r).1.1,(rc K r).2.1)) h) (i0a K)
instance : Module (R K) (P1 K) :=
  letI : SMul (R K) (P1 K) := ⟨p1act K⟩
  Function.Injective.module (R K) (i1 K)
    (fun _ _ h => congrArg (fun r => ((rc K r).1.2,(rc K r).2.2)) h) (i1a K)
def r0 : R K →ₗ[R K] P0 K where
  toFun r := ((rc K r).1.1,(rc K r).2.1)
  map_add' r s := by simp [Prod.fst_add,Prod.snd_add]
  map_smul' r s := by change ((rc K (r*s)).1.1,(rc K (r*s)).2.1) = p0act K r ((rc K s).1.1,(rc K s).2.1); simp [p0act]
def r1 : R K →ₗ[R K] P1 K where
  toFun r := ((rc K r).1.2,(rc K r).2.2)
  map_add' r s := by simp [Prod.fst_add,Prod.snd_add]
  map_smul' r s := by change ((rc K (r*s)).1.2,(rc K (r*s)).2.2) = p1act K r ((rc K s).1.2,(rc K s).2.2); simp [p1act]
instance : Module.Projective (R K) (P0 K) := Module.Projective.of_split { i0 K with map_smul' := i0a K } (r0 K) rfl
instance : Module.Projective (R K) (P1 K) := Module.Projective.of_split { i1 K with map_smul' := i1a K } (r1 K) rfl
abbrev P := P0 K × P1 K × P1 K × P1 K
abbrev Q := Fin 6 → P0 K
abbrev S := Fin 6 → K
def chr : R K →+* K where
  toFun r := (rc K r).1.1
  map_one' := rfl
  map_zero' := rfl
  map_mul' r s := by change (rc K (r*s)).1.1 = _; rw [rc_mul]
  map_add' r s := rfl
instance : Module (R K) (S K) := Module.compHom (S K) (chr K)
lemma sa (r : R K) (v : S K) (j : Fin 6) : (r • v) j = (rc K r).1.1 * v j := rfl

def pa (p : P K) : V K := ((p.1.2+p.2.2.1.2.1+p.2.2.2.2.2,p.2.1.1),(p.1.1,p.2.2.1.1,p.2.2.2.1))
lemma pact (r : R K) (p : P K) : r • p = (p0act K r p.1, p1act K r p.2.1, p1act K r p.2.2.1, p1act K r p.2.2.2) := rfl
def fp : P K →ₗ[R K] V K where
  toFun := pa K
  map_add' p q := by
    simp [pa, Prod.ext_iff, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r p := by
    change pa K (r • p) = da K r (pa K p)
    rw [pact K]
    simp [pa, da, p0act, p1act] <;> ring
lemma fp_surj : Function.Surjective (fp K) := by
  rintro ⟨⟨a,b⟩,x,y,z⟩
  exact ⟨((x,a),(b,0,0),(y,0,0),(z,0,0)), by change pa K _ = _; simp [pa]⟩
lemma fp_zero (p : P K) (hp : fp K p = 0) :
    p.1.1 = 0 ∧ p.2.1.1 = 0 ∧ p.2.2.1.1 = 0 ∧ p.2.2.2.1 = 0 ∧ p.1.2 + p.2.2.1.2.1 + p.2.2.2.2.2 = 0 := by
  change pa K p = (((0,0),(0,0,0)) : V K) at hp
  simp only [pa, Prod.mk.injEq] at hp
  exact ⟨hp.2.1,hp.1.2,hp.2.2.1,hp.2.2.2,hp.1.1⟩
lemma force_mem {W Y : Type u} [AddCommGroup W] [AddCommGroup Y] [Module (R K) W] [Module (R K) Y]
    (f : W →ₗ[R K] Y) (L : Submodule (R K) W) (h : f.ker ⊔ L = ⊤)
    (r : R K) (hr : ∀ p, f p = 0 → r • p = 0) (p : W) : r • p ∈ L := by
  have hp : p ∈ f.ker ⊔ L := by rw [h]; exact Submodule.mem_top
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hp
  rw [smul_add, hr x (LinearMap.mem_ker.mp hx), zero_add]
  exact L.smul_mem r hy
lemma fp_small (L : Submodule (R K) (P K)) (hL : (fp K).ker ⊔ L = ⊤) : L = ⊤ := by
  suffices hle : (fp K).ker ≤ L by rwa [sup_of_le_right hle] at hL
  intro p hp
  obtain ⟨ha,hb,hc,hd,_⟩ := fp_zero K p (LinearMap.mem_ker.mp hp)
  have H (x y z : K) (p' : P K) : rv K 0 0 x y z • p' ∈ L := by
    apply force_mem K (fp K) L hL
    intro t ht
    obtain ⟨h0,h1,h2,h3,_⟩ := fp_zero K t ht
    rw [pact K]
    change _ = (((0,0),(0,0,0),(0,0,0),(0,0,0)) : P K)
    simp [p0act,p1act,h0,h1,h2,h3]
  have H0 := H 1 0 0 ((p.1.2,0),(0,0,0),(0,0,0),(0,0,0))
  have H1 := H 0 1 0 ((0,0),(p.2.1.2.1,0,0),(p.2.2.1.2.1,0,0),(p.2.2.2.2.1,0,0))
  have H2 := H 0 0 1 ((0,0),(p.2.1.2.2,0,0),(p.2.2.1.2.2,0,0),(p.2.2.2.2.2,0,0))
  have hh := L.add_mem (L.add_mem H0 H1) H2
  convert hh using 1
  rw [pact K, pact K, pact K]
  simp [p0act,p1act,Prod.ext_iff,ha,hb,hc,hd]

def es1 : S K ≃ₗ[R K] ↥(fp K).ker where
  toFun v := ⟨((0,-v 2-v 5),(0,v 0,v 1),(0,v 2,v 3),(0,v 4,v 5)), by
    apply LinearMap.mem_ker.mpr
    change pa K _ = (((0,0),(0,0,0)) : V K)
    simp [pa] <;> ring⟩
  invFun p := ![p.val.2.1.2.1,p.val.2.1.2.2,p.val.2.2.1.2.1,p.val.2.2.1.2.2,p.val.2.2.2.2.1,p.val.2.2.2.2.2]
  left_inv v := by funext j; fin_cases j <;> rfl
  right_inv p := by
    apply Subtype.ext
    obtain ⟨h0,h1,h2,h3,h4⟩ := fp_zero K p.val (LinearMap.mem_ker.mp p.property)
    simp only [Prod.ext_iff]
    change (0 = p.val.1.1 ∧ -p.val.2.2.1.2.1-p.val.2.2.2.2.2 = p.val.1.2) ∧ _
    refine ⟨⟨h0.symm, by linear_combination -h4⟩, ?_⟩
    exact ⟨⟨h1.symm,rfl,rfl⟩,⟨h2.symm,rfl,rfl⟩,⟨h3.symm,rfl,rfl⟩⟩
  map_add' v w := by
    apply Subtype.ext
    change (((0,-(v 2+w 2)-(v 5+w 5)),(0,v 0+w 0,v 1+w 1),(0,v 2+w 2,v 3+w 3),(0,v 4+w 4,v 5+w 5)) : P K) =
      ((0,-v 2-v 5),(0,v 0,v 1),(0,v 2,v 3),(0,v 4,v 5)) + ((0,-w 2-w 5),(0,w 0,w 1),(0,w 2,w 3),(0,w 4,w 5))
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    simp <;> ring
  map_smul' r v := by
    apply Subtype.ext
    change (((0,-((r • v) 2)-((r • v) 5)),(0,(r • v) 0,(r • v) 1),(0,(r • v) 2,(r • v) 3),(0,(r • v) 4,(r • v) 5)) : P K) =
      r • (((0,-v 2-v 5),(0,v 0,v 1),(0,v 2,v 3),(0,v 4,v 5)) : P K)
    rw [pact K]
    simp only [sa,p0act,p1act,Prod.mk.injEq, mul_zero,add_zero]
    simp <;> ring

def qtop : Q K →ₗ[R K] S K where
  toFun p i := (p i).1
  map_add' _ _ := rfl
  map_smul' r p := by
    funext j
    change (p0act K r (p j)).1 = (r • (fun i => (p i).1 : S K)) j
    rfl

def fq : Q K →ₗ[R K] ↥(fp K).ker := (es1 K).toLinearMap.comp (qtop K)
lemma fq_zero (p : Q K) (hp : fq K p = 0) (j : Fin 6) : (p j).1 = 0 := by
  apply congrFun (f := qtop K p) (g := 0) _ j
  apply (es1 K).injective
  rw [map_zero]
  exact hp
lemma fq_surj : Function.Surjective (fq K) := by
  intro p
  let v := (es1 K).symm p
  exact ⟨fun j => (v j,0), (es1 K).apply_symm_apply p⟩
lemma fq_small (L : Submodule (R K) (Q K)) (hL : (fq K).ker ⊔ L = ⊤) : L = ⊤ := by
  suffices hle : (fq K).ker ≤ L by rwa [sup_of_le_right hle] at hL
  intro p hp
  have hzero := fq_zero K p (LinearMap.mem_ker.mp hp)
  have hm := force_mem K (fq K) L hL (rv K 0 0 1 0 0) (fun t ht => by
    funext j
    change p0act K (rv K 0 0 1 0 0) (t j) = ((0,0) : P0 K)
    simp [p0act,fq_zero K t ht j]) (fun j => ((p j).2,0))
  convert hm using 1
  funext j
  change p j = p0act K (rv K 0 0 1 0 0) ((p j).2,0)
  simp [p0act,Prod.ext_iff,hzero j]

def es2 : S K ≃ₗ[R K] ↥(fq K).ker where
  toFun v := ⟨fun j => (0,v j), by apply LinearMap.mem_ker.mpr; change (es1 K) 0 = 0; exact map_zero _⟩
  invFun p j := (p.val j).2
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    funext j
    exact Prod.ext (fq_zero K p.val (LinearMap.mem_ker.mp p.property) j).symm rfl
  map_add' v w := by
    apply Subtype.ext
    funext j
    change ((0,v j+w j) : P0 K) = ((0+0,v j+w j) : P0 K)
    rw [zero_add]
  map_smul' r v := by
    apply Subtype.ext
    funext j
    change ((0, (r • v) j) : P0 K) = p0act K r (0,v j)
    rw [sa]
    simp [p0act]

lemma projQ : Module.Projective (R K) (Q K) := by
  let i : Q K →ₗ[R K] (Fin 6 → R K) := LinearMap.pi fun j => ({ i0 K with map_smul' := i0a K } : P0 K →ₗ[R K] R K).comp (LinearMap.proj j)
  let r : (Fin 6 → R K) →ₗ[R K] Q K := LinearMap.pi fun j => (r0 K).comp (LinearMap.proj j)
  letI : Module.Free (R K) (Fin 6 → R K) := Module.Free.of_basis (Pi.basisFun (R K) (Fin 6))
  exact Module.Projective.of_split i r rfl
lemma dimS : vectorDimension K (R K) (cat K (S K)) = 6 := by
  have he := resE K (S K) (fun c v => by funext j; rw [sa]; rfl)
  change Module.finrank K (res K (cat K (S K))) = 6
  rw [he.finrank_eq]
  simp [S]
lemma syz (n : ℕ) (hn : IsSyzygy n (cat K ↥(fp K).ker) (cat K (S K))) :
    IsSyzygy (n+1) (regularDual K (R K)) (cat K (S K)) := by
  let d := (dualBridge K).toLinearMap.comp (dto K)
  have hd : Function.Bijective d := (dualBridge K).bijective.comp (dto_bij K)
  let f := d.comp (fp K)
  have hk : f.ker = (fp K).ker := by
    ext p
    simp only [LinearMap.mem_ker]
    change d (fp K p) = 0 ↔ fp K p = 0
    rw [← map_zero d]
    exact hd.1.eq_iff
  let g : cat K (P K) ⟶ regularDual K (R K) := ModuleCat.homEquiv.symm f
  refine ⟨cat K (P K), g, ⟨inferInstance, hd.2.comp (fp_surj K), ?_⟩, ?_⟩
  · intro L hL
    change L ⊔ f.ker = ⊤ at hL
    rw [hk] at hL
    exact fp_small K L ((sup_comm _ _).trans hL)
  · change IsSyzygy n (cat K ↥f.ker) _
    rwa [hk]
lemma syzOne : IsSyzygy 1 (regularDual K (R K)) (cat K (S K)) :=
  syz K 0 ⟨(es1 K).symm.toModuleIso⟩
lemma syzTwo : IsSyzygy 2 (regularDual K (R K)) (cat K (S K)) := by
  apply syz K 1
  haveI := projQ K
  exact ⟨cat K (Q K), ModuleCat.ofHom (fq K),
    ⟨inferInstance, fq_surj K, fun L hL => fq_small K L ((sup_comm _ _).trans hL)⟩,
    ⟨(es2 K).symm.toModuleIso⟩⟩

abbrev U := K × J K
abbrev I := U K × U K × U K
def ua (r : R K) (p : U K) : U K := ((da K r ((p.1,0),p.2)).1.1,(da K r ((p.1,0),p.2)).2)
def uj : U K →+ V K where
  toFun p := ((p.1,0),p.2)
  map_zero' := rfl
  map_add' p q := by simp [Prod.fst_add,Prod.snd_add]
lemma uja (r : R K) (p : U K) : uj K (ua K r p) = r • uj K p := by
  change (((ua K r p).1,0),(ua K r p).2) = da K r ((p.1,0),p.2)
  simp [ua,da]
instance : Module (R K) (U K) :=
  letI : SMul (R K) (U K) := ⟨ua K⟩
  Function.Injective.module (R K) (uj K) (fun _ _ h => congrArg (fun p => (p.1.1,p.2)) h) (uja K)
def ujL : U K →ₗ[R K] V K := { uj K with map_smul' := uja K }
def up : V K →ₗ[R K] U K where
  toFun p := (p.1.1,p.2)
  map_add' _ _ := rfl
  map_smul' r p := by
    change ((da K r p).1.1,(da K r p).2) = ua K r (p.1.1,p.2)
    rfl
instance : Module.Injective (R K) (U K) where
  out X Y _ _ _ _ f hf g := by
    let d := LinearEquiv.ofBijective (dto K) (dto_bij K)
    obtain ⟨h,hh⟩ := (dinj K).out f hf (d.toLinearMap.comp ((ujL K).comp g))
    refine ⟨(up K).comp (d.symm.toLinearMap.comp h), fun x => ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hh, LinearEquiv.symm_apply_apply]
    rfl
lemma prodInj {W Y : Type u} [AddCommGroup W] [AddCommGroup Y] [Module (R K) W] [Module (R K) Y]
    (hW : Module.Injective (R K) W) (hY : Module.Injective (R K) Y) : Module.Injective (R K) (W × Y) where
  out X X' _ _ _ _ f hf g := by
    obtain ⟨p,hp⟩ := hW.out f hf ((LinearMap.fst (R K) W Y).comp g)
    obtain ⟨q,hq⟩ := hY.out f hf ((LinearMap.snd (R K) W Y).comp g)
    exact ⟨p.prod q, fun x => Prod.ext (hp x) (hq x)⟩
lemma injI : Module.Injective (R K) (I K) := prodInj K inferInstance (prodInj K inferInstance inferInstance)
lemma ia (r : R K) (p : I K) : r • p = (ua K r p.1,ua K r p.2.1,ua K r p.2.2) := rfl

def envF (r : R K) : I K := let q := rc K r; ((q.2.1,(q.1.1,0,0)),(q.2.2.1,(0,q.1.2,0)),(q.2.2.2,(0,0,q.1.2)))
def env : R K →ₗ[R K] I K where
  toFun := envF K
  map_add' r s := by simp [envF,Prod.fst_add,Prod.snd_add]
  map_smul' r s := by
    change envF K (r*s) = r • envF K s
    rw [ia K]
    simp [envF,ua,da]
lemma env_inj : Function.Injective (env K) := by
  intro r s h
  apply rc_inj K
  exact congrArg (fun p : I K => ((p.1.2.1,p.2.1.2.2.1),(p.1.1,p.2.1.1,p.2.2.1))) h
lemma env_ess (L : Submodule (R K) (I K)) (hL : (env K).range ⊓ L = ⊥) : L = ⊥ := by
  apply le_antisymm _ bot_le
  intro p hp
  have hr (x y z : K) : rv K 0 0 x y z • p ∈ (env K).range := by
    refine ⟨rv K 0 0 (ua K (rv K 0 0 x y z) p.1).1 (ua K (rv K 0 0 x y z) p.2.1).1 (ua K (rv K 0 0 x y z) p.2.2).1, ?_⟩
    change envF K _ = _
    rw [ia K]
    simp [envF,ua,da]
  have hz (x y z : K) : rv K 0 0 x y z • p = 0 := by
    have hbot : rv K 0 0 x y z • p ∈ (⊥ : Submodule (R K) (I K)) := by
      rw [← hL]
      exact ⟨hr x y z,L.smul_mem _ hp⟩
    simpa using hbot
  have hx := hz 1 0 0
  have hy := hz 0 1 0
  have hw := hz 0 0 1
  rw [ia K] at hx hy hw
  have hpr : p ∈ (env K).range := by
    refine ⟨rv K 0 0 p.1.1 p.2.1.1 p.2.2.1, ?_⟩
    change envF K _ = p
    simp [ua,da,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at hx hy hw
    simp [envF,Prod.ext_iff,hx,hy,hw]
  rw [← hL]
  exact ⟨hpr,hp⟩
lemma scaleI (c : K) (p : I K) : (algebraMap K (R K) c) • p = c • p := by
  rw [ia K, ai K]
  rcases p with ⟨⟨a,x,y,z⟩,⟨b,s,t,w⟩,d,r,q,l⟩
  simp [ua,da,smul_eq_mul]
abbrev C := cat K (I K ⧸ (env K).range)
lemma envCover : IsInjectiveEnvelope (ModuleCat.ofHom (env K)) :=
  ⟨(Module.injective_iff_injective_object _ _).1 (injI K), env_inj K,
    fun L hL => env_ess K L ((inf_comm _ _).trans hL)⟩
noncomputable def resMap {X Y : ModuleCat (R K)} (f : X →ₗ[R K] Y) : res K X →ₗ[K] res K Y :=
  ((ModuleCat.restrictScalars (algebraMap K (R K))).map (ModuleCat.ofHom f)).hom
lemma dimC : vectorDimension K (R K) (C K) = 7 := by
  let e := resMap K (X := reg K) (Y := cat K (I K)) (env K)
  let q := resMap K (X := cat K (I K)) (Y := C K) (env K).range.mkQ
  have hi : Function.Injective e := env_inj K
  have hs : Function.Surjective q := (env K).range.mkQ_surjective
  have hk : q.ker = e.range := by
    ext p
    generalize hp : (show I K from p) = t
    change (env K).range.mkQ t = 0 ↔ t ∈ (env K).range
    simp
  have he := LinearMap.finrank_range_of_inj hi
  let er := resE K (I K) (scaleI K)
  letI : FiniteDimensional K (res K (cat K (I K))) := LinearEquiv.finiteDimensional er.symm
  have hr := LinearMap.finrank_range_add_finrank_ker q
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hk, he, (re K).finrank_eq, er.finrank_eq] at hr
  change Module.finrank K (res K (C K)) = 7
  norm_num [I,U,J,V,Module.finrank_prod] at hr
  omega
end
end OMA.Ex312311

open OMA.Ex312311 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312311.main) := by
  intro h
  let K := ULift ℚ
  obtain ⟨P', Q', hP, _, _, hd⟩ := h K (R K) 1 1 le_rfl le_rfl (cat K (S K)) (cat K (S K))
    (syzOne K) (syzTwo K) ⟨Iso.refl _⟩
  obtain ⟨I', f, hf, ⟨e⟩⟩ := hP
  obtain ⟨t⟩ := quotIso (ModuleCat.ofHom (env K)) f (envCover K) hf
  have he := dimIso (K := K) (t ≪≫ e)
  have hz := hd rfl
  rw [dimS K] at hz
  change vectorDimension K (R K) (C K) = _ at he
  rw [dimC K, hz] at he
  omega
