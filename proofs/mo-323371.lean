import OMAStatements.S_mo_323371

namespace FC
open OMA.S_mo_323371
universe j i s

def A := ULift.{j} (ℚ × ℚ × ℚ × ℚ)
instance instAdd : AddCommGroup A := inferInstanceAs (AddCommGroup (ULift (ℚ × ℚ × ℚ × ℚ)))
instance instMod : Module ℚ A := inferInstanceAs (Module ℚ (ULift (ℚ × ℚ × ℚ × ℚ)))
def mk (a x y z : ℚ) : A := ULift.up (a,x,y,z)
def c (a : A) : ℚ := a.down.1
def u (a : A) : ℚ := a.down.2.1
def v (a : A) : ℚ := a.down.2.2.1
def w (a : A) : ℚ := a.down.2.2.2
lemma ext {a b : A} (h0 : c a = c b) (h1 : u a = u b) (h2 : v a = v b) (h3 : w a = w b) : a = b :=
  ULift.ext _ _ (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3)))
@[simp] lemma c_mk (a x y z : ℚ) : c (mk a x y z) = a := rfl
@[simp] lemma u_mk (a x y z : ℚ) : u (mk a x y z) = x := rfl
@[simp] lemma v_mk (a x y z : ℚ) : v (mk a x y z) = y := rfl
@[simp] lemma w_mk (a x y z : ℚ) : w (mk a x y z) = z := rfl
@[simp] lemma c_add (a b : A) : c (a+b) = c a + c b := rfl
@[simp] lemma u_add (a b : A) : u (a+b) = u a + u b := rfl
@[simp] lemma v_add (a b : A) : v (a+b) = v a + v b := rfl
@[simp] lemma w_add (a b : A) : w (a+b) = w a + w b := rfl
@[simp] lemma c_sub (a b : A) : c (a-b) = c a - c b := rfl
@[simp] lemma u_sub (a b : A) : u (a-b) = u a - u b := rfl
@[simp] lemma v_sub (a b : A) : v (a-b) = v a - v b := rfl
@[simp] lemma w_sub (a b : A) : w (a-b) = w a - w b := rfl
@[simp] lemma c_smul (r : ℚ) (a : A) : c (r • a) = r * c a := rfl
@[simp] lemma u_smul (r : ℚ) (a : A) : u (r • a) = r * u a := rfl
@[simp] lemma v_smul (r : ℚ) (a : A) : v (r • a) = r * v a := rfl
@[simp] lemma w_smul (r : ℚ) (a : A) : w (r • a) = r * w a := rfl
@[simp] lemma c_zero : c (0 : A)=0 := rfl
@[simp] lemma u_zero : u (0 : A)=0 := rfl
@[simp] lemma v_zero : v (0 : A)=0 := rfl
@[simp] lemma w_zero : w (0 : A)=0 := rfl

def m (a b : A) : A := mk (c a*c b) (c a*u b+u a*c b) (c a*v b+v a*c b)
  (c a*w b+w a*c b+u a*u b+2*u a*v b-2*v a*u b+v a*v b)
instance instMul : Mul A := ⟨m⟩
instance instOne : One A := ⟨mk 1 0 0 0⟩
instance : Ring A where
  __ := instAdd
  __ := instMul
  __ := instOne
  left_distrib a b d := by change m a (b+d) = m a b + m a d; apply ext <;> simp [m] <;> ring
  right_distrib a b d := by change m (a+b) d = m a d + m b d; apply ext <;> simp [m] <;> ring
  zero_mul a := by change m 0 a = 0; apply ext <;> simp [m]
  mul_zero a := by change m a 0 = 0; apply ext <;> simp [m]
  mul_assoc a b d := by change m (m a b) d = m a (m b d); apply ext <;> simp [m] <;> ring
  one_mul a := by change m (mk 1 0 0 0) a = a; apply ext <;> simp [m]
  mul_one a := by change m a (mk 1 0 0 0) = a; apply ext <;> simp [m]
lemma mul_def (a b : A) : a*b = m a b := rfl
lemma one_def : (1 : A) = mk 1 0 0 0 := rfl
instance : Algebra ℚ A := Algebra.ofModule (A := A) (R := ℚ)
  (fun r a b => by simp only [mul_def]; apply ext <;> simp [m] <;> ring)
  (fun r a b => by simp only [mul_def]; apply ext <;> simp [m] <;> ring)
instance : FiniteDimensional ℚ A := inferInstanceAs (FiniteDimensional ℚ (ULift (ℚ × ℚ × ℚ × ℚ)))

def x : A := mk 0 1 0 0
def y : A := mk 0 0 1 0
def z : A := mk 0 0 0 1
lemma decomp (a : A) : a = c a • (1 : A) + u a • x + v a • y + w a • z := by
  apply ext <;> simp [one_def,x,y,z]
@[simp] lemma xx : (x : A)*x=z := by apply ext <;> norm_num [mul_def,m,x,z]
@[simp] lemma yy : (y : A)*y=z := by apply ext <;> norm_num [mul_def,m,y,z]
@[simp] lemma xy : (x : A)*y=(2:ℚ) • z := by apply ext <;> norm_num [mul_def,m,x,y,z]
@[simp] lemma yx : (y : A)*x=(-2:ℚ) • z := by
  apply ext <;> simp only [mul_def,m,x,y,z,c_mk,u_mk,v_mk,w_mk,c_smul,u_smul,v_smul,w_smul] <;> ring
@[simp] lemma zx : (z : A)*x=0 := by apply ext <;> simp [mul_def,m,x,z]
@[simp] lemma zy : (z : A)*y=0 := by apply ext <;> simp [mul_def,m,y,z]

instance : Module (ULift.{i} ℚ) A := Module.compHom A ULift.ringEquiv.toRingHom
instance : Algebra (ULift.{i} ℚ) A := Algebra.ofModule (A := A) (R := ULift.{i} ℚ)
  (fun r a b => by change (r.down • a) * b = r.down • (a*b); exact smul_mul_assoc _ _ _)
  (fun r a b => by change a * (r.down • b) = r.down • (a*b); exact mul_smul_comm _ _ _)
instance : FiniteDimensional (ULift.{i} ℚ) A.{j} := Module.Finite.of_restrictScalars_finite ℚ _ _

noncomputable def pairing (b : A.{j}) : Module.Dual (ULift.{i} ℚ) A.{j} where
  toFun a := ULift.up (w (a*b))
  map_add' a a' := by apply ULift.ext; simp [add_mul]
  map_smul' r a := by apply ULift.ext; change w ((r.down • a)*b) = r.down * w (a*b); rw [smul_mul_assoc,w_smul]
noncomputable def dualMap : A.{j} →ₗ[ULift.{i} ℚ] Module.Dual (ULift.{i} ℚ) A.{j} where
  toFun := pairing
  map_add' a b := by apply LinearMap.ext; intro t; apply ULift.ext; change w (t*(a+b)) = w (t*a) + w (t*b); simp [mul_add]
  map_smul' r a := by apply LinearMap.ext; intro t; apply ULift.ext; change w (t*(r.down • a)) = r.down * w (t*a); rw [mul_smul_comm,w_smul]
lemma frobenius : HasFrobeniusDuality (ULift.{i} ℚ) A.{j} := by
  let d : A.{j} →ₗ[ULift.{i} ℚ] Module.Dual (ULift.{i} ℚ) A.{j} := dualMap
  have eval {a b : A.{j}} (h : d a = d b) (t : A.{j}) : w (t*a) = w (t*b) :=
    congrArg (fun f : Module.Dual (ULift.{i} ℚ) A => (f t).down) h
  have inj : Function.Injective d := by
    intro a b h
    have h0 := eval h z
    have h1 := eval h x
    have h2 := eval h y
    have h3 := eval h 1
    simp [mul_def,m,x,y,z,one_def] at h0 h1 h2 h3
    exact ext h0 (by linarith) (by linarith) h3
  have surj : Function.Surjective d := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [show Module.finrank (ULift.{i} ℚ) (Module.Dual (ULift.{i} ℚ) A.{j}) = Module.finrank (ULift.{i} ℚ) A.{j} by simp]
    exact (LinearEquiv.ofInjective d inj).finrank_eq.le
  refine ⟨LinearEquiv.ofBijective d ⟨inj,surj⟩,?_⟩
  intro a b t
  change ULift.up (w (t*(a*b))) = ULift.up (w ((t*a)*b))
  rw [mul_assoc]

section
variable {R : Type*} [Ring R] {P Q M : Type*} [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]
def Small (S : Submodule R P) : Prop := ∀ U : Submodule R P, U ⊔ S = ⊤ → U = ⊤
lemma lift_surj (f : P →ₗ[R] M) (g : Q →ₗ[R] M) (i : P →ₗ[R] Q)
    (hf : Function.Surjective f) (hg : Small g.ker) (hi : g.comp i = f) : Function.Surjective i := by
  apply LinearMap.range_eq_top.mp
  apply hg
  apply top_unique
  intro x _
  obtain ⟨p,hp⟩ := hf (g x)
  apply Submodule.mem_sup.mpr
  refine ⟨i p, ⟨p,rfl⟩, x - i p, ?_, by abel⟩
  have he : g (i p) = f p := DFunLike.congr_fun hi p
  rw [LinearMap.mem_ker, map_sub, he, hp, sub_self]
lemma cover_eq (f : P →ₗ[R] M) (g : Q →ₗ[R] M) [Module.Projective R P]
    [Module.Projective R Q] (hf : Function.Surjective f) (hg : Function.Surjective g)
    (sf : Small f.ker) (sg : Small g.ker) : Nonempty (f.ker ≃ₗ[R] g.ker) := by
  obtain ⟨i,hi⟩ := Module.projective_lifting_property g f hg
  have hsur := lift_surj f g i hf sg hi
  obtain ⟨j,hj⟩ := Module.projective_lifting_property i (LinearMap.id : Q →ₗ[R] Q) hsur
  have hjsur : Function.Surjective j := lift_surj g f j hg sf (by
    calc
      f.comp j = (g.comp i).comp j := by rw [hi]
      _ = g := by rw [LinearMap.comp_assoc,hj,LinearMap.comp_id])
  have hinj : Function.Injective i := by
    intro a b hab
    obtain ⟨x,rfl⟩ := hjsur a
    obtain ⟨y,rfl⟩ := hjsur b
    have he (t : Q) : i (j t) = t := DFunLike.congr_fun hj t
    rw [he,he] at hab
    rw [hab]
  let ii : f.ker →ₗ[R] g.ker := (i.comp f.ker.subtype).codRestrict g.ker (fun a => by
    change g (i a) = 0
    rw [show g (i a) = f a from DFunLike.congr_fun hi (a : P)]
    exact a.property)
  refine ⟨LinearEquiv.ofBijective ii ⟨?_, ?_⟩⟩
  · intro a b hab
    exact Subtype.ext (hinj (congrArg (fun t : g.ker => (t : Q)) hab))
  · intro a
    obtain ⟨x,hx⟩ := hsur a
    have he : f x = g (i x) := (DFunLike.congr_fun hi x).symm
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    rw [LinearMap.mem_ker, he, hx]
    exact a.property
lemma small_sup [Algebra ℚ R] [Module ℚ P] [IsScalarTower ℚ R P]
    {D : Submodule ℚ P} (h : ∀ U : Submodule R P, U.restrictScalars ℚ ⊔ D = ⊤ → U = ⊤)
    {S : Submodule R P} (hs : S.restrictScalars ℚ ≤ D) : Small S := by
  intro U hu
  apply h U
  apply top_unique
  intro a _
  have ha : a ∈ U ⊔ S := by rw [hu]; trivial
  obtain ⟨u,hu,s,hs',rfl⟩ := Submodule.mem_sup.mp ha
  exact Submodule.mem_sup.mpr ⟨u,hu,s,hs hs',rfl⟩
end

section
variable {R : Type*} [Ring R] [Algebra ℚ R] {M : Type*} [AddCommGroup M] [Module R M]
  [Module ℚ M] [IsScalarTower ℚ R M] [FiniteDimensional ℚ M]
lemma to_free_cover (D : Submodule ℚ M) (π : R →ₗ[ℚ] ℚ)
    (hπ : ∀ a m, a • m - π a • m ∈ D) (hp : ∀ r : ℚ, π (algebraMap ℚ R r) = r)
    (smallM : ∀ U : Submodule R M, U.restrictScalars ℚ ⊔ D = ⊤ → U = ⊤) :
    ∃ f : (Fin (Module.finrank ℚ (M ⧸ D)) → R) →ₗ[R] M, Function.Surjective f ∧
      ∀ a ∈ f.ker, ∀ i, π (a i) = 0 := by
  classical
  let ι := Fin (Module.finrank ℚ (M ⧸ D))
  let b := Module.finBasis ℚ (M ⧸ D)
  choose v hv using fun i : ι => D.mkQ_surjective (b i)
  let f : (ι → R) →ₗ[R] M :=
    { toFun := fun a => ∑ i, a i • v i
      map_add' := fun a b => by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Pi.smul_apply,mul_smul,Finset.smul_sum,smul_eq_mul] }
  have hfq (a : ι → R) : D.mkQ (f a) = ∑ i, π (a i) • b i := by
    change D.mkQ (∑ i, a i • v i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hh : D.mkQ (a i • v i) = D.mkQ (π (a i) • v i) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hπ _ _)
    rw [hh, map_smul, hv]
  refine ⟨f, LinearMap.range_eq_top.mp (smallM _ ?_), ?_⟩
  · apply top_unique
    intro m _
    let a : ι → R := fun i => algebraMap ℚ R ((b.repr (D.mkQ m)) i)
    have eq : D.mkQ (f a) = D.mkQ m := by
      rw [hfq]
      simpa only [a,hp] using b.sum_repr (D.mkQ m)
    refine Submodule.mem_sup.mpr ⟨f a, ⟨a,rfl⟩, m - f a, ?_, by abel⟩
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change D.mkQ (m - f a) = 0
    rw [map_sub,eq,sub_self]
  · intro a ha i
    have e : ∑ i, π (a i) • b i = 0 := by rw [← hfq, LinearMap.mem_ker.mp ha, map_zero]
    have eq := congrArg (fun t => b.repr t i) e
    simpa [map_sum, Finsupp.single_apply] using eq
end

section
variable {M N : Type*} [AddCommGroup M] [Module A.{j} M] [Module ℚ M] [IsScalarTower ℚ A.{j} M]
variable [AddCommGroup N] [Module A.{j} N] [Module ℚ N] [IsScalarTower ℚ A.{j} N]
def act (a : A.{j}) : M →ₗ[ℚ] M where
  toFun m := a • m
  map_add' := smul_add a
  map_smul' r m := smul_comm a r m
@[simp] lemma act_val (a : A.{j}) (m : M) : act a m = a • m := rfl

def red (M : Type*) [AddCommGroup M] [Module A.{j} M] [Module ℚ M] [IsScalarTower ℚ A.{j} M] : Submodule ℚ M :=
  (act x).range ⊔ (act y).range
lemma red_mem (m : M) : m ∈ red M ↔ ∃ a b : M, m = (x : A.{j}) • a + (y : A.{j}) • b := by
  simp only [red,Submodule.mem_sup,LinearMap.mem_range,act_val]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,h⟩
    exact ⟨a,b,h.symm⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
lemma rad_small (U : Submodule A.{j} M) (h : U.restrictScalars ℚ ⊔ red M = ⊤) : U = ⊤ := by
  have dec (m : M) : ∃ a ∈ U, ∃ b d : M, m = a + ((x : A.{j}) • b + (y : A.{j}) • d) := by
    have hm : m ∈ U.restrictScalars ℚ ⊔ red M := by rw [h]; trivial
    obtain ⟨a,ha,r,hr,he⟩ := Submodule.mem_sup.mp hm
    obtain ⟨b,d,rfl⟩ := (red_mem _).mp hr
    exact ⟨a,ha,b,d,he.symm⟩
  have hz (m : M) : (z : A.{j}) • m ∈ U := by
    obtain ⟨a,ha,b,d,he⟩ := dec m
    rw [he, smul_add,smul_add,← mul_smul,← mul_smul,zx,zy,zero_smul,zero_smul,add_zero,add_zero]
    exact U.smul_mem z ha
  have hxy' (m : M) : (x : A.{j}) • m ∈ U ∧ (y : A.{j}) • m ∈ U := by
    obtain ⟨a,ha,b,d,he⟩ := dec m
    constructor
    · rw [he, smul_add,smul_add,← mul_smul,← mul_smul,xx,xy,smul_assoc]
      exact U.add_mem (U.smul_mem x ha) (U.add_mem (hz b) ((U.restrictScalars ℚ).smul_mem _ (hz d)))
    · rw [he, smul_add,smul_add,← mul_smul,← mul_smul,yx,yy,smul_assoc]
      exact U.add_mem (U.smul_mem y ha) (U.add_mem ((U.restrictScalars ℚ).smul_mem _ (hz b)) (hz d))
  apply top_unique
  intro m _
  obtain ⟨a,ha,b,d,he⟩ := dec m
  rw [he]
  exact U.add_mem ha (U.add_mem (hxy' b).1 (hxy' d).2)
lemma map_red (f : M →ₗ[A.{j}] N) (hf : Function.Surjective f) :
    (red M).map (f.restrictScalars ℚ) = red N := by
  ext m
  simp only [Submodule.mem_map,red_mem,LinearMap.restrictScalars_apply]
  constructor
  · rintro ⟨_,⟨a,b,rfl⟩,rfl⟩
    exact ⟨f a,f b,by rw [map_add,map_smul,map_smul]⟩
  · rintro ⟨a,b,rfl⟩
    obtain ⟨p,rfl⟩ := hf a
    obtain ⟨q,rfl⟩ := hf b
    exact ⟨_,⟨p,q,rfl⟩,by rw [map_add,map_smul,map_smul]⟩
noncomputable def sz (M : Type*) [AddCommGroup M] [Module A.{j} M] [Module ℚ M] [IsScalarTower ℚ A.{j} M] :=
  (Module.finrank ℚ M, Module.finrank ℚ (red M))
lemma sz_equiv (e : M ≃ₗ[A.{j}] N) : sz M = sz N := by
  apply Prod.ext
  · exact (e.restrictScalars ℚ).finrank_eq
  change Module.finrank ℚ (red M) = Module.finrank ℚ (red N)
  rw [← map_red e.toLinearMap e.surjective]
  let f := (e.restrictScalars ℚ).toLinearMap.comp (red M).subtype
  have h : f.range = (red M).map (e.toLinearMap.restrictScalars ℚ) := by
    ext t
    change (∃ s : red M, e s = t) ↔ (∃ s ∈ red M, e s = t)
    exact ⟨fun ⟨s,h⟩ => ⟨s,s.2,h⟩,fun ⟨s,hs,h⟩ => ⟨⟨s,hs⟩,h⟩⟩
  rw [← h]
  exact (LinearEquiv.ofInjective f (e.injective.comp Subtype.val_injective)).finrank_eq
lemma action_diff (a : A.{j}) (t : M) : a • t - c a • t ∈ red M := by
  have h := congrArg (fun a : A.{j} => a • t) (decomp a)
  simp only [add_smul, smul_assoc, one_smul] at h
  refine (red_mem _).2 ⟨u a • t + w a • ((x : A.{j}) • t), v a • t, ?_⟩
  rw [smul_add, smul_comm (x : A.{j}) (u a), smul_comm (x : A.{j}) (w a), ← mul_smul, xx,
    smul_comm (y : A.{j}) (v a), h]
  abel
end

lemma const_decomp (a : A) (h : c a = 0) :
    a = x * mk (u a) (w a) 0 0 + y * mk (v a) 0 0 0 := by
  apply ext <;> simp [mul_def,m,x,y,h]
lemma triple_of_const (a : A) (ha : c a = 0) :
    (c (x*a)=0 ∧ u (x*a)=0 ∧ v (x*a)=0) ∧
    (c (y*a)=0 ∧ u (y*a)=0 ∧ v (y*a)=0) ∧ z*a=0 := by
  refine ⟨by simp [mul_def,m,x,ha],by simp [mul_def,m,y,ha],?_⟩
  apply ext <;> simp [mul_def,m,z,ha]
def cLin : A.{j} →ₗ[ℚ] ℚ where
  toFun := c
  map_add' := c_add
  map_smul' := c_smul
lemma cAlg (r : ℚ) : cLin (algebraMap ℚ A.{j} r)=r := by
  change c (r • (1 : A.{j})) = r
  simp [one_def]
lemma rankA : Module.finrank ℚ A.{j} = 4 := by
  let e : A.{j} ≃ₗ[ℚ] (ℚ × ℚ × ℚ × ℚ) :=
    { toFun := ULift.down, invFun := ULift.up, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq]
  norm_num [Module.finrank_prod]

lemma mkcover {M : Type j} [AddCommGroup M] [Module A.{j} M] [Module ℚ M] [IsScalarTower ℚ A.{j} M]
    [FiniteDimensional ℚ M] :
    ∃ f : (Fin (Module.finrank ℚ (M ⧸ red M)) → A.{j}) →ₗ[A.{j}] M,
    Function.Surjective f ∧ Small f.ker ∧
    Module.finrank ℚ (red f.ker) ≤ Module.finrank ℚ (M ⧸ red M) ∧
    ∀ a : f.ker, (z : A.{j}) • a = 0 := by
  obtain ⟨f,hf,hc⟩ := to_free_cover (red M) cLin action_diff cAlg rad_small
  let n := Module.finrank ℚ (M ⧸ red M)
  have hh (a : f.ker) (i : Fin n) : c (a.1 i)=0 := hc a a.2 i
  refine ⟨f,hf,small_sup rad_small ?_,?_,?_⟩
  · intro a ha
    apply (red_mem _).mpr
    refine ⟨fun i => mk (u (a i)) (w (a i)) 0 0, fun i => mk (v (a i)) 0 0 0, ?_⟩
    funext i
    exact const_decomp _ (hc a ha i)
  · let g : red f.ker →ₗ[ℚ] (Fin n → ℚ) :=
      {toFun := fun a i => w (a.1.1 i), map_add' := fun a b => funext fun i => w_add _ _,
       map_smul' := fun r a => funext fun i => w_smul _ _}
    have prop (a : red f.ker) (i : Fin n) : c (a.1.1 i)=0 ∧ u (a.1.1 i)=0 ∧ v (a.1.1 i)=0 := by
      obtain ⟨b,d,he⟩ := (red_mem a.1).1 a.2
      have he' : a.1.1 i = x*b.1 i + y*d.1 i := congrArg (fun t : f.ker => t.1 i) he
      rw [he']
      obtain ⟨⟨h1,h2,h3⟩,_,_⟩ := triple_of_const _ (hh b i)
      obtain ⟨_,⟨h4,h5,h6⟩,_⟩ := triple_of_const _ (hh d i)
      simp [h1,h2,h3,h4,h5,h6]
    have inj : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      funext i
      obtain ⟨a1,a2,a3⟩ := prop a i
      obtain ⟨b1,b2,b3⟩ := prop b i
      exact ext (a1.trans b1.symm) (a2.trans b2.symm) (a3.trans b3.symm) (congrFun hab i)
    simpa [Module.finrank_pi_fintype,n] using LinearMap.finrank_le_finrank_of_injective inj
  · intro a
    apply Subtype.ext
    funext i
    exact (triple_of_const _ (hh a i)).2.2

lemma erank {R : Type j} [Ring R] [Algebra ℚ R] {F : Type j} [AddCommGroup F] [Module R F]
    [Module ℚ F] [IsScalarTower ℚ R F] (K : Submodule R F) :
    Module.finrank ℚ ↥(K.restrictScalars ℚ) = Module.finrank ℚ ↥K := by
  let e : ↥(K.restrictScalars ℚ) ≃ₗ[ℚ] ↥K :=
    { toFun := fun a => ⟨a.1,a.2⟩, invFun := fun a => ⟨a.1,a.2⟩,
      left_inv := fun a => rfl, right_inv := fun a => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact e.finrank_eq

def st (a b : ℕ × ℕ) : Prop := b.1 + a.1 = 4*(a.1-a.2) ∧ b.2 ≤ a.1-a.2
lemma step_sz {M N P : Type j} [AddCommGroup M] [Module A.{j} M] [Module ℚ M] [IsScalarTower ℚ A.{j} M]
    [AddCommGroup N] [Module A.{j} N] [Module ℚ N] [IsScalarTower ℚ A.{j} N]
    [AddCommGroup P] [Module A.{j} P] [Module.Projective A.{j} P] [FiniteDimensional ℚ M]
    (p : P →ₗ[A.{j}] M) (hp : Function.Surjective p) (hs : Small p.ker) (ep : N ≃ₗ[A.{j}] p.ker) :
    st (sz M) (sz N) ∧ ∀ a : N, (z : A.{j}) • a = 0 := by
  obtain ⟨f,hf,hfs,hred,hz⟩ := mkcover (M := M)
  obtain ⟨e⟩ := cover_eq p f hp hf hs hfs
  have hr := sz_equiv (ep.trans e)
  rw [hr]
  refine ⟨?_, fun a => (ep.trans e).injective (by rw [map_smul,hz,map_zero])⟩
  have hd := LinearMap.finrank_range_add_finrank_ker (f.restrictScalars ℚ)
  have hrange : (f.restrictScalars ℚ).range = ⊤ := LinearMap.range_eq_top.mpr hf
  have hker : (f.restrictScalars ℚ).ker = f.ker.restrictScalars ℚ := rfl
  rw [hrange, finrank_top, hker, erank f.ker, Module.finrank_pi_fintype] at hd
  have hq := Submodule.finrank_quotient (R := ℚ) (red M)
  simp only [st,sz]
  constructor
  · rw [← hq]
    simpa [rankA, Nat.add_comm, Nat.mul_comm] using hd
  · rw [← hq]; exact hred

instance catMod (M : ModuleCat.{j} A.{j}) : Module ℚ ↥M := Module.restrictScalars ℚ A.{j} ↥M
instance catTower (M : ModuleCat.{j} A.{j}) : IsScalarTower ℚ A.{j} ↥M := IsScalarTower.restrictScalars ℚ A.{j} ↥M
lemma cycle_size (n : ℕ) (hn : 0<n) (a : Fin (n+1) → ℕ × ℕ)
    (h : ∀ i : Fin n, st (a i.castSucc) (a i.succ)) (hl : a (Fin.last n) = a 0)
    (hle : ∀ i, (a i).2 ≤ (a i).1) : (a 0).1 ≤ 2*(a 0).2 := by
  by_contra! hbad
  have aux (k : ℕ) (hk : k≤n) : (a ⟨k,by omega⟩).1 > 2*(a ⟨k,by omega⟩).2 ∧
      (a ⟨k,by omega⟩).1 - (a ⟨k,by omega⟩).2 ≥ (a 0).1 - (a 0).2 + k := by
    induction k with
    | zero =>
      change (a 0).1 > 2*(a 0).2 ∧ (a 0).1 - (a 0).2 ≥ (a 0).1 - (a 0).2 + 0
      exact ⟨hbad, by simp⟩
    | succ k ih =>
      obtain ⟨ha,hb⟩ := ih (by omega)
      have hh := h ⟨k, by omega⟩
      change st (a ⟨k,by omega⟩) (a ⟨k+1,by omega⟩) at hh
      obtain ⟨hc,hd⟩ := hh
      have hle' := hle ⟨k, by omega⟩
      omega
  have he := (aux n le_rfl).2
  change (a (Fin.last n)).1 - (a (Fin.last n)).2 ≥ _ at he
  rw [hl] at he
  omega
lemma per_sz (M : Type j) [AddCommGroup M] [Module A.{j} M] [Module ℚ M] [IsScalarTower ℚ A.{j} M]
    (h : IsSyzygyPeriodic (ModuleCat.of A.{j} M)) : (sz M).1 ≤ 2*(sz M).2 ∧ ∀ a : M, (z : A.{j}) • a = 0 := by
  obtain ⟨n,hn,X,fi,⟨e0⟩,⟨en⟩,hs⟩ := h
  let (i : Fin (n+1)) : Module.Finite A.{j} ↥(X i) := fi i
  let (i : Fin (n+1)) : FiniteDimensional ℚ ↥(X i) := Module.Finite.trans A.{j} _
  have hStep (i : Fin n) : st (sz ↥(X i.castSucc)) (sz ↥(X i.succ)) ∧ ∀ a : X i.succ, (z : A.{j}) • a = 0 := by
    obtain ⟨P,p,_,pr,hp,hsmall,⟨e⟩⟩ := hs i
    let _ := pr
    exact step_sz p hp hsmall e
  have h0 := sz_equiv (show ↥(X 0) ≃ₗ[A.{j}] M from e0)
  have hlast := sz_equiv (show ↥(X (Fin.last n)) ≃ₗ[A.{j}] M from en)
  constructor
  · rw [← h0]
    apply cycle_size n hn (fun i => sz ↥(X i)) (fun i => (hStep i).1) (hlast.trans h0.symm)
    intro i
    exact Submodule.finrank_le (red ↥(X i))
  · intro a
    let i : Fin n := ⟨n-1,by omega⟩
    have hi : i.succ = Fin.last n := Fin.ext (by simp [i]; omega)
    have hz := (hStep i).2
    rw [hi] at hz
    change ↥(X (Fin.last n)) ≃ₗ[A.{j}] M at en
    rw [← en.apply_symm_apply a, ← map_smul, hz, map_zero]

lemma sqsum {a b : ℚ} (h : ¬ (a = 0 ∧ b = 0)) : a^2+b^2 ≠ 0 := by
  intro e
  apply h
  constructor
  · by_contra hne
    linarith [sq_pos_of_ne_zero hne, sq_nonneg b]
  · by_contra hne
    linarith [sq_pos_of_ne_zero hne, sq_nonneg a]
def rot (p : ℚ × ℚ) : ℚ × ℚ := (2*p.1-p.2,p.1+2*p.2)
lemma rot_ne {p : ℚ × ℚ} (hp : p ≠ 0) : rot p ≠ 0 := by
  intro e
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  change 2*p.1-p.2=0 at h1
  change p.1+2*p.2=0 at h2
  apply hp
  exact Prod.ext (show p.1=0 by linarith) (show p.2=0 by linarith)
def reim : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => (2*(reim n).1-(reim n).2,(reim n).1+2*(reim n).2)
lemma modrot (n : ℕ) : ((reim n).1 : ZMod 5) + 2*((reim n).2 : ZMod 5) = (4 : ZMod 5)^n ∧
    ((reim n).1 : ZMod 5) - 2*((reim n).2 : ZMod 5) = (0 : ZMod 5)^n := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  induction n with
  | zero => simp [reim]
  | succ n ih =>
    obtain ⟨hp,hm⟩ := ih
    constructor
    · simp only [reim, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat, pow_succ']
      calc
        _ = 4 * (((reim n).1 : ZMod 5)+2*((reim n).2 : ZMod 5)) - 5*((reim n).2 : ZMod 5) := by ring
        _ = _ := by simp [hp,h5]
    · simp only [reim, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat, pow_succ']
      calc
        _ = -5*((reim n).2 : ZMod 5) := by ring
        _ = _ := by rw [neg_eq_zero.mpr h5]; simp
lemma im_ne {n : ℕ} (hn : 0<n) : (reim n).2 ≠ 0 := by
  intro he
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hp,hm⟩ := modrot n
  rw [he, Int.cast_zero, mul_zero, add_zero] at hp
  rw [he, Int.cast_zero, mul_zero, sub_zero, zero_pow (Nat.ne_of_gt hn)] at hm
  exact (pow_ne_zero n (by decide : (4 : ZMod 5) ≠ 0)) (hp.symm.trans hm)
lemma rot_iter (n : ℕ) (p : ℚ × ℚ) : rot^[n] p =
    ((reim n).1*p.1-(reim n).2*p.2, (reim n).2*p.1+(reim n).1*p.2) := by
  induction n with
  | zero => simp [reim]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [reim, rot, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
    exact Prod.ext (by ring) (by ring)
lemma rot_not_same {n : ℕ} (hn : 0<n) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (rot^[n] p).1 * p.2 - (rot^[n] p).2 * p.1 ≠ 0 := by
  rw [rot_iter]
  change ((reim n).1*p.1-(reim n).2*p.2)*p.2 - ((reim n).2*p.1+(reim n).1*p.2)*p.1 ≠ 0
  have hh : ((reim n).1*p.1-(reim n).2*p.2)*p.2 - ((reim n).2*p.1+(reim n).1*p.2)*p.1 =
      -((reim n).2 : ℚ) * (p.1^2 + p.2^2) := by ring
  rw [hh]
  exact mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (im_ne hn))) (sqsum fun ⟨h1,h2⟩ => hp (Prod.ext h1 h2))

def L (p : ℚ × ℚ) : Submodule A A where
  carrier := {a | c a = 0 ∧ u a * p.2 = v a * p.1}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change c a = 0 ∧ u a * p.2 = v a * p.1 at ha
    change c b = 0 ∧ u b * p.2 = v b * p.1 at hb
    change c (a+b) = 0 ∧ u (a+b) * p.2 = v (a+b) * p.1
    simp [ha.1,hb.1,add_mul,ha.2,hb.2]
  smul_mem' r a ha := by
    change c a = 0 ∧ u a * p.2 = v a * p.1 at ha
    change c (r*a) = 0 ∧ u (r*a) * p.2 = v (r*a) * p.1
    simp [mul_def,m,ha.1,mul_assoc,ha.2]
lemma lm (p : ℚ × ℚ) (a : A) : a ∈ L p ↔ c a = 0 ∧ u a * p.2 = v a * p.1 := Iff.rfl

def gen (p : ℚ × ℚ) (t : ℚ) : A := mk 0 p.1 p.2 t
lemma gen_mem (p : ℚ × ℚ) (t : ℚ) : gen p t ∈ (L p : Submodule A A) := by
  simp [lm,gen,mul_comm]
lemma propvec {p : ℚ × ℚ} (hp : p ≠ 0) {s t : ℚ} (h : s*p.2=t*p.1) :
    ∃ r : ℚ, s=r*p.1 ∧ t=r*p.2 := by
  by_cases h1 : p.1=0
  · have h2 : p.2 ≠ 0 := fun e => hp (Prod.ext h1 e)
    have hs : s = 0 := by simpa [h1,h2] using h
    refine ⟨t/p.2, by simp [hs,h1], ?_⟩
    field_simp
  · refine ⟨s/p.1, ?_, ?_⟩
    · field_simp
    · field_simp
      exact h.symm
lemma mul_surj_line {p : ℚ × ℚ} (hp : p ≠ 0) (t : ℚ) (a : L.{j} p) :
    ∃ b : A.{j}, b * gen p t = (a : A) := by
  obtain ⟨hc,he⟩ := (lm _ _).1 a.2
  obtain ⟨r,hu,hv⟩ := propvec hp he
  by_cases h1 : p.1+2*p.2=0
  · have h2 : p.2-2*p.1 ≠ 0 := by
      intro h2
      apply hp
      exact Prod.ext (show p.1=0 by linarith) (show p.2=0 by linarith)
    refine ⟨mk r 0 ((w a-r*t)/(p.2-2*p.1)) 0, ?_⟩
    apply ext <;> simp [mul_def,m,gen,hc,hu,hv]
    field_simp; ring
  · refine ⟨mk r ((w a-r*t)/(p.1+2*p.2)) 0 0, ?_⟩
    apply ext <;> simp [mul_def,m,gen,hc,hu,hv]
    field_simp; ring

def linecover (p : ℚ × ℚ) : A.{j} →ₗ[A.{j}] L.{j} p where
  toFun r := ⟨r * gen p 0, (L p).smul_mem r (gen_mem p 0)⟩
  map_add' a b := by apply Subtype.ext; exact add_mul _ _ _
  map_smul' r a := by apply Subtype.ext; exact mul_assoc _ _ _
lemma lineker {p : ℚ × ℚ} (hp : p ≠ 0) : (linecover p).ker = L.{j} (rot p) := by
  ext a
  rw [lm,LinearMap.mem_ker]
  constructor
  · intro h
    have e : a * gen p 0 = 0 := congrArg Subtype.val h
    have hu := congrArg u e
    have hv := congrArg v e
    have hw := congrArg w e
    simp [mul_def,m,gen] at hu hv hw
    have hc : c a = 0 := by
      by_contra h0
      exact hp (Prod.ext (hu.resolve_left h0) (hv.resolve_left h0))
    refine ⟨hc,?_⟩
    dsimp [rot]
    linear_combination hw
  · rintro ⟨hc,hw⟩
    apply Subtype.ext
    change a * gen p 0 = 0
    apply ext <;> simp [mul_def,m,gen,hc]
    dsimp [rot] at hw
    linear_combination hw
lemma line_surj {p : ℚ × ℚ} (hp : p ≠ 0) : Function.Surjective (linecover.{j} p) := by
  intro a
  obtain ⟨b,hb⟩ := mul_surj_line hp 0 a
  exact ⟨b,Subtype.ext hb⟩
lemma line_small {p : ℚ × ℚ} (hp : p ≠ 0) : Small (linecover.{j} p).ker := by
  apply small_sup rad_small
  intro a ha
  have hc : c a = 0 := (lm _ _).1 (lineker hp ▸ ha) |>.1
  exact (red_mem a).2 ⟨_,_,const_decomp a hc⟩
lemma line_iso {p q : ℚ × ℚ} (hp : p ≠ 0) (e : L.{j} p ≃ₗ[A.{j}] L.{j} q) :
    p.1*q.2 = p.2*q.1 := by
  let g : L.{j} p := ⟨gen p 0,gen_mem p 0⟩
  let b : L.{j} q := e g
  obtain ⟨hb0,hb⟩ := (lm _ _).1 b.2
  have hnp : ¬ (u b = 0 ∧ v b = 0) := by
    rintro ⟨ha,hb'⟩
    have h (r s : ℚ) : (mk 0 r s 0 : A.{j}) • b = 0 := by
      apply Subtype.ext
      change mk 0 r s 0 * (b : A) = 0
      apply ext <;> simp [mul_def,m,ha,hb',hb0]
    have killer (r s : ℚ) : (mk 0 r s 0 : A.{j}) • g = 0 := by
      apply e.injective
      rw [map_smul, map_zero]
      exact h r s
    have h1 := congrArg (fun t : L.{j} p => w (t : A)) (killer 1 0)
    have h2 := congrArg (fun t : L.{j} p => w (t : A)) (killer 0 1)
    change w (mk 0 1 0 0 * gen p 0) = 0 at h1
    change w (mk 0 0 1 0 * gen p 0) = 0 at h2
    simp [mul_def,m,gen] at h1 h2
    exact hp (Prod.ext (show p.1=0 by linarith) (show p.2=0 by linarith))
  have hkill : (gen (rot p) 0 : A.{j}) • g = 0 := by
    have hk : gen (rot p) 0 ∈ (linecover p).ker := by rw [lineker hp]; exact gen_mem _ _
    exact (LinearMap.mem_ker.mp hk : linecover p (gen (rot p) 0) = 0)
  have hh : (gen (rot p) 0 : A.{j}) • b = 0 := by
    change _ • e g = 0
    rw [← map_smul, hkill, map_zero]
  have hh' := congrArg (fun t : L.{j} q => w (t : A)) hh
  change w (gen (rot p) 0 * (b : A)) = 0 at hh'
  simp [mul_def,m,gen,rot,hb0] at hh'
  have hbp : u b * p.2 = v b * p.1 := by linear_combination -hh'/5
  obtain ⟨r,h₁,h₂⟩ := propvec hp hbp
  have hr : r ≠ 0 := by intro h; apply hnp; simp [h₁,h₂,h]
  apply mul_left_cancel₀ hr
  simpa [h₁,h₂,mul_assoc] using hb

lemma not_per_line {p : ℚ × ℚ} (hp : p ≠ 0) : ¬ IsSyzygyPeriodic (ModuleCat.of A.{j} ↥(L.{j} p)) := by
  rintro ⟨n,hn,X,_,⟨e0⟩,⟨en⟩,hs⟩
  have ne (k : ℕ) : rot^[k] p ≠ 0 := by
    induction k with
    | zero => exact hp
    | succ k ih => rw [Function.iterate_succ_apply']; exact rot_ne ih
  have aux (k : ℕ) (hk : k≤n) : Nonempty (↥(X ⟨k, by omega⟩) ≃ₗ[A.{j}] ↥(L.{j} (rot^[k] p))) := by
    induction k with
    | zero => exact ⟨e0⟩
    | succ k ih =>
      let f : Fin n := ⟨k,by omega⟩
      obtain ⟨e⟩ := ih (by omega)
      change ↥(X f.castSucc) ≃ₗ[A.{j}] ↥(L.{j} (rot^[k] p)) at e
      obtain ⟨P,g,_,pr,hg,sg,⟨eg⟩⟩ := hs f
      let _ := pr
      let q := e.symm.toLinearMap.comp (linecover.{j} (rot^[k] p))
      have qker : q.ker = (linecover.{j} (rot^[k] p)).ker := by
        ext a
        simp only [LinearMap.mem_ker]
        change e.symm (linecover (rot^[k] p) a) = 0 ↔ _
        rw [← e.symm.map_zero]
        exact e.symm.injective.eq_iff
      have sq : Small q.ker := by rw [qker]; exact line_small (ne k)
      obtain ⟨h⟩ := cover_eq g q hg (e.symm.surjective.comp (line_surj (ne k))) sg sq
      have eq : q.ker = L.{j} (rot^[k+1] p) := by rw [qker,lineker (ne k),Function.iterate_succ_apply']
      exact ⟨(eg.trans h).trans (LinearEquiv.ofEq _ _ eq)⟩
  obtain ⟨e⟩ := aux n le_rfl
  change ↥(X (Fin.last n)) ≃ₗ[A.{j}] ↥(L.{j} p) at en
  have hh := line_iso hp (en.symm.trans e)
  exact rot_not_same hn hp (by linear_combination -hh)

lemma rank_line {p : ℚ × ℚ} (hp : p ≠ 0) : 2 ≤ Module.finrank ℚ (L.{j} p) := by
  let f : (ℚ × ℚ) →ₗ[ℚ] L.{j} p :=
    { toFun := fun a => ⟨mk 0 (a.1*p.1) (a.1*p.2) a.2, by rw [lm]; simp; ring⟩
      map_add' := fun a b => by apply Subtype.ext; apply ext <;> simp [add_mul]
      map_smul' := fun r a => by apply Subtype.ext; apply ext <;> simp [mul_assoc] }
  have hf : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (fun t : L.{j} p => u (t : A)) hab
    have h2 := congrArg (fun t : L.{j} p => v (t : A)) hab
    have h3 := congrArg (fun t : L.{j} p => w (t : A)) hab
    change a.1*p.1=b.1*p.1 at h1
    change a.1*p.2=b.1*p.2 at h2
    change a.2=b.2 at h3
    apply Prod.ext _ h3
    by_contra h
    have h1' : (a.1-b.1)*p.1=0 := by linear_combination h1
    have h2' : (a.1-b.1)*p.2=0 := by linear_combination h2
    exact hp (Prod.ext ((mul_eq_zero.mp h1').resolve_left (sub_ne_zero.mpr h))
      ((mul_eq_zero.mp h2').resolve_left (sub_ne_zero.mpr h)))
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hf

lemma no_ideal (N : Submodule A.{j} A.{j}) (nt : Nontrivial ↥N) : ¬ IsSyzygyPeriodic (ModuleCat.of A.{j} ↥N) := by
  intro hper
  let _ := nt
  obtain ⟨hsize,hz⟩ := per_sz ↥N hper
  have hc (a : N) : c (a : A) = 0 := by
    have he := congrArg (fun t : N => w (t : A)) (hz a)
    change w (z*(a : A)) = 0 at he
    simpa [mul_def,m,z] using he
  have xyz (t : red ↥N) : c (t.1 : A)=0 ∧ u (t.1 : A)=0 ∧ v (t.1 : A)=0 := by
    obtain ⟨b,d,he⟩ := (red_mem t.1).1 t.2
    have hh : (t.1 : A) = x*(b : A)+y*(d : A) := congrArg (fun a : N => (a : A)) he
    rw [hh]
    obtain ⟨⟨h1,h2,h3⟩,_,_⟩ := triple_of_const _ (hc b)
    obtain ⟨_,⟨h4,h5,h6⟩,_⟩ := triple_of_const _ (hc d)
    simp [h1,h2,h3,h4,h5,h6]
  let f : red ↥N →ₗ[ℚ] ℚ :=
    { toFun := fun a => w (a.1 : A), map_add' := fun _ _ => w_add _ _, map_smul' := fun _ _ => w_smul _ _ }
  have inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨a1,a2,a3⟩ := xyz a
    obtain ⟨b1,b2,b3⟩ := xyz b
    exact ext (a1.trans b1.symm) (a2.trans b2.symm) (a3.trans b3.symm) hab
  have rle : Module.finrank ℚ (red ↥N) ≤ 1 := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  change Module.finrank ℚ ↥N ≤ 2*Module.finrank ℚ (red ↥N) at hsize
  have nle : Module.finrank ℚ ↥N ≤ 2 := by omega
  have hex : ∃ a : N, ¬ (u (a : A) = 0 ∧ v (a : A)=0) := by
    by_contra! hh
    have rzero : red ↥N = ⊥ := by
      apply bot_unique
      intro t ht
      obtain ⟨b,d,he⟩ := (red_mem t).1 ht
      have e : t = 0 := by
        apply Subtype.ext
        change (t : A) = 0
        rw [show (t : A) = x*(b : A)+y*(d : A) from congrArg (fun a : N => (a : A)) he]
        apply ext <;> simp [mul_def,m,x,y,hc b,hc d,(hh b).1,(hh b).2,(hh d).1,(hh d).2]
      simp [e]
    have hpos : 0 < Module.finrank ℚ ↥N := Module.finrank_pos
    have hvan : Module.finrank ℚ ↥(red ↥N) = 0 := by rw [rzero]; simp
    exact (not_le_of_gt hpos) (hsize.trans (show 2 * Module.finrank ℚ ↥(red ↥N) ≤ 0 by rw [hvan]))
  obtain ⟨a,ha⟩ := hex
  let p : ℚ × ℚ := (u (a : A),v (a : A))
  have hp : p ≠ 0 := fun e => ha ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  have hL : L p ≤ N := by
    intro b hb
    obtain ⟨r,hr⟩ := mul_surj_line hp (w (a : A)) ⟨b,hb⟩
    have hg : gen p (w (a : A)) = (a : A) := ext (hc a).symm rfl rfl rfl
    change r * gen p (w (a : A)) = b at hr
    rw [← hr,hg]
    exact N.smul_mem r a.2
  have eq : L p = N := by
    apply Submodule.restrictScalars_injective ℚ
    exact Submodule.eq_of_le_of_finrank_le (show (L p).restrictScalars ℚ ≤ N.restrictScalars ℚ from hL)
      (nle.trans (rank_line hp))
  rw [← eq] at hper
  exact not_per_line hp hper

def d : (A.{j} × A.{j}) →ₗ[A.{j}] (A.{j} × A.{j}) where
  toFun p := (p.1*x-p.2*y, p.1*y+p.2*x)
  map_add' p q := by apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_mul] <;> abel
  map_smul' r p := by
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_sub,mul_add,mul_assoc,RingHom.id_apply]
lemma d_zero (a : A.{j} × A.{j}) : d (d a) = 0 := by
  rcases a with ⟨a,b⟩
  change ((a*x-b*y)*x-(a*y+b*x)*y,(a*x-b*y)*y+(a*y+b*x)*x) = 0
  apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero,sub_mul,add_mul,mul_assoc,xx,yy,xy,yx,mul_smul_comm] <;> module
lemma d_const_left (p : d.{j}.ker) : c p.1.1 = 0 := by
  have hh : p.1.1*x-p.1.2*y = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp p.2)
  simpa [mul_def,m,x,y] using congrArg u hh
lemma d_const_right (p : d.{j}.ker) : c p.1.2 = 0 := by
  have hh : p.1.1*x-p.1.2*y = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp p.2)
  simpa [mul_def,m,x,y] using congrArg v hh
lemma d_rel (p : d.{j}.ker) : v p.1.1 = -u p.1.2 ∧ v p.1.2 = u p.1.1 := by
  have hh : d p.1 = 0 := p.2
  have h1 := congrArg (fun t : A.{j} × A.{j} => w t.1) hh
  have h2 := congrArg (fun t : A.{j} × A.{j} => w t.2) hh
  change w (p.1.1*x-p.1.2*y) = w 0 at h1
  change w (p.1.1*y+p.1.2*x) = w 0 at h2
  simp [mul_def,m,x,y] at h1 h2
  constructor <;> linarith

def dp : (A.{j} × A.{j}) →ₗ[A.{j}] ↥(d.ker) := d.codRestrict d.ker d_zero
lemma dp_surj : Function.Surjective dp.{j} := by
  intro p
  refine ⟨(mk (u p.1.1) ((w p.1.1+2*w p.1.2)/5) 0 0,
    mk (u p.1.2) ((w p.1.2-2*w p.1.1)/5) 0 0), ?_⟩
  apply Subtype.ext
  change (mk _ _ 0 0 * x - mk _ _ 0 0 * y, mk _ _ 0 0 * y + mk _ _ 0 0 * x) = _
  apply Prod.ext <;> apply ext <;> simp [mul_def,m,x,y,d_const_left,d_const_right,(d_rel p).1,(d_rel p).2] <;> ring
lemma dpker : dp.{j}.ker = d.{j}.ker := by
  ext t
  simp only [LinearMap.mem_ker]
  exact ⟨fun h => congrArg (fun q : d.{j}.ker => q.1) h, fun h => Subtype.ext h⟩
lemma d_small : Small d.{j}.ker := by
  apply small_sup rad_small
  intro a ha
  let p : d.{j}.ker := ⟨a,ha⟩
  apply (red_mem _).2
  refine ⟨(mk (u a.1) (w a.1) 0 0,mk (u a.2) (w a.2) 0 0),
    (mk (v a.1) 0 0 0,mk (v a.2) 0 0 0),Prod.ext (const_decomp _ (d_const_left p)) (const_decomp _ (d_const_right p))⟩

def soc (p : d.{j}.ker) : Prop := u p.1.1 = 0 ∧ u p.1.2=0

def mvec (a b : ℚ) : A.{j} × A.{j} := (mk 0 0 0 a, mk 0 0 0 b)
def sa (p : d.{j}.ker) := u p.1.1 - 2*u p.1.2
def sb (p : d.{j}.ker) := u p.1.2 + 2*u p.1.1
lemma sx (p : d.{j}.ker) : ((x : A.{j}) • p).1 = mvec (sa p) (sb p) := by
  change (x*p.1.1,x*p.1.2) = _
  apply Prod.ext <;> apply ext <;> simp [mvec,sa,sb,x,mul_def,m,d_const_left,d_const_right,(d_rel p).1,(d_rel p).2] <;> ring
lemma sy (p : d.{j}.ker) : ((y : A.{j}) • p).1 = mvec (-sb p) (sa p) := by
  change (y*p.1.1,y*p.1.2) = _
  apply Prod.ext <;> apply ext <;> simp [mvec,sa,sb,y,mul_def,m,d_const_left,d_const_right,(d_rel p).1,(d_rel p).2] <;> ring
lemma soc_repr (p : d.{j}.ker) (h : soc p) : p.1 = mvec (w p.1.1) (w p.1.2) := by
  apply Prod.ext <;> apply ext <;> simp [mvec,d_const_left,d_const_right,h.1,h.2,(d_rel p).1,(d_rel p).2]
lemma soc_in (U : Submodule A.{j} d.{j}.ker) (p : d.{j}.ker) (hp : p ∈ U) (hn : ¬ soc p) (t : d.{j}.ker) (ht : soc t) : t ∈ U := by
  let a := sa p
  let b := sb p
  have hden : a^2+b^2 ≠ 0 := sqsum (by
    rintro ⟨ha,hb⟩
    change u p.1.1-2*u p.1.2=0 at ha
    change u p.1.2+2*u p.1.1=0 at hb
    exact hn ⟨by linarith,by linarith⟩)
  let r := (w t.1.1*a+w t.1.2*b)/(a^2+b^2)
  let s := (w t.1.2*a-w t.1.1*b)/(a^2+b^2)
  have he1 : r*a+s*(-b) = w t.1.1 := by dsimp [r,s]; field_simp; ring
  have he2 : r*b+s*a = w t.1.2 := by dsimp [r,s]; field_simp; ring
  have h : r • ((x : A.{j}) • p) + s • ((y : A.{j}) • p) = t := by
    apply Subtype.ext
    change r • (((x : A.{j}) • p).1) + s • (((y : A.{j}) • p).1) = t.1
    rw [sx,sy,soc_repr t ht]
    apply Prod.ext <;> apply ext <;> simp [mvec]
    · simpa only [mul_neg] using he1
    · exact he2
  rw [← h]
  let V := U.restrictScalars ℚ
  exact V.add_mem (V.smul_mem r (U.smul_mem x hp)) (V.smul_mem s (U.smul_mem y hp))

def p0 : d.{j}.ker := ⟨(x,y), by
  change (x*x-y*y,x*y+y*x) = 0
  apply Prod.ext <;> simp only [xx,yy,xy,yx,sub_self,Prod.fst_zero,Prod.snd_zero] <;> module⟩
def s0 : d.{j}.ker := ⟨(z,0),by change (z*x-0*y,z*y+0*x)=0; simp⟩
lemma s0_soc : soc s0.{j} := ⟨rfl,rfl⟩
lemma s0_ne : s0.{j} ≠ 0 := by
  intro h
  have he := congrArg (fun t : d.{j}.ker => w t.1.1) h
  norm_num [s0,z] at he
lemma p0_nsoc : ¬ soc p0.{j} := by
  intro h
  have hh : (1 : ℚ) = 0 := h.1
  norm_num at hh
lemma comp_zero {U V : Submodule A.{j} d.{j}.ker} (hUV : Disjoint U V)
    (p : d.{j}.ker) (hp : p ∈ U) (hn : ¬ soc p) : V=⊥ := by
  have hz (t : d.{j}.ker) (hU : t ∈ U) (hV : t ∈ V) : t ∈ (⊥ : Submodule A.{j} d.{j}.ker) := by
    rw [← hUV.eq_bot]
    exact ⟨hU,hV⟩
  apply bot_unique
  intro t ht
  by_cases h : soc t
  · exact hz t (soc_in U p hp hn t h) ht
  · exfalso
    apply s0_ne
    simpa using hz s0 (soc_in U p hp hn s0 s0_soc) (soc_in V t ht h s0 s0_soc)
lemma indecomp_M : IsIndecomposableModule A.{j} ↥d.{j}.ker := by
  refine ⟨⟨⟨s0,0,s0_ne⟩⟩,?_⟩
  intro U V huv
  have cp : p0.{j} ∈ U ⊔ V := by rw [huv.sup_eq_top]; trivial
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp cp
  by_cases h : soc p
  · left
    apply comp_zero huv.disjoint.symm q hq
    intro h'
    apply p0_nsoc
    rw [← he]
    exact ⟨by change u (p.1.1+q.1.1)=0; rw [u_add,h.1,h'.1,add_zero],
      by change u (p.1.2+q.1.2)=0; rw [u_add,h.2,h'.2,add_zero]⟩
  · exact Or.inr (comp_zero huv.disjoint p hp h)
lemma fin2 {R : Type j} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] (f : R × R →ₗ[R] R × R) :
    Module.Finite R f.ker := by
  let _ : Module.Finite ℚ ↥f.ker := Module.Finite.of_injective (f.ker.subtype.restrictScalars ℚ) Subtype.val_injective
  exact Module.Finite.of_restrictScalars_finite ℚ R ↥f.ker

lemma equiv_ind {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (h : IsIndecomposableModule R N) : IsIndecomposableModule R M := by
  obtain ⟨⟨⟨a,b,hab⟩⟩,hc⟩ := h
  refine ⟨⟨⟨e.symm a,e.symm b,fun eq => hab (e.symm.injective eq)⟩⟩,?_⟩
  intro U V huv
  let f := e.toLinearMap
  have s : (U.map f) ⊔ (V.map f) = ⊤ := by
    rw [← Submodule.map_sup,huv.sup_eq_top,Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]
  have d : (U.map f) ⊓ (V.map f) = ⊥ := by
    apply bot_unique
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp ha.1
    obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp ha.2
    have hxy : y = x := e.injective he
    have hx' : x ∈ V := hxy ▸ hy
    have t : x ∈ (⊥ : Submodule R M) := by rw [← huv.disjoint.eq_bot]; exact ⟨hx,hx'⟩
    have hzero : x = 0 := by simpa using t
    simp [hzero]
  have e0 (T : Submodule R M) (ht : T.map f = ⊥) : T = ⊥ :=
    Submodule.map_injective_of_injective e.injective (ht.trans (Submodule.map_bot f).symm)
  exact (hc _ _ ⟨disjoint_iff.mpr d,codisjoint_iff.mpr s⟩).imp (e0 U) (e0 V)

lemma shrink_period {R P M : Type*} [Ring R] [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    [Module.Finite R P] [Module.Finite R M] [Module.Projective R P]
    [_root_.Small.{s} P] [_root_.Small.{s} M]
    (p : P →ₗ[R] M) (hp : Function.Surjective p)
    (hs : Small p.ker) (e : M ≃ₗ[R] ↥p.ker) :
    IsSyzygyPeriodic (ModuleCat.of R (Shrink.{s} M)) := by
  let ep : Shrink.{s} P ≃ₗ[R] P := Shrink.linearEquiv R P
  let em : Shrink.{s} M ≃ₗ[R] M := Shrink.linearEquiv R M
  let q : Shrink.{s} P →ₗ[R] Shrink.{s} M := em.symm.toLinearMap.comp (p.comp ep.toLinearMap)
  have eq : q.ker.map ep.toLinearMap = p.ker := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp ha
      change em.symm (p (ep b)) = 0 at hb
      change p (ep b) = 0
      exact em.symm.injective (hb.trans em.symm.map_zero.symm)
    · intro ha
      refine Submodule.mem_map.mpr ⟨ep.symm a, ?_, ep.apply_symm_apply a⟩
      change em.symm (p (ep (ep.symm a))) = 0
      rw [ep.apply_symm_apply, LinearMap.mem_ker.mp ha, map_zero]
  let b := ModuleCat.of R (Shrink.{s} M)
  refine ⟨1,by omega,fun _ => b,fun _ => ?_,⟨LinearEquiv.refl _ _⟩,⟨LinearEquiv.refl _ _⟩,fun _ => ?_⟩
  · exact Module.Finite.equiv em.symm
  · refine ⟨ModuleCat.of R (Shrink.{s} P),q,Module.Finite.equiv ep.symm,inferInstance,
      em.symm.surjective.comp (hp.comp ep.surjective),?_,?_⟩
    · intro U hU
      change U ⊔ q.ker = ⊤ at hU
      have h' := congrArg (Submodule.map ep.toLinearMap) hU
      rw [Submodule.map_sup,eq,Submodule.map_top,LinearMap.range_eq_top.mpr ep.surjective] at h'
      apply Submodule.map_injective_of_injective ep.injective
      rw [hs _ h',Submodule.map_top,LinearMap.range_eq_top.mpr ep.surjective]
    · exact ⟨(em.trans e).trans (((ep.submoduleMap q.ker).trans (LinearEquiv.ofEq _ _ eq)).symm)⟩

lemma smallA : _root_.Small.{s} A.{j} :=
  small_of_injective (show Function.Injective (fun a : A.{j} => (ULift.up a.down : ULift.{s} (ℚ × ℚ × ℚ × ℚ))) from
    fun a b h => ULift.ext a b (congrArg (fun t : ULift.{s} (ℚ × ℚ × ℚ × ℚ) => t.down) h))

lemma exist_M : ∃ M : ModuleCat.{s} A.{j}, IsIndecomposableModule A.{j} ↥M ∧ IsSyzygyPeriodic M := by
  let _ : _root_.Small.{s} A.{j} := smallA
  let _ : _root_.Small.{s} (A.{j} × A.{j}) := inferInstance
  let _ : _root_.Small.{s} ↥d.{j}.ker := small_of_injective (show Function.Injective (fun t : ↥d.{j}.ker => t.1) from Subtype.val_injective)
  let _ : Module.Finite A.{j} ↥d.{j}.ker := fin2 d.{j}
  refine ⟨ModuleCat.of A.{j} (Shrink.{s} ↥d.{j}.ker),equiv_ind (Shrink.linearEquiv _ _) indecomp_M,?_⟩
  apply shrink_period dp.{j} dp_surj
  · intro U hU
    apply d_small U
    rw [dpker] at hU
    exact hU
  · exact LinearEquiv.ofEq _ _ dpker.symm

end FC
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323371.main) := by
  intro h
  obtain ⟨N,hi,hp⟩ := h (ULift ℚ) FC.A FC.frobenius FC.exist_M
  exact FC.no_ideal N hi.1 hp