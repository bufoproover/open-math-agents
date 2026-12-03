import OMAStatements.S_mo_331142

open OMA.S_mo_331142 MvPolynomial
namespace Mo331142
universe u
section PolynomialTopology
variable {k : Type*} [Field k] {σ τ X Y : Type*}

def P (c : X → σ → k) (f : X → k) : Prop := ∃ p : MvPolynomial σ k, ∀ x, eval (c x) p = f x
lemma P.var (c : X → σ → k) (i : σ) : P c (fun x => c x i) := ⟨MvPolynomial.X i, by simp⟩
lemma P.const (c : X → σ → k) (a : k) : P c (fun _ => a) := ⟨C a, by simp⟩
lemma P.add {c : X → σ → k} {f g : X → k} (hf : P c f) (hg : P c g) : P c (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf; obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, fun x => by rw [map_add,hp,hq]⟩
lemma P.mul {c : X → σ → k} {f g : X → k} (hf : P c f) (hg : P c g) : P c (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf; obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, fun x => by rw [map_mul,hp,hq]⟩
lemma P.sum {ι : Type*} {c : X → σ → k} {f : ι → X → k} (s : Finset ι) (h : ∀ i ∈ s, P c (f i)) : P c (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.const c 0
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

def Reg (c : X → σ → k) (d : Y → τ → k) (f : X → Y) : Prop := ∀ i, P c (fun x => d (f x) i)
lemma bind_eval (a : σ → k) (q : τ → MvPolynomial σ k) (p : MvPolynomial τ k) :
    eval a (aeval q p) = eval (fun i => eval a (q i)) p := by
  have h : ((eval a).comp (aeval q).toRingHom) = eval (fun i => eval a (q i)) := by
    apply ringHom_ext
    · intro r; simp
    · intro i; simp
  exact DFunLike.congr_fun h p
lemma P.comp {c : X → σ → k} {d : Y → τ → k} {f : X → Y} {g : Y → k} (hg : P d g) (hf : Reg c d f) : P c (g ∘ f) := by
  classical
  choose q hq using hf
  obtain ⟨p,hp⟩ := hg
  refine ⟨aeval q p, fun x => ?_⟩
  rw [bind_eval, show (fun i => eval (c x) (q i)) = d (f x) from funext fun i => hq i x]
  exact hp (f x)
lemma Reg.comp {Z υ : Type*} {c : X → σ → k} {d : Y → τ → k} {e : Z → υ → k} {f : X → Y} {g : Y → Z}
    (hg : Reg d e g) (hf : Reg c d f) : Reg c e (g ∘ f) := fun i => (hg i).comp hf

abbrev ztop (c : X → σ → k) : TopologicalSpace X :=
  TopologicalSpace.generateFrom (Set.range fun p : MvPolynomial σ k => {x | eval (c x) p ≠ 0})
lemma zOpen (c : X → σ → k) (p : MvPolynomial σ k) : @IsOpen X (ztop c) {x | eval (c x) p ≠ 0} := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact ⟨p,rfl⟩
lemma zBasis (c : X → σ → k) : @TopologicalSpace.IsTopologicalBasis X (ztop c)
    (Set.range fun p : MvPolynomial σ k => {x | eval (c x) p ≠ 0}) := by
  letI := ztop c
  let S := Set.range fun p : MvPolynomial σ k => {x | eval (c x) p ≠ 0}
  have h := TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter (t := ztop c) (r := S) rfl (by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    exact ⟨p*q, by ext x; simp⟩)
  have hu : Set.univ ∈ S := ⟨1, by ext x; simp⟩
  rwa [Set.insert_eq_of_mem hu] at h
lemma closed_eqns (c : X → σ → k) (s : Set X) (hs : @IsClosed X (ztop c) s) :
    ∃ S : Set (MvPolynomial σ k), ∀ x, x ∈ s ↔ ∀ p ∈ S, eval (c x) p = 0 := by
  classical
  letI := ztop c
  refine ⟨{p | {x | eval (c x) p ≠ 0} ⊆ sᶜ}, fun x => ⟨?_,?_⟩⟩
  · intro hx p hp
    by_contra hn
    exact (hp hn) hx
  · intro h
    by_contra hn
    obtain ⟨_, ⟨p,rfl⟩, hp, hsub⟩ := (zBasis c).exists_subset_of_mem_open (show x ∈ sᶜ from hn) hs.isOpen_compl
    exact hp (h p hsub)
lemma closed_eqn {c : X → σ → k} {f g : X → k} (hf : P c f) (hg : P c g) : @IsClosed X (ztop c) {x | f x = g x} := by
  obtain ⟨p,hp⟩ := hf; obtain ⟨q,hq⟩ := hg
  letI := ztop c
  have he : {x | f x = g x} = {x | eval (c x) (p-q) ≠ 0}ᶜ := by ext x; simp [hp,hq,sub_eq_zero]
  rw [he]
  exact (zOpen c (p-q)).isClosed_compl
lemma Reg.cont {c : X → σ → k} {d : Y → τ → k} {f : X → Y} (hf : Reg c d f) : @Continuous X Y (ztop c) (ztop d) f := by
  letI := ztop c
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,hq⟩ := P.comp (g := fun y => eval (d y) p) ⟨p,fun _ => rfl⟩ hf
  convert zOpen c q using 1
  ext x
  simp [hq]
lemma zConn (c : X → σ → k) [Nonempty X] (hn : ∀ p q : MvPolynomial σ k,
    (∃ x, eval (c x) p ≠ 0) → (∃ x, eval (c x) q ≠ 0) → ∃ x, eval (c x) p ≠ 0 ∧ eval (c x) q ≠ 0) :
    @IsConnected X (ztop c) Set.univ := by
  letI := ztop c
  apply IsIrreducible.isConnected
  refine ⟨Set.univ_nonempty, ?_⟩
  intro U V hU hV hU' hV'
  obtain ⟨u,_,hu⟩ := hU'
  obtain ⟨v,_,hv⟩ := hV'
  obtain ⟨_, ⟨p,rfl⟩, hp, hpU⟩ := (zBasis c).exists_subset_of_mem_open hu hU
  obtain ⟨_, ⟨q,rfl⟩, hq, hqV⟩ := (zBasis c).exists_subset_of_mem_open hv hV
  obtain ⟨x,hxp,hxq⟩ := hn p q ⟨u,hp⟩ ⟨v,hq⟩
  exact ⟨x,Set.mem_univ _,hpU hxp,hqV hxq⟩
lemma clear_den (D : MvPolynomial τ k) (N : σ → MvPolynomial τ k) (p : MvPolynomial σ k) :
    ∃ q : MvPolynomial τ k, ∃ d : ℕ, ∀ a : τ → k, eval a D ≠ 0 →
      eval (fun i => eval a (N i) / eval a D) p = eval a q / eval a D ^ d := by
  induction p using MvPolynomial.induction_on with
  | C b => exact ⟨C b,0,fun a h => by simp⟩
  | add p r ihp ihr =>
    obtain ⟨u,m,hu⟩ := ihp
    obtain ⟨v,n,hv⟩ := ihr
    refine ⟨u*D^n+v*D^m,m+n,fun a h => ?_⟩
    simp only [map_add,map_mul,map_pow,hu a h,hv a h,pow_add]
    field_simp
  | mul_X p i ih =>
    obtain ⟨q,d,hq⟩ := ih
    refine ⟨q * N i,d+1,fun a h => ?_⟩
    simp only [map_mul,eval_X,hq a h,pow_succ,div_mul_div_comm]
lemma conn_of_affine [Infinite k] [Finite τ] [Nonempty X] (c : X → σ → k)
    (D : MvPolynomial τ k) (N : σ → MvPolynomial τ k)
    (h : ∀ a : τ → k, eval a D ≠ 0 → ∃ x, ∀ i, c x i = eval a (N i) / eval a D)
    (h' : ∀ x, ∃ a : τ → k, eval a D ≠ 0 ∧ ∀ i, c x i = eval a (N i) / eval a D) :
    @IsConnected X (ztop c) Set.univ := by
  apply zConn
  intro p q hp hq
  obtain ⟨A,dA,hA⟩ := clear_den D N p
  obtain ⟨B,dB,hB⟩ := clear_den D N q
  have nz (r : MvPolynomial σ k) (R : MvPolynomial τ k) (d : ℕ)
      (hr : ∀ a : τ → k, eval a D ≠ 0 → eval (fun i => eval a (N i) / eval a D) r = eval a R / eval a D ^ d)
      (hex : ∃ x, eval (c x) r ≠ 0) : R ≠ 0 := by
    obtain ⟨x,hx⟩ := hex
    obtain ⟨a,ha,he⟩ := h' x
    rw [show c x = _ from funext he,hr a ha] at hx
    exact fun hn => hx (by simp [hn])
  have d0 : D ≠ 0 := by
    obtain ⟨x,_⟩ := hp
    obtain ⟨a,ha,_⟩ := h' x
    exact fun he => ha (by simp [he])
  have nzall : A*B*D ≠ 0 := mul_ne_zero (mul_ne_zero (nz p A dA hA hp) (nz q B dB hB hq)) d0
  have ha : ∃ a : τ → k, eval a (A*B*D) ≠ 0 := by
    by_contra! hh
    exact nzall (MvPolynomial.funext fun a => by simpa using hh a)
  obtain ⟨a,ha⟩ := ha
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at ha
  obtain ⟨x,hx⟩ := h a ha.2
  refine ⟨x,?_,?_⟩
  · rw [show c x = _ from funext hx,hA a ha.2]
    exact div_ne_zero ha.1.1 (pow_ne_zero _ ha.2)
  · rw [show c x = _ from funext hx,hB a ha.2]
    exact div_ne_zero ha.1.2 (pow_ne_zero _ ha.2)
end PolynomialTopology

section Coordinates
variable {k : Type*} [Field k]
variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
abbrev GLx (k : Type*) [Field k] (ι : Type*) [Fintype ι] [DecidableEq ι] := Matrix.GeneralLinearGroup ι k
abbrev CI (ι : Type*) := (ι × ι) ⊕ (ι × ι)
def coord (g : GLx k α) : CI α → k
  | .inl (i,j) => g.val i j
  | .inr (i,j) => (g⁻¹).val i j
@[simp] lemma coord_fin {n : ℕ} (g : MatrixGroup k n) : coord g = matrixCoordinates g := by
  funext i
  rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl
lemma coord_finFun (n : ℕ) : coord (k := k) (α := Fin n) = matrixCoordinates := funext coord_fin
lemma ztop_fin {n : ℕ} : ztop (coord (k := k) (α := Fin n)) = matrixZariski k n := by
  rw [coord_finFun n]

def pc (x : GLx k α × GLx k β) : CI α ⊕ CI β → k := Sum.elim (coord x.1) (coord x.2)
lemma coord_inj : Function.Injective (coord (k := k) (α := α)) := by
  intro x y h
  apply Units.ext
  ext i j
  exact congrFun h (.inl (i,j))
lemma glConn [Infinite k] : @IsConnected (GLx k α) (ztop coord) Set.univ := by
  let M := Matrix.mvPolynomialX α α k
  let D := M.det
  let N : CI α → MvPolynomial (α × α) k
    | .inl (i,j) => M i j * D
    | .inr (i,j) => M.adjugate i j
  have heval (a : α × α → k) : (eval a).mapMatrix M = Matrix.of (fun i j => a (i,j)) := by
    ext i j
    simp [M, Matrix.mvPolynomialX]
  have hdet (a : α × α → k) : eval a D = (Matrix.of (fun i j => a (i,j))).det := by
    rw [← heval, RingHom.map_det]
  have formula (a : α × α → k) (g : GLx k α) (hg : g.val = Matrix.of (fun i j => a (i,j)))
      (hd : eval a D ≠ 0) : ∀ i, coord g i = eval a (N i) / eval a D := by
    rintro (⟨i,j⟩ | ⟨i,j⟩)
    · simp [N,M,coord,Matrix.mvPolynomialX, hg,hd]
    · change (g⁻¹).val i j = _
      rw [Matrix.GeneralLinearGroup.coe_inv]
      have H : eval a (M.adjugate i j) = g.val.adjugate i j := by
        have hh := congrArg (fun A : Matrix α α k => A i j) (RingHom.map_adjugate (eval a) M)
        rw [heval, ← hg] at hh
        exact hh
      rw [show N (.inr (i,j)) = M.adjugate i j from rfl,H,hdet, ← hg]
      simp [Matrix.inv_def, div_eq_mul_inv,mul_comm]
  apply conn_of_affine coord D N
  · intro a ha
    let g : GLx k α := Matrix.GeneralLinearGroup.mkOfDetNeZero _ (by simpa only [hdet] using ha)
    exact ⟨g,formula a g rfl ha⟩
  · intro g
    let a := fun ij : α × α => g.val ij.1 ij.2
    have hd : eval a D ≠ 0 := by rw [hdet]; exact Matrix.GeneralLinearGroup.det_ne_zero g
    exact ⟨a,hd,formula a g rfl hd⟩
lemma prodConn [Infinite k] : @IsConnected (GLx k α × GLx k β) (ztop pc) Set.univ := by
  letI := ztop (pc (k := k) (α := α) (β := β))
  letI := ztop (coord (k := k) (α := α))
  letI := ztop (coord (k := k) (α := β))
  let V (x : GLx k α) := Set.range (fun y : GLx k β => (x,y))
  let U := Set.range (fun x : GLx k α => (x,(1 : GLx k β)))
  have hV (x : GLx k α) : IsConnected (V x) := by
    have h : Reg coord pc (fun y : GLx k β => (x,y)) := by
      rintro (i|i)
      · exact P.const (coord (k := k) (α := β)) (coord x i)
      · exact P.var _ i
    simpa [V] using (glConn (k := k) (α := β)).image _ h.cont.continuousOn
  have hU : IsConnected U := by
    have h : Reg coord pc (fun x : GLx k α => (x,(1 : GLx k β))) := by
      rintro (i|i)
      · exact P.var _ i
      · exact P.const (coord (k := k) (α := α)) (coord (1 : GLx k β) i)
    simpa [U] using (glConn (k := k) (α := α)).image _ h.cont.continuousOn
  have he : (⋃ x, U ∪ V x) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨x,y⟩
    exact Set.mem_iUnion.mpr ⟨x,Or.inr ⟨y,rfl⟩⟩
  rw [← he]
  apply IsConnected.iUnion_of_reflTransGen
  · intro x
    exact hU.union ⟨(x,1),⟨x,rfl⟩,⟨1,rfl⟩⟩ (hV x)
  · intro x y
    exact Relation.ReflTransGen.single ⟨(1,1),Or.inl ⟨1,rfl⟩,Or.inl ⟨1,rfl⟩⟩
lemma matP_mul {X σ : Type*} {c : X → σ → k} {ι ν μ : Type*} [Fintype ν]
    {A : X → Matrix ι ν k} {B : X → Matrix ν μ k}
    (ha : ∀ i j, P c (fun x => A x i j)) (hb : ∀ i j, P c (fun x => B x i j)) (i : ι) (j : μ) :
    P c (fun x => (A x * B x) i j) := by
  simpa only [Matrix.mul_apply] using P.sum Finset.univ (fun l _ => (ha i l).mul (hb l j))
lemma coord_range_closed {X σ : Type*} (c : X → σ → k) (a : X → CI α → k) (ha : ∀ i, P c (fun x => a x i)) :
    @IsClosed X (ztop c) {x | a x ∈ Set.range (coord (k := k) (α := α))} := by
  letI := ztop c
  let A (x : X) : Matrix α α k := Matrix.of fun i j => a x (.inl (i,j))
  let B (x : X) : Matrix α α k := Matrix.of fun i j => a x (.inr (i,j))
  have hh (x : X) : a x ∈ Set.range (coord (k := k) (α := α)) ↔ A x * B x = 1 ∧ B x * A x = 1 := by
    constructor
    · rintro ⟨g,hg⟩
      dsimp only [A,B]
      rw [← hg]
      exact ⟨g.val_inv,g.inv_val⟩
    · rintro ⟨h,h'⟩
      refine ⟨⟨_,_,h,h'⟩,?_⟩
      funext i
      rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl
  have he : {x | a x ∈ Set.range (coord (k := k) (α := α))} =
      (⋂ i, ⋂ j, {x | (A x * B x) i j = (1 : Matrix α α k) i j}) ∩
      (⋂ i, ⋂ j, {x | (B x * A x) i j = (1 : Matrix α α k) i j}) := by
    ext x
    simp [hh, Matrix.ext_iff]
  rw [he]
  exact (isClosed_iInter fun i => isClosed_iInter fun j => closed_eqn (matP_mul (fun i j => ha (.inl (i,j))) (fun i j => ha (.inr (i,j))) i j) (P.const _ _)).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => closed_eqn (matP_mul (fun i j => ha (.inr (i,j))) (fun i j => ha (.inl (i,j))) i j) (P.const _ _))
lemma graph_closed (f : GLx k α × GLx k β → GLx k γ) (fr : Reg pc coord f) (pick : CI α ⊕ CI β → CI γ)
    (hp : ∀ x i, coord (f x) (pick i) = pc x i) : @IsClosed _ (ztop coord) (Set.range f) := by
  classical
  letI := ztop (coord (k := k) (α := γ))
  choose q hq using fr
  change ∀ i x, eval (pc x) (q i) = coord (f x) i at hq
  let a (x : GLx k γ) (i : CI α ⊕ CI β) := coord x (pick i)
  let U := {x : GLx k γ | (fun i => a x (.inl i)) ∈ Set.range (coord (α := α))}
  let V := {x : GLx k γ | (fun i => a x (.inr i)) ∈ Set.range (coord (α := β))}
  have e : Set.range f = (U ∩ V) ∩ ⋂ i, {x | eval (a x) (q i) = coord x i} := by
    ext x
    simp only [Set.mem_range,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y,rfl⟩
      have h : a (f y) = pc y := funext (hp y)
      exact ⟨⟨⟨y.1,funext fun i => (congrFun h (.inl i)).symm⟩,⟨y.2,funext fun i => (congrFun h (.inr i)).symm⟩⟩,by simpa only [h] using fun i => hq i y⟩
    · rintro ⟨⟨⟨y,hy⟩,⟨z,hz⟩⟩,he⟩
      have h : a x = pc (y,z) := by funext i; rcases i with i | i; exact (congrFun hy i).symm; exact (congrFun hz i).symm
      refine ⟨(y,z), coord_inj (funext fun i => ?_)⟩
      rw [← hq i (y,z), ← h]; exact he i
  rw [e]
  have hU : IsClosed U := coord_range_closed coord (fun x i => a x (.inl i)) (fun i => P.var _ (pick (.inl i)))
  have hV : IsClosed V := coord_range_closed coord (fun x i => a x (.inr i)) (fun i => P.var _ (pick (.inr i)))
  refine (hU.inter hV).inter (isClosed_iInter fun i => ?_)
  apply closed_eqn _ (P.var _ i)
  exact P.comp (d := id) (f := a) (g := fun v => eval v (q i)) ⟨q i,by simp⟩ (fun j => P.var _ (pick j))
end Coordinates

section Normal
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
lemma nil_chain (f : Module.End k V) (hn : IsNilpotent f) (hf : f ≠ 0) :
    ∃ v, f v ≠ 0 ∧ f (f v) = 0 := by
  classical
  have hmin := Nat.find_spec hn
  obtain ⟨m,hm⟩ : ∃ m, Nat.find hn = m + 2 := by
    have hgt : 2 ≤ Nat.find hn := by
      by_contra! H
      interval_cases hh : Nat.find hn
      · have hz : (1 : Module.End k V) = 0 := by simpa [hh] using hmin
        exact hf (by rw [← mul_one f, hz, mul_zero])
      · exact hf (by simpa [hh] using hmin)
    exact ⟨Nat.find hn - 2, by omega⟩
  have hn' : f ^ (m+1) ≠ 0 := Nat.find_min hn (by omega)
  have hex : ∃ x, (f ^ (m+1)) x ≠ 0 := by
    by_contra! h
    exact hn' (LinearMap.ext h)
  obtain ⟨x,hx⟩ := hex
  refine ⟨(f^m) x, ?_, ?_⟩
  · simpa only [pow_succ', Module.End.mul_apply] using hx
  · have h := LinearMap.congr_fun hmin x
    rw [hm, pow_succ' f (m+1), pow_succ' f m] at h
    exact h
lemma nil_normal_end (N : Subgroup (Module.End k V)ˣ) [N.Normal]
    (hN : ∀ a ∈ N, IsNilpotent (a.val - 1)) : N = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  rw [Subgroup.mem_bot]
  by_contra hne
  let f : Module.End k V := a.val - 1
  have hf : f ≠ 0 := fun e => hne (Units.ext (sub_eq_zero.mp e))
  obtain ⟨v,hv,hw⟩ := nil_chain f (hN a ha) hf
  let w := f v
  have hw' : f w = 0 := hw
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k hv
  change l w = 1 at hl
  let b := l - (l v + 1) • (l.comp f)
  have bv : b v = -1 := by simp [b, show l (f v) = 1 from hl]
  have bw : b w = 1 := by simp [b, hl, hw']
  let R : Module.End k V := b.smulRight (w-v)
  have rr : R*R = (2 : k) • R := by
    ext x : 1
    have h : b (w-v) = 2 := by rw [map_sub, bw,bv]; ring
    change b (b x • (w-v)) • (w-v) = (2 : k) • (b x • (w-v))
    rw [map_smul, h, smul_assoc, smul_comm (b x) (2:k)]
  let t : Module.End k V := 1 - R
  have tt : t*t = 1 := by
    rw [show t = 1-R from rfl, sub_mul, mul_sub, one_mul, one_mul, mul_sub, mul_one, rr, two_smul]
    abel
  let u : (Module.End k V)ˣ := ⟨t,t,tt,tt⟩
  have tv : t v = w := by
    change v - b v • (w-v) = w
    rw [bv, neg_smul, one_smul]; abel
  have tw : t w = v := by
    change w - b w • (w-v) = v
    rw [bw, one_smul]; abel
  have av : a.val v = v+w := by
    have h : a.val = f + 1 := by simp [f]
    rw [h]; change f v + v = v+w; exact add_comm _ _
  have aw : a.val w = w := by
    have h : a.val = f + 1 := by simp [f]
    rw [h]; change f w + w = w; simp [hw']
  let e : Module.End k V := (a*(u*a*u⁻¹)).val - 1
  obtain ⟨p,hp⟩ : IsNilpotent e := hN _ (N.mul_mem ha (Subgroup.Normal.conj_mem inferInstance a ha u))
  have ev : e v = w := by
    change a.val (t (a.val (t v))) - v = w
    rw [tv,aw,tw,av,add_sub_cancel_left]
  have ew : e w = v+w := by
    change a.val (t (a.val (t w))) - w = v+w
    rw [tw,av,map_add,tv,tw,map_add,aw,av]; abel
  have H : ∀ r, ∃ x y, (e^r) x = w ∧ (e^r) y = v := by
    intro r
    induction r with
    | zero => exact ⟨w,v,rfl,rfl⟩
    | succ r ih =>
      obtain ⟨x,y,hx,hy⟩ := ih
      refine ⟨y,x-y,?_,?_⟩
      · rw [pow_succ',Module.End.mul_apply,hy,ev]
      · rw [pow_succ',Module.End.mul_apply,map_sub,hx,hy,map_sub,ew,ev,add_sub_cancel_right]
  obtain ⟨x,y,hx,hy⟩ := H p
  rw [hp, LinearMap.zero_apply] at hx
  exact hv hx.symm
end Normal

section Reductive
variable {k : Type*} [Field k] {n d r : ℕ}
lemma nil_transfer {R S : Type*} [Ring R] [Ring S] (f : R ≃+* S) (a : R) : IsNilpotent (f a) ↔ IsNilpotent a := by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m,f.injective (by rw [map_pow,hm,map_zero])⟩
  · rintro ⟨m,hm⟩
    exact ⟨m,by rw [← map_pow,hm,map_zero]⟩
noncomputable def unitConj {R : Type*} [Ring R] (u : Rˣ) : R ≃+* R where
  toFun x := u.val * x * u.inv
  invFun x := u.inv * x * u.val
  left_inv x := by
    change u.inv * (u.val * x * u.inv) * u.val = x
    calc
      _ = (u.inv*u.val)*x*(u.inv*u.val) := by simp only [mul_assoc]
      _ = x := by rw [u.inv_val,one_mul,mul_one]
  right_inv x := by
    change u.val * (u.inv * x * u.val) * u.inv = x
    calc
      _ = (u.val*u.inv)*x*(u.val*u.inv) := by simp only [mul_assoc]
      _ = x := by rw [u.val_inv,one_mul,mul_one]
  map_mul' x y := by simp only [mul_assoc]; rw [← mul_assoc u.inv u.val, u.inv_val, one_mul]
  map_add' x y := by rw [mul_add,add_mul]
lemma nil_conj (u x : MatrixGroup k n) : IsNilpotent ((u*x*u⁻¹).val - 1) ↔ IsNilpotent (x.val - 1) := by
  rw [← nil_transfer (unitConj u) (x.val - 1), map_sub, map_one]
  rfl
lemma normalGL (N : Subgroup (MatrixGroup k n)) (hn : N.Normal) (h : ∀ g ∈ N, IsNilpotent (g.val - 1)) : N = ⊥ := by
  let E := (Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).toRingEquiv
  let e := Units.mapEquiv E.toMulEquiv
  haveI := hn.map e.toMonoidHom e.surjective
  have he : N.map e.toMonoidHom = ⊥ := nil_normal_end _ (by
    rintro a ⟨x,hx,rfl⟩
    have h' := (nil_transfer E _).mpr (h x hx)
    rwa [map_sub,map_one] at h')
  refine le_antisymm (fun x hx => ?_) bot_le
  have hh : e x ∈ N.map e.toMonoidHom := ⟨x,hx,rfl⟩
  exact Subgroup.mem_bot.mpr (e.injective ((Subgroup.mem_bot.mp (he ▸ hh)).trans e.map_one.symm))
lemma normalProd (N : Subgroup (MatrixGroup k n × MatrixGroup k d)) (hn : N.Normal)
    (h : ∀ a ∈ N, IsNilpotent (a.1.val - 1) ∧ IsNilpotent (a.2.val - 1)) : N = ⊥ := by
  let p := MonoidHom.fst (MatrixGroup k n) (MatrixGroup k d)
  let q := MonoidHom.snd (MatrixGroup k n) (MatrixGroup k d)
  have hp : N.map p = ⊥ := normalGL _ (hn.map p (fun a => ⟨(a,1),rfl⟩)) (by rintro a ⟨x,hx,rfl⟩; exact (h x hx).1)
  have hq : N.map q = ⊥ := normalGL _ (hn.map q (fun a => ⟨(1,a),rfl⟩)) (by rintro a ⟨x,hx,rfl⟩; exact (h x hx).2)
  refine le_antisymm (fun a ha => Subgroup.mem_bot.mpr (Prod.ext ?_ ?_)) bot_le
  · exact Subgroup.mem_bot.mp (hp ▸ (show p a ∈ N.map p from ⟨a,ha,rfl⟩))
  · exact Subgroup.mem_bot.mp (hq ▸ (show q a ∈ N.map q from ⟨a,ha,rfl⟩))
def fromRange {X : Type*} [Group X] (f : X →* MatrixGroup k r)
    (h : @IsClosed _ (matrixZariski k r) (Set.range f)) : MatrixAlgebraicSubgroup k r :=
  @ClosedSubgroup.mk _ _ (matrixZariski k r) f.range h
lemma rangeRed {X : Type*} [Group X] (f : X →* MatrixGroup k r)
    (cl : @IsClosed _ (matrixZariski k r) (Set.range f))
    (co : @IsConnected _ (matrixZariski k r) (Set.range f))
    (hn : ∀ N : Subgroup X, N.Normal → (∀ a ∈ N, IsNilpotent ((f a).val - 1)) → N = ⊥) :
    IsReductive (fromRange f cl) := by
  refine ⟨co,?_⟩
  intro N hN hNor _ hUn
  change underlying N ≤ f.range at hN
  let M := (underlying N).comap f
  have hM : M.Normal := by
    constructor
    intro x hx g
    let xx : f.range := ⟨f x,⟨x,rfl⟩⟩
    let gg : f.range := ⟨f g,⟨g,rfl⟩⟩
    have H := hNor.conj_mem xx hx gg
    change f g * f x * (f g)⁻¹ ∈ underlying N at H
    change f (g*x*g⁻¹) ∈ underlying N
    simpa only [map_mul,map_inv] using H
  have e := hn M hM fun a ha => hUn ⟨f a,ha⟩
  refine le_antisymm (fun g hg => ?_) bot_le
  obtain ⟨a,ha⟩ := hN hg
  have ha' : a ∈ M := by change f a ∈ underlying N; rwa [ha]
  have a1 := Subgroup.mem_bot.mp (e ▸ ha')
  rw [← ha,a1,map_one]
  exact Subgroup.one_mem _
def topGroup : MatrixAlgebraicSubgroup k n := @ClosedSubgroup.mk _ _ (matrixZariski k n) ⊤ (@isClosed_univ _ (matrixZariski k n))
lemma topRed [Infinite k] : IsReductive (topGroup (k := k) (n := n)) := by
  refine ⟨?_,?_⟩
  · change @IsConnected (MatrixGroup k n) (matrixZariski k n) Set.univ
    rw [← ztop_fin]
    exact glConn
  · intro N _ hNor _ h
    apply normalGL _ _ (fun x hx => h ⟨x,hx⟩)
    constructor
    intro x hx g
    exact hNor.conj_mem ⟨x,Subgroup.mem_top _⟩ hx ⟨g,Subgroup.mem_top _⟩
end Reductive

section Translation
variable {k : Type*} [Field k] {n : ℕ}
lemma degree_bind {σ : Type*} {d : ℕ} (q : σ → MvPolynomial σ k) (hq : ∀ i, (q i).totalDegree ≤ 1)
    (p : MvPolynomial σ k) (hp : p.totalDegree ≤ d) : (aeval q p).totalDegree ≤ d := by
  classical
  have he : aeval q p = ∑ m ∈ p.support, aeval q (monomial m (p.coeff m)) := by rw [← map_sum, support_sum_monomial_coeff]
  rw [he]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod, aeval_C, algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ => by
      rw [map_pow, aeval_X]
      exact (totalDegree_pow _ _).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (m i) (hq i))
    _ ≤ p.totalDegree := le_totalDegree hm
    _ ≤ d := hp
lemma fg_vanish {σ : Type*} [Finite σ] (S : Set (MvPolynomial σ k)) : ∃ d : ℕ, ∀ a : σ → k,
    (∀ p, p ∈ Ideal.span S → p.totalDegree ≤ d → eval a p = 0) → ∀ p ∈ S, eval a p = 0 := by
  classical
  obtain ⟨s,hs⟩ := (IsNoetherian.noetherian (R := MvPolynomial σ k) (M := MvPolynomial σ k) (Ideal.span S))
  change Ideal.span (↑s : Set (MvPolynomial σ k)) = Ideal.span S at hs
  refine ⟨s.sup totalDegree, fun a h p hp => ?_⟩
  have hc : Ideal.span (↑s : Set (MvPolynomial σ k)) ≤ RingHom.ker (eval a) := by
    apply Ideal.span_le.mpr
    intro q hq
    exact h q (hs ▸ Ideal.subset_span hq) (Finset.le_sup hq)
  exact hc (hs.symm ▸ Ideal.subset_span hp)

abbrev PP (k : Type*) (n : ℕ) [Field k] := MvPolynomial (CoordinateIndex n) k
noncomputable def tP (g : MatrixGroup k n) : CoordinateIndex n → PP k n
  | .inl (i,j) => ∑ l, C (g.val l j) * X (.inl (i,l))
  | .inr (i,j) => ∑ l, C ((g⁻¹).val i l) * X (.inr (l,j))
lemma tP_degree (g : MatrixGroup k n) (i : CoordinateIndex n) : (tP g i).totalDegree ≤ 1 := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;> apply totalDegree_finsetSum_le <;> intro l hl <;>
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])
lemma tP_eval (g x : MatrixGroup k n) (i : CoordinateIndex n) :
    eval (matrixCoordinates x) (tP g i) = matrixCoordinates (x*g) i := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩
  · simp [tP, matrixCoordinates, Matrix.mul_apply, mul_comm]
  · simp [tP, matrixCoordinates, Matrix.mul_apply]
lemma tP_one (i : CoordinateIndex n) : tP (1 : MatrixGroup k n) i = X i := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [tP, Matrix.one_apply]
lemma tP_mul (g h : MatrixGroup k n) (i : CoordinateIndex n) : aeval (tP g) (tP h i) = tP (g*h) i := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩
  · simp only [tP, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, Units.val_mul, Matrix.mul_apply]
    simp only [Finset.mul_sum, Finset.sum_mul, ← map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
  · simp only [tP, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, mul_inv_rev, Units.val_mul, Matrix.mul_apply]
    simp only [Finset.mul_sum, Finset.sum_mul, ← map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
noncomputable def joint : CoordinateIndex n → MvPolynomial (CoordinateIndex n) (PP k n)
  | .inl (i,j) => ∑ l, C (X (.inl (l,j))) * X (.inl (i,l))
  | .inr (i,j) => ∑ l, C (X (.inr (i,l))) * X (.inr (l,j))
lemma joint_eval (g : MatrixGroup k n) (p : PP k n) :
    map (eval (matrixCoordinates g)) (aeval (joint (k := k)) p) = aeval (tP g) p := by
  have e : (map (eval (matrixCoordinates g))).comp (aeval (R := k) (joint (k := k))).toRingHom = (aeval (tP g)).toRingHom := by
    apply ringHom_ext
    · intro r; simp [algebraMap_eq]
    · rintro (⟨i,j⟩ | ⟨i,j⟩) <;> simp [joint,tP,matrixCoordinates]
  exact DFunLike.congr_fun e p
lemma tP_reg (p : PP k n) (l : PP k n →ₗ[k] k) : P matrixCoordinates (fun g : MatrixGroup k n => l (aeval (tP g) p)) := by
  let r : MvPolynomial (CoordinateIndex n) (PP k n) := aeval (joint (k := k)) p
  refine ⟨∑ m ∈ r.support, r.coeff m * C (l (monomial m 1)),fun g => ?_⟩
  have hr : map (eval (matrixCoordinates g)) r = ∑ m ∈ r.support, monomial m (eval (matrixCoordinates g) (r.coeff m)) := by
    conv_lhs => rw [← support_sum_monomial_coeff r]
    simp only [map_sum,map_monomial]
  change _ = l (aeval (tP g) p)
  rw [← joint_eval]
  change _ = l (map (eval (matrixCoordinates g)) r)
  simp only [hr,map_sum,map_mul,eval_C]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← smul_eq_mul, ← LinearMap.map_smul, smul_monomial, smul_eq_mul, mul_one]
noncomputable abbrev BP (k : Type*) [Field k] (n d : ℕ) := MvPolynomial.restrictTotalDegree (CoordinateIndex n) k d
noncomputable def transL (d : ℕ) (g : MatrixGroup k n) : Module.End k ↥(BP k n d) :=
  ((aeval (tP g)).toLinearMap.comp (BP k n d).subtype).codRestrict _ (fun p =>
    (mem_restrictTotalDegree _ _ _).mpr (degree_bind _ (tP_degree g) _ ((mem_restrictTotalDegree _ _ _).mp p.property)))
lemma transL_val (d : ℕ) (g : MatrixGroup k n) (p : BP k n d) :
    (transL d g p).val = aeval (tP g) p.val := rfl
noncomputable def transRep (d : ℕ) : MatrixGroup k n →* (Module.End k ↥(BP k n d))ˣ :=
  (show MatrixGroup k n →* Module.End k ↥(BP k n d) from
    { toFun := transL d
      map_one' := by
        ext p : 1
        apply Subtype.ext
        rw [transL_val, show tP (1 : MatrixGroup k n) = X from funext tP_one]
        simp
      map_mul' := by
        intro g h
        ext p : 1
        apply Subtype.ext
        change aeval (tP (g*h)) p.val = aeval (tP g) (aeval (tP h) p.val)
        have e : (aeval (tP g)).comp (aeval (tP h)) = aeval (tP (g*h)) := by
          ext i : 1
          simpa only [AlgHom.comp_apply, aeval_X] using tP_mul g h i
        exact (DFunLike.congr_fun e p.val).symm }).toHomUnits
noncomputable def vanish (d : ℕ) (H : Subgroup (MatrixGroup k n)) : Submodule k ↥(BP k n d) where
  carrier := {p | ∀ x ∈ H, eval (matrixCoordinates x) p.val = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb x hx; change eval _ (a.val+b.val) = _; rw [map_add, ha x hx, hb x hx, add_zero]
  smul_mem' := by intro a b hb x hx; change eval _ (a • b.val) = _; rw [smul_eq_C_mul, map_mul, hb x hx, mul_zero]
lemma stab_vanish (H : MatrixAlgebraicSubgroup k n) : ∃ d, ∀ g : MatrixGroup k n,
    g ∈ underlying H ↔ ∀ p ∈ vanish d (underlying H), (transRep d g).val p ∈ vanish d (underlying H) := by
  letI := matrixZariski k n
  obtain ⟨S,hS⟩ := closed_eqns matrixCoordinates (underlying H : Set (MatrixGroup k n)) (ClosedSubgroup.isClosed' H)
  obtain ⟨d,hd⟩ := fg_vanish S
  refine ⟨d,fun g => ⟨?_,?_⟩⟩
  · intro hg p hp x hx
    change eval (matrixCoordinates x) (aeval (tP g) p.val) = 0
    rw [bind_eval]
    simp only [tP_eval]
    exact hp (x*g) ((underlying H).mul_mem hx hg)
  · intro hg
    apply (hS g).mpr
    apply hd
    intro p hp hpdeg
    let p' : BP k n d := ⟨p,(mem_restrictTotalDegree _ _ _).mpr hpdeg⟩
    have hp' : p' ∈ vanish d (underlying H) := by
      intro x hx
      change p ∈ RingHom.ker (eval (matrixCoordinates x))
      exact (Ideal.span_le.mpr (show S ⊆ (RingHom.ker (eval (matrixCoordinates x)) : Set _) from fun q hq => (hS x).mp hx q hq)) hp
    have hh := hg p' hp' 1 (underlying H).one_mem
    change eval (matrixCoordinates 1) (aeval (tP g) p) = 0 at hh
    simpa only [bind_eval, tP_eval, one_mul] using hh
lemma transP_regular (d : ℕ) (v : BP k n d) (l : (BP k n d) →ₗ[k] k) :
    P matrixCoordinates (fun g : MatrixGroup k n => l ((transRep d g).val v)) := by
  obtain ⟨L,hL⟩ := LinearMap.exists_extend l
  obtain ⟨p,hp⟩ := tP_reg v.val L
  refine ⟨p,fun g => ?_⟩
  change eval (matrixCoordinates g) p = l (transL d g v)
  rw [← hL]
  exact hp g
end Translation

section Bases
variable {k : Type*} [Field k] {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
lemma rep_aux (H : Subgroup (MatrixGroup k n)) (U : Submodule k V)
    (F : MatrixGroup k n →* (Module.End k V)ˣ)
    (hF : ∀ g, g ∈ H ↔ ∀ v ∈ U, (F g).val v ∈ U)
    (hP : ∀ (v : V) (l : V →ₗ[k] k), P matrixCoordinates (fun g => l ((F g).val v))) :
    ∃ (m d : ℕ) (ρ : MatrixGroup k n →* MatrixGroup k m) (τ : H →* MatrixGroup k d)
      (J : Matrix (Fin m) (Fin d) k), Reg matrixCoordinates matrixCoordinates ρ ∧
      Reg (fun x : H => matrixCoordinates x.val) matrixCoordinates τ ∧
      ∀ g h, (ρ g).val * J = J * h.val ↔ ∃ x : H, x.val = g ∧ τ x = h := by
  classical
  let b := Module.finBasis k V
  let c := Module.finBasis k U
  let f : H →* Module.End k U := {
    toFun := fun g => ((F g.val).val.comp U.subtype).codRestrict U (fun v => (hF _).mp g.property v v.property)
    map_one' := by
      ext v : 1
      apply Subtype.ext
      change (F 1).val v.val = v.val
      rw [map_one]; rfl
    map_mul' := by
      intro g h
      ext v : 1
      apply Subtype.ext
      change (F (g.val*h.val)).val v.val = (F g.val).val ((F h.val).val v.val)
      rw [map_mul]; rfl }
  let ρ := (Units.map (LinearMap.toMatrixAlgEquiv b).toRingHom.toMonoidHom).comp F
  let τ := (Units.map (LinearMap.toMatrixAlgEquiv c).toRingHom.toMonoidHom).comp f.toHomUnits
  let J := LinearMap.toMatrix c b U.subtype
  have hρ (g : MatrixGroup k n) : (ρ g).val = LinearMap.toMatrix b b (F g).val := rfl
  have hτ (g : H) : (τ g).val = LinearMap.toMatrix c c (f g) := rfl
  have f_apply (g : H) (u : U) : (f g u).val = (F g.val).val u.val := rfl
  have regρ (i j : Fin _) : P matrixCoordinates (fun g => (ρ g).val i j) := by
    simpa only [hρ, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using hP (b j) (b.coord i)
  have regτ (i j : Fin _) : P (fun x : H => matrixCoordinates x.val) (fun g => (τ g).val i j) := by
    obtain ⟨l,hl⟩ := LinearMap.exists_extend (c.coord i)
    obtain ⟨p,hp⟩ := hP (c j).val l
    refine ⟨p, fun g => ?_⟩
    change eval (matrixCoordinates g.val) p = (τ g).val i j
    rw [hp, hτ, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply, ← hl]
    rfl
  have Co (g : MatrixGroup k n) : matrixCoordinates g ∘ Sum.swap = matrixCoordinates g⁻¹ := by
    funext t; rcases t with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [matrixCoordinates]
  refine ⟨_,_,ρ,τ,J,?_,?_,?_⟩
  · rintro (⟨i,j⟩ | ⟨i,j⟩)
    · exact regρ i j
    · obtain ⟨p,hp⟩ := regρ i j
      refine ⟨rename Sum.swap p,fun g => ?_⟩
      change eval (matrixCoordinates g) (rename Sum.swap p) = ((ρ g)⁻¹).val i j
      rw [eval_rename, Co, ← map_inv]
      exact hp g⁻¹
  · rintro (⟨i,j⟩ | ⟨i,j⟩)
    · exact regτ i j
    · obtain ⟨p,hp⟩ := regτ i j
      refine ⟨rename Sum.swap p,fun g => ?_⟩
      change eval (matrixCoordinates g.val) (rename Sum.swap p) = ((τ g)⁻¹).val i j
      rw [eval_rename, Co, ← map_inv]
      exact hp g⁻¹
  · intro g h
    let e := Matrix.toLin c c h.val
    have he : LinearMap.toMatrix c c e = h.val := LinearMap.toMatrix_toLin _ _ _
    have Eq : (ρ g).val * J = J * h.val ↔ (F g).val.comp U.subtype = U.subtype.comp e := by
      rw [hρ, ← he]
      change LinearMap.toMatrix b b _ * LinearMap.toMatrix c b _ = LinearMap.toMatrix c b _ * LinearMap.toMatrix c c _ ↔ _
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, (LinearMap.toMatrix c b).injective.eq_iff]
    rw [Eq]
    constructor
    · intro hs
      have hg : g ∈ H := (hF g).mpr (fun v hv => by
        have eh : (F g).val v = (e ⟨v,hv⟩).val := LinearMap.congr_fun hs ⟨v,hv⟩
        rw [eh]; exact (e ⟨v,hv⟩).property)
      refine ⟨⟨g,hg⟩,rfl,Units.ext ?_⟩
      rw [hτ, ← he]
      congr 1
      ext v : 1
      apply Subtype.ext
      exact LinearMap.congr_fun hs v
    · rintro ⟨x,rfl,rfl⟩
      dsimp only [e]
      rw [hτ,Matrix.toLin_toMatrix]
      ext v : 1
      exact (f_apply x v).symm
end Bases

section Blocks
variable {k : Type*} [Field k]
variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
noncomputable def blockR : Matrix α α k × Matrix β β k →+* Matrix (α ⊕ β) (α ⊕ β) k where
  toFun x := Matrix.fromBlocks x.1 0 0 x.2
  map_zero' := Matrix.fromBlocks_zero
  map_one' := Matrix.fromBlocks_one
  map_add' := by intro x y; simp [Matrix.fromBlocks_add]
  map_mul' := by intro x y; simp [Matrix.fromBlocks_multiply]
noncomputable def blockG : GLx k α × GLx k β →* GLx k (α ⊕ β) :=
  (Units.map blockR.toMonoidHom).comp MulEquiv.prodUnits.symm.toMonoidHom
lemma blockVal (x : GLx k α × GLx k β) : (blockG x).val = Matrix.fromBlocks x.1.val 0 0 x.2.val := rfl
lemma blockNil (x : GLx k α × GLx k β) (h : IsNilpotent ((blockG x).val - 1)) :
    IsNilpotent (x.1.val - 1) ∧ IsNilpotent (x.2.val - 1) := by
  obtain ⟨m,hm⟩ := h
  change (blockR (x.1.val,x.2.val) - 1)^m = 0 at hm
  rw [← map_one blockR, ← map_sub, ← map_pow, ← map_zero blockR] at hm
  have e : ((x.1.val,x.2.val) - 1)^m = 0 := by
    apply Prod.ext
    · exact congrArg Matrix.toBlocks₁₁ hm
    · exact congrArg Matrix.toBlocks₂₂ hm
  exact ⟨⟨m,congrArg Prod.fst e⟩,⟨m,congrArg Prod.snd e⟩⟩
noncomputable def shear (J : Matrix β γ k) : GLx k (α ⊕ (β ⊕ γ)) :=
  blockG (1, ⟨Matrix.fromBlocks 1 J 0 1, Matrix.fromBlocks 1 (-J) 0 1,
    by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one],
    by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]⟩)
lemma shearDiag (J : Matrix β γ k) (x : GLx k α) (a : GLx k β) (b : GLx k γ) (y : GLx k α) (c : GLx k β) (d : GLx k γ) :
    blockG (x, blockG (a,b)) = shear J * blockG (y, blockG (c,d)) * (shear J)⁻¹ ↔
      x = y ∧ a = c ∧ b = d ∧ a.val * J = J * d.val := by
  rw [eq_mul_inv_iff_mul_eq]
  simp only [Units.ext_iff, Units.val_mul, Units.val_one, shear, blockVal, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  simp [and_comm]
def ciMap {α β : Type*} (f : α → β) : CI α → CI β
  | .inl (i,j) => .inl (f i, f j)
  | .inr (i,j) => .inr (f i, f j)
noncomputable def reGL (e : α ≃ β) : GLx k α ≃* GLx k β := Units.mapEquiv (Matrix.reindexRingEquiv k e).toMulEquiv
lemma coord_reindex (e : α ≃ β) (g : GLx k α) (i : CI β) :
    coord (reGL (k := k) e g) i = coord g (ciMap e.symm i) := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl
lemma blockReg {X σ : Type*} {c : X → σ → k} {f : X → GLx k α × GLx k β} (hf : Reg c pc f) :
    Reg c coord (fun x => blockG (f x)) := by
  rintro (⟨i,j⟩ | ⟨i,j⟩) <;> rcases i with i | i <;> rcases j with j | j
  · exact hf (.inl (.inl (i,j)))
  · exact P.const _ 0
  · exact P.const _ 0
  · exact hf (.inr (.inl (i,j)))
  · exact hf (.inl (.inr (i,j)))
  · exact P.const _ 0
  · exact P.const _ 0
  · exact hf (.inr (.inr (i,j)))
lemma regConj (u : GLx k α) : Reg coord coord (MulAut.conj u) := by
  have aux (A : GLx k α → Matrix α α k) (hA : ∀ i j, P coord (fun x => A x i j)) (i j : α) :
      P coord (fun x => ((u.val * A x) * (u⁻¹).val) i j) :=
    matP_mul (A := fun x => u.val * A x) (B := fun _ => (u⁻¹).val)
      (matP_mul (A := fun _ => u.val) (B := A) (fun i j => P.const coord (u.val i j)) hA)
      (fun i j => P.const coord ((u⁻¹).val i j)) i j
  rintro (⟨i,j⟩ | ⟨i,j⟩)
  · exact aux (fun x => x.val) (fun i j => P.var coord (Sum.inl (i,j))) i j
  · have hh (x : GLx k α) : (MulAut.conj u x)⁻¹ = MulAut.conj u (x⁻¹) := (map_inv (MulAut.conj u) x).symm
    change P coord (fun x : GLx k α => ((MulAut.conj u x)⁻¹).val i j)
    simp only [hh]
    exact aux (fun x => (x⁻¹).val) (fun i j => P.var coord (Sum.inr (i,j))) i j
end Blocks

section Construction
variable {k : Type u} [Field k] [Infinite k] {n m d : ℕ}
set_option maxHeartbeats 1000000 in
lemma in_class (C₀ : Set (GroupClass k)) (hC : Admissible C₀) (H : MatrixAlgebraicSubgroup k n)
    (ρ : MatrixGroup k n →* MatrixGroup k m) (τ : underlying H →* MatrixGroup k d)
    (J : Matrix (Fin m) (Fin d) k) (rρ : Reg matrixCoordinates matrixCoordinates ρ)
    (rτ : Reg (fun x : underlying H => matrixCoordinates x.val) matrixCoordinates τ)
    (hj : ∀ g h, (ρ g).val * J = J * h.val ↔ ∃ x : underlying H, x.val = g ∧ τ x = h) : isoClass n H ∈ C₀ := by
  let r := n+(m+d)
  let e : Fin n ⊕ (Fin m ⊕ Fin d) ≃ Fin r := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let E := reGL (k := k) e
  let X₀ := MatrixGroup k n × MatrixGroup k d
  let f₀ : X₀ →* GLx k (Fin n ⊕ (Fin m ⊕ Fin d)) :=
    blockG.comp ((MonoidHom.fst _ _).prod (blockG.comp ((ρ.comp (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _))))
  let f : X₀ →* MatrixGroup k r := E.toMonoidHom.comp f₀
  let s := shear (α := Fin n) J
  let u := E s
  let f' : X₀ →* MatrixGroup k r := (MulAut.conj u).toMonoidHom.comp f
  have rρ' : Reg coord coord ρ := by
    rw [coord_finFun n, coord_finFun m]
    exact rρ
  have Rf {Z : Type u} {σ : Type} {c : Z → σ → k} {p : Z → X₀} (hp : Reg c pc p) : Reg c coord (f ∘ p) := by
    have h1 : Reg c pc (fun z => (ρ (p z).1,(p z).2)) := by
      rintro (i|i)
      · exact (rρ' i).comp (f := fun z => (p z).1) (fun j => hp (.inl j))
      · exact hp (.inr i)
    have h2 : Reg c pc (fun z => ((p z).1,blockG (ρ (p z).1,(p z).2))) := by
      rintro (i|i)
      · exact hp (.inl i)
      · exact blockReg h1 i
    intro i
    change P c (fun z => coord (reGL e (f₀ (p z))) i)
    simp only [coord_reindex]
    exact blockReg h2 (ciMap e.symm i)
  have fr : Reg pc coord f := Rf (p := id) (fun i => P.var _ i)
  let pick : CI (Fin n) ⊕ CI (Fin d) → CI (Fin r) :=
    Sum.elim (ciMap (e ∘ Sum.inl)) (ciMap (e ∘ Sum.inr ∘ Sum.inr))
  have hpick (x : X₀) (i : CI (Fin n) ⊕ CI (Fin d)) : coord (f x) (pick i) = pc x i := by
    change coord (reGL e (f₀ x)) (pick i) = _
    rw [coord_reindex]
    rcases i with (⟨i,j⟩ | ⟨i,j⟩) | (⟨i,j⟩ | ⟨i,j⟩) <;>
      simp only [pick, Sum.elim_inl, Sum.elim_inr, ciMap, Function.comp_apply, Equiv.symm_apply_apply] <;> rfl
  have cl : @IsClosed _ (matrixZariski k r) (Set.range f) := by
    rw [← ztop_fin]
    exact graph_closed f fr pick hpick
  have cl' : @IsClosed _ (matrixZariski k r) (Set.range f') := by
    letI := matrixZariski k r
    have he : Set.range f' = (MulAut.conj u).symm ⁻¹' Set.range f := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y,((MulAut.conj u).symm_apply_apply (f y)).symm⟩
      · rintro ⟨y,hy⟩
        exact ⟨y, by change MulAut.conj u (f y) = x; rw [hy, MulEquiv.apply_symm_apply]⟩
    rw [he]
    apply cl.preimage
    change @Continuous _ _ (matrixZariski k r) (matrixZariski k r) _
    rw [← ztop_fin]
    simpa using (regConj u⁻¹).cont
  have conn (a : X₀ →* MatrixGroup k r) (ha : Reg pc coord a) : @IsConnected _ (matrixZariski k r) (Set.range a) := by
    rw [← ztop_fin]
    letI := ztop (pc (k := k) (α := Fin n) (β := Fin d))
    letI := ztop (coord (k := k) (α := Fin r))
    simpa only [Set.image_univ] using (prodConn (k := k) (α := Fin n) (β := Fin d)).image a ha.cont.continuousOn
  have nf (x : X₀) (h : IsNilpotent ((f x).val - 1)) : IsNilpotent (x.1.val - 1) ∧ IsNilpotent (x.2.val - 1) := by
    let eR := Matrix.reindexRingEquiv k e
    have h' : IsNilpotent (eR ((f₀ x).val - 1)) := by rw [map_sub,map_one]; exact h
    have hb := blockNil (x.1,blockG (ρ x.1,x.2)) ((nil_transfer eR _).mp h')
    exact ⟨hb.1,(blockNil _ hb.2).2⟩
  let A := fromRange f cl
  let B := fromRange f' cl'
  have Ar : IsReductive A := rangeRed f cl (conn f fr) (fun N hN hn => normalProd N hN fun x hx => nf x (hn x hx))
  have Br : IsReductive B := rangeRed f' cl' (conn f' ((regConj u).comp fr))
    (fun N hN hn => normalProd N hN fun x hx => nf x ((nil_conj u (f x)).mp (hn x hx)))
  let I := intersection A B
  have iC : isoClass r I ∈ C₀ := hC.2 r topGroup A B le_top le_top (hC.1 _ _ Ar) (hC.1 _ _ Br) (hC.1 _ _ topRed)
  let g : underlying H →* MatrixGroup k r := f.comp ((underlying H).subtype.prod τ)
  have hfEq (x y : X₀) : f x = f' y ↔ x.1 = y.1 ∧ ρ x.1 = ρ y.1 ∧ x.2 = y.2 ∧ (ρ x.1).val * J = J * y.2.val := by
    change E (f₀ x) = E s * E (f₀ y) * (E s)⁻¹ ↔ _
    rw [← map_inv, ← map_mul, ← map_mul, E.injective.eq_iff]
    exact shearDiag J x.1 (ρ x.1) x.2 y.1 (ρ y.1) y.2
  have hg (x : underlying H) : g x ∈ underlying I := by
    change (∃ z, f z = g x) ∧ (∃ y, f' y = g x)
    refine ⟨⟨(x.val,τ x),rfl⟩,⟨(x.val,τ x),?_⟩⟩
    exact ((hfEq (x.val,τ x) (x.val,τ x)).mpr ⟨rfl,rfl,rfl,(hj _ _).mpr ⟨x,rfl,rfl⟩⟩).symm
  let g' := g.codRestrict (underlying I) hg
  have bij : Function.Bijective g' := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply coord_inj
      funext i
      exact (hpick (x.val,τ x) (.inl i)).symm.trans ((congrArg (fun z : underlying I => coord z.val (pick (.inl i))) hxy).trans (hpick (y.val,τ y) (.inl i)))
    · rintro ⟨z,hz⟩
      change (∃ x, f x = z) ∧ (∃ y, f' y = z) at hz
      obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hz
      obtain ⟨_,_,hxy,hjxy⟩ := (hfEq x y).mp (hx.trans hy.symm)
      obtain ⟨a,ha,hat⟩ := (hj x.1 y.2).mp hjxy
      refine ⟨a,Subtype.ext ?_⟩
      change f (a.val,τ a) = z
      rw [ha, hat, ← hxy]
      exact hx
  let iso := MulEquiv.ofBijective g' bij
  have iso_val (x : underlying H) : (iso x).val = f (x.val,τ x) := by
    change ((MulEquiv.ofBijective g' bij) x).val = _
    rw [MulEquiv.ofBijective_apply]
    rfl
  have eqClass : isoClass n H = isoClass r I := by
    apply Quot.sound
    refine ⟨iso,?_,?_⟩
    · have hr : Reg (fun x : underlying H => matrixCoordinates x.val) pc (fun x : underlying H => (x.val,τ x)) := by
        rintro (i|i)
        · simpa only [pc,Sum.elim_inl,coord_fin] using P.var (fun x : underlying H => matrixCoordinates x.val) i
        · simpa only [pc,Sum.elim_inr,coord_fin] using rτ i
      intro i
      obtain ⟨p,hp⟩ := Rf hr i
      refine ⟨p,fun x => ?_⟩
      change eval (matrixCoordinates x.val) p = matrixCoordinates (iso x).val i
      rw [iso_val]
      simpa only [coord_fin,Function.comp_apply] using hp x
    · intro i
      refine ⟨MvPolynomial.X (pick (.inl i)),?_⟩
      intro y
      obtain ⟨x,rfl⟩ := iso.surjective y
      rw [iso.symm_apply_apply,eval_X,iso_val]
      simpa only [coord_fin,pc,Sum.elim_inl] using hpick (x.val,τ x) (.inl i)
  exact eqClass ▸ iC
end Construction

lemma all_groups {k : Type*} [Field k] [IsAlgClosed k] (C₀ : Set (GroupClass k)) (hC : Admissible C₀)
    (n : ℕ) (H : MatrixAlgebraicSubgroup k n) : isoClass n H ∈ C₀ := by
  obtain ⟨d,hd⟩ := stab_vanish H
  obtain ⟨m,d',ρ,τ,J,hr,hτ,hJ⟩ := rep_aux (underlying H) (vanish d (underlying H)) (transRep d) hd (transP_regular d)
  exact in_class C₀ hC H ρ τ J hr hτ hJ
end Mo331142

theorem OMA.solution : type_of% @OMA.S_mo_331142.main := by
  intro k _ _
  have h (n : ℕ) (H : MatrixAlgebraicSubgroup k n) : isoClass n H ∈ ⋂₀ {C : Set (GroupClass k) | Admissible C} :=
    Set.mem_sInter.mpr (fun C hC => Mo331142.all_groups C hC n H)
  refine ⟨Set.eq_univ_of_forall ?_,fun n H _ => h n H⟩
  intro x
  induction x using Quot.ind with
  | mk p => exact h p.1 p.2