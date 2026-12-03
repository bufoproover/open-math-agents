import OMAStatements.S_mo_237908

namespace OMA.M237908
open Function SemidirectProduct

lemma maxIdeal (A : Type) [Ring A] [Nontrivial A] :
    ∃ I : TwoSidedIdeal A, 1 ∉ I ∧ ∀ J : TwoSidedIdeal A, 1 ∉ J → I ≤ J → J ≤ I := by
  classical
  apply zorn_le₀ {I : TwoSidedIdeal A | 1 ∉ I}
  intro c hc hchain
  by_cases hne : c.Nonempty
  · let J : TwoSidedIdeal A := TwoSidedIdeal.mk' {a | ∃ I ∈ c, a ∈ I}
      (by obtain ⟨I,hI⟩ := hne; exact ⟨I,hI,I.zero_mem⟩)
      (by
        rintro x y ⟨I,hI,hx⟩ ⟨K,hK,hy⟩
        rcases hchain.total hI hK with h | h
        · exact ⟨K,hK,K.add_mem (h hx) hy⟩
        · exact ⟨I,hI,I.add_mem hx (h hy)⟩)
      (by rintro x ⟨I,hI,hx⟩; exact ⟨I,hI,I.neg_mem hx⟩)
      (by rintro x y ⟨I,hI,hy⟩; exact ⟨I,hI,I.mul_mem_left x y hy⟩)
      (by rintro x y ⟨I,hI,hx⟩; exact ⟨I,hI,I.mul_mem_right x y hx⟩)
    refine ⟨J, ?_, ?_⟩
    · rintro ⟨I,hI,h⟩
      exact hc hI (by simpa using h)
    · intro I hI x hx
      exact ⟨I,hI,by simpa using hx⟩
  · refine ⟨⊥, ?_, fun I hI => (hne ⟨I,hI⟩).elim⟩
    simp

lemma simpleQuot (A : Type) [Ring A] [Nontrivial A] :
    ∃ (R : Type) (_ : Ring R), (1 : R) ≠ 0 ∧
      (∀ f : R →+* R, Injective f) ∧ ∃ π : A →+* R, Surjective π := by
  obtain ⟨I,hI,hmax⟩ := maxIdeal A
  let π := I.ringCon.mk'
  have kerπ : TwoSidedIdeal.ker π = I := TwoSidedIdeal.ker_ringCon_mk' I
  have hπ : Surjective π := I.ringCon.mk'_surjective
  have hn : (1 : I.ringCon.Quotient) ≠ 0 := by
    intro h
    apply hI
    rw [← kerπ, TwoSidedIdeal.mem_ker, map_one]
    exact h
  refine ⟨I.ringCon.Quotient, inferInstance, hn, ?_, π, hπ⟩
  intro f
  let K := TwoSidedIdeal.ker (f.comp π)
  have hIK : I ≤ K := by
    intro x hx
    have hh : π x = 0 := (TwoSidedIdeal.mem_ker π).mp (by rw [kerπ]; exact hx)
    exact (TwoSidedIdeal.mem_ker (f.comp π)).mpr (by simp [hh])
  have hK : 1 ∉ K := by
    intro h
    apply hn
    simpa using (TwoSidedIdeal.mem_ker (f.comp π)).mp h
  have hKI := hmax K hK hIK
  intro x y hxy
  obtain ⟨a, rfl⟩ := hπ x
  obtain ⟨b, rfl⟩ := hπ y
  have h : a-b ∈ K := (TwoSidedIdeal.mem_ker (f.comp π)).mpr (by simp [hxy])
  have hh : π (a-b) = 0 := (TwoSidedIdeal.mem_ker π).mp (by rw [kerπ]; exact hKI h)
  exact sub_eq_zero.mp (by simpa only [map_sub] using hh)

abbrev V := ℕ → ZMod 2
abbrev E := Module.End (ZMod 2) V
abbrev EE := Module.End (ZMod 2) (V × V)

def getE (b : Bool) : E where
  toFun x n := x (2*n + b.toNat)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def putE (b : Bool) : E where
  toFun x n := if n % 2 = b.toNat then x (n/2) else 0
  map_add' x y := by ext n; split <;> simp_all
  map_smul' c x := by ext n; split <;> simp_all

lemma get_put (b c : Bool) : getE b * putE c = if b = c then 1 else 0 := by
  apply LinearMap.ext
  intro x
  funext n
  have hx : (getE b * putE c) x n =
      if (2*n+b.toNat)%2 = c.toNat then x ((2*n+b.toNat)/2) else 0 := rfl
  rw [hx]
  cases b <;> cases c <;>
    simp [show ∀ k : ℕ, (2*k+1)/2 = k by omega, show ∀ k : ℕ, (2*k+1)%2 = 1 by omega]

def lo (r : E) : EE where
  toFun x := (r x.2,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def hi : EE where
  toFun x := (0,x.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def diag : E →+* EE where
  toFun r := {
    toFun := fun x => (r x.1, r x.2)
    map_add' := by simp
    map_smul' := by simp }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma diag_form (r : E) : diag r = lo r * hi + hi * lo r := by
  apply LinearMap.ext
  intro x
  change (r x.1,r x.2) = (r x.1,0) + (0,r x.2)
  simp

lemma lo_sq (r : E) : lo r * lo r = 0 := by
  apply LinearMap.ext
  intro x
  change (r 0, (0 : V)) = (0,0)
  simp

lemma hi_sq : hi * hi = 0 := by
  apply LinearMap.ext
  intro x
  rfl

def unitOfNil {R : Type} [Ring R] (x : R) (hx : x*x=0) : Rˣ where
  val := 1+x
  inv := 1-x
  val_inv := by rw [add_mul, mul_sub, mul_sub, hx]; simp
  inv_val := by rw [sub_mul, mul_add, mul_add, hx]; simp

abbrev Ix := Option (Bool × Bool)

def u0 : Ix → EEˣ
  | none => unitOfNil hi hi_sq
  | some (false,b) => unitOfNil (lo (getE b)) (lo_sq _)
  | some (true,b) => unitOfNil (lo (putE b)) (lo_sq _)

def act0 : FreeGroup Ix →* EEˣ := FreeGroup.lift u0

abbrev ring0 := Subring.closure (Set.range fun q => (act0 q : EE))

lemma lo_hi_mem : hi ∈ ring0 := by
  have h : (1 : EE) + hi ∈ ring0 := by
    apply Subring.subset_closure
    exact ⟨FreeGroup.of none, by simp [act0, u0, unitOfNil]⟩
  simpa using ring0.sub_mem h ring0.one_mem

lemma lo_get_mem (b : Bool) : lo (getE b) ∈ ring0 := by
  have h : (1 : EE) + lo (getE b) ∈ ring0 := by
    apply Subring.subset_closure
    exact ⟨FreeGroup.of (some (false,b)), by simp [act0, u0, unitOfNil]⟩
  simpa using ring0.sub_mem h ring0.one_mem

lemma lo_put_mem (b : Bool) : lo (putE b) ∈ ring0 := by
  have h : (1 : EE) + lo (putE b) ∈ ring0 := by
    apply Subring.subset_closure
    exact ⟨FreeGroup.of (some (true,b)), by simp [act0, u0, unitOfNil]⟩
  simpa using ring0.sub_mem h ring0.one_mem

def subu : FreeGroup Ix →* ring0ˣ where
  toFun q := ⟨⟨act0 q, Subring.subset_closure ⟨q,rfl⟩⟩,
    ⟨act0 q⁻¹, Subring.subset_closure ⟨q⁻¹,rfl⟩⟩,
    by apply Subtype.ext; simp,
    by apply Subtype.ext; simp⟩
  map_one' := by apply Units.ext; apply Subtype.ext; simp
  map_mul' q t := by apply Units.ext; apply Subtype.ext; simp

lemma subu_gen : Subring.closure (Set.range fun q => (subu q : ring0)) = ⊤ := by
  rw [← top_le_iff]
  intro ⟨r,hr⟩ htop
  clear htop
  induction hr using Subring.closure_induction with
  | mem x hx => obtain ⟨q,rfl⟩ := hx; exact Subring.subset_closure ⟨q,rfl⟩
  | zero => exact Subring.zero_mem _
  | one => exact Subring.one_mem _
  | add _ _ _ _ hx hy => exact Subring.add_mem _ hx hy
  | neg _ _ hx => exact Subring.neg_mem _ hx
  | mul _ _ _ _ hx hy => exact Subring.mul_mem _ hx hy

lemma ringData : ∃ (R : Type) (_ : Ring R), (1:R) ≠ 0 ∧ (1:R)+1=0 ∧
    (∀ f : R →+* R, Injective f) ∧
    ∃ (u : FreeGroup Ix →* Rˣ) (p q : Bool → R),
      Subring.closure (Set.range fun g => (u g : R)) = ⊤ ∧
      ∀ a b, p a * q b = if a = b then 1 else 0 := by
  letI : Nontrivial ring0 := ⟨⟨1,0,fun h => by
    have he := LinearMap.congr_fun (congrArg Subtype.val h) ((fun _ => 1 : V), 0)
    have hh := congrFun (congrArg Prod.fst he) 0
    exact one_ne_zero hh⟩⟩
  obtain ⟨R,iR,hn,hs,π,hπ⟩ := simpleQuot ring0
  let p0 (b : Bool) : ring0 := ⟨diag (getE b), by
    rw [diag_form]; exact ring0.add_mem (ring0.mul_mem (lo_get_mem b) lo_hi_mem)
      (ring0.mul_mem lo_hi_mem (lo_get_mem b))⟩
  let q0 (b : Bool) : ring0 := ⟨diag (putE b), by
    rw [diag_form]; exact ring0.add_mem (ring0.mul_mem (lo_put_mem b) lo_hi_mem)
      (ring0.mul_mem lo_hi_mem (lo_put_mem b))⟩
  refine ⟨R,iR,hn, ?_, hs, (Units.map π.toMonoidHom).comp subu, π ∘ p0, π ∘ q0, ?_, ?_⟩
  · have h : (1 : ring0) + 1 = 0 := by
      apply Subtype.ext; apply LinearMap.ext
      rintro ⟨x,y⟩
      change (x+x,y+y) = (0,0)
      have hh (z : V) : z+z=0 := by
        funext n
        change z n + z n = 0
        generalize z n = b
        fin_cases b <;> decide
      simp [hh]
    simpa using congrArg π h
  · rw [← top_le_iff]
    intro r htop
    clear htop
    obtain ⟨s,rfl⟩ := hπ r
    have h : s ∈ Subring.closure (Set.range fun g => (subu g : ring0)) := by rw [subu_gen]; trivial
    induction h using Subring.closure_induction with
    | mem x hx => obtain ⟨g,rfl⟩ := hx; exact Subring.subset_closure ⟨g,rfl⟩
    | zero => simp
    | one => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
    | neg _ _ hx => rw [map_neg]; exact Subring.neg_mem _ hx
    | mul _ _ _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy
  · intro a b
    have h : p0 a * q0 b = if a = b then 1 else 0 := by
      apply Subtype.ext
      change diag (getE a) * diag (putE b) = _
      rw [← map_mul, get_put]
      split <;> simp_all
    change π (p0 a) * π (q0 b) = _
    rw [← map_mul, h]
    split <;> simp_all

section
variable {R : Type} [Ring R]
variable (p q : Bool → R)

def w (n : ℕ) : R := q false ^ n * q true
def z (n : ℕ) : R := p true * p false ^ n

lemma zw (hpq : ∀ a b, p a * q b = if a = b then 1 else 0) (n m : ℕ) :
    z p n * w q m = if n = m then 1 else 0 := by
  have h00 : p false * q false = 1 := by simpa using hpq false false
  have h11 : p true * q true = 1 := by simpa using hpq true true
  have h01 : p false * q true = 0 := by simpa using hpq false true
  have h10 : p true * q false = 0 := by simpa using hpq true false
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa [z,w] using h11
    | succ m => simp [z,w,pow_succ',← mul_assoc,h10]
  | succ n ih =>
    cases m with
    | zero => simp [z,w,pow_succ,mul_assoc,h01]
    | succ m =>
      simp only [Nat.succ.injEq]
      rw [← ih m]
      simp only [z,w]
      rw [pow_succ (p false), pow_succ' (q false)]
      calc
        _ = p true * p false ^ n * (p false * q false) * q false ^ m * q true := by simp only [mul_assoc]
        _ = _ := by simp [h00,mul_assoc]

def tailIdeal : Submodule R R where
  carrier := {r | ∃ n : ℕ, ∀ m ≥ n, r * w q m = 0}
  zero_mem' := ⟨0, fun m _ => zero_mul _⟩
  add_mem' := by
    rintro a b ⟨n,ha⟩ ⟨k,hb⟩
    exact ⟨max n k, fun m hm => by rw [add_mul, ha m (le_trans (le_max_left _ _) hm),
      hb m (le_trans (le_max_right _ _) hm), add_zero]⟩
  smul_mem' := by
    rintro r a ⟨n,ha⟩
    exact ⟨n, fun m hm => by change (r*a)*w q m=0; rw [mul_assoc,ha m hm,mul_zero]⟩

abbrev MM := R × (R ⧸ tailIdeal q)

def splitR : R →ₗ[R] MM q where
  toFun r := (r * q false, (tailIdeal q).mkQ (r * q true))
  map_add' x y := by simp [add_mul]
  map_smul' c x := by
    change (c*x*q false,(tailIdeal q).mkQ (c*x*q true)) = (c*(x*q false), c • (tailIdeal q).mkQ (x*q true))
    rw [mul_assoc,mul_assoc]
    exact congrArg (fun y => (c * (x*q false),y)) ((tailIdeal q).mkQ.map_smul c (x*q true))

lemma splitR_surj (hpq : ∀ a b, p a * q b = if a = b then 1 else 0) : Surjective (splitR q) := by
  rintro ⟨a,b⟩
  obtain ⟨c,rfl⟩ := Submodule.mkQ_surjective (tailIdeal q) b
  refine ⟨a*p false+c*p true, ?_⟩
  change ((a*p false+c*p true)*q false,(tailIdeal q).mkQ ((a*p false+c*p true)*q true)) = _
  simp [add_mul,mul_assoc,hpq]

lemma nonfree (hpq : ∀ a b, p a * q b = if a = b then 1 else 0)
    (hn : (1:R) ≠ 0) (v : MM q) (hv : Surjective fun r : R => r • v)
    (hi : Injective fun r : R => r • v) : False := by
  let I := tailIdeal q
  let x : MM q := (0, I.mkQ 1)
  obtain ⟨r,hr⟩ := hv x
  change r • v = x at hr
  obtain ⟨b,hb⟩ := Submodule.mkQ_surjective I v.2
  have hrb : I.mkQ (r*b) = I.mkQ 1 := by
    have h := congrArg Prod.snd hr
    change r • v.2 = I.mkQ 1 at h
    rw [← hb, ← map_smul] at h
    exact h
  have hh : 1-r*b ∈ I := by
    apply (Submodule.Quotient.mk_eq_zero I).mp
    change I.mkQ (1-r*b) = 0
    rw [map_sub,hrb,sub_self]
  obtain ⟨n,hn'⟩ := hh
  let e := w q n * z p n
  have he : e ∈ I := by
    refine ⟨n+1, fun m hm => ?_⟩
    change (w q n * z p n) * w q m = 0
    rw [mul_assoc,zw p q hpq, if_neg (by omega),mul_zero]
  have hex : e • x = 0 := by
    change (e*0, e • I.mkQ 1) = _
    rw [mul_zero, ← map_smul]
    change ((0:R), I.mkQ (e*1)) = (0,0)
    rw [mul_one, show I.mkQ e = 0 from (Submodule.Quotient.mk_eq_zero I).mpr he]
  have her : e*r = 0 := hi (by change (e*r) • v = (0:R) • v; rw [mul_smul, hr, hex, zero_smul])
  have hew : (r*b)*w q n = w q n := by
    have h := hn' n le_rfl
    rw [sub_mul,one_mul, sub_eq_zero] at h
    exact h.symm
  have he0 : e * w q n = 0 := calc
    _ = e * ((r*b)*w q n) := by rw [hew]
    _ = _ := by rw [← mul_assoc, ← mul_assoc, her, zero_mul, zero_mul]
  have hw : w q n = 0 := by simpa [e,mul_assoc,zw p q hpq] using he0
  apply hn
  simpa [hw] using (zw p q hpq n n).symm

end

def trail {A : Type} : List (A × Bool) → Set (FreeGroup A)
  | [] => {1}
  | a :: l => insert (FreeGroup.mk (a :: l)) (trail l)

lemma trail_fin {A : Type} (l : List (A × Bool)) : (trail l).Finite := by
  induction l with
  | nil => simp [trail]
  | cons a l ih => exact ih.insert _

lemma mk_mem_trail {A : Type} (l : List (A × Bool)) : FreeGroup.mk l ∈ trail l := by
  cases l with
  | nil => exact Set.mem_singleton 1
  | cons a l => simp [trail]

lemma trail_one {A : Type} (l : List (A × Bool)) : (1 : FreeGroup A) ∈ trail l := by
  induction l <;> simp_all [trail]

lemma mk_app {A : Type} (l k : List (A × Bool)) : FreeGroup.mk (l++k) = FreeGroup.mk l * FreeGroup.mk k := rfl

lemma path_calc {A : Type} {s : Set (FreeGroup A)} {o : s} (ho : o.val = 1)
    (e : A → Equiv.Perm s)
    (he : ∀ (a : A) (x y : s), FreeGroup.of a * x.val = y.val → e a x = y)
    (l : List (A × Bool)) (hl : trail l ⊆ s) :
    ((FreeGroup.lift e (FreeGroup.mk l)) o).val = FreeGroup.mk l := by
  induction l with
  | nil => change ((FreeGroup.lift e 1) o).val = 1; simpa using ho
  | cons a l ih =>
    have hs : trail l ⊆ s := fun _ h => hl (Set.mem_insert_of_mem _ h)
    let x : s := FreeGroup.lift e (FreeGroup.mk l) o
    let y : s := ⟨FreeGroup.mk (a :: l), hl (mk_mem_trail _)⟩
    have hxy : x.val = FreeGroup.mk l := ih hs
    rcases a with ⟨a,b⟩
    cases b
    · have hp : FreeGroup.of a * y.val = x.val := by
        rw [hxy]
        change FreeGroup.of a * FreeGroup.mk ([(a,false)] ++ l) = _
        rw [mk_app]
        change FreeGroup.of a * ((FreeGroup.of a)⁻¹ * FreeGroup.mk l) = _
        group
      have h := congrArg (fun z => (e a).symm z) (he a y x hp)
      have hh : (e a).symm x = y := by simpa using h.symm
      change ((FreeGroup.lift e (FreeGroup.mk ([(a,false)] ++ l))) o).val = _
      rw [mk_app, map_mul]
      change (((FreeGroup.lift e ((FreeGroup.of a)⁻¹)) * FreeGroup.lift e (FreeGroup.mk l)) o).val = _
      rw [map_inv, FreeGroup.lift_apply_of]
      exact congrArg Subtype.val hh
    · have hp : FreeGroup.of a * x.val = y.val := by
        rw [hxy]
        change _ = FreeGroup.mk ([(a,true)] ++ l)
        rfl
      change ((FreeGroup.lift e (FreeGroup.mk ([(a,true)] ++ l))) o).val = _
      rw [mk_app, map_mul]
      change (((FreeGroup.lift e (FreeGroup.of a)) * FreeGroup.lift e (FreeGroup.mk l)) o).val = _
      rw [FreeGroup.lift_apply_of]
      exact congrArg Subtype.val (he a x y hp)

lemma free_sep {A : Type} (w : FreeGroup A) (hw : w ≠ 1) :
    ∃ (T : Type) (_iT : Group T) (_ : Finite T) (f : FreeGroup A →* T), f w ≠ 1 := by
  classical
  obtain ⟨l,rfl⟩ := Quot.exists_rep w
  let s := trail l
  have : Finite s := (trail_fin l).to_subtype
  have h (a : A) : ∃ e : Equiv.Perm s,
      ∀ (x y : s), FreeGroup.of a * x.val = y.val → e x = y := by
    let D := {x : s // FreeGroup.of a * x.val ∈ s}
    let f : D → s := Subtype.val
    let g : D → s := fun x => ⟨FreeGroup.of a * x.val.val, x.property⟩
    have hg : Injective g := by
      intro x y h
      apply Subtype.ext; apply Subtype.ext
      exact mul_left_cancel (congrArg Subtype.val h)
    obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f g Subtype.val_injective hg
    refine ⟨e, fun x y hxy => ?_⟩
    have hx : FreeGroup.of a * x.val ∈ s := hxy ▸ y.property
    exact (he ⟨x,hx⟩).trans (Subtype.ext hxy)
  choose e he using h
  refine ⟨Equiv.Perm s, inferInstance, inferInstance, FreeGroup.lift e, ?_⟩
  intro hh
  change FreeGroup.lift e (FreeGroup.mk l) = 1 at hh
  have hpath := path_calc (s := s) (o := ⟨1, trail_one l⟩) rfl e he l (fun _ h => h)
  rw [hh] at hpath
  exact hw hpath.symm

lemma free_hopf {A : Type} [Finite A] (f : FreeGroup A →* FreeGroup A)
    (hf : Surjective f) : Injective f := by
  apply (MonoidHom.ker_eq_bot_iff f).mp
  apply (Subgroup.eq_bot_iff_forall _).2
  intro w hw
  by_contra hn
  obtain ⟨T,iT,iFin,g,hg⟩ := free_sep w hn
  have : Finite (FreeGroup A →* T) := Finite.of_injective
    (fun h : FreeGroup A →* T => fun a : A => h (FreeGroup.of a)) (by
      intro h k hhk; ext a; exact congrFun hhk a)
  have hinj : Injective (fun g : FreeGroup A →* T => g.comp f) := by
    intro g h heq
    apply MonoidHom.ext
    intro x
    obtain ⟨y, hy⟩ := hf x
    rw [← hy]
    exact DFunLike.congr_fun heq y
  obtain ⟨k,hk⟩ := (Finite.injective_iff_surjective.mp hinj) g
  apply hg
  rw [← hk]
  change k (f w) = 1
  rw [MonoidHom.mem_ker.mp hw, map_one]

section
variable {R Q M N : Type} [Ring R] [Group Q] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

def act (M : Type) [AddCommGroup M] [Module R M] (u : Q →* Rˣ) : Q →* MulAut (Multiplicative M) where
  toFun q := {
    toFun := fun x => Multiplicative.ofAdd ((u q : R) • x.toAdd)
    invFun := fun x => Multiplicative.ofAdd (((u q)⁻¹ : Rˣ).val • x.toAdd)
    left_inv := fun x => by
      change Multiplicative.ofAdd ((((u q)⁻¹ : Rˣ).val : R) • ((u q : R) • x.toAdd)) = x
      simp [smul_smul]
    right_inv := fun x => by
      change Multiplicative.ofAdd ((u q : R) • (((u q)⁻¹ : Rˣ).val • x.toAdd)) = x
      simp [smul_smul]
    map_mul' := fun x y => by
      change Multiplicative.ofAdd ((u q : R) • (x.toAdd + y.toAdd)) =
        Multiplicative.ofAdd ((u q : R) • x.toAdd + (u q : R) • y.toAdd)
      rw [smul_add] }
  map_one' := by ext x; change Multiplicative.ofAdd ((u 1 : R) • x.toAdd) = x; simp
  map_mul' q t := by
    ext x
    change Multiplicative.ofAdd ((u (q*t) : R) • x.toAdd) = Multiplicative.ofAdd ((u q : R) • ((u t : R) • x.toAdd))
    simp [smul_smul]

abbrev SG (M : Type) [AddCommGroup M] [Module R M] (u : Q →* Rˣ) := Multiplicative M ⋊[act M u] Q

variable (u : Q →* Rˣ)
def j (x : M) : SG M u := inl (Multiplicative.ofAdd x)
def k (q : Q) : SG M u := inr q

@[simp] lemma right_j (x : M) : (j u x).right = 1 := rfl
@[simp] lemma right_k (q : Q) : (k u q : SG M u).right = q := rfl
@[simp] lemma j_zero : j u (0 : M) = 1 := rfl
@[simp] lemma j_add (x y : M) : j u (x+y) = j u x * j u y := inl.map_mul _ _
@[simp] lemma j_neg (x : M) : j u (-x) = (j u x)⁻¹ := inl.map_inv _
lemma j_inj : Injective (j u : M → SG M u) := fun _ _ h => congrArg Multiplicative.toAdd (inl_injective h)

lemma j_eq_of_right (g : SG M u) (h : g.right = 1) : j u g.left.toAdd = g := by
  cases g with
  | mk x q => change q = 1 at h; subst q; rfl

lemma conj_j (g : SG M u) (x : M) :
    g * j u x * g⁻¹ = j u ((u g.right : R) • x) := by
  change _ = inl (act M u g.right (Multiplicative.ofAdd x))
  rw [inl_aut, map_inv]
  have hg := inl_left_mul_inr_right g
  conv_lhs => rw [← hg]
  rw [mul_inv_rev]
  have hc : Commute (inl g.left) (inr g.right * inl (Multiplicative.ofAdd x) * (inr g.right)⁻¹ : SG M u) := by
    rw [← map_inv, ← inl_aut]
    exact (Commute.all _ _).map inl
  calc
    _ = inl g.left * (inr g.right * inl (Multiplicative.ofAdd x) * (inr g.right)⁻¹) * (inl g.left)⁻¹ := by unfold j; group
    _ = _ := by rw [hc.eq]; group

lemma sg_map (f : M →ₗ[R] N) (hf : Surjective f) : ∃ F : SG M u →* SG N u, Surjective F := by
  let fm : Multiplicative M →* Multiplicative N := f.toAddMonoidHom.toMultiplicative
  let F := SemidirectProduct.map (φ₁ := act M u) (φ₂ := act N u) fm (MonoidHom.id Q) (by
    intro q
    apply MonoidHom.ext
    intro x
    change Multiplicative.ofAdd (f ((u q : R) • x.toAdd)) = Multiplicative.ofAdd ((u q : R) • f x.toAdd)
    rw [map_smul])
  refine ⟨F, ?_⟩
  rintro ⟨n,q⟩
  obtain ⟨m,hm⟩ := hf n.toAdd
  refine ⟨⟨Multiplicative.ofAdd m,q⟩, ?_⟩
  apply SemidirectProduct.ext
  · exact congrArg Multiplicative.ofAdd hm
  · rfl

lemma gen_cyc {A : Type} {u : FreeGroup A →* Rˣ}
    (hu : Subring.closure (Set.range fun q => (u q : R)) = ⊤)
    {v : M} (hv : Surjective fun r : R => r • v) :
    Subgroup.closure (insert (j u v) (Set.range fun a => (k u (FreeGroup.of a) : SG M u))) = ⊤ := by
  let C := Subgroup.closure (insert (j u v) (Set.range fun a => (k u (FreeGroup.of a) : SG M u)))
  have hj : j u v ∈ C := Subgroup.subset_closure (Set.mem_insert _ _)
  have hk (q : FreeGroup A) : (k u q : SG M u) ∈ C := by
    have hC : Subgroup.closure (Set.range (FreeGroup.of : A → FreeGroup A)) ≤ C.comap inr := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨a,rfl⟩
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨a,rfl⟩)
    apply hC
    rw [FreeGroup.closure_range_of]
    trivial
  let B : Subring R := {
    carrier := {r | ∀ x : M, j u x ∈ C → j u (r • x) ∈ C}
    one_mem' := by intro x hx; simpa using hx
    zero_mem' := by simp
    add_mem' := fun {r s} hr hs x hx => by
      change j u ((r+s) • x) ∈ C; rw [add_smul, j_add]; exact C.mul_mem (hr x hx) (hs x hx)
    neg_mem' := fun {r} hr x hx => by
      change j u ((-r) • x) ∈ C; rw [neg_smul, j_neg]; exact C.inv_mem (hr x hx)
    mul_mem' := fun {r s} hr hs x hx => by
      change j u ((r*s) • x) ∈ C; rw [mul_smul]; exact hr _ (hs x hx) }
  have hB : (⊤ : Subring R) ≤ B := by
    rw [← hu]
    apply Subring.closure_le.mpr
    rintro _ ⟨q,rfl⟩ x hx
    change j u ((u q : R) • x) ∈ C
    rw [← right_k (M := M) u q, ← conj_j]
    exact C.mul_mem (C.mul_mem (hk q) hx) (C.inv_mem (hk q))
  change C = ⊤
  rw [← top_le_iff]
  intro g _
  obtain ⟨r,hr⟩ := hv g.left.toAdd
  change r • v = g.left.toAdd at hr
  rw [← inl_left_mul_inr_right g]
  apply C.mul_mem _ (hk _)
  change j u g.left.toAdd ∈ C
  rw [← hr]
  exact (hB (show r ∈ (⊤ : Subring R) by trivial)) v hj

lemma f_data [IsMulTorsionFree Q] (h2 : (1:R)+1=0)
    (f : SG M u →* SG R u) (hf : Surjective f) :
    ∃ (t : Q →* Q) (l : M →+ R), Surjective t ∧
      (∀ g : SG M u, (f g).right = t g.right) ∧
      (∀ x, f (j u x) = j u (l x)) ∧
      (Injective t → Surjective l) ∧
      ∀ q x, l ((u q : R) • x) = (u (t q) : R) * l x := by
  have hJ (x : M) : (f (j u x)).right = 1 := by
    apply pow_left_injective (by decide : (2:ℕ) ≠ 0)
    change rightHom (f (j u x)) ^ (2:ℕ) = _
    rw [← map_pow, ← map_pow, pow_two, ← j_add]
    have hz : x+x=0 := by
      calc
        x+x = ((1:R)+1) • x := by simp [add_smul]
        _ = 0 := by simp [h2]
    simp [hz]
  let t : Q →* Q := rightHom.comp (f.comp inr)
  let m : M → R := fun x => (f (j u x)).left.toAdd
  have hm (x : M) : f (j u x) = j u (m x) := (j_eq_of_right u _ (hJ x)).symm
  let l : M →+ R := {
    toFun := m
    map_zero' := by apply j_inj u; rw [← hm]; simp
    map_add' x y := by
      apply j_inj u
      rw [← hm, j_add, map_mul, hm, hm, j_add] }
  have ht (g : SG M u) : (f g).right = t g.right := by
    have hh := congrArg (fun a => rightHom (f a)) (inl_left_mul_inr_right g)
    change rightHom (f (j u g.left.toAdd * inr g.right)) = _ at hh
    rw [map_mul, map_mul] at hh
    change (f (j u g.left.toAdd)).right * t g.right = (f g).right at hh
    rw [hJ, one_mul] at hh
    exact hh.symm
  refine ⟨t,l,?_,ht,hm,?_,?_⟩
  · intro q
    obtain ⟨g,hg⟩ := hf (k u q)
    exact ⟨g.right, (ht g).symm.trans (congrArg SemidirectProduct.right hg)⟩
  · intro hti r
    obtain ⟨g,hg⟩ := hf (j u r)
    have hgr : g.right = 1 := hti (by rw [← ht, hg, right_j, map_one])
    refine ⟨g.left.toAdd, j_inj u ?_⟩
    change j u (m g.left.toAdd) = _
    rw [← hm, j_eq_of_right u g hgr, hg]
  · intro q x
    apply j_inj u
    change j u (m ((u q : R) • x)) = j u ((u (t q) : R) * m x)
    rw [← hm, ← right_k (M:=M) u q, ← conj_j, map_mul, map_mul, map_inv, hm, conj_j, ht, right_k]
    rfl

lemma extend_scalar (hu : Subring.closure (Set.range fun q => (u q : R)) = ⊤)
    (t : Q →* Q) (l : M →+ R) (hl : Surjective l)
    (h : ∀ q x, l ((u q : R) • x) = (u (t q) : R) * l x) :
    ∃ a : R →+* R, ∀ r x, l (r • x) = a r * l x := by
  let B : Subring (R × R) := {
    carrier := {y | ∀ x : M, l (y.1 • x) = y.2 * l x}
    zero_mem' := by intro x; simp
    one_mem' := by intro x; simp
    add_mem' := fun {y z} hy hz x => by
      change l ((y.1+z.1) • x) = (y.2+z.2)*l x
      rw [add_smul, map_add, hy, hz, add_mul]
    neg_mem' := fun {y} hy x => by
      change l ((-y.1) • x) = (-y.2)*l x
      rw [neg_smul, map_neg, hy, neg_mul]
    mul_mem' := fun {y z} hy hz x => by
      change l ((y.1*z.1) • x) = (y.2*z.2)*l x
      rw [mul_smul, hy, hz, mul_assoc] }
  let f1 : B →+* R := (RingHom.fst R R).comp B.subtype
  let f2 : B →+* R := (RingHom.snd R R).comp B.subtype
  have h1 : Surjective f1 := by
    have hh : (⊤ : Subring R) ≤ f1.range := by
      rw [← hu]
      apply Subring.closure_le.mpr
      rintro _ ⟨q,rfl⟩
      exact ⟨⟨((u q : R),(u (t q) : R)),h q⟩,rfl⟩
    intro r
    exact hh (show r ∈ (⊤ : Subring R) by trivial)
  have h2 : Injective f1 := by
    rintro ⟨⟨r,s⟩,hr⟩ ⟨⟨r',s'⟩,hr'⟩ he
    change r=r' at he
    subst r'
    obtain ⟨x,hx⟩ := hl 1
    have hL : l (r • x) = s := by have h := hr x; change _ = s*l x at h; simpa [hx] using h
    have hR : l (r • x) = s' := by have h := hr' x; change _ = s'*l x at h; simpa [hx] using h
    apply Subtype.ext
    exact congrArg (Prod.mk r) (hL.symm.trans hR)
  classical
  let e := RingEquiv.ofBijective f1 ⟨h2,h1⟩
  refine ⟨f2.comp e.symm.toRingHom, ?_⟩
  intro r x
  have he : (e.symm r).val.1 = r := e.apply_symm_apply r
  have hh := (e.symm r).property x
  change l ((e.symm r).val.1 • x) = _ at hh
  rw [he] at hh
  exact hh

end

section
variable {R M A : Type} [Ring R] [AddCommGroup M] [Module R M]
variable {u : FreeGroup A →* Rˣ}

lemma cyc_of_lift (f : SG M u →* SG R u) (t : FreeGroup A →* FreeGroup A)
    (ht : ∀ g : SG M u, (f g).right = t g.right) (hti : Injective t)
    (B : Set (SG M u)) (hB : Subgroup.closure B = ⊤)
    (hbij : Set.BijOn f B (insert (j u (1:R)) (Set.range fun a => k u (FreeGroup.of a)))) :
    ∃ v : M, f (j u v) = j u (1:R) ∧ Surjective (fun r : R => r • v) := by
  classical
  obtain ⟨b,hb,hfb⟩ := hbij.surjOn (Set.mem_insert _ _)
  have hb1 : b.right = 1 := hti (by rw [← ht,hfb,right_j,map_one])
  let v : M := b.left.toAdd
  have hbv : j u v = b := j_eq_of_right u b hb1
  have hex (a : A) : ∃ g ∈ B, f g = k u (FreeGroup.of a) :=
    hbij.surjOn (Set.mem_insert_of_mem _ ⟨a,rfl⟩)
  choose g hg hfg using hex
  let Y := FreeGroup.lift g
  let s := rightHom.comp Y
  have hs : t.comp s = MonoidHom.id _ := by
    ext a
    change t ((Y (FreeGroup.of a)).right) = FreeGroup.of a
    rw [← ht, show Y (FreeGroup.of a) = g a from FreeGroup.lift_apply_of, hfg, right_k]
  have hs1 : ∀ a, t (s a) = a := fun a => DFunLike.congr_fun hs a
  let F0 : Multiplicative R →* SG M u := {
    toFun := fun r => j u (r.toAdd • v)
    map_one' := by change j u ((0:R) • v) = 1; simp
    map_mul' := fun r s => by
      change j u ((r.toAdd+s.toAdd) • v) = j u (r.toAdd • v) * j u (s.toAdd • v)
      rw [add_smul,j_add] }
  let F : SG R (u.comp s) →* SG M u := SemidirectProduct.lift F0 Y (by
    intro q
    apply MonoidHom.ext
    intro r
    change j u (((u (s q) : R) * r.toAdd) • v) = Y q * j u (r.toAdd • v) * (Y q)⁻¹
    rw [mul_smul,conj_j]
    rfl)
  have hF : ∀ a, (F a).right = s a.right := by
    rintro ⟨r,q⟩
    change rightHom (j u (r.toAdd • v) * Y q) = _
    rw [map_mul]
    change (j u (r.toAdd • v)).right * (Y q).right = (Y q).right
    rw [right_j, one_mul]
  have hc : Subgroup.closure B ≤ F.range := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases hbij.mapsTo hx with h | h
    · have hxb : x = b := hbij.injOn hx hb (h.trans hfb.symm)
      refine ⟨inl (Multiplicative.ofAdd (1:R)), ?_⟩
      rw [show F (inl (Multiplicative.ofAdd (1:R))) = F0 (Multiplicative.ofAdd (1:R)) from lift_inl _ _ _ _]
      change j u ((1:R) • v) = x
      rw [one_smul,hbv,hxb]
    · obtain ⟨i,hi⟩ := h
      have hxg : x = g i := hbij.injOn hx (hg i) (hi.symm.trans (hfg i).symm)
      refine ⟨inr (FreeGroup.of i), ?_⟩
      rw [show F (inr (FreeGroup.of i)) = Y (FreeGroup.of i) from lift_inr _ _ _ _, hxg]
      exact FreeGroup.lift_apply_of
  refine ⟨v,by rw [hbv,hfb], ?_⟩
  intro x
  obtain ⟨g,hg⟩ : j u x ∈ F.range := hc (by rw [hB]; trivial)
  have hr : g.right = 1 := by
    have he := hF g
    rw [hg,right_j] at he
    rw [← hs1 g.right, ← he, map_one]
  refine ⟨g.left.toAdd, j_inj u ?_⟩
  change j u (g.left.toAdd • v) = j u x
  have hgg := j_eq_of_right (u.comp s) g hr
  rw [← hgg] at hg
  exact (show F (j (u.comp s) g.left.toAdd) = j u (g.left.toAdd • v) from lift_inl _ _ _ _).symm.trans hg

end
end OMA.M237908

open OMA.M237908 in
theorem OMA.solution : type_of% @OMA.S_mo_237908.main := by
  classical
  obtain ⟨R,iR,hn,h2,hs,u,p,q,hu,hpq⟩ := ringData
  let M := MM q
  have hv : Function.Surjective (fun r : R => r • (splitR q 1)) := by
    intro x
    obtain ⟨r,hr⟩ := splitR_surj p q hpq x
    refine ⟨r, ?_⟩
    change r • splitR q 1 = x
    rw [← map_smul]
    simpa using hr
  have h1 : Function.Surjective (fun r : R => r • (1:R)) := fun x => ⟨x,mul_one x⟩
  have gG := gen_cyc hu hv
  have gH := gen_cyc hu h1
  have fgG : Group.FG (SG M u) := Group.fg_iff.mpr ⟨_,gG,(Set.finite_range _).insert _⟩
  have fgH : Group.FG (SG R u) := Group.fg_iff.mpr ⟨_,gH,(Set.finite_range _).insert _⟩
  obtain ⟨f,hf⟩ := sg_map u (LinearMap.fst R R (R ⧸ tailIdeal q)) (fun x => ⟨(x,0),rfl⟩)
  obtain ⟨g,hg⟩ := sg_map u (splitR q) (splitR_surj p q hpq)
  refine ⟨SG M u, SG R u, inferInstance, inferInstance, fgG, fgH, f,g,hf,hg,?_⟩
  rintro ⟨F,G,hFG⟩
  obtain ⟨_, B, _, hB, hbij, _⟩ := hFG _ _ gG gH
  have hF : Function.Surjective F := by
    apply MonoidHom.range_eq_top.mp
    rw [← top_le_iff, ← gH]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨y,_,h⟩ := hbij.surjOn hx
    exact ⟨y,h⟩
  obtain ⟨t,l,hts,ht,hl,hls,h⟩ := f_data u h2 F hF
  have hti := free_hopf t hts
  obtain ⟨a,ha⟩ := extend_scalar u hu t l (hls hti) h
  obtain ⟨v,hv1,hvs⟩ := cyc_of_lift F t ht hti B hB hbij
  have hvl : l v = 1 := j_inj u ((hl v).symm.trans hv1)
  refine nonfree p q hpq hn v hvs ?_
  intro r s hrs
  apply hs a
  change r • v = s • v at hrs
  have he := congrArg l hrs
  simpa [ha, hvl] using he
