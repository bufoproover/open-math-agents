import OMAStatements.S_mo_347062
open CategoryTheory
open scoped BigOperators
namespace Work347062
universe u v w
abbrev I := Fin 27
abbrev V := Fin 7
abbrev D := Fin 10

-- Vertices, arrows, and surviving length-two paths, in that order.
def pairs (j : Fin 5) : Fin 2 → Fin 4 := ![![0, 1], ![0, 2], ![0, 3], ![1, 2], ![1, 3]] j

def source (i : I) : Nat :=
  if i.val < 7 then i.val else if i.val < 11 then i.val - 6 else
  if i.val < 16 then 0 else if i.val = 16 then 5 else
  (pairs (⟨(i.val - 17) / 2, by omega⟩ : Fin 5) ⟨(i.val - 17) % 2, by omega⟩).val + 1

def target (i : I) : Nat :=
  if i.val < 7 then i.val else if i.val < 11 then 0 else
  if i.val < 16 then i.val - 10 else if i.val = 16 then 6 else (i.val - 17) / 2 + 1

def tab (i j : I) : Option I :=
  if source i ≠ target j then none else
  if i.val < 7 then some j else if j.val < 7 then some i else
  if hi : 11 ≤ i.val ∧ i.val < 16 then
    if 7 ≤ j.val ∧ j.val < 11 then
      let t : Fin 5 := ⟨i.val - 11, by omega⟩
      if (pairs t 0).val + 7 = j.val then some ⟨17 + 2*t.val, by omega⟩ else
      if (pairs t 1).val + 7 = j.val then some ⟨18 + 2*t.val, by omega⟩ else none
    else none
  else none

def diag (v : V) : I := ⟨v, by omega⟩
def ar (i : D) : I := ⟨i.val+7, by omega⟩
def wi (i : D) : I := if i = 9 then 6 else ar i

def orig (j : I) : Option D :=
  if h : j.val < 7 then none else if h' : j.val < 17 then some ⟨j.val - 7, by omega⟩ else
  some ⟨(pairs (⟨(j.val - 17) / 2, by omega⟩ : Fin 5) ⟨(j.val - 17) % 2, by omega⟩).val, by omega⟩

def mv (i : D) (j : I) : Option I := if orig j = some i then some (if i = 9 then 6 else j) else none

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma tabs :
    (∀ i j k : I, (tab i j).bind (tab · k) = (tab j k).bind (tab i)) ∧
    (∀ (i j : I) (v : V), tab i j = some (diag v) ↔ i = diag v ∧ j = diag v) ∧
    (∀ i j k : I, 7 ≤ i.val → 7 ≤ j.val → 7 ≤ k.val → (tab i j).bind (tab · k) = none) ∧
    (∀ i j k : I, (tab i j).isSome → tab i k = tab i j → k = j) ∧
    (∀ i j k : I, (tab j i).isSome → tab k i = tab j i → k = j) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma dualTabs :
    (∀ (i : D) (k j : I), 7 ≤ j.val → (tab k j).bind (mv i) = (mv i j).bind (tab k)) ∧
    (∀ i j : D, mv i (ar j) = if i = j then some (wi j) else none) ∧
    (∀ j : I, 7 ≤ j.val → ∃ (i : D) (k : I), tab k (ar i) = some j) ∧
    (∀ (i : D) (j : I), (∃ k : I, tab (wi i) k = some j) ∨
      ∃ k : I, tab k (ar i) = none ∧ (tab k j).isSome) ∧
    (∀ (i : D) (j : I), (∃ k : I, tab k (wi i) = some j) ∨
      ∃ k : I, tab (wi i) k = none ∧ (tab j k).isSome) := by decide

lemma left_id (i : I) : ∃ v : V, ∀ w : V, tab (diag w) i = if w = v then some i else none := by
  revert i; decide
lemma right_id (i : I) : ∃ v : V, ∀ w : V, tab i (diag w) = if w = v then some i else none := by
  revert i; decide

def A (K : Type u) : Type u := I → K

def A.get {K : Type u} (x : A K) (i : I) : K := (show I → K from x) i
lemma aext (K : Type u) (x y : A K) (h : ∀ i, x.get i = y.get i) : x = y := funext h

section
variable (K : Type u) [Field K]
instance aAdd : AddCommGroup (A K) := inferInstanceAs (AddCommGroup (I → K))
instance aMod : Module K (A K) := inferInstanceAs (Module K (I → K))
instance [Finite K] : Finite (A K) := Finite.of_injective (fun x : A K => (show I → K from x)) (fun _ _ h => h)

def vec (i : I) : A K := Pi.single i 1
@[simp] lemma vec_at (i j : I) : (vec K i).get j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j; simp [vec, A.get]
  · simp [vec, A.get, h, Ne.symm h]
@[simp] lemma zero_at (i : I) : (0 : A K).get i = 0 := rfl

def cf (i : I) : A K →ₗ[K] K := LinearMap.proj i
@[simp] lemma cf_apply (i : I) (x : A K) : cf K i x = x.get i := rfl

def lift {W : Type*} [AddCommMonoid W] [Module K W] (f : I → W) : A K →ₗ[K] W :=
  ∑ i, (cf K i).smulRight (f i)
lemma lift_apply {W : Type*} [AddCommMonoid W] [Module K W] (f : I → W) (x : A K) :
    lift K f x = ∑ i, x.get i • f i := by simp [lift]
@[simp] lemma lift_vec {W : Type*} [AddCommMonoid W] [Module K W] (f : I → W) (i : I) :
    lift K f (vec K i) = f i := by simp [lift_apply, ite_smul]
lemma sum_single {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid W] (i : ι) (f : ι → W) :
    (∑ j : ι, if j = i then f j else 0) = f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; exact if_neg h
  · simp
lemma expand (x : A K) : ∑ i, x.get i • vec K i = x := by
  apply aext
  intro i
  show cf K i (∑ j, x.get j • vec K j) = cf K i x
  simp only [map_sum, map_smul, cf_apply, vec_at, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact sum_single i _
lemma support_ext {W : Type*} [AddCommMonoid W] [Module K W] {f g : A K →ₗ[K] W} {x : A K}
    (h : ∀ i, x.get i ≠ 0 → f (vec K i) = g (vec K i)) : f x = g x := by
  conv_lhs => rw [← expand K x, map_sum]
  conv_rhs => rw [← expand K x, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x.get i = 0 <;> simp [map_smul, hi, h]
lemma map_ext {W : Type*} [AddCommMonoid W] [Module K W] {f g : A K →ₗ[K] W}
    (h : ∀ i, f (vec K i) = g (vec K i)) : f = g := by
  apply LinearMap.ext
  intro x
  exact support_ext K (fun i _ => h i)

def ov (o : Option I) : A K := o.elim 0 (vec K)
@[simp] lemma ov_none : ov K none = 0 := rfl
@[simp] lemma ov_some (i : I) : ov K (some i) = vec K i := rfl
lemma ov_ite (p : Prop) [Decidable p] (a b : Option I) : ov K (if p then a else b) = if p then ov K a else ov K b := by split <;> rfl

def mm : A K →ₗ[K] A K →ₗ[K] A K := lift K fun i => lift K fun j => ov K (tab i j)
@[simp] lemma mm_vec (i j : I) : mm K (vec K i) (vec K j) = ov K (tab i j) := by simp [mm]

set_option maxRecDepth 3000 in
lemma mm_assoc (x y z : A K) : mm K (mm K x y) z = mm K x (mm K y z) := by
  have h (i j k : I) : mm K (mm K (vec K i) (vec K j)) (vec K k) = mm K (vec K i) (mm K (vec K j) (vec K k)) := by
    simp only [mm_vec]
    have hl : mm K (ov K (tab i j)) (vec K k) = ov K ((tab i j).bind (tab · k)) := by
      cases tab i j <;> simp
    have hr : mm K (vec K i) (ov K (tab j k)) = ov K ((tab j k).bind (tab i)) := by
      cases tab j k <;> simp
    rw [hl, hr, tabs.1]
  have h₁ (j k : I) : ((mm K).flip (vec K k)).comp ((mm K).flip (vec K j)) = (mm K).flip (mm K (vec K j) (vec K k)) :=
    map_ext K (fun i => h i j k)
  have h₂ (x : A K) (k : I) : ((mm K).flip (vec K k)).comp (mm K x) = (mm K x).comp ((mm K).flip (vec K k)) :=
    map_ext K (fun j => LinearMap.congr_fun (h₁ j k) x)
  have h₃ : mm K (mm K x y) = (mm K x).comp (mm K y) :=
    map_ext K (fun k => LinearMap.congr_fun (h₂ x k) y)
  exact LinearMap.congr_fun h₃ z

def un : A K := ∑ v : V, vec K (diag v)
lemma di_inj : Function.Injective diag := fun _ _ h => Fin.ext (congrArg (fun j : I => j.val) h)
lemma un_at (v : V) : (un K).get (diag v) = 1 := by
  change cf K (diag v) (∑ w : V, vec K (diag w)) = 1
  simp only [map_sum, cf_apply, vec_at, di_inj.eq_iff]
  simp
lemma mm_one (x : A K) : mm K x (un K) = x := by
  have he : (mm K).flip (un K) = LinearMap.id := by
    apply map_ext
    intro i
    obtain ⟨v, hv⟩ := right_id i
    change mm K (vec K i) (un K) = vec K i
    simp [un, hv, ov_ite]
  exact LinearMap.congr_fun he x
lemma one_mm (x : A K) : mm K (un K) x = x := by
  have he : mm K (un K) = LinearMap.id := by
    apply map_ext
    intro i
    obtain ⟨v, hv⟩ := left_id i
    change mm K (un K) (vec K i) = vec K i
    simp [un, LinearMap.sum_apply, hv, ov_ite]
  exact LinearMap.congr_fun he x

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
instance aRing : Ring (A K) where
  __ := aAdd K
  mul x y := mm K x y
  one := un K
  mul_assoc := mm_assoc K
  one_mul := one_mm K
  mul_one := mm_one K
  left_distrib x := (mm K x).map_add
  right_distrib x y z := ((mm K).flip z).map_add x y
  zero_mul x := ((mm K).flip x).map_zero
  mul_zero x := (mm K x).map_zero

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
instance aAlg : Algebra K (A K) :=
  @Algebra.ofModule K (A K) (inferInstanceAs (CommSemiring K)) (aRing K).toSemiring (aMod K)
    (fun r x y => ((mm K).flip y).map_smul r x) (fun r x y => (mm K x).map_smul r y)
@[simp] lemma vec_mul (i j : I) : vec K i * vec K j = ov K (tab i j) := mm_vec K i j

lemma left_map (i : I) : mm K (vec K i) = lift K (fun k => ov K (tab i k)) := lift_vec K _ _
lemma right_map (i : I) : (mm K).flip (vec K i) = lift K (fun k => ov K (tab k i)) := by
  apply map_ext
  intro k
  simp

lemma ov_at (o : Option I) (k : I) : (ov K o).get k = if o = some k then 1 else 0 := by
  cases o <;> simp

lemma path_cf (t : I → Option I) (x : A K) (o : I) :
    (lift K (ov K ∘ t) x).get o = ∑ k, if t k = some o then x.get k else 0 := by
  change cf K o (lift K (ov K ∘ t) x) = _
  rw [lift_apply, map_sum]
  simp [ov_at, mul_ite]

lemma path_pick (t : I → Option I) (inj : ∀ j k, (t j).isSome → t k = t j → k = j)
    (x : A K) {j o : I} (h : t j = some o) : (lift K (ov K ∘ t) x).get o = x.get j := by
  rw [path_cf, Finset.sum_eq_single j]
  · simp [h]
  · intro k _ hk
    have hn : t k ≠ some o := fun he => hk (inj j k (by simp [h]) (he.trans h.symm))
    simp [hn]
  · simp

lemma path_preimage (t : I → Option I) (inj : ∀ j k, (t j).isSome → t k = t j → k = j)
    (x : A K) (hx : ∀ o, x.get o ≠ 0 → ∃ j, t j = some o) : ∃ y : A K, lift K (ov K ∘ t) y = x := by
  let y : A K := fun j => (t j).elim 0 x.get
  refine ⟨y, aext K _ _ (fun o => ?_)⟩
  by_cases he : ∃ j, t j = some o
  · obtain ⟨j, hj⟩ := he
    rw [path_pick K t inj _ hj]
    change (t j).elim 0 x.get = x.get o
    rw [hj]
    rfl
  · rw [path_cf, Finset.sum_eq_zero]
    · by_contra hn; exact he (hx o (Ne.symm hn))
    · intro j _; exact if_neg (fun h => he ⟨j, h⟩)

lemma diag_mul (v : V) (x y : A K) : (x * y).get (diag v) = x.get (diag v) * y.get (diag v) := by
  have hs : (∑ j : I, if j = diag v then y.get j else 0) = y.get (diag v) := sum_single _ _
  change cf K (diag v) (mm K x y) = _
  rw [mm, lift_apply, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, map_smul, cf_apply, smul_eq_mul, ← Function.comp_def (ov K),
    path_cf, tabs.2.1, ite_and]
  simp [hs]

lemma non_diag {x : A K} (hx : ∀ v, x.get (diag v) = 0) (i : I) (hi : x.get i ≠ 0) : 7 ≤ i.val := by
  by_contra! hn
  exact hi (hx ⟨i.val, hn⟩)

lemma rad_triple (x y z : A K) (hx : ∀ v, x.get (diag v) = 0) (hy : ∀ v, y.get (diag v) = 0)
    (hz : ∀ v, z.get (diag v) = 0) : x * y * z = 0 := by
  change (mm K).flip z (mm K x y) = (0 : A K →ₗ[K] A K) x
  apply support_ext K (f := ((mm K).flip z).comp ((mm K).flip y)) (g := 0) (x := x)
  intro i hi
  apply support_ext K (f := ((mm K).flip z).comp (mm K (vec K i))) (g := 0) (x := y)
  intro j hj
  apply support_ext K (f := mm K (mm K (vec K i) (vec K j))) (g := 0) (x := z)
  intro k hk
  have he : mm K (mm K (vec K i) (vec K j)) (vec K k) = ov K ((tab i j).bind (tab · k)) := by
    rw [mm_vec]; cases tab i j <;> simp
  change mm K (mm K (vec K i) (vec K j)) (vec K k) = 0
  rw [he, tabs.2.2.1 i j k (non_diag K hx i hi) (non_diag K hy j hj) (non_diag K hz k hk), ov_none]

abbrev J := Module.jacobson (A K) (A K)
lemma rad_mem (x : A K) : x ∈ J K ↔ ∀ v : V, x.get (diag v) = 0 := by
  change x ∈ Ring.jacobson (A K) ↔ _
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  constructor
  · intro h v
    by_contra hn
    let y : A K := (-(x.get (diag v))⁻¹) • un K
    obtain ⟨z, hz⟩ := h y
    have he : (z * y * x + z - 1 : A K) = 0 := (Submodule.mem_bot (A K)).mp hz
    have hval := congrArg (cf K (diag v)) he
    rw [map_sub, map_add, map_zero] at hval
    simp only [cf_apply, diag_mul] at hval
    have hy : y.get (diag v) = -(x.get (diag v))⁻¹ := by
      change cf K (diag v) (-(x.get (diag v))⁻¹ • un K) = _
      rw [map_smul, cf_apply, un_at, smul_eq_mul, mul_one]
    rw [hy, mul_assoc, neg_mul, inv_mul_cancel₀ hn, mul_neg, mul_one, neg_add_cancel] at hval
    change 0 - (un K).get (diag v) = 0 at hval
    rw [un_at] at hval
    exact (neg_ne_zero.mpr one_ne_zero) (by simpa only [zero_sub] using hval)
  · intro h y
    have ha : ∀ v, (y*x).get (diag v) = 0 := fun v => by simp [diag_mul, h v]
    have hn : IsNilpotent (y*x) := ⟨3, by simpa only [pow_succ, pow_zero, one_mul] using rad_triple K _ _ _ ha ha ha⟩
    obtain ⟨a, ha⟩ := hn.isUnit_add_one
    refine ⟨↑a⁻¹, (Submodule.mem_bot (A K)).mpr ?_⟩
    rw [mul_assoc, ← mul_add_one, ← ha, Units.inv_mul, sub_self]

lemma v_rad (j : I) (hj : 7 ≤ j.val) : vec K j ∈ J K := by
  rw [rad_mem]
  intro v
  have hn : j ≠ diag v := by
    intro h
    have h' : j.val = v.val := congrArg (fun q : I => q.val) h
    omega
  simp [hn]

def gen (i : D) : J K := ⟨vec K (ar i), v_rad K _ (by simp [ar])⟩
def jb (j : I) : J K := if h : 7 ≤ j.val then ⟨vec K j, v_rad K j h⟩ else 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma j_ext (f g : Module.Dual (A K) (J K)) (h : ∀ i, f (gen K i) = g (gen K i)) : f = g := by
  have hb (j : I) : f (jb K j) = g (jb K j) := by
    by_cases hj : 7 ≤ j.val
    · obtain ⟨i, k, hk⟩ := dualTabs.2.2.1 j hj
      have he : jb K j = vec K k • gen K i := by
        apply Subtype.ext
        change (jb K j).val = vec K k * vec K (ar i)
        rw [jb, dif_pos hj, vec_mul, hk, ov_some]
      rw [he, map_smul, map_smul, h]
    · simp [jb, hj]
  apply LinearMap.ext
  intro x
  have hs : (∑ j : I, algebraMap K (A K) (x.val.get j) • jb K j) = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_rhs => rw [← expand K x.val]
    apply Finset.sum_congr rfl
    intro j _
    change algebraMap K (A K) (x.val.get j) * (jb K j).val = x.val.get j • vec K j
    rw [← Algebra.smul_def]
    by_cases hj : 7 ≤ j.val
    · rw [jb, dif_pos hj]
    · have hx : x.val.get j = 0 := by
        by_contra hn; exact hj (non_diag K ((rad_mem K _).mp x.property) j hn)
      simp [hx]
  rw [← hs, map_sum, map_sum]
  simp only [map_smul, hb]

def pm (i : D) : A K →ₗ[K] A K := lift K (ov K ∘ mv i)
@[simp] lemma pm_vec (i : D) (j : I) : pm K i (vec K j) = ov K (mv i j) := lift_vec K _ _

set_option maxRecDepth 3000 in
lemma pm_comm (i : D) (r y : A K) (hy : y ∈ J K) : pm K i (r*y) = r*pm K i y := by
  have h (k j : I) (hj : 7 ≤ j.val) : pm K i (vec K k * vec K j) = vec K k * pm K i (vec K j) := by
    simp only [vec_mul, pm_vec]
    have h₁ : pm K i (ov K (tab k j)) = ov K ((tab k j).bind (mv i)) := by cases tab k j <;> simp
    have h₂ : vec K k * ov K (mv i j) = ov K ((mv i j).bind (tab k)) := by cases mv i j <;> simp
    rw [h₁, h₂, dualTabs.1 i k j hj]
  apply support_ext K (f := (pm K i).comp ((mm K).flip y)) (g := (mm K).flip (pm K i y)) (x := r)
  intro k _
  apply support_ext K (f := (pm K i).comp (mm K (vec K k))) (g := (mm K (vec K k)).comp (pm K i)) (x := y)
  intro j hj
  exact h k j (non_diag K ((rad_mem K _).mp hy) j hj)

set_option maxRecDepth 4000 in
def pj (i : D) : Module.Dual (A K) (J K) where
  toFun x := pm K i x.val
  map_add' x y := (pm K i).map_add x.val y.val
  map_smul' r y := pm_comm K i r y.val y.property

set_option maxRecDepth 4000 in
lemma pj_gen (i j : D) : pj K i (gen K j) = if i = j then vec K (wi j) else 0 := by
  change pm K i (vec K (ar j)) = _
  rw [pm_vec, dualTabs.2.1, ov_ite, ov_some, ov_none]

set_option maxRecDepth 4000 in
instance smc₁ : SMulCommClass (A K) (A K)ᵐᵒᵖ (A K) := ⟨fun a b x => (mul_assoc a x (MulOpposite.unop b)).symm⟩
set_option maxRecDepth 4000 in
instance smc₂ : SMulCommClass (A K)ᵐᵒᵖ (A K) (A K) := ⟨fun b a x => mul_assoc a x (MulOpposite.unop b)⟩

set_option maxRecDepth 4000 in
lemma act_eval (r : A K) (f : Module.Dual (A K) (J K)) (x : J K) : (MulOpposite.op r • f) x = f x * r := rfl

lemma left_pick (i j o : I) (x : A K) (h : tab i j = some o) : (vec K i * x).get o = x.get j := by
  change (mm K (vec K i) x).get o = _
  rw [left_map]
  exact path_pick K (tab i) (tabs.2.2.2.1 i) x h
lemma right_pick (i j o : I) (x : A K) (h : tab j i = some o) : (x * vec K i).get o = x.get j := by
  change ((mm K).flip (vec K i) x).get o = _
  rw [right_map]
  exact path_pick K (tab · i) (tabs.2.2.2.2 i) x h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma dual_repr (f : Module.Dual (A K) (J K)) : ∃ q : D → A K, f = ∑ i, MulOpposite.op (q i) • pj K i := by
  classical
  have hg (i : D) : ∃ q : A K, vec K (wi i) * q = f (gen K i) := by
    have he : ∃ q : A K, lift K (ov K ∘ tab (wi i)) q = f (gen K i) := by
      apply path_preimage K _ (tabs.2.2.2.1 _)
      intro j hj
      rcases dualTabs.2.2.2.1 i j with he | ⟨k,hk,hn⟩
      · exact he
      · exfalso
        have hz : vec K k • gen K i = 0 := by
          apply Subtype.ext
          change vec K k * vec K (ar i) = 0
          rw [vec_mul, hk, ov_none]
        have hval : vec K k * f (gen K i) = 0 := by
          rw [← smul_eq_mul, ← map_smul, hz, map_zero]
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hn
        apply hj
        have hp := left_pick K k j o (f (gen K i)) ho
        rw [hval, zero_at] at hp
        exact hp.symm
    obtain ⟨q,hq⟩ := he
    refine ⟨q, ?_⟩
    change mm K (vec K (wi i)) q = _
    rwa [left_map]
  choose q hq using hg
  refine ⟨q, j_ext K _ _ (fun i => ?_)⟩
  rw [← hq i]
  simp only [LinearMap.sum_apply, act_eval, pj_gen, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; exact if_neg hj
  · simp

set_option maxRecDepth 4000 in
lemma pj_kill (i : D) (k : I) (hk : tab (wi i) k = none) :
    MulOpposite.op (vec K k) • pj K i = 0 := by
  apply j_ext
  intro j
  rw [act_eval, pj_gen]
  by_cases hij : i = j
  · subst j; simp [hk]
  · simp [hij]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma radical_reflexive : OMA.S_mo_347062.IsReflexiveOver (A K) (J K) := by
  unfold OMA.S_mo_347062.IsReflexiveOver
  constructor
  · intro x y h
    exact Subtype.ext (LinearMap.congr_fun h (J K).subtype)
  · intro g
    classical
    have hc (i : D) : ∃ c : A K, c * vec K (wi i) = g (pj K i) := by
      have he : ∃ c : A K, lift K (ov K ∘ (fun k => tab k (wi i))) c = g (pj K i) := by
        apply path_preimage K _ (tabs.2.2.2.2 _)
        intro j hj
        rcases dualTabs.2.2.2.2 i j with he | ⟨k,hk,hn⟩
        · exact he
        · exfalso
          have hz : g (pj K i) * vec K k = 0 := by
            change MulOpposite.op (vec K k) • g (pj K i) = 0
            rw [← map_smul, pj_kill K i k hk, map_zero]
          obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hn
          apply hj
          have hp := right_pick K k j o (g (pj K i)) ho
          rw [hz, zero_at] at hp
          exact hp.symm
      obtain ⟨c,hc⟩ := he
      refine ⟨c, ?_⟩
      change (mm K).flip (vec K (wi i)) c = _
      rwa [right_map]
    choose c hc using hc
    let m : J K := ∑ i : D, c i • gen K i
    have hm (i : D) : pj K i m = g (pj K i) := by
      rw [← hc i]
      simp only [m, map_sum, map_smul, pj_gen, smul_eq_mul, mul_ite, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; exact if_neg (Ne.symm hj)
      · simp
    refine ⟨m, ?_⟩
    apply LinearMap.ext
    intro f
    change f m = g f
    obtain ⟨q, hq⟩ := dual_repr K f
    rw [hq]
    simp only [LinearMap.sum_apply, act_eval, hm, map_sum, map_smul]
    rfl

lemma shift {R U P W : Type u} [Ring R] [AddCommGroup U] [AddCommGroup P] [AddCommGroup W]
    [Module R U] [Module R P] [Module R W]
    (f : U →ₗ[R] P) (g : P →ₗ[R] W) (he : Function.Exact f g)
    (hi : Function.Injective f) (hs : Function.Surjective g) [Module.Projective R P] (n : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of R W) (n+1) ↔
      HasProjectiveDimensionLE (ModuleCat.of R U) n := by
  let S := ShortComplex.moduleCatMk f g he.linearMap_comp_eq_zero
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S he hi hs
  have hP : Projective (ModuleCat.of R P) := inferInstance
  exact hS.hasProjectiveDimensionLT_X₃_iff n hP

def rm (x : A K) : A K →ₗ[A K] A K := LinearMap.toSpanSingleton (A K) (A K) x
def P (i : I) : Submodule (A K) (A K) := (rm K (vec K i)).range

lemma p_mem (i : I) (x : A K) : x ∈ P K i ↔ ∃ r : A K, r * vec K i = x := Iff.rfl
lemma in_p (i : I) (r : A K) : r * vec K i ∈ P K i := ⟨r, rfl⟩
lemma gen_p (i : I) : vec K i ∈ P K i := (p_mem K i _).mpr ⟨1, one_mul _⟩
lemma p_fix {i : I} (hi : tab i i = some i) (x : P K i) : x.val * vec K i = x.val := by
  obtain ⟨r, hr⟩ := (p_mem K i _).mp x.property
  rw [← hr, mul_assoc, vec_mul, hi, ov_some]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma p_projective (i : I) (hi : tab i i = some i) : Module.Projective (A K) (P K i) := by
  let s : A K →ₗ[A K] P K i := (rm K (vec K i)).rangeRestrict
  apply Module.Projective.of_split (P K i).subtype s
  apply LinearMap.ext
  intro x
  exact Subtype.ext (p_fix K hi x)

def f65 : P K 6 →ₗ[A K] P K 5 :=
  ((rm K (vec K 16)).comp (P K 6).subtype).codRestrict _ (fun x => by
    change x.val * vec K 16 ∈ P K 5
    exact (p_mem K 5 _).mpr ⟨x.val * vec K 16, by
      rw [mul_assoc, vec_mul, show tab 16 5 = some 16 by decide, ov_some]⟩)

def f5a : P K 5 →ₗ[A K] P K 15 :=
  ((rm K (vec K 15)).comp (P K 5).subtype).codRestrict _ (fun x => in_p K 15 x.val)

def fa0 : P K 15 →ₗ[A K] P K 0 :=
  (P K 15).subtype.codRestrict _ (fun x => by
    obtain ⟨r,hr⟩ := (p_mem K 15 _).mp x.property
    refine (p_mem K 0 _).mpr ⟨x.val, ?_⟩
    change x.val * vec K 0 = x.val
    rw [← hr, mul_assoc, vec_mul, show tab 15 0 = some 15 by decide, ov_some])

lemma col5 (x : A K) : x * vec K 5 = x.get 5 • vec K 5 + x.get 16 • vec K 16 := by
  have htab : ∀ j : I, tab j 5 = if j = 5 ∨ j = 16 then some j else none := by decide
  change (mm K).flip (vec K 5) x = _
  rw [right_map, lift_apply]
  have h (j : I) : x.get j • ov K (tab j 5) = (if j = 5 then x.get j • vec K 5 else 0) +
      (if j = 16 then x.get j • vec K 16 else 0) := by
    rw [htab]
    by_cases h5 : j = 5
    · subst j; simp
    · by_cases h16 : j = 16
      · subst j; simp
      · simp [h5,h16]
  simp only [h, Finset.sum_add_distrib, sum_single]

lemma col6 (x : A K) : x * vec K 6 = x.get 6 • vec K 6 := by
  have htab : ∀ j : I, tab j 6 = if j = 6 then some 6 else none := by decide
  change (mm K).flip (vec K 6) x = _
  rw [right_map, lift_apply]
  simp only [htab, ov_ite, ov_some, ov_none, smul_ite, smul_zero, sum_single]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma f5a_surj : Function.Surjective (f5a K) := by
  intro x
  obtain ⟨r,hr⟩ := (p_mem K 15 _).mp x.property
  refine ⟨⟨r * vec K 5,in_p K 5 r⟩, Subtype.ext ?_⟩
  change r * vec K 5 * vec K 15 = x.val
  rwa [mul_assoc, vec_mul, show tab 5 15 = some 15 by decide, ov_some]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma f65_inj : Function.Injective (f65 K) := by
  intro x y h
  have hxy := congrArg (fun z : P K 5 => z.val) h
  change x.val * vec K 16 = y.val * vec K 16 at hxy
  have hv : x.val.get 6 = y.val.get 6 := by
    have hx := right_pick K 16 6 16 x.val (by decide)
    have hy := right_pick K 16 6 16 y.val (by decide)
    rw [hxy] at hx
    exact hx.symm.trans hy
  apply Subtype.ext
  calc
    x.val = x.val * vec K 6 := (p_fix K (by decide) x).symm
    _ = y.val * vec K 6 := by rw [col6, col6, hv]
    _ = y.val := p_fix K (by decide) y

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma ex65 : Function.Exact (f65 K) (f5a K) := by
  intro x
  constructor
  · intro hx
    have h0 := congrArg (fun z : P K 15 => z.val) hx
    change x.val * vec K 15 = 0 at h0
    have h5 : x.val.get 5 = 0 := by
      have h := right_pick K 15 5 15 x.val (by decide)
      rw [h0, zero_at] at h
      exact h.symm
    have hh : x.val = x.val.get 16 • vec K 16 := by
      have he := (p_fix K (show tab 5 5 = some 5 by decide) x).symm
      rw [col5, h5, zero_smul, zero_add] at he
      exact he
    let y : A K := x.val.get 16 • vec K 6
    have hy : y ∈ P K 6 := by
      have h := (P K 6).smul_mem (algebraMap K (A K) (x.val.get 16)) (gen_p K 6)
      change algebraMap K (A K) (x.val.get 16) * vec K 6 ∈ P K 6 at h
      rwa [← Algebra.smul_def] at h
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    change y * vec K 16 = x.val
    conv_rhs => rw [hh]
    change (mm K).flip (vec K 16) (x.val.get 16 • vec K 6) = _
    rw [map_smul]
    change x.val.get 16 • (vec K 6 * vec K 16) = _
    rw [vec_mul, show tab 6 16 = some 16 by decide, ov_some]
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    change y.val * vec K 16 * vec K 15 = 0
    rw [mul_assoc, vec_mul, show tab 16 15 = none by decide, ov_none, mul_zero]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma pa_nonproj : ¬ Module.Projective (A K) (P K 15) := by
  intro h
  obtain ⟨s,hs⟩ := Module.projective_lifting_property (f5a K) (LinearMap.id : P K 15 →ₗ[A K] P K 15) (f5a_surj K)
  let a : P K 15 := ⟨vec K 15,gen_p K 15⟩
  have he := congrArg (fun z : P K 15 => z.val) (LinearMap.congr_fun hs a)
  change (s a).val * vec K 15 = vec K 15 at he
  have hv : (s a).val.get 5 = 1 := by
    have h' := right_pick K 15 5 15 (s a).val (by decide)
    rw [he] at h'
    simpa only [vec_at, eq_self, if_true] using h'.symm
  have hz : vec K 16 • a = 0 := by
    apply Subtype.ext
    change vec K 16 * vec K 15 = 0
    exact (vec_mul K 16 15).trans (by rfl)
  have hm : vec K 16 • s a = 0 := by rw [← map_smul, hz, map_zero]
  have hb := congrArg (fun z : P K 5 => z.val) hm
  change vec K 16 * (s a).val = 0 at hb
  have hc := left_pick K 16 5 16 (s a).val (by decide)
  rw [hb, zero_at, hv] at hc
  exact zero_ne_one hc

abbrev M := P K 0 ⧸ (fa0 K).range
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
instance finiteM [Finite K] : Finite (M K) :=
  Finite.of_surjective ((fa0 K).range.mkQ : P K 0 → M K) (fa0 K).range.mkQ_surjective

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma witness_pd : HasProjectiveDimensionLE (ModuleCat.of (A K) (M K)) 2 ∧
    ¬ HasProjectiveDimensionLE (ModuleCat.of (A K) (M K)) 1 := by
  have hP0 : Module.Projective (A K) (P K 0) := p_projective K 0 (by decide)
  have hP5 : Module.Projective (A K) (P K 5) := p_projective K 5 (by decide)
  have hP6 : Module.Projective (A K) (P K 6) := p_projective K 6 (by decide)
  have h0 : HasProjectiveDimensionLE (ModuleCat.of (A K) (P K 6)) 0 := inferInstance
  have h1 : HasProjectiveDimensionLE (ModuleCat.of (A K) (P K 15)) 1 :=
    (shift (f65 K) (f5a K) (ex65 K) (f65_inj K) (f5a_surj K) 0).mpr h0
  have hq : Function.Exact (fa0 K) (fa0 K).range.mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  have hi : Function.Injective (fa0 K) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : P K 0 => z.val) h)
  have hs := (fa0 K).range.mkQ_surjective
  refine ⟨(shift (fa0 K) (fa0 K).range.mkQ hq hi hs 1).mpr h1, fun h => ?_⟩
  have ha : HasProjectiveDimensionLE (ModuleCat.of (A K) (P K 15)) 0 :=
    (shift (fa0 K) (fa0 K).range.mkQ hq hi hs 0).mp h
  have hpa : Projective (ModuleCat.of (A K) (P K 15)) := projective_iff_hasProjectiveDimensionLT_one.mpr ha
  exact pa_nonproj K ((IsProjective.iff_projective (P K 15)).mpr hpa)
end

abbrev F := ULift.{u} (ZMod 2)

abbrev algLift {B : Type u} [Ring B] [Algebra F.{u} B] : Algebra F.{v} B :=
  Algebra.compHom B ((ULift.ringEquiv : F.{v} ≃+* ZMod 2).trans
    (ULift.ringEquiv : F.{u} ≃+* ZMod 2).symm).toRingHom

lemma dimShrink {R X : Type u} [Ring R] [AddCommGroup X] [Module R X] [Finite R] [Finite X] (n : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of R (Shrink.{w} X)) n ↔
      HasProjectiveDimensionLE (ModuleCat.of R X) n := by
  let e : Shrink.{w} X ≃ₗ[R] X := (equivShrink.{w} X).symm.linearEquiv R
  have h : projectiveDimension (ModuleCat.of R (Shrink.{w} X)) = projectiveDimension (ModuleCat.of R X) :=
    ModuleCat.projectiveDimension_eq_of_linearEquiv (M := ModuleCat.of R (Shrink.{w} X)) (N := ModuleCat.of R X) e
  rw [← projectiveDimension_le_iff, h, projectiveDimension_le_iff]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma lift_witness :
    letI : Algebra F.{v} (A F.{u}) := algLift
    IsArtinianRing F.{v} ∧ Module.Finite F.{v} (A F.{u}) ∧
      OMA.S_mo_347062.IsReflexiveOver (A F.{u}) (J F.{u}) ∧
      Module.Finite (A F.{u}) (Shrink.{w} (M F.{u})) ∧
      (∃ n : ℕ, HasProjectiveDimensionLE (ModuleCat.of (A F.{u}) (Shrink.{w} (M F.{u}))) n) ∧
      ¬ HasProjectiveDimensionLE (ModuleCat.of (A F.{u}) (Shrink.{w} (M F.{u}))) 1 := by
  letI : Algebra F.{v} (A F.{u}) := algLift
  refine ⟨inferInstance, inferInstance, radical_reflexive _, inferInstance, ⟨2, ?_⟩, ?_⟩
  · exact (dimShrink (R := A F.{u}) (X := M F.{u}) 2).mpr (witness_pd F.{u}).1
  · exact fun h => (witness_pd F.{u}).2 ((dimShrink (R := A F.{u}) (X := M F.{u}) 1).mp h)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma assemble :
    ∃ (R : Type v) (B : Type u) (N : Type w) (rR : CommRing R) (rB : Ring B) (gN : AddCommGroup N),
      letI : CommRing R := rR
      letI : Ring B := rB
      letI : AddCommGroup N := gN
      ∃ (alg : Algebra R B) (modN : Module B N),
        letI : Algebra R B := alg
        letI : Module B N := modN
        let X := ModuleCat.of B N
        IsArtinianRing R ∧ Module.Finite R B ∧
          OMA.S_mo_347062.IsReflexiveOver B ↥(Module.jacobson B B) ∧ Module.Finite B N ∧
          (∃ n : ℕ, HasProjectiveDimensionLE X n) ∧ ¬ HasProjectiveDimensionLE X 1 := by
  refine ⟨F.{v}, A F.{u}, Shrink.{w} (M F.{u}), inferInstance, aRing F.{u},
    inferInstance, algLift, inferInstance, ?_⟩
  exact lift_witness
end Work347062

theorem OMA.solution : type_of% @OMA.S_mo_347062.main := by
  exact Work347062.assemble
