import OMAStatements.S_mo_331567

namespace OMA.BW
open scoped commutatorElement BigOperators
open DihedralGroup LaurentPolynomial MvPolynomial
abbrev R := LaurentPolynomial (ZMod 2)
abbrev D := DihedralGroup 0
abbrev rot (i : ℤ) : D := r i
abbrev refl (i : ℤ) : D := sr i

noncomputable def mulT (i : ℤ) : R ≃+ R where
  toFun x := T i * x
  invFun x := T (-i) * x
  left_inv x := by dsimp; rw [← mul_assoc, ← T_add]; simp
  right_inv x := by dsimp; rw [← mul_assoc, ← T_add]; simp
  map_add' x y := mul_add ..

noncomputable def act : D →* MulAut (Multiplicative R) where
  toFun
    | r i => (mulT i).toMultiplicative
    | sr i => ((mulT i).trans (invert (R := ZMod 2)).toAddEquiv).toMultiplicative
  map_one' := by
    apply DFunLike.ext
    intro x
    change Multiplicative.ofAdd (T 0 * x.toAdd) = x
    simp
  map_mul' := by
    rintro (i | i) (j | j) <;> change ℤ at i j <;>
      apply DFunLike.ext <;> intro x <;> apply Multiplicative.toAdd.injective
    · change T (i+j) * x.toAdd = T i * (T j * x.toAdd)
      rw [T_add, mul_assoc]
    · change invert (T (j-i) * x.toAdd) = T i * invert (T j * x.toAdd)
      simp only [map_mul, invert_T, ← mul_assoc, ← T_add]
      rw [show -(j-i) = i + -j by omega]
    · change invert (T (i+j) * x.toAdd) = invert (T i * (T j * x.toAdd))
      rw [T_add, mul_assoc]
    · change T (j-i) * x.toAdd = invert (T i * invert (T j * x.toAdd))
      rw [map_mul, invert_T, involutive_invert, ← mul_assoc, ← T_add]
      rw [show j-i = -i+j by omega]

noncomputable abbrev G := SemidirectProduct (Multiplicative R) D act
noncomputable def lamp : Multiplicative R →* G := SemidirectProduct.inl
noncomputable def liftD : D →* G := SemidirectProduct.inr
noncomputable def pr : G →* D := SemidirectProduct.rightHom
@[simp] lemma pr_lamp (x : Multiplicative R) : pr (lamp x) = 1 := rfl
@[simp] lemma pr_lift (x : D) : pr (liftD x) = x := rfl

lemma asLamp (g : G) (h : pr g = 1) : g = lamp g.left := by
  apply SemidirectProduct.ext
  · rfl
  · exact h

lemma conj_general (g : G) (x : Multiplicative R) :
    g * lamp x * g⁻¹ = lamp (act (pr g) x) := by
  apply mul_right_cancel (b := g)
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  apply SemidirectProduct.ext
  · change g.left * act (pr g) x = act (pr g) x * act 1 g.left
    rw [map_one]
    exact mul_comm ..
  · change pr g * 1 = 1 * pr g
    simp

lemma conj_lamp (g : G) (x : R) (i : ℤ) (h : pr g = rot i) :
    g * lamp (Multiplicative.ofAdd x) * g⁻¹ = lamp (Multiplicative.ofAdd (T i * x)) := by
  rw [conj_general, h]
  rfl

lemma comm_lamp (g : G) (x : R) (i : ℤ) (h : pr g = rot i) :
    ⁅g, lamp (Multiplicative.ofAdd x)⁆ = lamp (Multiplicative.ofAdd ((T i - 1) * x)) := by
  rw [commutatorElement_def, conj_lamp g x i h, ← map_inv, ← map_mul]
  apply congrArg (fun y : R => lamp (Multiplicative.ofAdd y))
  change T i * x + -x = (T i - 1) * x
  rw [sub_mul, one_mul, sub_eq_add_neg]

lemma comm_ref (x : R) :
    ⁅liftD (refl 0), lamp (Multiplicative.ofAdd x)⁆ =
      lamp (Multiplicative.ofAdd (invert x - x)) := by
  rw [commutatorElement_def, conj_general, pr_lift, ← map_inv, ← map_mul]
  change lamp (Multiplicative.ofAdd (invert (T 0 * x) + -x)) = _
  simp [sub_eq_add_neg]

lemma D_comm (u v : D) : ∃ i : ℤ, ⁅u,v⁆ = rot i := by
  rcases u with i|i <;> rcases v with j|j <;>
    simp [commutatorElement_def] <;> exact ⟨_, rfl⟩

def isRef : D → Bool
  | r _ => false
  | sr _ => true

lemma D_step (i : ℤ) (v : D) : ⁅rot i,v⁆ = rot (if isRef v then i+i else 0) := by
  cases v with
  | r j =>
    change ℤ at j
    change rot (((i+j)+ -i)+ -j) = rot 0
    congr 1
    ring
  | sr j =>
    change ℤ at j
    change rot (j - ((j-i)+ -i)) = rot (i+i)
    congr 1
    ring

lemma rot_mul (i j : ℤ) : rot i * rot j = rot (i+j) := rfl
lemma rot_pow (i : ℤ) (b : ℕ) : rot i ^ b = rot (i*b) := by
  induction b with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero]; rfl
  | succ b ih => rw [pow_succ, ih, rot_mul]; apply congrArg rot; push_cast; ring

lemma solD : Group.IsSolvable D := by
  let f : D →* Multiplicative (ZMod 2) := {
    toFun := fun x => if isRef x then Multiplicative.ofAdd 1 else 1
    map_one' := rfl
    map_mul' := by
      rintro (i|i) (j|j) <;> try rfl
      change (0 : ZMod 2) = 1 + 1
      decide }
  let g : Multiplicative ℤ →* D := {
    toFun := fun i => rot i.toAdd
    map_one' := rfl
    map_mul' := by intros; rfl }
  apply Group.isSolvable_of_ker_le_range g f
  intro x hx
  rcases x with i|i
  · exact ⟨Multiplicative.ofAdd i, rfl⟩
  · change (1 : ZMod 2) = 0 at hx
    exact (one_ne_zero hx).elim

lemma solG : Group.IsSolvable G := by
  have := solD
  apply Group.isSolvable_of_ker_le_range lamp pr
  intro x hx
  exact ⟨x.left, (asLamp x hx).symm⟩

lemma T_ne (i j : ℤ) (h : i ≠ j) : (T i : R) ≠ T j := by
  intro e
  have e' := congrArg (fun x : R => x.coeff j) e
  change (AddMonoidAlgebra.single i (1 : ZMod 2)).coeff j =
    (AddMonoidAlgebra.single j (1 : ZMod 2)).coeff j at e'
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, h,
    if_false, if_true, zero_ne_one] at e'

lemma Tpow (i : ℤ) (a : ℕ) : (T i : R)^a = T (i * a) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, ih, ← T_add]; congr 1; push_cast; ring

abbrev P := MvPolynomial Bool (ZMod 2)
noncomputable def pol (k : ℕ) : P := ∏ j ∈ Finset.range k, (X false - X true ^ j)

noncomputable def expsFun (p : ℕ × ℕ) : Bool →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b : Bool => if b then p.2 else p.1)
@[simp] lemma expsF (p : ℕ × ℕ) (b : Bool) :
    expsFun p b = if b then p.2 else p.1 := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun c : Bool => if c then p.2 else p.1)) b

noncomputable def exps : ℕ × ℕ ↪ (Bool →₀ ℕ) := ⟨expsFun, by
  intro p q h
  change expsFun p = expsFun q at h
  have h₀ : expsFun p false = expsFun q false := congrArg (fun f : Bool →₀ ℕ => f false) h
  have h₁ : expsFun p true = expsFun q true := congrArg (fun f : Bool →₀ ℕ => f true) h
  exact Prod.ext (by simpa using h₀) (by simpa using h₁)⟩

noncomputable def grid (k : ℕ) : Finset (Bool →₀ ℕ) :=
  (Finset.range (k+1) ×ˢ Finset.range (k*k+1)).map exps

@[simp] lemma card_grid (k : ℕ) : (grid k).card = (k+1)*(k*k+1) := by simp [grid]

lemma grid_iff (k : ℕ) (d : Bool →₀ ℕ) : d ∈ grid k ↔ d false ≤ k ∧ d true ≤ k*k := by
  simp only [grid, Finset.mem_map, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    change expsFun p false ≤ k ∧ expsFun p true ≤ k*k
    simpa using hp
  · intro h
    refine ⟨(d false, d true), h, ?_⟩
    change expsFun (d false, d true) = d
    ext b
    cases b <;> simp

lemma deg_prod (b : Bool) (s : Finset ℕ) (f : ℕ → P) :
    degreeOf b (∏ j ∈ s, f j) ≤ ∑ j ∈ s, degreeOf b (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (degreeOf_mul_le ..).trans (Nat.add_le_add_left ih _)

lemma degree_sub (b : Bool) (f g : P) : degreeOf b (f-g) ≤ max (degreeOf b f) (degreeOf b g) := by
  simpa only [sub_eq_add_neg, degreeOf_neg] using degreeOf_add_le b f (-g)

lemma support_grid (k : ℕ) : (pol k).support ⊆ grid k := by
  intro d hd
  rw [grid_iff]
  constructor
  · apply (le_degreeOf_of_mem_support false hd).trans
    apply (deg_prod ..).trans
    calc
      _ ≤ ∑ j ∈ Finset.range k, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro j _
        apply (degree_sub ..).trans
        simp [degreeOf_X_pow_of_ne]
      _ = k := by simp
  · apply (le_degreeOf_of_mem_support true hd).trans
    apply (deg_prod ..).trans
    calc
      _ ≤ ∑ j ∈ Finset.range k, k := by
        apply Finset.sum_le_sum
        intro j hj
        apply (degree_sub ..).trans
        have hj' := Finset.mem_range.mp hj
        rw [← pow_one (X false : P), degreeOf_X_pow_of_ne 1 (by decide : true ≠ false)]
        simpa using Nat.le_of_lt hj'
      _ = k*k := by simp

noncomputable def C2 : ZMod 2 →+* R := LaurentPolynomial.C

lemma pol_sum (k : ℕ) (x y : R) :
    ∏ j ∈ Finset.range k, (x - y^j) =
      ∑ e ∈ grid k, C2 ((pol k).coeff e) * (x ^ e false * y ^ e true) := by
  let f : Bool → R := fun b => if b then y else x
  let E : P →+* R := eval₂Hom C2 f
  have h : E (pol k) = ∏ j ∈ Finset.range k, (x-y^j) := by
    unfold pol
    rw [map_prod]
    simp [E, f]
  rw [← h]
  change eval₂ C2 f (pol k) = _
  rw [eval₂_eq']
  simp only [Fintype.prod_bool, f, Bool.false_eq_true, if_false, if_true, mul_comm (y ^ _) (x ^ _)]
  apply Finset.sum_subset (support_grid k)
  intro e _ he
  have : (pol k).coeff e = 0 := by simpa [mem_support_iff] using he
  simp [this]

lemma binary (a : ZMod 2) : a = 0 ∨ a = 1 := by
  change Fin 2 at a
  rcases a with ⟨a, ha⟩
  have h : a = 0 ∨ a = 1 := by omega
  rcases h with h|h <;> subst a
  · exact Or.inl rfl
  · exact Or.inr rfl

abbrev Word (ι : Type*) := List (ι × Bool)
variable {ι : Type*} {H : Type*} [Group H]

def ev (a : ι → H) (w : Word ι) : H := (w.map (fun s => if s.2 then a s.1 else (a s.1)⁻¹)).prod

def xw (i : ι) : Word ι := [(i,true)]
def iw (w : Word ι) : Word ι := (w.map (fun s => (s.1,!s.2))).reverse
def cw (w v : Word ι) : Word ι := w ++ v ++ iw w ++ iw v
def pw (w : Word ι) : ℕ → Word ι
  | 0 => []
  | b+1 => w ++ pw w b
def jw (w v : Word ι) : Word ι := w ++ v ++ iw w

@[simp] lemma ev_nil (a : ι → H) : ev a [] = 1 := rfl
@[simp] lemma ev_app (a : ι → H) (w v : Word ι) : ev a (w ++ v) = ev a w * ev a v := by simp [ev]
@[simp] lemma ev_xw (a : ι → H) (i : ι) : ev a (xw i) = a i := by simp [ev, xw]
@[simp] lemma ev_iw (a : ι → H) (w : Word ι) : ev a (iw w) = (ev a w)⁻¹ := by
  induction w with
  | nil => simp [iw]
  | cons s w ih =>
    rcases s with ⟨i,b⟩
    cases b <;> simp [iw, ev] at ih ⊢ <;> rw [ih]
@[simp] lemma ev_cw (a : ι → H) (w v : Word ι) : ev a (cw w v) = ⁅ev a w,ev a v⁆ := by
  simp [cw, commutatorElement_def, mul_assoc]
@[simp] lemma ev_pw (a : ι → H) (w : Word ι) (b : ℕ) : ev a (pw w b) = ev a w ^ b := by
  induction b with
  | zero => simp [pw]
  | succ b ih => simp [pw, ih, pow_succ']
@[simp] lemma ev_jw (a : ι → H) (w v : Word ι) : ev a (jw w v) = ev a w * ev a v * (ev a w)⁻¹ := by
  simp [jw, mul_assoc]

@[simp] lemma len_xw (i : ι) : (xw i).length = 1 := rfl
@[simp] lemma len_iw (w : Word ι) : (iw w).length = w.length := by simp [iw]
@[simp] lemma len_cw (w v : Word ι) : (cw w v).length = 2*(w.length+v.length) := by simp [cw]; omega
@[simp] lemma len_pw (w : Word ι) (b : ℕ) : (pw w b).length = w.length*b := by
  induction b with
  | zero => simp [pw]
  | succ b ih => simp [pw, ih, Nat.mul_succ, Nat.add_comm]
@[simp] lemma len_jw (w v : Word ι) : (jw w v).length = 2*w.length+v.length := by simp [jw]; omega

lemma len_flat {β : Type*} (l : List β) (f : β → Word ι) (c : ℕ)
    (h : ∀ i ∈ l, (f i).length ≤ c) : (l.flatMap f).length ≤ l.length*c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h₁ := h i (by simp)
    have h₂ := ih (fun j hj => h j (by simp [hj]))
    omega

lemma ev_flat_lamp {β : Type*} (a : ι → G) (l : List β) (f : β → Word ι) (v : β → R)
    (h : ∀ b, ev a (f b) = lamp (Multiplicative.ofAdd (v b))) :
    ev a (l.flatMap f) = lamp (Multiplicative.ofAdd ((l.map v).sum)) := by
  induction l with
  | nil => exact (map_one lamp).symm
  | cons b l ih =>
    rw [List.flatMap_cons, ev_app, h, ih, ← map_mul, List.map_cons, List.sum_cons]
    rfl

noncomputable def piece (k : ℕ) (s u m : Word ι) (e : Bool →₀ ℕ) : Word ι :=
  if (pol k).coeff e = 0 then [] else jw (pw s (e false) ++ pw u (e true)) m

lemma ev_piece (a : ι → G) (k : ℕ) (s u m : Word ι) (i j : ℤ) (z : R)
    (hs : pr (ev a s) = rot i) (hu : pr (ev a u) = rot j)
    (hm : ev a m = lamp (Multiplicative.ofAdd z)) (e : Bool →₀ ℕ) :
    ev a (piece k s u m e) = lamp (Multiplicative.ofAdd
      (C2 ((pol k).coeff e) * ((T i ^ e false * T j ^ e true) * z))) := by
  rcases binary ((pol k).coeff e) with h|h
  · simp only [piece, h, if_pos rfl, ev_nil, map_zero, zero_mul]
    exact (map_one lamp).symm
  · simp only [piece, h, if_neg one_ne_zero, ev_jw, ev_pw, ev_app, hm, map_one, one_mul]
    have he : pr (ev a s ^ e false * ev a u ^ e true) = rot (i * e false + j * e true) := by
      rw [map_mul, map_pow, map_pow, hs, hu, rot_pow, rot_pow, rot_mul]
    rw [conj_lamp _ _ _ he, Tpow, Tpow, ← T_add]

noncomputable def combine (k : ℕ) (s u m : Word ι) : Word ι :=
  (grid k).toList.flatMap (piece k s u m)

lemma ev_combine (a : ι → G) (k : ℕ) (s u m : Word ι) (i j : ℤ) (z : R)
    (hs : pr (ev a s) = rot i) (hu : pr (ev a u) = rot j)
    (hm : ev a m = lamp (Multiplicative.ofAdd z)) :
    ev a (combine k s u m) = lamp (Multiplicative.ofAdd
      ((∏ b ∈ Finset.range k, (T i - (T j)^b)) * z)) := by
  unfold combine
  rw [ev_flat_lamp a _ _ _ (ev_piece a k s u m i j z hs hu hm), Finset.sum_map_toList, pol_sum]
  simp only [Finset.sum_mul, mul_assoc]

lemma pr_comm (x y : G) : pr (⁅x,y⁆) = ⁅pr x, pr y⁆ := by simp [commutatorElement_def]

abbrev i0 (k : ℕ) : Fin (k+3) := ⟨0, by omega⟩
abbrev i1 (k : ℕ) : Fin (k+3) := ⟨1, by omega⟩
abbrev i2 (k : ℕ) : Fin (k+3) := ⟨2, by omega⟩
def ix {k : ℕ} (b : Fin k) : Fin (k+3) := ⟨b.val+3, by omega⟩
def tw (k : ℕ) : Word (Fin (k+3)) := cw (xw (i0 k)) (xw (i1 k))
def sw (k : ℕ) : Word (Fin (k+3)) :=
  (List.finRange k).flatMap (fun b => cw (tw k) (xw (ix b)))
def mw (k : ℕ) : Word (Fin (k+3)) := cw (tw k) (cw (xw (i0 k)) (xw (i2 k)))
noncomputable def bigW (k : ℕ) : Word (Fin (k+3)) := combine k (sw k) (pw (tw k) 2) (mw k)

noncomputable def countR {k : ℕ} (a : Fin (k+3) → G) (l : List (Fin k)) : ℕ :=
  (l.filter (fun b => isRef (pr (a (ix b))))).length

lemma pr_swAux {k : ℕ} (a : Fin (k+3) → G) (i : ℤ) (ht : pr (ev a (tw k)) = rot i)
    (l : List (Fin k)) :
    pr (ev a (l.flatMap (fun b => cw (tw k) (xw (ix b))))) = rot ((i+i)* countR a l) := by
  induction l with
  | nil => simp only [List.flatMap_nil, ev_nil, map_one, countR, List.filter_nil, List.length_nil,
      Nat.cast_zero, mul_zero]; rfl
  | cons b l ih =>
    simp only [List.flatMap_cons, ev_app, map_mul, ev_cw, ev_xw, pr_comm, ht, D_step, ih, rot_mul]
    cases h : isRef (pr (a (ix b))) <;> simp [countR, h] <;>
      (apply congrArg rot; push_cast; ring)

lemma pr_mw {k : ℕ} (a : Fin (k+3) → G) : pr (ev a (mw k)) = 1 := by
  simp only [mw, tw, ev_cw, ev_xw, pr_comm]
  obtain ⟨i, hi⟩ := D_comm (pr (a (i0 k))) (pr (a (i1 k)))
  obtain ⟨j, hj⟩ := D_comm (pr (a (i0 k))) (pr (a (i2 k)))
  rw [hi, hj, D_step]
  rfl

lemma ev_big {k : ℕ} (a : Fin (k+3) → G) (i : ℤ) (z : R)
    (ht : pr (ev a (tw k)) = rot i) (hm : ev a (mw k) = lamp (Multiplicative.ofAdd z)) :
    ev a (bigW k) = lamp (Multiplicative.ofAdd
      ((∏ b ∈ Finset.range k, ((T (i+i) : R) ^ countR a (List.finRange k) - (T (i+i))^b)) * z)) := by
  have hu : pr (ev a (pw (tw k) 2)) = rot (i+i) := by
    rw [ev_pw, map_pow, ht, pow_two, rot_mul]
  unfold bigW sw
  rw [ev_combine a k _ _ _ _ _ _ (pr_swAux a i ht (List.finRange k)) hu hm, Tpow]

lemma kill_big {k : ℕ} (a : Fin (k+3) → G) (b : Fin (k+3)) (hb : a b = 1) :
    ev a (bigW k) = 1 := by
  obtain ⟨i, hi⟩ := D_comm (pr (a (i0 k))) (pr (a (i1 k)))
  have ht : pr (ev a (tw k)) = rot i := by simpa [tw, pr_comm] using hi
  have hsmall : b = i0 k ∨ b = i1 k ∨ b = i2 k ∨ ∃ j : Fin k, b = ix j := by
    by_cases h : b.val < 3
    · have hh : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
      rcases hh with hh|hh|hh
      · exact Or.inl (Fin.ext hh)
      · exact Or.inr (Or.inl (Fin.ext hh))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext hh)))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨b.val-3, by omega⟩, Fin.ext (by change b.val = b.val-3+3; omega)⟩))
  rcases hsmall with rfl|rfl|rfl|⟨j,rfl⟩
  · have hm : ev a (mw k) = lamp (Multiplicative.ofAdd (0 : R)) := by
      simp only [mw, tw, ev_cw, ev_xw, hb]
      simp
    rw [ev_big a i 0 ht hm, mul_zero]
    exact map_one lamp
  · have hm : ev a (mw k) = lamp (Multiplicative.ofAdd (0 : R)) := by
      simp only [mw, tw, ev_cw, ev_xw, hb]
      simp
    rw [ev_big a i 0 ht hm, mul_zero]
    exact map_one lamp
  · have hm : ev a (mw k) = lamp (Multiplicative.ofAdd (0 : R)) := by
      simp only [mw, tw, ev_cw, ev_xw, hb]
      simp
    rw [ev_big a i 0 ht hm, mul_zero]
    exact map_one lamp
  · have hm := asLamp _ (pr_mw a)
    rw [ev_big a i _ ht hm]
    have hle := List.length_filter_le (fun b : Fin k => isRef (pr (a (ix b)))) (List.finRange k)
    have hlt : countR a (List.finRange k) < k := by
      rw [List.length_finRange] at hle
      apply lt_of_le_of_ne hle
      intro he
      have hf := List.length_filter_eq_length_iff.mp (he.trans List.length_finRange.symm) j (List.mem_finRange j)
      simp [hb, isRef, ← r_zero] at hf
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _), zero_mul]
    exact map_one lamp

noncomputable def testA (k : ℕ) (b : Fin (k+3)) : G :=
  if b.val = 1 then liftD (rot 1) else if b.val = 2 then lamp (Multiplicative.ofAdd (T 1))
  else liftD (refl 0)

lemma test_ix (k : ℕ) (b : Fin k) : testA k (ix b) = liftD (refl 0) := by
  unfold testA
  rw [if_neg (by change b.val+3 ≠ 1; omega), if_neg (by change b.val+3 ≠ 2; omega)]

lemma test_t (k : ℕ) : pr (ev (testA k) (tw k)) = rot (-2) := by
  simp only [tw, ev_cw, ev_xw, pr_comm]
  change ⁅pr (liftD (refl 0)), pr (liftD (rot 1))⁆ = rot (-2)
  rw [pr_lift, pr_lift]
  rfl

lemma nontriv_big (k : ℕ) : ev (testA k) (bigW k) ≠ 1 := by
  have hm : ev (testA k) (mw k) = lamp (Multiplicative.ofAdd
      (((T (-2) : R) - 1) * (T (-1) - T 1))) := by
    simp only [mw, ev_cw, ev_xw]
    change ⁅ev (testA k) (tw k), ⁅liftD (refl 0), lamp (Multiplicative.ofAdd (T 1))⁆⁆ = _
    rw [comm_ref, invert_T, comm_lamp _ _ _ (test_t k)]
  have hc : countR (testA k) (List.finRange k) = k := by
    have hf : (List.finRange k).filter (fun b => isRef (pr (testA k (ix b)))) = List.finRange k :=
      List.filter_eq_self.mpr (fun b _ => by rw [test_ix, pr_lift]; rfl)
    unfold countR
    rw [hf, List.length_finRange]
  rw [ev_big _ (-2) _ (test_t k) hm, hc]
  intro h
  have hz := SemidirectProduct.inl_injective (h.trans (map_one lamp).symm)
  let t : R := T (-4)
  change (∏ b ∈ Finset.range k, (t^k - t^b)) *
      (((T (-2) : R) - 1) * (T (-1) - T 1)) = 0 at hz
  refine (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (mul_ne_zero ?_ ?_)) hz
  · intro b hb
    apply sub_ne_zero.mpr
    change (T (-4) : R)^k ≠ (T (-4))^b
    rw [Tpow, Tpow]
    apply T_ne
    have hb' := Finset.mem_range.mp hb
    omega
  · rw [← LaurentPolynomial.T_zero]
    exact sub_ne_zero.mpr (T_ne _ _ (by decide))
  · exact sub_ne_zero.mpr (T_ne _ _ (by decide))

lemma len_big (k : ℕ) : (bigW k).length ≤ 100 * (k+3)^5 := by
  have hs : (sw k).length ≤ k*10 := by
    unfold sw
    simpa only [List.length_finRange] using
      (len_flat (List.finRange k) (fun b => cw (tw k) (xw (ix b))) 10 (by intro b _; simp [tw]))
  unfold bigW combine
  calc
    _ ≤ (grid k).toList.length * (100*(k+3)^2) := by
      apply len_flat
      intro e he
      have ⟨he0, he1⟩ := (grid_iff k e).mp (by simpa using he)
      unfold piece
      split
      · simp
      · simp only [len_jw, List.length_append, len_pw]
        have h₀ := Nat.mul_le_mul hs he0
        have h₁ := Nat.mul_le_mul_left 8 he1
        simp [mw, tw] at *
        nlinarith
    _ ≤ (k+3)^3 * (100*(k+3)^2) := by
      simp only [Finset.length_toList, card_grid]
      apply Nat.mul_le_mul_right
      calc
        _ ≤ (k+3)*(k+3)^2 := Nat.mul_le_mul (by omega) (by nlinarith [Nat.zero_le k])
        _ = _ := by ring
    _ = _ := by ring

end OMA.BW

open OMA.BW in
open scoped commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_331567.main := by
  refine ⟨G, inferInstance, solG, 100, 5, by decide, ?_⟩
  intro n hn
  by_cases h : 3 ≤ n
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, n = k+3 := ⟨n-3, by omega⟩
    rw [hk]
    refine ⟨bigW k, len_big k, ⟨testA k, nontriv_big k⟩, ?_⟩
    rintro a ⟨b,hb⟩
    exact kill_big a b hb
  · interval_cases n
    · refine ⟨xw 0, by simp, ⟨fun _ => liftD (rot 1), ?_⟩, ?_⟩
      · intro e
        have ee := congrArg pr e
        change pr (ev (fun _ : Fin 1 => liftD (rot 1)) (xw 0)) = pr 1 at ee
        simp only [ev_xw, pr_lift, map_one] at ee
        change DihedralGroup.r (1 : ZMod 0) = DihedralGroup.r 0 at ee
        exact one_ne_zero (DihedralGroup.r.inj ee)
      · rintro a ⟨i,hi⟩
        have : i = 0 := Subsingleton.elim ..
        subst i
        change ev a (xw 0) = 1
        simpa using hi
    · let a : Fin 2 → G := fun b => if b = 0 then liftD (refl 0) else liftD (rot 1)
      refine ⟨cw (xw 0) (xw 1), by norm_num, ⟨a, ?_⟩, ?_⟩
      · change ev a (cw (xw 0) (xw 1)) ≠ 1
        intro e
        have ee := congrArg pr e
        simp only [ev_cw, ev_xw, pr_comm, map_one] at ee
        change ⁅pr (liftD (refl 0)), pr (liftD (rot 1))⁆ = 1 at ee
        rw [pr_lift, pr_lift] at ee
        have hh : (-2 : ℤ) = 0 := DihedralGroup.r.inj ee
        omega
      · rintro b ⟨j,hj⟩
        change ev b (cw (xw 0) (xw 1)) = 1
        fin_cases j
        · have hh : b 0 = 1 := hj
          simp [hh]
        · have hh : b 1 = 1 := hj
          simp [hh]
