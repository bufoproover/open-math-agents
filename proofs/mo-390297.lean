import OMAStatements.S_mo_390297

namespace OMAPairs
open scoped BigOperators
open Polynomial

abbrev K := AlgebraicClosure (ZMod 2)
abbrev R (m : ℕ) := ZMod (2*m+1)
abbrev I (b a : ℕ) := Fin b ⊕ Fin a

lemma odd_cast (m : ℕ) : ((2*m+1 : ℕ) : K) = 1 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  push_cast
  simp [h2]

lemma char_exists (m : ℕ) : ∃ χ : AddChar (R m) K, χ.IsPrimitive ∧ Function.Injective χ := by
  letI : NeZero ((2*m+1 : ℕ) : K) := ⟨by rw [odd_cast]; exact one_ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (2*m+1)
  let n : ℕ+ := ⟨2*m+1, by omega⟩
  let χ := AddChar.zmodChar n hz.pow_eq_one
  have hχ : χ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root n hz
  refine ⟨χ, hχ, ?_⟩
  intro x y h
  apply ZMod.val_injective (2*m+1)
  exact hz.injOn_pow (Finset.mem_range.mpr (ZMod.val_lt x)) (Finset.mem_range.mpr (ZMod.val_lt y)) h

lemma char_sum {m : ℕ} (χ : AddChar (R m) K) (hχ : χ.IsPrimitive) (s : R m) :
    (∑ x : R m, χ (s*x)) = if s = 0 then 1 else 0 := by
  classical
  have h := AddChar.sum_mulShift s hχ
  rw [ZMod.card] at h
  by_cases hs : s = 0 <;> simpa only [AddChar.mulShift_apply, mul_comm s, hs, if_true, if_false, odd_cast, Nat.cast_zero, mul_zero, zero_mul] using h

lemma char_trace_inj {m : ℕ} {χ : AddChar (R m) K} (hχ : Function.Injective χ) {x y : R m}
    (h : χ x + χ (-x) = χ y + χ (-y)) : x = y ∨ x = -y := by
  have hprod (u : R m) : χ u * χ (-u) = 1 := by
    rw [← χ.map_add_eq_mul, add_neg_cancel, χ.map_zero_eq_one]
  have hh : (χ x - χ y) * (χ x - χ (-y)) = 0 := by
    calc
      _ = χ x * (χ x + χ (-x) - (χ y + χ (-y))) + (χ y * χ (-y) - χ x * χ (-x)) := by ring
      _ = 0 := by rw [h, hprod x, hprod y]; ring
  simpa only [mul_eq_zero, sub_eq_zero, hχ.eq_iff] using hh

lemma det_perm {F : Type*} [Field F] [CharP F 2] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F) : M.det = ∑ σ : Equiv.Perm ι, ∏ i, M (σ i) i := by
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ hσ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
  · rw [h, one_smul]
  · rw [h, Units.smul_def]
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination -h2 * (∏ i, M (σ i) i)

def ep {m : ℕ} {ι : Type*} (d x : ι → R m) (j : ι × Bool) : R m :=
  if j.2 then x j.1 else x j.1 + d j.1

noncomputable def g {m : ℕ} {ι : Type*} (χ : AddChar (R m) K) (d t : ι → R m)
    (f : ι × Bool → R m) (i : ι) (u v : ι × Bool) : K :=
  if f u + f v = t i then χ (d i * f u) else 0

lemma avg {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : AddChar (R m) K) (hχ : χ.IsPrimitive)
    (d t : ι → R m) (f : ι × Bool → R m) :
    (∑ x : ι → R m, (∏ i, χ (-(t i)*x i)) *
      (Matrix.of (fun u v : ι × Bool => χ (f u * ep d x v))).det) =
    ∑ p : Equiv.Perm (ι × Bool), ∏ i, g χ d t f i (p (i,false)) (p (i,true)) := by
  classical
  simp only [det_perm, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  let H := fun i (y : R m) => χ (d i * f (p (i,false))) * χ ((f (p (i,false))+f (p (i,true))-t i)*y)
  calc
    _ = ∑ x : ι → R m, ∏ i, H i (x i) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [Fintype.prod_bool]
      simp only [H, ep, if_true, if_false, Bool.false_eq_true, ← χ.map_add_eq_mul]
      congr 1
      ring
    _ = ∏ i, ∑ y : R m, H i y := (Fintype.prod_sum H).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [H, ← Finset.mul_sum, char_sum χ hχ, sub_eq_zero, g]
      split <;> simp

lemma inj_of_det {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : AddChar (R m) K)
    (f : ι × Bool → R m) (d x : ι → R m)
    (h : (Matrix.of (fun u v : ι × Bool => χ (f u * ep d x v))).det ≠ 0) : Function.Injective (ep d x) := by
  intro u v huv
  by_contra hne
  apply h
  apply Matrix.det_zero_of_column_eq hne
  intro j
  simp [huv]

def paired {ι : Type*} (p : Equiv.Perm (ι × Bool)) : Prop :=
  ∀ i, (p (i,false)).1 = (p (i,true)).1

def pack {ι : Type*} (σ : Equiv.Perm ι) (f : ι → Bool) : Equiv.Perm (ι × Bool) where
  toFun x := (σ x.1, if x.2 then !(f x.1) else f x.1)
  invFun x := (σ.symm x.1, if x.2 then !(f (σ.symm x.1)) else f (σ.symm x.1))
  left_inv := by rintro ⟨i,b⟩; cases b <;> cases h : f i <;> simp [h]
  right_inv := by rintro ⟨i,b⟩; cases b <;> cases h : f (σ.symm i) <;> simp [h]

@[simp] lemma pack_false {ι : Type*} (σ : Equiv.Perm ι) (f : ι → Bool) (i : ι) :
    pack σ f (i,false) = (σ i, f i) := rfl

@[simp] lemma pack_true {ι : Type*} (σ : Equiv.Perm ι) (f : ι → Bool) (i : ι) :
    pack σ f (i,true) = (σ i, !f i) := rfl

lemma pack_ex {ι : Type*} [Finite ι] (p : Equiv.Perm (ι × Bool)) (hp : paired p) :
    ∃ (σ : Equiv.Perm ι) (f : ι → Bool), pack σ f = p := by
  let s : ι → ι := fun i => (p (i,false)).1
  let f : ι → Bool := fun i => (p (i,false)).2
  have he (i : ι) : p (i,true) = (s i, !f i) := by
    refine Prod.ext (hp i).symm ?_
    have hb : (p (i,true)).2 ≠ (p (i,false)).2 := by
      intro hc
      have hd := p.injective (Prod.ext (hp i).symm hc)
      simp at hd
    change (p (i,true)).2 = !(p (i,false)).2
    cases hc : (p (i,false)).2 <;> cases hd : (p (i,true)).2 <;> simp_all
  have hs : Function.Injective s := by
    intro i j h
    by_cases hff : f i = f j
    · exact congrArg Prod.fst (p.injective (Prod.ext h hff : p (i,false) = p (j,false)))
    · have hff' : f i = !f j := by cases hh : f i <;> cases hj : f j <;> simp_all
      have hh : p (i,false) = p (j,true) := by rw [he]; exact Prod.ext h hff'
      have hh' := p.injective hh
      simp at hh'
  let σ := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hs)
  refine ⟨σ, f, ?_⟩
  apply Equiv.ext
  rintro ⟨i,b⟩
  cases b
  · rfl
  · exact (he i).symm

lemma pair_sum {F ι : Type*} [CommSemiring F] [Fintype ι] [DecidableEq ι]
    (g : ι → ι × Bool → ι × Bool → F) (h : ∀ p : Equiv.Perm (ι × Bool),
      (∀ i, g i (p (i,false)) (p (i,true)) ≠ 0) → paired p) :
    (∑ p : Equiv.Perm (ι × Bool), ∏ i, g i (p (i,false)) (p (i,true))) =
      ∑ σ : Equiv.Perm ι, ∏ i, (g i (σ i,false) (σ i,true) + g i (σ i,true) (σ i,false)) := by
  classical
  let S := Finset.univ.filter (paired (ι := ι))
  rw [← Finset.sum_subset (Finset.filter_subset (paired (ι := ι)) Finset.univ)]
  · have hh : (∑ p ∈ S, ∏ i, g i (p (i,false)) (p (i,true))) =
        ∑ w : Equiv.Perm ι × (ι → Bool), ∏ i, g i (pack w.1 w.2 (i,false)) (pack w.1 w.2 (i,true)) := by
      symm
      apply Finset.sum_bij (fun w _ => pack w.1 w.2)
      · intro w hw
        simp [S, paired]
      · rintro ⟨σ,f⟩ h₁ ⟨τ,e⟩ h₂ he
        apply Prod.ext
        · ext i
          simpa using congrArg (fun p : Equiv.Perm (ι × Bool) => (p (i,false)).1) he
        · funext i
          simpa using congrArg (fun p : Equiv.Perm (ι × Bool) => (p (i,false)).2) he
      · intro p hp
        obtain ⟨σ, f, he⟩ := pack_ex p (Finset.mem_filter.mp hp).2
        exact ⟨(σ,f), Finset.mem_univ _, he⟩
      · intros; rfl
    rw [hh, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro σ hσ
    simp only [pack_false, pack_true]
    rw [← Fintype.prod_sum (fun i (b : Bool) => g i (σ i,b) (σ i,!b))]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    exact add_comm _ _
  · intro p _ hp
    have h' : ¬ paired p := by simpa using hp
    by_contra hn
    exact h' (h p (fun i hi => hn (Finset.prod_eq_zero (Finset.mem_univ i) hi)))

def fr (b a : ℕ) : I b a × Bool → ℤ
  | (.inl i, false) => -(i.val : ℤ)
  | (.inl i, true) => i.val + 1
  | (.inr i, false) => (b+a : ℕ) - (i.val : ℤ)
  | (.inr i, true) => (i.val : ℤ) - (b+a : ℕ)

def t {b a : ℕ} : I b a → R (b+a) := Sum.elim (fun _ => 1) (fun _ => 0)
def freq {b a : ℕ} (v : I b a × Bool) : R (b+a) := (fr b a v : R (b+a))
def flip {ι : Type*} (v : ι × Bool) : ι × Bool := (v.1, !v.2)
def pos (z : ℤ) : ℤ := if z ≤ 0 then -2*z else 2*z-1

lemma adj {m : ℕ} {x y : ℤ} (hx : - (m : ℤ) ≤ x ∧ x ≤ m)
    (hy : - (m : ℤ) ≤ y ∧ y ≤ m) (hxy : x ≠ y)
    (h : (x : R m) + (y : R m) = 0 ∨ (x : R m) + (y : R m) = 1) :
    pos x + 1 = pos y ∨ pos y + 1 = pos x := by
  have hm : 1 ≤ m := by omega
  have hh : x+y = 0 ∨ x+y = 1 := by
    rcases h with h|h
    · have h' : (↑(x+y) : R m) = ↑(0 : ℤ) := by simpa using h
      have he := (ZMod.intCast_eq_intCast_iff (x+y) 0 (2*m+1)).mp h'
      change (x+y) % ((2*m+1 : ℕ) : ℤ) = 0 % ((2*m+1 : ℕ) : ℤ) at he
      push_cast at he
      have hmod : (x+y+(2*(m:ℤ)+1)) % (2*(m:ℤ)+1) = 0 := by rw [Int.add_emod, he, Int.emod_self]; simp
      by_cases hp : 0 ≤ x+y
      · rw [Int.emod_eq_of_lt hp (by omega), Int.zero_emod] at he
        exact Or.inl he
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hmod
        omega
    · have h' : (↑(x+y) : R m) = ↑(1 : ℤ) := by simpa using h
      have he := (ZMod.intCast_eq_intCast_iff (x+y) 1 (2*m+1)).mp h'
      change (x+y) % ((2*m+1 : ℕ) : ℤ) = 1 % ((2*m+1 : ℕ) : ℤ) at he
      push_cast at he
      rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega)] at he
      have hmod : (x+y+(2*(m:ℤ)+1)) % (2*(m:ℤ)+1) = 1 := by rw [Int.add_emod, he, Int.emod_self]; simp only [add_zero]; exact Int.emod_eq_of_lt (by omega) (by omega)
      by_cases hp : 0 ≤ x+y
      · rw [Int.emod_eq_of_lt hp (by omega)] at he
        exact Or.inr he
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hmod
        omega
  unfold pos
  split <;> split <;> omega

lemma fr_bounds {b a : ℕ} (v : I b a × Bool) : -((b+a : ℕ) : ℤ) ≤ fr b a v ∧ fr b a v ≤ (b+a : ℕ) := by
  rcases v with ⟨i|i, c⟩ <;> cases c <;> simp [fr] <;> omega

@[simp] lemma pos_l0 {b a : ℕ} (i : Fin b) : pos (fr b a (.inl i, false)) = 2*(i.val : ℤ) := by
  simp [fr, pos]

@[simp] lemma pos_l1 {b a : ℕ} (i : Fin b) : pos (fr b a (.inl i, true)) = 2*(i.val : ℤ)+1 := by
  have hh : ¬ (i.val : ℤ) + 1 ≤ 0 := by omega
  simp [fr, pos, hh]; omega

@[simp] lemma pos_r0 {b a : ℕ} (i : Fin a) : pos (fr b a (.inr i, false)) = 2*((b+a : ℕ) - (i.val : ℤ))-1 := by
  have hh : ¬ ((b+a : ℕ) : ℤ) - (i.val : ℤ) ≤ 0 := by omega
  simp only [fr, pos, hh, if_false]

@[simp] lemma pos_r1 {b a : ℕ} (i : Fin a) : pos (fr b a (.inr i, true)) = 2*((b+a : ℕ) - (i.val : ℤ)) := by
  have hh : (i.val : ℤ) - ((b+a : ℕ) : ℤ) ≤ 0 := by omega
  simp only [fr, pos, hh, if_true]; ring

lemma pos_inj {b a : ℕ} : Function.Injective (fun v => pos (fr b a v)) := by
  rintro ⟨i|i,c⟩ ⟨j|j,d⟩ h <;> cases c <;> cases d <;>
    simp at h <;> first
    | omega
    | have he : i = j := Fin.ext (by omega)
      rw [he]

lemma first_pairs {α : Type*} {n : ℕ} (u v : Fin n → α) (p : α → ℤ)
    (hu : ∀ i, p (u i) = 2*(i.val : ℤ)) (hv : ∀ i, p (v i) = 2*(i.val : ℤ)+1)
    (hp : Function.Injective p) (q : α → α) (hq : Function.Involutive q)
    (ha : ∀ x, p x + 1 = p (q x) ∨ p (q x) + 1 = p x) (hn : ∀ x, 0 ≤ p x) :
    ∀ i, q (u i) = v i := by
  suffices ∀ k (hk : k < n), q (u ⟨k,hk⟩) = v ⟨k,hk⟩ by exact fun i => this i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    apply hp
    have hh := ha (u ⟨0,hk⟩)
    have hn' := hn (q (u ⟨0,hk⟩))
    rw [hv]
    rw [hu] at hh
    simp only at hh ⊢
    omega
  | succ k ih =>
    intro hk
    have hh := ha (u ⟨k+1,hk⟩)
    rw [hu] at hh
    simp only at hh
    rcases hh with hh|hh
    · apply hp
      rw [hv]
      simp only
      omega
    · have hc : q (u ⟨k+1,hk⟩) = v ⟨k,by omega⟩ := by apply hp; rw [hv]; simp only; omega
      have he := hq (u ⟨k+1,hk⟩)
      have he' := hq (u ⟨k,by omega⟩)
      rw [hc] at he
      rw [ih (by omega)] at he'
      have hfinal := congrArg p (he.symm.trans he')
      rw [hu, hu] at hfinal
      simp only at hfinal
      omega

lemma paired_freq {b a : ℕ} (p : Equiv.Perm (I b a × Bool))
    (h : ∀ i, freq (p (i,false)) + freq (p (i,true)) = t i) : paired p := by
  let q := fun x => p (flip (p.symm x))
  let P := fun x => pos (fr b a x)
  have hq : Function.Involutive q := by intro x; simp [q, flip]
  have hP : Function.Injective P := pos_inj
  have hne (x : I b a × Bool) : fr b a x ≠ fr b a (q x) := by
    intro he
    have hxq : x = q x := hP (congrArg pos he)
    have he' : p (p.symm x) = p (flip (p.symm x)) := (p.apply_symm_apply x).trans hxq
    have hB := congrArg Prod.snd (p.injective he')
    cases hb : (p.symm x).2 <;> simp [flip, hb] at hB
  have ha (x : I b a × Bool) : P x + 1 = P (q x) ∨ P (q x) + 1 = P x := by
    apply adj (fr_bounds x) (fr_bounds _) (hne x)
    obtain ⟨⟨i,c⟩, rfl⟩ := p.surjective x
    cases c <;> rcases i with i|i
    · exact Or.inr (by simpa [q, flip, t, freq] using h (.inl i))
    · exact Or.inl (by simpa [q, flip, t, freq] using h (.inr i))
    · exact Or.inr (by simpa [q, flip, t, freq, add_comm] using h (.inl i))
    · exact Or.inl (by simpa [q, flip, t, freq, add_comm] using h (.inr i))
  have hbounds (x : I b a × Bool) : 0 ≤ P x ∧ P x ≤ 2*((b+a : ℕ) : ℤ) := by
    have hh := fr_bounds x
    dsimp [P, pos]
    split <;> omega
  have hL := first_pairs (fun i : Fin b => (Sum.inl i,false)) (fun i => (Sum.inl i,true)) P
    (fun i => pos_l0 i) (fun i => pos_l1 i) hP q hq ha (fun x => (hbounds x).1)
  let PR := fun x => 2*((b+a : ℕ) : ℤ) - P x
  have hR := first_pairs (fun i : Fin a => (Sum.inr i,true)) (fun i => (Sum.inr i,false)) PR
    (fun i => by change 2*((b+a : ℕ) : ℤ) - pos (fr b a (.inr i,true)) = _; rw [pos_r1]; ring)
    (fun i => by change 2*((b+a : ℕ) : ℤ) - pos (fr b a (.inr i,false)) = _; rw [pos_r0]; ring)
    (fun x y h => hP (by dsimp [PR] at h; omega)) q hq
    (fun x => by dsimp [PR]; have := ha x; omega) (fun x => by dsimp [PR]; have := (hbounds x).2; omega)
  have hf (x : I b a × Bool) : (q x).1 = x.1 := by
    obtain ⟨i|i,c⟩ := x <;> cases c
    · rw [hL]
    · have hh := hq (Sum.inl i,false); rw [hL] at hh; rw [hh]
    · have hh := hq (Sum.inr i,true); rw [hR] at hh; rw [hh]
    · rw [hR]
  intro i
  simpa [q, flip] using (hf (p (i,false))).symm

noncomputable def polys : ℕ → Polynomial K
  | 0 => 1
  | 1 => X - 1
  | j+2 => X * polys (j+1) - polys j

lemma polys_hd (j : ℕ) : (polys j).Monic ∧ (polys j).natDegree = j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _|(_|j)
    · simp [polys]
    · change Monic (X - C (1 : K)) ∧ natDegree (X - C (1 : K)) = 1
      exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
    · obtain ⟨h, hd⟩ := ih (j+1) (by omega)
      obtain ⟨h', hd'⟩ := ih j (by omega)
      have hh := (monic_X (R := K)).mul h
      have hd'' : (X * polys (j+1)).natDegree = j+2 := by
        rw [natDegree_mul monic_X.ne_zero h.ne_zero, natDegree_X, hd]; omega
      have hlt : (polys j).natDegree < (X * polys (j+1)).natDegree := by omega
      exact ⟨hh.sub_of_left (degree_lt_degree hlt), (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd''⟩

lemma eval_det {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (p : ℕ → Polynomial F)
    (hm : ∀ i, (p i).Monic) (hd : ∀ i, (p i).natDegree = i) (hi : Function.Injective x) :
    (Matrix.of (fun i j : Fin n => (p j.val).eval (x i))).det ≠ 0 := by
  let T : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => (p j.val).coeff i.val
  have hT : T.IsUpperTriangular := by
    intro i j hij
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact hij)
  have hTT : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hT]
    apply Finset.prod_eq_one
    intro i hi
    change (p i.val).coeff i.val = 1
    conv_lhs => arg 2; rw [← hd i.val]
    rw [Polynomial.coeff_natDegree]
    exact hm i.val
  have hh : (Matrix.of (fun i j : Fin n => (p j.val).eval (x i))) = Matrix.vandermonde x * T := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply]
    change (p j.val).eval (x i) = ∑ l : Fin n, (fun l : ℕ => x i ^ l * (p j.val).coeff l) l.val
    rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => x i ^ l * (p j.val).coeff l), Polynomial.eval_eq_sum_range, hd]
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show j.val+1 ≤ n by omega))]
    · simp [mul_comm]
    · intro k hk hkj
      have hlt : (p j.val).natDegree < k := by
        rw [hd]
        simp only [Finset.mem_range, not_lt] at hkj
        omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  rw [hh, Matrix.det_mul, hTT, mul_one, Matrix.det_vandermonde]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j hj =>
    sub_ne_zero.mpr (fun h => (ne_of_gt (Finset.mem_Ioi.mp hj)) (hi h))))

noncomputable def wave {m : ℕ} (χ : AddChar (R m) K) (d c : R m) (j : ℤ) : K :=
  χ (d*(c-j)) + χ (d*(c+j+1))

lemma wave_rec {m : ℕ} (χ : AddChar (R m) K) (d c : R m) (j : ℤ) :
    (χ d + χ (-d)) * wave χ d c (j+1) = wave χ d c (j+2) + wave χ d c j := by
  let A := fun x : ℤ => χ (d*(c-x))
  let B := fun x : ℤ => χ (d*(c+x+1))
  change (χ d + χ (-d)) * (A (j+1) + B (j+1)) = A (j+2) + B (j+2) + (A j + B j)
  have h1 : χ d * A (j+1) = A j := by dsimp [A]; rw [← χ.map_add_eq_mul]; congr 1; push_cast; ring
  have h2 : χ (-d) * A (j+1) = A (j+2) := by dsimp [A]; rw [← χ.map_add_eq_mul]; congr 1; push_cast; ring
  have h3 : χ d * B (j+1) = B (j+2) := by dsimp [B]; rw [← χ.map_add_eq_mul]; congr 1; push_cast; ring
  have h4 : χ (-d) * B (j+1) = B j := by dsimp [B]; rw [← χ.map_add_eq_mul]; congr 1; push_cast; ring
  simp only [add_mul, mul_add, h1, h2, h3, h4]
  ring

lemma wave_eval {m : ℕ} (χ : AddChar (R m) K) (d c : R m) (j : ℕ) :
    wave χ d c j = wave χ d c 0 * (polys j).eval (χ d + χ (-d)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _|(_|j)
    · simp [polys]
    · have h := wave_rec χ d c (-1)
      have hr : wave χ d c (-1) = wave χ d c 0 := by simp [wave, sub_eq_add_neg, add_comm]
      norm_num at h
      rw [hr] at h
      simp only [polys, eval_sub, eval_X, eval_one]
      linear_combination -h
    · have h : (χ d + χ (-d)) * wave χ d c (↑(j+1) : ℤ) = wave χ d c (↑(j+2) : ℤ) + wave χ d c j := by
        push_cast
        exact wave_rec χ d c j
      rw [ih j (by omega), ih (j+1) (by omega)] at h
      simp only [polys, eval_sub, eval_mul, eval_X]
      linear_combination -h

lemma wave_ne {m : ℕ} (χ : AddChar (R m) K) (hχ : Function.Injective χ) (d c : R m) (hd : d ≠ 0) :
    wave χ d c 0 ≠ 0 := by
  intro h
  simp only [wave, Int.cast_zero, sub_zero, add_zero] at h
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hh : χ (d*c) = χ (d*(c+1)) := by linear_combination h - h2 * χ (d*(c+1))
  have hhh := hχ hh
  exact hd (by linear_combination -hhh)

noncomputable def waveMat {m n : ℕ} (χ : AddChar (R m) K) (d : Fin n → R m) (c : R m) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => wave χ (d i) c j.val

lemma wave_det {m n : ℕ} (χ : AddChar (R m) K) (hχ : Function.Injective χ) (d : Fin n → R m) (c : R m)
    (hn : ∀ i, d i ≠ 0) (hi : ∀ i j, d i = d j ∨ d i = -d j → i = j) :
    (waveMat χ d c).det ≠ 0 := by
  let V : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => (polys j.val).eval (χ (d i) + χ (-d i))
  have hh : waveMat χ d c = Matrix.diagonal (fun i => wave χ (d i) c 0) * V := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact wave_eval χ (d i) c j.val
  rw [hh, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => wave_ne χ hχ (d i) c (hn i)))
    (eval_det _ polys (fun i => (polys_hd i).1) (fun i => (polys_hd i).2)
      (fun {i j} hij => hi i j (char_trace_inj hχ hij)))

lemma freq_sum {b a : ℕ} (j : I b a) : freq (j,false) + freq (j,true) = t j := by
  rcases j with j|j <;> simp only [freq, fr, t, Sum.elim_inl, Sum.elim_inr] <;> push_cast <;> ring

lemma g_pair {b a : ℕ} (χ : AddChar (R (b+a)) K) (d : I b a → R (b+a)) (i j : I b a) :
    g χ d t freq i (j,false) (j,true) + g χ d t freq i (j,true) (j,false) =
      if t j = t i then χ (d i * freq (j,false)) + χ (d i * freq (j,true)) else 0 := by
  unfold g
  rw [add_comm (freq (j,true)) (freq (j,false)), freq_sum]
  split <;> simp

lemma det_blocks_eq {b a : ℕ} (χ : AddChar (R (b+a)) K) (d : I b a → R (b+a)) :
    (Matrix.of fun i j : I b a => g χ d t freq i (j,false) (j,true) + g χ d t freq i (j,true) (j,false)) =
    Matrix.fromBlocks (waveMat χ (d ∘ Sum.inl) 0) 0 0 (waveMat χ (d ∘ Sum.inr) ((b+a : ℕ) : R (b+a))) := by
  classical
  have hh : (2 : R (b+a)) * ((b+a : ℕ) : R (b+a)) + 1 = 0 := by
    exact_mod_cast ZMod.natCast_self (2*(b+a)+1)
  have hr (j : Fin a) : freq (Sum.inr j,true) = ((b+a : ℕ) : R (b+a)) + (j.val : R (b+a)) + 1 := by
    simp only [freq, fr, Int.cast_sub, Int.cast_natCast]
    linear_combination -hh
  ext i j
  simp only [Matrix.of_apply, g_pair]
  rcases i with i|i <;> rcases j with j|j
  · simp [t, waveMat, wave, freq, fr]
  · have : Fact (1 < 2*(b+a)+1) := ⟨by have := i.isLt; omega⟩
    simp [t]
  · have : Fact (1 < 2*(b+a)+1) := ⟨by have := i.isLt; omega⟩
    simp [t]
  · simp only [Matrix.fromBlocks_apply₂₂, t, Sum.elim_inr, waveMat, Function.comp_apply, Matrix.of_apply, wave, hr]
    simp [freq, fr]

lemma match_exists {b a : ℕ} (d : I b a → R (b+a)) (hn : ∀ i, d i ≠ 0)
    (hl : ∀ i j : Fin b, d (.inl i) = d (.inl j) ∨ d (.inl i) = -d (.inl j) → i = j)
    (hr : ∀ i j : Fin a, d (.inr i) = d (.inr j) ∨ d (.inr i) = -d (.inr j) → i = j) :
    ∃ x : I b a → R (b+a), Function.Injective (ep d x) := by
  classical
  obtain ⟨χ, hp, hi⟩ := char_exists (b+a)
  let B : Matrix (I b a) (I b a) K := Matrix.of fun i j =>
    g χ d t freq i (j,false) (j,true) + g χ d t freq i (j,true) (j,false)
  have hB : B.det ≠ 0 := by
    change (Matrix.of _).det ≠ 0
    rw [det_blocks_eq χ d, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero (wave_det χ hi _ _ (fun i => hn (.inl i)) hl)
      (wave_det χ hi _ _ (fun i => hn (.inr i)) hr)
  have he := avg χ hp d t freq
  rw [pair_sum _ (fun p h => paired_freq p (fun i => by
    have hh := h i
    by_contra hf
    exact hh (if_neg hf)))] at he
  have he' : (∑ x : I b a → R (b+a), (∏ i, χ (-(t i)*x i)) *
      (Matrix.of (fun u v : I b a × Bool => χ (freq u * ep d x v))).det) = B.det := by
    rw [← Matrix.det_transpose B, det_perm]
    exact he
  by_contra h
  apply hB
  rw [← he']
  apply Finset.sum_eq_zero
  intro x _
  have hz : (Matrix.of (fun u v : I b a × Bool => χ (freq u * ep d x v))).det = 0 := by
    by_contra hz
    exact h ⟨x, inj_of_det χ freq d x hz⟩
  rw [hz, mul_zero]

lemma wrap {m a b : ℕ} (hab : b+a=m) (D : Finset (R m)) (e : I b a ≃ ↥D)
    (x : I b a × Bool → R m) (hx : Function.Injective x)
    (hd : ∀ i, x (i,false) - x (i,true) = (e i).val) :
    ∃ ex : (↥D × Bool) ≃ {z : R m // z ≠ 1},
      ∀ i : ↥D, (ex (i,false)).val - (ex (i,true)).val = i.val := by
  classical
  have ha : ¬ Function.Surjective x := by
    intro hs
    have h := Fintype.card_le_of_surjective x hs
    simp [ZMod.card, ← hab] at h
    omega
  obtain ⟨v, hv⟩ := not_forall.mp ha
  let y : I b a × Bool → {z : R m // z ≠ 1} := fun i =>
    ⟨x i - v + 1, fun h => hv ⟨i, by linear_combination h⟩⟩
  have hy : Function.Injective y := by
    intro i j h
    apply hx
    have h' := congrArg Subtype.val h
    change x i - v + 1 = x j - v + 1 at h'
    linear_combination h'
  have hc : Fintype.card (I b a × Bool) = Fintype.card {z : R m // z ≠ 1} := by
    simp [Fintype.card_subtype_compl, ZMod.card, hab, mul_comm]
  let ey := Equiv.ofBijective y ((Fintype.bijective_iff_injective_and_card _).2 ⟨hy,hc⟩)
  refine ⟨(Equiv.prodCongr e.symm (Equiv.refl _)).trans ey, ?_⟩
  intro i
  change (x (e.symm i,false) - v + 1) - (x (e.symm i,true) - v + 1) = i.val
  have hh := hd (e.symm i)
  rw [e.apply_symm_apply] at hh
  linear_combination hh

lemma split_d {m : ℕ} (D : Finset (R m)) (hc : D.card = m) :
    ∃ b a : ℕ, b+a=m ∧ ∃ e : I b a ≃ ↥D,
      (∀ i j : Fin b, (e (.inl i)).val = (e (.inl j)).val ∨ (e (.inl i)).val = -(e (.inl j)).val → i=j) ∧
      (∀ i j : Fin a, (e (.inr i)).val = (e (.inr j)).val ∨ (e (.inr i)).val = -(e (.inr j)).val → i=j) := by
  classical
  let P : ↥D → Prop := fun x => x.val.val ≤ (-x.val).val
  let L := {x : ↥D // P x}
  let U := {x : ↥D // ¬ P x}
  let b := Fintype.card L
  let a := Fintype.card U
  let l : Fin b ≃ L := (Fintype.equivFin L).symm
  let u : Fin a ≃ U := (Fintype.equivFin U).symm
  let e := (Equiv.sumCongr l u).trans (Equiv.sumCompl P)
  have hh : b+a=m := by
    have h := Fintype.card_congr e
    simpa [hc] using h
  refine ⟨b,a,hh,e,?_,?_⟩
  · intro i j hij
    apply l.injective
    have hi := (l i).property
    have hj := (l j).property
    change (l i).val.val.val ≤ (-(l i).val.val).val at hi
    change (l j).val.val.val ≤ (-(l j).val.val).val at hj
    change (l i).val.val = (l j).val.val ∨ (l i).val.val = -(l j).val.val at hij
    apply Subtype.ext
    apply Subtype.ext
    refine hij.elim id (fun h => ?_)
    rw [h, neg_neg] at hi
    exact ZMod.val_injective _ (by rw [h]; omega)
  · intro i j hij
    apply u.injective
    have hi := (u i).property
    have hj := (u j).property
    change ¬ (u i).val.val.val ≤ (-(u i).val.val).val at hi
    change ¬ (u j).val.val.val ≤ (-(u j).val.val).val at hj
    change (u i).val.val = (u j).val.val ∨ (u i).val.val = -(u j).val.val at hij
    apply Subtype.ext
    apply Subtype.ext
    refine hij.elim id (fun h => ?_)
    rw [h, neg_neg] at hi
    omega

end OMAPairs

theorem OMA.solution : type_of% @OMA.S_mo_390297.main := by
  classical
  intro k hk
  obtain ⟨m, hm⟩ := hk
  have hh : k = 2*m := by omega
  rw [hh]
  intro D h0 hc
  have hc' : D.card = m := by omega
  obtain ⟨b,a,hab,e,hl,hr⟩ := OMAPairs.split_d D hc'
  subst m
  let d : OMAPairs.I b a → OMAPairs.R (b+a) := fun i => (e i).val
  have hd (i : OMAPairs.I b a) : d i ≠ 0 := by
    intro he
    apply h0
    rw [← he]
    exact (e i).property
  obtain ⟨x,hx⟩ := OMAPairs.match_exists d hd hl hr
  apply OMAPairs.wrap rfl D e (OMAPairs.ep d x) hx
  intro i
  simp [OMAPairs.ep, d]
