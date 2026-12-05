import OMAStatements.S_mo_392979
open scoped Pointwise
open Matrix Polynomial
namespace OMA392979
abbrev M (F : Type*) := Matrix (Fin 2) (Fin 2) F
abbrev GL2 (F : Type*) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F
abbrev PGL2 (F : Type*) [Field F] := Matrix.ProjGenLinGroup (Fin 2) F
abbrev π {F : Type*} [Field F] : GL2 F →* PGL2 F := QuotientGroup.mk' (Subgroup.center (GL2 F))
abbrev ι {F E : Type*} [Field F] [Field E] (i : F →+* E) := (π : GL2 E →* PGL2 E).comp (GeneralLinearGroup.map i)
noncomputable abbrev H {F E : Type*} [Field F] [Field E] (i : F →+* E) := OMA.S_mo_392979.subfieldPGL i
lemma surjπ {F : Type*} [Field F] : Function.Surjective (π : GL2 F → PGL2 F) := QuotientGroup.mk'_surjective _
instance finP (F : Type*) [Field F] [Finite F] : Finite (PGL2 F) := by
  letI : Finite (GL2 F) := Finite.of_injective (fun x : GL2 F => x.val) Units.val_injective
  exact Finite.of_surjective _ surjπ

section
variable {F E : Type*} [Field F] [Field E]
def NS (A : M F) : Prop := ∀ x : F, A ≠ x • 1
lemma ns_iff (A : M F) : NS A ↔ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1 := by
  unfold NS
  constructor
  · intro h
    by_contra! hn
    obtain ⟨h1,h2,h3⟩ := hn
    apply h (A 0 0)
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.smul_apply, h1, h2, h3]
  · rintro h x rfl
    simp [Matrix.smul_apply] at h
lemma ns_map (i : F →+* E) (A : M F) : NS (A.map i) ↔ NS A := by
  rw [ns_iff, ns_iff]
  simp only [Matrix.map_apply, map_ne_zero_iff _ i.injective, i.injective.ne_iff]
lemma cc (A : M F) (x y : F) : Commute A (x • 1 + y • A) :=
  ((Commute.one_right _).smul_right x).add_right ((Commute.refl _).smul_right y)
lemma span {A B : M F} (hA : NS A) (h : Commute A B) : ∃ x y : F, B = x • 1 + y • A := by
  have hp (i j : Fin 2) := congrArg (fun X : M F => X i j) h.eq
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hp
  have finish (y : F) (h1 : B 0 1 = y * A 0 1) (h2 : B 1 0 = y * A 1 0)
      (h3 : B 1 1 - B 0 0 = y * (A 1 1 - A 0 0)) : ∃ x y : F, B = x • 1 + y • A := by
    refine ⟨B 0 0 - y * A 0 0, y, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, h1, h2] <;> linear_combination h3
  by_cases hc : A 0 1 = 0
  · by_cases hd : A 1 0 = 0
    · have he : A 1 1 - A 0 0 ≠ 0 := by
        apply sub_ne_zero.mpr
        intro e
        simpa [hc, hd, e] using (ns_iff A).mp hA
      refine finish ((B 1 1 - B 0 0) / (A 1 1 - A 0 0)) ?_ ?_ (div_mul_cancel₀ _ he).symm
      · have hz : B 0 1 * (A 1 1 - A 0 0) = 0 := by linear_combination -(hp 0 1) + (B 1 1 - B 0 0) * hc
        simpa [hc, he] using hz
      · have hz : B 1 0 * (A 1 1 - A 0 0) = 0 := by linear_combination hp 1 0 - (B 0 0 - B 1 1) * hd
        simpa [hd, he] using hz
    · refine finish (B 1 0 / A 1 0) ?_ (div_mul_cancel₀ _ hd).symm ?_
      · field_simp
        linear_combination -(hp 0 0)
      · field_simp
        linear_combination -(hp 1 0)
  · refine finish (B 0 1 / A 0 1) (div_mul_cancel₀ _ hc).symm ?_ ?_
    · field_simp
      linear_combination hp 0 0
    · field_simp
      linear_combination hp 0 1
lemma span_inj {A : M F} (h : NS A) {x y x' y' : F}
    (e : x • 1 + y • A = x' • 1 + y' • A) : x = x' ∧ y = y' := by
  have hh (i j : Fin 2) := congrArg (fun X : M F => X i j) e
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hh
  have hy : y = y' := by
    rcases (ns_iff A).mp h with h | h | h
    · simpa [h] using hh 0 1
    · simpa [h] using hh 1 0
    · have z := hh 0 0
      have z' := hh 1 1
      norm_num at z z'
      have hz : (y-y') * (A 0 0 - A 1 1) = 0 := by linear_combination z - z'
      simpa [sub_ne_zero.mpr h, sub_eq_zero] using hz
  exact ⟨by simpa [hy] using hh 0 0, hy⟩
lemma commute_transfer (i : F →+* E) {A B : M F} {D : M E}
    (hA : NS A) (hD : NS D) (hAD : Commute (A.map i) D) : Commute (B.map i) D ↔ Commute A B := by
  obtain ⟨x,y,ey⟩ := span ((ns_map i A).2 hA) hAD
  have hy : y ≠ 0 := by
    intro e
    exact hD x (by simpa [e] using ey)
  rw [ey]
  constructor
  · intro hb
    have e := hb.eq
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at e
    have hh := smul_right_injective (M E) hy (add_left_cancel e)
    have hinj : Function.Injective (Matrix.map · i : M F → M E) := fun X Y h => Matrix.ext fun a b => i.injective (congrArg (fun Z : M E => Z a b) h)
    exact hinj (by simpa only [Matrix.map_mul] using hh.symm)
  · intro h
    have hm : Commute (B.map i) (A.map i) := by
      show (B.map i) * (A.map i) = (A.map i) * (B.map i)
      simpa only [Matrix.map_mul] using congrArg (fun X : M F => X.map i) h.eq.symm
    exact ((Commute.one_right _).smul_right x).add_right (hm.smul_right y)
lemma cyclic_basis {A : M F} (h : NS A) : ∃ P : GL2 F, A * P.val = P.val * !![0, -A.det; 1, A.trace] := by
  have aux (x y : F) (hp : (!![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y] : M F).det ≠ 0) :
      ∃ P : GL2 F, A * P.val = P.val * !![0, -A.det; 1, A.trace] := by
    refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hp, ?_⟩
    change A * !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y] = _
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring
  by_cases ha : A 0 1 = 0
  · by_cases hb : A 1 0 = 0
    · have h' : A 0 0 ≠ A 1 1 := by simpa [ha,hb] using (ns_iff A).mp h
      exact aux 1 1 (by simpa [Matrix.det_fin_two, ha, hb, sub_ne_zero] using h'.symm)
    · exact aux 1 0 (by simpa [Matrix.det_fin_two] using hb)
  · exact aux 0 1 (by simpa [Matrix.det_fin_two] using ha)
lemma similar {A B : GL2 F} (ha : NS A.val) (hb : NS B.val)
    (hd : A.val.det = B.val.det) (ht : A.val.trace = B.val.trace) : ∃ u : GL2 F, u⁻¹ * A * u = B := by
  obtain ⟨P, hP⟩ := cyclic_basis ha
  obtain ⟨Q, hQ⟩ := cyclic_basis hb
  have he : P⁻¹.val * A.val * P.val = Q⁻¹.val * B.val * Q.val := by
    rw [mul_assoc, mul_assoc, hP, hQ, hd, ht, ← mul_assoc, ← mul_assoc]
    simp
  refine ⟨P * Q⁻¹, ?_⟩
  have e : P⁻¹ * A * P = Q⁻¹ * B * Q := Units.ext he
  rw [_root_.mul_inv_rev]
  calc
    Q⁻¹⁻¹ * P⁻¹ * A * (P * Q⁻¹) = (Q * (P⁻¹ * A * P)) * Q⁻¹ := by simp [mul_assoc]
    _ = B := by rw [e]; simp [← mul_assoc]
lemma scalar_eq_smul (u : F) : Matrix.scalar (Fin 2) u = u • (1 : M F) := by
  ext a b
  by_cases e : a = b <;> simp [Matrix.scalar_apply, Matrix.smul_apply, e]
lemma proj_one (u : GL2 F) : π u = 1 ↔ ¬ NS u.val := by
  change (↑u : GL2 F ⧸ Subgroup.center (GL2 F)) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  classical
  simp only [NS, not_forall, not_not, Set.mem_range, scalar_eq_smul]
  exact exists_congr fun _ => eq_comm
lemma proj_eq (u v : GL2 F) : π u = π v ↔ ∃ c : F, v.val = c • u.val := by
  constructor
  · intro e
    obtain ⟨z, hz, h⟩ := (QuotientGroup.mk'_eq_mk' _).mp e
    obtain ⟨c, hc⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hz
    refine ⟨c, ?_⟩
    have hh := congrArg Units.val h
    rw [Units.val_mul, ← hc, scalar_eq_smul, Matrix.mul_smul, mul_one] at hh
    exact hh.symm
  · rintro ⟨c, hc⟩
    have h : (u⁻¹ * v).val = c • (1 : M F) := by
      rw [Units.val_mul, hc, Matrix.mul_smul]
      simp
    have e : π (u⁻¹ * v) = 1 := (proj_one _).mpr fun H => H c h
    rw [map_mul, map_inv, inv_mul_eq_one] at e
    exact e
lemma nonzero_entry (u : GL2 F) : ∃ a b, u.val a b ≠ 0 := by
  by_contra! h
  have e : u.val = 0 := Matrix.ext h
  have h := GeneralLinearGroup.det_ne_zero u
  simp [e] at h
lemma rel_eq (i : F →+* E) (u v : GL2 F) : ι i u = ι i v ↔ π u = π v := by
  change π (GeneralLinearGroup.map i u) = π (GeneralLinearGroup.map i v) ↔ _
  rw [proj_eq, proj_eq]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a,b,hab⟩ := nonzero_entry u
    have he := congrArg (fun X : M E => X a b) hc
    change i (v.val a b) = c * i (u.val a b) at he
    have hu : i (u.val a b) ≠ 0 := (_root_.map_ne_zero i).2 hab
    have ec : c = i (v.val a b / u.val a b) := by rw [map_div₀, he, mul_div_cancel_right₀ _ hu]
    refine ⟨v.val a b / u.val a b, Matrix.ext fun x y => i.injective ?_⟩
    have he := congrArg (fun X : M E => X x y) hc
    change i (v.val x y) = c * i (u.val x y) at he
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, ← ec]
    exact he
  · rintro ⟨c,hc⟩
    refine ⟨i c, Matrix.ext ?_⟩
    intro a b
    change i (v.val a b) = i c * i (u.val a b)
    rw [hc, Matrix.smul_apply, smul_eq_mul, map_mul]
def C (A : GL2 F) : Subgroup (GL2 F) := Subgroup.centralizer ({A} : Set (GL2 F))
lemma mem_C (A u : GL2 F) : u ∈ C A ↔ Commute A.val u.val := by
  rw [C, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => congrArg Units.val h.symm, fun h => Units.ext h.eq.symm⟩
def T (i : F →+* E) (A : GL2 F) : Subgroup (PGL2 E) := (C A).map (ι i)
lemma mapdet (i : F →+* E) (A : M F) : (A.map i).det = i A.det := (RingHom.map_det i A).symm
lemma maptrace (i : F →+* E) (A : M F) : (A.map i).trace = i A.trace := by simp [Matrix.trace_fin_two]
lemma scalar_pow (z : Fˣ) : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) z) = z ^ 2 := by simp
lemma scalar_inj : Function.Injective (GeneralLinearGroup.scalar (Fin 2) : Fˣ →* GL2 F) := by
  intro x y e
  apply Units.ext
  have h := congrArg (fun a : GL2 F => a.val 0 0) e
  simpa [GeneralLinearGroup.scalar, Matrix.scalar_apply] using h
end

lemma mem_conj {G : Type*} [Group G] {g x : G} {S : Subgroup G} : x ∈ MulAut.conj g • S ↔ g⁻¹ * x * g ∈ S := by
  change x ∈ S.map (MulAut.conj g).toMonoidHom ↔ _
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hu
  · intro hx
    exact ⟨_, hx, by simp [MulAut.conj_apply, mul_assoc]⟩
lemma conj_of_mem {G : Type*} [Group G] {g : G} {S : Subgroup G} (h : g ∈ S) : MulAut.conj g • S = S := by
  ext x
  rw [mem_conj]
  constructor
  · intro hx
    have h' := S.mul_mem (S.mul_mem h hx) (S.inv_mem h)
    simpa [mul_assoc] using h'
  · exact fun hx => S.mul_mem (S.mul_mem (S.inv_mem h) hx) h
lemma normalizer_conj {G : Type*} [Group G] (S : Subgroup G) (g : G) : g ∈ Subgroup.normalizer (S : Set G) ↔ MulAut.conj g • S = S := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h
    ext x
    rw [mem_conj]
    have e := h (g⁻¹*x*g)
    simpa [mul_assoc] using e
  · intro h x
    have e := SetLike.ext_iff.mp h (g*x*g⁻¹)
    rw [mem_conj] at e
    simpa [mul_assoc] using e
section
variable {k K : Type*} [Field k] [Field K] [Finite k] (i : k →+* K)
noncomputable def frob : K →+* K :=
  letI := Fintype.ofFinite k
  letI := i.toAlgebra
  (FiniteField.frobeniusAlgHom k K).toRingHom
lemma frob_apply (x : K) : frob i x = x ^ Nat.card k := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  rfl
lemma frob_fix (x : k) : frob i (i x) = i x := by
  let := Fintype.ofFinite k
  rw [frob_apply, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
lemma frob_iter (n : ℕ) (x : K) : (frob i)^[n] x = x ^ (Nat.card k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', frob_apply, ih, ← pow_mul, pow_succ]
lemma frob_fixed (x : K) : frob i x = x ↔ x ∈ Set.range i := by
  classical
  let := Fintype.ofFinite k
  let q := Nat.card k
  have q1 : 1 < q := Finite.one_lt_card
  let p : K[X] := X ^ q - X
  have hpq : p.natDegree = q := by
    have hX : (X ^ q : K[X]).natDegree = q := by simp
    apply (natDegree_sub_eq_left_of_natDegree_lt ?_).trans hX
    simpa [hX] using q1
  have hp : p ≠ 0 := by
    intro e
    simp [e] at hpq
    omega
  let s : Finset K := Finset.univ.map ⟨i, i.injective⟩
  have ev (z : K) : eval z p = frob i z - z := by
    rw [frob_apply]
    simp only [p, q, eval_sub, eval_pow, eval_X]
  have hs : ∀ z ∈ s, eval z p = 0 := by
    intro z hz
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hz
    change eval (i b) p = 0
    rw [ev, frob_fix, sub_self]
  have hcard : p.natDegree ≤ s.card := by
    rw [hpq, Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hr := roots_eq_of_natDegree_le_card_of_ne_zero hs hcard hp
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => hy ▸ frob_fix i y⟩
  have hm : x ∈ p.roots := (mem_roots hp).mpr (by change eval x p = 0; rw [ev,hx,sub_self])
  rw [hr] at hm
  obtain ⟨y, -, hy⟩ := Finset.mem_map.mp (Finset.mem_val.mp hm)
  exact ⟨y, hy⟩
noncomputable abbrev fg : GL2 K →* GL2 K := GeneralLinearGroup.map (frob i)
lemma fg_fixed (g : GL2 K) : fg i g = g ↔ g ∈ Set.range (GeneralLinearGroup.map i) := by
  constructor
  · intro h
    have he (r c : Fin 2) : frob i (g.val r c) = g.val r c := congrArg (fun G : GL2 K => G.val r c) h
    choose A hA using fun r c => (frob_fixed i (g.val r c)).mp (he r c)
    let B : M k := A
    have hmat : B.map i = g.val := Matrix.ext hA
    have hdet : B.det ≠ 0 := by
      intro hz
      apply GeneralLinearGroup.det_ne_zero g
      rw [← hmat, mapdet, hz, map_zero]
    exact ⟨GeneralLinearGroup.mkOfDetNeZero B hdet, Units.ext hmat⟩
  · rintro ⟨u,rfl⟩
    exact Units.ext (Matrix.ext fun r c => frob_fix i (u.val r c))
lemma fg_iter [Finite K] {a : ℕ} (ha : Nat.card K = Nat.card k ^ a) (g : GL2 K) : (fg i)^[a] g = g := by
  let := Fintype.ofFinite K
  have h (n : ℕ) (r c : Fin 2) : ((fg i)^[n] g).val r c = (frob i)^[n] (g.val r c) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; change frob i (((fg i)^[n] g).val r c) = _; rw [ih]
  apply Units.ext
  ext r c
  rw [h, frob_iter, ← ha, Nat.card_eq_fintype_card, FiniteField.pow_card]
lemma fg_scalar (z : Kˣ) : fg i (GeneralLinearGroup.scalar (Fin 2) z) =
    GeneralLinearGroup.scalar (Fin 2) (Units.map (frob i).toMonoidHom z) := by
  apply Units.ext
  ext r c
  fin_cases r <;> fin_cases c <;> simp [GeneralLinearGroup.map_apply, GeneralLinearGroup.scalar, Matrix.scalar_apply]
lemma fg_of_proj_fixed [Finite K] {a : ℕ} (ha : Nat.card K = Nat.card k ^ a) (ho : Odd a)
    {v : GL2 K} (hd : Units.map (frob i).toMonoidHom (GeneralLinearGroup.det v) = GeneralLinearGroup.det v)
    (h : π (fg i v) = π v) : fg i v = v := by
  obtain ⟨z, hz, hzv⟩ := (QuotientGroup.mk'_eq_mk' _).mp h.symm
  rw [GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨z, rfl⟩ := hz
  have hz2 : z ^ 2 = 1 := by
    have hh := congrArg GeneralLinearGroup.det hzv
    rw [map_mul, scalar_pow, GeneralLinearGroup.map_det] at hh
    exact mul_left_cancel ((hh.trans hd).trans (mul_one _).symm)
  have hzfix : Units.map (frob i).toMonoidHom z = z := by
    have e : (z.val : K) ^ 2 = 1 := congrArg Units.val hz2
    rcases sq_eq_one_iff.mp e with hh | hh
    · apply Units.ext; simp [hh]
    · apply Units.ext; simp [hh]
  have hfz : fg i (GeneralLinearGroup.scalar (Fin 2) z) = GeneralLinearGroup.scalar (Fin 2) z := by rw [fg_scalar, hzfix]
  have hp (n : ℕ) : (fg i)^[n] v = v * GeneralLinearGroup.scalar (Fin 2) z ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, ← hzv, hfz, pow_succ', mul_assoc]
  have eq := hp a
  rw [fg_iter i ha, ← map_pow] at eq
  obtain ⟨b,hb⟩ := ho
  have hz1 : z ^ a = z := by rw [hb, pow_succ, pow_mul, hz2, one_pow, one_mul]
  rw [hz1] at eq
  have es : GeneralLinearGroup.scalar (Fin 2) z = 1 := mul_left_cancel (eq.symm.trans (mul_one v).symm)
  rw [← hzv, es, mul_one]
lemma conj_member [Finite K] {a : ℕ} (ha : Nat.card K = Nat.card k ^ a) (ho : Odd a)
    (g : GL2 K) (u : GL2 k) : ι i u ∈ MulAut.conj (π g) • H i ↔ Commute (GeneralLinearGroup.map i u) (g * (fg i g)⁻¹) := by
  rw [mem_conj]
  let v := g⁻¹ * GeneralLinearGroup.map i u * g
  have ev : (π g)⁻¹ * ι i u * π g = π v := by simp [v, ι]
  rw [ev]
  have hd : Units.map (frob i).toMonoidHom (GeneralLinearGroup.det v) = GeneralLinearGroup.det v := by
    have hdet : GeneralLinearGroup.det v = Units.map i.toMonoidHom (GeneralLinearGroup.det u) := by
      simp [v, GeneralLinearGroup.map_det, mul_comm, mul_left_comm]
    rw [hdet]
    exact Units.ext (frob_fix i _)
  have e0 : fg i v = v ↔ Commute (GeneralLinearGroup.map i u) (g * (fg i g)⁻¹) := by
    have hk : fg i (GeneralLinearGroup.map i u) = GeneralLinearGroup.map i u := (fg_fixed i _).mpr ⟨u,rfl⟩
    dsimp [v]
    rw [map_mul, map_mul, map_inv, hk]
    constructor <;> intro h
    · have e := congrArg (fun x => g * x * (fg i g)⁻¹) h
      show _ = _
      simpa [mul_assoc] using e.symm
    · have e := congrArg (fun x => g⁻¹ * x * fg i g) h.eq
      simpa [mul_assoc] using e.symm
  rw [← e0]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hw⟩ := h
    apply fg_of_proj_fixed i ha ho hd
    change π (GeneralLinearGroup.map i w) = π v at hw
    obtain ⟨z, hz, he⟩ := (QuotientGroup.mk'_eq_mk' _).mp hw
    rw [← he, map_mul, map_mul, (fg_fixed i _).mpr ⟨w,rfl⟩, map_mul]
    have hzc : π (fg i z) = 1 := (QuotientGroup.eq_one_iff _).mpr (GeneralLinearGroup.map_center_le (frob i) hz)
    have hz' : π z = 1 := (QuotientGroup.eq_one_iff _).mpr hz
    rw [hzc, hz']
  · obtain ⟨u, hu⟩ := (fg_fixed i v).mp h
    exact ⟨u, congrArg π hu⟩
lemma proj_fix (g : GL2 K) (h : π g = π (fg i g)) : π g ∈ H i := by
  classical
  obtain ⟨z,hz⟩ := (proj_eq g _).mp h
  obtain ⟨r,c,hc⟩ := nonzero_entry g
  let d := g.val r c
  have hd : (frob i) d = z*d := congrArg (fun X : M K => X r c) hz
  have hz0 : z ≠ 0 := (mul_ne_zero_iff.mp (hd ▸ (_root_.map_ne_zero (frob i)).mpr hc)).1
  let v : GL2 K := GeneralLinearGroup.mkOfDetNeZero (d⁻¹ • g.val) (by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc)) (GeneralLinearGroup.det_ne_zero g))
  have e : fg i v = v := by
    apply Units.ext
    ext a b
    change frob i (d⁻¹ * g.val a b) = d⁻¹ * g.val a b
    have hab : frob i (g.val a b) = z*g.val a b := congrArg (fun X : M K => X a b) hz
    rw [map_mul, map_inv₀, hd, hab]
    field_simp
  obtain ⟨u,hu⟩ := (fg_fixed i v).mp e
  exact ⟨u, (congrArg π hu).trans ((proj_eq g v).mpr ⟨_,rfl⟩).symm⟩
lemma no_scalar (g : GL2 K) (h : MulAut.conj (π g) • H i ≠ H i) : NS (g * (fg i g)⁻¹).val := by
  by_contra e
  apply h
  apply conj_of_mem
  apply proj_fix
  have hh := (proj_one (g * (fg i g)⁻¹)).mpr e
  rwa [map_mul, map_inv, mul_inv_eq_one] at hh
lemma self_norm [Finite K] {a : ℕ} (ha : Nat.card K = Nat.card k ^ a) (ho : Odd a) (p : PGL2 K) :
    MulAut.conj p • H i = H i ↔ p ∈ H i := by
  obtain ⟨g,rfl⟩ := surjπ p
  refine ⟨fun h => ?_, conj_of_mem⟩
  let u : GL2 k := GeneralLinearGroup.mkOfDetNeZero !![1,1;0,1] (by simp [Matrix.det_fin_two])
  let v : GL2 k := GeneralLinearGroup.mkOfDetNeZero !![1,0;1,1] (by simp [Matrix.det_fin_two])
  have hh (b : GL2 k) : Commute (GeneralLinearGroup.map i b) (g * (fg i g)⁻¹) :=
    (conj_member i ha ho g b).mp (h.symm ▸ (show ι i b ∈ H i from ⟨b,rfl⟩))
  let D := (g * (fg i g)⁻¹).val
  have hu : (!![1,1;0,1] : M K) * D = D * !![1,1;0,1] := by
    have e : (GeneralLinearGroup.map i u).val * D = D * (GeneralLinearGroup.map i u).val := congrArg Units.val (hh u).eq
    have mat : (GeneralLinearGroup.map i u).val = !![1,1;0,1] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [u, GeneralLinearGroup.map_apply]
    rwa [mat] at e
  have hv : (!![1,0;1,1] : M K) * D = D * !![1,0;1,1] := by
    have e : (GeneralLinearGroup.map i v).val * D = D * (GeneralLinearGroup.map i v).val := congrArg Units.val (hh v).eq
    have mat : (GeneralLinearGroup.map i v).val = !![1,0;1,1] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [v, GeneralLinearGroup.map_apply]
    rwa [mat] at e
  have hz0 := congrArg (fun X : M K => X 0 0) hu
  have hz1 := congrArg (fun X : M K => X 1 1) hv
  have hz2 := congrArg (fun X : M K => X 0 1) hu
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hz0 hz1 hz2
  have e : D = D 0 0 • (1 : M K) := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Matrix.smul_apply, hz0, hz1] <;> simpa [hz1] using hz2
  have he := (proj_one (g * (fg i g)⁻¹)).mpr (fun hh => hh _ e)
  rw [map_mul,map_inv,mul_inv_eq_one] at he
  exact proj_fix i g he
lemma intl [Finite K] {a : ℕ} (ha : Nat.card K = Nat.card k ^ a) (ho : Odd a) (g : GL2 K)
    (hg : MulAut.conj (π g) • H i ≠ H i) (A : GL2 k) (hA : NS A.val)
    (hAg : ι i A ∈ MulAut.conj (π g) • H i) : H i ⊓ (MulAut.conj (π g) • H i) = T i A := by
  let D := g * (fg i g)⁻¹
  have hAD : Commute (A.val.map i) D.val := congrArg Units.val ((conj_member i ha ho g A).mp hAg).eq
  have e (u : GL2 k) : ι i u ∈ MulAut.conj (π g) • H i ↔ u ∈ C A := by
    rw [conj_member i ha ho, mem_C]
    exact (show Commute (GeneralLinearGroup.map i u) D ↔ Commute (u.val.map i) D.val from
      ⟨fun h => congrArg Units.val h.eq, fun h => Units.ext h.eq⟩).trans
        (commute_transfer i hA (no_scalar i g hg) hAD)
  ext x
  constructor
  · rintro ⟨⟨u,rfl⟩,hu⟩
    exact ⟨u,(e u).mp hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,rfl⟩,(e u).mpr hu⟩
lemma repr [Finite K] {a : ℕ} (ha : Nat.card K = Nat.card k ^ a) (ho : Odd a) (g : GL2 K)
    (A : GL2 k) (hA : NS A.val) (hAg : ι i A ∈ MulAut.conj (π g) • H i) :
    ∃ t : GL2 K, t ∈ C (GeneralLinearGroup.map i A) ∧ MulAut.conj (π g) • H i = MulAut.conj (π t) • H i := by
  let B := GeneralLinearGroup.map i A
  let V := g⁻¹ * B * g
  have hV : fg i V = V := by
    have hh := (conj_member i ha ho g A).mp hAg
    have e := congrArg (fun x => g⁻¹ * x * fg i g) hh.eq
    have hk := (fg_fixed i B).mpr ⟨A,rfl⟩
    dsimp [V]
    rw [map_mul,map_mul,map_inv,hk]
    simpa [B, mul_assoc] using e.symm
  obtain ⟨A',hA'⟩ := (fg_fixed i V).mp hV
  have hns : NS A'.val := by
    apply (ns_map i _).mp
    change NS (GeneralLinearGroup.map i A').val
    rw [hA']
    intro c hc
    apply (ns_map i A.val).mpr hA c
    have e := congrArg (fun x : M K => g.val * x * g⁻¹.val) hc
    simpa [V, B, Matrix.mul_smul,Matrix.smul_mul, ← mul_assoc] using e
  have hd : A.val.det = A'.val.det := by
    apply i.injective
    have h := congrArg (fun X : GL2 K => X.val.det) hA'
    change ((A'.val).map i).det = V.val.det at h
    rw [mapdet] at h
    rw [h, ← mapdet]
    exact congrArg Units.val (show GeneralLinearGroup.det B = GeneralLinearGroup.det V by simp [V, mul_comm])
  have ht : A.val.trace = A'.val.trace := by
    apply i.injective
    have h := congrArg (fun X : GL2 K => X.val.trace) hA'
    change ((A'.val).map i).trace = V.val.trace at h
    rw [maptrace] at h
    rw [h, ← maptrace]
    change B.val.trace = V.val.trace
    dsimp [V]
    rw [Matrix.trace_mul_comm]
    simp
  obtain ⟨u,hu⟩ := similar hA hns hd ht
  let U := GeneralLinearGroup.map i u
  let t := g * U⁻¹
  have hB : U⁻¹ * B * U = g⁻¹ * B * g := by
    have hh := congrArg (GeneralLinearGroup.map i) hu
    simpa [U,B,V,map_mul,map_inv,hA'] using hh
  have htC : t ∈ C B := by
    apply (mem_C _ _).mpr
    have e := congrArg (fun x => g * x * U⁻¹) hB
    exact congrArg Units.val (by simpa [t,mul_assoc] using e.symm : B*t=t*B)
  refine ⟨t,htC,?_⟩
  have eg : g = t*U := by simp [t,mul_assoc]
  have hU : π U ∈ H i := ⟨u,rfl⟩
  nth_rw 1 [eg]
  rw [map_mul,map_mul,mul_smul,conj_of_mem hU]
end

lemma card_split {α : Type*} [Finite α] (p : α → Prop) : Nat.card {x // p x} + Nat.card {x // ¬p x} = Nat.card α := by
  classical
  simpa only [Nat.card_sum] using Nat.card_congr (Equiv.sumCompl p)
lemma option_card {α : Type*} [Finite α] : Nat.card (Option α) = Nat.card α + 1 := by
  let := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_option]
lemma finite_one {α : Type*} {P : α → Prop} (a : α) (h : ∀ x, P x ↔ x = a) : Nat.card {x // P x} = 1 := by
  let : Unique {x // P x} := ⟨⟨a,(h a).2 rfl⟩, fun y => Subtype.ext ((h y.val).1 y.property)⟩
  exact Nat.card_unique
lemma finite_zero {α : Type*} {P : α → Prop} (h : ∀ x, ¬P x) : Nat.card {x // P x} = 0 := by
  let : IsEmpty {x // P x} := ⟨fun x => h x.val x.property⟩
  exact Nat.card_of_isEmpty
lemma finite_two {α : Type*} {P : α → Prop} (a b : α) (hn : a ≠ b) (h : ∀ x, P x ↔ x = a ∨ x = b) : Nat.card {x // P x} = 2 := by
  classical
  let f : Bool → {x // P x} := fun x => if x then ⟨a,(h a).2 (Or.inl rfl)⟩ else ⟨b,(h b).2 (Or.inr rfl)⟩
  have e : Function.Bijective f := by
    constructor
    · intro x y he
      cases x <;> cases y <;> simp [f, hn, Ne.symm hn] at he ⊢
    · rintro ⟨x,hx⟩
      rcases (h x).mp hx with rfl | rfl
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f e), Nat.card_eq_fintype_card]
  decide
section
variable {F E : Type*} [Field F] [Field E]
noncomputable def pc (A : GL2 F) (x : F) (hx : (x • (1 : M F) + A.val).det ≠ 0) : GL2 F := GeneralLinearGroup.mkOfDetNeZero _ hx
noncomputable def TParam (i : F →+* E) (A : GL2 F) : Option {x : F // (x • (1 : M F) + A.val).det ≠ 0} → T i A
  | none => 1
  | some x => ⟨ι i (pc A x.val x.property), ⟨pc A x.val x.property, (mem_C _ _).mpr (by
      change Commute A.val (x.val • 1 + A.val)
      simpa only [one_smul] using cc A.val x.val 1), rfl⟩⟩
lemma TParam_bij (i : F →+* E) (A : GL2 F) (hA : NS A.val) : Function.Bijective (TParam i A) := by
  have hn (x : {x : F // (x • (1 : M F) + A.val).det ≠ 0}) : (TParam i A (some x)).val ≠ 1 := by
    intro h
    have e : π (pc A x.val x.property) = 1 := (rel_eq i _ (1 : GL2 F)).mp (by simpa [TParam] using h)
    have ⟨c, hc⟩ := (proj_eq (1 : GL2 F) _).mp e.symm
    have hh : x.val • (1 : M F) + (1 : F) • A.val = c • (1 : M F) + (0 : F) • A.val := by simpa [pc] using hc
    exact one_ne_zero (span_inj hA hh).2
  constructor
  · intro o o' h
    cases o with
    | none => cases o' with
      | none => rfl
      | some x => exact (hn x (congrArg Subtype.val h.symm)).elim
    | some x => cases o' with
      | none => exact (hn x (congrArg Subtype.val h)).elim
      | some y =>
        have ⟨c, hc⟩ := (proj_eq _ _).mp ((rel_eq i _ _).mp (congrArg Subtype.val h))
        have hh : y.val • (1 : M F) + (1 : F) • A.val = (c * x.val) • (1 : M F) + c • A.val := by
          simpa [pc, smul_add, smul_smul] using hc
        obtain ⟨he, h1⟩ := span_inj hA hh
        congr 1
        apply Subtype.ext
        simpa [← h1] using he.symm
  · rintro ⟨_, u, hu, rfl⟩
    obtain ⟨x,y,h⟩ := span hA ((mem_C _ _).mp hu)
    by_cases hy : y = 0
    · refine ⟨none, Subtype.ext ?_⟩
      change 1 = ι i u
      rw [← map_one (ι i), rel_eq]
      have e := (proj_one u).mpr (fun H => H x (by simpa [hy] using h))
      rw [map_one,e]
    · have e : (x / y) • (1 : M F) + A.val = y⁻¹ • u.val := by
        rw [h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hy, one_smul, div_eq_inv_mul]
      have hdet : ((x / y) • (1 : M F) + A.val).det ≠ 0 := by
        rw [e, Matrix.det_smul]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hy)) (GeneralLinearGroup.det_ne_zero u)
      refine ⟨some ⟨_,hdet⟩, Subtype.ext ?_⟩
      exact (rel_eq i _ _).mpr ((proj_eq _ _).mpr ⟨y⁻¹, e⟩).symm
abbrev Roots (A : M F) := {x : F // (x • (1 : M F) + A).det = 0}
lemma card_T [Finite F] (i : F →+* E) (A : GL2 F) (hA : NS A.val) : Nat.card (T i A) = Nat.card F + 1 - Nat.card (Roots A.val) := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ (TParam_bij i A hA)), option_card]
  have h : Nat.card (Roots A.val) + Nat.card {x : F // (x • (1 : M F) + A.val).det ≠ 0} = Nat.card F := card_split _
  omega
lemma det_aff (A : M F) (x y : F) : (x • (1 : M F) + y • A).det = x^2 + A.trace * x*y + A.det*y^2 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.smul_apply]
  ring
lemma det_aff1 (A : M F) (x : F) : (x • (1 : M F) + A).det = x^2 + A.trace * x + A.det := by simpa using det_aff A x 1
lemma root_factor {A : M F} {r : F} (hr : (r • (1 : M F) + A).det = 0) (x : F) : (x • (1 : M F) + A).det = (x-r) * (x-(-A.trace-r)) := by
  rw [det_aff1] at hr ⊢
  linear_combination hr
lemma root_cases (A : M F) : (∀ r : F, (r • (1 : M F) + A).det ≠ 0) ∨
    (∃ r : F, A.trace = -2*r ∧ A.det = r^2 ∧ ∀ x : F, (x • (1 : M F) + A).det = 0 ↔ x = r) ∨
    (∃ r s : F, r ≠ s ∧ A.trace = -(r+s) ∧ A.det = r*s ∧ ∀ x : F, (x • (1 : M F) + A).det = 0 ↔ x = r ∨ x = s) := by
  classical
  by_cases h : ∃ r : F, (r • (1 : M F) + A).det = 0
  · obtain ⟨r,hr⟩ := h
    have h' := (det_aff1 A r).symm.trans hr
    by_cases e : -A.trace-r = r
    · refine Or.inr (Or.inl ⟨r, by linear_combination -e, by linear_combination h' + r*e, fun x => ?_⟩)
      simp [root_factor hr, e, sub_eq_zero]
    · refine Or.inr (Or.inr ⟨r, -A.trace-r, Ne.symm e, by ring, by linear_combination h', fun x => ?_⟩)
      simp [root_factor hr, sub_eq_zero]
  · exact Or.inl fun r hr => h ⟨r,hr⟩
lemma root_count (A : M F) : Nat.card (Roots A) = 0 ∨ Nat.card (Roots A) = 1 ∨ Nat.card (Roots A) = 2 := by
  rcases root_cases A with h | ⟨r,_,_,h⟩ | ⟨r,s,hn,_,_,h⟩
  · exact Or.inl (finite_zero h)
  · exact Or.inr (Or.inl (finite_one r h))
  · exact Or.inr (Or.inr (finite_two r s hn h))
lemma affmul (A : M F) (x y z w : F) :
    (x • 1 + y • A) * (z • 1 + w • A) = (x * z - y * w * A.det) • 1 + (x*w + y*z + y*w*A.trace) • A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.smul_apply] <;> ring
lemma split_cyclic [Finite F] (i : F →+* E) (A : GL2 F) (hA : NS A.val) (r s : F) (hne : r ≠ s)
    (ht : A.val.trace = -(r+s)) (hd : A.val.det = r*s) : IsCyclic (T i A) := by
  let := Fintype.ofFinite F
  let D : M F := (s-r)⁻¹ • (s • 1 + A.val)
  have hsr : s-r ≠ 0 := sub_ne_zero.mpr hne.symm
  have h11 : D * D = D := by
    dsimp [D]
    rw [smul_add, smul_smul, affmul, ht, hd]
    congr 2 <;> field_simp [hsr] <;> ring
  let w (v : F) : M F := 1 + (v-1) • D
  have hw (x y : F) : w x * w y = w (x*y) := by
    simp only [w, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, h11, smul_smul]
    simp only [add_assoc, ← add_smul]
    congr 2
    ring
  have w1 : w 1 = 1 := by simp [w]
  let u (v : Fˣ) : GL2 F := ⟨w v.val, w v⁻¹.val, by rw [hw,show v.val*v⁻¹.val=1 from v.val_inv,w1], by rw [hw,show v⁻¹.val*v.val=1 from v.inv_val,w1]⟩
  have hu (v : Fˣ) : (u v).val = w v.val := rfl
  have hD : Commute A.val D := by simpa [D] using (cc A.val s 1).smul_right ((s-r)⁻¹)
  let f : Fˣ →* T i A := {
    toFun := fun x => ⟨ι i (u x), ⟨_, (mem_C _ _).mpr ((Commute.one_right _).add_right (hD.smul_right _)), rfl⟩⟩
    map_one' := by
      have e : u 1 = 1 := Units.ext w1
      apply Subtype.ext
      change ι i (u 1) = 1
      rw [e,map_one]
    map_mul' := by
      intro x y
      apply Subtype.ext
      change ι i (u (x*y)) = ι i (u x) * ι i (u y)
      rw [← map_mul]
      exact congrArg (ι i) (Units.ext (hw x.val y.val).symm) }
  apply isCyclic_of_surjective f
  rintro ⟨_,v,hv,rfl⟩
  obtain ⟨x,y,e⟩ := span hA ((mem_C _ _).mp hv)
  have hn : (x-y*r)*(x-y*s) ≠ 0 := by
    have h := GeneralLinearGroup.det_ne_zero v
    rw [e,det_aff, ht, hd] at h
    convert h using 1 <;> ring
  let d := x-y*s
  let a := (x-y*r)/d
  have hd0 : d ≠ 0 := (mul_ne_zero_iff.mp hn).2
  have ha0 : a ≠ 0 := div_ne_zero (mul_ne_zero_iff.mp hn).1 hd0
  let z := Units.mk0 a ha0
  refine ⟨z, Subtype.ext ?_⟩
  change ι i (u z) = ι i v
  have hmul : (u z).val = d⁻¹ • v.val := by
    rw [hu,e]
    change 1 + (a-1) • ((s-r)⁻¹ • (s • 1 + A.val)) = _
    nth_rw 1 [← one_smul F (1 : M F)]
    simp only [smul_add, smul_smul, ← add_assoc, ← add_smul]
    congr 2 <;> dsimp [a,d] at * <;> field_simp [hd0, hsr] <;> ring
  exact (rel_eq i _ _).mpr ((proj_eq _ _).mpr ⟨_,hmul⟩).symm
lemma nonsplit_cyclic [Finite F] (i : F →+* E) (A : GL2 F) (hA : NS A.val)
    (h : ∀ x : F, (x • (1 : M F) + A.val).det ≠ 0) : IsCyclic (T i A) := by
  classical
  let p := A.val.charpoly
  have hd : A.val.charpoly.natDegree = 2 := by simp
  have hirr : Irreducible p := by
    change Irreducible A.val.charpoly
    rw [A.val.charpoly_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have hr := (mem_roots A.val.charpoly_monic.ne_zero).mp hx
    apply h (-x)
    rw [IsRoot, Matrix.eval_charpoly] at hr
    have he : (-x) • (1 : M F) + A.val = -(Matrix.scalar (Fin 2) x - A.val) := by
      ext a b
      by_cases e : a = b <;> simp [Matrix.scalar_apply, Matrix.smul_apply, e, sub_eq_add_neg] <;> ring
    rw [he, Matrix.det_neg, hr, mul_zero]
  let : Fact (Irreducible p) := ⟨hirr⟩
  let : Finite (AdjoinRoot p) := Finite.of_equiv _ (AdjoinRoot.powerBasis hirr.ne_zero).basis.equivFun.toEquiv.symm
  let := Fintype.ofFinite (AdjoinRoot p)
  let ev : Polynomial F →+* M F := (aeval A.val).toRingHom
  have hev : ev p = 0 := A.val.aeval_self_charpoly
  let ev' : AdjoinRoot p →+* M F := Ideal.Quotient.lift _ ev (by
    intro a ha
    change a ∈ Ideal.span {p} at ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hev, zero_mul])
  have hcomm (z : AdjoinRoot p) : Commute A.val (ev' z) := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
    change Commute A.val (aeval A.val f)
    rw [aeval_eq_smeval]
    simpa using Polynomial.smeval_commute F (X : Polynomial F) f (Commute.refl A.val)
  let f : (AdjoinRoot p)ˣ →* T i A := ((ι i).comp (Units.map ev'.toMonoidHom)).codRestrict _
    (fun r => ⟨_, (mem_C _ _).mpr (hcomm r.val), rfl⟩)
  apply isCyclic_of_surjective f
  rintro ⟨_,u,hu,rfl⟩
  obtain ⟨x,y,eq⟩ := span hA ((mem_C _ _).mp hu)
  let z := AdjoinRoot.mk p (Polynomial.C x + Polynomial.C y * X)
  have hz : ev' z = u.val := by
    rw [eq]
    change aeval A.val (Polynomial.C x + Polynomial.C y * X) = _
    simp [Algebra.algebraMap_eq_smul_one]
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hz
    have hh := GeneralLinearGroup.det_ne_zero u
    simp [← hz] at hh
  exact ⟨Units.mk0 z hz0, Subtype.ext (congrArg (ι i) (Units.ext hz))⟩
noncomputable def affUnit (A : GL2 F) (x y xx yy : F)
    (h : (x • 1 + y • A.val) * (xx • 1 + yy • A.val) = 1)
    (h' : (xx • 1 + yy • A.val) * (x • 1 + y • A.val) = 1) : GL2 F := ⟨_, _, h, h'⟩
lemma add_type [Finite F] [Finite E] (i : F →+* E) (A : GL2 F) (hA : NS A.val) (r : F)
    (ht : A.val.trace = -2*r) (hd : A.val.det = r^2) (hc : Nat.card (T i A) = Nat.card F) :
    Nonempty (T i A ≃* Multiplicative F) := by
  have aux (u : F) : ((1+u*r) • 1 + u • A.val) * ((1+(-u)*r) • 1 + (-u) • A.val) = 1 := by
    rw [affmul, ht, hd]
    have e : (1+u*r)*(1 + -u*r) - u * -u * r^2 = 1 := by ring
    have e' : (1+u*r)*(-u) + u*(1+(-u)*r) + u*(-u)*(-2*r) = 0 := by ring
    rw [e, e', zero_smul, one_smul, add_zero]
  let u (x : F) : GL2 F := affUnit A _ x _ (-x) (aux x) (by simpa using aux (-x))
  have hu (x : F) : (u x).val = (1+x*r) • 1 + x • A.val := rfl
  let f : Multiplicative F →* T i A := {
    toFun := fun x => ⟨ι i (u x.toAdd), ⟨_, (mem_C _ _).mpr (cc _ _ _), rfl⟩⟩
    map_one' := by
      apply Subtype.ext
      have h : u 0 = 1 := Units.ext (by simp [hu])
      change ι i (u 0) = 1
      rw [h,map_one]
    map_mul' := by
      intro x y
      apply Subtype.ext
      change ι i (u (x.toAdd+y.toAdd)) = ι i (u x.toAdd) * ι i (u y.toAdd)
      rw [← map_mul]
      congr 1
      apply Units.ext
      rw [Units.val_mul, hu, hu, hu, affmul, ht, hd]
      congr 2 <;> ring }
  have inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply le_antisymm _ bot_le
    intro x hx
    have e : ι i (u x.toAdd) = ι i (1 : GL2 F) := by
      have h := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
      simpa [f] using h
    classical
    obtain ⟨c,hc⟩ := not_forall.mp ((proj_one _).mp (by simpa using (rel_eq i _ _).mp e))
    have ex : x.toAdd = 0 := (span_inj hA (x' := c) (y' := 0) (by simpa [hu] using not_ne_iff.mp hc)).2
    exact Subgroup.mem_bot.mpr ex
  exact ⟨(MulEquiv.ofBijective f (inj.bijective_of_nat_card_le hc.le)).symm⟩
lemma Ttype [Finite F] [Finite E] (i : F →+* E) (A : GL2 F) (hA : NS A.val) :
    Nonempty (T i A ≃* Multiplicative (ZMod (Nat.card F-1))) ∨ Nonempty (T i A ≃* Multiplicative (ZMod (Nat.card F+1))) ∨ Nonempty (T i A ≃* Multiplicative F) := by
  have hc := card_T i A hA
  rcases root_cases A.val with h | ⟨r,ht,hd,h⟩ | ⟨r,s,hn,ht,hd,h⟩
  · have hz : Nat.card (Roots A.val) = 0 := finite_zero h
    rw [hz, Nat.sub_zero] at hc
    have e := (zmodCyclicMulEquiv (nonsplit_cyclic i A hA h)).symm
    exact Or.inr (Or.inl ⟨hc ▸ e⟩)
  · have hz : Nat.card (Roots A.val) = 1 := finite_one r h
    rw [hz, Nat.add_sub_cancel] at hc
    exact Or.inr (Or.inr (add_type i A hA r ht hd hc))
  · have hz : Nat.card (Roots A.val) = 2 := finite_two r s hn h
    have e : Nat.card (T i A) = Nat.card F-1 := by omega
    have he := (zmodCyclicMulEquiv (split_cyclic i A hA r s hn ht hd)).symm
    exact Or.inl ⟨e ▸ he⟩
lemma qcast [Finite F] : (Nat.card F : F) = 0 := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  obtain ⟨p, hp, n, _, hcard⟩ := FiniteField.card' F
  let : CharP F p := hp
  rw [hcard, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow n.ne_zero]
lemma sign_removed [Finite F] (u v : GL2 F) (hu : π u ^ Nat.card F = 1) (h : Commute (π u) (π v)) : Commute u v := by
  let s := GeneralLinearGroup.scalar (Fin 2) (R := F)
  have hh : π (v * u) = π (u * v) := by simpa using h.eq.symm
  obtain ⟨z,hz,he⟩ := (QuotientGroup.mk'_eq_mk' _).mp hh
  rw [GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨z,rfl⟩ := hz
  change v * u * s z = u * v at he
  have hzp (n : ℕ) : u ^ n * v = v * u ^ n * s (z ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc := ((Subgroup.mem_center_iff.mp (show s z ∈ Subgroup.center (GL2 F) by rw [GeneralLinearGroup.center_eq_range_scalar]; exact ⟨z,rfl⟩)) (u^n)).symm
      calc
        u ^ (n+1) * v = u * (u ^ n * v) := by rw [pow_succ',mul_assoc]
        _ = v * u ^ (n+1) * s (z ^ (n+1)) := by
          rw [ih, ← mul_assoc, ← mul_assoc, ← he, mul_assoc (v*u), hc]
          simp only [pow_succ',map_mul,mul_assoc]
  have huq : u ^ Nat.card F ∈ Subgroup.center (GL2 F) := (QuotientGroup.eq_one_iff _).mp (show π (u ^ Nat.card F) = 1 by rw [map_pow,hu])
  have e := hzp (Nat.card F)
  have hcentral := (Subgroup.mem_center_iff.mp huq v).symm
  rw [hcentral] at e
  have e' : s (z ^ Nat.card F) = 1 := mul_left_cancel (e.symm.trans (mul_one _).symm)
  have hz1 : z ^ Nat.card F = 1 := scalar_inj (e'.trans (map_one s).symm)
  have hf : z ^ Nat.card F = z := by
    let := Fintype.ofFinite F
    apply Units.ext
    change z.val ^ Nat.card F = z.val
    rw [Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hz1 := hf.symm.trans hz1
  rw [hz1,map_one,mul_one] at he
  exact he.symm
lemma trace_comm (u v : GL2 F) (ht : u.val.trace ≠ 0) (h : Commute (π u) (π v)) : Commute u v := by
  have he : π u = π (v⁻¹ * u * v) := by
    rw [map_mul,map_mul,map_inv,mul_assoc,h.eq]
    simp
  obtain ⟨a,ha⟩ := (proj_eq _ _).mp he
  have e : (v⁻¹ * u * v).val.trace = u.val.trace := by
    change (v⁻¹.val * u.val * v.val).trace = _
    rw [Matrix.trace_mul_comm]
    simp
  rw [ha, Matrix.trace_smul, smul_eq_mul] at e
  have h1 : a = 1 := mul_right_cancel₀ ht (e.trans (one_mul _).symm)
  have hh : v⁻¹ * u * v = u := Units.ext (by simpa [h1] using ha)
  have e := congrArg (v * ·) hh
  show u * v = v * u
  simpa [mul_assoc] using e
lemma trace_nonzero (u : GL2 F) (h : π u ^ 2 ≠ 1) : u.val.trace ≠ 0 := by
  intro e
  apply h
  rw [← map_pow]
  apply (proj_one _).mpr
  intro hu
  apply hu (-u.val.det)
  rw [pow_two, Units.val_mul]
  have hc : u.val * u.val = u.val.trace • u.val - u.val.det • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.smul_apply] <;> ring
  rw [hc,e,zero_smul,zero_sub,neg_smul]
lemma two_pow_ne (n : ℕ) (h : 2 < n) : (Multiplicative.ofAdd (1 : ZMod n)) ^ 2 ≠ 1 := by
  let : NeZero n := ⟨by omega⟩
  intro e
  have he : (2 : ℕ) • (1 : ZMod n) = 0 := congrArg Multiplicative.toAdd e
  have hz : (2 : ZMod n) = 0 := by simpa using he
  have hh := (ZMod.natCast_eq_zero_iff 2 n).1 (by exact hz)
  exact (Nat.not_dvd_of_pos_of_lt (by decide) h) hh
lemma projective_comm (i : F →+* E) {L : Subgroup (PGL2 E)} {D : Type*} [CommGroup D]
    (e : L ≃* D) (A u : GL2 F) (hA : ι i A ∈ L) (hu : ι i u ∈ L) : Commute (π A) (π u) := by
  have eq : (⟨ι i A,hA⟩ : L) * ⟨ι i u,hu⟩ = ⟨ι i u,hu⟩ * ⟨ι i A,hA⟩ := by
    apply e.injective
    rw [map_mul,map_mul,mul_comm]
  have h := congrArg (fun x : L => x.val) eq
  change ι i A * ι i u = ι i u * ι i A at h
  rw [← map_mul, ← map_mul, rel_eq, map_mul,map_mul] at h
  exact h
lemma cyclic_choice (i : F →+* E) {L : Subgroup (PGL2 E)} (hL : L ≤ H i) (n : ℕ) (hn : 2 < n)
    (e : L ≃* Multiplicative (ZMod n)) : ∃ A : GL2 F, NS A.val ∧ ι i A ∈ L ∧
      (∀ u : GL2 F, ι i u ∈ L → Commute A u) := by
  let z := e.symm (Multiplicative.ofAdd (1 : ZMod n))
  obtain ⟨A,hA⟩ := hL z.property
  change ι i A = z.val at hA
  have hAp : π A ^ 2 ≠ 1 := by
    intro he
    have hh := (rel_eq i (A^2) 1).2 (by simpa using he)
    rw [map_pow,map_one,hA] at hh
    have h : z^2 = 1 := Subtype.ext hh
    have he := congrArg e h
    rw [map_pow,map_one] at he
    apply two_pow_ne n hn
    simpa [z] using he
  have hA' : NS A.val := by
    by_contra h
    apply hAp
    rw [(proj_one _).2 h,one_pow]
  have hAL : ι i A ∈ L := hA ▸ z.property
  exact ⟨A,hA',hAL,fun u hu => trace_comm A u (trace_nonzero A hAp) (projective_comm i e A u hAL hu)⟩
lemma add_choice [Finite F] (i : F →+* E) {L : Subgroup (PGL2 E)} (hL : L ≤ H i)
    (e : L ≃* Multiplicative F) : ∃ A : GL2 F, NS A.val ∧ ι i A ∈ L ∧
      (∀ u : GL2 F, ι i u ∈ L → Commute A u) := by
  let z := e.symm (Multiplicative.ofAdd (1 : F))
  have hz : z ≠ 1 := by
    intro h
    have h' := congrArg (fun x => (e x).toAdd) h
    simp [z] at h'
  obtain ⟨A,hA⟩ := hL z.property
  change ι i A = z.val at hA
  have hA' : NS A.val := by
    by_contra h
    apply hz
    apply Subtype.ext
    rw [← hA]
    exact ((rel_eq i A 1).2 (by simpa using (proj_one _).2 h)).trans (map_one _)
  have hq : π A ^ Nat.card F = 1 := by
    have he : z ^ Nat.card F = 1 := by
      apply e.injective
      rw [map_pow,map_one]
      apply (Equiv.refl F : Multiplicative F ≃ F).injective
      change Nat.card F • (e z).toAdd = 0
      rw [nsmul_eq_mul,qcast,zero_mul]
    have h := congrArg Subtype.val he
    change z.val ^ Nat.card F = 1 at h
    rw [← hA, ← map_pow] at h
    have hh := (rel_eq i (A^Nat.card F) 1).mp (h.trans (map_one _).symm)
    simpa using hh
  have hAL : ι i A ∈ L := hA ▸ z.property
  exact ⟨A,hA',hAL,fun u hu => sign_removed A u hq (projective_comm i e A u hAL hu)⟩
end
lemma fixed_two {α : Type*} (f : α → α) (x : α) (a : ℕ) (ho : Odd a)
    (h2 : f (f x) = x) (ha : f^[a] x = x) : f x = x := by
  obtain ⟨b,hb⟩ := ho
  have h (n : ℕ) : f^[2*n] x = x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [show 2*(n+1) = (2*n).succ.succ by omega, Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h2]
  rw [show a = (2*b).succ from hb, Function.iterate_succ_apply', h] at ha
  exact ha
section
variable {F E : Type*} [Field F] [Field E] [Finite F] [Finite E]
lemma root_card_map (i : F →+* E) {a : ℕ} (ha : Nat.card E = Nat.card F ^ a) (ho : Odd a) (A : M F) :
    Nat.card (Roots (A.map i)) = Nat.card (Roots A) := by
  let := Fintype.ofFinite E
  have hr (x : F) : (i x • (1 : M E) + A.map i).det = i ((x • (1 : M F) + A).det) := by
    rw [det_aff1, det_aff1, mapdet, maptrace, map_add,map_add,map_pow,map_mul]
  let f : Roots A → Roots (A.map i) := fun x => ⟨i x.val, by rw [hr,x.property,map_zero]⟩
  have e : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (i.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x,hx⟩
    have hfx : (frob i x • (1 : M E) + A.map i).det = 0 := by
      have hh := congrArg (frob i) hx
      rw [det_aff1,mapdet,maptrace,map_add,map_add,map_mul,map_pow,frob_fix,frob_fix,map_zero] at hh
      simpa only [det_aff1,mapdet,maptrace] using hh
    rw [root_factor hx, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hfx
    have hfixed : frob i x = x := by
      rcases hfx with h | h
      · exact h
      · apply fixed_two (frob i) x a ho
        · conv_lhs => rw [h]
          rw [map_sub,map_neg,maptrace,frob_fix,h,maptrace]
          ring
        · rw [frob_iter, ← ha, Nat.card_eq_fintype_card,FiniteField.pow_card]
    obtain ⟨y,hy⟩ := (frob_fixed i x).mp hfixed
    have hy' : (y • (1 : M F) + A).det = 0 := by
      have he := (hr y).symm.trans (hy.symm ▸ hx)
      exact i.injective (he.trans (map_zero i).symm)
    exact ⟨⟨y,hy'⟩,Subtype.ext hy⟩
  exact (Nat.card_congr (Equiv.ofBijective f e)).symm
end
section
variable {F E : Type*} [Field F] [Field E]
lemma Tcap (i : F →+* E) (A : GL2 F) : H i ⊓ T (RingHom.id E) (GeneralLinearGroup.map i A) = T i A := by
  ext x
  constructor
  · rintro ⟨⟨u,rfl⟩,⟨v,hv,he⟩⟩
    change π ((GeneralLinearGroup.map (RingHom.id E)) v) = π (GeneralLinearGroup.map i u) at he
    have e : GeneralLinearGroup.map (RingHom.id E) v = v := by apply Units.ext; ext a b; rfl
    rw [e] at he
    obtain ⟨c,hc⟩ := (proj_eq _ _).mp he.symm
    have hn : c ≠ 0 := by
      intro e
      have h := GeneralLinearGroup.det_ne_zero v
      simp [hc,e] at h
    have hh := ((mem_C _ _).mp hv).eq
    rw [hc, Matrix.mul_smul, Matrix.smul_mul] at hh
    have hcomm := smul_right_injective (M E) hn hh
    refine ⟨u,(mem_C _ _).mpr ?_,rfl⟩
    change (A.val.map i) * (u.val.map i) = (u.val.map i) * (A.val.map i) at hcomm
    rw [← Matrix.map_mul, ← Matrix.map_mul] at hcomm
    exact Matrix.ext fun a b => i.injective (congrArg (fun X : M E => X a b) hcomm)
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨u,rfl⟩,⟨GeneralLinearGroup.map i u, ?_, rfl⟩⟩
    have he : Commute A u := Units.ext ((mem_C _ _).mp hu).eq
    exact (mem_C _ _).mpr (congrArg Units.val (he.map (GeneralLinearGroup.map i)).eq)
lemma Tnorm (i : F →+* E) (A : GL2 F) (hA : NS A.val) :
    T (RingHom.id E) (GeneralLinearGroup.map i A) ≤ Subgroup.normalizer (T i A : Set (PGL2 E)) := by
  rintro t ⟨v,hv,rfl⟩
  apply (normalizer_conj _ _).2
  ext p
  change p ∈ (T i A).map (MulAut.conj (ι (RingHom.id E) v)).toMonoidHom ↔ _
  have hcomm (p : PGL2 E) (hp : p ∈ T i A) : Commute (ι (RingHom.id E) v) p := by
    obtain ⟨u,hu,rfl⟩ := hp
    have hAu : Commute A u := Units.ext ((mem_C _ _).mp hu).eq
    have hu' : Commute (GeneralLinearGroup.map i A).val (GeneralLinearGroup.map i u).val := congrArg Units.val ((hAu.map (GeneralLinearGroup.map i)).eq)
    have hv' := (mem_C _ _).mp hv
    obtain ⟨x,y,he⟩ := span ((ns_map i A.val).2 hA) hu'
    have h : Commute v.val (GeneralLinearGroup.map i u).val := by
      rw [he]
      exact ((Commute.one_right _).smul_right x).add_right (hv'.symm.smul_right y)
    have hh : Commute v (GeneralLinearGroup.map i u) := Units.ext h.eq
    have ee : GeneralLinearGroup.map (RingHom.id E) v = v := by apply Units.ext; ext a b; rfl
    change Commute (π (GeneralLinearGroup.map (RingHom.id E) v)) (π (GeneralLinearGroup.map i u))
    rw [ee]
    exact hh.map π
  have e (p : PGL2 E) (hp : p ∈ T i A) : MulAut.conj (ι (RingHom.id E) v) p = p := by
    rw [MulAut.conj_apply,(hcomm p hp).eq,mul_assoc,mul_inv_cancel,mul_one]
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa only [MulEquiv.coe_toMonoidHom,e q hq] using hq
  · intro hp
    exact ⟨p,hp,e p hp⟩
end
lemma hcard (q : ℕ) (h : 1 < q) : (q-1)*(q+1) = q^2-1 := by
  have e : q-1+1=q := by omega
  have h' : (q-1)*(q+1)+(q+1)=q^2+q := by calc
    _ = (q-1+1)*(q+1) := by ring
    _ = _ := by rw [e]; ring
  omega
lemma index_vals (q n : ℕ) (h : 3 < q) (a : ℕ) (h' : a*n=q*(q-1)*(q+1)) :
    (n=q-1 → a=q^2+q) ∧ (n=q+1 → a=q^2-q) ∧ (n=q → a=q^2-1) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst n
  · apply Nat.eq_of_mul_eq_mul_right (show 0<q-1 by omega)
    rw [h']; ring
  · apply Nat.eq_of_mul_eq_mul_right (show 0<q+1 by omega)
    rw [h', show q^2-q=q*(q-1) by rw [Nat.mul_sub,mul_one,pow_two]]
  · apply Nat.eq_of_mul_eq_mul_right (show 0<q by omega)
    rw [h', ← hcard q (by omega)]; ring
lemma size_unique (q r s : ℕ) (hq : 3 < q) (hr : r=q-1 ∨ r=q ∨ r=q+1) (hs : s=q-1 ∨ s=q ∨ s=q+1) (hd : r ∣ s) : r = s := by
  by_contra ne
  have hlt : r < s := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) ne
  have h2 : s < 2*r := by omega
  obtain ⟨d,hd⟩ := hd
  have hh : 1 < d := by
    by_contra! h
    interval_cases d <;> simp_all
  have hh' := Nat.mul_le_mul_left r hh
  omega
lemma cubic_eval (q t : ℕ) (hq : 3 < q) (ht : t = 0 ∨ t = 1 ∨ t = 2) :
    (q^3 + 1 - t) / (q+1-t) - 1 = (q*(q-1)*(q+1)) / (q+1-t) := by
  have h1 : q - 1 + 1 = q := by omega
  have h2 : q*(q-1)+q = q^2 := by
    calc
      q*(q-1)+q = q*(q-1+1) := by ring
      _ = q^2 := by rw [h1,pow_two]
  have hw : (q*(q-1)+1)*(q+1) = q^3+1 := by
    apply Nat.add_right_cancel (m := q*(q+1))
    rw [← add_mul, add_right_comm (q*(q-1)) 1 q, h2]
    ring
  have hh : (q^2+q+1)*(q-1) = q^3-1 := by
    have e : (q^2+q+1)*(q-1) + (q^2+q+1) = q^3+(q^2+q) := by
      calc
        _ = (q^2+q+1)*(q-1+1) := by ring
        _ = _ := by rw [h1]; ring
    omega
  rcases ht with rfl | rfl | rfl
  · simp only [Nat.sub_zero]
    rw [← hw, Nat.mul_div_cancel _ (by omega : 0 < q+1), Nat.mul_div_cancel _ (by omega : 0 < q+1), Nat.add_sub_cancel]
  · simp only [Nat.add_sub_cancel]
    rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < q)]
    rw [show q*(q-1)*(q+1) = ((q-1)*(q+1))*q by ring, Nat.mul_div_cancel _ (by omega : 0 < q), hcard q (by omega)]
  · rw [show q^3+1-2=q^3-1 by omega, show q+1-2=q-1 by omega, ← hh, Nat.mul_div_cancel _ (by omega : 0 < q-1), Nat.add_sub_cancel]
    rw [show q*(q-1)*(q+1) = (q*(q+1))*(q-1) by ring, Nat.mul_div_cancel _ (by omega : 0 < q-1)]
    ring
lemma cardH {F E : Type*} [Field F] [Field E] [Finite F] (i : F →+* E) : Nat.card (H i) = Nat.card F * (Nat.card F - 1) * (Nat.card F + 1) := by
  let := Fintype.ofFinite F
  let Z := Subgroup.center (GL2 F)
  have hker : (ι i).ker = Z := by
    ext u
    rw [MonoidHom.mem_ker]
    have h := rel_eq i u 1
    rw [map_one,map_one] at h
    exact h.trans (QuotientGroup.eq_one_iff _)
  have he : Nat.card (H i) = Z.index := by
    change Nat.card (ι i).range = _
    rw [← hker]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange (ι i)).toEquiv).symm
  have hz : Nat.card Z = Nat.card F - 1 := by
    change Nat.card (Subgroup.center (GL2 F)) = _
    rw [GeneralLinearGroup.center_eq_range_scalar]
    change Nat.card (Set.range (GeneralLinearGroup.scalar (Fin 2) : Fˣ → GL2 F)) = _
    rw [Nat.card_congr (Equiv.ofInjective _ scalar_inj).symm, Nat.card_units]
  have h := Z.index_mul_card
  rw [← he, hz, Matrix.card_GL_field] at h
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, ← Nat.card_eq_fintype_card] at h
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  change _ = q * (q - 1) * (q + 1)
  change Nat.card (H i) * (q - 1) = (q ^ 2 - 1) * (q ^ 2 - q) at h
  have h2 : q ^ 2 - q = q*(q-1) := by rw [Nat.mul_sub, mul_one, pow_two]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q-1 by omega)
  rw [h, ← hcard q hq,h2]
  ring
section
variable {G : Type*} [Group G] [Finite G]
abbrev act : MulAction G (Subgroup G) where
  smul g S := MulAut.conj g • S
  one_smul S := by change MulAut.conj (1 : G) • S = S; rw [map_one, one_smul]
  mul_smul g h S := by change MulAut.conj (g*h) • S = MulAut.conj g • (MulAut.conj h • S); rw [map_mul, mul_smul]
lemma gen_count {H L N T : Subgroup G} (hLH : L ≤ H) (hne : L ≠ H)
    (hN : ∀ g : G, g ∈ N ↔ MulAut.conj g • L = L)
    (hself : ∀ g : G, MulAut.conj g • H = H ↔ g ∈ H)
    (ht : T ≤ N)
    (hex : ∀ g : G, L ≤ MulAut.conj g • H → ∃ t : G, t ∈ T ∧ MulAut.conj g • H = MulAut.conj t • H)
    (hm : ∀ g : G, L ≤ MulAut.conj g • H → MulAut.conj g • H ≠ H → (MulAut.conj g • H) ⊓ H = L) :
    let n := Nat.card (OMA.S_mo_392979.intersectionFiber H L)
    n = Nat.card N / Nat.card ↥(H ⊓ N) - 1 ∧ n = Nat.card T / Nat.card ↥(H ⊓ T) - 1 := by
  letI : MulAction G (Subgroup G) := act
  let O (S : Subgroup G) := MulAction.orbit S H
  let F := OMA.S_mo_392979.intersectionFiber H L
  have horb (S : Subgroup G) : Nat.card (O S) = Nat.card S / Nat.card ↥(H ⊓ S) := by
    let K := MulAction.stabilizer S H
    have hK : K = H.subgroupOf S := by
      ext x
      exact hself x.val
    have hEq := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer S H)
    change Nat.card (O S) = K.index at hEq
    rw [hK] at hEq
    have hcard := (H.subgroupOf S).index_mul_card
    have e : Nat.card (H.subgroupOf S) = Nat.card ↥(H ⊓ S) := by
      exact Nat.card_congr ((Subgroup.subgroupOfEquivOfLe (show H ⊓ S ≤ S from inf_le_right)).symm.trans (MulEquiv.subgroupCongr (by ext x; simp [Subgroup.mem_subgroupOf])).symm).symm.toEquiv
    rw [e] at hcard
    rw [hEq, ← hcard, Nat.mul_div_cancel _ Nat.card_pos]
  have hf (S : Subgroup G) (hS : S ≤ N)
      (hs : ∀ g : G, L ≤ MulAut.conj g • H → ∃ s : G, s ∈ S ∧ MulAut.conj g • H = MulAut.conj s • H) :
      Nat.card F = Nat.card (O S) - 1 := by
    have h (A : Subgroup G) : A ∈ O S ↔ A = H ∨ (∃ g : G, MulAut.conj g • H = A) ∧ A ⊓ H = L := by
      constructor
      · rintro ⟨g, rfl⟩
        by_cases e : MulAut.conj (g : G) • H = H
        · exact Or.inl e
        · have hl : L ≤ MulAut.conj (g : G) • H := by
            rw [← (hN g.val).mp (hS g.property)]
            exact Subgroup.map_mono hLH
          exact Or.inr ⟨⟨g.val,rfl⟩,hm _ hl e⟩
      · rintro (e | ⟨⟨g,rfl⟩,hl⟩)
        · rw [e]; exact MulAction.mem_orbit_self H
        · obtain ⟨s,hs',e⟩ := hs g (by rw [← hl]; exact inf_le_left)
          exact ⟨⟨s,hs'⟩,e.symm⟩
    have hH : H ∈ O S := MulAction.mem_orbit_self H
    let h' : F ≃ {x : O S // x.val ≠ H} := {
      toFun := fun x => ⟨⟨x.val,(h x.val).2 (Or.inr x.property)⟩, fun e => hne (by have hh := x.property.2; rw [e, inf_idem] at hh; exact hh.symm)⟩
      invFun := fun x => ⟨x.val.val, ((h _).1 x.val.property).resolve_left x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Nat.card_congr h']
    have hsub : Nat.card {x : O S // x.val = H} + Nat.card {x : O S // x.val ≠ H} = Nat.card (O S) := card_split _
    have hone : Nat.card {x : O S // x.val = H} = 1 := by
      let : Unique {x : O S // x.val = H} := ⟨⟨⟨H,hH⟩,rfl⟩,fun y => Subtype.ext (Subtype.ext y.property)⟩
      exact Nat.card_unique
    omega
  exact ⟨(hf N le_rfl (fun g hg => by obtain ⟨t,ht',he⟩ := hex g hg; exact ⟨t,ht ht',he⟩)).trans (by rw [horb]),
    (hf T ht hex).trans (by rw [horb])⟩
end
lemma relcard {G : Type*} [Group G] {L S : Subgroup G} (h : L ≤ S) : L.relIndex S * Nat.card L = Nat.card S := by
  have e := (L.subgroupOf S).index_mul_card
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv] at e
  exact e
lemma card_le_dvd {G : Type*} [Group G] {L S : Subgroup G} (h : L ≤ S) : Nat.card L ∣ Nat.card S :=
  ⟨L.relIndex S, by rw [← relcard h, Nat.mul_comm]⟩
lemma card_cycle (n : ℕ) (hn : n ≠ 0) : Nat.card (Multiplicative (ZMod n)) = n := by
  let : NeZero n := ⟨hn⟩
  change Nat.card (ZMod n) = n
  rw [Nat.card_eq_fintype_card,ZMod.card]
section
variable {F E : Type*} [Field F] [Field E] [Finite F] [Finite E]
lemma calc_fiber (i : F →+* E) (hac : Nat.card E = Nat.card F ^ 3) (hq : 3 < Nat.card F)
    (A : GL2 F) (hA : NS A.val) :
    let L := T i A
    let N := Subgroup.normalizer (L : Set (PGL2 E))
    let n := Nat.card (OMA.S_mo_392979.intersectionFiber (H i) L)
    let m := Nat.card N / Nat.card ↥(H i ⊓ N) - 1
    n = m ∧ m = L.relIndex (H i) := by
  dsimp only
  have hle : T i A ≤ H i := by rintro x ⟨u,hu,rfl⟩; exact ⟨u,rfl⟩
  have hne : T i A ≠ H i := by
    intro h
    have hc := card_T i A hA
    rw [h,cardH] at hc
    let q := Nat.card F
    have h1 : 1 < q*(q-1) := by
      have h' := Nat.mul_le_mul (show 2 ≤ q by omega) (show 1 ≤ q-1 by omega)
      omega
    have h2 := Nat.mul_lt_mul_of_pos_right h1 (show 0 < q+1 by omega)
    change q*(q-1)*(q+1) = q+1 - _ at hc
    omega
  have haL : ι i A ∈ T i A := ⟨A,(mem_C _ _).mpr (Commute.refl _),rfl⟩
  have ho : Odd (3 : ℕ) := ⟨1,rfl⟩
  have hcnt := gen_count hle hne (normalizer_conj _) (self_norm i hac ho) (Tnorm i A hA)
    (fun p hp => by
      obtain ⟨g,rfl⟩ := surjπ p
      obtain ⟨t,ht,he⟩ := repr i hac ho g A hA (hp haL)
      have ee : GeneralLinearGroup.map (RingHom.id E) t = t := by apply Units.ext; ext a b; rfl
      refine ⟨π t,⟨t,ht,?_⟩,he⟩
      exact congrArg π ee)
    (fun p hp hn => by
      obtain ⟨g,rfl⟩ := surjπ p
      rw [inf_comm]
      exact intl i hac ho g hn A hA (hp haL))
  refine ⟨hcnt.1, hcnt.1.symm.trans ?_⟩
  rw [hcnt.2,Tcap,card_T (RingHom.id E) _ ((ns_map i A.val).2 hA),card_T i A hA,hac]
  change (Nat.card F ^ 3 + 1 - Nat.card (Roots (A.val.map i))) / (Nat.card F + 1 - Nat.card (Roots A.val)) - 1 = _
  rw [root_card_map i hac ho, cubic_eval _ _ hq (root_count _)]
  rw [← cardH i, ← card_T i A hA, ← relcard hle, Nat.mul_div_cancel _ Nat.card_pos]
lemma first (i : F →+* E) {a : ℕ} (he : Nat.card E = Nat.card F ^ a) (ho : Odd a)
    (p : PGL2 E) (hp : MulAut.conj p • H i ≠ H i) :
    let L := H i ⊓ (MulAut.conj p • H i)
    L = ⊥ ∨ Nonempty (L ≃* Multiplicative (ZMod (Nat.card F-1))) ∨ Nonempty (L ≃* Multiplicative (ZMod (Nat.card F+1))) ∨ Nonempty (L ≃* Multiplicative F) := by
  obtain ⟨g,rfl⟩ := surjπ p
  dsimp only
  by_cases ht : H i ⊓ (MulAut.conj (π g) • H i) = ⊥
  · exact Or.inl ht
  · have hex : ∃ p ∈ H i ⊓ (MulAut.conj (π g) • H i), p ≠ 1 := by
      by_contra! hn
      apply ht
      exact le_antisymm (fun x hx => Subgroup.mem_bot.mpr (hn x hx)) bot_le
    obtain ⟨p,⟨hp1,hp2⟩,hpNe⟩ := hex
    obtain ⟨A,rfl⟩ := hp1
    have hs : NS A.val := by
      by_contra h
      apply hpNe
      exact ((rel_eq i A 1).mpr ((proj_one A).mpr h |>.trans (map_one π).symm)).trans (map_one (ι i))
    exact Or.inr (by rw [intl i he ho g hp A hs hp2]; exact Ttype i A hs)
lemma second (i : F →+* E) (hac : Nat.card E = Nat.card F ^ 3) (hq : 3 < Nat.card F) (L : Subgroup (PGL2 E)) (hL : L ≤ H i) :
    let q := Nat.card F
    let sp := Nonempty (L ≃* Multiplicative (ZMod (q-1)))
    let ns := Nonempty (L ≃* Multiplicative (ZMod (q+1)))
    let ad := Nonempty (L ≃* Multiplicative F)
    let n := Nat.card (OMA.S_mo_392979.intersectionFiber (H i) L)
    let N := Subgroup.normalizer (L : Set (PGL2 E))
    let m := Nat.card N / Nat.card ↥(H i ⊓ N) - 1
    (sp ∨ ns ∨ ad → n = m ∧ m = L.relIndex (H i)) ∧
    (sp → n = q^2+q) ∧ (ns → n = q^2-q) ∧ (ad → n = q^2-1) := by
  intro q sp ns ad n N m
  have hs (h : sp) : Nat.card L = q-1 := by
    obtain ⟨e⟩ := h
    exact (Nat.card_congr e.toEquiv).trans (card_cycle _ (by dsimp [q]; omega))
  have hn (h : ns) : Nat.card L = q+1 := by
    obtain ⟨e⟩ := h
    exact (Nat.card_congr e.toEquiv).trans (card_cycle _ (by omega))
  have hd (h : ad) : Nat.card L = q := by
    obtain ⟨e⟩ := h
    exact Nat.card_congr e.toEquiv
  have hcalc (h : sp ∨ ns ∨ ad) : n = m ∧ m = L.relIndex (H i) := by
    have hcard : Nat.card L = q-1 ∨ Nat.card L = q ∨ Nat.card L = q+1 := by
      rcases h with h|h|h
      · exact Or.inl (hs h)
      · exact Or.inr (Or.inr (hn h))
      · exact Or.inr (Or.inl (hd h))
    have hex : ∃ A : GL2 F, NS A.val ∧ ι i A ∈ L ∧ (∀ u : GL2 F, ι i u ∈ L → Commute A u) := by
      rcases h with h|h|h
      · obtain ⟨e⟩ := h
        exact cyclic_choice i hL (q-1) (by dsimp [q]; omega) e
      · obtain ⟨e⟩ := h
        exact cyclic_choice i hL (q+1) (by dsimp [q]; omega) e
      · obtain ⟨e⟩ := h
        exact add_choice i hL e
    obtain ⟨A,hA,_,hcomm⟩ := hex
    have hle : L ≤ T i A := by
      intro x hx
      obtain ⟨u,rfl⟩ := hL hx
      exact ⟨u,(mem_C _ _).mpr (congrArg Units.val (hcomm u hx).eq),rfl⟩
    have ht : Nat.card (T i A) = q-1 ∨ Nat.card (T i A) = q ∨ Nat.card (T i A) = q+1 := by
      have e := card_T i A hA
      rcases root_count A.val with h|h|h <;> dsimp [q] <;> omega
    have he := size_unique q _ _ hq hcard ht (card_le_dvd hle)
    have e : L = T i A := SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle he.ge)
    change Nat.card (OMA.S_mo_392979.intersectionFiber (H i) L) = _ ∧ _
    dsimp only [m,N]
    rw [e]
    exact calc_fiber i hac hq A hA
  have hix := index_vals q (Nat.card L) hq (L.relIndex (H i)) ((relcard hL).trans (cardH i))
  exact ⟨hcalc, fun h => (hcalc (Or.inl h)).1.trans ((hcalc (Or.inl h)).2.trans (hix.1 (hs h))),
    fun h => (hcalc (Or.inr (Or.inl h))).1.trans ((hcalc (Or.inr (Or.inl h))).2.trans (hix.2.1 (hn h))),
    fun h => (hcalc (Or.inr (Or.inr h))).1.trans ((hcalc (Or.inr (Or.inr h))).2.trans (hix.2.2 (hd h)))⟩
end
end OMA392979

theorem OMA.solution : type_of% @OMA.S_mo_392979.main := by
  intro k K ik fk iK fK i a ho ha he
  exact ⟨OMA392979.first i he ho, fun hc hq L hL => OMA392979.second i hc hq L hL⟩