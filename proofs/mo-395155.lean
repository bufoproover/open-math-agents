import OMAStatements.S_mo_395155

open OMA.S_mo_395155 AlgebraicGeometry CategoryTheory Opposite

abbrev omaSec (R : CommRingCat) (U : (Spec R).Opens) := ((Spec R).presheaf.obj (op U) : Type)
noncomputable def omaBasic (R : CommRingCat) (t : R) : (Spec R).Opens := PrimeSpectrum.basicOpen t

noncomputable def omaRes {R : CommRingCat} {U V : (Spec R).Opens} (h : U ≤ V) : omaSec R V →+* omaSec R U := ((Spec R).presheaf.map (homOfLE h).op).hom

lemma oma_restrict_alg {R : CommRingCat} {U V : (Spec R).Opens} (h : U ≤ V) (r : R) :
    omaRes h (algebraMap R (omaSec R V) r) = algebraMap R (omaSec R U) r := by
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (StructureSheaf.algebraMap_self_map R _ _ (homOfLE h).op)) r

lemma oma_res_res {R : CommRingCat} {U V W : (Spec R).Opens} (h : U ≤ V) (h' : V ≤ W) (z : omaSec R W) :
    omaRes h (omaRes h' z) = omaRes (h.trans h') z := by
  change (((Spec R).presheaf.map (homOfLE h').op ≫ (Spec R).presheaf.map (homOfLE h).op).hom) z = _
  rw [← Functor.map_comp]
  rfl

lemma oma_two_primes_intersection {R F : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    {x y : R} (hx : Prime x) (hy : ¬ x ∣ y) {a b : R} {j k : ℕ} {u : F}
    (ha : u * algebraMap R F (x^j) = algebraMap R F a)
    (hb : u * algebraMap R F (y^k) = algebraMap R F b) :
    ∃ c : R, algebraMap R F c = u := by
  have he : a * y^k = b * x^j := by
    apply IsFractionRing.injective R F
    simp only [map_mul, ← ha, ← hb]
    ring
  have hd : x^j ∣ a := by
    have hxy : ¬ x ∣ y^k := fun h => hy (hx.dvd_of_dvd_pow h)
    apply hx.pow_dvd_of_dvd_mul_left j hxy
    rw [mul_comm, he, mul_comm]
    exact dvd_mul_right _ _
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, ?_⟩
  apply mul_right_cancel₀ (show algebraMap R F (x ^ j) ≠ 0 from fun h => pow_ne_zero _ hx.ne_zero ((IsFractionRing.injective R F) (h.trans (map_zero _).symm)))
  rw [ha, hc, map_mul, mul_comm]

lemma oma_germ_image {R : CommRingCat} [IsDomain R] {U : (Spec R).Opens}
    {x y P : R} (hx : Prime x) (hy : ¬ x ∣ y) (hyn : y ≠ 0) (hP : P ≠ 0)
    (hX : omaBasic R (x*P) ≤ U) (hY : omaBasic R (y*P) ≤ U) :
    ∃ f : omaSec R U →+* FractionRing R,
      (∀ r : R, f (algebraMap R (omaSec R U) r) = algebraMap R (FractionRing R) r) ∧
      ∀ z : omaSec R U, ∃ k : ℕ, ∃ a : R, f z * algebraMap R (FractionRing R) (P^k) = algebraMap R (FractionRing R) a := by
  classical
  let F := FractionRing R
  let V := omaBasic R ((x*P)*(y*P))
  have hVx : V ≤ omaBasic R (x*P) := by change PrimeSpectrum.basicOpen _ ≤ _; rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_left
  have hVy : V ≤ omaBasic R (y*P) := by change PrimeSpectrum.basicOpen _ ≤ _; rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_right
  have hu : IsUnit (algebraMap R F ((x*P)*(y*P))) := isUnit_iff_ne_zero.mpr (fun h => (mul_ne_zero (mul_ne_zero hx.ne_zero hP) (mul_ne_zero hyn hP)) ((IsFractionRing.injective R F) (h.trans (map_zero _).symm)))
  letI : IsLocalization.Away ((x*P)*(y*P)) (omaSec R V) := StructureSheaf.IsLocalization.to_basicOpen R _
  let g : omaSec R V →+* F := IsLocalization.Away.lift ((x*P)*(y*P)) (g := algebraMap R F) hu
  let f : omaSec R U →+* F := g.comp (omaRes (hVx.trans hX))
  have hg (r : R) : g (algebraMap R (omaSec R V) r) = algebraMap R F r := IsLocalization.Away.lift_eq _ hu r
  refine ⟨f, fun r => ?_, fun z => ?_⟩
  · change g (omaRes (hVx.trans hX) (algebraMap R (omaSec R U) r)) = _
    rw [oma_restrict_alg, hg]
  have hfrac (t : R) (ht : omaBasic R t ≤ U)
      (hVt : V ≤ omaBasic R t) : ∃ k : ℕ, ∃ a : R, f z * algebraMap R F (t^k) = algebraMap R F a := by
    letI : IsLocalization.Away t (omaSec R (omaBasic R t)) := StructureSheaf.IsLocalization.to_basicOpen R t
    obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (Submonoid.powers t) (omaRes ht z)
    obtain ⟨k, hk⟩ := d.2
    refine ⟨k, a, ?_⟩
    have he := congrArg (g.comp (omaRes hVt)) hd
    change g (omaRes hVt (omaRes ht z * algebraMap R (omaSec R (omaBasic R t)) d.val)) = g (omaRes hVt (algebraMap R (omaSec R (omaBasic R t)) a)) at he
    rw [map_mul, oma_restrict_alg, oma_restrict_alg, map_mul, hg, hg, oma_res_res, ← hk] at he
    exact he
  obtain ⟨j, a, ha⟩ := hfrac (x*P) hX hVx
  obtain ⟨k, b, hb⟩ := hfrac (y*P) hY hVy
  let u := f z * algebraMap R F (P^(j+k))
  have hax : u * algebraMap R F (x^j) = algebraMap R F (a * P^k) := by
    simp only [u, pow_add, mul_pow, map_mul] at ha ⊢
    rw [← ha]
    ring
  have hby : u * algebraMap R F (y^k) = algebraMap R F (b * P^j) := by
    simp only [u, pow_add, mul_pow, map_mul] at hb ⊢
    rw [← hb]
    ring
  obtain ⟨c, hc⟩ := oma_two_primes_intersection hx hy hax hby
  exact ⟨j+k, c, hc.symm⟩

lemma oma_fromSpec {R : CommRingCat} {U : (Spec R).Opens} (hU : IsAffineOpen U) :
    hU.fromSpec = Spec.map (CommRingCat.ofHom (algebraMap R (omaSec R U))) := by
  rw [IsAffineOpen.algebraMap_Spec_obj]
  change hU.fromSpec = Spec.map ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op)
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact ((isAffineOpen_top (Spec R)).map_fromSpec hU _).symm

lemma oma_obstruct_aux {R : CommRingCat} [IsDomain R] {U : (Spec R).Opens} (hU : IsAffineOpen U)
    {P : R} {p : PrimeSpectrum R} (hp : p ∉ U) (hP : P ∉ p.asIdeal)
    (f : omaSec R U →+* FractionRing R)
    (hf : ∀ r : R, f (algebraMap R (omaSec R U) r) = algebraMap R (FractionRing R) r)
    (hz : ∀ z : omaSec R U, ∃ k : ℕ, ∃ a : R, f z * algebraMap R (FractionRing R) (P^k) = algebraMap R (FractionRing R) a) : False := by
  classical
  let F := FractionRing R
  let L := Localization.Away P
  have hn : P ≠ 0 := fun h => hP (h ▸ p.asIdeal.zero_mem)
  have hu (d : Submonoid.powers P) : IsUnit (algebraMap R F d.val) := by
    obtain ⟨k,hk⟩ := d.2
    change P^k = d.val at hk
    rw [← hk, map_pow]
    apply IsUnit.pow
    exact isUnit_iff_ne_zero.mpr (fun h => hn ((IsFractionRing.injective R F) (h.trans (map_zero _).symm)))
  let g : L →+* F := IsLocalization.lift hu
  have hg (r : R) : g (algebraMap R L r) = algebraMap R F r := IsLocalization.lift_eq hu r
  have hgi : Function.Injective g := (IsLocalization.lift_injective_iff hu).mpr (fun x y => ⟨fun h => (hg x).symm.trans ((congrArg g h).trans (hg y)), fun h => congrArg (algebraMap R L) (IsFractionRing.injective R F h)⟩)
  have hr (z : omaSec R U) : f z ∈ g.range := by
    obtain ⟨k, a, ha⟩ := hz z
    let d : Submonoid.powers P := ⟨P^k, ⟨k,rfl⟩⟩
    refine ⟨IsLocalization.mk' L a d, ?_⟩
    have he := congrArg g (IsLocalization.mk'_spec L a d)
    simp only [map_mul, hg] at he
    exact mul_right_cancel₀ ((hu d).ne_zero) (he.trans ha.symm)
  let e : L ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict ⟨fun a b h => hgi (congrArg Subtype.val h), fun a => by obtain ⟨b,hb⟩ := a.2; exact ⟨b, Subtype.ext hb⟩⟩
  let t : omaSec R U →+* L := e.symm.toRingHom.comp (f.codRestrict g.range hr)
  have ht (r : R) : t (algebraMap R (omaSec R U) r) = algebraMap R L r := by
    apply e.injective
    change e (e.symm _) = _
    rw [RingEquiv.apply_symm_apply]
    exact Subtype.ext ((hf r).trans (hg r).symm)
  have hdis : Disjoint (↑(Submonoid.powers P) : Set R) (↑p.asIdeal : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hP (p.isPrime.mem_of_pow_mem _ hk)
  let q : PrimeSpectrum L := ⟨Ideal.map (algebraMap R L) p.asIdeal, IsLocalization.isPrime_of_isPrime_disjoint _ _ _ p.isPrime hdis⟩
  apply hp
  change (p : (Spec R).carrier) ∈ (U : Set (Spec R).carrier)
  rw [← hU.range_fromSpec]
  refine ⟨PrimeSpectrum.comap t q, ?_⟩
  rw [oma_fromSpec]
  change PrimeSpectrum.comap (algebraMap R (omaSec R U)) (PrimeSpectrum.comap t q) = p
  have H : t.comp (algebraMap R (omaSec R U)) = algebraMap R L := RingHom.ext ht
  apply PrimeSpectrum.ext
  change Ideal.comap (t.comp (algebraMap R (omaSec R U))) q.asIdeal = p.asIdeal
  rw [H]
  exact IsLocalization.under_map_of_isPrime_disjoint _ _ p.isPrime hdis

def omaBoth {n : ℕ} (a b : Fin n) (ij : EntryIndex n) : Prop := (ij.1 = a ∨ ij.1 = b) ∧ (ij.2 = a ∨ ij.2 = b)
abbrev omaGood {n : ℕ} (a b : Fin n) := {ij : EntryIndex n // ij.1 ≠ ij.2 ∧ ¬ omaBoth a b ij}
instance omaBothDec {n : ℕ} (a b : Fin n) (ij : EntryIndex n) : Decidable (omaBoth a b ij) := by unfold omaBoth; infer_instance

lemma oma_card_good {n : ℕ} {a b : Fin n} (hab : a ≠ b) : Fintype.card (Fin 2 ⊕ omaGood a b) = n*n-n := by
  classical
  let e : Fin n ⊕ Fin 2 → {ij : EntryIndex n // ¬ (ij.1 ≠ ij.2 ∧ ¬ omaBoth a b ij)} :=
    fun s => match s with
    | .inl i => ⟨(i,i), by simp⟩
    | .inr k => if k = 0 then ⟨(a,b), by simp [omaBoth]⟩ else ⟨(b,a), by simp [omaBoth]⟩
  have he : Function.Bijective e := by
    constructor
    · intro i j hij
      have h := congrArg Subtype.val hij
      rcases i with i|i <;> rcases j with j|j
      · simpa [e] using h
      · fin_cases j <;> simp_all [e, Prod.mk.injEq]
      · fin_cases i <;> simp_all [e, Prod.mk.injEq]
      · fin_cases i <;> fin_cases j <;> simp_all [e, Prod.mk.injEq]
    · rintro ⟨⟨i,j⟩, h⟩
      by_cases hij : i = j
      · subst j
        exact ⟨.inl i, rfl⟩
      · have H : (i = a ∨ i = b) ∧ (j = a ∨ j = b) := by
          by_contra hn
          exact h ⟨hij, hn⟩
        rcases H with ⟨rfl|rfl, rfl|rfl⟩
        · contradiction
        · exact ⟨.inr 0, rfl⟩
        · exact ⟨.inr 1, rfl⟩
        · contradiction
  have h := Fintype.card_congr (Equiv.ofBijective e he)
  have h' := Fintype.card_congr (Equiv.sumCompl (fun ij : EntryIndex n => ij.1 ≠ ij.2 ∧ ¬ omaBoth a b ij))
  change Fintype.card (Fin n ⊕ Fin 2) = _ at h
  change Fintype.card (omaGood a b ⊕ _) = Fintype.card (Fin n × Fin n) at h'
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h'
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

noncomputable def omaE {R : Type} [CommRing R] {n : ℕ} (a b : Fin n) (d : Fin n → R) (y : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal d + Matrix.single a b y

noncomputable def omaComm {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Matrix (EntryIndex n) (EntryIndex n) R :=
  Matrix.of fun ij kl => let E : Matrix (Fin n) (Fin n) R := Matrix.single kl.1 kl.2 1
    (M * E - E * M) ij.1 ij.2

lemma oma_minor_eval_aux {R : Type} [CommRing R] [IsReduced R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (c : ℂ →+* R) :
    ∃ f : CoordinateRing n →+* R, ∀ (r s : Fin (n*n-n) ↪ EntryIndex n),
      f (Ideal.Quotient.mk (commutationIdeal n).radical ((productCommutatorMatrix n).submatrix r s).det) =
      ((omaComm M).submatrix r s).det := by
  classical
  let g : PolynomialRing n →+* R := MvPolynomial.eval₂Hom c (fun kij => if kij.1 = 0 then M kij.2.1 kij.2.2 else (1 : Matrix (Fin n) (Fin n) R) kij.2.1 kij.2.2)
  have h0 : (genericMatrix n 0).map g = M := by ext i j; simp [genericMatrix, g]
  have h1 : (genericMatrix n 1).map g = 1 := by ext i j; simp [genericMatrix, g]
  have hker : commutationIdeal n ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    rintro _ ⟨ij, rfl⟩
    change (((genericMatrix n 0 * genericMatrix n 1 - genericMatrix n 1 * genericMatrix n 0).map g) ij.1 ij.2) = 0
    rw [Matrix.map_sub _ (map_sub g), Matrix.map_mul, Matrix.map_mul, h0, h1, mul_one, one_mul, sub_self, Matrix.zero_apply]
  refine ⟨Ideal.Quotient.lift _ g ?_, ?_⟩
  · rintro p ⟨k, hk⟩
    have h : (g p)^k = 0 := by rw [← map_pow]; exact hker hk
    exact IsNilpotent.eq_zero ⟨k, h⟩
  · intro r s
    change g _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change (((genericMatrix n 0 * genericMatrix n 1 * Matrix.single (s j).1 (s j).2 1 - Matrix.single (s j).1 (s j).2 1 * (genericMatrix n 0 * genericMatrix n 1)).map g) (r i).1 (r i).2) = _
    simp only [Matrix.map_sub _ (map_sub g), Matrix.map_mul, h0, h1, mul_one, Matrix.map_single, map_one]
    rfl

lemma oma_comm_formula {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i j k l : Fin n) :
    omaComm M (i,j) (k,l) = (if j = l then M i k else 0) - (if i = k then M l j else 0) := by
  classical
  by_cases hj : j = l <;> by_cases hi : i = k <;> simp_all [omaComm]

lemma oma_e_formula {R : Type} [CommRing R] {n : ℕ} (a b : Fin n) (d : Fin n → R) (y : R) (i j k l : Fin n) :
    omaComm (omaE a b d y) (i,j) (k,l) =
      (if i = k ∧ j = l then d i - d j else 0) +
      (if i = a ∧ k = b ∧ j = l then y else 0) -
      (if l = a ∧ j = b ∧ i = k then y else 0) := by
  classical
  rw [oma_comm_formula]
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp only [omaE, Matrix.add_apply, Matrix.diagonal_apply, Matrix.single, Matrix.of_apply,
      hi, hj, if_true, if_false, and_true, and_false] <;>
    (first | subst k | skip) <;> (first | subst l | skip) <;>
    (try simp only [eq_comm]) <;> (try simp only [hj, if_false]) <;> ring

lemma oma_good_det {R : Type} [CommRing R] {n : ℕ} {a b : Fin n} (hab : a < b) (d : Fin n → R) (y : R) :
    ((omaComm (omaE a b d y)).submatrix (fun i : omaGood a b => i.val) (fun i : omaGood a b => i.val)).det =
      ∏ i : omaGood a b, (d i.val.1 - d i.val.2) := by
  classical
  let f : omaGood a b → (Fin n ×ₗ (Fin n)ᵒᵈ) := fun i => toLex (i.val.1, OrderDual.toDual i.val.2)
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact congrArg ofLex h
  letI : LinearOrder (omaGood a b) := LinearOrder.lift' f hf
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_congr rfl
    intro i hi
    have H : a ≠ b := ne_of_lt hab
    change omaComm (omaE a b d y) (i.val.1,i.val.2) (i.val.1,i.val.2) = _
    rw [oma_e_formula]
    simp only [and_true, ite_true]
    split_ifs with h1 h2 h2
    all_goals first | exact (H (h1.1.symm.trans h1.2)).elim | exact (H (h2.1.symm.trans h2.2)).elim | simp
  · intro i j h
    change f j < f i at h
    have hn : i ≠ j := fun hij => lt_irrefl _ (hij ▸ h)
    have he : ¬(i.val.1 = j.val.1 ∧ i.val.2 = j.val.2) := fun ⟨h1,h2⟩ => hn (Subtype.ext (Prod.ext h1 h2))
    change omaComm (omaE a b d y) (i.val.1,i.val.2) (j.val.1,j.val.2) = 0
    rw [oma_e_formula, if_neg he]
    have h1 : ¬(i.val.1 = a ∧ j.val.1 = b ∧ i.val.2 = j.val.2) := by
      rintro ⟨ha,hb,_⟩
      apply (not_lt_of_ge (le_of_lt h))
      have hk : i.val.1 < j.val.1 := by simpa [ha,hb] using hab
      exact Prod.Lex.left _ _ hk
    have h2 : ¬(j.val.2 = a ∧ i.val.2 = b ∧ i.val.1 = j.val.1) := by
      rintro ⟨ha,hb,hc⟩
      apply (not_lt_of_ge (le_of_lt h))
      have hk : OrderDual.toDual i.val.2 < OrderDual.toDual j.val.2 := by simpa [ha,hb] using hab
      change toLex (i.val.1, _) < toLex (j.val.1, _)
      rw [hc]
      exact Prod.Lex.right _ hk
    simp [h1, h2]

lemma oma_e_cross {R : Type} [CommRing R] {n : ℕ} {a b : Fin n} (d : Fin n → R) (y : R)
    (u v : EntryIndex n) (hu : ¬ omaBoth a b u) (hv : omaBoth a b v) : omaComm (omaE a b d y) u v = 0 := by
  rcases u with ⟨i,j⟩
  rcases v with ⟨k,l⟩
  rw [oma_e_formula]
  change ¬ ((i = a ∨ i = b) ∧ (j = a ∨ j = b)) at hu
  change (k = a ∨ k = b) ∧ (l = a ∨ l = b) at hv
  have H0 : ¬ (i = k ∧ j = l) := fun ⟨rfl,rfl⟩ => hu hv
  have H1 : ¬ (i = a ∧ k = b ∧ j = l) := fun ⟨rfl,_,rfl⟩ => hu ⟨Or.inl rfl, hv.2⟩
  have H2 : ¬ (l = a ∧ j = b ∧ i = k) := fun ⟨_,rfl,rfl⟩ => hu ⟨hv.1, Or.inr rfl⟩
  simp [H0,H1,H2]

noncomputable def omaLift {n : ℕ} {a b : Fin n} (r : Fin 2 → EntryIndex n) : Fin 2 ⊕ omaGood a b → EntryIndex n := Sum.elim r Subtype.val

lemma oma_lift_inj {n : ℕ} {a b : Fin n} {r : Fin 2 → EntryIndex n} (hr : ∀ i, omaBoth a b (r i)) (hir : Function.Injective r) :
    Function.Injective (omaLift (a := a) (b := b) r) := by
  intro u v h
  rcases u with u|u <;> rcases v with v|v
  · exact congrArg Sum.inl (hir h)
  · change r u = v.val at h
    exact (v.2.2 (h ▸ hr u)).elim
  · change u.val = r v at h
    exact (u.2.2 (h.symm ▸ hr v)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

lemma oma_block_det {R : Type} [CommRing R] {n : ℕ} {a b : Fin n} (d : Fin n → R) (y : R)
    (r s : Fin 2 → EntryIndex n) (hs : ∀ i, omaBoth a b (s i)) :
    ((omaComm (omaE a b d y)).submatrix (omaLift (a := a) (b := b) r) (omaLift s)).det =
    ((omaComm (omaE a b d y)).submatrix r s).det *
    ((omaComm (omaE a b d y)).submatrix (fun i : omaGood a b => i.val) (fun i : omaGood a b => i.val)).det := by
  classical
  let C := omaComm (omaE a b d y)
  let v : omaGood a b → EntryIndex n := Subtype.val
  have h : C.submatrix (omaLift r) (omaLift s) = Matrix.fromBlocks (C.submatrix r s) (C.submatrix r v) 0 (C.submatrix v v) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · rfl
    · exact oma_e_cross d y i.val (s j) i.2.2 (hs j)
    · rfl
  rw [h, Matrix.det_fromBlocks_zero₂₁]

lemma oma_chosen_minors {R : Type} [CommRing R] {n : ℕ} {a b : Fin n} (hab : a < b) (d : Fin n → R) (y : R) :
    ∃ r s t u : Fin (n*n-n) ↪ EntryIndex n,
      ((omaComm (omaE a b d y)).submatrix r s).det = -(d a - d b)^2 * (∏ i : omaGood a b, (d i.val.1 - d i.val.2)) ∧
      ((omaComm (omaE a b d y)).submatrix t u).det = y^2 * (∏ i : omaGood a b, (d i.val.1 - d i.val.2)) := by
  classical
  let C := omaComm (omaE a b d y)
  let e : Fin (n*n-n) ≃ Fin 2 ⊕ omaGood a b := (Fintype.equivFinOfCardEq (oma_card_good (ne_of_lt hab))).symm
  let r : Fin 2 → EntryIndex n := fun i => if i = 0 then (a,b) else (b,a)
  let t : Fin 2 → EntryIndex n := fun i => if i = 0 then (a,a) else (a,b)
  let u : Fin 2 → EntryIndex n := fun i => if i = 0 then (b,a) else (b,b)
  have hn := ne_of_lt hab
  have hnr := Ne.symm hn
  have H (v : Fin 2 → EntryIndex n) (hv : omaBoth a b (v 0)) (hw : omaBoth a b (v 1)) (hi : v 0 ≠ v 1) : Function.Injective (omaLift (a := a) (b := b) v) := by
    apply oma_lift_inj
    · intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (hi hij).elim | exact (hi hij.symm).elim
  let rr : Fin (n*n-n) ↪ EntryIndex n := ⟨omaLift r ∘ e, (H r (by simp [r, omaBoth]) (by simp [r, omaBoth]) (by simp [r, hn])).comp e.injective⟩
  let tt : Fin (n*n-n) ↪ EntryIndex n := ⟨omaLift t ∘ e, (H t (by simp [t, omaBoth]) (by simp [t, omaBoth]) (by simp [t, hn])).comp e.injective⟩
  let uu : Fin (n*n-n) ↪ EntryIndex n := ⟨omaLift u ∘ e, (H u (by simp [u, omaBoth]) (by simp [u, omaBoth]) (by simp [u, hn])).comp e.injective⟩
  refine ⟨rr, rr, tt, uu, ?_, ?_⟩
  · change ((C.submatrix (omaLift r) (omaLift r)).submatrix e e).det = _
    rw [Matrix.det_submatrix_equiv_self, oma_block_det, oma_good_det hab, Matrix.det_fin_two]
    · simp [r, oma_e_formula, hn, hnr]
      ring
    · intro i
      fin_cases i <;> simp [r, omaBoth]
  · change ((C.submatrix (omaLift t) (omaLift u)).submatrix e e).det = _
    rw [Matrix.det_submatrix_equiv_self, oma_block_det, oma_good_det hab, Matrix.det_fin_two]
    · simp [t, u, oma_e_formula, hn, hnr]
      ring
    · intro i
      fin_cases i <;> simp [u, omaBoth]

lemma oma_all_minors_origin {R K : Type} [CommRing R] [CommRing K] (q : R →+* K)
    {n : ℕ} {a b : Fin n} (d : Fin n → R) {y : R} (hy : q y = 0) (hd : q (d a) = q (d b))
    (hab : a ≠ b) (r s : Fin (n*n-n) ↪ EntryIndex n) : q ((omaComm (omaE a b d y)).submatrix r s).det = 0 := by
  classical
  have hrow : ∃ i, ¬ ((r i).1 ≠ (r i).2 ∧ ¬ omaBoth a b (r i)) := by
    by_contra h
    have hp (i : Fin (n*n-n)) : (r i).1 ≠ (r i).2 ∧ ¬ omaBoth a b (r i) := by
      by_contra hi
      exact h ⟨i, hi⟩
    let v : Fin (n*n-n) → omaGood a b := fun i => ⟨r i, hp i⟩
    have hc : n*n-n ≤ Fintype.card (omaGood a b) := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective v (fun _ _ hij => r.injective (congrArg Subtype.val hij))
    rw [← oma_card_good hab, Fintype.card_sum, Fintype.card_fin] at hc
    omega
  obtain ⟨i, hi⟩ := hrow
  rw [RingHom.map_det]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  rcases hri : r i with ⟨k,l⟩
  rcases hsj : s j with ⟨m,o⟩
  change q (omaComm (omaE a b d y) (r i) (s j)) = 0
  rw [hri, hsj, oma_e_formula]
  have hz : q (d k) = q (d l) := by
    rw [hri] at hi
    by_cases hl : k = l
    · rw [hl]
    · have H : (k = a ∨ k = b) ∧ (l = a ∨ l = b) := by by_contra H; exact hi ⟨hl,H⟩
      rcases H with ⟨rfl|rfl,rfl|rfl⟩ <;> simp_all
  split_ifs <;> simp [hy,hz]

abbrev omaR := Polynomial (Polynomial ℂ)
noncomputable def omaX : omaR := Polynomial.X
noncomputable def omaY : omaR := Polynomial.C Polynomial.X
noncomputable def omaQ : omaR →+* ℂ := (Polynomial.evalRingHom (0 : ℂ)).comp (Polynomial.evalRingHom (0 : Polynomial ℂ))

lemma oma_pvars : Prime omaX ∧ ¬ omaX ∣ omaY ∧ omaY ≠ 0 := by
  refine ⟨Polynomial.prime_X, ?_, by simp [omaY]⟩
  intro h
  have hg := map_dvd (Polynomial.evalRingHom (0 : Polynomial ℂ)) h
  simpa [omaX, omaY] using hg

lemma oma_ddata {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ∃ d : Fin n → omaR, d a - d b = omaX ∧
      omaQ (d a) = omaQ (d b) ∧ omaQ (∏ i : omaGood a b, (d i.val.1 - d i.val.2)) ≠ 0 := by
  classical
  let d : Fin n → omaR := fun i => if i = a then omaX else if i = b then 0 else (i.val + 1 : ℕ)
  let δ : Fin n → ℕ := fun i => if i = a ∨ i = b then 0 else i.val + 1
  have hq (i : Fin n) : omaQ (d i) = (δ i : ℂ) := by
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp [d,δ,ha,hb, Ne.symm hab, omaQ, omaX]
  refine ⟨d, by simp [d,Ne.symm hab], by simp [hq,δ], ?_⟩
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨⟨i,j⟩, hij, hout⟩ _
  change ¬ ((i = a ∨ i = b) ∧ (j = a ∨ j = b)) at hout
  have hne : δ i ≠ δ j := by
    by_cases hi : i = a ∨ i = b <;> by_cases hj : j = a ∨ j = b
    · exact (hout ⟨hi,hj⟩).elim
    · simp [δ,hi,hj]
    · simp [δ,hi,hj]
    · have hn : i.val ≠ j.val := fun e => hij (Fin.ext e)
      simpa [δ, hi,hj] using hn
  rw [map_sub, hq, hq, sub_ne_zero]
  exact fun h => hne (Nat.cast_injective h)

lemma oma_pullback_slice {n : ℕ} {R : CommRingCat.{0}} [IsDomain R] (f : CoordinateRing n →+* R)
    (x y P : R) (p : PrimeSpectrum R) (hp : minorIdeal n ≤ Ideal.comap f p.asIdeal)
    (h1 : ∃ z ∈ minorIdeal n, f z = -x^2 * P) (h2 : ∃ z ∈ minorIdeal n, f z = y^2 * P)
    (ha : IsAffineOpen (regularProductOpen n)) :
    ∃ U : (Spec R).Opens, IsAffineOpen U ∧ p ∉ U ∧ PrimeSpectrum.basicOpen (x*P) ≤ U ∧ PrimeSpectrum.basicOpen (y*P) ≤ U := by
  letI : IsAffine (commutingVariety n) := inferInstanceAs (IsAffine (Spec (CommRingCat.of (CoordinateRing n))))
  let g : Spec R ⟶ commutingVariety n := Spec.map (CommRingCat.ofHom f)
  let U := (TopologicalSpace.Opens.map g.base).obj (regularProductOpen n)
  have hmem (p : PrimeSpectrum R) : p ∈ U ↔ ∃ z : minorIdeal n, f z.val ∉ p.asIdeal := by
    change PrimeSpectrum.comap f p ∈ (⨆ z : minorIdeal n, PrimeSpectrum.basicOpen z.val) ↔ _
    rw [TopologicalSpace.Opens.mem_iSup]
    rfl
  have hsub (w : R) (z : minorIdeal n) (hz : f z.val = -(w^2)*P ∨ f z.val = w^2*P) : PrimeSpectrum.basicOpen (w*P) ≤ U := by
    intro v hv
    apply (hmem v).mpr
    refine ⟨z, ?_⟩
    have hw : w ∉ v.asIdeal := fun h => hv (v.asIdeal.mul_mem_right P h)
    have hP : P ∉ v.asIdeal := fun h => hv (v.asIdeal.mul_mem_left w h)
    have hw2 : w^2 ∉ v.asIdeal := fun h => hw (v.isPrime.mem_of_pow_mem _ h)
    intro hh
    rcases hz with h|h
    · rw [h] at hh
      rcases v.isPrime.mem_or_mem hh with hh|hh
      · exact hw2 (by simpa using v.asIdeal.neg_mem hh)
      · exact hP hh
    · rw [h] at hh
      exact (v.isPrime.mem_or_mem hh).elim hw2 hP
  obtain ⟨z,hz,hzx⟩ := h1
  obtain ⟨w,hw,hwx⟩ := h2
  exact ⟨U, ha.preimage g, fun hpU => by obtain ⟨u,hu⟩ := (hmem p).mp hpU; exact hu (hp u.2), hsub x ⟨z,hz⟩ (Or.inl hzx), hsub y ⟨w,hw⟩ (Or.inr hwx)⟩

lemma oma_not_affine (n : ℕ) (hn : 1 < n) : ¬ IsAffineOpen (regularProductOpen n) := by
  classical
  intro H
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, hn⟩
  have hab : a < b := by change 0 < 1; decide
  obtain ⟨d, hd, hdq, hPq⟩ := oma_ddata a b (ne_of_lt hab)
  let P := ∏ i : omaGood a b, (d i.val.1 - d i.val.2)
  have hP : P ≠ 0 := fun h => hPq ((congrArg omaQ h).trans (map_zero omaQ))
  obtain ⟨f, hf⟩ := oma_minor_eval_aux (omaE a b d omaY) (algebraMap ℂ omaR)
  let p : PrimeSpectrum omaR := ⟨RingHom.ker omaQ, RingHom.ker_isPrime omaQ⟩
  have hp : minorIdeal n ≤ Ideal.comap f p.asIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨r,s⟩,rfl⟩
    change omaQ (f (Ideal.Quotient.mk (commutationIdeal n).radical ((productCommutatorMatrix n).submatrix r s).det)) = 0
    rw [hf]
    exact oma_all_minors_origin omaQ d (by simp [omaQ, omaY]) hdq (ne_of_lt hab) r s
  obtain ⟨r,s,t,u,hx,hy⟩ := oma_chosen_minors hab d omaY
  let m (v w : Fin (n*n-n) ↪ EntryIndex n) := Ideal.Quotient.mk (commutationIdeal n).radical ((productCommutatorMatrix n).submatrix v w).det
  have hm (v w : Fin (n*n-n) ↪ EntryIndex n) : m v w ∈ minorIdeal n := Ideal.subset_span ⟨(v,w),rfl⟩
  obtain ⟨U, hU, hpU, hX, hY⟩ := oma_pullback_slice (R := CommRingCat.of omaR) f omaX omaY P p hp
    ⟨m r s, hm r s, by change f (m r s) = _; rw [show f (m r s) = _ from hf r s, hx, hd]⟩
    ⟨m t u, hm t u, by change f (m t u) = _; rw [show f (m t u) = _ from hf t u, hy]⟩ H
  obtain ⟨g, hg, hg'⟩ := oma_germ_image (R := CommRingCat.of omaR) (U := U) oma_pvars.1 oma_pvars.2.1 oma_pvars.2.2 hP hX hY
  exact oma_obstruct_aux hU hpU hPq g hg hg'

lemma oma_cartier_aff {n : ℕ} {I : Ideal (CoordinateRing n)} (hI : IsCartierComplementIdeal n I) : IsAffineOpen (regularProductOpen n) := by
  classical
  let U := regularProductOpen n
  change IsAffine U.toScheme
  letI : IsAffine (commutingVariety n) := inferInstanceAs (IsAffine (Spec (CommRingCat.of (CoordinateRing n))))
  have hpre (p : PrimeSpectrum (CoordinateRing n)) : p ∈ U ↔ ¬ I ≤ p.asIdeal := by
    change p ∈ (⨆ f : ↥(minorIdeal n), PrimeSpectrum.basicOpen (f : CoordinateRing n)) ↔ _
    rw [TopologicalSpace.Opens.mem_iSup]
    simp only [PrimeSpectrum.mem_basicOpen]
    rw [← not_forall]
    have H : (∀ (f : minorIdeal n), (f : CoordinateRing n) ∈ p.asIdeal) ↔ minorIdeal n ≤ p.asIdeal := Subtype.forall
    rw [H]
    congr 1
    rw [← p.isPrime.radical_le_iff, ← hI.1, p.isPrime.radical_le_iff]
  letI : IsAffineHom U.ι := by
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro p
    obtain ⟨s, hs, a, ha, he⟩ := hI.2 p
    obtain ⟨⟨b, t⟩, hb⟩ := IsLocalization.surj (Submonoid.powers s) a
    have H (r : CoordinateRing n) : IsAffineOpen (X := commutingVariety n) (PrimeSpectrum.basicOpen r) := IsAffineOpen.Spec_basicOpen (R := CommRingCat.of (CoordinateRing n)) r
    have key (q : PrimeSpectrum (CoordinateRing n)) (hsq : s ∉ q.asIdeal) :
        I ≤ q.asIdeal ↔ b ∈ q.asIdeal := by
      have hdis : Disjoint (↑(Submonoid.powers s) : Set (CoordinateRing n)) (↑q.asIdeal : Set (CoordinateRing n)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨k, rfl⟩ hk
        exact hsq (q.isPrime.mem_of_pow_mem _ hk)
      let P := Ideal.map (algebraMap (CoordinateRing n) (Localization.Away s)) q.asIdeal
      have hcom : Ideal.comap (algebraMap (CoordinateRing n) (Localization.Away s)) P = q.asIdeal :=
        IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) (Localization.Away s) q.isPrime hdis
      rw [← hcom, ← Ideal.map_le_iff_le_comap, he, Ideal.span_singleton_le_iff_mem]
      change a ∈ P ↔ algebraMap (CoordinateRing n) (Localization.Away s) b ∈ P
      change a * algebraMap (CoordinateRing n) (Localization.Away s) t.val = algebraMap (CoordinateRing n) (Localization.Away s) b at hb
      rw [← hb]
      exact (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units (Localization.Away s) t)).symm
    refine ⟨PrimeSpectrum.basicOpen s, hs, H s, ?_⟩
    have hEq : (TopologicalSpace.Opens.map U.ι.base).obj (PrimeSpectrum.basicOpen s) =
        (TopologicalSpace.Opens.map U.ι.base).obj (PrimeSpectrum.basicOpen (s * b)) := by
      ext q
      change (s ∉ q.1.asIdeal) ↔ s * b ∉ q.1.asIdeal
      have Hq : ¬ I ≤ q.1.asIdeal := (hpre q.1).mp q.2
      constructor
      · intro hsq hsb
        exact Hq ((key q.1 hsq).mpr ((q.1.isPrime.mem_or_mem hsb).resolve_left hsq))
      · intro hsq hs'
        exact hsq (q.1.asIdeal.mul_mem_right b hs')
    have hle : (PrimeSpectrum.basicOpen (s*b) : (commutingVariety n).Opens) ≤ U := by
      intro q hq
      apply (hpre q).mpr
      intro hi
      exact hq (q.asIdeal.mul_mem_left s ((key q (fun h => hq (q.asIdeal.mul_mem_right b h))).mp hi))
    rw [hEq]
    apply (H (s*b)).preimage_of_isOpenImmersion U.ι
    rw [Scheme.Opens.opensRange_ι]
    exact hle
  exact isAffine_of_isAffineHom U.ι

lemma oma_minor_one : minorIdeal 1 = ⊤ := by
  classical
  let e : Fin (1 * 1 - 1) ↪ EntryIndex 1 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.subset_span
  refine ⟨(e,e), ?_⟩
  simp

lemma oma_one : (IsAffineOpen (regularProductOpen 1) ↔ 1 = 1) ∧
      ((∃ I : Ideal (CoordinateRing 1), IsCartierComplementIdeal 1 I) ↔ 1 = 1) ∧
      (∀ I : Ideal (CoordinateRing 1), IsCartierComplementIdeal 1 I →
        irreducibleComponents ↥(PrimeSpectrum.zeroLocus (I : Set (CoordinateRing 1))) = ∅) := by
  have hu : regularProductOpen 1 = ⊤ := by
    unfold regularProductOpen
    refine top_unique (le_iSup_of_le (⟨1, by simp [oma_minor_one]⟩ : minorIdeal 1) ?_)
    rw [PrimeSpectrum.basicOpen_one]
    exact le_rfl
  refine ⟨⟨fun _ => rfl, fun _ => ?_⟩, ⟨fun _ => rfl, fun _ => ?_⟩, ?_⟩
  · rw [hu]
    exact isAffineOpen_top (Spec (CommRingCat.of (CoordinateRing 1)))
  · refine ⟨⊤, by simp [oma_minor_one], fun p => ⟨1, p.isPrime.one_notMem, 1, ?_, ?_⟩⟩
    · simp
    · rw [Ideal.map_top, Ideal.span_singleton_one]
  · intro I hI
    have h : I = ⊤ := by
      apply (Ideal.eq_top_iff_one _).mpr
      have h1 : (1 : CoordinateRing 1) ∈ I.radical := by rw [hI.1, oma_minor_one, Ideal.radical_top]; trivial
      obtain ⟨k,hk⟩ := h1
      simpa only [one_pow] using hk
    letI : IsEmpty ↥(PrimeSpectrum.zeroLocus (I : Set (CoordinateRing 1))) := ⟨fun ⟨p, hp⟩ => p.isPrime.one_notMem (hp (show 1 ∈ I by simp [h]))⟩
    ext s
    constructor
    · intro hs
      obtain ⟨x, hx⟩ := hs.1.nonempty
      exact isEmptyElim x
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_395155.main := by
  intro n hn
  by_cases h : n = 1
  · subst n
    exact oma_one
  · have hna := oma_not_affine n (by omega)
    refine ⟨⟨fun h => (hna h).elim, fun hn => (h hn).elim⟩, ⟨?_, fun hn => (h hn).elim⟩, ?_⟩
    · rintro ⟨I, hI⟩
      exact (hna (oma_cartier_aff hI)).elim
    · intro I hI
      exact (hna (oma_cartier_aff hI)).elim