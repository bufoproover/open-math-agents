import OMAStatements.S_mo_370534

open OMA.S_mo_370534 RingTheory.Sequence
universe v

namespace OMA.WB
lemma reg_iff {A : Type*} [CommRing A] (l : List A) (r : A) :
    IsSMulRegular (A ⧸ Ideal.ofList l • (⊤ : Submodule A A)) r ↔
      ∀ x : A, r * x ∈ Ideal.ofList l → x ∈ Ideal.ofList l := by
  let N : Submodule A A := Ideal.ofList l • (⊤ : Submodule A A)
  have E : N = (Ideal.ofList l : Submodule A A) := Ideal.mul_top _
  let q : A →ₗ[A] A ⧸ N := N.mkQ
  have hq (x : A) : q x = 0 ↔ x ∈ Ideal.ofList l := by
    change Submodule.Quotient.mk x = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    change x ∈ N ↔ _
    rw [E]
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  change (∀ x : A ⧸ N, r • x = 0 → x = 0) ↔ _
  have hs (x : A) : q (r*x) = r • q x := map_smul q r x
  constructor
  · intro h x hx
    exact (hq x).mp (h (q x) ((hs x) ▸ (hq _).mpr hx))
  · intro h x
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective N x
    change r • q x = 0 → q x = 0
    rw [← hs, hq, hq]
    exact h x

lemma span_X_cancel {σ K : Type*} [DecidableEq σ] [CommRing K] (S : Set σ) {i : σ}
    (hi : i ∉ S) (p : MvPolynomial σ K)
    (hp : MvPolynomial.X i * p ∈ Ideal.span (MvPolynomial.X '' S)) :
    p ∈ Ideal.span (MvPolynomial.X '' S) := by
  rw [mul_comm] at hp
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  have hmem : m + Finsupp.single i 1 ∈ (p * MvPolynomial.X i).support := by
    simpa [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X] using hm
  obtain ⟨j,hj,h⟩ := MvPolynomial.mem_ideal_span_X_image.mp hp _ hmem
  have hne : i ≠ j := fun e => hi (e ▸ hj)
  exact ⟨j,hj,by simpa [Finsupp.single_eq_of_ne hne.symm] using h⟩

lemma ofList_eq_span {A : Type*} [CommRing A] (l : List A) :
    Ideal.ofList l = Ideal.span {x | x ∈ l} := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [Ideal.ofList_cons, ih, ← Ideal.span_union]
    congr 1
    ext x
    simp

abbrev Q := ULift.{v} ℚ
abbrev B := MvPolynomial (Fin 3) Q.{v}
abbrev xs : List (Fin 3) := [0,1,2]

lemma Qhom {S : Type*} [CommRing S] (f g : Q.{v} →+* S) : f = g := by
  let i : ℚ ≃+* Q.{v} := ULift.ringEquiv.symm
  have e : f.comp i.toRingHom = g.comp i.toRingHom := Subsingleton.elim _ _
  apply RingHom.ext
  intro x
  obtain ⟨a,rfl⟩ := i.surjective x
  exact DFunLike.congr_fun e a

lemma X_weak : IsWeaklyRegular B.{v} (xs.map (MvPolynomial.X (R := Q.{v}))) := by
  apply (isWeaklyRegular_iff _ _).mpr
  intro i hi
  apply (reg_iff _ _).mpr
  rw [← List.map_take, ofList_eq_span]
  have eq : {x | x ∈ (xs.take i).map (MvPolynomial.X (R := Q.{v}))} =
      MvPolynomial.X '' {j | j ∈ xs.take i} := by
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  rw [eq]
  simp only [List.getElem_map]
  apply span_X_cancel
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by simp [xs] at hi; omega
  rcases h with h|h|h <;> subst i <;> simp [xs]

noncomputable def ev : B.{v} →+* Q.{v} := MvPolynomial.eval (fun _ => 0)
noncomputable def m : Ideal B.{v} := RingHom.ker ev
instance : m.{v}.IsPrime := RingHom.ker_isPrime ev
abbrev R := Localization.AtPrime m.{v}
noncomputable def f (i : Fin 3) : R.{v} := algebraMap B R (MvPolynomial.X i)

lemma fm (i : Fin 3) : f.{v} i ∈ IsLocalRing.maximalIdeal R := by
  apply (IsLocalization.AtPrime.to_map_mem_maximal_iff R m _).mpr
  change ev (MvPolynomial.X i) = 0
  simp [ev]

lemma weak_map {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] [Module.Flat A S]
    {l : List A} (hl : IsWeaklyRegular A l) : IsWeaklyRegular S (l.map (algebraMap A S)) := by
  have bc : IsBaseChange S (Algebra.linearMap A S) :=
    IsBaseChange.of_equiv (Algebra.TensorProduct.rid A S S).toLinearEquiv (by intro x; simp [Algebra.smul_def])
  exact IsWeaklyRegular.of_flat_of_isBaseChange bc hl

lemma f_reg : IsRegular R.{v} (List.ofFn f) := by
  have hR : IsWeaklyRegular R.{v} ((xs.map (MvPolynomial.X (R := Q.{v}))).map (algebraMap B.{v} R.{v})) := weak_map X_weak
  refine IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R.{v} ?_ ?_
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact fm i
  · have he : List.ofFn f.{v} = (xs.map (MvPolynomial.X (R := Q.{v}))).map (algebraMap B.{v} R.{v}) := by
      simp [List.ofFn_succ, xs, f]
    exact he ▸ hR

lemma dim_lower {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {l : List S} (hl : IsRegular S l) (hm : ∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal S) : ↑l.length ≤ ringKrullDim S := by
  have hp : Ideal.ofList l ≠ ⊤ := by
    apply ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top
    rw [ofList_eq_span, Ideal.span_le]
    exact hm
  letI : Nontrivial (S ⧸ Ideal.ofList l) := Ideal.Quotient.nontrivial_iff.mpr hp
  rw [← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ hl]
  exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial

lemma f_list_mem (x : R.{v}) (hx : x ∈ List.ofFn f) : x ∈ IsLocalRing.maximalIdeal R := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact fm i

lemma R_dim : ringKrullDim R.{v} = 3 := by
  apply le_antisymm
  · let e := IsLocalization.primeSpectrumOrderIso m.primeCompl R.{v}
    have h := Order.krullDim_le_of_strictMono (fun p => (e p).val) (fun a b h => e.strictMono h)
    change ringKrullDim R ≤ ringKrullDim B at h
    simpa using h
  · simpa using dim_lower f_reg.{v} f_list_mem.{v}

lemma R_cm : LocalCohenMacaulay R.{v} :=
  ⟨inferInstance, List.ofFn f, f_reg, f_list_mem, by simpa using R_dim⟩
end OMA.WB

namespace OMA.WC
variable {R : Type*} [CommRing R] (f : Fin 3 → R)
def n (i : Fin 3) : ℕ := ![2,1,3] i
noncomputable abbrev W := weightedAlgebra f n
noncomputable abbrev g (i : Fin 3) : W f := weightedGenerator f n i
abbrev L := Localization.Away (g f 0)
noncomputable abbrev Ch := chart f n (0 : Fin 3)
noncomputable def mk (a : W f) (k : ℕ) : L f := Localization.mk a ⟨g f 0 ^ k, ⟨k, rfl⟩⟩
noncomputable abbrev base : R →+* L f := (algebraMap (W f) (L f)).comp (algebraMap R (W f))
noncomputable def A : L f := mk f (g f 1 ^ 2) 1
noncomputable def B : L f := mk f (g f 1 * g f 2) 2
noncomputable def C : L f := mk f (g f 2 ^ 2) 3
noncomputable def G : Subring (L f) := Subring.closure (Set.range (base f) ∪ {A f, B f, C f})

lemma mk_mul (a b : W f) (k l : ℕ) : mk f a k * mk f b l = mk f (a*b) (k+l) := by
  rw [mk, mk, Localization.mk_mul, mk]
  congr 1
  apply Subtype.ext
  exact (pow_add _ _ _).symm
lemma mk_pow (a : W f) (k j : ℕ) : mk f a k ^ j = mk f (a^j) (k*j) := by
  induction j with
  | zero => simp [mk]
  | succ j ih => rw [pow_succ, ih, mk_mul, pow_succ, Nat.mul_succ]
lemma cancel_g (a : W f) (k l : ℕ) : mk f (a * g f 0 ^ l) (k+l) = mk f a k := by
  rw [← mk_mul]
  have h : mk f (g f 0 ^ l) l = 1 := Localization.mk_self (⟨g f 0 ^ l, l, rfl⟩ : Submonoid.powers (g f 0))
  rw [h,mul_one]
lemma gen_mem (a : W f) (k : ℕ) (c : R)
    (h : (a : Polynomial R) = Polynomial.monomial (k*2) c) : mk f a k ∈ Ch f := by
  apply Subring.subset_closure
  exact ⟨k,a,c,h,rfl⟩
lemma base_mk (r : R) : base f r = mk f (algebraMap R (W f) r) 0 := rfl
lemma base_mem (r : R) : base f r ∈ Ch f := by
  rw [base_mk]
  apply gen_mem f _ _ r
  simp [Polynomial.monomial_zero_left]
lemma A_mem : A f ∈ Ch f := by
  apply gen_mem f _ _ (f 1 ^ 2)
  simp [weightedGenerator, n, pow_two, Polynomial.monomial_mul_monomial]
lemma B_mem : B f ∈ Ch f := by
  apply gen_mem f _ _ (f 1 * f 2)
  simp [weightedGenerator, n, Polynomial.monomial_mul_monomial]
lemma C_mem : C f ∈ Ch f := by
  apply gen_mem f _ _ (f 2 ^ 2)
  simp [weightedGenerator, n, pow_two, Polynomial.monomial_mul_monomial]

lemma G_le : G f ≤ Ch f := by
  apply Subring.closure_le.mpr
  rintro x (⟨r,rfl⟩ | hx)
  · exact base_mem f r
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact A_mem f
    · exact B_mem f
    · exact C_mem f

lemma closure_products (p : Polynomial R)
    (hp : p ∈ Submonoid.closure (Set.range fun i : Fin 3 => (g f i : Polynomial R))) :
    ∃ a b c : ℕ, p = (g f 0 : Polynomial R)^a * (g f 1 : Polynomial R)^b * (g f 2 : Polynomial R)^c := by
  induction hp using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    fin_cases i
    · exact ⟨1,0,0,by simp⟩
    · exact ⟨0,1,0,by simp⟩
    · exact ⟨0,0,1,by simp⟩
  | one => exact ⟨0,0,0,by simp⟩
  | mul x y hx hy hx' hy' =>
    obtain ⟨a,b,c,rfl⟩ := hx'
    obtain ⟨d,e,j,rfl⟩ := hy'
    exact ⟨a+d,b+e,c+j,by simp only [pow_add]; ring⟩

lemma mon_prod (a b c : ℕ) :
    (g f 0 : Polynomial R)^a * (g f 1 : Polynomial R)^b * (g f 2 : Polynomial R)^c =
    Polynomial.monomial (2*a+b+3*c) (f 0 ^ a * f 1 ^ b * f 2 ^ c) := by
  simp [weightedGenerator, n, Polynomial.monomial_pow, Polynomial.monomial_mul_monomial, Nat.mul_comm]

lemma prod_mem (a b c k : ℕ) (h : 2*a+b+3*c = k*2) :
    mk f (g f 0 ^ a * g f 1 ^ b * g f 2 ^ c) k ∈ G f := by
  obtain ⟨e,he⟩ : ∃ e, e ≤ 1 ∧ b%2 = e ∧ c%2 = e := ⟨b%2, by omega, rfl, by omega⟩
  have hb : b = 2*(b/2)+e := by omega
  have hc : c = e+2*(c/2) := by omega
  have hk : k = b/2+2*e+3*(c/2)+a := by omega
  have hA : A f ∈ G f := Subring.subset_closure (Or.inr (by simp))
  have hB : B f ∈ G f := Subring.subset_closure (Or.inr (by simp))
  have hC : C f ∈ G f := Subring.subset_closure (Or.inr (by simp))
  have hG := (G f).mul_mem ((G f).mul_mem ((G f).pow_mem hA (b/2)) ((G f).pow_mem hB e)) ((G f).pow_mem hC (c/2))
  simp only [A,B,C,mk_pow,mk_mul,one_mul] at hG
  rw [← cancel_g f _ _ a, ← hk] at hG
  convert hG using 2
  simp only [← pow_mul, mul_pow]
  rw [show g f 0 ^ a * g f 1 ^ b * g f 2 ^ c = g f 1 ^ b * g f 2 ^ c * g f 0 ^ a by ac_rfl]
  congr 1
  calc
    g f 1 ^ b * g f 2 ^ c = (g f 1 ^ (2*(b/2)) * g f 1 ^ e) * (g f 2 ^ e * g f 2 ^ (2*(c/2))) := by rw [← pow_add, ← pow_add, ← hb, ← hc]
    _ = _ := by ring

lemma coeff_ok (k : ℕ) (p : Polynomial R) (hp : p ∈ W f) :
    ∃ a : W f, (a : Polynomial R) = Polynomial.monomial (k*2) (p.coeff (k*2)) ∧ mk f a k ∈ G f := by
  have hp' : p ∈ Submodule.span R (↑(Submonoid.closure (Set.range fun i : Fin 3 => (g f i : Polynomial R))) : Set (Polynomial R)) := by
    rw [← Algebra.adjoin_eq_span]
    exact hp
  clear hp
  induction hp' using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,b,c,rfl⟩ := closure_products f p hp
    rw [mon_prod f]
    by_cases eq : 2*a+b+3*c = k*2
    · refine ⟨g f 0 ^ a * g f 1 ^ b * g f 2 ^ c, ?_, prod_mem f a b c k eq⟩
      change (g f 0 : Polynomial R)^a * (g f 1 : Polynomial R)^b * (g f 2 : Polynomial R)^c = _
      rw [mon_prod f, eq, Polynomial.coeff_monomial, if_pos rfl]
    · exact ⟨0, by simp [Polynomial.coeff_monomial, eq], by simp [mk, Localization.mk_zero]⟩
  | zero => exact ⟨0, by simp, by simp [mk, Localization.mk_zero]⟩
  | add p q hp hq ihp ihq =>
    obtain ⟨a,ha,ha'⟩ := ihp
    obtain ⟨b,hb,hb'⟩ := ihq
    refine ⟨a+b, ?_, ?_⟩
    · simp [ha,hb]
    · rw [mk, ← Localization.add_mk_self]
      exact (G f).add_mem ha' hb'
  | smul r p hp ih =>
    obtain ⟨a,ha,ha'⟩ := ih
    refine ⟨(algebraMap R (W f)) r*a, ?_, ?_⟩
    · simp [ha, Algebra.smul_def, Polynomial.C_mul_monomial]
    · have H : base f r * mk f a k ∈ G f := (G f).mul_mem (Subring.subset_closure (Or.inl ⟨r, rfl⟩)) ha'
      simpa only [base_mk, mk_mul, zero_add] using H

lemma chart_eq : Ch f = G f := by
  refine le_antisymm ?_ (G_le f)
  apply Subring.closure_le.mpr
  rintro z ⟨k,a,c,ha,rfl⟩
  change (a : Polynomial R) = Polynomial.monomial (k*2) c at ha
  obtain ⟨b,hb,hb'⟩ := coeff_ok f k a a.property
  have eq : b = a := by
    apply Subtype.ext
    simpa [ha, Polynomial.coeff_monomial] using hb
  exact eq ▸ hb'

noncomputable def emb : R →+* Ch f := (base f).codRestrict _ (base_mem f)
noncomputable def aa : Ch f := ⟨A f, A_mem f⟩
noncomputable def bb : Ch f := ⟨B f, B_mem f⟩
noncomputable def cc : Ch f := ⟨C f, C_mem f⟩

lemma gen_ind {P : Ch f → Prop} (hbase : ∀ r, P (emb f r))
    (ha : P (aa f)) (hb : P (bb f)) (hc : P (cc f)) (h0 : P 0) (h1 : P 1)
    (hadd : ∀ x y, P x → P y → P (x+y)) (hneg : ∀ x, P x → P (-x))
    (hmul : ∀ x y, P x → P y → P (x*y)) (x : Ch f) : P x := by
  obtain ⟨x,hx⟩ := x
  have hx' : x ∈ G f := chart_eq f ▸ hx
  change P (⟨x, G_le f hx'⟩ : Ch f)
  clear hx
  induction hx' using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨r,rfl⟩ | hx
    · exact hbase r
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl
      · exact ha
      · exact hb
      · exact hc
  | zero => exact h0
  | one => exact h1
  | add x y hx hy ihx ihy => exact hadd _ _ ihx ihy
  | neg x hx ihx => exact hneg _ ihx
  | mul x y hx hy ihx ihy => exact hmul _ _ ihx ihy

lemma mk_cross {a b : W f} {k l : ℕ} (h : a*g f 0^l = b*g f 0^k) : mk f a k = mk f b l := by
  rw [← cancel_g f a k l, h, Nat.add_comm, cancel_g]

lemma rels :
    base f (f 1) * base f (f 2) = base f (f 0) ^ 2 * B f ∧
    base f (f 2) * base f (f 2) = base f (f 0) ^ 3 * C f ∧
    A f * base f (f 2) = base f (f 0) * (base f (f 1) * B f) ∧
    B f * base f (f 2) = base f (f 0) * (base f (f 1) * C f) := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [base_mk,A,B,C,mk_pow,mk_mul,zero_add,add_zero,zero_mul] <;>
    apply mk_cross <;> apply Subtype.ext <;>
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap,
      Polynomial.algebraMap_apply, ← Polynomial.monomial_zero_left, weightedGenerator,
      n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Polynomial.monomial_mul_monomial, Polynomial.monomial_pow] <;>
    congr 1 <;> simp <;> ring

lemma rel_div : (∀ j, emb f (f 0) ∣ emb f (f j) * emb f (f 2)) ∧
    emb f (f 0) ∣ aa f * emb f (f 2) ∧ emb f (f 0) ∣ bb f * emb f (f 2) := by
  obtain ⟨r1,r2,r3,r4⟩ := rels f
  refine ⟨?_, ⟨emb f (f 1)*bb f, Subtype.ext r3⟩, ⟨emb f (f 1)*cc f, Subtype.ext r4⟩⟩
  intro j
  fin_cases j
  · exact ⟨emb f (f 2),rfl⟩
  · refine ⟨emb f (f 0)*bb f, ?_⟩
    apply Subtype.ext
    change base f (f 1) * base f (f 2) = base f (f 0) * (base f (f 0)*B f)
    rw [r1,pow_two,mul_assoc]
  · refine ⟨emb f (f 0)^2*cc f, ?_⟩
    apply Subtype.ext
    change base f (f 2) * base f (f 2) = base f (f 0) * (base f (f 0)^2*C f)
    rw [r2, ← mul_assoc, ← pow_succ']

lemma chart_domain [IsDomain R] (hf : f 0 ≠ 0) : IsDomain (Ch f) := by
  have hg : g f 0 ≠ 0 := by
    intro he
    have he' := congrArg (fun x : W f => (x : Polynomial R).coeff 2) he
    apply hf
    simpa [weightedGenerator,n,Polynomial.coeff_monomial] using he'
  letI : IsDomain (L f) := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (g f 0)) (L f) (by
    rintro x ⟨k,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hg))
  infer_instance

lemma descend {D F Q : Type*} [CommRing D] [CommRing F] [CommRing Q] (j : D →+* F) (hj : Function.Injective j)
    (v : Q →+* F) (h : ∀ a, v a ∈ j.range) : ∃ w : Q →+* D, ∀ a, j (w a) = v a := by
  let j' : D →+* j.range := j.codRestrict j.range (fun x => ⟨x,rfl⟩)
  let jj : D ≃+* j.range := RingEquiv.ofBijective j'
    ⟨fun _ _ hh => hj (congrArg Subtype.val hh), by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩⟩
  let w : Q →+* D := jj.symm.toRingHom.comp (v.codRestrict j.range h)
  exact ⟨w, fun a => congrArg Subtype.val (jj.apply_symm_apply ⟨v a, h a⟩)⟩

set_option maxHeartbeats 500000 in
lemma exists_E {D : Type*} [CommRing D] [IsDomain D] (inc : R →+* D) (u y z : D)
    (hu : u ≠ 0) (h : ∀ i, inc (f i) = ![u^2,u*y,u^3*z] i) :
    ∃ E : L f →+* D, (∀ r, E (base f r) = inc r) ∧ E (A f) = y^2 ∧ E (B f) = y*z ∧ E (C f) = z^2 := by
  let F := FractionRing D
  let j : D →+* F := algebraMap D F
  have hj : Function.Injective j := IsFractionRing.injective D F
  have hju : j u ≠ 0 := by simpa only [map_zero] using hj.ne hu
  let v : Polynomial R →+* F := Polynomial.eval₂RingHom (j.comp inc) (j u)⁻¹
  have eg (i : Fin 3) : v (g f i) = ![1, j y, j z] i := by
    change Polynomial.eval₂ (j.comp inc) (j u)⁻¹ (Polynomial.monomial (n i) (f i)) = _
    rw [Polynomial.eval₂_monomial, RingHom.comp_apply, h]
    fin_cases i <;> simp [n, hju, mul_assoc, mul_comm]
    rw [mul_left_comm, mul_inv_cancel₀ hju, mul_one]
  have eb (r : R) : v (Polynomial.C r) = j (inc r) := by
    change Polynomial.eval₂ _ _ (Polynomial.C r) = _
    simp
  let V : Subalgebra R (Polynomial R) :=
    { (j.range.comap v) with algebraMap_mem' := fun r => ⟨inc r, (eb r).symm⟩ }
  have hV : W f ≤ V := by
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change v (g f i) ∈ j.range
    rw [eg]
    fin_cases i
    · exact ⟨1,by simp⟩
    · exact ⟨y,rfl⟩
    · exact ⟨z,rfl⟩
  let v' : W f →+* F := v.comp (W f).val.toRingHom
  obtain ⟨w, hw⟩ := descend j hj v' (fun a => hV a.property)
  have edg (i : Fin 3) : w (g f i) = ![1,y,z] i := by
    apply hj
    rw [hw]
    change v (g f i) = _
    rw [eg]
    fin_cases i <;> simp
  have edb (r : R) : w (algebraMap R (W f) r) = inc r := by
    apply hj
    rw [hw]
    exact eb r
  have ed0 : w (g f 0) = 1 := edg 0
  have hun : ∀ t : Submonoid.powers (g f 0), IsUnit (w t) := by
    rintro ⟨_,k,rfl⟩
    simp [ed0]
  let E : L f →+* D := IsLocalization.lift hun
  have em (a : W f) (k : ℕ) : E (mk f a k) = w a := by
    rw [mk, Localization.mk_eq_mk'_apply]
    apply (IsLocalization.lift_mk'_spec (S := L f) hun _ _ _).mpr
    change w a = w ((g f 0)^k) * w a
    simp [ed0]
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro r
    change E (mk f (algebraMap R (W f) r) 0) = _
    rw [em, edb]
  · rw [A, em, map_pow, edg]; rfl
  · rw [B, em, map_mul, edg, edg]; rfl
  · rw [C, em, map_pow, edg]; rfl
end OMA.WC

namespace OMA.WM
open OMA.WB
abbrev K := RatFunc Q.{v}
abbrev D := PowerSeries (PowerSeries K.{v})
noncomputable def u : D.{v} := PowerSeries.X
noncomputable def y : D.{v} := PowerSeries.C PowerSeries.X
noncomputable def z : D.{v} := PowerSeries.C (PowerSeries.C RatFunc.X)
noncomputable def sub : B.{v} →+* D.{v} := MvPolynomial.eval₂Hom (algebraMap Q D) ![u^2, u*y, u^3*z]
lemma sub_X (i : Fin 3) : sub.{v} (MvPolynomial.X i) = ![u^2, u*y, u^3*z] i := by simp [sub]
lemma ev_ne (a : m.{v}.primeCompl) : ev (a:B) ≠ 0 := a.property
noncomputable def res : R.{v} →+* Q.{v} := IsLocalization.lift (M := m.primeCompl) (g := ev) (fun a => isUnit_iff_ne_zero.mpr (ev_ne a))
lemma res_base (p : B.{v}) : res (algebraMap B R p) = ev p := by
  unfold res
  apply IsLocalization.lift_eq
noncomputable def cc : D.{v} →+* PowerSeries K.{v} := PowerSeries.constantCoeff
noncomputable def pi : D.{v} →+* K.{v} := PowerSeries.constantCoeff.comp cc
noncomputable def delta : D.{v} →+ K.{v} := (PowerSeries.constantCoeff (R := K)).toAddMonoidHom.comp (PowerSeries.coeff (R := PowerSeries K) 1).toAddMonoidHom

lemma cc_sub : (cc.{v}).comp sub = (algebraMap Q.{v} (PowerSeries K.{v})).comp ev := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [sub, cc, ev, PowerSeries.algebraMap_apply]
  · intro i
    change cc (sub (MvPolynomial.X i)) = _
    rw [sub_X]
    fin_cases i <;> simp [cc, u, y, z, ev]

lemma sub_unit (a : m.{v}.primeCompl) : IsUnit (sub a) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  have e : cc (sub a) = algebraMap Q (PowerSeries K) (ev a) := DFunLike.congr_fun cc_sub (a:B)
  change IsUnit (cc (sub a))
  rw [e]
  exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (ev_ne a))

noncomputable def inc : R.{v} →+* D.{v} := IsLocalization.lift (g := sub) sub_unit
lemma inc_f (i : Fin 3) : inc.{v} (f i) = ![u^2, u*y, u^3*z] i := by
  rw [f, inc, IsLocalization.lift_eq, sub_X]

lemma delta_mul (a b : D.{v}) : delta (a*b) = pi a * delta b + delta a * pi b := by
  simp [delta, pi, cc, PowerSeries.coeff_one_mul, mul_comm, add_comm]
@[simp] lemma delta_u : delta.{v} u = 1 := by simp [delta,u]
@[simp] lemma delta_y : delta.{v} y = 0 := by simp [delta,y]
@[simp] lemma delta_z : delta.{v} z = 0 := by simp [delta,z]
@[simp] lemma pi_u : pi.{v} u = 0 := by simp [pi,cc,u]
@[simp] lemma pi_y : pi.{v} y = 0 := by simp [pi,cc,y]
@[simp] lemma pi_z : pi.{v} z = RatFunc.X := by simp [pi,cc,z]
lemma cc_u : cc.{v} u = 0 := by simp [cc,u]
lemma cc_y : cc.{v} y = PowerSeries.X := by simp [cc,y]
lemma delta_one : delta.{v} 1 = 0 := by simp [delta]

lemma delta_sub (p : B.{v}) : delta (sub p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [sub, delta, PowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul, delta_mul, hp, zero_mul, add_zero, sub_X]
    have e : delta (![u.{v} ^ 2, u*y, u^3*z] i) = 0 := by fin_cases i <;> simp [pow_succ, delta_mul]
    rw [e,mul_zero]

lemma delta_inc (r : R.{v}) : delta (inc r) = 0 := by
  obtain ⟨⟨a,b⟩,hr⟩ := IsLocalization.surj m.primeCompl r
  have e : delta (inc r) * pi (sub b) = 0 := by
    have h := congrArg (fun x => delta (inc x)) hr
    simp only [map_mul, inc, IsLocalization.lift_eq, delta_mul, delta_sub, mul_zero, zero_add] at h
    exact h
  have hb : pi (sub b) ≠ 0 := (IsUnit.map pi (sub_unit b)).ne_zero
  exact (mul_eq_zero.mp e).resolve_right hb

lemma eval_sq_inj : Function.Injective (Polynomial.eval₂RingHom (algebraMap Q.{v} K.{v}) (RatFunc.X^2)) := by
  let X : Polynomial Q.{v} := Polynomial.X
  have e (p : Polynomial Q.{v}) : Polynomial.eval₂RingHom (algebraMap Q K) (RatFunc.X^2) p =
      algebraMap (Polynomial Q) K (p.comp (X^2)) := by
    change Polynomial.eval₂ _ _ p = algebraMap (Polynomial Q) K (Polynomial.eval₂ Polynomial.C (X^2) p)
    rw [Polynomial.hom_eval₂, map_pow]
    change Polynomial.eval₂ _ _ p = Polynomial.eval₂ _ (((algebraMap (Polynomial Q) K) Polynomial.X)^2) p
    rw [RatFunc.algebraMap_X, Qhom ((algebraMap (Polynomial Q) K).comp Polynomial.C) (algebraMap Q K)]
  intro p q hp
  have he := IsFractionRing.injective (Polynomial Q) K ((e p).symm.trans (hp.trans (e q)))
  have hzero : (p-q).comp (X^2) = 0 := by simp [Polynomial.sub_comp,he]
  have hdeg : ((p-q).comp (X^2)).natDegree = (p-q).natDegree * (X^2).natDegree := Polynomial.natDegree_comp
  rw [hzero] at hdeg
  have hh : (p-q).natDegree = 0 := by simpa [X] using hdeg.symm
  have hc : p-q = Polynomial.C ((p-q).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hh
  conv at hzero => lhs; rw [hc]
  exact sub_eq_zero.mp (hc.trans (by simpa only [Polynomial.C_comp] using hzero))
end OMA.WM

namespace OMA.WF
open OMA.WB

lemma ker_le {S V : Type*} [CommRing S] [CommRing V]
    (emb : R.{v} →+* S) (A B' C : S) (J : Ideal S) (ψ : S →+* V) (res : R.{v} →+* Q.{v})
    (hres : ∀ p : B.{v}, res (algebraMap B R p) = ev p)
    (hgen : ∀ {P : S → Prop}, (∀ r, P (emb r)) → P A → P B' → P C → P 0 → P 1 →
      (∀ x y, P x → P y → P (x+y)) → (∀ x, P x → P (-x)) → (∀ x y, P x → P y → P (x*y)) → ∀ x, P x)
    (hm : ∀ i, emb (f i) ∈ J) (hA : A ∈ J) (hB : B' ∈ J)
    (hJ : J ≤ RingHom.ker ψ)
    (hinj : Function.Injective (Polynomial.eval₂RingHom (((ψ.comp emb).comp (algebraMap B R)).comp MvPolynomial.C) (ψ C))) :
    RingHom.ker ψ ≤ J := by
  let q := Ideal.Quotient.mk J
  let i : Q.{v} →+* S := (emb.comp (algebraMap B R)).comp MvPolynomial.C
  have hbase : q.comp emb = (q.comp i).comp res := by
    apply IsLocalization.ringHom_ext m.primeCompl
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [q,i,hres,ev]
    · intro j
      change q (emb (f j)) = q (i (res (algebraMap B R (MvPolynomial.X j))))
      rw [hres, show ev (MvPolynomial.X j) = 0 by simp [ev], map_zero, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hm j)
  let F := Polynomial.eval₂RingHom (q.comp i) (q C)
  have hF (x : S) : q x ∈ F.range := by
    apply hgen (P := fun x => q x ∈ F.range)
    · intro r
      refine ⟨Polynomial.C (res r), ?_⟩
      change Polynomial.eval₂ _ _ (Polynomial.C (res r)) = _
      rw [Polynomial.eval₂_C]
      exact (DFunLike.congr_fun hbase r).symm
    · rw [show q A = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hA]
      exact F.range.zero_mem
    · rw [show q B' = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hB]
      exact F.range.zero_mem
    · exact ⟨Polynomial.X, by simp [F]⟩
    · simpa only [map_zero] using F.range.zero_mem
    · simpa only [map_one] using F.range.one_mem
    · intro x y hx hy
      simpa only [map_add] using F.range.add_mem hx hy
    · intro x hx
      simpa only [map_neg] using F.range.neg_mem hx
    · intro x y hx hy
      simpa only [map_mul] using F.range.mul_mem hx hy
  let G := Ideal.Quotient.lift J ψ (fun x hx => hJ hx)
  have hGF : G.comp F = Polynomial.eval₂RingHom (ψ.comp i) (ψ C) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [F]
      rfl
    · simp [F]
      rfl
  intro x hx
  obtain ⟨p,hp⟩ := hF x
  have h' := congrArg G hp
  change (G.comp F) p = ψ x at h'
  rw [hGF, show ψ x = 0 from hx] at h'
  have hp0 : p = 0 := hinj (h'.trans (map_zero _).symm)
  rw [hp0, map_zero] at hp
  exact Ideal.Quotient.eq_zero_iff_mem.mp hp.symm

lemma localized_not_regular {S : Type*} [CommRing S] [IsDomain S] (p : Ideal S) [p.IsPrime]
    (a b : S) (ha : a ≠ 0)
    (hJ : ∀ r ∈ p, r*b ∈ Ideal.span {a})
    (hN : ∀ r ∉ p, r*b ∉ Ideal.span {a})
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime p)) :
    ¬ LocalCohenMacaulay (Localization.AtPrime p) := by
  intro h
  let T := Localization.AtPrime p
  let i : S →+* T := algebraMap S T
  have hi : Function.Injective i := IsLocalization.injective T p.primeCompl_le_nonZeroDivisors
  have hA : i a ≠ 0 := fun h => ha (hi (h.trans (map_zero i).symm))
  have hBn : i b ∉ Ideal.span {i a} := by
    intro h
    have e : Ideal.span {i a} = Ideal.map i (Ideal.span {a}) := by rw [Ideal.map_span, Set.image_singleton]
    rw [e] at h
    obtain ⟨⟨⟨x,hx⟩,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl T).mp h
    apply hN s s.property
    rw [mul_comm]
    have h' : b * (s:S) = x := hi (by simpa only [map_mul] using he)
    rwa [h']
  have hM : ∀ r ∈ IsLocalRing.maximalIdeal T, r * i b ∈ Ideal.span {i a} := by
    intro r hr
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p T] at hr
    obtain ⟨⟨⟨x,hx⟩,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl T).mp hr
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (hJ x hx)
    let k : Tˣ := (IsLocalization.map_units T s).unit
    have hk : (k:T) = i s := (IsLocalization.map_units T s).unit_spec
    apply Ideal.mem_span_singleton.mpr
    refine ⟨i q * (↑k⁻¹ : T), ?_⟩
    apply (IsLocalization.map_units T s).mul_right_cancel
    have h' : i x * i b = i a * i q := by simpa only [map_mul] using congrArg i hq
    change r * i b * i ↑s = _
    calc
      r * i b * i ↑s = i x * i b := by rw [mul_right_comm, he]
      _ = i a * i q := h'
      _ = i a * (i q * (↑k⁻¹ : T)) * i ↑s := by rw [← hk, mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨_,l,hl,hm,he⟩ := h
  have hlen : 2 ≤ l.length := by rw [he] at hd; exact_mod_cast hd
  cases l with
  | nil => simp at hlen
  | cons r l =>
    cases l with
    | nil => simp at hlen
    | cons s l =>
      have hw := (isWeaklyRegular_iff T (r::s::l)).mp hl.toIsWeaklyRegular
      have hr := (reg_iff ([] : List T) r).mp (hw 0 (by simp))
      have hs := (reg_iff ([r] : List T) s).mp (hw 1 (by simp))
      have hne : r ≠ 0 := by
        intro hz
        have h1 := hr 1 (by simp [hz])
        simp at h1
      obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp (hM r (hm r (by simp)))
      obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (hM s (hm s (by simp)))
      have ex : s*x = r*y := by
        apply mul_left_cancel₀ hA
        linear_combination r*hy - s*hx
      have hsm : s*x ∈ Ideal.ofList [r] := by
        rw [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, Ideal.mem_span_singleton]
        exact ⟨y,ex⟩
      have hq' : x ∈ Ideal.span {r} := by simpa [Ideal.ofList_cons] using hs x hsm
      obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp hq'
      apply hBn
      exact Ideal.mem_span_singleton.mpr ⟨k, mul_left_cancel₀ hne (by linear_combination hx + i a * hk)⟩

lemma dim_at_le {S : Type*} [CommRing S] (p₀ p₁ p₂ : PrimeSpectrum S) (h01 : p₀ < p₁) (h12 : p₁ < p₂) :
    letI := p₂.isPrime
    2 ≤ ringKrullDim (Localization.AtPrime p₂.asIdeal) := by
  letI := p₂.isPrime
  let I := IsLocalization.primeSpectrumOrderIso p₂.asIdeal.primeCompl (Localization.AtPrime p₂.asIdeal)
  have hh (q : PrimeSpectrum S) (h : q ≤ p₂) : Disjoint (p₂.asIdeal.primeCompl : Set S) (q.asIdeal : Set S) :=
    Set.disjoint_left.mpr fun a ha hb => ha (h hb)
  let q₀ := I.symm ⟨p₀, hh p₀ (h01.le.trans h12.le)⟩
  let q₁ := I.symm ⟨p₁, hh p₁ h12.le⟩
  let q₂ := I.symm ⟨p₂, hh p₂ le_rfl⟩
  have h01' : q₀ < q₁ := I.symm.strictMono h01
  have h12' : q₁ < q₂ := I.symm.strictMono h12
  have h1 : 1 ≤ Order.height q₁ := (le_add_of_nonneg_left (zero_le (a := Order.height q₀))).trans (Order.height_add_one_le h01')
  have h2 : 2 ≤ Order.height q₂ := by
    calc
      (2 : ℕ∞) = 1+1 := by norm_num
      _ ≤ Order.height q₁ + 1 := add_le_add h1 le_rfl
      _ ≤ Order.height q₂ := Order.height_add_one_le h12'
  exact (show (2 : WithBot ℕ∞) ≤ ↑(Order.height q₂) from WithBot.coe_le_coe.mpr h2).trans (Order.height_le_krullDim q₂)

lemma kill_le {S D K : Type*} [CommRing S] [CommRing D] [IsDomain D] [CommRing K] [IsDomain K]
    (e : S →+* D) (pi : D →+* K) (delta : D →+ K) (u z : D) (a b : S)
    (hu : u ≠ 0) (hz : pi z ≠ 0) (hdu : delta u = 1) (hpu : pi u = 0)
    (ha : e a = u^2) (hb : e b = u^3*z) (hde : ∀ x, delta (e x) = 0)
    (hd : ∀ x y, delta (x*y) = pi x * delta y + delta x * pi y)
    (r : S) (hr : r*b ∈ Ideal.span {a}) : r ∈ RingHom.ker (pi.comp e) := by
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp hr
  have he := congrArg e hq
  rw [map_mul, map_mul, ha, hb] at he
  have he' : e r * (u*z) = e q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    linear_combination he
  have hh := congrArg delta he'
  rw [hd, hd u z, hpu, hdu, hde, hde] at hh
  simp only [zero_mul, one_mul, add_zero, zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_right hz

open OMA.WM

set_option maxHeartbeats 500000 in
lemma notCM {S : Type*} [CommRing S] [IsDomain S]
    (i : R.{v} →+* S) (A B' C : S) (e : S →+* D.{v})
    (ebase : ∀ r, e (i r) = inc r) (eA : e A = y^2) (eB : e B' = y*z) (eC : e C = z^2)
    (hgen : ∀ {P : S → Prop}, (∀ r, P (i r)) → P A → P B' → P C → P 0 → P 1 →
      (∀ x y, P x → P y → P (x+y)) → (∀ x, P x → P (-x)) → (∀ x y, P x → P y → P (x*y)) → ∀ x, P x)
    (hM : ∀ j, i (f 0) ∣ i (f j) * i (f 2)) (hA : i (f 0) ∣ A * i (f 2))
    (hB : i (f 0) ∣ B' * i (f 2)) : ¬ CohenMacaulay S := by
  intro H
  let a := i (f 0)
  let b := i (f 2)
  have hu : u.{v} ≠ 0 := PowerSeries.X_ne_zero
  have ea : e a = u^2 := (ebase _).trans (inc_f 0)
  have eb : e b = u^3*z := (ebase _).trans (inc_f 2)
  have ha : a ≠ 0 := fun he => pow_ne_zero 2 hu (ea.symm.trans (he ▸ map_zero e))
  let ψ := pi.comp e
  let p₀ : PrimeSpectrum S := ⟨RingHom.ker e, RingHom.ker_isPrime e⟩
  let p₁ : PrimeSpectrum S := ⟨RingHom.ker (cc.comp e), RingHom.ker_isPrime _⟩
  let p₂ : PrimeSpectrum S := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
  have h01 : p₀ < p₁ := by
    apply lt_of_le_not_ge
    · intro x hx
      change cc (e x) = 0
      rw [show e x = 0 from hx, map_zero]
    · intro hp
      have hma : a ∈ p₁.asIdeal := by change cc (e a) = 0; rw [ea,map_pow,cc_u,zero_pow (by decide)]
      exact pow_ne_zero 2 hu (ea.symm.trans (show e a = 0 from hp hma))
  have h12 : p₁ < p₂ := by
    apply lt_of_le_not_ge
    · intro x hx
      change PowerSeries.constantCoeff (cc (e x)) = 0
      rw [show cc (e x) = 0 from hx, map_zero]
    · intro hp
      have hmA : A ∈ p₂.asIdeal := by change pi (e A) = 0; rw [eA,map_pow,pi_y,zero_pow (by decide)]
      have hnA := hp hmA
      change cc (e A) = 0 at hnA
      rw [eA,map_pow,cc_y] at hnA
      exact pow_ne_zero 2 PowerSeries.X_ne_zero hnA
  let J : Ideal S := Submodule.comap (LinearMap.mulRight S b) (Ideal.span {a} : Submodule S S)
  have hδ : ∀ x : S, delta (e x) = 0 := by
    refine hgen (P := fun x => delta (e x) = 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro r; rw [ebase,delta_inc]
    · simp only [eA, pow_two, delta_mul, delta_y, mul_zero, zero_mul, add_zero]
    · simp only [eB, delta_mul, delta_y, delta_z, mul_zero, zero_mul, add_zero]
    · simp only [eC, pow_two, delta_mul, delta_z, mul_zero, zero_mul, add_zero]
    · rw [map_zero,map_zero]
    · rw [map_one,delta_one]
    · intro x y hx hy; rw [map_add,map_add,hx,hy,add_zero]
    · intro x hx; rw [map_neg,map_neg,hx,neg_zero]
    · intro x y hx hy; rw [map_mul,delta_mul,hx,hy,mul_zero,zero_mul,add_zero]
  have hJ : J ≤ RingHom.ker ψ := fun r hr => kill_le e pi delta u z a b hu
    (by rw [pi_z]; exact RatFunc.X_ne_zero) delta_u pi_u ea eb hδ delta_mul r hr
  have hJ' : p₂.asIdeal ≤ J := by
    apply ker_le i A B' C J ψ res res_base (@hgen)
      (fun j => Ideal.mem_span_singleton.mpr (hM j)) (Ideal.mem_span_singleton.mpr hA) (Ideal.mem_span_singleton.mpr hB) hJ
    have hC : ψ C = RatFunc.X^2 := by change pi (e C) = _; rw [eC,map_pow,pi_z]
    rw [hC, Qhom (((ψ.comp i).comp (algebraMap OMA.WB.B R)).comp MvPolynomial.C) (algebraMap Q K)]
    exact eval_sq_inj
  letI := p₂.isPrime
  exact localized_not_regular p₂.asIdeal a b ha (fun r hr => hJ' hr) (fun r hr hm => hr (hJ hm))
    (dim_at_le p₀ p₁ p₂ h01 h12) (H.2 p₂)

set_option maxHeartbeats 500000 in
lemma counterexample : ¬ CohenMacaulay (WC.Ch f.{v}) := by
  have hu : u.{v} ≠ 0 := PowerSeries.X_ne_zero
  have hf : f.{v} 0 ≠ 0 := by
    intro h
    have e := inc_f.{v} 0
    rw [h,map_zero] at e
    exact pow_ne_zero 2 hu e.symm
  letI : IsDomain (WC.Ch f.{v}) := WC.chart_domain f hf
  obtain ⟨E,hE,EA,EB,EC⟩ := WC.exists_E f inc u y z hu inc_f
  obtain ⟨hM,hA,hB⟩ := WC.rel_div f.{v}
  exact notCM (WC.emb f) (WC.aa f) (WC.bb f) (WC.cc f) (E.comp (WC.Ch f).subtype)
    hE EA EB EC (@WC.gen_ind _ _ f) hM hA hB
end OMA.WF

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370534.main) := by
  intro H
  exact OMA.WF.counterexample ((H OMA.WB.R OMA.WB.R_cm 2 OMA.WB.f OMA.WC.n OMA.WB.fm OMA.WB.f_reg
    (by intro i; fin_cases i <;> decide)).1 0)
