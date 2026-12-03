import OMAStatements.S_mo_225190

open OMA.S_mo_225190 MvPolynomial
namespace OMA.Mo225190

abbrev P (ι : Type) := MvPolynomial ι ℂ

def S : Set (Fin 4 → ℂ) := {v | v 2 = v 0 ^ 2 + 1 ∧ v 0 * v 3 = v 2 ^ 2}

lemma memS (v : Fin 4 → ℂ) : v ∈ S ↔
    v 0 ≠ 0 ∧ v 2 = v 0 ^ 2 + 1 ∧ v 3 = v 0 ^ 3 + 2 * v 0 + (v 0)⁻¹ := by
  change (_ ∧ _) ↔ _
  constructor
  · rintro ⟨h, h'⟩
    have hn : v 0 ≠ 0 := by
      intro hz
      rw [hz] at h h'
      norm_num [h] at h'
    refine ⟨hn, h, mul_left_cancel₀ hn ?_⟩
    rw [h', h, mul_add, mul_inv_cancel₀ hn]
    ring
  · rintro ⟨hn, h, h'⟩
    refine ⟨h, ?_⟩
    rw [h, h', mul_add, mul_inv_cancel₀ hn]
    ring

lemma closedS : S = zeroLocus ℂ (vanishingIdeal ℂ S) := by
  refine Set.Subset.antisymm ((le_zeroLocus_iff_le_vanishingIdeal).2 le_rfl) ?_
  intro v hv
  have hp : X 2 - ((X 0 : P (Fin 4)) ^ 2 + 1) ∈ vanishingIdeal ℂ S := by
    rw [mem_vanishingIdeal_iff]
    intro t ht
    simp [((memS t).1 ht).2.1]
  have hq : (X 0 : P (Fin 4)) * X 3 - X 2 ^ 2 ∈ vanishingIdeal ℂ S := by
    rw [mem_vanishingIdeal_iff]
    intro t ht
    have h : t 0 * t 3 = t 2 ^ 2 := ht.2
    simp [h]
  exact ⟨by simpa [sub_eq_zero] using (mem_zeroLocus_iff.mp hv _ hp),
         by simpa [sub_eq_zero] using (mem_zeroLocus_iff.mp hv _ hq)⟩

abbrev Base := P (Fin 2)
abbrev Loc := Localization.Away (X 0 : Base)

noncomputable def bx : Loc := algebraMap Base Loc (X 0)
noncomputable def byy : Loc := algebraMap Base Loc (X 1)
noncomputable def bi : Loc := IsLocalization.Away.invSelf (X 0 : Base)

lemma bxbi : bx * bi = 1 := IsLocalization.Away.mul_invSelf (X 0 : Base)

noncomputable def phi : P (Fin 4) →ₐ[ℂ] Loc :=
  aeval ![bx, byy, bx ^ 2 + 1, bx ^ 3 + 2 * bx + bi]

noncomputable def evLoc (t : Fin 2 → ℂ) (ht : t 0 ≠ 0) : Loc →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom (X 0 : Base) (f := aeval t) (by simpa using isUnit_iff_ne_zero.mpr ht)

instance locDomain : IsDomain Loc := by
  let e := evLoc (fun _ => 1) one_ne_zero
  letI : Nontrivial Loc := domain_nontrivial e (map_zero e) (map_one e)
  exact NoZeroDivisors.to_isDomain _

lemma evLoc_base (t : Fin 2 → ℂ) (ht : t 0 ≠ 0) (p : Base) :
    evLoc t ht (algebraMap Base Loc p) = eval t p := by
  simp [evLoc]

noncomputable def pt (t : Fin 2 → ℂ) : Fin 4 → ℂ :=
  ![t 0, t 1, t 0 ^ 2 + 1, t 0 ^ 3 + 2 * t 0 + (t 0)⁻¹]

lemma evLoc_phi (t : Fin 2 → ℂ) (ht : t 0 ≠ 0) (p : P (Fin 4)) :
    evLoc t ht (phi p) = eval (pt t) p := by
  let e := evLoc t ht
  have h1 : e bx = t 0 := by rw [show e bx = evLoc t ht (algebraMap Base Loc (X 0)) from rfl, evLoc_base]; simp
  have h2 : e byy = t 1 := by rw [show e byy = evLoc t ht (algebraMap Base Loc (X 1)) from rfl, evLoc_base]; simp
  have h3 : e bi = (t 0)⁻¹ := by
    apply mul_left_cancel₀ ht
    rw [mul_inv_cancel₀ ht, ← h1, ← map_mul, bxbi, map_one]
  have he : e.comp phi = aeval (pt t) := by
    ext i
    fin_cases i <;> simp [phi, h1, h2, h3, pt, map_ofNat]
  simpa [aeval_def, eval₂_id] using DFunLike.congr_fun he p

lemma idealS : vanishingIdeal ℂ S = RingHom.ker phi.toRingHom := by
  ext p
  rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
  change (∀ v ∈ S, eval v p = 0) ↔ phi p = 0
  constructor
  · intro h
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (X 0 : Base) (phi p)
    have haz : (X 0 : Base) * a = 0 := by
      apply MvPolynomial.funext
      intro t
      by_cases ht : t 0 = 0
      · simp [ht]
      · have hv : pt t ∈ S := (memS _).2 ⟨ht, rfl, rfl⟩
        have hh := congrArg (evLoc t ht) ha
        simp only [map_mul, map_pow, evLoc_base, evLoc_phi, h _ hv, zero_mul] at hh
        simp [← hh]
    have ha0 : a = 0 := (mul_eq_zero.mp haz).resolve_left (X_ne_zero _)
    rw [ha0, map_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ (fun hz => by
      change bx = 0 at hz
      have hh := bxbi
      rw [hz, zero_mul] at hh
      exact zero_ne_one hh))
  · intro h v hv
    obtain ⟨hn,hz,hw⟩ := (memS v).1 hv
    let t : Fin 2 → ℂ := ![v 0, v 1]
    have ht : t 0 ≠ 0 := hn
    have he : pt t = v := by
      funext i
      fin_cases i <;> simp [pt, t, hz, hw]
    rw [← he, ← evLoc_phi t ht, h, map_zero]

lemma phi_surj : Function.Surjective phi := by
  intro z
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (X 0 : Base) z
  let r : Base →ₐ[ℂ] P (Fin 4) := rename (fun i : Fin 2 => (i.castLE (by norm_num) : Fin 4))
  have he : phi.comp r = IsScalarTower.toAlgHom ℂ Base Loc := by
    ext i
    fin_cases i <;> simp [r, phi, bx, byy, Fin.castLE]
  let ia : P (Fin 4) := X 3 - X 0 ^ 3 - 2 * X 0
  have hi : phi ia = bi := by simp [ia, phi]; ring
  refine ⟨r a * ia ^ n, ?_⟩
  have hea : phi (r a) = algebraMap Base Loc a := DFunLike.congr_fun he a
  rw [map_mul, map_pow, hi, hea, ← ha]
  change z * bx ^ n * bi ^ n = z
  rw [mul_assoc, ← mul_pow, bxbi, one_pow, mul_one]

lemma smoothS : Algebra.Smooth ℂ (CoordinateRing S) := by
  letI : Algebra.Smooth ℂ Base := ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth Base Loc := Algebra.Smooth.of_isLocalization_Away (X 0 : Base)
  letI : Algebra.Smooth ℂ Loc := Algebra.Smooth.comp ℂ Base Loc
  apply Algebra.Smooth.of_equiv (A := Loc)
  symm
  unfold CoordinateRing
  rw [idealS]
  exact Ideal.quotientKerAlgEquivOfSurjective phi_surj

lemma primeS : (vanishingIdeal ℂ S).IsPrime := by
  rw [idealS]
  exact RingHom.ker_isPrime _

noncomputable def graphMap (a b c d : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := ![x 0, x 1, a * x 0 + b * x 1, c * x 0 + d * x 1]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    funext i
    fin_cases i <;> simp <;> ring

lemma graph_inj (a b c d : ℂ) : Function.Injective (graphMap a b c d) := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

noncomputable def G (a b c d : ℂ) : Gr 2 4 :=
  ⟨(graphMap a b c d).range, by
    rw [LinearMap.finrank_range_of_inj (graph_inj a b c d)]
    simp⟩

lemma memG (a b c d : ℂ) (v : Fin 4 → ℂ) : v ∈ (G a b c d).val ↔
    v 2 = a * v 0 + b * v 1 ∧ v 3 = c * v 0 + d * v 1 := by
  change (∃ x, graphMap a b c d x = v) ↔ _
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, h'⟩
    refine ⟨![v 0, v 1], ?_⟩
    funext i
    fin_cases i <;> solve | rfl | exact h.symm | exact h'.symm

lemma rowSpan_pair (A : Fin 2 × Fin 4 → ℂ) :
    rowSpan A = Submodule.span ℂ {fun j => A (0,j), fun j => A (1,j)} := by
  unfold rowSpan
  congr 1
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

def det (A : Fin 2 × Fin 4 → ℂ) (i j : Fin 4) : ℂ := A (0,i) * A (1,j) - A (1,i) * A (0,j)

lemma det_eq {A : Fin 2 × Fin 4 → ℂ} {a b c d : ℂ} (h : rowSpan A = (G a b c d).val) :
    det A 2 1 = a * det A 0 1 := by
  have hm (i : Fin 2) : (fun j => A (i,j)) ∈ (G a b c d).val := by
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hp (i : Fin 2) : A (i,2) = a * A (i,0) + b * A (i,1) := (memG a b c d _).1 (hm i) |>.1
  unfold det
  rw [hp 0, hp 1]
  ring

lemma det_ne {A : Fin 2 × Fin 4 → ℂ} {a b c d : ℂ} (h : rowSpan A = (G a b c d).val) :
    det A 0 1 ≠ 0 := by
  have hb (v : Fin 4 → ℂ) (hv : v ∈ (G a b c d).val) :=
    Submodule.mem_span_pair.mp (rowSpan_pair A ▸ h.symm ▸ hv)
  have h1 : ![1, 0, a, c] ∈ (G a b c d).val := (memG _ _ _ _ _).2 (by simp)
  have h2 : ![0, 1, b, d] ∈ (G a b c d).val := (memG _ _ _ _ _).2 (by simp)
  obtain ⟨p,q,hp⟩ := hb _ h1
  obtain ⟨r,s,hr⟩ := hb _ h2
  have hp0 : p * A (0,0) + q * A (1,0) = 1 := congrFun hp 0
  have hp1 : p * A (0,1) + q * A (1,1) = 0 := congrFun hp 1
  have hr0 : r * A (0,0) + s * A (1,0) = 0 := congrFun hr 0
  have hr1 : r * A (0,1) + s * A (1,1) = 1 := congrFun hr 1
  intro hz
  have hh : (p * s - q * r) * det A 0 1 = 1 := by
    calc
      _ = (p * A (0,0) + q * A (1,0)) * (r * A (0,1) + s * A (1,1)) -
          (p * A (0,1) + q * A (1,1)) * (r * A (0,0) + s * A (1,0)) := by unfold det; ring
      _ = 1 := by simp [hp0,hp1,hr0,hr1]
  rw [hz, mul_zero] at hh
  exact zero_ne_one hh

lemma span_graph (A : Fin 2 × Fin 4 → ℂ) (hr : Module.finrank ℂ ↥(rowSpan A) = 2)
    (h : det A 0 1 ≠ 0) :
    rowSpan A = (G (det A 2 1 / det A 0 1) (det A 0 2 / det A 0 1)
       (det A 3 1 / det A 0 1) (det A 0 3 / det A 0 1)).val := by
  apply Submodule.eq_of_le_of_finrank_le _ (hr.symm ▸ (G _ _ _ _).property.le)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (memG _ _ _ _ _).2
  have hcalc (i : Fin 2) (j : Fin 4) (hi : i = 0 ∨ i = 1) :
      A (i,j) = det A j 1 / det A 0 1 * A (i,0) + det A 0 j / det A 0 1 * A (i,1) := by
    rcases hi with rfl | rfl <;> field_simp [h] <;> unfold det <;> ring
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  exact ⟨hcalc i 2 hi, hcalc i 3 hi⟩

def chartOpen : Set (Gr 2 4) := {L | ∃ a b c d : ℂ, L = G a b c d ∧ a ^ 2 ≠ 4}

noncomputable def detP (i j : Fin 4) : P (Fin 2 × Fin 4) := X (0,i) * X (1,j) - X (1,i) * X (0,j)

lemma preOpen (p : P (Fin 2 × Fin 4)) :
    @IsOpen _ (affineZariski (Fin 2 × Fin 4)) {A | eval A p ≠ 0} := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  refine ⟨Ideal.span {p}, ?_⟩
  ext A
  simp [zeroLocus_span]

lemma chart_isOpen : @IsOpen _ (grassmannZariski 2 4) chartOpen := by
  letI := affineZariski (Fin 2 × Fin 4)
  let M := {A : Fin 2 × Fin 4 → ℂ // Module.finrank ℂ ↥(rowSpan A) = 2}
  let f : M → Gr 2 4 := fun A => ⟨rowSpan A.val, A.property⟩
  change IsOpen (f ⁻¹' chartOpen)
  have he : f ⁻¹' chartOpen = Subtype.val ⁻¹' {A | det A 0 1 ≠ 0 ∧ det A 2 1 ^ 2 - 4 * det A 0 1 ^ 2 ≠ 0} := by
    ext A
    change (∃ a b c d : ℂ, f A = G a b c d ∧ a ^ 2 ≠ 4) ↔ _
    change _ ↔ (det A.val 0 1 ≠ 0 ∧ det A.val 2 1 ^ 2 - 4 * det A.val 0 1 ^ 2 ≠ 0)
    constructor
    · rintro ⟨a,b,c,d,he,ha⟩
      have h := congrArg Subtype.val he
      refine ⟨det_ne h, ?_⟩
      rw [det_eq h]
      have heq : (a * det A.val 0 1) ^ 2 - 4 * det A.val 0 1 ^ 2 = (a ^ 2 - 4) * det A.val 0 1 ^ 2 := by ring
      rw [heq]
      exact mul_ne_zero (sub_ne_zero.mpr ha) (pow_ne_zero _ (det_ne h))
    · rintro ⟨hd, hD⟩
      refine ⟨_, _, _, _, Subtype.ext (span_graph A.val A.property hd), ?_⟩
      intro ha
      apply hD
      field_simp [hd] at ha
      linear_combination ha
  rw [he]
  apply continuous_subtype_val.isOpen_preimage
  have h1 := preOpen (detP 0 1)
  have h2 := preOpen (detP 2 1 ^ 2 - 4 * detP 0 1 ^ 2)
  simpa [detP, det, Set.ofPred_and] using h1.inter h2

noncomputable def lineParam (x a : ℂ) : Fin 4 → P Unit := ![C x, X (), C (a*x), C (a^2*x)]

def param {n : ℕ} {ι : Type} (f : Fin n → P ι) : Set (Fin n → ℂ) :=
  Set.range (fun t : ι → ℂ => fun i => eval t (f i))

lemma param_ideal {n : ℕ} {ι : Type} (f : Fin n → P ι) :
    vanishingIdeal ℂ (param f) = RingHom.ker (aeval f : P (Fin n) →ₐ[ℂ] P ι).toRingHom := by
  have hcomp (t : ι → ℂ) : (aeval t : P ι →ₐ[ℂ] ℂ).comp (aeval f) =
      (aeval (fun i => eval t (f i)) : P (Fin n) →ₐ[ℂ] ℂ) := by
    ext i
    simp [aeval_def]
  have hev (t : ι → ℂ) (p : P (Fin n)) : eval t (aeval f p) =
      eval (fun i => eval t (f i)) p := by
    simpa [aeval_def, eval₂_id] using DFunLike.congr_fun (hcomp t) p
  ext p
  rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
  change (∀ x ∈ param f, eval x p = 0) ↔ aeval f p = 0
  constructor
  · intro h
    apply MvPolynomial.funext
    intro t
    rw [hev, map_zero]
    exact h _ ⟨t, rfl⟩
  · rintro h _ ⟨t, rfl⟩
    rw [← hev, h, map_zero]

lemma lineDim (x a : ℂ) : 1 ≤ ringKrullDim (CoordinateRing (param (lineParam x a))) := by
  let f := lineParam x a
  have he : (aeval f).comp (aeval (fun _ : Unit => (X 1 : P (Fin 4)))) = AlgHom.id ℂ (P Unit) := by
    ext i
    cases i
    simp [f, lineParam]
  have hs : Function.Surjective (aeval f : P (Fin 4) →ₐ[ℂ] P Unit) :=
    fun p => ⟨_, DFunLike.congr_fun he p⟩
  let e : CoordinateRing (param f) ≃ₐ[ℂ] P Unit := by
    unfold CoordinateRing
    rw [param_ideal]
    exact Ideal.quotientKerAlgEquivOfSurjective hs
  exact (show 1 ≤ ringKrullDim (P Unit) by simp).trans_eq e.toRingEquiv.ringKrullDim.symm

lemma dimMono {n : ℕ} {Y Z : Set (Fin n → ℂ)} (h : Y ⊆ Z) :
    ringKrullDim (CoordinateRing Y) ≤ ringKrullDim (CoordinateRing Z) := by
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor (vanishingIdeal_anti_mono h))
    (Ideal.Quotient.factor_surjective _)

lemma dimSingleton {n : ℕ} (v : Fin n → ℂ) : ringKrullDim (CoordinateRing ({v} : Set _)) ≤ 0 := by
  rw [show (0 : WithBot ℕ∞) = ringKrullDim ℂ by simp]
  apply ringKrullDim_le_of_surjective (algebraMap ℂ (CoordinateRing ({v} : Set _)))
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨eval v p, Ideal.Quotient.eq.mpr ?_⟩
  simp [algebraMap_eq]

lemma const_of_roots {Y : Set (Fin 4 → ℂ)} (h : (vanishingIdeal ℂ Y).IsPrime)
    (p : Polynomial ℂ) (hp : p ≠ 0) (hr : ∀ v ∈ Y, p.eval (v 0) = 0) :
    ∃ x : ℂ, ∀ v ∈ Y, v 0 = x := by
  classical
  letI := h
  have hprod : ∏ x ∈ p.roots.toFinset, (X 0 - C x : P (Fin 4)) ∈ vanishingIdeal ℂ Y := by
    rw [mem_vanishingIdeal_iff]
    intro v hv
    rw [map_prod]
    exact Finset.prod_eq_zero (i := v 0) (by simpa using (Polynomial.mem_roots hp).2 (hr v hv)) (by simp)
  obtain ⟨x, _, hx⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
  exact ⟨x, fun v hv => by simpa [sub_eq_zero] using (mem_vanishingIdeal_iff.mp hx v hv)⟩

lemma graph_roots {Y : Set (Fin 4 → ℂ)} (a b c d : ℂ)
    (hy : ∀ v ∈ Y, v ∈ S ∧ v 2 = a * v 0 + b * v 1 ∧ v 3 = c * v 0 + d * v 1)
    (hp : (vanishingIdeal ℂ Y).IsPrime) : ∃ x : ℂ, ∀ v ∈ Y, v 0 = x := by
  by_cases hb : b = 0
  · let p : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1
    apply const_of_roots hp p
    · intro hz
      have h := congrArg (fun q : Polynomial ℂ => q.coeff 2) hz
      norm_num [p, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_one] at h
    · intro v hv
      obtain ⟨⟨hz, _⟩, h1, _⟩ := hy v hv
      simp only [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
      simp [hb] at h1
      linear_combination h1 - hz
  · let p : Polynomial ℂ := Polynomial.C b * Polynomial.X ^ 4 - Polynomial.C d * Polynomial.X ^ 3 +
        Polynomial.C (2*b-b*c+d*a) * Polynomial.X ^ 2 - Polynomial.C d * Polynomial.X + Polynomial.C b
    apply const_of_roots hp p
    · intro hz
      have h := congrArg (fun q : Polynomial ℂ => q.coeff 4) hz
      apply hb
      simp only [p, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at h
      simpa using h
    · intro v hv
      obtain ⟨⟨hz, hw⟩, h1, h2⟩ := hy v hv
      rw [hz] at hw h1
      rw [h2] at hw
      simp only [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      linear_combination -b * hw - d * v 0 * h1

lemma lineSub {x a : ℂ} (hx : x^2 + 1 = a*x) :
    param (lineParam x a) ⊆ linearSection S (G a 0 (a^2) 0) := by
  rintro _ ⟨t, rfl⟩
  refine ⟨(memG _ _ _ _ _).2 ?_, ?_⟩
  · simp [lineParam]
  · change (_ ∧ _)
    constructor
    · simpa [lineParam] using hx.symm
    · simp [lineParam]
      ring

lemma lineLocus {x a : ℂ} (hx : x^2 + 1 = a*x) : G a 0 (a^2) 0 ∈ sectionLocus 2 S :=
  (lineDim x a).trans (dimMono (lineSub hx))

lemma specialSection : linearSection S (G 2 0 4 0) = param (lineParam 1 2) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro v hv
    obtain ⟨h1,h2⟩ := (memG _ _ _ _ _).1 hv.1
    have h3 : v 2 = v 0 ^ 2 + 1 := hv.2.1
    simp at h1 h2
    have hx : v 0 = 1 := by
      have hs : (v 0 - 1)^2 = 0 := by linear_combination h1 - h3
      by_contra hn
      exact pow_ne_zero 2 (sub_ne_zero.mpr hn) hs
    refine ⟨fun _ => v 1, ?_⟩
    funext i
    fin_cases i <;> norm_num [lineParam, hx, h1, h2]
    · change 2 = v 2
      rw [h1, hx, mul_one]
    · change 4 = v 3
      rw [h2, hx, mul_one]
  · have h : (2 : ℂ)^2 = 4 := by norm_num
    simpa only [h] using lineSub (x := 1) (a := 2) (by norm_num)

lemma badChart {a b c d : ℂ} (ha : a^2 ≠ 4)
    (hd : G a b c d ∈ sectionLocus 2 S) :
    ¬ (vanishingIdeal ℂ (linearSection S (G a b c d))).IsPrime := by
  intro hp
  let Y := linearSection S (G a b c d)
  change 1 ≤ ringKrullDim (CoordinateRing Y) at hd
  have hy (v : Fin 4 → ℂ) (hv : v ∈ Y) :
      v ∈ S ∧ v 2 = a * v 0 + b * v 1 ∧ v 3 = c * v 0 + d * v 1 :=
    ⟨hv.2, (memG _ _ _ _ _).1 hv.1⟩
  obtain ⟨x, hx⟩ := graph_roots a b c d hy hp
  have hne : Y.Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    change (vanishingIdeal ℂ Y).IsPrime at hp
    rw [he, vanishingIdeal_empty] at hp
    exact hp.ne_top rfl
  obtain ⟨w,hw⟩ := hne
  have h0 (v : Fin 4 → ℂ) (hv : v ∈ Y) : v 0 = w 0 := (hx v hv).trans (hx w hw).symm
  have h2 (v : Fin 4 → ℂ) (hv : v ∈ Y) : v 2 = w 2 := by
    rw [((memS v).1 (hy v hv).1).2.1, ((memS w).1 (hy w hw).1).2.1, h0 v hv]
  have h3 (v : Fin 4 → ℂ) (hv : v ∈ Y) : v 3 = w 3 := by
    rw [((memS v).1 (hy v hv).1).2.2, ((memS w).1 (hy w hw).1).2.2, h0 v hv]
  have hn : ¬ Y ⊆ {w} := by
    intro hs
    have hh := hd.trans ((dimMono hs).trans (dimSingleton w))
    norm_num at hh
  have hb : b = 0 := by
    by_contra hb
    apply hn
    intro v hv
    have h1 : v 1 = w 1 := by
      apply mul_left_cancel₀ hb
      linear_combination -(hy v hv).2.1 + (hy w hw).2.1 + h2 v hv - a * h0 v hv
    apply Set.mem_singleton_iff.mpr
    funext i
    fin_cases i <;> solve | exact h0 v hv | exact h1 | exact h2 v hv | exact h3 v hv
  have hd' : d = 0 := by
    by_contra hd'
    apply hn
    intro v hv
    have h1 : v 1 = w 1 := by
      apply mul_left_cancel₀ hd'
      linear_combination -(hy v hv).2.2 + (hy w hw).2.2 + h3 v hv - c * h0 v hv
    apply Set.mem_singleton_iff.mpr
    funext i
    fin_cases i <;> solve | exact h0 v hv | exact h1 | exact h2 v hv | exact h3 v hv
  have hw0 := ((memS w).1 (hy w hw).1).1
  have hw2 : w 0 ^ 2 + 1 = a * w 0 := by
    simpa [hb, ((memS w).1 (hy w hw).1).2.1] using (hy w hw).2.1
  have hc : c = a^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hw0)
    have hww := (hy w hw).1.2
    rw [(hy w hw).2.2, hd', zero_mul, add_zero, (hy w hw).2.1, hb, zero_mul, add_zero] at hww
    linear_combination hww
  let u := a - w 0
  have hu : u^2 + 1 = a*u := by dsimp [u]; linear_combination hw2
  let v : Fin 4 → ℂ := ![u, 0, a*u, a^2*u]
  have hv : v ∈ param (lineParam u a) := by
    refine ⟨fun _ => 0, ?_⟩
    funext i
    fin_cases i <;> simp [v, lineParam]
  have hv' : v ∈ Y := by simpa [Y, hb, hd', hc] using lineSub hu hv
  have hsame : a - w 0 = w 0 := h0 v hv'
  apply ha
  have hm : a = 2 * w 0 := by linear_combination hsame
  rw [hm] at hw2 ⊢
  linear_combination -4 * hw2

lemma specialExists : ∃ L : ↥(sectionLocus 2 S),
    (vanishingIdeal ℂ (linearSection S L.val)).IsPrime := by
  have hl : G 2 0 4 0 ∈ sectionLocus 2 S := by
    have h : (2 : ℂ)^2 = 4 := by norm_num
    simpa only [h] using lineLocus (x := 1) (a := 2) (by norm_num)
  refine ⟨⟨_, hl⟩, ?_⟩
  change (vanishingIdeal ℂ (linearSection S (G 2 0 4 0))).IsPrime
  rw [specialSection, param_ideal]
  exact RingHom.ker_isPrime _

lemma notGeneric : ¬ genericallyIrreducible 2 S := by
  letI := grassmannZariski 2 4
  rintro ⟨U, _, hU, hp⟩
  let V : Set (↥(sectionLocus 2 S)) := Subtype.val ⁻¹' chartOpen
  have ho : IsOpen V := continuous_subtype_val.isOpen_preimage _ chart_isOpen
  have hl : G (5/2) 0 ((5/2)^2) 0 ∈ sectionLocus 2 S := lineLocus (x := 2) (by norm_num)
  have hn : V.Nonempty := ⟨⟨_,hl⟩, 5/2,0, (5/2)^2,0,rfl,by norm_num⟩
  obtain ⟨L,hV,hLU⟩ := hU.inter_open_nonempty V ho hn
  obtain ⟨a,b,c,d,he,ha⟩ : ∃ a b c d : ℂ, L.val = G a b c d ∧ a^2 ≠ 4 := hV
  have hL := L.property
  have hh := hp L hLU
  rw [he] at hL hh
  exact badChart ha hL hh

end OMA.Mo225190

open OMA.Mo225190

theorem OMA.solution : type_of% @OMA.S_mo_225190.main := by
  intro h
  exact notGeneric (h 4 2 (by norm_num) S closedS primeS smoothS specialExists)
