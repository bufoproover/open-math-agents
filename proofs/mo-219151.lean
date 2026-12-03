import OMAStatements.S_mo_219151

open MvPolynomial
open scoped BigOperators

namespace OMA.Quad

abbrev P (s : Type) := MvPolynomial s ℂ
abbrev H (s : Type) (d : ℕ) := homogeneousSubmodule s ℂ d
abbrev E (s : Type) (d : ℕ) := {a : s →₀ ℕ // a.degree = d}

instance {s : Type} [Finite s] (d : ℕ) : Finite (E s d) :=
  (Finsupp.finite_of_degree_le (σ := s) d).subset (fun _ h => le_of_eq h) |>.to_subtype

def columns {s : Type} (Q : Set (P s)) (d : ℕ) : Set (P s) :=
  {p | ∃ q ∈ Q, ∃ a : s →₀ ℕ, a.degree = d - 2 ∧ p = monomial a (1 : ℂ) * q}

theorem col_le {s : Type} (Q : Set (P s)) (d : ℕ) (hd : 2 ≤ d)
    (hQ : ∀ q ∈ Q, IsHomogeneous q 2) : Submodule.span ℂ (columns Q d) ≤ H s d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨q,hq,a,ha,rfl⟩
  change IsHomogeneous _ d
  simpa only [Nat.sub_add_cancel hd] using (isHomogeneous_monomial (1 : ℂ) ha).mul (hQ q hq)

theorem test_iff_ideal {s : Type} (Q : Set (P s)) (d : ℕ) (hd : 2 ≤ d)
    (hQ : ∀ q ∈ Q, IsHomogeneous q 2) :
    Submodule.span ℂ (columns Q d) = H s d ↔ H s d ≤ (Ideal.span Q).restrictScalars ℂ := by
  constructor
  · intro he
    rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hq,a,ha,rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hq)
  · intro h
    apply le_antisymm (col_le Q d hd hQ)
    intro p hp
    have hproj (p : P s) (hp : p ∈ Ideal.span Q) :
        homogeneousComponent d p ∈ Submodule.span ℂ (columns Q d) := by
      refine Submodule.closure_induction (p := fun x _ => homogeneousComponent d x ∈ Submodule.span ℂ (columns Q d)) ?_ ?_ ?_ hp
      · simp
      · intro x y hx hy hx' hy'
        simpa only [map_add] using (Submodule.span ℂ (columns Q d)).add_mem hx' hy'
      · intro r q hq
        change homogeneousComponent d (r * q) ∈ _
        induction r using MvPolynomial.induction_on' with
        | add r t hr ht => simpa only [add_mul, map_add] using (Submodule.span ℂ (columns Q d)).add_mem hr ht
        | monomial a c =>
          have hh := (isHomogeneous_monomial c (rfl : a.degree = a.degree)).mul (hQ q hq)
          rw [homogeneousComponent_of_mem hh]
          split_ifs with he
          · have hc : monomial a (1 : ℂ) * q ∈ Submodule.span ℂ (columns Q d) :=
              Submodule.subset_span ⟨q,hq,a,by omega,rfl⟩
            simpa only [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one] using
              (Submodule.span ℂ (columns Q d)).smul_mem c hc
          · exact Submodule.zero_mem _
    simpa only [homogeneousComponent_eq_self hp] using hproj p (h hp)

theorem high {s : Type} (Q : Set (P s)) {d e : ℕ} (hde : d ≤ e)
    (h : H s d ≤ (Ideal.span Q).restrictScalars ℂ) : H s e ≤ (Ideal.span Q).restrictScalars ℂ := by
  change homogeneousSubmodule s ℂ e ≤ _
  rw [← Nat.sub_add_cancel hde, ← homogeneousSubmodule_one_pow, pow_add]
  simp only [homogeneousSubmodule_one_pow]
  apply Submodule.mul_le.mpr
  intro p hp q hq
  exact Ideal.mul_mem_left _ _ (h hq)

theorem some_degree {s : Type} [Finite s] (Q : Set (P s))
    (h : ∀ x : s → ℂ, (∀ q ∈ Q, eval x q = 0) → x = 0) :
    ∃ d : ℕ, 2 ≤ d ∧ H s d ≤ (Ideal.span Q).restrictScalars ℂ := by
  let J : Ideal (P s) := Ideal.span (Set.range (X (R := ℂ) (σ := s)))
  have hJ : J ≤ (Ideal.span Q).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩ x hx
    rw [zeroLocus_span] at hx
    have hx' : x = 0 := h x (by simpa using hx)
    simp [hx']
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ (IsNoetherian.noetherian J)
  have hd' : J ^ (d + 2) ≤ Ideal.span Q := (Ideal.pow_le_pow_right (Nat.le_add_right d 2)).trans hd
  have hle : H s 1 ≤ J.restrictScalars ℂ := by
    change homogeneousSubmodule s ℂ 1 ≤ _
    rw [homogeneousSubmodule_one_eq_span_X]
    exact Submodule.span_le_restrictScalars ℂ (P s) _
  have hpow (m : ℕ) : (H s 1) ^ m ≤ (J.restrictScalars ℂ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      apply Submodule.mul_le.mpr
      intro p hp q hq
      exact Submodule.mul_mem_mul (ih hp) (hle hq)
  refine ⟨d + 2, by omega, ?_⟩
  change homogeneousSubmodule s ℂ (d + 2) ≤ _
  rw [← homogeneousSubmodule_one_pow]
  refine (hpow _).trans ?_
  rw [← Submodule.restrictScalars_pow (by omega : d + 2 ≠ 0)]
  exact hd'

theorem no_zero_of_degree {s : Type} (Q : Set (P s)) (d : ℕ) (hd : 2 ≤ d)
    (h : H s d ≤ (Ideal.span Q).restrictScalars ℂ) :
    ∀ x : s → ℂ, (∀ q ∈ Q, eval x q = 0) → x = 0 := by
  intro x hx
  have hz : x ∈ zeroLocus ℂ (Ideal.span Q) := by
    rw [zeroLocus_span]
    simpa using hx
  funext i
  have he := hz (X i ^ d) (h (isHomogeneous_X_pow i d))
  simpa [pow_eq_zero_iff (by omega : d ≠ 0)] using he

theorem spanning_monomials {s : Type} (d : ℕ) :
    Submodule.span ℂ (Set.range (fun a : E s d => monomial a.val (1 : ℂ))) = H s d := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact isHomogeneous_monomial _ a.property
  · intro p hp
    rw [← support_sum_monomial_coeff p]
    apply Submodule.sum_mem
    intro a ha
    have hd := ((mem_homogeneousSubmodule _ _).mp hp).degree_eq_sum_deg_support ha
    have hda : a.degree = d := by simpa [Finsupp.degree_apply] using hd.symm
    have hm : monomial a (1 : ℂ) ∈ Submodule.span ℂ (Set.range (fun b : E s d => monomial b.val (1 : ℂ))) :=
      Submodule.subset_span (Set.mem_range_self (⟨a,hda⟩ : E s d))
    simpa only [smul_monomial, smul_eq_mul, mul_one] using (Submodule.span ℂ _).smul_mem (coeff a p) hm

theorem finite_family {s : Type} (Q : Set (P s)) (hQ : ∀ q ∈ Q, IsHomogeneous q 2) :
    ∃ v : E s 2 → P s, (∀ i, IsHomogeneous (v i) 2) ∧ Ideal.span (Set.range v) = Ideal.span Q := by
  let S := Submodule.span ℂ Q
  have HS : S ≤ H s 2 := Submodule.span_le.mpr hQ
  obtain ⟨T,hT⟩ := S.exists_isCompl
  let π := S.projection T hT
  let v := fun a : E s 2 => π (monomial a.val (1 : ℂ))
  have hS : Submodule.span ℂ (Set.range v) = S := by
    change Submodule.span ℂ (Set.range (π ∘ _)) = S
    rw [Set.range_comp, ← Submodule.map_span, spanning_monomials]
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ((S.projectionOnto T hT) x).property
    · intro x hx
      exact ⟨x, HS hx, S.projection_apply_left hT ⟨x,hx⟩⟩
  refine ⟨v, fun i => HS (hS ▸ Submodule.subset_span (Set.mem_range_self i)), ?_⟩
  calc
    Ideal.span (Set.range v) = Ideal.span (↑(Submodule.span ℂ (Set.range v)) : Set (P s)) :=
      (Submodule.span_span_of_tower ℂ (P s) _).symm
    _ = Ideal.span Q := by rw [hS]; exact Submodule.span_span_of_tower ℂ (P s) Q

noncomputable def coords {s : Type} [Finite s] (d : ℕ) : H s d ≃ₗ[ℂ] (E s d → ℂ) := by
  classical
  letI := Fintype.ofFinite (E s d)
  refine LinearEquiv.ofBijective
    { toFun := fun p a => coeff a.val p.val
      map_add' := fun p q => by funext a; exact coeff_add _ _ _
      map_smul' := fun c p => by funext a; exact coeff_smul _ _ _ } ?_
  constructor
  · intro p q hpq
    apply Subtype.ext
    ext a
    by_cases ha : a.degree = d
    · exact congrFun hpq ⟨a,ha⟩
    · exact ((mem_homogeneousSubmodule _ _).mp p.property).coeff_eq_zero ha |>.trans
        (((mem_homogeneousSubmodule _ _).mp q.property).coeff_eq_zero ha).symm
  · intro f
    refine ⟨⟨∑ a : E s d, monomial a.val (f a), ?_⟩, ?_⟩
    · exact (H s d).sum_mem (fun a _ => isHomogeneous_monomial _ a.property)
    · funext a
      change coeff a.val (∑ b : E s d, monomial b.val (f b)) = f a
      have he (b : E s d) : b.val = a.val ↔ b = a := ⟨Subtype.ext, congrArg Subtype.val⟩
      simp [coeff_sum, coeff_monomial, he]

theorem matrix_cert {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix ι κ ℂ) :
    Submodule.span ℂ (Set.range M.col) = ⊤ ↔ ∃ B : Matrix κ ι ℂ, (M * B).det ≠ 0 := by
  classical
  rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
  constructor
  · intro h
    choose f hf using h
    let B : Matrix κ ι ℂ := Matrix.of (fun k i => f (Pi.single i 1) k)
    have he : M * B = 1 := by
      ext i j
      exact congrFun (hf (Pi.single j 1)) i |>.trans (by simp [Matrix.one_apply, Pi.single_apply])
    exact ⟨B, by simp [he]⟩
  · rintro ⟨B,hB⟩ y
    have hu : IsUnit (M * B) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB)
    obtain ⟨u,hu⟩ := hu
    let z := (↑u⁻¹ : Matrix ι ι ℂ).mulVec y
    refine ⟨B.mulVec z, ?_⟩
    change M.mulVec (B.mulVec ((↑u⁻¹ : Matrix ι ι ℂ).mulVec y)) = y
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]

abbrev A (s : Type) := P (E s 2 × E s 2)
abbrev K (s : Type) (d : ℕ) := E s 2 × E s (d - 2)

noncomputable def generic (s : Type) [Finite s] (i : E s 2) : MvPolynomial s (A s) := by
  letI := Fintype.ofFinite (E s 2)
  exact ∑ a : E s 2, monomial a.val (X (i,a))

def specializeAt {s : Type} (v : E s 2 → P s) : A s →+* ℂ :=
  eval (fun ab : E s 2 × E s 2 => coeff ab.2.val (v ab.1))

theorem specialize {s : Type} [Finite s] (v : E s 2 → P s) (hv : ∀ i, IsHomogeneous (v i) 2) (i : E s 2) :
    MvPolynomial.map (specializeAt v) (generic s i) = v i := by
  classical
  unfold generic
  rw [map_sum]
  simp only [map_monomial, specializeAt, eval_X]
  ext a
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases ha : a.degree = 2
  · have he (b : E s 2) : b.val = a ↔ b = ⟨a,ha⟩ :=
      ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
    simp [he]
  · rw [(hv i).coeff_eq_zero ha]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : b.val ≠ a := fun h => ha (h ▸ b.property)
    simp [hb']

noncomputable def gmatrix (s : Type) [Finite s] (d : ℕ) : Matrix (E s d) (K s d) (A s) :=
  Matrix.of (fun a b => coeff a.val (monomial b.2.val 1 * generic s b.1))

noncomputable def smatrix {s : Type} (d : ℕ) (v : E s 2 → P s) : Matrix (E s d) (K s d) ℂ :=
  Matrix.of (fun a b => coeff a.val (monomial b.2.val (1 : ℂ) * v b.1))

noncomputable def cert (s : Type) [Finite s] (d : ℕ) (B : Matrix (K s d) (E s d) ℂ) : A s := by
  letI := Classical.decEq (E s d)
  letI := Fintype.ofFinite (E s d)
  letI := Fintype.ofFinite (K s d)
  exact (gmatrix s d * B.map C).det

theorem det_product_eval {R T ι κ : Type} [CommRing R] [CommRing T] [DecidableEq ι]
    [Fintype ι] [Fintype κ] (f : R →+* T) (M : Matrix ι κ R) (B : Matrix κ ι R)
    (M' : Matrix ι κ T) (B' : Matrix κ ι T) (hM : M.map f = M') (hB : B.map f = B') :
    f (M * B).det = (M' * B').det := by
  rw [f.map_det]
  change ((M * B).map f).det = _
  rw [Matrix.map_mul, hM, hB]

theorem gmatrix_map {s : Type} [Finite s] (d : ℕ) (v : E s 2 → P s) (hv : ∀ i, IsHomogeneous (v i) 2) :
    (gmatrix s d).map (specializeAt v) = smatrix d v := by
  ext a b
  change specializeAt v (coeff a.val (monomial b.2.val 1 * generic s b.1)) = _
  rw [← coeff_map, map_mul, map_monomial, map_one, specialize v hv]
  rfl

set_option maxHeartbeats 1000000 in
theorem cert_eval {s : Type} [Finite s] (d : ℕ) (v : E s 2 → P s) (hv : ∀ i, IsHomogeneous (v i) 2)
    (B : Matrix (K s d) (E s d) ℂ) :
    letI := Classical.decEq (E s d)
    letI := Fintype.ofFinite (E s d)
    letI := Fintype.ofFinite (K s d)
    specializeAt v (cert s d B) = (smatrix d v * B).det := by
  letI := Classical.decEq (E s d)
  letI := Fintype.ofFinite (E s d)
  letI := Fintype.ofFinite (K s d)
  have hB : (B.map C).map (specializeAt v) = B := by
    ext a b
    change specializeAt v (C (B a b)) = B a b
    exact eval_C _
  exact det_product_eval (specializeAt v) (gmatrix s d) (B.map C) (smatrix d v) B (gmatrix_map d v hv) hB

theorem col_rank {s : Type} [Finite s] (d : ℕ) (hd : 2 ≤ d) (v : E s 2 → P s)
    (hv : ∀ i, IsHomogeneous (v i) 2) :
    Submodule.span ℂ (columns (Set.range v) d) = H s d ↔
    Submodule.span ℂ (Set.range (smatrix d v).col) = ⊤ := by
  let w : K s d → H s d := fun b => ⟨monomial b.2.val 1 * v b.1, by
    change IsHomogeneous _ d
    simpa only [Nat.sub_add_cancel hd] using (isHomogeneous_monomial (1 : ℂ) b.2.property).mul (hv b.1)⟩
  have hr : columns (Set.range v) d = Set.range ((H s d).subtype ∘ w) := by
    ext p
    constructor
    · rintro ⟨_,⟨i,rfl⟩,a,ha,rfl⟩
      exact ⟨(i,⟨a,ha⟩),rfl⟩
    · rintro ⟨⟨i,a⟩,rfl⟩
      exact ⟨v i,Set.mem_range_self i,a.val,a.property,rfl⟩
  let c := coords (s := s) d
  change _ ↔ Submodule.span ℂ (Set.range (c ∘ w)) = ⊤
  rw [hr, Set.range_comp, Set.range_comp]
  change Submodule.span ℂ ((H s d).subtype '' Set.range w) = _ ↔
      Submodule.span ℂ (c.toLinearMap '' Set.range w) = _
  rw [← Submodule.map_span, ← Submodule.map_span]
  have hc : Submodule.map c.toLinearMap ⊤ = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr c.surjective
  constructor <;> intro hh
  · have hh' : Submodule.span ℂ (Set.range w) = ⊤ := by
      apply Submodule.map_injective_of_injective (H s d).injective_subtype
      simpa using hh
    rw [hh', hc]
  · have hh' : Submodule.span ℂ (Set.range w) = ⊤ := by
      apply Submodule.map_injective_of_injective c.injective
      rw [hh, hc]
    rw [hh']
    simp

theorem detection {s : Type} [Finite s] (d : ℕ) (hd : 2 ≤ d) (v : E s 2 → P s)
    (hv : ∀ i, IsHomogeneous (v i) 2) :
    H s d ≤ (Ideal.span (Set.range v)).restrictScalars ℂ ↔
      ∃ B : Matrix (K s d) (E s d) ℂ, specializeAt v (cert s d B) ≠ 0 := by
  letI := Classical.decEq (E s d)
  letI := Fintype.ofFinite (E s d)
  letI := Fintype.ofFinite (K s d)
  rw [← test_iff_ideal (Set.range v) d hd (by rintro _ ⟨i,rfl⟩; exact hv i), col_rank d hd v hv, matrix_cert]
  simp only [cert_eval d v hv]

theorem bounded_detection {s : Type} [Finite s] : ∃ N : ℕ,
    ∀ f : A s →+* ℂ, (∃ d, 2 ≤ d ∧ ∃ B : Matrix (K s d) (E s d) ℂ, f (cert s d B) ≠ 0) →
      ∃ d, 2 ≤ d ∧ d ≤ N ∧ ∃ B : Matrix (K s d) (E s d) ℂ, f (cert s d B) ≠ 0 := by
  classical
  let S (k : ℕ) : Set (A s) := {p | ∃ d, 2 ≤ d ∧ d ≤ k ∧ ∃ B, cert s d B = p}
  let I : ℕ →o Ideal (A s) := ⟨fun k => Ideal.span (S k), by
    intro k l hkl
    apply Ideal.span_mono
    rintro p ⟨d,h2,hdk,B,rfl⟩
    exact ⟨d,h2,hdk.trans hkl,B,rfl⟩⟩
  obtain ⟨N,hN⟩ := (monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherianRing (A s))) I
  refine ⟨N, ?_⟩
  rintro f ⟨d,h2,B,hB⟩
  by_contra hn
  have hi : I N ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro p ⟨e,he,heN,D,rfl⟩
    change f (cert s e D) = 0
    by_contra hc
    exact hn ⟨e,he,heN,D,hc⟩
  have hp : cert s d B ∈ I (max N d) := Ideal.subset_span ⟨d,h2,le_max_right _ _,B,rfl⟩
  rw [← hN _ (le_max_left _ _)] at hp
  exact hB (hi hp)

theorem uniform (s : Type) [Finite s] : ∃ d : ℕ, 2 ≤ d ∧
    ∀ Q : Set (P s), (∀ q ∈ Q, IsHomogeneous q 2) →
      ((∀ x : s → ℂ, (∀ q ∈ Q, eval x q = 0) → x = 0) ↔
        Submodule.span ℂ (columns Q d) = H s d) := by
  obtain ⟨N,hN⟩ := bounded_detection (s := s)
  refine ⟨N + 2, by omega, ?_⟩
  intro Q hQ
  rw [test_iff_ideal Q _ (by omega) hQ]
  refine ⟨?_, no_zero_of_degree Q _ (by omega)⟩
  intro hx
  obtain ⟨v,hv,he⟩ := finite_family Q hQ
  obtain ⟨d,hd,hI⟩ := some_degree Q hx
  rw [← he] at hI ⊢
  obtain ⟨e,he2,heN,hB⟩ := hN (specializeAt v) ⟨d,hd,(detection d hd v hv).mp hI⟩
  exact high (Set.range v) (by omega) ((detection e he2 v hv).mpr hB)

end OMA.Quad

theorem OMA.solution : type_of% @OMA.S_mo_219151.main := by
  intro n
  exact OMA.Quad.uniform (Fin (n + 1))