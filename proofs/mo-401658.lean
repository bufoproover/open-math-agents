import OMAStatements.S_mo_401658

namespace OMA
open MonoidAlgebra NumberField Filter
open scoped IsMulCommutative nonZeroDivisors Matrix.Norms.L2Operator

noncomputable def fp {K H : Type*} [Field K] [Group H] [Fintype H] (χ : H →* Kˣ) : MonoidAlgebra K H :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun h => (Fintype.card H : K)⁻¹ * (χ h⁻¹ : K))

@[simp] theorem fp_coeff {K H : Type*} [Field K] [Group H] [Fintype H]
    (χ : H →* Kˣ) (h : H) : (fp χ).coeff h = (Fintype.card H : K)⁻¹ * (χ h⁻¹ : K) := by
  simp [fp]

theorem single_fp {K H : Type*} [Field K] [Group H] [Fintype H]
    (χ : H →* Kˣ) (g : H) (r : K) :
    single g r * fp χ = (r * (χ g : K)) • fp χ := by
  ext h
  simp [coeff_single_mul_apply, mul_comm, mul_left_comm, mul_assoc]

theorem fp_sum {K H : Type*} [Field K] [Group H] [Fintype H]
    (χ : H →* Kˣ) : fp χ = ∑ g : H, single g ((Fintype.card H : K)⁻¹ * (χ g⁻¹ : K)) := by
  classical
  ext h
  simp only [fp_coeff, coeff_sum, coeff_single]
  simp [Finsupp.single_apply]

theorem fp_idem {K H : Type*} [Field K] [CharZero K] [Group H] [Fintype H]
    (χ : H →* Kˣ) : IsIdempotentElem (fp χ) := by
  classical
  have hn : (Fintype.card H : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change fp χ * fp χ = fp χ
  conv_lhs => arg 1; rw [fp_sum χ]
  rw [Finset.sum_mul]
  have hh (g : H) : (Fintype.card H : K)⁻¹ * (χ g⁻¹ : K) * (χ g : K) = (Fintype.card H : K)⁻¹ := by
    rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, mul_one]
  simp only [single_fp, hh, ← Finset.sum_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hn, one_smul]

theorem fp_primitive {K H : Type*} [Field K] [CharZero K] [Group H] [Fintype H]
    (χ : H →* Kˣ) : S_mo_401658.IsPrimitiveIdempotent (fp χ) := by
  classical
  have hn : (Fintype.card H : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, fp_idem χ, ?_⟩
  · intro he
    simpa [hn] using congrArg (fun x : MonoidAlgebra K H => x.coeff 1) he
  have hh (x : MonoidAlgebra K H) : ∃ c : K, x * fp χ = c • fp χ := by
    induction x using MonoidAlgebra.induction_on with
    | of g => exact ⟨_, single_fp χ g 1⟩
    | smul r x hx =>
      obtain ⟨c, hc⟩ := hx
      exact ⟨r * c, by rw [smul_mul_assoc, hc, smul_smul]⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [add_mul, ha, hb, add_smul]⟩
  intro x y hx hy hxy hyx he
  obtain ⟨c, hc⟩ := hh x
  have hx' : x = c • fp χ := by
    calc
      x = x * fp χ := by rw [he, mul_add, hx, hxy, add_zero]
      _ = _ := hc
  by_cases hcz : c = 0
  · exact Or.inl (by simp [hx', hcz])
  · right
    have hh' : fp χ * y = y := by rw [he, add_mul, hxy, hy, zero_add]
    rw [hx', smul_mul_assoc, hh'] at hxy
    exact (smul_eq_zero.mp hxy).resolve_left hcz

theorem fp_expand {K H : Type*} [Field K] [CharZero K] [CommGroup H] [Fintype H]
    [HasEnoughRootsOfUnity K (Monoid.exponent H)] [Fintype (H →* Kˣ)] (a : H) :
    (MonoidAlgebra.of K H) a = ∑ χ : H →* Kˣ, (χ a : K) • fp χ := by
  classical
  have hn : (Fintype.card H : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : Fintype.card (H →* Kˣ) = Fintype.card H := by
    simpa only [Nat.card_eq_fintype_card] using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity H K
  have hs (g : H) (hg : g ≠ 1) : ∑ χ : H →* Kˣ, (χ g : K) = 0 := by
    obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity H K hg
    set s : K := ∑ χ : H →* Kˣ, (χ g : K)
    have hm : (ψ g : K) * s = s := by
      simp only [s, Finset.mul_sum, ← Units.val_mul]
      exact Equiv.sum_comp (Equiv.mulLeft ψ) (fun χ : H →* Kˣ => (χ g : K))
    have hz : ((ψ g : K) - 1) * s = 0 := by rw [sub_mul, one_mul, hm, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (fun h => hψ (Units.ext (sub_eq_zero.mp h)))
  ext h
  change (single a 1 : MonoidAlgebra K H).coeff h = _
  have hh (χ : H →* Kˣ) : ((χ a : K) • fp χ).coeff h = (Fintype.card H : K)⁻¹ * (χ (a * h⁻¹) : K) := by
    change (χ a : K) * (fp χ).coeff h = _
    rw [fp_coeff, mul_left_comm, ← Units.val_mul, ← map_mul]
  simp only [coeff_single, Finsupp.single_apply, coeff_sum, Finsupp.finsetSum_apply, hh, ← Finset.mul_sum]
  by_cases ha : a = h
  · subst h
    simp [hc, hn]
  · rw [if_neg ha, hs _ (fun he => ha (mul_inv_eq_one.mp he)), mul_zero]

theorem roots_enough {K H : Type*} [Field K] [Group H] [Finite H]
    (h : ∃ ζ : K, IsPrimitiveRoot ζ (Monoid.exponent H)) :
    HasEnoughRootsOfUnity K (Monoid.exponent H) := by
  obtain ⟨z,hz⟩ := h
  letI : NeZero (Monoid.exponent H) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact HasEnoughRootsOfUnity.of_card_le (hz.card_rootsOfUnity.ge)

noncomputable def reg {K G : Type*} [Field K] [Group G] [Fintype G] [DecidableEq G] :
    MonoidAlgebra K G →ₐ[K] Matrix G G K :=
  Algebra.leftMulMatrix ((Finsupp.basisSingleOne : Module.Basis G K (G →₀ K)).map
    (MonoidAlgebra.coeffLinearEquiv K).symm)

@[simp] theorem reg_apply {K G : Type*} [Field K] [Group G] [Fintype G] [DecidableEq G]
    (x : MonoidAlgebra K G) (i j : G) : reg x i j = x.coeff (i * j⁻¹) := by
  simp [reg, Algebra.leftMulMatrix_eq_repr_mul, MonoidAlgebra.coeffLinearEquiv]

noncomputable def cmap {K G : Type*} [Field K] [Group G] (φ : K →+* ℂ) :
    MonoidAlgebra K G →+* MonoidAlgebra ℂ G := MonoidAlgebra.mapRingHom G φ

@[simp] theorem cmap_app {K G : Type*} [Field K] [Group G] (φ : K →+* ℂ)
    (x : MonoidAlgebra K G) (g : G) : (cmap φ x).coeff g = φ (x.coeff g) := by
  simp [cmap]

theorem clear_coeff {K G : Type*} [Field K] [NumberField K] [Group G]
    (S : Subalgebra (RingOfIntegers K) (MonoidAlgebra K G)) [Module.Finite (RingOfIntegers K) S]
    (g : G) : ∃ d : K, d ≠ 0 ∧ ∀ x : S,
      IsLocalization.IsInteger (RingOfIntegers K) (d * (x : MonoidAlgebra K G).coeff g) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := RingOfIntegers K) (M := S)
  let f : S → K := fun x => (x : MonoidAlgebra K G).coeff g
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset
    (RingOfIntegers K)⁰ (s.image f)
  refine ⟨algebraMap (RingOfIntegers K) K d, ?_, ?_⟩
  · intro h
    exact nonZeroDivisors.ne_zero d.property (IsFractionRing.injective (RingOfIntegers K) K (h.trans (map_zero _).symm))
  intro x
  have hx : x ∈ Submodule.span (RingOfIntegers K) (s : Set S) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact hd (f x) (Finset.mem_image_of_mem f hx)
  | zero => simp [IsLocalization.IsInteger]
  | add x y hx hy h1 h2 =>
    change IsLocalization.IsInteger (RingOfIntegers K) (_ * (((x : MonoidAlgebra K G).coeff g) + ((y : MonoidAlgebra K G).coeff g)))
    rw [mul_add]
    exact IsLocalization.isInteger_add h1 h2
  | smul r x hx h =>
    change IsLocalization.IsInteger (RingOfIntegers K) (_ * (r • ((x : MonoidAlgebra K G).coeff g)))
    rw [mul_smul_comm]
    exact IsLocalization.isInteger_smul h

theorem lattice_vanish {K : Type*} [Field K] [NumberField K] (f : ℕ → K)
    (hf : ∀ n, IsLocalization.IsInteger (RingOfIntegers K) (f n))
    (hc : ∀ φ : K →+* ℂ, Tendsto (fun n => φ (f n)) atTop (nhds 0)) :
    ∀ᶠ n in atTop, f n = 0 := by
  let F := fun n => canonicalEmbedding K (f n)
  have ht : Tendsto F atTop (nhds 0) := tendsto_pi_nhds.mpr hc
  let S := (↑(canonicalEmbedding.integerLattice K) ∩ Metric.closedBall 0 1) \ {(0 : (K →+* ℂ) → ℂ)}
  have hS : S.Finite := (canonicalEmbedding.integerLattice.inter_ball_finite K 1).subset Set.sdiff_subset
  have h0 : (0 : (K →+* ℂ) → ℂ) ∈ Sᶜ := by simp [S]
  have he := ht.eventually_mem (hS.isClosed.isOpen_compl.mem_nhds h0)
  have hb := ht.eventually_mem (Metric.closedBall_mem_nhds (0 : (K →+* ℂ) → ℂ) zero_lt_one)
  filter_upwards [he, hb] with n hn hb
  have hi : F n ∈ canonicalEmbedding.integerLattice K := ⟨f n, hf n, rfl⟩
  have hz : F n = 0 := by
    by_contra hnz
    exact hn ⟨⟨hi, hb⟩, hnz⟩
  let φ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  exact φ.injective (by simpa [F] using congrFun hz φ)

theorem nil_of_small {K G : Type*} [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (S : Subalgebra (RingOfIntegers K) (MonoidAlgebra K G)) [Module.Finite (RingOfIntegers K) S]
    (x : S) (hx : ∀ φ : K →+* ℂ, ‖reg (cmap φ (x : MonoidAlgebra K G))‖ < 1) :
    IsNilpotent (x : MonoidAlgebra K G) := by
  have hg (g : G) : ∀ᶠ n : ℕ in atTop, ((x : MonoidAlgebra K G) ^ n).coeff g = 0 := by
    obtain ⟨d, hd, hint⟩ := clear_coeff S g
    let f : ℕ → K := fun n => d * ((x : MonoidAlgebra K G) ^ n).coeff g
    have hf : ∀ n, IsLocalization.IsInteger (RingOfIntegers K) (f n) := fun n => hint (x ^ n)
    have hc (φ : K →+* ℂ) : Tendsto (fun n => φ (f n)) atTop (nhds 0) := by
      have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hx φ)
      have he : Continuous (fun M : Matrix G G ℂ => φ d * M g 1) := by fun_prop
      simpa [f, ← map_pow, Function.comp_def] using (he.tendsto 0).comp ht
    filter_upwards [lattice_vanish f hf hc] with n h
    exact (mul_eq_zero.mp h).resolve_left hd
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr hg).exists
  exact ⟨n, by ext g; simpa using hn g⟩

theorem norm_reflection {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [NormOneClass A]
    (p : A) (hp : IsIdempotentElem p) (hp' : IsSelfAdjoint p) : ‖1 - (p + p)‖ = 1 := by
  change p * p = p at hp
  have h : (1 - (p + p)) * (1 - (p + p)) = 1 := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add, hp]
    abel
  have hs : star (1 - (p + p)) = 1 - (p + p) := by simp [hp'.star_eq]
  have hh : ‖star (1 - (p + p)) * (1 - (p + p))‖ = ‖1 - (p + p)‖ * ‖1 - (p + p)‖ :=
    CStarRing.norm_star_mul_self
  rw [hs, h, norm_one] at hh
  nlinarith [norm_nonneg (1 - (p + p))]

theorem norm_commutator {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [NormOneClass A]
    [NormedSpace ℂ A]
    (p q : A) (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hp' : IsSelfAdjoint p) (hq' : IsSelfAdjoint q) : ‖p * q - q * p‖ < 1 := by
  let u := 1 - (p + p)
  let v := 1 - (q + q)
  have hu : ‖u‖ = 1 := norm_reflection p hp hp'
  have hv : ‖v‖ = 1 := norm_reflection q hq hq'
  have he : u * v - v * u = (4 : ℂ) • (p * q - q * p) := by
    rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
    dsimp [u, v]
    simp only [add_smul, one_smul, sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add]
    abel
  have hb := norm_sub_le (u * v) (v * u)
  rw [he, norm_smul] at hb
  have h1 := norm_mul_le u v
  have h2 := norm_mul_le v u
  rw [hu, hv, mul_one] at h1 h2
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4] at hb
  linarith

theorem skew_nil {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (x : A) (hx : star x = -x) (hn : IsNilpotent x) : x = 0 := by
  obtain ⟨n, hn⟩ := hn
  have H (k : ℕ) (h : x ^ (2 ^ k) = 0) : x = 0 := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      apply ih
      have hs : star (x ^ (2 ^ k)) * x ^ (2 ^ k) = 0 := by
        rw [star_pow, hx, neg_pow, mul_assoc, ← pow_add, ← mul_two, ← pow_succ, h, mul_zero]
      have hh : ‖star (x ^ (2 ^ k)) * x ^ (2 ^ k)‖ = ‖x ^ (2 ^ k)‖ * ‖x ^ (2 ^ k)‖ :=
        CStarRing.norm_star_mul_self
      rw [hs, norm_zero] at hh
      exact norm_eq_zero.mp ((mul_eq_zero.mp hh.symm).elim id id)
  apply H n
  have hle (k : ℕ) : k ≤ 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : 0 < (2 : ℕ) ^ k := by positivity
      rw [pow_succ]
      omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hle n)
  rw [hm, pow_add, hn, zero_mul]

theorem domain_aux {K G : Type*} [Field K] [Group G] (H : Subgroup G)
    (x : MonoidAlgebra K H) (g : H) :
    (mapDomainAlgHom K K H.subtype x).coeff g = x.coeff g := by
  simp [mapDomainAlgHom, mapDomain, Finsupp.mapDomain_apply Subtype.val_injective]

theorem domain_aux' {K G : Type*} [Field K] [Group G] (H : Subgroup G)
    (x : MonoidAlgebra K H) (g : G) (hg : g ∉ H) :
    (mapDomainAlgHom K K H.subtype x).coeff g = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨a,rfl⟩
  exact hg a.property

theorem char_star {K H : Type*} [Field K] [Group H] [Finite H] (φ : K →+* ℂ)
    (χ : H →* Kˣ) (g : H) : star (φ (χ g : K)) = φ (χ g⁻¹ : K) := by
  have h1 : (φ (χ g : K)) ^ orderOf g = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one]
    simp
  have h2 : ‖φ (χ g : K)‖ ^ orderOf g = 1 := by rw [← Complex.norm_pow, h1, norm_one]
  have hn : ‖φ (χ g : K)‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one (orderOf_pos g).ne').mp (h2.trans (one_pow _).symm)
  have hn' : Complex.normSq (φ (χ g : K)) = 1 := by rw [← Complex.sq_norm, hn, one_pow]
  rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, Complex.inv_def, hn']
  simp

theorem fp_selfAdj {K G : Type*} [Field K] [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [Fintype H] (φ : K →+* ℂ) (χ : H →* Kˣ) :
    IsSelfAdjoint (reg (cmap φ (mapDomainAlgHom K K H.subtype (fp χ)))) := by
  let v := mapDomainAlgHom K K H.subtype (fp χ)
  show star (reg (cmap φ v)) = reg (cmap φ v)
  ext i j
  change star (reg (cmap φ v) j i) = reg (cmap φ v) i j
  simp only [reg_apply, cmap_app]
  let g : G := j * i⁻¹
  have hg' : g⁻¹ = i * j⁻¹ := by simp [g]
  rw [← hg']
  by_cases hg : g ∈ H
  · let a : H := ⟨g, hg⟩
    change star (φ (v.coeff (a : G))) = φ (v.coeff ((a⁻¹ : H) : G))
    simp only [v, domain_aux, fp_coeff, map_mul, map_inv₀, map_natCast, star_mul, star_inv₀,
      star_natCast, char_star, inv_inv]
    apply mul_comm
  · have hi : g⁻¹ ∉ H := by simpa using hg
    rw [domain_aux' H (fp χ) g hg, domain_aux' H (fp χ) g⁻¹ hi, map_zero, star_zero]

set_option maxHeartbeats 800000 in
theorem commute_projections {K G : Type*} [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (S : Subalgebra (RingOfIntegers K) (MonoidAlgebra K G)) [Module.Finite (RingOfIntegers K) S]
    (p q : S) (hp : IsIdempotentElem (p : MonoidAlgebra K G)) (hq : IsIdempotentElem (q : MonoidAlgebra K G))
    (hp' : ∀ φ : K →+* ℂ, IsSelfAdjoint (reg (cmap φ (p : MonoidAlgebra K G))))
    (hq' : ∀ φ : K →+* ℂ, IsSelfAdjoint (reg (cmap φ (q : MonoidAlgebra K G)))) :
    Commute (p : MonoidAlgebra K G) (q : MonoidAlgebra K G) := by
  let p₀ : MonoidAlgebra K G := p
  let q₀ : MonoidAlgebra K G := q
  let x : S := p * q - q * p
  have hx : (x : MonoidAlgebra K G) = p₀ * q₀ - q₀ * p₀ := rfl
  have hnil : IsNilpotent (x : MonoidAlgebra K G) := by
    apply nil_of_small S x
    intro φ
    rw [hx, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul]
    exact norm_commutator _ _ ((hp.map (cmap φ)).map reg) ((hq.map (cmap φ)).map reg) (hp' φ) (hq' φ)
  let φ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  let ρ : MonoidAlgebra K G →+* Matrix G G ℂ := reg.toRingHom.comp (cmap φ)
  have hn : IsNilpotent (ρ x) := hnil.map ρ
  have hs : star (ρ x) = -(ρ x) := by
    change star (reg (cmap φ (x : MonoidAlgebra K G))) = -(reg (cmap φ (x : MonoidAlgebra K G)))
    rw [hx]
    dsimp only [p₀, q₀]
    simp only [map_sub, map_mul, star_sub, star_mul, (hp' φ).star_eq, (hq' φ).star_eq, neg_sub]
  have hz := skew_nil (ρ x) hs hn
  have h0 : (x : MonoidAlgebra K G) = 0 := by
    ext g
    have hh := congrArg (fun M : Matrix G G ℂ => M g 1) hz
    change reg (cmap φ (x : MonoidAlgebra K G)) g 1 = 0 at hh
    exact φ.injective (by simpa using hh)
  exact sub_eq_zero.mp (hx.symm.trans h0)

end OMA

open MonoidAlgebra NumberField
open scoped IsMulCommutative Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_mo_401658.main := by
  classical
  intro G _ _ A B _ _ K _ _ hA hB hfin a b
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  letI : HasEnoughRootsOfUnity K (Monoid.exponent A) := roots_enough hA
  letI : HasEnoughRootsOfUnity K (Monoid.exponent B) := roots_enough hB
  letI : Fintype (A →* Kˣ) := Fintype.ofFinite _
  letI : Fintype (B →* Kˣ) := Fintype.ofFinite _
  let S := Algebra.adjoin (RingOfIntegers K)
    (Set.image (⇑(mapDomainAlgHom K K A.subtype)) {e | S_mo_401658.IsPrimitiveIdempotent e} ∪
     Set.image (⇑(mapDomainAlgHom K K B.subtype)) {e | S_mo_401658.IsPrimitiveIdempotent e})
  letI : Module.Finite (RingOfIntegers K) S := hfin
  let P := fun χ : A →* Kˣ => mapDomainAlgHom K K A.subtype (fp χ)
  let Q := fun ψ : B →* Kˣ => mapDomainAlgHom K K B.subtype (fp ψ)
  have hcomm (χ : A →* Kˣ) (ψ : B →* Kˣ) : Commute (P χ) (Q ψ) := by
    have hp : P χ ∈ S := Algebra.subset_adjoin (Or.inl ⟨fp χ, fp_primitive χ, rfl⟩)
    have hq : Q ψ ∈ S := Algebra.subset_adjoin (Or.inr ⟨fp ψ, fp_primitive ψ, rfl⟩)
    exact commute_projections S ⟨P χ, hp⟩ ⟨Q ψ, hq⟩
      ((fp_idem χ).map (mapDomainAlgHom K K A.subtype))
      ((fp_idem ψ).map (mapDomainAlgHom K K B.subtype))
      (fun φ => fp_selfAdj A φ χ) (fun φ => fp_selfAdj B φ ψ)
  have ea : (MonoidAlgebra.of K G) a = ∑ χ : A →* Kˣ, (χ a : K) • P χ := by
    simpa [P, MonoidAlgebra.of, mapDomain_single] using congrArg (mapDomainAlgHom K K A.subtype) (fp_expand (K := K) a)
  have eb : (MonoidAlgebra.of K G) b = ∑ ψ : B →* Kˣ, (ψ b : K) • Q ψ := by
    simpa [Q, MonoidAlgebra.of, mapDomain_single] using congrArg (mapDomainAlgHom K K B.subtype) (fp_expand (K := K) b)
  have hc : Commute ((MonoidAlgebra.of K G) a) ((MonoidAlgebra.of K G) b) := by
    rw [ea, eb]
    apply Commute.sum_left
    intro χ _
    apply Commute.sum_right
    intro ψ _
    change ((_ : K) • P χ) * ((_ : K) • Q ψ) = ((_ : K) • Q ψ) * ((_ : K) • P χ)
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, (hcomm χ ψ).eq, mul_comm (χ a : K) (ψ b : K)]
  exact MonoidAlgebra.of_injective (R := K) (by simpa only [map_mul] using hc.eq)
