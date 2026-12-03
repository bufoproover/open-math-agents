import OMAStatements.S_mo_453785

open scoped TensorProduct
open OMA.S_mo_453785

namespace OMA.ShimuraProof

variable {B : Type*} [DivisionRing B] [Algebra ℚ B]
variable (s : (ℝ ⊗[ℚ] B) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)

noncomputable abbrev mat : B →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℝ :=
  (s.restrictScalars ℚ).toAlgHom.comp Algebra.TensorProduct.includeRight

lemma mat_inj : Function.Injective (mat s) := (mat s).toRingHom.injective

lemma unitCount (b : Module.Basis (Fin 4) ℚ B) : Countable Bˣ := by
  have : Countable B := ((Finsupp.equivFunOnFinite : (Fin 4 →₀ ℚ) ≃ (Fin 4 → ℚ)).injective.comp b.repr.injective).countable
  exact (Units.val_injective : Function.Injective (fun x : Bˣ => (x : B))).countable

lemma quotExact {α : Type*} {r : α → α → Prop} (hr : Equivalence r)
    {x y : α} (h : Quot.mk r x = Quot.mk r y) : r x y := by
  let I : Setoid α := ⟨r, hr⟩
  exact @Quotient.exact _ I _ _ h

lemma fracScalar (r : ℝ) (h : r ≠ 0) (z : ℂ) :
    fractionalLinear (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r) z = z := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast h
  rw [Algebra.algebraMap_eq_smul_one]
  simp [fractionalLinear, mul_comm (r : ℂ) z, hc]

lemma denomNe (n : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ)
    (h : (fractionalLinear n z).im ≠ 0) :
    (n 1 0 : ℂ) * z + (n 1 1 : ℂ) ≠ 0 := by
  intro he
  exact h (by simp [fractionalLinear, he])

lemma fracMul (m n : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ)
    (h : (fractionalLinear n z).im ≠ 0) :
    fractionalLinear (m * n) z = fractionalLinear m (fractionalLinear n z) := by
  let d : ℂ := (n 1 0 : ℂ) * z + (n 1 1 : ℂ)
  let a : ℂ := (n 0 0 : ℂ) * z + (n 0 1 : ℂ)
  have hd : d ≠ 0 := denomNe n z h
  have aux (i : Fin 2) :
      (m i 0 : ℂ) * (a / d) + (m i 1 : ℂ) =
        ((↑((m * n) i 0) : ℂ) * z + (↑((m * n) i 1) : ℂ)) / d := by
    apply (eq_div_iff hd).2
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
    dsimp [a, d]
    ring
  change _ = ((m 0 0 : ℂ) * (a / d) + (m 0 1 : ℂ)) /
    ((m 1 0 : ℂ) * (a / d) + (m 1 1 : ℂ))
  rw [aux 0, aux 1, div_div_div_cancel_right₀ hd]
  rfl

lemma relEquiv (K : Subgroup (AdelicUnits B)) : Equivalence (doubleCosetRel s K) := by
  constructor
  · intro p
    refine ⟨1, 1, ?_, by simp⟩
    change fractionalLinear (mat s (1 : B)) p.1.val = p.1.val
    rw [map_one]
    simpa using fracScalar 1 one_ne_zero p.1.val
  · rintro p q ⟨g, k, hx, hy⟩
    change fractionalLinear (mat s (g : B)) p.1.val = q.1.val at hx
    refine ⟨g⁻¹, k⁻¹, ?_, ?_⟩
    · have hh : (fractionalLinear (mat s (g : B)) p.1.val).im ≠ 0 := hx ▸ q.1.property
      change fractionalLinear (mat s (↑(g⁻¹) : B)) q.1.val = p.1.val
      rw [← hx, ← fracMul _ _ _ hh, ← map_mul, Units.inv_mul, map_one]
      simpa using fracScalar 1 one_ne_zero p.1.val
    · simp [← hy, mul_assoc]
  · rintro p q r ⟨g, k, hx, hy⟩ ⟨g', k', hx', hy'⟩
    change fractionalLinear (mat s (g : B)) p.1.val = q.1.val at hx
    change fractionalLinear (mat s (g' : B)) q.1.val = r.1.val at hx'
    refine ⟨g' * g, k * k', ?_, ?_⟩
    · have hh : (fractionalLinear (mat s (g : B)) p.1.val).im ≠ 0 := hx ▸ q.1.property
      change fractionalLinear (mat s ((g' : B) * (g : B))) p.1.val = r.1.val
      rw [map_mul, fracMul _ _ _ hh, hx, hx']
    · simp [← hy', ← hy, mul_assoc]

lemma fixedLine (m : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (h : fractionalLinear m ((t : ℂ) + Complex.I) = (t : ℂ) + Complex.I)
    (ht : t ≠ (m 0 0 - m 1 1) / (2 * m 1 0)) :
    m = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (m 0 0) := by
  let z : ℂ := (t : ℂ) + Complex.I
  change fractionalLinear m z = z at h
  have hd := denomNe m z (by rw [h]; simp [z])
  have hp := (div_eq_iff hd).mp h
  have hi := congrArg Complex.im hp
  have hr := congrArg Complex.re hp
  simp [z, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re] at hi hr
  have hc : m 1 0 = 0 := by
    by_contra hn
    apply ht
    apply (eq_div_iff (mul_ne_zero (by norm_num) hn)).2
    linarith
  have ha : m 0 0 = m 1 1 := by simpa [hc] using hi
  have hb : m 0 1 = 0 := by rw [hc, ← ha] at hr; linarith
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hc, hb, ha]

lemma generic (b : Module.Basis (Fin 4) ℚ B) :
    ∃ x : HalfPlanes, ∀ g : Bˣ,
      fractionalLinear (mat s (g : B)) x.val = x.val →
      ∃ r : ℝ, mat s (g : B) = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r := by
  have := unitCount b
  let f (g : Bˣ) : ℝ := (mat s (g : B) 0 0 - mat s (g : B) 1 1) / (2 * mat s (g : B) 1 0)
  have hc : (Set.range f).Countable := Set.countable_range f
  obtain ⟨t, ht⟩ : ∃ t, t ∉ Set.range f := by
    by_contra! ha
    exact Set.not_countable_univ (hc.mono (fun t _ => ha t))
  refine ⟨⟨(t : ℂ) + Complex.I, by simp⟩, ?_⟩
  intro g hg
  exact ⟨_, fixedLine _ t hg (fun he => ht ⟨g, he.symm⟩)⟩

lemma rationalUnit [Algebra.IsCentral ℚ B] (g : Bˣ) (r : ℝ)
    (h : mat s (g : B) = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r) :
    ∃ a : ℚˣ, g = Units.map (algebraMap ℚ B).toMonoidHom a := by
  have hc : (g : B) ∈ Subalgebra.center ℚ B := by
    apply Subalgebra.mem_center_iff.mpr
    intro x
    apply mat_inj s
    rw [map_mul, map_mul, h, Algebra.commutes r (mat s x)]
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff ℚ).mp hc
  have hn : a ≠ 0 := by
    intro he
    exact g.ne_zero (by simp [ha, he])
  refine ⟨Units.mk0 a hn, Units.ext ?_⟩
  exact ha

lemma diagComm (a : ℚˣ) (u : AdelicUnits B) :
    Commute (diagonalUnits (Units.map (algebraMap ℚ B).toMonoidHom a)) u := by
  apply Units.ext
  change (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] FiniteAdelicAlgebra B)
    (algebraMap ℚ B (a : ℚ)) * (u : FiniteAdelicAlgebra B) =
      (u : FiniteAdelicAlgebra B) *
        (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] FiniteAdelicAlgebra B)
          (algebraMap ℚ B (a : ℚ))
  rw [AlgHom.commutes]
  exact Algebra.commutes (a : ℚ) (u : FiniteAdelicAlgebra B)

end OMA.ShimuraProof

open OMA.ShimuraProof

theorem OMA.solution : type_of% @OMA.S_mo_453785.main := by
  intro B _ _ _ b split K hO hC
  ext β
  constructor
  · intro h
    obtain ⟨x, hx⟩ := generic split b
    obtain ⟨g, k, hg, hk⟩ := quotExact (relEquiv split K) (h.2 (x, 1)).symm
    obtain ⟨r, hr⟩ := hx g hg
    obtain ⟨a, ha⟩ := rationalUnit split g r hr
    exact ⟨a, k, by simpa [ha] using hk⟩
  · rintro ⟨a, k, rfl⟩
    let g := Units.map (algebraMap ℚ B).toMonoidHom a
    change diagonalUnits g * (k : AdelicUnits B) ∈ Subgroup.normalizer K ∧ _
    constructor
    · apply (Subgroup.normalizer (K : Set (AdelicUnits B))).mul_mem _ (Subgroup.le_normalizer k.property)
      apply Subgroup.mem_set_normalizer_iff.mpr
      intro u
      have h := (diagComm a u).eq
      change diagonalUnits g * u = u * diagonalUnits g at h
      rw [h, mul_assoc, mul_inv_cancel, mul_one]
    · intro p
      symm
      apply Quot.sound
      refine ⟨g, k, ?_, ?_⟩
      · change fractionalLinear (mat split (algebraMap ℚ B (a : ℚ))) p.1.val = p.1.val
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ ℝ]
        apply fracScalar
        exact (map_ne_zero (algebraMap ℚ ℝ)).mpr a.ne_zero
      · change diagonalUnits g * p.2 * (k : AdelicUnits B) = p.2 * (diagonalUnits g * (k : AdelicUnits B))
        rw [(diagComm a p.2).eq, mul_assoc]