import OMAStatements.S_mo_495775

namespace OMA.S_mo_495775

abbrev J := Fin 2
abbrev P := PairIndex 2
abbrev T := TripleIndex 2
abbrev p : P := (0, 0)
abbrev q : P := (1, 1)
abbrev r : P := (0, 1)
abbrev s : P := (1, 0)

lemma pq : p ≠ q := by decide

abbrev E : CMatrix P := Matrix.single p q 1
abbrev u (z : ℂ) : CSL P := Matrix.SpecialLinearGroup.transvection pq z

lemma u_coe (z : ℂ) : (u z : CMatrix P) = 1 + z • E := by
  rw [Matrix.SpecialLinearGroup.transvection_coe]
  congr 1
  ext i j
  by_cases hi : i = p <;> by_cases hj : j = q <;>
    simp [Matrix.single, hi, hj, eq_comm]

lemma u_add (z w : ℂ) : u (z + w) = u z * u w := by
  apply Subtype.ext
  change (u (z + w) : CMatrix P) = (u z : CMatrix P) * (u w : CMatrix P)
  rw [u_coe, u_coe, u_coe]
  simp [add_mul, mul_add, add_smul]
  abel

lemma u_neg (z : ℂ) : u (-z) = (u z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← u_add, neg_add_cancel]
  exact Matrix.SpecialLinearGroup.transvection_coeff_zero pq

def G : Subgroup (CSL P) where
  carrier := Set.range u
  one_mem' := ⟨0, Matrix.SpecialLinearGroup.transvection_coeff_zero pq⟩
  mul_mem' := by
    rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
    exact ⟨z + w, u_add z w⟩
  inv_mem' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨-z, u_neg z⟩

lemma u_mem (z : ℂ) : u z ∈ G := ⟨z, rfl⟩

lemma u_vec (z : ℂ) (v : P → ℂ) (i : P) :
    (u z : CMatrix P).mulVec v i = v i + if i = p then z * v q else 0 := by
  rw [u_coe, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.single_mulVec]
  by_cases hi : i = p <;> simp [hi]

lemma not_mono : ¬ ActsMonomially G := by
  classical
  rintro ⟨b, hb⟩
  have hq : ∃ i, b i q ≠ 0 := by
    by_contra! hc
    let f : (P → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj q
    have hh : f = 0 := b.ext (by intro i; exact hc i)
    have he := DFunLike.congr_fun hh (Pi.single q 1 : P → ℂ)
    change (Pi.single q 1 : P → ℂ) q = 0 at he
    simp at he
  obtain ⟨i, hi⟩ := hq
  choose σ hσ using fun z => hb (u z) (u_mem z)
  choose c hc he using fun z => hσ z i
  have hinj : Function.Injective (fun z => σ z i) := by
    intro z w hz
    change σ z i = σ w i at hz
    have ezq := congrFun (he z) q
    have ewq := congrFun (he w) q
    rw [u_vec, if_neg pq.symm, add_zero] at ezq ewq
    rw [hz] at ezq
    change b i q = c z * b (σ w i) q at ezq
    change b i q = c w * b (σ w i) q at ewq
    have hne : b (σ w i) q ≠ 0 := by
      intro h
      apply hi
      rw [ewq, h, mul_zero]
    have hcw : c z = c w := mul_right_cancel₀ hne (ezq.symm.trans ewq)
    have hep := congrFun (he z) p
    have hwp := congrFun (he w) p
    rw [u_vec, if_pos rfl] at hep hwp
    rw [hz, hcw] at hep
    exact mul_right_cancel₀ hi (add_left_cancel (hep.trans hwp.symm))
  exact (Finite.of_injective _ hinj).false

lemma left_entry (z : ℂ) (M : CMatrix P) (i j : P) :
    ((u z : CMatrix P) * M) i j = M i j + if i = p then z * M q j else 0 := by
  rw [Matrix.SpecialLinearGroup.transvection_coe, add_mul, one_mul, Matrix.add_apply]
  by_cases h : i = p
  · subst i
    simp
  · simp [h]

lemma right_entry (z : ℂ) (M : CMatrix P) (i j : P) :
    (M * (u z : CMatrix P)) i j = M i j + if j = q then M i p * z else 0 := by
  rw [Matrix.SpecialLinearGroup.transvection_coe, mul_add, mul_one, Matrix.add_apply]
  by_cases h : j = q
  · subst j
    simp
  · simp [h]

lemma minor {h : CSL P} (hh : h ∈ tensorImage 2) :
    (h : CMatrix P) p q * (h : CMatrix P) q p =
      (h : CMatrix P) r s * (h : CMatrix P) s r := by
  obtain ⟨a, b, eq⟩ := hh
  let A : CMatrix J := a
  let B : CMatrix J := b
  have em : (h : CMatrix P) = Matrix.kronecker A B := eq
  rw [em]
  change (A 0 1 * B 0 1) * (A 1 0 * B 1 0) = (A 0 1 * B 1 0) * (A 1 0 * B 0 1)
  ring

lemma corner_zero {H : Subgroup (CSL P)} (ht : (H : Set (CSL P)) ⊆ tensorImage 2)
    (hn : G ≤ Subgroup.normalizer (H : Set (CSL P))) {h : CSL P} (hh : h ∈ H) :
    (h : CMatrix P) q p = 0 := by
  let M : CMatrix P := h
  change M q p = 0
  have hminor (z : ℂ) :
      (M p q + z * M q q + (M p p + z * M q p) * (-z)) * M q p =
        M r s * M s r := by
    have hz := minor (ht ((Subgroup.mem_normalizer_iff.mp (hn (u_mem z)) h).mp hh))
    rw [← u_neg] at hz
    change ((u z : CMatrix P) * M * (u (-z) : CMatrix P)) p q *
      ((u z : CMatrix P) * M * (u (-z) : CMatrix P)) q p =
      ((u z : CMatrix P) * M * (u (-z) : CMatrix P)) r s *
      ((u z : CMatrix P) * M * (u (-z) : CMatrix P)) s r at hz
    simpa only [right_entry, left_entry, if_pos rfl, ite_true, if_neg pq, if_neg pq.symm,
      if_neg (show s ≠ q by decide), if_neg (show r ≠ q by decide),
      if_neg (show s ≠ p by decide), if_neg (show r ≠ p by decide), add_zero] using hz
  have hs : (M q p * M q p) * 2 = 0 := by
    linear_combination - hminor 1 - hminor (-1) + 2 * hminor 0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right (by norm_num))).elim id id

lemma not_first : ¬ ∃ H : Subgroup (CSL P),
    (H : Set (CSL P)) ⊆ tensorImage 2 ∧ ActsIrreducibly H ∧
      G ≤ Subgroup.normalizer (H : Set (CSL P)) := by
  rintro ⟨H, ht, hi, hn⟩
  let U : Submodule ℂ (P → ℂ) :=
    { carrier := {v | ∀ h ∈ H, (h : CMatrix P).mulVec v q = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy h hh
        rw [Matrix.mulVec_add, Pi.add_apply, hx h hh, hy h hh, add_zero]
      smul_mem' := by
        intro c x hx h hh
        rw [Matrix.mulVec_smul, Pi.smul_apply, hx h hh, smul_zero] }
  have hp : (Pi.single p 1 : P → ℂ) ∈ U := by
    intro h hh
    rw [Matrix.mulVec_single_one]
    exact corner_zero ht hn hh
  have hq : (Pi.single q 1 : P → ℂ) ∉ U := by
    intro hq
    have hz := hq (1 : CSL P) H.one_mem
    simp at hz
  rcases hi U (by
    intro h hh
    rw [Module.End.mem_invtSubmodule]
    intro v hv g hg
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    exact hv (g * h) (H.mul_mem hg hh)) with hu | hu
  · rw [hu, Submodule.mem_bot] at hp
    have hz := congrFun hp p
    simp at hz
  · exact hq (hu.symm ▸ Submodule.mem_top)

abbrev lo : T := (p, 0)
abbrev hi : T := (q, 1)

def colFix : Subgroup (CSL T) where
  carrier := {g | (g : CMatrix T).mulVec (Pi.single lo 1) = Pi.single lo 1}
  one_mem' := by
    simp only [Set.mem_setOf_eq, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  mul_mem' := by
    intro g h hg hh
    change (g : CMatrix T).mulVec (Pi.single lo 1) = Pi.single lo 1 at hg
    change (h : CMatrix T).mulVec (Pi.single lo 1) = Pi.single lo 1 at hh
    change ((g : CMatrix T) * (h : CMatrix T)).mulVec (Pi.single lo 1) = Pi.single lo 1
    rw [← Matrix.mulVec_mulVec, hh, hg]
  inv_mem' := by
    intro g hg
    change (g : CMatrix T).mulVec (Pi.single lo 1) = Pi.single lo 1 at hg
    change (↑(g⁻¹) : CMatrix T).mulVec (Pi.single lo 1) = Pi.single lo 1
    conv_lhs => rw [← hg, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

lemma u_col (z : ℂ) (i : P) : (u z : CMatrix P) i p = (1 : CMatrix P) i p := by
  simp [Matrix.SpecialLinearGroup.transvection_coe, pq.symm]

lemma adj_col : adjacentCopies G ⊆ (colFix : Set (CSL T)) := by
  intro v hv
  obtain ⟨g, hg, hv⟩ := hv
  obtain ⟨z, rfl⟩ := hg
  change (v : CMatrix T).mulVec (Pi.single lo 1) = Pi.single lo 1
  rw [Matrix.mulVec_single_one]
  funext x
  obtain ⟨⟨i,j⟩,k⟩ := x
  rcases hv with hv | hv
  · change (v : CMatrix T) ((i,j),k) lo = _
    rw [hv]
    change (u z : CMatrix P) (i,j) p * (1 : CMatrix J) k 0 = _
    rw [u_col]
    by_cases ei : i = 0 <;> by_cases ej : j = 0 <;> by_cases ek : k = 0 <;>
      simp [Matrix.one_apply, ei, ej, ek]
  · change (v : CMatrix T) ((i,j),k) lo = _
    rw [hv]
    change (1 : CMatrix J) i 0 * (u z : CMatrix P) (j,k) p = _
    rw [u_col]
    by_cases ei : i = 0 <;> by_cases ej : j = 0 <;> by_cases ek : k = 0 <;>
      simp [Matrix.one_apply, ei, ej, ek]

lemma not_dense : ¬ @Dense (CSL T)
    (TopologicalSpace.induced (fun v : CSL T => (v : CMatrix T)) inferInstance)
    (Subgroup.closure (adjacentCopies G) : Set (CSL T)) := by
  let : TopologicalSpace (CSL T) := TopologicalSpace.induced (fun v : CSL T => (v : CMatrix T)) inferInstance
  intro hd
  let Z : Set (CSL T) := {g | (g : CMatrix T) hi lo = 0}
  have hc : IsClosed Z :=
    isClosed_eq ((continuous_apply lo).comp ((continuous_apply hi).comp continuous_induced_dom)) continuous_const
  have hsub : (Subgroup.closure (adjacentCopies G) : Set (CSL T)) ⊆ Z := by
    intro g hg
    have hm := Subgroup.mem_closure.mp hg colFix adj_col
    change (g : CMatrix T).mulVec (Pi.single lo 1) = Pi.single lo 1 at hm
    rw [Matrix.mulVec_single_one] at hm
    have hh := congrFun hm hi
    change (g : CMatrix T) hi lo = 0
    exact hh.trans (Pi.single_eq_of_ne (show hi ≠ lo by decide) 1)
  let test := Matrix.SpecialLinearGroup.transvection (show hi ≠ lo by decide) (1 : ℂ)
  have hm := (closure_minimal hsub hc) (hd test)
  change (test : CMatrix T) hi lo = 0 at hm
  simp [test, Matrix.SpecialLinearGroup.transvection_coe, show hi ≠ lo by decide] at hm

end OMA.S_mo_495775

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495775.main) := by
  intro h
  rcases h 2 (by decide) _ OMA.S_mo_495775.not_mono with hf | hd
  · exact OMA.S_mo_495775.not_first hf
  · exact OMA.S_mo_495775.not_dense hd
