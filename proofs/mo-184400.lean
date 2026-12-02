import OMAStatements.S_mo_184400
open Set MeasureTheory OMA.S_mo_184400
namespace Work
variable {B : Type*} [NonUnitalCStarAlgebra B]
lemma fixcore {F : Set B} (hF : ∀ c ∈ F, star c ∈ F) (A : NonUnitalStarSubalgebra ℂ B) (hA : IsClosed (A : Set B)) : ∃ S : NonUnitalStarSubalgebra ℂ B, (∀ x, x ∈ S ↔ x ∈ A ∧ ∀ c ∈ F, c*x ∈ A ∧ x*c ∈ A) ∧ IsClosed (S : Set B) := by
  let S : NonUnitalStarSubalgebra ℂ B := {
    carrier := {x | x ∈ A ∧ ∀ c ∈ F, c*x ∈ A ∧ x*c ∈ A}
    zero_mem' := ⟨A.zero_mem, by simp⟩
    add_mem' := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨A.add_mem hx hy, fun c hc => ?_⟩
      simpa [mul_add, add_mul] using And.intro (A.add_mem (hx' c hc).1 (hy' c hc).1) (A.add_mem (hx' c hc).2 (hy' c hc).2)
    smul_mem' := by
      rintro r x ⟨hx, hx'⟩
      refine ⟨A.smul_mem r hx, fun c hc => ?_⟩
      simpa [mul_smul_comm, smul_mul_assoc] using And.intro (A.smul_mem r (hx' c hc).1) (A.smul_mem r (hx' c hc).2)
    mul_mem' := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨A.mul_mem hx hy, fun c hc => ?_⟩
      simpa [mul_assoc] using And.intro (A.mul_mem (hx' c hc).1 hy) (A.mul_mem hx (hy' c hc).2)
    star_mem' := by
      rintro x ⟨hx, hx'⟩
      refine ⟨A.star_mem' hx, fun c hc => ?_⟩
      have h := And.intro (A.star_mem' (hx' _ (hF c hc)).2) (A.star_mem' (hx' _ (hF c hc)).1)
      simp only [star_mul, star_star] at h
      exact h }
  refine ⟨S, fun x => Iff.rfl, hA.inter ?_⟩
  change IsClosed {x : B | ∀ c ∈ F, c*x ∈ A ∧ x*c ∈ A}
  simp only [setOf_forall]
  apply isClosed_biInter
  intro c _
  exact (hA.preimage (continuous_const.mul continuous_id)).inter (hA.preimage (continuous_id.mul continuous_const))
lemma jcore (J : TwoSidedIdeal B) (hJ : IsClosed (J : Set B)) : ∃ S : NonUnitalStarSubalgebra ℂ B, (∀ x, x ∈ S ↔ ∀ r : ℂ, r • x ∈ J ∧ r • star x ∈ J) ∧ IsClosed (S : Set B) := by
  let S : NonUnitalStarSubalgebra ℂ B := {
    carrier := {x | ∀ r : ℂ, r • x ∈ J ∧ r • star x ∈ J}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy r
      simpa only [star_add, smul_add] using And.intro (J.add_mem (hx r).1 (hy r).1) (J.add_mem (hx r).2 (hy r).2)
    smul_mem' := by
      intro t x hx r
      simpa only [star_smul, smul_smul] using And.intro (hx (r*t)).1 (hx (r * star t)).2
    mul_mem' := by
      intro x y hx hy r
      simpa only [star_mul, smul_mul_assoc] using And.intro (J.mul_mem_right _ _ (hx r).1) (J.mul_mem_right _ _ (hy r).2)
    star_mem' := by
      intro x hx r
      simpa only [star_star] using And.intro (hx r).2 (hx r).1 }
  refine ⟨S, fun x => Iff.rfl, ?_⟩
  change IsClosed {x | ∀ r : ℂ, r • x ∈ J ∧ r • star x ∈ J}
  simp only [setOf_forall]
  apply isClosed_iInter
  intro r
  exact (hJ.preimage (continuous_id.const_smul r)).inter (hJ.preimage (continuous_star.const_smul r))
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [Measure.IsHaarMeasure μ] (α : G → NonUnitalStarAlgHom ℂ B B)
lemma intg {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : Continuous f) : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma diff_mem (hm : ∀ g h b, α (g*h) b = α g (α h b)) (hc : ∀ b : B, Continuous fun g => α g b) (g : G) (b : B) : α g b - b ∈ oddElementAlgebra μ α := by
  letI : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ B
  apply NonUnitalStarSubalgebra.le_topologicalClosure
  apply NonUnitalStarAlgebra.subset_adjoin
  change (∫ h, α h (α g b - b) ∂μ) = 0
  simp only [map_sub, ← hm]
  rw [integral_sub, integral_mul_right_eq_self (fun h => α h b) g, sub_self]
  · exact intg μ ((hc b).comp (continuous_mul_const g))
  · exact intg μ (hc b)
lemma decomp (S : NonUnitalStarSubalgebra ℂ B) (hS : IsClosed (S : Set B)) (hd : ∀ g b, α g b - b ∈ S) (hc : ∀ b : B, Continuous fun g => α g b) (b : B) : letI := NormedSpace.restrictScalars ℝ ℂ B; (μ.real univ)⁻¹ • (∫ g, α g b ∂μ) - b ∈ S := by
  letI := NormedSpace.restrictScalars ℝ ℂ B
  let P := S.toSubmodule.restrictScalars ℝ
  haveI : CompleteSpace P := hS.completeSpace_coe
  let F : G → P := fun g => ⟨α g b - b, hd g b⟩
  have hF : Continuous F := ((hc b).sub continuous_const).subtype_mk _
  have H := P.subtypeL.integral_comp_comm (intg μ hF)
  change (∫ g, α g b - b ∂μ) = ((∫ g, F g ∂μ) : P) at H
  rw [integral_sub (intg μ (hc b)) (integrable_const b), integral_const] at H
  have hmass : μ.real univ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨(isOpen_univ.measure_pos μ univ_nonempty).ne', measure_ne_top _ _⟩
  have hh := P.smul_mem (μ.real univ)⁻¹ ((∫ g, F g ∂μ).property)
  simp only [← H, smul_sub, smul_smul, inv_mul_cancel₀ hmass, one_smul] at hh
  exact hh
lemma absorb (S : NonUnitalStarSubalgebra ℂ B) (hS : IsClosed (S : Set B)) (hd : ∀ g b, α g b - b ∈ S) (hc : ∀ b : B, Continuous fun g => α g b) : oddElementAlgebra μ α ≤ S := by
  letI := NormedSpace.restrictScalars ℝ ℂ B
  apply NonUnitalStarSubalgebra.topologicalClosure_minimal _ _ hS
  apply NonUnitalStarAlgebra.adjoin_le
  intro b hb
  change (∫ g, α g b ∂μ) = 0 at hb
  have H := S.neg_mem (decomp μ α S hS hd hc b)
  simp only [hb, smul_zero, zero_sub, neg_neg] at H
  exact H
section
open scoped CStarAlgebra
lemma fixed_avg (hm : ∀ g h b, α (g*h) b = α g (α h b)) (hc : ∀ b : B, Continuous fun g => α g b) (g : G) (b : B) : letI := NormedSpace.restrictScalars ℝ ℂ B; α g ((μ.real univ)⁻¹ • (∫ h, α h b ∂μ)) = (μ.real univ)⁻¹ • (∫ h, α h b ∂μ) := by
  letI := NormedSpace.restrictScalars ℝ ℂ B
  let L : B →L[ℂ] B := ⟨(α g : B →ₗ[ℂ] B), map_continuous (α g)⟩
  let M := L.restrictScalars ℝ
  change M ((μ.real univ)⁻¹ • _) = _
  rw [map_smul, ← M.integral_comp_comm (intg μ (hc b))]
  change _ • (∫ h, α g (α h b) ∂μ) = _
  simp only [← hm, integral_mul_left_eq_self (fun h => α h b) g]
end
lemma nc (hm : ∀ g h b, α (g*h) b = α g (α h b)) (hc : ∀ b : B, Continuous fun g => α g b) : ∃ I : TwoSidedIdeal B, (I : Set B) = (oddElementAlgebra μ α : Set B) ∧ IsClosed (I : Set B) ∧ ∀ J : TwoSidedIdeal B, IsClosed (J : Set B) → (I ≤ J ↔ ∀ g b, α g b - b ∈ J) := by
  let A := oddElementAlgebra μ α
  have hA : IsClosed (A : Set B) := isClosed_closure
  have hd := diff_mem μ α hm hc
  let F : Set B := {x | ∀ g, α g x = x}
  obtain ⟨S, hS, hSc⟩ := fixcore (F := F) (fun c h g => by simp [map_star, show α g c = c from h g]) A hA
  have hle : A ≤ S := absorb μ α _ hSc (fun g b => (hS _).2 ⟨hd g b, fun c h => by
    have he : α g c = c := h g
    simpa only [map_mul, he, mul_sub, sub_mul] using And.intro (hd g (c*b)) (hd g (b*c))⟩) hc
  have H (x b : B) (hx : x ∈ A) : b*x ∈ A ∧ x*b ∈ A := by
    letI := NormedSpace.restrictScalars ℝ ℂ B
    let c := (μ.real univ)⁻¹ • (∫ g, α g b ∂μ)
    have h : c ∈ F := fun g => fixed_avg μ α hm hc g b
    have hh : c-b ∈ A := decomp μ α A hA hd hc b
    obtain ⟨h₁, h₂⟩ := ((hS _).1 (hle hx)).2 c h
    have h₃ := A.sub_mem h₁ (A.mul_mem hh hx)
    have h₄ := A.sub_mem h₂ (A.mul_mem hx hh)
    simp only [sub_mul, mul_sub, sub_sub_cancel] at h₃ h₄
    exact ⟨h₃, h₄⟩
  let I := TwoSidedIdeal.mk' (A : Set B) A.zero_mem (fun hx hy => A.add_mem hx hy) (fun hx => A.neg_mem hx) (fun hx => (H _ _ hx).1) (fun hx => (H _ _ hx).2)
  have hi (x : B) : x ∈ I ↔ x ∈ A := by simp [I]
  refine ⟨I, Set.ext (fun x => hi x), ?_, fun J hJ => ⟨fun h g b => h ((hi _).2 (hd g b)), fun h x hx => ?_⟩⟩
  · rwa [Set.ext (fun x => hi x)]
  · obtain ⟨T, hT, hTc⟩ := jcore J hJ
    have ht := absorb μ α T hTc (fun g b => (hT _).2 fun r => by
      simpa only [map_smul, map_star, star_sub, smul_sub] using And.intro (h g (r • b)) (h g (r • star b))) hc
    simpa using ((hT _).1 (ht ((hi _).1 hx)) 1).1
lemma bump {Z : Type*} [TopologicalSpace Z] [NormalSpace Z] [T1Space Z] {s : Set Z} (hs : IsClosed s) {z : Z} (hz : z ∉ s) : ∃ f : C(Z, ℂ), EqOn f 0 s ∧ f z = 1 := by
  obtain ⟨f, h₀, h₁, _⟩ := exists_continuous_zero_one_of_isClosed hs (isClosed_singleton (x := z)) (by simpa using hz)
  exact ⟨⟨fun x => f x, Complex.continuous_ofReal.comp f.continuous⟩, fun x hx => by simpa using congrArg Complex.ofReal (h₀ hx), by simpa using congrArg Complex.ofReal (h₁ (mem_singleton z))⟩
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
section
variable [MulAction G X] [ContinuousSMul G X]
lemma comm_start : ∃ α : G → NonUnitalStarAlgHom ℂ C(X, ℂ) C(X, ℂ), (∀ g f x, α g f x = f (g • x)) ∧ (∀ b, α 1 b = b) ∧ (∀ g h b, α (g*h) b = α g (α h b)) ∧ (∀ b : C(X, ℂ), Continuous fun g => α g b) ∧ oddFunctionAlgebra μ = oddElementAlgebra μ α := by
  let α (g : G) := (ContinuousMap.compStarAlgHom' ℂ ℂ (⟨(g • ·), continuous_const_smul g⟩ : C(X,X))).toNonUnitalStarAlgHom
  have hc (f : C(X, ℂ)) : Continuous (fun g => α g f) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact f.continuous.comp continuous_smul
  refine ⟨α, fun _ _ _ => rfl, fun f => ?_, fun g h f => ?_, hc, ?_⟩
  · ext x; exact congrArg f (one_smul G x)
  · ext x; apply congrArg f; change (g*h) • x = h • g • x; rw [mul_comm, mul_smul]
  · unfold oddFunctionAlgebra oddElementAlgebra
    congr 2
    ext f
    letI := NormedSpace.restrictScalars ℝ ℂ C(X, ℂ)
    have hi := intg μ (hc f)
    have he (x : X) := ((ContinuousMap.evalCLM ℂ x : C(X, ℂ) →L[ℂ] ℂ).restrictScalars ℝ).integral_comp_comm hi
    change ∀ x : X, (∫ g, f (g • x) ∂μ) = (∫ g, α g f ∂μ) x at he
    constructor
    · intro h; ext x; exact (he x).symm.trans (h x)
    · intro h x; exact (he x).trans (DFunLike.congr_fun h x)
lemma op : IsOpen (MulAction.fixedPoints G X)ᶜ := by
  have h : IsClosed (MulAction.fixedPoints G X) := by
    change IsClosed {x : X | ∀ g : G, g • x = x}
    rw [setOf_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  exact h.isOpen_compl
lemma comm_end (α : G → NonUnitalStarAlgHom ℂ C(X, ℂ) C(X, ℂ)) (ha : ∀ g f x, α g f x = f (g • x)) (I : TwoSidedIdeal C(X, ℂ)) (hI : IsClosed (I : Set C(X, ℂ))) (hu : ∀ J : TwoSidedIdeal C(X, ℂ), IsClosed (J : Set C(X, ℂ)) → (I ≤ J ↔ ∀ g b, α g b - b ∈ J)) : (I : Set C(X, ℂ)) = (ContinuousMap.idealOfSet ℂ (MulAction.fixedPoints G X)ᶜ : Set C(X, ℂ)) := by
  let K : Ideal C(X, ℂ) := { carrier := (I : Set C(X, ℂ)), zero_mem' := I.zero_mem, add_mem' := I.add_mem, smul_mem' := fun f b hb => I.mul_mem_left _ _ hb }
  let U := (MulAction.fixedPoints G X)ᶜ
  let D := ContinuousMap.idealOfSet ℂ U
  let J := TwoSidedIdeal.mk' (D : Set C(X, ℂ)) D.zero_mem (fun hx hy => D.add_mem hx hy) (fun hx => D.neg_mem hx) (fun hx => D.mul_mem_left _ hx) (fun hx => D.mul_mem_right _ hx)
  have hj (f) : f ∈ J ↔ f ∈ D := by simp [J]
  have hle := (hu J (by rw [Set.ext (fun f => hj f)]; exact ContinuousMap.idealOfSet_closed ..)).2 fun g b => (hj _).2 <| ContinuousMap.mem_idealOfSet.mpr fun x hx => by
    have hh : x ∈ MulAction.fixedPoints G X := by simpa [U] using hx
    change α g b x - b x = 0
    rw [ha, hh g, sub_self]
  have hD := (hu I hI).1 le_rfl
  have hs : ContinuousMap.setOfIdeal K = U := by
    ext x
    rw [ContinuousMap.mem_setOfIdeal]
    constructor
    · rintro ⟨f, hf, hx⟩ hfix
      exact hx (ContinuousMap.mem_idealOfSet.mp ((hj f).1 (hle hf)) (by simpa [U] using hfix))
    · intro hx
      obtain ⟨g, hg⟩ : ∃ g : G, g • x ≠ x := by simpa [U, MulAction.fixedPoints, MulAction.fixedBy] using hx
      obtain ⟨f, h₀, h₁⟩ := bump (isClosed_singleton (x := x)) (z := g • x) (by simpa using hg)
      refine ⟨_, hD g f, ?_⟩
      change α g f x - f x ≠ 0
      simp [ha, h₁, show f x = 0 from h₀ (mem_singleton x)]
  have h := ContinuousMap.idealOfSet_ofIdeal_isClosed (I := K) hI
  rw [hs] at h
  exact congrArg (fun p : Ideal C(X, ℂ) => (p : Set C(X, ℂ))) h.symm
end
open Filter Topology OnePoint WeakDual.CharacterSpace
variable {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
lemma dec {A : NonUnitalStarSubalgebra ℂ C(X, ℂ)} (φ : NonUnitalStarAlgHom ℂ A (ZeroAtInftyContinuousMap Y ℂ)) (hφ : Function.Bijective φ) (f : C(OnePoint Y, ℂ)) : ∃ a : A, ∀ y : Y, φ a y = f y - f ∞ := by
  let t : ZeroAtInftyContinuousMap Y ℂ := {
    toFun := fun y => f y - f ∞
    continuous_toFun := (f.continuous.comp OnePoint.continuous_coe).sub continuous_const
    zero_at_infty' := by
      rw [← coclosedCompact_eq_cocompact]
      simpa using (f.continuous.continuousAt.tendsto.comp OnePoint.tendsto_coe_infty).sub (tendsto_const_nhds (x := f ∞)) }
  obtain ⟨a, ha⟩ := hφ.2 t
  exact ⟨a, fun y => DFunLike.congr_fun ha y⟩
lemma rep {A : NonUnitalStarSubalgebra ℂ C(X, ℂ)} (φ : NonUnitalStarAlgHom ℂ A (ZeroAtInftyContinuousMap Y ℂ)) (hφ : Function.Bijective φ) : ∃ k : C(X, OnePoint Y), ∀ (f : C(OnePoint Y, ℂ)) (a : A), (∀ y : Y, φ a y = f y - f ∞) → ∀ x : X, f (k x) = (a : C(X, ℂ)) x + f ∞ := by
  classical
  choose v hv using dec φ hφ
  have uniq (f : C(OnePoint Y, ℂ)) (a : A) (ha : ∀ y : Y, φ a y = f y - f ∞) : v f = a := hφ.1 (DFunLike.ext _ _ fun y => (hv f y).trans (ha y).symm)
  let T (f : C(OnePoint Y, ℂ)) := (v f : C(X, ℂ)) + ContinuousMap.const X (f ∞)
  have hT (f : C(OnePoint Y, ℂ)) (a : A) (ha : ∀ y : Y, φ a y = f y - f ∞) (x : X) : T f x = (a : C(X, ℂ)) x + f ∞ := by simp [T, uniq f a ha]
  let L : C(OnePoint Y, ℂ) →⋆ₐ[ℂ] C(X, ℂ) := {
    toFun := T
    map_one' := by ext x; rw [hT 1 0 (by intro y; rw [map_zero]; change (0:ℂ) = 1-1; simp)]; simp
    map_zero' := by ext x; rw [hT 0 0 (by simp)]; simp
    map_add' := by
      intro f g; ext x
      rw [hT (f+g) (v f + v g) (by intro y; rw [map_add]; change φ (v f) y + φ (v g) y = _; simp [hv]; ring)]
      change _ = T f x + T g x
      simp [T]; ring
    map_mul' := by
      intro f g; ext x
      rw [hT (f*g) (v f * v g + f ∞ • v g + g ∞ • v f) (by intro y; simp only [map_add, _root_.map_smul, map_mul]; change φ (v f) y * φ (v g) y + f ∞ * φ (v g) y + g ∞ * φ (v f) y = _; simp [hv]; ring)]
      change _ = T f x * T g x
      simp [T]; ring
    commutes' := by
      intro r; ext x
      rw [hT _ 0 (by intro y; simp)]; simp
    map_star' := by
      intro f; ext x
      rw [hT _ (star (v f)) (by intro y; rw [map_star]; change star (φ (v f) y) = star (f y) - star (f ∞); rw [hv, star_sub])]; simp [T] }
  let P := OnePoint Y
  let k : C(X, P) := ⟨fun x => (homeoEval P ℂ).symm (compContinuousMap L ((homeoEval X ℂ) x)), (homeoEval P ℂ).symm.continuous.comp ((compContinuousMap L).continuous.comp (homeoEval X ℂ).continuous)⟩
  refine ⟨k, fun f a ha x => ?_⟩
  have H : (homeoEval P ℂ) (k x) = compContinuousMap L ((homeoEval X ℂ) x) := (homeoEval P ℂ).apply_symm_apply _
  exact (congrArg (fun p : ↥(WeakDual.characterSpace ℂ C(P, ℂ)) => p f) H).trans (hT f a ha x)
lemma identify {U : Set X} (hU : IsOpen U) {A : NonUnitalStarSubalgebra ℂ C(X, ℂ)} (hA : (A : Set C(X, ℂ)) = (ContinuousMap.idealOfSet ℂ U : Set C(X, ℂ))) (φ : NonUnitalStarAlgHom ℂ A (ZeroAtInftyContinuousMap Y ℂ)) (hφ : Function.Bijective φ) : Nonempty (Y ≃ₜ U) := by
  classical
  obtain ⟨k, hk⟩ := rep φ hφ
  have memA (f : C(X, ℂ)) : f ∈ A ↔ ∀ ⦃x⦄, x ∈ Uᶜ → f x = 0 := by change f ∈ (A : Set _) ↔ _; rw [hA]; exact ContinuousMap.mem_idealOfSet
  have extA (a : A) : ∃ f : C(OnePoint Y, ℂ), f ∞ = 0 ∧ ∀ x : X, f (k x) = (a : C(X, ℂ)) x := by
    let f := OnePoint.continuousMapMk (φ a).toContinuousMap 0 (by rw [coclosedCompact_eq_cocompact]; exact zero_at_infty (φ a))
    refine ⟨f, rfl, fun x => ?_⟩
    have h := hk f a (fun y => by change φ a y = φ a y - 0; simp) x
    simpa only [show f ∞ = 0 from rfl, add_zero] using h
  let W := range (OnePoint.some : Y → OnePoint Y)
  have pre : k ⁻¹' W = U := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      by_contra hx
      obtain ⟨f, h₀, h₁⟩ := bump (isClosed_singleton (x := (∞ : OnePoint Y))) (z := (y : OnePoint Y)) (by simp)
      obtain ⟨a, ha⟩ := dec φ hφ f
      have he := hk f a ha x
      rw [← hy, h₁, (memA _).1 a.property hx, show f ∞ = 0 from h₀ (mem_singleton _)] at he
      norm_num at he
    · intro hx
      by_contra hn
      have hinf : k x = ∞ := by cases h : k x using OnePoint.rec with | infty => rfl | coe y => exact (hn ⟨y, h.symm⟩).elim
      obtain ⟨f, h₀, h₁⟩ := bump hU.isClosed_compl (z := x) (by simpa using hx)
      obtain ⟨p, hp, hv⟩ := extA ⟨f, (memA _).2 fun _ ht => h₀ ht⟩
      have e := hv x
      change p (k x) = f x at e
      rw [hinf, hp, h₁] at e
      exact zero_ne_one e
  have sur (y : Y) : (y : OnePoint Y) ∈ range k := by
    by_contra hn
    obtain ⟨f, h₀, h₁⟩ := bump ((isCompact_range k.continuous).isClosed.union (isClosed_singleton (x := (∞ : OnePoint Y)))) (z := (y : OnePoint Y)) (by simpa using hn)
    have hi : f ∞ = 0 := h₀ (Or.inr (mem_singleton _))
    obtain ⟨a, ha⟩ := dec φ hφ f
    have az : a = 0 := by
      apply Subtype.ext
      ext x
      have := hk f a ha x
      simpa [hi, show f (k x) = 0 from h₀ (Or.inl (mem_range_self x))] using this.symm
    have := ha y
    simp [az, hi, h₁] at this
  let q := W.restrictPreimage k
  have inj : Function.Injective q := by
    intro x z he
    apply Subtype.ext
    by_contra hn
    have hx : (x : X) ∈ U := pre ▸ x.property
    obtain ⟨f, h₀, h₁⟩ := bump (hU.isClosed_compl.union (isClosed_singleton (x := (z : X)))) (z := (x : X)) (by simp [hx, hn])
    obtain ⟨p, _, hp⟩ := extA ⟨f, (memA _).2 fun _ ht => h₀ (Or.inl ht)⟩
    have h : f x = f z := (hp x).symm.trans ((congrArg p (congrArg Subtype.val he)).trans (hp z))
    rw [h₁, show f z = 0 from h₀ (Or.inr (mem_singleton _))] at h
    exact one_ne_zero h
  have hq : Function.Surjective q := by
    rintro ⟨_, y, rfl⟩
    obtain ⟨x, hx⟩ := sur y
    exact ⟨⟨x, ⟨y, hx.symm⟩⟩, Subtype.ext hx⟩
  let e := (Equiv.ofBijective q ⟨inj, hq⟩).toHomeomorphOfContinuousClosed k.continuous.restrictPreimage (k.continuous.isClosedMap.restrictPreimage W)
  exact ⟨OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans (e.symm.trans (Homeomorph.setCongr pre))⟩
end Work

theorem OMA.solution : type_of% @OMA.S_mo_184400.main := by
  intro G _ _ _ _ _ _ _ μ _
  refine ⟨?_, fun B _ α _ hm hc => Work.nc μ α hm hc⟩
  intro X _ _ _ _ _
  obtain ⟨α, ha, _, hm, hc, he⟩ := Work.comm_start (X := X) μ
  obtain ⟨I, hi, hI, hu⟩ := Work.nc μ α hm hc
  have hA : (oddFunctionAlgebra (X := X) μ : Set C(X, ℂ)) = (ContinuousMap.idealOfSet ℂ (MulAction.fixedPoints G X)ᶜ : Set C(X, ℂ)) := by rw [he, ← hi]; exact Work.comm_end α ha I hI hu
  refine ⟨hA, ?_⟩
  intro Y _ _ _ ⟨φ, hφ⟩
  obtain ⟨e⟩ := Work.identify Work.op hA φ hφ
  exact ⟨⟨_, Topology.IsEmbedding.subtypeVal.comp e.isEmbedding⟩, ⟨e⟩⟩