import OMAStatements.S_mo_353871

namespace OMA.Mo353871
open Set Filter MeasureTheory TopologicalSpace OMA.S_mo_353871
open scoped Topology BigOperators Manifold
abbrev Q := HilbertCube
abbrev I := ↥(Set.Icc (0 : ℝ) 1)
abbrev E (n : ℕ) := Fin n → ℝ
abbrev Box (n : ℕ) : Set (E n) := Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 1)

noncomputable def volForm (n : ℕ) : E n [⋀^Fin n]→L[ℝ] ℝ where
  toAlternatingMap := Matrix.detRowAlternating
  cont := by
    change Continuous (fun v : Fin n → E n => (Matrix.of v).det)
    simp only [Matrix.det_apply', Matrix.of_apply]
    fun_prop

lemma cubeFlux {n : ℕ} (H : E (n+1) → E n) (hH : ContDiff ℝ 2 H) :
    let g := fun (i : Fin (n+1)) (x : E (n+1)) =>
      (-1 : ℝ) ^ i.val * volForm n (fun j => fderiv ℝ H x (Pi.single (i.succAbove j) 1))
    (0 : ℝ) = ∑ i : Fin (n+1),
      ((∫ x in Box n, g i (i.insertNth 1 x)) - (∫ x in Box n, g i (i.insertNth 0 x))) := by
  dsimp only
  let e : Fin (n+1) → E (n+1) := fun i => Pi.single i 1
  let a := fun x => (volForm n).compContinuousLinearMap (fderiv ℝ H x)
  let g := fun (i : Fin (n+1)) (x : E (n+1)) => (-1 : ℝ) ^ i.val • a x (i.removeNth e)
  have h1 : ContDiff ℝ (1+1) H := by convert hH using 1; norm_num
  have hd : Differentiable ℝ (fderiv ℝ H) :=
    (contDiff_succ_iff_fderiv.mp h1).2.2.differentiable (by norm_num)
  have ha (x : E (n+1)) : DifferentiableAt ℝ a x :=
    (differentiableAt_const (c := volForm n)).continuousAlternatingMapCompContinuousLinearMap (hd x)
  have hg (i : Fin (n+1)) : Differentiable ℝ (g i) := by
    intro x
    exact ((ha x).continuousAlternatingMap_apply_const _).const_smul ((-1 : ℝ)^i.val)
  have hzero (x : E (n+1)) : ∑ i : Fin (n+1), fderiv ℝ (g i) x (e i) = 0 := by
    have hz : extDeriv a x = 0 := by
      have hh := extDeriv_pullback (ω := fun _ : E n => volForm n)
        (x := x) (differentiableAt_const _) hH.contDiffAt (show minSmoothness ℝ 2 ≤ 2 by simp)
      have hh' : extDeriv (fun _ : E n => volForm n) (H x) = 0 := by
        ext v
        rw [extDeriv_apply (differentiableAt_const _)]
        simp
      rw [hh'] at hh
      refine hh.trans ?_
      ext v
      rfl
    have hh := congrArg (fun A : E (n+1) [⋀^Fin (n+1)]→L[ℝ] ℝ => A e) hz
    rw [extDeriv_apply (ha x)] at hh
    change _ = (0 : ℝ) at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ (((-1 : ℝ)^i.val) • (fun y => a y (i.removeNth e))) x (e i) = _
    rw [fderiv_const_smul ((ha x).continuousAlternatingMap_apply_const (i.removeNth e))]
    simp [smul_eq_mul]
  have hh := integral_divergence_of_hasFDerivAt_off_countable' (0 : E (n+1)) 1
    (by simp) g (fun i => fderiv ℝ (g i)) ∅ countable_empty
    (fun i => (hg i).continuous.continuousOn) (fun x _ i => (hg i x).hasFDerivAt)
    (by change IntegrableOn (fun x => ∑ i, fderiv ℝ (g i) x (e i)) _; simp [hzero])
  change (∫ x in Icc (0 : E (n+1)) 1, ∑ i, fderiv ℝ (g i) x (e i)) = _ at hh
  rw [show (fun x : E (n+1) => ∑ i, fderiv ℝ (g i) x (e i)) = fun _ => 0 from funext hzero, integral_zero] at hh
  simpa [e, g, a, Fin.removeNth, Function.comp_def, smul_eq_mul] using hh

noncomputable def faceLin {n : ℕ} (i : Fin (n+1)) : E n →L[ℝ] E (n+1) :=
  ContinuousLinearMap.pi fun k => Fin.succAboveCases i 0 (fun j => ContinuousLinearMap.proj j) k

lemma faceLin_at {n : ℕ} (i : Fin (n+1)) (x : E n) (j : Fin n) :
    faceLin i x (i.succAbove j) = x j := by simp [faceLin]

lemma face_eq {n : ℕ} (i : Fin (n+1)) (c : ℝ) :
    (fun y : E n => Fin.insertNth (α := fun _ => ℝ) i c y) =
      fun y => (i.insertNth c (0 : E n) : E (n+1)) + faceLin i y := by
  funext y k
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · simp [faceLin]
  · simp [faceLin_at]

lemma face_deriv {n : ℕ} (i : Fin (n+1)) (c : ℝ) (x : E n) :
    HasFDerivAt (fun y : E n => Fin.insertNth (α := fun _ => ℝ) i c y) (faceLin i) x := by
  rw [face_eq]
  exact (faceLin i).hasFDerivAt.const_add _

lemma faceLin_basis {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    faceLin i (Pi.single j 1) = Pi.single (i.succAbove j) 1 := by
  ext k
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · simp [faceLin, Pi.single, Ne.symm (Fin.succAbove_ne i j)]
  · by_cases h : l = j <;> simp [h, faceLin_at, Pi.single]

noncomputable def jac {n : ℕ} (f : E n → E n) (x : E n) : ℝ :=
    volForm n (fun j => fderiv ℝ f x (Pi.single j 1))

lemma jac_const_coord {n : ℕ} {f : E n → E n} {x : E n} (hf : DifferentiableAt ℝ f x)
    (i : Fin n) (c : ℝ) (he : (fun y => f y i) =ᶠ[𝓝 x] fun _ => c) : jac f x = 0 := by
  have hh := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp x hf.hasFDerivAt)
  have hd := (hh.congr_of_eventuallyEq he.symm).fderiv
  change fderiv ℝ (Function.const (E n) c) x = _ at hd
  rw [fderiv_const] at hd
  change (Matrix.of (fun j => fderiv ℝ f x (Pi.single j 1))).det = 0
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro j
  exact (congrArg (fun A : E n →L[ℝ] ℝ => A (Pi.single j 1)) hd).symm

lemma jacFace {n : ℕ} {H : E (n+1) → E n} (hH : Differentiable ℝ H)
    (i : Fin (n+1)) (c : ℝ) (x : E n) :
    jac (fun y : E n => H (i.insertNth c y)) x =
      volForm n (fun j => fderiv ℝ H (i.insertNth c x) (Pi.single (i.succAbove j) 1)) := by
  have hh := ((hH (i.insertNth c x)).hasFDerivAt.comp x (face_deriv i c x)).fderiv
  change fderiv ℝ (fun y => H (i.insertNth c y)) x = _ at hh
  unfold jac
  rw [hh]
  simp [faceLin_basis]

lemma jacId {n : ℕ} (x : E n) : jac id x = 1 := by
  unfold jac
  rw [fderiv_id]
  change (Matrix.of (fun j : Fin n => Pi.single j (1:ℝ))).det = 1
  convert (Matrix.det_one : (1 : Matrix (Fin n) (Fin n) ℝ).det = 1) using 1
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Pi.single, Matrix.one_apply, h, Ne.symm]

lemma smoothObstruction {n : ℕ} (f : E n → E n) (hf : ContDiff ℝ 2 f)
    (hl : ∀ i x, x i = 0 → f x i = 0) (hr : ∀ i x, x i = 1 → f x i = 1)
    (hz : ∀ x ∈ Box n, ∃ (i : Fin n) (c : ℝ), (fun y => f y i) =ᶠ[𝓝 x] fun _ => c) : False := by
  let p (z : E (n+1)) : E n := fun i => z i.succ
  let H (z : E (n+1)) : E n := (1 - z 0) • p z + z 0 • f (p z)
  have hp : ContDiff ℝ 2 p := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ 2 (fun x : E (n+1) => x i.succ)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) i.succ).contDiff
  have hH : ContDiff ℝ 2 H := by
    have ht : ContDiff ℝ 2 (fun z : E (n+1) => z 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) 0).contDiff
    exact ((contDiff_const.sub ht).smul hp).add (ht.smul (hf.comp hp))
  let F (i : Fin (n+1)) (c : ℝ) (x : E n) := H (i.insertNth c x)
  have hF (i : Fin (n+1)) (c : ℝ) : Differentiable ℝ (F i c) := fun x =>
    ((hH.differentiable (by norm_num)) (i.insertNth c x)).comp x (face_deriv i c x).differentiableAt
  have hF0 : F 0 0 = id := by funext x; simp [F, H, p]
  have hF1 : F 0 1 = f := by funext x; simp [F, H, p]
  have hside (i : Fin n) (c : ℝ) (hc : c = 0 ∨ c = 1) (x : E n) : jac (F i.succ c) x = 0 := by
    apply jac_const_coord (hF _ _ x) i c
    apply Filter.Eventually.of_forall
    intro y
    have hy : p (i.succ.insertNth c y) i = c := by simp [p]
    rcases hc with rfl | rfl
    · simp [F, H, Pi.smul_apply, Pi.add_apply, hy, hl _ _ hy]
    · simp [F, H, Pi.smul_apply, Pi.add_apply, hy, hr _ _ hy]
  have htop (x : E n) (hx : x ∈ Box n) : jac (F 0 1) x = 0 := by
    obtain ⟨i,c,h⟩ := hz x hx
    rw [hF1]
    exact jac_const_coord (hf.differentiable (by norm_num) x) i c h
  have hbottom (x : E n) : jac (F 0 0) x = 1 := by rw [hF0]; exact jacId x
  have hh := cubeFlux H hH
  dsimp only at hh
  simp_rw [← jacFace (hH.differentiable (by norm_num))] at hh
  change 0 = ∑ i : Fin (n+1), ((∫ x in Box n, (-1 : ℝ)^i.val * jac (F i 1) x) -
      (∫ x in Box n, (-1 : ℝ)^i.val * jac (F i 0) x)) at hh
  rw [Fin.sum_univ_succ] at hh
  simp only [hside _ _ (Or.inl rfl), hside _ _ (Or.inr rfl), mul_zero, integral_zero, sub_self,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul] at hh
  have h0 : (∫ x in Box n, jac (F 0 1) x) = 0 := by
    rw [setIntegral_congr_fun isClosed_Icc.measurableSet htop, integral_zero]
  have h1 : (∫ x in Box n, jac (F 0 0) x) = 1 := by
    simp_rw [hbottom]
    change (∫ _x in Icc (0 : E n) 1, (1:ℝ)) = 1
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_def]
    simp
  linarith

lemma clopenSeparate {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (hb : IsTopologicalBasis {s : Set X | IsClopen s}) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hc : univ ⊆ U ∪ V) :
    ∃ C : Set X, IsClopen C ∧ C ⊆ U ∧ Cᶜ ⊆ V := by
  classical
  obtain ⟨T, hT, hct, hbT⟩ := hb.exists_countable
  let J := {s : Set X // s ∈ T ∧ (s ⊆ U ∨ s ⊆ V)}
  have : Countable J := (hct.mono (fun _ hs => hs.1)).to_subtype
  let _ := Encodable.ofCountable J
  let D (i : J) := i.val \ ⋃ j : {j : J // Encodable.encode j < Encodable.encode i}, j.val.val
  have hD (i : J) : IsClopen (D i) := by
    have : Finite {j : J // Encodable.encode j < Encodable.encode i} :=
      Finite.of_injective (fun j => (⟨Encodable.encode j.val, j.property⟩ : Fin (Encodable.encode i)))
        (fun a b h => Subtype.ext (Encodable.encode_injective (congrArg Fin.val h)))
    exact (hT i.property.1).diff (isClopen_iUnion_of_finite (fun j => hT j.val.property.1))
  have hcover (x : X) : ∃ i, x ∈ D i := by
    have hex : ∃ i : J, x ∈ i.val := by
      rcases hc (mem_univ x) with hx | hx
      · obtain ⟨s, hs, hx, hsu⟩ := hbT.exists_subset_of_mem_open hx hU
        exact ⟨⟨s,hs,Or.inl hsu⟩,hx⟩
      · obtain ⟨s, hs, hx, hsv⟩ := hbT.exists_subset_of_mem_open hx hV
        exact ⟨⟨s,hs,Or.inr hsv⟩,hx⟩
    have he : ∃ k : ℕ, ∃ i : J, x ∈ i.val ∧ Encodable.encode i = k := by
      obtain ⟨i,hi⟩ := hex
      exact ⟨Encodable.encode i,i,hi,rfl⟩
    obtain ⟨i,hi,hi'⟩ := Nat.find_spec he
    refine ⟨i, hi, fun hj => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hj
    have hlt : Encodable.encode j.val < Nat.find he := lt_of_lt_of_le j.property (le_of_eq hi')
    exact (Nat.find_min he hlt) ⟨j.val,hj,rfl⟩
  let A := ⋃ i : {i : J // i.val ⊆ U}, D i.val
  let B := ⋃ i : {i : J // ¬ i.val ⊆ U}, D i.val
  have hcup : univ ⊆ A ∪ B := by
    intro x _
    obtain ⟨i,hi⟩ := hcover x
    by_cases h : i.val ⊆ U
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have hn : Encodable.encode i.val ≠ Encodable.encode j.val := fun h =>
      j.property ((Encodable.encode_injective h) ▸ i.property)
    rcases lt_or_gt_of_ne hn with h | h
    · exact hj.2 (mem_iUnion.mpr ⟨⟨i.val,h⟩, hi.1⟩)
    · exact hi.2 (mem_iUnion.mpr ⟨⟨j.val,h⟩, hj.1⟩)
  refine ⟨A, isClopen_of_disjoint_cover_open hcup (isOpen_iUnion fun i => (hD i.val).isOpen)
    (isOpen_iUnion fun i => (hD i.val).isOpen) hd, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact i.property hi.1
  · intro x hx
    have hb : x ∈ B := (hcup (mem_univ x)).resolve_left hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    exact (i.val.property.2.resolve_left i.property) hi.1

lemma partitionFromClopen (S : Set Q) (hS : IsTopologicalBasis {s : Set S | IsClopen s}) (n : ℕ) :
    ∃ U V : Set Q, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      {x | x n = 0} ⊆ U ∧ {x | x n = 1} ⊆ V ∧ S ⊆ U ∪ V := by
  let L : Set Q := {x | x n = 0}
  let R : Set Q := {x | x n = 1}
  let q : Q → ℝ := fun x => (x n : ℝ)
  have hq : Continuous q := continuous_subtype_val.comp (continuous_apply n)
  have hL : IsClosed L := isClosed_singleton.preimage (continuous_apply n)
  have hR : IsClosed R := isClosed_singleton.preimage (continuous_apply n)
  have hLR : Disjoint L R := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact zero_ne_one (hx.symm.trans hy : (0 : I) = 1)
  obtain ⟨C,hC,hcl,hcr⟩ := clopenSeparate hS (U := {x | q x.val < 2/3}) (V := {x | 1/3 < q x.val})
    (isOpen_lt (hq.comp continuous_subtype_val) continuous_const)
    (isOpen_lt continuous_const (hq.comp continuous_subtype_val))
    (by intro x _; change q x.val < 2/3 ∨ 1/3 < q x.val; by_cases h : q x.val < 2/3 <;> [exact Or.inl h; exact Or.inr (by linarith)])
  let A : Set Q := Subtype.val '' C
  let B : Set Q := Subtype.val '' Cᶜ
  have hca : closure A ⊆ {x | q x ≤ 2/3} := by
    apply closure_minimal _ (isClosed_le hq continuous_const)
    rintro _ ⟨x,hx,rfl⟩
    exact le_of_lt (show q x.val < 2/3 from hcl hx)
  have hcb : closure B ⊆ {x | 1/3 ≤ q x} := by
    apply closure_minimal _ (isClosed_le continuous_const hq)
    rintro _ ⟨x,hx,rfl⟩
    exact le_of_lt (show 1/3 < q x.val from hcr hx)
  have hlb : Disjoint L (closure B) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have he : x n = (0 : I) := hx
    have hb : 1/3 ≤ q x := hcb hy
    simp [q,he] at hb
    norm_num at hb
  have har : Disjoint (closure A) R := by
    rw [Set.disjoint_left]
    intro x hx hy
    have he : x n = (1 : I) := hy
    have ha : q x ≤ 2/3 := hca hx
    simp [q,he] at ha
    norm_num at ha
  have hab₁ : Disjoint A (closure B) := by
    rw [Set.disjoint_left]
    rintro x ⟨y,hy,rfl⟩ hx
    have hh : (Subtype.val : S → Q) ⁻¹' closure B = Cᶜ := by
      rw [← Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, hC.isOpen.isClosed_compl.closure_eq]
    exact (show y ∉ Cᶜ from not_not.mpr hy) (hh ▸ hx)
  have hab₂ : Disjoint (closure A) B := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y,hy,rfl⟩
    have hh : (Subtype.val : S → Q) ⁻¹' closure A = C := by
      rw [← Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, hC.isClosed.closure_eq]
    exact hy (hh ▸ hx)
  have hN : SeparatedNhds (L ∪ A) (R ∪ B) := by
    apply separatedNhds_iff_disjoint.mpr
    apply CompletelyNormalSpace.completely_normal
    · rw [closure_union, hL.closure_eq, disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨hLR,hlb.mono_right subset_closure⟩, ⟨har,hab₂⟩⟩
    · rw [closure_union, hR.closure_eq, disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨hLR,hlb⟩, ⟨har.mono_left subset_closure,hab₁⟩⟩
  obtain ⟨U,V,hU,hV,hA,hB,hd⟩ := hN
  refine ⟨U,V,hU,hV,hd,fun _ hx => hA (Or.inl hx), fun _ hx => hB (Or.inl hx), ?_⟩
  intro x hx
  by_cases hc : (⟨x,hx⟩ : S) ∈ C
  · exact Or.inl (hA (Or.inr ⟨⟨x,hx⟩, hc, rfl⟩))
  · exact Or.inr (hB (Or.inr ⟨⟨x,hx⟩, hc, rfl⟩))

noncomputable def clampEmbed (n : ℕ) (x : E n) : Q :=
  fun i => if h : i < n then projIcc 0 1 zero_le_one (x ⟨i,h⟩) else 0

lemma clampEmbed_cont (n : ℕ) : Continuous (clampEmbed n) := by
  apply continuous_pi
  intro i
  by_cases h : i < n
  · simpa [clampEmbed,h,Function.comp_def] using (continuous_projIcc (a := (0 : ℝ)) (b := 1)).comp
      (continuous_apply (⟨i,h⟩ : Fin n))
  · simpa [clampEmbed,h] using (continuous_const : Continuous (fun _ : E n => (0 : I)))

lemma cubeReduction (U V : ℕ → Set Q) (hu : ∀ i, IsOpen (U i)) (hv : ∀ i, IsOpen (V i))
    (hd : ∀ i, Disjoint (U i) (V i)) (hl : ∀ i, {x : Q | x i = 0} ⊆ U i)
    (hr : ∀ i, {x : Q | x i = 1} ⊆ V i) (hc : univ ⊆ ⋃ i, U i ∪ V i) :
    ∃ (n : ℕ) (u v : Fin n → Set (E n)),
      (∀ i, IsOpen (u i)) ∧ (∀ i, IsOpen (v i)) ∧ (∀ i, Disjoint (u i) (v i)) ∧
      (∀ i, {x : E n | x i = 0} ⊆ u i) ∧ (∀ i, {x : E n | x i = 1} ⊆ v i) ∧
      Box n ⊆ ⋃ i, u i ∪ v i := by
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover (fun i => U i ∪ V i) (fun i => (hu i).union (hv i)) hc
  let n := J.sup id + 1
  have hn (i : ℕ) (hi : i ∈ J) : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  refine ⟨n, fun i => clampEmbed n ⁻¹' U i.val, fun i => clampEmbed n ⁻¹' V i.val,
    fun i => (hu i.val).preimage (clampEmbed_cont n), fun i => (hv i.val).preimage (clampEmbed_cont n),
    fun i => Disjoint.preimage _ (hd i.val), ?_, ?_, ?_⟩
  · intro i x hx
    apply hl i.val
    change x i = 0 at hx
    simp [clampEmbed,i.isLt, hx]
  · intro i x hx
    apply hr i.val
    change x i = 1 at hx
    simp [clampEmbed,i.isLt, hx]
  · intro x _
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (hJ (mem_univ (clampEmbed n x)))
    exact mem_iUnion.mpr ⟨⟨i,hn i hi⟩,hm⟩

lemma bump {n : ℕ} {s t : Set (E n)} (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ f : E n → ℝ, ContDiff ℝ 2 f ∧ Set.EqOn f 0 s ∧ Set.EqOn f 1 t := by
  obtain ⟨f,hf0,hf1,_⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓘(ℝ, E n)) (n := 2) hs ht hd
  exact ⟨f, f.contMDiff.contDiff, hf0, hf1⟩

lemma smoothFromCover {n : ℕ} (U V : Fin n → Set (E n))
    (hu : ∀ i, IsOpen (U i)) (hv : ∀ i, IsOpen (V i)) (hd : ∀ i, Disjoint (U i) (V i))
    (hl : ∀ i, {x : E n | x i = 0} ⊆ U i) (hr : ∀ i, {x : E n | x i = 1} ⊆ V i)
    (hc : Box n ⊆ ⋃ i, U i ∪ V i) : False := by
  obtain ⟨W,hW,ho,hs⟩ := exists_subset_iUnion_closure_subset isClosed_Icc
    (fun i => (hu i).union (hv i)) (fun _ _ => Set.toFinite _) hc
  let L (i : Fin n) := {x : E n | x i = 0} ∪ (closure (W i) \ V i)
  let R (i : Fin n) := {x : E n | x i = 1} ∪ (closure (W i) \ U i)
  have hL (i : Fin n) : L i ⊆ U i := by
    rintro x (hx | ⟨hx,hn⟩)
    · exact hl i hx
    · exact (hs i hx).resolve_right hn
  have hR (i : Fin n) : R i ⊆ V i := by
    rintro x (hx | ⟨hx,hn⟩)
    · exact hr i hx
    · exact (hs i hx).resolve_left hn
  have hex (i : Fin n) := bump
    ((isClosed_singleton.preimage (continuous_apply i)).union (isClosed_closure.sdiff (hv i)) : IsClosed (L i))
    ((isClosed_singleton.preimage (continuous_apply i)).union (isClosed_closure.sdiff (hu i)) : IsClosed (R i))
    ((hd i).mono (hL i) (hR i))
  choose g hg hg0 hg1 using hex
  refine smoothObstruction (fun x i => g i x) (contDiff_pi.mpr hg) (fun i x hx => hg0 i (Or.inl hx))
    (fun i x hx => hg1 i (Or.inl hx)) ?_
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hW hx)
  rcases hs i (subset_closure hi) with hu' | hv'
  · refine ⟨i,0, ?_⟩
    filter_upwards [((ho i).inter (hu i)).mem_nhds ⟨hi,hu'⟩] with y hy
    exact hg0 i (Or.inr ⟨subset_closure hy.1, fun h => Set.disjoint_left.mp (hd i) hy.2 h⟩)
  · refine ⟨i,1, ?_⟩
    filter_upwards [((ho i).inter (hv i)).mem_nhds ⟨hi,hv'⟩] with y hy
    exact hg1 i (Or.inr ⟨subset_closure hy.1, fun h => Set.disjoint_left.mp (hd i) h hy.2⟩)

lemma cubePositive : ¬ InZeroDimensionalIdeal (univ : Set Q) := by
  rintro ⟨S,hS,hc⟩
  choose U V hu hv hd hl hr hcov using fun i => partitionFromClopen (S i) (hS i) i
  have h : (univ : Set Q) ⊆ ⋃ i, U i ∪ V i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
    exact mem_iUnion.mpr ⟨i,hcov i hi⟩
  obtain ⟨n,u,v,hu',hv',hd',hl',hr',h'⟩ := cubeReduction U V hu hv hd hl hr h
  exact smoothFromCover u v hu' hv' hd' hl' hr' h'

def Universal (R : Set Q → Prop) : Prop :=
  ∃ U : Set (Q × Q), MeasurableSet U ∧ ∀ B, R B → ∃ p : Q, Prod.mk p ⁻¹' U = B

lemma universalMono {R S : Set Q → Prop} (h : Universal S) (hm : ∀ B, R B → S B) :
    Universal R := by
  obtain ⟨U, hU, hs⟩ := h
  exact ⟨U, hU, fun B hB => hs B (hm B hB)⟩

lemma universalCompl {R : Set Q → Prop} (h : Universal R) : Universal (fun B => R Bᶜ) := by
  obtain ⟨U, hU, hs⟩ := h
  refine ⟨Uᶜ, hU.compl, fun B hB => ?_⟩
  obtain ⟨p,hp⟩ := hs Bᶜ hB
  exact ⟨p, by rw [preimage_compl, hp, compl_compl]⟩

lemma unionUniversal {ι : Type*} [Countable ι] (R : ι → Set Q → Prop)
    (h : ∀ i, Universal (R i)) : Universal (fun B => ∃ (J : Set ι) (V : ι → Set Q),
      (∀ i ∈ J, R i (V i)) ∧ B = ⋃ i ∈ J, V i) := by
  classical
  let _ := Encodable.ofCountable ι
  choose U hU hs using h
  let child (i : ι) (p : Q) : Q := fun j => p (Nat.pair (Encodable.encode i) (j+1))
  let tag (i : ι) (p : Q) : I := p (Nat.pair (Encodable.encode i) 0)
  let F (i : ι) (z : Q × Q) := (child i z.1, z.2)
  have hF (i : ι) : Continuous (F i) :=
    (continuous_pi fun j => (continuous_apply _).comp continuous_fst).prodMk continuous_snd
  refine ⟨⋃ i, {z : Q × Q | tag i z.1 = 1} ∩ F i ⁻¹' U i,
    MeasurableSet.iUnion (fun i => ?_), ?_⟩
  · exact ((isClosed_singleton.preimage ((continuous_apply _).comp continuous_fst)).measurableSet).inter
      ((hF i).measurable (hU i))
  · rintro B ⟨J,V,hV,rfl⟩
    have hel (i : ι) : ∃ q : Q, i ∈ J → Prod.mk q ⁻¹' U i = V i := by
      by_cases hi : i ∈ J
      · obtain ⟨q,hq⟩ := hs i (V i) (hV i hi)
        exact ⟨q, fun _ => hq⟩
      · exact ⟨fun _ => 0, fun hj => (hi hj).elim⟩
    choose q hq using hel
    let p : Q := fun k =>
      match (Encodable.decode (Nat.unpair k).1 : Option ι) with
      | none => 0
      | some i => match (Nat.unpair k).2 with
        | 0 => if i ∈ J then 1 else 0
        | j+1 => q i j
    have hchild (i : ι) : child i p = q i := by
      funext j
      simp [child, p, Nat.unpair_pair, Encodable.encodek]
    have htag (i : ι) : tag i p = 1 ↔ i ∈ J := by
      by_cases hi : i ∈ J <;> simp [tag, p, Nat.unpair_pair, Encodable.encodek, hi]
    refine ⟨p, ?_⟩
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, F]
    constructor
    · rintro ⟨i, hi, hx⟩
      have hj := (htag i).mp hi
      rw [hchild] at hx
      exact ⟨i, hj, hq i hj ▸ (show x ∈ Prod.mk (q i) ⁻¹' U i from hx)⟩
    · rintro ⟨i, hi, hx⟩
      refine ⟨i, (htag i).mpr hi, ?_⟩
      rw [hchild]
      change x ∈ Prod.mk (q i) ⁻¹' U i
      rw [hq i hi]
      exact hx

lemma universalOpen : Universal (IsOpen : Set Q → Prop) := by
  obtain ⟨b, hb⟩ := exists_seq_basis Q
  refine universalMono (R := IsOpen) (unionUniversal (fun n B => B = b n) (fun n => ?_)) ?_
  · exact ⟨Prod.snd ⁻¹' b n, (hb.isOpen (mem_range_self n)).measurableSet.preimage measurable_snd,
      fun B hB => ⟨fun _ => 0, by subst B; rfl⟩⟩
  · intro B hB
    obtain ⟨J,hJ,hBJ⟩ := hb.open_eq_sUnion hB
    refine ⟨b ⁻¹' J, b, fun _ _ => rfl, ?_⟩
    rw [hBJ]
    ext x
    simp only [mem_sUnion, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨V,hV,hx⟩
      obtain ⟨n,rfl⟩ := hJ hV
      exact ⟨n,hV,hx⟩
    · exact fun ⟨n,hn,hx⟩ => ⟨b n,hn,hx⟩

lemma sigmaStep (ξ : Ordinal.{0}) (A : Set Q) :
    borelSigma ξ A ↔ (ξ = 1 ∧ IsOpen A) ∨ (1 < ξ ∧
      ∃ (β : ℕ → Ordinal.{0}) (_ : ∀ n, β n < ξ) (U : ℕ → Set Q),
        (∀ n, 1 ≤ β n ∧ borelSigma (β n) ((U n)ᶜ)) ∧ A = ⋃ n, U n) := by
  conv_lhs => unfold borelSigma; rw [WellFounded.fix_eq]
  rfl

lemma countLevels (ξ : Ordinal.{0}) (hξ : ξ < Ordinal.omega 1) : Countable (Set.Iio ξ) := by
  have hh := Cardinal.mk_Iio_ordinal ξ
  have hle : ξ.card ≤ Cardinal.aleph0 := Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hξ)
  exact Cardinal.mk_le_aleph0_iff.mp (hh.trans_le (by simpa using Cardinal.lift_le.mpr hle))

lemma universalSigma (ξ : Ordinal.{0}) (hξ : ξ < Ordinal.omega 1) : Universal (borelSigma ξ) := by
  refine wellFounded_lt.induction (C := fun ξ : Ordinal.{0} => ξ < Ordinal.omega 1 → Universal (borelSigma ξ)) ξ ?_ hξ
  intro a ih ha
  by_cases he : a = 1
  · subst a
    apply universalMono universalOpen
    intro B hB
    rcases (sigmaStep 1 B).mp hB with ho | ho
    · exact ho.2
    · exact (lt_irrefl _ ho.1).elim
  have : Countable (Iio a) := countLevels a ha
  let ι := ℕ × (Iio a)
  let R (i : ι) (B : Set Q) := borelSigma i.2.val Bᶜ
  refine universalMono (unionUniversal R (fun i => universalCompl (ih _ (show i.2.val < a from i.2.property)
      (lt_trans (show i.2.val < a from i.2.property) ha)))) ?_
  intro B hB
  rcases (sigmaStep a B).mp hB with ⟨hh,_⟩ | ⟨_,β,hβ,V,hV,rfl⟩
  · exact (he hh).elim
  refine ⟨{i | (i.2 : Ordinal) = β i.1}, fun i => V i.1, ?_, ?_⟩
  · intro i hi
    change (i.2 : Ordinal) = β i.1 at hi
    simpa [R, hi] using (hV i.1).2
  · ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨(n,⟨β n,hβ n⟩),rfl,hn⟩
    · rintro ⟨i,_,hn⟩
      exact ⟨i.1,hn⟩

lemma universalRank (ξ : Ordinal.{0}) (hξ : ξ < Ordinal.omega 1) : Universal (BorelRankLT ξ) := by
  have : Countable (Iio ξ) := countLevels ξ hξ
  let R (i : Iio ξ × Bool) (B : Set Q) := if i.2 then borelSigma i.1.val Bᶜ else borelSigma i.1.val B
  refine universalMono (unionUniversal R (fun ⟨i,b⟩ => ?_)) ?_
  · have h := universalSigma i.val (lt_trans (show i.val < ξ from i.property) hξ)
    cases b with
    | false => exact h
    | true => exact universalCompl h
  · rintro B ⟨β, _, hβ, hB⟩
    have hw : ∃ i : Iio ξ × Bool, R i B := by
      rcases hB with hB | hB
      · exact ⟨(⟨β,hβ⟩,false),hB⟩
      · exact ⟨(⟨β,hβ⟩,true),hB⟩
    obtain ⟨i,hi⟩ := hw
    exact ⟨{i}, fun _ => B, fun j hj => (mem_singleton_iff.mp hj).symm ▸ hi, by simp⟩

lemma inducingClopen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsInducing f) (hb : IsTopologicalBasis {s : Set Y | IsClopen s}) :
    IsTopologicalBasis {s : Set X | IsClopen s} := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.isOpen)
  intro x U hx hU
  have hbi : IsTopologicalBasis (preimage f '' {s : Set Y | IsClopen s}) := by
    rw [hf.eq_induced]
    exact hb.induced f
  obtain ⟨s,⟨t,ht,rfl⟩,hxs,hsub⟩ := hbi.exists_subset_of_mem_open hx hU
  exact ⟨_, ht.preimage hf.continuous, hxs, hsub⟩

lemma idealPreimage {f : Q → Q} (hf : Topology.IsEmbedding f) {A : Set Q}
    (hA : InZeroDimensionalIdeal A) : InZeroDimensionalIdeal (f ⁻¹' A) := by
  obtain ⟨U,hU,hc⟩ := hA
  refine ⟨fun n => f ⁻¹' U n, fun n => ?_, ?_⟩
  · let g : (f ⁻¹' U n : Set Q) → U n := fun x => ⟨f x.val, x.property⟩
    have hg : Topology.IsInducing g := Topology.IsInducing.of_comp
      ((hf.continuous.comp continuous_subtype_val).subtype_mk _) continuous_subtype_val
      (hf.isInducing.comp Topology.IsInducing.subtypeVal)
    exact inducingClopen hg (hU n)
  · simpa only [preimage_iUnion] using preimage_mono (f := f) hc

abbrev evens (x : Q) : Q := fun n => x (2*n)
abbrev odds (x : Q) : Q := fun n => x (2*n+1)
lemma contEvens : Continuous evens := continuous_pi fun _ => continuous_apply _
lemma contOdds : Continuous odds := continuous_pi fun _ => continuous_apply _

def mix (p x : Q) : Q := fun n => if n % 2 = 0 then p (n/2) else x (n/2)

@[simp] lemma evens_mix (p x : Q) : evens (mix p x) = p := by
  funext i
  have h₂ : (2*i)/2 = i := by omega
  simp [mix, h₂]

@[simp] lemma odds_mix (p x : Q) : odds (mix p x) = x := by
  funext i
  have h₂ : (2*i+1)/2 = i := by omega
  simp [mix,h₂]

lemma mixEmb (p : Q) : Topology.IsEmbedding (mix p) := by
  refine Topology.IsEmbedding.of_leftInverse (fun x => odds_mix p x) contOdds ?_
  apply continuous_pi
  intro n
  by_cases h : n % 2 = 0
  · simpa [mix,h] using (continuous_const : Continuous (fun _ : Q => p (n/2)))
  · simpa [mix,h] using (continuous_apply (n/2) : Continuous (fun x : Q => x (n/2)))

end OMA.Mo353871

open Set OMA.S_mo_353871 OMA.Mo353871

theorem OMA.solution : type_of% @OMA.S_mo_353871.main := by
  rintro ⟨α,hα,h⟩
  obtain ⟨U,hU,hS⟩ := universalRank α hα
  let F : Q → Q × Q := fun x => (evens x, x)
  let A := (F ⁻¹' U)ᶜ
  have hA : MeasurableSet A := ((contEvens.prodMk continuous_id).measurable hU).compl
  have hAb : @MeasurableSet Q (borel Q) A := by
    rw [← BorelSpace.measurable_eq (α := Q)]
    exact hA
  obtain ⟨B,_,hB,hI⟩ := h A hAb
  obtain ⟨p,hp⟩ := hS B hB
  have hpre : mix p ⁻¹' symmDiff A B = univ := by
    ext x
    have hbx : mix p x ∈ B ↔ (p,mix p x) ∈ U := by rw [← hp]; rfl
    have hax : mix p x ∈ A ↔ (p,mix p x) ∉ U := by simp [A,F]
    simp only [mem_preimage, Set.mem_symmDiff, hbx, hax, mem_univ, iff_true]
    tauto
  apply cubePositive
  rw [← hpre]
  exact idealPreimage (mixEmb p) hI