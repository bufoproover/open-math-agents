import OMAStatements.S_mo_260502

open MeasureTheory Filter Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace Topology

namespace OMA.MO260502

abbrev Tor := AddCircle (1 : ℝ)
noncomputable abbrev hm : Measure Tor := AddCircle.haarAddCircle
noncomputable abbrev im : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
noncomputable abbrev L := Lp ℂ 2 hm
noncomputable abbrev ch (i : ℤ) := @fourier 1 i
noncomputable abbrev coef (f : Tor → ℂ) := fourierCoeff f
noncomputable abbrev lift (f : ℝ → ℂ) := AddCircle.liftIoc (1 : ℝ) 0 f
noncomputable abbrev basisF : HilbertBasis ℤ ℂ L := fourierBasis

lemma hvol : hm = (volume : Measure Tor) := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm

lemma ioc : volume.restrict (Set.Ioc (0 : ℝ) 1) = im := restrict_Ioc_eq_restrict_Icc

lemma lift_lp {f : ℝ → ℂ} (hf : MemLp f 2 im) : MemLp (lift f) 2 hm := by
  rw [hvol]
  apply MemLp.memLp_liftIoc
  simpa [ioc] using hf

lemma coeff_lift (f : ℝ → ℂ) (n : ℤ) : coef (lift f) n =
    fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) f n := by
  simpa using (fourierCoeff_liftIoc_eq (T := (1 : ℝ)) (a := 0) f n)

lemma lift_on (f : ℝ → ℂ) : (fun x : ℝ => lift f (x : Tor)) =ᵐ[im] f := by
  rw [← ioc]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1))] with x hx
  exact AddCircle.liftIoc_coe_apply (by simpa using hx)

lemma ae_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β}
    (hg : MeasurePreserving g μ ν) {P : β → Prop}
    (h : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂μ, P (g x) := by
  have hh : ∀ᵐ x ∂(Measure.map g μ), P x := by rw [hg.map_eq]; exact h
  exact ae_of_ae_map (μ := μ) (f := g) (p := P) hg.measurable.aemeasurable hh

set_option maxHeartbeats 1000000 in
lemma ae_lift_iff (f : ℝ → ℂ) (P : ℂ → Prop) :
    (∀ᵐ x ∂hm, P (lift f x)) ↔ ∀ᵐ x ∂im, P (f x) := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add, ioc, ← hvol] at h
  have hi := AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)
  have hs : MeasurePreserving (Subtype.val : Set.Ioc (0 : ℝ) (0+1) → ℝ)
      (Measure.comap Subtype.val volume) im := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe measurableSet_Ioc, zero_add, ioc]
  rw [← hvol] at hi
  have hh := hs.comp hi
  constructor
  · intro hp
    have hp' : ∀ᵐ (x : ℝ) ∂im, P (lift f (x : Tor)) := ae_comp h (P := fun x : Tor => P (lift f x)) hp
    filter_upwards [hp', lift_on f] with x hx he
    rwa [he] at hx
  · intro hp
    change ∀ᵐ x ∂hm, P (f ((Subtype.val ∘ ⇑(AddCircle.equivIoc 1 0)) x))
    exact ae_comp hh (P := fun x : ℝ => P (f x)) hp

lemma on_interval : ∀ᵐ x ∂im, x ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

lemma poly_bound (p : Polynomial ℝ) : ∃ B : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖p.eval x‖ ≤ B :=
  (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn p.continuous.continuousOn

lemma nonroot (q : Polynomial ℝ) (hq : q ≠ 0) : ∀ᵐ x ∂im, q.eval x ≠ 0 := by
  classical
  rw [ae_iff]
  refine measure_mono_null (t := (↑q.roots.toFinset : Set ℝ)) ?_ (q.roots.toFinset.finite_toSet.measure_zero im)
  intro x hx
  have hz : q.eval x = 0 := not_not.mp hx
  change x ∈ q.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
  exact hz

lemma chL (i : ℤ) : (basisF i : Tor → ℂ) =ᵐ[hm] ch i := by
  rw [coe_fourierBasis]
  exact coeFn_fourierLp 2 i

lemma innerC (a b : ℂ) : ⟪a,b⟫ = conj a * b := RCLike.inner_apply' a b

lemma sq_co {g : Tor → ℂ} (hg : MemLp g 2 hm) : Summable (fun n : ℤ => ‖coef g n‖ ^ 2) := by
  simpa only [fourierCoeff_congr_ae hg.coeFn_toLp] using (hasSum_sq_fourierCoeff (hg.toLp g)).summable

lemma conv_abs {d f : Tor → ℂ} (hd : MemLp d 2 hm) (hf : MemLp f 2 hm) (n : ℤ) :
    Summable (fun k : ℤ => ‖coef d k * coef f (n-k)‖) := by
  have hs : Summable (fun k : ℤ => ‖coef f (n-k)‖ ^ 2) :=
    (Equiv.subLeft n).summable_iff.mpr (sq_co hf)
  have hh : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  simpa only [norm_mul, Real.rpow_two] using
    Real.summable_mul_of_Lp_Lq_of_nonneg hh (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (by simpa only [Real.rpow_two] using sq_co hd)
      (by simpa only [Real.rpow_two] using hs)

lemma mul_mem {d f : Tor → ℂ} (hd : AEStronglyMeasurable d hm) (hf : MemLp f 2 hm)
    {B : ℝ} (hb : ∀ᵐ x ∂hm, ‖d x‖ ≤ B) : MemLp (fun x => d x * f x) 2 hm := by
  refine hf.of_le_mul (c := B) (hd.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

lemma conv_id {d f : Tor → ℂ} (hd : MemLp d 2 hm) (hf : MemLp f 2 hm) (n : ℤ) :
    (∑' k : ℤ, coef d k * coef f (n-k)) = coef (fun x => d x * f x) n := by
  have hc : MemLp (fun x => conj (f x)) 2 hm :=
    hf.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall (by simp))
  have hv : MemLp (fun x => ch n x * conj (f x)) 2 hm :=
    mul_mem (ch n).continuous.aestronglyMeasurable hc (B := 1)
      (Filter.Eventually.of_forall (fun _ => le_of_eq (Circle.norm_coe _)))
  let v := hv.toLp _
  have hvv : (v : Tor → ℂ) =ᵐ[hm] fun x => ch n x * conj (f x) := hv.coeFn_toLp
  have hvk (k : ℤ) : ⟪v, basisF k⟫ = coef f (n-k) := by
    rw [L2.inner_def]
    change (∫ x, ⟪v x, (basisF k) x⟫ ∂hm) = ∫ x, ch (-(n-k)) x • f x ∂hm
    apply integral_congr_ae
    filter_upwards [hvv, chL k] with x hx hk
    simp only [hx, hk, innerC, map_mul, starRingEnd_apply, star_star, smul_eq_mul]
    rw [show -(n-k) = -n+k by ring, fourier_add, fourier_neg, starRingEnd_apply]
    ring
  have hvd : ⟪v, hd.toLp d⟫ = coef (fun x => d x * f x) n := by
    rw [L2.inner_def]
    change (∫ x, ⟪v x, (hd.toLp d) x⟫ ∂hm) = ∫ x, ch (-n) x • (d x * f x) ∂hm
    apply integral_congr_ae
    filter_upwards [hvv, hd.coeFn_toLp] with x hx hd'
    simp only [hx, hd', innerC, map_mul, starRingEnd_apply, star_star, smul_eq_mul]
    rw [fourier_neg, starRingEnd_apply]
    ring
  have hs := (innerSL ℂ v).hasSum (hasSum_fourier_series_L2 (hd.toLp d))
  have he : (fun k : ℤ => (innerSL ℂ v) (fourierCoeff (hd.toLp d) k • fourierLp 2 k)) =
      fun k => coef d k * coef f (n-k) := by
    funext k
    simp only [map_smul, innerSL_apply_apply, smul_eq_mul]
    rw [fourierCoeff_congr_ae hd.coeFn_toLp, ← coe_fourierBasis, hvk]
  rw [he] at hs
  exact hs.tsum_eq.trans hvd

abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))
noncomputable def part {n : ℕ} (m : ℤ) (u : E n) : L := ∑ k, u k • basisF ((k.val : ℤ) + m)
noncomputable def toe (b : ℤ → ℂ) (n : ℕ) : E n →L[ℂ] E n :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (n+1))) (Matrix.of (fun j k : Fin (n+1) => b ((j.val : ℤ) - k.val)))

lemma toep {b : ℤ → ℂ} {n : ℕ} (u : E n) (j : Fin (n+1)) :
    toe b n u j = ∑ k : Fin (n+1), b ((j.val : ℤ) - k.val) * u k := by
  simp only [toe, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]

lemma part_inner {n : ℕ} (m : ℤ) (u v : E n) : ⟪part m u, part m v⟫ = ⟪u,v⟫ := by
  have h := basisF.orthonormal.comp (fun i : Fin (n+1) => (i.val : ℤ) + m)
    (show Function.Injective (fun i : Fin (n+1) => (i.val : ℤ) + m) by
      intro a b e
      apply Fin.ext
      dsimp at e
      omega)
  rw [part, part, PiLp.inner_apply]
  simpa only [innerC, Function.comp_apply] using Orthonormal.inner_sum h u.ofLp v.ofLp Finset.univ

lemma re_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (u : V) :
    (⟪u,u⟫ : ℂ).re = ‖u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

lemma part_norm {n : ℕ} (m : ℤ) (u : E n) : ‖part m u‖ = ‖u‖ := by
  have h := congrArg Complex.re (part_inner m u u)
  simp only [re_self] at h
  nlinarith [norm_nonneg (part m u), norm_nonneg u]

lemma part_apply {n : ℕ} (m : ℤ) (u : E n) : (part m u : Tor → ℂ) =ᵐ[hm]
    fun x => ∑ i : Fin (n+1), u i * ch ((i.val : ℤ)+m) x := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hh (i : Fin (n+1)) : (u i • basisF ((i.val : ℤ)+m) : L) =ᵐ[hm]
      fun x => u i * ch ((i.val : ℤ)+m) x := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [chL ((i.val : ℤ)+m)] with x hx
    simp only [Pi.smul_apply, hx, smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hh] with x hx
  simp only [hx]

noncomputable def modu {g : Tor → ℂ} (hg : MemLp g 2 hm) (i : ℤ) : L :=
  (mul_mem (ch i).continuous.aestronglyMeasurable hg (B := 1)
      (Filter.Eventually.of_forall (fun _ => le_of_eq (Circle.norm_coe _)))).toLp _

lemma modu_ae {g : Tor → ℂ} (hg : MemLp g 2 hm) (i : ℤ) :
    (modu hg i : Tor → ℂ) =ᵐ[hm] fun x => ch i x * g x := MemLp.coeFn_toLp _

lemma modu_inner {g : Tor → ℂ} (hg : MemLp g 2 hm) (i j : ℤ) :
    ⟪basisF i, modu hg j⟫ = coef g (i-j) := by
  rw [L2.inner_def]
  change (∫ x, ⟪(basisF i) x, (modu hg j) x⟫ ∂hm) = ∫ x, ch (-(i-j)) x • g x ∂hm
  apply integral_congr_ae
  filter_upwards [chL i, modu_ae hg j] with x hi hj
  rw [hi, hj, innerC, show -(i-j) = -i+j by ring, fourier_add, fourier_neg, smul_eq_mul, mul_assoc]

noncomputable def polyM {g : Tor → ℂ} (hg : MemLp g 2 hm) {n : ℕ} (m : ℤ) (u : E n) : L :=
  ∑ k, u k • modu hg ((k.val : ℤ) + m)

lemma polyM_ae {g : Tor → ℂ} (hg : MemLp g 2 hm) {n : ℕ} (m : ℤ) (u : E n) :
    (polyM hg m u : Tor → ℂ) =ᵐ[hm] fun x => g x * part m u x := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hh (i : Fin (n+1)) : (u i • modu hg ((i.val : ℤ)+m) : L) =ᵐ[hm]
      fun x => u i * (ch ((i.val : ℤ)+m) x * g x) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [modu_ae hg ((i.val : ℤ)+m)] with x hx
    simp only [Pi.smul_apply, hx, smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hh, part_apply m u] with x hx hu
  simp only [hx, hu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma pair_toe {g : Tor → ℂ} (hg : MemLp g 2 hm) {n : ℕ} (m : ℤ) (u v : E n) :
    ⟪v, toe (coef g) n u⟫ = ⟪part m v, polyM hg m u⟫ := by
  rw [PiLp.inner_apply, part, polyM, sum_inner]
  simp only [innerC, inner_smul_left, inner_sum, inner_smul_right, modu_inner, toep]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [show ((i.val : ℤ)+m)-((j.val : ℤ)+m) = (i.val : ℤ)-j.val by ring]
  ring

lemma toe_le {g : Tor → ℂ} (hg : MemLp g 2 hm) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂hm, ‖g x‖ ≤ C) (n : ℕ) : ‖toe (coef g) n‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  let v := toe (coef g) n u
  have hp : ‖polyM hg 0 u‖ ≤ C * ‖part 0 u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [polyM_ae hg 0 u, hb] with x hx hxb
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right hxb (norm_nonneg _)
  have h : ‖v‖ ^ 2 ≤ ‖v‖ * (C * ‖u‖) := calc
    ‖v‖ ^ 2 = (⟪v,v⟫ : ℂ).re := (re_self v).symm
    _ = (⟪part 0 v, polyM hg 0 u⟫ : ℂ).re := congrArg Complex.re (pair_toe hg 0 u v)
    _ ≤ ‖⟪part 0 v, polyM hg 0 u⟫‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * (C * ‖u‖) := by
      refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
      rw [part_norm] at hp ⊢
      exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  by_cases hv : v = 0
  · change ‖v‖ ≤ _
    rw [hv, norm_zero]
    positivity
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using h) (norm_pos_iff.mpr hv)

lemma reindex (a : ℤ → ℂ) (m : ℕ) :
    part (n := 2*m) (-(m : ℤ)) (WithLp.toLp 2 (fun i : Fin (2*m+1) => a ((i.val : ℤ) - m))) =
      ∑ k ∈ Finset.Icc (-(m : ℤ)) m, a k • basisF k := by
  rw [part]
  apply Finset.sum_bij (fun i _ => (i.val : ℤ) - m)
  · intro i hi
    have hh := i.isLt
    simp only [Finset.mem_Icc]
    omega
  · intro i hi j hj e
    apply Fin.ext
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨⟨(k + m).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp
    omega
  · intro i hi
    simp only [sub_eq_add_neg]

lemma intervals_atTop : Tendsto (fun m : ℕ => Finset.Icc (-(m : ℤ)) m) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  refine eventually_atTop.2 ⟨s.sup Int.natAbs, ?_⟩
  intro m hm k hk
  have h := (Finset.le_sup (f := Int.natAbs) hk).trans hm
  simp only [Finset.mem_Icc]
  omega

lemma dense_parts (v : L) : ∃ u : (m : ℕ) → E (2*m),
    Tendsto (fun m : ℕ => part (-(m : ℤ)) (u m)) atTop (𝓝 v) := by
  refine ⟨fun m => WithLp.toLp 2 (fun i => fourierCoeff v ((i.val : ℤ)-m)), ?_⟩
  simp_rw [reindex, coe_fourierBasis]
  exact (hasSum_fourier_series_L2 v).comp intervals_atTop

noncomputable def mulV {d : Tor → ℂ} (hd : AEStronglyMeasurable d hm) {B : ℝ}
    (hb : ∀ᵐ x ∂hm, ‖d x‖ ≤ B) (u : L) : L := (mul_mem hd (Lp.memLp u) hb).toLp _

lemma mulV_ae {d : Tor → ℂ} (hd : AEStronglyMeasurable d hm) {B : ℝ}
    (hb : ∀ᵐ x ∂hm, ‖d x‖ ≤ B) (u : L) :
    (mulV hd hb u : Tor → ℂ) =ᵐ[hm] fun x => d x * u x := MemLp.coeFn_toLp _

noncomputable def mult {d : Tor → ℂ} (hd : AEStronglyMeasurable d hm) {B : ℝ}
    (hb : ∀ᵐ x ∂hm, ‖d x‖ ≤ B) : L →L[ℂ] L :=
  ({ toFun := mulV hd hb
     map_add' := by
       intro u v
       apply Lp.ext
       filter_upwards [mulV_ae hd hb (u+v), Lp.coeFn_add u v, mulV_ae hd hb u, mulV_ae hd hb v,
          Lp.coeFn_add (mulV hd hb u) (mulV hd hb v)] with x h1 h2 h3 h4 h5
       simp only [h1, h2, h3, h4, h5, Pi.add_apply, mul_add]
     map_smul' := by
       intro c u
       apply Lp.ext
       filter_upwards [mulV_ae hd hb (c • u), Lp.coeFn_smul c u, mulV_ae hd hb u,
          Lp.coeFn_smul c (mulV hd hb u)] with x h1 h2 h3 h4
       simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
       ring } : L →ₗ[ℂ] L).mkContinuous B (by
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [mulV_ae hd hb u, hb] with x h1 h2
    change ‖mulV hd hb u x‖ ≤ B * ‖u x‖
    rw [h1, norm_mul]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

noncomputable def ind (s : Set Tor) : Tor → ℂ := s.indicator (fun _ => 1)

lemma ind_mem {s : Set Tor} (hs : MeasurableSet s) : MemLp (ind s) 2 hm :=
  (memLp_const (1 : ℂ)).indicator hs

lemma ind_bound (s : Set Tor) : ∀ᵐ x ∂hm, ‖ind s x‖ ≤ 1 := by
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [ind, hx]

noncomputable def cut {s : Set Tor} (hs : MeasurableSet s) : L →L[ℂ] L :=
  mult (ind_mem hs).aestronglyMeasurable (ind_bound s)

lemma cut_ae {s : Set Tor} (hs : MeasurableSet s) (u : L) :
    (cut hs u : Tor → ℂ) =ᵐ[hm] fun x => ind s x * u x :=
  mulV_ae (ind_mem hs).aestronglyMeasurable (ind_bound s) u

lemma cut_id {s : Set Tor} (hs : MeasurableSet s) : cut hs ((ind_mem hs).toLp _) = (ind_mem hs).toLp _ := by
  apply Lp.ext
  filter_upwards [cut_ae hs ((ind_mem hs).toLp _), (ind_mem hs).coeFn_toLp] with x hx hi
  rw [hx, hi]
  by_cases hsx : x ∈ s <;> simp [ind, hsx]

lemma test_ae {s : Set Tor} (hs : MeasurableSet s) (h : (ind_mem hs).toLp _ = 0) : hm s = 0 := by
  have hh := (ind_mem hs).coeFn_toLp
  rw [h] at hh
  have he : ∀ᵐ x ∂hm, ind s x = 0 := hh.symm.trans (Lp.coeFn_zero _ _ _)
  rw [ae_iff] at he
  apply measure_mono_null _ he
  intro x hx
  simp [ind, hx]

lemma real_inner (u v : L) : (⟪u,v⟫ : ℂ).re = ∫ x, (⟪u x,v x⟫ : ℂ).re ∂hm := by
  rw [L2.inner_def]
  exact (Complex.reCLM.integral_comp_comm (L2.integrable_inner u v)).symm

lemma re_mul_inner (a b : ℂ) : (⟪a,b*a⟫ : ℂ).re = b.re * ‖a‖ ^ 2 := by
  rw [innerC, show conj a * (b*a) = b * (conj a * a) by ring, Complex.conj_mul']
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma cut_le_pair {g : Tor → ℂ} (hg : ∀ᵐ x ∂hm, 0 ≤ (g x).re)
    {D : ℝ} {s : Set Tor} (hs : MeasurableSet s)
    (hsD : ∀ᵐ x ∂hm, x ∈ s → D ≤ (g x).re) (u v : L)
    (h : (v : Tor → ℂ) =ᵐ[hm] fun x => g x * u x) :
    D * ‖cut hs u‖ ^ 2 ≤ (⟪u,v⟫ : ℂ).re := by
  rw [← re_self, real_inner, real_inner, ← integral_const_mul]
  have intR (w z : L) : Integrable (fun x => (⟪w x,z x⟫ : ℂ).re) hm :=
    Complex.reCLM.integrable_comp (L2.integrable_inner w z)
  apply integral_mono_ae ((intR _ _).const_mul D) (intR _ _)
  filter_upwards [cut_ae hs u, h, hsD, hg] with x hc hx hD hpos
  rw [re_self, hc, hx, re_mul_inner]
  by_cases hxs : x ∈ s
  · simp only [ind, indicator_of_mem hxs, one_mul]
    exact mul_le_mul_of_nonneg_right (hD hxs) (sq_nonneg _)
  · simp only [ind, indicator_of_notMem hxs, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg hpos (sq_nonneg _)

lemma bdd_of_toe {g : Tor → ℂ} (hg : MemLp g 2 hm) (hpos : ∀ᵐ x ∂hm, 0 ≤ (g x).re)
    {C : ℝ} (hC : ∀ n : ℕ, ‖toe (coef g) n‖ ≤ C) : ∀ᵐ x ∂hm, (g x).re ≤ C+1 := by
  let s : Set Tor := {x | C+1 ≤ ((hg.toLp g) x).re}
  have hs : MeasurableSet s := measurableSet_le measurable_const
    (Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable (hg.toLp g)).measurable)
  have hsD : ∀ᵐ x ∂hm, x ∈ s → C+1 ≤ (g x).re := by
    filter_upwards [hg.coeFn_toLp] with x hx hxs
    change C+1 ≤ ((hg.toLp g) x).re at hxs
    rwa [hx] at hxs
  have hest {n : ℕ} (m : ℤ) (u : E n) : (C+1) * ‖cut hs (part m u)‖ ^ 2 ≤ C * ‖part m u‖ ^ 2 := by
    calc
      _ ≤ (⟪part m u, polyM hg m u⟫ : ℂ).re := cut_le_pair hpos hs hsD _ _ (polyM_ae hg m u)
      _ = (⟪u, toe (coef g) n u⟫ : ℂ).re := congrArg Complex.re (pair_toe hg m u u).symm
      _ ≤ ‖⟪u, toe (coef g) n u⟫‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖toe (coef g) n u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (C * ‖u‖) := mul_le_mul_of_nonneg_left
        (((toe (coef g) n).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by rw [part_norm]; ring
  let v : L := (ind_mem hs).toLp _
  obtain ⟨u, hu⟩ := dense_parts v
  have hlim : (C+1) * ‖cut hs v‖ ^ 2 ≤ C * ‖v‖ ^ 2 :=
    le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul ((((cut hs).continuous.tendsto v).comp hu).norm.pow 2))
      (tendsto_const_nhds.mul (hu.norm.pow 2)) (Eventually.of_forall fun m => hest _ _)
  rw [show cut hs v = v from cut_id hs] at hlim
  have hv : v = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖v‖]
  have hn := test_ae hs hv
  have hns : ∀ᵐ x ∂hm, x ∉ s := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hn
  filter_upwards [hns, hg.coeFn_toLp] with x hx he
  apply le_of_lt
  apply lt_of_not_ge
  intro h
  apply hx
  change C+1 ≤ ((hg.toLp g) x).re
  rwa [he]

noncomputable abbrev weight (q : Polynomial ℝ) (x : ℝ) : ℂ := ((q.eval x)^2 : ℝ)
noncomputable abbrev symb (q : Polynomial ℝ) (f : ℝ → ℝ) (x : ℝ) : ℂ := ((q.eval x)^2 * f x : ℝ)

lemma weight_bound (q : Polynomial ℝ) : ∃ B : ℝ, ∀ᵐ x ∂hm, ‖lift (weight q) x‖ ≤ B := by
  obtain ⟨B, hB⟩ := poly_bound (q^2)
  refine ⟨B, (ae_lift_iff _ (fun z => ‖z‖ ≤ B)).2 ?_⟩
  filter_upwards [on_interval] with x hx
  simpa using hB x hx

lemma weight_lp (q : Polynomial ℝ) : MemLp (lift (weight q)) 2 hm := by
  obtain ⟨B, hB⟩ := weight_bound q
  have hl : AEStronglyMeasurable (lift (weight q)) hm := by
    apply (Complex.continuous_ofReal.comp (q.continuous.pow 2)).measurable.comp
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable) |>.aestronglyMeasurable
  simpa using mul_mem hl (memLp_const (1 : ℂ)) hB

lemma symb_eq (q : Polynomial ℝ) (f : ℝ → ℝ) :
    (fun x => lift (weight q) x * lift (fun y => (f y : ℂ)) x) = lift (symb q f) := by
  funext x
  let y : ℝ := (AddCircle.equivIoc 1 0 x : ℝ)
  change weight q y * (f y : ℂ) = symb q f y
  exact (Complex.ofReal_mul _ _).symm

noncomputable def wOn (q : Polynomial ℝ) (f : ℝ → ℝ) (n k : ℤ) : ℂ :=
  fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) (weight q) k *
    fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) (fun x => (f x : ℂ)) (n-k)

lemma wOn_eq (q : Polynomial ℝ) (f : ℝ → ℝ) (n k : ℤ) :
    wOn q f n k = coef (lift (weight q)) k * coef (lift (fun x => (f x : ℂ))) (n-k) := by
  rw [wOn, coeff_lift, coeff_lift]

lemma wOn_sum (q : Polynomial ℝ) (f : ℝ → ℝ) (hf : MemLp (lift (fun x => (f x : ℂ))) 2 hm) :
    (fun n => ∑' k, wOn q f n k) = coef (lift (symb q f)) := by
  funext n
  simp_rw [wOn_eq]
  exact (conv_id (weight_lp q) hf n).trans (congrArg (fun g => coef g n) (symb_eq q f))

end OMA.MO260502

open OMA.MO260502

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_260502.main := by
  intro f hfpos hf
  change ((∃ p q : Polynomial ℝ, q ≠ 0 ∧ ∀ᵐ x ∂im, q.eval x ≠ 0 ∧ f x ≤ p.eval x / q.eval x) ↔
    ∃ q : Polynomial ℝ, q ≠ 0 ∧ (∀ n, Summable (fun k => ‖wOn q f n k‖)) ∧
      ∃ C : ℝ, ∀ n : ℕ, ‖toe (fun j => ∑' k, wOn q f j k) n‖ ≤ C)
  have hfL : MemLp (lift (fun x => (f x : ℂ))) 2 hm := lift_lp hf.ofReal
  have hs (q : Polynomial ℝ) : MemLp (lift (symb q f)) 2 hm := by
    obtain ⟨B, hB⟩ := weight_bound q
    rw [← symb_eq]
    exact mul_mem (weight_lp q).aestronglyMeasurable hfL hB
  have hpos (q : Polynomial ℝ) : ∀ᵐ x ∂hm, 0 ≤ (lift (symb q f) x).re := by
    apply (ae_lift_iff _ (fun z => 0 ≤ z.re)).2
    filter_upwards [on_interval] with x hx
    exact mul_nonneg (sq_nonneg _) (hfpos x hx)
  constructor
  · rintro ⟨p, q, hq, hp⟩
    refine ⟨q, hq, ?_, ?_⟩
    · intro n
      simp_rw [wOn_eq]
      exact conv_abs (weight_lp q) hfL n
    obtain ⟨C, hC⟩ := poly_bound (p*q)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
    have hb : ∀ᵐ x ∂hm, ‖lift (symb q f) x‖ ≤ C := by
      apply (ae_lift_iff _ (fun z => ‖z‖ ≤ C)).2
      filter_upwards [on_interval, hp] with x hx hpx
      have hz : 0 ≤ (q.eval x)^2 * f x := mul_nonneg (sq_nonneg _) (hfpos x hx)
      rw [show symb q f x = ((q.eval x)^2 * f x : ℝ) by rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
      have hh := mul_le_mul_of_nonneg_left hpx.2 (sq_nonneg (q.eval x))
      have he : q.eval x ^ 2 * (p.eval x / q.eval x) = p.eval x * q.eval x := by field_simp
      rw [he] at hh
      exact hh.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC x hx))
    rw [wOn_sum q f hfL]
    exact ⟨C, toe_le (hs q) hC0 hb⟩
  · rintro ⟨q, hq, _, C, hC⟩
    rw [wOn_sum q f hfL] at hC
    have hb := (ae_lift_iff _ (fun z => z.re ≤ C+1)).1 (bdd_of_toe (hs q) (hpos q) hC)
    refine ⟨Polynomial.C (C+1), q^2, pow_ne_zero _ hq, ?_⟩
    filter_upwards [nonroot q hq, hb] with x hx hxb
    simp only [Polynomial.eval_pow, Polynomial.eval_C]
    exact ⟨pow_ne_zero _ hx, (le_div_iff₀ (sq_pos_of_ne_zero hx)).2 (by
      change q.eval x ^ 2 * f x ≤ C+1 at hxb
      simpa only [mul_comm] using hxb)⟩