import OMAStatements.S_mo_250647

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace OMA
open S_mo_250647 (Sample sampleCube gramVolume expectedVolume)

abbrev E250 (d : ℕ) := EuclideanSpace ℝ (Fin d)

def corner250 (d : ℕ) (t : ℝ) : Set (Fin d → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t}

lemma corner250_closed (d : ℕ) (t : ℝ) : IsClosed (corner250 d t) := by
  have h : corner250 d t = ((⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ t}) := by
    ext x; simp [corner250]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

lemma corner250_volume (d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    volume (corner250 d t) = ENNReal.ofReal (t ^ d / (d.factorial : ℝ)) := by
  induction d generalizing t with
  | zero =>
    have h : corner250 0 t = univ := by ext x; simp [corner250, ht]
    rw [h, volume_pi, Measure.pi_of_empty]
    simp
  | succ d ih =>
    classical
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
    have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
    have hS : MeasurableSet (e '' corner250 (d+1) t) := e.measurableSet_image.mpr (corner250_closed _ _).measurableSet
    have hsec (a : ℝ) : (fun y : Fin d → ℝ => (a,y)) ⁻¹' (e '' corner250 (d+1) t) =
        if a ∈ Icc 0 t then corner250 d (t-a) else ∅ := by
      ext y
      change ((a,y) ∈ e '' corner250 (d+1) t) ↔ _
      have heq : e '' corner250 (d+1) t = e.symm ⁻¹' corner250 (d+1) t := by
        ext p
        constructor
        · rintro ⟨v, hv, rfl⟩; simpa only [mem_preimage, e.symm_apply_apply] using hv
        · intro hp; exact ⟨e.symm p, hp, e.apply_symm_apply p⟩
      rw [heq]
      change ((∀ i, 0 ≤ (e.symm (a,y)) i) ∧ ∑ i, (e.symm (a,y)) i ≤ t) ↔ _
      rw [Fin.sum_univ_succ]
      have h0 : e.symm (a,y) 0 = a := by simp [e]
      have hs (i : Fin d) : e.symm (a,y) i.succ = y i := by simp [e]
      rw [h0]
      simp only [hs, Fin.forall_fin_succ, h0]
      split_ifs with ha
      · simp only [corner250, mem_ofPred_eq]; constructor <;> intro h
        · exact ⟨h.1.2, by linarith [h.2]⟩
        · exact ⟨⟨ha.1, h.1⟩, by linarith [h.2]⟩
      · simp only [mem_empty_iff_false, iff_false]
        rintro ⟨⟨h0, hy⟩, hsum⟩
        exact ha ⟨h0, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hy i]⟩
    have hV : volume (e '' corner250 d.succ t) = volume (corner250 d.succ t) := by
      rw [← he.map_eq, e.measurableEmbedding.map_apply, preimage_image_eq _ e.injective]
    rw [← hV]
    change (volume : Measure ℝ).prod volume (e '' corner250 d.succ t) = _
    rw [Measure.prod_apply hS]
    simp_rw [hsec]
    have eq (a : ℝ) : volume (if a ∈ Icc 0 t then corner250 d (t-a) else ∅) =
        (Icc 0 t).indicator (fun a => ENNReal.ofReal ((t-a)^d / (d.factorial : ℝ))) a := by
      by_cases ha : a ∈ Icc 0 t
      · simp [ha, ih _ (sub_nonneg.mpr ha.2)]
      · simp [ha]
    simp_rw [eq]
    rw [lintegral_indicator measurableSet_Icc]
    have hf : Continuous (fun a : ℝ => (t-a)^d / (d.factorial : ℝ)) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc) (ae_restrict_of_forall_mem measurableSet_Icc fun a ha => by have := ha.2; positivity)]
    congr 1
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun a : ℝ => a^d) t]
    simp [integral_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_div, mul_comm]

lemma corner250_hull (d : ℕ) : corner250 d 1 = convexHull ℝ (insert 0 (range fun i : Fin d => Pi.single i (1 : ℝ))) := by
  classical
  apply Subset.antisymm
  · intro x hx
    change (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 at hx
    let w : Fin (d+1) → ℝ := Fin.cons (1 - ∑ i, x i) x
    let z : Fin (d+1) → Fin d → ℝ := Fin.cons 0 (fun i => Pi.single i 1)
    refine mem_convexHull_of_exists_fintype w z (Fin.forall_fin_succ.mpr ⟨sub_nonneg.mpr hx.2, hx.1⟩) ?_ ?_ ?_
    · rw [Fin.sum_univ_succ]; simp [w]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_range_self j)
    · rw [Fin.sum_univ_succ]
      ext i
      simp [w, z, Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  · apply convexHull_min
    · intro x hx
      rcases mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
      · simp [corner250]
      · simp [corner250, Pi.single_apply, apply_ite, eq_comm]
    · intro x hx y hy a b ha hb hab
      change (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 at hx
      change (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 at hy
      change (∀ i, 0 ≤ a * x i + b * y i) ∧ ∑ i, (a * x i + b * y i) ≤ 1
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hab]
      linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]

lemma gram250_geometric (d : ℕ) (x : Sample (d+1)) (e : E250 d →ᵃⁱ[ℝ] E250 (d+1))
    (he : convexHull ℝ (range fun i : Fin (d+1) => (WithLp.toLp 2 (x i) : E250 (d+1))) ⊆ range e) :
    gramVolume d x = (volume (e ⁻¹' convexHull ℝ (range fun i : Fin (d+1) => (WithLp.toLp 2 (x i) : E250 (d+1))))).toReal := by
  classical
  have hc : volume (corner250 d 1) = ENNReal.ofReal (1 / (d.factorial : ℝ)) := by simpa using corner250_volume d 1 zero_le_one
  let p : Fin (d+1) → E250 (d+1) := fun i => WithLp.toLp 2 (x i)
  change _ = (volume (e ⁻¹' convexHull ℝ (range p))).toReal
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let f : E250 d →ₗ[ℝ] E250 (d+1) := b.toBasis.constr ℝ (fun i => p i.succ - p 0)
  let S : Set (E250 d) := WithLp.toLp 2 '' corner250 d 1
  have hS : volume S = volume (corner250 d 1) := by
    let ev := MeasurableEquiv.toLp 2 (Fin d → ℝ)
    change volume (ev '' corner250 d 1) = _
    have h := PiLp.volume_preserving_toLp (Fin d)
    change MeasurePreserving ev volume volume at h
    rw [← h.map_eq, ev.measurableEmbedding.map_apply, preimage_image_eq _ ev.injective]
  have hf (i : Fin d) : f (b i) = p i.succ - p 0 := by simp [f]
  let F : E250 d →ᵃ[ℝ] E250 (d+1) := f.toAffineMap + AffineMap.const ℝ _ (p 0)
  have hF (y : E250 d) : F y = f y + p 0 := rfl
  have hFr : F '' S = convexHull ℝ (range p) := by
    have heq : WithLp.toLp 2 '' corner250 d 1 = convexHull ℝ (insert 0 (range fun i => b i)) := by
      rw [corner250_hull]
      let l := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
      change l.toAffineMap '' _ = _
      rw [AffineMap.image_convexHull]
      congr 1
      rw [image_insert_eq, ← range_comp]
      have hh : l.toAffineMap ∘ (fun i => Pi.single i (1 : ℝ)) = fun i => b i := by
        funext i
        exact (EuclideanSpace.basisFun_apply (Fin d) ℝ i).symm
      rw [hh]
      simp
    change F '' (WithLp.toLp 2 '' corner250 d 1) = _
    rw [heq, AffineMap.image_convexHull]
    congr 1
    rw [image_insert_eq, ← range_comp]
    rw [show F 0 = p 0 by simp [hF]]
    have h : F ∘ (fun i => b i) = fun i => p (Fin.succ i) := by funext i; simp [hF, hf]
    rw [h]
    ext y
    simp [Fin.exists_fin_succ, eq_comm]
  have hDet : ((f.normDet : ℝ) ^ 2) = (Matrix.transpose (Matrix.of fun i (j : Fin d) => x j.succ i - x 0 i) * (Matrix.of fun i (j : Fin d) => x j.succ i - x 0 i)).det := by
    calc
      _ = (Matrix.gram ℝ fun j => f (b j)).det := LinearMap.normDet_sq_eq_det_gram f b
      _ = _ := by
        congr 1
        ext i j
        simp [Matrix.gram, Matrix.mul_apply, hf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, p, mul_comm]
  have hFin : Module.finrank ℝ (E250 d) = d := by simp
  have hI := e.isometry.euclideanHausdorffMeasure_preimage (d := d) (convexHull ℝ (range p))
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, inter_eq_left.mpr he] at hI
  rw [hI, ← hFr]
  have hFimage : F '' S = (fun y : E250 (d+1) => y + p 0) '' (f '' S) := by
    calc
      _ = (fun y => f y + p 0) '' S := rfl
      _ = _ := (image_image (f := f) (g := fun y => y + p 0) S).symm
  have hM := LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume f S
  rw [hFin] at hM
  rw [hFimage, (isometry_add_right (p 0)).euclideanHausdorffMeasure_image, hM, hS, hc, ENNReal.toReal_mul]
  have hn : 0 ≤ (f.normDet : ℝ) := f.normDet_nonneg
  simp [S_mo_250647.gramVolume, ← hDet, Real.sqrt_sq hn, ENNReal.toReal_ofReal, hn, div_eq_mul_inv]

noncomputable def gram250 {d : ℕ} (x : Sample (d+1)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k => ∑ i : Fin (d+1), (x j.succ i - x 0 i) * (x k.succ i - x 0 i)

lemma gram250_eq {d : ℕ} (x : Sample (d+1)) : gramVolume d x = Real.sqrt (gram250 x).det / (d.factorial : ℝ) := rfl

lemma gram250_nonneg {d : ℕ} (x : Sample (d+1)) : 0 ≤ (gram250 x).det := by
  let A : Matrix (Fin (d+1)) (Fin d) ℝ := Matrix.of fun i j => x j.succ i - x 0 i
  have h : A.conjTranspose = A.transpose := Matrix.conjTranspose_eq_transpose_of_trivial _
  change 0 ≤ (A.transpose * A).det
  rw [← h]
  exact (Matrix.posSemidef_conjTranspose_mul_self A).det_nonneg

lemma gram250_cont (d : ℕ) : Continuous (gramVolume d) := by
  change Continuous (fun x : Sample (d+1) => Real.sqrt (gram250 x).det / (d.factorial : ℝ))
  apply Continuous.div_const
  apply Real.continuous_sqrt.comp
  unfold gram250
  fun_prop

lemma abs_mul250 {a b c d B C : ℝ} (ha : |a| ≤ B) (hd : |d| ≤ C) :
    |a*b-c*d| ≤ B * |b-d| + |a-c| * C := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  exact (abs_add_le ..).trans (by rw [abs_mul, abs_mul]; gcongr)

lemma abs_prod250 {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C)
    (ha : ∀ i ∈ s, |a i| ≤ B) (hb : ∀ i ∈ s, |b i| ≤ B) (hc : ∀ i ∈ s, |a i - b i| ≤ C) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * B^s.card * C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha' : ∀ j ∈ s, |a j| ≤ B := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hb' : ∀ j ∈ s, |b j| ≤ B := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hc' : ∀ j ∈ s, |a j - b j| ≤ C := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hbp : |∏ j ∈ s, b j| ≤ B ^ s.card := by
      rw [Finset.abs_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) hb'
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ ≤ B * |(∏ j ∈ s, a j) - ∏ j ∈ s, b j| + |a i - b i| * B ^ s.card :=
        abs_mul250 (ha i (Finset.mem_insert_self ..)) hbp
      _ ≤ B * ((s.card : ℝ) * B ^ s.card * C) + C * B ^ s.card := by
        gcongr
        · exact ih ha' hb' hc'
        · exact hc i (Finset.mem_insert_self ..)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ C * B^s.card by positivity)
        nlinarith

lemma gram250_holder (d : ℕ) (x y : Sample (d+1)) (hx : x ∈ sampleCube (d+1)) (hy : y ∈ sampleCube (d+1))
    (δ : ℝ) (hδ : 0 ≤ δ) (hxy : ∀ i j, |x i j - y i j| ≤ δ) :
    |gramVolume d x - gramVolume d y| ≤ Real.sqrt ((4 * d.factorial * d * (d+1) * ((d+1 : ℝ)^d)) * δ) := by
  have ab (z : Sample (d+1)) (hz : z ∈ sampleCube (d+1)) (i j : Fin (d+1)) : |z j i - z 0 i| ≤ 1 := by
    have hl (v w : Fin (d+1)) : 0 ≤ z v w := hz.1 v w
    have hu (v w : Fin (d+1)) : z v w ≤ 1 := hz.2 v w
    exact abs_le.mpr ⟨by linarith [hl j i, hu 0 i], by linarith [hu j i, hl 0 i]⟩
  have ad (i j : Fin (d+1)) : |(x j i - x 0 i) - (y j i - y 0 i)| ≤ 2*δ := by
    rw [show (x j i - x 0 i) - (y j i - y 0 i) = (x j i - y j i) - (x 0 i - y 0 i) by ring]
    linarith [abs_sub (x j i - y j i) (x 0 i - y 0 i), hxy j i, hxy 0 i]
  have gbound (z : Sample (d+1)) (hz : z ∈ sampleCube (d+1)) (j k : Fin d) : |gram250 z j k| ≤ d+1 := by
    calc
      _ ≤ ∑ i : Fin (d+1), |(z j.succ i - z 0 i) * (z k.succ i - z 0 i)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _ : Fin (d+1), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_one₀ (ab z hz i _) (abs_nonneg _) (ab z hz i _)
      _ = _ := by simp
  have gdiff (j k : Fin d) : |gram250 x j k - gram250 y j k| ≤ 4*(d+1)*δ := by
    change |(∑ i : Fin (d+1), _) - ∑ i : Fin (d+1), _| ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ : Fin (d+1), 4*δ := Finset.sum_le_sum fun i _ => by
        linarith [abs_mul250 (b := x k.succ i - x 0 i) (c := y j.succ i - y 0 i) (ab x hx i j.succ) (ab y hy i k.succ), ad i j.succ, ad i k.succ]
      _ = _ := by simp; ring
  have hD : |(gram250 x).det - (gram250 y).det| ≤ (4 * d.factorial * d * (d+1) * ((d+1 : ℝ)^d)) * δ := by
    rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin d), (d : ℝ) * (d+1)^d * (4*(d+1)*δ) := by
        apply Finset.sum_le_sum
        intro σ _
        simp only [Units.smul_def, zsmul_eq_mul, ← mul_sub, abs_mul]
        have hsign : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by exact_mod_cast Equiv.Perm.sign_abs σ
        rw [hsign, one_mul]
        have hB : (1:ℝ) ≤ d+1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        simpa using abs_prod250 Finset.univ (fun i => gram250 x (σ i) i) (fun i => gram250 y (σ i) i) hB
          (by positivity : 0 ≤ 4*((d:ℝ)+1)*δ) (fun i _ => gbound x hx _ _) (fun i _ => gbound y hy _ _) (fun i _ => gdiff _ _)
      _ = _ := by simp [Fintype.card_perm]; ring
  rw [gram250_eq, gram250_eq, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (d.factorial : ℝ))]
  apply (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos d)).trans
  have tst (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : |a-b| ≤ c) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt c := by
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hb
    have h3 := Real.sq_sqrt hc
    have habs := abs_le.mp h
    have hsa := Real.sqrt_nonneg a
    have hsb := Real.sqrt_nonneg b
    have hsc := Real.sqrt_nonneg c
    rw [abs_le]
    constructor <;> by_contra! H
    · nlinarith [mul_nonneg hsa hsc,
        mul_pos (show 0 < Real.sqrt b - (Real.sqrt a + Real.sqrt c) by linarith)
          (show 0 < Real.sqrt b + (Real.sqrt a + Real.sqrt c) by linarith)]
    · nlinarith [mul_nonneg hsb hsc,
        mul_pos (show 0 < Real.sqrt a - (Real.sqrt b + Real.sqrt c) by linarith)
          (show 0 < Real.sqrt a + (Real.sqrt b + Real.sqrt c) by linarith)]
  exact tst _ _ _ (gram250_nonneg x) (gram250_nonneg y) ((abs_nonneg _).trans hD) hD

noncomputable def grid250 {n m : ℕ} (a : Fin n → Fin n → Fin m) : Sample n := fun i j => (a i j : ℕ) / (m : ℝ)

def box250 {n m : ℕ} (a : Fin n → Fin n → Fin m) : Set (Sample n) :=
  univ.pi fun i => univ.pi fun j => Ico (grid250 a i j) (grid250 a i j + 1 / m)

lemma box250_data {n m : ℕ} (a : Fin n → Fin n → Fin m) :
    MeasurableSet (box250 a) ∧ volume (box250 a) = ENNReal.ofReal (1 / ((m : ℝ) ^ (n*n))) := by
  constructor
  · exact MeasurableSet.pi countable_univ fun i _ => MeasurableSet.pi countable_univ fun j _ => measurableSet_Ico
  · rw [box250, volume_pi, Measure.pi_pi]
    simp_rw [volume_pi, Measure.pi_pi, Real.volume_Ico, add_sub_cancel_left]
    simp [← pow_mul, ← ENNReal.ofReal_pow, inv_pow]

lemma box250_partition {n m : ℕ} (hm : 0 < m) :
    (⋃ a : Fin n → Fin n → Fin m, box250 a) = (univ.pi fun _ : Fin n => univ.pi fun _ : Fin n => Ico (0 : ℝ) 1) ∧
    Pairwise (Function.onFun Disjoint (@box250 n m)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have mem (a : Fin n → Fin n → Fin m) (x : Sample n) : x ∈ box250 a ↔
      ∀ i j, ((a i j : ℕ) : ℝ) ≤ x i j * m ∧ x i j * m < ((a i j : ℕ) : ℝ) + 1 := by
    simp only [box250, mem_univ_pi, mem_Ico, grid250, ← add_div, div_le_iff₀ hmR, lt_div_iff₀ hmR]
  have regular (x : Sample n) (hx : ∀ i j, x i j ∈ Ico (0 : ℝ) 1) :
      ∃ a : Fin n → Fin n → Fin m, x ∈ box250 a := by
    let a (i j : Fin n) : Fin m := ⟨⌊x i j * m⌋₊, (Nat.floor_lt (mul_nonneg (hx i j).1 hmR.le)).mpr (by nlinarith [(hx i j).2])⟩
    refine ⟨a, (mem _ _).mpr fun i j => ⟨?_, ?_⟩⟩
    · exact Nat.floor_le (mul_nonneg (hx i j).1 hmR.le)
    · exact Nat.lt_floor_add_one _
  constructor
  · ext x
    simp only [mem_iUnion, mem_univ_pi]
    constructor
    · rintro ⟨a, ha⟩ i j
      have h := (mem a x).mp ha i j
      have h' : (((a i j : ℕ) : ℝ) + 1) ≤ m := by exact_mod_cast (a i j).isLt
      exact ⟨nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h.1) hmR, by nlinarith [h.2]⟩
    · exact regular x
  · intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro x ha hb
    apply hab
    funext i j
    apply Fin.ext
    have key (u : Fin m) (hu : (u : ℕ) ≤ x i j * (m : ℝ) ∧ x i j * m < (u : ℕ) + 1) :
        ⌊x i j * (m : ℝ)⌋₊ = (u : ℕ) := by
      exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hu.1)).mpr hu
    exact (key _ ((mem a x).mp ha i j)).symm.trans (key _ ((mem b x).mp hb i j))

lemma cube250_ae (n : ℕ) : (univ.pi fun _ : Fin n => univ.pi fun _ : Fin n => Ico (0 : ℝ) 1) =ᵐ[(volume : Measure (Sample n))] sampleCube n := by
  have h (i j : Fin n) : ∀ᵐ x : Sample n ∂volume, x i j ≠ (1 : ℝ) := by
    have hi : Measure.QuasiMeasurePreserving (fun x : Sample n => x i) volume volume := by
      simpa only [volume_pi] using Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure (Fin n → ℝ))) i
    have hj : Measure.QuasiMeasurePreserving (fun x : Fin n → ℝ => x j) volume volume := by
      simpa only [volume_pi] using Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ)) j
    exact (hj.comp hi).ae (show ∀ᵐ x : ℝ ∂volume, x ≠ (1 : ℝ) by rw [ae_iff]; simp)
  have hall : ∀ᵐ x : Sample n ∂volume, ∀ i j, x i j ≠ (1 : ℝ) := by
    simpa only [ae_all_iff] using h
  filter_upwards [hall] with x hx
  apply propext
  change (x ∈ (univ.pi fun _ : Fin n => univ.pi fun _ : Fin n => Ico (0 : ℝ) 1)) ↔ (x ∈ sampleCube n)
  simp only [mem_univ_pi, sampleCube, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, mem_Ico]
  constructor
  · intro h; exact ⟨fun i j => (h i j).1, fun i j => (h i j).2.le⟩
  · intro h i j; exact ⟨h.1 i j, lt_of_le_of_ne (h.2 i j) (hx i j)⟩

lemma box250_in {n m : ℕ} (hm : 0 < m) (a : Fin n → Fin n → Fin m) : box250 a ⊆ sampleCube n := by
  intro x hx
  have hx' : x ∈ (⋃ a : Fin n → Fin n → Fin m, box250 a) := mem_iUnion.mpr ⟨a, hx⟩
  rw [(box250_partition hm).1] at hx'
  simp only [mem_univ_pi, mem_Ico] at hx'
  exact ⟨fun i j => (hx' i j).1, fun i j => (hx' i j).2.le⟩

lemma grid250_in {n m : ℕ} (hm : 0 < m) (a : Fin n → Fin n → Fin m) : grid250 a ∈ sampleCube n := by
  apply box250_in hm a
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  exact mem_univ_pi.mpr fun i => mem_univ_pi.mpr fun j => ⟨le_rfl, by linarith [show 0 < (1:ℝ)/m by positivity]⟩

lemma grid250_close {n m : ℕ} (a : Fin n → Fin n → Fin m) {x : Sample n} (hx : x ∈ box250 a) :
    ∀ i j, |x i j - grid250 a i j| ≤ 1/(m : ℝ) := by
  simp only [box250, mem_univ_pi, mem_Ico] at hx
  intro i j
  rw [abs_of_nonneg (sub_nonneg.mpr (hx i j).1)]
  linarith [(hx i j).2]

lemma grid250_avg {n m : ℕ} (hm : 0 < m) {f : Sample n → ℝ} (hf : Continuous f)
    (v : (Fin n → Fin n → Fin m) → ℝ) (ε : ℝ)
    (h : ∀ a x, x ∈ box250 a → |f x - v a| ≤ ε) :
    |(∫ x in sampleCube n, f x ∂volume) - (∑ a, v a) / (m : ℝ)^(n*n)| ≤ ε := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let c : ℝ := 1 / (m : ℝ)^(n*n)
  have hc : 0 ≤ c := by positivity
  have hme (a : Fin n → Fin n → Fin m) := (box250_data a).1
  have hvol (a : Fin n → Fin n → Fin m) : volume.real (box250 a) = c := by
    rw [Measure.real, (box250_data a).2, ENNReal.toReal_ofReal hc]
  have hInt : IntegrableOn f (sampleCube n) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hIntBox (a : Fin n → Fin n → Fin m) : IntegrableOn f (box250 a) := hInt.mono_set (box250_in hm a)
  have HB (a : Fin n → Fin n → Fin m) : |(∫ x in box250 a, f x ∂volume) - v a * c| ≤ ε*c := by
    have : IsFiniteMeasure (volume.restrict (box250 a)) := by
      constructor
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, (box250_data a).2]
      exact ENNReal.ofReal_lt_top
    have hi : Integrable (fun _ : Sample n => v a) (volume.restrict (box250 a)) := integrable_const _
    have H := norm_integral_le_of_norm_le_const (μ := volume.restrict (box250 a))
      (f := fun x => f x - v a) (C := ε) (ae_restrict_of_forall_mem (hme a) fun x hx => by simpa [Real.norm_eq_abs] using h a x hx)
    rw [integral_sub (hIntBox a) hi, integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ← Measure.real, hvol, smul_eq_mul, mul_comm c (v a), Real.norm_eq_abs] at H
    exact H
  have hp := box250_partition (n := n) hm
  have hAE : (⋃ a : Fin n → Fin n → Fin m, box250 a) =ᵐ[(volume : Measure (Sample n))] sampleCube n := by
    rw [hp.1]; exact cube250_ae n
  rw [setIntegral_congr_set hAE.symm, integral_iUnion hme hp.2 ((integrableOn_congr_set_ae hAE).mpr hInt), tsum_fintype]
  change |(∑ a, ∫ x in box250 a, f x ∂volume) - (∑ a, v a) / (m : ℝ)^(n*n)| ≤ ε
  rw [show (∑ a, v a) / (m : ℝ)^(n*n) = ∑ a, v a * c by rw [← Finset.sum_mul]; ring, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun a _ => HB a).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  rw [← pow_mul]
  dsimp [c]
  field_simp
  exact le_rfl

abbrev Z250 := ℕ × ℕ
noncomputable def val250 (p : Z250) : ℝ := (p.1 : ℝ) - p.2
def add250 (p q : Z250) : Z250 := (p.1 + q.1, p.2 + q.2)
def mul250 (p q : Z250) : Z250 := (p.1*q.1+p.2*q.2, p.1*q.2+p.2*q.1)

@[simp] lemma val250_add (p q : Z250) : val250 (add250 p q) = val250 p + val250 q := by simp [val250, add250, Nat.cast_add]; ring
@[simp] lemma val250_mul (p q : Z250) : val250 (mul250 p q) = val250 p * val250 q := by simp [val250, mul250, Nat.cast_add, Nat.cast_mul]; ring

lemma prim250_add : Primrec₂ add250 := by
  exact (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

lemma prim250_mul : Primrec₂ mul250 := by
  let p : Z250 × Z250 → ℕ := fun t => t.1.1
  let q : Z250 × Z250 → ℕ := fun t => t.1.2
  let r : Z250 × Z250 → ℕ := fun t => t.2.1
  let s : Z250 × Z250 → ℕ := fun t => t.2.2
  have hp : Primrec p := Primrec.fst.comp Primrec.fst
  have hq : Primrec q := Primrec.snd.comp Primrec.fst
  have hr : Primrec r := Primrec.fst.comp Primrec.snd
  have hs : Primrec s := Primrec.snd.comp Primrec.snd
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp hp hr) (Primrec.nat_mul.comp hq hs)).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hp hs) (Primrec.nat_mul.comp hq hr))

def fold250 {α : Type*} (op : α → α → α) (z : α) (f : ℕ → α) (n : ℕ) : α := Nat.rec z (fun i v => op v (f i)) n

lemma prim250_fold {α β : Type*} [Primcodable α] [Primcodable β] {b : α → ℕ} {f : α → ℕ → β}
    {op : β → β → β} (z : β) (ho : Primrec₂ op) (hb : Primrec b) (hf : Primrec₂ f) :
    Primrec (fun a => fold250 op z (f a) (b a)) :=
  Primrec.nat_rec' hb (Primrec.const z) ((ho.comp (Primrec.snd.comp Primrec.snd)
    (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂)

@[simp] lemma val250_sum (f : ℕ → Z250) (n : ℕ) : val250 (fold250 add250 (0,0) f n) = ∑ i : Fin n, val250 (f i) := by
  induction n with
  | zero => simp [fold250, val250]
  | succ n ih =>
    change val250 (add250 (fold250 add250 (0,0) f n) (f n)) = _
    simp [ih, Fin.sum_univ_castSucc]

@[simp] lemma val250_prod (f : ℕ → Z250) (n : ℕ) : val250 (fold250 mul250 (1,0) f n) = ∏ i : Fin n, val250 (f i) := by
  induction n with
  | zero => simp [fold250, val250]
  | succ n ih =>
    change val250 (mul250 (fold250 mul250 (1,0) f n) (f n)) = _
    simp [ih, Fin.prod_univ_castSucc]

lemma fold250_sum (f : ℕ → ℕ) (n : ℕ) : fold250 Nat.add 0 f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [fold250]
  | succ n ih =>
    change fold250 Nat.add 0 f n + f n = _
    simp [ih, Fin.sum_univ_castSucc]

def digit250 (m a i : ℕ) : ℕ := a / m^i % m

lemma prim250_pow : Primrec₂ (fun (m n : ℕ) => m^n) := by
  have h := Primrec.nat_rec (Primrec.const 1 : Primrec (fun _ : ℕ => (1 : ℕ)))
    ((Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂ :
      Primrec₂ (fun m (p : ℕ × ℕ) => p.2*m))
  exact h.of_eq (fun m n => by induction n with | zero => rfl | succ n ih => simpa only [pow_succ] using congrArg (· * m) ih)

lemma prim250_digit {α : Type*} [Primcodable α] {m a i : α → ℕ}
    (hm : Primrec m) (ha : Primrec a) (hi : Primrec i) : Primrec (fun x => digit250 (m x) (a x) (i x)) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp ha (prim250_pow.comp hm hi)) hm

def entry250 (d m a j k : ℕ) : Z250 :=
  fold250 add250 (0,0) (fun i =>
    mul250 (digit250 m a ((j+1)*(d+1)+i), digit250 m a i)
      (digit250 m a ((k+1)*(d+1)+i), digit250 m a i)) (d+1)

def signTerm250 (m a i j : ℕ) : Z250 :=
  if j < i then (if digit250 m a i = digit250 m a j then (0,0) else if digit250 m a i ≤ digit250 m a j then (0,1) else (1,0)) else (1,0)

def det250 (d m a : ℕ) : Z250 :=
  fold250 add250 (0,0) (fun p =>
    mul250 (fold250 mul250 (1,0) (fun i => fold250 mul250 (1,0) (fun j => signTerm250 d p i j) d) d)
      (fold250 mul250 (1,0) (fun i => entry250 d m a (digit250 d p i) i) d)) (d^d)

lemma prim250_entry {α : Type*} [Primcodable α] {d m a j k : α → ℕ}
    (hd : Primrec d) (hm : Primrec m) (ha : Primrec a) (hj : Primrec j) (hk : Primrec k) :
    Primrec (fun x => entry250 (d x) (m x) (a x) (j x) (k x)) := by
  unfold entry250
  apply prim250_fold (0,0) prim250_add (Primrec.succ.comp hd)
  have G (t : α → ℕ) (ht : Primrec t) : Primrec (fun x : α × ℕ =>
      (digit250 (m x.1) (a x.1) ((t x.1 + 1)*(d x.1+1)+x.2), digit250 (m x.1) (a x.1) x.2)) :=
    (prim250_digit (hm.comp Primrec.fst) (ha.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.succ.comp (ht.comp Primrec.fst))
        (Primrec.succ.comp (hd.comp Primrec.fst))) Primrec.snd)).pair
      (prim250_digit (hm.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd)
  exact (prim250_mul.comp (G j hj) (G k hk)).to₂

lemma prim250_sign {α : Type*} [Primcodable α] {m a i j : α → ℕ}
    (hm : Primrec m) (ha : Primrec a) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => signTerm250 (m x) (a x) (i x) (j x)) := by
  unfold signTerm250
  exact Primrec.ite (Primrec.nat_lt.comp hj hi)
    (Primrec.ite (Primrec.eq.comp (prim250_digit hm ha hi) (prim250_digit hm ha hj)) (Primrec.const (0,0))
      (Primrec.ite (Primrec.nat_le.comp (prim250_digit hm ha hi) (prim250_digit hm ha hj)) (Primrec.const (0,1)) (Primrec.const (1,0)))) (Primrec.const (1,0))

lemma prim250_det {α : Type*} [Primcodable α] {d m a : α → ℕ}
    (hd : Primrec d) (hm : Primrec m) (ha : Primrec a) :
    Primrec (fun x => det250 (d x) (m x) (a x)) := by
  unfold det250
  apply prim250_fold (0,0) prim250_add (prim250_pow.comp hd hd)
  unfold Primrec₂
  apply prim250_mul.comp
  · apply prim250_fold (1,0) prim250_mul (hd.comp Primrec.fst)
    unfold Primrec₂
    apply prim250_fold (1,0) prim250_mul ((hd.comp Primrec.fst).comp Primrec.fst)
    exact (prim250_sign (((hd.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  · apply prim250_fold (1,0) prim250_mul (hd.comp Primrec.fst)
    exact (prim250_entry ((hd.comp Primrec.fst).comp Primrec.fst) ((hm.comp Primrec.fst).comp Primrec.fst)
      ((ha.comp Primrec.fst).comp Primrec.fst) (prim250_digit ((hd.comp Primrec.fst).comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst) Primrec.snd) Primrec.snd).to₂

lemma sign250_eq {d : ℕ} (σ : Equiv.Perm (Fin d)) : Equiv.Perm.sign σ = σ.signAux := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul σ i j hij ih => rw [map_mul, Equiv.Perm.signAux_mul, ih, Equiv.Perm.sign_swap hij, Equiv.Perm.signAux_swap hij]

lemma signTerm250_product {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (∏ i : Fin d, ∏ j : Fin d, val250 (signTerm250 d (finFunctionFinEquiv (σ : Fin d → Fin d)) i j)) =
      (((σ.signAux : ℤˣ) : ℤ) : ℝ) := by
  classical
  let u := @finFunctionFinEquiv d d
  change (∏ i : Fin d, ∏ j : Fin d, val250 (signTerm250 d (u σ) i j)) = _
  have hd (f : Fin d → Fin d) (i : Fin d) : digit250 d (u f) i = f i := congrArg (fun g : Fin d → Fin d => (g i : ℕ)) (u.symm_apply_apply f)
  unfold Equiv.Perm.signAux
  simp only [← Units.coeHom_apply, map_prod, Int.cast_prod]
  have hp (i j : Fin d) : val250 (signTerm250 d (u σ) i j) =
      if (⟨i,j⟩ : Σ _ : Fin d, Fin d) ∈ Equiv.Perm.finPairsLT d then if σ i ≤ σ j then -1 else 1 else 1 := by
    by_cases h : j < i
    · have hn : (σ i : ℕ) ≠ σ j := by exact fun he => h.ne (σ.injective (Fin.ext he)).symm
      rw [signTerm250, if_pos (show (j : ℕ) < i from h), if_pos (Equiv.Perm.mem_finPairsLT.mpr h)]
      simp only [hd, if_neg hn]
      by_cases hl : σ i ≤ σ j
      · rw [if_pos (show (σ i : ℕ) ≤ σ j from hl), if_pos hl]; norm_num [val250]
      · rw [if_neg (show ¬ (σ i : ℕ) ≤ σ j from hl), if_neg hl]; norm_num [val250]
    · rw [signTerm250, if_neg (show ¬ (j : ℕ) < i from h), if_neg (fun hh => h (Equiv.Perm.mem_finPairsLT.mp hh))]
      norm_num [val250]
  simp_rw [hp]
  rw [Finset.prod_sigma']
  rw [← Finset.prod_filter]
  have heq : (Finset.univ.sigma (fun _ : Fin d => (Finset.univ : Finset (Fin d)))).filter (fun x => x ∈ Equiv.Perm.finPairsLT d) = Equiv.Perm.finPairsLT d := by ext; simp
  rw [heq]
  apply Finset.prod_congr rfl
  intro p _
  split <;> simp_all

lemma det250_eval (d m a : ℕ) :
    val250 (det250 d m a) = (Matrix.of fun j k : Fin d => val250 (entry250 d m a j k)).det := by
  classical
  simp only [det250, val250_sum, val250_mul, val250_prod]
  let u := @finFunctionFinEquiv d d
  rw [← u.sum_comp]
  have hd (f : Fin d → Fin d) (i : Fin d) : digit250 d (u f) i = f i := congrArg (fun g : Fin d → Fin d => (g i : ℕ)) (u.symm_apply_apply f)
  let E : Equiv.Perm (Fin d) ≃ {f : Fin d → Fin d // Function.Injective f} :=
    { toFun := fun σ => ⟨σ, σ.injective⟩
      invFun := fun f => Equiv.ofBijective f.1 ⟨f.2, Finite.surjective_of_injective f.2⟩
      left_inv := by intro σ; ext i; rfl
      right_inv := by intro f; rfl }
  let term (x : Fin d → Fin d) := (∏ i : Fin d, ∏ j : Fin d, val250 (signTerm250 d (u x) i j)) * ∏ i : Fin d, val250 (entry250 d m a (x i) i)
  simp only [hd]
  change ∑ x, term x = _
  calc
    _ = ∑ x, if Function.Injective x then term x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      split_ifs with hx
      · rfl
      · simp only [Function.Injective, not_forall] at hx
        obtain ⟨i, j, hEq, hNe⟩ := hx
        wlog hlt : j < i generalizing i j
        · exact this j i hEq.symm (fun h => hNe h.symm) (lt_of_le_of_ne (le_of_not_gt hlt) hNe)
        have h0 : val250 (signTerm250 d (u x) i j) = 0 := by
          simp [signTerm250, (show (j : ℕ) < i from hlt), hd, hEq, val250]
        have hz : (∏ j : Fin d, val250 (signTerm250 d (u x) i j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) h0
        have hzz : (∏ i : Fin d, ∏ j : Fin d, val250 (signTerm250 d (u x) i j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hz
        dsimp only [term]
        rw [hzz, zero_mul]
    _ = ∑ x : {f : Fin d → Fin d // Function.Injective f}, term x := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _ = _ := by
      rw [Matrix.det_apply, ← E.sum_comp]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [term, Units.smul_def, zsmul_eq_mul, Matrix.of_apply, sign250_eq]
      congr 1
      exact signTerm250_product σ

lemma prim250_factorial : Primrec Nat.factorial := by
  have h := Primrec.nat_rec₁ (1 : ℕ) ((Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂)
  exact h.of_eq (fun n => by induction n with | zero => rfl | succ n ih => simpa only [Nat.factorial_succ] using congrArg ((n+1) * ·) ih)

def mesh250 (d L : ℕ) : ℕ := (4*d.factorial*d*(d+1)*(d+1)^d+1)*L^2

def node250 (d m L a : ℕ) : ℕ :=
  let p := det250 d m a
  Nat.sqrt (L^2 * (p.1 - p.2))

def nodes250 (d m L : ℕ) : ℕ :=
  fold250 Nat.add 0 (node250 d m L) (m^((d+1)*(d+1)))

def round250 (s t b : ℕ) : ℕ := (2*b*s+t)/(2*t)

def approx250 (n k : ℕ) : ℕ :=
  let d := n-1
  let L := 2^(k+2)
  let m := mesh250 d L
  round250 (nodes250 d m L) (L*m^d*d.factorial * m^((d+1)*(d+1))) (2^k)

lemma prim250_mesh {α : Type*} [Primcodable α] {d L : α → ℕ} (hd : Primrec d) (hL : Primrec L) :
    Primrec (fun a => mesh250 (d a) (L a)) := by
  unfold mesh250
  apply Primrec.nat_mul.comp
  · apply Primrec.succ.comp
    apply Primrec.nat_mul.comp _ (prim250_pow.comp (Primrec.succ.comp hd) hd)
    exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) (prim250_factorial.comp hd)) hd) (Primrec.succ.comp hd)
  · exact prim250_pow.comp hL (Primrec.const 2)

lemma prim250_nodes {α : Type*} [Primcodable α] {d m L : α → ℕ} (hd : Primrec d) (hm : Primrec m) (hL : Primrec L) :
    Primrec (fun a => nodes250 (d a) (m a) (L a)) := by
  unfold nodes250
  have hd1 := Primrec.succ.comp hd
  apply prim250_fold 0 Primrec.nat_add (prim250_pow.comp hm (Primrec.nat_mul.comp hd1 hd1))
  unfold Primrec₂ node250
  have hp := prim250_det (hd.comp Primrec.fst) (hm.comp Primrec.fst) Primrec.snd
  exact Primrec.nat_sqrt.comp (Primrec.nat_mul.comp
    (prim250_pow.comp (hL.comp Primrec.fst) (Primrec.const 2))
    (Primrec.nat_sub.comp (Primrec.fst.comp hp) (Primrec.snd.comp hp)))

lemma computable250_approx : Computable₂ approx250 := by
  suffices Primrec₂ approx250 from this.to_comp
  unfold Primrec₂
  let d : ℕ × ℕ → ℕ := fun a => a.1-1
  let L : ℕ × ℕ → ℕ := fun a => 2^(a.2+2)
  let m : ℕ × ℕ → ℕ := fun a => mesh250 (d a) (L a)
  let b : ℕ × ℕ → ℕ := fun a => 2^a.2
  let t : ℕ × ℕ → ℕ := fun a => L a*(m a)^d a*(d a).factorial*(m a)^((d a+1)*(d a+1))
  have hd : Primrec d := Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)
  have hL : Primrec L := prim250_pow.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))
  have hm : Primrec m := prim250_mesh hd hL
  have hb : Primrec b := prim250_pow.comp (Primrec.const 2) Primrec.snd
  have hs := prim250_nodes hd hm hL
  have hd1 := Primrec.succ.comp hd
  have ht : Primrec t := Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp hL (prim250_pow.comp hm hd)) (prim250_factorial.comp hd))
    (prim250_pow.comp hm (Primrec.nat_mul.comp hd1 hd1))
  exact Primrec.nat_div.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hb) hs) ht)
    (Primrec.nat_mul.comp (Primrec.const 2) ht)

def code250 (n m : ℕ) : (Fin n → Fin n → Fin m) ≃ Fin (m^(n*n)) :=
  (Equiv.curry (Fin n) (Fin n) (Fin m)).symm.trans
    ((Equiv.arrowCongr finProdFinEquiv (Equiv.refl (Fin m))).trans finFunctionFinEquiv)

lemma code250_digit {n m : ℕ} (a : Fin n → Fin n → Fin m) (i j : Fin n) :
    digit250 m (code250 n m a) (i.val*n+j.val) = (a i j).val := by
  let f := (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (Fin m))) ((Equiv.curry (Fin n) (Fin n) (Fin m)).symm a)
  let k : Fin (n*n) := finProdFinEquiv (i,j)
  have h := congrArg (fun g : Fin (n*n) → Fin m => (g k : ℕ)) (finFunctionFinEquiv.symm_apply_apply f)
  change digit250 m (finFunctionFinEquiv f) k = (f k : ℕ) at h
  have hk : k.val = i.val*n+j.val := by simp [k, Nat.mul_comm, Nat.add_comm]
  rw [← hk]
  change digit250 m (finFunctionFinEquiv f) k = _
  rw [h]
  simp [f, k, Equiv.arrowCongr_apply]

lemma entry250_grid {d m : ℕ} (hm : 0 < m) (a : Fin (d+1) → Fin (d+1) → Fin m) :
    (Matrix.of fun j k : Fin d => val250 (entry250 d m (code250 (d+1) m a) j k)) =
      (m : ℝ)^2 • gram250 (grid250 a) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  ext j k
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, entry250, val250_sum, val250_mul, gram250, grid250]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h0 : digit250 m (code250 (d+1) m a) i = a 0 i := by simpa using code250_digit a 0 i
  have hs (r : Fin d) : digit250 m (code250 (d+1) m a) ((r.val+1)*(d+1)+i.val) = a r.succ i := code250_digit a r.succ i
  simp only [hs, h0, val250]
  field_simp

lemma sqrt250 (s : ℕ) : (s.sqrt : ℝ) ≤ Real.sqrt s ∧ Real.sqrt s < (s.sqrt : ℝ) + 1 := by
  have h0 := Real.sq_sqrt (show 0 ≤ (s:ℝ) by positivity)
  have h1 : (s.sqrt : ℝ)^2 ≤ s := by rw [pow_two]; exact_mod_cast Nat.sqrt_le s
  have h2 : (s : ℝ) < ((s.sqrt : ℝ)+1)^2 := by rw [pow_two]; exact_mod_cast Nat.lt_succ_sqrt s
  have h3 := Real.sqrt_nonneg (s : ℝ)
  constructor
  · nlinarith [sq_nonneg ((s.sqrt : ℝ) - Real.sqrt s)]
  · nlinarith [sq_nonneg ((s.sqrt : ℝ)+1 - Real.sqrt s)]

lemma node250_correct {d m L : ℕ} (hm : 0 < m) (hL : 0 < L) (a : Fin (d+1) → Fin (d+1) → Fin m) :
    |gramVolume d (grid250 a) - (node250 d m L (code250 (d+1) m a) : ℝ) / (L * (m : ℝ)^d * d.factorial)| ≤ 1 / L := by
  let p := det250 d m (code250 (d+1) m a)
  have hGM := gram250_nonneg (grid250 a)
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hLR : (0:ℝ) < L := by exact_mod_cast hL
  have he : val250 p = ((m : ℝ)^d)^2 * (gram250 (grid250 a)).det := by
    dsimp only [p]
    rw [det250_eval, entry250_grid hm, Matrix.det_smul, Fintype.card_fin, ← pow_mul, ← pow_mul, Nat.mul_comm 2 d]
  have hs : p.2 ≤ p.1 := by
    have hp : 0 ≤ val250 p := by rw [he]; positivity
    unfold val250 at hp
    exact_mod_cast sub_nonneg.mp hp
  have hN : ((L^2 * (p.1-p.2) : ℕ) : ℝ) = ((L : ℝ)*(m : ℝ)^d)^2 * (gram250 (grid250 a)).det := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hs, ← val250, he]
    ring
  let r : ℝ := node250 d m L (code250 (d+1) m a)
  let B : ℝ := (L:ℝ)*(m:ℝ)^d
  let t : ℝ := (d.factorial : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hT : 1 ≤ t := by
    change (1:ℝ) ≤ (d.factorial:ℝ)
    exact_mod_cast (show 1 ≤ d.factorial from Nat.factorial_pos d)
  have hS := sqrt250 (L^2 * (p.1 - p.2))
  rw [hN, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB.le] at hS
  change r ≤ B * Real.sqrt (gram250 (grid250 a)).det ∧ B * Real.sqrt (gram250 (grid250 a)).det < r + 1 at hS
  change |Real.sqrt (gram250 (grid250 a)).det / t - r / (B*t)| ≤ 1 / (L:ℝ)
  rw [show Real.sqrt (gram250 (grid250 a)).det / t - r / (B*t) = (B*Real.sqrt (gram250 (grid250 a)).det - r) / (B*t) by field_simp <;> ring]
  rw [abs_div, abs_of_nonneg (sub_nonneg.mpr hS.1), abs_of_nonneg (by positivity : 0 ≤ B*t)]
  have hLBT : (L:ℝ) ≤ B*t := by
    have hp : (1:ℝ) ≤ (m:ℝ)^d := one_le_pow₀ (by exact_mod_cast (show 1 ≤ m from hm))
    dsimp [B]
    nlinarith [mul_nonneg (show 0 ≤ (L:ℝ)*((m:ℝ)^d) by positivity) (sub_nonneg.mpr hT), mul_nonneg hLR.le (sub_nonneg.mpr hp)]
  exact (div_le_div_of_nonneg_right (by linarith [hS.2]) (by positivity : 0 ≤ B*t)).trans (one_div_le_one_div_of_le hLR hLBT)

lemma round250_correct (s t b : ℕ) (ht : 0 < t) (hb : 0 < b) :
    |(round250 s t b : ℝ)/(b : ℝ) - (s : ℝ)/(t : ℝ)| ≤ 1/(2*(b : ℝ)) := by
  let q := round250 s t b
  have hq : q*(2*t) ≤ 2*b*s+t := Nat.div_mul_le_self _ _
  have hq' : 2*b*s+t < (q+1)*(2*t) := by
    have H := Nat.mod_lt (2*b*s+t) (show 0 < 2*t by positivity)
    have E := Nat.mod_add_div (2*b*s+t) (2*t)
    change (2*b*s+t)%(2*t)+(2*t)*q = 2*b*s+t at E
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q]
    omega
  have hqR : (q : ℝ)*(2*t) ≤ 2*b*s+t := by exact_mod_cast hq
  have hqR' : (2:ℝ)*b*s+t < ((q : ℝ)+1)*(2*t) := by exact_mod_cast hq'
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  change |(q : ℝ)/b - (s : ℝ)/t| ≤ _
  rw [abs_le]
  constructor <;> (field_simp; nlinarith)

lemma approx250_correct (d k : ℕ) : |(approx250 (d+1) k : ℝ)/(2 : ℝ)^k - expectedVolume d| ≤ 1/(2 : ℝ)^k := by
  classical
  let b : ℕ := 2^k
  let L : ℕ := 2^(k+2)
  let m := mesh250 d L
  let t := L*m^d*d.factorial * m^((d+1)*(d+1))
  let s := nodes250 d m L
  have hb : 0 < b := by dsimp [b]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hm : 0 < m := by dsimp [m, mesh250]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hLmul : (L : ℝ) = 4 * (b : ℝ) := by simp [L, b, pow_add]; ring
  let C : ℝ := 4 * d.factorial * d * (d+1) * ((d+1 : ℝ)^d)
  have hmEq : (m : ℝ) = (C+1)*(L:ℝ)^2 := by simp [m, mesh250, C]
  have hmod : Real.sqrt (C * (1/(m:ℝ))) ≤ 1/(L:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [hmEq]
    have hC : 0 ≤ C := by dsimp [C]; positivity
    field_simp
    linarith
  let v : (Fin (d+1) → Fin (d+1) → Fin m) → ℝ := fun a =>
    (node250 d m L (code250 (d+1) m a) : ℝ) / (L * (m:ℝ)^d * d.factorial)
  have hv : |expectedVolume d - (∑ a, v a) / (m:ℝ)^((d+1)*(d+1))| ≤ 2/(L:ℝ) := by
    apply grid250_avg hm (gram250_cont d) v
    intro a x hx
    have H1 := gram250_holder d x (grid250 a) (box250_in hm a hx) (grid250_in hm a) _ (by positivity : (0:ℝ) ≤ 1/m) (grid250_close a hx)
    have H2 := node250_correct hm hL a
    have H3 := (H1.trans hmod)
    have H4 : |gramVolume d x - v a| ≤ |gramVolume d x - gramVolume d (grid250 a)| + |gramVolume d (grid250 a) - v a| := abs_sub_le ..
    change |gramVolume d (grid250 a) - v a| ≤ _ at H2
    exact H4.trans ((add_le_add H3 H2).trans_eq (by ring))
  have heq : (∑ a, v a) / (m:ℝ)^((d+1)*(d+1)) = (s:ℝ)/(t:ℝ) := by
    dsimp only [v, s, t, nodes250]
    rw [← Finset.sum_div, fold250_sum, Nat.cast_sum, ← (code250 (d+1) m).sum_comp]
    push_cast
    ring
  rw [heq] at hv
  have hq := round250_correct s t b ht hb
  have hbEq : (b:ℝ) = (2:ℝ)^k := by simp [b]
  rw [← hbEq]
  have happ : approx250 (d+1) k = round250 s t b := by simp [approx250, s, t, b, m, L]
  rw [happ]
  refine (abs_sub_le _ ((s:ℝ)/(t:ℝ)) _).trans ?_
  rw [abs_sub_comm ((s:ℝ)/(t:ℝ)) (expectedVolume d)]
  rw [hLmul] at hv
  have H : (1:ℝ)/(2*b) + 2/(4*b) = 1/b := by ring
  linarith

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  constructor
  · intro d x _ hull e he
    exact OMA.gram250_geometric d x e he
  · exact ⟨OMA.approx250, OMA.computable250_approx, OMA.approx250_correct⟩
