import OMAStatements.S_mo_467322

open Matrix Filter Topology
open scoped NNReal commutatorElement
namespace OMA
instance caseThree : Fact (Nat.Prime 3) := ⟨by norm_num⟩
abbrev F := Padic 3
abbrev E := PadicAlgCl 3
abbrev Mat (A : Type*) := Matrix (Fin 2) (Fin 2) A
abbrev SL (A : Type*) [CommRing A] := SpecialLinearGroup (Fin 2) A
abbrev GL2 (A : Type*) [CommRing A] := GeneralLinearGroup (Fin 2) A
noncomputable instance liftNorm (S : Type*) [NormedField S] : NormedField (ULift S) :=
  NormedField.induced (ULift S) S
    ({ toFun := ULift.down, map_one' := rfl, map_zero' := rfl,
       map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl } : ULift S →+* S)
    ULift.down_injective

section
variable {A : Type*} [CommRing A]
def M (a b c d : A) : Mat A := !![a,b;c,d]
lemma mMul (a b c d e f g h : A) : M a b c d * M e f g h = M (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
lemma mAdj (a b c d : A) : (M a b c d).adjugate = M d (-b) (-c) a := by simp [M, Matrix.adjugate_fin_two]
lemma mDet (a b c d : A) : (M a b c d).det = a*d-b*c := by simp [M, det_fin_two]
lemma mEta (X : Mat A) : M (X 0 0) (X 0 1) (X 1 0) (X 1 1) = X := by ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma mSMul (r a b c d : A) : r • M a b c d = M (r*a) (r*b) (r*c) (r*d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

def U (t : A) : SL A := ⟨M 1 t 0 1, by simp [mDet]⟩
def V (t : A) : SL A := ⟨M 1 0 t 1, by simp [mDet]⟩
@[simp] lemma U0 : U (0 : A) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] lemma V0 : V (0 : A) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] lemma uMap {B : Type*} [CommRing B] (f : A →+* B) (t : A) : SpecialLinearGroup.map f (U t) = U (f t) := by
  apply Subtype.ext
  change (M 1 t 0 1).map f = M 1 (f t) 0 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [M]
@[simp] lemma vMap {B : Type*} [CommRing B] (f : A →+* B) (t : A) : SpecialLinearGroup.map f (V t) = V (f t) := by
  apply Subtype.ext
  change (M 1 0 t 1).map f = M 1 0 (f t) 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [M]
end

section
variable {A : Type*} [Field A]
def D (d : A) (hd : d ≠ 0) : SL A := ⟨M d 0 0 d⁻¹, by simp [mDet, hd]⟩
lemma dFact (x y d : A) (hd : d ≠ 0) (h : d = 1+x*y) : U x * V y * U (-x/d) * V (-d*y) = D d hd := by
  apply Subtype.ext
  change M 1 x 0 1 * M 1 0 y 1 * M 1 (-x/d) 0 1 * M 1 0 (-d*y) 1 = M d 0 0 d⁻¹
  simp only [mMul]
  congr 1 <;> field_simp <;> rw [h] <;> ring
lemma commU (d : A) (hd : d ≠ 0) (t : A) : ⁅D d hd, U t⁆ = U ((d^2-1)*t) := by
  apply Subtype.ext
  change M d 0 0 d⁻¹ * M 1 t 0 1 * (M d 0 0 d⁻¹).adjugate * (M 1 t 0 1).adjugate = M 1 ((d^2-1)*t) 0 1
  simp only [mAdj,mMul]
  congr 1 <;> simp [hd] <;> ring
lemma commV (d : A) (hd : d ≠ 0) (t : A) : ⁅D d hd, V t⁆ = V ((d⁻¹^2-1)*t) := by
  apply Subtype.ext
  change M d 0 0 d⁻¹ * M 1 0 t 1 * (M d 0 0 d⁻¹).adjugate * (M 1 0 t 1).adjugate = M 1 0 ((d⁻¹^2-1)*t) 1
  simp only [mAdj,mMul]
  congr 1 <;> simp [hd] <;> ring
lemma offConj (X : GL2 A) (s t : A) :
    ((X⁻¹).val * M 1 s 0 1 * X.val) 1 0 = - (X.val 1 0)^2 * s * X.val.det⁻¹ ∧
    ((X⁻¹).val * M 1 0 t 1 * X.val) 0 1 = - (X.val 0 1)^2 * t * X.val.det⁻¹ := by
  have hInv : (X⁻¹).val = X.val.det⁻¹ • X.val.adjugate := by
    rw [show (X⁻¹).val = X.val⁻¹ from GeneralLinearGroup.coe_inv X, Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hInv]
  generalize X.val.det⁻¹ = r
  generalize X.val = B
  rw [← mEta B]
  simp only [mAdj,mSMul,mMul]
  simp [M]
  constructor <;> ring
end

lemma smallPow (r : ℝ) (hr : 0 < r) : ∃ n : ℕ, ‖(3 : F)^n‖ < r := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (Padic.norm_p_lt_one (p := 3))
  exact ⟨n, by rwa [norm_pow]⟩
lemma tendstoPowers : Tendsto (fun n : ℕ => (3 : F)^n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (3:F)) (Padic.norm_p_lt_one (p := 3))
lemma normPowers (n : ℕ) : ‖(3 : F)^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (Padic.norm_p_lt_one (p := 3)).le

section
variable {L : Type*} [NormedField L] [NormedAlgebra F L]
lemma normThree : ‖(3 : L)‖ = (3 : ℝ)⁻¹ := by
  rw [← (show algebraMap F L (3 : F) = (3 : L) from map_ofNat _ _), norm_algebraMap' L]
  exact Padic.norm_p (p := 3)
lemma rootNorm {a : L} (ha : a ^ 3 = (3 : L)) : 0 < ‖a‖ ∧ ‖a‖ < 1 ∧ ‖a‖ ^ 3 = (3 : ℝ)⁻¹ := by
  have h : ‖a‖ ^ 3 = (3 : ℝ)⁻¹ := by rw [← norm_pow, ha, normThree]
  constructor
  · by_contra! hh
    rw [le_antisymm hh (norm_nonneg _)] at h
    norm_num at h
  exact ⟨by nlinarith [norm_nonneg a, sq_nonneg (‖a‖ - 1)], h⟩
noncomputable def base : Subfield L := (algebraMap F L).fieldRange
lemma baseIso : Isometry (algebraMap F L) := AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' L)
lemma notBase {x : L} {k : ℤ} (hk : ¬ 3 ∣ k) (hx : ‖x‖ ^ 3 = (3 : ℝ) ^ k) : x ∉ (base : Subfield L) := by
  rintro ⟨t,rfl⟩
  rw [norm_algebraMap' L] at hx
  have ht : t ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by decide : 3 ≠ 0)] at hx
    exact (zpow_pos (by norm_num : (0 : ℝ) < 3) k).ne hx
  rw [Padic.norm_eq_zpow_neg_valuation ht] at hx
  change ((3 : ℝ) ^ (-Padic.valuation t)) ^ 3 = _ at hx
  rw [← zpow_natCast, ← _root_.zpow_mul] at hx
  have hh := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) hx
  exact hk ⟨-Padic.valuation t, by omega⟩

noncomputable def upParam (a : L) (t : F) : L := a * algebraMap F L t
noncomputable def downParam (a : L) (t : F) : L := a^2 * algebraMap F L t

def Window (a : L) (P : Subgroup (SL L)) (r : ℝ) : Prop :=
  ∀ t : F, ‖t‖ ≤ r → U (upParam a t) ∈ P ∧ V (downParam a t) ∈ P
lemma windowStep {a : L} (ha : a ^ 3 = 3) {P : Subgroup (SL L)} {r : ℝ} (hr : 0 < r)
    (hP : Window a P r) : ∃ s > 0, Window a ⁅P,P⁆ s := by
  obtain ⟨n, hn⟩ := smallPow (min r 1) (lt_min hr zero_lt_one)
  let b : F := 3 ^ n
  let d : F := 1 + 3 * b^2
  have hb : ‖b‖ ≤ r := (lt_min_iff.mp hn).1.le
  have hb' : ‖b‖ < 1 := (lt_min_iff.mp hn).2
  have hs : ‖(3 : F) * b ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_right (Padic.norm_p_lt_one (p := 3)).le (sq_nonneg _) (pow_lt_one₀ (norm_nonneg _) hb' (by decide))
  have hd : ‖d‖ = 1 := by
    change ‖(1 : F) + 3 * b^2‖ = _
    rw [Padic.add_eq_max_of_ne (by simpa using hs.ne.symm), norm_one, max_eq_left hs.le]
  have hd0 : d ≠ 0 := by intro h; simp [h] at hd
  have hd2 : d^2 ≠ 1 := by
    let m : ℕ := 1 + 3 * (3^n)^2
    have hm : d = (m : F) := by simp [d,b,m]
    rw [hm, ← Nat.cast_pow, ← Nat.cast_one (R := F)]
    intro he
    have hp : 0 < 3 * (3^n)^2 := by positivity
    have hm' : 1 < m := by dsimp [m]; omega
    have hme := Nat.cast_inj.mp he
    nlinarith
  have hi2 : d⁻¹^2 ≠ 1 := by
    rw [inv_pow]
    exact fun h => hd2 (inv_eq_one.mp h)
  let f := algebraMap F L
  have hf := f.injective
  have hfd := (map_ne_zero_iff f hf).2 hd0
  have hfda : f d = 1 + (a*f b)*(a^2*f b) := by
    change f (1 + 3 * b ^ 2) = _
    rw [map_add, map_one, map_mul, show f (3:F) = (3:L) from map_ofNat _ _, map_pow, ← ha]
    ring
  have hD : D (f d) hfd ∈ P := by
    rw [← dFact _ _ _ _ hfda]
    refine P.mul_mem (P.mul_mem (P.mul_mem (hP b hb).1 (hP b hb).2) ?_) ?_
    · have he : -(a * f b) / f d = upParam a (-b/d) := by simp [upParam, f, map_div₀]; ring
      rw [he]
      exact (hP _ (by simpa [norm_div, hd] using hb)).1
    · have he : -(f d) * (a^2 * f b) = downParam a (-d*b) := by simp [downParam, f]; ring
      rw [he]
      exact (hP _ (by simpa [norm_mul, hd] using hb)).2
  let c := d^2-1
  let e := d⁻¹^2-1
  have hc : c ≠ 0 := sub_ne_zero.mpr hd2
  have he : e ≠ 0 := sub_ne_zero.mpr hi2
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have he' : 0 < ‖e‖ := norm_pos_iff.mpr he
  refine ⟨min (r*‖c‖) (r*‖e‖), lt_min (mul_pos hr hc') (mul_pos hr he'), ?_⟩
  intro t ht
  have htc : ‖t/c‖ ≤ r := by rw [norm_div, div_le_iff₀ hc']; exact (le_min_iff.mp ht).1
  have hte : ‖t/e‖ ≤ r := by rw [norm_div, div_le_iff₀ he']; exact (le_min_iff.mp ht).2
  constructor
  · have hm := Subgroup.commutator_mem_commutator hD (hP _ htc).1
    rw [commU] at hm
    have hh : (f d ^ 2 - 1) * upParam a (t / c) = upParam a t := by
      change (f d ^ 2 - 1) * (a * f (t/c)) = a * f t
      rw [← map_one f, ← map_pow, ← map_sub]
      change f c * (a * f (t/c)) = _
      rw [mul_left_comm, ← map_mul, mul_div_cancel₀ _ hc]
    rwa [hh] at hm
  · have hm := Subgroup.commutator_mem_commutator hD (hP _ hte).2
    rw [commV] at hm
    have hh : ((f d)⁻¹ ^ 2 - 1) * downParam a (t / e) = downParam a t := by
      change ((f d)⁻¹ ^ 2 - 1) * (a^2 * f (t/e)) = a^2 * f t
      rw [← map_inv₀, ← map_one f, ← map_pow, ← map_sub]
      change f e * (a^2 * f (t/e)) = _
      rw [mul_left_comm, ← map_mul, mul_div_cancel₀ _ he]
    rwa [hh] at hm
end

section
variable {L : Type*} [NormedField L] [IsUltrametricDist L]
noncomputable instance normVal : Valued L NNReal := NormedField.toValued
abbrev R (L : Type*) [NormedField L] [IsUltrametricDist L] := ↥(Valued.integer L)
noncomputable abbrev K (L : Type*) [NormedField L] [IsUltrametricDist L] := S_mo_467322.congruenceKernel (Valued.maximalIdeal L)
noncomputable abbrev red := Ideal.Quotient.mk (Valued.maximalIdeal L)
noncomputable abbrev inc : R L →+* L := (Valued.integer L).subtype
noncomputable abbrev ι (L : Type*) [NormedField L] [IsUltrametricDist L] : K L →* GL2 (R L) := SpecialLinearGroup.toGL.comp (K L).subtype

lemma unitNorm {x : R L} (h : IsUnit x) : ‖(x : L)‖ = 1 := by
  obtain ⟨u,rfl⟩ := h
  have hu := congrArg (fun t : R L => ‖(t : L)‖) u.val_inv
  change ‖((u : R L) : L) * ((↑(u⁻¹) : R L) : L)‖ = ‖(1 : L)‖ at hu
  rw [norm_mul, norm_one] at hu
  have hle : ‖((↑(u⁻¹) : R L) : L)‖ ≤ 1 := (↑(u⁻¹) : R L).2
  have hle' : ‖((u : R L) : L)‖ ≤ 1 := (u : R L).2
  nlinarith [mul_nonneg (norm_nonneg ((u : R L) : L)) (sub_nonneg.mpr hle)]
lemma memMax (x : R L) : x ∈ Valued.maximalIdeal L ↔ ‖(x : L)‖ < 1 := by
  change x ∈ IsLocalRing.maximalIdeal (R L) ↔ _
  rw [IsLocalRing.mem_maximalIdeal]
  constructor
  · intro h
    by_contra! hh
    have hx : ‖(x : L)‖ = 1 := le_antisymm x.2 hh
    let y : R L := ⟨(x : L)⁻¹, by change ‖(x : L)⁻¹‖ ≤ 1; rw [norm_inv, hx, inv_one]⟩
    have hxy : x*y = 1 := by
      apply Subtype.ext
      change (x : L) * (x : L)⁻¹ = 1
      exact mul_inv_cancel₀ (by intro h0; simp [h0] at hx)
    exact h ⟨⟨x,y,hxy,by simpa [mul_comm] using hxy⟩, rfl⟩
  · exact fun h hu => h.ne (unitNorm hu)

noncomputable def smallInt (x : L) (hx : ‖x‖ < 1) : R L := ⟨x, hx.le⟩
noncomputable def uK (x : L) (hx : ‖x‖ < 1) : K L := ⟨U (smallInt x hx), by
  change SpecialLinearGroup.map (red (L := L)) _ = 1
  rw [uMap, Ideal.Quotient.eq_zero_iff_mem.mpr ((memMax _).mpr hx), U0]⟩
noncomputable def vK (x : L) (hx : ‖x‖ < 1) : K L := ⟨V (smallInt x hx), by
  change SpecialLinearGroup.map (red (L := L)) _ = 1
  rw [vMap, Ideal.Quotient.eq_zero_iff_mem.mpr ((memMax _).mpr hx), V0]⟩

abbrev entry (k : K L) (i j : Fin 2) : L := ((k : SL (R L)).val i j : L)
lemma valEntryContinuous (i j : Fin 2) : Continuous (fun k : K L => entry k i j) := by
  refine continuous_subtype_val.comp ((continuous_apply j).comp ((continuous_apply i).comp (?_ : Continuous (fun k : K L => ((k : SL (R L)) : Mat (R L))))))
  fun_prop
lemma entryMul (x y : K L) (i j : Fin 2) : entry (x*y) i j = entry x i 0 * entry y 0 j + entry x i 1 * entry y 1 j := by
  change (inc (L := L)) ((_ * _ : Mat (R L)) i j) = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma entryInv (x : K L) : entry x⁻¹ 0 0 = entry x 1 1 ∧ entry x⁻¹ 0 1 = -entry x 0 1 ∧
    entry x⁻¹ 1 0 = -entry x 1 0 ∧ entry x⁻¹ 1 1 = entry x 0 0 := by
  simp [entry, Matrix.adjugate_fin_two]

variable [NormedAlgebra F L]
noncomputable def twisted (a : L) (ha : a ≠ 0) : Subgroup (K L) where
  carrier := {x | entry x 0 0 ∈ (base : Subfield L) ∧ (entry x 0 1 / a) ∈ (base : Subfield L) ∧
    (entry x 1 0 * a) ∈ (base : Subfield L) ∧ entry x 1 1 ∈ (base : Subfield L)}
  one_mem' := by
    change (1 : L) ∈ (base : Subfield L) ∧ 0 / a ∈ (base : Subfield L) ∧ 0 * a ∈ (base : Subfield L) ∧ 1 ∈ (base : Subfield L)
    simp
  mul_mem' := by
    rintro x y ⟨x00,x01,x10,x11⟩ ⟨y00,y01,y10,y11⟩
    change entry (x*y) 0 0 ∈ (base : Subfield L) ∧ entry (x*y) 0 1 / a ∈ (base : Subfield L) ∧ entry (x*y) 1 0 * a ∈ (base : Subfield L) ∧ entry (x*y) 1 1 ∈ (base : Subfield L)
    simp only [entryMul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert (base : Subfield L).add_mem ((base : Subfield L).mul_mem x00 y00) ((base : Subfield L).mul_mem x01 y10) using 1 <;> field_simp
    · convert (base : Subfield L).add_mem ((base : Subfield L).mul_mem x00 y01) ((base : Subfield L).mul_mem x01 y11) using 1 <;> field_simp
    · convert (base : Subfield L).add_mem ((base : Subfield L).mul_mem x10 y00) ((base : Subfield L).mul_mem x11 y10) using 1 <;> ring
    · convert (base : Subfield L).add_mem ((base : Subfield L).mul_mem x10 y01) ((base : Subfield L).mul_mem x11 y11) using 1 <;> field_simp
  inv_mem' := by
    rintro x ⟨x00,x01,x10,x11⟩
    obtain ⟨h00,h01,h10,h11⟩ := entryInv x
    change entry x⁻¹ 0 0 ∈ (base : Subfield L) ∧ entry x⁻¹ 0 1 / a ∈ (base : Subfield L) ∧ entry x⁻¹ 1 0 * a ∈ (base : Subfield L) ∧ entry x⁻¹ 1 1 ∈ (base : Subfield L)
    rw [h00,h01,h10,h11,neg_div,neg_mul]
    exact ⟨x11, (base : Subfield L).neg_mem x01, (base : Subfield L).neg_mem x10,x00⟩
lemma twistedClosed (a : L) (ha : a ≠ 0) : IsClosed (twisted a ha : Set (K L)) := by
  have hc := (baseIso (L := L)).isClosedEmbedding.isClosed_range
  exact (hc.preimage (valEntryContinuous 0 0)).inter <|
    (hc.preimage ((valEntryContinuous 0 1).div_const a)).inter <|
    (hc.preimage ((valEntryContinuous 1 0).mul_const a)).inter <|
    hc.preimage (valEntryContinuous 1 1)

lemma upSmall {a : L} (ha : ‖a‖ < 1) {t : F} (ht : ‖t‖ ≤ 1) : ‖upParam a t‖ < 1 := by
  rw [upParam, norm_mul, norm_algebraMap' L]
  nlinarith [norm_nonneg a, norm_nonneg t, mul_nonneg (norm_nonneg a) (sub_nonneg.mpr ht)]
lemma downSmall {a : L} (ha : ‖a‖ < 1) {t : F} (ht : ‖t‖ ≤ 1) : ‖downParam a t‖ < 1 := by
  have ha' : ‖a ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg a) ha (by decide)
  exact upSmall ha' ht
noncomputable def uG {a : L} (ha : a ≠ 0) (ha1 : ‖a‖ < 1) (t : F) (ht : ‖t‖ ≤ 1) : twisted a ha :=
  ⟨uK (upParam a t) (upSmall ha1 ht), by
    have hm : upParam a t / a = algebraMap F L t := by rw [upParam, mul_comm, mul_div_cancel_right₀ _ ha]
    change (1 : L) ∈ (base : Subfield L) ∧ upParam a t / a ∈ (base : Subfield L) ∧ 0*a ∈ (base : Subfield L) ∧ 1 ∈ (base : Subfield L)
    rw [hm,zero_mul]
    exact ⟨one_mem _,⟨t,rfl⟩,zero_mem _,one_mem _⟩⟩
noncomputable def vG {a : L} (ha : a ≠ 0) (ha1 : ‖a‖ < 1) (ha3 : a^3 = 3) (t : F) (ht : ‖t‖ ≤ 1) : twisted a ha :=
  ⟨vK (downParam a t) (downSmall ha1 ht), by
    have hm : downParam a t * a = algebraMap F L (3*t) := by
      rw [downParam, map_mul, show algebraMap F L (3 : F) = (3:L) from map_ofNat _ _, ← ha3]
      ring
    change (1 : L) ∈ (base : Subfield L) ∧ 0/a ∈ (base : Subfield L) ∧ downParam a t*a ∈ (base : Subfield L) ∧ 1 ∈ (base : Subfield L)
    rw [hm,zero_div]
    exact ⟨one_mem _,zero_mem _,⟨_,rfl⟩,one_mem _⟩⟩

lemma tendstoParam (a : L) : Tendsto (fun n : ℕ => upParam a ((3 : F)^n)) atTop (𝓝 0) := by
  have hh : Continuous (upParam a) := continuous_const.mul (baseIso (L := L)).continuous
  simpa [upParam, Function.comp_def] using (hh.tendsto (0 : F)).comp tendstoPowers
lemma tendstoUG {a : L} (ha : a ≠ 0) (ha1 : ‖a‖ < 1) :
    Tendsto (fun n : ℕ => uG ha ha1 (3^n) (normPowers n)) atTop (𝓝 1) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_subtype_rng.mpr
  fin_cases i <;> fin_cases j
  · exact tendsto_const_nhds
  · exact tendstoParam a
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
lemma tendstoVG {a : L} (ha : a ≠ 0) (ha1 : ‖a‖ < 1) (ha3 : a^3 = 3) :
    Tendsto (fun n : ℕ => vG ha ha1 ha3 (3^n) (normPowers n)) atTop (𝓝 1) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_subtype_rng.mpr
  fin_cases i <;> fin_cases j
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendstoParam (a^2)
  · exact tendsto_const_nhds

lemma twistedNotSolvable {a : L} (ha : a ≠ 0) (ha1 : ‖a‖ < 1) (ha3 : a^3 = 3) : ¬ Group.IsSolvable (twisted a ha) := by
  let G := twisted a ha
  let f : G →* SL L := (SpecialLinearGroup.map (inc (L := L))).comp ((K L).subtype.comp G.subtype)
  have hwin (n : ℕ) : ∃ r > 0, Window a ((derivedSeries G n).map f) r := by
    induction n with
    | zero =>
      refine ⟨1, zero_lt_one, ?_⟩
      intro t ht
      exact ⟨⟨uG ha ha1 t ht, by simp, uMap _ _⟩, ⟨vG ha ha1 ha3 t ht, by simp, vMap _ _⟩⟩
    | succ n ih =>
      obtain ⟨r,hr,hP⟩ := ih
      rw [derivedSeries_succ, Subgroup.map_commutator]
      exact windowStep ha3 hr hP
  intro hs
  obtain ⟨n,hn⟩ := hs.solvable
  obtain ⟨r,hr,hw⟩ := hwin n
  obtain ⟨k,hk⟩ := smallPow r hr
  have hh := (hw _ hk.le).1
  rw [hn, Subgroup.map_bot, Subgroup.mem_bot] at hh
  have hz : upParam a ((3:F)^k) = 0 := congrArg (fun v : SL L => v.val 0 1) hh
  exact (mul_ne_zero ha ((map_ne_zero (algebraMap F L)).2 (pow_ne_zero _ (by norm_num)))) hz

lemma redThree : (3 : (R L) ⧸ Valued.maximalIdeal L) = 0 := by
  let q := red (L := L)
  rw [← (map_ofNat q 3)]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (memMax _).mpr
  change ‖(3 : L)‖ < 1
  rw [normThree]
  norm_num
lemma noTorsion (h3 : (3 : (R L) ⧸ Valued.maximalIdeal L) = 0) {X : Mat (R L)} {n : ℕ} (hn : n.Coprime 3)
    (hx : X.map (red (L := L)) = 1) (hp : X ^ n = 1) : X = 1 := by
  let q := red (L := L)
  let f := RingHom.mapMatrix (m := Fin 2) q
  let S := ∑ i ∈ Finset.range n, X ^ i
  have hS : f S = (n : Mat ((R L) ⧸ Valued.maximalIdeal L)) := by
    change f (∑ i ∈ Finset.range n, X ^ i) = _
    simp only [map_sum, map_pow, show f X = 1 from hx, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
  have hn0 : (n : (R L) ⧸ Valued.maximalIdeal L) ≠ 0 :=
    (ne_zero_or_ne_zero_of_nat_coprime (A := (R L) ⧸ Valued.maximalIdeal L) hn).resolve_right (fun hn3 => hn3 (by simpa using h3))
  have hdet : IsUnit S.det := by
    by_contra h
    have hh : (f S).det = 0 := by
      change (q.mapMatrix S).det = 0
      rw [← RingHom.map_det]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change S.det ∈ IsLocalRing.maximalIdeal (R L)
      rwa [IsLocalRing.mem_maximalIdeal]
    rw [hS, Matrix.det_fin_two] at hh
    simp [Matrix.natCast_apply, hn0] at hh
  have hs := geom_sum_mul X n
  rw [hp, sub_self] at hs
  have hprod : S * (X - 1) = 0 := hs
  have hi : IsUnit S := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  exact sub_eq_zero.mp (hi.mul_right_inj.mp (hprod.trans (mul_zero S).symm))
lemma abelianFromDiagonal (h3 : (3 : (R L) ⧸ Valued.maximalIdeal L) = 0) (H : Subgroup (GL2 (R L))) [Finite H] (hc : (Nat.card H).Coprime 3)
    (hd : ∀ h : H, red ((h : GL2 (R L)).val 0 1) = 0 ∧ red ((h : GL2 (R L)).val 1 0) = 0) :
    IsMulCommutative H := by
  let q := RingHom.mapMatrix (m := Fin 2) (red (L := L))
  let ρ : H →* GL2 ((R L) ⧸ Valued.maximalIdeal L) := (Units.map q.toMonoidHom).comp H.subtype
  have hker (h : H) (hh : ρ h = 1) : h = 1 := by
    have hh' : q (h : GL2 (R L)).val = 1 := congrArg Units.val hh
    have he : h ^ Nat.card H = 1 := pow_card_eq_one'
    have hp := congrArg (fun x : H => (x : GL2 (R L)).val) he
    change (h : GL2 (R L)).val ^ Nat.card H = 1 at hp
    exact Subtype.ext (Units.ext (noTorsion h3 hc hh' hp))
  have hinj : Function.Injective ρ := by
    intro x y he
    apply mul_inv_eq_one.mp
    apply hker
    rw [map_mul, map_inv, he, mul_inv_cancel]
  constructor
  constructor
  intro x y
  apply hinj
  rw [map_mul, map_mul]
  apply Units.ext
  change q (x : GL2 (R L)).val * q (y : GL2 (R L)).val = q (y : GL2 (R L)).val * q (x : GL2 (R L)).val
  have hx := hd x
  have hy := hd y
  ext i j; fin_cases i <;> fin_cases j <;> simp [q, Matrix.mul_apply, Fin.sum_univ_two, hx.1,hx.2,hy.1,hy.2, mul_comm]

noncomputable abbrev meet (G : Subgroup (K L)) (H : Subgroup (GL2 (R L))) : Subgroup G :=
  (⨅ h : H, (G.map (ι L)).map (MulAut.conj (h : GL2 (R L))).toMonoidHom).comap ((ι L).comp G.subtype)
lemma conjWitness {G : Subgroup (K L)} {H : Subgroup (GL2 (R L))} {g : G} (hg : g ∈ meet G H) (h : H) :
    ∃ g' : G, (h : GL2 (R L))⁻¹ * ι L g * (h : GL2 (R L)) = ι L g' := by
  change ι L g ∈ ⨅ h : H, (G.map (ι L)).map (MulAut.conj (h : GL2 (R L))).toMonoidHom at hg
  obtain ⟨z,hz,hz'⟩ := Subgroup.mem_map.mp ((Subgroup.mem_iInf.mp hg) h)
  obtain ⟨w,hw,rfl⟩ := Subgroup.mem_map.mp hz
  refine ⟨⟨w,hw⟩,?_⟩
  change (h : GL2 (R L)) * ι L w * (h : GL2 (R L))⁻¹ = ι L g at hz'
  rw [← hz']
  group

lemma forceDiagonal {a : L} (ha : a ≠ 0) (ha1 : ‖a‖ < 1) (ha3 : a^3 = 3)
    (H : Subgroup (GL2 (R L))) (hop : IsOpen (meet (twisted a ha) H : Set (twisted a ha))) (h : H) :
    red ((h : GL2 (R L)).val 0 1) = 0 ∧ red ((h : GL2 (R L)).val 1 0) = 0 := by
  let G := twisted a ha
  have ho := hop.mem_nhds (show (1 : G) ∈ meet G H from (meet G H).one_mem)
  have hu := (tendstoUG ha ha1).eventually ho
  have hv := (tendstoVG ha ha1 ha3).eventually ho
  obtain ⟨n, hn, hn'⟩ := (hu.and hv).exists
  let t : F := 3^n
  let u : G := uG ha ha1 t (normPowers n)
  let v : G := vG ha ha1 ha3 t (normPowers n)
  obtain ⟨u',hue⟩ := conjWitness (show u ∈ meet G H from hn) h
  obtain ⟨v',hve⟩ := conjWitness (show v ∈ meet G H from hn') h
  let T : GL2 (R L) →* GL2 L := Units.map (inc (L := L)).mapMatrix.toMonoidHom
  let X := T h
  have huM : (T (ι L u)).val = M 1 (upParam a t) 0 1 := congrArg Subtype.val (uMap (inc (L := L)) (smallInt _ (upSmall ha1 (normPowers n))))
  have hvM : (T (ι L v)).val = M 1 0 (downParam a t) 1 := congrArg Subtype.val (vMap (inc (L := L)) (smallInt _ (downSmall ha1 (normPowers n))))
  have huE := congrArg T hue
  have hvE := congrArg T hve
  simp only [map_mul, map_inv] at huE hvE
  have huA := congrArg (fun Y : GL2 L => Y.val 1 0) huE
  have hvA := congrArg (fun Y : GL2 L => Y.val 0 1) hvE
  change ((X⁻¹).val * (T (ι L u)).val * X.val) 1 0 = entry u'.val 1 0 at huA
  change ((X⁻¹).val * (T (ι L v)).val * X.val) 0 1 = entry v'.val 0 1 at hvA
  have hoff := offConj X (upParam a t) (downParam a t)
  rw [huM, hoff.1] at huA
  rw [hvM, hoff.2] at hvA
  have hmmU := u'.property
  have hmmV := v'.property
  have hbU : entry u'.val 1 0 * a ∈ (base : Subfield L) := hmmU.2.2.1
  have hbV : entry v'.val 0 1 / a ∈ (base : Subfield L) := hmmV.2.1
  let f := algebraMap F L
  have hft : f t ≠ 0 := (map_ne_zero_iff f f.injective).2 (pow_ne_zero _ (by norm_num))
  have htB : f t ∈ (base : Subfield L) := ⟨t,rfl⟩
  have hbU' : -(X.val 1 0)^2 * a^2 * X.val.det⁻¹ ∈ (base : Subfield L) := by
    have hh := (base : Subfield L).div_mem hbU htB
    rw [← huA, upParam] at hh
    convert hh using 1
    change _ = _ / f t
    field_simp
    ring
  have hbV' : -(X.val 0 1)^2 * a * X.val.det⁻¹ ∈ (base : Subfield L) := by
    have hh := (base : Subfield L).div_mem hbV htB
    rw [← hvA, downParam] at hh
    convert hh using 1
    change _ = _ / f t
    field_simp
    ring
  have hdet : ‖X.val.det‖ = 1 := by
    change ‖((inc (L := L)).mapMatrix (h : GL2 (R L)).val).det‖ = 1
    rw [← RingHom.map_det]
    exact unitNorm (GeneralLinearGroup.det (h : GL2 (R L))).isUnit
  have haN := (rootNorm ha3).2.2
  constructor
  · apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (memMax _).mpr
    by_contra! hh
    have hh' : ‖X.val 0 1‖ = 1 := le_antisymm ((h : GL2 (R L)).val 0 1).2 hh
    apply (notBase (k := -1) (by norm_num) ?_) hbV'
    simp only [norm_mul, norm_pow, norm_neg, norm_inv, hh', hdet, one_pow, inv_one, one_mul, mul_one]
    simpa using haN
  · apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (memMax _).mpr
    by_contra! hh
    have hh' : ‖X.val 1 0‖ = 1 := le_antisymm ((h : GL2 (R L)).val 1 0).2 hh
    apply (notBase (k := -2) (by norm_num) ?_) hbU'
    simp only [norm_mul, norm_pow, norm_neg, norm_inv, hh', hdet, one_pow, inv_one, one_mul, mul_one]
    rw [← pow_mul, show (2:ℕ)*3 = 3*2 by decide, pow_mul, haN]
    norm_num
end
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467322.main) := by
  intro h
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (3 : E) (by decide : 0 < 3)
  let S := IntermediateField.adjoin F ({a} : Set E)
  letI : FiniteDimensional F S := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  let T := ULift (↥S)
  have hh := @h 3 caseThree (by decide) T
  letI : NormedField T := inferInstanceAs (NormedField (ULift (↥S)))
  letI : NormedAlgebra F T := inferInstanceAs (NormedAlgebra F (ULift (↥S)))
  letI : FiniteDimensional F T := inferInstanceAs (FiniteDimensional F (ULift (↥S)))
  letI : IsUltrametricDist T := by
    constructor
    intro x y z
    change dist x.down z.down ≤ max (dist x.down y.down) (dist y.down z.down)
    exact IsUltrametricDist.dist_triangle_max _ _ _
  let b : T := ⟨⟨a, IntermediateField.subset_adjoin F ({a} : Set E) (Set.mem_singleton a)⟩⟩
  have hb : b^3 = (3 : T) := congrArg ULift.up (Subtype.ext ha)
  have hv (x : F) : (Valued.v (algebraMap F T x) : NNReal) = ‖x‖₊ := by
    apply NNReal.eq
    exact norm_algebraMap' T x
  have h' := @hh inferInstance inferInstance inferInstance inferInstance hv
  obtain ⟨hpos,hlt,_⟩ := rootNorm hb
  have hn := norm_pos_iff.mp hpos
  obtain ⟨H,hfin,hcop,hnot,hopen⟩ := h' (twisted b hn) (twistedClosed b hn) (twistedNotSolvable hn hlt hb)
  letI : Finite H := hfin
  exact hnot (abelianFromDiagonal redThree H hcop (forceDiagonal hn hlt hb H hopen))
