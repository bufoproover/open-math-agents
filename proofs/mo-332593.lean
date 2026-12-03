import OMAStatements.S_mo_332593
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Field.ULift

namespace OMA.WittCover
universe r u v
abbrev F := ZMod 5
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
abbrev K := RatFunc F
abbrev S := Fin 5 → K
abbrev Base := ULift.{r} F
noncomputable def alt (x y : S) (i j : Fin 5) : K := x i * y j - x j * y i
noncomputable def b (x y : S) : S := ![
  alt x y 2 3 - 2 * alt x y 1 4,
  alt x y 0 1 + 2 * alt x y 2 4,
  2 * alt x y 0 2 + alt x y 3 4,
  alt x y 1 2 - 2 * alt x y 0 3,
  2 * alt x y 1 3 - alt x y 0 4]
lemma ch5 : (5 : K) = 0 := by
  have h : (5 : F) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap F K) h
lemma two_nz : (2 : K) ≠ 0 := by
  intro e
  have e' : algebraMap F K (2:F) = algebraMap F K 0 := by simpa only [map_ofNat, map_zero] using e
  exact (by decide : (2:F) ≠ 0) ((algebraMap F K).injective e')
set_option maxHeartbeats 2000000 in
lemma b_jac (x y z : S) : b x (b y z) = b (b x y) z + b y (b x z) := by
  funext i
  fin_cases i <;> simp [b, alt, Pi.add_apply] <;>
    linear_combination (norm := (ring_nf <;> simp [ch5]))
lemma a_jac (x y z : S) : alt x (b y z) 2 3 = alt (b x y) z 2 3 + alt y (b x z) 2 3 := by
  simp [alt, b]
  ring
variable {V : Type} [AddCommGroup V] [Module F V]
def A (_q : K →ₗ[F] V) := ULift.{u} (S × V)
noncomputable instance (q : K →ₗ[F] V) : AddCommGroup (A.{u} q) := inferInstanceAs (AddCommGroup (ULift.{u} (S × V)))
noncomputable instance (q : K →ₗ[F] V) : Module Base.{r} (A.{u} q) := inferInstanceAs (Module Base.{r} (ULift.{u} (S × V)))
def first {q : K →ₗ[F] V} (x : A.{u} q) : S := x.down.1
def last {q : K →ₗ[F] V} (x : A.{u} q) : V := x.down.2
def pack {q : K →ₗ[F] V} (x : S) (z : V) : A.{u} q := ULift.up (x,z)
lemma extA {q : K →ₗ[F] V} (x y : A.{u} q) (h : first x = first y) (h' : last x = last y) : x = y :=
  ULift.down_injective (Prod.ext h h')
noncomputable instance (q : K →ₗ[F] V) : LieRing (A.{u} q) where
  toAddCommGroup := inferInstance
  bracket x y := pack (b (first x) (first y)) (q (alt (first x) (first y) 2 3))
  add_lie x y z := by
    apply extA
    · change b (first x + first y) (first z) = b (first x) (first z) + b (first y) (first z)
      funext i
      fin_cases i <;> simp [b, alt, Pi.add_apply] <;> ring
    · change q (alt (first x + first y) (first z) 2 3) = q (alt (first x) (first z) 2 3) + q (alt (first y) (first z) 2 3)
      rw [← map_add]
      congr 1
      simp [alt, Pi.add_apply]
      ring
  lie_add x y z := by
    apply extA
    · change b (first x) (first y + first z) = b (first x) (first y) + b (first x) (first z)
      funext i
      fin_cases i <;> simp [b, alt, Pi.add_apply] <;> ring
    · change q (alt (first x) (first y + first z) 2 3) = q (alt (first x) (first y) 2 3) + q (alt (first x) (first z) 2 3)
      rw [← map_add]
      congr 1
      simp [alt, Pi.add_apply]
      ring
  lie_self x := by
    apply extA
    · change b (first x) (first x) = 0
      funext i
      fin_cases i <;> simp [b, alt] <;> ring
    · change q (alt (first x) (first x) 2 3) = 0
      simp [alt, mul_comm]
  leibniz_lie x y z := by
    apply extA
    · exact b_jac (first x) (first y) (first z)
    · exact (congrArg q (a_jac (first x) (first y) (first z))).trans (map_add _ _ _)
noncomputable instance (q : K →ₗ[F] V) : LieAlgebra Base.{r} (A.{u} q) where
  toModule := inferInstance
  lie_smul r x y := by
    apply extA
    · change b (first x) (r.down • first y) = r.down • b (first x) (first y)
      funext i
      fin_cases i <;> simp [b, alt, Pi.smul_apply, Algebra.smul_def] <;> ring
    · change q (alt (first x) (r.down • first y) 2 3) = r.down • q (alt (first x) (first y) 2 3)
      rw [← map_smul]
      congr 1
      simp [alt, Pi.smul_apply, Algebra.smul_def]
      ring
variable {q : K →ₗ[F] V}
@[simp] lemma first_pack (x : S) (z : V) : first (pack (q := q) x z : A.{u} q) = x := rfl
@[simp] lemma last_pack (x : S) (z : V) : last (pack (q := q) x z : A.{u} q) = z := rfl
@[simp] lemma first_br (x y : A.{u} q) : first ⁅x,y⁆ = b (first x) (first y) := rfl
@[simp] lemma last_br (x y : A.{u} q) : last ⁅x,y⁆ = q (alt (first x) (first y) 2 3) := rfl
@[simp] lemma first_add (x y : A.{u} q) : first (x+y) = first x + first y := rfl
@[simp] lemma last_add (x y : A.{u} q) : last (x+y) = last x + last y := rfl
@[simp] lemma first_sub (x y : A.{u} q) : first (x-y) = first x - first y := rfl
@[simp] lemma last_sub (x y : A.{u} q) : last (x-y) = last x - last y := rfl
@[simp] lemma first_smul (r : Base.{r}) (x : A.{u} q) : first (r • x) = r.down • first x := rfl
@[simp] lemma last_smul (r : Base.{r}) (x : A.{u} q) : last (r • x) = r.down • last x := rfl
@[simp] lemma first_zero : first (0 : A.{u} q) = 0 := rfl
@[simp] lemma last_zero : last (0 : A.{u} q) = 0 := rfl
noncomputable def E (q : K →ₗ[F] V) (i : Fin 5) (a : K) : A.{u} q := pack (Pi.single i a) 0
noncomputable def C (q : K →ₗ[F] V) (z : V) : A.{u} q := pack 0 z
@[simp] lemma E_first (i : Fin 5) (a : K) : first (E q i a : A.{u} q) = Pi.single i a := rfl
@[simp] lemma E_last (i : Fin 5) (a : K) : last (E q i a : A.{u} q) = 0 := rfl
@[simp] lemma C_first (z : V) : first (C q z : A.{u} q) = 0 := rfl
@[simp] lemma C_last (z : V) : last (C q z : A.{u} q) = z := rfl
lemma E_inj (i : Fin 5) : Function.Injective (E q i : K → A.{u} q) := by
  intro a d h
  simpa using congrArg (fun x => first x i) h
abbrev wt : Fin 5 → F := ![0,1,2,-2,-1]
noncomputable def w (i : Fin 5) : K := algebraMap F K (wt i)
lemma cw (i : Fin 5) : w i = (![0,1,2,-2,-1] : S) i := by
  have h2 : RatFunc.C (2 : F) = (2 : K) := map_ofNat (algebraMap F K) 2
  fin_cases i <;> simp [w, wt, h2]
lemma w_ne {i j : Fin 5} (h : i ≠ j) : w i ≠ w j := by
  have hinj : Function.Injective wt := by decide
  exact fun e => h (hinj ((algebraMap F K).injective e))
lemma w_nz {i : Fin 5} (h : i ≠ 0) : w i ≠ 0 := by simpa [cw] using w_ne h
lemma wt_nz {i : Fin 5} (h : i ≠ 0) : wt i ≠ 0 := fun e => w_nz h (by simp [w, e])
lemma axis0 (x : A.{u} q) (a : K) : ⁅E q 0 a,x⁆ = pack (fun i => w i * a * first x i) 0 := by
  apply extA
  · funext i
    fin_cases i <;> simp [b, alt, cw] <;> ring
  · simp [alt]
lemma e_smul (c : Base.{r}) (i : Fin 5) (a : K) : (c • E q i a : A.{u} q) = E q i (c.down • a) := by
  apply extA
  · funext j
    by_cases h : j = i <;> simp [h, Pi.smul_apply]
  · simp
lemma e_add (i : Fin 5) (a d : K) : (E q i (a+d) : A.{u} q) = E q i a + E q i d := by
  apply extA
  · funext j
    by_cases h : j = i <;> simp [h, Pi.add_apply]
  · simp
@[simp] lemma C_zero : (C q 0 : A.{u} q) = 0 := rfl
@[simp] lemma E_zero (i : Fin 5) : (E q i 0 : A.{u} q) = 0 := by
  apply extA <;> simp
lemma e_neg (i : Fin 5) (a : K) : (E q i (-a) : A.{u} q) = - E q i a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← e_add, neg_add_cancel, E_zero]
lemma eigen (i : Fin 5) (a : K) : (⁅E q 0 1,E q i a⁆ : A.{u} q) = (ULift.up (wt i) : Base.{r}) • E q i a := by
  rw [axis0, e_smul]
  apply extA
  · funext j
    by_cases h : j = i <;> simp [h, Algebra.smul_def, w]
  · simp
set_option maxHeartbeats 4000000 in
lemma e_br (i j : Fin 5) (a d : K) : (⁅E q i a,E q j d⁆ : A.{u} q) =
    E q (i+j) ((w j - w i)*a*d) + C q (if i = 2 ∧ j = 3 then q (a*d) else if i = 3 ∧ j = 2 then -q (a*d) else 0) := by
  apply extA
  · funext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [b, alt, cw, Pi.add_apply, Fin.add_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;>
      linear_combination (norm := (ring_nf <;> try simp [ch5]))
  · fin_cases i <;> fin_cases j <;> simp [alt, mul_comm]
lemma decom (x : A.{u} q) : x = (∑ i : Fin 5, E q i (first x i)) + C q (last x) := by
  apply extA
  · funext i
    fin_cases i <;> simp [Fin.sum_univ_succ, Pi.add_apply]
  · simp [Fin.sum_univ_succ]
lemma fir_zero_lie (x y : A.{u} q) (h : first x = 0) : ⁅x,y⁆ = 0 := by
  apply extA
  · funext i
    fin_cases i <;> simp [h, b, alt]
  · simp [h, alt]
@[simp] lemma C_lie (z : V) (x : A.{u} q) : ⁅C q z,x⁆ = 0 := fir_zero_lie _ _ rfl
@[simp] lemma lie_C (z : V) (x : A.{u} q) : ⁅x,C q z⁆ = 0 := by rw [← lie_skew, C_lie, neg_zero]
lemma eig_form (i : Fin 5) (hi : i ≠ 0) (x : A.{u} q)
    (H : ⁅E q 0 1,x⁆ = (ULift.up (wt i) : Base.{r}) • x) : x = E q i (first x i) := by
  rw [axis0] at H
  apply extA
  · funext j
    by_cases hj : j = i
    · simp [hj]
    · have hh := congrArg (fun y : A.{u} q => first y j) H
      change w j * 1 * first x j = wt i • first x j at hh
      rw [mul_one, Algebra.smul_def, ← w.eq_def] at hh
      have hh' : (w j - w i) * first x j = 0 := by rw [sub_mul, hh, sub_self]
      simpa [hj] using (mul_eq_zero.mp hh').resolve_left (sub_ne_zero.mpr (w_ne hj))
  · have hh := congrArg last H
    simp at hh
    simpa using (smul_eq_zero.mp hh.symm).resolve_left (wt_nz hi)
abbrev LD (q : K →ₗ[F] V) := LieDerivation Base.{r} (A.{u} q) (A.{u} q)
noncomputable abbrev inn (q : K →ₗ[F] V) := LieDerivation.inner Base.{r} (A.{u} q) (A.{u} q)
@[simp] lemma inner_val (x y : A.{u} q) : (inn.{r,u} q x) y = ⁅y,x⁆ := rfl
noncomputable def coeff (D : LD.{r,u} q) (i : Fin 5) : K →ₗ[F] K where
  toFun a := first (D (E q i a)) i
  map_add' a d := by simp [e_add, Pi.add_apply]
  map_smul' c a := by
    rw [← e_smul (ULift.up c : Base.{r}), map_smul]
    rfl
lemma a0_br (i : Fin 5) (a d : K) : (⁅E q 0 a,E q i d⁆ : A.{u} q) = (ULift.up (wt i) : Base.{r}) • E q i (a*d) := by
  rw [axis0, e_smul]
  apply extA
  · funext j
    by_cases h : j = i <;> simp [h, Algebra.smul_def, w] <;> ring
  · simp
lemma a0_br' (i : Fin 5) (a d : K) : (⁅E q 0 a,E q i d⁆ : A.{u} q) = E q i (w i*a*d) := by
  rw [a0_br.{0,u}, e_smul]
  change E q i (wt i • (a*d)) = _
  rw [Algebra.smul_def, ← w.eq_def, mul_assoc]
lemma w14 : w 4 - w 1 = -2 := by simp [cw]; ring
lemma w23 : w 3 - w 2 = 1 := by simp [cw]; linear_combination -ch5
lemma br14 (a d : K) : (⁅E q 1 a,E q 4 d⁆ : A.{u} q) = E q 0 (-2*a*d) := by
  rw [e_br, w14]
  change E q 0 (-2*a*d) + C q 0 = _
  simp
lemma br23 (a d : K) : (⁅E q 2 a,E q 3 d⁆ : A.{u} q) = E q 0 (a*d) + C q (q (a*d)) := by
  rw [e_br, w23, one_mul]
  rfl
lemma br12 (a d : K) : (⁅E q 1 a,E q 2 d⁆ : A.{u} q) = E q 3 (a*d) := by
  rw [e_br, show w 2 - w 1 = 1 by simp [cw]; ring, one_mul]
  change E q 3 (a*d) + C q 0 = _
  simp
lemma br13 (a d : K) : (⁅E q 1 a,E q 3 d⁆ : A.{u} q) = E q 4 (2*a*d) := by
  rw [e_br, show w 3 - w 1 = 2 by simp [cw]; linear_combination -ch5]
  change E q 4 (2*a*d) + C q 0 = _
  simp
lemma br14_onto (a : K) : (⁅E q 1 (a/(-2)),E q 4 1⁆ : A.{u} q) = E q 0 a := by
  rw [br14]
  congr 1
  rw [mul_one, mul_comm, div_mul_cancel₀ _ (neg_ne_zero.mpr two_nz)]
lemma normal_first (D : LD.{r,u} q) : ∃ v : A.{u} q, first ((D - inn.{r,u} q v) (E q 0 1)) = 0 := by
  let v : A.{u} q := pack (fun i => first (D (E q 0 1)) i / w i) 0
  refine ⟨v, ?_⟩
  let d : LD.{r,u} q := D - inn q v
  have H (i : Fin 5) (hi : i ≠ 0) : first (d (E q 0 1)) i = 0 := by
    change first (D (E q 0 1) - ⁅E q 0 1,v⁆) i = 0
    simp [axis0, v, Pi.sub_apply, w_nz hi, mul_comm (w i)]
  have hh : d (E q 0 1) = E q 0 (first (d (E q 0 1)) 0) + C q (last (d (E q 0 1))) := by
    apply extA
    · funext i
      by_cases hi : i = 0
      · simp [hi, Pi.add_apply]
      · simp [hi, H i hi, Pi.add_apply]
    · simp
  have e := d.apply_lie_eq_add (E q 0 1) (E q 1 1)
  rw [eigen, map_smul, hh, add_lie, C_lie, add_zero, axis0, a0_br'] at e
  have h1 := congrArg (fun x : A.{u} q => first x 1) e
  simp [cw, wt, Pi.add_apply, Pi.smul_apply] at h1
  have h0 : first (d (E q 0 1)) 0 = 0 := by simpa using h1
  change first (d (E q 0 1)) = 0
  funext i
  by_cases hi : i = 0
  · simpa [hi] using h0
  · exact H i hi
lemma normal_form (D : LD.{r,u} q) (H : first (D (E q 0 1)) = 0) :
    ∀ i a, D (E q i a) = E q i (coeff D i a) := by
  have Hnz (i : Fin 5) (hi : i ≠ 0) (a : K) : D (E q i a) = E q i (coeff D i a) := by
    have hh := D.apply_lie_eq_add (E q 0 1) (E q i a)
    rw [eigen, map_smul, fir_zero_lie _ _ H, add_zero] at hh
    exact eig_form i hi _ hh.symm
  intro i a
  by_cases hi : i = 0
  · subst i
    have e := D.apply_lie_eq_add (E q 1 (a/(-2))) (E q 4 1)
    rw [br14_onto, Hnz 1 (by decide), Hnz 4 (by decide), br14, br14, ← e_add] at e
    have he := congrArg (fun x : A.{u} q => first x 0) e
    simp only [E_first, Pi.single_eq_same] at he
    change coeff D 0 a = _ at he
    rw [he]
    exact e
  · exact Hnz i hi a
lemma coeff_law (D : LD.{r,u} q) (hf : ∀ i a, D (E q i a) = E q i (coeff D i a))
    (i : Fin 5) (hi : i ≠ 0) (a d : K) :
    coeff D i (a*d) = a * coeff D i d + coeff D 0 a * d := by
  have e := D.apply_lie_eq_add (E q 0 a) (E q i d)
  rw [a0_br, map_smul, hf, hf, hf, a0_br, a0_br, ← smul_add, ← e_add] at e
  let c : Base.{r} := ULift.up (wt i)
  have hc : c ≠ 0 := fun h => wt_nz hi (congrArg ULift.down h)
  have ee := congrArg (fun x : A.{u} q => c⁻¹ • x) e
  change c⁻¹ • (c • E q i (coeff D i (a*d))) = c⁻¹ • (c • E q i _) at ee
  rw [inv_smul_smul₀ hc, inv_smul_smul₀ hc] at ee
  exact E_inj i ee
lemma coeff_split (D : LD.{r,u} q) (hf : ∀ i a, D (E q i a) = E q i (coeff D i a))
    (i : Fin 5) (hi : i ≠ 0) (a : K) : coeff D i a = a * coeff D i 1 + coeff D 0 a := by
  simpa only [mul_one] using coeff_law D hf i hi a 1
noncomputable def fieldD (D : LD.{r,u} q) (hf : ∀ i a, D (E q i a) = E q i (coeff D i a)) : Derivation F K K :=
  Derivation.mk' (coeff D 0) (by
    intro a d
    have hh := coeff_law D hf 1 (by decide) a d
    have step := coeff_split D hf 1 (by decide : (1:Fin 5) ≠ 0)
    rw [step (a*d), step d] at hh
    simp only [smul_eq_mul]
    linear_combination hh)
lemma coeff_offsets (D : LD.{r,u} q) (H : first (D (E q 0 1)) = 0)
    (hf : ∀ i a, D (E q i a) = E q i (coeff D i a)) :
    ∀ i, coeff D i 1 = w i * coeff D 1 1 := by
  have h0 : coeff D 0 1 = 0 := congrFun H 0
  have h14 := D.apply_lie_eq_add (E q 1 1) (E q 4 1)
  simp only [br14, mul_one, hf, ← e_add] at h14
  have h14' := E_inj (0 : Fin 5) h14
  have hneg (f : K →ₗ[F] K) : f (-2) = -2 * f 1 := by
    rw [show (-2:K) = -(1+1) by ring, map_neg, map_add]
    ring
  rw [hneg, h0] at h14'
  have h4 : coeff D 4 1 = -coeff D 1 1 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr two_nz)
    linear_combination -h14'
  have h13 := D.apply_lie_eq_add (E q 1 1) (E q 3 1)
  simp only [br13, mul_one, hf, ← e_add] at h13
  have h13' := E_inj (4 : Fin 5) h13
  have hpos (f : K →ₗ[F] K) : f 2 = 2 * f 1 := by
    rw [show (2:K) = 1+1 by ring, map_add]
    ring
  rw [hpos, h4] at h13'
  have h3 : coeff D 3 1 = -2 * coeff D 1 1 := by
    apply mul_left_cancel₀ two_nz
    linear_combination -h13'
  have h12 := D.apply_lie_eq_add (E q 1 1) (E q 2 1)
  simp only [br12, mul_one, one_mul, hf, ← e_add] at h12
  have h12' := E_inj (3 : Fin 5) h12
  rw [h3] at h12'
  have h2 : coeff D 2 1 = 2 * coeff D 1 1 := by
    linear_combination -h12' - coeff D 1 1 * ch5
  intro i
  fin_cases i <;> simp [cw, h0, h2, h3, h4]
lemma center_fieldD (D : LD.{r,u} q) (H : first (D (E q 0 1)) = 0)
    (hf : ∀ i a, D (E q i a) = E q i (coeff D i a)) (a : K) :
    last (D (C q (q a))) = q (fieldD D hf a) := by
  have hh := D.apply_lie_eq_add (E q 2 a) (E q 3 1)
  simp only [br23, mul_one, map_add, hf] at hh
  have h := congrArg last hh
  simp only [last_add, E_last, C_last, zero_add] at h
  rw [coeff_split D hf 2 (by decide), coeff_offsets D H hf 2, coeff_offsets D H hf 3, ← map_add] at h
  have he : a * (w 3 * coeff D 1 1) + (a * (w 2 * coeff D 1 1) + coeff D 0 a) = coeff D 0 a := by simp [cw]
  rw [he] at h
  exact h
lemma normalized_inner (hq : Function.Surjective q) (D : LD.{r,u} q)
    (H : first (D (E q 0 1)) = 0) (hf : ∀ i a, D (E q i a) = E q i (coeff D i a))
    (hd : fieldD D hf = 0) : D = inn q (E q 0 (-(coeff D 1 1))) := by
  have hh (a : K) : coeff D 0 a = 0 := by exact DFunLike.congr_fun hd a
  let d : LD.{r,u} q := D - inn q (E q 0 (-(coeff D 1 1)))
  have hE (i : Fin 5) (a : K) : d (E q i a) = 0 := by
    change D (E q i a) - ⁅E q i a, E q 0 (-((coeff D 1) 1))⁆ = 0
    rw [sub_eq_zero, hf, ← lie_skew (E q i a) (E q 0 _), a0_br', ← e_neg]
    congr 1
    by_cases hi : i = 0
    · subst i
      simp [hh, cw]
    · rw [coeff_split D hf i hi, coeff_offsets D H hf i, hh]
      ring
  have hC (z : V) : d (C q z) = 0 := by
    obtain ⟨a, rfl⟩ := hq z
    have e := d.apply_lie_eq_add (E q 2 a) (E q 3 1)
    simpa only [br23, mul_one, map_add, hE, lie_zero, zero_lie, zero_add, add_zero] using e
  apply LieDerivation.ext
  intro x
  apply sub_eq_zero.mp
  change d x = 0
  conv_lhs => rw [decom x]
  simp [map_sum, hE, hC]
lemma complete (hq : Function.Surjective q)
    (rigid : ∀ d : Derivation F K K, (∀ a, q a = 0 → q (d a) = 0) → d = 0) :
    Function.Surjective (inn.{r,u} q) := by
  intro D
  obtain ⟨v, h⟩ := normal_first D
  let d : LD.{r,u} q := D - inn q v
  have hn := normal_form d h
  have hz : fieldD d hn = 0 := by
    apply rigid
    intro a ha
    have e := center_fieldD d h hn a
    simpa [ha] using e.symm
  have e := normalized_inner hq d h hn hz
  refine ⟨E q 0 (-(coeff d 1 1)) + v, ?_⟩
  rw [map_add, ← e]
  exact sub_add_cancel _ _
lemma perfect (hq : Function.Surjective q) : LieAlgebra.derivedSeries Base.{r} (A.{u} q) 1 = ⊤ := by
  let I := LieAlgebra.derivedSeries Base.{r} (A.{u} q) 1
  have hb (x y : A.{u} q) : ⁅x,y⁆ ∈ I := by
    change ⁅x,y⁆ ∈ ⁅(⊤ : LieIdeal Base.{r} (A.{u} q)), (⊤ : LieIdeal Base.{r} (A.{u} q))⁆
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  have h0 (a : K) : E q 0 a ∈ I := by
    rw [← br14_onto]
    exact hb _ _
  have hE (i : Fin 5) (a : K) : E q i a ∈ I := by
    by_cases hi : i = 0
    · simpa [hi] using h0 a
    · have h := hb (E q 0 (w i)⁻¹) (E q i a)
      rwa [a0_br', mul_inv_cancel₀ (w_nz hi), one_mul] at h
  have hC (z : V) : C q z ∈ I := by
    obtain ⟨a, rfl⟩ := hq z
    have h := hb (E q 2 a) (E q 3 1)
    rw [br23, mul_one] at h
    have hs := I.sub_mem h (h0 a)
    simpa [add_sub_cancel_left] using hs
  apply top_unique
  intro x _
  rw [decom x]
  exact I.add_mem (I.toSubmodule.sum_mem fun i _ => hE i _) (hC _)
noncomputable abbrev zq : K →ₗ[F] PUnit := 0
abbrev G := A zq
@[simp] lemma gC (z : PUnit) : (C zq z : G.{u}) = 0 := extA _ _ rfl (Subsingleton.elim _ _)
noncomputable def proj (q : K →ₗ[F] V) : A.{u} q →ₗ⁅Base.{r}⁆ G.{v} where
  toFun x := pack (first x) PUnit.unit
  map_add' _ _ := extA _ _ rfl (Subsingleton.elim _ _)
  map_smul' _ _ := extA _ _ rfl (Subsingleton.elim _ _)
  map_lie' {_ _} := extA _ _ rfl (Subsingleton.elim _ _)
lemma proj_onto (q : K →ₗ[F] V) : Function.Surjective (proj.{r,u,v} q) := by
  intro x
  exact ⟨pack (first x) 0, extA _ _ rfl (Subsingleton.elim _ _)⟩
lemma proj_central (q : K →ₗ[F] V) : (proj.{r,u,v} q).ker ≤ LieAlgebra.center Base.{r} (A.{u} q) := by
  intro x hx
  have hh : first x = 0 := congrArg first (LieHom.mem_ker.mp hx)
  change ∀ y : A.{u} q, ⁅y,x⁆ = 0
  intro y
  rw [← lie_skew y x, fir_zero_lie x y hh, neg_zero]
lemma isolate (I : LieIdeal Base.{r} G.{u}) (x : G.{u}) (hx : x ∈ I) (t : Finset (Fin 5)) :
    ∃ y ∈ I, ∀ j, first y j = (∏ k ∈ t, (w j-w k)) * first x j := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨x,hx,by simp⟩
  | insert k t hk ih =>
    obtain ⟨y, hy, he⟩ := ih
    refine ⟨⁅E zq 0 1,y⁆ - (ULift.up (wt k) : Base.{r}) • y,
      I.sub_mem (I.lie_mem hy) (I.smul_mem _ hy), ?_⟩
    intro j
    rw [axis0]
    change w j * 1 * first y j - wt k • first y j = _
    rw [mul_one, Algebra.smul_def, ← w.eq_def, he, Finset.prod_insert hk]
    ring
instance : LieAlgebra.IsSimple Base.{r} G.{u} where
  non_abelian := by
    intro h
    have he : (⁅E zq 0 1, E zq 1 1⁆ : G.{u}) = 0 := h.trivial _ _
    rw [a0_br', show w 1 = 1 by simp [cw], one_mul, one_mul, ← E_zero (q := zq) 1] at he
    exact one_ne_zero (E_inj 1 he)
  eq_bot_or_eq_top I := by
    classical
    by_cases hI : I = ⊥
    · exact Or.inl hI
    right
    obtain ⟨x, hx, hx0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
    have hn : x ≠ 0 := fun h => hx0 (h ▸ LieSubmodule.zero_mem _)
    have hex : ∃ i, first x i ≠ 0 := by
      by_contra! hh
      exact hn (extA _ _ (funext hh) (Subsingleton.elim _ _))
    obtain ⟨i, hi⟩ := hex
    obtain ⟨y, hy, he⟩ := isolate I x hx (Finset.univ.erase i)
    have hyi : first y i ≠ 0 := by
      rw [he]
      apply mul_ne_zero _ hi
      exact Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (w_ne (Ne.symm (Finset.ne_of_mem_erase hj))))
    have hye : y = E zq i (first y i) := by
      apply extA
      · funext j
        by_cases hj : j = i
        · simp [hj]
        · have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
          have h0 : (∏ k ∈ Finset.univ.erase i, (w j - w k)) = 0 :=
            Finset.prod_eq_zero hj' (sub_self _)
          simpa [hj, h0] using he j
      · exact Subsingleton.elim _ _
    rw [hye] at hy
    have hE0 : ∃ a, a ≠ 0 ∧ E zq 0 a ∈ I := by
      by_cases hi0 : i = 0
      · exact ⟨_, hyi, by simpa [hi0] using hy⟩
      · have hi' : i ≠ -i := by fin_cases i <;> first | contradiction | decide
        have h := I.lie_mem (x := E zq (-i) 1) hy
        rw [e_br, neg_add_cancel, gC, add_zero, mul_one] at h
        exact ⟨_,mul_ne_zero (sub_ne_zero.mpr (w_ne hi')) hyi,h⟩
    obtain ⟨a, ha, h0⟩ := hE0
    have hEn (j : Fin 5) (hj : j ≠ 0) (d : K) : E zq j d ∈ I := by
      let y : G.{u} := E zq j ((w j*a)⁻¹*d)
      have h := I.neg_mem (I.lie_mem (x := y) h0)
      rw [lie_skew, a0_br', ← mul_assoc (w j*a), mul_inv_cancel₀ (mul_ne_zero (w_nz hj) ha), one_mul] at h
      exact h
    have hE (j : Fin 5) (d : K) : E zq j d ∈ I := by
      by_cases hj : j = 0
      · subst j
        rw [← br14_onto]
        exact I.lie_mem (hEn 4 (by decide) 1)
      · exact hEn j hj d
    apply top_unique
    intro z _
    rw [decom z, gC, add_zero]
    exact I.toSubmodule.sum_mem fun j _ => hE j _

noncomputable def tx : K := RatFunc.X
lemma c_poly (a : F) : algebraMap F K a = algebraMap (Polynomial F) K (Polynomial.C a) := by
  rw [IsScalarTower.algebraMap_apply F (Polynomial F) K]
  rfl
open Polynomial TrivSqZeroExt in
noncomputable def sq : Polynomial F →ₐ[F] TrivSqZeroExt K K := aeval (inl tx + inr (1 : K) : TrivSqZeroExt K K)
open Polynomial TrivSqZeroExt in
lemma sq_fst (p : Polynomial F) : (sq p).fst = algebraMap (Polynomial F) K p := by
  have H : (TrivSqZeroExt.fstHom F K K).toRingHom.comp sq.toRingHom = algebraMap (Polynomial F) K := by
    apply Polynomial.ringHom_ext
    · intro a
      change (sq (Polynomial.C a)).fst = algebraMap (Polynomial F) K (Polynomial.C a)
      rw [← c_poly]
      simp [sq, TrivSqZeroExt.algebraMap_eq_inl']
    · simp [sq, tx, RatFunc.algebraMap_X]
  exact DFunLike.congr_fun H p
open Polynomial TrivSqZeroExt in
noncomputable def sqK : K →+* TrivSqZeroExt K K := IsLocalization.lift
    (M := nonZeroDivisors (Polynomial F)) (S := K) (g := sq.toRingHom) (by
      intro p
      apply isUnit_iff_isUnit_fst.mpr
      change IsUnit (sq (p : Polynomial F)).fst
      rw [sq_fst, isUnit_iff_ne_zero]
      exact RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp p.property))
lemma sqK_poly (p : Polynomial F) : sqK (algebraMap (Polynomial F) K p) = sq p := by
  unfold sqK
  rw [IsLocalization.lift_eq]
  rfl
lemma sqK_fst (x : K) : (sqK x).fst = x := by
  induction x using RatFunc.induction_on with
  | _ p q hq =>
    change ((TrivSqZeroExt.fstHom F K K).toRingHom.comp sqK) (algebraMap (Polynomial F) K p / algebraMap (Polynomial F) K q) = _
    rw [map_div₀]
    change (sqK (algebraMap (Polynomial F) K p)).fst / (sqK (algebraMap (Polynomial F) K q)).fst = _
    rw [sqK_poly, sqK_poly, sq_fst, sq_fst]
noncomputable def delta : Derivation F K K := Derivation.mk'
  { toFun := fun a => (sqK a).snd
    map_add' := fun a b => by simp
    map_smul' := fun c a => by
      have H : sqK (algebraMap F K c) = algebraMap F (TrivSqZeroExt K K) c := by
        rw [c_poly, sqK_poly]
        exact sq.commutes c
      simp only [Algebra.smul_def, map_mul, H]
      simp [TrivSqZeroExt.snd_mul, smul_eq_mul, TrivSqZeroExt.algebraMap_eq_inl'] }
  (by intro a b; simp [TrivSqZeroExt.snd_mul, sqK_fst, smul_eq_mul, mul_comm])
lemma delta_X : delta tx = 1 := by
  change (sqK tx).snd = 1
  rw [show tx = algebraMap (Polynomial F) K Polynomial.X from RatFunc.algebraMap_X.symm, sqK_poly]
  simp [sq]
noncomputable def W : Submodule F K where
  carrier := { x | ∃ a b : F, x = a • tx + b • (tx^2+1) }
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by simp only [add_smul]; abel⟩
  smul_mem' := by
    rintro c _ ⟨a,b,rfl⟩
    exact ⟨c*a,c*b,by simp [smul_add, mul_smul]⟩
lemma tx_mem : tx ∈ W := ⟨1,0,by simp⟩
lemma tx2_mem : tx^2+1 ∈ W := ⟨0,1,by simp⟩
open Polynomial in
lemma stab (d : Derivation F K K) (hh : ∀ x ∈ W, d x ∈ W) : d = 0 := by
  have hp : ∀ p : Polynomial F, aeval tx p = algebraMap (Polynomial F) K p := by
    have H : (aeval tx).toRingHom = algebraMap (Polynomial F) K := by
      apply Polynomial.ringHom_ext
      · intro a
        change aeval tx (Polynomial.C a) = _
        rw [← c_poly]
        simp
      · simp [tx, RatFunc.algebraMap_X]
    exact fun p => DFunLike.congr_fun H p
  suffices h : d tx = 0 by
    have hp' (p : Polynomial F) : d (algebraMap (Polynomial F) K p) = 0 := by
      rw [← hp, Derivation.map_aeval, h, smul_zero]
    ext x
    induction x using RatFunc.induction_on with
    | _ p q hq => simp [Derivation.leibniz_div, hp']
  obtain ⟨a,b,h₁⟩ := hh _ tx_mem
  obtain ⟨c,e,h₂⟩ := hh _ tx2_mem
  have h₂' : (2 : K) * tx * d tx = c • tx + e • (tx^2+1) := by
    rw [← h₂, map_add, Derivation.leibniz_pow]
    simp [smul_eq_mul]
    ring
  rw [h₁] at h₂'
  simp only [Algebra.smul_def, c_poly, tx, ← RatFunc.algebraMap_X, ← map_mul, ← map_pow, ← map_one (algebraMap (Polynomial F) K), ← map_add, ← map_ofNat (algebraMap (Polynomial F) K)] at h₂'
  have h₃ := RatFunc.algebraMap_injective F h₂'
  have h0 := congrArg (fun p : Polynomial F => p.coeff 0) h₃
  have h2 := congrArg (fun p : Polynomial F => p.coeff 2) h₃
  have h3 := congrArg (fun p : Polynomial F => p.coeff 3) h₃
  have hTwo : (2 : Polynomial F) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
  simp [mul_add, mul_assoc, coeff_add, coeff_X_pow, coeff_X_mul, coeff_C_mul, hTwo] at h0 h2 h3
  have he : e = 0 := h0.symm
  have ha : a = 0 := by simpa [he, show (2:F) ≠ 0 by decide] using h2
  have hb : b = 0 := by simpa [show (2:F) ≠ 0 by decide] using h3
  simp [h₁, ha, hb]
noncomputable def quot : K →ₗ[F] (K ⧸ W) := W.mkQ
lemma quot_onto : Function.Surjective quot := Submodule.mkQ_surjective W
lemma quot_rigid (d : Derivation F K K) (hd : ∀ a, quot a = 0 → quot (d a) = 0) : d = 0 := by
  apply stab d
  intro a ha
  apply (Submodule.Quotient.mk_eq_zero W).mp
  apply hd a
  exact (Submodule.Quotient.mk_eq_zero W).mpr ha
noncomputable def outer : LD.{r,u} zq where
  toFun x := pack (fun i => delta (first x i)) PUnit.unit
  map_add' x y := by
    apply extA
    · funext i
      simp [Pi.add_apply]
    · exact Subsingleton.elim _ _
  map_smul' c x := by
    apply extA
    · funext i
      simp [Pi.smul_apply]
    · exact Subsingleton.elim _ _
  leibniz' x y := by
    have h2 : delta (2:K) = 0 := delta.map_natCast 2
    apply extA
    · funext i
      change delta (b (first x) (first y) i) =
        b (first x) (fun j => delta (first y j)) i - b (first y) (fun j => delta (first x j)) i
      fin_cases i <;> simp [b, alt, Derivation.leibniz, smul_eq_mul, h2] <;> ring
    · exact Subsingleton.elim _ _
lemma not_complete : ¬ Function.Surjective (inn.{r,u} zq) := by
  intro h
  obtain ⟨x,hx⟩ := h (outer.{r,u})
  have e := congrArg (fun d : LD.{r,u} zq => first (d (E zq 0 tx)) 0) hx
  change first ⁅E zq 0 tx,x⁆ 0 = delta ((Pi.single (0 : Fin 5) tx : S) 0) at e
  simp [axis0, cw, delta_X] at e
lemma counterexample :
    ¬ (∀ (k : Type r) [Field k] (L : Type u) (g : Type v)
        [LieRing L] [LieAlgebra k L] [LieRing g] [LieAlgebra k g]
        [LieAlgebra.IsSimple k g] (p : LieHom k L g),
        Function.Surjective p → p.ker ≤ LieAlgebra.center k L →
        LieAlgebra.derivedSeries k L 1 = ⊤ →
        Function.Surjective (LieDerivation.inner (R := k) (L := L) (M := L)) →
        Function.Surjective (LieDerivation.inner (R := k) (L := g) (M := g))) := by
  intro h
  exact not_complete.{r,v} (h Base.{r} (A.{u} quot) G.{v} (proj.{r,u,v} quot)
    (proj_onto.{r,u,v} quot) (proj_central.{r,u,v} quot) (perfect.{r,u} quot_onto) (complete.{r,u} quot_onto quot_rigid))
end OMA.WittCover

theorem OMA.solution : type_of% @OMA.S_mo_332593.main := by
  exact OMA.WittCover.counterexample
