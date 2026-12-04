import OMAStatements.S_mo_253356

namespace OMA.S_mo_253356
open Matrix

abbrev Mat (K : Type) := Matrix (Fin 2) (Fin 2) K
abbrev SL (K : Type) [CommRing K] := Matrix.SpecialLinearGroup (Fin 2) K
abbrev val {K : Type} [CommRing K] (P : SL K) : Mat K := P.1
abbrev lift (R : Subring ℂ) : Mat R →+* Mat ℂ := R.subtype.mapMatrix

def m {K : Type} (a b c d : K) : Mat K := !![a,b;c,d]
@[simp] lemma m00 {K : Type} (a b c d : K) : m a b c d 0 0 = a := rfl
@[simp] lemma m01 {K : Type} (a b c d : K) : m a b c d 0 1 = b := rfl
@[simp] lemma m10 {K : Type} (a b c d : K) : m a b c d 1 0 = c := rfl
@[simp] lemma m11 {K : Type} (a b c d : K) : m a b c d 1 1 = d := rfl
lemma ext2 {K : Type} {A B : Mat K} (h₀ : A 0 0 = B 0 0) (h₁ : A 0 1 = B 0 1)
    (h₂ : A 1 0 = B 1 0) (h₃ : A 1 1 = B 1 1) : A = B := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> assumption
lemma tr2 {K : Type} [AddCommMonoid K] (A : Mat K) : trace A = A 0 0 + A 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]
lemma mul2 {K : Type} [NonUnitalNonAssocSemiring K] (A B : Mat K) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma matRep {K : Type} (A : Mat K) : ∃ a b c d, A = m a b c d :=
  ⟨_,_,_,_,ext2 rfl rfl rfl rfl⟩
lemma detLift {R : Subring ℂ} (A : Mat R) : (lift R A).det = (A.det : ℂ) := by
  simp [Matrix.det_fin_two]
lemma trLift {R : Subring ℂ} (A : Mat R) : trace (lift R A) = ((trace A : R) : ℂ) := by
  simp [Matrix.trace, Fin.sum_univ_two]
lemma liftInj {R : Subring ℂ} : Function.Injective (lift R) := by
  intro A B h
  apply Matrix.ext
  intro i j
  exact Subtype.ext (congrArg (fun M : Mat ℂ => M i j) h)
lemma liftM {R : Subring ℂ} (a b c d : R) : lift R (m a b c d) = m (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) :=
  ext2 rfl rfl rfl rfl

def Frac (R : Subring ℂ) : Prop := ∀ t : ℂ, ∃ p q : R, q ≠ 0 ∧ t = (p : ℂ) / (q : ℂ)
lemma clearMat {R : Subring ℂ} (h : Frac R) (N : Mat ℂ) : ∃ q : ℂ, q ≠ 0 ∧ ∃ M : Mat R, lift R M = q • N := by
  classical
  choose p q hq hN using h
  let S : Finset (Fin 2 × Fin 2) := Finset.univ
  let Q := ∏ k ∈ S, (q (N k.1 k.2) : ℂ)
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ hh => hq _ (Subtype.ext hh))
  have H (i j : Fin 2) : Q * N i j ∈ R := by
    let k := (i,j)
    have hk : k ∈ S := Finset.mem_univ _
    have heq := Finset.prod_erase_mul S (fun k => (q (N k.1 k.2) : ℂ)) hk
    have hq' : (q (N i j) : ℂ) ≠ 0 := fun hh => hq _ (Subtype.ext hh)
    change _ * (q (N i j) : ℂ) = Q at heq
    have hval := (eq_div_iff hq').mp (hN (N i j))
    rw [← heq, mul_assoc, mul_comm (q (N i j) : ℂ), hval]
    exact R.mul_mem (R.prod_mem fun k _ => (q (N k.1 k.2)).2) (p (N i j)).2
  refine ⟨Q,hQ, Matrix.of fun i j => ⟨Q * N i j,H i j⟩, ?_⟩
  ext i j
  rfl

def Rel (A B C D : Mat ℂ) : Prop := ∃ P : SL ℂ,
  val P * A = C * val P ∧ val P * B = D * val P
lemma relRaw {A B C D S : Mat ℂ} (h : S.det ≠ 0)
    (hA : S * A = C * S) (hB : S * B = D * S) : Rel A B C D := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq S.det⁻¹ (n := 2) (by decide)
  have hs : (r • S).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hr, inv_mul_cancel₀ h]
  refine ⟨⟨r • S, hs⟩, ?_, ?_⟩
  · change (r • S) * A = C * (r • S)
    rw [smul_mul_assoc, mul_smul_comm, hA]
  · change (r • S) * B = D * (r • S)
    rw [smul_mul_assoc, mul_smul_comm, hB]
lemma relId (A B : Mat ℂ) : Rel A B A B := by
  exact ⟨1, by change 1 * A = A * 1; simp, by change 1 * B = B * 1; simp⟩
lemma invL (P : SL ℂ) : val P⁻¹ * val P = 1 := by
  change val (P⁻¹ * P) = 1
  rw [inv_mul_cancel]
  rfl
lemma invR (P : SL ℂ) : val P * val P⁻¹ = 1 := by
  simpa only [inv_inv] using invL P⁻¹
lemma relSymm {A B C D : Mat ℂ} (h : Rel A B C D) : Rel C D A B := by
  obtain ⟨P, hA, hB⟩ := h
  refine ⟨P⁻¹, ?_, ?_⟩
  · calc
      _ = val P⁻¹ * (C * val P) * val P⁻¹ := by rw [mul_assoc, mul_assoc, invR, mul_one]
      _ = _ := by rw [← hA, ← mul_assoc (val P⁻¹), invL, one_mul]
  · calc
      _ = val P⁻¹ * (D * val P) * val P⁻¹ := by rw [mul_assoc, mul_assoc, invR, mul_one]
      _ = _ := by rw [← hB, ← mul_assoc (val P⁻¹), invL, one_mul]
lemma relTrans {A B C D E F : Mat ℂ} (h : Rel A B C D) (h' : Rel C D E F) : Rel A B E F := by
  obtain ⟨P, hA, hB⟩ := h
  obtain ⟨Q, hC, hD⟩ := h'
  refine ⟨Q * P, ?_, ?_⟩
  · change (val Q * val P) * A = E * (val Q * val P)
    rw [mul_assoc, hA, ← mul_assoc, hC, mul_assoc]
  · change (val Q * val P) * B = F * (val Q * val P)
    rw [mul_assoc, hB, ← mul_assoc, hD, mul_assoc]
lemma relSwap {A B C D : Mat ℂ} (h : Rel A B C D) : Rel B A D C := by
  obtain ⟨P, hA, hB⟩ := h
  exact ⟨P, hB, hA⟩
lemma trRel {A C : Mat ℂ} {P : SL ℂ} (h : val P * A = C * val P) : trace A = trace C := by
  calc
    trace A = trace (val P⁻¹ * (val P * A)) := by rw [← mul_assoc, invL, one_mul]
    _ = trace C := by rw [Matrix.trace_mul_comm, h, mul_assoc, invR, mul_one]
lemma detRel {A C : Mat ℂ} {P : SL ℂ} (h : val P * A = C * val P) : A.det = C.det := by
  have hp : (val P).det = 1 := P.property
  simpa only [Matrix.det_mul, hp, one_mul, mul_one] using congrArg Matrix.det h
lemma prodRel {A B C D : Mat ℂ} {P : SL ℂ} (h : val P * A = C * val P)
    (h' : val P * B = D * val P) : val P * (A * B) = (C * D) * val P := by
  rw [← mul_assoc, h, mul_assoc, h', ← mul_assoc]
lemma commRel {A B C D : Mat ℂ} (h : Rel A B C D) (hc : A*B=B*A) : C*D=D*C := by
  obtain ⟨P,hA,hB⟩ := h
  have h₁ := prodRel (P := P) hA hB
  have h₂ := prodRel (P := P) hB hA
  rw [hc,h₂] at h₁
  have H := congrArg (fun T : Mat ℂ => T * val P⁻¹) h₁
  simpa only [mul_assoc,invR,mul_one] using H.symm

def Data (A B : Mat ℂ) (x y z : ℂ) : Prop :=
  A.det=1 ∧ B.det=1 ∧ trace A=x ∧ trace B=y ∧ trace (A*B)=z
lemma dataRel {A B C D : Mat ℂ} {x y z : ℂ} (h : Rel A B C D) (hd : Data A B x y z) : Data C D x y z := by
  obtain ⟨P,hA,hB⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hd
  exact ⟨(detRel (P := P) hA).symm.trans h₁, (detRel (P := P) hB).symm.trans h₂,
    (trRel (P := P) hA).symm.trans h₃, (trRel (P := P) hB).symm.trans h₄,
    (trRel (P := P) (prodRel (P := P) hA hB)).symm.trans h₅⟩
lemma dataSwap {A B : Mat ℂ} {x y z : ℂ} (h : Data A B x y z) : Data B A y x z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨h₂,h₁,h₄,h₃,(Matrix.trace_mul_comm _ _).trans h₅⟩

def Des (R : Subring ℂ) (A B : Mat ℂ) : Prop := ∃ C D : Mat R, Rel A B (lift R C) (lift R D)
lemma desSwap {R : Subring ℂ} {A B : Mat ℂ} (h : Des R A B) : Des R B A := by
  obtain ⟨C,D,h⟩ := h
  exact ⟨D,C,relSwap h⟩
lemma desTrans {R : Subring ℂ} {A B C D : Mat ℂ} (h : Rel A B C D) (h' : Des R C D) : Des R A B := by
  obtain ⟨E,F,h'⟩ := h'
  exact ⟨E,F,relTrans h h'⟩
lemma desIff (R : Subring ℂ) : HasSimultaneousDescent R ↔
    ∀ A B : Mat ℂ, A.det=1 → B.det=1 → trace A ∈ R → trace B ∈ R → trace (A*B) ∈ R → Des R A B := by
  constructor
  · intro h A B ha hb hx hy hz
    obtain ⟨P,C,D,hA,hB⟩ := h ⟨A,ha⟩ ⟨B,hb⟩ hx hy hz
    change val P * A * val P⁻¹ = lift R (val C) at hA
    change val P * B * val P⁻¹ = lift R (val D) at hB
    exact ⟨val C,val D,P,by rw [← hA,mul_assoc,invL,mul_one],by rw [← hB,mul_assoc,invL,mul_one]⟩
  · intro h A B hx hy hz
    obtain ⟨C,D,P,hA,hB⟩ := h (val A) (val B) A.2 B.2 hx hy hz
    have hC : C.det = 1 := by
      apply Subtype.ext
      change (C.det : ℂ) = 1
      rw [← detLift, ← detRel (P := P) hA]
      exact A.2
    have hD : D.det = 1 := by
      apply Subtype.ext
      change (D.det : ℂ) = 1
      rw [← detLift, ← detRel (P := P) hB]
      exact B.2
    refine ⟨P,⟨C,hC⟩,⟨D,hD⟩,?_ ,?_⟩
    · change val P * val A * val P⁻¹ = lift R C
      rw [hA,mul_assoc,invR,mul_one]
    · change val P * val B * val P⁻¹ = lift R D
      rw [hB,mul_assoc,invR,mul_one]

lemma necessaryFrac {R : Subring ℂ} (h : HasSimultaneousDescent R) : Frac R := by
  intro t
  let A := m (1 : ℂ) 1 0 1
  let B := m (1 : ℂ) t 0 1
  have ht : (1 : ℂ) + 1 ∈ R := R.add_mem R.one_mem R.one_mem
  obtain ⟨C,D,P,hA,hB⟩ := (desIff R).mp h A B (by simp [A,Matrix.det_fin_two])
    (by simp [B,Matrix.det_fin_two]) (by simpa [A,tr2] using ht) (by simpa [B,tr2] using ht)
    (by simpa [A,B,tr2,mul2] using ht)
  have hN : B - 1 = t • (A - 1) := by
    apply ext2 <;> simp [A,B]
  have hb : lift R (D-1) = t • lift R (C-1) := by
    rw [map_sub,map_sub,map_one]
    have hB' : val P * B * val P⁻¹ = lift R D := by rw [hB,mul_assoc,invR,mul_one]
    have hA' : val P * A * val P⁻¹ = lift R C := by rw [hA,mul_assoc,invR,mul_one]
    have H := congrArg (fun U : Mat ℂ => val P * U * val P⁻¹) hN
    simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, invR, hA',hB'] using H
  have hC : C ≠ 1 := by
    intro hc
    have H : A = 1 := by
      rw [hc,map_one,one_mul] at hA
      calc
        A = val P⁻¹ * (val P * A) := by rw [← mul_assoc,invL,one_mul]
        _ = 1 := by rw [hA,invL]
    have H' := congrArg (fun T : Mat ℂ => T 0 1) H
    simp [A] at H'
  have hh : ∃ i j, (C-1) i j ≠ 0 := by
    classical
    by_contra! H
    apply hC
    apply sub_eq_zero.mp
    exact Matrix.ext H
  obtain ⟨i,j,hq⟩ := hh
  refine ⟨(D-1) i j,(C-1) i j,hq,?_⟩
  apply (eq_div_iff (fun he => hq (Subtype.ext he))).mpr
  exact (congrArg (fun M : Mat ℂ => M i j) hb).symm

lemma roots2 (x : ℂ) : ∃ u v : ℂ, u + v = x ∧ u * v = 1 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 2 - 4) (n := 2) (by decide)
  refine ⟨(x+s)/2, (x-s)/2, ?_, ?_⟩
  · ring
  · linear_combination -hs / 4
def delta (x y z : ℂ) : ℂ := x^2 + y^2 + z^2 - x*y*z - 4
lemma deltaSwap (x y z : ℂ) : delta y x z = delta x y z := by unfold delta; ring
lemma delta_diag (u v a b c d : ℂ) (hu : u*v=1) (hd : a*d-b*c=1) :
    delta (u+v) (a+d) (u*a+v*d) = -(u-v)^2 * (b*c) := by
  unfold delta
  linear_combination -(u-v)^2 * hd + (4-(a+d)^2) * hu
lemma traceRealize (x y z : ℂ) : ∃ A B : Mat ℂ, Data A B x y z ∧ (delta x y z = 0 → A*B=B*A) := by
  by_cases h : delta x y z = 0
  · obtain ⟨u,v,hs,hp⟩ := roots2 x
    by_cases huv : u = v
    · subst v
      have hz : (z-u*y)^2 = 0 := by
        unfold delta at h
        rw [← hs] at h
        linear_combination h + (y^2-4)*hp
      obtain ⟨a,d,hy,had⟩ := roots2 y
      refine ⟨m u 0 0 u, m a 0 0 d, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [Matrix.det_fin_two] using hp
      · simpa [Matrix.det_fin_two] using had
      · simpa [tr2] using hs
      · simpa [tr2] using hy
      · have hz' : z - u*y = 0 := sq_eq_zero_iff.mp hz
        simp [tr2,mul2]
        linear_combination -hz' + u*hy
      · intro _
        apply ext2 <;> simp [mul2] <;> ring
    · let a := (z-v*y)/(u-v)
      let d := y-a
      have hyd : a+d=y := by dsimp [d]; ring
      have hzd : u*a+v*d=z := by dsimp [d,a]; field_simp; ring
      have had : a*d=1 := by
        have H := delta_diag u v a 1 (a*d-1) d hp (by ring)
        rw [hs, hyd, hzd, h] at H
        have hz := (mul_eq_zero.mp H.symm).resolve_left (by simp [huv, sub_eq_zero])
        exact sub_eq_zero.mp (by simpa using hz)
      exact ⟨m u 0 0 v,m a 0 0 d,⟨by simpa [Matrix.det_fin_two] using hp,
        by simpa [Matrix.det_fin_two] using had,by simpa [tr2] using hs,
        by simpa [tr2] using hyd,by simpa [tr2,mul2] using hzd⟩,
        fun _ => ext2 (by simp [mul2,mul_comm]) (by simp [mul2]) (by simp [mul2]) (by simp [mul2,mul_comm])⟩
  · obtain ⟨r,s,hy,hp⟩ := roots2 y
    refine ⟨m 0 (-1) 1 x, m r (z-x*s) 0 s, ⟨?_, ?_, ?_, ?_, ?_⟩, fun hh => (h hh).elim⟩
    · simp [Matrix.det_fin_two]
    · simpa [Matrix.det_fin_two] using hp
    · simp [tr2]
    · simpa [tr2] using hy
    · simp [tr2,mul2]

def scalar (A : Mat ℂ) : Prop := A = m (A 0 0) 0 0 (A 0 0)
lemma scalarDet {A : Mat ℂ} (h : scalar A) : A.det = A 0 0 * A 0 0 :=
  (congrArg Matrix.det h).trans (by simp [Matrix.det_fin_two])
lemma scalarTr {A : Mat ℂ} (h : scalar A) : trace A = A 0 0 + A 0 0 :=
  (congrArg Matrix.trace h).trans (by simp [tr2])
lemma scalarProd {A B : Mat ℂ} (h : scalar A) : trace (A*B) = A 0 0 * trace B :=
  (congrArg (fun M => trace (M*B)) h).trans (by simp [tr2,mul2,mul_add])
lemma nonScalarDistinct {A : Mat ℂ} {x : ℂ} (hd : A.det=1) (ht : trace A=x) (hx : x^2 ≠ 4) : ¬scalar A := by
  intro h
  apply hx
  rw [← ht,scalarTr h]
  linear_combination 4 * ((scalarDet h).symm.trans hd)
lemma signMem (R : Subring ℂ) {s : ℂ} (hs : s*s=1) : s ∈ R := by
  have hz : (s-1)*(s+1)=0 := by linear_combination hs
  rcases mul_eq_zero.mp hz with H|H
  · rw [sub_eq_zero.mp H]
    exact R.one_mem
  · have hh : s = -1 := by linear_combination H
    rw [hh]
    exact R.neg_mem R.one_mem
lemma scalarLift (R : Subring ℂ) {A : Mat ℂ} (h : scalar A) (hd : A.det=1) : ∃ C : Mat R, lift R C = A := by
  let s : R := ⟨A 0 0,signMem R ((scalarDet h).symm.trans hd)⟩
  refine ⟨m s 0 0 s, ?_⟩
  rw [liftM]
  exact h.symm
lemma companion (A : Mat ℂ) (h : A.det = 1) (hn : ¬scalar A) :
    Rel (m 0 (-1) 1 (trace A)) (m 0 (-1) 1 (trace A)) A A := by
  obtain ⟨a,b,c,d,rfl⟩ := matRep A
  simp only [Matrix.det_fin_two, m00,m01,m10,m11] at h
  simp only [tr2,m00,m11]
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · subst c; subst b
      have hd : d ≠ a := by
        intro H
        subst d
        exact hn rfl
      simp at h
      apply relRaw (S := m 1 a 1 d) (by simpa [Matrix.det_fin_two] using sub_ne_zero.mpr hd) <;>
        (apply ext2 <;> simp [mul2] <;> first | (ring <;> done) | linear_combination h)
    · apply relRaw (S := m 0 b 1 d) (by simpa [Matrix.det_fin_two] using hb) <;>
        (apply ext2 <;> simp [mul2] <;> first | (ring <;> done) | linear_combination h)
  · apply relRaw (S := m 1 a 0 c) (by simpa [Matrix.det_fin_two] using hc) <;>
        (apply ext2 <;> simp [mul2] <;> first | (ring <;> done) | linear_combination h)
lemma normFirst {A B X : Mat ℂ} (ha : A.det=1) (hx : X.det=1)
    (ht : trace A = trace X) (hna : ¬scalar A) (hnx : ¬scalar X) : ∃ Y, Rel A B X Y := by
  have H := companion A ha hna
  rw [ht] at H
  obtain ⟨P,hP,_⟩ := relTrans (relSymm H) (companion X hx hnx)
  exact ⟨val P * B * val P⁻¹,P,hP,by rw [mul_assoc,invL,mul_one]⟩
lemma diagMatch (u v a d b c f g : ℂ) (h : b*c=f*g) (hb : b=0 ↔ f=0) (hc : c=0 ↔ g=0) :
    Rel (m u 0 0 v) (m a b c d) (m u 0 0 v) (m a f g d) := by
  by_cases hbn : b=0
  · have hf := hb.mp hbn
    by_cases hcn : c=0
    · have hg := hc.mp hcn
      subst b; subst c; subst f; subst g
      exact relId _ _
    · have hg : g ≠ 0 := mt hc.mpr hcn
      subst b; subst f
      apply relRaw (S := m c 0 0 g) (by simpa [Matrix.det_fin_two] using mul_ne_zero hcn hg)
      all_goals apply ext2 <;> simp [mul2,mul_comm]
  · have hf : f ≠ 0 := mt hb.mpr hbn
    apply relRaw (S := m f 0 0 b) (by simpa [Matrix.det_fin_two] using mul_ne_zero hf hbn)
    · apply ext2 <;> simp [mul2,mul_comm]
    · apply ext2 <;> simp [mul2] <;> first | (ring <;> done) | linear_combination h
lemma jordanMatch (s a b c d e f g : ℂ) (hc : c ≠ 0)
    (ht : a+d=e+g) (hd : a*d-b*c=e*g-f*c) :
    Rel (m s 1 0 s) (m a b c d) (m s 1 0 s) (m e f c g) := by
  let r := (e-a)/c
  have hr : r*c=e-a := div_mul_cancel₀ _ hc
  apply relRaw (S := m 1 r 0 1) (by simp [Matrix.det_fin_two])
  · apply ext2 <;> simp [mul2]; ring
  · apply ext2 <;> simp [mul2]
    · linear_combination hr
    · apply mul_left_cancel₀ hc
      linear_combination -hd + (d-e)*hr + e*ht
    · linear_combination -hr + ht

lemma perturbDiag {R : Subring ℂ} (hf : Frac R) {C D : Mat R} {u v a b c d : ℂ}
    (h : Rel (m u 0 0 v) (m a 0 0 d) (lift R C) (lift R D)) (hbc : b*c=0) :
    Des R (m u 0 0 v) (m a b c d) := by
  obtain ⟨P,hA,hB⟩ := h
  let N := m (0 : ℂ) b c 0
  obtain ⟨q,hq,M,hM⟩ := clearMat hf (val P * N * val P⁻¹)
  have H : Rel (m u 0 0 v) (m a b c d) (m u 0 0 v) (m a (q*b) (q*c) d) := by
    apply diagMatch
    · rw [mul_mul_mul_comm,hbc,mul_zero]
    · simp [hq]
    · simp [hq]
  have hmat : m a (q*b) (q*c) d = m a 0 0 d + q • N := by
    apply ext2 <;> simp [N]
  refine ⟨C,D+M,relTrans H ⟨P,hA,?_⟩⟩
  rw [hmat,map_add,hM,mul_add,add_mul,hB,mul_smul_comm,smul_mul_assoc,mul_assoc (val P * N),invL,mul_one]

lemma distinctDes {R : Subring ℂ} (hf : Frac R) {A B : Mat ℂ} {C D : Mat R} {x y z : ℂ}
    (h : Data A B x y z) (h' : Data (lift R C) (lift R D) x y z) (hx : x^2 ≠ 4)
    (hcomm : delta x y z=0 → lift R C * lift R D = lift R D * lift R C) : Des R A B := by
  obtain ⟨u,v,hu,hp⟩ := roots2 x
  let X := m u 0 0 v
  have hd : X.det=1 := by simpa [X,Matrix.det_fin_two] using hp
  have ht : trace X=x := by simpa [X,tr2] using hu
  have hn := nonScalarDistinct hd ht hx
  have huv : u ≠ v := by
    intro H
    subst v
    exact hn rfl
  obtain ⟨Y,hY⟩ := normFirst (B := B) h.1 hd (h.2.2.1.trans ht.symm) (nonScalarDistinct h.1 h.2.2.1 hx) hn
  obtain ⟨Z,hZ⟩ := normFirst (B := lift R D) h'.1 hd (h'.2.2.1.trans ht.symm) (nonScalarDistinct h'.1 h'.2.2.1 hx) hn
  obtain ⟨a,b,c,d,rfl⟩ := matRep Y
  obtain ⟨e,f,g,k,rfl⟩ := matRep Z
  obtain ⟨_,hB,_,hy,hz⟩ := dataRel hY h
  obtain ⟨_,hD,_,hy',hz'⟩ := dataRel hZ h'
  simp [tr2,mul2,X] at hy hz hy' hz'
  simp [Matrix.det_fin_two] at hB hD
  have hae : a=e := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr huv)
    linear_combination hz - hz' - v*(hy-hy')
  subst e
  have hdk : d=k := by linear_combination hy-hy'
  subst k
  have hbc : b*c=f*g := by linear_combination hD-hB
  have H := delta_diag u v a b c d hp hB
  rw [hu,hy,hz] at H
  apply desTrans hY
  by_cases hdz : delta x y z = 0
  · have hbc0 := (mul_eq_zero.mp (H.symm.trans hdz)).resolve_left (by simp [huv,sub_eq_zero])
    have hXZ := commRel hZ (hcomm hdz)
    have hf0 : f=0 := by
      apply (mul_eq_zero.mp (show (u-v)*f=0 by
        have := congrArg (fun M : Mat ℂ => M 0 1) hXZ
        simp [X,mul2] at this
        linear_combination this)).resolve_left (sub_ne_zero.mpr huv)
    have hg0 : g=0 := by
      apply (mul_eq_zero.mp (show (u-v)*g=0 by
        have := congrArg (fun M : Mat ℂ => M 1 0) hXZ
        simp [X,mul2] at this
        linear_combination -this)).resolve_left (sub_ne_zero.mpr huv)
    subst f; subst g
    exact perturbDiag hf (relSymm hZ) hbc0
  · have hbc0 : b*c ≠ 0 := by intro he; apply hdz; simp [H,he]
    have hfg0 : f*g ≠ 0 := hbc ▸ hbc0
    refine ⟨C,D,relTrans (diagMatch u v a d b c f g hbc ?_ ?_) (relSymm hZ)⟩
    · exact iff_of_false (fun hb => hbc0 (by simp [hb])) (fun he => hfg0 (by simp [he]))
    · exact iff_of_false (fun hc => hbc0 (by simp [hc])) (fun hg => hfg0 (by simp [hg]))

lemma jordanDes {R : Subring ℂ} (hf : Frac R) {A B : Mat ℂ} {C D : Mat R} {x y z : ℂ}
    (h : Data A B x y z) (h' : Data (lift R C) (lift R D) x y z)
    (hx : x^2=4) (hy : y^2=4) (hn : ¬scalar A) : Des R A B := by
  let s := x / 2
  have hs : s*s=1 := by dsimp [s]; linear_combination hx / 4
  let X := m s 1 0 s
  have hd : X.det=1 := by simpa [X,Matrix.det_fin_two] using hs
  have ht : trace X=x := by simp [X,tr2,s]
  have hnx : ¬scalar X := by
    intro hsc
    have H := congrArg (fun M : Mat ℂ => M 0 1) hsc
    simp [X] at H
  obtain ⟨Y,hY⟩ := normFirst (B := B) h.1 hd (h.2.2.1.trans ht.symm) hn hnx
  obtain ⟨a,b,c,d,rfl⟩ := matRep Y
  obtain ⟨_,hB,_,hyB,hzB⟩ := dataRel hY h
  simp [tr2,mul2,X] at hyB hzB
  simp [Matrix.det_fin_two] at hB
  apply desTrans hY
  by_cases hc : c=0
  · subst c
    have had : a=d := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [← hyB] at hy
      linear_combination hy - 4*hB
    subst d
    have ha : a*a=1 := by simpa using hB
    obtain ⟨p,q,hq,hp⟩ := hf b
    have hq' : (q : ℂ) ≠ 0 := fun H => hq (Subtype.ext H)
    have hp' : b * (q : ℂ) = (p : ℂ) := (eq_div_iff hq').mp hp
    let sr : R := ⟨s,signMem R hs⟩
    let ar : R := ⟨a,signMem R ha⟩
    refine ⟨m sr q 0 sr,m ar p 0 ar,?_⟩
    rw [liftM,liftM]
    change Rel (m s 1 0 s) (m a b 0 a) (m s (q:ℂ) 0 s) (m a (p:ℂ) 0 a)
    apply relRaw (S := m (q:ℂ) 0 0 1) (by simpa [Matrix.det_fin_two] using hq')
    · apply ext2 <;> simp [mul2,mul_comm]
    · apply ext2 <;> simp [mul2,mul_comm,hp']
  · have hnC : ¬scalar (lift R C) := by
      intro hsc
      have H := scalarTr hsc
      rw [h'.2.2.1] at H
      have H' : (lift R C) 0 0 = s := by dsimp [s]; linear_combination -H/2
      have H'' := scalarProd (B := lift R D) hsc
      rw [h'.2.2.2.2,h'.2.2.2.1,H'] at H''
      apply hc
      linear_combination hzB + H'' - s*hyB
    obtain ⟨Z,hZ⟩ := normFirst (B := lift R D) h'.1 hd (h'.2.2.1.trans ht.symm) hnC hnx
    obtain ⟨e,f,g,k,rfl⟩ := matRep Z
    obtain ⟨_,hD,_,hyD,hzD⟩ := dataRel hZ h'
    simp [tr2,mul2,X] at hyD hzD
    simp [Matrix.det_fin_two] at hD
    have hcg : c=g := by linear_combination hzB-hzD - s*(hyB-hyD)
    subst g
    exact ⟨C,D,relTrans (jordanMatch s a b c d e f k hc (hyB.trans hyD.symm) (hB.trans hD.symm)) (relSymm hZ)⟩

lemma pairDes {R : Subring ℂ} (hf : Frac R) {A B : Mat ℂ} {C D : Mat R} {x y z : ℂ}
    (h : Data A B x y z) (h' : Data (lift R C) (lift R D) x y z)
    (hc : delta x y z=0 → lift R C * lift R D = lift R D * lift R C) : Des R A B := by
  by_cases hx : x^2=4
  · by_cases hy : y^2=4
    · by_cases ha : scalar A
      · by_cases hb : scalar B
        · obtain ⟨E,hE⟩ := scalarLift R ha h.1
          obtain ⟨F,hF⟩ := scalarLift R hb h.2.1
          exact ⟨E,F,by rw [hE,hF]; exact relId _ _⟩
        · exact desSwap (jordanDes hf (dataSwap h) (dataSwap h') hy hx hb)
      · exact jordanDes hf h h' hx hy ha
    · exact desSwap (distinctDes hf (dataSwap h) (dataSwap h') hy (fun hh => (hc ((deltaSwap x y z).symm.trans hh)).symm))
  · exact distinctDes hf h h' hx hc

def Test (R : Subring ℂ) : Prop := ∀ x y z : R, ∃ C D : Mat R,
  C.det=1 ∧ D.det=1 ∧ trace C=x ∧ trace D=y ∧ trace (C*D)=z ∧
  (delta (x:ℂ) (y:ℂ) (z:ℂ)=0 → C*D=D*C)
lemma necessaryTest {R : Subring ℂ} (h : HasSimultaneousDescent R) : Test R := by
  intro x y z
  obtain ⟨A,B,hAB,hcomm⟩ := traceRealize (x:ℂ) (y:ℂ) (z:ℂ)
  obtain ⟨ha,hb,hx,hy,hz⟩ := hAB
  obtain ⟨C,D,hCD⟩ := (desIff R).mp h A B ha hb (hx ▸ x.2) (hy ▸ y.2) (hz ▸ z.2)
  obtain ⟨hC,hD,hX,hY,hZ⟩ := dataRel hCD (show Data A B (x:ℂ) (y:ℂ) (z:ℂ) from ⟨ha,hb,hx,hy,hz⟩)
  refine ⟨C,D,?_,?_,?_,?_,?_,?_⟩
  · apply Subtype.ext
    change (C.det : ℂ) = 1
    simpa only [detLift] using hC
  · apply Subtype.ext
    change (D.det : ℂ) = 1
    simpa only [detLift] using hD
  · exact Subtype.ext ((trLift C).symm.trans hX)
  · exact Subtype.ext ((trLift D).symm.trans hY)
  · apply Subtype.ext
    rw [← trLift, map_mul]
    exact hZ
  · intro hh
    apply liftInj
    simpa only [map_mul] using commRel hCD (hcomm hh)
lemma sufficient {R : Subring ℂ} (hf : Frac R) (ht : Test R) : HasSimultaneousDescent R := by
  apply (desIff R).mpr
  intro A B ha hb hx hy hz
  let x : R := ⟨trace A,hx⟩
  let y : R := ⟨trace B,hy⟩
  let z : R := ⟨trace (A*B),hz⟩
  obtain ⟨C,D,hC,hD,hX,hY,hZ,hcomm⟩ := ht x y z
  have H : Data (lift R C) (lift R D) (x:ℂ) (y:ℂ) (z:ℂ) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [detLift,hC]; rfl
    · rw [detLift,hD]; rfl
    · rw [trLift,hX]
    · rw [trLift,hY]
    · rw [← map_mul,trLift,hZ]
  exact pairDes hf (show Data A B (x:ℂ) (y:ℂ) (z:ℂ) from ⟨ha,hb,rfl,rfl,rfl⟩) H
    (fun h => by simpa only [map_mul] using congrArg (lift R) (hcomm h))
lemma deltaCast {R : Subring ℂ} (x y z : R) :
    delta (x:ℂ) (y:ℂ) (z:ℂ)=0 ↔ x^2+y^2+z^2-x*y*z=4 := by
  unfold delta
  rw [sub_eq_zero]
  have he : R.subtype (x^2+y^2+z^2-x*y*z) = (x:ℂ)^2+(y:ℂ)^2+(z:ℂ)^2-(x:ℂ)*(y:ℂ)*(z:ℂ) := by simp
  have h4 : R.subtype (4:R) = (4:ℂ) := map_natCast R.subtype 4
  rw [← he, ← h4]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg R.subtype h⟩
lemma commEq {K : Type} [CommRing K] (x y a b c d e f : K) :
    m a b c (x-a) * m d e f (y-d) = m d e f (y-d) * m a b c (x-a) ↔
    b*f=c*e ∧ (2*a-x)*e=(2*d-y)*b ∧ (2*a-x)*f=(2*d-y)*c := by
  constructor
  · intro H
    have h₀ := congrArg (fun M : Mat K => M 0 0) H
    have h₁ := congrArg (fun M : Mat K => M 0 1) H
    have h₂ := congrArg (fun M : Mat K => M 1 0) H
    simp [mul2] at h₀ h₁ h₂
    exact ⟨by linear_combination h₀,by linear_combination h₁,by linear_combination -h₂⟩
  · rintro ⟨h₀,h₁,h₂⟩
    apply ext2 <;> simp [mul2]
    · linear_combination h₀
    · linear_combination h₁
    · linear_combination -h₂
    · linear_combination -h₀
lemma testEquiv (R : Subring ℂ) : Test R ↔
    (∀ x y z : R, ∃ a b c d e f : R,
          a * (x - a) - b * c = 1 ∧
          d * (y - d) - e * f = 1 ∧
          a * d + b * f + c * e + (x - a) * (y - d) = z ∧
          (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z = 4 →
            b * f = c * e ∧
            (2 * a - x) * e = (2 * d - y) * b ∧
            (2 * a - x) * f = (2 * d - y) * c)) := by
  constructor
  · intro h x y z
    obtain ⟨C,D,hdC,hdD,hx,hy,hz,hcomm⟩ := h x y z
    obtain ⟨a,b,c,u,rfl⟩ := matRep C
    obtain ⟨d,e,f,v,rfl⟩ := matRep D
    simp [tr2] at hx hy
    have hu : u=x-a := by linear_combination hx
    have hv : v=y-d := by linear_combination hy
    subst u; subst v
    refine ⟨a,b,c,d,e,f,?_,?_,?_,?_⟩
    · simpa [Matrix.det_fin_two] using hdC
    · simpa [Matrix.det_fin_two] using hdD
    · simpa only [tr2,mul2,m00,m01,m10,m11,add_assoc] using hz
    · exact fun hh => (commEq x y a b c d e f).mp (hcomm ((deltaCast x y z).mpr hh))
  · intro h x y z
    obtain ⟨a,b,c,d,e,f,hA,hB,hZ,hcomm⟩ := h x y z
    refine ⟨m a b c (x-a),m d e f (y-d),?_,?_,?_,?_,?_,?_⟩
    · simpa [Matrix.det_fin_two] using hA
    · simpa [Matrix.det_fin_two] using hB
    · simp [tr2]
    · simp [tr2]
    · simpa only [tr2,mul2,m00,m01,m10,m11,add_assoc] using hZ
    · exact fun hh => (commEq x y a b c d e f).mpr (hcomm ((deltaCast x y z).mp hh))

end OMA.S_mo_253356

open OMA.S_mo_253356

theorem OMA.solution : type_of% @OMA.S_mo_253356.main := by
  intro R
  constructor
  · exact fun h => ⟨necessaryFrac h, (testEquiv R).mp (necessaryTest h)⟩
  · exact fun h => sufficient h.1 ((testEquiv R).mpr h.2)
