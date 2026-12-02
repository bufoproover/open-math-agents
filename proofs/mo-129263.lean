import OMAStatements.S_mo_129263

namespace Shadow
open Finset Real OMA.S_mo_129263

def spin (b : Bool) : ℝ := if b then 1 else -1
def w (h : ℝ) (b : Bool) := 1 + h * spin b
def W {D : Type*} [Fintype D] (h : ℝ) (p : D → Bool) := ∏ v, w h (p v)
def M {D : Type*} [Fintype D] (p : D → Bool) := ∑ v, spin (p v)
lemma wpos {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (b : Bool) : 0 ≤ w h b := by cases b <;> simp [w,spin] <;> linarith
lemma Wpos {D : Type*} [Fintype D] {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (p : D → Bool) : 0 ≤ W h p := prod_nonneg fun _ _ => wpos hh h1 _
lemma pp (a b : Bool) : 0 ≤ 1 + spin a * spin b := by cases a <;> cases b <;> norm_num [spin]

section
variable {D I : Type*} [Fintype D] [DecidableEq D] [DecidableEq I]
def corr (h : ℝ) (s : Finset I) (f g : I → D) :=
  ∑ p : D → Bool, ∑ q : D → Bool, W h p * W h q * ∏ i ∈ s, (1 + spin (p (f i)) * spin (q (g i)))
lemma moment (h : ℝ) (hh : 0 ≤ h) (m : ℕ) : 0 ≤ ∑ b : Bool, w h b * spin b ^ m := by
  rcases Nat.even_or_odd m with he | ho
  · simp [w,spin,he.neg_one_pow]; linarith
  · simp [w,spin,ho.neg_one_pow]; linarith
lemma char_nonneg (h : ℝ) (hh : 0 ≤ h) (s : Finset I) (f : I → D) : 0 ≤ ∑ p : D → Bool, W h p * ∏ i ∈ s, spin (p (f i)) := by
  have hx (p : D → Bool) : (∏ i ∈ s, spin (p (f i))) = ∏ v, spin (p v) ^ (s.filter fun i => f i = v).card := by
    simpa using (Finset.prod_fiberwise' s f (fun v => spin (p v))).symm
  simp_rw [hx,W, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v b => w h b * spin b ^ (s.filter fun i => f i = v).card)]
  exact prod_nonneg fun _ _ => moment _ hh _
lemma expandCorr (h : ℝ) (s : Finset I) (f g : I → D) : corr h s f g =
  ∑ t ∈ s.powerset, (∑ p : D → Bool, W h p * ∏ i ∈ t, spin (p (f i))) * (∑ q : D → Bool, W h q * ∏ i ∈ t, spin (q (g i))) := by
  unfold corr
  conv_lhs => tactic => simp_rw [prod_one_add, mul_sum, prod_mul_distrib]
  simp_rw [sum_comm (s := (univ : Finset (D → Bool))) (t := s.powerset)]
  apply sum_congr rfl; intro t ht; rw [sum_mul]; apply sum_congr rfl; intro p hp; rw [mul_sum]; apply sum_congr rfl; intro q hq; ring
lemma monoCorr (h : ℝ) (hh : 0 ≤ h) {s t : Finset I} (hst : s ⊆ t) (f g : I → D) : corr h s f g ≤ corr h t f g := by
  rw [expandCorr, expandCorr]
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hst) fun u _ _ => mul_nonneg (char_nonneg _ hh _ _) (char_nonneg _ hh _ _)
def pin (h : ℝ) (A : Finset D) (p : D → Bool) := if ∀ v ∈ A, p v = true then W h p else 0
lemma sumPin (h : ℝ) (A : Finset D) : ∑ p : D → Bool, pin h A p = (1+h)^A.card * 2^(Fintype.card D-A.card) := by
  classical
  let F := fun (v : D) (b : Bool) => if v ∈ A ∧ b = false then (0:ℝ) else w h b
  have H (p : D → Bool) : pin h A p = ∏ v, F v (p v) := by
    unfold pin
    split_ifs with hp
    · apply prod_congr rfl; intro v _; by_cases hv : v ∈ A <;> simp_all [F]
    · push_neg at hp
      obtain ⟨v,hv,hp⟩ := hp
      symm; apply prod_eq_zero (mem_univ v); cases he : p v <;> simp_all [F]
  simp_rw [H]; rw [← Fintype.prod_sum F]
  have HF (v : D) : ∑ b : Bool, F v b = if v ∈ A then 1+h else 2 := by by_cases hv : v ∈ A <;> simp [F,hv,w,spin] <;> ring
  simp_rw [HF]; rw [← prod_sdiff (subset_univ A)]
  have e1 : (∏ v ∈ A, if v ∈ A then 1+h else 2) = (1+h)^A.card := by apply (prod_congr rfl fun i hi => if_pos hi).trans; simp
  have e2 : (∏ v ∈ univ \ A, if v ∈ A then 1+h else 2) = 2^(Fintype.card D-A.card) := by
    apply (prod_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2).trans; simp [card_sdiff_of_subset]
  rw [e1,e2,mul_comm]
lemma denseLower (s : Finset I) (f g : I → D) (H : (s.image f).card + (s.image g).card ≤ s.card) (h : ℝ) (hh : 0 ≤ h) (h1 : h ≤ 1) :
  (2:ℝ)^(Fintype.card D + Fintype.card D) * (1+h)^s.card ≤ corr h s f g := by
  let A := s.image f
  let B := s.image g
  let m := s.card - (A.card + B.card)
  have e : s.card = A.card + B.card + m := by dsimp [A,B,m]; omega
  have e' : Fintype.card D + Fintype.card D + m = (Fintype.card D - A.card) + (Fintype.card D - B.card) + s.card := by have := A.card_le_univ; have := B.card_le_univ; omega
  calc _ ≤ 2^(Fintype.card D + Fintype.card D + m) * ((1+h)^A.card * (1+h)^B.card) := by
          rw [e]; simp only [pow_add]
          have hm : (1+h)^m ≤ 2^m := pow_le_pow_left₀ (by linarith) (by linarith) _
          have hc : 0 ≤ ((2:ℝ)^(Fintype.card D)*2^(Fintype.card D)) * ((1+h)^A.card * (1+h)^B.card) := by positivity
          nlinarith only [mul_le_mul_of_nonneg_left hm hc]
       _ = (∑ p, pin h A p) * (∑ q, pin h B q) * 2^s.card := by rw [sumPin,sumPin,e']; simp only [pow_add]; ring
       _ ≤ _ := by
          unfold corr; rw [sum_mul, sum_mul]; apply sum_le_sum; intro p _; rw [mul_sum,sum_mul]; apply sum_le_sum; intro q _
          have hn := mul_nonneg (mul_nonneg (Wpos hh h1 p) (Wpos hh h1 q)) (prod_nonneg (s := s) fun i _ => pp (p (f i)) (q (g i)))
          unfold pin; split_ifs with hp hq hq
          · have he : ∀ i ∈ s, 1 + spin (p (f i)) * spin (q (g i)) = 2 := by intro i hi; rw [hp _ (mem_image_of_mem _ hi), hq _ (mem_image_of_mem _ hi)]; norm_num [spin]
            rw [prod_congr rfl he]; simp
          all_goals simpa using hn
end

lemma coshGaussian (t : ℝ) : cosh t ≤ exp (t^2/2) := by
  wlog ht : 0 ≤ t generalizing t
  · simpa using this (-t) (by linarith)
  have d1 (x : ℝ) : HasDerivAt (fun x : ℝ => x * cosh x - sinh x) (x * sinh x) x := by
    have hd := ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
    simp only [id_eq,one_mul,add_sub_cancel_left] at hd; exact_mod_cast hd
  have hm : MonotoneOn (fun x : ℝ => x * cosh x - sinh x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (d1 x).continuousAt.continuousWithinAt) (fun x _ => (d1 x).differentiableAt.differentiableWithinAt)
    intro x hx; rw [(d1 x).deriv]; exact mul_nonneg (interior_subset hx) (sinh_nonneg_iff.mpr (interior_subset hx))
  have d2 (x : ℝ) : HasDerivAt (fun x : ℝ => x^2/2 - log (cosh x)) (x - sinh x / cosh x) x := by
    have hd := (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_cosh x).log (cosh_pos x).ne')); norm_num at hd; exact_mod_cast hd
  have hzero : (0:ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
  have hm' : MonotoneOn (fun x : ℝ => x^2/2 - log (cosh x)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (d2 x).continuousAt.continuousWithinAt) (fun x _ => (d2 x).differentiableAt.differentiableWithinAt)
    intro x hx
    have h1 := hm hzero (interior_subset hx) (show 0 ≤ x from interior_subset hx)
    simp at h1; rw [(d2 x).deriv, sub_nonneg, div_le_iff₀ (cosh_pos x)]; linarith
  have hh := hm' hzero (Set.mem_Ici.mpr ht) ht
  simp at hh; exact (log_le_iff_le_exp (cosh_pos t)).mp (by linarith)
lemma mgf {n : ℕ} (t : ℝ) : ∑ p : Fin n → Bool, exp (t * M p) ≤ 2^n * exp (n * t^2/2) := by
  simp_rw [M, mul_sum, Real.exp_sum]; rw [← Fintype.prod_sum (fun (_ : Fin n) b => exp (t * spin b))]
  have hh : exp t + exp (-t) = 2 * cosh t := by rw [Real.cosh_eq]; ring
  simp only [Fintype.sum_bool, spin, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg, hh, prod_const, card_univ,Fintype.card_fin, mul_pow]
  gcongr
  calc _ ≤ exp (t^2/2) ^ n := pow_le_pow_left₀ (cosh_pos t).le (coshGaussian t) _
       _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
lemma rowBound {n : ℕ} (hn : 0 < (n:ℝ)) (h d : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1/2) :
  ∑ p : Fin n → Bool, W h p * exp ((1-d)/(2*n) * (M p)^2) ≤ (n+1)*2^n*exp (n*h^2/d) := by
  classical
  let u := fun (j : Fin (n+1)) => (2*(j:ℝ)-n)/n
  let F := fun (j : Fin (n+1)) (p : Fin n → Bool) => exp ((h + u j) * M p - n*(u j)^2/2 - d*n*(u j)^2/2)
  have hw (p : Fin n → Bool) : W h p ≤ exp (h * M p) := by
    simp_rw [M, mul_sum, Real.exp_sum]; apply prod_le_prod
    · intro v _; exact wpos h0 h1 _
    · intro v _; exact (add_comm _ _).trans_le (Real.add_one_le_exp _)
  have main (p : Fin n → Bool) : W h p * exp ((1-d)/(2*n) * (M p)^2) ≤ ∑ j, F j p := by
    let A := univ.filter fun i => p i = true
    let j : Fin (n+1) := ⟨A.card, by have := A.card_le_univ; simpa using Nat.lt_succ_of_le this⟩
    have hs : M p = 2*A.card - n := by
      have ht (i : Fin n) : spin (p i) = (if p i = true then (2:ℝ) else 0) - 1 := by cases p i <;> norm_num [spin]
      simp [M,ht,sum_sub_distrib,Finset.sum_ite,A,mul_comm]
    have hu : M p = n * u j := by dsimp [u,j]; rw [hs]; field_simp
    apply le_trans (mul_le_mul_of_nonneg_right (hw p) (exp_pos _).le)
    apply le_trans _ (single_le_sum (f := fun j => F j p) (fun _ _ => (exp_pos _).le) (mem_univ j))
    dsimp only [F]; rw [← exp_add,hu]; apply le_of_eq; congr 1; field_simp; ring
  calc _ ≤ ∑ p, ∑ j, F j p := sum_le_sum fun p _ => main p
       _ = ∑ j, ∑ p, F j p := sum_comm
       _ ≤ ∑ _j : Fin (n+1), 2^n * exp (n*h^2/d) := by
         apply sum_le_sum; intro j _
         let z := fun (u : ℝ) => -n*u^2/2 - d*n*u^2/2
         have hf (p : Fin n → Bool) : F j p = exp ((h+u j)*M p) * exp (z (u j)) := by rw [← exp_add]; unfold F z; congr 1; ring
         simp_rw [hf, ← sum_mul]
         apply (mul_le_mul_of_nonneg_right (mgf (n:=n) _) (exp_pos _).le).trans
         rw [mul_assoc, ← exp_add]; apply mul_le_mul_of_nonneg_left _ (by positivity); apply exp_le_exp.mpr
         dsimp [z]; apply (le_div_iff₀ hd).mpr
         nlinarith [mul_nonneg hn.le (sq_nonneg (d*u j - h)),mul_nonneg (mul_nonneg hn.le (show 0 ≤ 1-d by linarith)) (sq_nonneg h)]
       _ = _ := by simp; ring

abbrev P (n : ℕ) := Fin 3 → Fin n
abbrev V (n : ℕ) := Fin n × Fin n
def face {n : ℕ} (j : Fin 3) (y : P n) : V n := (y 0, y j)
def score {n : ℕ} (p q : V n → Bool) (y : P n) := 1 + spin (p (face 1 y)) * spin (q (face 2 y))
def triple {n : ℕ} : P n ≃ Fin n × Fin n × Fin n where
  toFun y := (y 0,y 1,y 2)
  invFun a := ![a.1,a.2.1,a.2.2]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv a := rfl
abbrev row {n : ℕ} (p : V n → Bool) (i : Fin n) (j : Fin n) := p (i,j)
lemma sumScore {n : ℕ} (p q : V n → Bool) : ∑ y, score p q y = (n:ℝ)^3 + ∑ i, M (row p i)*M (row q i) := by
  rw [← Equiv.sum_comp triple.symm,Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  change ∑ i, ∑ j, ∑ k, (1 + spin (p (i,j)) * spin (q (i,k))) = _
  simp_rw [sum_add_distrib, ← mul_sum, ← sum_mul]; simp [M,row]; ring
lemma tangent {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1/2) (x : ℝ) : 1+x ≤ exp ((1-d)*x + 2*d^2) := by
  have h : 0 < 1-d := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  have h2 : (1-d)⁻¹ - 1 ≤ d + 2*d^2 := by rw [inv_eq_one_div]; apply (sub_le_iff_le_add).mpr; apply (div_le_iff₀ h).mpr; nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr h1)]
  have H := Real.add_one_le_exp ((1-d)*(1+x)-1)
  calc 1+x = (1-d)⁻¹ * (((1-d)*(1+x)-1)+1) := by field_simp; ring
       _ ≤ (1-d)⁻¹ * exp ((1-d)*(1+x)-1) := by gcongr
       _ = exp (log (1-d)⁻¹ + ((1-d)*(1+x)-1)) := by rw [exp_add,exp_log (inv_pos.mpr h)]
       _ ≤ _ := by apply exp_le_exp.mpr; linarith

def Q {n : ℕ} (a : ℝ) (p : V n → Bool) := ∑ i, a * M (row p i)^2
lemma scorePower {n : ℕ} (hn : 0 < (n:ℝ)) (p q : V n → Bool) {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1/2) :
  (∑ y, score p q y)^(n*n) ≤ ((n:ℝ)^3)^(n*n) * (exp (2*d^2*(n*n)) * (exp (Q ((1-d)/(2*n)) p) * exp (Q ((1-d)/(2*n)) q))) := by
  let a := ∑ i, M (row p i)*M (row q i)
  have ha : 0 ≤ ∑ y, score p q y := sum_nonneg fun y _ => pp _ _
  have hs : ∑ y, score p q y ≤ (n:ℝ)^3 * exp ((1-d)*(a/n^3) + 2*d^2) := by
    rw [sumScore]; change (n:ℝ)^3+a ≤ _; rw [show (n:ℝ)^3+a = n^3*(1+a/n^3) by field_simp]
    exact mul_le_mul_of_nonneg_left (tangent h0 h1 _) (pow_nonneg hn.le 3)
  have H := pow_le_pow_left₀ ha hs (n*n)
  rw [mul_pow, ← exp_nat_mul,Nat.cast_mul] at H
  apply H.trans; apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← exp_add, ← exp_add, exp_le_exp]
  have e : (n:ℝ)*n*((1-d)*(a/n^3) + 2*d^2) = 2*d^2*(n*n) + (1-d)/n*a := by field_simp; ring
  rw [e,add_le_add_iff_left]; unfold Q; dsimp [a]; rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum; intro i _
  have he := mul_nonneg (show 0 ≤ 1-d by linarith) (sq_nonneg (M (row p i)-M (row q i)))
  field_simp; nlinarith
lemma byRow {n : ℕ} (h a : ℝ) : ∑ p : V n → Bool, W h p * exp (Q a p) = (∑ r : Fin n → Bool, W h r * exp (a * M r ^ 2)) ^ n := by
  rw [← Equiv.sum_comp (Equiv.curry (Fin n) (Fin n) Bool).symm]; unfold Q; simp_rw [exp_sum]
  have HW (p : Fin n → Fin n → Bool) : W h ((Equiv.curry (Fin n) (Fin n) Bool).symm p) = ∏ i, W h (p i) := by rw [W,Fintype.prod_prod_type]; rfl
  simp_rw [HW, ← prod_mul_distrib]
  change (∑ p : Fin n → Fin n → Bool, ∏ i, W h (p i) * exp (a*M (p i)^2)) = _
  rw [← Fintype.prod_sum (fun (_ : Fin n) r => W h r * exp (a*M r^2))]; simp

def Z {n : ℕ} (h : ℝ) (x : Sample n) := corr h univ (face 1 ∘ x) (face 2 ∘ x)
lemma swap {n : ℕ} (h : ℝ) : ∑ x : Sample n, Z h x = ∑ p : V n → Bool, ∑ q : V n → Bool, W h p * W h q * (∑ y, score p q y)^(n*n) := by
  unfold Z corr; rw [sum_comm]; apply sum_congr rfl; intro p _; rw [sum_comm]; apply sum_congr rfl; intro q _; rw [← mul_sum, Fintype.sum_pow]; rfl
lemma sampleUpper {n : ℕ} (hn : 0 < (n:ℝ)) (h d : ℝ) (hh : 0 ≤ h) (h1 : h ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1/2) :
 ∑ x : Sample n, Z h x ≤ (Fintype.card (Sample n):ℝ) * 2^(n*n + n*n) * exp ((n*n)*(2*d^2 + 2*h^2/d) + (2*n)*log (n+1)) := by
  let a := (1-d)/(2*n)
  let B := ∑ p : V n → Bool, W h p * exp (Q a p)
  let C := ((n:ℝ)^3)^(n*n) * exp (2*d^2*(n*n))
  have B0 : 0 ≤ B := sum_nonneg fun p _ => mul_nonneg (Wpos hh h1 p) (exp_pos _).le
  have hB : B ≤ ((n+1)*2^n*exp (n*h^2/d))^n := by
    rw [show B = _ from by exact byRow h a]; exact pow_le_pow_left₀ (sum_nonneg fun p _ => mul_nonneg (Wpos hh h1 p) (exp_pos _).le) (rowBound hn h d hh h1 hd hd1) _
  calc _ ≤ C * (B * B) := by
          rw [swap]; dsimp only [B]; simp_rw [mul_sum, sum_mul, mul_sum]
          apply sum_le_sum; intro p _; apply sum_le_sum; intro q _
          exact (mul_le_mul_of_nonneg_left (scorePower hn p q hd hd1) (mul_nonneg (Wpos hh h1 p) (Wpos hh h1 q))).trans_eq (by dsimp [C,a]; ring)
       _ ≤ C * (((n+1)*2^n*exp (n*h^2/d))^n * ((n+1)*2^n*exp (n*h^2/d))^n) := by apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity); exact mul_self_le_mul_self B0 hB
       _ = _ := by
          have en : ((n:ℝ)+1)^n = exp (n*log (n+1)) := by rw [exp_nat_mul,exp_log (by positivity)]
          simp only [C,Sample,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_pow,pow_add,← pow_mul,en, ← exp_nat_mul]
          ring_nf; simp only [exp_add, ← exp_nat_mul]; ring_nf

lemma finiteBound {D : Type} [Fintype D] [Nonempty D] (E : Set D) (Z : D → ℝ) (h : ℝ) (hh : 0 < h) (s k : ℕ) (u : ℝ) (hn : ∀ x, 0 ≤ Z x) (hl : ∀ x ∈ E, (2:ℝ)^k * (1+h)^s ≤ Z x) (hu : ∑ x, Z x ≤ (Fintype.card D:ℝ)*2^k*exp u) : ((PMF.uniformOfFintype D).toOuterMeasure E).toReal ≤ exp (u - s*log (1+h)) := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div]; simp only [ENNReal.toReal_natCast]
  have hl' : (Fintype.card E:ℝ) * (2^k*(1+h)^s) ≤ ∑ x, Z x := by
    calc _ = ∑ _x ∈ E.toFinset, (2:ℝ)^k * (1+h)^s := by simp
         _ ≤ ∑ x ∈ E.toFinset, Z x := sum_le_sum fun i hi => hl _ (Set.mem_toFinset.mp hi)
         _ ≤ _ := sum_le_univ_sum_of_nonneg hn
  rw [exp_sub,exp_nat_mul,exp_log (by linarith)]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (pow_pos (by linarith) _)).mpr
  apply (le_of_mul_le_mul_left _ (pow_pos (by norm_num : (0:ℝ)<2) k)); nlinarith only [hl'.trans hu]
lemma asymp (α : ℝ) (ha : 0 < α) : ∃ c h d : ℝ, 0 < c ∧ 0 < h ∧ h ≤ 1 ∧ 0 < d ∧ d ≤ 1/2 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  (n*n:ℝ)*(2*d^2 + 2*h^2/d) + (2*n)*log (n+1) - (⌊α*(n*n:ℝ)⌋₊:ℝ)*log (1+h) ≤ -c*(n*n:ℝ) := by
  let b := min α 1
  have hb : 0 < b := lt_min ha zero_lt_one
  have hb1 : b ≤ 1 := min_le_right _ _
  let d := b^2/1000
  let h := b*d/32
  let c := b*h/24
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/2 := by dsimp [d]; nlinarith [mul_self_le_mul_self hb.le hb1]
  have hh : 0 < h := by dsimp [h]; positivity
  have hh1 : h ≤ 1 := by dsimp [h]; nlinarith [mul_le_mul_of_nonneg_right hb1 hd.le]
  have hc : 0 < c := by dsimp [c]; positivity
  have hcost : 2*d^2 + 2*h^2/d ≤ b*h/6 := by dsimp [h,d]; field_simp; nlinarith [sq_nonneg (b^2)]
  refine ⟨c,h,d,hc,hh,hh1,hd,hd1, ⌈max (16/c^2) (2/b)⌉₊, ?_⟩
  intro n hn
  have H := (Nat.le_ceil (max (16/c^2) (2/b))).trans (show (⌈max (16/c^2) (2/b)⌉₊:ℝ) ≤ n by exact_mod_cast hn)
  have h4 := (div_le_iff₀ (sq_pos_of_pos hc)).mp ((le_max_left _ _).trans H)
  have h2 := (div_le_iff₀ hb).mp ((le_max_right _ _).trans H)
  have hn' : 1 ≤ (n:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg (α:=ℝ) n)]
  have hfloor : b*(n*n)/2 ≤ (⌊α*(n*n:ℝ)⌋₊:ℝ) := by
    have hf := Nat.lt_floor_add_one (α*(n*n:ℝ))
    have hba : b ≤ α := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_right hba (sq_nonneg (n:ℝ)), mul_nonneg (show 0 ≤ (n:ℝ)*b by positivity) (sub_nonneg.mpr hn')]
  have hlog : h/2 ≤ log (1+h) := by
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+h by linarith)); rw [log_inv] at hl
    have hI : (1+h)⁻¹ ≤ 1-h/2 := by rw [inv_eq_one_div]; apply (div_le_iff₀ (by linarith)).mpr; nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
    linarith
  have hl : log (n+1:ℝ) ≤ c*n/2 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [show c*n/2 = (c*n/4)+(c*n/4) by ring, exp_add]
    have hz := Real.add_one_le_exp (c*n/4)
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ c*(n:ℝ)/4+1) hz, mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) n), mul_pos hc (lt_of_lt_of_le zero_lt_one hn')]
  have h3 := mul_le_mul hfloor hlog (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hcost (sq_nonneg (n:ℝ)),mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(n:ℝ) by positivity), show c = b*h/24 by rfl]
end Shadow

open Shadow Finset Real OMA.S_mo_129263

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro α ha
  obtain ⟨c,h,d,hc,hh,h1,hd,hd1,N,H⟩ := asymp α ha
  refine ⟨c,hc,N,?_⟩
  intro m hm
  let n := m.succ
  let s := ⌊α*((n:ℝ)*n)⌋₊
  simp only [Nat.cast_mul]
  apply le_trans (finiteBound (projectionEvent n s) (Z h) h hh s (n*n+n*n) _ _ _ (sampleUpper (n:=n) (by dsimp [n]; positivity) h d hh.le h1 hd hd1)) (exp_le_exp.mpr (H n hm))
  · intro x; unfold Z corr; exact sum_nonneg fun p _ => sum_nonneg fun q _ => mul_nonneg (mul_nonneg (Wpos hh.le h1 p) (Wpos hh.le h1 q)) (prod_nonneg fun i _ => pp _ _)
  · intro x hx
    obtain ⟨t,ht,hf,hg,-⟩ := hx
    have hs : (t.image (face 1 ∘ x)).card + (t.image (face 2 ∘ x)).card ≤ t.card := by
      change (t.image fun i => (x i 0, x i 1)).card + (t.image fun i => (x i 0, x i 2)).card ≤ t.card
      omega
    have hl := (denseLower t _ _ hs h hh.le h1).trans (monoCorr h hh.le (subset_univ t) _ _)
    simpa only [V,Fintype.card_prod,Fintype.card_fin,ht,Z] using hl