import OMAStatements.S_mo_121196

namespace Dens
open OMA.S_mo_121196
abbrev F := ZMod 2
abbrev R := Polynomial F
abbrev S := PowerSeries F
instance fpsChar : CharP S 2 := CharP.of_ringHom_of_ne_zero (PowerSeries.C (R:=F)) 2 (by decide)
noncomputable section
abbrev Xs : S := PowerSeries.X
def coeffBit (f : S) (j : ℕ) : ℝ := if PowerSeries.coeff j f = 0 then 0 else 1
lemma coeffBit_val (f : S) (j : ℕ) : coeffBit f j = ((PowerSeries.coeff j f).val : ℝ) := by
  unfold coeffBit
  generalize PowerSeries.coeff j f = z
  have hz : z=0 ∨ z=1 := by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hz with rfl|rfl
  · simp only [if_true, show (0:F).val = 0 by decide, Nat.cast_zero]
  · simp only [if_neg one_ne_zero, show (1:F).val = 1 by decide, Nat.cast_one]
def tri (q : ℕ) : S := 1+Xs+Xs^q
def rate (k : ℕ) : ℝ := (3^k+1)/((2^k:ℝ)^2-1)
def geo (d : ℕ) : S := PowerSeries.mk fun n => if d ∣ n then 1 else 0
def wt (f : S) (n : ℕ) := ∑ j ∈ Finset.range n, coeffBit f j
def Thin (p : ℝ) (f : S) := ∃ c : ℝ, ∀ n : ℕ, wt f n ≤ p*n+c
section
open Finset
lemma bit_add (f g : S) (j : ℕ) : coeffBit (f+g) j ≤ coeffBit f j + coeffBit g j := by
  simp only [coeffBit, map_add]; split_ifs <;> simp_all
lemma thin_add {p q f g} (h : Thin p f) (k : Thin q g) : Thin (p+q) (f+g) := by
  obtain ⟨a,ha⟩ := h; obtain ⟨b,hb⟩ := k; use a+b; intro n
  have := sum_le_sum (s := range n) (fun j _ => bit_add f g j)
  rw [sum_add_distrib] at this; dsimp [wt] at *; linarith [ha n,hb n]
lemma wt_shift (f : S) (n t : ℕ) : wt (f * PowerSeries.X^t) (n+t) = wt f n := by
  rw [wt, add_comm n t, sum_range_add]; have h : ∀ j ∈ range t, coeffBit (f*PowerSeries.X^t) j = 0 := by
    intro j hj; simp [coeffBit, PowerSeries.coeff_mul_X_pow', Nat.not_le.mpr (mem_range.mp hj)]
  rw [sum_eq_zero h, zero_add]; simp only [wt,coeffBit,add_comm t _, PowerSeries.coeff_mul_X_pow]
lemma thin_shift_iff (f : S) (t : ℕ) (p : ℝ) : Thin p (f*PowerSeries.X^t) ↔ Thin p f := by
  constructor
  · rintro ⟨c,h⟩; use p*t+c; intro n; have := h (n+t); rw [wt_shift, Nat.cast_add] at this; linarith
  · rintro ⟨c,h⟩; use max (c-p*t) (abs p * t); intro n; by_cases ht : t ≤ n
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm t k, wt_shift, Nat.cast_add]; linarith [h k, le_max_left (c-p*t) (abs p * t)]
    · have hw : wt (f*PowerSeries.X^t) n = 0 := by
        apply sum_eq_zero; intro j hj; have : ¬ t ≤ j := by have := mem_range.mp hj; omega
        simp [coeffBit, PowerSeries.coeff_mul_X_pow', this]
      rw [hw]; have hn : (n:ℝ) ≤ t := by exact_mod_cast Nat.le_of_not_ge ht
      nlinarith [le_max_right (c-p*t) (abs p * t), mul_nonneg (abs_nonneg p) (sub_nonneg.mpr hn), mul_nonneg (show 0 ≤ p+abs p by linarith [neg_abs_le p]) (Nat.cast_nonneg (α:=ℝ) n)]
lemma thin_poly (P : R) : Thin 0 (P:S) := by
  use P.natDegree+1; intro n
  calc wt (P:S) n ≤ ∑ j ∈ range n, (if j ≤ P.natDegree then (1:ℝ) else 0) := by
        apply sum_le_sum; intro j _; by_cases hj : j ≤ P.natDegree
        · simp [coeffBit,hj]; split <;> norm_num
        · simp [coeffBit,hj, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj)]
       _ ≤ ∑ j ∈ range (P.natDegree+1), (1:ℝ) := by
        rw [← sum_filter]; apply sum_le_sum_of_subset_of_nonneg; · intro j hj; simp_all
        · simp
       _ = _ := by simp
lemma thin_mono {p q f} (h : Thin p f) (hp : p ≤ q) : Thin q f := by
  obtain ⟨c,hc⟩ := h; use c; intro n; exact (hc n).trans (by gcongr)
lemma geo_inv (d : ℕ) (hd : 0 < d) : geo d * (1+PowerSeries.X^d) = 1 := by
  ext n; rw [mul_add,mul_one, map_add, PowerSeries.coeff_mul_X_pow']
  simp only [geo, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n=0
  · subst n; simp [Nat.not_le_of_gt hd]
  by_cases h : d ≤ n
  · have he : d ∣ n-d ↔ d ∣ n := by rw [Nat.dvd_sub_iff_left h (dvd_refl _)]
    simp [h,he,hn]; split <;> decide
  · simp [h,hn, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (Nat.lt_of_not_ge h)]
lemma thin_geo (d : ℕ) (hd : 0 < d) : Thin (1/(d:ℝ)) (geo d) := by
  use 1; intro n
  have he : ∀ n : ℕ, wt (geo d) n ≤ ((n+d-1)/d:ℕ) := by
    intro n; induction n with
    | zero => simp [wt]
    | succ n ih =>
      rw [wt, sum_range_succ, ← wt]; by_cases h : d ∣ n
      · obtain ⟨k,rfl⟩ := h
        simp only [coeffBit, geo, PowerSeries.coeff_mk, dvd_mul_right, if_true, one_ne_zero, if_false]
        rw [show (d*k).succ+d-1 = d*k+d by omega,Nat.mul_add_div hd,Nat.div_self hd,Nat.cast_add,Nat.cast_one]
        rw [show d*k+d-1 = d*k+(d-1) by omega, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : d-1<d),Nat.add_zero] at ih; exact add_le_add ih le_rfl
      · have ht := Nat.div_le_div_right (c:=d) (show n+d-1 ≤ n+1+d-1 by omega)
        simpa only [coeffBit,geo,PowerSeries.coeff_mk,h,if_false,if_true,add_zero] using ih.trans (Nat.cast_le.mpr ht)
  have H := Nat.div_mul_le_self (n+d-1) d
  have H' : (((n+d-1)/d:ℕ):ℝ)*d ≤ (n:ℝ)+d := by exact_mod_cast H.trans (Nat.sub_le _ _)
  have h' : (0:ℝ)<d := by exact_mod_cast hd
  calc _ ≤ _ := he n
       _ ≤ ((n:ℝ)+d)/d := (le_div_iff₀ h').mpr H'
       _ = _ := by field_simp
lemma unit_const (A : Sˣ) : PowerSeries.constantCoeff (A:S) = 1 := by
  have h := (PowerSeries.isUnit_iff_constantCoeff.mp A.isUnit).ne_zero
  generalize PowerSeries.constantCoeff (A:S) = z at *
  fin_cases z <;> first | contradiction | rfl
lemma unit_inv (A : Sˣ) : (↑(A⁻¹):S) = (A:S)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by rw [unit_const]; exact one_ne_zero)).mpr
  exact A.inv_mul
lemma thin_density (A : Sˣ) {p q ε : ℝ} (hp : Thin p ((A:S)+geo 1)) (hq : Thin q ((↑(A⁻¹):S)+geo 1)) (h : (p+q)/2 < ε) : 1-ε < delta (A:S) := by
  have comp (f : S) (n : ℕ) : wt f n + wt (f+geo 1) n = n := by
    simp only [wt, ← sum_add_distrib]; trans ∑ _ ∈ range n, (1:ℝ)
    · apply sum_congr rfl; intro j _; simp only [coeffBit,map_add,geo,PowerSeries.coeff_mk,one_dvd,if_true]
      generalize PowerSeries.coeff j f = z; have hz : z=0 ∨ z=1 := by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases hz with rfl|rfl <;> simp only [zero_add,ite_true,ite_false,one_ne_zero,show (1+1:F)=0 by decide,add_zero]
    · simp
  obtain ⟨c,hc⟩ := hp; obtain ⟨d,hd⟩ := hq
  let s (n : ℕ) := (wt (A:S) n + wt (↑(A⁻¹):S) n)/(2*n)
  have he : delta (A:S) = Filter.limsup s Filter.atTop := by
    unfold delta
    apply congrArg (fun a : ℕ → ℝ => Filter.limsup a Filter.atTop)
    funext n
    unfold partialDensity
    simp only [s, wt, ← sum_add_distrib, coeffBit_val, unit_inv]
  rw [he]; let u := (ε+(p+q)/2)/2
  have hu : (p+q)/2 < u := by dsimp [u]; linarith
  refine lt_of_lt_of_le (b:=1-u) (by dsimp [u]; linarith) ?_
  apply Filter.le_limsup_of_frequently_le
  · apply Filter.Eventually.frequently
    obtain ⟨N,hN⟩ := exists_nat_gt ((c+d)/(2*u-p-q))
    filter_upwards [Filter.eventually_ge_atTop (N+1)] with n hn
    have hn0 : 0<n := by omega
    dsimp [s]; apply (le_div_iff₀ (by positivity)).mpr
    have pos : 0 < 2*u-p-q := by linarith
    have hb := (div_lt_iff₀ pos).mp hN
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast show N ≤ n by omega
    nlinarith [mul_le_mul_of_nonneg_right hn' pos.le,hc n,hd n, comp A n, comp (↑(A⁻¹):S) n]
  · apply Filter.isBoundedUnder_of_eventually_le (a:=1); filter_upwards with n
    dsimp [s]; by_cases hn : n=0; · simp [hn,wt]
    apply (div_le_iff₀ (by positivity)).mpr
    have bound (f : S) : wt f n ≤ n := by
      calc wt f n ≤ ∑ _ ∈ range n, (1:ℝ) := sum_le_sum fun j _ => by simp only [coeffBit]; split <;> norm_num
           _ = _ := by simp
    linarith [bound A,bound (↑(A⁻¹):S)]
end
lemma triple {p f} (h : Thin p f) (q k : ℕ) : Thin (3*p) (f*(tri q)^(2^k)) := by
  have ht : (tri q)^(2^k) = 1+Xs^(2^k)+Xs^(q*2^k) := by simp only [tri,add_pow_char_pow,one_pow,pow_mul]
  rw [ht,mul_add,mul_add,mul_one]; convert thin_add (thin_add h ((thin_shift_iff ..).mpr h)) ((thin_shift_iff ..).mpr h) using 1 <;> ring
lemma tripow {p f} (h : Thin p f) (q k a : ℕ) : Thin (3^a*p) (f*((tri q)^(2^k))^a) := by
  induction a with
  | zero => simpa using h
  | succ a ih => rw [pow_succ ((tri q)^(2^k)),←mul_assoc]; convert triple ih q k using 1 <;> rw [pow_succ]; ring
lemma sierp {p f} (h : Thin p f) (q k b : ℕ) : Thin (3^k*p) (f*((tri q)^(2^b))^(2^k-1)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hp : 0<2^k := by positivity
    rw [show 2^(k+1)-1=(2^k-1)+2^k by rw [pow_succ]; omega,pow_add ((tri q)^(2^b)),←mul_assoc,←pow_mul (tri q) (2^b) (2^k),←pow_add]
    convert triple ih q (b+k) using 1 <;> rw [pow_succ]; ring
lemma sparse (k a : ℕ) (hk : 0<k) (w : S) (hw : w*tri (2^k)=1) : Thin (3^(2^a-a)*rate k) (w^a) := by
  let q := 2^k; let t := q*q-1; let M := 2^a
  have hq : 1 < q := Nat.one_lt_pow hk.ne' (by decide)
  have ht : 0<t := by dsimp [t]; nlinarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ q*q)]
  have hm : 0<M := by positivity
  have hM : a ≤ M := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hT : 0<t*M := Nat.mul_pos ht hm
  have hid : tri q ^q +tri q = Xs*(1+Xs^t) := by
    change tri q^(2^k)+tri q = _; simp only [tri,add_pow_char_pow,one_pow,←pow_mul]; rw [mul_add,mul_one,←pow_succ']; have ht' : t+1=q*q := Nat.sub_add_cancel (by nlinarith); rw [ht']; dsimp [q]; ring_nf; simp [CharP.ofNat_eq_zero S 2]
  have hwq : w*(tri q ^q +tri q) = tri q^(q-1)+1 := by
    rw [mul_add,show tri q^q = tri q*tri q^(q-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)], ←mul_assoc, hw,one_mul]
  have hgeo := geo_inv (t*M) hT
  have e : w^M*Xs^M = geo (t*M)*(tri q^M)^(q-1) + geo (t*M) := by
    rw [hid] at hwq; have hh := congrArg (fun z : S => z^M) hwq
    simp only [mul_pow,M,add_pow_char_pow,one_pow,←pow_mul] at hh
    rw [Nat.mul_comm (q-1), pow_mul (tri q)] at hh
    change w^M*(Xs^M*(1+Xs^(t*M))) = (tri q^M)^(q-1)+1 at hh
    linear_combination (w^M*Xs^M)*(-hgeo) + geo (t*M)*hh
  have h1 := sierp (thin_geo (t*M) hT) q k a
  have h2 := thin_add h1 (thin_geo (t*M) hT)
  rw [← e] at h2
  have h3 := (thin_shift_iff ..).mp h2
  have h4 := tripow h3 q 0 (M-a)
  have hwa : w^M*(tri q)^(M-a)=w^a := by
    calc _ = w^a*(w*tri q)^(M-a) := by rw [mul_pow,←mul_assoc,←pow_add,Nat.add_sub_of_le hM]
         _ = _ := by rw [show w*tri q=1 from hw,one_pow,mul_one]
  simp only [pow_zero,pow_one,hwa] at h4
  apply thin_mono h4; dsimp only [rate]; apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht' : (t:ℝ)=(2^k:ℝ)^2-1 := by dsimp [t]; rw [Nat.cast_sub (show 1≤q*q by nlinarith)]; simp [q,sq]
  rw [← ht']; push_cast; have hp : (0:ℝ)<t := by exact_mod_cast ht
  have hp' : (0:ℝ)<M := by exact_mod_cast hm
  field_simp; nlinarith [show (1:ℝ) ≤ M by exact_mod_cast hm, mul_nonneg (show (0:ℝ)≤3^k+1 by positivity) (show (0:ℝ)≤M-1 by linarith [show (1:ℝ)≤M by exact_mod_cast hm])]
open Polynomial

def P (m : ℕ) : R := ∑ j ∈ Finset.range m, X^j
lemma evP {m : ℕ} (hm : Odd m) : (P m).eval 1 = 1 := by simp [P, eval_finsetSum, ZMod.natCast_eq_one_iff_odd.mpr hm]
lemma divlin {T : R} (h : T.eval 1 = 0) : 1+X ∣ T := by
  simpa only [C_1, sub_eq_add_neg, CharTwo.neg_eq, add_comm] using (dvd_iff_isRoot.mpr h : X-C (1:F) ∣ T)
lemma remP {m : ℕ} (hm : Odd m) : ∃ K : R, P m = 1+(1+X)*K := by
  obtain ⟨K,hK⟩ := divlin (T:=P m-1) (by simp [evP hm]); exact ⟨K,by linear_combination hK⟩
lemma identP (m : ℕ) : P m * (1+X) = 1+X^m := by
  simpa [P,sub_eq_add_neg,CharTwo.neg_eq,add_comm] using geom_sum_mul (X:R) m
lemma thinP (m : ℕ) {p f} (h : Thin p f) : Thin (m*p) ((P m:S)*f) := by
  induction m with
  | zero => simpa [P] using thin_poly 0
  | succ m ih =>
    have he : P (m+1)=P m+X^m := Finset.sum_range_succ ..
    rw [he,coe_add,add_mul,coe_pow,coe_X,mul_comm (Xs^m)]
    convert thin_add ih ((thin_shift_iff ..).mpr h) using 1; push_cast; ring
lemma lid : geo 1*(1+Xs)=1 := by simpa using geo_inv 1 (by decide)
lemma pg (q : ℕ) : geo 1*(1+Xs^q)=(P q:S) := by
  have he := congrArg (fun f:R => (f:S)) (identP q)
  simp only [coe_mul,coe_add,coe_one,coe_X,coe_pow] at he
  rw [←he]; calc _ = (geo 1*(1+Xs))*(P q:S) := by ring
                 _ = _ := by rw [lid,one_mul]
lemma denseA (m : ℕ) (hm : Odd m) (a : ℕ) : ∃ C : ℝ, ∀ k : ℕ, 0<k → ∀ w : S, w*tri (2^k)=1 → Thin (C*rate k) ((P m:S)*geo 1*w^a+geo 1) := by
  induction a with
  | zero =>
    use 0; intro k _ w _; rw [zero_mul,pow_zero,mul_one]; obtain ⟨K,hK⟩ := remP hm
    have he : (P m:S)*geo 1+geo 1=(K:S) := by rw [hK,coe_add,coe_mul,coe_add,coe_one,coe_X]; linear_combination (norm := ring_nf) (K:S)*lid <;> simp [CharP.ofNat_eq_zero S 2]
    rw [he]; exact thin_poly _
  | succ a ih =>
    obtain ⟨C,hC⟩ := ih; use C+m*3^(2^(a+1)-(a+1)); intro k hk w hw
    let q := 2^k; let g := geo 1; let p := (P m:S)
    have ha := hC k hk w hw
    have hb := thinP m (sparse k (a+1) hk w hw)
    have hc := thin_add (thin_add ha hb) (thin_poly (P q))
    have he : (p*g*w^(a+1)+g)*Xs^q = ((p*g*w^a+g)+p*w^(a+1))+(P q:S) := by
      rw [← pg]; change w*(1+Xs+Xs^q)=1 at hw
      have hg : g*(1+Xs)=1 := lid
      change _ = _ + g*(1+Xs^q)
      linear_combination (norm := ring_nf) p*g*w^a*hw - p*w^(a+1)*hg <;> simp [CharP.ofNat_eq_zero S 2,CharTwo.neg_eq]
    apply (thin_shift_iff _ q _).mp; rw [he]; convert hc using 1; ring
lemma denseB {m q a : ℕ} (hm : Odd m) (A : Sˣ) (hA : ↑(A⁻¹)*(P m:S)=(1+Xs)*tri q^a) (ha : P m ∣ (1+X)^2*(1+X+X^q)^a-1) : Thin (1/(m:ℝ)) (↑(A⁻¹)+geo 1) := by
  obtain ⟨K,hK⟩ := ha
  have hk1 := congrArg (eval 1) hK
  simp [evP hm,show (1+1:F)=0 by decide] at hk1
  obtain ⟨L,hL⟩ := divlin (T:=K-1) (by simp [← hk1])
  have hks := congrArg (fun p:R => (p:S)) hK
  have hls := congrArg (fun p:R => (p:S)) hL
  have hms := congrArg (fun p:R => (p:S)) (identP m)
  simp only [coe_sub,coe_mul,coe_add,coe_pow,coe_one,coe_X] at hks hls hms
  have hg1 := lid; have hgm := geo_inv m hm.pos
  have he : ↑(A⁻¹)+geo 1 = geo m+(L:S) := by
    apply (mul_left_inj' (show 1+Xs^m ≠ 0 by intro h; rw [h,mul_zero] at hgm; exact zero_ne_one hgm)).mp
    change ↑(A⁻¹)*(P m:S)=(1+Xs)*(1+Xs+Xs^q)^a at hA
    linear_combination (norm := ring_nf) (1+Xs)*hA + hks + (P m:S)*hls - hgm + (P m:S)*hg1 + (-↑(A⁻¹)-geo 1+(L:S))*hms <;> simp [CharP.ofNat_eq_zero S 2]
  rw [he]; simpa using thin_add (thin_geo _ hm.pos) (thin_poly L)
lemma gen {G : Type*} [Group G] [Fintype G] (g : G) (h : orderOf g = Fintype.card G) (x : G) : ∃ i : ℕ, g^i=x := by
  let f : Fin (orderOf g) → G := fun i => g^(i:ℕ)
  have inj : Function.Injective f := fun i j hij => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt hij)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simpa using h⟩).2
  obtain ⟨i,hi⟩ := sur x; exact ⟨i,hi⟩
lemma gen_five (n b : ℕ) (hb : b=2 ∨ b=3) : ∀ c : ℕ, c.Coprime 5 → ∃ k, b^k ≡ c [MOD 5^(n+1)] := by
  intro c hc
  have hb' : b.Coprime 5 := by rcases hb with rfl|rfl <;> decide
  let m := 5^(n+1)
  let u := ZMod.unitOfCoprime b (hb'.pow_right (n+1))
  let v := ZMod.unitOfCoprime c (hc.pow_right (n+1))
  have hu : (u : ZMod m) = b := ZMod.coe_unitOfCoprime ..
  have h4 : orderOf ((u:ZMod m)^4) = 5^n := by
    rcases hb with rfl|rfl
    · convert ZMod.orderOf_one_add_mul_prime (by decide : Nat.Prime 5) (by decide) 3 (by decide) n using 2 <;> rw [hu] <;> norm_num
    · convert ZMod.orderOf_one_add_mul_prime (by decide : Nat.Prime 5) (by decide) 16 (by decide) n using 2 <;> rw [hu] <;> norm_num
  have hp := pow_orderOf_eq_one (u : ZMod m)
  let hcast := ZMod.castHom (show 5 ∣ m by simp [m,pow_succ]) (ZMod 5)
  have hh := congrArg hcast hp
  rw [map_pow, map_one, hu, map_natCast] at hh
  have hb4 : orderOf (b : ZMod 5) = 4 := by
    apply orderOf_eq_of_pow_and_pow_div_prime
    · decide
    · rcases hb with rfl|rfl <;> decide
    · intro p pp hp; have he : p=2 := by have := Nat.le_of_dvd (by decide) hp; interval_cases p <;> norm_num at *
      subst p; rcases hb with rfl|rfl <;> decide
  have hd := orderOf_dvd_of_pow_eq_one hh
  rw [hb4, ← hu, orderOf_units] at hd
  rw [← Units.val_pow_eq_pow_val, orderOf_units, orderOf_pow, Nat.gcd_eq_right hd] at h4
  have hu' : orderOf u = Fintype.card (ZMod m)ˣ := by
    rw [ZMod.card_units_eq_totient]; dsimp [m]; rw [Nat.totient_prime_pow_succ (by decide)]; omega
  obtain ⟨k,hk⟩ := gen u hu' v
  use k; apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa [u,v] using congrArg Units.val hk
lemma frob {T : Type*} [CommRing T] [CharP T 2] (x : T) (k : ℕ) : (1+x)^(2^k)=1+x^(2^k) := by rw [add_pow_char_pow,one_pow]
lemma powrel {T : Type*} [Monoid T] {x : T} {m a b : ℕ} (hx : x^m=1) (hab : a ≡ b [MOD m]) : x^a=x^b := pow_eq_pow_of_modEq hab hx
lemma mod_target {m : ℕ} (hm : Odd m) (r : ℕ) (hr : 2*3^r ≡ 1 [MOD m]) (hlog : ∀ i : ℕ, ∃ k, 2^k ≡ 4*3^i [MOD m]) : ∃ a, ∀ q : ℕ, q ≡ 2 [MOD m] → P m ∣ (1+X)^2 * (1+X+X^q)^a - 1 := by
  rcases subsingleton_or_nontrivial (AdjoinRoot (P m)) with h|h
  · exact ⟨0, fun _ _ => AdjoinRoot.mk_eq_mk.mp (Subsingleton.elim _ _)⟩
  let f := AdjoinRoot.mk (P m)
  let x := f X
  let y := 1+x
  haveI : CharP (AdjoinRoot (P m)) 2 := CharP.of_ringHom_of_ne_zero (AdjoinRoot.of (P m)) 2 (by decide)
  have hx : x^m=1 := by
    have he := congrArg f (identP m); simp [f] at he; dsimp [x,f]; simpa [CharTwo.neg_eq] using (eq_neg_of_add_eq_zero_left he.symm).symm
  have hy : IsUnit y := by
    obtain ⟨K,hK⟩ := remP hm; have he := congrArg f hK
    simp only [f, AdjoinRoot.mk_self,map_add,map_one,map_mul] at he
    exact ⟨⟨y,f K,by simpa [y,x,f,CharTwo.neg_eq] using (eq_neg_of_add_eq_zero_left he.symm).symm,by rw [mul_comm]; simpa [y,x,f,CharTwo.neg_eq] using (eq_neg_of_add_eq_zero_left he.symm).symm⟩,rfl⟩
  let H := 1+x+x^2
  have loop (i : ℕ) : ∃ a : ℕ, y^4*H^a=1+x^(4*3^i) := by
    induction i with
    | zero => exact ⟨0, by simpa [y] using frob x 2⟩
    | succ i ih =>
      obtain ⟨a,ha⟩ := ih; obtain ⟨k,hk⟩ := hlog i
      use a+2^k
      have hh : H^(2^k)=1+x^(4*3^i)+(x^(4*3^i))^2 := by
        simp only [H, add_pow_char_pow, one_pow, ← pow_mul, Nat.mul_comm 2 (2^k), pow_mul x (2^k) 2,powrel hx hk]
      rw [pow_add, ← mul_assoc, ha, hh,show 4*3^(i+1)=4*3^i*3 by ring,pow_mul]
      ring_nf; simp [CharP.ofNat_eq_zero (AdjoinRoot (P m)) 2]
  obtain ⟨a,ha⟩ := loop r; use a; intro q hq
  have hx' : x^(4*3^r)=x^2 := powrel hx (by simpa [← Nat.mul_assoc] using hr.mul_left 2)
  have hy' : y^2=1+x^2 := frob x 1
  rw [hx', ← hy'] at ha
  have he : y^2*H^a=1 := by
    apply (hy.pow 2).mul_left_cancel
    simpa only [← mul_assoc, ← pow_add, mul_one] using ha
  apply AdjoinRoot.mk_eq_mk.mp
  simp only [map_mul,map_pow,map_add,map_one]; change (1+x)^2*(1+x+x^q)^a=1; rw [powrel hx hq]; exact he
open Filter
lemma rate_zero : Tendsto rate atTop (nhds 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)
  have hh := (h1.add h2).div ((tendsto_const_nhds (x:=(1:ℝ))).sub h2) (by norm_num)
  simp only [zero_add,sub_zero,zero_div] at hh
  convert hh using 1; ext k; dsimp [rate]; rw [div_pow,div_pow,one_pow, ← pow_mul, Nat.mul_comm k 2,pow_mul]; norm_num; field_simp
lemma isU {A : S} (h : PowerSeries.constantCoeff A = 1) : IsUnit A := PowerSeries.isUnit_iff_constantCoeff.mpr (h ▸ isUnit_one)
lemma pzero {m : ℕ} (hm : Odd m) : (P m).coeff 0=1 := by
  have ht := hm.pos; obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [P,Finset.sum_range_succ']; simp [coeff_X_pow]
set_option maxHeartbeats 2000000 in
lemma build (ε : ℝ) (hε : 0<ε) : ∃ A : Sˣ, 1-ε<delta (A:S) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ)<5)
  let m := 5^(n+1)
  have hm : Odd m := Odd.pow (by decide : Odd 5)
  have hm' : 1/(m:ℝ)<ε := by apply (div_lt_iff₀ (by positivity)).mpr; dsimp [m]; push_cast; rw [pow_succ]; nlinarith [(div_lt_iff₀ hε).mp hn,show 0<(5:ℝ)^n by positivity]
  let c := (m+1)/2
  have he : 2*c=m+1 := by obtain ⟨s,hs⟩ := hm; dsimp [c]; omega
  have h5 : 5∣m := by simp [m,pow_succ]
  have hc : c.Coprime 5 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (by omega) |>.symm
  obtain ⟨r,hr⟩ := gen_five n 3 (Or.inr rfl) c hc
  have hr' : 2*3^r ≡ 1 [MOD m] := (hr.mul_left 2).trans (by rw [he]; simp [Nat.ModEq,m])
  have hl (i : ℕ) := gen_five n 2 (Or.inl rfl) (4*3^i) (Nat.Coprime.mul_left (by decide : Nat.Coprime 4 5) ((by decide : Nat.Coprime 3 5).pow_left i))
  obtain ⟨a,ha⟩ := mod_target hm r hr' hl
  obtain ⟨C,hC⟩ := denseA m hm a
  have hsmall := (tendsto_const_nhds (x:=C)).mul rate_zero
  rw [mul_zero] at hsmall; obtain ⟨N,hN⟩ := eventually_atTop.mp (hsmall.eventually (gt_mem_nhds hε))
  let k := m.totient*(N+1)+1; have hφ : 0 < m.totient := Nat.totient_pos.mpr hm.pos
  have hk : 0<k := by dsimp [k]; omega
  have hNk : N≤k := by dsimp [k]; nlinarith
  let q := 2^k; have hq : 0<q := by positivity
  have hq' : q ≡ 2 [MOD m] := by
    have hc2 : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
    have hh := Nat.ModEq.pow_totient hc2
    dsimp [q,k]; rw [pow_succ, pow_mul]; simpa using (hh.pow (N+1)).mul_right 2
  let H : R := 1+X+X^q; let Q : R := (1+X)*H^a
  have hQ : (Q:S)=(1+Xs)*tri q^a := by simp [Q,H,tri]
  have hH : IsUnit (tri q) := isU (by simp [tri,Xs,hq.ne'])
  let w : S := ↑(hH.unit⁻¹); have hw : w*tri q=1 := by simpa only [hH.unit_spec] using hH.unit.inv_mul
  have hG := lid
  have hg : IsUnit (geo 1) := ⟨⟨geo 1,1+Xs,hG,(mul_comm ..).trans hG⟩,rfl⟩
  have hp : IsUnit ((P m):S) := isU (by rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_coe,pzero hm])
  let A : Sˣ := hp.unit*hg.unit*(hH.unit⁻¹)^a
  have hAval : (A:S)=(P m:S)*geo 1*w^a := by simp [A,w]
  have hQA : (Q:S)*(A:S)=(P m:S) := by
    rw [hQ,hAval]; calc _ = (P m:S)*(geo 1*(1+Xs))*(w*tri q)^a := by ring
                         _ = _ := by rw [hG,hw,one_pow,mul_one,mul_one]
  refine ⟨A,thin_density A (p:=C*rate k) (q:=1/(m:ℝ)) ?_ ?_ (by linarith [hN k hNk])⟩
  · rw [hAval]; exact hC k hk w hw
  · apply denseB hm A _ (ha q hq'); rw [← hQA, mul_left_comm (↑(A⁻¹):S) (Q:S) (A:S), A.inv_mul, mul_one, hQ]
end
end Dens

theorem OMA.solution : type_of% @OMA.S_mo_121196.main := by
  intro ε hε
  obtain ⟨A,hA⟩ := Dens.build ε hε
  exact ⟨A,Dens.unit_const A,hA⟩