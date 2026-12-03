import OMAStatements.S_mo_291045

namespace OMA.ShortSigma
open Finset

def wt (x : ℕ) : ℕ := (Nat.digits 2 x).sum
lemma wt_bit (a b : ℕ) (hb : b < 2) : wt (2*a+b) = wt a + b := by
  by_cases h : 2*a+b = 0
  · have ha : a = 0 := by omega
    have hb' : b = 0 := by omega
    simp [ha, hb']
  unfold wt
  rw [Nat.digits_def' (by decide : 1 < (2 : ℕ)) (by omega : 0 < 2*a+b)]
  rw [show (2*a+b)%2 = b by omega, show (2*a+b)/2 = a by omega]
  simp [add_comm]
lemma wt_split (w a b : ℕ) (hb : b < 2^w) : wt (2^w*a+b) = wt a + wt b := by
  induction w generalizing b with
  | zero => simp at hb; simp [hb, wt]
  | succ w ih =>
    have h' : b/2 < 2^w := by rw [pow_succ] at hb; omega
    have he : 2^(w+1)*a+b = 2*(2^w*a+b/2)+b%2 := by
      rw [pow_succ]; have h := Nat.mod_add_div b 2; linarith only [h, show 2^w * 2 * a = 2 * (2^w * a) by ring]
    rw [he, wt_bit _ _ (by omega), ih _ h']
    conv_rhs => rw [show b = 2*(b/2)+b%2 by omega, wt_bit _ _ (by omega)]
    omega
lemma wt_comp (w b : ℕ) (hb : b < 2^w) : wt b + wt (2^w-1-b) = w := by
  induction w generalizing b with
  | zero => simp at hb; simp [hb, wt]
  | succ w ih =>
    have h' : b/2 < 2^w := by rw [pow_succ] at hb; omega
    have he : 2^(w+1)-1-b = 2*(2^w-1-b/2)+(1-b%2) := by rw [pow_succ]; omega
    rw [he, wt_bit _ _ (by omega)]
    nth_rw 1 [show b = 2*(b/2)+b%2 by omega]
    rw [wt_bit _ _ (by omega)]
    have hi := ih _ h'
    omega
lemma wt_tile (w e : ℕ) (he : e < 2^w) :
    wt ((2^w-1)*e) = if e = 0 then 0 else w := by
  rcases e with _ | e
  · simp [wt]
  · have ht : (2^w-1)*(e+1) = 2^w*e+(2^w-1-e) := by
      zify [show 1 ≤ 2^w by omega, show e ≤ 2^w-1 by omega]; ring
    rw [ht, wt_split _ _ _ (by omega)]
    simpa using wt_comp w e (by omega)

def enc (q m : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range m, q^i * f i
lemma enc_bound (q : ℕ) (f : ℕ → ℕ) (m : ℕ)
    (h : ∀ i < m, f i < q) : enc q m f < q^m := by
  induction m with
  | zero => simp [enc]
  | succ m ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := Nat.mul_le_mul_left (q^m) (show f m + 1 ≤ q by exact h m (by omega))
    simp only [enc, sum_range_succ, pow_succ] at *
    rw [Nat.mul_add, mul_one] at h₂
    omega
lemma enc_wt (w m : ℕ) (f : ℕ → ℕ) (h : ∀ i < m, f i < 2^w) :
    wt (enc (2^w) m f) = ∑ i ∈ range m, wt (f i) := by
  induction m with
  | zero => simp [enc, wt]
  | succ m ih =>
    have h' : ∀ i < m, f i < 2^w := fun i hi => h i (by omega)
    have hb := enc_bound (2^w) f m h'
    rw [show enc (2^w) (m+1) f = (2^w)^m*f m + enc (2^w) m f by simp [enc, sum_range_succ, add_comm]]
    rw [← pow_mul] at hb ⊢
    rw [wt_split _ _ _ hb, ih h', sum_range_succ, add_comm]
lemma enc_get (q m j : ℕ) (f : ℕ → ℕ) (hj : j < m) (h : ∀ i < m, f i < q) :
    enc q m f / q^j % q = f j := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hq : 0 < q := (Nat.zero_le _).trans_lt (h j hj)
    have hb : 0 < q^j := by positivity
    by_cases h' : j = m
    · subst j
      have hm := enc_bound q f m (fun i hi => h i (by omega))
      simp only [enc, sum_range_succ] at hm ⊢
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hm, zero_add, Nat.mod_eq_of_lt (h m hj)]
    · have hjm : j < m := by omega
      have hm := ih hjm (fun i hi => h i (by omega))
      have he : q^m * f m = q^j * (q * (q^(m-j-1)*f m)) := by
        calc
          _ = (q^(j+1)*q^(m-j-1))*f m := by rw [← pow_add, show j+1+(m-j-1)=m by omega]
          _ = _ := by rw [pow_succ q j]; ac_rfl
      simp only [enc, sum_range_succ] at hm ⊢
      rw [he, Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left, hm]
lemma wt_choose (x : ℕ) : padicValNat 2 ((2*x).choose x) = wt x := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := @sub_one_mul_padicValNat_choose_eq_sub_sum_digits' 2 x x inferInstance
  change (2-1)*padicValNat 2 ((x+x).choose x) = wt x + wt x - wt (x+x) at h
  have hw := wt_bit x 0 (by decide)
  rw [add_zero, add_zero] at hw
  rw [← two_mul, hw, Nat.add_sub_cancel] at h
  simpa using h
lemma choose_spec (x k : ℕ) :
    (∃ d : ℕ, (2*x).choose x = 2^k * (2*d+1)) ↔ k = wt x := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : (2*x).choose x ≠ 0 := Nat.choose_ne_zero (by omega)
  have hh (d : ℕ) : padicValNat 2 (2^k*(2*d+1)) = k := by
    rw [padicValNat.mul (by positivity : 2^k ≠ 0) (by omega : 2*d+1 ≠ 0), padicValNat.pow]
    have h : ¬ 2 ∣ 2*d+1 := by omega
    simp [padicValNat.eq_zero_of_not_dvd h]
  constructor
  · rintro ⟨d, hd⟩
    rw [← wt_choose, hd, hh]
  · intro hk
    rw [← wt_choose] at hk
    obtain ⟨a, ha⟩ := pow_padicValNat_dvd (p := 2) (n := (2*x).choose x)
    rw [← hk] at ha
    have h : ¬ 2 ∣ a := by
      intro ha'
      have hd : 2^(k+1) ∣ (2*x).choose x := by
        rw [ha, pow_succ]; exact Nat.mul_dvd_mul_left _ ha'
      have := (padicValNat_dvd_iff_le hc).mp hd
      omega
    exact ⟨a/2,ha.trans (congrArg (fun j => 2^k*j) (by omega))⟩

def rad {R : Type*} [Semiring R] (p : R) : R := 2*p^2
lemma choose_get (x : ℕ) : (1+rad (2^x))^(2*x) / rad (2^x)^x % rad (2^x) = (2*x).choose x := by
  have hb (i : ℕ) (_hi : i < 2*x+1) : (2*x).choose i < rad (2^x) := by
    have h := Nat.choose_le_two_pow (2*x) i
    unfold rad
    rw [← pow_mul, mul_comm x 2]
    have hp : 0 < (2:ℕ)^(2*x) := by positivity
    omega
  have he : (1+rad (2^x))^(2*x) = enc (rad (2^x)) (2*x+1) ((2*x).choose) := by
    rw [add_comm, add_pow]; simp [enc]
  rw [he, enc_get _ _ _ _ (by omega) hb]

abbrev tile (n a b c : ℕ) : ℕ := (((a : ℤ)+b+1)*c-n).natAbs ^ 2
def width {R : Type*} [Semiring R] (n : R) : R := 4*(n+1)^4+1
lemma tile_lt (n a b c : ℕ) (ha : a < n+1) (hb : b < n+1) (hc : c < n+1) :
    tile n a b c < 2 ^ width n := by
  have h1 : (a+b+1)*c ≤ (2*n+1)*n := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2*n+1)*n ≤ 2*(n+1)^2 := by nlinarith
  have h3 : n ≤ 2*(n+1)^2 := by nlinarith
  have h4 : (((a : ℤ)+b+1)*c-n).natAbs ≤ 2*(n+1)^2 := by
    have h1' : ((a : ℤ)+b+1)*c ≤ (↑(2*(n+1)^2 : ℕ) : ℤ) := by exact_mod_cast h1.trans h2
    have h3' : (n : ℤ) ≤ (↑(2*(n+1)^2 : ℕ) : ℤ) := by exact_mod_cast h3
    have hp : (0 : ℤ) ≤ ((a : ℤ)+b+1)*c := by positivity
    have h : |((a : ℤ)+b+1)*c-n| ≤ (↑(2*(n+1)^2 : ℕ) : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    rwa [Int.abs_eq_natAbs, Int.ofNat_le] at h
  apply lt_of_le_of_lt (Nat.pow_le_pow_left h4 2)
  calc
    (2*(n+1)^2)^2 < width n := by unfold width; nlinarith
    _ ≤ 2^width n := Nat.lt_two_pow_self.le
lemma count_div {n : ℕ} (hn : 0 < n) :
    (∑ a ∈ range (n+1), ∑ b ∈ range (n+1), ∑ c ∈ range (n+1),
      if tile n a b c = 0 then (1:ℕ) else 0) = ∑ d ∈ n.divisors, d := by
  classical
  have h (a b c : ℕ) : tile n a b c = 0 ↔ (a+b+1)*c=n := by
    simp only [pow_eq_zero_iff (by decide : 2 ≠ 0), Int.natAbs_eq_zero, sub_eq_zero]
    exact_mod_cast Iff.rfl
  simp_rw [h, ← sum_product']
  rw [← sum_filter]
  trans ∑ x ∈ n.divisors.sigma (fun d => range d), (1 : ℕ)
  · apply sum_bij (fun x _ => (⟨x.1+x.2.1+1, x.1⟩ : Σ d : ℕ, ℕ))
    · rintro ⟨a,b,c⟩ hx
      simp only [mem_filter, mem_product, mem_range] at hx
      apply mem_sigma.mpr
      change a+b+1 ∈ n.divisors ∧ a ∈ range (a+b+1)
      exact ⟨Nat.mem_divisors.mpr ⟨⟨c,hx.2.symm⟩,hn.ne'⟩,mem_range.mpr (by omega)⟩
    · rintro ⟨a,b,c⟩ hx ⟨a',b',c'⟩ hx' he
      simp only [mem_filter, mem_product, mem_range] at hx hx'
      simp only [Sigma.mk.inj_iff, heq_iff_eq] at he
      have hag : a = a' := by omega
      have hbg : b = b' := by omega
      subst a'; subst b'
      have hcg : c = c' := Nat.eq_of_mul_eq_mul_left (by omega) (hx.2.trans hx'.2.symm)
      subst c'; rfl
    · rintro ⟨d,a⟩ hx
      obtain ⟨hd, ha⟩ := mem_sigma.mp hx
      change d ∈ n.divisors at hd
      change a ∈ range d at ha
      obtain ⟨c,hc⟩ := (Nat.mem_divisors.mp hd).1
      have hdn := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
      have hcn : c ≤ n := Nat.le_of_dvd hn ⟨d, by simpa [mul_comm] using hc⟩
      have ha' := mem_range.mp ha
      refine ⟨⟨a,d-a-1,c⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_product, mem_range]
        exact ⟨⟨by omega, by omega, by omega⟩, by rw [show a+(d-a-1)+1 = d by omega, ← hc]⟩
      · simp [show a+(d-a-1)+1 = d by omega]
    · intros; rfl
  · rw [sum_sigma]; simp

def code (n q : ℕ) : ℕ :=
  enc (((q^2)^(n+1))^(n+1)) (n+1) (fun c =>
    enc ((q^2)^(n+1)) (n+1) (fun b => enc (q^2) (n+1) (fun a => (q-1)*tile n a b c)))
set_option maxHeartbeats 1000000 in
lemma code_weight (n : ℕ) (hn : 0 < n) :
    wt (code n (2^width n)) + width n * (∑ d ∈ n.divisors,d) = width n * (n+1)^3 := by
  set m := n+1
  set w := width n
  let f (a b c : ℕ) := (2^w-1)*tile n a b c
  have hf (a b c : ℕ) (ha : a < m) (hb : b < m) (hc : c < m) : f a b c < (2^w)^2 := by
    have ht := tile_lt n a b c ha hb hc
    calc
      f a b c ≤ 2^w * tile n a b c := Nat.mul_le_mul_right _ (Nat.sub_le ..)
      _ < (2^w)^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left ht (by positivity)
  have hbnd (b c : ℕ) (hb : b < m) (hc : c < m) := enc_bound ((2^w)^2) (fun a => f a b c) m (fun a ha => hf a b c ha hb hc)
  have hcnd (c : ℕ) (hc : c < m) := enc_bound (((2^w)^2)^m) (fun b => enc ((2^w)^2) m (fun a => f a b c)) m (fun b hb => hbnd b c hb hc)
  have he : wt (code n (2^w)) =
      ∑ c ∈ range m, ∑ b ∈ range m, ∑ a ∈ range m, (if tile n a b c = 0 then 0 else w) := by
    change wt (enc ((((2^w)^2)^m)^m) m (fun c => enc (((2^w)^2)^m) m (fun b => enc ((2^w)^2) m (fun a => f a b c)))) = _
    simp only [← pow_mul] at hbnd hcnd ⊢
    rw [enc_wt _ _ _ hcnd]
    apply sum_congr rfl
    intro c hc
    have hc' := mem_range.mp hc
    rw [enc_wt _ _ _ (fun b hb => hbnd b c hb hc')]
    apply sum_congr rfl
    intro b hb
    have hb' := mem_range.mp hb
    rw [enc_wt _ _ _ (fun a ha => by simpa only [← pow_mul] using hf a b c ha hb' hc')]
    exact sum_congr rfl fun a ha => wt_tile w (tile n a b c) (tile_lt n a b c (mem_range.mp ha) hb' hc')
  rw [he, ← count_div hn]
  have hr (g : ℕ → ℕ → ℕ → ℕ) :
      (∑ a ∈ range m, ∑ b ∈ range m, ∑ c ∈ range m, g a b c) = ∑ c ∈ range m, ∑ b ∈ range m, ∑ a ∈ range m, g a b c := by
    calc
      _ = ∑ a ∈ range m, ∑ c ∈ range m, ∑ b ∈ range m, g a b c := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ c ∈ range m, ∑ a ∈ range m, ∑ b ∈ range m, g a b c := sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  change _ + w * (∑ a ∈ range m, ∑ b ∈ range m, ∑ c ∈ range m, if tile n a b c = 0 then (1:ℕ) else 0) = w*m^3
  rw [hr]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hh (a b c : ℕ) : (if tile n a b c = 0 then 0 else w) + w * (if tile n a b c = 0 then 1 else 0) = w := by split_ifs <;> simp
  simp only [hh, sum_const, card_range, nsmul_eq_mul]
  change m*(m*(m*w)) = w*m^3
  ring

def mom (b : ℤ) (m r : ℕ) : ℤ := ∑ i ∈ range m, b^i * (i:ℤ)^r
lemma mom_succ (b : ℤ) (m r : ℕ) : mom b (m+1) r = mom b m r+b^m*(m:ℤ)^r := by simp [mom, sum_range_succ]
def den {R : Type*} [CommRing R] (b : R) : R := (b-1)^3
def nu0 {R : Type*} [CommRing R] (b t : R) : R := (b-1)^2*(t-1)
def nu1 {R : Type*} [CommRing R] (b t n : R) : R := (b-1)*((b-1)*n*t-(t-1)+(b-1))
def nu2 {R : Type*} [CommRing R] (b t n : R) : R :=
    (b-1)^2*n^2*t-2*((b-1)*n*t-(t-1)+(b-1))+(b-1)*(t-1)-(b-1)^2
lemma mom0 (b : ℤ) (m : ℕ) : (b-1)*mom b m 0 = b^m-1 := by
  induction m with
  | zero => simp [mom]
  | succ m ih => rw [mom_succ, mul_add, ih, pow_succ]; ring
lemma mom1 (b : ℤ) (m : ℕ) :
    (b-1)*mom b m 1 = ((m:ℤ)-1)*b^m - mom b m 0 + 1 := by
  induction m with
  | zero => simp [mom]
  | succ m ih => rw [mom_succ, mul_add, ih, mom_succ, pow_succ, Nat.cast_succ]; ring
lemma mom2 (b : ℤ) (m : ℕ) :
    (b-1)*mom b m 2 = ((m:ℤ)-1)^2*b^m - 2*mom b m 1 + mom b m 0 - 1 := by
  induction m with
  | zero => simp [mom]
  | succ m ih => rw [mom_succ, mul_add, ih, mom_succ b m 1, mom_succ b m 0, pow_succ, Nat.cast_succ]; ring
lemma mom_scaled (b : ℤ) (n : ℕ) :
    den b * mom b (n+1) 0 = nu0 b (b^(n+1)) ∧
    den b * mom b (n+1) 1 = nu1 b (b^(n+1)) n ∧
    den b * mom b (n+1) 2 = nu2 b (b^(n+1)) n := by
  have h0 := mom0 b (n+1)
  have h1 := mom1 b (n+1)
  have h2 := mom2 b (n+1)
  push_cast at h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> simp only [den, nu0, nu1, nu2]
  · linear_combination (b-1)^2*h0
  · linear_combination (b-1)^2*h1-(b-1)*h0
  · linear_combination (b-1)^2*h2-2*(b-1)*h1+(b+1)*h0

def combo {R : Type*} [CommRing R] (n a0 a1 a2 b0 b1 b2 c0 c1 c2 : R) : R :=
  (a2*b0 + a0*b2 + a0*b0 + 2*a1*b1 + 2*a1*b0 + 2*a0*b1)*c2 -
  2*n*(a1*b0 + a0*b1 + a0*b0)*c1 + n^2*a0*b0*c0
def codeEq {R : Type*} [CommRing R] (n q q1 q2 q3 z : R) : R :=
  den (q^2)*den q1*den q2*z - (q-1)*combo n
    (nu0 (q^2) q1) (nu1 (q^2) q1 n) (nu2 (q^2) q1 n)
    (nu0 q1 q2) (nu1 q1 q2 n) (nu2 q1 q2 n)
    (nu0 q2 q3) (nu1 q2 q3 n) (nu2 q2 q3 n)
def cube (m : ℕ) (f : ℕ → ℕ → ℕ → ℤ) : ℤ := ∑ c ∈ range m, ∑ b ∈ range m, ∑ a ∈ range m, f a b c
lemma cube_add (m : ℕ) (f g : ℕ → ℕ → ℕ → ℤ) :
    cube m (fun a b c => f a b c + g a b c) = cube m f + cube m g := by simp [cube, sum_add_distrib]
lemma cube_sub (m : ℕ) (f g : ℕ → ℕ → ℕ → ℤ) :
    cube m (fun a b c => f a b c - g a b c) = cube m f - cube m g := by simp [cube, sum_sub_distrib]
lemma cube_mul (m : ℕ) (p : ℤ) (f : ℕ → ℕ → ℕ → ℤ) :
    cube m (fun a b c => p*f a b c) = p*cube m f := by simp [cube, mul_sum]
lemma cube_pure (m : ℕ) (f g h : ℕ → ℤ) :
    cube m (fun a b c => (f a*g b)*h c) = (∑ a ∈ range m, f a)*(∑ b ∈ range m, g b)*(∑ c ∈ range m, h c) := by
  simp only [cube, ← sum_mul, ← mul_sum]
lemma cube_combo (n : ℕ) (x y z : ℤ) :
    cube (n+1) (fun a b c => x^a*y^b*z^c*(((a:ℤ)+b+1)*c-n)^2) =
      combo (n:ℤ) (mom x (n+1) 0) (mom x (n+1) 1) (mom x (n+1) 2)
        (mom y (n+1) 0) (mom y (n+1) 1) (mom y (n+1) 2)
        (mom z (n+1) 0) (mom z (n+1) 1) (mom z (n+1) 2) := by
  let F (r s t a b c : ℕ) : ℤ := (x^a*(a:ℤ)^r)*(y^b*(b:ℤ)^s)*(z^c*(c:ℤ)^t)
  have hf (r s t : ℕ) : cube (n+1) (F r s t) = mom x (n+1) r * mom y (n+1) s * mom z (n+1) t := cube_pure _ _ _ _
  calc
    _ = cube (n+1) (fun a b c =>
      F 2 0 2 a b c + F 0 2 2 a b c + F 0 0 2 a b c + 2*F 1 1 2 a b c + 2*F 1 0 2 a b c + 2*F 0 1 2 a b c -
      (2*(n:ℤ))*(F 1 0 1 a b c + F 0 1 1 a b c + F 0 0 1 a b c) + (n:ℤ)^2*F 0 0 0 a b c) := by
        congr 1; funext a b c; dsimp [F]; ring
    _ = _ := by simp only [cube_add, cube_sub, cube_mul, hf, combo]; ring
lemma code_combo (n q : ℕ) (hq : 1 < q) :
    (code n q : ℤ) = (q-1:ℤ)*combo (n:ℤ)
      (mom (q^2) (n+1) 0) (mom (q^2) (n+1) 1) (mom (q^2) (n+1) 2)
      (mom ((q^2)^(n+1)) (n+1) 0) (mom ((q^2)^(n+1)) (n+1) 1) (mom ((q^2)^(n+1)) (n+1) 2)
      (mom (((q^2)^(n+1))^(n+1)) (n+1) 0) (mom (((q^2)^(n+1))^(n+1)) (n+1) 1) (mom (((q^2)^(n+1))^(n+1)) (n+1) 2) := by
  rw [← cube_combo]
  unfold code enc cube
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro a ha
  rw [← Int.abs_eq_natAbs, sq_abs]
  ring
lemma combo_scale {R : Type*} [CommRing R] (n x y z a0 a1 a2 b0 b1 b2 c0 c1 c2 : R) :
    combo n (x*a0) (x*a1) (x*a2) (y*b0) (y*b1) (y*b2) (z*c0) (z*c1) (z*c2) =
      x*y*z*combo n a0 a1 a2 b0 b1 b2 c0 c1 c2 := by unfold combo; ring
lemma code_spec (n q : ℕ) (hq : 1 < q) (z : ℕ) :
    codeEq (n:ℤ) q ((q^2)^(n+1)) (((q^2)^(n+1))^(n+1)) ((((q^2)^(n+1))^(n+1))^(n+1)) z = 0 ↔ z = code n q := by
  unfold codeEq
  obtain ⟨ha,hb,hc⟩ := mom_scaled ((q:ℤ)^2) n
  obtain ⟨hd,he,hf⟩ := mom_scaled (((q:ℤ)^2)^(n+1)) n
  obtain ⟨hg,hh,hi⟩ := mom_scaled ((((q:ℤ)^2)^(n+1))^(n+1)) n
  rw [← ha, ← hb, ← hc, ← hd, ← he, ← hf, ← hg, ← hh, ← hi, combo_scale]
  rw [mul_left_comm, ← code_combo n q hq, ← mul_sub]
  have h0 : 1 < (q:ℤ)^2 := one_lt_pow₀ (by exact_mod_cast hq) (by decide)
  have h1 := one_lt_pow₀ h0 (by omega : n+1 ≠ 0)
  have h2 := one_lt_pow₀ h1 (by omega : n+1 ≠ 0)
  simp [den, sub_eq_zero, h0.ne', h1.ne', h2.ne']

def eqs {R : Type*} [CommRing R] : List R → R
  | [] => 0
  | x :: l => x^2 + eqs l
lemma eqs_nonneg (l : List ℤ) : 0 ≤ eqs l := by
  induction l with
  | nil => simp [eqs]
  | cons a l ih => exact add_nonneg (sq_nonneg a) ih
@[simp] lemma eqs_nil : eqs ([] : List ℤ) = 0 := rfl
@[simp] lemma eqs_cons (x : ℤ) (l : List ℤ) : eqs (x::l) = 0 ↔ x = 0 ∧ eqs l = 0 := by
  change x^2+eqs l=0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg x) (eqs_nonneg l)]; simp

def mzero {R : Type*} [CommRing R] (p q d v : R) : R := (p - q - d * v) * (q - p - d * v)
lemma mz_sound {p q d : ℤ} {v : ℕ} (hv : mzero p q d v = 0) : p ≡ q [ZMOD d] := by
  rw [Int.modEq_iff_dvd]
  unfold mzero at hv
  rcases mul_eq_zero.mp hv with h | h
  · exact ⟨-(v : ℤ), by linarith⟩
  · exact ⟨v, by linarith⟩
lemma mz_fill {p q d : ℤ} (h : p ≡ q [ZMOD d]) : ∃ v : ℕ, mzero p q d v = 0 := by
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp h
  use v.natAbs
  unfold mzero
  apply mul_eq_zero.mpr
  rcases Int.natAbs_eq v with he | he <;> rw [he] at hv
  · right; linarith
  · left; linarith
lemma nmz_sound {p q d v : ℕ} (hv : mzero (p : ℤ) q d v = 0) : p ≡ q [MOD d] :=
  Int.natCast_modEq_iff.mp (mz_sound hv)
lemma nmz_fill {p q d : ℕ} (h : p ≡ q [MOD d]) : ∃ v : ℕ, mzero (p : ℤ) q d v = 0 := mz_fill (Int.natCast_modEq_iff.mpr h)

def pEq {R : Type*} [CommRing R] (a x y : R) : R := x^2 - (a^2-1)*y^2 - 1
lemma pell_z {a x y : ℕ} (ha : 1 < a) :
    x * x - (a * a - 1) * y * y = 1 ↔ pEq (a : ℤ) x y = 0 := by
  refine (Pell.isPell_nat (x := x) (y := y) ha).symm.trans ?_
  change (x : ℤ)*x - ((a*a-1 : ℕ):ℤ)*y*y = 1 ↔ _
  rw [Int.ofNat_sub (Nat.one_le_iff_ne_zero.mpr (by positivity)), Int.natCast_mul]
  unfold pEq
  constructor <;> intro h <;> linear_combination h
lemma pellBound_exists {w : ℕ} (hw : 0 < w) :
    ∃ a z : ℕ, (w+1)^w ≤ a ∧ 1 < a ∧ pEq (↑w+1 : ℤ) a ((w:ℤ)*z) = 0 := by
  have h : 1 < w+1 := by omega
  obtain ⟨z, hz⟩ : w ∣ Pell.yn h w :=
    Nat.modEq_zero_iff_dvd.mp ((Pell.yn_modEq_a_sub_one h w).trans (by simp))
  refine ⟨Pell.xn h w, z, Pell.xn_ge_a_pow h w, Pell.strictMono_x h hw, ?_⟩
  have hh := (pell_z h).mp (Pell.pell_eq h w)
  rw [hz] at hh
  exact_mod_cast hh
lemma pellBound_ge {w a z : ℕ} (hw : 0 < w) (ha : 1 < a)
    (h : pEq (↑w+1 : ℤ) a ((w:ℤ)*z) = 0) : (w+1)^w ≤ a := by
  have hw1 : 1 < w+1 := by omega
  have h' : a*a - ((w+1)*(w+1)-1)*(w*z)*(w*z) = 1 := (pell_z hw1).mpr (by exact_mod_cast h)
  obtain ⟨j, hx, hy⟩ := Pell.eq_pell hw1 h'
  have hj : 0 < j := by by_contra! hj; simp [Nat.eq_zero_of_le_zero hj] at hx; omega
  have hwj : w ≤ j := Nat.le_of_dvd hj (Nat.modEq_zero_iff_dvd.mp
    ((Pell.yn_modEq_a_sub_one hw1 j).symm.trans (Nat.modEq_zero_iff_dvd.mpr ⟨z, by simpa using hy.symm⟩)))
  rw [hx]
  exact (Nat.pow_le_pow_right (by omega) hwj).trans (Pell.xn_ge_a_pow hw1 j)

def core {R : Type*} [CommRing R] (a k : R) (z : Fin 14 → R) : R :=
  let x := z 0; let y := z 1; let u := z 2; let v := z 3; let s := z 4; let t := z 5
  let b := z 6 + 2
  eqs [y-k-z 7, eqs [x-1,y] * eqs [pEq a x y, pEq a u v, pEq b s t, v-1-z 8,
     b-1-4*y*z 9, mzero b a u (z 10), v-y^2*z 11,
     mzero s x u (z 12), mzero t k (4*y) (z 13)]]
lemma core_sound {a k : ℕ} (ha : 1 < a) (z : Fin 14 → ℕ)
    (h : core (a:ℤ) k (fun i => (z i : ℤ)) = 0) : Pell.xn ha k = z 0 ∧ Pell.yn ha k = z 1 := by
  simp only [core, eqs_cons, eqs_nil, and_true, mul_eq_zero] at h
  have hky : k ≤ z 1 := by omega
  apply (show (∃ a1 : 1 < a, Pell.xn a1 k = z 0 ∧ Pell.yn a1 k = z 1) → _ from fun ⟨_, h⟩ => h)
  apply Pell.matiyasevic.mpr
  refine ⟨ha,hky,?_⟩
  rcases h.2 with hh | hh
  · left; constructor <;> omega
  · rcases hh with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
    let b := z 6+2
    have hb : 1 < b := by dsimp [b]; omega
    have hbm : b ≡ 1 [MOD 4*z 1] := by
      apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(z 9 : ℤ), ?_⟩
      push_cast [b]
      linear_combination -h4
    refine Or.inr ⟨z 2,z 3,z 4,z 5,b,(pell_z ha).mpr h0,(pell_z ha).mpr h1,
      (pell_z hb).mpr (by simpa [b] using h2), hb, hbm, nmz_sound (by simpa [b] using h5),
      by omega, ⟨z 11, ?_⟩, nmz_sound h7, nmz_sound (by push_cast; exact h8)⟩
    zify
    linear_combination h6
lemma core_fill {a k : ℕ} (ha : 1 < a) :
    ∃ z : Fin 14 → ℕ, z 0 = Pell.xn ha k ∧ z 1 = Pell.yn ha k ∧
      core (a:ℤ) k (fun i => (z i : ℤ)) = 0 := by
  let x := Pell.xn ha k
  let y := Pell.yn ha k
  obtain ⟨_, hk, h⟩ := Pell.matiyasevic.mp (show ∃ a1 : 1 < a, Pell.xn a1 k = x ∧ Pell.yn a1 k = y from ⟨ha,rfl,rfl⟩)
  rcases h with ⟨hx, hy⟩ | ⟨u,v,s,t,b,h0,h1,h2,hb,hbm,hba,hv,hyv,hsx,htk⟩
  · refine ⟨![x,y,0,0,0,0,0,y-k,0,0,0,0,0,0], rfl,rfl,?_⟩
    simp [core, hx, hy, show k = 0 by omega]
  · obtain ⟨j,hj⟩ := nmz_fill hba
    obtain ⟨l,hl⟩ := nmz_fill hsx
    obtain ⟨m,hm⟩ := nmz_fill htk
    obtain ⟨p,hp⟩ := hyv
    have hq : 4*y ∣ b-1 := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.ofNat_sub (by omega : 1 ≤ b)]
      exact (Int.natCast_modEq_iff.mpr hbm.symm).dvd
    obtain ⟨q,hq⟩ := hq
    refine ⟨![x,y,u,v,s,t,b-2,y-k,v-1,q,j,p,l,m], rfl,rfl,?_⟩
    have hb' : (↑(b-2 : ℕ):ℤ)+2=b := by omega
    simp only [core, Matrix.cons_val, hb', eqs_cons, eqs_nil, and_true, mul_eq_zero]
    refine ⟨by omega, Or.inr ⟨(pell_z ha).mp h0,(pell_z ha).mp h1,(pell_z hb).mp h2,
      by omega, ?_, hj, ?_, hl, by push_cast at hm; exact hm⟩⟩
    · zify [show 1 ≤ b by omega] at hq; linear_combination hq
    · zify at hp; linear_combination hp

def modulus {R : Type*} [CommRing R] (a b : R) : R := 2*a*b-b^2-1
def powTest {R : Type*} [CommRing R] (a b o x y : R) (v : Fin 2 → R) : R :=
  eqs [modulus a b - o - 1 - v 0, mzero x (y*(a-b)+o) (modulus a b) (v 1)]
lemma pow_lt_modulus {w a b k : ℕ} (hw : 0 < w) (hb : 0 < b) (hbw : b ≤ w) (hkw : k ≤ w)
    (ha : (w+1)^w ≤ a) : (↑(b^k) : ℤ) < modulus (a:ℤ) b := by
  have ht : b^k < a := (Nat.pow_le_pow_right hb hkw).trans_lt
    ((Nat.pow_lt_pow_left (by omega : b < w+1) hw.ne').trans_le ha)
  have hb' : b < a := lt_of_lt_of_le (by omega : b < w+1) ((Nat.le_self_pow hw.ne' (w+1)).trans ha)
  have h₁ : (0:ℤ) ≤ ((b:ℤ)-1)*(2*a-b) := mul_nonneg (by omega) (by omega)
  have hab : (b:ℤ)+1 ≤ a := by omega
  unfold modulus
  have ht' : (↑(b^k):ℤ) < a := by exact_mod_cast ht
  nlinarith
lemma pell_pow_mod {a b k : ℕ} (ha : 1 < a) :
    (Pell.xn ha k : ℤ) ≡ (Pell.yn ha k : ℤ)*(a-b)+(↑(b^k):ℤ) [ZMOD modulus (a:ℤ) b] := by
  apply Int.modEq_iff_dvd.mpr
  simpa [modulus, pow_two, Pell.xz, Pell.yz] using Pell.x_sub_y_dvd_pow ha b k
lemma powTest_sound {a b k o : ℕ} (ha : 1 < a) (hb : (↑(b^k):ℤ) < modulus (a:ℤ) b)
    (v : Fin 2 → ℕ) (h : powTest (a:ℤ) b o (Pell.xn ha k) (Pell.yn ha k) (fun i => (v i:ℤ)) = 0) : b^k = o := by
  simp only [powTest, eqs_cons, eqs_nil, and_true] at h
  have hh := (pell_pow_mod (b := b) (k := k) ha).symm.trans (mz_sound h.2)
  have hm := Int.ModEq.add_left_cancel' ((Pell.yn ha k:ℤ)*(a-b)) hh
  change (↑(b^k):ℤ) % modulus (a:ℤ) b = (o:ℤ) % modulus (a:ℤ) b at hm
  rw [Int.emod_eq_of_lt (by positivity) hb, Int.emod_eq_of_lt (by positivity) (by omega)] at hm
  exact_mod_cast hm
lemma powTest_fill {a b k : ℕ} (ha : 1 < a) (hb : (↑(b^k):ℤ) < modulus (a:ℤ) b) :
    ∃ v : Fin 2 → ℕ, powTest (a:ℤ) b (↑(b^k):ℤ) (Pell.xn ha k) (Pell.yn ha k) (fun i => (v i:ℤ)) = 0 := by
  obtain ⟨j,hj⟩ := mz_fill (pell_pow_mod (b := b) (k := k) ha)
  refine ⟨![(modulus (a:ℤ) b - ↑(b^k) - 1).toNat,j], ?_⟩
  simp only [powTest, Matrix.cons_val, eqs_cons, eqs_nil, and_true]
  exact ⟨by omega, hj⟩

def grp : Fin 8 → Fin 4 := ![0,1,1,1,2,2,2,3]
def ep {R : Type*} [Semiring R] (n : R) (v : Fin 19 → R) : Fin 4 → R := ![width n,n+1,v 4,v 8]
def bs {R : Type*} [Semiring R] (v : Fin 19 → R) : Fin 8 → R := ![2,(v 0)^2,v 1,v 2,2,rad (v 5),1+rad (v 5),2]
def out {R : Type*} (v : Fin 19 → R) : Fin 8 → R := ![v 0,v 1,v 2,v 3,v 5,v 6,v 7,v 9]
def bw {R : Type*} [Semiring R] (n : R) (v : Fin 19 → R) : R := 1+(∑ j, bs v j)+(∑ i, ep n v i)+v 16
def powFacts (n : ℕ) (v : Fin 19 → ℕ) : Prop := ∀ j, bs v j ^ ep n v (grp j) = out v j

def datum {R : Type*} [CommRing R] (c n : R) (v : Fin 19 → R) : R :=
  let L := rad (v 5)
  eqs [codeEq n (v 0) (v 1) (v 2) (v 3) (v 4), v 8 + width n * c - width n * (n+1)^3,
    (v 7)^2-(v 12+v 6*(v 10+L*v 13)), v 6-v 12-1-v 14, L-v 10-1-v 15, v 10-v 9*(2*v 11+1)]
lemma extract_nat {N S B D lo hi : ℕ} (hS : 0 < S) (hlo : lo < S) (hD : D < B)
    (h : N = lo+S*(D+B*hi)) : N / S % B = D := by
  rw [h, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hlo, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hD]
lemma extract_fill (N S B : ℕ) (hS : 0 < S) (hB : 0 < B) :
    ∃ lo hi : ℕ, lo < S ∧ N/S%B < B ∧ N = lo+S*(N/S%B+B*hi) := by
  exact ⟨N%S,N/S/B,Nat.mod_lt _ hS,Nat.mod_lt _ hB, by rw [Nat.mod_add_div, Nat.mod_add_div]⟩
set_option maxHeartbeats 1000000 in
lemma datum_spec (c n : ℕ) (hn : 0 < n) :
    (∃ v : Fin 19 → ℕ, powFacts n v ∧ datum (c:ℤ) (n:ℤ) (fun i => (v i:ℤ)) = 0) ↔ c = ∑ d ∈ n.divisors,d := by
  constructor
  · rintro ⟨v,hp,hd⟩
    simp only [datum, eqs_cons, eqs_nil, and_true] at hd
    obtain ⟨hcode,hwt,hN,hlo,hC,hodd⟩ := hd
    have hw : 0 < width n := by unfold width; positivity
    have hq : 2^width n = v 0 := by simpa [bs,ep,out,grp] using hp 0
    have h1 : ((v 0)^2) ^ (n+1) = v 1 := by simpa [bs,ep,out,grp] using hp 1
    have h2 : (v 1)^(n+1) = v 2 := by simpa [bs,ep,out,grp] using hp 2
    have h3 : (v 2)^(n+1) = v 3 := by simpa [bs,ep,out,grp] using hp 3
    have h5 : 2^(v 4) = v 5 := by simpa [bs,ep,out,grp] using hp 4
    have h6 : rad (v 5) ^ (v 4) = v 6 := by simpa [bs,ep,out,grp] using hp 5
    have h7 : (1+rad (v 5))^(v 4) = v 7 := by simpa [bs,ep,out,grp] using hp 6
    have h9 : 2^(v 8) = v 9 := by simpa [bs,ep,out,grp] using hp 7
    have hq' : 1 < v 0 := hq ▸ one_lt_pow₀ (by decide) hw.ne'
    have hid : v 4 = code n (v 0) := by
      apply (code_spec n (v 0) hq' (v 4)).mp
      have hz1 : (((v 0:ℤ)^2)^(n+1)) = v 1 := by exact_mod_cast h1
      have hz2 : ((v 1:ℤ)^(n+1)) = v 2 := by exact_mod_cast h2
      have hz3 : ((v 2:ℤ)^(n+1)) = v 3 := by exact_mod_cast h3
      rwa [hz1, hz2, hz3]
    have hN' : (1+rad (2^v 4))^(2*v 4) = v 12+v 6*(v 10+rad (2^v 4)*v 13) := by
      rw [h5, mul_comm 2 (v 4), pow_mul, h7]
      unfold rad at hN ⊢
      exact_mod_cast eq_of_sub_eq_zero hN
    have hLo' : v 12 < v 6 := by omega
    have hC' : v 10 < rad (2^v 4) := by
      rw [h5]
      have cast_rad : (↑(rad (v 5)) : ℤ) = rad (v 5:ℤ) := by simp [rad]
      omega
    have hchoose : (2*v 4).choose (v 4) = v 10 := by
      rw [← h5] at h6
      rw [← choose_get, h6]
      exact extract_nat (by omega) hLo' hC' hN'
    have hk : v 8 = wt (v 4) := (choose_spec _ _).mp ⟨v 11, by rw [hchoose,h9]; exact_mod_cast eq_of_sub_eq_zero hodd⟩
    have hw' := code_weight n hn
    rw [hq, ← hid, ← hk] at hw'
    have he : v 8 + width n*c = width n*(n+1)^3 := by
      unfold width at hwt ⊢
      exact_mod_cast eq_of_sub_eq_zero hwt
    exact Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel (he.trans hw'.symm))
  · intro hc
    let q : ℕ := 2^width n
    let r := (q^2)^(n+1)
    let s := r^(n+1)
    let t := s^(n+1)
    let x := code n q
    let p : ℕ := 2^x
    let L := rad p
    let S := L^x
    let T := (1+L)^x
    let k := wt x
    let C := (2*x).choose x
    obtain ⟨d,hd⟩ := (choose_spec x k).mpr rfl
    have hS : 0 < S := by dsimp [S,L,rad,p]; positivity
    have hL : 0 < L := by dsimp [L,rad,p]; positivity
    have ht : T^2 / S % L = C := by
      dsimp [T,S,L,p,C]; rw [← pow_mul, mul_comm x 2]; exact choose_get x
    obtain ⟨lo,hi,hlo,hC,hN⟩ := extract_fill (T^2) S L hS hL
    rw [ht] at hC hN
    refine ⟨![q,r,s,t,x,p,S,T,k,2^k,C,d,lo,hi,S-lo-1,L-C-1,0,0,0], ?_, ?_⟩
    · intro j; fin_cases j <;> simp [bs,ep,out,grp,q,r,s,t,p,S,T,L]
    · simp only [datum, Matrix.cons_val, eqs_cons, eqs_nil, and_true]
      have hq : 1 < q := one_lt_pow₀ (by decide) (by unfold width; positivity)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [r,s,t] using (code_spec n q hq x).mpr rfl
      · have hw := code_weight n hn
        rw [← hc] at hw
        have hw' : k+width n*c=width n*(n+1)^3 := hw
        apply sub_eq_zero.mpr
        unfold width at hw' ⊢
        exact_mod_cast hw'
      · apply sub_eq_zero.mpr
        dsimp [L] at hN
        unfold rad at hN ⊢
        exact_mod_cast hN
      · omega
      · have he : (↑L : ℤ) = rad (p:ℤ) := by simp [L, rad]
        omega
      · exact sub_eq_zero.mpr (by exact_mod_cast hd)

lemma pow_pos_all {n : ℕ} {v : Fin 19 → ℕ}
    (h : ∀ j, 0 < bs v j → bs v j ^ ep n v (grp j) = out v j) : ∀ j, 0 < bs v j := by
  have hq : 0 < v 0 := by
    have h0 := h 0 (by change 0 < (2:ℕ); decide)
    simp [bs, out, ep, grp] at h0
    rw [← h0]; positivity
  have hr : 0 < v 1 := by
    have h1 := h 1 (by simp [bs, hq])
    simp [bs,out,ep,grp] at h1
    rw [← h1]; positivity
  have hs : 0 < v 2 := by
    have h2 := h 2 (by simp [bs, hr])
    simp [bs,out,ep,grp] at h2
    rw [← h2]; positivity
  have hp : 0 < v 5 := by
    have h4 := h 4 (by change 0 < (2:ℕ); decide)
    simp [bs,out,ep,grp] at h4
    rw [← h4]; positivity
  intro j
  fin_cases j <;> simp [bs,rad,hq,hr,hs,hp]

lemma map_eqs {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : List R) :
    f (eqs l) = eqs (l.map f) := by
  induction l with
  | nil => simp [eqs]
  | cons x l ih => simp [eqs,ih]
lemma map_ep {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : R) (v : Fin 19 → R) (i : Fin 4) :
    f (ep n v i) = ep (f n) (fun i => f (v i)) i := by fin_cases i <;> simp [ep,width,map_ofNat]
lemma map_bs {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (v : Fin 19 → R) (j : Fin 8) :
    f (bs v j) = bs (fun i => f (v i)) j := by fin_cases j <;> simp [bs,rad,map_ofNat]
lemma map_out {R S : Type*} (f : R → S) (v : Fin 19 → R) (j : Fin 8) :
    f (out v j) = out (fun i => f (v i)) j := by fin_cases j <;> simp [out]
lemma map_bw {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : R) (v : Fin 19 → R) :
    f (bw n v) = bw (f n) (fun i => f (v i)) := by simp [bw,map_bs,map_ep]
lemma bw_pos (n : ℕ) (v : Fin 19 → ℕ) : 0 < bw n v := by unfold bw; omega
lemma bw_base (n : ℕ) (v : Fin 19 → ℕ) (j : Fin 8) : bs v j ≤ bw n v := by
  have hh : bs v j ≤ ∑ j, bs v j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  unfold bw; omega
lemma bw_exp (n : ℕ) (v : Fin 19 → ℕ) (i : Fin 4) : ep n v i ≤ bw n v := by
  have hh : ep n v i ≤ ∑ i, ep n v i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold bw; omega
lemma sum_sq_zero {ι : Type*} [Fintype ι] (g : ι → ℤ) : (∑ i, g i^2) = 0 ↔ ∀ i, g i = 0 := by
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i))]; simp

def cert {R : Type*} [CommRing R] (c n : R) (v : Fin 19 → R) (g : Fin 4 → Fin 14 → R) (h : Fin 8 → Fin 2 → R) : R :=
  let a := v 17+2
  let w := bw n v
  eqs [datum c n v, pEq (w+1) a (w*v 18),
    ∑ i, (core a (ep n v i) (g i))^2,
    ∑ j, (powTest a (bs v j) (out v j) (g (grp j) 0) (g (grp j) 1) (h j))^2]

set_option maxHeartbeats 1000000 in
lemma map_cert {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c n : R)
    (v : Fin 19 → R) (g : Fin 4 → Fin 14 → R) (h : Fin 8 → Fin 2 → R) :
    f (cert c n v g h) = cert (f c) (f n) (fun i => f (v i)) (fun i j => f (g i j)) (fun i j => f (h i j)) := by
  simp only [cert, datum, codeEq, den, nu0, nu1, nu2, combo, width, rad, pEq, core, mzero, powTest, modulus,
    map_eqs, List.map_cons, List.map_nil, map_sum, map_pow, map_add, map_mul, map_sub, map_one, map_ofNat, map_bw,
    map_ep, map_bs, map_out]

lemma bw_cast (n : ℕ) (v : Fin 19 → ℕ) : (↑(bw n v):ℤ) = bw (n:ℤ) (fun i => (v i:ℤ)) := map_bw (Nat.castRingHom ℤ) n v
lemma ep_cast (n : ℕ) (v : Fin 19 → ℕ) (i : Fin 4) : (↑(ep n v i):ℤ) = ep (n:ℤ) (fun i => (v i:ℤ)) i := map_ep (Nat.castRingHom ℤ) n v i
lemma bs_cast (v : Fin 19 → ℕ) (j : Fin 8) : (↑(bs v j):ℤ) = bs (fun i => (v i:ℤ)) j := map_bs (Nat.castRingHom ℤ) v j
lemma out_cast (v : Fin 19 → ℕ) (j : Fin 8) : (↑(out v j):ℤ) = out (fun i => (v i:ℤ)) j := map_out (fun k : ℕ => (k:ℤ)) v j
lemma acast (k : ℕ) : (k:ℤ)+2 = (↑(k+2 : ℕ):ℤ) := (Nat.cast_add k 2).symm

set_option maxHeartbeats 1000000 in
lemma cert_spec (c n : ℕ) (hn : 0 < n) :
    (∃ (v : Fin 19 → ℕ) (g : Fin 4 → Fin 14 → ℕ) (h : Fin 8 → Fin 2 → ℕ),
      cert (c:ℤ) (n:ℤ) (fun i => (v i:ℤ)) (fun i j => (g i j:ℤ)) (fun i j => (h i j:ℤ)) = 0) ↔
       c = ∑ d ∈ n.divisors,d := by
  constructor
  · rintro ⟨v,g,h,hc⟩
    simp only [cert,eqs_cons,eqs_nil,and_true,sum_sq_zero,← bw_cast,← ep_cast,← bs_cast,← out_cast,acast] at hc
    have ha : 1 < v 17+2 := by omega
    obtain ⟨hd,hbound,hcore,htest⟩ := hc
    have hB := pellBound_ge (bw_pos n v) ha hbound
    have hpow (j : Fin 8) (hb : 0 < bs v j) : bs v j ^ ep n v (grp j) = out v j := by
      obtain ⟨hx,hy⟩ := core_sound ha (g (grp j)) (hcore (grp j))
      have ht := htest j
      rw [← hx, ← hy] at ht
      exact powTest_sound ha (pow_lt_modulus (bw_pos n v) hb (bw_base n v j) (bw_exp n v (grp j)) hB) (h j) ht
    exact (datum_spec c n hn).mp ⟨v,fun j => hpow j (pow_pos_all hpow j),hd⟩
  · intro hs
    obtain ⟨v,hpow,hd⟩ := (datum_spec c n hn).mpr hs
    let w := bw n v
    obtain ⟨a,z,hB,ha,hbound⟩ := pellBound_exists (bw_pos n v)
    choose g hg0 hg1 hg using fun i : Fin 4 => core_fill (k := ep n v i) ha
    have htests (j : Fin 8) : ∃ h : Fin 2 → ℕ,
        powTest (a:ℤ) (↑(bs v j):ℤ) (↑(out v j):ℤ) (g (grp j) 0:ℤ) (g (grp j) 1:ℤ) (fun i => (h i:ℤ)) = 0 := by
      rw [hg0,hg1,← hpow j]
      exact powTest_fill ha (pow_lt_modulus (bw_pos n v) (pow_pos_all (fun j _ => hpow j) j) (bw_base n v j) (bw_exp n v (grp j)) hB)
    choose h hh using htests
    let V (i : Fin 19) := if i = 17 then a-2 else if i = 18 then z else v i
    have he1 : V 17+2 = a := by simp [V]; omega
    have he2 : V 18 = z := by simp [V]
    have he3 : ep n V = ep n v := by funext i; fin_cases i <;> simp [ep,V]
    have he4 : bs V = bs v := by funext i; fin_cases i <;> simp [bs,V]
    have he5 : out V = out v := by funext i; fin_cases i <;> simp [out,V]
    have he6 : bw n V = w := by simp [bw,w,he3,he4,V]
    refine ⟨V,g,h,?_⟩
    simp only [cert,eqs_cons,eqs_nil,and_true,sum_sq_zero,← bw_cast,← ep_cast,← bs_cast,← out_cast,acast]
    rw [he1,he2,he3,he4,he5,he6]
    refine ⟨?_,hbound,hg,hh⟩
    simpa [datum,V] using hd

abbrev Ix := Fin 19 ⊕ ((Fin 4 × Fin 14) ⊕ (Fin 8 × Fin 2))
lemma emb_exists : ∃ e : Ix → Fin 100, Function.Injective e := by
  have hc : Fintype.card Ix ≤ 100 := by norm_num [Ix, Fintype.card_sum, Fintype.card_prod]
  exact ⟨fun j => Fin.castLE hc (Fintype.equivFin Ix j), (Fin.castLE_injective hc).comp (Fintype.equivFin Ix).injective⟩
end OMA.ShortSigma

open OMA.ShortSigma MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_291045.main := by
  classical
  obtain ⟨e,he⟩ := emb_exists
  let X' (i : Ix) : MvPolynomial (Fin 102) ℤ := X (e i).succ.succ
  let p := cert (X 0) (X 1) (fun i => X' (.inl i)) (fun i j => X' (.inr (.inl (i,j)))) (fun i j => X' (.inr (.inr (i,j))))
  refine ⟨p,?_⟩
  intro c n hn
  have hev (x : Fin 100 → ℕ) :
      eval (Fin.cons (c:ℤ) (Fin.cons (n:ℤ) (fun i => (x i:ℤ)))) p =
        cert (c:ℤ) (n:ℤ) (fun i => (x (e (.inl i)):ℤ))
          (fun i j => (x (e (.inr (.inl (i,j)))):ℤ)) (fun i j => (x (e (.inr (.inr (i,j)))):ℤ)) := by
    simp only [p, map_cert, eval_X, X', Fin.cons_zero, Fin.cons_succ]
    rfl
  constructor
  · intro hc
    obtain ⟨v,g,h,hp⟩ := (cert_spec c n hn).mpr hc
    let u : Ix → ℕ := Sum.elim v (Sum.elim (fun ij => g ij.1 ij.2) (fun ij => h ij.1 ij.2))
    refine ⟨Function.extend e u (fun _ => 0),?_⟩
    simpa only [hev,he.extend_apply,u,Sum.elim_inl,Sum.elim_inr] using hp
  · rintro ⟨x,hx⟩
    rw [hev] at hx
    exact (cert_spec c n hn).mp ⟨_,_,_,hx⟩
