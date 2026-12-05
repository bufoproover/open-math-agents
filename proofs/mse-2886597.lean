import OMAStatements.S_mse_2886597

namespace OMA.SquareDef
open scoped ArithmeticFunction.sigma BigOperators
open ArithmeticFunction

def G (q k : ℕ) : ℕ := ∑ i ∈ Finset.range k, q^i

lemma Gcop (q k : ℕ) : (G q (k+1)).Coprime q := by
  rw [G, geom_sum_succ]
  exact Nat.Coprime.symm (by simp)

lemma Gpar (q k : ℕ) (h : q % 2 = 1) : G q k % 2 = k % 2 := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
    have hG : G q (k+1) = q * G q k + 1 := geom_sum_succ
    rw [hG, Nat.add_mod, Nat.mul_mod, h, ih]
    omega

lemma red (b a n r : ℕ) (hn : n ≠ 0) (hcop : b.Coprime a)
    (h : b*n^2=a*r^2) : ∃ x : ℕ, b=x^2 := by
  let g := n.gcd r
  let v := n/g
  let w := r/g
  have hg : g ≠ 0 := by
    have hh : g ∣ n := Nat.gcd_dvd_left n r
    intro hz
    rw [hz, zero_dvd_iff] at hh
    exact hn hh
  have hv : v*g=n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hw : w*g=r := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : v.Coprime w := by
    change v.gcd w = 1
    apply mul_left_cancel₀ hg
    rw [← Nat.gcd_mul_left, mul_one]
    rw [mul_comm g v, mul_comm g w, hv, hw]
  have he : b*v^2=a*w^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hg)
    calc
      b*v^2*g^2 = b*(v*g)^2 := by ring
      _ = a*(w*g)^2 := by rw [hv,hw,h]
      _ = a*w^2*g^2 := by ring
  refine ⟨w,dvd_antisymm ?_ ?_⟩
  · apply hcop.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right _ _
  · apply (hc.symm.pow 2 2).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_left _ _

lemma good (q k n : ℕ) (hc : q.Coprime n)
    (hp : Nat.Perfect (q^k*n^2)) : σ 1 (q^k) * σ 1 (n^2) = 2*(q^k*n^2) := by
  rw [← isMultiplicative_sigma.map_mul_of_coprime (hc.pow k 2), sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, hp.1, two_mul]

lemma input (q t n r : ℕ) (hq : q.Prime) (hqo : q % 2 = 1) (hc : q.Coprime n)
    (hp : Nat.Perfect (q^(2*t+1)*n^2)) (hr : 2*((n:ℤ)^2) - (σ 1 (n^2) : ℤ) = (r:ℤ)^2) :
    ∃ x : ℕ, 0 < x ∧ (q:ℤ)*((q:ℤ)^t)^2-((q:ℤ)-1)*(x:ℤ)^2 = 1 := by
  let k := 2*t+1
  have hn : n ≠ 0 := by rintro rfl; simpa using hp.2
  have hqs : q^k ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hgc : (G q k).Coprime q := Gcop q (2*t)
  have hd : q^k ∣ σ 1 (n^2) := by
    apply ((Gcop q k).symm.pow_left k).dvd_of_dvd_mul_left
    change q^k ∣ G q (k+1) * σ 1 (n^2)
    have hh := good q k n hc hp
    rw [sigma_one_apply_prime_pow hq] at hh
    change G q (k+1) * σ 1 (n^2) = _ at hh
    rw [hh]
    exact ⟨2*n^2, by ring⟩
  obtain ⟨c,hc'⟩ := hd
  have hprod : G q (k+1)*c = 2*n^2 := by
    have hh := good q k n hc hp
    rw [sigma_one_apply_prime_pow hq, hc'] at hh
    change G q (k+1)*(q^k*c) = _ at hh
    apply mul_left_cancel₀ hqs
    calc
      q^k*(G q (k+1)*c) = G q (k+1)*(q^k*c) := by ring
      _ = 2*(q^k*n^2) := hh
      _ = q^k*(2*n^2) := by ring
  have hsum : G q (k+1) = q^k + G q k := geom_sum_succ'
  have hsq : G q k * c = r^2 := by
    have hcZ : (σ 1 (n^2) : ℤ) = (q:ℤ)^k * (c:ℤ) := by exact_mod_cast hc'
    have hprodZ : (q:ℤ)^k * (c:ℤ) + (G q k : ℤ)*(c:ℤ) = 2*(n:ℤ)^2 := by
      rw [hsum, Nat.add_mul] at hprod
      exact_mod_cast hprod
    have hZ : (G q k : ℤ)*(c:ℤ) = (r:ℤ)^2 := by
      rw [hcZ] at hr
      linarith only [hprodZ,hr]
    exact_mod_cast hZ
  have he : 2 ∣ G q (k+1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Gpar q (k+1) hqo]
    change (2*t+1+1)%2=0
    omega
  obtain ⟨a,ha⟩ := he
  have hAC : a*c = n^2 := by rw [ha, mul_assoc] at hprod; omega
  have hab : (G q k).Coprime a := by
    apply Nat.coprime_of_dvd'
    intro p hp hb hpa
    have H : p ∣ q^k + G q k := by rw [← hsum, ha]; exact dvd_mul_of_dvd_right hpa _
    have H' : p ∣ q^k := by simpa using Nat.dvd_sub H hb
    have hpq := Nat.prime_eq_prime_of_dvd_pow hp hq H'
    subst p
    exact False.elim ((hq.dvd_iff_not_coprime.mp hb) hgc.symm)
  have hEq : G q k*n^2=a*r^2 := by rw [← hAC, ← hsq]; ring
  obtain ⟨x,hx⟩ := red (G q k) a n r hn hab hEq
  have hb0 : G q k ≠ 0 := by
    change G q (2*t+1) ≠ 0
    rw [G, geom_sum_succ]
    omega
  have hx0 : 0 < x := by
    by_contra! H
    have h : x = 0 := by omega
    exact hb0 (by simpa [h] using hx)
  have hg : (∑ i ∈ Finset.range k, (q:ℤ)^i) = (x:ℤ)^2 := by exact_mod_cast hx
  refine ⟨x,hx0,?_⟩
  have hh := geom_sum_mul (q:ℤ) k
  rw [hg] at hh
  change ((x:ℤ)^2 * ((q:ℤ)-1) = (q:ℤ)^(2*t+1)-1) at hh
  rw [pow_add, show 2*t = t*2 by omega, pow_mul, pow_one] at hh
  linarith only [hh]

abbrev R (p : ℤ) := Zsqrtd (p*(p-1))
def u (p : ℤ) : R p := ⟨2*p-1, 2⟩
def f (p x y : ℤ) : R p := ⟨p*y,x⟩
def Y (p : ℤ) (j : ℕ) : ℤ := ((u p)^j).re + (p-1)*((u p)^j).im

@[simp] lemma y0 (p : ℤ) : Y p 0 = 1 := by simp [Y]
@[simp] lemma y1 (p : ℤ) : Y p 1 = 4*p-3 := by simp [Y,u]; ring

lemma yr (p : ℤ) (j : ℕ) : Y p (j+2) = (4*p-2)*Y p (j+1) - Y p j := by
  have h : (u p)^2 = (⟨4*p-2,0⟩ : R p) * u p - 1 := by
    apply Zsqrtd.ext <;> simp [u, pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  have h' : (u p)^(j+2) = (⟨4*p-2,0⟩ : R p) * (u p)^(j+1) - (u p)^j := by
    rw [pow_add _ j 2, h, pow_succ]
    ring
  unfold Y
  rw [h']
  simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

def Z (p : ℤ) (j : ℕ) := (-1 : ℤ)^j * Y p j
def P (p i : ℤ) := (2*i+1)*(3-2*p*i*(i+1))

lemma zr (p : ℤ) (j : ℕ) : Z p (j+2) = (2-4*p)*Z p (j+1) - Z p j := by
  unfold Z
  rw [yr, pow_succ (-1 : ℤ) (j+1), pow_succ (-1 : ℤ) j]
  ring

lemma ymod (p : ℤ) (j : ℕ) : p^2 ∣ 3*Z p j-P p (j:ℤ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [Z,P]
  | one => norm_num [Z,P]; ring_nf; simp
  | more j ih ih' =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := ih'
    refine ⟨(2-4*p)*t-s+8*((j:ℤ)+1)*((j:ℤ)+2)*(2*(j:ℤ)+3),?_⟩
    rw [zr]
    push_cast at *
    unfold P at *
    linear_combination (2-4*p)*ht-hs

lemma indexDiv (p j : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (h : (p:ℤ) ∣ Y p j) : p ∣ 2*j+1 := by
  have hZ : (p:ℤ) ∣ 3*Z p j := by unfold Z; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
  have hm := dvd_trans (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)) (ymod p j)
  have hm' : (p:ℤ) ∣ P p (j:ℤ) := by
    rw [← show 3*Z p j - (3*Z p j-P p (j:ℤ)) = P p (j:ℤ) by ring]
    exact dvd_sub hZ hm
  have hn : (p:ℤ) ∣ (2*(j:ℤ)+1)*(2*p*(j:ℤ)*((j:ℤ)+1)) := by
    refine ⟨(2*(j:ℤ)+1)*2*(j:ℤ)*((j:ℤ)+1),?_⟩; ring
  have H : (p:ℤ) ∣ 3*(2*(j:ℤ)+1) := by
    rw [← show P p (j:ℤ)+(2*(j:ℤ)+1)*(2*p*(j:ℤ)*((j:ℤ)+1)) = 3*(2*(j:ℤ)+1) by unfold P; ring]
    exact dvd_add hm' hn
  have H' : p ∣ 3*(2*j+1) := by exact_mod_cast H
  exact (hp.dvd_mul.mp H').resolve_left (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)

lemma special (p a : ℕ) (hpa : p = 2*a+1) (hp5 : 5 ≤ p) : ¬ (p:ℤ)^2 ∣ Y p a := by
  intro h
  have hZ : (p:ℤ)^2 ∣ 3*Z p a := by unfold Z; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
  have hP : (p:ℤ)^2 ∣ P p (a:ℤ) := by
    rw [← show 3*Z p a - (3*Z p a-P p (a:ℤ)) = P p (a:ℤ) by ring]
    exact dvd_sub hZ (ymod p a)
  have hn : (p:ℤ)^2 ∣ 3*(p:ℤ) := by
    have hh : (p:ℤ) = 2*(a:ℤ)+1 := by exact_mod_cast hpa
    have H : P p (a:ℤ) + (p:ℤ)^2*(2*(a:ℤ)*((a:ℤ)+1)) = 3*(p:ℤ) := by
      unfold P
      linear_combination -(3-2*(p:ℤ)*(a:ℤ)*((a:ℤ)+1))*hh
    rw [← H]
    exact dvd_add hP (dvd_mul_right _ _)
  have h' : p^2 ∣ 3*p := by exact_mod_cast hn
  have := Nat.le_of_dvd (by positivity : 0 < 3*p) h'
  have H : p*3 < p*p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  nlinarith

lemma yn (p : ℤ) (j : ℕ) : ((u p)^j).re^2 - p*(p-1)*((u p)^j).im^2 = 1 := by
  have hu : (u p).norm = 1 := by rw [Zsqrtd.norm_def]; simp [u]; ring
  have hh : ((u p)^j).norm = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Zsqrtd.norm_mul, hu, ih, mul_one]
  rw [Zsqrtd.norm_def] at hh
  linear_combination hh

lemma dup (p : ℤ) (j : ℕ) :
    (u p)^(2*j+1) = (⟨2*p*(Y p j)^2-1, 2*(((u p)^j).re+p*((u p)^j).im)*Y p j⟩ : R p) := by
  let w : R p := (u p)^j
  have hn : w.re^2 - p*(p-1)*w.im^2 = 1 := yn p j
  rw [show 2*j+1 = j*2+1 by omega, pow_succ, pow_mul, pow_two]
  change w*w*u p = ⟨2*p*(w.re+(p-1)*w.im)^2-1,2*(w.re+p*w.im)*(w.re+(p-1)*w.im)⟩
  apply Zsqrtd.ext
  · simp [Zsqrtd.re_mul, Zsqrtd.im_mul, u]
    linear_combination -hn
  · simp [Zsqrtd.re_mul, Zsqrtd.im_mul, u]
    ring

lemma yd (p : ℤ) (a t : ℕ) : Y p a ∣ Y p (a+(2*a+1)*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let j := a+(2*a+1)*t
    let w : R p := (u p)^j
    have h : Y p (j+(2*a+1)) = Y p a * (2*p*Y p a*Y p j +
        (p-1)*(p*w.im+w.re)*2*(((u p)^a).re+p*((u p)^a).im)) - Y p j := by
      conv_lhs => unfold Y; rw [pow_add, dup]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      change w.re * (2*p*(Y p a)^2-1) + p*(p-1)*w.im*(2*(((u p)^a).re+p*((u p)^a).im)*Y p a) +
        (p-1)*(w.re*(2*(((u p)^a).re+p*((u p)^a).im)*Y p a) + w.im*(2*p*(Y p a)^2-1)) = _
      have hj : Y p j = w.re+(p-1)*w.im := rfl
      rw [hj]
      ring
    rw [Nat.mul_succ, ← Nat.add_assoc, h]
    exact dvd_sub (dvd_mul_right _ _) ih

lemma wp (p : ℤ) (hp : 1 < p) (j : ℕ) : 1 ≤ ((u p)^j).re ∧ 0 ≤ ((u p)^j).im := by
  induction j with
  | zero => simp
  | succ j ih =>
    let w : R p := (u p)^j
    have h₁ : 1 ≤ w.re := ih.1
    have h₂ : 0 ≤ w.im := ih.2
    have hc : 0 ≤ 2*p-1 := by omega
    rw [pow_succ]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    change 1 ≤ w.re*(2*p-1)+p*(p-1)*w.im*2 ∧ 0 ≤ w.re*2+w.im*(2*p-1)
    constructor
    · have hn : 0 ≤ p*(p-1)*w.im*2 := by positivity
      nlinarith [mul_nonneg (show 0 ≤ w.re-1 by omega) hc]
    · positivity

lemma ybig (p : ℤ) (hp : 1 < p) (j : ℕ) : p < Y p (j+1) := by
  obtain ⟨ha,hb⟩ := wp p hp j
  unfold Y
  rw [pow_succ]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  change p < (u p ^ j).re*(2*p-1) + p*(p-1)*(u p ^ j).im*2 +
    (p-1)*((u p ^ j).re*2 + (u p ^ j).im*(2*p-1))
  have hc : 0 ≤ 2*p-1 := by omega
  have ht := mul_nonneg (show 0 ≤ (u p ^ j).re-1 by omega) hc
  have h₁ : 0 ≤ p*(p-1)*(u p ^ j).im*2 := by positivity
  have h₂ : 0 ≤ (p-1)*((u p ^ j).re*2 + (u p ^ j).im*(2*p-1)) := by positivity
  linarith

lemma transform (p x y : ℤ) :
    u p * f p ((2*p-1)*x-2*p*y) ((2*p-1)*y-2*(p-1)*x) = f p x y := by
  apply Zsqrtd.ext <;> simp [u, f, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

lemma sqgt {a b : ℤ} (_hb : 0 ≤ b) (h : a^2 > b^2) (ha : 0 ≤ a) : a > b := by
  by_contra! hle
  nlinarith [mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ b+a by omega)]

lemma orbit (p : ℤ) (hp : 1 < p) (x y : ℤ) (hx : 0 < x) (hy : 0 < y)
    (he : p*y^2 - (p-1)*x^2 = 1) : ∃ j : ℕ, f p x y = u p ^ j * f p 1 1 := by
  induction hm : y.toNat using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    have hdiff : (p-1)*(x^2-y^2) = y^2-1 := by nlinarith only [he]
    by_cases hy1 : y = 1
    · have hxx : x = 1 := by
        rw [hy1] at hdiff
        rcases (mul_eq_zero.mp (show (p-1)*(x^2-1) = 0 by simpa using hdiff)) with h | h
        · omega
        · nlinarith [mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ x by omega)]
      exact ⟨0, by simp [hxx, hy1]⟩
    · have hys : 0 < y^2-1 := by nlinarith [mul_pos (show 0 < y-1 by omega) (show 0 < y+1 by omega)]
      have hxy : y < x := sqgt hy.le (by
        by_contra! hn
        have hn' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p-1 by omega) (sub_nonpos.mpr hn)
        linarith) hx.le
      have hb : (p-1)*(2*y+1) ≤ y^2-1 := by
        have hl : 0 ≤ x^2-y^2-(2*y+1) := by
          nlinarith [mul_nonneg (show 0 ≤ x-y-1 by omega) (show 0 ≤ x+y+1 by omega)]
        nlinarith only [hdiff, mul_nonneg (show 0 ≤ p-1 by omega) hl]
      have hyb : 2*p-1 ≤ y := by
        by_contra! hn
        nlinarith only [hb, hp, mul_nonpos_of_nonneg_of_nonpos hy.le (show y-(2*p-2) ≤ 0 by omega)]
      have hxb : 2*p ≤ x := by omega
      let a := (2*p-1)*x-2*p*y
      let b := (2*p-1)*y-2*(p-1)*x
      have hc : 0 ≤ 2*p-1 := by omega
      have ha : 0 < a := by
        have hi : ((2*p-1)*x)^2-(2*p*y)^2=x^2-4*p := by linear_combination -4*p*he
        have hj : 0 < x^2-4*p := by nlinarith only [hxb,hp,mul_nonneg (show 0 ≤ x-2*p by omega) (show 0 ≤ x+2*p by omega),mul_pos (show 0 < p by omega) (show 0 < p-1 by omega)]
        have hk := sqgt (show 0 ≤ 2*p*y by positivity) (show ((2*p-1)*x)^2 > (2*p*y)^2 by omega) (mul_nonneg hc hx.le)
        exact sub_pos.mpr hk
      have hb' : 0 < b := by
        have hi : ((2*p-1)*y)^2-(2*(p-1)*x)^2=y^2+4*(p-1) := by linear_combination 4*(p-1)*he
        have hj : 0 < y^2+4*(p-1) := by positivity
        have hk := sqgt (show 0 ≤ 2*(p-1)*x by positivity) (show ((2*p-1)*y)^2 > (2*(p-1)*x)^2 by omega) (mul_nonneg hc hy.le)
        exact sub_pos.mpr hk
      have hby : b < y := by
        dsimp [b]
        nlinarith only [mul_pos (show 0 < p-1 by omega) (show 0 < x-y by omega)]
      have hab : p*b^2-(p-1)*a^2=1 := by dsimp [a,b]; linear_combination he
      obtain ⟨j,hj⟩ := ih b.toNat (by omega) a b ha hb' hab rfl
      refine ⟨j+1, ?_⟩
      calc
        f p x y = u p * f p a b := (transform p x y).symm
        _ = u p ^ (j+1) * f p 1 1 := by rw [hj, pow_succ']; simp only [mul_assoc]

lemma pell (p t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hpo : p%2=1) (x : ℤ) (hx : 0 < x)
    (he : (p:ℤ)*((p:ℤ)^t)^2-((p:ℤ)-1)*x^2=1) : t = 0 := by
  by_contra! ht
  have hpz : 1 < (p:ℤ) := by omega
  obtain ⟨j,hj⟩ := orbit p hpz x ((p:ℤ)^t) hx (by positivity) he
  have hy : (p:ℤ)^t = Y p j := by
    have hh := congrArg Zsqrtd.re hj
    simp only [f, Zsqrtd.re_mul] at hh
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
    unfold Y
    linear_combination hh
  have H : (p:ℤ) ∣ Y p j := by rw [← hy]; exact dvd_pow_self _ ht
  obtain ⟨l,hl⟩ := indexDiv p j hp hp5 H
  let a := p/2
  have hpa : p = 2*a+1 := by dsimp [a]; omega
  have hlo : l%2=1 := by
    have h := congrArg (fun z : ℕ => z%2) hl
    rw [Nat.mul_mod, hpo] at h
    omega
  let s := l/2
  have hls : l = 2*s+1 := by dsimp [s]; omega
  have hj' : j = a+(2*a+1)*s := by
    rw [hpa,hls] at hl
    nlinarith only [hl]
  have hd := yd (p:ℤ) a s
  rw [← hj', ← hy] at hd
  have hbig : (p:ℤ) < Y p a := by
    have ha : a ≠ 0 := by intro hz; rw [hz] at hpa; omega
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero ha
    rw [hb]
    exact ybig p hpz b
  have hcast : ((Y (p:ℤ) a).toNat : ℤ) = Y p a := Int.toNat_of_nonneg (by omega)
  have hd' : (Y (p:ℤ) a).toNat ∣ p^t := by
    rw [← hcast] at hd
    exact_mod_cast hd
  obtain ⟨e,_,he'⟩ := (Nat.dvd_prime_pow hp).mp hd'
  have hh : Y p a = (p:ℤ)^e := by rw [← hcast]; exact_mod_cast he'
  have he2 : 2 ≤ e := by
    by_contra! he2
    interval_cases e <;> simp at hh <;> omega
  exact special p a hpa hp5 (hh ▸ (pow_dvd_pow (p:ℤ) he2))

end OMA.SquareDef

open scoped ArithmeticFunction.sigma
open OMA.SquareDef

theorem OMA.solution : type_of% @OMA.S_mse_2886597.main := by
  intro q k n hq hc hqm hkm _ hp hs
  change q % 4 = 1 at hqm
  change k % 4 = 1 at hkm
  have hq2 := hq.two_le
  have hq5 : 5 ≤ q := by omega
  have hqo : q % 2 = 1 := by omega
  have hk : k = 2*(k/2)+1 := by omega
  obtain ⟨r,hr⟩ := hs
  have hr' : 2*((n:ℤ)^2) - (σ 1 (n^2) : ℤ) = (r.natAbs:ℤ)^2 := by
    rw [Int.natAbs_pow_two, pow_two r, ← hr]
    simp [OMA.S_mse_2886597.deficiency, ArithmeticFunction.sigma_one_apply, Nat.cast_pow]
  obtain ⟨x,hx,he⟩ := input q (k/2) n r.natAbs hq hqo hc (by rwa [← hk]) hr'
  have ht := pell q (k/2) hq hq5 hqo x (by exact_mod_cast hx) he
  omega
