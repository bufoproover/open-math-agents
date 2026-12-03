import OMAStatements.S_mo_382934
import Mathlib.Analysis.Quaternion

open scoped ComplexConjugate Quaternion
open Filter

namespace OMA.R382934

def mkQ (a b c d : ℝ) : ℍ := ⟨a,b,c,d⟩
@[local simp] lemma mkR (a b c d : ℝ) : (mkQ a b c d).re = a := rfl
@[local simp] lemma mkI (a b c d : ℝ) : (mkQ a b c d).imI = b := rfl
@[local simp] lemma mkJ (a b c d : ℝ) : (mkQ a b c d).imJ = c := rfl
@[local simp] lemma mkK (a b c d : ℝ) : (mkQ a b c d).imK = d := rfl
@[local simp] lemma fiveR : (5 : ℍ).re = 5 := rfl
@[local simp] lemma fiveI : (5 : ℍ).imI = 0 := rfl
@[local simp] lemma fiveJ : (5 : ℍ).imJ = 0 := rfl
@[local simp] lemma fiveK : (5 : ℍ).imK = 0 := rfl

def pack (a b : ℂ) : ℍ := mkQ a.re a.im b.re (-b.im)
def plane (a b : ℝ) : ℍ := mkQ a b 0 0
def emb (z : ℂ) : ℍ := plane z.re z.im
def diag (s : ℝ) : ℍ := mkQ 1 0 (-s) 0

lemma sqnorm (q : ℍ) : ‖q‖ ^ 2 = q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2 := by
  rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

lemma packNorm (a b : ℂ) : ‖pack a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [sqnorm, Complex.sq_norm, Complex.sq_norm]
  simp [pack, Complex.normSq_apply]
  ring

lemma packLim {F : Filter ℤ} {a b : ℤ → ℂ} (ha : Tendsto a F (nhds 0))
    (hb : Tendsto b F (nhds 0)) : Tendsto (fun n => pack (a n) (b n)) F (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := ha.norm.add hb.norm
  simp only [norm_zero, add_zero] at h
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro n
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [packNorm]
  nlinarith [mul_nonneg (norm_nonneg (a n)) (norm_nonneg (b n))]

lemma embMul (l a b : ℂ) : emb l * pack a b = pack (l*a) (conj l*b) := by
  apply Quaternion.ext <;> simp [emb, plane, pack, Complex.mul_re, Complex.mul_im] <;> ring
lemma emb_mul (l z : ℂ) : emb (l*z) = emb l * emb z := by
  simpa [emb, plane, pack] using (embMul l z 0).symm
lemma emb_star (z : ℂ) : emb (conj z) = star (emb z) := by
  apply Quaternion.ext <;> simp [emb, plane]
lemma emb_neg (z : ℂ) : emb (-z) = -emb z := by
  apply Quaternion.ext <;> simp [emb, plane]
lemma emb_norm (z : ℂ) : ‖emb z‖ = ‖z‖ := by
  have h : ‖emb z‖^2 = ‖z‖^2 := by
    rw [sqnorm, Complex.sq_norm]
    simp [emb, plane, Complex.normSq_apply, pow_two]
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))
lemma diagMul (s : ℤ) (a b : ℂ) : diag (s : ℝ) * pack a b = pack (a + (s : ℂ)*b) (b - (s : ℂ)*a) := by
  apply Quaternion.ext <;> simp [diag, pack, Complex.mul_re, Complex.mul_im] <;> ring
lemma packSub (a b c d : ℂ) : pack a b - pack c d = pack (a-c) (b-d) := by
  apply Quaternion.ext <;> simp [pack] <;> ring
lemma unit (l : ℂ) (hl : ‖l‖ = 1) : l * conj l = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, hl]; norm_num
lemma packRec (l : ℂ) (hl : ‖l‖ = 1) (n : ℤ) (a b : ℤ → ℂ)
    (ha : a (n+1) = l * a (n-1) + conj l * a n + conj l * (n : ℂ) * b n)
    (hb : b (n+1) = conj l * b (n-1) + l * b n - l * (n : ℂ) * a n) :
    emb l * pack (a (n+1)) (b (n+1)) - (emb l * emb l) * pack (a (n-1)) (b (n-1)) =
      diag (n : ℝ) * pack (a n) (b n) := by
  rw [← emb_mul, embMul, embMul, diagMul, packSub, ha, hb, map_mul]
  have hu := unit l hl
  congr 1
  · linear_combination (a n + (n : ℂ)*b n)*hu
  · linear_combination (b n - (n : ℂ)*a n)*hu

lemma unit_coords (l : ℂ) (hl : ‖l‖ = 1) : l.re^2 + l.im^2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using (show Complex.normSq l = 1 by rw [← Complex.sq_norm, hl]; norm_num)

lemma roots (l : ℂ) (hl : ‖l‖ = 1) (h : l^3 = -1) :
    (l.re = -1 ∧ l.im = 0) ∨ (l.re = 1/2 ∧ l.im^2 = 3/4) := by
  have hf : (l+1)*(l^2-l+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hf with ha | hb
  · have he : l = -1 := by linear_combination ha
    simp [he]
  · have hc : l + conj l = 1 := by linear_combination conj l * hb - (l-1)*unit l hl
    have hh := congrArg Complex.re hc
    simp at hh
    have hr : l.re = 1/2 := by linarith
    have hn := unit_coords l hl
    exact Or.inr ⟨hr, by rw [hr] at hn; linarith⟩

lemma multiplier (l : ℂ) (hl : ‖l‖=1) (h : l^3 ≠ -1) :
    ∃ m : ℍ, 0 < m.re ∧ m.imJ = 0 ∧ m*(emb l*emb l) = star (m*emb l) := by
  let z := 1 + conj (l^3)
  have hu := unit l hl
  refine ⟨emb z, ?_, rfl, ?_⟩
  · change 0 < z.re
    have hN := unit_coords (l^3) (by rw [norm_pow, hl, one_pow])
    have hh : -1 ≤ (l^3).re := by nlinarith [sq_nonneg (l^3).im, sq_nonneg ((l^3).re + 1)]
    have hne : (l^3).re ≠ -1 := by
      intro hre
      rw [hre] at hN
      have hi : (l^3).im = 0 := by nlinarith
      exact h (Complex.ext (by simpa using hre) (by simpa using hi))
    simp only [z, Complex.add_re, Complex.one_re, Complex.conj_re]
    have := lt_of_le_of_ne hh (Ne.symm hne)
    linarith
  · rw [← emb_mul, ← emb_mul, ← emb_mul, ← emb_star]
    congr 1
    simp [z]
    linear_combination (conj l * (l * conj l + 1) - l^2)*hu

lemma qabs (q : ℍ) : |q.re| ≤ ‖q‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, sqnorm]
  nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
lemma quad (q m : ℍ) : (star q * m * q).re = m.re * ‖q‖^2 := by
  have cyclic (a b : ℍ) : (a*b).re = (b*a).re := by simp; ring
  rw [cyclic, ← mul_assoc, Quaternion.self_mul_star]
  simp [Quaternion.normSq_eq_norm_mul_self, pow_two, mul_assoc, mul_comm, mul_left_comm]

-- Away from the exceptional cube, a weighted real flux is monotone.
lemma fluxZero (q : ℤ → ℍ) (u m : ℍ)
    (hm : 0 < m.re) (hj : m.imJ = 0) (hs : m * (u*u) = star (m*u))
    (hp : Tendsto q atTop (nhds 0)) (hn : Tendsto q atBot (nhds 0))
    (hr : ∀ n : ℤ, u * q (n+1) - (u*u) * q (n-1) = diag (n : ℝ) * q n) : ∀ n, q n = 0 := by
  let f (n : ℤ) := (star (q n) * (m*u) * q (n+1)).re
  have he (n : ℤ) : f n - f (n-1) = m.re * ‖q n‖^2 := by
    have h := congrArg (fun t : ℍ => (star (q n) * m * t).re) (hr n)
    change (star (q n) * m * (u * q (n+1) - (u*u) * q (n-1))).re = _ at h
    rw [mul_sub, ← mul_assoc (star (q n) * m), mul_assoc (star (q n)) m u,
      ← mul_assoc (star (q n) * m), mul_assoc (star (q n)) m (u*u), hs,
      Quaternion.re_sub, ← star_star (q (n-1)), ← star_mul, ← star_mul,
      Quaternion.re_star] at h
    rw [show (star (q n) * m * (diag (n : ℝ) * q n)).re = (star (q n) * (m * diag (n : ℝ)) * q n).re by simp [mul_assoc], quad] at h
    have hd : (m * diag (n : ℝ)).re = m.re := by simp [diag, hj]
    rw [hd] at h
    simpa [f, mul_assoc] using h
  have hmono : Monotone f := monotone_int_of_le_succ fun n => by
    have h := he (n+1)
    rw [add_sub_cancel_right] at h
    linarith [mul_nonneg hm.le (sq_nonneg ‖q (n+1)‖)]
  have hh {F : Filter ℤ} (h : Tendsto q F (nhds 0))
      (h' : Tendsto (fun n => q (n+1)) F (nhds 0)) : Tendsto f F (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (h.norm.mul (tendsto_const_nhds (x := ‖m*u‖))).mul h'.norm
    simp only [norm_zero, zero_mul] at ht
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro n
    simpa [f, Real.norm_eq_abs, norm_mul, Quaternion.norm_star] using qabs (star (q n) * (m*u) * q (n+1))
  have hpt : Tendsto (fun n : ℤ => n+1) atTop atTop := by
    refine tendsto_atTop.2 fun a => eventually_atTop.2 ⟨a, fun b hb => ?_⟩; omega
  have hnt : Tendsto (fun n : ℤ => n+1) atBot atBot := by
    refine tendsto_atBot.2 fun a => eventually_atBot.2 ⟨a-1, fun b hb => ?_⟩; omega
  have hfp := hh hp (hp.comp hpt)
  have hfn := hh hn (hn.comp hnt)
  have hf (n : ℤ) : f n = 0 := by
    exact le_antisymm (ge_of_tendsto hfp (eventually_atTop.2 ⟨n, fun _ hi => hmono hi⟩))
      (le_of_tendsto hfn (eventually_atBot.2 ⟨n, fun _ hi => hmono hi⟩))
  intro n
  have h := he n
  rw [hf, hf, sub_self, zero_eq_mul] at h
  apply norm_eq_zero.mp
  have hh := h.resolve_left hm.ne'
  nlinarith

lemma norm_diag (s : ℝ) : ‖diag s‖^2 = 1+s^2 := by rw [sqnorm]; simp [diag]

-- The central five equations yield a quantitative bound in the exceptional case.
noncomputable def side (u : ℍ) (s : ℝ) : ℍ := 5 * diag s - u * diag (-2*s) * star u
noncomputable def center (u : ℍ) : ℍ := (↑(Quaternion.normSq (side u 1)) : ℍ) -
    5 * (u * star (side u 1) * star u + star u * star (side (star u) (-1)) * u)
lemma side_form (x y s : ℝ) (h : x^2 + y^2 = 1) :
    side (plane x y) s = mkQ 4 0 (-5*s-2*s*(x^2-y^2)) (-4*s*x*y) := by
  apply Quaternion.ext <;> simp [side, plane, diag]
  · linear_combination -h
  all_goals ring

lemma side_bounds (x y : ℝ) (h : x^2+y^2 = 1)
    (hc : (x = -1 ∧ y = 0) ∨ (x = 1/2 ∧ y^2 = 3/4)) :
    Quaternion.normSq (side (plane x y) 1) = Quaternion.normSq (side (star (plane x y)) (-1)) ∧
    Quaternion.normSq (side (plane x y) 1) ≤ 65 ∧ 25 ≤ ‖center (plane x y)‖ := by
  have hst : star (plane x y) = plane x (-y) := by
    apply Quaternion.ext <;> simp [plane]
  have h' : x^2 + (-y)^2 = 1 := by simpa using h
  have he := side_form x y 1 h
  have he' : side (star (plane x y)) (-1) = mkQ 4 0 (5+2*(x^2-y^2)) (-4*x*y) := by
     rw [hst, side_form _ _ _ h']
     apply Quaternion.ext <;> simp <;> ring
  have he₁ : side (plane x y) 1 = mkQ 4 0 (-5-2*(x^2-y^2)) (-4*x*y) := by simpa using he
  have heq : Quaternion.normSq (side (plane x y) 1) = Quaternion.normSq (side (star (plane x y)) (-1)) := by
    rw [he₁, he', Quaternion.normSq_def', Quaternion.normSq_def']; simp; ring
  refine ⟨heq, ?_, ?_⟩
  · rw [he₁, Quaternion.normSq_def']
    rcases hc with ⟨rfl,rfl⟩ | ⟨hx,hy⟩
    · simp; norm_num
    · simp [hx, hy]; ring_nf; nlinarith
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sqnorm]
    rcases hc with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [center, he₁, he', Quaternion.normSq_def']
      simp only [plane, mkR, mkI, mkJ, mkK, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add,
        Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub,
        Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_coe, Quaternion.imI_coe,
        Quaternion.imJ_coe, Quaternion.imK_coe, fiveR, fiveI, fiveJ, fiveK, hx, hy]
      norm_num
    · have hc' : center (plane x y) = mkQ (-5) 0 0 (-30*y) := by
        rw [center, he₁, he', Quaternion.normSq_def']
        apply Quaternion.ext <;>
          simp only [plane, mkR, mkI, mkJ, mkK, Quaternion.re_mul, Quaternion.imI_mul,
            Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add,
            Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub,
            Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_star, Quaternion.imI_star,
            Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_coe, Quaternion.imI_coe,
            Quaternion.imJ_coe, Quaternion.imK_coe, fiveR, fiveI, fiveJ, fiveK, hx, hy]
        all_goals ring_nf
        all_goals first | nlinarith [hy, congrArg (fun z : ℝ => z*z) hy] | linear_combination -40*y*hy | linear_combination 40*y*hy
      rw [hc']
      simp
      nlinarith

lemma sideElim (u : ℍ) (s : ℝ) {v0 v1 v2 v3 : ℍ}
    (h1 : u*v2+star u*v0 = diag s*v1)
    (h2 : u*v3+star u*v1 = diag (2*s)*v2)
    (hd : diag (-2*s)*diag (2*s) = 5) :
    (↑(Quaternion.normSq (side u s)) : ℍ)*v1 =
      5*(star (side u s)*star u*v0) + (star (side u s)*u*diag (-2*s)*u)*v3 := by
  have hc := congrArg (fun z : ℍ => diag (-2*s)*z) h2
  change diag (-2*s)*(u*v3+star u*v1) = diag (-2*s)*(diag (2*s)*v2) at hc
  rw [mul_add, ← mul_assoc (diag (-2*s)) (diag (2*s)), hd] at hc
  have hh : diag (-2*s)*(star u*v1) = 5*v2-diag (-2*s)*(u*v3) := eq_sub_of_add_eq' hc
  have he : side u s*v1 = 5*(star u*v0) + (u*diag (-2*s)*u)*v3 := by
    calc
      _ = 5*(diag s*v1) - u*(diag (-2*s)*(star u*v1)) := by unfold side; noncomm_ring
      _ = _ := by rw [← h1, hh]; noncomm_ring
  rw [← Quaternion.star_mul_self, mul_assoc, he]
  noncomm_ring

lemma diagFive (s : ℝ) (h : s^2 = 1) : diag (-2*s)*diag (2*s) = 5 := by
  apply Quaternion.ext <;> simp [diag] <;> nlinarith

lemma centerElim (u : ℍ) (q : ℤ → ℍ)
    (he : Quaternion.normSq (side u 1) = Quaternion.normSq (side (star u) (-1)))
    (hr : ∀ n : ℤ, u*q (n+1) + star u*q (n-1) = diag (n : ℝ)*q n) :
    center u * q 0 =
      (u*star (side u 1)*u*diag (-2)*u)*q 3 +
      (star u*star (side (star u) (-1))*star u*diag 2*star u)*q (-3) := by
  have h0 : u*q 1 + star u*q (-1) = q 0 := by
    have hz : diag 0 = 1 := by apply Quaternion.ext <;> simp [diag]
    simpa [hz] using hr 0
  have h1 := sideElim u 1 (by simpa using hr 1) (by norm_num; exact hr 2) (diagFive 1 (by norm_num))
  have h2 := sideElim (star u) (-1) (by simpa [add_comm] using hr (-1))
    (by norm_num; simpa [add_comm] using hr (-2)) (diagFive (-1) (by norm_num))
  simp only [star_star] at h2
  norm_num at h1 h2
  rw [← he] at h2
  let t := Quaternion.normSq (side u 1)
  have ht : (↑t : ℍ) * q 0 = u*((↑t : ℍ)*q 1) + star u*((↑t : ℍ)*q (-1)) := by
    rw [← h0, mul_add, ← mul_assoc, Quaternion.coe_commutes t u, mul_assoc,
      ← mul_assoc (↑t : ℍ) (star u), Quaternion.coe_commutes t (star u), mul_assoc]
  unfold center
  rw [sub_mul, ht, h1, h2]
  noncomm_ring

def wt (n : ℤ) : ℝ := if -1 ≤ n ∧ n ≤ 1 then 3 else if -2 ≤ n ∧ n ≤ 2 then 2 else 1
lemma wt_le (n : ℤ) : 1 ≤ wt n := by
  unfold wt
  split
  · norm_num
  · split <;> norm_num
lemma wt_pos (n : ℤ) : 0 < wt n := lt_of_lt_of_le zero_lt_one (wt_le n)
lemma bounded (q : ℤ → ℍ) (hp : Tendsto q atTop (nhds 0)) (hm : Tendsto q atBot (nhds 0)) :
    BddAbove (Set.range fun n => ‖q n‖ / wt n) := by
  have evp : ∀ᶠ n in atTop, ‖q n‖ < 1 := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hp) 1 zero_lt_one
  have evm : ∀ᶠ n in atBot, ‖q n‖ < 1 := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hm) 1 zero_lt_one
  obtain ⟨p, hp⟩ := eventually_atTop.mp evp
  obtain ⟨m, hm⟩ := eventually_atBot.mp evm
  classical
  refine ⟨1 + ∑ i ∈ Finset.Icc m p, ‖q i‖, ?_⟩
  rintro y ⟨n, rfl⟩
  apply le_trans (div_le_self (norm_nonneg _) (wt_le _))
  by_cases h : n ∈ Finset.Icc m p
  · have hh := Finset.single_le_sum (f := fun i => ‖q i‖) (fun i _ => norm_nonneg (q i)) h
    linarith
  · have hh : ‖q n‖ < 1 := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at h
      rcases h with h | h
      · exact hm n h.le
      · exact hp n h.le
    have hs : 0 ≤ ∑ i ∈ Finset.Icc m p, ‖q i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith

lemma barrier (q : ℤ → ℍ) (M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ n, ‖q n‖ ≤ wt n * M)
    (hr : ∀ (n : ℤ) (c : ℝ), 0 ≤ c → c^2 ≤ 1 + (n : ℝ)^2 → c * ‖q n‖ ≤ ‖q (n+1)‖ + ‖q (n-1)‖)
    (h0 : ‖q 0‖ ≤ (3/2) * M) : ∀ n, ‖q n‖ / wt n ≤ (49/50) * M := by
  intro n
  rw [div_le_iff₀ (wt_pos n)]
  have h1 := hr 1 (7/5) (by norm_num) (by norm_num)
  have h1' := hr (-1) (7/5) (by norm_num) (by norm_num)
  have h2 := hr 2 (11/5) (by norm_num) (by norm_num)
  have h2' := hr (-2) (11/5) (by norm_num) (by norm_num)
  have hqp := hq 1
  have hqm := hq (-1)
  have hq2p := hq 2
  have hq2m := hq (-2)
  have hq3p := hq 3
  have hq3m := hq (-3)
  by_cases hn : -2 ≤ n ∧ n ≤ 2
  · obtain ⟨hna, hnb⟩ := hn
    interval_cases n <;> norm_num [wt] at * <;> linarith
  · have ht : wt n = 1 := by
      have hh : ¬(-1 ≤ n ∧ n ≤ 1) := by omega
      simp [wt, hh, hn]
    have hsum : wt (n+1) * M + wt (n-1) * M ≤ 3 * M := by
      have hh : ¬(-1 ≤ n+1 ∧ n+1 ≤ 1) := by omega
      have hh' : ¬(-1 ≤ n-1 ∧ n-1 ≤ 1) := by omega
      simp only [wt, hh, hh', if_false]
      split <;> split <;> first | omega | linarith
    have hnr : 3 ≤ (n : ℝ) ∨ (n : ℝ) ≤ -3 := by
      have h : 3 ≤ n ∨ n ≤ -3 := by omega
      exact h.imp (by exact_mod_cast ·) (by exact_mod_cast ·)
    have hh : (31/10 : ℝ)^2 ≤ 1 + (n : ℝ)^2 := by
      rcases hnr with hh | hh <;> nlinarith [sq_nonneg ((n : ℝ) - 3), sq_nonneg ((n : ℝ) + 3)]
    have := ((hr n (31/10) (by norm_num) hh).trans (add_le_add (hq _) (hq _))).trans hsum
    rw [ht]
    linarith

lemma specialZero (q : ℤ → ℍ) (u : ℍ) (hu : ‖u‖ = 1)
    (hp : Tendsto q atTop (nhds 0)) (hm : Tendsto q atBot (nhds 0))
    (he : Quaternion.normSq (side u 1) = Quaternion.normSq (side (star u) (-1)))
    (hb : Quaternion.normSq (side u 1) ≤ 65) (hc : 25 ≤ ‖center u‖)
    (hr : ∀ n : ℤ, u*q (n+1) + star u*q (n-1) = diag (n : ℝ)*q n) : ∀ n, q n = 0 := by
  let S := Set.range (fun n : ℤ => ‖q n‖ / wt n)
  let M := sSup S
  have hbdd : BddAbove S := bounded q hp hm
  have hs (n : ℤ) : ‖q n‖ / wt n ≤ M := le_csSup hbdd ⟨n, rfl⟩
  have hM : 0 ≤ M := (div_nonneg (norm_nonneg _) (wt_pos 0).le).trans (hs 0)
  have hq (n : ℤ) : ‖q n‖ ≤ wt n * M := by
    simpa only [mul_comm M] using (div_le_iff₀ (wt_pos n)).mp (hs n)
  have hn (n : ℤ) (c : ℝ) (_ : 0 ≤ c) (hc' : c^2 ≤ 1 + (n : ℝ)^2) :
      c * ‖q n‖ ≤ ‖q (n+1)‖ + ‖q (n-1)‖ := by
    have hd : c ≤ ‖diag (n : ℝ)‖ := le_of_sq_le_sq (by rwa [norm_diag]) (norm_nonneg _)
    apply (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
    rw [← norm_mul, ← hr n]
    simpa only [norm_mul, Quaternion.norm_star, hu, one_mul] using norm_add_le (u*q (n+1)) (star u*q (n-1))
  have coeff (U : ℍ) (s : ℝ) (hU : ‖U‖ = 1) (hs' : s^2 = 1)
      (hb' : Quaternion.normSq (side U s) ≤ 65) :
      ‖U*star (side U s)*U*diag (-2*s)*U‖ ≤ 75/4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    simp only [norm_mul, Quaternion.norm_star, hU, one_mul, mul_one, mul_pow, norm_diag]
    rw [pow_two ‖side U s‖, ← Quaternion.normSq_eq_norm_mul_self, hs']
    linarith
  have cp := coeff u 1 hu (by norm_num) hb
  have cm := coeff (star u) (-1) (by simpa using hu) (by norm_num) (he ▸ hb)
  norm_num at cp cm
  have h0 : ‖q 0‖ ≤ (3/2)*M := by
    have h3p : ‖q 3‖ ≤ M := by simpa [wt] using hq 3
    have h3m : ‖q (-3)‖ ≤ M := by simpa [wt] using hq (-3)
    have h := centerElim u q he hr
    have hle := norm_add_le ((u*star (side u 1)*u*diag (-2)*u)*q 3)
      ((star u*star (side (star u) (-1))*star u*diag 2*star u)*q (-3))
    rw [← h, norm_mul] at hle
    simp only [norm_mul, Quaternion.norm_star, hu, one_mul, mul_one] at hle cp cm
    have hL := mul_le_mul_of_nonneg_right hc (norm_nonneg (q 0))
    have hp' := mul_le_mul cp h3p (norm_nonneg _) (by norm_num : 0 ≤ (75/4 : ℝ))
    have hm' := mul_le_mul cm h3m (norm_nonneg _) (by norm_num : 0 ≤ (75/4 : ℝ))
    linarith
  have hh := barrier q M hM hq hn h0
  have hlt : M ≤ (49/50)*M := csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨n, rfl⟩; exact hh n)
  have hzero : M = 0 := by linarith
  intro n
  have hnn := hq n
  rw [hzero, mul_zero] at hnn
  exact norm_eq_zero.mp (le_antisymm hnn (norm_nonneg _))

end OMA.R382934

open OMA.R382934

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382934.main) := by
  rintro ⟨l, hl, _, x, ⟨a, b, rfl, hrec, ha, ha', hb, hb'⟩, hx⟩
  let q (n : ℤ) := pack (a n) (b n)
  have hp : Tendsto q atTop (nhds 0) := packLim ha hb
  have hm : Tendsto q atBot (nhds 0) := packLim ha' hb'
  have hr (n : ℤ) : emb l * q (n+1) - (emb l * emb l) * q (n-1) = diag (n : ℝ) * q n :=
    packRec l hl n a b (hrec n).1 (hrec n).2
  have hz : ∀ n, q n = 0 := by
    by_cases h : l^3 = -1
    · have hv : l*l = -conj l := by linear_combination conj l*h - l^2*unit l hl
      have hqu : emb l*emb l = -star (emb l) := by rw [← emb_mul, hv, emb_neg, emb_star]
      simp only [hqu, neg_mul, sub_neg_eq_add] at hr
      obtain ⟨he, hn, hc⟩ := side_bounds l.re l.im (unit_coords l hl) (roots l hl h)
      exact specialZero q (emb l) ((emb_norm l).trans hl) hp hm he hn hc hr
    · obtain ⟨m, hm', hj, hs⟩ := multiplier l hl h
      exact fluxZero q (emb l) m hm' hj hs hp hm hr
  have hzero (n : ℤ) : a n = 0 ∧ b n = 0 := by
    have h := packNorm (a n) (b n)
    change ‖q n‖ ^ 2 = _ at h
    rw [hz n, norm_zero] at h
    have hh : ‖a n‖ = 0 ∧ ‖b n‖ = 0 := by
      constructor <;> nlinarith [sq_nonneg ‖a n‖, sq_nonneg ‖b n‖]
    exact ⟨norm_eq_zero.mp hh.1, norm_eq_zero.mp hh.2⟩
  exact hx (by simp only [(hzero 0).1, (hzero 0).2, (hzero 1).1, (hzero 1).2])