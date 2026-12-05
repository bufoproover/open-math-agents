import OMAStatements.S_oeis_a018894

namespace RC
open OMA.S_oeis_a018894 ArithmeticFunction
abbrev State := ℚ≥0 × ℚ≥0
def F (n : ℕ) : ℚ := (sigma 1 n : ℚ) / n.totient
def valS (n : ℕ) : State := (n,(sigma 1 n : ℚ≥0) / n.totient)
def rate (p : ℕ) : ℕ → ℚ≥0
  | 0 => 1
  | a+1 => ((p^(a+2)-1 : ℕ):ℚ≥0) / ((p^a*(p-1)^2 : ℕ):ℚ≥0)
def ratR (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | a+1 => ((p^(a+2)-1 : ℕ):ℚ) / ((p^a*(p-1)^2 : ℕ):ℚ)
def atom (p a : ℕ) : State := (p^a,rate p a)
lemma rate_coe (p a : ℕ) : (rate p a : ℚ) = ratR p a := by
  have aux (x y : ℕ) : (((x:ℚ≥0)/(y:ℚ≥0):ℚ≥0):ℚ) = (x:ℚ)/(y:ℚ) := by simp
  cases a with
  | zero => rfl
  | succ a => exact aux _ _
lemma fState (n : ℕ) : ((valS n).2 : ℚ) = F n := by simp [F,valS]
lemma F_mul {a b : ℕ} (h : a.Coprime b) : F (a*b) = F a * F b := by
  simp only [F, isMultiplicative_sigma.map_mul_of_coprime h, Nat.totient_mul h, Nat.cast_mul, div_mul_div_comm]
lemma valS_mul {a b : ℕ} (h : a.Coprime b) : valS (a*b) = valS a * valS b := by
  apply Prod.ext <;> simp [valS, isMultiplicative_sigma.map_mul_of_coprime h, Nat.totient_mul h, div_mul_div_comm]
lemma r_eq {p : ℕ} (hp : p.Prime) (a : ℕ) : F (p^a) = ratR p a := by
  cases a with
  | zero => simp [F,ratR]
  | succ a =>
    rw [F, sigma_one_apply_prime_pow hp, Nat.totient_prime_pow_succ hp, ratR, ←geom_sum_mul_of_one_le hp.pos (a+2)]
    have hp' : ((p-1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt)
    push_cast only [Nat.cast_mul, Nat.cast_pow]; field_simp
lemma atom_eq {p : ℕ} (hp : p.Prime) (a : ℕ) : valS (p^a) = atom p a := by
  apply Prod.ext
  · simp [atom,valS]
  · apply Subtype.ext; exact (fState _).trans ((r_eq hp a).trans (rate_coe _ _).symm)

def psum (p a : ℕ) : ℚ := ∑ i ∈ Finset.range (a+1), (p:ℚ)^i
lemma psum_pos (p a : ℕ) : 0 < psum p a := by
  unfold psum; apply Finset.sum_pos' (fun i _ => by positivity); exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
lemma psum_succ (p a : ℕ) : psum p (a+1) = (p:ℚ)*psum p a + 1 := by
  unfold psum; rw [Finset.sum_range_succ', Finset.mul_sum]; simp [pow_succ, mul_comm]
def gain (p : ℕ) : ℕ → ℚ
  | 0 => 1 + 2/((p:ℚ)-1)
  | a+1 => 1 + 1/((p:ℚ)*psum p (a+1))
lemma F_psucc {p : ℕ} (hp : p.Prime) (a : ℕ) : F (p^(a+1)) = psum p (a+1) / ((p:ℚ)^a * ((p:ℚ)-1)) := by
  unfold F psum; rw [sigma_one_apply_prime_pow hp, Nat.totient_prime_pow_succ hp]; push_cast [Nat.cast_sub hp.pos]; rfl
lemma gain_eq {p : ℕ} (hp : p.Prime) (a : ℕ) : F (p^(a+1)) = gain p a * F (p^a) := by
  have hp1 : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℚ) < p := lt_trans zero_lt_one hp1
  have hpn : (p:ℚ)-1 ≠ 0 := by linarith
  cases a with
  | zero => rw [F_psucc hp]; simp [gain,F,psum,Finset.sum_range_succ]; field_simp; ring
  | succ a => rw [F_psucc hp, F_psucc hp, gain, psum_succ p (a+1), pow_succ]; field_simp [ne_of_gt (psum_pos p (a+1)),hp0.ne']
lemma gain_p {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (a : ℕ) : gain q a ≤ gain p a := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have hpq' : (p:ℚ) ≤ q := by exact_mod_cast hpq
  cases a with
  | zero => simp only [gain,add_le_add_iff_left]; exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (sub_le_sub_right hpq' 1)
  | succ a =>
    have hpos := psum_pos p (a+1)
    simp only [gain,add_le_add_iff_left]
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) hpos)
    apply mul_le_mul hpq' _ hpos.le (by linarith); unfold psum; gcongr
lemma gain_exp {p a b : ℕ} (hp : 2 ≤ p) (hab : a ≤ b) : gain p b ≤ gain p a := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  refine antitone_nat_of_succ_le (f := gain p) ?_ hab
  intro i; cases i with
  | zero =>
    simp only [gain,add_le_add_iff_left]
    have hsum : psum p 1 = 1+(p:ℚ) := by simp [psum,Finset.sum_range_succ]
    rw [hsum, div_le_div_iff₀] <;> nlinarith
  | succ i =>
    have hs := psum_pos p (i+1)
    simp only [gain,add_le_add_iff_left]
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) hs)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [psum_succ p (i+1)]; nlinarith [mul_nonneg (sub_nonneg.mpr hp'.le) hs.le]
lemma gain_pos {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : 0 < gain p a := by
  have h : (1:ℚ) < p := by exact_mod_cast hp
  cases a with
  | zero => unfold gain; positivity
  | succ a => have := psum_pos p (a+1); unfold gain; positivity
def G (p a : ℕ) := (gain p a).toNNRat
lemma Gcoe {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : ((G p a : ℚ≥0) : ℚ) = gain p a := Rat.coe_toNNRat _ (gain_pos hp a).le
lemma gp {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (a : ℕ) : G q a ≤ G p a := by
  change ((G q a : ℚ≥0):ℚ) ≤ ↑(G p a); rw [Gcoe (hp.trans hpq),Gcoe hp]; exact gain_p hp hpq a
lemma ge_g {p : ℕ} (hp : 2 ≤ p) : Antitone (G p) := by
  intro a b h; change ((G p b : ℚ≥0):ℚ) ≤ ↑(G p a); rw [Gcoe hp,Gcoe hp]; exact gain_exp hp h
lemma rg {p : ℕ} (hp : p.Prime) (a : ℕ) : rate p (a+1) = G p a * rate p a := by
  apply Subtype.ext
  change (rate p (a+1) : ℚ) = ↑(G p a) * (rate p a : ℚ)
  rw [rate_coe,rate_coe,←r_eq hp,←r_eq hp,Gcoe hp.two_le]; exact gain_eq hp a

def Qp : ℚ≥0 := 77167
def Qg : ℚ≥0 := 77168 / 77166
def W : State := (Qp,Qg)
def D (x y : State) := x.1 ≤ y.1 ∧ y.2 ≤ x.2
def cd (x y : State) := ∃ z : ℤ, D (x*W^z) y
def covers (xs : List State) (y : State) := ∃ x ∈ xs, cd x y
lemma dz {x y : State} (h : D x y) : cd x y := ⟨0, by simpa using h⟩
lemma dr (x : State) : cd x x := dz ⟨le_rfl,le_rfl⟩
lemma dm {x y u v : State} (h : D x y) (j : D u v) : D (x*u) (y*v) := ⟨mul_le_mul' h.1 j.1, mul_le_mul' h.2 j.2⟩
lemma dt {x y z : State} (h : D x y) (k : D y z) : D x z := ⟨h.1.trans k.1,k.2.trans h.2⟩
lemma wza (a b : ℤ) : W^(a+b) = W^a*W^b := Prod.ext (zpow_add₀ (by decide +kernel : Qp ≠ 0) _ _) (zpow_add₀ (by decide +kernel : Qg ≠ 0) _ _)
lemma ct {x y u : State} (h : cd x y) (j : cd y u) : cd x u := by
  obtain ⟨a,ha⟩ := h; obtain ⟨b,hb⟩ := j
  use a+b; rw [wza,←mul_assoc]; exact dt (dm ha ⟨le_rfl,le_rfl⟩) hb
lemma cm {x y u v : State} (h : cd x y) (j : cd u v) : cd (x*u) (y*v) := by
  obtain ⟨a,ha⟩ := h; obtain ⟨b,hb⟩ := j
  use a+b; rw [wza,mul_mul_mul_comm]; exact dm ha hb
lemma cw (x : State) : cd (x/W) x ∧ cd x (x/W) := by
  constructor
  · use 1; rw [zpow_one]; have e : x / W * W = x := Prod.ext (div_mul_cancel₀ _ (by decide +kernel : Qp ≠ 0)) (div_mul_cancel₀ _ (by decide +kernel : Qg ≠ 0))
    rw [e]; exact ⟨le_rfl,le_rfl⟩
  · use -1; simp only [zpow_neg_one,←div_eq_mul_inv]; exact ⟨le_rfl,le_rfl⟩
lemma postC {xs : List State} {a b : State} (ha : covers xs a) (hb : cd a b) : covers xs b := by obtain ⟨x,hx,h⟩ := ha; exact ⟨x,hx,ct h hb⟩
def normS : ℕ → State → State
  | 0, x => x
  | k+1, x => if x.1 < Qp then x else normS k (x/W)
lemma cn (k : ℕ) (x : State) : cd (normS k x) x ∧ cd x (normS k x) := by
  induction k generalizing x with
  | zero => exact ⟨dr _,dr _⟩
  | succ k ih => rw [normS]; split_ifs; exact ⟨dr _,dr _⟩; exact ⟨ct (ih _).1 (cw x).1, ct (cw x).2 (ih _).2⟩
lemma norm_eq (k : ℕ) (x : State) : ∃ z : ℤ, normS k x = x*W^z := by
  induction k generalizing x with
  | zero => exact ⟨0, by simp [normS]⟩
  | succ k ih => rw [normS]; split_ifs
                 · exact ⟨0,by simp⟩
                 · obtain ⟨z,h⟩ := ih (x/W); exact ⟨-1+z, by rw [h,wza,zpow_neg_one,←mul_assoc,←div_eq_mul_inv]⟩

def degP (p : ℕ) : ℕ := if p ≤ 2 then 17 else if p ≤ 3 then 10 else if p ≤ 5 then 7 else if p ≤ 7 then 6 else if p ≤ 19 then 4 else if p ≤ 47 then 3 else if p ≤ 277 then 2 else if p ≤ 77153 then 1 else 0
lemma deg_far {p : ℕ} (h : 77153 < p) : degP p = 0 := by unfold degP; split_ifs <;> omega
lemma deg_1 {p : ℕ} (h : 277 < p) (hh : p ≤ 77153) : degP p = 1 := by unfold degP; split_ifs <;> omega
lemma deg_2 {p : ℕ} (h : 47 < p) (hh : p ≤ 277) : degP p = 2 := by unfold degP; split_ifs <;> omega
lemma deg_3 {p : ℕ} (h : 19 < p) (hh : p ≤ 47) : degP p = 3 := by unfold degP; split_ifs <;> omega
lemma deg_4 {p : ℕ} (h : 7 < p) (hh : p ≤ 19) : degP p = 4 := by unfold degP; split_ifs <;> omega

def smPr := (List.range 301).filter (fun p => decide p.Prime)
lemma sm_spec {p : ℕ} : p ∈ smPr ↔ p ≤ 300 ∧ p.Prime := by simp [smPr,Nat.lt_succ_iff]
def smallS (e : ℕ → ℕ) := (smPr.map (fun p => atom p (e p))).prod
def dd (p : ℕ) := ((List.range 18).find? (fun d => p^d ≥ 77167)).getD 17
def ee (p : ℕ) := ((List.range 22).find? (fun e => rate p (e+dd p) ≤ Qg * rate p e)).getD 21
def opts (p : ℕ) : List State := (List.range (dd p + ee p)).map (atom p)
lemma caps : smPr.all (fun p => decide (0 < dd p ∧ 77167 ≤ p^dd p ∧ rate p (ee p+dd p) ≤ Qg*rate p (ee p))) = true := by decide +kernel
lemma rcaps {r g : ℕ → ℚ≥0} (hs : ∀ a, r (a+1) = g a * r a) (hm : Antitone g) (e d : ℕ) (h : r (e+d) ≤ Qg*r e) (u : ℕ) : r (e+u+d) ≤ Qg*r (e+u) := by
  induction u with
  | zero => simpa using h
  | succ u ih =>
    rw [show e+(u+1)+d = (e+u+d)+1 by omega, show e+(u+1) = (e+u)+1 by omega, hs (e+u+d), hs (e+u)]
    rw [mul_left_comm Qg]; exact mul_le_mul' (hm (by omega)) ih
lemma cover_atom {p : ℕ} (hp : p ∈ smPr) (a : ℕ) : covers (opts p) (atom p a) := by
  have h := List.all_eq_true.mp caps p hp; simp only [decide_eq_true_eq] at h
  have hp' := (sm_spec.mp hp).2
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a < dd p + ee p
    · exact ⟨atom p a,List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩, dr _⟩
    have he : ee p + (a - dd p - ee p) = a - dd p := by omega
    have hd : (a-dd p) + dd p = a := by omega
    apply postC (ih (a-dd p) (by omega))
    use 1; rw [zpow_one, ← hd, Nat.add_sub_cancel]
    constructor
    · change (p:ℚ≥0)^(a-dd p) * 77167 ≤ (p:ℚ≥0)^(a-dd p+dd p)
      rw [pow_add]; apply mul_le_mul_of_nonneg_left _ zero_le; exact_mod_cast h.2.1
    · change rate p (a-dd p + dd p) ≤ rate p (a-dd p)*Qg
      rw [mul_comm, ←he]; exact rcaps (rg hp') (ge_g hp'.two_le) _ _ h.2.2 _

def A : State := (301,rate 301 2 / rate 301 1)
def tailOpt : List State := [1,A]
lemma covers_A (k : ℕ) : covers tailOpt (A^k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> simp only [pow_zero,pow_one] <;> exact ⟨_,by simp [tailOpt],dr _⟩
    have hstep : cd (1:State) (A^2) := ⟨1, by rw [zpow_one,one_mul]; exact ⟨by decide +kernel,by decide +kernel⟩⟩
    have h := cm (dr (A^(k-2))) hstep; rw [mul_one,←pow_add,show k-2+2=k by omega] at h
    exact postC (ih _ (by omega)) h
lemma gap {p : ℕ} (hp : p.Prime) (h : 77153 < p) : 77167 ≤ p := by by_contra! hn; interval_cases p <;> norm_num at hp
lemma big_atom {p : ℕ} (hp : p.Prime) (h300 : 300 < p) (e : ℕ) : ∃ k : ℕ, cd (A^k * atom p (degP p)) (atom p e) := by
  have r1 : rate p 1 = G p 0 := by simpa [rate] using rg hp 0
  have deg : degP p = if p ≤ 77153 then 1 else 0 := by unfold degP; split_ifs <;> omega
  have r0 : atom p 0 = 1 := Prod.ext (pow_zero _) rfl
  have b0 : cd (atom p (degP p)) (atom p 0) := by
    rw [deg]; split_ifs with hh
    · use -1; rw [zpow_neg_one,r0]; constructor
      · change (p:ℚ≥0)^1*Qp⁻¹ ≤ 1; rw [pow_one,←div_eq_mul_inv]; apply (div_le_one (by decide +kernel : 0<Qp)).2; change (p:ℚ≥0) ≤ 77167; exact_mod_cast (by omega : p ≤ 77167)
      · change 1 ≤ rate p 1*Qg⁻¹; rw [←div_eq_mul_inv,r1]; apply (one_le_div (by decide +kernel : 0<Qg)).2
        exact (show Qg = G 77167 0 by decide +kernel) ▸ gp hp.two_le (by omega : p ≤ 77167) 0
    · exact dr _
  have b1 : cd (atom p (degP p)) (atom p 1) := by
    rw [deg]; split_ifs with hh
    · exact dr _
    · have h := gap hp (by omega)
      use 1; rw [r0,zpow_one,one_mul]; constructor
      · change (77167:ℚ≥0) ≤ (p:ℚ≥0)^1; rw [pow_one]; exact_mod_cast h
      · change rate p 1 ≤ Qg; rw [r1, show Qg = G 77167 0 by decide +kernel]; exact gp (by decide) h 0
  cases e with
  | zero => exact ⟨0,by simpa using b0⟩
  | succ e =>
    induction e with
    | zero => exact ⟨0,by simpa using b1⟩
    | succ a ih =>
      obtain ⟨k,hk⟩ := ih
      have hA : cd (A*atom p (a+1)) (atom p (a+1+1)) := by
        apply dz; constructor
        · change 301*(p:ℚ≥0)^(a+1) ≤ (p:ℚ≥0)^(a+1+1); rw [pow_succ' (p:ℚ≥0) (a+1)]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 301 ≤ p from h300)) zero_le
        · change rate p (a+1+1) ≤ A.2*rate p (a+1); rw [rg hp]; apply mul_le_mul_of_nonneg_right _ zero_le
          exact ((ge_g hp.two_le) (show 1 ≤ a+1 by omega)).trans ((gp (by decide) h300 1).trans (show G 301 1 ≤ A.2 by decide +kernel))
      use k+1; rw [pow_succ',mul_assoc]; exact ct (cm (dr A) hk) hA

def sMerge : ℕ → List State → List State → List State
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x::xs, y::ys => if x.1 ≤ y.1 then x :: sMerge k xs (y::ys) else y :: sMerge k (x::xs) ys

def sSort : ℕ → List State → List State
  | 0, xs => xs
  | k+1, xs => if xs.length ≤ 1 then xs else let n := xs.length/2; sMerge xs.length (sSort k (xs.take n)) (sSort k (xs.drop n))
lemma mm (k : ℕ) (x : State) (l r : List State) : x ∈ sMerge k l r ↔ x ∈ l ∨ x ∈ r := by
  induction k generalizing l r with
  | zero => simp [sMerge]
  | succ k ih => cases l <;> cases r <;> simp [sMerge] <;> split_ifs <;> simp [ih] <;> tauto
lemma ms (k : ℕ) (x : State) (l : List State) : x ∈ sSort k l ↔ x ∈ l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [sSort]; split_ifs
    · rfl
    · dsimp only; rw [mm,ih,ih,←List.mem_append,List.take_append_drop]

def collect : List State → State → List State
  | [], _ => []
  | x::xs, b => if b.1 ≤ x.1 ∧ x.2 ≤ b.2 then collect xs b else x::collect xs x

def prune (xs : List State) :=
  let peak := xs.foldl (fun b x => if b.2 ≤ x.2 then x else b) (0,0)
  peak :: collect (sSort 13 xs) (peak/W)
lemma coll {t : State} {xs : List State} (ht : t ∈ xs) (b : State) : cd b t ∨ covers (collect xs b) t := by
  induction xs generalizing b with
  | nil => simp at ht
  | cons a xs ih =>
    rw [collect]; split_ifs with h
    · rcases List.mem_cons.mp ht with rfl|hh
      · exact Or.inl (dz h)
      · exact ih hh b
    · right; rcases List.mem_cons.mp ht with rfl|hh
      · exact ⟨_,List.mem_cons_self,dr _⟩
      · rcases ih hh a with hh|⟨s,hs,hh⟩
        · exact ⟨a,List.mem_cons_self,hh⟩
        · exact ⟨s,List.mem_cons_of_mem _ hs,hh⟩
lemma cp {t : State} {xs : List State} (ht : t ∈ xs) : covers (prune xs) t := by
  unfold prune
  rcases coll ((ms 13 t xs).mpr ht) _ with h|⟨s,hs,h⟩
  · exact ⟨_,List.mem_cons_self,ct (cw _).2 h⟩
  · exact ⟨s,List.mem_cons_of_mem _ hs,h⟩
def stepS (ys xs : List State) := prune (ys.flatMap fun y => xs.map (fun x => normS 10 (x*y)))
lemma cstep {xs ys : List State} {a b : State} (ha : covers xs a) (hb : covers ys b) : covers (stepS ys xs) (a*b) := by
  obtain ⟨x,hx,hx'⟩ := ha; obtain ⟨y,hy,hy'⟩ := hb
  obtain ⟨z,hz,h⟩ := cp (xs := ys.flatMap fun y => xs.map (fun x => normS 10 (x*y))) (List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
  exact ⟨z,hz,ct h (ct (cn 10 (x*y)).1 (cm hx' hy'))⟩
lemma cfold (e : ℕ → ℕ) (ps : List ℕ) (ho : ∀ p ∈ ps, covers (opts p) (atom p (e p))) (xs : List State) (a : State) (ha : covers xs a) : covers (ps.foldl (fun xs p => stepS (opts p) xs) xs) ((ps.map (fun p => atom p (e p))).prod * a) := by
  induction ps generalizing xs a with
  | nil => simpa using ha
  | cons p ps ih =>
    simpa [mul_comm,mul_left_comm,mul_assoc] using ih (fun q h => ho q (List.mem_cons_of_mem p h)) _ _ (cstep ha (ho p List.mem_cons_self))

def front := smPr.foldl (fun xs p => stepS (opts p) xs) tailOpt
def testF (x g : State) : Prop := (1 ≤ x.1 ∧ 0 < x.2) ∧ (x.1 < g.1 → x.2 < g.2) ∧ x.2 < g.2*Qg
instance (x g : State) : Decidable (testF x g) := by unfold testF; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
lemma nums : front.all (fun x => decide (testF x (normS 200 (smallS degP)))) = true ∧ (normS 200 (smallS degP)).1 ≤ Qp := by decide +kernel
lemma test_spec {x g y : State} (hx : testF x g) (hg : g.1 ≤ Qp) (hc : cd x y) (hy : y.1 < g.1) : y.2 < g.2 := by
  obtain ⟨z,hc₁,hc₂⟩ := hc
  change x.1*Qp^z ≤ y.1 at hc₁
  change y.2 ≤ x.2*Qg^z at hc₂
  have hqp : 1 ≤ Qp := by decide +kernel
  have hqg : 1 ≤ Qg := by decide +kernel
  rcases lt_trichotomy z 0 with hn|rfl|hp
  · have hh : Qg^z ≤ Qg^(-1:ℤ) := zpow_le_zpow_right₀ hqg (by omega)
    have ht := hc₂.trans (mul_le_mul_of_nonneg_left hh zero_le)
    rw [zpow_neg_one,←div_eq_mul_inv] at ht
    exact ht.trans_lt ((div_lt_iff₀ (zero_lt_one.trans_le hqg)).mpr hx.2.2)
  · simp only [zpow_zero,mul_one] at hc₁ hc₂
    exact hc₂.trans_lt (hx.2.1 (hc₁.trans_lt hy))
  · have hh := zpow_le_zpow_right₀ hqp (show (1:ℤ) ≤ z by omega)
    rw [zpow_one] at hh
    exact False.elim (not_lt_of_ge (hg.trans (hh.trans ((le_mul_of_one_le_left zero_le hx.1.1).trans hc₁))) hy)
lemma final_spec {x s y b : State} {k : ℕ} (hb1 : 0 < b.1) (hb2 : 0 < b.2) (hxy : cd (x*b) y) (hx : testF x (normS k s)) (hg : (normS k s).1 ≤ Qp) (hy : y.1 < s.1*b.1) : y.2 < s.2*b.2 := by
  obtain ⟨z,hz⟩ := norm_eq k s
  rw [hz] at hg hx
  have c0 : cd x (y/b) := by
    obtain ⟨v,hv₁,hv₂⟩ := hxy
    use v; constructor
    · apply (le_div_iff₀ hb1).mpr
      change x.1*b.1*Qp^v ≤ y.1 at hv₁
      change x.1*Qp^v*b.1 ≤ y.1
      rwa [mul_right_comm]
    · apply (div_le_iff₀ hb2).mpr
      change y.2 ≤ x.2*b.2*Qg^v at hv₂
      change y.2 ≤ x.2*Qg^v*b.2
      rwa [mul_right_comm]
  have c1 : cd x (y/b*W^z) := ct c0 ⟨z,le_rfl,le_rfl⟩
  have hp : 0 < Qp^z := zpow_pos (by decide +kernel) _
  have ht := test_spec hx hg c1 (mul_lt_mul_of_pos_right ((div_lt_iff₀ hb1).mpr hy) hp)
  exact (div_lt_iff₀ hb2).mp (lt_of_mul_lt_mul_right (show y.2 / b.2 * Qg^z < s.2 * Qg^z from ht) zero_le)
lemma verified (k : ℕ) (e : ℕ → ℕ) (b y : State) (h1 : 0 < b.1) (h2 : 0 < b.2) (h : cd (A^k*b) y) (hlt : (smallS e*y).1 < (smallS degP*b).1) : (smallS e*y).2 < (smallS degP*b).2 := by
  have hh : covers front (smallS e*A^k) := cfold e smPr (fun _ hp => cover_atom hp _) _ _ (covers_A k)
  obtain ⟨x,hx,hx'⟩ := hh
  have hfinal := cm (dr (smallS e)) h
  rw [←mul_assoc] at hfinal
  exact final_spec h1 h2 (ct (cm hx' (dr b)) hfinal) (of_decide_eq_true (List.all_eq_true.mp nums.1 x hx)) nums.2 hlt

def shape (s : Finset ℕ) (e : ℕ → ℕ) := ∏ p ∈ s, p^(e p)
def shapeS (s : Finset ℕ) (e : ℕ → ℕ) := ∏ p ∈ s, atom p (e p)
lemma shape_eq (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (e : ℕ → ℕ) : valS (shape s e) = shapeS s e := by
  unfold shape shapeS
  induction s using Finset.induction_on with
  | empty => simp [valS]
  | @insert p s hp ih =>
    have hp' := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q h => hs q (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hp,Finset.prod_insert hp,valS_mul _,atom_eq hp',ih hs']
    apply Nat.Coprime.prod_right
    intro q hq; exact (((Nat.coprime_primes hp' (hs' q hq)).mpr (fun h => hp (h ▸ hq))).pow_left _).pow_right _
lemma rep {n : ℕ} (hn : 0 < n) {s : Finset ℕ} (hs : n.primeFactors ⊆ s) : n = shape s (n.factorization) := by
  calc
    n = _ := Nat.prod_primeFactors_pow_factorization hn.ne'
    _ = _ := Finset.prod_subset hs (by intro p _ hp; rw [show n.factorization p = 0 by simpa [←Nat.support_factorization] using hp,pow_zero])
lemma sm_repr (e : ℕ → ℕ) : smallS e = shapeS smPr.toFinset e := by
  have h (ps : List ℕ) (hn : ps.Nodup) : (ps.map (fun p => atom p (e p))).prod = shapeS ps.toFinset e := by
    induction ps with
    | nil => simp [shapeS]
    | cons p ps ih => simp_all [shapeS,List.nodup_cons]
  apply h; exact List.Nodup.filter _ List.nodup_range
lemma decomp {n : ℕ} (hn : 0 < n) {b : Finset ℕ} (hd : Disjoint smPr.toFinset b) (hb : ∀ p ∈ b, Nat.Prime p) (hsub : n.primeFactors ⊆ smPr.toFinset ∪ b) (e : ℕ → ℕ) (he : ∀ p, Nat.Prime p → n.factorization p = e p) : valS n = smallS e * shapeS b e := by
  let s := smPr.toFinset ∪ b
  have hs : ∀ p ∈ s, Nat.Prime p := by intro p h; rcases Finset.mem_union.mp h with h|h; exact (sm_spec.mp (List.mem_toFinset.mp h)).2; exact hb p h
  have hshape : n = shape s e := (rep hn hsub).trans (Finset.prod_congr rfl fun p h => by rw [he p (hs p h)])
  exact (congrArg valS hshape).trans ((shape_eq s hs e).trans (by simp [shapeS,s,Finset.prod_union hd,sm_repr]))
lemma tail_pos {b : Finset ℕ} (hb : ∀ p ∈ b, Nat.Prime p) (e : ℕ → ℕ) : 0 < (shapeS b e).1 ∧ 0 < (shapeS b e).2 := by
  induction b using Finset.induction_on with
  | empty => simp [shapeS]
  | @insert p b hp ih =>
    have hp' := hb p (Finset.mem_insert_self _ _)
    have ⟨hb₁,hb₂⟩ := ih (fun q h => hb q (Finset.mem_insert_of_mem h))
    have hpp : 0 < (p:ℚ≥0) := by exact_mod_cast hp'.pos
    have hrate : 0 < rate p (e p) := by
      cases e p with
      | zero => exact zero_lt_one
      | succ a =>
        apply div_pos
        · exact_mod_cast Nat.sub_pos_of_lt (one_lt_pow₀ hp'.one_lt (by omega : a+2 ≠ 0))
        · exact_mod_cast Nat.mul_pos (pow_pos hp'.pos a) (pow_pos (Nat.sub_pos_of_lt hp'.one_lt) 2)
    rw [shapeS, Finset.prod_insert hp]; exact ⟨mul_pos (pow_pos hpp _) hb₁,mul_pos hrate hb₂⟩
lemma block {b : Finset ℕ} (e d : ℕ → ℕ) (ha : ∀ p ∈ b, ∃ k : ℕ, cd (A^k*atom p (d p)) (atom p (e p))) : ∃ k : ℕ, cd (A^k*shapeS b d) (shapeS b e) := by
  induction b using Finset.induction_on with
  | empty => exact ⟨0,0,by simp [shapeS,D]⟩
  | @insert p b hp ih =>
    obtain ⟨k,hk⟩ := ha p (Finset.mem_insert_self _ _)
    obtain ⟨l,hl⟩ := ih (fun q h => ha q (Finset.mem_insert_of_mem h))
    use k+l; simpa [shapeS,hp,pow_add,mul_mul_mul_comm] using cm hk hl
lemma rec_final {n : ℕ} (hn : 0 < n) (he : ∀ p, Nat.Prime p → n.factorization p = degP p) : IsRecord n := by
  refine ⟨hn, fun m hm hmn => ?_⟩
  change F m < F n
  rw [←fState m,←fState n]
  change (valS m).2 < (valS n).2
  let b := (m.primeFactors ∪ n.primeFactors) \ smPr.toFinset
  have hb : ∀ p ∈ b, 300 < p ∧ Nat.Prime p := by
    intro p h; obtain ⟨hh,hs⟩ := Finset.mem_sdiff.mp h
    have hp : Nat.Prime p := by rcases Finset.mem_union.mp hh with h|h <;> exact Nat.prime_of_mem_primeFactors h
    exact ⟨by by_contra! hz; exact hs (List.mem_toFinset.mpr (sm_spec.mpr ⟨hz,hp⟩)),hp⟩
  have hbp : ∀ p ∈ b, Nat.Prime p := fun p h => (hb p h).2
  have hd : Disjoint smPr.toFinset b := Finset.disjoint_left.mpr fun _ h hh => (Finset.mem_sdiff.mp hh).2 h
  have hs : m.primeFactors ∪ n.primeFactors ⊆ smPr.toFinset ∪ b := by intro p h; by_cases hh : p ∈ smPr.toFinset; exact Finset.mem_union_left _ hh; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,hh⟩)
  have hm' := decomp hm hd hbp (Finset.subset_union_left.trans hs) m.factorization (fun _ _ => rfl)
  have hn' := decomp hn hd hbp (Finset.subset_union_right.trans hs) degP he
  obtain ⟨k,hk⟩ := block m.factorization degP (fun p hp => big_atom (hb p hp).2 (hb p hp).1 _)
  have hlt : (valS m).1 < (valS n).1 := by change (m:ℚ≥0) < n; exact_mod_cast hmn
  rw [hm',hn'] at hlt ⊢
  exact verified k _ _ _ (tail_pos hbp degP).1 (tail_pos hbp degP).2 hk hlt

lemma drop_eq {p n a : ℕ} (hp : p.Prime) (hn : 0 < n) (he : n.factorization p = a+1) : F n = gain p a * F (n / p) := by
  let c := n / p ^ n.factorization p
  have hc : p.Coprime c := Nat.coprime_ordCompl hp hn.ne'
  have hmul : p^(a+1)*c = n := he ▸ Nat.ordProj_mul_ordCompl_eq_self n p
  have hdiv : n / p = p^a * c := by rw [←hmul, pow_succ, Nat.mul_right_comm, Nat.mul_div_cancel _ hp.pos]
  rw [hdiv, ← hmul, F_mul (hc.pow_left _), F_mul (hc.pow_left _), gain_eq hp]; ring
lemma plateau {p q n a : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 0 < n) (hpq : p < q) (he : n.factorization p = a+1) (he' : n.factorization q = a+1) : ¬ IsRecord (n/p) := by
  have hd : q ∣ n := hq.dvd_iff_one_le_factorization hn.ne' |>.mpr (by omega)
  have hqd : 0 < n/q := Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos
  have hsize : n/q < n/p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    calc
      p * (n/q) < q * (n/q) := Nat.mul_lt_mul_of_pos_right hpq hqd
      _ = n := Nat.mul_div_cancel' hd
      _ = p * (n/p) := (Nat.mul_div_cancel' (hp.dvd_iff_one_le_factorization hn.ne' |>.mpr (by omega))).symm
  intro hr
  have hx : F (n/q) < F (n/p) := hr.2 (n/q) hqd hsize
  have hv := gain_p hp.two_le hpq.le a
  have hf : 0 ≤ F (n/q) := by unfold F; positivity
  have hh := mul_lt_mul_of_pos_left hx (gain_pos hp.two_le a)
  linarith only [hh, mul_le_mul_of_nonneg_right hv hf, drop_eq hp hn he, drop_eq hq hn he']

abbrev Fac := List (ℕ × ℕ)
def valueF (w : Fac) := (w.map (fun z => z.1 ^ z.2)).prod
def quotF (w : Fac) := (w.map (fun z => ratR z.1 z.2)).prod
def baseP : List ℕ := [2,3,5,7,11,19,47,277,77153]
def endsP : List ℕ := [2,3,5,7,19,47,277,77153]
def baseE : List ℕ := [17,10,7,6,4,4,3,2,1]
def baseF : Fac := baseP.zip baseE
lemma prime_base {p : ℕ} (h : p ∈ baseP) : p.Prime := by
  simp [baseP] at h; rcases h with h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num
def goodF : Fac → Bool
  | [] => true
  | (p,a)::w => decide (p ∈ baseP ∧ (p^a).Coprime (valueF w)) && goodF w
lemma quotF_correct (w : Fac) (h : goodF w = true) : F (valueF w) = quotF w := by
  induction w with
  | nil => simp [valueF, quotF, F]
  | cons z w ih =>
    obtain ⟨p,a⟩ := z
    simp only [goodF, Bool.and_eq_true, decide_eq_true_eq] at h
    change F (p^a * valueF w) = ratR p a * quotF w
    rw [F_mul h.1.2, r_eq (prime_base h.1.1), ih h.2]
def qFac (q : ℕ) : Fac := baseF.map (fun (p,e) => (p, if p = q then e-1 else e))
def altF (q : ℕ) : Fac := baseP.zip (match q with
  | 2 => [17,11,7,6,5,4,3,1,1]
  | 3 => [18,11,7,6,5,4,2,1,1]
  | 5 => [19,11,7,6,5,4,2,1,1]
  | 7 | 19 => [19,11,7,6,4,4,3,1,1]
  | 47 => [17,11,7,6,4,4,3,1,1]
  | 277 => [17,11,7,6,4,3,2,2,1]
  | _ => [17,11,7,6,4,3,2,1,1])
def cert (q : ℕ) := goodF (altF q) && goodF (qFac q) && decide (0 < q ∧ 0 < valueF (altF q) ∧ valueF (altF q) < valueF (qFac q) ∧ quotF (qFac q) ≤ quotF (altF q) ∧ valueF (qFac q) * q = valueF baseF ∧ valueF (qFac q) ∣ baseP.prod^20 ∧ valueF (altF q) ∣ baseP.prod^20)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma cert_all : endsP.all cert = true := by decide +kernel
lemma endpoint_not_record {q c : ℕ} (hq : q ∈ endsP) (hc : 0 < c) (hcop : baseP.prod.Coprime c) : ¬ IsRecord (valueF baseF * c / q) := by
  have h := List.all_eq_true.mp cert_all q hq
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨ha,hb⟩, hqpos, hn, hm, hf, he, h₁, h₂⟩
  rw [← he, Nat.mul_right_comm, Nat.mul_div_cancel _ hqpos]
  intro hr
  have hx : F (valueF (altF q)*c) < F (valueF (qFac q)*c) := hr.2 (valueF (altF q)*c) (Nat.mul_pos hn hc) (Nat.mul_lt_mul_of_pos_right hm hc)
  rw [F_mul (Nat.Coprime.of_dvd_left h₁ (hcop.pow_left 20)), F_mul (Nat.Coprime.of_dvd_left h₂ (hcop.pow_left 20)), quotF_correct _ ha, quotF_correct _ hb] at hx
  exact not_lt_of_ge (mul_le_mul_of_nonneg_right hf (by unfold F; positivity)) hx

def powProd (s : Finset ℕ) : ℕ := ∏ p ∈ s, p^(degP p)
def cofset (B : ℕ) := ((Finset.range (B+1)).filter Nat.Prime) \ baseP.toFinset
def wit (B : ℕ) := valueF baseF * powProd (cofset B)
lemma pp_fact {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) (p : ℕ) : (powProd s).factorization p = if p ∈ s then degP p else 0 := by
  unfold powProd; rw [Nat.factorization_prod_apply (fun q h => pow_ne_zero _ (hs q h).ne_zero)]
  calc
    _ = ∑ q ∈ s, (if q = p then degP p else 0) := by
      apply Finset.sum_congr rfl; intro q hq; rw [(hs q hq).factorization_pow]; by_cases e : q = p <;> simp_all
    _ = _ := by simp
lemma pp_pos {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) : 0 < powProd s := Finset.prod_pos (fun q h => pow_pos (hs q h).pos _)
lemma cofset_def {B p : ℕ} : p ∈ cofset B ↔ p ≤ B ∧ p.Prime ∧ p ∉ baseP := by simp [cofset, and_assoc]
lemma cofset_prime (B : ℕ) : ∀ q ∈ cofset B, Nat.Prime q := fun _ h => (cofset_def.mp h).2.1
lemma cofcop (B : ℕ) : baseP.prod.Coprime (powProd (cofset B)) := by
  apply Nat.coprime_list_prod_left_iff.mpr; intro p h; apply Nat.Coprime.prod_right; intro q hq; apply Nat.Coprime.pow_right
  exact (Nat.coprime_primes (prime_base h) (cofset_prime B q hq)).mpr (fun e => (cofset_def.mp hq).2.2 (e ▸ h))
lemma locPP : valueF baseF = powProd baseP.toFinset := by decide +kernel
lemma wit_fact {B : ℕ} (hB : 77153 ≤ B) (p : ℕ) (hp : p.Prime) : (wit B).factorization p = degP p := by
  have hbl : ∀ q ∈ baseP.toFinset, Nat.Prime q := fun _ h => prime_base (List.mem_toFinset.mp h)
  rw [wit, locPP, Nat.factorization_mul (pp_pos hbl).ne' (pp_pos (cofset_prime B)).ne', Finsupp.add_apply, pp_fact hbl, pp_fact (cofset_prime B)]
  by_cases h : p ∈ baseP
  · simp [cofset_def,h]
  by_cases h' : p ≤ B
  · simp [cofset_def,h,h',hp]
  · simp [cofset_def,h,h',deg_far (show 77153 < p by omega)]
lemma wit_large (B : ℕ) : 1 < wit B := (by decide : 1 < valueF baseF).trans_le (Nat.le_mul_of_pos_right _ (pp_pos (cofset_prime B)))
lemma not_parent_main {n : ℕ} (ep : ∀ q ∈ endsP, ¬ IsRecord (n / q)) (hpos : 0 < n) (fac : ∀ q, q.Prime → n.factorization q = degP q) (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : ¬ IsRecord (n / p) := by
  by_cases h : p ∈ endsP
  · exact ep p h
  have he := (hp.dvd_iff_one_le_factorization hpos.ne').mp hd
  rw [fac p hp] at he
  have hple : p ≤ 77153 := by by_contra! hn; rw [deg_far hn] at he; omega
  simp [endsP] at h
  have hp2 := hp.two_le
  have hbig : 7 < p := by by_contra! hz; interval_cases p <;> first | omega | norm_num at hp
  have finish (q a : ℕ) (hq : q.Prime) (hlt : p < q) (hep : degP p = a+1) (heq : degP q = a+1) : ¬IsRecord (n / p) := plateau hp hq hpos hlt ((fac p hp).trans hep) ((fac q hq).trans heq)
  by_cases h19 : p ≤ 19
  · exact finish 19 3 (by norm_num) (by omega) (deg_4 hbig h19) (by decide)
  by_cases h47 : p ≤ 47
  · exact finish 47 2 (by norm_num) (by omega) (deg_3 (by omega) h47) (by decide)
  by_cases h277 : p ≤ 277
  · exact finish 277 1 (by norm_num) (by omega) (deg_2 (by omega) h277) (by decide)
  exact finish 77153 0 (prime_base (by decide)) (by omega) (deg_1 (by omega) hple) (by decide)
lemma no_wit (B : ℕ) (hB : 77153 ≤ B) (par : ∀ t : ℕ, IsRecord t → 1 < t → ∃ p : ℕ, Nat.Prime p ∧ p ∣ t ∧ IsRecord (t/p)) : False := by
  have h := wit_large B
  have hp := Nat.zero_lt_one.trans h
  obtain ⟨p,hp',hd,hr⟩ := par _ (rec_final hp (wit_fact hB)) h
  exact not_parent_main (fun _ hq => endpoint_not_record hq (pp_pos (cofset_prime B)) (cofcop B)) hp (wit_fact hB) p hp' hd hr
end RC

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a018894.main) := by
  intro h
  exact RC.no_wit 77153 le_rfl h