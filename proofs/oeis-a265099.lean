import OMAStatements.S_oeis_a265099
import Mathlib.RingTheory.ZMod.UnitsCyclic

open Function OMA.S_oeis_a265099
namespace A265099

def cnt (k t r : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i => (collatzStep^[i]) k % 2 = r)).card

structure Path (k t a b : ℕ) : Prop where
  pos : 0 < k
  last : (collatzStep^[t]) k = 1
  first : ∀ i : ℕ, i < t → (collatzStep^[i]) k ≠ 1
  evenCount : cnt k t 0 = a
  oddCount : cnt k t 1 = b

lemma steps_eq {k t a b : ℕ} (p : Path k t a b) : steps k = t := by
  let S : Set ℕ := {i | (collatzStep^[i]) k = 1}
  change sInf S = t
  have ht : t ∈ S := p.last
  have hmin : sInf S ∈ S := Nat.sInf_mem ⟨t, ht⟩
  exact le_antisymm (Nat.sInf_le ht) (Nat.le_of_not_gt fun h => p.first _ h hmin)

lemma halvings_eq {k t a b : ℕ} (p : Path k t a b) : halvings k = a := by
  unfold halvings
  rw [steps_eq p, ← p.evenCount]
  unfold cnt
  let P : ℕ → Bool := fun i => decide ((collatzStep^[i]) k % 2 = 0)
  change ((List.range t).filter P).length = _
  have hr : (List.range t).toFinset = Finset.range t := by ext i; simp
  have hnd := (List.nodup_range (n := t)).filter P
  rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter, hr]
  simp [P]

lemma counts_add (k t : ℕ) : cnt k t 0 + cnt k t 1 = t := by
  have h : ∀ i : ℕ, (collatzStep^[i]) k % 2 = 1 ↔ ¬ (collatzStep^[i]) k % 2 = 0 := by
    intro i
    omega
  unfold cnt
  simp only [h]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_range]

lemma triplings_eq {k t a b : ℕ} (p : Path k t a b) : triplings k = b := by
  rw [triplings, steps_eq p, halvings_eq p]
  have h := counts_add k t
  rw [p.evenCount, p.oddCount] at h
  omega

def shift : ℕ ↪ ℕ := ⟨Nat.succ, fun _ _ h => Nat.succ.inj h⟩

@[simp] lemma shift_apply (i : ℕ) : shift i = i+1 := rfl

lemma range_cons (t : ℕ) : Finset.range (t+1) = insert 0 ((Finset.range t).map shift) := by
  ext i
  cases i <;> simp [Finset.mem_map]

lemma count_cons (k t r : ℕ) :
    cnt k (t+1) r = cnt (collatzStep k) t r + if k % 2 = r then 1 else 0 := by
  let S := (Finset.range t).filter (fun i => (collatzStep^[i]) (collatzStep k) % 2 = r)
  have hz : 0 ∉ S.map shift := by simp [Finset.mem_map]
  unfold cnt
  rw [range_cons, Finset.filter_insert, Finset.filter_map]
  simp only [Function.comp_def, Function.iterate_zero_apply]
  rw [show (Finset.range t).filter (fun i => (collatzStep^[shift i]) k % 2 = r) = S by
    simp only [S, shift_apply, Function.iterate_succ_apply]; rfl]
  by_cases h : k % 2 = r <;> simp [h, Finset.card_insert_of_notMem hz, S]

lemma prepend {k y t a b : ℕ} (p : Path y t a b) (hk : 1 < k)
    (hs : collatzStep k = y) :
    Path k (t+1) (a + if k % 2 = 0 then 1 else 0) (b + if k % 2 = 1 then 1 else 0) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.iterate_succ_apply, hs] using p.last
  · intro i hi
    cases i with
    | zero => simpa using (show k ≠ 1 by omega)
    | succ i => simpa only [Function.iterate_succ_apply, hs] using p.first i (by omega)
  · rw [count_cons, hs, p.evenCount]
  · rw [count_cons, hs, p.oddCount]

lemma basePath : Path 1 0 0 0 := by
  constructor <;> simp [cnt]

lemma evenPath {k t a b : ℕ} (p : Path k t a b) : Path (2*k) (t+1) (a+1) b := by
  have hk : 1 < 2*k := by have := p.pos; omega
  have hs : collatzStep (2*k) = k := by simp [collatzStep]
  simpa using prepend p hk hs

lemma oddPath {k t a b : ℕ} (h : k % 2 = 1) (hk : 1 < k)
    (p : Path (3*k+1) t a b) : Path k (t+1) a (b+1) := by
  have hs : collatzStep k = 3*k+1 := by simp [collatzStep, h]
  simpa [h] using prepend p hk hs

lemma scalePath {k t a b : ℕ} (p : Path k t a b) (e : ℕ) :
    Path (2^e*k) (t+e) (a+e) b := by
  induction e with
  | zero => simpa using p
  | succ e ih => simpa only [pow_succ', mul_assoc, Nat.add_succ] using evenPath ih

structure Profile (d b M : ℕ) : Prop where
  pos : 0 < d
  unit : ¬ 3 ∣ d
  lengthPos : 0 < b
  big : 2 ≤ M
  realize : ∀ a k : ℕ, M ≤ k → 2^a = 3^b*k+d → ∃ t, Path k t a b

lemma baseProfile : Profile 1 1 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro a k hk h
  have h' : 2^a = 3*k+1 := by simpa using h
  have ha : 0 < a := by
    by_contra! ha
    have : a = 0 := by omega
    simp [this] at h'
    omega
  have he : 2 ∣ 3*k+1 := by rw [← h']; exact dvd_pow_self _ (by omega)
  have ho : k % 2 = 1 := by omega
  have hp := scalePath basePath a
  rw [mul_one, h'] at hp
  exact ⟨a+1, oddPath ho (by omega) (by simpa using hp)⟩

lemma extendProfile {d b M : ℕ} (p : Profile d b M) (e : ℕ) (he : 0 < e) :
    Profile (2^e*d + 3^b) (b+1) (2^e*M) := by
  have he2 : 2 ≤ (2:ℕ)^e := by
    calc
      2 = 2^1 := by norm_num
      _ ≤ 2^e := by gcongr <;> omega
  have hcop : Nat.Coprime ((2:ℕ)^e) ((3:ℕ)^b) :=
    ((show Nat.Coprime 2 3 by decide).pow_left e).pow_right b
  refine ⟨by positivity, ?_, by omega, ?_, ?_⟩
  · have hb : 3 ∣ (3:ℕ)^b := dvd_pow_self _ (by have := p.lengthPos; omega)
    have h2 : ¬ 3 ∣ (2:ℕ)^e :=
      ((Nat.prime_three.coprime_iff_not_dvd).mp ((show Nat.Coprime 3 2 by decide).pow_right e))
    intro h
    exact (Nat.prime_three.dvd_mul.mp ((Nat.dvd_add_iff_left hb).mpr h)).elim h2 p.unit
  · exact le_trans he2 (by have := p.big; simpa using Nat.mul_le_mul_left (2^e) (show 1 ≤ M by omega))
  · intro a k hk h
    have hd := p.pos
    have h' : 2^a = 3^b*(3*k+1)+2^e*d := by rw [h, pow_succ]; ring
    have hle : (2:ℕ)^e ≤ 2^a := by
      calc
        2^e ≤ 2^e*d := by simpa using Nat.mul_le_mul_left (2^e) (show 1 ≤ d by omega)
        _ ≤ 2^a := by rw [h']; omega
    have hea : e ≤ a := by
      by_contra! hl
      exact (not_lt_of_ge hle) (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hl)
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hea
    rw [pow_add] at h'
    have hdiv : 2^e ∣ 3^b*(3*k+1) := by
      have hdvd : 2^e ∣ 3^b*(3*k+1) + 2^e*d := by rw [← h']; exact dvd_mul_right _ _
      exact (Nat.dvd_add_iff_left (dvd_mul_right (2^e) d)).mpr hdvd
    obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left hdiv
    have hyM : M ≤ y := by
      refine Nat.le_of_mul_le_mul_left (show 2^e*M ≤ 2^e*y from ?_) (by positivity)
      rw [← hy]; omega
    have hc : 2^c = 3^b*y + d := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^e)
      calc
        2^e*2^c = 3^b*(3*k+1)+2^e*d := h'
        _ = 2^e*(3^b*y+d) := by rw [hy]; ring
    obtain ⟨t, ht⟩ := p.realize c y hyM hc
    have ho : k % 2 = 1 := by
      have hp : 2 ∣ 3*k+1 := dvd_trans (dvd_pow_self _ (by omega : e ≠ 0)) ⟨y, hy⟩
      omega
    have hk2 : 1 < k := by
      have hM := p.big
      have hh : (2:ℕ)^e ≤ 2^e*M := by simpa using Nat.mul_le_mul_left (2^e) (show 1 ≤ M by omega)
      omega
    have hpath := scalePath ht e
    rw [← hy, add_comm c e] at hpath
    exact ⟨t+e+1, oddPath ho hk2 hpath⟩

lemma powerResidue (r d N : ℕ) (hd : ¬ 3 ∣ d) :
    ∃ s : ℕ, N ≤ s ∧ Nat.ModEq (3^(r+1)) (2^s) d := by
  classical
  let m : ℕ := 3^(r+1)
  let : NeZero m := ⟨by dsimp [m]; positivity⟩
  have cop : ∀ j : ℕ, ¬ 3 ∣ j → Nat.Coprime j m := by
    intro j hj
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hj).symm.pow_right _)
  let u := ZMod.unitOfCoprime 2 (cop 2 (by norm_num))
  let v := ZMod.unitOfCoprime d (cop d hd)
  have hu : (↑u : ZMod m) = 2 := by simp [u]
  have hv : (↑v : ZMod m) = d := by simp [v]
  have hcard : Fintype.card (ZMod m)ˣ = 3^r * 2 := by
    rw [ZMod.card_units_eq_totient]
    exact Nat.totient_prime_pow_succ Nat.prime_three r
  have hdiv : 3^r ∣ orderOf u := by
    have he : orderOf ((↑u : ZMod m)^2) = 3^r := by
      rw [hu, show (2 : ZMod m)^2 = 1 + (3 : ℕ) by ring]
      exact ZMod.orderOf_one_add_prime Nat.prime_three (by decide) r
    rw [← orderOf_units, ← he]
    exact orderOf_pow_dvd _
  have htwo : 2 ∣ orderOf u := by
    let f := ZMod.castHom (show 3 ∣ m by dsimp [m]; rw [pow_succ]; exact dvd_mul_left _ _) (ZMod 3)
    have hf : f (↑u : ZMod m) = 2 := by
      rw [hu]
      exact map_ofNat f 2
    have h3 : orderOf (2 : ZMod 3) = 2 := by
      apply orderOf_eq_prime
      · decide
      · decide
    rw [← orderOf_units, ← h3, ← hf]
    exact orderOf_map_dvd f.toMonoidHom _
  have ho : orderOf u = Fintype.card (ZMod m)ˣ := by
    apply Nat.dvd_antisymm orderOf_dvd_card
    rw [hcard]
    exact ((show Nat.Coprime 3 2 by decide).pow_left r).mul_dvd_of_dvd_of_dvd hdiv htwo
  let g : Fin (orderOf u) → (ZMod m)ˣ := fun i => u ^ (i : ℕ)
  have hg : Function.Injective g := by
    intro i j h
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (show (i : ℕ) < orderOf u from i.isLt)
      (show (j : ℕ) < orderOf u from j.isLt) h
  have hsur : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simpa using ho⟩).2
  obtain ⟨i, hi⟩ := hsur v
  have hs : u ^ ((i : ℕ) + N * orderOf u) = v := by
    change u ^ (i : ℕ) = v at hi
    rw [pow_add, mul_comm N (orderOf u), pow_mul, pow_orderOf_eq_one, one_pow, mul_one, hi]
  refine ⟨(i : ℕ) + N * orderOf u, ?_, ?_⟩
  · have hp : 1 ≤ orderOf u := orderOf_pos u
    simpa using (Nat.le_add_left_of_le (Nat.mul_le_mul_left N hp) : N * 1 ≤ (i : ℕ) + N * orderOf u)
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Units.val_pow_eq_pow_val, hu, hv, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun w : (ZMod m)ˣ => (↑w : ZMod m)) hs

lemma le_two_pow (a : ℕ) : a ≤ (2:ℕ)^a := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    have h : 0 < (2:ℕ)^n := by positivity
    omega

lemma findPath {d b M : ℕ} (p : Profile d b M) :
    ∃ k t a, Path k t a b ∧ 2^a = 3^b*k+d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt p.lengthPos)
  obtain ⟨a, ha, hm⟩ := powerResidue r d (3^(r+1)*M+d) p.unit
  have hbound : 3^(r+1)*M+d ≤ 2^a := le_trans ha (le_two_pow a)
  obtain ⟨k, hk⟩ := hm.symm.dvd'
  have heq : 2^a = 3^(r+1)*k+d := by omega
  have hkM : M ≤ k := by
    refine Nat.le_of_mul_le_mul_left (show 3^(r+1)*M ≤ 3^(r+1)*k from ?_) (by positivity)
    omega
  obtain ⟨t, ht⟩ := p.realize a k hkM heq
  exact ⟨k, t, a, ht, heq⟩

def Gaps (x : ℚ) : Prop := ∃ d b M : ℕ, Profile d b M ∧ x = (d : ℚ)/3^b

lemma gap_extend (e : ℕ) (he : 0 < e) {x : ℚ} (hx : Gaps x) :
    Gaps ((2^e*x+1)/3) := by
  obtain ⟨d, b, M, hp, rfl⟩ := hx
  refine ⟨_, _, _, extendProfile hp e he, ?_⟩
  push_cast
  rw [pow_succ (3 : ℚ) b]
  field_simp

lemma gap_seed : Gaps (53/27) := by
  have h : Gaps (1/3) := ⟨1, 1, 2, baseProfile, by norm_num⟩
  have h' := gap_extend 3 (by decide) h
  norm_num at h'
  have h'' := gap_extend 2 (by decide) h'
  norm_num at h'' ⊢
  exact h''

lemma expand (P : ℚ → Prop) (hs : P (53/27))
    (h₁ : ∀ x, P x → P ((2*x+1)/3)) (h₂ : ∀ x, P x → P ((4*x+1)/3))
    {l u : ℚ} (hl : 1 ≤ l) (hu : u ≤ 5/2) (hlu : l < u)
    (hn : ∀ x, l ≤ x → x < u → ¬ P x) :
    ∃ v w : ℚ, 1 ≤ v ∧ w ≤ 5/2 ∧ 9/8 * (u-l) ≤ w-v ∧
      ∀ x, v ≤ x → x < w → ¬ P x := by
  by_cases h : u ≤ 53/27
  · refine ⟨(3*l-1)/2, (3*u-1)/2, by linarith, by linarith, by linarith, ?_⟩
    intro x hx hy hp
    exact hn _ (by linarith) (by linarith) (h₁ x hp)
  · have h' : 53/27 < l := by
      by_contra! hh
      exact hn _ hh (lt_of_not_ge h) hs
    refine ⟨(9*l-7)/8, (9*u-7)/8, by linarith, by linarith, by linarith, ?_⟩
    intro x hx hy hp
    exact hn _ (by linarith) (by linarith) (h₂ _ (h₁ x hp))

lemma density (P : ℚ → Prop) (hs : P (53/27))
    (h₁ : ∀ x, P x → P ((2*x+1)/3)) (h₂ : ∀ x, P x → P ((4*x+1)/3))
    {l u : ℚ} (hl : 1 ≤ l) (hu : u ≤ 5/2) (hlu : l < u) :
    ∃ x, l ≤ x ∧ x < u ∧ P x := by
  by_contra! hh
  let δ := u-l
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hiter (n : ℕ) : ∃ v w : ℚ, 1 ≤ v ∧ w ≤ 5/2 ∧ δ + n * (δ/8) ≤ w-v ∧
      ∀ x, v ≤ x → x < w → ¬ P x := by
    induction n with
    | zero => exact ⟨l, u, hl, hu, by simp [δ], hh⟩
    | succ n ih =>
      obtain ⟨v, w, hv, hw, hsizing, hno⟩ := ih
      have hh' : δ ≤ w-v := le_trans (le_add_of_nonneg_right (by positivity)) hsizing
      obtain ⟨v', w', hv', hw', hs', hn'⟩ := expand P hs h₁ h₂ hv hw (by linarith) hno
      refine ⟨v', w', hv', hw', ?_, hn'⟩
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((12 : ℚ)/δ)
  have hh'' := (div_lt_iff₀ hd).mp hn
  obtain ⟨v, w, hv, hw, hb, _⟩ := hiter n
  linarith

end A265099

open A265099

theorem OMA.solution : type_of% @OMA.S_oeis_a265099.main := by
  intro n
  by_cases hn : n = 0
  · subst n
    exact ⟨1, by decide, by rw [halvings_eq basePath, triplings_eq basePath]; decide⟩
  let e := Nat.log 2 n
  have helo : (2:ℕ)^e ≤ n := Nat.pow_log_le_self 2 hn
  have hehi : n + 1 ≤ 2 * (2:ℕ)^e := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n
    rw [show (Nat.log 2 n).succ = e+1 from rfl, pow_succ'] at h
    omega
  have hepos : 0 < (2:ℚ)^e := by positivity
  have hl : 1 ≤ (n:ℚ)/2^e := by
    apply (le_div_iff₀ hepos).2
    simpa using (show (2:ℚ)^e ≤ n by exact_mod_cast helo)
  have hu : ((n:ℚ)+1)/2^e ≤ 5/2 := by
    apply (div_le_iff₀ hepos).2
    have h : (n:ℚ)+1 ≤ 2*2^e := by exact_mod_cast hehi
    linarith
  have hlt : (n:ℚ)/2^e < ((n:ℚ)+1)/2^e := by
    apply (div_lt_div_iff_of_pos_right hepos).2
    linarith
  obtain ⟨x, hxlo, hxhi, hx⟩ := density Gaps gap_seed
    (fun _ h => by simpa using gap_extend 1 (by decide) h)
    (fun _ h => by norm_num at *; exact gap_extend 2 (by decide) h) hl hu hlt
  obtain ⟨d, b, M, hp, hx⟩ := hx
  obtain ⟨k, t, a, ht, heq⟩ := findPath hp
  let K := (2:ℕ)^e*k
  have H : Path K (t+e) (a+e) b := scalePath ht e
  have hrat : (2:ℚ)^a = 3^b*(k:ℚ)+d := by exact_mod_cast heq
  have hg : (2:ℚ)^a / 3^b = (k:ℚ)+x := by
    rw [hx, hrat, add_div, mul_comm ((3:ℚ)^b), mul_div_cancel_right₀ _ (by positivity : (3:ℚ)^b ≠ 0)]
  have hg' : (2:ℚ)^(a+e) / 3^b = (K:ℚ)+2^e*x := by
    rw [pow_add, mul_comm ((2:ℚ)^a), mul_div_assoc, hg]
    simp [K, mul_add]
  have hlo := (div_le_iff₀ hepos).mp hxlo
  have hhi := (lt_div_iff₀ hepos).mp hxhi
  have hblo : (K:ℚ)+n ≤ (2:ℚ)^(a+e) / 3^b := by rw [hg']; linarith
  have hbhi : (2:ℚ)^(a+e) / 3^b < (K:ℚ)+n+1 := by rw [hg']; linarith
  have hbpos : 0 < (3:ℕ)^b := by positivity
  have hnatlo := (le_div_iff₀ (show 0 < (3:ℚ)^b by positivity)).mp hblo
  have hnathi := (div_lt_iff₀ (show 0 < (3:ℚ)^b by positivity)).mp hbhi
  have hL : K+n ≤ (2:ℕ)^(a+e) / 3^b := (Nat.le_div_iff_mul_le hbpos).2 (by exact_mod_cast hnatlo)
  have hU : (2:ℕ)^(a+e) / 3^b < K+n+1 := (Nat.div_lt_iff_lt_mul hbpos).2 (by exact_mod_cast hnathi)
  have hdiv : (2:ℕ)^(a+e) / 3^b = K+n := by omega
  refine ⟨K, H.pos, ?_⟩
  rw [halvings_eq H, triplings_eq H, hdiv, Nat.cast_add]
  omega