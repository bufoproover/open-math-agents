import OMAStatements.S_oeis_a233293
import Mathlib.RingTheory.ZMod.UnitsCyclic

namespace OMA.S_oeis_a233293
open Function

def stopStep (x : ℕ) : ℕ := if x = 1 then 1 else step x

def walks (M x y : ℕ) : Prop :=
  ∃ k, (stopStep^[k]) x = y ∧ ∀ j ≤ k, 0 < (stopStep^[j]) x ∧ (stopStep^[j]) x ≤ M

noncomputable def fan (M y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 M).filter (fun x => walks M x y)

lemma mem_fan {M x y : ℕ} : x ∈ fan M y ↔ walks M x y := by
  classical
  simp only [fan, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    have h0 : 0 < x ∧ x ≤ M := by
      obtain ⟨k, _, hk⟩ := h
      simpa using hk 0 (Nat.zero_le k)
    exact ⟨⟨h0.1,h0.2⟩,h⟩

lemma stop_one (k : ℕ) : (stopStep^[k]) 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih]; decide

lemma stop_two_mul (x : ℕ) : stopStep (2*x) = x := by
  have hx : 2*x ≠ 1 := by omega
  simp [stopStep, hx, step]

lemma hit_unique {x y i j : ℕ} (hy : 1 < y) (ht : ∃ t, (stopStep^[t]) y = 1)
    (hi : (stopStep^[i]) x = y) (hj : (stopStep^[j]) x = y) : i = j := by
  have np : ∀ k : ℕ, (stopStep^[k+1]) y ≠ y := by
    intro k hk
    obtain ⟨t, ht⟩ := ht
    have hmul : ∀ l : ℕ, (stopStep^[l*(k+1)]) y = y := by
      intro l
      induction l with
      | zero => simp
      | succ l ih => rw [Nat.succ_mul, iterate_add_apply, hk, ih]
    have hd : t ≤ t*(k+1) := Nat.le_mul_of_pos_right _ (by omega)
    have he : t*(k+1)-t+t = t*(k+1) := by omega
    have h := hmul t
    rw [← he, iterate_add_apply, ht, stop_one] at h
    omega
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi (by omega)).symm
  by_contra hn
  have h : j = (j-i-1+1)+i := by omega
  rw [h, iterate_add_apply, hi] at hj
  exact np _ hj

lemma pred_stop {x y : ℕ} (hy : 4 < y) : stopStep x = y ↔
    x = 2*y ∨ (y % 6 = 4 ∧ x = (y-1)/3) := by
  constructor
  · intro h
    have hx : x ≠ 1 := by intro e; subst x; simp [stopStep] at h; omega
    rw [stopStep, if_neg hx, step] at h
    split at h <;> omega
  · rintro (rfl | ⟨h, rfl⟩)
    · exact stop_two_mul _
    · have ho : (y-1)/3 % 2 = 1 := by omega
      have hn : (y-1)/3 ≠ 1 := by omega
      simp only [stopStep, if_neg hn, step, ho, Nat.one_ne_zero, if_false]
      omega

lemma walk_extend {M x u y : ℕ} (h : walks M x u) (hu : stopStep u = y) (hy : 0 < y) (hm : y ≤ M) : walks M x y := by
  obtain ⟨k, hk, hb⟩ := h
  refine ⟨k+1, by rw [iterate_succ_apply', hk, hu], ?_⟩
  intro j hj
  by_cases h' : j ≤ k
  · exact hb j h'
  · have : j = k+1 := by omega
    rw [this, iterate_succ_apply', hk, hu]
    exact ⟨hy, hm⟩

lemma fan_count {M y : ℕ} (hy : 4 < y) (hm : y ≤ M) (ht : ∃ t, (stopStep^[t]) y = 1) :
    (fan M y).card = 1 + (if 2*y ≤ M then (fan M (2*y)).card else 0) +
      (if y % 6 = 4 then (fan M ((y-1)/3)).card else 0) := by
  classical
  let E := if 2*y ≤ M then fan M (2*y) else ∅
  let O := if y % 6 = 4 then fan M ((y-1)/3) else ∅
  have he (x : ℕ) : x ∈ E ↔ ∃ u, x ∈ fan M u ∧ u = 2*y := by
    by_cases h : 2*y ≤ M
    · simp [E, h]
    · simp only [E, if_neg h, Finset.notMem_empty, exists_eq_right, false_iff]
      intro hx
      obtain ⟨k, hk, hb⟩ := mem_fan.mp hx
      exact h (hk ▸ (hb k le_rfl).2)
  have ho (x : ℕ) : x ∈ O ↔ ∃ u, x ∈ fan M u ∧ y % 6 = 4 ∧ u = (y-1)/3 := by
    by_cases h : y % 6 = 4 <;> simp [O, h]
  have hpred (x : ℕ) : x ∈ E ∪ O ↔ ∃ u, x ∈ fan M u ∧ stopStep u = y := by
    simp only [Finset.mem_union, he, ho, pred_stop hy]
    exact ⟨by rintro (⟨u,h,h'⟩ | ⟨u,h,h'⟩); exacts [⟨u,h,Or.inl h'⟩,⟨u,h,Or.inr h'⟩],
      by rintro ⟨u,h,h' | h'⟩; exacts [Or.inl ⟨u,h,h'⟩,Or.inr ⟨u,h,h'⟩]⟩
  have hEq : fan M y = {y} ∪ (E ∪ O) := by
    ext x
    rw [Finset.mem_union, Finset.mem_singleton, hpred, mem_fan]
    constructor
    · rintro ⟨k,hk,hb⟩
      cases k with
      | zero => exact Or.inl hk
      | succ k =>
        refine Or.inr ⟨_, mem_fan.mpr ⟨k,rfl,?_⟩,?_⟩
        · exact fun j h => hb j (by omega)
        · rwa [iterate_succ_apply'] at hk
    · rintro (rfl | ⟨u,h,hu⟩)
      · refine ⟨0,rfl,?_⟩
        intro j hj
        have h0 : j = 0 := by omega
        subst j
        change 0 < x ∧ x ≤ M
        exact ⟨by omega, hm⟩
      · exact walk_extend (mem_fan.mp h) hu (by omega) hm
  have hd₁ : Disjoint ({y} : Finset ℕ) (E ∪ O) := by
    apply Finset.disjoint_singleton_left.mpr
    rw [hpred]
    rintro ⟨u,h,hu⟩
    obtain ⟨k,hk,_⟩ := mem_fan.mp h
    have h' : (stopStep^[k+1]) y = y := by rw [iterate_succ_apply', hk, hu]
    have := hit_unique (by omega) ht h' (show (stopStep^[0]) y = y from rfl)
    omega
  have hd₂ : Disjoint E O := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨u,hu,rfl⟩ := (he x).mp hx
    obtain ⟨v,hv,hv₁,rfl⟩ := (ho x).mp hx'
    obtain ⟨i,hi,_⟩ := mem_fan.mp hu
    obtain ⟨j,hj,_⟩ := mem_fan.mp hv
    have hi' : (stopStep^[i+1]) x = y := by rw [iterate_succ_apply', hi, stop_two_mul]
    have hj' : (stopStep^[j+1]) x = y := by
      rw [iterate_succ_apply', hj]
      exact (pred_stop hy).mpr (Or.inr ⟨hv₁,rfl⟩)
    have hij := hit_unique (by omega) ht hi' hj'
    have : i = j := by omega
    subst j
    omega
  rw [hEq, Finset.card_union_of_disjoint hd₁, Finset.card_union_of_disjoint hd₂]
  have hE : E.card = (if 2*y ≤ M then (fan M (2*y)).card else 0) := by by_cases h : 2*y ≤ M <;> simp [E,h]
  have hO : O.card = (if y % 6 = 4 then (fan M ((y-1)/3)).card else 0) := by by_cases h : y % 6 = 4 <;> simp [O,h]
  rw [hE,hO,Finset.card_singleton]
  omega

def counted (M x n : ℕ) : Prop := (∃ t, (stopStep^[t]) x = 1) → (fan M x).card = n

lemma terminates_pred {u x : ℕ} (hu : stopStep u = x) (ht : ∃ t, (stopStep^[t]) x = 1) :
    ∃ t, (stopStep^[t]) u = 1 := by
  obtain ⟨t,ht⟩ := ht
  exact ⟨t+1, by rw [iterate_succ_apply, hu, ht]⟩

lemma odd_contribution {M x n : ℕ} (hx : 4 < x) (ht : ∃ t, (stopStep^[t]) x = 1)
    (h : if x%6=4 then counted M ((x-1)/3) n else n=0) :
    (if x%6=4 then (fan M ((x-1)/3)).card else 0) = n := by
  by_cases ho : x%6=4
  · rw [if_pos ho] at h ⊢
    exact h (terminates_pred ((pred_stop hx).mpr (Or.inr ⟨ho,rfl⟩)) ht)
  · rw [if_neg ho] at h ⊢
    exact h.symm

lemma block_count {M x k : ℕ} (f : ℕ → ℕ) (hx : 4 < x) (hl : 2^k*x ≤ M) (hu : M < 2^(k+1)*x)
    (hf : ∀ i ≤ k, if (2^i*x)%6=4 then counted M ((2^i*x-1)/3) (f i) else f i=0) :
    counted M x (k+1+∑ i ∈ Finset.range (k+1), f i) := by
  have hzero : if x%6=4 then counted M ((x-1)/3) (f 0) else f 0=0 := by
    simpa using hf 0 (Nat.zero_le _)
  induction k generalizing x f with
  | zero =>
    norm_num at hl hu
    intro ht
    rw [fan_count hx hl ht, if_neg (by omega), odd_contribution hx ht hzero]
    simp
  | succ k ih =>
    have he : 2*x ≤ M := by
      rw [pow_succ, mul_assoc] at hl
      have hl' : 1 * (2*x) ≤ 2^k * (2*x) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by positivity))
      omega
    intro ht
    have hxM : x ≤ M := by omega
    have h' (i : ℕ) (hi : i ≤ k) :
        if (2^i*(2*x))%6=4 then counted M ((2^i*(2*x)-1)/3) (f (i+1)) else f (i+1)=0 := by
      simpa only [pow_succ,mul_assoc] using hf (i+1) (by omega)
    have hc := ih (x:=2*x) (fun i => f (i+1)) (by omega)
      (by rwa [pow_succ,mul_assoc] at hl) (by rwa [pow_succ,mul_assoc] at hu) h'
      (by simpa using h' 0 (Nat.zero_le _)) (terminates_pred (stop_two_mul _) ht)
    rw [fan_count hx hxM ht, if_pos he, hc, odd_contribution hx ht hzero, Finset.sum_range_succ' f (k+1)]
    omega

lemma iterate_agree {x t : ℕ}
    (h : ∀ j < t, (stopStep^[j]) x ≠ 1 ∨ (step^[j]) x ≠ 1) :
    ∀ j ≤ t, (stopStep^[j]) x = (step^[j]) x := by
  intro j
  induction j with
  | zero => intro; rfl
  | succ j ih =>
    intro hj
    have he := ih (by omega)
    have hn : (step^[j]) x ≠ 1 := by simpa [he] using h j (by omega)
    rw [iterate_succ_apply', iterate_succ_apply', he, stopStep, if_neg hn]

lemma walks_trans {M x y z : ℕ} (h : walks M x y) (g : walks M y z) : walks M x z := by
  obtain ⟨i,hi,hb⟩ := h
  obtain ⟨k,hk,hc⟩ := g
  refine ⟨k+i, by rw [iterate_add_apply,hi,hk], ?_⟩
  intro j hj
  by_cases hji : j ≤ i
  · exact hb j hji
  · have he : j = (j-i)+i := by omega
    rw [he,iterate_add_apply,hi]
    exact hc (j-i) (by omega)

lemma stop_positive {x : ℕ} (hx : 0 < x) : 0 < stopStep x := by
  unfold stopStep step
  split <;> try omega
  split <;> omega

lemma iterate_positive {x : ℕ} (hx : 0 < x) (j : ℕ) : 0 < (stopStep^[j]) x := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [iterate_succ_apply']; exact stop_positive ih

lemma walks_peak {M x : ℕ} (hM : 4 < M) (hm : walks M M 1) (hx : 0 < x) :
    IsMaxOfTrajectory x M ↔ walks M x M := by
  classical
  constructor
  · rintro ⟨⟨k,hk,hs⟩,hb⟩
    have he := iterate_agree (x:=x) (fun j hj => Or.inr (hs j hj))
    refine ⟨k, (he k le_rfl).trans hk, ?_⟩
    intro j hj
    refine ⟨iterate_positive hx _, ?_⟩
    rw [he j hj]
    exact hb _ ⟨j, rfl, fun a ha => hs a (lt_of_lt_of_le ha hj)⟩
  · intro hw
    obtain ⟨k,hk,hc⟩ := walks_trans hw hm
    obtain ⟨i,hi,hb⟩ := hw
    let hEx : ∃ t, (stopStep^[t]) x = 1 := ⟨k,hk⟩
    let t := Nat.find hEx
    have ht : (stopStep^[t]) x = 1 := Nat.find_spec hEx
    have ht' : ∀ j < t, (stopStep^[j]) x ≠ 1 := fun j hj => Nat.find_min hEx hj
    have htk : t ≤ k := Nat.find_min' hEx hk
    have hit : i ≤ t := by
      by_contra! h
      have he : i = (i-t)+t := by omega
      rw [he, iterate_add_apply, ht, stop_one] at hi
      omega
    have he := iterate_agree (x:=x) (fun j hj => Or.inl (ht' j hj))
    refine ⟨⟨i, (he i hit).symm.trans hi, ?_⟩, ?_⟩
    · intro j hj
      rw [← he j (by omega)]
      exact ht' j (by omega)
    · rintro v ⟨j,rfl,hj⟩
      have hjt : j ≤ t := by
        by_contra! h
        exact hj t h ((he t le_rfl).symm.trans ht)
      rw [← he j hjt]
      exact (hc j (le_trans hjt htk)).2

lemma peak_eq_fan {M : ℕ} (hM : 4 < M) (hm : walks M M 1) :
    {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x M}.ncard = (fan M M).card := by
  have h : {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x M} = (↑(fan M M) : Set ℕ) := by
    ext x
    change (0 < x ∧ IsMaxOfTrajectory x M) ↔ x ∈ fan M M
    rw [mem_fan]
    constructor
    · exact fun ⟨hx,hh⟩ => (walks_peak hM hm hx).mp hh
    · intro hh
      have hx : 0 < x := by obtain ⟨k,_,hk⟩ := hh; exact (hk 0 (Nat.zero_le k)).1
      exact ⟨hx,(walks_peak hM hm hx).mpr hh⟩
  rw [h]
  simp

lemma iter_two_pow {i j : ℕ} (h : j ≤ i) : (stopStep^[j]) (2^i) = 2^(i-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', ih (by omega)]
    have hd : i-j = (i-(j+1))+1 := by omega
    rw [hd,pow_succ',stop_two_mul]

lemma power_walk (e : ℕ) : walks (4^e) (4^e) 1 := by
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
  refine ⟨2*e, by rw [iter_two_pow le_rfl, Nat.sub_self, pow_zero], ?_⟩
  intro j hj
  rw [iter_two_pow hj]
  exact ⟨by positivity, pow_le_pow_right₀ (by decide) (by omega)⟩

lemma four_big (i : ℕ) : i ≤ (4^i : ℕ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : 0 < (4^i : ℕ) := by positivity
    rw [pow_succ]
    omega

lemma four_mod (i : ℕ) : (4^i : ℕ) % 3 = 1 := by simp [Nat.pow_mod]

lemma power_progression (k R L : ℕ) (hR : R % 3 = 1) :
    ∃ t e : ℕ, L ≤ t ∧ 3^(k+1)*t+R = 4^e := by
  let q : ℕ := 3^k
  have hq : 0 < q := by dsimp [q]; positivity
  let D : ℕ := 3^(k+1)
  have hD : D = 3*q := by dsimp [D,q]; rw [pow_succ, mul_comm]
  have hord : orderOf (4 : ZMod D) = q := by
    have h := ZMod.orderOf_one_add_prime (p := 3) (by decide) (by decide) k
    change orderOf ((1 : ZMod D)+3) = q at h
    rwa [show (1 : ZMod D)+3=4 by ring] at h
  let f (i : Fin q) : Fin q := ⟨(4^i.val / 3) % q, Nat.mod_lt _ hq⟩
  have hf : Injective f := by
    intro i j hij
    have h := congrArg Fin.val hij
    change (4^i.val / 3) % q = (4^j.val / 3) % q at h
    have hh : (4^i.val : ℕ) % D = (4^j.val : ℕ) % D := by
      rw [hD,Nat.mod_mul,Nat.mod_mul,four_mod,four_mod,h]
    have hz := (ZMod.natCast_eq_natCast_iff' (4^i.val) (4^j.val) D).mpr hh
    push_cast at hz
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := (4 : ZMod D)) _ _ hz
    · simp [hord,i.isLt]
    · simp [hord,j.isLt]
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf ⟨(R/3)%q, Nat.mod_lt _ hq⟩
  have hi' := congrArg Fin.val hi
  change (4^i.val / 3) % q = (R / 3) % q at hi'
  have hr : (4^i.val : ℕ) % D = R % D := by
    rw [hD,Nat.mod_mul,Nat.mod_mul,four_mod,hR,hi']
  let e := i.val + q*(D*L+R)
  have hge : D*L+R ≤ 4^e := le_trans (le_trans (Nat.le_mul_of_pos_left _ hq) (Nat.le_add_left _ _)) (four_big e)
  have hqone : (4 : ZMod D)^q = 1 := hord ▸ pow_orderOf_eq_one _
  have hz : (4 : ZMod D)^e = (4 : ZMod D)^i.val := by
    rw [show e = i.val + q*(D*L+R) from rfl, pow_add, pow_mul, hqone, one_pow, mul_one]
  have he : (4^e : ℕ) % D = (4^i.val : ℕ) % D := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast
    exact hz
  have hb := Nat.mod_add_div (4^e) D
  have hb' := Nat.mod_add_div R D
  rw [he, hr] at hb
  have hle : L + R/D ≤ 4^e/D := by
    by_contra! h
    have hm := Nat.mul_lt_mul_of_pos_left h (show 0 < D by rw [hD]; positivity)
    rw [Nat.mul_add] at hm
    omega
  refine ⟨4^e/D - R/D,e,by omega,?_⟩
  change D*(4^e/D - R/D)+R = 4^e
  rw [Nat.mul_sub]
  have hmul := Nat.mul_le_mul_left D (show R/D ≤ 4^e/D by omega)
  omega

structure Frame where
  d : ℕ
  r : ℕ
  A : ℕ
  b : ℕ
  pd : ∃ j : ℕ, d = 3^(j+1)
  rr : r % 3 = 1
  pa : A % 3 ≠ 0
  odd : ∀ t e : ℕ, e ≠ 0 → d*t+r = 4^e → (A*t+b)%2 = 1

def Frame.root (F : Frame) (t : ℕ) : ℕ := F.d*t+F.r
def Frame.val (F : Frame) (t : ℕ) : ℕ := F.A*t+F.b
def chamber (F : Frame) (k : ℕ) : Prop := 2^k*F.A < F.d ∧ F.d < 2^(k+1)*F.A
def succeeds (F : Frame) (n : ℕ) : Prop :=
  ∀ L : ℕ, ∃ t e : ℕ, L ≤ t ∧ F.root t = 4^e ∧ counted (F.root t) (F.val t) n

lemma Frame.d_mod (F : Frame) : F.d % 3 = 0 := by
  obtain ⟨j,h⟩ := F.pd
  rw [h,pow_succ]; simp

lemma Frame.d_odd (F : Frame) : F.d % 2 = 1 := by
  obtain ⟨j,h⟩ := F.pd
  rw [h,Nat.pow_mod]; simp

lemma Frame.stable (F : Frame) {k : ℕ} (hk : chamber F k) :
    ∃ L : ℕ, ∀ t ≥ L, 4 < F.val t ∧ 2^k*F.val t ≤ F.root t ∧ F.root t < 2^(k+1)*F.val t := by
  refine ⟨5+2^k*F.b+F.r, ?_⟩
  intro t ht
  have ha : 1 ≤ F.A := by have := F.pa; omega
  have h0 := Nat.mul_le_mul_right t ha
  rw [one_mul] at h0
  have h1 := Nat.mul_le_mul_right t hk.1
  have h2 := Nat.mul_le_mul_right t hk.2
  change (2^k*F.A+1)*t ≤ F.d*t at h1
  change (F.d+1)*t ≤ (2^(k+1)*F.A)*t at h2
  unfold Frame.val Frame.root
  refine ⟨by omega, by nlinarith, ?_⟩
  calc
    F.d*t+F.r < (F.d+1)*t := by rw [Nat.add_mul,one_mul]; omega
    _ ≤ (2^(k+1)*F.A)*t := h2
    _ ≤ 2^(k+1)*(F.A*t+F.b) := by rw [Nat.mul_add,mul_assoc]; exact Nat.le_add_right _ _

lemma Frame.digit (F : Frame) {r : ℕ} (hr : r < 3) :
    ∃ v : ℕ, 3 ≤ v ∧ ∀ u, F.val (3*u+v) % 3 = r := by
  have ha := F.pa
  have hb := Nat.mod_lt F.b (by decide : 0 < 3)
  have ha' := Nat.mod_lt F.A (by decide : 0 < 3)
  have aux (v : ℕ) (h : (F.A*v+F.b)%3 = r) (u : ℕ) : F.val (3*u+v)%3 = r := by
    have he : F.val (3*u+v) = 3*(F.A*u)+(F.A*v+F.b) := by unfold Frame.val; ring
    rw [he, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, h]
  suffices ∃ v : ℕ, 3 ≤ v ∧ (F.A*v+F.b)%3 = r by
    obtain ⟨v,hv,h⟩ := this
    exact ⟨v,hv,aux v h⟩
  interval_cases h₁ : F.A%3 <;> try contradiction
  all_goals
    interval_cases h₂ : F.b%3 <;> interval_cases r <;>
      first
      | refine ⟨3, by decide, ?_⟩; rw [Nat.add_mod,Nat.mul_mod,h₁,h₂] <;> done
      | refine ⟨4, by decide, ?_⟩; rw [Nat.add_mod,Nat.mul_mod,h₁,h₂] <;> done
      | refine ⟨5, by decide, ?_⟩; rw [Nat.add_mod,Nat.mul_mod,h₁,h₂] <;> done

lemma Frame.branch (F : Frame) {s : ℕ} (hs : s = 1 ∨ s = 2) :
    ∃ (G : Frame) (v : ℕ), G.d = 3*F.d ∧ G.A = 2^s*F.A ∧
      ∀ t, G.root t = F.root (3*t+v) ∧ 3*G.val t+1 = 2^s*F.val (3*t+v) := by
  let p : ℕ := 2^s
  have hp : p = 2 ∨ p = 4 := by rcases hs with rfl | rfl <;> decide
  obtain ⟨v,hv,hd⟩ := F.digit (r := if s=1 then 2 else 1) (by split <;> decide)
  have hmod := hd 0
  simp [Frame.val] at hmod
  have hdv : 3*((p*(F.A*v+F.b)-1)/3)+1 = p*(F.A*v+F.b) := by
    rcases hs with rfl | rfl <;> norm_num [p] at hmod ⊢ <;> omega
  have hrel (t : ℕ) : 3*(p*F.A*t+(p*(F.A*v+F.b)-1)/3)+1 = p*(F.A*(3*t+v)+F.b) := by
    calc
      _ = 3*(p*F.A*t) + (3*((p*(F.A*v+F.b)-1)/3)+1) := by ring
      _ = _ := by rw [hdv]; ring
  let G : Frame := {
    d := 3*F.d
    r := F.d*v+F.r
    A := p*F.A
    b := (p*(F.A*v+F.b)-1)/3
    pd := by obtain ⟨j,hj⟩ := F.pd; exact ⟨j+1, by rw [hj,pow_succ (3:ℕ) (j+1),mul_comm]⟩
    rr := by rw [Nat.add_mod,Nat.mul_mod,F.d_mod,F.rr]; simp
    pa := by
      have h := F.pa
      rw [Nat.mul_mod]
      rcases hp with h' | h' <;> rw [h'] <;> omega
    odd := by
      intro t e _ _
      have h := hrel t
      rcases hp with h' | h' <;> rw [h'] at h ⊢ <;> omega }
  refine ⟨G,v,rfl,rfl,fun t => ⟨?_, hrel t⟩⟩
  unfold Frame.root G
  ring

lemma eligible {s k x y : ℕ} (hs : (k=1 ∧ s=1) ∨ (k=2 ∧ (s=1 ∨ s=2)) ∨ (k=3 ∧ s=2))
    (ho : x%2=1) (h : 3*y+1 = 2^s*x) (hyo : y%2=1) :
    ∀ i ≤ k, (2^i*x)%6=4 ↔ i=s := by
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro i hi <;> interval_cases i <;> norm_num at h ⊢ <;> omega

lemma finish_frame {F : Frame} {k : ℕ} (hk : chamber F k) : succeeds F (k+1) := by
  intro L
  obtain ⟨v,_,hv⟩ := F.digit (r:=0) (by decide)
  obtain ⟨K,hK⟩ := F.stable hk
  obtain ⟨j,hj⟩ := F.pd
  have hr : (F.d*v+F.r)%3=1 := by rw [Nat.add_mod,Nat.mul_mod,F.d_mod,F.rr]; simp
  obtain ⟨u,e,hu,he⟩ := power_progression (j+1) (F.d*v+F.r) (max K L) hr
  have hr' : F.root (3*u+v) = 4^e := by
    rw [← he, Frame.root, hj, pow_succ (3:ℕ) (j+1)]
    ring
  have hb := hK (3*u+v) (by omega)
  refine ⟨3*u+v,e,by omega,hr',?_⟩
  have H := block_count (fun _ => 0) hb.1 hb.2.1 hb.2.2 ?_
  · simpa using H
  · intro i hi
    have hm : (2^i*F.val (3*u+v))%3=0 := by rw [Nat.mul_mod,hv]; simp
    rw [if_neg (by omega)]

lemma extend_frame {F : Frame} {k s n : ℕ} (hk : chamber F k)
    (hs : (k=1 ∧ s=1) ∨ (k=2 ∧ (s=1 ∨ s=2)) ∨ (k=3 ∧ s=2))
    (hrec : ∀ G : Frame, G.d=3*F.d → G.A=2^s*F.A → succeeds G n) : succeeds F (k+1+n) := by
  have hs' : s=1 ∨ s=2 := by rcases hs with ⟨_,rfl⟩ | ⟨_,h⟩ | ⟨_,rfl⟩ <;> tauto
  obtain ⟨G,v,hgd,hga,hG⟩ := F.branch hs'
  obtain ⟨K,hK⟩ := F.stable hk
  intro L
  obtain ⟨u,e,hu,he,hc⟩ := hrec G hgd hga (max K L)
  obtain ⟨heq,hy⟩ := hG u
  have hpow := heq.symm.trans he
  refine ⟨3*u+v,e,by omega,hpow,?_⟩
  have hb := hK (3*u+v) (by omega)
  have he0 : e ≠ 0 := by
    have hle := (Nat.le_mul_of_pos_left (F.val (3*u+v)) (show 0 < 2^k by positivity)).trans hb.2.1
    intro h
    subst e
    rw [pow_zero] at hpow
    have hx := hb.1
    omega
  have hel := eligible (x:=F.val (3*u+v)) (y:=G.val u) hs (F.odd _ _ he0 hpow) hy (G.odd _ _ he0 he)
  have hsk : s ≤ k := by rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have H := block_count (fun i => if i=s then n else 0) hb.1 hb.2.1 hb.2.2 ?_
  · simpa [Finset.sum_ite_eq', Finset.mem_range, show s < k+1 by omega] using H
  · intro i hi
    by_cases h : i=s
    · subst i
      rw [if_pos ((hel s hi).mpr rfl), if_pos rfl]
      have hdiv : (2^s*F.val (3*u+v)-1)/3 = G.val u := by omega
      rw [← heq,hdiv]
      exact hc
    · rw [if_neg (fun hh => h ((hel i hi).mp hh)), if_neg h]

lemma chamber_two {F : Frame} (hk : chamber F 2) (j : ℕ) : succeeds F (3+3*j) := by
  induction j generalizing F with
  | zero => simpa using finish_frame hk
  | succ j ih =>
    have h₁ := hk.1
    have h₂ := hk.2
    norm_num at h₁ h₂
    have hodd := F.d_odd
    rw [show 3+3*(j+1) = 2+1+(3+3*j) by omega]
    by_cases h : 16*F.A < 3*F.d
    · apply extend_frame hk (s:=2) (by decide)
      intro G hd ha
      apply ih
      unfold chamber
      rw [hd,ha]
      constructor <;> (norm_num; omega)
    · apply extend_frame hk (s:=1) (by decide)
      intro G hd ha
      apply ih
      unfold chamber
      rw [hd,ha]
      constructor <;> (norm_num; omega)

def startFrame : Frame where
  d := 3
  r := 1
  A := 1
  b := 0
  pd := ⟨0,rfl⟩
  rr := by decide
  pa := by decide
  odd := by
    intro t e he h
    cases e with
    | zero => exact (he rfl).elim
    | succ e =>
      change 3*t+1 = 4^(e+1) at h
      change (1*t+0)%2 = 1
      rw [one_mul,add_zero]
      rw [pow_succ] at h
      omega

lemma prefix₁₁ (j : ℕ) : succeeds startFrame (10+3*j) := by
  rw [show 10+3*j = 1+1+(2+1+(1+1+(3+3*j))) by omega]
  refine extend_frame (k:=1) (s:=1) (by norm_num [chamber,startFrame]) (by decide) ?_
  intro F hd ha
  norm_num [startFrame] at hd ha
  refine extend_frame (k:=2) (s:=2) (by norm_num [chamber,hd,ha]) (by decide) ?_
  intro G hd' ha'
  norm_num [hd,ha] at hd' ha'
  refine extend_frame (k:=1) (s:=1) (by norm_num [chamber,hd',ha']) (by decide) ?_
  intro H hd'' ha''
  norm_num [hd',ha'] at hd'' ha''
  exact chamber_two (by norm_num [chamber,hd'',ha'']) j

lemma prefix₁₂ (j : ℕ) : succeeds startFrame (11+3*j) := by
  rw [show 11+3*j = 1+1+(2+1+(2+1+(3+3*j))) by omega]
  refine extend_frame (k:=1) (s:=1) (by norm_num [chamber,startFrame]) (by decide) ?_
  intro F hd ha
  norm_num [startFrame] at hd ha
  refine extend_frame (k:=2) (s:=1) (by norm_num [chamber,hd,ha]) (by decide) ?_
  intro G hd' ha'
  norm_num [hd,ha] at hd' ha'
  refine extend_frame (k:=2) (s:=2) (by norm_num [chamber,hd',ha']) (by decide) ?_
  intro H hd'' ha''
  norm_num [hd',ha'] at hd'' ha''
  exact chamber_two (by norm_num [chamber,hd'',ha'']) j

lemma prefix₁₃ (n : ℕ) (h : ∀ H : Frame, H.d=81 → H.A=8 → succeeds H n) :
    succeeds startFrame (8+n) := by
  rw [show 8+n = 1+1+(2+1+(2+1+n)) by omega]
  refine extend_frame (k:=1) (s:=1) (by norm_num [chamber,startFrame]) (by decide) ?_
  intro F hd ha
  norm_num [startFrame] at hd ha
  refine extend_frame (k:=2) (s:=1) (by norm_num [chamber,hd,ha]) (by decide) ?_
  intro G hd' ha'
  norm_num [hd,ha] at hd' ha'
  refine extend_frame (k:=2) (s:=1) (by norm_num [chamber,hd',ha']) (by decide) ?_
  intro H hd'' ha''
  norm_num [hd',ha'] at hd'' ha''
  exact h H hd'' ha''

lemma all_counts (n : ℕ) (hn : 10 < n) : succeeds startFrame (n-1) := by
  have hm := Nat.mod_lt (n-11) (by decide : 0 < 3)
  interval_cases h : (n-11)%3
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, n=11+3*j := ⟨(n-11)/3,by omega⟩
    rw [show 11+3*j-1 = 10+3*j by omega]
    exact prefix₁₁ j
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, n=12+3*j := ⟨(n-11)/3,by omega⟩
    rw [show 12+3*j-1 = 11+3*j by omega]
    exact prefix₁₂ j
  · by_cases he : n=13
    · subst n
      exact prefix₁₃ 4 (fun H hd ha => finish_frame (k:=3) (by norm_num [chamber,hd,ha]))
    · obtain ⟨j,rfl⟩ : ∃ j : ℕ, n=16+3*j := ⟨(n-16)/3,by omega⟩
      rw [show 16+3*j-1 = 8+(3+1+(3+3*j)) by omega]
      apply prefix₁₃
      intro H hd ha
      refine extend_frame (k:=3) (s:=2) (by norm_num [chamber,hd,ha]) (by decide) ?_
      intro G hd' ha'
      norm_num [hd,ha] at hd' ha'
      exact chamber_two (by norm_num [chamber,hd',ha']) j

end OMA.S_oeis_a233293

open OMA.S_oeis_a233293 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233293.main := by
  intro n hn
  obtain ⟨t,e,ht,hM,hc⟩ := all_counts n hn 5
  change 3*t+1 = 4^e at hM
  let M := 3*t+1
  have hcount : counted M t (n-1) := by simpa only [M,Frame.root,Frame.val,startFrame,one_mul,add_zero] using hc
  have hbig : 4 < M := by dsimp [M]; omega
  have he : M=4^e := hM
  have he0 : e ≠ 0 := by intro h; subst e; rw [pow_zero] at he; omega
  have hw : walks M M 1 := he ▸ power_walk e
  have hterm : ∃ k, (stopStep^[k]) M = 1 := by
    obtain ⟨k,hk,_⟩ := hw
    exact ⟨k,hk⟩
  have htodd : t%2=1 := by simpa only [startFrame,one_mul,add_zero] using startFrame.odd t e he0 hM
  have hodd : M%6=4 := by dsimp [M]; omega
  have hd : (M-1)/3 = t := by dsimp [M]; omega
  have hpre := (pred_stop hbig).mpr (Or.inr ⟨hodd,hd.symm⟩)
  have hcard := hcount (terminates_pred hpre hterm)
  refine ⟨M,?_⟩
  rw [peak_eq_fan hbig hw, fan_count hbig le_rfl hterm, if_neg (by omega), if_pos hodd, hd, hcard]
  omega