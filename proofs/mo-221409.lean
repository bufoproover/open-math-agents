import OMAStatements.S_mo_221409

namespace OMA.Build221409
open OMA.S_mo_221409
open scoped BigOperators

def p (k : ℕ) : ℕ := 2^k
lemma pp (k : ℕ) : 0 < p k := Nat.two_pow_pos k
lemma ps (k : ℕ) : p (k+1) = 2*p k := by simp [p, pow_succ, Nat.mul_comm]
lemma pm (b j : ℕ) : p (b+j)=p b*p j := pow_add _ _ _
lemma pd {i j : ℕ} (h : i ≤ j) : p i ∣ p j := Nat.pow_dvd_pow 2 h
lemma pl {i j : ℕ} (h : i ≤ j) : p i ≤ p j := Nat.le_of_dvd (pp j) (pd h)
lemma p_inj : Function.Injective p := Nat.pow_right_injective (by decide : 1 < (2:ℕ))
lemma modD {B x : ℕ} (h : x < 2*B) : x%B = if x < B then x else x-B := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · conv_lhs => rw [show x = (x-B)+B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
lemma bigMod {b k x : ℕ} (h : b ≤ k) : (p k+x)%p b = x%p b := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (pd h), Nat.zero_add, Nat.mod_mod]
lemma revMod {B z : ℕ} (h : 0 < B) : (2*B-1-z%(2*B))%B = B-1-z%B := by
  have hz := Nat.mod_lt z (show 0 < 2*B by omega)
  rw [← Nat.mod_mod_of_dvd z (show B ∣ 2*B from dvd_mul_left B 2)]
  rw [modD (by omega : 2*B-1-z%(2*B) < 2*B), modD hz]
  split_ifs <;> omega
lemma revBase (b j z : ℕ) : (p (b+j)-1-z%p (b+j))%p b = p b-1-z%p b := by
  induction j with
  | zero =>
    change (p b-1-z%p b)%p b = _
    exact Nat.mod_eq_of_lt (by have := pp b; omega)
  | succ j ih =>
    change (p (b+j+1)-1-z%p (b+j+1))%p b = _
    rw [← Nat.mod_mod_of_dvd (p (b+j+1)-1-z%p (b+j+1)) (pd (show b ≤ b+j by omega)), ps,
      revMod (pp _), ih]

structure Row (k : ℕ) (r : ℕ → ℕ) (m : ℕ) : Prop where
  le : m ≤ k
  per : ∀ z, r (z+p m) = r z
  last : r (p m-1) = 0
  dec : ∀ i j, i < j → j < p m → r j < r i

lemma Row.reduce {k r m} (h : Row k r m) (z : ℕ) : r (z % p m) = r z := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases hz : z < p m
    · rw [Nat.mod_eq_of_lt hz]
    · have e : z - p m + p m = z := by omega
      have ee : r (z-p m) = r z := by rw [← h.per (z-p m), e]
      rw [← ee, ← ih (z-p m) (by have := pp m; omega)]
      congr 1
      conv_lhs => rw [← e, Nat.add_mod_right]
lemma Row.reduceLevel {k r m} (h : Row k r m) (z : ℕ) : r (z % p k) = r z := by
  rw [← h.reduce (z%p k), Nat.mod_mod_of_dvd _ (pd h.le), h.reduce]
lemma Row.iszero {k r m} (h : Row k r m) (z : ℕ) : r z = 0 ↔ z % p m = p m-1 := by
  rw [← h.reduce z]
  have hl := Nat.mod_lt z (pp m)
  constructor
  · intro hh
    by_contra hn
    have hh' := h.dec _ _ (show z % p m < p m-1 by omega) (by have := pp m; omega)
    omega
  · intro hh; rw [hh, h.last]
lemma Row.weaken {k r m} (h : Row k r m) : Row (k+1) r m := ⟨h.le.step,h.per,h.last,h.dec⟩
lemma idRow (k : ℕ) : Row k (fun z => p k-1-z%p k) k := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · intro z; simp only [Nat.add_mod_right]
  · simp
  · intro i j hij hj
    simp only [Nat.mod_eq_of_lt (hij.trans hj), Nat.mod_eq_of_lt hj]
    omega

structure Layer (k : ℕ) where
  r : ℕ → ℕ → ℕ
  e : ℕ → ℕ
  id : ∀ z, r 0 z = p k-1-z%p k
  first : ∀ x < p k, 0 < x → r x 0 = x-1
  row : ∀ x < p k, Row k (r x) (e x)

lemma Layer.lt {k} (L : Layer k) {x : ℕ} (hx : x < p k) (h : 0 < x) (z : ℕ) : L.r x z < x := by
  have hr := L.row x hx
  rw [← hr.reduce z]
  have hm := Nat.mod_lt z (pp (L.e x))
  by_cases he : z%p (L.e x)=0
  · rw [he, L.first x hx h]; omega
  · have hh := hr.dec 0 _ (by omega) hm
    rw [L.first x hx h] at hh; omega
lemma Layer.bd {k} (L : Layer k) {x : ℕ} (hx : x < p k) (z : ℕ) : L.r x z < p k := by
  by_cases h : x=0
  · subst x; rw [L.id]; omega
  · exact (L.lt hx (by omega) z).trans hx

def Layer.mul {k} (L : Layer k) (x y : ℕ) := L.r x (p k-1-y)
lemma Layer.mul_lt {k} (L : Layer k) {x y} (hx : x < p k) (h0 : 0 < x) : L.mul x y < x := L.lt hx h0 _
lemma Layer.mul_bd {k} (L : Layer k) {x y} (hx : x < p k) : L.mul x y < p k := L.bd hx _
lemma Layer.mul_id {k} (L : Layer k) {y} (hy : y < p k) : L.mul 0 y = y := by
  unfold Layer.mul; rw [L.id, Nat.mod_eq_of_lt (by omega : p k-1-y < p k)]; omega
lemma Layer.mul_zero {k} (L : Layer k) {x} (hx : x < p k) : L.mul x 0 = 0 := by
  unfold Layer.mul
  have H := L.row x hx
  obtain ⟨w,hw⟩ := pd H.le
  have hm := pp (L.e x)
  have hk := pp k
  have hw' : 0 < w := by by_contra! h; rw [show w=0 by omega, Nat.mul_zero] at hw; omega
  obtain ⟨a,ha⟩ : ∃ a, w=a+1 := ⟨w-1,by omega⟩
  rw [ha, Nat.mul_succ] at hw
  have eq : (p k-1)%p (L.e x) = p (L.e x)-1 := by
    rw [hw, show p (L.e x)*a+p (L.e x)-1=(p (L.e x)-1)+p (L.e x)*a by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.sub_zero, ← H.reduce, eq, H.last]

def LD {k} (L : Layer k) : Prop := ∀ x y z, x < p k → y < p k → z < p k →
    L.mul x (L.mul y z) = L.mul (L.mul x y) (L.mul x z)

lemma recurrenceLD {k} (L : Layer k)
    (step : ∀ x < p k, 0 < x → ∀ z, L.r x (z+1) = L.mul (L.r x z) (x-1)) : LD L := by
  have step' (x y : ℕ) (hx : x < p k) (h0 : 0 < x) (hy : y < p k) (hy0 : 0 < y) :
      L.mul x (y-1) = L.mul (L.mul x y) (x-1) := by
    unfold Layer.mul
    rw [show p k-1-(y-1) = (p k-1-y)+1 by omega, step x hx h0]
    rfl
  intro x
  induction x using Nat.strong_induction_on with
  | h x ix =>
    intro y
    induction y using Nat.strong_induction_on with
    | h y iy =>
      intro z hx hy hz
      by_cases hx0 : x=0
      · subst x; rw [L.mul_id (L.mul_bd hy), L.mul_id hy, L.mul_id hz]
      by_cases hy0 : y=0
      · subst y; rw [L.mul_id hz, L.mul_zero hx, L.mul_id (L.mul_bd hx)]
      let q := p k-1-z
      have hq : q < p k := by dsimp [q]; omega
      have eq : z=p k-1-q := by dsimp [q]; omega
      clear_value q
      subst z
      induction q with
      | zero =>
        have he (a : ℕ) (ha : a < p k) (ha' : 0 < a) : L.mul a (p k-1) = a-1 := by
          unfold Layer.mul; rw [Nat.sub_self, L.first _ ha ha']
        rw [Nat.sub_zero, he y hy (by omega), he x hx (by omega)]
        exact step' x y hx (by omega) hy (by omega)
      | succ q iq =>
        have hqb : q < p k := by omega
        let w := p k-1-q
        have hw : w < p k := by dsimp [w]; omega
        have hw0 : 0 < w := by dsimp [w]; omega
        have inc (a : ℕ) (ha : a < p k) (ha' : 0 < a) :
            L.mul a (p k-1-(q+1)) = L.mul (L.mul a w) (a-1) := by
          rw [show p k-1-(q+1)=w-1 by dsimp [w]; omega]
          exact step' a w ha ha' hw hw0
        rw [inc y hy (by omega), inc x hx (by omega)]
        have hyw : L.mul y w < y := L.mul_lt hy (by omega)
        have hxy : L.mul x y < x := L.mul_lt hx (by omega)
        have ey := iy _ hyw (y-1) hx (hyw.trans hy) (by omega)
        have ex := ix _ hxy (L.mul x w) (x-1) (hxy.trans hx) (L.mul_bd hx) (by omega)
        have eqw := iq hqb hw
        change L.mul x (L.mul y w) = L.mul (L.mul x y) (L.mul x w) at eqw
        rw [ey, eqw, step' x y hx (by omega) hy (by omega), ← ex]

def raw (N : ℕ) (x z : ℕ) : ℕ :=
  if x = 0 then N-1-z%N else
    match z with
    | 0 => x-1
    | w+1 => if raw N x w < x then raw N (raw N x w) (N-x) else 0
termination_by (x,z)
decreasing_by all_goals (first | exact Prod.Lex.right _ (by omega) | exact Prod.Lex.left _ _ (by assumption))

lemma raw_id (N z : ℕ) : raw N 0 z = N-1-z%N := by rw [raw.eq_def]; simp
lemma raw_first {N x : ℕ} (hx : 0 < x) : raw N x 0 = x-1 := by rw [raw]; simp [show x ≠ 0 by omega]
lemma raw_bound (N : ℕ) : ∀ x z, 0 < x → x < N → raw N x z < x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro z hx hN
    induction z with
    | zero => rw [raw_first hx]; omega
    | succ z iz =>
      rw [raw]
      simp only [show x ≠ 0 by omega, if_false, if_pos iz]
      by_cases h : raw N x z = 0
      · rw [h, raw_id]; rw [Nat.mod_eq_of_lt (show N-x < N by omega)]; omega
      · exact (ih _ iz _ (by omega) (by omega)).trans iz
lemma raw_step {N x : ℕ} (hx : 0 < x) (hN : x < N) (z : ℕ) :
    raw N x (z+1) = raw N (raw N x z) (N-x) := by
  rw [raw]; simp [show x ≠ 0 by omega, raw_bound N x z hx hN]
lemma raw_bd {N x : ℕ} (hN : x < N) (z : ℕ) : raw N x z < N := by
  by_cases h : x = 0
  · subst x; rw [raw_id]; omega
  · exact (raw_bound N x z (by omega) hN).trans hN
lemma id_next {N : ℕ} (hN : 0 < N) (z : ℕ) :
    raw N (raw N 0 z) 0 = raw N 0 (z+1) := by
  rw [raw_id, raw_id]
  have hz := Nat.mod_lt z hN
  rw [← Nat.mod_add_mod]
  by_cases h : z%N+1 = N
  · rw [h, Nat.mod_self, show N-1-z%N=0 by omega, raw_id, Nat.zero_mod, Nat.sub_zero]
  · rw [Nat.mod_eq_of_lt (show z%N+1<N by omega), raw_first (by omega)]
    omega

lemma raw_proj (k : ℕ) (H : ∀ x < p k, ∃ m, Row k (raw (p k) x) m) :
    ∀ x < 2*p k, ∀ z, raw (2*p k) x z % p k = raw (p k) (x%p k) z := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx z
    have hp := pp k
    by_cases h0 : x = 0
    · subst x; simp only [Nat.zero_mod, raw_id]; exact revMod hp
    have hxm := Nat.mod_lt x hp
    have hsplit := modD hx
    induction z with
    | zero =>
      rw [raw_first (by omega)]
      by_cases he : x%p k = 0
      · rw [he, raw_id, Nat.zero_mod, Nat.sub_zero, modD (by omega : x-1 < 2*p k)]
        split_ifs at hsplit ⊢ <;> omega
      · rw [raw_first (by omega), modD (by omega : x-1 < 2*p k)]
        split_ifs at hsplit ⊢ <;> omega
    | succ z iz =>
      have hb := raw_bound _ x z (by omega) hx
      rw [raw_step (by omega) hx, ih _ hb (hb.trans hx), iz]
      obtain ⟨m,hm⟩ := H (raw (p k) (x%p k) z) (raw_bd hxm z)
      rw [← hm.reduceLevel (2*p k-x)]
      by_cases he : x % p k = 0
      · have hx' : x = p k := by split_ifs at hsplit <;> omega
        rw [he, show 2*p k-x=p k by omega, Nat.mod_self, id_next hp]
      · rw [raw_step (by omega) hxm]
        have eq : (2*p k-x)%p k = p k-x%p k := by
          rw [modD (by omega : 2*p k-x < 2*p k)]
          split_ifs at hsplit ⊢ <;> omega
        rw [eq]

lemma raw_makeRow {k x m : ℕ} (hx : 0 < x) (hN : x < p k) (hm : m ≤ k)
    (hz : raw (p k) x (p m-1) = 0)
    (hn : ∀ j < p m-1, raw (p k) x j ≠ 0) : Row k (raw (p k) x) m := by
  have hp := pp m
  refine ⟨hm, ?_, hz, ?_⟩
  · intro z
    induction z with
    | zero =>
      rw [Nat.zero_add, show p m=(p m-1)+1 by omega, raw_step hx hN, hz, raw_id,
        Nat.mod_eq_of_lt (show p k-x < p k by omega), raw_first hx]; omega
    | succ z ih => rw [show z+1+p m=(z+p m)+1 by omega, raw_step hx hN, raw_step hx hN, ih]
  · intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      have hpos := hn j (by omega)
      have hbd := raw_bound (p k) x j hx hN
      have step : raw (p k) x (j+1) < raw (p k) x j := by
        rw [raw_step hx hN]; exact raw_bound _ _ _ (by omega) (hbd.trans hN)
      by_cases he : i = j
      · simpa only [he] using step
      · exact step.trans (ih (by omega) (by omega))

lemma raw_idRow (k : ℕ) : Row k (raw (p k) 0) k := by
  rw [funext (raw_id (p k))]; exact idRow k
lemma raw_rows (k : ℕ) : ∀ x < p k, ∃ m, Row k (raw (p k) x) m := by
  induction k with
  | zero =>
    intro x hx
    have : x = 0 := by change x < 1 at hx; omega
    subst x; exact ⟨0,raw_idRow 0⟩
  | succ k ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst x; exact ⟨_,raw_idRow _⟩
    have hx' : x < 2*p k := by simpa only [ps] using hx
    have hpr (z : ℕ) : raw (p (k+1)) x z % p k = raw (p k) (x%p k) z := by
      rw [ps]; exact raw_proj k ih x hx' z
    obtain ⟨m,hr⟩ := ih (x%p k) (Nat.mod_lt _ (pp k))
    have hp := pp m
    have hp' := pp k
    have hno (z : ℕ) (hz : z < p m-1) : raw (p (k+1)) x z ≠ 0 := by
      intro he
      have e := hpr z
      rw [he, Nat.zero_mod] at e
      have ee := (hr.iszero z).mp e.symm
      rw [Nat.mod_eq_of_lt (by omega : z < p m)] at ee
      omega
    by_cases he : raw (p (k+1)) x (p m-1) = 0
    · exact ⟨m, raw_makeRow (by omega) hx (by have := hr.le; omega) he hno⟩
    · have htop : raw (p (k+1)) x (p m-1) = p k := by
        have e := hpr (p m-1)
        rw [hr.last, modD (raw_bd hx _ |> fun h => by simpa only [ps] using h)] at e
        split_ifs at e <;> omega
      have hsmall (z : ℕ) (hz : z < p m) : raw (p (k+1)) x (p m+z) < p k := by
        induction z with
        | zero =>
          rw [Nat.add_zero, show p m=(p m-1)+1 by omega, raw_step (by omega) hx, htop]
          exact raw_bound _ _ _ hp' (by rw [ps]; omega)
        | succ z iz =>
          have hn : raw (p (k+1)) x (p m+z) ≠ 0 := by
            intro he'
            have e := hpr (p m+z)
            rw [he', Nat.zero_mod, add_comm, hr.per] at e
            have ee := (hr.iszero z).mp e.symm
            rw [Nat.mod_eq_of_lt (by omega : z < p m)] at ee; omega
          rw [show p m+(z+1)=(p m+z)+1 by omega, raw_step (by omega) hx]
          exact (raw_bound _ _ _ (by omega) (raw_bd hx _)).trans (iz (by omega))
      refine ⟨m+1,raw_makeRow (by omega) hx (Nat.succ_le_succ hr.le) ?_ ?_⟩
      · rw [ps m, show 2*p m-1=p m+(p m-1) by omega]
        have e := hpr (p m+(p m-1))
        rw [show p m+(p m-1)=(p m-1)+p m by omega, hr.per, hr.last,
          Nat.mod_eq_of_lt (by simpa only [add_comm] using hsmall (p m-1) (by omega))] at e
        simpa only [add_comm] using e
      · intro z hz
        rw [ps] at hz
        rcases lt_trichotomy z (p m-1) with h | h | h
        · exact hno z h
        · simpa only [h] using he
        · intro he'
          have e := hpr z
          have eq : z = (z-p m)+p m := by omega
          rw [he', Nat.zero_mod, eq, hr.per] at e
          have ee := (hr.iszero (z-p m)).mp e.symm
          rw [Nat.mod_eq_of_lt (by omega : z-p m < p m)] at ee; omega

noncomputable def classic (k : ℕ) : Layer k where
  r := raw (p k)
  e := fun x => if hx : x < p k then Classical.choose (raw_rows k x hx) else 0
  id := raw_id _
  first := fun _ _ h => raw_first h
  row := fun x hx => by simpa only [dif_pos hx] using Classical.choose_spec (raw_rows k x hx)
lemma classicLD (k : ℕ) : LD (classic k) := by
  apply recurrenceLD
  intro x hx h0 z
  change raw (p k) x (z+1) = raw (p k) (raw (p k) x z) (p k-1-(x-1))
  rw [raw_step h0 hx, show p k-1-(x-1)=p k-x by omega]

def tag (t a u : ℕ) : ℕ := if t ≤ u then a+u else u
lemma tag_strict (t a : ℕ) : StrictMono (tag t a) := by
  intro x y h
  unfold tag; split_ifs <;> omega
lemma taggedRow {b k r m t a} (h : Row b r m) (hk : b ≤ k) (ht : 0 < t) :
    Row k (fun z => tag t a (r z)) m := by
  refine ⟨h.le.trans hk, fun z => by rw [h.per], ?_, fun i j hi hj => tag_strict t a (h.dec i j hi hj)⟩
  simp [h.last, tag, show ¬t ≤ 0 by omega]
def splitR (N P : ℕ) (r : ℕ → ℕ) (z : ℕ) : ℕ :=
  if z % (2*P) < P then N + r z else r z
lemma splitRow {k r m} (h : Row k r m) (hb : ∀ z, r z < p k) :
    Row (k+1) (splitR (p k) (p m) r) (m+1) := by
  have hp := pp m
  refine ⟨Nat.succ_le_succ h.le, ?_, ?_, ?_⟩
  · intro z
    simp only [splitR, ps, Nat.add_mod_right]
    rw [show z+2*p m=z+p m+p m by omega, h.per, h.per]
  · rw [splitR, ps, Nat.mod_eq_of_lt (show 2*p m-1 < 2*p m by omega), if_neg (by omega),
      show 2*p m-1=(p m-1)+p m by omega, h.per, h.last]
  · intro i j hij hj
    rw [ps] at hj
    simp only [splitR, Nat.mod_eq_of_lt (hij.trans hj), Nat.mod_eq_of_lt hj]
    split_ifs
    · exact Nat.add_lt_add_left (h.dec _ _ hij (by assumption)) _
    · omega
    · have := hb j; omega
    · have ei : i = (i-p m)+p m := by omega
      have ej : j = (j-p m)+p m := by omega
      conv_lhs => rw [ej, h.per]
      conv_rhs => rw [ei, h.per]
      exact h.dec _ _ (by omega) (by omega)

def off (b x : ℕ) : ℕ := x-x%p b
lemma off_small {b x : ℕ} (h : x < p b) : off b x=0 := by simp [off, Nat.mod_eq_of_lt h]
lemma tag_zero (t u : ℕ) : tag t 0 u=u := by simp [tag]

def Good (b t U x : ℕ) : Prop := t < x%p b ∧ x%p b < U
instance (b t U x : ℕ) : Decidable (Good b t U x) := by unfold Good; infer_instance

structure GLayer {b : ℕ} (A : Layer b) (t U j : ℕ) extends Layer (b+j) where
  form : ∀ x < p (b+j), Good b t U x → ∀ z,
    r x z = tag t (off b x) (A.r (x%p b) z)
  small : ∀ x < p b, 0 < x → ∀ z, r x z = A.r x z
  base : ∀ x < p (b+j), ∀ z, r x z % p b = A.r (x%p b) z

def start {b : ℕ} (A : Layer b) (t U : ℕ) : GLayer A t U 0 where
  toLayer := A
  form := by
    intro x hx _ z
    change x < p b at hx
    rw [off_small hx, tag_zero, Nat.mod_eq_of_lt hx]
  small := by intros; rfl
  base := by
    intro x hx z; change x < p b at hx
    rw [Nat.mod_eq_of_lt (A.bd hx z), Nat.mod_eq_of_lt hx]
lemma good_mod {b k t U x} (h : b ≤ k) : Good b t U (x%p k) ↔ Good b t U x := by
  unfold Good; rw [Nat.mod_mod_of_dvd _ (pd h)]
lemma tag_step {b k t x u : ℕ} (hk : b ≤ k) (hx : x < p (k+1)) (hu : u < x%p b) :
    tag t (off b x) u % p k = tag t (off b (x%p k)) u := by
  have hkp := pl hk
  have hm := Nat.mod_le x (p b)
  have hbu := Nat.mod_lt x (pp b)
  rw [ps] at hx
  by_cases h : x < p k
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt]; unfold tag off; split_ifs <;> omega
  · have hx' : x = p k+(x-p k) := by omega
    have hmod : x%p k=x-p k := by rw [modD hx, if_neg h]
    rw [hmod]
    have hb : x%p b=(x-p k)%p b := by conv_lhs => rw [hx', bigMod hk]
    have hsm := Nat.mod_le (x-p k) (p b)
    have ho : off b x=p k+off b (x-p k) := by unfold off; omega
    rw [ho]; unfold tag; split_ifs with ht
    · rw [add_assoc, Nat.add_comm (p k), Nat.add_mod_right]
      apply Nat.mod_eq_of_lt
      unfold off; omega
    · exact Nat.mod_eq_of_lt (by omega)

section
variable {b t U j : ℕ} {A : Layer b} (L : GLayer A t U j)

def spl (b t U k x : ℕ) : Prop := p k < x ∧ ¬Good b t U x
instance (b t U k x : ℕ) : Decidable (spl b t U k x) := by unfold spl; infer_instance

def nr (x z : ℕ) : ℕ :=
  if x = 0 then p (b+j+1)-1-z%p (b+j+1)
  else if Good b t U x then tag t (off b x) (A.r (x%p b) z)
  else if spl b t U (b+j) x then splitR (p (b+j)) (p (L.e (x%p (b+j)))) (L.r (x%p (b+j))) z
  else L.r (x%p (b+j)) z

def ne (x : ℕ) : ℕ :=
  if x = 0 then b+j+1
  else if Good b t U x then A.e (x%p b)
  else if spl b t U (b+j) x then L.e (x%p (b+j))+1 else L.e (x%p (b+j))

lemma nr_proj {x : ℕ} (hx : x < p (b+j+1)) (z : ℕ) :
    nr L x z % p (b+j) = L.r (x%p (b+j)) z := by
  have hk : b ≤ b+j := by omega
  have hp := pp (b+j)
  have hm := Nat.mod_lt x hp
  have hmb := Nat.mod_lt x (pp b)
  unfold nr
  split_ifs with h hg hs
  · subst x; rw [ps, Nat.zero_mod, L.id]; exact revMod hp
  · rw [L.form _ hm ((good_mod hk).mpr hg), Nat.mod_mod_of_dvd _ (pd hk)]
    exact tag_step hk hx (A.lt hmb (by unfold Good at hg; omega) z)
  · unfold splitR; split_ifs
    · rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (L.toLayer.bd hm z)]
    · exact Nat.mod_eq_of_lt (L.toLayer.bd hm z)
  · exact Nat.mod_eq_of_lt (L.toLayer.bd hm z)

def advance (ht : 0 < t) : GLayer A t U (j+1) where
  r := nr L
  e := ne L
  id := by intro z; simp [nr, Nat.add_assoc]
  first := by
    intro x hx h0
    have hp := pp (b+j)
    have hm := Nat.mod_lt x hp
    have hmb := Nat.mod_lt x (pp b)
    have hml := Nat.mod_le x (p b)
    have hx' : x < 2*p (b+j) := by rw [← ps]; exact hx
    unfold nr
    rw [if_neg (by omega)]
    split_ifs with hg hs
    · unfold Good at hg
      rw [A.first _ hmb (by omega), tag, if_pos (by omega)]
      unfold off; omega
    · have hgt := hs.1
      have hm0 : 0 < x%p (b+j) := by rw [modD hx', if_neg (by omega)]; omega
      rw [splitR, Nat.zero_mod, if_pos (pp _), L.first _ hm hm0, modD hx', if_neg (by omega)]
      omega
    · have hle : x ≤ p (b+j) := by by_contra h; exact hs ⟨by omega,hg⟩
      rcases lt_or_eq_of_le hle with h | h
      · rw [Nat.mod_eq_of_lt h,L.first _ h h0]
      · rw [h, Nat.mod_self, L.id, Nat.zero_mod, Nat.sub_zero]
  row := by
    intro x hx
    have hm := Nat.mod_lt x (pp (b+j))
    have hmb := Nat.mod_lt x (pp b)
    unfold nr ne
    split_ifs
    · exact idRow _
    · exact taggedRow (A.row _ hmb) (by omega) ht
    · exact splitRow (L.row _ hm) (L.toLayer.bd hm)
    · exact (L.row _ hm).weaken
  form := by
    intro x hx hg z
    have h0 : x ≠ 0 := by intro h; subst x; simp [Good] at hg
    simp [nr, h0, hg]
  small := by
    intro x hx h0 z
    have h : x < p (b+j) := hx.trans_le (pl (by omega))
    have he : ¬spl b t U (b+j) x := by unfold spl; omega
    unfold nr
    rw [if_neg (by omega)]
    split_ifs
    · rw [off_small hx, tag_zero, Nat.mod_eq_of_lt hx]
    · rw [Nat.mod_eq_of_lt h, L.small _ hx h0]
  base := by
    intro x hx z
    rw [← Nat.mod_mod_of_dvd (nr L x z) (pd (show b ≤ b+j by omega)), nr_proj L hx,
      L.base _ (Nat.mod_lt x (pp (b+j))), Nat.mod_mod_of_dvd _ (pd (show b ≤ b+j by omega))]
end

def grow {b t U : ℕ} (A : Layer b) (ht : 0 < t) : (j : ℕ) → GLayer A t U j
  | 0 => start A t U
  | j+1 => advance (grow A ht j) ht

lemma residueV {b v : ℕ} (hv : 0 < v) (hb : v < p b) (j : ℕ) : (p (b+j)-v)%p b = p b-v := by
  induction j with
  | zero => exact Nat.mod_eq_of_lt (by change p b-v < p b; omega)
  | succ j ih =>
    have hh := pl (show b ≤ b+j by omega)
    change (p (b+j+1)-v)%p b = _
    rw [ps, show 2*p (b+j)-v=p (b+j)+(p (b+j)-v) by omega, bigMod (by omega : b ≤ b+j), ih]
lemma growPeriod {b v t : ℕ} (A : Layer b) (ht : 0 < t) (hv : 0 < v) (hb : v < p b) (j : ℕ) :
    j ≤ (grow (U:=p b-v) A ht j).e (p (b+j)-v) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    let x := p (b+j+1)-v
    have hh := pl (show b ≤ b+j by omega)
    have hx : p (b+j) < x := by dsimp [x]; rw [ps]; omega
    have hx' : x < 2*p (b+j) := by dsimp [x]; rw [ps]; omega
    have hn : ¬Good b t (p b-v) x := by unfold Good; rw [show x%p b = p b-v from residueV hv hb (j+1)]; omega
    have hs : spl b t (p b-v) (b+j) x := ⟨hx,hn⟩
    change j+1 ≤ ne (grow A ht j) x
    rw [ne, if_neg (by omega), if_neg hn, if_pos hs, modD hx', if_neg (by omega),
      show x-p (b+j)=p (b+j)-v by dsimp [x]; rw [ps]; omega]
    exact Nat.succ_le_succ ih

lemma column {b j} (A : Layer b) {x y : ℕ}
    (hx : x < p b) (hy : y < p (b+j)) : A.r x (p (b+j)-1-y) = A.mul x (y%p b) := by
  unfold Layer.mul
  have eq := revBase b j y
  rw [Nat.mod_eq_of_lt hy] at eq
  rw [← eq, (A.row x hx).reduceLevel]

lemma hybridLD {b j t U : ℕ} {A : Layer b} (L : GLayer A t U j) (ha : LD A) (ht : 0 < t)
    {x y z : ℕ} (hx : x < p (b+j)) (hy : y < p (b+j)) (hz : z < p (b+j))
    (gx : Good b t U x) (hu : A.mul (x%p b) (y%p b) ≠ t) :
    L.toLayer.mul x (L.toLayer.mul y z) = L.toLayer.mul (L.toLayer.mul x y) (L.toLayer.mul x z) := by
  let R := L.toLayer.mul
  change R x (R y z) = R (R x y) (R x z)
  have rb {a c} (h : a < p (b+j)) : R a c < p (b+j) := L.toLayer.mul_bd h
  have rf {a c} (h : a < p (b+j)) (hc : c < p (b+j)) (hg : Good b t U a) :
      R a c = tag t (off b a) (A.mul (a%p b) (c%p b)) := by
    change L.r a (p (b+j)-1-c) = _
    rw [L.form a h hg, column A (Nat.mod_lt _ (pp b)) hc]
  have rs {a c} (h : a < p b) (h0 : 0 < a) (hc : c < p (b+j)) : R a c = A.mul a (c%p b) := by
    change L.r a (p (b+j)-1-c) = _
    rw [L.small a h h0, column A h hc]
  have rp {a c} (h : a < p (b+j)) (hc : c < p (b+j)) : R a c % p b = A.mul (a%p b) (c%p b) := by
    change L.r a (p (b+j)-1-c) % p b = _
    rw [L.base a h, column A (Nat.mod_lt _ (pp b)) hc]
  let u := A.mul (x%p b) (y%p b)
  let w := A.mul (x%p b) (z%p b)
  have xb := Nat.mod_lt x (pp b)
  have yb := Nat.mod_lt y (pp b)
  have zb := Nat.mod_lt z (pp b)
  have ub : u < p b := A.mul_bd xb
  have wb : w < p b := A.mul_bd xb
  have ux : u < x%p b := A.mul_lt xb (by have := gx.1; omega)
  have lhs : R x (R y z) = tag t (off b x) (A.mul u w) := by
    rw [rf hx (rb hy) gx, rp hy hz, ha _ _ _ xb yb zb]
  rw [lhs]
  by_cases u0 : u = 0
  · have hh : R x y=0 := by
      rw [rf hx hy gx]; change tag t (off b x) u=0
      rw [u0, tag, if_neg (by omega)]
    rw [hh, show R 0 (R x z) = R x z from L.toLayer.mul_id (rb hx), rf hx hz gx]
    change tag t (off b x) (A.mul u w) = tag t (off b x) w
    rw [u0, A.mul_id wb]
  by_cases hul : u < t
  · have hh : R x y=u := by rw [rf hx hy gx]; exact if_neg (by omega : ¬t ≤ u)
    rw [hh, rs ub (by omega) (rb hx), rp hx hz]
    have h : A.mul u w < u := A.mul_lt ub (by omega)
    exact if_neg (by omega : ¬t ≤ A.mul u w)
  · have hh : R x y=off b x + u := by rw [rf hx hy gx]; exact if_pos (by omega : t ≤ u)
    have hU : (R x y)%p b = u := rp hx hy
    have hG : Good b t U (R x y) := by unfold Good; rw [hU]; have := gx.2; change u ≠ t at hu; omega
    rw [rf (rb hx) (rb hx) hG, hU, rp hx hz]
    have he : off b (R x y) = off b x := by
      change R x y-(R x y)%p b = off b x
      rw [hU, hh, Nat.add_sub_cancel]
    rw [he]

def enc (k : ℕ) (x : Index k) : ℕ := p k - 1 - x.val
lemma enc_lt (k : ℕ) (x : Index k) : enc k x < p k := by unfold enc; have := pp k; omega
lemma enc_inj (k : ℕ) : Function.Injective (enc k) := by
  intro x y h
  apply Fin.ext
  have hx : x.val < p k := x.isLt
  have hy : y.val < p k := y.isLt
  unfold enc at h; omega
lemma enc_proj (k : ℕ) (x : Index (k+1)) : enc k (projectIndex k x) = enc (k+1) x % p k := by
  change p k-1-x.val%p k = (p (k+1)-1-x.val)%p k
  have hx : x.val < 2*p k := by rw [← ps]; exact x.isLt
  rw [ps]
  simpa only [Nat.mod_eq_of_lt hx] using (revMod (B:=p k) (z:=x.val) (pp k)).symm

def Layer.table {k} (L : Layer k) : Table k := fun x y =>
  ⟨p k-1-L.r (enc k x) y.val, by have := pp k; change _ < p k; omega⟩
lemma table_raw {k} (L : Layer k) (x y : Index k) : enc k (L.table x y) = L.r (enc k x) y.val := by
  have h := L.bd (enc_lt k x) y.val
  change p k-1-(p k-1-L.r (enc k x) y.val) = _
  omega
lemma table_enc {k} (L : Layer k) (x y : Index k) : enc k (L.table x y) = L.mul (enc k x) (enc k y) := by
  rw [table_raw]
  unfold Layer.mul enc
  have hy : y.val < p k := y.isLt
  congr 1; omega
lemma table_ld {k} {L : Layer k} {x y z : Index k}
    (h : L.mul (enc k x) (L.mul (enc k y) (enc k z)) = L.mul (L.mul (enc k x) (enc k y)) (L.mul (enc k x) (enc k z))) :
    L.table x (L.table y z) = L.table (L.table x y) (L.table x z) := by
  apply enc_inj k
  simp only [table_enc, h]
lemma periodForm {k} (L : Layer k) (x : Index k) : IsRowPeriodExponent L.table x (L.e (enc k x)) := by
  have H := L.row (enc k x) (enc_lt k x)
  refine ⟨H.le, ?_, ?_⟩
  · intro i hi j hj hij
    change j.val < p (L.e (enc k x)) at hj
    have hh := H.dec i.val j.val hij hj
    have hb := L.bd (enc_lt k x) i.val
    change p k-1-L.r (enc k x) i.val < p k-1-L.r (enc k x) j.val
    omega
  · intro y z hz
    apply Fin.ext
    change p k-1-L.r (enc k x) y.val = p k-1-L.r (enc k x) z.val
    change z.val = y.val + p (L.e (enc k x)) at hz
    rw [hz, H.per]
lemma periodUnique {k op x m n} (hm : IsRowPeriodExponent (n:=k) op x m) (hn : IsRowPeriodExponent op x n) : m=n := by
  suffices h : ∀ {i j}, IsRowPeriodExponent op x i → IsRowPeriodExponent op x j → i ≤ j by
    exact le_antisymm (h hm hn) (h hn hm)
  intro i j hi hj
  by_contra! hlt
  have hh : p j < p i := lt_of_le_of_ne (pl hlt.le) (fun he => hlt.ne (p_inj he))
  let y : Index k := ⟨0,pp k⟩
  let z : Index k := ⟨p j,hh.trans_le (pl hi.1)⟩
  exact (ne_of_lt (hi.2.1 (pp i) hh (show y < z from pp j))) (hj.2.2 y z (by simp [y,z,p]))

def Compatible (L : (k : ℕ) → Layer k) : Prop := ∀ k x, x < p (k+1) → ∀ z,
  (L (k+1)).r x z % p k = (L k).r (x%p k) z
lemma isLike {L : (k : ℕ) → Layer k} (hc : Compatible L) : IsLaverLike (fun k => (L k).table) := by
  refine ⟨?_,?_,?_,?_,fun k x => ⟨_, periodForm (L k) x⟩⟩
  · intro k x; apply Fin.ext
    have hx : x.val < p k := x.isLt
    change p k-1-(L k).r (p k-1-(p k-1)) x.val = x.val
    rw [Nat.sub_self, (L k).id, Nat.mod_eq_of_lt hx]; omega
  · intro k x hx
    change x.val + 1 < p k at hx
    change p k-1-(L k).r (enc k x) 0 = x.val+1
    have hh : 0 < enc k x := by unfold enc; omega
    rw [(L k).first _ (enc_lt k x) hh]; unfold enc; omega
  · intro k x; apply Fin.ext
    change p k-1-(L k).r (enc k x) (p k-1) = p k-1
    have e := (L k).mul_zero (enc_lt k x)
    unfold Layer.mul at e; rw [Nat.sub_zero] at e
    rw [e, Nat.sub_zero]
  · intro k x y
    apply enc_inj k
    change enc k (projectIndex k ((L (k+1)).table x y)) = enc k ((L k).table (projectIndex k x) (projectIndex k y))
    rw [enc_proj, table_raw, table_raw, enc_proj, hc k _ (enc_lt (k+1) x)]
    exact ((L k).row _ (Nat.mod_lt _ (pp k))).reduceLevel _ |>.symm

noncomputable def all (b t U : ℕ) (ht : 0 < t) (k : ℕ) : Layer k :=
  if h : b ≤ k then (show b+(k-b)=k by omega) ▸ (grow (U:=U) (classic b) ht (k-b)).toLayer
  else classic k
lemma grow_cast {b t U i j : ℕ} (A : Layer b) (ht : 0 < t) (h : i=j) (e : b+i=b+j) :
    (e ▸ (grow (U:=U) A ht i).toLayer) = (grow (U:=U) A ht j).toLayer := by
  subst j
  rfl
lemma all_hi (b t U : ℕ) (ht : 0 < t) (j : ℕ) :
    all b t U ht (b+j) = (grow (U:=U) (classic b) ht j).toLayer := by
  unfold all
  rw [dif_pos (show b ≤ b+j by omega)]
  exact grow_cast (classic b) ht (by omega : b+j-b=j) _
lemma all_lo {b t U : ℕ} (ht : 0 < t) {k : ℕ} (hk : k < b) : all b t U ht k = classic k := dif_neg (by omega)
lemma allComp (b t U : ℕ) (ht : 0 < t) : Compatible (all b t U ht) := by
  intro k x hx z
  by_cases hk : b ≤ k
  · obtain ⟨j,rfl⟩ : ∃ j, k=b+j := ⟨k-b,by omega⟩
    change (all b t U ht (b+(j+1))).r x z %p (b+j) = _
    rw [all_hi, all_hi]
    exact nr_proj (grow (U:=U) (classic b) ht j) hx z
  · rw [all_lo ht (by omega : k < b)]
    have h : all b t U ht (k+1) = classic (k+1) := by
      by_cases hh : k+1 < b
      · exact all_lo ht hh
      · have he : k+1=b+0 := by omega
        rw [he, all_hi]; rfl
    rw [h]
    change raw (p (k+1)) x z % p k = raw (p k) (x%p k) z
    rw [ps] at hx ⊢
    exact raw_proj k (raw_rows k) x hx z

abbrev Triple (B : ℕ) := Fin B × Fin B × Fin B
lemma filter_injection {α β : Type} [Fintype α] [Fintype β] {P : α → Prop}
    [DecidablePred P] (f : {x // P x} → β) (hf : Function.Injective f) :
    (Finset.univ.filter P).card ≤ Fintype.card β := by
  rw [← Fintype.card_subtype]; exact Fintype.card_le_of_injective f hf
lemma count_bad (B t v : ℕ) :
    (Finset.univ.filter (fun x : Fin B => ¬(t < x.val ∧ x.val < B-v))).card ≤ t+1+v := by
  let f (x : {x : Fin B // ¬(t < x.val ∧ x.val < B-v)}) : Fin (t+1+v) :=
    ⟨if x.val.val ≤ t then x.val.val else t+1+(x.val.val-(B-v)), by
      have hx := x.property
      have hb := x.val.isLt
      split_ifs <;> omega⟩
  have h : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Fin.ext
    have hx := x.property
    have hy := y.property
    have e := congrArg Fin.val he
    change (if x.val.val ≤ t then x.val.val else t+1+(x.val.val-(B-v))) =
      (if y.val.val ≤ t then y.val.val else t+1+(y.val.val-(B-v))) at e
    split_ifs at e <;> omega
  simpa only [Fintype.card_fin] using filter_injection f h
lemma smallFiber {α : Type} [Fintype α] (u : α → ℕ) (M : ℕ) (hM : 0 < M) :
    ∃ t, 0 < t ∧ t ≤ M ∧
      ((Finset.univ.filter (fun x => u x = t)).card : ℝ) * M ≤ Fintype.card α := by
  classical
  let F (i : Fin M) := (Finset.univ.filter (fun x => u x = i.val+1)).card
  let S : Finset ℕ := (Finset.univ : Finset (Fin M)).image (fun i => i.val+1)
  have hu : (∑ i : Fin M, F i) ≤ Fintype.card α := by
    calc
      _ = ∑ j ∈ S, (Finset.univ.filter (fun x => u x = j)).card := by
        rw [Finset.sum_image]
        intro x hx y hy h
        change x.val+1=y.val+1 at h
        exact Fin.ext (by omega)
      _ ≤ _ := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  by_contra! h
  have hh (i : Fin M) : (Fintype.card α : ℝ) / M < F i := by
    apply (div_lt_iff₀ (by exact_mod_cast hM)).mpr
    exact h (i.val+1) (by omega) i.isLt
  have hs : (∑ _i : Fin M, (Fintype.card α : ℝ) / M) < ∑ i : Fin M, (F i : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,hM⟩⟩)
    exact fun i _ => hh i
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp [hM', mul_div_cancel₀] at hs
  exact (not_lt_of_ge (by exact_mod_cast hu)) hs
lemma count_cylinder {α β : Type} [Fintype α] [Fintype β]
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : α × β => P x.1)).card =
      (Finset.univ.filter P).card * Fintype.card β := by
  classical
  have e : (Finset.univ.filter (fun x : α × β => P x.1)) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by ext x; simp
  rw [e, Finset.card_product, Finset.card_univ]
lemma count_cylinder2 (B : ℕ) (P : Fin B → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : Triple B => P x.2.1)).card =
      (Finset.univ.filter P).card * (B*B) := by
  classical
  let E : Triple B ≃ Triple B :=
    ⟨fun x => (x.2.1,x.1,x.2.2), fun x => (x.2.1,x.1,x.2.2), fun _ => rfl, fun _ => rfl⟩
  have eq : (Finset.univ.filter (fun x : Triple B => P x.2.1)).map E.toEmbedding =
      (Finset.univ.filter (fun x : Triple B => P x.1)) := by
    ext x
    constructor
    · intro h; obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
      simpa [E] using hy
    · intro h; exact Finset.mem_map.mpr ⟨E.symm x, by simpa [E] using h, E.apply_symm_apply x⟩
  rw [← Finset.card_map E.toEmbedding, eq, count_cylinder]
  simp
lemma selected {B M v : ℕ} (hM : 0 < M) (u : Triple B → ℕ) (δ ε : ℝ)
    (hδ : δ + 3*ε = 1) (heM : 1 < ε*M) (heB : (M+1+v : ℝ) < ε*B) :
    ∃ t, 0 < t ∧ t ≤ M ∧ δ*(B:ℝ)^3 ≤
      ((Finset.univ.filter (fun a : Triple B =>
        (t < a.1.val ∧ a.1.val < B-v) ∧ (t < a.2.1.val ∧ a.2.1.val < B-v) ∧ u a ≠ t)).card : ℝ) := by
  classical
  obtain ⟨t,ht,htM,hf⟩ := smallFiber u M hM
  refine ⟨t,ht,htM,?_⟩
  let P (x : Fin B) : Prop := t < x.val ∧ x.val < B-v
  let s := (Finset.univ : Finset (Triple B)).filter (fun a => P a.1 ∧ P a.2.1 ∧ u a ≠ t)
  let s1 := (Finset.univ : Finset (Triple B)).filter (fun a => ¬P a.1)
  let s2 := (Finset.univ : Finset (Triple B)).filter (fun a => ¬P a.2.1)
  let s3 := (Finset.univ : Finset (Triple B)).filter (fun a => u a = t)
  change _ ≤ (s.card : ℝ)
  have hcov : (Finset.univ : Finset (Triple B)) ⊆ s ∪ s1 ∪ s2 ∪ s3 := by
    intro x hx
    by_cases h1 : P x.1 <;> by_cases h2 : P x.2.1 <;> by_cases h3 : u x = t <;>
      simp [s,s1,s2,s3,h1,h2,h3]
  have hc : B*(B*B) ≤ s.card+s1.card+s2.card+s3.card := by
    simpa using (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hc' : (B:ℝ)^3 ≤ (s.card : ℝ)+(s1.card : ℝ)+(s2.card : ℝ)+(s3.card : ℝ) := by
    have h : (B:ℝ)*((B:ℝ)*(B:ℝ)) ≤ (s.card : ℝ)+(s1.card : ℝ)+(s2.card : ℝ)+(s3.card : ℝ) := by exact_mod_cast hc
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h
  have hh : ((Finset.univ.filter (fun x : Fin B => ¬P x)).card : ℝ) ≤ ε*B := by
    have z : ((Finset.univ.filter (fun x : Fin B => ¬P x)).card : ℝ) ≤ (t+1+v : ℝ) := by
      exact_mod_cast count_bad B t v
    have z' : (t : ℝ) ≤ M := by exact_mod_cast htM
    linarith
  have h1 : (s1.card : ℝ) ≤ ε*(B:ℝ)^3 := by
    dsimp [s1]
    rw [count_cylinder (β:=Fin B × Fin B) (fun x : Fin B => ¬P x)]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc
      _ ≤ (ε*B)*((B:ℝ)*B) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have h2 : (s2.card : ℝ) ≤ ε*(B:ℝ)^3 := by
    dsimp [s2]
    rw [count_cylinder2 B (fun x : Fin B => ¬P x), Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ (ε*B)*((B:ℝ)*B) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have h3 : (s3.card : ℝ) ≤ ε*(B:ℝ)^3 := by
    have h : (s3.card : ℝ)*M ≤ (B:ℝ)^3 := by simpa [s3, pow_succ, mul_assoc] using hf
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < M by exact_mod_cast hM)
    have h' := mul_le_mul_of_nonneg_right (le_of_lt heM) (show 0 ≤ (B:ℝ)^3 by positivity)
    linarith only [h, show (B:ℝ)^3 ≤ ε*(B:ℝ)^3*M by linarith only [h']]
  have hsum := congrArg (fun x : ℝ => x*(B:ℝ)^3) hδ
  linarith only [hc',h1,h2,h3,hsum]

def liftI {b j : ℕ} (a : Fin (p b)) (h : Fin (p j)) : Index (b+j) :=
  let r := finProdFinEquiv (h,a)
  ⟨p (b+j)-1-r.val, by change _ < p (b+j); have := pp (b+j); omega⟩
lemma liftI_enc {b j : ℕ} (a : Fin (p b)) (h : Fin (p j)) : enc (b+j) (liftI a h) = a.val+p b*h.val := by
  have hh := (finProdFinEquiv (h,a)).isLt
  change a.val+p b*h.val < p j*p b at hh
  rw [mul_comm (p j), ← pm] at hh
  change p (b+j)-1-(p (b+j)-1-(a.val+p b*h.val)) = _
  omega
lemma liftI_mod {b j : ℕ} (a : Fin (p b)) (h : Fin (p j)) : enc (b+j) (liftI a h)%p b = a.val := by
  rw [liftI_enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
lemma liftI_inj {b j : ℕ} (a a' : Fin (p b)) (h h' : Fin (p j)) (he : liftI a h = liftI a' h') :
    a=a' ∧ h=h' := by
  have e := congrArg (enc (b+j)) he
  rw [liftI_enc, liftI_enc] at e
  have ea : a = a' := Fin.ext (by simpa only [liftI_mod] using congrArg (fun v => enc (b+j) v % p b) he)
  subst a'
  refine ⟨rfl, Fin.ext ?_⟩
  exact Nat.eq_of_mul_eq_mul_left (pp b) (by omega)
lemma countLift {b j : ℕ} (op : Table (b+j)) (S : Triple (p b) → Prop) [DecidablePred S]
    (h : ∀ (a : Triple (p b)) (d : Triple (p j)), S a →
      op (liftI a.1 d.1) (op (liftI a.2.1 d.2.1) (liftI a.2.2 d.2.2)) =
      op (op (liftI a.1 d.1) (liftI a.2.1 d.2.1)) (op (liftI a.1 d.1) (liftI a.2.2 d.2.2)))
    (δ : ℝ) (hb : δ*(p b:ℝ)^3 ≤ ((Finset.univ.filter S).card : ℝ)) :
    δ ≤ distributivityDensity op := by
  classical
  let Q (x : Triple (p (b+j))) : Prop := op x.1 (op x.2.1 x.2.2) = op (op x.1 x.2.1) (op x.1 x.2.2)
  let F (a : {a // S a} × Triple (p j)) : {x // Q x} :=
    ⟨(liftI a.1.val.1 a.2.1, liftI a.1.val.2.1 a.2.2.1, liftI a.1.val.2.2 a.2.2.2), h _ _ a.1.property⟩
  have hF : Function.Injective F := by
    intro a d e
    have eq1 := liftI_inj _ _ _ _ (congrArg (fun x => x.val.1) e)
    have eq2 := liftI_inj _ _ _ _ (congrArg (fun x => x.val.2.1) e)
    have eq3 := liftI_inj _ _ _ _ (congrArg (fun x => x.val.2.2) e)
    exact Prod.ext (Subtype.ext (Prod.ext eq1.1 (Prod.ext eq2.1 eq3.1))) (Prod.ext eq1.2 (Prod.ext eq2.2 eq3.2))
  have hc := Fintype.card_le_of_injective F hF
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype] at hc
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hc' : ((Finset.univ.filter S).card : ℝ)*(p j:ℝ)^3 ≤ ((Finset.univ.filter Q).card : ℝ) := by
    have e : (p j:ℝ)^3 = (p j:ℝ)*((p j:ℝ)*(p j:ℝ)) := by ring
    rw [e]; exact_mod_cast hc
  unfold distributivityDensity
  change δ ≤ ((Finset.univ.filter Q).card : ℝ) / (Fintype.card (Triple (p (b+j))) : ℝ)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  apply (le_div_iff₀ (by have := pp (b+j); positivity)).mpr
  calc
    _ = (δ*(p b:ℝ)^3)*(p j:ℝ)^3 := by rw [pm, Nat.cast_mul]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hb (by positivity)).trans hc'

lemma densityOne {k} {L : Layer k} (h : LD L) : distributivityDensity L.table = 1 := by
  unfold distributivityDensity
  let Q (a : Triple (p k)) : Prop := L.table a.1 (L.table a.2.1 a.2.2) =
      L.table (L.table a.1 a.2.1) (L.table a.1 a.2.2)
  have H (a : Triple (p k)) : Q a := table_ld (h _ _ _ (enc_lt k _) (enc_lt k _) (enc_lt k _))
  have eq : Finset.univ.filter Q = Finset.univ := by ext a; simp [H a]
  change ((Finset.univ.filter Q).card : ℝ) / (Fintype.card (Triple (p k)) : ℝ) = 1
  rw [eq, Finset.card_univ, div_self]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have := pp k
  positivity

end OMA.Build221409

open OMA.S_mo_221409 OMA.Build221409

theorem OMA.solution : type_of% @OMA.S_mo_221409.main := by
  classical
  intro δ hδ v hv
  let ε : ℝ := (1-δ)/3
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (1/ε)
  have hM0 : 0 < M := by
    have hh : (0:ℝ) < M := (by positivity : 0 < 1/ε).trans hM
    exact_mod_cast hh
  have hMe : 1 < ε*M := by rw [mul_comm]; exact (div_lt_iff₀ he).mp hM
  obtain ⟨b,hb⟩ := exists_nat_gt (max ((M+1+v : ℝ)/ε) (v:ℝ))
  have hbp : (b:ℝ) ≤ (p b:ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n:=b)).le
  have hvb : v < p b := by exact_mod_cast ((le_max_right _ _).trans_lt hb).trans_le hbp
  have hbe : (M+1+v : ℝ) < ε*p b := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (((le_max_left _ _).trans_lt hb).trans_le hbp)
  let u (a : Triple (p b)) := (classic b).mul a.1.val a.2.1.val
  obtain ⟨t,ht,htM,hsel⟩ := selected hM0 u δ ε (by dsimp [ε]; ring) hMe hbe
  let U := p b-v
  let L := all b t U ht
  let H := isLike (allComp b t U ht)
  refine ⟨fun k => (L k).table, H, ?_, fun n => b+n, ?_, ?_⟩
  · intro k
    change δ ≤ distributivityDensity (all b t U ht k).table
    by_cases hk : b ≤ k
    · obtain ⟨j,rfl⟩ : ∃ j, k=b+j := ⟨k-b,by omega⟩
      rw [all_hi]
      apply countLift _ _ _ δ hsel
      intro a d ha
      apply table_ld
      apply hybridLD _ (classicLD b) ht (enc_lt _ _) (enc_lt _ _) (enc_lt _ _)
      · unfold Good; rw [liftI_mod]; exact ha.1
      · rw [liftI_mod, liftI_mod]; exact ha.2.2
    · rw [all_lo ht (by omega : k < b), densityOne (classicLD k)]
      exact hδ.le
  · simpa only [Nat.unpaired, Nat.unpair_pair, id_eq] using
      (Nat.Primrec.add.comp (Nat.Primrec.pair (Nat.Primrec.const b) Nat.Primrec.id))
  · intro n
    have hr : v ≤ 2^(b+n) := hvb.le.trans (pl (show b ≤ b+n by omega))
    refine ⟨hr,?_⟩
    let x : Index (b+n) := ⟨v-1,by omega⟩
    have hp : IsRowPeriodExponent (L (b+n)).table x (rowPeriodExponent _ H (b+n) x) :=
      Classical.choose_spec (H.2.2.2.2 (b+n) x)
    change n ≤ rowPeriodExponent _ H (b+n) x
    rw [periodUnique hp (periodForm (L (b+n)) x)]
    have e : enc (b+n) x = p (b+n)-v := by change p (b+n)-1-(v-1)=_; omega
    change n ≤ (all b t U ht (b+n)).e (enc (b+n) x)
    rw [all_hi,e]
    exact growPeriod (classic b) ht hv hvb n