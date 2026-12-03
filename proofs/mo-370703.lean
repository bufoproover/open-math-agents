import OMAStatements.S_mo_370703

open OMA.S_mo_370703
namespace OMA370

abbrev P := Equiv.Perm Registers
@[simp] theorem ma (g h : P) (x : Registers) : (g * h) x = g (h x) := rfl
@[simp] theorem oa (x : Registers) : (1 : P) x = x := rfl
@[simp] theorem ai (g : P) (x : Registers) : g ((g⁻¹ : P) x) = x := g.apply_symm_apply x
abbrev head {n : ℕ} (x : Registers) : Tuple n := fun j => x j.val

def pv {n : ℕ} (a : Tuple n) (i : ℕ) : ℤ := if h : i < n then a ⟨i,h⟩ else 0

def pad {n : ℕ} (a : Tuple n) : Registers where
  support := (Finset.range n).filter fun i => pv a i ≠ 0
  toFun := pv a
  mem_support_toFun := by
    intro i
    by_cases hi : i < n <;> simp [pv, hi]

@[simp] theorem pa {n : ℕ} (a : Tuple n) (i : ℕ) : pad a i = if h : i < n then a ⟨i,h⟩ else 0 := rfl
@[simp] theorem hp {n : ℕ} (a : Tuple n) : head (pad a) = a := by
  funext j
  change pad a j.val = a j
  simp [j.isLt]

def Loc (n : ℕ) (g : P) : Prop :=
  (∀ x i, n ≤ i → g x i = x i) ∧
  (∀ (x y : Registers), (∀ i < n, x i = y i) → ∀ i < n, g x i = g y i)

theorem lm {n m : ℕ} {g : P} (h : Loc n g) (hn : n ≤ m) : Loc m g := by
  refine ⟨fun x i hi => h.1 x i (hn.trans hi), ?_⟩
  intro x y he i hi
  by_cases ht : i < n
  · exact h.2 x y (fun j hj => he j (hj.trans_le hn)) i ht
  · rw [h.1 x i (by omega), h.1 y i (by omega), he i hi]

theorem lext {n : ℕ} {g : P} (h : Loc n g) : ∃ f : Equiv.Perm (Tuple n), IsExtension f g := by
  classical
  let F : Tuple n → Tuple n := fun a => head (g (pad a))
  have ev (x : Registers) : (head (g x) : Tuple n) = F (head x) := by
    funext j
    exact h.2 x (pad (head x)) (fun i hi => by simp [hi]) j j.isLt
  have inj : Function.Injective F := by
    intro a b hab
    have he : g (pad a) = g (pad b) := by
      ext i
      by_cases hi : i < n
      · exact congrFun hab ⟨i,hi⟩
      · simp [h.1 _ i (by omega : n ≤ i), hi]
    have eq := congrArg (fun x : Registers => (head x : Tuple n)) (g.injective he)
    rwa [hp, hp] at eq
  have sur : Function.Surjective F := by
    intro a
    refine ⟨head (g.symm (pad a)), ?_⟩
    rw [← ev, g.apply_symm_apply, hp]
  refine ⟨Equiv.ofBijective F ⟨inj,sur⟩, ?_⟩
  intro x i
  split_ifs with hi
  · exact congrFun (ev x) ⟨i,hi⟩
  · exact h.1 x i (by omega)

theorem lmul {n : ℕ} {g h : P} (hg : Loc n g) (hh : Loc n h) : Loc n (g * h) :=
  ⟨fun x i hi => (hg.1 (h x) i hi).trans (hh.1 x i hi), fun x y he => hg.2 _ _ (hh.2 x y he)⟩

theorem linv {n : ℕ} {g : P} (hg : Loc n g) : Loc n g⁻¹ := by
  obtain ⟨f,hf⟩ := lext hg
  refine ⟨?_, ?_⟩
  · intro x i hi
    simpa using (hg.1 ((g⁻¹ : P) x) i hi).symm
  · intro x y he
    have eqn (x : Registers) : f (head ((g⁻¹ : P) x)) = head x := by
      funext j
      simpa only [j.isLt, dif_pos, ai] using (hf ((g⁻¹ : P) x) j.val).symm
    have eq : (head ((g⁻¹ : P) x) : Tuple n) = head ((g⁻¹ : P) y) := by
      apply f.injective
      rw [eqn, eqn]
      exact funext (fun i => he i i.isLt)
    exact fun i hi => congrFun eq ⟨i,hi⟩

def lg (n : ℕ) : Subgroup P where
  carrier := {g | Loc n g}
  one_mem' := ⟨fun _ _ _ => rfl, fun _ _ h => h⟩
  mul_mem' := lmul
  inv_mem' := linv

theorem lp {n : ℕ} {g : P} (h : Loc n g) (a : ℤ) : Loc n (g ^ a) := (lg n).zpow_mem h a

def C {n : ℕ} (g : P) (h : Loc n g) : P where
  toFun := fun x => (g ^ (x n)) x
  invFun := fun x => (g ^ (-(x n))) x
  left_inv x := by
    change (g ^ (-((g ^ (x n)) x n))) ((g ^ (x n)) x) = x
    rw [(lp h (x n)).1 x n le_rfl, ← ma, ← zpow_add, neg_add_cancel, zpow_zero, oa]
  right_inv x := by
    change (g ^ ((g ^ (-x n)) x n)) ((g ^ (-x n)) x) = x
    rw [(lp h (-x n)).1 x n le_rfl, ← ma, ← zpow_add, add_neg_cancel, zpow_zero, oa]

@[simp] theorem ca {n : ℕ} (g : P) (h : Loc n g) (x : Registers) : C g h x = (g ^ (x n)) x := rfl
@[simp] theorem cia {n : ℕ} (g : P) (h : Loc n g) (x : Registers) : (C g h)⁻¹ x = (g ^ (-(x n))) x := rfl

theorem lc {n : ℕ} {g : P} (h : Loc n g) : Loc (n+1) (C g h) := by
  refine ⟨fun x i hi => (lp h (x n)).1 x i (by omega), ?_⟩
  intro x y he
  have ha := he n (by omega)
  simpa only [ca, ha] using (lm (lp h (y n)) (by omega : n ≤ n+1)).2 x y he

def ren (s : Equiv.Perm ℕ) : P := Finsupp.equivCongrLeft s
@[simp] theorem ra (s : Equiv.Perm ℕ) (x : Registers) (i : ℕ) : ren s x i = x (s.symm i) := by
  rw [ren, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
@[simp] theorem ria (s : Equiv.Perm ℕ) (x : Registers) (i : ℕ) : (ren s).symm x i = x (s i) := by
  have eq := congrArg (fun y : Registers => y (s i)) ((ren s).apply_symm_apply x)
  simpa only [ra, s.symm_apply_apply] using eq

def R (s : Equiv.Perm ℕ) (g : P) : P := ren s * g * (ren s)⁻¹
@[simp] theorem Ra (s : Equiv.Perm ℕ) (g : P) (x : Registers) (i : ℕ) :
    R s g x i = g ((ren s).symm x) (s.symm i) := by simp [R]

theorem lR {n m : ℕ} {s : Equiv.Perm ℕ} {g : P} (hg : Loc n g)
    (hs : ∀ i < n, s i < m) : Loc m (R s g) := by
  have bound (i : ℕ) (hi : m ≤ i) : n ≤ s.symm i := by
    by_contra! h
    have ht := hs _ h
    simp at ht
    omega
  refine ⟨fun x i hi => by simp [hg.1 _ _ (bound i hi)], ?_⟩
  intro x y h i hi
  by_cases hu : s.symm i < n
  · simpa only [Ra] using hg.2 ((ren s).symm x) ((ren s).symm y) (fun j hj => by simp [h _ (hs j hj)]) _ hu
  · simp [hg.1 _ _ (by omega : n ≤ s.symm i), h i hi]

def FM (s : Equiv.Perm ℕ) : Prop := ∃ n, ∀ i, n ≤ i → s i = i

theorem fswap (i j : ℕ) : FM (Equiv.swap i j) :=
  ⟨max i j + 1, fun k hk => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

theorem pair_perm (i j : ℕ) (h : i ≠ j) : ∃ s : Equiv.Perm ℕ, s 0 = i ∧ s 1 = j ∧ FM s := by
  let t : Equiv.Perm ℕ := Equiv.swap 0 i
  have ht : t 0 = i := Equiv.swap_apply_left _ _
  have hn : t 1 ≠ i := by
    rw [← ht]
    intro e
    have := t.injective e
    omega
  let s : Equiv.Perm ℕ := Equiv.swap (t 1) j * t
  refine ⟨s,?_,?_,max (max 0 i) (max (t 1) j) + 1,?_⟩
  · change (Equiv.swap (t 1) j) (t 0) = i
    rw [ht, Equiv.swap_apply_of_ne_of_ne hn.symm h]
  · exact Equiv.swap_apply_left _ _
  · intro k hk
    change (Equiv.swap (t 1) j) (Equiv.swap 0 i k) = k
    rw [Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ 0) (by omega : k ≠ i),
        Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ t 1) (by omega : k ≠ j)]

structure Rules (H : Subgroup P) : Prop where
  base : unitTranslationGenerators ⊆ (H : Set P)
  ctr : ∀ (n : ℕ) (f : Equiv.Perm (Tuple n)) (u v : P), IsExtension f u → u ∈ H →
    (∀ x : Registers, v x = (u ^ (x n)) x) → v ∈ H
  rel : ∀ (s : Equiv.Perm ℕ) (r u : P), FM s →
    (∀ (x : Registers) (i : ℕ), r x (s i) = x i) → u ∈ H → r * u * r⁻¹ ∈ H

theorem memC {H : Subgroup P} (K : Rules H) {n : ℕ} {g : P} (hl : Loc n g) (hg : g ∈ H) : C g hl ∈ H := by
  obtain ⟨f,hf⟩ := lext hl
  exact K.ctr n f g _ hf hg (fun _ => rfl)

theorem memR {H : Subgroup P} (K : Rules H) {s : Equiv.Perm ℕ} {g : P} (hs : FM s) (hg : g ∈ H) : R s g ∈ H :=
  K.rel s (ren s) g hs (fun x i => by simp) hg

def atVal (i : ℕ) (a : ℤ) (x : Registers) (j : ℕ) : ℤ := x j + if i = j then a else 0

def addAt (i : ℕ) (a : ℤ) (x : Registers) : Registers where
  support := (insert i x.support).filter fun j => atVal i a x j ≠ 0
  toFun := atVal i a x
  mem_support_toFun := by
    intro j
    rw [Finset.mem_filter, Finset.mem_insert]
    by_cases h : i=j
    · simp [h]
    · have hv : atVal i a x j = x j := by simp [atVal,h]
      simp only [Ne.symm h, false_or, hv, Finsupp.mem_support_iff, and_self]

theorem addAt_eq (i : ℕ) (a : ℤ) (x : Registers) : addAt i a x = x + Finsupp.single i a := by
  ext j
  change atVal i a x j = (x + Finsupp.single i a) j
  by_cases h : i=j
  · subst j; simp [atVal]
  · simp [atVal,h,Finsupp.single_eq_of_ne (Ne.symm h)]

def bend (i : ℕ) (F : Registers → ℤ)
    (h : ∀ (x : Registers) (a : ℤ), F (x + Finsupp.single i a) = F x) : P where
  toFun x := addAt i (F x) x
  invFun x := addAt i (- F x) x
  left_inv x := by dsimp; rw [addAt_eq, addAt_eq, h, add_assoc, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, add_zero]
  right_inv x := by dsimp; rw [addAt_eq, addAt_eq, h, add_assoc, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, add_zero]

theorem ba (i : ℕ) (F : Registers → ℤ) (h : ∀ x a, F (x + Finsupp.single i a) = F x) (x : Registers) :
    bend i F h x = x + Finsupp.single i (F x) := addAt_eq _ _ _

theorem bend_zpow (i : ℕ) (F : Registers → ℤ)
    (h : ∀ (x : Registers) (a : ℤ), F (x + Finsupp.single i a) = F x) (e : ℤ) :
    bend i F h ^ e = bend i (fun x => e * F x) (by simp [h]) := by
  let φ : Multiplicative ℤ →* P := {
    toFun := fun a => bend i (fun x => a.toAdd * F x) (by simp [h])
    map_one' := by ext x j; change bend i _ _ x j = x j; simp [ba]
    map_mul' := fun a b => by
      ext x j
      simp only [ma, ba, h]
      change (x + Finsupp.single i ((a.toAdd + b.toAdd) * F x)) j = _
      rw [add_mul, add_comm (a.toAdd * F x), Finsupp.single_add, add_assoc] }
  have hφ : φ (Multiplicative.ofAdd (1:ℤ)) = bend i F h := by
    ext x j
    change bend i (fun x => 1 * F x) (by simp [h]) x j = bend i F h x j
    simp [ba]
  have eq := φ.map_zpow (Multiplicative.ofAdd (1:ℤ)) e
  rw [hφ] at eq
  rw [← eq]
  ext x j
  change bend i (fun x => ((Multiplicative.ofAdd (1:ℤ) ^ e).toAdd) * F x) (by simp [h]) x j = _
  simp [ba]

def tr (i : ℕ) (a : ℤ) : P := bend i (fun _ => a) (fun _ _ => rfl)
def sh (i j : ℕ) (a : ℤ) (h : i ≠ j) : P :=
  bend i (fun x => a * x j) (by
    intro x b
    simp [Finsupp.single_eq_of_ne (Ne.symm h)])

@[simp] theorem ta (i : ℕ) (a : ℤ) (x : Registers) (j : ℕ) : tr i a x j = x j + if i = j then a else 0 := rfl
@[simp] theorem sha (i j : ℕ) (a : ℤ) (h : i ≠ j) (x : Registers) (k : ℕ) :
    sh i j a h x k = x k + if i = k then a * x j else 0 := rfl

theorem tz (i : ℕ) (a e : ℤ) : tr i a ^ e = tr i (e*a) := bend_zpow _ _ _ _
theorem sz (i j : ℕ) (a e : ℤ) (h : i ≠ j) : sh i j a h ^ e = sh i j (e*a) h := by
  unfold sh
  rw [bend_zpow]
  ext x k
  simp only [ba, mul_assoc]

theorem ltr {n i : ℕ} (hi : i < n) (a : ℤ) : Loc n (tr i a) := by
  refine ⟨fun x j hj => by simp [show i ≠ j by omega], fun x y he j hj => by simp [he j hj]⟩

theorem lsh {n i j : ℕ} {h : i ≠ j} (hi : i < n) (hj : j < n) (a : ℤ) : Loc n (sh i j a h) := by
  refine ⟨fun x k hk => by simp [show i ≠ k by omega], fun x y he k hk => by simp [he k hk, he j hj]⟩

theorem memT {H : Subgroup P} (K : Rules H) (i : ℕ) (a : ℤ) : tr i a ∈ H := by
  have h0 : tr 0 1 ∈ H := K.base (by
    intro x j
    by_cases e : j=0 <;> simp [e, Ne.symm])
  have h1 : tr 0 a ∈ H := by simpa [tz] using H.zpow_mem h0 a
  let s : Equiv.Perm ℕ := Equiv.swap 0 i
  have eq : R s (tr 0 a) = tr i a := by
    ext x j
    have hs : s 0 = i := Equiv.swap_apply_left _ _
    have e : 0 = s.symm j ↔ i = j := by rw [s.eq_symm_apply, hs]
    simp [e]
  rw [← eq]
  exact memR K (fswap 0 i) h1

theorem memS {H : Subgroup P} (K : Rules H) (i j : ℕ) (a : ℤ) (h : i ≠ j) : sh i j a h ∈ H := by
  obtain ⟨s,hs0,hs1,hs⟩ := pair_perm i j h
  have eq : R s (C (tr 0 a) (ltr (n:=1) (by decide) a)) = sh i j a h := by
    ext x k
    have e : 0 = s.symm k ↔ i = k := by rw [s.eq_symm_apply, hs0]
    simp [tz, hs1, e, mul_comm]
  rw [← eq]
  exact memR K hs (memC K _ (memT K 0 a))

def turn : P := sh 1 2 1 (by decide) * sh 2 1 (-1) (by decide) * sh 1 2 1 (by decide)

theorem lturn : Loc 3 turn := lmul (lmul (lsh (by decide) (by decide) _) (lsh (by decide) (by decide) _)) (lsh (by decide) (by decide) _)
theorem mturn {H : Subgroup P} (K : Rules H) : turn ∈ H := H.mul_mem (H.mul_mem (memS K ..) (memS K ..)) (memS K ..)

def A : P := tr 1 1 * turn * turn * sh 0 1 1 (by decide)

theorem lA : Loc 3 A := lmul (lmul (lmul (ltr (by decide) _) lturn) lturn) (lsh (by decide) (by decide) _)
theorem mA {H : Subgroup P} (K : Rules H) : A ∈ H := H.mul_mem (H.mul_mem (H.mul_mem (memT K ..) (mturn K)) (mturn K)) (memS K ..)

theorem a0 (x : Registers) : A x 0 = x 0 + x 1 := by simp [A,turn]
theorem a1 (x : Registers) : A x 1 = 1 - x 1 := by simp [A,turn]; ring
theorem a2 (x : Registers) : A x 2 = -x 2 := by simp [A,turn]

theorem evenA (q : ℤ) : A ^ ((2:ℤ)*q) = tr 0 q := by
  have e : A ^ (2:ℤ) = tr 0 1 := by
    rw [show (2:ℤ) = (1:ℤ)+1 by decide, zpow_add, zpow_one]
    ext x i
    by_cases hi : i < 3
    · interval_cases i <;> simp [a0,a1,a2]
    · simp [lA.1 _ _ (by omega : 3 ≤ i), show 0 ≠ i by omega]
  rw [zpow_mul, e, tz, mul_one]

def D : P := sh 3 0 (-1) (by decide) * sh 0 3 1 (by decide) * (C A lA)⁻¹ * sh 3 0 2 (by decide)

theorem lD : Loc 4 D := lmul (lmul (lmul (lsh (by decide) (by decide) _) (lsh (by decide) (by decide) _))
  (linv (lc lA))) (lsh (by decide) (by decide) _)
theorem mD {H : Subgroup P} (K : Rules H) : D ∈ H := H.mul_mem (H.mul_mem (H.mul_mem (memS K ..)
  (memS K ..)) (H.inv_mem (memC K lA (mA K)))) (memS K ..)

theorem da (x : Registers) (h : x 3 = 0) :
    D x 0 = 2*x 0 ∧ D x 1 = x 1 ∧ D x 2 = x 2 ∧ D x 3 = 0 := by
  have e : -(sh 3 0 2 (by decide) x 3) = 2 * (-x 0) := by simp [h]
  simp only [D, ma, cia]
  rw [e, evenA]
  simp [h]

theorem dp (x : Registers) (h : x 3 = 0) (n : ℕ) :
    (D ^ n) x 0 = (2:ℤ)^n*x 0 ∧ (D ^ n) x 1 = x 1 ∧ (D ^ n) x 2 = x 2 ∧ (D ^ n) x 3 = 0 := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [pow_succ', ma]
    rcases da ((D^n) x) ih.2.2.2 with ⟨a,b,c,d⟩
    refine ⟨?_,b.trans ih.2.1,c.trans ih.2.2.1,d⟩
    rw [a,ih.1,pow_succ']
    ring

theorem lS0 : Loc 5 (sh 4 3 1 (by decide)) := lsh (by decide) (by decide) _
def S : P := sh 3 5 (-1) (by decide) * C (sh 4 3 1 (by decide)) lS0 * sh 3 5 1 (by decide)

theorem lS : Loc 6 S := lmul (lmul (lsh (by decide) (by decide) _) (lc lS0)) (lsh (by decide) (by decide) _)
theorem mS {H : Subgroup P} (K : Rules H) : S ∈ H :=
  H.mul_mem (H.mul_mem (memS K ..) (memC K lS0 (memS K ..))) (memS K ..)

theorem Sa (x : Registers) (i : ℕ) : S x i = x i + if 4=i then x 5*(x 3+x 5) else 0 := by
  by_cases h3 : i=3
  · subst i; simp [S, sz]
  · by_cases h4 : i=4
    · subst i; simp [S, sz]
    · simp [S, sz, Ne.symm h3, Ne.symm h4]

def M : P := C A lA * sh 3 0 1 (by decide) * C D lD * tr 0 1 * S

theorem lM : Loc 6 M := lmul (lmul (lmul (lmul (lm (lc lA) (by decide)) (lsh (by decide) (by decide) _))
  (lm (lc lD) (by decide))) (ltr (by decide) _)) lS

theorem mM {H : Subgroup P} (K : Rules H) : M ∈ H := H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem
  (memC K lA (mA K)) (memS K ..)) (memC K lD (mD K))) (memT K ..)) (mS K)

theorem M5 (x : Registers) : M x 5 = x 5 := by
  simp only [M, ma, ca]
  rw [(lp lA _).1 _ 5 (by decide), sha, if_neg (by decide), add_zero, (lp lD _).1 _ 5 (by decide), ta,
    if_neg (by decide), add_zero, Sa, if_neg (by decide), add_zero]

theorem M1 (x : Registers) (h0 : x 0 = 0) (h1 : x 1 = 0) (h3 : x 3 = 0) (h4 : x 4 = 0) :
    M x 1 = if x 5 = 0 then 1 else 0 := by
  let y := tr 0 1 (S x)
  have y0 : y 0 = 1 := by simp [y, Sa, h0]
  have y1 : y 1 = 0 := by simp [y, Sa, h1]
  have y3 : y 3 = 0 := by simp [y, Sa, h3]
  have y4 : y 4 = x 5 * x 5 := by simp [y, Sa, h3, h4]
  let n := (x 5 * x 5).toNat
  have hn : (n : ℤ) = y 4 := (Int.toNat_of_nonneg (mul_self_nonneg (x 5))).trans y4.symm
  let w := (D ^ n) y
  obtain ⟨w0,w1,_,w3⟩ := dp y y3 n
  have hw0 : w 0 = (2:ℤ)^n := by simpa [w,y0] using w0
  have hw1 : w 1 = 0 := w1.trans y1
  have hw3 : w 3 = 0 := w3
  let v := sh 3 0 1 (by decide) w
  have hv1 : v 1 = 0 := by simp [v,hw1]
  have hv3 : v 3 = (2:ℤ)^n := by simp [v, hw0, hw3]
  change (A ^ ((sh 3 0 1 (by decide) ((D ^ (y 4)) y)) 3)) (sh 3 0 1 (by decide) ((D ^ (y 4)) y)) 1 = _
  rw [← hn, zpow_natCast]
  change (A ^ (v 3)) v 1 = _
  rw [hv3]
  by_cases h : x 5 = 0
  · have nz : n = 0 := by simp [n,h]
    simp [nz,h,a1,hv1]
  · have nz : n ≠ 0 := by
      intro e
      have he := mul_eq_zero.mp (show x 5 * x 5 = 0 by rw [← y4, ← hn, e]; rfl)
      exact h (he.elim id id)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
    rw [hk, pow_succ', evenA]
    simp [h,hv1]

theorem yes_test : ∃ (k : ℕ) (f : Equiv.Perm (Tuple (k+2))) (g : P),
      IsExtension f g ∧ g ∈ recursiveClosure unitTranslationGenerators ∧ ZeroTestingBijection f := by
  let s : Equiv.Perm ℕ := Equiv.swap 0 5
  let g := R s M
  have s0 : s 0 = 5 := Equiv.swap_apply_left _ _
  have s5 : s 5 = 0 := Equiv.swap_apply_right _ _
  have sf (i : ℕ) (h0 : i ≠ 0) (h5 : i ≠ 5) : s i = i := Equiv.swap_apply_of_ne_of_ne h0 h5
  have sy : s.symm = s := rfl
  have hl : Loc 6 g := lR lM (by
    intro i hi
    by_cases e0 : i=0
    · rw [e0,s0]; decide
    · by_cases e5 : i=5
      · rw [e5,s5]; decide
      · rwa [sf i e0 e5])
  obtain ⟨f,hf⟩ := lext hl
  refine ⟨4,f,g,hf,?_,?_⟩
  · intro H hb hc hr
    let K : Rules H := ⟨hb,hc,hr⟩
    exact memR K (fswap 0 5) (mM K)
  · let t : ℤ → Tuple 6 := fun z => Matrix.vecCons z (Matrix.vecCons 0 (0 : Tuple 4))
    have ev (z : ℤ) (i : Fin 6) : f (t z) i = g (pad (t z)) i.val := by
      have e := hf (pad (t z)) i.val
      rw [dif_pos i.isLt] at e
      change g (pad (t z)) i.val = f (head (pad (t z))) i at e
      rw [hp] at e
      exact e.symm
    have h0 (z : ℤ) : f (t z) 0 = z := by
      rw [ev]; change R s M (pad (t z)) 0 = z
      rw [Ra, sy, s0, M5, ria, s5]
      rfl
    have h1 (z : ℤ) : f (t z) 1 = if z=0 then 1 else 0 := by
      rw [ev]; change R s M (pad (t z)) 1 = _
      rw [Ra, sy, sf 1 (by decide) (by decide), M1] <;>
        simp [s0, s5, sf 1 (by decide) (by decide), sf 3 (by decide) (by decide), sf 4 (by decide) (by decide), t]
    refine ⟨fun z j => f (t z) j.succ.succ, fun z => ?_⟩
    change f (t z) = _
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simpa using h0 z
    · simpa using h1 z
    · rfl

def B (n : ℕ) (g : P) : Prop :=
  (∀ x i, n ≤ i → g x i = x i) ∧
  (∀ x i, i < n → ∃ j < n, g x i = x j ∨ g x i = -x j)

theorem b1 (n : ℕ) : B n 1 := ⟨fun _ _ _ => rfl, fun _ i hi => ⟨i,hi,Or.inl rfl⟩⟩

theorem bmul {n : ℕ} {g h : P} (hg : B n g) (hh : B n h) : B n (g * h) := by
  refine ⟨fun x i hi => (hg.1 (h x) i hi).trans (hh.1 x i hi), ?_⟩
  intro x i hi
  obtain ⟨j,hj,e⟩ := hg.2 (h x) i hi
  obtain ⟨k,hk,d⟩ := hh.2 x j hj
  refine ⟨k,hk,?_⟩
  rcases e with e | e <;> rcases d with d | d <;> simp [e,d]

theorem bm {n m : ℕ} {g : P} (h : B n g) (hm : n ≤ m) : B m g := by
  refine ⟨fun x i hi => h.1 x i (hm.trans hi), ?_⟩
  intro x i hi
  by_cases hn : i < n
  · obtain ⟨j,hj,he⟩ := h.2 x i hn
    exact ⟨j,hj.trans_le hm,he⟩
  · exact ⟨i,hi,Or.inl (h.1 x i (by omega))⟩

theorem bp {n : ℕ} {g : P} (h : B n g) (k : ℕ) : B n (g ^ k) := by
  induction k with
  | zero => simpa using b1 n
  | succ k ih => rw [pow_succ]; exact bmul ih h

theorem point_pow {g : P} {d : ℕ} {x : Registers} (h : (g ^ d) x = x) (k : ℕ) : (g ^ (d*k)) x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, ma, h, ih]

theorem period {n : ℕ} {g : P} (h : B n g) : ∃ d : ℕ, 0 < d ∧ g ^ d = 1 := by
  classical
  let T := Fin n → Fin n × Bool
  let N := Fintype.card T
  refine ⟨N.factorial, Nat.factorial_pos _, ?_⟩
  ext x i
  suffices ∃ d : ℕ, 0 < d ∧ d ≤ N ∧ (g ^ d) x = x by
    obtain ⟨d,hd,hdn,he⟩ := this
    obtain ⟨k,hk⟩ := Nat.dvd_factorial hd hdn
    rw [hk, point_pow he k, oa]
  have hcode (k : ℕ) (j : Fin n) : ∃ t : Fin n × Bool,
      (g ^ k) x j.val = if t.2 then -(x t.1.val) else x t.1.val := by
    obtain ⟨l,hl,e | e⟩ := (bp h k).2 x j j.isLt
    · exact ⟨(⟨l,hl⟩,false),e⟩
    · exact ⟨(⟨l,hl⟩,true),e⟩
  choose c hc using hcode
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N+1) => (c k.val : T)) (by change N < Fintype.card (Fin (N+1)); rw [Fintype.card_fin]; omega)
  have eq : (g ^ a.val) x = (g ^ b.val) x := by
    ext j
    by_cases hj : j < n
    · rw [hc a.val ⟨j,hj⟩, hc b.val ⟨j,hj⟩, congrFun he ⟨j,hj⟩]
    · rw [(bp h a.val).1 x j (by omega), (bp h b.val).1 x j (by omega)]
  have step {s t : Fin (N+1)} (hst : s < t) (e : (g ^ s.val) x = (g ^ t.val) x) :
      ∃ d : ℕ, 0 < d ∧ d ≤ N ∧ (g ^ d) x = x := by
    have hv : s.val < t.val := hst
    refine ⟨t.val - s.val, by omega, by omega, (g ^ s.val).injective ?_⟩
    rw [← ma, ← pow_add, show s.val + (t.val - s.val) = t.val by omega]
    exact e.symm
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact step hlt eq
  · exact step hgt eq.symm

theorem inv_nat {g : P} {d : ℕ} (hd : 0 < d) (h : g ^ d = 1) : g⁻¹ = g ^ (d-1) := by
  have e : g ^ (d-1) * g = 1 := by rw [← pow_succ, show d-1+1=d by omega, h]
  calc g⁻¹ = (g ^ (d-1) * g) * g⁻¹ := by rw [e, one_mul]
       _ = g ^ (d-1) := by simp [mul_assoc]

theorem intpow_mod {g : P} {d : ℕ} (h : g ^ d = 1) (e : ℤ) : g ^ e = g ^ (e % (d : ℤ)) := by
  conv_lhs => rw [← Int.emod_add_mul_ediv e (d : ℤ)]
  rw [zpow_add, zpow_mul, zpow_natCast, h, one_zpow, mul_one]

theorem bzp {n : ℕ} {g : P} (h : B n g) (e : ℤ) : B n (g ^ e) := by
  obtain ⟨d,hd,hp⟩ := period h
  rw [intpow_mod hp]
  have nn := Int.emod_nonneg e (by omega : (d : ℤ) ≠ 0)
  rw [← Int.toNat_of_nonneg nn, zpow_natCast]
  exact bp h _

def Rel (m : ℤ) (x y : Registers) : Prop := ∀ i, m ∣ y i - x i
def UC (g : P) : Prop := ∀ m : ℤ, 0 < m → ∃ M : ℤ, 0 < M ∧ ∀ x y, Rel M x y → Rel m (g x) (g y)

theorem refineRel {m M : ℤ} {x y : Registers} (h : m ∣ M) (hx : Rel M x y) : Rel m x y :=
  fun i => h.trans (hx i)
theorem u1 : UC 1 := fun m hm => ⟨m,hm,fun _ _ h => h⟩
theorem umul {g h : P} (hg : UC g) (hh : UC h) : UC (g*h) := by
  intro m hm
  obtain ⟨a,ha,hg⟩ := hg m hm
  obtain ⟨b,hb,hh⟩ := hh a ha
  exact ⟨b,hb,fun x y hxy => hg _ _ (hh x y hxy)⟩

theorem up {g : P} (h : UC g) (k : ℕ) : UC (g ^ k) := by
  induction k with
  | zero => simpa using u1
  | succ k ih => rw [pow_succ]; exact umul ih h

theorem up_all {g : P} (h : UC g) (m : ℤ) (hm : 0 < m) (d : ℕ) :
    ∃ M : ℤ, 0 < M ∧ ∀ x y, Rel M x y → ∀ k : ℕ, k < d → Rel m ((g ^ k) x) ((g ^ k) y) := by
  induction d with
  | zero => exact ⟨m,hm,fun _ _ _ k hk => by omega⟩
  | succ d ih =>
    obtain ⟨a,ha,hA⟩ := ih
    obtain ⟨b,hb,hB⟩ := up h d m hm
    refine ⟨a*b,mul_pos ha hb,fun x y he k hk => ?_⟩
    by_cases e : k=d
    · subst k
      exact hB _ _ (refineRel (dvd_mul_left b a) he)
    · exact hA _ _ (refineRel (dvd_mul_right a b) he) k (by omega)

def G : Subgroup P where
  carrier := {g | (∃ n, B n g) ∧ UC g}
  one_mem' := ⟨⟨0,b1 0⟩,u1⟩
  mul_mem' := by
    rintro g h ⟨⟨n,hg⟩,ug⟩ ⟨⟨m,hh⟩,uh⟩
    exact ⟨⟨max n m,bmul (bm hg (le_max_left ..)) (bm hh (le_max_right ..))⟩,umul ug uh⟩
  inv_mem' := by
    rintro g ⟨⟨n,hg⟩,ug⟩
    obtain ⟨d,hd,hp⟩ := period hg
    rw [Set.mem_ofPred_eq, inv_nat hd hp]
    exact ⟨⟨n,bp hg _⟩,up ug _⟩

theorem Gctrl {n : ℕ} {u v : P} (hu : u ∈ G) (hv : ∀ x, v x = (u ^ (x n)) x) : v ∈ G := by
  rcases hu with ⟨⟨N,hB⟩,hU⟩
  refine ⟨⟨N,⟨fun x i hi => by rw [hv]; exact (bzp hB _).1 x i hi,
    fun x i hi => by rw [hv]; exact (bzp hB _).2 x i hi⟩⟩, ?_⟩
  intro m hm
  obtain ⟨d,hd,hP⟩ := period hB
  obtain ⟨M,hM,hA⟩ := up_all hU m hm d
  refine ⟨M*d,mul_pos hM (by omega),fun x y he => ?_⟩
  have hdiv : (d : ℤ) ∣ y n - x n := refineRel (dvd_mul_left (d : ℤ) M) he n
  have hmod : x n % (d : ℤ) = y n % (d : ℤ) := Int.modEq_iff_dvd.mpr hdiv
  have hn := Int.emod_nonneg (y n) (by omega : (d : ℤ) ≠ 0)
  have hl := Int.emod_lt_of_pos (y n) (by omega : 0 < (d : ℤ))
  rw [hv x, hv y, intpow_mod hP (x n), intpow_mod hP (y n), hmod, ← Int.toNat_of_nonneg hn, zpow_natCast]
  exact hA x y (refineRel (dvd_mul_right M (d : ℤ)) he) _ (by omega)

theorem grel {s : Equiv.Perm ℕ} {r g : P} (hs : ∃ m, ∀ i, m ≤ i → s i = i)
    (hr : ∀ x i, r x (s i) = x i) (hg : g ∈ G) : r*g*r⁻¹ ∈ G := by
  obtain ⟨⟨n,hb⟩,hu⟩ := hg
  obtain ⟨m,hs⟩ := hs
  have f (x : Registers) (i : ℕ) : (r⁻¹ : P) x i = x (s i) := by rw [← hr ((r⁻¹ : P) x) i, ai]
  have eval (x : Registers) (i : ℕ) : (r*g*r⁻¹) x (s i) = g ((r⁻¹ : P) x) i := by simp [hr]
  refine ⟨⟨max n m, ?_, ?_⟩, ?_⟩
  · intro x i hi
    have e := hs i (by omega)
    have h := eval x i
    rw [e, hb.1 _ _ (by omega), f, e] at h
    exact h
  · intro x i hi
    have hsm (j : ℕ) (hj : j < max n m) : s j < max n m := by
      by_contra! h
      have e := hs (s j) (by omega)
      have ee := s.injective e
      omega
    have ev := eval x (s.symm i)
    rw [s.apply_symm_apply] at ev
    by_cases hn : s.symm i < n
    · obtain ⟨j,hj,h⟩ := hb.2 ((r⁻¹ : P) x) _ hn
      exact ⟨s j,hsm j (by omega), by simpa only [ev,f] using h⟩
    · exact ⟨i,hi,Or.inl (by rw [ev, hb.1 _ _ (by omega), f, s.apply_symm_apply])⟩
  · intro a ha
    obtain ⟨b,hb,he⟩ := hu a ha
    refine ⟨b,hb,fun x y hxy i => ?_⟩
    obtain ⟨j,rfl⟩ := s.surjective i
    simp only [eval]
    exact he _ _ (fun k => by simp only [f]; exact hxy (s k)) j

theorem norm_one {n : ℕ} (v : Tuple n) (h : squaredNorm v = 1) :
    ∃ j : Fin n, v = Pi.single j 1 ∨ v = Pi.single j (-1) := by
  classical
  have he : ∃ j, v j ≠ 0 := by
    by_contra! hn
    simp [squaredNorm, hn] at h
  obtain ⟨j,hj⟩ := he
  have split := Finset.sum_erase_add (s := Finset.univ) (f := fun k => v k ^ 2) (Finset.mem_univ j)
  change (∑ k ∈ Finset.univ.erase j, v k ^ 2) + v j ^ 2 = squaredNorm v at split
  rw [h] at split
  have nonneg : 0 ≤ ∑ k ∈ Finset.univ.erase j, v k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg (v k)
  have eq : v j = 1 ∨ v j = -1 := by
    have hl : (v j)^2 ≤ 1 := by linarith
    have hlow : -1 ≤ v j := by
      by_contra! hn
      nlinarith [mul_nonneg (show 0 ≤ -v j - 2 by omega) (show 0 ≤ -v j + 2 by omega)]
    have hhigh : v j ≤ 1 := by
      by_contra! hn
      nlinarith [mul_nonneg (show 0 ≤ v j - 2 by omega) (show 0 ≤ v j + 2 by omega)]
    omega
  have v2 : v j ^ 2 = 1 := by rcases eq with ee | ee <;> rw [ee] <;> decide
  have ez : ∑ k ∈ Finset.univ.erase j, v k ^ 2 = 0 := by linarith
  have hk (k : Fin n) (hne : k ≠ j) : v k = 0 := by
    have hm : k ∈ Finset.univ.erase j := by simp [hne]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ.erase j) (f := fun k => v k ^ 2)
      (fun k _ => sq_nonneg (v k))).mp ez k hm
    simpa using hz
  refine ⟨j, ?_⟩
  rcases eq with ee | ee
  · left
    funext k
    by_cases hkj : k = j
    · subst k; simp [ee]
    · simp [hkj, hk k hkj]
  · right
    funext k
    by_cases hkj : k = j
    · subst k; simp [ee]
    · simp [hkj, hk k hkj]

theorem norm_add_single {n : ℕ} (v : Tuple n) (j : Fin n) (c : ℤ) :
    squaredNorm (v + Pi.single j c) = squaredNorm v + 2 * v j * c + c ^ 2 := by
  let w : Tuple n := v + Pi.single j c
  change squaredNorm w = _
  have e (x : Tuple n) : squaredNorm x = (∑ k ∈ Finset.univ.erase j, x k ^ 2) + x j ^ 2 :=
    (Finset.sum_erase_add (s := Finset.univ) (f := fun k => (x k)^2) (Finset.mem_univ j)).symm
  rw [e w, e v]
  have eq : (∑ k ∈ Finset.univ.erase j, (w k)^2) = ∑ k ∈ Finset.univ.erase j, (v k)^2 := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [w, (Finset.mem_erase.mp hk).1]
  rw [eq]
  simp only [w, Pi.add_apply, Pi.single_eq_same]
  ring

theorem ortho_coord {n : ℕ} (f : Tuple n ≃ₗ[ℤ] Tuple n)
    (hf : ∀ x, squaredNorm (f x) = squaredNorm x) (i : Fin n) :
    ∃ j : Fin n, (∀ x, f x i = x j) ∨ (∀ x, f x i = -x j) := by
  classical
  have h0 : squaredNorm (Pi.single i (1 : ℤ)) = 1 := by
    unfold squaredNorm
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hne
      simp [hne]
    · simp
  have ff := hf (f.symm (Pi.single i 1))
  rw [f.apply_symm_apply, h0] at ff
  obtain ⟨j,hj⟩ := norm_one _ ff.symm
  have enlarge (x : Tuple n) :
      squaredNorm (f x + Pi.single i 1) = squaredNorm (x + f.symm (Pi.single i 1)) := by
    rw [← hf (x + f.symm (Pi.single i 1)), map_add, f.apply_symm_apply]
  refine ⟨j, ?_⟩
  rcases hj with hj | hj
  · left
    intro x
    have h := enlarge x
    rw [hj, norm_add_single, norm_add_single, hf] at h
    linarith
  · right
    intro x
    have h := enlarge x
    rw [hj, norm_add_single, norm_add_single, hf] at h
    linarith

theorem ggen (n : ℕ) : orthogonalGenerators n ⊆ (G : Set P) := by
  rintro g ⟨f,he,hn⟩
  have fix (x : Registers) (i : ℕ) (hi : n ≤ i) : g x i = x i := by simpa [show ¬ i < n by omega] using he x i
  have coord (i : ℕ) (hi : i < n) : ∃ j < n,
      (∀ x : Registers, g x i = x j) ∨ (∀ x : Registers, g x i = -x j) := by
    obtain ⟨j,hj⟩ := ortho_coord f hn ⟨i,hi⟩
    refine ⟨j,j.isLt,?_⟩
    rcases hj with hj | hj
    · exact Or.inl (fun x => by simpa [hi, hj] using he x i)
    · exact Or.inr (fun x => by simpa [hi, hj] using he x i)
  refine ⟨⟨n,fix,?_⟩,?_⟩
  · intro x i hi
    obtain ⟨j,hj,e | e⟩ := coord i hi
    · exact ⟨j,hj,Or.inl (e x)⟩
    · exact ⟨j,hj,Or.inr (e x)⟩
  · intro m hm
    refine ⟨m,hm,fun x y hxy i => ?_⟩
    by_cases hi : i < n
    · obtain ⟨j,_,e | e⟩ := coord i hi
      · simpa only [e] using hxy j
      · simp only [e]
        rw [show -y j - -x j = -(y j - x j) by ring]
        exact dvd_neg.mpr (hxy j)
    · simpa only [fix _ _ (by omega : n ≤ i)] using hxy i

theorem no_test {k : ℕ} {f : Equiv.Perm (Tuple (k+3))} {g : P} (he : IsExtension f g)
    (hc : UC g) (ht : ZeroTestingIsometry f) : False := by
  obtain ⟨_,a,w,hw⟩ := ht
  obtain ⟨M,hM,hcont⟩ := hc 2 (by omega)
  let t : ℤ → Tuple (k+3) := fun z => Matrix.vecCons z (Matrix.vecCons 1 (Matrix.vecCons 0 a))
  have hx : Rel M (pad (t 0)) (pad (t M)) := by
    intro i
    simp only [pa]
    by_cases hi : i < k+3
    · simp only [dif_pos hi]
      generalize hj : (⟨i,hi⟩ : Fin (k+3)) = j
      refine Fin.cases ?_ (fun l => ?_) j
      · change M ∣ M - 0
        simp
      · simp [t]
    · simp [hi]
  have e := hcont _ _ hx 1
  have hh (z : ℤ) : g (pad (t z)) 1 = f (t z) ⟨1,by omega⟩ := by
    have h := he (pad (t z)) 1
    rw [dif_pos (show 1 < k+3 by omega)] at h
    change g (pad (t z)) 1 = f (head (pad (t z))) _ at h
    rwa [hp] at h
  rw [hh, hh] at e
  change (2:ℤ) ∣ f (Matrix.vecCons M _) _ - f (Matrix.vecCons 0 _) _ at e
  rw [hw M, hw 0, if_neg (by omega), if_pos rfl] at e
  change (2 : ℤ) ∣ (0:ℤ) - 1 at e
  omega

theorem no_all (k : ℕ) : ¬ ∃ (f : Equiv.Perm (Tuple (k + 3))) (g : P),
      IsExtension f g ∧ g ∈ recursiveClosure (orthogonalGenerators (k + 2)) ∧ ZeroTestingIsometry f := by
  rintro ⟨f,g,he,hc,ht⟩
  have hg : g ∈ G := hc G (ggen _) (fun _ _ _ _ _ hu hv => Gctrl hu hv) (fun _ _ _ hs hr hu => grel hs hr hu)
  exact no_test he hg.2 ht

end OMA370

theorem OMA.solution : type_of% @OMA.S_mo_370703.main := by
  exact ⟨OMA370.yes_test, OMA370.no_all⟩