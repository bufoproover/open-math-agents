import OMAStatements.S_oeis_a373650
import Mathlib

open OMA.S_oeis_a373650
namespace Counts
open SemidirectProduct
lemma countModels {n m : ℕ} (T : Fin m → Type) [∀ i, Group (T i)] [∀ i, Finite (T i)]
    (sz : ∀ i, Nat.card (T i) = n)
    (complete : ∀ (G : Type) [Group G], Nat.card G = n → ∃ i, Nonempty (G ≃* T i))
    (distinct : ∀ i j, Nonempty (T i ≃* T j) → i = j) : numGroups n = m := by
  classical
  let e (i : Fin m) : Fin n ≃ T i := Classical.choice (Finite.card_eq.mp ((Nat.card_fin n).trans (sz i).symm))
  let g (i : Fin m) : Group (Fin n) := (e i).group
  let f (i : Fin m) : Quotient (groupIsoSetoid n) := Quotient.mk _ (g i)
  have E (i : Fin m) : @MulEquiv (Fin n) (T i) (g i).toMul _ := (e i).mulEquiv
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      obtain ⟨s⟩ := Quotient.exact h
      apply distinct i j
      exact ⟨@MulEquiv.trans _ _ _ _ (g j).toMul _ (@MulEquiv.trans _ _ _ _ (g i).toMul (g j).toMul (@MulEquiv.symm _ _ (g i).toMul _ (E i)) s) (E j)⟩
    · intro x
      induction x using Quotient.inductionOn with
      | _ t =>
        obtain ⟨i, ⟨s⟩⟩ := @complete (Fin n) t (Nat.card_fin n)
        exact ⟨i, Quotient.sound ⟨@MulEquiv.trans _ _ _ (g i).toMul _ t.toMul (E i) (@MulEquiv.symm _ _ t.toMul _ s)⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (Nat.card_fin m)

abbrev C (p : ℕ) := Multiplicative (ZMod p)
abbrev V (p : ℕ) := Multiplicative (ZMod p × ZMod p)
lemma prime_model {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (h : Nat.card G = p) : Nonempty (G ≃* C p) := by
  have c := zmodCyclicMulEquiv (isCyclic_of_prime_card h)
  rw [h] at c
  exact ⟨c.symm⟩
lemma c73 : numGroups 73 = 1 := by
  have : Fact (Nat.Prime 73) := ⟨by decide⟩
  apply countModels (fun _ => C 73)
  · intro i; exact Nat.card_fin 73
  · intro G _ h; exact ⟨0, prime_model h⟩
  · intro i j _; exact Subsingleton.elim _ _

lemma splitG {G : Type} [Group G] {n m : ℕ} (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hn : p ^ ((n*m).factorization p) = n) (hm : q ^ ((n*m).factorization q) = m)
    (hl : m < p) (hc : n.Coprime m) (h : Nat.card G = n*m) :
    ∃ N K : Subgroup G, Nat.card N = n ∧ Nat.card K = m ∧ ∃ φ : K →* MulAut N, Nonempty (G ≃* N ⋊[φ] K) := by
  have hn' : 0 < n := hn ▸ pow_pos (Fact.out : p.Prime).pos _
  have hm' : 0 < m := hm ▸ pow_pos (Fact.out : q.Prime).pos _
  have : Finite G := Nat.finite_of_card_ne_zero (h ▸ (Nat.mul_pos hn' hm').ne')
  let P : Sylow p G := default
  let Q : Sylow q G := default
  have hP : Nat.card P = n := by rw [P.card_eq_multiplicity, h, hn]
  have hQ : Nat.card Q = m := by rw [Q.card_eq_multiplicity, h, hm]
  have hi := P.toSubgroup.index_mul_card
  rw [hP, h, Nat.mul_comm n m] at hi
  have hj : P.toSubgroup.index = m := Nat.eq_of_mul_eq_mul_right hn' hi
  have hd := P.card_dvd_index
  rw [hj] at hd
  have hle := Nat.le_of_dvd hm' hd
  have hmod := card_sylow_modEq_one p G
  rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_le_of_lt hle hl), Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at hmod
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hmod).1
  have : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hcompl : P.toSubgroup.IsComplement' Q.toSubgroup := Subgroup.isComplement'_of_coprime (by rw [hP,hQ,h]) (by rwa [hP,hQ])
  exact ⟨_, _, hP, hQ, _, ⟨(mulEquivSubgroup hcompl).symm⟩⟩

lemma square_model {G : Type} [Group G] {p : ℕ} [hp : Fact p.Prime] (h : Nat.card G = p^2) : Nonempty (G ≃* C (p^2)) ∨ Nonempty (G ≃* V p) := by
  by_cases hc : IsCyclic G
  · have e := zmodCyclicMulEquiv hc
    rw [h] at e
    exact Or.inl ⟨e.symm⟩
  right
  have : Finite G := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero 2 hp.out.ne_zero)
  letI : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq h
  letI : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule fun x => by
    change Additive.ofMul (x.toMul ^ p) = Additive.ofMul 1
    congr 1
    apply orderOf_dvd_iff_pow_eq_one.mp
    have hd := orderOf_dvd_natCard x.toMul
    rw [h] at hd
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp.out).mp hd
    interval_cases k
    · simp [he]
    · simp [he]
    · exact (hc (isCyclic_of_orderOf_eq_card x.toMul (he.trans h.symm))).elim
  have : Finite (Additive G) := inferInstanceAs (Finite G)
  have hf : Module.Finite (ZMod p) (Additive G) := Module.Finite.of_finite
  have hfr := Module.Free.of_divisionRing (ZMod p) (Additive G)
  have hr := @Module.natCard_eq_pow_finrank (ZMod p) (Additive G) _ _ _ hf
  rw [Nat.card_zmod, show Nat.card (Additive G) = p^2 from h] at hr
  have hb := @Module.finBasisOfFinrankEq (ZMod p) (Additive G) _ _ _ hfr _ hf 2 ((Nat.pow_right_injective hp.out.two_le hr).symm)
  exact ⟨AddEquiv.toMultiplicativeRight ((hb.equivFun.trans (LinearEquiv.finTwoArrow (ZMod p) (ZMod p))).toAddEquiv)⟩

abbrev cg (p : ℕ) : C p := Multiplicative.ofAdd 1
lemma cpow {p : ℕ} [NeZero p] (x : C p) : (cg p)^x.toAdd.val = x := by
  apply Multiplicative.toAdd.injective
  simp [cg, toAdd_pow, nsmul_eq_mul]
lemma cperiod (p : ℕ) : cg p ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  simp [cg, toAdd_pow, nsmul_eq_mul]
abbrev vg (p : ℕ) : V p := Multiplicative.ofAdd (1,0)
abbrev wg (p : ℕ) : V p := Multiplicative.ofAdd (0,1)
lemma vpow {p : ℕ} [NeZero p] (x : V p) : vg p ^ x.toAdd.1.val * wg p ^ x.toAdd.2.val = x := by
  apply Multiplicative.toAdd.injective
  simp [vg, wg, toAdd_pow, nsmul_eq_mul]

variable {H N : Type} [Group H] [Group N]
lemma iterform {e : MulAut N} {f : N → N} (hf : ∀ x, e x = f x) (n : ℕ) (x : N) : (e^n) x = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, Function.iterate_succ_apply]; exact (ih (e x)).trans (congrArg _ (hf x))
lemma Cform {p : ℕ} [NeZero p] (φ : C p →* MulAut N) {f : N → N} (hf : ∀ x, φ (cg p) x = f x) :
    (∀ h : C p, ∀ x, φ h x = f^[h.toAdd.val] x) ∧ (∀ x, f^[p] x = x) := by
  constructor
  · intro h x
    calc φ h x = φ (cg p ^ h.toAdd.val) x := by rw [cpow]
         _ = _ := by rw [map_pow, iterform hf]
  · intro x; rw [← iterform hf, ← map_pow, cperiod, map_one]; rfl

abbrev cc {p : ℕ} (a : ZMod p) (x : C p) : C p := Multiplicative.ofAdd (x.toAdd * a)
lemma Cauto {p : ℕ} [NeZero p] (e : MulAut (C p)) : ∃ a, ∀ x, e x = cc a x := by
  refine ⟨(e (cg p)).toAdd, fun x => ?_⟩
  calc e x = e (cg p ^ x.toAdd.val) := by rw [cpow]
       _ = _ := by rw [map_pow]; apply Multiplicative.toAdd.injective; simp [cc, toAdd_pow, nsmul_eq_mul]
abbrev vv {p : ℕ} (a b : V p) (x : V p) : V p := Multiplicative.ofAdd (x.toAdd.1 * a.toAdd.1 + x.toAdd.2 * b.toAdd.1, x.toAdd.1 * a.toAdd.2 + x.toAdd.2 * b.toAdd.2)
lemma Vauto {p : ℕ} [NeZero p] (e : MulAut (V p)) : ∃ a b, ∀ x, e x = vv a b x := by
  refine ⟨e (vg p), e (wg p), fun x => ?_⟩
  calc e x = e (vg p ^ x.toAdd.1.val * wg p ^ x.toAdd.2.val) := by rw [vpow]
       _ = _ := by rw [map_mul, map_pow, map_pow]; apply Multiplicative.toAdd.injective; simp [vv, toAdd_pow, Prod.ext_iff, nsmul_eq_mul]
lemma vhom {p : ℕ} (a b : V p) : ∀ x y, vv a b (x*y) = vv a b x * vv a b y := by
  intro x y
  apply Multiplicative.toAdd.injective
  ext <;> simp [vv, add_mul] <;> ring
lemma vE {p : ℕ} [NeZero p] {a b : V p} (hi : Function.Injective (vv a b)) : ∃ e : MulAut (V p), ∀ x, e x = vv a b x := by
  let f := MonoidHom.mk' (vv a b) (vhom a b)
  exact ⟨MulEquiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩, fun _ => rfl⟩
lemma transport {G H' N' : Type} [Group G] [Group H'] [Group N'] {φ : H →* MulAut N} (e : G ≃* N ⋊[φ] H) (a : N ≃* N') (b : H ≃* H') : ∃ ψ : H' →* MulAut N', Nonempty (G ≃* N' ⋊[ψ] H') := by
  exact ⟨_, ⟨e.trans (SemidirectProduct.congr' a b)⟩⟩

def mkAct (f : H → N → N) (h1 : ∀ x, f 1 x = x) (hm : ∀ a b x, f (a*b) x = f a (f b x)) (hd : ∀ a x y, f a (x*y) = f a x * f a y) : H →* MulAut N where
  toFun a := { toFun := f a, invFun := f a⁻¹, map_mul' := hd a, left_inv := fun x => by rw [← hm, inv_mul_cancel, h1], right_inv := fun x => by rw [← hm, mul_inv_cancel, h1] }
  map_one' := MulEquiv.ext h1
  map_mul' a b := MulEquiv.ext (hm a b)

abbrev f74 (b : Bool) (h : C 2) (x : C 37) : C 37 := if b && h.toAdd.val == 1 then x⁻¹ else x
def a74 (b : Bool) : C 2 →* MulAut (C 37) := mkAct (f74 b) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
def s75 (x : V 5) : V 5 := Multiplicative.ofAdd (-x.toAdd.2, x.toAdd.1 - x.toAdd.2)
abbrev f75 (b : Bool) (h : C 3) (x : V 5) : V 5 := if b then s75^[h.toAdd.val] x else x
def a75 (b : Bool) : C 3 →* MulAut (V 5) := mkAct (f75 b) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
abbrev f76c (b : Bool) (h : C 4) (x : C 19) : C 19 := if b && h.toAdd.val % 2 == 1 then x⁻¹ else x
def a76c (b : Bool) : C 4 →* MulAut (C 19) := mkAct (f76c b) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
abbrev f76v (b : Bool) (h : V 2) (x : C 19) : C 19 := if b && h.toAdd.1.val == 1 then x⁻¹ else x
def a76v (b : Bool) : V 2 →* MulAut (C 19) := mkAct (f76v b) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)

lemma test74 : ∀ a : ZMod 37, (cc a)^[2] (cg 37) = cg 37 → ∃ b : Bool, ∀ h x, (cc a)^[h.toAdd.val] x = f74 b h x := by decide
lemma test75c : ∀ a : ZMod 25, (cc a)^[3] (cg 25) = cg 25 → ∀ (h : C 3) x, (cc a)^[h.toAdd.val] x = x := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma test75v : ∀ a b : V 5, (vv a b)^[3] (vg 5) = vg 5 → (vv a b)^[3] (wg 5) = wg 5 →
    (∀ (h : C 3) x, (vv a b)^[h.toAdd.val] x = f75 false h x) ∨
    (Function.Injective (vv (vg 5) a) ∧ ∀ (h : C 3) x, (vv a b)^[h.toAdd.val] (vv (vg 5) a x) = vv (vg 5) a (f75 true h x)) := by decide
lemma test76c : ∀ a : ZMod 19, (cc a)^[4] (cg 19) = cg 19 → ∃ b : Bool, ∀ h x, (cc a)^[h.toAdd.val] x = f76c b h x := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma test76v : ∀ a b : ZMod 19, (cc a)^[2] (cg 19) = cg 19 → (cc b)^[2] (cg 19) = cg 19 → ∃ (k : Bool) (s t : V 2), Function.Injective (vv s t) ∧ ∀ (h : V 2) x, (cc a)^[h.toAdd.1.val] ((cc b)^[h.toAdd.2.val] x) = f76v k (vv s t h) x := by decide

structure Model where
  T : Type
  grp : Group T
  ft : Fintype T
  de : DecidableEq T
instance (M : Model) : Group M.T := M.grp
instance (M : Model) : Fintype M.T := M.ft
instance (M : Model) : DecidableEq M.T := M.de
instance {φ : H →* MulAut N} [Fintype N] [Fintype H] : Fintype (N ⋊[φ] H) := Fintype.ofEquiv (N × H) equivProd.symm

def mdl (T : Type) [g : Group T] [ft : Fintype T] [d : DecidableEq T] : Model := ⟨T,g,ft,d⟩
def M74 : Fin 2 → Model := ![mdl (C 37 ⋊[a74 false] C 2), mdl (C 37 ⋊[a74 true] C 2)]
def M75 : Fin 3 → Model := ![mdl (C 25 ⋊[1] C 3), mdl (V 5 ⋊[a75 false] C 3), mdl (V 5 ⋊[a75 true] C 3)]
def M76 : Fin 4 → Model := ![mdl (C 19 ⋊[a76c false] C 4), mdl (C 19 ⋊[a76c true] C 4), mdl (C 19 ⋊[a76v false] V 2), mdl (C 19 ⋊[a76v true] V 2)]

def sig (n : ℕ) (M : Model) : Bool × Bool := (decide (∀ x y : M.T, x*y=y*x), decide (∀ x : M.T, x^n=1))
lemma sameSig (n : ℕ) {M L : Model} (e : M.T ≃* L.T) : sig n M = sig n L := by
  have hc {A B : Type} [Group A] [Group B] (u : A ≃* B) (h : ∀ x y : A, x*y=y*x) : ∀ x y : B, x*y=y*x := by
    intro x y; obtain ⟨a,rfl⟩ := u.surjective x; obtain ⟨b,rfl⟩ := u.surjective y; rw [← map_mul, h, map_mul]
  have hp {A B : Type} [Group A] [Group B] (u : A ≃* B) (h : ∀ x : A, x^n=1) : ∀ x : B, x^n=1 := by
    intro x; obtain ⟨a,rfl⟩ := u.surjective x; rw [← map_pow, h, map_one]
  exact Prod.ext (decide_eq_decide.mpr ⟨hc e,hc e.symm⟩) (decide_eq_decide.mpr ⟨hp e,hp e.symm⟩)

lemma countPack {n m : ℕ} (M : Fin m → Model) (d : ℕ) (sz : ∀ i, Fintype.card (M i).T = n) (sep : Function.Injective (fun i => sig d (M i))) (comp : ∀ (G : Type) [Group G], Nat.card G = n → ∃ i, Nonempty (G ≃* (M i).T)) : numGroups n = m :=
  countModels (fun i => (M i).T) (fun i => Nat.card_eq_fintype_card.trans (sz i)) comp (fun _ _ ⟨e⟩ => sep (sameSig d e))

lemma fs1 : 37 ^ (37 * 2).factorization 37 = 37 := by rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Nat.Prime.factorization_self (by decide), Nat.factorization_eq_zero_of_not_dvd (by decide)]; decide
lemma fs2 : 2 ^ (37 * 2).factorization 2 = 2 := by rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide), Nat.Prime.factorization_self (by decide)]; decide
lemma fs3 : 5 ^ (25 * 3).factorization 5 = 25 := by
  change 5 ^ (5 * 5 * 3).factorization 5 = 25
  rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,Nat.Prime.factorization_self (by decide),Nat.factorization_eq_zero_of_not_dvd (by decide)]
  decide
lemma fs4 : 3 ^ (25 * 3).factorization 3 = 3 := by rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide),Nat.Prime.factorization_self (by decide)]; decide
lemma fs5 : 19 ^ (19 * 4).factorization 19 = 19 := by rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Nat.Prime.factorization_self (by decide), Nat.factorization_eq_zero_of_not_dvd (by decide)]; decide
lemma fs6 : 2 ^ (19 * 4).factorization 2 = 4 := by
  change 2 ^ (19 * (2*2)).factorization 2 = 4
  rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide),Nat.Prime.factorization_self (by decide)]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma c74 : numGroups 74 = 2 := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  apply countPack M74 1 (by decide) (by decide)
  intro G _ h
  obtain ⟨N,K,hN,hK,φ,⟨e⟩⟩ := splitG 37 2 fs1 fs2 (by decide) (by decide) h
  obtain ⟨ψ,⟨u⟩⟩ := transport e (prime_model hN).some (prime_model hK).some
  obtain ⟨a,ha⟩ := Cauto (ψ (cg 2))
  obtain ⟨hf,hp⟩ := Cform ψ ha
  obtain ⟨b,hb⟩ := test74 a (hp _)
  have he : ψ = a74 b := MonoidHom.ext fun t => MulEquiv.ext fun x => (hf t x).trans (hb t x)
  subst ψ
  cases b
  · exact ⟨0,⟨u⟩⟩
  · exact ⟨1,⟨u⟩⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma c75 : numGroups 75 = 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply countPack M75 15 (by decide) (by decide)
  intro G _ h
  obtain ⟨N,K,hN,hK,φ,⟨e⟩⟩ := splitG 5 3 fs3 fs4 (by decide) (by decide) h
  rcases square_model (p := 5) hN with v | v
  · obtain ⟨ψ,⟨u⟩⟩ := transport e v.some (prime_model hK).some
    obtain ⟨a,ha⟩ := Cauto (ψ (cg 3))
    obtain ⟨hf,hp⟩ := Cform ψ ha
    have he : ψ = 1 := MonoidHom.ext fun t => MulEquiv.ext fun x => (hf t x).trans (test75c a (hp _) t x)
    subst ψ
    exact ⟨0,⟨u⟩⟩
  · obtain ⟨ψ,⟨u⟩⟩ := transport e v.some (prime_model hK).some
    obtain ⟨a,b,hab⟩ := Vauto (ψ (cg 3))
    obtain ⟨hf,hp⟩ := Cform ψ hab
    rcases test75v a b (hp _) (hp _) with ht | ⟨hi,ht⟩
    · have he : ψ = a75 false := MonoidHom.ext fun t => MulEquiv.ext fun x => (hf t x).trans (ht t x)
      subst ψ
      exact ⟨1,⟨u⟩⟩
    · obtain ⟨A,hA⟩ := vE hi
      have E : V 5 ⋊[a75 true] C 3 ≃* V 5 ⋊[ψ] C 3 := SemidirectProduct.congr A (MulEquiv.refl _) (fun t => MulEquiv.ext fun x => by
        change A (f75 true t x) = ψ t (A x)
        rw [hA,hA,hf,ht])
      exact ⟨2,⟨u.trans E.symm⟩⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma c76 : numGroups 76 = 4 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply countPack M76 38 (by decide) (by decide)
  intro G _ h
  obtain ⟨N,K,hN,hK,φ,⟨e⟩⟩ := splitG 19 2 fs5 fs6 (by decide) (by decide) h
  rcases square_model (p := 2) hK with v | v
  · obtain ⟨ψ,⟨u⟩⟩ := transport e (prime_model hN).some v.some
    obtain ⟨a,ha⟩ := Cauto (ψ (cg 4))
    obtain ⟨hf,hp⟩ := Cform ψ ha
    obtain ⟨b,hb⟩ := test76c a (hp _)
    have he : ψ = a76c b := MonoidHom.ext fun t => MulEquiv.ext fun x => (hf t x).trans (hb t x)
    subst ψ
    cases b
    · exact ⟨0,⟨u⟩⟩
    · exact ⟨1,⟨u⟩⟩
  · obtain ⟨ψ,⟨u⟩⟩ := transport e (prime_model hN).some v.some
    obtain ⟨a,ha⟩ := Cauto (ψ (vg 2))
    obtain ⟨b,hb⟩ := Cauto (ψ (wg 2))
    obtain ⟨k,s,t,hi,ht⟩ := test76v a b (by rw [← iterform ha, ← map_pow, show vg 2 ^ 2 = 1 by decide, map_one]; rfl) (by rw [← iterform hb, ← map_pow, show wg 2 ^ 2 = 1 by decide, map_one]; rfl)
    obtain ⟨A,hA⟩ := vE hi
    have E : C 19 ⋊[ψ] V 2 ≃* C 19 ⋊[a76v k] V 2 := SemidirectProduct.congr (MulEquiv.refl _) A (fun h => MulEquiv.ext fun x => by
      change ψ h x = f76v k (A h) x
      rw [hA, ← ht]
      calc ψ h x = ψ (vg 2 ^ h.toAdd.1.val * wg 2 ^ h.toAdd.2.val) x := by rw [vpow]
           _ = _ := by rw [map_mul,map_pow,map_pow]; change (ψ (vg 2) ^ _) ((ψ (wg 2) ^ _) x) = _; rw [iterform ha,iterform hb])
    cases k
    · exact ⟨2,⟨u.trans E⟩⟩
    · exact ⟨3,⟨u.trans E⟩⟩
end Counts

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373650.main) := by
  intro h
  exact h 72 37 ⟨Counts.c73, Counts.c74, Counts.c75, Counts.c76⟩ (by decide) (by decide) (by decide)
