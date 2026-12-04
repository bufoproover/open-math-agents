import OMAStatements.S_mo_289045

namespace OMA.S_mo_289045
open MulOpposite

lemma finiteAlg (k A : Type*) [Field k] [Finite k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] : Finite A := by
  let b := Module.finBasis k A
  exact Finite.of_injective _ (b.repr.toEquiv.trans Finsupp.equivFunOnFinite).injective

lemma atomBelow {A : Type*} [Ring A] [Finite A] (I : Ideal Aᵐᵒᵖ) (h : I ≠ ⊥) :
    ∃ J : Ideal Aᵐᵒᵖ, IsAtom J ∧ J ≤ I := by
  have : Finite Aᵐᵒᵖ := Finite.of_injective unop unop_injective
  have : Finite (Ideal Aᵐᵒᵖ) := Finite.of_injective _ SetLike.coe_injective
  exact (eq_bot_or_exists_atom_le I).resolve_left h

lemma memPrincipal {A : Type*} [Ring A] (x y : A) :
    op y ∈ Ideal.span {op x} ↔ ∃ a, y = x * a := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.unop, (congrArg unop ha).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨op a, rfl⟩

lemma principalNonzero {A : Type*} [Ring A] {x : A} (hx : x ≠ 0) :
    (Ideal.span {op x} : Ideal Aᵐᵒᵖ) ≠ ⊥ := by
  intro h
  have hxI : op x ∈ Ideal.span {op x} := Ideal.subset_span (by simp)
  exact hx (by simpa [h] using hxI)

lemma semisimpleFunctional (k B : Type*) [Field k] [Ring B] [Algebra k B]
    [FiniteDimensional k B] [IsSemisimpleRing B] :
    ∃ f : B →ₗ[k] k, ∀ x, (∀ y, f (x * y) = 0) → x = 0 := by
  classical
  obtain ⟨n, D, d, instD, instAlg, hD, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite k B
  let : ∀ i, DivisionRing (D i) := instD
  let : ∀ i, Algebra k (D i) := instAlg
  have hφ (i : Fin n) : ∃ φ : D i →ₗ[k] k, φ 1 ≠ 0 := by
    obtain ⟨f, hf, _⟩ := Submodule.exists_le_ker_of_notMem
      (p := (⊥ : Submodule k (D i))) (v := 1) (by simp)
    exact ⟨f, hf⟩
  choose φ hφ using hφ
  let l (i : Fin n) : B →ₗ[k] k := (φ i).comp ((Matrix.traceLinearMap _ k _).comp
    ((LinearMap.proj i).comp e.toLinearMap))
  refine ⟨∑ i, l i, fun x hx => ?_⟩
  apply e.injective
  rw [map_zero]
  ext i a b
  change e x i a b = 0
  by_contra h
  let Y : (j : Fin n) → Matrix (Fin (d j)) (Fin (d j)) (D j) :=
    Pi.single i (Matrix.single b a (e x i a b)⁻¹)
  have hz := hx (e.symm Y)
  simp only [LinearMap.sum_apply, l, LinearMap.comp_apply, Matrix.traceLinearMap_apply,
    LinearMap.proj_apply, AlgEquiv.toLinearMap_apply, map_mul, AlgEquiv.apply_symm_apply,
    Pi.mul_apply] at hz
  rw [Finset.sum_eq_single i] at hz
  · exact hφ i (by simpa [Y, Matrix.trace_mul_single, h] using hz)
  · intro j _ hji
    simp [Y, Pi.single_eq_of_ne hji]
  · simp

lemma frobeniusFunctional (k A : Type*) [Field k] [Ring A] [Algebra k A]
    [Finite A] [FiniteDimensional k A] (ht : topIsSocle k A) :
    ∃ f : A →ₗ[k] k, ∀ x, (∀ y, f (x * y) = 0) → x = 0 := by
  classical
  obtain ⟨e, he⟩ := ht
  have : IsArtinianRing A := isArtinian_of_finite
  obtain ⟨f, hf⟩ := semisimpleFunctional k (A ⧸ Ring.jacobson A)
  obtain ⟨g, hg⟩ := (f.comp e.symm.toLinearMap).exists_extend
  refine ⟨g, fun x hx => ?_⟩
  by_contra hne
  obtain ⟨J, hJ, hJI⟩ := atomBelow _ (principalNonzero hne)
  have hex : ∃ z : A, op z ∈ J ∧ z ≠ 0 := by
    by_contra! hn
    apply hJ.ne_bot
    apply le_antisymm _ bot_le
    intro z hz
    simpa using hn z.unop hz
  obtain ⟨z, hz, hzne⟩ := hex
  have hzS : z ∈ rightSocle k A :=
    (le_sSup (show J ∈ {I : Ideal Aᵐᵒᵖ | IsAtom I} from hJ)) hz
  obtain ⟨r, hr⟩ := (memPrincipal x z).mp (hJI hz)
  let w : rightSocle k A := ⟨z, hzS⟩
  let q := (Submodule.restrictScalars k (Ring.jacobson A)).mkQ
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  obtain ⟨t, ht⟩ := hq (e.symm w)
  have ht' : e (q t) = w := by rw [ht, e.apply_symm_apply]
  let qt : A ⧸ Ring.jacobson A := q t
  have hfz : ∀ a : A ⧸ Ring.jacobson A, f (qt * a) = 0 := by
    intro a
    obtain ⟨b, hbq⟩ := hq a
    have hb : (e (q (t * b)) : A) = z * b := by
      have hh : (e (q (t*b)) : A) = (e (q t) : A) * b := by
        simpa only [one_mul] using he 1 t b
      rw [hh, ht']
    have hb' : g (e (q (t * b)) : A) = f (q (t * b)) := by
      have hh := LinearMap.congr_fun hg (e (q (t * b)))
      change g (e (q (t * b)) : A) = f (e.symm (e (q (t * b)))) at hh
      simpa only [LinearEquiv.symm_apply_apply] using hh
    subst a
    change f (q (t*b)) = 0
    rw [← hb', hb, hr, mul_assoc]
    exact hx _
  have ht0 : q t = 0 := hf qt hfz
  have hw : w = 0 := by rw [← ht', ht0, map_zero]
  exact hzne (congrArg Subtype.val hw)

lemma finitePowers {A : Type*} [Monoid A] [Finite A] (x : A) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (x ^ n) := by
  have hn : ∃ i j : ℕ, i < j ∧ x ^ i = x ^ j := by
    have h := not_injective_infinite_finite (fun i : ℕ => x ^ i)
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,hij,hne⟩ := h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i,j,hlt,hij⟩
    · exact ⟨j,i,hgt,hij.symm⟩
  obtain ⟨i,j,hij,h⟩ := hn
  let d := j-i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hperiod (m : ℕ) (hm : i ≤ m) : x ^ (m+d) = x ^ m := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show i+r+d = j+r by dsimp [d]; omega, pow_add, pow_add, h]
  let n := d * (i+1)
  have hn : i ≤ n := by dsimp [n]; nlinarith
  have hrep (t : ℕ) : x ^ (n+d*t) = x ^ n := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, hperiod _ (by omega), ih]
  refine ⟨n, by dsimp [n]; positivity, ?_⟩
  change x ^ n * x ^ n = x ^ n
  rw [← pow_add]
  exact hrep (i+1)

lemma finiteUniformPowers {A : Type*} [Monoid A] [Finite A] :
    ∃ n : ℕ, 0 < n ∧ ∀ x : A, IsIdempotentElem (x ^ n) := by
  classical
  let := Fintype.ofFinite A
  have h : ∀ s : Finset A, ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, IsIdempotentElem (x ^ n) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by decide, by simp⟩
    | insert x s _ ih =>
      obtain ⟨n, hn, hs⟩ := ih
      obtain ⟨m, hm, hx⟩ := finitePowers x
      refine ⟨n*m, Nat.mul_pos hn hm, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [Nat.mul_comm, pow_mul]
        exact hx.pow n
      · rw [pow_mul]
        exact (hs y hy).pow m
  simpa using h Finset.univ

lemma powersMove {A : Type*} [Monoid A] {v : A}
    (h : ∀ a, ∃ b, a*v = v*b) (n : ℕ) (a : A) : ∃ b, a*v^n = v^n*b := by
  induction n generalizing a with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := h a
    obtain ⟨c,hc⟩ := ih b
    exact ⟨c, by rw [pow_succ', ← mul_assoc, hb, mul_assoc, hc, ← mul_assoc]⟩

lemma normalIdempotentPow {A : Type*} [Monoid A] {v : A}
    (h : (∀ a, ∃ b, a*v = v*b) ∧ (∀ a, ∃ b, v*a = b*v))
    {n : ℕ} (he : IsIdempotentElem (v^n)) : ∀ a, Commute (v^n) a := by
  intro a
  obtain ⟨b, hb⟩ := powersMove h.1 n a
  have hop : ∀ a : Aᵐᵒᵖ, ∃ b : Aᵐᵒᵖ, a * op v = op v * b := by
    intro c
    obtain ⟨d, hd⟩ := h.2 c.unop
    exact ⟨op d, congrArg op hd⟩
  obtain ⟨c, hc⟩ := powersMove hop n (op a)
  have hc' : v^n*a = c.unop*v^n := by
    simpa using congrArg unop hc
  have he' : v^n * v^n = v^n := he
  change v^n * a = a * v^n
  calc
    v^n * a = (v^n * a) * v^n := by rw [hc', mul_assoc, he']
    _ = a * v^n := by rw [mul_assoc, hb, ← mul_assoc, he']

lemma normalMulNilpotent {A : Type*} [Ring A] {v : A}
    (h : ∀ a, ∃ b, a*v = v*b) {n : ℕ} (hv : v^n = 0) (a : A) :
    (v*a)^n = 0 := by
  have hh : ∀ m : ℕ, ∃ b, (v*a)^m = v^m * b := by
    intro m
    induction m with
    | zero => exact ⟨1, by simp⟩
    | succ m ih =>
      obtain ⟨b,hb⟩ := ih
      obtain ⟨c,hc⟩ := h b
      refine ⟨c*a, ?_⟩
      rw [pow_succ (v*a), hb, pow_succ v]
      calc
        (v^m * b) * (v*a) = v^m * ((b*v)*a) := by simp only [mul_assoc]
        _ = (v^m * v) * (c*a) := by rw [hc]; simp only [mul_assoc]
  obtain ⟨b, hb⟩ := hh n
  rw [hb, hv, zero_mul]

lemma orthogonalPow {A : Type*} [Ring A] {a b : A} (hab : a*b = 0) (hba : b*a = 0)
    {n : ℕ} (hn : 0 < n) : (a+b)^n = a^n + b^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    have ha : a^(m+1)*b = 0 := by rw [pow_succ, mul_assoc, hab, mul_zero]
    have hb : b^(m+1)*a = 0 := by rw [pow_succ, mul_assoc, hba, mul_zero]
    simp only [pow_succ _ (m+1), ih, add_mul, mul_add, ha, hb, add_zero, zero_add]

lemma traceMax {A : Type*} [Ring A] [Finite A] (P : A → Prop) (hP : P 0) (N : ℕ) :
    ∃ u, P u ∧ ∀ v, P v → Ideal.span {op (u^N)} ≤ Ideal.span {op (v^N)} →
      (Ideal.span {op (v^N)} : Ideal Aᵐᵒᵖ) ≤ Ideal.span {op (u^N)} := by
  let f : A → Ideal Aᵐᵒᵖ := fun u => Ideal.span {op (u^N)}
  obtain ⟨u, hu⟩ := (Set.toFinite {u : A | P u}).exists_maximalFor f _ ⟨0, hP⟩
  exact ⟨u, hu.1, fun v hv huv => hu.2 hv huv⟩

lemma pairingBijective {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (f : A →ₗ[k] k) (hf : ∀ x, (∀ y, f (x*y) = 0) → x = 0) :
    ∃ B : LinearMap.BilinForm k A, (∀ x y, B x y = f (x*y)) ∧
      Function.Bijective B ∧ Function.Bijective B.flip := by
  let B := (LinearMap.mul k A).compr₂ f
  have hinj : Function.Injective B := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply hf x
    intro y
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  have hsur : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp) (f := B)).mp hinj
  exact ⟨B, fun _ _ => rfl, ⟨hinj,hsur⟩, LinearMap.flip_bijective_iff₁.mpr ⟨hinj,hsur⟩⟩

lemma nilpotentKillsAtom {A : Type*} [Ring A] {I : Ideal Aᵐᵒᵖ} (hI : IsAtom I)
    {x v : A} (hx : op x ∈ I) (hm : ∀ a, ∃ b, a*v = v*b) {n : ℕ} (hv : v^n = 0) :
    x*v = 0 := by
  by_contra hne
  have hle : Ideal.span {op (x*v)} ≤ I := Ideal.span_le.mpr (by
    simpa using I.mul_mem_left (op v) hx)
  have eq := (hI.le_iff_eq (principalNonzero hne)).mp hle
  have hx' : op x ∈ Ideal.span {op (x*v)} := by rw [eq]; exact hx
  obtain ⟨a, ha⟩ := (memPrincipal (x*v) x).mp hx'
  have ha' : x * (v*a) = x := by simpa only [mul_assoc] using ha.symm
  have hh (m : ℕ) : x * (v*a)^m = x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, ha']
  have hzero := hh n
  rw [normalMulNilpotent hm hv a, mul_zero] at hzero
  exact hne (by rw [← hzero, zero_mul])

lemma inCommFromTrace {k A : Type*} [Field k] [Ring A] [Algebra k A] {x : A}
    (hx : ∀ g : A →ₗ[k] k, (∀ a b, g (a*b) = g (b*a)) → g x = 0) :
    x ∈ commutatorSpan k A := by
  by_contra hn
  obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  apply hg
  apply hx g
  intro a b
  have hm : a*b-b*a ∈ commutatorSpan k A := Submodule.subset_span ⟨a,b,rfl⟩
  exact sub_eq_zero.mp (by simpa only [map_sub] using LinearMap.mem_ker.mp (hker hm))

lemma symmOfFrobenius (k A : Type*) [Field k] [Ring A] [Algebra k A] [Finite A]
    [FiniteDimensional k A] (f : A →ₗ[k] k) (hf : ∀ x, (∀ y, f (x*y) = 0) → x = 0)
    (hC : ∀ I : Ideal Aᵐᵒᵖ, (∀ x : A, op x ∈ I → x ∈ commutatorSpan k A) → I = ⊥) :
    ∃ β : LinearMap.BilinForm k A, β.Nondegenerate ∧ β.IsSymm ∧
      ∀ x y z : A, β (x*y) z = β x (y*z) := by
  classical
  obtain ⟨B, hB, hL, hR⟩ := pairingBijective f hf
  let P (v : A) : Prop := ∀ a b : A, f ((a*b)*v) = f ((b*a)*v)
  have hP0 : P 0 := by intro a b; simp
  have hnormal (v : A) (hv : P v) :
      (∀ a, ∃ b, a*v = v*b) ∧ (∀ a, ∃ b, v*a = b*v) := by
    have heq (a b : A) (hab : B a = B.flip b) : a*v = v*b := by
      apply hR.1
      apply LinearMap.ext
      intro y
      change B y (a*v) = B y (v*b)
      rw [hB, hB]
      calc
        f (y*(a*v)) = f ((y*a)*v) := by rw [mul_assoc]
        _ = f ((a*y)*v) := hv y a
        _ = f (a*(y*v)) := by rw [mul_assoc]
        _ = f ((y*v)*b) := by
          have hh := LinearMap.congr_fun hab (y*v)
          change B a (y*v) = B (y*v) b at hh
          simpa only [hB] using hh
        _ = f (y*(v*b)) := by rw [mul_assoc]
    constructor
    · intro a
      obtain ⟨b, hb⟩ := hR.2 (B a)
      exact ⟨b, heq a b hb.symm⟩
    · intro a
      obtain ⟨b, hb⟩ := hL.2 (B.flip a)
      exact ⟨b, (heq b a hb).symm⟩
  have hrestrict (c v : A) (hc : ∀ a, Commute c a) (hv : P v) : P (c*v) := by
    intro x y
    calc
      f ((x*y)*(c*v)) = f (((x*c)*y)*v) := by
        apply congrArg f
        simp only [mul_assoc]
        rw [← mul_assoc y c v, ← (hc y).eq, mul_assoc c y v]
      _ = f ((y*(x*c))*v) := hv (x*c) y
      _ = f ((y*x)*(c*v)) := by simp only [mul_assoc]
  obtain ⟨N, hN, hpow⟩ := finiteUniformPowers (A := A)
  obtain ⟨u, hu, hmax⟩ := traceMax P hP0 N
  let e := u^N
  let c := 1-e
  have he : IsIdempotentElem e := hpow u
  have hee : e*e=e := he
  have hc : IsIdempotentElem c := he.one_sub
  have hcc : c*c=c := hc
  have hec : e*c=0 := by simp [c, mul_sub, hee]
  have hce : c*e=0 := by simp [c, sub_mul, hee]
  have hEc : ∀ a, Commute e a := normalIdempotentPow (hnormal u hu) (hpow u)
  have hCc (a : A) : Commute c a := (Commute.one_left a).sub_left (hEc a)
  have hpart (z v : A) (hz : IsIdempotentElem z) (hm : Commute z v) : (z*v)^N = z*v^N := by
    have hzz : z^N = z := by
      have hh := hz.pow_succ_eq (n := N-1)
      rwa [show N-1+1 = N by omega] at hh
    rw [hm.mul_pow, hzz]
  have hnil (v : A) (hv : P v) : (c*v)^N = 0 := by
    let w := e*u + c*v
    have hw : P w := by
      intro a b
      simp only [w, mul_add, map_add, hrestrict e u hEc hu a b, hrestrict c v hCc hv a b]
    have horth (p q a b : A) (hq : ∀ x, Commute q x) (hpq : p*q=0) : (p*a)*(q*b)=0 := by
      calc
        (p*a)*(q*b) = (p*(a*q))*b := by simp only [mul_assoc]
        _ = ((p*q)*a)*b := by rw [← (hq a).eq, mul_assoc p q a]
        _ = 0 := by simp [hpq]
    have hwN : w^N = e+c*v^N := by
      rw [orthogonalPow (horth e c u v hCc hec) (horth c e v u hEc hce) hN,
        hpart e u he (hEc u), hpart c v hc (hCc v)]
      change e*e + c*v^N = _
      rw [hee]
    have hwe : w^N*e = e := by
      have hvE : (c*v^N)*e=0 := by
        calc
          (c*v^N)*e = c*(v^N*e) := mul_assoc ..
          _ = (c*e)*v^N := by rw [← (hEc (v^N)).eq, mul_assoc]
          _ = 0 := by simp [hce]
      rw [hwN, add_mul, hee, hvE, add_zero]
    have hle : Ideal.span {op e} ≤ Ideal.span {op (w^N)} :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((memPrincipal _ _).mpr ⟨e,hwe.symm⟩))
    have hwmem : op (w^N) ∈ Ideal.span {op (w^N)} := Ideal.subset_span (by simp)
    obtain ⟨a, ha⟩ := (memPrincipal e (w^N)).mp (hmax w hw hle hwmem)
    have hz : c*w^N = 0 := by rw [ha, ← mul_assoc, hce, zero_mul]
    rw [hwN, mul_add, hce, zero_add, ← mul_assoc, hcc] at hz
    exact (hpart c v hc (hCc v)).trans hz
  have hone : e = 1 := by
    by_contra hne
    have hc0 : c ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
    obtain ⟨I, hI, hIC⟩ := atomBelow _ (principalNonzero hc0)
    apply hI.ne_bot
    apply hC I
    intro x hx
    apply inCommFromTrace
    intro g hg
    obtain ⟨v, hv⟩ := hR.2 g
    have hv' (a : A) : f (a*v) = g a := by
      calc
        f (a*v) = (B.flip v) a := (hB a v).symm
        _ = g a := LinearMap.congr_fun hv a
    have hvP : P v := by intro a b; simpa only [hv'] using hg a b
    obtain ⟨a, ha⟩ := (memPrincipal c x).mp (hIC hx)
    have hxc : x*c = x := by rw [ha, mul_assoc, ← (hCc a).eq, ← mul_assoc, hcc]
    have hxv : x*(c*v) = 0 :=
      nilpotentKillsAtom hI hx (hnormal _ (hrestrict c v hCc hvP)).1 (hnil v hvP)
    calc
      g x = f (x*v) := (hv' x).symm
      _ = f (x*(c*v)) := by rw [← mul_assoc, hxc]
      _ = 0 := by rw [hxv, map_zero]
  have huN : u^N = 1 := hone
  let g := B.flip u
  let β := (LinearMap.mul k A).compr₂ g
  have hg (x : A) : g x = f (x*u) := hB x u
  have hβ (x y : A) : β x y = g (x*y) := rfl
  have hs (x y : A) : β x y = β y x := by simp only [hβ, hg, hu x y]
  have hnd (x : A) (hx : ∀ y, β x y = 0) : x = 0 := by
    apply hf x
    intro y
    have hh := hx (y * u^(N-1))
    rwa [hβ, hg, mul_assoc, mul_assoc, ← pow_succ, show N-1+1 = N by omega, huN, mul_one] at hh
  exact ⟨β, ⟨hnd, fun x hx => hnd x (fun y => (hs x y).trans (hx y))⟩, ⟨hs⟩,
    fun x y z => by rw [hβ, hβ, mul_assoc]⟩

end OMA.S_mo_289045

open OMA.S_mo_289045 in
theorem OMA.solution : type_of% @OMA.S_mo_289045.main := by
  intro k A _ _ _ _ _ ht hC
  have := finiteAlg k A
  obtain ⟨f, hf⟩ := frobeniusFunctional k A ht
  exact symmOfFrobenius k A f hf hC
