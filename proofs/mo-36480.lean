import OMAStatements.S_mo_36480

open scoped BigOperators
namespace OMA.S_mo_36480
open Polynomial
noncomputable abbrev nm := algebraMap (Polynomial ℂ) K

lemma injnm : Function.Injective nm := IsFractionRing.injective _ _
lemma nm_ne {p : Polynomial ℂ} (h : p ≠ 0) : nm p ≠ 0 :=
  fun e => h (injnm (e.trans (map_zero nm).symm))
lemma nm_frac (f : K) : f * nm f.denom = nm f.num :=
  (eq_div_iff (nm_ne f.denom_ne_zero)).mp f.num_div_denom.symm

lemma frac_der (f : K) (p q : Polynomial ℂ) (h : f * nm q = nm p) :
    ratDerivative f * nm q = nm p.derivative - f * nm q.derivative := by
  have hd := nm_ne f.denom_ne_zero
  have hf := nm_frac f
  have hc : f.num * q = p * f.denom := by
    apply injnm
    simp only [map_mul, ← hf, ← h]
    ring
  have he := congrArg (fun x : Polynomial ℂ => nm x.derivative) hc
  simp only [derivative_mul, map_add, map_mul, ← hf, ← h] at he
  have hn : ratDerivative f * nm f.denom = nm f.num.derivative - f * nm f.denom.derivative := by
    rw [ratDerivative]
    simp only [map_sub, map_mul, ← hf]
    field_simp
  apply mul_right_cancel₀ hd
  linear_combination he + hn * nm q

lemma der_add (f g : K) : ratDerivative (f + g) = ratDerivative f + ratDerivative g := by
  have hf := nm_frac f
  have hg := nm_frac g
  have hh : (f + g) * nm (f.denom * g.denom) = nm (f.num * g.denom + g.num * f.denom) := by
    simp only [map_add, map_mul, ← hf, ← hg]
    ring
  have ht := frac_der _ _ _ hh
  have hdf := frac_der _ _ _ hf
  have hdg := frac_der _ _ _ hg
  apply mul_right_cancel₀ (nm_ne (mul_ne_zero f.denom_ne_zero g.denom_ne_zero))
  simp only [derivative_mul, map_add, map_mul, ← hf, ← hg] at ht ⊢
  linear_combination ht - hdf * nm g.denom - hdg * nm f.denom

lemma der_mul (f g : K) : ratDerivative (f * g) = ratDerivative f * g + f * ratDerivative g := by
  have hf := nm_frac f
  have hg := nm_frac g
  have hh : (f * g) * nm (f.denom * g.denom) = nm (f.num * g.num) := by
    simp only [map_mul, ← hf, ← hg]
    ring
  have ht := frac_der _ _ _ hh
  have hdf := frac_der _ _ _ hf
  have hdg := frac_der _ _ _ hg
  apply mul_right_cancel₀ (nm_ne (mul_ne_zero f.denom_ne_zero g.denom_ne_zero))
  simp only [derivative_mul, map_add, map_mul, ← hf, ← hg] at ht ⊢
  linear_combination ht - hdf * (g * nm g.denom) - hdg * (f * nm f.denom)

lemma der_const (c : ℂ) : ratDerivative (algebraMap ℂ K c) = 0 := by
  have h : (algebraMap ℂ K c) * nm 1 = nm (C c) := by
    rw [map_one, mul_one, IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) K]
    rfl
  simpa using frac_der _ _ _ h

lemma der_const_only (f : K) (h : ratDerivative f = 0) : ∃ c : ℂ, f = algebraMap ℂ K c := by
  have hf := nm_frac f
  have hp : f.num.derivative * f.denom = f.num * f.denom.derivative := by
    apply injnm
    have he := frac_der _ _ _ hf
    rw [h, zero_mul, eq_comm, sub_eq_zero] at he
    simp only [map_mul, he, ← hf]
    ring
  have hq : f.denom ∣ f.denom.derivative := by
    apply f.isCoprime_num_denom.symm.dvd_of_dvd_mul_left
    rw [← hp]
    exact dvd_mul_left _ _
  have hd := Polynomial.dvd_derivative_iff.mp hq
  have hn : f.num.derivative = 0 := by
    rw [hd, mul_zero, mul_eq_zero] at hp
    exact hp.resolve_right f.denom_ne_zero
  refine ⟨f.num.coeff 0 / f.denom.coeff 0, ?_⟩
  rw [map_div₀, IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) K (f.num.coeff 0),
    IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) K (f.denom.coeff 0)]
  change f = nm (C (f.num.coeff 0)) / nm (C (f.denom.coeff 0))
  rw [← eq_C_of_derivative_eq_zero hn, ← eq_C_of_derivative_eq_zero hd]
  exact (eq_div_iff (nm_ne f.denom_ne_zero)).2 hf

abbrev E := Module.End ℂ K
noncomputable def D : E where
  toFun := ratDerivative
  map_add' := der_add
  map_smul' := by
    intro c f
    simp only [RingHom.id_apply, Algebra.smul_def, der_mul, der_const, zero_mul, zero_add]

noncomputable def mc (a : K) : E where
  toFun := fun f => a * f
  map_add' := mul_add a
  map_smul' := by
    intro c f
    simp only [RingHom.id_apply, Algebra.smul_def]
    ring

@[simp] lemma mc_apply (a f : K) : mc a f = a * f := rfl
@[simp] lemma D_apply (f : K) : D f = ratDerivative f := rfl
@[simp] lemma mc_zero : mc 0 = 0 := by ext f; simp
@[simp] lemma mc_one : mc 1 = 1 := by ext f; simp
lemma mc_add (a b : K) : mc (a+b) = mc a + mc b := by ext f; simp [add_mul]
lemma mc_neg (a : K) : mc (-a) = -mc a := by ext f; simp
lemma mc_mul (a b : K) : mc (a*b) = mc a * mc b := by ext f; simp [mul_assoc]
lemma D_comm (a : K) : D * mc a = mc a * D + mc (D a) := by ext f; simp [der_mul, add_comm]
lemma D_one : D 1 = 0 := by simpa using der_const 1
lemma D_X : D RatFunc.X = 1 := by
  have h : (RatFunc.X : K) * nm 1 = nm Polynomial.X := by simp
  simpa using frac_der _ _ _ h

noncomputable def B : ℕ → E → Prop
  | 0, a => a = 0
  | n+1, a => ∃ (c : K) (b : E), B n b ∧ a = b + mc c * D^n

lemma B_up {n : ℕ} {a : E} (h : B n a) : B (n+1) a := ⟨0, a, h, by simp⟩
lemma B_mono {n m : ℕ} (h : n ≤ m) {a : E} (ha : B n a) : B m a := by
  induction h with
  | refl => exact ha
  | step _ ih => exact B_up ih
lemma B_zero (n : ℕ) : B n 0 := B_mono (Nat.zero_le n) rfl

lemma B_add {n : ℕ} {a b : E} (ha : B n a) (hb : B n b) : B n (a+b) := by
  induction n generalizing a b with
  | zero => change a = 0 at ha; change b = 0 at hb; subst a; subst b; simpa using B_zero 0
  | succ n ih =>
    obtain ⟨c,a',ha',rfl⟩ := ha
    obtain ⟨d,b',hb',rfl⟩ := hb
    exact ⟨c+d, a'+b', ih ha' hb', by rw [mc_add, add_mul]; abel⟩

lemma B_neg {n : ℕ} {a : E} (ha : B n a) : B n (-a) := by
  induction n generalizing a with
  | zero => change a = 0 at ha; subst a; simpa using B_zero 0
  | succ n ih =>
    obtain ⟨c,a',ha',rfl⟩ := ha
    exact ⟨-c, -a', ih ha', by rw [mc_neg, neg_mul, neg_add]⟩

lemma B_mono_term (c : K) (n : ℕ) : B (n+1) (mc c * D^n) :=
  ⟨c, 0, B_zero n, by simp⟩
lemma B_one : B 1 1 := by simpa using B_mono_term 1 0

lemma B_mc_left {n : ℕ} {a : E} (ha : B n a) (c : K) : B n (mc c * a) := by
  induction n generalizing a with
  | zero => change a = 0 at ha; subst a; simpa using B_zero 0
  | succ n ih =>
    obtain ⟨d,b,hb,rfl⟩ := ha
    exact ⟨c*d, mc c*b, ih hb, by rw [mc_mul]; noncomm_ring⟩

lemma B_D_right {n : ℕ} {a : E} (ha : B n a) : B (n+1) (a * D) := by
  induction n generalizing a with
  | zero => change a = 0 at ha; subst a; simpa using B_zero 1
  | succ n ih =>
    obtain ⟨c,b,hb,rfl⟩ := ha
    exact ⟨c, b*D, ih hb, by rw [pow_succ]; noncomm_ring⟩

lemma B_D_left {n : ℕ} {a : E} (ha : B n a) : B (n+1) (D * a) := by
  induction n generalizing a with
  | zero => change a = 0 at ha; subst a; simpa using B_zero 1
  | succ n ih =>
    obtain ⟨c,b,hb,rfl⟩ := ha
    refine ⟨c, D*b + mc (D c)*D^n, B_add (ih hb) (B_mono_term _ _), ?_⟩
    rw [mul_add, ← mul_assoc D, D_comm, pow_succ']
    noncomm_ring

lemma B_pow_left {n : ℕ} {a : E} (ha : B n a) (k : ℕ) : B (n+k) (D^k * a) := by
  induction k with
  | zero => simpa using ha
  | succ k ih => simpa [Nat.add_assoc, pow_succ', mul_assoc] using B_D_left ih

lemma B_pow_right {n : ℕ} {a : E} (ha : B n a) (k : ℕ) : B (n+k) (a * D^k) := by
  induction k with
  | zero => simpa using ha
  | succ k ih => simpa [Nat.add_assoc, pow_succ, ← mul_assoc] using B_D_right ih

lemma B_mc_right {n : ℕ} {a : E} (ha : B n a) (c : K) : B n (a * mc c) := by
  induction n generalizing a with
  | zero => change a = 0 at ha; subst a; simpa using B_zero 0
  | succ n ih =>
    obtain ⟨d,b,hb,rfl⟩ := ha
    have hc : B 1 (mc c) := by simpa using B_mono_term c 0
    rw [add_mul, mul_assoc]
    exact B_add (B_up (ih hb)) (B_mc_left (by simpa [Nat.add_comm] using B_pow_left hc n) d)

lemma B_prod {n m : ℕ} {a b : E} (ha : B n a) (hb : B m b) : B (m+n) (a*b) := by
  induction n generalizing a with
  | zero => change a = 0 at ha; subst a; simpa using B_zero m
  | succ n ih =>
    obtain ⟨c,d,hd,rfl⟩ := ha
    rw [add_mul, mul_assoc]
    exact B_up (B_add (ih hd) (B_mc_left (B_pow_left hb n) c))

noncomputable def ops : Subring E where
  carrier := {a | ∃ n, B n a}
  zero_mem' := ⟨0, rfl⟩
  one_mem' := ⟨1, B_one⟩
  add_mem' := by
    rintro a b ⟨n,ha⟩ ⟨m,hb⟩
    exact ⟨max n m, B_add (B_mono (le_max_left _ _) ha) (B_mono (le_max_right _ _) hb)⟩
  neg_mem' := by rintro a ⟨n,ha⟩; exact ⟨n, B_neg ha⟩
  mul_mem' := by rintro a b ⟨n,ha⟩ ⟨m,hb⟩; exact ⟨m+n, B_prod ha hb⟩

lemma B_comm_pow (c : K) (k : ℕ) : B k (D^k*mc c - mc c*D^k) := by
  induction k with
  | zero => simpa using B_zero 0
  | succ k ih =>
    have he : D^(k+1)*mc c - mc c*D^(k+1) =
        D*(D^k*mc c - mc c*D^k) + mc (D c)*D^k := by
      simp only [pow_succ', mul_sub]
      rw [← mul_assoc D (mc c), D_comm]
      noncomm_ring
    rw [he]
    exact B_add (B_D_left ih) (B_mono_term _ _)

lemma B_lead (c d : K) (n k : ℕ) :
    B (n+k) ((mc c * D^n) * (mc d * D^k) - mc (c*d) * D^(n+k)) := by
  have hh := B_pow_right (B_mc_left (B_comm_pow d n) c) k
  convert hh using 1
  rw [mc_mul, pow_add]
  noncomm_ring

lemma div_L (n l : ℕ) (b a : E) (hb : B (n+1) b) (hn : ¬ B n b) (ha : B l a) :
    ∃ q : E, B (l-n) q ∧ B n (a-q*b) := by
  obtain ⟨d,b',hb',rfl⟩ := hb
  have hd : d ≠ 0 := by
    intro h
    subst d
    apply hn
    simpa using hb'
  induction l using Nat.strong_induction_on generalizing a with
  | h l ih =>
    by_cases h : l ≤ n
    · exact ⟨0, B_zero _, by simpa using B_mono h ha⟩
    obtain ⟨k,rfl⟩ : ∃ k, l = (n+k)+1 := ⟨l-n-1, by omega⟩
    obtain ⟨c,a',ha',rfl⟩ := ha
    let t := mc (c/d) * D^k
    let b := b' + mc d * D^n
    have ht : B (n+k) (t*b - mc c * D^(n+k)) := by
      have hh := B_lead (c/d) d k n
      rw [div_mul_cancel₀ _ hd, Nat.add_comm k n] at hh
      have hz := B_add (B_mc_left (B_pow_left hb' k) (c/d)) hh
      convert hz using 1
      dsimp [t,b]; noncomm_ring
    have hh : B (n+k) (a' + mc c * D^(n+k) - t*b) := by
      convert B_add ha' (B_neg ht) using 1
      abel
    obtain ⟨q,hq,hr⟩ := ih (n+k) (by omega) _ hh
    refine ⟨t+q, ?_, ?_⟩
    · rw [show n+k+1-n = k+1 by omega]
      exact B_add (B_mono_term _ _) (B_mono (by omega) hq)
    · convert hr using 1
      dsimp [b]; noncomm_ring

lemma div_R (n l : ℕ) (b a : E) (hb : B (n+1) b) (hn : ¬ B n b) (ha : B l a) :
    ∃ q : E, B (l-n) q ∧ B n (a-b*q) := by
  obtain ⟨d,b',hb',rfl⟩ := hb
  have hd : d ≠ 0 := by
    intro h
    subst d
    apply hn
    simpa using hb'
  induction l using Nat.strong_induction_on generalizing a with
  | h l ih =>
    by_cases h : l ≤ n
    · exact ⟨0, B_zero _, by simpa using B_mono h ha⟩
    obtain ⟨k,rfl⟩ : ∃ k, l = (n+k)+1 := ⟨l-n-1, by omega⟩
    obtain ⟨c,a',ha',rfl⟩ := ha
    let t := mc (c/d) * D^k
    let b := b' + mc d * D^n
    have ht : B (n+k) (b*t - mc c * D^(n+k)) := by
      have hh := B_lead d (c/d) n k
      rw [mul_comm d, div_mul_cancel₀ _ hd] at hh
      have hz := B_add (B_pow_right (B_mc_right hb' (c/d)) k) hh
      convert hz using 1
      dsimp [t,b]; noncomm_ring
    have hh : B (n+k) (a' + mc c * D^(n+k) - b*t) := by
      convert B_add ha' (B_neg ht) using 1
      abel
    obtain ⟨q,hq,hr⟩ := ih (n+k) (by omega) _ hh
    refine ⟨t+q, ?_, ?_⟩
    · rw [show n+k+1-n = k+1 by omega]
      exact B_add (B_mono_term _ _) (B_mono (by omega) hq)
    · convert hr using 1
      dsimp [b]; noncomm_ring

noncomputable def firstOp (f : K) : E := D - mc (D f/f)

lemma first_self (f : K) (hf : f ≠ 0) : firstOp f f = 0 := by
  change D f - mc (D f/f) f = 0
  rw [mc_apply, div_mul_cancel₀ _ hf, sub_self]

set_option maxHeartbeats 1000000 in
lemma first_ker (f : K) (hf : f ≠ 0) : LinearMap.ker (firstOp f) = Submodule.span ℂ {f} := by
  apply le_antisymm
  · intro g hg
    change D g - mc (D f/f) g = 0 at hg
    rw [mc_apply, sub_eq_zero] at hg
    have he : D g = (g/f)*D f := by rw [hg]; simp only [div_eq_mul_inv]; ring
    have h := der_mul (g/f) f
    change D ((g/f)*f) = D (g/f)*f + (g/f)*D f at h
    rw [div_mul_cancel₀ _ hf, he, eq_comm, add_eq_right] at h
    obtain ⟨c,hc⟩ := der_const_only (g/f) ((mul_eq_zero.mp h).resolve_right hf)
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, ← hc, div_mul_cancel₀ _ hf]⟩
  · apply Submodule.span_le.mpr
    intro g hg
    have hgf : g = f := Set.mem_singleton_iff.mp hg
    subst g
    exact LinearMap.mem_ker.mpr (first_self f hf)

lemma first_B (f : K) : B 2 (firstOp f) := by
  have h : B 1 (mc (-(D f/f))) := by simpa using B_mono_term (-(D f/f)) 0
  exact ⟨1, _, h, by rw [mc_neg, mc_one, pow_one, one_mul, firstOp]; abel⟩

lemma first_not_B (f : K) : ¬ B 1 (firstOp f) := by
  rintro ⟨c,b,hb,he⟩
  change b = 0 at hb
  rw [hb, pow_zero, mul_one, zero_add] at he
  have h (g : K) : D g - (D f/f)*g = c*g := by
    simpa only [firstOp, LinearMap.sub_apply, mc_apply] using LinearMap.congr_fun he g
  have h1 := h 1
  have hx := h RatFunc.X
  simp only [D_one, mul_one, zero_sub] at h1
  rw [D_X, ← h1, neg_mul] at hx
  have hz : (1 : K) = 0 := by linear_combination hx
  exact one_ne_zero hz

lemma B_ker_finite (n : ℕ) (a : E) (ha : B n a) (hne : a ≠ 0) : FiniteDimensional ℂ ↥(LinearMap.ker a) := by
  induction n generalizing a with
  | zero => exact (hne ha).elim
  | succ n ih =>
    by_cases he : LinearMap.ker a = ⊥
    · rw [he]; infer_instance
    obtain ⟨f,hf,hfn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
    let L := firstOp f
    obtain ⟨q,hq,hr⟩ := div_L 1 (n+1) L a (first_B f) (first_not_B f) ha
    obtain ⟨c,r,hr0,hrc⟩ := hr
    change r = 0 at hr0
    rw [hr0, pow_zero, mul_one, zero_add] at hrc
    have hc := LinearMap.congr_fun hrc f
    change a f = 0 at hf
    have hLf := first_self f hfn
    have hc' : c = 0 := by
      have hh : c*f = 0 := by simpa [hf, L, hLf] using hc.symm
      exact (mul_eq_zero.mp hh).resolve_right hfn
    rw [hc', mc_zero, sub_eq_zero] at hrc
    have hqn : q ≠ 0 := by intro h; apply hne; simp [hrc,h]
    have : FiniteDimensional ℂ ↥(LinearMap.ker q) := ih q (by simpa using hq) hqn
    have : FiniteDimensional ℂ ↥(LinearMap.ker L) := by
      change FiniteDimensional ℂ ↥(LinearMap.ker (firstOp f))
      rw [first_ker f hfn]
      infer_instance
    have hh : LinearMap.ker (q*L) = (LinearMap.ker q).comap L := by ext x; rfl
    rw [hrc, hh]
    infer_instance

lemma extend_ker (a L : E) (f : K) (hker : LinearMap.ker L = Submodule.span ℂ ({a f} : Set K)) :
    LinearMap.ker (L*a) = Submodule.span ℂ ({f} : Set K) ⊔ LinearMap.ker a := by
  apply Submodule.ext
  intro g
  constructor
  · intro hg
    have hh : a g ∈ LinearMap.ker L := hg
    rw [hker] at hh
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh
    apply Submodule.mem_sup.mpr
    refine ⟨c • f, Submodule.mem_span_singleton.mpr ⟨c,rfl⟩, g-c • f, ?_, by abel⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, map_smul, hc, sub_self]
  · intro hg
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hg
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
    have hh : a g ∈ LinearMap.ker L := by
      rw [hker]
      apply Submodule.mem_span_singleton.mpr
      refine ⟨c, ?_⟩
      rw [← hxy, ← hc, map_add, map_smul, LinearMap.mem_ker.mp hy, add_zero]
    exact hh

lemma span_ann (s : Finset K) : ∃ (a : E) (n : ℕ), B n a ∧ LinearMap.ker a = Submodule.span ℂ (s : Set K) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, B_one, by simp; exact LinearMap.ker_id⟩
  | insert f s _ ih =>
    obtain ⟨a,n,ha,hak⟩ := ih
    have hin : Submodule.span ℂ (↑(insert f s) : Set K) =
        Submodule.span ℂ ({f} : Set K) ⊔ LinearMap.ker a := by
      rw [Finset.coe_insert, Set.insert_eq, Submodule.span_union, hak]
    by_cases hf : a f = 0
    · have hle : Submodule.span ℂ {f} ≤ LinearMap.ker a :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf)
      exact ⟨a,n,ha,by rw [hin, sup_eq_right.mpr hle]⟩
    let L := firstOp (a f)
    exact ⟨L*a,n+2,B_prod (first_B _) ha,(extend_ker a L f (first_ker (a f) hf)).trans hin.symm⟩

lemma scalar_ann (W : Submodule ℂ K) (hW : W = ⊤ ∨ FiniteDimensional ℂ ↥W) :
    ∃ a : ops, LinearMap.ker (a : E) = W := by
  rcases hW with rfl | hw
  · exact ⟨0, LinearMap.ker_zero⟩
  · obtain ⟨s,hs⟩ := (Submodule.fg_iff_finiteDimensional W).mpr hw
    obtain ⟨a,n,ha,hker⟩ := span_ann s
    exact ⟨⟨a,n,ha⟩, hker.trans hs⟩

lemma scalar_fd (a : ops) : LinearMap.ker (a : E) = ⊤ ∨ FiniteDimensional ℂ ↥(LinearMap.ker (a : E)) := by
  by_cases ha : (a : E) = 0
  · exact Or.inl (ha ▸ LinearMap.ker_zero)
  · obtain ⟨n,h⟩ := a.property
    exact Or.inr (B_ker_finite n a h ha)

noncomputable def ce (a : DiffOp) : E := a.sum fun r c => mc c * D^r
lemma ce_add (a b : DiffOp) : ce (a+b) = ce a + ce b := by
  unfold ce
  apply Finsupp.sum_add_index'
  · intro r; simp
  · intro r c d; rw [mc_add, add_mul]
lemma ce_single (r : ℕ) (c : K) : ce (Finsupp.single r c) = mc c * D^r := by
  unfold ce
  rw [Finsupp.sum_single_index]
  simp
lemma ce_apply (a : DiffOp) (f : K) : ce a f = applyOperator a f := by
  have hp (r : ℕ) (f : K) : (D^r) f = (ratDerivative^[r]) f := by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ', Module.End.mul_apply, D_apply, ih, Function.iterate_succ_apply']
  simp only [ce, applyOperator, Finsupp.sum, LinearMap.sum_apply, Module.End.mul_apply, mc_apply, hp]
noncomputable def enc (a : DiffOp) : ops :=
  ⟨ce a, ops.sum_mem (fun i _ => ⟨i+1, B_mono_term (a i) i⟩)⟩

lemma B_represent (n : ℕ) (a : E) (ha : B n a) : ∃ c : DiffOp, ce c = a := by
  induction n generalizing a with
  | zero => change a = 0 at ha; subst a; exact ⟨0, by simp [ce]⟩
  | succ n ih =>
    obtain ⟨c,b,hb,rfl⟩ := ha
    obtain ⟨d,rfl⟩ := ih b hb
    exact ⟨d + Finsupp.single n c, by rw [ce_add, ce_single]⟩
lemma enc_surj : Function.Surjective enc := by
  intro x
  obtain ⟨n,h⟩ := x.property
  obtain ⟨c,hc⟩ := B_represent n x h
  exact ⟨c, Subtype.ext hc⟩

section
variable {R : Type*} [Ring R]

abbrev MU (R : Type*) [Ring R] (n : ℕ) := (Matrix (Fin n) (Fin n) R)ˣ

def sw (i j : Fin n) : MU R n :=
  ⟨Matrix.swap R i j, Matrix.swap R i j, Matrix.swap_mul_self i j, Matrix.swap_mul_self i j⟩

@[simp] lemma sw_val (i j : Fin n) : ↑(sw (R := R) i j) = Matrix.swap R i j := rfl

def el (i j : Fin n) (h : i ≠ j) (c : R) : MU R n := by
  refine ⟨1 + Matrix.single i j c, 1 + Matrix.single i j (-c), ?_, ?_⟩ <;>
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_of_ne _ i j i h.symm,
      add_zero, add_assoc, ← Matrix.single_add, add_neg_cancel, neg_add_cancel, Matrix.single_zero]

lemma select_pivot (F : ℕ → R → Prop) (hb : ∀ a, ∃ n, F n a) (hz : ∀ a, F 0 a → a = 0)
    (dL : ∀ k a b, F (k+1) b → ¬ F k b → ∃ q, F k (a-q*b))
    (dR : ∀ k a b, F (k+1) b → ¬ F k b → ∃ q, F k (a-b*q))
    {m n : ℕ} (A : Matrix (Fin (m+1)) (Fin (n+1)) R) (hA : A ≠ 0) :
    ∃ (u : MU R (m+1)) (v : MU R (n+1)),
      let T := u.val * A * v.val
      (∀ i : Fin m, ∃ q, T i.succ 0 = q * T 0 0) ∧
      (∀ j : Fin n, ∃ q, T 0 j.succ = T 0 0 * q) := by
  classical
  let P := fun k => ∃ (u : MU R (m+1)) (v : MU R (n+1)),
    (u.val * A * v.val) 0 0 ≠ 0 ∧ F k ((u.val * A * v.val) 0 0)
  have hP : ∃ k, P k := by
    have : ∃ i j, A i j ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hA (Matrix.ext fun i j => hn i j)
    obtain ⟨i,j,hij⟩ := this
    obtain ⟨k,hk⟩ := hb (A i j)
    exact ⟨k, sw 0 i, sw 0 j, by simpa, by simpa⟩
  have hmin (u : MU R (m+1)) (v : MU R (n+1)) (i : Fin (m+1)) (j : Fin (n+1))
      (k : ℕ) (hk : k < Nat.find hP) (hs : F k ((u.val*A*v.val) i j)) :
      (u.val*A*v.val) i j = 0 := by
    by_contra hc
    apply Nat.not_lt_of_ge (Nat.find_min' hP (m := k) ?_) hk
    have hh : ((sw 0 i * u).val * A * (v * sw 0 j).val) 0 0 = (u.val * A * v.val) i j := by
      simp only [Units.val_mul, sw_val]
      rw [show Matrix.swap R 0 i * u.val * A * (v.val * Matrix.swap R 0 j) =
        (Matrix.swap R 0 i * (u.val * A * v.val)) * Matrix.swap R 0 j by
          simp only [Matrix.mul_assoc]]
      simp
    exact ⟨sw 0 i * u, v * sw 0 j, hh ▸ hc, hh ▸ hs⟩
  obtain ⟨u,v,hnz,hbmin⟩ := Nat.find_spec hP
  let T := u.val * A * v.val
  cases he : Nat.find hP with
  | zero =>
    rw [he] at hbmin
    exact (hnz (hz _ hbmin)).elim
  | succ k =>
    have hk : k < Nat.find hP := by omega
    have hbc : F (k+1) (T 0 0) := he ▸ hbmin
    have hn : ¬ F k (T 0 0) := fun h => hnz (hmin u v 0 0 k hk h)
    refine ⟨u,v, ?_, ?_⟩
    · intro i
      obtain ⟨q,hq⟩ := dL k (T i.succ 0) (T 0 0) hbc hn
      let w : MU R (m+1) := el i.succ 0 (Fin.succ_ne_zero _) (-q)
      have hw : ((w*u).val * A * v.val) i.succ 0 = T i.succ 0 - q * T 0 0 := by
        have hh : (w*u).val * A * v.val = w.val * T := by
          simp only [Units.val_mul, T, Matrix.mul_assoc]
        rw [hh, show w.val = 1 + Matrix.single i.succ 0 (-q) from rfl, Matrix.add_mul]
        simp [sub_eq_add_neg]
      rw [← hw] at hq
      exact ⟨q, sub_eq_zero.mp (hw ▸ hmin (w*u) v i.succ 0 k hk hq)⟩
    · intro j
      obtain ⟨q,hq⟩ := dR k (T 0 j.succ) (T 0 0) hbc hn
      let w : MU R (n+1) := el 0 j.succ (Ne.symm (Fin.succ_ne_zero _)) (-q)
      have hw : (u.val * A * (v*w).val) 0 j.succ = T 0 j.succ - T 0 0 * q := by
        have hh : u.val * A * (v*w).val = T * w.val := by
          simp only [Units.val_mul, T, Matrix.mul_assoc]
        rw [hh, show w.val = 1 + Matrix.single 0 j.succ (-q) from rfl, Matrix.mul_add]
        simp [sub_eq_add_neg]
      rw [← hw] at hq
      exact ⟨q, sub_eq_zero.mp (hw ▸ hmin u (v*w) 0 j.succ k hk hq)⟩

noncomputable def lower (a : Fin (n+1) → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => if j = 0 then a i else 0

noncomputable def upper (a : Fin (n+1) → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => if i = 0 then a j else 0

lemma lower_mul (a : Fin (m+1) → R) (A : Matrix (Fin (m+1)) (Fin n) R) (i j) :
    (lower a * A) i j = a i * A 0 j := by
  simp [Matrix.mul_apply, lower]

lemma mul_upper (a : Fin (n+1) → R) (A : Matrix (Fin m) (Fin (n+1)) R) (i j) :
    (A * upper a) i j = A i 0 * a j := by
  simp [Matrix.mul_apply, upper]

def nilU (X : Matrix (Fin n) (Fin n) R) (h : X * X = 0) : MU R n :=
  ⟨1 + X, 1 - X, by simp [Matrix.mul_sub, Matrix.add_mul, h],
    by simp [Matrix.sub_mul, Matrix.mul_add, h]⟩

noncomputable def lowerU (a : Fin (n+1) → R) (ha : a 0 = 0) : MU R (n+1) :=
  nilU (lower a) (by ext i j; rw [lower_mul]; simp [lower, ha])

noncomputable def upperU (a : Fin (n+1) → R) (ha : a 0 = 0) : MU R (n+1) :=
  nilU (upper a) (by ext i j; rw [mul_upper]; simp [upper, ha])

def blk (x : R) (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m+1)) (Fin (n+1)) R :=
  Matrix.of (Fin.cases (Fin.cases x (fun _ => 0)) (fun i => Fin.cases 0 (fun j => A i j)))

lemma blk_mul (a b : R) (A : Matrix (Fin l) (Fin m) R) (M : Matrix (Fin m) (Fin n) R) :
    blk a A * blk b M = blk (a*b) (A*M) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, blk]

lemma blk_one (n : ℕ) : blk (1 : R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [blk, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

def blkU (u : MU R n) : MU R (n+1) :=
  ⟨blk 1 u.val, blk 1 u.inv, by rw [blk_mul, one_mul, u.val_inv, blk_one],
    by rw [blk_mul, one_mul, u.inv_val, blk_one]⟩

lemma split_pivot {m n : ℕ} (T : Matrix (Fin (m+1)) (Fin (n+1)) R)
    (hL : ∀ i : Fin m, ∃ q, T i.succ 0 = q * T 0 0)
    (hR : ∀ j : Fin n, ∃ q, T 0 j.succ = T 0 0 * q) :
    ∃ (u : MU R (m+1)) (v : MU R (n+1)) (A : Matrix (Fin m) (Fin n) R),
      u.val * T * v.val = blk (T 0 0) A := by
  choose a ha using hL
  choose b hb using hR
  let av : Fin (m+1) → R := Fin.cases 0 fun i => -a i
  let bv : Fin (n+1) → R := Fin.cases 0 fun j => -b j
  let u := lowerU av rfl
  let v := upperU bv rfl
  let S := u.val * T * v.val
  refine ⟨u,v, Matrix.of fun i j => S i.succ j.succ, ?_⟩
  have hl i j : (u.val * T) i j = T i j + av i * T 0 j := by
    rw [show u.val = 1 + lower av from rfl, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, lower_mul]
  have ht i j : S i j = (u.val * T) i j + (u.val * T) i 0 * bv j := by
    change (u.val * T * v.val) i j = _
    rw [show v.val = 1 + upper bv from rfl, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, mul_upper]
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · change S 0 0 = T 0 0
    simp [ht, hl, av, bv]
  · change S 0 j'.succ = 0
    simp [ht, hl, av, bv, hb]
  · change S i'.succ 0 = 0
    simp [ht, hl, av, bv, ha]
  · rfl

lemma diag_reduce (F : ℕ → R → Prop) (hb : ∀ a, ∃ n, F n a) (hz : ∀ a, F 0 a → a = 0)
    (dL : ∀ k a b, F (k+1) b → ¬ F k b → ∃ q, F k (a-q*b))
    (dR : ∀ k a b, F (k+1) b → ¬ F k b → ∃ q, F k (a-b*q))
    (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    ∃ (u : MU R m) (v : MU R n), ∀ i j, i.val ≠ j.val → (u.val * A * v.val) i j = 0 := by
  induction m generalizing n with
  | zero => exact ⟨1, 1, fun i => i.elim0⟩
  | succ m ih =>
    cases n with
    | zero => exact ⟨1, 1, fun _ j => j.elim0⟩
    | succ n =>
      by_cases hA : A = 0
      · exact ⟨1, 1, by simp [hA]⟩
      · obtain ⟨u,v,hL,hR⟩ := select_pivot F hb hz dL dR A hA
        let T := u.val * A * v.val
        obtain ⟨u',v',A',hh⟩ := split_pivot T hL hR
        obtain ⟨u'',v'',hd⟩ := ih n A'
        refine ⟨blkU u'' * u' * u, v * v' * blkU v'', ?_⟩
        have ht : (blkU u'' * u' * u).val * A * (v * v' * blkU v'').val =
            blk (T 0 0) (u''.val * A' * v''.val) := by
          have h : (blkU u'' * u' * u).val * A * (v * v' * blkU v'').val =
               (blkU u'').val * (u'.val * T * v'.val) * (blkU v'').val := by
            simp only [Units.val_mul, T, Matrix.mul_assoc, _root_.mul_assoc]
          rw [h, hh]
          change blk 1 u''.val * blk (T 0 0) A' * blk 1 v''.val = _
          rw [blk_mul, blk_mul, one_mul, mul_one]
        rw [ht]
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp
        · intro; rfl
        · intro; rfl
        · intro h
          exact hd i' j' (fun e => h (congrArg Nat.succ e))
end

lemma op_diag_reduce (m n : ℕ) (A : Matrix (Fin m) (Fin n) ops) :
    ∃ (u : MU ops m) (v : MU ops n), ∀ i j, i.val ≠ j.val → (u.val * A * v.val) i j = 0 := by
  apply diag_reduce (R := ↥ops) (fun k (a : ops) => B k (a : E)) (fun a => a.property)
    (fun a h => Subtype.ext (show (a : E) = 0 from h)) ?_ ?_ m n A
  · intro k a b hb hn
    obtain ⟨l,ha⟩ := a.property
    obtain ⟨q,hq,hr⟩ := div_L k l (b : E) (a : E) hb hn ha
    exact ⟨⟨q,l-k,hq⟩,hr⟩
  · intro k a b hb hn
    obtain ⟨l,ha⟩ := a.property
    obtain ⟨q,hq,hr⟩ := div_R k l (b : E) (a : E) hb hn ha
    exact ⟨⟨q,l-k,hq⟩,hr⟩

noncomputable def act {m n : ℕ} (A : Matrix (Fin m) (Fin n) ops) (f : Fin n → K) : Fin m → K :=
  fun i => ∑ j, (A i j : E) (f j)

lemma act_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ops) : act A 0 = 0 := by
  funext i
  simp [act]

lemma act_one (f : Fin n → K) : act 1 f = f := by
  funext i
  unfold act
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

lemma act_mul (A : Matrix (Fin l) (Fin m) ops) (M : Matrix (Fin m) (Fin n) ops) (f : Fin n → K) :
    act (A*M) f = act A (act M f) := by
  funext i
  simp only [act, Matrix.mul_apply, ← Subring.subtype_apply, map_sum, map_mul, LinearMap.sum_apply,
    Module.End.mul_apply]
  exact Finset.sum_comm

lemma act_diagonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ops)
    (hA : ∀ i j, i.val ≠ j.val → A i j = 0) :
    ∃ d : Fin n → ops, ∀ f, act A f = 0 ↔ ∀ j, (d j : E) (f j) = 0 := by
  classical
  let d (j : Fin n) : ops := if h : j.val < m then A ⟨j.val,h⟩ j else 0
  refine ⟨d, fun f => ?_⟩
  have row (i : Fin m) (j : Fin n) (h : i.val = j.val) : act A f i = (A i j : E) (f j) := by
    unfold act
    apply Finset.sum_eq_single j
    · intro k _ hk
      have hne : i.val ≠ k.val := fun h' => hk (Fin.ext (h'.symm.trans h))
      simp [hA i k hne]
    · simp
  constructor
  · intro hf j
    by_cases h : j.val < m
    · rw [show d j = A ⟨j.val,h⟩ j by simp [d,h], ← row ⟨j.val,h⟩ j rfl, hf]
      rfl
    · simp [d,h]
  · intro hf
    funext i
    by_cases h : i.val < n
    · rw [row i ⟨i.val,h⟩ rfl]
      simpa [d,i.isLt] using hf ⟨i.val,h⟩
    · change (∑ j, (A i j : E) (f j)) = 0
      apply Finset.sum_eq_zero
      intro j _
      have hne : i.val ≠ j.val := by intro e; exact h (e.symm ▸ j.isLt)
      simp [hA i j hne]

lemma act_square_diag (d : Fin n → ops) (f : Fin n → K) (i : Fin n) :
    act (Matrix.diagonal d) f i = (d i : E) (f i) := by
  unfold act
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

lemma encode_act {m n : ℕ} (A : Matrix (Fin m) (Fin n) DiffOp) (f : Fin n → K) :
    act (A.map enc) f = applyMatrix A f := by
  funext i
  simp only [act, Matrix.map_apply, enc, ce_apply, applyMatrix]

lemma decode_act {m n : ℕ} (A : Matrix (Fin m) (Fin n) ops) :
    ∃ Q : Matrix (Fin m) (Fin n) DiffOp, ∀ f, applyMatrix Q f = act A f := by
  classical
  choose q hq using fun i j => enc_surj (A i j)
  let Q : Matrix (Fin m) (Fin n) DiffOp := Matrix.of q
  refine ⟨Q, fun f => ?_⟩
  have hQ : Q.map enc = A := Matrix.ext fun i j => hq i j
  rw [← encode_act, hQ]

end OMA.S_mo_36480

open OMA.S_mo_36480
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_36480.main := by
  classical
  intro n V
  constructor
  · rintro ⟨m,A,hA⟩
    let T := A.map enc
    obtain ⟨u,v,huv⟩ := op_diag_reduce m n T
    obtain ⟨d,hd⟩ := act_diagonal (u.val * T * v.val) huv
    obtain ⟨P,hP⟩ := decode_act v.inv
    obtain ⟨Q,hQ⟩ := decode_act v.val
    refine ⟨P,Q,fun i => LinearMap.ker (d i : E), ?_, ?_, fun i => scalar_fd (d i), ?_⟩
    · intro f
      rw [hQ,hP,← act_mul,v.val_inv,act_one]
    · intro f
      rw [hP,hQ,← act_mul,v.inv_val,act_one]
    · intro f
      rw [hP, hA, ← encode_act]
      change act T f = 0 ↔ ∀ j, (d j : E) (act v.inv f j) = 0
      rw [← hd, ← act_mul, Matrix.mul_assoc (u.val*T) v.val v.inv, v.val_inv, Matrix.mul_one, act_mul]
      constructor
      · intro h
        rw [h, act_zero]
      · intro h
        have hc := congrArg (act u.inv) h
        rw [← act_mul, u.inv_val, act_one, act_zero] at hc
        exact hc
  · rintro ⟨P,Q,W,_,_,hW,hVW⟩
    choose d hd using fun i => scalar_ann (W i) (hW i)
    obtain ⟨A,hA⟩ := decode_act (Matrix.diagonal d * P.map enc)
    refine ⟨n,A,fun f => ?_⟩
    rw [hA, act_mul, encode_act, hVW]
    constructor
    · intro h
      funext i
      rw [act_square_diag]
      change applyMatrix P f i ∈ LinearMap.ker (d i : E)
      rw [hd i]
      exact h i
    · intro h i
      have hi := congrFun h i
      rw [act_square_diag] at hi
      rw [← hd i]
      exact LinearMap.mem_ker.mpr hi