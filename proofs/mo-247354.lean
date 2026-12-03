import OMAStatements.S_mo_247354
import Mathlib.Algebra.Module.Submodule.Union

open MvPolynomial OMA.S_mo_247354
open scoped BigOperators
namespace OMA.P
abbrev H := homogeneousSubmodule (Fin 3) ℂ
noncomputable abbrev M := idealOfVars (Fin 3) ℂ

lemma scale {ι : Type} {n : ℕ} {f : MvPolynomial ι ℂ} (hf : f.IsHomogeneous n) (c : ℂ) (v : ι → ℂ) :
    eval (c • v) f = c^n * eval v f := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw := hf (mem_support_iff.mp ha)
  have hd : a.degree = n := by rwa [Finsupp.degree_eq_weight_one]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hd]
  ring

lemma van (A : Finset PlanePoint) (f : PlanePolynomial) :
    f ∈ pointIdeal A ↔ ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv ∈ A → eval v f = 0 := by
  change (∀ v ∈ {v : Fin 3 → ℂ | ∃ hv : v ≠ 0, Projectivization.mk ℂ v hv ∈ A}, eval v f = 0) ↔ _
  exact ⟨fun h v hv hA => h v ⟨hv,hA⟩, fun h v ⟨hv,hA⟩ => h v hv hA⟩

lemma onReps {ι : Type} (A : Finset PlanePoint) (v : ι → Fin 3 → ℂ)
    (h : ∀ i, v i ≠ 0) (hr : Set.range (fun i => Projectivization.mk ℂ (v i) (h i)) = (↑A : Set PlanePoint))
    {n : ℕ} {f : PlanePolynomial} (hf : f.IsHomogeneous n) :
    f ∈ pointIdeal A ↔ ∀ i, eval (v i) f = 0 := by
  rw [van]
  constructor
  · intro ht i
    apply ht _ (h i)
    change Projectivization.mk ℂ (v i) (h i) ∈ (↑A : Set PlanePoint)
    rw [← hr]
    exact ⟨i, rfl⟩
  · intro ht w hw hA
    have hm : Projectivization.mk ℂ w hw ∈ Set.range (fun i => Projectivization.mk ℂ (v i) (h i)) := by
      rw [hr]; exact hA
    obtain ⟨i, hi⟩ := hm
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ w (v i) hw (h i)).mp hi.symm
    rw [← hc]
    change eval ((c : ℂ) • v i) f = 0
    rw [scale hf, ht i, mul_zero]

lemma hd0 (n : ℕ) : Module.finrank ℂ (H n) = (n + 2).choose 2 := by
  classical
  let T := {a : (Fin 3 →₀ ℕ) | a.degree = n}
  let e : T ≃ Sym (Fin 3) n :=
    { toFun := fun a => ⟨a.val.toMultiset, by
        have h : a.val.degree = n := a.property
        simpa [Finsupp.degree_apply, Finsupp.sum] using h⟩
      invFun := fun a => ⟨a.val.toFinsupp, by
        change a.val.toFinsupp.degree = n
        have h : a.val.card = n := a.property
        simpa [Finsupp.degree_apply] using h⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp) }
  letI : Fintype T := Fintype.ofEquiv _ e.symm
  rw [show H n = _ from homogeneousSubmodule_eq_finsupp_supported _ _ _]
  have ee := AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ) T
  rw [ee.finrank_eq, Module.finrank_finsupp, Fintype.card_congr e, Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin, Module.finrank_self, mul_one]
  rw [show 3 + n - 1 = n + 2 by omega]
  simpa using (Nat.choose_symm (by omega : 2 ≤ n + 2))

lemma projX (f : PlanePolynomial) (i : Fin 3) (n : ℕ) :
    homogeneousComponent (n+1) (X i * f) = X i * homogeneousComponent n f := by
  ext a
  simp only [coeff_homogeneousComponent, coeff_X_mul']
  by_cases hi : i ∈ a.support
  · simp only [hi, if_true]
    have he : a - Finsupp.single i 1 + Finsupp.single i 1 = a := by
      exact tsub_add_cancel_of_le (by simpa [Finsupp.single_le_iff, Finsupp.mem_support_iff] using (show 1 ≤ a i by have := Finsupp.mem_support_iff.mp hi; omega))
    have hd := congrArg Finsupp.degree he
    rw [map_add, Finsupp.degree_single] at hd
    split_ifs <;> simp_all
  · simp [hi]

lemma splitX {n : ℕ} {f : PlanePolynomial} (hf : f.IsHomogeneous (n+1)) :
    ∃ g : Fin 3 → PlanePolynomial, (∀ i, (g i).IsHomogeneous n) ∧ f = ∑ i, X i * g i := by
  have h : f ∈ M := by
    rw [← pow_one M, mem_pow_idealOfVars_iff']
    intro x hx
    exact hf.coeff_eq_zero (by omega)
  change f ∈ Ideal.span (Set.range (X : Fin 3 → PlanePolynomial)) at h
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun PlanePolynomial).mp h
  refine ⟨fun i => homogeneousComponent n (g i), fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hp := congrArg (homogeneousComponent (n+1)) hg
  simp only [smul_eq_mul, map_sum, homogeneousComponent_eq_self hf] at hp
  rw [← hp]
  exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm (g i), projX])

lemma comps (A : Finset PlanePoint) {f : PlanePolynomial} (hf : f ∈ pointIdeal A) (n : ℕ) :
    homogeneousComponent n f ∈ pointIdeal A := by
  rw [van] at hf ⊢
  intro v hv ha
  let p : Polynomial ℂ := ∑ j ∈ Finset.range (f.totalDegree + 1),
    Polynomial.C (eval v (homogeneousComponent j f)) * Polynomial.X ^ j
  have ev (c : ℂ) : p.eval c = eval (c • v) f := by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    conv_rhs => rw [← sum_homogeneousComponent f]
    simp only [map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [scale (homogeneousComponent_isHomogeneous j f), mul_comm])
  have hz : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
    intro c hc
    have hn : c ≠ 0 := fun he => hc.2 (by simpa using he)
    have hh : c • v ≠ 0 := smul_ne_zero hn hv
    have hmk : Projectivization.mk ℂ (c • v) hh = Projectivization.mk ℂ v hv :=
      (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 c hn, rfl⟩
    change p.eval c = 0
    rw [ev]
    exact hf _ hh (hmk ▸ ha)
  by_cases hn : n ≤ f.totalDegree
  · have hc := congrArg (fun p : Polynomial ℂ => p.coeff n) hz
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
    simpa [Finset.mem_range.mpr (Nat.lt_succ_of_le hn)] using hc
  · rw [homogeneousComponent_eq_zero n f (by omega), map_zero]

lemma splitI (A : Finset PlanePoint) {n : ℕ} {f : PlanePolynomial} (hf : f.IsHomogeneous (n+1))
    (hi : f ∈ M * pointIdeal A) : ∃ g : Fin 3 → PlanePolynomial,
    (∀ i, (g i).IsHomogeneous n) ∧ (∀ i, g i ∈ pointIdeal A) ∧ f = ∑ i, X i * g i := by
  classical
  rw [mul_comm, ← Ideal.smul_eq_mul] at hi
  obtain ⟨g, hg, he⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum (pointIdeal A) (X : Fin 3 → PlanePolynomial) f).mp hi
  refine ⟨fun i => homogeneousComponent n (g i), fun i => homogeneousComponent_isHomogeneous _ _, fun i => comps A (hg i) _, ?_⟩
  rw [Finsupp.sum_fintype _ _ (by simp)] at he
  have hp := congrArg (homogeneousComponent (n+1)) he
  simp only [smul_eq_mul, map_sum, homogeneousComponent_eq_self hf] at hp
  rw [← hp]
  exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm (g i), projX])

lemma const {f : PlanePolynomial} (hf : f.IsHomogeneous 0) : f = C (coeff 0 f) := by
  ext a
  by_cases ha : a = 0
  · subst a; simp
  · rw [coeff_C, if_neg (Ne.symm ha), hf.coeff_eq_zero (fun h => ha ((Finsupp.degree_eq_zero_iff a).mp h))]

lemma noZero (A : Finset PlanePoint) (ha : A.Nonempty) {f : PlanePolynomial}
    (hf : f.IsHomogeneous 0) (hi : f ∈ pointIdeal A) : f = 0 := by
  obtain ⟨a, ha⟩ := ha
  have h := (van A f).mp hi a.rep (Projectivization.rep_nonzero a) (by simpa using ha)
  rw [const hf, eval_C] at h
  rw [const hf, h, map_zero]

lemma low (A : Finset PlanePoint) (ha : A.Nonempty) (d : ℕ) (hd : ∀ n ∈ generatorDegrees A, d ≤ n) :
    ∀ n < d, ∀ f : PlanePolynomial, f.IsHomogeneous n → f ∈ pointIdeal A → f = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ => noZero A ha
  | succ n ih =>
    intro hn f hf hi
    have hm : f ∈ M * pointIdeal A := by
      by_contra he
      exact (Nat.not_le_of_lt hn) (hd _ ⟨f, hf, hi, he⟩)
    obtain ⟨g, hg, hgi, rfl⟩ := splitI A hf hm
    simp [fun i => ih (by omega) (g i) (hg i) (hgi i)]

noncomputable def ev {ι : Type} (v : ι → Fin 3 → ℂ) (n : ℕ) : H n →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => (aeval (v i)).toLinearMap.comp (H n).subtype

@[simp] lemma ev_apply {ι : Type} (v : ι → Fin 3 → ℂ) (n : ℕ) (f : H n) (i : ι) :
    ev v n f i = eval (v i) f.val := by simp [ev]

lemma common (A : Finset PlanePoint) : ∃ l : H 1, ∃ v : A → Fin 3 → ℂ,
    ∃ h : ∀ a, v a ≠ 0, Set.range (fun a => Projectivization.mk ℂ (v a) (h a)) = (↑A : Set PlanePoint) ∧
    ∀ a, eval (v a) l.val = 1 := by
  classical
  let w : A → Fin 3 → ℂ := fun a => Projectivization.rep a.val
  let F (a : A) : H 1 →ₗ[ℂ] ℂ := (aeval (w a)).toLinearMap.comp (H 1).subtype
  have hp (a : A) : (F a).ker ≠ ⊤ := by
    intro he
    have h' : w a ≠ 0 := Projectivization.rep_nonzero a.val
    apply h'
    ext i
    have hi : (⟨X i, isHomogeneous_X ℂ i⟩ : H 1) ∈ (F a).ker := he ▸ Submodule.mem_top
    simpa [F] using (LinearMap.mem_ker.mp hi)
  obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun a => (F a).ker) hp
  have hn (a : A) : eval (w a) l.val ≠ 0 := by simpa [F] using hl a
  let v (a : A) := (eval (w a) l.val)⁻¹ • w a
  have hv (a : A) : v a ≠ 0 := smul_ne_zero (inv_ne_zero (hn a)) (Projectivization.rep_nonzero a.val)
  have hm (a : A) : Projectivization.mk ℂ (v a) (hv a) = a.val := by
    rw [← Projectivization.mk_rep a.val]
    exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 _ (inv_ne_zero (hn a)), rfl⟩
  refine ⟨l, v, hv, ?_, ?_⟩
  · simp only [hm]
    exact Subtype.range_coe
  · intro a
    change eval ((eval (w a) l.val)⁻¹ • w a) l.val = 1
    rw [scale l.property, pow_one, inv_mul_cancel₀ (hn a)]

section
variable {ι : Type} {v : ι → Fin 3 → ℂ} {l : H 1}

lemma inc (hl : ∀ a, eval (v a) l.val = 1) (n : ℕ) : (ev v n).range ≤ (ev v (n+1)).range := by
  rintro _ ⟨f, rfl⟩
  refine ⟨⟨l.val * f.val, by simpa [Nat.add_comm] using (show l.val.IsHomogeneous 1 from l.property).mul f.property⟩, ?_⟩
  ext i
  simp [hl i]

lemma step (hl : ∀ a, eval (v a) l.val = 1) (n : ℕ) (he : (ev v n).range = (ev v (n+1)).range) :
    (ev v (n+1)).range = (ev v (n+2)).range := by
  apply le_antisymm (inc hl (n+1))
  rintro _ ⟨f, rfl⟩
  obtain ⟨g, hg, hs⟩ := splitX f.property
  have hh (i : Fin 3) : ev v (n+1) ⟨g i, hg i⟩ ∈ (ev v n).range := by
    rw [he]
    exact ⟨_, rfl⟩
  choose q hq using hh
  refine ⟨⟨∑ i, X i * (q i).val, ?_⟩, ?_⟩
  · apply Submodule.sum_mem
    intro i hi
    simpa [Nat.add_comm] using (isHomogeneous_X ℂ i).mul (q i).property
  · ext a
    simp only [ev_apply, hs, map_sum, map_mul, eval_X]
    exact Finset.sum_congr rfl (fun i _ => by rw [show eval (v a) (q i).val = eval (v a) (g i) from congrFun (hq i) a])

lemma nonGen (hl : ∀ a, eval (v a) l.val = 1) (A : Finset PlanePoint)
    (h : ∀ i, v i ≠ 0) (hrange : Set.range (fun i => Projectivization.mk ℂ (v i) (h i)) = (↑A : Set PlanePoint))
    {n : ℕ} (hn : (ev v n).range = (ev v (n+1)).range) : n+2 ∉ generatorDegrees A := by
  classical
  rintro ⟨f, hf, hI, hG⟩
  obtain ⟨g, hg, he⟩ := splitX hf
  have hh (i : Fin 3) : ev v (n+1) ⟨g i, hg i⟩ ∈ (ev v n).range := by rw [hn]; exact ⟨_, rfl⟩
  choose q hq using hh
  have hq' (i : Fin 3) (a : ι) : eval (v a) (q i).val = eval (v a) (g i) := congrFun (hq i) a
  let r (i : Fin 3) : PlanePolynomial := g i - l.val * (q i).val
  have hh' (i : Fin 3) : (r i).IsHomogeneous (n+1) := by
    apply (hg i).sub
    simpa [Nat.add_comm] using (show l.val.IsHomogeneous 1 from l.property).mul (q i).property
  have hr (i : Fin 3) : r i ∈ pointIdeal A := by
    apply (onReps A v h hrange (hh' i)).mpr
    intro a
    simp [r, hl a, hq' i a]
  let u : PlanePolynomial := ∑ i, X i * (q i).val
  have hu : u.IsHomogeneous (n+1) := by
    change (∑ i, X i * (q i).val) ∈ H (n+1)
    apply Submodule.sum_mem
    intro i hi
    simpa [Nat.add_comm] using (isHomogeneous_X ℂ i).mul (q i).property
  have hui : u ∈ pointIdeal A := by
    apply (onReps A v h hrange hu).mpr
    intro a
    have ha := (onReps A v h hrange hf).mp hI a
    rw [he] at ha
    simpa [u, map_sum, map_mul, hq'] using ha
  have hrad : l.val ∈ M := by
    rw [← pow_one M, mem_pow_idealOfVars_iff']
    intro x hx
    exact (show l.val.IsHomogeneous 1 from l.property).coeff_eq_zero (by omega)
  have hXi (i : Fin 3) : (X i : PlanePolynomial) ∈ M := Ideal.subset_span ⟨i, rfl⟩
  apply hG
  have hf' : f = (∑ i, X i * r i) + l.val * u := by
    dsimp only [u]
    rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [r]; ring)
  rw [hf']
  exact Ideal.add_mem _ (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_mul (hXi i) (hr i)) (Ideal.mul_mem_mul hrad hui)

end

lemma dimstart (A : Finset PlanePoint) (ha : A.Nonempty) {d : ℕ} (hd : IsLeast (generatorDegrees A) d)
    {v : A → Fin 3 → ℂ} (h : ∀ i, v i ≠ 0) (hr : Set.range (fun i => Projectivization.mk ℂ (v i) (h i)) = (↑A : Set PlanePoint)) :
    0 < d ∧ Module.finrank ℂ ((ev v (d-1)).range) = d.choose 2 + d := by
  have hp : 0 < d := by
    by_contra! ht
    have he : d = 0 := by omega
    subst d
    obtain ⟨f, hf, hi, hn⟩ := hd.1
    exact hn (noZero A ha hf hi ▸ Ideal.zero_mem _)
  refine ⟨hp, ?_⟩
  have hi : Function.Injective (ev v (d-1)) := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro f hf
    rw [LinearMap.mem_ker] at hf
    apply (Submodule.mem_bot ℂ).mpr
    apply Subtype.ext
    apply low A ha d hd.2 _ (by omega) _ f.property
    exact (onReps A v h hr f.property).mpr fun a => congrFun hf a
  rw [LinearMap.finrank_range_of_inj hi, hd0, show d - 1 + 2 = d + 1 by omega, Nat.choose_succ_succ]
  simp [Nat.add_comm]

lemma upper (A : Finset PlanePoint) (ha : A.Nonempty) {d k : ℕ} (hd : IsLeast (generatorDegrees A) d)
    (hk : k ∈ generatorDegrees A) : d.choose 2 + d ≤ A.card ∧ k ≤ A.card - d.choose 2 := by
  classical
  obtain ⟨l, v, h, hr, hl⟩ := common A
  obtain ⟨hp, hs⟩ := dimstart A ha hd h hr
  let r (j : ℕ) := Module.finrank ℂ ((ev v j).range)
  have hle (j : ℕ) : r j ≤ A.card := (Submodule.finrank_le _).trans (by simp)
  have hlt (j : ℕ) (hj : j+2 ≤ k) : r j < r (j+1) := by
    apply Submodule.finrank_lt_finrank_of_lt
    apply lt_of_le_of_ne (inc hl j)
    intro he
    have hh (i : ℕ) : (ev v (j+i)).range = (ev v (j+i+1)).range := by
      induction i with
      | zero => simpa using he
      | succ i ih => exact step hl (j+i) ih
    have hbad := nonGen hl A h hr (hh (k-2-j))
    rw [show j + (k - 2 - j) + 2 = k by omega] at hbad
    exact hbad hk
  have hb (i : ℕ) (hi : (d-1)+i+1 ≤ k) : r (d-1) + i ≤ r ((d-1)+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ht := hlt ((d-1)+i) (by omega)
      have hd' := ih (by omega)
      change r (d-1) + (i+1) ≤ r ((d-1)+i+1)
      omega
  have hdk := hd.2 hk
  have h₁ := hb (k-d) (by omega)
  have h₂ := hle ((d-1)+(k-d))
  have h₃ := hle (d-1)
  change r (d-1) = d.choose 2 + d at hs
  omega

lemma chartZero {m n : ℕ} {f : MvPolynomial (Fin (m+1)) ℂ} (hf : f.IsHomogeneous n)
    (hz : ∀ a : Fin m → ℂ, eval (Fin.cons 1 a) f = 0) : f = 0 := by
  apply MvPolynomial.funext
  intro v
  rw [map_zero, ← Fin.cons_self_tail v, eval_eq_eval_mv_eval']
  suffices he : Polynomial.map (eval (Fin.tail v)) ((finSuccEquiv ℂ m) f) = 0 by simp [he]
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
  intro c hc
  have hn : c ≠ 0 := fun h => hc.2 (by simpa using h)
  change Polynomial.eval c _ = 0
  rw [← eval_eq_eval_mv_eval']
  have he : c • Fin.cons 1 (c⁻¹ • Fin.tail v) = Fin.cons c (Fin.tail v) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Pi.smul_apply, smul_eq_mul]
    · simp [Pi.smul_apply, smul_eq_mul, hn]
  rw [← he, scale hf, hz, mul_zero]

lemma basisChart (n b : ℕ) (hd : Module.finrank ℂ (H n) = b) (hpos : 0 < b) :
    ∃ v : Fin b → Fin 3 → ℂ, (∀ i, v i 0 = 1) ∧ Function.Injective v ∧ Function.Bijective (ev v n) := by
  classical
  letI : FiniteDimensional ℂ (H n) := FiniteDimensional.of_finrank_pos (hd ▸ hpos)
  let E (a : Fin 2 → ℂ) : Module.Dual ℂ (H n) := (aeval (Fin.cons 1 a)).toLinearMap.comp (H n).subtype
  have hsp : Submodule.span ℂ (Set.range E) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro f hf
    by_contra! h
    apply hf
    apply Subtype.ext
    exact chartZero f.property (fun a => by simpa [E] using h (E a) ⟨a,rfl⟩)
  obtain ⟨ι, a, hai, ha, hli⟩ := exists_linearIndependent' ℂ E
  letI : Finite ι := hli.finite
  letI : Fintype ι := Fintype.ofFinite _
  let B : Module.Basis ι ℂ (Module.Dual ℂ (H n)) := Module.Basis.mk hli (ha.trans hsp).ge
  have hc : Fintype.card ι = b := by rw [← Module.finrank_eq_card_basis B, Subspace.dual_finrank_eq, hd]
  let e : Fin b ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  let v (i : Fin b) : Fin 3 → ℂ := Fin.cons (1 : ℂ) (a (e i))
  have he : Function.Injective (ev v n) := by
    apply (LinearMap.ker_eq_bot).mp
    apply bot_unique
    intro f hf
    rw [LinearMap.mem_ker] at hf
    apply (Submodule.mem_bot ℂ).mpr
    apply (Module.forall_dual_apply_eq_zero_iff ℂ f).mp
    intro φ
    have hmem : φ ∈ Submodule.span ℂ (Set.range (E ∘ a)) := by rw [ha, hsp]; trivial
    induction hmem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      simpa [v, E] using congrFun hf (e.symm i)
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  refine ⟨v, fun i => rfl, ?_, he, ?_⟩
  · intro i j hij
    exact e.injective (hai (by simpa [v] using congrArg Fin.tail hij))
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hd)).mp he

noncomputable def line (a : ℂ) : Fin 3 → ℂ := Fin.cons 0 (Fin.cons 1 (fun _ => a))
noncomputable def cut : PlanePolynomial →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (Fin.cons 0 (Fin.cons 1 (fun _ => Polynomial.X)))

@[simp] lemma cut_C (c : ℂ) : cut (C c) = Polynomial.C c := by simp [cut]
@[simp] lemma cut_X0 : cut (X 0) = 0 := by simp [cut]
@[simp] lemma cut_X1 : cut (X 1) = 1 := by change cut (X (0 : Fin 2).succ) = _; simp [cut]
@[simp] lemma cut_X2 : cut (X 2) = Polynomial.X := by simp [cut]; rfl
@[simp] lemma line_0 (a : ℂ) : line a 0 = 0 := rfl
@[simp] lemma line_1 (a : ℂ) : line a 1 = 1 := rfl
@[simp] lemma line_2 (a : ℂ) : line a 2 = a := rfl
@[simp] lemma evcut (a : ℂ) (f : PlanePolynomial) : (cut f).eval a = eval (line a) f := by
  change ((Polynomial.evalRingHom a).comp cut) f = _
  suffices h : (Polynomial.evalRingHom a).comp cut = eval (line a) by rw [h]
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; fin_cases i <;> simp

lemma cut_dvd {n : ℕ} {f : PlanePolynomial} (hf : f.IsHomogeneous n) (hc : cut f = 0) : (X 0 : PlanePolynomial) ∣ f := by
  let q := ((finSuccEquiv ℂ 2) f).coeff 0
  have hq : q.IsHomogeneous n := IsHomogeneous.finSuccEquiv_coeff_isHomogeneous hf 0 n (zero_add n)
  have h0 : q = 0 := by
    apply chartZero hq
    intro v
    have hv : (fun _ : Fin 1 => v 0) = v := funext (fun i => by fin_cases i; rfl)
    have he := congrArg (fun p : Polynomial ℂ => p.eval (v 0)) hc
    rw [evcut, line, hv, eval_eq_eval_mv_eval'] at he
    simpa [q, Polynomial.coeff_zero_eq_eval_zero] using he
  apply (map_dvd_iff (finSuccEquiv ℂ 2)).mp
  rw [finSuccEquiv_X_zero, Polynomial.X_dvd_iff]
  exact h0

lemma cut_bound {n : ℕ} {f : PlanePolynomial} (hf : f.IsHomogeneous n) : (cut f).natDegree ≤ n := by
  induction n generalizing f with
  | zero => rw [const hf, cut_C, Polynomial.natDegree_C]
  | succ n ih =>
    obtain ⟨g, hg, rfl⟩ := splitX hf
    rw [map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    rw [map_mul]
    apply (Polynomial.natDegree_mul_le ..).trans
    have hXi : (cut (X i)).natDegree ≤ 1 := by
      fin_cases i
      · change (cut (X 0)).natDegree ≤ 1
        simp
      · change (cut (X 1)).natDegree ≤ 1
        simp
      · change (cut (X 2)).natDegree ≤ 1
        simp
    have hgi := ih (hg i)
    omega

lemma many_roots {t : ℕ} {p : Polynomial ℂ} (ht : p.natDegree < t)
    (hr : ∀ i : Fin t, p.eval (i.val : ℂ) = 0) : p = 0 := by
  classical
  by_contra hp
  let e : Fin t ↪ ℂ := ⟨fun i => (i.val : ℂ), fun i j h => Fin.ext (Nat.cast_injective h)⟩
  have hsub : Finset.univ.map e ⊆ p.roots.toFinset := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hr i))
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le p.roots
  have h3 := Polynomial.card_roots' p
  simp at h1
  omega

lemma sample (d : ℕ) (hd : 0 < d) : ∃ v : Fin (d.choose 2) → Fin 3 → ℂ,
    (∀ i, v i 0 = 1) ∧ Function.Injective v ∧
    (∀ n, n+2 ≤ d → Function.Injective (ev v n)) ∧
    (∀ n, d ≤ n+2 → Function.Surjective (ev v n)) := by
  by_cases h : d = 1
  · subst d
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i j _ => Fin.elim0 i, fun n hn => by omega, ?_⟩
    exact fun n _ y => ⟨0, funext (fun i => Fin.elim0 i)⟩
  · let k := d - 2
    have hk : k + 2 = d := by omega
    have hpos : 0 < d.choose 2 := Nat.choose_pos (by omega)
    obtain ⟨v, hv, hinj, he⟩ := basisChart k (d.choose 2) (by rw [hd0, hk]) hpos
    have lift (n m : ℕ) (hnm : n ≤ m) (f : H n) : ∃ g : H m, ev v m g = ev v n f ∧ (g.val = 0 → f.val = 0) := by
      let g : PlanePolynomial := X 0 ^ (m-n) * f.val
      have hg : g.IsHomogeneous m := by
        have hh := ((isHomogeneous_X ℂ (0 : Fin 3)).pow (m-n)).mul f.property
        simpa only [one_mul, Nat.sub_add_cancel hnm] using hh
      refine ⟨⟨g,hg⟩, ?_, ?_⟩
      · ext i; simp [g, hv i]
      · intro hz
        exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (X_ne_zero _))
    refine ⟨v, hv, hinj, ?_, ?_⟩
    · intro n hn
      apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro f hf
      rw [LinearMap.mem_ker] at hf
      obtain ⟨g, hg, hgz⟩ := lift n k (by omega) f
      have h0 : g = 0 := he.1 (by simp [hg, hf])
      exact (Submodule.mem_bot ℂ).mpr (Subtype.ext (hgz (congrArg Subtype.val h0)))
    · intro n hn y
      obtain ⟨f, hf⟩ := he.2 y
      obtain ⟨g, hg, _⟩ := lift k n (by omega) f
      exact ⟨g, hg.trans hf⟩

lemma joined {b t : ℕ} {v : Fin b → Fin 3 → ℂ} (hv : ∀ i, v i 0 = 1) (hinj : Function.Injective v) :
    ∃ A : Finset PlanePoint, A.card = b+t ∧ ∃ w : ∀ i : Fin b ⊕ Fin t, Sum.elim v (fun j : Fin t => line j.val) i ≠ 0,
    Set.range (fun i => Projectivization.mk ℂ (Sum.elim v (fun j : Fin t => line j.val) i) (w i)) = (↑A : Set PlanePoint) := by
  classical
  let w : Fin b ⊕ Fin t → Fin 3 → ℂ := Sum.elim v (fun j => line j.val)
  have hw : ∀ i, w i ≠ 0 := by
    intro i he
    cases i with
    | inl i => simpa [w, hv i] using congrFun he 0
    | inr i => simpa [w] using congrFun he 1
  let p (i : Fin b ⊕ Fin t) : PlanePoint := Projectivization.mk ℂ (w i) (hw i)
  have hp : Function.Injective p := by
    intro i j he
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ (hw i) (hw j)).mp he
    change (c : ℂ) • w j = w i at hc
    cases i <;> cases j
    · rename_i i j
      have h1 : (c : ℂ) = 1 := by simpa [w, hv i, hv j, Pi.smul_apply] using congrFun hc 0
      rw [h1, one_smul] at hc
      exact congrArg Sum.inl ((hinj hc).symm)
    · rename_i i j
      simpa [w, hv i, Pi.smul_apply] using congrFun hc 0
    · rename_i i j
      have h0 : (c : ℂ) = 0 := by simpa [w, hv j, Pi.smul_apply] using congrFun hc 0
      exact (Units.ne_zero c h0).elim
    · rename_i i j
      have h1 : (c : ℂ) = 1 := by simpa [w, Pi.smul_apply] using congrFun hc 1
      rw [h1, one_smul] at hc
      have h2 : (j.val : ℂ) = i.val := by simpa [w] using congrFun hc 2
      exact congrArg Sum.inr ((Fin.ext (Nat.cast_injective h2)).symm)
  let e : (Fin b ⊕ Fin t) ↪ PlanePoint := ⟨p,hp⟩
  let A := Finset.univ.map e
  refine ⟨A, by simp [A], hw, ?_⟩
  ext x
  simp [A, e, p, w]

set_option maxHeartbeats 1000000 in
lemma high_and_low (d t : ℕ) (hd : 0 < d) (ht : d ≤ t)
    (v : Fin (d.choose 2) → Fin 3 → ℂ) (hv : ∀ i, v i 0 = 1)
    (hin : ∀ n, n+2 ≤ d → Function.Injective (ev v n)) (hsu : ∀ n, d ≤ n+2 → Function.Surjective (ev v n))
    (A : Finset PlanePoint) (hA : A.Nonempty)
    (evI : ∀ {n : ℕ} {f : PlanePolynomial}, f.IsHomogeneous n →
      (f ∈ pointIdeal A ↔ ∀ i : Fin (d.choose 2) ⊕ Fin t, eval (Sum.elim v (fun j : Fin t => line j.val) i) f = 0)) :
    IsLeast (generatorDegrees A) d ∧ t ∈ generatorDegrees A := by
  classical
  have HC {n : ℕ} {f : PlanePolynomial} (hf : f.IsHomogeneous n) (hI : f ∈ pointIdeal A) (hlt : n < t) : cut f = 0 := by
    apply many_roots ((cut_bound hf).trans_lt hlt)
    intro i
    exact (evcut _ _).trans ((evI hf).mp hI (Sum.inr i))
  have hsmall {n : ℕ} {f : PlanePolynomial} (hf : f.IsHomogeneous n) (hI : f ∈ pointIdeal A) (hlt : n < d) : f = 0 := by
    cases n with
    | zero => exact noZero A hA hf hI
    | succ n =>
      obtain ⟨g, hg⟩ := cut_dvd hf (HC hf hI (hlt.trans_le ht))
      have he : f = X 0 * homogeneousComponent n g := by
        conv_lhs => rw [← homogeneousComponent_eq_self hf, hg, projX]
      have hq : (⟨homogeneousComponent n g, homogeneousComponent_isHomogeneous n g⟩ : H n) = 0 := by
        apply hin n (by omega)
        ext i
        have hh := (evI hf).mp hI (Sum.inl i)
        rw [he] at hh
        simpa [hv i] using hh
      rw [he, show homogeneousComponent n g = 0 from congrArg Subtype.val hq, mul_zero]
  have ht' : t - 1 + 1 = t := by omega
  have hd' : d - 1 + 1 = d := by omega
  have hkernel : ∃ f : H (d-1), f ≠ 0 ∧ ev v (d-1) f = 0 := by
    by_contra! hh
    have hi : Function.Injective (ev v (d-1)) := LinearMap.ker_eq_bot.mp (bot_unique fun f hf =>
      (Submodule.mem_bot ℂ).mpr (by by_contra hn; exact hh f hn hf))
    have hle : d.choose 2 + d ≤ d.choose 2 := calc
      d.choose 2 + d = Module.finrank ℂ (H (d-1)) := by
        rw [hd0, show d-1+2 = d+1 by omega, Nat.choose_succ_succ]
        simp [Nat.add_comm]
      _ ≤ Module.finrank ℂ (Fin (d.choose 2) → ℂ) := LinearMap.finrank_le_finrank_of_injective hi
      _ = d.choose 2 := by simp
    omega
  obtain ⟨f, hf, hfz⟩ := hkernel
  let q : PlanePolynomial := X 0 * f.val
  have hq : q.IsHomogeneous d := by
    simpa only [Nat.add_comm 1 (d-1), hd'] using (isHomogeneous_X ℂ (0 : Fin 3)).mul f.property
  have hqI : q ∈ pointIdeal A := by
    apply (evI hq).mpr
    intro i
    cases i with
    | inl i => simpa [q, hv i] using congrFun hfz i
    | inr i => simp [q]
  have hqm : q ∉ M * pointIdeal A := by
    intro hmem
    have hq' : q.IsHomogeneous ((d-1)+1) := hd'.symm ▸ hq
    obtain ⟨g, hg, hgi, he⟩ := splitI A hq' hmem
    have hz : q = 0 := by rw [he]; simp [fun i => hsmall (hg i) (hgi i) (by omega)]
    have hf' : f.val = 0 := (mul_eq_zero.mp hz).resolve_left (X_ne_zero _)
    exact hf (Subtype.ext hf')
  refine ⟨⟨⟨q, hq, hqI, hqm⟩, ?_⟩, ?_⟩
  · intro n hn
    by_contra! hlt
    obtain ⟨z, hzh, hzI, hzm⟩ := hn
    exact hzm (hsmall hzh hzI hlt ▸ Ideal.zero_mem _)
  · let a (i : Fin t) : PlanePolynomial := X 2 - C (i.val : ℂ) * X 1
    let p : PlanePolynomial := ∏ i, a i
    have hp : p.IsHomogeneous t := by
      have hs : (∑ _ : Fin t, (1:ℕ)) = t := by simp
      rw [← hs]
      exact IsHomogeneous.prod Finset.univ a (fun _ => 1) (fun i _ => (isHomogeneous_X ℂ (2 : Fin 3)).sub
        (IsHomogeneous.C_mul (isHomogeneous_X ℂ (1 : Fin 3)) _))
    obtain ⟨u, hu⟩ := hsu (t-1) (by omega) (fun i => eval (v i) p)
    let F : PlanePolynomial := p - X 0 * u.val
    have hF : F.IsHomogeneous t := hp.sub (by
      simpa only [Nat.add_comm 1 (t-1), ht'] using (isHomogeneous_X ℂ (0 : Fin 3)).mul u.property)
    have hFI : F ∈ pointIdeal A := by
      apply (evI hF).mpr
      intro i
      cases i with
      | inl i =>
        have hh : eval (v i) u.val = eval (v i) p := congrFun hu i
        simp [F, hv i, hh]
      | inr i =>
        simp only [Sum.elim_inr, F, map_sub, map_mul, eval_X, line_0, zero_mul, sub_zero]
        change eval (line (i.val : ℂ)) (∏ j, a j) = 0
        rw [map_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [a]
    refine ⟨F, hF, hFI, ?_⟩
    intro hm
    have hF' : F.IsHomogeneous (t-1+1) := ht'.symm ▸ hF
    obtain ⟨g, hg, hgi, he⟩ := splitI A hF' hm
    have hz : cut F = 0 := by rw [he, map_sum]; simp [HC (hg _) (hgi _) (by omega : t-1<t)]
    have hn : (cut F).eval (t : ℂ) ≠ 0 := by
      rw [evcut]
      simp only [F, map_sub, map_mul, eval_X, line_0, zero_mul, sub_zero]
      change eval (line (t : ℂ)) (∏ i, a i) ≠ 0
      rw [map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      have hi : t ≠ i.val := Nat.ne_of_gt i.isLt
      simpa [a, sub_eq_zero] using (show (t : ℂ) ≠ (i.val : ℂ) from fun h => hi (Nat.cast_injective h))
    exact hn (by simp [hz])

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_mo_247354.main := by
  intro s d hs hex
  obtain ⟨B, hB, hBd⟩ := hex
  have hBa : B.Nonempty := Finset.card_pos.mp (hB.symm ▸ hs)
  have hd : 0 < d := by
    obtain ⟨l, v, h, hr, hl⟩ := common B
    exact (dimstart B hBa hBd h hr).1
  have hsd : d.choose 2 + d ≤ s := hB ▸ (upper B hBa hBd hBd.1).1
  let t := s - d.choose 2
  have ht : d ≤ t := by dsimp [t]; omega
  obtain ⟨v, hv, hi, hin, hsu⟩ := sample d hd
  obtain ⟨A, hA, hw, hr⟩ := joined (t := t) hv hi
  have hAs : A.card = s := by rw [hA]; dsimp [t]; omega
  have ha : A.Nonempty := Finset.card_pos.mp (hAs.symm ▸ hs)
  obtain ⟨hAd, hAt⟩ := high_and_low d t hd ht v hv hin hsu A ha (onReps A _ hw hr)
  refine ⟨⟨A, hAs, hAd, hAt, ?_⟩, ?_⟩
  · intro k hk
    exact hAs ▸ (upper A ha hAd hk).2
  · rintro k ⟨C, hC, hCd, hCk⟩
    have hc : C.Nonempty := Finset.card_pos.mp (hC.symm ▸ hs)
    exact hC ▸ (upper C hc hCd hCk.1).2