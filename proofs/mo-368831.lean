import OMAStatements.S_mo_368831
namespace OMA.S_mo_368831
lemma flat_of_two {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (e : S)
    (hs : ∀ s, ∃ a b : R, s = f a + e * f b) (hi : ∀ a b : R, f a + e * f b = 0 → a = 0 ∧ b = 0) : f.Flat := by
  letI : Algebra R S := f.toAlgebra
  let t : R × R →ₗ[R] S := (LinearMap.fst R R R).smulRight (1 : S) + (LinearMap.snd R R R).smulRight e
  have ht (a b : R) : t (a,b) = f a + e * f b := by simp [t, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
  have hi' : Function.Injective t := by
    apply (injective_iff_map_eq_zero t).mpr
    rintro ⟨a,b⟩ h; obtain ⟨rfl,rfl⟩ := hi a b ((ht a b) ▸ h); rfl
  have hs' : Function.Surjective t := by intro s; obtain ⟨a,b,h⟩ := hs s; exact ⟨(a,b),(ht a b).trans h.symm⟩
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective t ⟨hi',hs'⟩).symm
section
open MvPolynomial
open scoped ENat
abbrev P := MvPolynomial (Fin 3) ℂ
lemma poly_sq_flat (j : Fin 3) : let F : P →ₐ[ℂ] P := aeval (fun i => if i=j then X j ^ 2 else X i)
    F.toRingHom.Flat := by
  intro F
  have hX (i : Fin 3) : F (X i) = (if i=j then X j ^ 2 else X i) := aeval_X ..
  have hinj : Function.Injective F := by
    intro a b h
    apply MvPolynomial.funext; intro x
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (x j) (n := 2) (by decide)
    let v := Function.update x j u
    have he : (aeval v).comp F = aeval x := by ext i; rw [AlgHom.comp_apply, hX]; by_cases e : i=j <;> simp [e,v,hu,Function.update]
    exact congrArg (fun s : P => aeval v s) h |> fun e => by simpa only [← AlgHom.comp_apply, he, aeval_eq_eval] using e
  apply flat_of_two _ (X j)
  · intro s
    change ∃ a b : P, s = F a + X j * F b
    induction s using MvPolynomial.induction_on with
    | C c => exact ⟨C c,0,by simp [F]⟩
    | add a b ha hb => obtain ⟨x,y,rfl⟩ := ha; obtain ⟨z,w,rfl⟩ := hb; exact ⟨x+z,y+w, by simp; ring⟩
    | mul_X a i ha =>
      obtain ⟨x,y,rfl⟩ := ha
      by_cases e : i=j
      · subst i; exact ⟨X j * y,x,by rw [map_mul,hX,if_pos rfl]; ring⟩
      · exact ⟨x*X i,y*X i,by simp [hX,e]; ring⟩
  · intro a b h
    change F a + X j * F b = 0 at h
    let N : P →ₐ[ℂ] P := aeval (fun i => if i=j then -X j else X i)
    have hN : N.comp F = F := by ext i; rw [AlgHom.comp_apply, hX]; by_cases e : i=j <;> simp [e,N]
    have h' := congrArg N h
    change N (F a + X j * F b) = N 0 at h'
    simp only [map_add,map_mul,map_zero, ← AlgHom.comp_apply N F,hN] at h'
    have hNj : N (X j) = -X j := by simp [N]
    rw [hNj] at h'
    have ha2 : (2:P) * F a = 0 := by linear_combination h+h'
    have ha := (mul_eq_zero.mp ha2).resolve_left (by norm_num)
    have hb : X j * F b = 0 := by simpa [ha] using h
    exact ⟨hinj (ha.trans F.map_zero.symm), hinj (((mul_eq_zero.mp hb).resolve_left (X_ne_zero _)).trans F.map_zero.symm)⟩
lemma flatp (f : P →ₐ[ℂ] P) (h : ∀ i, f (X i) = (![X 0, X 1 ^ 2, X 2 ^ 2 + X 0 * X 1] : Fin 3 → P) i) : f.toRingHom.Flat := by
  let s (j : Fin 3) : P →ₐ[ℂ] P := aeval (fun i => if i=j then X j ^ 2 else X i)
  let g : P →ₐ[ℂ] P := aeval ![X 0,X 1,X 2 + X 0 * X 1]
  let r : P →ₐ[ℂ] P := aeval ![X 0,X 1,X 2 - X 0 * X 1]
  have hg : Function.Bijective g := by
    have h1 : g.comp r = AlgHom.id ℂ P := by ext i; fin_cases i <;> simp [g,r]
    have h2 : r.comp g = AlgHom.id ℂ P := by ext i; fin_cases i <;> simp [g,r]
    exact ⟨Function.LeftInverse.injective (g := r) fun x => DFunLike.congr_fun h2 x, Function.RightInverse.surjective (g := r) fun x => DFunLike.congr_fun h1 x⟩
  have eq : f = (s 2).comp (g.comp (s 1)) := by ext i; rw [h]; fin_cases i <;> simp [s,g]
  rw [eq]; exact ((poly_sq_flat 1).comp (RingHom.Flat.of_bijective hg)).comp (poly_sq_flat 2)
variable {A : Type} [CommRing A] [Algebra ℂ A]
abbrev ptI (p : A →ₐ[ℂ] ℂ) := RingHom.ker p.toRingHom
def tailP (p : A →ₐ[ℂ] ℂ) (a : A) : ptI p := ⟨a - algebraMap ℂ A (p a), by change p _ = 0; simp⟩
def delta (p : A →ₐ[ℂ] ℂ) (a : A) : (ptI p).Cotangent := (ptI p).toCotangent (tailP p a)
lemma delta_add (p : A →ₐ[ℂ] ℂ) (a b : A) : delta p (a+b) = delta p a + delta p b := by
  unfold delta; rw [← map_add]; congr 1; apply Subtype.ext; simp [tailP]; ring
lemma delta_mul (p : A →ₐ[ℂ] ℂ) (a b : A) : delta p (a*b) = p a • delta p b + p b • delta p a := by
  let l := (ptI p).toCotangent.restrictScalars ℂ
  change l _ = p a • l _ + p b • l _
  rw [← l.map_smul, ← l.map_smul, ← l.map_add]
  apply (Ideal.toCotangent_eq ..).mpr
  have h := Ideal.mul_mem_mul (tailP p a).2 (tailP p b).2
  rw [pow_two]; convert h using 1
  simp [tailP,Algebra.smul_def]; ring
lemma delta_span (p : P →ₐ[ℂ] ℂ) : Submodule.span ℂ (Set.range fun i : Fin 3 => delta p (X i)) = ⊤ := by
  apply top_unique
  intro m ht; clear ht; obtain ⟨⟨a,ha⟩,rfl⟩ := (ptI p).toCotangent_surjective m
  have h : (ptI p).toCotangent ⟨a,ha⟩ = delta p a := by
    apply congrArg (ptI p).toCotangent; apply Subtype.ext; change p a = 0 at ha; simp [tailP,ha]
  rw [h]; clear h ha
  induction a using MvPolynomial.induction_on with
  | C c => have e : delta p (C c) = 0 := by apply (Ideal.toCotangent_eq_zero ..).mpr; simp [tailP]
           rw [e]; exact Submodule.zero_mem _
  | add a b ha hb => rw [delta_add]; exact Submodule.add_mem _ ha hb
  | mul_X a i ha => rw [delta_mul]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)) (Submodule.smul_mem _ _ ha)
lemma liftDelta (p : A →ₐ[ℂ] ℂ) (d : A →ₗ[ℂ] ℂ) (h : ∀ a b : ptI p, d (a.val*b.val) = 0) : ∃ l : (ptI p).Cotangent →ₗ[ℂ] ℂ, ∀ a, l (delta p a) = d ((tailP p a).val) := by
  let D := d.comp ((ptI p).subtype.restrictScalars ℂ)
  have hh (a b : ptI p) : D (a*b) = 0 := h a b
  refine ⟨Ideal.Cotangent.lift D hh, fun a => Ideal.Cotangent.lift_toCotangent ..⟩
lemma exists_part (p : P →ₐ[ℂ] ℂ) (i : Fin 3) : ∃ l : (ptI p).Cotangent →ₗ[ℂ] ℂ, ∀ j : Fin 3, l (delta p (X j)) = if j = i then 1 else 0 := by
  let d := p.toLinearMap.comp (pderiv i).toLinearMap
  have hd (a b : ptI p) : d (a.val*b.val) = 0 := by
    have ha : p a = 0 := a.2
    have hb : p b = 0 := b.2
    change p (pderiv i (a.val * b.val)) = 0
    simp [Derivation.leibniz, smul_eq_mul, ha,hb]
  obtain ⟨l,hl⟩ := liftDelta p d hd
  refine ⟨l, fun j => ?_⟩; rw [hl]
  change p (pderiv i ((X j) - C (p (X j)))) = _
  by_cases h : j=i
  · subst j; simp
  · simp [pderiv_X, h]
lemma rank_test {E : Type} [AddCommGroup E] [Module ℂ E] (v : Fin 3 → E) (c : Fin 3 → ℂ)
    (part : ∀ i, ∃ l : E →ₗ[ℂ] ℂ, ∀ j, l (v j) = if j=i then 1 else 0) :
    let G : Fin 3 → E := ![v 0, c 1 • v 1 + c 1 • v 1, (c 2 • v 2 + c 2 • v 2) + (c 0 • v 1 + c 1 • v 0)]
    let S := Submodule.span ℂ (Set.range G)
    1 ≤ Module.finrank ℂ S ∧ (Module.finrank ℂ S = 1 ↔ ∀ i, c i = 0) := by
  intro G S
  have hm (i : Fin 3) : G i ∈ S := Submodule.subset_span ⟨i,rfl⟩
  have nz : v 0 ≠ 0 := by obtain ⟨l,hl⟩ := part 0; intro h; simpa [h] using hl 0
  let u : S := ⟨v 0,hm 0⟩
  have hu : u ≠ 0 := fun h => nz (congrArg Subtype.val h)
  have : Nontrivial S := ⟨u,0,hu⟩
  have : Module.Finite ℂ S := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range G))
  refine ⟨Module.finrank_pos,?_⟩
  constructor
  · intro h
    have he (i : Fin 3) : ∃ a : ℂ, a • v 0 = G i := by
      obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp h ⟨_,hm i⟩
      exact ⟨a,congrArg Subtype.val ha⟩
    obtain ⟨a,ha⟩ := he 1; obtain ⟨b,hb⟩ := he 2
    obtain ⟨l,hl⟩ := part 1; obtain ⟨k,hk⟩ := part 2
    have h1 := congrArg l ha; have h0 := congrArg l hb; have h2 := congrArg k hb
    simp [G,hl,hk] at h0 h1 h2
    intro i; fin_cases i
    · exact h0.symm
    · change c 1 = 0; linear_combination -h1/2
    · change c 2 = 0; linear_combination -h2/2
  · intro h
    have eq : S = Submodule.span ℂ {v 0} := by
      apply le_antisymm
      · apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; fin_cases i <;> simp [G,h,Submodule.mem_span_singleton_self]
      · apply Submodule.span_le.mpr; rintro _ rfl; exact hm 0
    rw [eq]; exact finrank_span_singleton nz
lemma polyRank (p : P →ₐ[ℂ] ℂ) (f : P →ₐ[ℂ] P) (hX : ∀ i, f (X i) = (![X 0, X 1 ^ 2, X 2 ^ 2 + X 0 * X 1] : Fin 3 → P) i) :
    1 ≤ affineRank f p ∧ (affineRank f p = 1 ↔ ∀ i : Fin 3, p (X i) = 0) := by
  let D := Ideal.mapCotangent (ptI (p.comp f)) (ptI p) f (by intro x hx; exact hx)
  have hD (a : P) : D (delta (p.comp f) a) = delta p (f a) := by
    change (ptI p).toCotangent ⟨f _, _⟩ = _
    congr 1; apply Subtype.ext; simp [tailP]
  let v := fun i : Fin 3 => delta p (X i)
  let c := fun i : Fin 3 => p (X i)
  let G : Fin 3 → (ptI p).Cotangent := ![v 0, c 1 • v 1 + c 1 • v 1, (c 2 • v 2 + c 2 • v 2) + (c 0 • v 1 + c 1 • v 0)]
  have hG (i : Fin 3) : D (delta (p.comp f) (X i)) = G i := by rw [hD,hX]; fin_cases i <;> simp [G,v,c,pow_two,delta_add,delta_mul]
  have e := congrArg (Submodule.map D) (delta_span (p.comp f))
  rw [Submodule.map_span, Submodule.map_top] at e
  have eq : D.range = Submodule.span ℂ (Set.range G) := by
    rw [← e]; congr 1; ext m; constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,(hG i).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,hG i⟩
  have hR : affineRank f p = Module.finrank ℂ (Submodule.span ℂ (Set.range G)) := congrArg (fun S : Submodule ℂ _ => Module.finrank ℂ S) eq
  rw [hR]; exact rank_test v c (exists_part p)
lemma affsingleton (p : A →ₐ[ℂ] ℂ) : affineImageDim {p} ≤ 0 := by
  let J := ⨅ q : ({p} : Set (A →ₐ[ℂ] ℂ)), RingHom.ker q.val.toRingHom
  let f := (Ideal.Quotient.mk J).comp (algebraMap ℂ A)
  change ringKrullDim (A ⧸ J) ≤ 0
  suffices h : Function.Surjective f by simpa using ringKrullDim_le_of_surjective f h
  intro x; obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨p a, Ideal.Quotient.eq.mpr ?_⟩
  apply Ideal.mem_iInf.mpr; rintro ⟨q,hq⟩; obtain rfl : q = p := hq
  change q _ = 0; simp
lemma makeAffine : AffineCounterexample := by
  let f : P →ₐ[ℂ] P := aeval ![X 0,X 1 ^ 2,X 2 ^ 2 + X 0 * X 1]
  have hX (i : Fin 3) : f (X i) = (![X 0, X 1 ^ 2, X 2 ^ 2 + X 0 * X 1] : Fin 3 → P) i := aeval_X ..
  have h (p : P →ₐ[ℂ] ℂ) := polyRank p f hX
  let p : P →ₐ[ℂ] ℂ := aeval (fun _ => 0)
  have eq : {q | affineRank f q = 1} = ({p} : Set (P →ₐ[ℂ] ℂ)) := by
    ext q; change affineRank f q = 1 ↔ q = p; rw [(h q).2]; constructor
    · intro H; ext i; simpa [p] using H i
    · rintro rfl; simp [p]
  have hs : Algebra.Smooth ℂ P := {}
  refine ⟨P,P,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hs,hs,f,1,flatp f hX, ⟨⟨p,(h p).2.mpr (by simp [p])⟩,fun q => (h q).1⟩, ?_⟩
  rw [eq,Set.image_singleton]; exact lt_of_le_of_lt (affsingleton _) (by norm_num)
end

open Filter Topology Manifold
open scoped ContDiff NNReal ENNReal ENat
abbrev V := Fin 3 → ℂ
abbrev W := ℂ × ℂ
abbrev L := W →L[ℂ] W
abbrev U := Fin 3 → L
lemma eval_prod {n : ℕ} (T : Fin n → L) (x : Fin n → ℂ) (v : W) (hv : ∀ i, T i v = x i • v) :
    (List.ofFn T).prod v = (∏ i, x i) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    change T 0 ((List.ofFn fun i : Fin n => T i.succ).prod v) = _
    rw [ih _ (fun i => x i.succ) (fun i => hv i.succ), map_smul, hv, smul_smul, mul_comm]
lemma expand3 {n : ℕ} (P : ContinuousMultilinearMap ℂ (fun _ : Fin n => V) ℂ) (x : V) :
    P (fun _ => x) = ∑ f : Fin n → Fin 3, (∏ i, x (f i)) * P (fun i => Pi.single (f i) 1) := by
  classical
  let e (i : Fin 3) : V := Pi.single i 1
  have hx : x = ∑ i, x i • e i := by ext i; simp [e, Pi.single_apply, Finset.sum_apply]
  calc
    _ = P.toMultilinearMap (fun _ : Fin n => ∑ i, x i • e i) := congrArg (fun v => P (fun _ => v)) hx
    _ = ∑ f : Fin n → Fin 3, P.toMultilinearMap (fun i => x (f i) • e (f i)) := by
      simpa using P.toMultilinearMap.map_sum (fun (_ : Fin n) i => x i • e i)
    _ = _ := by simp only [MultilinearMap.map_smul_univ, smul_eq_mul]; rfl
lemma listprodBound {A : Type} [NormedRing A] [NormOneClass A] {n : ℕ} (t : Fin n → A) : ‖(List.ofFn t).prod‖ ≤ ∏ i, ‖t i‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))
lemma liftGen {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] {n : ℕ}
    (P : ContinuousMultilinearMap ℂ (fun _ : Fin n => V) ℂ) :
    ∃ Q : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin 3 → A) A, ‖Q‖ ≤ (3:ℝ)^n * ‖P‖ ∧
      ∀ X, Q X = ∑ f : Fin n → Fin 3, P (fun i => Pi.single (f i) 1) • (List.ofFn (fun i => X i (f i))).prod := by
  classical
  let a (f : Fin n → Fin 3) := P (fun i => (Pi.single (f i) 1 : V))
  let t (f : Fin n → Fin 3) : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin 3 → A) A := (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n A).compContinuousLinearMap
    (fun i => (ContinuousLinearMap.proj (f i) : (Fin 3 → A) →L[ℂ] A))
  let Q := ∑ f, a f • t f
  have hQ X : Q X = ∑ f : Fin n → Fin 3, a f • (List.ofFn (fun i => X i (f i))).prod := by
    simp [Q, t, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  refine ⟨Q, Q.opNorm_le_bound (by positivity) (fun X => ?_), hQ⟩
  rw [hQ]
  calc
    _ ≤ ∑ f : Fin n → Fin 3, ‖a f • (List.ofFn (fun i => X i (f i))).prod‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n → Fin 3, ‖P‖ * ∏ i, ‖X i‖ := by
      apply Finset.sum_le_sum
      intro f _
      have hu (i : Fin 3) : ‖(Pi.single i 1 : V)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j; by_cases h : j = i <;> simp [Pi.single_apply, h]
      have ha : ‖a f‖ ≤ ‖P‖ := (P.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hu (f i))))
      rw [norm_smul]
      exact mul_le_mul ha ((listprodBound _).trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm _ _))) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]
lemma eigen_term {n : ℕ} (P : ContinuousMultilinearMap ℂ (fun _ : Fin n => V) ℂ) :
    ∃ Q : ContinuousMultilinearMap ℂ (fun _ : Fin n => U) L, ‖Q‖ ≤ (3:ℝ)^n * ‖P‖ ∧ ∀ (X : U) (x : V) (v : W), (∀ i, X i v = x i • v) → Q (fun _ => X) v = P (fun _ => x) • v := by
  obtain ⟨Q,hQ,eQ⟩ := liftGen (A := L) P
  refine ⟨Q,hQ, fun X x v h => ?_⟩
  rw [eQ, ContinuousLinearMap.sum_apply,expand3 P x,Finset.sum_smul]
  apply Finset.sum_congr rfl; intro f _
  rw [ContinuousLinearMap.smul_apply, eval_prod _ (fun i => x (f i)) v (fun i => h (f i)),smul_smul,mul_comm]
lemma lifted_radius {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : FormalMultilinearSeries ℂ E F) (Q : FormalMultilinearSeries ℂ G H) (h : 0 < P.radius)
    (bound : ∀ n, ‖Q n‖ ≤ (3:ℝ)^n * ‖P n‖) : 0 < Q.radius := by
  obtain ⟨C, r, hC, hr, hCr⟩ := P.le_mul_pow_of_radius_pos h
  let s : ℝ≥0 := ⟨(3 * r)⁻¹, by positivity⟩
  have hs : 0 < s := by change 0 < (3*r)⁻¹; positivity
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr hs) (Q.le_radius_of_bound C (fun n => ?_))
  change ‖Q n‖ * ((3*r)⁻¹)^n ≤ C
  calc
    _ ≤ ((3:ℝ)^n * (C*r^n)) * ((3*r)⁻¹)^n := by gcongr <;> first | exact bound _ | exact hCr _ | exact le_trans (bound _) (by gcongr; exact hCr _)
    _ = C := by rw [inv_pow, mul_pow]; field_simp
lemma functional_calc (f : V → ℂ) (p : V) (hf : AnalyticAt ℂ f p) :
    ∃ (F : U → L) (S : Set U) (T : Set V), IsOpen S ∧ 0 ∈ S ∧ T ∈ 𝓝 p ∧
      AnalyticOnNhd ℂ F S ∧ ∀ X ∈ S, ∀ x ∈ T, ∀ v : W, (∀ i, X i v = (x i - p i) • v) → F X v = f x • v := by
  obtain ⟨P,r,hr⟩ := hf
  choose Q hQ eQ using (fun n => eigen_term (P n))
  have h : 0 < FormalMultilinearSeries.radius Q := lifted_radius P Q hr.radius_pos hQ
  let B := Metric.eball (0 : U) (FormalMultilinearSeries.radius Q)
  refine ⟨FormalMultilinearSeries.sum Q, B, Metric.eball p r, Metric.isOpen_eball, Metric.mem_eball_self h, Metric.eball_mem_nhds _ hr.r_pos, ?_, ?_⟩
  · exact (FormalMultilinearSeries.hasFPowerSeriesOnBall Q h).analyticOnNhd
  intro X hX x hx v hv
  have h1 := (ContinuousLinearMap.apply ℂ W v).hasSum (FormalMultilinearSeries.hasSum Q hX)
  have h2 := (hr.hasSum_sub hx).smul_const v
  apply h1.unique
  simpa only [ContinuousLinearMap.apply_apply, fun n => eQ n X (x-p) v hv] using h2

def sq (j : Fin 3) (x : V) := Function.update x j (x j ^ 2)
lemma sq_contDiff (j : Fin 3) : ContDiff ℂ ω (sq j) := by
  rw [contDiff_pi]; intro i
  by_cases e : i = j <;> simp [sq, Function.update, e] <;> fun_prop
lemma branch_split (p : V) (j : Fin 3) (hp : p j = 0) (f : V → ℂ) (hf : AnalyticAt ℂ f p) :
    ∃ a b : V → ℂ, AnalyticAt ℂ a (sq j p) ∧ AnalyticAt ℂ b (sq j p) ∧
      ∀ᶠ x in 𝓝 p, f x = a (sq j x) + x j * b (sq j x) := by
  obtain ⟨F,S,T,hS,h0,hT,hF,he⟩ := functional_calc f p hf
  let A : L := (ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0
  let B : L := (0 : W →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
  let Z (c : ℂ) (y : V) : U := fun i => if i = j then c • A + (y j / c) • B else (y i - p i) • (1 : L)
  have hp' : sq j p = p := by ext i; by_cases e : i = j <;> simp [sq, Function.update, e, hp]
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℂ), Z c p ∈ S := by
    have hc : Continuous (fun c => Z c p) := by
      apply continuous_pi; intro i; by_cases e : i = j <;> simp [Z, hp, e] <;> fun_prop
    apply hc.continuousAt.preimage_mem_nhds
    apply hS.mem_nhds
    convert h0 using 1
    funext i; by_cases e : i=j <;> simp [Z, hp, e] <;> apply ContinuousLinearMap.ext <;> simp
  have hn : ∀ᶠ c in 𝓝[≠] (0 : ℂ), c ≠ 0 := self_mem_nhdsWithin
  obtain ⟨c,hc0,hc⟩ := (Filter.Eventually.and hn (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  have hZ : AnalyticAt ℂ (Z c) p := by
    apply ContDiffAt.analyticAt; apply ContDiff.contDiffAt
    rw [contDiff_pi]; intro i; by_cases e : i = j <;> simp [Z, e, div_eq_mul_inv] <;> fun_prop
  have hFZ : AnalyticAt ℂ (fun y => F (Z c y)) p := (hF _ hc).comp hZ
  let e0 : W := (1,0)
  let e1 : W := (0,1)
  let a (y : V) := ((F (Z c y)) e0).1
  let b (y : V) := ((F (Z c y)) e1).1 / c
  have hab (v : W) : AnalyticAt ℂ (fun y => ((F (Z c y)) v).1) p :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (((ContinuousLinearMap.apply ℂ W v).analyticAt _).comp hFZ)
  rw [hp']
  refine ⟨a,b, hab _, ?_, ?_⟩
  · simpa [b, div_eq_mul_inv, Pi.mul_def] using (hab e1).mul (analyticAt_const (v := c⁻¹))
  have hcont : Tendsto (sq j) (𝓝 p) (𝓝 p) := by simpa only [hp'] using (sq_contDiff j).continuous.continuousAt.tendsto (x := p)
  have hmem := (hZ.continuousAt.tendsto.comp hcont) (hS.mem_nhds hc)
  filter_upwards [hT,hmem] with x hx hX
  let v : W := (1, x j / c)
  have hv (i : Fin 3) : Z c (sq j x) i v = (x i - p i) • v := by
    by_cases e : i = j
    · subst i; apply Prod.ext <;> simp [Z, v, A, B, hp, sq, Function.update, pow_two] <;> field_simp
    · simp [Z, e, sq, Function.update]
  have hh := congrArg Prod.fst (he _ hX _ hx v hv)
  have hv' : v = e0 + (x j / c) • e1 := by simp [v,e0,e1,Prod.smul_mk,Prod.mk_add_mk]
  change ((F (Z c (sq j x))) v).1 = f x * 1 at hh
  rw [hv', map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one] at hh
  dsimp only [a,b]; linear_combination -hh
lemma sq_open (j : Fin 3) : IsOpenMap (sq j) := by
  let F (i : Fin 3) : ℂ → ℂ := if i = j then (· ^ 2) else id
  have e : sq j = Pi.map F := by funext x i; by_cases h : i = j <;> simp [sq, Pi.map, F, Function.update, h]
  rw [e]; apply IsOpenMap.piMap
  · intro i; by_cases h : i = j <;> simp [F,h, IsOpenMap.id, (Complex.isOpenQuotientMap_pow 2).isOpenMap]
  · simp
lemma sq_unique (j : Fin 3) (p : V) (hp : p j = 0) (a b : V → ℂ) (hb : AnalyticAt ℂ b (sq j p))
    (h : ∀ᶠ x in 𝓝 p, a (sq j x) + x j * b (sq j x) = 0) :
    ∀ᶠ y in 𝓝 (sq j p), a y = 0 ∧ b y = 0 := by
  let N (x : V) := Function.update x j (-x j)
  have hN : Tendsto N (𝓝 p) (𝓝 p) := by
    have hc : Continuous N := by apply continuous_pi; intro i; by_cases e : i=j <;> simp [N, Function.update,e] <;> fun_prop
    have he : N p = p := by funext i; by_cases e : i=j <;> simp [N, Function.update,e,hp]
    simpa only [he] using hc.continuousAt.tendsto (x := p)
  have e (x : V) : sq j (N x) = sq j x := by funext i; by_cases e : i=j <;> simp [sq, N, Function.update, e]
  have hh : ∀ᶠ y in 𝓝 (sq j p), a y = 0 ∧ (y j ≠ 0 → b y = 0) := by
    rw [← (sq_open j).map_nhds_eq (sq_contDiff j).continuous.continuousAt, eventually_map]
    filter_upwards [h, hN.eventually h] with x h1 h2
    simp only [e, N, Function.update_self, neg_mul] at h2
    have h3 : x j * b (sq j x) = 0 := by linear_combination (h1-h2)/2
    refine ⟨by linear_combination h1-h3, fun hy => (mul_eq_zero.mp h3).resolve_left ?_⟩
    simpa [sq] using hy
  filter_upwards [hh, hh.eventually_nhds, hb.eventually_continuousAt] with y hy hhy hby
  refine ⟨hy.1, ?_⟩
  by_contra hne
  have hc := hby.eventually_ne hne
  have hm : ∀ᶠ z in 𝓝 y, z j = 0 := by filter_upwards [hhy,hc] with z hz hn; exact not_not.mp (fun h => hn (hz.2 h))
  have hn : ∀ᶠ z : ℂ in 𝓝 (y j), z = 0 := by
    rw [← (isOpenMap_eval j).map_nhds_eq ((continuous_apply j).continuousAt (x := y)), eventually_map]; exact hm
  have h0 : y j = 0 := hn.self_of_nhds
  rw [h0] at hn
  have hc' : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 := self_mem_nhdsWithin
  exact (hc'.and (hn.filter_mono nhdsWithin_le_nhds)).exists.elim fun _ h => h.1 h.2
lemma inverseSQ (j : Fin 3) (p : V) (hp : p j ≠ 0) :
    ∃ g : V → V, AnalyticAt ℂ g (sq j p) ∧ (∀ᶠ x in 𝓝 p, g (sq j x) = x) := by
  let f := fun z : ℂ => z^2
  have hf : AnalyticAt ℂ f (p j) := by dsimp [f]; fun_prop
  have hf' : deriv f (p j) ≠ 0 := by simp [f, deriv_fun_pow, hp]
  let r := hf.hasStrictDerivAt.localInverse _ _ _ hf'
  have hr : AnalyticAt ℂ r (f (p j)) := hf.analyticAt_localInverse hf'
  have hrl : ∀ᶠ z in 𝓝 (p j), r (f z) = z := hf.hasStrictDerivAt.eventually_left_inverse hf'
  let g := fun y : V => Function.update y j (r (y j))
  refine ⟨g, ?_, ?_⟩
  · apply analyticAt_pi_iff.mpr; intro i
    have ha (i : Fin 3) : AnalyticAt ℂ (fun z : V => z i) (sq j p) := (ContinuousLinearMap.proj i : V →L[ℂ] ℂ).analyticAt _
    by_cases e : i = j
    · subst i; change AnalyticAt ℂ (fun z => g z j) (sq j p)
      simp only [g, Function.update_self]
      exact hr.comp_of_eq (ha j) (by simp [sq,f])
    · simpa [g, Function.update_of_ne e] using ha i
  · filter_upwards [(continuous_apply j).continuousAt.tendsto.eventually hrl] with x hx
    funext i; by_cases e : i=j
    · simpa [g,sq,Function.update, e, f] using hx
    · simp [g,sq,Function.update,e]
lemma germ_two (j : Fin 3) (f : V → V) (p : V) (hf : ContMDiff (modelWithCornersSelf ℂ V) (modelWithCornersSelf ℂ V) ω f)
    (hs : ∀ g : V → ℂ, AnalyticAt ℂ g p → ∃ a b : V → ℂ, AnalyticAt ℂ a (f p) ∧ AnalyticAt ℂ b (f p) ∧ ∀ᶠ x in 𝓝 p, g x = a (f x) + x j * b (f x))
    (hi : ∀ a b : V → ℂ, AnalyticAt ℂ b (f p) → (∀ᶠ x in 𝓝 p, a (f x) + x j * b (f x) = 0) → ∀ᶠ y in 𝓝 (f p), a y = 0 ∧ b y = 0) :
    (holomorphicPullback _ _ hf p).Flat := by
  let I := modelWithCornersSelf ℂ V
  have mk (x : V) (g : V → ℂ) (h : AnalyticAt ℂ g x) : (g : Germ (𝓝 x) ℂ) ∈ holomorphicGerms I x :=
    ⟨g,rfl, contMDiffAt_iff_contDiffAt.mpr h.contDiffAt⟩
  let e : holomorphicGerms I p := ⟨((fun x : V => x j) : Germ (𝓝 p) ℂ), mk _ _ ((ContinuousLinearMap.proj j : V →L[ℂ] ℂ).analyticAt _)⟩
  apply flat_of_two _ e
  · rintro ⟨_,g,rfl,hg⟩
    obtain ⟨a,b,ha,hb,h⟩ := hs g (contMDiffAt_iff_contDiffAt.mp hg).analyticAt
    refine ⟨⟨_,mk _ a ha⟩,⟨_,mk _ b hb⟩,Subtype.ext (Germ.coe_eq.mpr h)⟩
  · rintro ⟨_,a,rfl,ha⟩ ⟨_,b,rfl,hb⟩ h
    have H : ∀ᶠ x in 𝓝 p, a (f x) + x j * b (f x) = 0 := Germ.coe_eq.mp (congrArg Subtype.val h)
    have H' := hi _ _ (contMDiffAt_iff_contDiffAt.mp hb).analyticAt H
    exact ⟨Subtype.ext (Germ.coe_eq.mpr (H'.mono fun _ h => h.1)), Subtype.ext (Germ.coe_eq.mpr (H'.mono fun _ h => h.2))⟩
lemma germ_bij (f : V → V) (p : V) (hf : ContMDiff (modelWithCornersSelf ℂ V) (modelWithCornersSelf ℂ V) ω f)
    (ho : IsOpenMap f) (g : V → V) (hg : AnalyticAt ℂ g (f p)) (h : ∀ᶠ x in 𝓝 p, g (f x) = x) : (holomorphicPullback _ _ hf p).Flat := by
  apply RingHom.Flat.of_bijective
  constructor
  · rintro ⟨_,a,rfl,ha⟩ ⟨_,b,rfl,hb⟩ h
    have H : ∀ᶠ x in 𝓝 p, a (f x) = b (f x) := Germ.coe_eq.mp (congrArg Subtype.val h)
    apply Subtype.ext; apply Germ.coe_eq.mpr
    rw [← ho.map_nhds_eq hf.continuous.continuousAt]; exact H
  · rintro ⟨_,a,rfl,ha⟩
    have he : g (f p) = p := h.self_of_nhds
    have ha' : AnalyticAt ℂ a (g (f p)) := by rw [he]; exact (contMDiffAt_iff_contDiffAt.mp ha).analyticAt
    refine ⟨⟨((a ∘ g : V → ℂ) : Germ (𝓝 (f p)) ℂ),a ∘ g, rfl, contMDiffAt_iff_contDiffAt.mpr (ha'.comp hg).contDiffAt⟩, Subtype.ext (Germ.coe_eq.mpr ?_)⟩
    exact h.mono fun x hx => congrArg a hx
lemma comp_flat (f g : V → V) (hf : ContMDiff (modelWithCornersSelf ℂ V) (modelWithCornersSelf ℂ V) ω f) (hg : ContMDiff (modelWithCornersSelf ℂ V) (modelWithCornersSelf ℂ V) ω g) (p : V) (Hf : (holomorphicPullback _ _ hf p).Flat) (Hg : (holomorphicPullback _ _ hg (f p)).Flat) : (holomorphicPullback _ _ (hg.comp hf) p).Flat := by
  have h : holomorphicPullback _ _ (hg.comp hf) p = (holomorphicPullback _ _ hf p).comp (holomorphicPullback _ _ hg (f p)) := by
    ext1 a; rcases a with ⟨_,a,rfl,_⟩; rfl
  rw [h]; exact Hg.comp Hf

def shear (p : V) : V := ![p 0,p 1,p 2 + p 0 * p 1]
def undo (p : V) : V := ![p 0,p 1,p 2 - p 0 * p 1]
def f3 (p : V) : V := ![p 0, p 1 ^ 2, p 2 ^ 2 + p 0 * p 1]
lemma f3_holo : ContMDiff (modelWithCornersSelf ℂ V) (modelWithCornersSelf ℂ V) ω f3 := by
  rw [contMDiff_iff_contDiff, contDiff_pi]; intro i
  fin_cases i <;> simp [f3] <;> fun_prop
lemma f3_flat (p : V) : (holomorphicPullback _ _ f3_holo p).Flat := by
  let I := modelWithCornersSelf ℂ V
  have hs (j : Fin 3) : ContMDiff I I ω (sq j) := contMDiff_iff_contDiff.mpr (sq_contDiff j)
  have Hs (j : Fin 3) (p : V) : (holomorphicPullback _ _ (hs j) p).Flat := by
    by_cases h : p j = 0
    · exact germ_two j (sq j) p (hs j) (branch_split p j h) (sq_unique j p h)
    · obtain ⟨g,hg,h'⟩ := inverseSQ j p h
      exact germ_bij _ _ _ (sq_open j) g hg h'
  have hg : ContMDiff I I ω shear := by rw [contMDiff_iff_contDiff,contDiff_pi]; intro i; fin_cases i <;> simp [shear] <;> fun_prop
  have hr : ContDiff ℂ ω undo := by rw [contDiff_pi]; intro i; fin_cases i <;> simp [undo] <;> fun_prop
  have h1 (p : V) : shear (undo p) = p := by funext i; fin_cases i <;> simp [shear,undo]
  have h2 (p : V) : undo (shear p) = p := by funext i; fin_cases i <;> simp [shear,undo]
  have ho : IsOpenMap shear := by
    intro U hU
    have e : shear '' U = undo ⁻¹' U := by ext x; constructor <;> first | rintro ⟨y,hy,rfl⟩; simpa [h2] | intro hx; exact ⟨undo x,hx,h1 x⟩
    rw [e]; exact hU.preimage hr.continuous
  have Hg (x : V) := germ_bij shear x hg ho undo hr.contDiffAt.analyticAt (Eventually.of_forall h2)
  have he : f3 = sq 1 ∘ (shear ∘ sq 2) := by funext p i; fin_cases i <;> simp [sq,shear,f3,Function.comp_def]
  suffices H : ∀ hh : ContMDiff I I ω f3, (holomorphicPullback _ _ hh p).Flat by exact H f3_holo
  rw [he]; intro hh
  exact comp_flat _ _ (hg.comp (hs 2)) (hs 1) p (comp_flat _ _ (hs 2) hg p (Hs 2 p) (Hg _)) (Hs 1 _)
lemma f3_proper : IsProperMap f3 := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨f3_holo.continuous, ?_⟩
  intro K hK
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_closedBall_lt 1 0
  refine (isCompact_closedBall (0 : V) (r + 1)).of_isClosed_subset (hK.isClosed.preimage f3_holo.continuous) ?_
  intro p hp
  have h : ‖f3 p‖ ≤ r := by simpa using hKr hp
  have hx := (norm_le_pi_norm (f3 p) 0).trans h
  have hy := (norm_le_pi_norm (f3 p) 1).trans h
  have hz := (norm_le_pi_norm (f3 p) 2).trans h
  simp [f3, norm_pow] at hx hy hz
  have hy' : ‖p 1‖ ≤ r := by by_contra! bad; nlinarith [mul_nonneg (sub_nonneg.mpr bad.le) (sub_nonneg.mpr (le_trans hr.le bad.le))]
  have hzz : ‖p 2‖ ^ 2 ≤ r + r*r := calc
    ‖p 2‖ ^ 2 = ‖(p 2 ^ 2 + p 0 * p 1) - p 0 * p 1‖ := by simp
    _ ≤ ‖p 2 ^ 2 + p 0 * p 1‖ + ‖p 0 * p 1‖ := norm_sub_le _ _
    _ ≤ r + r*r := by rw [norm_mul]; gcongr
  simp only [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
  intro i
  fin_cases i <;> simp <;> first | linarith | by_contra! bad; nlinarith [mul_nonneg (sub_nonneg.mpr bad.le) (show 0 ≤ ‖p 2‖ + (r+1) by positivity)]
lemma f3' (p v : V) : (fderiv ℂ f3 p) v = ![v 0, 2 * p 1 * v 1, 2 * p 2 * v 2 + p 0 * v 1 + p 1 * v 0] := by
  let pr (i : Fin 3) : V →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let D := ContinuousLinearMap.pi (R := ℂ) ![pr 0, p 1 • pr 1 + p 1 • pr 1, (p 2 • pr 2 + p 2 • pr 2) + (p 0 • pr 1 + p 1 • pr 0)]
  have h : HasFDerivAt f3 D p := by
    apply hasFDerivAt_pi.mpr
    intro i
    have hh (j : Fin 3) := hasFDerivAt_apply (𝕜 := ℂ) j p
    fin_cases i
    · exact hh 0
    · simpa [D, f3, pr, pow_two, Pi.mul_def] using (hh 1).mul (hh 1)
    · simpa [D, f3, pr, pow_two, Pi.mul_def, Pi.add_def] using ((hh 2).mul (hh 2)).add ((hh 0).mul (hh 1))
  rw [h.fderiv]
  ext i
  fin_cases i <;> simp [D, pr] <;> ring
lemma f3_rank (p : V) : let D := (fderiv ℂ f3 p).toLinearMap
    1 ≤ Module.finrank ℂ D.range ∧ (Module.finrank ℂ D.range = 1 ↔ p = 0) := by
  dsimp only
  let D := (fderiv ℂ f3 p).toLinearMap
  let b (v : V) : D.range := ⟨D v, v, rfl⟩
  let e : V := ![1, 0, 0]
  have nz : b e ≠ 0 := by
    intro h
    have H := congrFun (congrArg Subtype.val h) 0
    change (fderiv ℂ f3 p) e 0 = 0 at H
    simp [f3', e] at H
  have : Nontrivial D.range := ⟨b e, 0, nz⟩
  refine ⟨Module.finrank_pos, ?_⟩
  change Module.finrank ℂ D.range = 1 ↔ _
  rw [finrank_eq_one_iff_of_nonzero' (b e) nz]
  constructor
  · intro h
    have aux (v : V) (hv : v 0 = 0) : (fderiv ℂ f3 p) v = 0 := by
      obtain ⟨c, hc⟩ := h (b v)
      have H := congrArg Subtype.val hc
      change c • (fderiv ℂ f3 p) e = (fderiv ℂ f3 p) v at H
      have hc' := congrFun H 0
      simp [f3', e, hv] at hc'
      simpa [hc'] using H.symm
    have hy := aux ![0, 1, 0] rfl
    have hz := aux ![0, 0, 1] rfl
    have h0 := congrFun hy 2
    have h1 := congrFun hy 1
    have h2 := congrFun hz 2
    simp [f3'] at h0 h1 h2
    funext i; fin_cases i <;> assumption
  · rintro rfl ⟨_, v, rfl⟩
    refine ⟨v 0, Subtype.ext ?_⟩
    change v 0 • (fderiv ℂ f3 0) e = (fderiv ℂ f3 0) v
    funext i; fin_cases i <;> simp [f3', e]
lemma dim_singleton {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
    (I : ModelWithCorners ℂ E E) (x : Y) : analyticImageDim I {x} ≤ 0 := by
  apply iSup_le
  rintro ⟨y, hy⟩
  obtain rfl : y = x := hy
  let R := ↥(holomorphicGerms I y)
  let c : ℂ →+* R := {
    toFun := fun a => ⟨((fun _ : Y => a) : Germ (nhds y) ℂ), fun _ => a, rfl, contMDiffAt_const⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  let J : Ideal R := Ideal.span {g : R | ∃ h : Y → ℂ, (h : Germ (nhds y) ℂ) = g.val ∧ ∀ᶠ z in nhdsWithin y {y}, h z = 0}
  let q := (Ideal.Quotient.mk J).comp c
  suffices h : Function.Surjective q by simpa [q] using ringKrullDim_le_of_surjective q h
  intro b
  obtain ⟨⟨g, h, rfl, hh⟩, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨h y, Ideal.Quotient.eq.mpr (Ideal.subset_span ?_)⟩
  exact ⟨fun z => h y - h z, rfl, by simp⟩
lemma makeProper : ProperCounterexample := by
  let I := modelWithCornersSelf ℂ V
  let rank := fun (t : V →L[ℂ] V) => Module.finrank ℂ t.toLinearMap.range
  let d (p : V) := rank (mfderiv I I f3 p)
  have he (p : V) : d p = rank (fderiv ℂ f3 p) := congrArg rank mfderiv_eq_fderiv
  have h1 (p : V) : 1 ≤ d p := by rw [he]; exact (f3_rank p).1
  have h2 (p : V) : d p = 1 ↔ p = 0 := by rw [he]; exact (f3_rank p).2
  refine ⟨3, 3, V, V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f3, f3_holo, 1, f3_proper, f3_flat, ⟨⟨0,h2 0 |>.mpr rfl⟩,h1⟩, ?_⟩
  change analyticImageDim I (f3 '' {p | d p = 1}) < _
  have eq : {p | d p = 1} = ({0} : Set V) := Set.ext fun p => h2 p
  rw [eq, Set.image_singleton]
  exact lt_of_le_of_lt (dim_singleton _ _) (by norm_num)
end OMA.S_mo_368831

theorem OMA.solution : type_of% @OMA.S_mo_368831.main := by
  exact ⟨OMA.S_mo_368831.makeAffine, OMA.S_mo_368831.makeProper⟩