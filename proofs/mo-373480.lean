import OMAStatements.S_mo_373480

namespace OMA.S_mo_373480

open MvPolynomial
open scoped BigOperators

variable {n : ℕ}

def Jet (d : ℕ) (p q : B n) : Prop :=
  ∀ m : Fin n →₀ ℕ, Finsupp.degree m ≤ d → coeff m p = coeff m q

lemma jet_add {d : ℕ} {p q r s : B n} (h : Jet d p q) (h' : Jet d r s) :
    Jet d (p + r) (q + s) := by
  intro m hm
  simp only [coeff_add, h m hm, h' m hm]

lemma jet_mul {d : ℕ} {p q r s : B n} (h : Jet d p q) (h' : Jet d r s) :
    Jet d (p * r) (q * s) := by
  classical
  intro m hm
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have e := congrArg (fun x : Fin n →₀ ℕ => Finsupp.degree x)
    (Finset.HasAntidiagonal.mem_antidiagonal.mp ha)
  rw [map_add] at e
  rw [h a.1 (by omega), h' a.2 (by omega)]

lemma jet_sum {ι : Type*} (s : Finset ι) {d : ℕ} {p q : ι → B n}
    (h : ∀ i ∈ s, Jet d (p i) (q i)) : Jet d (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  intro m hm
  simp only [coeff_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi m hm

lemma jet_eval {σ π : Aut n} {d : ℕ} (h : ∀ i, Jet d (σ (X i)) (π (X i)))
    (p : B n) : Jet d (σ p) (π p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    change Jet d (σ (algebraMap K (B n) a)) (π (algebraMap K (B n) a))
    rw [σ.commutes, π.commutes]
    exact fun _ _ => rfl
  | add p q hp hq => simpa only [map_add] using jet_add hp hq
  | mul_X p i hp => simpa only [map_mul] using jet_mul hp (h i)

lemma range_iff_coeff (p : B n) : p ∈ Set.range (inclusion n) ↔
    ∀ m : Fin n →₀ ℕ, coeff m p ∈ Set.range (algebraMap (Polynomial ℂ) K) := by
  classical
  constructor
  · rintro ⟨q, rfl⟩ m
    exact ⟨coeff m q, (coeff_map _ _ _).symm⟩
  · intro h
    choose a ha using h
    refine ⟨∑ m ∈ p.support, monomial m (a m), ?_⟩
    unfold inclusion
    simp only [map_sum, map_monomial, ha, support_sum_monomial_coeff]

lemma deriv_formula (D : Derivation K (B n) (B n)) (p : B n) :
    D p = ∑ i : Fin n, D (X i) * pderiv i p := by
  classical
  let E : Derivation K (B n) (B n) := ∑ i : Fin n, D (X i) • pderiv i
  have hE (q : B n) : E q = ∑ i : Fin n, D (X i) * pderiv i q := by
    let L : Derivation K (B n) (B n) →+ B n :=
      { toFun := fun F => F q, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change L (∑ i : Fin n, D (X i) • pderiv i) = _
    rw [map_sum]
    rfl
  have he : D = E := by
    apply derivation_ext
    intro j
    rw [hE]
    simp [pderiv_X, Pi.single_apply, mul_ite]
  exact (congrArg (fun F : Derivation K (B n) (B n) => F p) he).trans (hE p)

lemma jet_deriv (D : Derivation K (B n) (B n)) {d : ℕ} {p q : B n}
    (h : Jet (d + 1) p q) : Jet d (D p) (D q) := by
  rw [deriv_formula D p, deriv_formula D q]
  apply jet_sum
  intro i _
  apply jet_mul (fun _ _ => rfl)
  intro m hm
  rw [coeff_pderiv, coeff_pderiv, h]
  simpa only [map_add, Finsupp.degree_single] using Nat.add_le_add_right hm 1

noncomputable def pushDer (σ : Aut n) (D : Derivation K (B n) (B n)) :
    Derivation K (B n) (B n) where
  toLinearMap := σ.toLinearMap.comp (D.toLinearMap.comp σ.symm.toLinearMap)
  map_one_eq_zero' := by
    change σ (D (σ.symm 1)) = 0
    simp
  leibniz' a b := by
    change σ (D (σ.symm (a * b))) = a * σ (D (σ.symm b)) + b * σ (D (σ.symm a))
    simp [D.leibniz, smul_eq_mul]

lemma jet_pushDer {σ π : Aut n} (D : Derivation K (B n) (B n)) {d : ℕ}
    (h : ∀ i, Jet (d + 1) (σ (X i)) (π (X i))) (i : Fin n) :
    Jet d (σ (D (σ.symm (X i)))) (π (D (π.symm (X i)))) := by
  let q := π.symm (X i)
  have hq := jet_eval h q
  have e : π q = X i := π.apply_symm_apply _
  rw [e] at hq
  have h₁ := jet_deriv (pushDer σ D) hq
  have h₂ := jet_eval h (D q)
  intro m hm
  have h₃ := h₁ m hm
  change coeff m (σ (D (σ.symm (σ q)))) = coeff m (σ (D (σ.symm (X i)))) at h₃
  rw [σ.symm_apply_apply] at h₃
  exact h₃.symm.trans (h₂ m (Nat.le_succ_of_le hm))

def jetBall (π : Aut n) (d : ℕ) : Set (Aut n) :=
  {σ | ∀ i, Jet d (σ (X i)) (π (X i))}

lemma jetBall_open (π : Aut n) (d : ℕ) :
    @IsOpen (Aut n) (powerSeriesTopology n) (jetBall π d) := by
  apply TopologicalSpace.GenerateOpen.basic
  exact ⟨π, d, rfl⟩

lemma closed_of_jets {ι : Type*} (F : ι → Aut n → B n)
    (h : ∀ π d, ∃ e, ∀ σ ∈ jetBall π e, ∀ i, Jet d (F i σ) (F i π)) :
    @IsClosed (Aut n) (powerSeriesTopology n)
      {π | ∀ i, F i π ∈ Set.range (inclusion n)} := by
  classical
  let _ : TopologicalSpace (Aut n) := powerSeriesTopology n
  refine ⟨isOpen_iff_forall_mem_open.mpr ?_⟩
  intro π hp
  change ¬ ∀ i, F i π ∈ Set.range (inclusion n) at hp
  simp only [range_iff_coeff] at hp
  push Not at hp
  obtain ⟨i, m, hm⟩ := hp
  obtain ⟨e, he⟩ := h π (Finsupp.degree m)
  refine ⟨jetBall π e, ?_, jetBall_open π e, fun _ _ _ => rfl⟩
  intro σ hs hσ
  change ∀ j, F j σ ∈ Set.range (inclusion n) at hσ
  apply hm
  rw [← he σ hs i m le_rfl]
  exact (range_iff_coeff _).mp (hσ i) m

end OMA.S_mo_373480

open OMA.S_mo_373480

theorem OMA.solution : type_of% @OMA.S_mo_373480.main := by
  intro n
  constructor
  · intro f
    have h := closed_of_jets (fun (_ : Unit) (π : Aut n) => π f)
      (fun _ d => ⟨d, fun _ hs _ => jet_eval hs f⟩)
    have e : {π : Aut n | ∀ _ : Unit, π f ∈ Set.range (inclusion n)} =
        {π : Aut n | π f ∈ Set.range (inclusion n)} := by
      ext π
      exact ⟨fun h => h (), fun h _ => h⟩
    rwa [← e]
  · intro D
    exact closed_of_jets (fun i (π : Aut n) => π (D (π.symm (MvPolynomial.X i))))
      (fun _ d => ⟨d + 1, fun _ hs i => jet_pushDer D hs i⟩)
