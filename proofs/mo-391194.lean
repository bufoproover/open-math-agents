import OMAStatements.S_mo_391194

namespace OMA.Grid
open Set MvPolynomial TopologicalSpace Topology

abbrev az (k : Type*) [Field k] (σ : Type*) : TopologicalSpace (σ → k) :=
  generateFrom {U | ∃ I : Ideal (MvPolynomial σ k), U = (zeroLocus k I)ᶜ}

local instance {k : Type*} [Field k] {σ : Type*} : TopologicalSpace (σ → k) := az k σ

section
variable {k σ τ : Type*} [Field k]

lemma closedZ (I : Ideal (MvPolynomial σ k)) : IsClosed (zeroLocus k I) :=
  isOpen_compl_iff.mp (isOpen_generateFrom_of_mem ⟨I, rfl⟩)

lemma memZ {S : Set (MvPolynomial σ k)} {x : σ → k} :
    x ∈ zeroLocus k (Ideal.span S) ↔ ∀ p ∈ S, aeval x p = 0 := by
  rw [mem_zeroLocus_iff]
  change Ideal.span S ≤ RingHom.ker (aeval x).toRingHom ↔ _
  rw [Ideal.span_le]
  rfl

lemma unionZ (I J : Ideal (MvPolynomial σ k)) :
    zeroLocus k (I ⊓ J) = zeroLocus k I ∪ zeroLocus k J := by
  apply Subset.antisymm _ (union_subset (zeroLocus_anti_mono inf_le_left) (zeroLocus_anti_mono inf_le_right))
  intro x hx
  by_contra hn
  obtain ⟨hi,hj⟩ := not_or.mp hn
  simp only [mem_zeroLocus_iff, not_forall] at hi hj
  obtain ⟨p, hp, hpx⟩ := hi
  obtain ⟨q, hq, hqx⟩ := hj
  have hh := mem_zeroLocus_iff.mp hx (p*q) ⟨I.mul_mem_right _ hp, J.mul_mem_left _ hq⟩
  rw [map_mul] at hh
  exact (mul_ne_zero hpx hqx) hh

lemma closed_eqZ {S : Set (σ → k)} (hS : IsClosed S) :
    ∃ I : Ideal (MvPolynomial σ k), S = zeroLocus k I := by
  classical
  let G : Set (Set (σ → k)) := {U | ∃ I : Ideal (MvPolynomial σ k), U = (zeroLocus k I)ᶜ}
  suffices ∀ U, GenerateOpen G U → ∃ I : Ideal (MvPolynomial σ k), Uᶜ = zeroLocus k I by
    simpa using this Sᶜ hS.isOpen_compl
  intro U hU
  induction hU with
  | basic s hs =>
    obtain ⟨I, rfl⟩ := hs
    exact ⟨I, compl_compl _⟩
  | univ => exact ⟨⊤, by simp⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨I, hI⟩ := ihs
    obtain ⟨J, hJ⟩ := iht
    exact ⟨I ⊓ J, by rw [compl_inter, hI, hJ, unionZ]⟩
  | sUnion T _ ih =>
    let I (s : T) := (ih s s.property).choose
    have hI (s : T) : (s : Set (σ → k))ᶜ = zeroLocus k (I s) := (ih s s.property).choose_spec
    refine ⟨⨆ s : T, I s, ?_⟩
    apply Subset.antisymm
    · rw [le_zeroLocus_iff_le_vanishingIdeal, iSup_le_iff]
      intro s
      rw [← le_zeroLocus_iff_le_vanishingIdeal, ← hI]
      exact compl_subset_compl.mpr (subset_sUnion_of_mem s.property)
    · intro x hx hx'
      obtain ⟨s, hs, hxs⟩ := mem_sUnion.mp hx'
      have h := zeroLocus_anti_mono (le_iSup I ⟨s, hs⟩) hx
      rw [← hI] at h
      exact h hxs

lemma closed_poly (S : Set (MvPolynomial σ k)) :
    IsClosed {x : σ → k | ∀ p ∈ S, aeval x p = 0} := by
  convert closedZ (Ideal.span S) using 1
  exact Set.ext fun _ => memZ.symm

lemma continuous_poly (f : σ → MvPolynomial τ k) :
    Continuous (fun (x : τ → k) i => aeval x (f i)) := by
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨I,rfl⟩
  change IsOpen ((fun (x : τ → k) i => aeval x (f i)) ⁻¹' (zeroLocus k I)ᶜ)
  rw [preimage_compl]
  apply isOpen_compl_iff.mpr
  let J := Ideal.map (aeval f).toRingHom I
  have he : (fun (x : τ → k) i => aeval x (f i)) ⁻¹' zeroLocus k I = zeroLocus k J := by
    ext x
    have hc : (aeval x).comp (aeval f) = aeval (fun i => aeval x (f i)) := by
      ext i
      simp
    simp only [mem_preimage, mem_zeroLocus_iff, J, ← hc, AlgHom.comp_apply]
    change I ≤ Ideal.comap (aeval f).toRingHom (RingHom.ker (aeval x).toRingHom) ↔
      Ideal.map (aeval f).toRingHom I ≤ RingHom.ker (aeval x).toRingHom
    exact Ideal.map_le_iff_le_comap.symm
  rw [he]
  exact closedZ J

lemma irred_iff {s : Set (σ → k)} : IsIrreducible s ↔ (vanishingIdeal k s).IsPrime := by
  rw [IsIrreducible, Ideal.isPrime_iff, isPreirreducible_iff_isClosed_union_isClosed]
  apply and_congr
  · constructor
    · rintro ⟨x,hx⟩ ht
      have h := (mem_vanishingIdeal_iff.mp (show (1 : MvPolynomial σ k) ∈ vanishingIdeal k s by simp [ht])) x hx
      simp at h
    · intro ht
      by_contra hn
      have he : s = ∅ := not_nonempty_iff_eq_empty.mp hn
      apply ht
      ext p
      simp [he]
  · constructor
    · intro h p q hpq
      let A := zeroLocus k (Ideal.span {p})
      let B := zeroLocus k (Ideal.span {q})
      have hp : s ⊆ A ∪ B := by
        intro x hx
        have hh := mem_vanishingIdeal_iff.mp hpq x hx
        simpa [A, B, zeroLocus_span] using hh
      rcases h A B (closedZ _) (closedZ _) hp with hp | hq
      · exact Or.inl (Ideal.span_le.mp (le_zeroLocus_iff_le_vanishingIdeal.mp hp) (by simp))
      · exact Or.inr (Ideal.span_le.mp (le_zeroLocus_iff_le_vanishingIdeal.mp hq) (by simp))
    · intro h A B hA hB hs
      obtain ⟨I,rfl⟩ := closed_eqZ hA
      obtain ⟨J,rfl⟩ := closed_eqZ hB
      by_contra hn
      obtain ⟨hi,hj⟩ := not_or.mp hn
      rw [le_zeroLocus_iff_le_vanishingIdeal] at hi hj
      change ¬ ∀ p ∈ I, p ∈ vanishingIdeal k s at hi
      change ¬ ∀ q ∈ J, q ∈ vanishingIdeal k s at hj
      push Not at hi hj
      obtain ⟨p,hp,hpn⟩ := hi
      obtain ⟨q,hq,hqn⟩ := hj
      have hh : p*q ∈ vanishingIdeal k s := by
        apply mem_vanishingIdeal_iff.mpr
        intro x hx
        rw [map_mul]
        rcases hs hx with hx | hx
        · rw [mem_zeroLocus_iff.mp hx p hp, zero_mul]
        · rw [mem_zeroLocus_iff.mp hx q hq, mul_zero]
      exact (h hh).elim hpn hqn

variable [IsAlgClosed k] [Finite σ]

noncomputable def zIso : (PrimeSpectrum (MvPolynomial σ k))ᵒᵈ ≃o IrreducibleCloseds (σ → k) := by
  let f : (PrimeSpectrum (MvPolynomial σ k))ᵒᵈ → IrreducibleCloseds (σ → k) := fun P =>
    ⟨zeroLocus k (OrderDual.ofDual P).asIdeal,
      irred_iff.mpr (by rw [vanishingIdeal_zeroLocus_eq_radical, (OrderDual.ofDual P).isPrime.radical]; exact (OrderDual.ofDual P).isPrime),
      closedZ _⟩
  have hr (P Q : (PrimeSpectrum (MvPolynomial σ k))ᵒᵈ) : f P ≤ f Q ↔ P ≤ Q := by
    change zeroLocus k (OrderDual.ofDual P).asIdeal ⊆ zeroLocus k (OrderDual.ofDual Q).asIdeal ↔ _
    rw [le_zeroLocus_iff_le_vanishingIdeal, vanishingIdeal_zeroLocus_eq_radical, (OrderDual.ofDual P).isPrime.radical]
    rfl
  refine { Equiv.ofBijective f ⟨?_, ?_⟩ with map_rel_iff' := hr _ _ }
  · intro P Q h
    exact le_antisymm ((hr P Q).mp h.le) ((hr Q P).mp h.ge)
  · intro Z
    obtain ⟨I,hI⟩ := closed_eqZ Z.isClosed
    have hp := irred_iff.mp Z.isIrreducible
    refine ⟨OrderDual.toDual ⟨_, hp⟩, IrreducibleCloseds.ext ?_⟩
    change zeroLocus k (vanishingIdeal k (Z : Set (σ → k))) = _
    apply Subset.antisymm _ (le_zeroLocus_iff_le_vanishingIdeal.mpr le_rfl)
    rw [hI]
    exact zeroLocus_anti_mono (radical_le_vanishingIdeal_zeroLocus I |>.trans' Ideal.le_radical)

lemma dim_aff : topologicalKrullDim (σ → k) = (Nat.card σ : WithBot ℕ∞) := by
  rw [topologicalKrullDim, ← Order.krullDim_eq_of_orderIso (zIso (k := k) (σ := σ)), Order.krullDim_orderDual]
  change ringKrullDim (MvPolynomial σ k) = _
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

lemma irred_aff : IsIrreducible (Set.univ : Set (σ → k)) := by
  have h : zeroLocus k (⊥ : Ideal (MvPolynomial σ k)) = Set.univ := by simp
  rw [← h, irred_iff, vanishingIdeal_zeroLocus_eq_radical, Ideal.isPrime_bot.radical]
  exact Ideal.isPrime_bot

end

lemma irred_sub_pre {α : Type*} [TopologicalSpace α] {C S : Set α} (hS : IsIrreducible S)
    (hSC : S ⊆ C) : IsIrreducible ((Subtype.val : C → α) ⁻¹' S) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x,hx⟩ := hS.nonempty
    exact ⟨⟨x,hSC hx⟩,hx⟩
  · intro U V hU hV hSU hSV
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨x,hx,hxu,hxv⟩ := hS.isPreirreducible U' V' hU' hV'
      (by obtain ⟨y,hy,h⟩ := hSU; exact ⟨y.val,hy,h⟩)
      (by obtain ⟨y,hy,h⟩ := hSV; exact ⟨y.val,hy,h⟩)
    exact ⟨⟨x,hSC hx⟩,hx,hxu,hxv⟩

lemma dim_of_components {α : Type*} [TopologicalSpace α] {d : WithBot ℕ∞}
    (h : ∀ C ∈ irreducibleComponents α, topologicalKrullDim C ≤ d) :
    topologicalKrullDim α ≤ d := by
  change (⨆ S : LTSeries (IrreducibleCloseds α), (S.length : WithBot ℕ∞)) ≤ d
  apply iSup_le
  intro S
  obtain ⟨C, hC, hSC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ S.last.isIrreducible
  have he (l : Fin (S.length+1)) : (S l : Set α) ⊆ C := by
    have hm : (S l : Set α) ⊆ (S.last : Set α) := S.monotone (Fin.le_last l)
    exact hm.trans hSC
  let f (i : Fin (S.length + 1)) : IrreducibleCloseds C :=
    ⟨Subtype.val ⁻¹' (S i : Set α), irred_sub_pre (S i).isIrreducible (he i),
      (S i).isClosed.preimage continuous_subtype_val⟩
  have hg : StrictMono f := by
    intro i j hij
    obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp (S.strictMono hij)
    have hle' : f i ≤ f j := by
      change Subtype.val ⁻¹' (S i : Set α) ⊆ Subtype.val ⁻¹' (S j : Set α)
      exact preimage_mono (show (S i : Set α) ⊆ (S j : Set α) from hle)
    apply lt_of_le_of_ne hle'
    intro e
    apply hne
    apply IrreducibleCloseds.ext
    ext x
    by_cases hx : x ∈ C
    · exact Set.ext_iff.mp (congrArg (fun t : IrreducibleCloseds C => (t : Set C)) e) ⟨x,hx⟩
    · exact iff_of_false (fun hh => hx (he i hh)) (fun hh => hx (he j hh))
  let T : LTSeries (IrreducibleCloseds C) := ⟨S.length, f, fun i => hg Fin.castSucc_lt_succ⟩
  exact (Order.LTSeries.length_le_krullDim T).trans (h C hC)

lemma dim_sub_mono {α : Type*} [TopologicalSpace α] {A B : Set α} (h : A ⊆ B) :
    topologicalKrullDim A ≤ topologicalKrullDim B := by
  apply (IsInducing.of_comp (f := Set.inclusion h) ?_ continuous_subtype_val ?_).topologicalKrullDim_le
  · exact continuous_subtype_val.subtype_mk _
  · exact IsInducing.subtypeVal

universe u
abbrev K := AlgebraicClosure (ULift.{u} ℚ)

abbrev left {m : ℕ} : Fin m → Fin (m+m) := Fin.castAdd m
abbrev right {m : ℕ} : Fin m → Fin (m+m) := Fin.natAdd m

noncomputable def cube {m : ℕ} (A : Finset (Fin m)) (t : Fin m → K.{u}) : Fin (m+m) → K.{u} :=
  Fin.addCases (fun i => if i ∈ A then 1 else 0) (fun i => if i ∈ A then 0 else t i)

lemma cubeL {m : ℕ} (A : Finset (Fin m)) (t : Fin m → K.{u}) (i : Fin m) :
    cube A t (left i) = if i ∈ A then 1 else 0 := Fin.addCases_left i

lemma cubeR {m : ℕ} (A : Finset (Fin m)) (t : Fin m → K.{u}) (i : Fin m) :
    cube A t (right i) = if i ∈ A then 0 else t i := Fin.addCases_right i

lemma cube_cancel {m : ℕ} (p : MvPolynomial (Fin (m+m)) K.{u}) (hp : p.totalDegree < m)
    (t : Fin m → K.{u}) (hz : ∀ A : Finset (Fin m), A.Nonempty → aeval (cube A t) p = 0) :
    aeval (cube ∅ t) p = 0 := by
  classical
  have hs (A : Finset (Fin m)) : A ≠ ∅ → (-1 : K.{u})^A.card * aeval (cube A t) p = 0 := by
    intro h
    simp [hz A (Finset.nonempty_iff_ne_empty.mpr h)]
  have hsum : ∑ A : Finset (Fin m), (-1 : K.{u})^A.card * aeval (cube A t) p = 0 := by
    conv_lhs =>
      arg 2
      ext A
      rw [← support_sum_monomial_coeff p, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro d hd
    let block : Fin (m+m) → Fin m := Fin.addCases id id
    have hc : (d.support.image block).card < m := calc
      _ ≤ d.support.card := Finset.card_image_le
      _ = ∑ _i ∈ d.support, (1 : ℕ) := by simp
      _ ≤ d.sum (fun _ e => e) := by
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      _ ≤ p.totalDegree := le_totalDegree hd
      _ < m := hp
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin m)), i ∉ d.support.image block := by
      apply Finset.exists_mem_notMem_of_card_lt_card
      simpa using hc
    let toggle (A : Finset (Fin m)) := if i ∈ A then A.erase i else insert i A
    have hinv : Function.Involutive toggle := by
      intro A
      by_cases h : i ∈ A <;> simp [toggle, h, Finset.insert_erase]
    have hsign (A : Finset (Fin m)) : (-1 : K.{u})^(toggle A).card = -((-1 : K.{u})^A.card) := by
      by_cases h : i ∈ A
      · have he : (A.erase i).card + 1 = A.card := by
          rw [← Finset.card_insert_of_notMem (Finset.notMem_erase i A), Finset.insert_erase h]
        simp only [toggle, if_pos h, ← he, pow_succ, mul_neg, mul_one, neg_neg]
      · simp [toggle, h, Finset.card_insert_of_notMem, pow_succ]
    have heav (A : Finset (Fin m)) :
        aeval (cube (toggle A) t) (monomial d (p.coeff d)) = aeval (cube A t) (monomial d (p.coeff d)) := by
      simp only [aeval_monomial, Finsupp.prod]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hn : block j ≠ i := fun h => hi (Finset.mem_image.mpr ⟨j,hj,h⟩)
      refine Fin.addCases (motive := fun j => block j ≠ i →
        cube (toggle A) t j ^ d j = cube A t j ^ d j) ?_ ?_ j hn
      · intro l hl
        have hli : l ≠ i := by simpa only [block, Fin.addCases_left, id_eq] using hl
        simp only [cubeL]
        by_cases h : i ∈ A <;> simp [toggle, h, hli]
      · intro l hl
        have hli : l ≠ i := by simpa only [block, Fin.addCases_right, id_eq] using hl
        simp only [cubeR]
        by_cases h : i ∈ A <;> simp [toggle, h, hli]
    let g (A : Finset (Fin m)) := (-1 : K.{u})^A.card * aeval (cube A t) (monomial d (p.coeff d))
    change ∑ A, g A = 0
    apply Finset.sum_involution (fun A _ => toggle A)
    · intro A _
      simp only [g, hsign, heav, neg_mul, add_neg_cancel]
    · intro A _ _ e
      have he : i ∈ toggle A ↔ i ∈ A := by rw [e]
      by_cases h : i ∈ A <;> simp [toggle, h] at he
    · intros
      exact Finset.mem_univ _
    · intro A _
      exact hinv A
  rw [Finset.sum_eq_single (∅ : Finset (Fin m)) (fun A _ h => hs A h) (by simp)] at hsum
  simpa using hsum

def grid (m : ℕ) : Set (Fin (m+m) → K.{u}) :=
  {x | ∀ i : Fin m, (x (left i) = 0 ∨ x (left i) = 1) ∧ x (left i) * x (right i) = 0}

lemma grid_degree (m : ℕ) : S_mo_391194.DefinedByDegreeLE 2 (grid.{u} m) := by
  let f (i : Fin m) : MvPolynomial (Fin (m+m)) K.{u} := X (left i) * (X (left i) - 1)
  let g (i : Fin m) : MvPolynomial (Fin (m+m)) K.{u} := X (left i) * X (right i)
  refine ⟨range f ∪ range g, ?_, ?_⟩
  · rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · refine (totalDegree_mul _ _).trans ?_
      have h : (X (left i) - 1 : MvPolynomial (Fin (m+m)) K.{u}).totalDegree ≤ 1 := by
        simpa using (totalDegree_sub (X (left i) : MvPolynomial (Fin (m+m)) K.{u}) 1)
      simpa using Nat.add_le_add_left h 1
    · simpa [g] using (totalDegree_mul (X (left i) : MvPolynomial (Fin (m+m)) K.{u}) (X (right i)))
  · ext x
    rw [memZ]
    simp only [mem_union, or_imp, forall_and, forall_mem_range, f, g, map_mul, map_sub, map_one, aeval_X, mul_eq_zero, sub_eq_zero, grid, mem_ofPred_eq]

def slice {m : ℕ} (A : Finset (Fin m)) : Set (Fin (m+m) → K.{u}) :=
  {x | (∀ i, x (left i) = if i ∈ A then 1 else 0) ∧ ∀ i ∈ A, x (right i) = 0}

lemma slice_sub {m : ℕ} (A : Finset (Fin m)) : slice.{u} A ⊆ grid.{u} m := by
  intro x hx i
  have h := hx.1 i
  by_cases hi : i ∈ A
  · rw [if_pos hi] at h
    rw [h, hx.2 i hi, mul_zero]
    exact ⟨Or.inr rfl,rfl⟩
  · rw [if_neg hi] at h
    rw [h, zero_mul]
    exact ⟨Or.inl rfl,rfl⟩

lemma cube_mem {m : ℕ} (A : Finset (Fin m)) (t : Fin m → K.{u}) : cube A t ∈ slice A := by
  exact ⟨cubeL A t, fun i hi => (cubeR A t i).trans (if_pos hi)⟩

lemma grid_cover {m : ℕ} {x : Fin (m+m) → K.{u}} (hx : x ∈ grid m) : ∃ A, x ∈ slice A := by
  classical
  let A : Finset (Fin m) := Finset.univ.filter fun i => x (left i) = 1
  have hA (i : Fin m) : i ∈ A ↔ x (left i) = 1 := by simp [A]
  refine ⟨A, ⟨?_, ?_⟩⟩
  · intro i
    by_cases hi : i ∈ A
    · simp [hi, (hA i).mp hi]
    · simpa [hi] using (hx i).1.resolve_right (fun h => hi ((hA i).mpr h))
  · intro i hi
    simpa [(hA i).mp hi] using (hx i).2

lemma slice_closed {m : ℕ} (A : Finset (Fin m)) : IsClosed (slice.{u} A) := by
  let f (i : Fin m) : MvPolynomial (Fin (m+m)) K.{u} := X (left i) - C (if i ∈ A then 1 else 0)
  let g (i : A) : MvPolynomial (Fin (m+m)) K.{u} := X (right i)
  convert closed_poly (range f ∪ range g) using 1
  ext x
  simp only [slice, mem_ofPred_eq, mem_union, or_imp, forall_and, forall_mem_range,
    f, g, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero, Subtype.forall]

def piece {m : ℕ} (A : Finset (Fin m)) : Set (grid.{u} m) := Subtype.val ⁻¹' slice A

abbrev Free {m : ℕ} (A : Finset (Fin m)) := {i : Fin m // i ∉ A}

noncomputable def pad {m : ℕ} {A : Finset (Fin m)} (t : Free A → K.{u}) (i : Fin m) : K.{u} :=
  if h : i ∉ A then t ⟨i,h⟩ else 0

noncomputable def pieceHomeo {m : ℕ} (A : Finset (Fin m)) : (Free A → K.{u}) ≃ₜ piece.{u} A where
  toFun t := ⟨⟨cube A (pad t), slice_sub A (cube_mem A _)⟩, cube_mem A _⟩
  invFun x i := x.val.val (right i.val)
  left_inv t := by
    funext i
    change cube A (pad t) (right i.val) = _
    rw [cubeR, if_neg i.property]
    simp [pad, i.property]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change cube A (pad (fun i => x.val.val (right i.val))) j = x.val.val j
    have hx : x.val.val ∈ slice A := x.property
    refine Fin.addCases (motive := fun j => cube A (pad (fun i => x.val.val (right i.val))) j = x.val.val j) ?_ ?_ j
    · intro i
      exact (cubeL A _ i).trans (hx.1 i).symm
    · intro i
      rw [cubeR]
      by_cases hi : i ∈ A
      · rw [if_pos hi, hx.2 i hi]
      · simp [pad, hi]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    let f : Fin (m+m) → MvPolynomial (Free A) K.{u} :=
      Fin.addCases (fun i => C (if i ∈ A then 1 else 0)) (fun i => if h : i ∉ A then X ⟨i,h⟩ else 0)
    convert continuous_poly f using 1
    funext t j
    refine Fin.addCases (motive := fun j => cube A (pad t) j = aeval t (f j)) ?_ ?_ j
    · intro i
      rw [cubeL]
      simp only [f, Fin.addCases_left, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    · intro i
      rw [cubeR]
      simp only [f, Fin.addCases_right]
      by_cases hi : i ∈ A <;> simp [pad, hi]
  continuous_invFun := by
    have h : Continuous (fun (x : Fin (m+m) → K.{u}) (i : Free A) => x (right i.val)) := by
      simpa only [aeval_X] using continuous_poly (fun i : Free A => X (right i.val) : Free A → MvPolynomial (Fin (m+m)) K.{u})
    exact h.comp (continuous_subtype_val.comp continuous_subtype_val)

lemma piece_irred {m : ℕ} (A : Finset (Fin m)) : IsIrreducible (piece.{u} A) := by
  let f : (Free A → K.{u}) → grid.{u} m := fun t => (pieceHomeo A t).val
  have h : f '' univ = piece A := by
    ext x
    constructor
    · rintro ⟨t, -, rfl⟩
      exact (pieceHomeo A t).property
    · intro hx
      obtain ⟨t,ht⟩ := (pieceHomeo A).surjective ⟨x,hx⟩
      exact ⟨t, trivial, congrArg Subtype.val ht⟩
  rw [← h]
  exact irred_aff.image f (continuous_subtype_val.comp (pieceHomeo A).continuous).continuousOn

lemma piece_eq {m : ℕ} {A B : Finset (Fin m)} {x : grid.{u} m}
    (hA : x ∈ piece A) (hB : x ∈ piece B) : A = B := by
  ext i
  have h : (if i ∈ A then (1 : K.{u}) else 0) = (if i ∈ B then 1 else 0) :=
    ((show x.val ∈ slice A from hA).1 i).symm.trans ((show x.val ∈ slice B from hB).1 i)
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all

lemma irred_le_piece {m : ℕ} {S : Set (grid.{u} m)} (h : IsIrreducible S) : ∃ A, S ⊆ piece A := by
  classical
  let T := Finset.univ.image (piece.{u} (m := m))
  obtain ⟨Z, hZ, hSZ⟩ := isIrreducible_iff_sUnion_isClosed.mp h T (by
    intro Z hZ
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hZ
    exact (slice_closed A).preimage continuous_subtype_val) (by
    intro x hx
    obtain ⟨A, hA⟩ := grid_cover x.property
    exact mem_sUnion.mpr ⟨piece A, Finset.mem_image.mpr ⟨A, Finset.mem_univ _, rfl⟩, hA⟩)
  obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hZ
  exact ⟨A,hSZ⟩

lemma piece_component {m : ℕ} (A : Finset (Fin m)) : piece.{u} A ∈ irreducibleComponents (grid.{u} m) := by
  refine ⟨piece_irred A, ?_⟩
  intro S hS hAS
  obtain ⟨B, hB⟩ := irred_le_piece hS
  obtain ⟨x,hx⟩ := (piece_irred.{u} A).nonempty
  have e := piece_eq hx (hB (hAS hx))
  exact e ▸ hB

lemma component_eq_piece {m : ℕ} {S : Set (grid.{u} m)} (hS : S ∈ irreducibleComponents (grid.{u} m)) :
    ∃ A, S = piece A := by
  obtain ⟨A,hA⟩ := irred_le_piece hS.1
  exact ⟨A, Subset.antisymm hA (hS.2 (piece_irred A) hA)⟩

lemma piece_dim {m : ℕ} (A : Finset (Fin m)) : topologicalKrullDim (piece.{u} A) = ((m - A.card : ℕ) : WithBot ℕ∞) := by
  rw [← (pieceHomeo A).isHomeomorph.topologicalKrullDim_eq, dim_aff]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp

lemma grid_dim (m : ℕ) : topologicalKrullDim (grid.{u} m) = (m : WithBot ℕ∞) := by
  apply le_antisymm
  · apply dim_of_components
    intro S hS
    obtain ⟨A,rfl⟩ := component_eq_piece hS
    rw [piece_dim]
    exact_mod_cast Nat.sub_le m A.card
  · have h := topologicalKrullDim_subspace_le (grid.{u} m) (piece ∅)
    simpa only [piece_dim, Finset.card_empty, Nat.sub_zero] using h

def low (m : ℕ) : Set (Set (grid.{u} m)) :=
  {S | S ∈ irreducibleComponents (grid.{u} m) ∧ topologicalKrullDim S < topologicalKrullDim (grid.{u} m)}

lemma piece_low {m : ℕ} {A : Finset (Fin m)} (hA : A.Nonempty) : piece.{u} A ∈ low.{u} m := by
  refine ⟨piece_component A, ?_⟩
  rw [piece_dim, grid_dim]
  have hp := Finset.card_pos.mpr hA
  have hm : A.card ≤ m := by simpa using Finset.card_le_univ A
  exact_mod_cast (show m - A.card < m by omega)

lemma slice_dim_top {m : ℕ} : topologicalKrullDim (slice.{u} (∅ : Finset (Fin m))) = (m : WithBot ℕ∞) := by
  let e : piece.{u} (∅ : Finset (Fin m)) ≃ₜ slice.{u} (∅ : Finset (Fin m)) := {
    toFun := fun x => ⟨x.val.val,x.property⟩
    invFun := fun x => ⟨⟨x.val,slice_sub _ x.property⟩,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  rw [← e.isHomeomorph.topologicalKrullDim_eq, piece_dim, Finset.card_empty, Nat.sub_zero]

lemma not_bound (b : ℕ → ℕ) : ¬ S_mo_391194.CanSingleOut.{u} b := by
  classical
  intro h
  let m := b 2 + 1
  have hm : 0 < m := Nat.succ_pos _
  have hlo : (low.{u} m).Nonempty := ⟨_, piece_low (Finset.singleton_nonempty (⟨0,hm⟩ : Fin m))⟩
  obtain ⟨W, hW, hs, hd⟩ := h K.{u} (m+m) 2 (grid.{u} m) (grid_degree m) hlo
  change (Subtype.val : grid.{u} m → _) '' (⋃₀ low.{u} m) ⊆ W ∩ grid.{u} m at hs
  change topologicalKrullDim (W ∩ grid.{u} m : Set (Fin (m+m) → K.{u})) =
    ⨆ S : low.{u} m, topologicalKrullDim S.val at hd
  have htop : slice.{u} (∅ : Finset (Fin m)) ⊆ W ∩ grid.{u} m := by
    intro x hx
    refine ⟨?_, slice_sub _ hx⟩
    have he : cube ∅ (fun i => x (right i)) = x := by
      funext j
      refine Fin.addCases (motive := fun j => cube ∅ (fun i => x (right i)) j = x j) ?_ ?_ j
      · intro i
        exact (cubeL _ _ i).trans (hx.1 i).symm
      · intro i
        rw [cubeR]
        simp
    obtain ⟨S,hS,rfl⟩ := hW
    apply memZ.mpr
    intro p hp
    rw [← he]
    apply cube_cancel p (Nat.lt_succ_of_le (hS p hp))
    intro A hA
    let y := cube A (fun i => x (right i))
    have hy := cube_mem A (fun i => x (right i))
    have hy' : y ∈ zeroLocus K.{u} (Ideal.span S) :=
      (hs ⟨⟨y, slice_sub A hy⟩, mem_sUnion.mpr ⟨piece A, piece_low hA, hy⟩, rfl⟩).1
    exact memZ.mp hy' p hp
  have hbig := dim_sub_mono htop
  rw [slice_dim_top, hd] at hbig
  have hsmall : (⨆ S : low.{u} m, topologicalKrullDim S.val) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
    apply iSup_le
    intro S
    obtain ⟨A, hA⟩ := component_eq_piece S.property.1
    have hp := S.property.2
    change topologicalKrullDim S.val < topologicalKrullDim (grid.{u} m) at hp
    rw [hA, piece_dim, grid_dim] at hp
    rw [hA, piece_dim]
    have hn : m - A.card < m := by exact_mod_cast hp
    exact_mod_cast (show m - A.card ≤ m - 1 by omega)
  have hn : m ≤ m - 1 := by exact_mod_cast hbig.trans hsmall
  omega

end OMA.Grid

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391194.main) := by
  rintro (h | ⟨C, -, h⟩)
  · exact OMA.Grid.not_bound id h
  · exact OMA.Grid.not_bound _ h
