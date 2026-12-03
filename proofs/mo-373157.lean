import OMAStatements.S_mo_373157

open scoped BigOperators Classical
open OMA.S_mo_373157
namespace YoungProof

abbrev Fib {α ι : Type} (f : α → ι) (i : ι) := {a // f a = i}
abbrev Align {α ι : Type} (f h : α → ι) := {p : Equiv.Perm α // ∀ a, f (p a) = h a}
noncomputable def alignEquiv {α ι : Type} (f h : α → ι) :
    Align f h ≃ (∀ i, Fib h i ≃ Fib f i) where
  toFun p i :=
    { toFun := fun a => ⟨p.val a, (p.prop a).trans a.prop⟩
      invFun := fun a => ⟨p.val.symm a, by rw [← p.prop (p.val.symm a), p.val.apply_symm_apply]; exact a.prop⟩
      left_inv := fun a => Subtype.ext (p.val.symm_apply_apply a)
      right_inv := fun a => Subtype.ext (p.val.apply_symm_apply a) }
  invFun e := ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  left_inv p := by apply Subtype.ext; apply Equiv.ext; intro a; rfl
  right_inv e := by funext i; apply Equiv.ext; rintro ⟨a, rfl⟩; rfl

lemma align_apply {α ι : Type} {f h : α → ι} (e : ∀ i, Fib h i ≃ Fib f i) (k : ι) (a : Fib h k) :
    ((alignEquiv f h).symm e).val a.val = (e k a).val := by
  obtain ⟨a, rfl⟩ := a
  rfl

lemma cardAlign {α ι : Type} [Fintype ι] (f h : α → ι) [Fintype (Align f h)]
    [∀ i, Fintype (Fib f i)] [∀ i, Fintype (Fib h i)] :
    Fintype.card (Align f h) =
      if (∀ i, Fintype.card (Fib f i) = Fintype.card (Fib h i)) then
        ∏ i, (Fintype.card (Fib h i)).factorial
      else 0 := by
  classical
  by_cases H : ∀ i, Fintype.card (Fib f i) = Fintype.card (Fib h i)
  · rw [if_pos H]
    let e (i : ι) := Fintype.equivOfCardEq (H i).symm
    rw [Fintype.card_congr ((alignEquiv f h).trans (Equiv.piCongrRight fun i => Equiv.equivCongr (Equiv.refl _) (e i).symm)), Fintype.card_pi]
    simp [Fintype.card_perm]
  · rw [if_neg H]
    let : IsEmpty (Align f h) := ⟨fun p => H fun i => Fintype.card_congr (((alignEquiv f h) p i).symm)⟩
    exact Fintype.card_eq_zero

lemma sumIte {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] [Fintype (Subtype P)] (f : α → ℤ) :
    (∑ x, if P x then f x else 0) = ∑ x : Subtype P, f x.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun x => by simp) f

lemma signSigma {ι : Type} {β : ι → Type} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (s : ∀ i, Equiv.Perm (β i)) :
    (Equiv.Perm.sign (Equiv.sigmaCongrRight s) : ℤ) = ∏ i, (Equiv.Perm.sign (s i) : ℤ) := by
  classical
  let restr (u : Finset ι) (i : ι) : Equiv.Perm (β i) := if i ∈ u then s i else 1
  have aux (u : Finset ι) : Equiv.Perm.sign (Equiv.sigmaCongrRight (restr u)) = ∏ i ∈ u, Equiv.Perm.sign (s i) := by
    induction u using Finset.induction_on with
    | empty =>
      have h : (Equiv.sigmaCongrRight (restr ∅) : Equiv.Perm (Sigma β)) = 1 := by
        apply Equiv.ext
        rintro ⟨i,x⟩
        change Sigma.mk i (restr ∅ i x) = Sigma.mk i x
        simp [restr]
      simp [h]
    | insert i u hi ih =>
      let e : β i ≃ {x : Sigma β // x.1 = i} :=
        { toFun := fun x => ⟨⟨i,x⟩,rfl⟩
          invFun := fun x => cast (congrArg β x.prop) x.val.2
          left_inv := fun _ => rfl
          right_inv := by rintro ⟨⟨j,x⟩,h⟩; change j = i at h; subst j; rfl }
      have h : (Equiv.sigmaCongrRight (restr (insert i u)) : Equiv.Perm (Sigma β)) =
          (s i).extendDomain e * Equiv.sigmaCongrRight (restr u) := by
        apply Equiv.ext
        rintro ⟨j,x⟩
        change Sigma.mk j (restr (insert i u) j x) = (s i).extendDomain e ⟨j, restr u j x⟩
        by_cases hj : j = i
        · subst j
          simp only [restr, Finset.mem_insert, true_or, if_true, hi, if_false, Equiv.Perm.one_apply]
          exact (Equiv.Perm.extendDomain_apply_image (s i) e x).symm
        · simp only [restr, Finset.mem_insert, hj, false_or]
          symm
          apply Equiv.Perm.extendDomain_apply_not_subtype
          exact hj
      rw [h, map_mul, Equiv.Perm.sign_extendDomain, ih, Finset.prod_insert hi]
  have hr : restr Finset.univ = s := by funext i; simp [restr]
  exact_mod_cast (hr ▸ aux Finset.univ)

abbrev CIndex (μ : YoungDiagram) := Fin (μ.rowLen 0)
abbrev RIndex (μ : YoungDiagram) := Fin (μ.colLen 0)
abbrev Cols (μ : YoungDiagram) := Σ k : CIndex μ, Fin (μ.colLen k.val)
abbrev Fam (μ : YoungDiagram) := ∀ k : CIndex μ, Equiv.Perm (Fin (μ.colLen k.val))

def rowIdx {μ : YoungDiagram} (T : Tableau μ) (a : Fin μ.card) : RIndex μ :=
  ⟨(T.symm a).val.1, (YoungDiagram.mem_iff_lt_colLen.mp (T.symm a).prop).trans_le
    (μ.colLen_anti 0 _ (Nat.zero_le _))⟩

def colCoords {μ : YoungDiagram} (T : Tableau μ) : Fin μ.card ≃ Cols μ :=
  T.symm.trans
    { toFun := fun c => ⟨⟨c.val.2, (YoungDiagram.mem_iff_lt_rowLen.mp c.prop).trans_le
          (μ.rowLen_anti 0 _ (Nat.zero_le _))⟩, ⟨c.val.1, YoungDiagram.mem_iff_lt_colLen.mp c.prop⟩⟩
      invFun := fun c => ⟨(c.2.val, c.1.val), YoungDiagram.mem_iff_lt_colLen.mpr c.2.isLt⟩
      left_inv := by rintro ⟨⟨i,k⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨k,hk⟩,⟨i,hi⟩⟩; rfl }

abbrev colIdx {μ : YoungDiagram} (T : Tableau μ) (a : Fin μ.card) := (colCoords T a).1

noncomputable def colLabel {μ : YoungDiagram} (T : Tableau μ) (k : CIndex μ) :
    Fin (μ.colLen k.val) ≃ Fib (colIdx T) k := by
  let f : Fin (μ.colLen k.val) → Fib (colIdx T) k := fun i =>
    ⟨(colCoords T).symm ⟨k,i⟩, by change ((colCoords T) ((colCoords T).symm ⟨k,i⟩)).1 = k; rw [Equiv.apply_symm_apply]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have h' : (⟨k,i⟩ : Cols μ) = ⟨k,j⟩ := (colCoords T).symm.injective (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
  · intro a
    obtain ⟨b,hb⟩ := a
    cases he : colCoords T b with
    | mk j i =>
      have hk : j = k := by simpa only [colIdx, he] using hb
      subst j
      refine ⟨i, Subtype.ext ?_⟩
      change (colCoords T).symm ⟨k,i⟩ = b
      rw [← he, Equiv.symm_apply_apply]

noncomputable def colPerm {μ : YoungDiagram} (T : Tableau μ) : Fam μ ≃ Align (colIdx T) (colIdx T) :=
  (Equiv.piCongrRight fun k => Equiv.equivCongr (colLabel T k) (colLabel T k)).trans (alignEquiv (colIdx T) (colIdx T)).symm

lemma colPerm_val {μ : YoungDiagram} (T : Tableau μ) (s : Fam μ) :
    (colPerm T s).val = (colCoords T).symm.permCongr (Equiv.sigmaCongrRight s) := by
  apply Equiv.ext
  intro a
  cases he : colCoords T a with
  | mk k i =>
    have ha : (colCoords T).symm ⟨k,i⟩ = a := by rw [← he, Equiv.symm_apply_apply]
    change ((colLabel T k) i).val = a at ha
    rw [← ha]
    unfold colPerm
    rw [Equiv.trans_apply, align_apply]
    change ((colLabel T k) (s k ((colLabel T k).symm ((colLabel T k) i)))).val = _
    rw [Equiv.symm_apply_apply]
    change (colCoords T).symm ⟨k,s k i⟩ = (colCoords T).symm ((Equiv.sigmaCongrRight s) (colCoords T ((colCoords T).symm ⟨k,i⟩)))
    rw [Equiv.apply_symm_apply]
    rfl

noncomputable def columnExp (μ : YoungDiagram) (s : Fam μ) : (ℕ × ℕ) →₀ ℕ :=
  ∑ k : CIndex μ, ∑ i : Fin (μ.colLen k.val), Finsupp.single (((s k) i).val,i.val) 1

lemma prodMono {α : Type} (u : Finset α) (e : α → (ℕ × ℕ) →₀ ℕ) (a : α → ℤ) :
    (∏ i ∈ u, MvPolynomial.monomial (e i) (a i)) =
    MvPolynomial.monomial (∑ i ∈ u, e i) (∏ i ∈ u, a i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    exact MvPolynomial.monomial_mul

lemma detCoeff (μ : YoungDiagram) (e : (ℕ × ℕ) →₀ ℕ) :
    MvPolynomial.coeff e (columnDetProduct μ) = ∑ s : Fam μ,
      if columnExp μ s = e then ∏ k, (Equiv.Perm.sign (s k) : ℤ) else 0 := by
  classical
  unfold columnDetProduct
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [Matrix.det_apply, Matrix.of_apply, Fintype.prod_sum]
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have aux (k : CIndex μ) :
      Equiv.Perm.sign (s k) • (∏ i : Fin (μ.colLen k.val), MvPolynomial.X (((s k) i).val, i.val) : MvPolynomial (ℕ × ℕ) ℤ) =
        MvPolynomial.monomial (∑ i : Fin (μ.colLen k.val), Finsupp.single (((s k) i).val,i.val) 1) (Equiv.Perm.sign (s k) : ℤ) := by
    rw [show (∏ i : Fin (μ.colLen k.val), MvPolynomial.X (((s k) i).val, i.val) : MvPolynomial (ℕ × ℕ) ℤ) = _ from
      prodMono Finset.univ (fun i : Fin (μ.colLen k.val) => Finsupp.single (((s k) i).val,i.val) 1) (fun _ => 1)]
    simp [Units.smul_def, MvPolynomial.smul_monomial]
  simp_rw [aux]
  rw [prodMono, MvPolynomial.coeff_monomial]
  rfl

def pairIdx {μ : YoungDiagram} (T : Tableau μ) (p : Equiv.Perm (Fin μ.card)) (a : Fin μ.card) : RIndex μ × RIndex μ :=
  (rowIdx T (p a), rowIdx T a)

lemma cardPair {μ : YoungDiagram} (T : Tableau μ) (p : Equiv.Perm (Fin μ.card)) (i : RIndex μ × RIndex μ) :
    Fintype.card (Fib (pairIdx T p) i) = overlap T p i.1 i.2 := by
  unfold overlap
  apply Fintype.card_of_subtype
  intro a
  simp [pairIdx, Prod.ext_iff, Fin.ext_iff, rowIdx]

lemma labelExp {μ : YoungDiagram} (T : Tableau μ) (p : Equiv.Perm (Fin μ.card)) :
    (∑ a : Fin μ.card, Finsupp.single ((T.symm (p a)).val.1, (T.symm a).val.1) (1 : ℕ)) = overlapExponents T p := by
  classical
  let f (i : RIndex μ × RIndex μ) := (Finsupp.single (i.1.val, i.2.val) (1 : ℕ) : (ℕ × ℕ) →₀ ℕ)
  change (∑ a, f (pairIdx T p a)) = _
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv (pairIdx T p)), Fintype.sum_sigma]
  trans ∑ i : RIndex μ × RIndex μ, Finsupp.single (i.1.val,i.2.val) (overlap T p i.1 i.2)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Equiv.sigmaFiberEquiv_apply]
    have H (a : Fib (pairIdx T p) i) : pairIdx T p a.val = i := a.prop
    simp_rw [H]
    simp [f, cardPair]
  · simp only [Fintype.sum_prod_type, overlapExponents]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Fin.sum_univ_eq_sum_range]

lemma expAt {μ : YoungDiagram} (T : Tableau μ) (p : Equiv.Perm (Fin μ.card)) (i j : RIndex μ) :
    overlapExponents T p (i.val,j.val) = overlap T p i j := by
  classical
  unfold overlapExponents
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i.val]
  · rw [Finset.sum_eq_single j.val]
    · simp
    · intro b hb hne
      simp [hne]
    · simp [j.isLt]
  · intro b hb hne
    simp [hne]
  · simp [i.isLt]

lemma expIff {μ : YoungDiagram} (T : Tableau μ) (q g : Equiv.Perm (Fin μ.card)) :
    overlapExponents T q = overlapExponents T g ↔
      ∀ i, Fintype.card (Fib (pairIdx T q) i) = Fintype.card (Fib (pairIdx T g) i) := by
  simp only [cardPair]
  constructor
  · intro h i
    rw [← expAt T q i.1 i.2, ← expAt T g i.1 i.2, h]
  · intro h
    unfold overlapExponents
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [h (⟨i, Finset.mem_range.mp hi⟩, ⟨j, Finset.mem_range.mp hj⟩)]

lemma facPair {μ : YoungDiagram} (T : Tableau μ) (g : Equiv.Perm (Fin μ.card)) :
    ((∏ i : RIndex μ × RIndex μ, (Fintype.card (Fib (pairIdx T g) i)).factorial : ℕ) : ℤ) =
    ∏ i ∈ Finset.range (μ.colLen 0), ∏ j ∈ Finset.range (μ.colLen 0), (Nat.factorial (overlap T g i j) : ℤ) := by
  simp only [cardPair, Nat.cast_prod, Fintype.prod_prod_type]
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Fin.prod_univ_eq_prod_range]

lemma colExp_eq {μ : YoungDiagram} (T : Tableau μ) (s : Fam μ) :
    columnExp μ s = overlapExponents T (colPerm T s).val := by
  classical
  unfold columnExp
  let f (b : Cols μ) : (ℕ × ℕ) →₀ ℕ := Finsupp.single ((s b.1 b.2).val, b.2.val) 1
  rw [← Fintype.sum_sigma f, ← Equiv.sum_comp (colCoords T), ← labelExp]
  apply Finset.sum_congr rfl
  intro a ha
  have hh : colCoords T ((colPerm T s).val a) = Equiv.sigmaCongrRight s (colCoords T a) := by
    rw [colPerm_val]
    change colCoords T ((colCoords T).symm _) = _
    exact Equiv.apply_symm_apply _ _
  have H := congrArg (fun b : Cols μ => b.2.val) hh
  change (T.symm ((colPerm T s).val a)).val.1 = ((s (colCoords T a).1) (colCoords T a).2).val at H
  change Finsupp.single (_, (T.symm a).val.1) (1 : ℕ) = Finsupp.single (_, (T.symm a).val.1) (1 : ℕ)
  rw [H]

abbrev RP {μ : YoungDiagram} (T : Tableau μ) (p : Equiv.Perm (Fin μ.card)) :=
  ∀ a, (T.symm (p a)).val.1 = (T.symm a).val.1
abbrev CP {μ : YoungDiagram} (T : Tableau μ) (p : Equiv.Perm (Fin μ.card)) :=
  ∀ a, (T.symm (p a)).val.2 = (T.symm a).val.2

lemma coeffsum {ι G : Type} (u : Finset ι) (f : ι → MonoidAlgebra ℤ G) (g : G) :
    (∑ i ∈ u, f i).coeff g = ∑ i ∈ u, (f i).coeff g := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => simp [Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply]

lemma alg {μ : YoungDiagram} (T : Tableau μ) (g : Equiv.Perm (Fin μ.card)) :
    (rowSum T * signedColumnSum T * rowSum T).coeff g =
    ∑ q : Equiv.Perm (Fin μ.card), if CP T q then
      ∑ r : Equiv.Perm (Fin μ.card),
        if RP T r ∧ ∀ a, (T.symm (q (r a))).val.1 = (T.symm (g a)).val.1 then
          (Equiv.Perm.sign q : ℤ) else 0
    else 0 := by
  classical
  unfold rowSum signedColumnSum
  simp only [Finset.sum_mul, Finset.mul_sum, coeffsum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hq' : CP T q
  · simp only [if_pos hq']
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hr' : RP T r
    · simp only [if_pos hr']
      let b := g * r⁻¹ * q⁻¹
      have hb (p : Equiv.Perm (Fin μ.card)) : p * q * r = g ↔ p = b := by
        constructor <;> intro h
        · dsimp [b]; rw [← h]; simp [mul_assoc]
        · rw [h]; simp [b, mul_assoc]
      have hbr : RP T b ↔ ∀ a, (T.symm (q (r a))).val.1 = (T.symm (g a)).val.1 := by
        have h : b * q * r = g := (hb b).2 rfl
        constructor
        · intro hp a
          simpa only [← h, Equiv.Perm.mul_apply] using (hp (q (r a))).symm
        · intro hp a
          simpa only [← h, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using
            (hp (r.symm (q.symm a))).symm
      rw [Finset.sum_eq_single b]
      · by_cases hp : RP T b
        · simp [hp, hr', hbr.mp hp, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, (hb b).2 rfl]
        · simp [hp, mt hbr.mpr hp]
      · intro p hp hne
        by_cases hp' : RP T p <;> simp [hp', MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, Ne.symm ((hb p).not.mpr hne)]
      · simp
    · simp [hr']
  · simp [hq']

lemma innerCount {μ : YoungDiagram} (T : Tableau μ) (g q : Equiv.Perm (Fin μ.card)) :
    (∑ r : Equiv.Perm (Fin μ.card),
        if RP T r ∧ ∀ a, (T.symm (q (r a))).val.1 = (T.symm (g a)).val.1 then
          (Equiv.Perm.sign q : ℤ) else 0) =
    (if overlapExponents T q = overlapExponents T g then
      (∏ i ∈ Finset.range (μ.colLen 0), ∏ j ∈ Finset.range (μ.colLen 0), (Nat.factorial (overlap T g i j) : ℤ)) * (Equiv.Perm.sign q : ℤ)
      else 0) := by
  classical
  have h (r : Equiv.Perm (Fin μ.card)) :
      (RP T r ∧ ∀ a, (T.symm (q (r a))).val.1 = (T.symm (g a)).val.1) ↔
      (∀ a, pairIdx T q (r a) = pairIdx T g a) := by
    simp only [RP, pairIdx, Prod.mk.injEq, Fin.ext_iff, rowIdx]
    exact ⟨fun h a => ⟨h.2 a, h.1 a⟩, fun h => ⟨fun a => (h a).2, fun a => (h a).1⟩⟩
  simp only [h]
  rw [sumIte]
  change (∑ _ : Align (pairIdx T q) (pairIdx T g), (Equiv.Perm.sign q : ℤ)) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardAlign (pairIdx T q) (pairIdx T g)]
  by_cases he : overlapExponents T q = overlapExponents T g
  · rw [if_pos he, if_pos ((expIff T q g).mp he), facPair]
  · rw [if_neg he, if_neg (mt (expIff T q g).mpr he)]
    simp
end YoungProof

open YoungProof

theorem OMA.solution : type_of% @OMA.S_mo_373157.main := by
  classical
  intro μ T g
  rw [alg, detCoeff]
  simp_rw [innerCount]
  let K : ℤ := ∏ i ∈ Finset.range (μ.colLen 0), ∏ j ∈ Finset.range (μ.colLen 0), (Nat.factorial (overlap T g i j) : ℤ)
  have hc (q : Equiv.Perm (Fin μ.card)) : CP T q ↔ ∀ a, colIdx T (q a) = colIdx T a := by
    constructor <;> intro h a
    · exact Fin.ext (h a)
    · exact congrArg Fin.val (h a)
  simp only [hc]
  rw [sumIte]
  change (∑ q : Align (colIdx T) (colIdx T), if overlapExponents T q.val = overlapExponents T g then
      K * (Equiv.Perm.sign q.val : ℤ) else 0) = _
  rw [← Equiv.sum_comp (colPerm T), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [colExp_eq T s]
  split_ifs
  · rw [colPerm_val, Equiv.Perm.sign_permCongr, signSigma s]
  · simp
