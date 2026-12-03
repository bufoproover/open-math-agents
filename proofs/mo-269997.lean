import OMAStatements.S_mo_269997

namespace OMA.S_mo_269997
open Finset

lemma uniq_pow_gap {i j k l : ℕ} (hij : i < j) (hkl : k < l)
    (h : (2 : ℝ)^j - 2^i = 2^l - 2^k) : i = k ∧ j = l := by
  have aux : ∀ {a b c : ℕ}, a ≤ c → b ≤ c → (2 : ℝ)^b ≤ 2^(c+1) - 2^a := by
    intro a b c hac hbc
    rw [pow_succ]
    have h₁ : (2 : ℝ)^a ≤ 2^c := pow_le_pow_right₀ (by norm_num) hac
    have h₂ : (2 : ℝ)^b ≤ 2^c := pow_le_pow_right₀ (by norm_num) hbc
    linarith
  have hjl : j = l := by
    rcases lt_trichotomy j l with H | H | H
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      have := aux (by omega : k ≤ c) (by omega : j ≤ c)
      change (2 : ℝ)^j - 2^i = 2^(c+1) - 2^k at h
      linarith [show (0 : ℝ) < 2^i by positivity]
    · exact H
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have := aux (by omega : i ≤ c) (by omega : l ≤ c)
      change (2 : ℝ)^(c+1) - 2^i = 2^l - 2^k at h
      linarith [show (0 : ℝ) < 2^k by positivity]
  exact ⟨pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
    (by rw [hjl] at h; linarith), hjl⟩

lemma angle_data (β : Type) [Fintype β] :
    ∃ θ : β → ℝ, (∀ a b c d, Real.cos (θ a - θ b) = Real.cos (θ c - θ d) →
        ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c))) := by
  classical
  let e := Fintype.equivFin β
  let B : ℝ := 2 ^ Fintype.card β
  let θ : β → ℝ := fun a => 2 ^ (e a).val / B
  have hB : 0 < B := by dsimp [B]; positivity
  have hθ (a : β) : 0 < θ a ∧ θ a < 1 := by
    refine ⟨by dsimp [θ]; positivity, (div_lt_one hB).2 ?_⟩
    exact pow_lt_pow_right₀ (by norm_num) (e a).isLt
  refine ⟨θ, ?_⟩
  have hcos (x : ℝ) : Real.cos |x| = Real.cos x := by
    rcases le_or_gt 0 x with H | H
    · rw [abs_of_nonneg H]
    · rw [abs_of_neg H, Real.cos_neg]
  have hgap (a b : β) : |θ a - θ b| ∈ Set.Icc 0 Real.pi := by
    refine ⟨abs_nonneg _, ?_⟩
    have := Real.pi_gt_three
    apply abs_le.mpr
    constructor <;> linarith [(hθ a).1, (hθ a).2, (hθ b).1, (hθ b).2]
  have hlt (a b : β) (h : (e a).val < (e b).val) : θ a < θ b :=
    div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) h) hB
  have hinj : Function.Injective θ := by
    intro a b hab
    apply e.injective
    apply Fin.ext
    exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
      ((div_left_inj' hB.ne').mp hab)
  have hs (a b c d : β) (hab : (e a).val < (e b).val) (hcd : (e c).val < (e d).val)
      (h : |θ a - θ b| = |θ c - θ d|) : a = c ∧ b = d := by
    rw [abs_of_neg (sub_neg.mpr (hlt a b hab)), abs_of_neg (sub_neg.mpr (hlt c d hcd)),
      neg_sub, neg_sub] at h
    simp only [θ, ← sub_div] at h
    obtain ⟨h₁, h₂⟩ := uniq_pow_gap hab hcd ((div_left_inj' hB.ne').mp h)
    exact ⟨e.injective (Fin.ext h₁), e.injective (Fin.ext h₂)⟩
  intro a b c d h
  have H := Real.injOn_cos (hgap a b) (hgap c d) (by simpa only [hcos] using h)
  by_cases hab : a = b
  · left
    refine ⟨hab, hinj (sub_eq_zero.mp (abs_eq_zero.mp ?_))⟩
    simpa [hab] using H.symm
  have hcd : c ≠ d := by
    intro hcd
    exact hab (hinj (sub_eq_zero.mp (abs_eq_zero.mp (by simpa [hcd] using H))))
  have hab' : (e a).val ≠ (e b).val := fun h => hab (e.injective (Fin.ext h))
  have hcd' : (e c).val ≠ (e d).val := fun h => hcd (e.injective (Fin.ext h))
  rcases lt_or_gt_of_ne hab' with ha | ha <;> rcases lt_or_gt_of_ne hcd' with hc | hc
  · exact Or.inr (Or.inl (hs a b c d ha hc H))
  · exact Or.inr (Or.inr (hs a b d c ha hc (by rwa [abs_sub_comm (θ d) (θ c)])))
  · exact Or.inr (Or.inr (hs b a c d ha hc (by rwa [abs_sub_comm (θ b) (θ a)])).symm)
  · exact Or.inr (Or.inl (hs b a d c ha hc (by rwa [abs_sub_comm (θ b) (θ a), abs_sub_comm (θ d) (θ c)])).symm)

noncomputable def polar (r θ : ℝ) : Plane := WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

lemma polar_sq (r s θ φ : ℝ) : dist (polar r θ) (polar s φ) ^ 2 =
    r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (θ - φ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.cos_sub]
  simp [polar, Real.dist_eq, sq_abs]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ + s ^ 2 * Real.sin_sq_add_cos_sq φ

lemma polar_norm (r θ : ℝ) (hr : 0 < r) : dist (polar r θ) 0 = r := by
  have h0 : polar 0 0 = 0 := by ext i; fin_cases i <;> simp [polar]
  have h := polar_sq r 0 θ 0
  rw [h0, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero, zero_mul, sub_zero] at h
  nlinarith [dist_nonneg (x := polar r θ) (y := (0 : Plane))]

section
open MvPolynomial

lemma separate_polys {α ι : Type} [Fintype α] [Fintype ι]
    (p : ι → MvPolynomial α ℝ) :
    ∃ t : α → ℝ, (∀ a, t a ≠ 0) ∧
      (∀ i j, eval t (p i) = eval t (p j) → p i = p j) := by
  classical
  let s : Finset (ι × ι) := univ.filter (fun ij => p ij.1 ≠ p ij.2)
  let Q := (∏ a : α, (X a : MvPolynomial α ℝ)) * ∏ ij ∈ s, (p ij.1 - p ij.2)
  have hQ : Q ≠ 0 := mul_ne_zero
    (prod_ne_zero_iff.mpr (fun a _ => X_ne_zero a))
    (prod_ne_zero_iff.mpr (fun ij hij => sub_ne_zero.mpr (mem_filter.mp hij).2))
  obtain ⟨t, ht⟩ : ∃ t : α → ℝ, eval t Q ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.funext (by simpa using h))
  simp only [Q, map_mul, map_prod, eval_X, map_sub, mul_ne_zero_iff, prod_ne_zero_iff] at ht
  refine ⟨t, fun a => ht.1 a (mem_univ _), ?_⟩
  intro i j H
  by_contra h
  exact ht.2 (i,j) (mem_filter.mpr ⟨mem_univ _, h⟩) (sub_eq_zero.mpr H)

noncomputable def formDist {A : Type} (a b : A) (c : ℝ) : MvPolynomial A ℝ :=
  X a ^ 4 + X b ^ 4 - C (2 * c) * X a ^ 2 * X b ^ 2

lemma eval_formDist {A : Type} (t : A → ℝ) (a b : A) (c : ℝ) :
    eval t (formDist a b c) = ((t a)^2)^2 + ((t b)^2)^2 - 2 * (t a)^2 * (t b)^2 * c := by
  simp [formDist]
  ring

lemma identify_rows {A : Type} (a b : A) (c : ℝ) (h : a = b → c ≠ 1) (x : A) [DecidableEq A] :
    eval (fun y => if y = x then 1 else 0) (formDist a b c) ≠ 0 ↔ x = a ∨ x = b := by
  rw [eval_formDist]
  by_cases ha : a = x <;> by_cases hb : b = x <;> norm_num [ha, hb, eq_comm (a := x)]
  have he := h (ha.trans hb.symm)
  exact fun H => he (by linarith)

lemma identify_cos {A : Type} {a b a' b' : A} {c c' : ℝ}
    (h : formDist a b c = formDist a' b' c') : c = c' := by
  have H := congrArg (eval (fun _ : A => (1 : ℝ))) h
  rw [eval_formDist, eval_formDist] at H
  norm_num at H
  linarith

set_option maxHeartbeats 1000000 in
lemma build_geom {I A B : Type} [Fintype I] [Fintype A] (row : I → A) (col : I → B)
    (hinj : Function.Injective (fun x => (row x, col x))) (θ : B → ℝ)
    (hθ : ∀ a b c d, Real.cos (θ a - θ b) = Real.cos (θ c - θ d) →
        ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    ∃ f : I → Plane, Function.Injective f ∧
      (∀ a : A, ∃ r : ℝ, ∀ i, row i = a → dist (f i) 0 = r) ∧
      (∀ i j k l, i ≠ j → k ≠ l → dist (f i) (f j) = dist (f k) (f l) →
        ((row i = row k ∧ row j = row l) ∨ (row i = row l ∧ row j = row k)) ∧
        ((col i = col j ∧ col k = col l) ∨ (col i = col k ∧ col j = col l) ∨
          (col i = col l ∧ col j = col k))) ∧
      (∀ i j k l, row i = row k → row j = row l → col i = col j → col k = col l →
        dist (f i) (f j) = dist (f k) (f l)) := by
  classical
  let Cij (i j : I) := Real.cos (θ (col i) - θ (col j))
  let Pij (i j : I) := formDist (row i) (row j) (Cij i j)
  let p : (I × I) ⊕ A → MvPolynomial A ℝ := Sum.elim (fun ij => Pij ij.1 ij.2) (fun a => X a ^ 4)
  obtain ⟨t, ht, hsep⟩ := separate_polys p
  let r (a : A) := (t a)^2
  have hr (a : A) : 0 < r a := sq_pos_of_ne_zero (ht a)
  let f (i : I) := polar (r (row i)) (θ (col i))
  have hn (i : I) : dist (f i) 0 = r (row i) := polar_norm _ _ (hr _)
  have he (i j : I) : eval t (Pij i j) = dist (f i) (f j)^2 := by
    rw [polar_sq, eval_formDist]
  have getcol (i j k l : I) : Pij i j = Pij k l →
      ((col i = col j ∧ col k = col l) ∨ (col i = col k ∧ col j = col l) ∨
        (col i = col l ∧ col j = col k)) := fun h => hθ _ _ _ _ (identify_cos h)
  have hsame (i j : I) (h : i ≠ j) (hrow : row i = row j) : Cij i j ≠ 1 := by
    intro H
    have H' : Cij i j = Cij i i := by simpa only [Cij, sub_self, Real.cos_zero] using H
    apply h
    apply hinj
    refine Prod.ext hrow ?_
    rcases hθ (col i) (col j) (col i) (col i) H' with hh | hh | hh
    · exact hh.1
    · exact hh.2.symm
    · exact hh.2.symm
  have sameR : Function.Injective r := by
    intro x y H
    have heq : eval t (p (Sum.inr x)) = eval t (p (Sum.inr y)) := by
      change eval t ((X x : MvPolynomial A ℝ)^4) = eval t (X y ^ 4)
      simp only [map_pow, eval_X]
      dsimp [r] at H
      linear_combination (t x ^ 2 + t y ^ 2) * H
    have H' : (X x ^ 4 : MvPolynomial A ℝ) = X y ^ 4 := hsep _ _ heq
    by_contra hxy
    have H'' := congrArg (eval (fun z => if z = x then 1 else 0)) H'
    norm_num [Ne.symm hxy] at H''
  refine ⟨f, ?_, fun a => ⟨r a, fun i hi => (hn i).trans (congrArg r hi)⟩, ?_, ?_⟩
  · intro i j H
    have hrow : row i = row j := sameR (by rw [← hn i, ← hn j, H])
    apply hinj
    refine Prod.ext hrow ?_
    have HH := polar_sq (r (row i)) (r (row j)) (θ (col i)) (θ (col j))
    change dist (f i) (f j) ^ 2 = _ at HH
    rw [H, dist_self, hrow] at HH
    by_contra hne
    have hij : i ≠ j := fun hh => hne (congrArg col hh)
    have Hbad : (r (row j))^2 * (Cij i j - 1) = 0 := by
      dsimp [Cij]
      linear_combination HH / 2
    exact hsame i j hij hrow (sub_eq_zero.mp ((mul_eq_zero.mp Hbad).resolve_left (pow_ne_zero _ (hr _).ne')))
  · intro i j k l hij hkl H
    have hpoly : Pij i j = Pij k l := hsep (Sum.inl (i,j)) (Sum.inl (k,l)) (by
      change eval t (Pij i j) = eval t (Pij k l)
      rw [he, he, H])
    have hrows (a : A) : (a = row i ∨ a = row j) ↔ (a = row k ∨ a = row l) := by
      rw [← identify_rows _ _ _ (hsame i j hij), ← identify_rows _ _ _ (hsame k l hkl)]
      change eval _ (Pij i j) ≠ 0 ↔ eval _ (Pij k l) ≠ 0
      rw [hpoly]
    have h₁ := (hrows (row i)).mp (Or.inl rfl)
    have h₂ := (hrows (row j)).mp (Or.inr rfl)
    have h₃ := (hrows (row k)).mpr (Or.inl rfl)
    have h₄ := (hrows (row l)).mpr (Or.inr rfl)
    exact ⟨by grind, getcol _ _ _ _ hpoly⟩
  · intro i j k l hik hjl H H'
    have hcos : Cij i j = Cij k l := by simp only [Cij, H, H', sub_self]
    have hval : Pij i j = Pij k l := by simp only [Pij, hik, hjl, hcos]
    have HH := congrArg (eval t) hval
    rw [he, he] at HH
    nlinarith [dist_nonneg (x := f i) (y := f j), dist_nonneg (x := f k) (y := f l)]

end

lemma sphere_line_bound (T : Finset Plane) (L : AffineSubspace ℝ Plane)
    (hL : Module.finrank ℝ ↥(L.direction) = 1) (r : ℝ)
    (hT : ∀ x ∈ T, x ∈ L ∧ dist x 0 = r) : T.card ≤ 2 := by
  classical
  by_cases h : T.Nonempty
  · obtain ⟨x, hx⟩ := h
    have hnt : Nontrivial ↥(L.direction) := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ ↥(L.direction))
    obtain ⟨v, hv⟩ := exists_ne (0 : L.direction)
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hL v.property
      (show (v : Plane) ≠ 0 from fun H => hv (Subtype.ext H))
    let s : EuclideanGeometry.Sphere Plane := ⟨0, r⟩
    have hxS : x ∈ s := (hT x hx).2
    have hsub : T ⊆ {x, s.secondInter x (v : Plane)} := by
      intro y hy
      have hyL : y ∈ AffineSubspace.mk' x (ℝ ∙ (v : Plane)) := by
        rw [← hspan, AffineSubspace.mk'_eq (hT x hx).1]
        exact (hT y hy).1
      have hyS : y ∈ s := (hT y hy).2
      simpa only [mem_insert, mem_singleton] using
        (EuclideanGeometry.Sphere.eq_or_eq_secondInter_of_mem_mk'_span_singleton_iff_mem hxS hyL).mpr hyS
    exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma line_count {I A : Type} [Fintype I] [Fintype A] (f : I → Plane) (row : I → A)
    (rad : ∀ a : A, ∃ r : ℝ, ∀ i, row i = a → dist (f i) 0 = r)
    (L : AffineSubspace ℝ Plane) (hL : Module.finrank ℝ ↥(L.direction) = 1) :
    ((↑(univ.image f) : Set Plane) ∩ (L : Set Plane)).ncard ≤ 2 * Fintype.card A := by
  classical
  let T (a : A) := ((univ.filter (fun i => row i = a ∧ f i ∈ L)).image f)
  have H (a : A) : (T a).card ≤ 2 := by
    obtain ⟨r, hr⟩ := rad a
    apply sphere_line_bound _ L hL r
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have H := (mem_filter.mp hi).2
    exact ⟨H.2, hr _ H.1⟩
  have hsub : ((↑(univ.image f) : Set Plane) ∩ (L : Set Plane)) ⊆ (↑(univ.biUnion T) : Set Plane) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_coe.mp hx.1)
    exact mem_coe.mpr (mem_biUnion.mpr ⟨row i, mem_univ _, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, rfl, hx.2⟩, rfl⟩⟩)
  refine (Set.ncard_le_ncard hsub (univ.biUnion T).finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_biUnion_le.trans (by
    simpa [Nat.mul_comm] using sum_le_sum (s := (univ : Finset A)) (fun a _ => H a))

lemma two_dist (x y : Plane) : pairDistance ({x,y} : Finset Plane) = dist x y := by
  simp [pairDistance, Metric.diam_pair]

lemma two_extract {T e : Finset Plane} (h : e ∈ T.powersetCard 2) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ e = ({x,y} : Finset Plane) := by
  classical
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp h
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
  exact ⟨x, hs (by simp), y, hs (by simp), hxy, rfl⟩

noncomputable def commonCols {I A B : Type} [Fintype B] (row : I → A) (col : I → B) (a b : A) : Finset B := by
  classical
  exact univ.filter (fun z => (∃ x, row x = a ∧ col x = z) ∧ (∃ y, row y = b ∧ col y = z))

lemma mem_common {I A B : Type} [Fintype B] {row : I → A} {col : I → B} {a b : A} {z : B} :
    z ∈ commonCols row col a b ↔ (∃ x, row x = a ∧ col x = z) ∧ (∃ y, row y = b ∧ col y = z) := by
  classical
  simp [commonCols]

lemma multiplicity {I A B : Type} [Fintype I] [Fintype B] (row : I → A) (col : I → B)
    (hinj : Function.Injective (fun x => (row x, col x)))
    (comm : ∀ a b, a ≠ b → (commonCols row col a b).card ≤ 5)
    (f : I → Plane) (hf : Function.Injective f)
    (H : ∀ i j k l, i ≠ j → k ≠ l → dist (f i) (f j) = dist (f k) (f l) →
      ((row i = row k ∧ row j = row l) ∨ (row i = row l ∧ row j = row k)) ∧
      ((col i = col j ∧ col k = col l) ∨ (col i = col k ∧ col j = col l) ∨ (col i = col l ∧ col j = col k))) :
    BoundedDistanceMultiplicity (univ.image f) := by
  classical
  intro d hd
  obtain ⟨e, he, hd⟩ := hd
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := two_extract (by exact he)
  obtain ⟨i, -, rfl⟩ := mem_image.mp hu
  obtain ⟨j, -, rfl⟩ := mem_image.mp hv
  have hij : i ≠ j := hf.ne_iff.mp huv
  rw [two_dist] at hd
  let g (a : A) (b : B) : I := if h : ∃ k, row k = a ∧ col k = b then Classical.choose h else i
  have gspec (k : I) : g (row k) (col k) = k := by
    have hk : ∃ l, row l = row k ∧ col l = col k := ⟨k, rfl, rfl⟩
    dsimp only [g]
    rw [dif_pos hk]
    exact hinj (Prod.ext (Classical.choose_spec hk).1 (Classical.choose_spec hk).2)
  let pair (a b : B) : Finset Plane := {f (g (row i) a), f (g (row j) b)}
  let S : Set (Finset Plane) := {e | e ∈ (univ.image f).powersetCard 2 ∧ pairDistance e = d}
  change S.ncard ≤ 5
  have reduce (C : Finset (Finset Plane))
      (hC : ∀ k l, row i = row k → row j = row l →
        ((col i = col j ∧ col k = col l) ∨ (col i = col k ∧ col j = col l) ∨ (col i = col l ∧ col j = col k)) →
        ({f k, f l} : Finset Plane) ∈ C) : S.ncard ≤ C.card := by
    rw [← Set.ncard_coe_finset C]
    apply Set.ncard_le_ncard _ C.finite_toSet
    intro e he
    change e ∈ (univ.image f).powersetCard 2 ∧ pairDistance e = d at he
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := two_extract he.1
    obtain ⟨k, -, rfl⟩ := mem_image.mp hu
    obtain ⟨l, -, rfl⟩ := mem_image.mp hv
    have hkl := hf.ne_iff.mp huv
    have hd' := he.2
    rw [two_dist] at hd'
    change ({f k, f l} : Finset Plane) ∈ C
    rcases (H i j k l hij hkl (hd.trans hd'.symm)).1 with HH | HH
    · exact hC k l HH.1 HH.2 (H i j k l hij hkl (hd.trans hd'.symm)).2
    · rw [Finset.pair_comm]
      exact hC l k HH.1 HH.2 (H i j l k hij hkl.symm (by rw [dist_comm (f l), hd', hd])).2
  have hp (k l : I) (hk : row i = row k) (hl : row j = row l) :
      pair (col k) (col l) = {f k, f l} := by simp only [pair, hk, hl, gspec]
  by_cases heq : col i = col j
  · have hrow : row i ≠ row j := fun h => hij (hinj (Prod.ext h heq))
    let C := (commonCols row col (row i) (row j)).image (fun z => pair z z)
    refine (reduce C ?_).trans (card_image_le.trans (comm _ _ hrow))
    intro k l hk hl hc
    have hz : col k = col l := by rcases hc with hc | hc | hc <;> grind
    rw [← hp k l hk hl, ← hz]
    apply mem_image_of_mem
    exact mem_common.mpr ⟨⟨k, hk.symm, rfl⟩, ⟨l, hl.symm, hz.symm⟩⟩
  · refine (reduce {pair (col i) (col j), pair (col j) (col i)} ?_).trans
        ((card_insert_le _ _).trans (by simp))
    intro k l hk hl hc
    rw [← hp k l hk hl]
    rcases hc with hc | hc | hc
    · exact (heq hc.1).elim
    · simp [← hc.1, ← hc.2]
    · simp [← hc.1, ← hc.2]

lemma sparse_count {I A B : Type} [Fintype A] [Fintype B] (row : I → A) (col : I → B)
    (hinj : Function.Injective (fun x => (row x, col x))) (T : Finset I)
    (hrect : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T,
      row i = row j → row k = row l → col i = col k → col j = col l →
      col i ≠ col j → row i = row k) :
    T.card ≤ Fintype.card A + (Fintype.card B)^2 := by
  classical
  let anchor (a : A) (h : ∃ x : T, row x.1 = a) : T := Classical.choose h
  have ha (a : A) (h : ∃ x : T, row x.1 = a) : row (anchor a h).1 = a := Classical.choose_spec h
  let first (i : T) := anchor (row i.1) ⟨i, rfl⟩
  have hf (i : T) : row (first i).1 = row i.1 := ha _ _
  let f (i : T) : A ⊕ (B × B) :=
    if first i = i then Sum.inl (row i.1) else Sum.inr (col (first i).1, col i.1)
  have same (i j : T) (h : row i.1 = row j.1) : first i = first j := by
    dsimp [first]
    congr
  have hfi : Function.Injective f := by
    intro i j h
    by_cases hi : first i = i <;> by_cases hj : first j = j <;> simp [f, hi, hj] at h
    · exact hi.symm.trans ((same i j h).trans hj)
    · obtain ⟨hc, hd⟩ := h
      have hn : col (first i).1 ≠ col i.1 := fun H => hi (Subtype.ext (hinj (Prod.ext (hf i) H)))
      have hr := hrect (first i).1 (first i).2 i.1 i.2 (first j).1 (first j).2 j.1 j.2
        (hf i) (hf j) hc hd hn
      exact Subtype.ext (hinj (Prod.ext ((hf i).symm.trans (hr.trans (hf j))) hd))
  simpa [Fintype.card_coe, Fintype.card_sum, Fintype.card_prod, pow_two] using
    Fintype.card_le_of_injective f hfi

lemma sparse_bound {I A B : Type} [Fintype I] [Fintype A] [Fintype B] (row : I → A) (col : I → B)
    (hinj : Function.Injective (fun x => (row x, col x)))
    (f : I → Plane) (hf : Function.Injective f)
    (hd : ∀ i j k l, row i = row k → row j = row l → col i = col j → col k = col l →
      dist (f i) (f j) = dist (f k) (f l))
    (T : Finset Plane) (hT : T ⊆ univ.image f) (hD : DistinctDistances T) :
    T.card ≤ Fintype.card A + (Fintype.card B)^2 := by
  classical
  let U : Finset I := univ.filter (fun x => f x ∈ T)
  have hu : U.image f = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hT hx)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hx⟩, rfl⟩
  rw [← hu, card_image_of_injective _ hf]
  apply sparse_count row col hinj U
  intro i hi j hj k hk l hl hij hkl hik hjl hc
  by_contra hr
  have hne1 : i ≠ k := fun hh => hr (congrArg row hh)
  have hne2 : j ≠ l := fun hh => hr (hij.trans ((congrArg row hh).trans hkl.symm))
  have hdist := hd i k j l hij hkl hik hjl
  have hm (a b : I) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
      ({f a, f b} : Finset Plane) ∈ T.powersetCard 2 := by
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    refine mem_powersetCard.mpr ⟨?_, by simp [hf.ne hab]⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ha'
    · rwa [mem_singleton.mp hx]
  have hh := hD (hm i k hi hk hne1) (hm j l hj hl hne2) (by rwa [two_dist, two_dist])
  have hn : f i ∈ ({f j, f l} : Finset Plane) := by rw [← hh]; simp
  rcases (by simpa only [mem_insert, mem_singleton] using hn : f i = f j ∨ f i = f l) with h | h
  · exact hc (congrArg col (hf h))
  · exact hc ((congrArg col (hf h)).trans hjl.symm)

lemma card_agree {p : ℕ} [Fact p.Prime] (a b : Fin 5 → ZMod p) (hab : a ≠ b) :
    (univ.filter fun x => (Polynomial.ofFn 5 a).eval x = (Polynomial.ofFn 5 b).eval x).card ≤ 5 := by
  classical
  let f := Polynomial.ofFn 5 a - Polynomial.ofFn 5 b
  have hf : f ≠ 0 := sub_ne_zero.mpr ((Polynomial.injective_ofFn 5).ne hab)
  have hdeg : f.natDegree < 5 := by
    dsimp [f]
    rw [← map_sub]
    exact Polynomial.ofFn_natDegree_lt (by decide) _
  refine (Polynomial.card_le_degree_of_subset_roots (p := f) ?_).trans (by omega)
  intro x hx
  rw [← Finset.mem_def] at hx
  exact (Polynomial.mem_roots hf).2 (by
    simpa [Polynomial.IsRoot, f] using sub_eq_zero.mpr (mem_filter.mp hx).2)

abbrev PolyRow (p : ℕ) := Fin 5 → ZMod p
abbrev PolyIndex (p : ℕ) := PolyRow p × ZMod p
abbrev PolyCol (p : ℕ) := ZMod p × ZMod p
noncomputable def polyCol {p : ℕ} (x : PolyIndex p) : PolyCol p :=
  (x.2, (Polynomial.ofFn 5 x.1).eval x.2)

lemma common_special {p : ℕ} [Fact p.Prime] (a b : PolyRow p) (hab : a ≠ b) :
    (commonCols Prod.fst polyCol a b).card ≤ 5 := by
  classical
  let E := univ.filter (fun x => (Polynomial.ofFn 5 a).eval x = (Polynomial.ofFn 5 b).eval x)
  have hsub : commonCols Prod.fst polyCol a b ⊆ E.image (fun x => (x, (Polynomial.ofFn 5 a).eval x)) := by
    intro z hz
    obtain ⟨⟨⟨u,x⟩, rfl, hx⟩, ⟨⟨v,y⟩, rfl, hy⟩⟩ := mem_common.mp hz
    refine mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, hx⟩
    have hxy : x = y := congrArg Prod.fst (hx.trans hy.symm)
    exact (congrArg Prod.snd (hx.trans hy.symm)).trans (by rw [hxy]; rfl)
  exact (card_le_card hsub).trans (card_image_le.trans (card_agree a b hab))

lemma choose_big_prime (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p^6 ∧ (2 : ℝ) < c * p ∧ 2 < δ * p := by
  have hb := (show 0 < min c δ from lt_min hc hδ)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / min c δ)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max (N + 1) m)
  have hmp : (m : ℝ) ≤ p := by exact_mod_cast (le_max_right (N+1) m |>.trans hp)
  have hab : 2 < min c δ * p := by
    have := (div_lt_iff₀ hb).mp (hm.trans_le hmp)
    simpa [mul_comm] using this
  refine ⟨p, hprime, ?_, hab.trans_le ?_, hab.trans_le ?_⟩
  · have : N + 1 ≤ p := (le_max_left (N+1) m).trans hp
    have hh : p ≤ p^6 := Nat.le_self_pow (by decide) _
    omega
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

end OMA.S_mo_269997

open OMA.S_mo_269997 Finset in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_269997.main := by
  classical
  intro c δ hc hδ N
  obtain ⟨p, hp, hN, hcp, hδp⟩ := choose_big_prime c δ hc hδ N
  let _ : Fact p.Prime := ⟨hp⟩
  let row : PolyIndex p → PolyRow p := Prod.fst
  let col : PolyIndex p → PolyCol p := polyCol
  have hi : Function.Injective (fun x => (row x, col x)) := by
    intro x y h
    exact Prod.ext (congrArg (fun k : PolyRow p × PolyCol p => k.1) h)
      (congrArg (fun k : PolyRow p × PolyCol p => k.2.1) h)
  obtain ⟨θ, hθ⟩ := angle_data (PolyCol p)
  obtain ⟨f, hf, hr, hm, hs⟩ := build_geom row col hi θ hθ
  have ha : Fintype.card (PolyRow p) = p^5 := by simp [PolyRow, ZMod.card]
  have hb : Fintype.card (PolyCol p) = p^2 := by simp [PolyCol, Fintype.card_prod, ZMod.card, pow_two]
  have hcardI : Fintype.card (PolyIndex p) = p^6 := by
    change Fintype.card (PolyRow p × ZMod p) = _
    rw [Fintype.card_prod, ha, ZMod.card]
    rfl
  let P := (univ : Finset (PolyIndex p)).image f
  have hcard : P.card = p^6 := by rw [card_image_of_injective _ hf, card_univ, hcardI]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp5 : (0 : ℝ) < (p : ℝ)^5 := by positivity
  refine ⟨P, by rwa [hcard], multiplicity row col hi (common_special (p := p)) f hf hm, ?_, ?_⟩
  · intro L hL
    have H := line_count f row hr L hL
    rw [ha] at H
    have H' : (((P : Set Plane) ∩ (L : Set Plane)).ncard : ℝ) ≤ 2 * (p : ℝ)^5 := by exact_mod_cast H
    rw [hcard, Nat.cast_pow]
    exact H'.trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hδp) hp5])
  · intro T hT hD
    have H := sparse_bound row col hi f hf hs T hT hD
    rw [ha, hb] at H
    have H' : (T.card : ℝ) ≤ (p : ℝ)^5 + ((p : ℝ)^2)^2 := by exact_mod_cast H
    rw [hcard, Nat.cast_pow]
    have H'' : (p : ℝ)^5 + ((p : ℝ)^2)^2 ≤ 2 * (p : ℝ)^5 := by
      nlinarith only [mul_nonneg (show (0 : ℝ) ≤ (p : ℝ)^4 by positivity) (sub_nonneg.mpr hp1)]
    exact (H'.trans H'').trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hcp) hp5])
