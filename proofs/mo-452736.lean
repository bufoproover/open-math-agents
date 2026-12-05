import OMAStatements.S_mo_452736

namespace OMA.Work
open OMA.S_mo_452736 SkewMonoidAlgebra

section
variable {M : Type*} [AddCommGroup M]
abbrev lspan (l : List M) : Submodule ℤ M := Submodule.span ℤ {x | x ∈ l}
def combine (c : M →ₗ[ℤ] ℤ) (a b : M) :=
  Int.gcdA (c a) (c b) • a + Int.gcdB (c a) (c b) • b
lemma combine_eval (c : M →ₗ[ℤ] ℤ) (a b : M) :
    c (combine c a b) = (Int.gcd (c a) (c b) : ℤ) := by
  simpa [combine, mul_comm] using (Int.gcd_eq_gcd_ab (c a) (c b)).symm
lemma fold_mem (c : M →ₗ[ℤ] ℤ) (S : Submodule ℤ M) (l : List M) (a : M)
    (ha : a ∈ S) (hl : ∀ b ∈ l, b ∈ S) : l.foldl (combine c) a ∈ S := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih =>
    simp only [List.foldl_cons]
    apply ih _ (S.add_mem (S.smul_mem _ ha) (S.smul_mem _ (hl b (by simp))))
    intro x hx
    exact hl x (by simp [hx])
lemma fold_dvd (c : M →ₗ[ℤ] ℤ) (l : List M) (a : M) :
    c (l.foldl (combine c) a) ∣ c a ∧ ∀ b ∈ l, c (l.foldl (combine c) a) ∣ c b := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have h := ih (combine c a b)
    rw [combine_eval] at h
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨dvd_trans h.1 (Int.gcd_dvd_left _ _), ?_⟩
    rintro x (rfl | hx)
    · exact dvd_trans h.1 (Int.gcd_dvd_right _ _)
    · exact h.2 x hx
lemma lspan_cons (p : M) (l : List M) : lspan (p :: l) = ℤ ∙ p ⊔ lspan l := by
  rw [← Submodule.span_union]
  exact congrArg (Submodule.span ℤ) (by ext x; simp)
lemma lspan_le {l : List M} {S : Submodule ℤ M} (h : ∀ x ∈ l, x ∈ S) : lspan l ≤ S :=
  Submodule.span_le.mpr h
lemma lspan_mem (l : List M) {x : M} (h : x ∈ l) : x ∈ lspan l := Submodule.subset_span h
lemma range_get (l : List M) : Set.range l.get = {x | x ∈ l} := by
  ext x
  exact List.mem_iff_get.symm
lemma get_indep_cons (c : M →ₗ[ℤ] ℤ) (l : List M) (p : M)
    (hp : c p ≠ 0) (hl : ∀ x ∈ l, c x = 0)
    (hi : LinearIndependent ℤ l.get) : LinearIndependent ℤ (p :: l).get := by
  have he : (p :: l).get = Fin.cons p l.get := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [he]
  apply LinearIndependent.finCons' p l.get hi
  rw [range_get]
  intro a y hy h
  have hz : c y = 0 := (lspan_le (S := c.ker) hl) hy
  have H := congrArg c h
  simp only [map_add, map_smul, hz, add_zero, map_zero, smul_eq_mul] at H
  exact (mul_eq_zero.mp H).resolve_right hp

abbrev echelon (cs : List (M →ₗ[ℤ] ℤ)) (l : List M) :=
  echelonRows (cs.map fun (c : M →ₗ[ℤ] ℤ) => (c : M → ℤ)) l
lemma echelon_correct (cs : List (M →ₗ[ℤ] ℤ)) (l : List M)
    (h : ∀ x ∈ lspan l, (∀ c ∈ cs, c x = 0) → x = 0) :
    lspan (echelon cs l) = lspan l ∧ LinearIndependent ℤ (echelon cs l).get := by
  induction cs generalizing l with
  | nil =>
    change lspan ([] : List M) = lspan l ∧ LinearIndependent ℤ ([] : List M).get
    constructor
    · have H : lspan l = ⊥ := eq_bot_iff.mpr (fun x hx => by simpa using h x hx (by simp))
      rw [H]
      simp [lspan]
    · letI : IsEmpty (Fin ([] : List M).length) := inferInstanceAs (IsEmpty (Fin 0))
      exact linearIndependent_empty_type
  | cons c cs ih =>
    let p := l.foldl (combine c) 0
    let u := l.map fun r => r - (c r / c p) • p
    have hp : p ∈ lspan l := fold_mem c _ l 0 (by simp) (fun x hx => lspan_mem l hx)
    have hd : ∀ r ∈ l, c p ∣ c r := (fold_dvd c l 0).2
    have H : echelon (c :: cs) l = if c p = 0 then echelon cs l else p :: echelon cs u := rfl
    by_cases hz : c p = 0
    · rw [H, if_pos hz]
      apply ih l
      intro x hx hcs
      apply h x hx
      intro e he
      rcases List.mem_cons.mp he with he | he
      · subst e
        exact (lspan_le (S := c.ker) (fun r hr => by simpa [hz] using hd r hr)) hx
      · exact hcs _ he
    · rw [H, if_neg hz]
      have hu : lspan u ≤ lspan l ⊓ c.ker := by
        apply lspan_le
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact ⟨(lspan l).sub_mem (lspan_mem l hr) ((lspan l).smul_mem _ hp), by
          simp [Int.ediv_mul_cancel (hd r hr)]⟩
      obtain ⟨hs, hi⟩ := ih u (fun x hx hcs => h x (hu hx).1 (by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact (hu hx).2
        · exact hcs _ he))
      constructor
      · rw [lspan_cons, hs]
        apply le_antisymm
        · refine sup_le (Submodule.span_le.mpr ?_) (hu.trans inf_le_left)
          simpa using hp
        · apply lspan_le
          intro r hr
          have h₁ : r - (c r / c p) • p ∈ lspan u := lspan_mem _ (List.mem_map_of_mem hr)
          have h₂ : (c r / c p) • p ∈ ℤ ∙ p := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
          have H := (ℤ ∙ p ⊔ lspan u).add_mem
            ((show lspan u ≤ ℤ ∙ p ⊔ lspan u from le_sup_right) h₁)
            ((show ℤ ∙ p ≤ ℤ ∙ p ⊔ lspan u from le_sup_left) h₂)
          rwa [sub_add_cancel] at H
      · exact get_indep_cons c _ p hz (fun x hx => (hu (hs ▸ lspan_mem _ hx)).2) hi
end

noncomputable local instance pAct (n : ℕ) : MulSemiringAction (W n) (R n) := polynomialAction n
noncomputable local instance fAct (n : ℕ) : MulSemiringAction (W n) (F n) := fractionAction n
variable {n : ℕ}
noncomputable abbrev emb := algebraMap (R n) (F n)
noncomputable def xx (i : Fin (n+1)) : F n := emb (MvPolynomial.X i)
lemma xx_inj : Function.Injective (xx (n := n)) :=
  (IsFractionRing.injective (R n) (F n)).comp MvPolynomial.X_injective
lemma smul_emb (w : W n) (p : R n) : w • emb p = emb (w • p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (MulSemiringAction.toRingEquiv (W n) (R n) w) p
@[local simp] lemma smul_xx (w : W n) (i : Fin (n+1)) : w • xx i = xx (w i) := by
  rw [xx, smul_emb, xx]
  congr 1
  exact MvPolynomial.rename_X _ _
lemma smul_inv_f (w : W n) (x : F n) : w • x⁻¹ = (w • x)⁻¹ :=
  map_inv₀ (MulSemiringAction.toRingEquiv (W n) (F n) w) x
noncomputable abbrev scalar (c : F n) : Skew n := single 1 c
noncomputable abbrev perm (w : W n) : Skew n := single w 1
noncomputable def dd (ab : RootPair n) : Skew n :=
  scalar (emb (root n ab))⁻¹ * (1 - perm (Equiv.swap ab.1 ab.2))

lemma coeff_sum_single_univ {K G : Type*} [Fintype G] [AddCommMonoid K] (f : G → K) (w : G) :
    (∑ u : G, single u (f u)).coeff w = f w := by
  classical
  let e : SkewMonoidAlgebra K G →+ K := { toFun := fun r => r.coeff w, map_zero' := by simp, map_add' := by simp }
  change e (∑ u : G, single u (f u)) = _
  rw [_root_.map_sum]
  simp [e, coeff_single, Finsupp.single_apply]

abbrev Space (n : ℕ) := W n → F n
noncomputable def diag (c : F n) : Module.End (F n) (Space n) where
  toFun f v := (v • c) * f v
  map_add' f g := by ext v; exact mul_add _ _ _
  map_smul' k f := by ext v; change _ * (k * _) = k * (_ * _); ring
noncomputable def diagHom : F n →+* Module.End (F n) (Space n) where
  toFun := diag
  map_zero' := by ext f v; change (_ • (0 : F n)) * _ = 0; simp
  map_one' := by ext f v; change (_ • (1 : F n)) * _ = _; simp
  map_add' a b := by ext f v; change (_ • (a+b)) * _ = (_ • a) * _ + (_ • b) * _; rw [smul_add, add_mul]
  map_mul' a b := by ext f v; change (_ • (a*b)) * _ = (_ • a) * ((_ • b) * _); rw [smul_mul', mul_assoc]
noncomputable def shift (w : W n) : Module.End (F n) (Space n) where
  toFun f v := f (v*w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def shiftHom : W n →* Module.End (F n) (Space n) where
  toFun := shift
  map_one' := by apply LinearMap.ext; intro f; funext v; change f (v*1) = f v; rw [mul_one]
  map_mul' a b := by apply LinearMap.ext; intro f; funext v; change f (v*(a*b)) = f ((v*a)*b); rw [mul_assoc]
noncomputable def rep : Skew n →+* Module.End (F n) (Space n) :=
  liftNCRingHom diagHom shiftHom (by
    intro c w
    apply LinearMap.ext; intro f; funext v
    change (v • (w • c)) * f (v*w) = ((v*w) • c) * f (v*w)
    rw [mul_smul])
@[local simp] lemma rep_single (w : W n) (c : F n) (f : Space n) (v : W n) :
    (rep (single w c)) f v = (v • c) * f (v*w) := by
  change (liftNC diagHom.toAddMonoidHom shiftHom (single w c)) f v = _
  rw [liftNC_single]
  rfl
lemma rep_dd (ab : RootPair n) (f : Space n) (v : W n) :
    (rep (dd ab)) f v = ((xx (v ab.1) - xx (v ab.2))⁻¹) *
      (f v - f (v * Equiv.swap ab.1 ab.2)) := by
  rw [dd, map_mul, map_sub, map_one]
  change (rep (scalar _)) (fun u => f u - (rep (perm _)) f u) v = _
  simp only [rep_single, mul_one, smul_one, one_mul, smul_inv_f, root, map_sub, smul_sub]
  change (v • xx ab.1 - v • xx ab.2)⁻¹ * _ = _
  rw [smul_xx, smul_xx]

abbrev Fac (n : ℕ) := Fin (n+1) × F n
noncomputable def fac (a : Fac n) (v : W n) : F n := xx (v a.1) - a.2
noncomputable def mon (l : List (Fac n)) : Space n := fun v => (l.map fun a => fac a v).prod
noncomputable def deg (n k : ℕ) : Submodule (F n) (Space n) :=
  Submodule.span (F n) {f | ∃ l : List (Fac n), l.length < k ∧ mon l = f}
lemma mon_mem (l : List (Fac n)) {k : ℕ} (h : l.length < k) : mon l ∈ deg n k :=
  Submodule.subset_span ⟨l, h, rfl⟩
lemma deg_zero : deg n 0 = ⊥ := by simp [deg]
noncomputable def mulFac (a : Fac n) : Module.End (F n) (Space n) where
  toFun f v := fac a v * f v
  map_add' f g := by funext v; exact mul_add _ _ _
  map_smul' c f := by funext v; change _ * (c * _) = c * (_ * _); ring
lemma mulFac_mem (a : Fac n) {k : ℕ} {f : Space n} (hf : f ∈ deg n k) :
    mulFac a f ∈ deg n (k+1) := by
  apply (Submodule.span_le (p := (deg n (k+1)).comap (mulFac a))).mpr _ hf
  rintro _ ⟨l, hl, rfl⟩
  exact mon_mem (a :: l) (by simpa using hl)
lemma dd_mon (ab : RootPair n) (hne : ab.1 ≠ ab.2) (l : List (Fac n)) :
    rep (dd ab) (mon l) ∈ deg n l.length := by
  induction l with
  | nil =>
    have H : rep (dd ab) (mon []) = 0 := by funext v; simp [rep_dd, mon]
    rw [H]; exact Submodule.zero_mem _
  | cons a l ih =>
    let s := Equiv.swap ab.1 ab.2
    let q : F n := if a.1 = ab.1 then 1 else if a.1 = ab.2 then -1 else 0
    have hq (v : W n) : fac a v - fac a (v*s) = (xx (v ab.1) - xx (v ab.2)) * q := by
      change _ - (xx (v (s a.1)) - a.2) = _
      by_cases ha : a.1 = ab.1
      · simp [fac, s, q, ha]
      by_cases hb : a.1 = ab.2
      · simp [fac, s, q, hb, hne.symm]
      · simp [fac, s, q, ha, hb, Equiv.swap_apply_of_ne_of_ne]
    have H : rep (dd ab) (mon (a :: l)) =
        mulFac (s a.1, a.2) (rep (dd ab) (mon l)) + q • mon l := by
      funext v
      change rep (dd ab) (mon (a :: l)) v = fac a (v*s) * (rep (dd ab) (mon l)) v + q * mon l v
      simp only [rep_dd]
      change (xx (v ab.1) - xx (v ab.2))⁻¹ *
        (fac a v * mon l v - fac a (v*s) * mon l (v*s)) =
        fac a (v*s) * ((xx (v ab.1) - xx (v ab.2))⁻¹ * (mon l v - mon l (v*s))) + q * mon l v
      have hz : xx (v ab.1) - xx (v ab.2) ≠ 0 := sub_ne_zero.mpr (fun h => hne (v.injective (xx_inj h)))
      have hh := hq v
      field_simp
      linear_combination (mon l v) * hh
    rw [H]
    exact Submodule.add_mem _ (mulFac_mem _ ih) (Submodule.smul_mem _ _ (mon_mem l (by simp)))
lemma dd_mem_deg (ab : ↥(rootPairs n)) (k : ℕ) {f : Space n} (hf : f ∈ deg n (k+1)) :
    rep (dd ab.val) f ∈ deg n k := by
  apply (Submodule.span_le (p := (deg n k).comap (rep (dd ab.val)))).mpr _ hf
  rintro _ ⟨l, hl, rfl⟩
  have hn : ab.val.1 ≠ ab.val.2 := (Finset.mem_filter.mp ab.property).2
  apply (show deg n l.length ≤ deg n k from Submodule.span_mono (by
    rintro _ ⟨u, hu, rfl⟩; exact ⟨u, by omega, rfl⟩))
  exact dd_mon _ hn _

abbrev factors (n : ℕ) := Finset.univ.filter (fun p : RootPair n => p.1 < p.2)
lemma factors_card : (factors n).card = lengthBound n := by
  rw [factors, ← Finset.univ_product_univ, Finset.card_product_filter_lt, Finset.card_univ,
    Fintype.card_fin, Nat.choose_two_right, lengthBound, Nat.add_sub_cancel, Nat.mul_comm]
lemma exists_edge (w v : W n) (h : v ≠ w) : ∃ i j, i < j ∧ v i = w j := by
  classical
  let t := Finset.univ.filter (fun i : Fin (n+1) => v i ≠ w i)
  have ht : t.Nonempty := by
    by_contra! ht
    apply h
    apply Equiv.ext
    intro i
    by_contra hi
    have H : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    simp [ht] at H
  let i := t.min' ht
  have hi : v i ≠ w i := (Finset.mem_filter.mp (t.min'_mem ht)).2
  let j := w.symm (v i)
  have hj : w j = v i := w.apply_symm_apply _
  refine ⟨i, j, ?_, hj.symm⟩
  by_contra! hij
  have hne : i ≠ j := fun e => hi (hj.symm.trans (congrArg w e.symm))
  have hji : j < i := lt_of_le_of_ne hij (Ne.symm hne)
  have he : v j = w j := by
    by_contra hn
    exact (not_le_of_gt hji) (t.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  exact hne (v.injective (hj.symm.trans he.symm))

noncomputable def test (w : W n) : List (Fac n) :=
  (factors n).toList.map fun p => (p.1, xx (w p.2))
lemma test_length (w : W n) : (test w).length = lengthBound n := by simp [test, factors_card]
lemma test_eval (w v : W n) :
    mon (test w) v = ∏ p ∈ factors n, (xx (v p.1) - xx (w p.2)) := by
  simp [mon, test, fac, List.map_map]
lemma test_self (w : W n) : mon (test w) w ≠ 0 := by
  rw [test_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact sub_ne_zero.mpr (fun he => (ne_of_lt (Finset.mem_filter.mp hp).2) (w.injective (xx_inj he)))
lemma test_other (w v : W n) (h : v ≠ w) : mon (test w) v = 0 := by
  rcases exists_edge w v h with ⟨i,j,hij,he⟩
  rw [test_eval]
  exact Finset.prod_eq_zero (i := (i,j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩) (by simp [he])

lemma rep_sum (r : Skew n) : (∑ w : W n, single w (r.coeff w)) = r := by
  apply coeff_injective
  apply Finsupp.ext
  intro w
  exact coeff_sum_single_univ _ _
lemma rep_sep (r : Skew n) (h : ∀ f ∈ deg n (lengthBound n + 1), rep r f = 0) : r = 0 := by
  classical
  apply coeff_injective
  apply Finsupp.ext
  intro w
  have H := congrFun (h (mon (test w)) (mon_mem _ (by rw [test_length]; omega))) (1 : W n)
  rw [← rep_sum r, _root_.map_sum] at H
  simp only [LinearMap.sum_apply, Finset.sum_apply, rep_single, one_smul, one_mul, Pi.zero_apply] at H
  rw [Finset.sum_eq_single w (fun v _ hv => by rw [test_other _ _ hv, mul_zero]) (by simp)] at H
  exact (mul_eq_zero.mp H).resolve_right (test_self w)
lemma long_dd (l : List ↥(rootPairs n)) (hl : lengthBound n < l.length) :
    (l.map fun a => dd a.val).prod = 0 := by
  apply rep_sep
  have H (f : Space n) (hf : f ∈ deg n l.length) : rep ((l.map fun a => dd a.val).prod) f = 0 := by
    clear hl
    induction l using List.reverseRecOn generalizing f with
    | nil => simpa [deg_zero] using hf
    | append_singleton l a ih =>
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at hf
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, Module.End.mul_apply]
      exact ih _ (dd_mem_deg a _ hf)
  intro f hf
  apply H
  exact (Submodule.span_mono (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, by omega, rfl⟩)) hf

abbrev wr (w : W n) (ab : RootPair n) : RootPair n := (w ab.1,w ab.2)
lemma smul_root (w : W n) (ab : RootPair n) : w • root n ab = root n (wr w ab) := by
  change MvPolynomial.rename (⇑w) (_ - _) = _
  simp [root]
lemma root_ne (ab : ↥(rootPairs n)) : emb (root n ab.val) ≠ 0 := by
  rw [← map_zero (emb (n := n)), (IsFractionRing.injective (R n) (F n)).ne_iff]
  exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne (Finset.mem_filter.mp ab.property).2)
lemma mem_wr (w : W n) (ab : RootPair n) : wr w ab ∈ rootPairs n ↔ ab ∈ rootPairs n := by
  simp [rootPairs, w.injective.eq_iff]
lemma smul_den (w : W n) : w • denominator n = denominator n := by
  change (MulSemiringAction.toRingEquiv (W n) (R n) w) ((rootPairs n).prod (root n)) = _
  rw [_root_.map_prod]
  change (rootPairs n).prod (fun ab => w • root n ab) = _
  simp only [smul_root, denominator]
  exact Finset.prod_equiv (Equiv.prodCongr w w) (fun ab => (mem_wr w ab).symm) (fun _ _ => rfl)
lemma den_ne : emb (denominator n) ≠ 0 := by
  rw [denominator, _root_.map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun ab ha => root_ne ⟨ab, ha⟩)
@[local simp] lemma scalar_mul (a b : F n) : scalar a * scalar b = scalar (a*b) := by
  simp [single_mul_single]
@[local simp] lemma perm_mul (a b : W n) : perm a * perm b = perm (a*b) := by
  simp [single_mul_single]
lemma perm_scalar (w : W n) (a : F n) : perm w * scalar a = scalar (w • a) * perm w := by
  simp [single_mul_single]
lemma swap_slide (w : W n) (a b : Fin (n+1)) :
    w * Equiv.swap a b = Equiv.swap (w a) (w b) * w := by
  apply Equiv.ext
  intro i
  change w ((Equiv.swap a b) i) = (Equiv.swap (w a) (w b)) (w i)
  simp only [Equiv.swap_apply_def, w.injective.eq_iff, apply_ite w]
lemma dd_slide (w : W n) (ab : RootPair n) : perm w * dd ab = dd (wr w ab) * perm w := by
  simp only [dd, ← mul_assoc, perm_scalar, smul_inv_f, smul_emb, smul_root]
  simp only [mul_assoc, mul_sub, sub_mul, mul_one, perm_mul, swap_slide]
lemma perm_mem (w : W n) : perm w ∈ heckeRing n := by
  let g : W n →* Skew n := SkewMonoidAlgebra.of _ _
  have h : Submonoid.closure (Set.range fun (i : Fin n) => Equiv.swap i.castSucc i.succ) ≤
      (heckeRing n).toSubmonoid.comap g := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Subring.subset_closure (Or.inl ⟨i, rfl⟩)
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at h
  exact h (Submonoid.mem_top w)
lemma adjacent_mem (i : Fin n) : dd (i.castSucc,i.succ) ∈ heckeRing n :=
  Subring.subset_closure (Or.inr ⟨i, rfl⟩)
lemma dd_mem (ab : ↥(rootPairs n)) : dd ab.val ∈ heckeRing n := by
  have hab : ab.val.1 ≠ ab.val.2 := (Finset.mem_filter.mp ab.property).2
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    subst n
    apply hab
    apply Fin.ext
    have h₁ := ab.val.1.isLt
    have h₂ := ab.val.2.isLt
    omega
  let i : Fin n := ⟨0,hn⟩
  let u : W n := Equiv.swap i.castSucc ab.val.1
  have hu : u i.castSucc = ab.val.1 := Equiv.swap_apply_left _ _
  have hne : u i.succ ≠ ab.val.1 := by
    rw [← hu]
    intro h
    have he := congrArg Fin.val (u.injective h)
    change i.val + 1 = i.val at he
    omega
  let w : W n := Equiv.swap (u i.succ) ab.val.2 * u
  have h₁ : w i.castSucc = ab.val.1 := by
    change (Equiv.swap (u i.succ) ab.val.2) (u i.castSucc) = _
    rw [hu, Equiv.swap_apply_of_ne_of_ne hne.symm hab]
  have h₂ : w i.succ = ab.val.2 := Equiv.swap_apply_left _ _
  have H := (heckeRing n).mul_mem ((heckeRing n).mul_mem (perm_mem w) (adjacent_mem i)) (perm_mem w⁻¹)
  simpa [dd_slide, wr, h₁, h₂, mul_assoc, single_one_one] using H

noncomputable def actPair (w : W n) (ab : ↥(rootPairs n)) : ↥(rootPairs n) :=
  ⟨wr w ab.val, (mem_wr w ab.val).mpr ab.property⟩
noncomputable def wordDD (l : List ↥(rootPairs n)) : Skew n := (l.map fun a => dd a.val).prod
lemma word_slide (w : W n) (l : List ↥(rootPairs n)) :
    perm w * wordDD l = wordDD (l.map (actPair w)) * perm w := by
  induction l with
  | nil => simp [wordDD]
  | cons a l ih =>
    change perm w * (dd a.val * wordDD l) = (dd (wr w a.val) * wordDD (l.map (actPair w))) * perm w
    rw [← mul_assoc, dd_slide, mul_assoc, ih, mul_assoc]
noncomputable def normal (n : ℕ) : Set (Skew n) := {x | ∃ (l : List ↥(rootPairs n)) (w : W n), x = wordDD l * perm w}
lemma normal_mul {x y : Skew n} (hx : x ∈ normal n) (hy : y ∈ normal n) : x*y ∈ normal n := by
  rcases hx with ⟨l,u,rfl⟩
  rcases hy with ⟨m,v,rfl⟩
  refine ⟨l ++ m.map (actPair u), u*v, ?_⟩
  have H : wordDD (l ++ m.map (actPair u)) = wordDD l * wordDD (m.map (actPair u)) := by
    simp [wordDD, List.map_append, List.prod_append]
  rw [H, ← perm_mul, mul_assoc, ← mul_assoc (perm u), word_slide]
  simp only [mul_assoc]

lemma mul_smul_int {A : Type*} [Ring A] (x y : A) (k : ℤ) : x * (k • y) = k • (x*y) := by
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← Int.cast_comm, mul_assoc]
noncomputable def normalRing (n : ℕ) : Subring (Skew n) where
  carrier := Submodule.span ℤ (normal n)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  neg_mem' := Submodule.neg_mem _
  one_mem' := Submodule.subset_span ⟨[], 1, by simp [wordDD, single_one_one]⟩
  mul_mem' := by
    intro x y hx hy
    exact Submodule.span_induction₂ (p := fun u v _ _ => u*v ∈ Submodule.span ℤ (normal n))
      (fun u v hu hv => Submodule.subset_span (normal_mul hu hv))
      (by simp) (by simp)
      (by intros; rw [add_mul]; exact Submodule.add_mem _ ‹_› ‹_›)
      (by intros; rw [mul_add]; exact Submodule.add_mem _ ‹_› ‹_›)
      (by intros; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ‹_›)
      (by intros; rw [mul_smul_int]; exact Submodule.smul_mem _ _ ‹_›) hx hy
lemma normalRing_eq : normalRing n = heckeRing n := by
  apply le_antisymm
  · apply (show Submodule.span ℤ (normal n) ≤ (heckeRing n).toAddSubgroup.toIntSubmodule from ?_)
    apply Submodule.span_le.mpr
    rintro _ ⟨l,w,rfl⟩
    apply (heckeRing n).mul_mem _ (perm_mem w)
    induction l with
    | nil => exact (heckeRing n).one_mem
    | cons a l ih => exact (heckeRing n).mul_mem (dd_mem a) ih
  · apply Subring.closure_le.mpr
    rintro x (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact Submodule.subset_span ⟨[], Equiv.swap i.castSucc i.succ, by simp [wordDD]⟩
    · have hi : i.castSucc ≠ i.succ := by
        intro h
        have hh := congrArg Fin.val h
        change i.val = i.val + 1 at hh
        omega
      let a : ↥(rootPairs n) := ⟨(i.castSucc,i.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact Submodule.subset_span ⟨[a],1,by simp [wordDD, single_one_one, a]; rfl⟩

noncomputable def polEmb : PolynomialSkew n →+* Skew n :=
  liftNCRingHom (singleOneRingHom.comp emb) (SkewMonoidAlgebra.of _ _) (by
    intro p w
    change scalar (emb (w • p)) * perm w = perm w * scalar (emb p)
    simp [single_mul_single, smul_emb])
@[local simp] lemma polEmb_single (w : W n) (p : R n) : polEmb (single w p) = single w (emb p) := by
  change liftNC (singleOneRingHom.comp emb).toAddMonoidHom (SkewMonoidAlgebra.of _ _) (single w p) = _
  rw [liftNC_single]
  change scalar (emb p) * perm w = _
  simp [single_mul_single]
lemma scalar_coeff (c : F n) (r : Skew n) (w : W n) : (scalar c * r).coeff w = c * r.coeff w := by
  classical
  induction r using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single a b => by_cases h : a = w <;> simp [single_mul_single, coeff_single, h]
  | add a b ha hb => simp [mul_add, ha, hb]
lemma polEmb_coeff (r : PolynomialSkew n) (w : W n) : (polEmb r).coeff w = emb (r.coeff w) := by
  classical
  induction r using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single a b => simp [coeff_single, Finsupp.single_apply]; split <;> simp_all
  | add a b ha hb => simp [ha, hb]

noncomputable abbrev powDen (n : ℕ) := emb (denominator n) ^ lengthBound n
noncomputable def unscale : PolynomialSkew n →ₗ[ℤ] Skew n :=
  ({ toFun := fun r => scalar (powDen n)⁻¹ * polEmb r
     map_zero' := by simp
     map_add' := by simp [mul_add] } : PolynomialSkew n →+ Skew n).toIntLinearMap
lemma unscale_coeff (r : PolynomialSkew n) (w : W n) :
    (unscale r).coeff w = emb (r.coeff w) / powDen n := by
  change (scalar (powDen n)⁻¹ * polEmb r).coeff w = _
  rw [scalar_coeff, polEmb_coeff, div_eq_mul_inv, mul_comm]
lemma unscale_inj : Function.Injective (unscale (n := n)) := by
  intro r s h
  apply coeff_injective
  apply Finsupp.ext
  intro w
  have H := congrArg (fun x : Skew n => x.coeff w) h
  change (unscale r).coeff w = (unscale s).coeff w at H
  rw [unscale_coeff, unscale_coeff] at H
  exact IsFractionRing.injective (R n) (F n) ((div_left_inj' (pow_ne_zero _ den_ne)).mp H)
lemma unscale_sum (r : PolynomialSkew n) :
    (∑ w : W n, single w (emb (r.coeff w) / powDen n)) = unscale r := by
  apply coeff_injective
  apply Finsupp.ext
  intro w
  rw [coeff_sum_single_univ, unscale_coeff]

lemma scaled_eq (ab : ↥(rootPairs n)) : polEmb (scaledDifference n ab) = scalar (emb (denominator n)) * dd ab.val := by
  classical
  let p := ((rootPairs n).erase ab.val).prod (root n)
  have h : p * root n ab.val = denominator n := Finset.prod_erase_mul _ _ ab.property
  have h' : emb p = emb (denominator n) * (emb (root n ab.val))⁻¹ := by
    rw [← h, map_mul, mul_assoc, mul_inv_cancel₀ (root_ne ab), mul_one]
  change polEmb (single 1 p - single _ p) = _
  simp only [map_sub, polEmb_single, dd, ← mul_assoc, scalar_mul, ← h', mul_sub, mul_one]
  rw [single_mul_single, one_smul, one_mul, mul_one]

lemma den_central (r : Skew n) : Commute (scalar (emb (denominator n))) r := by
  classical
  induction r using SkewMonoidAlgebra.induction_on with
  | zero => exact Commute.zero_right _
  | single a b =>
    change scalar (emb (denominator n)) * single a b = single a b * scalar (emb (denominator n))
    simp [single_mul_single, smul_emb, smul_den, mul_comm]
  | add a b ha hb => exact ha.add_right hb
lemma scaled_prod (l : List ↥(rootPairs n)) :
    polEmb (l.map (scaledDifference n)).prod = scalar (emb (denominator n) ^ l.length) * wordDD l := by
  induction l with
  | nil => simp [wordDD, single_one_one]
  | cons a l ih =>
    have hp : scalar (emb (denominator n) ^ l.length) = scalar (emb (denominator n)) ^ l.length := by
      exact map_pow (singleOneRingHom : F n →+* Skew n) _ _
    simp only [List.map_cons, List.prod_cons, map_mul, scaled_eq, ih, List.length_cons, wordDD]
    rw [hp, ← mul_assoc, mul_assoc (scalar _) (dd _), ← (den_central (dd a.val)).pow_left l.length |>.eq,
      ← mul_assoc, ← hp, scalar_mul, pow_succ', mul_assoc]

noncomputable def input (l : List ↥(rootPairs n)) (w : W n) : PolynomialSkew n :=
  single 1 (denominator n ^ (lengthBound n - l.length)) * (l.map (scaledDifference n)).prod * single w 1
lemma mem_cleared (r : PolynomialSkew n) : r ∈ clearedRows n ↔
    ∃ (l : List ↥(rootPairs n)) (w : W n), l.length ≤ lengthBound n ∧ r = input l w := by
  classical
  constructor
  · intro h
    unfold clearedRows at h
    simp only [List.mem_flatMap, List.mem_range, Finset.mem_toList, Finset.mem_univ, true_and,
      List.mem_map] at h
    obtain ⟨k, hk, word, w, rfl⟩ := h
    refine ⟨List.ofFn word, w, by simpa using hk, ?_⟩
    simp [input, List.map_ofFn, Function.comp_def]
  · rintro ⟨l, w, hl, rfl⟩
    unfold clearedRows
    simp only [List.mem_flatMap, List.mem_range, Finset.mem_toList, Finset.mem_univ, true_and,
      List.mem_map]
    refine ⟨l.length, by omega, l.get, w, ?_⟩
    simp [input]
lemma unscale_input (l : List ↥(rootPairs n)) (w : W n) (hl : l.length ≤ lengthBound n) :
    unscale (input l w) = wordDD l * perm w := by
  change scalar (powDen n)⁻¹ * polEmb (input l w) = _
  simp only [input, map_mul, polEmb_single, map_pow, map_one, scaled_prod]
  have H : scalar (emb (denominator n) ^ (lengthBound n - l.length)) * scalar (emb (denominator n) ^ l.length) = scalar (powDen n) := by
    rw [scalar_mul, ← pow_add, Nat.sub_add_cancel hl]
  rw [← mul_assoc (single 1 _) (scalar _) (wordDD l), H]
  simp only [← mul_assoc, scalar_mul, inv_mul_cancel₀ (pow_ne_zero _ den_ne), single_one_one, one_mul]

noncomputable def coord (w : W n) (m : Fin (n+1) →₀ ℕ) : PolynomialSkew n →ₗ[ℤ] ℤ :=
  ({ toFun := fun r => MvPolynomial.coeff m (r.coeff w)
     map_zero' := by simp
     map_add' := by simp } : PolynomialSkew n →+ ℤ).toIntLinearMap
noncomputable def lcols (l : List (PolynomialSkew n)) : List (PolynomialSkew n →ₗ[ℤ] ℤ) :=
  l.flatMap fun r =>
    (Finset.univ : Finset (W n)).toList.flatMap fun w =>
      (r.coeff w).support.toList.map fun m => coord w m
lemma lcols_eq (l : List (PolynomialSkew n)) :
    (lcols l).map (fun (c : PolynomialSkew n →ₗ[ℤ] ℤ) => (c : PolynomialSkew n → ℤ)) = columns n l := by
  simp only [lcols, columns, List.map_flatMap, List.map_map]
  rfl
lemma lcols_sep (l : List (PolynomialSkew n)) (x : PolynomialSkew n) (hx : x ∈ lspan l)
    (h : ∀ c ∈ lcols l, c x = 0) : x = 0 := by
  classical
  apply coeff_injective
  apply Finsupp.ext
  intro w
  apply MvPolynomial.ext
  intro m
  change coord w m x = 0
  by_cases H : ∃ r ∈ l, m ∈ (r.coeff w).support
  · rcases H with ⟨r, hr, hm⟩
    exact h _ (List.mem_flatMap.mpr ⟨r, hr,
      List.mem_flatMap.mpr ⟨w, by simp, List.mem_map.mpr ⟨m, by simpa using hm, rfl⟩⟩⟩)
  · apply (lspan_le (S := (coord w m).ker) ?_) hx
    intro r hr
    exact MvPolynomial.notMem_support_iff.mp (fun hm => H ⟨r, hr, hm⟩)

lemma map_lspan {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →ₗ[ℤ] N) (l : List M) :
    (lspan l).map f = lspan (l.map f) := by
  rw [lspan, Submodule.map_span]
  congr 1
  ext x
  exact ⟨fun ⟨y,hy,he⟩ => List.mem_map.mpr ⟨y,hy,he⟩,
    fun h => by obtain ⟨y,hy,he⟩ := List.mem_map.mp h; exact ⟨y,hy,he⟩⟩
lemma mapped_cleared : lspan ((clearedRows n).map unscale) = Submodule.span ℤ (normal n) := by
  apply le_antisymm
  · apply lspan_le
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,w,hl,rfl⟩ := (mem_cleared r).mp hr
    rw [unscale_input l w hl]
    exact Submodule.subset_span ⟨l,w,rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨l,w,rfl⟩
    by_cases hl : l.length ≤ lengthBound n
    · rw [← unscale_input l w hl]
      exact lspan_mem _ (List.mem_map_of_mem ((mem_cleared _).mpr ⟨l,w,hl,rfl⟩))
    · rw [wordDD, long_dd l (by omega), zero_mul]
      exact Submodule.zero_mem _
lemma lift_basis {N : Type*} [Ring N] (S : Subring N) (l : List N)
    (hs : lspan l = S.toAddSubgroup.toIntSubmodule) (hi : LinearIndependent ℤ l.get) :
    ∃ b : Module.Basis (Fin l.length) ℤ S, ∀ i, (↑(b i) : N) = l.get i := by
  let f : Fin l.length → S := fun i => ⟨l.get i, hs.le (lspan_mem l (List.get_mem l i))⟩
  let incl : S →ₗ[ℤ] N := S.subtype.toAddMonoidHom.toIntLinearMap
  have hi' : LinearIndependent ℤ f := by
    apply LinearIndependent.of_comp incl
    exact hi
  have hs' : Submodule.span ℤ (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    intro x hx
    have H : (x : N) ∈ (Submodule.span ℤ (Set.range f)).map incl := by
      rw [Submodule.map_span, ← Set.range_comp, show incl ∘ f = l.get from rfl, range_get]
      exact hs.ge x.property
    rcases H with ⟨y, hy, he⟩
    exact (Subtype.ext he : y = x) ▸ hy
  exact ⟨Module.Basis.mk hi' hs'.ge, fun i => by rw [Module.Basis.mk_apply]⟩
lemma map_get_indep {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (hf : Function.Injective f) (l : List M) (h : LinearIndependent ℤ l.get) :
    LinearIndependent ℤ (l.map f).get := by
  let e : Fin (l.map f).length ≃ Fin l.length := finCongr (List.length_map _)
  have H : (l.map f).get = (f ∘ l.get) ∘ e := by
    funext i
    simp [e, Function.comp_def, List.get_eq_getElem]
  rw [H]
  exact (h.map' f (LinearMap.ker_eq_bot.mpr hf)).comp e e.injective
lemma basisList_eq (n : ℕ) : basisList n = (echelon (lcols (clearedRows n)) (clearedRows n)).map unscale := by
  unfold basisList echelon
  dsimp only
  simp only [lcols_eq, unscale_sum]
end OMA.Work

open OMA.S_mo_452736 OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_452736.main := by
  intro n
  letI := fractionAction n
  dsimp only
  rw [basisList_eq]
  obtain ⟨hs, hi⟩ := echelon_correct (lcols (clearedRows n)) _ (lcols_sep _)
  refine lift_basis (heckeRing n) _ ?_ (map_get_indep unscale unscale_inj _ hi)
  rw [← map_lspan, hs, map_lspan, mapped_cleared]
  change (normalRing n).toAddSubgroup.toIntSubmodule = _
  rw [normalRing_eq]
