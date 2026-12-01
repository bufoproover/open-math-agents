import OMAStatements.S_mo_160497

/-!
# Automorphisms with an orbit transversal to a subgroup

Source: https://mathoverflow.net/questions/160497
Credit: @tbarton16

Let G be a finite group, H a subgroup of index 2, and φ an automorphism of G.
For a natural number d, say that φ is d-transversal to H if there is an
element h in H whose orbit under φ contains at least d distinct elements
and intersects H in exactly {h}. The orbit is the set of φʲ(h) for all
natural numbers j, including j = 0, for which φ⁰(h) = h.

For each natural number a, what is the greatest d for which some group G
of order a has an index-2 subgroup H and a d-transversal automorphism to H?
For positive even a, the answer is the least odd integer at least the
2-adic valuation of a. This value must be attained, and no larger d may
be attained by any such choice of G, H, and φ. For odd a or a = 0 there
is no such choice, even for d = 0.
-/

namespace Src.S_mo_160497

def DTransversal {G : Type*} [Group G] (d : ℕ) (H : Subgroup G)
    (φ : G ≃* G) : Prop :=
  ∃ h : G, h ∈ H ∧
    (let orbit : Set G := Set.range (fun j : ℕ => Nat.iterate (φ : G → G) j h)
     d ≤ orbit.ncard ∧ orbit ∩ (H : Set G) = {h})

def Attainable (a d : ℕ) : Prop :=
  ∃ (G : Type) (_ : Finite G) (grp : Group G),
    letI : Group G := grp
    Nat.card G = a ∧
      ∃ (H : Subgroup G) (φ : G ≃* G), H.index = 2 ∧ DTransversal d H φ

def Claim : Prop :=
    ∀ a : ℕ,
      ((0 < a ∧ Even a) →
        IsGreatest {d : ℕ | Attainable a d} (2 * (a.factorization 2 / 2) + 1)) ∧
      ((a = 0 ∨ Odd a) → ∀ d : ℕ, ¬ Attainable a d) 

end Src.S_mo_160497

open scoped BigOperators
open Function

namespace Src.S_mo_160497

abbrev C2 := Multiplicative (ZMod 2)

lemma c2_cases (x : C2) : x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  revert x
  decide

lemma c2_mul_self (x : C2) : x * x = 1 := by
  revert x
  decide

lemma orderOf_ofAdd_one : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
  apply orderOf_eq_prime _ (by decide)
  decide

lemma prod_eq_one_iff_even {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → C2) :
    (∏ i ∈ s, f i) = 1 ↔ Even (s.filter (fun i => f i ≠ 1)).card := by
  classical
  let t := s.filter (fun i => f i ≠ 1)
  have hsplit : (∏ i ∈ s, f i) = ∏ i ∈ t, f i := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun i => f i ≠ 1) f]
    have h1 : (∏ i ∈ s.filter (fun i => ¬ f i ≠ 1), f i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simpa using (Finset.mem_filter.mp hi).2
    rw [h1, mul_one]
  rw [hsplit]
  have hconst : ∀ i ∈ t, f i = Multiplicative.ofAdd (1 : ZMod 2) := by
    intro i hi
    rcases c2_cases (f i) with h | h
    · exact absurd h (Finset.mem_filter.mp hi).2
    · exact h
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hord := orderOf_ofAdd_one
  rw [pow_eq_one_iff_modEq, hord, Nat.modEq_zero_iff_dvd, even_iff_two_dvd]

lemma eq_top_of_lt_of_index_two {G : Type*} [Group G] {K L : Subgroup G}
    (hK : K.index = 2) (h : K < L) : L = ⊤ := by
  by_contra hL
  have hdvd : L.index ∣ 2 := hK ▸ Subgroup.index_dvd_of_le h.le
  have hne : L.index ≠ 1 := fun hh => hL (Subgroup.index_eq_one.mp hh)
  have hL2 : L.index = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd h1 hne
    · exact h2
  have hmul := Subgroup.relIndex_mul_index h.le
  rw [hL2, hK] at hmul
  have hr : K.relIndex L = 1 := by
    exact Nat.mul_right_cancel (by norm_num : 0 < 2) (by simpa using hmul)
  have hLK : L ≤ K := Subgroup.relIndex_eq_one.mp hr
  exact h.2 hLK

lemma eq_one_or_eq_of_ker_le {G : Type*} [Group G] {σ ψ : G →* C2}
    (hσ : σ.ker.index = 2) (h : σ.ker ≤ ψ.ker) : ψ = 1 ∨ ψ = σ := by
  by_cases hψ : ψ = 1
  · exact Or.inl hψ
  · right
    ext g
    by_cases hg : g ∈ σ.ker
    · have h1 : ψ g = 1 := h hg
      have h2 : σ g = 1 := hg
      rw [h1, h2]
    · have hψg : ψ g ≠ 1 := by
        intro hg1
        apply hψ
        have hlt : σ.ker < ψ.ker := by
          refine lt_of_le_of_ne h ?_
          intro heq
          exact hg (heq.symm ▸ hg1)
        have htop := eq_top_of_lt_of_index_two hσ hlt
        exact MonoidHom.ker_eq_top_iff.mp htop
      have hσg : σ g ≠ 1 := by
        intro hg1
        exact hg (MonoidHom.mem_ker.mpr hg1)
      rcases c2_cases (ψ g) with h1 | h1
      · exact absurd h1 hψg
      · rcases c2_cases (σ g) with h2 | h2
        · exact absurd h2 hσg
        · rw [h1, h2]

lemma range_eq_top_of_ne_one {G : Type*} [Group G] [Finite G] {σ : G →* C2}
    (hσ : σ ≠ 1) : σ.range = ⊤ := by
  have hcard : Nat.card C2 = 2 := by
    rw [Nat.card_eq_fintype_card]
    simp
  have hdvd : Nat.card σ.range ∣ 2 := by
    have := Subgroup.card_subgroup_dvd_card σ.range
    rwa [hcard] at this
  have hne : Nat.card σ.range ≠ 1 := by
    intro hh
    apply hσ
    have hr : σ.range = ⊥ := Subgroup.card_eq_one.mp hh
    exact MonoidHom.range_eq_bot_iff.mp hr
  have h2 : Nat.card σ.range = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd h1 hne
    · exact h2
  apply Subgroup.eq_top_of_card_eq
  rw [h2, hcard]
lemma index_ker_eq_two_of_ne_one {G : Type*} [Group G] [Finite G] {σ : G →* C2}
    (hσ : σ ≠ 1) : σ.ker.index = 2 := by
  rw [Subgroup.index_ker, range_eq_top_of_ne_one hσ]
  simp

lemma exists_sign {G : Type*} [Group G] {H : Subgroup G} (hH : H.index = 2) : ∃ σ : G →* C2, σ.ker = H := by
  classical
  let σ : G →* C2 := {
    toFun := fun g => if g ∈ H then 1 else Multiplicative.ofAdd (1 : ZMod 2)
    map_one' := by simp
    map_mul' := by
      intro a b
      by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
        simp [ha, hb, Subgroup.mul_mem_iff_of_index_two hH, c2_mul_self] }
  refine ⟨σ, ?_⟩
  ext g
  by_cases hg : g ∈ H <;> simp [σ, hg, MonoidHom.mem_ker]

def Indep {G : Type*} [Group G] {m : ℕ} (χ : Fin m → G →* C2) : Prop :=
  ∀ S : Finset (Fin m), (∏ i ∈ S, χ i) = 1 → S = ∅

lemma two_pow_dvd_card_of_indep {G : Type*} [Group G] [Finite G] {m : ℕ} {χ : Fin m → G →* C2}
    (h : Indep χ) : 2 ^ m ∣ Nat.card G := by
  induction m generalizing G with
  | zero =>
      simp
  | succ m ih =>
      let K := (χ 0).ker
      have h0ne : χ 0 ≠ 1 := by
        intro h0
        have hrel : (∏ i ∈ ({0} : Finset (Fin (m + 1))), χ i) = 1 := by
          simp [h0]
        have := h _ hrel
        simp at this
      have hK : K.index = 2 := index_ker_eq_two_of_ne_one h0ne
      have htail : Indep (fun i : Fin m => (χ i.succ).comp K.subtype) := by
        intro S hS
        let ψ : G →* C2 := ∏ i ∈ S, χ i.succ
        have hKψ : K ≤ ψ.ker := by
          intro k hk
          have h2 := DFunLike.congr_fun hS ⟨k, hk⟩
          apply MonoidHom.mem_ker.mpr
          dsimp [ψ]
          rw [MonoidHom.finsetProd_apply]
          simpa [MonoidHom.finsetProd_apply, MonoidHom.comp_apply] using h2
        rcases eq_one_or_eq_of_ker_le hK hKψ with hψ | hψ
        · have hrel : (∏ i ∈ S.map (Fin.succEmb m), χ i) = 1 := by
            rw [Finset.prod_map]
            exact hψ
          have := h _ hrel
          exact Finset.map_eq_empty.mp this
        · have hself : χ 0 * χ 0 = 1 := by
            ext g
            exact c2_mul_self (χ 0 g)
          have hrel : (∏ i ∈ insert 0 (S.map (Fin.succEmb m)), χ i) = 1 := by
            rw [Finset.prod_insert (by simp), Finset.prod_map]
            change χ 0 * ψ = 1
            rw [hψ]
            exact hself
          have := h _ hrel
          simp at this
      have hdvd : 2 ^ m ∣ Nat.card K := ih htail
      have hcard : Nat.card K * K.index = Nat.card G := Subgroup.card_mul_index K
      rw [hK] at hcard
      have : 2 ^ (m + 1) ∣ Nat.card K * 2 := by
        rcases hdvd with ⟨c, hc⟩
        exact ⟨c, by rw [hc, pow_succ]; ring⟩
      rwa [hcard] at this

lemma pow_apply_iterate {G : Type*} [Group G] (φ : G ≃* G) (i : ℕ) (g : G) :
    (φ ^ i) g = φ^[i] g := by
  induction i generalizing g with
  | zero => rfl
  | succ i ih =>
      rw [pow_succ, MulAut.mul_apply, ih]
      exact (Function.iterate_succ_apply φ i g).symm

lemma minimalPeriod_le_of_transversal {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H.index = 2) {φ : G ≃* G} {h : G} (hh : h ∈ H)
    (hinter : Set.range (fun j => φ^[j] h) ∩ (H : Set G) = {h}) :
    minimalPeriod φ h ≤ 2 * ((Nat.card G).factorization 2 / 2) + 1 := by
  classical
  have hper : h ∈ periodicPts φ := by
    obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun j => φ^[j] h)
    have aux : ∀ {m n : ℕ}, m < n → φ^[m] h = φ^[n] h → h ∈ periodicPts φ := by
      intro m n hlt heq
      refine mem_periodicPts.mpr ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
      have hinj : Function.Injective φ^[m] := φ.injective.iterate m
      apply hinj
      calc φ^[m] (φ^[n - m] h) = φ^[m + (n - m)] h := (Function.iterate_add_apply φ m (n - m) h).symm
        _ = φ^[n] h := by rw [Nat.add_sub_cancel' hlt.le]
        _ = φ^[m] h := heq.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact aux hlt heq
    · exact aux hgt heq.symm
  set k := minimalPeriod φ h with hkdef
  have hkpos : 0 < k := minimalPeriod_pos_of_mem_periodicPts hper
  have hmem : ∀ n : ℕ, φ^[n] h ∈ H ↔ k ∣ n := by
    intro n
    constructor
    · intro hn
      have hmem2 : φ^[n] h ∈ Set.range (fun j => φ^[j] h) ∩ (H : Set G) := ⟨⟨n, rfl⟩, hn⟩
      rw [hinter] at hmem2
      have heq : φ^[n] h = h := Set.mem_singleton_iff.mp hmem2
      exact isPeriodicPt_iff_minimalPeriod_dvd.mp heq
    · intro hdvd
      have heq : φ^[n] h = h := isPeriodicPt_iff_minimalPeriod_dvd.mpr hdvd
      rw [heq]
      exact hh
  obtain ⟨σ, hσker⟩ := exists_sign hH
  have hσne : ∀ x : G, σ x ≠ 1 ↔ x ∉ H := by
    intro x
    constructor
    · intro hx hmemx
      apply hx
      have : x ∈ σ.ker := by rw [hσker]; exact hmemx
      exact MonoidHom.mem_ker.mp this
    · intro hx h1
      apply hx
      have : x ∈ σ.ker := MonoidHom.mem_ker.mpr h1
      rw [hσker] at this
      exact this
  set m := 2 * (k / 2) with hmdef
  have hmle : m ≤ k := by
    rw [hmdef]
    exact Nat.mul_div_le k 2
  have hmeven : Even m := by
    rw [hmdef]
    exact even_two_mul (k / 2)
  let χ : Fin m → G →* C2 := fun i => σ.comp ((φ ^ i.val).toMonoidHom)
  have hχ : ∀ (i : Fin m) (j : ℕ), χ i (φ^[j] h) = σ (φ^[i.val + j] h) := by
    intro i j
    change σ ((φ ^ i.val) (φ^[j] h)) = σ (φ^[i.val + j] h)
    rw [pow_apply_iterate, ← Function.iterate_add_apply]
  have hindep : Indep χ := by
    intro S hS
    have heval : ∀ j : ℕ, (∏ i ∈ S, χ i (φ^[j] h)) = 1 := by
      intro j
      have := DFunLike.congr_fun hS (φ^[j] h)
      simpa [MonoidHom.finsetProd_apply] using this
    -- parity for each shift
    have hpar : ∀ j : ℕ, Even (S.filter (fun i => ¬ k ∣ (i.val + j))).card := by
      intro j
      have hp := (prod_eq_one_iff_even S (fun i => χ i (φ^[j] h))).mp (heval j)
      have hfilter : S.filter (fun i => χ i (φ^[j] h) ≠ 1) =
          S.filter (fun i => ¬ k ∣ (i.val + j)) := by
        apply Finset.filter_congr
        intro i hi
        rw [hχ i j]
        exact (hσne _).trans (not_congr (hmem (i.val + j)))
      rwa [hfilter] at hp
    have key : ∀ i : Fin m, i ∈ S ↔ Odd S.card := by
      intro i
      let j := k - i.val
      have hi_lt_k : i.val < k := lt_of_lt_of_le i.isLt hmle
      have hij : i.val + j = k := Nat.add_sub_cancel' hi_lt_k.le
      have hdi : k ∣ i.val + j := hij ▸ dvd_refl k
      have huniq : ∀ x : Fin m, k ∣ (x.val + j) → x = i := by
        intro x hx
        have hx_lt_k : x.val < k := lt_of_lt_of_le x.isLt hmle
        have hmod : x.val ≡ i.val [MOD k] := by
          have h1 : x.val + j ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr hx
          have h2 : i.val + j ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr hdi
          exact Nat.ModEq.add_right_cancel' j (h1.trans h2.symm)
        exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hmod hx_lt_k hi_lt_k)
      have hcardP : (S.filter (fun x => k ∣ (x.val + j))).card = if i ∈ S then 1 else 0 := by
        by_cases hiS : i ∈ S
        · have hf : S.filter (fun x => k ∣ (x.val + j)) = {i} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro hx
              exact huniq x hx.2
            · intro hx
              subst x
              exact ⟨hiS, hdi⟩
          rw [if_pos hiS, hf]
          simp
        · have hf : S.filter (fun x => k ∣ (x.val + j)) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro x hx
            have hxf := Finset.mem_filter.mp hx
            exact hiS (huniq x hxf.2 ▸ hxf.1)
          rw [if_neg hiS, hf]
          simp
      have hp := hpar j
      have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => k ∣ (x.val + j))
      constructor
      · intro hiS
        rw [if_pos hiS] at hcardP
        rcases hp with ⟨r, hr⟩
        exact ⟨r, by omega⟩
      · intro hodd
        by_contra hiS
        rw [if_neg hiS] at hcardP
        rcases hp with ⟨r, hr⟩
        rcases hodd with ⟨s0, hs0⟩
        omega
    by_cases hodd : Odd S.card
    · exfalso
      have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => (key i).mpr hodd
      have hcard : S.card = m := by
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      rcases hmeven with ⟨r, hr⟩
      rcases hodd with ⟨s0, hs0⟩
      omega
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hodd ((key i).mp hi)
  have hdvd : 2 ^ m ∣ Nat.card G := two_pow_dvd_card_of_indep hindep
  have hmv : m ≤ (Nat.card G).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.card_pos.ne')).mp hdvd
  -- derive k ≤ formula
  have hkdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  have hvdiv : (Nat.card G).factorization 2 =
      2 * ((Nat.card G).factorization 2 / 2) + (Nat.card G).factorization 2 % 2 :=
    (Nat.div_add_mod _ 2).symm
  have hmodk : k % 2 < 2 := Nat.mod_lt k (by norm_num)
  have hmodv : (Nat.card G).factorization 2 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega


lemma ncard_range_iterate_eq_minimalPeriod {G : Type*} [Group G] [Finite G] (φ : G ≃* G) (h : G)
    (hper : h ∈ periodicPts φ) :
    (Set.range (fun j => φ^[j] h)).ncard = minimalPeriod φ h := by
  classical
  set k := minimalPeriod φ h with hkdef
  have hkpos : 0 < k := minimalPeriod_pos_of_mem_periodicPts hper
  have hrange : Set.range (fun j => φ^[j] h) =
      (Finset.image (fun j => φ^[j] h) (Finset.range k) : Set G) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      apply Finset.mem_coe.mpr
      apply Finset.mem_image.mpr
      exact ⟨j % k, Finset.mem_range.mpr (Nat.mod_lt j hkpos), iterate_mod_minimalPeriod_eq⟩
    · intro hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, hj, rfl⟩
      exact ⟨j, rfl⟩
  rw [hrange, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  apply iterate_injOn_Iio_minimalPeriod (f := (φ : G → G)) (x := h)
  · simpa using Finset.mem_range.mp ha
  · simpa using Finset.mem_range.mp hb
  · exact hab


lemma mem_periodicPts_of_finite {G : Type*} [Group G] [Finite G] (φ : G ≃* G) (h : G) :
    h ∈ periodicPts φ := by
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun j => φ^[j] h)
  have aux : ∀ {m n : ℕ}, m < n → φ^[m] h = φ^[n] h → h ∈ periodicPts φ := by
    intro m n hlt heq
    refine mem_periodicPts.mpr ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    have hinj : Function.Injective φ^[m] := φ.injective.iterate m
    apply hinj
    calc φ^[m] (φ^[n - m] h) = φ^[m + (n - m)] h := (Function.iterate_add_apply φ m (n - m) h).symm
      _ = φ^[n] h := by rw [Nat.add_sub_cancel' hlt.le]
      _ = φ^[m] h := heq.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux hlt heq
  · exact aux hgt heq.symm

lemma d_le_of_dtransversal {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H.index = 2) {φ : G ≃* G} {d : ℕ} (hd : DTransversal d H φ) :
    d ≤ 2 * ((Nat.card G).factorization 2 / 2) + 1 := by
  obtain ⟨h, hh, hdcard, hinter⟩ := hd
  have hper := mem_periodicPts_of_finite φ h
  have hncard := ncard_range_iterate_eq_minimalPeriod φ h hper
  have hle := minimalPeriod_le_of_transversal hH hh hinter
  exact hdcard.trans (hncard.trans_le hle)


lemma attainable_pos {a d : ℕ} (h : Attainable a d) : 0 < a := by
  obtain ⟨G, finG, grp, hcard, H, φ, hindex, hd⟩ := h
  letI := grp
  haveI := finG
  have : 0 < Nat.card G := Nat.card_pos
  rwa [hcard] at this

lemma two_dvd_of_attainable {a d : ℕ} (h : Attainable a d) : 2 ∣ a := by
  obtain ⟨G, finG, grp, hcard, H, φ, hindex, hd⟩ := h
  letI := grp
  haveI := finG
  have hcm := Subgroup.card_mul_index H
  rw [hindex, hcard] at hcm
  exact ⟨Nat.card H, hcm.symm.trans (mul_comm _ _)⟩



lemma iterate_prodCongr {G C : Type*} [Group G] [Group C] (φ : G ≃* G) (h : G) (j : ℕ) :
    (φ.prodCongr (MulEquiv.refl C))^[j] (h, 1) = (φ^[j] h, 1) := by
  induction j generalizing h with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply, show φ.prodCongr (MulEquiv.refl C) (h, 1) = (φ h, 1) from rfl,
        ih (φ h), Function.iterate_succ_apply]

lemma dtransversal_prod {G C : Type*} [Group G] [Group C] {d : ℕ} {H : Subgroup G}
    {φ : G ≃* G} (hd : DTransversal d H φ) :
    DTransversal d (H.prod (⊤ : Subgroup C)) (φ.prodCongr (MulEquiv.refl C)) := by
  obtain ⟨h, hh, hdcard, hinter⟩ := hd
  let f := φ.prodCongr (MulEquiv.refl C)
  have iter : ∀ j : ℕ, f^[j] (h, 1) = (φ^[j] h, 1) := fun j => iterate_prodCongr φ h j
  have horbit : Set.range (fun j => f^[j] (h, 1)) =
      (fun g => (g, 1)) '' Set.range (fun j => φ^[j] h) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨φ^[j] h, ⟨j, rfl⟩, (iter j).symm⟩
    · rintro ⟨g, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, iter j⟩
  have hncard : (Set.range (fun j => f^[j] (h, 1))).ncard =
      (Set.range (fun j => φ^[j] h)).ncard := by
    rw [horbit]
    apply Set.ncard_image_of_injective
    intro a b hab
    exact congr_arg Prod.fst hab
  refine ⟨(h, 1), ?_, ?_⟩
  · exact Subgroup.mem_prod.mpr ⟨hh, Subgroup.mem_top 1⟩
  · dsimp
    refine ⟨?_, ?_⟩
    · rwa [hncard]
    · ext x
      constructor
      · rintro ⟨hxrange, hxH⟩
        rcases hxrange with ⟨j, rfl⟩
        dsimp at hxH ⊢
        rw [iter j] at hxH ⊢
        have hmemH : φ^[j] h ∈ H := by
          have := Subgroup.mem_prod.mp hxH
          exact this.1
        have hmem : φ^[j] h ∈ Set.range (fun j => φ^[j] h) ∩ (H : Set G) := ⟨⟨j, rfl⟩, hmemH⟩
        rw [hinter] at hmem
        have heq := Set.mem_singleton_iff.mp hmem
        exact Set.mem_singleton_iff.mpr (Prod.ext heq rfl)
      · intro hx
        have hxl := Set.mem_singleton_iff.mp hx
        subst x
        refine ⟨⟨0, rfl⟩, ?_⟩
        exact Subgroup.mem_prod.mpr ⟨hh, Subgroup.mem_top 1⟩


def prodHom (n : ℕ) [NeZero n] : (ZMod n → C2) →* C2 :=
  ∏ i, Pi.evalMonoidHom (fun _ : ZMod n => C2) i

def shiftEquiv (n : ℕ) : (ZMod n → C2) ≃* (ZMod n → C2) where
  toFun x i := x (i - 1)
  invFun x i := x (i + 1)
  left_inv x := by
    funext i
    simp
  right_inv x := by
    funext i
    simp
  map_mul' x y := rfl

lemma prodHom_shift (n : ℕ) [NeZero n] (x : ZMod n → C2) :
    prodHom n (shiftEquiv n x) = prodHom n x := by
  unfold prodHom
  simp only [MonoidHom.finsetProd_apply, Pi.evalMonoidHom_apply]
  dsimp [shiftEquiv]
  exact Equiv.prod_comp (Equiv.subRight (1 : ZMod n)) x

lemma shiftEquiv_iterate (n : ℕ) (j : ℕ) (x : ZMod n → C2) (i : ZMod n) :
    (shiftEquiv n)^[j] x i = x (i - j) := by
  induction j generalizing x i with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply, ih (shiftEquiv n x) i]
      dsimp [shiftEquiv]
      congr 1
      push_cast
      ring


lemma ofAdd_one_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
  decide

def hvec (n : ℕ) : ZMod n → C2 := fun i => if i = 0 then 1 else Multiplicative.ofAdd 1

lemma hvec_zero (n : ℕ) : hvec n 0 = 1 := by
  simp [hvec]

lemma hvec_ne_one {n : ℕ} {i : ZMod n} (hi : i ≠ 0) : hvec n i ≠ 1 := by
  simp [hvec, hi, ofAdd_one_ne_one]

lemma prodHom_hvec {n : ℕ} [NeZero n] (heven : Even (n - 1)) : prodHom n (hvec n) = 1 := by
  unfold prodHom
  simp only [MonoidHom.finsetProd_apply, Pi.evalMonoidHom_apply]
  apply (prod_eq_one_iff_even Finset.univ (hvec n)).mpr
  have hfilter : Finset.univ.filter (fun i => hvec n i ≠ 1) = Finset.univ.erase 0 := by
    ext i
    simp [hvec, ofAdd_one_ne_one]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  exact heven

lemma attainable_two_pow {r : ℕ} (hr : 0 < r) : Attainable (2 ^ (2 * r)) (2 * r + 1) := by
  classical
  let n := 2 * r + 1
  haveI : NeZero n := ⟨by omega⟩
  have hn1 : 1 < n := by omega
  haveI : Fact (1 < n) := ⟨hn1⟩
  have hnpos : 0 < n := by omega
  let A := (prodHom n).ker
  have hprodne : prodHom n ≠ 1 := by
    intro hp
    let x : ZMod n → C2 := fun i => if i = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1
    have hx : prodHom n x = Multiplicative.ofAdd (1 : ZMod 2) := by
      unfold prodHom
      simp only [MonoidHom.finsetProd_apply, Pi.evalMonoidHom_apply]
      apply Finset.prod_eq_single 0
      · intro i hi hi0
        simp [x, hi0]
      · intro h0
        simp at h0
    have hone : (1 : (ZMod n → C2) →* C2) x = Multiplicative.ofAdd (1 : ZMod 2) := by
      rw [← hp]
      exact hx
    exact ofAdd_one_ne_one hone.symm
  have hindexA : A.index = 2 := index_ker_eq_two_of_ne_one hprodne
  have hcardPi : Nat.card (ZMod n → C2) = 2 ^ n := by
    rw [Nat.card_pi]
    simp [ZMod.card]
  have hcardA : Nat.card A = 2 ^ (2 * r) := by
    have hcm := Subgroup.card_mul_index A
    rw [hindexA, hcardPi] at hcm
    have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [h2] at hcm
    have hA' : Nat.card A = 2 ^ (n - 1) := Nat.mul_right_cancel (by norm_num) hcm
    rw [hA']
    congr 1
  let φA : A ≃* A := {
    toFun := fun x => ⟨shiftEquiv n x.val, by
      apply MonoidHom.mem_ker.mpr
      exact (prodHom_shift n x.val).trans (MonoidHom.mem_ker.mp x.2)⟩
    invFun := fun x => ⟨(shiftEquiv n).symm x.val, by
      apply MonoidHom.mem_ker.mpr
      have h := prodHom_shift n ((shiftEquiv n).symm x.val)
      rw [(shiftEquiv n).apply_symm_apply x.val] at h
      exact h.symm.trans (MonoidHom.mem_ker.mp x.2)⟩
    left_inv x := Subtype.ext ((shiftEquiv n).left_inv x.val)
    right_inv x := Subtype.ext ((shiftEquiv n).right_inv x.val)
    map_mul' x y := Subtype.ext ((shiftEquiv n).map_mul x.val y.val) }
  have hφAiter : ∀ (j : ℕ) (x : A), (φA^[j] x).val = (shiftEquiv n)^[j] x.val := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
        intro x
        rw [Function.iterate_succ_apply, ih (φA x)]
        rfl
  have heven : Even (n - 1) := by
    exact ⟨r, by omega⟩
  let hA : A := ⟨hvec n, by
    apply MonoidHom.mem_ker.mpr
    exact prodHom_hvec heven⟩
  let coord : A →* C2 := (Pi.evalMonoidHom (fun _ : ZMod n => C2) 0).comp A.subtype
  let H : Subgroup A := coord.ker
  have hcoordne : coord ≠ 1 := by
    intro hc
    let y : A := ⟨shiftEquiv n (hvec n), by
      apply MonoidHom.mem_ker.mpr
      exact (prodHom_shift n (hvec n)).trans (MonoidHom.mem_ker.mp hA.2)⟩
    have hy : coord y = hvec n (-1) := by
      change (shiftEquiv n (hvec n)) 0 = hvec n (-1)
      simp [shiftEquiv]
    have h1 : coord y = 1 := by
      rw [hc]
      rfl
    apply hvec_ne_one (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod n) ≠ 0))
    rw [← hy]
    exact h1
  have hindexH : H.index = 2 := index_ker_eq_two_of_ne_one hcoordne
  have hHmem : hA ∈ H := by
    apply MonoidHom.mem_ker.mpr
    change hvec n 0 = 1
    exact hvec_zero n
  have hper := mem_periodicPts_of_finite φA hA
  have hperiod : IsPeriodicPt φA n hA := by
    apply Subtype.ext
    funext i
    change (φA^[n] hA).val i = hA.val i
    rw [hφAiter, shiftEquiv_iterate]
    change hvec n (i - n) = hvec n i
    congr 1
    rw [ZMod.natCast_self n, sub_zero]
  have hmin : minimalPeriod φA hA = n := by
    apply le_antisymm (IsPeriodicPt.minimalPeriod_le hnpos hperiod)
    by_contra hlt
    have hlt' : minimalPeriod φA hA < n := lt_of_not_ge hlt
    have hpos := minimalPeriod_pos_of_mem_periodicPts hper
    have hne : (0 : ZMod n) - minimalPeriod φA hA ≠ 0 := by
      intro h0
      have hk0 : (minimalPeriod φA hA : ZMod n) = 0 := (sub_eq_zero.mp h0).symm
      have hdvd := (ZMod.natCast_eq_zero_iff (minimalPeriod φA hA) n).mp hk0
      exact not_le_of_gt hlt' (Nat.le_of_dvd hpos hdvd)
    have heq := iterate_minimalPeriod (f := (φA : A → A)) (x := hA)
    have hcoord : (φA^[minimalPeriod φA hA] hA).val 0 = hA.val 0 := by
      rw [heq]
    rw [hφAiter, shiftEquiv_iterate] at hcoord
    exact hvec_ne_one hne (hcoord.trans (hvec_zero n))
  have hmemA : ∀ j : ℕ, φA^[j] hA ∈ H ↔ n ∣ j := by
    intro j
    have hcoordj : coord (φA^[j] hA) = hvec n (0 - j) := by
      change (φA^[j] hA).val 0 = _
      rw [hφAiter, shiftEquiv_iterate]
    constructor
    · intro hj
      have hc := MonoidHom.mem_ker.mp hj
      rw [hcoordj] at hc
      by_contra hndvd
      apply hvec_ne_one _ hc
      intro h0
      apply hndvd
      exact (ZMod.natCast_eq_zero_iff j n).mp (sub_eq_zero.mp h0).symm
    · intro hdvd
      apply MonoidHom.mem_ker.mpr
      rw [hcoordj]
      have h0 : (0 : ZMod n) - j = 0 := by
        rw [zero_sub, neg_eq_zero, ZMod.natCast_eq_zero_iff]
        exact hdvd
      rw [h0, hvec_zero]
  have hinterA : Set.range (fun j => φA^[j] hA) ∩ (H : Set A) = {hA} := by
    ext y
    constructor
    · rintro ⟨⟨j, rfl⟩, hyH⟩
      have hj := (hmemA j).mp hyH
      have heq : φA^[j] hA = hA := isPeriodicPt_iff_minimalPeriod_dvd.mpr (hmin.symm ▸ hj)
      exact Set.mem_singleton_iff.mpr heq
    · intro hy
      have hyl := Set.mem_singleton_iff.mp hy
      subst y
      exact ⟨⟨0, rfl⟩, hHmem⟩
  refine ⟨A, inferInstance, inferInstance, hcardA, H, φA, hindexH, ?_⟩
  exact ⟨hA, hHmem, by
    dsimp
    refine ⟨?_, hinterA⟩
    rw [ncard_range_iterate_eq_minimalPeriod φA hA hper, hmin]⟩


lemma attainable_mul {a c d : ℕ} (hA : Attainable a d) {C : Type} [Group C] [Finite C]
    (hC : Nat.card C = c) : Attainable (a * c) d := by
  obtain ⟨G, finG, grp, hcard, H, φ, hindex, hd⟩ := hA
  letI := grp
  haveI := finG
  refine ⟨G × C, inferInstance, inferInstance, ?_, H.prod ⊤, φ.prodCongr (MulEquiv.refl C), ?_,
    dtransversal_prod hd⟩
  · rw [Nat.card_prod, hcard, hC]
  · rw [Subgroup.index_prod, hindex, Subgroup.index_top, mul_one]


lemma attainable_two : Attainable 2 1 := by
  refine ⟨C2, inferInstance, inferInstance, ?_, ⊥, MulEquiv.refl C2, ?_, ?_⟩
  · change Nat.card C2 = 2
    rw [Nat.card_eq_fintype_card]
    simp
  · rw [Subgroup.index_bot]
    change Nat.card C2 = 2
    rw [Nat.card_eq_fintype_card]
    simp
  · refine ⟨1, Subgroup.mem_bot.mpr rfl, ?_⟩
    dsimp
    have hrange : Set.range (fun j => (id : C2 → C2)^[j] 1) = {1} := by
      apply Set.range_eq_singleton
      intro j
      exact Function.iterate_fixed rfl j
    refine ⟨?_, ?_⟩
    · rw [hrange, Set.ncard_singleton]
    · rw [hrange]
      exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (Subgroup.mem_bot.mpr rfl))


lemma card_C2 : Nat.card C2 = 2 := by
  rw [Nat.card_eq_fintype_card]
  simp

lemma attainable_two_pow_general {v : ℕ} (hv : 0 < v) :
    Attainable (2 ^ v) (2 * (v / 2) + 1) := by
  set r := v / 2 with hrdef
  have hvdiv := Nat.div_add_mod v 2
  have hmod : v % 2 < 2 := Nat.mod_lt v (by norm_num)
  by_cases hr : 0 < r
  · have hbase := attainable_two_pow hr
    by_cases hmod0 : v % 2 = 0
    · have hveq : v = 2 * r := by omega
      rw [hveq]
      exact hbase
    · have hveq : v = 2 * r + 1 := by omega
      have hpow : 2 ^ (2 * r) * 2 = 2 ^ v := by
        rw [← pow_succ]
        congr 1
        omega
      rw [← hpow]
      exact attainable_mul hbase card_C2
  · have hr0 : r = 0 := by omega
    have hv1 : v = 1 := by omega
    subst v
    rw [hr0]
    simpa using attainable_two


lemma attainable_of_even {a : ℕ} (ha0 : 0 < a) (haeven : Even a) :
    Attainable a (2 * (a.factorization 2 / 2) + 1) := by
  have h2dvd : 2 ∣ a := even_iff_two_dvd.mp haeven
  have hv : 0 < a.factorization 2 := Nat.Prime.factorization_pos_of_dvd Nat.prime_two ha0.ne' h2dvd
  have hvm : 2 ^ a.factorization 2 * ordCompl[2] a = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hm : 0 < ordCompl[2] a := Nat.ordCompl_pos 2 ha0.ne'
  haveI : NeZero (ordCompl[2] a) := ⟨hm.ne'⟩
  have hC : Nat.card (Multiplicative (ZMod (ordCompl[2] a))) = ordCompl[2] a := by
    rw [Nat.card_eq_fintype_card]
    simp
  have hbase := attainable_two_pow_general hv
  have hfinal := attainable_mul hbase hC
  rw [hvm] at hfinal
  exact hfinal

end Src.S_mo_160497

theorem Task.claim_holds : Src.S_mo_160497.Claim := by
  intro a
  constructor
  · intro ha
    refine ⟨?_, ?_⟩
    · exact Src.S_mo_160497.attainable_of_even ha.1 ha.2
    · intro d hd
      obtain ⟨G, finG, grp, hcard, H, φ, hindex, htrans⟩ := hd
      letI := grp
      haveI := finG
      have hle := Src.S_mo_160497.d_le_of_dtransversal hindex htrans
      rwa [hcard] at hle
  · intro hcase d hd
    rcases hcase with rfl | hodd
    · have hpos := Src.S_mo_160497.attainable_pos hd
      omega
    · have h2 := Src.S_mo_160497.two_dvd_of_attainable hd
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)

namespace Src.S_mo_160497.Bridge

lemma nsmul_apply {G : Type} [AddGroup G] (φ : AddAut G) (j : ℕ) (h : G) :
    (j • φ) h = φ^[j] h := by
  induction j generalizing h with
  | zero => simp
  | succ j ih => rw [succ_nsmul, AddAut.coe_add, Function.comp_apply, ih, Function.iterate_succ_apply]

lemma orbit_eq {G : Type} [AddGroup G] (φ : AddAut G) (h : G) :
    OMA.S_mo_160497.orbit φ h = Set.range fun j : ℕ => φ^[j] h := by
  ext x
  simp only [OMA.S_mo_160497.orbit, Set.mem_range, nsmul_apply]

lemma iterate_toMultiplicative {G : Type} [AddGroup G] (φ : AddAut G) (j : ℕ) (h : G) :
    (⇑(AddEquiv.toMultiplicative φ))^[j] (Multiplicative.ofAdd h) = Multiplicative.ofAdd (φ^[j] h) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

lemma iterate_toAdditive {G : Type} [Group G] (φ : G ≃* G) (j : ℕ) (h : G) :
    (⇑(MulEquiv.toAdditive φ))^[j] (Additive.ofMul h) = Additive.ofMul (φ^[j] h) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

lemma attainable_to {a d : ℕ} (hm : OMA.S_mo_160497.attainable a d) :
    Src.S_mo_160497.Attainable a d := by
  obtain ⟨G, _, hfin, hcard, H, φ, h, hidx, hh, hd, hint⟩ := hm
  refine ⟨Multiplicative G, hfin, inferInstance, hcard, AddSubgroup.toSubgroup H,
    AddEquiv.toMultiplicative φ, by rw [AddSubgroup.index_toSubgroup]; exact hidx,
    Multiplicative.ofAdd h, hh, ?_⟩
  dsimp only
  simp only [iterate_toMultiplicative]
  rw [orbit_eq] at hd hint
  exact ⟨hd, hint⟩

lemma attainable_of {a d : ℕ} (hs : Src.S_mo_160497.Attainable a d) :
    OMA.S_mo_160497.attainable a d := by
  obtain ⟨G, hfin, grp, hcard, H, φ, hidx, h, hh, hd, hint⟩ := hs
  refine ⟨Additive G, inferInstance, hfin, hcard, Subgroup.toAddSubgroup H,
    MulEquiv.toAdditive φ, Additive.ofMul h, by rw [Subgroup.index_toAddSubgroup]; exact hidx,
    hh, ?_⟩
  rw [orbit_eq]
  simp only [iterate_toAdditive]
  exact ⟨hd, hint⟩

end Src.S_mo_160497.Bridge

open Src.S_mo_160497.Bridge in
theorem OMA.solution : type_of% @OMA.S_mo_160497.main := by
  intro a
  have hset : {d | OMA.S_mo_160497.attainable a d} = {d | Src.S_mo_160497.Attainable a d} :=
    Set.ext fun d => ⟨attainable_to, attainable_of⟩
  rw [hset]
  have hc := Task.claim_holds a
  split_ifs with ha
  · exact hc.1 ⟨ha.1, even_iff_two_dvd.mpr ha.2⟩
  · have hcase : a = 0 ∨ Odd a := by
      rcases Nat.eq_zero_or_pos a with h0 | hpos
      · exact Or.inl h0
      · exact Or.inr (Nat.not_even_iff_odd.mp fun he => ha ⟨hpos, even_iff_two_dvd.mp he⟩)
    exact Set.eq_empty_iff_forall_notMem.mpr (hc.2 hcase)
