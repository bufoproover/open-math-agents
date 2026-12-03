import OMAStatements.S_mo_253135

open scoped BigOperators
open Set Submodule Module Module.End

namespace OMA.OrbitPartition
universe u v
section
variable {ι : Type u} {V : Type v} [AddCommGroup V] [Module ℂ V]

noncomputable def join (A : ι → Set V) (t : Finset ι) := span ℂ (⋃ i ∈ (t : Set ι), A i)

lemma join_union [DecidableEq ι] (A : ι → Set V) (t s : Finset ι) : join A (t ∪ s) = join A t ⊔ join A s := by
  rw [join, join, join, ← span_union]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_union, Set.mem_union]
  aesop

lemma join_map {W : Type*} [AddCommGroup W] [Module ℂ W] (q : V →ₗ[ℂ] W) (A : ι → Set V) (s : Finset ι) :
    join (fun i => q '' A i) s = (join A s).map q := by
  rw [join, join, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
  aesop

lemma rank_quot [FiniteDimensional ℂ V] (P W : Submodule ℂ V) :
    finrank ℂ (P ⊔ W : Submodule ℂ V) = finrank ℂ (P.map W.mkQ) + finrank ℂ W := by
  let f := W.mkQ.comp ((P ⊔ W : Submodule ℂ V).subtype)
  have hr : LinearMap.range f = P.map W.mkQ := by
    simp [f, LinearMap.range_comp, Submodule.map_sup]
  have hk : LinearMap.ker f = W.comap ((P ⊔ W : Submodule ℂ V).subtype) := by
    simp [f, LinearMap.ker_comp]
  have hm : (LinearMap.ker f).map ((P ⊔ W : Submodule ℂ V).subtype) = W := by
    rw [hk, Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr le_sup_right]
  have hdim : finrank ℂ W = finrank ℂ (LinearMap.ker f) := (congrArg (fun p : Submodule ℂ V => finrank ℂ p) hm).symm.trans (Submodule.finrank_map_subtype_eq _ _)
  rw [← hr, hdim]
  exact (LinearMap.finrank_range_add_finrank_ker f).symm
end

set_option maxHeartbeats 800000 in
lemma rado {ι : Type u} (s : Finset ι) :
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (A : ι → Set V),
    (∀ t ⊆ s, t.card ≤ finrank ℂ (join A t)) →
    ∃ f : ι → V, (∀ i ∈ s, f i ∈ A i) ∧ LinearIndepOn ℂ f (s : Set ι) := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  intro V _ _ _ A hr
  by_cases hs : s.Nonempty
  · have first : ∃ t ⊆ s, t.Nonempty ∧ ∃ W : Submodule ℂ V, ∃ f : ι → V,
        (∀ i ∈ t, f i ∈ A i ∧ f i ∈ W) ∧ LinearIndepOn ℂ f (t : Set ι) ∧
        (∀ p ⊆ s \ t, p.card ≤ finrank ℂ ((join A p).map W.mkQ)) := by
      by_cases ht : ∃ t ⊂ s, t.Nonempty ∧ t.card = finrank ℂ (join A t)
      · obtain ⟨t, hts, ht, heq⟩ := ht
        obtain ⟨f, hf, hfi⟩ := ih t hts A (fun p hp => hr p (hp.trans hts.le))
        refine ⟨t, hts.le, ht, join A t, f, ?_, hfi, ?_⟩
        · intro i hi
          exact ⟨hf i hi, subset_span (by simp only [Set.mem_iUnion, Finset.mem_coe]; exact ⟨i, hi, hf i hi⟩)⟩
        · intro p hp
          have hps : p ⊆ s := hp.trans Finset.sdiff_subset
          have hd : Disjoint p t := Finset.disjoint_left.mpr fun i hi hit => (Finset.mem_sdiff.mp (hp hi)).2 hit
          have hle := hr (p ∪ t) (Finset.union_subset hps hts.le)
          rw [Finset.card_union_of_disjoint hd, join_union, rank_quot, ← heq] at hle
          omega
      · obtain ⟨a, ha⟩ := hs
        have hsingle : join A {a} = span ℂ (A a) := by simp [join]
        have hd := hr {a} (Finset.singleton_subset_iff.mpr ha)
        rw [hsingle, Finset.card_singleton] at hd
        obtain ⟨x, hx, hx0⟩ : ∃ x ∈ A a, x ≠ 0 := by
          by_contra! h
          have hh : span ℂ (A a) ≤ ⊥ := span_le.mpr fun x hx => by simpa using h x hx
          rw [le_bot_iff.mp hh, finrank_bot] at hd
          omega
        let W := span ℂ ({x} : Set V)
        have hw : finrank ℂ W = 1 := finrank_span_singleton hx0
        refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simp, W, fun _ => x, ?_, ?_, ?_⟩
        · intro i hi
          have := Finset.mem_singleton.mp hi
          subst i
          exact ⟨hx, subset_span (by simp)⟩
        · simpa [linearIndepOn_singleton_iff] using hx0
        · intro p hp
          by_cases hpe : p.Nonempty
          · have hps : p ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hp.trans Finset.sdiff_subset, fun he => by
              have := hp (he.symm ▸ ha)
              simpa using this⟩
            have hne : p.card ≠ finrank ℂ (join A p) := fun he => ht ⟨p, hps, hpe, he⟩
            have hle := hr p hps.le
            have hle' := Submodule.finrank_mono (le_sup_left : join A p ≤ join A p ⊔ W)
            rw [rank_quot, hw] at hle'
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hpe, Finset.card_empty]
            exact Nat.zero_le _
    obtain ⟨t, hts, ht, W, f, hf, hfi, hq⟩ := first
    have hlt : s \ t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun he => by
      obtain ⟨a, ha⟩ := ht
      exact (Finset.mem_sdiff.mp (he.symm ▸ hts ha)).2 ha⟩
    obtain ⟨g, hg, hgi⟩ := ih (s \ t) hlt (fun i => W.mkQ '' A i) (fun p hp => by
      rw [join_map W.mkQ A p]
      exact hq p hp)
    have hlift : ∀ i ∈ s \ t, ∃ x, x ∈ A i ∧ W.mkQ x = g i := fun i hi => hg i hi
    let r (i : ι) : V := if hi : i ∈ s \ t then Classical.choose (hlift i hi) else f i
    have hre : Set.EqOn f r (t : Set ι) := by
      intro i hi
      have hit : i ∈ t := hi
      simp [r, hit]
    have hrq : Set.EqOn g (W.mkQ ∘ r) (↑(s \ t) : Set ι) := by
      intro i hi
      have hi' : i ∈ s \ t := hi
      simpa only [Function.comp_apply, r, dif_pos hi'] using (Classical.choose_spec (hlift i hi')).2.symm
    have hriq := hgi.congr hrq
    have hri : LinearIndepOn ℂ r (↑(s \ t) : Set ι) := by
      exact (show LinearIndependent ℂ (W.mkQ ∘ (r ∘ Subtype.val : (↑(s \ t) : Set ι) → V)) from hriq).of_comp _
    have hdis : Disjoint (span ℂ (r '' (t : Set ι))) (span ℂ (r '' (↑(s \ t) : Set ι))) := by
      have hw₁ : span ℂ (r '' (t : Set ι)) ≤ W := span_le.2 (by rintro _ ⟨i, hi, rfl⟩; rw [← hre hi]; exact (hf i hi).2)
      have hk := Submodule.range_ker_disjoint (show LinearIndependent ℂ (W.mkQ ∘ (r ∘ Subtype.val : (↑(s \ t) : Set ι) → V)) from hriq)
      rw [Submodule.ker_mkQ, Set.range_comp, Subtype.range_coe] at hk
      exact hk.symm.mono_left hw₁
    refine ⟨r, ?_, ?_⟩
    · intro i hi
      by_cases hit : i ∈ t
      · rw [← hre (show i ∈ (t : Set ι) from hit)]; exact (hf i hit).1
      · have hip := Finset.mem_sdiff.mpr ⟨hi, hit⟩
        simpa only [r, dif_pos hip] using (Classical.choose_spec (hlift i hip)).1
    · have hu := (hfi.congr hre).union hri hdis
      rw [← Finset.coe_union, Finset.union_sdiff_of_subset hts] at hu
      exact hu
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨fun _ => 0, by simp, by simp⟩

section
variable {G : Type*} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma irrep_nontriv (ρ : Representation ℂ G V) [ρ.IsIrreducible] : Nontrivial V := by
  by_contra! hn
  letI : Subsingleton V := hn
  have h : (⊥ : Subrepresentation ρ) = ⊤ := Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
  exact bot_ne_top h

lemma orbit_span (ρ : Representation ℂ G V) [ρ.IsIrreducible] (v : V) (hv : v ≠ 0) : span ℂ (range fun g => ρ g v) = ⊤ := by
  let S : Subrepresentation ρ :=
    { toSubmodule := span ℂ (range fun g => ρ g v)
      apply_mem_toSubmodule := by
        intro g w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨a, rfl⟩
          exact subset_span ⟨g * a, by simp⟩
        · simp
        · intro x y _ _ hx hy
          simpa using Submodule.add_mem _ hx hy
        · intro c x _ hx
          simpa using Submodule.smul_mem _ c hx }
  rcases eq_bot_or_eq_top S with h | h
  · exfalso
    have hh : v ∈ S := subset_span ⟨1, by simp⟩
    rw [h] at hh
    have hv' : v ∈ (⊥ : Submodule ℂ V) := hh
    exact hv (by simpa using hv')
  · exact congrArg Subrepresentation.toSubmodule h

lemma select_basis (w : G → V) (hw : span ℂ (range w) = ⊤) :
    ∃ b : Finset G, b.card = finrank ℂ V ∧ LinearIndepOn ℂ w (b : Set G) := by
  classical
  obtain ⟨s, hs, hsi⟩ := exists_maximal_linearIndepOn ℂ w
  have he : span ℂ (w '' s) = ⊤ := by
    rw [← hw]
    apply le_antisymm (span_mono (image_subset_range _ _))
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ s
    · exact subset_span ⟨i, hi, rfl⟩
    · obtain ⟨a, ha, hm⟩ := hsi i hi
      exact (Submodule.smul_mem_iff _ ha).mp hm
  refine ⟨s.toFinset, ?_, by simpa using hs⟩
  have hh := finrank_span_eq_card (show LinearIndependent ℂ (w ∘ Subtype.val : s → V) from hs)
  rw [Set.range_comp, Subtype.range_coe, he, finrank_top] at hh
  simpa using hh.symm

lemma orbit_bound (ρ : Representation ℂ G V) [ρ.IsIrreducible] (v : V) (hv : v ≠ 0) (s : Finset G) :
    s.card * finrank ℂ V ≤ Fintype.card G * finrank ℂ (span ℂ ((fun g => ρ g v) '' (s : Set G))) := by
  classical
  let w (g : G) := ρ g v
  obtain ⟨b, hb, hbi⟩ := select_basis w (orbit_span ρ v hv)
  let T (a : G) := b.filter (fun i => a * i ∈ s)
  let W := span ℂ (w '' (s : Set G))
  have hle (a : G) : (T a).card ≤ finrank ℂ W := by
    have hsub : (↑(T a) : Set G) ⊆ b := by intro i hi; exact (Finset.mem_filter.mp hi).1
    have hli := hbi.mono hsub
    have hinj : Function.Injective (ρ a) := by
      have ha : ρ a⁻¹ * ρ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have ha' (x : V) : ρ a⁻¹ (ρ a x) = x := LinearMap.congr_fun ha x
      intro x y hxy
      simpa only [ha'] using congrArg (ρ a⁻¹) hxy
    have hli' : LinearIndependent ℂ (fun i : (T a) => w (a * i.1)) := by
      simpa [w, map_mul, Function.comp_def] using hli.map' (ρ a) (LinearMap.ker_eq_bot.mpr hinj)
    have hsp : span ℂ (range fun i : (T a) => w (a * i.1)) ≤ W := span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact subset_span ⟨_, (Finset.mem_filter.mp i.2).2, rfl⟩)
    simpa [finrank_span_eq_card hli'] using Submodule.finrank_mono hsp
  have hsum : (∑ a : G, (T a).card) = b.card * s.card := by
    calc
      _ = ∑ a : G, ∑ i ∈ b, if a * i ∈ s then 1 else 0 := by simp [T]
      _ = ∑ i ∈ b, ∑ a : G, if a * i ∈ s then 1 else 0 := Finset.sum_comm
      _ = _ := by
        have he (i : G) : (∑ a : G, if a * i ∈ s then 1 else 0) = s.card := by
          calc
            _ = ∑ a : G, if a ∈ s then 1 else 0 := Fintype.sum_equiv (Equiv.mulRight i) _ _ (fun _ => rfl)
            _ = s.card := by simp
        simp [he]
  have h := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset G)) => hle a)
  simpa [hsum, hb, mul_comm (finrank ℂ V) s.card] using h

lemma char_int (ρ : Representation ℂ G V) (g : G) : IsIntegral ℤ (ρ.character g) := by
  rw [Representation.character, End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine IsIntegral.multiset_sum fun x hx ↦ ?_
  obtain ⟨v, hv⟩ := (End.hasEigenvalue_iff_isRoot_charpoly _ _).2
    (Polynomial.isRoot_of_mem_roots hx) |>.exists_hasEigenvector
  have hxn : x ^ orderOf g = 1 := smul_left_injective (R := ℂ) hv.2 <| by
    simp [← hv.pow_apply, ← map_pow]
  exact IsIntegral.of_pow (orderOf_pos g) (hxn ▸ isIntegral_one)

lemma dim_dvd (ρ : Representation ℂ G V) [ρ.IsIrreducible] [Nontrivial V] : finrank ℂ V ∣ Fintype.card G := by
  classical
  let A := integralClosure ℤ ℂ
  let c (g : G) : A := ⟨ρ.character g⁻¹, char_int ρ g⁻¹⟩
  let z : MonoidAlgebra A G := ∑ g : G, MonoidAlgebra.single g (c g)
  let f := MonoidAlgebra.lift A (Module.End ℂ V) G ρ
  have hz : IsIntegral A z := Algebra.IsIntegral.isIntegral _
  have hf : IsIntegral A (f z) := hz.map f
  have hfz : f z = ∑ g : G, ρ.character g⁻¹ • ρ g := by
    simp [z, f, c, MonoidAlgebra.lift_single]
    rfl
  let t : ρ.IntertwiningMap ρ :=
    { toLinearMap := f z
      isIntertwining' := by
        intro a
        rw [hfz]
        change (∑ g : G, ρ.character g⁻¹ • ρ g) * ρ a = ρ a * (∑ g : G, ρ.character g⁻¹ • ρ g)
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul]
        apply Fintype.sum_equiv (MulAut.conj a⁻¹).toEquiv
        intro g
        change ρ.character g⁻¹ • ρ (g * a) = ρ.character (a⁻¹ * g * a⁻¹⁻¹)⁻¹ • ρ (a * (a⁻¹ * g * a⁻¹⁻¹))
        have e₁ : (a⁻¹ * g * a⁻¹⁻¹)⁻¹ = a⁻¹ * g⁻¹ * a⁻¹⁻¹ := by group
        have e₂ : a * (a⁻¹ * g * a⁻¹⁻¹) = g * a := by group
        rw [e₁, ρ.char_conj, e₂] }
  obtain ⟨r, hr⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 t
  have he : algebraMap ℂ (Module.End ℂ V) r = f z := congrArg Representation.IntertwiningMap.toLinearMap hr
  have hirA : IsIntegral A r := (isIntegral_algebraMap_iff (R := A) (A := ℂ) (B := Module.End ℂ V) (FaithfulSMul.algebraMap_injective ℂ _)).mp (he ▸ hf)
  have hir : IsIntegral ℤ r := isIntegral_trans r hirA
  have ht := congrArg (LinearMap.trace ℂ V) he
  simp [Algebra.algebraMap_eq_smul_one, hfz, Representation.character] at ht
  change r * (finrank ℂ V : ℂ) = ∑ g : G, ρ.character g⁻¹ * ρ.character g at ht
  have hN : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  letI := invertibleOfNonzero hN
  have ho := ρ.char_orthonormal ρ
  have hn : Nonempty (ρ.Equiv ρ) := ⟨Representation.Equiv.refl ρ⟩
  rw [if_pos hn, inv_mul_eq_div, div_eq_iff hN, one_mul, Nat.card_eq_fintype_card] at ho
  simp_rw [mul_comm (ρ.character _⁻¹)] at ht
  rw [ho] at ht
  have hd : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  let q : ℚ := (Fintype.card G : ℚ) / (finrank ℂ V : ℚ)
  have hqr : (q : ℂ) = r := by simpa [q] using ((eq_div_iff hd).2 ht).symm
  have hqi : IsIntegral ℤ q := by
    rw [← hqr] at hir
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ) (algebraMap ℚ ℂ).injective).mp hir
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hqi
  have hbc : (b : ℂ) = r := by rw [← hqr, ← hb]; simp
  rw [← hbc, mul_comm] at ht
  have hbi : (finrank ℂ V : ℤ) * b = (Fintype.card G : ℤ) := by exact_mod_cast ht
  have hb0 : 0 ≤ b := by
    have hp : (0 : ℤ) < finrank ℂ V := by exact_mod_cast (finrank_pos (R := ℂ) (M := V))
    by_contra! hh
    have := mul_neg_of_pos_of_neg hp hh
    omega
  refine ⟨b.toNat, ?_⟩
  rw [← Int.toNat_of_nonneg hb0] at hbi
  exact_mod_cast hbi.symm
end

section
variable {ι V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma parts_rank (w : ι → V) (k : ℕ) (s : Finset ι) :
    k * finrank ℂ (span ℂ (w '' (s : Set ι))) ≤
      finrank ℂ (join (fun i => Set.range (fun j : Fin k => Pi.single j (w i))) s) := by
  classical
  let W := span ℂ (w '' (s : Set ι))
  let P := join (fun i => Set.range (fun j : Fin k => Pi.single j (w i))) s
  let f : (Fin k → W) →ₗ[ℂ] (Fin k → V) := LinearMap.pi (fun j => W.subtype.comp (LinearMap.proj j))
  have hf : Function.Injective f := by
    intro x y h
    funext j
    exact Subtype.ext (congrFun h j)
  have hle : LinearMap.range f ≤ P := by
    rintro _ ⟨x, rfl⟩
    have hcomp (j : Fin k) : Pi.single j (x j : V) ∈ P := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (x j).2
      · rintro _ ⟨i, hi, rfl⟩
        apply subset_span
        simp only [Set.mem_iUnion, Finset.mem_coe]
        exact ⟨i, hi, j, rfl⟩
      · simp
      · intro a b _ _ ha hb
        simpa only [Pi.single_add] using Submodule.add_mem P ha hb
      · intro a b _ hb
        simpa only [Pi.single_smul] using Submodule.smul_mem P a hb
    have hsum := Submodule.sum_mem P (fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) => hcomp j)
    convert hsum using 1
    ext j
    simp [f, Finset.sum_apply]
  have h := Submodule.finrank_mono hle
  rwa [LinearMap.finrank_range_of_inj hf, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h

lemma parts_indep (w : ι → V) {k : ℕ} (b : ι → Fin k)
    (h : LinearIndependent ℂ (fun i => (Pi.single (b i) (w i) : Fin k → V))) (j : Fin k) : LinearIndepOn ℂ w {i | b i = j} := by
  classical
  have hh : LinearIndepOn ℂ (fun i => (Pi.single (b i) (w i) : Fin k → V)) {i | b i = j} := h.linearIndepOn _
  have he : Set.EqOn (fun i => (Pi.single (b i) (w i) : Fin k → V)) (fun i => Pi.single j (w i)) {i | b i = j} := by
    intro i hi
    change (Pi.single (b i) (w i) : Fin k → V) = Pi.single j (w i)
    rw [show b i = j from hi]
  have h' : LinearIndependent ℂ ((LinearMap.single ℂ (fun _ : Fin k => V) j) ∘ (w ∘ Subtype.val : {i | b i = j} → V)) := hh.congr he
  exact h'.of_comp _

lemma parts_full [Fintype ι] (w : ι → V) {k : ℕ} (b : ι → Fin k)
    (h : ∀ j : Fin k, LinearIndepOn ℂ w {i | b i = j}) (hc : Fintype.card ι = k * finrank ℂ V) :
    ∀ j : Fin k, span ℂ (w '' {i | b i = j}) = ⊤ := by
  classical
  let s (j : Fin k) : Set ι := {i | b i = j}
  have heq : (∑ j : Fin k, Fintype.card (s j)) = Fintype.card ι := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv b)
  have hle (j : Fin k) : Fintype.card (s j) ≤ finrank ℂ V := LinearIndependent.fintype_card_le_finrank (h j)
  have he (j : Fin k) : Fintype.card (s j) = finrank ℂ V := by
    by_contra! hn
    have hlt := Finset.sum_lt_sum (f := fun j => Fintype.card (s j)) (g := fun _ => finrank ℂ V)
      (fun j _ => hle j) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) hn⟩
    rw [heq, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    exact (lt_irrefl _ hlt)
  intro j
  apply Submodule.eq_top_of_finrank_eq
  have hh := finrank_span_eq_card (show LinearIndependent ℂ (w ∘ Subtype.val : s j → V) from h j)
  rw [Set.range_comp, Subtype.range_coe, he] at hh
  exact hh
end
end OMA.OrbitPartition

open OMA.OrbitPartition

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_253135.main := by
  intro G _ _ V _ _ _ ρ hρ
  classical
  letI : ρ.IsIrreducible := hρ
  letI : Nontrivial V := irrep_nontriv ρ
  let d := finrank ℂ V
  have hd : 0 < d := finrank_pos
  let j : Fin d := ⟨0, hd⟩
  refine ⟨MvPolynomial.X j, by simp, ?_⟩
  intro v hv
  have hv0 : v ≠ 0 := by
    intro he
    subst v
    simp at hv
  let k := Fintype.card G / d
  have hc : Fintype.card G = k * d := (Nat.div_mul_cancel (dim_dvd ρ)).symm
  let w (g : G) := ρ g v
  let A (g : G) : Set (Fin k → V) := Set.range fun i : Fin k => Pi.single i (w g)
  have hr (s : Finset G) : s.card ≤ finrank ℂ (OrbitPartition.join A s) := by
    have h := orbit_bound ρ v hv0 s
    change s.card * d ≤ Fintype.card G * finrank ℂ (span ℂ (w '' (s : Set G))) at h
    rw [hc, mul_right_comm] at h
    exact (Nat.le_of_mul_le_mul_right h hd).trans (parts_rank w k s)
  obtain ⟨f, hf, hfi⟩ := rado (Finset.univ : Finset G) A (fun s _ => hr s)
  have hsel (g : G) : ∃ i : Fin k, Pi.single i (w g) = f g := hf g (Finset.mem_univ g)
  choose block hb using hsel
  have hbi : LinearIndependent ℂ (fun g => (Pi.single (block g) (w g) : Fin k → V)) := by
    have hh : LinearIndependent ℂ f := by simpa using hfi
    simpa only [hb] using hh
  have hli := parts_indep w block hbi
  exact ⟨block, fun i => ⟨hli i, parts_full w block hli hc i⟩⟩
