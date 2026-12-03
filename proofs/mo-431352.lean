import OMAStatements.S_mo_431352

open OMA.S_mo_431352 Module

namespace OMA.PermAux
open Representation.IntertwiningMap

section General
variable {R G M I : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

lemma inv_apply (ρ : Representation R G M) (g : G) (x : M) : ρ g⁻¹ (ρ g x) = x := by
  change (ρ g⁻¹ * ρ g) x = x
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

lemma stable_iff {ρ : Representation R G M} {S : Set M} (h : Stable ρ S) (g : G) (x : M) :
    ρ g x ∈ S ↔ x ∈ S := by
  refine ⟨fun hx => ?_, fun hx => h g hx⟩
  simpa only [inv_apply] using h g⁻¹ hx

lemma span_inv {ρ : Representation R G M} {B : Set M} (h : Stable ρ B) :
    ∀ g : G, Submodule.span R B ≤ (Submodule.span R B).comap (ρ g) := by
  intro g
  exact Submodule.span_le.mpr (fun x hx => Submodule.subset_span (h g hx))

lemma finBasis {ρ : Representation R G M} {B : Set M} [Finite I]
    (b : Basis I R M) (hB : B ⊆ Set.range b) (h : Stable ρ (Set.range b)) :
    ExtendsToPermutationBasis ρ B := by
  classical
  let := Fintype.ofFinite I
  let e := Fintype.equivFin I
  refine ⟨_, b.reindex e, ?_, ?_⟩
  all_goals simpa only [Basis.range_reindex] using (by assumption)

noncomputable def cut (b : Basis I R M) (S : Set M) : M →ₗ[R] Submodule.span R S := by
  classical
  exact b.constr R fun i => if hi : b i ∈ S then ⟨b i, Submodule.subset_span hi⟩ else 0

lemma cut_apply (b : Basis I R M) (S : Set M) [DecidablePred (· ∈ S)] (i : I) :
    ((cut b S (b i) : Submodule.span R S) : M) = if b i ∈ S then b i else 0 := by
  unfold cut
  rw [Basis.constr_basis]
  split_ifs <;> rfl

lemma cut_retract (b : Basis I R M) (S : Set M) (hs : S ⊆ Set.range b)
    (x : Submodule.span R S) : cut b S x = x := by
  classical
  apply Subtype.ext
  have h : Submodule.span R S ≤ LinearMap.ker ((Submodule.span R S).subtype ∘ₗ cut b S - LinearMap.id) := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨i, rfl⟩ := hs hy
    simp [cut_apply, hy]
  exact sub_eq_zero.mp (h x.property)

lemma cut_comm (b : Basis I R M) {ρ : Representation R G M} {S : Set M}
    (hb : Stable ρ (Set.range b)) (hs : Stable ρ S) (g : G) (x : M) :
    (cut b S (ρ g x) : M) = ρ g (cut b S x : M) := by
  classical
  let f := (Submodule.span R S).subtype ∘ₗ cut b S
  have he : f ∘ₗ ρ g = ρ g ∘ₗ f := by
    apply b.ext
    intro i
    obtain ⟨j, hj⟩ := hb g (Set.mem_range_self i)
    change b j = ρ g (b i) at hj
    change (cut b S (ρ g (b i)) : M) = ρ g (cut b S (b i) : M)
    rw [← hj, cut_apply, cut_apply, hj, stable_iff hs]
    split_ifs <;> simp
  exact LinearMap.congr_fun he x

noncomputable def basisOn {S : Set M} (h : LinearIndepOn R _root_.id S) : Basis S R (Submodule.span R S) := by
  have hr : Set.range (fun x : S => (x : M)) = S := Subtype.range_coe
  exact (Basis.span h).map (LinearEquiv.ofEq _ _ (congrArg (Submodule.span R) hr))

@[simp] lemma basisOn_apply {S : Set M} (h : LinearIndepOn R _root_.id S) (i : S) :
    (basisOn h i : M) = i := by
  simpa only [basisOn, Basis.map_apply, LinearEquiv.coe_ofEq_apply, id_eq] using Basis.coe_span_apply h i

lemma indep_subset (b : Basis I R M) {S : Set M} (h : S ⊆ Set.range b) : LinearIndepOn R _root_.id S := by
  classical
  choose f hf using (fun x : S => h x.property)
  have hinj : Function.Injective f := fun x y hxy => Subtype.ext (by rw [← hf x, ← hf y, hxy])
  have he : (b ∘ f : S → M) = fun x : S => (x : M) := funext hf
  change LinearIndependent R (fun x : S => (x : M))
  rw [← he]
  exact b.linearIndependent.comp f hinj

lemma diff_stable {ρ : Representation R G M} {S T : Set M} (hs : Stable ρ S) (ht : Stable ρ T) :
    Stable ρ (S \ T) := fun g x hx => ⟨hs g hx.1, fun hh => hx.2 ((stable_iff ht g x).mp hh)⟩

lemma cut_zero (b : Basis I R M) {S T : Set M} (hT : T ⊆ Set.range b) (h : Disjoint S T)
    (x : Submodule.span R T) : cut b S x = 0 := by
  classical
  have hle : Submodule.span R T ≤ LinearMap.ker (cut b S) := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨i, rfl⟩ := hT hy
    apply Subtype.ext
    have hn : b i ∉ S := fun hh => Set.disjoint_left.mp h hh hy
    simp [cut_apply, hn]
  exact hle x.property

lemma cut_sum (b : Basis I R M) (S : Set M) (x : M) :
    (cut b S x : M) + (cut b (Set.range b \ S) x : M) = x := by
  classical
  have h : (Submodule.span R S).subtype ∘ₗ cut b S +
      (Submodule.span R (Set.range b \ S)).subtype ∘ₗ cut b (Set.range b \ S) = LinearMap.id := by
    apply b.ext
    intro i
    change (cut b S (b i) : M) + (cut b (Set.range b \ S) (b i) : M) = b i
    by_cases hi : b i ∈ S <;> simp [cut_apply, hi]
  exact LinearMap.congr_fun h x

lemma cut_pair (b : Basis I R M) {S : Set M} (hS : S ⊆ Set.range b) :
    Function.Bijective ((cut b S).prod (cut b (Set.range b \ S))) := by
  let T := Set.range b \ S
  constructor
  · intro x y h
    have he := congrArg (fun z : Submodule.span R S × Submodule.span R T => (z.1 : M) + (z.2 : M)) h
    exact (cut_sum b S x).symm.trans (he.trans (cut_sum b S y))
  · rintro ⟨x, y⟩
    refine ⟨(x : M) + (y : M), Prod.ext ?_ ?_⟩
    · change cut b S _ = x
      rw [map_add, cut_retract b S hS x, cut_zero b Set.sdiff_subset Set.disjoint_sdiff_right, add_zero]
    · change cut b T _ = y
      rw [map_add, cut_zero b hS Set.disjoint_sdiff_left, cut_retract b T Set.sdiff_subset y, zero_add]

lemma basisOn_stable {ρ : Representation R G M} {S : Set M} (hS : Stable ρ S)
    (h : LinearIndepOn R _root_.id S) :
    Stable (ρ.subrepresentation _ (span_inv hS)) (Set.range (basisOn h)) := by
  rintro g _ ⟨i, rfl⟩
  refine ⟨⟨ρ g i, hS g i.property⟩, Subtype.ext ?_⟩
  change (basisOn h _ : M) = ρ g (basisOn h i : M)
  simp

lemma forward {ρ : Representation R G M} {B : Set M} (hB : Stable ρ B)
    (h : ExtendsToPermutationBasis ρ B) :
    HasEquivariantRetraction ρ (Submodule.span R B) ∧
    QuotientHasPermutationBasis ρ (Submodule.span R B) := by
  classical
  obtain ⟨n, b, hsub, hb⟩ := h
  refine ⟨⟨cut b B, cut_retract b B hsub, cut_comm b hb hB⟩, ?_⟩
  let N := Submodule.span R B
  let T := Set.range b \ B
  let W := Submodule.span R T
  let τ := ρ.quotient N (span_inv hB)
  refine ⟨τ, fun _ _ => rfl, ?_⟩
  let f : W →ₗ[R] M ⧸ N := N.mkQ ∘ₗ W.subtype
  have hzero := cut_zero b (S := T) hsub Set.disjoint_sdiff_left
  have hf : Function.Bijective f := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro x hx
      have hxn : (x : M) ∈ N := (Submodule.Quotient.mk_eq_zero N).mp (show N.mkQ x = 0 from hx)
      have hh := hzero ⟨x, hxn⟩
      change cut b T (x : M) = 0 at hh
      rw [cut_retract b T Set.sdiff_subset] at hh
      exact hh
    · intro y
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N y
      refine ⟨cut b T x, ?_⟩
      have hh := congrArg N.mkQ (cut_sum b B x)
      simpa [f, T, Submodule.Quotient.mk_eq_zero N |>.mpr (cut b B x).property] using hh
  let e := LinearEquiv.ofBijective f hf
  let d := (basisOn (indep_subset b (S := T) Set.sdiff_subset)).map e
  have hd (i : T) : d i = N.mkQ i := by simp [d, e, f]
  have : Finite T := (Set.finite_range b).subset Set.sdiff_subset |>.to_subtype
  apply finBasis d (Set.empty_subset _)
  rintro g _ ⟨i, rfl⟩
  have hs := diff_stable hb hB
  refine ⟨⟨ρ g i, hs g i.property⟩, ?_⟩
  rw [hd, hd]
  rfl

lemma backward {ρ : Representation R G M} [Module.Finite R M] {B : Set M}
    (hl : LinearIndepOn R _root_.id B) (hB : Stable ρ B)
    (hr : HasEquivariantRetraction ρ (Submodule.span R B))
    (hq : QuotientHasPermutationBasis ρ (Submodule.span R B)) : ExtendsToPermutationBasis ρ B := by
  classical
  cases subsingleton_or_nontrivial R with
  | inl h =>
    have hm : Subsingleton M := ⟨fun x y => by
      have hz (z : M) : z = 0 := calc
        z = (1 : R) • z := (one_smul R z).symm
        _ = 0 := by rw [Subsingleton.elim (1 : R) 0, zero_smul]
      rw [hz x, hz y]⟩
    let v : Fin 1 → M := fun _ => 0
    have hv : LinearIndependent R v := by
      change Function.Injective _
      exact fun _ _ _ => Subsingleton.elim _ _
    let b := Basis.mk hv (by intro x _; rw [Subsingleton.elim x (0 : M)]; exact Submodule.zero_mem _)
    have hm' (x : M) : x ∈ Set.range b := ⟨0, Subsingleton.elim _ _⟩
    exact ⟨1, b, fun x _ => hm' x, fun g x _ => hm' (ρ g x)⟩
  | inr h =>
    have : Finite B := (show LinearIndependent R (fun i : B => (i : M)) from hl).finite
    let N := Submodule.span R B
    obtain ⟨r, hr, hc⟩ := hr
    obtain ⟨τ, hτ, n, c, _, hcs⟩ := hq
    let f : M →ₗ[R] N × (M ⧸ N) := r.prod N.mkQ
    have hf : Function.Bijective f := by
      constructor
      · apply LinearMap.ker_eq_bot.mp
        apply bot_unique
        intro x hx
        have h0 : f x = 0 := hx
        have hn := (Submodule.Quotient.mk_eq_zero N).mp (congrArg Prod.snd h0)
        have he : r x = (⟨x, hn⟩ : N) := hr ⟨x, hn⟩
        rw [show r x = 0 from congrArg Prod.fst h0] at he
        simpa using (congrArg Subtype.val he).symm
      · rintro ⟨a, y⟩
        obtain ⟨x, rfl⟩ := N.mkQ_surjective y
        refine ⟨(a : M) + x - (r x : M), Prod.ext ?_ ?_⟩
        · change r _ = a
          rw [map_sub, map_add, hr a, hr (r x), add_sub_cancel_right]
        · change N.mkQ _ = N.mkQ x
          rw [map_sub, map_add]
          have ha : N.mkQ (a : M) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr a.property
          have hx : N.mkQ (r x : M) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (r x).property
          rw [ha, hx, zero_add, sub_zero]
    let e := LinearEquiv.ofBijective f hf
    let d := ((basisOn hl).prod c).map e.symm
    have hd (i : B) : d (Sum.inl i) = i := by
      apply e.injective
      change e (e.symm (((basisOn hl).prod c) (Sum.inl i))) = e (i : M)
      rw [e.apply_symm_apply]
      apply Prod.ext
      · rw [Basis.prod_apply_inl_fst]
        change (basisOn hl) i = r (i : M)
        have he := hr (basisOn hl i)
        rw [basisOn_apply] at he
        exact he.symm
      · rw [Basis.prod_apply_inl_snd]
        change 0 = N.mkQ (i : M)
        exact ((Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span i.property)).symm
    have he (j : Fin n) : e (d (Sum.inr j)) = (0, c j) := by simp [d]
    apply finBasis d (fun x hx => ⟨Sum.inl ⟨x, hx⟩, hd _⟩)
    rintro g _ ⟨i | j, rfl⟩
    · change ρ g (d (Sum.inl i)) ∈ Set.range d
      rw [hd]
      exact ⟨Sum.inl ⟨ρ g i, hB g i.property⟩, hd _⟩
    · obtain ⟨l, hl'⟩ := hcs g (Set.mem_range_self j)
      refine ⟨Sum.inr l, e.injective ?_⟩
      change e (d (Sum.inr l)) = e (ρ g (d (Sum.inr j)))
      rw [he]
      have h1 : r (d (Sum.inr j)) = 0 := congrArg Prod.fst (he j)
      have h2 : N.mkQ (d (Sum.inr j)) = c j := congrArg Prod.snd (he j)
      apply Prod.ext
      · apply Subtype.ext
        change (0 : M) = (r (ρ g (d (Sum.inr j))) : M)
        rw [hc, h1]
        simp
      · change c l = N.mkQ (ρ g (d (Sum.inr j)))
        rw [hτ, h2]
        exact hl'

end General

section Fixed
variable {k G M I : Type*} [Field k] [Finite k] [Group G] [AddCommGroup M] [Module k M]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

lemma fixed_nonzero (hp : IsPGroup p G) [Finite M] [Nontrivial M]
    (ρ : Representation k G M) : ∃ x : M, x ≠ 0 ∧ ∀ g : G, ρ g x = x := by
  classical
  let := Fintype.ofFinite k
  let := Fintype.ofFinite M
  let b := Module.Free.chooseBasis k M
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex k M)
  have hc : Fintype.card M = Fintype.card k ^ Fintype.card (Module.Free.ChooseBasisIndex k M) := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun]
  have hd : p ∣ Fintype.card M := by
    rw [hc]
    have hn : Fintype.card (Module.Free.ChooseBasisIndex k M) ≠ 0 := by
      have := b.index_nonempty
      exact Fintype.card_ne_zero
    exact dvd_trans ((CharP.cast_eq_zero_iff k p _).mp (FiniteField.cast_card_eq_zero k)) (dvd_pow_self _ hn)
  let X := {x : M // x ≠ 0}
  let : MulAction G X := {
    smul := fun g x => ⟨ρ g x, fun hx => x.property (by
      have h := congrArg (ρ g⁻¹) hx
      simpa only [inv_apply, map_zero] using h)⟩
    one_smul := fun x => Subtype.ext (by change ρ 1 (x : M) = x; rw [map_one]; rfl)
    mul_smul := fun g h x => Subtype.ext (by change (ρ (g * h)) (x : M) = ρ g (ρ h x); rw [map_mul]; rfl) }
  have hcard : Nat.card X = Fintype.card M - 1 := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {x : M // ¬ x = 0} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hnd : ¬ p ∣ Nat.card X := by
    rw [hcard]
    intro h
    have he := Nat.dvd_sub hd h
    have hpos := Fintype.card_pos (α := M)
    have he' : Fintype.card M - (Fintype.card M - 1) = 1 := by omega
    exact (Fact.out : p.Prime).not_dvd_one (he' ▸ he)
  obtain ⟨x, hx⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card X hnd
  exact ⟨x, x.property, fun g => congrArg Subtype.val (hx g)⟩

lemma fixed_in_ker (hp : IsPGroup p G) [Finite M] {ρ : Representation k G M}
    (f : ρ.IntertwiningMap ρ) (hf : ¬ Function.Injective f) :
    ∃ x : M, x ≠ 0 ∧ f x = 0 ∧ ∀ g : G, ρ g x = x := by
  classical
  let N := LinearMap.ker f.toLinearMap
  have hinv (g : G) : N ≤ N.comap (ρ g) := by
    intro x hx
    change f (ρ g x) = 0
    rw [isIntertwining _ _ f, show f x = 0 from hx, map_zero]
  have : Nontrivial N := by
    have hn : N ≠ ⊥ := fun h => hf (LinearMap.ker_eq_bot.mp h)
    exact Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨x, hn, hx⟩ := fixed_nonzero hp (ρ.subrepresentation N hinv)
  exact ⟨x, fun h => hn (Subtype.ext h), x.property, fun g => congrArg Subtype.val (hx g)⟩

lemma either_bijective (hp : IsPGroup p G) [Finite M] {ρ : Representation k G M}
    (b : Basis I k M) (hs : Stable ρ (Set.range b)) (hb : ∀ i j, ∃ g : G, ρ g (b i) = b j)
    (f : ρ.IntertwiningMap ρ) :
    Function.Bijective f ∨ Function.Bijective (Representation.IntertwiningMap.id ρ - f) := by
  classical
  have coeff (v : M) (hv : ∀ g : G, ρ g v = v) (i j : I) : b.repr v i = b.repr v j := by
    obtain ⟨g, hg⟩ := hb i j
    have h : (b.coord j) ∘ₗ ρ g = b.coord i := by
      apply b.ext
      intro l
      by_cases hl : l = i
      · subst l
        simp [hg, Basis.coord_apply]
      · obtain ⟨t, ht⟩ := hs g (Set.mem_range_self l)
        change b t = ρ g (b l) at ht
        have htj : t ≠ j := by
          intro h
          subst t
          have he : ρ g (b l) = ρ g (b i) := ht.symm.trans hg.symm
          have he' := congrArg (ρ g⁻¹) he
          exact hl (b.injective (by simpa only [inv_apply] using he'))
        simp [Basis.coord_apply, ← ht, Ne.symm htj, Ne.symm hl]
    have hh := LinearMap.congr_fun h v
    simpa [hv, Basis.coord_apply] using hh.symm
  by_contra! h
  obtain ⟨x, hxn, hx0, hx⟩ := fixed_in_ker hp f (fun hi => h.1 ⟨hi, Finite.surjective_of_injective hi⟩)
  obtain ⟨y, hyn, hy0, hy⟩ := fixed_in_ker hp (Representation.IntertwiningMap.id ρ - f)
    (fun hi => h.2 ⟨hi, Finite.surjective_of_injective hi⟩)
  have hyf : f y = y := (sub_eq_zero.mp (show y - f y = 0 from hy0)).symm
  have hxi : ∃ i, b.repr x i ≠ 0 := by
    by_contra! hall
    exact hxn (b.repr.injective (by ext i; simpa using hall i))
  obtain ⟨i, hi⟩ := hxi
  have he : y = (b.repr y i / b.repr x i) • x := by
    apply b.repr.injective
    ext j
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [← coeff x hx i j, ← coeff y hy i j, div_mul_cancel₀ _ hi]
  have hyz : f y = 0 := by rw [he, map_smul, hx0, smul_zero]
  exact hyn (hyf.symm.trans hyz)
end Fixed

section Split
universe w
variable {R G X Y : Type*} {W : Type w} [CommRing R] [Group G]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup W] [Module R W]

lemma mapPerm {σ : Representation R G X} {τ : Representation R G Y}
    (f : σ.IntertwiningMap τ) (hf : Function.Bijective f)
    (h : ExtendsToPermutationBasis σ ∅) : ExtendsToPermutationBasis τ ∅ := by
  obtain ⟨n, b, _, hb⟩ := h
  let e := LinearEquiv.ofBijective f.toLinearMap hf
  refine ⟨n, b.map e, Set.empty_subset _, ?_⟩
  rintro g _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hb g (Set.mem_range_self i)
  exact ⟨j, (congrArg f hj).trans (isIntertwining σ τ f g (b i))⟩

lemma prodPerm {σ : Representation R G X} {τ : Representation R G Y}
    (h : ExtendsToPermutationBasis σ ∅) (h' : ExtendsToPermutationBasis τ ∅) :
    ExtendsToPermutationBasis (σ.prod τ) ∅ := by
  classical
  obtain ⟨m, b, _, hb⟩ := h
  obtain ⟨n, c, _, hc⟩ := h'
  apply finBasis (b.prod c) (Set.empty_subset _)
  rintro g _ ⟨i | j, rfl⟩
  · obtain ⟨l, hl⟩ := hb g (Set.mem_range_self i)
    refine ⟨Sum.inl l, ?_⟩
    change (b.prod c) (Sum.inl l) = (σ.prod τ) g ((b.prod c) (Sum.inl i))
    simp [Representation.prod, hl]
  · obtain ⟨l, hl⟩ := hc g (Set.mem_range_self j)
    refine ⟨Sum.inr l, ?_⟩
    change (b.prod c) (Sum.inr l) = (σ.prod τ) g ((b.prod c) (Sum.inr j))
    simp [Representation.prod, hl]

noncomputable def inverseMap {σ : Representation R G X} {τ : Representation R G Y}
    (f : σ.IntertwiningMap τ) (hf : Function.Bijective f) : τ.IntertwiningMap σ :=
  (f.ofBijective hf).symm.toIntertwiningMap

lemma invMap_right {σ : Representation R G X} {τ : Representation R G Y}
    (f : σ.IntertwiningMap τ) (hf : Function.Bijective f) (y : Y) :
    f (inverseMap f hf y) = y := by
  exact (f.ofBijective hf).apply_symm_apply y

lemma invMap_bij {σ : Representation R G X} {τ : Representation R G Y}
    (f : σ.IntertwiningMap τ) (hf : Function.Bijective f) : Function.Bijective (inverseMap f hf) :=
  (f.ofBijective hf).symm.bijective

lemma splitStep {σ : Representation R G X} {τ : Representation R G Y} {ω : Representation R G W}
    (s : ω.IntertwiningMap (σ.prod τ)) (r : (σ.prod τ).IntertwiningMap ω)
    (hr : ∀ w, r (s w) = w)
    (hX : ExtendsToPermutationBasis σ ∅)
    (ih : ∀ (Z : Type w) [AddCommGroup Z] [Module R Z] (ζ : Representation R G Z)
      (s' : ζ.IntertwiningMap τ) (r' : τ.IntertwiningMap ζ),
      (∀ z, r' (s' z) = z) → ExtendsToPermutationBasis ζ ∅)
    (hu : ∀ a : σ.IntertwiningMap σ, Function.Bijective a ∨ Function.Bijective (Representation.IntertwiningMap.id σ - a)) :
    ExtendsToPermutationBasis ω ∅ := by
  let P := fst R σ τ
  let Q := snd R σ τ
  let i := inl R σ τ
  let j := inr R σ τ
  let l := P.comp s
  let a := l.comp (r.comp i)
  rcases hu a with ha | ha
  · let u := r.comp (i.comp (inverseMap a ha))
    have hlu (x : X) : l (u x) = x := invMap_right a ha x
    let N := LinearMap.ker l.toLinearMap
    have hn (g : G) : N ≤ N.comap (ω g) := by
      intro x hx
      change l ((ω g) x) = 0
      rw [isIntertwining _ _ l, show l x = 0 from hx, map_zero]
    let ν := ω.subrepresentation N hn
    let t := Representation.IntertwiningMap.id ω - u.comp l
    have ht (w : W) : t w = w - u (l w) := rfl
    let q : ω.IntertwiningMap ν :=
      (t.toLinearMap.codRestrict N (fun w => by
        change l (t w) = 0
        rw [ht, map_sub, hlu, sub_self])).intertwiningMap_of_isIntertwiningMap _ _
        (fun g w => Subtype.ext (isIntertwining _ _ t g w))
    let v : ν.IntertwiningMap ω := N.subtype.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
    have hN := ih N ν (Q.comp (s.comp v)) (q.comp (r.comp j)) (by
      intro z
      have hz : l (z : W) = 0 := z.property
      have hj : j (Q (s z)) = s z := Prod.ext hz.symm rfl
      apply Subtype.ext
      change t (r (j (Q (s z)))) = z
      rw [hj, hr, ht, hz, map_zero, sub_zero])
    let F := l.prod q
    have hF : Function.Bijective F := by
      constructor
      · intro x y h
        have h1 : l x = l y := congrArg (fun z : X × N => z.1) h
        have h2 : t x = t y := congrArg (fun z : X × N => (z.2 : W)) h
        rw [ht, ht, h1] at h2
        simpa using congrArg (fun z => z + u (l y)) h2
      · rintro ⟨x, z⟩
        refine ⟨u x + z, Prod.ext ?_ ?_⟩
        · change l _ = x
          rw [map_add, hlu, show l (z : W) = 0 from z.property, add_zero]
        · apply Subtype.ext
          change t _ = (z : W)
          rw [ht, map_add, hlu, show l (z : W) = 0 from z.property, add_zero, add_sub_cancel_left]
    exact mapPerm (inverseMap F hF) (invMap_bij F hF) (prodPerm hX hN)
  · let e := inverseMap (Representation.IntertwiningMap.id σ - a) ha
    let c := (Representation.IntertwiningMap.id (σ.prod τ) - s.comp r).comp (i.comp e)
    have hc (x : X) : c x = i (e x) - s (r (i (e x))) := rfl
    have hpc (x : X) : P (c x) = x := by
      rw [hc, map_sub]
      exact invMap_right _ ha x
    have hrc (x : X) : r (c x) = 0 := by rw [hc, map_sub, hr, sub_self]
    let d := (Representation.IntertwiningMap.id (σ.prod τ) - c.comp P).comp s
    have hd (w : W) : d w = s w - c (P (s w)) := rfl
    refine ih W ω (Q.comp d) (r.comp j) (fun w => ?_)
    have hpd : P (d w) = 0 := by rw [hd, map_sub, hpc, sub_self]
    have hj : j (Q (d w)) = d w := Prod.ext hpd.symm rfl
    change r (j (Q (d w))) = w
    rw [hj, hd, map_sub, hrc, hr, sub_zero]
end Split

section PGroup
universe u v
variable {k G : Type*} [Field k] [Finite k] [Group G]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

set_option maxHeartbeats 1000000 in
lemma retractPerm (hp : IsPGroup p G) (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module k M] (ρ : Representation k G M)
      (b : Basis (Fin n) k M), Stable ρ (Set.range b) →
    ∀ (W : Type v) [AddCommGroup W] [Module k W] (ω : Representation k G W)
      (s : ω.IntertwiningMap ρ) (r : ρ.IntertwiningMap ω),
      (∀ w, r (s w) = w) → ExtendsToPermutationBasis ω ∅ := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ ρ b hb W _ _ ω s r hr
    by_cases hn : n = 0
    · subst n
      have hm (x : M) : x = 0 := by apply b.repr.injective; ext i; exact Fin.elim0 i
      have hw (w : W) : w = 0 := by rw [← hr w, hm (s w), map_zero]
      let f : Fin 0 → W := Fin.elim0
      have hlin : LinearIndependent k f := by
        change Function.Injective _
        intro a b _
        ext j
        exact Fin.elim0 j
      let d := Basis.mk hlin (by intro w _; rw [hw w]; exact Submodule.zero_mem _)
      exact ⟨0, d, Set.empty_subset _, fun g x ⟨j, _⟩ => Fin.elim0 j⟩
    have : Finite M := Finite.of_injective b.equivFun b.equivFun.injective
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let S : Set M := Set.range (fun g : G => ρ g (b i))
    let T := Set.range b \ S
    have hS : S ⊆ Set.range b := by rintro _ ⟨g, rfl⟩; exact hb g (Set.mem_range_self i)
    have hs : Stable ρ S := by
      rintro g _ ⟨h, rfl⟩
      refine ⟨g * h, ?_⟩
      change ρ (g * h) (b i) = ρ g (ρ h (b i))
      rw [map_mul]
      rfl
    have ht : Stable ρ T := diff_stable hb hs
    let U := Submodule.span k S
    let V := Submodule.span k T
    let σ := ρ.subrepresentation U (span_inv hs)
    let τ := ρ.subrepresentation V (span_inv ht)
    let c := basisOn (indep_subset b hS)
    let d := basisOn (indep_subset b (S := T) Set.sdiff_subset)
    have : Finite S := Set.Finite.to_subtype ((Set.finite_range b).subset hS)
    have : Fintype T := ((Set.finite_range b).subset Set.sdiff_subset).fintype
    have hc : Stable σ (Set.range c) := basisOn_stable hs _
    have hd : Stable τ (Set.range d) := basisOn_stable ht _
    let F : ρ.IntertwiningMap (σ.prod τ) :=
      ((cut b S).prod (cut b T)).intertwiningMap_of_isIntertwiningMap _ _
        (fun g x => Prod.ext (Subtype.ext (cut_comm b hb hs g x)) (Subtype.ext (cut_comm b hb ht g x)))
    have hF : Function.Bijective F := cut_pair b hS
    apply splitStep (F.comp s) (r.comp (inverseMap F hF))
    · intro w
      change r (inverseMap F hF (F (s w))) = w
      have he := hF.injective (invMap_right F hF (F (s w)))
      rw [he, hr]
    · exact finBasis c (Set.empty_subset _) hc
    · have hlt : Fintype.card T < n := by
        choose f hf using (fun x : T => x.property.1)
        have hinj : Function.Injective f := fun x y hxy => Subtype.ext (by rw [← hf x, ← hf y, hxy])
        have hns : ¬ Function.Surjective f := by
          intro hall
          obtain ⟨x, hx⟩ := hall i
          apply x.property.2
          rw [← hf x, hx]
          refine ⟨1, ?_⟩
          change ρ 1 (b i) = b i
          rw [map_one]
          rfl
        simpa using Fintype.card_lt_of_injective_not_surjective f hinj hns
      intro Z _ _ ζ s' r' h'
      let e := Fintype.equivFin T
      exact ih _ hlt V τ (d.reindex e) (by simpa only [Basis.range_reindex] using hd) Z ζ s' r' h'
    · apply either_bijective hp c hc
      intro x y
      obtain ⟨g, hg⟩ := x.property
      obtain ⟨h, hh⟩ := y.property
      refine ⟨h * g⁻¹, Subtype.ext ?_⟩
      change ρ (h * g⁻¹) (c x : M) = (c y : M)
      simp only [c, basisOn_apply]
      rw [← hg, ← hh, map_mul]
      change ρ h (ρ g⁻¹ (ρ g (b i))) = ρ h (b i)
      rw [inv_apply]

lemma quotient_perm {M : Type u} [AddCommGroup M] [Module k M] (hp : IsPGroup p G)
    {ρ : Representation k G M} {B : Set M} (hB : Stable ρ B)
    (h : ExtendsToPermutationBasis ρ ∅) (hr : HasEquivariantRetraction ρ (Submodule.span k B)) :
    QuotientHasPermutationBasis ρ (Submodule.span k B) := by
  obtain ⟨r, hr, hc⟩ := hr
  obtain ⟨n, b, _, hb⟩ := h
  let N := Submodule.span k B
  let τ := ρ.quotient N (span_inv hB)
  let f : M →ₗ[k] M := LinearMap.id - N.subtype ∘ₗ r
  have hf (x : M) : f x = x - (r x : M) := rfl
  have hl : N ≤ LinearMap.ker f := by
    intro x hx
    change f x = 0
    have he : r x = (⟨x, hx⟩ : N) := hr ⟨x, hx⟩
    rw [hf, he]
    exact sub_self x
  let l := N.liftQ f hl
  let s : τ.IntertwiningMap ρ := l.intertwiningMap_of_isIntertwiningMap _ _ (by
    intro g y
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    change f (ρ g x) = ρ g (f x)
    rw [hf, hf, map_sub, hc])
  let q : ρ.IntertwiningMap τ := N.mkQ.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
  refine ⟨τ, fun _ _ => rfl, retractPerm hp n M ρ b hb _ τ s q ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := N.mkQ_surjective y
  change N.mkQ (f x) = N.mkQ x
  have hz : N.mkQ (r x : M) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (r x).property
  rw [hf, map_sub, hz, sub_zero]
end PGroup

end OMA.PermAux

open OMA.PermAux
theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  constructor
  · intro R G M _ _ _ _ _ _ ρ B _ hl hs
    exact ⟨forward hs, fun h => backward hl hs h.1 h.2⟩
  · intro k G M _ _ _ _ _ _ _ p _ _ P ρ B σ h hl hs
    exact ⟨fun he => (forward hs he).1, fun hr => backward hl hs hr (quotient_perm P.isPGroup' hs h hr)⟩
