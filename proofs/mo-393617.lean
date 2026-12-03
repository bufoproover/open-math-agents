import OMAStatements.S_mo_393617

open Finset
open scoped BigOperators Classical

namespace OMA.Arr393617

noncomputable def gridMap {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (v : ι → V) (a b : ι → Fin 4) : (ι → ℝ) →ₗ[ℝ] V where
  toFun c := ∑ i, (c i * ((a i : ℝ) - (b i : ℝ))) • v i
  map_add' x y := by
    simp only [Pi.add_apply, add_mul, add_smul, sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, smul_sum, smul_smul, RingHom.id_apply]

theorem gridRaw {ι J V : Type*} [Fintype ι] [Finite J] [AddCommGroup V] [Module ℝ V]
    (v : ι → V) (S : J → Submodule ℝ V) :
    ∃ q : (ι → Fin 4) → V, ∀ j a b,
      q a - q b ∈ S j ↔ ∀ i, v i ∉ S j → a i = b i := by
  classical
  let T := {t : J × (ι → Fin 4) × (ι → Fin 4) //
    ∃ i, v i ∉ S t.1 ∧ t.2.1 i ≠ t.2.2 i}
  let K (t : T) := (S t.1.1).comap (gridMap v t.1.2.1 t.1.2.2)
  have hK (t : T) : K t ≠ ⊤ := by
    obtain ⟨i, hi, hab⟩ := t.2
    intro h
    let e : ι → ℝ := Function.update 0 i 1
    have ht : e ∈ K t := by rw [h]; trivial
    change (∑ k, (e k * ((t.1.2.1 k : ℝ) - (t.1.2.2 k : ℝ))) • v k) ∈ S t.1.1 at ht
    rw [Finset.sum_eq_single i] at ht
    · simp only [e, Function.update_self, one_mul] at ht
      apply hi
      let d : ℝ := (t.1.2.1 i : ℝ) - (t.1.2.2 i : ℝ)
      have hn : d ≠ 0 := by
        intro he
        apply hab
        apply Fin.ext
        exact_mod_cast (sub_eq_zero.mp he)
      change d • v i ∈ S t.1.1 at ht
      simpa [smul_smul, hn] using (S t.1.1).smul_mem d⁻¹ ht
    · intro k _ hk
      simp [e, Function.update_of_ne hk]
    · simp
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K hK
  refine ⟨fun a => ∑ i, (c i * (a i : ℝ)) • v i, ?_⟩
  intro j a b
  have he : (∑ i, (c i * (a i : ℝ)) • v i) - (∑ i, (c i * (b i : ℝ)) • v i) = gridMap v a b c := by
    simp only [gridMap, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_sub_distrib,
      mul_sub, sub_smul]
  rw [he]
  constructor
  · intro h i hi
    by_contra hn
    exact hc (⟨(j,a,b), i, hi, hn⟩ : T) h
  · intro h
    change (∑ i, (c i * ((a i : ℝ) - (b i : ℝ))) • v i) ∈ S j
    apply Submodule.sum_mem
    intro i _
    by_cases hi : v i ∈ S j
    · exact (S j).smul_mem _ hi
    · simp [h i hi]

theorem grid {ι J V : Type*} [Fintype ι] [Finite J] [AddCommGroup V] [Module ℝ V]
    (v : ι → V) (hv : ∀ i, v i ≠ 0) (S : J → Submodule ℝ V) :
    ∃ q : (ι → Fin 4) → V, Function.Injective q ∧ ∀ j a b,
      q a - q b ∈ S j ↔ ∀ i, v i ∉ S j → a i = b i := by
  let S' : Option J → Submodule ℝ V := fun j => j.elim ⊥ S
  obtain ⟨q, hq⟩ := gridRaw v S'
  refine ⟨q, ?_, fun j => hq (some j)⟩
  intro a b h
  funext i
  exact (hq none a b).mp (by change q a - q b ∈ (⊥ : Submodule ℝ V); simp [h]) i
    (by simpa [S'] using hv i)

theorem cardVia {α β : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (s : Finset β) (f : α → β)
    (hf : ∀ a, p a → f a ∈ s) (hi : Function.Injective f)
    (hs : ∀ b ∈ s, ∃ a, p a ∧ f a = b) :
    s.card = ((univ : Finset α).filter p).card := by
  symm
  apply Finset.card_bij (fun a _ => f a)
  · exact fun a ha => hf a (mem_filter.mp ha).2
  · exact fun a _ b _ h => hi h
  · intro b hb
    obtain ⟨a, ha, hh⟩ := hs b hb
    exact ⟨a, by simp [ha], hh⟩

theorem cardOff {ι : Type*} [Fintype ι] (a : ι → Fin 4) (i : ι) :
    ((univ : Finset (ι → Fin 4)).filter (fun b => ∀ k, k ≠ i → b k = a k)).card = 4 := by
  classical
  have he : (univ : Finset (ι → Fin 4)).filter (fun b => ∀ k, k ≠ i → b k = a k) =
      (univ : Finset (Fin 4)).image (Function.update a i) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hb
      refine ⟨b i, ?_⟩
      funext k
      by_cases hk : k = i
      · subst k; simp
      · simp [Function.update_of_ne hk, hb k hk]
    · rintro ⟨t, rfl⟩ k hk
      exact Function.update_of_ne hk t a
  rw [he, Finset.card_image_of_injective]
  · simp
  · intro x y h
    simpa using congrFun h i

abbrev W := ℝ × ℝ
abbrev X := ℝ × W
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev I := Fin 4 → Fin 4
abbrev J := Σ i : Fin 4, {a : I // a i = 0}

noncomputable def u (i : Fin 4) : W := (1, (i : ℝ))
noncomputable def U (i : Fin 4) : Submodule ℝ W := Submodule.span ℝ {u i}

theorem une (i : Fin 4) : u i ≠ 0 := by
  intro h
  have hh := congrArg Prod.fst h
  norm_num [u] at hh

theorem uinc (i j : Fin 4) : u i ∈ U j ↔ i = j := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
    have h1 : r = 1 := by simpa [u] using congrArg Prod.fst hr
    have h2 : (j : ℝ) = (i : ℝ) := by simpa [u, h1] using congrArg Prod.snd hr
    apply Fin.ext
    exact_mod_cast h2.symm
  · rintro rfl
    exact Submodule.subset_span (Set.mem_singleton _)

noncomputable def lifted (p : W) (S : Submodule ℝ W) : Submodule ℝ X :=
  S.map (LinearMap.inr ℝ ℝ W) ⊔ Submodule.span ℝ {(1, p)}

theorem lifted_mem (p : W) (S : Submodule ℝ W) (t : ℝ) (w : W) :
    (t,w) ∈ lifted p S ↔ w - t • p ∈ S := by
  classical
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hr : r = t := by simpa using congrArg Prod.fst hxy
    have hz' : z + t • p = w := by simpa [hr] using congrArg Prod.snd hxy
    rwa [← hz', add_sub_cancel_right]
  · intro h
    refine Submodule.mem_sup.mpr ⟨(0, w - t • p), ⟨_, h, rfl⟩, t • (1,p),
      Submodule.mem_span_singleton.mpr ⟨t, rfl⟩, ?_⟩
    ext <;> simp

theorem lifted_rank (p : W) (i : Fin 4) : Module.finrank ℝ (lifted p (U i)) = 2 := by
  let A := (U i).map (LinearMap.inr ℝ ℝ W)
  let B : Submodule ℝ X := Submodule.span ℝ {(1,p)}
  have hA : Module.finrank ℝ A = 1 := by
    have he : A = Submodule.span ℝ {(0, u i)} := by
      change (Submodule.span ℝ {u i}).map (LinearMap.inr ℝ ℝ W) = _
      rw [Submodule.map_span, Set.image_singleton]
      rfl
    rw [he]
    exact finrank_span_singleton (by simpa using une i)
  have hB : Module.finrank ℝ B = 1 := by
    apply finrank_span_singleton
    intro h
    have hh := congrArg Prod.fst h
    norm_num at hh
  have hi : A ⊓ B = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨z, hz, hz'⟩ := Submodule.mem_map.mp (Submodule.mem_inf.mp hx).1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp hx).2
    have h0 : r = 0 := by simpa [← hz'] using congrArg Prod.fst hr
    simpa [h0] using hr.symm
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  change Module.finrank ℝ (A ⊔ B : Submodule ℝ X) = 2
  rw [hi, hA, hB] at h
  simpa using h

noncomputable def iso : X ≃ₗ[ℝ] V :=
  LinearEquiv.ofFinrankEq _ _ (by simp [X, W, V, Module.finrank_prod])

noncomputable def vDir (q : I → W) (a : I) : V := iso (1, q a)

noncomputable def sDir (q : I → W) (j : J) : Submodule ℝ V :=
  (lifted (q j.2.1) (U j.1)).map iso.toLinearMap

theorem sRank (q : I → W) (j : J) : Module.finrank ℝ (sDir q j) = 2 := by
  exact (LinearEquiv.finrank_eq (iso.submoduleMap (lifted (q j.2.1) (U j.1))).symm).trans
    (lifted_rank _ _)

theorem vNonzero (q : I → W) (a : I) : vDir q a ≠ 0 := by
  intro h
  have he : (1, q a) = (0 : X) := iso.injective (by simpa [vDir] using h)
  have hh := congrArg Prod.fst he
  norm_num at hh

theorem vSpan (q : I → W) (hq : Function.Injective q) (a b : I) :
    vDir q a ∈ Submodule.span ℝ {vDir q b} ↔ a = b := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
    have he : r • ((1, q b) : X) = (1, q a) := by
      apply iso.injective
      rw [map_smul]
      exact hr
    have h1 : r = 1 := by simpa using congrArg Prod.fst he
    apply hq
    simpa [h1] using (congrArg Prod.snd he).symm
  · rintro rfl
    exact Submodule.subset_span (Set.mem_singleton _)

theorem sinc (q : I → W)
    (hg : ∀ i (a b : I), q a - q b ∈ U i ↔ ∀ k, k ≠ i → a k = b k)
    (a : I) (j : J) : vDir q a ∈ sDir q j ↔ ∀ k, k ≠ j.1 → a k = j.2.1 k := by
  simpa [vDir, sDir, lifted_mem] using hg j.1 a j.2.1

theorem sInj (q : I → W)
    (hg : ∀ i (a b : I), q a - q b ∈ U i ↔ ∀ k, k ≠ i → a k = b k) :
    Function.Injective (sDir q) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have ht (k : J) : iso (0, u i) ∈ sDir q k ↔ i = k.1 := by
    simp [sDir, lifted_mem, uinc]
  have hij : i = j := (ht ⟨j,b⟩).mp (he ▸ (ht ⟨i,a⟩).mpr rfl)
  subst j
  have hb : ∀ k, k ≠ i → a.1 k = b.1 k :=
    (sinc q hg a.1 ⟨i,b⟩).mp (he ▸ (sinc q hg a.1 ⟨i,a⟩).mpr (fun _ _ => rfl))
  congr 1
  apply Subtype.ext
  funext k
  by_cases hk : k = i
  · subst k
    exact a.2.trans b.2.symm
  · exact hb k hk

theorem planarCard (q : I → W)
    (hg : ∀ i (a b : I), q a - q b ∈ U i ↔ ∀ k, k ≠ i → a k = b k) (a : I) :
    ((univ : Finset J).filter (fun j => vDir q a ∈ sDir q j)).card = 4 := by
  classical
  let f (i : Fin 4) : J := ⟨i, Function.update a i 0, Function.update_self i 0 a⟩
  rw [cardVia (fun _ => True) _ f ?_ ?_ ?_]
  · simp
  · intro i _
    refine mem_filter.mpr ⟨mem_univ (f i), (sinc q hg a (f i)).mpr ?_⟩
    intro k hk
    exact (Function.update_of_ne hk 0 a).symm
  · intro i j h
    exact congrArg Sigma.fst h
  · rintro ⟨i,b⟩ h
    refine ⟨i, trivial, ?_⟩
    have hb := (sinc q hg a ⟨i,b⟩).mp (mem_filter.mp h).2
    change (⟨i, _⟩ : J) = ⟨i,b⟩
    congr 1
    apply Subtype.ext
    funext k
    by_cases hk : k = i
    · subst k
      simpa [f] using b.2.symm
    · exact (Function.update_of_ne hk 0 a).trans (hb k hk)

set_option maxHeartbeats 800000 in
theorem assemble {ι J V : Type*} [Fintype ι] [Fintype J] [Nonempty ι]
    [AddCommGroup V] [Module ℝ V]
    (v : ι → V) (S : J → Submodule ℝ V)
    (hv : ∀ i, v i ≠ 0) (hS : Function.Injective S)
    (hD : ∀ k i, v k ∈ Submodule.span ℝ {v i} ↔ k = i)
    (hr : ∀ j, Module.finrank ℝ (S j) = 2)
    (hcP : ∀ i, ((univ : Finset J).filter (fun j => v i ∈ S j)).card = 4)
    (hcL : ∀ j, ((univ : Finset ι).filter (fun i => v i ∈ S j)).card = 4)
    (q : (ι → Fin 4) → V) (hq : Function.Injective q)
    (hgrid : ∀ i a b, q a - q b ∈ Submodule.span ℝ {v i} ↔ ∀ k, k ≠ i → a k = b k) :
    ∃ (points : Finset V) (lines planes : Finset (AffineSubspace ℝ V)),
      (∃ p ∈ points, ∃ E ∈ planes, p ∈ E) ∧
      (∀ l ∈ lines, Module.finrank ℝ l.direction = 1 ∧
        (points.filter (fun p => p ∈ l)).card = 4 ∧
        (planes.filter (fun E => l ≤ E)).card = 4) ∧
      (∀ E ∈ planes, Module.finrank ℝ E.direction = 2) ∧
      (∀ p ∈ points, ∀ E ∈ planes, p ∈ E →
        (lines.filter (fun l => p ∈ l ∧ l ≤ E)).card = 4) := by
  classical
  let D (i : ι) := Submodule.span ℝ {v i}
  let L (a : ι → Fin 4) (i : ι) := AffineSubspace.mk' (q a) (D i)
  let E (a : ι → Fin 4) (j : J) := AffineSubspace.mk' (q a) (S j)
  let points := univ.image q
  let lines := univ.image (fun t : (ι → Fin 4) × ι => L t.1 t.2)
  let planes := univ.image (fun t : (ι → Fin 4) × J => E t.1 t.2)
  have hli (a : ι → Fin 4) : Function.Injective (L a) := by
    intro i k h
    have hd : D i = D k := by simpa only [L, AffineSubspace.direction_mk'] using congrArg AffineSubspace.direction h
    have hi : v i ∈ D i := Submodule.subset_span (Set.mem_singleton _)
    rw [hd] at hi
    exact (hD i k).mp hi
  have hei (a : ι → Fin 4) : Function.Injective (E a) := by
    intro j k h
    exact hS (by simpa only [E, AffineSubspace.direction_mk'] using congrArg AffineSubspace.direction h)
  have hp (a b : ι → Fin 4) (i : ι) : q b ∈ L a i ↔ ∀ k, k ≠ i → b k = a k := by
    change q b ∈ AffineSubspace.mk' (q a) (D i) ↔ _
    rw [AffineSubspace.mem_mk']
    exact hgrid i b a
  have hl (a : ι → Fin 4) (i : ι) (A : AffineSubspace ℝ V) (ha : q a ∈ A) :
      L a i ≤ A ↔ v i ∈ A.direction := by
    calc
      L a i ≤ A ↔ AffineSubspace.mk' (q a) (D i) ≤ AffineSubspace.mk' (q a) A.direction := by
        rw [AffineSubspace.mk'_eq ha]
      _ ↔ _ := by rw [AffineSubspace.mk'_le_mk'_iff]; simp [D, Submodule.span_le]
  refine ⟨points, lines, planes, ?_, ?_, ?_, ?_⟩
  · let i : ι := Classical.choice inferInstance
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < ((univ : Finset J).filter (fun j => v i ∈ S j)).card by rw [hcP]; decide)
    exact ⟨q 0, mem_image.mpr ⟨0, mem_univ _, rfl⟩,
      E 0 j, mem_image.mpr ⟨(0,j), mem_univ _, rfl⟩, AffineSubspace.self_mem_mk' _ _⟩
  · intro l h
    obtain ⟨⟨a,i⟩, _, rfl⟩ := mem_image.mp h
    refine ⟨?_, ?_, ?_⟩
    · change Module.finrank ℝ (AffineSubspace.mk' (q a) (D i)).direction = 1
      rw [AffineSubspace.direction_mk']
      exact finrank_span_singleton (hv i)
    · rw [cardVia (fun b => ∀ k, k ≠ i → b k = a k) _ q ?_ hq ?_, cardOff]
      · intro b hb
        exact mem_filter.mpr ⟨mem_image.mpr ⟨b, mem_univ _, rfl⟩, (hp a b i).mpr hb⟩
      · intro p hp'
        obtain ⟨h1, h2⟩ := mem_filter.mp hp'
        obtain ⟨b, _, rfl⟩ := mem_image.mp h1
        exact ⟨b, (hp a b i).mp h2, rfl⟩
    · rw [cardVia (fun j => v i ∈ S j) _ (E a) ?_ (hei a) ?_, hcP]
      · intro j hj
        exact mem_filter.mpr ⟨mem_image.mpr ⟨(a,j), mem_univ _, rfl⟩,
          (hl a i _ (AffineSubspace.self_mem_mk' _ _)).mpr (by simpa only [E, AffineSubspace.direction_mk'] using hj)⟩
      · intro A hA
        obtain ⟨h1, h2⟩ := mem_filter.mp hA
        obtain ⟨⟨b,j⟩, _, rfl⟩ := mem_image.mp h1
        have hm : q a ∈ E b j := h2 (AffineSubspace.self_mem_mk' _ _)
        exact ⟨j, by simpa only [E, AffineSubspace.direction_mk'] using (hl a i _ hm).mp h2,
          by simpa only [E, AffineSubspace.direction_mk'] using AffineSubspace.mk'_eq hm⟩
  · intro A hA
    obtain ⟨⟨a,j⟩, _, rfl⟩ := mem_image.mp hA
    change Module.finrank ℝ (AffineSubspace.mk' (q a) (S j)).direction = 2
    rw [AffineSubspace.direction_mk']
    exact hr j
  · intro p hp' A hA hm
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp'
    obtain ⟨⟨b,j⟩, _, rfl⟩ := mem_image.mp hA
    rw [cardVia (fun i => v i ∈ S j) _ (L a) ?_ (hli a) ?_, hcL]
    · intro i hi
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(a,i), mem_univ _, rfl⟩,
        AffineSubspace.self_mem_mk' _ _, (hl a i _ hm).mpr (by simpa only [E, AffineSubspace.direction_mk'] using hi)⟩
    · intro l hl'
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hl'
      obtain ⟨⟨c,i⟩, _, rfl⟩ := mem_image.mp h1
      have he : L a i = L c i := by simpa only [L, AffineSubspace.direction_mk'] using AffineSubspace.mk'_eq h2
      refine ⟨i, ?_, he⟩
      have h4 : L a i ≤ E b j := he.symm ▸ h3
      simpa only [E, AffineSubspace.direction_mk'] using (hl a i _ hm).mp h4

end OMA.Arr393617

open OMA.Arr393617 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_393617.main := by
  classical
  obtain ⟨p, hp, hg⟩ := grid u une U
  have hg' (i : Fin 4) (a b : I) : p a - p b ∈ U i ↔ ∀ k, k ≠ i → a k = b k := by
    simpa only [uinc] using hg i a b
  let v := vDir p
  let S := sDir p
  have hcL (j : J) : ((univ : Finset I).filter (fun i => v i ∈ S j)).card = 4 := by
    convert (cardOff j.2.1 j.1) using 2
    ext a
    simp only [mem_filter, mem_univ, true_and, v, S, sinc p hg']
  obtain ⟨q, hq, hqg⟩ := grid v (vNonzero p) (fun i => Submodule.span ℝ {v i})
  refine assemble v S (vNonzero p) (sInj p hg') (vSpan p hp) (sRank p)
    (planarCard p hg') hcL q hq ?_
  intro i a b
  simpa only [v, vSpan p hp] using hqg i a b
