import OMAStatements.S_mo_161471

/-!
# Is Euler-characteristic of a simplicial complex on $n$ vertices and $f$ facets at most $n^{O(\log f)}$?

Source: https://mathoverflow.net/questions/161471
Credit: @tbarton16

Is the Euler characteristic of a finite simplicial complex on $n$ vertices
with $f$ facets at most $n^{O(\log f)}$? A facet is a maximal face under
inclusion. This asks for the weaker bound suggested after David Speyer gave
a counterexample to a bound polynomial in the number of facets alone.

The vertices are labelled $0,\ldots,n-1$, and every singleton is a face.
Only nonempty faces are recorded. A face with $k$ vertices contributes
$(-1)^{k-1}$ to the ordinary Euler characteristic. The bound is on the
signed Euler characteristic, not its absolute value.

The proposed bound asks for one real constant $C>0$, independent of the
complex, such that for every such complex with $n\ge 1$ and $f\ge 1$ the
Euler characteristic is at most $\exp(C\log n\log f)$, with natural
logarithms.
-/

namespace Src.S_mo_161471

open scoped BigOperators

noncomputable def eulerCharacteristic {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) : ℤ := by
  classical
  exact ∑ s ∈ ((Finset.univ : Finset (Fin n)).powerset.filter (fun s => s ∈ K.faces)),
    (-1 : ℤ) ^ (s.card - 1)

noncomputable def facetCount {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) : ℕ :=
  Set.ncard {s : Finset (Fin n) | Maximal (fun t => t ∈ K.faces) s}

def Claim : Prop :=
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
        0 < n → 0 < facetCount K →
          (eulerCharacteristic K : ℝ) ≤
            Real.exp (C * Real.log (n : ℝ) * Real.log (facetCount K : ℝ)) 

end Src.S_mo_161471


open scoped BigOperators
open Finset

namespace Src.S_mo_161471

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euler characteristic for an arbitrary finite vertex type. -/
noncomputable def chiGen (K : AbstractSimplicialComplex ι) : ℤ := by
  classical
  exact ∑ s ∈ ((Finset.univ : Finset ι).powerset.filter (fun s => s ∈ K.faces)),
    (-1 : ℤ) ^ (s.card - 1)

/-- Number of facets for an arbitrary finite vertex type. -/
noncomputable def facetGen (K : AbstractSimplicialComplex ι) : ℕ :=
  Set.ncard {s : Finset ι | Maximal (fun t => t ∈ K.faces) s}

end General

lemma eulerCharacteristic_eq_chiGen {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    eulerCharacteristic K = chiGen K := rfl

lemma facetCount_eq_facetGen {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    facetCount K = facetGen K := rfl

section Transport

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

/-- Transport an abstract simplicial complex along an equivalence of vertex types. -/
def mapComplex (e : ι ≃ α) (K : AbstractSimplicialComplex ι) : AbstractSimplicialComplex α where
  faces := {s | s.map e.symm.toEmbedding ∈ K.faces}
  isRelLowerSet_faces := by
    intro s hs
    have h := K.isRelLowerSet_faces hs
    refine ⟨?_, ?_⟩
    · have := h.1
      simpa [Finset.map_nonempty] using this
    · intro t hts ht
      apply h.2 (Finset.map_subset_map.2 hts)
      exact Finset.map_nonempty.2 ht
  singleton_mem := by
    intro v
    simpa [Finset.map_singleton] using K.singleton_mem (e.symm v)

lemma mapComplex_faces (e : ι ≃ α) (K : AbstractSimplicialComplex ι) (s : Finset α) :
    s ∈ (mapComplex e K).faces ↔ s.map e.symm.toEmbedding ∈ K.faces := Iff.rfl

lemma map_map_symm (e : ι ≃ α) (s : Finset α) :
    (s.map e.symm.toEmbedding).map e.toEmbedding = s := by
  rw [Finset.map_map]
  have hcomp : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl α := by
    ext x
    simp
  rw [hcomp]
  exact Finset.map_refl

lemma map_symm_map (e : ι ≃ α) (t : Finset ι) :
    (t.map e.toEmbedding).map e.symm.toEmbedding = t := by
  rw [Finset.map_map]
  have hcomp : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl ι := by
    ext x
    simp
  rw [hcomp]
  exact Finset.map_refl

lemma chiGen_mapComplex (e : ι ≃ α) (K : AbstractSimplicialComplex ι) :
    chiGen (mapComplex e K) = chiGen K := by
  classical
  unfold chiGen
  apply Finset.sum_nbij' (fun s => s.map e.symm.toEmbedding) (fun t => t.map e.toEmbedding)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powerset] at hs ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    exact (mapComplex_faces e K s).1 hs.2
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset] at ht ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    change (t.map e.toEmbedding).map e.symm.toEmbedding ∈ K.faces
    rw [map_symm_map]
    exact ht.2
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powerset] at hs
    exact map_map_symm e s
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset] at ht
    exact map_symm_map e t
  · intro s hs
    simp [Finset.card_map]

lemma maximal_mapComplex (e : ι ≃ α) (K : AbstractSimplicialComplex ι) (s : Finset α) :
    Maximal (fun t => t ∈ (mapComplex e K).faces) s ↔
      Maximal (fun t => t ∈ K.faces) (s.map e.symm.toEmbedding) := by
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨hs, ?_⟩
    intro u hu htu
    let v := u.map e.toEmbedding
    have hv : v ∈ (mapComplex e K).faces := by
      change v.map e.symm.toEmbedding ∈ K.faces
      rw [map_symm_map]
      exact hu
    have hsv : s ≤ v := by
      have hsub := (Finset.map_subset_map (f := e.toEmbedding)).2 htu
      rwa [map_map_symm] at hsub
    have hvs := hmax hv hsv
    have hsub := (Finset.map_subset_map (f := e.symm.toEmbedding)).2 hvs
    rwa [map_symm_map] at hsub
  · rintro ⟨ht, hmax⟩
    refine ⟨ht, ?_⟩
    intro v hv hsv
    let u := v.map e.symm.toEmbedding
    have hu : u ∈ K.faces := hv
    have htu : s.map e.symm.toEmbedding ≤ u := (Finset.map_subset_map (f := e.symm.toEmbedding)).2 hsv
    have hut := hmax hu htu
    have hsub := (Finset.map_subset_map (f := e.toEmbedding)).2 hut
    rwa [map_map_symm, map_map_symm] at hsub

lemma facetGen_mapComplex (e : ι ≃ α) (K : AbstractSimplicialComplex ι) :
    facetGen (mapComplex e K) = facetGen K := by
  classical
  unfold facetGen
  apply Set.ncard_congr (fun s hs => s.map e.symm.toEmbedding)
  · intro s hs
    exact (maximal_mapComplex e K s).1 hs
  · intro s t hs ht h
    exact Finset.map_injective _ h
  · intro t ht
    refine ⟨t.map e.toEmbedding, ?_, ?_⟩
    · apply (maximal_mapComplex e K _).2
      rwa [map_symm_map]
    · exact map_symm_map e t

end Transport
section Product
variable {r : ℕ}
def blockFiber (i : Fin r) (S : Finset (Fin r × Fin 3)) : Finset (Fin 3) :=
  (S.filter (fun x => x.1 = i)).image Prod.snd

def unblock (g : Fin r → Finset (Fin 3)) : Finset (Fin r × Fin 3) :=
  univ.biUnion (fun i => (g i).image (fun b => (i, b)))

lemma fiber_unblock (g : Fin r → Finset (Fin 3)) (i : Fin r) :
    blockFiber i (unblock g) = g i := by
  ext b
  simp [blockFiber, unblock]

lemma unblock_fiber (S : Finset (Fin r × Fin 3)) :
    unblock (fun i => blockFiber i S) = S := by
  ext x
  cases x with
  | mk i b =>
    simp [blockFiber, unblock]

lemma card_unblock (g : Fin r → Finset (Fin 3)) :
    (unblock g).card = ∑ i, (g i).card := by
  classical
  unfold unblock
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.card_image_of_injective
    intro a b h
    exact Prod.mk.inj h |>.2
  · intro i hi j hj hne
    apply Finset.disjoint_left.2
    intro x hxi hxj
    simp only [Finset.mem_image] at hxi hxj
    rcases hxi with ⟨b, hb, rfl⟩
    rcases hxj with ⟨c, hc, hxc⟩
    exact hne (Prod.mk.inj hxc).1.symm

def badBlocks : Finset (Finset (Fin 3)) :=
  univ.powerset.filter (fun T => 2 ≤ T.card)

lemma badBlocks_sum : ∑ T ∈ badBlocks, (-1 : ℤ) ^ T.card = 2 := by
  decide

lemma sum_nonempty_sign {V : Type*} [Fintype V] [DecidableEq V] (hV : (univ : Finset V).Nonempty) :
    ∑ S ∈ (univ.powerset.filter (fun S : Finset V => S.Nonempty)), (-1 : ℤ) ^ (S.card - 1) = 1 := by
  classical
  simp only [Finset.powerset_univ]
  have hall := Finset.sum_powerset_neg_one_pow_card_of_nonempty hV
  have hfil : (univ.powerset.filter (fun S : Finset V => ¬ S.Nonempty)) = {∅} := by
    ext S
    simp [Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty]
  rw [← Finset.sum_filter_add_sum_filter_not (univ.powerset) (fun S : Finset V => S.Nonempty)
    (fun S => (-1 : ℤ) ^ S.card)] at hall
  rw [hfil] at hall
  simp at hall
  -- hall : sum nonempty (-1)^card + 1 = 0? 
  have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset V => S.Nonempty),
      (-1 : ℤ) ^ (S.card - 1) = - (-1 : ℤ) ^ S.card := by
    intro S hS
    simp only [Finset.mem_filter] at hS
    have hpos : 0 < S.card := Finset.card_pos.2 hS.2
    have h := pow_succ (-1 : ℤ) (S.card - 1)
    rw [Nat.sub_add_cancel hpos] at h
    -- h : (-1)^card = (-1)^(card-1) * -1
    rw [h]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_neg_distrib]
  have hs : ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.Nonempty), (-1 : ℤ) ^ S.card = -1 := by
    linarith
  rw [hs]
  norm_num

lemma card_blockFiber (i : Fin r) (S : Finset (Fin r × Fin 3)) :
    (blockFiber i S).card = (S.filter (fun x => x.1 = i)).card := by
  classical
  unfold blockFiber
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
  exact Prod.ext (hx.2.trans hy.2.symm) h

def badFinset : Finset (Finset (Fin r × Fin 3)) :=
  univ.powerset.filter (fun S => ∀ i, 2 ≤ (S.filter (fun x => x.1 = i)).card)

lemma unblock_injective : Function.Injective (unblock : (Fin r → Finset (Fin 3)) → Finset (Fin r × Fin 3)) := by
  intro g h gh
  funext i
  rw [← fiber_unblock g i, ← fiber_unblock h i, gh]

lemma badFinset_eq_image :
    badFinset = (Fintype.piFinset (fun _ : Fin r => badBlocks)).image unblock := by
  classical
  ext S
  simp only [badFinset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    Finset.mem_image, Fintype.mem_piFinset, badBlocks]
  constructor
  · intro hS
    refine ⟨fun i => blockFiber i S, ?_, unblock_fiber S⟩
    intro i
    have h := hS i
    rw [← card_blockFiber] at h
    exact h
  · rintro ⟨g, hg, rfl⟩
    intro i
    have h := hg i
    rw [← card_blockFiber, fiber_unblock]
    exact h

lemma badFinset_sum : ∑ S ∈ (badFinset : Finset (Finset (Fin r × Fin 3))), (-1 : ℤ) ^ S.card = 2 ^ r := by
  classical
  rw [badFinset_eq_image]
  rw [Finset.sum_image unblock_injective.injOn]
  have hterm : ∀ g ∈ Fintype.piFinset (fun _ : Fin r => badBlocks),
      (-1 : ℤ) ^ (unblock g).card = ∏ i, (-1 : ℤ) ^ (g i).card := by
    intro g hg
    rw [card_unblock, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.prod_univ_sum (fun _ : Fin r => badBlocks) (fun i T => (-1 : ℤ) ^ T.card)]
  have : ∀ i ∈ (univ : Finset (Fin r)), ∑ T ∈ badBlocks, (-1 : ℤ) ^ T.card = 2 := by
    intro i hi
    exact badBlocks_sum
  rw [Finset.prod_congr rfl this]
  simp [Finset.prod_const, Finset.card_univ]

noncomputable def Kprod (r : ℕ) : AbstractSimplicialComplex (Fin r × Fin 3) := by
  classical
  exact
  { faces := {S | S.Nonempty ∧ ∃ i, (S.filter (fun x => x.1 = i)).card ≤ 1}
    isRelLowerSet_faces := by
      intro S hS
      refine ⟨hS.1, ?_⟩
      intro T hTS hT
      obtain ⟨i, hi⟩ := hS.2
      exact ⟨hT, i, le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hTS)) hi⟩
    singleton_mem := by
      intro x
      refine ⟨Finset.singleton_nonempty x, x.1, ?_⟩
      exact le_trans (Finset.card_filter_le _ _) (by simp) }

lemma Kprod_faces (r : ℕ) (S : Finset (Fin r × Fin 3)) :
    S ∈ (Kprod r).faces ↔ S.Nonempty ∧ ∃ i, (S.filter (fun x => x.1 = i)).card ≤ 1 := Iff.rfl

lemma chiGen_Kprod {r : ℕ} (hr : 0 < r) : chiGen (Kprod r) = 1 + 2 ^ r := by
  classical
  let V := Fin r × Fin 3
  have hV : (univ : Finset V).Nonempty := ⟨(⟨0, hr⟩, 0), mem_univ _⟩
  have hfull := sum_nonempty_sign hV
  let badPred := fun S : Finset V => ∀ i, 2 ≤ (S.filter (fun x => x.1 = i)).card
  have hbad_nonempty : ∀ S : Finset V, badPred S → S.Nonempty := by
    intro S hbad
    let i0 : Fin r := ⟨0, hr⟩
    have h := hbad i0
    have hpos : 0 < (S.filter (fun x => x.1 = i0)).card := lt_of_lt_of_le (by norm_num) h
    have hne := Finset.card_pos.1 hpos
    exact Finset.Nonempty.mono (Finset.filter_subset _ _) hne
  have hbad_eq : (univ.powerset.filter (fun S : Finset V => S.Nonempty)).filter badPred = badFinset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, badFinset]
    constructor
    · rintro ⟨hne, hbad⟩
      exact hbad
    · intro hbad
      exact ⟨hbad_nonempty S hbad, hbad⟩
  have hbadsign : ∑ S ∈ (badFinset : Finset (Finset V)), (-1 : ℤ) ^ (S.card - 1) = -2 ^ r := by
    have hsum := badFinset_sum (r := r)
    have hterm : ∀ S ∈ (badFinset : Finset (Finset V)), (-1 : ℤ) ^ (S.card - 1) = - (-1 : ℤ) ^ S.card := by
      intro S hS
      simp only [badFinset, Finset.mem_filter] at hS
      have hne := hbad_nonempty S hS.2
      have hpos : 0 < S.card := Finset.card_pos.2 hne
      have h := pow_succ (-1 : ℤ) (S.card - 1)
      rw [Nat.sub_add_cancel hpos] at h
      rw [h]
      ring
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_neg_distrib]
    rw [hsum]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (univ.powerset.filter (fun S : Finset V => S.Nonempty)) badPred (fun S => (-1 : ℤ) ^ (S.card - 1))
  rw [hbad_eq, hbadsign] at hsplit
  have hfaces : univ.powerset.filter (fun S => S ∈ (Kprod r).faces) =
      (univ.powerset.filter (fun S : Finset V => S.Nonempty)).filter (fun S => ¬ badPred S) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, Kprod_faces,
      badPred, not_forall, not_le]
    constructor
    · rintro ⟨hne, i, hi⟩
      exact ⟨hne, i, Nat.lt_succ_of_le hi⟩
    · rintro ⟨hne, i, hi⟩
      exact ⟨hne, i, Nat.le_of_lt_succ hi⟩
  unfold chiGen
  rw [hfaces]
  linarith

noncomputable def facetFin {r : ℕ} (i : Fin r) (a : Fin 3) : Finset (Fin r × Fin 3) := by
  classical
  exact univ.filter (fun x => x.1 ≠ i ∨ x.2 = a)

lemma mem_facetFin {r : ℕ} {i : Fin r} {a : Fin 3} {x : Fin r × Fin 3} :
    x ∈ facetFin i a ↔ x.1 ≠ i ∨ x.2 = a := by
  classical
  simp [facetFin]

lemma facetFin_face {r : ℕ} (i : Fin r) (a : Fin 3) : facetFin i a ∈ (Kprod r).faces := by
  classical
  refine ⟨⟨(i, a), by simp [mem_facetFin]⟩, i, ?_⟩
  -- filter of facet at block i is {(i,a)}
  have hfil : (facetFin i a).filter (fun x => x.1 = i) = {(i, a)} := by
    ext x
    simp [mem_facetFin]
    constructor
    · rintro ⟨hx, hxi⟩
      -- hx : x.1≠i ∨ x.2=a; hxi:x.1=i ⇒x.2=a
      rcases hx with hne | ha
      · exact absurd hxi hne
      · exact Prod.ext hxi ha
    · rintro rfl
      exact ⟨Or.inr rfl, rfl⟩
  rw [hfil]
  simp

lemma facetFin_maximal {r : ℕ} (i : Fin r) (a : Fin 3) :
    Maximal (fun t => t ∈ (Kprod r).faces) (facetFin i a) := by
  classical
  refine ⟨facetFin_face i a, ?_⟩
  intro T hT hFT
  intro x hx
  by_cases hxF : x ∈ facetFin i a
  · exact hxF
  · exfalso
    have hxi : x.1 = i := by
      by_contra hne
      exact hxF (mem_facetFin.2 (Or.inl hne))
    have hxa : x.2 ≠ a := by
      intro ha
      exact hxF (mem_facetFin.2 (Or.inr ha))
    obtain ⟨j, hj⟩ := hT.2
    by_cases hji : j = i
    · subst j
      -- pair subset
      have hpair : ({(i, a), x} : Finset (Fin r × Fin 3)) ⊆ T.filter (fun x => x.1 = i) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_filter.2 ⟨hFT (mem_facetFin.2 (Or.inr rfl)), rfl⟩
        · exact Finset.mem_filter.2 ⟨hx, hxi⟩
      have hne : (i, a) ≠ x := by
        intro h
        exact hxa (Prod.mk.inj h).2.symm
      have hcard := Finset.card_le_card hpair
      rw [Finset.card_pair hne] at hcard
      omega
    · -- all of block j is in T
      let img := univ.image (fun b : Fin 3 => (j, b))
      have hsub : img ⊆ T.filter (fun x => x.1 = j) := by
        intro y hy
        simp only [img, Finset.mem_image, Finset.mem_univ, true_and] at hy
        rcases hy with ⟨b, rfl⟩
        apply Finset.mem_filter.2
        refine ⟨hFT ?_, rfl⟩
        exact mem_facetFin.2 (Or.inl (fun h => hji h))
      have hinj : Function.Injective (fun b : Fin 3 => (j, b)) := by
        intro b c h
        exact Prod.mk.inj h |>.2
      have hcard : img.card = 3 := by
        rw [Finset.card_image_of_injective _ hinj]
        simp
      have := Finset.card_le_card hsub
      rw [hcard] at this
      omega

lemma face_subset_facetFin {r : ℕ} {S : Finset (Fin r × Fin 3)} (hS : S ∈ (Kprod r).faces) :
    ∃ i a, S ⊆ facetFin i a := by
  classical
  obtain ⟨hne, i, hi⟩ := hS
  have hcard : (blockFiber i S).card ≤ 1 := by
    rw [card_blockFiber]
    exact hi
  obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.1 hcard
  refine ⟨i, a, ?_⟩
  intro x hx
  by_cases hxi : x.1 = i
  · apply mem_facetFin.2
    right
    have : x.2 ∈ blockFiber i S := by
      simp only [blockFiber, Finset.mem_image, Finset.mem_filter]
      exact ⟨x, ⟨hx, hxi⟩, rfl⟩
    have := ha this
    simpa using this
  · exact mem_facetFin.2 (Or.inl hxi)

lemma facetPair_injective {r : ℕ} :
    Function.Injective (fun p : Fin r × Fin 3 => facetFin p.1 p.2) := by
  classical
  intro p q h
  dsimp at h
  by_cases hij : p.1 = q.1
  · have hmem : (p.1, p.2) ∈ facetFin q.1 q.2 := by
      rw [← h]
      exact mem_facetFin.2 (Or.inr rfl)
    have := mem_facetFin.1 hmem
    rcases this with hne | hab
    · exact absurd hij hne
    · exact Prod.ext hij hab
  · obtain ⟨c, hc⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin 3) (by decide) q.2
    let x : Fin r × Fin 3 := (q.1, c)
    have hx : x ∈ facetFin p.1 p.2 := mem_facetFin.2 (Or.inl (fun hji => hij hji.symm))
    have hxq : x ∈ facetFin q.1 q.2 := by
      rw [← h]
      exact hx
    have := mem_facetFin.1 hxq
    rcases this with hne | hcb
    · exact absurd rfl hne
    · exact absurd hcb hc

lemma facetGen_Kprod (r : ℕ) : facetGen (Kprod r) = r * 3 := by
  classical
  unfold facetGen
  have hset : {s : Finset (Fin r × Fin 3) | Maximal (fun t => t ∈ (Kprod r).faces) s} =
      ((univ.image (fun p : Fin r × Fin 3 => facetFin p.1 p.2)) : Finset (Finset (Fin r × Fin 3))) := by
    ext s
    constructor
    · intro hs
      obtain ⟨i, a, hsub⟩ := face_subset_facetFin hs.1
      have hFs := facetFin_face i a
      have hsup := hs.2 hFs hsub
      have heq : s = facetFin i a := le_antisymm hsub hsup
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, heq.symm⟩)
    · intro hs
      have := Finset.mem_coe.1 hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 this
      exact facetFin_maximal p.1 p.2
  rw [hset]
  rw [Set.ncard_coe_finset]
  rw [Finset.card_image_of_injective _ facetPair_injective]
  simp [Fintype.card_prod]
end Product

end Src.S_mo_161471

open Src.S_mo_161471

theorem Task.claim_fails : ¬ Src.S_mo_161471.Claim := by
  intro hclaim
  obtain ⟨C, hC, hbound⟩ := hclaim
  have hbase := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hbase' : Filter.Tendsto (fun x : ℝ => Real.log x ^ 2 / x) Filter.atTop (nhds 0) := by
    simpa using hbase
  have hr3 : Filter.Tendsto (fun r : ℕ => (r : ℝ) * 3) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)
  have hcomp := (hbase'.comp hr3).const_mul 3
  have hlim' : Filter.Tendsto (fun r : ℕ => Real.log ((r : ℝ) * 3) ^ 2 / (r : ℝ)) Filter.atTop (nhds (3 * 0)) := by
    apply hcomp.congr'
    filter_upwards [Filter.eventually_ne_atTop 0] with r hr
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    dsimp
    field_simp [hr']
  have hlim : Filter.Tendsto (fun r : ℕ => Real.log ((r : ℝ) * 3) ^ 2 / (r : ℝ)) Filter.atTop (nhds 0) := by
    simpa using hlim'
  have hε : 0 < Real.log 2 / C := div_pos (Real.log_pos (by norm_num)) hC
  have hev : ∀ᶠ r : ℕ in Filter.atTop, Real.log ((r : ℝ) * 3) ^ 2 / (r : ℝ) < Real.log 2 / C :=
    (tendsto_order.1 hlim).2 _ hε
  obtain ⟨r, hrlt, hrge⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  let n := r * 3
  let K := mapComplex finProdFinEquiv (Kprod r)
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hrge)
  have hn : 0 < n := Nat.mul_pos (lt_of_lt_of_le zero_lt_one hrge) (by norm_num)
  have hf : 0 < facetCount K := by
    rw [facetCount_eq_facetGen, facetGen_mapComplex, facetGen_Kprod]
    exact hn
  have hchi : eulerCharacteristic K = 1 + 2 ^ r := by
    rw [eulerCharacteristic_eq_chiGen, chiGen_mapComplex, chiGen_Kprod (lt_of_lt_of_le zero_lt_one hrge)]
  have hboundK := hbound n K hn hf
  rw [hchi, facetCount_eq_facetGen, facetGen_mapComplex, facetGen_Kprod] at hboundK
  have hlog : C * Real.log (n : ℝ) ^ 2 < (r : ℝ) * Real.log 2 := by
    have h := (div_lt_iff₀ hrpos).1 hrlt
    have h2 := mul_lt_mul_of_pos_left h hC
    have heq : C * ((Real.log 2 / C) * (r : ℝ)) = (r : ℝ) * Real.log 2 := by
      field_simp [ne_of_gt hC]
    rw [heq] at h2
    -- h : log^2 < (log2/C)*r ; h2 : C*log^2 < ...
    simpa [n] using h2
  have harg : C * Real.log (n : ℝ) * Real.log (n : ℝ) = C * Real.log (n : ℝ) ^ 2 := by ring
  have hexp : Real.exp (C * Real.log (n : ℝ) * Real.log (n : ℝ)) < (1 + 2 ^ r : ℝ) := by
    rw [harg]
    calc
      Real.exp (C * Real.log (n : ℝ) ^ 2) < Real.exp ((r : ℝ) * Real.log 2) := Real.exp_lt_exp.2 hlog
      _ = (2 : ℝ) ^ r := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ < 1 + 2 ^ r := by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) r]
  have hboundK' : (1 + 2 ^ r : ℝ) ≤ Real.exp (C * Real.log (n : ℝ) * Real.log (n : ℝ)) := by
    simpa [n] using hboundK
  exact not_le_of_gt hexp hboundK'

namespace Src.S_mo_161471.Bridge

open Src.S_mo_161471

lemma numFacets_eq {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    OMA.S_mo_161471.numFacets K = facetCount K := by
  classical
  unfold OMA.S_mo_161471.numFacets facetCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext s
  rw [Finset.mem_coe, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Set.mem_setOf_eq, OMA.S_mo_161471.IsFacet]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun t ht hst => (h t ht hst).le⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun t ht hst => le_antisymm (h ht hst) hst⟩

lemma eulerChar_eq {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    OMA.S_mo_161471.eulerChar K = eulerCharacteristic K := by
  classical
  unfold OMA.S_mo_161471.eulerChar eulerCharacteristic
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_powerset, Finset.subset_univ, true_and]

lemma eulerCharacteristic_le_one {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (hn : 0 < n) (h1 : facetCount K = 1) : eulerCharacteristic K ≤ 1 := by
  classical
  obtain ⟨F, hF⟩ := Set.ncard_eq_one.mp h1
  have hmaxF : Maximal (fun t => t ∈ K.faces) F := by
    have hmem : F ∈ {s : Finset (Fin n) | Maximal (fun t => t ∈ K.faces) s} := by
      rw [hF]
      exact Set.mem_singleton F
    exact hmem
  have hle : ∀ s ∈ K.faces, s ⊆ F := by
    intro s hs
    obtain ⟨m, hsm, hm⟩ := Finite.exists_le_maximal (p := fun t => t ∈ K.faces) hs
    have hmem : m ∈ {s : Finset (Fin n) | Maximal (fun t => t ∈ K.faces) s} := hm
    rw [hF, Set.mem_singleton_iff] at hmem
    rw [hmem] at hsm
    exact hsm
  have hFuniv : F = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    exact hle {v} (K.singleton_mem v) (Finset.mem_singleton_self v)
  have hfaces : ∑ s ∈ ((Finset.univ : Finset (Fin n)).powerset.filter (fun s => s ∈ K.faces)),
      (-1 : ℤ) ^ (s.card - 1) =
      ∑ s ∈ (Finset.univ.powerset.filter (fun S : Finset (Fin n) => S.Nonempty)),
      (-1 : ℤ) ^ (s.card - 1) := by
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · intro hs
      exact (K.isRelLowerSet_faces hs).1
    · intro hs
      have hsF : s ≤ F := by
        rw [hFuniv]
        exact Finset.subset_univ s
      exact (K.isRelLowerSet_faces hmaxF.1).2 hsF hs
  have hV : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hchi : eulerCharacteristic K = 1 := by
    unfold eulerCharacteristic
    rw [hfaces, sum_nonempty_sign hV]
  exact hchi.le

lemma claim_of_bound
    (h : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n f : ℕ) (V : Type) [Fintype V] (K : AbstractSimplicialComplex V),
      Fintype.card V = n → 2 ≤ f → OMA.S_mo_161471.numFacets K = f →
        |(OMA.S_mo_161471.eulerChar K : ℝ)| ≤ (n : ℝ) ^ (C * Real.log f)) :
    Claim := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, by linarith, fun n K hn hf => ?_⟩
  rcases Nat.lt_or_ge (facetCount K) 2 with h1 | h2
  · have hone : facetCount K = 1 := by omega
    rw [hone, Nat.cast_one, Real.log_one, mul_zero, Real.exp_zero]
    exact_mod_cast eulerCharacteristic_le_one K hn hone
  · have hK := hb n (facetCount K) (Fin n) K (Fintype.card_fin n) h2 (numFacets_eq K)
    rw [eulerChar_eq] at hK
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc (eulerCharacteristic K : ℝ) ≤ |(eulerCharacteristic K : ℝ)| := le_abs_self _
      _ ≤ (n : ℝ) ^ (C * Real.log (facetCount K)) := hK
      _ = Real.exp (C * Real.log n * Real.log (facetCount K)) := by
        rw [Real.rpow_def_of_pos hn']
        congr 1
        ring

end Src.S_mo_161471.Bridge

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161471.main) := fun h =>
  Task.claim_fails (Src.S_mo_161471.Bridge.claim_of_bound h)
