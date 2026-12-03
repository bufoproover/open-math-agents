import OMAStatements.S_mo_401643

open CategoryTheory OMA.S_mo_401643

universe u v w

namespace Mo401643

instance : Category.{u} F1Alg.{u} := f1AlgCategory

def symHom {M N : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N]
    (s : M →*₀ M) (p : M →*₀ N) : M →*₀ N where
  toFun x := p x * p (s x)
  map_one' := by simp
  map_zero' := by simp
  map_mul' x y := by simp only [map_mul]; ac_rfl

lemma fixed {C : Type v} [Category.{w} C] (F : C ⥤ F1Alg.{u})
    [F.Full] [F.Faithful] {A B : C} (s : A ⟶ A) (p : A ⟶ B)
    (hs : s ≫ s = 𝟙 A) : ∃ q : A ⟶ B, s ≫ q = q := by
  let : CommMonoidWithZero (F.obj A).α := (F.obj A).str
  let : CommMonoidWithZero (F.obj B).α := (F.obj B).str
  let a : (F.obj A).α →*₀ (F.obj A).α := F.map s
  let b : (F.obj A).α →*₀ (F.obj B).α := F.map p
  let c : F.obj A ⟶ F.obj B := symHom a b
  have ha : a.comp a = MonoidWithZeroHom.id _ := by
    change F.map s ≫ F.map s = 𝟙 (F.obj A)
    rw [← F.map_comp, hs, F.map_id]
  have hax (x : (F.obj A).α) : a (a x) = x :=
    DFunLike.congr_fun ha x
  have hc : F.map s ≫ c = c := by
    change (symHom a b).comp a = symHom a b
    ext x
    change b (a x) * b (a (a x)) = b x * b (a x)
    rw [hax, mul_comm]
  obtain ⟨q, hq⟩ := F.map_surjective c
  refine ⟨q, F.map_injective ?_⟩
  rw [F.map_comp, hq, hc]

lemma no_fixed {R : Type u} [CommSemiring R] [Nontrivial R]
    (f : R × R →+* R) (h : f (0, 1) = f (1, 0)) : False := by
  have hz : f (0, 1) = 0 := calc
    f (0, 1) = f ((0, 1) * (0, 1)) := by simp
    _ = f (0, 1) * f (0, 1) := map_mul _ _ _
    _ = f ((0, 1) * (1, 0)) := by rw [map_mul, h]
    _ = 0 := by
      rw [show ((0, 1) : R × R) * (1, 0) = 0 from Prod.ext (zero_mul _) (mul_zero _), map_zero]
  exact one_ne_zero (calc
    (1 : R) = f ((0, 1) + (1, 0)) := by
      rw [show ((0, 1) : R × R) + (1, 0) = 1 from Prod.ext (zero_add _) (add_zero _), map_one]
    _ = f (0, 1) + f (1, 0) := map_add _ _ _
    _ = 0 := by rw [← h, hz, zero_add])

lemma no_semi : ¬ SemiringEmbeddingExists.{u} := by
  rintro ⟨F, full, faithful⟩
  let R := ULift.{u} ℤ
  let : CommRing R := inferInstanceAs (CommRing (ULift.{u} ℤ))
  let : Nontrivial R := inferInstanceAs (Nontrivial (ULift.{u} ℤ))
  let A := CommSemiRingCat.of (R × R)
  let B := CommSemiRingCat.of R
  let s : A ⟶ A := CommSemiRingCat.ofHom ((RingHom.snd R R).prod (RingHom.fst R R))
  let p : A ⟶ B := CommSemiRingCat.ofHom (RingHom.fst R R)
  obtain ⟨q, hq⟩ := fixed F s p (by rfl)
  exact no_fixed q.hom (congrArg (fun f : A ⟶ B => f.hom (1, 0)) hq)

lemma no_ring : ¬ RingEmbeddingExists.{u} := by
  rintro ⟨F, full, faithful⟩
  let R := ULift.{u} ℤ
  let : CommRing R := inferInstanceAs (CommRing (ULift.{u} ℤ))
  let : Nontrivial R := inferInstanceAs (Nontrivial (ULift.{u} ℤ))
  let A := CommRingCat.of (R × R)
  let B := CommRingCat.of R
  let s : A ⟶ A := CommRingCat.ofHom ((RingHom.snd R R).prod (RingHom.fst R R))
  let p : A ⟶ B := CommRingCat.ofHom (RingHom.fst R R)
  obtain ⟨q, hq⟩ := fixed F s p (by rfl)
  exact no_fixed q.hom (congrArg (fun f : A ⟶ B => f.hom (1, 0)) hq)

end Mo401643

theorem OMA.solution : type_of% @OMA.S_mo_401643.main := by
  exact ⟨Mo401643.no_ring, Mo401643.no_semi⟩
