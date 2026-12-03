import OMAStatements.S_mo_254858

namespace OMA.Mo254858
open OMA.S_mo_254858
open scoped Cardinal InnerProductSpace
abbrev Alphabet := {a : Ordinal.{0} // a < Cardinal.continuum.ord}
abbrev Param := Set.Ioo (1/3 : ℝ) (2/3 : ℝ)

lemma alpha_equiv_param : Nonempty (Alphabet ≃ Param) := by
  apply Cardinal.lift_mk_eq'.mp
  change Cardinal.lift.{0,1} #(Set.Iio (Cardinal.ord (𝔠 : Cardinal.{0}))) = Cardinal.lift.{1,0} (#Param)
  simp only [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.mk_Ioo_real (by norm_num : (1/3 : ℝ) < 2/3), Cardinal.lift_continuum]

lemma proj_enum {P : Type*} (h : #P ≤ 𝔠) : Nonempty (P ↪ Alphabet) := by
  apply Cardinal.lift_mk_le'.mp
  change Cardinal.lift (#P) ≤ Cardinal.lift #(Set.Iio (Cardinal.ord (𝔠 : Cardinal.{0})))
  simpa only [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.lift_continuum, Cardinal.lift_le_continuum] using h

section
variable {P : Type*} [PartialOrder P]
def Compatible (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q
lemma Compatible.symm {p q : P} (h : Compatible p q) : Compatible q p := by
  obtain ⟨r, hp, hq⟩ := h
  exact ⟨r,hq,hp⟩

def Good (C : ℕ → Alphabet → P → Prop) (f : P ↪ Alphabet) (n : ℕ) (q : P) : Prop :=
  (∀ t z, z ≤ q → ¬ C n t z) ∨
    ∃ t, C n t q ∧ ∀ v, f v = t → q ≤ v ∨ ¬ Compatible q v

lemma goodDense (C : ℕ → Alphabet → P → Prop) (f : P ↪ Alphabet)
    (hsub : ∀ n t {p q}, p ≤ q → C n t q → C n t p) (n : ℕ) (p : P) :
    ∃ q, q ≤ p ∧ Good C f n q := by
  classical
  by_cases h : ∃ t z, z ≤ p ∧ C n t z
  · obtain ⟨t, z, hz, ht⟩ := h
    by_cases ht' : ∃ v, f v = t
    · obtain ⟨v,hv⟩ := ht'
      by_cases hcomp : Compatible z v
      · obtain ⟨q,hq,hqv⟩ := hcomp
        refine ⟨q,hq.trans hz,Or.inr ⟨t,hsub _ _ hq ht,?_⟩⟩
        intro v' hv'
        rw [← f.injective (hv.trans hv'.symm)]
        exact Or.inl hqv
      · refine ⟨z,hz,Or.inr ⟨t,ht,?_⟩⟩
        intro v' hv'
        rw [← f.injective (hv.trans hv'.symm)]
        exact Or.inr hcomp
    · exact ⟨z,hz,Or.inr ⟨t,ht,fun v hv => (ht' ⟨v,hv⟩).elim⟩⟩
  · exact ⟨p,le_rfl,Or.inl fun t z hz ht => h ⟨t,z,hz,ht⟩⟩

lemma maximalKids {D : P → Prop} (hd : ∀ p, ∃ q, q ≤ p ∧ D q)
    (hcard : P ↪ Alphabet) (p : P) {g : Alphabet → P}
    (hg : ∀ t, g t ≤ p ∧ D (g t))
    (hga : Pairwise fun a b => ¬ Compatible (g a) (g b)) :
    ∃ k : Alphabet → P, (∀ a, k a ≤ p ∧ D (k a)) ∧
      (Pairwise fun a b => ¬ Compatible (k a) (k b)) ∧
      ∀ q ≤ p, ∃ a, Compatible q (k a) := by
  classical
  let A : Set (Set P) := {S | (∀ q ∈ S, q ≤ p ∧ D q) ∧ S.Pairwise (fun q r => ¬ Compatible q r)}
  have hstart : Set.range g ∈ A := by
    constructor
    · rintro _ ⟨a,rfl⟩
      exact hg a
    · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
      exact hga (ne_of_apply_ne g h)
  obtain ⟨S,hSg,hS⟩ := zorn_subset_nonempty A (fun c hc hchain _ => by
    refine ⟨⋃₀ c, ⟨?_,?_⟩,fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro q ⟨s,hs,hq⟩
      exact (hc hs).1 q hq
    · rintro q ⟨s,hs,hq⟩ r ⟨t,ht,hr⟩ hne
      rcases hchain.total hs ht with h | h
      · exact (hc ht).2 (h hq) hr hne
      · exact (hc hs).2 hq (h hr) hne) _ hstart
  have hcover : ∀ q ≤ p, ∃ r ∈ S, Compatible q r := by
    intro q hq
    by_contra! hnone
    obtain ⟨r,hrq,hrD⟩ := hd q
    have hdis : ∀ s ∈ S, ¬ Compatible r s := by
      rintro s hs ⟨w,hwr,hws⟩
      exact hnone s hs ⟨w,hwr.trans hrq,hws⟩
    have hIns : insert r S ∈ A := by
      constructor
      · intro s hs
        rcases Set.mem_insert_iff.mp hs with rfl | hs
        · exact ⟨hrq.trans hq,hrD⟩
        · exact hS.prop.1 _ hs
      · intro x hx y hy hne
        rcases Set.mem_insert_iff.mp hx with hxr | hx'
        · subst x
          rcases Set.mem_insert_iff.mp hy with hyr | hy'
          · exact (hne hyr.symm).elim
          · exact hdis y hy'
        · rcases Set.mem_insert_iff.mp hy with hyr | hy'
          · subst y
            exact fun h => hdis x hx' h.symm
          · exact hS.prop.2 hx' hy' hne
    have hrS : r ∈ S := hS.le_of_ge hIns (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact hdis r hrS ⟨r,le_rfl,le_rfl⟩
  have hgInj : Function.Injective g := by
    intro a b hab
    by_contra hn
    exact hga hn ⟨g a, le_rfl, hab ▸ le_rfl⟩
  have e0 : Alphabet ↪ S := ⟨fun t => ⟨g t,hSg ⟨t,rfl⟩⟩,fun a b h => hgInj (congrArg Subtype.val h)⟩
  obtain ⟨e⟩ := Function.Embedding.antisymm e0 ((Function.Embedding.subtype _).trans hcard)
  refine ⟨fun a => (e a).val, fun a => hS.prop.1 _ (e a).property, ?_,?_⟩
  · intro a b hab
    exact hS.prop.2 (e a).property (e b).property (fun h => hab (e.injective (Subtype.ext h)))
  · intro q hq
    obtain ⟨r,hr,hqr⟩ := hcover q hq
    obtain ⟨a,ha⟩ := e.surjective ⟨r,hr⟩
    refine ⟨a,?_⟩
    change Compatible q (e a).val
    rw [ha]
    exact hqr

def walk (k : ℕ → P → Alphabet → P) : ℕ → P → CollapseCondition → P
  | _, p, [] => p
  | n, p, a :: s => walk k (n+1) (k n p a) s

lemma walk_le (k : ℕ → P → Alphabet → P) (hk : ∀ n p a, k n p a ≤ p)
    (n : ℕ) (p : P) (s : CollapseCondition) : walk k n p s ≤ p := by
  induction s generalizing n p with
  | nil => exact le_rfl
  | cons a s ih => exact (ih _ _).trans (hk n p a)

lemma walk_iff (k : ℕ → P → Alphabet → P) (hk : ∀ n p a, k n p a ≤ p)
    (hki : ∀ n p, Pairwise (fun a b => ¬ Compatible (k n p a) (k n p b)))
    (n : ℕ) (p : P) (s t : CollapseCondition) :
    walk k n p s ≤ walk k n p t ↔ List.IsPrefix t s := by
  have hstrict (n : ℕ) (p : P) (a : Alphabet) : ¬ p ≤ k n p a := by
    intro h
    obtain ⟨equ⟩ := alpha_equiv_param
    have hn : (2/5 : ℝ) ∈ Param := by constructor <;> norm_num
    have hm : (3/5 : ℝ) ∈ Param := by constructor <;> norm_num
    have hab : (⟨2/5, hn⟩ : Param) ≠ ⟨3/5, hm⟩ := by
      intro h'
      have hh := congrArg Subtype.val h'
      norm_num at hh
    obtain ⟨b,hne⟩ : ∃ b : Alphabet, a ≠ b := by
      by_cases he : a = equ.symm ⟨2/5,hn⟩
      · exact ⟨equ.symm ⟨3/5,hm⟩,fun h' => hab (equ.symm.injective (he.symm.trans h'))⟩
      · exact ⟨_,he⟩
    exact hki n p hne ⟨k n p b, (hk n p b).trans h,le_rfl⟩
  induction s generalizing n p t with
  | nil =>
    cases t with
    | nil => simp [walk, List.IsPrefix]
    | cons b t =>
      constructor
      · intro h
        exact (hstrict n p b (h.trans (walk_le k hk (n+1) (k n p b) t))).elim
      · rintro ⟨l, hl⟩
        simp at hl
  | cons a s ih =>
    cases t with
    | nil => exact ⟨fun _ => ⟨a::s,rfl⟩, fun _ => walk_le k hk n p _⟩
    | cons b t =>
      constructor
      · intro h
        have hab : a = b := by
          by_contra hne
          exact hki n p hne ⟨walk k n p (a::s),walk_le k hk (n+1) (k n p a) s,
            h.trans (walk_le k hk (n+1) (k n p b) t)⟩
        subst b
        obtain ⟨l,hl⟩ := (ih (n+1) (k n p a) t).1 h
        exact ⟨l, by simp [hl]⟩
      · rintro ⟨l,hl⟩
        obtain ⟨hb,hh⟩ : b = a ∧ t ++ l = s := by simpa using hl
        subst b
        exact (ih (n+1) (k n p a) t).2 ⟨l, hh⟩

lemma walk_append (k : ℕ → P → Alphabet → P) (n : ℕ) (p : P) (s t : CollapseCondition) :
    walk k n p (s ++ t) = walk k (n+s.length) (walk k n p s) t := by
  induction s generalizing n p with
  | nil => simp [walk]
  | cons a s ih =>
    simp only [List.cons_append, walk, List.length_cons]
    rw [ih, show n+1+s.length = n+(s.length+1) by omega]

lemma walk_cover (k : ℕ → P → Alphabet → P)
    (hk : ∀ n p, ∀ q ≤ p, ∃ a, Compatible q (k n p a))
    (m n : ℕ) (p q : P) (hqp : q ≤ p) :
    ∃ s : CollapseCondition, s.length = m ∧ Compatible q (walk k n p s) := by
  induction m generalizing n p q with
  | zero => exact ⟨[],rfl,q,le_rfl,hqp⟩
  | succ m ih =>
    obtain ⟨a,r,hrq,hra⟩ := hk n p q hqp
    obtain ⟨s,hs,w,hwr,hws⟩ := ih (n+1) (k n p a) r hra
    exact ⟨a::s,congrArg Nat.succ hs,w,hwr.trans hrq,hws⟩

lemma treeOfCompression (top : P) (htop : ∀ p, p ≤ top) (f : P ↪ Alphabet)
    (C : ℕ → Alphabet → P → Prop)
    (hsub : ∀ n t {p q}, p ≤ q → C n t q → C n t p)
    (hun : ∀ n s t p, C n s p → C n t p → s = t)
    (hw : ∀ p, ∃ n, ∀ t, ∃ q, q ≤ p ∧ C n t q) :
    letI : LE CollapseCondition := collapseOrder
    ∃ F : CollapseCondition ↪o P, ∀ p, ∃ s, F s ≤ p := by
  classical
  have hK (n : ℕ) (p : P) : ∃ k : Alphabet → P, (∀ a, k a ≤ p ∧ Good C f n (k a)) ∧
      (Pairwise fun a b => ¬ Compatible (k a) (k b)) ∧ ∀ q ≤ p, ∃ a, Compatible q (k a) := by
    obtain ⟨m,hm⟩ := hw p
    choose q hq using hm
    choose g hg using fun t => goodDense C f hsub n (q t)
    apply maximalKids (goodDense C f hsub n) f p (g := g)
    · exact fun t => ⟨(hg t).1.trans (hq t).1, (hg t).2⟩
    · rintro s t hst ⟨r,hrs,hrt⟩
      exact hst (hun m s t r (hsub m s (hrs.trans (hg s).1) (hq s).2)
        (hsub m t (hrt.trans (hg t).1) (hq t).2))
  choose k hk using hK
  have hle : ∀ n p a, k n p a ≤ p := fun n p a => ((hk n p).1 a).1
  have hiff := walk_iff k hle (fun n p => (hk n p).2.1) 0 top
  refine ⟨⟨⟨walk k 0 top, ?_⟩, fun {s t} => hiff s t⟩, ?_⟩
  · intro s t h
    obtain ⟨l,hl⟩ := (hiff t s).1 h.ge
    obtain ⟨m,hm⟩ := (hiff s t).1 h.le
    have h₁ := congrArg List.length hl
    have h₂ := congrArg List.length hm
    simp only [List.length_append] at h₁ h₂
    have hll : l.length = 0 := by omega
    simpa [List.length_eq_zero_iff.mp hll] using hl
  · intro p
    obtain ⟨n,hn⟩ := hw p
    obtain ⟨q,hqp,hqC⟩ := hn (f p)
    obtain ⟨s,hs,r,hrq,hrs⟩ := walk_cover k (fun n p => (hk n p).2.2) n 0 top q (htop q)
    obtain ⟨a,w,hwr,hwa⟩ := (hk n (walk k 0 top s)).2.2 r hrs
    refine ⟨s ++ [a], ?_⟩
    change walk k 0 top (s ++ [a]) ≤ p
    rw [walk_append,hs,zero_add]
    change k n (walk k 0 top s) a ≤ p
    have hwC := hsub n (f p) (hwr.trans hrq) hqC
    rcases ((hk n (walk k 0 top s)).1 a).2 with hnone | ⟨b,hb,dec⟩
    · exact (hnone (f p) w hwa hwC).elim
    · have hfb := hun n (f p) b w hwC (hsub n b hwa hb)
      exact (dec p hfb).resolve_right (fun h => h ⟨w,hwa,hwr.trans (hrq.trans hqp)⟩)
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

lemma transfer {a b e c : Op H} (he : e.toLinearMap.range = c.toLinearMap.range.topologicalClosure)
    (h : a * c = b * c) : a * e = b * e := by
  ext x
  have hm : (c.toLinearMap.range : Set H) ⊆ {y | a y = b y} := by
    rintro _ ⟨z, rfl⟩
    exact DFunLike.congr_fun h z
  apply closure_minimal hm (isClosed_eq a.continuous b.continuous)
  change e x ∈ c.toLinearMap.range.topologicalClosure
  rw [← he]
  exact LinearMap.mem_range_self e.toLinearMap x

lemma range_has_nonzero {e : Op H} (h : e ≠ 0) : ∃ x ∈ e.toLinearMap.range, x ≠ (0 : H) := by
  by_contra! hn
  apply h
  ext x
  exact hn _ (LinearMap.mem_range_self e.toLinearMap x)

lemma support_ne_zero {e c : Op H} (he : e.toLinearMap.range = c.toLinearMap.range.topologicalClosure)
    (hc : c ≠ 0) : e ≠ 0 := by
  obtain ⟨x,hx,hx0⟩ := range_has_nonzero hc
  have hm : x ∈ e.toLinearMap.range := he.symm ▸ Submodule.le_topologicalClosure _ hx
  intro h
  rw [h] at hm
  exact hx0 (by simpa using hm)

lemma re_no_pos {B : Op H} {x : H} (h : 0 < (inner ℂ (B x) x).re) : ¬ B ≤ 0 := by
  intro hz
  have hp : (0 - B).IsPositive := hz
  have hneg : 0 ≤ -(inner ℂ (B x) x).re := by simpa using hp.re_inner_nonneg_left x
  linarith

lemma unit_in_submodule (U : Submodule ℂ H) {x : H} (hx : x ∈ U) (hx0 : x ≠ 0) :
    ∃ y ∈ U, ‖y‖ = 1 := by
  refine ⟨(‖x‖⁻¹ : ℝ) • x, U.smul_mem (‖x‖⁻¹ : ℝ) hx, ?_⟩
  simp [norm_smul, (norm_pos_iff.mpr hx0).ne']

lemma sampled_inj {d : ℕ → H} (hd : DenseRange d) :
    Function.Injective (fun a : Op H => fun n => a (d n)) := by
  intro a b h
  ext x
  have hsub : Set.range d ⊆ {x | a x = b x} := by
    rintro _ ⟨n,rfl⟩
    exact congrFun h n
  exact (closure_minimal hsub (isClosed_eq a.continuous b.continuous)) (hd x)

lemma norm_inner_one (x : H) (hx : ‖x‖ = 1) : (inner ℂ x x).re = 1 := by simp [hx]

lemma norm_reApprox (a b : Op H) (x : H) (hx : ‖x‖ = 1) :
    |(inner ℂ (a x) x).re - (inner ℂ (b x) x).re| ≤ ‖a x - b x‖ := by
  rw [← Complex.sub_re, ← inner_sub_left]
  exact (Complex.abs_re_le_norm _).trans (by simpa [hx] using norm_inner_le_norm (𝕜 := ℂ) (a x-b x) x)

lemma comp_unique {f a : Op H} {s t : ℝ} (hf : f ≠ 0) (hs : f*a*f=s•f) (ht : f*a*f=t•f) : s=t := by
  have hzero : (s-t) • f = 0 := by rw [sub_smul,← hs,← ht,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hf)

variable [CompleteSpace H]
noncomputable abbrev Cut (δ : ℝ) (B : Op H) := cfc (fun s : ℝ => max (s - δ) 0) B

lemma fixed_iff {e : Op H} (he : IsStarProjection e) (x : H) :
    e x = x ↔ x ∈ e.toLinearMap.range := by
  constructor
  · intro h
    exact ⟨x, h⟩
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun he.isIdempotentElem.eq y

lemma mul_eq_of_range_le {e f : Op H} (he : IsStarProjection e)
    (h : f.toLinearMap.range ≤ e.toLinearMap.range) : e * f = f := by
  ext x
  exact (fixed_iff he _).2 (h (LinearMap.mem_range_self f.toLinearMap x))

lemma range_le_of_mul_eq {e f : Op H} (he : IsStarProjection e)
    (h : e * f = f) : f.toLinearMap.range ≤ e.toLinearMap.range := by
  rintro _ ⟨x, rfl⟩
  exact (fixed_iff he _).1 (DFunLike.congr_fun h x)

lemma mul_right_of_left {e f : Op H} (he : IsStarProjection e) (hf : IsStarProjection f) (h : e*f=f) : f*e=f := by
  simpa only [star_mul,he.isSelfAdjoint.star_eq,hf.isSelfAdjoint.star_eq] using congrArg star h

lemma range_unique {e f : Op H} (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : e.toLinearMap.range = f.toLinearMap.range) : e = f := by
  have hfe : f * e = e := mul_eq_of_range_le hf h.le
  exact hfe.symm.trans (mul_right_of_left he hf (mul_eq_of_range_le he h.ge))

abbrev projectionPartial (R : VonNeumannAlgebra H) : PartialOrder (NonzeroProjection R) where
  le := (projectionOrder R).le
  lt p q := (projectionOrder R).le p q ∧ ¬ (projectionOrder R).le q p
  le_refl p := show p.val.toLinearMap.range ≤ p.val.toLinearMap.range from le_rfl
  le_trans a b c hab hbc := show a.val.toLinearMap.range ≤ c.val.toLinearMap.range from
    le_trans (show _ ≤ b.val.toLinearMap.range from hab) (show _ ≤ _ from hbc)
  le_antisymm p q hp hq := Subtype.ext (range_unique p.property.2.1 q.property.2.1 (le_antisymm hp hq))

def projOne [Nontrivial H] (R : VonNeumannAlgebra H) : NonzeroProjection R :=
  ⟨1, R.toStarSubalgebra.one_mem, IsStarProjection.one _, one_ne_zero⟩

lemma proj_of_invt (R : VonNeumannAlgebra H) (U : Submodule ℂ H)
    (hU : IsClosed (U : Set H))
    (hI : ∀ a ∈ R.commutant, ∀ x ∈ U, a x ∈ U) :
    ∃ e : Op H, e ∈ R ∧ IsStarProjection e ∧ e.toLinearMap.range = U := by
  let : CompleteSpace U := hU.completeSpace_coe
  let e := U.starProjection
  have he : IsStarProjection e := ⟨U.isIdempotentElem_starProjection, isSelfAdjoint_starProjection U⟩
  refine ⟨e, ?_, he, U.range_starProjection⟩
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff he R).2
  intro a ha
  rw [U.range_starProjection, Module.End.mem_invtSubmodule]
  exact hI a ha

lemma support_exists (R : VonNeumannAlgebra H) {a : Op H} (ha : a ∈ R) :
    ∃ e : Op H, e ∈ R ∧ IsStarProjection e ∧ e.toLinearMap.range = a.toLinearMap.range.topologicalClosure := by
  apply proj_of_invt R _ (Submodule.isClosed_topologicalClosure _)
  intro y hy
  have hc := (VonNeumannAlgebra.mem_commutant_iff.mp hy) a ha
  have hm : Set.MapsTo y (a.toLinearMap.range : Set H) a.toLinearMap.range := by
    rintro _ ⟨z,rfl⟩
    exact ⟨y z, DFunLike.congr_fun hc z⟩
  exact hm.closure y.continuous

lemma isClosed_alg (R : VonNeumannAlgebra H) : IsClosed (R.toStarSubalgebra : Set (Op H)) := by
  change IsClosed (R : Set (Op H))
  rw [← R.commutant_commutant]
  have h : (R.commutant.commutant : Set (Op H)) =
      ⋂ y : R.commutant, {a : Op H | y.val * a = a * y.val} := by
    ext a
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    rw [VonNeumannAlgebra.mem_commutant_iff]
    exact ⟨fun h y => h y.val y.property, fun h y hy => h ⟨y, hy⟩⟩
  rw [h]
  exact isClosed_iInter fun y => isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

lemma cfc_mem_aux (R : VonNeumannAlgebra H) {a : Op H} (ha : a ∈ R) (hs : IsSelfAdjoint a)
    {f : ℝ → ℝ} (hf : Continuous f) : cfc f a ∈ R := by
  let : IsClosed (R.toStarSubalgebra : Set (Op H)) := isClosed_alg R
  let b : R.toStarSubalgebra := ⟨a, ha⟩
  have hb : IsSelfAdjoint b := Subtype.ext hs.star_eq
  have h := R.toStarSubalgebra.subtype.map_cfc f b hf.continuousOn continuous_subtype_val hb hs
  exact h ▸ (cfc f b).property

lemma factor_link (R : VonNeumannAlgebra H)
    (hc : Algebra.IsCentral ℂ ↥R.toSubalgebra)
    {e f : Op H} (he : e ∈ R) (he' : IsStarProjection e) (he0 : e ≠ 0)
    (hf0 : f ≠ 0) : ∃ a ∈ R, f * a * e ≠ 0 := by
  classical
  by_contra! hf
  let S : Set H := {y | ∃ a ∈ R, ∃ x : H, y = (a * e) x}
  let U : Submodule ℂ H := (Submodule.span ℂ S).topologicalClosure
  have hs : ∀ a : Op H, (a ∈ R ∨ a ∈ R.commutant) → Set.MapsTo a S S := by
    intro a ha y hy
    rcases hy with ⟨b, hb, x, rfl⟩
    rcases ha with ha | ha
    · exact ⟨a * b, R.toStarSubalgebra.mul_mem ha hb, x, by simp [mul_assoc]⟩
    · have h := (VonNeumannAlgebra.mem_commutant_iff.mp ha) (b * e) (R.toStarSubalgebra.mul_mem hb he)
      exact ⟨b, hb, a x, (DFunLike.congr_fun h x).symm⟩
  have hU : ∀ a : Op H, (a ∈ R ∨ a ∈ R.commutant) → ∀ x ∈ U, a x ∈ U := by
    intro a ha
    have hm : Set.MapsTo a (Submodule.span ℂ S : Set H) (Submodule.span ℂ S) := by
      intro x hx
      have hle : Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap a.toLinearMap :=
        Submodule.span_le.mpr fun y hy => Submodule.subset_span (hs a ha hy)
      exact hle hx
    exact hm.closure a.continuous
  obtain ⟨z, hz, hz', hzr⟩ := proj_of_invt R U (Submodule.isClosed_topologicalClosure _)
    (fun a ha => hU a (Or.inr ha))
  have hzC : z ∈ R.commutant := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff hz' R.commutant).2
    rw [R.commutant_commutant, hzr]
    intro a ha
    rw [Module.End.mem_invtSubmodule]
    exact hU a (Or.inl ha)
  let zR : R.toSubalgebra := ⟨z, hz⟩
  have hzcent : zR ∈ Subalgebra.center ℂ ↥R.toSubalgebra := by
    rw [Subalgebra.mem_center_iff]
    intro a
    exact Subtype.ext ((VonNeumannAlgebra.mem_commutant_iff.mp hzC) a.val a.property)
  obtain ⟨c, hc'⟩ := hc.out hzcent
  have hcz : c • (1 : Op H) = z := congrArg Subtype.val hc'
  obtain ⟨x, hx, hx0⟩ := range_has_nonzero he0
  have hxU : x ∈ U := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨1, R.toStarSubalgebra.one_mem, x, by simpa using ((fixed_iff he' x).2 hx).symm⟩
  have hcx : c • x = x := by
    simpa using (DFunLike.congr_fun hcz x).trans ((fixed_iff hz' x).2 (hzr.symm ▸ hxU))
  have hc1 : c = 1 := by
    have hsub : (c - 1) • x = 0 := by rw [sub_smul, one_smul, hcx, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx0)
  have hUker : U ≤ f.toLinearMap.ker := by
    apply Submodule.topologicalClosure_minimal _ _ f.isClosed_ker
    apply Submodule.span_le.mpr
    rintro y ⟨b, hb, x, rfl⟩
    exact DFunLike.congr_fun (hf b hb) x
  apply hf0
  ext y
  apply hUker
  rw [← hzr, ← hcz, hc1, one_smul]
  exact ⟨y,rfl⟩

lemma commute_support {v e c : Op H} (hv : IsSelfAdjoint v) (he : IsStarProjection e)
    (her : e.toLinearMap.range = c.toLinearMap.range.topologicalClosure) (h : Commute v c) :
    Commute v e := by
  have hex : e * c = c := mul_eq_of_range_le he (her ▸ Submodule.le_topologicalClosure _)
  have hv' : (e * v) * c = v * c := by rw [mul_assoc, h.eq, ← mul_assoc, hex]
  have hv'' := transfer her hv'
  have hv''' : e * (v * e) = v * e := by simpa only [mul_assoc] using hv''
  have hvstar : e * (v * e) = e * v := by
    simpa only [star_mul, he.isSelfAdjoint.star_eq, hv.star_eq, mul_assoc] using congrArg star hv'''
  exact hv'''.symm.trans hvstar

lemma zero_support {e c d : Op H} (hc : IsSelfAdjoint c)
    (he : IsStarProjection e) (her : e.toLinearMap.range = d.toLinearMap.range.topologicalClosure)
    (h : c * d = 0) : e * c = 0 := by
  have h' : c * e = 0 := by simpa only [zero_mul] using transfer her (show c*d = 0*d by simpa using h)
  simpa only [star_mul, star_zero, hc.star_eq, he.isSelfAdjoint.star_eq] using congrArg star h'

lemma cfc_mul_aux {B : Op H} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cfc f B * cfc g B = cfc (f * g) B := (cfc_mul f g B hf.continuousOn hg.continuousOn).symm

lemma comm_cfc (B : Op H) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Commute (cfc f B) (cfc g B) := by
  show cfc f B * cfc g B = cfc g B * cfc f B
  rw [cfc_mul_aux hf hg, cfc_mul_aux hg hf, mul_comm]

lemma cutoff_positive {B : Op H} (hB : IsSelfAdjoint B) (h : ¬ B ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ Cut δ B ≠ 0 := by
  have hs : ∃ s ∈ spectrum ℝ B, 0 < s := by
    by_contra! hs
    apply h
    exact (cfc_id ℝ B hB) ▸ (cfc_nonpos_iff id B continuous_id.continuousOn hB).2 hs
  obtain ⟨s, hs, hs0⟩ := hs
  refine ⟨s / 2, by positivity, ?_⟩
  intro he
  have heq : Cut (s/2) B = cfc (fun _ : ℝ => 0) B := by simpa using he
  have hbound := eqOn_of_cfc_eq_cfc heq (by fun_prop) continuous_const.continuousOn hB hs
  change max (s - s / 2) 0 = 0 at hbound
  linarith [le_max_left (s - s / 2) 0]

lemma cutoff_factors {B : Op H} (hB : IsSelfAdjoint B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Op H, Cut δ B = B * C := by
  let g : ℝ → ℝ := fun s => max (s - δ) 0 / max s δ
  have hden (s : ℝ) : 0 < max s δ := hδ.trans_le (le_max_right _ _)
  have hg : Continuous g := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun s => (hden s).ne'
  refine ⟨cfc g B, ?_⟩
  calc
    Cut δ B = cfc (id * g) B := by
      apply cfc_congr
      intro s _
      change max (s - δ) 0 = s * (max (s - δ) 0 / max s δ)
      rcases le_total s δ with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), zero_div, mul_zero]
      · rw [max_eq_left h]
        field_simp [(hδ.trans_le h).ne']
    _ = B * cfc g B := by rw [← cfc_mul_aux continuous_id hg, cfc_id ℝ B hB]

lemma cfc_reweight {B : Op H} (hB : IsSelfAdjoint B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ cfc g B * B * cfc g B * Cut δ B = Cut δ B := by
  let f : ℝ → ℝ := fun s => max (s - δ) 0
  let g : ℝ → ℝ := fun s => (Real.sqrt (max s δ))⁻¹
  have hg : Continuous g := by
    apply Continuous.inv₀ (by fun_prop)
    intro s
    exact (Real.sqrt_pos.2 (hδ.trans_le (le_max_right _ _))).ne'
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨g, hg, ?_⟩
  change cfc g B * B * cfc g B * cfc f B = cfc f B
  nth_rw 2 [← cfc_id ℝ B hB]
  rw [cfc_mul_aux hg continuous_id, cfc_mul_aux (hg.mul continuous_id) hg,
    cfc_mul_aux ((hg.mul continuous_id).mul hg) hf]
  apply cfc_congr
  intro s _
  change ((Real.sqrt (max s δ))⁻¹ * s * (Real.sqrt (max s δ))⁻¹) * max (s - δ) 0 = max (s - δ) 0
  rcases le_total s δ with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
  · rw [max_eq_left h]
    have hs0 := hδ.trans_le h
    have hsq := Real.sq_sqrt hs0.le
    field_simp [(Real.sqrt_pos.2 hs0).ne']
    rw [hsq]

lemma cfc_cross {B : Op H} (hB : IsSelfAdjoint B) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    Cut δ B * Cut ε (-B) = 0 := by
  change cfc (fun s : ℝ => max (s - δ) 0) B * cfc (fun s : ℝ => max (s - ε) 0) (-B) = 0
  rw [← cfc_comp_neg _ B (by fun_prop) hB, cfc_mul_aux (by fun_prop) (by fun_prop), ← cfc_const_zero ℝ B]
  apply cfc_congr
  intro s _
  change max (s - δ) 0 * max (-s - ε) 0 = 0
  rcases le_total s 0 with h | h
  · rw [max_eq_right (by linarith : s - δ ≤ 0), zero_mul]
  · rw [max_eq_right (by linarith : -s - ε ≤ 0), mul_zero]

lemma real_sqrt_cfc {T : Op H} : ∃ f : ℝ → ℝ, Continuous f ∧
    IsSelfAdjoint (cfc f (star T * T)) ∧ cfc f (star T * T) * cfc f (star T * T) = star T * T := by
  have hpos : (0 : Op H) ≤ star T * T := star_mul_self_nonneg _
  have hs : IsSelfAdjoint (star T * T) := by show star (star T*T) = _; simp
  refine ⟨Real.sqrt, Real.continuous_sqrt, cfc_predicate _ _, ?_⟩
  rw [cfc_mul_aux Real.continuous_sqrt Real.continuous_sqrt]
  conv_rhs => rw [← cfc_id ℝ _ hs]
  apply cfc_congr
  intro s hs'
  have hnon : 0 ≤ s := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (a := star T * T) hs).1 hpos s hs'
  exact Real.mul_self_sqrt hnon

lemma cutoffSide (R : VonNeumannAlgebra H) {p B : Op H} (hBR : B ∈ R)
    (hB : IsSelfAdjoint B) (hpB : p * B = B) {δ : ℝ} (hδ : 0 < δ) (hn : Cut δ B ≠ 0) :
    ∃ e X : Op H, e ∈ R ∧ IsStarProjection e ∧ e ≠ 0 ∧
      e.toLinearMap.range = (Cut δ B).toLinearMap.range.topologicalClosure ∧
      p * e = e ∧ Commute B e ∧ X ∈ R ∧ e * X = X ∧ star X * B * X = e := by
  let f : ℝ → ℝ := fun s => max (s - δ) 0
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨e,heR,he,her⟩ := support_exists R (cfc_mem_aux R hBR hB hf)
  have hc : Commute B e := by
    apply commute_support hB he her
    have hh := comm_cfc B continuous_id hf
    rw [cfc_id ℝ B hB] at hh
    exact hh
  obtain ⟨v,hv⟩ := cutoff_factors hB hδ
  have hp : p * e = e := by
    have hh : p * Cut δ B = 1 * Cut δ B := by rw [one_mul, hv, ← mul_assoc, hpB]
    exact (transfer her hh).trans (one_mul e)
  obtain ⟨g,hg,hgb⟩ := cfc_reweight hB hδ
  let D := cfc g B
  have hD : IsSelfAdjoint D := cfc_predicate _ _
  have hcomm := commute_support hD he her (comm_cfc B hg hf)
  refine ⟨e,D*e,heR,he,support_ne_zero her hn,her,hp,hc,
    R.toStarSubalgebra.mul_mem (cfc_mem_aux R hBR hB hg) heR,?_,?_⟩
  · rw [← mul_assoc, ← hcomm.eq, mul_assoc, he.isIdempotentElem.eq]
  · have hh : (D*B*D)*e = e := (transfer her (b := 1) (by simpa only [one_mul] using hgb)).trans (one_mul e)
    calc
      _ = e * ((D*B*D)*e) := by simp only [star_mul, he.isSelfAdjoint.star_eq, hD.star_eq, mul_assoc]
      _ = e := by rw [hh, he.isIdempotentElem.eq]

lemma sqrt_has_support {T A e : Op H} (hA : IsSelfAdjoint A) (hAA : A*A = star T*T)
    (he : IsStarProjection e) (hTe : T*e = T) : e*A = A := by
  have hz : star (A*(1-e)) * (A*(1-e)) = 0 := by
    calc
      _ = (1-e) * ((A*A) * (1-e)) := by
        simp only [star_mul, star_sub, star_one, he.isSelfAdjoint.star_eq, hA.star_eq, mul_assoc]
      _ = 0 := by rw [hAA, mul_assoc (star T), mul_sub, mul_one, hTe, sub_self, mul_zero, mul_zero]
  have hAz : A*(1-e) = 0 := ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp hz
  rw [mul_sub, mul_one, sub_eq_zero] at hAz
  simpa only [star_mul, hA.star_eq, he.isSelfAdjoint.star_eq] using (congrArg star hAz).symm

lemma combine_sides {B e f X Y T A : Op H}
    (hB : IsSelfAdjoint B) (he : IsStarProjection e) (hef : e*f = 0)
    (heX : e*X = X) (hfY : f*Y = Y) (hBf : Commute B f)
    (hX : star X * B * X = e) (hY : star Y * B * Y = -f)
    (hfT : f*T = T) (hT : T ≠ 0) (heA : e*A = A) (hA : IsSelfAdjoint A) (hAA : A*A = star T*T) :
    X*A + Y*T ≠ 0 ∧ star (X*A + Y*T) * B * (X*A + Y*T) = 0 := by
  have hstarXe : star X * e = star X := by
    simpa only [star_mul, he.isSelfAdjoint.star_eq] using congrArg star heX
  have hxy : star X * B * Y = 0 := by
    have hmid : e * (B * Y) = 0 := by
      calc
        _ = e * (B * (f * Y)) := by rw [hfY]
        _ = (e * f) * (B * Y) := by rw [← mul_assoc B, hBf.eq, mul_assoc, ← mul_assoc e]
        _ = 0 := by rw [hef, zero_mul]
    rw [← hstarXe, mul_assoc, mul_assoc, hmid, mul_zero]
  have hyx : star Y * B * X = 0 := by
    simpa only [star_mul, star_star, hB.star_eq, star_zero, mul_assoc] using congrArg star hxy
  have hYa : star (Y*T) * B * (Y*T) = -(star T*T) := by
    calc
      _ = star T * ((star Y * B * Y) * T) := by simp only [star_mul, mul_assoc]
      _ = _ := by rw [hY, neg_mul, hfT, mul_neg]
  have hXa : star (X*A) * B * (X*A) = star T*T := by
    calc
      _ = A * ((star X * B * X) * A) := by simp only [star_mul, hA.star_eq, mul_assoc]
      _ = _ := by rw [hX, heA, hAA]
  constructor
  · intro hzero
    have eY : e * Y = 0 := by rw [← hfY, ← mul_assoc, hef, zero_mul]
    have heapp := congrArg (fun z : Op H => e*z) hzero
    change e * (X*A + Y*T) = e*0 at heapp
    rw [mul_add, ← mul_assoc, heX, ← mul_assoc, eY, zero_mul, add_zero, mul_zero] at heapp
    rw [heapp, star_zero, zero_mul, zero_mul] at hXa
    exact hT (ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp hXa.symm)
  · simp only [star_add, add_mul, mul_add]
    rw [hXa, hYa]
    have hxz : star (X*A) * B * (Y*T) = 0 := by
      calc
        _ = star A * ((star X * B * Y) * T) := by simp only [star_mul,mul_assoc]
        _ = 0 := by rw [hxy, zero_mul, mul_zero]
    have hyz : star (Y*T) * B * (X*A) = 0 := by
      calc
        _ = star T * ((star Y * B * X) * A) := by simp only [star_mul,mul_assoc]
        _ = 0 := by rw [hyx, zero_mul, mul_zero]
    rw [hxz, hyz, add_zero, zero_add, add_neg_cancel]

set_option maxHeartbeats 800000 in
lemma isotropic (R : VonNeumannAlgebra H) (hc : Algebra.IsCentral ℂ ↥R.toSubalgebra)
    {p B : Op H} (hBR : B ∈ R) (hB : IsSelfAdjoint B) (hpB : p * B = B)
    (hpos : ¬ B ≤ 0) (hneg : ¬ -B ≤ 0) :
    ∃ q : NonzeroProjection R, p * q.val = q.val ∧ q.val * B * q.val = 0 := by
  obtain ⟨δ,hδ,hδn⟩ := cutoff_positive hB hpos
  obtain ⟨ε,hε,hεn⟩ := cutoff_positive hB.neg hneg
  obtain ⟨e,X,heR,he,he0,her,hpe,_,hXR,heX,hX⟩ := cutoffSide R hBR hB hpB hδ hδn
  have hpn : p * (-B) = -B := by rw [mul_neg,hpB]
  obtain ⟨f,Y,hfR,hf,hf0,hfr,hpf,hfB,hYR,hfY,hY⟩ := cutoffSide R (R.toStarSubalgebra.neg_mem hBR) hB.neg hpn hε hεn
  have hfB' : Commute B f := by
    have hh := hfB.eq
    rw [neg_mul,mul_neg,neg_inj] at hh
    exact hh
  have hY' : star Y * B * Y = -f := by
    rw [mul_neg,neg_mul,neg_eq_iff_eq_neg] at hY
    exact hY
  have hef : e*f = 0 := by
    have h := zero_support (cfc_predicate _ _) hf hfr (cfc_cross hB hδ hε)
    have h' : f*e = 0 := by
      simpa only [zero_mul] using transfer her (b := 0) (by simpa only [zero_mul] using h)
    simpa only [star_mul, he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq, star_zero] using congrArg star h'
  obtain ⟨z,hzR,hz⟩ := factor_link R hc heR he he0 hf0
  let T := f*z*e
  have hTR : T ∈ R := R.toStarSubalgebra.mul_mem (R.toStarSubalgebra.mul_mem hfR hzR) heR
  have hTe : T*e=T := by simp only [T,mul_assoc,he.isIdempotentElem.eq]
  have hfT : f*T=T := by simp only [T, ← mul_assoc, hf.isIdempotentElem.eq]
  obtain ⟨g,hg,hA,hAA⟩ := real_sqrt_cfc (T := T)
  let A := cfc g (star T*T)
  have hAst : IsSelfAdjoint (star T * T) := by show star (star T*T) = _; simp
  have hAR : A ∈ R := cfc_mem_aux R (R.toStarSubalgebra.mul_mem (R.toStarSubalgebra.star_mem' hTR) hTR) hAst hg
  have ⟨hW0,hBW⟩ := combine_sides hB he hef heX hfY hfB' hX hY' hfT hz
    (sqrt_has_support hA hAA he hTe) hA hAA
  let W := X*A + Y*T
  have hWR : W ∈ R := R.toStarSubalgebra.add_mem (R.toStarSubalgebra.mul_mem hXR hAR)
    (R.toStarSubalgebra.mul_mem hYR hTR)
  obtain ⟨q,hqR,hq,hqr⟩ := support_exists R hWR
  refine ⟨⟨q,hqR,hq,support_ne_zero hqr hW0⟩,?_,?_⟩
  · have hpX : p*X = X := by rw [← heX, ← mul_assoc, hpe]
    have hpY : p*Y = Y := by rw [← hfY, ← mul_assoc, hpf]
    have hw : p*W = W := by simp only [W,mul_add, ← mul_assoc, hpX,hpY]
    exact (transfer hqr (b := 1) (by simpa only [one_mul] using hw)).trans (one_mul q)
  · have hqBW : star W * B * q = 0 := by
      simpa only [zero_mul] using transfer hqr (b := 0) (by simpa only [zero_mul] using hBW)
    have hqB : q * B * W = 0 := by
      simpa only [star_mul,star_star,hB.star_eq,hq.isSelfAdjoint.star_eq,star_zero,mul_assoc] using congrArg star hqBW
    simpa only [zero_mul] using transfer hqr (b := 0) (by simpa only [zero_mul] using hqB)

lemma proj_contr {e : Op H} (he : IsStarProjection e) (x : H) : ‖e x‖ ≤ ‖x‖ := by
  exact (e.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right (IsStarProjection.norm_le e he) (norm_nonneg x))

lemma card_double_real : #(ℕ → ℕ → ℝ) = 𝔠 := by
  simp only [Cardinal.mk_arrow, Cardinal.mk_real, Cardinal.mk_nat, Cardinal.lift_id]
  rw [← Cardinal.power_mul]
  simp

lemma proj_card {d : ℕ → H} (hd : DenseRange d) (R : VonNeumannAlgebra H) :
    #(NonzeroProjection R) ≤ 𝔠 := by
  let f : NonzeroProjection R → ℕ → ℕ → ℝ := fun a n m => dist (a.val (d n)) (d m)
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply sampled_inj hd
    funext n
    have haux : Set.range d ⊆ {x | dist (a.val (d n)) x = dist (b.val (d n)) x} := by
      rintro _ ⟨m,rfl⟩
      exact congrFun (congrFun he n) m
    have heq := (closure_minimal haux (isClosed_eq (continuous_const.dist continuous_id)
      (continuous_const.dist continuous_id))) (hd (b.val (d n)))
    change dist (a.val (d n)) (b.val (d n)) = dist (b.val (d n)) (b.val (d n)) at heq
    simpa using heq
  have h := Cardinal.lift_mk_le'.mpr (show Nonempty (NonzeroProjection R ↪ (ℕ → ℕ → ℝ)) from ⟨⟨f,hf⟩⟩)
  rw [card_double_real, Cardinal.lift_continuum] at h
  exact Cardinal.lift_le_continuum.mp h

lemma proj_dense [Nontrivial H] [TopologicalSpace.SeparableSpace H]
    (R : VonNeumannAlgebra H) {d : ℕ → H} (hd : DenseRange d) :
    ∃ a : ℕ → NonzeroProjection R, ∀ (b : NonzeroProjection R) (x y : H) (ε : ℝ), 0 < ε →
      ∃ n, ‖(a n).val x - b.val x‖ < ε ∧ ‖(a n).val y - b.val y‖ < ε := by
  classical
  let f : NonzeroProjection R → (ℕ → H) := fun b n => b.val (d n)
  let E := Set.range f
  let : Nonempty E := ⟨⟨f (projOne R),⟨projOne R,rfl⟩⟩⟩
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq E
  have hv' : Dense (Set.range v) := hv
  let a : ℕ → NonzeroProjection R := fun n => (v n).property.choose
  have ha (n : ℕ) : f (a n) = (v n).val := (v n).property.choose_spec
  refine ⟨a,?_⟩
  intro b x y ε hε
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.1 hd x (ε/3) (by positivity)
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.1 hd y (ε/3) (by positivity)
  let O : Set E := {w | dist (w.val i) (b.val (d i)) < ε/3 ∧ dist (w.val j) (b.val (d j)) < ε/3}
  have hcont (k : ℕ) : Continuous (fun w : E => w.val k) := (continuous_apply k).comp continuous_subtype_val
  have hO : IsOpen O := (isOpen_lt ((hcont i).dist continuous_const) continuous_const).inter
    (isOpen_lt ((hcont j).dist continuous_const) continuous_const)
  have hne : (O ∩ Set.range v).Nonempty := hv'.inter_open_nonempty _ hO
    ⟨⟨f b,⟨b,rfl⟩⟩,by simpa [O,f] using (show 0 < ε/3 by positivity)⟩
  obtain ⟨_,hvn,⟨n,rfl⟩⟩ := hne
  refine ⟨n,?_⟩
  have aux (z : H) (k : ℕ) (hk : dist z (d k) < ε/3)
      (hvk : dist ((v n).val k) (b.val (d k)) < ε/3) : ‖(a n).val z - b.val z‖ < ε := by
    rw [← dist_eq_norm]
    have h1 := proj_contr (a n).property.2.1 (z - d k)
    have h2 := proj_contr b.property.2.1 (d k - z)
    rw [map_sub, ← dist_eq_norm, ← dist_eq_norm] at h1 h2
    rw [dist_comm (d k) z] at h2
    have h3 : dist ((a n).val (d k)) (b.val (d k)) < ε/3 := by
      change dist (f (a n) k) (b.val (d k)) < ε/3
      rw [ha n]
      exact hvk
    linarith [dist_triangle ((a n).val z) ((a n).val (d k)) (b.val z),
      dist_triangle ((a n).val (d k)) (b.val (d k)) (b.val z)]
  exact ⟨aux x i hi hvn.1, aux y j hj hvn.2⟩

lemma comp_inherit {e f a : Op H} (he : IsStarProjection e) (hf : IsStarProjection f)
    (hle : f.toLinearMap.range ≤ e.toLinearMap.range) {t : ℝ} (h : e*a*e = t • e) : f*a*f = t • f := by
  have hef := mul_eq_of_range_le he hle
  have hfe := mul_right_of_left he hf hef
  calc
    _ = f * (e*a*e) * f := by simp only [← mul_assoc,hfe]; rw [mul_assoc (f*a),hef]
    _ = _ := by rw [h,mul_smul_comm,hfe,smul_mul_assoc,hf.isIdempotentElem.eq]

lemma lower_unit_witness (R : VonNeumannAlgebra H) (hm : ¬ IsTypeI R) (p : NonzeroProjection R) :
    ∃ (b : NonzeroProjection R) (x y : H), p.val x = x ∧ p.val y = y ∧
      b.val x = x ∧ b.val y = 0 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 := by
  classical
  have hex : ∃ b : NonzeroProjection R, b.val.toLinearMap.range ≤ p.val.toLinearMap.range ∧ b ≠ p := by
    by_contra! hn
    apply hm
    exact ⟨p,hn⟩
  obtain ⟨b,hbp,hne⟩ := hex
  have hpb := mul_eq_of_range_le p.property.2.1 hbp
  have hbp' := mul_right_of_left p.property.2.1 b.property.2.1 hpb
  let z := p.val - b.val
  have hz0 : z ≠ 0 := fun h => hne (Subtype.ext (sub_eq_zero.mp h).symm)
  obtain ⟨x,hx,hx0⟩ := range_has_nonzero b.property.2.2
  obtain ⟨y,hy,hy0⟩ := range_has_nonzero hz0
  obtain ⟨x,hx,hxn⟩ := unit_in_submodule _ hx hx0
  obtain ⟨y,hy,hyn⟩ := unit_in_submodule _ hy hy0
  have hpz : p.val*z=z := by simp [z,mul_sub,hpb,p.property.2.1.isIdempotentElem.eq]
  have hbz : b.val*z=0 := by simp [z,mul_sub,hbp',b.property.2.1.isIdempotentElem.eq]
  refine ⟨b,x,y,(fixed_iff p.property.2.1 _).2 (hbp hx),?_,(fixed_iff b.property.2.1 _).2 hx,?_,hxn,hyn⟩
  · obtain ⟨w,rfl⟩ := hy
    exact DFunLike.congr_fun hpz w
  · obtain ⟨w,rfl⟩ := hy
    exact DFunLike.congr_fun hbz w

lemma wide_compression (R : VonNeumannAlgebra H) (hc : Algebra.IsCentral ℂ ↥R.toSubalgebra)
    (p : NonzeroProjection R) {a : Op H} (haR : a ∈ R) (ha : IsSelfAdjoint a) {x y : H}
    (hpx : p.val x = x) (hpy : p.val y = y) (hxn : ‖x‖ = 1) (hyn : ‖y‖ = 1)
    {t : ℝ} (hyt : (inner ℂ (a y) y).re < t) (htx : t < (inner ℂ (a x) x).re) :
    ∃ q : NonzeroProjection R, p.val*q.val=q.val ∧ q.val*a*q.val=t•q.val := by
  let e := p.val
  let B := e*a*e - t • e
  have he : IsStarProjection e := p.property.2.1
  have her : e ∈ R := p.property.1
  have hes := he.isSelfAdjoint.star_eq
  have hbR : B ∈ R := R.toStarSubalgebra.sub_mem
    (R.toStarSubalgebra.mul_mem (R.toStarSubalgebra.mul_mem her haR) her) (by
      change (t : ℂ) • e ∈ R.toStarSubalgebra
      rw [Algebra.smul_def]
      exact R.toStarSubalgebra.mul_mem (R.toStarSubalgebra.algebraMap_mem _) her)
  have hB : IsSelfAdjoint B := by
    change star (e*a*e - t • e) = e*a*e - t • e
    simp only [star_sub,star_mul,hes,ha.star_eq,star_smul,star_trivial,mul_assoc]
  have heB : e * B = B := by
    simp only [B,mul_sub,mul_smul_comm, ← mul_assoc,he.isIdempotentElem.eq]
  have hdiag (z : H) (hz : e z = z) (hzn : ‖z‖ = 1) :
      (inner ℂ (B z) z).re = (inner ℂ (a z) z).re - t := by
    have hs' : ContinuousLinearMap.adjoint e = e := hes
    have hsym : inner ℂ (e (a z)) z = inner ℂ (a z) (e z) := by
      simpa only [hs'] using ContinuousLinearMap.adjoint_inner_left e z (a z)
    have htz : (inner ℂ (t • z) z).re = t := by
      rw [inner_smul_left_eq_star_smul]
      change (star t • inner ℂ z z).re = t
      rw [star_trivial, Complex.smul_re, norm_inner_one z hzn]
      exact mul_one t
    change (inner ℂ (e (a (e z)) - t • e z) z).re = _
    rw [hz,inner_sub_left,hsym,hz,Complex.sub_re,htz]
  have hpos : ¬ B ≤ 0 := re_no_pos (by rw [hdiag x hpx hxn]; linarith)
  have hneg : ¬ -B ≤ 0 := by
    apply re_no_pos (x := y)
    simp only [neg_apply,inner_neg_left,Complex.neg_re,hdiag y hpy hyn]
    linarith
  obtain ⟨q,heq,hq⟩ := isotropic R hc hbR hB heB hpos hneg
  refine ⟨q,heq,?_⟩
  have hqe := mul_right_of_left he q.property.2.1 heq
  have hqq := q.property.2.1.isIdempotentElem.eq
  change q.val * (e*a*e - t • e) * q.val = 0 at hq
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hqe,hqq, ← mul_assoc, ← mul_assoc, hqe,
    mul_assoc (q.val*a), heq, sub_eq_zero] at hq
  exact hq
end
end OMA.Mo254858

open OMA.S_mo_254858 OMA.Mo254858
open scoped InnerProductSpace
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_254858.main := by
  intro H _ _ _ _ _ R hc hn
  classical
  let : PartialOrder (NonzeroProjection R) := projectionPartial R
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq H
  obtain ⟨a,ha⟩ := proj_dense R hd
  obtain ⟨f⟩ := proj_enum (proj_card hd R)
  obtain ⟨equ⟩ := alpha_equiv_param
  let C : ℕ → Alphabet → NonzeroProjection R → Prop :=
    fun n t q => q.val * (a n).val * q.val = (equ t).val • q.val
  refine treeOfCompression (projOne R) ?_ f C ?_ ?_ ?_
  · intro p
    change p.val.toLinearMap.range ≤ (1 : Op H).toLinearMap.range
    intro x _
    exact ⟨x,rfl⟩
  · intro n t p q hpq hq
    exact comp_inherit q.property.2.1 p.property.2.1 hpq hq
  · intro n s t p hs ht
    exact equ.injective (Subtype.ext (comp_unique p.property.2.2 hs ht))
  · intro p
    obtain ⟨b,x,y,hpx,hpy,hbx,hby,hxn,hyn⟩ := lower_unit_witness R hn p
    obtain ⟨n,hx,hy⟩ := ha b x y (1/3) (by norm_num)
    refine ⟨n,fun t => ?_⟩
    have hAx := (norm_reApprox (a n).val b.val x hxn).trans_lt hx
    have hAy := (norm_reApprox (a n).val b.val y hyn).trans_lt hy
    rw [hbx,norm_inner_one x hxn] at hAx
    simp only [hby, inner_zero_left, Complex.zero_re, sub_zero] at hAy
    have ht := (equ t).property
    change 1/3 < (equ t).val ∧ (equ t).val < 2/3 at ht
    obtain ⟨q,hq,hC⟩ := wide_compression R hc p (a n).property.1 (a n).property.2.1.isSelfAdjoint
      hpx hpy hxn hyn (lt_trans (lt_of_abs_lt hAy) ht.1) (by linarith [(abs_lt.mp hAx).1, ht.2])
    exact ⟨q,range_le_of_mul_eq p.property.2.1 hq,hC⟩
