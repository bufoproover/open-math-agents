import OMAStatements.S_mo_259764

namespace OMA.SeparationExample

open Set Polynomial
open scoped BigOperators

universe u

structure Row : Type u where
  val : ULift.{u} ℝ

instance : Uncountable Row :=
  Function.Injective.uncountable (f := Row.mk) (fun _ _ h => congrArg Row.val h)

instance : TopologicalSpace Row := ⊥
instance : DiscreteTopology Row := ⟨rfl⟩

abbrev K := OnePoint Row × OnePoint ℕ

def tip : K := (OnePoint.infty, OnePoint.infty)

abbrev A := Polynomial ℤ

def ringOf : Subring (LocallyConstant K A) where
  carrier := {f | ∀ x, C (constantCoeff (f x)) = f tip}
  zero_mem' := by intro x; simp
  one_mem' := by intro x; simp
  add_mem' := by
    intro f g hf hg x
    simp only [LocallyConstant.add_apply, map_add, hf x, hg x]
  mul_mem' := by
    intro f g hf hg x
    simp only [LocallyConstant.mul_apply, map_mul, hf x, hg x]
  neg_mem' := by
    intro f hf x
    simp only [LocallyConstant.neg_apply, map_neg, hf x]

abbrev R := ↥ringOf

def ev (x : K) (f : R) : A := f.val x

@[simp] theorem ev_zero (x : K) : ev x 0 = 0 := rfl
@[simp] theorem ev_mul (x : K) (f g : R) : ev x (f * g) = ev x f * ev x g := rfl
@[simp] theorem ev_add (x : K) (f g : R) : ev x (f + g) = ev x f + ev x g := rfl

theorem ev_ext {f g : R} (h : ∀ x, ev x f = ev x g) : f = g :=
  Subtype.ext (LocallyConstant.ext h)

instance : IsReduced R := by
  constructor
  intro f hf
  apply ev_ext
  intro x
  let e : R →+* A := (LocallyConstant.evalRingHom x).comp ringOf.subtype
  exact (hf.map e).eq_zero

def zeroOn (s : Set K) : Ideal R where
  carrier := {f | ∀ x ∈ s, ev x f = 0}
  zero_mem' := by intro x hx; rfl
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by intro f g hg x hx; change ev x (f * g) = 0; simp [hg x hx]

abbrev pk (x : K) : Ideal R := zeroOn {x}

@[simp] theorem pk_mem (x : K) (f : R) : f ∈ pk x ↔ ev x f = 0 := by
  change (∀ y ∈ ({x} : Set K), ev y f = 0) ↔ _
  simp

theorem pk_prime (x : K) : (pk x).IsPrime := by
  let e : R →+* A := (LocallyConstant.evalRingHom x).comp ringOf.subtype
  have h : pk x = RingHom.ker e := by ext f; exact pk_mem x f
  rw [h]
  exact RingHom.ker_isPrime e

theorem exists_bump {s : Set K} (hs : IsClopen s) (h : tip ∉ s) :
    ∃ f : R, (∀ x ∈ s, ev x f = X) ∧ (∀ x ∉ s, ev x f = 0) := by
  refine ⟨⟨LocallyConstant.charFn A hs * LocallyConstant.const K X, ?_⟩, ?_, ?_⟩
  · intro x
    simp [LocallyConstant.mul_apply, (LocallyConstant.charFn_eq_zero A tip hs).2 h]
  · intro x hx
    simp [ev, LocallyConstant.mul_apply, (LocallyConstant.charFn_eq_one A x hs).2 hx]
  · intro x hx
    simp [ev, LocallyConstant.mul_apply, (LocallyConstant.charFn_eq_zero A x hs).2 hx]

theorem pk_le_prime (P : Ideal R) (hP : P.IsPrime) : ∃ x : K, pk x ≤ P := by
  classical
  by_contra! hn
  let U (f : {f : R // f ∉ P}) : Set K := {x | ev x f.val = 0}
  have ho (f : {f : R // f ∉ P}) : IsOpen (U f) :=
    f.val.val.isLocallyConstant.isOpen_fiber 0
  have hc : (univ : Set K) ⊆ ⋃ f, U f := by
    intro x _
    by_contra hx
    apply hn x
    intro f hf
    by_contra hfP
    exact hx (mem_iUnion.2 ⟨⟨f, hfP⟩, (pk_mem x f).1 hf⟩)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let z : R := ∏ i ∈ t, i.val
  have hz : z = 0 := by
    apply ev_ext
    intro x
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    let e : R →+* A := (LocallyConstant.evalRingHom x).comp ringOf.subtype
    change e z = 0
    rw [show z = ∏ j ∈ t, j.val from rfl, map_prod]
    exact Finset.prod_eq_zero hi hx
  have aux (s : Finset {f : R // f ∉ P}) : (∏ f ∈ s, f.val) ∉ P := by
    induction s using Finset.induction_on with
    | empty => simpa [Finset.prod_empty, Ideal.ne_top_iff_one] using hP.ne_top
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact fun hm => (hP.mem_or_mem hm).elim i.property ih
  apply aux t
  change z ∈ P
  rw [hz]
  exact P.zero_mem

def V : Set K := {x | x.1 = OnePoint.infty}
def H : Set K := {x | x.2 = OnePoint.infty}

theorem clopen_some {T : Type*} [TopologicalSpace T] [DiscreteTopology T] (a : T) :
    IsClopen ({OnePoint.some a} : Set (OnePoint T)) := by
  rw [← Set.image_singleton]
  exact ⟨OnePoint.isClosed_image_coe.2 ⟨isClosed_discrete _, isCompact_singleton⟩,
    OnePoint.isOpen_image_coe.2 (isOpen_discrete _)⟩

theorem side {x : K} (hx : x ≠ tip) :
    ∃ s : Set K, IsClopen s ∧ x ∈ s ∧ (Disjoint s V ∨ Disjoint s H) := by
  by_cases h : x.1 = OnePoint.infty
  · have h' : x.2 ≠ OnePoint.infty := fun h' => hx (Prod.ext h h')
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 h'
    refine ⟨Prod.snd ⁻¹' {OnePoint.some a}, (clopen_some a).preimage continuous_snd,
      ha.symm, Or.inr (Set.disjoint_left.2 ?_)⟩
    intro y hys hyH
    change y.2 = OnePoint.some a at hys
    change y.2 = OnePoint.infty at hyH
    exact OnePoint.coe_ne_infty a (hys ▸ hyH)
  · obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 h
    refine ⟨Prod.fst ⁻¹' {OnePoint.some a}, (clopen_some a).preimage continuous_fst,
      ha.symm, Or.inl (Set.disjoint_left.2 ?_)⟩
    intro y hys hyV
    change y.1 = OnePoint.some a at hys
    change y.1 = OnePoint.infty at hyV
    exact OnePoint.coe_ne_infty a (hys ▸ hyV)

theorem side_not_tip {s : Set K} (hs : Disjoint s V ∨ Disjoint s H) : tip ∉ s := by
  intro ht
  rcases hs with hs | hs
  · exact Set.disjoint_left.1 hs ht (show tip ∈ V from rfl)
  · exact Set.disjoint_left.1 hs ht (show tip ∈ H from rfl)

theorem pk_min {x : K} (hx : x ≠ tip) : pk x ∈ minimalPrimes R := by
  refine ⟨⟨pk_prime x, bot_le⟩, ?_⟩
  intro P hP hle f hf
  have hfx : ev x f = 0 := (pk_mem x f).1 hf
  obtain ⟨s, hs, hxs, hd⟩ := side hx
  let t := s ∩ {y | ev y f = 0}
  have ht : IsClopen t := hs.inter (f.val.isLocallyConstant.isClopen_fiber 0)
  obtain ⟨g, hg, hg'⟩ := exists_bump ht (fun hm => side_not_tip hd hm.1)
  have hfg : f * g = 0 := by
    apply ev_ext
    intro y
    by_cases hy : y ∈ t
    · have hy' : ev y f = 0 := hy.2
      simp [hy']
    · simp [hg' y hy]
  have hmem : f * g ∈ P := hfg.symm ▸ P.zero_mem
  rcases hP.1.mem_or_mem hmem with h | h
  · exact h
  · exact False.elim (X_ne_zero ((hg x ⟨hxs, hfx⟩).symm.trans ((pk_mem x g).1 (hle h))))

theorem pk_le_tip (x : K) : pk x ≤ pk tip := by
  intro f hf
  apply (pk_mem tip f).2
  have h := f.property x
  change C (constantCoeff (ev x f)) = ev tip f at h
  simpa [(pk_mem x f).1 hf] using h.symm

theorem sum_avoids {x : K} (hx : x ≠ tip) : ¬ (zeroOn V ⊔ zeroOn H ≤ pk x) := by
  intro h
  obtain ⟨s, hs, hxs, hd⟩ := side hx
  obtain ⟨g, hg, hg'⟩ := exists_bump hs (side_not_tip hd)
  have aux {S : Set K} (hS : Disjoint s S) : g ∈ zeroOn S := by
    intro y hy
    exact hg' y (fun hys => Set.disjoint_left.1 hS hys hy)
  have hm : g ∈ pk x := hd.elim (fun hV => (le_sup_left.trans h) (aux hV))
    (fun hH => (le_sup_right.trans h) (aux hH))
  exact X_ne_zero ((hg x hxs).symm.trans ((pk_mem x g).1 hm))

theorem min_eq_pk {P : Ideal R} (hP : P ∈ minimalPrimes R) :
    ∃ x : K, x ≠ tip ∧ P = pk x := by
  obtain ⟨x, hx⟩ := pk_le_prime P hP.1.1
  have he : P = pk x := le_antisymm (hP.2 ⟨pk_prime x, bot_le⟩ hx) hx
  refine ⟨x, ?_, he⟩
  rintro rfl
  let y : K := (OnePoint.infty, OnePoint.some 0)
  have hy : y ≠ tip := fun h => OnePoint.coe_ne_infty 0 (congrArg Prod.snd h)
  have ht : pk tip ≤ pk y := by
    rw [← he]
    exact hP.2 ⟨pk_prime y, bot_le⟩ (le_trans (pk_le_tip y) (he ▸ le_rfl))
  obtain ⟨s, hs, hys, hd⟩ := side hy
  obtain ⟨g, hg, hg'⟩ := exists_bump hs (side_not_tip hd)
  exact X_ne_zero ((hg y hys).symm.trans ((pk_mem y g).1
    (ht ((pk_mem tip g).2 (hg' tip (side_not_tip hd))))))

theorem witness {S : Set K} {I : Ideal R}
    (hI : ∀ P ∈ minimalPrimes R, ¬ (zeroOn S ⊔ I ≤ P))
    {x : K} (hx : x ≠ tip) (hxS : x ∈ S) : ∃ f ∈ I, ev x f ≠ 0 := by
  by_contra! hn
  apply hI (pk x) (pk_min hx)
  exact sup_le (fun f hf => (pk_mem x f).2 (hf x hxS))
    (fun f hf => (pk_mem x f).2 (hn f hf))

theorem finite_exceptions {T : Type*} [TopologicalSpace T] [DiscreteTopology T]
    {U : Set (OnePoint T)} (hU : IsOpen U) (ht : OnePoint.infty ∈ U) :
    {a : T | OnePoint.some a ∉ U}.Finite :=
  ((OnePoint.isOpen_iff_of_mem' ht).1 hU).1.finite_of_discrete

theorem open_support (f : R) : IsOpen {x | ev x f ≠ 0} :=
  (f.val.isLocallyConstant.isClosed_fiber 0).isOpen_compl

theorem not_separating : ¬ OMA.S_mo_259764.HasIdealSeparation R := by
  classical
  intro sep
  obtain ⟨I, J, hmul, hI, hJ⟩ := sep (zeroOn V) (zeroOn H) (by
    intro P hP
    obtain ⟨x, hx, rfl⟩ := min_eq_pk hP
    exact sum_avoids hx)
  have vertical (n : ℕ) : ∃ f ∈ I, ev (OnePoint.infty, OnePoint.some n) f ≠ 0 := by
    refine witness hI (fun h => OnePoint.coe_ne_infty n (congrArg Prod.snd h)) rfl
  choose f hf hf0 using vertical
  let bad (n : ℕ) : Set Row := {a | ev (OnePoint.some a, OnePoint.some n) (f n) = 0}
  have badFin (n : ℕ) : (bad n).Finite := by
    let U : Set (OnePoint Row) := (fun a => (a, OnePoint.some n)) ⁻¹' {x | ev x (f n) ≠ 0}
    have ho : IsOpen U := (open_support (f n)).preimage (continuous_id.prodMk continuous_const)
    have hmem : OnePoint.infty ∈ U := hf0 n
    simpa [U, bad] using finite_exceptions ho hmem
  have hnot : (⋃ n, bad n) ≠ univ := by
    intro h
    exact Set.not_countable_univ (h ▸ Set.countable_iUnion (fun n => (badFin n).countable))
  have hex : ∃ a, a ∉ ⋃ n, bad n := by
    by_contra! hn
    exact hnot (Set.eq_univ_of_forall hn)
  obtain ⟨a, ha⟩ := hex
  obtain ⟨g, hg, hg0⟩ := witness hJ
    (show (OnePoint.some a, OnePoint.infty) ≠ tip from
      fun h => OnePoint.coe_ne_infty a (congrArg Prod.fst h)) (by rfl)
  let U : Set (OnePoint ℕ) := (fun n => (OnePoint.some a, n)) ⁻¹' {x | ev x g ≠ 0}
  have ho : IsOpen U := (open_support g).preimage (continuous_const.prodMk continuous_id)
  have hmem : OnePoint.infty ∈ U := hg0
  obtain ⟨n, hn⟩ := (finite_exceptions ho hmem).exists_notMem
  have hn' : ev (OnePoint.some a, OnePoint.some n) g ≠ 0 := by simpa [U] using hn
  have hf' : ev (OnePoint.some a, OnePoint.some n) (f n) ≠ 0 :=
    fun h => ha (mem_iUnion.2 ⟨n, h⟩)
  have hz : f n * g = 0 := by
    have hp := Ideal.mul_mem_mul (hf n) hg
    rw [hmul] at hp
    exact Ideal.mem_bot.1 hp
  have hzero := congrArg (ev (OnePoint.some a, OnePoint.some n)) hz
  rw [ev_mul, ev_zero] at hzero
  exact (mul_eq_zero.1 hzero).elim hf' hn'

end OMA.SeparationExample

theorem OMA.solution : type_of% @OMA.S_mo_259764.main := by
  exact ⟨CommRingCat.of OMA.SeparationExample.R, inferInstance, OMA.SeparationExample.not_separating⟩
