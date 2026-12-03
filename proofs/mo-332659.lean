import OMAStatements.S_mo_332659

namespace OMA.CatAux
open PrimeSpectrum CategoryTheory Set
universe u

lemma comparable_mem {X : Type*} [PartialOrder X] {s : Set X} (hs : IsMaxChain (· ≤ ·) s)
    (x : X) (hx : ∀ y ∈ s, x ≤ y ∨ y ≤ x) : x ∈ s := by
  rw [hs.2 (hs.1.insert (fun y hy _ => hx y hy)) (subset_insert _ _)]
  exact mem_insert _ _

lemma ranked {X : Type*} [PartialOrder X] (r : X → ℕ) (hr : StrictMono r)
    (hg : ∀ {a b}, a < b → r a + 1 < r b → ∃ c, a < c ∧ c < b)
    (a b : X) (hab : a < b) :
    ∃ n : ℕ, ∀ s : Set ↥(Icc a b), IsMaxChain (· ≤ ·) s → s.Finite ∧ s.ncard = n + 1 := by
  classical
  refine ⟨r b-r a, ?_⟩
  intro s hs
  let f : Icc a b → ℕ := fun x => r x.val
  have hmon : StrictMono f := fun _ _ h => hr h
  have hinj : InjOn f s := by
    intro x hx y hy he
    by_contra hn
    rcases hs.1 hx hy hn with hh | hh
    · exact (ne_of_lt (hmon (lt_of_le_of_ne hh hn))) he
    · exact (ne_of_gt (hmon (lt_of_le_of_ne hh (Ne.symm hn)))) he
  have hsub : f '' s ⊆ Icc (r a) (r b) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hr.monotone x.property.1, hr.monotone x.property.2⟩
  have hfin : s.Finite := ((finite_Icc _ _).subset hsub).of_finite_image hinj
  have heq : f '' s = Icc (r a) (r b) := by
    refine subset_antisymm hsub ?_
    intro k hk
    by_contra hn
    let lo := {x ∈ s | f x ≤ k}
    let hi := {x ∈ s | k ≤ f x}
    let amin : Icc a b := ⟨a, le_rfl, hab.le⟩
    let bmax : Icc a b := ⟨b, hab.le, le_rfl⟩
    have hl : lo.Nonempty := ⟨amin, comparable_mem hs amin (fun y _ => Or.inl y.property.1), hk.1⟩
    have hu : hi.Nonempty := ⟨bmax, comparable_mem hs bmax (fun y _ => Or.inr y.property.2), hk.2⟩
    obtain ⟨x, hx, hxx⟩ := Set.exists_max_image lo f (hfin.subset (fun _ h => h.1)) hl
    obtain ⟨y, hy, hyy⟩ := Set.exists_min_image hi f (hfin.subset (fun _ h => h.1)) hu
    have hxk : f x < k := lt_of_le_of_ne hx.2 (fun hh => hn ⟨x,hx.1,hh⟩)
    have hyk : k < f y := lt_of_le_of_ne hy.2 (fun hh => hn ⟨y,hy.1,hh.symm⟩)
    have refl {u v : Icc a b} (hu : u ∈ s) (hv : v ∈ s) (hh : f u ≤ f v) : u ≤ v := by
      by_cases he : u = v
      · exact he.le
      rcases hs.1 hu hv he with h | h
      · exact h
      · exact False.elim ((not_lt_of_ge hh) (hmon (lt_of_le_of_ne h (Ne.symm he))))
    have hxy : x < y := lt_of_le_of_ne (refl hx.1 hy.1 (hxk.trans hyk).le)
      (fun e => (ne_of_lt (hxk.trans hyk)) (congrArg f e))
    obtain ⟨w, hwx, hwy⟩ := hg (show x.val < y.val from hxy) (by change f x+1 < f y; omega)
    let z : Icc a b := ⟨w, x.property.1.trans hwx.le, hwy.le.trans y.property.2⟩
    have hzs := comparable_mem hs z (fun v hv => by
      by_cases h : f v ≤ k
      · exact Or.inr ((refl hv hx.1 (hxx v ⟨hv,h⟩)).trans (show x ≤ z from hwx.le))
      · exact Or.inl ((show z ≤ y from hwy.le).trans (refl hy.1 hv (hyy v ⟨hv, by omega⟩))))
    by_cases hz : f z ≤ k
    · exact (not_lt_of_ge (hxx z ⟨hzs,hz⟩)) (hr hwx)
    · exact (not_lt_of_ge (hyy z ⟨hzs, by omega⟩)) (hr hwy)
  refine ⟨hfin, ?_⟩
  rw [← hinj.ncard_image, heq, Set.ncard_Icc_nat]
  have h := hr hab
  omega

lemma grid {X : Type*} [PartialOrder X] [OrderBot X] (a b c d q : X)
    (ha : ⊥ < a) (hb : ⊥ < b) (hac : a < c) (hbd : b < d) (hcq : c < q) (hdq : d < q)
    (had : ¬ a ≤ d) (hbc : ¬ b ≤ c)
    (cover : ∀ x : X, x = ⊥ ∨ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = q ∨
      ((∀ y, ¬ x < y) ∧ (∀ y, y < x → y = ⊥)))
    (p t : X) (hpt : p < t) :
    ∃ n : ℕ, ∀ s : Set ↥(Icc p t), IsMaxChain (· ≤ ·) s → s.Finite ∧ s.ncard = n + 1 := by
  classical
  let r (x : X) : ℕ := if x = ⊥ then 0 else if x = q then 3 else if x = c ∨ x = d then 2 else 1
  have aux {x : X} (hx : (∀ y, ¬ x < y) ∧ (∀ y, y < x → y = ⊥)) : r x = 1 := by
    have hbot : x ≠ ⊥ := by intro h; subst x; exact hx.1 a ha
    have hq : x ≠ q := by intro h; subst x; have hf := hx.2 c hcq; order
    have hc : x ≠ c := by intro h; subst x; exact hx.1 q hcq
    have hd : x ≠ d := by intro h; subst x; exact hx.1 q hdq
    simp [r,hbot,hq,hc,hd]
  have hr0 : r ⊥ = 0 := by simp [r]
  have hra : r a = 1 := by
    simp [r,ne_of_gt ha,ne_of_lt (hac.trans hcq),ne_of_lt hac,show a ≠ d from fun h => had h.le]
  have hrb : r b = 1 := by
    simp [r,ne_of_gt hb,ne_of_lt (hbd.trans hdq),ne_of_lt hbd,show b ≠ c from fun h => hbc h.le]
  have hrc : r c = 2 := by simp [r,ne_of_gt (ha.trans hac),ne_of_lt hcq]
  have hrd : r d = 2 := by simp [r,ne_of_gt (hb.trans hbd),ne_of_lt hdq]
  have hrq : r q = 3 := by simp [r,ne_of_gt (ha.trans (hac.trans hcq))]
  apply ranked r _ _ p t hpt
  · intro x y hxy
    rcases cover y with rfl | rfl | rfl | rfl | rfl | rfl | hy
    all_goals try (rcases cover x with rfl | rfl | rfl | rfl | rfl | rfl | hx)
    all_goals try (exfalso; exact hx.1 _ hxy)
    all_goals try (rw [hy.2 _ hxy,hr0,aux hy]; omega)
    all_goals simp only [hr0,hra,hrb,hrc,hrd,hrq]
    all_goals first | decide | (exfalso; order)
  · intro x y hxy hgap
    rcases cover y with rfl | rfl | rfl | rfl | rfl | rfl | hy
    all_goals try (rcases cover x with rfl | rfl | rfl | rfl | rfl | rfl | hx)
    all_goals try (exfalso; exact hx.1 _ hxy)
    all_goals try (rw [hy.2 _ hxy,hr0,aux hy] at hgap; omega)
    all_goals simp only [hr0,hra,hrb,hrc,hrd,hrq] at hgap
    all_goals first | omega | (exfalso; order) | exact ⟨a,ha,hac⟩ | exact ⟨b,hb,hbd⟩ | exact ⟨a,ha,hac.trans hcq⟩ | exact ⟨c,hac,hcq⟩ | exact ⟨d,hbd,hdq⟩

lemma short_long {X : Type*} [PartialOrder X] (o a b c q : X)
    (hoa : o < a) (hob : o < b) (haq : a < q) (hbc : b < c) (hcq : c < q)
    (hnab : ¬ a ≤ b) (hnba : ¬ b ≤ a) (hnac : ¬ a ≤ c) (hnca : ¬ c ≤ a)
    (hcover : ∀ x, o ≤ x → x ≤ q → x = o ∨ x = a ∨ x = b ∨ x = c ∨ x = q)
    (h : ∃ n : ℕ, ∀ s : Set ↥(Icc o q), IsMaxChain (· ≤ ·) s → s.Finite ∧ s.ncard = n + 1) : False := by
  classical
  have hoq := hoa.trans haq
  let O : Icc o q := ⟨o,le_rfl,hoq.le⟩
  let A : Icc o q := ⟨a,hoa.le,haq.le⟩
  let B : Icc o q := ⟨b,hob.le,(hbc.trans hcq).le⟩
  let C : Icc o q := ⟨c,(hob.trans hbc).le,hcq.le⟩
  let Q : Icc o q := ⟨q,hoq.le,le_rfl⟩
  have h1 : O < A := hoa
  have h2 : O < B := hob
  have h3 : A < Q := haq
  have h4 : B < C := hbc
  have h5 : C < Q := hcq
  have h6 : ¬ A ≤ B := hnab
  have h7 : ¬ B ≤ A := hnba
  have h8 : ¬ A ≤ C := hnac
  have h9 : ¬ C ≤ A := hnca
  have hh (x : Icc o q) : x = O ∨ x = A ∨ x = B ∨ x = C ∨ x = Q := by
    rcases hcover x.val x.property.1 x.property.2 with h|h|h|h|h
    exact Or.inl (Subtype.ext h)
    exact Or.inr (Or.inl (Subtype.ext h))
    exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h))))
  let s : Set (Icc o q) := {O,A,Q}
  let t : Set (Icc o q) := {O,B,C,Q}
  have hs : IsMaxChain (· ≤ ·) s := by
    constructor
    · intro x hx y hy _
      simp only [s,mem_insert_iff,mem_singleton_iff] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> (first | left; order | right; order)
    · intro u hu hsu
      apply subset_antisymm hsu
      intro x hx
      rcases hh x with rfl|rfl|rfl|rfl|rfl
      · simp [s]
      · simp [s]
      · have h' := hu (hsu (show A ∈ s by simp [s])) hx (show A ≠ B by intro he; exact h6 he.le)
        exact h'.elim (fun hb => (h6 hb).elim) (fun hb => (h7 hb).elim)
      · have h' := hu (hsu (show A ∈ s by simp [s])) hx (show A ≠ C by intro he; exact h8 he.le)
        exact h'.elim (fun hb => (h8 hb).elim) (fun hb => (h9 hb).elim)
      · simp [s]
  have ht : IsMaxChain (· ≤ ·) t := by
    constructor
    · intro x hx y hy _
      simp only [t,mem_insert_iff,mem_singleton_iff] at hx hy
      rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> (first | left; order | right; order)
    · intro u hu htu
      apply subset_antisymm htu
      intro x hx
      rcases hh x with rfl|rfl|rfl|rfl|rfl
      · simp [t]
      · have h' := hu (htu (show B ∈ t by simp [t])) hx (show B ≠ A by intro he; exact h7 he.le)
        exact h'.elim (fun hb => (h7 hb).elim) (fun hb => (h6 hb).elim)
      · simp [t]
      · simp [t]
      · simp [t]
  have hn {x y : Icc o q} (hxy : x < y) : x ≠ y := ne_of_lt hxy
  have hns : s.ncard = 3 := by
    simp [s, Set.ncard_insert_of_notMem, hn h1, hn h3, hn (h1.trans h3)]
  have hnt : t.ncard = 4 := by
    simp [t, Set.ncard_insert_of_notMem, hn h2, hn h4, hn h5, hn (h2.trans h4), hn (h4.trans h5), hn (h2.trans (h4.trans h5))]
  obtain ⟨n, hn⟩ := h
  have hns' := (hn s hs).2
  have hnt' := (hn t ht).2
  omega

lemma sle {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (p q : PrimeSpectrum S) :
    comap f p ≤ comap f q ↔ p ≤ q := by
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := hf x
    exact h hx
  · intro h x hx; exact h hx

lemma slt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) : StrictMono (comap f) := by
  intro p q hpq
  simpa only [lt_iff_le_not_ge, sle f hf] using hpq

lemma sex {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (p : PrimeSpectrum R) (hp : RingHom.ker f ≤ p.asIdeal) :
    ∃ q, comap f q = p := by
  have h : p ∈ Set.range (comap f) := by
    rw [range_comap_of_surjective S f hf]
    exact hp
  exact h

lemma max_no {R : Type*} [CommRing R] {p q : PrimeSpectrum R} (hm : p.asIdeal.IsMaximal)
    (hpq : p ≤ q) : p = q := PrimeSpectrum.ext (hm.eq_of_le q.isPrime.ne_top hpq)

lemma pull_prime {P A E : Type*} [CommRing P] [IsDomain P] [IsPrincipalIdealRing P]
    [CommRing A] [IsDomain A] [CommRing E]
    (i : A →+* P) (hi : Function.Injective i) (d : A →+* E) (J : Ideal P)
    (hker : RingHom.ker d = J.comap i) (hJ : ∀ x ∈ J, ∃ y, i y = x)
    (p : PrimeSpectrum A) : p = ⊥ ∨ RingHom.ker d ≤ p.asIdeal ∨
      (p.asIdeal.IsMaximal ∧ ¬ RingHom.ker d ≤ p.asIdeal ∧ ∃ q : Ideal P, q.IsMaximal ∧ ¬ J ≤ q) := by
  classical
  by_cases h : RingHom.ker d ≤ p.asIdeal
  · exact Or.inr (Or.inl h)
  have hex : ∃ z ∈ RingHom.ker d, z ∉ p.asIdeal := by
    by_contra hn
    apply h
    intro z hz
    by_contra hz'; exact hn ⟨z,hz,hz'⟩
  obtain ⟨z, hz0, hz⟩ := hex
  have hzJ : i z ∈ J := by rw [hker] at hz0; exact hz0
  have hmJ (x : P) : i z * x ∈ J := mul_comm x (i z) ▸ J.mul_mem_left x hzJ
  let m (x : P) : A := (hJ _ (hmJ x)).choose
  have hv (x : P) : i (m x) = i z * x := (hJ _ (hmJ x)).choose_spec
  have hm (x y : P) : m x * m y = z * m (x * y) := by
    apply hi
    simp only [map_mul, hv]
    ring
  have hmul (x y : P) : m (x*y) ∈ p.asIdeal ↔ m x ∈ p.asIdeal ∨ m y ∈ p.asIdeal := by
    have hp := p.isPrime
    calc
      _ ↔ z * m (x*y) ∈ p.asIdeal := by
        rw [hp.mul_mem_iff_mem_or_mem, or_iff_right hz]
      _ ↔ _ := by rw [← hm, hp.mul_mem_iff_mem_or_mem]
  let q : Ideal P := {
    carrier := {x | m x ∈ p.asIdeal}
    zero_mem' := by
      change m 0 ∈ p.asIdeal
      rw [show m 0 = 0 by apply hi; simp [hv]]
      exact p.asIdeal.zero_mem
    add_mem' := by
      intro x y hx hy
      change m (x+y) ∈ p.asIdeal
      rw [show m (x+y) = m x + m y by apply hi; simp [hv, mul_add]]
      exact p.asIdeal.add_mem hx hy
    smul_mem' := by
      intro x y hy
      exact (hmul x y).2 (Or.inr hy) }
  have hq : q.IsPrime := by
    refine ⟨?_, ?_⟩
    · apply (Ideal.ne_top_iff_one q).2
      change m 1 ∉ p.asIdeal
      rwa [show m 1 = z by apply hi; simp [hv]]
    · intro x y hxy
      exact (hmul x y).1 hxy
  have hqp : Ideal.comap i q = p.asIdeal := by
    ext x
    change m (i x) ∈ p.asIdeal ↔ x ∈ p.asIdeal
    rw [show m (i x) = z*x by apply hi; simp [hv], p.isPrime.mul_mem_iff_mem_or_mem, or_iff_right hz]
  by_cases hbot : q = ⊥
  · left
    apply PrimeSpectrum.ext
    rw [← hqp, hbot]
    ext x
    simp [PrimeSpectrum.asIdeal_bot]
    exact ⟨fun hx => hi (hx.trans (map_zero i).symm), fun hx => hx ▸ map_zero i⟩
  letI : q.IsPrime := hq
  letI hmax : q.IsMaximal := IsPrime.to_maximal_ideal hbot
  have hj : ¬ J ≤ q := by
    intro hj
    apply hz
    rw [← hqp]
    exact hj hzJ
  refine Or.inr (Or.inr ⟨?_,h,⟨q,hmax,hj⟩⟩)
  have hs : q ⊔ J = ⊤ := by
    by_contra hn
    exact hj ((hmax.eq_of_le hn le_sup_left) ▸ le_sup_right)
  have hv' : Function.Surjective ((Ideal.Quotient.mk q).comp i) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ q ⊔ J := by simp [hs]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, hc⟩ := hJ b hb
    refine ⟨c, ?_⟩
    change Ideal.Quotient.mk q (i c) = Ideal.Quotient.mk q (a+b)
    rw [hc, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
  letI : Field (P ⧸ q) := Ideal.Quotient.field q
  have hm' : Ideal.IsMaximal (Ideal.comap ((Ideal.Quotient.mk q).comp i) ⊥) :=
    Ideal.comap_isMaximal_of_surjective _ hv'
  convert hm' using 1
  rw [← hqp, ← Ideal.comap_comap]
  congr 1
  exact Ideal.mk_ker.symm

abbrev pb {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (E : Subring S) : Subring R := E.comap f

def desc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (E : Subring S) :
    pb f E →+* E := (f.comp (pb f E).subtype).codRestrict E (fun x => x.property)

noncomputable def rng {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (hg : Function.Injective g) :
    R ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict ⟨fun x y h => hg (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, Subtype.ext ha⟩⟩

noncomputable def dec {R S E : Type*} [CommRing R] [CommRing S] [CommRing E]
    (f : R →+* S) (g : E →+* S) (hg : Function.Injective g) : pb f g.range →+* E :=
    (rng g hg).symm.toRingHom.comp (desc f g.range)

lemma dec_eval {R S E : Type*} [CommRing R] [CommRing S] [CommRing E]
    (f : R →+* S) (g : E →+* S) (hg : Function.Injective g) (x : pb f g.range) :
    g (dec f g hg x) = f x.val := congrArg Subtype.val ((rng g hg).apply_symm_apply (desc f g.range x))

lemma dec_surj {R S E : Type*} [CommRing R] [CommRing S] [CommRing E]
    (f : R →+* S) (g : E →+* S) (hg : Function.Injective g) (hf : Function.Surjective f) :
    Function.Surjective (dec f g hg) := by
  intro x
  obtain ⟨y,hy⟩ := hf (g x)
  have hy' : y ∈ pb f g.range := ⟨x,hy.symm⟩
  refine ⟨⟨y,hy'⟩, hg ?_⟩
  rw [dec_eval, hy]

lemma dec_ker {R S E : Type*} [CommRing R] [CommRing S] [CommRing E]
    (f : R →+* S) (g : E →+* S) (hg : Function.Injective g) :
    RingHom.ker (dec f g hg) = (RingHom.ker f).comap (pb f g.range).subtype := by
  ext x
  change dec f g hg x = 0 ↔ f x.val = 0
  rw [← dec_eval f g hg x, ← map_zero g, hg.eq_iff]

lemma ker_lift {R S E : Type*} [CommRing R] [CommRing S] [CommRing E]
    (f : R →+* S) (g : E →+* S) (x : R) (hx : x ∈ RingHom.ker f) :
    ∃ y : pb f g.range, y.val = x := by
  exact ⟨⟨x, ⟨0, (map_zero g).trans (show f x = 0 from hx).symm⟩⟩,rfl⟩

lemma pb_cases {R S E : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CommRing S] [CommRing E]
    (f : R →+* S) (g : E →+* S) (hg : Function.Injective g) (p : PrimeSpectrum (pb f g.range)) :
    p = ⊥ ∨ RingHom.ker (dec f g hg) ≤ p.asIdeal ∨
      (p.asIdeal.IsMaximal ∧ ¬ RingHom.ker (dec f g hg) ≤ p.asIdeal ∧
        ∃ q : Ideal R, q.IsMaximal ∧ ¬ RingHom.ker f ≤ q) :=
  pull_prime (pb f g.range).subtype Subtype.val_injective (dec f g hg) _ (dec_ker f g hg) (ker_lift f g) p

lemma pb_botlt {R S E : Type*} [CommRing R] [IsDomain R] [CommRing S] [CommRing E]
    (f : R →+* S) (g : E →+* S) (hg : Function.Injective g) (hn : ∃ x ∈ RingHom.ker f, x ≠ 0)
    (p : PrimeSpectrum E) : ⊥ < comap (dec f g hg) p := by
  obtain ⟨x,hx,hx0⟩ := hn
  obtain ⟨y,hy⟩ := ker_lift f g x hx
  apply bot_lt_iff_ne_bot.2
  intro he
  have hy' : y ∈ RingHom.ker (dec f g hg) := by
    rw [dec_ker]; change f y.val = 0; rw [hy]; exact hx
  have hy'' : y ∈ (comap (dec f g hg) p).asIdeal := by
    change dec f g hg y ∈ p.asIdeal
    rw [show dec f g hg y = 0 from hy']; exact p.asIdeal.zero_mem
  rw [he, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at hy''
  exact hx0 (hy ▸ congrArg Subtype.val hy'')

abbrev eqRing {D L : Type*} [CommRing D] [CommRing L] (l r : D →+* L) : Subring D :=
  ((RingHom.id L).prod (RingHom.id L)).range.comap (l.prod r)
lemma mem_eqRing {D L : Type*} [CommRing D] [CommRing L] (l r : D →+* L) (x : D) :
    x ∈ eqRing l r ↔ l x = r x := by
  change (∃ y : L, (y,y) = (l x,r x)) ↔ _
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, hz⟩; exact hy.symm.trans hz
  · intro h; exact ⟨l x, rfl, h⟩
abbrev gl {U V L : Type*} [CommRing U] [CommRing V] [CommRing L] (f : U →+* L) (g : V →+* L) : Subring (U × V) :=
  eqRing (f.comp (RingHom.fst U V)) (g.comp (RingHom.snd U V))
def glL {U V L : Type*} [CommRing U] [CommRing V] [CommRing L] (f : U →+* L) (g : V →+* L) : gl f g →+* U := (RingHom.fst U V).comp (gl f g).subtype
def glR {U V L : Type*} [CommRing U] [CommRing V] [CommRing L] (f : U →+* L) (g : V →+* L) : gl f g →+* V := (RingHom.snd U V).comp (gl f g).subtype
lemma gl_mem {U V L : Type*} [CommRing U] [CommRing V] [CommRing L] (f : U →+* L) (g : V →+* L) (x : U × V) :
    x ∈ gl f g ↔ f x.1 = g x.2 := mem_eqRing _ _ _
lemma glL_surj {U V L : Type*} [CommRing U] [CommRing V] [CommRing L] (f : U →+* L) (g : V →+* L)
    (hg : Function.Surjective g) : Function.Surjective (glL f g) := by
  intro u
  obtain ⟨v,hv⟩ := hg (f u)
  exact ⟨⟨(u,v),(gl_mem f g _).2 hv.symm⟩,rfl⟩
lemma glR_surj {U V L : Type*} [CommRing U] [CommRing V] [CommRing L] (f : U →+* L) (g : V →+* L)
    (hf : Function.Surjective f) : Function.Surjective (glR f g) := by
  intro v
  obtain ⟨u,hu⟩ := hf (g v)
  exact ⟨⟨(u,v),(gl_mem f g _).2 hu⟩,rfl⟩
lemma gl_comp {U V L : Type*} [CommRing U] [CommRing V] [CommRing L] (f : U →+* L) (g : V →+* L) :
    f.comp (glL f g) = g.comp (glR f g) := by
  ext x
  exact (gl_mem f g _).1 x.property
lemma gl_cover {U V L : Type*} [CommRing U] [CommRing V] [CommRing L] (f : U →+* L) (g : V →+* L)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (p : PrimeSpectrum (gl f g)) :
    (∃ a, comap (glL f g) a = p) ∨ (∃ b, comap (glR f g) b = p) := by
  classical
  by_cases h : RingHom.ker (glL f g) ≤ p.asIdeal
  · exact Or.inl (sex (glL f g) (glL_surj f g hg) p h)
  right
  apply sex _ (glR_surj f g hf)
  intro x hx
  by_contra hn
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ RingHom.ker (glL f g), y ∉ p.asIdeal := by
    by_contra h'
    apply h
    intro z hz
    by_contra h''; exact h' ⟨z,hz,h''⟩
  have hx' : x.val.2 = 0 := hx
  have hy'' : y.val.1 = 0 := hy
  have he : x*y = 0 := by
    apply Subtype.ext
    change (x.val.1*y.val.1,x.val.2*y.val.2) = (0,0)
    simp [hx',hy'']
  exact (p.isPrime.mem_or_mem_of_mul_eq_zero he).elim hn hy'
lemma gl_crossR {U V L : Type*} [CommRing U] [CommRing V] [Field L] (f : U →+* L) (g : V →+* L)
    (hg : Function.Surjective g) (a : PrimeSpectrum U) (b : PrimeSpectrum V)
    (h : comap (glL f g) a ≤ comap (glR f g) b) : b = comap g ⊥ := by
  have hk : RingHom.ker g ≤ b.asIdeal := by
    intro x hx
    let z : gl f g := ⟨(0,x), (gl_mem f g _).2 ((map_zero f).trans (show g x = 0 from hx).symm)⟩
    have hz : z ∈ (comap (glL f g) a).asIdeal := a.asIdeal.zero_mem
    exact h hz
  obtain ⟨c,hc⟩ := sex g hg b hk
  have hc' : c = ⊥ := Subsingleton.elim _ _
  rw [← hc,hc']
lemma gl_crossL {U V L : Type*} [CommRing U] [CommRing V] [Field L] (f : U →+* L) (g : V →+* L)
    (hf : Function.Surjective f) (a : PrimeSpectrum U) (b : PrimeSpectrum V)
    (h : comap (glR f g) b ≤ comap (glL f g) a) : a = comap f ⊥ := by
  have hk : RingHom.ker f ≤ a.asIdeal := by
    intro x hx
    let z : gl f g := ⟨(x,0), (gl_mem f g _).2 ((show f x = 0 from hx).trans (map_zero g).symm)⟩
    have hz : z ∈ (comap (glR f g) b).asIdeal := b.asIdeal.zero_mem
    exact h hz
  obtain ⟨c,hc⟩ := sex f hf a hk
  have hc' : c = ⊥ := Subsingleton.elim _ _
  rw [← hc,hc']
lemma gl_top {U V L : Type*} [CommRing U] [CommRing V] [Field L] (f : U →+* L) (g : V →+* L) :
    comap (glL f g) (comap f ⊥) = comap (glR f g) (comap g ⊥) := by
  have h : comap (f.comp (glL f g)) (⊥ : PrimeSpectrum L) = comap (g.comp (glR f g)) ⊥ := by rw [gl_comp]
  simpa only [comap_comp, Function.comp_apply] using h

lemma pinching {A D V Z : Type*} [CommRing A] [CommRing D] [CommRing V] [CommRing Z]
    (i : A →+* D) (l r : D →+* V)
    (hIm : ∀ x, (∃ a, i a = x) ↔ l x = r x) (hd : Function.Surjective (l.comp i))
    (t : D) (htl : l t = 1) (htr : r t = 0) (M : Submonoid D) (ht : t ∈ M)
    (g h : Localization M →+* Z)
    (hgh : g.comp ((algebraMap D (Localization M)).comp i) = h.comp ((algebraMap D (Localization M)).comp i)) : g = h := by
  let j := algebraMap D (Localization M)
  have he (x : D) (hx : l x = r x) : g (j x) = h (j x) := by
    obtain ⟨y,rfl⟩ := (hIm x).2 hx
    exact DFunLike.congr_fun hgh y
  let a := g (j t)
  let b := h (j t)
  have hu : IsUnit (j t) := IsLocalization.map_units (Localization M) ⟨t,ht⟩
  have ua : IsUnit a := hu.map g
  have ub : IsUnit b := hu.map h
  have hab : a = b := by
    have h1 := he (t*t-t) (by simp [htl,htr])
    have h2 := he (t*(t*t-t)) (by simp [htl,htr])
    simp only [map_sub, map_mul] at h1 h2
    change a*a-a = b*b-b at h1
    change a*(a*a-a) = b*(b*b-b) at h2
    have h3 : a * ((a-b)*(a-1)) = 0 := by linear_combination h2 - b*h1
    have h4 : (a-b)*(a-1) = 0 := ua.mul_left_cancel (by simpa only [mul_zero] using h3)
    have h5 : b*(a-b) = 0 := by linear_combination h1 - h4
    exact sub_eq_zero.mp (ub.mul_left_cancel (by simpa only [mul_zero] using h5))
  apply IsLocalization.ringHom_ext M
  ext x
  change g (j x) = h (j x)
  obtain ⟨v, hv⟩ := hd (l x-r x)
  change l (i v) = l x-r x at hv
  have hvr := (hIm (i v)).1 ⟨v,rfl⟩
  have hx := he (x - i v*t) (by simp [htl,htr,hv])
  simp only [map_sub,map_mul] at hx
  change g (j x) - g (j (i v)) * a = h (j x) - h (j (i v))*b at hx
  rw [he _ hvr, hab] at hx
  exact sub_left_injective hx

abbrev V := PowerSeries ℚ
abbrev K0 := FractionRing V
abbrev T := PowerSeries K0
abbrev K := FractionRing T
abbrev P := Polynomial K
noncomputable def v0 : V →+* K0 := algebraMap V K0
lemma v0_inj : Function.Injective v0 := IsFractionRing.injective V K0
noncomputable abbrev Wsub : Subring T := pb PowerSeries.constantCoeff v0.range
noncomputable abbrev W := Wsub
noncomputable def res : W →+* V := dec PowerSeries.constantCoeff v0 v0_inj
lemma ps_surj (L : Type) [Field L] : Function.Surjective (PowerSeries.constantCoeff : PowerSeries L →+* L) :=
  fun x => ⟨PowerSeries.C x, by simp⟩
lemma res_surj : Function.Surjective res := dec_surj _ _ _ (ps_surj K0)
noncomputable def vK : V →+* K := (algebraMap T K).comp (PowerSeries.C.comp v0)
noncomputable def wK : W →+* K := (algebraMap T K).comp Wsub.subtype
lemma vK_inj : Function.Injective vK := (IsFractionRing.injective T K).comp
  ((show Function.Injective (PowerSeries.C : K0 →+* T) from fun _ _ h => by
    simpa using congrArg PowerSeries.constantCoeff h).comp v0_inj)
lemma wK_inj : Function.Injective wK := (IsFractionRing.injective T K).comp Subtype.val_injective
lemma twoK : (2 : K) ≠ 0 := by
  intro h
  have hh : vK ((1:V)+1) = vK 0 := by
    rw [map_add,map_one,map_zero,one_add_one_eq_two]
    exact h
  have he := congrArg (PowerSeries.constantCoeff : V →+* ℚ) (vK_inj hh)
  simp only [map_add,map_one,map_zero] at he
  norm_num at he

noncomputable def ev (x : K) : P →+* K := Polynomial.evalRingHom x
noncomputable def evs : P →+* K × K × K := (ev 0).prod ((ev 1).prod (ev 2))
lemma evs_surj : Function.Surjective evs := by
  rintro ⟨a,b,c⟩
  open Polynomial in
  refine ⟨C a * ((X-1)*(X-2)* C (1/2)) + C b * (X*(2-X)) + C c * (X*(X-1)*C (1/2)), ?_⟩
  have h : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ twoK
  ext <;> norm_num [evs, ev, h]
lemma evs_nonzero : ∃ x ∈ RingHom.ker evs, x ≠ 0 := by
  open Polynomial in
  refine ⟨X*(X-1)*(X-2), ?_, ?_⟩
  · change evs _ = 0
    ext <;> norm_num [evs, ev]
  · have h₁ : (X : P) - 1 ≠ 0 := fun h => by simpa [ev] using congrArg (ev 0) (sub_eq_zero.mp h)
    have h₂ : (X : P) - 2 ≠ 0 := fun h => twoK (by simpa [ev] using (congrArg (ev 0) (sub_eq_zero.mp h)).symm)
    exact mul_ne_zero (mul_ne_zero X_ne_zero h₁) h₂

noncomputable def vres : V →+* ℚ := PowerSeries.constantCoeff
noncomputable def wres : W →+* ℚ := vres.comp res
lemma vres_surj : Function.Surjective vres := ps_surj ℚ
lemma wres_surj : Function.Surjective wres := vres_surj.comp res_surj
noncomputable def vt : PrimeSpectrum V := comap vres ⊥
noncomputable def wm : PrimeSpectrum W := comap res ⊥
noncomputable def wt : PrimeSpectrum W := comap wres ⊥
lemma vlt : (⊥ : PrimeSpectrum V) < vt := by
  apply bot_lt_iff_ne_bot.2
  intro h
  have hx : PowerSeries.X ∈ vt.asIdeal := by
    change vres PowerSeries.X ∈ (⊥ : PrimeSpectrum ℚ).asIdeal
    simp [vres,PrimeSpectrum.asIdeal_bot]
  rw [h, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at hx
  exact PowerSeries.X_ne_zero hx
lemma wlt : (⊥ : PrimeSpectrum W) < wm := by
  apply pb_botlt _ _ _ _ (⊥ : PrimeSpectrum V)
  exact ⟨PowerSeries.X, PowerSeries.constantCoeff_X, PowerSeries.X_ne_zero⟩
lemma wmt : wm < wt := slt res res_surj vlt
lemma ps_max (L : Type) [Field L] : (RingHom.ker (PowerSeries.constantCoeff : PowerSeries L →+* L)).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ (ps_surj L)
lemma v_cases (p : PrimeSpectrum V) : p = ⊥ ∨ p = vt := by
  by_cases hp : p = ⊥
  · exact Or.inl hp
  right
  letI := p.isPrime
  have hm : p.asIdeal.IsMaximal := IsPrime.to_maximal_ideal (fun he => hp (PrimeSpectrum.ext he))
  exact PrimeSpectrum.ext ((IsLocalRing.eq_maximalIdeal hm).trans (IsLocalRing.eq_maximalIdeal (ps_max ℚ)).symm)
lemma w_cases (p : PrimeSpectrum W) : p = ⊥ ∨ p = wm ∨ p = wt := by
  rcases pb_cases PowerSeries.constantCoeff v0 v0_inj p with he | h | ⟨_,_,q,hq,hn⟩
  · exact Or.inl he
  · obtain ⟨x,rfl⟩ := sex res res_surj p h
    rcases v_cases x with rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · exact False.elim (hn ((IsLocalRing.eq_maximalIdeal (ps_max K0)).trans (IsLocalRing.eq_maximalIdeal hq).symm).le)

noncomputable abbrev G := gl vres wres
noncomputable abbrev H := gl wres wres
noncomputable abbrev E := G × W
noncomputable def vG : G →+* V := glL vres wres
noncomputable def wG : G →+* W := glR vres wres
noncomputable def wH₁ : H →+* W := glL wres wres
noncomputable def wH₂ : H →+* W := glR wres wres
noncomputable def eG : E →+* G := RingHom.fst G W
noncomputable def eW : E →+* W := RingHom.snd G W
noncomputable def lE : E →+* V := vG.comp eG
noncomputable def uE : E →+* W := wG.comp eG
noncomputable def rE : E →+* V := res.comp eW
noncomputable def eK : E →+* K × K × K := (vK.comp lE).prod ((wK.comp uE).prod (wK.comp eW))
lemma eK_inj : Function.Injective eK := by
  intro x y h
  have h₀ := vK_inj (congrArg Prod.fst h)
  have h₁ := wK_inj (congrArg (fun z => z.2.1) h)
  have h₂ := wK_inj (congrArg (fun z => z.2.2) h)
  exact Prod.ext (Subtype.ext (Prod.ext h₀ h₁)) h₂
noncomputable def nest : H →+* E :=
  (((res.comp wH₂).prod wH₁).codRestrict G (fun x => (gl_mem vres wres _).2 ((gl_mem wres wres _).1 x.property).symm)).prod wH₂
lemma nest_inj : Function.Injective nest := by
  intro x y h
  exact Subtype.ext (Prod.ext (congrArg (fun z : E => z.1.val.2) h) (congrArg (fun z : E => z.2) h))
noncomputable def aK : H →+* K × K × K := eK.comp nest
lemma aK_inj : Function.Injective aK := eK_inj.comp nest_inj
noncomputable abbrev Dsub := pb evs eK.range
noncomputable abbrev Asub := pb evs aK.range
noncomputable abbrev D := Dsub
noncomputable abbrev A := Asub
noncomputable def dD : D →+* E := dec evs eK eK_inj
noncomputable def dA : A →+* H := dec evs aK aK_inj
lemma dD_surj : Function.Surjective dD := dec_surj _ _ _ evs_surj
lemma dA_surj : Function.Surjective dA := dec_surj _ _ _ evs_surj
lemma subAD : Asub ≤ Dsub := fun x hx => by
  obtain ⟨z,hz⟩ := hx
  exact ⟨nest z,hz⟩
noncomputable def iAD : A →+* D := Subring.inclusion subAD
lemma di (x : A) : dD (iAD x) = nest (dA x) := by
  apply eK_inj
  exact (dec_eval _ _ _ _).trans (dec_eval evs aK aK_inj x).symm
noncomputable def lD : D →+* V := lE.comp dD
noncomputable def rD : D →+* V := rE.comp dD
lemma iAD_range (x : D) : (∃ a : A, iAD a = x) ↔ lD x = rD x := by
  constructor
  · rintro ⟨a,rfl⟩
    change lE (dD (iAD a)) = rE (dD (iAD a))
    rw [di]; rfl
  · intro h
    let y := dD x
    have hy : lE y = rE y := h
    have hg : vres (lE y) = wres (uE y) := (gl_mem vres wres _).1 y.1.property
    let z : H := ⟨(uE y,eW y),(gl_mem wres wres _).2 (by rw [← hg,hy]; rfl)⟩
    have hzy : nest z = y := Prod.ext (Subtype.ext (Prod.ext hy.symm rfl)) rfl
    have hx : x.val ∈ Asub := ⟨z, by change eK (nest z) = evs x.val; rw [hzy]; exact dec_eval evs eK eK_inj x⟩
    exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
lemma diag_surj : Function.Surjective (lD.comp iAD) := by
  intro v
  obtain ⟨w,hw⟩ := res_surj v
  let z : H := ⟨(w,w), (gl_mem wres wres _).2 rfl⟩
  obtain ⟨a,ha⟩ := dA_surj z
  refine ⟨a,?_⟩
  change lE (dD (iAD a)) = v
  rw [di,ha]
  exact hw

lemma catA : OMA.S_mo_332659.IsCatenary A := by
  let L := comap dA ∘ comap wH₁
  let R := comap dA ∘ comap wH₂
  have hL : StrictMono L := (slt dA dA_surj).comp (slt wH₁ (glL_surj _ _ wres_surj))
  have hR : StrictMono R := (slt dA dA_surj).comp (slt wH₂ (glR_surj _ _ wres_surj))
  have hq : L wt = R wt := congrArg (comap dA) (gl_top wres wres)
  have ha : ⊥ < L ⊥ := pb_botlt _ _ _ evs_nonzero _
  have hb : ⊥ < R ⊥ := pb_botlt _ _ _ evs_nonzero _
  have hcross : ¬ L ⊥ ≤ R wm := fun h => (ne_of_lt wmt)
    (gl_crossR wres wres wres_surj _ _ ((sle dA dA_surj _ _).1 h))
  have hcross' : ¬ R ⊥ ≤ L wm := fun h => (ne_of_lt wmt)
    (gl_crossL wres wres wres_surj _ _ ((sle dA dA_surj _ _).1 h))
  intro p q hpq
  refine grid (L ⊥) (R ⊥) (L wm) (R wm) (L wt) ha hb (hL wlt) (hR wlt)
    (hL wmt) (hq ▸ hR wmt) hcross hcross' ?_ p q hpq
  intro x
  rcases pb_cases evs aK aK_inj x with he | hx | ⟨hm,hn,_⟩
  · exact Or.inl he
  · obtain ⟨y,rfl⟩ := sex dA dA_surj x hx
    rcases gl_cover wres wres wres_surj wres_surj y with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · change L z = ⊥ ∨ L z = L ⊥ ∨ _
      rcases w_cases z with rfl|rfl|rfl <;> tauto
    · rcases w_cases z with rfl|rfl|rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq.symm)))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fun y hy => hy.ne (max_no hm hy.le), ?_⟩)))))
    intro y hy
    rcases pb_cases evs aK aK_inj y with e|hk|⟨hymax,_,_⟩
    · exact e
    · exact (hn (hk.trans hy.le)).elim
    · exact (hy.ne (max_no hymax hy.le)).elim

noncomputable def dl (p : PrimeSpectrum V) : PrimeSpectrum D := comap dD (comap eG (comap vG p))
noncomputable def dr (p : PrimeSpectrum W) : PrimeSpectrum D := comap dD (comap eG (comap wG p))
noncomputable def dq : PrimeSpectrum D := dl vt
lemma dk : dq = dr wt := congrArg (comap dD ∘ comap eG) (gl_top vres wres)
lemma eG_surj : Function.Surjective eG := fun x => ⟨(x,0),rfl⟩
lemma dl_mono : StrictMono dl := ((slt dD dD_surj).comp (slt eG eG_surj)).comp (slt vG (glL_surj _ _ wres_surj))
lemma dr_mono : StrictMono dr := ((slt dD dD_surj).comp (slt eG eG_surj)).comp (slt wG (glR_surj _ _ vres_surj))
lemma dl_pos (p : PrimeSpectrum V) : ⊥ < dl p := pb_botlt _ _ _ evs_nonzero _
lemma dr_pos (p : PrimeSpectrum W) : ⊥ < dr p := pb_botlt _ _ _ evs_nonzero _
lemma dl_cross {p : PrimeSpectrum V} {q : PrimeSpectrum W} (h : dl p ≤ dr q) : q = wt :=
  gl_crossR vres wres wres_surj _ _ ((sle eG eG_surj _ _).1 ((sle dD dD_surj _ _).1 h))
lemma dr_cross {p : PrimeSpectrum V} {q : PrimeSpectrum W} (h : dr q ≤ dl p) : p = vt :=
  gl_crossL vres wres vres_surj _ _ ((sle eG eG_surj _ _).1 ((sle dD dD_surj _ _).1 h))

lemma prod_cover {U V : Type*} [CommRing U] [CommRing V] (p : PrimeSpectrum (U × V)) :
    (∃ x, comap (RingHom.fst U V) x = p) ∨ (∃ x, comap (RingHom.snd U V) x = p) := by
  have h := (primeSpectrumProd U V).symm_apply_apply p
  cases he : (primeSpectrumProd U V) p with
  | inl x =>
    rw [he] at h
    left; refine ⟨x, ?_⟩; rw [← h]
    apply PrimeSpectrum.ext
    rw [primeSpectrumProd_symm_inl_asIdeal]
    ext z
    change z.1 ∈ x.asIdeal ↔ z.1 ∈ x.asIdeal ∧ z.2 ∈ (⊤ : Ideal V)
    simp
  | inr y =>
    rw [he] at h
    right; refine ⟨y, ?_⟩; rw [← h]
    apply PrimeSpectrum.ext
    rw [primeSpectrumProd_symm_inr_asIdeal]
    ext z
    change z.2 ∈ y.asIdeal ↔ z.1 ∈ (⊤ : Ideal U) ∧ z.2 ∈ y.asIdeal
    simp

lemma dq_cases (p : PrimeSpectrum D) (hp : p ≤ dq) :
    p = ⊥ ∨ p = dl ⊥ ∨ p = dr ⊥ ∨ p = dr wm ∨ p = dq := by
  rcases pb_cases evs eK eK_inj p with he | h | ⟨hm,_,_⟩
  · exact Or.inl he
  · obtain ⟨y,rfl⟩ := sex dD dD_surj p h
    rcases prod_cover y with ⟨z,rfl⟩|⟨z,rfl⟩
    · rcases gl_cover vres wres vres_surj wres_surj z with ⟨x,rfl⟩|⟨x,rfl⟩
      · change dl x = ⊥ ∨ _
        rcases v_cases x with rfl|rfl <;> first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · change dr x = ⊥ ∨ _
        rcases w_cases x with rfl|rfl|rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr dk.symm)))
    · have hz := (sle dD dD_surj _ _).1 hp
      have hf : ((1,0) : E) ∈ (comap eW z).asIdeal := z.asIdeal.zero_mem
      exact False.elim ((Ideal.ne_top_iff_one _).1 (comap vG vt).isPrime.ne_top (hz hf))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (max_no hm hp))))

noncomputable abbrev B := Localization dq.asIdeal.primeCompl
lemma noncatB (h : OMA.S_mo_332659.IsCatenary B) : False := by
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso B dq.asIdeal
  let lift (x : PrimeSpectrum D) (hx : x ≤ dq) : PrimeSpectrum B := e.symm ⟨x,hx⟩
  have hLa : dl (⊥ : PrimeSpectrum V) < dq := dl_mono vlt
  have hRc : dr wm < dq := dk.symm ▸ dr_mono wmt
  have hRb : dr (⊥ : PrimeSpectrum W) < dr wm := dr_mono wlt
  let o := lift (⊥ : PrimeSpectrum D) bot_le
  let a := lift (dl ⊥) hLa.le
  let b := lift (dr ⊥) (hRb.trans hRc).le
  let c := lift (dr wm) hRc.le
  let q := lift dq le_rfl
  have hoa : o < a := e.symm.strictMono (dl_pos _)
  have hob : o < b := e.symm.strictMono (dr_pos _)
  refine short_long o a b c q hoa hob (e.symm.strictMono hLa) (e.symm.strictMono hRb)
    (e.symm.strictMono hRc) ?_ ?_ ?_ ?_ ?_ (h o q (hoa.trans (e.symm.strictMono hLa)))
  · exact fun h => (ne_of_lt (wlt.trans wmt)) (dl_cross (e.symm.le_iff_le.1 h))
  · exact fun h => (ne_of_lt vlt) (dr_cross (e.symm.le_iff_le.1 h))
  · exact fun h => (ne_of_lt wmt) (dl_cross (e.symm.le_iff_le.1 h))
  · exact fun h => (ne_of_lt vlt) (dr_cross (e.symm.le_iff_le.1 h))
  · intro x _ _
    rcases dq_cases (e x).val (e x).property with hx|hx|hx|hx|hx
    · exact Or.inl (e.injective (by simpa [o,lift] using Subtype.ext hx))
    · exact Or.inr (Or.inl (e.injective (by simpa [a,lift] using Subtype.ext hx)))
    · exact Or.inr (Or.inr (Or.inl (e.injective (by simpa [b,lift] using Subtype.ext hx))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (e.injective (by simpa [c,lift] using Subtype.ext hx)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (e.injective (by simpa [q,lift] using Subtype.ext hx)))))

lemma epiAB {Z : Type*} [CommRing Z] (g h : B →+* Z)
    (hh : g.comp ((algebraMap D B).comp iAD) = h.comp ((algebraMap D B).comp iAD)) : g = h := by
  obtain ⟨t,ht⟩ := dD_surj ((1,0) : E)
  have hl : lD t = 1 := by change lE (dD t) = 1; rw [ht]; rfl
  have hr : rD t = 0 := by change rE (dD t) = 0; rw [ht]; exact map_zero res
  have htm : t ∈ dq.asIdeal.primeCompl := by
    change vres (lD t) ∉ (⊥ : PrimeSpectrum ℚ).asIdeal
    rw [hl,map_one,PrimeSpectrum.asIdeal_bot,Ideal.mem_bot]
    exact one_ne_zero
  exact pinching iAD lD rD iAD_range diag_surj t hl hr _ htm g h hh

lemma cat_iso {R S : Type*} [CommRing R] [CommRing S] (f : R ≃+* S)
    (h : OMA.S_mo_332659.IsCatenary S) : OMA.S_mo_332659.IsCatenary R := by
  let e := comapEquiv f
  intro p q hpq
  obtain ⟨n,hn⟩ := h (e p) (e q) (e.strictMono hpq)
  let i : Icc p q ≃o Icc (e p) (e q) := {
    toFun := fun x => ⟨e x.val,e.monotone x.property.1,e.monotone x.property.2⟩
    invFun := fun x => ⟨e.symm x.val,e.le_iff_le.1 (by simpa using x.property.1),e.le_iff_le.1 (by simpa using x.property.2)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
    map_rel_iff' := e.le_iff_le }
  refine ⟨n,fun s hs => ?_⟩
  have ht := hn (i '' s) (IsMaxChain.image i hs)
  exact ⟨ht.1.of_finite_image i.injective.injOn, i.injective.injOn.ncard_image ▸ ht.2⟩

lemma lift_epi {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : ∀ (Z : Type u) [CommRing Z] (g h : B →+* Z), g.comp f = h.comp f → g = h) :
    Epi (CommRingCat.ofHom (f.ulift : ULift.{u} A →+* ULift.{u} B)) := by
  constructor
  intro Z g h hgh
  have he : g.hom.comp (ULift.ringEquiv.symm.toRingHom) = h.hom.comp (ULift.ringEquiv.symm.toRingHom) := by
    apply hf Z
    ext x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hgh) (ULift.up x)
  ext x
  exact DFunLike.congr_fun he x.down

end OMA.CatAux

open OMA.CatAux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332659.main) := by
  intro h
  let f := (algebraMap D B).comp iAD
  exact noncatB (cat_iso ULift.ringEquiv.symm
    (h (CommRingCat.of (ULift ↥A)) (CommRingCat.of (ULift B)) (CommRingCat.ofHom f.ulift)
      (cat_iso ULift.ringEquiv catA) (lift_epi f (fun _ _ => epiAB))))
