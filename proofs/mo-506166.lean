import OMAStatements.S_mo_506166

namespace OMA.Mo506166

universe u
abbrev G := ℤ × ℤ × ℤ
abbrev L := ℤ ×ₗ (ℤ ×ₗ ℤ)

def ok (a b c : ℤ) : Prop :=
  (c = 0 ∧ 0 ≤ a ∧ 0 ≤ b) ∨ (2 ≤ c ∧ (4 ≤ c ∨ 0 ≤ a ∨ 0 ≤ b))

def S : AddSubmonoid G where
  carrier := {p | ok p.1 p.2.1 p.2.2}
  zero_mem' := by simp [ok]
  add_mem' := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    change ok a b c → ok d e f → ok (a+d) (b+e) (c+f)
    unfold ok
    omega

abbrev F := ULift.{u} (ZMod 2)
abbrev R := AddMonoidAlgebra F.{u} S

def emb : S →+ L where
  toFun p := toLex (p.val.1, toLex (p.val.2.1, p.val.2.2))
  map_zero' := rfl
  map_add' _ _ := rfl

lemma emb_inj : Function.Injective emb := by
  rintro ⟨⟨a,b,c⟩,ha⟩ ⟨⟨d,e,f⟩,hd⟩ h
  exact Subtype.ext h

instance : IsDomain R.{u} := by
  let f := AddMonoidAlgebra.mapDomainRingHom F.{u} emb
  exact Function.Injective.isDomain f (AddMonoidAlgebra.mapDomain_injective emb_inj)

def pa : S := ⟨(1,0,0), by change ok 1 0 0; simp [ok]⟩
def pb : S := ⟨(0,1,0), by change ok 0 1 0; simp [ok]⟩
def pc : S := ⟨(0,0,2), by change ok 0 0 2; norm_num [ok]⟩
def pd : S := ⟨(0,0,3), by change ok 0 0 3; norm_num [ok]⟩

lemma split (p : S) (hn : p ≠ 0) : (∃ q : S, p = pa + q) ∨ (∃ q : S, p = pb + q) := by
  rcases p with ⟨⟨a,b,c⟩, h⟩
  change ok a b c at h
  have hz : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
    rintro ⟨rfl,rfl,rfl⟩
    exact hn rfl
  have hm : ok (a-1) b c ∨ ok a (b-1) c := by
    unfold ok at *
    omega
  rcases hm with ha | hb
  · left
    refine ⟨⟨(a-1,b,c), ha⟩, Subtype.ext ?_⟩
    apply Prod.ext
    · change a = 1+(a-1); omega
    · change (b,c) = (0+b,0+c); simp
  · right
    refine ⟨⟨(a,b-1,c), hb⟩, Subtype.ext ?_⟩
    apply Prod.ext
    · change a = 0+a; simp
    · apply Prod.ext
      · change b = 1+(b-1); omega
      · change c = 0+c; simp

open AddMonoidAlgebra

abbrev sp (p : S) [h : Semiring R.{u}] : @Ideal R.{u} h :=
  @Ideal.span R.{u} h ({single p (1 : F.{u})} : Set R.{u})

lemma single_mem (p q : S) (r : F.{u}) : single (p+q) r ∈ sp p := by
  apply Ideal.mem_span_singleton.mpr
  exact ⟨single q r, by simp⟩

lemma mem_sum (p : S) (hp : p ≠ 0) (r : F.{u}) : single p r ∈ sp pa ⊔ sp pb := by
  rcases split p hp with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · exact (le_sup_left : sp pa ≤ sp pa ⊔ sp pb) (single_mem pa q r)
  · exact (le_sup_right : sp pb ≤ sp pa ⊔ sp pb) (single_mem pb q r)

lemma upper : Cardinal.mk (R.{u} ⧸ ((sp pa : Ideal R.{u}) ⊔ sp pb)) ≤ 2 := by
  let f := Ideal.Quotient.mk (sp pa ⊔ sp pb : Ideal R.{u})
  have h : Function.Surjective (fun r : F.{u} => f (single 0 r)) := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    change ∃ r : F.{u}, f (single 0 r) = f x
    rw [← ofCoeff_coeff x]
    induction x.coeff using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | single p r =>
      rw [ofCoeff_single]
      by_cases hp : p = 0
      · subst p; exact ⟨r,rfl⟩
      · have hz : f (single p r) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sum p hp r)
        exact ⟨0, by simp [hz]⟩
    | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b, by rw [single_add, map_add, ha, hb, ofCoeff_add, map_add]⟩
  calc
    _ ≤ Cardinal.mk F.{u} := Cardinal.mk_le_of_surjective h
    _ = 2 := by rw [Cardinal.mk_fintype]; norm_num

lemma in_both (z : ℤ) (hz : 2 ≤ z) (r : F.{u}) :
    single (⟨(0,0,z), by change ok 0 0 z; exact Or.inr ⟨hz, by simp⟩⟩ : S) r ∈ sp pa ⊓ sp pb := by
  let qa : S := ⟨(-1,0,z), by change ok (-1) 0 z; exact Or.inr ⟨hz, by simp⟩⟩
  let qb : S := ⟨(0,-1,z), by change ok 0 (-1) z; exact Or.inr ⟨hz, by simp⟩⟩
  constructor
  · have e : pa + qa = (⟨(0,0,z), Or.inr ⟨hz, by simp⟩⟩ : S) := by
      apply Subtype.ext
      change ((1+(-1),0+0,0+z) : G) = (0,0,z)
      simp
    rw [← e]
    exact single_mem pa qa r
  · have e : pb + qb = (⟨(0,0,z), Or.inr ⟨hz, by simp⟩⟩ : S) := by
      apply Subtype.ext
      change ((0+0,1+(-1),0+z) : G) = (0,0,z)
      simp
    rw [← e]
    exact single_mem pb qb r

lemma no_shift (z : ℤ) (hz : z = 2 ∨ z = 3) (q : S) (p : S) (hp : p.val = (0,0,z)) :
    (pa + pb) + q ≠ p := by
  rcases q with ⟨⟨a,b,c⟩, h⟩
  change ok a b c at h
  intro e
  have he : ((1+a,1+b,c) : G) = (0,0,z) := calc
    _ = ((pa + pb) + (⟨(a,b,c), h⟩ : S)).val := by
      change ((1+a,1+b,c) : G) = ((1+0+a,0+1+b,0+0+c) : G)
      simp
    _ = _ := (congrArg Subtype.val e).trans hp
  simp only [Prod.mk.injEq] at he
  unfold ok at h
  omega

lemma vanish (x : R.{u}) (hx : x ∈ sp pa * sp pb) (p : S) (hp : p = pc ∨ p = pd) :
    x.coeff p = 0 := by
  have hh : x ∈ sp (pa+pb) := by
    simpa only [sp, Ideal.span_singleton_mul_span_singleton, single_mul_single, mul_one] using hx
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hh
  refine coeff_single_mul_of_forall_add_ne _ _ (fun q => ?_)
  rcases hp with rfl | rfl
  · exact no_shift 2 (Or.inl rfl) q pc rfl
  · exact no_shift 3 (Or.inr rfl) q pd rfl

abbrev Q {A : Type*} [CommRing A] (I J : Ideal A) :=
  let K := I ⊓ J
  ↥K ⧸ Submodule.comap (Submodule.subtype K) (I * J : Ideal A)

def qmk {A : Type*} [CommRing A] (I J : Ideal A) (x : ↥(I ⊓ J)) : Q I J :=
  Submodule.Quotient.mk x

lemma qmk_sub_mem {A : Type*} [CommRing A] (I J : Ideal A) {x y : ↥(I ⊓ J)}
    (h : qmk I J x = qmk I J y) : x.val - y.val ∈ I * J :=
  (Submodule.Quotient.eq (Submodule.comap (Submodule.subtype (I ⊓ J)) (I * J : Ideal A))).mp h

lemma pc_ne_pd : pc ≠ pd := by
  intro e
  have he := congrArg (fun p : S => p.val.2.2) e
  change (2 : ℤ) = 3 at he
  norm_num at he

lemma lower : 4 ≤ Cardinal.mk (Q (sp pa : Ideal R.{u}) (sp pb)) := by
  classical
  let rep (r : F.{u} × F.{u}) : ↥((sp pa : Ideal R.{u}) ⊓ sp pb) :=
    ⟨single pc r.1 + single pd r.2, (sp pa ⊓ sp pb : Ideal R.{u}).add_mem
      (in_both 2 (by norm_num) r.1) (in_both 3 (by norm_num) r.2)⟩
  have hi : Function.Injective (fun r : F.{u} × F.{u} => qmk (sp pa) (sp pb) (rep r)) := by
    intro x y h
    have hm := qmk_sub_mem (sp pa) (sp pb) h
    have hc := vanish _ hm pc (Or.inl rfl)
    have hd := vanish _ hm pd (Or.inr rfl)
    apply Prod.ext <;> apply sub_eq_zero.mp
    · simpa only [rep, coeff_sub, coeff_add, Finsupp.add_apply, Finsupp.sub_apply,
        coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne pc_ne_pd,
        Finsupp.single_eq_of_ne (Ne.symm pc_ne_pd), add_zero, zero_add] using hc
    · simpa only [rep, coeff_sub, coeff_add, Finsupp.add_apply, Finsupp.sub_apply,
        coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne pc_ne_pd,
        Finsupp.single_eq_of_ne (Ne.symm pc_ne_pd), add_zero, zero_add] using hd
  calc
    4 = Cardinal.mk (F.{u} × F.{u}) := by rw [Cardinal.mk_fintype]; norm_num
    _ ≤ _ := Cardinal.mk_le_of_injective hi

lemma gen_ne_zero (p : S) : (single p (1 : F.{u}) : R.{u}) ≠ 0 := by
  intro h
  have e := congrArg (fun x : R.{u} => x.coeff p) h
  simp at e

lemma bad : ¬ (4 : Cardinal.{u}) ≤ 2 := by norm_num

end OMA.Mo506166

open OMA.Mo506166 AddMonoidAlgebra in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506166.main) := by
  intro h
  have hh := h R (single pa 1) (single pb 1) (gen_ne_zero pa) (gen_ne_zero pb)
  exact bad (lower.trans (hh.trans upper))
