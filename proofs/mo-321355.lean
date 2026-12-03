import OMAStatements.S_mo_321355

open scoped BigOperators
open OMA.S_mo_321355
namespace Work

abbrev PS := PowerSeries (Polynomial ℕ)
abbrev Fiber {α : Type} (g : α → ℕ) (t : ℕ) := {a : α // g a = t}

noncomputable def gf {α : Type} (g d : α → ℕ) [∀ t, Finite (Fiber g t)] : PS := by
  classical
  exact PowerSeries.mk fun t =>
    letI := Fintype.ofFinite (Fiber g t)
    ∑ a : Fiber g t, Polynomial.monomial (d a.val) 1

lemma coeff_gf {α : Type} (g d : α → ℕ) [∀ t, Finite (Fiber g t)] (t : ℕ) :
    PowerSeries.coeff t (gf g d) =
      @Finset.sum (Fiber g t) _ _ (@Finset.univ _ (Fintype.ofFinite _))
        (fun a => Polynomial.monomial (d a.val) 1) := PowerSeries.coeff_mk _ _

lemma gf_congr {α β : Type} (g d : α → ℕ) (g' d' : β → ℕ)
    [∀ t, Finite (Fiber g t)] [∀ t, Finite (Fiber g' t)] (e : α ≃ β)
    (hg : ∀ a, g a = g' (e a)) (hd : ∀ a, d a = d' (e a)) : gf g d = gf g' d' := by
  ext t : 1
  rw [coeff_gf, coeff_gf]
  letI := Fintype.ofFinite (Fiber g t)
  letI := Fintype.ofFinite (Fiber g' t)
  exact Fintype.sum_equiv (e.subtypeEquiv fun a => (hg a) ▸ Iff.rfl) _ _ (fun a => by simp [hd a.val])

lemma gf_card {α : Type} (g d : α → ℕ) [∀ t, Finite (Fiber g t)] (t k : ℕ) :
    Polynomial.coeff (PowerSeries.coeff t (gf g d)) k =
      Nat.card {a : α // g a = t ∧ d a = k} := by
  classical
  rw [coeff_gf, Polynomial.finsetSum_coeff]
  letI := Fintype.ofFinite (Fiber g t)
  let e : {a : Fiber g t // d a.val = k} ≃ {a : α // g a = t ∧ d a = k} :=
    ⟨fun a => ⟨a.val.val, a.val.property, a.property⟩,
      fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Polynomial.coeff_monomial, eq_comm]

def pairFiber {α β : Type} (g : α → ℕ) (g' : β → ℕ) (t : ℕ) :
    Fiber (fun x : α × β => g x.1 + g' x.2) t ≃
    Σ i : {ij : ℕ × ℕ // ij ∈ Finset.HasAntidiagonal.antidiagonal t}, Fiber g i.val.1 × Fiber g' i.val.2 :=
    ⟨fun x => ⟨⟨(g x.val.1, g' x.val.2), Finset.HasAntidiagonal.mem_antidiagonal.mpr x.property⟩,
        ⟨x.val.1, rfl⟩, ⟨x.val.2, rfl⟩⟩,
      fun ⟨i, a, b⟩ => ⟨(a.val, b.val), by
        change g a.val + g' b.val = t
        rw [a.property, b.property]
        exact Finset.HasAntidiagonal.mem_antidiagonal.mp i.property⟩,
      fun _ => rfl,
      by rintro ⟨⟨⟨i,j⟩, hij⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩; change g a = i at ha; change g' b = j at hb; subst i; subst j; rfl⟩

lemma finite_pair {α β : Type} (g : α → ℕ) (g' : β → ℕ)
    [∀ t, Finite (Fiber g t)] [∀ t, Finite (Fiber g' t)] (t : ℕ) :
    Finite (Fiber (fun x : α × β => g x.1 + g' x.2) t) :=
  Finite.of_equiv _ (pairFiber g g' t).symm

lemma gf_mul {α β : Type} (g d : α → ℕ) (g' d' : β → ℕ)
    [∀ t, Finite (Fiber g t)] [∀ t, Finite (Fiber g' t)] :
    @gf (α × β) (fun x => g x.1 + g' x.2) (fun x => d x.1 + d' x.2) (finite_pair g g') = gf g d * gf g' d' := by
  classical
  ext t : 1
  rw [PowerSeries.coeff_mul]
  simp only [coeff_gf]
  let T := {ij : ℕ × ℕ // ij ∈ Finset.HasAntidiagonal.antidiagonal t}
  letI := @Fintype.ofFinite (Fiber (fun x : α × β => g x.1 + g' x.2) t) (finite_pair g g' t)
  letI (i : T) := Fintype.ofFinite (Fiber g i.val.1)
  letI (i : T) := Fintype.ofFinite (Fiber g' i.val.2)
  let F (i : ℕ × ℕ) : Polynomial ℕ :=
    letI := Fintype.ofFinite (Fiber g i.1)
    letI := Fintype.ofFinite (Fiber g' i.2)
    ∑ a : Fiber g i.1, ∑ b : Fiber g' i.2, Polynomial.monomial (d a.val + d' b.val) 1
  calc
    _ = ∑ x : (Σ i : T, Fiber g i.val.1 × Fiber g' i.val.2),
        Polynomial.monomial (d x.2.1.val + d' x.2.2.val) 1 :=
      Fintype.sum_equiv (pairFiber g g' t) _ _ (fun _ => rfl)
    _ = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal t, F i := by
      rw [Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type]
      exact (Finset.sum_subtype (Finset.HasAntidiagonal.antidiagonal t) (fun _ => Iff.rfl) F).symm
    _ = _ := by
      dsimp [F]
      simp only [Finset.sum_mul, Finset.mul_sum, Polynomial.monomial_mul_monomial, mul_one]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

abbrev Slots (q : ℕ) := {l : List ℕ // l.length = q}

instance finite_slots (q t : ℕ) : Finite (Fiber (fun l : Slots q => l.val.sum) t) := by
  apply Finite.of_injective (β := Fin q → Fin (t+1))
    (fun l i => ⟨l.val.val[i.val]'(by rw [l.val.property]; exact i.isLt), by
      have hh : l.val.val[i.val]'(by rw [l.val.property]; exact i.isLt) ∈ l.val.val := List.getElem_mem _
      have h := List.single_le_sum (fun x _ => Nat.zero_le x) _ hh
      have ht : l.val.val.sum = t := l.property
      omega⟩)
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  apply List.ext_getElem
  · rw [a.val.property, b.val.property]
  · intro i hi hj
    have hiq : i < q := a.val.property ▸ hi
    exact congrArg Fin.val (congrFun h ⟨i, hiq⟩)

def slotsCons (q : ℕ) : Slots (q+1) ≃ ℕ × Slots q where
  toFun x := (x.val.headD 0, ⟨x.val.tail, by simp [List.length_tail, x.property]⟩)
  invFun x := ⟨x.1 :: x.2.val, by simp [x.2.property]⟩
  left_inv := by
    rintro ⟨l,h⟩
    cases l with
    | nil => simp at h
    | cons u l => rfl
  right_inv := by rintro ⟨u,l⟩; rfl

abbrev Bundle (s : Finset ℤ) (q : ℤ → ℕ) :=
  {l : ℤ → List ℕ // ∀ a, (l a).length = if a ∈ s then q a else 0}

def bsum (s : Finset ℤ) (q : ℤ → ℕ) (f : ℤ → List ℕ → ℕ) (l : Bundle s q) : ℕ :=
  ∑ a ∈ s, f a (l.val a)

instance finite_bundle (s : Finset ℤ) (q : ℤ → ℕ) (t : ℕ) :
    Finite (Fiber (bsum s q (fun _ l => l.sum)) t) := by
  classical
  let L := fun l : Fiber (bsum s q (fun _ l => l.sum)) t => l.val.val
  have le : ∀ l (a : s), (L l a.val).length = q a.val := fun l a => by
    dsimp [L]; rw [l.val.property, if_pos a.property]
  apply Finite.of_injective (β := (a : s) → Fin (q a.val) → Fin (t+1))
    (fun l a i => ⟨(L l a.val)[i.val]'(by rw [le]; exact i.isLt), by
      have hh : (L l a.val)[i.val]'(by rw [le]; exact i.isLt) ∈ L l a.val := List.getElem_mem _
      have h := List.single_le_sum (fun x _ => Nat.zero_le x) _ hh
      have h' : (L l a.val).sum ≤ bsum s q (fun _ l => l.sum) l.val :=
        Finset.single_le_sum (f := fun a => (L l a).sum) (fun _ _ => Nat.zero_le _) a.property
      rw [l.property] at h'
      omega⟩)
  intro l l' h
  apply Subtype.ext; apply Subtype.ext
  funext a
  by_cases ha : a ∈ s
  · change L l a = L l' a
    apply List.ext_getElem
    · rw [le l ⟨a,ha⟩, le l' ⟨a,ha⟩]
    · intro i hi hj
      have hiq : i < q a := le l ⟨a,ha⟩ ▸ hi
      exact congrArg Fin.val (congrFun (congrFun h ⟨a,ha⟩) ⟨i,hiq⟩)
  · have h₁ := l.val.property a
    have h₂ := l'.val.property a
    rw [if_neg ha, List.length_eq_zero_iff] at h₁ h₂
    rw [h₁,h₂]

def bundleSplit (s : Finset ℤ) (q : ℤ → ℕ) (a : ℤ) (ha : a ∉ s) :
    Bundle (insert a s) q ≃ Slots (q a) × Bundle s q where
  toFun l := (⟨l.val a, by rw [l.property, if_pos (Finset.mem_insert_self _ _)]⟩,
    ⟨fun b => if b = a then [] else l.val b, by
      intro b; by_cases h : b=a
      · subst b; simp [ha]
      · simp [h, l.property, Finset.mem_insert]⟩)
  invFun x := ⟨Function.update x.2.val a x.1.val, by
    intro b; by_cases h : b=a
    · subst b; simp [x.1.property]
    · simp [h, x.2.property, Finset.mem_insert]⟩
  left_inv := by
    intro x; apply Subtype.ext; funext b
    by_cases h : b=a
    · subst b; simp
    · simp [h]
  right_inv := by
    intro x; apply Prod.ext
    · apply Subtype.ext; simp
    · apply Subtype.ext; funext b
      by_cases h : b=a
      · subst b; have he := x.2.property a
        rw [if_neg ha, List.length_eq_zero_iff] at he
        simpa using he.symm
      · simp [h]

lemma bsum_split (s : Finset ℤ) (q : ℤ → ℕ) (a : ℤ) (ha : a ∉ s)
    (f : ℤ → List ℕ → ℕ) (l : Bundle (insert a s) q) :
    bsum (insert a s) q f l = f a (bundleSplit s q a ha l).1.val + bsum s q f (bundleSplit s q a ha l).2 := by
  unfold bsum
  rw [Finset.sum_insert ha]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  have h : b ≠ a := fun e => ha (e ▸ hb)
  simp [bundleSplit, h]

lemma gf_bundle (s : Finset ℤ) (q : ℤ → ℕ) (f : ℤ → List ℕ → ℕ) :
    gf (bsum s q (fun _ l => l.sum)) (bsum s q f) =
      ∏ a ∈ s, gf (fun l : Slots (q a) => l.val.sum) (fun l => f a l.val) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    ext t : 1
    rw [coeff_gf, PowerSeries.coeff_one]
    let T := Fiber (bsum ∅ q (fun _ l => l.sum)) t
    letI := Fintype.ofFinite T
    by_cases h : t = 0
    · have z : T := ⟨⟨fun _ => [], by simp⟩, by simp [bsum, h]⟩
      letI : Subsingleton T := ⟨fun x y => by
        apply Subtype.ext; apply Subtype.ext; funext a
        have hx : x.val.val a = [] := List.length_eq_zero_iff.mp (by simpa using x.val.property a)
        have hy : y.val.val a = [] := List.length_eq_zero_iff.mp (by simpa using y.val.property a)
        exact hx.trans hy.symm⟩
      change (∑ x : T, Polynomial.monomial (bsum ∅ q f x.val) (1 : ℕ)) = _
      rw [Fintype.sum_subsingleton _ z]
      simp [bsum, h]
    · letI : IsEmpty T := ⟨fun x => h (by simpa [bsum] using x.property.symm)⟩
      change (∑ x : T, Polynomial.monomial (bsum ∅ q f x.val) (1 : ℕ)) = _
      simp [h]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, ← gf_mul]
    letI := finite_pair (fun l : Slots (q a) => l.val.sum) (bsum s q (fun _ l => l.sum))
    exact gf_congr (bsum (insert a s) q (fun _ l => l.sum)) (bsum (insert a s) q f)
      (fun x : Slots (q a) × Bundle s q => x.1.val.sum + bsum s q (fun _ l => l.sum) x.2)
      (fun x => f a x.1.val + bsum s q f x.2) (bundleSplit s q a ha)
      (bsum_split s q a ha _) (bsum_split s q a ha _)

abbrev Bags (ps : List ℤ) := {l : ℤ → List ℕ // ∀ a, (l a).length = ps.count a}

def bag (p : ℤ) (u : ℕ) (l : ℤ → List ℕ) : ℤ → List ℕ :=
  fun a => if a = p then u :: l a else l a

def unbag (p : ℤ) (l : ℤ → List ℕ) : ℤ → List ℕ :=
  fun a => if a = p then (l a).tail else l a

def bagCons (p : ℤ) (ps : List ℤ) : ℕ × Bags ps ≃ Bags (p::ps) where
  toFun x := ⟨bag p x.1 x.2.val, by
    intro a
    by_cases h : a = p
    · subst a; simp [bag, x.2.property]
    · simp [bag, x.2.property, h, Ne.symm h]⟩
  invFun x := ((x.val p).headD 0, ⟨unbag p x.val, by
    intro a; by_cases h : a = p
    · subst a; simp [unbag, List.length_tail, x.property]
    · simpa [unbag, List.count_cons, h, Ne.symm h] using x.property a⟩)
  left_inv := by
    rintro ⟨u,l⟩
    apply Prod.ext
    · simp [bag]
    · apply Subtype.ext; funext a; by_cases h : a = p <;> simp [unbag, bag, h]
  right_inv := by
    intro l
    apply Subtype.ext; funext a; by_cases h : a = p
    · subst a
      have hl : l.val p ≠ [] := by
        intro e; have h := l.property p; simp [e] at h
      cases e : l.val p with
      | nil => contradiction
      | cons u s => simp [bag, unbag, e]
    · simp [bag, unbag, h]

def arrange : (ps : List ℤ) → Slots ps.length ≃ Bags ps
  | [] => ⟨fun _ => ⟨fun _ => [], by simp⟩, fun _ => ⟨[], rfl⟩,
    fun x => Subtype.ext (List.length_eq_zero_iff.mp x.property).symm,
    fun x => Subtype.ext (funext fun a => (List.length_eq_zero_iff.mp (by simpa using x.property a)).symm)⟩
  | p::ps => (slotsCons ps.length).trans ((Equiv.prodCongr (Equiv.refl ℕ) (arrange ps)).trans (bagCons p ps))

def G (ps : List ℤ) (l : Bags ps) : ℕ := ∑ a ∈ ps.toFinset, (l.val a).sum

def flag (n v : ℕ) : ℕ := if v % n = 0 then 1 else 0

def ld (n : ℕ) (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | u::l => flag n v + ((v+u)/n-v/n) + ld n (v+u) l

def D (n : ℕ) (v : ℤ → ℕ) (ps : List ℤ) (l : Bags ps) : ℕ :=
  ∑ a ∈ ps.toFinset, ld n (v a) (l.val a)

def upd (v : ℤ → ℕ) (p : ℤ) (u : ℕ) : ℤ → ℕ := fun a => if a = p then v a + u else v a

lemma sum_bag (p : ℤ) (u : ℕ) (ps : List ℤ) (l : ℤ → List ℕ) (h : ℤ → List ℕ → ℕ) :
    (∑ a ∈ (p::ps).toFinset, h a (bag p u l a)) =
       h p (u::l p) + ∑ a ∈ ps.toFinset.erase p, h a (l a) := by
  have he : (p::ps).toFinset = insert p (ps.toFinset.erase p) := by
    ext a; by_cases h : a=p <;> simp [h, Finset.mem_insert]
  rw [he, Finset.sum_insert (Finset.notMem_erase _ _)]
  simp only [bag]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  simp [(Finset.mem_erase.mp ha).1]

lemma sum_old (p : ℤ) (ps : List ℤ) (l : Bags ps) (h : ℤ → List ℕ → ℕ) (h0 : h p [] = 0) :
    (∑ a ∈ ps.toFinset, h a (l.val a)) = h p (l.val p) + ∑ a ∈ ps.toFinset.erase p, h a (l.val a) := by
  by_cases hp : p ∈ ps.toFinset
  · exact (Finset.add_sum_erase _ _ hp).symm
  · have hh : l.val p = [] := by
      apply List.length_eq_zero_iff.mp
      rw [l.property, List.count_eq_zero]
      simpa using hp
    simp [Finset.erase_eq_of_notMem hp, hh, h0]

lemma G_cons (p : ℤ) (u : ℕ) (ps : List ℤ) (l : Bags ps) :
    G (p::ps) (bagCons p ps (u,l)) = u + G ps l := by
  unfold G
  change (∑ a ∈ (p::ps).toFinset, (bag p u l.val a).sum) = _
  rw [sum_bag, sum_old p ps l (fun _ ls => ls.sum) rfl]
  simp [add_assoc]

lemma D_cons (n : ℕ) (v : ℤ → ℕ) (p : ℤ) (u : ℕ) (ps : List ℤ) (l : Bags ps) :
    D n v (p::ps) (bagCons p ps (u,l)) =
      flag n (v p) + ((v p+u)/n-v p/n) + D n (upd v p u) ps l := by
  unfold D
  change (∑ a ∈ (p::ps).toFinset, ld n (v a) (bag p u l.val a)) = _
  rw [sum_bag, sum_old p ps l (fun a ls => ld n (upd v p u a) ls) rfl]
  simp only [ld, upd, add_assoc]
  congr 3
  apply Finset.sum_congr rfl
  intro a ha
  simp [(Finset.mem_erase.mp ha).1]

lemma G_arrange (ps : List ℤ) (l : Slots ps.length) : G ps (arrange ps l) = l.val.sum := by
  induction ps with
  | nil => simp [G, List.length_eq_zero_iff.mp l.property]
  | cons p ps ih =>
    obtain ⟨l, hl⟩ := l
    cases l with
    | nil => simp at hl
    | cons u l =>
      have h : l.length = ps.length := Nat.succ.inj hl
      change G (p::ps) (bagCons p ps (u, arrange ps ⟨l,h⟩)) = _
      rw [G_cons, ih]; rfl

instance finite_bags (ps : List ℤ) (t : ℕ) : Finite (Fiber (G ps) t) :=
  Finite.of_equiv _ ((arrange ps).subtypeEquiv fun a => by rw [G_arrange])

def asBundle (ps : List ℤ) : Bags ps ≃ Bundle ps.toFinset (ps.count ·) :=
  (Equiv.refl _).subtypeEquiv fun l => by
    apply forall_congr'
    intro a
    by_cases h : a ∈ ps.toFinset
    · simp [h]
    · have hz : ps.count a = 0 := List.count_eq_zero.mpr (by simpa using h)
      simp [h,hz]

lemma rcard {α : Type} (p : α → Prop) [DecidablePred p] (s : Multiset α) :
    (s.filter p).card + (s.filter fun a => ¬p a).card = s.card := by
  rw [← Multiset.card_add, Multiset.filter_add_not]

def restrictM {α : Type} (p : α → Prop) [DecidablePred p] (s : Multiset α) : Multiset {a // p a} :=
  s.filterMap fun a => if h : p a then some ⟨a,h⟩ else none

lemma restrictM_map {α : Type} (p : α → Prop) [DecidablePred p] (s : Multiset α) :
    (restrictM p s).map Subtype.val = s.filter p := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => unfold restrictM at *; by_cases h : p a <;> simp [h, ih]

lemma restrictM_card {α : Type} (p : α → Prop) [DecidablePred p] (s : Multiset α) :
    (restrictM p s).card = (s.filter p).card := by
  rw [← restrictM_map, Multiset.card_map]

lemma restrictM_add {α : Type} (p : α → Prop) [DecidablePred p] (s t : Multiset α) :
    restrictM p (s+t) = restrictM p s + restrictM p t := by simp [restrictM]

lemma restrictM_yes {α : Type} (p : α → Prop) [DecidablePred p] (s : Multiset {a // p a}) :
    restrictM p (s.map Subtype.val) = s := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => unfold restrictM at *; simp [a.property, ih]

lemma restrictM_no {α : Type} (p q : α → Prop) [DecidablePred p]
    (hp : ∀ a, q a → ¬p a) (s : Multiset {a // q a}) :
    restrictM p (s.map Subtype.val) = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => unfold restrictM at *; simp [hp a.val a.property, ih]

abbrev Split {α : Type} (p : α → Prop) (q : ℕ) :=
  Σ h : Fin (q+1), Sym {a // p a} h.val × Sym {a // ¬p a} (q-h.val)

lemma split_ext {α : Type} (p : α → Prop) (q : ℕ) {a b : Split p q}
    (h₁ : a.2.1.val = b.2.1.val) (h₂ : a.2.2.val = b.2.2.val) : a = b := by
  obtain ⟨i, x, y⟩ := a
  obtain ⟨j, a, b⟩ := b
  have h : i = j := Fin.ext (x.property.symm.trans ((congrArg Multiset.card h₁).trans a.property))
  subst j
  have hx : x = a := Sym.ext h₁
  have hy : y = b := Sym.ext h₂
  subst a; subst b; rfl

def splitSym {α : Type} (p : α → Prop) [DecidablePred p] (q : ℕ) : Sym α q ≃ Split p q where
  toFun s :=
    let e := (rcard p s.val).trans s.property
    ⟨⟨(s.val.filter p).card, by omega⟩, ⟨restrictM p s.val, restrictM_card _ _⟩,
      ⟨restrictM (fun a => ¬p a) s.val, by
        change _ = q - (s.val.filter p).card
        rw [restrictM_card]; omega⟩⟩
  invFun x := ⟨x.2.1.val.map Subtype.val + x.2.2.val.map Subtype.val, by
    simp only [Multiset.card_add, Multiset.card_map, x.2.1.property, x.2.2.property]
    have h := x.1.isLt
    omega⟩
  left_inv := by
    intro s
    apply Sym.ext
    change (restrictM p s.val).map Subtype.val + (restrictM (fun a => ¬p a) s.val).map Subtype.val = s.val
    simp [restrictM_map, Multiset.filter_add_not]
  right_inv := by
    rintro ⟨h, a,b⟩
    apply split_ext p q
    · change restrictM p (a.val.map Subtype.val + b.val.map Subtype.val) = a.val
      rw [restrictM_add, restrictM_yes, restrictM_no p (fun x => ¬p x) (fun _ hx => hx), add_zero]
    · change restrictM (fun x => ¬p x) (a.val.map Subtype.val + b.val.map Subtype.val) = b.val
      rw [restrictM_add, restrictM_yes, restrictM_no (fun x => ¬p x) p (fun _ hx hh => hh hx), zero_add]

def multipleEquiv (n t : ℕ) (hn : 0 < n) :
    Fin (1+t/n) ≃ {i : Fin (t+1) // i.val % n = 0} where
  toFun i := ⟨⟨i.val*n, by
    have hi := i.isLt
    have hh : i.val ≤ t/n := by omega
    have := (Nat.le_div_iff_mul_le hn).mp hh
    omega⟩, by simp⟩
  invFun i := ⟨i.val.val/n, by
    have hi := i.val.isLt
    have hh : i.val.val ≤ t := by omega
    have := Nat.div_le_div_right (c := n) hh
    omega⟩
  left_inv i := Fin.ext (Nat.mul_div_cancel _ hn)
  right_inv i := by
    apply Subtype.ext; apply Fin.ext
    have hh := Nat.mod_add_div i.val.val n
    rw [i.property, zero_add, Nat.mul_comm] at hh
    exact hh

lemma sym_poly (n q t : ℕ) (hn : 0 < n) :
    (∑ s : Sym (Fin (t+1)) q, Polynomial.monomial (1+t/n + (s.val.filter fun a => a.val%n=0).card) (1 : ℕ)) =
      PowerSeries.coeff t (siteSeries n q) := by
  rw [siteSeries, PowerSeries.coeff_mk]
  let p := fun a : Fin (t+1) => a.val % n = 0
  have hd : Fintype.card {a // p a} = 1+t/n := by
    simpa using (Fintype.card_congr (multipleEquiv n t hn)).symm
  have hb : Fintype.card {a // ¬p a} = t-t/n := by
    rw [Fintype.card_subtype_compl, hd, Fintype.card_fin]
    omega
  calc
    _ = ∑ x : Split p q, Polynomial.monomial (1+t/n + x.1.val) 1 :=
      Fintype.sum_equiv (splitSym p q) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Sym.card_sym_eq_multichoose, hd, hb]
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      rw [dif_pos (Finset.mem_range.mp hi), ← map_nsmul]
      simp

def starts (v : ℕ) : List ℕ → List ℕ
  | [] => []
  | u::l => v :: starts (v+u) l

lemma length_starts (v : ℕ) (l : List ℕ) : (starts v l).length = l.length := by
  induction l generalizing v with
  | nil => rfl
  | cons u l ih => simp [starts, ih]

lemma starts_bounds (v : ℕ) (l : List ℕ) : ∀ a ∈ starts v l, v ≤ a ∧ a ≤ v+l.sum := by
  induction l generalizing v with
  | nil => simp [starts]
  | cons u l ih =>
    intro a ha
    simp only [starts, List.mem_cons] at ha
    rcases ha with rfl | h
    · simp
    · have := ih (v+u) a h
      simp only [List.sum_cons]; omega

lemma starts_sorted (v : ℕ) (l : List ℕ) : (starts v l).Pairwise (· ≤ ·) := by
  induction l generalizing v with
  | nil => simp [starts]
  | cons u l ih =>
    simp only [starts, List.pairwise_cons]
    exact ⟨fun a ha => by have := (starts_bounds (v+u) l a ha).1; omega, ih _⟩

lemma ld_starts (n v : ℕ) (l : List ℕ) :
    ld n v l = (v+l.sum)/n-v/n + (starts v l).countP (fun a => decide (a%n=0)) := by
  induction l generalizing v with
  | nil => simp [ld, starts]
  | cons u l ih =>
    simp only [ld, ih, starts, List.sum_cons, List.countP_cons, flag]
    have he : v+(u+l.sum) = v+u+l.sum := by omega
    rw [he]
    have h₁ := Nat.div_le_div_right (c := n) (Nat.le_add_right v u)
    have h₂ := Nat.div_le_div_right (c := n) (Nat.le_add_right (v+u) l.sum)
    split <;> simp_all <;> omega

def gaps (v t : ℕ) : List ℕ → List ℕ
  | [] => [t-v]
  | z::zs => (z-v) :: gaps z t zs

lemma gaps_stats (v t : ℕ) (zs : List ℕ) (hv : v ≤ t)
    (hs : (v::zs).Pairwise (· ≤ ·)) (ht : ∀ z ∈ zs, z ≤ t) :
    (gaps v t zs).length = zs.length+1 ∧ (gaps v t zs).sum=t-v ∧
      starts v (gaps v t zs) = v::zs := by
  induction zs generalizing v with
  | nil => simp [gaps, starts]
  | cons z zs ih =>
    have h := (List.pairwise_cons.mp hs)
    have hvz := h.1 z (by simp)
    have hzt := ht z (by simp)
    obtain ⟨hl, hu, hb⟩ := ih z hzt h.2 (fun a ha => ht a (by simp [ha]))
    have he : v+(z-v)=z := by omega
    simp [gaps, starts, hl, hu, hb, he]; omega

lemma gaps_starts (v : ℕ) (l : List ℕ) (hl : l ≠ []) :
    gaps v (v+l.sum) (starts v l).tail = l := by
  induction l generalizing v with
  | nil => contradiction
  | cons u l ih =>
    cases l with
    | nil => simp [starts, gaps]
    | cons x xs =>
      have h := ih (v+u) (by simp : x::xs ≠ [])
      have he : v+((u::x::xs : List ℕ).sum) = v+u + (x::xs).sum := by simp; omega
      rw [he]
      simpa [starts, gaps] using congrArg (List.cons u) h

noncomputable def times {t q : ℕ} (s : Sym (Fin (t+1)) q) : List ℕ := s.val.sort.map Fin.val

lemma times_length {t q : ℕ} (s : Sym (Fin (t+1)) q) : (times s).length = q := by simp [times]

lemma times_sorted {t q : ℕ} (s : Sym (Fin (t+1)) q) : (0::times s).Pairwise (·≤·) := by
  simp only [List.pairwise_cons, Nat.zero_le, implies_true, true_and, times, List.pairwise_map]
  exact Multiset.pairwise_sort _ _

lemma times_bound {t q : ℕ} (s : Sym (Fin (t+1)) q) : ∀ a ∈ times s, a ≤ t := by
  intro a ha; obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  exact Nat.le_of_lt_succ i.isLt

noncomputable def fromTimes (q t : ℕ) (s : Sym (Fin (t+1)) q) :
    Fiber (fun l : Slots (q+1) => l.val.sum) t :=
  let h := gaps_stats 0 t (times s) (Nat.zero_le _) (times_sorted s) (times_bound s)
  ⟨⟨gaps 0 t (times s), by rw [h.1, times_length]⟩, by simpa using h.2.1⟩

lemma starts_fromTimes (q t : ℕ) (s : Sym (Fin (t+1)) q) :
    starts 0 (fromTimes q t s).val.val = 0 :: times s :=
  (gaps_stats 0 t (times s) (Nat.zero_le _) (times_sorted s) (times_bound s)).2.2

lemma fromTimes_bij (q t : ℕ) : Function.Bijective (fromTimes q t) := by
  constructor
  · intro a b h
    have he := congrArg (fun l => starts 0 l.val.val) h
    rw [starts_fromTimes, starts_fromTimes, List.cons.injEq] at he
    have hs : a.val.sort = b.val.sort := List.map_injective_iff.mpr Fin.val_injective he.2
    apply Sym.ext
    simpa using congrArg (fun l : List (Fin (t+1)) => (↑l : Multiset (Fin (t+1)))) hs
  · intro l
    let zs := (starts 0 l.val.val).tail
    have ht : l.val.val.sum = t := l.property
    have hzs : ∀ a ∈ zs, a < t+1 := by
      intro a ha
      have h := (starts_bounds 0 l.val.val a (List.mem_of_mem_tail ha)).2
      omega
    let fs := zs.pmap (fun a h => (⟨a,h⟩ : Fin (t+1))) hzs
    have hmap : fs.map Fin.val = zs := by simp [fs, List.map_pmap]
    have hlen : fs.length = q := by simp [fs, zs, length_starts, l.val.property]
    let s : Sym (Fin (t+1)) q := ⟨↑fs, hlen⟩
    have hsort : s.val.sort = fs := by
      apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
      · exact Multiset.pairwise_sort _ _
      · have hh := (starts_sorted 0 l.val.val).sublist (List.tail_sublist _)
        change zs.Pairwise (· ≤ ·) at hh
        rw [← hmap, List.pairwise_map] at hh
        exact hh
      · exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
    refine ⟨s, Subtype.ext (Subtype.ext ?_)⟩
    change gaps 0 t (times s) = l.val.val
    rw [times, hsort, hmap]
    have he := gaps_starts 0 l.val.val (by intro h; have hh := l.val.property; simp [h] at hh)
    simpa [zs, ht] using he

lemma times_count {t q : ℕ} (n : ℕ) (s : Sym (Fin (t+1)) q) :
    (times s).countP (fun a => decide (a%n=0)) = (s.val.filter fun a => a.val%n=0).card := by
  rw [times, List.countP_map, List.countP_eq_length_filter]
  let l : List (Fin (t+1)) := s.val.sort
  calc
    _ = (Multiset.filter (fun a : Fin (t+1) => a.val%n=0) (↑l)).card := rfl
    _ = _ := by exact congrArg (fun m => (Multiset.filter (fun a : Fin (t+1) => a.val%n=0) m).card) (Multiset.sort_eq _ _)

lemma fromTimes_dark (n q t : ℕ) (s : Sym (Fin (t+1)) q) :
    ld n 0 (fromTimes q t s).val.val = 1+t/n + (s.val.filter fun a => a.val%n=0).card := by
  have ht : (fromTimes q t s).val.val.sum = t := (fromTimes q t s).property
  rw [ld_starts, starts_fromTimes, ht]
  simp [times_count, Nat.add_assoc, Nat.add_comm]

lemma gf_site (n q : ℕ) (hn : 0 < n) :
    gf (fun l : Slots (q+1) => l.val.sum) (fun l => ld n 0 l.val) = siteSeries n q := by
  ext t : 1
  rw [coeff_gf, ← sym_poly n q t hn]
  letI := Fintype.ofFinite (Fiber (fun l : Slots (q+1) => l.val.sum) t)
  exact Fintype.sum_equiv (Equiv.ofBijective _ (fromTimes_bij q t)).symm _ _ (fun a => by
    have h := fromTimes_dark n q t ((Equiv.ofBijective _ (fromTimes_bij q t)).symm a)
    change ld n 0 ((Equiv.ofBijective _ (fromTimes_bij q t)) _).val.val = _ at h
    rw [Equiv.apply_symm_apply] at h
    rw [h])

lemma gf_bags (n : ℕ) (hn : 0 < n) (ps : List ℤ) :
    gf (G ps) (D n (fun _ => 0) ps) = ∏ a ∈ ps.toFinset, siteSeries n (ps.count a - 1) := by
  rw [gf_congr (G ps) (D n (fun _ => 0) ps) (bsum ps.toFinset _ (fun _ l => l.sum)) (bsum ps.toFinset _ (fun _ => ld n 0)) (asBundle ps) (fun _ => rfl) (fun _ => rfl), gf_bundle]
  apply Finset.prod_congr rfl
  intro a ha
  have h : ps.count a ≠ 0 := by
    intro hz
    exact (List.count_eq_zero.mp hz) (by simpa using ha)
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [hq]
  simpa using gf_site n q hn

def bump : List ℕ → List ℕ
  | [] => [1]
  | u::l => (u+1)::l

def encode : List Move → List Bool × List ℕ
  | [] => ([], [0])
  | none :: w => ((encode w).1, bump (encode w).2)
  | some b :: w => (b :: (encode w).1, 0 :: (encode w).2)

def decode : List Bool → List ℕ → List Move
  | [], u::_ => List.replicate u none
  | b::ds, u::l => List.replicate u none ++ some b :: decode ds l
  | _, [] => []

lemma encode_len (w : List Move) : (encode w).2.length = (encode w).1.length + 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | some b => simpa [encode] using congrArg Nat.succ ih
    | none =>
      cases e : (encode w).2 with
      | nil => simp [e] at ih
      | cons u l => simpa [encode, e, bump] using ih

lemma decode_bump (ds : List Bool) (u : ℕ) (l : List ℕ) :
    decode ds ((u+1)::l) = none :: decode ds (u::l) := by cases ds <;> rfl

lemma decode_encode (w : List Move) : decode (encode w).1 (encode w).2 = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases e : (encode w).2 with
    | nil => simpa [e] using encode_len w
    | cons u l =>
      cases a with
      | none => simpa [encode, e, bump, decode_bump] using congrArg (List.cons none) ih
      | some b => simpa [encode, e, decode] using congrArg (List.cons (some b)) ih

lemma encode_decode (ds : List Bool) (l : List ℕ) (hl : l.length = ds.length + 1) :
    encode (decode ds l) = (ds,l) := by
  induction ds generalizing l with
  | nil =>
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hl
    clear hl
    induction u with
    | zero => rfl
    | succ u ih => rw [decode_bump, encode, ih]; rfl
  | cons b ds ih =>
    cases l with
    | nil => simp at hl
    | cons u l =>
      have h : l.length = ds.length + 1 := by simp at hl; omega
      clear hl
      induction u with
      | zero => simp [decode, encode, ih l h]
      | succ u ihu => rw [decode_bump, encode, ihu]; rfl

lemma decode_len (ds : List Bool) (l : List ℕ) (hl : l.length = ds.length + 1) :
    (decode ds l).length = ds.length + l.sum := by
  induction ds generalizing l with
  | nil =>
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hl
    simp [decode]
  | cons b ds ih =>
    cases l with
    | nil => simp at hl
    | cons u l =>
      have h : l.length = ds.length + 1 := by simp at hl; omega
      simp [decode, ih l h]; omega

def next (p : ℤ) (b : Bool) : ℤ := if b then p+1 else p-1

def trace : ℤ → List Bool → List ℤ
  | p, [] => [p]
  | p, b::ds => p :: trace (next p b) ds

lemma trace_eq (p : ℤ) (ds : List Bool) : trace p ds = List.scanl next p ds := by
  induction ds generalizing p with
  | nil => rfl
  | cons b ds ih => simp [trace, List.scanl_cons, ih]

lemma trace_len (p : ℤ) (ds : List Bool) : (trace p ds).length = ds.length+1 := by rw [trace_eq]; simp

lemma positions_trace {r : ℕ} (dirs : Fin r → Bool) : positions dirs = trace 0 (List.ofFn dirs) := by
  rw [trace_eq]; rfl

noncomputable def dc {n : ℕ} (s : State n) (w : List Move) : ℕ := by
  classical
  exact (List.scanl (step (n := n)) s w).countP (fun s => decide (s.2 s.1 = 0))

lemma div_inc (n v : ℕ) (hn : 0 < n) : (v+1)/n = v/n + flag n (v+1) := by
  have hv := Nat.mod_add_div v n
  have hr := Nat.mod_lt v hn
  by_cases h : v % n + 1 = n
  · have e : v+1 = n * (v/n+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    simp [flag, e, Nat.mul_div_cancel_left _ hn]
  · have hlt : v % n + 1 < n := by omega
    have e : v+1 = v%n+1+n*(v/n) := by omega
    conv_lhs => rw [e, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hlt, zero_add]
    have hh : (v+1)%n = v%n+1 := by nth_rw 1 [e]; simp [Nat.mod_eq_of_lt hlt]
    simp [flag, hh]

lemma dc_cons {n : ℕ} (s : State n) (a : Move) (w : List Move) :
    dc s (a :: w) = (if s.2 s.1 = 0 then 1 else 0) + dc (step s a) w := by
  classical
  simp [dc, List.scanl_cons, List.countP_cons, Nat.add_comm]

lemma dc_nil {n : ℕ} (p : ℤ) (A : ℤ →₀ ZMod n) :
    dc (p,A) [] = (if A p = 0 then 1 else 0) := by
  classical
  simp [dc, List.countP_cons]

lemma cast_flag (n : ℕ) (v : ℕ) : (if (v : ZMod n) = 0 then 1 else 0) = flag n v := by
  simp [flag, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

lemma dc_visit {n : ℕ} (hn : 0 < n) (p : ℤ) (A : ℤ →₀ ZMod n) (v : ℕ)
    (hA : A p = (v : ZMod n)) (u : ℕ) (w : List Move) :
    dc (p,A) (List.replicate u none ++ w) =
      flag n v + ((v+u)/n - v/n) +
      (dc (p, A + Finsupp.single p (u : ZMod n)) w - flag n (v+u)) := by
  classical
  induction u generalizing A v with
  | zero =>
    have hv : (if A p = 0 then 1 else 0) = flag n v := by rw [hA, cast_flag]
    have hle : flag n v ≤ dc (p,A) w := by
      cases w with
      | nil => rw [dc_nil, hv]
      | cons a w => rw [dc_cons]; simp [hv]
    simp only [List.replicate_zero, List.nil_append, Nat.sub_self, Nat.cast_zero,
      Finsupp.single_zero, add_zero]
    omega
  | succ u ih =>
    change dc (p,A) (none :: (List.replicate u none ++ w)) = _
    rw [dc_cons]
    have hA' : (A + Finsupp.single p (1 : ZMod n)) p = ((v+1 : ℕ) : ZMod n) := by
      simp [hA]
    change (if A p = 0 then 1 else 0) + dc (p, A + Finsupp.single p (1 : ZMod n)) (List.replicate u none ++ w) = _
    rw [ih _ _ hA']
    have he : A + Finsupp.single p (1 : ZMod n) + Finsupp.single p (u : ZMod n) =
        A + Finsupp.single p ((u+1 : ℕ) : ZMod n) := by
      rw [add_assoc, ← Finsupp.single_add, Nat.cast_add, Nat.cast_one, add_comm (1 : ZMod n)]
    rw [he]
    have hv : (if A p = 0 then 1 else 0) = flag n v := by rw [hA, cast_flag]
    rw [hv, div_inc n v hn]
    have he' : v+1+u=v+(u+1) := by omega
    rw [he']
    have hl := Nat.div_le_div_right (Nat.le_add_right (v+1) u) (c := n)
    rw [he', div_inc n v hn] at hl
    omega

lemma dc_arr {n : ℕ} (hn : 0 < n) (p : ℤ) (A : ℤ →₀ ZMod n) (v : ℤ → ℕ)
    (hA : ∀ a, A a = (v a : ZMod n)) (ds : List Bool) (l : Slots (trace p ds).length) :
    dc (p,A) (decode ds l.val) = D n v (trace p ds) (arrange (trace p ds) l) := by
  classical
  induction ds generalizing p A v with
  | nil =>
    obtain ⟨l, hl⟩ := l
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    change dc (p,A) (List.replicate u none) = D n v (p::[]) (bagCons p [] (u, arrange [] ⟨[],rfl⟩))
    have hh := dc_visit hn p A (v p) (hA p) u []
    rw [List.append_nil, dc_nil] at hh
    rw [hh, D_cons]
    have he : (A + Finsupp.single p (u : ZMod n)) p = ((v p + u : ℕ) : ZMod n) := by simp [hA]
    rw [he, cast_flag]
    simp [D]
  | cons b ds ih =>
    obtain ⟨l, hl⟩ := l
    cases l with
    | nil => simp [trace] at hl
    | cons u l =>
      have h : l.length = (trace (next p b) ds).length := Nat.succ.inj hl
      change dc (p,A) (List.replicate u none ++ some b :: decode ds l) =
        D n v (p::trace (next p b) ds) (bagCons p _ (u, arrange _ ⟨l,h⟩))
      rw [dc_visit hn p A (v p) (hA p), D_cons, dc_cons]
      let B := A + Finsupp.single p (u : ZMod n)
      have hB : ∀ a, B a = (upd v p u a : ZMod n) := by
        intro a; by_cases e : a=p
        · subst a; simp [B, upd, hA]
        · simp [B, upd, hA, e]
      have he : (if B p = 0 then 1 else 0) = flag n (v p+u) := by rw [hB, cast_flag]; simp [upd]
      have hs : step (p,B) (some b) = (next p b,B) := by cases b <;> rfl
      change _ + ((if B p = 0 then 1 else 0) + dc (step (p,B) (some b)) (decode ds l) - _) = _
      rw [he, hs, ih _ _ _ hB ⟨l,h⟩]
      omega

abbrev W (n m k : ℕ) :=
  Σ r : Fin (m+1), Σ dirs : Fin r.val → Bool,
    {l : Bags (positions dirs) // G (positions dirs) l = m-r.val ∧ D n (fun _ => 0) (positions dirs) l = k}

lemma finite_bags_dark (n k t : ℕ) (ps : List ℤ) :
    Finite {l : Bags ps // G ps l = t ∧ D n (fun _ => 0) ps l = k} :=
  Finite.of_injective (β := Fiber (G ps) t) (fun l => ⟨l.val,l.property.1⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun x : Fiber (G ps) t => x.val) h))

lemma card_W (n m k : ℕ) (hn : 0 < n) :
    Polynomial.coeff (PowerSeries.coeff m (darkSeries n)) k = Nat.card (W n m k) := by
  classical
  letI (r : Fin (m+1)) (dirs : Fin r.val → Bool) := finite_bags_dark n k (m-r.val) (positions dirs)
  simp only [darkSeries, PowerSeries.coeff_mk, Polynomial.finsetSum_coeff, Nat.card_sigma]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro dirs hd
  rw [← gf_bags n hn, gf_card]

lemma wordDecode_stats (n : ℕ) (hn : 0 < n) {r : ℕ} (dirs : Fin r → Bool)
    (l : Bags (positions dirs)) :
    let w := decode (List.ofFn dirs) ((arrange (positions dirs)).symm l).val
    w.length = r + G (positions dirs) l ∧ darkCount n w = D n (fun _ => 0) (positions dirs) l := by
  let a := (arrange (positions dirs)).symm l
  have hl : a.val.length = (List.ofFn dirs).length + 1 := a.property.trans (by rw [positions_trace, trace_len])
  constructor
  · rw [decode_len _ _ hl, List.length_ofFn, ← G_arrange (positions dirs) a, Equiv.apply_symm_apply]
  · have h : ∀ (ps : List ℤ), ps = trace 0 (List.ofFn dirs) → ∀ a : Slots ps.length,
        dc (0, (0 : ℤ →₀ ZMod n)) (decode (List.ofFn dirs) a.val) =
          D n (fun _ => 0) ps (arrange ps a) := by
      intro ps hp
      subst ps
      exact dc_arr hn 0 0 (fun _ => 0) (by simp) _
    change dc (0, (0 : ℤ →₀ ZMod n)) (decode (List.ofFn dirs) a.val) = _
    rw [h _ (positions_trace dirs) a]
    simp [a]

noncomputable def wordDecode (n m k : ℕ) (hn : 0 < n) :
    W n m k → {w : List Move // w.length = m ∧ darkCount n w = k} := fun ⟨r,dirs,l⟩ =>
  ⟨decode (List.ofFn dirs) ((arrange (positions dirs)).symm l.val).val, by
    have h := wordDecode_stats n hn dirs l.val
    obtain ⟨h₁,h₂⟩ := l.property
    have hr := r.isLt
    exact ⟨by dsimp at h; rw [h.1, h₁]; omega, h.2.trans h₂⟩⟩

lemma wordDecode_bij (n m k : ℕ) (hn : 0 < n) : Function.Bijective (wordDecode n m k hn) := by
  constructor
  · rintro ⟨r,d,l⟩ ⟨s,e,j⟩ h
    have he := congrArg (fun w : {w : List Move // w.length = m ∧ darkCount n w = k} => encode w.val) h
    have hl {r : ℕ} (d : Fin r → Bool) (l : Bags (positions d)) :
        ((arrange (positions d)).symm l).val.length = (List.ofFn d).length + 1 :=
      ((arrange (positions d)).symm l).property.trans (by rw [positions_trace, trace_len])
    change encode (decode (List.ofFn d) ((arrange (positions d)).symm l.val).val) =
      encode (decode (List.ofFn e) ((arrange (positions e)).symm j.val).val) at he
    rw [encode_decode _ _ (hl d l.val), encode_decode _ _ (hl e j.val), Prod.mk.injEq] at he
    obtain ⟨hd,hl'⟩ := he
    have hr : r = s := Fin.ext (by simpa using congrArg List.length hd)
    subst s
    have de := List.ofFn_injective hd
    subst e
    have hlj : l = j := Subtype.ext ((arrange (positions d)).symm.injective (Subtype.ext hl'))
    subst j; rfl
  · intro w
    let ds := (encode w.val).1
    let l := (encode w.val).2
    have hl : l.length = ds.length+1 := encode_len w.val
    have hw : decode ds l = w.val := decode_encode w.val
    have hlen : ds.length + l.sum = m := (decode_len ds l hl).symm.trans (hw ▸ w.property.1)
    let r : Fin (m+1) := ⟨ds.length, by omega⟩
    let dirs : Fin r.val → Bool := fun i => ds[i.val]'i.isLt
    have hd : List.ofFn dirs = ds := List.ofFn_getElem
    let a : Slots (positions dirs).length := ⟨l, by rw [positions_trace, trace_len, hd, hl]⟩
    let b := arrange (positions dirs) a
    have he : decode (List.ofFn dirs) ((arrange (positions dirs)).symm b).val = w.val := by
      dsimp [b]; rw [Equiv.symm_apply_apply, hd]; exact hw
    have hg : G (positions dirs) b = m-r.val := by
      rw [G_arrange]; change l.sum = m-ds.length; omega
    have hk : D n (fun _ => 0) (positions dirs) b = k := by
      have h := (wordDecode_stats n hn dirs b).2
      rw [he, w.property.2] at h
      exact h.symm
    exact ⟨⟨r,dirs,⟨b,hg,hk⟩⟩, Subtype.ext he⟩

end Work

theorem OMA.solution : type_of% @OMA.S_mo_321355.main := by
  intro n hn m k
  exact (Work.card_W n m k hn).trans (Nat.card_congr (Equiv.ofBijective _ (Work.wordDecode_bij n m k hn)))
