import OMAStatements.S_mo_447880
import Mathlib

namespace C
open Multiset OMA.S_mo_447880
variable {α β γ δ : Type}

def mix (s : Multiset α) (t : Multiset β) (f : α → β → γ) := s.bind (fun a => t.map (f a))
abbrev plus [Add α] (s : Multiset α) := mix s s (·+·)
abbrev diff [Sub α] (s : Multiset α) := mix s s (·-·)
abbrev trip [Add α] [Sub α] (s : Multiset α) := mix (plus s) s (·-·)
noncomputable def mass [DecidableEq α] (p : ℝ) (s : Multiset α) := ∑ x ∈ s.toFinset, (s.count x : ℝ)^p

lemma mix_as_map (s : Multiset α) (t : Multiset β) (f : α → β → γ) : mix s t f = (s ×ˢ t).map (Function.uncurry f) := by
  change _ = (mix s t Prod.mk).map _
  simp [mix,map_bind,map_map,Function.comp_def,Function.uncurry]

lemma inter {κ ε μ ν ρ : Type} (s : Multiset α) (t : Multiset β) (u : Multiset γ) (v : Multiset δ)
    (a : α → β → κ) (b : γ → δ → ε) (c : κ → ε → μ) (f : α → γ → ν) (g : β → δ → ρ) (h : ν → ρ → μ)
    (he : ∀ x y z w, c (a x y) (b z w) = h (f x z) (g y w)) :
    mix (mix s t a) (mix u v b) c = mix (mix s u f) (mix t v g) h := by
  simp only [mix, bind_assoc, bind_map, map_bind, map_map, Function.comp_def, he]
  congr 1
  funext x
  exact Multiset.bind_bind _ _

lemma trmap [Add α] [Sub α] [Add β] [Sub β] (s : Multiset α) (e : α → β) (he : ∀ a b c, e a + e b - e c = e (a+b-c)) : trip (s.map e) = (trip s).map e := by
  simp [mix,bind_assoc,map_bind,bind_map,map_map,he]

lemma count_prod [DecidableEq α] [DecidableEq β] (s : Multiset α) (t : Multiset β) (x : α × β) :
    (s ×ˢ t).count x = s.count x.1 * t.count x.2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [cons_product, count_add, ih, count_cons, add_mul, ite_mul, one_mul, zero_mul]
    rw [add_comm]
    congr 1
    by_cases ha : x.1 = a
    · obtain ⟨b,c⟩ := x
      simp_all [Multiset.count_map_eq_count' _ _ (Prod.mk_right_injective a)]
    · rw [count_eq_zero_of_notMem]
      · simp_all
      · simp only [mem_map, not_exists, not_and]
        intro i _ hi
        exact ha (congrArg Prod.fst hi.symm)

lemma mass_map [DecidableEq α] [DecidableEq β] (p : ℝ) (s : Multiset α) (f : α → β)
    (hf : Set.InjOn f {x | x ∈ s}) : mass p (s.map f) = mass p s := by
  unfold mass
  rw [toFinset_map, Finset.sum_image]
  · exact Finset.sum_congr rfl fun x hx => by rw [Multiset.count_map_eq_count _ _ hf _ (by simpa using hx)]
  · exact fun a ha b hb => hf (by simpa using ha) (by simpa using hb)

lemma mass_mix [DecidableEq α] [DecidableEq β] [DecidableEq γ] (p : ℝ) (s : Multiset α) (t : Multiset β) (f : α → β → γ)
    (hf : Set.InjOn (Function.uncurry f) {x | x ∈ s ×ˢ t}) : mass p (mix s t f) = mass p s * mass p t := by
  rw [mix_as_map,mass_map _ _ _ hf]
  unfold mass
  have hprod : (s ×ˢ t).toFinset = s.toFinset ×ˢ t.toFinset := by ext; simp
  rw [hprod,Finset.sum_product,Finset.sum_mul]
  simp [count_prod,Real.mul_rpow,Finset.mul_sum]

lemma mass_nodup [DecidableEq α] (p : ℝ) (s : Multiset α) (h : s.Nodup) : mass p s = s.card := by
  unfold mass
  calc
    _ = ∑ _x ∈ s.toFinset, (1:ℝ) := Finset.sum_congr rfl fun x hx => by simp [Multiset.count_eq_one_of_mem h (mem_toFinset.mp hx)]
    _ = _ := by simp [Multiset.toFinset_card_of_nodup h]

noncomputable def F (p : ℝ) (k : ℕ) : ℝ := if k=0 then 0 else (k:ℝ)^p
lemma mass_on [DecidableEq α] (p : ℝ) (s : Multiset α) (t : Finset α) (h : s.toFinset ⊆ t) :
    mass p s = ∑ x ∈ t, F p (s.count x) := by
  unfold mass
  calc
    _ = ∑ x ∈ s.toFinset, F p (s.count x) := Finset.sum_congr rfl fun x hx => by simp [F,count_ne_zero.mpr (mem_toFinset.mp hx)]
    _ = _ := Finset.sum_subset h fun x _ hx => by simp_all [F, count_eq_zero_of_notMem]
lemma Fadd (p : ℝ) (hp : p ≤ 1) (a b : ℕ) : F p (a+b) ≤ F p a + F p b := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp_all [F]
  have h₁ : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  have h₂ : (0:ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  by_cases hp' : 0 ≤ p
  · exact Real.rpow_add_le_add_rpow h₁.le h₂.le hp' hp
  · exact (Real.rpow_le_rpow_of_nonpos h₁ (by linarith : (a:ℝ) ≤ a+b) (le_of_not_ge hp')).trans (le_add_of_nonneg_right (by positivity))
lemma mass_add [DecidableEq α] (p : ℝ) (hp : p ≤ 1) (s t : Multiset α) : mass p (s+t) ≤ mass p s + mass p t := by
  let u := (s+t).toFinset
  rw [mass_on p (s+t) u (by rfl),mass_on p s u (by simp [u]),mass_on p t u (by simp [u]),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => by simpa using Fadd p hp (s.count x) (t.count x)

lemma filter_mass [DecidableEq α] (p : ℝ) (s : Multiset α) (P : α → Prop) [DecidablePred P] :
    mass p (s.filter P) = ∑ x ∈ s.toFinset.filter P, (s.count x : ℝ)^p := by
  have he : (s.filter P).toFinset = s.toFinset.filter P := by ext; simp
  unfold mass
  rw [he]
  exact Finset.sum_congr rfl fun x hx => by rw [count_filter_of_pos (Finset.mem_filter.mp hx).2]
lemma sides (A : Finset ℝ) (p : ℝ) (P : ℝ → Prop) [DecidablePred P] : OMA.S_mo_447880.mass A p P = mass p ((trip A.val).filter P) := by
  classical
  rw [filter_mass]
  have h : trip A.val = (triples A).val.map signedValue := by
    change _ = (mix A.val (mix A.val A.val Prod.mk) Prod.mk).map signedValue
    simp [mix,bind_assoc,bind_map,map_bind,map_map,signedValue,Function.comp_def]
  rw [h,Multiset.toFinset_map]
  unfold OMA.S_mo_447880.mass
  simp only [Finset.val_toFinset, Real.rpow_eq_pow]
  apply Finset.sum_congr (by ext; simp)
  intro x hx
  congr 2
  unfold OMA.S_mo_447880.multiplicity
  simp [count_map,eq_comm,Finset.card,Finset.filter_val]

lemma one_mass (A : Finset ℝ) (P : ℝ → Prop) [DecidablePred P] :
    OMA.S_mo_447880.mass A 1 P = (((triples A).filter (fun t => P (signedValue t))).card : ℝ) := by
  classical
  unfold OMA.S_mo_447880.mass
  simp only [Real.rpow_eq_pow, Real.rpow_one]
  norm_cast
  unfold OMA.S_mo_447880.multiplicity
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  apply Finset.filter_congr
  intro t ht
  simp [Finset.mem_image_of_mem _ ht]

lemma endpoint (A : Finset ℝ) (hp : ∀ a ∈ A, 0 < a) : negativeMass A 1 ≤ positiveMass A 1 := by
  classical
  rw [negativeMass, positiveMass, one_mass, one_mass]
  apply Nat.cast_le.mpr
  let f (t : Triple) : Triple := (t.2.2,t.2.1,t.1)
  have hi : Function.Involutive f := fun t => rfl
  rw [← Finset.card_image_of_injective _ hi.injective]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  simp only [Finset.mem_filter, triples, Finset.mem_product] at ht ⊢
  refine ⟨⟨ht.1.2.2,ht.1.2.1,ht.1.1⟩,?_⟩
  have h := hp _ ht.1.2.1
  dsimp [signedValue,f] at *
  linarith [ht.2]

abbrev V := ℤ × ℤ × ℤ
lemma boundM (s : Multiset ℤ) : ∃ m : ℤ, 0 ≤ m ∧ ∀ b ∈ s, |b| ≤ m := by
  refine ⟨(s.map abs).sum, Multiset.sum_nonneg (by simp [abs_nonneg]), ?_⟩
  intro b h
  exact Multiset.single_le_sum (by simp [abs_nonneg]) _ (mem_map_of_mem abs h)
lemma radix (s : Multiset (ℤ × ℤ)) : ∃ k m : ℤ, Set.InjOn (fun x : ℤ × ℤ => k*x.1+x.2) {x | x ∈ s} ∧
    (∀ x ∈ s, (0 < k*x.1+x.2+m ↔ 0 ≤ x.1) ∧ (k*x.1+x.2+m < 0 ↔ x.1 < 0)) := by
  obtain ⟨v,hv,h⟩ := boundM (s.map Prod.snd)
  have hb (x) (hx : x ∈ s) := h _ (mem_map_of_mem Prod.snd hx)
  refine ⟨2*v+2,v+1,?_,?_⟩
  · rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    have h₁ := hb _ hx
    have h₂ := hb _ hy
    simp only at he h₁ h₂
    have hac : a = c := by
      by_contra! hh
      rcases lt_or_gt_of_ne hh with hh|hh
      · have h' : a+1 ≤ c := by omega
        nlinarith [mul_le_mul_of_nonneg_left h' (by omega : 0 ≤ 2*v+2), le_abs_self b, neg_abs_le d]
      · have h' : c+1 ≤ a := by omega
        nlinarith [mul_le_mul_of_nonneg_left h' (by omega : 0 ≤ 2*v+2), le_abs_self d, neg_abs_le b]
    subst c
    simp_all
  · intro x hx
    have hh := hb _ hx
    rcases lt_or_ge x.1 0 with h'|h'
    · have h'' : x.1 ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_left h'' (by omega : 0 ≤ 2*v+2)
      constructor <;> constructor <;> intro <;> (first | assumption | linarith [le_abs_self x.2])
    · have := mul_nonneg (by omega : 0 ≤ 2*v+2) h'
      constructor <;> constructor <;> intro <;> (first | assumption | linarith [neg_abs_le x.2])
lemma enc (s : Multiset V) : ∃ e : V → ℤ, (∀ a b c, e a+e b-e c=e (a+b-c)) ∧ Set.InjOn e {x | x ∈ s} ∧
    ∀ x ∈ s, (0 < e x ↔ 0 ≤ x.1) ∧ (e x < 0 ↔ x.1 < 0) := by
  obtain ⟨k,_,hk,_⟩ := radix (s.map Prod.snd)
  let f (x : V) : ℤ × ℤ := (x.1,k*x.2.1+x.2.2)
  obtain ⟨l,m,hl,hs⟩ := radix (s.map f)
  let e (x : V) : ℤ := l*(f x).1+(f x).2+m
  refine ⟨e,?_,?_,?_⟩
  · intro a b c
    simp [e,f]
    ring
  · intro a ha b hb he
    have hfab : f a = f b := hl (mem_map_of_mem _ ha) (mem_map_of_mem _ hb) (add_right_cancel he)
    exact Prod.ext (congrArg (fun x : ℤ × ℤ => x.1) hfab) (hk (mem_map_of_mem _ ha) (mem_map_of_mem _ hb) (congrArg (fun x : ℤ × ℤ => x.2) hfab))
  · intro x hx
    exact hs _ (mem_map_of_mem f hx)

lemma transfer (p K : ℝ) (s : Multiset V) (hd : s.Nodup) (hz : ∀ x ∈ s, 0 ≤ x.1)
    (h : K * mass p ((trip s).filter (fun x => 0 ≤ x.1)) < mass p ((trip s).filter (fun x => x.1 < 0))) :
    ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧
      (let A := B.image (fun b : ℕ => (b : ℝ)); K * positiveMass A p < negativeMass A p) := by
  classical
  obtain ⟨z,hzadd,hi,hs⟩ := enc (s+trip s)
  let e (x : V) : ℝ := (z x : ℝ)
  have he (a b c : V) : e a + e b - e c = e (a+b-c) := by
    dsimp [e]
    exact_mod_cast hzadd a b c
  have hie : Set.InjOn e {x | x ∈ s + trip s} := by
    intro a ha b hb hab
    apply hi ha hb
    change (z a : ℝ) = (z b : ℝ) at hab
    exact_mod_cast hab
  have hin : Set.InjOn e {x | x ∈ s} := hie.mono (fun x hx => mem_add.mpr (Or.inl hx))
  let D : Finset ℝ := ⟨s.map e,hd.map_on hin⟩
  let B := s.toFinset.image (fun x => (z x).toNat)
  have hbpos (x) (hx : x ∈ s) : 0 < z x :=
    (hs _ (mem_add.mpr (Or.inl hx))).1.mpr (hz x hx)
  have hB : B.image (fun b : ℕ => (b : ℝ)) = D := by
    rw [Finset.image_image]
    ext y
    change y ∈ s.toFinset.image (fun x => ((z x).toNat : ℝ)) ↔ y ∈ s.map e
    simp only [Finset.mem_image, mem_toFinset, mem_map]
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    have hh : ((z x).toNat : ℝ) = e x := by
      dsimp [e]
      exact_mod_cast Int.toNat_of_nonneg (hbpos x hx).le
    rw [hh]
  refine ⟨B,?_,?_⟩
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    have := hbpos x (mem_toFinset.mp hx)
    omega
  · dsimp only
    rw [hB,positiveMass,negativeMass,sides,sides]
    change K * mass p ((trip (s.map e)).filter _) < mass p ((trip (s.map e)).filter _)
    rw [trmap s e he,filter_map,filter_map]
    have aux (P : V → Prop) [DecidablePred P] : Set.InjOn e {x | x ∈ (trip s).filter P} := hie.mono (fun _ hx => mem_add.mpr (Or.inr (mem_filter.mp hx).1))
    rw [mass_map _ _ _ (aux _),mass_map _ _ _ (aux _)]
    have hpos : (trip s).filter ((fun (x : ℝ) => 0 < x) ∘ e) = (trip s).filter (fun x => 0 ≤ x.1) := by
      apply Multiset.filter_congr
      intro x hx
      change (0 < (z x : ℝ)) ↔ 0 ≤ x.1
      exact_mod_cast (hs _ (mem_add.mpr (Or.inr hx))).1
    have hneg : (trip s).filter ((fun (x : ℝ) => x < 0) ∘ e) = (trip s).filter (fun x => x.1 < 0) := by
      apply Multiset.filter_congr
      intro x hx
      change ((z x : ℝ) < 0) ↔ x.1 < 0
      exact_mod_cast (hs _ (mem_add.mpr (Or.inr hx))).2
    rwa [hpos,hneg]

abbrev layer (z : ℤ) (s : Multiset (ℤ × ℤ)) : Multiset V := s.map (Prod.mk z)
abbrev lo (b : ℤ) : ℤ × ℤ := (b,0)
abbrev hi (h : ℤ) : ℤ × ℤ := (0,h)
abbrev tagged (b h : Multiset ℤ) := layer 0 (b.map lo) + layer 1 (h.map hi)
abbrev llh (b h : Multiset ℤ) := mix (plus b) h (fun x y => (x,-y))
abbrev hhl (b h : Multiset ℤ) := mix (plus h) b (fun x y => (-y,x))
abbrev lhl (b h : Multiset ℤ) := mix (diff b) h Prod.mk
abbrev hlh (b h : Multiset ℤ) := mix (diff h) b (fun x y => (y,x))
lemma map_as_bind (s : Multiset α) (f : α → β) : s.map f = s.bind (fun x => {f x}) := by simp
lemma expand (b h : Multiset ℤ) : trip (tagged b h) =
    layer 0 ((trip b).map lo) + layer (-1) (llh b h) + layer 1 (lhl b h) + layer 0 (hlh b h) +
    layer 1 (lhl b h) + layer 0 (hlh b h) + layer 2 (hhl b h) + layer 1 ((trip h).map hi) := by
  simp only [tagged,layer,lo,hi,llh,lhl,hlh,hhl,mix,add_bind,Multiset.map_add,bind_add,bind_assoc,bind_map,map_bind,map_map,Function.comp_def,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,zero_add,sub_zero,zero_sub,sub_self]
  norm_num1
  simp only [map_as_bind,Multiset.bind_bind h b]
  abel
lemma tagged_nd (b h : Multiset ℤ) (hb : b.Nodup) (hh : h.Nodup) : (tagged b h).Nodup := by
  rw [tagged,Multiset.nodup_add]
  refine ⟨(hb.map (fun _ _ e => congrArg Prod.fst e)).map (Prod.mk_right_injective _), (hh.map (fun _ _ e => congrArg Prod.snd e)).map (Prod.mk_right_injective _), ?_⟩
  simp [Multiset.disjoint_left, layer]
lemma filter_layer (z : ℤ) (s : Multiset (ℤ × ℤ)) (P : ℤ → Prop) [DecidablePred P] :
    (layer z s).filter (fun x => P x.1) = if P z then layer z s else 0 := by
  rw [layer,filter_map]
  split_ifs with h <;> simp [h]

def prof (p n s d t : ℝ) := ∃ b : Multiset ℤ, b.Nodup ∧ (b.card:ℝ)=n ∧ mass p (plus b)=s ∧ mass p (diff b)=d ∧ mass p (trip b)=t

def goal (p K : ℝ) := ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧
  (let A := B.image (fun b : ℕ => (b : ℝ)); K * positiveMass A p < negativeMass A p)

lemma compareProf {p K : ℝ} (hp : p < 1) (hK : 0 ≤ K) {n s d t n' s' d' t' : ℝ}
    (pb : prof p n s d t) (ph : prof p n' s' d' t')
    (hgap : K * (t + 2*d*n' + 2*d'*n + s'*n + t') < s*n') : goal p K := by
  obtain ⟨b,hb,rfl,rfl,rfl,rfl⟩ := pb
  obtain ⟨h,hd,rfl,rfl,rfl,rfl⟩ := ph
  have h0 := transfer p K (tagged b h) (tagged_nd _ _ hb hd) (by
    intro x hx
    rcases mem_add.mp hx with hl|hr <;> obtain ⟨z,_,rfl⟩ := mem_map.mp ‹_› <;> norm_num)
  apply h0
  rw [expand]
  simp only [filter_add,filter_layer _ _ (fun x => x < 0),filter_layer _ _ (fun x => 0 ≤ x), Int.reduceLT,Int.reduceLE,if_true,if_false,zero_add,add_zero]
  have hh : mass p (layer 0 ((trip b).map lo) + layer 1 (lhl b h) + layer 0 (hlh b h) + layer 1 (lhl b h) + layer 0 (hlh b h) + layer 2 (hhl b h) + layer 1 ((trip h).map hi)) ≤
      mass p (layer 0 ((trip b).map lo)) + mass p (layer 1 (lhl b h)) + mass p (layer 0 (hlh b h)) + mass p (layer 1 (lhl b h)) + mass p (layer 0 (hlh b h)) + mass p (layer 2 (hhl b h)) + mass p (layer 1 ((trip h).map hi)) := by
    repeat' first | exact le_rfl | (apply le_trans (mass_add p hp.le _ _); apply add_le_add)
  have hm {a c : Type} [DecidableEq a] [DecidableEq c] (s : Multiset a) (f : a → c) (hf : Function.Injective f) := mass_map p s f hf.injOn
  have i1 : Function.Injective (Function.uncurry (fun x y : ℤ => (x,-y))) := by rintro ⟨a,b⟩ ⟨c,d⟩; simp
  have i2 : Function.Injective (Function.uncurry (fun x y : ℤ => (-y,x))) := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [and_comm]
  have i3 : Function.Injective (Function.uncurry (@Prod.mk ℤ ℤ)) := fun _ _ he => he
  have i4 : Function.Injective (Function.uncurry (fun x y : ℤ => (y,x))) := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [and_comm]
  rw [layer, hm _ _ (Prod.mk_right_injective _), llh, mass_mix p _ _ _ i1.injOn, mass_nodup p h hd]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hK) hgap
  simp only [layer,hm _ _ (Prod.mk_right_injective _), hm _ lo (fun _ _ e => congrArg Prod.fst e), hm _ hi (fun _ _ e => congrArg Prod.snd e)] at hh
  simp only [hhl,lhl,hlh,mass_mix p _ _ _ i2.injOn,mass_mix p _ _ _ i3.injOn,mass_mix p _ _ _ i4.injOn,mass_nodup p b hb,mass_nodup p h hd] at hh
  linarith only [hh]

lemma multProf {p n s d t n' s' d' t' : ℝ} (b : prof p n s d t) (h : prof p n' s' d' t') : prof p (n*n') (s*s') (d*d') (t*t') := by
  obtain ⟨b,hb,rfl,rfl,rfl,rfl⟩ := b
  obtain ⟨h,hh,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨k,_,hk,_⟩ := radix ((b ×ˢ h)+(plus b ×ˢ plus h)+(diff b ×ˢ diff h)+(trip b ×ˢ trip h))
  let f (x y : ℤ) := k*x+y
  have i1 : Set.InjOn (Function.uncurry f) {x | x ∈ b ×ˢ h} := hk.mono (by simp [Set.subset_def]; tauto)
  have i2 : Set.InjOn (Function.uncurry f) {x | x ∈ plus b ×ˢ plus h} := hk.mono (by simp [Set.subset_def]; tauto)
  have i3 : Set.InjOn (Function.uncurry f) {x | x ∈ diff b ×ˢ diff h} := hk.mono (by simp [Set.subset_def]; tauto)
  have i4 : Set.InjOn (Function.uncurry f) {x | x ∈ trip b ×ˢ trip h} := hk.mono (by simp [Set.subset_def]; tauto)
  have addf (x y z w : ℤ) : f x y + f z w = f (x+z) (y+w) := by dsimp [f]; ring
  have subf (x y z w : ℤ) : f x y - f z w = f (x-z) (y-w) := by dsimp [f]; ring
  have hplus := inter b h b h f f (·+·) (·+·) (·+·) f addf
  have hdiff := inter b h b h f f (·-·) (·-·) (·-·) f subf
  have htrip := inter (plus b) (plus h) b h f f (·-·) (·-·) (·-·) f subf
  refine ⟨mix b h f,?_,?_,?_,?_,?_⟩
  · rw [mix_as_map]
    exact (hb.product hh).map_on i1
  · rw [mix_as_map]; simp
  · rw [plus,hplus,mass_mix _ _ _ _ i2]
  · rw [diff,hdiff,mass_mix _ _ _ _ i3]
  · change mass p (mix (plus (mix b h f)) (mix b h f) (·-·)) = _
    rw [plus,hplus,htrip,mass_mix _ _ _ _ i4]
lemma powProf {p n s d t : ℝ} (hb : prof p n s d t) (k : ℕ) : prof p (n^k) (s^k) (d^k) (t^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact ⟨{0}, by simp, by simp, by simp [mass,mix], by simp [mass,mix], by simp [mass,mix]⟩
  | succ k ih => simpa only [pow_succ] using multProf ih hb

lemma dom {a b : ℝ} (hb : 0 ≤ b) (ha : b<a) (K : ℝ) : ∃ n : ℕ, K*b^n < a^n := by
  rcases hb.eq_or_lt with rfl|hb
  · exact ⟨1, by simpa using ha⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt K ((one_lt_div hb).mpr ha)
  rw [div_pow, lt_div_iff₀ (pow_pos hb _)] at hn
  exact ⟨n,hn⟩
lemma finish {p K : ℝ} (hp : p<1) (hK : 0 < K) {s d t S T : ℝ} (hB : prof p 8 s d t) (hH : prof p 2 S S T) (hd : 0 ≤ d) (h : d<s) (hs : 2<S) (ht : 0<T) (hg : T<2*S) : goal p K := by
  obtain ⟨n,hn⟩ := dom hd h (2*K)
  have hn' : 0 < s^n-2*K*d^n := sub_pos.mpr hn
  obtain ⟨m,hm⟩ := dom (by norm_num : (0:ℝ) ≤ 2) hs (3*K*8^n/(s^n-2*K*d^n))
  rw [div_mul_eq_mul_div,div_lt_iff₀ hn'] at hm
  let B := (8:ℝ)^n*2^m
  let A := s^n*S^m
  let D := d^n*S^m
  let U := t^n*T^m
  have hgood : 0 < A - 2*K*D - 3*K*B := by dsimp [A,D,B]; linarith
  obtain ⟨k,hk⟩ := dom ht.le hg (K*(U+1)/(A-2*K*D-3*K*B))
  rw [div_mul_eq_mul_div,div_lt_iff₀ hgood,mul_pow] at hk
  have hI : prof p B A D U := multProf (powProf hB n) (powProf hH m)
  apply compareProf hp hK.le (multProf hI (powProf hH k)) (powProf hH k)
  linarith only [hk]

def hist [DecidableEq α] (s : Multiset α) := s.toFinset.val.map s.count
lemma mass_hist [DecidableEq α] (p : ℝ) (s : Multiset α) : mass p s = ((hist s).map (fun n : ℕ => (n:ℝ)^p)).sum := by simp [mass,hist,map_map,Finset.sum]
def seed : Multiset ℤ := ↑([0,2,3,4,7,11,12,14] : List ℤ)
def bit : Multiset ℤ := ↑([0,1] : List ℤ)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma seedcalc (p : ℝ) : mass p (plus seed) - mass p (diff seed) =
    3 + (2:ℝ)^p - 8*3^p + 5*4^p + 7^p - 8^p := by
  have he : hist (plus seed) + ↑[3,3,3,3,3,3,3,3,8] = hist (diff seed) + ↑[1,1,1,2,4,4,4,4,4,7] := by decide
  have h := congrArg (fun s : Multiset ℕ => (s.map (fun n : ℕ => (n:ℝ)^p)).sum) he
  norm_num [Multiset.map_add,Multiset.sum_add] at h
  rw [mass_hist,mass_hist]
  linarith
lemma bitcalc (p : ℝ) : mass p (plus bit) = 2+2^p ∧ mass p (diff bit) = 2+2^p ∧ mass p (trip bit) = 2+2*3^p := by
  rw [mass_hist,mass_hist,mass_hist]
  have h₁ : hist (plus bit) = ↑[1,1,2] := by decide
  have h₂ : hist (diff bit) = ↑[1,1,2] := by decide
  have h₃ : hist (trip bit) = ↑[1,1,3,3] := by decide
  rw [h₁,h₂,h₃]
  norm_num <;> constructor <;> ring
lemma bitineq {p : ℝ} (hp : p<1) : 2+2*(3:ℝ)^p < 2*(2+2^p) := by
  have ha : (3:ℝ)^(p-1) < (2:ℝ)^(p-1) := Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith)
  have hb : (3:ℝ)^(p-1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [Real.rpow_sub_one (by norm_num : (3:ℝ) ≠ 0),Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)] at ha
  rw [Real.rpow_sub_one (by norm_num : (3:ℝ) ≠ 0)] at hb
  linarith

lemma approxPow (a b u : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (n : ℕ)
    (h : a^n ≤ b^17) : (a^(u/17))^n ≤ b^u := by
  have hh := Real.rpow_le_rpow (pow_nonneg ha.le n) h (div_nonneg hu (by norm_num : (0:ℝ) ≤ 17))
  rw [← Real.rpow_natCast_mul ha.le, ← Real.rpow_natCast_mul hb.le] at hh
  rw [← Real.rpow_mul_natCast ha.le]
  convert hh using 2 <;> norm_num <;> ring
lemma gap (p : ℝ) (hp : p < 1) :
    0 < 3 + (2:ℝ)^p - 8*3^p + 5*4^p + 7^p - 8^p := by
  let u := 1-p
  have hu : 0 < u := sub_pos.mpr hp
  let r := (8/3 : ℝ)^(u/17)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have h₂ : r^12 ≤ (2:ℝ)^u := approxPow _ _ _ (by norm_num) (by norm_num) hu.le _ (by norm_num)
  have h₄ : r^24 ≤ (4:ℝ)^u := approxPow _ _ _ (by norm_num) (by norm_num) hu.le _ (by norm_num)
  have h₈ : r^36 ≤ (8:ℝ)^u := approxPow _ _ _ (by norm_num) (by norm_num) hu.le _ (by norm_num)
  have h₇ : r^2 ≤ (8/7:ℝ)^u := approxPow _ _ _ (by norm_num) (by norm_num) hu.le _ (by norm_num)
  have heq : r^17 = (8/3:ℝ)^u := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 8/3)]
    congr 1 <;> norm_num
  have hpoly : 0 < 3*r^36 + 2*r^24 +20*r^12+7*r^2-24*r^17-8 := by
    let t := r-1
    have ht : 0 < t := sub_pos.mpr hr
    have hrt : r = t+1 := by dsimp [t]; ring
    rw [hrt]
    ring_nf
    positivity
  have he (a : ℝ) (ha : 0 < a) : 8^u * a^p = a*(8/a)^u := by
    rw [Real.div_rpow (by norm_num) ha.le, ← mul_div_assoc, eq_div_iff (Real.rpow_pos_of_pos ha u).ne', mul_assoc, ← Real.rpow_add ha]
    simp [u, mul_comm]
  have h₃ := he 3 (by norm_num)
  have h₂' := he 2 (by norm_num)
  have h₄' := he 4 (by norm_num)
  have h₇' := he 7 (by norm_num)
  have h₈' := he 8 (by norm_num)
  norm_num at h₃ h₂' h₄' h₇' h₈'
  by_contra! hh
  have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (8:ℝ)^u by positivity) hh
  rw [heq] at hpoly
  linarith only [hm, h₃, h₂', h₄', h₇', h₈', hpoly, h₂,h₄,h₈,h₇]

lemma unbounded (p K : ℝ) (hp : p < 1) (hK : 0 < K) : goal p K := by
  have hB : prof p 8 (mass p (plus seed)) (mass p (diff seed)) (mass p (trip seed)) := ⟨seed, by decide, by norm_num [seed], rfl,rfl,rfl⟩
  have hH : prof p 2 (2+2^p) (2+2^p) (2+2*3^p) := ⟨bit, by decide, by norm_num [bit],bitcalc p⟩
  exact finish hp hK hB hH (Finset.sum_nonneg (fun _ _ => by positivity)) (by linarith only [seedcalc p,gap p hp]) (by have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p; linarith) (by positivity) (bitineq hp)
end C

theorem OMA.solution : type_of% @OMA.S_mo_447880.main := by
  exact ⟨C.endpoint, C.unbounded⟩