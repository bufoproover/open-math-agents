import OMAStatements.S_mo_330784

open SimpleGraph Finset
namespace OMA.StarProof
variable {V : Type*}

lemma endpoints [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ z, H.degree z ≤ 2) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : H.degree u ≤ 1) (hv : H.degree v ≤ 1) (hw : H.degree w ≤ 1)
    (h1 : H.Reachable u v) (h2 : H.Reachable u w) : False := by
  classical
  let Cp := H.connectedComponentMk u
  let K := Cp.toSimpleGraph
  let u' : ↥Cp := ⟨u, rfl⟩
  let v' : ↥Cp := ⟨v, ConnectedComponent.sound h1.symm⟩
  let w' : ↥Cp := ⟨w, ConnectedComponent.sound h2.symm⟩
  have hdegK (z : ↥Cp) : K.degree z ≤ H.degree z.1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, mem_neighborFinset] at ht ⊢
      exact ht
    · exact fun _ _ _ _ h => Subtype.ext h
  let T : Finset ↥Cp := {u', v', w'}
  have hT : T.card = 3 := by
    simp [T, u', v', w', Subtype.ext_iff, huv, huw, hvw, Finset.card_insert_of_notMem]
  have hn := Finset.card_le_card (Finset.subset_univ T)
  rw [hT, Finset.card_univ] at hn
  have hsum : ∑ z : ↥Cp, K.degree z ≤ 2 * Fintype.card ↥Cp - 3 := by
    have he := Finset.sum_sdiff (f := fun z => K.degree z) (Finset.subset_univ T)
    have ht : ∑ z ∈ T, K.degree z ≤ ∑ _z ∈ T, 1 := by
      apply Finset.sum_le_sum
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (hdegK _).trans hu
      · exact (hdegK _).trans hv
      · exact (hdegK _).trans hw
    have hr : ∑ z ∈ (Finset.univ \ T), K.degree z ≤ ∑ _z ∈ (Finset.univ \ T), 2 :=
      Finset.sum_le_sum fun z _ => (hdegK z).trans (hdeg z.1)
    simp [hT, Finset.card_univ_sdiff, mul_comm] at ht hr
    omega
  have hand := K.sum_degrees_eq_twice_card_edges
  have edges : Fintype.card ↥Cp ≤ K.edgeFinset.card + 1 := by
    have hc := Cp.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card, ← edgeFinset] at hc
  omega

abbrev Paint (V : Type*) := V → V → Option ℕ

def Missing (c : Paint V) (x : V) (a : ℕ) : Prop := ∀ y, c x y ≠ some a

structure Good (P : Finset ℕ) (c : Paint V) : Prop where
  symm : ∀ x y, c x y = c y x
  diag : ∀ x, c x x = none
  inj : ∀ {x y z a}, c x y = some a → c x z = some a → y = z
  pal : ∀ {x y a}, c x y = some a → a ∈ P

lemma row_bound [Fintype V] {P : Finset ℕ} {c : Paint V} (hc : Good P c)
    {H : SimpleGraph V} [DecidableRel H.Adj] {x : V} {Q : Finset ℕ}
    (h : ∀ y, H.Adj x y → ∃ a ∈ Q, c x y = some a) : H.degree x ≤ Q.card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun y => (c x y).getD 0) ?_ ?_
  · intro y hy
    simp only [Finset.mem_coe, mem_neighborFinset] at hy
    obtain ⟨a, ha, he⟩ := h y hy
    simpa [he] using ha
  · intro y hy z hz he
    simp only [Finset.mem_coe, mem_neighborFinset] at hy hz
    obtain ⟨a, _, ha⟩ := h y hy
    obtain ⟨b, _, hb⟩ := h z hz
    simp [ha, hb] at he
    exact hc.inj ha (he ▸ hb)

lemma kempe [Fintype V] {P : Finset ℕ} {c : Paint V} (hc : Good P c) {a b : ℕ}
    (ha : a ∈ P) (hb : b ∈ P) (r : V) :
    ∃ (d : Paint V) (R : V → Prop), Good P d ∧ R r ∧
      (∀ x y, d x y = none ↔ c x y = none) ∧
      (∀ x i, (R x → (Missing d x (Equiv.swap a b i) ↔ Missing c x i)) ∧
        (¬ R x → (Missing d x i ↔ Missing c x i))) ∧
      ∀ x y z, x ≠ y → x ≠ z → y ≠ z → R x → R y → R z →
        Missing c x b → Missing c y b → Missing c z b → False := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => c x y = some a ∨ c x y = some b
    symm.symm x y h := by simpa [hc.symm x y] using h
    loopless.irrefl x h := by simp [hc.diag] at h }
  let R := H.Reachable r
  let p : V → Equiv.Perm ℕ := fun x => if R x then Equiv.swap a b else Equiv.refl _
  have hp (x : V) (i : ℕ) : p x i ∈ P ↔ i ∈ P := by
    by_cases h : R x
    · simp only [p, if_pos h]
      by_cases h₁ : i = a
      · subst i; simp [hb, ha]
      by_cases h₂ : i = b
      · subst i; simp [hb, ha]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · simp [p, h]
  let d : Paint V := fun x y => (c x y).map (p x)
  have hnone (x y : V) : d x y = none ↔ c x y = none := by simp [d]
  have hcolor (x y : V) (i : ℕ) : d x y = some (p x i) ↔ c x y = some i := by
    cases h : c x y <;> simp [d, h, (p x).injective.eq_iff]
  refine ⟨d, R, ⟨?_, fun x => (hnone x x).2 (hc.diag x), ?_, ?_⟩,
    Reachable.refl _, hnone, ?_, ?_⟩
  · intro x y
    by_cases h : H.Adj x y
    · have hr : R x ↔ R y := ⟨fun hx => hx.trans h.reachable, fun hy => hy.trans h.symm.reachable⟩
      simp [d, p, hc.symm x y, hr]
    · change (c x y).map (p x) = (c y x).map (p y)
      rw [← hc.symm x y]
      cases e : c x y with
      | none => rfl
      | some i =>
        have h' : i ≠ a ∧ i ≠ b := by simpa [H, e, not_or] using h
        have hf (t : V) : p t i = i := by
          by_cases hh : R t <;> simp [p, hh, Equiv.swap_apply_of_ne_of_ne h'.1 h'.2]
        simp [hf]
  · intro x y z i hy hz
    let j := (p x).symm i
    have hj : p x j = i := (p x).apply_symm_apply i
    exact hc.inj ((hcolor x y j).1 (by rwa [hj])) ((hcolor x z j).1 (by rwa [hj]))
  · intro x y i hi
    let j := (p x).symm i
    have hj : p x j = i := (p x).apply_symm_apply i
    rw [← hj]
    exact (hp x j).2 (hc.pal ((hcolor x y j).1 (by rwa [hj])))
  · intro x i
    have eq : Missing d x (p x i) ↔ Missing c x i := forall_congr' fun y => not_congr (hcolor x y i)
    exact ⟨fun h => by simpa [p, h] using eq, fun h => by simpa [p, h] using eq⟩
  · intro x y z hxy hxz hyz hx hy hz mx my mz
    letI : DecidableRel H.Adj := Classical.decRel _
    have hh (t : V) : H.degree t ≤ 2 := by
      refine (row_bound hc (H := H) (x := t) (Q := {a,b}) ?_).trans Finset.card_le_two
      intro w hw
      rcases hw with h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨b, by simp, h⟩
    have hl (t : V) (mt : Missing c t b) : H.degree t ≤ 1 := by
      simpa using (row_bound hc (H := H) (Q := {a}) (x := t) fun w (hw : H.Adj t w) =>
        ⟨a, by simp, hw.resolve_right (mt w)⟩)
    exact endpoints hh hxy hxz hyz (hl x mx) (hl y my) (hl z mz) (hx.symm.trans hy) (hx.symm.trans hz)

lemma count_marks (P : Finset ℕ) (S : Finset V) (m : V → Finset ℕ)
    (hsub : ∀ x ∈ S, m x ⊆ P) :
    ∑ a ∈ P, (S.filter fun x => a ∈ m x).card = ∑ x ∈ S, (m x).card := by
  classical
  calc
    _ = ∑ a ∈ P, ∑ x ∈ S, if a ∈ m x then 1 else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      have he : (P.filter fun a => a ∈ m x) = m x := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨hsub x hx h, h⟩⟩
      rw [← Finset.sum_filter, he]
      simp

lemma zero_large [DecidableEq V] (P : Finset ℕ) (S : Finset V) (m : V → Finset ℕ)
    (hsub : ∀ x ∈ S, m x ⊆ P) (hS : S.card ≤ P.card)
    (j : V) (hj : j ∈ S) (hsize : ∀ x ∈ S, (m x).card = if x = j then 1 else 2)
    (hs : ∀ a ∈ P, (S.filter fun x => a ∈ m x).card ≠ 1) :
    ∃ a ∈ P, (∀ x ∈ S, a ∉ m x) ∧ ∃ b ∈ P, 2 < (S.filter fun x => b ∈ m x).card := by
  classical
  let f := fun a : ℕ => (S.filter fun x => a ∈ m x).card
  have hsum : ∑ a ∈ P, f a = 2 * (S.erase j).card + 1 := by
    rw [show ∑ a ∈ P, f a = _ from count_marks P S m hsub, ← Finset.sum_erase_add _ _ hj, hsize j hj, if_pos rfl]
    congr 1
    calc
      _ = ∑ _x ∈ S.erase j, 2 := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hsize x (Finset.mem_of_mem_erase hx), if_neg (Finset.ne_of_mem_erase hx)]
      _ = _ := by simp [mul_comm]
  have hzero : ∃ a ∈ P, f a = 0 := by
    by_contra! hh
    have hl : ∑ _a ∈ P, 2 ≤ ∑ a ∈ P, f a := Finset.sum_le_sum fun a ha => by
      have h₀ : f a ≠ 0 := hh a ha
      have h₁ : f a ≠ 1 := hs a ha
      omega
    have he := Finset.card_erase_add_one hj
    simp at hl
    omega
  obtain ⟨a, ha, haz⟩ := hzero
  refine ⟨a, ha, ?_, ?_⟩
  · intro x hx hm
    have hmem : x ∈ S.filter (fun x => a ∈ m x) := Finset.mem_filter.mpr ⟨hx, hm⟩
    have he : 0 < f a := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  · by_contra! hh
    have he : ∑ b ∈ P, f b = 2 * (P.filter fun b => f b = 2).card := by
      calc
        _ = ∑ b ∈ P, if f b = 2 then 2 else 0 := by
          apply Finset.sum_congr rfl
          intro b hb
          have h₁ : f b ≠ 1 := hs b hb
          have h₂ : f b ≤ 2 := hh b hb
          split <;> omega
        _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]
    omega

variable [DecidableEq V]

def Marks (c : Paint V) (P : Finset ℕ) (S : Finset V) (j : V) (m : V → Finset ℕ) : Prop :=
  ∀ x ∈ S, (m x).card = (if x = j then 1 else 2 : ℕ) ∧ ∀ a ∈ m x, a ∈ P ∧ Missing c x a

lemma unique_mark [Fintype V] {P : Finset ℕ} {S : Finset V} {j : V} {c : Paint V} {m : V → Finset ℕ}
    (hc : Good P c) (hm : Marks c P S j m) (hj : j ∈ S) (hS : S.card ≤ P.card) :
    ∃ (d : Paint V) (m' : V → Finset ℕ) (a : ℕ) (u : V), Good P d ∧ Marks d P S j m' ∧
      (∀ x y, d x y = none ↔ c x y = none) ∧ u ∈ S ∧ a ∈ m' u ∧
      (∀ x ∈ S, a ∈ m' x → x = u) := by
  classical
  let Q : ℕ → Prop := fun n => ∃ (d : Paint V) (m' : V → Finset ℕ),
    Good P d ∧ Marks d P S j m' ∧ (∀ x y, d x y = none ↔ c x y = none) ∧ (S.biUnion m').card = n
  have q0 : Q ((S.biUnion m).card) := ⟨c, m, hc, hm, fun _ _ => Iff.rfl, rfl⟩
  have bound {d : Paint V} {m' : V → Finset ℕ} (hd : Marks d P S j m') : S.biUnion m' ⊆ P := by
    intro a ha
    obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp ha
    exact ((hd x hx).2 a hax).1
  obtain ⟨d, g, hd, hg, he, hn⟩ := Nat.findGreatest_spec (Finset.card_le_card (bound hm)) q0
  by_cases hs : ∃ a ∈ P, (S.filter fun x => a ∈ g x).card = 1
  · obtain ⟨a, _, ha⟩ := hs
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp ha
    have hmem : u ∈ S.filter (fun x => a ∈ g x) := by rw [hu]; simp
    have hh := Finset.mem_filter.mp hmem
    refine ⟨d, g, a, u, hd, hg, he, hh.1, hh.2, ?_⟩
    intro x hx hax
    have h : x ∈ S.filter (fun x => a ∈ g x) := Finset.mem_filter.mpr ⟨hx,hax⟩
    simpa [hu] using h
  · push Not at hs
    obtain ⟨a, ha, ha0, b, hb, hb3⟩ := zero_large P S g
      (fun x hx _ hi => ((hg x hx).2 _ hi).1) hS j hj (fun x hx => (hg x hx).1) hs
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun x => b ∈ g x).card)
    obtain ⟨hrs, hrb⟩ := Finset.mem_filter.mp hr
    obtain ⟨e, R, heG, hRr, hed, hmiss, hend⟩ := kempe hd ha hb r
    let q : V → Finset ℕ := fun x => if R x then (g x).map (Equiv.swap a b).toEmbedding else g x
    have hq : Marks e P S j q := by
      intro x hx
      by_cases hxR : R x
      · simp only [q, if_pos hxR, Finset.card_map]
        refine ⟨(hg x hx).1, ?_⟩
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hi
        obtain ⟨htp, htm⟩ := (hg x hx).2 t ht
        refine ⟨?_, ((hmiss x t).1 hxR).2 htm⟩
        by_cases htb : t = b
        · subst t; simpa using ha
        · simpa [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem ht (ha0 x hx)) htb] using htp
      · simpa only [q, if_neg hxR] using
          (show (g x).card = (if x = j then 1 else 2) ∧ ∀ i ∈ g x, i ∈ P ∧ Missing e x i from
            ⟨(hg x hx).1, fun i hi => ⟨((hg x hx).2 i hi).1,
              ((hmiss x i).2 hxR).2 ((hg x hx).2 i hi).2⟩⟩)
    have hbkeep : b ∈ S.biUnion q := by
      obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp hb3
      simp only [Finset.mem_filter] at hx hy hz
      have hh : ¬ R x ∨ ¬ R y ∨ ¬ R z := by
        by_contra! h
        exact hend x y z hxy hxz hyz h.1 h.2.1 h.2.2 ((hg x hx.1).2 b hx.2).2
          ((hg y hy.1).2 b hy.2).2 ((hg z hz.1).2 b hz.2).2
      rcases hh with h | h | h
      · exact Finset.mem_biUnion.mpr ⟨x,hx.1,by simpa [q,h] using hx.2⟩
      · exact Finset.mem_biUnion.mpr ⟨y,hy.1,by simpa [q,h] using hy.2⟩
      · exact Finset.mem_biUnion.mpr ⟨z,hz.1,by simpa [q,h] using hz.2⟩
    have hsubset : S.biUnion g ⊆ S.biUnion q := by
      intro i hi
      obtain ⟨x, hx, hi⟩ := Finset.mem_biUnion.mp hi
      by_cases hib : i = b
      · exact hib ▸ hbkeep
      refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
      by_cases hR : R x
      · simp only [q, if_pos hR]
        exact Finset.mem_map.mpr ⟨i, hi, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi (ha0 x hx)) hib⟩
      · simpa [q, hR] using hi
    have hanew : a ∈ S.biUnion q := by
      refine Finset.mem_biUnion.mpr ⟨r, hrs, ?_⟩
      simp only [q, if_pos hRr]
      exact Finset.mem_map.mpr ⟨b, hrb, Equiv.swap_apply_right a b⟩
    have haold : a ∉ S.biUnion g := by
      intro ht
      obtain ⟨x,hx,ht⟩ := Finset.mem_biUnion.mp ht
      exact ha0 x hx ht
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, fun h => haold (h ▸ hanew)⟩)
    have hgmax := Nat.le_findGreatest (Finset.card_le_card (bound hq))
      (show Q (S.biUnion q).card from ⟨e, q, heG, hq, fun x y => (hed x y).trans (he x y), rfl⟩)
    exact False.elim ((not_lt_of_ge (hn ▸ hgmax)) hlt)

def Near (c : Paint V) (P : Finset ℕ) (S : Finset V) : Prop :=
  S.Nonempty → ∃ j ∈ S, ∀ x ∈ S, ∃ t : Finset ℕ,
    (if x = j then 1 else 2 : ℕ) ≤ t.card ∧ ∀ a ∈ t, a ∈ P ∧ Missing c x a

def dropColor (c : Paint V) (a : ℕ) : Paint V := fun x y => if c x y = some a then none else c x y

lemma drop_good {P : Finset ℕ} {c : Paint V} (hc : Good P c) (a : ℕ) : Good (P.erase a) (dropColor c a) := by
  have h (x y i) : dropColor c a x y = some i → c x y = some i ∧ i ≠ a := by
    unfold dropColor
    split
    · simp
    · rename_i hh
      intro hi
      exact ⟨hi, fun he => hh (he ▸ hi)⟩
  refine ⟨fun x y => by simp [dropColor, hc.symm x y], fun x => by simp [dropColor, hc.diag], ?_, ?_⟩
  · intro x y z i hy hz
    exact hc.inj (h x y i hy).1 (h x z i hz).1
  · intro x y i hi
    have hh := h x y i hi
    exact Finset.mem_erase.mpr ⟨hh.2, hc.pal hh.1⟩

def Pair (x y u v : V) : Prop := (u = x ∧ v = y) ∨ (u = y ∧ v = x)

lemma overlay {P : Finset ℕ} {c d : Paint V} {a : ℕ} {x y : V} (hc : Good P c)
    (hd : Good (P.erase a) d) (ha : a ∈ P) (hxy : x ≠ y) (hx : Missing c x a) (hy : Missing c y a) :
    ∃ e : Paint V, Good P e ∧ ∀ u v, e u v ≠ none ↔ d u v ≠ none ∨ c u v = some a ∨ Pair x y u v := by
  classical
  let B := fun u v => c u v = some a ∨ Pair x y u v
  let e : Paint V := fun u v => if B u v then some a else d u v
  have hb (u v : V) : B u v ↔ B v u := by
    unfold B Pair
    rw [hc.symm u v]
    tauto
  have hh (u v i) (he : e u v = some i) : (B u v ∧ i = a) ∨ (d u v = some i ∧ i ≠ a) := by
    by_cases h : B u v
    · left; simpa [e, h, eq_comm] using he
    · have hh : d u v = some i := by simpa [e, h] using he
      exact Or.inr ⟨hh, (Finset.mem_erase.mp (hd.pal hh)).1⟩
  refine ⟨e, ⟨fun u v => by simp [e, hb u v, hd.symm u v], ?_, ?_, ?_⟩, ?_⟩
  · intro u
    have h : ¬ B u u := by
      simp only [B, Pair, hc.diag, reduceCtorEq, false_or]
      rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> exact hxy (by aesop)
    simp [e, h, hd.diag]
  · intro u v w i hv hw
    have aux (t s : V) (ht : c u t = some a) (hs : Pair x y u s) : False := by
      rcases hs with ⟨hu, _⟩ | ⟨hu, _⟩
      · exact hx t (by simpa [hu] using ht)
      · exact hy t (by simpa [hu] using ht)
    rcases hh u v i hv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases hh u w i hw with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · rcases h₁ with h₁ | h₁ <;> rcases h₃ with h₃ | h₃
      · exact hc.inj h₁ h₃
      · exact False.elim (aux _ _ h₁ h₃)
      · exact False.elim (aux _ _ h₃ h₁)
      · unfold Pair at h₁ h₃
        aesop
    · exact False.elim (h₄ h₂)
    · exact False.elim (h₂ h₄)
    · exact hd.inj h₁ h₃
  · intro u v i h
    rcases hh u v i h with ⟨_,rfl⟩ | ⟨h',_⟩
    · exact ha
    · exact Finset.mem_of_mem_erase (hd.pal h')
  · intro u v
    change e u v ≠ none ↔ d u v ≠ none ∨ B u v
    by_cases h : B u v <;> simp [e, h]

set_option maxHeartbeats 800000 in
lemma star_extend [Fintype V] (P : Finset ℕ) (S : Finset V) (x : V) (c : Paint V)
    (hc : Good P c) (hcx : ∀ v, c x v = none) (hx : x ∉ S)
    (hcard : S.card ≤ P.card) (hm : Near c P S) :
    ∃ d : Paint V, Good P d ∧ ∀ u v, d u v ≠ none ↔ c u v ≠ none ∨
      (u = x ∧ v ∈ S) ∨ (v = x ∧ u ∈ S) := by
  classical
  induction S using Finset.strongInductionOn generalizing P c with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨j, hj, hm⟩ := hm hS
      have ex (t : V) (ht : t ∈ S) : ∃ f : Finset ℕ,
          f.card = (if t = j then 1 else 2) ∧ ∀ a ∈ f, a ∈ P ∧ Missing c t a := by
        obtain ⟨f, hf, hf'⟩ := hm t ht
        obtain ⟨g, hg, hg'⟩ := Finset.exists_subset_card_eq hf
        exact ⟨g, hg', fun a ha => hf' a (hg ha)⟩
      let m := fun t => if ht : t ∈ S then Classical.choose (ex t ht) else ∅
      have hm' : Marks c P S j m := by
        intro t ht
        simpa only [m, dif_pos ht] using Classical.choose_spec (ex t ht)
      obtain ⟨d, g, a, y, hd, hg, he, hy, hay, hu⟩ := unique_mark hc hm' hj hcard
      have ha := ((hg y hy).2 a hay).1
      have hya := ((hg y hy).2 a hay).2
      have hdn v : d x v = none := (he x v).2 (hcx v)
      have hnd : Near (dropColor d a) (P.erase a) (S.erase y) := by
        intro hne
        obtain ⟨k, hk⟩ := hne
        let j' := if j = y then k else j
        have hj' : j' ∈ S.erase y := by
          by_cases heq : j = y <;> simp [j', heq, hk, hj]
        refine ⟨j', hj', ?_⟩
        intro t ht
        have ht' := Finset.mem_erase.mp ht
        refine ⟨g t, ?_, ?_⟩
        · rw [(hg t ht'.2).1]
          by_cases heq : j = y
          · have htj : t ≠ j := by simpa [heq] using ht'.1
            simp only [j', if_pos heq, if_neg htj]
            split <;> omega
          · simp [j', heq]
        · intro i hi
          obtain ⟨hip, him⟩ := (hg t ht'.2).2 i hi
          have hia : i ≠ a := fun eq => ht'.1 (hu t ht'.2 (eq ▸ hi))
          refine ⟨Finset.mem_erase.mpr ⟨hia, hip⟩, ?_⟩
          intro v
          simp [dropColor, him v]
      obtain ⟨f, hf, hfs⟩ := ih (S.erase y) (Finset.erase_ssubset hy) (P.erase a) (dropColor d a)
        (drop_good hd a) (fun v => by simp [dropColor, hdn v])
        (fun h => hx (Finset.mem_of_mem_erase h))
        (by rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem ha]; omega) hnd
      obtain ⟨e, hg', hes⟩ := overlay hd hf ha (show x ≠ y from fun eq => hx (by simpa [eq] using hy))
        (fun v => by simp [hdn v]) hya
      refine ⟨e, hg', ?_⟩
      intro u v
      rw [hes, hfs]
      have hh : c u v ≠ none ↔ d u v ≠ none := (not_congr (he u v)).symm
      have h1 : d u v ≠ none ↔ dropColor d a u v ≠ none ∨ d u v = some a := by
        by_cases h : d u v = some a <;> simp [dropColor, h]
      have h2 (t : V) : t ∈ S ↔ t ∈ S.erase y ∨ t = y := by
        by_cases h : t = y <;> simp [h,hy]
      rw [hh, h1, h2 u, h2 v]
      unfold Pair
      tauto
    · exact ⟨c, hc, by simp [Finset.not_nonempty_iff_eq_empty.mp hS]⟩

variable [Fintype V]

lemma card_missing {P : Finset ℕ} {c : Paint V} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hs : ∀ x y, c x y ≠ none ↔ H.Adj x y) (x : V) :
    ∃ t : Finset ℕ, P.card - H.degree x ≤ t.card ∧ ∀ a ∈ t, a ∈ P ∧ Missing c x a := by
  classical
  let t := P.filter (Missing c x)
  have hb : (P.filter fun a => ¬Missing c x a) ⊆ (H.neighborFinset x).image (fun y => (c x y).getD 0) := by
    intro a ha
    obtain ⟨_, h⟩ := Finset.mem_filter.mp ha
    unfold Missing at h
    push Not at h
    obtain ⟨y, hy⟩ := h
    have hxy := (hs x y).1 (by simp [hy])
    exact Finset.mem_image.mpr ⟨y, by simpa using hxy, by simp [hy]⟩
  have hl := (Finset.card_le_card hb).trans Finset.card_image_le
  have hsum := Finset.card_filter_add_card_filter_not (s := P) (p := Missing c x)
  rw [card_neighborFinset_eq_degree] at hl
  exact ⟨t, by dsimp [t]; omega, fun a ha => Finset.mem_filter.mp ha⟩

lemma degree_drop {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : H ≤ G) {x y : V} (hxy : G.Adj x y) (hn : ¬ H.Adj x y) : H.degree x < G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [mem_neighborFinset] at hz ⊢
    exact hle hz
  · intro he
    have h : y ∈ G.neighborFinset x := by simpa using hxy
    rw [← he] at h
    exact hn (by simpa using h)

lemma fournier (P : Finset ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x ≤ P.card) (hi : ∀ x y, G.Adj x y → G.degree x < P.card ∨ G.degree y < P.card) :
    ∃ c : Paint V, Good P c ∧ ∀ x y, c x y ≠ none ↔ G.Adj x y := by
  classical
  suffices aux : ∀ n (H : SimpleGraph V) [DecidableRel H.Adj], H.edgeFinset.card = n →
      (∀ x, H.degree x ≤ P.card) → (∀ x y, H.Adj x y → H.degree x < P.card ∨ H.degree y < P.card) →
      ∃ c : Paint V, Good P c ∧ ∀ x y, c x y ≠ none ↔ H.Adj x y by
    exact aux _ G rfl hd hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H inst hn hdeg hind
    by_cases hex : ∃ x y, H.Adj x y
    · obtain ⟨s, t, hst⟩ := hex
      have kp : 0 < P.card := hst.degree_pos_left.trans_le (hdeg s)
      obtain ⟨x, hp, hl⟩ : ∃ x, 0 < H.degree x ∧ ∀ y, H.Adj x y → H.degree y < P.card := by
        by_cases h : ∃ x, H.degree x = P.card
        · obtain ⟨x,hx⟩ := h
          exact ⟨x, hx ▸ kp, fun y hy => (hind x y hy).resolve_left (by omega)⟩
        · exact ⟨s, hst.degree_pos_left, fun y _ => lt_of_le_of_ne (hdeg y) (fun h' => h ⟨y,h'⟩)⟩
      let K := H.deleteIncidenceSet x
      have hle : K ≤ H := H.deleteIncidenceSet_le x
      have hdec : K.edgeFinset.card < n := by
        rw [show K.edgeFinset.card = H.edgeFinset.card - H.degree x from H.card_edgeFinset_deleteIncidenceSet x, hn]
        have hh := H.degree_le_card_edgeFinset x
        omega
      obtain ⟨c,hc,hs⟩ := ih _ hdec K rfl
        (fun y => (degree_le_of_le hle).trans (hdeg y))
        (fun y z hyz => (hind y z (hle hyz)).imp ((degree_le_of_le hle).trans_lt) ((degree_le_of_le hle).trans_lt))
      let S := H.neighborFinset x
      have hx : x ∉ S := by simp [S]
      have hnear : Near c P S := by
        rintro ⟨j,hj⟩
        refine ⟨j,hj,?_⟩
        intro y hy
        have hy' : H.Adj x y := by simpa [S] using hy
        have hdrop := degree_drop (H := K) hle hy'.symm (by simp [K, deleteIncidenceSet_adj])
        obtain ⟨f,hf,hf'⟩ := card_missing hs y
        refine ⟨f, ?_, hf'⟩
        have hll := hl y hy'
        split <;> omega
      obtain ⟨d,hd',hds⟩ := star_extend P S x c hc (fun v => by simpa [K, deleteIncidenceSet_adj] using not_congr (hs x v))
        hx (by simpa [S] using hdeg x) hnear
      refine ⟨d,hd',?_⟩
      intro u v
      rw [hds, hs]
      simp only [S, mem_neighborFinset, K, deleteIncidenceSet_adj]
      by_cases hu : u = x
      · subst u; simp
      by_cases hv : v = x
      · subst v; simp [hu, adj_comm]
      simp [hu, hv]
    · refine ⟨fun _ _ => none, ⟨fun _ _ => rfl, fun _ => rfl, by simp, by simp⟩, ?_⟩
      intro x y
      have h : ¬ H.Adj x y := fun h => hex ⟨x,y,h⟩
      simp [h]

def Covered (A : Finset (Sym2 V)) (x : V) : Prop := ∃ e ∈ A, x ∈ e

def Overlap (e f : Sym2 V) : Prop := ∃ x : V, x ∈ e ∧ x ∈ f

structure Extra (G : SimpleGraph V) (A M : Finset (Sym2 V)) : Prop where
  sub : ∀ e ∈ M, e ∈ G.edgeSet
  avoid : ∀ e ∈ M, ∀ f ∈ A, ¬ Overlap e f
  proper : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ Overlap e f

lemma extra (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset (Sym2 V)) :
    ∃ M, Extra G A M ∧ ∀ x y, G.Adj x y → Covered (A ∪ M) x ∨ Covered (A ∪ M) y := by
  classical
  let Q := fun n : ℕ => ∃ M : Finset (Sym2 V), Extra G A M ∧ M.card = n
  have h0 : Q 0 := ⟨∅, ⟨by simp, by simp, by simp⟩, rfl⟩
  obtain ⟨M, hm, hn⟩ := Nat.findGreatest_spec (Nat.zero_le G.edgeFinset.card) h0
  refine ⟨M, hm, ?_⟩
  intro x y hxy
  by_contra! hab
  let e : Sym2 V := s(x,y)
  have havoid (v) (hv : v ∈ e) : ¬ Covered (A ∪ M) v := by
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hab.1
    · exact hab.2
  have hA {f} (hf : f ∈ A) : ¬ Overlap e f := by
    rintro ⟨v,hv,hvf⟩
    exact havoid v hv ⟨f, Finset.mem_union_left _ hf, hvf⟩
  have hM {f} (hf : f ∈ M) : ¬ Overlap e f := by
    rintro ⟨v,hv,hvf⟩
    exact havoid v hv ⟨f, Finset.mem_union_right _ hf, hvf⟩
  have hem : e ∉ M := fun he => hM he ⟨x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have hnew : Extra G A (insert e M) := by
    constructor
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hxy
      · exact hm.sub f hf
    · intro f hf g hg
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hA hg
      · exact hm.avoid f hf g hg
    · intro f hf g hg hne hov
      rcases Finset.mem_insert.mp hf with rfl | hf <;> rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hne rfl
      · exact hM hg hov
      · obtain ⟨v,hvf,hvg⟩ := hov
        exact hM hf ⟨v,hvg,hvf⟩
      · exact hm.proper f hf g hg hne hov
  have hbound : (insert e M).card ≤ G.edgeFinset.card :=
    Finset.card_le_card (fun f hf => by simpa using hnew.sub f hf)
  have hh := Nat.le_findGreatest hbound (show Q (insert e M).card from ⟨_, hnew, rfl⟩)
  rw [← hn, Finset.card_insert_of_notMem hem] at hh
  omega

lemma paint_to_label {G : SimpleGraph V} {n : ℕ} {T : Finset (Sym2 V)} {c : Paint V}
    (hc : Good (Finset.range n) c)
    (hs : ∀ x y, c x y ≠ none ↔ (G.deleteEdges (T : Set (Sym2 V))).Adj x y) :
    ∃ f : G.EdgeLabeling (Fin (n+1)), (∀ e : G.edgeSet, e.val ∈ T → f e = Fin.last n) ∧
      ∀ e e' : G.edgeSet, G.lineGraph.Adj e e' → ¬ (e.val ∈ T ∧ e'.val ∈ T) → f e ≠ f e' := by
  classical
  let g : Sym2 V → Option ℕ := Sym2.lift ⟨c,hc.symm⟩
  have hg (x y : V) : g s(x,y) = c x y := rfl
  have get (e : Sym2 V) : e ∈ G.edgeSet → e ∉ T → ∃ a < n, g e = some a := by
    refine Sym2.inductionOn e ?_
    intro x y he ht
    have hn := (hs x y).2 (SimpleGraph.deleteEdges_adj.mpr ⟨he, ht⟩)
    cases h : c x y with
    | none => contradiction
    | some a => exact ⟨a, Finset.mem_range.mp (hc.pal h), (hg x y).trans h⟩
  let f : G.EdgeLabeling (Fin (n+1)) := fun e =>
    if h : e.val ∈ T then Fin.last n else
      ⟨(g e.val).getD 0, by
        obtain ⟨a, ha, he⟩ := get e.val e.prop h
        simpa [he] using Nat.lt_succ_of_lt ha⟩
  have fT (e : G.edgeSet) (he : e.val ∈ T) : f e = Fin.last n := by simp [f,he]
  have fnT (e : G.edgeSet) (he : e.val ∉ T) : (f e).val = (g e.val).getD 0 := by simp [f,he]
  have lt (e : G.edgeSet) (he : e.val ∉ T) : (f e).val < n := by
    obtain ⟨a, ha, hh⟩ := get e.val e.prop he
    simpa [fnT e he, hh] using ha
  refine ⟨f, fT, ?_⟩
  intro e e' hline hT hcol
  by_cases h₁ : e.val ∈ T
  · have h₂ := lt e' (fun h => hT ⟨h₁,h⟩)
    rw [← hcol, fT e h₁] at h₂
    exact (Nat.lt_irrefl n) h₂
  by_cases h₂ : e'.val ∈ T
  · have hx := lt e h₁
    rw [hcol, fT e' h₂] at hx
    exact (Nat.lt_irrefl n) hx
  obtain ⟨x,hx,hx'⟩ := hline.2
  obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hx
  obtain ⟨z,hz⟩ := Sym2.mem_iff_exists.mp hx'
  obtain ⟨a,_,ha⟩ := get e.val e.prop h₁
  obtain ⟨b,_,hb⟩ := get e'.val e'.prop h₂
  have hab := congrArg Fin.val hcol
  rw [fnT e h₁, fnT e' h₂, ha, hb] at hab
  change a = b at hab
  rw [hy, hg] at ha
  rw [hz, hg, ← hab] at hb
  have hyz := hc.inj ha hb
  exact hline.1 (Subtype.ext (by rw [hy,hz,hyz]))

lemma prescribed {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (S : Finset G.edgeSet) : ∃ col : G.edgeSet → Fin (G.maxDegree + 1),
      OMA.S_mo_330784.AlmostProper G (S : Set G.edgeSet) col := by
  classical
  let n := G.maxDegree
  let A := S.image Subtype.val
  obtain ⟨M, hM, hcov⟩ := extra G A
  let T := A ∪ M
  have hA (e : G.edgeSet) : e.val ∈ A ↔ e ∈ S := by
    simp only [A, Finset.mem_image]
    exact ⟨fun ⟨f,hf,he⟩ => (Subtype.ext he : f = e) ▸ hf, fun h => ⟨e,h,rfl⟩⟩
  have hsub : ∀ e ∈ T, e ∈ G.edgeSet := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact i.prop
    · exact hM.sub e he
  let H := G.deleteEdges (T : Set (Sym2 W))
  have hle : H ≤ G := G.deleteEdges_le _
  have hdeg (x : W) : H.degree x ≤ n := (degree_le_of_le hle).trans (G.degree_le_maxDegree x)
  have hlt (x : W) (hx : Covered T x) : H.degree x < n := by
    obtain ⟨e, he, hx⟩ := hx
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    exact (degree_drop hle (hsub _ he) (fun h => (SimpleGraph.deleteEdges_adj.mp h).2 he)).trans_le
      (G.degree_le_maxDegree x)
  obtain ⟨c,hc,hs⟩ := fournier (Finset.range n) H (by simpa using hdeg) (fun x y h => by
    simpa using (hcov x y (hle h)).imp (hlt x) (hlt y))
  obtain ⟨f,hf,hp⟩ := paint_to_label hc hs
  refine ⟨f, ?_, ?_⟩
  · intro e e' hline hbad
    apply hp e e' hline
    rintro ⟨h,h'⟩
    have hov : Overlap e.val e'.val := hline.2
    rcases Finset.mem_union.mp h with h | h <;> rcases Finset.mem_union.mp h' with h' | h'
    · exact hbad ⟨(hA _).1 h, (hA _).1 h'⟩
    · obtain ⟨x,hx,hx'⟩ := hov
      exact hM.avoid _ h' _ h ⟨x,hx',hx⟩
    · exact hM.avoid _ h _ h' hov
    · exact hM.proper _ h _ h' (fun eq => hline.1 (Subtype.ext eq)) hov
  · intro e he e' he'
    exact (hf e (Finset.mem_union_left _ ((hA _).2 he))).trans
      (hf e' (Finset.mem_union_left _ ((hA _).2 he'))).symm

end OMA.StarProof

theorem OMA.solution : type_of% @OMA.S_mo_330784.main := by
  constructor
  · intro V _ _ G _ k hd _ v a b _ _ _
    subst k
    classical
    simpa using OMA.StarProof.prescribed G ({a, b} : Finset G.edgeSet)
  · intro V _ _ G _ k hd _ v a b c _ _ _ _ _ _
    subst k
    classical
    simpa using OMA.StarProof.prescribed G ({a, b, c} : Finset G.edgeSet)
