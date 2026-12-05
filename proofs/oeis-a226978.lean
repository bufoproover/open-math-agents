import OMAStatements.S_oeis_a226978

namespace OMA.S_oeis_a226978

abbrev Tile := ℕ × ℕ × ℕ
abbrev boardTiles := pieces

def C (t : Tile) (x y : ℕ) : Prop :=
  t.1 ≤ x ∧ x < t.1+t.2.2 ∧ t.2.1 ≤ y ∧ y < t.2.1+t.2.2

def diagonalReflection (t : Tile) : Tile := (t.2.1,t.1,t.2.2)
def flip (n : ℕ) (t : Tile) : Tile := (n-(t.1+t.2.2),t.2.1,t.2.2)

lemma mem_board {n x y s : ℕ} : (x,y,s) ∈ boardTiles n ↔ 0 < s ∧ x+s ≤ n ∧ y+s ≤ n := by
  simp [boardTiles, pieces, Finset.mem_range]; omega

structure Patch (n : ℕ) (R : ℕ → ℕ → Prop) (T : Finset Tile) : Prop where
  board : T ⊆ boardTiles n
  refl : ∀ t ∈ T, flip n t ∈ T
  diag : ∀ t ∈ T, diagonalReflection t ∈ T
  uniq : ∀ {t u x y}, t ∈ T → u ∈ T → C t x y → C u x y → t = u
  cov : ∀ x y, (∃ t ∈ T, C t x y) ↔ R x y

abbrev Good (n : ℕ) := Patch n (fun x y => x<n ∧ y<n)

lemma flip_flip {n : ℕ} {t : Tile} (h : t ∈ boardTiles n) : flip n (flip n t) = t := by
  rcases t with ⟨x,y,s⟩
  simp only [mem_board] at h
  simp [flip]; omega

lemma good_iff (n : ℕ) (T : Finset Tile) : Good n T ↔
    T ⊆ boardTiles n ∧ IsSymDissection n T := by
  classical
  constructor
  · intro h
    refine ⟨h.board, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨t,ht,hc⟩ := (h.cov x y).mpr ⟨hx,hy⟩
      apply Finset.card_eq_one.mpr
      refine ⟨t, Finset.ext fun u => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hu => h.uniq hu.1 ht hu.2 hc, fun e => e.symm ▸ (show t ∈ T ∧ Covers t x y from ⟨ht,hc⟩)⟩
    · intro t ht
      refine ⟨?_, h.diag _ ht⟩
      simpa [diagonalReflection, flip, Nat.sub_sub] using h.diag _ (h.refl _ ht)
  · rintro ⟨hb,hcov,hs⟩
    have one x hx y hy := Finset.card_eq_one.mp (hcov x hx y hy)
    refine ⟨hb, ?_, fun t ht => (hs t ht).2, ?_, ?_⟩
    · intro t ht
      have hh := (hs _ (hs _ ht).1).2
      simpa [flip, Nat.sub_sub] using hh
    · rintro ⟨u,v,r⟩ t x y h₁ h₂ c₁ c₂
      have b := mem_board.mp (hb h₁)
      simp only [C] at c₁
      obtain ⟨w,hw⟩ := one x (by omega) y (by omega)
      have k₁ : (u,v,r) ∈ T.filter (fun q => Covers q x y) := Finset.mem_filter.mpr ⟨h₁,c₁⟩
      have k₂ : t ∈ T.filter (fun q => Covers q x y) := Finset.mem_filter.mpr ⟨h₂,c₂⟩
      rw [hw, Finset.mem_singleton] at k₁ k₂
      exact k₁.trans k₂.symm
    · intro x y
      constructor
      · rintro ⟨⟨u,v,s⟩,ht,hc⟩
        have b := mem_board.mp (hb ht)
        simp only [C] at hc
        omega
      · rintro ⟨hx,hy⟩
        obtain ⟨w,hw⟩ := one x hx y hy
        have hm : w ∈ T.filter (fun q => Covers q x y) := by simp [hw]
        exact ⟨w,Finset.mem_filter.mp hm⟩

lemma Patch.add {n : ℕ} {R S : ℕ → ℕ → Prop} {A B : Finset Tile}
    (a : Patch n R A) (b : Patch n S B) (h : ∀ x y, R x y → S x y → False) :
    Patch n (fun x y => R x y ∨ S x y) (A ∪ B) := by
  refine ⟨Finset.union_subset a.board b.board, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact Finset.mem_union.mpr ((Finset.mem_union.mp ht).imp (a.refl t) (b.refl t))
  · intro t ht
    exact Finset.mem_union.mpr ((Finset.mem_union.mp ht).imp (a.diag t) (b.diag t))
  · intro t u x y ht hu ct cu
    rcases Finset.mem_union.mp ht with ht|ht <;> rcases Finset.mem_union.mp hu with hu|hu
    · exact a.uniq ht hu ct cu
    · exact (h x y ((a.cov x y).mp ⟨t,ht,ct⟩) ((b.cov x y).mp ⟨u,hu,cu⟩)).elim
    · exact (h x y ((a.cov x y).mp ⟨u,hu,cu⟩) ((b.cov x y).mp ⟨t,ht,ct⟩)).elim
    · exact b.uniq ht hu ct cu
  · intro x y
    simp only [Finset.mem_union, or_and_right, exists_or, a.cov, b.cov]

lemma Patch.remove {n : ℕ} {R S : ℕ → ℕ → Prop} {T A : Finset Tile}
    (t : Patch n R T) (a : Patch n S A) (ha : A ⊆ T) :
    Patch n (fun x y => R x y ∧ ¬ S x y) (T \ A) := by
  refine ⟨Finset.sdiff_subset.trans t.board, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨hu,hna⟩
    refine Finset.mem_sdiff.mpr ⟨t.refl _ hu, fun hh => hna ?_⟩
    simpa only [flip_flip (t.board hu)] using a.refl _ hh
  · intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨hu,hna⟩
    exact Finset.mem_sdiff.mpr ⟨t.diag _ hu, fun hh => hna (a.diag _ hh)⟩
  · intro u v x y hu hv cu cv
    exact t.uniq (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 cu cv
  · intro x y
    constructor
    · rintro ⟨u,hu,cu⟩
      rcases Finset.mem_sdiff.mp hu with ⟨hu,hnu⟩
      refine ⟨(t.cov x y).mp ⟨u,hu,cu⟩,fun hs => ?_⟩
      obtain ⟨v,hv,cv⟩ := (a.cov x y).mpr hs
      exact hnu (t.uniq (ha hv) hu cv cu ▸ hv)
    · rintro ⟨hr,hs⟩
      obtain ⟨u,hu,cu⟩ := (t.cov x y).mpr hr
      exact ⟨u,Finset.mem_sdiff.mpr ⟨hu,fun hh => hs ((a.cov x y).mp ⟨u,hh,cu⟩)⟩,cu⟩

lemma Patch.disj {n : ℕ} {R S : ℕ → ℕ → Prop} {A B : Finset Tile}
    (a : Patch n R A) (b : Patch n S B) (h : ∀ x y, R x y → S x y → False) : Disjoint A B := by
  rw [Finset.disjoint_left]
  rintro ⟨x,y,s⟩ ha hb
  have hh : C (x,y,s) x y := by
    have p := mem_board.mp (a.board ha)
    simp [C]; omega
  exact h x y ((a.cov x y).mp ⟨_,ha,hh⟩) ((b.cov x y).mp ⟨_,hb,hh⟩)

lemma exchange {n : ℕ} {R : ℕ → ℕ → Prop} {A B T : Finset Tile}
    (t : Good n T) (a : Patch n R A) (b : Patch n R B) (ha : A ⊆ T) :
    Good n ((T \ A) ∪ B) ∧ Disjoint (T \ A) B := by
  have ta := t.remove a ha
  have nd : ∀ x y, ((x<n ∧ y<n) ∧ ¬ R x y) → R x y → False := fun _ _ h h' => h.2 h'
  refine ⟨?_, ta.disj b nd⟩
  have hr : ∀ x y, R x y → x<n ∧ y<n := by
    intro x y h
    obtain ⟨⟨p,q,s⟩,hp,hc⟩ := (b.cov x y).mpr h
    have hh := mem_board.mp (b.board hp)
    simp only [C] at hc
    omega
  have he : (fun x y => (x < n ∧ y < n) ∧ ¬ R x y ∨ R x y) = (fun x y => x<n ∧ y<n) := by
    funext x y
    exact propext ⟨fun h => h.elim And.left (hr x y), fun h => or_iff_not_imp_right.mpr (And.intro h)⟩
  have h := ta.add b nd
  rw [he] at h
  exact h

noncomputable def family (n : ℕ) (K : Finset Tile) : Finset (Finset Tile) := by
  classical
  exact (boardTiles n).powerset.filter (fun T => Good n T ∧ K ⊆ T)

lemma mem_family {n : ℕ} {K T : Finset Tile} : T ∈ family n K ↔ Good n T ∧ K ⊆ T := by
  classical
  simp only [family, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1.board,h⟩⟩

lemma card_exchange {n : ℕ} {R : ℕ → ℕ → Prop} {A B K : Finset Tile}
    (a : Patch n R A) (b : Patch n R B) (dA : Disjoint K A) (dB : Disjoint K B) :
    (family n (K ∪ A)).card = (family n (K ∪ B)).card := by
  classical
  have f {A B : Finset Tile} (a : Patch n R A) (b : Patch n R B) (d : Disjoint K A)
      {T : Finset Tile} (ht : T ∈ family n (K ∪ A)) :
      (T \ A) ∪ B ∈ family n (K ∪ B) ∧ Disjoint (T \ A) B := by
    obtain ⟨hT,hK⟩ := mem_family.mp ht
    have hA := Finset.subset_union_right.trans hK
    obtain ⟨e,hh⟩ := exchange hT a b hA
    refine ⟨mem_family.mpr ⟨e,Finset.union_subset ?_ Finset.subset_union_right⟩,hh⟩
    intro u hu
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hK (Finset.mem_union_left _ hu), Finset.disjoint_left.mp d hu⟩)
  have inv {A B : Finset Tile} {T : Finset Tile} (hh : Disjoint (T \ A) B) (ha : A ⊆ T) :
      ((((T \ A) ∪ B) \ B) ∪ A) = T := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hd : u ∈ T → u ∉ A → u ∉ B := fun h ht => Finset.disjoint_left.mp hh (Finset.mem_sdiff.mpr ⟨h,ht⟩)
    by_cases hu : u ∈ A
    · simp [hu,ha hu]
    · simp only [hu, not_false_eq_true, and_true, or_false]
      tauto
  apply Finset.card_bij' (fun T _ => (T \ A) ∪ B) (fun T _ => (T \ B) ∪ A)
  · exact fun T h => (f a b dA h).1
  · exact fun T h => (f b a dB h).1
  · exact fun T h => inv (f a b dA h).2 (Finset.subset_union_right.trans (mem_family.mp h).2)
  · exact fun T h => inv (f b a dB h).2 (Finset.subset_union_right.trans (mem_family.mp h).2)

def I (n l s x : ℕ) : Prop := (l≤x ∧ x<l+s) ∨ (n-l-s≤x ∧ x<n-l)
abbrev R (n l s : ℕ) (x y : ℕ) := I n l s x ∧ I n l s y

def rects (n l s : ℕ) : Finset Tile :=
  (boardTiles n).filter (fun t => t.2.2 = s ∧ (t.1=l ∨ t.1=n-l-s) ∧ (t.2.1=l ∨ t.2.1=n-l-s))

lemma mem_rects {n l s x y k : ℕ} : (x,y,k) ∈ rects n l s ↔
    (0<k ∧ x+k≤n ∧ y+k≤n) ∧ k=s ∧ (x=l ∨ x=n-l-s) ∧ (y=l ∨ y=n-l-s) := by
  simp [rects,mem_board]

lemma take_rect {n l s : ℕ} (hs : 0<s) (h : l+s≤n) : (l,l,s) ∈ rects n l s :=
  mem_rects.mpr ⟨⟨hs,h,h⟩,rfl,Or.inl rfl,Or.inl rfl⟩

lemma rects_patch {n l s : ℕ} (hs : 0<s) (hn : 2*(l+s)≤n ∨ 2*l+s=n) :
    Patch n (R n l s) (rects n l s) := by
  refine ⟨Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x,y,k⟩ h
    simp only [flip,mem_rects] at h ⊢
    omega
  · rintro ⟨x,y,k⟩ h
    simp only [diagonalReflection,mem_rects] at h ⊢
    omega
  · rintro ⟨a,b,k⟩ ⟨c,d,z⟩ x y ha hb hc hd
    simp only [mem_rects] at ha hb
    simp only [C] at hc hd
    simp only [Prod.mk.injEq]
    omega
  · intro x y
    constructor
    · rintro ⟨⟨a,b,k⟩,ht,hc⟩
      simp only [mem_rects] at ht
      simp only [C] at hc
      simp only [R, I]
      omega
    · rintro ⟨hx,hy⟩
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact ⟨(l,l,s),mem_rects.mpr (by omega),by simp only [C]; omega⟩
      · exact ⟨(l,n-l-s,s),mem_rects.mpr (by omega),by simp only [C]; omega⟩
      · exact ⟨(n-l-s,l,s),mem_rects.mpr (by omega),by simp only [C]; omega⟩
      · exact ⟨(n-l-s,n-l-s,s),mem_rects.mpr (by omega),by simp only [C]; omega⟩

lemma rects_forced {n l s : ℕ} {T : Finset Tile} (hT : Good n T) (ht : (l,l,s) ∈ T) :
    rects n l s ⊆ T := by
  have h₁ := hT.refl _ ht
  have h₂ := hT.diag _ h₁
  have h₃ := hT.refl _ h₂
  rintro ⟨a,b,k⟩ h
  obtain ⟨_,rfl,ha,hb⟩ := mem_rects.mp h
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ht
  · simpa [flip,diagonalReflection,Nat.sub_sub] using h₂
  · simpa [flip,Nat.sub_sub] using h₁
  · simpa [flip,diagonalReflection,Nat.sub_sub] using h₃

noncomputable def units (n : ℕ) (P : ℕ → ℕ → Prop) : Finset Tile := by
  classical
  exact (boardTiles n).filter (fun t => t.2.2=1 ∧ P t.1 t.2.1)

lemma mem_units {n x y s : ℕ} {P : ℕ → ℕ → Prop} : (x,y,s) ∈ units n P ↔
    s=1 ∧ x<n ∧ y<n ∧ P x y := by
  classical
  simp only [units,Finset.mem_filter,mem_board]
  constructor
  · rintro ⟨h,rfl,hp⟩
    exact ⟨rfl,by omega,by omega,hp⟩
  · rintro ⟨rfl,hx,hy,hp⟩
    exact ⟨by omega,rfl,hp⟩

lemma units_patch {n : ℕ} {P : ℕ → ℕ → Prop} (hb : ∀ x y, P x y → x<n ∧ y<n)
    (hf : ∀ x y, P x y → P (n-(x+1)) y) (hd : ∀ x y, P x y → P y x) :
    Patch n P (units n P) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨x,y,s⟩ ht
    simp only [mem_units] at ht
    exact mem_board.mpr (by omega)
  · rintro ⟨x,y,s⟩ ht
    obtain ⟨rfl,hx,hy,h⟩ := mem_units.mp ht
    change (n-(x+1),y,1) ∈ _
    exact mem_units.mpr ⟨rfl,by omega,hy,hf x y h⟩
  · rintro ⟨x,y,s⟩ ht
    obtain ⟨rfl,hx,hy,h⟩ := mem_units.mp ht
    exact mem_units.mpr ⟨rfl,hy,hx,hd x y h⟩
  · rintro ⟨u,v,r⟩ ⟨a,b,s⟩ x y hu ha hc hd
    simp only [mem_units] at hu ha
    simp only [C] at hc hd
    simp only [Prod.mk.injEq]
    omega
  · intro x y
    constructor
    · rintro ⟨⟨a,b,s⟩,ht,hc⟩
      obtain ⟨hs,_,_,hp⟩ := mem_units.mp ht
      simp only [C] at hc
      have h₁ : a=x := by omega
      have h₂ : b=y := by omega
      simpa only [h₁,h₂] using hp
    · intro h
      exact ⟨(x,y,1),mem_units.mpr ⟨rfl,(hb x y h).1,(hb x y h).2,h⟩,by simp [C]⟩

noncomputable def filled (n l s L S : ℕ) : Finset Tile :=
  rects n l s ∪ units n (fun x y => R n L S x y ∧ ¬R n l s x y)

lemma I_flip {n l s x : ℕ} (hx : x<n) (hs : l+s≤n) : I n l s (n-(x+1)) ↔ I n l s x := by
  unfold I; omega

lemma I_lt {n l s x : ℕ} (hs : l+s≤n) (hx : I n l s x) : x<n := by
  unfold I at hx; omega

lemma filled_patch {n l s L S : ℕ} (a : Patch n (R n l s) (rects n l s)) (hi : l+s≤n) (ho : L+S≤n)
    (sub : ∀ x, I n l s x → I n L S x) : Patch n (R n L S) (filled n l s L S) := by
  have b := units_patch (P := fun x y => R n L S x y ∧ ¬ R n l s x y)
    (fun x y h => ⟨I_lt ho h.1.1,I_lt ho h.1.2⟩)
    (fun x y h => by simpa only [R, I_flip (I_lt ho h.1.1) ho, I_flip (I_lt ho h.1.1) hi] using h)
    (fun x y h => ⟨⟨h.1.2,h.1.1⟩,fun hh => h.2 ⟨hh.2,hh.1⟩⟩)
  have he : (fun x y => R n l s x y ∨ R n L S x y ∧ ¬R n l s x y) = R n L S := by
    funext x y
    have hh : R n l s x y → R n L S x y := fun h => ⟨sub x h.1,sub y h.2⟩
    apply propext
    tauto
  have h := a.add b (fun _ _ h h' => h'.2 h)
  rw [he] at h
  exact h

lemma filled_forced {n l s L S : ℕ} {T : Finset Tile} (hT : Good n T)
    (h : Patch n (R n l s) (rects n l s)) (hB : rects n l s ⊆ T)
    (hi : ∀ x, I n L S x → ¬ I n l s x →
      (0<x → I n l s (x-1)) ∧ (x+1<n → I n l s (x+1))) : filled n l s L S ⊆ T := by
  have reach (a k x : ℕ) (hb : a+k≤n) (ha : a≤x) (hx : x<a+k) (hk : 1<k) (ho' : I n L S x) :
      ∃ z, a≤z ∧ z<a+k ∧ I n l s z := by
    by_cases hh : I n l s x
    · exact ⟨x,ha,hx,hh⟩
    by_cases hl : a<x
    · exact ⟨x-1,by omega,by omega,(hi x ho' hh).1 (by omega)⟩
    · exact ⟨x+1,by omega,by omega,(hi x ho' hh).2 (by omega)⟩
  rintro ⟨x,y,k⟩ ht
  rcases Finset.mem_union.mp ht with ht|ht
  · exact hB ht
  obtain ⟨rfl,hx,hy,⟨⟨hox,hoy⟩,hn⟩⟩ := mem_units.mp ht
  obtain ⟨⟨a,b,s'⟩,hu,hc⟩ := (hT.cov x y).mpr ⟨hx,hy⟩
  have bd := mem_board.mp (hT.board hu)
  simp only [C] at hc
  by_cases hs : s'=1
  · have ha : a=x := by omega
    have hb : b=y := by omega
    simpa [ha,hb,hs] using hu
  · obtain ⟨z,haz,hzk,hzi⟩ := reach a s' x bd.2.1 hc.1 hc.2.1 (by omega) hox
    obtain ⟨w,hbw,hwk,hwi⟩ := reach b s' y bd.2.2 hc.2.2.1 hc.2.2.2 (by omega) hoy
    obtain ⟨v,hv,hcv⟩ := (h.cov z w).mpr ⟨hzi,hwi⟩
    have he := hT.uniq (hB hv) hu hcv (show C (a,b,s') z w from ⟨haz,hzk,hbw,hwk⟩)
    have hh : (a,b,s') ∈ rects n l s := he ▸ hv
    exact (hn ((h.cov x y).mp ⟨_,hh,hc⟩)).elim

lemma diag_probe {n p : ℕ} {T : Finset Tile} (hT : Good n T) (hp : p<n) :
    ∃ l s, (l,l,s) ∈ T ∧ l≤p ∧ p<l+s := by
  obtain ⟨⟨l,k,s⟩,ht,hc⟩ := (hT.cov p p).mpr ⟨hp,hp⟩
  have he := hT.uniq ht (hT.diag _ ht) hc (show C (k,l,s) p p from ⟨hc.2.2.1,hc.2.2.2,hc.1,hc.2.1⟩)
  have h : l=k := congrArg Prod.fst he
  subst k
  exact ⟨l,s,ht,hc.1,hc.2.1⟩

lemma diag_eq {n p l s l' s' : ℕ} {T : Finset Tile} (hT : Good n T)
    (h : (l,l,s) ∈ T) (h' : (l',l',s') ∈ T)
    (h₁ : l≤p) (h₂ : p<l+s) (h₁' : l'≤p) (h₂' : p<l'+s') : l=l' ∧ s=s' := by
  have he := hT.uniq h h' (show C (l,l,s) p p from ⟨h₁,h₂,h₁,h₂⟩)
    (show C (l',l',s') p p from ⟨h₁',h₂',h₁',h₂'⟩)
  exact ⟨congrArg Prod.fst he, congrArg (fun t : Tile => t.2.2) he⟩

abbrev centre (n l : ℕ) := rects n l (n-2*l)
noncomputable abbrev halves (n l : ℕ) := filled n l (n/2-l) l (n-2*l)
abbrev corner (n u : ℕ) := rects n 0 u
noncomputable abbrev bordered (n u : ℕ) := filled n 1 (u-1) 0 u
noncomputable abbrev frame (n l : ℕ) := filled n l (n-2*l) 0 n

lemma centre_patch {n l : ℕ} (hl : l<n/2) : Patch n (R n l (n-2*l)) (centre n l) :=
  rects_patch (by omega) (Or.inr (by omega))

lemma inner_patch {n l : ℕ} (hl : l<n/2) : Patch n (R n l (n/2-l)) (rects n l (n/2-l)) :=
  rects_patch (by omega) (Or.inl (by omega))

lemma halves_patch {n l : ℕ} (hl : l<n/2) : Patch n (R n l (n-2*l)) (halves n l) := by
  apply filled_patch (inner_patch hl) (by omega) (by omega)
  intro x hx
  simp only [I] at hx ⊢
  omega

lemma centre_pivot {n l : ℕ} (hl : l<n/2) :
    (l,l,n-2*l) ∈ centre n l ∧ l≤n/2-1 ∧ n/2-1<l+(n-2*l) :=
  ⟨take_rect (by omega) (by omega),by omega,by omega⟩

lemma halves_pivot {n l : ℕ} (hl : l<n/2) :
    (l,l,n/2-l) ∈ halves n l ∧ l≤n/2-1 ∧ n/2-1<l+(n/2-l) :=
  ⟨Finset.mem_union_left _ (take_rect (by omega) (by omega)),by omega,by omega⟩

lemma central_cover {n : ℕ} {T : Finset Tile} (hn : 3<n) (hT : Good n T) :
    ∃ l<n/2, centre n l ⊆ T ∨ halves n l ⊆ T := by
  obtain ⟨l,s,hs,hp,hq⟩ := diag_probe hT (p := n/2-1) (by omega)
  have hl : l<n/2 := by omega
  have b := mem_board.mp (hT.board hs)
  refine ⟨l,hl,?_⟩
  by_cases he : l+s=n/2
  · right
    have he' : n/2-l=s := by omega
    apply filled_forced hT (inner_patch hl) (rects_forced hT (he' ▸ hs))
    intro x ho hi
    simp only [I] at *
    omega
  · left
    have hc : n < 2*(l+s) := by omega
    let z := max l (n-(l+s))
    have hz : n-(l+s) ≤ z ∧ z<n-(l+s)+s ∧ l≤z ∧ z<l+s := by
      dsimp [z]
      omega
    have h := hT.uniq hs (hT.refl _ hs)
        (show C (l,l,s) z l by simp only [C]; omega)
        (show C (flip n (l,l,s)) z l by simp only [C,flip]; omega)
    have h' : l=n-(l+s) := congrArg Prod.fst h
    have he' : n-2*l=s := by omega
    exact rects_forced hT (he' ▸ hs)

lemma corner_pivot {n u : ℕ} (hu : 1<u) (h : 2*u≤n) : (0,0,u) ∈ corner n u :=
  take_rect (by omega) (by omega)

lemma bordered_pivot {n u : ℕ} (hu : 1<u) (h : 2*u≤n) : (1,1,u-1) ∈ bordered n u :=
  Finset.mem_union_left _ (take_rect (by omega) (by omega))

lemma corner_cover {n l : ℕ} {T : Finset Tile} (hT : Good n T) (hl : l<n/2) (h2 : 1<l)
    (hc : centre n l ⊆ T) : ∃ u, 1<u ∧ u≤l ∧ (corner n u ⊆ T ∨ bordered n u ⊆ T) := by
  obtain ⟨j,s,hs,hp,hq⟩ := diag_probe hT (p := 1) (by omega)
  have h := (centre_pivot hl).1
  have hu : j+s≤l := by
    by_contra! hh
    have hh' := diag_eq hT hs (hc h) (p := l) (by omega) hh le_rfl (by omega)
    omega
  refine ⟨j+s,hq,hu,?_⟩
  by_cases he : j=0
  · subst j
    exact Or.inl (by simpa using rects_forced hT hs)
  · have he' : j=1 := by omega
    subst j
    right
    have hsub : rects n 1 (1+s-1) ⊆ T := by simpa using rects_forced hT hs
    apply filled_forced hT (rects_patch (by omega) (Or.inl (by omega))) hsub
    intro x ho hi
    simp only [I] at *
    omega

lemma pair_count {α : Type*} [DecidableEq α] (S : Finset α) (J : Finset ℕ) (F G : ℕ → Finset α)
    (cover : ∀ T, T∈S ↔ ∃ i∈J, T ∈ F i ∨ T ∈ G i)
    (idx : ∀ {T i j}, i∈J → j∈J → T ∈ F i ∨ T ∈ G i → T ∈ F j ∨ T ∈ G j → i=j)
    (sep : ∀ i∈J, Disjoint (F i) (G i)) (eqc : ∀ i∈J, (F i).card = (G i).card) :
    S.card = 2 * ∑ i ∈ J, (F i).card := by
  have hU : J.biUnion (fun i => F i ∪ G i) = S := by
    ext T
    simp only [Finset.mem_biUnion, Finset.mem_union, cover]
  rw [← hU, Finset.card_biUnion, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.card_union_of_disjoint (sep i hi), ← eqc i hi, two_mul]
  · intro i hi j hj hij
    change Disjoint (F i ∪ G i) (F j ∪ G j)
    rw [Finset.disjoint_left]
    intro t ht ht'
    exact hij (idx hi hj (Finset.mem_union.mp ht) (Finset.mem_union.mp ht'))

lemma central_count {n : ℕ} (hn : 3<n) :
    a n = 2 * ∑ l ∈ Finset.range (n/2), (family n (centre n l)).card := by
  classical
  have ha : a n = (family n ∅).card := by
    unfold a
    congr 1
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, mem_family, good_iff,
      Finset.empty_subset, and_true]
  rw [ha]
  let F := fun l => family n (centre n l)
  let G := fun l => family n (halves n l)
  have wit {T : Finset Tile} {l : ℕ} (hl : l<n/2) (h : T ∈ F l ∨ T ∈ G l) :
      Good n T ∧ ∃ s, (l,l,s) ∈ T ∧ l≤n/2-1 ∧ n/2-1<l+s := by
    rcases h with h|h
    · obtain ⟨hT,hb⟩ := mem_family.mp h
      obtain ⟨ht,hx,hy⟩ := centre_pivot hl
      exact ⟨hT,_,hb ht,hx,hy⟩
    · obtain ⟨hT,hb⟩ := mem_family.mp h
      obtain ⟨ht,hx,hy⟩ := halves_pivot hl
      exact ⟨hT,_,hb ht,hx,hy⟩
  apply pair_count (family n ∅) (Finset.range (n/2)) F G
  · intro T
    simp only [mem_family, Finset.empty_subset, and_true, Finset.mem_range, F, G]
    constructor
    · intro ht
      obtain ⟨l,hl,h⟩ := central_cover hn ht
      exact ⟨l,hl,h.imp (And.intro ht) (And.intro ht)⟩
    · rintro ⟨l,hl,h⟩
      exact h.elim And.left And.left
  · intro T i j hi hj h h'
    obtain ⟨hT,s,ht,hx,hy⟩ := wit (Finset.mem_range.mp hi) h
    obtain ⟨_,s',ht',hx',hy'⟩ := wit (Finset.mem_range.mp hj) h'
    exact (diag_eq hT ht ht' hx hy hx' hy').1
  · intro l hl
    have h := Finset.mem_range.mp hl
    rw [Finset.disjoint_left]
    intro T hf hg
    obtain ⟨hT,hf⟩ := mem_family.mp hf
    have hg := (mem_family.mp hg).2
    obtain ⟨hf',hx,hy⟩ := centre_pivot h
    obtain ⟨hg',hx',hy'⟩ := halves_pivot h
    have he := (diag_eq hT (hf hf') (hg hg') hx hy hx' hy').2
    omega
  · intro l hl
    have h := Finset.mem_range.mp hl
    simpa [F,G] using card_exchange (K := ∅) (centre_patch h) (halves_patch h) (by simp) (by simp)

lemma frame_count {n l : ℕ} (hl : l<n/2) (h1 : l≤1) : (family n (centre n l)).card = 1 := by
  have fp : Good n (frame n l) := by
    have h := filled_patch (L := 0) (S := n) (centre_patch hl) (by omega) (by omega) (by
      intro x hx
      simp only [I] at hx ⊢
      omega)
    have he : R n 0 n = (fun x y : ℕ => x<n ∧ y<n) := by
      funext x y
      simp [R,I]
    rw [he] at h
    exact h
  have he : family n (centre n l) = {frame n l} := by
    ext T
    rw [mem_family,Finset.mem_singleton]
    constructor
    · rintro ⟨ht,hsub⟩
      have hF : frame n l ⊆ T := by
        apply filled_forced ht (centre_patch hl) hsub
        intro x ho hi
        simp only [I] at *
        omega
      apply Finset.Subset.antisymm _ hF
      rintro ⟨x,y,s⟩ hT
      obtain ⟨hs,hx,hy⟩ := mem_board.mp (ht.board hT)
      obtain ⟨u,hu,hc⟩ := (fp.cov x y).mpr ⟨by omega,by omega⟩
      have h := ht.uniq (hF hu) hT hc (show C (x,y,s) x y by simp only [C]; omega)
      exact h ▸ hu
    · rintro rfl
      exact ⟨fp,Finset.subset_union_left⟩
  simp [he]

lemma corners_even {n l : ℕ} (hl : l<n/2) (h2 : 1<l) : 2 ∣ (family n (centre n l)).card := by
  classical
  let J := (Finset.range (l+1)).filter (fun u => 1<u)
  let F := fun u => family n (centre n l ∪ corner n u)
  let G := fun u => family n (centre n l ∪ bordered n u)
  have bounds {u : ℕ} : u ∈ J ↔ 1<u ∧ u≤l := by
    simp [J]; omega
  have wit {T : Finset Tile} {u : ℕ} (hu : u ∈ J) (h : T ∈ F u ∨ T ∈ G u) :
      Good n T ∧ ∃ j s, (j,j,s) ∈ T ∧ j≤1 ∧ 1<j+s ∧ j+s=u := by
    obtain ⟨h₁,hₗ⟩ := bounds.mp hu
    rcases h with h|h
    · obtain ⟨hT,hsub⟩ := mem_family.mp h
      exact ⟨hT,0,u,hsub (Finset.mem_union_right _ (corner_pivot h₁ (by omega))),by omega,by omega,by omega⟩
    · obtain ⟨hT,hsub⟩ := mem_family.mp h
      exact ⟨hT,1,u-1,hsub (Finset.mem_union_right _ (bordered_pivot h₁ (by omega))),by omega,by omega,by omega⟩
  refine ⟨∑ u ∈ J, (F u).card, pair_count _ J F G ?_ ?_ ?_ ?_⟩
  · intro T
    simp only [mem_family,F,G,Finset.union_subset_iff,bounds]
    constructor
    · rintro ⟨hT,hc⟩
      obtain ⟨u,hu,hu',h⟩ := corner_cover hT hl h2 hc
      exact ⟨u,⟨hu,hu'⟩,h.imp (fun hh => ⟨hT,hc,hh⟩) (fun hh => ⟨hT,hc,hh⟩)⟩
    · rintro ⟨u,hu,h|h⟩ <;> exact ⟨h.1,h.2.1⟩
  · intro T i j hi hj h h'
    obtain ⟨hT,x,s,hx,h₁,h₂,h₃⟩ := wit hi h
    obtain ⟨_,y,r,hy,g₁,g₂,g₃⟩ := wit hj h'
    obtain ⟨he,he'⟩ := diag_eq hT hx hy h₁ h₂ g₁ g₂
    omega
  · intro u hu
    obtain ⟨h₁,hₗ⟩ := bounds.mp hu
    rw [Finset.disjoint_left]
    intro T hf hg
    obtain ⟨hT,hf⟩ := mem_family.mp hf
    have hg := (mem_family.mp hg).2
    have he := diag_eq hT (hf (Finset.mem_union_right _ (corner_pivot h₁ (by omega))))
      (hg (Finset.mem_union_right _ (bordered_pivot h₁ (by omega)))) (p := 1) (by omega) (by omega) (by omega) (by omega)
    omega
  · intro u hu
    obtain ⟨h₁,hₗ⟩ := bounds.mp hu
    have p : Patch n (R n 0 u) (corner n u) := rects_patch (by omega) (Or.inl (by omega))
    have q : Patch n (R n 0 u) (bordered n u) := by
      apply filled_patch (rects_patch (by omega) (Or.inl (by omega))) (by omega) (by omega)
      intro x hx
      simp only [I] at hx ⊢
      omega
    have hd : ∀ x y, R n l (n-2*l) x y → R n 0 u x y → False := by
      intro x y hx hy
      have a₁ := hx.1
      have a₂ := hy.1
      simp only [I] at a₁ a₂
      omega
    exact card_exchange p q ((centre_patch hl).disj p hd) ((centre_patch hl).disj q hd)

lemma sum_range_two {n : ℕ} (hn : 2≤n) (f : ℕ → ℕ) (h0 : f 0=1) (h1 : f 1=1)
    (h : ∀ i, 2 ≤ i → i < n → 2 ∣ f i) : 2 ∣ ∑ i ∈ Finset.range n, f i := by
  let J := (Finset.range n).filter (fun i => 2 ≤ i)
  have hd : Disjoint ({0,1} : Finset ℕ) J := by
    simp [J,Finset.disjoint_left]
  have he : ({0,1} : Finset ℕ) ∪ J = Finset.range n := by
    ext i
    simp [J]
    omega
  rw [← he,Finset.sum_union hd]
  apply dvd_add
  · simp [h0,h1]
  · apply Finset.dvd_sum
    intro i hi
    have hh := Finset.mem_filter.mp hi
    exact h i hh.2 (Finset.mem_range.mp hh.1)

end OMA.S_oeis_a226978

open OMA.S_oeis_a226978

theorem OMA.solution : type_of% @OMA.S_oeis_a226978.main := by
  intro n hn
  rw [central_count hn]
  obtain ⟨k,hk⟩ := sum_range_two (n := n/2) (by omega) (fun l => (family n (centre n l)).card)
    (frame_count (by omega) (by omega)) (frame_count (by omega) (by omega))
    (fun l h hl => corners_even hl (by omega))
  exact ⟨k, by rw [hk]; omega⟩