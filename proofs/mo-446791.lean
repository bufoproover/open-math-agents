import OMAStatements.S_mo_446791

namespace OMA.Trapezoid140

section
variable {R S T : Type} [AddCommGroup R] [AddCommGroup S] [AddCommGroup T]

abbrev X (g : R × S × T) := g.1 = 0 ∧ g.2.1 ≠ 0 ∧ g.2.2 ≠ 0
abbrev Y (g : R × S × T) := g.1 ≠ 0 ∧ g.2.1 = 0 ∧ g.2.2 ≠ 0
abbrev Z (g : R × S × T) := g.1 ≠ 0 ∧ g.2.1 ≠ 0 ∧ g.2.2 = 0
abbrev PA (g : R × S × T) := Z g ∨ X g
abbrev PB (g : R × S × T) := X g ∨ Y g
abbrev PC (g : R × S × T) := Y g ∨ Z g

lemma shape {a b c : R × S × T} (ha : PA a) (hb : PB b) (hc : PC c)
    (hs : a + b + c = 0) : (Z a ∧ X b ∧ Y c) ∨ (X a ∧ Y b ∧ Z c) := by
  have h₁ : a.1 + b.1 + c.1 = 0 := congrArg Prod.fst hs
  have h₂ : a.2.1 + b.2.1 + c.2.1 = 0 := congrArg (fun g => g.2.1) hs
  have h₃ : a.2.2 + b.2.2 + c.2.2 = 0 := congrArg (fun g => g.2.2) hs
  rcases ha with ⟨a1,a2,a3⟩ | ⟨a1,a2,a3⟩ <;>
    rcases hb with ⟨b1,b2,b3⟩ | ⟨b1,b2,b3⟩ <;>
    rcases hc with ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ <;> simp_all [X, Y, Z]

lemma mixed {a' b' a b c : R × S × T} (ha' : PA a') (hb' : PB b')
    (ha : PA a) (hb : PB b) (hc : PC c)
    (h : a' + b + c = 0) (k : a + b' + c = 0) :
    (Z a' ∧ Z a ∧ X b ∧ Y c) ∨ (X a' ∧ X a ∧ Y b ∧ Z c) := by
  rcases shape ha' hb hc h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;>
    rcases shape ha hb' hc k with ⟨k₁,k₂,k₃⟩ | ⟨k₁,k₂,k₃⟩ <;>
    simp_all [X, Y, Z]

lemma cancelCoord {D : Type} [AddCommGroup D] {a' b' a b c u v w : D}
    (h : a' + b + c = 0) (k : a + b' + c = 0)
    (h' : a' + v + w = 0) (k' : u + b' + w = 0)
    (hz : (a = 0 ∧ u = 0) ∨ (b = 0 ∧ v = 0) ∨ (c = 0 ∧ w = 0)) : c = w := by
  rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact add_left_cancel ((by simpa only [zero_add] using k.trans k'.symm) : b' + c = b' + w)
  · exact add_left_cancel ((by simpa only [add_zero] using h.trans h'.symm) : a' + c = a' + w)
  · rfl

lemma cross {a' b' a b c u v w : R × S × T} (ha' : PA a') (hb' : PB b')
    (ha : PA a) (hb : PB b) (hc : PC c) (hu : PA u) (hv : PB v) (hw : PC w)
    (h : a' + b + c = 0) (k : a + b' + c = 0)
    (h' : a' + v + w = 0) (k' : u + b' + w = 0) : (a,b,c) = (u,v,w) := by
  have zeros : ((a.1 = 0 ∧ u.1 = 0) ∨ (b.1 = 0 ∧ v.1 = 0) ∨ (c.1 = 0 ∧ w.1 = 0)) ∧
      ((a.2.1 = 0 ∧ u.2.1 = 0) ∨ (b.2.1 = 0 ∧ v.2.1 = 0) ∨ (c.2.1 = 0 ∧ w.2.1 = 0)) ∧
      ((a.2.2 = 0 ∧ u.2.2 = 0) ∨ (b.2.2 = 0 ∧ v.2.2 = 0) ∨ (c.2.2 = 0 ∧ w.2.2 = 0)) := by
    rcases mixed ha' hb' ha hb hc h k with ⟨p,q,r,s⟩ | ⟨p,q,r,s⟩ <;>
      rcases mixed ha' hb' hu hv hw h' k' with ⟨p',q',r',s'⟩ | ⟨p',q',r',s'⟩ <;>
      simp_all [X, Y, Z]
  have hcw : c = w := Prod.ext
    (cancelCoord (congrArg Prod.fst h) (congrArg Prod.fst k) (congrArg Prod.fst h')
      (congrArg Prod.fst k') zeros.1)
    (Prod.ext
      (cancelCoord (congrArg (fun g => g.2.1) h) (congrArg (fun g => g.2.1) k)
        (congrArg (fun g => g.2.1) h') (congrArg (fun g => g.2.1) k') zeros.2.1)
      (cancelCoord (congrArg (fun g => g.2.2) h) (congrArg (fun g => g.2.2) k)
        (congrArg (fun g => g.2.2) h') (congrArg (fun g => g.2.2) k') zeros.2.2))
  subst w
  have hav : a = u := add_right_cancel (add_right_cancel (k.trans k'.symm))
  have hbv : b = v := add_left_cancel (add_right_cancel (h.trans h'.symm))
  rw [hav, hbv]

def rot : (R × S × T) ≃+ (S × T × R) where
  toFun p := (p.2.1,p.2.2,p.1)
  invFun p := (p.2.2,p.1,p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma rotPat (g : R × S × T) :
    (PB g → PA (rot g)) ∧ (PC g → PB (rot g)) ∧ (PA g → PC (rot g)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rintro (⟨i,j,k⟩ | ⟨i,j,k⟩); exact Or.inl ⟨j,k,i⟩; exact Or.inr ⟨j,k,i⟩)

lemma rotEq {a b c : R × S × T} (h : a + b + c = 0) : rot b + rot c + rot a = 0 := by
  rw [← map_add, ← map_add, show b + c + a = a + b + c by ac_rfl, h, map_zero]

lemma unrotate {a b c u v w : R × S × T}
    (h : (rot b,rot c,rot a) = (rot v,rot w,rot u)) : (a,b,c) = (u,v,w) :=
  congrArg (fun p : (S × T × R) × (S × T × R) × (S × T × R) =>
    (rot.symm p.2.2, rot.symm p.1, rot.symm p.2.1)) h

lemma crossBC {b' c' a b c u v w : R × S × T} (hb' : PB b') (hc' : PC c')
    (ha : PA a) (hb : PB b) (hc : PC c) (hu : PA u) (hv : PB v) (hw : PC w)
    (h : a + b' + c = 0) (k : a + b + c' = 0)
    (h' : u + b' + w = 0) (k' : u + v + c' = 0) : (a,b,c) = (u,v,w) :=
  unrotate (cross ((rotPat b').1 hb') ((rotPat c').2.1 hc')
    ((rotPat b).1 hb) ((rotPat c).2.1 hc) ((rotPat a).2.2 ha)
    ((rotPat v).1 hv) ((rotPat w).2.1 hw) ((rotPat u).2.2 hu)
    (rotEq h) (rotEq k) (rotEq h') (rotEq k'))

lemma crossAC {a' c' a b c u v w : R × S × T} (ha' : PA a') (hc' : PC c')
    (ha : PA a) (hb : PB b) (hc : PC c) (hu : PA u) (hv : PB v) (hw : PC w)
    (h : a' + b + c = 0) (k : a + b + c' = 0)
    (h' : a' + v + w = 0) (k' : u + v + c' = 0) : (a,b,c) = (u,v,w) :=
  unrotate (crossBC ((rotPat c').2.1 hc') ((rotPat a').2.2 ha')
    ((rotPat b).1 hb) ((rotPat c).2.1 hc) ((rotPat a).2.2 ha)
    ((rotPat v).1 hv) ((rotPat w).2.1 hw) ((rotPat u).2.2 hu)
    (rotEq k) (rotEq h) (rotEq k') (rotEq h'))

end

abbrev G := ZMod 4 × ZMod 5 × ZMod 7
abbrev H := ZMod 140

def e : H ≃+* G :=
  (ZMod.chineseRemainder (m := 4) (n := 35) (by decide)).trans
    (RingEquiv.prodCongr (RingEquiv.refl (ZMod 4))
      (ZMod.chineseRemainder (m := 5) (n := 7) (by decide)))

def A : Finset H := Finset.univ.filter (fun a => PA (e a))
def B : Finset H := Finset.univ.filter (fun b => PB (e b))
def C : Finset H := Finset.univ.filter (fun c => PC (e c))
abbrev Ts := A.product (B.product C)

lemma lift0 {a b c : H} (h : a + b + c = 0) : e a + e b + e c = 0 := by
  rw [← map_add, ← map_add, h, map_zero]

lemma unlift {a b c u v w : H} (h : (e a,e b,e c) = (e u,e v,e w)) :
    (a,b,c) = (u,v,w) := by
  simpa only [RingEquiv.symm_apply_apply] using
    congrArg (fun p : G × G × G => (e.symm p.1,e.symm p.2.1,e.symm p.2.2)) h

set_option maxRecDepth 4096 in
lemma good : ∀ a' ∈ A, ∀ b' ∈ B, ∀ c' ∈ C,
    (Ts.filter (fun x => a' + x.2.1 + x.2.2 = 0 ∧ x.1 + b' + x.2.2 = 0)).card ≤ 1 ∧
    (Ts.filter (fun x => a' + x.2.1 + x.2.2 = 0 ∧ x.1 + x.2.1 + c' = 0)).card ≤ 1 ∧
    (Ts.filter (fun x => x.1 + b' + x.2.2 = 0 ∧ x.1 + x.2.1 + c' = 0)).card ≤ 1 := by
  intro a' ha' b' hb' c' hc'
  refine ⟨?_, ?_, ?_⟩ <;> apply Finset.card_le_one.mpr <;>
    rintro ⟨a,b,c⟩ hp ⟨u,v,w⟩ hq <;>
    simp only [Ts, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, A, B, C,
      Finset.mem_univ, true_and] at ha' hb' hc' hp hq <;>
    rcases hp with ⟨⟨ha,hb,hc⟩,h,k⟩ <;> rcases hq with ⟨⟨hu,hv,hw⟩,h',k'⟩ <;>
    apply unlift
  · exact cross ha' hb' ha hb hc hu hv hw (lift0 h) (lift0 k) (lift0 h') (lift0 k')
  · exact crossAC ha' hc' ha hb hc hu hv hw (lift0 h) (lift0 k) (lift0 h') (lift0 k')
  · exact crossBC hb' hc' ha hb hc hu hv hw (lift0 h) (lift0 k) (lift0 h') (lift0 k')

def domain : Finset (G × Bool) :=
  ((Finset.univ.erase (0 : ZMod 4)).product
    ((Finset.univ.erase (0 : ZMod 5)).product (Finset.univ.erase (0 : ZMod 7)))).product Finset.univ

def edge (p : G × Bool) : H × H × H :=
  let (x,y,z) := p.1
  if p.2 then (e.symm (0,y,-z), e.symm (-x,0,z), e.symm (x,-y,0))
  else (e.symm (-x,y,0), e.symm (0,-y,z), e.symm (x,0,-z))

def readEdge (v : H × H × H) : G × Bool :=
  (((e v.2.2).1, (e v.1).2.1, (e v.2.1).2.2), decide ((e v.1).1 = 0))

lemma domCard : domain.card = 144 := by
  norm_num [domain, Finset.card_erase_of_mem, ZMod.card, Fintype.card_bool]

set_option maxRecDepth 4096 in
lemma nz {x : ZMod 4} {y : ZMod 5} {z : ZMod 7} {i : Bool}
    (h : ((x,y,z),i) ∈ domain) : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  simpa only [domain, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_erase,
    Finset.mem_univ, and_true] using h

lemma sumEdge (p : G × Bool) : (edge p).1 + (edge p).2.1 + (edge p).2.2 = 0 := by
  apply e.injective
  rcases p with ⟨⟨x,y,z⟩,i⟩
  cases i <;> simp [edge, map_add, Prod.ext_iff]

set_option maxRecDepth 4096 in
lemma recover : ∀ p ∈ domain, readEdge (edge p) = p := by
  rintro ⟨⟨x,y,z⟩,i⟩ hp
  obtain ⟨hx,hy,hz⟩ := @nz x y z i hp
  cases i <;> simp [edge, readEdge, hx]

set_option maxRecDepth 4096 in
lemma edgeMem (p : G × Bool) (hp : p ∈ domain) : edge p ∈ Ts := by
  rcases p with ⟨⟨x,y,z⟩,i⟩
  obtain ⟨hx,hy,hz⟩ := @nz x y z i hp
  cases i <;> simp [Ts, edge, Finset.product_eq_sprod, Finset.mem_product, A, B, C,
    PA, PB, PC, X, Y, Z, hx, hy, hz]

set_option maxRecDepth 4096 in
lemma many : 144 ≤ (Ts.filter (fun x => x.1 + x.2.1 + x.2.2 = 0)).card := by
  rw [← domCard]
  refine Finset.card_le_card_of_injOn edge ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨edgeMem p hp, sumEdge p⟩
  · intro p hp q hq h
    exact (recover p hp).symm.trans ((congrArg readEdge h).trans (recover q hq))

end OMA.Trapezoid140

open OMA.Trapezoid140

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446791.main) := by
  intro h
  have hle := h 140 (by decide) A B C good
  have hbad : 144 ≤ 140 := many.trans hle
  exact (by decide : ¬ 144 ≤ 140) hbad
