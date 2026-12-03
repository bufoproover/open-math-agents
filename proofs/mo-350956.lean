import OMAStatements.S_mo_350956

namespace OMA.S_mo_350956
variable {A B : Type} {u : G → A → A} {v : G → B → B} {H J K : Orbit}

lemma bar_lin_ext {M : Type} [AddCommGroup M] [Module F M] {ι : Type}
    {f g : (ι →₀ F) →ₗ[F] M}
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) : f = g := by
  apply Finsupp.lhom_ext'
  intro i
  ext
  exact h i

noncomputable def lm {ι κ : Type} (f : ι → κ) : (ι →₀ F) →ₗ[F] (κ →₀ F) := Finsupp.lmapDomain F F f
@[simp] lemma lm_single {ι κ : Type} (f : ι → κ) (i : ι) :
    lm f (Finsupp.single i 1) = Finsupp.single (f i) 1 := by simp [lm]

lemma two_cancel {M : Type} [AddCommGroup M] [Module F M] (x : M) : x + x = 0 := by
  nth_rw 1 2 [←one_smul F x]
  rw [←add_smul]
  have h : (1 : F) + 1 = 0 := by decide
  rw [h, zero_smul]

lemma pair_cancel {M : Type} [AddCommGroup M] [Module F M] (x y z : M) :
    (x + y) + (x + z) + (z + y) = 0 := by
  calc
    _ = (x+x) + (y+y) + (z+z) := by abel
    _ = 0 := by simp only [two_cancel, add_zero]

lemma comp_assoc {A B C D : Type} {u : G → A → A} {v : G → B → B}
    {w : G → C → C} {t : G → D → D} (a : EqMap u v) (b : EqMap v w)
    (c : EqMap w t) : compose c (compose b a) = compose (compose c b) a := by
  cases a; cases b; cases c; rfl

abbrev Arrow (H K : Orbit) := EqMap (orbitAct H) (orbitAct K)
abbrev W (u : G → A → A) (n : ℕ) (H : Orbit) := Walk u n H →₀ F

lemma orbit_le (a : Arrow H K) : H ≤ K := by
  intro g hg
  have hH : QuotientAddGroup.mk' H g = 0 := (QuotientAddGroup.eq_zero_iff g).mpr hg
  rcases a with ⟨f, hf⟩
  have h := hf g (0 : G ⧸ H)
  change f (QuotientAddGroup.mk' H g + 0) = QuotientAddGroup.mk' K g + f 0 at h
  rw [hH,zero_add] at h
  exact (QuotientAddGroup.eq_zero_iff g).mp (add_right_cancel (h.symm.trans (zero_add _).symm))

def cwalk (n : ℕ) (a : Arrow H K) (t : Walk u n K) : Walk u (n+1) H := ⟨K,a,t⟩
noncomputable def ins (u : G → A → A) (n : ℕ) (H : Orbit) : W u n H →ₗ[F] Bar u n := lm (fun t => ⟨H,t⟩)
noncomputable def push (u : G → A → A) (n : ℕ) (a : Arrow H K) : W u n K →ₗ[F] W u (n+1) H := lm (cwalk n a)
def preWalk (a : Arrow H K) : (n : ℕ) → Walk u n K → Walk u n H
  | 0, t => compose t a
  | n+1, t => cwalk n (compose t.2.1 a) t.2.2
noncomputable def pre (u : G → A → A) (n : ℕ) (a : Arrow H K) : W u n K →ₗ[F] W u n H := lm (preWalk a n)
noncomputable def keep (u : G → A → A) (n : ℕ) (H : Orbit) : W u (n+1) H →ₗ[F] W u n H := Finsupp.linearCombination F (keptFaces u n H)

lemma ins_single (n : ℕ) (t : Walk u n H) :
    ins u n H (Finsupp.single t 1) = Finsupp.single (⟨H,t⟩ : BarGen u n) 1 := lm_single _ _
lemma push_single (n : ℕ) (a : Arrow H K) (t : Walk u n K) :
    push u n a (Finsupp.single t 1) = Finsupp.single (cwalk n a t) 1 := lm_single _ _
lemma pre_single (n : ℕ) (a : Arrow H K) (t : Walk u n K) :
    pre u n a (Finsupp.single t 1) = Finsupp.single (preWalk a n t) 1 := lm_single _ _
lemma keep_single (n : ℕ) (t : Walk u (n+1) H) :
    keep u n H (Finsupp.single t 1) = keptFaces u n H t := by simp [keep]

lemma keep_push_zero (a : Arrow H K) (z : W u 0 K) : keep u 0 H (push u 0 a z) = pre u 0 a z := by
  have h : (keep u 0 H).comp (push u 0 a) = pre u 0 a := by
    apply bar_lin_ext
    intro t
    rw [LinearMap.comp_apply, push_single, keep_single, pre_single]
    rfl
  exact LinearMap.congr_fun h z

lemma keep_push (n : ℕ) (a : Arrow H K) (z : W u (n+1) K) :
    keep u (n+1) H (push u (n+1) a z) = pre u (n+1) a z + push u n a (keep u n K z) := by
  have h : (keep u (n+1) H).comp (push u (n+1) a) = pre u (n+1) a + (push u n a).comp (keep u n K) := by
    apply bar_lin_ext
    intro t
    rw [LinearMap.comp_apply, push_single, keep_single, LinearMap.add_apply, LinearMap.comp_apply, pre_single, keep_single]
    rfl
  exact LinearMap.congr_fun h z

lemma pre_push (n : ℕ) (a : Arrow H K) (b : Arrow K J) (z : W u n J) :
    pre u (n+1) a (push u n b z) = push u n (compose b a) z := by
  have h : (pre u (n+1) a).comp (push u n b) = push u n (compose b a) := by
    apply bar_lin_ext
    intro t
    rw [LinearMap.comp_apply, push_single, pre_single, push_single]
    rfl
  exact LinearMap.congr_fun h z

lemma pre_pre (n : ℕ) (a : Arrow H K) (b : Arrow K J) (z : W u n J) :
    pre u n a (pre u n b z) = pre u n (compose b a) z := by
  have h : (pre u n a).comp (pre u n b) = pre u n (compose b a) := by
    apply bar_lin_ext
    intro t
    rw [LinearMap.comp_apply, pre_single, pre_single, pre_single]
    cases n
    · exact congrArg (fun q : Walk u 0 H => Finsupp.single q (1 : F)) (comp_assoc a b t).symm
    · simp [preWalk, cwalk, comp_assoc]
  exact LinearMap.congr_fun h z

lemma keep_pre (n : ℕ) (a : Arrow H K) (z : W u (n+1) K) :
    keep u n H (pre u (n+1) a z) = pre u n a (keep u n K z) := by
  have h : (keep u n H).comp (pre u (n+1) a) = (pre u n a).comp (keep u n K) := by
    apply bar_lin_ext
    rintro ⟨J,b,t⟩
    erw [←push_single (u := u) n b t, LinearMap.comp_apply, LinearMap.comp_apply, pre_push]
    cases n with
    | zero => rw [keep_push_zero, keep_push_zero, pre_pre]
    | succ n => rw [keep_push, keep_push, map_add, pre_pre, pre_push]
  exact LinearMap.congr_fun h z

lemma keep_sq (n : ℕ) (z : W u (n+2) H) : keep u n H (keep u (n+1) H z) = 0 := by
  induction n generalizing H with
  | zero =>
    have h : (keep u 0 H).comp (keep u 1 H) = 0 := by
      apply bar_lin_ext
      rintro ⟨J,a,t⟩
      erw [←push_single (u := u) 1 a t, LinearMap.comp_apply, LinearMap.zero_apply]
      rw [keep_push, map_add, keep_pre, keep_push_zero, two_cancel]
    exact LinearMap.congr_fun h z
  | succ n ih =>
    have h : (keep u (n+1) H).comp (keep u (n+2) H) = 0 := by
      apply bar_lin_ext
      rintro ⟨J,a,t⟩
      erw [←push_single (u := u) (n+2) a t, LinearMap.comp_apply, LinearMap.zero_apply]
      rw [keep_push, map_add, keep_pre, keep_push, ih, map_zero, add_zero, two_cancel]
    exact LinearMap.congr_fun h z

lemma keep_push_cycle (n : ℕ) (a : Arrow H K) (z : W u (n+1) K) :
    keep u n H (push u n a (keep u n K z)) = pre u n a (keep u n K z) := by
  cases n with
  | zero => rw [keep_push_zero]
  | succ n => rw [keep_push, keep_sq, map_zero, add_zero]

noncomputable def gate (n : ℕ) (H K : Orbit) : W u n K →ₗ[F] Bar u n := by
  classical exact if H = K then ins u n K else 0
noncomputable def first (n : ℕ) (H : Orbit) : W u (n+1) H →ₗ[F] Bar u n :=
  Finsupp.linearCombination F (fun t => gate n H t.1 (Finsupp.single t.2.2 1))

lemma hor_ins (n : ℕ) (z : W u (n+1) H) :
    horizontal u n (ins u (n+1) H z) = ins u n H (keep u n H z) + first n H z := by
  classical
  have h : (horizontal u n).comp (ins u (n+1) H) = (ins u n H).comp (keep u n H) + first n H := by
    apply bar_lin_ext
    intro t
    rw [LinearMap.comp_apply, ins_single, LinearMap.add_apply, LinearMap.comp_apply, keep_single]
    simp [horizontal, first, gate, ins, lm]
    split <;> simp_all
  exact LinearMap.congr_fun h z

lemma first_push (n : ℕ) (a : Arrow H K) (z : W u n K) : first n H (push u n a z) = gate n H K z := by
  have h : (first n H).comp (push u n a) = gate n H K := by
    apply bar_lin_ext
    intro t
    rw [LinearMap.comp_apply, push_single, first, Finsupp.linearCombination_single, one_smul]
    rfl
  exact LinearMap.congr_fun h z

lemma gate_eq (n : ℕ) (z : W u n K) : gate n K K z = ins u n K z := by simp [gate]
lemma gate_ne (h : H ≠ K) (n : ℕ) (z : W u n K) : gate n H K z = 0 := by simp [gate, h]

lemma first_pre_ne (a : Arrow H K) (h : H ≠ K) (n : ℕ) (z : W u (n+1) K) : first n H (pre u (n+1) a z) = 0 := by
  have he : (first n H).comp (pre u (n+1) a) = 0 := by
    apply bar_lin_ext
    rintro ⟨J,b,t⟩
    erw [←push_single (u := u) n b t, LinearMap.comp_apply, pre_push, first_push, LinearMap.zero_apply]
    refine gate_ne (fun hHJ : H = J => h (le_antisymm (orbit_le a) ?_)) n _
    rw [hHJ]
    exact orbit_le b
  exact LinearMap.congr_fun he z

lemma hor_sq (n : ℕ) (z : Bar u (n+2)) : horizontal u n (horizontal u (n+1) z) = 0 := by
  have h : (horizontal u n).comp (horizontal u (n+1)) = 0 := by
    apply bar_lin_ext
    rintro ⟨H,K,a,t⟩
    erw [←ins_single (u := u) (n+2) (cwalk (n+1) a t), ←push_single (u:=u) (n+1) a t]
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hor_ins, keep_push, first_push, map_add,
      keep_pre, keep_push_cycle]
    by_cases he : H = K
    · subst H
      simp only [gate_eq, hor_ins]
      have fp : first n K (pre u (n+1) a (Finsupp.single t 1)) = first n K (Finsupp.single t 1) := by
        rcases t with ⟨J,b,r⟩
        erw [←push_single (u:=u) n b r, pre_push, first_push, first_push]
      rw [fp]
      exact pair_cancel _ _ _
    · simp only [gate_ne he, first_pre_ne a he, map_zero, add_zero, two_cancel]
  exact LinearMap.congr_fun h z

noncomputable def post (f : EqMap u v) (n : ℕ) (H : Orbit) : W u n H →ₗ[F] W v n H := lm (mapWalk f n H)
noncomputable def postBar (f : EqMap u v) (n : ℕ) : Bar u n →ₗ[F] Bar v n := lm (fun t => ⟨t.1,mapWalk f n t.1 t.2⟩)

lemma post_ins (f : EqMap u v) (n : ℕ) (z : W u n H) :
    postBar f n (ins u n H z) = ins v n H (post f n H z) := by
  have h : (postBar f n).comp (ins u n H) = (ins v n H).comp (post f n H) := by
    apply bar_lin_ext
    intro t
    simp only [LinearMap.comp_apply, ins_single, postBar, post, lm_single]
  exact LinearMap.congr_fun h z

lemma post_push (f : EqMap u v) (n : ℕ) (a : Arrow H K) (z : W u n K) :
    post f (n+1) H (push u n a z) = push v n a (post f n K z) := by
  have h : (post f (n+1) H).comp (push u n a) = (push v n a).comp (post f n K) := by
    apply bar_lin_ext
    intro t
    rw [LinearMap.comp_apply, LinearMap.comp_apply, push_single]
    unfold post
    rw [lm_single, lm_single, push_single]
    rfl
  exact LinearMap.congr_fun h z

lemma post_pre (f : EqMap u v) (n : ℕ) (a : Arrow H K) (z : W u n K) :
    post f n H (pre u n a z) = pre v n a (post f n K z) := by
  have h : (post f n H).comp (pre u n a) = (pre v n a).comp (post f n K) := by
    apply bar_lin_ext
    intro t
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pre_single]
    unfold post
    rw [lm_single, lm_single, pre_single]
    cases n
    · exact congrArg (fun q : Walk v 0 H => Finsupp.single q (1 : F)) (comp_assoc a t f)
    · rfl
  exact LinearMap.congr_fun h z

lemma keep_post (f : EqMap u v) (n : ℕ) (z : W u (n+1) H) :
    keep v n H (post f (n+1) H z) = post f n H (keep u n H z) := by
  induction n generalizing H with
  | zero =>
    have h : (keep v 0 H).comp (post f 1 H) = (post f 0 H).comp (keep u 0 H) := by
      apply bar_lin_ext
      rintro ⟨K,a,t⟩
      erw [←push_single (u:=u) 0 a t]
      simp only [LinearMap.comp_apply]
      rw [post_push, keep_push_zero, keep_push_zero, post_pre]
    exact LinearMap.congr_fun h z
  | succ n ih =>
    have h : (keep v (n+1) H).comp (post f (n+2) H) = (post f (n+1) H).comp (keep u (n+1) H) := by
      apply bar_lin_ext
      rintro ⟨K,a,t⟩
      erw [←push_single (u:=u) (n+1) a t]
      simp only [LinearMap.comp_apply]
      rw [post_push, keep_push (u:=v) n a, keep_push (u:=u) n a, map_add (post f (n+1) H), post_pre, post_push, ih]
    exact LinearMap.congr_fun h z

lemma first_post (f : EqMap u v) (n : ℕ) (z : W u (n+1) H) :
    first n H (post f (n+1) H z) = postBar f n (first n H z) := by
  have h : (first n H).comp (post f (n+1) H) = (postBar f n).comp (first n H) := by
    apply bar_lin_ext
    rintro ⟨K,a,t⟩
    erw [←push_single (u:=u) n a t, LinearMap.comp_apply, LinearMap.comp_apply, post_push, first_push, first_push]
    by_cases he : H = K
    · subst H
      rw [gate_eq, gate_eq, post_ins]
    · rw [gate_ne he, gate_ne he, map_zero]
  exact LinearMap.congr_fun h z

lemma hor_post (f : EqMap u v) (n : ℕ) (z : Bar u (n+1)) :
    horizontal v n (postBar f (n+1) z) = postBar f n (horizontal u n z) := by
  have h : (horizontal v n).comp (postBar f (n+1)) = (postBar f n).comp (horizontal u n) := by
    apply bar_lin_ext
    rintro ⟨H,t⟩
    erw [←ins_single (u:=u) (n+1) t, LinearMap.comp_apply, LinearMap.comp_apply, post_ins]
    rw [hor_ins, keep_post, first_post, hor_ins, map_add (postBar f n), post_ins]
  exact LinearMap.congr_fun h z

lemma vertical_post (n : ℕ) : vertical n = postBar firstEndpoint n + postBar secondEndpoint n := by
  apply bar_lin_ext
  intro t
  simp [vertical, postBar]

lemma hor_vert (n : ℕ) (z : Bar edgeAct (n+1)) :
    horizontal vertexAct n (vertical (n+1) z) = vertical n (horizontal edgeAct n z) := by
  simp only [vertical_post, LinearMap.add_apply, map_add, hor_post]

structure Rep (u : G → A → A) where
  L : Type
  level : L → Orbit
  equiv : (Σ l : L, G ⧸ level l) ≃ A
  cov : ∀ (l : L) (g : G) (x : G ⧸ level l),
    equiv ⟨l, orbitAct (level l) g x⟩ = u g (equiv ⟨l,x⟩)

noncomputable def Rep.out (r : Rep u) (l : r.L) : EqMap (orbitAct (r.level l)) u :=
  mkEqMap _ _ (fun x => r.equiv ⟨l,x⟩) (r.cov l)
def Ev {B : Type} {v : G → B → B} (f : EqMap u v) (x : A) : B := by
  letI : VAdd G A := ⟨u⟩
  letI : VAdd G B := ⟨v⟩
  exact f.toFun x

lemma Ev_law {B : Type} {v : G → B → B} (f : EqMap u v) (g : G) (x : A) :
    Ev f (u g x) = v g (Ev f x) := by
  cases f with | mk f hf => exact hf g x

lemma Ev_inj {B : Type} {v : G → B → B} {f g : EqMap u v} (h : ∀ x, Ev f x = Ev g x) : f = g := by
  cases f; cases g
  congr
  exact funext h

lemma Ev_comp {B C : Type} {v : G → B → B} {w : G → C → C} (f : EqMap v w) (g : EqMap u v) (x : A) :
    Ev (compose f g) x = Ev f (Ev g x) := by cases f; cases g; rfl

lemma orbit_transitive (x : G ⧸ H) : ∃ g, orbitAct H g 0 = x := by
  obtain ⟨g,hg⟩ := Quotient.exists_rep x
  exact ⟨g, (add_zero _).trans hg⟩

noncomputable def Rep.idx (r : Rep u) (t : EqMap (orbitAct H) u) : r.L := (r.equiv.symm (Ev t 0)).1

lemma Rep.idx_const (r : Rep u) (t : EqMap (orbitAct H) u) (x : G ⧸ H) :
    (r.equiv.symm (Ev t x)).1 = r.idx t := by
  obtain ⟨g,rfl⟩ := orbit_transitive x
  have h := r.cov (r.idx t) g (r.equiv.symm (Ev t 0)).2
  have hh : r.equiv ⟨r.idx t, (r.equiv.symm (Ev t 0)).2⟩ = Ev t 0 := r.equiv.apply_symm_apply _
  rw [hh, ←Ev_law t g 0] at h
  rw [←h, Equiv.symm_apply_apply]

noncomputable def Rep.coord (r : Rep u) (t : EqMap (orbitAct H) u) (x : G ⧸ H) : G ⧸ r.level (r.idx t) :=
  r.idx_const t x ▸ (r.equiv.symm (Ev t x)).2

lemma sigma_transport {I : Type} {B : I → Type} {i j : I} (h : i = j) (x : B i) :
    (⟨j,h ▸ x⟩ : Sigma B) = ⟨i,x⟩ := by cases h; rfl

lemma Rep.coord_eq (r : Rep u) (t : EqMap (orbitAct H) u) (x : G ⧸ H) :
    (⟨r.idx t, r.coord t x⟩ : Σ l, G ⧸ r.level l) = r.equiv.symm (Ev t x) := sigma_transport (r.idx_const t x) _

noncomputable def Rep.arr (r : Rep u) (t : EqMap (orbitAct H) u) : Arrow H (r.level (r.idx t)) :=
  mkEqMap _ _ (r.coord t) (by
    intro g x
    apply (Sigma.mk.inj_iff.mp (show (⟨r.idx t, r.coord t (orbitAct H g x)⟩ : Σ l, G ⧸ r.level l) =
        ⟨r.idx t, orbitAct (r.level (r.idx t)) g (r.coord t x)⟩ from ?_)).2.eq
    apply r.equiv.injective
    rw [r.coord_eq, Equiv.apply_symm_apply, Ev_law, r.cov, r.coord_eq, Equiv.apply_symm_apply])

noncomputable def Rep.extWalk (r : Rep u) (t : EqMap (orbitAct H) u) : Walk u 1 H :=
  cwalk 0 (r.arr t) (r.out (r.idx t))

lemma Rep.factor (r : Rep u) (t : EqMap (orbitAct H) u) : compose (r.out (r.idx t)) (r.arr t) = t := by
  apply Ev_inj
  intro x
  rw [Ev_comp]
  change r.equiv ⟨r.idx t, r.coord t x⟩ = _
  rw [r.coord_eq, Equiv.apply_symm_apply]

lemma Rep.ext_eq (r : Rep u) (t : EqMap (orbitAct H) u) (l : r.L) (f : Arrow H (r.level l))
    (h : ∀ x, r.equiv ⟨l, Ev f x⟩ = Ev t x) : r.extWalk t = cwalk 0 f (r.out l) := by
  have hh (x : G ⧸ H) : (⟨r.idx t, r.coord t x⟩ : Σ l, G ⧸ r.level l) = ⟨l, Ev f x⟩ := by
    apply r.equiv.injective
    rw [r.coord_eq, Equiv.apply_symm_apply, h]
  have hl := congrArg Sigma.fst (hh 0)
  change r.idx t = l at hl
  subst l
  have hf : r.arr t = f := by
    apply Ev_inj
    intro x
    exact (Sigma.mk.inj_iff.mp (hh x)).2.eq
  unfold Rep.extWalk
  rw [hf]

lemma Rep.ext_natural (r : Rep u) (b : Arrow H K) (t : EqMap (orbitAct K) u) :
    r.extWalk (compose t b) = preWalk b 1 (r.extWalk t) := by
  change r.extWalk (compose t b) = cwalk 0 (compose (r.arr t) b) (r.out (r.idx t))
  apply r.ext_eq
  intro x
  rw [Ev_comp, Ev_comp]
  change r.equiv ⟨r.idx t, r.coord t (Ev b x)⟩ = _
  rw [r.coord_eq, Equiv.apply_symm_apply]

noncomputable def edgeRep : Rep edgeAct where
  L := Unit
  level := fun _ => ⊥
  equiv :=
    { toFun := fun x => QuotientAddGroup.quotientBot x.2
      invFun := fun x => ⟨(), QuotientAddGroup.quotientBot.symm x⟩
      left_inv := by rintro ⟨⟨⟩,x⟩; simp
      right_inv := by intro x; exact QuotientAddGroup.quotientBot.apply_symm_apply x }
  cov := by
    intro l g x
    change QuotientAddGroup.quotientBot (QuotientAddGroup.mk' (⊥ : Orbit) g + x) = g + QuotientAddGroup.quotientBot x
    rw [map_add]
    rfl

def vertexHom (i : Bool) : G →+ F where
  toFun g := if i then g.1 + g.2 else g.2
  map_zero' := by cases i <;> simp
  map_add' g h := by cases i <;> simp <;> ac_rfl

lemma vertexHom_surj (i : Bool) : Function.Surjective (vertexHom i) := by
  intro x
  refine ⟨(0,x), ?_⟩
  cases i <;> simp [vertexHom]

noncomputable def vertexQuot (i : Bool) : (G ⧸ (vertexHom i).ker) ≃+ F :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ (vertexHom_surj i)

lemma vertexQuot_mk (i : Bool) (g : G) : vertexQuot i (QuotientAddGroup.mk' (vertexHom i).ker g) = vertexHom i g := rfl

noncomputable def vertexRep : Rep vertexAct where
  L := Bool
  level i := (vertexHom i).ker
  equiv :=
    { toFun := fun x => if x.1 then Sum.inr (vertexQuot x.1 x.2) else Sum.inl (vertexQuot x.1 x.2)
      invFun := fun x => match x with
        | .inl t => ⟨false, (vertexQuot false).symm t⟩
        | .inr t => ⟨true, (vertexQuot true).symm t⟩
      left_inv := by rintro ⟨i,x⟩; cases i <;> simp
      right_inv := by rintro (x|x) <;> simp }
  cov := by
    intro i g x
    cases i
    · change Sum.inl (vertexQuot false (QuotientAddGroup.mk' _ g + x)) = (Sum.inl (g.2 + vertexQuot false x) : Vertices)
      rw [map_add, vertexQuot_mk]
      rfl
    · change Sum.inr (vertexQuot true (QuotientAddGroup.mk' _ g + x)) = (Sum.inr (g.1 + g.2 + vertexQuot true x) : Vertices)
      rw [map_add, vertexQuot_mk]
      rfl

noncomputable def stretch (r : Rep u) : (n : ℕ) → (H : Orbit) → Walk u n H → Walk u (n+1) H
  | 0, _, t => r.extWalk t
  | n+1, _, t => cwalk (n+1) t.2.1 (stretch r n t.1 t.2.2)

noncomputable def step (r : Rep u) (n : ℕ) (H : Orbit) : W u n H →ₗ[F] W u (n+1) H := lm (stretch r n H)
noncomputable def stepBar (r : Rep u) (n : ℕ) : Bar u n →ₗ[F] Bar u (n+1) := lm (fun t => ⟨t.1,stretch r n t.1 t.2⟩)

lemma step_ins (r : Rep u) (n : ℕ) (z : W u n H) :
    stepBar r n (ins u n H z) = ins u (n+1) H (step r n H z) := by
  have h : (stepBar r n).comp (ins u n H) = (ins u (n+1) H).comp (step r n H) := by
    apply bar_lin_ext
    intro t
    simp only [LinearMap.comp_apply, ins_single, stepBar, step, lm_single]
  exact LinearMap.congr_fun h z

lemma step_push (r : Rep u) (n : ℕ) (a : Arrow H K) (z : W u n K) :
    step r (n+1) H (push u n a z) = push u (n+1) a (step r n K z) := by
  have h : (step r (n+1) H).comp (push u n a) = (push u (n+1) a).comp (step r n K) := by
    apply bar_lin_ext
    intro t
    rw [LinearMap.comp_apply, LinearMap.comp_apply, push_single]
    unfold step
    rw [lm_single, lm_single, push_single]
    rfl
  exact LinearMap.congr_fun h z

lemma step_pre (r : Rep u) (n : ℕ) (a : Arrow H K) (z : W u n K) :
    step r n H (pre u n a z) = pre u (n+1) a (step r n K z) := by
  have h : (step r n H).comp (pre u n a) = (pre u (n+1) a).comp (step r n K) := by
    apply bar_lin_ext
    intro t
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pre_single]
    unfold step
    rw [lm_single, lm_single, pre_single]
    cases n
    · exact congrArg (fun q : Walk u 1 H => Finsupp.single q (1 : F)) (r.ext_natural a t)
    · rfl
  exact LinearMap.congr_fun h z

lemma keep_step_zero (r : Rep u) (z : W u 0 H) : keep u 0 H (step r 0 H z) = z := by
  have h : (keep u 0 H).comp (step r 0 H) = LinearMap.id := by
    apply bar_lin_ext
    intro t
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    unfold step
    rw [lm_single, keep_single]
    exact congrArg (fun q : Walk u 0 H => Finsupp.single q (1 : F)) (r.factor t)
  exact LinearMap.congr_fun h z

lemma keep_step (r : Rep u) (n : ℕ) (z : W u (n+1) H) : keep u (n+1) H (step r (n+1) H z) = z + step r n H (keep u n H z) := by
  induction n generalizing H with
  | zero =>
    have h : (keep u 1 H).comp (step r 1 H) = (LinearMap.id : W u 1 H →ₗ[F] W u 1 H) + (step r 0 H).comp (keep u 0 H) := by
      apply bar_lin_ext
      rintro ⟨K,a,t⟩
      erw [←push_single (u:=u) 0 a t]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply]
      rw [step_push, keep_push (u:=u) 0 a, keep_step_zero, keep_push_zero, step_pre, add_comm]
    exact LinearMap.congr_fun h z
  | succ n ih =>
    have h : (keep u (n+2) H).comp (step r (n+2) H) = (LinearMap.id : W u (n+2) H →ₗ[F] W u (n+2) H) + (step r (n+1) H).comp (keep u (n+1) H) := by
      apply bar_lin_ext
      rintro ⟨K,a,t⟩
      erw [←push_single (u:=u) (n+1) a t]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply]
      rw [step_push, keep_push (u:=u) (n+1) a, ih, map_add (push u (n+1) a), keep_push (u:=u) n a,
        map_add (step r (n+1) H), step_pre, step_push]
      abel
    exact LinearMap.congr_fun h z

lemma first_step (r : Rep u) (n : ℕ) (z : W u (n+1) H) :
    first (n+1) H (step r (n+1) H z) = stepBar r n (first n H z) := by
  have h : (first (n+1) H).comp (step r (n+1) H) = (stepBar r n).comp (first n H) := by
    apply bar_lin_ext
    rintro ⟨K,a,t⟩
    erw [←push_single (u:=u) n a t, LinearMap.comp_apply, LinearMap.comp_apply, step_push, first_push, first_push]
    by_cases he : H = K
    · subst H
      rw [gate_eq, gate_eq, step_ins]
    · rw [gate_ne he, gate_ne he, map_zero]
  exact LinearMap.congr_fun h z

lemma hor_step (r : Rep u) (n : ℕ) (z : Bar u (n+1)) :
    horizontal u (n+1) (stepBar r (n+1) z) = z + stepBar r n (horizontal u n z) := by
  have h : (horizontal u (n+1)).comp (stepBar r (n+1)) = LinearMap.id + (stepBar r n).comp (horizontal u n) := by
    apply bar_lin_ext
    rintro ⟨H,t⟩
    rw [←ins_single (u:=u) (n+1) t, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]
    rw [step_ins, hor_ins, keep_step, first_step, hor_ins, map_add (ins u (n+1) H), map_add (stepBar r n), step_ins, add_assoc]
  exact LinearMap.congr_fun h z

lemma positive_exact (r : Rep u) (n : ℕ) (z : Bar u (n+1)) (h : horizontal u n z = 0) :
    ∃ w, horizontal u (n+1) w = z := ⟨stepBar r (n+1) z, by rw [hor_step, h, map_zero, add_zero]⟩

noncomputable def edgeAug : Bar edgeAct 0 →ₗ[F] F := Finsupp.linearCombination F (fun _ => 1)
noncomputable def vertexLeftAug : Bar vertexAct 0 →ₗ[F] F :=
  Finsupp.linearCombination F (fun t => match Ev t.2 0 with | .inl _ => 1 | .inr _ => 0)

lemma edgeAug_vertical : vertexLeftAug.comp (vertical 0) = edgeAug := by
  apply bar_lin_ext
  rintro ⟨H,t⟩
  rw [LinearMap.comp_apply, vertical_post, LinearMap.add_apply, postBar, lm_single, postBar, lm_single, map_add]
  simp only [vertexLeftAug, edgeAug, Finsupp.linearCombination_single, one_smul]
  change (1 : F) + 0 = 1
  exact add_zero _

lemma edge_zero_exact (z : Bar edgeAct 0) (hz : vertical 0 z = 0) : ∃ w, horizontal edgeAct 0 w = z := by
  have ha : edgeAug z = 0 := by rw [←edgeAug_vertical, LinearMap.comp_apply, hz, map_zero]
  let e : Bar edgeAct 0 := Finsupp.single ⟨⊥, edgeRep.out ()⟩ 1
  have h : (horizontal edgeAct 0).comp (stepBar edgeRep 0) = LinearMap.id + edgeAug.smulRight e := by
    apply bar_lin_ext
    rintro ⟨H,t⟩
    have hh : H = ⊥ := le_antisymm (orbit_le (edgeRep.arr t)) bot_le
    subst H
    rw [←ins_single (u:=edgeAct) 0 t, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      step_ins, hor_ins, keep_step_zero, ins_single]
    unfold step
    rw [lm_single]
    have he : stretch edgeRep 0 ⊥ t = cwalk 0 (edgeRep.arr t) (edgeRep.out ()) := by
      change cwalk 0 (edgeRep.arr t) (edgeRep.out (edgeRep.idx t)) = _
      congr 1
    rw [he, ←push_single (u:=edgeAct) 0 (edgeRep.arr t) (edgeRep.out ()), first_push]
    erw [gate_eq (u:=edgeAct) (K:=⊥) 0 (Finsupp.single (edgeRep.out ()) 1), ins_single]
    simp [edgeAug, e]
  refine ⟨stepBar edgeRep 0 z, ?_⟩
  have hh := LinearMap.congr_fun h z
  simpa [ha] using hh

lemma split_bar {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (f : M →ₗ[F] N) (h : Function.Surjective f) : ∃ g : N →ₗ[F] M, Function.RightInverse g f := by
  classical
  let b := Module.Free.chooseBasis F N
  choose s hs using h
  let g := b.constr F (fun i => s (b i))
  refine ⟨g, ?_⟩
  have hh : f.comp g = LinearMap.id := by
    apply b.ext
    intro i
    simp [g, hs]
  intro y
  exact LinearMap.congr_fun hh y

lemma zigzag_bar {X₃ X₂ X₁ X₀ Y₂ Y₁ Y₀ W : Type}
    [AddCommGroup X₃] [Module F X₃] [AddCommGroup X₂] [Module F X₂]
    [AddCommGroup X₁] [Module F X₁] [AddCommGroup X₀] [Module F X₀]
    [AddCommGroup Y₂] [Module F Y₂] [AddCommGroup Y₁] [Module F Y₁]
    [AddCommGroup Y₀] [Module F Y₀] [AddCommGroup W] [Module F W]
    (a₃ : X₃ →ₗ[F] X₂) (a₂ : X₂ →ₗ[F] X₁) (a₁ : X₁ →ₗ[F] X₀)
    (b₂ : Y₂ →ₗ[F] Y₁) (b₁ : Y₁ →ₗ[F] Y₀) (b₀ : Y₀ →ₗ[F] W)
    (v₂ : Y₂ →ₗ[F] X₂) (v₁ : Y₁ →ₗ[F] X₁) (v₀ : Y₀ →ₗ[F] X₀)
    (Q : Submodule F Y₀) (memQ : ∀ z, z ∈ Q ↔ v₀ z = 0 ∧ b₀ z = 0)
    (ha : ∀ x, a₂ (a₃ x) = 0) (ha' : ∀ x, a₁ (a₂ x) = 0)
    (hb : ∀ y, b₁ (b₂ y) = 0) (hd : ∀ y, b₀ (b₁ y) = 0)
    (hc₂ : ∀ y, a₂ (v₂ y) = v₁ (b₂ y)) (hc₁ : ∀ y, a₁ (v₁ y) = v₀ (b₁ y))
    (ex₂ : ∀ x, a₂ x = 0 → ∃ z, a₃ z = x)
    (ex₁ : ∀ x, a₁ x = 0 → ∃ z, a₂ z = x)
    (ey₁ : ∀ y, b₁ y = 0 → ∃ z, b₂ z = y)
    (ey₀ : ∀ y, v₀ y = 0 → b₀ y = 0 → ∃ z, b₁ z = y) :
    let P := Submodule.comap a₂ (LinearMap.range v₁)
    ZigzagIsIso (Submodule.comap P.subtype (LinearMap.range a₃ ⊔ LinearMap.range v₂))
      (Submodule.comap Q.subtype (Submodule.map b₁ (LinearMap.ker v₁)))
      (fun x => a₂ x.1) v₁ b₁ (fun z => z.1) := by
  classical
  dsimp only
  let P := Submodule.comap a₂ (LinearMap.range v₁)
  let P' := Submodule.comap P.subtype (LinearMap.range a₃ ⊔ LinearMap.range v₂)
  let Q' := Submodule.comap Q.subtype (Submodule.map b₁ (LinearMap.ker v₁))
  change ZigzagIsIso P' Q' (fun x => a₂ x.1) v₁ b₁ (fun z => z.1)
  obtain ⟨s, hs⟩ := split_bar v₁.rangeRestrict (by
    intro x
    obtain ⟨y,hy⟩ := x.2
    exact ⟨y, Subtype.ext hy⟩)
  let l := s.comp ((a₂.comp P.subtype).codRestrict (LinearMap.range v₁) (fun x => x.2))
  have hl (x : P) : v₁ (l x) = a₂ x.1 := congrArg Subtype.val (hs ⟨a₂ x.1, x.2⟩)
  have mem (x : P) (y : Y₁) (h : v₁ y = a₂ x.1) : b₁ y ∈ Q :=
    (memQ _).mpr ⟨by rw [←hc₁, h, ha'], hd y⟩
  let k := (b₁.comp l).codRestrict Q (fun x => mem x (l x) (hl x))
  have eqk (x : P) (y : Y₁) (h : v₁ y = a₂ x.1) :
      Q'.mkQ (k x) = Q'.mkQ ⟨b₁ y, mem x y h⟩ := by
    rw [←sub_eq_zero, ←map_sub]
    apply (Submodule.Quotient.mk_eq_zero Q').mpr
    change b₁ (l x) - b₁ y ∈ Submodule.map b₁ (LinearMap.ker v₁)
    refine ⟨l x - y, ?_, map_sub b₁ _ _⟩
    change v₁ (l x - y) = 0
    rw [map_sub, hl, h, sub_self]
  have van : P' ≤ LinearMap.ker (Q'.mkQ.comp k) := by
    intro x hx
    change x.1 ∈ LinearMap.range a₃ ⊔ LinearMap.range v₂ at hx
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨r,rfl⟩, _, ⟨t,rfl⟩, ht⟩
    change Q'.mkQ (k x) = 0
    have h : v₁ (b₂ t) = a₂ x.1 := by rw [←ht, map_add, ha, zero_add, hc₂]
    rw [eqk x (b₂ t) h]
    apply (Submodule.Quotient.mk_eq_zero Q').mpr
    change b₁ (b₂ t) ∈ Submodule.map b₁ (LinearMap.ker v₁)
    rw [hb]
    exact Submodule.zero_mem _
  let d := P'.liftQ (Q'.mkQ.comp k) van
  have rule (x : P) (y : Y₁) (h : v₁ y = a₂ x.1) :
      d (P'.mkQ x) = Q'.mkQ ⟨b₁ y, mem x y h⟩ := eqk x y h
  have inj : Function.Injective d := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x,rfl⟩ := P'.mkQ_surjective q
    change d (P'.mkQ x) = 0 at hq
    rw [rule x (l x) (hl x)] at hq
    have h := (Submodule.Quotient.mk_eq_zero Q').mp hq
    change b₁ (l x) ∈ Submodule.map b₁ (LinearMap.ker v₁) at h
    obtain ⟨y,hy,he⟩ := h
    change v₁ y = 0 at hy
    obtain ⟨t,ht⟩ := ey₁ (l x - y) (by rw [map_sub, he, sub_self])
    have hh : a₂ (x.1 - v₂ t) = 0 := by
      rw [map_sub, hc₂, ht, map_sub, hl, hy, sub_zero, sub_self]
    obtain ⟨r,hr⟩ := ex₂ _ hh
    apply (Submodule.Quotient.mk_eq_zero P').mpr
    change x.1 ∈ LinearMap.range a₃ ⊔ LinearMap.range v₂
    exact Submodule.mem_sup.mpr ⟨_, ⟨r,rfl⟩, _, ⟨t,rfl⟩, eq_sub_iff_add_eq.mp hr⟩
  have surj : Function.Surjective d := by
    intro q
    obtain ⟨z,rfl⟩ := Q'.mkQ_surjective q
    have hz := (memQ z.1).mp z.2
    obtain ⟨y,hy⟩ := ey₀ _ hz.1 hz.2
    obtain ⟨x,hx⟩ := ex₁ (v₁ y) (by rw [hc₁, hy, hz.1])
    let xx : P := ⟨x, ⟨y,hx.symm⟩⟩
    exact ⟨P'.mkQ xx, (rule xx y hx.symm).trans (congrArg Q'.mkQ (Subtype.ext hy))⟩
  exact ⟨LinearEquiv.ofBijective d ⟨inj,surj⟩, fun x y h => ⟨⟨b₁ y, mem x y h⟩, rfl, rule x y h⟩⟩

end OMA.S_mo_350956

open OMA.S_mo_350956

theorem OMA.solution : type_of% @OMA.S_mo_350956.main := by
  intro n
  change ZigzagIsIso (sourceBoundaries n) (targetBoundaries n)
    (fun x : sourceCycles n => horizontal vertexAct (n+1) x.1)
    (vertical (n+1)) (horizontal edgeAct n) (fun z : targetCycles n => z.1)
  cases n with
  | zero =>
    exact zigzag_bar (horizontal vertexAct 2) (horizontal vertexAct 1) (horizontal vertexAct 0)
      (horizontal edgeAct 1) (horizontal edgeAct 0) (0 : Bar edgeAct 0 →ₗ[F] F)
      (vertical 2) (vertical 1) (vertical 0) (targetCycles 0)
      (fun z => by change vertical 0 z = 0 ↔ _; simp)
      (hor_sq 1) (hor_sq 0) (hor_sq 0) (fun _ => rfl) (hor_vert 1) (hor_vert 0)
      (positive_exact vertexRep 1) (positive_exact vertexRep 0) (positive_exact edgeRep 0)
      (fun y hy _ => edge_zero_exact y hy)
  | succ n =>
    exact zigzag_bar (horizontal vertexAct (n+3)) (horizontal vertexAct (n+2)) (horizontal vertexAct (n+1))
      (horizontal edgeAct (n+2)) (horizontal edgeAct (n+1)) (horizontal edgeAct n)
      (vertical (n+3)) (vertical (n+2)) (vertical (n+1)) (targetCycles (n+1)) (fun _ => Iff.rfl)
      (hor_sq (n+2)) (hor_sq (n+1)) (hor_sq (n+1)) (hor_sq n) (hor_vert (n+2)) (hor_vert (n+1))
      (positive_exact vertexRep (n+2)) (positive_exact vertexRep (n+1)) (positive_exact edgeRep (n+1))
      (fun y _ hy => positive_exact edgeRep n y hy)