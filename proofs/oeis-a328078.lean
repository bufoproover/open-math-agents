import OMAStatements.S_oeis_a328078

open OMA.S_oeis_a328078 Relation
namespace PW
abbrev Z := ZMod 2
abbrev G := ℕ → ℕ → Z
def R (f : G) : G := fun x y => ∑ i ∈ Finset.range (x+1), f i y
def C (f : G) : G := fun x y => ∑ j ∈ Finset.range (y+1), f x j
def mix (u v : G) : G := fun x y => if y%2=0 then u (y/2) x else v (y/2) x
@[simp] lemma mix0 (u v : G) (x y : ℕ) : mix u v y (2*x) = u x y := by simp [mix]
@[simp] lemma mix1 (u v : G) (x y : ℕ) : mix u v y (2*x+1) = v x y := by simp [mix, Nat.add_div]
def field : ℕ → G × G
  | 0 => (1,1)
  | n+1 => (mix (field n).2 (field n).2,mix (field n).1 (C (field n).2))
abbrev V (n : ℕ) := (field n).1
abbrev H (n : ℕ) := (field n).2
def w (n : ℕ) := 2^(n/2)
lemma dims (n : ℕ) : w (n+1)=side n ∧ side (n+1)=2*w n := by
  unfold w side
  rw [show (n+1+1)/2=n/2+1 by omega,pow_succ,Nat.mul_comm]
  exact ⟨rfl,rfl⟩
lemma frame (n : ℕ) : (∀ y, V n 0 y=1 ∧ V n (w n) y=1) ∧ (∀ x, H n x 0=1 ∧ H n x (side n)=1) := by
  induction n with
  | zero => exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
  | succ n ih =>
    constructor
    · intro y
      change mix (H n) (H n) 0 y=1 ∧ mix (H n) (H n) (w (n+1)) y=1
      rw [(dims n).1]
      simp [mix,(ih.2 _).1,(ih.2 _).2]
    · intro x
      change mix (V n) (C (H n)) x 0=1 ∧ mix (V n) (C (H n)) x (side (n+1))=1
      rw [(dims n).2]
      simp [mix,(ih.1 _).1,(ih.1 _).2]
lemma agree (n : ℕ) : (∀ x y, x ≤ w n → y < side n → V (n+1) x y=V n x y) ∧ (∀ x y, x < w n → y ≤ side n → H (n+1) x y=H n x y) := by
  induction n with
  | zero =>
    constructor <;> intro x y hx hy
    · change y<1 at hy
      obtain rfl : y=0 := by omega
      rfl
    · change x<1 at hx
      change y≤1 at hy
      obtain rfl : x=0 := by omega
      interval_cases y <;> decide
  | succ n ih =>
    have d := dims n
    constructor <;> intro x y hx hy
    · change mix (H (n+1)) (H (n+1)) x y = mix (H n) (H n) x y
      simp [mix,ih.2 _ _ (by omega : y/2<w n) (by omega : x ≤ side n)]
    · change mix (V (n+1)) (C (H (n+1))) x y = mix (V n) (C (H n)) x y
      by_cases e : y%2=0
      · simp [mix,e,ih.1 _ _ (by omega : y/2≤w n) (by omega : x<side n)]
      · simp only [mix,e,if_false,C]
        apply Finset.sum_congr rfl
        intro j hj
        have : j<x+1 := Finset.mem_range.1 hj
        exact ih.2 _ _ (by omega) (by omega)
lemma not1 {z : Z} (h : z≠1) : z=0 := by fin_cases z <;> trivial
lemma clear_field (n x y : ℕ) : V n (x+1) (y+1)≠1 → H n (x+1) (y+1)≠1 → V n (x+1) y≠1 ∧ H n x (y+1)≠1 := by
  induction n generalizing x y with
  | zero => simp [V,field]
  | succ n ih =>
    change mix (H n) (H n) _ _ ≠ 1 → mix (V n) (C (H n)) _ _ ≠ 1 → _
    change _ → _ → mix (H n) (H n) _ _ ≠ 1 ∧ mix (V n) (C (H n)) _ _ ≠ 1
    rcases Nat.mod_two_eq_zero_or_one y with e|e
    · obtain ⟨k,rfl⟩ : ∃ k,y=2*k := ⟨y/2,by omega⟩
      simp only [mix0,mix1]
      intro h c
      exact ⟨h,by simpa [C,Finset.sum_range_succ,not1 h] using c⟩
    · obtain ⟨k,rfl⟩ : ∃ k,y=2*k+1 := ⟨y/2,by omega⟩
      rw [show 2*k+1+1=2*(k+1) by omega]
      simp only [mix0,mix1]
      intro h v; exact (ih k x v h).symm
lemma ctest (f : G) (x y : ℕ) (D : ℕ → Prop) [DecidablePred D] (bd : f x 0=1)
    (rel : ∀ j, j≤y → (D j ↔ f x j=1)) : ((Finset.range (y+1)).filter (fun j => j≠0 ∧ D j)).card%2=0 ↔ C f x y=1 := by
  induction y with
  | zero => simp [C,bd,Finset.filter_singleton]
  | succ y ih =>
    have old := ih (fun j jle => rel j (by omega))
    have rr := rel (y+1) (by omega)
    rw [Finset.range_add_one (n:=y+1),Finset.filter_insert]
    have cs : C f x (y+1) = C f x y + f x (y+1) := Finset.sum_range_succ ..
    rw [cs]
    by_cases d : D (y+1)
    · simp [d,Finset.mem_filter,Finset.card_insert_of_notMem,rr.mp d]
      rcases eq_or_ne (C f x y) 1 with h|h
      · simp_all <;> omega
      · have zz := not1 h; simp_all <;> omega
    · simp [d,not1 (mt rr.mpr d),old]

def sw (g : Grid) : Grid := ⟨fun x y => g.horizontal y x, fun x y => g.vertical y x⟩
def orient (n : ℕ) (g : Grid) := if n%2=0 then g else sw g
def Fit (s d e : ℕ) (g : Grid) (v h : G) : Prop :=
  (∀ x y, g.vertical x y=true ↔ x ≤ s ∧ y<s ∧ d∣x ∧ v (x/d) (y/e)=1) ∧
  (∀ x y, g.horizontal x y=true ↔ x<s ∧ y ≤ s ∧ e∣y ∧ h (x/d) (y/e)=1)
lemma scaled_pen (f : G) (x y e : ℕ) (wall : ℕ → Bool) (he : 0<e) (bd : f x 0=1)
    (rel : ∀ j, j≤y → (wall j=true ↔ e∣j ∧ f x (j/e)=1)) : penDown wall y=true ↔ C f x (y/e)=1 := by
  let A := (Finset.range (y/e+1)).filter (fun j => j≠0 ∧ f x j=1)
  let B := (Finset.Icc 1 y).filter (fun j => wall j=true)
  have card : B.card = A.card := by
    have eq : B = A.image (fun j => e*j) := by
      ext j
      simp only [B,A,Finset.mem_filter,Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
      constructor
      · rintro ⟨⟨jp,jy⟩,wj⟩
        obtain ⟨⟨k,rfl⟩,hk⟩ := (rel j jy).mp wj
        refine ⟨k,⟨?_,?_,by simpa [he] using hk⟩,rfl⟩
        · exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le he).2 (by simpa [Nat.mul_comm] using jy))
        · rintro rfl; simp at jp
      · rintro ⟨k,⟨ky,kp,hk⟩,rfl⟩
        have le : e*k≤y := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le he).1 (by omega)
        refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero he.ne' kp),le⟩, (rel _ le).2 ⟨dvd_mul_right _ _,?_⟩⟩
        simpa [he] using hk
    rw [eq,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left he h)]
  rw [penDown,decide_eq_true_eq,show (Finset.filter (fun t => wall t = true) (Finset.Icc 1 y)).card = B.card from rfl,card]
  exact ctest f x (y/e) (fun j => f x j=1) bd (fun _ _ => Iff.rfl)
lemma dquot (d x : ℕ) : x/(2*d)=(x/d)/2 := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm]
lemma par_div {d x : ℕ} (hd : 0<d) (hx : d∣x) :
    ((2*d)∣x ↔ (x/d)%2=0) ∧ (x%(2*d)=d ↔ (x/d)%2=1) := by
  obtain ⟨k,rfl⟩ := hx
  rw [Nat.mul_div_cancel_left _ hd,Nat.mul_comm 2 d]
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod_mul_left,Nat.mul_eq_zero]; simp [hd.ne']
  · rw [Nat.mul_mod_mul_left]
    constructor
    · intro h; exact Nat.eq_of_mul_eq_mul_left hd (by simpa using h)
    · intro h; simp [h]
lemma advance {s d e : ℕ} {g : Grid} {v h : G} (fg : Fit s (2*d) e g v h)
    (hd : 0<d) (he : 0<e) (hs : 2*d∣s) (bd : ∀ x, h x 0=1) :
    Fit s e d (sw (weave s d true g)) (mix h h) (mix v (C h)) := by
  constructor
  · intro x y
    change g.horizontal y x=true ↔ _
    rw [fg.2,dquot]
    simp [mix,and_left_comm]
  · intro x y
    change (g.vertical y x || (decide (0<y ∧ y<s ∧ y%(2*d)=d) && decide (x<s) && penDown (g.horizontal y) x))=true ↔ _
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,fg.1,dquot]
    by_cases dy : d∣y
    · have pp := par_div hd dy
      rcases Nat.mod_two_eq_zero_or_one (y/d) with q|q
      · simp [pp.1,pp.2,mix,q,dy,and_left_comm]
      · have pos : 0<y := by
          by_contra! bad
          have ez : y=0 := by omega
          simp [ez] at q
        have lt : y ≤ s → y<s := by
          intro le
          by_contra! hh
          have eq : y=s := by omega
          have := pp.1.mp (eq ▸ hs)
          omega
        have pen (hy : y<s) (hx : x<s) : penDown (g.horizontal y) x=true ↔ C h (y/d/2) (x/e)=1 := by
          refine scaled_pen h (y/d/2) x e (g.horizontal y) he (bd _) ?_
          intro j hj
          rw [fg.2,dquot]
          simp [hy,show j ≤ s by omega]
        simp only [pp.1,pp.2,q,dy,mix,one_ne_zero,if_false,false_and,and_false,false_or,true_and,and_true]
        constructor
        · rintro ⟨⟨⟨_,hy⟩,hx⟩,hp⟩; exact ⟨hx,hy.le,(pen hy hx).1 hp⟩
        · rintro ⟨hx,hy,hp⟩; exact ⟨⟨⟨pos,lt hy⟩,hx⟩,(pen (lt hy) hx).2 hp⟩
    · have no : ¬ 2*d∣y := fun h => dy ((dvd_mul_left d 2).trans h)
      have nr : y%(2*d)≠d := by
        intro hh
        apply dy
        refine ⟨2*(y/(2*d))+1,?_⟩
        calc
          y = (2*d)*(y/(2*d))+d := by simpa only [hh] using (Nat.div_add_mod y (2*d)).symm
          _ = _ := by ring
      simp [dy,no,nr]
lemma rotate_weave (s d : ℕ) (g : Grid) : sw (weave s d true (sw g)) = weave s d false g := by cases g; rfl
lemma dvd_bound {s x : ℕ} (hd : 0<s) : x ≤ s ∧ s∣x ↔ x=0 ∨ x=s := by
  constructor
  · rintro ⟨le,⟨k,rfl⟩⟩
    have k1 : k≤1 := (mul_le_mul_iff_right₀ hd).mp (by simpa [Nat.mul_comm] using le)
    interval_cases k <;> simp
  · rintro (rfl|rfl) <;> simp
lemma fit_pass (n s d e : ℕ) (hd : 0<d) (he : 0<e) (sx : s=d*w n) (sy : s=e*side n) : Fit s d e (orient n (passes s n)) (V n) (H n) := by
  induction n generalizing d e with
  | zero =>
    have ds : s=d := by simpa [w] using sx
    have es : s=e := by simpa [side] using sy
    subst d; subst e
    constructor <;> intro x y
    · change (decide ((x=0 ∨ x=s) ∧ y<s) : Bool)=true ↔ _
      simp only [decide_eq_true_eq,show V 0 (x/s) (y/s)=1 from rfl,and_true,← dvd_bound hd]
      tauto
    · change (decide ((y=0 ∨ y=s) ∧ x<s) : Bool)=true ↔ _
      simp only [decide_eq_true_eq,show H 0 (x/s) (y/s)=1 from rfl,and_true,← dvd_bound hd]
      tauto
  | succ n ih =>
    have sx' : s=(2*e)*w n := by rw [sy,(dims n).2]; ring
    have sy' : s=d*side n := by rwa [(dims n).1] at sx
    have sp : s/2^(n/2+1)=e := by
      rw [← show side (n+1)=2^(n/2+1) by unfold side; congr 1 <;> omega,sy]
      exact Nat.mul_div_cancel _ (by unfold side; positivity)
    have adv := advance (ih (2*e) d (by omega) hd sx' sy') he hd (show 2*e∣s from ⟨_,sx'⟩) (fun x => ((frame n).2 x).1)
    change Fit s d e _ (mix (H n) (H n)) (mix (V n) (C (H n)))
    by_cases b : n%2=0
    · have nb : (n+1)%2≠0 := by omega
      simpa only [orient,b,nb,if_true,if_false,passes,decide_true,sp] using adv
    · have nb : (n+1)%2=0 := by omega
      simpa only [orient,b,nb,if_true,if_false,passes,decide_false,sp,rotate_weave] using adv

def df (n : ℕ) := if n%2=0 then 1 else 2
lemma side_size (n : ℕ) : side n=df n*w n := by
  by_cases b : n%2=0
  · simp [df,b,side,w,show (n+1)/2=n/2 by omega]
  · simp [df,b,side,w,show (n+1)/2=n/2+1 by omega,pow_succ,Nat.mul_comm]
lemma df_cases (n : ℕ) : df n=1 ∨ df n=2 := by unfold df; split <;> simp
lemma fit_grid (n : ℕ) : Fit (side n) (df n) 1 (orient n (grid n)) (V n) (H n) :=
  fit_pass n _ _ 1 (by rcases df_cases n with h|h <;> omega) (by decide) (side_size n) (by simp)

def geom (g : Grid) (s : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ x y : ℕ,
    (g.vertical x y = true ∧ (s : ℝ)*p.1 = x ∧ (y : ℝ) ≤ (s : ℝ)*p.2 ∧ (s : ℝ)*p.2 ≤ (y : ℝ)+1) ∨
    (g.horizontal x y = true ∧ (s : ℝ)*p.2 = y ∧ (x : ℝ) ≤ (s : ℝ)*p.1 ∧ (s : ℝ)*p.1 ≤ (x : ℝ)+1)}
def mesh (w h : ℕ) (v u : G) : Set (ℝ × ℝ) :=
  {p | ∃ i j : ℕ,
    (i ≤ w ∧ j < h ∧ v i j=1 ∧ (w:ℝ)*p.1=i ∧ (j:ℝ) ≤ (h:ℝ)*p.2 ∧ (h:ℝ)*p.2 ≤ (j:ℝ)+1) ∨
    (i < w ∧ j ≤ h ∧ u i j=1 ∧ (h:ℝ)*p.2=j ∧ (i:ℝ) ≤ (w:ℝ)*p.1 ∧ (w:ℝ)*p.1 ≤ (i:ℝ)+1)}
def flip (v : G) : G := fun x y => v y x
lemma geom_swap (g : Grid) (s : ℕ) (p : ℝ × ℝ) : p ∈ geom g s ↔ p.swap ∈ geom (sw g) s := by
  change (∃ x y, _) ↔ (∃ x y, _)
  constructor <;> rintro ⟨i,j,h⟩ <;> exact ⟨j,i,h.symm⟩
lemma mesh_swap (w h : ℕ) (v u : G) (p : ℝ × ℝ) : p ∈ mesh w h v u ↔ p.swap ∈ mesh h w (flip u) (flip v) := by
  constructor <;> rintro ⟨i,j,hv|hh⟩
  · exact ⟨j,i,Or.inr ⟨hv.2.1,hv.1,hv.2.2⟩⟩
  · exact ⟨j,i,Or.inl ⟨hh.2.1,hh.1,hh.2.2⟩⟩
  · exact ⟨j,i,Or.inr ⟨hv.2.1,hv.1,hv.2.2⟩⟩
  · exact ⟨j,i,Or.inl ⟨hh.2.1,hh.1,hh.2.2⟩⟩
lemma geom_fit {s d k : ℕ} {g : Grid} {v u : G} (ds : d=1 ∨ d=2) (sz : s=d*k) (f : Fit s d 1 g v u) : geom g s=mesh k s v u := by
  subst s
  rcases ds with rfl|rfl
  · ext p
    simp [geom,mesh,f.1,f.2,and_assoc]
  · ext p
    have fl (i j : ℕ) : g.vertical i j=true ↔ i ≤ 2*k ∧ j < 2*k ∧ 2∣i ∧ v (i/2) j=1 := by simpa using f.1 i j
    have fh (i j : ℕ) : g.horizontal i j=true ↔ i < 2*k ∧ j ≤ 2*k ∧ u (i/2) j=1 := by simpa using f.2 i j
    constructor
    · rintro ⟨i,j,⟨e,x,yl,yu⟩|⟨e,y,xl,xu⟩⟩
      · obtain ⟨ib,jb,⟨l,rfl⟩,ev⟩ := (fl i j).1 e
        refine ⟨l,j,Or.inl ⟨by omega,jb,by simpa using ev,?_,yl,yu⟩⟩
        push_cast at x
        linarith
      · obtain ⟨ib,jb,eh⟩ := (fh i j).1 e
        have lb : (2:ℝ)*((i/2:ℕ):ℝ) ≤ i := by exact_mod_cast (show 2*(i/2) ≤ i by omega)
        have ub : (i:ℝ) ≤ 2*((i/2:ℕ):ℝ)+1 := by exact_mod_cast (show i ≤ 2*(i/2)+1 by omega)
        push_cast at xl xu
        exact ⟨i/2,j,Or.inr ⟨by omega,jb,eh,y,by linarith,by linarith⟩⟩
    · rintro ⟨i,j,⟨ib,jb,e,x,yl,yu⟩|⟨ib,jb,e,y,xl,xu⟩⟩
      · refine ⟨2*i,j,Or.inl ⟨(fl _ _).2 ⟨by omega,jb,dvd_mul_right _ _,by simpa using e⟩,?_,yl,yu⟩⟩
        push_cast; linarith
      · by_cases first : 2*(k:ℝ)*p.1 ≤ 2*i+1
        · exact ⟨2*i,j,Or.inr ⟨(fh _ _).2 ⟨by omega,jb,by simpa using e⟩,y,by push_cast; linarith,by push_cast; linarith⟩⟩
        · have q : (2*i+1)/2=i := by omega
          exact ⟨2*i+1,j,Or.inr ⟨(fh _ _).2 ⟨by omega,jb,by rwa [q]⟩,y,by push_cast; linarith,by push_cast; linarith⟩⟩
lemma geom_fit_swap {s d k : ℕ} {g : Grid} {v u : G} (ds : d=1 ∨ d=2) (sz : s=d*k) (f : Fit s d 1 (sw g) v u) : geom g s=mesh s k (flip u) (flip v) := by
  ext p
  rw [geom_swap,geom_fit ds sz f]
  exact mesh_swap k s v u p.swap
lemma mesh_cut {w h : ℕ} (hw : 0<w) (hh : 0<h) {v u v' u' : G}
    (vf : ∀ i j, i<w → j ≤ h → v' j i=u i j) (hf : ∀ i j, i ≤ w → j<h → u' j i=v i j)
    (top : ∀ i, i<w → u i h=1) :
    mesh (2*h) w v' u' ∩ {p | p.1 ≤ 1/2} = (fun p : ℝ × ℝ => (p.2/2,p.1)) '' mesh w h v u := by
  ext p
  constructor
  · rintro ⟨⟨i,j,wall⟩,cut⟩
    change p.1 ≤ 1/2 at cut
    refine ⟨(p.2,2*p.1),?_,?_⟩
    · rcases wall with ⟨hi,hj,e,x,yl,yu⟩ | ⟨hi,hj,e,y,xl,xu⟩
      · push_cast at x
        have ih : i ≤ h := by
          have hcut := mul_le_mul_of_nonneg_left cut (by positivity : (0:ℝ)≤2*h)
          exact_mod_cast (show (i:ℝ)≤h by linarith)
        exact ⟨j,i,Or.inr ⟨hj,ih,(vf j i hj ih) ▸ e,by dsimp; linarith only [x],yl,yu⟩⟩
      · push_cast at xl xu
        have ih : i ≤ h := by
          have hcut := mul_le_mul_of_nonneg_left cut (by positivity : (0:ℝ)≤2*h)
          exact_mod_cast (show (i:ℝ)≤h by linarith)
        rcases lt_or_eq_of_le ih with inner | border
        · exact ⟨j,i,Or.inl ⟨hj,inner,(hf j i hj inner) ▸ e,y,by dsimp; linarith only [xl],by dsimp; linarith only [xu]⟩⟩
        · subst i
          have atTop : (h:ℝ)*(2*p.1)=h := by
            have hcut := mul_le_mul_of_nonneg_left cut (by positivity : (0:ℝ)≤2*h)
            linarith
          rcases lt_or_eq_of_le hj with inside | endrow
          · exact ⟨j,h,Or.inr ⟨inside,le_rfl,top j inside,atTop,y.ge,by dsimp; linarith⟩⟩
          · subst j
            have prev : w-1<w := by omega
            have near : ((w-1:ℕ):ℝ)+1=w := by exact_mod_cast (show w-1+1=w by omega)
            exact ⟨w-1,h,Or.inr ⟨prev,le_rfl,top _ prev,atTop,by dsimp; linarith,by dsimp; linarith⟩⟩
    · apply Prod.ext <;> dsimp <;> ring
  · rintro ⟨q,⟨i,j,wall⟩,rfl⟩
    rcases wall with ⟨hi,hj,e,x,yl,yu⟩ | ⟨hi,hj,e,y,xl,xu⟩
    · have hpos : (0:ℝ)<h := by exact_mod_cast hh
      have upper : (j:ℝ)+1≤h := by exact_mod_cast (show j+1≤h by omega)
      have bound : q.2≤1 := (mul_le_mul_iff_right₀ hpos).mp (by linarith)
      refine ⟨⟨j,i,Or.inr ⟨by omega,hi,by rwa [hf i j hi hj],x,?_,?_⟩⟩,?_⟩
      · push_cast; linarith only [yl]
      · push_cast; linarith only [yu]
      · change q.2/2≤1/2; linarith
    · have cut : q.2≤1 := by
        by_contra! neg
        have pos : (0:ℝ)<h := by exact_mod_cast hh
        have jj : (j:ℝ)≤h := by exact_mod_cast hj
        nlinarith [mul_lt_mul_of_pos_left neg pos]
      refine ⟨⟨j,i,Or.inl ⟨by omega,hi,by rwa [vf i j hi hj],?_,xl,xu⟩⟩,?_⟩
      · push_cast; linarith only [y]
      · change q.2/2≤1/2; linarith
lemma draw_even (n : ℕ) (b : n%2=0) : drawing n=mesh (w n) (side n) (V n) (H n) :=
  geom_fit (df_cases n) (side_size n) (by simpa only [orient,b,if_true] using fit_grid n)
lemma draw_odd (n : ℕ) (b : n%2≠0) : drawing n=mesh (side n) (w n) (flip (H n)) (flip (V n)) :=
  geom_fit_swap (df_cases n) (side_size n) (by simpa only [orient,b,if_false] using fit_grid n)
lemma left_half (n : ℕ) : drawing (n+1) ∩ {p | p.1 ≤ 1/2} = (fun p : ℝ × ℝ => (p.2/2,p.1)) '' drawing n := by
  have dw := dims n
  by_cases b : n%2=0
  · have nb : (n+1)%2≠0 := by omega
    have sh : side n=w n := by simpa [df,b] using side_size n
    rw [draw_even n b,draw_odd _ nb,dw.1,dw.2,sh]
    apply mesh_cut (by unfold w; positivity) (by unfold w; positivity)
    · intro i j hi hj
      exact (agree n).2 _ _ hi (by omega)
    · intro i j hi hj
      exact (agree n).1 _ _ hi (by omega)
    · intro i hi
      rw [←sh]; exact ((frame n).2 i).2
  · have nb : (n+1)%2=0 := by omega
    have sh : side n=2*w n := by simpa [df,b] using side_size n
    rw [draw_odd n b,draw_even _ nb,dw.1,dw.2,sh]
    apply mesh_cut (by unfold w; positivity) (by unfold w; positivity)
    · intro i j hi hj
      exact (agree n).1 _ _ hj (by omega)
    · intro i j hi hj
      exact (agree n).2 _ _ hj (by omega)
    · intro i hi
      exact ((frame n).1 i).2

lemma comp_bij {α : Type} (G : SimpleGraph α) (r : α → α → Prop) (w : α → ℕ)
    (sm : ∀ x y, r x y → w y < w x) (edge : ∀ x y, G.Adj x y ↔ r x y ∨ r y x)
    (dia : ∀ x y z, r x y → r x z → ∃ t, ReflGen r y t ∧ ReflTransGen r z t) :
    Nat.card G.ConnectedComponent = Nat.card {x : α // ∀ y, ¬ r x y} := by
  classical
  let t := fun x => ∀ y, ¬ r x y
  let incl : {x // t x} → G.ConnectedComponent := fun x => G.connectedComponentMk x.val
  have jr := equivalence_join_reflTransGen dia
  have stop {x y} (hx : t x) (h : ReflTransGen r x y) : x=y := by
    induction h with
    | refl => rfl
    | tail _ e ih => subst_vars; exact (hx _ e).elim
  have join {x y} (h : G.Reachable x y) : Join (ReflTransGen r) x y := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact jr.refl _
    | cons adj _ ih =>
      apply jr.trans _ ih
      rcases (edge _ _).1 adj with a|a
      · exact ⟨_,.single a,.refl⟩
      · exact ⟨_,.refl,.single a⟩
  have inj : Function.Injective incl := by
    intro x y h
    obtain ⟨z,hx,hy⟩ := join (SimpleGraph.ConnectedComponent.exact h)
    exact Subtype.ext ((stop x.2 hx).trans (stop y.2 hy).symm)
  have reach (x : α) : ∃ y : {x // t x}, incl y = G.connectedComponentMk x := by
    induction k : w x using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases done : t x
      · exact ⟨⟨x,done⟩,rfl⟩
      · obtain ⟨y,hy⟩ : ∃ y, r x y := by simpa [t] using done
        obtain ⟨z,hz⟩ := ih (w y) (by have := sm x y hy; omega) y rfl
        exact ⟨z,hz.trans (SimpleGraph.ConnectedComponent.sound ((edge _ _).2 (Or.inr hy)).reachable)⟩
  have hs : Function.Surjective incl := fun c => by obtain ⟨x,rfl⟩ := c.exists_rep; exact reach x
  exact Nat.card_congr (Equiv.ofBijective incl ⟨inj,hs⟩).symm
abbrev Cell (s : ℕ) := Fin s × Fin s
def dn {s : ℕ} (g : Grid) (p q : Cell s) :=
    (p.1.val = q.1.val+1 ∧ p.2=q.2 ∧ g.vertical p.1 p.2=false) ∨
    (p.2.val = q.2.val+1 ∧ p.1=q.1 ∧ g.horizontal p.1 p.2=false)
def Clear (s : ℕ) (g : Grid) := ∀ x y, x+1<s → y+1<s → g.vertical (x+1) (y+1)≠true → g.horizontal (x+1) (y+1)≠true → g.vertical (x+1) y≠true ∧ g.horizontal x (y+1)≠true
lemma diamond {s : ℕ} (g : Grid) (cl : Clear s g) (p q u : Cell s) (a : dn g p q) (b : dn g p u) : ∃ t, ReflGen (dn g) q t ∧ ReflTransGen (dn g) u t := by
  rcases p with ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  rcases q with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  rcases u with ⟨⟨k,hk⟩,⟨l,hl⟩⟩
  simp only [dn, Fin.mk.injEq] at a b
  rcases a with ⟨rfl,rfl,na⟩|⟨rfl,rfl,na⟩ <;> rcases b with ⟨e,e',nb⟩|⟨e,e',nb⟩
  · obtain rfl : i=k := by omega
    subst_vars; exact ⟨_,.refl,.refl⟩
  · subst_vars
    obtain ⟨c1,c2⟩ := cl i l hx hy (by simp [na]) (by simp [nb])
    exact ⟨(⟨i,hi⟩,⟨l,hl⟩),.single (Or.inr ⟨rfl,rfl,Bool.eq_false_iff.mpr c2⟩),.single (Or.inl ⟨rfl,rfl,Bool.eq_false_iff.mpr c1⟩)⟩
  · subst_vars
    obtain ⟨c1,c2⟩ := cl k j hx hy (by simp [nb]) (by simp [na])
    exact ⟨(⟨k,hk⟩,⟨j,hj⟩),.single (Or.inl ⟨rfl,rfl,Bool.eq_false_iff.mpr c1⟩),.single (Or.inr ⟨rfl,rfl,Bool.eq_false_iff.mpr c2⟩)⟩
  · obtain rfl : j=l := by omega
    subst_vars; exact ⟨_,.refl,.refl⟩
lemma corner_count (n : ℕ) (cl : Clear (side n) (grid n))
    (left : ∀ y, y < side n → (grid n).vertical 0 y=true)
    (bot : ∀ x, x < side n → (grid n).horizontal x 0=true) : (a n : ℤ) = ∑ x ∈ Finset.range (side n), ∑ y ∈ Finset.range (side n), if (grid n).vertical x y=true ∧ (grid n).horizontal x y=true then (1:ℤ) else 0 := by
  classical
  let d := grid n
  let r := @dn (side n) d
  let w := fun p : Cell (side n) => p.1.val+p.2.val
  have sm (p q) (hy : r p q) : w q < w p := by rcases hy with ⟨h,h',g⟩|⟨h,h',g⟩ <;> simp [w,h,h']
  have ed (p q) : (cells n).Adj p q ↔ r p q ∨ r q p := by
    rw [cells,SimpleGraph.fromRel_adj]
    change (p≠q ∧ (r q p ∨ r p q)) ↔ _
    constructor
    · exact fun h => h.2.symm
    · intro e
      refine ⟨?_,e.symm⟩
      rintro rfl; rcases e with e|e <;> exact (lt_irrefl _ (sm _ _ e))
  have term (p : Cell (side n)) : (∀ q, ¬ r p q) ↔ d.vertical p.1 p.2=true ∧ d.horizontal p.1 p.2=true := by
    constructor
    · intro stop
      constructor
      · by_contra gap
        have pos : p.1.val≠0 := fun h => gap (h ▸ left _ p.2.isLt)
        exact stop (⟨p.1.val-1,by have := p.1.isLt; omega⟩,p.2) (Or.inl ⟨by dsimp; omega,rfl,Bool.eq_false_iff.mpr gap⟩)
      · by_contra gap
        have pos : p.2.val≠0 := fun h => gap (h ▸ bot _ p.1.isLt)
        exact stop (p.1,⟨p.2.val-1,by have := p.2.isLt; omega⟩) (Or.inr ⟨by dsimp; omega,rfl,Bool.eq_false_iff.mpr gap⟩)
    · rintro ⟨v,h⟩ q (⟨_,_,g⟩|⟨_,_,g⟩) <;> simp_all [r,dn]
  rw [a,comp_bij _ r w sm ed (diamond _ cl), Nat.card_congr (Equiv.subtypeEquivRight term), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_boole,Fintype.sum_prod_type]
  push_cast
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rfl
lemma clear_sw {s : ℕ} {g : Grid} (h : Clear s (sw g)) : Clear s g := by
  intro x y hx hy v u
  exact (h y x hy hx u v).symm
lemma clear_fit {s d : ℕ} {g : Grid} {v h : G} (fit : Fit s d 1 g v h) (ds : d=1 ∨ d=2)
    (c : ∀ x y, v (x+1) (y+1)≠1 → h (x+1) (y+1)≠1 → v (x+1) y≠1 ∧ h x (y+1)≠1) : Clear s g := by
  intro x y hx hy
  have va := fit.1 (x+1) (y+1)
  have vb := fit.1 (x+1) y
  have ha := fit.2 (x+1) (y+1)
  have hb := fit.2 x (y+1)
  simp only [ne_eq,va,vb,ha,hb,Nat.div_one,one_dvd,hx,hy,hx.le,hy.le,show x<s by omega,show y<s by omega,true_and]
  rcases ds with rfl|rfl
  · simpa using c x y
  · by_cases e : (x+1)%2=0
    · have eq : (x+1)/2=x/2+1 := by omega
      simpa [Nat.dvd_iff_mod_eq_zero,e,eq] using c (x/2) y
    · have eq : (x+1)/2=x/2 := by omega
      simp [Nat.dvd_iff_mod_eq_zero,e,eq]
lemma count_fit (n d k : ℕ) {v h : G} (ds : d=1 ∨ d=2) (sz : side n=d*k)
    (ff : Fit (side n) d 1 (orient n (grid n)) v h)
    (bdv : ∀ y,v 0 y=1) (bdh : ∀ x,h x 0=1)
    (cl : ∀ x y, v (x+1) (y+1)≠1 → h (x+1) (y+1)≠1 → v (x+1) y≠1 ∧ h x (y+1)≠1) :
    (a n : ℤ) = ∑ x ∈ Finset.range k, ∑ y ∈ Finset.range (side n), if v x y=1 ∧ h x y=1 then 1 else 0 := by
  have count (g : Grid) (f : Fit (side n) d 1 g v h) :
      (∑ x ∈ Finset.range (side n), ∑ y ∈ Finset.range (side n), if g.vertical x y=true ∧ g.horizontal x y=true then (1:ℤ) else 0) =
      ∑ x ∈ Finset.range k, ∑ y ∈ Finset.range (side n), if v x y=1 ∧ h x y=1 then 1 else 0 := by
    have eq : (Finset.range k).image (fun x => d*x) = (Finset.range (side n)).filter (fun x => d∣x) := by
      ext x
      simp only [Finset.mem_image,Finset.mem_range,Finset.mem_filter]
      rw [sz]
      constructor
      · rintro ⟨j,jk,rfl⟩; exact ⟨by rcases ds with rfl|rfl <;> omega, dvd_mul_right _ _⟩
      · rintro ⟨xs,⟨j,rfl⟩⟩; exact ⟨j,by rcases ds with rfl|rfl <;> omega,rfl⟩
    calc
      _ = ∑ x ∈ (Finset.range (side n)).filter (fun x => d∣x), ∑ y ∈ Finset.range (side n), if v (x/d) y=1 ∧ h (x/d) y=1 then (1:ℤ) else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro x hx
        have xb := Finset.mem_range.mp hx
        by_cases e : d∣x
        · simp only [e,if_true]
          apply Finset.sum_congr rfl; intro y hy
          have yb := Finset.mem_range.mp hy
          simp [f.1,f.2,xb,xb.le,yb,yb.le,e]
        · simp [e,f.1]
      _ = _ := by
        rw [←eq,Finset.sum_image]
        · simp [show 0<d by omega]
        · intro i _ j _ e
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0<d) e
  by_cases b : n%2=0
  · have f : Fit (side n) d 1 (grid n) v h := by simpa only [orient,b,if_true] using ff
    rw [corner_count n (clear_fit f ds cl) (fun y hy => (f.1 0 y).2 (by simp [hy,bdv])) (fun x hx => (f.2 x 0).2 (by simp [hx,bdh]))]
    exact count _ f
  · have f : Fit (side n) d 1 (sw (grid n)) v h := by simpa only [orient,b,if_false] using ff
    rw [corner_count n (clear_sw (clear_fit f ds cl)) (fun y hy => (f.2 y 0).2 (by simp [hy,bdh])) (fun x hx => (f.1 0 x).2 (by simp [hx,bdv])),Finset.sum_comm]
    simpa only [sw,and_comm] using count _ f

lemma mix_ext (f g : G) (h0 : ∀ x y, f y (2*x)=g y (2*x)) (h1 : ∀ x y, f y (2*x+1)=g y (2*x+1)) : f=g := by
  funext y i
  rcases Nat.mod_two_eq_zero_or_one i with h|h
  · simpa only [show 2*(i/2)=i by omega] using h0 (i/2) y
  · simpa only [show 2*(i/2)+1=i by omega] using h1 (i/2) y
@[simp] lemma addR (f g : G) : R (f+g)=R f+R g := by ext; simp [R,Finset.sum_add_distrib]
@[simp] lemma addC (f g : G) : C (f+g)=C f+C g := by ext; simp [C,Finset.sum_add_distrib]
lemma CR (f : G) : C (R f) = R (C f) := by ext x y; exact Finset.sum_comm
@[simp] lemma mix_add (u v a b : G) : mix u v + mix a b = mix (u+a) (v+b) := by apply mix_ext <;> intros <;> simp
@[simp] lemma r_mix (u v : G) : R (mix u v) = mix (C u) (C v) := by apply mix_ext <;> intros <;> simp [R,C]
lemma dup (z : Z) : z+z=0 := by rw [←two_mul]; decide +revert
lemma dupg (z : G) : z+z=0 := by funext x y; exact dup _
lemma cm_odd (u v : G) (x y : ℕ) : C (mix u v) y (2*x+1) = R (u+v) x y := by
  induction x with
  | zero => simp [C,R,Finset.sum_range_succ,mix]
  | succ x ih =>
    change (∑ j ∈ Finset.range (2*x+2+1+1), mix u v y j) = _
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    change C (mix u v) y (2*x+1) + mix u v y (2*(x+1)) + mix u v y (2*(x+1)+1) = _
    rw [ih,mix0,mix1]
    simp [R,Finset.sum_range_succ,add_assoc]
@[simp] lemma c_mix (u v : G) : C (mix u v) = mix (R (u+v)+v) (R (u+v)) := by
  apply mix_ext
  · intro x y
    have h := cm_odd u v x y
    change (∑ j ∈ Finset.range (2*x+1+1), mix u v y j) = _ at h
    rw [Finset.sum_range_succ,mix1] at h
    rw [mix0, Pi.add_apply, Pi.add_apply, ←h,add_assoc,dup,add_zero]
    rfl
  · intro x y; rw [mix1,cm_odd]
structure S where
  v : Z
  h : Z
  p : Z
  q : Z
  a : Z
  b : Z
  f : Z
  g : Z
  deriving DecidableEq

def child (d : Bool) (s : S) : S := if d then ⟨s.h,s.p,s.q,s.p+s.a,s.f,s.g,s.f,s.a⟩ else ⟨s.h,s.v,s.q+s.p,s.p+s.a+s.b,s.f+(s.p+s.a),s.g+s.q,s.f+s.a,s.a+s.b⟩
def pack (v h : G) (x y : ℕ) : S :=
  let p := C h
  let q := R (v+p)
  let a := C q
  let b := C p
  ⟨v x y,h x y,p x y,q x y,a x y,b x y,R b x y,R p x y⟩
lemma pack_step (v h : G) (x y : ℕ) (d : Bool) : pack (mix h h) (mix v (C h)) y (2*x+d.toNat) = child d (pack v h x y) := by
  let p := C h
  let q := R (v+p)
  let a := C q
  let b := C p
  let f := R b
  let g := R p
  have hp : C (mix v p) = mix (q+p) q := c_mix ..
  have hq : R (mix h h + mix (q+p) q) = mix (p+a+b) (p+a) := by rw [mix_add,r_mix,addC,addC,addC,add_assoc]
  have ha : C (mix (p+a+b) (p+a)) = mix (f+(p+a)) f := by rw [c_mix,show p+a+b+(p+a)=b by rw [add_right_comm,dupg,zero_add]]
  have hb : C (mix (q+p) q) = mix (g+q) g := by rw [c_mix,add_right_comm q p q,dupg,zero_add]
  have hf : R (mix (g+q) g) = mix (f+a) f := by rw [r_mix,addC,show C g=f from CR p]
  have hg : R (mix (q+p) q) = mix (a+b) a := by rw [r_mix,addC]
  change pack (mix h h) (mix v p) y _ = _
  unfold pack
  dsimp only
  simp only [hq,hp,ha,hb,hf,hg]
  cases d <;> simp [child,p,q,a,b,f,g]
def base : S := ⟨1,1,1,0,0,1,1,1⟩
def cost (s : S) : ℤ := if s.v=1 ∧ s.h=1 then 1 else 0
def decode (i : Fin 256) : S := let z := fun n => ((i.val.testBit n).toNat : Z); ⟨z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 7⟩
def encode (s : S) : Fin 256 := ⟨(s.v.val+2*s.h.val+4*s.p.val+8*s.q.val+16*s.a.val+32*s.b.val+64*s.f.val+128*s.g.val)%256,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 4000000 in
lemma inv (s : S) : decode (encode s) = s := by rcases s with ⟨v,h,p,q,a,b,f,g⟩; fin_cases v <;> fin_cases h <;> fin_cases p <;> fin_cases q <;> fin_cases a <;> fin_cases b <;> fin_cases f <;> fin_cases g <;> rfl

def t0 : Vector (Fin 256) 256 := Vector.ofFn (fun i => encode (child false (decode i)))
def t1 : Vector (Fin 256) 256 := Vector.ofFn (fun i => encode (child true (decode i)))
def next (v : Vector ℤ 256) : Vector ℤ 256 := Vector.ofFn (fun i => v.get (t0.get i) + v.get (t1.get i))
def table : ℕ → Vector ℤ 256
  | 0 => Vector.ofFn (fun i => cost (decode i))
  | n+1 => next (table n)
def score (n : ℕ) (s : S) := (table n).get (encode s)
lemma score_zero (s : S) : score 0 s = cost s := by simp [score,table,inv,Vector.get_eq_getElem]
lemma score_succ (n : ℕ) (s : S) : score (n+1) s = score n (child false s) + score n (child true s) := by simp [score,table,next,t0,t1,inv,Vector.get_eq_getElem]
lemma split_sum (k : ℕ) (f : ℕ → ℤ) : ∑ j ∈ Finset.range (2*k), f j = ∑ i ∈ Finset.range k,(f (2*i)+f (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2*(k+1) = (2*k+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ,add_assoc]
def total (n k : ℕ) := ∑ x ∈ Finset.range (w n), ∑ y ∈ Finset.range (side n), score k (pack (V n) (H n) x y)
lemma total_eq (n k : ℕ) : total n k = score (n+k) base := by
  induction n generalizing k with
  | zero =>
    have hb : pack (V 0) (H 0) 0 0=base := by decide
    simp only [total,show w 0=1 by rfl,show side 0=1 by rfl,Finset.range_one,Finset.sum_singleton,hb,Nat.zero_add]
  | succ n ih =>
    have ez (x y) : pack (V (n+1)) (H (n+1)) y (2*x) = child false (pack (V n) (H n) x y) := pack_step (V n) (H n) x y false
    have eo (x y) : pack (V (n+1)) (H (n+1)) y (2*x+1) = child true (pack (V n) (H n) x y) := pack_step (V n) (H n) x y true
    calc
      _ = total n (k+1) := by
        unfold total
        rw [(dims n).1,(dims n).2]
        simp_rw [split_sum (w n),ez,eo]
        rw [Finset.sum_comm]; simp only [score_succ]
      _ = _ := by rw [ih]; congr 1 <;> omega
lemma enumerates (n : ℕ) : (a n : ℤ) = score n base := by
  have h := count_fit n _ _ (df_cases n) (side_size n) (fit_grid n) (fun y => ((frame n).1 y).1) (fun x => ((frame n).2 x).1) (clear_field n)
  have eq := total_eq n 0
  rw [Nat.add_zero] at eq
  rw [←eq]
  simpa only [total,score_zero,cost,pack] using h

def residual (f : ℕ → ℤ) (n : ℕ) := let t := fun k => f (n+k); t 13-2*t 12-2*t 11+6*t 10-7*t 9+4*t 8+12*t 7-20*t 6+12*t 5-12*t 3+16*t 2-8*t 1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma test : ∀ i : Fin 256, residual (fun n => (table n).get i) 0 = 0 := by decide +kernel
lemma errs (n : ℕ) (s : S) : residual (fun k => score k s) n = 0 := by
  induction n generalizing s with
  | zero => exact test (encode s)
  | succ n ih =>
    have h0 := ih (child false s)
    have h1 := ih (child true s)
    have sh (k : ℕ) : score (n+1+k) s = score (n+k) (child false s)+score (n+k) (child true s) := by rw [Nat.succ_add,score_succ (n+k)]
    simp only [residual,sh] at h0 h1 ⊢
    linarith
lemma recurrence (n : ℕ) (hn : 12<n) : recurrenceAt n := by
  unfold recurrenceAt
  simp only [enumerates]
  obtain ⟨k,rfl⟩ : ∃ k,n=k+13 := ⟨n-13,by omega⟩
  have h := errs k base
  simp only [residual] at h
  norm_num [Nat.add_sub_assoc] <;> linarith
end PW

namespace WA
open PowerSeries
def den (j : Fin 13) : ℤ := ![-8,16,-12,0,12,-20,12,4,-7,6,-2,-2,1] j
def num (j : Fin 13) : ℤ := ![1,0,-3,1,-2,-5,8,-1,-4,8,-4,0,4] j
def low (f : ℕ → ℤ) (n : Fin 13) := ∑ j : Fin 13, if 12-j.val ≤ n.val then den j*f (n.val-(12-j.val)) else 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma initial : ∀ n,low (fun k => PW.score k PW.base) n=num n := by decide +kernel
lemma series (f : ℕ → ℤ) (res : ∀ k,PW.residual f k=0) (small : ∀ n,low f n=num n) :
    (let x : PowerSeries ℤ := X; ((1-x)*(1+x^2)*(1-2*x^2)*(1-x-2*x^2+2*x^3-4*x^4+4*x^6-4*x^7))*mk f=1-3*x^2+x^3-2*x^4-5*x^5+8*x^6-x^7-4*x^8+8*x^9-4*x^10+4*x^12) := by
  dsimp only
  have d : (1-X)*(1+X^2)*(1-2*X^2)*(1-X-2*X^2+2*X^3-4*X^4+4*X^6-4*X^7) = ∑ j : Fin 13, C (R:=ℤ) (den j) * X^(12-j.val) := by
    norm_num [den,Fin.sum_univ_succ] <;> ring
  have u : 1-3*X^2+X^3-2*X^4-5*X^5+8*X^6-X^7-4*X^8+8*X^9-4*X^10+4*X^12 = ∑ j : Fin 13,C (R:=ℤ) (num j)*X^j.val := by
    norm_num [num,Fin.sum_univ_succ] <;> ring
  rw [d,u,Finset.sum_mul]
  ext n
  simp only [map_sum,mul_assoc,coeff_C_mul,coeff_X_pow_mul',coeff_mk,coeff_X_pow,mul_ite,mul_zero,mul_one]
  by_cases h : n<13
  · let i : Fin 13 := ⟨n,h⟩
    convert small i using 1
    · apply Finset.sum_congr rfl; intro j _; simp [i]
    · simp [← Fin.ext_iff,← show i.val=n by rfl]
  · obtain ⟨k,rfl⟩ : ∃ k,n=k+13 := ⟨n-13,by omega⟩
    have r := res k
    simp only [PW.residual] at r
    have yes (j : Fin 13) : 12-j.val ≤ k+13 := by omega
    have no (j : Fin 13) : ¬ k+13=j.val := by omega
    simp [yes,no,den,Fin.sum_univ_succ] <;> omega
end WA

theorem OMA.solution : type_of% @OMA.S_oeis_a328078.main := by
  refine ⟨PW.left_half,?_,PW.recurrence⟩
  rw [show (fun n => (a n : ℤ)) = fun n => PW.score n PW.base from funext PW.enumerates]
  exact WA.series _ (fun k => PW.errs k PW.base) WA.initial