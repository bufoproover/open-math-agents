import OMAStatements.S_mo_321836
open OMA.S_mo_321836 LaurentPolynomial
namespace BTest

abbrev sig (i : ℕ) : Braid := PresentedGroup.mk braidRelations (FreeGroup.of i)
@[local simp] lemma bw_nil : braidOfWord [] = 1 := rfl
@[local simp] lemma bw_pos (i : ℕ) : braidOfWord [(i,true)] = sig i := rfl
@[local simp] lemma bw_neg (i : ℕ) : braidOfWord [(i,false)] = (sig i)⁻¹ := rfl
@[local simp] lemma bw_app (u v : BraidWord) : braidOfWord (u ++ v) = braidOfWord u * braidOfWord v := rfl

def sw (w : BraidWord) : BraidWord := w.map fun e => (e.1+1,e.2)
def iw (w : BraidWord) : BraidWord := FreeGroup.invRev w
@[local simp] lemma bw_inv (w : BraidWord) : braidOfWord (iw w) = (braidOfWord w)⁻¹ := by
  change PresentedGroup.mk braidRelations (FreeGroup.mk (iw w)) = (PresentedGroup.mk braidRelations (FreeGroup.mk w))⁻¹
  rw [← map_inv]
  rfl

noncomputable def S : Braid →* Braid := PresentedGroup.map (FreeGroup.map (·+1)) (by
  intro r hr
  rcases hr with ⟨i,rfl⟩ | ⟨i,j,h,rfl⟩
  · exact Or.inl ⟨i+1, by simp⟩
  · exact Or.inr ⟨i+1,j+1, by omega, by simp⟩)

@[local simp] lemma S_word (w : BraidWord) : S (braidOfWord w) = braidOfWord (sw w) := rfl
lemma rep_right (b : Braid) : braidOfWord (representative b) = b :=
  Function.rightInverse_invFun (fun b => by
    obtain ⟨u,rfl⟩ := PresentedGroup.mk_surjective braidRelations b
    obtain ⟨l⟩ := u
    exact ⟨l,rfl⟩) b
lemma eq_shift (b : Braid) : braidShift b = S b := by
  conv => rhs; rw [← rep_right b, S_word]
  rfl
@[local simp] lemma S_sig (i : ℕ) : S (sig i) = sig (i+1) := rfl
lemma braid_rel (i : ℕ) : sig i * sig (i+1) * sig i = sig (i+1) * sig i * sig (i+1) := by
  simpa only [map_mul] using PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := braidRelations) (Or.inl ⟨i,rfl⟩)
lemma far_rel (j : ℕ) (h : 1 < j) : Commute (sig 0) (sig j) := by
  show sig 0 * sig j = sig j * sig 0
  simpa only [map_mul] using PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := braidRelations) (Or.inr ⟨0,j,h,rfl⟩)
lemma far (b : Braid) : Commute (sig 0) (S (S b)) := by
  rcases (show ∃ w, braidOfWord w = b from ⟨_,rep_right b⟩) with ⟨w,rfl⟩
  induction w with
  | nil => simp
  | cons e w ih =>
    rcases e with ⟨i,d⟩
    change Commute (sig 0) (S (S (braidOfWord ([(i,d)] ++ w))))
    simp only [bw_app,map_mul]
    refine Commute.mul_right ?_ ih
    cases d
    · simp only [bw_neg,map_inv,S_sig]
      exact (far_rel _ (by omega)).inv_right
    · simp only [bw_pos,S_sig]
      exact far_rel _ (by omega)

lemma sc (a b : Braid) : shiftedConjugacy a b = a * S b * sig 0 * (S a)⁻¹ := by
  simp only [shiftedConjugacy,eq_shift]
  rfl

lemma img {G : Type} [Group G] (F : Braid →* G) (b y : Braid) :
    F (shiftedConjugacy b y) = F (shiftedConjugacy (shiftedConjugacy b b) y) ↔
    Commute (F (S (b⁻¹ * y * S b * (sig 0)⁻¹))) (F (sig 0)) := by
  let P := F b
  let H := F (S b)
  let J := F (S (S b))
  let g := F (sig 0)
  let h := F (sig 1)
  let Y := F (S y)
  let Z := H⁻¹ * Y * J * h⁻¹
  have hc : Commute J⁻¹ g := ((far b).map F).symm.inv_left
  have hbr : g*h*g = h*g*h := by simpa only [map_mul] using congrArg F (braid_rel 0)
  have hb' : h*g*h⁻¹ = g⁻¹*h*g := by
    calc
      h*g*h⁻¹ = g⁻¹*(g*h*g)*h⁻¹ := by group
      _ = _ := by rw [hbr]; group
  simp only [sc,map_mul,map_inv,S_sig]
  change P*Y*g*H⁻¹ = P*H*g*H⁻¹*Y*g*(H*J*h*J⁻¹)⁻¹ ↔ Commute Z g
  have hy : Y = H * Z * h * J⁻¹ := by dsimp only [Z]; group
  calc
    _ ↔ P*H*Z*(h*g*J⁻¹*H⁻¹) = P*H*(g*Z*g⁻¹)*(h*g*J⁻¹*H⁻¹) := by
      have e1 : P*Y*g*H⁻¹ = P*H*Z*(h*g*J⁻¹*H⁻¹) := by
        rw [hy]
        calc
          _ = P*H*Z*h*(J⁻¹*g)*H⁻¹ := by group
          _ = _ := by rw [hc.eq]; group
      have e2 : P*H*g*H⁻¹*Y*g*(H*J*h*J⁻¹)⁻¹ = P*H*(g*Z*g⁻¹)*(h*g*J⁻¹*H⁻¹) := by
        rw [hy]
        calc
          _ = P*H*g*Z*h*(J⁻¹*g)*J*h⁻¹*J⁻¹*H⁻¹ := by group
          _ = P*H*g*Z*(h*g*h⁻¹)*J⁻¹*H⁻¹ := by rw [hc.eq]; group
          _ = _ := by rw [hb']; group
      rw [e1,e2]
    _ ↔ Z = g*Z*g⁻¹ := by simp
    _ ↔ Commute Z g := by
      change _ ↔ Z*g = g*Z
      constructor <;> intro e
      · conv => lhs; rw [e]
        group
      · rw [← e]
        group

def st {A : Type} (p n : A → A → A) (i : ℕ) (b : Bool) (v : ℕ → A) (k : ℕ) : A :=
  if b then (if k = i then p (v i) (v (i+1)) else if k = i+1 then v i else v k)
  else (if k = i then v (i+1) else if k = i+1 then n (v (i+1)) (v i) else v k)

def perm {A : Type} (p n : A → A → A) (pn : ∀ a b, p a (n a b) = b)
    (np : ∀ a b, n a (p a b) = b) (i : ℕ) : Equiv.Perm (ℕ → A) where
  toFun := st p n i true
  invFun := st p n i false
  left_inv := by
    intro v; funext k
    by_cases h : k=i <;> by_cases h' : k=i+1 <;> simp_all [st]
  right_inv := by
    intro v; funext k
    by_cases h : k=i <;> by_cases h' : k=i+1 <;> simp_all [st]

def ar {A : Type} (p n : A → A → A) (pn : ∀ a b, p a (n a b) = b)
    (np : ∀ a b, n a (p a b) = b)
    (ld : ∀ a b c, p a (p b c) = p (p a b) (p a c)) : Braid →* (Equiv.Perm (ℕ → A))ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => MulOpposite.op (perm p n pn np i)) (by
    intro r hr
    rcases hr with ⟨i,rfl⟩ | ⟨i,j,h,rfl⟩ <;>
      simp only [map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one] <;>
      apply MulOpposite.unop_injective <;> apply Equiv.ext <;> intro v <;> funext k
    · change st p n i true (st p n (i+1) true (st p n i true v)) k =
        st p n (i+1) true (st p n i true (st p n (i+1) true v)) k
      have h02 : i ≠ i+1+1 := by omega
      by_cases h0 : k=i <;> by_cases h1 : k=i+1 <;> by_cases h2 : k=i+1+1 <;>
        (try omega) <;> simp [st,h0,h1,h2,h02,Ne.symm h02]
      exact (ld _ _ _).symm
    · change st p n j true (st p n i true v) k = st p n i true (st p n j true v) k
      have h0j : i ≠ j := by omega
      have h1j : i+1 ≠ j := by omega
      have h0j' : i ≠ j+1 := by omega
      by_cases h0 : k=i <;> by_cases h1 : k=i+1 <;> by_cases h2 : k=j <;>
        by_cases h3 : k=j+1 <;> (try omega) <;>
        simp [st,h0,h1,h2,h3,h0j,h1j,h0j',Ne.symm h0j,Ne.symm h1j,Ne.symm h0j'])

def wa {A : Type} (p n : A → A → A) (w : BraidWord) (v : ℕ → A) : ℕ → A :=
  w.foldl (fun u e => st p n e.1 e.2 u) v
@[local simp] lemma wa_app {A : Type} (p n : A → A → A) (u w : BraidWord) (v : ℕ → A) :
    wa p n (u ++ w) v = wa p n w (wa p n u v) := List.foldl_append
@[local simp] lemma wa_single {A : Type} (p n : A → A → A) (i : ℕ) (b : Bool) (v : ℕ → A) :
    wa p n [(i,b)] v = st p n i b v := rfl

lemma ar_wa {A : Type} (p n : A → A → A) (pn np ld) (w : BraidWord) (v : ℕ → A) :
    (ar p n pn np ld (braidOfWord w)).unop v = wa p n w v := by
  induction w generalizing v with
  | nil => change (ar p n pn np ld 1).unop v = v; rw [map_one]; rfl
  | cons e w ih =>
    rcases e with ⟨i,d⟩
    change (ar p n pn np ld (braidOfWord ([(i,d)] ++ w))).unop v = _
    rw [bw_app,map_mul]
    change (ar p n pn np ld (braidOfWord w)).unop ((ar p n pn np ld (braidOfWord [(i,d)])).unop v) = _
    rw [ih]
    have he : ar p n pn np ld (sig i) = MulOpposite.op (perm p n pn np i) := PresentedGroup.toGroup.of _
    cases d
    · rw [bw_neg,map_inv,he]
      rfl
    · rw [bw_pos,he]
      rfl

lemma comm_ar {A : Type} (p n : A → A → A) (pn np ld) (w : BraidWord) :
    Commute (ar p n pn np ld (S (braidOfWord w))) (ar p n pn np ld (sig 0)) ↔
    ∀ v, wa p n (sw w) (st p n 0 true v) = st p n 0 true (wa p n (sw w) v) := by
  unfold Commute SemiconjBy
  rw [S_word,←bw_pos,←map_mul,←map_mul,←bw_app,←bw_app]
  constructor
  · intro h v
    have he := congrArg (fun a : (Equiv.Perm (ℕ → A))ᵐᵒᵖ => a.unop v) h.symm
    simpa only [ar_wa,wa_app,wa_single] using he
  · intro h
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro v
    simpa only [ar_wa,wa_app,wa_single] using (h v).symm

def join {A : Type} (a : A) (v : ℕ → A) : ℕ → A
  | 0 => a
  | k+1 => v k
lemma reconstruct {A : Type} (v : ℕ → A) : join (v 0) (fun k => v (k+1)) = v := by
  funext k; cases k <;> rfl
lemma step_join {A : Type} (p n : A → A → A) (i : ℕ) (d : Bool) (a : A) (v : ℕ → A) :
    st p n (i+1) d (join a v) = join a (st p n i d v) := by
  funext k
  cases k with
  | zero => cases d <;> simp [st,join]
  | succ k => cases d <;> simp [st,join]
lemma wa_join {A : Type} (p n : A → A → A) (w : BraidWord) (a : A) (v : ℕ → A) :
    wa p n (sw w) (join a v) = join a (wa p n w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons e w ih =>
    change wa p n (sw w) (st p n (e.1+1) e.2 (join a v)) = _
    rw [step_join,ih]
    rfl
lemma fst_step {A : Type} (p n : A → A → A) (a b : A) (v : ℕ → A) :
    st p n 0 true (join a (join b v)) = join (p a b) (join a v) := by
  funext k
  rcases k with _ | (_ | k) <;> simp [st,join]
def Block {A : Type} (f : (ℕ → A) → ℕ → A) : Prop :=
  ∃ g : (ℕ → A) → ℕ → A, ∀ a v, f (join a v) = join a (g v)
lemma block_shift {A : Type} (p n : A → A → A) (w : BraidWord) : Block (wa p n (sw w)) := ⟨_,wa_join p n w⟩
lemma block_comp {A : Type} {f g : (ℕ → A) → ℕ → A} (hf : Block f) (hg : Block g) :
    Block (fun v => g (f v)) := by
  rcases hf with ⟨F,hF⟩; rcases hg with ⟨G,hG⟩
  exact ⟨fun v => G (F v), fun a v => by dsimp only; rw [hF,hG]⟩
lemma block_comm {A : Type} (p n : A → A → A) (w : BraidWord) (hb : Block (wa p n w)) (v : ℕ → A) :
    wa p n (sw w) (st p n 0 true v) = st p n 0 true (wa p n (sw w) v) := by
  rcases hb with ⟨g,hg⟩
  have hp (a b : A) (u : ℕ → A) :
      wa p n (sw w) (st p n 0 true (join a (join b u))) = st p n 0 true (wa p n (sw w) (join a (join b u))) := by
    simp only [fst_step,wa_join,hg]
  have h : v = join (v 0) (join (v 1) (fun k => v (k+2))) := by
    funext k
    rcases k with _ | (_ | k) <;> rfl
  rw [h]
  exact hp _ _ _
lemma comm_block_zero {A : Type} (p n : A → A → A) (w : BraidWord)
    (h : ∀ v, wa p n (sw w) (st p n 0 true v) = st p n 0 true (wa p n (sw w) v)) (v : ℕ → A) :
    wa p n w v 0 = v 0 := by
  specialize h (join (v 0) (join (v 0) (fun k => v (k+1))))
  rw [fst_step,wa_join,wa_join,reconstruct] at h
  have he := congrFun h 1
  simpa [join,st] using he

abbrev R := BurauRing
noncomputable def bop (j : ℤ) (a b : R) : R := (1 - T j) * a + T j * b
lemma invt : (T 1 : R) * T (-1) = 1 := by rw [← T_add]; norm_num
lemma bpn (a b : R) : bop 1 a (bop (-1) a b) = b := by
  unfold bop
  linear_combination (b-a) * invt
lemma bnp (a b : R) : bop (-1) a (bop 1 a b) = b := by
  unfold bop
  linear_combination (b-a) * invt
lemma bld (a b c : R) : bop 1 a (bop 1 b c) = bop 1 (bop 1 a b) (bop 1 a c) := by
  unfold bop
  ring
noncomputable abbrev bst := st (bop 1) (bop (-1))
noncomputable abbrev ba := wa (bop 1) (bop (-1))
noncomputable abbrev bar := ar (bop 1) (bop (-1)) bpn bnp bld
lemma burau_ar (b : Braid) (v : BurauSequences) : burau b v = (bar b).unop v := by
  conv => rhs; rw [←rep_right b,ar_wa]
  rfl
lemma ba_inv (w : BraidWord) (v : BurauSequences) : ba w (ba (iw w) v) = v := by
  have h := ar_wa (bop 1) (bop (-1)) bpn bnp bld (iw w ++ w) v
  rw [wa_app,bw_app,bw_inv,inv_mul_cancel,map_one] at h
  exact h.symm
lemma ba_lin (w : BraidWord) (v u : ℕ → R) (c : R) :
    ba w (fun k => v k + c * u k) = fun k => ba w v k + c * ba w u k := by
  induction w generalizing v u with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨i,b⟩ := e
    change ba w (bst i b (fun k => v k + c*u k)) = fun k => ba w (bst i b v) k + c * ba w (bst i b u) k
    have he : bst i b (fun k => v k + c*u k) = fun k => bst i b v k + c * bst i b u k := by
      funext k
      cases b <;> by_cases h0 : k=i <;> by_cases h1 : k=i+1 <;>
        simp [st,bop,h0,h1] <;> ring
    rw [he,ih]

noncomputable def e0 : ℕ → R := join 1 (fun _ => 0)
lemma block_ba (w : BraidWord) (h0 : ∀ v, ba w v 0 = v 0) (he : ba w e0 = e0) : Block (ba w) := by
  refine ⟨fun v k => ba w (join 0 v) (k+1), ?_⟩
  intro a v
  have hp : join a v = fun k => join (0 : R) v k + a * e0 k := by
    funext k; cases k <;> simp [join,e0]
  funext k
  cases k with
  | zero => rw [h0]; rfl
  | succ k =>
    conv => lhs; rw [hp,ba_lin,he]
    simp [e0,join]

noncomputable def dot (N : ℕ) (v u : ℕ → R) : R :=
  ∑ k ∈ Finset.range N, (T (k:ℤ) : R) * v k * u k

lemma dot_step (N i : ℕ) (b : Bool) (h : i+1 < N) (v u : ℕ → R) :
    dot N (bst i b v) u = dot N v (bst i b u) := by
  have h₁ : i+1 ∈ Finset.range N := Finset.mem_range.mpr h
  have h₀ : i ∈ (Finset.range N).erase (i+1) := by simp [Finset.mem_range, show i<N by omega]
  have splitSum (f : ℕ → R) : (∑ k ∈ Finset.range N, f k) =
      (∑ k ∈ ((Finset.range N).erase (i+1)).erase i, f k) + f i + f (i+1) := by
    rw [Finset.sum_erase_add _ _ h₀, Finset.sum_erase_add _ _ h₁]
  have hEq : (∑ k ∈ ((Finset.range N).erase (i+1)).erase i,
      (T (k:ℤ) : R) * bst i b v k * u k) =
      (∑ k ∈ ((Finset.range N).erase (i+1)).erase i,
      (T (k:ℤ) : R) * v k * bst i b u k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase] at hk
    cases b <;> simp [st,hk.1,hk.2.1]
  have hw : (T ((i+1 : ℕ) : ℤ) : R) = T (i:ℤ) * T 1 := by
    rw [Nat.cast_add,Nat.cast_one,T_add]
  unfold dot
  conv => lhs; rw [splitSum]
  conv => rhs; rw [splitSum]
  rw [hEq,hw]
  cases b <;> simp only [st,Bool.false_eq_true,if_false,if_true,
    Nat.ne_of_lt (Nat.lt_succ_self i),Nat.ne_of_gt (Nat.lt_succ_self i),bop]
  · linear_combination T (i:ℤ) * (v i * u (i+1) - v (i+1) * u i) * invt
  · ring

lemma dot_wa (N : ℕ) (w : BraidWord) (h : w.all (fun e => e.1+1<N)) (v u : ℕ → R) :
    dot N (ba w v) u = dot N v (ba w.reverse u) := by
  induction w generalizing v u with
  | nil => rfl
  | cons e w ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    change dot N (ba w (bst e.1 e.2 v)) u = _
    rw [ih h.2, dot_step N e.1 e.2 h.1]
    simp [wa,List.reverse_cons]
lemma dot_e0 (N : ℕ) (h : 0<N) (v : ℕ → R) : dot N v e0 = v 0 := by
  unfold dot
  rw [Finset.sum_eq_single 0]
  · simp [e0,join]
  · intro k hk hne
    cases k <;> simp_all [e0,join]
  · intro bad
    exact (bad (Finset.mem_range.mpr h)).elim

abbrev P := List (ℤ × ℤ)
def ins (k c : ℤ) : P → P
  | [] => if c = 0 then [] else [(k,c)]
  | (l,d)::xs => if k = l then (if c+d = 0 then xs else (l,c+d)::xs)
    else if k < l then (if c = 0 then (l,d)::xs else (k,c)::(l,d)::xs)
    else (l,d)::ins k c xs

def lin (j : ℤ) (a b : P) : P :=
  let r := a.foldl (fun r (k,c) => ins (k+j) (-c) r) a
  b.foldl (fun r (k,c) => ins (k+j) c r) r

noncomputable def den (l : P) : R := (l.map fun (k,c) => (c : R) * T k).sum
lemma den_ins (k c : ℤ) (l : P) : den (ins k c l) = (c : R) * T k + den l := by
  induction l with
  | nil => by_cases hc : c=0 <;> simp [ins,den,hc]
  | cons e l ih =>
    rcases e with ⟨m,d⟩
    by_cases hk : k=m
    · subst m
      by_cases hc : c+d=0
      · have h : (c : R) + (d : R) = 0 := by rw [← Int.cast_add,hc,Int.cast_zero]
        simp [ins, den, hc]
        linear_combination -T k * h
      · simp [ins,hc,den,Int.cast_add]
        ring
    · by_cases hlt : k < m
      · by_cases hc : c=0 <;> simp [ins,hk,hlt,den,hc]
      · simp only [ins,hk,if_false,hlt]
        change (d:R)*T m+den (ins k c l) = _
        rw [ih]
        change _ = (c:R)*T k+((d:R)*T m+den l)
        ring

lemma den_fold (a r : P) (j : ℤ) (s : ℤ) :
    den (a.foldl (fun r (k,c) => ins (k+j) (s*c) r) r) = den r + (s : R) * T j * den a := by
  induction a generalizing r with
  | nil => simp [den]
  | cons e a ih =>
    rcases e with ⟨k,c⟩
    simp only [List.foldl_cons,ih,den_ins,Int.cast_mul,T_add]
    simp only [den,List.map_cons,List.sum_cons]
    ring

lemma den_lin (j : ℤ) (a b : P) : den (lin j a b) = bop j (den a) (den b) := by
  unfold lin bop
  have h1 := den_fold b (a.foldl (fun r (k,c) => ins (k+j) (-c) r) a) j 1
  have h2 := den_fold a a j (-1)
  simp only [one_mul,neg_one_mul,Int.cast_one,Int.cast_neg] at h1 h2
  rw [h1,h2]
  ring

def ls {A : Type} (p n : A → A → A) (d : A) (xs : List A) (e : ℕ × Bool) : List A :=
  let i := e.1
  let a := xs.getD i d
  let b := xs.getD (i+1) d
  if e.2 then (xs.set i (p a b)).set (i+1) a
  else (xs.set i b).set (i+1) (n b a)
lemma set_getD {A : Type} (l : List A) (i k : ℕ) (a d : A) (hi : i<l.length) :
    (l.set i a).getD k d = if k=i then a else l.getD k d := by
  rw [List.getD, List.getElem?_set]
  split
  · simp [*]
  · rename_i h
    simp [Ne.symm h,List.getD]
lemma ls_len {A : Type} (p n : A → A → A) (d : A) (l : List A) (e : ℕ × Bool) :
    (ls p n d l e).length = l.length := by
  rcases e with ⟨i,b⟩
  cases b <;> simp [ls]
lemma ls_st {A B : Type} (p n : A → A → A) (q m : B → B → B) (d : A) (f : A → B)
    (hp : ∀ a b, f (p a b) = q (f a) (f b)) (hn : ∀ a b, f (n a b) = m (f a) (f b))
    (l : List A) (e : ℕ × Bool) (hi : e.1+1<l.length) :
    (fun k => f ((ls p n d l e).getD k d)) = st q m e.1 e.2 (fun k => f (l.getD k d)) := by
  rcases e with ⟨i,b⟩
  change i+1 < l.length at hi
  have hi' : i<l.length := by omega
  funext k
  cases b <;> by_cases h0 : k=i <;> by_cases h1 : k=i+1 <;>
    simp (disch := solve | exact hi' | simpa only [List.length_set] using hi) only
      [ls,st,Bool.false_eq_true,if_false,if_true,h0,h1,set_getD,hp,hn,
        Nat.ne_of_lt (Nat.lt_succ_self i),Nat.ne_of_gt (Nat.lt_succ_self i)]
lemma ls_wa {A B : Type} (p n : A → A → A) (q m : B → B → B) (d : A) (f : A → B)
    (hp : ∀ a b, f (p a b) = q (f a) (f b)) (hn : ∀ a b, f (n a b) = m (f a) (f b))
    (l : List A) (w : BraidWord) (hi : w.all (fun e => e.1+1 < l.length)) :
    (fun k => f ((w.foldl (ls p n d) l).getD k d)) = wa q m w (fun k => f (l.getD k d)) := by
  induction w generalizing l with
  | nil => rfl
  | cons e w ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hi
    change (fun k => f ((w.foldl (ls p n d) (ls p n d l e)).getD k d)) =
      wa q m w (st q m e.1 e.2 (fun k => f (l.getD k d)))
    rw [ih _ (by simpa only [ls_len] using hi.2), ls_st p n q m d f hp hn l e hi.1]

def ow (u v : BraidWord) : BraidWord := u ++ sw v ++ [(0,true)] ++ sw (iw u)
lemma ow_eq (u v : BraidWord) : braidOfWord (ow u v) = shiftedConjugacy (braidOfWord u) (braidOfWord v) := by
  simp only [ow,bw_app,bw_pos,← S_word,bw_inv,sc,map_inv]
def rp : ℕ → BraidWord
  | 0 => []
  | n+1 => ow [] (rp n)

def sample (n m : ℕ) : BraidWord :=
  let a := ow (rp n) (rp 2)
  let b := ow a []
  let c := ow (rp m) []
  let d := ow (ow (ow c (rp m)) c) (ow c (rp m))
  let e := ow a b
  ow (ow e (ow e a)) (ow a (ow (ow b (ow b d)) b))
def sa := sample 4 2
def sb := sample 3 1
def qw := iw sb ++ sa
def qv := iw sa ++ sb
def zz := qw ++ [(0,true)] ++ sw qv ++ [(0,false)]
lemma gen_nil : braidOfWord [] ∈ generatedBy 1 := by
  rw [bw_nil]
  exact @Subsemigroup.subset_closure Braid ⟨shiftedConjugacy⟩ _ _ (Set.mem_singleton 1)
lemma gen_op {a b : Braid} (ha : a ∈ generatedBy 1) (hb : b ∈ generatedBy 1) :
    shiftedConjugacy a b ∈ generatedBy 1 := by
  exact @Subsemigroup.mul_mem Braid ⟨shiftedConjugacy⟩ _ a b ha hb
lemma gen_ow {u v : BraidWord} (hu : braidOfWord u ∈ generatedBy 1) (hv : braidOfWord v ∈ generatedBy 1) :
    braidOfWord (ow u v) ∈ generatedBy 1 := by rw [ow_eq]; exact gen_op hu hv
lemma gen_rp (n : ℕ) : braidOfWord (rp n) ∈ generatedBy 1 := by
  induction n with
  | zero => exact gen_nil
  | succ n ih => exact gen_ow gen_nil ih
lemma gen_sample (n m : ℕ) : braidOfWord (sample n m) ∈ generatedBy 1 := by
  unfold sample
  dsimp only
  repeat' (first | apply gen_ow | apply gen_rp | exact gen_nil)
lemma zz_group : braidOfWord zz = (braidOfWord sb)⁻¹ * braidOfWord (ow sa []) * S (braidOfWord sb) * (sig 0)⁻¹ := by
  simp only [zz,qw,qv,ow,bw_app,bw_inv,bw_pos,bw_neg,←S_word,bw_nil,map_one,map_mul,map_inv]
  group

def input : List P := [(0,1)] :: List.replicate 19 []
def ev (l : List P) (w : BraidWord) : List P := w.foldl (ls (lin 1) (lin (-1)) []) l
lemma input_spec : (fun k => den (input.getD k [])) = e0 := by
  have hh (n k : ℕ) : (List.replicate n ([] : P)).getD k [] = [] := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k
  funext k
  cases k with
  | zero => simp [input,den,e0,join]
  | succ k =>
    change den ((List.replicate 19 ([] : P)).getD k []) = 0
    rw [hh]
    rfl

def chunks (k : ℕ) (w : BraidWord) : List BraidWord := match k with
  | 0 => [w]
  | k+1 => w.take 40 :: chunks k (w.drop 40)
lemma of_chunks {A : Type} (f : A → ℕ × Bool → A) (k : ℕ) (w : BraidWord) (l : A) :
    w.foldl f l = (chunks k w).foldl (fun l w => w.foldl f l) l := by
  induction k generalizing w l with
  | zero => rfl
  | succ k ih =>
    change w.foldl f l = (chunks k (w.drop 40)).foldl (fun l w => w.foldl f l) ((w.take 40).foldl f l)
    rw [← ih]
    simp only [← List.foldl_append, List.take_append_drop]
lemma ev_chunks (k : ℕ) (w : BraidWord) : ev input w = (chunks k w).foldl ev input := of_chunks _ _ _ _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma ev_inv_eq : ev input (iw sa) = ev input (iw sb) := by
  rw [ev_chunks 40 (iw sa), ev_chunks 40 (iw sb)]
  conv => lhs; arg 3; cbv
  conv => rhs; arg 3; cbv
  unfold input
  simp only [List.foldl_cons,List.foldl_nil]
  repeat' (conv in (ev (_ :: _) _) => cbv)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma ev_rev_eq : ev input sa.reverse = ev input sb.reverse := by
  rw [ev_chunks 40 sa.reverse, ev_chunks 40 sb.reverse]
  conv => lhs; arg 3; cbv
  conv => rhs; arg 3; cbv
  unfold input
  simp only [List.foldl_cons,List.foldl_nil]
  repeat' (conv in (ev (_ :: _) _) => cbv)

lemma ev_spec (w : BraidWord) (hw : w.all (fun e => e.1+1 < 20)) :
    (fun k => den ((ev input w).getD k [])) = ba w e0 := by
  have h := ls_wa (lin 1) (lin (-1)) (bop 1) (bop (-1)) [] den (den_lin 1) (den_lin (-1)) input w hw
  rwa [input_spec] at h
set_option maxRecDepth 10000 in
lemma regs : (sa.all (fun e => e.1+1 < 20)) ∧ (sb.all (fun e => e.1+1 < 20)) ∧
    ((iw sa).all (fun e => e.1+1 < 20)) ∧ ((iw sb).all (fun e => e.1+1 < 20)) ∧
    (sa.reverse.all (fun e => e.1+1 < 20)) ∧ (sb.reverse.all (fun e => e.1+1 < 20)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> cbv
lemma inv_eq : ba (iw sa) e0 = ba (iw sb) e0 := by
  rw [←ev_spec _ regs.2.2.1, ←ev_spec _ regs.2.2.2.1,ev_inv_eq]
lemma row_eq (v : BurauSequences) : ba sa v 0 = ba sb v 0 := by
  have h : ba sa.reverse e0 = ba sb.reverse e0 := by
    rw [←ev_spec _ regs.2.2.2.2.1,←ev_spec _ regs.2.2.2.2.2,ev_rev_eq]
  rw [←dot_e0 20 (by decide) (ba sa v), ←dot_e0 20 (by decide) (ba sb v),
    dot_wa 20 sa regs.1,dot_wa 20 sb regs.2.1,h]
lemma ba_block_pair (u w : BraidWord) (hr : ∀ v, ba w v 0 = ba u v 0)
    (hc : ba (iw u) e0 = ba (iw w) e0) : Block (ba (iw u ++ w)) := by
  apply block_ba
  · intro v
    change wa (bop 1) (bop (-1)) (iw u ++ w) v 0 = _
    rw [wa_app]
    exact (hr _).trans (congrFun (ba_inv u v) 0)
  · change wa (bop 1) (bop (-1)) (iw u ++ w) e0 = _
    rw [wa_app]
    exact (congrArg (ba w) hc).trans (ba_inv w e0)
lemma ba_block_four (w u : BraidWord) (hw : Block (ba w)) (hu : Block (ba u)) :
    Block (ba (w ++ [(0,true)] ++ sw u ++ [(0,false)])) := by
  have hInv (v : BurauSequences) :
      st (bop 1) (bop (-1)) 0 false (st (bop 1) (bop (-1)) 0 true v) = v :=
    (perm (bop 1) (bop (-1)) bpn bnp 0).left_inv v
  have hz : ba (w ++ [(0,true)] ++ sw u ++ [(0,false)]) = fun v => ba (sw u) (ba w v) := by
    funext v
    simp only [ba,wa_app,wa_single]
    rw [block_comm (bop 1) (bop (-1)) u hu,hInv]
  rw [hz]
  exact block_comp hw (block_shift (bop 1) (bop (-1)) u)
lemma ba_block_zz : Block (ba zz) :=
  ba_block_four qw qv (ba_block_pair sb sa row_eq inv_eq.symm)
    (ba_block_pair sa sb (fun v => (row_eq v).symm) inv_eq)

def gpf (a b : ℕ) : ℕ := ((if b/5=0 then 0 else 2*(a%5)) + (if a/5=0 then b%5 else 5-b%5))%5+5*(b/5)
def gnf (a b : ℕ) : ℕ := gpf (if a/5=0 then (5-a)%5 else a) b
def gp (a b : Fin 10) : Fin 10 := Fin.ofNat _ (gpf a b)
def gn (a b : Fin 10) : Fin 10 := Fin.ofNat _ (gnf a b)
lemma gpn (a b : Fin 10) : gp a (gn a b) = b := by fin_cases a <;> fin_cases b <;> decide
lemma gnp (a b : Fin 10) : gn a (gp a b) = b := by fin_cases a <;> fin_cases b <;> decide
set_option maxHeartbeats 2000000 in
lemma gld (a b c : Fin 10) : gp a (gp b c) = gp (gp a b) (gp a c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
abbrev gar := ar gp gn gpn gnp gld

def seed : List (Fin 10) := [5,1,9,6,2,0,3,8,4,7] ++ List.replicate 10 0
def gev (l : List (Fin 10)) (w : BraidWord) : List (Fin 10) := w.foldl (ls gp gn 0) l

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma gev_zz : (gev seed zz).getD 0 0 = 8 := by
  have he : gev seed zz = (chunks 110 zz).foldl gev seed := of_chunks _ _ _ _
  rw [he]
  conv in (chunks 110 zz) => cbv
  unfold seed
  simp only [List.foldl_cons,List.foldl_nil,List.cons_append,List.nil_append]
  repeat' (conv in (gev (_ :: _) _) => cbv)
  cbv
set_option maxRecDepth 10000 in
lemma gev_bd : zz.all (fun e => e.1+1 < seed.length) := by cbv
lemma gen_noncomm_aux (w : BraidWord) (l : List (Fin 10))
    (hw : w.all (fun e => e.1+1 < l.length))
    (hn : (gev l w).getD 0 0 ≠ l.getD 0 0) :
    ¬ Commute (gar (S (braidOfWord w))) (gar (sig 0)) := by
  intro h
  have h0 := comm_block_zero gp gn w ((comm_ar gp gn gpn gnp gld w).mp h) (fun k => l.getD k 0)
  have he := ls_wa gp gn gp gn 0 id (by intros; rfl) (by intros; rfl) l w hw
  have he' := congrFun he 0
  exact hn (he'.trans h0)
lemma gen_noncomm : ¬ Commute (gar (S (braidOfWord zz))) (gar (sig 0)) :=
  gen_noncomm_aux zz seed gev_bd (by rw [gev_zz]; decide)

end BTest
open BTest

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321836.main) := by
  intro h
  let b := braidOfWord sb
  let y := braidOfWord (ow sa [])
  have hb : b ∈ generatedBy 1 := gen_sample 3 1
  have hy : y ∈ generatedBy 1 := gen_ow (gen_sample 4 2) gen_nil
  have hz : braidOfWord zz = b⁻¹ * y * S b * (sig 0)⁻¹ := zz_group
  have hbur : bar (shiftedConjugacy b y) = bar (shiftedConjugacy (shiftedConjugacy b b) y) := by
    apply (img bar b y).mpr
    rw [← hz]
    exact (comm_ar (bop 1) (bop (-1)) bpn bnp bld zz).mpr (block_comm _ _ _ ba_block_zz)
  have he := h 1 (gen_op hb hy) (gen_op (gen_op hb hb) hy) (by
    funext v
    rw [burau_ar,burau_ar,hbur])
  have hc := (img gar b y).mp (congrArg gar he)
  rw [← hz] at hc
  exact gen_noncomm hc