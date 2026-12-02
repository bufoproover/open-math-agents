import OMAStatements.S_mo_432145

namespace LogWalk
abbrev W := List Bool

def pad (d : ℕ) : ℕ := 3 * 2 ^ (d / 3).factorization 2

def fuel (d n : ℕ) (b : Bool) : ℕ :=
  if d % 3 = (if b then 2 else 1) then min n (pad d) else n

lemma fuel_le (d n : ℕ) (b : Bool) : fuel d n b ≤ n := by
  cases b <;> simp only [fuel, Bool.false_eq_true, ↓reduceIte] <;> split <;> omega

def size (d n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | n+1 => size (d+1) (fuel d n false) + size (d+1) (fuel d n true) + 3
termination_by n
decreasing_by all_goals exact Nat.lt_succ_of_le (fuel_le _ _ _)

lemma sz_pos (d n : ℕ) : 0 < size d n := by cases n <;> rw [size] <;> omega

def join (l r : ℕ) (fl fr : ℕ → W × ℕ) (i : ℕ) : W × ℕ :=
  if i = 0 then ([],0)
  else if i ≤ l then let v := fl (i-1); (false :: v.1, v.2)
  else if i = l+1 then ([],1)
  else if i ≤ l+r+1 then let v := fr (i-(l+2)); (true :: v.1, v.2)
  else ([],2)

def atI (d n i : ℕ) : W × ℕ :=
  match n with
  | 0 => ([],0)
  | n+1 => join (size (d+1) (fuel d n false)) (size (d+1) (fuel d n true))
      (atI (d+1) (fuel d n false)) (atI (d+1) (fuel d n true)) i
termination_by n
decreasing_by all_goals exact Nat.lt_succ_of_le (fuel_le _ _ _)

lemma at_start (d n : ℕ) : (atI d n 0).1 = [] := by cases n <;> rw [atI] <;> simp [join]

lemma at_end (d n : ℕ) : (atI d n (size d n - 1)).1 = [] := by
  cases n with
  | zero => rw [atI]
  | succ n =>
    rw [atI, size]
    have H := sz_pos (d+1) (fuel d n true)
    unfold join
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> first | omega | rfl

lemma parts (d n i : ℕ) (hi : i < size d (n+1)) :
    let l := size (d+1) (fuel d n false)
    let r := size (d+1) (fuel d n true)
    let x := atI d (n+1) i
    (i = 0 ∧ x = ([],0)) ∨
    (∃ j < l, i = j+1 ∧ x = (false :: (atI (d+1) (fuel d n false) j).1, (atI (d+1) (fuel d n false) j).2)) ∨
    (i = l+1 ∧ x = ([],1)) ∨
    (∃ j < r, i = l+2+j ∧ x = (true :: (atI (d+1) (fuel d n true) j).1, (atI (d+1) (fuel d n true) j).2)) ∨
    (i = l+r+2 ∧ x = ([],2)) := by
  dsimp only
  rw [size] at hi
  rw [atI]
  unfold join
  split
  · exact Or.inl ⟨by assumption, rfl⟩
  split
  · exact Or.inr (Or.inl ⟨i-1, by omega, by omega, rfl⟩)
  split
  · exact Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩))
  split
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i-(_+2), by omega, by omega, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))

lemma depths (d n i : ℕ) (hi : i < size d n) :
    (atI d n i).1.length ≤ n ∧ (atI d n i).1.length ≤ i := by
  induction n using Nat.strong_induction_on generalizing d i with
  | h n ih =>
    cases n with
    | zero => simp [atI]
    | succ n =>
      rcases parts d n i hi with ⟨_, h⟩ | ⟨j,hj,he,h⟩ | ⟨_,h⟩ | ⟨j,hj,he,h⟩ | ⟨_,h⟩
      all_goals rw [h]; simp only [List.length_cons, List.length_nil]
      all_goals first | (constructor <;> omega) | skip
      · have := ih _ (Nat.lt_succ_of_le (fuel_le d n false)) (d+1) j hj
        have := fuel_le d n false
        omega
      · have := ih _ (Nat.lt_succ_of_le (fuel_le d n true)) (d+1) j hj
        have := fuel_le d n true
        omega

lemma growth (d n : ℕ) : 2 ^ ((d+n+2)/3 - (d+2)/3) ≤ size d n := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    cases n with
    | zero => simp [size]
    | succ n =>
      rw [size]
      have hf : fuel d n false ≤ n := fuel_le _ _ _
      have ht : fuel d n true ≤ n := fuel_le _ _ _
      have A := ih _ (Nat.lt_succ_of_le hf) (d+1)
      have B := ih _ (Nat.lt_succ_of_le ht) (d+1)
      by_cases h : d % 3 = 0
      · have hf' : fuel d n false = n := by simp [fuel,h]
        have ht' : fuel d n true = n := by simp [fuel,h]
        rw [hf'] at A ⊢
        rw [ht'] at B ⊢
        have eq : (d+(n+1)+2)/3 - (d+2)/3 = (d+1+n+2)/3 - (d+1+2)/3 + 1 := by omega
        rw [eq, pow_succ]
        omega
      · have eq : (d+(n+1)+2)/3 - (d+2)/3 = (d+1+n+2)/3 - (d+1+2)/3 := by omega
        rw [eq]
        by_cases hf' : d % 3 = 1
        · have ht' : fuel d n true = n := by simp [fuel,hf']
          rw [ht'] at B ⊢
          omega
        · have hf'' : fuel d n false = n := by simp [fuel,hf']
          rw [hf''] at A ⊢
          omega

lemma marker (d k r : ℕ) (hr : r = 1 ∨ r = 2) :
    ∃ m, d ≤ m ∧ m % 3 = r ∧ pad m = 3 * 2^k ∧ m+pad m+1 ≤ d+12*2^k := by
  let p : ℕ := 2^k
  have hp : 0 < p := by positivity
  let t := (d/3 + p)/(2*p)
  let q := p*(2*t+1)
  let m := 3*q+r
  have hq : q = (2*p)*t + p := by dsimp [q]; ring
  have hdiv := Nat.mod_add_div (d/3+p) (2*p)
  have hmod := Nat.mod_lt (d/3+p) (by omega : 0 < 2*p)
  change (d/3+p) % (2*p) + (2*p)*t = d/3+p at hdiv
  have hmd : m/3 = q := by dsimp [m]; omega
  have hf : q.factorization 2 = k := by
    have ho : ¬ 2 ∣ (2*t+1) := by omega
    dsimp [q,p]
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, Nat.factorization_eq_zero_of_not_dvd ho, add_zero]
  have hpad : pad m = 3*p := by simp [pad,hmd,hf,p]
  refine ⟨m, ?_, ?_, hpad, ?_⟩
  · dsimp only [m]; omega
  · dsimp only [m]; omega
  · change m+pad m+1 ≤ d+12*p
    rw [hpad]
    dsimp only [m]; omega

lemma wait_at (d n k : ℕ) (b : Bool) (hb : d % 3 = (if b then 2 else 1))
    (hp : pad d = 3*2^k) (hn : pad d ≤ n) :
    2^(2^k) ≤ size (d+1) (fuel d n b) := by
  have h : fuel d n b = pad d := by simp [fuel,hb,min_eq_right hn]
  rw [h,hp]
  have G := growth (d+1) (3*2^k)
  have e : (d+1+3*2^k+2)/3 - (d+1+2)/3 = 2^k := by omega
  rwa [e] at G

lemma barrier (n d i m k : ℕ) (b : Bool) (hi : i < size d n) (hd : d ≤ m)
    (hm : m % 3 = (if b then 2 else 1)) (hp : pad m = 3*2^k)
    (hbig : m + pad m + 1 < d + (atI d n i).1.length) :
    2^(2^k) ≤ (if b then size d n - 1 - i else i) := by
  induction n using Nat.strong_induction_on generalizing d i with
  | h n ih =>
    cases n with
    | zero => simp [atI] at hbig; omega
    | succ n =>
      have hs : size d (n+1) = size (d+1) (fuel d n false) + size (d+1) (fuel d n true) + 3 := by rw [size]
      rcases parts d n i hi with ⟨_, h⟩ | ⟨j,hj,he,h⟩ | ⟨_,h⟩ | ⟨j,hj,he,h⟩ | ⟨_,h⟩
      all_goals rw [h] at hbig; simp only [List.length_cons,List.length_nil] at hbig
      all_goals try omega
      · by_cases hd' : d = m
        · subst m
          have dep := (depths _ _ _ hj).1
          have hn := fuel_le d n false
          cases b with
          | false =>
            have hh : fuel d n false = min n (pad d) := by simp [fuel,show d % 3 = 1 from hm]
            omega
          | true =>
            have G := wait_at d n k true hm hp (by omega)
            simp only [↓reduceIte]
            omega
        · have G := ih _ (Nat.lt_succ_of_le (fuel_le d n false)) (d+1) j hj (by omega) (by omega)
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at G ⊢ <;> omega
      · by_cases hd' : d = m
        · subst m
          have dep := (depths _ _ _ hj).1
          have hn := fuel_le d n true
          cases b with
          | false =>
            have G := wait_at d n k false hm hp (by omega)
            simp only [Bool.false_eq_true, ↓reduceIte]
            omega
          | true =>
            have hh : fuel d n true = min n (pad d) := by simp [fuel,show d % 3 = 2 from hm]
            omega
        · have G := ih _ (Nat.lt_succ_of_le (fuel_le d n true)) (d+1) j hj (by omega) (by omega)
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at G ⊢ <;> omega

lemma closeRoot (d n i k : ℕ) (b : Bool) (hi : i < size d n)
    (h : (if b then size d n - 1 - i else i) < 2^(2^k)) :
    (atI d n i).1.length ≤ 12*2^k := by
  obtain ⟨m,hd,hm,hp,hle⟩ := marker d k (if b then 2 else 1) (by cases b <;> simp)
  by_contra! H
  have := barrier n d i m k b hi hd hm hp (by omega)
  omega

def Fits (D : ℕ) (x y : W) : Prop :=
  ∃ q u v : W, x = q++u ∧ y = q++v ∧ u.length+v.length ≤ D

lemma fits0 {D : ℕ} {x y : W} (h : x.length+y.length ≤ D) : Fits D x y :=
  ⟨[],x,y,rfl,rfl,h⟩

lemma fits_cons {D : ℕ} {x y : W} (b : Bool) (h : Fits D x y) : Fits D (b::x) (b::y) := by
  obtain ⟨q,u,v,rfl,rfl,h⟩ := h
  exact ⟨b::q,u,v,rfl,rfl,h⟩

lemma localSpan (n d a b k : ℕ) (hb : b < size d n) (hab : a ≤ b) (hd : b-a < 2^(2^k)) :
    Fits (26*2^k) (atI d n a).1 (atI d n b).1 := by
  induction n using Nat.strong_induction_on generalizing d a b with
  | h n ih =>
    cases n with
    | zero => simp only [atI]; exact fits0 (by simp)
    | succ n =>
      have ha : a < size d (n+1) := lt_of_le_of_lt hab hb
      rcases parts d n a ha with ⟨ea,fa⟩ | ⟨i,hi,ea,fa⟩ | ⟨ea,fa⟩ | ⟨i,hi,ea,fa⟩ | ⟨ea,fa⟩
      all_goals rcases parts d n b hb with ⟨eb,fb⟩ | ⟨j,hj,eb,fb⟩ | ⟨eb,fb⟩ | ⟨j,hj,eb,fb⟩ | ⟨eb,fb⟩
      all_goals try (exfalso; omega)
      all_goals rw [fa,fb]
      all_goals try (apply fits_cons; exact ih _ (Nat.lt_succ_of_le (fuel_le d n _)) (d+1) i j hj (by omega) (by omega))
      all_goals apply fits0
      all_goals simp only [List.length_nil, List.length_cons]
      all_goals try have H := closeRoot (d+1) _ i k true hi (by simp; omega)
      all_goals try have J := closeRoot (d+1) _ j k false hj (by simp; omega)
      all_goals have hpos : 0 < 2^k := by positivity
      all_goals omega

lemma localStep (n d a : ℕ) (hb : a+1 < size d n) :
    Fits 1 (atI d n a).1 (atI d n (a+1)).1 := by
  induction n using Nat.strong_induction_on generalizing d a with
  | h n ih =>
    cases n with
    | zero => simp only [atI]; exact fits0 (by simp)
    | succ n =>
      have ha : a < size d (n+1) := by omega
      rcases parts d n a ha with ⟨ea,fa⟩ | ⟨i,hi,ea,fa⟩ | ⟨ea,fa⟩ | ⟨i,hi,ea,fa⟩ | ⟨ea,fa⟩
      all_goals rcases parts d n (a+1) hb with ⟨eb,fb⟩ | ⟨j,hj,eb,fb⟩ | ⟨eb,fb⟩ | ⟨j,hj,eb,fb⟩ | ⟨eb,fb⟩
      all_goals try (exfalso; omega)
      all_goals rw [fa,fb]
      all_goals try
        have e : j = i+1 := by omega
        rw [e] at hj ⊢
        exact fits_cons _ (ih _ (Nat.lt_succ_of_le (fuel_le d n _)) (d+1) i hj)
      all_goals apply fits0
      all_goals simp only [List.length_nil, List.length_cons]
      all_goals first
        | have e : j = 0 := by omega
          simp [e,at_start]
        | have e : i = size (d+1) (fuel d n false) - 1 := by omega
          simp [e,at_end]
        | have e : i = size (d+1) (fuel d n true) - 1 := by omega
          simp [e,at_end]
        | simp

lemma tagged (n d a : ℕ) (ha : a < size d n) : (atI d n a).2 < 3 := by
  induction n using Nat.strong_induction_on generalizing d a with
  | h n ih =>
    cases n with
    | zero => rw [atI]; decide
    | succ n =>
      rcases parts d n a ha with ⟨_,fa⟩ | ⟨i,hi,_,fa⟩ | ⟨_,fa⟩ | ⟨i,hi,_,fa⟩ | ⟨_,fa⟩
      all_goals rw [fa]
      all_goals first | decide | exact ih _ (Nat.lt_succ_of_le (fuel_le d n _)) (d+1) i hi

lemma at_inj (n d a b : ℕ) (ha : a < size d n) (hb : b < size d n)
    (he : atI d n a = atI d n b) : a = b := by
  induction n using Nat.strong_induction_on generalizing d a b with
  | h n ih =>
    cases n with
    | zero => rw [size] at ha hb; omega
    | succ n =>
      rcases parts d n a ha with ⟨ea,fa⟩ | ⟨i,hi,ea,fa⟩ | ⟨ea,fa⟩ | ⟨i,hi,ea,fa⟩ | ⟨ea,fa⟩
      all_goals rcases parts d n b hb with ⟨eb,fb⟩ | ⟨j,hj,eb,fb⟩ | ⟨eb,fb⟩ | ⟨j,hj,eb,fb⟩ | ⟨eb,fb⟩
      all_goals rw [fa,fb] at he
      all_goals simp at he
      all_goals try omega
      all_goals have e := ih _ (Nat.lt_succ_of_le (fuel_le d n _)) (d+1) i j hi hj (Prod.ext he.1 he.2)
      all_goals omega

lemma powLog (n : ℕ) : ∃ k : ℕ, n < 2^(2^k) ∧ (2^k : ℝ) ≤ 4 * (1 + Real.log (1 + (n : ℝ))) := by
  have ex : ∃ k : ℕ, n < 2^(2^k) := by
    refine ⟨n, ?_⟩
    have H : n < 2^n := Nat.lt_two_pow_self
    have J : 2^n < 2^(2^n) := Nat.lt_two_pow_self
    omega
  let k := Nat.find ex
  refine ⟨k, Nat.find_spec ex, ?_⟩
  have hn : (0 : ℝ) ≤ n := by positivity
  have hl : 0 ≤ Real.log (1+(n:ℝ)) := Real.log_nonneg (by linarith)
  cases hk : k with
  | zero => simp; linarith
  | succ j =>
    have hj : j < Nat.find ex := by change j < k; omega
    have hle : 2^(2^j) ≤ n := by
      by_contra! h
      exact (Nat.not_lt_of_ge (Nat.find_min' ex h)) hj
    have he : ((2:ℕ)^(2^j) : ℝ) ≤ 1 + (n:ℝ) := by exact_mod_cast (by omega : 2^(2^j) ≤ 1+n)
    have hlog := Real.log_le_log (by positivity) he
    push_cast at hlog
    rw [Real.log_pow] at hlog
    have hhalf : (1:ℝ)/2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at this ⊢
      exact this
    have hm := mul_le_mul_of_nonneg_left hhalf (by positivity : (0:ℝ) ≤ ((2^j : ℕ) : ℝ))
    rw [pow_succ]
    push_cast at hm hlog ⊢
    linarith

lemma stabilize (s : ℕ → ℕ → W × ℕ) (len : ℕ → ℕ)
    (large : ∀ n, ∃ h, n ≤ len h)
    (depth : ∀ h i, i < len h → (s h i).1.length ≤ i)
    (tag : ∀ h i, i < len h → (s h i).2 < 3) :
    ∃ f : ℕ → W × ℕ, ∀ n, ∃ h, n ≤ len h ∧ ∀ i < n, f i = s h i := by
  let A (n : ℕ) := {f : Fin n → W × ℕ // ∃ h, n ≤ len h ∧ ∀ i : Fin n, f i = s h i}
  have nz (n : ℕ) : Nonempty (A n) := by
    obtain ⟨h,hh⟩ := large n
    exact ⟨⟨fun i => s h i, h, hh, fun _ => rfl⟩⟩
  have fi (n : ℕ) : Finite (A n) := by
    have : Finite {w : W // w.length ≤ n} := (List.finite_length_le Bool n).to_subtype
    let emb : A n → Fin n → {w : W // w.length ≤ n} × Fin 3 := fun f i => ⟨⟨(f.1 i).1, by
      obtain ⟨h,hh,he⟩ := f.2
      rw [he]; exact (depth h i (lt_of_lt_of_le i.isLt hh)).trans i.isLt.le⟩, ⟨(f.1 i).2, by
      obtain ⟨h,hh,he⟩ := f.2
      rw [he]; exact tag h i (lt_of_lt_of_le i.isLt hh)⟩⟩
    apply Finite.of_injective emb
    intro f g he
    apply Subtype.ext
    funext i
    have H := congrFun he i
    exact Prod.ext (congrArg (fun x => x.1.1) H) (congrArg (fun x => x.2.val) H)
  let pr {i j : ℕ} (hij : i ≤ j) (f : A j) : A i := ⟨fun a => f.1 (Fin.castLE hij a), by
    obtain ⟨h,hh,hf⟩ := f.2
    exact ⟨h,hij.trans hh,fun a => hf (Fin.castLE hij a)⟩⟩
  obtain ⟨f,hf⟩ := exists_seq_forall_proj_of_forall_finite (α := A) pr (by intros; rfl)
    (by intros; rfl) (fun _ _ => Set.toFinite _)
  refine ⟨fun i => (f (i+1)).1 ⟨i,by omega⟩, fun n => ?_⟩
  obtain ⟨h,hh,he⟩ := (f n).2
  refine ⟨h,hh,fun i hi => ?_⟩
  have H := congrArg (fun g : A (i+1) => g.1 ⟨i,by omega⟩) (hf (by omega : i+1 ≤ n))
  exact H.symm.trans (he ⟨i,hi⟩)

open OMA.S_mo_432145 SimpleGraph

def next (a : Fin 3) (b : Bool) : Fin 3 := a + if b then 2 else 1

lemma next_ne (a : Fin 3) (b : Bool) : a ≠ next a b := by
  fin_cases a <;> cases b <;> decide

lemma next_inj (a : Fin 3) : Function.Injective (next a) := by
  intro b c h
  fin_cases a <;> cases b <;> cases c <;> first | rfl | exact False.elim (by revert h; decide)

def code (a : Fin 3) : W → List (Fin 3)
  | [] => [a]
  | b::w => a :: code (next a b) w

lemma code_chain (a : Fin 3) (w : W) : (code a w).IsChain (· ≠ ·) := by
  induction w generalizing a with
  | nil => simp [code]
  | cons b w ih =>
    have h := ih (next a b)
    cases w <;> simp_all [code, next_ne]

lemma code_inj (a : Fin 3) : Function.Injective (code a) := by
  intro w u
  induction w generalizing a u with
  | nil =>
    cases u with
    | nil => simp
    | cons b u => cases u <;> simp [code]
  | cons b w ih =>
    cases u with
    | nil => cases w <;> simp [code]
    | cons c u =>
      intro H
      have H' : code (next a b) w = code (next a c) u := (List.cons.inj H).2
      have Hn : next a b = next a c := by
        have := congrArg List.head? H'
        cases w <;> cases u <;> simpa [code] using this
      have Hbc := next_inj a Hn
      subst c
      exact congrArg (List.cons b) (ih _ H')

lemma code_snoc (a : Fin 3) (w : W) (b : Bool) : ∃ x, code a (w++[b]) = code a w ++ [x] := by
  induction w generalizing a with
  | nil => exact ⟨next a b, rfl⟩
  | cons c w ih =>
    obtain ⟨x,h⟩ := ih (next a c)
    exact ⟨x,congrArg (List.cons a) h⟩

def vertex (w : W) : Vtx := ⟨code 0 w,code_chain 0 w⟩

lemma vertex_inj : Function.Injective vertex := fun _ _ h => code_inj 0 (congrArg Subtype.val h)

lemma edge (q : W) (b : Bool) : tree.Adj (vertex q) (vertex (q++[b])) := by
  obtain ⟨x,h⟩ := code_snoc 0 q b
  have hne : vertex q ≠ vertex (q++[b]) := by
    intro H
    have := congrArg List.length (vertex_inj H)
    simp at this
  exact ⟨hne,Or.inl ⟨x,h⟩⟩

def trail (q : W) : (w : W) → tree.Walk (vertex q) (vertex (q++w))
  | [] => SimpleGraph.Walk.nil.copy rfl (by simp)
  | b::w => ((trail (q++[b]) w).cons (edge q b)).copy rfl (by simp)

lemma trail_len (q w : W) : (trail q w).length = w.length := by
  induction w generalizing q with
  | nil => simp [trail]
  | cons b w ih => simp [trail,ih]

lemma dist_fit {D : ℕ} {x y : W} (h : Fits D x y) :
    tree.dist (vertex x) (vertex y) ≤ D := by
  obtain ⟨q,u,v,rfl,rfl,h⟩ := h
  refine (SimpleGraph.dist_le ((trail q u).reverse.append (trail q v))).trans ?_
  simpa [trail_len] using h

lemma card_bound {s : Set ℕ} (f : s ↪ Fin 3) : s.encard ≤ 3 := by
  change ENat.card s ≤ 3
  simpa using ENat.card_le_card_of_injective f.injective

end LogWalk

open LogWalk OMA.S_mo_432145

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_432145.main := by
  classical
  have large (n : ℕ) : ∃ h, n ≤ size 0 h := by
    refine ⟨3*n, ?_⟩
    have H := growth 0 (3*n)
    have E : (0+3*n+2)/3 - (0+2)/3 = n := by omega
    rw [E] at H
    have H' : n < 2^n := Nat.lt_two_pow_self
    omega
  obtain ⟨g,hg⟩ := stabilize (atI 0) (size 0) large (fun h i hi => (depths 0 h i hi).2)
    (fun h i hi => tagged h 0 i hi)
  let f (i : ℕ) := vertex (g i).1
  have df {a b D : ℕ} (h : Fits D (g a).1 (g b).1) : tree.dist (f a) (f b) ≤ D := dist_fit h
  have tg (a : ℕ) : (g a).2 < 3 := by
    obtain ⟨n,hn,h⟩ := hg (a+1)
    rw [h a (by omega)]
    exact tagged n 0 a (by omega)
  refine ⟨f, ?_, ⟨104, ?_⟩, ⟨3, ?_⟩⟩
  · intro a
    apply df
    obtain ⟨n,hn,h⟩ := hg (a+2)
    rw [h a (by omega),h (a+1) (by omega)]
    exact localStep n 0 a (by omega)
  · intro a b
    wlog hab : a ≤ b generalizing a b
    · rw [SimpleGraph.dist_comm, abs_sub_comm]
      exact this b a (by omega)
    obtain ⟨n,hn,h⟩ := hg (b+1)
    obtain ⟨k,hk,hlog⟩ := powLog (b-a)
    have hdist : tree.dist (f a) (f b) ≤ 26*2^k := by
      apply df
      rw [h a (by omega),h b (by omega)]
      exact localSpan n 0 a b k (by omega) hab hk
    have hr : (tree.dist (f a) (f b) : ℝ) ≤ 26*2^k := by exact_mod_cast hdist
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab))]
    rw [Nat.cast_sub hab] at hlog
    rw [neg_sub]
    linarith
  · intro v
    apply card_bound
    refine ⟨fun a => ⟨(g a.val).2, tg a.val⟩, ?_⟩
    intro a b he
    apply Subtype.ext
    have hwa : f a.val = v := Set.mem_singleton_iff.mp a.property
    have hwb : f b.val = v := Set.mem_singleton_iff.mp b.property
    have hw : (g a.val).1 = (g b.val).1 := vertex_inj (hwa.trans hwb.symm)
    have H : g a.val = g b.val := Prod.ext hw (congrArg Fin.val he)
    obtain ⟨n,hn,h⟩ := hg (max a.val b.val + 1)
    have ha := le_max_left a.val b.val
    have hb := le_max_right a.val b.val
    rw [h a.val (by omega), h b.val (by omega)] at H
    exact at_inj n 0 a.val b.val (by omega) (by omega) H
