import OMAStatements.S_oeis_a339753

open OMA.S_oeis_a339753
namespace A339
abbrev T : ℕ := 1001001001001998

structure S where
  len : ℕ
  net : ℤ
  low : ℤ
  high : ℤ

def S.cat (a b : S) : S := ⟨a.len+b.len, a.net+b.net, min a.low (a.net+b.low), max a.high (a.net+b.high)⟩
def S.add (x : ℕ) (s : S) : S := if x = 0 then s else
  let n := s.net + (x:ℤ)*s.len
  ⟨s.len,n,0,n⟩
inductive Tr where
  | atom
  | nil
  | both (s : S) (a b : Tr)
  | more (s : S) (x : ℕ) (a : Tr)
def stat : Tr → S
  | .atom => ⟨1,-1,-1,0⟩
  | .nil => ⟨0,0,0,0⟩
  | .both s .. | .more s .. => s
def cat (a b : Tr) := Tr.both ((stat a).cat (stat b)) a b
def bump (x : ℕ) (a : Tr) := Tr.more ((stat a).add x) x a
inductive Fits (w : ℕ → ℕ) : Tr → ℕ → ℕ → ℕ → Prop where
  | atom {x n} (e : x = w n) : Fits w .atom x n 1
  | nil {x n} : Fits w .nil x n 0
  | both {a b x n l m} : Fits w a x n l → Fits w b x (n+l) m → Fits w (cat a b) x n (l+m)
  | more {a x y n l} : Fits w a (x+y) n l → Fits w (bump y a) x n l
@[simp] lemma statCat (a b) : stat (cat a b) = (stat a).cat (stat b) := rfl
@[simp] lemma statBump (y a) : stat (bump y a) = (stat a).add y := rfl
@[simp] lemma addLen (s : S) (x) : (s.add x).len = s.len := by unfold S.add; split <;> rfl
lemma addadd (s : S) (x y) : (s.add y).add x = s.add (x+y) := by
  by_cases hx : x=0
  · simp [S.add,hx]
  by_cases hy : y=0
  · simp [S.add,hy]
  simp [S.add,hx,hy,add_mul,add_left_comm,add_comm]
lemma netBound {w t x n l} (f : Fits w t x n l) : -((stat t).len:ℤ) ≤ (stat t).net := by
  induction f with
  | atom => decide
  | nil => decide
  | both _ _ i j => simp only [statCat,S.cat,Nat.cast_add]; linarith
  | @more a x y n l f ih =>
    simp only [statBump,addLen]; unfold S.add; split
    · exact ih
    · dsimp; nlinarith [Int.mul_nonneg (Nat.cast_nonneg (α := ℤ) y) (Nat.cast_nonneg (α := ℤ) (stat a).len)]
lemma addcat (a b : S) (x : ℕ) (ha : -(a.len:ℤ) ≤ a.net) (hb : -(b.len:ℤ) ≤ b.net) : (a.cat b).add x = (a.add x).cat (b.add x) := by
  by_cases hx : x = 0
  · simp [S.add,hx]
  have h : (1:ℤ) ≤ x := by omega
  have h1 : 0 ≤ a.net + (x:ℤ)*a.len := by nlinarith [Int.mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α := ℤ) a.len)]
  have h2 : 0 ≤ b.net + (x:ℤ)*b.len := by nlinarith [Int.mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α := ℤ) b.len)]
  simp only [S.add,hx,if_false,S.cat,Nat.cast_add,add_zero,min_eq_left h1,max_eq_right (by omega : a.net+(x:ℤ)*a.len ≤ a.net+(x:ℤ)*a.len + (b.net+(x:ℤ)*b.len))]
  congr 1 <;> ring

def bal (w : ℕ → ℕ) (n : ℕ) : ℤ := 1 + ((∑ i ∈ Finset.range n, w i : ℕ) : ℤ) - n
lemma bal_step (w n) : bal w (n+1) = bal w n + w n - 1 := by simp [bal,Finset.sum_range_succ]; ring
structure Good (w : ℕ → ℕ) (n l : ℕ) (s : S) : Prop where
  len : s.len=l
  net : bal w (n+l) = bal w n+s.net
  bounds : ∀ j, n ≤ j → j ≤ n+l → bal w n+s.low ≤ bal w j ∧ bal w j ≤ bal w n+s.high
lemma goodCat {w n l m a b} (p : Good w n l a) (q : Good w (n+l) m b) : Good w n (l+m) (a.cat b) := by
  refine ⟨by simp [S.cat,p.len,q.len], by rw [← Nat.add_assoc,q.net,p.net]; simp [S.cat,add_assoc], ?_⟩
  intro j hj hk
  by_cases h : j ≤ n+l
  · obtain ⟨u,v⟩ := p.bounds j hj h
    simp only [S.cat,add_min,add_max,min_le_iff,le_max_iff]; omega
  · obtain ⟨u,v⟩ := q.bounds j (by omega) (by omega)
    rw [p.net] at u v
    simp only [S.cat,add_min,add_max,min_le_iff,le_max_iff]; omega
lemma goodFit {w t x n l} (f : Fits w t x n l) : Good w n l ((stat t).add x) := by
  induction f with
  | @atom x n e =>
    have he := bal_step w n
    rw [← e] at he
    by_cases hx : x=0 <;> simp only [stat,S.add,hx,if_true,if_false] <;> constructor
    all_goals first | rfl | (simp_all; done) | (dsimp; omega) | (intro j h k; rcases (show j=n ∨ j=n+1 by omega) with rfl|rfl <;> simp_all <;> omega)
  | @nil x n =>
    simp only [stat,S.add]; split <;> constructor
    all_goals first | rfl | simp
    all_goals intro j hj hk; have eq : j=n := le_antisymm hk hj
              simp [eq]
  | both f g p q => rw [statCat,addcat _ _ _ (netBound f) (netBound g)]; exact goodCat p q
  | more f p => simpa only [statBump,addadd] using p

def search (t : Tr) (x n : ℕ) (z : ℤ) : List ℕ :=
  let s := (stat t).add x
  if n > T ∨ 0 < z+s.low ∨ z+s.high < 0 then [] else
    match t with
    | .atom => if 0 < n ∧ z ≤ 0 ∧ 0 ≤ z+(x:ℤ)-1 then [n] else []
    | .nil => []
    | .more _ y a => search a (x+y) n z
    | .both _ a b => let q := (stat a).add x
                     search a x n z ++ search b x (n+q.len) (z+q.net)

def InHit (w : ℕ → ℕ) (n l m : ℕ) := n ≤ m ∧ m < n+l ∧ m ≤ T ∧ 0 < m ∧ bal w m ≤ 0 ∧ 0 ≤ bal w (m+1)
lemma guardIff {w n l s m} (g : Good w n l s) (ls : List ℕ) (H : ¬(n > T ∨ 0 < bal w n+s.low ∨ bal w n+s.high < 0) → (m∈ls ↔ InHit w n l m)) : (m ∈ (if n > T ∨ 0 < bal w n+s.low ∨ bal w n+s.high < 0 then [] else ls)) ↔ InHit w n l m := by
  split
  · rename_i h
    simp only [List.not_mem_nil,false_iff]; rintro ⟨hn,hl,ht,_,hb,ha⟩
    obtain ⟨b,_⟩ := g.bounds m hn (by omega)
    obtain ⟨_,a⟩ := g.bounds (m+1) (by omega) (by omega)
    omega
  · exact H ‹_›
lemma searchFit {w t x n l} (f : Fits w t x n l) (m : ℕ) : m ∈ search t x n (bal w n) ↔ InHit w n l m := by
  induction f with
  | @atom x n e =>
    rw [search]; apply guardIff (goodFit (Fits.atom e)); intro h
    have he := bal_step w n
    rw [← e] at he
    split <;> simp only [List.mem_singleton,List.not_mem_nil,InHit]
    · rename_i h1
      constructor
      · rintro rfl; omega
      · omega
    · rename_i h1
      constructor
      · simp
      · rintro ⟨hm,hm',ht,hp,hb,ha⟩
        obtain rfl : m=n := by omega
        omega
  | @nil x n =>
    rw [search]; apply guardIff (goodFit (Fits.nil (w:=w) (x:=x) (n:=n))); intro h
    simp [InHit]; omega
  | @both a b x n l r f g ih jh =>
    rw [search.eq_def]; apply guardIff (goodFit (Fits.both f g)); intro h
    have p := goodFit f
    change m ∈ search a x n (bal w n) ++ search b x (n+_) (bal w n+_) ↔ _
    rw [List.mem_append,p.len,← p.net,ih,jh]; unfold InHit; omega
  | @more a x y n l f ih =>
    rw [search.eq_def]; apply guardIff (goodFit (Fits.more f)); intro h; exact ih

def blocks (f : ℕ → Tr) : ℕ → ℕ → Tr
  | 0, o => f o
  | h+1, o => cat (blocks f h (o*2)) (blocks f h (o*2+1))
def wt (c : Char) (h i : ℕ) := (spell h i).count c
def chunk (c : Char) (h d : ℕ) := (groupWord h d).count c
lemma wt_block (c : Char) {h d i : ℕ} (hd : d < 1000) (hi : i < 1000^h) :
    wt c (h+1) (d*1000^h+i) = chunk c h d + wt c h i := by
  have hw : 0 < (1000:ℕ)^h := by positivity
  unfold wt chunk
  rw [spell, List.count_append, Nat.mul_add_mod_of_lt hi]
  rw [Nat.add_comm (d*1000^h) i, Nat.add_mul_div_right i d hw,
    Nat.div_eq_of_lt hi, Nat.zero_add, Nat.mod_eq_of_lt hd]
def grid (c : Char) : ℕ → Tr
  | 0 => .atom
  | h+1 => let a := grid c h
           blocks (fun d => if d < 1000 then bump (chunk c h d) a else .nil) 10 0
lemma join {w x a b} {n m e : ℕ} (h : n ≤ m) (g : m ≤ e) (f : Fits w a x n (m-n)) (q : Fits w b x m (e-m)) : Fits w (cat a b) x n (e-n) := by
  rw [show e-n=(m-n)+(e-m) by omega]; apply Fits.both f; rwa [show n+(m-n)=m by omega]
lemma blocksFit {w x f} (s : ℕ → ℕ) (hs : Monotone s) (u : ∀ d, Fits w (f d) x (s d) (s (d+1)-s d)) : ∀ k o, Fits w (blocks f k o) x (s (o*2^k)) (s ((o+1)*2^k)-s (o*2^k)) := by
  intro k
  induction k with
  | zero => simpa [blocks] using u
  | succ k ih =>
    intro o
    simp only [blocks,show o*2^(k+1)=(o*2)*2^k by ring,show (o+1)*2^(k+1)=(o*2+1+1)*2^k by ring]
    exact join (hs (Nat.mul_le_mul_right _ (Nat.le_succ _))) (hs (Nat.mul_le_mul_right _ (Nat.le_succ _))) (ih (o*2)) (ih (o*2+1))
lemma gridFit (c : Char) (w : ℕ → ℕ) (h x n : ℕ) (H : ∀ i < 1000^h, w (n+i) = x+wt c h i) : Fits w (grid c h) x n (1000^h) := by
  induction h generalizing x n with
  | zero =>
    apply Fits.atom
    simpa [wt,spell] using (H 0 (by decide)).symm
  | succ h ih =>
    let s := fun d => n + min d 1000 * 1000^h
    have hs : Monotone s := by intro a b hab; dsimp [s]; gcongr
    let f := fun d => if d < 1000 then bump (chunk c h d) (grid c h) else Tr.nil
    have hf (d) : Fits w (f d) x (s d) (s (d+1)-s d) := by
      by_cases hd : d < 1000
      · simp only [s,f,hd,if_true,min_eq_left (Nat.le_of_lt hd),min_eq_left (show d+1≤1000 by omega),Nat.add_mul,one_mul]
        rw [← Nat.add_assoc,Nat.add_sub_cancel_left]
        apply Fits.more
        apply ih
        intro i hi
        have h0 := Nat.mul_le_mul_right (1000^h) (show d+1≤1000 by omega)
        rw [Nat.add_mul,one_mul] at h0
        have hlt : d*1000^h+i < 1000^(h+1) := by rw [pow_succ,Nat.mul_comm (1000^h)]; omega
        rw [Nat.add_assoc,H _ hlt,wt_block c hd hi,Nat.add_assoc]
      · simp only [s,f,hd,if_false,min_eq_right (by omega : 1000 ≤ d),min_eq_right (by omega : 1000 ≤ d+1),Nat.sub_self]; exact Fits.nil
    have res := blocksFit s hs hf 10 0
    simpa [grid,s,f,pow_succ,Nat.mul_comm] using res

lemma hitBal (c : Char) (n : ℕ) (hn : 0 < n) :
    letterHit n c ↔ bal (wt c 6) n ≤ 0 ∧ 0 ≤ bal (wt c 6) (n+1) := by
  have e : n - 1 + 1 = n := by omega
  simp only [letterHit, cumulative, e, bal, wt, name]
  omega

def found (c : Char) := search (grid c 6) 0 0 1
def collected := (alphabet.flatMap found).toFinset
lemma memFound (c m) : m ∈ found c ↔ 0 < m ∧ m ≤ T ∧ letterHit m c := by
  have f := gridFit c (wt c 6) 6 0 0 (by intros; simp)
  have hg := searchFit f m
  have hz : bal (wt c 6) 0 = 1 := by simp [bal]
  rw [hz] at hg
  rw [found,hg]
  unfold InHit
  norm_num [T]
  constructor
  · rintro ⟨_,hm,hp,hh⟩
    exact ⟨hp,hm,(hitBal c m hp).mpr hh⟩
  · rintro ⟨hp,hm,hh⟩
    exact ⟨by omega,hm,hp,(hitBal c m hp).mp hh⟩
lemma collected_eq : ((Finset.Icc 1 T).filter hits) = collected := by
  ext m
  simp only [Finset.mem_filter,Finset.mem_Icc,collected,List.mem_toFinset,List.mem_flatMap,memFound,hits]
  constructor
  · rintro ⟨⟨hl,hr⟩,c,hc,hh⟩
    exact ⟨c,hc,hl,hr,hh⟩
  · rintro ⟨c,hc,hl,hr,hh⟩
    exact ⟨⟨hl,hr⟩,c,hc,hh⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma computedCard : collected.card = 494 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma computedEnd : found 'a' = [T] := by decide +kernel
end A339

open A339

theorem OMA.solution : type_of% @OMA.S_oeis_a339753.main := by
  exact ⟨((memFound 'a' T).mp (by rw [computedEnd]; simp)).2.2, (congrArg Finset.card collected_eq).trans computedCard⟩