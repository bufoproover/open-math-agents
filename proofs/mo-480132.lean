import OMAStatements.S_mo_480132

namespace OMA.S_mo_480132
namespace Cover

abbrev V := Term.var
abbrev B := Term.op

def tri (d : Bool) (i j k : ℕ) : Term :=
  if d then B (V k) (B (V i) (V j)) else B (B (V i) (V j)) (V k)

def low : Equation := (tri false 0 1 2, tri true 0 1 2)
def high : Equation := (B (V 0) (V 1), B (V 1) (V 0))
def mid : QuasiEquation :=
  ⟨[(B (V 0) (V 0), B (B (V 1) (V 2)) (V 0))],
    (B (V 0) (V 3), B (V 3) (V 0))⟩

@[simp] lemma ev_var {M : Type} (f : M → M → M) (v : ℕ → M) (i : ℕ) :
    Term.eval f v (V i) = v i := rfl

@[simp] lemma ev_op {M : Type} (f : M → M → M) (v : ℕ → M) (a b : Term) :
    Term.eval f v (B a b) = f (Term.eval f v a) (Term.eval f v b) := rfl

lemma sat_eq {M : Type} {f : M → M → M} (a b : Term) :
    (asQuasi (a,b)).valid M f ↔ ∀ v : ℕ → M, Term.eval f v a = Term.eval f v b := by
  simp [QuasiEquation.valid, asQuasi, Equation.holds]

lemma sat_low {M : Type} {f : M → M → M} :
    (asQuasi low).valid M f ↔ ∀ a b c : M, f (f a b) c = f c (f a b) := by
  rw [low, sat_eq]
  simp only [tri, Bool.false_eq_true, ↓reduceIte, ev_var, ev_op]
  constructor
  · intro h a b c
    exact h (fun i => if i = 0 then a else if i = 1 then b else c)
  · intro h v
    exact h _ _ _

lemma sat_high {M : Type} {f : M → M → M} :
    (asQuasi high).valid M f ↔ ∀ a b : M, f a b = f b a := by
  rw [high, sat_eq]
  simp only [ev_op, ev_var]
  constructor
  · intro h a b
    exact h (fun i => if i = 0 then a else b)
  · intro h v
    exact h _ _

lemma sat_mid {M : Type} {f : M → M → M} :
    mid.valid M f ↔ ∀ x a b y : M, f x x = f (f a b) x → f x y = f y x := by
  simp only [mid, QuasiEquation.valid, List.mem_singleton, forall_eq, Equation.holds, ev_op, ev_var]
  constructor
  · intro h x a b y
    exact h (fun i => if i = 0 then x else if i = 1 then a else if i = 2 then b else y)
  · intro h v
    exact h _ _ _ _

lemma mid_low : implies mid (asQuasi low) := by
  intro M f h
  apply sat_low.mpr
  intro a b c
  exact sat_mid.mp h (f a b) a b c rfl

lemma high_mid : implies (asQuasi high) mid := by
  intro M f h
  exact sat_mid.mpr (fun x _ _ y _ => sat_high.mp h x y)

inductive D : Type
  | z
  | atom (i : ℕ)
  | pair (i j : ℕ)
  | triple (i j k : ℕ)

open D

abbrev Norm := ℕ → ℕ → ℕ × ℕ
abbrev TripleOp := Bool → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)

def readTriple : Option (ℕ × ℕ × ℕ) → D
  | none => z
  | some (i,j,k) => triple i j k

def graded (n : Norm) (p : TripleOp) : D → D → D
  | atom i, atom j => pair (n i j).1 (n i j).2
  | pair i j, atom k => readTriple (p false i j k)
  | atom k, pair i j => readTriple (p true i j k)
  | _, _ => z

def sorted (i j : ℕ) : ℕ × ℕ := if i ≤ j then (i,j) else (j,i)
def ord : Norm := fun i j => (i,j)

def commParams : TripleOp := fun _ i j k => some (i,j,k)
def ncParams : TripleOp := fun d i j k => if d then none else some (i,j,k)
def twParams : TripleOp := fun d i j k => if d then some (j,i,k) else some (i,j,k)

abbrev commModel : D → D → D := graded sorted commParams
abbrev noncentral : D → D → D := graded sorted ncParams
abbrev twisted : D → D → D := graded ord twParams

lemma sorted_swap (i j : ℕ) : sorted i j = sorted j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sorted, h.le, not_le.mpr h]
  · rfl
  · simp [sorted, h.le, not_le.mpr h]

lemma sorted_inj {a b c d : ℕ} (h : sorted a b = sorted c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold sorted at h
  split at h <;> split at h <;> simp_all

lemma commModel_comm (a b : D) : commModel a b = commModel b a := by
  cases a <;> cases b <;> simp [graded, commParams, sorted_swap]

lemma noncentral_fail : ¬ (asQuasi low).valid D noncentral := by
  intro h
  have e := sat_low.mp h (atom 0) (atom 1) (atom 2)
  simp [graded, readTriple, sorted, ncParams] at e

lemma twisted_fail : ¬ (asQuasi low).valid D twisted := by
  intro h
  have e := sat_low.mp h (atom 0) (atom 1) (atom 2)
  simp [graded, readTriple, ord, twParams] at e

@[simp] lemma read_left (n : Norm) (p : TripleOp) (t) (b : D) :
    graded n p (readTriple t) b = z := by
  rcases t with _ | ⟨i,j,k⟩ <;> cases b <;> rfl

@[simp] lemma read_right (n : Norm) (p : TripleOp) (a : D) (t) :
    graded n p a (readTriple t) = z := by
  rcases t with _ | ⟨i,j,k⟩ <;> cases a <;> rfl

@[simp] lemma zero_left (n : Norm) (p : TripleOp) (a : D) :
    graded n p z a = z := read_left n p none a

@[simp] lemma zero_right (n : Norm) (p : TripleOp) (a : D) :
    graded n p a z = z := read_right n p a none

lemma graded_cases (n : Norm) (p : TripleOp) (a b : D) :
    (∃ i j, graded n p a b = pair i j) ∨ (∃ t, graded n p a b = readTriple t) := by
  cases a <;> cases b <;> first
  | exact Or.inr ⟨none, rfl⟩
  | exact Or.inl ⟨_, _, rfl⟩
  | exact Or.inr ⟨_, rfl⟩

lemma threeL (n : Norm) (p : TripleOp) (a b c : D) :
    ∃ t, graded n p (graded n p a b) c = readTriple t := by
  rcases graded_cases n p a b with ⟨i,j,h⟩ | ⟨t,h⟩
  · rw [h]
    cases c <;> first | exact ⟨none, rfl⟩ | exact ⟨_, rfl⟩
  · rw [h, read_left]
    exact ⟨none,rfl⟩

lemma threeR (n : Norm) (p : TripleOp) (a b c : D) :
    ∃ t, graded n p c (graded n p a b) = readTriple t := by
  rcases graded_cases n p a b with ⟨i,j,h⟩ | ⟨t,h⟩
  · rw [h]
    cases c <;> first | exact ⟨none, rfl⟩ | exact ⟨_, rfl⟩
  · rw [h, read_right]
    exact ⟨none,rfl⟩

@[simp] lemma both (n : Norm) (p : TripleOp) (a b c d : D) :
    graded n p (graded n p a b) (graded n p c d) = z := by
  rcases graded_cases n p a b with ⟨i,j,h⟩ | ⟨t,h⟩
  · rcases graded_cases n p c d with ⟨k,l,h'⟩ | ⟨t,h'⟩ <;> rw [h,h']
    · rfl
    · exact read_right _ _ _ _
  · rw [h, read_left]

@[simp] lemma fourLL (n : Norm) (p : TripleOp) (a b c d : D) :
    graded n p (graded n p (graded n p a b) c) d = z := by
  obtain ⟨t,h⟩ := threeL n p a b c
  rw [h, read_left]

@[simp] lemma fourLR (n : Norm) (p : TripleOp) (a b c d : D) :
    graded n p (graded n p c (graded n p a b)) d = z := by
  obtain ⟨t,h⟩ := threeR n p a b c
  rw [h, read_left]

@[simp] lemma fourRL (n : Norm) (p : TripleOp) (a b c d : D) :
    graded n p d (graded n p (graded n p a b) c) = z := by
  obtain ⟨t,h⟩ := threeL n p a b c
  rw [h, read_right]

@[simp] lemma fourRR (n : Norm) (p : TripleOp) (a b c d : D) :
    graded n p d (graded n p c (graded n p a b)) = z := by
  obtain ⟨t,h⟩ := threeR n p a b c
  rw [h, read_right]

def Large (t : Term) : Prop := ∀ n p (v : ℕ → D), Term.eval (graded n p) v t = z

lemma cases_T (t : Term) : (∃ i, t = V i) ∨ ∃ a b, t = B a b := by
  cases t with
  | var i => exact Or.inl ⟨i,rfl⟩
  | op a b => exact Or.inr ⟨a,b,rfl⟩

lemma forms (t : Term) :
    (∃ i, t = V i) ∨ (∃ i j, t = B (V i) (V j)) ∨
      (∃ d i j k, t = tri d i j k) ∨ Large t := by
  rcases cases_T t with ⟨i,rfl⟩ | ⟨a,b,rfl⟩
  · exact Or.inl ⟨i,rfl⟩
  right
  rcases cases_T a with ⟨i,rfl⟩ | ⟨a,b',rfl⟩ <;>
    rcases cases_T b with ⟨j,rfl⟩ | ⟨c,d,rfl⟩
  · exact Or.inl ⟨i,j,rfl⟩
  · right
    rcases cases_T c with ⟨j,rfl⟩ | ⟨e,f,rfl⟩ <;>
      rcases cases_T d with ⟨k,rfl⟩ | ⟨g,h,rfl⟩
    · exact Or.inl ⟨true,j,k,i,rfl⟩
    all_goals exact Or.inr (fun n p v => by simp)
  · right
    rcases cases_T a with ⟨i,rfl⟩ | ⟨e,f,rfl⟩ <;>
      rcases cases_T b' with ⟨k,rfl⟩ | ⟨g,h,rfl⟩
    · exact Or.inl ⟨false,i,k,j,rfl⟩
    all_goals exact Or.inr (fun n p v => by simp)
  · exact Or.inr (Or.inr (fun n p v => by simp))

@[simp] lemma ev_comm_tri (d : Bool) (i j k : ℕ) :
    Term.eval commModel atom (tri d i j k) = triple (sorted i j).1 (sorted i j).2 k := by
  cases d <;> simp [tri, graded, commParams, readTriple]

lemma large_comm {t : Term} (h : Large t) : Term.eval commModel atom t = z := h _ _ _

lemma classify (t s : Term) (h : implies (asQuasi high) (asQuasi (t,s))) :
    t = s ∨
    (∃ i j, t = B (V i) (V j) ∧ s = B (V j) (V i)) ∨
    (∃ d e i j k, t = tri d i j k ∧ (s = tri e i j k ∨ s = tri e j i k)) ∨
    Large t ∧ Large s := by
  have hc := h D commModel (sat_high.mpr commModel_comm)
  have eq := (sat_eq t s).mp hc atom
  clear h hc
  rcases forms t with ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨d,i,j,k,rfl⟩ | ht <;>
    rcases forms s with ⟨i',rfl⟩ | ⟨i',j',rfl⟩ | ⟨e,i',j',k',rfl⟩ | hs
  all_goals simp [graded, large_comm, *] at eq
  · exact Or.inl (by rw [eq])
  · rcases sorted_inj (Prod.ext eq.1 eq.2) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_,_,rfl,rfl⟩)
  · rcases eq with ⟨h₁,h₂,rfl⟩
    rcases sorted_inj (Prod.ext h₁ h₂) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨_,_,_,_,_,rfl,Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨_,_,_,_,_,rfl,Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ht,hs⟩))

lemma nc_swapL (a b c : D) : noncentral (noncentral a b) c = noncentral (noncentral b a) c := by
  cases a <;> cases b <;> cases c <;> simp [graded, ncParams, readTriple, sorted_swap]

lemma nc_swapR (a b c : D) : noncentral c (noncentral a b) = noncentral c (noncentral b a) := by
  cases a <;> cases b <;> cases c <;> simp [graded, ncParams, readTriple, sorted_swap]

lemma tw_swap (a b c : D) : twisted (twisted a b) c = twisted c (twisted b a) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma gap (t s : Term) (h : implies (asQuasi high) (asQuasi (t,s))) :
    implies (asQuasi low) (asQuasi (t,s)) ∨
    ¬ implies (asQuasi (t,s)) (asQuasi low) ∨
    implies (asQuasi (t,s)) (asQuasi high) := by
  rcases classify t s h with rfl | ⟨i,j,rfl,rfl⟩ | ⟨d,e,i,j,k,rfl,he⟩ | ⟨ht,hs⟩
  · exact Or.inl (fun M f _ => (sat_eq _ _).mpr fun _ => rfl)
  · by_cases hij : i = j
    · subst j
      exact Or.inl (fun M f _ => (sat_eq _ _).mpr fun _ => rfl)
    · right; right
      intro M f hp
      apply sat_high.mpr
      intro a b
      have hf := (sat_eq _ _).mp hp (fun k => if k = i then a else b)
      simpa [Ne.symm hij] using hf
  · rcases he with rfl | rfl
    · left
      intro M f hp
      apply (sat_eq _ _).mpr
      intro v
      have hh := sat_low.mp hp (v i) (v j) (v k)
      cases d <;> cases e <;> simp [tri] <;> first | exact hh | exact hh.symm
    · right; left
      intro hf
      cases d <;> cases e
      · apply noncentral_fail (hf D noncentral ?_)
        exact (sat_eq _ _).mpr fun v => by simpa [tri] using nc_swapL (v i) (v j) (v k)
      · apply twisted_fail (hf D twisted ?_)
        exact (sat_eq _ _).mpr fun v => by simpa [tri] using tw_swap (v i) (v j) (v k)
      · apply twisted_fail (hf D twisted ?_)
        exact (sat_eq _ _).mpr fun v => by simpa [tri] using (tw_swap (v j) (v i) (v k)).symm
      · apply noncentral_fail (hf D noncentral ?_)
        exact (sat_eq _ _).mpr fun v => by simpa [tri] using nc_swapR (v i) (v j) (v k)
  · right; left
    intro hf
    apply noncentral_fail (hf D noncentral ?_)
    exact (sat_eq _ _).mpr fun v => (ht _ _ v).trans (hs _ _ v).symm

def flat (r : ℕ → ℕ → Bool) : D → D → D
  | atom i, atom j => if r i j then pair 0 0 else z
  | _, _ => z

lemma flat_out (r : ℕ → ℕ → Bool) (a b : D) : flat r a b = z ∨ flat r a b = pair 0 0 := by
  cases a <;> cases b <;> try exact Or.inl rfl
  simp only [flat]
  split <;> simp

@[simp] lemma flat_left (r : ℕ → ℕ → Bool) (a b c : D) : flat r (flat r a b) c = z := by
  rcases flat_out r a b with h | h <;> rw [h] <;> cases c <;> rfl

@[simp] lemma flat_right (r : ℕ → ℕ → Bool) (a b c : D) : flat r c (flat r a b) = z := by
  rcases flat_out r a b with h | h <;> rw [h] <;> cases c <;> rfl

abbrev good : D → D → D := flat (fun i j => decide (i ≤ j))
abbrev bad : D → D → D := flat (fun i j => decide (i < j))

lemma good_mid : mid.valid D good := by
  apply sat_mid.mpr
  intro x a b y h
  simp only [good, flat_left] at h
  cases x <;> first | (cases y <;> rfl) | simp [flat] at h

lemma good_not_high : ¬ (asQuasi high).valid D good := by
  intro h
  have e := sat_high.mp h (atom 0) (atom 1)
  simp [flat] at e

lemma bad_low : (asQuasi low).valid D bad := by
  apply sat_low.mpr
  simp

lemma bad_not_mid : ¬ mid.valid D bad := by
  intro h
  have e := sat_mid.mp h (atom 0) z z (atom 1) rfl
  simp [flat] at e

end Cover
end OMA.S_mo_480132

open OMA.S_mo_480132 OMA.S_mo_480132.Cover

theorem OMA.solution : type_of% @OMA.S_mo_480132.main := by
  refine ⟨low, high, ⟨?_, ?_⟩, ?_, mid, ⟨mid_low, ?_⟩, ⟨high_mid, ?_⟩⟩
  · intro M f h
    exact mid_low M f (high_mid M f h)
  · intro h
    exact good_not_high (h D good (mid_low D good good_mid))
  · rintro ⟨⟨t,s⟩, h₁, h₂⟩
    rcases gap t s h₂.1 with h | h | h
    · exact h₁.2 h
    · exact h h₁.1
    · exact h₂.2 h
  · intro h
    exact bad_not_mid (h D bad bad_low)
  · intro h
    exact good_not_high (h D good good_mid)