import OMAStatements.S_mo_320096

open Set TopologicalSpace OMA.S_mo_320096

namespace OMA.ChoquetLift
variable {G : Type*} [TopologicalSpace G]

structure Below (A : Opens G) where
  op : Opens G
  le : op ≤ A
  ne : (op : Set G).Nonempty

abbrev WeakAdm : Unit → Opens G → Prop := fun _ _ => True
abbrev StrongAdm : G → Opens G → Prop := fun x U => x ∈ U

structure Weak (G : Type*) [TopologicalSpace G] (n : ℕ) where
  u : ℕ → Opens G
  v : ℕ → Opens G
  bound : Opens G
  ne : (bound : Set G).Nonempty
  last_eq : ∀ i, i + 1 = n → bound = v i
  legal : ∀ i, i < n → LegalReply WeakAdm () (u i) (v i)
  nested : ∀ i, i + 1 < n → u (i + 1) ≤ v i

def initial [Group G] : Weak G 0 :=
  ⟨fun _ => ⊤, fun _ => ⊤, ⊤, ⟨1, trivial⟩,
    fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩

def writeAt {X : Type*} (n : ℕ) (x : X) (f : ℕ → X) (i : ℕ) : X :=
  if i = n then x else f i

variable {n : ℕ}

lemma wHistory (s : Weak G n) (C : Below s.bound) :
    LegalHistory WeakAdm (fun _ : Fin (n+1) => ())
      (fun i => writeAt n C.op s.u i.val) (fun i => s.v i.val) := by
  constructor
  · intro i
    by_cases hi : i.val = n
    · exact ⟨by simpa [writeAt, hi] using C.ne, trivial⟩
    · have hlt : i.val < n := by have := i.isLt; omega
      exact ⟨by simpa [writeAt, hi] using (s.legal _ hlt).2.1.mono (s.legal _ hlt).1, trivial⟩
  · intro i
    have hi := i.isLt
    change LegalReply WeakAdm () (writeAt n C.op s.u i.val) (s.v i.val) ∧
      writeAt n C.op s.u (i.val+1) ≤ s.v i.val
    refine ⟨by simpa [writeAt, Nat.ne_of_lt hi] using s.legal _ hi, ?_⟩
    by_cases hj : i.val+1 = n
    · simpa [writeAt, hj, s.last_eq _ hj] using C.le
    · have hlt : i.val+1 < n := by omega
      simpa [writeAt, hj] using s.nested _ hlt

def wReply (σ : Strategy (WeakAdm (G := G))) (s : Weak G n) (C : Below s.bound) : Below C.op := by
  let W := σ n (fun _ => ()) (fun i => writeAt n C.op s.u i.val)
    (fun i => s.v i.val) (wHistory s C)
  have hl : LegalReply WeakAdm () C.op W.val := by
    simpa [writeAt] using W.property
  exact ⟨W.val, hl.1, hl.2.1⟩

def advance (s : Weak G n) (C : Below s.bound) (D : Below C.op) : Weak G (n+1) where
  u := writeAt n C.op s.u
  v := writeAt n D.op s.v
  bound := D.op
  ne := D.ne
  last_eq := by
    intro i hi
    have he : i = n := by omega
    simp [writeAt, he]
  legal := by
    intro i hi
    by_cases he : i = n
    · simpa [writeAt, he] using (show LegalReply WeakAdm () C.op D.op from ⟨D.le, D.ne, trivial⟩)
    · have hlt : i < n := by omega
      simpa [writeAt, he] using s.legal i hlt
  nested := by
    intro i hi
    have hn : i ≠ n := by omega
    by_cases he : i + 1 = n
    · simpa [writeAt, he, hn, s.last_eq _ he] using C.le
    · have hlt : i+1 < n := by omega
      simpa [writeAt, he, hn] using s.nested i hlt

lemma weak_congr (σ : Strategy (WeakAdm (G := G)))
    {U U' : Fin (n+1) → Opens G} {V V' : Fin n → Opens G}
    (hu : U = U') (hv : V = V') (hl : LegalHistory WeakAdm (fun _ => ()) U V)
    (hl' : LegalHistory WeakAdm (fun _ => ()) U' V') :
    (σ n (fun _ => ()) U V hl).val = (σ n (fun _ => ()) U' V' hl').val := by
  subst U'
  subst V'
  rfl

variable [Group G] [IsTopologicalGroup G]

-- The image of the rectangle under (a,b) ↦ a / b.
def spread (A B : Opens G) : Opens G :=
  ⟨⋃ b : (B : Set G), (fun z : G => z * (b : G)) ⁻¹' (A : Set G),
    isOpen_iUnion fun _b => A.isOpen.preimage (continuous_id.mul continuous_const)⟩

lemma mem_spread {A B : Opens G} {x : G} :
    x ∈ spread A B ↔ ∃ b : G, b ∈ B ∧ x * b ∈ A := by
  change x ∈ (⋃ b : (B : Set G), (fun z : G => z * (b : G)) ⁻¹' (A : Set G)) ↔ _
  rw [mem_iUnion]
  exact ⟨fun ⟨b, hb⟩ => ⟨b, b.property, hb⟩, fun ⟨b, hb, hx⟩ => ⟨⟨b, hb⟩, hx⟩⟩

-- After the first weak reply, restrict the second weak move along the fiber of x.
lemma refine_pair {A B U : Opens G} {x : G} (hx : x ∈ spread A B) (hU : x ∈ U)
    (f : (C : Below A) → Below C.op) (g : (D : Below B) → Below D.op) :
    ∃ C D, spread (f C).op (g D).op ≤ U ∧ x ∈ spread (f C).op (g D).op := by
  obtain ⟨b, hb, ha⟩ := mem_spread.mp hx
  let q : G × G → G := fun p => p.1 / p.2
  have cq : Continuous q := by
    simp only [q, div_eq_mul_inv]
    fun_prop
  have hq : (x * b, b) ∈ q ⁻¹' (U : Set G) := by
    change x * b / b ∈ U
    simpa using hU
  obtain ⟨S, T, hSo, hSa, hTo, hTb, hST⟩ :=
    mem_nhds_prod_iff'.mp ((U.isOpen.preimage cq).mem_nhds hq)
  let C : Below A :=
    ⟨⟨(A : Set G) ∩ S ∩ (fun y : G => x⁻¹ * y) ⁻¹' ((B : Set G) ∩ T),
        (A.isOpen.inter hSo).inter ((B.isOpen.inter hTo).preimage (continuous_const.mul continuous_id))⟩,
      fun _ h => h.1.1, ⟨x * b, ⟨⟨ha, hSa⟩, by
        change x⁻¹ * (x * b) ∈ (B : Set G) ∩ T
        simpa using (show b ∈ (B : Set G) ∩ T from ⟨hb, hTb⟩)⟩⟩⟩
  have hl : ∀ a ∈ (f C).op, a ∈ S ∧ x⁻¹ * a ∈ (B : Set G) ∩ T := by
    intro a ha
    have hh := (f C).le ha
    change a ∈ (A : Set G) ∩ S ∧ x⁻¹ * a ∈ (B : Set G) ∩ T at hh
    exact ⟨hh.1.2, hh.2⟩
  obtain ⟨a, haf⟩ := (f C).ne
  let D : Below B :=
    ⟨⟨((B : Set G) ∩ T) ∩ (fun y : G => x * y) ⁻¹' ((f C).op : Set G),
        (B.isOpen.inter hTo).inter ((f C).op.isOpen.preimage (continuous_const.mul continuous_id))⟩,
      fun _ h => h.1.1, ⟨x⁻¹ * a, ⟨(hl a haf).2, by
        change x * (x⁻¹ * a) ∈ (f C).op
        simpa using haf⟩⟩⟩
  refine ⟨C, D, ?_, ?_⟩
  · intro y hy
    obtain ⟨d, hd, hyd⟩ := mem_spread.mp hy
    have hh := hST (show (y * d, d) ∈ S ×ˢ T from ⟨(hl _ hyd).1, ((g D).le hd).1.2⟩)
    change y * d / d ∈ U at hh
    simpa using hh
  · obtain ⟨d, hd⟩ := (g D).ne
    exact mem_spread.mpr ⟨d, hd, ((g D).le hd).2⟩

abbrev Twin (G : Type*) [TopologicalSpace G] (n : ℕ) := Bool → Weak G n

def view (s : Twin G n) : Opens G := spread (s false).bound (s true).bound

def Good (s : Twin G n) (p : G × Opens G) : Prop := p.1 ∈ view s ∧ p.1 ∈ p.2

def next (σ : Strategy (WeakAdm (G := G))) (s : Twin G n)
    (m : ∀ b, Below (s b).bound) : Twin G (n+1) :=
  fun b => advance (s b) (m b) (wReply σ (s b) (m b))

noncomputable def pick (σ : Strategy (WeakAdm (G := G))) (s : Twin G n) (p : G × Opens G) :
    {m : (∀ b, Below (s b).bound) // Good s p →
      view (next σ s m) ≤ p.2 ∧ p.1 ∈ view (next σ s m)} := by
  classical
  apply Classical.choice
  by_cases h : Good s p
  · obtain ⟨C, D, hCD⟩ := refine_pair h.1 h.2 (wReply σ (s false)) (wReply σ (s true))
    let m : ∀ b, Below (s b).bound := fun | false => C | true => D
    exact ⟨⟨m, fun _ => hCD⟩⟩
  · exact ⟨⟨fun b => ⟨_, le_rfl, (s b).ne⟩, fun h' => (h h').elim⟩⟩

noncomputable def run (σ : Strategy (WeakAdm (G := G))) (P : ℕ → G × Opens G) : ∀ k, Twin G k
  | 0 => fun _ => initial
  | k+1 => next σ (run σ P k) (pick σ (run σ P k) (P k)).val

lemma run_congr (σ : Strategy (WeakAdm (G := G))) {P Q : ℕ → G × Opens G}
    (h : ∀ i < n, P i = Q i) : run σ P n = run σ Q n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : run σ P k = run σ Q k := ih (fun i hi => h i (by omega))
    exact congrArg₂ (fun s p => next σ s (pick σ s p).val) hk (h k (Nat.lt_succ_self k))

lemma run_stable (σ : Strategy (WeakAdm (G := G))) (P : ℕ → G × Opens G) (b : Bool)
    {i : ℕ} (h : i < n) : (run σ P (n+1) b).u i = (run σ P n b).u i ∧
      (run σ P (n+1) b).v i = (run σ P n b).v i := by
  simp [run, next, advance, writeAt, Nat.ne_of_lt h]

noncomputable def weakU (σ : Strategy (WeakAdm (G := G))) (P : ℕ → G × Opens G) (b : Bool)
    (i : ℕ) : Opens G := (run σ P (i+1) b).u i

noncomputable def weakV (σ : Strategy (WeakAdm (G := G))) (P : ℕ → G × Opens G) (b : Bool)
    (i : ℕ) : Opens G := (run σ P (i+1) b).v i

lemma run_prefix (σ : Strategy (WeakAdm (G := G))) (P : ℕ → G × Opens G) (b : Bool)
    {i : ℕ} (h : i < n) : (run σ P n b).u i = weakU σ P b i ∧
      (run σ P n b).v i = weakV σ P b i := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases e : i = k
    · subst i
      exact ⟨rfl, rfl⟩
    · obtain ⟨hu, hv⟩ := run_stable σ P b (show i < k by omega)
      rw [hu, hv]
      exact ih (by omega)

lemma weak_wins (σ : Strategy (WeakAdm (G := G))) (hσ : IsWinning WeakAdm σ)
    (P : ℕ → G × Opens G) (b : Bool) : (⋂ i, (weakV σ P b i : Set G)).Nonempty := by
  have hl : ∀ i, LegalReply WeakAdm () (weakU σ P b i) (weakV σ P b i) :=
    fun i => (run σ P (i+1) b).legal i (Nat.lt_succ_self i)
  have hn : ∀ i, weakU σ P b (i+1) ≤ weakV σ P b i := by
    intro i
    have h := (run σ P (i+2) b).nested i (by omega)
    rw [(run_prefix σ P b (show i < i+2 by omega)).2] at h
    exact h
  refine hσ (fun _ => ()) (weakU σ P b) (weakV σ P b)
    (fun i => ⟨(hl i).2.1.mono (hl i).1, trivial⟩) (fun i => ⟨hl i, hn i⟩) ?_
  intro k
  let s := run σ P k
  let m := (pick σ s (P k)).val b
  have hu : (fun i : Fin (k+1) => weakU σ P b i.val) =
      (fun i : Fin (k+1) => writeAt k m.op (s b).u i.val) := by
    funext i
    exact (run_prefix σ P b i.isLt).1.symm
  have hv : (fun i : Fin k => weakV σ P b i.val) =
      (fun i : Fin k => (s b).v i.val) := by
    funext i
    exact (run_prefix σ P b i.isLt).2.symm
  change writeAt k (wReply σ (s b) m).op (s b).v k = _
  rw [writeAt, if_pos rfl]
  exact weak_congr σ hu.symm hv.symm _ _

noncomputable def reply (σ : Strategy (WeakAdm (G := G))) (s : Twin G n) (p : G × Opens G)
    (hx : p.1 ∈ p.2) : {W : Opens G // LegalReply StrongAdm p.1 p.2 W} := by
  classical
  by_cases h : Good s p
  · have H := (pick σ s p).property h
    exact ⟨_, H.1, ⟨p.1, H.2⟩, H.2⟩
  · exact ⟨p.2, le_rfl, ⟨p.1, hx⟩, hx⟩

lemma reply_when (σ : Strategy (WeakAdm (G := G))) (s : Twin G n) (p : G × Opens G)
    (hx : p.1 ∈ p.2) (h : Good s p) :
    (reply σ s p hx).val = view (next σ s (pick σ s p).val) := by
  classical
  simp [reply, h]

def extend (a : Fin (n+1) → G) (U : Fin (n+1) → Opens G) (i : ℕ) : G × Opens G :=
  if h : i < n+1 then (a ⟨i,h⟩, U ⟨i,h⟩) else (1, ⊤)

noncomputable def strong (σ : Strategy (WeakAdm (G := G))) : Strategy (StrongAdm (G := G)) :=
  fun n a U _ h => reply σ (run σ (extend a U) n) (a (Fin.last n), U (Fin.last n)) (h.1 _).2

lemma strong_wins (σ : Strategy (WeakAdm (G := G))) (hσ : IsWinning WeakAdm σ) :
    IsWinning StrongAdm (strong σ) := by
  intro a U V hU hV hfollow
  let P : ℕ → G × Opens G := fun i => (a i, U i)
  have hs : ∀ i, a i ∈ view (run σ P i) → V i = view (run σ P (i+1)) := by
    intro i hi
    let Q := extend (fun j : Fin (i+1) => a j.val) (fun j => U j.val)
    have hrun : run σ Q i = run σ P i :=
      run_congr σ (fun j hj => by simp [Q, extend, show j < i+1 by omega, P])
    have hf := hfollow i
    change V i = (reply σ (run σ Q i) (P i) (hU i).2).val at hf
    rw [hrun, reply_when σ _ _ _ ⟨hi, (hU i).2⟩] at hf
    exact hf
  have he : ∀ i, V i = view (run σ P (i+1)) := by
    intro i
    induction i with
    | zero =>
      apply hs 0
      exact mem_spread.mpr ⟨1, trivial, trivial⟩
    | succ i ih =>
      apply hs (i+1)
      rw [← ih]
      exact (hV i).2 (hU (i+1)).2
  obtain ⟨l, hl⟩ := weak_wins σ hσ P false
  obtain ⟨r, hr⟩ := weak_wins σ hσ P true
  refine ⟨l / r, mem_iInter.mpr (fun i => ?_)⟩
  rw [he i]
  apply mem_spread.mpr
  refine ⟨r, ?_, ?_⟩
  · rw [(run σ P (i+1) true).last_eq i rfl]
    exact mem_iInter.mp hr i
  · rw [(run σ P (i+1) false).last_eq i rfl]
    have hleft : l ∈ (run σ P (i+1) false).v i := mem_iInter.mp hl i
    simpa using hleft

end OMA.ChoquetLift

theorem OMA.solution : type_of% @OMA.S_mo_320096.main := by
  intro G _ _ _ h
  obtain ⟨σ, hσ⟩ := h
  exact ⟨OMA.ChoquetLift.strong σ, OMA.ChoquetLift.strong_wins σ hσ⟩
