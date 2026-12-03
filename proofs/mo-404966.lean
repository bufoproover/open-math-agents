import OMAStatements.S_mo_404966

namespace OMA.S_mo_404966
open FirstOrder

abbrev F (b : Bool) (α : Type) := (membershipLanguage b).Formula α
abbrev T (b : Bool) (α : Type) := (membershipLanguage b).Term α

def fmMem {b : Bool} {α : Type} (x y : T b α) : F b α :=
  Language.Relations.formula₂ (⟨rfl⟩ : (membershipLanguage b).Relations 2) x y

def fmAll {b : Bool} {α : Type} {n : ℕ} (φ : F b (α ⊕ Fin n)) : F b α :=
  (Language.BoundedFormula.relabel id φ).alls

def fmEx {b : Bool} {α : Type} {n : ℕ} (φ : F b (α ⊕ Fin n)) : F b α :=
  (Language.BoundedFormula.relabel id φ).exs

def fmConj {b : Bool} {α : Type} {n : ℕ} (f : Fin n → F b α) : F b α :=
  ((List.finRange n).map f).foldr (· ⊓ ·) ⊤

abbrev Ev {M : Type*} (R : M → M → Prop) (U : M) {b : Bool} {α : Type}
    (φ : F b α) (v : α → M) : Prop :=
  @Language.Formula.Realize _ _ (membershipStructure b R U) _ φ v

section
variable {M : Type*} {R : M → M → Prop} {U : M} {b : Bool} {α β : Type} {n : ℕ}

lemma evBound (φ : F b (α ⊕ Fin n)) (v : α → M) (p : Fin n → M) :
    @Language.BoundedFormula.Realize _ _ (membershipStructure b R U) _ n
      (Language.BoundedFormula.relabel id φ) v p ↔ Ev R U φ (Sum.elim v p) := by
  letI := membershipStructure b R U
  change (Language.BoundedFormula.relabel id φ).Realize v p ↔ φ.Realize (Sum.elim v p)
  rw [Language.BoundedFormula.realize_relabel, Language.Formula.Realize, iff_iff_eq]
  congr 1
  exact Subsingleton.elim _ _

@[simp] lemma evAll (φ : F b (α ⊕ Fin n)) (v : α → M) :
    Ev R U (fmAll φ) v ↔ ∀ p : Fin n → M, Ev R U φ (Sum.elim v p) := by
  simp only [fmAll, Language.BoundedFormula.realize_alls, evBound]; rfl

@[simp] lemma evEx (φ : F b (α ⊕ Fin n)) (v : α → M) :
    Ev R U (fmEx φ) v ↔ ∃ p : Fin n → M, Ev R U φ (Sum.elim v p) := by
  simp only [fmEx, Language.BoundedFormula.realize_exs, evBound]; rfl

@[simp] lemma evConj (f : Fin n → F b α) (v : α → M) :
    Ev R U (fmConj f) v ↔ ∀ i, Ev R U (f i) v := by
  simp [fmConj, Ev, Language.Formula.Realize]

@[simp] lemma evMem (s t : T b α) (v : α → M) :
    Ev R U (fmMem s t) v ↔ R (@Language.Term.realize _ _ (membershipStructure b R U) _ v s)
      (@Language.Term.realize _ _ (membershipStructure b R U) _ v t) := by
  letI := membershipStructure b R U
  have h := Language.Formula.realize_rel₂
    (R := (⟨rfl⟩ : (membershipLanguage b).Relations 2)) (v := v) (t₁ := s) (t₂ := t)
  exact h.trans Iff.rfl

@[simp] lemma evRelabel (φ : F b α) (f : α → β) (v : β → M) :
    Ev R U (φ.relabel f) v ↔ Ev R U φ (v ∘ f) := by
  letI := membershipStructure b R U
  exact Language.Formula.realize_relabel

end

def fmUP {b : Bool} {α : Type} (a d c : α) : F b α :=
  fmAll (n := 1) <| (fmMem (.var (.inr 0)) (.var (.inl c))).iff
    ((Language.Term.equal (.var (.inr 0)) (.var (.inl a))) ⊔
     (Language.Term.equal (.var (.inr 0)) (.var (.inl d))))

def UP {M : Type*} (R : M → M → Prop) (a d c : M) : Prop :=
  ∀ z, R z c ↔ z = a ∨ z = d

@[simp] lemma evUP {M : Type*} {R : M → M → Prop} {U : M} {b : Bool} {α : Type}
    (a d c : α) (v : α → M) : Ev R U (fmUP (b := b) a d c) v ↔ UP R (v a) (v d) (v c) := by
  simp only [fmUP, evAll, Language.Formula.realize_iff, evMem, Language.Formula.realize_sup,
    Language.Formula.realize_equal, Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr, UP]
  exact ⟨fun h z => h (fun _ => z), fun h p => h (p 0)⟩

def fmPair {b : Bool} {α : Type} (a d c : α) : F b α :=
  fmEx (n := 2) <| fmUP (.inl a) (.inl a) (.inr 0) ⊓
    (fmUP (.inl a) (.inl d) (.inr 1) ⊓ fmUP (.inr 0) (.inr 1) (.inl c))

def Pair {M : Type*} (R : M → M → Prop) (a d c : M) : Prop :=
  ∃ s t, UP R a a s ∧ UP R a d t ∧ UP R s t c

@[simp] lemma evPair {M : Type*} {R : M → M → Prop} {U : M} {b : Bool} {α : Type}
    (a d c : α) (v : α → M) : Ev R U (fmPair (b := b) a d c) v ↔ Pair R (v a) (v d) (v c) := by
  simp only [fmPair, evEx, Language.Formula.realize_inf, evUP, Sum.elim_inl, Sum.elim_inr, Pair]
  exact ⟨fun ⟨p, h⟩ => ⟨p 0, p 1, h⟩, fun ⟨s, t, h⟩ => ⟨![s, t], h⟩⟩

lemma pairInj {M : Type*} {R : M → M → Prop} {a b a' b' c : M}
    (h : Pair R a b c) (h' : Pair R a' b' c) : a = a' ∧ b = b' := by
  rcases h with ⟨s, t, hs, ht, hc⟩
  rcases h' with ⟨s', t', hs', ht', hc'⟩
  have fst : a = a' := by
    rcases (hc s').mp ((hc' s').mpr (Or.inl rfl)) with e | e
    · exact ((hs a').mp (e ▸ (hs' a').mpr (Or.inl rfl))).elim Eq.symm Eq.symm
    · exact ((ht a).mpr (Or.inl rfl) |> fun h => (hs' a).mp (e.symm ▸ h)).elim id id
  subst a'
  have aux {x w : M} (hx : R x w) (hw : R w c) : x = a ∨ x = b := by
    rcases (hc w).mp hw with rfl | rfl
    · exact Or.inl (((hs x).mp hx).elim id id)
    · exact (ht x).mp hx
  have aux' {x w : M} (hx : R x w) (hw : R w c) : x = a ∨ x = b' := by
    rcases (hc' w).mp hw with rfl | rfl
    · exact Or.inl (((hs' x).mp hx).elim id id)
    · exact (ht' x).mp hx
  have hb := aux' ((ht b).mpr (Or.inr rfl)) ((hc t).mpr (Or.inr rfl))
  have hb' := aux ((ht' b').mpr (Or.inr rfl)) ((hc' t').mpr (Or.inr rfl))
  refine ⟨rfl, ?_⟩
  rcases hb with e | e
  · exact hb'.elim (fun e' => e.trans e'.symm) Eq.symm
  · exact e

def fmBad {α : Type} (a d : α) : F false α :=
  (fmEx (n := 1) (fmPair (.inl a) (.inl d) (.inr 0))).not

section
variable {M : Type*} {R : M → M → Prop} {U : M}

@[simp] lemma evBad {α : Type} (a d : α) (v : α → M) :
    Ev R U (fmBad a d) v ↔ ¬ ∃ c, Pair R (v a) (v d) c := by
  simp only [fmBad, Language.Formula.realize_not, evEx, evPair, Sum.elim_inl, Sum.elim_inr]
  exact not_congr ⟨fun ⟨p, h⟩ => ⟨p 0, h⟩, fun ⟨c, h⟩ => ⟨fun _ => c, h⟩⟩

lemma lowNonempty (h : RED R U 0) : ∃ x, R x U := by
  letI := membershipStructure false R U
  obtain ⟨x, hx, _⟩ := h ⊤ Fin.elim0 (fun i => i.elim0)
    ⟨U, Language.Formula.realize_top.mpr trivial⟩
  exact ⟨x, hx⟩

lemma lowUP (ss : SS R U 2) (red : RED R U 2) {a d : M} (ha : R a U) (hd : R d U) :
    ∃ c, R c U ∧ UP R a d c := by
  let f : F false (Unit ⊕ Fin 2) := fmMem (.var (.inr 0)) (.var (.inl ())) ⊓
    fmMem (.var (.inr 1)) (.var (.inl ()))
  have hf (v : M) : Ev R U f (Sum.elim (fun _ => v) ![a, d]) ↔ R a v ∧ R d v := by
    simp [f]
  obtain ⟨w, hw, hw'⟩ := red f ![a, d] (by intro i; fin_cases i <;> assumption)
    ⟨U, (hf U).mpr ⟨ha, hd⟩⟩
  let g : F true (Bool ⊕ Fin 2) :=
    Language.Term.equal (.var (.inl true)) (.var (.inr 0)) ⊔
    Language.Term.equal (.var (.inl true)) (.var (.inr 1))
  obtain ⟨c, hc, hcut⟩ := ss g ![a, d] w hw
  have h (z : M) : R z c ↔ R z w ∧ (z = a ∨ z = d) := by simpa [g] using hcut z
  refine ⟨c, hc, fun z => (h z).trans ⟨And.right, ?_⟩⟩
  rintro (rfl | rfl)
  · exact ⟨((hf w).mp hw').1, Or.inl rfl⟩
  · exact ⟨((hf w).mp hw').2, Or.inr rfl⟩

lemma lowPair (ss : SS R U 2) (red : RED R U 2) {a d : M} (ha : R a U) (hd : R d U) :
    ∃ c, R c U ∧ Pair R a d c := by
  obtain ⟨s, hs, h₁⟩ := lowUP ss red ha ha
  obtain ⟨t, ht, h₂⟩ := lowUP ss red ha hd
  obtain ⟨c, hc, h₃⟩ := lowUP ss red hs ht
  exact ⟨c, hc, s, t, h₁, h₂, h₃⟩

lemma globalPair (h₀ : RED R U 0) (h₁ : RED R U 1)
    (hp : ∀ a d, R a U → R d U → ∃ c, R c U ∧ Pair R a d c) (a d : M) :
    ∃ c, Pair R a d c := by
  classical
  by_contra hn
  let f : F false (Unit ⊕ Fin 0) := fmEx (n := 1) (fmBad (.inl (.inl ())) (.inr 0))
  have hf (v : M) : Ev R U f (Sum.elim (fun _ => v) Fin.elim0) ↔ ∃ b, ¬ ∃ c, Pair R v b c := by
    simp only [f, evEx, evBad, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨p, h⟩ => ⟨p 0, h⟩, fun ⟨b, h⟩ => ⟨fun _ => b, h⟩⟩
  obtain ⟨a', ha', ha_bad⟩ := h₀ f Fin.elim0 (fun i => i.elim0) ⟨a, (hf a).mpr ⟨d, hn⟩⟩
  obtain ⟨d', hd'⟩ := (hf a').mp ha_bad
  let g : F false (Unit ⊕ Fin 1) := fmBad (.inr 0) (.inl ())
  have hg (v : M) : Ev R U g (Sum.elim (fun _ => v) ![a']) ↔ ¬ ∃ c, Pair R a' v c := by
    simp [g]
  obtain ⟨d'', hdu, hdb⟩ := h₁ g ![a'] (by intro i; fin_cases i; exact ha')
    ⟨d', (hg d').mpr hd'⟩
  obtain ⟨c, _, hc⟩ := hp a' d'' ha' hdu
  exact (hg d'').mp hdb ⟨c, hc⟩

end

def Code {M : Type*} (R : M → M → Prop) {n : ℕ} (c : M) (p : Fin n → M) : Prop :=
  ∃ q : Fin (n + 1) → M, q 0 = c ∧ ∀ i : Fin n, Pair R (p i) (q i.succ) (q i.castSucc)

lemma codeExists {M : Type*} {R : M → M → Prop} {S : M → Prop}
    (seed : ∃ x, S x) (step : ∀ a d, S a → S d → ∃ c, S c ∧ Pair R a d c)
    {n : ℕ} (p : Fin n → M) (hp : ∀ i, S (p i)) : ∃ c, S c ∧ Code R c p := by
  induction n with
  | zero =>
    obtain ⟨e, he⟩ := seed
    exact ⟨e, he, fun _ => e, rfl, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨d, hd, q, hq, ht⟩ := ih (p ∘ Fin.succ) (fun i => hp i.succ)
    obtain ⟨c, hc, hpair⟩ := step (p 0) d (hp 0) hd
    refine ⟨c, hc, Fin.cons c q, by simp, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [hq] using hpair
    · simpa only [Fin.castSucc_succ, Fin.cons_succ, Function.comp_apply] using ht j

lemma codeInj {M : Type*} {R : M → M → Prop} {n : ℕ} {c : M} {p p' : Fin n → M}
    (h : Code R c p) (h' : Code R c p') : p = p' := by
  obtain ⟨q, hq, hh⟩ := h
  obtain ⟨q', hq', hh'⟩ := h'
  have eqs : ∀ i, q i = q' i := by
    refine Fin.induction (hq.trans hq'.symm) (fun i e => ?_)
    have h₂ := hh' i
    rw [← e] at h₂
    exact (pairInj (hh i) h₂).2
  funext i
  have h₂ := hh' i
  rw [← eqs i.castSucc] at h₂
  exact (pairInj (hh i) h₂).1

def fmCode {b : Bool} {α : Type} {n : ℕ} (c : α) (p : Fin n → α) : F b α :=
  fmEx (n := n + 1) <|
    Language.Term.equal (.var (.inr 0)) (.var (.inl c)) ⊓
      fmConj (fun i : Fin n => fmPair (.inl (p i)) (.inr i.succ) (.inr i.castSucc))

@[simp] lemma evCode {M : Type*} {R : M → M → Prop} {U : M} {b : Bool} {α : Type}
    {n : ℕ} (c : α) (p : Fin n → α) (v : α → M) :
    Ev R U (fmCode (b := b) c p) v ↔ Code R (v c) (v ∘ p) := by
  simp only [fmCode, evEx, Language.Formula.realize_inf, evConj, Language.Formula.realize_equal,
    Language.Term.realize_var, evPair, Sum.elim_inl, Sum.elim_inr, Code, Function.comp_def]

def compress {b : Bool} {α : Type} {n : ℕ} (φ : F b (α ⊕ Fin n)) : F b (α ⊕ Fin 1) :=
  fmEx <| fmCode (.inl (.inr 0)) Sum.inr ⊓ φ.relabel (Sum.map Sum.inl id)

lemma compressIff {M : Type*} {R : M → M → Prop} {U : M} {b : Bool} {α : Type} {n : ℕ}
    (φ : F b (α ⊕ Fin n)) (v : α → M) {c : M} {p : Fin n → M} (h : Code R c p) :
    Ev R U (compress φ) (Sum.elim v ![c]) ↔ Ev R U φ (Sum.elim v p) := by
  have bridge (q : Fin n → M) :
      Sum.elim (Sum.elim v ![c]) q ∘ Sum.map Sum.inl id = Sum.elim v q := by
    funext i
    cases i <;> rfl
  simp only [compress, evEx, Language.Formula.realize_inf, evCode, evRelabel,
    Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inr, Matrix.cons_val_zero, bridge]
  constructor
  · rintro ⟨q, hq, hφ⟩
    rw [codeInj hq h] at hφ
    exact hφ
  · exact fun hφ => ⟨p, h, hφ⟩

end OMA.S_mo_404966

open OMA.S_mo_404966

theorem OMA.solution : type_of% @OMA.S_mo_404966.main := by
  refine ⟨2, ?_⟩
  intro M R U h n
  have r₀ := (h 0 (by omega)).2
  have r₁ := (h 1 (by omega)).2
  have ss := (h 2 le_rfl).1
  have rr := (h 2 le_rfl).2
  have hp : ∀ a d, R a U → R d U → ∃ c, R c U ∧ Pair R a d c :=
    fun _ _ => lowPair ss rr
  constructor
  · intro φ p x hx
    obtain ⟨c, _, hc⟩ := codeExists (S := fun _ => True) ⟨U, trivial⟩
      (fun a d _ _ => by
        obtain ⟨c, hc⟩ := globalPair r₀ r₁ hp a d
        exact ⟨c, trivial, hc⟩) p (fun _ => trivial)
    obtain ⟨y, hy, hy'⟩ := (h 1 (by omega)).1 (compress φ) ![c] x hx
    exact ⟨y, hy, fun z => (hy' z).trans (and_congr Iff.rfl (compressIff φ _ hc))⟩
  · intro φ p hp' hφ
    obtain ⟨c, hcu, hc⟩ := codeExists (lowNonempty r₀) hp p hp'
    have hev (y : M) := compressIff (U := U) φ (fun _ => y) hc
    obtain ⟨y, hy⟩ := hφ
    obtain ⟨z, hz, hf⟩ := r₁ (compress φ) ![c] (by intro i; fin_cases i; exact hcu)
      ⟨y, (hev y).mpr hy⟩
    exact ⟨z, hz, (hev z).mp hf⟩
