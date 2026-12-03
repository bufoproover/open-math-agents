import OMAStatements.S_mo_427135

namespace OMA.S_mo_427135
open Filter

@[simp] theorem evOf {V A : Type} (op : A → A → A) (f : V → A) (x : V) :
    evalTerm op f (FreeMagma.of x) = f x := rfl
@[simp] theorem evMul {V A : Type} (op : A → A → A) (f : V → A) (a b : FreeMagma V) :
    evalTerm op f (a * b) = op (evalTerm op f a) (evalTerm op f b) := rfl
@[simp] theorem labelsOf {V : Type} (x : V) : leafLabels (FreeMagma.of x) = [x] := rfl
@[simp] theorem labelsMul {V : Type} (a b : FreeMagma V) :
    leafLabels (a * b) = leafLabels a ++ leafLabels b := rfl
@[simp] theorem eraseOf (x : ℕ × ℕ) : eraseTags (FreeMagma.of x) = FreeMagma.of x.1 := rfl
@[simp] theorem eraseMul (a b : FreeMagma (ℕ × ℕ)) : eraseTags (a * b) = eraseTags a * eraseTags b := rfl

theorem evHom {V A B : Type} {op : A → A → A} {oq : B → B → B}
    (h : A → B) (hh : ∀ a b, h (op a b) = oq (h a) (h b)) (f : V → A) (t : FreeMagma V) :
    h (evalTerm op f t) = evalTerm oq (fun x => h (f x)) t := by
  induction t with
  | ih1 x => rfl
  | ih2 a b ha hb => simp only [evMul, hh, ha, hb]

theorem evErase {A : Type} (op : A → A → A) (f : ℕ → A) (u : FreeMagma (ℕ × ℕ)) :
    evalTerm op f (eraseTags u) = evalTerm op (fun x => f x.1) u := by
  induction u with
  | ih1 x => rfl
  | ih2 a b ha hb => simp only [eraseMul, evMul, ha, hb]

theorem evAgree {V A : Type} (op : A → A → A) (t : FreeMagma V) {f g : V → A}
    (h : ∀ x ∈ leafLabels t, f x = g x) : evalTerm op f t = evalTerm op g t := by
  induction t with
  | ih1 x => exact h x (by simp)
  | ih2 a b ha hb =>
    simp only [labelsMul, List.mem_append] at h
    rw [evMul, evMul, ha (fun x hx => h x (Or.inl hx)), hb (fun x hx => h x (Or.inr hx))]

theorem evtBind {A B : Type} (u : Ultrafilter A) (m : A → Ultrafilter B) (P : B → Prop) :
    (∀ᶠ x in (↑(u.bind m) : Filter B), P x) ↔ ∀ᶠ x in (↑u : Filter A), ∀ᶠ y in (↑(m x) : Filter B), P y := by
  apply Filter.mem_bind'

theorem evtMap {A B : Type} (u : Ultrafilter A) (f : A → B) (P : B → Prop) :
    (∀ᶠ x in (↑(u.map f) : Filter B), P x) ↔ ∀ᶠ x in (↑u : Filter A), P (f x) := Iff.rfl

theorem evtCongr {A : Type} (u : Ultrafilter A) {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    (∀ᶠ a in (↑u : Filter A), P a) ↔ ∀ᶠ a in (↑u : Filter A), Q a :=
  ⟨fun hp => hp.mono fun a => (h a).mp, fun hq => hq.mono fun a => (h a).mpr⟩

abbrev Tagged := FreeMagma (ℕ × ℕ)
def tagGood (u : Tagged) : Prop := (leafLabels u).Pairwise (fun x y => y.2 < x.2)

def tagRange (op : ℕ → ℕ → ℕ) (f : ℕ × ℕ → ℕ) (t : FreeMagma ℕ) (n z : ℕ) : Prop :=
  ∃ u : Tagged, eraseTags u = t ∧ tagGood u ∧ (∀ x ∈ leafLabels u, n < x.2) ∧ evalTerm op f u = z

theorem tagSupport (U : Ultrafilter ℕ) (hU : ∀ n : ℕ, ∀ᶠ k in (↑U : Filter ℕ), n < k)
    (op : ℕ → ℕ → ℕ) (f : ℕ × ℕ → ℕ) (t : FreeMagma ℕ) (n : ℕ) :
    ∀ᶠ z in (↑(evalTerm (liftOp op) (fun x => U.map (fun k => f (x,k))) t) : Filter ℕ),
      tagRange op f t n z := by
  induction t generalizing n with
  | ih1 x =>
    rw [evOf, evtMap]
    exact (hU n).mono fun k hk => ⟨FreeMagma.of (x,k), rfl, by simp [tagGood], by simpa, rfl⟩
  | ih2 a b ha hb =>
    rw [evMul, liftOp, evtBind]
    apply (hb n).mono
    intro y hy
    rcases hy with ⟨v, hv, hvp, hvn, hve⟩
    rw [evtMap]
    let bound : ℕ := max n (((leafLabels v).map Prod.snd).foldr max 0)
    apply (ha bound).mono
    intro x hx
    rcases hx with ⟨u, hu, hup, hun, hue⟩
    refine ⟨u * v, by simp [hu, hv], ?_, ?_, by simp [hue, hve]⟩
    · simp only [tagGood, labelsMul, List.pairwise_append] at hup hvp ⊢
      refine ⟨hup, hvp, ?_⟩
      intro i hi j hj
      have hj' := List.le_max_of_le' 0 (List.mem_map_of_mem (f := Prod.snd) hj) le_rfl
      exact lt_of_le_of_lt (hj'.trans (le_max_right _ _)) (hun i hi)
    · intro i hi
      simp only [labelsMul, List.mem_append] at hi
      rcases hi with hi | hi
      · exact lt_of_le_of_lt (le_max_left _ _) (hun i hi)
      · exact hvn i hi

def semanticRel (s t : FreeMagma ℕ) (u v : Tagged) : Prop :=
  ∀ op : ℕ → ℕ → ℕ, Holds op s t → Holds op u v

def semanticSetoid (s t : FreeMagma ℕ) : Setoid Tagged where
  r := semanticRel s t
  iseqv := ⟨fun _ _ _ _ => rfl, fun h op hop g => (h op hop g).symm,
    fun h₁ h₂ op hop g => (h₁ op hop g).trans (h₂ op hop g)⟩

abbrev Sem (s t : FreeMagma ℕ) := Quotient (semanticSetoid s t)

def semMk {s t : FreeMagma ℕ} (u : Tagged) : Sem s t := Quotient.mk _ u

def semOp {s t : FreeMagma ℕ} : Sem s t → Sem s t → Sem s t :=
  Quotient.map₂ (· * ·) (by
    intro a a' ha b b' hb op hop g
    simp only [evMul, ha op hop g, hb op hop g])

theorem semHolds (s t : FreeMagma ℕ) : Holds (@semOp s t) s t := by
  intro g
  let r : ℕ → Tagged := fun x => (g x).out
  have hr : (fun x => semMk (r x)) = g := funext fun x => Quotient.out_eq (g x)
  have he (w : FreeMagma ℕ) :
      semMk (evalTerm (· * ·) r w) = evalTerm (@semOp s t) g w := by
    rw [← hr]
    exact evHom semMk (fun _ _ => rfl) r w
  rw [← he s, ← he t]
  apply Quotient.sound
  intro op hop f
  rw [evHom (evalTerm op f) (evMul op f) r s,
    evHom (evalTerm op f) (evMul op f) r t]
  exact hop _

def magCode : Tagged → ℕ
  | .of x => Nat.pair 0 (Nat.pair x.1 x.2)
  | .mul a b => Nat.pair 1 (Nat.pair (magCode a) (magCode b))

instance : Countable Tagged := by
  apply Function.Injective.countable (f := magCode)
  intro a
  induction a with
  | of x =>
    intro b h
    cases b with
    | of y =>
      simp only [magCode, Nat.pair_eq_pair] at h
      have he : x = y := Prod.ext h.2.1 h.2.2
      rw [he]
    | mul b c => simp [magCode, Nat.pair_eq_pair] at h
  | mul a b ha hb =>
    intro c h
    cases c with
    | of x => simp [magCode, Nat.pair_eq_pair] at h
    | mul c d =>
      simp only [magCode, Nat.pair_eq_pair] at h
      rw [ha h.2.1, hb h.2.2]

theorem semInfinite {s t : FreeMagma ℕ} {op : ℕ → ℕ → ℕ} (hop : Holds op s t) : Infinite (Sem s t) := by
  apply Infinite.of_injective (f := fun n : ℕ => @semMk s t (FreeMagma.of (n,0)))
  intro a b hab
  exact (Quotient.exact hab : semanticRel s t _ _) op hop Prod.fst

theorem betaNec (s t : FreeMagma ℕ)
    (h : ∀ op : ℕ → ℕ → ℕ, Holds op s t → Holds (liftOp op) s t) :
    ∃ u v : Tagged, eraseTags u = s ∧ eraseTags v = t ∧ tagGood u ∧ tagGood v ∧ semanticRel s t u v := by
  classical
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (atTop : Filter ℕ)
  have htail (n : ℕ) : ∀ᶠ k in (↑U : Filter ℕ), n < k := hU (eventually_gt_atTop n)
  by_cases hex : ∃ op : ℕ → ℕ → ℕ, Holds op s t
  · obtain ⟨op₀, hop₀⟩ := hex
    let : Infinite (Sem s t) := semInfinite hop₀
    let e : Sem s t ≃ ℕ := Classical.choice (inferInstance : Nonempty (Sem s t ≃ ℕ))
    let op : ℕ → ℕ → ℕ := fun a b => e (semOp (e.symm a) (e.symm b))
    have he : ∀ a b, e (@semOp s t a b) = op (e a) (e b) := by simp [op]
    have hop : Holds op s t := by
      intro g
      have ee (w : FreeMagma ℕ) : e (evalTerm (@semOp s t) (fun x => e.symm (g x)) w) = evalTerm op g w := by
        simpa using evHom e he (fun x => e.symm (g x)) w
      rw [← ee s, ← ee t, semHolds s t _]
    let f : ℕ × ℕ → ℕ := fun x => e (semMk (FreeMagma.of x))
    have hf (u : Tagged) : e (semMk u) = evalTerm op f u := by
      induction u with
      | of x => rfl
      | mul a b ha hb =>
        change e (semOp (semMk a) (semMk b)) = op (evalTerm op f a) (evalTerm op f b)
        rw [he, ha, hb]
    have hs := tagSupport U htail op f s 0
    have ht := tagSupport U htail op f t 0
    rw [← h op hop (fun x => U.map (fun k => f (x,k)))] at ht
    obtain ⟨z, ⟨u, hu, hup, _, hue⟩, ⟨v, hv, hvp, _, hve⟩⟩ := (hs.and ht).exists
    refine ⟨u, v, hu, hv, hup, hvp, Quotient.exact (e.injective ?_)⟩
    change e (semMk u) = e (semMk v)
    rw [hf, hf, hue, hve]
  · obtain ⟨_, u, hu, hup, _, _⟩ := (tagSupport U htail (fun a _ => a) Prod.fst s 0).exists
    obtain ⟨_, v, hv, hvp, _, _⟩ := (tagSupport U htail (fun a _ => a) Prod.fst t 0).exists
    exact ⟨u, v, hu, hv, hup, hvp, fun op hop => (hex ⟨op, hop⟩).elim⟩

def qList {V : Type} [DecidableEq V] (w : V → Ultrafilter ℕ) :
    List V → (V → ℕ) → ((V → ℕ) → Prop) → Prop
  | [], f, P => P f
  | x :: xs, f, P => ∀ᶠ a in (↑(w x) : Filter ℕ), qList w xs (Function.update f x a) P

theorem qListAppend {V : Type} [DecidableEq V] (w : V → Ultrafilter ℕ) (l m : List V)
    (f : V → ℕ) (P : (V → ℕ) → Prop) :
    qList w (l ++ m) f P ↔ qList w l f (fun g => qList w m g P) := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, qList]
    exact evtCongr (w x) (fun a => ih (Function.update f x a))

theorem qListCongr {V : Type} [DecidableEq V] (w : V → Ultrafilter ℕ) (l : List V)
    (f : V → ℕ) (P Q : (V → ℕ) → Prop)
    (h : ∀ g, (∀ x, x ∉ l → g x = f x) → (P g ↔ Q g)) :
    qList w l f P ↔ qList w l f Q := by
  induction l generalizing f with
  | nil => exact h f (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [qList]
    apply evtCongr
    intro a
    apply ih
    intro g hg
    apply h
    intro y hy
    simp only [List.mem_cons, not_or] at hy
    rw [hg y hy.2, Function.update_of_ne hy.1]

theorem qListAgree {V : Type} [DecidableEq V] (w : V → Ultrafilter ℕ) (l : List V)
    {f g : V → ℕ} (P : (V → ℕ) → Prop) (S : V → Prop)
    (hP : ∀ f g, (∀ x, S x → f x = g x) → (P f ↔ P g))
    (h : ∀ x, S x → f x = g x) : qList w l f P ↔ qList w l g P := by
  induction l generalizing f g with
  | nil => exact hP _ _ h
  | cons x xs ih =>
    simp only [qList]
    apply evtCongr
    intro a
    apply ih
    intro y hy
    by_cases he : y = x
    · subst y; simp
    · simp [Function.update_of_ne he, h y hy]

theorem qListFilter {V : Type} [DecidableEq V] (w : V → Ultrafilter ℕ) (l : List V)
    (f : V → ℕ) (P : (V → ℕ) → Prop) (S : V → Prop) [DecidablePred S]
    (hP : ∀ f g, (∀ x, S x → f x = g x) → (P f ↔ P g)) :
    qList w l f P ↔ qList w (l.filter (fun x => decide (S x))) f P := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : S x
    · simpa only [List.filter_cons, decide_eq_true_eq, if_pos hx, qList] using
        (evtCongr (w x) (fun a => ih (Function.update f x a)))
    · simp only [List.filter_cons, decide_eq_true_eq, if_neg hx, qList]
      rw [← ih f]
      refine (evtCongr (w x) (fun a => qListAgree w xs P S hP ?_)).trans eventually_const
      intro y hy
      have hne : y ≠ x := by intro he; subst y; exact hx hy
      exact Function.update_of_ne hne a f

theorem evtEvalList {V : Type} [DecidableEq V] (op : ℕ → ℕ → ℕ) (w : V → Ultrafilter ℕ)
    (t : FreeMagma V) (ht : (leafLabels t).Nodup) (f : V → ℕ) (P : ℕ → Prop) :
    (∀ᶠ a in (↑(evalTerm (liftOp op) w t) : Filter ℕ), P a) ↔
    qList w (leafLabels t).reverse f (fun g => P (evalTerm op g t)) := by
  induction t generalizing f P with
  | ih1 x => simp [qList]
  | ih2 a b ha hb =>
    simp only [labelsMul, List.nodup_append] at ht
    rcases ht with ⟨hna, hnb, hd⟩
    simp only [evMul, liftOp, evtBind, evtMap, labelsMul, List.reverse_append]
    rw [qListAppend, hb hnb]
    apply qListCongr
    intro g _
    rw [ha hna]
    apply qListCongr
    intro k hk
    have he : evalTerm op k b = evalTerm op g b := by
      apply evAgree
      intro x hx
      apply hk
      simpa using (fun hax => (hd x hax x hx) rfl : x ∉ leafLabels a)
    rw [he]

def lexKey (x : ℕ × ℕ) : ℕ ×ₗ ℕ := toLex x.swap
def lexUnkey (x : ℕ ×ₗ ℕ) : ℕ × ℕ := (ofLex x).swap

@[simp] theorem keyUnkey (x : ℕ ×ₗ ℕ) : lexKey (lexUnkey x) = x := by cases x; rfl
@[simp] theorem unkeyKey (x : ℕ × ℕ) : lexUnkey (lexKey x) = x := by cases x; rfl

def commonList (F : Finset (ℕ ×ₗ ℕ)) : List (ℕ × ℕ) := (F.sort (· ≤ ·)).map lexUnkey

theorem commonFilter (F : Finset (ℕ ×ₗ ℕ)) (t : Tagged) (ht : tagGood t)
    (hF : ∀ x ∈ leafLabels t, lexKey x ∈ F) :
    (commonList F).filter (fun x => decide (x ∈ leafLabels t)) = (leafLabels t).reverse := by
  change (leafLabels t).Pairwise (fun x y => y.2 < x.2) at ht
  let L := commonList F
  let M := L.filter (fun x => decide (x ∈ leafLabels t))
  change M = _
  have hp : L.Pairwise (fun a b => lexKey a < lexKey b) := by
    change ((F.sort (· ≤ ·)).map lexUnkey).Pairwise _
    rw [List.pairwise_map]
    simpa only [keyUnkey] using F.sortedLT_sort.pairwise
  have ht' : (leafLabels t).reverse.Pairwise (fun a b => lexKey a < lexKey b) := by
    rw [List.pairwise_reverse]
    apply ht.imp
    intro a b h
    change (toLex b.swap : ℕ ×ₗ ℕ) < toLex a.swap
    exact Prod.Lex.left _ _ h
  have hm (x : ℕ × ℕ) : x ∈ L ↔ lexKey x ∈ F := by
    change x ∈ (F.sort (· ≤ ·)).map lexUnkey ↔ lexKey x ∈ F
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa only [keyUnkey, Finset.mem_sort] using ha
    · intro hx
      exact ⟨lexKey x, by simpa only [Finset.mem_sort] using hx, unkeyKey x⟩
  have hmem (x : ℕ × ℕ) : x ∈ M ↔ x ∈ (leafLabels t).reverse := by
    simp only [M, List.mem_filter, List.mem_reverse, decide_eq_true_eq, hm]
    exact ⟨And.right, fun hx => ⟨hF x hx, hx⟩⟩
  have hp' : (M.map lexKey).Pairwise (· < ·) :=
    List.pairwise_map.mpr (hp.sublist List.filter_sublist)
  have ht'' : ((leafLabels t).reverse.map lexKey).Pairwise (· < ·) := List.pairwise_map.mpr ht'
  have he := hp'.eq_of_mem_iff ht'' (fun a => by simp only [List.mem_map, hmem])
  simpa [List.map_map, Function.comp_def] using congrArg (List.map lexUnkey) he

theorem evtEvalCommon (op : ℕ → ℕ → ℕ) (w : ℕ × ℕ → Ultrafilter ℕ) (F : Finset (ℕ ×ₗ ℕ))
    (t : Tagged) (ht : tagGood t) (hF : ∀ x ∈ leafLabels t, lexKey x ∈ F) (P : ℕ → Prop) :
    (∀ᶠ a in (↑(evalTerm (liftOp op) w t) : Filter ℕ), P a) ↔
    qList w (commonList F) (fun _ => 0) (fun g => P (evalTerm op g t)) := by
  change (leafLabels t).Pairwise (fun x y => y.2 < x.2) at ht
  have hn : (leafLabels t).Nodup := by
    apply ht.imp
    intro a b hab he
    subst b
    exact (lt_irrefl _) hab
  rw [evtEvalList op w t hn, ← commonFilter F t ht hF]
  symm
  apply qListFilter
  intro f g hfg
  rw [evAgree op t hfg]

theorem betaSuff (op : ℕ → ℕ → ℕ) (u v : Tagged) (hu : tagGood u) (hv : tagGood v)
    (h : Holds op u v) : Holds (liftOp op) u v := by
  intro w
  let F := ((leafLabels u).map lexKey).toFinset ∪ ((leafLabels v).map lexKey).toFinset
  have hFu (x : ℕ × ℕ) (hx : x ∈ leafLabels u) : lexKey x ∈ F := by
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  have hFv (x : ℕ × ℕ) (hx : x ∈ leafLabels v) : lexKey x ∈ F := by
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  apply Ultrafilter.ext
  intro S
  change (∀ᶠ a in (↑(evalTerm (liftOp op) w u) : Filter ℕ), a ∈ S) ↔
    (∀ᶠ a in (↑(evalTerm (liftOp op) w v) : Filter ℕ), a ∈ S)
  rw [evtEvalCommon op w F u hu hFu, evtEvalCommon op w F v hv hFv]
  exact qListCongr _ _ _ _ _ (fun g _ => by rw [h g])

end OMA.S_mo_427135

open OMA.S_mo_427135 in
theorem OMA.solution : type_of% @OMA.S_mo_427135.main := by
  intro s t
  constructor
  · exact betaNec s t
  · rintro ⟨u, v, hu, hv, hup, hvp, he⟩ op hop w
    rw [← hu, ← hv, evErase, evErase]
    exact betaSuff op u v hup hvp (he op hop) _
