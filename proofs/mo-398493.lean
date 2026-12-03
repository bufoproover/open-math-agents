import OMAStatements.S_mo_398493

namespace OMA.S_mo_398493

abbrev W := Option Bool
abbrev Val := Bool → ℕ
abbrev Env := ℕ → Val

def reach (w u : W) : Prop := w = none ∨ w = u

theorem reach_refl (w : W) : reach w w := Or.inr rfl

theorem reach_trans {w u z : W} (a : reach w u) (b : reach u z) : reach w z := by
  rcases a with a | rfl
  · exact Or.inl a
  · exact b

@[simp] theorem reach_root (u : W) : reach none u := Or.inl rfl
@[simp] theorem reach_leaf (b : Bool) (u : W) : reach (some b) u ↔ some b = u := by simp [reach]

def push {α : Type} (x : α) (e : ℕ → α) : ℕ → α
  | 0 => x
  | n + 1 => e n

@[simp] theorem push_zero {α : Type} (x : α) (e : ℕ → α) : push x e 0 = x := rfl
@[simp] theorem push_succ {α : Type} (x : α) (e : ℕ → α) (n : ℕ) : push x e (n + 1) = e n := rfl

def arFun : (n : ℕ) → arithmeticLanguage.Functions n → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0
  | 1, _, a => a 0 + 1
  | 2, false, a => a 0 + a 1
  | 2, true, a => a 0 * a 1
  | _ + 3, f, _ => Empty.elim f

def ev (e : ℕ → ℕ) : ArithTerm → ℕ
  | .var n => e n
  | .func f ts => arFun _ f (fun i => ev e (ts i))
termination_by structural t => t

def adj (σ : ℕ → ArithTerm) (e : Env) : Env := fun i b => ev (fun j => e j b) (σ i)

@[simp] theorem ev_v (e : ℕ → ℕ) (i : ℕ) : ev e (v i) = e i := rfl
@[simp] theorem ev_zero (e : ℕ → ℕ) : ev e zeroT = 0 := rfl
@[simp] theorem ev_succ (e : ℕ → ℕ) (t : ArithTerm) : ev e (succT t) = ev e t + 1 := rfl
@[simp] theorem ev_add (e : ℕ → ℕ) (s t : ArithTerm) : ev e (addT s t) = ev e s + ev e t := rfl
@[simp] theorem ev_mul (e : ℕ → ℕ) (s t : ArithTerm) : ev e (mulT s t) = ev e s * ev e t := rfl

theorem ev_subst (e : ℕ → ℕ) (t : ArithTerm) (σ : ℕ → ArithTerm) :
    ev e (t.subst σ) = ev (fun i => ev e (σ i)) t := by
  induction t with
  | var i => rfl
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.subst, ev]
    congr 1
    funext i
    exact ih i

theorem ev_relabel (e : ℕ → ℕ) (t : ArithTerm) (σ : ℕ → ℕ) :
    ev e (t.relabel σ) = ev (e ∘ σ) t := by
  induction t with
  | var i => rfl
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.relabel, ev]
    congr 1
    funext i
    exact ih i

theorem formInd {P : Form → Prop} (hb : P botF) (he : ∀ s t, P (eqF s t))
    (ha : ∀ p, P p → P (allF p)) (hx : ∀ p, P p → P (exF p))
    (hi : ∀ p q, P p → P q → P (impF p q)) (hc : ∀ p q, P p → P q → P (andF p q))
    (ho : ∀ p q, P p → P q → P (orF p q)) (p : Form) : P p := by
  induction p with
  | mk k f ih =>
    rcases k with a | (q | c)
    · have hf : f = Empty.elim := funext fun i => nomatch i
      subst f
      rcases a with _ | ⟨s,t⟩
      · exact hb
      · exact he s t
    · have hf : f = fun _ => f () := funext fun ⟨⟩ => rfl
      rw [hf]
      cases q
      · exact hx _ (ih ())
      · exact ha _ (ih ())
    · have hf : f = fun | false => f false | true => f true := funext fun i => by cases i <;> rfl
      rw [hf]
      fin_cases c
      · exact hi _ _ (ih false) (ih true)
      · exact hc _ _ (ih false) (ih true)
      · exact ho _ _ (ih false) (ih true)

-- A pair of naturals is observed in both coordinates at the root and in one at each leaf.
def force (p : Form) : W → Env → Prop :=
  foldForm (α := W → Env → Prop) (fun k ih w e =>
    match k with
    | .inl none => False
    | .inl (some (s, t)) => ∀ b, reach w (some b) → ev (fun i => e i b) s = ev (fun i => e i b) t
    | .inr (.inl true) => ∀ u, reach w u → ∀ x, ih () u (push x e)
    | .inr (.inl false) => ∃ x, ih () w (push x e)
    | .inr (.inr c) => if c = 0 then ∀ u, reach w u → ih false u e → ih true u e
                       else if c = 1 then ih false w e ∧ ih true w e
                       else ih false w e ∨ ih true w e) p

@[simp] theorem fbot (w : W) (e : Env) : force botF w e ↔ False := Iff.rfl
@[simp] theorem feq (s t : ArithTerm) (w : W) (e : Env) : force (eqF s t) w e ↔
    ∀ b, reach w (some b) → ev (fun i => e i b) s = ev (fun i => e i b) t := Iff.rfl
@[simp] theorem fall (p : Form) (w : W) (e : Env) : force (allF p) w e ↔
    ∀ u, reach w u → ∀ x, force p u (push x e) := Iff.rfl
@[simp] theorem fex (p : Form) (w : W) (e : Env) : force (exF p) w e ↔
    ∃ x, force p w (push x e) := Iff.rfl
@[simp] theorem fimp (p q : Form) (w : W) (e : Env) : force (impF p q) w e ↔
    ∀ u, reach w u → force p u e → force q u e := by rfl
@[simp] theorem fand (p q : Form) (w : W) (e : Env) : force (andF p q) w e ↔
    force p w e ∧ force q w e := by rfl
@[simp] theorem fOr (p q : Form) (w : W) (e : Env) : force (orF p q) w e ↔
    force p w e ∨ force q w e := by rfl

@[simp] theorem leafAll (p : Form) (b : Bool) (e : Env) : force (allF p) (some b) e ↔
    ∀ x, force p (some b) (push x e) := by simp
@[simp] theorem leafImp (p q : Form) (b : Bool) (e : Env) : force (impF p q) (some b) e ↔
    (force p (some b) e → force q (some b) e) := by simp
@[simp] theorem leafEq (s t : ArithTerm) (b : Bool) (e : Env) : force (eqF s t) (some b) e ↔
    ev (fun i => e i b) s = ev (fun i => e i b) t := by simp

theorem fmono (p : Form) : ∀ {w u : W}, reach w u → ∀ e : Env, force p w e → force p u e := by
  induction p using formInd with
  | hb => simp
  | he s t => exact fun h e H b hb => H b (reach_trans h hb)
  | ha p ih => exact fun h e H z hz => H z (reach_trans h hz)
  | hx p ih => exact fun h e ⟨x,H⟩ => ⟨x, ih h _ H⟩
  | hi p q ip iq => exact fun h e H z hz => H z (reach_trans h hz)
  | hc p q ip iq => exact fun h e H => ⟨ip h e H.1, iq h e H.2⟩
  | ho p q ip iq => exact fun h e H => Or.imp (ip h e) (iq h e) H

def same (w : W) (e d : Env) : Prop := ∀ b, reach w (some b) → ∀ i, e i b = d i b

theorem same_push {w : W} {e d : Env} {x y : Val} (h : same w e d)
    (hxy : ∀ b, reach w (some b) → x b = y b) : same w (push x e) (push y d) := by
  intro b hb i
  cases i with
  | zero => exact hxy b hb
  | succ i => exact h b hb i

theorem fsame (p : Form) : ∀ (w : W) (e d : Env), same w e d → (force p w e ↔ force p w d) := by
  induction p using formInd with
  | hb => simp
  | he s t =>
    intro w e d h
    simp only [feq]
    apply forall_congr'
    intro b
    apply imp_congr_right
    intro hb
    rw [show (fun i => e i b) = (fun i => d i b) from funext (h b hb)]
  | ha p ih =>
    intro w e d h
    simp only [fall]
    apply forall_congr'
    intro u
    apply imp_congr_right
    intro hu
    exact forall_congr' (fun x => ih u _ _
      (same_push (fun b hb => h b (reach_trans hu hb)) (fun _ _ => rfl)))
  | hx p ih =>
    intro w e d h
    exact exists_congr (fun x => ih w _ _ (same_push h (fun _ _ => rfl)))
  | hi p q ip iq =>
    intro w e d h
    simp only [fimp]
    apply forall_congr'
    intro u
    apply imp_congr_right
    intro hu
    exact imp_congr (ip u e d (fun b hb => h b (reach_trans hu hb)))
      (iq u e d (fun b hb => h b (reach_trans hu hb)))
  | hc p q ip iq => exact fun w e d h => and_congr (ip w e d h) (iq w e d h)
  | ho p q ip iq => exact fun w e d h => or_congr (ip w e d h) (iq w e d h)

theorem adj_lift (σ : ℕ → ArithTerm) (e : Env) (x : Val) :
    adj (liftSub σ) (push x e) = push x (adj σ e) := by
  funext i b
  cases i with
  | zero => rfl
  | succ i =>
    change ev (fun j => push x e j b) ((σ i).relabel Nat.succ) = ev (fun j => e j b) (σ i)
    rw [ev_relabel]
    rfl

@[simp] theorem subBot (σ : ℕ → ArithTerm) : substForm botF σ = botF := rfl
@[simp] theorem subEq (s t : ArithTerm) (σ : ℕ → ArithTerm) : substForm (eqF s t) σ = eqF (s.subst σ) (t.subst σ) := rfl
@[simp] theorem subAll (p : Form) (σ : ℕ → ArithTerm) : substForm (allF p) σ = allF (substForm p (liftSub σ)) := rfl
@[simp] theorem subEx (p : Form) (σ : ℕ → ArithTerm) : substForm (exF p) σ = exF (substForm p (liftSub σ)) := rfl
@[simp] theorem subImp (p q : Form) (σ : ℕ → ArithTerm) : substForm (impF p q) σ = impF (substForm p σ) (substForm q σ) := rfl
@[simp] theorem subAnd (p q : Form) (σ : ℕ → ArithTerm) : substForm (andF p q) σ = andF (substForm p σ) (substForm q σ) := rfl
@[simp] theorem subOr (p q : Form) (σ : ℕ → ArithTerm) : substForm (orF p q) σ = orF (substForm p σ) (substForm q σ) := rfl

theorem fsub (p : Form) : ∀ (σ : ℕ → ArithTerm) (w : W) (e : Env),
    force (substForm p σ) w e ↔ force p w (adj σ e) := by
  induction p using formInd with
  | hb => simp
  | he s t => simp only [subEq, feq, ev_subst, adj, forall_const]
  | ha p ih => simp only [subAll, fall, ih, adj_lift, forall_const]
  | hx p ih => simp only [subEx, fex, ih, adj_lift, forall_const]
  | hi p q ip iq => simp only [subImp, fimp, ip, iq, forall_const]
  | hc p q ip iq => simp only [subAnd, fand, ip, iq, forall_const]
  | ho p q ip iq => simp only [subOr, fOr, ip, iq, forall_const]

@[simp] theorem fshift (p : Form) (w : W) (e : Env) (x : Val) :
    force (shiftForm p) w (push x e) ↔ force p w e := fsub p _ w _

@[simp] theorem finst (p : Form) (t : ArithTerm) (w : W) (e : Env) :
    force (instantiate p t) w e ↔ force p w (push (fun b => ev (fun i => e i b) t) e) := by
  rw [instantiate, fsub]
  have h : adj (fun | 0 => t | i + 1 => v i) e = push (fun b => ev (fun i => e i b) t) e := by
    funext i b
    cases i <;> rfl
  exact Iff.of_eq (congrArg (force p w) h)

-- In the existential case, the two leaf witnesses can be joined into a pair.
theorem freflect (p : Form) : disjunctionFree p → ∀ e : Env,
    (∀ b, force p (some b) e) → force p none e := by
  induction p using formInd with
  | hb => exact fun _ e h => h false
  | he s t => exact fun _ e h b _ => (leafEq s t b e).mp (h b)
  | ha p ih =>
    intro hd e h u hu x
    cases u with
    | none => exact ih hd _ (fun b => (leafAll p b e).mp (h b) x)
    | some b => exact (leafAll p b e).mp (h b) x
  | hx p ih =>
    intro hd e h
    obtain ⟨xf,hf⟩ := (fex p (some false) e).mp (h false)
    obtain ⟨xt,ht⟩ := (fex p (some true) e).mp (h true)
    let x : Val := fun b => if b then xt true else xf false
    refine ⟨x, ih hd _ ?_⟩
    intro b
    have aux (b : Bool) (y : Val) (hy : y b = x b) :
        force p (some b) (push y e) → force p (some b) (push x e) :=
      (fsame p _ _ _ (same_push (fun _ _ _ => rfl) (by simpa using hy))).mp
    cases b
    · exact aux false xf rfl hf
    · exact aux true xt rfl ht
  | hi p q ip iq =>
    intro hd e h u hu hp
    change (0 : Fin 3) ≠ 2 ∧ disjunctionFree p ∧ disjunctionFree q at hd
    cases u with
    | none =>
      exact iq hd.2.2 _ (fun b => (leafImp p q b e).mp (h b) (fmono p (reach_root _) e hp))
    | some b => exact (leafImp p q b e).mp (h b) hp
  | hc p q ip iq =>
    intro hd e h
    change (1 : Fin 3) ≠ 2 ∧ disjunctionFree p ∧ disjunctionFree q at hd
    exact ⟨ip hd.2.1 e (fun b => (h b).1), iq hd.2.2 e (fun b => (h b).2)⟩
  | ho p q ip iq =>
    intro hd
    change (2 : Fin 3) ≠ 2 ∧ disjunctionFree p ∧ disjunctionFree q at hd
    exact (hd.1 rfl).elim

def ctx (Γ : List Form) (w : W) (e : Env) : Prop := ∀ p ∈ Γ, force p w e

def jd (w : W) (Γ : List Form) (p : Form) : Prop := ∀ u, reach w u → ∀ e, ctx Γ u e → force p u e

theorem ctx_mono {Γ : List Form} {w u : W} {e : Env} (h : reach w u) (H : ctx Γ w e) : ctx Γ u e :=
  fun p hp => fmono p h e (H p hp)

theorem ctx_cons {Γ : List Form} {w : W} {e : Env} {p : Form} (hp : force p w e)
    (H : ctx Γ w e) : ctx (p :: Γ) w e := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact H q hq

theorem ctx_shift {Γ : List Form} {w : W} {e : Env} (x : Val) (H : ctx Γ w e) :
    ctx (Γ.map shiftForm) w (push x e) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact (fshift p w e x).mpr (H p hp)

theorem jd_rules (w : W) : logicRules (jd w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun Γ p hp u hu e H => H p hp
  · exact fun Γ p H u hu e G => (H u hu e G).elim
  · exact fun Γ p q H u hu e G z hz hp => H z (reach_trans hu hz) e (ctx_cons hp (ctx_mono hz G))
  · exact fun Γ p q H P u hu e G => H u hu e G u (reach_refl u) (P u hu e G)
  · exact fun Γ p q P Q u hu e G => ⟨P u hu e G, Q u hu e G⟩
  · exact fun Γ p q H u hu e G => (H u hu e G).1
  · exact fun Γ p q H u hu e G => (H u hu e G).2
  · exact fun Γ p q H u hu e G => Or.inl (H u hu e G)
  · exact fun Γ p q H u hu e G => Or.inr (H u hu e G)
  · intro Γ p q r H P Q u hu e G
    exact (H u hu e G).elim (fun hp => P u hu e (ctx_cons hp G)) (fun hq => Q u hu e (ctx_cons hq G))
  · exact fun Γ p H u hu e G z hz x => H z (reach_trans hu hz) (push x e) (ctx_shift x (ctx_mono hz G))
  · exact fun Γ p t H u hu e G => (finst p t u e).mpr (H u hu e G u (reach_refl u) _)
  · exact fun Γ p t H u hu e G => ⟨_, (finst p t u e).mp (H u hu e G)⟩
  · intro Γ p q H Q u hu e G
    obtain ⟨x,hx⟩ := (fex p u e).mp (H u hu e G)
    exact (fshift q u e x).mp (Q u hu (push x e) (ctx_cons hx (ctx_shift x G)))
  · exact fun Γ t u hu e G b hb => rfl
  · intro Γ p s t H P u hu e G
    apply (finst p t u e).mpr
    apply (fsame p u _ _ (same_push (fun _ _ _ => rfl) (H u hu e G))).mp
    exact (finst p s u e).mp (P u hu e G)

theorem sound {T : Set Form} {p : Form} (h : derives T p) (w : W)
    (H : ∀ q ∈ T, ∀ u, reach w u → ∀ e, force q u e) (e : Env) : force p w e :=
  h (jd w) (jd_rules w) (fun Γ q hq u hu e _ => H q hq u hu e) w (reach_refl w) e (by simp [ctx])

theorem fClose (p : Form) (w : W) (h : ∀ u, reach w u → ∀ e, force p u e) (n : ℕ) :
    ∀ u, reach w u → ∀ e, force (closeParams n p) u e := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun u hu e z hz x => ih z (reach_trans hu hz) (push x e)

theorem fLt (w : W) (e : Env) : force (ltF (v 0) (v 1)) w e ↔
    ∀ b, reach w (some b) → e 0 b < e 1 b := by
  change (∃ z : Val, ∀ b, reach w (some b) → e 0 b + (z b + 1) = e 1 b) ↔ _
  constructor
  · rintro ⟨z,hz⟩ b hb
    specialize hz b hb
    omega
  · intro h
    refine ⟨fun b => e 1 b - e 0 b - 1, ?_⟩
    intro b hb
    specialize h b hb
    change e 0 b + (e 1 b - e 0 b - 1 + 1) = e 1 b
    omega

theorem fAtY (p : Form) (w : W) (x y : Val) (e : Env) :
    force (substForm p (fun | 0 => v 0 | i + 1 => v (i + 2))) w (push y (push x e)) ↔
      force p w (push y e) := by
  rw [fsub]
  apply Iff.of_eq
  apply congrArg (force p w)
  funext i b
  cases i <;> rfl

theorem valInd (b : Bool) (P : Val → Prop)
    (h : ∀ x, (∀ y, y b < x b → P y) → P x) (x : Val) : P x :=
  (measure (fun x : Val => x b)).wf.induction x h

theorem fStrong (p : Form) (w : W) (e : Env) : force (strongInduction p) w e := by
  simp only [strongInduction, fimp, fall, fLt, push_zero, push_succ]
  intro u hu step z hz x
  have leaf (b : Bool) (hb : reach u (some b)) (x : Val) : force p (some b) (push x e) := by
    refine valInd b (fun y => force p (some b) (push y e)) ?_ x
    intro a ih
    refine step (some b) hb a (some b) (reach_refl _) ?_
    intro j hj y k hk hy
    have eqj := (reach_leaf b j).mp hj
    subst j
    have eqk := (reach_leaf b k).mp hk
    subst k
    apply (fAtY p (some b) a y e).mpr
    exact ih y (hy b (reach_refl _))
  cases z with
  | some b => exact leaf b hz x
  | none =>
    refine valInd false (fun y => force p none (push y e)) ?_ x
    intro a ih
    refine step none hz a none (reach_refl _) ?_
    intro j hj y k hk hy
    apply (fAtY p k a y e).mpr
    cases k with
    | none => exact ih y (hy false (reach_root _))
    | some b => exact leaf b (reach_trans hz (reach_trans hj hk)) y

theorem fStep (p : Form) (w : W) (x : Val) (e : Env) :
    force (substForm p (fun | 0 => succT (v 0) | i + 1 => v (i + 1))) w (push x e) ↔
      force p w (push (fun b => x b + 1) e) := by
  rw [fsub]
  apply Iff.of_eq
  apply congrArg (force p w)
  funext i b
  cases i <;> rfl

theorem fOrdinary (p : Form) (b : Bool) (e : Env) : force (ordinaryInduction p) (some b) e := by
  simp only [ordinaryInduction, leafImp, fand, finst, ev_zero, leafAll]
  intro h x
  have hNat (n : ℕ) : force p (some b) (push (fun _ => n) e) := by
    induction n with
    | zero => exact h.1
    | succ n ih => exact (fStep p (some b) (fun _ => n) e).mp (h.2 (fun _ => n) ih)
  apply (fsame p (some b) _ _ (same_push (fun _ _ _ => rfl) ?_)).mp (hNat (x b))
  simp

theorem fRobinson (p : Form) (h : p ∈ robinson) (b : Bool) (e : Env) : force p (some b) e := by
  simp only [robinson, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp [negF]
  · simp only [leafAll, leafImp, negF, leafEq, fbot, fex, ev_v, ev_zero, ev_succ, push_zero, push_succ]
    intro x hx
    refine ⟨fun b' => x b' - 1, ?_⟩
    change x b = x b - 1 + 1
    have hne : x b ≠ 0 := hx
    omega
  all_goals simp [Nat.mul_succ, Nat.add_assoc]

theorem fHeyting (p : Form) (h : p ∈ heytingAxioms) (b : Bool) (e : Env) : force p (some b) e := by
  rcases h with h | ⟨n, q, _, rfl⟩
  · exact fRobinson p h b e
  · apply fClose (ordinaryInduction q) (some b) _ n _ (reach_refl _) e
    intro u hu d
    have he := (reach_leaf b u).mp hu
    subst u
    exact fOrdinary q b d

def predBody : Form := orF (eqF (v 0) zeroT) (exF (eqF (v 1) (succT (v 0))))

theorem predScoped : formulaScoped (allF predBody) 0 := by
  simp [predBody, formulaScoped, allF, orF, exF, quantF, binaryF, eqF, foldForm, v, termScoped, zeroT, succT]

theorem tZeroSub (σ : ℕ → ArithTerm) : zeroT.subst σ = zeroT := by
  simp only [zeroT, FirstOrder.Language.Term.subst]
  congr 1
  funext i
  exact Fin.elim0 i

theorem predDerives : derives heytingAxioms (allF predBody) := by
  intro D hr ax
  rcases hr with ⟨_,_,impI,impE,andI,_,_,orI₁,orI₂,_,allI,_,exI,_,eqI,_⟩
  have ind : D [] (ordinaryInduction predBody) :=
    ax [] _ (Or.inr ⟨0, predBody, predScoped, rfl⟩)
  apply impE [] _ _ ind
  apply andI
  · simp only [instantiate, predBody, subOr, subEq, tZeroSub]
    exact orI₁ _ _ _ (eqI _ zeroT)
  · apply allI
    apply impI
    apply orI₂
    apply exI _ _ (v 0)
    exact eqI _ _

theorem predFails (e : Env) : ¬ force (allF predBody) none e := by
  intro H
  let x : Val := fun b => if b then 1 else 0
  have hx := (fall predBody none e).mp H none (reach_root _) x
  change force (orF _ _) none (push x e) at hx
  rcases (fOr _ _ _ _).mp hx with hf | ⟨y,hy⟩
  · have h := (feq _ _ _ _).mp hf true (reach_root _)
    simp [x] at h
  · have h := (feq _ _ _ _).mp hy false (reach_root _)
    simp [x] at h

end OMA.S_mo_398493

open OMA.S_mo_398493

theorem OMA.solution : type_of% @OMA.S_mo_398493.main := by
  rintro ⟨D, _, hD, hEq⟩
  have hForce (p : Form) (hp : p ∈ D) (e : Env) : force p none e := by
    have hm : p ∈ consequences (inductionSchema strongInduction ∪ D) :=
      ⟨(hD p hp).1, fun R _ ax => ax [] p (Or.inr hp)⟩
    rw [hEq] at hm
    apply freflect p (hD p hp).2 e
    intro b
    apply sound hm.2 (some b) _ e
    intro q hq u hu d
    have eq := (reach_leaf b u).mp hu
    subst u
    exact fHeyting q hq b d
  have hm : allF predBody ∈ consequences heytingAxioms := ⟨predScoped, predDerives⟩
  rw [← hEq] at hm
  apply predFails (fun _ _ => 0)
  apply sound hm.2 none _ (fun _ _ => 0)
  intro p hp u hu e
  rcases hp with ⟨n,q,_,rfl⟩ | h
  · exact fClose (strongInduction q) none (fun z _ d => fStrong q z d) n u hu e
  · exact fmono p hu e (hForce p h e)
