import OMAStatements.S_mo_200762

namespace OMA.S_mo_200762
open scoped BigOperators
open Finset

abbrev Letter (n : ℕ) := Fin n × Bool
def flip {n : ℕ} (a : Letter n) : Letter n := (a.1, !a.2)
@[simp] lemma flip_flip {n : ℕ} (a : Letter n) : flip (flip a) = a := by cases a; simp [flip]
lemma cardLetters (n : ℕ) : Nat.card (Letter n) = 2*n := by rw [Nat.card_prod]; simp [Nat.mul_comm]
abbrev Returns (n N : ℕ) := {t : Word n // FreeGroup.mk t = 1 ∧ t.length = 2*N}

-- A binary tree describes an ordered forest: the left subtree gives the
-- children of the first root, and the right subtree gives the remaining roots.
abbrev TreeN (n : ℕ) := BinaryTree (Letter n)
abbrev Pending (n : ℕ) := List (Letter n × TreeN n)
abbrev State (n : ℕ) := TreeN n × Pending n

def enc {n : ℕ} : TreeN n → Word n
  | .nil => []
  | .node a l r => flip a :: enc l ++ a :: enc r

def goodTree {n : ℕ} (p : Option (Letter n)) : TreeN n → Prop
  | .nil => True
  | .node a l r => some a ≠ p ∧ goodTree (some (flip a)) l ∧ goodTree p r

def forbid {n : ℕ} (p : Pending n) : Option (Letter n) := p.head?.map (fun af => flip af.1)

def goodState {n : ℕ} : TreeN n → Pending n → Prop
  | F, [] => goodTree none F
  | F, (a,G)::p => goodTree (some (flip a)) F ∧ some a ≠ forbid p ∧ goodState G p

def update {n : ℕ} (a : Letter n) (s : State n) : State n :=
  match s.2 with
  | [] => (.nil, [(a,s.1)])
  | (b,F)::r => if a = flip b then (.node b s.1 F, r) else (.nil, (a,s.1)::s.2)

def scan {n : ℕ} (w : Word n) (s : State n) : State n := w.foldr update s

def stateWord {n : ℕ} (s : State n) : Word n := enc s.1 ++ s.2.flatMap (fun af => af.1 :: enc af.2)

lemma update_word {n : ℕ} (a : Letter n) (s : State n) : stateWord (update a s) = a :: stateWord s := by
  obtain ⟨F, p⟩ := s
  cases p with
  | nil => simp [update, stateWord, enc]
  | cons x p =>
    rcases x with ⟨b,G⟩
    by_cases h : a = flip b <;> simp [update, h, stateWord, enc, List.append_assoc]

lemma scan_word {n : ℕ} (w : Word n) : stateWord (scan w (.nil, [])) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => change stateWord (update a (scan w (.nil, []))) = a :: w; rw [update_word, ih]

lemma good_update {n : ℕ} (a : Letter n) (s : State n) (h : goodState s.1 s.2) :
    goodState (update a s).1 (update a s).2 := by
  obtain ⟨F, p⟩ := s
  cases p with
  | nil => simpa [update, goodState, goodTree, forbid] using h
  | cons x p =>
    rcases x with ⟨b,G⟩
    change goodTree (some (flip b)) F ∧ some b ≠ forbid p ∧ goodState G p at h
    by_cases he : a = flip b
    · simp only [update, he, ↓reduceIte]
      cases p with
      | nil => exact ⟨h.2.1,h.1,h.2.2⟩
      | cons x xs =>
        rcases x with ⟨c,H⟩
        exact ⟨⟨h.2.1,h.1,h.2.2.1⟩, h.2.2.2⟩
    · rw [show update a (F,(b,G)::p) = (.nil,(a,F)::(b,G)::p) by simp [update,he]]
      exact ⟨trivial, (fun e => he (Option.some.inj e)), h⟩

lemma scan_good {n : ℕ} (w : Word n) :
    goodState (scan w (.nil, [])).1 (scan w (.nil, [])).2 := by
  induction w with
  | nil => trivial
  | cons a w ih => exact good_update a _ ih

lemma scan_reduce {n : ℕ} (w : Word n) : FreeGroup.reduce w = (scan w (.nil, [])).2.map Prod.fst := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [FreeGroup.reduce.cons, ih]
    change _ = (update a (scan w (.nil, []))).2.map Prod.fst
    generalize (scan w (.nil, [])) = s
    obtain ⟨F, p⟩ := s
    cases p with
    | nil => rfl
    | cons x p =>
      rcases x with ⟨b,G⟩
      have he : (a.1 = b.1 ∧ a.2 = !b.2) ↔ a = flip b := by simp [flip, Prod.ext_iff]
      change (if a.1 = b.1 ∧ a.2 = !b.2 then p.map Prod.fst else a :: b :: p.map Prod.fst) =
        (if a = flip b then ((.node b F G,p) : State n) else (.nil,(a,F)::(b,G)::p)).2.map Prod.fst
      by_cases h : a = flip b
      · simp only [if_pos h, if_pos (he.mpr h)]
      · simp only [if_neg h, if_neg (fun hh => h (he.mp hh)), List.map_cons]

def graft {n : ℕ} : TreeN n → TreeN n → TreeN n
  | .nil, F => F
  | .node a l r, F => .node a l (graft r F)

@[simp] lemma graft_nil {n : ℕ} (t : TreeN n) : graft t .nil = t := by
  induction t <;> simp [graft, *]

lemma update_push {n : ℕ} (a : Letter n) (F : TreeN n) (p : Pending n)
    (h : some a ≠ forbid p) : update a (F,p) = (.nil,(a,F)::p) := by
  cases p with
  | nil => rfl
  | cons x p =>
    rcases x with ⟨b,G⟩
    simp [forbid] at h
    simp [update, h]

lemma scan_enc {n : ℕ} (t : TreeN n) (F : TreeN n) (p : Pending n)
    (h : goodTree (forbid p) t) : scan (enc t) (F,p) = (graft t F,p) := by
  induction t generalizing F p with
  | nil => rfl
  | node a l r il ir =>
    obtain ⟨ha,hl,hr⟩ := h
    change update (flip a) (scan (enc l ++ a :: enc r) (F,p)) = _
    rw [show ∀ (x y : Word n) (s : State n), scan (x ++ y) s = scan x (scan y s) from fun x y s => List.foldr_append]
    change update (flip a) (scan (enc l) (update a (scan (enc r) (F,p)))) = _
    rw [ir F p hr, update_push _ _ _ ha, il .nil ((a,graft r F)::p) hl, graft_nil]
    simp [update, graft]

@[simp] lemma enc_length {n : ℕ} (t : TreeN n) : (enc t).length = 2*t.numNodes := by
  induction t <;> simp [enc, BinaryTree.numNodes, *] <;> omega

abbrev Forest (n : ℕ) (p : Option (Letter n)) (N : ℕ) := {t : TreeN n // goodTree p t ∧ t.numNodes = N}

lemma mk_iff_reduce {n : ℕ} (w : Word n) : FreeGroup.mk w = 1 ↔ FreeGroup.reduce w = [] := by
  rw [← FreeGroup.toWord_inj, FreeGroup.toWord_mk, FreeGroup.toWord_one]

noncomputable def forestEquiv (n N : ℕ) : Forest n none N ≃ Returns n N := by
  refine Equiv.ofBijective (fun t => ⟨enc t.val, ?_, by simp [t.property.2]⟩) ?_
  · rw [mk_iff_reduce, scan_reduce, scan_enc _ .nil [] t.property.1]
    rfl
  · constructor
    · intro s t ht
      have he : enc s.val = enc t.val := congrArg Subtype.val ht
      have h := congrArg (fun w => (scan w (.nil, [])).1) he
      rw [scan_enc _ .nil [] s.property.1, scan_enc _ .nil [] t.property.1, graft_nil, graft_nil] at h
      exact Subtype.ext h
    · intro w
      have hr : FreeGroup.reduce w.val = [] := (mk_iff_reduce _).mp w.property.1
      have hp : (scan w.val (.nil, [])).2 = [] := List.map_eq_nil_iff.mp ((scan_reduce _).symm.trans hr)
      have hg := scan_good w.val
      have he := scan_word w.val
      rw [hp] at hg
      unfold stateWord at he
      rw [hp] at he
      simp only [List.flatMap_nil, List.append_nil] at he
      refine ⟨⟨_, hg, ?_⟩, Subtype.ext he⟩
      have hl := congrArg List.length he
      rw [enc_length, w.property.2] at hl
      omega

def shape {n : ℕ} : TreeN n → BinaryTree Unit
  | .nil => .nil
  | .node _ l r => .node () (shape l) (shape r)

@[simp] lemma shape_nodes {n : ℕ} (t : TreeN n) : (shape t).numNodes = t.numNodes := by
  induction t <;> simp [shape, BinaryTree.numNodes, *]

abbrev Shaped (n : ℕ) (p : Option (Letter n)) (u : BinaryTree Unit) := {t : TreeN n // goodTree p t ∧ shape t = u}

noncomputable def shapeNodeEquiv {n : ℕ} (p : Option (Letter n)) (l r : BinaryTree Unit) :
    (Σ a : {a : Letter n // some a ≠ p}, Shaped n (some (flip a.val)) l × Shaped n p r) ≃ Shaped n p (.node () l r) := by
  refine Equiv.ofBijective (fun ⟨a,u,v⟩ => ⟨.node a.val u.val v.val, ⟨a.property,u.property.1,v.property.1⟩, ?_⟩) ?_
  · change BinaryTree.node () (shape u.val) (shape v.val) = _
    rw [u.property.2, v.property.2]
  · constructor
    · rintro ⟨a,u,v⟩ ⟨b,x,y⟩ h
      have hh : BinaryTree.node a.val u.val v.val = BinaryTree.node b.val x.val y.val := congrArg Subtype.val h
      obtain ⟨hab, hux, hvy⟩ := BinaryTree.node.inj hh
      have : a = b := Subtype.ext hab
      subst b
      have e1 : u = x := Subtype.ext hux
      have e2 : v = y := Subtype.ext hvy
      subst x; subst y; rfl
    · rintro ⟨t, ht, hs⟩
      cases t with
      | nil => cases hs
      | node a u v =>
        have hh : BinaryTree.node () (shape u) (shape v) = BinaryTree.node () l r := hs
        obtain ⟨_,hu,hv⟩ := BinaryTree.node.inj hh
        exact ⟨⟨⟨a,ht.1⟩,⟨u,ht.2.1,hu⟩,⟨v,ht.2.2,hv⟩⟩, rfl⟩

def shapeNilEquiv {n : ℕ} (p : Option (Letter n)) : Shaped n p .nil ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.nil, trivial, rfl⟩
  left_inv := by rintro ⟨t,_,h⟩; cases t with | nil => rfl | node a l r => cases h
  right_inv := by intro a; cases a; rfl

lemma finiteShaped (n : ℕ) (u : BinaryTree Unit) (p : Option (Letter n)) : Finite (Shaped n p u) := by
  induction u generalizing p with
  | nil => exact Finite.of_equiv Unit (shapeNilEquiv p).symm
  | node a l r il ir =>
    cases a
    have (a : {a : Letter n // some a ≠ p}) : Finite (Shaped n (some (flip a.val)) l × Shaped n p r) := by
      have := il (some (flip a.val))
      have := ir p
      infer_instance
    exact Finite.of_equiv _ (shapeNodeEquiv p l r)

lemma cardChoices {n : ℕ} (a : Letter n) : Nat.card {x : Letter n // some x ≠ some a} = 2*n-1 := by
  classical
  have h := Fintype.card_subtype_compl (fun x : Letter n => x = a)
  have h' : Fintype.card (Letter n) = 2*n := Fintype.card_eq_nat_card.trans (cardLetters n)
  rw [Fintype.card_subtype_eq, h'] at h
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun x : Letter n => show (some x ≠ some a) ↔ x ≠ a by simp)), Nat.card_eq_fintype_card]
  exact h

lemma cardShaped {n : ℕ} (u : BinaryTree Unit) (a : Letter n) :
    Nat.card (Shaped n (some a) u) = (2*n-1)^u.numNodes := by
  induction u generalizing a with
  | nil => rw [Nat.card_congr (shapeNilEquiv _)]; simp [BinaryTree.numNodes]
  | node z l r il ir =>
    cases z
    classical
    have (b : {b : Letter n // some b ≠ some a}) : Finite (Shaped n (some (flip b.val)) l × Shaped n (some a) r) := by
      have := finiteShaped n l (some (flip b.val))
      have := finiteShaped n r (some a)
      infer_instance
    rw [← Nat.card_congr (shapeNodeEquiv (some a) l r), Nat.card_sigma]
    simp_rw [Nat.card_prod, il, ir]
    rw [Finset.sum_const, nsmul_eq_mul]
    change Fintype.card {b : Letter n // some b ≠ some a} * _ = _
    rw [Fintype.card_eq_nat_card, cardChoices]
    simp only [BinaryTree.numNodes, pow_succ, pow_add]
    ac_rfl

def forestShapeEquiv (n : ℕ) (p : Option (Letter n)) (N : ℕ) :
    Forest n p N ≃ Σ u : (BinaryTree.treesOfNumNodesEq N : Finset (BinaryTree Unit)), Shaped n p u.val where
  toFun t := ⟨⟨shape t.val, by simpa using t.property.2⟩, ⟨t.val, t.property.1, rfl⟩⟩
  invFun := fun ⟨u,t⟩ => ⟨t.val,t.property.1,by
    have h := congrArg BinaryTree.numNodes t.property.2
    rw [shape_nodes] at h
    exact h.trans (BinaryTree.mem_treesOfNumNodesEq.mp u.property)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨u,hu⟩,⟨t,ht,hs⟩⟩
    dsimp at hs
    subst u
    rfl

lemma finiteForest (n : ℕ) (p : Option (Letter n)) (N : ℕ) : Finite (Forest n p N) := by
  have (u : (BinaryTree.treesOfNumNodesEq N : Finset (BinaryTree Unit))) : Finite (Shaped n p u.val) := finiteShaped n _ _
  exact Finite.of_equiv _ (forestShapeEquiv n p N).symm

lemma cardForestSome (n : ℕ) (a : Letter n) (N : ℕ) : Nat.card (Forest n (some a) N) = (2*n-1)^N * catalan N := by
  have (u : (BinaryTree.treesOfNumNodesEq N : Finset (BinaryTree Unit))) : Finite (Shaped n (some a) u.val) := finiteShaped n _ _
  rw [Nat.card_congr (forestShapeEquiv n (some a) N), Nat.card_sigma]
  simp_rw [cardShaped]
  have he (u : (BinaryTree.treesOfNumNodesEq N : Finset (BinaryTree Unit))) : u.val.numNodes = N := BinaryTree.mem_treesOfNumNodesEq.mp u.property
  simp_rw [he]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp [BinaryTree.treesOfNumNodesEq_card_eq_catalan, mul_comm]

def spine {n : ℕ} : TreeN n → List ℕ
  | .nil => []
  | .node _ l r => (l.numNodes+1) :: spine r

@[simp] lemma spine_sum {n : ℕ} (t : TreeN n) : (spine t).sum = t.numNodes := by
  induction t <;> simp [spine, BinaryTree.numNodes, *] <;> omega

lemma spine_pos {n : ℕ} (t : TreeN n) {i : ℕ} (h : i ∈ spine t) : 0 < i := by
  induction t with
  | nil => cases h
  | node a l r il ir =>
    rcases List.mem_cons.mp h with e | e
    · omega
    · exact ir e

abbrev Sized (n : ℕ) (ls : List ℕ) := {t : TreeN n // goodTree none t ∧ spine t = ls}

noncomputable def sizedConsEquiv (n k : ℕ) (ls : List ℕ) :
    (Σ a : Letter n, Forest n (some (flip a)) k × Sized n ls) ≃ Sized n ((k+1)::ls) := by
  refine Equiv.ofBijective (fun ⟨a,t,u⟩ => ⟨.node a t.val u.val, ⟨by simp,t.property.1,u.property.1⟩, ?_⟩) ?_
  · simp [spine, t.property.2, u.property.2]
  · constructor
    · rintro ⟨a,t,u⟩ ⟨b,v,w⟩ h
      have he : BinaryTree.node a t.val u.val = BinaryTree.node b v.val w.val := congrArg Subtype.val h
      obtain ⟨rfl, htv, huw⟩ := BinaryTree.node.inj he
      have e1 : t = v := Subtype.ext htv
      have e2 : u = w := Subtype.ext huw
      subst v; subst w; rfl
    · rintro ⟨t,ht,hs⟩
      cases t with
      | nil => cases hs
      | node a l r =>
        have he : l.numNodes+1 = k+1 ∧ spine r = ls := List.cons.inj hs
        exact ⟨⟨a,⟨l,ht.2.1,by omega⟩,⟨r,ht.2.2,he.2⟩⟩,rfl⟩

lemma finiteSized (n : ℕ) (ls : List ℕ) : Finite (Sized n ls) := by
  have := finiteForest n none ls.sum
  apply Finite.of_injective (fun t : Sized n ls => (⟨t.val, t.property.1, by rw [← spine_sum, t.property.2]⟩ : Forest n none ls.sum))
  intro a b h
  exact Subtype.ext (congrArg (fun t : Forest n none ls.sum => t.val) h)

lemma cardSized (n : ℕ) (ls : List ℕ) (hpos : ∀ k ∈ ls, 0 < k) :
    Nat.card (Sized n ls) = (2*n)^ls.length * (2*n-1)^(ls.sum-ls.length) * (ls.map (fun a => catalan (a-1))).prod := by
  induction ls with
  | nil =>
    have e : Sized n [] ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => ⟨.nil, trivial, rfl⟩
      left_inv := by rintro ⟨t,_,h⟩; cases t with | nil => rfl | node a l r => cases h
      right_inv := by intro a; cases a; rfl }
    simp [Nat.card_congr e]
  | cons k ls ih =>
    have hk : 0 < k := hpos k (by simp)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hp : ∀ k ∈ ls, 0 < k := fun k h => hpos k (by simp [h])
    have hle (xs : List ℕ) (h : ∀ k ∈ xs, 0 < k) : xs.length ≤ xs.sum := by
      induction xs with
      | nil => simp
      | cons y ys ih' =>
        have := ih' fun k hk => h k (by simp [hk])
        have := h y (by simp)
        simp only [List.length_cons, List.sum_cons]
        omega
    have (a : Letter n) : Finite (Forest n (some (flip a)) j × Sized n ls) := by
      have := finiteForest n (some (flip a)) j
      have := finiteSized n ls
      infer_instance
    rw [← Nat.card_congr (sizedConsEquiv n j ls), Nat.card_sigma]
    simp_rw [Nat.card_prod, cardForestSome, ih hp]
    rw [Finset.sum_const, nsmul_eq_mul]
    change Fintype.card (Letter n) * _ = _
    rw [Fintype.card_eq_nat_card, cardLetters]
    simp only [List.length_cons, List.sum_cons, List.map_cons, List.prod_cons, Nat.succ_sub_one]
    rw [show j+1+ls.sum-(ls.length+1) = j+(ls.sum-ls.length) by have := hle ls hp; omega,
        pow_add (2*n-1) j (ls.sum-ls.length), pow_succ (2*n) ls.length]
    ac_rfl

def spineEquiv (n N : ℕ) : Forest n none N ≃ Σ c : Composition N, Sized n c.blocks where
  toFun t := ⟨⟨spine t.val, spine_pos t.val, (spine_sum t.val).trans t.property.2⟩, ⟨t.val,t.property.1,rfl⟩⟩
  invFun := fun ⟨c,t⟩ => ⟨t.val, t.property.1, by rw [← spine_sum, t.property.2, c.blocks_sum]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨ls,hl,hs⟩,⟨t,ht,he⟩⟩
    dsimp at he
    subst ls
    rfl

lemma returns_count (n N : ℕ) : Nat.card (Returns n N) = returnCount n N := by
  have (c : Composition N) : Finite (Sized n c.blocks) := finiteSized n _
  rw [← Nat.card_congr (forestEquiv n N), Nat.card_congr (spineEquiv n N), Nat.card_sigma, returnCount]
  apply Finset.sum_congr rfl
  intro c hc
  rw [cardSized _ _ (fun _ h => c.blocks_pos h), c.blocks_sum, c.blocks_length]

-- Halves are uniquely determined by the composition of their lengths.
lemma getcongr {α : Type*} {l r : List α} (h : l = r) {i : ℕ} (hi : i < l.length) : l[i] = r[i]'(h ▸ hi) := by subst r; rfl

lemma sum_double (l : List ℕ) : (l.map (2 * ·)).sum = 2 * l.sum := by
  induction l <;> simp [*, Nat.mul_add]

def twice {N : ℕ} (c : Composition N) : Composition (2*N) where
  blocks := c.blocks.map (2 * ·)
  blocks_pos := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have := c.blocks_pos hb
    omega
  blocks_sum := by rw [sum_double, c.blocks_sum]

@[simp] lemma twice_up {N : ℕ} (c : Composition N) (k : ℕ) :
    (twice c).sizeUpTo k = 2 * c.sizeUpTo k := by
  simp [Composition.sizeUpTo, twice, ← List.map_take, sum_double]

@[simp] lemma blocklength {n : ℕ} (w : Word n) : (w ++ bar w).length = 2 * w.length := by
  simp [bar]; omega

lemma halves_length {n : ℕ} (ws : List (Word n)) :
    (ws.flatMap (fun w => w ++ bar w)).length = 2 * (ws.map List.length).sum := by
  induction ws <;> simp [*, Nat.mul_add, bar] <;> omega

abbrev Halves {n : ℕ} (t : Word n) := {ws : List (Word n) //
  (∀ w ∈ ws, w ≠ []) ∧ t = ws.flatMap (fun w => w ++ bar w)}

def halvesComp {n N : ℕ} {t : Word n} (ht : t.length = 2*N) (ws : Halves t) : Composition N where
  blocks := ws.val.map List.length
  blocks_pos := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    exact List.length_pos_of_ne_nil (ws.property.1 w hw)
  blocks_sum := by have h := congrArg List.length ws.property.2; rw [ht, halves_length] at h; omega

def piece {n N : ℕ} (t : Word n) (c : Composition N) (b : Fin c.length) : Word n :=
  (t.splitWrtComposition (twice c))[b.val]'(by simpa [Composition.length, twice] using b.isLt)

lemma piece_length {n N : ℕ} (t : Word n) (ht : t.length = 2*N) (c : Composition N) (b : Fin c.length) :
    (piece t c b).length = 2 * c.blocksFun b := by
  have h := List.map_length_splitWrtCompositionAux (ns := (twice c).blocks) (l := t) (by rw [(twice c).blocks_sum, ht])
  change (t.splitWrtComposition (twice c)).map List.length = _ at h
  have e := getcongr h (i := b.val) (by simpa [Composition.length, twice] using b.isLt)
  simpa [piece, twice, Composition.blocksFun] using e

lemma piece_get {n N : ℕ} (t : Word n) (ht : t.length = 2*N) (c : Composition N) (b : Fin c.length)
    (k : ℕ) (hk : k < (piece t c b).length) :
    (piece t c b)[k] = t[2 * c.sizeUpTo b.val + k]'(by
      have := piece_length t ht c b
      have := c.sizeUpTo_succ' b
      have := c.sizeUpTo_le (b.val+1)
      omega) := by
  unfold piece
  simp only [List.getElem_splitWrtComposition', twice_up, List.getElem_drop, List.getElem_take]

lemma block_bar {n : ℕ} (w : Word n) (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (hr : i + j + 1 = w.length) (hf : ∃ v, w = v ++ bar v) : w[i] = flip w[j] := by
  obtain ⟨v,rfl⟩ := hf
  rw [blocklength] at hr hi hj
  by_cases h : i < v.length
  · rw [List.getElem_append_left h, List.getElem_append_right (by omega)]
    change v[i] = flip ((v.reverse.map flip)[j-v.length]'(by simp; omega))
    simp only [List.getElem_map, List.getElem_reverse, flip_flip]
    congr 1 <;> omega
  · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    change (v.reverse.map flip)[i-v.length]'(by simp; omega) = flip v[j]
    simp only [List.getElem_map, List.getElem_reverse]
    congr 2 <;> omega

lemma bar_block {n : ℕ} (w : Word n) (k : ℕ) (hl : w.length = 2*k)
    (h : ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length), i+j+1 = w.length → w[i] = flip w[j]) :
    w = w.take k ++ bar (w.take k) := by
  have hk : (w.take k).length = k := by rw [List.length_take, min_eq_left]; omega
  apply List.ext_getElem
  · rw [blocklength, hk, hl]
  · intro i hi hj
    by_cases h' : i < k
    · rw [List.getElem_append_left (by omega), List.getElem_take]
    · rw [List.getElem_append_right (by omega)]
      simp only [bar, List.getElem_map, List.getElem_reverse, List.getElem_take, hk]
      exact h _ _ hi (by omega) (by omega)

def Fits {n N : ℕ} (t : Word n) (c : Composition N) : Prop :=
  ∀ b : Fin c.length, ∃ v, piece t c b = v ++ bar v

lemma splitHalves {n N : ℕ} (t : Word n) (ht : t.length = 2*N) (c : Composition N)
    (ws : List (Word n)) (hw : ws.map List.length = c.blocks)
    (he : t = ws.flatMap (fun w => w ++ bar w)) :
    t.splitWrtComposition (twice c) = ws.map (fun w => w ++ bar w) := by
  have hmap : (ws.map (fun w => w ++ bar w)).map List.length = (twice c).blocks := by
    simp [twice, ← hw, List.map_map, Function.comp_def, bar]; omega
  subst t
  have hh := List.splitWrtComposition_flatten (ws.map (fun w => w ++ bar w))
    ((twice c).cast (by simpa [List.flatMap] using ht.symm))
  apply hh
  simpa using hmap

lemma fits_from {n N : ℕ} (t : Word n) (ht : t.length = 2*N) (ws : Halves t) :
    Fits t (halvesComp ht ws) := by
  intro b
  have he := splitHalves t ht (halvesComp ht ws) ws.val rfl ws.property.2
  have hi : b.val < ws.val.length := by simpa [halvesComp, Composition.length] using b.isLt
  exact ⟨ws.val[b.val], (getcongr he (i := b.val) _).trans (List.getElem_map ..)⟩

lemma fits_pieces {n N : ℕ} (t : Word n) (ht : t.length = 2*N) (c : Composition N) (h : Fits t c) :
    ∃ ws : Halves t, halvesComp ht ws = c := by
  let f := fun b : Fin c.length => (piece t c b).take (c.blocksFun b)
  have hf (b : Fin c.length) : piece t c b = f b ++ bar (f b) := by
    apply bar_block _ _ (piece_length t ht c b)
    intro i j hi hj hr
    exact block_bar _ i j hi hj hr (h b)
  have hl (b : Fin c.length) : (f b).length = c.blocksFun b := by
    dsimp [f]
    rw [List.length_take, piece_length t ht c b, min_eq_left]; omega
  have hm : (List.ofFn f).map List.length = c.blocks := by
    rw [List.map_ofFn, ← c.ofFn_blocksFun]
    exact congrArg List.ofFn (funext hl)
  have he : (List.ofFn f).flatMap (fun v => v ++ bar v) = t := by
    rw [List.flatMap, List.map_ofFn]
    change (List.ofFn (fun b => f b ++ bar (f b))).flatten = t
    simp_rw [← hf]
    have hs : t.splitWrtComposition (twice c) = List.ofFn (piece t c) := by
      apply List.ext_getElem
      · simp [Composition.length, twice]
      · intro i hi hj
        rw [List.getElem_ofFn]; rfl
    rw [← hs]
    exact List.flatten_splitWrtCompositionAux (by rw [(twice c).blocks_sum, ht])
  refine ⟨⟨List.ofFn f, ?_, he.symm⟩, Composition.ext hm⟩
  intro w hw
  obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hw
  exact List.ne_nil_of_length_pos (by rw [hl]; exact c.one_le_blocksFun b)

lemma halves_inj {n N : ℕ} (t : Word n) (ht : t.length = 2*N) :
    Function.Injective (halvesComp ht) := by
  intro u v huv
  have a := splitHalves t ht (halvesComp ht u) u.val rfl u.property.2
  have b := splitHalves t ht (halvesComp ht v) v.val rfl v.property.2
  rw [huv, b] at a
  have inv (w : Word n) : (w ++ bar w).take ((w ++ bar w).length/2) = w := by
    rw [blocklength, show 2 * w.length / 2 = w.length by omega]
    simp
  have h := congrArg (List.map (fun w : Word n => w.take (w.length/2))) a.symm
  apply Subtype.ext
  simp only [List.map_map, Function.comp_def, inv] at h
  change List.map id u.val = List.map id v.val at h
  simpa using h

lemma mk_halves {n : ℕ} (t : Word n) (ws : Halves t) : FreeGroup.mk t = 1 := by
  have e (w : Word n) : bar w = FreeGroup.invRev w := by simp [bar, FreeGroup.invRev, List.map_reverse]
  rw [ws.property.2]
  induction ws.val with
  | nil => rfl
  | cons w l ih => rw [List.flatMap_cons, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, e, ← FreeGroup.inv_mk, mul_inv_cancel, one_mul, ih]

-- Reflection pairs have opposite parity, so the sign twist makes each
-- reflection condition an equality constraint on the graph.
def reflects {N : ℕ} (c : Composition N) (i j : Fin (2*N)) : Prop :=
    ∃ b : Fin c.length,
      2 * c.sizeUpTo b.val ≤ i.val ∧ i.val < 2 * c.sizeUpTo (b.val+1) ∧
      2 * c.sizeUpTo b.val ≤ j.val ∧ j.val < 2 * c.sizeUpTo (b.val+1) ∧
      i.val+j.val+1 = 2 * c.sizeUpTo b.val + 2 * c.sizeUpTo (b.val+1)

def atPos {n N : ℕ} (t : Word n) (ht : t.length = 2*N) (i : Fin (2*N)) : Letter n := t[i.val]'(ht.symm ▸ i.isLt)

lemma fits_reflects {n N : ℕ} (t : Word n) (ht : t.length = 2*N) (c : Composition N) :
    Fits t c ↔ ∀ i j : Fin (2*N), reflects c i j → atPos t ht i = flip (atPos t ht j) := by
  constructor
  · intro h i j hr
    obtain ⟨b,hi,hi',hj,hj',hr⟩ := hr
    have hl := piece_length t ht c b
    have hb := c.sizeUpTo_succ' b
    let k := i.val - 2 * c.sizeUpTo b.val
    let l := j.val - 2 * c.sizeUpTo b.val
    have hk : 2 * c.sizeUpTo b.val + k = i.val := by dsimp [k]; omega
    have hl' : 2 * c.sizeUpTo b.val + l = j.val := by dsimp [l]; omega
    have e := block_bar (piece t c b) k l (by omega) (by omega) (by omega) (h b)
    rw [piece_get t ht c b, piece_get t ht c b] at e
    simpa only [atPos, hk, hl'] using e
  · intro h b
    refine ⟨(piece t c b).take (c.blocksFun b), bar_block _ _ (piece_length t ht c b) ?_⟩
    intro k l hk hl he
    rw [piece_get t ht c b, piece_get t ht c b]
    have sz := piece_length t ht c b
    have hb := c.sizeUpTo_succ' b
    have hN := c.sizeUpTo_le (b.val+1)
    let i : Fin (2*N) := ⟨2 * c.sizeUpTo b.val + k, by omega⟩
    let j : Fin (2*N) := ⟨2 * c.sizeUpTo b.val + l, by omega⟩
    apply h i j
    refine ⟨b, ?_⟩
    dsimp [i,j]
    omega

lemma graph_adj {N : ℕ} (S : Finset (Composition N)) (i j : Fin (2*N)) :
    (reflectionGraph S).Adj i j ↔ ∃ c ∈ S, reflects c i j := by
  change (i ≠ j ∧ ((∃ c ∈ S, reflects c i j) ∨ (∃ c ∈ S, reflects c j i))) ↔ _
  constructor
  · rintro ⟨_, h | ⟨c,hc,b,hj,hj',hi,hi',he⟩⟩
    · exact h
    · exact ⟨c,hc,b,hi,hi',hj,hj',by omega⟩
  · rintro ⟨c,hc,b,hi,hi',hj,hj',he⟩
    refine ⟨?_, Or.inl ⟨c,hc,b,hi,hi',hj,hj',he⟩⟩
    intro h
    subst j
    omega

def twist {n : ℕ} (i : ℕ) (a : Letter n) : Letter n := if i % 2 = 0 then a else flip a
@[simp] lemma twist_twist {n : ℕ} (i : ℕ) (a : Letter n) : twist i (twist i a) = a := by
  by_cases h : i % 2 = 0 <;> simp [twist, h]
lemma twist_odd {n : ℕ} (i j lo hi : ℕ) (h : i+j+1 = 2*lo+2*hi) (a b : Letter n) :
    twist i a = twist j b ↔ a = flip b := by
  by_cases hh : i % 2 = 0
  · have hj : j % 2 ≠ 0 := by omega
    simp [twist, hh, hj]
  · have hj : j % 2 = 0 := by omega
    simp only [twist, hh, hj, if_true, if_false]
    constructor <;> intro e <;> simpa using congrArg flip e

noncomputable def componentEquiv {V A : Type*} (G : SimpleGraph V) :
    {f : V → A // ∀ i j, G.Adj i j → f i = f j} ≃ (G.ConnectedComponent → A) where
  toFun f := SimpleGraph.ConnectedComponent.lift f.val (by
    intro i j p hp
    induction p with
    | nil => rfl
    | cons h p ih => exact (f.property _ _ h).trans (ih hp.of_cons))
  invFun g := ⟨fun i => g (G.connectedComponentMk i), fun i j h =>
    congrArg g (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h)⟩
  left_inv := by intro f; apply Subtype.ext; funext i; simp
  right_inv := by intro g; funext c; induction c using SimpleGraph.ConnectedComponent.ind; simp

lemma mappingFits {n N : ℕ} (S : Finset (Composition N)) (t : Word n) (ht : t.length = 2*N) :
    (∀ c ∈ S, Fits t c) ↔ ∀ i j : Fin (2*N), (reflectionGraph S).Adj i j →
      twist i.val (atPos t ht i) = twist j.val (atPos t ht j) := by
  constructor
  · intro h i j hh
    obtain ⟨c,hc,hr⟩ := (graph_adj S i j).mp hh
    have e := (fits_reflects t ht c).mp (h c hc) i j hr
    obtain ⟨b,_,_,_,_,he⟩ := hr
    exact (twist_odd _ _ _ _ he _ _).mpr e
  · intro h c hc
    apply (fits_reflects t ht c).mpr
    intro i j hr
    have e := h i j ((graph_adj S i j).mpr ⟨c,hc,hr⟩)
    obtain ⟨b,_,_,_,_,he⟩ := hr
    exact (twist_odd _ _ _ _ he _ _).mp e

noncomputable def graphWords {n N : ℕ} (S : Finset (Composition N)) (hS : S.Nonempty) :
    {t : Returns n N // ∀ c ∈ S, Fits t.val c} ≃
      {f : Fin (2*N) → Letter n // ∀ i j, (reflectionGraph S).Adj i j → f i = f j} := by
  let f : {t : Returns n N // ∀ c ∈ S, Fits t.val c} →
      {f : Fin (2*N) → Letter n // ∀ i j, (reflectionGraph S).Adj i j → f i = f j} := fun t =>
    ⟨fun i => twist i.val (atPos t.val.val t.val.property.2 i),
      (mappingFits S t.val.val t.val.property.2).mp t.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    apply Subtype.ext; apply Subtype.ext
    apply List.ext_getElem (x.val.property.2.trans y.val.property.2.symm)
    intro i hx hy
    have hi : i < 2*N := by rwa [x.val.property.2] at hx
    have e := congrFun (congrArg Subtype.val h) (⟨i,hi⟩ : Fin (2*N))
    simpa [f,atPos] using congrArg (twist i) e
  · intro g
    let t := List.ofFn fun i : Fin (2*N) => twist i.val (g.val i)
    have ht : t.length = 2*N := List.length_ofFn
    have hrel := (mappingFits S t ht).mpr (by intro i j h; simpa [t,atPos] using g.property i j h)
    obtain ⟨c,hc⟩ := hS
    obtain ⟨ws,_⟩ := fits_pieces t ht c (hrel c hc)
    refine ⟨⟨⟨t,mk_halves t ws,ht⟩,hrel⟩, ?_⟩
    apply Subtype.ext; funext i; simp [f,t,atPos]

-- Inversion counts only words with exactly the specified multiplicity.
lemma ltsShift (f : ℕ → ℤ) (k m : ℕ) :
    (∑ j ∈ range (m+k), if m ≤ j then f (j-m) else 0) = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp only [Nat.add_zero, sum_range_zero]; exact sum_eq_zero fun j hj => if_neg (by simpa using (mem_range.mp hj).not_ge)
  | succ k ih => rw [Nat.add_succ, sum_range_succ, sum_range_succ, ih]; simp

lemma ltsInvert {β : Type*} (T : Finset β) (m : ℕ) :
    (∑ S ∈ T.powerset, (-1 : ℤ) ^ (S.card - m) * (S.card.choose m : ℤ)) =
      if T.card = m then 1 else 0 := by
  rw [sum_powerset_apply_card (fun j => (-1 : ℤ) ^ (j - m) * (j.choose m : ℤ))]
  by_cases h : m ≤ T.card
  · calc
      _ = ∑ j ∈ range (m + (T.card - m + 1)),
          if m ≤ j then (T.card.choose m : ℤ) * ((-1 : ℤ) ^ (j-m) * ((T.card-m).choose (j-m) : ℤ)) else 0 := by
        rw [show m + (T.card - m + 1) = T.card + 1 by omega]
        apply sum_congr rfl
        intro j hj
        by_cases hjm : m ≤ j
        · have hh := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_mul (n := T.card) hjm)
          push_cast at hh
          rw [if_pos hjm, nsmul_eq_mul, ← mul_left_comm, ← mul_assoc, mul_assoc, hh]
          ring
        · simp [hjm, Nat.choose_eq_zero_of_lt (not_le.mp hjm)]
      _ = _ := by
        rw [ltsShift (fun i => (T.card.choose m : ℤ) * ((-1 : ℤ)^i * ((T.card-m).choose i : ℤ))),
          ← mul_sum, Int.alternating_sum_range_choose]
        by_cases he : T.card = m
        · simp [he]
        · have : T.card - m ≠ 0 := by omega
          simp [he, this]
  · rw [if_neg (by omega)]
    exact sum_eq_zero fun j hj => by
      have := mem_range.mp hj
      simp [Nat.choose_eq_zero_of_lt (show j < m by omega)]

lemma ltsIE {A B : Type*} [Fintype A] [Fintype B] (good : A → Finset B) (m : ℕ) :
    (Nat.card {x : A // (good x).card = m} : ℤ) =
    ∑ S ∈ (univ : Finset B).powerset,
      (-1 : ℤ) ^ (S.card-m) * (S.card.choose m : ℤ) * (Nat.card {x : A // S ⊆ good x} : ℤ) := by
  classical
  have cnt (p : A → Prop) [DecidablePred p] :
      (Nat.card {x // p x} : ℤ) = ∑ x : A, if p x then (1 : ℤ) else 0 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [cnt, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← ltsInvert (good x) m, ← sum_filter]
  congr 1
  ext S
  simp

noncomputable def goodComps {n N : ℕ} (t : Returns n N) : Finset (Composition N) := by
  classical
  exact univ.filter (Fits t.val)

lemma tau_card {n N : ℕ} (t : Returns n N) : tau t.val = (goodComps t).card := by
  classical
  rw [tau, ← Nat.card_eq_finsetCard]
  apply Nat.card_eq_of_bijective (f := fun w : Halves t.val =>
    (⟨halvesComp t.property.2 w, mem_filter.mpr ⟨mem_univ _, fits_from t.val t.property.2 w⟩⟩ : ↥(goodComps t)))
  constructor
  · intro u v he
    exact halves_inj t.val t.property.2 (congrArg Subtype.val he)
  · intro c
    have h : Fits t.val c.val := (mem_filter.mp c.property).2
    obtain ⟨w,hw⟩ := fits_pieces t.val t.property.2 c.val h
    exact ⟨w,Subtype.ext hw⟩

lemma intersect_card {n N : ℕ} (S : Finset (Composition N)) :
    Nat.card {t : Returns n N // S ⊆ goodComps t} = intersectionCount n S := by
  classical
  unfold intersectionCount
  by_cases h : S = ∅
  · subst S
    rw [if_pos rfl]
    simpa only [empty_subset, Nat.card_subtype_true] using returns_count n N
  · rw [if_neg h]
    have e : {t : Returns n N // S ⊆ goodComps t} ≃ {t : Returns n N // ∀ c ∈ S, Fits t.val c} :=
      Equiv.subtypeEquivRight fun t => by simp [goodComps, subset_iff]
    rw [Nat.card_congr (e.trans ((graphWords S (nonempty_iff_ne_empty.mpr h)).trans (componentEquiv _))),
      Nat.card_fun, cardLetters]

lemma distribution_card (n N m : ℕ) : distribution n N m = Nat.card {t : Returns n N // (goodComps t).card = m} := by
  apply Nat.card_congr
  exact {
    toFun := fun t => ⟨⟨t.val,t.property.1,t.property.2.1⟩, (tau_card _).symm.trans t.property.2.2⟩
    invFun := fun t => ⟨t.val.val,t.val.property.1,t.val.property.2,(tau_card _).trans t.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end OMA.S_mo_200762

open OMA.S_mo_200762 in
theorem OMA.solution : type_of% @OMA.S_mo_200762.main := by
  intro n N m
  classical
  have : Finite (Forest n none N) := finiteForest n none N
  have : Finite (Returns n N) := Finite.of_equiv _ (forestEquiv n N)
  letI := Fintype.ofFinite (Returns n N)
  rw [distribution_card, ltsIE]
  simp_rw [intersect_card]
