import OMAStatements.S_mo_231932

open MeasureTheory ProbabilityTheory SimpleGraph Set ENNReal OMA.S_mo_231932

namespace Work231932

noncomputable def half : unitInterval := ⟨1/2, by norm_num [unitInterval]⟩
noncomputable abbrev fair := bernoulliMeasure true false half
noncomputable abbrev bits (I : Type*) : Measure (I → Bool) := Measure.infinitePi (fun _ => fair)

lemma fair_single (b : Bool) : fair {b} = (2 : ℝ≥0∞)⁻¹ := by
  have H : unitInterval.symm half = half := by apply Subtype.ext; norm_num [half, unitInterval.symm]
  have H' : (↑(unitInterval.toNNReal half) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (1/2 : ℝ) = _
    norm_num [ENNReal.ofReal_div_of_pos]
  cases b <;> simp [bernoulliMeasure_def, H, H', Measure.add_apply, Measure.smul_apply]

noncomputable def bit (x : unitInterval) : Bool := decide (x ≤ half)
lemma bit_true : bit ⁻¹' {true} = Iic half := by ext x; simp [bit]
lemma bit_false : bit ⁻¹' {false} = (Iic half)ᶜ := by ext x; simp [bit]
lemma bit_meas : Measurable bit := by
  apply measurable_to_bool
  rw [bit_true]
  exact measurableSet_Iic

lemma bit_mp : MeasurePreserving bit (volume : Measure unitInterval) fair := by
  refine ⟨bit_meas, ?_⟩
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply bit_meas (measurableSet_singleton b), fair_single]
  have H : ENNReal.ofReal (half : ℝ) = (2 : ℝ≥0∞)⁻¹ := by norm_num [half, ENNReal.ofReal_div_of_pos]
  cases b
  · rw [bit_false, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, unitInterval.volume_Iic, H]
    have hh : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    conv_lhs => rw [← hh]
    exact ENNReal.add_sub_cancel_right (by norm_num)
  · rw [bit_true, unitInterval.volume_Iic, H]

lemma bits_mp (I : Type*) : MeasurePreserving (fun x : I → unitInterval => fun i => bit (x i))
    (Measure.infinitePi fun _ => volume) (bits I) := by
  refine ⟨measurable_pi_lambda _ fun i => bit_meas.comp (measurable_pi_apply i), ?_⟩
  rw [Measure.infinitePi_map_pi _ (fun _ => bit_mp.measurable)]
  simp only [bit_mp.map_eq]

noncomputable def flip {I : Type*} (i : I) (x : I → Bool) (j : I) : Bool := by
  classical
  exact if j = i then !x j else x j

lemma flip_mp {I : Type*} (i : I) : MeasurePreserving (flip i) (bits I) (bits I) := by
  classical
  have hnot : Measurable (fun b : Bool => !b) := Measurable.of_discrete
  have heq : Measure.map (fun b : Bool => !b) fair = fair := by
    apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply hnot (measurableSet_singleton b), fair_single]
    have H : (fun b : Bool => !b) ⁻¹' {b} = {!b} := by ext x; cases x <;> cases b <;> simp
    rw [H, fair_single]
  have hh (j : I) : Measurable (fun b : Bool => if j = i then !b else b) := Measurable.of_discrete
  change MeasurePreserving (fun (x : I → Bool) j => (fun b : Bool => if j = i then !b else b) (x j)) _ _
  refine ⟨measurable_pi_lambda _ fun j => (hh j).comp (measurable_pi_apply j), ?_⟩
  rw [Measure.infinitePi_map_pi _ hh]
  congr 1
  funext j
  by_cases H : j = i <;> simp [H, heq]

lemma flip_same {I : Type*} (i : I) (x : I → Bool) : flip i x i = !x i := by simp [flip]
lemma flip_other {I : Type*} {i j : I} (h : j ≠ i) (x : I → Bool) : flip i x j = x j := by simp [flip, h]
lemma bool_not_iff (a b : Bool) : (!a) = b ↔ a = !b := by cases a <;> cases b <;> simp
lemma bool_ne_not {a b : Bool} (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all
lemma bool_ne_self_not (a : Bool) : a ≠ !a := by cases a <;> simp

lemma eq_of_coord_fibers {J : Type*} (ν : Measure (J → Bool))
    (H : ∀ (s : Finset J) (z : J → Bool), ν ((↑s : Set J).pi fun j => {z j}) =
      (bits J) ((↑s : Set J).pi fun j => {z j})) : ν = bits J := by
  classical
  symm
  apply (Measure.isProjectiveLimit_infinitePi (fun _ : J => fair)).unique
  intro s
  apply Measure.ext_of_singleton
  intro z
  let r : (J → Bool) → (s → Bool) := s.restrict
  have hm : Measurable r := by dsimp [r]; fun_prop
  change ν.map r {z} = _
  rw [Measure.map_apply hm (measurableSet_singleton z)]
  let w : J → Bool := fun j => if h : j ∈ s then z ⟨j,h⟩ else false
  have hw : r ⁻¹' ({z} : Set (s → Bool)) = (↑s : Set J).pi fun j => {w j} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro H j hj
      simpa [r,w,hj] using congrFun H (⟨j,hj⟩ : s)
    · intro H
      funext j
      simpa [r,w,j.property] using H j j.property
  rw [hw, H, ← hw, ← Measure.map_apply hm (measurableSet_singleton z)]
  exact congrArg (fun μ : Measure (s → Bool) => μ {z}) (Measure.infinitePi_map_restrict (fun _ : J => fair))

instance : Std.Associative Bool.xor := ⟨by intro a b c; cases a <;> cases b <;> cases c <;> rfl⟩
instance : Std.Commutative Bool.xor := ⟨by intro a b; cases a <;> cases b <;> rfl⟩

def parity {I : Type*} (s : Finset I) (x : I → Bool) : Bool := s.fold Bool.xor false x

lemma parity_meas {I : Type*} (s : Finset I) : Measurable (parity s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change Measurable (fun x : I → Bool => (∅ : Finset I).fold Bool.xor false x)
    simp only [Finset.fold_empty, measurable_const]
  | @insert i s hi ih =>
    change Measurable (fun x : I → Bool => (insert i s).fold Bool.xor false x)
    simp only [Finset.fold_insert hi]
    exact (Measurable.of_discrete (f := fun p : Bool × Bool => Bool.xor p.1 p.2)).comp
      ((measurable_pi_apply i).prodMk ih)

lemma parity_flip {I : Type*} [DecidableEq I] (s : Finset I) (i : I) (x : I → Bool) :
    parity s (flip i x) = if i ∈ s then !parity s x else parity s x := by
  by_cases h : i ∈ s
  · have he : insert i (s.erase i) = s := Finset.insert_erase h
    have hc : parity (s.erase i) (flip i x) = parity (s.erase i) x := by
      apply Finset.fold_congr
      intro j hj
      exact flip_other (Finset.mem_erase.mp hj).1 x
    rw [if_pos h, ← he]
    simp only [parity, Finset.fold_insert (Finset.notMem_erase _ _), flip_same] at *
    rw [hc]
    cases x i <;> cases (s.erase i).fold Bool.xor false x <;> rfl
  · rw [if_neg h]
    apply Finset.fold_congr
    intro j hj
    exact flip_other (by rintro rfl; exact h hj) x

lemma parity_mp {I J : Type*} (P : J → Finset I)
    (pivot : ∀ s : Finset J, s.Nonempty → ∃ j ∈ s, ∃ i : I,
      ∀ j' ∈ s, i ∈ P j' ↔ j' = j) :
    MeasurePreserving (fun x j => parity (P j) x) (bits I) (bits J) := by
  classical
  let F : (I → Bool) → J → Bool := fun x j => parity (P j) x
  have hm : Measurable F := measurable_pi_lambda _ fun j => parity_meas (P j)
  refine ⟨hm, eq_of_coord_fibers _ ?_⟩
  let C (s : Finset J) (z : J → Bool) := (↑s : Set J).pi fun j => {z j}
  have mC (s : Finset J) (z : J → Bool) : MeasurableSet (C s z) :=
    MeasurableSet.pi s.countable_toSet (fun _ _ => measurableSet_singleton _)
  suffices H : ∀ (s : Finset J) (z : J → Bool), (bits I) (F ⁻¹' C s z) = (bits J) (C s z) by
    intro s z
    rw [Measure.map_apply hm (mC s z)]
    exact H s z
  intro s
  induction s using Finset.strongInductionOn
  rename_i s ih
  intro z
  by_cases he : s.Nonempty
  · obtain ⟨j, hj, i, hp⟩ := pivot s he
    have hpre : flip i ⁻¹' (F ⁻¹' C s z) = F ⁻¹' C s (flip j z) := by
      ext x
      simp only [C, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
      refine forall_congr' fun k => imp_congr_right fun hk => ?_
      change parity (P k) (flip i x) = z k ↔ parity (P k) x = flip j z k
      rw [parity_flip]
      by_cases H : k = j
      · rw [if_pos ((hp k hk).mpr H), H, flip_same]
        exact bool_not_iff _ _
      · rw [if_neg (fun h => H ((hp k hk).mp h)), flip_other H]
    have hf := (flip_mp i).measure_preimage (hm (mC s z)).nullMeasurableSet
    rw [hpre] at hf
    have hpre' : flip j ⁻¹' C s z = C s (flip j z) := by
      ext x
      simp only [C, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
      exact forall_congr' (fun k => imp_congr_right (fun _ => by
        by_cases H : k = j <;> simp [flip, H]))
    have hf' := (flip_mp j).measure_preimage (mC s z).nullMeasurableSet
    rw [hpre'] at hf'
    have hu : C s z ∪ C s (flip j z) = C (s.erase j) z := by
      ext x
      simp only [C, Set.mem_union, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_erase]
      constructor
      · rintro (h | h) k ⟨hk, hks⟩
        · exact h k hks
        · simpa [flip, hk] using h k hks
      · intro h
        by_cases H : x j = z j
        · left
          intro k hk
          by_cases hkj : k = j
          · simpa [hkj] using H
          · exact h k ⟨hkj,hk⟩
        · right
          intro k hk
          by_cases hkj : k = j
          · subst k; rw [flip_same]; exact bool_ne_not H
          · rw [flip_other hkj]; exact h k ⟨hkj,hk⟩
    have hd : Disjoint (C s z) (C s (flip j z)) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      have H : x j = z j := hx j hj
      have H' : x j = flip j z j := hx' j hj
      rw [flip_same, H] at H'
      exact bool_ne_self_not _ H'
    have h₁ := measure_union (μ := bits I) (hd.preimage F) (hm (mC s (flip j z)))
    have h₂ := measure_union (μ := bits J) hd (mC s (flip j z))
    rw [← Set.preimage_union, hu, hf] at h₁
    rw [hu, hf'] at h₂
    have h := ih (s.erase j) (Finset.erase_ssubset hj) z
    rw [h₁, h₂] at h
    exact (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp (by simpa [← two_mul] using h)
  · have h : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [h, C]

abbrev V := ℤ × Option (List Bool)
def par : V → V
  | (i, none) => (i-1, none)
  | (i, some []) => (i, none)
  | (i, some (_ :: l)) => (i, some l)
def ht : V → ℤ
  | (i, none) => i
  | (i, some l) => i + (l.length : ℤ) + 1

theorem ht_par (v : V) : ht (par v) = ht v - 1 := by
  rcases v with ⟨i, _ | (_ | ⟨b,l⟩)⟩ <;> simp [ht, par] <;> omega

theorem par_ne (v : V) : par v ≠ v := by
  intro h
  have H := ht_par v
  rw [h] at H
  omega

def tree : SimpleGraph V where
  Adj v w := par v = w ∨ par w = v
  symm := ⟨by intro a b h; exact h.symm⟩
  loopless := ⟨fun v h => par_ne v (h.elim id id)⟩

abbrev E := ↥tree.edgeSet

lemma adj_def (a b : V) : tree.Adj a b ↔ par a = b ∨ par b = a := Iff.rfl
theorem spine_adj (i : ℤ) : tree.Adj (i, none) (i+1, none) := by
  rw [adj_def]
  right
  simp [par]
theorem spine_reach (i j : ℤ) : tree.Reachable (i, none) (j, none) := by
  have aux (a : ℤ) (n : ℕ) : tree.Reachable (a, none) (a+n, none) := by
    induction n with
    | zero => simpa using (SimpleGraph.Reachable.refl (G := tree) (u := (a, none)))
    | succ n ih =>
      simpa [Nat.cast_succ, add_assoc] using ih.trans ((spine_adj (a+n)).reachable)
  by_cases h : i ≤ j
  · obtain ⟨n, hn⟩ := Int.le.dest h
    simpa [hn] using aux i n
  · have h' : j ≤ i := by omega
    obtain ⟨n, hn⟩ := Int.le.dest h'
    simpa [hn] using (aux j n).symm

theorem to_spine (i : ℤ) (x : Option (List Bool)) : tree.Reachable (i, x) (i, none) := by
  cases x with
  | none => rfl
  | some l =>
    induction l with
    | nil => exact Adj.reachable ((adj_def _ _).mpr (Or.inl rfl))
    | cons b l ih => exact (Adj.reachable ((adj_def _ _).mpr (Or.inl (show par (i, some (b::l)) = (i,some l) from rfl)))).trans ih

theorem tree_conn : tree.Connected := by
  constructor
  intro ⟨i,x⟩ ⟨j,y⟩
  exact (to_spine i x).trans ((spine_reach i j).trans (to_spine j y).symm)

def down (v w : V) : Prop := ∃ n : ℕ, (par^[n]) w = v

theorem iterate_ht (w : V) (n : ℕ) : ht ((par^[n]) w) = ht w - n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ht_par, ih, Nat.cast_succ]; omega

theorem down_par (v w : V) : down v w ↔ w = v ∨ down v (par w) := by
  constructor
  · rintro ⟨_ | n, hn⟩
    · exact Or.inl hn
    · exact Or.inr ⟨n, by simpa [Function.iterate_succ_apply] using hn⟩
  · rintro (rfl | ⟨n, hn⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨n+1, by simpa [Function.iterate_succ_apply] using hn⟩

theorem walk_cut (v : V) {a b : V} (p : tree.Walk a b)
    (he : s(v, par v) ∉ p.edges) : down v a ↔ down v b := by
  induction p with
  | nil => rfl
  | @cons a c b h p ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at he
    apply Iff.trans _ (ih he.2)
    rw [adj_def] at h
    rcases h with h | h
    · subst c
      rw [down_par v a]
      have hn : a ≠ v := by rintro rfl; exact he.1 rfl
      simp [hn]
    · subst a
      rw [down_par v c]
      have hn : c ≠ v := by rintro rfl; exact he.1 Sym2.eq_swap
      simp [hn]

theorem tree_acyc : tree.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b h
  rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
  intro p
  by_contra hn
  rw [adj_def] at h
  rcases h with h | h
  · subst b
    have hh := (walk_cut a p hn).mp ⟨0,rfl⟩
    obtain ⟨n, hn'⟩ := hh
    have H := iterate_ht (par a) n
    rw [hn', ht_par] at H
    omega
  · subst a
    have hh := (walk_cut b p (fun h => hn (by rwa [Sym2.eq_swap]))).mpr ⟨0,rfl⟩
    obtain ⟨n, hn'⟩ := hh
    have H := iterate_ht (par b) n
    rw [hn', ht_par] at H
    omega

def child (b : Bool) : V → V
  | (i, none) => if b then (i+1, none) else (i, some [])
  | (i, some l) => (i, some (b::l))

lemma par_child (b : Bool) (v : V) : par (child b v) = v := by
  rcases v with ⟨i, _ | l⟩ <;> cases b <;> simp [child, par]

lemma child_ne (v : V) : child false v ≠ child true v := by
  rcases v with ⟨i, _ | l⟩ <;> simp [child]

lemma child_ne_par (b : Bool) (v : V) : child b v ≠ par v := by
  intro h
  have H := ht_par (child b v)
  rw [par_child, h, ht_par] at H
  omega

lemma children (v w : V) : par w = v ↔ w = child false v ∨ w = child true v := by
  constructor
  · rintro rfl
    rcases w with ⟨i, _ | (_ | ⟨b,l⟩)⟩ <;> simp [par, child]
  · rintro (rfl | rfl) <;> exact par_child _ _

lemma neighbors (v : V) : tree.neighborSet v = {par v, child false v, child true v} := by
  ext w
  rw [mem_neighborSet, adj_def, children v w]
  simp only [mem_insert_iff, mem_singleton_iff]
  rw [eq_comm (a := par v)]

lemma tree_deg (v : V) : (tree.neighborSet v).encard = 3 := by
  have h₁ : par v ∉ ({child false v, child true v} : Set V) := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨(child_ne_par false v).symm, (child_ne_par true v).symm⟩
  have h₂ : child false v ∉ ({child true v} : Set V) := by simpa using child_ne v
  rw [neighbors, encard_insert_of_notMem h₁, encard_insert_of_notMem h₂, encard_singleton]
  norm_num

lemma adj_par (v : V) : tree.Adj v (par v) := (adj_def _ _).mpr (Or.inl rfl)
def edgeAt (v : V) : E := ⟨s(v, par v), adj_par v⟩

lemma edgeAt_inj : Function.Injective edgeAt := by
  intro v w h
  have H := congrArg Subtype.val h
  change s(v, par v) = s(w, par w) at H
  rw [Sym2.eq_iff] at H
  rcases H with h | ⟨h₁, h₂⟩
  · exact h.1
  · have h := ht_par v
    have h' := ht_par w
    rw [← h₁] at h'
    rw [h₂] at h
    omega

lemma edgeAt_surj : Function.Surjective edgeAt := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | h a b =>
    change tree.Adj a b at he
    rw [adj_def] at he
    rcases he with h | h
    · exact ⟨a, Subtype.ext (by simp [edgeAt,h])⟩
    · exact ⟨b, Subtype.ext (by simp [edgeAt,h,Sym2.eq_swap])⟩

def translate (n : ℤ) : tree ≃g tree where
  toEquiv :=
    { toFun := fun v => (v.1 + n, v.2)
      invFun := fun v => (v.1 - n, v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  map_rel_iff' := by
    intro a b
    rw [adj_def, adj_def]
    have H (v : V) : par (v.1 + n, v.2) = ((par v).1 + n, (par v).2) := by
      rcases v with ⟨i, _ | (_ | ⟨b,l⟩)⟩ <;> simp [par] <;> omega
    change (par (a.1+n,a.2) = (b.1+n,b.2) ∨ par (b.1+n,b.2) = (a.1+n,a.2)) ↔ _
    simp [H, Prod.ext_iff]

def axis (j : ℤ) : E := edgeAt (j, none)
lemma axis_inj : Function.Injective axis := fun _ _ h => congrArg Prod.fst (edgeAt_inj h)
lemma axis_map (n j : ℤ) : (translate n).mapEdgeSet (axis j) = axis (j+n) := by
  apply Subtype.ext
  change s((j+n,none),(j-1+n,none)) = s((j+n,none),(j+n-1,none))
  rw [show j-1+n = j+n-1 by omega]

noncomputable def inc (v : V) : Finset E := by
  classical
  exact {edgeAt v, edgeAt (child false v), edgeAt (child true v)}

lemma mem_inc (v : V) (e : E) : e ∈ inc v ↔ v ∈ e.val := by
  classical
  obtain ⟨w,rfl⟩ := edgeAt_surj e
  change edgeAt w ∈ inc v ↔ v ∈ s(w,par w)
  simp only [inc, Finset.mem_insert, Finset.mem_singleton, edgeAt_inj.eq_iff, Sym2.mem_iff]
  rw [eq_comm (a := v) (b := par w), children v w, eq_comm (a := v) (b := w)]

lemma inc_pivot (s : Finset V) (hne : s.Nonempty) : ∃ j ∈ s, ∃ i : E,
    ∀ j' ∈ s, i ∈ inc j' ↔ j' = j := by
  obtain ⟨v,hv,hmax⟩ := s.exists_max_image ht hne
  refine ⟨v,hv,edgeAt (child false v), fun w hw => ?_⟩
  have H : w ≠ child false v := by
    intro He
    have a := hmax w hw
    rw [He] at a
    have b := ht_par (child false v)
    rw [par_child] at b
    omega
  rw [mem_inc]
  change w ∈ s(child false v, par (child false v)) ↔ _
  simp [Sym2.mem_iff, par_child, H]

noncomputable def ends (e : E) : Finset V := by
  classical
  exact e.val.toFinset

lemma mem_ends (v : V) (e : E) : v ∈ ends e ↔ v ∈ e.val := by simp [ends]

lemma ends_pivot (s : Finset E) (hne : s.Nonempty) : ∃ j ∈ s, ∃ i : V,
    ∀ j' ∈ s, i ∈ ends j' ↔ j' = j := by
  classical
  let w : E ≃ V := (Equiv.ofBijective edgeAt ⟨edgeAt_inj,edgeAt_surj⟩).symm
  have he (e : E) : edgeAt (w e) = e := (Equiv.ofBijective edgeAt ⟨edgeAt_inj,edgeAt_surj⟩).apply_symm_apply e
  obtain ⟨e,he0,hmax⟩ := s.exists_max_image (ht ∘ w) hne
  refine ⟨e,he0,w e,fun e' he' => ?_⟩
  have H : w e ≠ par (w e') := by
    intro H
    have h := hmax e' he'
    change ht (w e') ≤ ht (w e) at h
    rw [H,ht_par] at h
    omega
  have ha : e'.val = s(w e', par (w e')) := congrArg Subtype.val (he e').symm
  rw [mem_ends, ha, Sym2.mem_iff, or_iff_left H]
  exact w.injective.eq_iff.trans eq_comm

lemma mem_iso_edge (g : tree ≃g tree) (v : V) (e : E) :
    g v ∈ (g.mapEdgeSet e).val ↔ v ∈ e.val := by
  change g v ∈ Sym2.map g e.val ↔ _
  simp [Sym2.mem_map, g.injective.eq_iff]

lemma inc_iso (g : tree ≃g tree) (v : V) :
    (inc v).map g.mapEdgeSet.toEmbedding = inc (g v) := by
  classical
  ext e
  obtain ⟨e,rfl⟩ := g.mapEdgeSet.surjective e
  change g.mapEdgeSet.toEmbedding e ∈ _ ↔ _
  rw [Finset.mem_map']
  rw [mem_inc, mem_inc, mem_iso_edge]

lemma ends_iso (g : tree ≃g tree) (e : E) :
    (ends e).map g.toEquiv.toEmbedding = ends (g.mapEdgeSet e) := by
  classical
  ext v
  obtain ⟨v,rfl⟩ := g.surjective v
  change g.toEquiv.toEmbedding v ∈ _ ↔ _
  rw [Finset.mem_map', mem_ends, mem_ends, mem_iso_edge]

noncomputable def spinB (x : E → Bool) (v : V) := parity (inc v) x
noncomputable def grad (z : V → Bool) (e : E) := parity (ends e) z
noncomputable def spin (x : E → unitInterval) (v : V) := spinB (fun e => bit (x e)) v
noncomputable def factor (x : E → unitInterval) := grad (spin x)
noncomputable abbrev input : Measure (E → unitInterval) := Measure.infinitePi (fun _ => volume)

lemma spinB_shift (g : tree ≃g tree) (x : E → Bool) (v : V) :
    spinB (shift g x) v = spinB x (g.symm v) := by
  rw [spinB, spinB, ← inc_iso g.symm v]
  change (inc v).fold Bool.xor false (x ∘ g.symm.mapEdgeSet.toEmbedding) =
    ((inc v).map g.symm.mapEdgeSet.toEmbedding).fold Bool.xor false x
  rw [Finset.fold_map]

lemma grad_shift (g : tree ≃g tree) (z : V → Bool) :
    grad (fun v => z (g.symm v)) = shift g (grad z) := by
  funext e
  change parity (ends e) (fun v => z (g.symm v)) = parity (ends (g.symm.mapEdgeSet e)) z
  rw [← ends_iso g.symm e]
  exact (Finset.fold_map (op := Bool.xor)).symm

lemma spin_shift (g : tree ≃g tree) (x : E → unitInterval) (v : V) :
    spin (shift g x) v = spin x (g.symm v) := by
  change spinB (shift g (fun e => bit (x e))) v = spinB (fun e => bit (x e)) (g.symm v)
  exact spinB_shift g _ v

lemma factor_shift (g : tree ≃g tree) (x : E → unitInterval) :
    factor (shift g x) = shift g (factor x) := by
  have h : spin (shift g x) = fun v => spin x (g.symm v) := funext (spin_shift g x)
  simp only [factor, h, grad_shift]

lemma factor_mp : MeasurePreserving factor input (bits E) :=
  (parity_mp ends ends_pivot).comp ((parity_mp inc inc_pivot).comp (bits_mp E))

lemma spin_meas (v : V) : Measurable (fun x => spin x v) :=
  (parity_meas (inc v)).comp (bits_mp E).measurable

lemma grad_at (z : V → Bool) (v : V) : grad z (edgeAt v) = Bool.xor (z v) (z (par v)) := by
  classical
  have hn : v ≠ par v := (par_ne v).symm
  have he : ends (edgeAt v) = {v, par v} := by
    ext w
    rw [mem_ends]
    change w ∈ s(v,par v) ↔ _
    simp [Sym2.mem_iff]
  rw [grad, he]
  change ({v, par v} : Finset V).fold Bool.xor false z = _
  rw [Finset.fold_insert (by simpa using hn), Finset.fold_singleton]
  simp

lemma shift_mp {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (g : tree ≃g tree) : MeasurePreserving (shift g) (Measure.infinitePi fun _ : E => m) (Measure.infinitePi fun _ : E => m) := by
  let a := MeasurableEquiv.piCongrLeft (fun _ : E => X) g.mapEdgeSet
  have ha : (a : (E → X) → (E → X)) = shift g := by
    funext x i
    obtain ⟨i,rfl⟩ := g.mapEdgeSet.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    change x i = x (g.mapEdgeSet.symm (g.mapEdgeSet i))
    rw [Equiv.symm_apply_apply]
  rw [← ha]
  exact ⟨a.measurable, Measure.infinitePi_map_piCongrLeft (fun _ : E => m) g.mapEdgeSet⟩

lemma shift_flip (g : tree ≃g tree) (e : E) (x : E → Bool) :
    shift g (flip e x) = flip (g.mapEdgeSet e) (shift g x) := by
  classical
  funext a
  obtain ⟨a,rfl⟩ := g.mapEdgeSet.surjective a
  have H : g.symm.mapEdgeSet (g.mapEdgeSet a) = a := g.mapEdgeSet.symm_apply_apply a
  simp only [shift, flip, H, g.mapEdgeSet.injective.eq_iff]

def finiteAlg (I B : Type*) [MeasurableSpace B] : Set (Set ((I → Bool) × B)) :=
  {t | MeasurableSet t ∧ ∃ s : Finset I, ∀ (x y : (I → Bool) × B),
    x.2 = y.2 → (∀ i ∈ s, x.1 i = y.1 i) → (x ∈ t ↔ y ∈ t)}

lemma finiteAlg_alg (I B : Type*) [MeasurableSpace B] : IsSetAlgebra (finiteAlg I B) := by
  classical
  constructor
  · exact ⟨MeasurableSet.empty, ∅, by simp⟩
  · rintro t ⟨ht,s,hs⟩
    exact ⟨ht.compl, s, fun x y h hx => not_congr (hs x y h hx)⟩
  · rintro t u ⟨ht,s,hs⟩ ⟨hu,r,hr⟩
    refine ⟨ht.union hu, s ∪ r, fun x y h hx => ?_⟩
    exact or_congr (hs x y h (fun i hi => hx i (Finset.mem_union_left _ hi)))
      (hr x y h (fun i hi => hx i (Finset.mem_union_right _ hi)))

lemma finiteAlg_gen (I B : Type*) [MeasurableSpace B] :
    MeasurableSpace.generateFrom (finiteAlg I B) = (inferInstance : MeasurableSpace ((I → Bool) × B)) := by
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le (fun t ht => ht.1)
  · let C := measurableCylinders (fun _ : I => Bool)
    let D := {s : Set B | MeasurableSet s}
    have hD : MeasurableSpace.generateFrom D = (inferInstance : MeasurableSpace B) := by
      apply le_antisymm (MeasurableSpace.generateFrom_le fun _ h => h)
      exact fun s hs => MeasurableSpace.measurableSet_generateFrom (s := D) hs
    have hC' : IsCountablySpanning C := by
      refine ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders (fun _ : I => Bool), ?_⟩
      ext x; exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨(0:ℕ),mem_univ _⟩⟩
    have hD' : IsCountablySpanning D := by
      refine ⟨fun _ => univ, fun _ => MeasurableSet.univ, ?_⟩
      ext x; exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨(0:ℕ),mem_univ _⟩⟩
    rw [← generateFrom_eq_prod (generateFrom_measurableCylinders (α := fun _ : I => Bool)) hD hC' hD']
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨u,hu,v,hv,rfl⟩
    obtain ⟨s,S,hS,rfl⟩ := (mem_measurableCylinders u).mp hu
    refine ⟨hS.cylinder.prod hv, s, fun x y h hx => ?_⟩
    have H : (fun i : s => x.1 i) = (fun i : s => y.1 i) := funext fun i => hx i i.property
    change ((fun i : s => x.1 i) ∈ S ∧ x.2 ∈ v) ↔ ((fun i : s => y.1 i) ∈ S ∧ y.2 ∈ v)
    rw [H,h]

lemma small_flips {I B : Type*} [MeasurableSpace B]
    (ρ : Measure ((I → Bool) × B)) [IsProbabilityMeasure ρ]
    (hflip : ∀ i : I, MeasurePreserving (Prod.map (flip i) id) ρ ρ)
    (u : (I → Bool) × B → Bool) (hu : Measurable u) :
    ∃ s : Finset I, ∀ i ∉ s,
      ρ {x | u (Prod.map (flip i) id x) ≠ u x} < ENNReal.ofReal (1/2 : ℝ) := by
  let U := u ⁻¹' {true}
  have hU : MeasurableSet U := hu (measurableSet_singleton _)
  have hc : ∃ (D : Set (Set ((I → Bool) × B))), D.Countable ∧ D ⊆ finiteAlg I B ∧ ρ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (finiteAlg_alg I B).univ_mem, by simp⟩
  obtain ⟨T, ⟨hT,s,hs⟩, hclose⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := ρ) (finiteAlg_alg I B).isSetRing hc (finiteAlg_gen I B).symm hU
      (ε := ENNReal.ofReal (1/4 : ℝ)) (by positivity)
  refine ⟨s, fun i hi => ?_⟩
  let F : (I → Bool) × B → (I → Bool) × B := Prod.map (flip i) id
  have hFT : F ⁻¹' T = T := by
    ext x
    exact hs (F x) x rfl (fun j hj => flip_other (by rintro rfl; exact hi hj) x.1)
  have hD : F ⁻¹' symmDiff T U = symmDiff T (F ⁻¹' U) := by rw [preimage_symmDiff, hFT]
  have hpre := (hflip i).measure_preimage (hT.symmDiff hU).nullMeasurableSet
  change ρ (F ⁻¹' symmDiff T U) = _ at hpre
  rw [hD] at hpre
  have hEq : {x | u (F x) ≠ u x} = symmDiff U (F ⁻¹' U) := by
    ext x
    change (u (F x) ≠ u x) ↔ (u x = true ∧ ¬u (F x) = true) ∨ (u (F x) = true ∧ ¬u x = true)
    cases u x <;> cases u (F x) <;> simp
  change ρ {x | u (F x) ≠ u x} < _
  rw [hEq]
  refine (measure_symmDiff_le U T (F ⁻¹' U)).trans_lt ?_
  rw [symmDiff_comm U T, hpre]
  have hnum : (1/4 : ℝ) + 1/4 = 1/2 := by norm_num
  rw [← hnum, ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (0:ℝ) ≤ 1/4)]
  exact ENNReal.add_lt_add hclose hclose

lemma fresh_indices {I : Type*} (e : ℤ → I) (he : Function.Injective e) (s : Finset I) :
    ∃ n : ℕ, e ((n : ℤ)+1) ∉ s ∧ e (-(n : ℤ)-1) ∉ s := by
  have hA : Set.Finite ((fun n : ℕ => e ((n : ℤ)+1)) ⁻¹' (↑s : Set I)) :=
    s.finite_toSet.preimage (fun a _ b _ h => by have H := he h; omega)
  have hB : Set.Finite ((fun n : ℕ => e (-(n : ℤ)-1)) ⁻¹' (↑s : Set I)) :=
    s.finite_toSet.preimage (fun a _ b _ h => by have H := he h; omega)
  obtain ⟨n, hn⟩ := (hA.union hB).exists_notMem
  exact ⟨n, fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩

lemma xor_delta (a b c d : Bool) (r : Prop) [Decidable r]
    (h : Bool.xor a b = if r then !(Bool.xor c d) else Bool.xor c d) :
    Bool.xor a c = if r then !(Bool.xor b d) else Bool.xor b d := by
  by_cases R : r <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all

lemma one_change {I : Type*} (e : ℤ → I) (he : Function.Injective e)
    (u v : ℕ → Bool) (x : I → Bool) (n : ℕ)
    (H : ∀ j : ℕ, Bool.xor (u (j+1)) (u j) = x (e ((j : ℤ)+1)))
    (H' : ∀ j : ℕ, Bool.xor (v (j+1)) (v j) = flip (e ((n : ℤ)+1)) x (e ((j : ℤ)+1))) :
    v 0 ≠ u 0 ∨ v (2*n+2) ≠ u (2*n+2) := by
  classical
  let d (j : ℕ) := Bool.xor (v j) (u j)
  have step (j : ℕ) : d (j+1) = if j = n then !d j else d j := by
    apply xor_delta
    rw [H', H]
    have eq : e ((j : ℤ)+1) = e ((n : ℤ)+1) ↔ j = n := by rw [he.eq_iff]; omega
    simp [flip,eq]
  have d_eq (j : ℕ) : d j = if n < j then !d 0 else d 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [step, ih]
      by_cases E : j = n
      · subst j; simp
      · have hh : n < j+1 ↔ n < j := by omega
        simp [E,hh]
  by_contra! hf
  have H0 : d 0 = false := by simp [d, hf.1]
  have Hn : d (2*n+2) = false := by simp [d, hf.2]
  rw [d_eq, if_pos (by omega), H0] at Hn
  cases Hn

lemma product_obstruction {I B : Type*} [MeasurableSpace B]
    (ρ : Measure ((I → Bool) × B)) [IsProbabilityMeasure ρ]
    (hflip : ∀ i : I, MeasurePreserving (Prod.map (flip i) id) ρ ρ)
    (e : ℤ → I) (he : Function.Injective e)
    (U : ((I → Bool) × B) → ℕ → Bool)
    (hU : ∀ j, Measurable (fun y => U y j))
    (hgrad : ∀ᵐ y ∂ρ, ∀ j : ℕ, Bool.xor (U y (j+1)) (U y j) = y.1 (e ((j : ℤ)+1)))
    (P : ℕ → ((I → Bool) × B) → ((I → Bool) × B))
    (hP : ∀ i, MeasurePreserving (P i) ρ ρ)
    (htrans : ∀ i : ℕ, ∀ᵐ y ∂ρ, U (P i y) 0 = U y i)
    (hcomm : ∀ (i : ℕ) (j : ℤ) y, P i (Prod.map (flip (e j)) id y) =
      Prod.map (flip (e (j-i))) id (P i y)) : False := by
  obtain ⟨s,hs⟩ := small_flips ρ hflip (fun y => U y 0) (hU 0)
  obtain ⟨n,hn,hn'⟩ := fresh_indices e he s
  let j : ℤ := (n : ℤ)+1
  let L : ℕ := 2*n+2
  let F : (I → Bool) × B → (I → Bool) × B := Prod.map (flip (e j)) id
  let F' : (I → Bool) × B → (I → Bool) × B := Prod.map (flip (e (j-L))) id
  have hF : MeasurePreserving F ρ ρ := hflip _
  have hsmall : ρ {y | U (F y) 0 ≠ U y 0} < ENNReal.ofReal (1/2 : ℝ) := hs _ hn
  have H : j - (L : ℤ) = -(n : ℤ)-1 := by dsimp [j,L]; omega
  have hsmall' : ρ {y | U (F' y) 0 ≠ U y 0} < ENNReal.ofReal (1/2 : ℝ) := hs _ (by rw [H]; exact hn')
  have ha : ∀ᵐ y ∂ρ, U (F y) L ≠ U y L ↔ U (F' (P L y)) 0 ≠ U (P L y) 0 := by
    filter_upwards [htrans L, hF.quasiMeasurePreserving.ae (htrans L)] with y hy hy'
    rw [← hy, ← hy', hcomm L j]
  have hmeas : MeasurableSet {y | U (F' y) 0 ≠ U y 0} :=
    (measurableSet_eq_fun ((hU 0).comp (hflip _).measurable) (hU 0)).compl
  have heq : ρ {y | U (F y) L ≠ U y L} = ρ (P L ⁻¹' {y | U (F' y) 0 ≠ U y 0}) :=
    measure_congr (ha.mono fun y hy => propext hy)
  rw [(hP L).measure_preimage hmeas.nullMeasurableSet] at heq
  have hfull : ∀ᵐ y ∂ρ, y ∈ {y | U (F y) 0 ≠ U y 0} ∪ {y | U (F y) L ≠ U y L} := by
    filter_upwards [hgrad, hF.quasiMeasurePreserving.ae hgrad] with y hy hy'
    exact one_change e he (U y) (U (F y)) y.1 n hy hy'
  have hmass : ρ ({y | U (F y) 0 ≠ U y 0} ∪ {y | U (F y) L ≠ U y L}) = 1 := by
    rw [← measure_univ (μ := ρ)]
    apply measure_congr
    filter_upwards [hfull] with y hy
    exact propext (iff_of_true hy (mem_univ y))
  have hub := measure_union_le (μ := ρ) {y | U (F y) 0 ≠ U y 0} {y | U (F y) L ≠ U y L}
  rw [hmass, heq] at hub
  have hlt := ENNReal.add_lt_add hsmall hsmall'
  rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2), show (1/2:ℝ)+1/2=1 by norm_num, ENNReal.ofReal_one] at hlt
  exact (not_lt_of_ge hub) hlt

end Work231932

open Work231932 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231932.main) := by
  intro h
  obtain ⟨A, ms, m, hm, h, k, hh, hk, hleft, hright, hequiv, hfirst⟩ :=
    h V tree ⟨tree_conn,tree_acyc⟩ tree_deg half (by norm_num [half]) (by norm_num [half]) factor factor_mp factor_shift
  letI : MeasurableSpace A := ms
  let mA : Measure (E → A) := m
  let ρ := (bits E).prod mA
  have hρ : IsProbabilityMeasure ρ := by dsimp [ρ,mA]; infer_instance
  let g (n : ℕ) := Work231932.translate (-(n : ℤ))
  let P (n : ℕ) : ((E → Bool) × (E → A)) → ((E → Bool) × (E → A)) := Prod.map (shift (g n)) (shift (g n))
  let U (y : (E → Bool) × (E → A)) (n : ℕ) : Bool := spin (k y) ((n : ℤ),none)
  have hP (n : ℕ) : MeasurePreserving (P n) ρ ρ := (shift_mp fair (g n)).prod (hm (g n))
  refine product_obstruction ρ (fun e => (flip_mp e).prod (MeasurePreserving.id mA)) axis axis_inj U
    (fun i => (spin_meas ((i : ℤ),none)).comp hk.measurable) ?_ P hP ?_ ?_
  · filter_upwards [hk.quasiMeasurePreserving.ae hfirst, hright] with y hy hy'
    intro j
    rw [hy'] at hy
    have H := congrFun hy (axis ((j : ℤ)+1))
    change grad (spin (k y)) (edgeAt ((j : ℤ)+1, none)) = _ at H
    rw [grad_at] at H
    simpa [U,par,Nat.cast_add] using H
  · intro i
    have hs : MeasurePreserving (shift (g i)) input input := shift_mp volume (g i)
    have H : ∀ᵐ y ∂ρ, k (P i y) = shift (g i) (k y) := by
      filter_upwards [hk.quasiMeasurePreserving.ae (hequiv (g i)), hright,
        (hs.comp hk).quasiMeasurePreserving.ae hleft] with y hy hy' hy''
      rw [hy'] at hy
      change h (shift (g i) (k y)) = P i y at hy
      rw [← hy]
      exact hy''
    filter_upwards [H] with y hy
    change spin (k (P i y)) (0,none) = spin (k y) ((i : ℤ),none)
    rw [hy, spin_shift]
    change spin (k y) (0 - (-(i : ℤ)),none) = _
    simp
  · intro i j y
    apply Prod.ext
    · change shift (g i) (flip (axis j) y.1) = flip (axis (j-i)) (shift (g i) y.1)
      rw [shift_flip]
      congr 1
      change (Work231932.translate (-(i : ℤ))).mapEdgeSet (axis j) = _
      rw [axis_map, sub_eq_add_neg]
    · rfl