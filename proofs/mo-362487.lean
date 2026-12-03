import OMAStatements.S_mo_362487

open Set Filter Topology
open scoped Topology

namespace OMA.S_mo_362487

abbrev X := ℕ → Bool
abbrev I := Fin 3

def varied {ι : Type} (v : ι → Bool) : Prop := ∀ b, ¬ ∀ i, v i = b

lemma varied_of_ne {ι : Type} {v : ι → Bool} {i j : ι} (h : v i ≠ v j) : varied v := by
  intro b hb
  exact h ((hb i).trans (hb j).symm)

lemma bool_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

lemma other (i : I) : ∃ j : I, j ≠ i := by fin_cases i <;> decide
lemma third {i j : I} (h : i ≠ j) : ∃ a : I, a ≠ i ∧ a ≠ j := by
  fin_cases i <;> fin_cases j <;> first | (exfalso; exact h rfl) | decide

def flip {J : Type} (x : J → Bool) : J → Bool := fun j => !x j

lemma xor_cancel {a b c : Bool} (h : (a ^^ c) = b) : a = (b ^^ c) := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma xor_not (a c : Bool) : ((!a) ^^ c) = !(a ^^ c) := by cases a <;> cases c <;> rfl

lemma unary_of_varied {J : Type} [Finite J] (f : (J → Bool) → Bool)
    (hf : ∀ x : I → J → Bool, (∀ j, varied (fun i => x i j)) → varied (fun i => f (x i))) :
    ∃ m : J, ∃ g : Bool → Bool, ∀ x, f x = g (x m) := by
  classical
  have hd (x : J → Bool) : f (flip x) = !f x := by
    let w : I → J → Bool := fun i => if i = 0 then flip x else x
    have he := hf w (fun j => varied_of_ne (i := 0) (j := 1) (by simp [w, flip]))
    apply bool_not_of_ne
    intro h
    apply he (f x)
    intro i
    fin_cases i <;> simp [w, h]
  let g : (J → Bool) → Bool := fun x => f x ^^ f (fun _ => false)
  have gz : g (fun _ => false) = false := by simp [g]
  have gd (x : J → Bool) : g (flip x) = !g x := by simpa only [g, hd] using xor_not (f x) (f fun _ => false)
  have gv (x : I → J → Bool) (hx : ∀ j, varied (fun i => x i j)) : varied (fun i => g (x i)) := by
    intro b hb
    apply hf x hx (b ^^ f (fun _ => false))
    intro i
    exact xor_cancel (hb i)
  have gm (x y : J → Bool) (hx : g x = true) (hy : g y = true) : g (fun j => x j && y j) = true := by
    let z : J → Bool := fun j => x j && y j
    let w : I → J → Bool := fun i => if i = 0 then x else if i = 1 then y else flip z
    have hw (j : J) : varied (fun i => w i j) := by
      intro b hb
      have h0 := hb 0
      have h1 := hb 1
      have h2 := hb 2
      simp [w, flip, z] at h0 h1 h2
      simp_all
    have ht := gv w hw
    by_contra h
    have hn : g z = false := by cases h' : g z <;> simp_all [z]
    apply ht true
    intro i
    fin_cases i <;> simp [w, hx, hy, gd, hn]
  have gu (x y : J → Bool) (hx : g x = false) (hy : g y = false) : g (fun j => x j || y j) = false := by
    have h := gm (flip x) (flip y) (by simp [gd, hx]) (by simp [gd, hy])
    have he : (fun j => flip x j && flip y j) = flip (fun j => x j || y j) := by
      funext j
      cases x j <;> cases y j <;> simp_all [flip]
    rw [he, gd] at h
    simpa using h
  let e (s : Finset J) : J → Bool := fun j => decide (j ∈ s)
  let _ := Fintype.ofFinite J
  have hone : ∃ m : J, g (e {m}) = true := by
    by_contra! h
    have hall (s : Finset J) : g (e s) = false := by
      induction s using Finset.induction_on with
      | empty => simpa [e] using gz
      | insert a s _ ih =>
        have he : e (insert a s) = fun j => e {a} j || e s j := by
          funext j
          simp [e, Finset.mem_insert]
        rw [he]
        exact gu _ _ (by cases h' : g (e {a}) <;> simp_all) ih
    have hu : e Finset.univ = flip (fun _ => false) := by funext j; simp [e, flip]
    simpa [hu, gd, gz] using hall Finset.univ
  obtain ⟨m, hm⟩ := hone
  have hit (x : J → Bool) (hx : x m = true) : g x = true := by
    by_contra hn
    have hfalse : g x = false := by cases h : g x <;> simp_all
    have h := gm (e {m}) (flip x) hm (by simp [gd, hfalse])
    have he : (fun j => e {m} j && flip x j) = fun _ => false := by
      funext j
      by_cases hj : j = m <;> simp_all [e, flip]
    rw [he, gz] at h
    contradiction
  have hg (x : J → Bool) : g x = x m := by
    cases h : x m
    · have hh := hit (flip x) (by simp [flip, h])
      simpa [gd] using hh
    · exact hit x h
  exact ⟨m, fun b => b ^^ f (fun _ => false), fun x => xor_cancel (hg x)⟩

abbrev Letter := {v : I → Bool // varied v}
abbrev Trip := ℕ → Letter

def row (i : I) (t : Trip) : X := fun k => (t k).val i

lemma row_cont (i : I) : Continuous (row i) := by
  exact continuous_pi (fun k => (continuous_of_discreteTopology (f := fun l : Letter => l.val i)).comp (continuous_apply k))

lemma row_open (i : I) : IsOpenMap (row i) := by
  change IsOpenMap (Pi.map (fun _ : ℕ => fun l : Letter => l.val i))
  apply IsOpenMap.piMap
  · intro k s hs
    exact isOpen_discrete _
  · apply Filter.Eventually.of_forall
    intro k b
    obtain ⟨j, hj⟩ := other i
    let v : I → Bool := fun a => if a = i then b else !b
    have hi : v i = b := if_pos rfl
    have hj' : v j = !b := if_neg hj
    exact ⟨⟨v, varied_of_ne (i := i) (j := j) (by rw [hi, hj']; cases b <;> decide)⟩, hi⟩

def cyl {A : Type} (K : ℕ) (p : ℕ → A) : Set (ℕ → A) := {x | ∀ k < K, x k = p k}

lemma cyl_self {A : Type} (K : ℕ) (p : ℕ → A) : p ∈ cyl K p := fun _ _ => rfl

lemma cyl_clopen {A : Type} [TopologicalSpace A] [DiscreteTopology A] (K : ℕ) (p : ℕ → A) : IsClopen (cyl K p) := by
  have he : cyl K p = (Set.Iio K).pi (fun k => {p k}) := by ext x; simp [cyl]
  rw [he]
  exact ⟨isClosed_set_pi (fun _ _ => isClosed_singleton), isOpen_set_pi (Set.finite_Iio K) (fun _ _ => isOpen_discrete _)⟩

lemma cyl_inside {A : Type} [TopologicalSpace A] {W : Set (ℕ → A)} (hW : IsOpen W) {p : ℕ → A} (hp : p ∈ W) : ∃ K, cyl K p ⊆ W := by
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hW p hp
  refine ⟨I.sup id + 1, fun x hx => hsub ?_⟩
  intro k hk
  have hki : k ∈ I := hk
  rw [hx k (Nat.lt_succ_of_le (Finset.le_sup (f := id) hki))]
  exact (hu k hki).2

lemma dense_cyl {A : Type} [TopologicalSpace A] [DiscreteTopology A] {D : Set (ℕ → A)} (hD : Dense D) (K : ℕ) (p : ℕ → A) : ∃ x ∈ D, x ∈ cyl K p := by
  obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty _ (cyl_clopen K p).isOpen ⟨p, cyl_self K p⟩
  exact ⟨x, hxD, hx⟩

lemma fill_column (x : I → Bool) (s : I → Prop) (h : (∀ i, s i) → varied x) :
    ∃ l : Letter, ∀ i, s i → l.val i = x i := by
  classical
  by_cases ha : ∀ i, s i
  · exact ⟨⟨x, h ha⟩, fun _ _ => rfl⟩
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := other i
    let v (a : I) := if a = i then !x j else x a
    have hv : varied v := varied_of_ne (i := i) (j := j) (by simp [v, hj])
    refine ⟨⟨v, hv⟩, fun a ha => ?_⟩
    change (if a = i then !x j else x a) = x a
    apply if_neg
    intro e
    subst a
    exact hi ha

lemma splice {D : Set Trip} (hd : Dense D) (K : ℕ) (t₀ : Trip)
    (x : I → X) (l : I → ℕ) (hK : ∀ i, K ≤ l i)
    (hx : ∀ i, x i ∈ cyl K (row i t₀))
    (hvar : ∀ k ≥ K, (∀ i, k < l i) → varied (fun i => x i k)) :
    ∃ t ∈ D, t ∈ cyl K t₀ ∧ ∀ i, row i t ∈ cyl (l i) (x i) := by
  classical
  have H (k : ℕ) : ∃ a : Letter, (k < K → a = t₀ k) ∧ ∀ i, k < l i → a.val i = x i k := by
    by_cases h : k < K
    · exact ⟨t₀ k, fun _ => rfl, fun i _ => (hx i k h).symm⟩
    · obtain ⟨a, ha⟩ := fill_column (fun i => x i k) (fun i => k < l i) (hvar k (Nat.le_of_not_gt h))
      exact ⟨a, fun hf => (h hf).elim, ha⟩
  choose p hp hq using H
  obtain ⟨t, ht, ht'⟩ := dense_cyl hd (Finset.univ.sup l) p
  have hs (i : I) : l i ≤ Finset.univ.sup l := Finset.le_sup (Finset.mem_univ i)
  refine ⟨t, ht, fun k hk => (ht' k (lt_of_lt_of_le hk ((hK 0).trans (hs 0)))).trans (hp k hk), ?_⟩
  intro i k hk
  exact (congrArg (fun a : Letter => a.val i) (ht' k (hk.trans_le (hs i)))).trans (hq k i hk)

def flipFrom (K : ℕ) (x : X) : X := fun k => if k < K then x k else !x k

lemma flipFrom_invol (K : ℕ) : Function.Involutive (flipFrom K) := by
  intro x
  funext k
  by_cases h : k < K <;> simp [flipFrom, h]

lemma flipFrom_cont (K : ℕ) : Continuous (flipFrom K) := by
  apply continuous_pi
  intro k
  let f : Bool → Bool := fun b => if k < K then b else !b
  exact (continuous_of_discreteTopology (f := f)).comp (continuous_apply k)

lemma flipFrom_open (K : ℕ) : IsOpenMap (flipFrom K) := by
  intro U hU
  have he : flipFrom K '' U = flipFrom K ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Set.mem_preimage, flipFrom_invol K y] using hy
    · intro hx
      exact ⟨flipFrom K x, hx, flipFrom_invol K x⟩
  rw [he]
  exact hU.preimage (flipFrom_cont K)

abbrev Pres (Γ : X → X) := ∀ A : Set X, AlmostDisjointFamily A → AlmostDisjointFamily (Γ '' A)

lemma tail_varied {ι : Type} {Γ : X → X} (hΓ : Pres Γ) (x : ι → X) (K : ℕ)
    (hx : ∀ k ≥ K, varied (fun i => x i k)) : ∃ N, ∀ n ≥ N, varied (fun i => Γ (x i) n) := by
  have ha : AlmostDisjointFamily (range x) := by
    intro b
    refine (Set.finite_Iio K).subset ?_
    intro k hk
    by_contra h
    exact hx k (Nat.le_of_not_gt h) b (fun i => hk _ (mem_range_self i))
  have hb (b : Bool) : {n : ℕ | ∀ i, Γ (x i) n = b}.Finite := by
    apply (hΓ (range x) ha b).subset
    intro n hn y hy
    obtain ⟨z, ⟨i, rfl⟩, rfl⟩ := hy
    exact hn i
  let S := (hb false).toFinset ∪ (hb true).toFinset
  refine ⟨S.sup id + 1, fun n hn b h => ?_⟩
  have H : n ∈ S := by cases b <;> simp [S, h]
  have hh : n ≤ S.sup id := Finset.le_sup (f := id) H
  omega

lemma anchor {Γ : X → X} (hΓ : Pres Γ) {G : Set X} (hG : G ∈ residual X) (K : ℕ) (p : X) :
    ∃ N, ∀ n ≥ N, ∀ b, ∃ x ∈ G ∩ cyl K p, Γ x n = b := by
  have hr : G ∩ (flipFrom K ⁻¹' G) ∈ residual X := inter_mem hG (tendsto_residual_of_isOpenMap (flipFrom_cont K) (flipFrom_open K) hG)
  obtain ⟨x, hx, hxK⟩ := dense_cyl (dense_of_mem_residual hr) K p
  let w (b : Bool) := if b then x else flipFrom K x
  have hw (b : Bool) : w b ∈ G ∩ cyl K p := by
    cases b
    · exact ⟨hx.2, fun k hk => by simpa [w, flipFrom, hk] using hxK k hk⟩
    · exact ⟨hx.1, hxK⟩
  obtain ⟨N, hN⟩ := tail_varied hΓ w K (fun k hk => varied_of_ne (i := true) (j := false) (by simp [w, flipFrom, Nat.not_lt.mpr hk]))
  refine ⟨N, fun n hn b => ?_⟩
  have h := hN n hn (!b)
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact ⟨w i, hw i, by cases b <;> simpa using hi⟩

lemma open_bits {Γ : X → X} (hΓ : Measurable Γ) :
    ∃ (G : Set X) (O : ℕ → Bool → Set X), G ∈ residual X ∧ (∀ n b, IsOpen (O n b)) ∧
       ∀ x ∈ G, ∀ n b, Γ x n = b ↔ x ∈ O n b := by
  have h (n : ℕ) (b : Bool) : ∃ U : Set X, IsOpen U ∧
        ∀ᶠ x in residual X, Γ x n = b ↔ x ∈ U := by
    have hm : MeasurableSet {x : X | Γ x n = b} := by
      exact ((measurable_pi_apply n).comp hΓ) (measurableSet_singleton b)
    obtain ⟨U, hU, he⟩ := hm.residualEq_isOpen
    exact ⟨U, hU, he.mono (fun _ hx => Iff.of_eq hx)⟩
  choose O ho he using h
  refine ⟨{x | ∀ n b, Γ x n = b ↔ x ∈ O n b}, O, ?_, ho, fun _ hx => hx⟩
  exact eventually_countable_forall.mpr (fun n => eventually_countable_forall.mpr (he n))

lemma uniform_trip {Γ : X → X} (hΓ : Pres Γ) {G : Set X} {O : ℕ → Bool → Set X}
    (hG : G ∈ residual X) (hO : ∀ n b, IsOpen (O n b)) (he : ∀ x ∈ G, ∀ n b, Γ x n = b ↔ x ∈ O n b) :
    ∃ (D : Set Trip) (K : ℕ) (t₀ : Trip) (N : ℕ), Dense D ∧ (∀ t ∈ D, ∀ i, row i t ∈ G) ∧
      ∀ t ∈ D, t ∈ cyl K t₀ → ∀ n ≥ N, varied (fun i => Γ (row i t) n) := by
  have hr : ∀ᶠ t in residual Trip, ∀ i, row i t ∈ G :=
    eventually_countable_forall.mpr (fun i => tendsto_residual_of_isOpenMap (row_cont i) (row_open i) hG)
  obtain ⟨D, hδ, hd, hrows⟩ := eventually_residual.mp hr
  let C (N : ℕ) : Set Trip := (⋃ (n : ℕ) (_ : N ≤ n) (b : Bool), ⋂ i : I, row i ⁻¹' O n b)ᶜ
  have hc (N : ℕ) : IsClosed (C N) := by
    apply IsOpen.isClosed_compl
    exact isOpen_iUnion (fun n => isOpen_iUnion (fun _ => isOpen_iUnion (fun b => isOpen_iInter_of_finite (fun i => (hO n b).preimage (row_cont i)))))
  have H (N : ℕ) (t : Trip) (ht : t ∈ D) : t ∈ C N ↔ ∀ n ≥ N, varied (fun i => Γ (row i t) n) := by
    simp [C, varied, fun i n b => he (row i t) (hrows t ht i) n b]
  have hcov : D ⊆ ⋃ N, C N := by
    intro t ht
    obtain ⟨N, hN⟩ := tail_varied hΓ (fun i => row i t) 0 (fun k _ => (t k).property)
    exact mem_iUnion.mpr ⟨N, (H N t ht).mpr hN⟩
  have hne : Nonempty Trip := by
    have h : varied (fun i : I => i == 0) := varied_of_ne (i := 0) (j := 1) (by decide)
    exact ⟨fun _ => ⟨_, h⟩⟩
  obtain ⟨t₀, ht₀⟩ := (hδ.dense_iUnion_interior_of_closed hd hc hcov).nonempty
  obtain ⟨N, hN⟩ := mem_iUnion.mp ht₀
  obtain ⟨K, hK⟩ := cyl_inside isOpen_interior hN
  exact ⟨D, K, t₀, N, hd, hrows, fun t ht htK => (H N t ht).mp (interior_subset (hK htK))⟩

abbrev Tail (K L : ℕ) := {j : Fin L // K ≤ j.val}
def readTail (K L : ℕ) (x : X) : Tail K L → Bool := fun j => x j.val.val

set_option maxHeartbeats 500000 in
lemma reduce_uniform {D : Set Trip} {G : Set X} (hG : Dense G) (hd : Dense D) (K : ℕ) (t₀ : Trip) (F : X → Bool)
    (hrows : ∀ t ∈ D, ∀ i, row i t ∈ G)
    (hu : ∀ t ∈ D, t ∈ cyl K t₀ → varied (fun i => F (row i t)))
    (hanchor : ∀ i b, ∃ x ∈ G ∩ cyl K (row i t₀), F x = b)
    (hloc : ∀ x ∈ G, ∃ l ≥ K, ∀ y ∈ G, y ∈ cyl l x → F y = F x) :
    ∃ (L : ℕ) (f : (Tail K L → Bool) → Bool),
      (∀ x ∈ G ∩ cyl K (row 0 t₀), F x = f (readTail K L x)) ∧
      ∀ w : I → Tail K L → Bool, (∀ j, varied (fun i => w i j)) → varied (fun i => f (w i)) := by
  classical
  let P (i : I) := G ∩ cyl K (row i t₀)
  have H (x : I → X) (l : I → ℕ) (hx : ∀ i, x i ∈ P i) (hkl : ∀ i, K ≤ l i)
      (hy : ∀ i y, y ∈ G → y ∈ cyl (l i) (x i) → F y = F (x i))
      (hv : ∀ k ≥ K, (∀ i, k < l i) → varied (fun i => x i k)) : varied (fun i => F (x i)) := by
    obtain ⟨t, ht, htK, htrow⟩ := splice hd K t₀ x l hkl (fun i => (hx i).2) hv
    intro b hb
    exact hu t ht htK b (fun i => (hy i _ (hrows t ht i) (htrow i)).trans (hb i))
  choose a ha hb using (show ∀ p : I × Bool, ∃ x ∈ P p.1, F x = p.2 from fun p => hanchor p.1 p.2)
  choose al hal har using fun p => hloc (a p) (ha p).1
  let L : ℕ := max K (Finset.univ.sup al)
  have hKL : K ≤ L := le_max_left _ _
  have hL (p : I × Bool) : al p ≤ L := (Finset.le_sup (Finset.mem_univ p)).trans (le_max_right _ _)
  let r := readTail K L
  have hpair {i j : I} (hij : i ≠ j) {x y : X} (hx : x ∈ P i) (hy : y ∈ P j)
      (hxy : r y = flip (r x)) : F x ≠ F y := by
    intro h
    let b := F x
    obtain ⟨s, hsi, hsj⟩ := third hij
    obtain ⟨lx, hlx, hxloc⟩ := hloc x hx.1
    obtain ⟨ly, hly, hyloc⟩ := hloc y hy.1
    let z (d : I) := if d = i then x else if d = j then y else a (d, b)
    let l (d : I) := if d = i then lx else if d = j then ly else al (d, b)
    have hz (d : I) : z d ∈ P d := by
      by_cases hdi : d = i
      · subst d; simpa [z] using hx
      by_cases hdj : d = j
      · subst d; simpa [z, hdi] using hy
      · simpa [z, hdi, hdj] using ha (d, b)
    have hk (d : I) : K ≤ l d := by
      by_cases hdi : d = i
      · simpa only [l, if_pos hdi] using hlx
      by_cases hdj : d = j
      · simpa only [l, if_neg hdi, if_pos hdj] using hly
      · simpa only [l, if_neg hdi, if_neg hdj] using hal (d, b)
    have hzloc (d : I) (v : X) (hv : v ∈ G) : v ∈ cyl (l d) (z d) → F v = F (z d) := by
      by_cases hdi : d = i
      · simpa only [z, l, if_pos hdi] using hxloc v hv
      by_cases hdj : d = j
      · simpa only [z, l, if_neg hdi, if_pos hdj] using hyloc v hv
      · simpa only [z, l, if_neg hdi, if_neg hdj] using har (d, b) v hv
    have hvar (k : ℕ) (hk : K ≤ k) (hAll : ∀ d, k < l d) : varied (fun d => z d k) := by
      have hs : k < al (s, b) := by simpa [l, hsi, hsj] using hAll s
      have hlt := hs.trans_le (hL (s, b))
      have hcomp : y k = !x k := congrFun hxy ⟨⟨k, hlt⟩, hk⟩
      apply varied_of_ne (i := i) (j := j)
      change z i k ≠ z j k
      rw [show z i = x by simp [z], show z j = y by simp [z, hij.symm], hcomp]
      cases x k <;> decide
    apply H z l hz hk hzloc hvar b
    intro d
    by_cases hdi : d = i
    · simp only [z, if_pos hdi, b]
    by_cases hdj : d = j
    · simpa only [z, if_neg hdi, if_pos hdj] using h.symm
    · simpa only [z, if_neg hdi, if_neg hdj] using hb (d, b)
  have hr (i : I) (v : Tail K L → Bool) : ∃ x ∈ P i, r x = v := by
    let p (k : ℕ) := if hl : k < L then if hk : K ≤ k then v ⟨⟨k, hl⟩, hk⟩ else row i t₀ k else row i t₀ k
    obtain ⟨x, hxG, hxL⟩ := dense_cyl hG L p
    refine ⟨x, ⟨hxG, ?_⟩, ?_⟩
    · intro k hk
      simpa [p, hk.trans_le hKL, Nat.not_le.mpr hk] using hxL k (hk.trans_le hKL)
    · funext j
      exact (hxL j.val.val j.val.isLt).trans (by simp [p, j.val.isLt, j.property])
  have hsame (i : I) {x y : X} (hx : x ∈ P i) (hy : y ∈ P i) (hxy : r x = r y) : F x = F y := by
    obtain ⟨j, hj⟩ := other i
    obtain ⟨z, hz, hzr⟩ := hr j (flip (r x))
    exact (bool_not_of_ne (hpair hj.symm hx hz hzr)).trans
      (bool_not_of_ne (hpair hj.symm hy hz (by rwa [← hxy]))).symm
  choose rep hrep hre using hr
  let f (i : I) (v : Tail K L → Bool) := F (rep i v)
  have hf (i : I) {x : X} (hx : x ∈ P i) : F x = f i (r x) := hsame i hx (hrep i _) (hre i _).symm
  have hcross {i j : I} (hij : i ≠ j) (v : Tail K L → Bool) : f i v = !f j (flip v) := by
    apply bool_not_of_ne (hpair hij (hrep i v) (hrep j (flip v)) ?_)
    rw [hre, hre]
  have he (i : I) (v : Tail K L → Bool) : f i v = f 0 v := by
    fin_cases i
    · rfl
    · exact (hcross (i := 1) (j := 2) (by decide) v).trans (hcross (i := 0) (j := 2) (by decide) v).symm
    · exact (hcross (i := 2) (j := 1) (by decide) v).trans (hcross (i := 0) (j := 1) (by decide) v).symm
  refine ⟨L, f 0, fun x hx => hf 0 hx, fun w hw => ?_⟩
  let x (i : I) := rep i (w i)
  have ha' (i : I) : x i ∈ P i := hrep i _
  have hr' (i : I) : r (x i) = w i := hre i _
  have hh := H x (fun _ => L) ha' (fun _ => hKL) ?_ ?_
  · simpa only [show ∀ i, F (x i) = f i (w i) from fun _ => rfl, he] using hh
  · intro i y hy hyL
    apply hsame i ⟨hy, fun k hk => (hyL k (hk.trans_le hKL)).trans ((ha' i).2 k hk)⟩ (ha' i)
    exact funext (fun j => hyL j.val.val j.val.isLt)
  · intro k hk hall
    let j : Tail K L := ⟨⟨k, hall 0⟩, hk⟩
    have hj (i : I) : x i k = w i j := congrFun (hr' i) j
    simpa only [hj] using hw j

end OMA.S_mo_362487

open OMA.S_mo_362487

theorem OMA.solution : type_of% @OMA.S_mo_362487.main := by
  classical
  intro Γ hΓ hp
  obtain ⟨G, O, hG, hO, he⟩ := open_bits hΓ
  have hdG := dense_of_mem_residual hG
  obtain ⟨D, K, t₀, N₀, hd, hrows, hu⟩ := uniform_trip hp hG hO he
  choose M hM using fun i : I => anchor hp hG K (row i t₀)
  let U := cyl K (row 0 t₀)
  let N := max N₀ (Finset.univ.sup M)
  have ho : IsClopen U := cyl_clopen K (row 0 t₀)
  refine ⟨U, G ∩ U, N, ⟨row 0 t₀, cyl_self _ _⟩, ho, inter_subset_right, ?_, ?_⟩
  · intro x hx
    apply mem_closure_iff.mpr
    intro V hV hxV
    obtain ⟨y, hy, hyG⟩ := hdG.inter_open_nonempty (V ∩ U) (hV.inter ho.isOpen) ⟨x, hxV, hx⟩
    exact ⟨y, hy.1, hyG, hy.2⟩
  · intro n hn
    have ha (i : I) : M i ≤ n := ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right N₀ _)).trans hn
    let F : X → Bool := fun x => Γ x n
    have hloc (x : X) (hx : x ∈ G) : ∃ l ≥ K, ∀ y ∈ G, y ∈ cyl l x → F y = F x := by
      obtain ⟨l, hl⟩ := cyl_inside (hO n (F x)) ((he x hx n (F x)).mp rfl)
      refine ⟨max K l, le_max_left _ _, fun y hy hyL => (he y hy n (F x)).mpr (hl ?_)⟩
      exact fun k hk => hyL k (hk.trans_le (le_max_right _ _))
    obtain ⟨L, f, hf, hv⟩ := reduce_uniform hdG hd K t₀ F hrows
      (fun t ht htK => hu t ht htK n ((le_max_left _ _).trans hn)) (fun i => hM i n (ha i)) hloc
    obtain ⟨m, g, hg⟩ := unary_of_varied f hv
    exact ⟨m.val.val, g, fun x hx => (hf x hx).trans (hg _)⟩