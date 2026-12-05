import OMAStatements.S_mo_428267

namespace OMA.BGAux

abbrev P := ℚ × ℤ
abbrev U := {r : ℚ // 0 ≤ r ∧ r < 1}
abbrev T := U × ℤ
abbrev E := ℚ × T × ℤ

def A : Equiv.Perm P where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp

def C : Equiv.Perm P where
  toFun p := (p.1 / 2, p.2 + 1)
  invFun p := (p.1 * 2, p.2 - 1)
  left_inv p := by simp
  right_inv p := by simp

lemma Apow (n : ℕ) (p : P) : (A ^ n) p = (p.1 + n, p.2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [A, Nat.cast_succ, add_assoc]

lemma Cpow (n : ℕ) (p : P) : ((C ^ n) p).2 = p.2 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((C ^ n) p).2 + 1 = _
    rw [ih]; simp [Nat.cast_succ, add_assoc]

lemma Cconj : C⁻¹ * A * C = A * A := by
  apply Equiv.ext
  intro p
  change ((p.1 / 2 + 1) * 2, p.2 + 1 - 1) = (p.1 + 1 + 1, p.2)
  congr 1 <;> ring

def cc : P ≃ ℚ × ℤ where
  toFun p := (p.1 * (2 : ℚ)^p.2, p.2)
  invFun p := (p.1 / (2 : ℚ)^p.2, p.2)
  left_inv p := by simp [div_eq_mul_inv, zpow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)]
  right_inv p := by simp [div_eq_mul_inv, zpow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)]

def ac : P ≃ T × ℤ where
  toFun p := ((⟨Int.fract p.1, Int.fract_nonneg _, Int.fract_lt_one _⟩, p.2), ⌊p.1⌋)
  invFun p := (p.1.1.val + p.2, p.1.2)
  left_inv p := by change (Int.fract p.1 + ⌊p.1⌋, p.2) = p; simp
  right_inv p := by
    rcases p with ⟨⟨⟨r, hr, hr'⟩, z⟩, n⟩
    have h : ⌊r⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hr, hr'⟩
    simp [Int.fract, h]

lemma cc_C (p : P) : cc (C p) = ((cc p).1, (cc p).2 + 1) := by
  change (p.1 / 2 * (2 : ℚ)^(p.2 + 1), p.2 + 1) = _
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  simp [cc]
  ring

lemma ac_A (p : P) : ac (A p) = ((ac p).1, (ac p).2 + 1) := by
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      change Int.fract (p.1 + 1) = Int.fract p.1
      simp
    · rfl
  · change ⌊p.1 + 1⌋ = ⌊p.1⌋ + 1
    simp

abbrev G := OMA.S_mo_428267.G
abbrev fa := FreeGroup.of (0 : Fin 2)
abbrev fb := FreeGroup.of (1 : Fin 2)
abbrev fr : Set (FreeGroup (Fin 2)) := {OMA.S_mo_428267.rel}
abbrev a : G := PresentedGroup.of (rels := fr) 0
abbrev b : G := PresentedGroup.of (rels := fr) 1
abbrev c : G := b⁻¹ * a * b

def gen (B : Equiv.Perm P) (i : Fin 2) : Equiv.Perm P := if i = 0 then A else B

lemma rel (B : Equiv.Perm P) (hB : B⁻¹ * A * B = C) :
    ∀ r ∈ fr, (FreeGroup.lift (gen B)) r = 1 := by
  intro r hr
  rw [Set.mem_singleton_iff] at hr
  subst r
  have ha : (FreeGroup.lift (gen B)) fa = A := by simp [gen]
  have hb : (FreeGroup.lift (gen B)) fb = B := by simp [gen, show (1 : Fin 2) ≠ 0 by decide]
  change (FreeGroup.lift (gen B)) (fa⁻¹ * (fa⁻¹ * (fb⁻¹ * fa * fb)⁻¹ * fa * (fb⁻¹ * fa * fb))) = 1
  simp only [map_mul, map_inv, ha, hb, hB]
  calc
    A⁻¹ * (A⁻¹ * C⁻¹ * A * C) = A⁻¹ * A⁻¹ * (C⁻¹ * A * C) := by group
    _ = 1 := by rw [Cconj]; group

def act (B : Equiv.Perm P) (hB : B⁻¹ * A * B = C) : G →* Equiv.Perm P :=
  PresentedGroup.toGroup (rel B hB)

lemma act_a (B : Equiv.Perm P) (hB : B⁻¹ * A * B = C) : act B hB a = A := by
  simp [act, gen]

lemma act_b (B : Equiv.Perm P) (hB : B⁻¹ * A * B = C) : act B hB b = B := by
  simp [act, gen, show (1 : Fin 2) ≠ 0 by decide]

lemma act_c (B : Equiv.Perm P) (hB : B⁻¹ * A * B = C) : act B hB c = C := by
  rw [map_mul, map_mul, map_inv, act_b, act_a, hB]

lemma gen_mem (X : Subgroup G) (hX : X ≠ ⊤) : a ∉ X ∨ b ∉ X := by
  by_contra! h
  apply hX
  apply eq_top_iff.mpr
  intro x _
  apply PresentedGroup.generated_by fr X _ x
  intro j
  fin_cases j
  · exact h.1
  · exact h.2

def edge (x y : P) : E := ((cc x).1, (ac y).1, (ac y).2 - (cc x).2)

lemma edge_shift (x y : P) : edge (C x) (A y) = edge x y := by
  simp [edge, cc_C, ac_A]

lemma edge_src {x y z : P} (h : edge x y = edge x z) : y = z := by
  apply ac.injective
  apply Prod.ext
  · exact congrArg (fun e : E => e.2.1) h
  · have h' := congrArg (fun e : E => e.2.2) h
    change (ac y).2 - (cc x).2 = (ac z).2 - (cc x).2 at h'
    omega

lemma edge_dst {x y z : P} (h : edge x z = edge y z) : x = y := by
  apply cc.injective
  apply Prod.ext
  · exact congrArg (fun e : E => e.1) h
  · have h' := congrArg (fun e : E => e.2.2) h
    change (ac z).2 - (cc x).2 = (ac z).2 - (cc y).2 at h'
    omega

lemma completion (S : Set E) (hs : Set.InjOn Prod.fst S)
    (ht : Set.InjOn (fun e => e.2.1) S)
    (hsur : ∀ r : ℚ, ∃ e ∈ S, e.1 = r) (htur : ∀ t : T, ∃ e ∈ S, e.2.1 = t) :
    ∃ B : Equiv.Perm P, (B⁻¹ * A * B = C) ∧ (∀ x y, edge x y ∈ S → B x = y) := by
  classical
  have total (x : P) : ∃ y, edge x y ∈ S := by
    obtain ⟨e, he, h⟩ := hsur (cc x).1
    let y := ac.symm (e.2.1, (cc x).2 + e.2.2)
    have hy : ac y = (e.2.1, (cc x).2 + e.2.2) := ac.apply_symm_apply _
    refine ⟨y, ?_⟩
    have heq : edge x y = e := by simp [edge, hy, ← h]
    exact heq ▸ he
  have surj (y : P) : ∃ x, edge x y ∈ S := by
    obtain ⟨e, he, h⟩ := htur (ac y).1
    let x := cc.symm (e.1, (ac y).2 - e.2.2)
    have hx : cc x = (e.1, (ac y).2 - e.2.2) := cc.apply_symm_apply _
    refine ⟨x, ?_⟩
    have heq : edge x y = e := by simp [edge, hx, ← h]
    exact heq ▸ he
  choose f hf using total
  have spec (x y : P) (h : edge x y ∈ S) : f x = y := edge_src (hs (hf x) h rfl)
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      have hy : edge y (f x) ∈ S := h.symm ▸ hf y
      exact edge_dst (ht (hf x) hy rfl)
    · intro y
      obtain ⟨x, hx⟩ := surj y
      exact ⟨x, spec x y hx⟩
  let B := Equiv.ofBijective f bij
  refine ⟨B, ?_, spec⟩
  apply Equiv.ext
  intro x
  change B.symm (A (B x)) = C x
  apply B.injective
  rw [B.apply_symm_apply]
  exact (spec (C x) (A (B x)) (by rw [edge_shift]; exact hf x)).symm

structure Patch where
  edges : Set E
  fin : edges.Finite
  src : Set.InjOn Prod.fst edges
  dst : Set.InjOn (fun e => e.2.1) edges

lemma insert_inj {V : Type} {f : E → V} {S : Set E} {e : E}
    (h : Set.InjOn f S) (he : ∀ d ∈ S, f d ≠ f e) : Set.InjOn f (insert e S) := by
  intro x hx y hy hxy
  rcases Set.mem_insert_iff.mp hx with hxe | hx'
  · subst x
    rcases Set.mem_insert_iff.mp hy with hye | hy'
    · exact hye.symm
    · exact (he y hy' hxy.symm).elim
  · rcases Set.mem_insert_iff.mp hy with hye | hy'
    · subst y
      exact (he x hx' hxy).elim
    · exact h hx' hy' hxy

def Patch.extend (D : Patch) (e : E)
    (hs : ∀ d ∈ D.edges, d.1 ≠ e.1) (ht : ∀ d ∈ D.edges, d.2.1 ≠ e.2.1) : Patch :=
  ⟨insert e D.edges, D.fin.insert e, insert_inj D.src hs, insert_inj D.dst ht⟩

lemma Patch.le_extend (D : Patch) (e : E) (hs) (ht) :
    D.edges ⊆ (D.extend e hs ht).edges := Set.subset_insert _ _

lemma Patch.mem_extend (D : Patch) (e : E) (hs) (ht) :
    e ∈ (D.extend e hs ht).edges := Set.mem_insert _ _

lemma Patch.src_bound (D : Patch) : ∃ k : ℚ, ∀ d ∈ D.edges, d.1 ≤ k := by
  obtain ⟨k, hk⟩ := (D.fin.image Prod.fst).bddAbove
  exact ⟨k, fun d hd => hk ⟨d, hd, rfl⟩⟩

lemma Patch.dst_bound (D : Patch) : ∃ k : ℤ, ∀ d ∈ D.edges, d.2.1.2 ≤ k := by
  obtain ⟨k, hk⟩ := (D.fin.image (fun d => d.2.1.2)).bddAbove
  exact ⟨k, fun d hd => hk ⟨d, hd, rfl⟩⟩

lemma Patch.addSrc (D : Patch) (x : ℚ) :
    ∃ D' : Patch, D.edges ⊆ D'.edges ∧ ∃ d ∈ D'.edges, d.1 = x := by
  by_cases h : ∃ d ∈ D.edges, d.1 = x
  · exact ⟨D, Set.Subset.rfl, h⟩
  · push Not at h
    obtain ⟨k, hk⟩ := D.dst_bound
    let y : T := (⟨0, by norm_num⟩, k + 1)
    let e : E := (x, y, 0)
    have ht : ∀ d ∈ D.edges, d.2.1 ≠ e.2.1 := by
      intro d hd he
      have H : d.2.1.2 = k + 1 := congrArg Prod.snd he
      linarith [hk d hd]
    exact ⟨D.extend e h ht, D.le_extend e h ht, e, D.mem_extend e h ht, rfl⟩

lemma Patch.addDst (D : Patch) (y : T) :
    ∃ D' : Patch, D.edges ⊆ D'.edges ∧ ∃ d ∈ D'.edges, d.2.1 = y := by
  by_cases h : ∃ d ∈ D.edges, d.2.1 = y
  · exact ⟨D, Set.Subset.rfl, h⟩
  · push Not at h
    obtain ⟨k, hk⟩ := D.src_bound
    let e : E := (k + 1, y, 0)
    have hs : ∀ d ∈ D.edges, d.1 ≠ e.1 := by
      intro d hd he
      change d.1 = k + 1 at he
      linarith [hk d hd]
    exact ⟨D.extend e hs h, D.le_extend e hs h, e, D.mem_extend e hs h, rfl⟩

lemma Patch.freshSrc (D : Patch) : ∃ m : ℕ, ∀ d ∈ D.edges, d.1 ≠ (m : ℚ) := by
  obtain ⟨k, hk⟩ := D.src_bound
  obtain ⟨m, hm⟩ := exists_nat_gt k
  exact ⟨m, fun d hd => ne_of_lt ((hk d hd).trans_lt hm)⟩

lemma Patch.freshDst (D : Patch) (x y : ℤ) :
    ∃ n : ℕ, (∀ d ∈ D.edges, d.2.1.2 ≠ x + n) ∧ (∀ d ∈ D.edges, d.2.1.2 ≠ y + n) := by
  obtain ⟨k, hk⟩ := D.dst_bound
  obtain ⟨n, hn⟩ := exists_nat_gt (max (k - x) (k - y))
  have hx := (le_max_left (k - x) (k - y)).trans_lt hn
  have hy := (le_max_right (k - x) (k - y)).trans_lt hn
  refine ⟨n, ?_, ?_⟩ <;> intro d hd H <;> linarith [hk d hd]

abbrev p : P := (0, 0)
abbrev q : P := (0, 1)

def Forced (D : Patch) (X : Subgroup G) : Prop :=
  ∃ g : G, g ∉ X ∧ ∀ (B : Equiv.Perm P) (hB : B⁻¹ * A * B = C), B q = p →
    (∀ x y, edge x y ∈ D.edges → B x = y) → act B hB g p = p

lemma force (D : Patch) (X : Subgroup G) (s : G) (v : P) (hs : s ∉ X)
    (hv : ∀ (B : Equiv.Perm P) (hB : B⁻¹ * A * B = C), B q = p → act B hB s v = p) :
    ∃ D' : Patch, D.edges ⊆ D'.edges ∧ Forced D' X := by
  obtain ⟨m, hm⟩ := D.freshSrc
  obtain ⟨n, hn, hn'⟩ := D.freshDst p.2 v.2
  let u := (A ^ m) p
  have hu : (cc u).1 = (m : ℚ) := by simp [u, Apow, cc]
  let w : G := (c ^ n)⁻¹ * b * a ^ m
  have hw (B : Equiv.Perm P) (hB : B⁻¹ * A * B = C) (z : P)
      (h : B u = (C ^ n) z) : act B hB w p = z := by
    rw [show w = (c ^ n)⁻¹ * b * a ^ m from rfl, map_mul, map_mul, map_inv,
      map_pow, map_pow, act_c, act_a, act_b]
    change (C ^ n).symm (B u) = z
    rw [h, Equiv.symm_apply_apply]
  have add (z : P) (hz : ∀ d ∈ D.edges, d.2.1.2 ≠ z.2 + n) :
      ∃ D' : Patch, D.edges ⊆ D'.edges ∧ edge u ((C ^ n) z) ∈ D'.edges := by
    let e := edge u ((C ^ n) z)
    have he₁ : ∀ d ∈ D.edges, d.1 ≠ e.1 := by
      intro d hd
      change d.1 ≠ (cc u).1
      rw [hu]
      exact hm d hd
    have he₂ : ∀ d ∈ D.edges, d.2.1 ≠ e.2.1 := by
      intro d hd h
      have H : d.2.1.2 = ((C ^ n) z).2 := congrArg Prod.snd h
      rw [Cpow] at H
      exact hz d hd H
    exact ⟨D.extend e he₁ he₂, D.le_extend e he₁ he₂, D.mem_extend e he₁ he₂⟩
  by_cases h : w ∈ X
  · obtain ⟨D', hD, hd⟩ := add v hn'
    have hsw : s * w ∉ X := by
      intro hsw
      apply hs
      simpa using X.mul_mem hsw (X.inv_mem h)
    refine ⟨D', hD, s * w, hsw, ?_⟩
    intro B hB hq hD'
    rw [map_mul, Equiv.Perm.mul_apply, hw B hB v (hD' _ _ hd)]
    exact hv B hB hq
  · obtain ⟨D', hD, hd⟩ := add p hn
    exact ⟨D', hD, w, h, fun B hB _ hD' => hw B hB p (hD' _ _ hd)⟩

lemma force_proper (D : Patch) (X : Subgroup G) (hX : X ≠ ⊤) :
    ∃ D' : Patch, D.edges ⊆ D'.edges ∧ Forced D' X := by
  rcases gen_mem X hX with ha | hb
  · apply force D X a (A.symm p) ha
    intro B hB _
    rw [act_a, Equiv.apply_symm_apply]
  · exact force D X b q hb (fun B hB hq => by rw [act_b]; exact hq)

lemma step (D : Patch) (X : Subgroup G) (hX : X ≠ ⊤) (r : ℚ) (t : T) :
    ∃ D' : Patch, D.edges ⊆ D'.edges ∧ (∃ e ∈ D'.edges, e.1 = r) ∧
      (∃ e ∈ D'.edges, e.2.1 = t) ∧ Forced D' X := by
  obtain ⟨D₁, h₁, e, he, her⟩ := D.addSrc r
  obtain ⟨D₂, h₂, d, hd, hdt⟩ := D₁.addDst t
  obtain ⟨D', h₃, hX'⟩ := force_proper D₂ X hX
  exact ⟨D', (h₁.trans h₂).trans h₃, ⟨e, h₃ (h₂ he), her⟩, ⟨d, h₃ hd, hdt⟩, hX'⟩

def start : Patch := ⟨{edge q p}, Set.finite_singleton _, by simp [Set.InjOn], by simp [Set.InjOn]⟩

lemma diagonal (X : ℕ → Subgroup G) (hX : ∀ i, X i ≠ ⊤) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ ∀ i, ¬ H ≤ X i := by
  classical
  have : Nonempty T := ⟨(⟨0, by norm_num⟩, 0)⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  obtain ⟨g, hg⟩ := exists_surjective_nat T
  choose next hnext using fun n D => step D (X n) (hX n) (f n) (g n)
  let D : ℕ → Patch := Nat.rec start next
  have hstep (n : ℕ) := hnext n (D n)
  have hmono : Monotone (fun n => (D n).edges) := monotone_nat_of_le_succ fun n => (hstep n).1
  let S : Set E := {e | ∃ n, e ∈ (D n).edges}
  have hs : Set.InjOn Prod.fst S := by
    rintro x ⟨i, hi⟩ y ⟨j, hj⟩ h
    exact (D (max i j)).src (hmono (le_max_left i j) hi) (hmono (le_max_right i j) hj) h
  have ht : Set.InjOn (fun e => e.2.1) S := by
    rintro x ⟨i, hi⟩ y ⟨j, hj⟩ h
    exact (D (max i j)).dst (hmono (le_max_left i j) hi) (hmono (le_max_right i j) hj) h
  have hsr (r : ℚ) : ∃ e ∈ S, e.1 = r := by
    obtain ⟨n, rfl⟩ := hf r
    obtain ⟨e, he, hr⟩ := (hstep n).2.1
    exact ⟨e, ⟨n + 1, he⟩, hr⟩
  have htr (t : T) : ∃ e ∈ S, e.2.1 = t := by
    obtain ⟨n, rfl⟩ := hg t
    obtain ⟨e, he, hr⟩ := (hstep n).2.2.1
    exact ⟨e, ⟨n + 1, he⟩, hr⟩
  obtain ⟨B, hB, hspec⟩ := completion S hs ht hsr htr
  have hq : B q = p := hspec q p ⟨0, Set.mem_singleton _⟩
  let F := act B hB
  let H : Subgroup G := {
    carrier := {g | F g p = p}
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      change F x p = p at hx
      change F y p = p at hy
      change F (x * y) p = p
      rw [map_mul, Equiv.Perm.mul_apply, hy, hx]
    inv_mem' := by
      intro x hx
      change F x p = p at hx
      change F x⁻¹ p = p
      rw [map_inv]
      change (F x).symm p = p
      apply (F x).injective
      rw [Equiv.apply_symm_apply, hx]
  }
  refine ⟨H, ?_, ?_⟩
  · intro heq
    have hb : b ∈ H := heq ▸ Subgroup.mem_top b
    change act B hB b p = p at hb
    rw [act_b] at hb
    have h := B.injective (hb.trans hq.symm)
    have hh : (0 : ℤ) = 1 := congrArg Prod.snd h
    omega
  · intro n h
    obtain ⟨x, hx, hfix⟩ := (hstep n).2.2.2
    exact hx (h (hfix B hB hq (fun u v huv => hspec u v ⟨n + 1, huv⟩)))

end OMA.BGAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428267.main) := by
  rintro ⟨X, hX, hdom⟩
  obtain ⟨H, hH, h⟩ := OMA.BGAux.diagonal X hX
  obtain ⟨i, hi⟩ := hdom H hH
  exact h i hi