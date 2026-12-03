import OMAStatements.S_mo_418244

open Set Function
namespace OMA.Ray418244
abbrev Plane := ℝ × ℝ

def bump (n : ℕ) (x : ℝ) : ℝ := max 0 (min (x - n) ((n : ℝ) + 1 - x))

lemma bump_zero {n : ℕ} {x : ℝ} (h : x ≤ n ∨ (n : ℝ) + 1 ≤ x) : bump n x = 0 := by
  unfold bump
  apply max_eq_left
  rcases h with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

lemma bump_pos {n : ℕ} {x : ℝ} (h : (n : ℝ) < x) (h' : x < (n : ℝ) + 1) :
    0 < bump n x :=
  (lt_min (by linarith) (by linarith)).trans_le (le_max_right _ _)

-- Raise one interval and shear it back along the old boundary.
noncomputable def push (n : ℕ) (d : ℝ) (p : Plane) : Plane :=
  (p.1 - (2 * (n : ℝ) + 1) * ((p.2 + d * bump n p.1) / d), p.2 + d * bump n p.1)

lemma continuous_push (n : ℕ) (d : ℝ) : Continuous (push n d) := by
  unfold push bump
  fun_prop

lemma injective_push (n : ℕ) (d : ℝ) : Injective (push n d) := by
  intro p q h
  have hy := congrArg Prod.snd h
  have hx := congrArg Prod.fst h
  change p.2 + d * bump n p.1 = q.2 + d * bump n q.1 at hy
  change p.1 - (2 * (n : ℝ) + 1) * ((p.2 + d * bump n p.1) / d) =
    q.1 - (2 * (n : ℝ) + 1) * ((q.2 + d * bump n q.1) / d) at hx
  rw [hy] at hx
  have h1 : p.1 = q.1 := sub_left_injective hx
  rw [h1] at hy
  exact Prod.ext h1 (add_right_cancel hy)

lemma push_fixed {n : ℕ} {d x : ℝ} (h : x ≤ n ∨ (n : ℝ) + 1 ≤ x) :
    push n d (x, 0) = (x, 0) := by simp [push, bump_zero h]

lemma push_pos {n : ℕ} {d : ℝ} (hd : 0 < d) {p : Plane} (hp : 0 < p.2) :
    0 < (push n d p).2 := by
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg hd.le (le_max_left _ _))

lemma near_push {n : ℕ} {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc 0 (n : ℝ)) :
    ∃ z ∈ Icc (n : ℝ) ((n : ℝ) + 1), (push n d (z, 0)).1 = x ∧
      0 ≤ (push n d (z, 0)).2 ∧ (push n d (z, 0)).2 ≤ d := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with h | h
  · subst n
    have hx' : x = 0 := le_antisymm (by simpa using hx.2) hx.1
    subst x
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [push_fixed (Or.inl (by norm_num : (0 : ℝ) ≤ (0 : ℕ)))]
    exact ⟨rfl, le_rfl, hd.le⟩
  · have hn : (0 : ℝ) < n := by exact_mod_cast h
    let u : ℝ := ((n : ℝ) - x) / (2 * (n : ℝ))
    have hn' : 0 < 2 * (n : ℝ) := by positivity
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) hn'.le
    have hu' : u ≤ 1 / 2 := by
      dsimp [u]
      apply (div_le_iff₀ hn').2
      linarith [hx.1]
    have hu_eq : u * (2 * (n : ℝ)) = (n : ℝ) - x := div_mul_cancel₀ _ hn'.ne'
    let z : ℝ := n + u
    have hb : bump n z = u := by
      have hsub : z - (n : ℝ) = u := by dsimp [z]; ring
      have hmin : u ≤ (n : ℝ) + 1 - z := by dsimp [z]; linarith
      simp [bump, hsub, min_eq_left hmin, max_eq_right hu]
    refine ⟨z, ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩, ?_⟩
    dsimp [push]
    rw [hb, zero_add, mul_div_cancel_left₀ _ hd.ne']
    refine ⟨?_, mul_nonneg hd.le hu, ?_⟩
    · dsimp [z]; nlinarith only [hu_eq]
    · nlinarith only [mul_le_mul_of_nonneg_left hu' hd.le, hd]

lemma step_exists (n : ℕ) (g : C(Plane, Plane)) :
    ∃ d > 0, ∀ x ∈ Icc 0 (n : ℝ), ∃ z ∈ Icc (n : ℝ) ((n : ℝ) + 1),
      dist (g (push n d (z, 0))) (g (x, 0)) < 1 / ((n : ℝ) + 1) := by
  let K : Set Plane := Icc 0 (n : ℝ) ×ˢ Icc 0 1
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hu := Metric.uniformContinuousOn_iff.mp (hk.uniformContinuousOn_of_continuous g.continuous.continuousOn)
  obtain ⟨e, he, hh⟩ := hu (1 / ((n : ℝ) + 1)) (by positivity)
  let d := min (e / 2) 1
  have hd : 0 < d := lt_min (by positivity) zero_lt_one
  refine ⟨d, hd, ?_⟩
  intro x hx
  obtain ⟨z, hz, h1, h2, h3⟩ := near_push hd hx
  refine ⟨z, hz, hh _ ⟨by simpa [h1] using hx, h2, h3.trans (min_le_right _ _)⟩ _ ⟨hx, le_rfl, zero_le_one⟩ ?_⟩
  rw [Prod.dist_eq, h1, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg h2]
  exact max_lt he (h3.trans_lt ((min_le_left _ _).trans_lt (by linarith)))

noncomputable def delta (n : ℕ) (g : C(Plane, Plane)) : ℝ := (step_exists n g).choose

noncomputable def chart : ℕ → C(Plane, Plane)
  | 0 => ⟨id, continuous_id⟩
  | n + 1 => (chart n).comp ⟨push n (delta n (chart n)), continuous_push _ _⟩

lemma chart_succ (n : ℕ) (p : Plane) : chart (n+1) p = chart n (push n (delta n (chart n)) p) := rfl

lemma chart_inj (n : ℕ) : Injective (chart n) := by
  induction n with
  | zero => exact injective_id
  | succ n ih => exact ih.comp (injective_push _ _)

lemma chart_pos (n : ℕ) {p : Plane} (hp : 0 < p.2) : 0 < (chart n p).2 := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih => exact ih (push_pos (step_exists n (chart n)).choose_spec.1 hp)

lemma chart_fixed (n : ℕ) {x : ℝ} (hx : (n : ℝ) ≤ x) : chart n (x, 0) = (x, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : (n : ℝ) + 1 ≤ x := by exact_mod_cast hx
    rw [chart_succ, push_fixed (Or.inr hh)]
    exact ih (by linarith)

lemma chart_old {m n : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : x ≤ m) :
    chart n (x, 0) = chart m (x, 0) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [chart_succ, push_fixed (Or.inl (hx.trans (by exact_mod_cast hmn))), ih]

lemma chart_edge {n : ℕ} {x : ℝ} (hx : x = (n : ℝ) ∨ x = (n : ℝ) + 1) :
    chart (n+1) (x, 0) = (x, 0) := by
  have hn : (n : ℝ) ≤ x := by rcases hx with h | h <;> linarith
  rw [chart_succ, push_fixed, chart_fixed n hn]
  rcases hx with h | h
  · exact Or.inl h.le
  · exact Or.inr h.ge

lemma chart_arc_pos {n : ℕ} {x : ℝ} (h : (n : ℝ) < x) (h' : x < (n : ℝ) + 1) :
    0 < (chart (n+1) (x, 0)).2 := by
  rw [chart_succ]
  apply chart_pos
  simpa [push, delta] using mul_pos (step_exists n (chart n)).choose_spec.1 (bump_pos h h')

lemma chart_arc_nonneg {n : ℕ} {x : ℝ} (hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    0 ≤ (chart (n+1) (x, 0)).2 := by
  rcases hx.1.eq_or_lt with h | h
  · rw [chart_edge (Or.inl h.symm)]
  rcases hx.2.eq_or_lt with h' | h'
  · rw [chart_edge (Or.inr h')]
  exact (chart_arc_pos h h').le

def flip (b : ℕ) (p : Plane) : Plane := if b = 0 then p else (p.1, -p.2)

lemma flip_axis (b : ℕ) (x : ℝ) : flip b (x, 0) = (x, 0) := by
  by_cases h : b = 0 <;> simp [flip, h]

lemma continuous_flip (b : ℕ) : Continuous (flip b) := by
  unfold flip
  split
  · exact continuous_id
  · fun_prop

lemma dist_flip (b : ℕ) (p q : Plane) : dist (flip b p) (flip b q) = dist p q := by
  by_cases h : b = 0
  · simp [flip, h]
  · simp [flip, h, Prod.dist_eq, Real.dist_eq]

lemma abs_flip (b : ℕ) (p : Plane) (hp : 0 ≤ p.2) :
    ((flip b p).1, |(flip b p).2|) = p := by
  by_cases h : b = 0 <;> simp [flip, h, abs_of_nonneg hp]

-- Reflect alternate arcs, retaining the endpoints on the horizontal axis.
noncomputable def piece (n : ℕ) (x : ℝ) : Plane := flip (n % 2) (chart (n+1) (x, 0))

noncomputable def rayReal (x : ℝ) : Plane := piece ⌊x⌋₊ x

abbrev Half := Ici (0 : ℝ)

noncomputable def ray (x : Half) : Plane := rayReal x

lemma floor_mem {x : ℝ} (hx : 0 ≤ x) : x ∈ Icc (⌊x⌋₊ : ℝ) ((⌊x⌋₊ : ℝ) + 1) :=
  ⟨Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩

lemma rayReal_piece {n : ℕ} {x : ℝ} (hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)) : rayReal x = piece n x := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hx.1
  rcases hx.2.eq_or_lt with h | h
  · have he : x = ((n+1 : ℕ) : ℝ) := by simpa using h
    rw [rayReal, he, Nat.floor_natCast]
    unfold piece
    rw [chart_edge (Or.inl rfl), chart_edge (Or.inr (by simp)), flip_axis, flip_axis]
  · have he : ⌊x⌋₊ = n := (Nat.floor_eq_iff hx0).2 ⟨hx.1, h⟩
    simp [rayReal, he]

lemma continuous_ray : Continuous ray := by
  let J (n : ℕ) : Set ℝ := Icc (n : ℝ) ((n : ℝ) + 1)
  have hlf : LocallyFinite J := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (x + 1)
    refine ⟨Iio (x+1), Iio_mem_nhds (by linarith), ?_⟩
    apply (Set.finite_lt_nat N).subset
    intro n hn
    rcases hn with ⟨y, hy, hy'⟩
    have hny : (n : ℝ) ≤ y := hy.1
    have hyx : y < x + 1 := hy'
    exact_mod_cast hny.trans_lt (hyx.trans hN)
  have hcov : (⋃ n, J n) = Ici (0 : ℝ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact (Nat.cast_nonneg n).trans hn.1
    · intro hx
      exact mem_iUnion.mpr ⟨⌊x⌋₊, floor_mem hx⟩
  have hcon : ContinuousOn rayReal (Ici (0 : ℝ)) := by
    rw [← hcov]
    apply hlf.continuousOn_iUnion (fun _ => isClosed_Icc)
    intro n
    have hc : Continuous (piece n) :=
      (continuous_flip _).comp ((chart (n+1)).continuous.comp (continuous_id.prodMk continuous_const))
    exact hc.continuousOn.congr (fun x hx => rayReal_piece hx)
  exact continuousOn_iff_continuous_domRestrict.mp hcon

lemma injective_ray : Injective ray := by
  intro x y h
  apply Subtype.ext
  let n := ⌊(x : ℝ)⌋₊
  let m := ⌊(y : ℝ)⌋₊
  let N := max (n+1) (m+1)
  have hx : (x : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1) := floor_mem x.2
  have hy : (y : ℝ) ∈ Icc (m : ℝ) ((m : ℝ) + 1) := floor_mem y.2
  change piece n x = piece m y at h
  have hh := congrArg (fun p : Plane => (p.1, |p.2|)) h
  change ((flip (n%2) (chart (n+1) ((x : ℝ), 0))).1, |(flip (n%2) (chart (n+1) ((x : ℝ), 0))).2|) =
    ((flip (m%2) (chart (m+1) ((y : ℝ), 0))).1, |(flip (m%2) (chart (m+1) ((y : ℝ), 0))).2|) at hh
  rw [abs_flip _ _ (chart_arc_nonneg hx), abs_flip _ _ (chart_arc_nonneg hy)] at hh
  rw [← chart_old (le_max_left (n+1) (m+1)) (by simpa using hx.2),
    ← chart_old (le_max_right (n+1) (m+1)) (by simpa using hy.2)] at hh
  exact congrArg Prod.fst (chart_inj N hh)

abbrev Ran := range ray
noncomputable def rf : Half → Ran := rangeFactorization ray

def J (n : ℕ) : Set Half := Subtype.val ⁻¹' Icc (n : ℝ) ((n : ℝ) + 1)

noncomputable def chunk (n : ℕ) : Set Ran := rf '' J n

def clamp (x : ℝ) : Half := ⟨max 0 x, show (0 : ℝ) ≤ max 0 x from le_max_left _ _⟩

lemma chunk_conn (n : ℕ) : IsConnected (chunk n) := by
  have hcl : Continuous clamp :=
    (show Continuous (fun x : ℝ => max 0 x) from continuous_const.max continuous_id).subtype_mk _
  have hrf : Continuous rf := continuous_ray.subtype_mk _
  have he : clamp '' Icc (n : ℝ) ((n : ℝ) + 1) = J n := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha0 := (Nat.cast_nonneg n).trans ha.1
      simpa [J, clamp, max_eq_right ha0] using ha
    · intro hx
      exact ⟨x, hx, Subtype.ext (max_eq_right x.2)⟩
  rw [chunk, ← he]
  exact ((isConnected_Icc (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)).image _ hcl.continuousOn).image _ hrf.continuousOn

lemma chunk_approx {m n : ℕ} (hmn : m < n) (hb : n % 2 = m % 2) {x : Ran}
    (hx : x ∈ chunk m) : ∃ z ∈ J n, dist (rf z) x < 1 / ((n : ℝ) + 1) := by
  rcases hx with ⟨t, ht, rfl⟩
  have ht' : (t : ℝ) ∈ Icc (m : ℝ) ((m : ℝ) + 1) := ht
  have hmn' : m + 1 ≤ n := hmn
  have htn : (t : ℝ) ≤ n := ht'.2.trans (by exact_mod_cast hmn')
  obtain ⟨z, hz, hdist⟩ := (step_exists n (chart n)).choose_spec.2 t ⟨t.2, htn⟩
  refine ⟨⟨z, (Nat.cast_nonneg n).trans hz.1⟩, hz, ?_⟩
  change dist (rayReal z) (rayReal t) < _
  rw [rayReal_piece hz, rayReal_piece ht']
  unfold piece
  rw [hb, dist_flip, chart_succ n, ← chart_old hmn' (by simpa using ht'.2)]
  exact hdist

lemma large (b M : ℕ) (hb : b < 2) {e : ℝ} (he : 0 < e) :
    ∃ n ≥ M, n % 2 = b ∧ 1 / ((n : ℝ) + 1) < e := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / e)
  let n := 2 * (N+M) + b
  have hn : N ≤ n := by omega
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hh : 1 / e < (n : ℝ) + 1 := by linarith
  refine ⟨n, by omega, by omega, (div_lt_iff₀ (by positivity)).2 ?_⟩
  simpa [mul_comm] using (div_lt_iff₀ he).1 hh

lemma chunk_cover (x : Ran) : ∃ m, x ∈ chunk m := by
  obtain ⟨t, ht⟩ := x.2
  exact ⟨⌊(t : ℝ)⌋₊, t, floor_mem t.2, Subtype.ext ht⟩

lemma ray_dense (t : Half) : Dense (rf '' Ici t) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro e he
  obtain ⟨m, hm⟩ := chunk_cover x
  obtain ⟨M, hM⟩ := exists_nat_gt (t : ℝ)
  obtain ⟨n, hn, hb, hl⟩ := large (m % 2) (m+M+1) (by omega) he
  obtain ⟨z, hz, hd⟩ := chunk_approx (by omega) hb hm
  have hz' : (n : ℝ) ≤ z := hz.1
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  exact ⟨rf z, ⟨z, hM.le.trans (hMn.trans hz'), rfl⟩, by rw [dist_comm]; exact hd.trans hl⟩

noncomputable def color (b : ℕ) : Set Ran := {x | ∃ m, m % 2 = b ∧ x ∈ chunk m}

-- A single late arc approaches both sides of any proposed separation.
lemma color_conn (b : ℕ) (hb : b < 2) : IsConnected (color b) := by
  refine ⟨?_, isPreconnected_iff_subset_of_disjoint_closed.mpr ?_⟩
  · obtain ⟨x, hx⟩ := (chunk_conn b).1
    exact ⟨x, b, Nat.mod_eq_of_lt hb, hx⟩
  · intro u v hu hv hcov hdis
    by_contra h
    simp only [Set.subset_def] at h
    push_neg at h
    obtain ⟨x, hx, hxu⟩ := h.1
    obtain ⟨y, hy, hyv⟩ := h.2
    obtain ⟨m, hm, hxm⟩ := hx
    obtain ⟨k, hk, hyk⟩ := hy
    obtain ⟨ex, hex, hbx⟩ := Metric.isOpen_iff.mp hu.isOpen_compl x hxu
    obtain ⟨ey, hey, hby⟩ := Metric.isOpen_iff.mp hv.isOpen_compl y hyv
    obtain ⟨n, hn, hncol, hsmall⟩ := large b (m+k+1) hb (lt_min hex hey)
    obtain ⟨zx, hzx, hdx⟩ := chunk_approx (by omega) (hncol.trans hm.symm) hxm
    obtain ⟨zy, hzy, hdy⟩ := chunk_approx (by omega) (hncol.trans hk.symm) hyk
    have hsub : chunk n ⊆ color b := fun p hp => ⟨n, hncol, hp⟩
    have hd : chunk n ∩ (u ∩ v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have : p ∈ color b ∩ (u ∩ v) := ⟨hsub hp.1, hp.2⟩
      simpa [hdis] using this
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp (chunk_conn n).2 u v hu hv (hsub.trans hcov) hd with hs | hs
    · have hxout := hbx (hdx.trans (hsmall.trans_le (min_le_left _ _)))
      exact hxout (hs ⟨zx, hzx, rfl⟩)
    · have hyout := hby (hdy.trans (hsmall.trans_le (min_le_right _ _)))
      exact hyout (hs ⟨zy, hzy, rfl⟩)

lemma color_sign (b : ℕ) : color b ⊆ {p | 0 ≤ (flip b (p : Plane)).2} := by
  rintro p ⟨m, hm, t, ht, rfl⟩
  have ht' : (t : ℝ) ∈ Icc (m : ℝ) ((m : ℝ) + 1) := ht
  change 0 ≤ (flip b (rayReal t)).2
  rw [rayReal_piece ht']
  unfold piece
  rw [hm]
  by_cases h : b = 0 <;> simpa [flip, h] using chart_arc_nonneg ht'

lemma color_proper (b : ℕ) (hb : b < 2) : closure (color b) ≠ univ := by
  let S : Set Ran := {p | 0 ≤ (flip b (p : Plane)).2}
  have hS : IsClosed S := isClosed_le continuous_const
    (continuous_snd.comp ((continuous_flip b).comp continuous_subtype_val))
  have hs : closure (color b) ⊆ S := closure_minimal (color_sign b) hS
  let m := 1 - b
  let a : ℝ := (m : ℝ) + 1/2
  have ha : (m : ℝ) < a := by dsimp [a]; linarith
  have ha' : a < (m : ℝ) + 1 := by dsimp [a]; linarith
  let t : Half := ⟨a, (Nat.cast_nonneg m).trans ha.le⟩
  have hpos := chart_arc_pos ha ha'
  intro h
  have hh := hs (show rf t ∈ closure (color b) by rw [h]; trivial)
  change 0 ≤ (flip b (rayReal a)).2 at hh
  rw [rayReal_piece ⟨ha.le, ha'.le⟩] at hh
  unfold piece at hh
  by_cases hz : b = 0
  · have hm : m % 2 ≠ 0 := by omega
    simp [flip, hz, hm] at hh
    linarith
  · have hm : m % 2 = 0 := by omega
    simp [flip, hz, hm] at hh
    linarith

end OMA.Ray418244

open OMA.Ray418244 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418244.main) := by
  intro h
  apply h ray continuous_ray injective_ray ray_dense
  refine ⟨closure (color 0), closure (color 1), isClosed_closure,
    (color_conn 0 (by decide)).closure, color_proper 0 (by decide), isClosed_closure,
    (color_conn 1 (by decide)).closure, color_proper 1 (by decide), Set.eq_univ_of_forall ?_⟩
  intro x
  obtain ⟨m, hm⟩ := chunk_cover x
  have hh : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hh with h0 | h1
  · exact Or.inl (subset_closure (show x ∈ color 0 from ⟨m, h0, hm⟩))
  · exact Or.inr (subset_closure (show x ∈ color 1 from ⟨m, h1, hm⟩))
