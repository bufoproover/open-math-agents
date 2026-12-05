import OMAStatements.S_mo_390331

open OMA.S_mo_390331

lemma oms_weight_cont (f : PlanePolynomial) (m : Fin 2 →₀ ℕ) :
    Continuous (termWeight f m) := by
  unfold termWeight
  exact (continuous_const.add (continuous_const.mul continuous_fst)).add
    (continuous_const.mul continuous_snd)

lemma oms_vanishing_closed (f : PlanePolynomial) :
    IsClosed {p | VanishesTropically f p} := by
  classical
  let E (i j : Fin 2 →₀ ℕ) : Set (ℝ × ℝ) :=
    {p | i ≠ j} ∩ {p | termWeight f i p = termWeight f j p} ∩
      ⋂ k ∈ f.support, {p | termWeight f i p ≤ termWeight f k p}
  have hE : {p | VanishesTropically f p} = ⋃ i ∈ f.support, ⋃ j ∈ f.support, E i j := by
    ext p
    simp [VanishesTropically, E, and_assoc, and_left_comm]
  rw [hE]
  apply isClosed_biUnion_finset
  intro i _
  apply isClosed_biUnion_finset
  intro j _
  exact (isClosed_const.inter (isClosed_eq (oms_weight_cont f i) (oms_weight_cont f j))).inter
    (isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le (oms_weight_cont f i) (oms_weight_cont f k))

lemma oms_subvariety_closed {W : Set (ℝ × ℝ)} (hW : IsTropicalSubvariety W) : IsClosed W := by
  obtain ⟨I, rfl⟩ := hW
  have h : {p | ∀ f ∈ I, f ≠ 0 → VanishesTropically f p} =
      ⋂ f : {f : PlanePolynomial // f ∈ I ∧ f ≠ 0}, {p | VanishesTropically f.val p} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hp f => hp f.val f.property.1 f.property.2, fun hp f hf h0 => hp ⟨f, hf, h0⟩⟩
  rw [h]
  exact isClosed_iInter fun f => oms_vanishing_closed f.val

noncomputable def oms_aff (m : ℝ × ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  m.1 + (m.2.1 : ℝ) * p.1 + (m.2.2 : ℝ) * p.2

lemma oms_pieces {g h : (ℝ × ℝ) → ℝ} (hg : IsTropicalLaurentPolynomial g)
    (hh : IsTropicalLaurentPolynomial h) :
    ∃ S : Finset (ℝ × ℤ × ℤ), ∀ p, ∃ m ∈ S, g p - h p = oms_aff m p := by
  classical
  obtain ⟨G, hG, c, hc⟩ := hg
  obtain ⟨H, hH, d, hd⟩ := hh
  let e : (ℤ × ℤ) × (ℤ × ℤ) → ℝ × ℤ × ℤ :=
    fun z => (c z.1 - d z.2, z.1.1 - z.2.1, z.1.2 - z.2.2)
  refine ⟨(G ×ˢ H).image e, fun p => ?_⟩
  obtain ⟨i, hi, ei⟩ := Finset.exists_mem_eq_inf' hG (fun m => oms_aff (c m, m) p)
  obtain ⟨j, hj, ej⟩ := Finset.exists_mem_eq_inf' hH (fun m => oms_aff (d m, m) p)
  refine ⟨e (i,j), Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, rfl⟩, ?_⟩
  rw [hc p, hd p]
  change G.inf' hG (fun m => oms_aff (c m, m) p) -
    H.inf' hH (fun m => oms_aff (d m, m) p) = _
  rw [ei, ej]
  simp only [e, oms_aff, Int.cast_sub]
  ring

lemma oms_aff_cont (m : ℝ × ℤ × ℤ) : Continuous (oms_aff m) := by
  unfold oms_aff
  exact (continuous_const.add (continuous_const.mul continuous_fst)).add
    (continuous_const.mul continuous_snd)

lemma oms_sep (m n : ℝ × ℤ × ℤ) (hne : m.2 ≠ n.2) :
    IsOpen {p | oms_aff m p ≠ oms_aff n p} ∧ Dense {p | oms_aff m p ≠ oms_aff n p} := by
  refine ⟨(isClosed_eq (oms_aff_cont m) (oms_aff_cont n)).isOpen_compl, ?_⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨p, hp⟩
  by_cases he : oms_aff m p = oms_aff n p
  · let a : ℝ := (m.2.1 : ℝ) - (n.2.1 : ℝ)
    let b : ℝ := (m.2.2 : ℝ) - (n.2.2 : ℝ)
    have hab : 0 < a ^ 2 + b ^ 2 := by
      by_cases ha : a = 0
      · have hb : b ≠ 0 := by
          intro hb
          apply hne
          apply Prod.ext
          · have hz : (m.2.1 : ℝ) = (n.2.1 : ℝ) := sub_eq_zero.mp ha
            exact_mod_cast hz
          · have hz : (m.2.2 : ℝ) = (n.2.2 : ℝ) := sub_eq_zero.mp hb
            exact_mod_cast hz
        exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    let v (t : ℝ) : ℝ × ℝ := (p.1 + a * t, p.2 + b * t)
    have hv : Continuous v := (continuous_const.add (continuous_const.mul continuous_id)).prodMk
      (continuous_const.add (continuous_const.mul continuous_id))
    have h0 : (0 : ℝ) ∈ v ⁻¹' U := by simpa [v] using hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hv) 0 h0
    have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    refine ⟨v (ε / 2), hball ht, ?_⟩
    change oms_aff m (v (ε / 2)) ≠ oms_aff n (v (ε / 2))
    intro hf
    have hdiff (t : ℝ) : oms_aff m (v t) - oms_aff n (v t) =
        (oms_aff m p - oms_aff n p) + (a ^ 2 + b ^ 2) * t := by
      dsimp [oms_aff, v, a, b]
      ring
    have hh := hdiff (ε / 2)
    rw [hf, he, sub_self, sub_self, zero_add] at hh
    exact (mul_ne_zero (ne_of_gt hab) (by positivity)) hh.symm
  · exact ⟨p, hp, he⟩

lemma oms_dense_inter {S T : Set (ℝ × ℝ)} (hS : Dense S) (hT : Dense T) (oT : IsOpen T) :
    Dense (S ∩ T) := by
  rw [dense_iff_inter_open]
  intro U oU nU
  obtain ⟨p, hpT, hpU⟩ := hT.exists_mem_open oU nU
  obtain ⟨q, hqS, hq⟩ := hS.exists_mem_open (oU.inter oT) ⟨p, hpU, hpT⟩
  exact ⟨q, hq.1, hqS, hq.2⟩

def oms_good (m n : ℝ × ℤ × ℤ) : Set (ℝ × ℝ) :=
  let u : ℝ × ℤ × ℤ := (2 * m.1, 1 + 2 * m.2.1, 2 * m.2.2)
  let v : ℝ × ℤ × ℤ := (2 * n.1, 2 * n.2.1, 1 + 2 * n.2.2)
  {p | oms_aff u p ≠ oms_aff v p} ∩
    {p | oms_aff u p ≠ oms_aff (0,0,0) p} ∩
    {p | oms_aff v p ≠ oms_aff (0,0,0) p}

lemma oms_good_open_dense (m n : ℝ × ℤ × ℤ) : IsOpen (oms_good m n) ∧ Dense (oms_good m n) := by
  let u : ℝ × ℤ × ℤ := (2 * m.1, 1 + 2 * m.2.1, 2 * m.2.2)
  let v : ℝ × ℤ × ℤ := (2 * n.1, 2 * n.2.1, 1 + 2 * n.2.2)
  have h₁ : u.2 ≠ v.2 := by
    intro h
    have ha := congrArg Prod.fst h
    dsimp [u, v] at ha
    omega
  have h₂ : u.2 ≠ (0, 0) := by
    intro h
    have ha := congrArg Prod.fst h
    dsimp [u] at ha
    omega
  have h₃ : v.2 ≠ (0, 0) := by
    intro h
    have ha := congrArg Prod.snd h
    dsimp [v] at ha
    omega
  obtain ⟨o₁, d₁⟩ := oms_sep u v h₁
  obtain ⟨o₂, d₂⟩ := oms_sep u (0,0,0) h₂
  obtain ⟨o₃, d₃⟩ := oms_sep v (0,0,0) h₃
  exact ⟨(o₁.inter o₂).inter o₃, oms_dense_inter (oms_dense_inter d₁ d₂ o₂) d₃ o₃⟩

lemma oms_avoid {α : Type*} (S : Finset α) (V : α → Set (ℝ × ℝ))
    (hV : ∀ i, IsOpen (V i) ∧ Dense (V i)) : Dense (⋂ i ∈ S, V i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
    exact oms_dense_inter (hV a).2 ih (isOpen_biInter_finset fun i _ => (hV i).1)

lemma oms_not_conic (m n : ℝ × ℤ × ℤ) {p : ℝ × ℝ} (hp : p ∈ oms_good m n) :
    ¬ InTropicalConic p (oms_aff m p, oms_aff n p) := by
  have hu : oms_aff (2 * m.1, 1 + 2 * m.2.1, 2 * m.2.2) p = p.1 + 2 * oms_aff m p := by
    simp only [oms_aff, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
    ring
  have hv : oms_aff (2 * n.1, 2 * n.2.1, 1 + 2 * n.2.2) p = p.2 + 2 * oms_aff n p := by
    simp only [oms_aff, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
    ring
  have hz : oms_aff (0,0,0) p = 0 := by simp [oms_aff]
  have hh : (p.1 + 2 * oms_aff m p ≠ p.2 + 2 * oms_aff n p) ∧
      (p.1 + 2 * oms_aff m p ≠ 0) ∧ (p.2 + 2 * oms_aff n p ≠ 0) := by
    simpa only [oms_good, Set.mem_inter_iff, Set.mem_ofPred_eq, hu, hv, hz, and_assoc] using hp
  rintro (h | h | h)
  · exact hh.1 h.1
  · exact hh.2.1 h.1
  · exact hh.2.2 h.1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390331.main) := by
  classical
  rintro ⟨W, hW, hne, s, hs, hx, hy⟩
  have ho : IsOpen Wᶜ := (oms_subvariety_closed hW).isOpen_compl
  obtain ⟨p₀, hp₀⟩ := Set.nonempty_compl.mpr hne
  let p : (Wᶜ : Set (ℝ × ℝ)) := ⟨p₀, hp₀⟩
  obtain ⟨U, g, h, hU, hpU, hg, hh, hX⟩ := hx p
  obtain ⟨V, j, k, hV, hpV, hj, hk, hY⟩ := hy p
  obtain ⟨S, hS⟩ := oms_pieces hg hh
  obtain ⟨T, hT⟩ := oms_pieces hj hk
  have hD := oms_avoid (S ×ˢ T) (fun z => oms_good z.1 z.2)
    (fun z => oms_good_open_dense z.1 z.2)
  obtain ⟨q, hq, hqUV⟩ := hD.exists_mem_open (ho.isOpenMap_subtype_val (U ∩ V) (hU.inter hV))
    ⟨p.val, ⟨p, ⟨hpU, hpV⟩, rfl⟩⟩
  obtain ⟨r, hrUV, rfl⟩ := hqUV
  obtain ⟨m, hm, hm'⟩ := hS r.val
  obtain ⟨n, hn, hn'⟩ := hT r.val
  have hab := Set.mem_iInter.mp (Set.mem_iInter.mp hq (m,n)) (Finset.mem_product.mpr ⟨hm,hn⟩)
  have hc : InTropicalConic r.val ((s r).val.2.1, (s r).val.2.2) := by
    have hproj : (s r).val.1 = r.val := hs r
    simpa only [hproj, Prod.mk.eta] using (s r).property
  have ex : (s r).val.2.1 = oms_aff m r.val := (hX r hrUV.1).trans hm'
  have ey : (s r).val.2.2 = oms_aff n r.val := (hY r hrUV.2).trans hn'
  rw [ex, ey] at hc
  exact oms_not_conic m n hab hc
