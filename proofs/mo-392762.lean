import OMAStatements.S_mo_392762

open Set Metric Topology
open scoped ENNReal NNReal
namespace Wild
open OMA.S_mo_392762

instance oneFact : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
instance topFact : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
abbrev P := ParameterCube 8
abbrev Z := ℝ × (Fin 3 → ℝ)
abbrev M (n : ℕ) : ℕ := 2 ^ n
abbrev J := Σ n : ℕ, Fin 3 → Fin (M n)
abbrev I := Sum Bool J
abbrev F := lp (fun _ : I => ℝ) ⊤

-- Disjoint parameter balls form a three-dimensional grid at each scale.
noncomputable def r (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / 16
lemma rp (n : ℕ) : 0 < r n := by unfold r; positivity
lemma rs (n : ℕ) : r (n+1) = r n / 2 := by unfold r; rw [pow_succ]; ring
lemma ra : StrictAnti r := strictAnti_nat_of_succ_lt (fun n => by rw [rs]; linarith [rp n])
lemma rle (n : ℕ) : r n ≤ 1/16 := by simpa [r] using ra.antitone (Nat.zero_le n)
lemma rm (n : ℕ) : (M n : ℝ) * r n = 1/16 := by
  rw [show (M n : ℝ) = (2:ℝ)^n by norm_cast, r, ← mul_div_assoc, ← mul_pow]
  norm_num

noncomputable def center (j : J) : Z := (8*r j.1, fun i => 8*r j.1 * (j.2 i : ℕ))
lemma center_near (j : J) : 0 < (center j).1 ∧ (center j).1 ≤ 1 ∧
    ∀ i, (center j).2 i ∈ Ico (0:ℝ) 1 := by
  have hr := rp j.1
  refine ⟨by dsimp [center]; positivity, by dsimp [center]; linarith [rle j.1], ?_⟩
  intro i
  refine ⟨by dsimp [center]; positivity, ?_⟩
  have h := mul_lt_mul_of_pos_left (show ((j.2 i : ℕ) : ℝ) < (M j.1 : ℝ) by exact_mod_cast (j.2 i).isLt) hr
  dsimp [center]
  nlinarith [rm j.1]
lemma zfst (a b : Z) : dist a.1 b.1 ≤ dist a b := le_max_left _ _
lemma zsnd (a b : Z) (i : Fin 3) : dist (a.2 i) (b.2 i) ≤ dist a b :=
  ((dist_pi_le_iff (dist_nonneg : 0 ≤ dist a.2 b.2)).mp le_rfl i).trans (le_max_right _ _)
lemma center_sep (j k : J) (h : j ≠ k) : 2*r j.1 + 2*r k.1 ≤ dist (center j) (center k) := by
  have layer : ∀ (a b : J), a.1 < b.1 → 2*r a.1 + 2*r b.1 ≤ dist (center a) (center b) := by
    intro a b hab
    have hr := ra.antitone (show a.1+1 ≤ b.1 from hab)
    rw [rs] at hr
    have hd := zfst (center a) (center b)
    change dist (8*r a.1) (8*r b.1) ≤ dist (center a) (center b) at hd
    rw [Real.dist_eq, abs_of_nonneg (by linarith [rp b.1])] at hd
    linarith [rp a.1]
  rcases j with ⟨n, a⟩
  rcases k with ⟨m, b⟩
  rcases lt_trichotomy n m with hn | hn | hn
  · exact layer _ _ hn
  · subst m
    have hab : a ≠ b := by intro e; subst b; exact h rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    have hc : (a i : ℕ) ≠ (b i : ℕ) := fun e => hi (Fin.ext e)
    have hadd : (1:ℝ) ≤ |((a i : ℕ) : ℝ) - (b i : ℕ)| := by
      rcases lt_or_gt_of_ne hc with hh | hh
      · have ht : ((a i : ℕ) : ℝ) + 1 ≤ (b i : ℕ) := by exact_mod_cast hh
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have ht : ((b i : ℕ) : ℝ) + 1 ≤ (a i : ℕ) := by exact_mod_cast hh
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hd := zsnd (center ⟨n,a⟩) (center ⟨n,b⟩) i
    change dist (8*r n*(a i : ℕ)) (8*r n*(b i : ℕ)) ≤ dist (center ⟨n,a⟩) (center ⟨n,b⟩) at hd
    have hr := rp n
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8*r n)] at hd
    have hh := mul_le_mul_of_nonneg_left hadd (by positivity : 0 ≤ 8*r n)
    dsimp only [Sigma.fst]
    linarith
  · simpa [add_comm, dist_comm] using layer ⟨m,b⟩ ⟨n,a⟩ hn
lemma pieceUnique {z : Z} {j k : J} (hj : dist z (center j) < 2*r j.1)
    (hk : dist z (center k) < 2*r k.1) : j = k := by
  by_contra h
  linarith [center_sep j k h, dist_triangle_left (center j) (center k) z]

-- Assign a different horizontal interval to each ball.
noncomputable def tag : J → ℕ := Classical.choose (Countable.exists_injective_nat J)
lemma tag_inj : Function.Injective tag := Classical.choose_spec (Countable.exists_injective_nat J)
noncomputable def lo (j : J) : ℝ := r j.1 * (1 + (1/2:ℝ)^(tag j+1)) / 2
noncomputable def hi (j : J) : ℝ := r j.1 * (1 + (1/2:ℝ)^(tag j)) / 2
lemma halfAnti : StrictAnti (fun n : ℕ => (1/2:ℝ)^n) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [pow_succ]
  have h : 0 < (1/2:ℝ)^n := by positivity
  linarith
lemma ends (j : J) : r j.1 / 2 < lo j ∧ lo j < hi j ∧ hi j ≤ r j.1 := by
  have h := rp j.1
  have h₁ : 0 < (1/2:ℝ)^(tag j+1) := by positivity
  have h₂ : (1/2:ℝ)^(tag j+1) < (1/2:ℝ)^(tag j) := halfAnti (Nat.lt_succ_self _)
  have h₃ := halfAnti.antitone (Nat.zero_le (tag j))
  simp only [pow_zero] at h₃
  unfold lo hi
  exact ⟨by nlinarith [mul_pos h h₁], by nlinarith [mul_lt_mul_of_pos_left h₂ h],
    by nlinarith [mul_le_mul_of_nonneg_left h₃ h.le]⟩
lemma intervalUnique {x : ℝ} {j k : J} (hj : x ∈ Ioo (lo j) (hi j))
    (hk : x ∈ Ioo (lo k) (hi k)) : j = k := by
  have layer : ∀ (a b : J), a.1 < b.1 → hi b ≤ lo a := by
    intro a b h
    have hr := ra.antitone (show a.1+1 ≤ b.1 from h)
    rw [rs] at hr
    linarith [(ends a).1, (ends b).2.2]
  rcases lt_trichotomy j.1 k.1 with h | h | h
  · exfalso; linarith [layer j k h, hj.1, hk.2]
  · have aux : ∀ a b : J, a.1 = b.1 → tag a < tag b → hi b ≤ lo a := by
      intro a b hh ht
      have hp := halfAnti.antitone (show tag a+1 ≤ tag b from ht)
      unfold hi lo
      rw [hh]
      nlinarith [mul_le_mul_of_nonneg_left hp (rp b.1).le]
    rcases lt_trichotomy (tag j) (tag k) with hh | hh | hh
    · exfalso; linarith [aux j k h hh, hj.1, hk.2]
    · exact tag_inj hh
    · exfalso; linarith [aux k j h.symm hh, hk.1, hj.2]
  · exfalso; linarith [layer k j h, hk.1, hj.2]

noncomputable def s (a : P) (i : Fin 8) : ℝ := a.val.ofLp i / (2*Real.pi)
lemma span : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
lemma sb (a : P) (i : Fin 8) : s a i ∈ Ico (0:ℝ) 1 := by
  have hp : 0 < 2*Real.pi := by linarith [span]
  exact ⟨div_nonneg (a.prop i).1 hp.le, (div_lt_one hp).mpr (a.prop i).2⟩
lemma sl (i : Fin 8) : LipschitzWith 1 (fun a : P => s a i) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h := PiLp.dist_apply_le a.val b.val i
  change dist _ _ ≤ dist a b at h
  simp only [s, Real.dist_eq, ← sub_div, abs_div, NNReal.coe_one, one_mul] at *
  rw [abs_of_nonneg (by linarith [span] : 0 ≤ 2*Real.pi)]
  exact (div_le_self (abs_nonneg _) span).trans h
noncomputable def u (a : P) : ℝ := 1-s a 0
noncomputable def z (a : P) : Z := (u a, fun i => s a ⟨i.val+1, by omega⟩)
noncomputable def v (a : P) : ℝ := (1+s a 4-s a 5)/2
noncomputable def t (a : P) : ℝ := (1+s a 6-s a 7)/2
lemma ub (a : P) : u a ∈ Ioc (0:ℝ) 1 := by
  exact ⟨by dsimp [u]; linarith [(sb a 0).2], by dsimp [u]; linarith [(sb a 0).1]⟩
lemma vb (a : P) : v a ∈ Ioo (0:ℝ) 1 := by
  exact ⟨by dsimp [v]; linarith [(sb a 4).1,(sb a 5).2], by dsimp [v]; linarith [(sb a 4).2,(sb a 5).1]⟩
lemma tb (a : P) : t a ∈ Ioo (0:ℝ) 1 := by
  exact ⟨by dsimp [t]; linarith [(sb a 6).1,(sb a 7).2], by dsimp [t]; linarith [(sb a 6).2,(sb a 7).1]⟩
lemma ul : LipschitzWith 1 u := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h := (sl 0).dist_le_mul b a
  rw [dist_comm b a] at h
  rw [Real.dist_eq] at h ⊢
  rwa [show u a-u b = s b 0-s a 0 by unfold u; ring]
lemma zl : LipschitzWith 1 z := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one, one_mul]
  apply max_le (by simpa [z] using ul.dist_le_mul a b)
  exact (dist_pi_le_iff dist_nonneg).mpr (fun i => by simpa [z] using (sl ⟨i.val+1, by omega⟩).dist_le_mul a b)
lemma auxl (i j : Fin 8) : LipschitzWith 1 (fun a : P => (1+s a i-s a j)/2) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h₁ := (sl i).dist_le_mul a b
  have h₂ := (sl j).dist_le_mul a b
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at *
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [show 1+s a i-s a j-(1+s b i-s b j) = (s a i-s b i)-(s a j-s b j) by ring]
  have h := abs_sub_le (s a i-s b i) 0 (s a j-s b j)
  rw [sub_zero, zero_sub, abs_neg] at h
  linarith
lemma vl : LipschitzWith 1 v := auxl 4 5
lemma tl : LipschitzWith 1 t := auxl 6 7
lemma diffRep (w : ℝ) (h : w ∈ Ioo (0:ℝ) 1) :
    ∃ a b : ℝ, a ∈ Ico (0:ℝ) 1 ∧ b ∈ Ico (0:ℝ) 1 ∧ (1+a-b)/2=w := by
  by_cases hw : 1/2 ≤ w
  · exact ⟨2*w-1,0,⟨by linarith, by linarith [h.2]⟩,⟨le_rfl,zero_lt_one⟩,by ring⟩
  · exact ⟨0,1-2*w,⟨le_rfl,zero_lt_one⟩,⟨by linarith,by linarith [h.1]⟩,by ring⟩
lemma input (U : ℝ) (V : Fin 3 → ℝ) (W T : ℝ) (hU : U ∈ Ioc (0:ℝ) 1)
    (hV : ∀ i, V i ∈ Ico (0:ℝ) 1) (hW : W ∈ Ioo (0:ℝ) 1) (hT : T ∈ Ioo (0:ℝ) 1) :
    ∃ a : P, z a = (U,V) ∧ v a = W ∧ t a = T := by
  obtain ⟨b,c,hb,hc,hbc⟩ := diffRep W hW
  obtain ⟨d,e,hd,he,hde⟩ := diffRep T hT
  let A : Fin 8 → ℝ := ![1-U,V 0,V 1,V 2,b,c,d,e]
  have hA (i : Fin 8) : A i ∈ Ico (0:ℝ) 1 := by
    fin_cases i
    · exact ⟨by change 0 ≤ 1-U; linarith [hU.2], by change 1-U < 1; linarith [hU.1]⟩
    · exact hV 0
    · exact hV 1
    · exact hV 2
    · exact hb
    · exact hc
    · exact hd
    · exact he
  have hp : 0 < 2*Real.pi := by linarith [span]
  let a : P := ⟨WithLp.toLp _ (fun i => A i * (2*Real.pi)), fun i =>
    ⟨mul_nonneg (hA i).1 hp.le, by simpa using mul_lt_mul_of_pos_right (hA i).2 hp⟩⟩
  have hs (i) : s a i = A i := mul_div_cancel_right₀ _ hp.ne'
  refine ⟨a, Prod.ext ?_ ?_, ?_, ?_⟩
  · change 1-s a 0 = U
    rw [hs]
    change 1-(1-U)=U
    ring
  · funext i
    change s a _ = V i
    rw [hs]
    fin_cases i <;> rfl
  · simpa [v, hs, A] using hbc
  · simpa [t, hs, A] using hde

lemma lipmax {A : Type*} [PseudoMetricSpace A] {g h : A → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hh : LipschitzWith K h) : LipschitzWith K (fun x => max (g x) (h x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h₁ := hg.dist_le_mul a b
  have h₂ := hh.dist_le_mul a b
  simp only [Real.dist_eq, abs_le] at *
  constructor
  · rcases le_total (g b) (h b) with hr | hr
    · rw [max_eq_right hr]; linarith [le_max_right (g a) (h a)]
    · rw [max_eq_left hr]; linarith [le_max_left (g a) (h a)]
  · apply sub_le_iff_le_add.mpr
    exact max_le (by linarith [le_max_left (g b) (h b)]) (by linarith [le_max_right (g b) (h b)])
lemma lipmin {A : Type*} [PseudoMetricSpace A] {g h : A → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hh : LipschitzWith K h) : LipschitzWith K (fun x => min (g x) (h x)) := by
  have q := (lipmax hg.neg hh.neg).neg
  change LipschitzWith K (fun x => -max (-g x) (-h x)) at q
  simpa only [max_neg_neg, neg_neg] using q
lemma lipconst {A : Type*} [PseudoMetricSpace A] (K : ℝ≥0) (c : ℝ) : LipschitzWith K (fun _ : A => c) :=
  (LipschitzWith.const c).weaken (by positivity)
lemma lipaff {A : Type*} [PseudoMetricSpace A] {g : A → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (a b : ℝ) (B : ℝ≥0) (hb : |b| ≤ B) :
    LipschitzWith (B*K) (fun x => a+b*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hg.dist_le_mul x y
  simp only [Real.dist_eq] at h ⊢
  rw [show a+b*g x-(a+b*g y)=b*(g x-g y) by ring, abs_mul, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul hb h (abs_nonneg _) B.coe_nonneg
lemma lipsub {A : Type*} [PseudoMetricSpace A] {f g : A → ℝ} {K H : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith H g) : LipschitzWith (K+H) (fun x => f x-g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h₁ := hf.dist_le_mul a b
  have h₂ := hg.dist_le_mul a b
  simp only [Real.dist_eq, NNReal.coe_add] at *
  rw [show f a-g a-(f b-g b)=(f a-f b)-(g a-g b) by ring]
  have h := abs_sub_le (f a-f b) 0 (g a-g b)
  rw [sub_zero, zero_sub, abs_neg] at h
  linarith
lemma lipadd {A : Type*} [PseudoMetricSpace A] {f g : A → ℝ} {K H : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith H g) : LipschitzWith (K+H) (fun x => f x+g x) := by
  have h := lipsub hf hg.neg
  change LipschitzWith (K+H) (fun x => f x - -g x) at h
  simpa only [sub_neg_eq_add] using h

noncomputable def baseX (a : P) : ℝ := u a * v a
noncomputable def baseY (a : P) : ℝ := t a - 1
lemma baseXb (a : P) : baseX a ∈ Ioo (0:ℝ) 1 := by
  refine ⟨mul_pos (ub a).1 (vb a).1, ?_⟩
  exact (mul_le_of_le_one_left (vb a).1.le (ub a).2).trans_lt (vb a).2
lemma baseYb (a : P) : baseY a ∈ Ioo (-1:ℝ) 0 := by
  exact ⟨by dsimp [baseY]; linarith [(tb a).1], by dsimp [baseY]; linarith [(tb a).2]⟩
lemma baseXl : LipschitzWith 2 baseX := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist (u a*v a) (u b*v b) ≤ _
  rw [Real.dist_eq, show u a*v a-u b*v b = (u a-u b)*v a+u b*(v a-v b) by ring]
  have h₁ := ul.dist_le_mul a b
  have h₂ := vl.dist_le_mul a b
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h₁ h₂
  calc
    _ ≤ |(u a-u b)*v a|+|u b*(v a-v b)| := abs_add_le ..
    _ ≤ dist a b+dist a b := by
      rw [abs_mul, abs_mul, abs_of_pos (vb a).1, abs_of_pos (ub b).1]
      exact add_le_add (by simpa using mul_le_mul h₁ (vb a).2.le (vb a).1.le dist_nonneg)
        (by simpa using mul_le_mul (ub b).2 h₂ (abs_nonneg _) zero_le_one)
    _ = _ := by push_cast; ring
lemma baseYl : LipschitzWith 1 baseY := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa [baseY, Real.dist_eq] using tl.dist_le_mul a b

noncomputable def d (j : J) (a : P) : ℝ := dist (z a) (center j)
noncomputable def mid (j : J) (a : P) : ℝ := lo j + (hi j-lo j)*v a
noncomputable def buf (j : J) (a : P) : ℝ := 10*max (d j a-r j.1) 0
noncomputable def patchX (j : J) (a : P) : ℝ := min (max (baseX a) (mid j a-buf j a)) (mid j a+buf j a)
noncomputable def patchY (j : J) (a : P) : ℝ := baseY a + max (r j.1-d j a) 0
noncomputable def height (j : J) (a : P) : ℝ := max (patchY j a) 0

def active (j : J) (a : P) : Prop := d j a < 2*r j.1
lemma au {a : P} {j k : J} (hj : active j a) (hk : active k a) : j = k := pieceUnique hj hk
lemma midb (j : J) (a : P) : mid j a ∈ Ioo (lo j) (hi j) := by
  have H : 0 < hi j-lo j := by linarith [(ends j).2.1]
  exact ⟨by unfold mid; linarith [mul_pos H (vb a).1],
    by unfold mid; linarith [mul_lt_mul_of_pos_left (vb a).2 H]⟩
lemma bufp (j : J) (a : P) : 0 ≤ buf j a := by
  unfold buf
  exact mul_nonneg (by norm_num) (le_max_right _ _)
lemma patchXb (j : J) (a : P) : patchX j a ∈ Ioo (0:ℝ) 1 := by
  have hm := midb j a
  have hb := bufp j a
  have hr := rp j.1
  have H := ends j
  have hR := rle j.1
  have hu := baseXb a
  unfold patchX
  exact ⟨lt_min (lt_of_lt_of_le hu.1 (le_max_left _ _)) (by linarith [hm.1,H.1]),
    (min_le_left _ _).trans_lt (max_lt hu.2 (by linarith [hm.2,H.2.2]))⟩
lemma closeX (j : J) (a : P) (h : d j a ≤ r j.1) : patchX j a = mid j a := by
  have hb : buf j a = 0 := by simp [buf,max_eq_right (sub_nonpos.mpr h)]
  rw [patchX,hb,sub_zero,add_zero,min_eq_right (le_max_right _ _)]
lemma offX (j : J) (a : P) (h : ¬ active j a) : patchX j a = baseX a := by
  have hd : 2*r j.1 ≤ d j a := le_of_not_gt h
  have hr := rp j.1
  have hb : buf j a = 10*(d j a-r j.1) := by unfold buf; rw [max_eq_left (by linarith)]
  have hz := zfst (z a) (center j)
  change dist (u a) (8*r j.1) ≤ d j a at hz
  rw [Real.dist_eq,abs_le] at hz
  have hu : baseX a ≤ u a := mul_le_of_le_one_right (ub a).1.le (vb a).2.le
  have hx := baseXb a
  have hm := midb j a
  have he := ends j
  unfold patchX
  rw [hb,max_eq_left (by linarith [hm.2,he.2.2,hx.1]),min_eq_left (by linarith [hm.1,he.1,hz.2])]
lemma offY (j : J) (a : P) (h : r j.1 ≤ d j a) : patchY j a = baseY a := by
  simp [patchY,max_eq_right (sub_nonpos.mpr h)]
lemma offY' (j : J) (a : P) (h : ¬ active j a) : patchY j a = baseY a := by
  have hd : 2*r j.1 ≤ d j a := le_of_not_gt h
  exact offY j a (by linarith [rp j.1])
lemma patchYb (j : J) (a : P) : patchY j a ∈ Ioo (-1:ℝ) (r j.1) := by
  have hd : 0 ≤ d j a := dist_nonneg
  have hr := rp j.1
  have hb := baseYb a
  exact ⟨by unfold patchY; linarith [hb.1,le_max_right (r j.1-d j a) 0],
    by unfold patchY; linarith [hb.2,max_le (sub_le_self _ hd) hr.le]⟩
lemma dl (j : J) : LipschitzWith 1 (d j) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h := (LipschitzWith.dist_left (center j)).dist_le_mul (z a) (z b)
  simpa [d] using h.trans (by simpa using zl.dist_le_mul a b)
lemma patchXl (j : J) : LipschitzWith 11 (patchX j) := by
  have hm : LipschitzWith 1 (mid j) := by
    have he := ends j
    have hr := rp j.1
    have h := lipaff vl (lo j) (hi j-lo j) 1 (by
      rw [abs_of_pos (sub_pos.mpr he.2.1)]
      norm_num
      linarith [rle j.1])
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [mid] using h.dist_le_mul a b
  have hb : LipschitzWith 10 (buf j) := by
    have h := lipsub (dl j) (lipconst 0 (r j.1))
    have h' : LipschitzWith 1 (fun a => d j a-r j.1) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simpa using h.dist_le_mul a b
    have h'' := lipaff (lipmax h' (lipconst 1 0)) 0 10 10 (by norm_num)
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [buf] using h''.dist_le_mul a b
  have hsub : LipschitzWith 11 (fun a => mid j a-buf j a) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have h := (lipsub hm hb).dist_le_mul a b
    norm_num at h ⊢
    exact h
  have hadd : LipschitzWith 11 (fun a => mid j a+buf j a) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have h := (lipadd hm hb).dist_le_mul a b
    norm_num at h
    exact h
  apply LipschitzWith.of_dist_le_mul
  intro a b
  exact (lipmin (lipmax (baseXl.weaken (by norm_num)) hsub) hadd).dist_le_mul a b
lemma patchYl (j : J) : LipschitzWith 2 (patchY j) := by
  have h : LipschitzWith 1 (fun a => r j.1-d j a) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa using (lipsub (lipconst 0 (r j.1)) (dl j)).dist_le_mul a b
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have hh := (lipadd baseYl (lipmax h (lipconst 1 0))).dist_le_mul a b
  norm_num at hh
  exact hh

section Glue
variable {A Kι : Type*} (act : Kι → A → Prop)
noncomputable def glue (base : A → ℝ) (loc : Kι → A → ℝ) (a : A) : ℝ := by
  classical
  exact if h : ∃ j, act j a then loc h.choose a else base a
lemma glue_yes (base : A → ℝ) (loc : Kι → A → ℝ) {a : A} {j : Kι} (h : act j a)
    (unique : ∀ {i k}, act i a → act k a → i = k) : glue act base loc a = loc j a := by
  let hh : ∃ j, act j a := ⟨j,h⟩
  have he : hh.choose = j := unique hh.choose_spec h
  unfold glue
  rw [dif_pos hh, he]
lemma glue_no (base : A → ℝ) (loc : Kι → A → ℝ) {a : A} (h : ¬ ∃ j, act j a) :
    glue act base loc a = base a := by simp [glue, h]
lemma gluel [PseudoMetricSpace A] (base : A → ℝ) (loc : Kι → A → ℝ) (K : ℝ≥0)
    (hb : LipschitzWith K base) (hl : ∀ i, LipschitzWith K (loc i))
    (hoff : ∀ i a, ¬ act i a → loc i a = base a)
    (hu : ∀ {a i j}, act i a → act j a → i = j) :
    LipschitzWith (K+K+K) (glue act base loc) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have htri : ∀ (x y v w : ℝ), dist x w ≤ dist x y + dist y v + dist v w := by
    intro x y v w
    linarith [dist_triangle x y w, dist_triangle y v w]
  have simple : ∀ x y : ℝ, dist x y ≤ (K:ℝ)*dist a b → dist x y ≤ ((K+K+K : ℝ≥0):ℝ)*dist a b := by
    intro x y h
    push_cast
    linarith [mul_nonneg K.coe_nonneg (dist_nonneg : 0 ≤ dist a b)]
  by_cases ha : ∃ i, act i a
  · obtain ⟨i,hi⟩ := ha
    rw [glue_yes act base loc hi hu]
    by_cases hbi : act i b
    · rw [glue_yes act base loc hbi hu]
      exact simple _ _ ((hl i).dist_le_mul a b)
    · by_cases hb' : ∃ j, act j b
      · obtain ⟨j,hj⟩ := hb'
        rw [glue_yes act base loc hj hu]
        have hja : ¬ act j a := fun h => hbi ((hu h hi) ▸ hj)
        have h₁ := (hl i).dist_le_mul a b
        have h₂ := (hl j).dist_le_mul a b
        rw [hoff i b hbi] at h₁
        rw [hoff j a hja] at h₂
        have h₃ := hb.dist_le_mul b a
        rw [dist_comm b a] at h₃
        push_cast
        linarith [htri (loc i a) (base b) (base a) (loc j b)]
      · rw [glue_no act base loc hb', ← hoff i b hbi]
        exact simple _ _ ((hl i).dist_le_mul a b)
  · rw [glue_no act base loc ha]
    by_cases hb' : ∃ j, act j b
    · obtain ⟨j,hj⟩ := hb'
      rw [glue_yes act base loc hj hu, ← hoff j a (fun h => ha ⟨j,h⟩)]
      exact simple _ _ ((hl j).dist_le_mul a b)
    · rw [glue_no act base loc hb']
      exact simple _ _ (hb.dist_le_mul a b)
end Glue

noncomputable def X (a : P) : ℝ := glue active baseX patchX a
noncomputable def Y (a : P) : ℝ := glue active baseY patchY a
lemma onXY {j : J} {a : P} (h : active j a) : X a = patchX j a ∧ Y a = patchY j a :=
  ⟨glue_yes active _ _ h au,glue_yes active _ _ h au⟩
lemma offXY {a : P} (h : ¬ ∃ j, active j a) : X a = baseX a ∧ Y a = baseY a :=
  ⟨glue_no active _ _ h,glue_no active _ _ h⟩
lemma Xb (a : P) : X a ∈ Ioo (0:ℝ) 1 := by
  by_cases h : ∃ j, active j a
  · obtain ⟨j,hj⟩ := h; rw [(onXY hj).1]; exact patchXb j a
  · rw [(offXY h).1]; exact baseXb a
lemma Ylower (a : P) : -1 < Y a := by
  by_cases h : ∃ j, active j a
  · obtain ⟨j,hj⟩ := h; rw [(onXY hj).2]; exact (patchYb j a).1
  · rw [(offXY h).2]; exact (baseYb a).1
lemma high {a : P} (h : 0 ≤ Y a) : ∃ j, active j a ∧ d j a < r j.1 := by
  by_contra hn
  by_cases h' : ∃ j, active j a
  · obtain ⟨j,hj⟩ := h'
    rw [(onXY hj).2,offY j a (le_of_not_gt (fun hd => hn ⟨j,hj,hd⟩))] at h
    exact (baseYb a).2.not_ge h
  · rw [(offXY h').2] at h
    exact (baseYb a).2.not_ge h
lemma height_on {j : J} {a : P} (h : active j a) : height j a = max (Y a) 0 := by
  rw [height,(onXY h).2]
lemma height_off {j : J} {a : P} (h : ¬active j a) : height j a = 0 := by
  rw [height,offY' j a h,max_eq_right (baseYb a).2.le]

noncomputable def pack (x y : ℝ) (H : J → ℝ) (C : ℝ) (h : ∀ j, |H j| ≤ C) : F := by
  let w : I → ℝ := Sum.elim (fun b => if b then y else x) H
  refine ⟨w,memℓp_infty ⟨max (max |x| |y|) C,?_⟩⟩
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl b => cases b <;> simp [w, Real.norm_eq_abs]
  | inr j =>
    change ‖H j‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (h j).trans (le_max_right _ _)
lemma Fext {x y : F} (h : ∀ i, x i = y i) : x = y := Subtype.ext (funext h)
noncomputable def f (a : P) : F := pack (X a) (Y a) (fun j => height j a) 1 (by
  intro j
  have hm := patchYb j a
  unfold height
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [hm.2,rle j.1]) zero_le_one)
lemma fl : LipschitzWith 33 f := by
  apply (LipschitzWith.coordinate 33).mpr
  intro i
  cases i with
  | inl b =>
    cases b
    · change LipschitzWith _ X
      apply LipschitzWith.of_dist_le_mul
      intro a b
      have h := (gluel active baseX patchX 11 (baseXl.weaken (by norm_num)) patchXl offX au).dist_le_mul a b
      norm_num at h
      exact h
    · change LipschitzWith _ Y
      have h := gluel active baseY patchY 2 (baseYl.weaken (by norm_num)) patchYl offY' au
      exact h.weaken (by norm_num)
  | inr j =>
    change LipschitzWith _ (height j)
    exact (lipmax (patchYl j) (lipconst 2 0)).weaken (by norm_num)

-- The range is the graph over an open planar strip with protruding rectangles.
abbrev B := ℝ × ℝ
def bottom : Set B := Ioo 0 1 ×ˢ Ioo (-1) 0
def finger (j : J) : Set B := Ioo (lo j) (hi j) ×ˢ Ioo (-1) (r j.1)
def domain : Set B := bottom ∪ ⋃ j, finger j
lemma domain_open : IsOpen domain := (isOpen_Ioo.prod isOpen_Ioo).union (isOpen_iUnion fun _ => isOpen_Ioo.prod isOpen_Ioo)
noncomputable def gh (b : B) (j : J) : ℝ := by
  classical
  exact if b.1 ∈ Ioo (lo j) (hi j) then max b.2 0 else 0
noncomputable def graph (b : B) : F := pack b.1 b.2 (gh b) (max b.2 0) (by
  intro j
  by_cases h : b.1 ∈ Ioo (lo j) (hi j)
  · simp [gh,h,abs_of_nonneg (le_max_right b.2 0)]
  · simp [gh,h,le_max_right b.2 0])
noncomputable def piece (i : Option J) (b : B) : F := by
  classical
  exact pack b.1 b.2 (fun j => if some j = i then max b.2 0 else 0) (max b.2 0) (by
    intro j
    by_cases h : some j = i
    · simp [h,abs_of_nonneg (le_max_right b.2 0)]
    · simp [h,le_max_right b.2 0])
lemma piece_cont (i : Option J) : Continuous (piece i) := by
  classical
  have h : LipschitzWith 1 (piece i) := by
    apply (LipschitzWith.coordinate 1).mpr
    intro k
    cases k with
    | inl b =>
      cases b
      · exact LipschitzWith.prod_fst
      · exact LipschitzWith.prod_snd
    | inr j =>
      change LipschitzWith 1 (fun b : B => if some j = i then max b.2 0 else 0)
      by_cases h : some j = i
      · simp only [h, if_true]
        exact lipmax LipschitzWith.prod_snd (lipconst 1 0)
      · simpa only [h, if_false] using (lipconst (A := B) 1 0)
  exact h.continuous
lemma graph_bottom {b : B} (h : b.2 < 0) : graph b = piece none b := by
  classical
  apply Fext
  intro k
  cases k with
  | inl c => cases c <;> rfl
  | inr j =>
    change gh b j = _
    simp [gh,max_eq_right h.le]
    rfl
lemma graph_finger {b : B} {j : J} (hj : b.1 ∈ Ioo (lo j) (hi j)) : graph b = piece (some j) b := by
  classical
  apply Fext
  intro k
  cases k with
  | inl c => cases c <;> rfl
  | inr k =>
    change gh b k = (if some k = some j then max b.2 0 else 0)
    by_cases h : k = j
    · subst k; simp [gh,hj]
    · simp [gh,h,show b.1 ∉ Ioo (lo k) (hi k) from fun hk => h (intervalUnique hk hj)]
lemma graph_cont : ContinuousOn graph domain := by
  apply ContinuousOn.union_of_isOpen _ _ (isOpen_Ioo.prod isOpen_Ioo) (isOpen_iUnion fun _ => isOpen_Ioo.prod isOpen_Ioo)
  · exact (piece_cont none).continuousOn.congr (fun _ hb => graph_bottom hb.2.2)
  · exact ContinuousOn.iUnion_of_isOpen (fun j => (piece_cont (some j)).continuousOn.congr (fun _ hb => graph_finger hb.1))
      (fun _ => isOpen_Ioo.prod isOpen_Ioo)

noncomputable def proj (p : F) : B := (p (Sum.inl false),p (Sum.inl true))
lemma proj_cont : Continuous proj :=
  (lp.lipschitzWith_one_eval ⊤ (Sum.inl false)).continuous.prodMk (lp.lipschitzWith_one_eval ⊤ (Sum.inl true)).continuous
lemma proj_graph (b : B) : proj (graph b) = b := rfl
lemma graph_f (a : P) : (X a,Y a) ∈ domain ∧ graph (X a,Y a) = f a := by
  classical
  by_cases h : Y a < 0
  · refine ⟨Or.inl ⟨Xb a,Ylower a,h⟩,?_⟩
    rw [graph_bottom h]
    apply Fext
    intro i
    cases i with
    | inl b => cases b <;> rfl
    | inr j =>
      change 0 = height j a
      by_cases hj : active j a
      · rw [height_on hj,max_eq_right h.le]
      · rw [height_off hj]
  · obtain ⟨j,hj,hd⟩ := high (le_of_not_gt h)
    have hb : X a ∈ Ioo (lo j) (hi j) := by
      rw [(onXY hj).1,closeX j a hd.le]; exact midb j a
    have hy : Y a ∈ Ioo (-1:ℝ) (r j.1) := by rw [(onXY hj).2]; exact patchYb j a
    refine ⟨Or.inr (mem_iUnion.mpr ⟨j,hb,hy⟩),?_⟩
    rw [graph_finger hb]
    apply Fext
    intro i
    cases i with
    | inl b => cases b <;> rfl
    | inr k =>
      change (if some k = some j then max (Y a) 0 else 0) = height k a
      by_cases hk : k=j
      · subst k; simp [height_on hj]
      · rw [height_off (show ¬ active k a from fun ha => hk (au ha hj))]
        simp [hk]
lemma surj_base (b : B) (hb : b ∈ bottom) : ∃ a : P, (X a,Y a) = b := by
  obtain ⟨a,hz,hv,ht⟩ := input 1 (fun _ => 0) b.1 (b.2+1) ⟨zero_lt_one,le_rfl⟩
    (fun _ => ⟨le_rfl,zero_lt_one⟩) hb.1 ⟨by linarith [hb.2.1],by linarith [hb.2.2]⟩
  have hu : u a = 1 := congrArg Prod.fst hz
  have ha : ¬ ∃ j, active j a := by
    rintro ⟨j,hj⟩
    have hh := zfst (z a) (center j)
    change dist (u a) (8*r j.1) ≤ d j a at hh
    rw [hu,Real.dist_eq,abs_of_nonneg (by linarith [rle j.1])] at hh
    have hh' : d j a < 2*r j.1 := hj
    linarith [rle j.1]
  refine ⟨a,Prod.ext ?_ ?_⟩
  · change X a = b.1
    simp [(offXY ha).1,baseX,hu,hv]
  · change Y a = b.2
    simp [(offXY ha).2,baseY,ht]
lemma surj_finger (b : B) (j : J) (hb : b ∈ finger j) (hy : 0 ≤ b.2) : ∃ a : P, (X a,Y a) = b := by
  have hW : (b.1-lo j)/(hi j-lo j) ∈ Ioo (0:ℝ) 1 := by
    have hh := sub_pos.mpr (ends j).2.1
    exact ⟨div_pos (sub_pos.mpr hb.1.1) hh,(div_lt_one hh).mpr (by linarith [hb.1.2])⟩
  have hh := center_near j
  obtain ⟨a,hz,hv,ht⟩ := input (center j).1 (center j).2 _ (1+b.2-r j.1) ⟨hh.1,hh.2.1⟩ hh.2.2 hW
    ⟨by linarith [rle j.1],by linarith [hb.2.2]⟩
  have hd : d j a = 0 := by simp [d,hz]
  have ha : active j a := by unfold active; rw [hd]; linarith [rp j.1]
  refine ⟨a,Prod.ext ?_ ?_⟩
  · change X a = b.1
    rw [(onXY ha).1, closeX j a (by rw [hd]; exact (rp j.1).le)]
    unfold mid
    rw [hv, mul_div_cancel₀ _ (sub_ne_zero.mpr (ends j).2.1.ne')]
    ring
  · change Y a = b.2
    rw [(onXY ha).2]
    unfold patchY baseY
    rw [ht,hd,sub_zero,max_eq_left (rp j.1).le]
    ring
lemma exact_range : graph '' domain = range f := by
  ext p
  constructor
  · rintro ⟨b,hb,rfl⟩
    have hs : ∃ a : P, (X a,Y a) = b := by
      rcases hb with h | h
      · exact surj_base b h
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        by_cases hy : 0 ≤ b.2
        · exact surj_finger b j hj hy
        · apply surj_base
          have he := ends j
          exact ⟨⟨by linarith [hj.1.1,he.1,rp j.1], by linarith [hj.1.2,he.2.2,rle j.1]⟩,hj.2.1,lt_of_not_ge hy⟩
    obtain ⟨a,ha⟩ := hs
    exact ⟨a,(ha ▸ (graph_f a).2).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,(graph_f a).1,(graph_f a).2⟩

lemma proj_mem (z : range f) : proj z ∈ domain := by
  have hz : z.val ∈ graph '' domain := exact_range.symm ▸ z.prop
  obtain ⟨x,hx,he⟩ := hz
  rw [← he,proj_graph]
  exact hx
lemma manifold : HasManifoldDimensionAtMost 2 (range f) := by
  let e : domain ≃ₜ range f :=
    { toFun := fun x => ⟨graph x, exact_range ▸ ⟨x,x.prop,rfl⟩⟩
      invFun := fun z => ⟨proj z,proj_mem z⟩
      left_inv := fun x => Subtype.ext (proj_graph x)
      right_inv := fun z => by
        apply Subtype.ext
        change graph (proj z) = z.val
        have hz : z.val ∈ graph '' domain := exact_range.symm ▸ z.prop
        obtain ⟨x,hx,he⟩ := hz
        rw [← he, proj_graph]
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp graph_cont).subtype_mk _
      continuous_invFun := (proj_cont.comp continuous_subtype_val).subtype_mk proj_mem }
  let eucl : B ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.piFinTwo (fun _ => ℝ)).symm.trans (PiLp.homeomorph 2 _).symm
  letI : Nonempty domain := ⟨⟨(1/2,-1/2),Or.inl ⟨⟨by norm_num,by norm_num⟩,by norm_num,by norm_num⟩⟩⟩
  have h := eucl.isOpenEmbedding.comp domain_open.isOpenEmbedding_subtypeVal
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) domain := h.singletonChartedSpace
  exact ⟨2, le_rfl, ⟨e.chartedSpace⟩⟩

noncomputable def pt (j : J) : B := ((lo j+hi j)/2,r j.1/2)
lemma pt_mem (j : J) : pt j ∈ finger j := by
  have h := (ends j).2.1
  have hr := rp j.1
  exact ⟨⟨by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩,by dsimp [pt]; linarith,by dsimp [pt]; linarith⟩
noncomputable def pick (j : J) : F := graph (pt j)
lemma pick_mem (j : J) : pick j ∈ range f := by
  rw [← exact_range]
  exact ⟨pt j, Or.inr (mem_iUnion.mpr ⟨j,pt_mem j⟩),rfl⟩
lemma pick_self (j : J) : pick j (Sum.inr j) = r j.1/2 := by
  change gh (pt j) j = _
  rw [gh,if_pos (pt_mem j).1,max_eq_left (by dsimp [pt]; linarith [rp j.1])]
  rfl
lemma pick_other {j k : J} (h : j ≠ k) : pick k (Sum.inr j) = 0 := by
  change gh (pt k) j = _
  rw [gh,if_neg (fun hj => h (intervalUnique hj (pt_mem k).1))]
lemma pick_dist {j k : J} (h : j ≠ k) : r j.1/2 ≤ dist (pick j) (pick k) := by
  have he := (lp.lipschitzWith_one_eval ⊤ (Sum.inr j : I)).dist_le_mul (pick j) (pick k)
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq,pick_self,pick_other h,sub_zero,abs_of_pos (half_pos (rp j.1))] using he

noncomputable def eps (n : ℕ) : ℝ≥0 := ⟨r n/8,by linarith [rp n]⟩
lemma card_bound (n : ℕ) : (Fintype.card (Fin 3 → Fin (M n)) : ℝ≥0∞) ≤ ENat.toENNReal (coveringNumber (eps n) (range f)) := by
  let g : (Fin 3 → Fin (M n)) → F := fun a => pick ⟨n,a⟩
  have ds : ∀ {a b : Fin 3 → Fin (M n)}, a ≠ b → r n/2 ≤ dist (g a) (g b) := by
    intro a b h
    exact pick_dist (j := ⟨n,a⟩) (k := ⟨n,b⟩) (by intro e; apply h; injection e)
  have ginj : Function.Injective g := by
    intro a b he
    by_contra hn
    have hd := ds hn
    rw [he,dist_self] at hd
    linarith [rp n]
  have hs : IsSeparated (↑(2 * eps n : ℝ≥0)) (range g) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hne
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    apply (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)).mpr
    have hab : a ≠ b := fun h => hne (congrArg g h)
    push_cast
    change (2:ℝ)*(r n/8) < dist (g a) (g b)
    linarith [ds hab,rp n]
  have hsub : range g ⊆ range f := by rintro _ ⟨a,rfl⟩; exact pick_mem ⟨n,a⟩
  have hc := ginj.encard_range
  rw [ENat.card_eq_coe_fintype_card] at hc
  have h := hc.trans ((hs.encard_le_packingNumber hsub).trans
    ((packingNumber_two_mul_le_externalCoveringNumber (eps n) (range f)).trans
      (externalCoveringNumber_le_coveringNumber (eps n) (range f))))
  exact_mod_cast ENat.toENNReal_mono h

universe ulvl vlvl
noncomputable def embed (x : F) : lp (fun _ : PUnit.{ulvl+1} => ULift.{vlvl} F) ⊤ :=
  ⟨fun _ => ULift.up x,memℓp_infty ⟨‖x‖,by rintro _ ⟨i,rfl⟩; exact le_rfl⟩⟩
lemma embed_iso : Isometry embed.{ulvl,vlvl} := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply le_antisymm
  · apply lp.norm_le_of_forall_le'
    intro i
    change ‖x-y‖ ≤ ‖x-y‖
    exact le_rfl
  · exact lp.norm_apply_le_norm ENNReal.top_ne_zero (embed x-embed y) PUnit.unit
lemma transfer {G : Type*} [MetricSpace G] {e : F → G} (he : Isometry e) :
    HasManifoldDimensionAtMost 2 (range (e ∘ f)) := by
  rw [Set.range_comp]
  obtain ⟨d, hd, ⟨hc⟩⟩ := manifold
  letI := hc
  exact ⟨d, hd, ⟨(he.isEmbedding.homeomorphImage (range f)).chartedSpace⟩⟩
lemma embed_lip : LipschitzWith 33 (embed.{ulvl,vlvl} ∘ f) := by
  simpa only [one_mul] using (embed_iso.{ulvl,vlvl}.lipschitz.comp fl)
lemma embed_cover (e : ℝ≥0) :
    coveringNumber e (range (embed.{ulvl,vlvl} ∘ f)) = coveringNumber e (range f) := by
  rw [Set.range_comp, embed_iso.{ulvl,vlvl}.coveringNumber_image]

end Wild

open Wild

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392762.main) := by
  intro h
  obtain ⟨C,hC,H⟩ := h 2 8 PUnit (ULift F) 33 (embed ∘ f) (by norm_num) embed_lip (transfer embed_iso)
  let A : ℝ := 2 * Real.pi * 33
  have hA : 1 ≤ A := by dsimp [A]; linarith [span]
  have bound (n : ℕ) : (2:ℝ)^n ≤ C*(128*A)^2 := by
    have epos : 0 < eps n := by change (0:ℝ) < r n/8; linarith [rp n]
    have ele : (eps n : ℝ) ≤ A := by change r n / 8 ≤ A; linarith [rle n]
    have hh := H (eps n) epos ele
    simp only [embed_cover] at hh
    have hc := (card_bound n).trans hh
    change (Fintype.card (Fin 3 → Fin (M n)) : ℝ≥0∞) ≤ ENNReal.ofReal (C*(A/(r n/8))^2) at hc
    have hn : 0 ≤ C*(A/(r n/8))^2 := mul_nonneg hC.le (sq_nonneg _)
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hn] at hc
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hc
    have hr : 0 < (2:ℝ)^n := by positivity
    have hs : A / (r n/8) = 128*A*2^n := by
      rw [r,one_div,inv_pow]
      field_simp
      ring
    rw [hs, mul_pow] at hc
    apply le_of_mul_le_mul_right _ (show 0 < ((2:ℝ)^n)^2 by positivity)
    norm_num at hc
    nlinarith [hc]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C*(128*A)^2) (by norm_num : (1:ℝ)<2)
  exact (not_lt_of_ge (bound n)) hn