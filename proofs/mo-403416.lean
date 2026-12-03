import OMAStatements.S_mo_403416

namespace OMA.AP
open OMA.S_mo_403416

-- Sections obtained by fixing a binary suffix.
def sec (P : Set ℕ) (k r : ℕ) : Set ℕ := {x | x * 2^k + r ∈ P}

lemma sec_zero (P : Set ℕ) : sec P 0 0 = P := by ext x; simp [sec]

lemma sec_comp (P : Set ℕ) (i a j b : ℕ) :
    sec (sec P i a) j b = sec P (i+j) (b*2^i+a) := by
  have h (x : ℕ) : (x*2^j+b)*2^i+a = x*2^(i+j)+(b*2^i+a) := by rw [pow_add]; ring
  ext x
  simp only [sec, Set.mem_ofPred_eq, h]

lemma word_bound {i j a b : ℕ} (ha : a < 2^i) (hb : b < 2^j) : b*2^i+a < 2^(i+j) := by
  rw [pow_add, mul_comm (2^i)]
  have h := Nat.mul_le_mul_right (2^i) (show b+1 ≤ 2^j by omega)
  rw [Nat.add_mul, one_mul] at h
  omega

lemma sec_cut (P : Set ℕ) (i k a : ℕ) (hi : i ≤ k) :
    sec (sec P i (a % 2^i)) (k-i) (a / 2^i) = sec P k a := by
  rw [sec_comp, show i+(k-i) = k by omega, Nat.div_add_mod']

lemma collision {α : Type} (F : Finset α) (L : ℕ) (f : Fin L → α)
    (hF : F.card < L) (hf : ∀ n, f n ∈ F) :
    ∃ i j : Fin L, (i : ℕ) < (j : ℕ) ∧ f i = f j := by
  classical
  have h : ¬ Function.Injective (fun n => (⟨f n, hf n⟩ : F)) := by
    intro h
    have H := Fintype.card_le_of_injective _ h
    simp only [Fintype.card_fin, Fintype.card_coe] at H
    omega
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨i,j,he,hn⟩ := h
  have HE := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact ⟨i,j,hlt,HE⟩
  · exact ⟨j,i,hgt,HE.symm⟩

def Closed (F : Finset (Set ℕ)) := ∀ P ∈ F, ∀ k a : ℕ, a < 2^k → sec P k a ∈ F

-- Delete a repeated section state, keeping the affine map modulo d.
lemma shorten {F : Finset (Set ℕ)} (hF : Closed F) {N : ℕ} (hN : F.card ≤ N)
    {P : Set ℕ} (hP : P ∈ F) {d : ℕ} (hd : 0 < d) (k a : ℕ) (ha : a < 2^k) :
    ∃ i < N*(d*d), ∃ b < 2^i, sec P i b = sec P k a ∧
      Nat.ModEq d b a ∧ Nat.ModEq d (2^i) (2^k) := by
  classical
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases hk : k < N*(d*d)
    · exact ⟨k,hk,a,ha,rfl,Nat.ModEq.refl _,Nat.ModEq.refl _⟩
    let f (i : Fin (k+1)) := (sec P i (a % 2^(i : ℕ)), (a % 2^(i : ℕ)) % d, 2^(i : ℕ) % d)
    have hcard : (F ×ˢ (Finset.range d ×ˢ Finset.range d)).card < k+1 := by
      simpa using (lt_of_le_of_lt (Nat.mul_le_mul_right (d*d) hN) (show N*(d*d) < k+1 by omega))
    obtain ⟨i,j,hij,he⟩ := collision _ _ f hcard (by
      intro x
      simpa [f, Nat.mod_lt _ hd] using hF P hP (x : ℕ) (a % 2^(x : ℕ)) (Nat.mod_lt _ (by positivity)))
    let I : ℕ := i
    let J : ℕ := j
    have hij' : I < J := hij
    have hjk : J ≤ k := by have := j.isLt; dsimp [J]; omega
    have he₁ : sec P I (a % 2^I) = sec P J (a % 2^J) := congrArg Prod.fst he
    have he₂ : Nat.ModEq d (a % 2^I) (a % 2^J) := congrArg (fun x : Set ℕ × ℕ × ℕ => x.2.1) he
    have he₃ : Nat.ModEq d (2^I) (2^J) := congrArg (fun x : Set ℕ × ℕ × ℕ => x.2.2) he
    let b := (a / 2^J)*2^I + a % 2^I
    have hb : b < 2^(I+(k-J)) := by
      apply word_bound (Nat.mod_lt _ (by positivity))
      apply (Nat.div_lt_iff_lt_mul (by positivity)).2
      rwa [← pow_add, show k-J+J = k by omega]
    obtain ⟨l,hl,c,hc,h1,h2,h3⟩ := ih (I+(k-J)) (by omega) b hb
    refine ⟨l,hl,c,hc,h1.trans ?_,h2.trans ?_,h3.trans ?_⟩
    · rw [← sec_comp, he₁, sec_cut _ _ _ _ hjk]
    · have H := ((Nat.ModEq.refl (a / 2^J)).mul he₃).add he₂
      rwa [Nat.div_add_mod'] at H
    · have HH := he₃.mul (Nat.ModEq.refl (2^(k-J)))
      rwa [← pow_add, ← pow_add, show J+(k-J) = k by omega] at HH

def Reach (P Q : Set ℕ) := ∃ k a : ℕ, a < 2^k ∧ sec P k a = Q

lemma reach_refl (P : Set ℕ) : Reach P P := ⟨0,0,by norm_num,sec_zero P⟩

lemma reach_trans {P Q R : Set ℕ} (h₁ : Reach P Q) (h₂ : Reach Q R) : Reach P R := by
  obtain ⟨i,a,ha,rfl⟩ := h₁
  obtain ⟨j,b,hb,he⟩ := h₂
  exact ⟨i+j,b*2^i+a,word_bound ha hb,(sec_comp P i a j b).symm.trans he⟩

lemma terminal {F : Finset (Set ℕ)} (hF : Closed F) {P : Set ℕ} (hP : P ∈ F) :
    ∃ Q ∈ F, Reach P Q ∧ ∀ R, Reach Q R → Reach R Q := by
  classical
  let f (Q : Set ℕ) := F.filter (Reach Q)
  let E := F.filter (Reach P)
  have hE : E.Nonempty := ⟨P,Finset.mem_filter.mpr ⟨hP,reach_refl P⟩⟩
  obtain ⟨Q,hQ,hmin⟩ := Finset.exists_min_image E (fun Q => (f Q).card) hE
  obtain ⟨hQF,hPQ⟩ := Finset.mem_filter.mp hQ
  refine ⟨Q,hQF,hPQ,?_⟩
  intro R hQR
  have hRF : R ∈ F := by
    obtain ⟨i,a,ha,rfl⟩ := hQR
    exact hF Q hQF i a ha
  have hRE : R ∈ E := Finset.mem_filter.mpr ⟨hRF,reach_trans hPQ hQR⟩
  have hsub : f R ⊆ f Q := by
    intro S hS
    obtain ⟨hSF,hRS⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨hSF,reach_trans hQR hRS⟩
  have he := Finset.eq_of_subset_of_card_le hsub (hmin R hRE)
  have hmem : Q ∈ f Q := Finset.mem_filter.mpr ⟨hQF,reach_refl Q⟩
  rw [← he] at hmem
  exact (Finset.mem_filter.mp hmem).2

lemma factor_odd {d : ℕ} (hd : 0 < d) : ∃ k q : ℕ, 0 < q ∧ Nat.Coprime 2 q ∧ d = 2^k*q := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d % 2 = 0
    · obtain ⟨k,q,hq,hc,he⟩ := ih (d/2) (by omega) (by omega)
      exact ⟨k+1,q,hq,hc,by rw [pow_succ, show d = (d/2)*2 by omega, he]; ring⟩
    · exact ⟨0,d,hd,Nat.prime_two.coprime_iff_not_dvd.mpr (by rwa [Nat.dvd_iff_mod_eq_zero]), by simp⟩

lemma unit_pow {q : ℕ} (h : Nat.Coprime 2 q) (k : ℕ) : IsUnit ((2 : ZMod q)^k) := by
  have hh := (ZMod.isUnit_iff_coprime 2 q).2 h
  exact hh.pow k

lemma copy_coset {q : ℕ} (hc : Nat.Coprime 2 q) {P : Set ℕ} {c : ZMod q}
    (h : ∀ x : ℕ, (x : ZMod q) = c → x ∈ P) (k a : ℕ) :
    ∃ c' : ZMod q, ∀ x : ℕ, (x : ZMod q) = c' → x ∈ sec P k a := by
  obtain ⟨u,hu⟩ := unit_pow hc k
  refine ⟨(c - (a : ZMod q)) * ↑u⁻¹, fun x hx => h _ ?_⟩
  push_cast
  rw [hx, ← hu, mul_assoc]
  simp

-- Two equal-length loops force translation invariance of the bad residues.
lemma loop_coset {q : ℕ} (hq : 0 < q) (hc : Nat.Coprime 2 q) {P : Set ℕ} {c : ZMod q}
    (h : ∀ x : ℕ, (x : ZMod q) = c → x ∈ P) {k a b : ℕ} (hab : a < b)
    (ha : sec P k a = P) (hb : sec P k b = P) :
    ∃ r < b-a, ∀ x : ℕ, x % (b-a) = r → x ∈ P := by
  classical
  let : NeZero q := ⟨by omega⟩
  let V : Set (ZMod q) := {z | ∃ x : ℕ, x ∉ P ∧ (x : ZMod q) = z}
  have step (t : ℕ) (ht : sec P k t = P) (z : ZMod q) (hz : z ∈ V) : z*2^k+(t : ZMod q) ∈ V := by
    obtain ⟨x,hx,rfl⟩ := hz
    refine ⟨x*2^k+t, ?_, by push_cast; rfl⟩
    rw [← ht] at hx
    exact hx
  let f (z : V) : V := ⟨z.1*2^k+(a : ZMod q),step a ha z z.2⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    have he : u.1 * (2 : ZMod q)^k + (a : ZMod q) = v.1 * (2 : ZMod q)^k + (a : ZMod q) := congrArg Subtype.val huv
    exact (unit_pow hc k).mul_right_cancel (add_right_cancel he)
  have translate (z : ZMod q) (hz : z ∈ V) : z + ((b-a : ℕ) : ZMod q) ∈ V := by
    obtain ⟨w,hw⟩ := Finite.surjective_of_injective hf ⟨z,hz⟩
    have he : w.1*(2 : ZMod q)^k+(a : ZMod q) = z := congrArg Subtype.val hw
    rw [← he, Nat.cast_sub (by omega : a ≤ b)]
    convert step b hb w w.2 using 1
    ring
  have iterate (z : ZMod q) (hz : z ∈ V) (n : ℕ) : z + (n : ZMod q)*((b-a : ℕ) : ZMod q) ∈ V := by
    induction n with
    | zero => simpa
    | succ n ih => simpa [Nat.cast_succ, add_mul, add_assoc] using translate _ ih
  let v := c.val
  let d := b-a
  refine ⟨v % d, Nat.mod_lt _ (by dsimp [d]; omega), ?_⟩
  intro x hx
  by_contra hbad
  have H := iterate (x : ZMod q) (show (x : ZMod q) ∈ V from ⟨x,hbad,rfl⟩)
    ((q - (x/d)%q) + v/d)
  have hx' : (x : ZMod q) = (x/d : ℕ)*(d : ZMod q) + (x%d : ℕ) := by
    simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod q) (Nat.div_add_mod' x d).symm
  have hv' : (v : ZMod q) = (v/d : ℕ)*(d : ZMod q) + (v%d : ℕ) := by
    simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod q) (Nat.div_add_mod' v d).symm
  have he : ((q - (x/d)%q : ℕ) : ZMod q) = - ((x/d : ℕ) : ZMod q) := by
    rw [Nat.cast_sub (Nat.mod_lt _ hq).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
  change (x : ZMod q) + (((q - (x/d)%q) + v/d : ℕ) : ZMod q) * (d : ZMod q) ∈ V at H
  push_cast [he] at H
  have hh : (x : ZMod q) + (- ((x/d : ℕ) : ZMod q) + (v/d : ℕ)) * (d : ZMod q) = (v : ZMod q) := by
    rw [hx',hv',hx]
    ring
  rw [hh, ZMod.natCast_zmod_val] at H
  obtain ⟨y,hy,he⟩ := H
  exact hy (h y he)

def HasAP (P : Set ℕ) := ∃ b d : ℕ, 0 < d ∧ ∀ n : ℕ, b+n*d ∈ P

def boundedAP (P : Set ℕ) (N : ℕ) :=
  ∃ k < N, ∃ a < 2^k, ∃ d < 2^N, 0 < d ∧ ∃ r < d,
    ∀ x < 2^(N*(d*d)), x % d = r → x ∈ sec P k a

lemma ap_iff_bounded {F : Finset (Set ℕ)} (hF : Closed F) {N : ℕ} (hN : F.card ≤ N)
    {P : Set ℕ} (hP : P ∈ F) : HasAP P ↔ boundedAP P N := by
  constructor
  · rintro ⟨b,d,hd,h⟩
    obtain ⟨k,q,hq,hc,rfl⟩ := factor_odd hd
    let K := k+b
    have hb : b < 2^K := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega))
    let P₀ := sec P K b
    have h₀ : ∀ x : ℕ, (x : ZMod q) = (0 : ZMod q) → x ∈ P₀ := by
      intro x hx
      rw [ZMod.natCast_eq_zero_iff] at hx
      obtain ⟨u,rfl⟩ := hx
      change q*u*2^K+b ∈ P
      have he : q*u*2^K+b = b+(u*2^b)*(2^k*q) := by dsimp [K]; rw [pow_add]; ring
      rw [he]
      exact h _
    obtain ⟨Q,hQ,hP₀Q,hback⟩ := terminal hF (hF P hP K b hb)
    have hPQ := reach_trans (show Reach P P₀ from ⟨K,b,hb,rfl⟩) hP₀Q
    obtain ⟨i,a,ha,he⟩ := hPQ
    obtain ⟨i',hi',a',ha',he',_,_⟩ := shorten hF hN hP (d := 1) (by decide) i a ha
    rw [he] at he'
    obtain ⟨j,c,hc',hj⟩ := hP₀Q
    obtain ⟨c',hQc⟩ := copy_coset hc h₀ j c
    rw [hj] at hQc
    obtain ⟨s,t,hst,hst'⟩ := collision F (2^N) (fun z => sec Q N z)
      (lt_of_le_of_lt hN Nat.lt_two_pow_self) (fun z => hF Q hQ N z z.isLt)
    obtain ⟨l,w,hw,hloop⟩ := hback _ ⟨N,s,s.isLt,rfl⟩
    have ha₁ : sec Q (N+l) (w*2^N+s) = Q := (sec_comp Q N s l w).symm.trans hloop
    have ha₂ : sec Q (N+l) (w*2^N+t) = Q := by rw [← sec_comp, ← hst', hloop]
    obtain ⟨r,hr,hall⟩ := loop_coset hq hc hQc (by omega : w*2^N+(s : ℕ) < w*2^N+(t : ℕ)) ha₁ ha₂
    have hdelta : w*2^N+(t : ℕ)-(w*2^N+(s : ℕ)) = (t : ℕ)-(s : ℕ) := by omega
    rw [hdelta] at hr hall
    refine ⟨i',by simpa using hi',a',ha',(t : ℕ)-(s : ℕ),?_,by omega,r,hr,?_⟩
    · have := t.isLt; omega
    · intro x _ hx
      rw [he']
      exact hall x hx
  · rintro ⟨k,hk,a,ha,d,hd',hd,r,hr,h⟩
    have hQ := hF P hP k a ha
    have hAll (x : ℕ) (hx : x % d = r) : x ∈ sec P k a := by
      obtain ⟨i,hi,b,hb,he,hm,_⟩ := shorten hF hN hQ hd (x+1) x
        (lt_trans (by omega) Nat.lt_two_pow_self)
      have hb' : b < 2^(N*(d*d)) := lt_trans hb (Nat.pow_lt_pow_right (by decide) hi)
      have H := h b hb' ((show b%d = x%d from hm).trans hx)
      have H0 : 0 ∈ sec (sec P k a) i b := by simpa [sec] using H
      rw [he] at H0
      simpa [sec] using H0
    refine ⟨r*2^k+a,d*2^k,by positivity,fun n => ?_⟩
    have H := hAll (r+n*d) (by simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr])
    change (r+n*d)*2^k+a ∈ P at H
    convert H using 1
    ring

lemma base_mem {B : Finset ℕ} {T : Finset (ℕ × ℕ)} {x : ℕ} (hx : x ∈ B) :
    x ∈ orbit B T := Set.mem_iUnion.mpr ⟨0, hx⟩

lemma next_mem {B : Finset ℕ} {T : Finset (ℕ × ℕ)} {x : ℕ} {p : ℕ × ℕ}
    (hx : x ∈ orbit B T) (hp : p ∈ T) : x * p.1 + p.2 ∈ orbit B T := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i+1, Or.inr ⟨x, hi, p, hp, rfl⟩⟩

lemma stage_cases {B : Finset ℕ} {T : Finset (ℕ × ℕ)}
    (hT : ∀ p ∈ T, 0 < p.1 ∧ p.2 < p.1) {x i : ℕ} (hx : x ∈ stage B T i) :
    x ∈ B ∨ ∃ y < x, y ∈ orbit B T ∧ ∃ p ∈ T, 1 < p.1 ∧ x = y * p.1 + p.2 := by
  induction i with
  | zero => exact Or.inl hx
  | succ i ih =>
    rcases hx with h | ⟨y, hy, p, hp, he⟩
    · exact ih h
    have hp' := hT p hp
    have hyx : y ≤ x := by rw [he]; nlinarith
    by_cases hy' : y = x
    · exact ih (hy' ▸ hy)
    · have hm : 1 < p.1 := by
        by_contra! hh
        have : p.1 = 1 := by omega
        rw [this] at hp' he
        simp only [mul_one] at he
        omega
      exact Or.inr ⟨y, lt_of_le_of_ne hyx hy', Set.mem_iUnion.mpr ⟨i, hy⟩, p, hp, hm, he⟩

lemma orbit_cases {B : Finset ℕ} {T : Finset (ℕ × ℕ)}
    (hT : ∀ p ∈ T, 0 < p.1 ∧ p.2 < p.1) {x : ℕ} (hx : x ∈ orbit B T) :
    x ∈ B ∨ ∃ y < x, y ∈ orbit B T ∧ ∃ p ∈ T, 1 < p.1 ∧ x = y * p.1 + p.2 := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact stage_cases hT hi

lemma stage_mono (B : Finset ℕ) (T : Finset (ℕ × ℕ)) : Monotone (stage B T) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl h

lemma stage_bound {B : Finset ℕ} {T : Finset (ℕ × ℕ)}
    (hT : ∀ p ∈ T, 0 < p.1 ∧ p.2 < p.1) (x : ℕ) :
    x ∈ orbit B T ↔ x ∈ stage B T x := by
  refine ⟨?_, fun hx => Set.mem_iUnion.mpr ⟨x, hx⟩⟩
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    rcases orbit_cases hT hx with hb | ⟨y, hy, hys, p, hp, _, rfl⟩
    · exact stage_mono B T (Nat.zero_le x) (show x ∈ stage B T 0 from hb)
    · exact stage_mono B T (Nat.succ_le_of_lt hy)
        (Or.inr ⟨y, ih y hy hys, p, hp, rfl⟩ : y*p.1+p.2 ∈ stage B T (y+1))

abbrev AtomIndex (C M : ℕ) := Fin (C+1) ⊕ (Fin (M+1) × Fin (M+1))

def atom (P : Set ℕ) (C M : ℕ) (i : AtomIndex C M) : Set ℕ :=
  match i with
  | Sum.inl n => {(n : ℕ)}
  | Sum.inr (j, a) => {x | (a : ℕ) < 2^(j : ℕ) ∧ ∃ y ∈ P, x = y*2^(j : ℕ)+(a : ℕ)}

lemma kernel_atoms {B : Finset ℕ} {T : Finset (ℕ × ℕ)} {C M : ℕ}
    (hB : ∀ n ∈ B, n ≤ C) (hT : ∀ p ∈ T, 0 < p.1 ∧ (∃ j : ℕ, p.1 = 2^j) ∧ p.2 < p.1 ∧ p.1 ≤ M) :
    ∀ (i : AtomIndex C M) (b : ℕ), b < 2 → ∀ n ∈ sec (atom (orbit B T) C M i) 1 b,
    ∃ i', n ∈ atom (orbit B T) C M i' ∧ atom (orbit B T) C M i' ⊆ sec (atom (orbit B T) C M i) 1 b := by
  intro i b hb n hn
  rcases i with a | ⟨j,a⟩
  · change n*2+b = (a : ℕ) at hn
    have H : n < C+1 := by have := a.isLt; omega
    refine ⟨Sum.inl ⟨n, H⟩, rfl, ?_⟩
    intro z hz
    change z = n at hz
    subst z
    exact hn
  · change (a : ℕ) < 2^(j : ℕ) ∧ ∃ y ∈ orbit B T, n*2+b = y*2^(j : ℕ)+(a : ℕ) at hn
    obtain ⟨ha, y, hy, he⟩ := hn
    by_cases hj : (j : ℕ) = 0
    · have ha0 : (a : ℕ) = 0 := by simpa [hj] using ha
      have H : n*2+b ∈ orbit B T := by rw [he]; simpa [hj,ha0] using hy
      rcases orbit_cases (fun p hp => ⟨(hT p hp).1,(hT p hp).2.2.1⟩) H with Hbase | ⟨w, _, hw, p, hp, hp1, he₁⟩
      · have H' : n < C+1 := by have := hB _ Hbase; omega
        refine ⟨Sum.inl ⟨n, H'⟩, rfl, ?_⟩
        intro z hz
        change z = n at hz
        subst z
        exact ⟨ha, y, hy, he⟩
      · obtain ⟨_, ⟨l, hl⟩, hpa, hpM⟩ := hT p hp
        cases l with
        | zero => simp [hl] at hp1
        | succ l =>
          rw [hl, pow_succ, ← mul_assoc] at he₁
          rw [hl, pow_succ] at hpa
          have hlM : l < M+1 := by have := Nat.lt_two_pow_self (n := l+1); omega
          have haM : p.2 / 2 < M+1 := by omega
          have hx : n = w*2^l + p.2/2 := by omega
          have hbit : p.2 % 2 = b := by omega
          refine ⟨Sum.inr (⟨l, hlM⟩, ⟨p.2/2, haM⟩), ⟨?_, w, hw, hx⟩, ?_⟩
          · change p.2/2 < 2^l
            omega
          · intro z hz
            obtain ⟨_, v, hv, hz⟩ := hz
            change z = v*2^l + p.2/2 at hz
            have hv' := next_mem hv hp
            rw [hl, pow_succ, ← mul_assoc] at hv'
            have he' : z*2+b = v*2^l*2+p.2 := by omega
            exact ⟨ha, z*2+b, he' ▸ hv', by simp [hj, ha0]⟩
    · let l := (j : ℕ) - 1
      have hl : (j : ℕ) = l+1 := by dsimp [l]; omega
      rw [hl, pow_succ, ← mul_assoc] at he
      have ha' : (a : ℕ) < 2^l*2 := by rwa [hl, pow_succ] at ha
      have hlM : l < M+1 := by have := j.isLt; omega
      have haM : (a : ℕ)/2 < M+1 := by have := a.isLt; omega
      have hx : n = y*2^l + (a : ℕ)/2 := by omega
      have hbit : (a : ℕ)%2 = b := by omega
      refine ⟨Sum.inr (⟨l, hlM⟩, ⟨(a : ℕ)/2, haM⟩), ⟨?_, y, hy, hx⟩, ?_⟩
      · change (a : ℕ)/2 < 2^l
        omega
      · intro z hz
        obtain ⟨_, w, hw, hz⟩ := hz
        change z = w*2^l + (a : ℕ)/2 at hz
        refine ⟨ha, w, hw, ?_⟩
        change z*2+b = w*2^(j : ℕ)+(a : ℕ)
        rw [hl, pow_succ, ← mul_assoc]
        omega

def bound (C M : ℕ) : ℕ := 2^(C+1+(M+1)*(M+1))

lemma family {P : Set ℕ} {C M : ℕ}
    (H : ∀ (i : AtomIndex C M) (b : ℕ), b < 2 → ∀ n ∈ sec (atom P C M i) 1 b,
      ∃ i', n ∈ atom P C M i' ∧ atom P C M i' ⊆ sec (atom P C M i) 1 b) :
    ∃ F : Finset (Set ℕ), F.card ≤ bound C M ∧ P ∈ F ∧ Closed F := by
  classical
  let A := atom P C M
  let U (s : Finset (AtomIndex C M)) : Set ℕ := {x | ∃ i ∈ s, x ∈ A i}
  let E := (Finset.univ : Finset (AtomIndex C M)).powerset
  let F := E.image U
  have he (s : Finset (AtomIndex C M)) : s ∈ E := Finset.mem_powerset.mpr (Finset.subset_univ _)
  refine ⟨F, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp [E, bound, AtomIndex]
  · refine Finset.mem_image.mpr ⟨{Sum.inr (0,0)}, he _, ?_⟩
    ext x
    change (∃ i ∈ ({Sum.inr (0,0)} : Finset (AtomIndex C M)), x ∈ A i) ↔ x ∈ P
    constructor
    · rintro ⟨i,hi,hx⟩
      obtain rfl := Finset.mem_singleton.mp hi
      simpa [A, atom] using hx
    · intro hx
      exact ⟨_, Finset.mem_singleton_self _, by simpa [A, atom] using hx⟩
  · have bit (Q : Set ℕ) (hQ : Q ∈ F) (b : ℕ) (hb : b < 2) : sec Q 1 b ∈ F := by
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hQ
      let t := (Finset.univ : Finset (AtomIndex C M)).filter (fun i => A i ⊆ sec (U s) 1 b)
      refine Finset.mem_image.mpr ⟨t,he _,?_⟩
      ext x
      constructor
      · rintro ⟨j,hj,hx⟩
        exact (Finset.mem_filter.mp hj).2 hx
      · intro hx
        obtain ⟨i,hi,hx⟩ := hx
        obtain ⟨j,hj,hs⟩ := H i b hb x hx
        refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hj⟩
        exact fun y hy => ⟨i,hi,hs hy⟩
    intro Q hQ k
    induction k generalizing Q with
    | zero =>
      intro a ha
      have : a = 0 := by simpa using ha
      subst a
      rwa [sec_zero]
    | succ k ih =>
      intro a ha
      rw [← sec_cut Q 1 (k+1) a (by omega), show k+1-1 = k by omega]
      apply ih _ (bit Q hQ (a % 2^1) (Nat.mod_lt _ (by decide)))
      exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)

abbrev Input := List ℕ × List (ℕ × ℕ)
def nStates (s : Input) : ℕ := bound s.1.sum (s.2.map Prod.fst).sum

def update (ts : List (ℕ × ℕ)) (l : List ℕ) : List ℕ :=
  l ++ l.flatMap (fun x => ts.map (fun p => x * p.1 + p.2))
def run (s : Input) (i : ℕ) : List ℕ := i.rec s.1 (fun _ l => update s.2 l)
def memOrb (s : Input) (x : ℕ) : Bool := (run s x).any (fun a => a == x)

lemma mem_run (s : Input) (i x : ℕ) :
    x ∈ run s i ↔ x ∈ stage s.1.toFinset s.2.toFinset i := by
  induction i generalizing x with
  | zero => simp [run, stage]
  | succ i ih =>
    change x ∈ update s.2 (run s i) ↔ _
    simp only [update, stage, List.mem_append, List.mem_flatMap, List.mem_map,
      Set.mem_union, Set.mem_ofPred_eq, List.mem_toFinset, ih, eq_comm]

lemma memOrb_spec (s : Input) (hp : ∀ p ∈ s.2.toFinset, 0 < p.1 ∧ p.2 < p.1) (x : ℕ) :
    memOrb s x = true ↔ x ∈ orbit s.1.toFinset s.2.toFinset := by
  simp only [memOrb, List.any_eq_true, beq_iff_eq, exists_eq_right, mem_run, stage_bound hp]

def bex (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).any f
def ball (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

def search (N : ℕ) (test : ℕ → Bool) : Bool :=
  bex N fun k => bex (2^k) fun a => bex (2^N) fun d => bex d fun r =>
    ball (2^(N*(d*d))) fun x => !(x % d == r) || test (x * 2^k + a)
def answer (bs : List ℕ) (ts : List (ℕ × ℕ)) : Bool := search (nStates (bs,ts)) (memOrb (bs,ts))

open Primrec

lemma pr_pow2 : Primrec fun n : ℕ => (2:ℕ)^n :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (const 2) Primrec.id
lemma pr_bound : Primrec₂ bound :=
  (pr_pow2.comp (nat_add.comp (succ.comp fst) (nat_mul.comp (succ.comp snd) (succ.comp snd)))).to₂
lemma pr_sum {α : Type} [Primcodable α] {f : α → List ℕ} (hf : Primrec f) : Primrec fun s => (f s).sum :=
  (list_foldr hf (const 0) (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun s => by
    induction f s <;> simp [*]
lemma pr_nStates : Primrec nStates := pr_bound.comp (pr_sum fst) (pr_sum (list_map snd (fst.comp snd).to₂))

lemma pr_update : Primrec₂ update := by
  have h : Primrec₂ fun (s : (List (ℕ × ℕ) × List ℕ) × ℕ) (p : ℕ × ℕ) => s.2 * p.1 + p.2 :=
    (nat_add.comp (nat_mul.comp (snd.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact (list_append.comp snd (list_flatMap snd (list_map (fst.comp fst) h).to₂)).to₂
lemma pr_run : Primrec₂ run := nat_rec fst (pr_update.comp₂ (snd.comp₂ Primrec₂.left) (snd.comp₂ Primrec₂.right))

lemma pr_any {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun a => (f a).any (p a) :=
  (list_foldr hf (const false) (Primrec.or.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq
    fun a => by induction f a <;> simp [*]
lemma pr_all {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun a => (f a).all (p a) :=
  (list_foldr hf (const true) (Primrec.and.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq
    fun a => by induction f a <;> simp [*]
lemma pr_memOrb : Primrec₂ memOrb := by
  have h : Primrec₂ (fun (s : Input × ℕ) (a : ℕ) => a == s.2) := (Primrec.beq.comp snd (snd.comp fst)).to₂
  exact (pr_any pr_run h).to₂
lemma pr_bex {α : Type} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) : Primrec fun s => bex (n s) (p s) := pr_any (list_range.comp hn) hp
lemma pr_ball {α : Type} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) : Primrec fun s => ball (n s) (p s) := pr_all (list_range.comp hn) hp

lemma pr_search {α : Type} [Primcodable α] {N : α → ℕ} {test : α → ℕ → Bool}
    (hn : Primrec N) (ht : Primrec₂ test) : Primrec fun s => search (N s) (test s) := by
  have H : Primrec₂ fun (z : (((α × ℕ) × ℕ) × ℕ) × ℕ) (x : ℕ) =>
    !(x % z.1.2 == z.2) || test z.1.1.1.1 (x * 2^z.1.1.1.2 + z.1.1.2) :=
    (Primrec.or.comp
      (Primrec.not.comp (Primrec.beq.comp (nat_mod.comp snd (snd.comp (fst.comp fst))) (snd.comp fst)))
      (ht.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))
        (nat_add.comp (nat_mul.comp snd (pr_pow2.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))))
          (snd.comp (fst.comp (fst.comp fst)))))).to₂
  have H4 := (pr_ball (pr_pow2.comp (nat_mul.comp (hn.comp (fst.comp (fst.comp (fst.comp fst))))
    (nat_mul.comp (snd.comp fst) (snd.comp fst)))) H).to₂
  have H3 := (pr_bex snd H4).to₂
  have H2 := (pr_bex (pr_pow2.comp (hn.comp (fst.comp fst))) H3).to₂
  have H1 := (pr_bex (pr_pow2.comp snd) H2).to₂
  exact pr_bex hn H1
lemma answer_comp : Computable₂ answer := Primrec.to_comp (pr_search pr_nStates pr_memOrb)

lemma search_spec (N : ℕ) (test : ℕ → Bool) : search N test = true ↔
    ∃ k < N, ∃ a < 2^k, ∃ d < 2^N, 0 < d ∧ ∃ r < d,
      ∀ x < 2^(N*(d*d)), x % d = r → test (x*2^k+a) = true := by
  simp only [search, bex, ball, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨k,hk,a,ha,d,hd,r,hr,h⟩
    exact ⟨k,hk,a,ha,d,hd,by omega,r,hr,fun x hx he => (h x hx).resolve_left (by simp [he])⟩
  · rintro ⟨k,hk,a,ha,d,hd,_,r,hr,h⟩
    refine ⟨k,hk,a,ha,d,hd,r,hr,fun x hx => ?_⟩
    by_cases he : x % d = r
    · exact Or.inr (h x hx he)
    · exact Or.inl (by simpa using he)

end OMA.AP

open OMA.AP OMA.S_mo_403416

theorem OMA.solution : type_of% @OMA.S_mo_403416.main := by
  refine ⟨answer, answer_comp, ?_⟩
  intro bs ts hv
  have hB : ∀ x ∈ bs.toFinset, x ≤ bs.sum := fun x hx => List.le_sum_of_mem (List.mem_toFinset.mp hx)
  have hT : ∀ p ∈ ts.toFinset, 0 < p.1 ∧ (∃ j : ℕ, p.1 = 2^j) ∧ p.2 < p.1 ∧ p.1 ≤ (ts.map Prod.fst).sum := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := hv p hp
    exact ⟨h₁,h₂,h₃,List.le_sum_of_mem (List.mem_map.mpr ⟨p,List.mem_toFinset.mp hp,rfl⟩)⟩
  obtain ⟨F,hN,hP,hF⟩ := family (kernel_atoms hB hT)
  change answer bs ts = true ↔ HasAP (orbit bs.toFinset ts.toFinset)
  rw [ap_iff_bounded hF hN hP]
  simp only [answer, search_spec, memOrb_spec (bs,ts) (fun p hp => ⟨(hv p hp).1,(hv p hp).2.2⟩),
    boundedAP, sec, Set.mem_ofPred_eq, nStates]
