import OMAStatements.S_mo_481946

open scoped Pointwise

namespace OMA.RightOrderExample

abbrev K := ULift (ℤ ×ₗ ℤ)

def encode (p : ℤ × ℤ) : K := ULift.up (toLex p)
def decode (a : K) : ℤ × ℤ := ofLex a.down

def sgn (a : ℤ) : ℤ := if a % 2 = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := rfl

theorem sgn_add (a b : ℤ) : sgn (a + b) = sgn a * sgn b := by
  unfold sgn
  split <;> split <;> split <;> first | rfl | omega

def kmul (a b : K) : K :=
  encode ((decode a).1 + (decode b).1, (decode a).2 + sgn (decode a).1 * (decode b).2)
def kinv (a : K) : K := encode (-(decode a).1, -(sgn (-(decode a).1) * (decode a).2))

instance : Mul K := ⟨kmul⟩
instance : Inv K := ⟨kinv⟩
instance : One K := ⟨encode (0, 0)⟩

instance : Group K := Group.ofLeftAxioms
  (by
    intro a b c
    change kmul (kmul a b) c = kmul a (kmul b c)
    apply congrArg encode
    apply Prod.ext
    · simp [kmul, encode, decode, add_assoc]
    · simp [kmul, encode, decode, sgn_add]
      ring)
  (by
    intro a
    change kmul (encode (0, 0)) a = a
    simp [kmul, encode, decode])
  (by
    intro a
    change kmul (kinv a) a = encode (0, 0)
    simp [kmul, kinv, encode, decode])

theorem right_lt (c : K) : StrictMono (fun x : K => x * c) := by
  intro a b h
  change a.down < b.down at h
  change (a * c).down < (b * c).down
  rw [Prod.Lex.lt_iff] at h ⊢
  change (decode a).1 + (decode c).1 < (decode b).1 + (decode c).1 ∨
    (decode a).1 + (decode c).1 = (decode b).1 + (decode c).1 ∧
      (decode a).2 + sgn (decode a).1 * (decode c).2 <
        (decode b).2 + sgn (decode b).1 * (decode c).2
  change (decode a).1 < (decode b).1 ∨
    (decode a).1 = (decode b).1 ∧ (decode a).2 < (decode b).2 at h
  rcases h with h | ⟨h₁, h₂⟩
  · exact Or.inl (by omega)
  · rw [h₁]
    exact Or.inr ⟨rfl, by omega⟩

def b : K := encode (1, 0)
def c : K := encode (1, 1)
def d : K := encode (2, -1)
def m : K := encode (2, 0)
def S : Finset K := {1, b, c, d, m}

theorem one_mem : (1 : K) ∈ S := by decide
theorem b_mem : b ∈ S := by decide
theorem d_mem : d ∈ S := by decide
theorem m_mem : m ∈ S := by decide
theorem size : 2 ≤ S.card := by decide
theorem pos (x : K) (hx : x ∈ S) : 1 ≤ x := by
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h | h | h <;> subst x <;> decide

theorem max_m (x : K) (hx : x ∈ S) : x ≤ m := by
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h | h | h <;> subst x <;> decide

def baseDec : DecidableEq K := inferInstance

def gain (de : DecidableEq K) : Prop :=
  letI := de
  ((S.erase m) * (S.erase m)).card + 3 ≤ (S * S).card

theorem not_gain : ¬ gain baseDec := by
  unfold gain
  decide

theorem not_gain_with (de : DecidableEq K) : ¬ gain de := by
  rw [Subsingleton.elim de baseDec]
  exact not_gain

theorem not_comm : b * d ≠ d * b := by decide

end OMA.RightOrderExample

open OMA.RightOrderExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481946.main) := by
  intro h
  have hb : b ∈ Subgroup.closure (S : Set K) := Subgroup.subset_closure (Finset.mem_coe.mpr b_mem)
  have hd : d ∈ Subgroup.closure (S : Set K) := Subgroup.subset_closure (Finset.mem_coe.mpr d_mem)
  rcases h K right_lt S m size one_mem pos m_mem max_m with hc | hn
  · exact not_comm (hc b hb d hd)
  · exact not_gain_with (@LinearOrder.toDecidableEq K inferInstance) hn
