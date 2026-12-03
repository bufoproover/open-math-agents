import Mathlib

/-!
# Can every not-too-big differential field be thought of as actually consisting of functions?

Source: https://mathoverflow.net/questions/441268
Credit: @bufoproover

Let K be a field of arbitrary characteristic with a derivation D. Its constant
subfield C(K) consists of the elements killed by D. Two partial functions
agree in the sense of ∼ if their values coincide wherever both are defined.

The differential field is fully concrete if each a in K can be assigned a
partial function πₐ from C(K) to C(K) such that:

* For every c in C(K), π꜀ is the everywhere-defined constant function with value c.
* For distinct a and b, πₐ and πᵦ disagree at some input where both are defined.
* For every a and b, there is exactly one c with π꜀ ∼ πₐ ∘ πᵦ. Denote it by
  a ∘ b. The partial composition applies πᵦ first and is defined only when
  both applications are defined.
* For every a and b and each of addition and multiplication, the function
  assigned to the result agrees up to ∼ with the corresponding pointwise
  operation on πₐ and πᵦ, defined on their common domain.
* For every a and b, D(a ∘ b) = (D(a) ∘ b) * D(b).

The differential field is concrete if it embeds into a fully concrete
differential field by a field homomorphism commuting with the derivations
and mapping C(K) onto the constants of the extension. The extension can
be taken in the same universe as K because its representation injects it
into the partial functions on its constants, which are identified with C(K).

Must every differential field of the same cardinality as its constant
subfield be concrete? The theorem states the affirmative answer.
-/

namespace OMA.S_mo_441268

def constantSubfield {K : Type*} [Field K] (D : Derivation ℤ K K) : Subfield K where
  carrier := {a | D a = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero'
  add_mem' := by
    intro a b ha hb
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a + b) = 0
    simp only [map_add, ha, hb, add_zero]
  mul_mem' := by
    intro a b ha hb
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a * b) = 0
    have h : D (a * b) = a • D b + b • D a := D.leibniz' a b
    simpa only [ha, hb, smul_zero, add_zero] using h
  neg_mem' := by
    intro a ha
    change D a = 0 at ha
    change D (-a) = 0
    simp only [map_neg, ha, neg_zero]
  inv_mem' := by
    classical
    intro a ha
    change D a = 0 at ha
    change D (a⁻¹) = 0
    by_cases h : a = 0
    · subst a
      simp only [inv_zero, map_zero]
    · have h₁ : D 1 = 0 := D.map_one_eq_zero'
      have h₂ : D (a * a⁻¹) = a • D (a⁻¹) + a⁻¹ • D a :=
        D.leibniz' a (a⁻¹)
      have hmul : a * D (a⁻¹) = 0 := by
        simpa only [mul_inv_cancel₀ h, h₁, smul_eq_mul, ha, mul_zero, add_zero]
          using h₂.symm
      exact (mul_eq_zero.mp hmul).resolve_left h

def Agrees {A B : Type*} (f g : PFun A B) : Prop :=
  ∀ (x : A) (y z : B), y ∈ f x → z ∈ g x → y = z

def pointwise₂ {A B : Type*} (op : B → B → B) (f g : PFun A B) : PFun A B :=
  fun x => (f x).bind (fun y => (g x).bind (fun z => Part.some (op y z)))

def FullyConcrete {K : Type*} [Field K] (D : Derivation ℤ K K) : Prop :=
  let C := constantSubfield D
  ∃ (π : K → PFun C C) (comp : K → K → K),
    (∀ c : C, π (c : K) = PFun.lift (fun _ : C => c)) ∧
    (∀ a b : K, a ≠ b → ¬ Agrees (π a) (π b)) ∧
    (∀ a b c : K, Agrees (π c) (PFun.comp (π a) (π b)) ↔ c = comp a b) ∧
    (∀ a b : K, Agrees (π (a + b)) (pointwise₂ (· + ·) (π a) (π b))) ∧
    (∀ a b : K, Agrees (π (a * b)) (pointwise₂ (· * ·) (π a) (π b))) ∧
    (∀ a b : K, D (comp a b) = comp (D a) b * D b)

def Concrete.{u} {K : Type u} [Field K] (D : Derivation ℤ K K) : Prop :=
  ∃ (L : Type u) (hL : Field L),
    letI : Field L := hL
    ∃ (E : Derivation ℤ L L) (i : K →+* L),
      (∀ a : K, E (i a) = i (D a)) ∧
      (constantSubfield D).map i = constantSubfield E ∧
      FullyConcrete E

theorem main : ∀ (K : Type*) [Field K] (D : Derivation ℤ K K),
    Cardinal.mk K = Cardinal.mk (↥(constantSubfield D)) → Concrete D := by
  sorry

end OMA.S_mo_441268
