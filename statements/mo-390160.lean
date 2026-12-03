import Mathlib

/-!
# A question on the Robba ring

Source: https://mathoverflow.net/questions/390160
Credit: @bufoproover

Let p be a prime and k a perfect field of characteristic p. Put K₀ = W(k)[1/p],
where W(k) is the ring of p-typical Witt vectors, and give K₀ the absolute
value normalized by |p| = p⁻¹. As in the linked question
(https://math.stackexchange.com/questions/4090045/some-questions-about-the-robba-ring),
the Robba ring ℛ is the union of ℛᵣ over real r > 0. Here ℛᵣ consists of
two-sided Laurent series ∑ᵢ aᵢuⁱ indexed by i ∈ ℤ, with aᵢ ∈ K₀, such that
|aᵢ|ρⁱ tends to zero as i tends to either +∞ or −∞ for every real radius
ρ ∈ [p⁻ʳ, 1).

Let E(u) be the Eisenstein polynomial of a uniformizer: it is monic of
positive degree over W(k) and Eisenstein at (p). Let φ act on coefficients
by Witt-vector Frobenius extended to K₀, and on the variable by φ(u) = uᵖ.
Set c = pE(u)/E(0) and λ = ∏_{j≥0} φʲ(E(u)/E(0)). The product starts at
j = 0 and is taken in the Gauss norms on the annuli above. Its coefficient
of uⁿ, for n ≥ 0, is already given by the factors j = 0 through n, since
the later factors are 1 modulo uⁿ⁺¹. Its negative coefficients are zero.

Is (cφ − 1) ⊕ N∇ : ℛ ⊕ ℛ → ℛ surjective, where N∇ = −λu d/du?
The expected answer is yes: for every f ∈ ℛ there are x, y ∈ ℛ with
cφ(x) − x − λu dy/du = f. Equality means equality at every integer
exponent. The operator u d/du multiplies the coefficient at exponent i by i,
and the convolution with λ is summed in the p-adic topology on K₀.
-/

namespace OMA.S_mo_390160

open Filter
open scoped BigOperators Topology

abbrev Coeff (p : ℕ) (k : Type*) [Fact (Nat.Prime p)] [Field k] :=
  FractionRing (WittVector p k)

variable (p : ℕ) [Fact (Nat.Prime p)] (k : Type*) [Field k]
  [CharP k p] [PerfectRing k p]

noncomputable def coeffValuation : Valuation (Coeff p k) (WithZero (Multiplicative ℤ)) :=
  IsDedekindDomain.HeightOneSpectrum.valuation (Coeff p k)
    (IsDiscreteValuationRing.maximalIdeal (WittVector p k))

noncomputable def coeffAbs (a : Coeff p k) : ℝ := by
  classical
  let v := coeffValuation p k a
  exact if v = 0 then 0 else (p : ℝ) ^ (WithZero.log v)

def Robba :=
  {a : ℤ → Coeff p k //
    ∃ r : ℝ, 0 < r ∧
      ∀ ρ : ℝ, ρ ∈ Set.Ico (Real.rpow (p : ℝ) (-r)) 1 →
        Tendsto (fun i : ℤ => coeffAbs p k (a i) * ρ ^ i) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun i : ℤ => coeffAbs p k (a i) * ρ ^ i) atBot (𝓝 (0 : ℝ))}

noncomputable def normalizedE (E : Polynomial (WittVector p k)) :
    Polynomial (Coeff p k) :=
  let P := E.map (algebraMap (WittVector p k) (Coeff p k))
  Polynomial.C ((P.coeff 0)⁻¹) * P

noncomputable def lambdaCoeff (Q : Polynomial (Coeff p k)) (n : ℕ) : Coeff p k :=
  let φ := fun P : Polynomial (Coeff p k) =>
    (P.map (WittVector.FractionRing.frobeniusRingHom p k)).comp (Polynomial.X ^ p)
  (∏ j ∈ Finset.range (n + 1), Nat.iterate φ j Q).coeff n

noncomputable def phiCoeff (a : ℤ → Coeff p k) (i : ℤ) : Coeff p k := by
  classical
  exact if (p : ℤ) ∣ i then
    WittVector.FractionRing.frobeniusRingHom p k (a (i / (p : ℤ)))
  else 0

noncomputable def cPhiSubCoeff (Q : Polynomial (Coeff p k)) (a : ℤ → Coeff p k)
    (i : ℤ) : Coeff p k :=
  (p : Coeff p k) *
    (∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * phiCoeff p k a (i - (j : ℤ))) -
    a i

theorem main :
    ∀ E : Polynomial (WittVector p k),
      E.Monic →
      0 < E.natDegree →
      E.IsEisensteinAt (Ideal.span ({(p : WittVector p k)} : Set (WittVector p k))) →
      ∀ f : Robba p k, ∃ x y : Robba p k, ∀ i : ℤ,
        let Q := normalizedE p k E
        let v := coeffValuation p k
        HasSum
          (fun j : ℕ =>
            let m : ℤ := i - (j : ℤ)
            WithVal.toVal v (-(lambdaCoeff p k Q j * (m : Coeff p k) * y.val m)))
          (WithVal.toVal v (f.val i - cPhiSubCoeff p k Q x.val i)) := by
  sorry

end OMA.S_mo_390160
