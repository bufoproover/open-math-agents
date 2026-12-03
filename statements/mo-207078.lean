import Mathlib

/-!
# Does the monodromy of such VHS have to be trivial

Source: https://mathoverflow.net/questions/207078
Credit: @bufoproover

Consider a polarized variation of Hodge structure on a punctured disk.
Suppose its flat connection preserves each step of the Hodge filtration,
rather than merely satisfying Griffiths transversality, and suppose its
monodromy is unipotent. Must its monodromy be trivial? The statement
below gives the affirmative answer.

Use the classical integral convention, with arbitrary finite rank `n`,
integer weight `w`, and decreasing Hodge filtration indexed by all
integers `p`. The lattice is written in a basis indexed by `Fin n`.
The fiberwise filtration is finite, exhaustive and separated, with
`F^p` complementary to the complex conjugate of `F^(w-p+1)`.
The polarization is a flat integral bilinear form `Q`, symmetric in even
weight and alternating in odd weight. The sign convention is that
`i^(p-q) Q(v, conjugate v)` is positive on nonzero vectors of type
`(p,q)`, where `q = w-p`.

Normalize the punctured disk to `0 < |t| < 1` and use its upper half-plane
cover `t = exp(2π i z)`. In a flat trivialization on the cover the
connection is ordinary differentiation. The local system is given by
identifying `(z+1,v)` with `(z,T v)`, so `T` is the monodromy of one
counterclockwise loop. The filtration consists of equivariant
holomorphic subbundles, expressed by local holomorphic frames.
Griffiths transversality sends derivatives of local holomorphic
sections of `F^p` into `F^(p-1)`; the hypothesis instead requires them
to land in `F^p`. Unipotence means that the complexification of `T`
minus the identity is nilpotent, and triviality means `T = 1`.
-/

namespace OMA.S_mo_207078

abbrev Filtration (n : ℕ) :=
  UpperHalfPlane → ℤ → Submodule ℂ (Fin n → ℂ)

noncomputable def deckShift (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(z : ℂ) + 1, by
    simpa only [Complex.add_im, Complex.one_im, add_zero] using z.coe_im_pos⟩

noncomputable def complexMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A.map (fun a : ℤ => (a : ℂ))

def HasHolomorphicFrames {n : ℕ} (F : Filtration n) : Prop :=
  ∀ (z : UpperHalfPlane) (p : ℤ),
    ∃ (r : ℝ) (k : ℕ) (s : Fin k → ℂ → Fin n → ℂ),
      0 < r ∧
      (∀ j, AnalyticOnNhd ℂ (s j) (Metric.ball (z : ℂ) r)) ∧
      (∀ u : UpperHalfPlane, (u : ℂ) ∈ Metric.ball (z : ℂ) r →
        LinearIndependent ℂ (fun j => s j (u : ℂ)) ∧
        Submodule.span ℂ (Set.range (fun j => s j (u : ℂ))) = F u p)

def ConnectionLowersBy {n : ℕ} (F : Filtration n) (k : ℤ) : Prop :=
  ∀ (z : UpperHalfPlane) (p : ℤ) (s : ℂ → Fin n → ℂ),
    AnalyticAt ℂ s (z : ℂ) →
    (∃ r : ℝ, 0 < r ∧
      ∀ u : UpperHalfPlane, (u : ℂ) ∈ Metric.ball (z : ℂ) r → s (u : ℂ) ∈ F u p) →
    deriv s (z : ℂ) ∈ F z (p - k)

def IsPolarizedHodgeFiltration {n : ℕ} (w : ℤ)
    (Q : Matrix (Fin n) (Fin n) ℤ) (G : ℤ → Submodule ℂ (Fin n → ℂ)) : Prop :=
  let B := Matrix.toBilin' (complexMatrix Q)
  let J : (Fin n → ℂ) ≃ₛₗ[starRingEnd ℂ] (Fin n → ℂ) := starLinearEquiv ℂ
  Antitone G ∧
  (∃ a b : ℤ, G a = ⊤ ∧ G b = ⊥) ∧
  (∀ p : ℤ, IsCompl (G p) ((G (w - p + 1)).comap J.toLinearMap)) ∧
  (∀ (p : ℤ) (x y : Fin n → ℂ), x ∈ G p → y ∈ G (w - p + 1) → B x y = 0) ∧
  (∀ (p : ℤ) (x : Fin n → ℂ), x ∈ G p → star x ∈ G (w - p) → x ≠ 0 →
    0 < (Complex.I ^ (p - (w - p)) * B x (star x)).re)

def IsPolarizedVHS {n : ℕ} (w : ℤ) (T : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (Q : Matrix (Fin n) (Fin n) ℤ) (F : Filtration n) : Prop :=
  Q.det ≠ 0 ∧
  Q.transpose = ((-1 : ℤ) ^ w.natAbs) • Q ∧
  T.val.transpose * Q * T.val = Q ∧
  (∀ (z : UpperHalfPlane) (p : ℤ),
    (F (deckShift z) p).map (Matrix.toLin' (complexMatrix T.val)) = F z p) ∧
  (∀ z, IsPolarizedHodgeFiltration w Q (F z)) ∧
  HasHolomorphicFrames F ∧
  ConnectionLowersBy F 1

theorem main :
    ∀ (n : ℕ) (w : ℤ) (T : Matrix.GeneralLinearGroup (Fin n) ℤ)
      (Q : Matrix (Fin n) (Fin n) ℤ) (F : Filtration n),
      IsPolarizedVHS w T Q F →
      ConnectionLowersBy F 0 →
      IsNilpotent (complexMatrix T.val - 1) →
      T = 1 := by
  sorry

end OMA.S_mo_207078
