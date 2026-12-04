import Mathlib

/-!
# Densest safe disk packing

Source: https://mathoverflow.net/questions/355954
Credit: @bufoproover

Given a real threshold R > 0 and a positive integer k, how many unit disks
can be packed in a square of side length a = n * R if the kth nearest other
disk to each disk must be at distance at least R? The source does not
specify integrality for n, so n ranges over positive reals.

The disks have radius one and lie entirely in the closed square
[0, a] × [0, a]. Their interiors are disjoint; tangency to another disk
or to the square is allowed. Distance means Euclidean center-to-center
distance. Neighbors are counted starting at one, excluding the disk
itself and counting tied distances separately. Equivalently, at most
k − 1 other centers may be strictly closer than R. A disk with fewer
than k other disks satisfies the condition. The empty packing is allowed.

The answer below is a finite formula using univariate real roots. For each
candidate cardinality up to (⌈a⌉ + 1)² it samples the signs of the coordinate
bounds and the two squared-distance cutoffs by cylindrical algebraic
projection and lifting. It takes the largest cardinality for which a sample
gives a safe packing. The theorem asks that this value be attained and that
no safe packing contain more disks.
-/

namespace OMA.S_mo_355954

noncomputable def SafePacking (a R : ℝ) (k : ℕ)
    (s : Finset (EuclideanSpace ℝ (Fin 2))) : Prop := by
  classical
  exact
    (∀ p ∈ s, ∀ i : Fin 2, p.ofLp i ∈ Set.Icc 1 (a - 1)) ∧
    (∀ p ∈ s, ∀ q ∈ s, p ≠ q → 2 ≤ dist p q) ∧
    (∀ p ∈ s, (s.filter (fun q => q ≠ p ∧ dist p q < R)).card ≤ k - 1)

noncomputable def rankCoefficients {d : ℕ}
    (p : Polynomial (MvPolynomial (Fin d) ℝ)) (e : ℕ) :
    Finset (MvPolynomial (Fin d) ℝ) := by
  classical
  let A := Polynomial.sylvester p p.derivative e (e - 1)
  let c := Matrix.charpoly (A.transpose * A)
  exact c.support.image (fun i => c.coeff i)

noncomputable def projectPolynomials {d : ℕ}
    (ps : Finset (MvPolynomial (Fin (d + 1)) ℝ)) :
    Finset (MvPolynomial (Fin d) ℝ) := by
  classical
  let qs := ps.image (fun p => (MvPolynomial.finSuccEquiv ℝ d) p)
  exact
    (qs.biUnion fun q => q.support.image (fun i => q.coeff i)) ∪
    (qs.powerset.biUnion fun s =>
      let p := s.prod id
      (Finset.Icc 1 p.natDegree).biUnion (rankCoefficients p))

noncomputable def signSamples :
    (d : ℕ) → Finset (MvPolynomial (Fin d) ℝ) → Finset (Fin d → ℝ)
  | 0, _ => {fun _ => 0}
  | d + 1, ps => by
      classical
      exact (signSamples d (projectPolynomials ps)).biUnion fun x =>
        let roots := ps.biUnion fun p =>
          (Polynomial.map (MvPolynomial.eval x)
            ((MvPolynomial.finSuccEquiv ℝ d) p)).roots.toFinset
        let lifts := insert 0
          (roots ∪ (roots.image fun r => r - 1) ∪
            (roots.image fun r => r + 1) ∪
            ((roots.product roots).image fun rs => (rs.1 + rs.2) / 2))
        lifts.image (fun y => (Fin.cons y x : Fin (d + 1) → ℝ))

noncomputable def squaredDistancePolynomial {m : ℕ} (i j : Fin m) :
    MvPolynomial (Fin (m + m)) ℝ :=
  (MvPolynomial.X (Fin.castAdd m i) - MvPolynomial.X (Fin.castAdd m j)) ^ 2 +
    (MvPolynomial.X (Fin.natAdd m i) - MvPolynomial.X (Fin.natAdd m j)) ^ 2

noncomputable def packingPolynomials (a R : ℝ) (m : ℕ) :
    Finset (MvPolynomial (Fin (m + m)) ℝ) := by
  classical
  let coords : Finset (Fin (m + m)) := Finset.univ
  let pairs : Finset (Fin m × Fin m) := Finset.univ
  exact
    (coords.image fun i => MvPolynomial.X i - 1) ∪
    (coords.image fun i => MvPolynomial.C (a - 1) - MvPolynomial.X i) ∪
    (pairs.image fun ij => squaredDistancePolynomial ij.1 ij.2 - 4) ∪
    (pairs.image fun ij =>
      squaredDistancePolynomial ij.1 ij.2 - MvPolynomial.C (R ^ 2))

noncomputable def sampledCenters (m : ℕ) (x : Fin (m + m) → ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (Finset.univ : Finset (Fin m)).image fun i =>
    WithLp.toLp 2 ![x (Fin.castAdd m i), x (Fin.natAdd m i)]

noncomputable def packingNumber (a R : ℝ) (k : ℕ) : ℕ := by
  classical
  let bound := (Nat.ceil a + 1) ^ 2
  let feasible := (Finset.range (bound + 1)).filter fun m =>
    ((signSamples (m + m) (packingPolynomials a R m)).filter fun x =>
      let s := sampledCenters m x
      s.card = m ∧ SafePacking a R k s).Nonempty
  exact feasible.sup id

theorem main :
    ∀ (R n : ℝ) (k : ℕ), 0 < R → 0 < n → 0 < k →
      let a := n * R
      IsGreatest
        {m : ℕ | ∃ s, SafePacking a R k s ∧ s.card = m}
        (packingNumber a R k) := by
  sorry

end OMA.S_mo_355954
