import OMAStatements.S_mo_470520
import Mathlib

abbrev CDFSquare := Bool × Bool

def squareCDF (p : CDFSquare) : ℝ := if p = ⊥ then 0 else 1

lemma squareCDF_mono : Monotone squareCDF := by
  intro a b hab
  by_cases hb : b = ⊥
  · have ha : a = ⊥ := le_bot_iff.mp (hb ▸ hab)
    simp [squareCDF, ha, hb]
  · by_cases ha : a = ⊥ <;> simp [squareCDF, ha, hb]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470520.main) := by
  intro h
  obtain ⟨μ, hn, ht, hf⟩ := h CDFSquare squareCDF squareCDF_mono
    (fun p => by by_cases hp : p = ⊥ <;> simp [squareCDF, hp])
    (fun p => by by_cases hp : p = ⊥ <;> simp [squareCDF, hp])
    (by norm_num [squareCDF, show (⊤ : CDFSquare) ≠ ⊥ by decide])
  have e0 : Finset.univ.filter (fun q : CDFSquare => q ≤ (false, false)) = {(false, false)} := by decide
  have e1 : Finset.univ.filter (fun q : CDFSquare => q ≤ (true, false)) = {(false, false), (true, false)} := by decide
  have e2 : Finset.univ.filter (fun q : CDFSquare => q ≤ (false, true)) = {(false, false), (false, true)} := by decide
  have eu : (Finset.univ : Finset CDFSquare) = {(false, false), (true, false), (false, true), (true, true)} := by decide
  have h0 := hf (false, false)
  have h1 := hf (true, false)
  have h2 := hf (false, true)
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [eu] at ht
  simp [squareCDF, show (⊥ : CDFSquare) = (false, false) by rfl] at h0 h1 h2
  simp at ht
  linarith [hn (true, true)]
