import Mathlib
import Conjectures.Goldbach.Ogp02GowersLong.Induction

theorem Conjectures.Goldbach.Ogp02GowersLong : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let m := fun (X T : ℝ) (f : ℕ → ℂ) => sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime, (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}
    let U := fun (s X : ℕ) (f : ℕ → ℂ) =>
      let I := Finset.Icc (1 : ℤ) (X : ℤ)
      let J := Finset.Icc (-(X : ℤ)) (X : ℤ)
      let V := (Finset.univ : Finset (Fin s)).powerset
      let F := fun (x : ℤ × (Fin s → ℤ)) (S : Finset (Fin s)) => x.1 + ∑ i ∈ S, x.2 i
      let Q := (I ×ˢ (Fintype.piFinset (fun _ : Fin s => J))).filter (fun x => ∀ S ∈ V, F x S ∈ I)
      (‖∑ x ∈ Q, ∏ S ∈ V, (if Even S.card then f (F x S).toNat else star (f (F x S).toNat))‖ / Q.card) ^ (1/(2:ℝ)^s : ℝ)
    ∀ s : ℕ, 2 ≤ s → ∃ E C c : ℝ, 1 ≤ E ∧ (s = 2 → E = 1) ∧ 0 < C ∧ 0 < c ∧
    ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 → U s X f ≤ C * Real.exp (-c * (m X ((X : ℝ)^2) f)^(1/E))) := by
  intro _ _ _ s hs
  obtain ⟨C, c, hC, hc, h⟩ := OGPLongProof.High.all_orders s hs
  exact ⟨1, C, c, le_rfl, fun _ => rfl, hC, hc, h⟩
