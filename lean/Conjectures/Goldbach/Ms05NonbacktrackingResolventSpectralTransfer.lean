import Mathlib
import Conjectures.Goldbach.Ms05NonbacktrackingResolventSpectralTransfer.Bound

theorem Conjectures.Goldbach.Ms05NonbacktrackingResolventSpectralTransfer : (letI := Classical.propDecidable;
∀ (D N : ℕ) (A : Fin D → Matrix (Fin N) (Fin N) ℂ)
  (E : Matrix (Fin N) (Fin N) ℂ) (m : ℝ),
  1 ≤ D → 1 ≤ N → 0 < m →
  (∀ d : Fin D, (A d).IsHermitian) →
  E.IsHermitian → E * E = E →
  let norm2 : (Fin N → ℂ) → ℝ := fun x =>
    (Finset.univ : Finset (Fin N)).sum (fun i => ‖x i‖ ^ 2)
  let cH : Matrix (Fin D × Fin N) (Fin D × Fin N) ℂ := fun a b =>
    if a.1 ≠ b.1 then A b.1 a.2 b.2 else 0
  (∀ (d : Fin D) (x : Fin N → ℂ), norm2 ((A d).mulVec x) ≤ (m ^ 2) * norm2 x) →
  (∀ x : Fin N → ℂ, E.mulVec x = x →
    (Finset.univ : Finset (Fin D)).sum (fun d => norm2 ((A d).mulVec x)) ≤ (m ^ 2) * norm2 x) →
  (∀ (u : ℝ) (z : (Fin D × Fin N) → ℂ),
    |u| ≤ 1 / (2 * m) → ((u : ℂ) • (cH.mulVec z)) = z → z = 0) →
  ∀ v : Fin N → ℂ,
    let w : Fin N → ℂ := E.mulVec v
    let S_mat : Matrix (Fin N) (Fin N) ℂ := (Finset.univ : Finset (Fin D)).sum A
    |(Finset.univ : Finset (Fin N)).sum (fun i => (star (w i) * (S_mat.mulVec w) i).re)| ≤
      3 * m * norm2 v) := by
  classical
  intro D N A E m _ _ hm hh he hee n B ha hs hb v w S
  have ha' : ∀ d x, Sesame7.Bass.q ((A d).mulVec x) ≤ m^2 * Sesame7.Bass.q x := by
    simp only [Sesame7.Bass.q_eq]
    exact ha
  have hs' : ∀ x, E.mulVec x = x →
      ∑ i, Sesame7.Bass.q ((A i).mulVec x) ≤ m^2 * Sesame7.Bass.q x := by
    simp only [Sesame7.Bass.q_eq]
    exact hs
  have eq : B = Sesame7.Bass.NB A := by
    funext a b
    unfold B Sesame7.Bass.NB
    congr 1
  rw [eq] at hb
  have h := Sesame7.Bass.transfer hm hh he hee ha' hs' hb v
  change |Sesame7.Bass.ip w (S.mulVec w)| ≤ 3*m*Sesame7.Bass.q v at h
  rw [Sesame7.Bass.q_eq, Sesame7.Bass.ip, dotProduct, Complex.re_sum] at h
  exact h
