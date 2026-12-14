import Mathlib
import Conjectures.Goldbach.Ms04AdjacentValuationCharfunGaussianEnvelope.Decay

theorem Conjectures.Goldbach.Ms04AdjacentValuationCharfunGaussianEnvelope : (letI := Classical.propDecidable;
let phi_om : ℕ → ℝ → ℝ → ℂ := fun P s t =>
  (((1 - 2 / (P : ℝ) : ℝ) : ℂ)) +
    (((1 / (P : ℝ) : ℝ) : ℂ)) *
      (Complex.exp ((s : ℂ) * Complex.I) + Complex.exp ((t : ℂ) * Complex.I))
let phi_Om : ℕ → ℝ → ℝ → ℂ := fun P s t =>
  (((1 - 2 / (P : ℝ) : ℝ) : ℂ)) +
    ((((1 - 1 / (P : ℝ)) : ℝ) : ℂ)) *
      (Complex.exp ((s : ℂ) * Complex.I) / ((P : ℂ) - Complex.exp ((s : ℂ) * Complex.I)) +
       Complex.exp ((t : ℂ) * Complex.I) / ((P : ℂ) - Complex.exp ((t : ℂ) * Complex.I)))
(∀ P : ℕ, 2 ≤ P → phi_om P 0 0 = 1 ∧ phi_Om P 0 0 = 1) ∧
(∀ (P : ℕ) (s t : ℝ), 2 ≤ P →
  ‖phi_Om P s t - phi_om P s t‖ ≤ 4 / ((P : ℝ) * ((P : ℝ) - 1))) ∧
(∃ c0 : ℝ, 0 < c0 ∧
  ∀ (P : ℕ) (s t : ℝ),
    5 ≤ P → |s| ≤ Real.pi → |t| ≤ Real.pi →
    ‖phi_om P s t‖ ≤ Real.exp (- c0 * (s ^ 2 + t ^ 2) / (P : ℝ)) ∧
    ‖phi_Om P s t‖ ≤ Real.exp (- c0 * (s ^ 2 + t ^ 2) / (P : ℝ)))) := by
  intro f g
  have F (P : ℕ) (s t : ℝ) : f P s t = Sesame7.Envelope.mix P
      (Sesame7.Envelope.phase s) (Sesame7.Envelope.phase t) := rfl
  have G (P : ℕ) (s t : ℝ) (hP : (2:ℝ) ≤ P) : g P s t = Sesame7.Envelope.mix P
      (Sesame7.Envelope.adj P (Sesame7.Envelope.phase s))
      (Sesame7.Envelope.adj P (Sesame7.Envelope.phase t)) := by
    simpa only [f,g,Sesame7.Envelope.phase,Complex.ofReal_natCast] using
      Sesame7.Envelope.alt hP (Sesame7.Envelope.phase s) (Sesame7.Envelope.phase t)
  refine ⟨?_,?_,Sesame7.Envelope.D/4,div_pos Sesame7.Envelope.Dpos (by norm_num),?_⟩
  · intro P hP
    have pp : (2:ℝ) ≤ P := by exact_mod_cast hP
    have ne : (P:ℂ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    have one : Sesame7.Envelope.phase 0 = 1 := by simp [Sesame7.Envelope.phase]
    have den : ((P:ℝ):ℂ)-1 ≠ 0 := (Sesame7.Envelope.den pp (norm_one (α:=ℂ))).2
    have h : Sesame7.Envelope.adj P 1 = 1 := by
      rw [Sesame7.Envelope.adj,mul_one,div_self den]
    rw [F,G _ _ _ pp,one,h,and_self,Sesame7.Envelope.mix]
    push_cast
    field_simp
    <;> ring
  · intro P s t hP
    have pp : (2:ℝ) ≤ P := by exact_mod_cast hP
    rw [F,G _ _ _ pp]
    exact Sesame7.Envelope.close pp s t
  · intro P s t hP hs ht
    have pp : (5:ℝ) ≤ P := by exact_mod_cast hP
    have p2 : (2:ℝ) ≤ P := by linarith
    have u := Sesame7.Envelope.unit
    have U := Sesame7.Envelope.contract p2 (u s)
    have V := Sesame7.Envelope.contract p2 (u t)
    rw [F,G _ _ _ p2]
    exact ⟨Sesame7.Envelope.envelope pp hs ht (u s).le (u t).le
        (by linarith [norm_nonneg (Sesame7.Envelope.phase s-1)])
        (by linarith [norm_nonneg (Sesame7.Envelope.phase t-1)]),
      Sesame7.Envelope.envelope pp hs ht U.1 V.1 U.2.2 V.2.2⟩
