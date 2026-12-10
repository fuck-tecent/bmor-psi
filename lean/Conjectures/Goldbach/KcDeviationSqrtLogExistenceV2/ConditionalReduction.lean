import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.PairCount

namespace KcSqrtLogReduction

def Shift (M d r : ℕ) (plus : Bool) : ℕ :=
  if plus then M+2*r^d else M-2*r^d

noncomputable def Weight (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime),
    Real.log (p : ℝ)*Real.log ((n-p : ℕ) : ℝ)*f (p : ℝ)*f ((n-p : ℕ) : ℝ)

def MeanLower (d M : ℕ) (c W : ℝ) (plus : Bool) : Prop :=
  ∃ (R : Finset ℕ) (f : ℝ → ℝ), R.Nonempty ∧
    (∀ r ∈ R, r.Prime ∧ 2*r^d ≤ M ∧ (r^d : ℝ) ≤ W) ∧
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    (∀ x, W < |x-(M : ℝ)/2| → f x = 0) ∧
    c*W*(R.card : ℝ) ≤ ∑ r ∈ R, Weight (Shift M d r plus) f

theorem pair_count_of_mean (d M : ℕ) (c W : ℝ) (hM : 4 ≤ M)
    (h : ∀ plus : Bool, MeanLower d M c W plus) : (by
  classical
  exact
    let count := fun (M n : ℕ) (W : ℝ) =>
      ((Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime ∧
        |(p : ℝ) - (M : ℝ)/2| ≤ W ∧ |((n-p : ℕ) : ℝ) - (M : ℝ)/2| ≤ W)).card
    let ℓ := Real.log (3*(M : ℝ))
    ∀ plus : Bool, ∃ r : ℕ, r.Prime ∧ 2*r^d ≤ M ∧ (r^d : ℝ) ≤ W ∧
      let n := if plus then M+2*r^d else M-2*r^d
      c*W/ℓ^2 ≤ (count M n W : ℝ)) := by
  classical
  intro count ℓ plus
  obtain ⟨R, f, hR, hmem, hf, hsupp, hsum⟩ := h plus
  have hc : (∑ _r ∈ R, c*W) ≤ ∑ r ∈ R, Weight (Shift M d r plus) f := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm (R.card : ℝ)] using hsum
  obtain ⟨r, hr, hweight⟩ := Finset.exists_le_of_sum_le hR hc
  obtain ⟨hp, hrM, hrW⟩ := hmem r hr
  have hn : Shift M d r plus ≤ 3*M := by
    cases plus <;> simp only [Shift, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hMreal : (4:ℝ) ≤ M := by exact_mod_cast hM
  have hlog : 0 < ℓ := Real.log_pos (by linarith)
  refine ⟨r, hp, hrM, hrW, ?_⟩
  exact (div_le_iff₀ (sq_pos_of_pos hlog)).mpr
    (hweight.trans (window_weight_to_count M
      (Shift M d r plus) W f hM hn hf hsupp))

def GRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
    DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def MeanEstimate : Prop :=
  GRH → ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
    ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∀ M ≥ M₀, Even M →
      let ℓ := Real.log (3*(M : ℝ))
      let W := C*Real.sqrt (M : ℝ)*ℓ
      ∀ plus : Bool, MeanLower d M c W plus

theorem conditional_reduction (estimate : MeanEstimate) : (by
  classical
  exact
    let count := fun (M n : ℕ) (W : ℝ) =>
      ((Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime ∧
        |(p : ℝ) - (M : ℝ)/2| ≤ W ∧ |((n-p : ℕ) : ℝ) - (M : ℝ)/2| ≤ W)).card
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∀ M ≥ M₀, Even M →
        let ℓ := Real.log (3*(M : ℝ))
        let W := C*Real.sqrt (M : ℝ)*ℓ
        ∀ plus : Bool, ∃ r : ℕ, r.Prime ∧ 2*r^d ≤ M ∧ (r^d : ℝ) ≤ W ∧
          let n := if plus then M+2*r^d else M-2*r^d
          c*W/ℓ^2 ≤ (count M n W : ℝ)) := by
  classical
  intro count hGRH d hd
  obtain ⟨c, C, hc, hC, M₀, hM₀, hm⟩ := estimate hGRH d hd
  refine ⟨c, C, hc, hC, M₀, hM₀, ?_⟩
  intro M hM heven ℓ W
  exact pair_count_of_mean d M c W (hM₀.trans hM) (hm M hM heven)

end KcSqrtLogReduction
