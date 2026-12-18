import Mathlib

/-! Energy truncation by positive integral moments of short Dirichlet polynomials. -/

noncomputable section
namespace Shift20.Energy
open Finset

variable {m : ℕ}

/-- The model for the short polynomial, split at a single prime scale. -/
def model (m : ℕ) (l h r : ℂ) : ℂ := l^m * h^m * r

/-- The two extra integral moments correspond to adjoining one more copy of either factor. -/
def debit (m j : ℕ) (u : ℝ) (e l h r : ℂ) : ℝ :=
  let d := model m l h r
  ‖e - d‖^2 + ‖d * r‖^2 / u^(5*m) + ‖d * l‖^2 / u^(2*(j+1))

/-- A continuous minorant, with no sharp truncation boundaries. -/
def retain (m : ℕ) (u : ℝ) (e r : ℂ) (l h : ℕ → ℂ) : ℝ :=
  max 0 (‖e‖^2 / 2 - ∑ j ∈ range m, debit m j u e (l j) (h j) r)

variable {u : ℝ} {e r : ℂ} {l h : ℕ → ℂ}

theorem debit_nonneg (m j : ℕ) (hu : 0 ≤ u) (e l h r : ℂ) :
    0 ≤ debit m j u e l h r := by
  unfold debit
  dsimp only
  positivity

theorem retain_nonneg (m : ℕ) (u : ℝ) (e r : ℂ) (l h : ℕ → ℂ) :
    0 ≤ retain m u e r l h := le_max_left _ _

theorem retain_cont {X : Type*} [TopologicalSpace X] (m : ℕ) (u : ℝ)
    {e r : X → ℂ} {l h : ℕ → X → ℂ}
    (he : Continuous e) (hr : Continuous r) (hl : ∀ j, Continuous (l j))
    (hh : ∀ j, Continuous (h j)) :
    Continuous (fun x => retain m u (e x) (r x) (fun j => l j x) (fun j => h j x)) := by
  unfold retain debit model
  fun_prop

theorem retain_energy (m : ℕ) (u : ℝ) (e r : ℂ) (l h : ℕ → ℂ) :
    ‖e‖^2 ≤ 2 * retain m u e r l h +
      2 * ∑ j ∈ range m, debit m j u e (l j) (h j) r := by
  unfold retain
  linarith only [le_max_right (0:ℝ)
    (‖e‖^2 / 2 - ∑ j ∈ range m, debit m j u e (l j) (h j) r)]

theorem retain_full (m : ℕ) (u : ℝ) (f e ω r : ℂ) (l h : ℕ → ℂ)
    (hω : ‖ω‖ = 1) :
    ‖f‖^2 ≤ 16 * retain m u e r l h +
      (2 * ‖f - (e + ω * star e)‖^2 +
       16 * ∑ j ∈ range m, debit m j u e (l j) (h j) r) := by
  have h₁ := norm_add_le e (ω * star e)
  rw [norm_mul, norm_star, hω, one_mul] at h₁
  have h₂ : ‖f‖ ≤ ‖f - (e + ω * star e)‖ + 2 * ‖e‖ := by
    linarith only [norm_le_norm_sub_add f (e + ω * star e), h₁]
  have h₃ := pow_le_pow_left₀ (norm_nonneg f) h₂ 2
  linarith only [h₃, sq_nonneg (‖f - (e + ω * star e)‖ - 2 * ‖e‖),
    retain_energy m u e r l h]

private theorem one_scale {j : ℕ} (hj : j < m) (hu : 0 < u)
    (hp : 0 < retain m u e r l h) :
    retain m u e r l h ≤ ‖model m (l j) (h j) r‖^2 ∧
    ‖r‖^2 ≤ u^(5*m) ∧ ‖l j‖^2 ≤ u^(2*(j+1)) := by
  let d := model m (l j) (h j) r
  have h₁ : ‖e‖^2 / 2 ≤ ‖e - d‖^2 + ‖d‖^2 := by
    have h₂ := pow_le_pow_left₀ (norm_nonneg e) (norm_le_norm_sub_add e d) 2
    linarith only [h₂, sq_nonneg (‖e - d‖ - ‖d‖)]
  have h₂ : debit m j u e (l j) (h j) r ≤
      ∑ i ∈ range m, debit m i u e (l i) (h i) r :=
    single_le_sum (f := fun i => debit m i u e (l i) (h i) r)
      (fun i _ => debit_nonneg m i hu.le _ _ _ _) (mem_range.mpr hj)
  have h₃ : retain m u e r l h ≤ ‖d‖^2 -
      ‖d * r‖^2 / u^(5*m) - ‖d * l j‖^2 / u^(2*(j+1)) := by
    unfold retain at hp ⊢
    rw [max_eq_right (by exact (lt_max_iff.mp hp).resolve_left (lt_irrefl _ ) |>.le)]
    change ‖e - d‖^2 + ‖d * r‖^2 / u^(5*m) + ‖d * l j‖^2 / u^(2*(j+1)) ≤ _ at h₂
    linarith only [h₁, h₂]
  have hx : 0 ≤ ‖d * r‖^2 / u^(5*m) := by positivity
  have hy : 0 ≤ ‖d * l j‖^2 / u^(2*(j+1)) := by positivity
  have hd : retain m u e r l h ≤ ‖d‖^2 := by linarith only [h₃,hx,hy]
  have hc : ∀ (z : ℂ) (a : ℝ), 0 < a → ‖d * z‖^2 / a ≤ ‖d‖^2 → ‖z‖^2 ≤ a := by
    intro z a ha hz
    apply le_of_mul_le_mul_left _ (hp.trans_le hd)
    rw [← mul_pow, ← norm_mul]
    exact (div_le_iff₀ ha).mp hz
  exact ⟨hd, hc r _ (by positivity) (by linarith only [hp, h₃, hy]),
    hc (l j) _ (by positivity) (by linarith only [hp, h₃, hx])⟩

/-- Only the high primes have to be paired across a shift. The low prime power at the
second point and both copies of the long residual factor have already been charged. -/
theorem pair {j : ℕ} (hj : j < m) (hu : 0 < u)
    (e r : ℂ) (l h : ℕ → ℂ) (e' r' : ℂ) (l' h' : ℕ → ℂ) :
    retain m u e r l h * retain m u e' r' l' h' ≤
    u^(2*j*m+12*m) * ‖(l j)^m * (h j)^m * (h' j)^m‖^2 := by
  rcases (retain_nonneg m u e r l h).eq_or_lt with h₁|h₁
  · rw [← h₁, zero_mul]
    positivity
  rcases (retain_nonneg m u e' r' l' h').eq_or_lt with h₂|h₂
  · rw [← h₂, mul_zero]
    positivity
  obtain ⟨hp,hr,-⟩ := one_scale hj hu h₁
  obtain ⟨hp',hr',hl'⟩ := one_scale hj hu h₂
  refine (mul_le_mul hp hp' h₂.le (sq_nonneg _)).trans ?_
  simp only [model, norm_mul, norm_pow, mul_pow]
  have hlm : (‖l' j‖^m)^2 ≤ (u^(2*(j+1)))^m := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hl' m
  calc
    _ ≤ ((‖l j‖^m)^2 * (‖h j‖^m)^2 * u^(5*m)) *
        ((u^(2*(j+1)))^m * (‖h' j‖^m)^2 * u^(5*m)) := by gcongr
    _ = _ := by
      rw [show 2*j*m + 12*m = 5*m + (2*(j+1))*m + 5*m by ring,
        pow_add, pow_add, pow_mul u (2*(j+1))]
      ring

end Shift20.Energy
