import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimeSpectrumSelector.Angle

namespace DyadicSelector
open Complex
noncomputable section

def freq (N : ℕ) (p : ℕ × ℕ) : ℝ := ((p.1:ℝ)+(p.2:ℝ))/(N:ℝ)-1
def scalar (a b : ℕ → ℂ) (p : ℕ × ℕ) := a p.1 * star (b p.2)
def kernel {q : ℕ} (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ) :=
  χ (-1:ZMod q) * χ (p.1:ZMod q) * star (χ (p.2:ZMod q))
def line (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (θ : ℝ) :=
  ∑' n : ℕ, a n*χ (n:ZMod q)*phase θ ((n:ℝ)/(N:ℝ))

theorem abs_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℕ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    Summable (fun p => ‖scalar a b p * kernel χ p‖) := by
  have h := summable_mul_of_summable_norm (f:=fun n => ‖a n‖) (g:=fun n => ‖b n‖)
    (by simpa using ha) (by simpa using hb)
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro p
  simp only [scalar,kernel,norm_mul,norm_star]
  apply mul_le_of_le_one_right (by positivity)
  exact mul_le_one₀ (mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (χ.norm_le_one _))
    (norm_nonneg _) (χ.norm_le_one _)

private lemma phases (N : ℕ) (p : ℕ × ℕ) (θ : ℝ) :
    phase θ (-1) * phase θ ((p.1:ℝ)/(N:ℝ)) * star (phase (-θ) ((p.2:ℝ)/(N:ℝ))) =
      phase θ (freq N p) := by
  simp only [phase,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add]
  congr 1
  unfold freq
  push_cast
  ring

theorem char_series (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖))
    (θ : ℝ) :
    phase θ (-1)*(χ (-1:ZMod q)*line N χ a θ*star (line N χ b (-θ))) =
      series (fun p => scalar a b p*kernel χ p) (freq N) θ := by
  let term (u : ℕ → ℂ) (t : ℝ) (n : ℕ) := u n*χ (n:ZMod q)*phase t ((n:ℝ)/(N:ℝ))
  have hs (u : ℕ → ℂ) (hu : Summable (fun n => ‖u n‖)) (t : ℝ) :
      Summable (fun n => ‖term u t n‖) := by
    apply hu.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    simp only [term,norm_mul,phase_norm,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  change phase θ (-1)*(χ (-1:ZMod q)*(∑' n, term a θ n)*star (∑' n, term b (-θ) n)) = _
  rw [tsum_star,mul_assoc (χ _),tsum_mul_tsum_of_summable_norm (hs a ha θ)
    (by simpa only [norm_star] using hs b hb (-θ)),← mul_assoc,← tsum_mul_left]
  apply tsum_congr
  intro p
  change _ = _ * phase θ (freq N p)
  rw [← phases]
  simp only [term,scalar,kernel,star_mul]
  ring
end
end DyadicSelector
