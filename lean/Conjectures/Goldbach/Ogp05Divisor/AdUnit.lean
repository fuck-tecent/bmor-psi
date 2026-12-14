import Conjectures.Goldbach.Ogp05Divisor.AdCrt

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05Aux

namespace Sieve

lemma n_two {p : G} (h : IsPrimaryPrime p) : 2 ≤ N p := by
  have ht : 1 < gnorm p := lt_of_le_of_ne ((gnorm_pos_iff p).mpr h.2.ne_zero)
    (fun he => h.2.not_isUnit ((isUnit_iff_gnorm_eq_one p).mpr he.symm))
  rw [N_nat]
  exact_mod_cast (show 2 ≤ gnorm p from ht)

lemma disjoint_dvd {p z : G} (hp : IsPrimaryPrime p) (hz : p ∣ z) : ¬ p ∣ z + 1 := by
  intro h
  apply hp.2.not_isUnit
  exact isUnit_of_dvd_one (by simpa using dvd_sub h hz)

lemma coeff_le {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    {p : G} (hp : IsPrimaryPrime p) (z : G) : ‖coeff u v p z‖ ≤ 1 := by
  by_cases h : p ∣ z
  · simpa [coeff, h, disjoint_dvd hp h] using hv
  by_cases h' : p ∣ z + 1
  · simpa [coeff, h, h'] using hu
  simp [coeff, h, h']

lemma mean_le {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    {p : G} (hp : IsPrimaryPrime p) : ‖localMean u v p‖ ≤ 1 := by
  have hn := n_two hp
  have hpos : 0 < N p := by linarith
  have he : localMean u v p = (↑(N p - 2) + (1 + u) + (1 + v)) / (N p : ℂ) := by
    unfold localMean
    push_cast
    have hn' : (N p : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
    ring
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    div_le_iff₀ hpos, one_mul]
  have h := norm_add_le_of_le (norm_add_le_of_le (le_refl ‖(↑(N p - 2) : ℂ)‖) hu) hv
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn)] at h
  exact h.trans (by linarith)

def edge (X : ℝ) := 10 * √X + 33

lemma coset_edge {X : ℝ} (hx : 0 ≤ X) {q : G} (hq : q ≠ 0) (a : G) :
    |((coset X q a).card : ℝ) - π * X / N q| ≤ edge X := by
  refine (coset_count hx hq a).trans ?_
  unfold edge
  gcongr
  exact div_le_self hx (N_ge hq)

lemma start {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    {X : ℝ} (hx : 0 ≤ X) {s : Finset G} (hs : ∀ p ∈ s, IsPrimaryPrime p)
    {q : G} (hq : q ≠ 0) (a : G) :
    ‖error u v X s q a‖ ≤ edge X + 2 * (π * X / N q) := by
  have h1 : ‖∑ z ∈ coset X q a, ∏ p ∈ s, coeff u v p z‖ ≤ (coset X q a).card := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _z ∈ coset X q a, (1:ℝ) := sum_le_sum fun z _ => by
        rw [norm_prod]
        exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => coeff_le hu hv (hs p hp) z
      _ = _ := by simp
  have h2 : ‖∏ p ∈ s, localMean u v p‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => mean_le hu hv (hs p hp)
  have hc := (abs_le.mp (coset_edge hx hq a)).2
  have hn := N_pos hq
  unfold error
  refine (norm_sub_le_of_le h1 (norm_mul_le_of_le (le_refl ‖(↑(π * X / N q) : ℂ)‖) h2)).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith
end Sieve
end Dv05Aux
