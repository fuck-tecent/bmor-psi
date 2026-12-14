import Conjectures.Goldbach.Ogp05Divisor.AdPhase
import Conjectures.Goldbach.Ogp05Divisor.AdBound
import Conjectures.Goldbach.Ogp05Divisor.AdSize

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05Aux

namespace Sieve

lemma major_ge {X : ℕ} (s : Finset G) (k : ℕ) :
    edge X ≤ major X s 1 k := by
  have hn : 0 ≤ edge X := by unfold edge; positivity
  rw [major, N_one]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact le_mul_of_one_le_right hn (one_le_pow₀ (by simp))

set_option maxHeartbeats 600000 in
theorem compare_disk {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X)
    {s t : ℝ} (hs : |s| ≤ 1/200) (ht : |t| ≤ 1/200) :
    ‖(∑ w ∈ As05.S X,
      phase (t * small X (As05.Z w+1) + s * small X (As05.Z w))) -
      ((As05.S X).card:ℂ) * ∏ p ∈ P X, localMean (phase t - 1) (phase s - 1) p‖
      * V X ≤ 564 * X := by
  let u := phase t - 1
  let v := phase s - 1
  have hu : ‖1 + u‖ ≤ 1 := by simp [u, norm_phase]
  have hw : ‖1 + v‖ ≤ 1 := by simp [v, norm_phase]
  have hpr (p) (hp : p ∈ P X) := (mem_gPrimaryPrimes.mp hp).1
  have he := estimate hu hw (shift_phase t ht) (shift_phase s hs) (Nat.cast_nonneg X)
    hpr one_ne_zero (fun _ _ => isCoprime_one_left) 0 ⌈V X⌉₊
  rw [error, show coset X 1 0 = disk X by simp [coset],N_one,div_one] at he
  dsimp [u,v] at he
  simp_rw [phase_prod] at he
  have hc : ‖∏ p ∈ P X, localMean u v p‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => mean_le hu hw (hpr p hp)
  have h := transfer hx (fun z => phase (t * small X (z+1) + s * small X z))
    _ (fun _ => (norm_phase _).le) hc he
  have hedge : 4 ≤ edge X := by unfold edge; linarith [sqrt_nonneg (X:ℝ)]
  have hm' := major_ge (X:=X) (P X) ⌈V X⌉₊
  refine (mul_le_mul_of_nonneg_right (h.trans (show _ ≤ 3 * major X (P X) 1 ⌈V X⌉₊ by
    linarith only [hedge,hm'])) (by linarith : 0 ≤ V X)).trans ?_
  linarith only [major_decay hx hv hy hm]

set_option maxHeartbeats 500000 in
theorem compare {X : ℕ} (hx' : 10000 ≤ X) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X)
    {t : ℝ} (ht : |t| ≤ 1/200) :
    ‖trunc X t - model X t‖ ≤ 564 / V X := by
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have h := compare_disk hx hv hy hm (s := -t) (by rwa [abs_neg]) ht
  have hb := As05.S_lower hx'
  have hc : 0 < ((As05.S X).card:ℝ) := by linarith
  have hc' : ((As05.S X).card:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [trunc, div_sub' hc', norm_div, Complex.norm_natCast, le_div_iff₀ (by linarith),
    div_mul_eq_mul_div, div_le_iff₀ hc]
  have e (a b : ℝ) : t * (a - b) = t * a + -t * b := by ring
  simp_rw [e]
  exact h.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 564))

end Sieve
end Dv05Aux
