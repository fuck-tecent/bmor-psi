import Conjectures.Goldbach.Ogp05Divisor.AdMajor

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05Aux

namespace Sieve

set_option maxHeartbeats 500000 in
theorem estimate {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    (hu' : ‖u‖ ≤ 1/100) (hv' : ‖v‖ ≤ 1/100)
    {X : ℝ} (hx : 0 ≤ X) {s : Finset G} (hs : ∀ p ∈ s, IsPrimaryPrime p)
    {q : G} (hq : q ≠ 0) (hc : ∀ p ∈ s, IsCoprime q p) (a : G) (k : ℕ) :
    ‖error u v X s q a‖ ≤ major X s q k := by
  induction s using Finset.induction_on generalizing q a k with
  | empty =>
    refine le_trans ?_ (at_empty hx q k)
    have he : error u v X ∅ q a =
        (↑(((coset X q a).card : ℝ) - π * X / N q) : ℂ) := by simp [error]
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact coset_edge hx hq a
  | @insert p s hp ih =>
    cases k with
    | zero => exact (start hu hv hx hs hq a).trans (at_zero hx _ _)
    | succ k =>
      have hpr := hs p (mem_insert_self ..)
      have hs' (r) (hr : r ∈ s) := hs r (mem_insert_of_mem hr)
      have hc' (r) (hr : r ∈ s) := hc r (mem_insert_of_mem hr)
      have hc'' (r) (hr : r ∈ s) : IsCoprime (q*p) r :=
        (hc' r hr).mul_left (hpr.2.coprime_iff_not_dvd.mpr
          (primaryPrime_not_dvd_of_ne hpr (hs' r hr) (fun e => hp (e.symm ▸ hr))))
      obtain ⟨b,c,he⟩ := peel u v X s a hp (hc p (mem_insert_self ..))
      have ht := ih hs' (mul_ne_zero hq hpr.2.ne_zero) hc''
      rw [he]
      exact (norm_add_le_of_le (norm_add_le_of_le (ih hs' hq hc' a (k+1))
        (norm_mul_le_of_le hu' (ht b k))) (norm_mul_le_of_le hv' (ht c k))).trans
        (step_major hx hp hpr k)

end Sieve
end Dv05Aux
