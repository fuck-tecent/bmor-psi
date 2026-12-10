import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainAnalytic
open scoped BigOperators
open GouReciprocalKernel GouEulerStrip
namespace GouEulerCrude
noncomputable section

theorem factor_inverse_bound {p:ℕ} (hp:p.Prime) {s:ℂ} (hs:3/4≤ s.re) :
    ‖(1-(p:ℂ)^(-s))⁻¹‖≤(p:ℝ)^2 := by
  have hn : ‖(p:ℂ)^(-s)‖≤3/4 :=
    (norm_nat_cpow_le p hp.two_le (-s) (by rw [Complex.neg_re]; linarith)).trans (quarter_power_bound p hp.two_le)
  have hden : 1/4≤‖1-(p:ℂ)^(-s)‖ := by
    have hh:=norm_sub_norm_le (1:ℂ) ((p:ℂ)^(-s))
    norm_num at hh
    linarith
  rw [norm_inv]
  have hi : ‖1-(p:ℂ)^(-s)‖⁻¹≤4 := by
    apply (inv_le_comm₀ (by linarith) (by norm_num)).mpr
    norm_num
    exact hden
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  nlinarith

theorem factor_bound {p:ℕ} (hp:p.Prime) {s:ℂ} (hs:0 ≤ s.re) :
    ‖1-(p:ℂ)^(-s)‖≤(p:ℝ) := by
  have hn : ‖(p:ℂ)^(-s)‖≤1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos), Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (neg_nonpos.mpr hs)
  have hh:=norm_sub_le (1:ℂ) ((p:ℂ)^(-s))
  norm_num at hh
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  linarith

theorem finiteEuler_bound (q:ℕ) (hq:0<q) {s:ℂ} (hs:0 ≤ s.re) :
    ‖finiteEuler q s‖≤(q:ℝ) := by
  have hrad : ∏p∈q.primeFactors,p ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  unfold finiteEuler
  rw [norm_prod]
  calc
    _ ≤ ∏p∈q.primeFactors,(p:ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
      intro p hp
      exact GouEulerCrude.factor_bound (Nat.prime_of_mem_primeFactors hp) hs
    _ ≤ _ := by
      have hh : ((∏p∈q.primeFactors,p:ℕ):ℝ)≤q := by exact_mod_cast hrad
      simpa only [Nat.cast_prod] using hh

theorem finiteEuler_inv_bound (q:ℕ) (hq:0<q) {s:ℂ} (hs:3/4≤ s.re) :
    ‖(finiteEuler q s)⁻¹‖≤(q:ℝ)^2 := by
  have hrad : (∏p∈q.primeFactors,(p:ℝ))≤q := by
    have hh : ((∏p∈q.primeFactors,p:ℕ):ℝ)≤q := by
      exact_mod_cast (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))
    simpa only [Nat.cast_prod] using hh
  unfold finiteEuler
  rw [← Finset.prod_inv_distrib,norm_prod]
  calc
    _ ≤ ∏p∈q.primeFactors,(p:ℝ)^2 := by
      apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
      intro p hp
      exact factor_inverse_bound (Nat.prime_of_mem_primeFactors hp) hs
    _ = (∏p∈q.primeFactors,(p:ℝ))^2 := Finset.prod_pow _ _ _
    _ ≤ _ := by gcongr

end
end GouEulerCrude
