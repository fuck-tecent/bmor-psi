import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.PrimeProduct
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerRight
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.FiniteEulerExpansion
open scoped Topology
open Complex GouReciprocalKernel
namespace GouEulerSmall
noncomputable section

theorem factor_le_two {p:ℕ} (hp:p.Prime) {s:ℂ} (hs:0 ≤ s.re) : ‖1-(p:ℂ)^(-s)‖ ≤ 2 := by
  have hn:‖(p:ℂ)^(-s)‖ ≤ 1:=by
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos),Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (neg_nonpos.mpr hs)
  have hh:=norm_sub_le (1:ℂ) ((p:ℂ)^(-s))
  norm_num at hh
  linarith

theorem inverse_one_factor {p:ℕ} (hp:p.Prime) : ‖(1-(p:ℂ)^(-(1:ℂ)))⁻¹‖ ≤ 2 := by
  have hpR:2 ≤ (p:ℝ):=by exact_mod_cast hp.two_le
  have hr:(p:ℝ)⁻¹ ≤ 1/2:=by
    apply (inv_le_comm₀ (by linarith) (by norm_num : (0:ℝ)<1/2)).mpr
    norm_num
    exact hp.two_le
  have hh:=GouEulerRight.inverse_factor_bound (r:=(p:ℝ)⁻¹) (by positivity) hr
    (show ‖(p:ℂ)^(-(1:ℂ))‖ ≤ (p:ℝ)⁻¹ by rw [Complex.cpow_neg_one,norm_inv,Complex.norm_natCast])
  linarith

theorem bounds {ε:ℝ} (hε:0<ε) : ∃ C:ℝ,0<C ∧ ∀q:ℕ,0<q →
    (∀s:ℂ,0 ≤ s.re → ‖finiteEuler q s‖ ≤ C*(q:ℝ)^ε) ∧
    ‖(finiteEuler q 1)⁻¹‖ ≤ C*(q:ℝ)^ε := by
  obtain ⟨C,hC,hb⟩:=GouPrimeProduct.bound (A:=2) (by norm_num) hε
  refine ⟨C,hC,?_⟩
  intro q hq
  constructor
  · intro s hs
    rw [finiteEuler,norm_prod]
    exact hb q hq _ (fun p hp=>⟨norm_nonneg _,factor_le_two (Nat.prime_of_mem_primeFactors hp) hs⟩)
  · rw [finiteEuler,← Finset.prod_inv_distrib,norm_prod]
    exact hb q hq _ (fun p hp=>⟨norm_nonneg _,inverse_one_factor (Nat.prime_of_mem_primeFactors hp)⟩)

theorem totient_ratio {ε:ℝ} (hε:0<ε) : ∃C:ℝ,0<C ∧ ∀q:ℕ,0<q →
    (q:ℝ)/(q.totient:ℝ) ≤ C*(q:ℝ)^ε := by
  obtain ⟨C,hC,hb⟩:=bounds hε
  refine ⟨C,hC,?_⟩
  intro q hq
  have hh:=(hb q hq).2
  rw [GouFiniteEulerExpansion.inverse_one q hq.ne',norm_div,Complex.norm_natCast,Complex.norm_natCast] at hh
  exact hh

end
end GouEulerSmall
