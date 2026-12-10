import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectActualSpectrumMassBound.Spectrum
namespace DirectActualMass
open Complex MeasureTheory Finset
open scoped Classical
noncomputable section
def a : ℝ := 1/32
def normTerm (q : ℕ) : ℝ := if hq : q=0 then 0 else
  ∫ p : ℝ×ℝ, ‖kernel (line a p.1) (line a p.2) * @pairs q ⟨hq⟩ (line a p.1) (line a p.2)‖

lemma neg_value {N : ℕ} (hg : GRH) (hN : 2≤N) {q : ℕ} (hq : 3≤q) :
    -value N q ≤ ((N:ℝ)*(N:ℝ)^(2*a)/piSq)*normTerm q := by
  have hq0 : q≠0 := by omega
  letI : NeZero q := ⟨hq0⟩
  have hR : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let f (p : ℝ×ℝ) := kernel (line a p.1) (line a p.2)*pairs q (line a p.1) (line a p.2)
  have hn (p : ℝ×ℝ) : ‖integrand N q a p‖ = ((N:ℝ)*(N:ℝ)^(2*a))*‖f p‖ := by
    have hz : (line a p.1+line a p.2).re = 1+2*a := by simp [line,Complex.mul_re]; ring
    rw [integrand,mul_assoc,norm_mul,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hR,
      hz,Real.rpow_add hR,Real.rpow_one]
  have hact : ‖actual N a q‖ ≤ ((N:ℝ)*(N:ℝ)^(2*a))*normTerm q := by
    rw [actual,dite_eq_right hq0,normTerm,dite_eq_right hq0]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [hn]
    exact integral_const_mul _ _
  have hl : -value N q * piSq ≤ ((N:ℝ)*(N:ℝ)^(2*a))*normTerm q := by
    rw [neg_mul,← actual_re hg hN hq (by norm_num [a]:0<a) (by norm_num [a])]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hact)
  exact (le_div_iff₀ piSq_pos).mpr hl |>.trans_eq (by ring)

lemma small_budget {N : ℕ} (hg : GRH) (hN : 2≤N)
    (hf : (N:ℝ)^(2*a)/((N.totient:ℝ)*piSq) * (∑ q ∈ sm N,normTerm q) ≤ 1/80) :
    -(∑ q ∈ sm N,value N q)/((N:ℝ)*(N.totient:ℝ)) ≤ 1/80 := by
  have hR : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have ht : (0:ℝ)<N.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<N by omega)
  have hle : (∑ q ∈ sm N,-value N q) ≤ ∑ q ∈ sm N,((N:ℝ)*(N:ℝ)^(2*a)/piSq)*normTerm q :=
    sum_le_sum (fun q hq => neg_value hg hN (mem_filter.mp hq).2.1)
  rw [sum_neg_distrib,← mul_sum] at hle
  refine (div_le_div_of_nonneg_right hle (mul_pos hR ht).le).trans (le_trans (le_of_eq ?_) hf)
  field_simp

end
end DirectActualMass
