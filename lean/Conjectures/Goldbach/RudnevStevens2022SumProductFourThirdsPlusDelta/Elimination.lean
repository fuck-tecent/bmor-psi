import Mathlib

namespace RudnevStevens

/-- Eliminate the dyadic multiplicity and the energy in the proof of Theorem 5(i). -/
theorem eliminate_regularized_energy {n s p t d v e K24 K25 Ke : ℝ}
    (hn : 0 < n) (hs : 0 < s) (hp : 0 < p) (ht : 0 < t)
    (hd : 0 < d) (hv : 0 < v) (he : 0 < e)
    (hc : 0 < K24) (hc' : 0 < K25) (hc'' : 0 < Ke)
    (h24 : d^7*v^12*n^9*t^27 ≤ K24*p^36*s^10)
    (h25 : v*t^3*e ≤ K25*p^4*n^2)
    (hdyadic : e ≤ Ke*d*v^2) (henergy : n^4 ≤ s*e) :
    n^41*t^33 ≤ K24*K25^2*Ke^7*p^44*s^19 := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  have h1 := Real.log_le_log (by positivity) h24
  have h2 := Real.log_le_log (by positivity) h25
  have h3 := Real.log_le_log he hdyadic
  have h4 := Real.log_le_log (by positivity) henergy
  simp (disch := positivity) only [Real.log_mul, Real.log_pow] at h1 h2 h3 h4 ⊢
  norm_num at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

/-- Turn ratios of elements of P into product representations by P and its inverse. -/
theorem ratio_to_product (P : Finset ℝ) (a : ℝ) :
    ((P ×ˢ P).filter (fun z => z.2/z.1=a)).card ≤
      ((P ×ˢ (P.image Inv.inv)).filter (fun z => z.1*z.2=a)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun z : ℝ × ℝ => (z.2,z.1⁻¹))
  · intro z hz
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,Finset.mem_image_of_mem _ hx⟩,
      (div_eq_mul_inv ..).symm.trans e⟩
  · intro z _ w _ e
    exact Prod.ext (inv_injective (congrArg Prod.snd e)) (congrArg Prod.fst e)

end RudnevStevens
