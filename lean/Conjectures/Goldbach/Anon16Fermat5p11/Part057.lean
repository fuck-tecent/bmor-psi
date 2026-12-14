import Conjectures.Goldbach.Anon16Fermat5p11.Part047
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace F511Half
open Polynomial

theorem highest {P w Q : ℚ[X]} {H W R : ℤ[X]} {t k : ℚ} {v : ℤ} {n : ℕ}
    (hp : P.natDegree ≤ 3) (hw : w.natDegree ≤ 2) (hq : Q.natDegree ≤ 2)
    (he : P^2-w*Q^2=f)
    (hcH : H.map (Int.castRingHom ℚ)=C (t*k)*P)
    (hcW : W.map (Int.castRingHom ℚ)=C (t^2)*w)
    (hcR : R.map (Int.castRingHom ℚ)=C k*Q)
    (h2 : W.coeff 2 = 16*(2^n)^2*v) :
    ∃ j u : ℤ, Odd j ∧ j*H.coeff 3=4*2^n*u*R.coeff 2 := by
  have h6 : (P^2).coeff (2*3) - (w*Q^2).coeff (2+2*2) = 0 := by
    change (P^2).coeff 6 - (w*Q^2).coeff 6 = 0
    rw [←coeff_sub,he]
    exact coeff_eq_zero_of_natDegree_lt (by rw [f_deg];decide)
  rw [coeff_pow_of_natDegree_le hp,coeff_mul_add_eq_of_natDegree_le hw
      (natDegree_pow_le_of_le 2 hq),coeff_pow_of_natDegree_le hq] at h6
  have hH : (H.coeff 3 : ℚ) = t*k*P.coeff 3 := by
    rw [←coeff_C_mul,←hcH,coeff_map];rfl
  have hW : (W.coeff 2 : ℚ) = t^2*w.coeff 2 := by
    rw [←coeff_C_mul,←hcW,coeff_map];rfl
  have hR : (R.coeff 2 : ℚ) = k*Q.coeff 2 := by
    rw [←coeff_C_mul,←hcR,coeff_map];rfl
  have heq : (H.coeff 3)^2 = W.coeff 2*(R.coeff 2)^2 := by
    have heq' : (H.coeff 3 : ℚ)^2 = (W.coeff 2 : ℚ)*(R.coeff 2 : ℚ)^2 := by
      rw [hH,hW,hR]
      linear_combination t^2*k^2*h6
    exact_mod_cast heq'
  have hdiv : 4*2^n*R.coeff 2 ∣ H.coeff 3 := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    exact ⟨v,by rw [heq,h2];ring⟩
  obtain ⟨u,hu⟩ := hdiv
  exact ⟨1,u,odd_one,by rw [hu];ring⟩

end F511Half
