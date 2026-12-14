import Conjectures.Goldbach.Anon16Fermat5p11.Part050

namespace F511LocalVal
open Polynomial
variable {K : Type*} [Field K] (v : Valuation K Value)
theorem poly_parity (β : Fin 5 → K) (hb : ∀ i, v (β i) ≤ 1)
    (hs : ∀ i j, i ≠ j → v (β i - β j) = 1)
    {A V F : K[X]} (hF : VInt v F) (hm : F.Monic) (hdeg : F.natDegree = 5)
    (hroot : ∀ i, F.eval (β i) = 0) (hder : ∀ i, v (F.derivative.eval (β i)) = 1)
    (hA : A.Monic) (hl : 1 ≤ A.natDegree) (hd : A.natDegree ≤ 2) (hv : A ∣ F-V^2)
    (hneq : ∀ i, A.eval (β i) ≠ 0)
    (hn : Even (∑ i, (v (A.eval (β i))).log)) : ∀ i, Even (v (A.eval (β i))).log := by
  rcases (show A.natDegree = 1 ∨ A.natDegree = 2 by omega) with h1|h2
  · have hAeq : A = X + Polynomial.C (A.coeff 0) := by
      have hdegA : A.degree ≤ 1 := by rw [degree_eq_natDegree hA.ne_zero,h1]; simp
      have hk : A.coeff 1 = 1 := by rw [← h1,coeff_natDegree,hA.leadingCoeff]
      conv_lhs => rw [eq_X_add_C_of_degree_le_one hdegA,hk,C_1,one_mul]
    have hev (i : Fin 5) : A.eval (β i) = β i + A.coeff 0 := by
      conv_lhs => rw [hAeq]
      simp
    simp only [hev] at hn ⊢
    exact linear_parity v β hb hs (A.coeff 0) hn
  · let R := V %ₘ A
    obtain ⟨D,hD⟩ := hv
    have hdiv : ∃ C0 : K[X], F = R^2 + A*C0 := by
      use D + (V /ₘ A) * (V+R)
      have hr : R + A*(V /ₘ A) = V := modByMonic_add_div V A
      have hF0 : F = V^2 + A*D := by linear_combination hD
      rw [hF0]
      linear_combination (V+R)*(-hr)
    have hRdeg : R.degree ≤ 1 := by
      have hne : A ≠ 1 := by intro hh; rw [hh,natDegree_one] at h2; omega
      have h := natDegree_modByMonic_lt V hA hne
      rw [h2] at h
      exact R.degree_le_natDegree.trans (by exact_mod_cast (show R.natDegree ≤ 1 by exact Nat.le_of_lt_succ h))
    have hReq : R = Polynomial.C (R.coeff 1)*X + Polynomial.C (R.coeff 0) :=
      eq_X_add_C_of_degree_le_one hRdeg
    have hAeq : A = X^2 + Polynomial.C (A.coeff 1)*X + Polynomial.C (A.coeff 0) := by
      have hk : A.coeff 2 = 1 := by rw [← h2,coeff_natDegree,hA.leadingCoeff]
      conv_lhs => rw [as_sum_range_C_mul_X_pow A,h2]
      simp [Finset.sum_range_succ, hk]
      ring
    obtain ⟨D',hD'⟩ := hdiv
    have hAe (i : Fin 5) : A.eval (β i) = (β i)^2+A.coeff 1*β i + A.coeff 0 := by
      conv_lhs => rw [hAeq]
      simp
    rw [show (∑ i, (v (A.eval (β i))).log) =
        ∑ i, (v ((β i)^2+A.coeff 1*β i + A.coeff 0)).log by
        exact Finset.sum_congr rfl (fun i _ => by rw [hAe])] at hn
    have hD'' : F = (Polynomial.C (R.coeff 1)*X+Polynomial.C (R.coeff 0))^2 +
        (X^2+Polynomial.C (A.coeff 1)*X+Polynomial.C (A.coeff 0))*D' := by
      conv_rhs => rw [← hReq,← hAeq]
      exact hD'
    exact fun i => hAe i ▸
      quadratic_parity v β hb hs (a := A.coeff 1) (b := A.coeff 0) (c := R.coeff 1)
        (d := R.coeff 0) (D := D') hF hm hdeg hroot hder
        (fun k => hAe k ▸ hneq k)
        hD'' hn i
end F511LocalVal
