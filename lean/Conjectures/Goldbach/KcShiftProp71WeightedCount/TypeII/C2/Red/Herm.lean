import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs

/-!
# The transition with the weight `h(a) conj(h(b))` is Hermitian

Forked from `H_min_conj_symm` (Minor/Red/Common.lean) and `KA_herm` (Minor/Red/Excision.lean)
of KcTargetThm26BilinearV2 (main), with the shift `N : ℤ` and the weight `h`.
-/

namespace KcShiftTII
namespace C2Red

lemma Hmin_conj_symm {x : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ} {Y : ℕ}
    (hψ_even : ∀ u, ψ (-u) = ψ u) (t : ℤ) (a b : ℕ) :
    Hmin x N ψ A₀ Y (-t) b a = star (Hmin x N ψ A₀ Y t a b) := by
  unfold Hmin
  by_cases hH : N ∣ t
  · have hHneg : N ∣ (-t) := dvd_neg.mpr hH
    simp only [hHneg, hH, ↓reduceIte]
    have hψ_eq : ψ (((-t : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ))) = ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) := by
      rw [Int.cast_neg, neg_div, hψ_even]
    have hdiv_neg : (-t) / N = -(t / N) := Int.neg_ediv_of_dvd hH
    have hconj :
        (starRingEnd ℂ) (MeasureTheory.integral
            (MeasureTheory.volume.restrict (minorArcs (Real.log x) A₀ Y))
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))) =
          MeasureTheory.integral (MeasureTheory.volume.restrict (minorArcs (Real.log x) A₀ Y))
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              ((((-t) / N - (a : ℤ) + (b : ℤ)) : ℤ) : ℂ))) := by
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun θ => ?_)
      dsimp only
      rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_mul]
      simp only [Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, hdiv_neg]
      congr 1; push_cast; ring
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hψ_eq, hconj]
  · have hHneg : ¬ (N ∣ (-t)) := fun h => hH (dvd_neg.mp h)
    simp only [hHneg, hH, ↓reduceIte, star_zero]

lemma KA_herm {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ}
    {J D Y g : ℕ} (hψ_even : ∀ u, ψ (-u) = ψ u) (u u' : (ℕ × ℕ) × ℕ) :
    KA x N k lam η ψ A₀ h J D Y g u' u = star (KA x N k lam η ψ A₀ h J D Y g u u') := by
  classical
  unfold KA KT
  by_cases hg : goodState x N k lam D Y u.2 (rFib N g u.1) ∧
      goodState x N k lam D Y u'.2 (rFib N g u'.1)
  · have hg' : goodState x N k lam D Y u'.2 (rFib N g u'.1) ∧
        goodState x N k lam D Y u.2 (rFib N g u.1) := ⟨hg.2, hg.1⟩
    simp only [hg, and_self, ↓reduceIte]
    set d := Nat.gcd u.2 u'.2
    have hd_symm : Nat.gcd u'.2 u.2 = d := Nat.gcd_comm u'.2 u.2
    set detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    have hdet_symm : (u'.1.1 : ℤ) * (u.1.2 : ℤ) - (u'.1.2 : ℤ) * (u.1.1 : ℤ) = -detv := by
      simp only [detv]; ring
    simp only [hd_symm, hdet_symm]
    by_cases hcond : u.2 / d ∈ AY x N k lam Y ∧ u'.2 / d ∈ AY x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧
        (d : ℤ) ∣ detv
    · have hneg_dvd : (d : ℤ) ∣ (-detv) := dvd_neg.mpr hcond.2.2.2.2
      simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hneg_dvd,
        and_self, ↓reduceIte]
      have hdiv_neg : (-detv) / (d : ℤ) = -(detv / (d : ℤ)) := Int.neg_ediv_of_dvd hcond.2.2.2.2
      rw [hdiv_neg, Hmin_conj_symm hψ_even (detv / (d : ℤ)) (u'.2 / d) (u.2 / d)]
      simp only [star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    · have hcond' : ¬ (u'.2 / d ∈ AY x N k lam Y ∧ u.2 / d ∈ AY x N k lam Y ∧ D ≤ d ∧
          d < 2 * D ∧ (d : ℤ) ∣ (-detv)) := by
        intro hc; exact hcond ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2.1, dvd_neg.mp hc.2.2.2.2⟩
      simp only [hcond, hcond', ↓reduceIte, star_zero]
  · have hg' : ¬ (goodState x N k lam D Y u'.2 (rFib N g u'.1) ∧
        goodState x N k lam D Y u.2 (rFib N g u.1)) := fun h => hg ⟨h.2, h.1⟩
    simp only [hg, hg', ↓reduceIte, star_zero]

end C2Red
end KcShiftTII
