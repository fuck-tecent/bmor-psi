import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Main
namespace KcShift95.Transfer
open KcSec10.W KcThm26.MinRed
open Classical in
lemma H_min_symm (P : PrmW) (hψ : ∀ u, P.ψ (-u) = P.ψ u) (t : ℤ) (a b : ℕ) :
    H_min P (-t) b a = star (H_min P t a b) := by
  unfold H_min
  by_cases hH : P.N ∣ t
  · have hHneg : P.N ∣ (-t) := dvd_neg.mpr hH
    simp only [hHneg, hH, ↓reduceIte]
    have hψ_eq : P.ψ (((-t : ℤ) : ℝ) / ((P.N : ℝ) * (P.Y : ℝ))) = P.ψ ((t : ℝ) / ((P.N : ℝ) * (P.Y : ℝ))) := by
      rw [Int.cast_neg, neg_div, hψ]
    have hdiv_neg : (-t) / P.N = -(t / P.N) := Int.neg_ediv_of_dvd hH
    have hconj :
        (starRingEnd ℂ) (MeasureTheory.integral
            (MeasureTheory.volume.restrict (m_arc P))
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / P.N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))) =
          MeasureTheory.integral (MeasureTheory.volume.restrict (m_arc P))
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              ((((-t) / P.N - (a : ℤ) + (b : ℤ)) : ℤ) : ℂ))) := by
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun θ => ?_)
      dsimp only
      rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_mul]
      simp only [Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, hdiv_neg]
      congr 1; push_cast; ring
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hψ_eq, hconj]
  · have hHneg : ¬ (P.N ∣ (-t)) := fun h => hH (dvd_neg.mp h)
    simp only [hHneg, hH, ↓reduceIte, star_zero]

open Classical in
lemma K_Tw_herm (P : PrmW) (hψ : ∀ u, P.ψ (-u) = P.ψ u) (u u' : (ℕ × ℕ) × ℕ) :
    K_Tw P u' u = star (K_Tw P u u') := by
  unfold K_Tw
  simp only
  set d := Nat.gcd u.2 u'.2
  have hd_symm : Nat.gcd u'.2 u.2 = d := Nat.gcd_comm u'.2 u.2
  set detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  have hdet_symm : (u'.1.1 : ℤ) * (u.1.2 : ℤ) - (u'.1.2 : ℤ) * (u.1.1 : ℤ) = -detv := by
    simp only [detv]; ring
  simp only [hd_symm, hdet_symm]
  by_cases hcond : u.2 / d ∈ A_Y P ∧ u'.2 / d ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧ (d : ℤ) ∣ detv
  · have hneg_dvd : (d : ℤ) ∣ (-detv) := dvd_neg.mpr hcond.2.2.2.2
    rw [if_pos ⟨hcond.2.1, hcond.1, hcond.2.2.1, hcond.2.2.2.1, hneg_dvd⟩, if_pos hcond]
    have hd0 : (d : ℤ) ≠ 0 := by have := hcond.2.2.1; have := P.D; omega
    have hdiv_neg : (-detv) / (d : ℤ) = -(detv / (d : ℤ)) := by
      rcases hcond.2.2.2.2 with ⟨w, hw⟩
      rw [hw, show -((d : ℤ) * w) = (d : ℤ) * (-w) by ring,
        Int.mul_ediv_cancel_left _ hd0, Int.mul_ediv_cancel_left _ hd0]
    rw [hdiv_neg, H_min_symm P hψ (detv / (d : ℤ)) (u'.2 / d) (u.2 / d)]
    rw [(cellTW P.U P.T).symm (u'.2 / d) (u.2 / d)]
    simp only [star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal]
    ring
  · have hcond' : ¬ (u'.2 / d ∈ A_Y P ∧ u.2 / d ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧
        (d : ℤ) ∣ (-detv)) := by
      intro hc; exact hcond ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2.1, dvd_neg.mp hc.2.2.2.2⟩
    rw [if_neg hcond', if_neg hcond, star_zero]

open Classical in
lemma K_Aw_herm (P : PrmW) (hψ : ∀ u, P.ψ (-u) = P.ψ u) (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) :
    K_Aw P g u' u = star (K_Aw P g u u') := by
  unfold K_Aw
  by_cases hg : (goodState P u.2 (r_fib P g u.1) ∧ P.ext u.2 (r2_fib P g u.1)) ∧
      (goodState P u'.2 (r_fib P g u'.1) ∧ P.ext u'.2 (r2_fib P g u'.1))
  · rw [if_pos hg, if_pos ⟨hg.2, hg.1⟩]
    exact K_Tw_herm P hψ u u'
  · rw [if_neg hg, if_neg (fun h => hg ⟨h.2, h.1⟩), star_zero]


end KcShift95.Transfer
