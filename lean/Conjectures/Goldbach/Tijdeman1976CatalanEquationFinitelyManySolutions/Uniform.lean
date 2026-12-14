import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Forms
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.ShiftedRatios
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.ThreeLog
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Growth

namespace TijdemanApproximation
open Real

private theorem combine_gap {A D R J E S T K : ℝ}
    (hR : R < 1) (hD : 0 < D) (hA : 0 < A) (hgap : D*(1-R) ≤ A)
    (hlog : -log |R-1| ≤ K*S*J) (hS : 1 ≤ S) (hT : 1 ≤ 4*T)
    (hK : 1 ≤ K) (hE : 1 ≤ E) (hJ : J ≤ 20*E*T)
    (hA' : log A ≤ S) :
    log D ≤ (20*K+4)*S*E*T := by
  have h := log_of_gap hR hD hA hgap
  have hKS : 0 ≤ K*S := mul_nonneg (by linarith) (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hJ hKS
  have h₂ := mul_le_mul_of_nonneg_left hT (by linarith : 0 ≤ S)
  have h₃ := mul_le_mul_of_nonneg_right hE (mul_nonneg (by linarith : 0 ≤ S) (by linarith : 0 ≤ T))
  linarith only [h,hlog,h₁,h₂,h₃,hA']

theorem uniform_from_three_logs (K : ℝ) (hK : 1 ≤ K) (hMat : ThreeLogBound K) :
    ∃ N : ℕ, ∀ d : ShiftData, d.p ≤ N ∧ d.q ≤ N := by
  let K' := 40*K+4
  have hk' : 1 ≤ K' := by dsimp [K']; linarith
  obtain ⟨N,hN⟩ := bounded_by_log_estimates K' hk'
  refine ⟨N, fun d => ?_⟩
  obtain ⟨T,hT,hxT,hyT,hyT',hrT,hsT⟩ := d.logs
  obtain ⟨f₁,f₂,f₃⟩ := d.forms
  have hp := d.hp
  have hq := d.hq
  have hx := d.hx
  have hy := d.hy
  have hr := d.hr
  have hs := d.hs
  have hpr : (3:ℝ) ≤ d.p := by exact_mod_cast hp
  have hqr : (3:ℝ) ≤ d.q := by exact_mod_cast hq
  have hx₀ : (0:ℝ) < d.x := by exact_mod_cast (by omega : 0 < d.x)
  have hy₀ : (0:ℝ) < d.y := by exact_mod_cast (by omega : 0 < d.y)
  have hp₀ : (0:ℝ) < d.p := by linarith
  have hq₀ : (0:ℝ) < d.q := by linarith
  have hr₀ : (0:ℚ) < d.r := by exact_mod_cast (by omega : 0 < d.r)
  have hs₀ : (0:ℚ) < d.s := by exact_mod_cast (by omega : 0 < d.s)
  have hpQ : (0:ℚ) < d.p := by exact_mod_cast (by omega : 0 < d.p)
  have hqQ : (0:ℚ) < d.q := by exact_mod_cast (by omega : 0 < d.q)
  have hxQ : (0:ℚ) < d.x := by exact_mod_cast (by omega : 0 < d.x)
  have hyQ : (0:ℚ) < d.y := by exact_mod_cast (by omega : 0 < d.y)
  have he : (d.x:ℝ)^d.p = (d.y:ℝ)^d.q+1 := by exact_mod_cast d.hpow
  obtain ⟨h₁,h₂,h₃⟩ := shifted_ratios (by exact_mod_cast hx) (by exact_mod_cast hy) hp hq he
  rw [← f₁] at h₁
  rw [← f₂] at h₂
  rw [← f₃] at h₃
  have neForm {a : ℚ} (h : (a:ℝ) < 1) : a ≠ 1 := by
    intro heq; rw [heq] at h; norm_num at h
  let B := d.p*d.q
  let S := 1+log (d.p:ℝ)+log (d.q:ℝ)
  have hLp := log_nonneg (show (1:ℝ) ≤ d.p by linarith)
  have hLq := log_nonneg (show (1:ℝ) ≤ d.q by linarith)
  have hS : 1 ≤ S := by dsimp [S]; linarith
  have hB : 1+log (B:ℝ) = S := by
    dsimp [S,B]; rw [Nat.cast_mul,log_mul hp₀.ne' hq₀.ne']; ring
  have hbP : d.p ≤ B := Nat.le_mul_of_pos_right _ (by omega)
  have hbQ : d.q ≤ B := Nat.le_mul_of_pos_left _ (by omega)
  have hb1 : 1 ≤ B := by omega
  have hbpi : (-(d.p:ℤ)).natAbs ≤ B := by simpa using hbP
  have hbqi : (d.q:ℤ).natAbs ≤ B := by simpa using hbQ
  have hbi : ((d.p*d.q:ℕ):ℤ).natAbs ≤ B := le_refl _
  have L₁ := hMat (d.q:ℚ) d.p ((d.r:ℚ)/d.s) d.q (-(d.p:ℤ)) (B:ℤ) B
    hqQ.ne' hpQ.ne' (div_ne_zero hr₀.ne' hs₀.ne') hbqi hbpi hbi hb1 (neForm h₁.2.1)
  have L₂ := hMat (d.q:ℚ) 1 ((d.x:ℚ)/(d.s:ℚ)^d.q) d.q 0 d.p B
    hqQ.ne' one_ne_zero (div_ne_zero hxQ.ne' (pow_ne_zero _ hs₀.ne')) hbqi
    (Nat.zero_le _) hbP hb1 (neForm h₂.2.1)
  have L₃ := hMat (1:ℚ) d.p ((d.r:ℚ)^d.p/d.y) 0 (-(d.p:ℤ)) d.q B
    one_ne_zero hpQ.ne' (div_ne_zero (pow_ne_zero _ hr₀.ne') hyQ.ne') (Nat.zero_le _)
    hbpi hbqi hb1 (neForm h₃.2.1)
  rw [hB] at L₁ L₂ L₃
  have cP : logHeightCutoff (d.p:ℚ) ≤ S := by
    rw [log_cutoff_nat _ (by omega)]; exact max_le hS (by dsimp [S]; linarith)
  have cQ : logHeightCutoff (d.q:ℚ) ≤ S := by
    rw [log_cutoff_nat _ (by omega)]; exact max_le hS (by dsimp [S]; linarith)
  have cOne : logHeightCutoff (1:ℚ) = 1 := by simp [logHeightCutoff]
  have c₁ : logHeightCutoff ((d.r:ℚ)/d.s) ≤ 20*T := by
    apply max_le (by linarith)
    have hh := rational_height_bound (a:=d.r) (b:=d.s) (by omega) (by omega)
    linarith
  have c₂ : logHeightCutoff ((d.x:ℚ)/(d.s:ℚ)^d.q) ≤ 20*d.q*T := by
    have hqt := mul_le_mul_of_nonneg_right hqr (by linarith : 0 ≤ T)
    apply max_le (by linarith)
    have hh := rational_height_bound (a:=d.x) (b:=d.s^d.q) (by omega) (Nat.one_le_pow _ _ (by omega))
    push_cast at hh
    rw [log_pow] at hh
    have hh' := mul_le_mul_of_nonneg_left hsT hq₀.le
    linarith only [hh,hh',hxT,hqt,hT]
  have c₃ : logHeightCutoff (((d.r:ℚ)^d.p)/(d.y:ℚ)) ≤ 20*d.p*T := by
    have hpt := mul_le_mul_of_nonneg_right hpr (by linarith : 0 ≤ T)
    apply max_le (by linarith)
    have hh := rational_height_bound (a:=d.r^d.p) (b:=d.y) (Nat.one_le_pow _ _ (by omega)) (by omega)
    push_cast at hh
    rw [log_pow] at hh
    have hh' := mul_le_mul_of_nonneg_left hrT hp₀.le
    have hyy := log_le_log hy₀ (by linarith : (d.y:ℝ) ≤ d.y+1)
    linarith only [hh,hh',hyy,hyT',hpt,hT]
  have hsum : log ((d.p:ℝ)+d.q) ≤ S := by
    have hh : (d.p:ℝ)+d.q ≤ (d.p:ℝ)*d.q := by nlinarith [mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hqr)]
    have hl := log_le_log (add_pos hp₀ hq₀) hh
    rw [log_mul hp₀.ne' hq₀.ne'] at hl
    dsimp [S]; linarith
  have hS₀ : 0 ≤ S := by linarith
  have hT₀ : 0 < T := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hkScale : 0 ≤ K*S := mul_nonneg hK₀ hS₀
  have posCut (z : ℚ) : 0 ≤ logHeightCutoff z := le_trans zero_le_one (le_max_left _ _)
  let C := 20*K+4
  have G₁ : log (min (d.x:ℝ) (d.y+1)) ≤ C*S*(S^2)*T := by
    apply combine_gap (R := (d.form₁:ℝ)) (A := (d.p:ℝ)+d.q) h₁.2.1 (lt_min hx₀ (by linarith))
      (add_pos hp₀ hq₀) h₁.2.2 (J := logHeightCutoff d.q * logHeightCutoff d.p *
        logHeightCutoff ((d.r:ℚ)/d.s)) (by simpa [ShiftData.form₁,B,mul_assoc] using L₁)
      hS hT hK (one_le_pow₀ hS) _ hsum
    calc _ ≤ (S*S)*(20*T) :=
          mul_le_mul (mul_le_mul cQ cP (posCut _) hS₀) c₁ (posCut _) (mul_nonneg hS₀ hS₀)
         _ = _ := by ring
  have G₂ : log (d.y+1:ℝ) ≤ C*S*(S*d.q)*T := by
    apply combine_gap (R := (d.form₂:ℝ)) (A := (d.q:ℝ)) h₂.2.1 (by linarith) hq₀ h₂.2.2
      (J := logHeightCutoff d.q * logHeightCutoff ((d.x:ℚ)/(d.s:ℚ)^d.q))
      (by simpa [ShiftData.form₂,cOne,mul_assoc] using L₂)
      hS hT hK (one_le_mul_of_one_le_of_one_le hS (by linarith)) _ (by dsimp [S]; linarith)
    calc _ ≤ S*(20*d.q*T) := mul_le_mul cQ c₂ (posCut _) hS₀
         _ = _ := by ring
  have G₃ : log (d.x:ℝ) ≤ C*S*(S*d.p)*T := by
    apply combine_gap (R := (d.form₃:ℝ)) (A := (d.p:ℝ)) h₃.2.1 hx₀ hp₀ h₃.2.2
      (J := logHeightCutoff d.p * logHeightCutoff (((d.r:ℚ)^d.p)/(d.y:ℚ)))
      (by simpa [ShiftData.form₃,cOne,mul_assoc] using L₃)
      hS hT hK (one_le_mul_of_one_le_of_one_le hS (by linarith)) _ (by dsimp [S]; linarith)
    calc _ ≤ S*(20*d.p*T) := mul_le_mul cP c₃ (posCut _) hS₀
         _ = _ := by ring
  have hMin : ((min d.p d.q : ℕ):ℝ)*T ≤ log (min (d.x:ℝ) (d.y+1)) := by
    have hpmin := mul_le_mul_of_nonneg_right (show ((min d.p d.q:ℕ):ℝ) ≤ d.p by exact_mod_cast min_le_left _ _) hT₀.le
    have hqmin := mul_le_mul_of_nonneg_right (show ((min d.p d.q:ℕ):ℝ) ≤ d.q by exact_mod_cast min_le_right _ _) hT₀.le
    rcases le_total (d.x:ℝ) (d.y+1) with h | h
    · rw [min_eq_left h,hxT]; exact hqmin
    · rw [min_eq_right h]; exact hpmin.trans hyT
  have hCK : C ≤ K' := by dsimp [C,K']; linarith
  apply hN _ _ (by omega) (by omega)
  · change ((min d.p d.q : ℕ):ℝ) ≤ K'*S^3
    have h := (mul_le_mul_iff_left₀ hT₀).mp (hMin.trans G₁)
    have hk := mul_le_mul_of_nonneg_right hCK (pow_nonneg hS₀ 3)
    linarith only [h,hk]
  · have hP := (mul_le_mul_iff_left₀ hT₀).mp (hyT.trans G₂)
    rw [hxT] at G₃
    have hQ := (mul_le_mul_iff_left₀ hT₀).mp G₃
    change ((max d.p d.q : ℕ):ℝ) ≤ K'*((min d.p d.q : ℕ):ℝ)*S^2
    rcases le_total d.p d.q with h | h
    · rw [max_eq_right h,min_eq_left h]
      have hk := mul_le_mul_of_nonneg_right hCK (mul_nonneg hp₀.le (sq_nonneg S))
      linarith only [hQ,hk]
    · rw [max_eq_left h,min_eq_right h]
      have hk := mul_le_mul_of_nonneg_right hCK (mul_nonneg hq₀.le (sq_nonneg S))
      linarith only [hP,hk]

end TijdemanApproximation
