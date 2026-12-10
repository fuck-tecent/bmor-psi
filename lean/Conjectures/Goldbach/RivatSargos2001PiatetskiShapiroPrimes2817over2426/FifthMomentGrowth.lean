import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.CriticalFifth
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertAllScales

/-! The parameter-dependent factor in the fifth derivative test has
arbitrarily small power growth in the critical dyadic scale. -/
namespace RivatSargos2001
open Finset MeasureTheory
noncomputable section

private theorem fifth_depth_eighth (b : ℝ) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, ((k:ℝ)+1)^8 ≤ D*((2:ℝ)^k)^b := by
  let u := b/8
  have hu : 0 < u := by dsimp [u]; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := 1/(u*Real.log 2)+1
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c^8,by positivity,?_⟩
  intro k
  let T := (2:ℝ)^k
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have ht := Real.one_le_rpow hT hu.le
  have hlog := Real.log_le_rpow_div hTp.le hu
  rw [show Real.log T=(k:ℝ)*Real.log 2 by dsimp [T]; rw [Real.log_pow]] at hlog
  have hK : (k:ℝ) ≤ (1/(u*Real.log 2))*T^u := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity : 0<u*Real.log 2)]
    have h := (le_div_iff₀ hu).mp hlog
    linarith
  have hK' : (k:ℝ)+1 ≤ c*T^u := by dsimp [c]; rw [add_mul,one_mul]; linarith
  have h := pow_le_pow_left₀ (by positivity) hK' 8
  rw [mul_pow,← Real.rpow_mul_natCast hTp.le] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [show u*(8:ℝ)=b by dsimp [u]; ring] at h
  exact h

set_option maxHeartbeats 800000 in
theorem fifth_moment_factor_growth (ε : ℝ) (hε : 0 < ε) (j₀ : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, fifthMomentFactor k j₀ A ≤ B*((2:ℝ)^k)^ε := by
  let b := ε/2
  let η := ε/6
  have hb : 0 < b := by dsimp [b]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hAp : 0 < A := by linarith
  obtain ⟨D,hD,hk⟩ := fifth_depth_eighth b hb
  obtain ⟨V,hV,hm⟩ := rs_initial_window_sixth η ((A+1)/12) hη (by positivity)
  let P := 4*(2*(j₀:ℝ)+13)*(400*A^2)
  let C := 1+2*Real.pi*(2*A+3)
  let B := 81*(3+600*P*A)*C^6*1536*(3:ℝ)^6
  have hP : 0 < P := by dsimp [P]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨729+B*D*V,by positivity,?_⟩
  intro k
  let T := (2:ℝ)^k
  let U := (k:ℝ)+1
  let H := (2^k:ℕ)^3
  let L := A/(12*T^9)+1/(12*T^12)
  let G := ((4*k:ℕ)+1:ℝ)*(1+2*((j₀+5*k:ℕ)+1:ℝ))*(400*A^2)
  let C' := 1+2*Real.pi*(2*(A/T)+2+1/6)
  let I := rsWideMoment (range (2*H+2)) L
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hTp := zero_lt_one.trans_le hT
  have hU : 1 ≤ U := by dsimp [U]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hUp := zero_lt_one.trans_le hU
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hCp : 0 < C' := by dsimp [C']; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hHt : (H:ℝ) = T^3 := by simp [H,T]
  have hW : L ≤ ((A+1)/12)/(H:ℝ)^3 := by
    have hh := pow_le_pow_right₀ hT (show 9≤12 by decide)
    have h1 : 1/(12*T^12) ≤ 1/(12*T^9) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    dsimp only [L]
    rw [hHt,show (T^3)^3=T^9 by ring]
    calc
      _ ≤ A/(12*T^9)+1/(12*T^9) := add_le_add le_rfl h1
      _ = _ := by field_simp
  have hI : I ≤ V*T^b := by
    have hh := hm (H := H) (L := L) (by dsimp [H]; exact Nat.one_le_pow _ _ (by positivity)) hL hW
    rw [hHt,← Real.rpow_natCast (x := T) (n := 3),← Real.rpow_mul hTp.le] at hh
    have hex : (3:ℝ)*η=b := by dsimp [η,b]; ring
    norm_num only [Nat.cast_ofNat] at hh
    rw [hex] at hh
    exact hh
  have hI₀ : 0 ≤ I := intervalIntegral.integral_nonneg (neg_le_self hL.le) (fun y _ => rs_profile_nonneg _ _ y)
  have hG : G ≤ P*U^2 := by
    have hg1 : ((4*k:ℕ)+1:ℝ) ≤ 4*U := by dsimp [U]; push_cast; linarith
    have hg2 : (1+2*((j₀+5*k:ℕ)+1:ℝ)) ≤ (2*(j₀:ℝ)+13)*U := by
      dsimp [U]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j₀) (Nat.cast_nonneg (α := ℝ) k)]
    calc
      _ ≤ (4*U)*((2*(j₀:ℝ)+13)*U)*(400*A^2) := by dsimp only [G]; gcongr
      _ = _ := by dsimp [P]; ring
  have hG' : 3+600*G*A ≤ (3+600*P*A)*U^2 := by
    have h := mul_le_mul_of_nonneg_right hG hAp.le
    nlinarith only [h,one_le_pow₀ hU (n := 2)]
  have hC' : C' ≤ C := by
    have h := div_le_self hAp.le hT
    dsimp only [C',C]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h]
  have hfactor : fifthMomentFactor k j₀ A ≤ 729+B*U^8*I := by
    change 729+81*(3+600*G*A)*C'^6*1536*((3*k+3:ℕ):ℝ)^6*I ≤ _
    rw [show ((3*k+3:ℕ):ℝ) = 3*U by dsimp [U]; push_cast; ring]
    calc
      _ ≤ 729+81*((3+600*P*A)*U^2)*C^6*1536*(3*U)^6*I := by gcongr
      _ = _ := by dsimp [B]; ring
  have habs := hk k
  change U^8 ≤ D*T^b at habs
  have hTε := Real.one_le_rpow hT hε.le
  calc
    _ ≤ 729+B*U^8*I := hfactor
    _ ≤ 729+B*(D*T^b)*(V*T^b) := by gcongr
    _ ≤ 729*T^ε+B*(D*T^b)*(V*T^b) := by linarith only [hTε]
    _ = (729+B*D*V)*T^ε := by rw [show ε=b+b by dsimp [b]; ring,Real.rpow_add hTp]; ring

end
end RivatSargos2001
