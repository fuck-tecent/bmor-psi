import Mathlib
namespace FourBox
open Real
noncomputable section

def rate (δ : ℝ) : ℝ := if δ = 0 then 0 else δ / log (2 / δ)

lemma small_case {L Y A : ℝ} (hL : 1 ≤ L) (hY : 0 ≤ Y) (hYL : Y ≤ L)
    (hA : 1 ≤ A) (hs : Y ≤ A * log L) :
    4 * L * rate (Y/L) ≤ 4 * A * (2+4*A) := by
  have hl : 0 < L := by linarith
  have ha : 0 < A := by linarith
  rcases eq_or_lt_of_le hY with he|hy
  · rw [← he, zero_div,rate,ite_eq_left rfl,mul_zero]; positivity
  let d := log (2/(Y/L))
  have hd : 1/2 ≤ d := by
    have hg : 2 ≤ 2/(Y/L) := (le_div_iff₀ (by positivity)).mpr (by
      linarith [(div_le_one hl).mpr hYL])
    exact le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
      (log_le_log (by norm_num) hg)
  have hd' : 0 < d := by linarith
  have hy' : Y ≤ A * (2 * L^(1/2:ℝ)) := by
    apply hs.trans
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith [Real.log_le_rpow_div hl.le (by norm_num : (0:ℝ)<1/2)]
  have hlog := log_le_log hy hy'
  rw [log_mul ha.ne' (by positivity),log_mul (by norm_num) (by positivity),
    log_rpow hl] at hlog
  have he : d = log 2 - (log Y - log L) := by
    unfold d
    rw [log_div (by norm_num) (by positivity),log_div hy.ne' hl.ne']
  have hlg : log L ≤ (2+4*A)*d := by
    nlinarith [log_le_self ha.le]
  rw [rate,ite_eq_right (by positivity : Y/L ≠ 0)]
  change 4*L*(Y/L/d) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ hd',show 4*L*(Y/L)=4*Y by field_simp]
  nlinarith only [hs,mul_le_mul_of_nonneg_left hlg ha.le]

lemma cutoff {D : ℝ} (hD : 0 < D) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1/32 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      0 < k*rate δ ∧ k*rate δ < 1/2 ∧
      4 * D * (k*rate δ) * log (2/(k*rate δ)) ≤ δ/4 ∧
      4 * (k*rate δ) ≤ δ/4 := by
  let T := 100*(1+D)
  have ht : 100 ≤ T := by unfold T; linarith
  have ht' : 0 < T := by linarith
  let k := 1/T^2
  have hk : 0 < k := by unfold k; positivity
  have hks : k ≤ 1/32 := by
    unfold k
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨k,hk,hks,?_⟩
  intro δ hδ h1
  let d := log (2/δ)
  have hd : 1/2 ≤ d := by
    exact le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
      (log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr (by linarith)))
  have hd' : 0 < d := by linarith
  have hr : rate δ = δ/d := ite_eq_right hδ.ne'
  have hv : 4 * (k * rate δ) ≤ δ/4 := by
    rw [hr,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hd']
    nlinarith
  refine ⟨by rw [hr]; positivity,by linarith,?_,hv⟩
  have he : log (2 / (k * rate δ)) = d + log d + 2 * log T := by
    rw [hr,show 2/(k*(δ/d)) = (2/δ)*d*T^2 by unfold k; field_simp,
      log_mul (by positivity) (by positivity),log_mul (by positivity) hd'.ne',log_pow]
    simp [d]
  have he' : log (2/(k*rate δ)) ≤ (2+4*T)*d := by
    nlinarith only [he,log_le_self hd'.le,log_le_self ht'.le,
      mul_le_mul_of_nonneg_left hd ht'.le]
  have hdk : 4*D*k*(2+4*T) ≤ 1/4 := by
    unfold k
    field_simp
    unfold T
    nlinarith
  rw [hr] at he' ⊢
  apply (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 4*D*(k*(δ/d)))).trans
  rw [show 4*D*(k*(δ/d))*((2+4*T)*d) = (4*D*k*(2+4*T))*δ by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hdk hδ.le]

set_option maxHeartbeats 800000 in
theorem scales {B D c : ℝ} (hB : 0 < B) (hD : 0 < D) (hc : 0 < c) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧
      ∀ L Y n r : ℝ, 1 ≤ L → 0 ≤ Y → Y ≤ L → 0 ≤ r → r ≤ n → n ≤ 4 * L →
      ∃ v : ℝ, 0 ≤ v ∧ v < 1/2 ∧
      exp (-c*r*v) ≤ C * exp (-c'*r*rate (Y/L)) ∧
      (0 < v → L * L^B / exp Y * exp (D*n*v*log (2/v)) ≤ exp (-c'*r*rate (Y/L))) := by
  obtain ⟨k,hk,hks,hcut⟩ := cutoff hD
  let A := 2*(B+1)
  have ha : 1 ≤ A := by unfold A; linarith
  let c' := min c 1 * k
  have hc' : 0 < c' := by unfold c'; positivity
  let C := exp (c' * (4*A*(2+4*A)))
  have hC : 1 ≤ C := one_le_exp (by have : 0 < A := (by linarith); positivity)
  refine ⟨C,c',by linarith,hc',?_⟩
  intro L Y n r hL hy hyl hr hrn hn
  have hl : 0 < L := by linarith
  by_cases hs : Y ≤ A * log L
  · have h := small_case hL hy hyl ha hs
    have hrate : 0 ≤ rate (Y/L) := by
      unfold rate
      split
      · exact le_rfl
      next hne =>
        have hpo : 0 < Y/L := lt_of_le_of_ne (by positivity) (Ne.symm hne)
        exact div_nonneg hpo.le (log_nonneg ((le_div_iff₀ hpo).mpr (by
          linarith [(div_le_one hl).mpr hyl])))
    refine ⟨0,le_rfl,by norm_num,?_,by simp⟩
    unfold C
    rw [← exp_add,exp_le_exp,mul_zero]
    have hh := (mul_le_mul_of_nonneg_right (hrn.trans hn) hrate).trans h
    linarith only [mul_le_mul_of_nonneg_left hh hc'.le]
  have hY : 0 < Y := lt_of_le_of_lt (mul_nonneg (by linarith : 0 ≤ A) (log_nonneg hL)) (lt_of_not_ge hs)
  obtain ⟨hv,hv',hm,hv2⟩ := hcut (Y/L) (by positivity) ((div_le_one hl).mpr hyl)
  let v := k*rate (Y/L)
  refine ⟨v,hv.le,hv',?_,?_⟩
  · apply le_mul_of_one_le_left (exp_pos _).le hC |>.trans' _
    rw [exp_le_exp]
    have hi := mul_le_mul_of_nonneg_right (min_le_left c 1) (mul_nonneg hr hv.le)
    unfold c' v
    linarith only [hi]
  intro _
  have hd : 0 ≤ log (2/v) := log_nonneg ((le_div_iff₀ hv).mpr (by linarith))
  have hmv : D*n*v*log (2/v) ≤ Y/4 := by
    calc
      _ ≤ D*(4*L)*v*log (2/v) := by gcongr
      _ = L*(4*D*v*log (2/v)) := by ring
      _ ≤ L*(Y/L/4) := mul_le_mul_of_nonneg_left hm hl.le
      _ = _ := by field_simp
  have her : c'*r*rate (Y/L) ≤ Y/4 := by
    calc
      _ = min c 1 * r * v := by unfold c' v; ring
      _ ≤ 1 * (4*L) * v := by gcongr; exact min_le_right _ _; exact hrn.trans hn
      _ = L*(4*v) := by ring
      _ ≤ L*(Y/L/4) := mul_le_mul_of_nonneg_left hv2 hl.le
      _ = _ := by field_simp
  rw [rpow_def_of_pos hl, ← exp_log hl] -- restore the logarithm in the exponent
  simp only [log_exp]
  rw [← exp_add, ← exp_sub, ← exp_add, exp_le_exp]
  rw [exp_log hl]
  unfold A at hs
  linarith
end
end FourBox
