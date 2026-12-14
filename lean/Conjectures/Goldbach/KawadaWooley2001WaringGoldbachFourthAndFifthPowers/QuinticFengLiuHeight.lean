import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticAugmentedValues

noncomputable section
namespace KawadaWooley.QuinticFengLiu
open KawadaWooley.QuinticWeight KawadaWooley.QuinticAugmented

def height (P q t : ℝ) := q*(1+P^5*t)

def renBound (P H : ℝ) := Real.sqrt (P*H)+P^(4/5:ℝ)+P/Real.sqrt H

private theorem sqrt_power {P : ℝ} (hP : 0<P) (a : ℝ) :
    Real.sqrt (P^a)=P^(a/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hP.le];congr 1;ring

/-- In the intermediate range of rational heights, the three terms of Ren's
prime-sum estimate all save P^(1/32). -/
theorem ren_moderate {P H : ℝ} (hP : 1≤P) (h₁ : P^(1/16:ℝ) ≤ H) (h₂ : H≤P^(15/16:ℝ)) :
    renBound P H ≤ 3*P^(31/32:ℝ) := by
  have hp := zero_lt_one.trans_le hP
  have hH := (Real.rpow_pos_of_pos hp (1/16:ℝ)).trans_le h₁
  have hU : P*P^(15/16:ℝ)=P^(31/16:ℝ) := by
    nth_rw 1 [←Real.rpow_one P];rw [←Real.rpow_add hp];norm_num
  have hL : P/Real.sqrt H ≤ P^(31/32:ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hH)).2
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) (Real.rpow_nonneg hp.le (31/32:ℝ))
    rw [sqrt_power hp,←Real.rpow_add hp] at h
    norm_num at h
    exact h
  have hS := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left h₂ hp.le).trans_eq hU)
  rw [sqrt_power hp] at hS
  norm_num at hS
  have hM := Real.rpow_le_rpow_of_exponent_le hP (show (4/5:ℝ)≤31/32 by norm_num)
  unfold renBound
  linarith only [hS,hM,hL]

/-- At small rational height the same estimate has a single reciprocal term.
This includes the region between the logarithmic and power-width major arcs. -/
theorem ren_small {P H : ℝ} (hP : 1≤P) (hH : 0<H) (h : H≤P^(1/16:ℝ)) :
    renBound P H ≤ 3*(P/Real.sqrt H) := by
  have hp := zero_lt_one.trans_le hP
  have hk := Real.sqrt_pos.2 hH
  have hh : H≤Real.sqrt P := by
    rw [Real.sqrt_eq_rpow]
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hP (by norm_num))
  have hA : Real.sqrt (P*H) ≤ P/Real.sqrt H := by
    rw [le_div_iff₀ hk,Real.sqrt_mul hp.le,mul_assoc,Real.mul_self_sqrt hH.le]
    exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg P)).trans_eq (Real.mul_self_sqrt hp.le)
  have hB : P^(4/5:ℝ) ≤ P/Real.sqrt H := by
    apply (le_div_iff₀ hk).2
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.rpow_nonneg hp.le _)).trans
    rw [sqrt_power hp,←Real.rpow_add hp]
    nth_rw 2 [←Real.rpow_one P]
    exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
  unfold renBound
  linarith only [hA,hB]

/-- The weaker three-term estimate delivered by the ordinary two-block
Vaughan dissection at threshold P^(1/16). -/
def weakRen (P H : ℝ) := Real.sqrt (P*H)+P^(31/32:ℝ)+P/Real.sqrt H

theorem weak_moderate {P H : ℝ} (hP : 1≤P) (hl : P^(1/16:ℝ)≤H) (hu : H≤P^(15/16:ℝ)) :
    weakRen P H≤4*P^(31/32:ℝ) := by
  have hh := ren_moderate hP hl hu
  unfold weakRen renBound at *
  linarith only [hh,Real.rpow_nonneg (zero_le_one.trans hP) (4/5:ℝ)]

theorem weak_small {P H : ℝ} (hP : 1≤P) (hH : 0<H) (hu : H≤P^(1/16:ℝ)) :
    weakRen P H≤4*(P/Real.sqrt H) := by
  have hp := zero_lt_one.trans_le hP
  have hh := ren_small hP hH hu
  have hb : P^(31/32:ℝ)≤P/Real.sqrt H := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hH)).mpr
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (Real.rpow_nonneg hp.le _)).trans
    rw [sqrt_power hp,←Real.rpow_add hp,show (31/32:ℝ)+(1/16)/2=1 by norm_num,Real.rpow_one]
  unfold weakRen renBound at *
  linarith only [hh,hb,Real.rpow_nonneg hp.le (4/5:ℝ)]

/-- A narrow rational at the second scale would also be a rational in the
excluded first-scale arcs. The room between 5(1−33/40)+(33/40)/32 and 15/16
is what permits the simultaneous deep prime savings. -/
theorem second_height {P q t : ℝ} (hP : 1≤P) (hq : 0≤q) (_ht : 0≤t)
    (h : height (P^(33/40:ℝ)) q t ≤ (P^(33/40:ℝ))^(1/32:ℝ)) :
    height P q t ≤ P^(15/16:ℝ) := by
  have hp := zero_lt_one.trans_le hP
  let R := P^(7/8:ℝ)
  have hR : 1≤R := Real.one_le_rpow hP (by norm_num)
  have hQ : R*(P^(33/40:ℝ))^5=P^5 := by
    dsimp only [R]
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,←Real.rpow_natCast P 5]
    congr 1
    norm_num
  have hmul : height P q t ≤ R*height (P^(33/40:ℝ)) q t := by
    unfold height
    rw [←hQ]
    nlinarith only [mul_nonneg hq (sub_nonneg.mpr hR)]
  apply hmul.trans ((mul_le_mul_of_nonneg_left h (zero_le_one.trans hR)).trans ?_)
  dsimp only [R]
  rw [←Real.rpow_mul hp.le,←Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)

end KawadaWooley.QuinticFengLiu
