import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.PlateauCosts

open Real Filter
namespace ShortIntervalExceptions
noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- A single positive saving can be fixed before selecting the window.
Here T is log log m, and the plateau slack is (4η/κ) exp(T/2)/sqrt T. -/
theorem choose_saving {κ ω C : ℝ} (hκ : 0 < κ) (hω : ω < 1/2) (hC : 1 ≤ C) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ T : ℝ in atTop, ∀ L : ℝ, 1 ≤ L → Real.log L ≤ Real.exp (ω*T) →
      let S := Real.exp (T/2)/Real.sqrt T
      let A := η*Real.exp (T/2)*Real.sqrt T
      let v := (4*η/κ)*S
      logCost v+rankCost v*(2*Real.log C+6*Real.log L+4*A+2*logCost v) <
        Real.exp T/2-A := by
  let a := (10:ℝ)^56*(1+4/κ)
  have ha : 1 ≤ a := by dsimp [a]; have h := div_pos (by norm_num : (0:ℝ)<4) hκ; linarith
  let η := 1/(100*a^2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    apply (div_le_iff₀ (show 0<100*a^2 by positivity)).mpr
    nlinarith [one_le_pow₀ ha (n := 2)]
  have hedge : a*(12+4*a)*η^2 ≤ 1/4 := by
    dsimp only [η]
    field_simp
    nlinarith [le_self_pow₀ ha (by decide : (4:ℕ)≠0),sq_nonneg a,
      mul_self_le_mul_self (by positivity : 0 ≤ a) (le_self_pow₀ ha (by decide : (2:ℕ)≠0))]
  refine ⟨η,hη,?_⟩
  let B := max 1 (max (1/η) (max (Real.log C/η) (max (1+4/κ) (8*(1+2*a)))))
  filter_upwards [eventually_ge_atTop (max 16 (max (4*Real.log B) (Real.log (1/η)/(1/2-ω))))] with T hT L hL hloc
  dsimp only
  let s := Real.sqrt T
  let E := Real.exp (T/2)
  let S := E/s
  let A := η*E*s
  let v := (4*η/κ)*S
  change logCost v+rankCost v*(2*Real.log C+6*Real.log L+4*A+2*logCost v) < Real.exp T/2-A
  have ht := (le_max_left _ _).trans hT
  have htb := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have htw := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have ht0 : 0<T := by linarith
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : 0<s := by linarith
  have hs2 : s^2=T := Real.sq_sqrt ht0.le
  have hE : 0<E := Real.exp_pos _
  have hS : 0<S := div_pos hE hs0
  have hB1 : 1 ≤ B := le_max_left ..
  have hB := (Real.log_le_iff_le_exp (by linarith : 0<B)).mp (show Real.log B ≤ T/4 by linarith)
  have hsquarter : s ≤ Real.exp (T/4) := by
    have hh : s ≤ T/4 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith,by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht)]⟩
    exact hh.trans (by linarith [Real.add_one_le_exp (T/4)])
  have hsB : B ≤ S := by
    apply (le_div_iff₀ hs0).mpr
    calc
      _ ≤ Real.exp (T/4)*Real.exp (T/4) := mul_le_mul hB hsquarter hs0.le (Real.exp_pos _).le
      _ = E := by rw [← Real.exp_add]; dsimp [E]; congr 1; ring
  have hsE : S ≤ E := (div_le_self hE.le hs)
  have hs1 := hB1.trans hsB
  have h1η : 1 ≤ η*S := by
    have hh : 1/η ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans hsB)
    linarith only [(div_le_iff₀ hη).mp hh]
  have hCη : Real.log C ≤ η*S := by
    have hh : Real.log C/η ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hsB))
    linarith only [(div_le_iff₀ hη).mp hh]
  have hcoef : 1+4/κ ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hsB)))
  have hbig : 8*(1+2*a) ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hsB)))
  have hT1 : 1 ≤ T := by linarith
  have hST : S*T=E*s := by dsimp [S]; rw [← hs2]; field_simp
  have hA : A=η*S*T := by dsimp only [A]; rw [mul_assoc,← hST,mul_assoc]
  have scale : S^2*T=Real.exp T := by
    rw [← hs2,show Real.exp (s^2)=Real.exp T by rw [hs2]]
    dsimp only [S,E]
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hs0.ne'),pow_two,← Real.exp_add]
    congr 1; linarith
  have hA0 : η*S ≤ A := by rw [hA]; exact le_mul_of_one_le_right (by positivity) hT1
  have hw : 1/η ≤ Real.exp ((1/2-ω)*T) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    linarith only [(div_le_iff₀ (show 0<1/2-ω by linarith)).mp htw]
  have hLη : Real.log L ≤ A := by
    have h1 := (div_le_iff₀ hη).mp hw
    have hh := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (ω*T)).le
    have heq : Real.exp ((1/2-ω)*T)*Real.exp (ω*T)=E := by
      rw [← Real.exp_add]; dsimp [E]; congr 1; ring
    dsimp only [A]
    calc
      _ ≤ Real.exp (ω*T) := hloc
      _ ≤ η*E := by rw [← heq]; linarith only [hh]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hs
  have vform : v = (4/κ)*(η*S) := by dsimp [v]; ring
  have hlin : 1+v ≤ (1+4/κ)*(η*S) := by rw [vform]; linarith
  have hz : 1+v ≤ Real.exp T := calc
    _ ≤ (1+4/κ)*(η*S) := hlin
    _ ≤ E*E := mul_le_mul (hcoef.trans hsE) ((mul_le_of_le_one_left hS.le hη1).trans hsE)
      (by positivity) hE.le
    _ = _ := by dsimp [E]; rw [← Real.exp_add]; congr 1; linarith
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hlog : Real.log (1+v) ≤ T := (Real.log_le_iff_le_exp (by linarith)).mpr hz
  have hR : rankCost v ≤ a*η*S := by
    unfold rankCost
    dsimp only [a]
    linarith only [mul_le_mul_of_nonneg_left hlin (by norm_num : (0:ℝ) ≤ 10^56)]
  have hW : logCost v ≤ 2*a*A := by
    have hh := mul_le_mul hR (show 1+Real.log (1+v) ≤ 2*T by linarith)
      (show 0 ≤ 1+Real.log (1+v) by linarith [Real.log_nonneg (show 1 ≤ 1+v by linarith)]) (by positivity)
    rw [hA]; unfold logCost; linarith only [hh]
  have hprod := mul_le_mul hR (show 2*Real.log C+6*Real.log L+4*A+2*logCost v ≤ (12+4*a)*A by
    linarith only [hCη,hA0,hLη,hW]) (by
    have hW0 : 0 ≤ logCost v := by
      unfold logCost rankCost; have hh := Real.log_nonneg (show 1 ≤ 1+v by linarith only [hv]); positivity
    have hc0 := Real.log_nonneg hC
    have hl0 := Real.log_nonneg hL
    positivity) (by positivity)
  have hquad : a*η*S*((12+4*a)*A) ≤ Real.exp T/4 := by
    rw [hA,← scale]
    linarith only [mul_le_mul_of_nonneg_right hedge (mul_nonneg (sq_nonneg S) ht0.le)]
  have hsmall : (1+2*a)*A ≤ Real.exp T/8 := by
    rw [hA,← scale]
    have hh := mul_le_mul_of_nonneg_right hbig (mul_nonneg hS.le ht0.le)
    have hl := mul_le_mul_of_nonneg_left hη1 (show 0 ≤ (1+2*a)*S*T by positivity)
    nlinarith only [hh,hl]
  linarith only [hprod,hquad,hW,hsmall,Real.exp_pos T]

end
end ShortIntervalExceptions
