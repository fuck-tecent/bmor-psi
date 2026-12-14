import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeilMain

section
namespace DiAdditiveResearch
noncomputable section

theorem harmonic_floor_reciprocal {y : ℝ} (hy : 1 ≤ y) :
    |(harmonic ⌊y⌋₊ : ℝ) - (Real.log y+Real.eulerMascheroniConstant)| ≤ 2/y := by
  let n := ⌊y⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hy
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hy0 : 0 < y := by linarith
  have hlow := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hupp := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  simp only [Real.eulerMascheroniSeq,Real.eulerMascheroniSeq',hn.ne',↓reduceIte] at hlow hupp
  have hlo : (n:ℝ) ≤ y := Nat.floor_le hy0.le
  have hhi : y < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hlog : Real.log ((n:ℝ)+1)-Real.log n ≤ 1/(n:ℝ) := by
    rw [← Real.log_div (by positivity) hn0.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans_eq
    field_simp; ring
  have hh : |(harmonic n:ℝ)-(Real.log y+Real.eulerMascheroniConstant)| ≤ 1/(n:ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [hlow,hupp,hlog,Real.log_le_log hn0 hlo,Real.log_le_log hy0 hhi.le]
  exact hh.trans ((div_le_div_iff₀ hn0 hy0).mpr (by linarith))

/-- This exponent converts the two square-root divisor scales into a
one-third pointwise error and still permits absolute Möbius summation. -/
theorem harmonic_floor_two_thirds {y : ℝ} (hy : 0 < y) :
    |(harmonic ⌊y⌋₊ : ℝ)-(Real.log y+Real.eulerMascheroniConstant)| ≤ 3*y^(-(2/3:ℝ)) := by
  by_cases h : 1 ≤ y
  · have hh := harmonic_floor_reciprocal h
    have he := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (-1:ℝ) ≤ -(2/3:ℝ))
    rw [Real.rpow_neg_one] at he
    exact hh.trans (by rw [div_eq_mul_inv]; nlinarith [Real.rpow_nonneg hy.le (-(2/3:ℝ))])
  · have hy' := lt_of_not_ge h
    rw [Nat.floor_eq_zero.mpr hy',harmonic_zero,Rat.cast_zero,zero_sub,abs_neg]
    have hlog : Real.log y ≤ 0 := Real.log_nonpos hy.le hy'.le
    have hpow : 1 ≤ y^(-(2/3:ℝ)) := by
      rw [Real.rpow_neg hy.le,one_le_inv₀ (Real.rpow_pos_of_pos hy _)]
      exact Real.rpow_le_one hy.le hy'.le (by norm_num)
    have he := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy (-(2/3:ℝ)))
    rw [Real.log_rpow hy] at he
    rw [abs_le]
    constructor <;> linarith [Real.one_half_lt_eulerMascheroniConstant,Real.eulerMascheroniConstant_lt_two_thirds]
end
end DiAdditiveResearch
end

section
/- The cutoff, integral representation and Euler constant come from the verified
ShiftedDivisorWeilMain module. The floor error below uses the exponent 2/3. -/
open private HeathBrown1979.wmSH HeathBrown1979.wmSmear HeathBrown1979.wmRho
  HeathBrown1979.wmSH_eq_smear HeathBrown1979.wmSmear_eq HeathBrown1979.wmSmear_int
  HeathBrown1979.wmRho_affine HeathBrown1979.wmRho_cont HeathBrown1979.wmL HeathBrown1979.wmL_eq
  from Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeilMain

namespace DiAdditiveResearch
open Real MeasureTheory Set HeathBrown1979
noncomputable section

set_option maxHeartbeats 700000 in
theorem smoothed_harmonic_two_thirds :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 0 < X →
      |HeathBrown1979.wmSH X-(Real.log X+Real.eulerMascheroniConstant)| ≤ B*X^(-(2/3:ℝ)) := by
  obtain ⟨D,hD,hDb⟩ := w0_iteratedDeriv_bound 1
  let E := Real.exp (1:ℝ)
  refine ⟨3*D*E,by dsimp [E]; positivity,?_⟩
  intro X hX
  let c := Real.log X+Real.eulerMascheroniConstant
  have hcomp : HeathBrown1979.wmSH X-c = ∫ s in (-1/2:ℝ)..(1/2:ℝ), HeathBrown1979.wmSmear X s-HeathBrown1979.wmRho s*(c+s/2) := by
    rw [intervalIntegral.integral_sub (g:=fun s => HeathBrown1979.wmRho s*(c+s/2)) (HeathBrown1979.wmSmear_int X)
      ((HeathBrown1979.wmRho_cont.mul (continuous_const.add (continuous_id.div_const 2))).intervalIntegrable _ _),
      ← HeathBrown1979.wmSH_eq_smear,HeathBrown1979.wmRho_affine]
  change |HeathBrown1979.wmSH X-c| ≤ _
  rw [hcomp,← Real.norm_eq_abs]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(-1/2:ℝ)) (b:=(1/2:ℝ)) (C:=(3*D*E)*X^(-(2/3:ℝ)))
    (f:=fun s => HeathBrown1979.wmSmear X s-HeathBrown1979.wmRho s*(c+s/2)) (by
      intro s hs
      rw [Set.uIoc_of_le (by norm_num)] at hs
      rw [HeathBrown1979.wmSmear_eq hX ⟨hs.1.le,hs.2⟩,← mul_sub,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      have hA : |HeathBrown1979.wmRho s| ≤ D := by simpa [HeathBrown1979.wmRho,iteratedDeriv_one] using hDb s
      have hB := harmonic_floor_two_thirds (mul_pos hX (Real.exp_pos (s/2)))
      rw [Real.log_mul hX.ne' (Real.exp_pos _).ne',Real.log_exp,
        Real.mul_rpow hX.le (Real.exp_pos _).le,← Real.exp_mul] at hB
      have he : Real.exp ((s/2)*(-(2/3:ℝ))) ≤ E := by
        apply Real.exp_le_exp.mpr; linarith [hs.1]
      have hc : c+s/2 = Real.log X+s/2+Real.eulerMascheroniConstant := by dsimp [c]; ring
      rw [hc]
      refine (mul_le_mul hA hB (abs_nonneg _) hD.le).trans ?_
      calc _ ≤ D*(3*(X^(-(2/3:ℝ))*E)) := by gcongr
           _ = _ := by ring)
  norm_num at H ⊢
  exact H

set_option maxHeartbeats 700000 in
theorem smoothed_harmonic_scale {B x M : ℝ} {g d : ℕ} (hM : 0 < M) (hx : M/2 ≤ x)
    (hg : 0 < g) (hd : 0 < d) (hB : 0 ≤ B)
    (H : ∀ X : ℝ, 0 < X → |HeathBrown1979.wmSH X-(Real.log X+Real.eulerMascheroniConstant)| ≤ B*X^(-(2/3:ℝ))) :
    |HeathBrown1979.wmSH (Real.sqrt x/((g:ℝ)*d))-HeathBrown1979.wmL x g d| ≤
      2*B*M^(-(1/3:ℝ))*(g:ℝ)^(2/3:ℝ)*(d:ℝ)^(2/3:ℝ) := by
  have hx0 : 0 < x := by linarith
  have hh := H (Real.sqrt x/((g:ℝ)*d)) (by positivity)
  rw [HeathBrown1979.wmL_eq hx0 hg hd] at hh
  refine hh.trans ?_
  have hscale : x^(-(1/3:ℝ)) ≤ 2*M^(-(1/3:ℝ)) := by
    have h := Real.rpow_le_rpow hM.le (by linarith : M ≤ 2*x) (by norm_num : (0:ℝ)≤1/3)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx0.le] at h
    have h2 : (2:ℝ)^(1/3:ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/3:ℝ) ≤ 1)
    have hl := h.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _))
    rw [Real.rpow_neg hx0.le,Real.rpow_neg hM.le,← one_div,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    simpa using hl
  have he : (Real.sqrt x/((g:ℝ)*d))^(-(2/3:ℝ)) =
      x^(-(1/3:ℝ))*(g:ℝ)^(2/3:ℝ)*(d:ℝ)^(2/3:ℝ) := by
    rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul hx0.le,
       Real.rpow_neg (by positivity : 0 ≤ (g:ℝ)*d),div_inv_eq_mul,
       Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    norm_num; ring
  rw [he]
  calc _ ≤ B*(2*M^(-(1/3:ℝ))*(g:ℝ)^(2/3:ℝ)*(d:ℝ)^(2/3:ℝ)) := by gcongr
       _ = _ := by ring
end
end DiAdditiveResearch
end

section
/- Adapted from HeathBrown1979RiemannZetaFourthMomentPowerSaving/ShiftedDivisorWeilMain.lean,
Goldbach-Proofs, commit af7ca74cd, licensed under Apache-2.0. The change uses
the 2/3 smoothed harmonic bound at both square-root scales. The Möbius
majorant becomes d^(-13/12), so the sum remains absolutely convergent. -/
open private HeathBrown1979.wmCis_smooth
  HeathBrown1979.wmDensity
  HeathBrown1979.wmDensity_cont
  HeathBrown1979.wmDensity_eq
  HeathBrown1979.wmL
  HeathBrown1979.wmLogBound
  HeathBrown1979.wmMT
  HeathBrown1979.wmMT_series
  HeathBrown1979.wmMainReal
  HeathBrown1979.wmMainReal_cont
  HeathBrown1979.wmMainReal_eq
  HeathBrown1979.wmMu
  HeathBrown1979.wmPolynomial
  HeathBrown1979.wmPolynomial_cast
  HeathBrown1979.wmSH
  HeathBrown1979.wmSH_bound
  HeathBrown1979.wmST
  HeathBrown1979.wmST_finite
  HeathBrown1979.wmSqrt_le
  HeathBrown1979.wmZero_integral
  from Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeilMain
namespace DiAdditiveResearch
open Real MeasureTheory Set Filter HeathBrown1979
open scoped BigOperators Topology ContDiff FourierTransform
noncomputable section

set_option maxHeartbeats 1500000 in
private lemma log_shift_third {x M : ℝ} {h : ℕ} (hM : 1 ≤ M) (hx : M/2 ≤ x)
    (hh : (h:ℝ) ≤ M^(1/3:ℝ)) (g d : ℕ) :
    |HeathBrown1979.wmL (x+h) g d - HeathBrown1979.wmL x g d| ≤ M^(-(1/3:ℝ)) := by
  have hM0 := zero_lt_one.trans_le hM
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x+h := by positivity
  have hl := Real.log_le_log hx0 (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) h))
  rw [HeathBrown1979.wmL,HeathBrown1979.wmL,show Real.log (x+h)/2 + Real.eulerMascheroniConstant - Real.log (g:ℝ) - Real.log (d:ℝ) -
        (Real.log x/2 + Real.eulerMascheroniConstant - Real.log (g:ℝ) - Real.log (d:ℝ)) =
        (Real.log (x+h) - Real.log x)/2 by ring,abs_of_nonneg (by linarith),
      ← Real.log_div hxh.ne' hx0.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hxh hx0)
  calc Real.log ((x+h)/x)/2 ≤ (h:ℝ)/(2*x) := by
          refine (div_le_div_of_nonneg_right hlog (by norm_num)).trans_eq ?_
          field_simp; ring
    _ ≤ (h:ℝ)/M := by gcongr; linarith
    _ ≤ M^(1/3:ℝ)/M := div_le_div_of_nonneg_right hh hM0.le
    _ = M^(1/3-1:ℝ) := by rw [Real.rpow_sub hM0,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem moebius_density_term :
    ∃ K : ℝ, 0 < K ∧ ∀ {M x : ℝ} {h g d : ℕ},
    4 ≤ M → x ∈ Icc (M/2) (4*M) → (h:ℝ) ≤ M^(1/3:ℝ) → 1 ≤ g → (g:ℝ) ≤ M →
    |HeathBrown1979.wmST x (x+h) g d - HeathBrown1979.wmMT x g d| ≤
      K*(1+Real.log (10*M))*M^(-(1/3:ℝ))*(g:ℝ)^(2/3:ℝ)*(d:ℝ)^(-(13/12:ℝ)) := by
  obtain ⟨B,hB,H⟩ := smoothed_harmonic_two_thirds
  refine ⟨14*(2*B+1),by positivity,?_⟩
  intro M x h g d hM hx hh hg hgM
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hx1 : 1 ≤ x := by linarith [hx.1]
  have hy1 : 1 ≤ x+h := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hg1 : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hY : 1 ≤ 10*M := by linarith
  have hhM : (h:ℝ) ≤ M := hh.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1/3:ℝ) ≤ 1))
  by_cases hd0 : d = 0
  · simp [hd0,HeathBrown1979.wmST,HeathBrown1979.wmMT,Real.zero_rpow (by norm_num : -(13/12:ℝ) ≠ 0)]
  have hd := Nat.pos_of_ne_zero hd0
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hdR : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  let Z := 1+Real.log (10*M)
  let Q := (d:ℝ)^(1/4:ℝ)
  let T := M^(-(1/3:ℝ))*(g:ℝ)^(2/3:ℝ)*(d:ℝ)^(2/3:ℝ)
  let X := Real.sqrt x / ((g:ℝ)*d)
  let Y := Real.sqrt (x+h) / ((g:ℝ)*d)
  let L := HeathBrown1979.wmL x g d
  let V := Z*Q
  let E := (2*B+1)*T
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith only [Real.log_nonneg hY]
  have hQ : 1 ≤ Q := Real.one_le_rpow hd1 (by norm_num)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hE : 0 ≤ E := mul_nonneg (by positivity) hT
  have hV : 0 ≤ V := mul_nonneg (zero_le_one.trans hZ) (zero_le_one.trans hQ)
  have hVZ : Z ≤ V := le_mul_of_one_le_right (zero_le_one.trans hZ) hQ
  have hVQ : Q ≤ V := le_mul_of_one_le_left (zero_le_one.trans hQ) hZ
  have hA : |HeathBrown1979.wmSH X-L| ≤ E := by
    have H' := smoothed_harmonic_scale hM0 hx.1 hg hd hB.le H
    exact H'.trans (by dsimp only [E,T]; nlinarith only [hT])
  have hA' : |HeathBrown1979.wmSH Y-L| ≤ E := by
    have H' := smoothed_harmonic_scale hM0 (by linarith [hx.1,Nat.cast_nonneg (α := ℝ) h] : M/2 ≤ x+h) hg hd hB.le H
    have hs := log_shift_third hM1 hx.1 hh g d
    have ht' : M^(-(1/3:ℝ)) ≤ T := calc
      _ ≤ M^(-(1/3:ℝ))*(g:ℝ)^(2/3:ℝ) := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hg1 (by norm_num))
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd1 (by norm_num))
    refine (abs_sub_le (HeathBrown1979.wmSH Y) (HeathBrown1979.wmL (x+h) g d) L).trans ?_
    exact (add_le_add H' (hs.trans ht')).trans_eq (by dsimp [E,T]; ring)
  have hS : |HeathBrown1979.wmSH Y| ≤ 7*V := by
    have hgd : 1 ≤ (g:ℝ)*d := one_le_mul_of_one_le_of_one_le hg1 hd1
    have hY' : 2*Y ≤ 10*M := by
      have hYx : Y ≤ x+h := (div_le_self (Real.sqrt_nonneg _) hgd).trans (HeathBrown1979.wmSqrt_le hy1)
      linarith [hx.2]
    exact (HeathBrown1979.wmSH_bound hY hY').trans (by dsimp only [Z] at hVZ; linarith only [hVZ,hV])
  have hL : |L| ≤ 7*V := by
    have hxlog := Real.log_le_log (zero_lt_one.trans_le hx1) (by linarith [hx.2] : x ≤ 10*M)
    have hglog := Real.log_le_log (zero_lt_one.trans_le hg1) (by linarith : (g:ℝ) ≤ 10*M)
    have hdlog := Real.log_le_rpow_div hdR.le (by norm_num : (0:ℝ)<1/4)
    have hlow : -(7*V) ≤ L := by
      dsimp only [L,HeathBrown1979.wmL]
      dsimp only [Z] at hVZ
      dsimp only [Q] at hVQ
      linarith only [Real.log_nonneg hx1,Real.one_half_lt_eulerMascheroniConstant,hglog,
        hdlog,hVQ,hVZ,hV]
    refine abs_le.mpr ⟨hlow,?_⟩
    dsimp only [L,HeathBrown1979.wmL]
    dsimp only [Z] at hVZ
    linarith only [hxlog,Real.eulerMascheroniConstant_lt_two_thirds,Real.log_nonneg hg1,
      Real.log_nonneg hd1,hVZ,hV,hZ.trans hVZ]
  have hprod : |HeathBrown1979.wmSH X*HeathBrown1979.wmSH Y-L^2| ≤ 14*E*V := by
    rw [show HeathBrown1979.wmSH X*HeathBrown1979.wmSH Y-L^2 = (HeathBrown1979.wmSH X-L)*HeathBrown1979.wmSH Y+L*(HeathBrown1979.wmSH Y-L) by ring]
    apply (abs_add_le ..).trans; rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hA hS (abs_nonneg _) hE)
      (mul_le_mul hL hA' (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have hmu : |HeathBrown1979.wmMu d| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hpower : (d:ℝ)^(2/3:ℝ)*Q/(d:ℝ)^2 = (d:ℝ)^(-(13/12:ℝ)) := by
    rw [show -(13/12:ℝ) = (2/3+1/4)-2 by norm_num,Real.rpow_sub hdR,Real.rpow_add hdR,Real.rpow_two]
  change |HeathBrown1979.wmMu d/(d:ℝ)^2*HeathBrown1979.wmSH X*HeathBrown1979.wmSH Y - HeathBrown1979.wmMu d/(d:ℝ)^2*L^2| ≤ _
  rw [show HeathBrown1979.wmMu d/(d:ℝ)^2*HeathBrown1979.wmSH X*HeathBrown1979.wmSH Y - HeathBrown1979.wmMu d/(d:ℝ)^2*L^2 =
    (HeathBrown1979.wmMu d/(d:ℝ)^2)*(HeathBrown1979.wmSH X*HeathBrown1979.wmSH Y-L^2) by ring,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  apply (mul_le_mul (div_le_div_of_nonneg_right hmu (sq_nonneg _)) hprod (abs_nonneg _) (by positivity)).trans_eq
  change 1/(d:ℝ)^2*(14*E*V) = 14*(2*B+1)*Z*M^(-(1/3:ℝ))*(g:ℝ)^(2/3:ℝ)*_
  rw [← hpower]
  dsimp only [V,E,T]; ring

set_option maxHeartbeats 1500000 in
theorem poisson_density_third {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M x : ℝ} {h : ℕ}, 4 ≤ M → 1 ≤ h →
      (h:ℝ) ≤ M^(1/3:ℝ) → x ∈ Icc (M/2) (4*M) →
      |HeathBrown1979.wmDensity h M x - HeathBrown1979.wmMainReal h x| ≤ C*M^(-(1/3:ℝ)+δ) := by
  obtain ⟨K,hK,HK⟩ := moebius_density_term
  let e := δ/2
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D,hD,HD⟩ := divisor_card_le_rpow he
  let Zeta := ∑' d : ℕ, (d:ℝ)^(-(13/12:ℝ))
  have hsζ : Summable (fun d : ℕ => (d:ℝ)^(-(13/12:ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
  have hζ : 0 ≤ Zeta := tsum_nonneg fun _ => by positivity
  let C := 4*K*(1+Zeta)*D*(1+1/e)*(10:ℝ)^e
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro M x h hM hh hh' hx
  have hM0 : 0 < M := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hhM : (h:ℝ) ≤ M := hh'.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ M) (by norm_num : (1/3:ℝ) ≤ 1))
  let Z := 1 + Real.log (10*M)
  have hZ : 0 ≤ Z := by dsimp [Z]; linarith only [Real.log_nonneg (by linarith : 1 ≤ 10*M)]
  let B := K*Z*M^(-(1/3:ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have H (g : ℕ) (hg : g ∈ h.divisors) :
      |(g:ℝ)⁻¹*((∑' d : ℕ, HeathBrown1979.wmST x (x+h) g d)-(∑' d : ℕ, HeathBrown1979.wmMT x g d))| ≤ B*Zeta := by
    have hg0 := Nat.pos_of_mem_divisors hg
    have hg1 : 1 ≤ (g:ℝ) := by exact_mod_cast hg0
    have hgM : (g:ℝ) ≤ M := (by exact_mod_cast Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg) : (g:ℝ) ≤ h).trans hhM
    have hst : Summable (HeathBrown1979.wmST x (x+h) g) := summable_of_ne_finset_zero
      (HeathBrown1979.wmST_finite hx0 (by linarith [hx.2,Nat.cast_nonneg (α := ℝ) h] : x ≤ 4*M+h) hg0)
    have hmt := (HeathBrown1979.wmMT_series x g).1
    have hE : |(∑' d : ℕ, HeathBrown1979.wmST x (x+h) g d)-(∑' d : ℕ, HeathBrown1979.wmMT x g d)| ≤ B*(g:ℝ)^(2/3:ℝ)*Zeta := by
      rw [← hst.tsum_sub hmt,← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm (hst.sub hmt).norm).trans ?_
      apply ((hst.sub hmt).norm.tsum_le_tsum (g := fun d : ℕ =>
        B*(g:ℝ)^(2/3:ℝ)*(d:ℝ)^(-(13/12:ℝ))) (fun d => ?_) (hsζ.mul_left _)).trans_eq (tsum_mul_left)
      exact HK hM hx hh' hg0 hgM
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (g:ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans ?_
    have hgR : 0 < (g:ℝ) := Nat.cast_pos.mpr hg0
    calc (g:ℝ)⁻¹*(B*(g:ℝ)^(2/3:ℝ)*Zeta) = (B*Zeta)*((g:ℝ)^(2/3:ℝ)/g) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hB hζ) ((div_le_one hgR).mpr (by simpa using Real.rpow_le_rpow_of_exponent_le hg1 (by norm_num : (2/3:ℝ) ≤ 1)))
  rw [HeathBrown1979.wmDensity_eq hx0 hx.2,HeathBrown1979.wmMainReal_eq hh,← mul_sub,← Finset.sum_sub_distrib,abs_mul]
  simp only [← mul_sub,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have hsum := Finset.abs_sum_le_sum_abs (fun g : ℕ => (g:ℝ)⁻¹ * ((∑' d : ℕ, HeathBrown1979.wmST x (x+h) g d)-
    (∑' d : ℕ, HeathBrown1979.wmMT x g d))) h.divisors
  have hcard : (h.divisors.card:ℝ) ≤ D*M^e := (HD h hh).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hhM he.le) hD.le)
  have hlog : Z ≤ (1+1/e)*(10:ℝ)^e*M^e := by
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 10) hM0.le,mul_assoc] using
      HeathBrown1979.wmLogBound (by linarith : 1 ≤ 10*M) he
  calc _ ≤ 4*∑ g ∈ h.divisors, B*Zeta :=
            mul_le_mul_of_nonneg_left (hsum.trans (Finset.sum_le_sum H)) (by norm_num)
    _ = 4*(h.divisors.card:ℝ)*(K*Z*M^(-(1/3:ℝ))*Zeta) := by simp [B]; ring
    _ ≤ 4*(D*M^e)*(K*((1+1/e)*(10:ℝ)^e*M^e)*M^(-(1/3:ℝ))*(1+Zeta)) := by gcongr; linarith
    _ = _ := by
      dsimp only [C]
      rw [show -(1/3:ℝ)+δ = e+e+(-(1/3:ℝ)) by dsimp [e]; ring,
        Real.rpow_add hM0,Real.rpow_add hM0]; ring

set_option maxHeartbeats 1500000 in
theorem zero_mode_two_thirds (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ} {M γ A : ℝ} {W : ℝ → ℂ},
    1 ≤ h → 4 ≤ M → (h:ℝ) ≤ M^(1/3:ℝ) → 0 ≤ A → ContDiff ℝ 2 W →
    (∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) → (∀ x, ‖W x‖ ≤ A) →
    ‖doublePoissonZeroSum h M γ W - ∫ x in (M/2)..(4*M),
      W x * Complex.exp (((γ/x:ℝ):ℂ)*Complex.I) *
        ((estermannC2 h : ℂ) * (Real.log x)^2 +
          (estermannC1 h : ℂ) * Real.log x + (estermannC0 h : ℂ))‖ ≤
      C*(A*M)*M^(-(1/3:ℝ)+δ) := by
  obtain ⟨K,hK,HK⟩ := poisson_density_third hδ
  refine ⟨4*K,by positivity,?_⟩
  intro h M γ A W hh hM hhM hA hW hs hWb
  have hM0 : 0 < M := by linarith
  have hab : M/2 ≤ 4*M := by linarith
  let F (x : ℝ) := W x * Complex.exp (((γ/x:ℝ):ℂ)*Complex.I)
  have HI (p : ℝ → ℝ) (hp : ∀ x : ℝ, 0 < x → ContinuousAt p x) :
      IntervalIntegrable (fun x => F x * (p x:ℂ)) volume (M/2) (4*M) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    exact (hW.continuous.continuousAt.mul (HeathBrown1979.wmCis_smooth.continuous.continuousAt.comp
      (continuousAt_const.div continuousAt_id hx0.ne'))).mul (Complex.continuous_ofReal.continuousAt.comp (hp x hx0))
  change ‖doublePoissonZeroSum h M γ W - ∫ x in (M/2)..(4*M), F x * HeathBrown1979.wmPolynomial h x‖ ≤ _
  simp_rw [← HeathBrown1979.wmPolynomial_cast]
  rw [HeathBrown1979.wmZero_integral hM0 hW hs]
  change ‖(∫ x in (M/2)..(4*M), F x*(HeathBrown1979.wmDensity h M x:ℂ)) -
    (∫ x in (M/2)..(4*M),F x*(HeathBrown1979.wmMainReal h x:ℂ))‖ ≤ _
  rw [← intervalIntegral.integral_sub (HI _ (fun _ hx => HeathBrown1979.wmDensity_cont h hx)) (HI _ (fun _ hx => HeathBrown1979.wmMainReal_cont h hx))]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := M/2) (b := 4*M) (C := A*(K*M^(-(1/3:ℝ)+δ)))
    (f := fun x => F x*(HeathBrown1979.wmDensity h M x:ℂ)-F x*(HeathBrown1979.wmMainReal h x:ℂ)) (by
      intro x hx; rw [Set.uIoc_of_le hab] at hx
      rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have hF : ‖F x‖ ≤ A := by simpa [F,norm_mul,Complex.norm_exp] using hWb x
      exact mul_le_mul hF (HK hM hh hhM ⟨hx.1.le,hx.2⟩) (abs_nonneg _) hA)
  refine hbd.trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ 4*M-M/2)]
  calc _ ≤ A*(K*M^(-(1/3:ℝ)+δ))*(4*M) := by gcongr; linarith
    _ = _ := by ring
end
end DiAdditiveResearch
end
