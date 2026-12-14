import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowAggregateBand
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSupportTiling
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowWeightedCDF

open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace StepWindowBandUniform
open scoped Classical

open StepWindowAggregateBand StepWindowDyadicAssembly StepWindowDyadicCells
open StepWindowSupportTiling

set_option maxHeartbeats 2500000 in
private theorem scale (X Z R H P D Q U : ℝ)
    (hX : 1 ≤ X) (hZ : 1 ≤ Z) (hR : 0 < R) (hH : 1 ≤ H) (hP : 1 ≤ P)
    (hRlo : X ≤ 64*R) (hRhi : R ≤ 2*X) :
    60*R*(2*(P*Real.sqrt X)^2*(2*H/R) + 4*(D*P*X/Real.sqrt Z)^2*(2*H/R)^2 +
      2*(Q*X)^2/X^3) + 2*R*U^2 ≤
      100000*(1+Q^2+U^2)*P^2*X*H + 100000*D^2*P^2*X*(H^2/Z) := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hz : 0 < Z := zero_lt_one.trans_le hZ
  have hP2 : 1 ≤ P^2 := one_le_pow₀ hP
  have h :
    60*R*(2*(P*Real.sqrt X)^2*(2*H/R) + 4*(D*P*X/Real.sqrt Z)^2*(2*H/R)^2 +
      2*(Q*X)^2/X^3) + 2*R*U^2 =
      240*P^2*X*H + 960*D^2*P^2*X^2*H^2/(Z*R) + 120*Q^2*R/X + 2*R*U^2 := by
      rw [mul_pow, Real.sq_sqrt hx.le, div_pow, Real.sq_sqrt hz.le]
      field_simp [hx.ne',hz.ne',hR.ne']
      <;> ring
  rw [h]
  have hb : X/R ≤ 64 := (div_le_iff₀ hR).mpr hRlo
  have hT2 : 960*D^2*P^2*X^2*H^2/(Z*R) ≤ 61440*D^2*P^2*X*(H^2/Z) := by
    have he : 960*D^2*P^2*X^2*H^2/(Z*R) =
        (960*D^2*P^2*X*(H^2/Z))*(X/R) := by ring
    rw [he]
    calc
      _ ≤ (960*D^2*P^2*X*(H^2/Z))*64 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have hT3 : 120*Q^2*R/X ≤ 240*Q^2*P^2*X*H := by
    have hh : R/X ≤ 2 := (div_le_iff₀ hx).mpr hRhi
    have hp : 1 ≤ P^2*X*H := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hP2 hX) hH
    calc
      _ = (120*Q^2)*(R/X) := by ring
      _ ≤ (120*Q^2)*2 := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ (120*Q^2)*2*(P^2*X*H) := le_mul_of_one_le_right (by positivity) hp
      _ = _ := by ring
  have hT4 : 2*R*U^2 ≤ 4*U^2*P^2*X*H := by
    have hp : 1 ≤ P^2*H := one_le_mul_of_one_le_of_one_le hP2 hH
    calc
      _ = (2*U^2)*R := by ring
      _ ≤ (2*U^2)*(2*X) := mul_le_mul_of_nonneg_left hRhi (by positivity)
      _ ≤ (2*U^2)*(2*X)*(P^2*H) := le_mul_of_one_le_right (by positivity) hp
      _ = _ := by ring
  refine (add_le_add (add_le_add (add_le_add le_rfl hT2) hT3) hT4).trans ?_
  have h1 : 0 ≤ P^2*X*H := by positivity
  have h2 : 0 ≤ P^2*X*(H^2/Z) := by positivity
  have h3 : 0 ≤ D^2*(P^2*X*(H^2/Z)) := by positivity
  have h4 : 0 ≤ Q^2*(P^2*X*H) := by positivity
  have h5 : 0 ≤ U^2*(P^2*X*H) := by positivity
  have h6 : 0 ≤ D^2*(P^2*X*H) := by positivity
  have h7 : 0 ≤ Q^2*(P^2*X*(H^2/Z)) := by positivity
  have h8 : 0 ≤ U^2*(P^2*X*(H^2/Z)) := by positivity
  nlinarith only [h1,h2,h3,h4,h5,h6,h7,h8]

set_option maxHeartbeats 2500000 in
theorem band_uniform (hGRH : StepWindowPrimeBlock.GRH) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (X Z : ℝ)
      (l u : Fin (k+1) → ℝ) (R h : ℕ), 2 ≤ X → 2 ≤ Z → Z ≤ X → (d : ℝ) ≤ X →
        0 < R → 0 < h → h ≤ R → X ≤ 64*(R : ℝ) → (R : ℝ) ≤ 2*X →
        let f := extendedCDF k d χ Z X l u
        (∑ i ∈ Finset.range R, ‖f ((R+i+h : ℕ) : ℝ)-f ((R+i : ℕ) : ℝ)‖^2) ≤
        C*X*(1+Real.log (2*X))^(8*(k+1))*((h : ℝ)+(if χ = 1 then (h : ℝ)^2/Z else 0)) := by
  obtain ⟨C,hC,hband⟩ := grh_global_band hGRH
  intro k
  let J : ℝ := 1+(Real.log 2)⁻¹
  let D : ℝ := (2 : ℝ)^(k+1)-1
  let G : ℝ := 12/Real.log 2
  let Q : ℝ := 3^(k+1)+G^(k+1)
  let U : ℝ := 2/Real.log 2
  let B := 100000*(1+D^2+Q^2+U^2)
  let K := B*(J^(k+1))^2*(C^(k+1))^2
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hJ : 0 < J := by dsimp [J]; positivity
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨K, by dsimp [K]; positivity,?_⟩
  intro d _ χ X Z l u R h hX hZ hZX hd hR hh hhR hRlo hRhi f
  let L := 1+Real.log (2*X)
  let P := (C*L^3)^(k+1)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP : 1 ≤ P := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL))
  have hR0 : (0 : ℝ)<R := by exact_mod_cast hR
  have hh1 : (1 : ℝ)≤h := by exact_mod_cast hh
  have hCells0 : 0 ≤ ((cells Z X l u).card : ℝ) := Nat.cast_nonneg _
  have hCells : ((cells Z X l u).card : ℝ) ≤ (J*L)^(k+1) := by
    have hCount : ((cells Z X l u).card : ℝ) ≤ (((index Z X : ℕ):ℝ)+1)^(k+1) := by
      exact_mod_cast (count_bound Z X l u)
    refine hCount.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have hI := log_index_bound (show 1 ≤ Z by linarith) hZX
    have hLL : Real.log X ≤ L := by
      have hh' := Real.log_le_log (by linarith : 0 < X) (by linarith : X ≤ 2*X)
      dsimp [L]
      linarith
    calc
      _ ≤ Real.log X/Real.log 2+1 := add_le_add hI le_rfl
      _ ≤ L/Real.log 2+L := add_le_add (div_le_div_of_nonneg_right hLL hlog2.le) hL
      _ = _ := by dsimp [J]; ring
  have hz0 : 0 < Z := by linarith
  let V := (h : ℝ)+(if χ = 1 then (h : ℝ)^2/Z else 0)
  let D' := if χ = 1 then D else 0
  have hV0 : 0 ≤ V := by
    dsimp only [V]
    split_ifs <;> positivity
  have hrest : 0 ≤ B*P^2*X*V := by positivity
  refine (hband k d χ X Z l u R h hX hZ hd hR hh hhR).trans ?_
  have hs := scale X Z R h P D' Q U (by linarith) (by linarith) hR0 hh1 hP hRlo hRhi
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
  have hb : 100000*(1+Q^2+U^2)*P^2*X*(h : ℝ) +
      100000*D'^2*P^2*X*((h : ℝ)^2/Z) ≤ B*P^2*X*V := by
    by_cases hc : χ = 1
    · simp only [D',V,ite_eq_left hc]
      dsimp only [B]
      have h1 : 0 ≤ D^2*P^2*X*(h : ℝ) := by positivity
      have h2 : 0 ≤ P^2*X*((h : ℝ)^2/Z) := by positivity
      have h3 : 0 ≤ Q^2*P^2*X*((h : ℝ)^2/Z) := by positivity
      have h4 : 0 ≤ U^2*P^2*X*((h : ℝ)^2/Z) := by positivity
      nlinarith only [h1,h2,h3,h4]
    · simp only [D',V,ite_eq_right hc,zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero,zero_mul,add_zero]
      dsimp only [B]
      have h1 : 0 ≤ D^2*P^2*X*(h : ℝ) := by positivity
      nlinarith only [h1]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCells0 hCells 2) hrest).trans_eq ?_
  dsimp [K,P]
  change _ = B*(J^(k+1))^2*(C^(k+1))^2*X*L^(8*(k+1))*V
  rw [mul_pow J, mul_pow C]
  simp only [mul_pow, ← pow_mul]
  rw [show 8*(k+1)=(k+1)*2+3*(k+1)*2 by omega, pow_add]
  ring

end StepWindowBandUniform
end
