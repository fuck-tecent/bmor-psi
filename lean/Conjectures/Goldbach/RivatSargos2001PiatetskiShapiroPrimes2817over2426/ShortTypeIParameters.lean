import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ShortTypeIReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choice and size of the actual section 7 parameters. -/
namespace RivatSargos2001
open Filter Finset
noncomputable section

private def logBudget (X : ℝ) := 20+(20+4/Real.log 2)*Real.log X

private theorem logBudget_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, logBudget X ≤ X^ε := by
  have hu : 0 < 20+4/Real.log 2 := by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  have hl := (isLittleO_log_rpow_atTop hε).bound (show 0 < 1/(2*(20+4/Real.log 2)) by positivity)
  filter_upwards [hl,(tendsto_rpow_atTop hε).eventually_ge_atTop 40,eventually_ge_atTop (1:ℝ)] with X hlog hpow hX
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hX),abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hX) _)] at hlog
  dsimp only [logBudget]
  have h := mul_le_mul_of_nonneg_left hlog hu.le
  have he : (20+4/Real.log 2)*(1/(2*(20+4/Real.log 2))*X^ε)=X^ε/2 := by field_simp
  rw [he] at h
  linarith only [h,hpow]

private theorem logBudget_caps {X : ℝ} {H N : ℕ} (hx : 1 ≤ X) (hH : 1 ≤ H) (hN : 1 ≤ N)
    (hh : (H:ℝ) ≤ X) (hn : (N:ℝ) ≤ X) :
    logWidth H N ≤ logBudget X ∧ 1+Real.log (2+2*X^2) ≤ logBudget X ∧
      2+Real.log ((2*N+1:ℕ):ℝ) ≤ logBudget X ∧ 1+2*Real.log X/Real.log 2 ≤ logBudget X := by
  have hx0 := zero_lt_one.trans_le hx
  have hlog := Real.log_nonneg hx
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h3 : Real.log 3 ≤ 2 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))]
  have h4 : Real.log 4 ≤ 3 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))]
  have h2u : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hh0 : 0 < (H:ℝ) := by exact_mod_cast hH
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have ha := Real.log_le_log (show 0 < 2*(H:ℝ) by positivity) (show 2*(H:ℝ) ≤ 2*X by linarith)
  have hb := Real.log_le_log (show 0 < 2*(N:ℝ) by positivity) (show 2*(N:ℝ) ≤ 2*X by linarith)
  rw [Real.log_mul (by norm_num) hx0.ne'] at ha hb
  have hc := Real.log_le_log (show 0 < 2+2*X^2 by positivity) (show 2+2*X^2 ≤ 4*X^2 by linarith only [one_le_pow₀ hx (n := 2)])
  rw [Real.log_mul (by norm_num) (pow_pos hx0 2).ne',Real.log_pow] at hc
  have hd := Real.log_le_log (show 0 < 2*(N:ℝ)+1 by positivity) (show 2*(N:ℝ)+1 ≤ 3*X by linarith)
  rw [Real.log_mul (by norm_num) hx0.ne'] at hd
  dsimp only [logWidth,logBudget]
  push_cast at *
  have hdiv : 0 ≤ Real.log X/Real.log 2 := by positivity
  simp only [div_eq_mul_inv] at hdiv ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hc,hd,h2u,h3,h4,hdiv,hlog]

private theorem positive_band_number {X δ g : ℝ} {N H : ℕ} (hx : 1 ≤ X) (_hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hH : 1 ≤ H) (hN : 1 ≤ N) (hh : (H:ℝ) ≤ X) (hn : (N:ℝ) ≤ X) :
    ∃ J : ℕ, δ*((H:ℝ)*(N:ℝ)^g) ≤ diagonalWidth g H N*2^J ∧
      (J:ℝ) ≤ 1+2*Real.log X/Real.log 2 := by
  have hx0 := zero_lt_one.trans_le hx
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh0 : 0 < (H:ℝ) := by exact_mod_cast hH
  have hL := rs_logWidth_one hH hN
  have hpow : (N:ℝ)^g=(N:ℝ)^(g-1)*N := by rw [Real.rpow_sub hn0,Real.rpow_one,div_mul_cancel₀ _ hn0.ne']
  have hW : δ*((H:ℝ)*(N:ℝ)^g) ≤ diagonalWidth g H N*X^2 := by
    rw [hpow]
    dsimp only [diagonalWidth]
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul hh hn hn0.le hx0.le) (Real.rpow_nonneg hn0.le (g-1))
    have h₂ := mul_le_mul_of_nonneg_right hδ1 (show 0 ≤ (H:ℝ)*((N:ℝ)^(g-1)*N) by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hL (show 0 ≤ (N:ℝ)^(g-1)*X^2 by positivity)
    linarith only [h₁,h₂,h₃]
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near (one_le_pow₀ hx (n := 2)) (show (1:ℝ)<2 by norm_num)
  refine ⟨j+1,hW.trans (mul_le_mul_of_nonneg_left hhi.le (by dsimp [diagonalWidth]; positivity)),?_⟩
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^j) hlo
  rw [Real.log_pow,Real.log_pow] at hl
  push_cast at hl ⊢
  linarith only [(le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hl]

/-- Choose the paper's tent width. In large occupied bands the two conditions
needed by the denominator averaging estimate hold uniformly at sufficiently
large X, including fixed constants on the scale of the original rank split. -/
theorem rs_short_parameter_choice {g η κ : ℝ} (hg : 2426/2817 < g) (hg1 : g ≤ 9/10)
    (hκ : 0 < κ) (hη : 3*κ < η) (hk : κ ≤ (g-2426/2817)/10000) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {M N H : ℕ}, 1 ≤ M → 1 ≤ N → 1 ≤ H → X=(M:ℝ)*N →
      X^(2*(1-g+η)) ≤ N → (H:ℝ) ≤ X^(1-g+κ) →
      let δ := rsTentWidth X κ H N
      let D := diagonalWidth g H N
      let L := logWidth H N
      let W := δ*((H:ℝ)*(N:ℝ)^g)
      δ ≤ 1/8 ∧ 264*δ < ε ∧ δ ≤ ((H:ℝ)/N)*X^(5*κ) ∧
      65/ε ≤ X^(2*(η-κ)) ∧ L ≤ X^(κ/8) ∧
      1+Real.log (2+2*X^2) ≤ X^(κ/8) ∧ 2+Real.log ((2*N+1:ℕ):ℝ) ≤ X^(κ/8) ∧
      ∃ J : ℕ, W ≤ D*2^J ∧ (J:ℝ) ≤ X^(κ/8) := by
  have hκ8 : 0 < κ/8 := by positivity
  have hneg : 0 < 1-g+2*η-6*κ := by linarith only [hg1,hη]
  have hlim := tendsto_rpow_atTop hneg
  have hden := tendsto_rpow_atTop (show 0 < 2*(η-κ) by linarith only [hη,hκ])
  filter_upwards [eventually_ge_atTop (1:ℝ),logBudget_eventually hκ8,
    hlim.eventually_ge_atTop (8:ℝ),hlim.eventually_gt_atTop (264/ε),hden.eventually_ge_atTop (65/ε)] with X hx hlog h8 heps hden'
  intro M N H hM hN hH hX hn hh δ D L W
  have hx0 := zero_lt_one.trans_le hx
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hh1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hh0 := zero_lt_one.trans_le hh1
  have hn0 := zero_lt_one.trans_le hn1
  have hhX : (H:ℝ) ≤ X := by
    apply hh.trans
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show 1-g+κ ≤ 1 by linarith only [hg,hk])
  have hnX : (N:ℝ) ≤ X := hX ▸ le_mul_of_one_le_left hn0.le hm1
  obtain ⟨hL,hV,hQ,hJ⟩ := logBudget_caps hx hH hN hhX hnX
  have hL' := hL.trans hlog
  have hd : 0 < δ := by
    have h := rs_logWidth_one hH hN
    dsimp [δ,rsTentWidth]
    positivity
  have hu : δ ≤ ((H:ℝ)/N)*X^(5*κ) := by
    dsimp only [δ,rsTentWidth]
    have hlog' := hL'.trans (Real.rpow_le_rpow_of_exponent_le hx (show κ/8 ≤ κ by linarith))
    calc
      _ ≤ X^(4*κ)*X^κ*(H:ℝ)/N := by gcongr
      _ = _ := by rw [←Real.rpow_add hx0,show 4*κ+κ=5*κ by ring]; ring
  have hscale : δ ≤ 1/X^(1-g+2*η-6*κ) := by
    apply hu.trans
    calc
      _ ≤ (X^(1-g+κ)/X^(2*(1-g+η)))*X^(5*κ) := by gcongr
      _ = _ := by
        rw [←Real.rpow_sub hx0,←Real.rpow_add hx0,show (1-g+κ)-2*(1-g+η)+5*κ=-(1-g+2*η-6*κ) by ring,
          Real.rpow_neg hx0.le,one_div]
  have hxpos := Real.rpow_pos_of_pos hx0 (1-g+2*η-6*κ)
  have hd8 := hscale.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) h8)
  have hδε : 264*δ < ε := by
    have h := (div_lt_iff₀ he).mp heps
    have h' := (le_div_iff₀ hxpos).mp hscale
    have hc : 264*(1/X^(1-g+2*η-6*κ))<ε := by rw [mul_one_div]; exact (div_lt_iff₀ hxpos).mpr (by linarith only [h])
    linarith only [hc,mul_le_mul_of_nonneg_left hscale (by norm_num : (0:ℝ) ≤ 264)]
  obtain ⟨J,hcover,hJ'⟩ := positive_band_number (g := g) hx hd (hd8.trans (by norm_num)) hH hN hhX hnX
  exact ⟨hd8,hδε,hu,hden',hL',hV.trans hlog,hQ.trans hlog,J,hcover,hJ'.trans (hJ.trans hlog)⟩

end
end RivatSargos2001
