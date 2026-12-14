import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Scales
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Replacement
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.LinearEstimate
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Arcs
import Conjectures.Goldbach.MontgomeryVaughan1975TruncatedSingularSeriesTail

open Filter Finset MeasureTheory
open scoped Classical

noncomputable section

namespace YuAlmostEqual

private theorem curvature_budget {x u q d β : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u)
    (huhi : u ≤ x^windowExponent) (hq : 1 ≤ q) (hqhi : q ≤ x^(1/10:ℝ))
    (hd : x^(1/10:ℝ) ≤ d) (hβ : |β| ≤ 1/(q*d)) :
    Real.sqrt (q*x)*(1+ |β| *u^2/x)+u^2/x ≤ 3*x^(11/20:ℝ) := by
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < q := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hroot : Real.sqrt (q*x) ≤ x^(11/20:ℝ) := by
    calc
      _ ≤ Real.sqrt (x^(1/10:ℝ)*x) := Real.sqrt_le_sqrt (by gcongr)
      _ = Real.sqrt (x^(1/10:ℝ)*x^(1:ℝ)) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
        norm_num
  have hqs : Real.sqrt (q*x) ≤ q*Real.sqrt x := by
    rw [Real.sqrt_mul hq0.le]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_self_iff.mpr (Or.inr hq)
  have hb := (le_div_iff₀ (mul_pos hq0 hd0)).mp hβ
  have hbd : q*|β| ≤ 1/d := (le_div_iff₀ hd0).mpr (by nlinarith)
  have hsq : u^2 ≤ x^(2*windowExponent) := by
    convert pow_le_pow_left₀ hu huhi 2 using 1
    simpa only [Nat.cast_ofNat, mul_comm] using Real.rpow_mul_natCast hx0.le windowExponent 2
  have hcurv : Real.sqrt (q*x) * (|β| * u^2/x) ≤ x^(11/20:ℝ) := by
    calc
      _ ≤ (q*Real.sqrt x)*(|β| *u^2/x) := by gcongr
      _ = (q*|β|)*Real.sqrt x*u^2/x := by ring
      _ ≤ (1/d)*Real.sqrt x*x^(2*windowExponent)/x := by gcongr
      _ ≤ (1/x^(1/10:ℝ))*Real.sqrt x*x^(2*windowExponent)/x := by gcongr
      _ = x^(8/15:ℝ) := by
        rw [one_div, ← Real.rpow_neg hx0.le, Real.sqrt_eq_rpow,
          ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_sub_one hx0.ne']
        norm_num [windowExponent]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hu2 : u^2/x ≤ x^(11/20:ℝ) := by
    calc
      _ ≤ x^(2*windowExponent)/x := by gcongr
      _ = x^(2/15:ℝ) := by rw [← Real.rpow_sub_one hx0.ne']; norm_num [windowExponent]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  rw [mul_add, mul_one]
  linarith

theorem log_ge_one {N : ℕ} (hN : 4 ≤ N) : 1 ≤ Real.log (N:ℝ) := by
  have h := Real.log_le_log (Real.exp_pos 1)
    (show Real.exp 1 ≤ (N:ℝ) by linarith [Real.exp_one_lt_d9, (show (4:ℝ) ≤ N by exact_mod_cast hN)])
  rwa [Real.log_exp] at h

theorem eventually_linear_budget :
    ∀ᶠ N : ℕ in atTop, ∀ (U q : ℕ) (a : ℤ) (β : ℝ), 1 ≤ U → 4*U ≤ N →
      (U:ℝ) ≤ (N:ℝ)^windowExponent → 1 ≤ q → q ≤ dirichletLimit N → 2*q ≤ N →
      Nat.Coprime a.natAbs q → |β| ≤ 1/((q:ℝ)*(dirichletLimit N+1:ℝ)) →
      ‖primeSum (N-U) (N+U) ((a:ℝ)/q+β) -
        ramanujanFactor q * integralModel (N-U) (N+U) β / (Real.log (N:ℝ):ℂ)‖ ≤
          (N:ℝ)^(14/25:ℝ) := by
  obtain ⟨C, hC, hlin⟩ := linear_estimate
  have hlogs := eventually_log_pow_le (by norm_num : 0 < (1/100:ℝ)) 3 (81*C)
  filter_upwards [hlogs, eventually_ge_atTop (4:ℕ)] with N hlog hN
  intro U q a β hU hUN hUhi hq hqD hqN hcop hβ
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0:ℝ) < N := by positivity
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hd : (N:ℝ)^(1/10:ℝ) ≤ (dirichletLimit N:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hqhi : (q:ℝ) ≤ (N:ℝ)^(1/10:ℝ) :=
    (show (q:ℝ) ≤ (dirichletLimit N:ℝ) by exact_mod_cast hqD).trans (Nat.floor_le (by positivity))
  have hβ1 : |β| ≤ 1 := hβ.trans ((div_le_one (by positivity)).mpr (by
    have : (1:ℝ) ≤ (dirichletLimit N:ℝ)+1 := by
      linarith only [Nat.cast_nonneg (α := ℝ) (dirichletLimit N)]
    exact one_le_mul_of_one_le_of_one_le hq1 this))
  have hpow := curvature_budget hN1 (Nat.cast_nonneg U) hUhi hq1 hqhi hd hβ
  have hlogN := log_ge_one hN
  have hlog2 : 1+Real.log (2*(N:ℝ)) ≤ 3*Real.log (N:ℝ) := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog2nonneg : 0 ≤ 1+Real.log (2*(N:ℝ)) := by
    linarith [Real.log_nonneg (show 1 ≤ 2*(N:ℝ) by linarith)]
  calc
    _ ≤ C*(1+Real.log (2*(N:ℝ)))^3*
        (Real.sqrt ((q:ℝ)*N)*(1+ |β| *(U:ℝ)^2/N)+(U:ℝ)^2/N) :=
      hlin N U q a β hN hU hUN hq hqN hcop hβ1
    _ ≤ C*(3*Real.log (N:ℝ))^3*(3*(N:ℝ)^(11/20:ℝ)) := by gcongr
    _ = (81*C*Real.log (N:ℝ)^3)*(N:ℝ)^(11/20:ℝ) := by ring
    _ ≤ (N:ℝ)^(1/100:ℝ)*(N:ℝ)^(11/20:ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hN0]; norm_num

theorem minor_pointwise {N U : ℕ} {α : ℝ}
    (hN : 4 ≤ N) (hU : 1 ≤ U) (hUN : 4 * U ≤ N)
    (huhi : (U:ℝ) ≤ (N:ℝ)^windowExponent)
    (hD : 1 ≤ dirichletLimit N) (hdN : 2 * dirichletLimit N ≤ N)
    (hE : (N:ℝ)^(14/25:ℝ) ≤ (U:ℝ)/(N:ℝ)^(1/2000:ℝ))
    (hlin : ∀ (u q : ℕ) (a : ℤ) (β : ℝ), 1 ≤ u → 4*u ≤ N →
      (u:ℝ) ≤ (N:ℝ)^windowExponent → 1 ≤ q → q ≤ dirichletLimit N → 2*q ≤ N →
      Nat.Coprime a.natAbs q → |β| ≤ 1/((q:ℝ)*(dirichletLimit N+1:ℝ)) →
      ‖primeSum (N-u) (N+u) ((a:ℝ)/q+β) -
        ramanujanFactor q * integralModel (N-u) (N+u) β / (Real.log (N:ℝ):ℂ)‖ ≤
          (N:ℝ)^(14/25:ℝ))
    (hsize : 2 * (arcScale N/(U:ℝ)) * (denominators N:ℝ)^2 < 1)
    (hα : α ∈ minorSet (denominators N) (arcScale N/(U:ℝ))) :
    ‖primeSum (N-U) (N+U) α‖ ≤ 6*(U:ℝ)/(N:ℝ)^(1/2000:ℝ) := by
  let T := (N:ℝ)^(1/2000:ℝ)
  let Δ := arcScale N/(U:ℝ)
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hUp : 0 < (U:ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hT : 0 < T := Real.rpow_pos_of_pos hNp _
  have hT1 : 1 ≤ T := Real.one_le_rpow hN1 (by norm_num)
  have hS : 0 < arcScale N := Real.rpow_pos_of_pos hNp _
  have hΔ : 0 < Δ := div_pos hS hUp
  have hTsq : T^2 = arcScale N := by
    unfold T arcScale arcExponent
    rw [← Real.rpow_mul_natCast hNp.le]
    norm_num
  have hST : T ≤ arcScale N := by
    rw [← hTsq, pow_two]
    simpa using mul_le_mul_of_nonneg_left hT1 hT.le
  obtain ⟨q,a,β,hq,hqD,hcop,ha,hβ,hcase⟩ := minor_approx hD hΔ hsize hα
  have herr := (hlin U q a β hU hUN huhi hq hqD
    ((Nat.mul_le_mul_left 2 hqD).trans hdN) hcop hβ).trans hE
  let M := integralModel (N-U) (N+U) β
  have hM : ‖M‖ ≤ 2*(U:ℝ) := by
    have h := norm_integralModel_le (show N-U ≤ N+U by omega) β
    have he : N+U-(N-U) = 2*U := by omega
    simpa only [M,he,Nat.cast_mul,Nat.cast_ofNat] using h
  have hlog : 1 ≤ Real.log (N:ℝ) := log_ge_one hN
  have hmul : ‖ramanujanFactor q * M / (Real.log (N:ℝ):ℂ)‖ ≤
      ‖ramanujanFactor q‖ * ‖M‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact div_le_self (by positivity) hlog
  have hprincipal : ‖ramanujanFactor q‖ * ‖M‖ ≤ 4*(U:ℝ)/T := by
    rcases hcase with hlarge | hfar
    · have hqS : arcScale N ≤ (q:ℝ) := (Nat.lt_floor_add_one _).le.trans (by
        exact_mod_cast (show denominators N + 1 ≤ q by omega))
      have hsqrt : T ≤ Real.sqrt (q:ℝ) := by
        rw [← Real.sqrt_sq hT.le]
        exact Real.sqrt_le_sqrt (hTsq.trans_le hqS)
      have hφraw := Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux.sqrt_div_sqrt_two_le_totient q
        (show 0 < q by omega)
      have htφ : T ≤ 2*(q.totient:ℝ) := calc
        T ≤ Real.sqrt (q:ℝ) := hsqrt
        _ ≤ (q.totient:ℝ) * Real.sqrt 2 := (div_le_iff₀ (by positivity)).mp hφraw
        _ ≤ (q.totient:ℝ) * 2 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr (by norm_num))) (Nat.cast_nonneg _)
        _ = _ := mul_comm _ _
      have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
      have hrat : ‖ramanujanFactor q‖ ≤ 2/T := (norm_ramanujanFactor_le q).trans
        ((div_le_div_iff₀ hφ hT).2 (by simpa using htφ))
      calc
        _ ≤ (2/T) * (2*(U:ℝ)) := mul_le_mul hrat hM (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have hb : 0 < |β| := lt_trans (by positivity : 0 < Δ/2) hfar
      have hβ0 : β ≠ 0 := abs_pos.mp hb
      have hMb : ‖M‖ ≤ 2*(U:ℝ)/T := calc
        _ ≤ 1/|β| := norm_integralModel_le_inv (N-U) (N+U) hβ0
        _ ≤ 1/(Δ/2) := one_div_le_one_div_of_le (by positivity) hfar.le
        _ = 2*(U:ℝ)/arcScale N := by
          unfold Δ
          field_simp [hUp.ne', hS.ne'] <;> ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hT hST
      calc
        _ ≤ 1 * (2*(U:ℝ)/T) :=
          mul_le_mul (norm_ramanujanFactor_le_one hq) hMb (norm_nonneg _) zero_le_one
        _ ≤ _ := by
          rw [one_mul, mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hUp.le hT.le)
  rw [ha]
  let A := primeSum (N-U) (N+U) ((a:ℝ)/q+β)
  let B := ramanujanFactor q * M / (Real.log (N:ℝ):ℂ)
  change ‖A‖ ≤ 6*(U:ℝ)/T
  calc
    ‖A‖ = ‖(A - B) + B‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - B‖ + ‖B‖ := norm_add_le _ _
    _ ≤ (U:ℝ)/T + 4*(U:ℝ)/T := add_le_add herr (hmul.trans hprincipal)
    _ ≤ _ := by
      calc
        _ = 5 * ((U:ℝ)/T) := by ring
        _ ≤ 6 * ((U:ℝ)/T) :=
          mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hUp.le hT.le)
        _ = _ := by ring

end YuAlmostEqual
