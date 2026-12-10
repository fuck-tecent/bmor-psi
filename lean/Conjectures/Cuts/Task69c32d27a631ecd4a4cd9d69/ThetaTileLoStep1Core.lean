import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Head
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.ThetaCommon

noncomputable section

namespace M69c.ThetaTileLoStep1

open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.ProfileCtxMod
open M847f.StreamProfile M847f.PQProfile M847f.TileBound M847f.MobProfile
open M847f.RoughMobius M847f.Exec3
open M69c.PsiSubTheta M69c.ThetaCommon Finset

def tileAffineBoundsLoThetaStep1 (j0 K X0_lo X0_hi Xnext_end_hi H_lo : ℕ) (M_int L_hi : ℤ)
    (A_int AL_lo wcB logBLo56 : ℕ) : ℤ × ℤ :=
  let km := K - 1
  let L_next_num := 2 * j0 + 3 + 4 * km
  let rateLo := 4200 * L_next_num - M
  let poly1 := M ^ 2 + M + 1
  let c1_const : ℤ := ((cdiv (rateLo * X0_hi * poly1) (5 * L_next_num * M) : ℕ) : ℤ)
  let c1_slope : ℤ := ((cdiv (rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2) (5 * L_next_num * M ^ 4) : ℕ) : ℤ)
  let sHi := Nat.sqrt Xnext_end_hi + 1
  let cHi := icbrtHi Xnext_end_hi
  let eLo : ℤ := ((cdiv (840 * M * 2409295 * sHi) 1000000 + 420 * (2 * cHi + 3) * L_next_num : ℕ) : ℤ)
  let L0_lo_num := 4 * j0 + 1 - 4 * M
  let midPoly := 2 * M ^ 2 + 2 * M * km + km ^ 2
  let c3_const : ℤ :=
    -(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num) / (11573306655157 * Q56 * 8 * M ^ 3) : ℕ) : ℤ) +
    ((840 * M * 40 : ℕ) : ℤ)
  let c3_slope : ℤ :=
    -(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km))) / (11573306655157 * Q56 * 4 * M ^ 3) : ℕ) : ℤ)
  let c4_const : ℤ :=
    (-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int + 11573306655156) / (11573306655157 : ℤ) +
    (((840 * M * wcB : ℕ) : ℤ) * L_hi + ((Q56 - 1 : ℕ) : ℤ)) / (Q56 : ℤ)
  let L_end_num := 2 * j0 + 1 + 4 * km
  let c5_pos : ℤ := ((cdiv (840 * 34816 * L_end_num * A_int) 25 : ℕ) : ℤ)
  let c5_neg : ℤ := (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℤ)
  let c5_const : ℤ := c5_pos - c5_neg
  (c1_const + eLo + c3_const + c4_const + c5_const, c1_slope + c3_slope)

set_option maxHeartbeats 800000 in
theorem tileAffineBoundsLoThetaStep1_spec
    {j0 K X0_lo X0_hi Xnext_end_hi H_lo : ℕ} {M_int L_hi : ℤ} {A_int AL_lo wcB logBLo56 : ℕ}
    {H_r M_r L_r A_r AL_r : ℝ}
    (hj0_lo : 4 * M ≤ 4 * j0 + 1) (hj0_hi : j0 ≤ jMax)
    (hK1 : 1 ≤ K) (hKmax : K ≤ 1024)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)))
    (hX_hi : Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)) ≤ (X0_hi : ℝ))
    (hH_lo : (H_lo : ℝ) / (Q56 : ℝ) ≤ H_r)
    (hH_ub : (H_lo : ℝ) / (Q56 : ℝ) ≤ 2)
    (hM : M_r = (M_int : ℝ))
    (hL : L_r ≤ (L_hi : ℝ) / (Q56 : ℝ))
    (hA : A_r = (A_int : ℝ))
    (hAL : (AL_lo : ℝ) / (Q56 : ℝ) ≤ AL_r)
    (hlogB : (logBLo56 : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ))
    (u : ℕ) (hu : u < K)
    {x_cur x_next : ℕ}
    (hcur_ge : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) - 1 ≤ (x_cur : ℝ))
    (hcur_le : (x_cur : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)))
    (hcur_pos : 0 < x_cur)
    (hlog_cur_ge : (((j0 + 2 * u : ℕ) : ℝ) + 1 / 4) / (M : ℝ) ≤ Real.log (x_cur : ℝ))
    (hnext_gt1 : 1 < x_next)
    (hnext_end : x_next ≤ Xnext_end_hi)
    (hnext_le : (x_next : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ))) :
    let ab := tileAffineBoundsLoThetaStep1 j0 K X0_lo X0_hi Xnext_end_hi H_lo M_int L_hi A_int AL_lo wcB logBLo56
    (840 * M : ℝ) * (
      ((x_next : ℝ) - (thetaBudget (x_next : ℝ) - (1023 / 1000 : ℝ) * Real.sqrt (x_next : ℝ)))
      - alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r
      - alpha47 * (B : ℝ) * M_r
      + (wcB : ℝ) * L_r
      + err47 * ((2 * Real.log (x_cur : ℝ) - Real.log (B : ℝ)) * A_r - AL_r)) ≤
    (ab.1 : ℝ) + (ab.2 : ℝ) * (u : ℝ) := by
  let km := K - 1
  let E0 := Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ))
  let t : ℝ := (2 * (u : ℝ)) / (M : ℝ)
  let T : ℝ := (2 * (km : ℝ)) / (M : ℝ)
  let L_next_num : ℕ := 2 * j0 + 3 + 4 * km
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hQ56pos : (0 : ℝ) < (Q56 : ℝ) := by norm_num [Q56]
  have hkm_lt : km < 1024 := by dsimp [km]; omega
  have hu_le : u ≤ km := by dsimp [km]; omega
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htT : t ≤ T := by
    dsimp [t, T]
    apply div_le_div_of_nonneg_right _ hMpos.le
    have : (u : ℝ) ≤ (km : ℝ) := by exact_mod_cast hu_le
    linarith
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hT_small : T ≤ 1 / 100 := by
    dsimp [T]
    have hkmR : (km : ℝ) ≤ 1024 := by exact_mod_cast (show km ≤ 1024 by omega)
    have hMval : (M : ℝ) = 11599872 := by norm_num [M]
    rw [hMval]; linarith
  have hLnext_pos : (0 : ℝ) < (L_next_num : ℝ) := by dsimp [L_next_num]; positivity
  have hM_le_4200L : M ≤ 4200 * L_next_num := by dsimp [L_next_num]; omega
  have hexp_cur : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) = E0 * Real.exp t := by
    dsimp [E0, t]; rw [← Real.exp_add]; congr 1; push_cast; ring
  have hexp_next : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ)) =
      E0 * Real.exp ((1 : ℝ) / (M : ℝ)) * Real.exp t := by
    dsimp [E0, t]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hlog_next_pos : 0 < Real.log (x_next : ℝ) := Real.log_pos (by exact_mod_cast hnext_gt1)
  have hlog_next_le : Real.log (x_next : ℝ) ≤ (L_next_num : ℝ) / (2 * (M : ℝ)) := by
    have hxpos : (0 : ℝ) < x_next := by exact_mod_cast (lt_trans Nat.zero_lt_one hnext_gt1)
    have h1 := (Real.log_le_iff_le_exp hxpos).mpr hnext_le
    have h2 : ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ) ≤
        (L_next_num : ℝ) / (2 * (M : ℝ)) := by
      dsimp [L_next_num]
      have hu' : (u : ℝ) ≤ (km : ℝ) := by exact_mod_cast hu_le
      rw [le_div_iff₀ (by positivity)]
      have hL : (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ)) * (2 * (M : ℝ)) =
          2 * (j0 : ℝ) + 4 * (u : ℝ) + 3 := by push_cast; field_simp [hMpos.ne']; ring
      rw [hL]; push_cast; linarith only [hu']
    linarith
  have hrate_lo : 1 - 1 / ((8400 : ℝ) * Real.log (x_next : ℝ)) ≤
      1 - (M : ℝ) / (4200 * (L_next_num : ℝ)) := by
    have hinv : (M : ℝ) / (4200 * (L_next_num : ℝ)) ≤ 1 / ((8400 : ℝ) * Real.log (x_next : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hlog_next_le (by norm_num : (0 : ℝ) ≤ 8400 * (M : ℝ))
      have h2 : 8400 * (M : ℝ) * ((L_next_num : ℝ) / (2 * (M : ℝ))) = 4200 * (L_next_num : ℝ) := by
        field_simp [hMpos.ne']; ring
      linarith
    linarith
  have hterm1 :
      let rateLo := 4200 * L_next_num - M
      let poly1 := M ^ 2 + M + 1
      (840 * M : ℝ) * ((x_next : ℝ) - (x_next : ℝ) / ((8400 : ℝ) * Real.log (x_next : ℝ))) ≤
      ((cdiv (rateLo * X0_hi * poly1) (5 * L_next_num * M) : ℕ) : ℝ) +
      ((cdiv (rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2) (5 * L_next_num * M ^ 4) : ℕ) : ℝ) * (u : ℝ) := by
    dsimp only
    let rateLo := 4200 * L_next_num - M
    let poly1 := M ^ 2 + M + 1
    have hexp1 : Real.exp ((1 : ℝ) / (M : ℝ)) ≤ 1 + 1 / (M : ℝ) + 1 / (M : ℝ) ^ 2 := by
      have h := exp_le_quad (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ)) (by norm_num [M])
      have hsq : ((1 : ℝ) / (M : ℝ)) ^ 2 = 1 / (M : ℝ) ^ 2 := by ring
      linarith
    have hexp1_eq : 1 + 1 / (M : ℝ) + 1 / (M : ℝ) ^ 2 = (poly1 : ℝ) / (M : ℝ) ^ 2 := by
      dsimp [poly1]; push_cast; field_simp [hMpos.ne']
    have hexpt_sec : Real.exp t ≤ 1 + (1 + T / 2 + T ^ 2 / 4) * t := exp_le_secant ht0 htT hT_small
    rw [hexp_next] at hnext_le
    have hxn_ub : (x_next : ℝ) ≤ (X0_hi : ℝ) * ((poly1 : ℝ) / (M : ℝ) ^ 2) * (1 + (1 + T / 2 + T ^ 2 / 4) * t) := by
      have h1 : E0 * Real.exp ((1 : ℝ) / (M : ℝ)) ≤ (X0_hi : ℝ) * ((poly1 : ℝ) / (M : ℝ) ^ 2) := by
        rw [← hexp1_eq]
        exact mul_le_mul hX_hi hexp1 (Real.exp_pos _).le (by positivity)
      have h2 := mul_le_mul h1 hexpt_sec (Real.exp_pos _).le (by positivity)
      exact hnext_le.trans h2
    have hrate_nn : (0 : ℝ) ≤ 1 - (M : ℝ) / (4200 * (L_next_num : ℝ)) := by
      have h1 : (M : ℝ) ≤ 4200 * (L_next_num : ℝ) := by exact_mod_cast hM_le_4200L
      have h2 : (M : ℝ) / (4200 * (L_next_num : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h1
      linarith
    have hstep1 : (840 * M : ℝ) * ((x_next : ℝ) - (x_next : ℝ) / ((8400 : ℝ) * Real.log (x_next : ℝ))) ≤
        (840 * M : ℝ) * (1 - (M : ℝ) / (4200 * (L_next_num : ℝ))) * (x_next : ℝ) := by
      have hx_eq : (x_next : ℝ) - (x_next : ℝ) / ((8400 : ℝ) * Real.log (x_next : ℝ)) =
          (1 - 1 / ((8400 : ℝ) * Real.log (x_next : ℝ))) * (x_next : ℝ) := by ring
      rw [hx_eq]
      have hm := mul_le_mul_of_nonneg_right hrate_lo (by positivity : (0 : ℝ) ≤ (x_next : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (840 * M : ℝ))
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hxn_ub
      (show (0 : ℝ) ≤ (840 * M : ℝ) * (1 - (M : ℝ) / (4200 * (L_next_num : ℝ))) by positivity)
    have hrat_eq :
        (840 * M : ℝ) * (1 - (M : ℝ) / (4200 * (L_next_num : ℝ))) *
          ((X0_hi : ℝ) * ((poly1 : ℝ) / (M : ℝ) ^ 2) * (1 + (1 + T / 2 + T ^ 2 / 4) * t)) =
        ((rateLo * X0_hi * poly1 : ℕ) : ℝ) / ((5 * L_next_num * M : ℕ) : ℝ) +
        ((rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2 : ℕ) : ℝ) / ((5 * L_next_num * M ^ 4 : ℕ) : ℝ) * (u : ℝ) := by
      dsimp [rateLo, poly1, T, t]
      push_cast [Nat.cast_sub hM_le_4200L]
      field_simp [hMpos.ne', hLnext_pos.ne']; ring
    have hc1c := M847f.TileBound.le_cdiv_real (a := rateLo * X0_hi * poly1) (b := 5 * L_next_num * M)
      (by dsimp [L_next_num, M]; positivity)
    have hc1s := M847f.TileBound.le_cdiv_real (a := rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2)
      (b := 5 * L_next_num * M ^ 4) (by dsimp [L_next_num, M]; positivity)
    have hc1s_u := mul_le_mul_of_nonneg_right hc1s (show (0 : ℝ) ≤ (u : ℝ) by positivity)
    linarith [hstep1, hstep2, hrat_eq, hc1c, hc1s_u]
  have hterm2 :
      let sHi := Nat.sqrt Xnext_end_hi + 1
      let cHi := icbrtHi Xnext_end_hi
      (840 * M : ℝ) * ((Real.log 4 + (1023 / 1000 : ℝ)) * Real.sqrt (x_next : ℝ) +
        2 * (x_next : ℝ) ^ (1 / 3 : ℝ) * Real.log (x_next : ℝ) + 3 * Real.log (x_next : ℝ)) ≤
      ((cdiv (840 * M * 2409295 * sHi) 1000000 + 420 * (2 * cHi + 3) * L_next_num : ℕ) : ℝ) := by
    dsimp only
    let sHi := Nat.sqrt Xnext_end_hi + 1
    let cHi := icbrtHi Xnext_end_hi
    have hs_le := sqrt_le_succ_sqrt hnext_end
    have hc_le := cbrt_le_icbrtHi hnext_end
    have hlog4 := log_four_le_rat
    have h1 : (Real.log 4 + (1023 / 1000 : ℝ)) * Real.sqrt (x_next : ℝ) ≤ (2409295 / 1000000 : ℝ) * (sHi : ℝ) :=
      mul_le_mul (by linarith) hs_le (Real.sqrt_nonneg _) (by positivity)
    have h2 : (2 * (x_next : ℝ) ^ (1 / 3 : ℝ) + 3) * Real.log (x_next : ℝ) ≤
        ((2 * (cHi : ℝ) + 3)) * ((L_next_num : ℝ) / (2 * (M : ℝ))) :=
      mul_le_mul (by linarith) hlog_next_le hlog_next_pos.le (by positivity)
    have h3 : (840 * M : ℝ) * ((2409295 / 1000000 : ℝ) * (sHi : ℝ) +
        (2 * (cHi : ℝ) + 3) * ((L_next_num : ℝ) / (2 * (M : ℝ)))) =
        ((840 * M * 2409295 * sHi : ℕ) : ℝ) / (1000000 : ℝ) +
          ((420 * (2 * cHi + 3) * L_next_num : ℕ) : ℝ) := by
      push_cast; field_simp [hMpos.ne']; ring
    have hcdiv := M847f.TileBound.le_cdiv_real (a := 840 * M * 2409295 * sHi) (b := 1000000) (by decide)
    have h12 : (Real.log 4 + (1023 / 1000 : ℝ)) * Real.sqrt (x_next : ℝ) +
        (2 * (x_next : ℝ) ^ (1 / 3 : ℝ) + 3) * Real.log (x_next : ℝ) ≤
        (2409295 / 1000000 : ℝ) * (sHi : ℝ) +
        ((2 * (cHi : ℝ) + 3)) * ((L_next_num : ℝ) / (2 * (M : ℝ))) := by linarith [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ 840 * M)
    rw [Nat.cast_add]; linarith [hmul, h3, hcdiv]
  have hterm3 :
      let L0_lo_num := 4 * j0 + 1 - 4 * M
      let midPoly := 2 * M ^ 2 + 2 * M * km + km ^ 2
      (840 * M : ℝ) * (-alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r) ≤
      (-(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num) / (11573306655157 * Q56 * 8 * M ^ 3) : ℕ) : ℝ) +
        ((840 * M * 40 : ℕ) : ℝ)) +
      (-(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km))) / (11573306655157 * Q56 * 4 * M ^ 3) : ℕ) : ℝ)) * (u : ℝ) := by
    dsimp only
    let L0_lo_num := 4 * j0 + 1 - 4 * M
    let midPoly := 2 * M ^ 2 + 2 * M * km + km ^ 2
    have hMkm : km ≤ M := by dsimp [M]; omega
    have hL0_eq : ((4 * j0 + 1 : ℕ) : ℝ) / (4 * (M : ℝ)) - 1 = (L0_lo_num : ℝ) / (4 * (M : ℝ)) := by
      dsimp [L0_lo_num]; rw [Nat.cast_sub hj0_lo]; push_cast; field_simp [hMpos.ne']
    have hlog1_ge : (L0_lo_num : ℝ) / (4 * (M : ℝ)) + t ≤ Real.log (x_cur : ℝ) - 1 := by
      have h1 : (((j0 + 2 * u : ℕ) : ℝ) + 1 / 4) / (M : ℝ) = ((4 * j0 + 1 : ℕ) : ℝ) / (4 * (M : ℝ)) + t := by
        dsimp [t]; push_cast; field_simp [hMpos.ne']; ring
      linarith [hlog_cur_ge, h1, hL0_eq]
    have hlog1_nn : 0 ≤ (L0_lo_num : ℝ) / (4 * (M : ℝ)) + t := by positivity
    have hlog_cur_ub : (L0_lo_num : ℝ) / (4 * (M : ℝ)) + t ≤ 40 := by
      have h1 : (L0_lo_num : ℝ) ≤ 4 * (jMax : ℝ) + 1 := by
        dsimp [L0_lo_num]; rw [Nat.cast_sub hj0_lo]; push_cast
        have : (j0 : ℝ) ≤ (jMax : ℝ) := by exact_mod_cast hj0_hi
        linarith
      have h2 : (4 * (jMax : ℝ) + 1) / (4 * (M : ℝ)) ≤ 33 := by norm_num [jMax, M]
      have h3 : (L0_lo_num : ℝ) / (4 * (M : ℝ)) ≤ (4 * (jMax : ℝ) + 1) / (4 * (M : ℝ)) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      linarith [htT, hT_small]
    have hexp_mid : (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) ≤ Real.exp t := exp_ge_midpoint hT0
    have hmid_nn : 0 ≤ (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) := by
      have : 0 ≤ 1 - T / 2 + t := by linarith
      positivity
    rw [hexp_cur] at hcur_ge
    have hx_ge : (X0_lo : ℝ) * ((1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t)) - 1 ≤ (x_cur : ℝ) := by
      have h1 := mul_le_mul hX_lo hexp_mid hmid_nn (Real.exp_pos _).le
      linarith
    have hH_nn : 0 ≤ (H_lo : ℝ) / (Q56 : ℝ) := by positivity
    have hHr_nn : 0 ≤ H_r := hH_nn.trans hH_lo
    have hprod_ge : ((X0_lo : ℝ) * ((1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t)) - 1) *
        ((L0_lo_num : ℝ) / (4 * (M : ℝ)) + t) ≤ (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_right hx_ge hlog1_nn
      have h2 := mul_le_mul_of_nonneg_left hlog1_ge (show (0 : ℝ) ≤ (x_cur : ℝ) by positivity)
      linarith
    have hdrop_t2 : ((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
        (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t ≤
        (1 - T / 2 + t) * ((L0_lo_num : ℝ) / (4 * (M : ℝ)) + t) := by
      have hEq : (1 - T / 2 + t) * ((L0_lo_num : ℝ) / (4 * (M : ℝ)) + t) -
          (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
            (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t) = t ^ 2 := by ring
      linarith only [hEq, sq_nonneg t]
    have hlin_ge : (X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) *
        (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
          (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t) - 40 ≤
        (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hdrop_t2
        (show (0 : ℝ) ≤ (X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) by positivity)
      linarith [hprod_ge, hlog_cur_ub]
    have hA_mul : (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) *
        ((X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) *
          (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
            (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t)) -
        ((840 * M * 40 : ℕ) : ℝ) ≤
        (840 * M : ℝ) * alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r := by
      have ha_nn : (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 := by unfold alpha47; positivity
      have ha_le1 : alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) ≤ 1 := by
        have ha1 : alpha47 ≤ 1 / 2 := by unfold alpha47; norm_num
        nlinarith only [ha1, hH_ub, hH_nn]
      have h40 : (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) * 40 ≤ ((840 * M * 40 : ℕ) : ℝ) := by
        push_cast; nlinarith only [hMpos, ha_le1]
      have hstep1 := mul_le_mul_of_nonneg_left hlin_ge
        (show (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) by positivity)
      have hstep2 := mul_le_mul_of_nonneg_left hH_lo
        (show (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 * ((x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1)) by
          have : 0 ≤ Real.log (x_cur : ℝ) - 1 := hlog1_nn.trans hlog1_ge
          positivity)
      linarith
    have hrat_eq :
        (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) *
          ((X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) *
            (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
              (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t)) =
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 8 * M ^ 3 : ℕ) : ℝ) +
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km)) : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 4 * M ^ 3 : ℕ) : ℝ) * (u : ℝ) := by
      unfold alpha47; dsimp [midPoly, T, t]
      push_cast [Nat.cast_sub hMkm]
      field_simp [hMpos.ne', hQ56pos.ne']; ring
    have hd3c : (((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num) /
        (11573306655157 * Q56 * 8 * M ^ 3) : ℕ) : ℝ) ≤
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 8 * M ^ 3 : ℕ) : ℝ) := Nat.cast_div_le
    have hd3s : (((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km))) /
        (11573306655157 * Q56 * 4 * M ^ 3) : ℕ) : ℝ) ≤
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km)) : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 4 * M ^ 3 : ℕ) : ℝ) := Nat.cast_div_le
    have hd3s_u := mul_le_mul_of_nonneg_right hd3s (show (0 : ℝ) ≤ (u : ℝ) by positivity)
    linarith [hA_mul, hrat_eq, hd3c, hd3s_u]
  have hterm4 :
      (840 * M : ℝ) * (-alpha47 * (B : ℝ) * M_r + (wcB : ℝ) * L_r) ≤
      ((((-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int + 11573306655156) / (11573306655157 : ℤ) : ℤ) : ℝ)) +
      (((((840 * M * wcB : ℕ) : ℤ) * L_hi + ((Q56 - 1 : ℕ) : ℤ)) / (Q56 : ℤ) : ℤ) : ℝ) := by
    have h4a := real_le_int_cdiv (-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int) (b := 11573306655157) (by decide)
    have h4b := real_le_int_cdiv (((840 * M * wcB : ℕ) : ℤ) * L_hi) (b := Q56) (by decide)
    have heq4a : ((-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int : ℤ) : ℝ) / (11573306655157 : ℝ) =
        (840 * M : ℝ) * (-alpha47 * (B : ℝ) * M_r) := by
      rw [hM]; unfold alpha47; push_cast; ring
    have heq4b : (840 * M : ℝ) * ((wcB : ℝ) * L_r) ≤
        ((((840 * M * wcB : ℕ) : ℤ) * L_hi : ℤ) : ℝ) / (Q56 : ℝ) := by
      have h1 : ((((840 * M * wcB : ℕ) : ℤ) * L_hi : ℤ) : ℝ) / (Q56 : ℝ) =
          (840 * M : ℝ) * (wcB : ℝ) * ((L_hi : ℝ) / (Q56 : ℝ)) := by push_cast; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ (840 * M : ℝ) * (wcB : ℝ) by positivity)
      linarith
    linarith [h4a, h4b, heq4a, heq4b]
  have hlog_cur : Real.log (x_cur : ℝ) ≤ ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
    have hxpos : (0 : ℝ) < x_cur := by exact_mod_cast hcur_pos
    have h1 := (Real.log_le_iff_le_exp hxpos).mpr hcur_le
    have h2 : ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) =
        ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
      dsimp [t]; push_cast; field_simp [hMpos.ne']; ring
    linarith
  have hterm5 :
      let L_end_num := 2 * j0 + 1 + 4 * km
      (840 * M : ℝ) * (err47 * ((2 * Real.log (x_cur : ℝ) - Real.log (B : ℝ)) * A_r - AL_r)) ≤
      ((cdiv (840 * 34816 * L_end_num * A_int) 25 : ℕ) : ℝ) -
        (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) := by
    dsimp only
    let L_end_num := 2 * j0 + 1 + 4 * km
    have hlog_end : Real.log (x_cur : ℝ) ≤ (L_end_num : ℝ) / (2 * (M : ℝ)) := by
      have : ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + T = (L_end_num : ℝ) / (2 * (M : ℝ)) := by
        dsimp [T, L_end_num]; push_cast; field_simp [hMpos.ne']; ring
      linarith [hlog_cur, htT]
    have h5neg : (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) ≤
        (840 * M : ℝ) * err47 * (Real.log (B : ℝ) * A_r + AL_r) := by
      have hd : (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) ≤
          ((840 * M * 34816 * (logBLo56 * A_int + AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h1 : ((840 * M * 34816 * (logBLo56 * A_int + AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) =
          (840 * M : ℝ) * err47 * (((logBLo56 : ℝ) / (Q56 : ℝ)) * (A_int : ℝ) + (AL_lo : ℝ) / (Q56 : ℝ)) := by
        unfold err47; push_cast; field_simp [hQ56pos.ne']
      have h2 : ((logBLo56 : ℝ) / (Q56 : ℝ)) * (A_int : ℝ) + (AL_lo : ℝ) / (Q56 : ℝ) ≤
          Real.log (B : ℝ) * A_r + AL_r := by
        rw [hA]
        have := mul_le_mul_of_nonneg_right hlogB (show (0 : ℝ) ≤ (A_int : ℝ) by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (840 * M : ℝ) * err47 by unfold err47; positivity)
      linarith
    have h5pos : (840 * M : ℝ) * (err47 * (2 * Real.log (x_cur : ℝ) * A_r)) ≤
        ((cdiv (840 * 34816 * L_end_num * A_int) 25 : ℕ) : ℝ) := by
      have hc := M847f.TileBound.le_cdiv_real (a := 840 * 34816 * L_end_num * A_int) (b := 25) (by decide)
      have h1 : (840 * M : ℝ) * err47 * (2 * ((L_end_num : ℝ) / (2 * (M : ℝ))) * (A_int : ℝ)) =
          ((840 * 34816 * L_end_num * A_int : ℕ) : ℝ) / (25 : ℝ) := by
        unfold err47; push_cast; field_simp [hMpos.ne']; ring
      have h3 : 2 * Real.log (x_cur : ℝ) * A_r ≤ 2 * ((L_end_num : ℝ) / (2 * (M : ℝ))) * (A_int : ℝ) := by
        rw [hA]; exact mul_le_mul_of_nonneg_right (by linarith [hlog_end]) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (840 * M : ℝ) * err47 by unfold err47; positivity)
      linarith
    linarith [h5neg, h5pos]
  dsimp only [tileAffineBoundsLoThetaStep1]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast]
  dsimp only [km, L_next_num] at hterm1 hterm2 hterm3 hterm4 hterm5
  unfold thetaBudget
  linarith [hterm1, hterm2, hterm3, hterm4, hterm5]

def tileTailOddLo (gctx : GridCtx) (hasK7 isEven : Bool) (p3 p5 p7 raw3 raw5 raw7 : ℕ) : ℕ :=
  let spF := M847f.Spread96.spreadLoop 48 96 9 gctx.sm48_96
  let spC := M847f.Spread96.spreadLoop 24 192 8 gctx.sm24_192
  let hi3 := ((spF raw3) >>> 24) &&& gctx.mask24_96
  let hi5 := ((spF raw5) >>> 24) &&& gctx.mask24_96
  let v7 := if hasK7 then (let w := spC raw7; if isEven then w else w <<< 96) else 0
  let mulI := M847f.Spread96.mulIndex10 gctx.bm0 gctx.bm1 gctx.bm2 gctx.bm3 gctx.bm4 gctx.bm5 gctx.bm6 gctx.bm7 gctx.bm8 gctx.bm9
  let c7b := if hasK7 then (if isEven then (840 * off - 3) + 120 * (4 * p7) else (840 * off - 3) + 120 * (4 * p7 - 2)) else 0
  let tailLin := 560 * hi3 + 336 * hi5 + 240 * v7
  let tailConst := ((840 * off - 3) + 280 * p3 + 280) * hi3 +
    ((840 * off - 3) + 168 * p5 + 168) * hi5 + c7b * v7
  tailConst + mulI tailLin

def tileTailEvenLo (gctx : GridCtx) (hasK8 isEven : Bool) (p2 p4 p6 p8 raw2 raw4 raw6 raw8 : ℕ) : ℕ :=
  let spF := M847f.Spread96.spreadLoop 48 96 9 gctx.sm48_96
  let spC := M847f.Spread96.spreadLoop 24 192 8 gctx.sm24_192
  let hi2 := ((spF raw2) >>> 24) &&& gctx.mask24_96
  let hi4 := ((spF raw4) >>> 24) &&& gctx.mask24_96
  let v6 := let w := spC raw6; if isEven then w else w <<< 96
  let v8 := if hasK8 then (let w := spC raw8; if isEven then w else w <<< 96) else 0
  let mulI := M847f.Spread96.mulIndex10 gctx.bm0 gctx.bm1 gctx.bm2 gctx.bm3 gctx.bm4 gctx.bm5 gctx.bm6 gctx.bm7 gctx.bm8 gctx.bm9
  let c6b := if isEven then 140 * (6 * off + 24 + 4 * p6) else 140 * (6 * off + 24 + (4 * p6 - 2))
  let c8b := if hasK8 then (if isEven then 105 * (8 * off + 32 + 4 * p8) else 105 * (8 * off + 32 + (4 * p8 - 2))) else 0
  let tailLin := 840 * hi2 + 420 * hi4 + 280 * v6 + 210 * v8
  let tailConst := (420 * (2 * off + 2 + p2) + 420) * hi2 +
    (210 * (4 * off + 4 + p4) + 210) * hi4 + c6b * v6 + c8b * v8
  tailConst + mulI tailLin

def checkOdd0Lo (a : ℤ) (baseOdd deltaOdd tailOdd baseEven deltaEven tailEven : ℕ) : Bool :=
  let mask96 := (1 : ℕ) <<< 96 - 1
  let dOdd0 := (deltaOdd - tailOdd) &&& mask96
  let dEven0 := (deltaEven - tailEven) &&& mask96
  decide (a ≤ ((baseOdd + dOdd0 : ℕ) : ℤ) - ((baseEven + dEven0 : ℕ) : ℤ))

def checkOddRestLo (gctx : GridCtx) (j0 K : ℕ) (mob1 : MobState)
    (baseOdd baseEven deltaOdd tailOdd deltaEven tailEven : ℕ) : Bool :=
  if K ≤ 1 then true
  else
    let x0_p1 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 1)
    let xEnd_p1 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * K - 2)
    let abOdd := tileAffineBoundsLoThetaStep1 (j0 + 1) (K - 1) x0_p1.1 x0_p1.2 xEnd_p1.2
      mob1.H_lo mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56
    tileCheckSwarLo gctx (K - 1) abOdd.1 abOdd.2 baseOdd baseEven
      ((deltaOdd - tailOdd) >>> 96) ((deltaEven - tailEven) >>> 96)

def checkTileLoThetaStep1 (pctx : ProfileCtx) (gctx : GridCtx) (hasK7 hasK8 : Bool)
    (limit : ℕ) (gs : GridStateLo) : Bool × GridStateLo :=
  let j0 := jMin + 2 * gs.r
  let maxK := min 1024 (limit - gs.r)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  let dLo := x0.1 / B
  let (okMob, mob1) := advanceMob roughMu M847f.RoundedLog.logNatBounds56
    gctx.logBLo56 gctx.logBHi56 dLo gs.mob
  if !okMob then (false, gs)
  else if !decide (mob1.H_lo ≤ 2 * Q56) then (false, gs)
  else
  let dNext := nextNonZeroMuLoop roughMu 1000 (dLo + 1)
  if !tileChkW j0 dNext 1 then (false, gs)
  else
  let K := M847f.Stage3.findTileWidth (tileChkW j0 dNext) maxK
  let xEnd := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * K - 1)
  let abEven := tileAffineBoundsLoThetaStep1 j0 K x0.1 x0.2 xEnd.2
    mob1.H_lo mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56
  let x0_odd := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 - 1)
  let dLo_odd := x0_odd.1 / B
  let (okMob0, mob0) := advanceMob roughMu M847f.RoundedLog.logNatBounds56
    gctx.logBLo56 gctx.logBHi56 dLo_odd gs.mob
  if !okMob0 then (false, gs)
  else if !decide (mob0.H_lo ≤ 2 * Q56) then (false, gs)
  else
  let dNext0 := nextNonZeroMuLoop roughMu 1000 (dLo_odd + 1)
  if !tileChkW (j0 - 1) dNext0 1 then (false, gs)
  else
  let ab0 := tileAffineBoundsLoThetaStep1 (j0 - 1) 1 x0_odd.1 x0_odd.2 x0.2
    mob0.H_lo mob0.M_int mob0.L_hi mob0.A_int mob0.AL_lo gctx.wcB gctx.logBLo56
  let p2 := pos2Lo gs.r; let p3 := pos3Lo gs.r; let p4 := pos4Lo gs.r; let p5 := pos5Lo gs.r
  let p6 := pos6Lo gs.r; let p7 := pos7Lo gs.r; let p8 := pos8Lo gs.r
  let (st2', raw2) := gs.st2.slice p2 2048
  let (st3', raw3) := gs.st3.slice p3 2048
  let (st4', raw4) := gs.st4.slice p4 2048
  let (st5', raw5) := gs.st5.slice p5 2048
  let (st6', raw6) := gs.st6.slice p6 512
  let (st7', raw7) := if hasK7 then gs.st7.slice p7 512 else (gs.st7, 0)
  let (st8', raw8) := if hasK8 then gs.st8.slice p8 512 else (gs.st8, 0)
  let isEven := j0 % 4 == 0
  let deltaOdd := tileDeltaOddLo gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7
  let deltaEven := tileDeltaEvenLo gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8
  let tailOdd := tileTailOddLo gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7
  let tailEven := tileTailEvenLo gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8
  let baseOdd := (840 * off - 3) * gctx.P1 + 840 * gctx.Q1 +
    (840 * off - 3) * gs.P3 + 280 * gs.Q3 +
    (840 * off - 3) * gs.P5 + 168 * gs.Q5 +
    (840 * off - 3) * gs.P7 + 120 * gs.Q7
  let baseEven := 420 * ((2 * off + 2) * gs.P2 + gs.Q2) +
    210 * ((4 * off + 4) * gs.P4 + gs.Q4) +
    140 * ((6 * off + 24) * gs.P6 + gs.Q6) +
    105 * ((8 * off + 32) * gs.P8 + gs.Q8)
  if !tileCheckSwarLo gctx K abEven.1 abEven.2 baseOdd baseEven deltaOdd deltaEven then (false, gs)
  else
  if !checkOdd0Lo ab0.1 baseOdd deltaOdd tailOdd baseEven deltaEven tailEven then (false, gs)
  else
  if !checkOddRestLo gctx j0 K mob1 baseOdd baseEven deltaOdd tailOdd deltaEven tailEven then (false, gs)
  else
  (true, tileAdvanceStateLo pctx hasK7 hasK8 isEven K gs p2 p3 p4 p5 p6 p7 p8
    raw2 raw3 raw4 raw5 raw6 raw7 raw8 st2' st3' st4' st5' st6' st7' st8' mob1)

def walkTilesLoopLoThetaStep1 (pctx : ProfileCtx) (gctx : GridCtx) (hasK7 hasK8 : Bool)
    (limit : ℕ) : ℕ → GridStateLo → Bool × GridStateLo
  | 0, gs => (decide (limit ≤ gs.r), gs)
  | fuel + 1, gs =>
      if limit ≤ gs.r then (true, gs)
      else
        let (ok, gs1) := checkTileLoThetaStep1 pctx gctx hasK7 hasK8 limit gs
        if ok then walkTilesLoopLoThetaStep1 pctx gctx hasK7 hasK8 limit fuel gs1 else (false, gs)

def walkStepCheckLoThetaStep1 (hasK7 hasK8 : Bool) (lim fuel : ℕ) (cp0 cp1 : GridCheckpointLo) : Bool :=
  let res := walkTilesLoopLoThetaStep1 M847f.Exec1.cachedProfileCtx.val cachedGridCtx.val hasK7 hasK8 lim fuel
    (resumeGridStateLo M847f.Exec2.cachedPowerData cp0)
  res.1 && cpLoEq (toCheckpointLo res.2) cp1

def checkSingleOddBinLoThetaStep1Core (gctx : GridCtx) (hasK7 hasK8 : Bool) (gs : GridStateLo) : Bool :=
  let j0 := jMin + 2 * gs.r
  let x0_odd := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 - 1)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  let dLo_odd := x0_odd.1 / B
  let (okMob0, mob0) := advanceMob roughMu M847f.RoundedLog.logNatBounds56
    gctx.logBLo56 gctx.logBHi56 dLo_odd gs.mob
  if !okMob0 then false
  else if !decide (mob0.H_lo ≤ 2 * Q56) then false
  else
  let dNext0 := nextNonZeroMuLoop roughMu 1000 (dLo_odd + 1)
  if !tileChkW (j0 - 1) dNext0 1 then false
  else
  let ab0 := tileAffineBoundsLoThetaStep1 (j0 - 1) 1 x0_odd.1 x0_odd.2 x0.2
    mob0.H_lo mob0.M_int mob0.L_hi mob0.A_int mob0.AL_lo gctx.wcB gctx.logBLo56
  let p2 := pos2Lo gs.r; let p3 := pos3Lo gs.r; let p4 := pos4Lo gs.r; let p5 := pos5Lo gs.r
  let p6 := pos6Lo gs.r; let p7 := pos7Lo gs.r; let p8 := pos8Lo gs.r
  let (_, raw2) := gs.st2.slice p2 2048
  let (_, raw3) := gs.st3.slice p3 2048
  let (_, raw4) := gs.st4.slice p4 2048
  let (_, raw5) := gs.st5.slice p5 2048
  let (_, raw6) := gs.st6.slice p6 512
  let (_, raw7) := if hasK7 then gs.st7.slice p7 512 else (gs.st7, 0)
  let (_, raw8) := if hasK8 then gs.st8.slice p8 512 else (gs.st8, 0)
  let isEven := j0 % 4 == 0
  let deltaOdd := tileDeltaOddLo gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7
  let deltaEven := tileDeltaEvenLo gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8
  let tailOdd := tileTailOddLo gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7
  let tailEven := tileTailEvenLo gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8
  let baseOdd := (840 * off - 3) * gctx.P1 + 840 * gctx.Q1 +
    (840 * off - 3) * gs.P3 + 280 * gs.Q3 +
    (840 * off - 3) * gs.P5 + 168 * gs.Q5 +
    (840 * off - 3) * gs.P7 + 120 * gs.Q7
  let baseEven := 420 * ((2 * off + 2) * gs.P2 + gs.Q2) +
    210 * ((4 * off + 4) * gs.P4 + gs.Q4) +
    140 * ((6 * off + 24) * gs.P6 + gs.Q6) +
    105 * ((8 * off + 32) * gs.P8 + gs.Q8)
  checkOdd0Lo ab0.1 baseOdd deltaOdd tailOdd baseEven deltaEven tailEven

def checkSingleOddBinLoThetaStep1 (hasK7 hasK8 : Bool) (cp : GridCheckpointLo) : Bool :=
  checkSingleOddBinLoThetaStep1Core cachedGridCtx.val hasK7 hasK8
    (resumeGridStateLo M847f.Exec2.cachedPowerData cp)

def thetaGridIneqLoStep1 (j : ℕ) : Prop :=
  let x : ℝ := (M847f.MonotonicityBridge.node (j + 1) : ℝ)
  x - (thetaBudget x - (1023 / 1000 : ℝ) * Real.sqrt x) ≤
    Chebyshev.psi (M847f.MonotonicityBridge.node j : ℝ)

theorem short_840M_lower
    {j : ℕ} (hj_lo : jMin ≤ j) (_hj_hi : j ≤ jMax)
    (hnode_pos : 0 < M847f.MonotonicityBridge.node j)
    (P1 Q1 P2 Q2 P3 Q3 P4 Q4 P5 Q5 P6 Q6 P7 Q7 P8 Q8 : ℕ)
    (hP1 : P1 = ∑ i ∈ range lenB, fk 1 i) (hQ1 : Q1 = ∑ i ∈ range lenB, i * fk 1 i)
    (hP2 : P2 = ∑ i ∈ range (j - 2 * off + 1), fk 2 i) (hQ2 : Q2 = ∑ i ∈ range (j - 2 * off + 1), i * fk 2 i)
    (hP3 : P3 = ∑ i ∈ range (j - 3 * off - 2), fk 3 i) (hQ3 : Q3 = ∑ i ∈ range (j - 3 * off - 2), i * fk 3 i)
    (hP4 : P4 = ∑ i ∈ range (j - 4 * off + 1), fk 4 i) (hQ4 : Q4 = ∑ i ∈ range (j - 4 * off + 1), i * fk 4 i)
    (hP5 : P5 = ∑ i ∈ range (j - 5 * off - 4), fk 5 i) (hQ5 : Q5 = ∑ i ∈ range (j - 5 * off - 4), i * fk 5 i)
    (hP6 : P6 = ∑ i ∈ range ((j - 6 * off) / 4 + 1), gk 6 i)
    (hQ6 : Q6 = ∑ i ∈ range ((j - 6 * off) / 4 + 1), (4 * i) * gk 6 i)
    (hP7 : P7 = ∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), gk 7 i)
    (hQ7 : Q7 = ∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), (4 * i) * gk 7 i)
    (hP8 : P8 = ∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), gk 8 i)
    (hQ8 : Q8 = ∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), (4 * i) * gk 8 i) :
    let x := M847f.MonotonicityBridge.node j
    let oddS := (840 * off - 3) * P1 + 840 * Q1 + (840 * off - 3) * P3 + 280 * Q3 +
      (840 * off - 3) * P5 + 168 * Q5 + (840 * off - 3) * P7 + 120 * Q7
    let evenS := 420 * ((2 * off + 2) * P2 + Q2) + 210 * ((4 * off + 4) * P4 + Q4) +
      140 * ((6 * off + 24) * P6 + Q6) + 105 * ((8 * off + 32) * P8 + Q8)
    (oddS : ℝ) - (evenS : ℝ) ≤
      (840 * M : ℝ) * (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) := by
  intro x oddS evenS
  have hlog := M847f.MonotonicityBridge.node_log_bounds (j := j) (by dsimp [jMin] at *; omega)
  have hwF (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :=
    M847f.BinTransfer.weighted_power_bounds (B := B) (M := M) (off := off) (s := 1) (k := k) (x := x) (j := j)
      (eps := (1 / 280 : ℝ)) (by decide) (by decide) (by decide) hnode_pos
      (by have hkR : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith) binGood_fine hlog.1 hlog.2
  have hwC (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :=
    M847f.BinTransfer.weighted_power_bounds (B := B) (M := M) (off := off) (s := 4) (k := k) (x := x) (j := j)
      (eps := (1 / 280 : ℝ)) (by decide) (by decide) (by decide) hnode_pos
      (by have hkR : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith) binGood_coarse hlog.1 hlog.2
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hsum8 : (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
      ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) =
      (1 / (1 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 1) n) -
      (1 / (2 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 2) n) +
      (1 / (3 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 3) n) -
      (1 / (4 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 4) n) +
      (1 / (5 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 5) n) -
      (1 / (6 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 6) n) +
      (1 / (7 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 7) n) -
      (1 / (8 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 8) n) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  rw [hsum8]
  have ht1 : (((840 * off - 3) * P1 + 840 * Q1 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (1 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 1) n) := by
    have hle := (hwF 1 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 1 * off + 1 * i + 1 * 1 ≤ j) = range (j - off) := by
      have h1 : (range (j + 1)).filter (fun i => 1 * off + 1 * i + 1 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (off + 1) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_fine j (off + 1) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hpad : ∑ i ∈ range (j - off), M847f.BinTransfer.lowWeight M off 1 1 (1 / 280) i * (fk 1 i : ℝ) =
        ∑ i ∈ range lenB, M847f.BinTransfer.lowWeight M off 1 1 (1 / 280) i * (fk 1 i : ℝ) := by
      have hsub : j - off = lenB + (j - off - lenB) := by dsimp [jMin, off, r0, R, lenB, nRows] at *; omega
      rw [hsub, Finset.sum_range_add]
      have hz : ∑ i ∈ range (j - off - lenB),
          M847f.BinTransfer.lowWeight M off 1 1 (1 / 280) (lenB + i) * (fk 1 (lenB + i) : ℝ) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [fk_one_zero_ge (by omega)]; simp)
      rw [hz, add_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 1)) hMpos.le
    rw [hsf, hpad] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 1) (s := 1) (c := 840) (N := lenB) (by decide) (by decide) (fk 1)
    simp only [Nat.cast_one] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP1, hQ1]; exact hmul
  have ht2 : (840 * M : ℝ) * ((1 / (2 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 2) n) ≤
      ((420 * ((2 * off + 2) * P2 + Q2) : ℕ) : ℝ) := by
    have hle := (hwF 2 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_fine j (2 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 2)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 2) (s := 1) (c := 420) (N := j - 2 * off + 1) (by decide) (by decide) (fk 2)
    simp only [Nat.cast_ofNat] at heq; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP2, hQ2]; exact hmul
  have ht3 : (((840 * off - 3) * P3 + 280 * Q3 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (3 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 3) n) := by
    have hle := (hwF 3 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 3 * off + 1 * i + 3 * 1 ≤ j) = range (j - 3 * off - 2) := by
      have h1 : (range (j + 1)).filter (fun i => 3 * off + 1 * i + 3 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (3 * off + 3) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_fine j (3 * off + 3) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 3)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 3) (s := 1) (c := 280) (N := j - 3 * off - 2) (by decide) (by decide) (fk 3)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP3, hQ3]; exact hmul
  have ht4 : (840 * M : ℝ) * ((1 / (4 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 4) n) ≤
      ((210 * ((4 * off + 4) * P4 + Q4) : ℕ) : ℝ) := by
    have hle := (hwF 4 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_fine j (4 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 4)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 4) (s := 1) (c := 210) (N := j - 4 * off + 1) (by decide) (by decide) (fk 4)
    simp only [Nat.cast_ofNat] at heq; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP4, hQ4]; exact hmul
  have ht5 : (((840 * off - 3) * P5 + 168 * Q5 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (5 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 5) n) := by
    have hle := (hwF 5 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 5 * off + 1 * i + 5 * 1 ≤ j) = range (j - 5 * off - 4) := by
      have h1 : (range (j + 1)).filter (fun i => 5 * off + 1 * i + 5 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (5 * off + 5) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_fine j (5 * off + 5) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 5)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 5) (s := 1) (c := 168) (N := j - 5 * off - 4) (by decide) (by decide) (fk 5)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP5, hQ5]; exact hmul
  have ht6 : (840 * M : ℝ) * ((1 / (6 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 6) n) ≤
      ((140 * ((6 * off + 24) * P6 + Q6) : ℕ) : ℝ) := by
    have hle := (hwC 6 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_coarse_hi j (6 * off) (by decide) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 6)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 6) (s := 4) (c := 140) (N := (j - 6 * off) / 4 + 1) (by decide) (by decide) (gk 6)
    simp only [Nat.cast_ofNat] at heq; rw [heq, show 6 * 4 = 24 by decide] at hmul
    rw [hP6, hQ6]; exact hmul
  have ht7 : (((840 * off - 3) * P7 + 120 * Q7 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (7 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 7) n) := by
    have hle := (hwC 7 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 7 * off + 4 * i + 7 * 4 ≤ j) =
        range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0) := by
      have h1 : (range (j + 1)).filter (fun i => 7 * off + 4 * i + 7 * 4 ≤ j) =
          (range (j + 1)).filter (fun i => (7 * off + 28) + 4 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_coarse_lo j (7 * off + 28) (by decide)]
      by_cases hge : 7 * off + 28 ≤ j
      · simp only [hge, ↓reduceIte]; apply congrArg Finset.range; omega
      · simp only [hge, ↓reduceIte, Finset.range_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 7)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 7) (s := 4) (c := 120)
      (N := if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0) (by decide) (by decide) (gk 7)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul
    rw [hP7, hQ7]; exact hmul
  have ht8 : (840 * M : ℝ) * ((1 / (8 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 8) n) ≤
      ((105 * ((8 * off + 32) * P8 + Q8) : ℕ) : ℝ) := by
    have hle := (hwC 8 (by omega) (by omega)).2
    have hsf : (range (j + 1)).filter (fun i => 8 * off + 4 * i ≤ j) =
        range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0) := by
      rw [M847f.Stage3.filter_coarse_lo j (8 * off) (by decide)]
      by_cases hge : 8 * off ≤ j
      · simp only [hge, ↓reduceIte]
      · simp only [hge, ↓reduceIte, Finset.range_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 8)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 8) (s := 4) (c := 105)
      (N := if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0) (by decide) (by decide) (gk 8)
    simp only [Nat.cast_ofNat] at heq; rw [heq, show 8 * 4 = 32 by decide] at hmul
    rw [hP8, hQ8]; exact hmul
  have hodd_cast : (oddS : ℝ) =
      (((840 * off - 3) * P1 + 840 * Q1 : ℕ) : ℝ) + (((840 * off - 3) * P3 + 280 * Q3 : ℕ) : ℝ) +
      (((840 * off - 3) * P5 + 168 * Q5 : ℕ) : ℝ) + (((840 * off - 3) * P7 + 120 * Q7 : ℕ) : ℝ) := by
    dsimp only [oddS]; push_cast; ring
  have heven_cast : (evenS : ℝ) =
      ((420 * ((2 * off + 2) * P2 + Q2) : ℕ) : ℝ) + ((210 * ((4 * off + 4) * P4 + Q4) : ℕ) : ℝ) +
      ((140 * ((6 * off + 24) * P6 + Q6) : ℕ) : ℝ) + ((105 * ((8 * off + 32) * P8 + Q8) : ℕ) : ℝ) := by
    dsimp only [evenS]; push_cast; ring
  rw [hodd_cast, heven_cast]
  linarith [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]

set_option maxHeartbeats 800000 in
theorem psi_grid_ineq_lo_theta_step1_from_swar
    {j0 K u X0_lo X0_hi Xnext_end_hi : ℕ} {mob : MobState} {A_tile B_tile : ℤ} {oddS evenS : ℕ}
    (hj0_lo : jMin ≤ j0) (hju_hi : j0 + 2 * u ≤ jMax - 1)
    (hK1 : 1 ≤ K) (hKmax : K ≤ 1024) (hu : u < K)
    (hH_ub : mob.H_lo ≤ 2 * Q56)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)))
    (hX_hi : Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)) ≤ (X0_hi : ℝ))
    (hmob : mob.Valid roughMu)
    (hD_le : mob.D ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B)
    (hD_zero : ∀ d, mob.D < d → d ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B → roughMu d = 0)
    (hnode_le_max : M847f.MonotonicityBridge.node (j0 + 2 * u) < (Dmax + 1) * B)
    (hnode_ge_B : B ≤ M847f.MonotonicityBridge.node (j0 + 2 * u))
    (hnext_end : M847f.MonotonicityBridge.node (j0 + 2 * u + 1) ≤ Xnext_end_hi)
    (hAB : (A_tile, B_tile) = tileAffineBoundsLoThetaStep1 j0 K X0_lo X0_hi Xnext_end_hi
      mob.H_lo mob.M_int mob.L_hi mob.A_int mob.AL_lo (M847f.Wheel17.wheelCount wheel (B : ℝ))
      (34 * M847f.RoundedLog.log2Lo56))
    (hshort : (oddS : ℝ) - (evenS : ℝ) ≤
        (840 * M : ℝ) * (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          ∑ n ∈ range (M847f.MonotonicityBridge.node (j0 + 2 * u) + 1),
            Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n))
    (hswar : (A_tile : ℝ) + (B_tile : ℝ) * (u : ℝ) ≤ (oddS : ℝ) - (evenS : ℝ)) :
    let xNextR : ℝ := (M847f.MonotonicityBridge.node (j0 + 2 * u + 1) : ℝ)
    xNextR - (thetaBudget xNextR - (1023 / 1000 : ℝ) * Real.sqrt xNextR) ≤
      Chebyshev.psi (M847f.MonotonicityBridge.node (j0 + 2 * u) : ℝ) := by
  let x := M847f.MonotonicityBridge.node (j0 + 2 * u)
  let xNext := M847f.MonotonicityBridge.node (j0 + 2 * u + 1)
  have hx_pos : 0 < x := lt_of_lt_of_le (by decide) hnode_ge_B
  have hnext_ge : x ≤ xNext := M847f.MonotonicityBridge.node_mono (by omega)
  have hnext_gt1 : 1 < xNext := lt_of_lt_of_le (by decide) (le_trans hnode_ge_B hnext_ge)
  have hx_div : x / B ≤ Dmax := by
    have hlt : x / B < Dmax + 1 := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr hnode_le_max
    omega
  have hx_lt_53 : x < 53 ^ 9 := lt_trans hnode_le_max (by decide)
  have hx_lt_B2 : x < (B + 1) * (B + 1) := lt_trans hnode_le_max (by decide)
  have hpsi_split := M847f.LogSplit.psi_nat_eq_rough_add_smooth x
  have hsmooth_nn : 0 ≤ ∑ n ∈ (range (x + 1)).filter (fun n => ¬ n.Coprime wheel), (ArithmeticFunction.vonMangoldt n : ℝ) :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  obtain ⟨V, hV, hsplit⟩ := M847f.LogSplit.rough_vonMangoldt_split wheel B (by decide)
  have hrough_eq : (∑ n ∈ range (x + 1), M847f.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n) =
      (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) +
      (∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
        M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n) := by
    have h1 : (∑ n ∈ range (x + 1), M847f.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ range (x + 1), ((M847f.LogSplit.D (M847f.LogSplit.shortFactors (M847f.LogSplit.rough wheel ArithmeticFunction.zeta) B) * V) n +
          M847f.LogSplit.D (M847f.LogSplit.rough wheel ArithmeticFunction.moebius *
            M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel ArithmeticFunction.zeta) B) n) :=
      Finset.sum_congr rfl (fun n hn => hsplit n (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hx_lt_B2))
    rw [h1, Finset.sum_add_distrib]; congr 1
    have h2 : (∑ n ∈ range (x + 1), (M847f.LogSplit.D (M847f.LogSplit.shortFactors (M847f.LogSplit.rough wheel ArithmeticFunction.zeta) B) * V) n) =
        ∑ n ∈ range (x + 1), ∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n :=
      Finset.sum_congr rfl (fun n hn => M847f.LogSplit.short_expansion B (by decide) V hV n
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hx_lt_53))
    rw [h2, Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
  have hlarge := M847f.LargeGrouped.large_bound_lower roughMu
    (fun d hd => roughMu_eq hd)
    M847f.WheelLift.wheel47_error
    (fun c b u0 ρ E L0 hb hu0 hl h => M847f.LogAbel.weighted c hb hu0 hl h)
    hnode_ge_B hx_div
  have hmc := mobius_const_of_zero hD_le hD_zero
  have hcur_ge : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) - 1 ≤ (x : ℝ) := by
    have h1 : Real.exp ((((j0 + 2 * u : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) - 1 < (x : ℝ) := Nat.sub_one_lt_floor _
    rw [add_div] at h1; exact h1.le
  have hcur_le : (x : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) := by
    have h1 : (x : ℝ) ≤ Real.exp ((((j0 + 2 * u : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    rwa [add_div] at h1
  have hnext_le : (xNext : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ)) := by
    have h1 : (xNext : ℝ) ≤ Real.exp ((((j0 + 2 * u + 1 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    have heq : (((j0 + 2 * u + 1 : ℕ) : ℝ) + 1 / 2) / (M : ℝ) =
        ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ) := by push_cast; ring
    rwa [heq] at h1
  have hlog_cur_ge := (M847f.MonotonicityBridge.node_log_bounds (j := j0 + 2 * u) (by dsimp [jMin] at *; omega)).1
  have hlogB_div : ((34 * M847f.RoundedLog.log2Lo56 : ℕ) : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) := by
    rw [div_le_iff₀ (by norm_num [Q56])]; linarith [logB_bounds56.1]
  have hH_ubR : (mob.H_lo : ℝ) / (Q56 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by norm_num [Q56])]
    have : (mob.H_lo : ℝ) ≤ ((2 * Q56 : ℕ) : ℝ) := by exact_mod_cast hH_ub
    push_cast at this; linarith
  obtain ⟨-, hHlo, _, hM_v, _, hLhi, hA_v, hAL_v⟩ := hmob
  have haff := tileAffineBoundsLoThetaStep1_spec
    (j0 := j0) (K := K) (X0_lo := X0_lo) (X0_hi := X0_hi) (Xnext_end_hi := Xnext_end_hi)
    (H_lo := mob.H_lo) (M_int := mob.M_int) (L_hi := mob.L_hi) (A_int := mob.A_int) (AL_lo := mob.AL_lo)
    (wcB := M847f.Wheel17.wheelCount wheel (B : ℝ)) (logBLo56 := 34 * M847f.RoundedLog.log2Lo56)
    (H_r := H_real roughMu mob.D) (M_r := M_real roughMu mob.D) (L_r := L_real roughMu mob.D)
    (A_r := A_real roughMu mob.D) (AL_r := AL_real roughMu mob.D)
    (by dsimp [M, jMin] at *; omega) (by dsimp [jMax] at *; omega) hK1 hKmax hX_lo hX_hi
    hHlo hH_ubR hM_v hLhi hA_v hAL_v hlogB_div
    u hu hcur_ge hcur_le hx_pos hlog_cur_ge hnext_gt1 hnext_end hnext_le
  dsimp only at haff; rw [← hAB] at haff
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hcomb : (840 * M : ℝ) * ((xNext : ℝ) - (thetaBudget (xNext : ℝ) - (1023 / 1000 : ℝ) * Real.sqrt (xNext : ℝ))) ≤
      (840 * M : ℝ) * Chebyshev.psi (x : ℝ) := by
    rw [hmc.1, hmc.2.1, hmc.2.2.1, hmc.2.2.2.1, hmc.2.2.2.2] at hlarge
    have hlarge' : alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu mob.D
        + alpha47 * (B : ℝ) * M_real roughMu mob.D
        - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu mob.D
        - err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu mob.D - AL_real roughMu mob.D) ≤
        ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n := by
      have hwc : M847f.LargeGrouped.wheelCount wheel (B : ℝ) = M847f.Wheel17.wheelCount wheel (B : ℝ) := rfl
      rw [hwc] at hlarge
      have hsum_d : (∑ n ∈ range (x + 1), M847f.LargeGrouped.D (M847f.LargeGrouped.rough wheel (ArithmeticFunction.moebius : M847f.LargeGrouped.AF) *
          M847f.LargeGrouped.largeFactors (M847f.LargeGrouped.rough wheel (ArithmeticFunction.zeta : M847f.LargeGrouped.AF)) B) n) =
        ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n :=
        Finset.sum_congr rfl (fun n _ => lg_D_large_eq wheel B n)
      rwa [hsum_d] at hlarge
    have hpsi_ge :
        (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) +
        (alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu mob.D
          + alpha47 * (B : ℝ) * M_real roughMu mob.D
          - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu mob.D
          - err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu mob.D - AL_real roughMu mob.D)) ≤
        Chebyshev.psi (x : ℝ) := by
      linarith [hpsi_split, hsmooth_nn, hrough_eq, hlarge']
    have hmul := mul_le_mul_of_nonneg_left hpsi_ge hMpos.le
    linarith [hmul, hshort, hswar, haff]
  exact le_of_mul_le_mul_left hcomb hMpos

def oddStepFnLo (hasK7 isEven : Bool) (p3 p5 p7 v : ℕ) : ℕ :=
  let f3d := fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)
  let f5d := fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)
  let fv7 := if hasK7 then fvCoarse isEven (gk 7) p7 v else 0
  let c7b := if hasK7 then (if isEven then (840 * off - 3) + 120 * (4 * p7) else (840 * off - 3) + 120 * (4 * p7 - 2)) else 0
  ((840 * off - 3) + 280 * p3) * f3d + 280 * fk 3 (p3 + 2 * v + 1) +
    ((840 * off - 3) + 168 * p5) * f5d + 168 * fk 5 (p5 + 2 * v + 1) +
    c7b * fv7 + v * (560 * f3d + 336 * f5d + 240 * fv7)

def oddTailFnLo (hasK7 isEven : Bool) (p3 p5 p7 v : ℕ) : ℕ :=
  let hi3 := fk 3 (p3 + 2 * v + 1)
  let hi5 := fk 5 (p5 + 2 * v + 1)
  let fv7 := if hasK7 then fvCoarse isEven (gk 7) p7 v else 0
  let c7b := if hasK7 then (if isEven then (840 * off - 3) + 120 * (4 * p7) else (840 * off - 3) + 120 * (4 * p7 - 2)) else 0
  ((840 * off - 3) + 280 * p3 + 280) * hi3 +
    ((840 * off - 3) + 168 * p5 + 168) * hi5 +
    c7b * fv7 + v * (560 * hi3 + 336 * hi5 + 240 * fv7)

def evenStepFnLo (hasK8 isEven : Bool) (p2 p4 p6 p8 v : ℕ) : ℕ :=
  let f2d := fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)
  let f4d := fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)
  let fv6 := fvCoarse isEven (gk 6) p6 v
  let fv8 := if hasK8 then fvCoarse isEven (gk 8) p8 v else 0
  let c6b := if isEven then 140 * (6 * off + 24 + 4 * p6) else 140 * (6 * off + 24 + (4 * p6 - 2))
  let c8b := if hasK8 then (if isEven then 105 * (8 * off + 32 + 4 * p8) else 105 * (8 * off + 32 + (4 * p8 - 2))) else 0
  (420 * (2 * off + 2 + p2)) * f2d + 420 * fk 2 (p2 + 2 * v + 1) +
    (210 * (4 * off + 4 + p4)) * f4d + 210 * fk 4 (p4 + 2 * v + 1) +
    c6b * fv6 + c8b * fv8 + v * (840 * f2d + 420 * f4d + 280 * fv6 + 210 * fv8)

def evenTailFnLo (hasK8 isEven : Bool) (p2 p4 p6 p8 v : ℕ) : ℕ :=
  let hi2 := fk 2 (p2 + 2 * v + 1)
  let hi4 := fk 4 (p4 + 2 * v + 1)
  let fv6 := fvCoarse isEven (gk 6) p6 v
  let fv8 := if hasK8 then fvCoarse isEven (gk 8) p8 v else 0
  let c6b := if isEven then 140 * (6 * off + 24 + 4 * p6) else 140 * (6 * off + 24 + (4 * p6 - 2))
  let c8b := if hasK8 then (if isEven then 105 * (8 * off + 32 + 4 * p8) else 105 * (8 * off + 32 + (4 * p8 - 2))) else 0
  (420 * (2 * off + 2 + p2) + 420) * hi2 +
    (210 * (4 * off + 4 + p4) + 210) * hi4 +
    c6b * fv6 + c8b * fv8 + v * (840 * hi2 + 420 * hi4 + 280 * fv6 + 210 * fv8)

theorem oddTailFnLo_le (hasK7 isEven : Bool) (p3 p5 p7 v : ℕ) :
    oddTailFnLo hasK7 isEven p3 p5 p7 v ≤ oddStepFnLo hasK7 isEven p3 p5 p7 v := by
  dsimp only [oddTailFnLo, oddStepFnLo]
  have h3a : ((840 * off - 3) + 280 * p3 + 280) * fk 3 (p3 + 2 * v + 1) ≤
      ((840 * off - 3) + 280 * p3) * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) + 280 * fk 3 (p3 + 2 * v + 1) := by
    nlinarith
  have h5a : ((840 * off - 3) + 168 * p5 + 168) * fk 5 (p5 + 2 * v + 1) ≤
      ((840 * off - 3) + 168 * p5) * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) + 168 * fk 5 (p5 + 2 * v + 1) := by
    nlinarith
  have hlin : v * (560 * fk 3 (p3 + 2 * v + 1) + 336 * fk 5 (p5 + 2 * v + 1) +
        240 * (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0)) ≤
      v * (560 * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) +
        336 * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) +
        240 * (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0)) := by
    apply Nat.mul_le_mul_left; omega
  omega

theorem evenTailFnLo_le (hasK8 isEven : Bool) (p2 p4 p6 p8 v : ℕ) :
    evenTailFnLo hasK8 isEven p2 p4 p6 p8 v ≤ evenStepFnLo hasK8 isEven p2 p4 p6 p8 v := by
  dsimp only [evenTailFnLo, evenStepFnLo]
  have h2a : (420 * (2 * off + 2 + p2) + 420) * fk 2 (p2 + 2 * v + 1) ≤
      420 * (2 * off + 2 + p2) * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) + 420 * fk 2 (p2 + 2 * v + 1) := by
    nlinarith
  have h4a : (210 * (4 * off + 4 + p4) + 210) * fk 4 (p4 + 2 * v + 1) ≤
      210 * (4 * off + 4 + p4) * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) + 210 * fk 4 (p4 + 2 * v + 1) := by
    nlinarith
  have hlin : v * (840 * fk 2 (p2 + 2 * v + 1) + 420 * fk 4 (p4 + 2 * v + 1) +
        280 * fvCoarse isEven (gk 6) p6 v +
        210 * (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0)) ≤
      v * (840 * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) +
        420 * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) +
        280 * fvCoarse isEven (gk 6) p6 v +
        210 * (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0)) := by
    apply Nat.mul_le_mul_left; omega
  omega

theorem tileDeltaOddLo_spec {bd : BaseData} {gctx : GridCtx}
    (hgctx : gctx.Valid bd) {hasK7 isEven : Bool} {p3 p5 p7 raw3 raw5 raw7 : ℕ}
    (hp3_le : p3 < 2 ^ 29) (hp5_le : p5 < 2 ^ 29) (hp7_le : p7 < 2 ^ 26)
    (h3lt : ∀ i < 2048, fk 3 (p3 + i) < 2 ^ 24)
    (h3lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw3) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)))
    (h3hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw3) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1)))
    (h5lt : ∀ i < 2048, fk 5 (p5 + i) < 2 ^ 24)
    (h5lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw5) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)))
    (h5hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw5) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1)))
    (h7lt : hasK7 = true → ∀ i < 512, gk 7 (p7 + i) < 2 ^ 24)
    (h7w : hasK7 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 7) p7)) :
    tileDeltaOddLo gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7 =
      word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven p3 p5 p7 v) ∧
    (∀ u < 1024, (∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven p3 p5 p7 v) < 2 ^ 94) ∧
    tileTailOddLo gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7 =
      word (2 ^ 96) 1024 (oddTailFnLo hasK7 isEven p3 p5 p7) := by
  obtain ⟨hgb96, hgcap96, -, -, -, hm24, hsmF, hsmC,
    hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9, -, -, -, -, -⟩ := hgctx
  have hfv7_lt : ∀ v < 1024, (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 24 := fun v hv => by
    cases hasK7 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
    | true =>
      simp only [↓reduceIte]; dsimp only [fvCoarse]
      split_ifs <;> first | exact h7lt rfl (v / 2) (by omega) | decide
  have hf3d_lt : ∀ v < 1024, fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h3lt (2 * v) (by omega); have b := h3lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hf5d_lt : ∀ v < 1024, fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h5lt (2 * v) (by omega); have b := h5lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hoddLin_lt : ∀ v < 1024,
      560 * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) +
      336 * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) +
      240 * (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 40 := fun v hv => by
    have a := hf3d_lt v hv; have b := hf5d_lt v hv; have c := hfv7_lt v hv; omega
  have htailLin_lt : ∀ v < 1024,
      560 * fk 3 (p3 + 2 * v + 1) + 336 * fk 5 (p5 + 2 * v + 1) +
      240 * (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 40 := fun v hv => by
    have h1 := hoddLin_lt v hv; omega
  have hoddStep_lt : ∀ v < 1024, oddStepFnLo hasK7 isEven p3 p5 p7 v < 2 ^ 72 := fun v hv => by
    have a3 := hf3d_lt v hv; have b3 := h3lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b3
    have a5 := hf5d_lt v hv; have b5 := h5lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b5
    have a7 := hfv7_lt v hv; have hl := hoddLin_lt v hv
    have hoff_le : off < 2 ^ 26 := by decide
    have hc3 : (840 * off - 3) + 280 * p3 < 2 ^ 39 := by omega
    have hc5 : (840 * off - 3) + 168 * p5 < 2 ^ 39 := by omega
    have hc7 : (if hasK7 then (if isEven then (840 * off - 3) + 120 * (4 * p7) else (840 * off - 3) + 120 * (4 * p7 - 2)) else 0) < 2 ^ 39 := by
      split_ifs <;> omega
    have h1 : ((840 * off - 3) + 280 * p3) * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc3 a3) (by decide)
    have h2 : ((840 * off - 3) + 168 * p5) * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc5 a5) (by decide)
    have h3 : (if hasK7 then (if isEven then (840 * off - 3) + 120 * (4 * p7) else (840 * off - 3) + 120 * (4 * p7 - 2)) else 0) *
        (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc7 a7) (by decide)
    have h4 : v * (560 * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) +
        336 * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) + 240 * (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0)) < 2 ^ 50 :=
      lt_of_lt_of_le (nat_mul_lt hv hl) (by decide)
    dsimp only [oddStepFnLo]; omega
  have hv7_eq : (if hasK7 = true then (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
      if isEven = true then w else w <<< 96) else 0) =
      word (2 ^ 96) 1024 (fun v => if hasK7 = true then fvCoarse isEven (gk 7) p7 v else 0) := by
    cases hasK7 with
    | false => simp [word]
    | true => simp only [↓reduceIte]; exact h7w rfl
  have hdelta : tileDeltaOddLo gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7 =
        word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven p3 p5 p7 v) ∧
      ∀ u < 1024, (∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven p3 p5 p7 v) < 2 ^ 94 := by
    unfold tileDeltaOddLo; dsimp only
    rw [hsmF, hsmC, hm24, hgb96, hgcap96,
        hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9,
        h3lo, h3hi, h5lo, h5hi]
    dsimp only at hv7_eq; rw [hv7_eq]
    have hstep : (((840 * off - 3) + 280 * p3) *
          (word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1))) +
        280 * word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1)) +
        ((840 * off - 3) + 168 * p5) *
          (word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1))) +
        168 * word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1)) +
        (if hasK7 then (if isEven then (840 * off - 3) + 120 * (4 * p7) else (840 * off - 3) + 120 * (4 * p7 - 2)) else 0) *
          word (2 ^ 96) 1024 (fun v => if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) +
        M847f.Spread96.mulIndex10 (M847f.Spread96.bitMask10 0) (M847f.Spread96.bitMask10 1) (M847f.Spread96.bitMask10 2)
          (M847f.Spread96.bitMask10 3) (M847f.Spread96.bitMask10 4) (M847f.Spread96.bitMask10 5) (M847f.Spread96.bitMask10 6)
          (M847f.Spread96.bitMask10 7) (M847f.Spread96.bitMask10 8) (M847f.Spread96.bitMask10 9)
          (560 * (word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1))) +
           336 * (word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1))) +
           240 * word (2 ^ 96) 1024 (fun v => if hasK7 then fvCoarse isEven (gk 7) p7 v else 0))) =
        word (2 ^ 96) 1024 (oddStepFnLo hasK7 isEven p3 p5 p7) := by
      simp only [M847f.Stage1.word_add, M847f.Stage1.word_mul_left]
      rw [M847f.Spread96.mulIndex10_spec _ hoddLin_lt, M847f.Stage1.word_add]; rfl
    rw [hstep]
    exact prefixes96_of_lt94 (oddStepFnLo hasK7 isEven p3 p5 p7) hoddStep_lt
  have htail : tileTailOddLo gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7 =
      word (2 ^ 96) 1024 (oddTailFnLo hasK7 isEven p3 p5 p7) := by
    unfold tileTailOddLo; dsimp only
    rw [hsmF, hsmC, hm24,
        hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9,
        h3hi, h5hi]
    dsimp only at hv7_eq; rw [hv7_eq]
    simp only [M847f.Stage1.word_add, M847f.Stage1.word_mul_left]
    rw [M847f.Spread96.mulIndex10_spec _ htailLin_lt, M847f.Stage1.word_add]; rfl
  exact ⟨hdelta.1, hdelta.2, htail⟩

theorem tileDeltaEvenLo_spec {bd : BaseData} {gctx : GridCtx}
    (hgctx : gctx.Valid bd) {hasK8 isEven : Bool} {p2 p4 p6 p8 raw2 raw4 raw6 raw8 : ℕ}
    (hp2_le : p2 < 2 ^ 29) (hp4_le : p4 < 2 ^ 29) (hp6_le : p6 < 2 ^ 26) (hp8_le : p8 < 2 ^ 25)
    (h2lt : ∀ i < 2048, fk 2 (p2 + i) < 2 ^ 24)
    (h2lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw2) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)))
    (h2hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw2) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1)))
    (h4lt : ∀ i < 2048, fk 4 (p4 + i) < 2 ^ 24)
    (h4lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw4) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)))
    (h4hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw4) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1)))
    (h6lt : ∀ i < 512, gk 6 (p6 + i) < 2 ^ 24)
    (h6w : (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw6;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6))
    (h8lt : hasK8 = true → ∀ i < 512, gk 8 (p8 + i) < 2 ^ 24)
    (h8w : hasK8 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 8) p8)) :
    tileDeltaEvenLo gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8 =
      word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven p2 p4 p6 p8 v) ∧
    (∀ u < 1024, (∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven p2 p4 p6 p8 v) < 2 ^ 94) ∧
    tileTailEvenLo gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8 =
      word (2 ^ 96) 1024 (evenTailFnLo hasK8 isEven p2 p4 p6 p8) := by
  obtain ⟨hgb96, hgcap96, -, -, -, hm24, hsmF, hsmC,
    hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9, -, -, -, -, -⟩ := hgctx
  have hfv6_lt : ∀ v < 1024, fvCoarse isEven (gk 6) p6 v < 2 ^ 24 := fun v hv => by
    dsimp only [fvCoarse]; split_ifs; exact h6lt (v / 2) (by omega); decide; exact h6lt (v / 2) (by omega); decide
  have hfv8_lt : ∀ v < 1024, (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 24 := fun v hv => by
    cases hasK8 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
    | true =>
      simp only [↓reduceIte]; dsimp only [fvCoarse]
      split_ifs <;> first | exact h8lt rfl (v / 2) (by omega) | decide
  have hf2d_lt : ∀ v < 1024, fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h2lt (2 * v) (by omega); have b := h2lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hf4d_lt : ∀ v < 1024, fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h4lt (2 * v) (by omega); have b := h4lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hevenLin_lt : ∀ v < 1024,
      840 * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) +
      420 * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) +
      280 * fvCoarse isEven (gk 6) p6 v +
      210 * (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 40 := fun v hv => by
    have a := hf2d_lt v hv; have b := hf4d_lt v hv; have c := hfv6_lt v hv; have d := hfv8_lt v hv; omega
  have htailLin_lt : ∀ v < 1024,
      840 * fk 2 (p2 + 2 * v + 1) + 420 * fk 4 (p4 + 2 * v + 1) +
      280 * fvCoarse isEven (gk 6) p6 v +
      210 * (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 40 := fun v hv => by
    have h1 := hevenLin_lt v hv; omega
  have hevenStep_lt : ∀ v < 1024, evenStepFnLo hasK8 isEven p2 p4 p6 p8 v < 2 ^ 72 := fun v hv => by
    have a2 := hf2d_lt v hv; have b2 := h2lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b2
    have a4 := hf4d_lt v hv; have b4 := h4lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b4
    have a6 := hfv6_lt v hv; have a8 := hfv8_lt v hv; have hl := hevenLin_lt v hv
    have hoff_le : off < 2 ^ 26 := by decide
    have hc2 : 420 * (2 * off + 2 + p2) < 2 ^ 39 := by omega
    have hc4 : 210 * (4 * off + 4 + p4) < 2 ^ 39 := by omega
    have hc6 : (if isEven then 140 * (6 * off + 24 + 4 * p6) else 140 * (6 * off + 24 + (4 * p6 - 2))) < 2 ^ 39 := by
      split_ifs <;> omega
    have hc8 : (if hasK8 then (if isEven then 105 * (8 * off + 32 + 4 * p8) else 105 * (8 * off + 32 + (4 * p8 - 2))) else 0) < 2 ^ 39 := by
      split_ifs <;> omega
    have h1 : (420 * (2 * off + 2 + p2)) * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc2 a2) (by decide)
    have h2 : (210 * (4 * off + 4 + p4)) * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc4 a4) (by decide)
    have h3 : (if isEven then 140 * (6 * off + 24 + 4 * p6) else 140 * (6 * off + 24 + (4 * p6 - 2))) *
        fvCoarse isEven (gk 6) p6 v < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc6 a6) (by decide)
    have h4 : (if hasK8 then (if isEven then 105 * (8 * off + 32 + 4 * p8) else 105 * (8 * off + 32 + (4 * p8 - 2))) else 0) *
        (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc8 a8) (by decide)
    have h5 : v * (840 * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) +
        420 * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) +
        280 * fvCoarse isEven (gk 6) p6 v +
        210 * (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0)) < 2 ^ 50 :=
      lt_of_lt_of_le (nat_mul_lt hv hl) (by decide)
    dsimp only [evenStepFnLo]; omega
  have hv8_eq : (if hasK8 = true then (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
      if isEven = true then w else w <<< 96) else 0) =
      word (2 ^ 96) 1024 (fun v => if hasK8 = true then fvCoarse isEven (gk 8) p8 v else 0) := by
    cases hasK8 with
    | false => simp [word]
    | true => simp only [↓reduceIte]; exact h8w rfl
  have hdelta : tileDeltaEvenLo gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8 =
        word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven p2 p4 p6 p8 v) ∧
      ∀ u < 1024, (∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven p2 p4 p6 p8 v) < 2 ^ 94 := by
    unfold tileDeltaEvenLo; dsimp only
    rw [hsmF, hsmC, hm24, hgb96, hgcap96,
        hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9,
        h2lo, h2hi, h4lo, h4hi]
    dsimp only at h6w hv8_eq; rw [h6w, hv8_eq]
    have hstep : ((420 * (2 * off + 2 + p2)) *
          (word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1))) +
        420 * word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1)) +
        (210 * (4 * off + 4 + p4)) *
          (word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1))) +
        210 * word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1)) +
        (if isEven then 140 * (6 * off + 24 + 4 * p6) else 140 * (6 * off + 24 + (4 * p6 - 2))) *
          word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6) +
        (if hasK8 then (if isEven then 105 * (8 * off + 32 + 4 * p8) else 105 * (8 * off + 32 + (4 * p8 - 2))) else 0) *
          word (2 ^ 96) 1024 (fun v => if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) +
        M847f.Spread96.mulIndex10 (M847f.Spread96.bitMask10 0) (M847f.Spread96.bitMask10 1) (M847f.Spread96.bitMask10 2)
          (M847f.Spread96.bitMask10 3) (M847f.Spread96.bitMask10 4) (M847f.Spread96.bitMask10 5) (M847f.Spread96.bitMask10 6)
          (M847f.Spread96.bitMask10 7) (M847f.Spread96.bitMask10 8) (M847f.Spread96.bitMask10 9)
          (840 * (word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1))) +
           420 * (word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1))) +
           280 * word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6) +
           210 * word (2 ^ 96) 1024 (fun v => if hasK8 then fvCoarse isEven (gk 8) p8 v else 0))) =
        word (2 ^ 96) 1024 (evenStepFnLo hasK8 isEven p2 p4 p6 p8) := by
      simp only [M847f.Stage1.word_add, M847f.Stage1.word_mul_left]
      rw [M847f.Spread96.mulIndex10_spec _ hevenLin_lt, M847f.Stage1.word_add]; rfl
    rw [hstep]
    exact prefixes96_of_lt94 (evenStepFnLo hasK8 isEven p2 p4 p6 p8) hevenStep_lt
  have htail : tileTailEvenLo gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8 =
      word (2 ^ 96) 1024 (evenTailFnLo hasK8 isEven p2 p4 p6 p8) := by
    unfold tileTailEvenLo; dsimp only
    rw [hsmF, hsmC, hm24,
        hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9,
        h2hi, h4hi]
    dsimp only at h6w hv8_eq; rw [h6w, hv8_eq]
    simp only [M847f.Stage1.word_add, M847f.Stage1.word_mul_left]
    rw [M847f.Spread96.mulIndex10_spec _ htailLin_lt, M847f.Stage1.word_add]; rfl
  exact ⟨hdelta.1, hdelta.2, htail⟩

theorem word96_sub_eq {d t : ℕ → ℕ} (hle : ∀ u < 1024, t u ≤ d u) :
    word (2 ^ 96) 1024 d - word (2 ^ 96) 1024 t = word (2 ^ 96) 1024 (fun u => d u - t u) := by
  have hadd : word (2 ^ 96) 1024 (fun u => d u - t u) + word (2 ^ 96) 1024 t = word (2 ^ 96) 1024 d := by
    rw [M847f.BlockMul.word_add]
    exact M847f.BlockMul.word_congr (fun u hu => Nat.sub_add_cancel (hle u hu))
  exact Nat.sub_eq_of_eq_add hadd.symm

theorem word96_split_head_tail {f : ℕ → ℕ} (hf0 : f 0 < 2 ^ 96) :
    (word (2 ^ 96) 1024 f) &&& ((1 : ℕ) <<< 96 - 1) = f 0 ∧
    (word (2 ^ 96) 1024 f) >>> 96 = word (2 ^ 96) 1024 (fun u => if u < 1023 then f (u + 1) else 0) := by
  have hsp : word (2 ^ 96) 1024 f = f 0 + 2 ^ 96 * word (2 ^ 96) 1023 (fun j => f (1 + j)) := by
    have h := M847f.BlockMul.word_split (2 ^ 96) 1 1023 f
    simpa [word, pow_one] using h
  have hmask : ((1 : ℕ) <<< 96 - 1) = 2 ^ 96 - 1 := by decide
  constructor
  · rw [hmask, Nat.and_two_pow_sub_one_eq_mod, hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]
  · rw [Nat.shiftRight_eq_div_pow, hsp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hf0, zero_add]
    have hpad : word (2 ^ 96) 1024 (fun u => if u < 1023 then f (u + 1) else 0) =
        word (2 ^ 96) 1023 (fun u => if u < 1023 then f (u + 1) else 0) +
        (2 ^ 96) ^ 1023 * word (2 ^ 96) 1 (fun j => if 1023 + j < 1023 then f (1023 + j + 1) else 0) :=
      M847f.BlockMul.word_split (2 ^ 96) 1023 1 _
    rw [hpad]
    have hz : word (2 ^ 96) 1 (fun j => if 1023 + j < 1023 then f (1023 + j + 1) else 0) = 0 := by
      simp [word]
    rw [hz, mul_zero, add_zero]
    apply M847f.BlockMul.word_congr
    intro u hu
    rw [ite_eq_left (by omega : u < 1023), Nat.add_comm 1 u]

theorem tileCheckSwarLo_spec {bd : BaseData} {gctx : GridCtx} (hgctx : gctx.Valid bd)
    {K baseOdd baseEven deltaOdd deltaEven : ℕ} {A_tile B_tile : ℤ} {dOdd dEven : ℕ → ℕ}
    (hK1024 : K ≤ 1024)
    (hdOdd : deltaOdd = word (2 ^ 96) 1024 dOdd) (hOddLt : ∀ u < 1024, dOdd u < 2 ^ 94)
    (hdEven : deltaEven = word (2 ^ 96) 1024 dEven) (hEvenLt : ∀ u < 1024, dEven u < 2 ^ 94)
    (hok : tileCheckSwarLo gctx K A_tile B_tile baseOdd baseEven deltaOdd deltaEven = true) :
    ∀ u < K, (A_tile : ℝ) + (B_tile : ℝ) * (u : ℝ) ≤
      ((baseOdd + dOdd u : ℕ) : ℝ) - ((baseEven + dEven u : ℕ) : ℝ) := by
  obtain ⟨-, -, hgones96, hgguard96, hgidx96, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hgctx
  unfold tileCheckSwarLo at hok; dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨hCneg, hCpos⟩, hswar⟩ := hok
  rw [hdOdd, hdEven, hgones96, hgguard96, hgidx96] at hswar
  have h := M847f.Stage3.swar_tile_ineq
    (fun f0 g0 hf0 hg0 hc => M847f.PackedRank.all_le 95 1024 (2 ^ 96) rfl f0 g0 hf0 hg0 hc)
    (baseOdd := baseEven) (baseEven := baseOdd) (A_tile := -A_tile) (B_tile := -B_tile)
    (deltaOdd := dEven) (deltaEven := dOdd)
    hK1024 hEvenLt hOddLt (by simpa [neg_neg] using hCneg) (by simpa [neg_neg] using hCpos)
    (by simpa [neg_neg] using hswar)
  intro u hu
  have hu' := h u hu; push_cast at hu' ⊢; linarith

theorem pos6Lo_adv_eq (r K : ℕ) :
    pos6Lo (r + K) = pos6Lo r + (if ((jMin + 2 * r) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  have hpar : (jMin + 2 * r) % 4 = 0 ∨ (jMin + 2 * r) % 4 = 2 := by dsimp [jMin]; omega
  rcases hpar with h0 | h2
  · have hb : ((jMin + 2 * r) % 4 == 0) = true := by simp [h0]
    rw [ite_eq_left hb]; dsimp [pos6Lo, jMin, off, r0, R] at h0 ⊢; omega
  · have hb : ¬ ((jMin + 2 * r) % 4 == 0) = true := by simp [h2]
    rw [ite_eq_right hb]; dsimp [pos6Lo, jMin, off, r0, R] at h2 ⊢; omega

theorem pos7Lo_eq_zero {r : ℕ} (hr : r ≤ rK7Lo) : pos7Lo r = 0 := by
  unfold pos7Lo; rw [ite_eq_right (by dsimp [rK7Lo, jMin, off, r0, R] at hr ⊢; omega)]

theorem pos7Lo_eq_pos {r : ℕ} (hr : rK7Lo + 1 ≤ r) :
    pos7Lo r = ((jMin + 2 * r - 2) - 7 * off - 28) / 4 + 1 := by
  unfold pos7Lo; rw [ite_eq_left (by dsimp [rK7Lo, jMin, off, r0, R] at hr ⊢; omega)]

theorem pos7Lo_adv_eq (r K : ℕ) (hge : rK7Lo ≤ r) :
    pos7Lo (r + K) = pos7Lo r + (if ((jMin + 2 * r) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  by_cases hr0 : r = rK7Lo
  · subst hr0
    have hb : ((jMin + 2 * rK7Lo) % 4 == 0) = true := by decide
    rw [ite_eq_left hb, pos7Lo_eq_zero le_rfl]
    by_cases hK : K = 0
    · subst hK; simp [pos7Lo_eq_zero le_rfl]
    · rw [pos7Lo_eq_pos (by omega)]; dsimp [rK7Lo, jMin, off, r0, R]; omega
  · rw [pos7Lo_eq_pos (by omega), pos7Lo_eq_pos (by omega)]
    have hpar : (jMin + 2 * r) % 4 = 0 ∨ (jMin + 2 * r) % 4 = 2 := by dsimp [jMin]; omega
    rcases hpar with h0 | h2
    · have hb : ((jMin + 2 * r) % 4 == 0) = true := by simp [h0]
      rw [ite_eq_left hb]; dsimp [rK7Lo, jMin, off, r0, R] at hge h0 hr0 ⊢; omega
    · have hb : ¬ ((jMin + 2 * r) % 4 == 0) = true := by simp [h2]
      rw [ite_eq_right hb]; dsimp [rK7Lo, jMin, off, r0, R] at hge h2 hr0 ⊢; omega

theorem pos8Lo_eq_zero {r : ℕ} (hr : r ≤ rK8Lo) : pos8Lo r = 0 := by
  unfold pos8Lo; rw [ite_eq_right (by dsimp [rK8Lo, jMin, off, r0, R] at hr ⊢; omega)]

theorem pos8Lo_eq_pos {r : ℕ} (hr : rK8Lo + 1 ≤ r) :
    pos8Lo r = ((jMin + 2 * r - 2) - 8 * off) / 4 + 1 := by
  unfold pos8Lo; rw [ite_eq_left (by dsimp [rK8Lo, jMin, off, r0, R] at hr ⊢; omega)]

theorem pos8Lo_adv_eq (r K : ℕ) (hge : rK8Lo ≤ r) :
    pos8Lo (r + K) = pos8Lo r + (if ((jMin + 2 * r) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  by_cases hr0 : r = rK8Lo
  · subst hr0
    have hb : ((jMin + 2 * rK8Lo) % 4 == 0) = true := by decide
    rw [ite_eq_left hb, pos8Lo_eq_zero le_rfl]
    by_cases hK : K = 0
    · subst hK; simp [pos8Lo_eq_zero le_rfl]
    · rw [pos8Lo_eq_pos (by omega)]; dsimp [rK8Lo, jMin, off, r0, R]; omega
  · rw [pos8Lo_eq_pos (by omega), pos8Lo_eq_pos (by omega)]
    have hpar : (jMin + 2 * r) % 4 = 0 ∨ (jMin + 2 * r) % 4 = 2 := by dsimp [jMin]; omega
    rcases hpar with h0 | h2
    · have hb : ((jMin + 2 * r) % 4 == 0) = true := by simp [h0]
      rw [ite_eq_left hb]; dsimp [rK8Lo, jMin, off, r0, R] at hge h0 hr0 ⊢; omega
    · have hb : ¬ ((jMin + 2 * r) % 4 == 0) = true := by simp [h2]
      rw [ite_eq_right hb]; dsimp [rK8Lo, jMin, off, r0, R] at hge h2 hr0 ⊢; omega

theorem tileAdvanceStateLo_valid {pctx : ProfileCtx} (hp : pctx.Valid)
    {hasK7 hasK8 : Bool} {limit K : ℕ} {gs : GridStateLo}
    {raw2 raw3 raw4 raw5 raw6 raw7 raw8 : ℕ}
    {st2' st3' st4' st5' st6' st7' st8' : Stream24} {mob1 : MobState}
    (hlim : limit ≤ nGrid - 1) (hgs : gs.Valid) (hK : K ≤ 1024) (hKr : gs.r + K ≤ limit)
    (hk7_cond : (hasK7 = false → limit ≤ rK7Lo) ∧ (hasK7 = true → rK7Lo ≤ gs.r))
    (hk8_cond : (hasK8 = false → limit ≤ rK8Lo) ∧ (hasK8 = true → rK8Lo ≤ gs.r))
    (h2v : st2'.Valid (fk 2)) (h2b : st2'.baseIdx ≤ pos2Lo gs.r) (h2bb : st2'.blockBins = 65536)
    (h2tot : st2'.baseIdx + st2'.blocks.length * st2'.blockBins = st2End)
    (h2raw : raw2 = word (2 ^ 24) 2048 (fun i => fk 2 (pos2Lo gs.r + i)))
    (h2lt : ∀ i < 2048, fk 2 (pos2Lo gs.r + i) < 2 ^ 24)
    (h3v : st3'.Valid (fk 3)) (h3b : st3'.baseIdx ≤ pos3Lo gs.r) (h3bb : st3'.blockBins = 65536)
    (h3tot : st3'.baseIdx + st3'.blocks.length * st3'.blockBins = st3End)
    (h3raw : raw3 = word (2 ^ 24) 2048 (fun i => fk 3 (pos3Lo gs.r + i)))
    (h3lt : ∀ i < 2048, fk 3 (pos3Lo gs.r + i) < 2 ^ 24)
    (h4v : st4'.Valid (fk 4)) (h4b : st4'.baseIdx ≤ pos4Lo gs.r) (h4bb : st4'.blockBins = 65536)
    (h4tot : st4'.baseIdx + st4'.blocks.length * st4'.blockBins = st4End)
    (h4raw : raw4 = word (2 ^ 24) 2048 (fun i => fk 4 (pos4Lo gs.r + i)))
    (h4lt : ∀ i < 2048, fk 4 (pos4Lo gs.r + i) < 2 ^ 24)
    (h5v : st5'.Valid (fk 5)) (h5b : st5'.baseIdx ≤ pos5Lo gs.r) (h5bb : st5'.blockBins = 65536)
    (h5tot : st5'.baseIdx + st5'.blocks.length * st5'.blockBins = st5End)
    (h5raw : raw5 = word (2 ^ 24) 2048 (fun i => fk 5 (pos5Lo gs.r + i)))
    (h5lt : ∀ i < 2048, fk 5 (pos5Lo gs.r + i) < 2 ^ 24)
    (h6v : st6'.Valid (gk 6)) (h6b : st6'.baseIdx ≤ pos6Lo gs.r) (h6bb : st6'.blockBins = 16384)
    (h6tot : st6'.baseIdx + st6'.blocks.length * st6'.blockBins = st6End)
    (h6raw : raw6 = word (2 ^ 24) 512 (fun i => gk 6 (pos6Lo gs.r + i)))
    (h6lt : ∀ i < 512, gk 6 (pos6Lo gs.r + i) < 2 ^ 24)
    (h7v : st7'.Valid (gk 7)) (h7b : st7'.baseIdx ≤ pos7Lo gs.r) (h7bb : st7'.blockBins = 16384)
    (h7tot : st7'.baseIdx + st7'.blocks.length * st7'.blockBins = st7End)
    (h7raw : hasK7 = true → raw7 = word (2 ^ 24) 512 (fun i => gk 7 (pos7Lo gs.r + i)))
    (h7lt : hasK7 = true → ∀ i < 512, gk 7 (pos7Lo gs.r + i) < 2 ^ 24)
    (h8v : st8'.Valid (gk 8)) (h8b : st8'.baseIdx ≤ pos8Lo gs.r) (h8bb : st8'.blockBins = 16384)
    (h8tot : st8'.baseIdx + st8'.blocks.length * st8'.blockBins = st8End)
    (h8raw : hasK8 = true → raw8 = word (2 ^ 24) 512 (fun i => gk 8 (pos8Lo gs.r + i)))
    (h8lt : hasK8 = true → ∀ i < 512, gk 8 (pos8Lo gs.r + i) < 2 ^ 24)
    (hmob1 : mob1.Valid roughMu) :
    (tileAdvanceStateLo pctx hasK7 hasK8 ((jMin + 2 * gs.r) % 4 == 0) K gs
      (pos2Lo gs.r) (pos3Lo gs.r) (pos4Lo gs.r) (pos5Lo gs.r)
      (pos6Lo gs.r) (pos7Lo gs.r) (pos8Lo gs.r)
      raw2 raw3 raw4 raw5 raw6 raw7 raw8 st2' st3' st4' st5' st6' st7' st8' mob1).Valid := by
  obtain ⟨_, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8, -⟩ := hgs
  let isEven : Bool := (jMin + 2 * gs.r) % 4 == 0
  let nC := if isEven then (K + 1) / 2 else K / 2
  have hnC_le : nC ≤ 512 := by dsimp [nC]; split_ifs <;> omega
  have hu2 := pqLeaf24_update_fine hp hK h2raw h2lt
  have hu3 := pqLeaf24_update_fine hp hK h3raw h3lt
  have hu4 := pqLeaf24_update_fine hp hK h4raw h4lt
  have hu5 := pqLeaf24_update_fine hp hK h5raw h5lt
  have hu6 := pqLeaf24_update_coarse hp hnC_le h6raw h6lt
  have hp2_adv : pos2Lo gs.r + 2 * K = pos2Lo (gs.r + K) := by dsimp [pos2Lo, jMin, off, r0, R]; omega
  have hp3_adv : pos3Lo gs.r + 2 * K = pos3Lo (gs.r + K) := by dsimp [pos3Lo, jMin, off, r0, R]; omega
  have hp4_adv : pos4Lo gs.r + 2 * K = pos4Lo (gs.r + K) := by dsimp [pos4Lo, jMin, off, r0, R]; omega
  have hp5_adv : pos5Lo gs.r + 2 * K = pos5Lo (gs.r + K) := by dsimp [pos5Lo, jMin, off, r0, R]; omega
  have hp6_adv : pos6Lo gs.r + nC = pos6Lo (gs.r + K) := (pos6Lo_adv_eq gs.r K).symm
  have hP7Q7_adv :
      (let (dp7, dq7) := if hasK7 then pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw7 % ((1 : ℕ) <<< (24 * nC))) else (0, 0)
       gs.P7 + dp7 = ∑ i ∈ range (pos7Lo (gs.r + K)), gk 7 i ∧
       gs.Q7 + 4 * (dq7 + pos7Lo gs.r * dp7) = ∑ i ∈ range (pos7Lo (gs.r + K)), (4 * i) * gk 7 i) ∧
      pos7Lo gs.r ≤ pos7Lo (gs.r + K) := by
    cases hasK7 with
    | false =>
      have hle := hk7_cond.1 rfl
      have hz0 : pos7Lo gs.r = 0 := pos7Lo_eq_zero (by omega)
      have hz1 : pos7Lo (gs.r + K) = 0 := pos7Lo_eq_zero (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero, hz0, hz1, Finset.range_zero, Finset.sum_empty] at hP7 hQ7 ⊢
      exact ⟨⟨hP7, hQ7⟩, le_rfl⟩
    | true =>
      have hge := hk7_cond.2 rfl
      have hp7_adv : pos7Lo gs.r + nC = pos7Lo (gs.r + K) := (pos7Lo_adv_eq gs.r K hge).symm
      have hu7 := pqLeaf24_update_coarse hp hnC_le (h7raw rfl) (h7lt rfl)
      simp only [↓reduceIte]
      rw [← hP7, ← hQ7, hp7_adv] at hu7
      exact ⟨hu7, by omega⟩
  have hP8Q8_adv :
      (let (dp8, dq8) := if hasK8 then pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw8 % ((1 : ℕ) <<< (24 * nC))) else (0, 0)
       gs.P8 + dp8 = ∑ i ∈ range (pos8Lo (gs.r + K)), gk 8 i ∧
       gs.Q8 + 4 * (dq8 + pos8Lo gs.r * dp8) = ∑ i ∈ range (pos8Lo (gs.r + K)), (4 * i) * gk 8 i) ∧
      pos8Lo gs.r ≤ pos8Lo (gs.r + K) := by
    cases hasK8 with
    | false =>
      have hle := hk8_cond.1 rfl
      have hz0 : pos8Lo gs.r = 0 := pos8Lo_eq_zero (by omega)
      have hz1 : pos8Lo (gs.r + K) = 0 := pos8Lo_eq_zero (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hP8, hQ8, hz0, hz1, Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.mul_zero, le_rfl, and_self]
    | true =>
      have hge := hk8_cond.2 rfl
      have hu8 := pqLeaf24_update_coarse hp hnC_le (h8raw rfl) (h8lt rfl)
      have hp8_adv : pos8Lo gs.r + nC = pos8Lo (gs.r + K) := (pos8Lo_adv_eq gs.r K hge).symm
      simp only [↓reduceIte]
      exact ⟨⟨by rw [hP8, ← hp8_adv]; exact hu8.1, by rw [hQ8, ← hp8_adv]; exact hu8.2⟩, by omega⟩
  unfold GridStateLo.Valid tileAdvanceStateLo; dsimp only
  refine ⟨by omega,
    by rw [hP2, ← hp2_adv]; exact hu2.1, by rw [hQ2, ← hp2_adv]; exact hu2.2,
    by rw [hP3, ← hp3_adv]; exact hu3.1, by rw [hQ3, ← hp3_adv]; exact hu3.2,
    by rw [hP4, ← hp4_adv]; exact hu4.1, by rw [hQ4, ← hp4_adv]; exact hu4.2,
    by rw [hP5, ← hp5_adv]; exact hu5.1, by rw [hQ5, ← hp5_adv]; exact hu5.2,
    by rw [hP6, ← hp6_adv]; exact hu6.1, by rw [hQ6, ← hp6_adv]; exact hu6.2,
    hP7Q7_adv.1.1, hP7Q7_adv.1.2,
    hP8Q8_adv.1.1, hP8Q8_adv.1.2,
    h2v, le_trans h2b (by omega), h2bb, h2tot,
    h3v, le_trans h3b (by omega), h3bb, h3tot,
    h4v, le_trans h4b (by omega), h4bb, h4tot,
    h5v, le_trans h5b (by omega), h5bb, h5tot,
    h6v, le_trans h6b (by omega), h6bb, h6tot,
    h7v, le_trans h7b hP7Q7_adv.2, h7bb, h7tot,
    h8v, le_trans h8b hP8Q8_adv.2, h8bb, h8tot, hmob1⟩

end M69c.ThetaTileLoStep1
