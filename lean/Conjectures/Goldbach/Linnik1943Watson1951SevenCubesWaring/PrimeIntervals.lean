import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

namespace SevenCubesWaring

open Filter Finset
open scoped Topology

private noncomputable def mangoldtPrefix (q a N : ℕ) : ℝ :=
  ∑ k ∈ (range (N + 1)).filter (fun k => Nat.ModEq q k a),
    ArithmeticFunction.vonMangoldt k

private theorem prefix_sub_le_of_no_prime {q a L U : ℕ} (hLU : L ≤ U)
    (h : ∀ p : ℕ, L < p → p ≤ U → Nat.ModEq q p a → ¬ p.Prime) :
    mangoldtPrefix q a U - mangoldtPrefix q a L ≤
      Chebyshev.psi U - Chebyshev.theta U := by
  classical
  let S := (range (U + 1)).filter (fun k => Nat.ModEq q k a)
  let T := (range (L + 1)).filter (fun k => Nat.ModEq q k a)
  have hTS : T ⊆ S := by
    intro k hk
    simp only [T, S, mem_filter, mem_range] at hk ⊢
    exact ⟨hk.1.trans_le (Nat.succ_le_succ hLU), hk.2⟩
  have hsum : mangoldtPrefix q a U - mangoldtPrefix q a L =
      ∑ k ∈ S \ T, ArithmeticFunction.vonMangoldt k := by
    unfold mangoldtPrefix
    rw [sub_eq_iff_eq_add]
    exact (sum_sdiff hTS).symm
  rw [hsum, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro k hk
  simp only [S, T, Finset.mem_sdiff, mem_filter, mem_range] at hk
  have hLk : L < k := by
    by_contra! hkl
    exact hk.2 ⟨by omega, hk.1.2⟩
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,
    h k hLk (by omega) hk.1.2⟩

private theorem prefix_error_le {C x : ℝ} {q Y : ℕ}
    (hC : 0 ≤ C) (hx : 2 ≤ x) (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ x)
    (hY : 1 ≤ Y) (hYX : (Y : ℝ) ≤ 2 * x) :
    C * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 ≤
      32 * C * Real.sqrt x * Real.log x ^ 2 := by
  have hprod : 1 ≤ 2 * (q : ℝ) * (Y : ℝ) := by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    nlinarith [mul_le_mul hq' hY' (by norm_num) (by positivity)]
  have hlog : Real.log (2 * (q : ℝ) * (Y : ℝ)) ≤ 4 * Real.log x := by
    calc
      _ ≤ Real.log (x ^ 4) := by
        apply Real.log_le_log (by positivity)
        calc
          _ ≤ 2 * x * (2 * x) := by gcongr
          _ ≤ x ^ 4 := by
            nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x ^ 2 - 4 by nlinarith)]
      _ = _ := by rw [Real.log_pow]; norm_num
  have hsqrt : Real.sqrt (Y : ℝ) ≤ 2 * Real.sqrt x := by
    have hs := Real.sqrt_le_sqrt (hYX.trans (show 2 * x ≤ 4 * x by linarith))
    norm_num [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num)] at hs ⊢
    exact hs
  calc
    _ ≤ C * (2 * Real.sqrt x) * (4 * Real.log x) ^ 2 := by
      gcongr
      exact Real.log_nonneg hprod
    _ = _ := by ring

private theorem prime_power_error_le {x : ℝ} {U : ℕ}
    (hx : 2 ≤ x) (hlog : 1 ≤ Real.log x) (hU : 1 ≤ U) (hUx : (U : ℝ) ≤ 2 * x) :
    Chebyshev.psi U - Chebyshev.theta U ≤ 8 * Real.sqrt x * Real.log x ^ 2 := by
  have hsqrt : Real.sqrt (U : ℝ) ≤ 2 * Real.sqrt x := by
    have hs := Real.sqrt_le_sqrt (hUx.trans (show 2 * x ≤ 4 * x by linarith))
    norm_num [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num)] at hs ⊢
    exact hs
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hlog' : Real.log (U : ℝ) ≤ 2 * Real.log x := by
    calc
      _ ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) (hUx.trans (by nlinarith))
      _ = _ := by rw [Real.log_pow]; norm_num
  calc
    _ ≤ 2 * Real.sqrt (U : ℝ) * Real.log U := Chebyshev.psi_sub_theta_le hU'
    _ ≤ 2 * (2 * Real.sqrt x) * (2 * Real.log x) := by gcongr
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left
        (show Real.log x ≤ Real.log x ^ 2 by nlinarith) (Real.sqrt_nonneg x)
      linarith

theorem eventually_prime_in_progression {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ q a : ℕ, 0 < q → a.Coprime q →
      (q : ℝ) ≤ x ^ (1 / 4 : ℝ) →
      ∃ p : ℕ, p.Prime ∧ Nat.ModEq q p a ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (1 + ε) * x := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  have hsmall : Tendsto
      (fun x : ℝ => (64 * C + 8) * (Real.log x ^ 2 / x ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero.const_mul (64 * C + 8)
    simpa [Real.rpow_natCast] using hh
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2 / ε),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hsmall.eventually_lt_const (show 0 < ε / 2 by positivity)] with x hx hlarge hlog herr
  intro q a hq ha hqsize
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hrpow : (0 : ℝ) < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hqx : (q : ℝ) ≤ x := hqsize.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (1 / 4 : ℝ) ≤ 1 by norm_num))
  let L : ℕ := ⌊x⌋₊
  let U : ℕ := ⌊(1 + ε) * x⌋₊
  have hyx : x ≤ (1 + ε) * x := by nlinarith
  have hy2 : (1 + ε) * x ≤ 2 * x := by nlinarith
  have hy0 : 0 ≤ (1 + ε) * x := hx0.le.trans hyx
  have hL : 2 ≤ L := Nat.le_floor (by simpa using hx)
  have hLU : L ≤ U := Nat.floor_mono hyx
  have hU : 2 ≤ U := hL.trans hLU
  have hLx : (L : ℝ) ≤ x := Nat.floor_le hx0.le
  have hUx : (U : ℝ) ≤ (1 + ε) * x := Nat.floor_le hy0
  have hUlow : (1 + ε) * x < (U : ℝ) + 1 := Nat.lt_floor_add_one _
  have hwidth : ε / 2 * x ≤ (U : ℝ) - L := by
    have hmult : 2 ≤ x * ε := (div_le_iff₀ hε).mp hlarge
    nlinarith
  by_contra! hnone
  have hnop (p : ℕ) (hpL : L < p) (hpU : p ≤ U) (hpq : Nat.ModEq q p a) : ¬ p.Prime := by
    intro hpp
    exact (not_lt_of_ge ((show (p : ℝ) ≤ U by exact_mod_cast hpU).trans hUx))
      (hnone p hpp hpq (Nat.lt_of_floor_lt hpL))
  have hψ := (prefix_sub_le_of_no_prime hLU hnop).trans
    (prime_power_error_le hx hlog (by omega) (hUx.trans hy2))
  have hEL := (abs_le.mp (hAP q a L hq ha hL)).2.trans
    (prefix_error_le hC.le hx (by omega) hqx (by omega) (by linarith))
  have hEU := (abs_le.mp (hAP q a U hq ha hU)).1
  have hBU := prefix_error_le hC.le hx (by omega) hqx (by omega) (hUx.trans hy2)
  change mangoldtPrefix q a L - _ ≤ _ at hEL
  change -_ ≤ mangoldtPrefix q a U - _ at hEU
  have hmain : ((U : ℝ) - L) / (q.totient : ℝ) ≤
      (64 * C + 8) * Real.sqrt x * Real.log x ^ 2 := by
    rw [sub_div]
    linarith
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφx : (q.totient : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    (by exact_mod_cast Nat.totient_le q : (q.totient : ℝ) ≤ q).trans hqsize
  have hlargeErr := (div_le_iff₀ hφ).mp hmain
  have hweighted := hlargeErr.trans
    (mul_le_mul_of_nonneg_left hφx (by positivity :
      0 ≤ (64 * C + 8) * Real.sqrt x * Real.log x ^ 2))
  have hlogerr : (64 * C + 8) * Real.log x ^ 2 < (ε / 2) * x ^ (1 / 4 : ℝ) := by
    rw [← mul_div_assoc] at herr
    exact (div_lt_iff₀ hrpow).mp herr
  have hscaled := mul_lt_mul_of_pos_left hlogerr (Real.sqrt_pos.2 hx0)
  have hstrict : (64 * C + 8) * Real.sqrt x * Real.log x ^ 2 * x ^ (1 / 4 : ℝ) <
      (ε / 2) * x := by
    calc
      _ = Real.sqrt x * ((64 * C + 8) * Real.log x ^ 2) * x ^ (1 / 4 : ℝ) := by ring
      _ < Real.sqrt x * ((ε / 2) * x ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) :=
        mul_lt_mul_of_pos_right hscaled hrpow
      _ = _ := by
        rw [Real.sqrt_eq_rpow]
        calc
          _ = (ε / 2) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
          _ = _ := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, show (1 / 2 + 1 / 4 + 1 / 4 : ℝ) = 1 by norm_num,
              Real.rpow_one]
  exact (not_lt_of_ge hwidth) (hweighted.trans_lt hstrict)

private theorem coprime_six_of_residue {p : ℕ} (hp : Nat.ModEq 6 p 5) :
    p.Coprime 6 := by
  rw [Nat.coprime_iff_gcd_eq_one, hp.gcd_eq]
  decide

private theorem coprime_pred_three_of_residue {p : ℕ} (hp : Nat.ModEq 6 p 5) :
    (p - 1).Coprime 3 := by
  have hp3 : Nat.mod p 3 = 2 := hp.of_dvd (by decide : 3 ∣ 6)
  rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
  intro ⟨k, hk⟩
  have h := Nat.mod_add_div p 3
  change Nat.mod p 3 + 3 * (p / 3) = p at h
  rw [hp3] at h
  omega

private theorem exists_residue_cube_mul {q b m : ℕ} (hq : 0 < q)
    (hφ : q.totient.Coprime 3) (hb : b.Coprime q) (hm : m.Coprime q) :
    ∃ a : ℕ, a.Coprime q ∧ Nat.ModEq q (a ^ 3 * b) m := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hcard : (Nat.card (ZMod q)ˣ).Coprime 3 := by
    rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  let mU := ZMod.unitOfCoprime m hm
  let bU := ZMod.unitOfCoprime b hb
  obtain ⟨z, hz⟩ := (hcard.pow_left_bijective (G := (ZMod q)ˣ)).surjective (mU * bU⁻¹)
  change z ^ 3 = mU * bU⁻¹ at hz
  obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective (z : ZMod q)
  refine ⟨a, (ZMod.isUnit_iff_coprime a q).mp (ha.symm ▸ z.isUnit), ?_⟩
  have heq : z ^ 3 * bU = mU := by
    rw [hz, inv_mul_cancel_right]
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  simpa only [Nat.cast_mul, Nat.cast_pow, ha, Units.val_mul, Units.val_pow_eq_pow_val,
    mU, bU, ZMod.coe_unitOfCoprime] using congrArg (fun y : (ZMod q)ˣ => (y : ZMod q)) heq

private theorem exists_residue_cube_prime {p : ℕ} (hp : p.Prime)
    (hp6 : Nat.ModEq 6 p 5) (n : ℕ) : ∃ t : ℕ, Nat.ModEq p (t ^ 3) n := by
  by_cases hd : p ∣ n
  · exact ⟨0, by simpa using (Nat.modEq_zero_iff_dvd.mpr hd).symm⟩
  · have hφ : p.totient.Coprime 3 := by
      rw [Nat.totient_prime hp]
      exact coprime_pred_three_of_residue hp6
    obtain ⟨t, _, ht⟩ := exists_residue_cube_mul hp.pos hφ (Nat.coprime_one_left p)
      ((hp.coprime_iff_not_dvd.mpr hd).symm)
    exact ⟨t, by simpa using ht⟩

private theorem exists_watson_residue_at {n u v w : ℕ} (hu : u.Prime)
    (hu6 : Nat.ModEq 6 u 5) (huv : u.Coprime v) (huw : u.Coprime w) (hun : ¬ u ∣ n) :
    ∃ a : ℕ, a.Coprime (u ^ 2) ∧ Nat.ModEq (u ^ 2) (a ^ 3 * (v ^ 2 * w ^ 2) ^ 3) (4 * n) := by
  have hu3 : u.Coprime 3 :=
    Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) (coprime_six_of_residue hu6)
  have hu4 : (4 : ℕ).Coprime u := by
    simpa using ((Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6)
      (coprime_six_of_residue hu6)).symm.pow_left 2)
  have hφ : (u ^ 2).totient.Coprime 3 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, Nat.totient_prime_pow_succ hu 1, pow_one]
    exact hu3.mul_left (coprime_pred_three_of_residue hu6)
  have hb : ((v ^ 2 * w ^ 2) ^ 3).Coprime (u ^ 2) :=
    ((((huv.symm.pow_left 2).mul_left (huw.symm.pow_left 2)).pow_left 3).pow_right 2)
  have hn := (hu.coprime_iff_not_dvd.mpr hun).symm
  exact exists_residue_cube_mul (pow_pos hu.pos 2) hφ hb ((hu4.mul_left hn).pow_right 2)

theorem exists_watson_progression {n u v w : ℕ}
    (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (hu6 : Nat.ModEq 6 u 5) (hv6 : Nat.ModEq 6 v 5) (hw6 : Nat.ModEq 6 w 5)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hun : ¬ u ∣ n) (hvn : ¬ v ∣ n) (hwn : ¬ w ∣ n) :
    ∃ a : ℕ, a.Coprime (6 * (u * v * w) ^ 2) ∧
      ∀ p : ℕ, Nat.ModEq (6 * (u * v * w) ^ 2) p a →
        Nat.ModEq 6 p 5 ∧
        Nat.ModEq (u ^ 2) (p ^ 3 * (v ^ 2 * w ^ 2) ^ 3) (4 * n) ∧
        Nat.ModEq (v ^ 2) (p ^ 3 * (u ^ 2 * w ^ 2) ^ 3) (4 * n) ∧
        Nat.ModEq (w ^ 2) (p ^ 3 * (u ^ 2 * v ^ 2) ^ 3) (4 * n) := by
  have huv' := (Nat.coprime_primes hu hv).mpr huv
  have huw' := (Nat.coprime_primes hu hw).mpr huw
  have hvw' := (Nat.coprime_primes hv hw).mpr hvw
  have hUV := huv'.pow 2 2
  have hUW := huw'.pow 2 2
  have hVW := hvw'.pow 2 2
  have huv6 : (u * v * w).Coprime 6 :=
    (((coprime_six_of_residue hu6).mul_left (coprime_six_of_residue hv6)).mul_left
      (coprime_six_of_residue hw6))
  obtain ⟨au, hauc, hau⟩ := exists_watson_residue_at hu hu6 huv' huw' hun
  obtain ⟨av, havc, hav⟩ := exists_watson_residue_at hv hv6 huv'.symm hvw' hvn
  obtain ⟨aw, hawc, haw⟩ := exists_watson_residue_at hw hw6 huw'.symm hvw'.symm hwn
  obtain ⟨auv, hauvU, hauvV⟩ := Nat.chineseRemainder hUV au av
  obtain ⟨auvw, hauvwUV, hauvwW⟩ := Nat.chineseRemainder (hUW.mul_left hVW) auv aw
  obtain ⟨a, ha6, haUvw⟩ := Nat.chineseRemainder (huv6.pow_left 2).symm 5 auvw
  have huvwpow : (u * v * w) ^ 2 = u ^ 2 * v ^ 2 * w ^ 2 := by simp only [mul_pow]
  rw [huvwpow] at haUvw
  have hdu : u ^ 2 ∣ u ^ 2 * v ^ 2 * w ^ 2 :=
    (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hdv : v ^ 2 ∣ u ^ 2 * v ^ 2 * w ^ 2 :=
    (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hdw : w ^ 2 ∣ u ^ 2 * v ^ 2 * w ^ 2 := dvd_mul_left _ _
  have haU : Nat.ModEq (u ^ 2) a au :=
    (haUvw.of_dvd hdu).trans ((hauvwUV.of_dvd (dvd_mul_right _ _)).trans hauvU)
  have haV : Nat.ModEq (v ^ 2) a av :=
    (haUvw.of_dvd hdv).trans ((hauvwUV.of_dvd (dvd_mul_left _ _)).trans hauvV)
  have haW : Nat.ModEq (w ^ 2) a aw := (haUvw.of_dvd hdw).trans hauvwW
  have hcop {a b q : ℕ} (h : Nat.ModEq q a b) (hb : b.Coprime q) : a.Coprime q := by
    rwa [Nat.coprime_iff_gcd_eq_one, h.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
  refine ⟨a, ?_, ?_⟩
  · rw [huvwpow]
    exact (coprime_six_of_residue ha6).mul_right
      (((hcop haU hauc).mul_right (hcop haV havc)).mul_right (hcop haW hawc))
  intro p hpa
  have hp6 : Nat.ModEq 6 p 5 := (hpa.of_dvd (dvd_mul_right _ _)).trans ha6
  have hpsq : Nat.ModEq ((u * v * w) ^ 2) p a := hpa.of_dvd (dvd_mul_left _ _)
  rw [huvwpow] at hpsq
  have hpau := (hpsq.of_dvd hdu).trans haU
  have hpav := (hpsq.of_dvd hdv).trans haV
  have hpaw := (hpsq.of_dvd hdw).trans haW
  exact ⟨hp6, ((hpau.pow 3).mul_right _).trans hau, ((hpav.pow 3).mul_right _).trans hav,
    ((hpaw.pow 3).mul_right _).trans haw⟩

theorem exists_watson_last_cube {n u v w p : ℕ}
    (hu : u.Prime) (hv : v.Prime) (hw : w.Prime) (hp : p.Prime)
    (hu6 : Nat.ModEq 6 u 5) (hv6 : Nat.ModEq 6 v 5) (hw6 : Nat.ModEq 6 w 5) (hp6 : Nat.ModEq 6 p 5)
    (hpu : p ≠ u) (hpv : p ≠ v) (hpw : p ≠ w) :
    ∃ t : ℕ, t < 6 * p * (u * v * w) ∧ Nat.ModEq 3 t n ∧ Nat.ModEq p (t ^ 3) n ∧
      Nat.ModEq 2 t (n + 1) ∧ u * v * w ∣ t := by
  have huv6 : (u * v * w).Coprime 6 :=
    (((coprime_six_of_residue hu6).mul_left (coprime_six_of_residue hv6)).mul_left
      (coprime_six_of_residue hw6))
  have hpUvw : p.Coprime (u * v * w) :=
    (((Nat.coprime_primes hp hu).mpr hpu).mul_right ((Nat.coprime_primes hp hv).mpr hpv)).mul_right
      ((Nat.coprime_primes hp hw).mpr hpw)
  have hp6' := coprime_six_of_residue hp6
  obtain ⟨rₚ, hrₚ⟩ := exists_residue_cube_prime hp hp6 n
  obtain ⟨r, hr6, hrp⟩ := Nat.chineseRemainder hp6'.symm (n + 3) rₚ
  have hc : (6 * p).Coprime (u * v * w) := huv6.symm.mul_left hpUvw
  let tCrt := Nat.chineseRemainder hc r 0
  let t : ℕ := tCrt.val
  have htlt : t < 6 * p * (u * v * w) := Nat.chineseRemainder_lt_mul hc _ _
    (Nat.mul_ne_zero (by decide) hp.ne_zero)
    (Nat.mul_ne_zero (Nat.mul_ne_zero hu.ne_zero hv.ne_zero) hw.ne_zero)
  have ht6 : Nat.ModEq 6 t (n + 3) :=
    (tCrt.property.1.of_dvd (dvd_mul_right _ _)).trans hr6
  have htp : Nat.ModEq p t rₚ :=
    (tCrt.property.1.of_dvd (dvd_mul_left _ _)).trans hrp
  refine ⟨t, htlt, ?_, (htp.pow 3).trans hrₚ, ?_, Nat.modEq_zero_iff_dvd.mp tCrt.property.2⟩
  · refine (ht6.of_dvd (by decide : 3 ∣ 6)).trans ?_
    simpa only [Nat.mul_one, Nat.add_comm] using
      (Nat.ModEq.modulus_mul_add (m := 3) (a := 1) (b := n))
  · refine (ht6.of_dvd (by decide : 2 ∣ 6)).trans ?_
    simpa only [show (2 : ℕ) * 1 = 2 by decide, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
      show (1 : ℕ) + 2 = 3 by decide, show (2 : ℕ) + 1 = 3 by decide] using
      (Nat.ModEq.modulus_mul_add (m := 2) (a := 1) (b := n + 1))

end SevenCubesWaring
