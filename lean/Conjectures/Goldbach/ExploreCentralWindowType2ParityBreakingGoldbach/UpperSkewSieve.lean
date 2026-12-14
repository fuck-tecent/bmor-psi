import Mathlib
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.GrhPrimeAp
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.GoldbachDensity

/-! Upper bound on the skew semiprime sum `S_skew` via Selberg's upper sieve
(`Dyadic2kLitP3starUpperSieveGrh.Proof1`) and GRH in arithmetic progressions. -/

namespace Conjectures.Goldbach.ExploreCentralWindowType2

open Finset Filter
open scoped BigOperators Topology

noncomputable section

private lemma card_filter_dvd_two_mul_le_one (N p₁ : ℕ) (S : Finset ℕ)
    (hp₁ : p₁.Prime) (hdvd : p₁ ∣ 2 * N)
    (hbound : ∀ p₂ ∈ S, p₁ * p₂ ≤ 2 * N) :
    (S.filter (fun p₂ => Nat.Prime (2 * N - p₁ * p₂))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have haLe := hbound a ha'.1
  have hbLe := hbound b hb'.1
  have haDvd : p₁ ∣ 2 * N - p₁ * a := Nat.dvd_sub hdvd (dvd_mul_right p₁ a)
  have hbDvd : p₁ ∣ 2 * N - p₁ * b := Nat.dvd_sub hdvd (dvd_mul_right p₁ b)
  have haEq : 2 * N - p₁ * a = p₁ :=
    ((Nat.prime_dvd_prime_iff_eq hp₁ ha'.2).mp haDvd).symm
  have hbEq : 2 * N - p₁ * b = p₁ :=
    ((Nat.prime_dvd_prime_iff_eq hp₁ hb'.2).mp hbDvd).symm
  have hmulEq : p₁ * a = p₁ * b := by omega
  exact Nat.mul_left_cancel hp₁.pos hmulEq

private lemma exists_coprime_residue_for_linear (N p₁ d : ℕ)
    (hd : 0 < d) (hcop2N : d.Coprime (2 * N)) (hcopP1 : d.Coprime p₁) :
    ∃ a : ℕ, a.Coprime d ∧ ∀ p₂ : ℕ, p₁ * p₂ ≤ 2 * N →
      (d ∣ 2 * N - p₁ * p₂ ↔ p₂ % d = a % d) := by
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨1, Nat.coprime_one_left 1, fun p₂ _ => ?_⟩
    simp [Nat.mod_one]
  · have hne : NeZero d := ⟨by omega⟩
    have hu1 : IsUnit (p₁ : ZMod d) := (ZMod.isUnit_iff_coprime p₁ d).mpr hcopP1.symm
    have hu2 : IsUnit ((2 * N : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime (2 * N) d).mpr hcop2N.symm
    let u := hu1.unit
    let aZ : ZMod d := ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * ((2 * N : ℕ) : ZMod d)
    let a : ℕ := aZ.val
    have haCast : (a : ZMod d) = aZ := ZMod.natCast_zmod_val aZ
    have haUnit : IsUnit (a : ZMod d) := by
      rw [haCast]
      exact (Units.isUnit (u⁻¹ : (ZMod d)ˣ)).mul hu2
    have haCop : a.Coprime d := (ZMod.isUnit_iff_coprime a d).mp haUnit
    refine ⟨a, haCop, fun p₂ hle => ?_⟩
    have h1 : d ∣ 2 * N - p₁ * p₂ ↔ p₁ * p₂ ≡ 2 * N [MOD d] :=
      (Nat.modEq_iff_dvd' hle).symm
    have h2 : p₁ * p₂ ≡ 2 * N [MOD d] ↔ ((p₁ * p₂ : ℕ) : ZMod d) = ((2 * N : ℕ) : ZMod d) :=
      (ZMod.natCast_eq_natCast_iff (p₁ * p₂) (2 * N) d).symm
    have h3 : ((p₁ * p₂ : ℕ) : ZMod d) = ((2 * N : ℕ) : ZMod d) ↔ (p₂ : ZMod d) = (a : ZMod d) := by
      rw [Nat.cast_mul, haCast]
      change (u : ZMod d) * (p₂ : ZMod d) = ((2 * N : ℕ) : ZMod d) ↔
        (p₂ : ZMod d) = ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * ((2 * N : ℕ) : ZMod d)
      constructor
      · intro h
        have hm := congrArg (fun x : ZMod d => ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * x) h
        simpa [← mul_assoc] using hm
      · intro h
        have hm := congrArg (fun x : ZMod d => (u : ZMod d) * x) h
        simpa [← mul_assoc] using hm
    have h4 : (p₂ : ZMod d) = (a : ZMod d) ↔ p₂ % d = a % d := by
      rw [ZMod.natCast_eq_natCast_iff]
      rfl
    exact h1.trans (h2.trans (h3.trans h4))

private lemma skew_tail_A : ∀ᶠ N : ℕ in atTop,
    (N : ℝ) ^ ((9 : ℝ) / 50) ≤ ((1 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 41 / 50 by norm_num)).bound
    (show (0 : ℝ) < 1 / 10000 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho,
    eventually_ge_atTop (16 : ℕ)] with N hlo hN16
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogPos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlo' : (Real.log (N : ℝ)) ^ 2 ≤ ((1 : ℝ) / 10000) * (N : ℝ) ^ ((41 : ℝ) / 50) := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log (N : ℝ))),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _)] using hlo
  have hmul : (N : ℝ) ^ ((9 : ℝ) / 50) * (Real.log (N : ℝ)) ^ 2 ≤ ((1 : ℝ) / 10000) * (N : ℝ) := by
    calc
      (N : ℝ) ^ ((9 : ℝ) / 50) * (Real.log (N : ℝ)) ^ 2
          ≤ (N : ℝ) ^ ((9 : ℝ) / 50) * (((1 : ℝ) / 10000) * (N : ℝ) ^ ((41 : ℝ) / 50)) :=
        mul_le_mul_of_nonneg_left hlo' (Real.rpow_nonneg hN0.le _)
      _ = ((1 : ℝ) / 10000) * ((N : ℝ) ^ ((9 : ℝ) / 50) * (N : ℝ) ^ ((41 : ℝ) / 50)) := by ring
      _ = ((1 : ℝ) / 10000) * (N : ℝ) := by
        rw [← Real.rpow_add hN0, show (9 : ℝ) / 50 + 41 / 50 = 1 by norm_num, Real.rpow_one]
  exact (le_div_iff₀ (sq_pos_of_pos hlogPos)).mpr hmul

private lemma skew_tail_sieve (C_ap : ℝ) (hC_ap : 0 < C_ap) : ∀ᶠ N : ℕ in atTop,
    (16 * C_ap + 4) * (N : ℝ) ^ ((999672 : ℝ) / 1000000) * (Real.log (2 * (N : ℝ))) ^ 2 ≤
      ((4 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
  have hEps : 0 < ((4 : ℝ) / 10000) / (4 * (16 * C_ap + 4)) := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 328 / 1000000 by norm_num)).bound hEps
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho,
    hLog, eventually_ge_atTop (16 : ℕ)] with N hlo hL4 hN16
  change 4 ≤ Real.log (N : ℝ) at hL4
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogPos : 0 < Real.log (N : ℝ) := by linarith only [hL4]
  have hlo' : (Real.log (N : ℝ)) ^ 4 ≤
      (((4 : ℝ) / 10000) / (4 * (16 * C_ap + 4))) * (N : ℝ) ^ ((328 : ℝ) / 1000000) := by
    have h4 : (Real.log (N : ℝ)) ^ (4 : ℝ) = (Real.log (N : ℝ)) ^ (4 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 4
    simpa only [Real.norm_eq_abs, h4, abs_of_nonneg (pow_nonneg hlogPos.le 4),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _)] using hlo
  have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith only [h]
    linarith only [hlog2, hL4]
  have hlog2Nsq : (Real.log (2 * (N : ℝ))) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
    have h0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith only [hN1])
    have hsq := pow_le_pow_left₀ h0 hlog2N 2
    linarith only [hsq]
  have hmul : (16 * C_ap + 4) * (N : ℝ) ^ ((999672 : ℝ) / 1000000) *
      (Real.log (2 * (N : ℝ))) ^ 2 * (Real.log (N : ℝ)) ^ 2 ≤ ((4 : ℝ) / 10000) * (N : ℝ) := by
    calc
      (16 * C_ap + 4) * (N : ℝ) ^ ((999672 : ℝ) / 1000000) *
          (Real.log (2 * (N : ℝ))) ^ 2 * (Real.log (N : ℝ)) ^ 2
          ≤ (16 * C_ap + 4) * (N : ℝ) ^ ((999672 : ℝ) / 1000000) *
            (4 * (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ 2 := by gcongr
      _ = (4 * (16 * C_ap + 4)) * (N : ℝ) ^ ((999672 : ℝ) / 1000000) * (Real.log (N : ℝ)) ^ 4 := by
        ring
      _ ≤ (4 * (16 * C_ap + 4)) * (N : ℝ) ^ ((999672 : ℝ) / 1000000) *
            ((((4 : ℝ) / 10000) / (4 * (16 * C_ap + 4))) * (N : ℝ) ^ ((328 : ℝ) / 1000000)) := by
        gcongr
      _ = ((4 : ℝ) / 10000) * ((N : ℝ) ^ ((999672 : ℝ) / 1000000) *
            (N : ℝ) ^ ((328 : ℝ) / 1000000)) := by
        field_simp [(by positivity : (4 * (16 * C_ap + 4)) ≠ 0)]
      _ = ((4 : ℝ) / 10000) * (N : ℝ) := by
        rw [← Real.rpow_add hN0,
          show (999672 : ℝ) / 1000000 + 328 / 1000000 = 1 by norm_num, Real.rpow_one]
  exact (le_div_iff₀ (sq_pos_of_pos hlogPos)).mpr hmul

private lemma skew_tail_pi (C_pi : ℝ) (hC_pi : 0 < C_pi) : ∀ᶠ N : ℕ in atTop,
    C_pi * Real.sqrt 2 * (Real.log (4 * (N : ℝ))) ^ 2 ≤
      ((1 : ℝ) / 10000) * (N : ℝ) ^ ((41 : ℝ) / 100) := by
  have hEps : 0 < ((1 : ℝ) / 10000) / (4 * C_pi * Real.sqrt 2) := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 41 / 100 by norm_num)).bound hEps
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho,
    hLog, eventually_ge_atTop (16 : ℕ)] with N hlo hL4 hN16
  change 4 ≤ Real.log (N : ℝ) at hL4
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlo' : (Real.log (N : ℝ)) ^ 2 ≤
      (((1 : ℝ) / 10000) / (4 * C_pi * Real.sqrt 2)) * (N : ℝ) ^ ((41 : ℝ) / 100) := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log (N : ℝ))),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _)] using hlo
  have hlog4N : Real.log (4 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    have hlog4 : Real.log 4 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [h]
    linarith only [hlog4, hL4]
  have hsq : (Real.log (4 * (N : ℝ))) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
    have h0 : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg (by linarith only [hN1])
    have := pow_le_pow_left₀ h0 hlog4N 2
    linarith only [this]
  calc
    C_pi * Real.sqrt 2 * (Real.log (4 * (N : ℝ))) ^ 2
        ≤ C_pi * Real.sqrt 2 * (4 * (Real.log (N : ℝ)) ^ 2) := by gcongr
    _ = (4 * C_pi * Real.sqrt 2) * (Real.log (N : ℝ)) ^ 2 := by ring
    _ ≤ (4 * C_pi * Real.sqrt 2) *
          ((((1 : ℝ) / 10000) / (4 * C_pi * Real.sqrt 2)) * (N : ℝ) ^ ((41 : ℝ) / 100)) := by
      gcongr
    _ = ((1 : ℝ) / 10000) * (N : ℝ) ^ ((41 : ℝ) / 100) := by
      field_simp [(by positivity : (4 * C_pi * Real.sqrt 2) ≠ 0)]

private lemma selbergDenominator_ge_one {R : ℕ} (hR : 1 ≤ R) :
    (1 : ℝ) ≤ Dyadic2k.P3star.selbergDenominator R := by
  unfold Dyadic2k.P3star.selbergDenominator
  have hmem1 : 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
  have hge := Finset.single_le_sum (f := fun n => Dyadic2k.P3star.denominatorCoeff n)
    (fun n _ => by
      unfold Dyadic2k.P3star.denominatorCoeff
      dsimp only [ArithmeticFunction.coe_mk]
      split_ifs with h
      · apply Finset.prod_nonneg
        intro p hp
        have hpPr := Nat.prime_of_mem_primeFactors hp
        have hpDvd := Nat.dvd_of_mem_primeFactors hp
        have hpNe2 : p ≠ 2 := fun he => by
          rw [he] at hpDvd
          exact Nat.prime_two.not_dvd_one (h.2 ▸ Nat.dvd_gcd hpDvd dvd_rfl)
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hpPr.two_le; exact_mod_cast (show 3 ≤ p by omega)
        exact inv_nonneg.mpr (by linarith only [hp3])
      · exact le_rfl) hmem1
  have h1eq : Dyadic2k.P3star.denominatorCoeff 1 = 1 := by
    unfold Dyadic2k.P3star.denominatorCoeff
    simp
  linarith only [hge, h1eq]

private lemma skew_per_prime_card_bound {C_pi : ℝ} (hC_pi : 0 < C_pi)
    (hPi : ∀ L X : ℕ, 2 ≤ L → L ≤ X →
      ((Dyadic2k.P3star.primeInterval L X).card : ℝ) * Real.log (L : ℝ) ≤
        (X : ℝ) - (L : ℝ) + C_pi * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2)
    {N p₁ : ℕ} (hN16 : 16 ≤ N) (hLogBig : 100000 ≤ Real.log (N : ℝ))
    (hp1Pr : p₁.Prime) (hp1Big : (20002 : ℝ) ≤ (p₁ : ℝ))
    (hNp1_ge : (N : ℝ) ^ ((41 : ℝ) / 50) ≤ (N : ℝ) / (p₁ : ℝ))
    (hNp1Big : (100000 : ℝ) ≤ (N : ℝ) / (p₁ : ℝ))
    (htHi : Real.log (p₁ : ℝ) / Real.log (N : ℝ) ≤ (9 : ℝ) / 50)
    (hTPi : C_pi * Real.sqrt 2 * (Real.log (4 * (N : ℝ))) ^ 2 ≤
      ((1 : ℝ) / 10000) * (N : ℝ) ^ ((41 : ℝ) / 100)) :
    let L₁ := (N - 1) / p₁
    let U₁ := (2 * N - 2) / p₁
    let t := Real.log (p₁ : ℝ) / Real.log (N : ℝ)
    2 ≤ L₁ ∧ L₁ ≤ U₁ ∧ (U₁ : ℝ) ≤ 2 * (N : ℝ) / (p₁ : ℝ) ∧
      ((Dyadic2k.P3star.primeInterval L₁ U₁).card : ℝ) ≤
        (1 + (1 : ℝ) / 1000) * ((N : ℝ) / (p₁ : ℝ)) / ((1 - t) * Real.log (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN0 : 0 < Real.log (N : ℝ) := by linarith only [hLogBig]
  have hp1Pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1Pr.pos
  let L₁ : ℕ := (N - 1) / p₁
  let U₁ : ℕ := (2 * N - 2) / p₁
  let t : ℝ := Real.log (p₁ : ℝ) / Real.log (N : ℝ)
  have h1mt : (41 : ℝ) / 50 ≤ 1 - t := by linarith only [htHi]
  have h1mtPos : 0 < 1 - t := by linarith only [h1mt]
  have hL1ge2 : 2 ≤ L₁ := by
    have h1 : 2 * (p₁ : ℝ) ≤ (N : ℝ) - 1 := by
      have : 100000 * (p₁ : ℝ) ≤ (N : ℝ) := (le_div_iff₀ hp1Pos).mp hNp1Big
      linarith only [this, hp1Big]
    have h2 : (2 * p₁ : ℕ) ≤ N - 1 := by
      rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ N),
        Nat.cast_one]
      exact h1
    exact (Nat.le_div_iff_mul_le hp1Pr.pos).mpr h2
  have hL1leU1 : L₁ ≤ U₁ := Nat.div_le_div_right (by omega)
  have hU1le : (U₁ : ℝ) ≤ 2 * (N : ℝ) / (p₁ : ℝ) := by
    have h1 : p₁ * U₁ ≤ 2 * N := (Nat.mul_div_le (2 * N - 2) p₁).trans (Nat.sub_le _ _)
    have h2 : (p₁ : ℝ) * (U₁ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h1
    exact (le_div_iff₀ hp1Pos).mpr (by linarith only [h2])
  have hL1ge : (N : ℝ) / (p₁ : ℝ) - 2 ≤ (L₁ : ℝ) := by
    have h1 : N - 1 < p₁ * (L₁ + 1) := by
      simpa [L₁, mul_comm] using Nat.lt_mul_div_succ (N - 1) hp1Pr.pos
    have h2 : (N : ℝ) - 1 < (p₁ : ℝ) * ((L₁ : ℝ) + 1) := by
      have : ((N - 1 : ℕ) : ℝ) < ((p₁ * (L₁ + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
      exact this
    have h3 : ((N : ℝ) - 1) / (p₁ : ℝ) - 1 < (L₁ : ℝ) := by
      have := (div_lt_iff₀ hp1Pos).mpr (by linarith only [h2] : (N : ℝ) - 1 < ((L₁ : ℝ) + 1) * (p₁ : ℝ))
      linarith only [this]
    have h4 : (1 : ℝ) / (p₁ : ℝ) ≤ 1 := by rw [div_le_one hp1Pos]; linarith only [hp1Big]
    have h5 : (N : ℝ) / (p₁ : ℝ) - 1 / (p₁ : ℝ) = ((N : ℝ) - 1) / (p₁ : ℝ) := by ring
    linarith only [h3, h4, h5]
  refine ⟨hL1ge2, hL1leU1, hU1le, ?_⟩
  have hPibd := hPi L₁ U₁ hL1ge2 hL1leU1
  have hErrPi : C_pi * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (U₁ : ℝ))) ^ 2 ≤
      ((1 : ℝ) / 10000) * ((N : ℝ) / (p₁ : ℝ)) := by
    have hU2 : (2 : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast (show 2 ≤ U₁ by omega)
    have h2Ule4N : 2 * (U₁ : ℝ) ≤ 4 * (N : ℝ) := by
      have : (U₁ : ℝ) ≤ 2 * (N : ℝ) := hU1le.trans (div_le_self (by positivity) (by linarith only [hp1Big]))
      linarith only [this]
    have hlogU : Real.log (2 * (U₁ : ℝ)) ≤ Real.log (4 * (N : ℝ)) :=
      Real.log_le_log (by linarith only [hU2]) h2Ule4N
    have hlogU0 : 0 ≤ Real.log (2 * (U₁ : ℝ)) := Real.log_nonneg (by linarith only [hU2])
    have hsqrtU : Real.sqrt (U₁ : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((N : ℝ) / (p₁ : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_div_assoc]
      exact Real.sqrt_le_sqrt hU1le
    have hsqrtNp1 : Real.sqrt ((N : ℝ) / (p₁ : ℝ)) * (N : ℝ) ^ ((41 : ℝ) / 100) ≤
        (N : ℝ) / (p₁ : ℝ) := by
      have h1 : (N : ℝ) ^ ((41 : ℝ) / 100) ≤ Real.sqrt ((N : ℝ) / (p₁ : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        calc
          (N : ℝ) ^ ((41 : ℝ) / 100) = ((N : ℝ) ^ ((41 : ℝ) / 50)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hNpos.le]; norm_num
          _ ≤ ((N : ℝ) / (p₁ : ℝ)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hNp1_ge (by norm_num)
      have hsq : Real.sqrt ((N : ℝ) / (p₁ : ℝ)) * Real.sqrt ((N : ℝ) / (p₁ : ℝ)) =
          (N : ℝ) / (p₁ : ℝ) := Real.mul_self_sqrt (by positivity)
      nlinarith only [h1, hsq, Real.sqrt_nonneg ((N : ℝ) / (p₁ : ℝ))]
    calc
      C_pi * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (U₁ : ℝ))) ^ 2
          ≤ C_pi * (Real.sqrt 2 * Real.sqrt ((N : ℝ) / (p₁ : ℝ))) *
            (Real.log (4 * (N : ℝ))) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrtU hC_pi.le)
          (pow_le_pow_left₀ hlogU0 hlogU 2) (sq_nonneg _) (by positivity)
      _ = Real.sqrt ((N : ℝ) / (p₁ : ℝ)) * (C_pi * Real.sqrt 2 * (Real.log (4 * (N : ℝ))) ^ 2) := by
        ring
      _ ≤ Real.sqrt ((N : ℝ) / (p₁ : ℝ)) * (((1 : ℝ) / 10000) * (N : ℝ) ^ ((41 : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_left hTPi (Real.sqrt_nonneg _)
      _ = ((1 : ℝ) / 10000) * (Real.sqrt ((N : ℝ) / (p₁ : ℝ)) * (N : ℝ) ^ ((41 : ℝ) / 100)) := by
        ring
      _ ≤ ((1 : ℝ) / 10000) * ((N : ℝ) / (p₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrtNp1 (by norm_num)
  have hNumLe : ((Dyadic2k.P3star.primeInterval L₁ U₁).card : ℝ) * Real.log (L₁ : ℝ) ≤
      (1 + (2 : ℝ) / 10000) * ((N : ℝ) / (p₁ : ℝ)) := by
    have h2le : (2 : ℝ) ≤ ((1 : ℝ) / 10000) * ((N : ℝ) / (p₁ : ℝ)) := by linarith only [hNp1Big]
    have hU1le' : (U₁ : ℝ) ≤ 2 * ((N : ℝ) / (p₁ : ℝ)) := by rw [← mul_div_assoc]; exact hU1le
    linarith only [hPibd, hU1le', hL1ge, hErrPi, h2le]
  have hLogL1 : (1 - (1 : ℝ) / 10000) * ((1 - t) * Real.log (N : ℝ)) ≤ Real.log (L₁ : ℝ) := by
    have hhalf : ((N : ℝ) / (p₁ : ℝ)) / 2 ≤ (L₁ : ℝ) := by linarith only [hL1ge, hNp1Big]
    have hlogHalf : Real.log (((N : ℝ) / (p₁ : ℝ)) / 2) ≤ Real.log (L₁ : ℝ) :=
      Real.log_le_log (by positivity) hhalf
    have hlogEq : Real.log (((N : ℝ) / (p₁ : ℝ)) / 2) =
        (1 - t) * Real.log (N : ℝ) - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_div hNpos.ne' hp1Pos.ne']
      dsimp [t]
      field_simp [hlogN0.ne']
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith only [h]
    have hBig : (1 : ℝ) ≤ ((1 : ℝ) / 10000) * ((1 - t) * Real.log (N : ℝ)) := by
      nlinarith only [h1mt, hLogBig]
    linarith only [hlogHalf, hlogEq, hlog2, hBig]
  have hstep : ((Dyadic2k.P3star.primeInterval L₁ U₁).card : ℝ) *
      ((1 - (1 : ℝ) / 10000) * ((1 - t) * Real.log (N : ℝ))) ≤
      (1 + (2 : ℝ) / 10000) * ((N : ℝ) / (p₁ : ℝ)) :=
    (mul_le_mul_of_nonneg_left hLogL1 (Nat.cast_nonneg _)).trans hNumLe
  rw [le_div_iff₀ (mul_pos h1mtPos hlogN0)]
  have hfac : (1 + (2 : ℝ) / 10000) ≤ (1 + (1 : ℝ) / 1000) * (1 - (1 : ℝ) / 10000) := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hfac (show 0 ≤ (N : ℝ) / (p₁ : ℝ) by positivity)
  nlinarith only [hstep, hmul]

private lemma skew_per_prime_inv_norm_bound {N p₁ R₁ R₀ : ℕ} (Ap : Finset ℕ)
    (hN16 : 16 ≤ N) (hLogBig : 100000 ≤ Real.log (N : ℝ))
    (hp1Pr : p₁.Prime) (hp1_2 : 2 < p₁) (hp1Big : (20002 : ℝ) ≤ (p₁ : ℝ))
    (htHi : Real.log (p₁ : ℝ) / Real.log (N : ℝ) ≤ (9 : ℝ) / 50)
    (hR1geR0 : R₀ ≤ R₁) (hR1ge99 : 99 ≤ R₁)
    (hR1half : ((2 * (N : ℝ) / (p₁ : ℝ)) ^ ((2498 : ℝ) / 10000)) / 2 ≤ (R₁ : ℝ))
    (hR₀ : ∀ R ≥ R₀, Real.log (R : ℝ) / Dyadic2k.P3star.selbergDenominator R <
      (1 + (1 : ℝ) / 10000) * (2 * Dyadic2k.P3star.twinConstant))
    (hSingBound : 2 * Dyadic2k.P3star.twinConstant * fullDivisorFactor N ≤
      (1 + (1 : ℝ) / 10000) * singVal N) :
    let t := Real.log (p₁ : ℝ) / Real.log (N : ℝ)
    1 / OAI.Problem337.SelbergOptimal.normalizer
        (Dyadic2k.P3star.shiftedPrimeSieve Ap (coprimeOddProd N p₁ R₁)
          (coprimeOddProd_squarefree N p₁ R₁) (coprimeOddProd_not_two_dvd N p₁ R₁)) R₁ ≤
      (1 + (1 : ℝ) / 1000) * singVal N /
        (((2498 : ℝ) / 10000) * (1 - t) * Real.log (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN0 : 0 < Real.log (N : ℝ) := by linarith only [hLogBig]
  have hp1Pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1Pr.pos
  let t := Real.log (p₁ : ℝ) / Real.log (N : ℝ)
  have h1mt : (41 : ℝ) / 50 ≤ 1 - t := by linarith only [htHi]
  have h1mtPos : 0 < 1 - t := by linarith only [h1mt]
  let X₁ : ℝ := 2 * (N : ℝ) / (p₁ : ℝ)
  have hX1pos : 0 < X₁ := by dsimp [X₁]; positivity
  let normVal := OAI.Problem337.SelbergOptimal.normalizer
    (Dyadic2k.P3star.shiftedPrimeSieve Ap (coprimeOddProd N p₁ R₁)
      (coprimeOddProd_squarefree N p₁ R₁) (coprimeOddProd_not_two_dvd N p₁ R₁)) R₁
  have hNormPos : 0 < normVal :=
    OAI.Problem337.SelbergOptimal.normalizer_pos _ (by omega : 1 ≤ R₁)
  have hSelDenPos : 0 < Dyadic2k.P3star.selbergDenominator R₁ :=
    zero_lt_one.trans_le (selbergDenominator_ge_one (by omega : 1 ≤ R₁))
  have hNormGe := selberg_coprime_normalizer_ge Ap N p₁ R₁ (by omega : 1 ≤ N) hp1Pr hp1_2
  have hRec := (hR₀ R₁ hR1geR0).le
  have hP1fac : ((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2) ≤ 1 + (1 : ℝ) / 10000 := by
    rw [div_le_iff₀ (by linarith only [hp1Big])]
    linarith only [hp1Big]
  have hLogR1 : (1 - (1 : ℝ) / 10000) * (((2498 : ℝ) / 10000) * (1 - t) * Real.log (N : ℝ)) ≤
      Real.log (R₁ : ℝ) := by
    have hlogHalf : Real.log (X₁ ^ ((2498 : ℝ) / 10000) / 2) ≤ Real.log (R₁ : ℝ) :=
      Real.log_le_log (by positivity) hR1half
    have hlogX1 : (1 - t) * Real.log (N : ℝ) ≤ Real.log X₁ := by
      have h1 : (N : ℝ) / (p₁ : ℝ) ≤ X₁ := by
        dsimp [X₁]; exact div_le_div_of_nonneg_right (by linarith only [hNpos]) hp1Pos.le
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div hNpos.ne' hp1Pos.ne'] at h2
      have h3 : Real.log (N : ℝ) - Real.log (p₁ : ℝ) = (1 - t) * Real.log (N : ℝ) := by
        dsimp [t]; field_simp [hlogN0.ne']
      linarith only [h2, h3]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith only [h]
    have hlogPow : Real.log (X₁ ^ ((2498 : ℝ) / 10000) / 2) =
        ((2498 : ℝ) / 10000) * Real.log X₁ - Real.log 2 := by
      rw [Real.log_div (Real.rpow_pos_of_pos hX1pos _).ne' (by norm_num), Real.log_rpow hX1pos]
    have hBig : (1 : ℝ) ≤ ((1 : ℝ) / 10000) * (((2498 : ℝ) / 10000) * (1 - t) * Real.log (N : ℝ)) := by
      nlinarith only [h1mt, hLogBig]
    nlinarith only [hlogHalf, hlogX1, hlog2, hlogPow, hBig]
  have hLogR1pos : 0 < Real.log (R₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R₁ by omega))
  have hInvSel : 1 / Dyadic2k.P3star.selbergDenominator R₁ ≤
      (1 + (1 : ℝ) / 10000) * (2 * Dyadic2k.P3star.twinConstant) / Real.log (R₁ : ℝ) := by
    rw [div_le_div_iff₀ hSelDenPos hLogR1pos, one_mul]
    exact (div_le_iff₀ hSelDenPos).mp hRec
  have hDivNN : 0 ≤ fullDivisorFactor N := by
    unfold fullDivisorFactor
    apply Finset.prod_nonneg
    intro q hq
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
      have := (Finset.mem_filter.mp hq).2; exact_mod_cast (show 3 ≤ q by omega)
    exact div_nonneg (by linarith only [hq3]) (by linarith only [hq3])
  have hProdBound : fullDivisorFactor N * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) *
      ((1 + (1 : ℝ) / 10000) * (2 * Dyadic2k.P3star.twinConstant)) ≤
      (1 + (1 : ℝ) / 10000) ^ 3 * singVal N := by
    have hTwPos := Dyadic2k.P3star.twinConstant_pos
    calc
      fullDivisorFactor N * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) *
          ((1 + (1 : ℝ) / 10000) * (2 * Dyadic2k.P3star.twinConstant))
          ≤ fullDivisorFactor N * (1 + (1 : ℝ) / 10000) *
            ((1 + (1 : ℝ) / 10000) * (2 * Dyadic2k.P3star.twinConstant)) := by gcongr
      _ = (1 + (1 : ℝ) / 10000) ^ 2 * (2 * Dyadic2k.P3star.twinConstant * fullDivisorFactor N) := by
        ring
      _ ≤ (1 + (1 : ℝ) / 10000) ^ 2 * ((1 + (1 : ℝ) / 10000) * singVal N) := by gcongr
      _ = (1 + (1 : ℝ) / 10000) ^ 3 * singVal N := by ring
  have hStep1 : 1 / normVal ≤
      (fullDivisorFactor N * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2))) /
        Dyadic2k.P3star.selbergDenominator R₁ := by
    rw [div_le_div_iff₀ hNormPos hSelDenPos, one_mul]
    exact hNormGe
  have hStep2 : (fullDivisorFactor N * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2))) /
      Dyadic2k.P3star.selbergDenominator R₁ ≤
      (1 + (1 : ℝ) / 10000) ^ 3 * singVal N / Real.log (R₁ : ℝ) := by
    have hNN : 0 ≤ fullDivisorFactor N * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) :=
      mul_nonneg hDivNN (div_nonneg (by linarith only [hp1Big]) (by linarith only [hp1Big]))
    calc
      (fullDivisorFactor N * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2))) /
          Dyadic2k.P3star.selbergDenominator R₁
          = (fullDivisorFactor N * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2))) *
            (1 / Dyadic2k.P3star.selbergDenominator R₁) := by ring
      _ ≤ (fullDivisorFactor N * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2))) *
            ((1 + (1 : ℝ) / 10000) * (2 * Dyadic2k.P3star.twinConstant) / Real.log (R₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left hInvSel hNN
      _ = (fullDivisorFactor N * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) *
            ((1 + (1 : ℝ) / 10000) * (2 * Dyadic2k.P3star.twinConstant))) / Real.log (R₁ : ℝ) := by
        ring
      _ ≤ (1 + (1 : ℝ) / 10000) ^ 3 * singVal N / Real.log (R₁ : ℝ) :=
        div_le_div_of_nonneg_right hProdBound hLogR1pos.le
  have hStep3 : (1 + (1 : ℝ) / 10000) ^ 3 * singVal N / Real.log (R₁ : ℝ) ≤
      (1 + (1 : ℝ) / 1000) * singVal N /
        (((2498 : ℝ) / 10000) * (1 - t) * Real.log (N : ℝ)) := by
    have hDenPos : 0 < ((2498 : ℝ) / 10000) * (1 - t) * Real.log (N : ℝ) := by positivity
    rw [div_le_div_iff₀ hLogR1pos hDenPos]
    have hC : (1 + (1 : ℝ) / 10000) ^ 3 ≤ (1 + (1 : ℝ) / 1000) * (1 - (1 : ℝ) / 10000) := by
      norm_num
    have hSpos : 0 ≤ singVal N := by linarith only [singVal_ge_one N]
    calc
      (1 + (1 : ℝ) / 10000) ^ 3 * singVal N * (((2498 : ℝ) / 10000) * (1 - t) * Real.log (N : ℝ))
          ≤ ((1 + (1 : ℝ) / 1000) * (1 - (1 : ℝ) / 10000)) * singVal N *
            (((2498 : ℝ) / 10000) * (1 - t) * Real.log (N : ℝ)) := by gcongr
      _ = (1 + (1 : ℝ) / 1000) * singVal N *
            ((1 - (1 : ℝ) / 10000) * (((2498 : ℝ) / 10000) * (1 - t) * Real.log (N : ℝ))) := by
        ring
      _ ≤ (1 + (1 : ℝ) / 1000) * singVal N * Real.log (R₁ : ℝ) := by gcongr
  exact hStep1.trans (hStep2.trans hStep3)

private lemma skew_per_prime_err_bound {C_ap : ℝ} (hC_ap : 0 < C_ap)
    {N p₁ R₁ : ℕ} (hN16 : 16 ≤ N) (hLogBig : 100000 ≤ Real.log (N : ℝ))
    (hp1Pr : p₁.Prime) (hp1A : (p₁ : ℝ) < (N : ℝ) ^ ((9 : ℝ) / 50))
    (hX1gt1 : 1 ≤ 2 * (N : ℝ) / (p₁ : ℝ))
    (hR1le : (R₁ : ℝ) ≤ (2 * (N : ℝ) / (p₁ : ℝ)) ^ ((2498 : ℝ) / 10000)) :
    let X₁ := 2 * (N : ℝ) / (p₁ : ℝ)
    let E₁ := C_ap * Real.sqrt X₁ * (2 * Real.log (2 * (N : ℝ))) ^ 2
    (R₁ : ℝ) ^ 2 * E₁ + (R₁ : ℝ) ≤
      (16 * C_ap + 4) * (N : ℝ) ^ ((999672 : ℝ) / 1000000) *
        (Real.log (2 * (N : ℝ))) ^ 2 * (p₁ : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp1Pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1Pr.pos
  let X₁ : ℝ := 2 * (N : ℝ) / (p₁ : ℝ)
  have hX1pos : 0 < X₁ := by dsimp [X₁]; positivity
  let E₁ : ℝ := C_ap * Real.sqrt X₁ * (2 * Real.log (2 * (N : ℝ))) ^ 2
  have hE1nn : 0 ≤ E₁ := by positivity
  have hR1sq_le : (R₁ : ℝ) ^ 2 ≤ X₁ ^ ((4996 : ℝ) / 10000) := by
    calc
      (R₁ : ℝ) ^ 2 ≤ (X₁ ^ ((2498 : ℝ) / 10000)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hR1le 2
      _ = X₁ ^ ((4996 : ℝ) / 10000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX1pos.le]; norm_num
  have hX1pow : X₁ ^ ((9996 : ℝ) / 10000) ≤
      2 * (N : ℝ) ^ ((999672 : ℝ) / 1000000) * (p₁ : ℝ)⁻¹ := by
    have h1 : X₁ ^ ((9996 : ℝ) / 10000) =
        (2 * (N : ℝ)) ^ ((9996 : ℝ) / 10000) / (p₁ : ℝ) ^ ((9996 : ℝ) / 10000) := by
      dsimp [X₁]; exact Real.div_rpow (by positivity) hp1Pos.le _
    have h2 : (2 * (N : ℝ)) ^ ((9996 : ℝ) / 10000) ≤ 2 * (N : ℝ) ^ ((9996 : ℝ) / 10000) := by
      rw [Real.mul_rpow (by norm_num) hNpos.le]
      have h2p : (2 : ℝ) ^ ((9996 : ℝ) / 10000) ≤ 2 :=
        Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
      exact mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hNpos.le _)
    have h3 : (p₁ : ℝ) ^ ((4 : ℝ) / 10000) ≤ (N : ℝ) ^ ((72 : ℝ) / 1000000) := by
      calc
        (p₁ : ℝ) ^ ((4 : ℝ) / 10000) ≤ ((N : ℝ) ^ ((9 : ℝ) / 50)) ^ ((4 : ℝ) / 10000) :=
          Real.rpow_le_rpow hp1Pos.le hp1A.le (by norm_num)
        _ = (N : ℝ) ^ ((72 : ℝ) / 1000000) := by
          rw [← Real.rpow_mul hNpos.le]; norm_num
    have h4 : (p₁ : ℝ) ^ ((9996 : ℝ) / 10000) * (p₁ : ℝ) ^ ((4 : ℝ) / 10000) = (p₁ : ℝ) := by
      rw [← Real.rpow_add hp1Pos, show (9996 : ℝ) / 10000 + 4 / 10000 = 1 by norm_num, Real.rpow_one]
    rw [h1]
    have hp9996Pos : 0 < (p₁ : ℝ) ^ ((9996 : ℝ) / 10000) := Real.rpow_pos_of_pos hp1Pos _
    rw [div_le_iff₀ hp9996Pos]
    calc
      (2 * (N : ℝ)) ^ ((9996 : ℝ) / 10000)
          ≤ 2 * (N : ℝ) ^ ((9996 : ℝ) / 10000) := h2
      _ = 2 * (N : ℝ) ^ ((9996 : ℝ) / 10000) * ((p₁ : ℝ) ^ ((4 : ℝ) / 10000) * (p₁ : ℝ)⁻¹) *
            (p₁ : ℝ) ^ ((9996 : ℝ) / 10000) := by
        have : (p₁ : ℝ) ^ ((4 : ℝ) / 10000) * (p₁ : ℝ)⁻¹ * (p₁ : ℝ) ^ ((9996 : ℝ) / 10000) = 1 := by
          calc
            _ = ((p₁ : ℝ) ^ ((9996 : ℝ) / 10000) * (p₁ : ℝ) ^ ((4 : ℝ) / 10000)) * (p₁ : ℝ)⁻¹ := by ring
            _ = (p₁ : ℝ) * (p₁ : ℝ)⁻¹ := by rw [h4]
            _ = 1 := mul_inv_cancel₀ hp1Pos.ne'
        rw [mul_assoc, this, mul_one]
      _ ≤ 2 * (N : ℝ) ^ ((9996 : ℝ) / 10000) * ((N : ℝ) ^ ((72 : ℝ) / 1000000) * (p₁ : ℝ)⁻¹) *
            (p₁ : ℝ) ^ ((9996 : ℝ) / 10000) := by gcongr
      _ = 2 * ((N : ℝ) ^ ((9996 : ℝ) / 10000) * (N : ℝ) ^ ((72 : ℝ) / 1000000)) *
            (p₁ : ℝ)⁻¹ * (p₁ : ℝ) ^ ((9996 : ℝ) / 10000) := by ring
      _ = 2 * (N : ℝ) ^ ((999672 : ℝ) / 1000000) * (p₁ : ℝ)⁻¹ *
            (p₁ : ℝ) ^ ((9996 : ℝ) / 10000) := by
        rw [← Real.rpow_add hNpos,
          show (9996 : ℝ) / 10000 + 72 / 1000000 = 999672 / 1000000 by norm_num]
  have hPart1 : (R₁ : ℝ) ^ 2 * E₁ ≤
      (16 * C_ap) * (N : ℝ) ^ ((999672 : ℝ) / 1000000) *
        (Real.log (2 * (N : ℝ))) ^ 2 * (p₁ : ℝ)⁻¹ := by
    have hsqX : X₁ ^ ((4996 : ℝ) / 10000) * Real.sqrt X₁ = X₁ ^ ((9996 : ℝ) / 10000) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX1pos]; norm_num
    calc
      (R₁ : ℝ) ^ 2 * E₁
          ≤ X₁ ^ ((4996 : ℝ) / 10000) * (C_ap * Real.sqrt X₁ * (2 * Real.log (2 * (N : ℝ))) ^ 2) :=
        mul_le_mul_of_nonneg_right hR1sq_le hE1nn
      _ = (4 * C_ap) * (X₁ ^ ((4996 : ℝ) / 10000) * Real.sqrt X₁) *
            (Real.log (2 * (N : ℝ))) ^ 2 := by ring
      _ = (4 * C_ap) * X₁ ^ ((9996 : ℝ) / 10000) * (Real.log (2 * (N : ℝ))) ^ 2 := by
        rw [hsqX]
      _ ≤ (4 * C_ap) * (2 * (N : ℝ) ^ ((999672 : ℝ) / 1000000) * (p₁ : ℝ)⁻¹) *
            (Real.log (2 * (N : ℝ))) ^ 2 := by gcongr
      _ ≤ (16 * C_ap) * (N : ℝ) ^ ((999672 : ℝ) / 1000000) *
            (Real.log (2 * (N : ℝ))) ^ 2 * (p₁ : ℝ)⁻¹ := by
        have hnn : 0 ≤ C_ap * (N : ℝ) ^ ((999672 : ℝ) / 1000000) *
            (Real.log (2 * (N : ℝ))) ^ 2 * (p₁ : ℝ)⁻¹ := by positivity
        linarith only [hnn]
  have hPart2 : (R₁ : ℝ) ≤
      4 * (N : ℝ) ^ ((999672 : ℝ) / 1000000) * (Real.log (2 * (N : ℝ))) ^ 2 * (p₁ : ℝ)⁻¹ := by
    have hR1leX : (R₁ : ℝ) ≤ X₁ ^ ((9996 : ℝ) / 10000) :=
      hR1le.trans (Real.rpow_le_rpow_of_exponent_le hX1gt1 (by norm_num))
    have hlog2Nge1 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
        have h2 := Real.log_le_log hNpos (by linarith only [hNpos] : (N : ℝ) ≤ 2 * (N : ℝ))
        linarith only [h2, hLogBig]
      nlinarith only [h1]
    calc
      (R₁ : ℝ) ≤ 2 * (N : ℝ) ^ ((999672 : ℝ) / 1000000) * (p₁ : ℝ)⁻¹ := hR1leX.trans hX1pow
      _ ≤ 2 * (N : ℝ) ^ ((999672 : ℝ) / 1000000) * (p₁ : ℝ)⁻¹ * (Real.log (2 * (N : ℝ))) ^ 2 := by
        have hnn : 0 ≤ 2 * (N : ℝ) ^ ((999672 : ℝ) / 1000000) * (p₁ : ℝ)⁻¹ := by positivity
        nlinarith only [hnn, hlog2Nge1]
      _ ≤ 4 * (N : ℝ) ^ ((999672 : ℝ) / 1000000) * (Real.log (2 * (N : ℝ))) ^ 2 * (p₁ : ℝ)⁻¹ := by
        have hnn : 0 ≤ (N : ℝ) ^ ((999672 : ℝ) / 1000000) * (Real.log (2 * (N : ℝ))) ^ 2 * (p₁ : ℝ)⁻¹ := by
          positivity
        linarith only [hnn]
  linarith only [hPart1, hPart2]

/-- Upper bound on the skew semiprime sum `S_skew` from Selberg's sieve under GRH. -/
theorem skew_goldbach_count_eventually_le (hGRH : GrhHyp) :
    ∀ᶠ N : ℕ in atTop,
      let B : ℝ := (N : ℝ) ^ ((17 : ℝ) / 100)
      let A : ℝ := (N : ℝ) ^ ((9 : ℝ) / 50)
      let P₁ : Finset ℕ := (Finset.Icc 2 (2 * N)).filter
        (fun p₁ : ℕ => Nat.Prime p₁ ∧ B ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) < A)
      let P₂ : Finset ℕ := (Finset.Icc 2 (2 * N)).filter
        (fun p₂ : ℕ => Nat.Prime p₂ ∧ (2 * (N : ℝ)) / A < (p₂ : ℝ))
      (∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂.filter (fun p₂ : ℕ => N ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ 2 * N - 2),
        if Nat.Prime (2 * N - p₁ * p₂) then (1 : ℝ) else 0) ≤
        ((3375 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
  obtain ⟨C_ap, hC_ap, hAp⟩ := grh_primeInterval_ap_error hGRH
  obtain ⟨C_pi, hC_pi, hPi⟩ := grh_primeInterval_card_mul_log_le' hGRH
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (Dyadic2k.P3star.selbergDenominator_reciprocal_tendsto.eventually
      (eventually_lt_nhds (show 2 * Dyadic2k.P3star.twinConstant <
        (1 + (1 : ℝ) / 10000) * (2 * Dyadic2k.P3star.twinConstant) by
        have := Dyadic2k.P3star.twinConstant_pos; linarith only [this])))
  have hPowB := (tendsto_rpow_atTop (show (0 : ℝ) < 17 / 100 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPow82 := (tendsto_rpow_atTop (show (0 : ℝ) < 41 / 50 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPowR := (tendsto_rpow_atTop (show (0 : ℝ) < (41 : ℝ) / 50 * ((2498 : ℝ) / 10000) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [
    two_mul_twinConstant_mul_fullDivisorFactor_le_eventually ((1 : ℝ) / 10000) (by norm_num),
    skew_prime_band_weight_sum_eventually_le,
    hPowB.eventually_ge_atTop 20002,
    hPow82.eventually_ge_atTop 100000,
    hPowR.eventually_ge_atTop (max ((R₀ : ℝ) + 2) 100),
    hLog.eventually_ge_atTop 100000,
    skew_tail_A, skew_tail_sieve C_ap hC_ap, skew_tail_pi C_pi hC_pi,
    eventually_ge_atTop (16 : ℕ)] with
      N hSingBound hWeightSum hBbig h82big hRbig hLogBig hTA hTS hTPi hN16
  dsimp only
  change (20002 : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 100) at hBbig
  change (100000 : ℝ) ≤ (N : ℝ) ^ ((41 : ℝ) / 50) at h82big
  change max ((R₀ : ℝ) + 2) 100 ≤ (N : ℝ) ^ ((41 : ℝ) / 50 * ((2498 : ℝ) / 10000)) at hRbig
  change 100000 ≤ Real.log (N : ℝ) at hLogBig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN0 : 0 < Real.log (N : ℝ) := by linarith only [hLogBig]
  have hSing1 : (1 : ℝ) ≤ singVal N := singVal_ge_one N
  let B : ℝ := (N : ℝ) ^ ((17 : ℝ) / 100)
  let A : ℝ := (N : ℝ) ^ ((9 : ℝ) / 50)
  let P₁ : Finset ℕ := (Finset.Icc 2 (2 * N)).filter
    (fun p₁ : ℕ => Nat.Prime p₁ ∧ B ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) < A)
  let P₂ : Finset ℕ := (Finset.Icc 2 (2 * N)).filter
    (fun p₂ : ℕ => Nat.Prime p₂ ∧ (2 * (N : ℝ)) / A < (p₂ : ℝ))
  let inner (p₁ : ℕ) : ℝ :=
    ∑ p₂ ∈ P₂.filter (fun p₂ : ℕ => N ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ 2 * N - 2),
      if Nat.Prime (2 * N - p₁ * p₂) then (1 : ℝ) else 0
  have hSplitP1 : (∑ p₁ ∈ P₁, inner p₁) =
      (∑ p₁ ∈ P₁.filter (fun p₁ => p₁ ∣ 2 * N), inner p₁) +
      (∑ p₁ ∈ P₁.filter (fun p₁ => ¬ p₁ ∣ 2 * N), inner p₁) :=
    (Finset.sum_filter_add_sum_filter_not P₁ (fun p₁ => p₁ ∣ 2 * N) inner).symm
  have hDivPart : (∑ p₁ ∈ P₁.filter (fun p₁ => p₁ ∣ 2 * N), inner p₁) ≤ A := by
    have hEach : ∀ p₁ ∈ P₁.filter (fun p₁ => p₁ ∣ 2 * N), inner p₁ ≤ 1 := by
      intro p₁ hp₁
      obtain ⟨hp1P1, hp1Dvd⟩ := Finset.mem_filter.mp hp₁
      have hp1Pr := (Finset.mem_filter.mp hp1P1).2.1
      dsimp only [inner]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard := card_filter_dvd_two_mul_le_one N p₁
        (P₂.filter (fun p₂ : ℕ => N ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ 2 * N - 2))
        hp1Pr hp1Dvd (fun p₂ hp₂ => (Finset.mem_filter.mp hp₂).2.2.trans (Nat.sub_le _ _))
      exact_mod_cast hcard
    calc
      (∑ p₁ ∈ P₁.filter (fun p₁ => p₁ ∣ 2 * N), inner p₁)
          ≤ ∑ _p₁ ∈ P₁.filter (fun p₁ => p₁ ∣ 2 * N), (1 : ℝ) := Finset.sum_le_sum hEach
      _ = ((P₁.filter (fun p₁ => p₁ ∣ 2 * N)).card : ℝ) := by simp
      _ ≤ (P₁.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (⌊A⌋₊ : ℝ) := by
        have hSub : P₁ ⊆ Finset.Icc 1 ⌊A⌋₊ := by
          intro p₁ hp₁
          obtain ⟨_, hp1Pr, _, hp1LtA⟩ := Finset.mem_filter.mp hp₁
          exact Finset.mem_Icc.mpr ⟨hp1Pr.one_le, Nat.le_floor hp1LtA.le⟩
        have hc := Finset.card_le_card hSub
        exact_mod_cast (show P₁.card ≤ ⌊A⌋₊ by simpa using hc)
      _ ≤ A := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  let Mcoeff : ℝ := ((1 + (1 : ℝ) / 1000) ^ 2 * ((10000 : ℝ) / 2498)) *
    singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)
  let Ecoeff : ℝ := (16 * C_ap + 4) * (N : ℝ) ^ ((999672 : ℝ) / 1000000) *
    (Real.log (2 * (N : ℝ))) ^ 2
  have hEachGood : ∀ p₁ ∈ P₁.filter (fun p₁ => ¬ p₁ ∣ 2 * N),
      inner p₁ ≤
        Mcoeff * ((p₁ : ℝ) * (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ)) ^ 2)⁻¹ +
        Ecoeff * (p₁ : ℝ)⁻¹ := by
    intro p₁ hp₁
    obtain ⟨hp1P1, _⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, hp1Pr, hp1B, hp1A⟩ := Finset.mem_filter.mp hp1P1
    have hp1Pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1Pr.pos
    have hp1Big : (20002 : ℝ) ≤ (p₁ : ℝ) := hBbig.trans hp1B
    have hp1_2 : 2 < p₁ := by
      have : (3 : ℝ) ≤ (p₁ : ℝ) := by linarith only [hp1Big]
      have : 3 ≤ p₁ := by exact_mod_cast this
      omega
    let t : ℝ := Real.log (p₁ : ℝ) / Real.log (N : ℝ)
    have htHi : t ≤ (9 : ℝ) / 50 := by
      rw [div_le_iff₀ hlogN0, ← Real.log_rpow hNpos]
      exact Real.log_le_log hp1Pos hp1A.le
    have h1mtPos : 0 < 1 - t := by linarith only [htHi]
    have hNp1_ge : (N : ℝ) ^ ((41 : ℝ) / 50) ≤ (N : ℝ) / (p₁ : ℝ) := by
      rw [le_div_iff₀ hp1Pos]
      have hprod : (N : ℝ) ^ ((41 : ℝ) / 50) * (p₁ : ℝ) ≤ (N : ℝ) ^ ((41 : ℝ) / 50) * A :=
        mul_le_mul_of_nonneg_left hp1A.le (Real.rpow_nonneg hNpos.le _)
      refine hprod.trans_eq ?_
      dsimp [A]
      rw [← Real.rpow_add hNpos, show (41 : ℝ) / 50 + 9 / 50 = 1 by norm_num, Real.rpow_one]
    have hNp1Big : (100000 : ℝ) ≤ (N : ℝ) / (p₁ : ℝ) := h82big.trans hNp1_ge
    obtain ⟨hL1ge2, hL1leU1, hU1le, hApCard⟩ := skew_per_prime_card_bound hC_pi hPi hN16 hLogBig
      hp1Pr hp1Big hNp1_ge hNp1Big htHi hTPi
    let L₁ : ℕ := (N - 1) / p₁
    let U₁ : ℕ := (2 * N - 2) / p₁
    let Ap : Finset ℕ := Dyadic2k.P3star.primeInterval L₁ U₁
    let f : ℕ → ℕ := fun p₂ => 2 * N - p₁ * p₂
    have hInnerLeImg : inner p₁ ≤ (((Ap.image f).filter Nat.Prime).card : ℝ) := by
      dsimp only [inner]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hSub : (P₂.filter (fun p₂ : ℕ => N ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ 2 * N - 2)).filter
          (fun p₂ => Nat.Prime (2 * N - p₁ * p₂)) ⊆ Ap.filter (fun p₂ => (f p₂).Prime) := by
        intro p₂ hp₂
        obtain ⟨hp2F, hp2Q⟩ := Finset.mem_filter.mp hp₂
        obtain ⟨hp2P2, hlo, hhi⟩ := Finset.mem_filter.mp hp2F
        have hp2Pr := (Finset.mem_filter.mp hp2P2).2.1
        have hgtL : L₁ < p₂ := by
          by_contra! hle
          have h1 : p₁ * p₂ ≤ p₁ * L₁ := Nat.mul_le_mul_left p₁ hle
          have h2 : p₁ * L₁ ≤ N - 1 := Nat.mul_div_le (N - 1) p₁
          omega
        have hleU : p₂ ≤ U₁ := (Nat.le_div_iff_mul_le hp1Pr.pos).mpr (by rw [mul_comm]; exact hhi)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgtL, hleU⟩, hp2Pr⟩, hp2Q⟩
      have hInj : Set.InjOn f (Ap.filter (fun p₂ => (f p₂).Prime)) := by
        intro a ha b hb hab
        have haU := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
        have hbU := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2
        have haLe : p₁ * a ≤ 2 * N :=
          (Nat.mul_le_mul_left p₁ haU).trans ((Nat.mul_div_le (2 * N - 2) p₁).trans (Nat.sub_le _ _))
        have hbLe : p₁ * b ≤ 2 * N :=
          (Nat.mul_le_mul_left p₁ hbU).trans ((Nat.mul_div_le (2 * N - 2) p₁).trans (Nat.sub_le _ _))
        dsimp [f] at hab
        have hmul : p₁ * a = p₁ * b := by omega
        exact Nat.mul_left_cancel hp1Pr.pos hmul
      have hImgSub : (Ap.filter (fun p₂ => (f p₂).Prime)).image f ⊆ (Ap.image f).filter Nat.Prime := by
        intro y hy
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hp2A, hp2Q⟩ := Finset.mem_filter.mp hp₂
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hp2A, hp2Q⟩
      have hc1 := Finset.card_le_card hSub
      have hc2 : (Ap.filter (fun p₂ => (f p₂).Prime)).card =
          ((Ap.filter (fun p₂ => (f p₂).Prime)).image f).card :=
        (Finset.card_image_of_injOn hInj).symm
      exact_mod_cast (hc1.trans (hc2 ▸ Finset.card_le_card hImgSub))
    let X₁ : ℝ := 2 * (N : ℝ) / (p₁ : ℝ)
    have hX1pos : 0 < X₁ := by dsimp [X₁]; positivity
    have hX1ge : (N : ℝ) ^ ((41 : ℝ) / 50) ≤ X₁ :=
      hNp1_ge.trans (div_le_div_of_nonneg_right (by linarith only [hNpos]) hp1Pos.le)
    have hX1gt1 : 1 ≤ X₁ := by linarith only [h82big, hX1ge]
    let R₁ : ℕ := ⌊X₁ ^ ((2498 : ℝ) / 10000)⌋₊
    have hR1pow_ge : max ((R₀ : ℝ) + 2) 100 ≤ X₁ ^ ((2498 : ℝ) / 10000) := by
      refine hRbig.trans ?_
      rw [Real.rpow_mul hNpos.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hX1ge (by norm_num)
    have hR1geR0 : R₀ ≤ R₁ :=
      Nat.le_floor (by linarith only [le_max_left ((R₀ : ℝ) + 2) 100, hR1pow_ge])
    have hR1ge99 : 99 ≤ R₁ :=
      Nat.le_floor (by linarith only [le_max_right ((R₀ : ℝ) + 2) 100, hR1pow_ge])
    have hR1le : (R₁ : ℝ) ≤ X₁ ^ ((2498 : ℝ) / 10000) :=
      Nat.floor_le (Real.rpow_nonneg hX1pos.le _)
    have hR1half : X₁ ^ ((2498 : ℝ) / 10000) / 2 ≤ (R₁ : ℝ) := by
      have hlt : X₁ ^ ((2498 : ℝ) / 10000) < (R₁ : ℝ) + 1 :=
        Nat.lt_floor_add_one (X₁ ^ ((2498 : ℝ) / 10000))
      have h100 : (100 : ℝ) ≤ X₁ ^ ((2498 : ℝ) / 10000) :=
        (le_max_right ((R₀ : ℝ) + 2) 100).trans hR1pow_ge
      linarith only [hlt, h100]
    let Q₁ : ℕ := coprimeOddProd N p₁ R₁
    let E₁ : ℝ := C_ap * Real.sqrt X₁ * (2 * Real.log (2 * (N : ℝ))) ^ 2
    have hE1nn : 0 ≤ E₁ := by positivity
    have hRem : ∀ d : ℕ, d ∣ Q₁ → d ≤ R₁ ^ 2 →
        |((Ap.filter (fun n => d ∣ f n)).card : ℝ) - (Ap.card : ℝ) / (d.totient : ℝ)| ≤
          E₁ + 0 * (d.totient : ℝ)⁻¹ := by
      intro d hdQ hdR
      rw [zero_mul, add_zero]
      have hdPos : 0 < d := Nat.pos_of_dvd_of_pos hdQ (by
        unfold Q₁ coprimeOddProd
        exact Finset.prod_pos (fun q hq => (Finset.mem_filter.mp hq).2.1.pos))
      obtain ⟨hcop2N, hcopP1⟩ := coprimeOddProd_coprime_two_mul N p₁ R₁ d hp1Pr hdQ
      obtain ⟨a, haCop, haIff⟩ := exists_coprime_residue_for_linear N p₁ d hdPos hcop2N hcopP1
      have hFiltEq : Ap.filter (fun n => d ∣ f n) = Ap.filter (fun n => n % d = a % d) := by
        ext n
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hn, hdvd⟩
          have hnU := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
          have hle : p₁ * n ≤ 2 * N :=
            (Nat.mul_le_mul_left p₁ hnU).trans ((Nat.mul_div_le (2 * N - 2) p₁).trans (Nat.sub_le _ _))
          exact ⟨hn, (haIff n hle).mp hdvd⟩
        · rintro ⟨hn, hmod⟩
          have hnU := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
          have hle : p₁ * n ≤ 2 * N :=
            (Nat.mul_le_mul_left p₁ hnU).trans ((Nat.mul_div_le (2 * N - 2) p₁).trans (Nat.sub_le _ _))
          exact ⟨hn, (haIff n hle).mpr hmod⟩
      rw [hFiltEq]
      refine (hAp d a L₁ U₁ hdPos haCop hL1ge2 hL1leU1).trans ?_
      have hdLeX : (d : ℝ) ≤ X₁ := by
        have h1 : (d : ℝ) ≤ (R₁ : ℝ) ^ 2 := by exact_mod_cast hdR
        have hsq : (R₁ : ℝ) ^ 2 ≤ X₁ ^ ((4996 : ℝ) / 10000) := by
          calc
            (R₁ : ℝ) ^ 2 ≤ (X₁ ^ ((2498 : ℝ) / 10000)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hR1le 2
            _ = X₁ ^ ((4996 : ℝ) / 10000) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX1pos.le]; norm_num
        exact h1.trans (hsq.trans (Real.rpow_le_self_of_one_le hX1gt1 (by norm_num)))
      have h2dU : 2 * (d : ℝ) * (U₁ : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by
        have hX1leN : X₁ ≤ (N : ℝ) := by
          dsimp [X₁]; rw [div_le_iff₀ hp1Pos]; nlinarith only [hp1Big, hNpos]
        have hdNN : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith only [hdLeX, hU1le, hX1leN, hdNN, hX1pos]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdPos
      have hU2 : (2 : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast (show 2 ≤ U₁ by omega)
      have h2dUpos : 0 < 2 * (d : ℝ) * (U₁ : ℝ) := by positivity
      have hlogLe : Real.log (2 * (d : ℝ) * (U₁ : ℝ)) ≤ 2 * Real.log (2 * (N : ℝ)) := by
        calc
          Real.log (2 * (d : ℝ) * (U₁ : ℝ)) ≤ Real.log ((2 * (N : ℝ)) ^ 2) :=
            Real.log_le_log h2dUpos h2dU
          _ = 2 * Real.log (2 * (N : ℝ)) := by rw [Real.log_pow]; norm_num
      have hlog0 : 0 ≤ Real.log (2 * (d : ℝ) * (U₁ : ℝ)) := Real.log_nonneg (by nlinarith only [hd1, hU2])
      dsimp [E₁]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hU1le) hC_ap.le)
        (pow_le_pow_left₀ hlog0 hlogLe 2) (sq_nonneg _) (by positivity)
    have hSel := Dyadic2k.P3star.primeImageCount_le_selberg_main_add_distribution_error
      Ap f (coprimeOddProd_squarefree N p₁ R₁) (coprimeOddProd_not_two_dvd N p₁ R₁)
      (by omega : 1 ≤ R₁) (coprimeOddProd_prime_le N p₁ R₁) hE1nn le_rfl hRem
    rw [zero_mul, add_zero] at hSel
    have hInvNorm := skew_per_prime_inv_norm_bound Ap hN16 hLogBig hp1Pr hp1_2 hp1Big htHi
      hR1geR0 hR1ge99 hR1half hR₀ hSingBound
    have hMainTerm : (Ap.card : ℝ) / OAI.Problem337.SelbergOptimal.normalizer
        (Dyadic2k.P3star.shiftedPrimeSieve Ap Q₁
          (coprimeOddProd_squarefree N p₁ R₁) (coprimeOddProd_not_two_dvd N p₁ R₁)) R₁ ≤
        Mcoeff * ((p₁ : ℝ) * (1 - t) ^ 2)⁻¹ := by
      have hNormPos : 0 < OAI.Problem337.SelbergOptimal.normalizer
          (Dyadic2k.P3star.shiftedPrimeSieve Ap Q₁
            (coprimeOddProd_squarefree N p₁ R₁) (coprimeOddProd_not_two_dvd N p₁ R₁)) R₁ :=
        OAI.Problem337.SelbergOptimal.normalizer_pos _ (by omega : 1 ≤ R₁)
      have h1 : (Ap.card : ℝ) / OAI.Problem337.SelbergOptimal.normalizer
          (Dyadic2k.P3star.shiftedPrimeSieve Ap Q₁
            (coprimeOddProd_squarefree N p₁ R₁) (coprimeOddProd_not_two_dvd N p₁ R₁)) R₁ =
          (Ap.card : ℝ) * (1 / OAI.Problem337.SelbergOptimal.normalizer
            (Dyadic2k.P3star.shiftedPrimeSieve Ap Q₁
              (coprimeOddProd_squarefree N p₁ R₁) (coprimeOddProd_not_two_dvd N p₁ R₁)) R₁) := by ring
      rw [h1]
      calc
        _ ≤ ((1 + (1 : ℝ) / 1000) * ((N : ℝ) / (p₁ : ℝ)) / ((1 - t) * Real.log (N : ℝ))) *
            ((1 + (1 : ℝ) / 1000) * singVal N /
              (((2498 : ℝ) / 10000) * (1 - t) * Real.log (N : ℝ))) :=
          mul_le_mul hApCard hInvNorm (div_nonneg zero_le_one hNormPos.le) (by positivity)
        _ = Mcoeff * ((p₁ : ℝ) * (1 - t) ^ 2)⁻¹ := by
          dsimp [Mcoeff]
          field_simp [hp1Pos.ne', h1mtPos.ne', hlogN0.ne']
    have hErrTerm := skew_per_prime_err_bound hC_ap hN16 hLogBig hp1Pr hp1A hX1gt1 hR1le
    dsimp only at hErrTerm
    change inner p₁ ≤ Mcoeff * ((p₁ : ℝ) * (1 - t) ^ 2)⁻¹ + Ecoeff * (p₁ : ℝ)⁻¹
    have hErrTerm' : (R₁ : ℝ) ^ 2 * E₁ + (R₁ : ℝ) ≤ Ecoeff * (p₁ : ℝ)⁻¹ := hErrTerm
    linarith only [hInnerLeImg, hSel, hMainTerm, hErrTerm']
  have hGoodSum :
      (∑ p₁ ∈ P₁.filter (fun p₁ => ¬ p₁ ∣ 2 * N), inner p₁) ≤
        Mcoeff * ((8401 : ℝ) / 100000) + Ecoeff := by
    have hMnn : 0 ≤ Mcoeff := by dsimp [Mcoeff]; positivity
    have hEnn : 0 ≤ Ecoeff := by dsimp [Ecoeff]; positivity
    have hSumInvLe : (∑ p₁ ∈ P₁, (p₁ : ℝ)⁻¹) ≤ (8401 : ℝ) / 100000 := by
      refine (Finset.sum_le_sum fun p₁ hp₁ => ?_).trans hWeightSum
      obtain ⟨_, hp1Pr, _, hp1A⟩ := Finset.mem_filter.mp hp₁
      have hp1Pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1Pr.pos
      have ht0 : 0 ≤ Real.log (p₁ : ℝ) / Real.log (N : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hp1Pr.one_le)) hlogN0.le
      have ht1 : Real.log (p₁ : ℝ) / Real.log (N : ℝ) ≤ (9 : ℝ) / 50 := by
        rw [div_le_iff₀ hlogN0, ← Real.log_rpow hNpos]
        exact Real.log_le_log hp1Pos hp1A.le
      have hsqPos : 0 < (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ)) ^ 2 := by nlinarith only [ht1]
      have hsqLe1 : (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ)) ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
      exact inv_anti₀ (mul_pos hp1Pos hsqPos) (by nlinarith only [hp1Pos, hsqLe1])
    calc
      (∑ p₁ ∈ P₁.filter (fun p₁ => ¬ p₁ ∣ 2 * N), inner p₁)
          ≤ ∑ p₁ ∈ P₁.filter (fun p₁ => ¬ p₁ ∣ 2 * N),
              (Mcoeff * ((p₁ : ℝ) * (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ)) ^ 2)⁻¹ +
                Ecoeff * (p₁ : ℝ)⁻¹) := Finset.sum_le_sum hEachGood
      _ ≤ ∑ p₁ ∈ P₁,
              (Mcoeff * ((p₁ : ℝ) * (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ)) ^ 2)⁻¹ +
                Ecoeff * (p₁ : ℝ)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = Mcoeff * (∑ p₁ ∈ P₁, ((p₁ : ℝ) * (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ)) ^ 2)⁻¹) +
            Ecoeff * (∑ p₁ ∈ P₁, (p₁ : ℝ)⁻¹) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Mcoeff * ((8401 : ℝ) / 100000) + Ecoeff * 1 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hWeightSum hMnn)
          (mul_le_mul_of_nonneg_left (hSumInvLe.trans (by norm_num)) hEnn)
      _ = _ := by ring
  have hMainNum : ((1 + (1 : ℝ) / 1000) ^ 2 * ((10000 : ℝ) / 2498)) * ((8401 : ℝ) / 100000) ≤
      (3370 : ℝ) / 10000 := by norm_num
  have hBaseNN : 0 ≤ singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by positivity
  have hMpart : Mcoeff * ((8401 : ℝ) / 100000) ≤
      ((3370 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
    have hEq : Mcoeff * ((8401 : ℝ) / 100000) =
        (((1 + (1 : ℝ) / 1000) ^ 2 * ((10000 : ℝ) / 2498)) * ((8401 : ℝ) / 100000)) *
          (singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by dsimp [Mcoeff]; ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_right hMainNum hBaseNN).trans_eq (by ring)
  have hErr1 : A ≤ ((1 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
    have hNN : 0 ≤ ((1 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by positivity
    calc
      A ≤ ((1 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := hTA
      _ ≤ singVal N * (((1 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by nlinarith only [hSing1, hNN]
      _ = _ := by ring
  have hErr2 : Ecoeff ≤ ((4 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
    have hNN : 0 ≤ ((4 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by positivity
    calc
      Ecoeff ≤ ((4 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := hTS
      _ ≤ singVal N * (((4 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by nlinarith only [hSing1, hNN]
      _ = _ := by ring
  have hSumEq :
      ((3370 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) +
      ((1 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) +
      ((4 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) =
      ((3375 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by ring
  change (∑ p₁ ∈ P₁, inner p₁) ≤ _
  rw [hSplitP1]
  linarith only [hDivPart, hGoodSum, hMpart, hErr1, hErr2, hSumEq]

end
end Conjectures.Goldbach.ExploreCentralWindowType2
