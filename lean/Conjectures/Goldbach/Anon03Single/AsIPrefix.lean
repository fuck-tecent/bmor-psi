import Conjectures.Goldbach.Anon03Single.AsIDefs

/- Specialize the GRH estimate of Goldbach-Proofs, MoebiusShiftedPrimesLargeShift,
   to the trivial character. The exponential comparison follows the argument
   of ChowlaTypicalLiouvilleCancellation, ChowlaMajor (Apache-2.0). -/
open Finset Filter ArithmeticFunction ChowlaPoolTypeI
open scoped Classical ArithmeticFunction.Moebius
namespace ASingle.TI

private lemma rough_norm (Y Z : ℕ) :
    |∑ d ∈ rough Z Y 1, (moebius d : ℝ)| =
      ‖∑ d ∈ Icc 1 Y, (1 : DirichletCharacter ℂ 1) (d : ZMod 1) *
        (if d.Coprime 1 then (1 : ℂ) else 0) * ((moebius d : ℤ) : ℂ) *
        GoldbachQuasiRh.q25 Z d * (d : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, rough, sum_filter, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hχ : (1 : DirichletCharacter ℂ 1) (d : ZMod 1) = 1 := by
    rw [Subsingleton.elim (d : ZMod 1) (1 : ZMod 1), map_one]
  rw [hχ]
  simp [GoldbachQuasiRh.q25, ChowlaCore.isRough, (mem_Icc.mp hd).1]
  split <;> simp

private lemma first_term {C L A T Y : ℝ}
    (hY : Real.exp (L/100) ≤ Y) (hT : 0 ≤ T) (hT' : T ≤ Real.exp (L/1000))
    (hc : 2 * (C * (2:ℝ) ^ (1/20:ℝ)) * L ^ A ≤ Real.exp (L/1000)) :
    2 * (C * (2:ℝ) ^ (1/20:ℝ) * T * Y ^ (4/5:ℝ)) * L ^ A ≤ Y := by
  have hy := (Real.exp_pos _).trans_le hY
  have hb : Real.exp (L/1000) * Real.exp (L/1000) ≤ Y ^ (1/5:ℝ) := by
    rw [← Real.exp_add, show L/1000 + L/1000 = L/100 * (1/5) by ring,
      Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_nonneg _) hY (by norm_num)
  calc
    _ = (2 * (C * (2:ℝ) ^ (1/20:ℝ)) * L ^ A * T) * Y ^ (4/5:ℝ) := by ring
    _ ≤ Y ^ (1/5:ℝ) * Y ^ (4/5:ℝ) := by
      refine mul_le_mul_of_nonneg_right ((mul_le_mul hc hT' hT (Real.exp_nonneg _)).trans hb)
        (Real.rpow_nonneg hy.le _)
    _ = Y := by rw [← Real.rpow_add hy]; norm_num

private lemma second_term {ε L A T Y Z : ℝ} (hL : 0 < L)
    (hY : 0 ≤ Y) (hZ : 1 < Z) (hz : Real.log Z ≤ L ^ (1/2 - ε/16))
    (ht : Real.exp (L/2000) ≤ T)
    (he : 24000 ≤ L ^ (ε/8))
    (hc : 128 * Real.exp 6 * L ^ A ≤ Real.exp ((1/4000) * L ^ (1/2 + ε/16))) :
    2 * (64 * Real.exp 6 * Y * Z ^ 6 * T ^ (-(1 / Real.log Z))) * L ^ A ≤ Y := by
  have hp := Real.log_pos hZ
  have htp := (Real.exp_pos _).trans_le ht
  have ht' : L / 2000 ≤ Real.log T := (Real.log_exp _).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) ht)
  have hr : (1/2000) * L ^ (1/2 + ε/16) ≤ Real.log T / Real.log Z := by
    rw [le_div_iff₀ hp, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz
      (Real.rpow_nonneg hL.le _)) (by norm_num : (0:ℝ) ≤ 1/2000)).trans ?_
    rw [← Real.rpow_add hL, show (1/2+ε/16) + (1/2-ε/16) = 1 by ring,
      Real.rpow_one, one_div_mul_eq_div]
    exact ht'
  have h6 : 6 * Real.log Z ≤ (1/4000) * L ^ (1/2 + ε/16) := by
    have hh := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hL.le (1/2-ε/16))
    rw [← Real.rpow_add hL, show (1/2-ε/16)+ε/8=1/2+ε/16 by ring] at hh
    linarith only [hz, hh]
  have h₆ : Z ^ 6 = Real.exp (6 * Real.log Z) := by
    simpa using ((Real.exp_nat_mul (Real.log Z) 6).trans
      (congrArg (· ^ (6:ℕ)) (Real.exp_log (zero_lt_one.trans hZ)))).symm
  have hₜ : T ^ (-(1 / Real.log Z)) = Real.exp (-(Real.log T / Real.log Z)) := by
    rw [Real.rpow_def_of_pos htp]; congr 1; ring
  calc
    _ = (128 * Real.exp 6 * L ^ A * Z ^ 6 * T ^ (-(1 / Real.log Z))) * Y := by ring
    _ ≤ (Real.exp ((1/4000) * L ^ (1/2 + ε/16)) * Z ^ 6 *
        T ^ (-(1 / Real.log Z))) * Y := by
      have : 0 < Z := by linarith
      gcongr
    _ ≤ 1 * Y := by
      apply mul_le_mul_of_nonneg_right _ hY
      rw [h₆, hₜ, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      linarith only [hr, h6]
    _ = Y := one_mul _

/-- A uniform logarithmic saving for the rough Möbius sum. -/
lemma rough_prefix (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) {ε A : ℝ}
    (he : 0 < ε) (he1 : ε < 1) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ Y : ℕ, Real.exp (Real.log (H:ℝ) / 100) ≤ (Y:ℝ) → Y ≤ H →
      |∑ d ∈ rough (Zed ε H) Y 1, (moebius d : ℝ)| ≤ (Y:ℝ)/(Real.log H)^A := by
  obtain ⟨C,hC,hq⟩ := GoldbachQuasiRh.qdp (Θ := 1/2) (eps := 1/20)
    le_rfl (by norm_num) hGRH (by norm_num)
  obtain ⟨L₁,_,h₁⟩ := exp_rpow_beats_poly (C := 2*(C * (2:ℝ)^(1/20:ℝ))) (α := A)
    (c := 1/1000) (β := 1) (by positivity) (by norm_num) zero_lt_one
  obtain ⟨L₂,_,h₂⟩ := exp_rpow_beats_poly (C := 128*Real.exp 6) (α := A)
    (c := 1/4000) (β := 1/2 + ε/16) (by positivity) (by norm_num) (by linarith)
  have hlog : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hε := (tendsto_rpow_atTop (by linarith only [he] : 0 < ε/8)).comp hlog
  have hz := (tendsto_rpow_atTop (by linarith only [he1] : 0 < 1/2-ε/16)).comp hlog
  filter_upwards [hlog.eventually (eventually_ge_atTop 2000),
    hlog.eventually (eventually_ge_atTop L₁), hlog.eventually (eventually_ge_atTop L₂),
    hε.eventually (eventually_ge_atTop 24000), hz.eventually (eventually_ge_atTop 8)]
    with H hL hL₁ hL₂ he' hz'
  intro Y hY _
  set L := Real.log (H:ℝ)
  have hpos : 0 < L := by linarith only [hL]
  change 24000 ≤ L ^ (ε/8) at he'
  change 8 ≤ L ^ (1/2-ε/16) at hz'
  set Z := Zed ε H
  have hZ : 8 ≤ Z := Nat.le_floor (by
    push_cast
    linarith only [hz', Real.add_one_le_exp (L ^ (1/2-ε/16))])
  have hZ' : (1:ℝ) < (Z:ℝ) := by exact_mod_cast (by omega : 1 < Z)
  have hlogZ : Real.log Z ≤ L ^ (1/2 - ε/16) := by
    refine (Real.log_le_log (zero_lt_one.trans hZ') ?_).trans_eq (Real.log_exp _)
    exact Nat.floor_le (Real.exp_nonneg _)
  let T : ℕ := ⌈Real.exp (L/2000)⌉₊
  have ht : Real.exp (L/2000) ≤ T := Nat.le_ceil _
  have ht' : 1 ≤ T := by
    exact_mod_cast (Real.one_le_exp (by positivity : (0:ℝ) ≤ L/2000)).trans ht
  have ht₁ : (T:ℝ) ≤ Real.exp (L/1000) := by
    refine (Nat.ceil_lt_add_one (Real.exp_nonneg (L/2000))).le.trans ?_
    rw [show L/1000 = L/2000 + L/2000 by ring, Real.exp_add]
    have : 2 ≤ Real.exp (L/2000) := by
      linarith only [hL, Real.add_one_le_exp (L/2000)]
    nlinarith
  have htY : T ≤ Y := Nat.cast_le.mp
    (ht₁.trans ((Real.exp_le_exp.mpr (by linarith only [hpos] : L/1000 ≤ L/100)).trans hY))
  have hsum := hq 1 1 Y Z T (ht'.trans htY) hZ ht' htY 1 0
  rw [rough_norm]
  refine hsum.trans ?_
  rw [Nat.cast_one, one_mul, one_mul, abs_zero, add_zero,
    show GoldbachQuasiRh.q0a (1/2) + 1/20 = 4/5 by norm_num [GoldbachQuasiRh.q0a]]
  have ha := h₁ L hL₁
  rw [Real.rpow_one, one_div_mul_eq_div] at ha
  have hf := first_term hY (Nat.cast_nonneg _) ht₁ ha
  have hg := second_term hpos (Nat.cast_nonneg Y) hZ' hlogZ ht he' (h₂ L hL₂)
  have hLA : 1 ≤ L ^ A := Real.one_le_rpow (by linarith only [hL]) hA.le
  apply (le_div_iff₀ (zero_lt_one.trans_le hLA)).mpr
  linarith only [hf,hg]

end ASingle.TI
