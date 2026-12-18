import Conjectures.BenGreen.ParityPredecessor.Base53

noncomputable section
open Finset Filter
open scoped Classical
namespace BG53

def zz (H : ℕ) : ℕ :=
  ⌊Real.exp ((Real.log (H:ℝ)) ^ ((1:ℝ)/2-(1/2)/16))⌋₊

def ww (H : ℕ) : ℕ := ⌈(H:ℝ)^((1:ℝ)/40)⌉₊

def rough (H n : ℕ) : Prop :=
  ∀ p ∈ (Icc 1 (zz H)).filter Nat.Prime, ¬ p ∣ n

theorem rough_mul (H a b : ℕ) :
    rough H (a*b) ↔ rough H a ∧ rough H b := by
  constructor
  · intro h
    exact ⟨fun p hp ha => h p hp (dvd_mul_of_dvd_left ha b),
      fun p hp hb => h p hp (dvd_mul_of_dvd_right hb a)⟩
  · rintro ⟨ha,hb⟩ p hp
    exact ((Finset.mem_filter.mp hp).2).not_dvd_mul (ha p hp) (hb p hp)

private theorem eventually_large_real (A : ℝ) :
    ∀ᶠ H : ℕ in atTop, A ≤ (H:ℝ) :=
  (tendsto_natCast_atTop_atTop : Tendsto (fun H : ℕ => (H:ℝ)) atTop atTop).eventually
    (eventually_ge_atTop A)

private theorem zz_bound :
    ∀ᶠ H : ℕ in atTop, (zz H:ℝ) ≤ Real.sqrt (H:ℝ) := by
  filter_upwards [eventually_large_real (Real.exp 4)] with H hH
  have hH0 : 0 < (H:ℝ) := (Real.exp_pos _).trans_le hH
  let L := Real.log (H:ℝ)
  have hL : 4 ≤ L := (Real.le_log_iff_exp_le hH0).mpr hH
  have hLs : Real.sqrt L ≤ L/2 := by
    have hs := Real.sq_sqrt (show 0 ≤ L by linarith)
    have hs₀ := Real.sqrt_nonneg L
    nlinarith [sq_nonneg (Real.sqrt L-2)]
  have hp : L ^ ((1:ℝ)/2-(1/2)/16) ≤ L/2 := by
    calc
      _ ≤ L ^ ((1:ℝ)/2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = Real.sqrt L := (Real.sqrt_eq_rpow _).symm
      _ ≤ _ := hLs
  calc
    (zz H:ℝ) ≤ Real.exp (L ^ ((1:ℝ)/2-(1/2)/16)) := Nat.floor_le (Real.exp_nonneg _)
    _ ≤ Real.exp (L/2) := Real.exp_le_exp.mpr hp
    _ = Real.sqrt (H:ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hH0]
      congr 1
      dsimp [L]
      ring

theorem big_prime_rough :
    ∀ᶠ H : ℕ in atTop, ∀ p : ℕ, p.Prime → H < p^2 → rough H p := by
  filter_upwards [zz_bound] with H hH p hp hHlt q hq hqp
  obtain ⟨hq, hqp'⟩ := Finset.mem_filter.mp hq
  have he := (Nat.prime_dvd_prime_iff_eq hqp' hp).mp hqp
  subst q
  have hple : (p:ℝ) ≤ Real.sqrt (H:ℝ) :=
    (show (p:ℝ) ≤ (zz H:ℝ) by exact_mod_cast (Finset.mem_Icc.mp hq).2).trans hH
  have hps : (p:ℝ)^2 ≤ (H:ℝ) := by
    calc
      _ ≤ (Real.sqrt (H:ℝ))^2 := pow_le_pow_left₀ (by positivity) hple _
      _ = _ := Real.sq_sqrt (by positivity)
  exact not_le_of_gt hHlt (by exact_mod_cast hps)

theorem ww_bounds :
    ∀ᶠ H : ℕ in atTop, 1 ≤ ww H ∧ (ww H:ℝ)^2 ≤ (H:ℝ)^((3:ℝ)/50) ∧
      (H:ℝ)^((1:ℝ)/40) ≤ ww H := by
  filter_upwards [eventually_large_real ((4:ℝ)^100)] with H hH
  have hH0 : 0 < (H:ℝ) := (by positivity : (0:ℝ) < 4^100).trans_le hH
  have hH1 : 1 ≤ (H:ℝ) := (by norm_num : (1:ℝ) ≤ 4^100).trans hH
  let x := (H:ℝ)^((1:ℝ)/40)
  have hx : 1 ≤ x := Real.one_le_rpow hH1 (by norm_num)
  have hcl : x ≤ (ww H:ℝ) := Nat.le_ceil x
  have hcu : (ww H:ℝ) ≤ 2*x :=
    (Nat.ceil_lt_add_one (show 0 ≤ x by linarith)).le.trans (by linarith)
  have h4 : (4:ℝ) ≤ (H:ℝ)^((1:ℝ)/100) := by
    calc
      (4:ℝ) = ((4:ℝ)^100)^((1:ℝ)/100) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hH (by norm_num)
  refine ⟨by exact_mod_cast hx.trans hcl, ?_, hcl⟩
  calc
    (ww H:ℝ)^2 ≤ (2*x)^2 := pow_le_pow_left₀ (by positivity) hcu _
    _ = 4*x^2 := by ring
    _ = 4*(H:ℝ)^((1:ℝ)/20) := by
      dsimp only [x]
      rw [← Real.rpow_mul_natCast hH0.le]
      norm_num
    _ ≤ (H:ℝ)^((1:ℝ)/100) * (H:ℝ)^((1:ℝ)/20) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (H:ℝ)^((3:ℝ)/50) := by rw [← Real.rpow_add hH0]; norm_num

end BG53
