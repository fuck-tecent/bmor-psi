import Mathlib
open ArithmeticFunction Real
namespace DyadicMangoldtEnvelope
private theorem kernel (r : ℝ) (hr : 0 ≤ r) :
    r^65*exp (84*(1-r))*exp r ≤ 128*exp (-r) := by
  have ht : r ≤ 4/5*exp (5/4*r-1) := by linarith [add_one_le_exp (5/4*r-1)]
  have hp := pow_le_pow_left₀ hr ht 65
  rw [mul_pow,←exp_nat_mul] at hp
  have hex : exp 19 ≤ (11/4 : ℝ)^19 := by
    have h1 : exp 1 ≤ 11/4 := by linarith [exp_one_lt_d9]
    simpa only [←exp_nat_mul,Nat.cast_ofNat,mul_one] using pow_le_pow_left₀ (exp_pos 1).le h1 19
  have hconst : (4/5:ℝ)^65*exp 19 ≤ 128 := calc
    _ ≤ (4/5:ℝ)^65*(11/4:ℝ)^19 := by gcongr
    _ ≤ _ := by norm_num
  calc
    _ ≤ ((4/5:ℝ)^65 * exp ((65:ℝ)*(5/4*r-1)))*exp (84*(1-r))*exp r := by gcongr; exact_mod_cast hp
    _ = (4/5:ℝ)^65 * exp (65*(5/4*r-1)+84*(1-r)+r) := by rw [exp_add,exp_add];ring
    _ ≤ (4/5:ℝ)^65 * exp (19+ -r) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
    _ ≤ _ := by rw [exp_add,←mul_assoc];gcongr

private theorem coeff (N n:ℕ) (hn:2≤N) :
    vonMangoldt n ≤ (1+log (N:ℝ))*exp ((n:ℝ)/N) := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hl := log_nonneg hNr
  by_cases hz:n=0
  · subst n;simp;linarith
  have hN : (N:ℝ) ≠ 0 := by positivity
  have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hz
  let x := (n:ℝ)/N
  have hx : 0≤x := by dsimp [x];positivity
  have hlog : log (n:ℝ) ≤ log (N:ℝ)+x := by
    have h := log_le_sub_one_of_pos (show 0<x by dsimp [x];positivity)
    rw [show log x=log (n:ℝ)-log (N:ℝ) from log_div hn'.ne' hN] at h
    linarith
  have he : 1≤exp x := one_le_exp hx
  have he' := mul_le_mul_of_nonneg_left he hl
  change _ ≤ (1+log (N:ℝ))*exp x
  linarith only [vonMangoldt_le_log (n:=n),hlog,he',add_one_le_exp x]
end DyadicMangoldtEnvelope
set_option maxRecDepth 3000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicMangoldtWeightEnvelope : (by
  classical
  exact
    let L := fun (N : ℕ) => 1+Real.log (N : ℝ)
    let weight := fun (N n m : ℕ) =>
      let x := (n : ℝ)/(N : ℝ)
      let y := (m : ℝ)/(N : ℝ)
      let r := x+y
      Real.sqrt (x*y)*r^64*Real.exp (84*(1-r))*Real.sinc (Real.pi*(r-1))^2*
        ArithmeticFunction.vonMangoldt n*ArithmeticFunction.vonMangoldt m
    ∀ (N n m : ℕ), 2 ≤ N →
      0 ≤ weight N n m ∧
      weight N n m ≤ 128*(L N)^2*Real.exp (-((n : ℝ)+(m : ℝ))/(N : ℝ))) := by
  intro L weight N n m hn
  let x := (n:ℝ)/N
  let y := (m:ℝ)/N
  let r := x+y
  have hx : 0≤x := by dsimp [x];positivity
  have hy : 0≤y := by dsimp [y];positivity
  have hr : 0≤r := add_nonneg hx hy
  have hl : 0≤L N := by
    have h := log_nonneg (show (1:ℝ)≤N by exact_mod_cast (show 1≤N by omega))
    dsimp only [L];linarith
  have hs : sqrt (x*y) ≤ r := (sqrt_le_left hr).mpr (by dsimp only [r];nlinarith [sq_nonneg x,sq_nonneg y,mul_nonneg hx hy])
  have ht : sinc (Real.pi*(r-1))^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one (Real.pi*(r-1))) 2
  have h1 : vonMangoldt n ≤ L N*exp x := DyadicMangoldtEnvelope.coeff N n hn
  have h2 : vonMangoldt m ≤ L N*exp y := DyadicMangoldtEnvelope.coeff N m hn
  change 0 ≤ sqrt (x*y)*r^64*exp (84*(1-r))*sinc (Real.pi*(r-1))^2*vonMangoldt n*vonMangoldt m ∧ _
  constructor
  · positivity
  change sqrt (x*y)*r^64*exp (84*(1-r))*sinc (Real.pi*(r-1))^2*vonMangoldt n*vonMangoldt m ≤ _
  calc
    _ ≤ r*r^64*exp (84*(1-r))*1*(L N*exp x)*(L N*exp y) := by gcongr
    _ = (L N)^2*(r^65*exp (84*(1-r))*exp r) := by rw [show exp r = exp x * exp y from exp_add x y,pow_succ r 64];ring
    _ ≤ (L N)^2*(128*exp (-r)) := mul_le_mul_of_nonneg_left (DyadicMangoldtEnvelope.kernel r hr) (sq_nonneg _)
    _ = _ := by rw [show -((n:ℝ)+(m:ℝ))/(N:ℝ) = -r by dsimp only [r,x,y];ring];ring
