import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Right
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosAnchoredInverseLEnvelope.Euler
namespace ConcAnchorBudget
open ConcAnchorShift
open ConcentratedKernel
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux
noncomputable section
def decay (m : ℕ) := (m:ℝ)^(-(3/2):ℝ)
def scale (N : ℕ) := Real.exp 20 / Real.sqrt (N:ℝ) * (Real.log (N:ℝ)+1)

theorem decay_sum : Summable decay ∧ ∑' m, decay m ≤ 3 := by
  refine ⟨Real.summable_nat_rpow.mpr (by norm_num),?_⟩
  have h := AnchoredInverse.zeta_tail_upper (σ:=3/2) (by norm_num) (N:=1) (by norm_num)
  rw [AnchoredInverse.norm_zeta_eq_tsum_rpow (by norm_num)] at h
  norm_num [AnchoredInverse.rpowSum,decay] at h ⊢
  exact h

theorem anchor_factor {m : ℕ} (hm : 0 < m) {η : ℝ} (he : η≤1/16) :
    Real.sqrt (m:ℝ)*ArithmeticFunction.vonMangoldt m*(m:ℝ)^(-(5/2-η)) ≤ 4*decay m := by
  have hR : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR (1/4:ℝ))
  rw [Real.log_rpow hR] at hlog
  have hv : ArithmeticFunction.vonMangoldt m ≤ 4*(m:ℝ)^(1/4:ℝ) := by linarith only [hlog,ArithmeticFunction.vonMangoldt_le_log (n:=m)]
  calc
    _ ≤ Real.sqrt (m:ℝ)*(4*(m:ℝ)^(1/4:ℝ))*(m:ℝ)^(-(5/2-η)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)) (by positivity)
    _ = 4*(m:ℝ)^((1/2:ℝ)+1/4-(5/2-η)) := by
      rw [Real.sqrt_eq_rpow,Real.rpow_sub hR,Real.rpow_add hR,Real.rpow_neg hR.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : (1/2:ℝ)+1/4-(5/2-η) ≤ -(3/2))) (by norm_num)

theorem scale_nonneg {N : ℕ} (hN : 0<N) : 0 ≤ scale N := by
  have h1 : (1:ℝ)≤N := by exact_mod_cast hN
  unfold scale
  positivity [Real.log_nonneg h1]

set_option maxRecDepth 8192 in
theorem swap (N m n : ℕ) (α β : ℝ) :
    shiftWeight N (m,n) α β = shiftWeight N (n,m) β α := by
  simp only [shiftWeight,weightFn,or_comm (a:=m=0) (b:=n=0)]
  split_ifs <;> first | rfl | (rw [mul_comm ((m:ℝ)/N) ((n:ℝ)/N), add_comm (m:ℝ) (n:ℝ)]; ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem weight_le {N : ℕ} (hN : 0<N) (m n : ℕ) {η β : ℝ} (he : η≤1/16) (hb : 0≤β) :
    |shiftWeight N (m,n) (5/2-η) β| ≤ scale N * (4*decay m)*ee 1 N n := by
  have hR : (0:ℝ)<N := by exact_mod_cast hN
  have hsc := scale_nonneg hN
  have hg : 0 ≤ decay m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases h : m=0 ∨ n=0
  · simpa only [shiftWeight,if_pos h,abs_zero] using (mul_nonneg (mul_nonneg hsc (by positivity : 0≤4*decay m)) (ee_pos _ _ _).le)
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hmn : 0 ≤ (n:ℝ)/N := by positivity
  have hlog : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hv := vonMangoldt_ee N n hN
  have hne : ee 18 N n ≤ ee 1 N n := by
    apply Real.exp_le_exp.mpr
    change -(18/(N:ℝ)*n) ≤ -(1/(N:ℝ)*n)
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hR.le) (Nat.cast_nonneg n)
  have htilt := Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hb)
  have hz := (Complex.abs_re_le_norm (selW (((m:ℝ)+n)/N))).trans (selW_norm_le _ (by positivity))
  have hsqr : Real.sqrt ((n:ℝ)/N) ≤ Real.exp ((n:ℝ)/N) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [sq_nonneg ((n:ℝ)/N)]⟩
  have hs : Real.sqrt ((n:ℝ)/N)*|(selW (((m:ℝ)+n)/N)).re| ≤ Real.exp 20*ee 19 N n := by
    calc
      _ ≤ Real.exp ((n:ℝ)/N)*Real.exp (20*(1-((m:ℝ)+n)/N)) :=
        mul_le_mul hsqr hz (abs_nonneg _) (Real.exp_nonneg _)
      _ ≤ _ := by
        dsimp only [ee]
        rw [← Real.exp_add,← Real.exp_add]
        apply Real.exp_le_exp.mpr
        field_simp
        linarith only [Nat.cast_nonneg (α:=ℝ) m]
  let M := Real.sqrt (m:ℝ)*ArithmeticFunction.vonMangoldt m*(m:ℝ)^(-(5/2-η))
  have hM : 0≤M := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
  have hvn : 0≤ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hcond : 0≤(n:ℝ)^(-β) := by positivity
  have hNn : (ArithmeticFunction.vonMangoldt n*ee 19 N n)*(n:ℝ)^(-β) ≤ (Real.log N+1)*ee 1 N n := by
    exact ((mul_le_of_le_one_right (mul_nonneg hvn (ee_pos _ _ _).le) htilt).trans hv).trans
      (mul_le_mul_of_nonneg_left hne (by linarith))
  have hlocal := mul_le_mul (anchor_factor hm he) hNn (mul_nonneg (mul_nonneg hvn (ee_pos _ _ _).le) hcond) (by positivity : 0≤4*decay m)
  simp only [shiftWeight,if_neg h,weightFn,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n:=m)),
    abs_of_nonneg hvn,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _),
    abs_of_nonneg hcond,Real.sqrt_mul (by positivity : 0 ≤ (m:ℝ)/N),
    Real.sqrt_div (Nat.cast_nonneg m),abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (m:ℝ)/Real.sqrt (N:ℝ))]
  calc
    _ = (1/Real.sqrt (N:ℝ))*M*(ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-β))*
        (Real.sqrt ((n:ℝ)/N)*|(selW (((m:ℝ)+n)/N)).re|) := by dsimp only [M]; ring
    _ ≤ (1/Real.sqrt (N:ℝ))*M*(ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-β))*(Real.exp 20*ee 19 N n) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Real.exp 20/Real.sqrt (N:ℝ))*(M*((ArithmeticFunction.vonMangoldt n*ee 19 N n)*(n:ℝ)^(-β))) := by ring
    _ ≤ (Real.exp 20/Real.sqrt (N:ℝ))*((4*decay m)*((Real.log N+1)*ee 1 N n)) :=
      mul_le_mul_of_nonneg_left hlocal (by positivity)
    _ = _ := by dsimp only [scale]; ring

end
end ConcAnchorBudget
