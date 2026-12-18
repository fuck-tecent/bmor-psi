import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer001
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer015
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer016
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer017
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.Ideal

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

private alias outerBase_map_mul := map_mul

private alias outerBase_map_one := map_one

private alias outerBase_map_pow := map_pow

private alias outerBase_map_prod := map_prod

private alias outerBase_map_sub := map_sub

private alias outerBase_map_sum := map_sum

section Src173

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open NumberField

variable {f : ℤ[X]} {B : ℝ} {x : ℂ}

theorem norm_eval_le (f : ℤ[X]) (hB : 1 ≤ B) (hx : ‖x‖ ≤ B)
    {n : ℕ} (hn : f.natDegree ≤ n) :
    ‖(f.map (Int.castRingHom ℂ)).eval x‖ ≤ ul1 f * B^n := by
  rw [eval_map,eval₂_eq_sum_range,ul1_eq_range (Nat.lt_succ_self f.natDegree),sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul,norm_pow,Int.coe_castRingHom,Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans
     (pow_le_pow_right₀ hB ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hn)))
    (abs_nonneg _)

theorem Rev.norm_root (h : Rev f f.natDegree B) (hf : f.Monic) (hB : 1 ≤ B)
    (hn : 0 < f.natDegree) (hx : (f.map (Int.castRingHom ℂ)).eval x = 0) :
    ‖x‖ ≤ f.natDegree * B := by
  have hB' := zero_lt_one.trans_le hB
  by_contra! hlt
  have hxB : B < ‖x‖ :=
    lt_of_le_of_lt (le_mul_of_one_le_left hB'.le (by exact_mod_cast hn)) hlt
  have hx0 : 0 < ‖x‖ := hB'.trans hxB
  rw [eval_map,eval₂_eq_sum_range,sum_range_succ,hf.coeff_natDegree,map_one,one_mul] at hx
  have hlead : ‖x‖^f.natDegree =
      ‖∑ j ∈ range f.natDegree, (Int.castRingHom ℂ) (f.coeff j) * x^j‖ := by
    rw [eq_neg_of_add_eq_zero_left hx,norm_neg,norm_pow]
  have hterm (j : ℕ) (hj : j ∈ range f.natDegree) :
      ‖(Int.castRingHom ℂ) (f.coeff j) * x^j‖ ≤ B * ‖x‖^(f.natDegree-1) := by
    have hj' := mem_range.mp hj
    rw [norm_mul,norm_pow,Int.coe_castRingHom,Complex.norm_intCast]
    refine (mul_le_mul_of_nonneg_right (h j hj'.le) (by positivity : 0 ≤ ‖x‖^j)).trans ?_
    rw [show f.natDegree-j = (f.natDegree-1-j)+1 by omega,pow_succ',mul_assoc,
      show f.natDegree-1 = f.natDegree-1-j+j by omega]
    rw [show f.natDegree-1-j+j-j = f.natDegree-1-j by omega, pow_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB'.le hxB.le _) (by positivity)) hB'.le
  have hsum := (norm_sum_le _ _).trans
    (sum_le_card_nsmul (range f.natDegree) _ _ hterm)
  rw [card_range,nsmul_eq_mul,←hlead, ←mul_assoc] at hsum
  have hp : ‖x‖^f.natDegree = ‖x‖ * ‖x‖^(f.natDegree-1) := by
    rw [←pow_succ',Nat.sub_add_cancel hn]
  rw [hp] at hsum
  exact (not_lt_of_ge hsum) (mul_lt_mul_of_pos_right hlt (by positivity))

namespace Star
variable {a U G M : ℕ} (S : Star a U) (h : G.Coprime M)

theorem small_E [NeZero M] (hG : 0 < G) (j : ℕ) :
    |((S.E h).coeff j:ℝ)| ≤ (G:ℝ) * M := by
  have he : 0 ≤ (S.E h).coeff j ∧ (S.E h).coeff j < (G:ℤ) * M :=
    perturb_bound h hG _ j
  rw [abs_of_nonneg (by exact_mod_cast he.1)]
  exact_mod_cast he.2.le

theorem rev_sim [NeZero M] (hU : 0 < U) (hG : 0 < G)
    (hB : 1 + (3*(U:ℝ))*(3*U) ≤ B) (hM : (G:ℝ) * M ≤ B^U) :
    Rev (S.sim h) (S.sim h).natDegree (2*B) := by
  rw [S.degree_sim h hU]
  have hB' : 1 ≤ B := le_trans (le_add_of_nonneg_right (by positivity)) hB
  have hB0 := zero_le_one.trans hB'
  have hr := (rev_grid 0 (3*U)).mono (R:=B) (by positivity)
    (by simpa only [Nat.cast_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat] using hB)
  intro j hj
  rw [sim,coeff_add,Int.cast_add]
  apply (abs_add_le _ _).trans
  by_cases hju : j ≤ U
  · have hE := ((S.small_E h hG j).trans hM).trans
      (pow_le_pow_right₀ hB' (show U ≤ 3*U-j by omega))
    apply (add_le_add (hr j hj) hE).trans
    rw [← two_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt ((S.degree_E h).trans_lt (by omega)),
      Int.cast_zero,abs_zero,add_zero]
    exact (hr j hj).trans (pow_le_pow_left₀ hB0 (by linarith) _)

theorem norm_sim_root [NeZero M] (hU : 0 < U) (hG : 0 < G)
    (hB : 1 + (3*(U:ℝ))*(3*U) ≤ B) (hM : (G:ℝ) * M ≤ B^U)
    (hx : ((S.sim h).map (Int.castRingHom ℂ)).eval x = 0) : ‖x‖ ≤ 6*U*B := by
  have hB' : 1 ≤ B := le_trans (le_add_of_nonneg_right (by positivity)) hB
  have he := (S.rev_sim h hU hG hB hM).norm_root (S.monic_sim h hU) (by linarith)
    (by rw [S.degree_sim h hU]; omega) hx
  rw [S.degree_sim h hU,Nat.cast_mul,Nat.cast_ofNat] at he
  exact he.trans_eq (by ring)

theorem bound_P [NeZero M] (hU : 0 < U) (hG : 0 < G)
    (hB : 1 + (3*(U:ℝ))*(3*U) ≤ B) (hM : (G:ℝ) * M ≤ B^U)
    {m : ℕ} (hm : 3*U ≤ m) :
    ul1 (S.P h hU hm) ≤ (1+(m:ℝ))^m * (2*B)^m * ((m:ℝ)+1) * 3^m := by
  have hB' : 1 ≤ B := le_trans (le_add_of_nonneg_right (by positivity)) hB
  have hd := division_bound (S.monic_sim h hU) (by rw [S.degree_sim h hU]; omega)
    (S.rev_sim h hU hG hB hM) (by linarith) (natDegree_grid 0 m).le
  have hp : ul1 (S.P h hU hm) ≤ ul1 (grid 0 m %ₘ S.sim h) := by
    have hdeg := S.degree_P h hU hG hm
    rw [S.P_spec h hU hm,ul1_eq_range hdeg,ul1_eq_range ((natDegree_C_mul_le _ _).trans_lt hdeg)]
    apply sum_le_sum
    intro j _
    rw [coeff_C_mul,Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (by positivity : 0 ≤ (G:ℝ))]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hG)
  have hg := grid_bound 0 m
  rw [Nat.cast_zero,add_zero] at hg
  exact (hp.trans ((le_add_of_nonneg_left (ul1_nonneg _)).trans hd)).trans
    (by gcongr)

end Star

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k) (j : ι) (i : Fin 2)

def logLoss : ℝ := ((k:ℝ)+1) * D.r * Real.log (D.ℓ j) / D.U i
def radius : ℝ := (1+3*(D.U i:ℝ))^2 * (1+k) * Real.exp (D.logLoss j i)

theorem logLoss_nonneg : 0 ≤ D.logLoss j i := by
  have h : 0 ≤ Real.log (D.ℓ j) := Real.log_nonneg (by exact_mod_cast (D.hp j).one_lt.le)
  unfold logLoss
  positivity

theorem radius_ge : 1 + (3*(D.U i:ℝ))*(3*D.U i) ≤ D.radius j i := by
  have hh := Real.one_le_exp_iff.mpr (D.logLoss_nonneg j i)
  exact ((show 1 + (3*(D.U i:ℝ))*(3*D.U i) ≤ (1+3*(D.U i:ℝ))^2 by
      nlinarith [Nat.cast_nonneg (α:=ℝ) (D.U i)]).trans
      (le_mul_of_one_le_right (by positivity) (show 1 ≤ (1:ℝ)+k by simp))).trans
    (le_mul_of_one_le_right (by positivity) hh)

theorem one_le_radius : 1 ≤ D.radius j i :=
  le_trans (le_add_of_nonneg_right (by positivity)) (D.radius_ge j i)

theorem GM_le : (D.G j:ℝ) * D.M j ≤ D.radius j i ^ D.U i := by
  have hU : 0 < (D.U i:ℝ) := by exact_mod_cast D.hU i
  have hℓ : 0 < (D.ℓ j:ℝ) := by exact_mod_cast (D.hp j).pos
  have hG : (D.G j:ℝ) ≤ k * (D.M j:ℝ)^k := by exact_mod_cast D.G_le j
  have hpow : Real.exp (D.logLoss j i) ^ D.U i = (D.M j:ℝ)^(k+1) := by
    rw [←Real.exp_nat_mul,logLoss,mul_div_cancel₀ _ hU.ne',mul_assoc,←Nat.cast_succ,
      Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hℓ,M,Nat.cast_pow]
  have hb : 1+(k:ℝ) ≤ (1+3*(D.U i:ℝ))^2 * (1+k) :=
    le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  rw [radius,mul_pow,hpow,pow_succ (D.M j:ℝ) k,←mul_assoc]
  refine mul_le_mul_of_nonneg_right (hG.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (((le_add_of_nonneg_left zero_le_one).trans hb).trans
      (le_self_pow₀ ((le_add_of_nonneg_right (by positivity)).trans hb) (D.hU i).ne')) (by positivity)

theorem radius_log : Real.log (D.radius j i) =
    2 * Real.log (1+3*(D.U i:ℝ)) + Real.log (1+(k:ℝ)) + D.logLoss j i := by
  rw [radius,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_exp,Real.log_pow,Nat.cast_ofNat]

variable {K : Type*} [Field K] [NumberField K]

theorem xi_bound (w : D.Label K) (σ : 𝓞 K →+* ℂ) :
    ‖σ (D.xi w i)‖ ≤ 6 * D.U i * D.radius w.1 i := by
  let : NeZero (D.M w.1) := ⟨(D.M_pos w.1).ne'⟩
  apply (D.S i).norm_sim_root (D.coprime w.1) (D.hU i) (D.G_pos w.1)
    (D.radius_ge w.1 i) (D.GM_le w.1 i)
  have h := congrArg σ (D.eval_zero w i)
  rw [← eval_map_apply,Polynomial.map_map,map_zero,
    RingHom.ext_int (σ.comp (Int.castRingHom (𝓞 K))) (Int.castRingHom ℂ)] at h
  exact h

theorem log_xi (w : D.Label K) (σ : 𝓞 K →+* ℂ) :
    Real.log (2 + ‖σ (D.xi w i)‖) ≤ Real.log (2+6*(D.U i:ℝ)) +
       (2 * Real.log (1+3*(D.U i:ℝ)) + Real.log (1+(k:ℝ)) + D.logLoss w.1 i) := by
  have hr := D.one_le_radius w.1 i
  rw [← D.radius_log,←Real.log_mul (by positivity) (by linarith)]
  apply Real.log_le_log (by positivity)
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) hr) (D.xi_bound i w σ)

theorem yi_bound (w : D.Label K) (σ : 𝓞 K →+* ℂ) :
    ‖σ (D.yi w i)‖ ≤ (‖σ (D.xi w i)‖ + ((D.l i + D.U i:ℕ):ℝ))^(D.l i + D.U i) := by
  let m := D.l i + D.U i
  have hg : 1 ≤ (D.G w.1:ℝ) := by exact_mod_cast D.G_pos w.1
  have he := congrArg (fun z => ‖σ z‖) (D.equation w i)
  simp only [outerBase_map_prod,map_sub,map_natCast,map_mul,norm_mul,Complex.norm_natCast,
    norm_prod] at he
  apply (le_mul_of_one_le_left (norm_nonneg _) hg).trans
  rw [← he]
  have haux (b : Fin m) (_ : b ∈ (univ : Finset (Fin m))) :
      ‖σ (D.xi w i) - (b.val:ℂ)‖ ≤ ‖σ (D.xi w i)‖ + (m:ℝ) := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_natCast]
    exact add_le_add_right (by exact_mod_cast b.isLt.le) _
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) haux).trans_eq (by simp [m])

theorem P_bound :
    ul1 (D.P j i) ≤ (1+((D.l i+D.U i:ℕ):ℝ))^(D.l i+D.U i) *
      (2*D.radius j i)^(D.l i+D.U i) * (((D.l i+D.U i:ℕ):ℝ)+1) * 3^(D.l i+D.U i) := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  exact (D.S i).bound_P (D.coprime j) (D.hU i) (D.G_pos j)
    (D.radius_ge j i) (D.GM_le j i) (D.hm i)

theorem log_yi (w : D.Label K) (σ : 𝓞 K →+* ℂ) :
    Real.log (2 + ‖σ (D.yi w i)‖) ≤
      Real.log 3 + ((D.l i + D.U i:ℕ):ℝ) *
      (Real.log (1+6*(D.U i:ℝ)+(D.l i+D.U i:ℕ)) +
       (2 * Real.log (1+3*(D.U i:ℝ)) + Real.log (1+(k:ℝ)) + D.logLoss w.1 i)) := by
  let m := D.l i + D.U i
  let b := 1+6*(D.U i:ℝ)+(m:ℝ)
  have hr := D.one_le_radius w.1 i
  have hb : 1 ≤ b := by unfold b; linarith [Nat.cast_nonneg (α:=ℝ) (D.U i),Nat.cast_nonneg (α:=ℝ) m]
  have hbp := zero_lt_one.trans_le hb
  have hrp := zero_lt_one.trans_le hr
  have hbr : 1 ≤ (b * D.radius w.1 i)^m := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hb hr)
  rw [← D.radius_log,←Real.log_mul (by exact hbp.ne') hrp.ne',← Real.log_pow,
    ←Real.log_mul (by norm_num) (by exact (zero_lt_one.trans_le hbr).ne')]
  apply Real.log_le_log (by positivity)
  have hs : ‖σ (D.xi w i)‖ + (m:ℝ) ≤ b * D.radius w.1 i := by
    unfold b
    rw [add_mul,add_mul,one_mul]
    exact add_le_add ((D.xi_bound i w σ).trans (le_add_of_nonneg_left hrp.le))
      (le_mul_of_one_le_right (by positivity) hr)
  have hy : ‖σ (D.yi w i)‖ ≤ (b * D.radius w.1 i)^m :=
    (D.yi_bound i w σ).trans (pow_le_pow_left₀ (by positivity) hs m)
  change 2 + ‖σ (D.yi w i)‖ ≤ 3 * (b * D.radius w.1 i)^m
  linarith

omit [NumberField K] in
theorem log_small {n : ℕ} (hn : n < D.M j) (σ : 𝓞 K →+* ℂ) :
    Real.log (2 + ‖σ n‖) ≤ Real.log 3 + D.r * Real.log (D.ℓ j) := by
  have hM : 1 ≤ (D.M j:ℝ) := by exact_mod_cast (D.M_gt j).le
  have hn' : (n:ℝ) ≤ D.M j := by exact_mod_cast hn.le
  rw [map_natCast,Complex.norm_natCast, ← Real.log_pow,← Nat.cast_pow,
    ← Real.log_mul (by norm_num) (by exact (zero_lt_one.trans_le hM).ne')]
  apply Real.log_le_log (by positivity)
  change 2 + (n:ℝ) ≤ 3 * (D.M j:ℝ)
  linarith

end Plan

end Singmaster.Roots
end

end Src173

section Src174

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

namespace Newton
variable {R T : Type*} [CommRing R] [CommRing T]

def jet (s : ℕ) (P : R[X]) (x d : R) :=
  ∑ j ∈ range s, (hasseDeriv j P).eval x * d^j

def step (s : ℕ) (A : R[X]) (x w : R) : ℕ → R
  | 0 => 0
  | n + 1 => step s A x w n - w * jet s A x (step s A x w n)

def frozen (s : ℕ) (A P : R[X]) (x w : R) :=
  jet s P x (step s A x w (s-1))

def recover (s : ℕ) (D w : R) := w * ∑ j ∈ range s, (1-w*D)^j

def result (s : ℕ) (A Q : R[X]) (x w : R) :=
  frozen s A Q x w * recover s (frozen s A (derivative A) x w) w

theorem map_jet (φ : R →+* T) (s : ℕ) (P : R[X]) (x d : R) :
    φ (jet s P x d) = jet s (P.map φ) (φ x) (φ d) := by
  simp only [jet, outerBase_map_sum,outerBase_map_mul,outerBase_map_pow,hasseDeriv_map,eval_map_apply]

theorem map_step (φ : R →+* T) (s : ℕ) (A : R[X]) (x w : R) (n : ℕ) :
    φ (step s A x w n) = step s (A.map φ) (φ x) (φ w) n := by
  induction n with
  | zero => rw [step,step,map_zero]
  | succ n ih => rw [step,map_sub,map_mul,map_jet,ih,step]

theorem map_result (φ : R →+* T) (s : ℕ) (A Q : R[X]) (x w : R) :
    φ (result s A Q x w) = result s (A.map φ) (Q.map φ) (φ x) (φ w) := by
  simp only [result,frozen,recover, outerBase_map_sum,outerBase_map_mul,outerBase_map_sub,outerBase_map_one,
    outerBase_map_pow,map_jet,map_step,derivative_map]

variable {x d t w v : R} {s n : ℕ} {I : Ideal R} {A : R[X]}

theorem jet_error (s : ℕ) (P : R[X]) (x : R) (hd : d ∈ I) :
    P.eval (x + d) - jet s P x d ∈ I^s := by
  rw [add_comm x d,← taylor_eval x P d,
      eval_eq_sum_range' (n:=s+((taylor x P).natDegree+1)) (by omega),sum_range_add]
  simp only [taylor_coeff,jet, add_sub_cancel_left]
  apply Submodule.sum_mem
  intro j _
  apply Ideal.mul_mem_left
  exact Ideal.pow_le_pow_right (Nat.le_add_right s j) (Ideal.pow_mem_pow hd (s+j))

theorem linear_error (hA : A.eval t = 0) (hv : (derivative A).eval t * v = 1)
    (hw : w - v ∈ I) (hn : 0 < n) {z : R} (hz : z-t ∈ I^n) :
    z - t - w * A.eval z ∈ I^(n+1) := by
  obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add A t (z-t)
  rw [add_sub_cancel,hA,add_zero] at hc
  have h₁ : 1-w*(derivative A).eval t ∈ I := by
    rw [← hv]
    convert I.mul_mem_left (-((derivative A).eval t)) hw using 1
    ring
  have h₂ : z-t ∈ I := Ideal.pow_le_self hn.ne' hz
  have h₃ : 1-w*(derivative A).eval t - w*c*(z-t) ∈ I :=
    I.sub_mem h₁ (I.mul_mem_left _ h₂)
  rw [← hc, show z - t - w * (c * (z - t)^2 + (derivative A).eval t * (z-t)) =
       (z-t) * (1-w*(derivative A).eval t - w*c*(z-t)) by ring, pow_succ]
  exact Ideal.mul_mem_mul hz h₃

theorem step_order (hA : A.eval t = 0) (hv : (derivative A).eval t * v = 1)
    (hx : x-t ∈ I) (hw : w-v ∈ I) (hn : n < s) :
    x + step s A x w n - t ∈ I^(n+1) := by
  induction n with
  | zero => simpa only [step,add_zero,Nat.zero_add,pow_one] using hx
  | succ n ih =>
    have h := ih (by omega)
    have hq : step s A x w n ∈ I := by
      convert I.sub_mem (Ideal.pow_le_self (Nat.succ_ne_zero n) h) hx using 1
      ring
    have h₁ := linear_error hA hv hw (by omega : 0 < n+1) h
    have h₂ := Ideal.pow_le_pow_right (I:=I) (show n+1+1 ≤ s by omega) (jet_error s A x hq)
    rw [step]
    convert (I^(n+1+1)).add_mem h₁ ((I^(n+1+1)).mul_mem_left w h₂) using 1
    ring

theorem frozen_order (hA : A.eval t = 0) (hv : (derivative A).eval t * v = 1)
    (hx : x-t ∈ I) (hw : w-v ∈ I) (hs : 0 < s) (P : R[X]) :
    frozen s A P x w - P.eval t ∈ I^s := by
  have h := step_order hA hv hx hw (show s-1 < s by omega)
  rw [Nat.sub_add_cancel hs] at h
  have hq : step s A x w (s-1) ∈ I := by
    convert I.sub_mem (Ideal.pow_le_self hs.ne' h) hx using 1
    ring
  have h₁ := (I^s).mem_of_dvd (sub_dvd_eval_sub _ _ P) h
  rw [frozen]
  convert (I^s).sub_mem h₁ (jet_error s P x hq) using 1
  ring

theorem recover_order {D d₀ : R} (hd : d₀ * v = 1) (hw : w-v ∈ I)
    (hs : 0 < s) (hD : D-d₀ ∈ I^s) : recover s D w - v ∈ I^s := by
  have he : 1 - w*D ∈ I := by
    rw [← hd]
    convert I.sub_mem (I.mul_mem_left (-d₀) hw)
      (I.mul_mem_left w (Ideal.pow_le_self hs.ne' hD)) using 1
    ring
  have hge : D * recover s D w = 1 - (1-w*D)^s := by
    rw [recover,← mul_assoc, mul_comm D w,← mul_neg_geom_sum (1-w*D) s, sub_sub_cancel]
  have h₁ : D * recover s D w - 1 ∈ I^s := by
    rw [hge, sub_right_comm, sub_self, zero_sub]
    exact (I^s).neg_mem (Ideal.pow_mem_pow he s)
  have h₂ := (I^s).mul_mem_left v ((I^s).sub_mem h₁ ((I^s).mul_mem_right (recover s D w) hD))
  convert h₂ using 1
  linear_combination -(recover s D w) * hd

theorem result_order (hA : A.eval t = 0) (hv : (derivative A).eval t * v = 1)
    (hx : x-t ∈ I) (hw : w-v ∈ I) (hs : 0 < s) (Q : R[X]) :
    result s A Q x w - Q.eval t * v ∈ I^s := by
  have hq := frozen_order hA hv hx hw hs Q
  have hd := frozen_order hA hv hx hw hs (derivative A)
  have hrec := recover_order hv hw hs hd
  rw [result]
  convert (I^s).add_mem ((I^s).mul_mem_left (frozen s A Q x w) hrec)
    ((I^s).mul_mem_right v hq) using 1
  ring

end Newton

end Singmaster.Roots
end

end Src174

section Src175

noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset

namespace Newton
variable {R T : Type*} [CommRing R] [CommRing T]

def form (s : ℕ) (A Q : Polynomial R) : MvPolynomial (Fin 2) R :=
  result s (A.map C) (Q.map C) (X 0) (X 1)

theorem form_map (φ : R →+* T) (s : ℕ) (A Q : Polynomial R) :
    MvPolynomial.map φ (form s A Q) = form s (A.map φ) (Q.map φ) := by
  have hc : ((MvPolynomial.map φ : MvPolynomial (Fin 2) R →+* _).comp C) =
      (C (σ:=Fin 2)).comp φ := by
    apply RingHom.ext
    intro z
    exact map_C φ z
  rw [form,map_result,map_X,map_X,Polynomial.map_map,Polynomial.map_map,hc,
    form,Polynomial.map_map,Polynomial.map_map]

theorem translated (s : ℕ) (A Q : Polynomial R) (t w : R) :
    translate ![t,w] (form s A Q) =
      result s (A.map C) (Q.map C) (C t + X 0) (C w + X 1) := by
  let φ := (translate ![t,w]).toRingHom
  have hc : φ.comp (C (σ:=Fin 2)) = C := by
    apply RingHom.ext
    intro z
    exact translate_C ![t,w] z
  change φ (form s A Q) = _
  rw [form,map_result,Polynomial.map_map,Polynomial.map_map,hc]
  simp only [φ, AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    translate_X,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem coeff_form {s : ℕ} (hs : 0 < s) (A Q : Polynomial R) (t w : R)
    (ht : A.eval t = 0) (hw : (Polynomial.derivative A).eval t * w = 1)
    (m : Fin 2 →₀ ℕ) (hm : m.degree < s) :
    (translate ![t,w] (form s A Q)).coeff m =
      (C (σ:=Fin 2) (Q.eval t * w)).coeff m := by
  let I := idealOfVars (Fin 2) R
  have h₁ : (A.map C).eval (C (σ:=Fin 2) t) = 0 := by
    rw [Polynomial.eval_map_apply,ht,map_zero]
  have h₂ : (Polynomial.derivative (A.map C)).eval (C (σ:=Fin 2) t) * C w = 1 := by
    rw [Polynomial.derivative_map,Polynomial.eval_map_apply,← map_mul,hw,map_one]
  have hx : C t + X 0 - C t ∈ I := by
    rw [add_sub_cancel_left]
    exact Ideal.subset_span (Set.mem_range_self (0:Fin 2))
  have hy : C w + X 1 - C w ∈ I := by
    rw [add_sub_cancel_left]
    exact Ideal.subset_span (Set.mem_range_self (1:Fin 2))
  have he := result_order h₁ h₂ hx hy hs (Q.map C)
  rw [Polynomial.eval_map_apply,← map_mul, ← translated] at he
  have h := (mem_pow_idealOfVars_iff' _ _).mp he m hm
  rw [coeff_sub, sub_eq_zero] at h
  exact h

theorem trunc_form {s : ℕ} (hs : 0 < s) (A Q : Polynomial R) (t w : R)
    (ht : A.eval t = 0) (hw : (Polynomial.derivative A).eval t * w = 1) :
    Graph.trunc s (translate ![t,w] (form s A Q)) = C (Q.eval t * w) := by
  apply MvPolynomial.ext
  intro m
  refine (Graph.coeff_trunc s (translate ![t,w] (form s A Q)) m).trans ?_
  split
  · exact coeff_form hs _ _ _ _ ht hw _ ‹_›
  · rename_i hm
    have hn : (0:Fin 2 →₀ ℕ) ≠ m := by
      rintro rfl
      simp [hs] at hm
    rw [coeff_C,ite_eq_right hn]

end Newton

namespace Chart
variable {R : Type*} [CommRing R]

def flat (D : Chart) (s : ℕ) : MvPolynomial (Fin 2) ℤ := Newton.form s D.A D.Q

theorem flat_map (D : Chart) (s : ℕ) (φ : ℤ →+* R) :
    MvPolynomial.map φ (D.flat s) = Newton.form s (D.A.map φ) (D.Q.map φ) :=
  Newton.form_map φ s D.A D.Q

theorem flat_congr {D E : Chart} (s : ℕ) (φ : ℤ →+* R)
    (hA : D.A.map φ = E.A.map φ) (hQ : D.Q.map φ = E.Q.map φ) :
    MvPolynomial.map φ (D.flat s) = MvPolynomial.map φ (E.flat s) := by
  rw [D.flat_map,E.flat_map,hA,hQ]

theorem flat_trunc (D : Chart) {s : ℕ} (hs : 0 < s) (φ : ℤ →+* R) (t w : R)
    (ht : (D.A.map φ).eval t = 0) (hw : (D.D₁.map φ).eval t * w = 1) :
    Graph.trunc s (translate ![t,w] (MvPolynomial.map φ (D.flat s))) =
      C ((D.Q.map φ).eval t * w) := by
  rw [D.flat_map]
  apply Newton.trunc_form hs _ _ _ _ ht
  rw [Polynomial.derivative_map]
  exact hw

theorem flat_value (D : Chart) {s : ℕ} (hs : 0 < s) (φ : ℤ →+* R) (t w y : R)
    (ht : (D.F.map φ).eval t = 0) (hw : (D.D₁.map φ).eval t * w = 1)
    (hy : (D.J.map φ).eval t = (D.V.map φ).eval t * y) :
    Graph.trunc s (translate ![t,w] (MvPolynomial.map φ (D.flat s))) = C y := by
  rw [D.flat_trunc hs φ t w (D.root_eval φ ht) hw,D.value_eval φ ht hy,
    mul_right_comm,hw,one_mul]

end Chart

namespace Star
variable {a U G M : ℕ} (S : Star a U) (h : G.Coprime M)
variable {R : Type*} [CommRing R]

theorem flat_congr [NeZero M] (hS : S.Good M) {H H' : Polynomial ℤ}
    (hval : ∀ u < U, (H'.map (red M)).eval (red M (node a u)) =
      (H.map (red M)).eval (red M (node a u))) (s : ℕ) :
    MvPolynomial.map (red M) ((S.aux h H H').flat s) =
      MvPolynomial.map (red M) ((S.base H).flat s) :=
  Chart.flat_congr s _ (S.aux_A h H H') (S.aux_Q h hS hval)

theorem flat_base {s u : ℕ} (hs : 0 < s) (hu : u < U) (φ : ℤ →+* R)
    (H : Polynomial ℤ) {w : R} (hw : φ ((S.base H).D₁.eval (node a u)) * w = 1) :
    Graph.trunc s (translate ![φ (node a u),w] (MvPolynomial.map φ ((S.base H).flat s))) =
      C (φ (H.eval (node a u))) := by
  apply Chart.flat_value _ hs
  · rw [Polynomial.eval_map_apply]
    exact (congrArg φ (S.eval_F hu)).trans (map_zero φ)
  · rw [Polynomial.eval_map_apply]
    exact hw
  · simp only [base,Polynomial.eval_map_apply, Polynomial.eval_mul,map_mul]

theorem flat_aux {s : ℕ} (hs : 0 < s) (φ : ℤ →+* R) (H H' : Polynomial ℤ)
    {t w : R} (ht : ((S.sim h).map φ).eval t = 0)
    (hw : ((S.aux h H H').D₁.map φ).eval t * w = 1) :
    Graph.trunc s (translate ![t,w] (MvPolynomial.map φ ((S.aux h H H').flat s))) =
      C ((H'.map φ).eval t) :=
  Chart.flat_value _ hs _ _ _ _ ht hw (S.num_eval h φ H H' ht)

end Star

end Singmaster.Roots
end

end Src175

section Src176

noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace Newton

structure Budget (U : ℕ) (B : ℝ) (n : ℕ) (P : (MvPolynomial (Fin 2) ℤ)) : Prop where
  first : degreeOf 0 P ≤ n*U
  second : degreeOf 1 P ≤ n
  size : ‖P‖ ≤ B^n

structure Scale (s U : ℕ) (B : ℝ) : Prop where
  two : 2 ≤ B
  len : (8:ℝ)*U + 1 ≤ B
  cut : (s:ℝ) ≤ B

theorem Scale.one {s U : ℕ} {B : ℝ} (h : Scale s U B) : 1 ≤ B := by
  linarith [h.two]

variable {s U n m : ℕ} {B : ℝ} {P Q : (MvPolynomial (Fin 2) ℤ)}

theorem Budget.raise (h : Budget U B n P) (hB : 1 ≤ B) (hm : n ≤ m) :
    Budget U B m P :=
  ⟨h.first.trans (Nat.mul_le_mul_right _ hm),h.second.trans hm,
    h.size.trans (pow_le_pow_right₀ hB hm)⟩

theorem Budget.mul (hp : Budget U B n P) (hq : Budget U B m Q) :
    Budget U B (n+m) (P*Q) := by
  refine ⟨?_,?_,?_⟩
  · rw [add_mul]
    exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add hp.first hq.first)
  · exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add hp.second hq.second)
  · rw [pow_add]
    exact (norm_mul_le _ _).trans
      (mul_le_mul hp.size hq.size (norm_nonneg _) ((norm_nonneg _).trans hp.size))

theorem Budget.sub (hp : Budget U B n P) (hq : Budget U B m Q) (hB : 2 ≤ B) :
    Budget U B (n+m+1) (P-Q) := by
  have hn := hp.raise (by linarith) (Nat.le_add_right n m)
  have hm := hq.raise (by linarith) (Nat.le_add_left m n)
  refine ⟨?_,?_,?_⟩
  · exact (degreeOf_sub_le _ _ _).trans
      ((max_le hn.first hm.first).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  · exact (degreeOf_sub_le _ _ _).trans
      ((max_le hn.second hm.second).trans (Nat.le_succ _))
  · rw [pow_succ]
    exact (norm_sub_le _ _).trans ((add_le_add hn.size hm.size).trans
      (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left hB ((norm_nonneg _).trans hn.size)))

theorem Budget.pow (hp : Budget U B n P) (j : ℕ) :
    Budget U B (j*n) (P^j) := by
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc]
    exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hp.first)
  · exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hp.second)
  · rw [mul_comm j n,pow_mul]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hp.size _)

theorem budget_sum {f : ℕ → (MvPolynomial (Fin 2) ℤ)} (h : ∀ j < m, Budget U B n (f j)) (hm : (m:ℝ) ≤ B) :
    Budget U B (n+1) (∑ j ∈ range m, f j) := by
  refine ⟨?_,?_,?_⟩
  · exact (degreeOf_sum_le _ _ _).trans ((Finset.sup_le (fun j hj => (h j (mem_range.mp hj)).first)).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  · exact (degreeOf_sum_le _ _ _).trans ((Finset.sup_le (fun j hj => (h j (mem_range.mp hj)).second)).trans
      (Nat.le_succ _))
  · have hsum := sum_le_card_nsmul (range m) (fun j => ‖f j‖) (B^n)
      (fun j hj => (h j (mem_range.mp hj)).size)
    rw [card_range,nsmul_eq_mul,mul_comm] at hsum
    have : 0 ≤ B := (Nat.cast_nonneg _).trans hm
    rw [pow_succ]
    exact (norm_sum_le _ _).trans (hsum.trans (mul_le_mul_of_nonneg_left hm (by positivity)))

theorem budget_zero : Budget U B 0 0 := by constructor <;> simp

theorem budget_one : Budget U B 0 1 := by constructor <;> simp

theorem budget_W (hB : 1 ≤ B) : Budget U B 1 (X 1) := by
  constructor
  · rw [degreeOf_X_of_ne (by decide : (0:Fin 2) ≠ 1)]; omega
  · simp
  · simpa only [norm_X,pow_one] using hB

structure Input (U : ℕ) (B : ℝ) (A : Polynomial ℤ) : Prop where
  degree : A.natDegree ≤ 8*U
  size : ∀ j, |(A.coeff j : ℝ)| ≤ B^2

variable {A Q₀ : Polynomial ℤ}

theorem input (hB : 1 ≤ B) (hd : A.natDegree ≤ 8*U) (hn : ul1 A ≤ B) :
    Input U B A :=
  ⟨hd,fun j => (coeff_le_ul1 A j).trans
    (hn.trans (by simpa using pow_le_pow_right₀ hB (by decide : 1 ≤ 2)))⟩

theorem input_deriv (h : Scale s U B) (hd : A.natDegree ≤ 8*U) (hn : ul1 A ≤ B) :
    Input U B (Polynomial.derivative A) := by
  refine ⟨(Polynomial.natDegree_derivative_le _).trans (by omega),?_⟩
  intro j
  rw [Polynomial.coeff_derivative]
  by_cases hj : j+1 ≤ 8*U
  · push_cast
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (j:ℝ)+1 by positivity),sq]
    have hj' : (j:ℝ)+1 ≤ 8*U := by exact_mod_cast hj
    exact mul_le_mul ((coeff_le_ul1 _ _).trans hn) (hj'.trans (by linarith [h.len]))
      (by positivity) (by linarith [h.two])
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul,Int.cast_zero,abs_zero]
    exact sq_nonneg _

theorem Input.hasse_size (h : Input U B A) (hs : Scale s U B) {j : ℕ} (hj : j < s) (m : ℕ) :
    |((Polynomial.hasseDeriv j A).coeff m : ℝ)| ≤ B^(s+2) := by
  rw [Polynomial.hasseDeriv_coeff]
  have hpos : 0 ≤ B := by linarith [hs.two]
  by_cases hm : m+j ≤ 8*U
  · rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_add]
    have hc : (((m+j).choose j):ℝ) ≤ ((m:ℝ)+j)^j := by exact_mod_cast Nat.choose_le_pow (m+j) j
    have hm' : (m:ℝ)+j ≤ 8*U := by exact_mod_cast hm
    refine mul_le_mul (hc.trans ?_) (h.size _) (abs_nonneg _) (by positivity)
    exact (pow_le_pow_left₀ (by positivity) (by linarith [hs.len] : (m:ℝ)+j ≤ B) j).trans
      (pow_le_pow_right₀ hs.one hj.le)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (lt_of_not_ge hm)),mul_zero,
      Int.cast_zero,abs_zero]
    positivity

theorem Input.hasse_eval (h : Input U B A) (hs : Scale s U B) {j : ℕ} (hj : j < s) :
    Budget U B (s+11) ((Polynomial.hasseDeriv j (A.map C)).eval (X 0)) := by
  have hd : ((Polynomial.hasseDeriv j A).map (C (σ:=Fin 2))).natDegree < 8*U+1 := by
    apply Polynomial.natDegree_map_le.trans_lt
    exact (Polynomial.natDegree_hasseDeriv_le _ _).trans_lt (by have := h.degree; omega)
  rw [Polynomial.hasseDeriv_map,Polynomial.eval_eq_sum_range' hd]
  apply budget_sum (n:=s+10) _ (by simpa using hs.len)
  intro i hi
  rw [Polynomial.coeff_map]
  refine ⟨?_,?_,?_⟩
  · apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_C,zero_add]
    apply (degreeOf_pow_le _ _ _).trans
    rw [degreeOf_X,ite_eq_left rfl,mul_one]
    exact (Nat.le_of_lt_succ hi).trans (Nat.mul_le_mul_right _ (by omega))
  · apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_C,zero_add]
    apply (degreeOf_pow_le _ _ _).trans
    rw [degreeOf_X_of_ne (by decide : (1:Fin 2) ≠ 0),mul_zero]
    omega
  · apply (norm_mul_le _ _).trans
    rw [norm_C,Int.norm_eq_abs]
    have h₁ : ‖((X 0:(MvPolynomial (Fin 2) ℤ))^i)‖ ≤ 1 :=
      (norm_pow_le _ _).trans (by rw [norm_X,one_pow])
    exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans
      ((h.hasse_size hs hj i).trans (pow_le_pow_right₀ hs.one (by omega)))

def jetCost (s n : ℕ) := s+11 + s*n + 1

def stepCost (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => stepCost s n + (1 + jetCost s (stepCost s n)) + 1

def freezeCost (s : ℕ) := jetCost s (stepCost s (s-1))

def cost (s : ℕ) := freezeCost s + (1 + (s * (0 + (1 + freezeCost s) + 1) + 1))

theorem jet_budget (h : Input U B A) (hs : Scale s U B) (hp : Budget U B n P) :
    Budget U B (jetCost s n) (jet s (A.map C) (X 0) P) := by
  apply budget_sum _ hs.cut
  intro j hj
  exact (h.hasse_eval hs hj).mul ((hp.pow j).raise hs.one (Nat.mul_le_mul_right _ hj.le))

theorem step_budget (h : Input U B A) (hs : Scale s U B) (k : ℕ) :
    Budget U B (stepCost s k) (step s (A.map C) (X 0) (X 1) k) := by
  induction k with
  | zero => exact budget_zero
  | succ k ih =>
    rw [stepCost,step]
    exact ih.sub ((budget_W hs.one).mul (jet_budget h hs ih)) hs.two

theorem frozen_budget (h : Input U B A) (hs : Scale s U B) (hq : Input U B Q₀) :
    Budget U B (freezeCost s) (frozen s (A.map C) (Q₀.map C) (X 0) (X 1)) :=
  jet_budget hq hs (step_budget h hs (s-1))

theorem form_budget (hs : Scale s U B) (ha : A.natDegree ≤ 8*U) (hq : Q₀.natDegree ≤ 8*U)
    (ha' : ul1 A ≤ B) (hq' : ul1 Q₀ ≤ B) :
    Budget U B (cost s) (form s A Q₀) := by
  have h := input hs.one ha ha'
  have hq₁ := frozen_budget h hs (input hs.one hq hq')
  have hd := frozen_budget h hs (input_deriv hs ha ha')
  rw [form,result,Polynomial.derivative_map]
  apply hq₁.mul
  apply (budget_W hs.one).mul
  apply budget_sum _ hs.cut
  intro j hj
  exact ((budget_one.sub ((budget_W hs.one).mul hd) hs.two).pow j).raise hs.one
    (Nat.mul_le_mul_right _ hj.le)

end Newton

namespace Chart

theorem flat_growth (D : Chart) {s U : ℕ} {B : ℝ} (hs : Newton.Scale s U B)
    (ha : D.A.natDegree ≤ 8*U) (hq : D.Q.natDegree ≤ 8*U)
    (ha' : ul1 D.A ≤ B) (hq' : ul1 D.Q ≤ B) :
    degreeOf 0 (D.flat s) ≤ Newton.cost s * U ∧
    degreeOf 1 (D.flat s) ≤ Newton.cost s ∧ ‖D.flat s‖ ≤ B^(Newton.cost s) := by
  have h := Newton.form_budget hs ha hq ha' hq'
  exact ⟨h.first,h.second,h.size⟩

theorem flat_log (D : Chart) {s U : ℕ} {B : ℝ} (hs : Newton.Scale s U B)
    (ha : D.A.natDegree ≤ 8*U) (hq : D.Q.natDegree ≤ 8*U)
    (ha' : ul1 D.A ≤ B) (hq' : ul1 D.Q ≤ B) :
    Real.log (2 + ‖D.flat s‖) ≤ (Newton.cost s + (2:ℝ))*Real.log B := by
  have h := (D.flat_growth hs ha hq ha' hq').2.2
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_add,← Real.log_pow,pow_add]
  apply Real.log_le_log (by positivity)
  change (2:ℝ) + ‖D.flat s‖ ≤ B^(Newton.cost s) * B^2
  have h2 : (2:ℝ)^2 ≤ B^2 := pow_le_pow_left₀ (by norm_num) hs.two 2
  have h3 : 1 ≤ B^(Newton.cost s) := one_le_pow₀ hs.one
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ B^(Newton.cost s) by linarith)]

end Chart

end Singmaster.Roots
end

end Src176

section Src177

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open NumberField
open Probes (Vars Labels)

structure Channel where
  d0 : ℤ
  R : Fin 2 → MvPolynomial (Fin 2) ℤ

def Channel.ModEq (C D : Channel) (M : ℕ) : Prop :=
  red M C.d0 = red M D.d0 ∧
    ∀ i, MvPolynomial.map (red M) (C.R i) = MvPolynomial.map (red M) (D.R i)

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k)

def c : ℤ := ((D.U 0-1).factorial : ℤ) * (D.U 1-1).factorial

theorem c_pos : 0 < D.c := by
  unfold c
  exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

theorem c_dvd (i : Fin 2) : ((D.U i-1).factorial:ℤ) ∣ D.c := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

def offset (A : Vars k → ℤ) (t : ℕ) (d : Fin k → ℕ) : ℤ :=
  D.c * (A Probes.theta * t + ∑ b, A (Probes.digit b) * d b)

def amount {R : Type*} [CommRing R] (A : Vars k → ℤ) (p : Vars k → R) (i : Fin 2) : R :=
  (D.c:R) * ((A (Probes.x i):R) * p (Probes.x i) + (A (Probes.y i):R) * p (Probes.y i))

theorem total {R : Type*} [CommRing R] (A : Vars k → ℤ)
    (X Y : Fin 2 → R) (t : ℕ) (d : Fin k → ℕ) :
    (D.offset A t d : R) +
      ∑ i, D.amount A (Probes.point X Y t (fun b => (d b:R))) i =
      (D.c:R) * ∑ z, (A z:R) * Probes.point X Y t (fun b => (d b:R)) z := by
  rw [Fintype.sum_sum_type (α₁:=Probes.Pair),Fintype.sum_sum_type,Fintype.sum_option]
  simp only [amount,offset,Int.cast_mul,Int.cast_add,Int.cast_sum,Int.cast_natCast,
    ← Finset.mul_sum,Finset.sum_add_distrib, Probes.x,Probes.y,Probes.theta,Probes.digit,
    Probes.point]
  ring

def trueH (A : Vars k → ℤ) (i : Fin 2) : ℤ[X] :=
  interpolate (D.a i) (D.U i) D.c
    (val (D.a i) (A (Probes.x i)) (A (Probes.y i))
      (fun t => (trueY (D.a i) (D.l i) (D.U i) t:ℤ)))

def auxH (j : ι) (A : Vars k → ℤ) (i : Fin 2) : ℤ[X] :=
  raw D.c (A (Probes.x i)) (A (Probes.y i)) (D.P j i)

def baseChart (A : Vars k → ℤ) (i : Fin 2) : Chart :=
  (D.S i).base (D.trueH A i)
def auxChart (j : ι) (A : Vars k → ℤ) (i : Fin 2) : Chart :=
  (D.S i).aux (D.coprime j) (D.trueH A i) (D.auxH j A i)

def baseChannel (A : Vars k → ℤ) (s : ℕ) : Channel :=
  ⟨D.offset A D.θ D.d,fun i => (D.baseChart A i).flat s⟩
def auxChannel (j : ι) (A : Vars k → ℤ) (s : ℕ) : Channel :=
  ⟨D.offset A (D.radix j) (D.digit j),fun i => (D.auxChart j A i).flat s⟩

def trueDen (u : Labels D.U) (i : Fin 2) : ℤ :=
  ((D.S i).base 0).D₁.eval (node (D.a i) (u i).val)

variable (j : ι) (A : Vars k → ℤ) (i : Fin 2) (s : ℕ)

theorem H_congr {t : ℕ} (ht : t < D.U i) :
    ((D.auxH j A i).map (red (D.M j))).eval (red (D.M j) (node (D.a i) t)) =
    ((D.trueH A i).map (red (D.M j))).eval (red (D.M j) (node (D.a i) t)) := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  have hN : red (D.M j) (D.N:ℤ) = (D.G j : ZMod (D.M j)) := by
    rw [map_natCast]; exact D.G_congr j
  exact (D.S i).raw_match (D.coprime j) (D.hU i) (D.hm i) hN (D.c_dvd i)
    _ _ _ (fun n hn => D.true_eq i ⟨n,hn⟩) ht

theorem channel_congr : (D.auxChannel j A s).ModEq (D.baseChannel A s) (D.M j) := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  constructor
  · simp only [baseChannel,auxChannel,offset,radix,digit,map_mul,map_add,outerBase_map_sum,
      map_natCast,ZMod.natCast_mod]
  · intro i
    exact (D.S i).flat_congr (D.coprime j) (D.good j i) (fun _ => D.H_congr j A i) s

variable {K : Type*} [Field K] [NumberField K]

def den (w : D.Label K) (i : Fin 2) : 𝓞 K :=
  (((D.S i).aux (D.coprime w.1) 0 0).D₁.map (Int.castRingHom (𝓞 K))).eval (D.xi w i)

theorem trueDen_ne (u : Labels D.U) (i : Fin 2) : D.trueDen u i ≠ 0 := by
  simp only [trueDen,Star.base,Chart.D₁,Chart.A,derivative_mul,eval_add,eval_mul,
    (D.S i).eval_F (u i).isLt,mul_zero,zero_add]
  exact mul_ne_zero ((D.S i).good _ (u i).isLt) ((D.S i).simple (u i).isLt)

theorem den_ne (w : D.Label K) (i : Fin 2) : D.den w i ≠ 0 := D.denom_ne w i 0 0

theorem base_total {R : Type*} [CommRing R] (u : Labels D.U) :
    ((D.baseChannel A s).d0 : R) +
      ∑ i, D.amount A (Probes.truePoint R D.a D.l D.U D.θ D.d u) i =
      (D.c:R) * ∑ z, (A z:R) * Probes.truePoint R D.a D.l D.U D.θ D.d u z :=
  D.total A _ _ D.θ D.d

theorem aux_total (w : D.Label K) :
    ((D.auxChannel w.1 A s).d0 : 𝓞 K) + ∑ i, D.amount A (D.point w) i =
      (D.c:𝓞 K) * ∑ z, (A z:𝓞 K) * D.point w z :=
  D.total A _ _ (D.radix w.1) (D.digit w.1)

variable {W : Type*} [CommRing W] {s : ℕ}

omit [NumberField K] in
theorem base_flat (hs : 0 < s) (u : Labels D.U) (f : 𝓞 K →+* W) (w : W)
    (hw : f (D.trueDen u i) * w = 1) :
    Graph.trunc s (MvPolynomial.translate
      ![f (Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d u (Probes.x i)),w]
      (MvPolynomial.map (f.comp (Int.castRingHom (𝓞 K))) ((D.baseChannel A s).R i))) =
      MvPolynomial.C (f (D.amount A (Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d u) i)) := by
  have h := (D.S i).flat_base hs (u i).isLt (f.comp (Int.castRingHom (𝓞 K))) (D.trueH A i) (w:=w) hw
  rw [trueH,eval_interpolate _ (u i).isLt (D.c_dvd i)] at h
  simp only [val,RingHom.comp_apply,Int.coe_castRingHom,Int.cast_mul,Int.cast_add,Int.cast_natCast,
    node] at h
  simpa only [baseChannel,baseChart,trueH,Probes.truePoint,amount,Probes.point_x,Probes.point_y] using h

theorem aux_flat (hs : 0 < s) (w : D.Label K) (f : 𝓞 K →+* W) (t : W)
    (ht : f (D.den w i) * t = 1) :
    Graph.trunc s (MvPolynomial.translate
      ![f (D.point w (Probes.x i)),t]
      (MvPolynomial.map (f.comp (Int.castRingHom (𝓞 K))) ((D.auxChannel w.1 A s).R i))) =
      MvPolynomial.C (f (D.amount A (D.point w) i)) := by
  have hzero := congrArg f (D.eval_zero w i)
  rw [← eval_map_apply,Polynomial.map_map,map_zero] at hzero
  have hden : (((D.auxChart w.1 A i).D₁.map (f.comp (Int.castRingHom (𝓞 K)))).eval (f (D.xi w i))) * t = 1 := by
    rw [auxChart,Star.aux_d_independent,←Polynomial.map_map,eval_map_apply]
    exact ht
  have h := (D.S i).flat_aux (D.coprime w.1) hs (f.comp (Int.castRingHom (𝓞 K))) (D.trueH A i)
    (D.auxH w.1 A i) hzero hden
  have hy : ((D.auxH w.1 A i).map (f.comp (Int.castRingHom (𝓞 K)))).eval (f (D.xi w i)) =
      f (D.amount A (D.point w) i) := by
    rw [←Polynomial.map_map,eval_map_apply]
    simp only [auxH,raw,Polynomial.map_mul,Polynomial.map_add,map_X,map_C,eval_mul,eval_add,
      eval_C,eval_X,Int.coe_castRingHom,amount,point,Probes.point_x,Probes.point_y,yi]
  rw [hy] at h
  exact h

end Plan

end Singmaster.Roots
end

end Src177

section Src178

noncomputable section
namespace Singmaster.Graph
open scoped Classical
open MvPolynomial
namespace Array
open Singmaster.Transport (lattice UniformMonomials reduce)
open Singmaster.Roots (Channel red)

variable {m : Fin 4 → ℕ} {M s c₀ B N : ℕ} {R : Type*} [CommRing R]

def poly (c₀ : ℕ) (E : Channel) (a : Box m M) : MvPolynomial (Fin 4) ℤ :=
  form c₀ E.d0 E.R a

def mask (s c₀ : ℕ) [NeZero s] (E : Channel) (a : Box m M) (j : Node m) : G (Fin 4) s ℤ :=
  graph s (poly c₀ E a) (node j)

theorem mask_mem [NeZero s] (h : UniformMonomials (Fin 4) s c₀ B N)
    (E : Channel) (a : Box m M) (j : Node m) : mask s c₀ E a j ∈ lattice (Fin 4) s := by
  rw [mask,poly,form,MvPolynomial.C_mul']
  exact h.graph_mem _ _

theorem poly_congr {E F : Channel} {L : ℕ} (h : E.ModEq F L) (a : Box m M) :
    MvPolynomial.map (red L) (poly c₀ E a) = MvPolynomial.map (red L) (poly c₀ F a) := by
  simp only [poly,map_form,h.1,h.2]

theorem mask_congr [NeZero s] {E F : Channel} {L : ℕ} (h : E.ModEq F L) (a : Box m M)
    (j : Node m) : reduce L (mask s c₀ E a j) = reduce L (mask s c₀ F a j) := by
  change map (red L) (graph s (poly c₀ E a) (node j)) =
    map (red L) (graph s (poly c₀ F a) (node j))
  rw [map_graph,map_graph,poly_congr h]

def join (x t : Fin 2 → R) (r : Fin 4) : R :=
  ![x (axisInv r).1, t (axisInv r).1] (axisInv r).2

omit [CommRing R] in
theorem join_comp (x t : Fin 2 → R) (i : Fin 2) :
    join x t ∘ axis i = ![x i,t i] := by
  funext r
  simp [join]

def MappedSeam (s c₀ : ℕ) [NeZero s] (m : Fin 4 → ℕ) (M : ℕ) (E : Channel)
    (z : Fin 4 → R) (c : R) : Prop :=
  ∀ (a : Box m M) (j : Node m), a ∉ bad j M →
    graph s (MvPolynomial.map (Int.castRingHom R) (poly c₀ E a)) (node j + z) =
      graph s (MvPolynomial.map (Int.castRingHom R) (poly c₀ E (shift j M a))) (node j + z) *
        tau (c₀*c)

theorem mapped_seam [NeZero s] (E : Channel) (x t y : Fin 2 → R) (f : ℤ →+* R)
    (hy : ∀ i, trunc s (translate ![x i,t i] (MvPolynomial.map f (E.R i))) = C (y i))
    {c : R} (hc : (E.d0:R) + ∑ i, y i = c) :
    MappedSeam s c₀ m M E (join x t) c := by
  have hf : f = Int.castRingHom R := Subsingleton.elim _ _
  subst f
  intro a j ha
  simp only [poly,map_form,Int.coe_castRingHom,Int.cast_natCast,← hc]
  apply seam _ _ _ _ y _ ha
  intro i
  rw [join_comp]
  exact hy i

open NumberField
variable {ι K : Type*} {k : ℕ} [Field K] [NumberField K]
    (D : Roots.Plan ι k) (A : Probes.Vars k → ℤ) (f : 𝓞 K →+* R)
    (t : Fin 2 → R) [NeZero s]

omit [NumberField K] in
theorem base_seam (u : Probes.Labels D.U) (ht : ∀ i, f (D.trueDen u i) * t i = 1) :
    MappedSeam s c₀ m M (D.baseChannel A s)
      (join (fun i => f ((Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d) u (Probes.x i))) t)
      ((D.c:R) * ∑ b, (A b:R) * f ((Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d) u b)) := by
  apply mapped_seam _ _ _ (fun i => f (D.amount A ((Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d) u) i)) (f.comp (Int.castRingHom (𝓞 K)))
    (fun i => D.base_flat A i (NeZero.pos s) u f (t i) (ht i))
  simpa only [map_add,map_mul,map_sum,map_intCast] using
    congrArg f (D.base_total (R:=𝓞 K) A s u)

theorem aux_seam (w : D.Label K) (ht : ∀ i, f (D.den w i) * t i = 1) :
    MappedSeam s c₀ m M (D.auxChannel w.1 A s)
      (join (fun i => f (D.point w (Probes.x i))) t)
      ((D.c:R) * ∑ b, (A b:R) * f (D.point w b)) := by
  apply mapped_seam _ _ _ (fun i => f (D.amount A (D.point w) i)) (f.comp (Int.castRingHom (𝓞 K)))
    (fun i => D.aux_flat A i (NeZero.pos s) w f (t i) (ht i))
  simpa only [map_add,map_mul,map_sum,map_intCast] using congrArg f (D.aux_total A s w)

theorem mask_simulate (l : ι) (a : Box m M) (j : Node m) :
    reduce (D.M l) (mask s c₀ (D.auxChannel l A s) a j) =
    reduce (D.M l) (mask s c₀ (D.baseChannel A s) a j) :=
  mask_congr (D.channel_congr l A s) _ _

end Array
end Singmaster.Graph
end

end Src178
