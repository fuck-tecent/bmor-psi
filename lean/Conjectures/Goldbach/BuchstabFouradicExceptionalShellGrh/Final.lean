import Conjectures.Goldbach.BuchstabFouradicExceptionalShellGrh.Reflection

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real MeasureTheory Filter
open scoped Topology Interval

def edgeWeight (R t : ℝ) := |t|^(-(1/4):ℝ)*exp (-|t|/(2*R))

set_option maxHeartbeats 4000000 in
lemma weight_integral {R : ℝ} (hr : 0 < R) :
    (∫ t : ℝ, edgeWeight R t) = 2*((2*R)^(3/4:ℝ)*Gamma (3/4)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 3/4)
    (by positivity : 0 < 1/(2*R))
  rw [show (3:ℝ)/4-1 = -(1/4) by norm_num,one_div_one_div] at h
  change (∫ t : ℝ, (fun u : ℝ => u^(-(1/4):ℝ)*exp (-u/(2*R))) |t|) = _
  rw [integral_comp_abs (f:=fun u : ℝ => u^(-(1/4):ℝ)*exp (-u/(2*R)))]
  rw [← h]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp
  ring_nf

lemma weight_int {R : ℝ} (hr : 0 < R) : Integrable (edgeWeight R) := by
  by_contra hn
  have h := weight_integral hr
  rw [integral_undef hn] at h
  have := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 3/4)
  exact (by positivity : 0 < 2*((2*R)^(3/4:ℝ)*Gamma (3/4))).ne h

theorem edge_integral {R M u v : ℝ} (hr : 0 < R) (hm : 0 ≤ M)
    (huv : u ≤ v) (f : ℝ → ℂ)
    (h : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ M * edgeWeight R t) :
    ‖∫ t : ℝ in u..v, f t‖ ≤ M * (2*((2*R)^(3/4:ℝ)*Gamma (3/4))) := by
  have hi := (weight_int hr).const_mul M
  have he := intervalIntegral.norm_integral_le_of_norm_le huv
    (f:=f) (g:=fun t => M*edgeWeight R t) (by
      filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht _
      exact h t ht) hi.intervalIntegrable
  apply he.trans
  rw [intervalIntegral.integral_of_le huv]
  apply (setIntegral_le_integral hi (Eventually.of_forall (fun t => by
    unfold edgeWeight
    positivity))).trans_eq
  rw [integral_const_mul,weight_integral hr]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

def baseTerm (Z b : ℝ) := ‖lap Z b‖ ^ (-(1/4):ℝ)

theorem damped_point {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) {Z : ℝ} (hz : 0 < Z) (b t : ℝ) (ht : t ≠ 0) :
    ‖twistIntegrand χ (lap Z b) (vertical (1/4) t)‖ ≤
      (51*16*baseTerm Z b*(logHeight d (radiusF Z b)+2)) * edgeWeight (radiusF Z b) t := by
  let s := vertical (1/4) t
  let z := lap Z b
  let R := radiusF Z b
  have h₁ : s.re = 1/4 := by simp [s,vertical]
  have h₂ : s.im = t := by simp [s,vertical]
  have h₃ : z.re/‖z‖ = R⁻¹ := by
    rw [show z.re = Z⁻¹ by simp [z,lap],show R = Z*‖z‖ by rfl,mul_inv,div_eq_mul_inv]
  have hl := left_line_bound χ hp h₁
  have hg := gammaKernel_damping (s:=s) (z:=z) (lap_re hz b) (by positivity : 0 ≤
    16*|s.im| ^ (-(1/4):ℝ)) (gamma_quarter_sharp h₁ (by rwa [h₂]))
  rw [h₁,h₂,h₃,show -R⁻¹*|t| = -|t|/R by ring] at hg
  rw [h₂] at hl
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hm := laplace_log_damp (by linarith : 1 ≤ 4096*(d:ℝ)) (radius_one hz b) (abs_nonneg t)
  change ‖-logDeriv χ.LFunction s * gammaKernel z s‖ ≤ _
  rw [norm_mul,norm_neg]
  apply (mul_le_mul hl hg (norm_nonneg _) (by linarith [height_ge d t])).trans
  unfold edgeWeight baseTerm logHeight
  unfold R z
  rw [abs_of_pos (radius_pos hz b)]
  convert mul_le_mul_of_nonneg_left hm (by positivity :
    0 ≤ 51*16*|t| ^ (-(1/4):ℝ)*‖lap Z b‖^(-(1/4):ℝ)) using 1 <;> ring

theorem log_allowance {Z b : ℝ} (hz : Large Z) {d : ℕ}
    (hd : (d:ℝ) ≤ cap Z) (hd' : 0 < (d:ℝ)) (hb : height Z d b ≤ √Z/(23/10)) :
    logHeight d (radiusF Z b)+2 ≤ 5/6*log Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have hc := radius_cost hp hd hb
  unfold center at hc
  have hr := radius_one hp b
  have he : 4096*(d:ℝ)*(2+|radiusF Z b|) ≤ (2:ℝ)^16*√Z := by
    rw [abs_of_pos (by linarith : 0 < radiusF Z b)]
    linarith only [hc,mul_le_mul_of_nonneg_right pi_lt_four.le (sqrt_nonneg Z),sqrt_nonneg Z]
  have ht := log_le_log (by positivity) he
  rw [log_mul (by norm_num : (2:ℝ)^16 ≠ 0) (by positivity),log_pow,log_sqrt hp.le] at ht
  push_cast at ht
  unfold logHeight
  linarith only [ht,Real.log_two_lt_d9,base_log hz]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

theorem scale_edge {Z : ℝ} (hz : Large Z) (b : ℝ) :
    baseTerm Z b * (2*radiusF Z b)^(3/4:ℝ) ≤ (7/4)* (√Z/38000) * (5/4*zoom Z b) := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have hr := radius_pos hp b
  have hn := (lap_re hp b).trans_le (Complex.re_le_norm _)
  have he : baseTerm Z b * (2*radiusF Z b)^(3/4:ℝ) =
      (2:ℝ)^(3/4:ℝ)* S Z * √(radiusF Z b) := by
    rw [baseTerm,Real.mul_rpow (by norm_num) hr.le, radiusF, Real.mul_rpow hp.le (norm_nonneg _),
      Real.sqrt_mul hp.le, S]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hp.le]
    have h₁ : Z^(3/4:ℝ) = Z^((1/2:ℝ)*(1/2))*Z^(1/2:ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    have h₂ : ‖lap Z b‖^(1/2:ℝ) = ‖lap Z b‖^(-(1/4):ℝ)*‖lap Z b‖^(3/4:ℝ) := by
      rw [← Real.rpow_add hn]; norm_num
    rw [h₁,h₂]
    ring
  have h₂ : (2:ℝ)^(3/4:ℝ) ≤ 7/4 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (3/4:ℝ)*(↑(4:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hs : S Z ≤ √Z/38000 := by
    rw [le_div_iff₀ (by norm_num), ← S_square]
    nlinarith [S_lower hz]
  rw [he]
  have hsp : 0 ≤ S Z := by unfold S; positivity
  exact mul_le_mul (mul_le_mul h₂ hs hsp (by norm_num)) (radius_zoom hp b)
    (sqrt_nonneg _) (by positivity)
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real MeasureTheory

theorem verified_edges {Z : ℝ} (hz : Large Z) : EdgeTest Z := by
  intro d inst hd χ hχ b hb u v hu hv
  have hp := zero_lt_one.trans_le (large_one hz)
  have hr := radius_pos hp b
  have hl := Real.log_nonneg (large_one hz)
  have hm : 0 ≤ zoom Z b := zero_le_one.trans (zoom_one Z b)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hlog := log_allowance hz hd hd' hb
  have hgp := Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/4)
  have hg : Gamma (3/4) ≤ 4/3 :=
    (gamma_unit (by norm_num : (0:ℝ)<3/4) (by norm_num)).trans (by norm_num)
  let M := 51*16*baseTerm Z b*(logHeight d (radiusF Z b)+2)
  have h' : 0 ≤ logHeight d (radiusF Z b)+2 := by linarith [height_ge d (radiusF Z b)]
  have hn : 0 ≤ M := by unfold M baseTerm; positivity
  have h := edge_integral hr hn (hu.le.trans hv.le) _ (damped_point χ hχ hp b)
  rw [edge,div_le_iff₀ (by positivity)]
  apply h.trans
  calc
    _ = 51*16*2 * ((baseTerm Z b * (2*radiusF Z b)^(3/4:ℝ)) *
        (logHeight d (radiusF Z b)+2) * Gamma (3/4)) := by unfold M; ring
    _ ≤ 51*16*2 * ((7/4* (√Z/38000) * (5/4*zoom Z b)) *
        (5/6*log Z) * (4/3)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (scale_edge hz b)
        hlog h' (by positivity)) hg hgp.le (by positivity)) (by norm_num)
    _ ≤ 193/10000*unitM Z b*(2*3) := by
      have hm' := unitM_pos hz b
      unfold unitM at *
      linarith only [hm']
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pi_gt_three.le
      (by norm_num)) (mul_nonneg (by norm_num) (unitM_pos hz b).le)

theorem fouradic_complete {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y) :
    E Y - E (Y/4) ≤ 145/100*√Y*log Y^3 :=
  shell_of_edges hy (verified_edges (scale_large hy))
end
end PrimePairSieve.Shell
