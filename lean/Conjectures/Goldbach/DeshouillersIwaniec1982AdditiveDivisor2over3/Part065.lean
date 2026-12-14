import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part064
import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 Filter
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 550000 in
def stepArgument (c Δ x : ℝ) := Δ⁻¹*x+(-c/Δ-1/2)
set_option maxHeartbeats 550000 in
def downStep (c Δ x : ℝ) := w0 (stepArgument c Δ x)
set_option maxHeartbeats 550000 in
def sharpWindow (M Δ x : ℝ) : ℂ := ↑(downStep (2*M) Δ x-downStep M Δ x)

set_option maxHeartbeats 550000 in
theorem downStep_one {c Δ x : ℝ} (hΔ : 0<Δ) (hx : x≤c) : downStep c Δ x=1 := by
  apply w0_eq_one_of_le;unfold stepArgument
  have h := div_le_div_of_nonneg_right hx hΔ.le;simp only [div_eq_mul_inv,neg_mul] at h ⊢;linarith only [h,mul_comm Δ⁻¹ x]
set_option maxHeartbeats 550000 in
theorem downStep_zero {c Δ x : ℝ} (hΔ : 0<Δ) (hx : c+Δ ≤ x) : downStep c Δ x=0 := by
  apply w0_eq_zero_of_ge;unfold stepArgument
  have h : c/Δ+1 ≤ x/Δ := by rw [←div_self hΔ.ne',←add_div];exact div_le_div_of_nonneg_right hx hΔ.le
  simp only [div_eq_mul_inv,neg_mul] at h ⊢;linarith only [h,mul_comm Δ⁻¹ x]
set_option maxHeartbeats 550000 in
theorem downStep_smooth (c Δ : ℝ) : ContDiff ℝ ∞ (downStep c Δ) :=
  w0_contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

set_option maxHeartbeats 550000 in
theorem sharpWindow_data {M Δ : ℝ} (hm : 0<M) (hd : 0<Δ) (hΔ : Δ≤M) :
    ContDiff ℝ ∞ (sharpWindow M Δ) ∧ (∀ x,‖sharpWindow M Δ x‖ ≤ 1) ∧
    (∀ x∉Icc (M/2) (4*M),sharpWindow M Δ x=0) ∧
    sharpWindow M Δ =ᶠ[𝓝 (M/2)] 0 ∧ sharpWindow M Δ =ᶠ[𝓝 (4*M)] 0 := by
  have z1 (x : ℝ) (hx : x≤M) : sharpWindow M Δ x=0 := by
    simp [sharpWindow,downStep_one hd hx,downStep_one hd (by linarith : x≤2*M)]
  have z2 (x : ℝ) (hx : 2*M+Δ≤x) : sharpWindow M Δ x=0 := by
    simp [sharpWindow,downStep_zero hd hx,downStep_zero hd (by linarith : M+Δ≤x)]
  refine ⟨Complex.ofRealCLM.contDiff.comp ((downStep_smooth (2*M) Δ).sub (downStep_smooth M Δ)),?_,?_,?_,?_⟩
  · intro x;rw [sharpWindow,Complex.norm_real,Real.norm_eq_abs,abs_le];unfold downStep
    constructor <;> linarith [w0_nonneg (stepArgument (2*M) Δ x),w0_nonneg (stepArgument M Δ x),w0_le_one (stepArgument (2*M) Δ x),w0_le_one (stepArgument M Δ x)]
  · intro x hx;by_cases h : x ≤ M
    · exact z1 x h
    · exact z2 x (by by_contra h';exact hx ⟨by linarith,by linarith⟩)
  · filter_upwards [gt_mem_nhds (by linarith : M/2<M)] with y hy;exact z1 _ hy.le
  · filter_upwards [lt_mem_nhds (by linarith : 2*M+Δ<4*M)] with y hy;exact z2 _ hy.le

set_option maxHeartbeats 550000 in
private theorem complex_real_jets {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (i : ℕ) :
    iteratedDeriv i (fun x => (F x:ℂ)) = fun x => ((iteratedDeriv i F x:ℝ):ℂ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,ih];funext t
    simpa only [iteratedDeriv_succ] using
      ((hF.differentiable_iteratedDeriv i (by exact_mod_cast ENat.natCast_lt_top i) t).hasDerivAt.ofReal_comp).deriv

set_option maxHeartbeats 550000 in
theorem step_jets {Δ : ℝ} (hΔ : 0<Δ) (c x : ℝ) (i : ℕ) :
    Δ^i*|iteratedDeriv i (downStep c Δ) x| = |iteratedDeriv i w0 (stepArgument c Δ x)| := by
  let a := -c/Δ-1/2
  let F := fun x : ℝ => w0 (x+a)
  have hF : ContDiff ℝ ∞ F := w0_contDiff.comp (contDiff_id.add contDiff_const)
  have eq : downStep c Δ = fun x : ℝ => F (Δ⁻¹*x) := rfl
  rw [eq,iteratedDeriv_comp_const_smul (hF.of_le (by simp))]
  change Δ^i*|((Δ⁻¹)^i)*iteratedDeriv i F (Δ⁻¹*x)| = _
  rw [abs_mul,abs_pow,abs_of_pos (inv_pos.mpr hΔ)]
  have tr := congrFun (iteratedDeriv_comp_add_const i w0 a) (Δ⁻¹*x)
  change Δ^i*((Δ⁻¹)^i*|iteratedDeriv i F (Δ⁻¹*x)|) = _
  rw [show iteratedDeriv i F (Δ⁻¹*x)=iteratedDeriv i w0 (stepArgument c Δ x) from tr,←mul_assoc,←mul_pow,mul_inv_cancel₀ hΔ.ne',one_pow,one_mul]

set_option maxHeartbeats 550000 in
theorem sharpWindow_jets (N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {M Δ : ℝ},0<Δ → ∀ i≤N,∀ x : ℝ,
    Δ^i*‖iteratedDeriv i (sharpWindow M Δ) x‖ ≤ B := by
  choose C hp hb using w0_iteratedDeriv_bound
  refine ⟨2*∑ i∈Finset.range (N+1),C i,mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => (hp i).le)),?_⟩
  intro M Δ hd i hi x
  let F := downStep (2*M) Δ
  let G := downStep M Δ
  have eq := congrFun (complex_real_jets ((downStep_smooth (2*M) Δ).sub (downStep_smooth M Δ)) i) x
  change iteratedDeriv i (sharpWindow M Δ) x=((iteratedDeriv i (fun x => F x-G x) x:ℝ):ℂ) at eq
  have dif : iteratedDeriv i (fun x => F x-G x) x = iteratedDeriv i F x-iteratedDeriv i G x :=
    iteratedDeriv_sub ((downStep_smooth (2*M) Δ).of_le (by simp)).contDiffAt ((downStep_smooth M Δ).of_le (by simp)).contDiffAt
  rw [eq,Complex.norm_real,Real.norm_eq_abs,dif]
  have le := mul_le_mul_of_nonneg_left (abs_sub (iteratedDeriv i F x) (iteratedDeriv i G x)) (pow_nonneg hd.le i)
  rw [mul_add,step_jets hd (2*M) x i,step_jets hd M x i] at le
  have dom : C i ≤ ∑ k∈Finset.range (N+1),C k := Finset.single_le_sum (fun k _ => (hp k).le) (Finset.mem_range.mpr (by omega))
  linarith only [le,hb i (stepArgument (2*M) Δ x),hb i (stepArgument M Δ x),dom]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real Set Complex MeasureTheory Filter HeathBrown1979
open scoped ContDiff Topology
noncomputable section

theorem sharpWindow_flat {M Δ : ℝ} (hm : 0<M) (hd : 0<Δ) :
    (∀ x,x≤M → sharpWindow M Δ x=0) ∧
    (∀ x,M+Δ≤x → x≤2*M → sharpWindow M Δ x=1) ∧
    (∀ x,2*M+Δ≤x → sharpWindow M Δ x=0) := by
  refine ⟨fun x hx => ?_,fun x hx hy => ?_,fun x hx => ?_⟩
  · simp [sharpWindow,downStep_one hd hx,downStep_one hd (by linarith : x≤2*M)]
  · simp [sharpWindow,downStep_one hd hy,downStep_zero hd hx]
  · simp [sharpWindow,downStep_zero hd hx,downStep_zero hd (by linarith : M+Δ≤x)]

private theorem flat_integral {a b : ℝ} (hab : a≤b) {F : ℝ → ℂ} (v : ℂ) (h : ∀ x∈Ioo a b,F x=v) :
    (∫ x in a..b,‖deriv F x‖) = 0 := by
  calc _ = ∫ _ in a..b,(0:ℝ) := by
         apply intervalIntegral.integral_congr_uIoo;intro x hx
         have hxi : x∈Ioo a b := by rwa [uIoo_of_le hab] at hx
         have loc : F =ᶠ[𝓝 x] (fun _ => v) := by
           filter_upwards [isOpen_Ioo.mem_nhds hxi] with y hy;exact h y hy
         change ‖deriv F x‖ = 0
         rw [loc.deriv_eq,deriv_const,norm_zero]
       _ = _ := by simp

theorem sharpWindow_variation : ∃ C : ℝ, 0 ≤ C ∧ ∀ {M Δ : ℝ},0<M → 0<Δ → Δ≤M →
    cutoffVariation (sharpWindow M Δ) M ≤ C := by
  obtain ⟨B,hB,jets⟩ := sharpWindow_jets 1
  refine ⟨2*B+7,by positivity,?_⟩
  intro M Δ hm hd hd'
  let W := sharpWindow M Δ
  have hw := (sharpWindow_data hm hd hd').1
  have wd := (hw.continuous_deriv (by simp)).norm
  obtain ⟨z1,o,z2⟩ := sharpWindow_flat hm hd
  let V (a b : ℝ) := ∫ x in a..b,‖deriv W x‖
  have hsum (a b c : ℝ) : V a b+V b c=V a c := intervalIntegral.integral_add_adjacent_intervals (wd.intervalIntegrable ..) (wd.intervalIntegrable ..)
  have small (a : ℝ) : V a (a+Δ) ≤ B := by
    calc _ ≤ (∫ _ in a..(a+Δ), B/Δ) := by
              apply intervalIntegral.integral_mono_on (by linarith) (wd.intervalIntegrable ..) intervalIntegrable_const
              intro x _;apply (le_div_iff₀ hd).mpr;simpa only [pow_one,iteratedDeriv_one,mul_comm] using jets (M:=M) hd 1 le_rfl x
         _ = B := by simp [smul_eq_mul];field_simp
  have s1 : V (M/2) M=0 := flat_integral (by linarith) 0 (fun x hx => z1 x hx.2.le)
  have s2 : V (M+Δ) (2*M)=0 := flat_integral (by linarith) 1 (fun x hx => o x hx.1.le hx.2.le)
  have s3 : V (2*M+Δ) (4*M)=0 := flat_integral (by linarith) 0 (fun x hx => z2 x hx.1.le)
  have vb : V (M/2) (4*M) ≤ 2*B := by
    linarith only [s1,s2,s3,small M,small (2*M),hsum (M/2) M (M+Δ),hsum (M/2) (M+Δ) (2*M),hsum (M/2) (2*M) (2*M+Δ),hsum (M/2) (2*M+Δ) (4*M)]
  have ab : M/2 ≤ 4*M := by linarith
  have wi : IntervalIntegrable (fun x => ‖W x‖/x) volume (M/2) (4*M) :=
    (hw.continuous.norm.continuousOn.div continuousOn_id (fun x hx => ne_of_gt (by linarith [hx.1] : 0<x))).intervalIntegrable_of_Icc ab
  have wb : (∫ x in (M/2)..(4*M),‖W x‖/x) ≤ 7 := by
    calc _ ≤ ∫ _ in (M/2)..(4*M), 2/M := by
             apply intervalIntegral.integral_mono_on ab wi intervalIntegrable_const
             intro x hx
             apply (div_le_div_iff₀ (by linarith [hx.1] : 0<x) hm).mpr
             nlinarith only [mul_le_mul_of_nonneg_right ((sharpWindow_data hm hd hd').2.1 x) hm.le,hx.1]
         _ = 7 := by simp [smul_eq_mul];field_simp;ring
  unfold cutoffVariation;rw [intervalIntegral.integral_add (wd.intervalIntegrable ..) wi]
  exact add_le_add vb wb
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch
open Finset

def divisorProduct (f n : ℕ) : ℝ :=
  ((Nat.divisors n).card : ℝ) * ((Nat.divisors (n+f)).card : ℝ)

theorem short_weighted_tail (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ M H f : ℕ, 1 ≤ M → H ≤ M → f ≤ M →
      ∀ w : ℕ → ℝ, (∀ n ∈ Ioc M (M+H), |w n| ≤ 1) →
        |∑ n ∈ Ioc M (M+H), w n * divisorProduct f n| ≤ (H : ℝ) * (B * (M : ℝ)^δ) := by
  obtain ⟨C,hC,hcount⟩ := InverseCompletion.farey_divisors_card_le_rpow (δ/2) (by linarith)
  refine ⟨C^2*(3:ℝ)^δ, by positivity, ?_⟩
  intro M H f hM hH hf w hw
  have hM0 : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  let V : ℝ := C*((3:ℝ)*M)^(δ/2)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have bound (k : ℕ) (hk : 1 ≤ k) (hi : k ≤ 3*M) : ((Nat.divisors k).card : ℝ) ≤ V :=
    (hcount k hk).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast hi : (k:ℝ) ≤ 3*M) (by linarith)) (by linarith))
  have square : V*V=C^2*(3:ℝ)^δ*(M:ℝ)^δ := by
    dsimp only [V]
    rw [show C*(3*(M:ℝ))^(δ/2)*(C*(3*(M:ℝ))^(δ/2)) =
      C^2*((3*(M:ℝ))^(δ/2)*(3*(M:ℝ))^(δ/2)) by ring]
    rw [← Real.rpow_add (by positivity : (0:ℝ)<3*M), show δ/2+δ/2=δ by ring,
      Real.mul_rpow (by norm_num : (0:ℝ)≤3) hM0]
    ring
  calc
    _ ≤ ∑ n ∈ Ioc M (M+H), |w n * divisorProduct f n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc M (M+H), V*V := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
      have hp : 0 ≤ divisorProduct f n := by unfold divisorProduct; positivity
      rw [abs_mul,abs_of_nonneg hp]
      calc
        _ ≤ divisorProduct f n := mul_le_of_le_one_left hp (hw n hn)
        _ ≤ V*V := mul_le_mul (bound n (by omega) (by omega))
          (bound (n+f) (by omega) (by omega)) (Nat.cast_nonneg _) hV
    _ = _ := by simp [square, nsmul_eq_mul]

theorem weighted_tail_at_two_thirds (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ M H f : ℕ, 1 ≤ M → H ≤ M → f ≤ M →
      (H:ℝ) ≤ (M:ℝ)^(2/3:ℝ) →
      ∀ w : ℕ → ℝ, (∀ n ∈ Ioc M (M+H), |w n| ≤ 1) →
        |∑ n ∈ Ioc M (M+H), w n * divisorProduct f n| ≤ B*(M:ℝ)^(2/3+δ) := by
  obtain ⟨B,hB,ht⟩ := short_weighted_tail δ hδ
  refine ⟨B,hB,?_⟩
  intro M H f hM hH hf hh w hw
  refine (ht M H f hM hH hf w hw).trans ?_
  calc
    _ ≤ (M:ℝ)^(2/3:ℝ)*(B*(M:ℝ)^δ) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [Real.rpow_add (by exact_mod_cast (show 0<M by omega) : 0<(M:ℝ))]; ring

end DiAdditiveResearch
end
