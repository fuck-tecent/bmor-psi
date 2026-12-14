import Conjectures.Tfc.Tf042.Variation

-- ShellSpace
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {R s m : ℝ}

theorem shell_pos (R s : ℝ) (x : Space N) : 0 < shell R s x :=
  rpow_pos_of_pos (by positivity) _

theorem shell_meas (N : ℕ) (R s : ℝ) : Measurable (shell R s : Profile N) := by
  unfold shell
  fun_prop

theorem shell_mem (hR : 0 < R) (hm : 0 < m) (hs : (N:ℝ) < s*m) :
    MemLp (shell R s : Profile N) (ENNReal.ofReal m) volume := by
  apply (integrable_norm_rpow_iff (shell_meas N R s).aestronglyMeasurable
    (by simp [hm]) ENNReal.ofReal_ne_top).mp
  have hi : Integrable (fun x : Space N => (1+‖x‖^2)^(-(s*m)/2)) := by
    apply integrable_rpow_neg_one_add_norm_sq
    rw [finrank_euclideanSpace_fin]
    exact hs
  apply ((integrable_comp_smul_iff volume _ (inv_pos.mpr hR).ne').mpr hi).congr
  filter_upwards with x
  rw [Real.norm_of_nonneg (shell_pos _ _ _).le,ENNReal.toReal_ofReal hm.le,shell,
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr hR).le,mul_pow,inv_pow,inv_mul_eq_div,
    ←rpow_mul (by positivity),show -s/2*m= -(s*m)/2 by ring]

theorem shell_move (hR : 0 < R) (hs : 0 < s) (x z : Space N) :
    (1-s*R⁻¹*‖z‖)*shell R s x ≤ shell R s (x-z) := by
  have hh (y : Space N) : log (shell R s y) = -s/2 * log (1+‖R⁻¹ • y‖^2) := by
    rw [shell,log_rpow (by positivity),norm_smul,Real.norm_of_nonneg (inv_pos.mpr hR).le,
      mul_pow,inv_pow,inv_mul_eq_div]
  have hl := log_shift N (R⁻¹ • x) (R⁻¹ • z)
  rw [norm_smul R⁻¹ z, Real.norm_of_nonneg (inv_pos.mpr hR).le, ← smul_sub] at hl
  have ht : 1-s*R⁻¹*‖z‖ ≤ log (shell R s (x-z)/shell R s x) + 1 := by
    rw [log_div (shell_pos _ _ _).ne' (shell_pos _ _ _).ne',hh,hh]
    linarith only [mul_le_mul_of_nonneg_left hl hs.le]
  rw [←le_div_iff₀ (shell_pos _ _ x)]
  exact ht.trans ((add_one_le_exp _).trans_eq (exp_log (div_pos (shell_pos _ _ _) (shell_pos _ _ _))))

theorem shell_space (hn : 1 ≤ N) (hR : 0 < R) (hm : 7/4 ≤ m)
    (hs : 3*(N:ℝ)/4 ≤ s) : Domain m (shell R s : Profile N) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hs' : 0 < s := by linarith
  have h2 : MemLp (shell R s : Profile N) 2 volume := by
    simpa using shell_mem hR (by norm_num : (0:ℝ)<2) (by linarith : (N:ℝ) < s*2)
  let w : Profile N := shell R s
  refine ⟨shell_mem hR (by linarith) (by nlinarith),h2,?_⟩
  apply fixedTrial_zero_near_integrable hn (shell_meas N R s) h2 (C:=2*s*R⁻¹*massL2 w)
  intro z
  let c := 1-s*R⁻¹*‖z‖
  have hc : c*massL2 w ≤ correlation w z := by
    unfold massL2 correlation
    rw [←integral_const_mul]
    apply integral_mono ((sq_int h2).const_mul c) (correlation_integrable h2 z)
    intro x
    change c*|w x|^2 ≤ w x*w (x-z)
    rw [sq_abs,sq,←mul_assoc,mul_comm (c*_)]
    exact mul_le_mul_of_nonneg_left (shell_move hR hs' x z) (shell_pos _ _ x).le
  rw [translationError_eq h2]
  unfold c w at *
  linarith
end Dot042
end
end

-- Diagonal
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

theorem diagonal_slope {P : ℝ → ℝ → ℝ} {Q : ℝ → ℝ} {M D A r : ℝ}
    (hr : 0 < r)
    (hc : ∀ᶠ t in 𝓝[>] (0:ℝ), ConvexOn ℝ (Icc (-r) r) (P t))
    (hp : ∀ s ∈ Icc (-r) r, Tendsto (fun t => P t s) (𝓝[>] 0) (𝓝 (Q s)))
    (hm : Tendsto (fun t => (P t 0 - Q 0)/t) (𝓝[>] 0) (𝓝 M))
    (ha : Tendsto (fun t => (P t t - Q 0)/t) (𝓝[>] 0) (𝓝 A))
    (hd : HasDerivAt Q D 0) : M = A-D := by
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  have hl : Tendsto (fun t => slope (P t) 0 t) (𝓝[>] 0) (𝓝 (A-M)) := by
    apply (ha.sub hm).congr
    intro t
    rw [slope_def_field,sub_zero,←sub_div]; ring
  have hs (s) (h : s ∈ Icc (-r) r) :
      Tendsto (fun t => slope (P t) 0 s) (𝓝[>] 0) (𝓝 (slope Q 0 s)) := by
    simp only [slope_def_field]
    exact ((hp s h).sub (hp 0 h0)).div_const _
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t < r := (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  have he := hasDerivAt_iff_tendsto_slope.mp hd
  have hu : A-M ≤ D := by
    apply ge_of_tendsto (he.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [self_mem_nhdsWithin,ht] with s hs0 hsr
    have hs' : 0 < s := hs0
    have hsi : s ∈ Icc (-r) r := ⟨by linarith,hsr.le⟩
    apply le_of_tendsto_of_tendsto hl (hs s hsi)
    filter_upwards [hc,self_mem_nhdsWithin,(gt_mem_nhds hs').filter_mono
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with t hct ht0 hts
    have ht' : 0 < t := ht0
    exact (hct.slope_mono h0) ⟨⟨by linarith,by linarith⟩,ht'.ne'⟩ ⟨hsi,hs'.ne'⟩ hts.le
  have hd' : D ≤ A-M := by
    apply le_of_tendsto (he.mono_left (nhdsLT_le_nhdsNE 0))
    filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds (neg_lt_zero.mpr hr)).filter_mono
      (show 𝓝[<] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with s hs0 hsr
    have hs' : s < 0 := hs0
    have hsi : s ∈ Icc (-r) r := ⟨hsr.le,by linarith⟩
    apply le_of_tendsto_of_tendsto (hs s hsi) hl
    filter_upwards [hc,self_mem_nhdsWithin,ht] with t hct ht0 htr
    have ht' : 0 < t := ht0
    exact (hct.slope_mono h0) ⟨hsi,hs'.ne⟩ ⟨⟨by linarith,htr.le⟩,ht'.ne'⟩ (hs'.trans ht').le
  linarith

variable {N : ℕ} {R : ℝ} {f : Profile N}

theorem factor_R (hn : 1 ≤ N) (hR : 0 < R) :
    factor N R 0 = 1 ∧ HasDerivAt (factor N R)
      (slopeFactor N + log R - log (width N)) 0 := by
  have hw := width_pos N
  have he (t) : factor N R t = (R/width N)^t * factor N (width N) t := by
    rw [factor,factor,div_rpow hR.le hw.le]
    field_simp
  have h := (HasDerivAt.const_rpow (div_pos hR hw) (hasDerivAt_id' (0:ℝ))).mul (factor_slope hn)
  rw [factor_zero hn,rpow_zero,log_div hR.ne' hw.ne'] at h
  refine ⟨by rw [he,factor_zero hn,rpow_zero,mul_one],?_⟩
  rw [funext he]
  convert h using 1
  ring
end Dot042
end
end

-- ShellSlope
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {R : ℝ} {f : Profile N}

def logShell (R : ℝ) (x : Space N) := log (1+‖x‖^2/R^2)
def shellD (R : ℝ) (x : Space N) := logShell R x * (-1/2) * shell R (N:ℝ) x

theorem shell_est (hn : 1 ≤ N) {s : ℝ} (hs : s ∈ Icc (-((N:ℝ)/8)) ((N:ℝ)/8))
    (R : ℝ) (x : Space N) :
    ‖logShell R x * (-1/2) * shell R ((N:ℝ)+s) x‖ ≤
    (16/(N:ℝ))*shell R (3*(N:ℝ)/4) x := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  let b := 1+‖x‖^2/R^2
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hh := log_le_rpow_div hb'.le (show (0:ℝ)<N/16 by positivity)
  change ‖log b * (-1/2) * b^(-((N:ℝ)+s)/2)‖ ≤ (16/(N:ℝ))*b^(-(3*(N:ℝ)/4)/2)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (log_nonneg hb),
    abs_of_pos (rpow_pos_of_pos hb' _)]
  rw [abs_of_neg (by norm_num : (-1:ℝ)/2 < 0)]
  have h := mul_le_mul_of_nonneg_right hh (rpow_pos_of_pos hb' (-((N:ℝ)+s)/2)).le
  rw [div_mul_eq_mul_div,←rpow_add hb'] at h
  have hl := rpow_le_rpow_of_exponent_le hb (by linarith [hs.1] :
    (N:ℝ)/16 + -((N:ℝ)+s)/2 ≤ -(3*(N:ℝ)/4)/2)
  generalize b^((N:ℝ)/16 + -((N:ℝ)+s)/2) = A at h hl
  generalize hB : b^(-(3*(N:ℝ)/4)/2) = B at hl ⊢
  have hbB : 0 < B := by rw [←hB]; exact rpow_pos_of_pos hb' _
  field_simp at h ⊢
  linarith only [h,hl,hbB]

theorem shell_dot_deriv (hn : 1 ≤ N) (hR : 0 < R) (hf : MemLp f 2 volume) :
    MemLp (shellD R : Profile N) 2 volume ∧
    HasDerivAt (fun s => dot f (shell R ((N:ℝ)+s))) (dot f (shellD R)) 0 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  let U := fun x : Space N => 16/(N:ℝ)*shell R (3*(N:ℝ)/4) x
  have hU : MemLp U 2 volume :=
    (shell_space hn hR (by norm_num : (7:ℝ)/4 ≤ 2) le_rfl).l2.const_mul _
  have hV : MemLp (shell R (N:ℝ) : Profile N) 2 volume :=
    (shell_space hn hR (by norm_num : (7:ℝ)/4 ≤ 2) (by linarith)).l2
  let I := Icc (-((N:ℝ)/8)) ((N:ℝ)/8)
  have hI : I ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by linarith) (by positivity)
  let F := fun s x => f x * shell R ((N:ℝ)+s) x
  let D := fun s x => f x * (logShell R x * (-1/2) * shell R ((N:ℝ)+s) x)
  have hD : MemLp (shellD R : Profile N) 2 volume := by
    apply hU.mono' (by apply Measurable.aestronglyMeasurable; unfold shellD logShell shell; fun_prop)
    filter_upwards with x
    simpa only [shellD,U,add_zero] using shell_est hn (mem_of_mem_nhds hI) R x
  have he : D 0 = f * shellD R := by ext x; simp [D,shellD]
  have he' : F 0 = f * shell R (N:ℝ) := by ext x; simp [F]
  have hi : Integrable (fun x => |f x| * U x) := hf.abs.integrable_mul hU
  refine ⟨hD,?_⟩
  have hd : HasDerivAt (fun s => ∫ x, F s x) (∫ x, D 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) hI
      (Eventually.of_forall fun _ => (hf.aemeasurable.mul (shell_meas _ _ _).aemeasurable).aestronglyMeasurable)
      (by rw [he']; exact hf.integrable_mul hV)
      (by rw [he]; exact (hf.integrable_mul hD).aestronglyMeasurable) ?_ hi ?_).2
    · filter_upwards with x s hs
      unfold D
      rw [norm_mul,Real.norm_eq_abs (f x)]
      exact mul_le_mul_of_nonneg_left (shell_est hn hs R x) (abs_nonneg _)
    · filter_upwards with x s _
      exact (HasDerivAt.const_rpow (by positivity : 0 < 1+‖x‖^2/R^2)
        ((((hasDerivAt_id' s).const_add (N:ℝ)).neg).div_const 2)).const_mul (f x)
  rw [he] at hd
  exact hd
end Dot042
end
end

-- ShellConvex
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {R m α : ℝ} {f : Profile N}

def shellPair (f : Profile N) (R α s : ℝ) :=
  pairEnergy (rieszKernel N α) f (shell R ((N:ℝ)+s))

theorem shell_convex (R : ℝ) (x : Space N) :
    ConvexOn ℝ univ (fun t => shell R ((N:ℝ)+t) x) := by
  refine ⟨convex_univ,?_⟩
  intro s _ t _ a b ha hb hab
  simp only [smul_eq_mul,shell,rpow_def_of_pos (by positivity : 0 < 1+‖x‖^2/R^2)]
  have he : log (1+‖x‖^2/R^2)*(-((N:ℝ)+(a*s+b*t))/2) =
      a*(log (1+‖x‖^2/R^2)*(-((N:ℝ)+s)/2)) + b*(log (1+‖x‖^2/R^2)*(-((N:ℝ)+t)/2)) := by
    linear_combination log (1+‖x‖^2/R^2)*N/2*hab
  rw [he]
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

theorem pair_space (hn : 1 ≤ N) (hR : 0 < R) (hm : 7/4 ≤ m) (hu : m < 2)
    (hf : Domain m f) (ha : 0 < α) (hw : α < alphaZeroWindow N (2/m))
    {s : ℝ} (hs : -((N:ℝ)/4) ≤ s) :
    Integrable (pairIntegrand (rieszKernel N α) f (shell R ((N:ℝ)+s))) (pairs N) := by
  have hm0 : 0 < m := by linarith
  have hp : 1 < 2/m := (one_lt_div hm0).mpr hu
  have hpar := zeroParameters_isAdmissible hn hp le_rfl ha hw.le
  have hg := shell_space hn hR hm (show 3*(N:ℝ)/4 ≤ (N:ℝ)+s by linarith)
  rw [←show 2/(2/m) = m by field_simp] at hf hg
  exact hf.pair_int hg ha hpar.alpha_lt_N hpar

theorem pair_convex (hn : 1 ≤ N) (hR : 0 < R) (hm : 7/4 ≤ m) (hu : m < 2)
    (hf : Domain m f) (hnn : NonnegativeAE f) (ha : 0 < α) (hw : α < alphaZeroWindow N (2/m)) :
    ConvexOn ℝ (Icc (-((N:ℝ)/4)) ((N:ℝ)/4)) (shellPair f R α) := by
  have hp : 1 < 2/m := (one_lt_div (by linarith : 0 < m)).mpr hu
  have ha' := ha
  have han := hw.trans (alphaZeroWindow_lt_N hn hp)
  refine ⟨convex_Icc _ _,?_⟩
  intro s hs t ht a b ha hb hab
  have hc := (convex_Icc (-((N:ℝ)/4)) ((N:ℝ)/4)) hs ht ha hb hab
  let F := fun t => pairIntegrand (rieszKernel N α) f (shell R ((N:ℝ)+t))
  have hi {u} (h : -((N:ℝ)/4) ≤ u) : Integrable (F u) (pairs N) :=
    pair_space hn hR hm hu hf ha' hw h
  change (∫ z, F (a • s + b • t) z ∂pairs N) ≤ a*(∫ z, F s z ∂pairs N)+b*(∫ z, F t z ∂pairs N)
  rw [←integral_const_mul,←integral_const_mul,←integral_add ((hi hs.1).const_mul a) ((hi ht.1).const_mul b)]
  apply integral_mono_ae (hi hc.1) (((hi hs.1).const_mul a).add ((hi ht.1).const_mul b))
  have hh : ∀ᵐ z ∂pairs N, 0 ≤ f z.1 := Measure.quasiMeasurePreserving_fst.ae hnn
  filter_upwards [hh] with z hz
  have he := (shell_convex R z.2).2 (mem_univ s) (mem_univ t) ha hb hab
  have hl := mul_le_mul_of_nonneg_left he (mul_nonneg hz (rieszKernel_nonneg ha' han (z.1-z.2)))
  simp only [F,pairIntegrand,smul_eq_mul,Pi.add_apply] at hl ⊢
  linarith only [hl]
end Dot042
end
end

-- ShellMixed
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

open SmallSetInteraction
variable {N : ℕ} {R m α : ℝ} {f : Profile N}

theorem pair_diagonal (hn : 1 ≤ N) (hR : 0 < R) (hm : 7/4 ≤ m) (hu : m < 2)
    (hf : Domain m f) (ha : 0 < α) (hw : α < alphaZeroWindow N (2/m)) :
    shellPair f R α α = factor N R α * dot f (shell R ((N:ℝ)-α)) := by
  have hp : 1 < 2/m := (one_lt_div (by linarith : 0 < m)).mpr hu
  have han := hw.trans (alphaZeroWindow_lt_N hn hp)
  have hi := pair_space hn hR hm hu hf ha hw (s:=α) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  unfold shellPair pairEnergy dot lebesgue
  rw [integral_prod _ hi,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he := potential_shell hn hR ha han x
  unfold densityPotential lebesgue at he
  unfold pairIntegrand
  simp_rw [mul_assoc,integral_const_mul,he]
  ring

theorem mixed_base (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2) (hf : Domain m f)
    {w : Profile N} (hw : Domain m w) :
    Tendsto (fun t => pairEnergy (rieszKernel N t) f w) (𝓝[>] 0) (𝓝 (dot f w)) := by
  have ht : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((mixed_limit hn hm hu hf hw).mul ht).add_const (dot f w)
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [mixedSlope,div_mul_cancel₀ _ (ne_of_gt (show 0 < t from ht')),sub_add_cancel]

def coeffR (N : ℕ) (R : ℝ) := slopeFactor N + log R - log (width N)

theorem mixed_shell (hn : 1 ≤ N) (hR : 0 < R) (hm : 7/4 ≤ m) (hu : m < 2)
    (hf : Domain m f) (hnn : NonnegativeAE f) :
    mixed f (shell R (N:ℝ)) =
    coeffR N R * dot f (shell R (N:ℝ)) - 2 * dot f (shellD R) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hm0 : 0 < m := by linarith
  have hp : 1 < 2/m := (one_lt_div hm0).mpr hu
  have hs : ∀ᶠ α in 𝓝[>] (0:ℝ), α < alphaZeroWindow N (2/m) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
  let Q := fun s => dot f (shell R ((N:ℝ)+s))
  have hd : HasDerivAt Q (dot f (shellD R)) 0 := (shell_dot_deriv hn hR hf.l2).2
  obtain ⟨hz,hr⟩ := factor_R hn hR
  have h := hr.mul (hd.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp))
  simp only [hz,Function.comp_apply,Pi.neg_apply,neg_zero,one_mul] at h
  have ha := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsGT_le_nhdsNE 0)
  let A := coeffR N R * Q 0 + dot f (shellD R)*(-1)
  have hA : Tendsto (fun t => (shellPair f R t t-Q 0)/t) (𝓝[>] 0) (𝓝 A) := by
    apply ha.congr'
    filter_upwards [hs,self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field,pair_diagonal hn hR hm hu hf ht' ht]
    simp [Q,hz,sub_eq_add_neg]
  have hM : Tendsto (fun t => (shellPair f R t 0-Q 0)/t) (𝓝[>] 0)
      (𝓝 (mixed f (shell R (N:ℝ)))) := by
    simp only [shellPair,Q,add_zero]
    exact mixed_limit hn hm0 hu hf (shell_space hn hR hm (by linarith))
  have he := diagonal_slope (P:=shellPair f R) (Q:=Q) (show 0 < (N:ℝ)/4 by positivity) (by
    filter_upwards [hs,self_mem_nhdsWithin] with t ht ht'
    exact pair_convex hn hR hm hu hf hnn ht' ht)
    (fun s h => mixed_base hn hm0 hu hf (shell_space hn hR hm (by linarith [h.1]))) hM hA hd
  simp only [A,Q,add_zero] at he
  linarith only [he]
end Dot042
end
end

-- ShellWeight
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {R : ℝ}

theorem shell_guard (hn : 1 ≤ N) (hR : 0 < R) :
    protectedWeight (shell R (N:ℝ) : Profile N) := by
  let u := 4*unitRadius N+2
  let L := 2*(R^2+u^2)
  have hu : 0 < u := by have := unitRadius_pos N; unfold u; positivity
  have hl : 0 < L := by unfold L; positivity
  have hc := (core_const hn).1
  refine ⟨(shell_meas _ _ _).aemeasurable,L^((N:ℝ)/2)/core N,by positivity,?_⟩
  intro x
  let b := 1+‖x‖^2/R^2
  let z := ‖x‖+u
  have hb : 0 < b := by unfold b; positivity
  have hz : 0 < z := by unfold z; positivity
  have h : z^2 ≤ L*b := by
    have hh : R^2*b = R^2+‖x‖^2 := by unfold b; field_simp
    have h1 : 1 ≤ b := le_add_of_nonneg_right (by positivity)
    unfold z L
    linarith only [hh,add_sq_le (a:=‖x‖) (b:=u),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg u),sq_nonneg R]
  rw [abs_of_pos (shell_pos _ _ _),guardFn,←mul_assoc,div_mul_cancel₀ _ hc.ne']
  rw [skirt,add_assoc ‖x‖]
  change b^(-(N:ℝ)/2) ≤ L^((N:ℝ)/2)*z^(-(N:ℝ))
  have h2 := rpow_le_rpow (sq_nonneg z) h (show 0 ≤ (N:ℝ)/2 by positivity)
  rw [←rpow_two,←rpow_mul hz.le,show 2*((N:ℝ)/2)=N by ring,mul_rpow hl.le hb.le] at h2
  rw [neg_div,rpow_neg hb.le,rpow_neg hz.le,←div_eq_mul_inv,le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity),mul_comm (b^_)]
  exact h2

theorem shell_two (hn : 1 ≤ N) (hR : 0 < R) :
    MemLp (shell R (N:ℝ) : Profile N) 2 volume :=
  (shell_space hn hR (by norm_num : (7:ℝ)/4 ≤ 2) (by linarith [Nat.cast_nonneg (α:=ℝ) N])).l2

variable {m : ℕ → ℝ} {f g d : ℕ → Profile N} {v : Profile N}

theorem diff_shell (hn : 1 ≤ N) (hR : 0 < R) (h : Normalized m f g d) (i : ℕ) :
    mixed (d i) (shell R (N:ℝ)) =
    coeffR N R * dot (d i) (shell R (N:ℝ)) - 2 * dot (d i) (shellD R) := by
  have hm := (h.lower i).le
  have hu := (h.left i).2.1
  have hm0 : 0 < m i := by linarith
  have hf := (domain_max hn hm0 hu (h.left i).2.2).2
  have hg := (domain_max hn hm0 hu (h.right i).2.2).2
  have hw := shell_space hn hR hm (show 3*(N:ℝ)/4 ≤ N by linarith [Nat.cast_nonneg (α:=ℝ) N])
  obtain ⟨t,ht,he⟩ := h.diff i
  have hd : ∀ x, (2*t)*d i x = f i x-g i x := fun x => by linarith [he x]
  apply mul_left_cancel₀ (show 2*t ≠ 0 by positivity)
  rw [mixed_diff hn hm0 hu hf hg (h.dom i) hw hd,
    mixed_shell hn hR hm hu hf (h.left i).2.2.1.2.1,
    mixed_shell hn hR hm hu hg (h.right i).2.2.1.2.1,
    mul_sub,mul_left_comm (2*t),mul_left_comm (2*t) 2,
    dot_diff hf.l2 hg.l2 hw.l2 hd,dot_diff hf.l2 hg.l2 (shell_dot_deriv hn hR hf.l2).1 hd]
  ring
end Dot042
end
end

-- WeakEquation
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {R : ℝ} {m : ℕ → ℝ} {f g d : ℕ → Profile N} {v : Profile N}

theorem weak_equation (hn : 1 ≤ N) (hR : 0 < R) (h : Normalized m f g d) (hv : WeakTo d v) :
    (N:ℝ)*((coeffR N R-threshold N)*dot (shell R (N:ℝ)) v - 2*dot (shellD R) v) =
    dot (linWeight (shell R (N:ℝ))) v := by
  let w : Profile N := shell R (N:ℝ)
  have hm : Tendsto (fun i => criticalForm (f i)) atTop (𝓝 (threshold N)) := by
    apply (value_limit hn h.approach h.left).congr
    intro i
    have hg := (domain_max hn (by linarith [h.lower i] : 0 < m i) (h.left i).2.1 (h.left i).2.2).1
    rw [literalJ_eq hn _ hg.2.1 hg.1.moment_two,offset_eq hn,sub_self,add_zero]
  have hw : Tendsto (fun i => dot w (d i)) atTop (𝓝 (dot w v)) := hv w (shell_two hn hR)
  have hd : Tendsto (fun i => dot (shellD R) (d i)) atTop (𝓝 (dot (shellD R) v)) :=
    hv _ (shell_dot_deriv hn hR (shell_two hn hR)).1
  have hl := ((((hm.const_sub (coeffR N R)).mul hw).sub (hd.const_mul 2)).const_mul (N:ℝ))
  have hr := (product_limit hn h (shell_guard hn hR)).2 hv
  apply tendsto_nhds_unique _ hr
  apply hl.congr
  intro i
  obtain ⟨t,ht,he⟩ := h.diff i
  have hi := (h.lower i).le
  have hw' := shell_space hn hR hi (show 3*(N:ℝ)/4 ≤ N by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have eq := linear_eq hn (by linarith : 1 < m i) (h.left i).2.1 (h.left i).2.2
    (h.right i).2.2 (h.dom i) hw' (show 0 < 2*t by positivity)
    (fun x => by linarith [he x])
  rw [diff_shell hn hR h i,dot_symm (d i),dot_symm (d i)] at eq
  unfold w
  linear_combination eq

theorem dot_self (v : Profile N) : dot v v = massL2 v := by
  simp only [massL2,dot,lebesgue,sq_abs]; simp only [sq]

theorem weak_mass (hn : 1 ≤ N) (h : Normalized m f g d) (hv : WeakTo d v) :
    dot (bubble N) v = 0 := by
  have hF := fun i => (class_two hn h.left i).1
  have hG := fun i => (class_two hn h.right i).1
  have hl := moving_pair (fun i => (h.dom i).l2) h.mass hv (bubble_l2 N hn)
    (Eventually.of_forall fun i => (hF i).memLp_two) (mass_error hn h.left h.pointL)
  have hr := moving_pair (fun i => (h.dom i).l2) h.mass hv (bubble_l2 N hn)
    (Eventually.of_forall fun i => (hG i).memLp_two) (mass_error hn h.right h.pointR)
  have he : dot (bubble N) v + dot (bubble N) v = 0 := by
    apply tendsto_nhds_unique (hl.add hr)
    apply tendsto_const_nhds.congr
    intro i
    obtain ⟨t,ht,hh⟩ := h.diff i
    have hd : ∀ x, (2*t)*d i x = f i x-g i x := fun x => by linarith [hh x]
    have hf := (hF i).memLp_two
    have hg := (hG i).memLp_two
    apply mul_left_cancel₀ (show 2*t ≠ 0 by positivity)
    rw [dot_symm (f i),dot_symm (g i),mul_add,dot_diff hf hg hf hd,dot_diff hf hg hg hd,
      dot_self,dot_self,(hF i).moment_two,(hG i).moment_two,dot_symm]
    ring
  linarith
end Dot042
end
end

-- Latitude
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {t : ℝ}

def lat (N : ℕ) (x : Space N) :=
  (1-‖x‖^2/(width N)^2)/(1+‖x‖^2/(width N)^2)

theorem lat_meas (N : ℕ) : Measurable (lat N) := by unfold lat; fun_prop
theorem lat_range (N : ℕ) (x : Space N) : lat N x ∈ band := by
  have h : 0 ≤ ‖x‖^2/(width N)^2 := by positivity
  have hp : 0 < 1+‖x‖^2/(width N)^2 := by positivity
  unfold lat
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩

def radiusT (N : ℕ) (t : ℝ) := width N * √((1+t)/(1-t))
def evenLog (t : ℝ) := (log (1+t)+log (1-t))/2
def branchB (p t : ℝ) := evenLog t + -1/p

theorem branch_analytic (p : ℝ) : AnalyticAt ℝ (branchB p) 0 := by
  have h1 : AnalyticAt ℝ (fun t : ℝ => log (1+t)) 0 :=
    (analyticAt_const.add analyticAt_id).log (by norm_num)
  have h2 : AnalyticAt ℝ (fun t : ℝ => log (1-t)) 0 :=
    (analyticAt_const.sub analyticAt_id).log (by norm_num)
  exact (show AnalyticAt ℝ evenLog 0 from (h1.add h2).div_const).add analyticAt_const

theorem small_margins (ht : t ∈ small) : 0 < 1+t ∧ 0 < 1-t :=
  ⟨by linarith [show -(1/2) ≤ t from ht.1],by linarith [show t ≤ 1/2 from ht.2]⟩

theorem radiusT_pos (N : ℕ) (ht : t ∈ small) : 0 < radiusT N t :=
  mul_pos (width_pos N) (sqrt_pos.mpr (div_pos (small_margins ht).1 (small_margins ht).2))

theorem radiusT_log (N : ℕ) (ht : t ∈ small) :
    log (radiusT N t) - log (width N) = log (1+t) - evenLog t := by
  obtain ⟨ha,hb⟩ := small_margins ht
  rw [radiusT,log_mul (width_pos N).ne' (by positivity), log_sqrt (by positivity),
    log_div ha.ne' hb.ne',evenLog]
  ring

theorem radial_split (ht : t ∈ small) (x : Space N) :
    1+‖x‖^2/(radiusT N t)^2 = (1+‖x‖^2/(width N)^2)*(1+t*lat N x)/(1+t) := by
  obtain ⟨ha,hb⟩ := small_margins ht
  have hw := width_pos N
  rw [radiusT,mul_pow,sq_sqrt (by positivity),lat]
  field_simp
  ring

theorem log_split (ht : t ∈ small) (x : Space N) :
    logShell (radiusT N t) x - logShell (width N) x =
      log (1+t*lat N x) - log (1+t) := by
  have hp := band_eval ht (lat_range N x)
  unfold logShell
  rw [radial_split ht,log_div (by positivity) (small_margins ht).1.ne',
    log_mul (by positivity) hp.ne']
  ring

theorem shell_split (ht : t ∈ small) (x : Space N) :
    shell (radiusT N t) (N:ℝ) x = (1+t)^((N:ℝ)/2) * shell (width N) (N:ℝ) x *
      row ((N:ℝ)/2) 0 t (lat N x) := by
  have hp := band_eval ht (lat_range N x)
  have ha := (small_margins ht).1
  simp only [shell,radial_split ht,row,pow_zero,one_mul,Nat.cast_zero,add_zero]
  rw [div_rpow (by positivity) ha.le,mul_rpow (by positivity) hp.le,
    neg_div,div_eq_mul_inv,←rpow_neg ha.le,neg_neg]
  ring
end Dot042
end
end

-- Spectral
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {R : ℝ} {v : Profile N} {s t : ℝ}

def gen (N : ℕ) (R : ℝ) (x : Space N) :=
  coeffR N R * shell R (N:ℝ) x - 2*shellD R x
def W (N : ℕ) (t : ℝ) := (shell (radiusT N t) (N:ℝ) : Profile N)
def E (N : ℕ) (t : ℝ) (x : Space N) := log (1+t*lat N x)-evenLog t

theorem gen_two (hn : 1 ≤ N) (hR : 0 < R) : MemLp (gen N R) 2 volume :=
  ((shell_two hn hR).const_mul _).sub (((shell_dot_deriv hn hR (shell_two hn hR)).1).const_mul _)

theorem dot_gen (hn : 1 ≤ N) (hR : 0 < R) (hv : MemLp v 2 volume) :
    dot (gen N R) v = coeffR N R*dot (shell R (N:ℝ)) v - 2*dot (shellD R) v := by
  have hi : Integrable (fun x => shell R (N:ℝ) x * v x) := (shell_two hn hR).integrable_mul hv
  have hd : Integrable (fun x => shellD R x * v x) := (shell_dot_deriv hn hR hv).1.integrable_mul hv
  simp only [dot,gen,sub_mul,mul_assoc,integral_sub (hi.const_mul _) (hd.const_mul _),integral_const_mul]

theorem gen_shell (hn : 1 ≤ N) (hR : 0 < R) {S : ℝ} (hS : 0 < S) :
    dot (gen N R) (shell S (N:ℝ)) = mixed (N:=N) (shell S (N:ℝ)) (shell R (N:ℝ)) := by
  have h := shell_space hn hS (by norm_num : (7:ℝ)/4 ≤ 7/4)
    (by linarith [Nat.cast_nonneg (α:=ℝ) N] : 3*(N:ℝ)/4 ≤ N)
  rw [mixed_shell hn hR le_rfl (by norm_num) h (ae_of_all _ fun x => (shell_pos _ _ x).le),
    dot_gen hn hR (shell_two hn hS),dot_symm (shell R _),dot_symm (shellD R)]

theorem gen_eval (ht : t ∈ small) (x : Space N) :
    gen N (radiusT N t) x = W N t x * (slopeFactor N + logShell (width N) x + E N t x) := by
  unfold gen W coeffR shellD E
  linear_combination shell (radiusT N t) (N:ℝ) x * (radiusT_log N ht) +
    shell (radiusT N t) (N:ℝ) x * (log_split ht x)

theorem gen_symm (hn : 1 ≤ N) (hs : s ∈ small) (ht : t ∈ small) :
    (∫ x, W N s x * W N t x * (E N s x - E N t x)) = 0 := by
  have h1 := radiusT_pos N hs
  have h2 := radiusT_pos N ht
  have hi : Integrable (fun x => gen N (radiusT N s) x * W N t x) :=
    (gen_two hn h1).integrable_mul (shell_two hn h2)
  have hj : Integrable (fun x => gen N (radiusT N t) x * W N s x) :=
    (gen_two hn h2).integrable_mul (shell_two hn h1)
  have he : dot (gen N (radiusT N s)) (W N t) - dot (gen N (radiusT N t)) (W N s) = 0 := by
    unfold W
    rw [gen_shell hn h1 h2,gen_shell hn h2 h1,mixed,mixed,add_comm (shell (radiusT N t) _)]
    ring
  unfold dot at he
  rw [←integral_sub hi hj] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with x
  rw [gen_eval hs,gen_eval ht]
  ring

theorem log_base (N : ℕ) (x : Space N) :
    log (bubble N x) = log (height N) + (-((N:ℝ)/2))*logShell (width N) x := by
  rw [←test_zero,test,log_mul (height_pos N).ne' (shell_pos _ _ _).ne',shell,
    log_rpow (by positivity),add_zero,neg_div,logShell]

theorem gen_balance (hn : 1 ≤ N) (ht : t ∈ small) (x : Space N) :
    (N:ℝ)*(gen N (radiusT N t) x-threshold N * W N t x) - linWeight (W N t) x =
      (N:ℝ)*W N t x * (E N t x + 2/(N:ℝ)) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  rw [gen_eval ht,linWeight,log_base,←slope_value hn]
  field_simp
  ring
end Dot042
end
end

-- Kernel
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℕ → ℝ} {f g d : ℕ → Profile N} {v : Profile N} {s t : ℝ}

def kernelEq (v : Profile N) : Prop :=
  ∀ t ∈ small, (∫ x, W N t x * v x * (E N t x + 2/(N:ℝ))) = 0

theorem weak_kernel (hn : 1 ≤ N) (h : Normalized m f g d)
    (hv : MemLp v 2 volume) (hw : WeakTo d v) : kernelEq v := by
  intro t ht
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hR := radiusT_pos N ht
  have hi : Integrable (fun x => gen N (radiusT N t) x * v x) := (gen_two hn hR).integrable_mul hv
  have hj : Integrable (fun x => W N t x * v x) := (shell_two hn hR).integrable_mul hv
  have hk : Integrable (fun x => linWeight (W N t) x * v x) :=
    (product_limit hn h (shell_guard hn hR)).1.integrable_mul hv
  have he : (N:ℝ)*(dot (gen N (radiusT N t)) v - threshold N * dot (W N t) v) -
      dot (linWeight (W N t)) v = 0 := by
    rw [dot_gen hn hR hv,W]
    linear_combination weak_equation hn hR h hw
  have hsub : Integrable (fun x => gen N (radiusT N t) x*v x - threshold N*(W N t x*v x)) :=
    hi.sub (hj.const_mul _)
  unfold dot at he
  rw [← integral_const_mul,←integral_sub hi (hj.const_mul _),←integral_const_mul,
      ←integral_sub (hsub.const_mul _) hk] at he
  apply mul_left_cancel₀ hn'.ne'
  rw [mul_zero,←integral_const_mul]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with x
  linear_combination -v x * gen_balance hn ht x

def U (N : ℕ) := (shell (width N) (N:ℝ) : Profile N)

theorem U_two (hn : 1 ≤ N) : MemLp (U N) 2 volume := shell_two hn (width_pos N)

theorem W_zero (N : ℕ) : W N 0 = U N := by simp [W,U,radiusT]

theorem U_bubble (N : ℕ) (x : Space N) : bubble N x = height N * U N x := by
  rw [←test_zero,test,add_zero,U]

theorem small_mem : small ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)

theorem kernel_row (hn : 1 ≤ N) (hv : MemLp v 2 volume) (h : kernelEq v) :
    logRowIntegral volume ((N:ℝ)/2) (U N * v) (lat N) 0 =ᶠ[𝓝 0]
      (fun t => branchB ((N:ℝ)/2) t * rowIntegral volume ((N:ℝ)/2) (U N * v) (lat N) 0 t) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  filter_upwards [small_mem] with t ht
  have hi := (U_two hn).integrable_mul hv
  have hj := (row_cool ((N:ℝ)/2) 0).integrable hi (lat_meas N) (lat_range N) ht
  have hk := (logRow_cool ((N:ℝ)/2) 0).integrable hi (lat_meas N) (lat_range N) ht
  have ha := (small_margins ht).1
  let A := (1+t)^((N:ℝ)/2)
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (show A ≠ 0 by unfold A; positivity)
  unfold logRowIntegral rowIntegral
  rw [mul_zero,←integral_const_mul,←integral_sub hk (hj.const_mul _),←integral_const_mul]
  refine Eq.trans (integral_congr_ae ?_) (h t ht)
  filter_upwards with x
  simp only [A,W,shell_split ht,logRow,branchB,E,Pi.mul_apply,U]
  field_simp
  ring
end Dot042
end
end

-- Mode
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {s t : ℝ} {F H : Profile N}

def mode (N : ℕ) (x : Space N) := U N x * lat N x

theorem mode_two (hn : 1 ≤ N) : MemLp (mode N) 2 volume := by
  apply (U_two hn).mono (((shell_meas _ _ _).mul (lat_meas N)).aestronglyMeasurable)
  filter_upwards with x
  change ‖U N x * lat N x‖ ≤ ‖U N x‖
  rw [norm_mul,Real.norm_eq_abs (lat N x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr (lat_range N x))

theorem even_deriv : HasDerivAt evenLog 0 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).const_add 1).log (by norm_num)).add
    (((hasDerivAt_id' (0:ℝ)).const_sub 1).log (by norm_num))).div_const 2
  convert h using 1
  · rfl
  norm_num

theorem kernel_deriv (p : ℝ) (hf : Integrable F) (hh : Integrable H)
    (he : logRowIntegral volume p F (lat N) 0 =ᶠ[𝓝 0] (fun s =>
      evenLog s * rowIntegral volume p F (lat N) 0 s + rowIntegral volume p H (lat N) 0 s)) :
    (∫ x, F x * lat N x) = -p*(∫ x, H x * lat N x) := by
  have h1 := mem_of_mem_nhds (integral_logFlow (p:=p) hf (lat_meas N) (lat_range N) 0)
  have h2 := mem_of_mem_nhds (integral_flow (p:=p) hf (lat_meas N) (lat_range N) 0)
  have h3 := mem_of_mem_nhds (integral_flow (p:=p) hh (lat_meas N) (lat_range N) 0)
  have h := h1.unique (((even_deriv.mul h2).add h3).congr_of_eventuallyEq he)
  simpa [evenLog,rowIntegral,logRowIntegral,row,logRow] using h

theorem mode_int (hn : 1 ≤ N) (ht : t ∈ small) :
    Integrable (fun x => U N x * W N t x * E N t x) := by
  have hi := (U_two hn).integrable_mul (U_two hn)
  have hL := (logRow_cool ((N:ℝ)/2) 0).integrable hi (lat_meas N) (lat_range N) ht
  have hR := (row_cool ((N:ℝ)/2) 0).integrable hi (lat_meas N) (lat_range N) ht
  apply ((hL.sub (hR.const_mul (evenLog t))).const_mul ((1+t)^((N:ℝ)/2))).congr
  filter_upwards with x
  simp only [Pi.sub_apply,Pi.mul_apply,W,shell_split ht,U,E,logRow]
  ring

theorem mode_kernel (hn : 1 ≤ N) : kernelEq (mode N) := by
  intro t ht
  let p := (N:ℝ)/2
  let F := U N * W N t
  let H := fun x => F x * E N t x
  have hi : Integrable F := (U_two hn).integrable_mul (shell_two hn (radiusT_pos N ht))
  have hj : Integrable H := mode_int hn ht
  have he : logRowIntegral volume p F (lat N) 0 =ᶠ[𝓝 0] (fun s =>
      evenLog s * rowIntegral volume p F (lat N) 0 s + rowIntegral volume p H (lat N) 0 s) := by
    filter_upwards [small_mem] with s hs
    have h1 := (logRow_cool p 0).integrable hi (lat_meas N) (lat_range N) hs
    have h2 := (row_cool p 0).integrable hi (lat_meas N) (lat_range N) hs
    have h3 := (row_cool p 0).integrable hj (lat_meas N) (lat_range N) hs
    have ha := (small_margins hs).1
    have h4 : Integrable (fun x => evenLog s * (F x * row p 0 s (lat N x)) +
        H x * row p 0 s (lat N x)) := (h2.const_mul _).add h3
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (rpow_pos_of_pos ha p).ne'
    unfold rowIntegral logRowIntegral
    rw [mul_zero,←integral_const_mul,←integral_add (h2.const_mul _) h3,←integral_sub h1 h4,
      ←integral_const_mul]
    refine Eq.trans (integral_congr_ae ?_) (gen_symm hn hs ht)
    filter_upwards with x
    rw [show W N s x = (1+s)^p*U N x*row p 0 s (lat N x) from shell_split hs x]
    simp only [H,F,Pi.mul_apply,logRow,E]
    ring
  have hd := kernel_deriv p hi hj he
  have h1 := (row_cool (0:ℝ) 1).integrable hi (lat_meas N) (lat_range N)
    (mem_of_mem_nhds small_mem)
  have h2 := (row_cool (0:ℝ) 1).integrable hj (lat_meas N) (lat_range N)
    (mem_of_mem_nhds small_mem)
  simp [row] at h1 h2
  have hz : (∫ x, H x*lat N x + 2/(N:ℝ)*(F x*lat N x)) = 0 := by
    rw [integral_add h2 (h1.const_mul _),integral_const_mul,hd]
    have hn' : (0:ℝ) < N := by exact_mod_cast hn
    unfold p
    field_simp
    ring
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards with x
  simp only [H,F,Pi.mul_apply,mode]
  ring
end Dot042
end
end

-- RadialPair
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {v w : Profile N}

theorem parts_test {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f u : X → ℝ} (hf : Integrable f μ) (hu : Measurable u)
    (hb : ∀ x, u x ∈ band) (hm : ∀ j : ℕ, (∫ x, f x * (u x)^j ∂μ) = 0)
    {φ : band → ℝ} (hφ : Measurable φ)
    (hi : Integrable (fun x => f x * φ (coordinate u hb x)) μ) :
    (∫ x, f x * φ (coordinate u hb x) ∂μ) = 0 := by
  let z := coordinate u hb
  have hz : Measurable z := hu.subtype_mk
  have he := congrArg (fun ν : Measure band => ∫ t, φ t ∂ν) (pushforward_parts_eq hf hu hb hm)
  have h (g : X → ℝ) (hg : Integrable g μ) :
      (∫ t, φ t ∂(μ.withDensity (fun x => ENNReal.ofReal (g x))).map z) =
        ∫ x, max (g x) 0 * φ (z x) ∂μ := by
    rw [integral_map hz.aemeasurable hφ.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal', smul_eq_mul] using
      (integral_withDensity_eq_integral_toReal_smul₀
        (f := fun x => ENNReal.ofReal (g x))
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hg.aemeasurable)
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) (fun x => φ (z x)))
  have h1 : Integrable (fun x => max (f x) 0 * φ (z x)) μ := by
    apply hi.mono (hf.aestronglyMeasurable.sup aestronglyMeasurable_const |>.mul
      (hφ.comp hz).aestronglyMeasurable)
    filter_upwards with x
    change ‖max (f x) 0 * φ (z x)‖ ≤ ‖f x * φ (z x)‖
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (by simp [Real.norm_eq_abs,abs_of_nonneg (le_max_right (f x) 0),
      le_abs_self]) (norm_nonneg _)
  have hx (x : X) : max (f x) 0 * φ (z x) - f x * φ (z x) = max (-f x) 0 * φ (z x) := by
    rcases le_total 0 (f x) with hp|hn
    · rw [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp),zero_mul,sub_self]
    · rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn),zero_mul,zero_sub,neg_mul]
  have hh := (h f hf).symm.trans (he.trans (h (fun x => -f x) hf.neg))
  have hi' : Integrable (fun x => f x * φ (z x)) μ := hi
  simp_rw [←hx] at hh
  rw [integral_sub h1 hi'] at hh
  exact sub_eq_self.mp hh.symm

def latInv (N : ℕ) (z : band) := √((1-(z:ℝ))/(1+(z:ℝ))*(width N)^2)
theorem latInv_norm (N : ℕ) (x : Space N) :
    latInv N (coordinate (lat N) (lat_range N) x) = ‖x‖ := by
  have hw := width_pos N
  have h : (1-lat N x)/(1+lat N x)*(width N)^2 = ‖x‖^2 := by
    unfold lat
    have he : 1+(1-‖x‖^2/(width N)^2)/(1+‖x‖^2/(width N)^2) =
        2/(1+‖x‖^2/(width N)^2) := by field_simp; ring
    rw [he]
    field_simp
    ring
  exact (congrArg Real.sqrt h).trans (sqrt_sq (norm_nonneg _))

theorem radial_orth (hn : 1 ≤ N) (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (hc : centered w) (hm : ∀ j : ℕ, (∫ x, (U N * v) x * (lat N x)^j) = 0) :
    dot v w = 0 := by
  obtain ⟨a,ha,he⟩ := hc
  have hA : Antitone (fun t : ℝ => a (max t 0)) :=
    fun x y h => ha (show 0 ≤ max x 0 from le_max_right x 0) (show 0 ≤ max y 0 from le_max_right y 0) (max_le_max_right _ h)
  let φ := fun z : band => a (max (latInv N z) 0) /
    (1+latInv N z ^ 2/(width N)^2)^(-(N:ℝ)/2)
  have hz : Measurable (latInv N) := by unfold latInv; fun_prop
  have hφ : Measurable φ := (hA.measurable.comp hz).div (by fun_prop)
  have h : (fun x => v x*w x) =ᵐ[volume]
      fun x => (U N * v) x * φ (coordinate (lat N) (lat_range N) x) := by
    filter_upwards [he] with x hx
    simp only [hx,φ,latInv_norm,max_eq_left (norm_nonneg x),Pi.mul_apply]
    change v x*a ‖x‖ = U N x*v x*(a ‖x‖/U N x)
    have hu : 0 < U N x := shell_pos _ _ _
    field_simp
  exact (integral_congr_ae h).trans (parts_test ((U_two hn).integrable_mul hv)
    (lat_meas N) (lat_range N) hm hφ ((hv.integrable_mul hw).congr h))
end Dot042
end
end

-- Projection
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {v w : Profile N} {t : ℝ}

theorem kernel_int (hn : 1 ≤ N) (hv : MemLp v 2 volume) (ht : t ∈ small) :
    Integrable (fun x => W N t x * v x * (E N t x + 2/(N:ℝ))) := by
  have hi := (U_two hn).integrable_mul hv
  have hL := (logRow_cool ((N:ℝ)/2) 0).integrable hi (lat_meas N) (lat_range N) ht
  have hR := (row_cool ((N:ℝ)/2) 0).integrable hi (lat_meas N) (lat_range N) ht
  apply ((hL.add (hR.const_mul (2/(N:ℝ)-evenLog t))).const_mul ((1+t)^((N:ℝ)/2))).congr
  filter_upwards with x
  simp only [Pi.add_apply,Pi.mul_apply,W,shell_split ht,U,E,logRow]
  ring

theorem kernel_project (hn : 1 ≤ N) (hv : MemLp v 2 volume) (hk : kernelEq v) (c : ℝ) :
    kernelEq (fun x => v x-c*mode N x) := by
  intro t ht
  have h := hk t ht
  have h' := mode_kernel hn t ht
  have he : (∫ x, W N t x*v x*(E N t x+2/(N:ℝ)) -
      c*(W N t x*mode N x*(E N t x+2/(N:ℝ)))) = 0 := by
    rw [integral_sub (kernel_int hn hv ht) ((kernel_int hn (mode_two hn) ht).const_mul c),
      integral_const_mul,h,h',mul_zero,sub_zero]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with x
  ring

theorem mass_zero_ae (hv : MemLp v 2 volume) (he : massL2 v = 0) : v =ᵐ[volume] 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg |v x|) (sq_int hv)).mp he
  filter_upwards [hz] with x hx
  exact abs_eq_zero.mp (sq_eq_zero_iff.mp hx)

theorem dot_project (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) (c : ℝ) :
    dot v (fun x => v x-c*w x) = dot v v - c*dot v w := by
  have h1 : Integrable (fun x => v x*v x) := hv.integrable_mul hv
  have h2 : Integrable (fun x => v x*w x) := hv.integrable_mul hw
  unfold dot
  rw [←integral_const_mul,←integral_sub h1 (h2.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem choose_project (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    ∃ c : ℝ, dot w (fun x => v x-c*w x) = 0 := by
  by_cases h : dot w w = 0
  · have hw0 := mass_zero_ae hw ((dot_self w).symm.trans h)
    refine ⟨0,?_⟩
    unfold dot
    apply integral_eq_zero_of_ae
    filter_upwards [hw0] with x hx
    simp [hx]
  let c := dot w v / dot w w
  refine ⟨c,?_⟩
  have h1 : Integrable (fun x => w x*v x) := hw.integrable_mul hv
  have h2 : Integrable (fun x => w x*w x) := hw.integrable_mul hw
  have he : dot w v - c*dot w w = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ h).symm
  unfold dot at *
  rw [←integral_const_mul,←integral_sub h1 (h2.const_mul _)] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with x
  ring
end Dot042
end
end

-- Resolution
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {v w : Profile N} {m : ℕ → ℝ} {f g d : ℕ → Profile N}

theorem zero_moments (hn : 1 ≤ N) (hw : MemLp w 2 volume)
    (hk : kernelEq w) (ho : dot (mode N) w = 0) :
    ∀ j : ℕ, (∫ x, (U N * w) x * (lat N x)^j) = 0 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  apply integral_moments_vanish (show 0 < (N:ℝ)/2 by positivity) ((U_two hn).integrable_mul hw)
    (lat_meas N) (lat_range N) (branch_analytic _) (by simp [branchB,evenLog]) (kernel_row hn hw hk)
  refine Eq.trans (integral_congr_ae ?_) ho
  filter_upwards with x
  rw [Pi.mul_apply,mode]
  ring

theorem resolution (hn : 1 ≤ N) (h : Normalized m f g d)
    (hv : MemLp v 2 volume) (hw : WeakTo d v) :
    ∃ c : ℝ, v =ᵐ[volume] fun x => c*mode N x := by
  obtain ⟨c,hc⟩ := choose_project hv (mode_two hn)
  let w := fun x => v x-c*mode N x
  have hw' : MemLp w 2 volume := hv.sub ((mode_two hn).const_mul c)
  have hm := zero_moments hn hw' (kernel_project hn hv (weak_kernel hn h hv hw) c) hc
  have hd (i) : dot w (d i) = 0 := by
    obtain ⟨t,ht,he⟩ := h.diff i
    have hF := (class_two hn h.left i).1.memLp_two
    have hG := (class_two hn h.right i).1.memLp_two
    have hdi := dot_diff hF hG hw' (show ∀ x, (2*t)*d i x=f i x-g i x from
      fun x => by linarith [he x])
    rw [dot_symm (f i),dot_symm (g i),radial_orth hn hw' hF (h.left i).2.2.2.1 hm,
      radial_orth hn hw' hG (h.right i).2.2.2.1 hm,sub_zero] at hdi
    rw [dot_symm]
    exact (mul_eq_zero.mp hdi).resolve_left (by positivity)
  have he : dot w v = 0 := tendsto_nhds_unique (hw w hw') (tendsto_const_nhds.congr fun i => (hd i).symm)
  have h0 : massL2 w = 0 := by
    have h1 : Integrable (fun x => w x*v x) := hw'.integrable_mul hv
    have h2 : Integrable (fun x => w x*mode N x) := hw'.integrable_mul (mode_two hn)
    have h3 : dot w v - c*dot w (mode N) = 0 := by
      rw [he,dot_symm w (mode N),show dot (mode N) w = 0 from hc,mul_zero,sub_zero]
    unfold dot at h3
    rw [←integral_const_mul,←integral_sub h1 (h2.const_mul _)] at h3
    rw [←dot_self]
    refine Eq.trans (integral_congr_ae ?_) h3
    filter_upwards with x
    unfold w
    ring
  refine ⟨c,?_⟩
  filter_upwards [mass_zero_ae hw' h0] with x hx
  exact sub_eq_zero.mp hx
end Dot042
end
end
