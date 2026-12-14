import Conjectures.Tfc.Tf015.AngularProfiles
import Conjectures.Tfc.Tf039.AlphaZeroPolar

-- At exponent N/2 the TF016Angular differential system from Tf015
-- gives r*(G-r*F)' = -(N-1)*(G-r*F).  This includes dimension one.
open MeasureTheory Filter Set Metric TfcTf000 TfcTf000.AlphaZero TF016Angular
open scoped RealInnerProductSpace ENNReal
namespace TF44

private theorem poissonAngular {N : ℕ} (hn : 1 ≤ N) {e : X N} (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    F e (N/2) r = sphereCoefficient N / (1-r^2) := by
  let f := F e ((N:ℝ)/2)
  let g := G e ((N:ℝ)/2)
  let d := fun t => g t - t * f t
  have sys (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      AngularLaw N (N/2) f g t :=
    actual_system he (by rw [abs_of_nonneg ht.1]; exact ht.2) _
  have ds (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ∃ u, HasDerivAt d u t ∧ t*u = -((N:ℝ)-1)*d t := by
    obtain ⟨u,v,hu,hv,_,h⟩ := sys t ht
    refine ⟨_,hv.sub ((hasDerivAt_id' t).mul hu),?_⟩
    unfold d
    linarith only [h]
  have hdec : AntitoneOn (fun t => d t ^ 2) (Ico (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · intro t ht
      obtain ⟨_,hd,_⟩ := ds t ht
      exact (hd.pow 2).continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,hd,_⟩ := ds t (interior_subset ht)
      exact (hd.pow 2).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨u,hd,hu⟩ := ds t (interior_subset ht)
      rw [interior_Ico] at ht
      erw [(hd.pow 2).deriv]
      norm_num
      apply nonpos_of_mul_nonpos_right _ ht.1
      have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
      nlinarith only [congrArg (fun x : ℝ => x * d t) hu,
        mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg (d t))]
  have hgf (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : g t = t * f t := by
    have h := hdec (show 0 ∈ Ico (0:ℝ) 1 from ⟨le_rfl,one_pos⟩) ht ht.1
    have hz : d 0 = 0 := by simp [d,g,G_zero]
    change d t ^ 2 ≤ d 0 ^ 2 at h
    rw [hz] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (h.trans_eq (by norm_num)) (sq_nonneg _)))
  let k := fun t => (1-t^2)*f t
  have dk (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt k 0 t := by
    obtain ⟨u,v,hu,_,h,_⟩ := sys t ht
    rw [hgf t ht] at h
    have hh := (((hasDerivAt_id' t).pow 2).const_sub 1).mul hu
    convert hh using 1
    norm_num
    linarith only [h]
  have hsub : Icc 0 r ⊆ Ico (0:ℝ) 1 := fun _ ht => ⟨ht.1,ht.2.trans_lt hr'⟩
  obtain ⟨_,_,h⟩ := exists_hasDerivAt_eq_slope k (fun _ => 0) hr
    (fun t ht => (dk t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => dk t (hsub (Ioo_subset_Icc_self ht)))
  have h0 : k 0 = sphereCoefficient N := by
    simp only [k,f,F_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,one_mul]
    rw [σ,Measure.toSphere_real_apply_univ,sphereCoefficient_eq_dimension_ballVolume hn]
    simp [X,lebesgue]
  rw [sub_zero,h0] at h
  have h1 := sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right hr.ne')
  rw [eq_div_iff (by nlinarith : 1-r^2 ≠ 0),mul_comm]
  exact h1

private theorem poissonScale {N : ℕ} {x : Space N} {r : ℝ}
    (hx : 0 < ‖x‖) (hr : 0 < r) (θ : S N) :
    ‖x - r • (θ : Space N)‖^2 = (max ‖x‖ r)^2 *
      den (min ‖x‖ r / max ‖x‖ r) (cosine (‖x‖⁻¹ • x) θ) := by
  rw [norm_sub_sq_real,norm_smul,unit,Real.norm_eq_abs,mul_one,sq_abs,
    real_inner_smul_right,den,cosine,real_inner_smul_left]
  rcases le_total ‖x‖ r with h|h
  · rw [min_eq_left h,max_eq_right h]
    field_simp
    ring
  · rw [max_eq_left h,min_eq_right h]
    field_simp

theorem poisson {N : ℕ} (hN : 1 ≤ N) {x : Space N} {r : ℝ}
    (hx : 0 < ‖x‖) (hr : 0 < r) (hne : ‖x‖ ≠ r) :
    (∫⁻ θ : sphere (0:Space N) 1, ENNReal.ofReal (‖x - r • θ.val‖^(-(N:ℝ)))
      ∂(volume : Measure (Space N)).toSphere) =
      ENNReal.ofReal (sphereCoefficient N * (max ‖x‖ r)^(-(N:ℝ)) /
        (1 - (min ‖x‖ r / max ‖x‖ r)^2)) := by
  let e := ‖x‖⁻¹ • x
  let a := max ‖x‖ r
  let t := min ‖x‖ r / a
  have ha : 0 < a := hx.trans_le (le_max_left _ _)
  have ht : 0 < t := div_pos (lt_min hx hr) ha
  have ht' : t < 1 := (div_lt_one ha).mpr (by
    rcases hne.lt_or_gt with h|h
    · exact lt_of_le_of_lt (min_le_left _ _) (h.trans_le (le_max_right _ _))
    · exact lt_of_le_of_lt (min_le_right _ _) (h.trans_le (le_max_left _ _)))
  have hunit : ‖e‖ = 1 := by
    rw [show e = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']
  have hpow (z : ℝ) (hz : 0 ≤ z) : (z^2)^(-((N:ℝ)/2)) = z^(-(N:ℝ)) := by
    rw [← Real.rpow_natCast_mul hz]
    congr 1
    push_cast
    ring
  have heq (θ : S N) : ‖x - r • (θ : Space N)‖^(-(N:ℝ)) =
      a^(-(N:ℝ)) * den t (cosine e θ)^(-((N:ℝ)/2)) := by
    rw [← hpow _ (norm_nonneg _),poissonScale hx hr,
      Real.mul_rpow (sq_nonneg _) (den_pos hunit (by rwa [abs_of_pos ht]) θ).le,hpow _ ha.le]
  change (∫⁻ θ : S N, ENNReal.ofReal (‖x - r • θ.val‖^(-(N:ℝ))) ∂σ N) = _
  simp_rw [heq]
  have hcts := power_cont hunit (by rwa [abs_of_pos ht] : |t| < 1) (-((N:ℝ)/2))
  have hi := (integrable_sphere hcts).const_mul (a^(-(N:ℝ)))
  have hpos : ∀ᵐ θ ∂σ N, 0 ≤ a^(-(N:ℝ)) * den t (cosine e θ)^(-((N:ℝ)/2)) :=
    Eventually.of_forall fun θ => mul_nonneg (Real.rpow_nonneg ha.le _)
      (Real.rpow_nonneg (den_pos hunit (by rwa [abs_of_pos ht]) θ).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos,integral_const_mul]
  change ENNReal.ofReal (a^(-(N:ℝ)) * F e (N/2) t) = ENNReal.ofReal (sphereCoefficient N * a^(-(N:ℝ))/(1-t^2))
  rw [poissonAngular hN hunit ht ht',mul_div_assoc',mul_comm]

theorem poissonReal {N : ℕ} (hN : 1 ≤ N) {x : Space N} {r : ℝ}
    (hr : 0 < r) (hne : ‖x‖ ≠ r) :
    (∫ θ : sphere (0:Space N) 1, ‖x - r • θ.val‖^(-(N:ℝ))
      ∂(volume : Measure (Space N)).toSphere) =
      sphereCoefficient N * (max ‖x‖ r)^(-(N:ℝ)) /
        (1 - (min ‖x‖ r / max ‖x‖ r)^2) := by
  by_cases hx : x = 0
  · subst x
    change (∫ θ : S N, ‖(0:Space N) - r • θ.val‖^(-(N:ℝ)) ∂σ N) = _
    have hσ : (σ N).real univ = sphereCoefficient N := by
      rw [σ,Measure.toSphere_real_apply_univ,sphereCoefficient_eq_dimension_ballVolume hN]
      simp [X,lebesgue]
    simp only [zero_sub,norm_neg,norm_smul,unit,Real.norm_eq_abs,abs_of_pos hr,mul_one,
      integral_const,smul_eq_mul,hσ,norm_zero,max_eq_right hr.le,min_eq_left hr.le,
      zero_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,div_one]
  have hp := norm_pos_iff.mpr hx
  have hn (θ : S N) : 0 < ‖x - r • θ.val‖ := by
    rw [norm_pos_iff,sub_ne_zero]
    intro h
    exact hne (by rw [h,norm_smul,unit,Real.norm_eq_abs,abs_of_pos hr,mul_one])
  have hc : Continuous (fun θ : S N => ‖x - r • θ.val‖^(-(N:ℝ))) :=
    (show Continuous (fun θ : S N => ‖x - r • θ.val‖) by fun_prop).rpow_const
      (fun θ => Or.inl (hn θ).ne')
  have hh := poisson hN hp hr hne
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun θ => Real.rpow_nonneg (hn θ).le _)
    hc.aestronglyMeasurable, hh, ENNReal.toReal_ofReal]
  have ht : min ‖x‖ r / max ‖x‖ r < 1 := (div_lt_one (hp.trans_le (le_max_left _ _))).mpr (by
    rcases hne.lt_or_gt with h|h
    · exact lt_of_le_of_lt (min_le_left _ _) (h.trans_le (le_max_right _ _))
    · exact lt_of_le_of_lt (min_le_right _ _) (h.trans_le (le_max_left _ _)))
  have ht' := div_pos (lt_min hp hr) (hp.trans_le (le_max_left ‖x‖ r))
  exact div_nonneg (mul_nonneg (sphereCoefficient_pos hN).le
    (Real.rpow_nonneg (le_max_of_le_left hp.le) _)) (by nlinarith)

end TF44
