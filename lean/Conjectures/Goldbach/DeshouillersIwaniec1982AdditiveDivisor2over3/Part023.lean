import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part022
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part014

section
namespace DiAdditiveResearch.Arithmetic
open Finset Complex MeasureTheory
open Set hiding Icc Ico Ioo
noncomputable section

/-- Sampling a fixed compact window on any integral scale costs a bounded
amount of total variation, even when the last modulus cuts the window. -/
theorem modulus_sample_variation (F : ℝ → ℂ) (A L : ℕ) (hA : 1 ≤ A) {D : ℝ} (hD : 0 ≤ D)
    (ho : ∀ t ∉ Set.Ioo (1/2:ℝ) (3/2), F t = 0)
    (hs : ∀ t ∈ Set.Icc (1/4:ℝ) 3, ‖F t‖ ≤ D)
    (hd : ∀ t ∈ Set.Icc (1/4:ℝ) 3, DifferentiableAt ℝ F t ∧ ‖deriv F t‖ ≤ D) :
    ‖F ((L:ℝ)/A)‖ + ∑ a ∈ Ico 1 L, ‖F (((a+1:ℕ):ℝ)/A)-F ((a:ℝ)/A)‖ ≤ 3*D := by
  have hA' : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hA0 : (0:ℝ) < A := by linarith
  have term (t : ℝ) : ‖F t‖ ≤ D := by
    by_cases h : t ∈ Set.Ioo (1/2:ℝ) (3/2)
    · exact hs t ⟨by linarith [h.1],by linarith [h.2]⟩
    · simpa only [ho t h,norm_zero] using hD
  let diff (a : ℕ) := ‖F (((a+1:ℕ):ℝ)/A)-F ((a:ℝ)/A)‖
  have high (a : ℕ) (ha : 2*A ≤ a) : diff a = 0 := by
    have hh : (2:ℝ)*A ≤ a := by exact_mod_cast ha
    have hs : 2 ≤ (a:ℝ)/A := (le_div_iff₀ hA0).mpr hh
    have hs' : 2 ≤ ((a+1:ℕ):ℝ)/A := hs.trans (div_le_div_of_nonneg_right (by push_cast;linarith) hA0.le)
    have hoff (u : ℝ) (hu : 2 ≤ u) : F u = 0 := ho u (fun h => (by linarith [h.2] : False))
    simp only [diff,hoff _ hs',hoff _ hs,sub_self,norm_zero]
  have each (a : ℕ) (ha : 1 ≤ a) (ht : a < 2*A) : diff a ≤ D/(A:ℝ) := by
    have hp : (1:ℝ) ≤ a := by exact_mod_cast ha
    have ht' : (a:ℝ) < 2*A := by exact_mod_cast ht
    by_cases h : 1/4 ≤ (a:ℝ)/A
    · have yl : (a:ℝ)/A ∈ Set.Icc (1/4:ℝ) 3 := ⟨h,(div_le_iff₀ hA0).mpr (by linarith)⟩
      have yr : ((a+1:ℕ):ℝ)/A ∈ Set.Icc (1/4:ℝ) 3 := by
        push_cast; exact ⟨h.trans (div_le_div_of_nonneg_right (by linarith) hA0.le),(div_le_iff₀ hA0).mpr (by linarith)⟩
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hd t ht).1)
        (fun t ht => (hd t ht).2) (convex_Icc (1/4:ℝ) 3) yl yr
      have he : (((a+1:ℕ):ℝ)/A)-(a:ℝ)/A = 1/(A:ℝ) := by push_cast; ring
      simpa only [diff,he,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(A:ℝ)),mul_one_div] using hlip
    · have left : (a:ℝ)/A ≤ 1/2 := by linarith
      have ha' := (div_lt_iff₀ hA0).mp (lt_of_not_ge h)
      have right : ((a+1:ℕ):ℝ)/A ≤ 1/2 := by push_cast; apply (div_le_iff₀ hA0).mpr; linarith
      simp only [diff, ho _ (fun h => not_lt_of_ge right h.1), ho _ (fun h => not_lt_of_ge left h.1),sub_self,norm_zero]
      exact div_nonneg hD hA0.le
  let S := (Ico 1 L).filter (fun a => a < 2*A)
  have hh : ∑ a ∈ Ico 1 L, diff a = ∑ a ∈ S, diff a := by
    symm
    exact sum_subset (filter_subset ..) (fun a ha h => high a (le_of_not_gt (fun he => h (mem_filter.mpr ⟨ha,he⟩))))
  have hc : S.card ≤ 2*A := by
    apply (card_le_card (t:=range (2*A)) ?_).trans_eq (card_range _)
    exact fun a ha => mem_range.mpr (mem_filter.mp ha).2
  change ‖F ((L:ℝ)/A)‖ + ∑ a ∈ Ico 1 L, diff a ≤ _
  rw [hh]
  have hb : ∑ a ∈ S, diff a ≤ ∑ _a ∈ S, D/(A:ℝ) := sum_le_sum
    (fun a h => each a (mem_Ico.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
  simp only [sum_const,nsmul_eq_mul] at hb
  have hc' : (S.card:ℝ) ≤ 2*A := by exact_mod_cast hc
  have hmul := mul_le_mul_of_nonneg_right hc' (div_nonneg hD hA0.le)
  rw [show 2*(A:ℝ)*(D/A)=2*D by field_simp] at hmul
  linarith only [term ((L:ℝ)/A),hb,hmul]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary Filter
open scoped ContDiff Topology
noncomputable section

theorem unmodulated_log_budget {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L ∈ Icc (-8:ℝ) 8, ∀ t ∈ Icc (1/4:ℝ) 3,
      ‖logWindow radialTest f L t‖ ≤ C ∧ ‖deriv (logWindow radialTest f L) t‖ ≤ C := by
  let K := Icc (-8:ℝ) 8 ×ˢ Icc (1/4:ℝ) 3
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hp := logWindow_joint radialTest_smooth radialTest_support hf
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hp.continuous.continuousOn
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (joint_y_deriv hp).continuous.continuousOn
  refine ⟨max 0 (max B D),le_max_left ..,?_⟩
  intro L hL t ht
  have H : (L,t) ∈ K := ⟨hL,ht⟩
  exact ⟨(hB _ H).trans ((le_max_left ..).trans (le_max_right ..)),
    (hD _ H).trans ((le_max_right ..).trans (le_max_right ..))⟩

def modulusProfile (f : ℝ → ℝ) (L v t : ℝ) := logWindow radialTest f L t * eC (v/t)

theorem reciprocal_wave_deriv (v : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => eC (v/u)) ((2*(Real.pi:ℂ)*I)*((-(v/t^2):ℝ):ℂ)*eC (v/t)) t := by
  have d : HasDerivAt (fun u : ℝ => v/u) (-(v/t^2)) t := by
    have h := (hasDerivAt_const t v).div (hasDerivAt_id t) ht.ne'
    change HasDerivAt (fun u : ℝ => v/u) ((0*t-v*1)/t^2) t at h
    simpa only [zero_mul,mul_one,zero_sub,neg_div] using h
  have w := ((d.ofReal_comp.const_mul (2*(Real.pi:ℂ))).mul_const I).cexp
  convert w using 1 <;> unfold eC <;> ring

theorem modulus_profile_variation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ ({w0,deriv w0} : Set (ℝ → ℝ)), ∀ (L v : ℝ) (A N : ℕ), 1 ≤ A →
      ‖modulusProfile f L v ((N:ℝ)/A)‖ +
        ∑ a ∈ Finset.Ico 1 N, ‖modulusProfile f L v (((a+1:ℕ):ℝ)/A)-modulusProfile f L v ((a:ℝ)/A)‖
      ≤ C*(1+|v|) := by
  have hD := (contDiff_infty_iff_deriv.mp w0_contDiff).2
  obtain ⟨U,hU,HU⟩ := unmodulated_log_budget w0_contDiff
  obtain ⟨V,hV,HV⟩ := unmodulated_log_budget hD
  let K := U+V
  have hK : 0 ≤ K := add_nonneg hU hV
  let B := K*(1+32*Real.pi)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨3*B,by positivity,?_⟩
  intro f hf L v A N hA
  have smooth : ContDiff ℝ ∞ f := by
    rcases hf with h|h
    · exact h ▸ w0_contDiff
    · change f = deriv w0 at h
      exact h ▸ hD
  have hprofile := (logWindow_joint radialTest_smooth radialTest_support smooth).comp
    (f:=fun t:ℝ => (L,t)) (contDiff_const.prodMk contDiff_id)
  have hc : logWindow radialTest f L = logWindow radialTest f (clipShift L) := by
    rcases hf with he | he
    · subst f
      exact logWindow_clip radialTest_support (fun t ht => w0_eq_one_of_le (by linarith))
        (fun t ht => w0_eq_zero_of_ge ht) L
    · change f = deriv w0 at he
      subst f
      exact logWindow_clip radialTest_support
        (fun t ht => deriv_w0_off (by rw [abs_of_nonpos (by linarith)]; linarith))
        (fun t ht => deriv_w0_off (by rw [abs_of_nonneg (by linarith)]; linarith)) L
  have ctrl (t : ℝ) (ht : t ∈ Icc (1/4:ℝ) 3) :
      ‖logWindow radialTest f L t‖ ≤ K ∧ ‖deriv (logWindow radialTest f L) t‖ ≤ K := by
    rw [hc]
    rcases hf with he | he
    · subst f
      obtain ⟨hb,hd⟩ := HU _ (clipShift_mem L) t ht
      exact ⟨by dsimp [K];linarith,by dsimp [K];linarith⟩
    · change f = deriv w0 at he
      subst f
      obtain ⟨hb,hd⟩ := HV _ (clipShift_mem L) t ht
      exact ⟨by dsimp [K];linarith,by dsimp [K];linarith⟩
  have hBD : K ≤ B*(1+|v|) := by
    dsimp only [B]
    nlinarith only [mul_nonneg hK Real.pi_pos.le,mul_nonneg hK (abs_nonneg v),
      mul_nonneg (mul_nonneg hK Real.pi_pos.le) (abs_nonneg v)]
  rw [mul_assoc]
  apply modulus_sample_variation _ A N hA (by positivity)
  · intro t ht
    simp [modulusProfile,logWindow,radialTest,radialWindow_support t ht]
  · intro t ht
    simpa only [modulusProfile,norm_mul,norm_eC,mul_one] using (ctrl t ht).1.trans hBD
  · intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hsm : DifferentiableAt ℝ (logWindow radialTest f L) t := hprofile.differentiable (by decide) t
    have hd := hsm.hasDerivAt.mul (reciprocal_wave_deriv v ht0)
    refine ⟨hd.differentiableAt,?_⟩
    change ‖deriv (logWindow radialTest f L * (fun u : ℝ => eC (v/u))) t‖ ≤ _
    rw [hd.deriv]
    refine (norm_add_le ..).trans ?_
    simp only [norm_mul,norm_eC,mul_one,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,abs_neg,abs_div,abs_of_nonneg (sq_nonneg t),Complex.norm_ofNat]
    have hs : |v|/t^2 ≤ 16*|v| := by
      apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
      have ht2 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/4) ht.1
      nlinarith only [mul_nonneg (abs_nonneg v) (show 0 ≤ 16*t^2-1 by nlinarith only [ht2])]
    have w := ctrl t ht
    have prod := mul_le_mul w.1 (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*Real.pi))
      (by positivity) (by positivity : 0 ≤ K)
    dsimp only [B]
    nlinarith only [w.2,prod,mul_nonneg hK (abs_nonneg v),mul_nonneg hK Real.pi_pos.le]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex
noncomputable section

theorem normalized_slope_separation {α β : ℝ} (hm : max |α| |β| = 1)
    (h : α*β ≤ 0 ∨ 16*|α| ≤ |β| ∨ 9*|β| ≤ |α|) :
    ∀ t ∈ Icc (1/2:ℝ) (3/2), 1/128 ≤ |β-α/t^2| := by
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have ht2 := sq_pos_of_pos ht0
  have hmin : (1/4:ℝ) ≤ t^2 := by nlinarith [sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) ht0.le |>.mpr ht.1]
  have hmax : t^2 ≤ 9/4 := by nlinarith [sq_le_sq₀ ht0.le (by norm_num : (0:ℝ) ≤ 3/2) |>.mpr ht.2]
  have hα := (le_max_left |α| |β|).trans_eq hm
  have hβ := (le_max_right |α| |β|).trans_eq hm
  have hunit : |α| = 1 ∨ |β| = 1 := by
    rcases le_total |α| |β| with h | h
    · exact Or.inr ((max_eq_right h).symm.trans hm)
    · exact Or.inl ((max_eq_left h).symm.trans hm)
  have hlo : |α| * 4/9 ≤ |α/t^2| := by
    rw [abs_div,abs_of_pos ht2,le_div_iff₀ ht2]
    nlinarith [mul_nonneg (abs_nonneg α) (sub_nonneg.mpr hmax)]
  have hhi : |α/t^2| ≤ 4*|α| := by
    rw [abs_div,abs_of_pos ht2,div_le_iff₀ ht2]
    nlinarith [mul_nonneg (abs_nonneg α) (sub_nonneg.mpr hmin)]
  rcases h with hs | hs | hs
  · have he : |β-α/t^2| = |β| + |α/t^2| := by
      rcases le_or_gt α 0 with ha | ha
      · rcases le_or_gt β 0 with hb | hb
        · have hzero : α*β = 0 := le_antisymm hs (mul_nonneg_of_nonpos_of_nonpos ha hb)
          rcases mul_eq_zero.mp hzero with hz | hz <;> simp [hz]
        · rw [abs_of_nonneg hb.le,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha ht2.le),
              abs_of_nonneg (sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg ha ht2.le).trans hb.le))]
          ring
      · have hb : β ≤ 0 := le_of_not_gt (fun hh => (not_lt_of_ge hs) (mul_pos ha hh))
        have hy := div_nonneg ha.le ht2.le
        rw [abs_of_nonpos hb,abs_of_nonneg hy,abs_of_nonpos (sub_nonpos.mpr (hb.trans hy))]
        ring
    rw [he]
    rcases hunit with H | H <;> linarith [abs_nonneg β,abs_nonneg (α/t^2)]
  · have hb : |β| = 1 := hunit.resolve_left (by intro H; linarith)
    have hh := abs_sub_abs_le_abs_sub β (α/t^2)
    linarith
  · have ha : |α| = 1 := hunit.resolve_right (by intro H; linarith)
    have hh := abs_sub_abs_le_abs_sub (α/t^2) β
    rw [abs_sub_comm (α/t^2) β] at hh
    linarith

theorem physical_slope_separation {U B : ℝ} (hz : 0 < max |U| |B|)
    (h : U*B ≤ 0 ∨ 16*|U| ≤ |B| ∨ 9*|B| ≤ |U|) :
    let Z := max |U| |B|
    |U/Z| ≤ 1 ∧ |B/Z| ≤ 1 ∧ ∀ t ∈ Icc (1/2:ℝ) (3/2), 1/128 ≤ |B/Z-(U/Z)/t^2| := by
  let Z := max |U| |B|
  have hu : |U/Z| = |U|/Z := by rw [abs_div,abs_of_pos hz]
  have hb : |B/Z| = |B|/Z := by rw [abs_div,abs_of_pos hz]
  have he : max |U/Z| |B/Z| = 1 := by
    rw [hu,hb,max_div_div_right hz.le]
    exact div_self hz.ne'
  refine ⟨(le_max_left ..).trans_eq he,(le_max_right ..).trans_eq he,normalized_slope_separation he ?_⟩
  rcases h with h | h | h
  · exact Or.inl (by rw [div_mul_div_comm]; exact div_nonpos_of_nonpos_of_nonneg h (by positivity))
  · exact Or.inr (Or.inl (by rw [hu,hb,← mul_div_assoc]; exact div_le_div_of_nonneg_right h hz.le))
  · exact Or.inr (Or.inr (by rw [hu,hb,← mul_div_assoc]; exact div_le_div_of_nonneg_right h hz.le))
end
end DiAdditiveResearch.Arithmetic
end
