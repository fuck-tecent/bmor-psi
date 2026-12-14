import Conjectures.Tfc.Tf042.CriticalValue

-- Finish
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 Tf042Selection.Height041
noncomputable section
namespace Dot042

def Concentration (N : ℕ) : Prop :=
  ∀ (m : ℕ → ℝ) (f : ℕ → Profile N), Tendsto m atTop (𝓝 2) →
    (∀ j, 3/2 ≤ m j ∧ m j < 2 ∧ maxer (offset N) (m j) (f j)) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ Dot042.strong volume 2 (f ∘ s) (bubble N)

theorem limit_of_concentration {N : ℕ} (hn : 1 ≤ N) (hc : Concentration N) : Limit N := by
  intro m f hm hf
  refine ⟨value_limit hn hm hf,?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨s,_,hs⟩ := hc (m ∘ ns) (f ∘ ns) (hm.comp hns) (fun j => hf _)
  exact ⟨s,hs⟩

theorem endgame (hu : ∀ N, 1 ≤ N → NearUnique N)
    (hc : ∀ N, 1 ≤ N → Concentration N) : Frozen042 :=
  assemble hu (fun N hn => limit_of_concentration hn (hc N hn))

end Dot042
end
end

-- Deficit
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033
noncomputable section
namespace Dot042
variable {N : ℕ} {m s : ℝ} {f : Profile N}

theorem chord (hn : 1 ≤ N) (hf : DensityClass N m f) (hi : FiniteNearForm f)
    (hm : 0 < m) (hs : m < s) (hu : s < 2) :
    criticalForm f ≤ threshold N + 2/(N:ℝ) * (log (localLq s f) / (2-s)) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hs0 := hm.trans hs
  have hp : 1 < 2/s := (one_lt_div hs0).mpr hu
  have he : 2/(2/s) = s := by field_simp
  obtain ⟨hI,hpos,_⟩ := between_mass hf hm hs hu
  have hraw : Raw (2/s) f := by
    refine ⟨hf.nonnegative, ?_, hf.memLp_two, ?_, ?_, hi⟩
    · rw [he]
      apply (integrable_norm_rpow_iff hf.memLp_two.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top).mp
      simp_rw [ENNReal.toReal_ofReal hs0.le, Real.norm_eq_abs]
      exact hI
    · rw [he]
      exact hpos
    · rw [hf.moment_two]
      norm_num
  obtain ⟨hclass,hnear,hval⟩ := hraw.gauge hn hp
  have hc := critical_upper hn hp hclass hnear
  rw [hval, hf.moment_two, div_one, log_one, he, zero_sub] at hc
  have hcoef : -(2/s*log (localLq s f))/((N:ℝ)*(2/s-1)) =
      -(2/(N:ℝ)*(log (localLq s f)/(2-s))) := by
    rw [show 2/s-1 = (2-s)/s by field_simp]
    field_simp
  rw [hcoef] at hc
  linarith

theorem moment_gap (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hs : m < s) (hs' : s < 2) :
    1 - localLq s f ≤ (2-s)/(2-m)*log (moment N m) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hm0 := zero_lt_one.trans hm
  have hp : 1 < 2/m := (one_lt_div hm0).mpr hu
  have hg : IsGlobalMaximizer N m f := by
    rw [← show 2/(2/m) = m by field_simp] at hf ⊢
    exact ((maxer_iff hn hp _).mp hf).1
  have hc := chord hn hg.1 hg.2.1 hm0 hs hs'
  have hl := bubble_comparison hn hm hu hf
  rw [lower, bubble_value hn, literalJ_eq hn _ hg.2.1 hg.1.moment_two, offset_eq hn,
    sub_self, add_zero] at hl
  have h : log (moment N m)/(m-2) ≤ log (localLq s f)/(2-s) :=
    le_of_mul_le_mul_left (le_of_add_le_add_left (hl.trans hc)) (by positivity : (0:ℝ) < 2/N)
  rw [show m-2 = -(2-m) by ring, div_neg, le_div_iff₀ (sub_pos.mpr hs')] at h
  have hlog := log_le_sub_one_of_pos (show 0 < localLq s f from
    (between_mass hg.1 hm0 hs hs').2.1)
  simp only [div_eq_mul_inv] at h ⊢
  linarith

theorem hellinger_gap (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) :
    Integrable (fun x => (|f x| - |f x|^(m/2))^2) ∧
    (∫ x, (|f x| - |f x|^(m/2))^2) ≤ log (moment N m) := by
  let s := 1+m/2
  have hs : m < s := by unfold s; linarith
  have hs' : s < 2 := by unfold s; linarith
  have hg := moment_gap hn hm hu hf hs hs'
  rw [show (2-s)/(2-m) = 1/2 by
    rw [div_eq_iff (sub_pos.mpr hu).ne']; unfold s; ring] at hg
  have hm0 := zero_lt_one.trans hm
  have hp : 1 < 2/m := (one_lt_div hm0).mpr hu
  have hd : DensityClass N m f := by
    rw [← show 2/(2/m) = m by field_simp] at hf ⊢
    exact ((maxer_iff hn hp _).mp hf).1.1
  have hi : Integrable (absPow s f) := (between_mass hd hm0 hs hs').1
  have hm' := finite_power_integrable hm0 hd.memLp_m
  have h2 : Integrable (fun x => |f x|^2) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hd.moment_two)
  have he : (fun x => (|f x| - |f x|^(m/2))^2) =
      fun x => |f x|^2 + absPow m f x - 2 * absPow s f x := by
    funext x
    unfold absPow s
    rw [sub_sq, half_square (abs_nonneg _), rpow_add' (abs_nonneg _) (by linarith), rpow_one]
    ring
  rw [he]
  have hsum : Integrable (fun x => |f x|^2 + absPow m f x) := h2.add hm'
  refine ⟨hsum.sub (hi.const_mul 2),?_⟩
  rw [integral_sub hsum (hi.const_mul 2), integral_add h2 hm', integral_const_mul,
    show (∫ x, |f x|^2) = 1 from hd.moment_two, show (∫ x, absPow m f x) = 1 from hd.moment_m]
  change 1+1-2*localLq s f ≤ _
  linarith
end Dot042
end
end

-- Compact
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033
noncomputable section
namespace Dot042
variable {N : ℕ} {m : ℕ → ℝ} {f : ℕ → Profile N}

def Family (m : ℕ → ℝ) (f : ℕ → Profile N) : Prop :=
  ∀ i, 3/2 ≤ m i ∧ m i < 2 ∧ maxer (offset N) (m i) (f i)

theorem class_two (hn : 1 ≤ N) (hf : Family m f) (i : ℕ) :
    DensityClass N 2 (f i) ∧ CenteredRadial (f i) := by
  have ha := (hf i).2.2.1
  have hn' : NonnegativeAE (f i) := ha.2.1
  have hmass : massL2 (f i) = 1 := ha.2.2.2
  have hi : Integrable (fun x => (f i x)^2) := by
    simp_rw [← sq_abs (f i _)]
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hmass)
  have hl := (memLp_two_iff_integrable_sq ha.1.aestronglyMeasurable).mpr hi
  refine ⟨⟨hn', ?_, hl, ?_, hmass⟩, centered_to_radial hn (hf i).2.2.2.1 hn'⟩
  · rw [ENNReal.ofReal_ofNat]
    exact hl
  · unfold localLq absPow
    simp_rw [rpow_two]
    exact hmass

theorem extract (hn : 1 ≤ N) (hf : Family m f) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : Profile N, CenteredRadial g ∧
      NonnegativeAE g ∧ MemLp g 2 volume ∧ massL2 g ≤ 1 ∧
      ∀ᵐ x, Tendsto (fun i => f (σ i) x) atTop (𝓝 (g x)) := by
  obtain ⟨σ,hs,g,hg,hp,_,ht,_,_,h2,hle⟩ :=
    centered_density_sequence_ae_subsequence hn (by norm_num : (0:ℝ) < 2)
      (fun i => (class_two hn hf i).1) (fun i => (class_two hn hf i).2)
  exact ⟨σ,hs,g,hg,hp,h2,hle,ht⟩

theorem strong_of_point (hn : 1 ≤ N) (hf : Family m f)
    (he : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (bubble N x))) :
    Dot042.strong volume 2 f (bubble N) := by
  have hi := moving_ae (m:= fun _ => 2) (f:=f) hn tendsto_const_nhds (fun _ => by norm_num)
    (fun i => (class_two hn hf i).1.nonnegative) (fun i => (class_two hn hf i).1.moment_m) he
  refine eLpNorm_tendsto_zero_of_power_error (N:=N) (w:=fun i => f i - bubble N)
    (by norm_num : (0:ℝ)<2) ?_ hi
  filter_upwards with i
  rw [ENNReal.ofReal_ofNat]
  exact (class_two hn hf i).1.memLp_two.sub (bubble_l2 N hn)

def Identify (N : ℕ) : Prop :=
  ∀ (m : ℕ → ℝ) (f : ℕ → Profile N) (g : Profile N),
    Tendsto m atTop (𝓝 2) → Family m f → CenteredRadial g →
    NonnegativeAE g → MemLp g 2 volume → massL2 g ≤ 1 →
    (∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) → g =ᵐ[volume] bubble N

theorem concentration_of_identify (hn : 1 ≤ N) (h : Identify N) : Concentration N := by
  intro m f hm hf
  obtain ⟨σ,hs,g,hg,hp,h2,hle,ht⟩ := extract hn hf
  have hf' : Family (m ∘ σ) (f ∘ σ) := fun i => hf (σ i)
  have he := h _ _ _ (hm.comp hs.tendsto_atTop) hf' hg hp h2 hle ht
  refine ⟨σ,hs,strong_of_point hn hf' ?_⟩
  filter_upwards [he,ht] with x hx hh
  rwa [← hx]

theorem reduction (hu : ∀ N, 1 ≤ N → NearUnique N)
    (hi : ∀ N, 1 ≤ N → Identify N) : Frozen042 :=
  endgame hu (fun N hn => concentration_of_identify hn (hi N hn))
end Dot042
end
end

-- Quad
section
open Real MeasureTheory Filter Topology Set
noncomputable section
namespace Dot042

theorem exp_error (x : ℝ) : exp x ≤ 1 + x + x^2 * (exp x+1) := by
  have h : exp x - 1 ≤ x * exp x := by
    have hl := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add, neg_add_cancel, exp_zero] at hl
    linarith
  have h' : exp x - 1 - x ≤ x * (exp x - 1) := by linarith
  rcases le_total 0 x with hx|hx
  · nlinarith only [h', mul_le_mul_of_nonneg_left h hx, sq_nonneg x]
  · nlinarith only [h', mul_le_mul_of_nonpos_left (add_one_le_exp x) hx,
      mul_nonneg (sq_nonneg x) (exp_pos x).le]

theorem scalar_quad {a m : ℝ} (ha : 0 < a) (hm : 7/4 ≤ m) (hu : m ≤ 2) :
    a^m ≤ a^2 + (m-2)*(a^2*log a) + (m-2)^2 *
      (128 * (a^((3:ℝ)/2) + a^((5:ℝ)/2))) := by
  have he := mul_le_mul_of_nonneg_left (exp_error ((m-2)*log a)) (sq_nonneg a)
  have heq : a^2 * exp ((m-2)*log a) = a^m := by
    rw [mul_comm (m-2), ← rpow_def_of_pos ha, ← rpow_two, ← rpow_add ha,
      show 2 + (m-2) = m by ring]
  have hl (s : ℝ) (hs : 7/4 ≤ s) (hs' : s ≤ 2) :
      a^s * (log a)^2 ≤ 64 * (a^((3:ℝ)/2) + a^((5:ℝ)/2)) := by
    rcases le_total 1 a with h|h
    · have hh := log_le_rpow_div ha.le (by norm_num : (0:ℝ)<1/8)
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg h) hh 2)
        (rpow_pos_of_pos ha s).le
      rw [div_pow, ← mul_div_assoc, ← rpow_mul_natCast ha.le, ← rpow_add ha] at ht
      norm_num at ht
      have hle := rpow_le_rpow_of_exponent_le h
        (show s+1/8*2 ≤ (5:ℝ)/2 by linarith)
      norm_num at hle
      linarith [rpow_pos_of_pos ha ((3:ℝ)/2)]
    · have hh := log_le_rpow_div (inv_nonneg.mpr ha.le) (by norm_num : (0:ℝ)<1/8)
      rw [log_inv, inv_rpow ha.le, ← rpow_neg ha.le] at hh
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (neg_nonneg.mpr (log_nonpos ha.le h)) hh 2) (rpow_pos_of_pos ha s).le
      rw [neg_sq, div_pow, ← mul_div_assoc, ← rpow_mul_natCast ha.le, ← rpow_add ha] at ht
      norm_num at ht
      have hle := rpow_le_rpow_of_exponent_ge ha h
        (show 3/2 ≤ s + -(1/8)*2 by linarith)
      norm_num at hle
      linarith [rpow_pos_of_pos ha ((5:ℝ)/2)]
  have h2 := hl 2 (by norm_num) le_rfl
  rw [rpow_two] at h2
  have hh := mul_le_mul_of_nonneg_left (add_le_add (hl m hm hu) h2) (sq_nonneg (m-2))
  rw [← heq] at hh ⊢
  linarith only [he,hh]

def quad (N : ℕ) := 128 * (moment N (3/2) + moment N (5/2))

theorem log_moment_quad {N : ℕ} (hn : 1 ≤ N) {m : ℝ} (hm : 7/4 ≤ m) (hu : m ≤ 2) :
    log (moment N m) ≤ (m-2)^2 * quad N := by
  have ht : 1 < m := by linarith
  have hA := bubble_power N hn (by norm_num : (1:ℝ)<3/2)
  have hB := bubble_power N hn (by norm_num : (1:ℝ)<5/2)
  have hC : Integrable (fun x => bubble N x ^ ((3:ℝ)/2) + bubble N x ^ ((5:ℝ)/2)) := hA.add hB
  have he : Integrable (fun x => bubble N x ^ 2 * log (bubble N x)) := by
    have ha : 0 < scale N := exp_pos _
    have hb := (integrable_comp_smul_iff volume _ ha.ne').mpr (base_entropy_integrable N hn)
    have hd : Integrable (fun x : Space N => (base N (scale N • x))^2) := by
      apply (integrable_comp_smul_iff volume (fun x => base N x ^ 2) ha.ne').mpr
      by_contra h
      exact zero_ne_one ((integral_undef h).symm.trans (base_mass N hn))
    refine (((hd.mul_const (log ((scale N)^((N:ℝ)/2)))).add hb).const_mul (scale N ^ N)).congr ?_
    filter_upwards with x
    simp only [Pi.add_apply, bubble, mul_pow, half_square ha.le, rpow_natCast,
      log_mul (show (scale N)^((N:ℝ)/2) ≠ 0 by positivity) (base_pos N _).ne']
    ring
  have h₁ : Integrable (fun x => bubble N x ^ 2 + (m-2)*(bubble N x ^ 2 * log (bubble N x))) :=
    (bubble_sq_int N hn).add (he.const_mul _)
  have h := integral_mono (bubble_power N hn ht)
    (h₁.add ((hC.const_mul 128).const_mul ((m-2)^2))) (fun x => scalar_quad (bubble_pos N x) hm hu)
  simp only [Pi.add_apply] at h
  rw [integral_add h₁ ((hC.const_mul 128).const_mul _), integral_add (bubble_sq_int N hn)
    (he.const_mul _), bubble_mass N hn, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add hA hB, show (∫ x, bubble N x ^ 2 * log (bubble N x)) = 0 from bubble_entropy N hn] at h
  unfold quad
  have hh := log_le_sub_one_of_pos (moment_pos N hn ht)
  unfold moment at *
  linarith
end Dot042
end
end

-- Escape
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033
noncomputable section
namespace Dot042

theorem scalar_escape {a T m : ℝ} (ha : 0 ≤ a) (hm : m < 2) (ht : 0 < T)
    (ht' : (2-m)*T ≤ 1) (h : a ≤ exp (-T) ∨ exp T ≤ a) :
    ((2-m)*T/4)^2 * a^2 ≤ (a-a^(m/2))^2 := by
  rcases ha.eq_or_lt with he|ha
  · rw [← he, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sq_nonneg _
  have hd := sub_pos.mpr hm
  let d := (2-m)*T/2
  have hd0 : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := by unfold d; linarith
  have hex : a^(m/2) = a*exp (-(2-m)/2 * log a) := by
    rw [rpow_def_of_pos ha, show log a*(m/2) = log a + -(2-m)/2 * log a by ring, exp_add, exp_log ha]
  rw [← mul_pow, hex]
  rcases h with h|h
  · have hh := log_le_log ha h
    rw [log_exp] at hh
    have he := add_one_le_exp (-(2-m)/2 * log a)
    have ht₁ : 1 + (2-m)*T/4 ≤ exp (-(2-m)/2 * log a) := by
      nlinarith [mul_le_mul_of_nonneg_left hh hd.le, mul_pos hd ht]
    rw [← neg_sq (a - _)]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right ht₁ ha.le]
  · have hh := log_le_log (exp_pos _) h
    rw [log_exp] at hh
    have hh' : -(2-m)/2 * log a ≤ -d := by
      unfold d
      linarith [mul_le_mul_of_nonneg_left hh hd.le]
    have he : exp (-d) ≤ 1-d/2 := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp d) (show 0 ≤ 1-d/2 by linarith)]
    have hh'' := (exp_le_exp.mpr hh').trans he
    apply pow_le_pow_left₀ (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hh'' ha.le
    unfold d at hmul
    linarith

theorem radial_tail {N : ℕ} (hn : 1 ≤ N) (T : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ f : Profile N, DensityClass N 2 f → CenteredRadial f →
      ∀ᵐ x, x ∉ Metric.ball (0 : Space N) R → |f x| ≤ exp (-T) := by
  have hv := unitVolume_pos N
  let R := ((exp (-T))^2 * unitVolume N)⁻¹ + 1
  have hr : 1 ≤ R := by unfold R; exact le_add_of_nonneg_left (by positivity)
  have hr0 := one_pos.trans_le hr
  have he : ((exp (-T))^2 * unitVolume N)⁻¹ ≤ R^N := by
    refine le_trans (show ((exp (-T))^2 * unitVolume N)⁻¹ ≤ R by unfold R; linarith) ?_
    exact le_self_pow₀ hr (by omega)
  rw [inv_le_iff_one_le_mul₀ (by positivity)] at he
  refine ⟨R,hr0,?_⟩
  intro f hf hc
  obtain ⟨U,hu,hp,heq⟩ := hc
  have h := radial_power_integral_bound hn (by norm_num : (0:ℝ)<2) hr0 hf.memLp_m hu hp heq
  rw [hf.moment_m, rpow_two, ball_real_eq hr0] at h
  have hR : U R ≤ exp (-T) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    apply le_of_mul_le_mul_right _ (by positivity : 0<R^N * unitVolume N)
    linarith
  filter_upwards [heq] with x hx hx'
  have hle : R ≤ ‖x‖ := by simpa using hx'
  have hxpos := hr0.trans_le hle
  rw [hx, OriginalRearrangement.radialRepresentative, ite_eq_right (norm_pos_iff.mp hxpos),
    abs_of_nonneg (hp _ hxpos)]
  exact (hu hr0 hxpos hle).trans hR
end Dot042
end
end

-- NoLoss
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℕ → ℝ} {f : ℕ → Profile N} {g : Profile N}

theorem recover_bound (hn : 1 ≤ N) (hm : Tendsto m atTop (𝓝 2)) (hf : Family m f)
    (hg : MemLp g 2 volume)
    (he : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) {T : ℝ} (ht : 0 < T) :
    T^2 * (1 - massL2 g) ≤ 16 * quad N := by
  obtain ⟨R,_,hr⟩ := radial_tail hn T
  let cap := (Metric.ball (0 : Space N) R).indicator (fun _ => (exp T)^2)
  let cut := fun (w : Profile N) x => min (|w x|^2) (cap x)
  have hcap : Integrable cap :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hc (x) : 0 ≤ cap x := indicator_nonneg (fun _ _ => sq_nonneg _) x
  have hsq (w : Profile N) (h : MemLp w 2 volume) : Integrable (fun x => |w x|^2) := by
    simp_rw [sq_abs]
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  have hF (i) := hsq (f i) (class_two hn hf i).1.memLp_two
  have hcut (i) : Integrable (cut (f i)) := (hF i).inf hcap
  have hl : Tendsto (fun i => ∫ x, cut (f i) x) atTop (𝓝 (∫ x, cut g x)) := by
    refine tendsto_integral_of_dominated_convergence cap
      (fun i => (hcut i).aestronglyMeasurable) hcap ?_ ?_
    · intro i
      filter_upwards with x
      have hnn : 0 ≤ cut (f i) x := le_min (sq_nonneg _) (hc _)
      rw [Real.norm_of_nonneg hnn]
      exact min_le_right _ _
    · filter_upwards [he] with x hx
      exact (hx.abs.pow 2).min tendsto_const_nhds
  have htime : ∀ᶠ i in atTop, (2-m i)*T < 1 := by
    have h := (hm.const_sub 2).mul_const T
    rw [sub_self, zero_mul] at h
    exact h.eventually_lt_const zero_lt_one
  have hbound : T^2 * (1 - ∫ x, cut g x) ≤ 16 * quad N := by
    apply le_of_tendsto ((hl.const_sub 1).const_mul (T^2))
    filter_upwards [htime, hm.eventually_const_lt (by norm_num : (7:ℝ)/4 < 2)] with i hi hmi
    have hmi' := (hf i).2.1
    have hd := sub_pos.mpr hmi'
    obtain ⟨hgap,hlim⟩ := hellinger_gap hn (by linarith : 1 < m i) hmi' (hf i).2.2
    let K := ((2-m i)*T/4)^2
    have hdiff : Integrable (fun x => |f i x|^2 - cut (f i) x) := (hF i).sub (hcut i)
    have hineq : (∫ x, K * (|f i x|^2 - cut (f i) x)) ≤
        (∫ x, (|f i x| - |f i x|^(m i/2))^2) := by
      apply integral_mono_ae (hdiff.const_mul K) hgap
      filter_upwards [hr (f i) (class_two hn hf i).1 (class_two hn hf i).2] with x hx
      by_cases h : |f i x|^2 ≤ cap x
      · simp only [cut,min_eq_left h,sub_self,mul_zero]
        exact sq_nonneg _
      have he' : |f i x| ≤ exp (-T) ∨ exp T ≤ |f i x| := by
        by_cases hx' : x ∈ Metric.ball (0 : Space N) R
        · right
          by_contra! hh
          apply h
          rw [show cap x = (exp T)^2 from indicator_of_mem hx' _]
          exact pow_le_pow_left₀ (abs_nonneg _) hh.le _
        exact Or.inl (hx hx')
      refine le_trans ?_ (scalar_escape (abs_nonneg _) hmi' ht hi.le he')
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (le_min (sq_nonneg _) (hc _))) (sq_nonneg _)
    rw [integral_const_mul, integral_sub (hF i) (hcut i),
      show (∫ x, |f i x|^2) = 1 from (hf i).2.2.1.2.2.2] at hineq
    have h' := hineq.trans (hlim.trans (log_moment_quad hn hmi.le hmi'.le))
    unfold K at h'
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [h']
  have hcg : (∫ x, cut g x) ≤ massL2 g :=
    integral_mono (show Integrable (cut g) from (hsq g hg).inf hcap) (hsq g hg)
      (fun x => min_le_left _ _)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hcg 1) (sq_nonneg _)).trans hbound

theorem recover_mass (hn : 1 ≤ N) (hm : Tendsto m atTop (𝓝 2)) (hf : Family m f)
    (hg : MemLp g 2 volume) (hle : massL2 g ≤ 1)
    (he : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) : massL2 g = 1 := by
  apply hle.eq_of_not_lt
  intro h
  have hd := sub_pos.mpr h
  let T := |16 * quad N / (1 - massL2 g)| + 1
  have ht : 1 ≤ T := le_add_of_nonneg_left (abs_nonneg _)
  have he' := recover_bound hn hm hf hg he (one_pos.trans_le ht)
  have hh : 16 * quad N / (1 - massL2 g) < T := lt_add_of_le_of_pos (le_abs_self _) one_pos
  rw [div_lt_iff₀ hd] at hh
  exact (not_lt.mpr he') (hh.trans_le (mul_le_mul_of_nonneg_right (by nlinarith : T ≤ T^2) hd.le))
end Dot042
end
end

-- Strong
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033
noncomputable section
namespace Dot042
variable {N : ℕ} {m : ℕ → ℝ} {f : ℕ → Profile N} {g : Profile N}

theorem strong_of_unit (hn : 1 ≤ N) (hf : Family m f)
    (hg : MemLp g 2 volume) (hgp : NonnegativeAE g) (hgm : massL2 g = 1)
    (he : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    Dot042.strong volume 2 f g := by
  have hg' : MemLp g (ENNReal.ofReal 2) (lebesgue N) := by rw [ENNReal.ofReal_ofNat]; exact hg
  have hm' : localLq 2 g = 1 := by
    unfold localLq absPow
    simp_rw [rpow_two]
    exact hgm
  have hi := unit_power_error_tendsto (by norm_num : (0:ℝ)<2)
    (f:=f) (fun i => (class_two hn hf i).1.nonnegative) hgp
    (fun i => (class_two hn hf i).1.memLp_m) hg'
    (fun i => (class_two hn hf i).1.moment_m) hm' he
  refine eLpNorm_tendsto_zero_of_power_error (N:=N) (w:=fun i => f i - g)
    (by norm_num : (0:ℝ)<2) ?_ hi
  exact Eventually.of_forall fun i => (class_two hn hf i).1.memLp_m.sub hg'

theorem strong_subsequence (hn : 1 ≤ N) (hm : Tendsto m atTop (𝓝 2)) (hf : Family m f) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : Profile N, CenteredRadial g ∧
      NonnegativeAE g ∧ MemLp g 2 volume ∧ massL2 g = 1 ∧
      (∀ᵐ x, Tendsto (fun i => f (σ i) x) atTop (𝓝 (g x))) ∧
      Dot042.strong volume 2 (f ∘ σ) g := by
  obtain ⟨σ,hs,g,hg,hp,h2,hle,ht⟩ := extract hn hf
  have hf' : Family (m ∘ σ) (f ∘ σ) := fun i => hf (σ i)
  have hu := recover_mass hn (hm.comp hs.tendsto_atTop) hf' h2 hle ht
  exact ⟨σ,hs,g,hg,hp,h2,hu,ht,strong_of_unit hn hf' h2 hp hu ht⟩

end Dot042
end
end

-- Shift
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033
noncomputable section
namespace Dot042

def jet (m T a : ℝ) := (T*|a| + (|a| - |a|^(m/2))/(2-m))^2
def limitJet (T a : ℝ) := (T*a + a * log a / 2)^2

theorem exp_delta (x : ℝ) : x * dslope exp 0 x = exp x - 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [dslope_of_ne exp hx, slope_def_field, sub_zero, exp_zero]
  field_simp

theorem jet_limit {m a : ℕ → ℝ} {b : ℝ} (hm : Tendsto m atTop (𝓝 2))
    (hl : ∀ i, m i < 2) (ha : Tendsto a atTop (𝓝 b)) (hb : 0 < b) (T : ℝ) :
    Tendsto (fun i => jet (m i) T (a i)) atTop (𝓝 (limitJet T b)) := by
  have ha' := ha.abs
  rw [abs_of_pos hb] at ha'
  have hlog := ha'.log hb.ne'
  let u := fun i => ((m i-2)/2)*log |a i|
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [sub_self, zero_div, zero_mul] using (((hm.sub_const 2).div_const 2).mul hlog)
  have hd := (continuousAt_dslope_same.mpr (hasDerivAt_exp 0).differentiableAt).tendsto.comp hu
  rw [dslope_same, (hasDerivAt_exp 0).deriv,exp_zero] at hd
  have h := ((ha'.const_mul T).add (((ha'.mul hlog).div_const 2).mul hd)).pow 2
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [ha'.eventually_const_lt hb] with i hi
  have he : |a i|^(m i/2) = |a i| * exp (u i) := by
    rw [rpow_def_of_pos hi, show log |a i| *(m i/2) = log |a i| + u i by unfold u; ring,
      exp_add, exp_log hi]
  have hd' := exp_delta (u i)
  change (T*|a i|+|a i| * log |a i|/2 * dslope exp 0 (u i))^2 = _
  unfold jet
  rw [he]
  congr 2
  rw [eq_div_iff (sub_pos.mpr (hl i)).ne']
  unfold u at *
  linear_combination -|a i| * hd'

theorem jet_integral {N : ℕ} {m : ℝ} {f : Profile N} (hn : 1 ≤ N)
    (hm : 1 < m) (hu : m < 2) (hf : maxer (offset N) m f) (T : ℝ) :
    Integrable (fun x => jet m T (f x)) ∧
    (∫ x, jet m T (f x)) = T^2 + ((1+T*(2-m))/(m-2)^2) *
      (∫ x, (|f x|-|f x|^(m/2))^2) := by
  let K := (1+T*(2-m))/(m-2)^2
  have hJ := (hellinger_gap hn hm hu hf).1
  have h₂ : Integrable (fun x => |f x|^2) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hf.1.2.2.2)
  have h₁ : Integrable (fun x => |f x|^m) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hf.1.2.2.1)
  have he : (fun x => jet m T (f x)) = fun x =>
      (T^2 + T/(2-m))*|f x|^2 - T/(2-m)*|f x|^m + K*(|f x|-|f x|^(m/2))^2 := by
    funext x
    unfold jet K
    have hd := (sub_pos.mpr hu).ne'
    rw [show (m-2)^2=(2-m)^2 by ring, ← half_square (abs_nonneg (f x)) m]
    field_simp
    ring
  have hi : Integrable (fun x => (T^2+T/(2-m))*|f x|^2 - T/(2-m)*|f x|^m) :=
    (h₂.const_mul _).sub (h₁.const_mul _)
  rw [he]
  refine ⟨hi.add (hJ.const_mul _),?_⟩
  rw [integral_add hi (hJ.const_mul K), integral_sub (h₂.const_mul _) (h₁.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,hf.1.2.2.2,hf.1.2.2.1]
  unfold K
  ring
end Dot042
end
end

-- Fatou
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033
noncomputable section
namespace Dot042
variable {N : ℕ} {m : ℕ → ℝ} {f : ℕ → Profile N} {g : Profile N}

theorem quad_pos (N : ℕ) (hn : 1 ≤ N) : 0 < quad N := by
  have := moment_pos N hn (by norm_num : (1:ℝ)<3/2)
  have := moment_pos N hn (by norm_num : (1:ℝ)<5/2)
  unfold quad
  positivity

theorem limitJet_bound (hn : 1 ≤ N) (hm : Tendsto m atTop (𝓝 2)) (hf : Family m f)
    (hg : MemLp g 2 volume) (hp : NonnegativeAE g)
    (he : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) (T : ℝ) :
    Integrable (fun x => limitJet T (g x)) ∧
    (∫ x, limitJet T (g x)) ≤ T^2 + 2*quad N := by
  let K := fun x => limitJet T (g x)
  let F := fun i x => jet (m i) T (f i x)
  let G := fun i x => ENNReal.ofReal (F i x)
  have hK : AEStronglyMeasurable K volume := by
    have h := hg.aestronglyMeasurable.aemeasurable
    exact (((aemeasurable_const.mul h).add ((h.mul h.log).div_const 2)).pow_const (2:ℕ)).aestronglyMeasurable
  have hi (i) := jet_integral hn (by linarith [(hf i).1] : 1 < m i) (hf i).2.1 (hf i).2.2 T
  have hmG (i) : AEMeasurable (G i) volume := (hi i).1.aemeasurable.ennreal_ofReal
  have hlow : (∫⁻ x, ENNReal.ofReal (K x)) ≤ ∫⁻ x, liminf (fun i => G i x) atTop := by
    apply lintegral_mono_ae
    filter_upwards [hp,he] with x hx he'
    rcases hx.eq_or_lt with h|h
    · change 0 = g x at h
      simp [K,limitJet,←h]
    · exact (ENNReal.tendsto_ofReal (jet_limit hm (fun i => (hf i).2.1) he' h T)).liminf_eq.ge
  have htime : Tendsto (fun i => 1+T*(2-m i)) atTop (𝓝 1) := by
    simpa only [sub_self,mul_zero,add_zero] using ((hm.const_sub 2).const_mul T).const_add 1
  have hub : ∀ᶠ i in atTop, (∫⁻ x, G i x) ≤ ENNReal.ofReal (T^2 + 2*quad N) := by
    filter_upwards [htime.eventually_const_lt zero_lt_one,htime.eventually_lt_const
      (by norm_num : (1:ℝ)<2),hm.eventually_const_lt (by norm_num : (7:ℝ)/4 < 2)] with i h₀ h₁ hmi
    unfold G F
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i).1 (Eventually.of_forall fun x => sq_nonneg _),
      (hi i).2]
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add_right
    have hd := sq_pos_of_ne_zero (sub_ne_zero.mpr (hf i).2.1.ne)
    have ht := (hellinger_gap hn (by linarith : 1 < m i) (hf i).2.1 (hf i).2.2).2.trans
      (log_moment_quad hn hmi.le (hf i).2.1.le)
    refine (mul_le_mul_of_nonneg_left ht (div_pos h₀ hd).le).trans ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']
    exact mul_le_mul_of_nonneg_right h₁.le (quad_pos N hn).le
  have hu : liminf (fun i => ∫⁻ x, G i x) atTop ≤ ENNReal.ofReal (T^2 + 2*quad N) := by
    simpa only [liminf_const] using liminf_le_liminf hub
  have hlim := hlow.trans ((lintegral_liminf_le' hmG).trans hu)
  have hnn : 0 ≤ᵐ[volume] K := Eventually.of_forall fun x => sq_nonneg _
  have hint : Integrable K := ⟨hK,(hasFiniteIntegral_iff_ofReal hnn).mpr
    (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (by
    have := quad_pos N hn
    positivity : 0 ≤ T^2 + 2*quad N)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hlim
end Dot042
end
end

-- Center
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033
noncomputable section
namespace Dot042
variable {N : ℕ} {m : ℕ → ℝ} {f : ℕ → Profile N} {g : Profile N}

theorem entropy_limit (hn : 1 ≤ N) (hm : Tendsto m atTop (𝓝 2)) (hf : Family m f)
    (hg : MemLp g 2 volume) (hp : NonnegativeAE g) (hgm : massL2 g = 1)
    (he : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    Integrable (fun x => (g x)^2 * log (g x)) ∧ entropy g = 0 := by
  have h := limitJet_bound hn hm hf hg hp he
  have hg2 := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hmass : (∫ x, g x ^ 2) = 1 := by
    unfold massL2 lebesgue at hgm
    simpa only [sq_abs] using hgm
  have hi : Integrable (fun x => (g x)^2 * log (g x)) := by
    refine (((h 1).1.sub (h 0).1).sub hg2).congr ?_
    filter_upwards with x
    simp only [Pi.sub_apply,limitJet]
    ring
  refine ⟨hi,?_⟩
  have he' (T : ℝ) : T * entropy g ≤ 2*quad N := by
    have heq : (fun x => limitJet T (g x)) =
        fun x => T^2 * g x ^ 2 + T * (g x ^ 2 * log (g x)) + limitJet 0 (g x) := by
      funext x
      unfold limitJet
      ring
    have ht := (h T).2
    have hsum : Integrable (fun x => T^2 * g x ^ 2 + T * (g x ^ 2 * log (g x))) :=
      (hg2.const_mul _).add (hi.const_mul _)
    rw [heq, integral_add hsum (h 0).1, integral_add (hg2.const_mul _) (hi.const_mul _),
      integral_const_mul,integral_const_mul,hmass] at ht
    have hpos : 0 ≤ ∫ x, limitJet 0 (g x) := integral_nonneg fun _ => sq_nonneg _
    unfold entropy
    linarith
  by_contra hne
  have hx := he' ((2*quad N+1)/entropy g)
  rw [div_mul_cancel₀ _ hne] at hx
  linarith

def Shape (N : ℕ) : Prop :=
  ∀ (m : ℕ → ℝ) (f : ℕ → Profile N) (g : Profile N),
    Tendsto m atTop (𝓝 2) → Family m f → CenteredRadial g →
    NonnegativeAE g → MemLp g 2 volume → massL2 g = 1 →
    (∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) →
    Dot042.strong volume 2 f g →
    Integrable (fun x => (g x)^2 * log (g x)) → entropy g = 0 →
    Tendsto (fun i => literalJ (offset N) (f i)) atTop (𝓝 (threshold N)) →
    g =ᵐ[volume] bubble N

theorem shape_reduction (hu : ∀ N, 1 ≤ N → NearUnique N)
    (hs : ∀ N, 1 ≤ N → Shape N) : Frozen042 := by
  apply reduction hu
  intro N hn m f g hm hf hc hp hg hle he
  have hgm := recover_mass hn hm hf hg hle he
  have hstrong := strong_of_unit hn hf hg hp hgm he
  obtain ⟨hint,hent⟩ := entropy_limit hn hm hf hg hp hgm he
  exact hs N hn m f g hm hf hc hp hg hgm he hstrong hint hent (value_limit hn hm hf)
end Dot042
end
end

-- Dilation
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033
noncomputable section
namespace Dot042

theorem entropy_dilate {N : ℕ} {g : Profile N}
    (hi : Integrable (fun x => (g x)^2 * log (g x)))
    (hm : (∫ x, (g x)^2) = 1) {a : ℝ} (ha : 0 < a) :
    entropy (fun x => a^((N:ℝ)/2)*g (a • x)) =
      entropy g + ((N:ℝ)/2)*log a := by
  let k := (N:ℝ)/2 * log a
  have hg : Integrable (fun x => (g x)^2) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hm)
  let F := fun x => g x ^ 2 * log (g x) + g x ^ 2 * k
  have he (x : Space N) : (a^((N:ℝ)/2) * g (a • x))^2 * log (a^((N:ℝ)/2) * g (a • x)) =
      a^N * F (a • x) := by
    unfold F k
    by_cases h : g (a • x) = 0
    · simp [h]
    rw [mul_pow, half_square ha.le, rpow_natCast, log_mul (by positivity) h, log_rpow ha]
    ring
  unfold entropy
  simp_rw [he, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume F a (hR:=ha.le),
    finrank_euclideanSpace_fin, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
  unfold F
  rw [integral_add hi (hg.mul_const k), integral_mul_const, hm, one_mul]

def DilationShape (N : ℕ) : Prop :=
  ∀ (m : ℕ → ℝ) (f : ℕ → Profile N) (g : Profile N),
    Tendsto m atTop (𝓝 2) → Family m f → CenteredRadial g →
    NonnegativeAE g → MemLp g 2 volume → massL2 g = 1 →
    (∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) →
    Dot042.strong volume 2 f g →
    Integrable (fun x => (g x)^2 * log (g x)) → entropy g = 0 →
    Tendsto (fun i => literalJ (offset N) (f i)) atTop (𝓝 (threshold N)) →
    ∃ a : ℝ, 0 < a ∧ g =ᵐ[volume] fun x => a^((N:ℝ)/2)*base N (a • x)

theorem unique_scale {N : ℕ} (hn : 1 ≤ N) {g : Profile N} (he : entropy g = 0)
    {a : ℝ} (ha : 0 < a)
    (hg : g =ᵐ[volume] fun x => a^((N:ℝ)/2)*base N (a • x)) :
    g =ᵐ[volume] bubble N := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have he' := entropy_dilate (base_entropy_integrable N hn) (base_mass N hn) ha
  have h : entropy g = entropy (fun x => a^((N:ℝ)/2)*base N (a • x)) := by
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  rw [he, he'] at h
  have hlog : log a = -2 * entropy (base N) / (N:ℝ) := by
    rw [eq_div_iff hn0.ne']
    linarith
  have heq : a = scale N := by unfold scale; rw [← hlog,exp_log ha]
  rw [heq] at hg
  exact hg

theorem final_reduction (hu : ∀ N, 1 ≤ N → NearUnique N)
    (hs : ∀ N, 1 ≤ N → DilationShape N) : Frozen042 := by
  apply shape_reduction hu
  intro N hn m f g hm hf hc hp hg hgm he hstrong hint hent hJ
  obtain ⟨a,ha,heq⟩ := hs N hn m f g hm hf hc hp hg hgm he hstrong hint hent hJ
  exact unique_scale hn hent ha heq
end Dot042
end
end

-- Trace
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

open OriginalRearrangement

theorem radius_sup {X : Type} {L : Filter X} [L.NeBot] {u : ℝ → ℝ}
    (hu : AntitoneOn u (Ioi 0)) {r : X → ℝ} (hr : Tendsto r L (𝓝 0))
    (hp : ∀ᶠ y in L, 0 < r y) {b : ℝ} (hb : Tendsto (fun y => u (r y)) L (𝓝 b)) :
    sSup (u '' Ioi 0) = b := by
  have h : IsLUB (u '' Ioi 0) b := by
    constructor
    · rintro _ ⟨a,ha,rfl⟩
      apply ge_of_tendsto hb
      filter_upwards [hp,hr.eventually (gt_mem_nhds (show 0 < a from ha))] with y hy hy'
      exact hu hy ha (le_of_lt hy')
    · intro c hc
      apply le_of_tendsto hb
      exact hp.mono fun y hy => hc (mem_image_of_mem _ hy)
  exact h.csSup_eq (nonempty_Ioi.image _)

theorem trace_zero {N : ℕ} (hn : 1 ≤ N) {u : ℝ → ℝ} (hu : AntitoneOn u (Ioi 0))
    {x c : Space N} {S : ℝ} (hs : 0 < S) (hc : c ≠ 0)
    (him : inversion c S 0 = x) (hx : S < dist x c)
    (hcont : ContinuousAt (radialRepresentative u) x)
    (he : (radialRepresentative u) =ᵐ[volume.restrict {y | S < dist y c}]
      kelvin (N:ℝ) c S (radialRepresentative u)) :
    sSup (u '' Ioi 0) = (S/‖c‖)^(N:ℝ) * radialRepresentative u x := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let L := 𝓝 x ⊓ ae volume
  have : L.NeBot := by
    apply inf_neBot_iff.mpr
    intro s hs' t ht
    have hf := frequently_ae_mem_iff.mpr (volume.measure_pos_of_mem_nhds hs').ne'
    exact (hf.and_eventually (show ∀ᵐ y, y ∈ t from ht)).exists
  let I := inversion c S
  have hi : Tendsto I L (𝓝 0) := by
    have h0 : I x = 0 := by unfold I; rw [← him,inversion_inversion c hs.ne']
    rw [← h0]
    have h : ContinuousAt I x :=
      continuousAt_const.inversion continuousAt_const continuousAt_id (dist_pos.mp (hs.trans hx))
    exact h.tendsto.mono_left inf_le_left
  have hr : Tendsto (fun y => ‖I y‖) L (𝓝 0) := by simpa only [norm_zero] using hi.norm
  have hp : ∀ᶠ y in L, 0 < ‖I y‖ := by
    have hne := (volume : Measure (Space N)).ae_ne x
    apply (hne.filter_mono (show L ≤ ae volume from inf_le_right)).mono
    intro y hy
    apply norm_pos_iff.mpr
    intro h
    apply hy
    apply inversion_injective c hs.ne'
    exact h.trans (by rw [← him,inversion_inversion c hs.ne'])
  apply radius_sup hu hr hp
  have hd : Tendsto (fun y => dist (I y) c) L (𝓝 ‖c‖) := by
    simpa only [dist_zero_left] using hi.dist (tendsto_const_nhds (x:=c))
  have hd' := (tendsto_const_nhds (x:=S)).div hd (norm_ne_zero_iff.mpr hc)
  have hf := (hd'.rpow_const (p:=(N:ℝ)) (Or.inl (div_pos hs (norm_pos_iff.mpr hc)).ne')).mul
    (hcont.tendsto.mono_left (show L ≤ 𝓝 x from inf_le_left))
  apply hf.congr'
  have hE : IsOpen {y | S < dist y c} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have h1 := (ae_restrict_iff' hE.measurableSet).mp he
  have h2 : ∀ᶠ y in L, S < dist y c := mem_inf_of_left (hE.mem_nhds hx)
  filter_upwards [h1.filter_mono (show L ≤ ae volume from inf_le_right),h2,hp] with y hy hy' hy0
  have hne := dist_pos.mp (hs.trans hy')
  have ht := kelvin_twice (N:ℝ) c hs (radialRepresentative u)
    (mt (inversion_eq_center hs.ne').mp hne)
  change (S/dist (I y) c)^(N:ℝ) * kelvin (N:ℝ) c S (radialRepresentative u)
    (inversion c S (inversion c S y)) = radialRepresentative u (I y) at ht
  rw [inversion_inversion c hs.ne',← hy hy'] at ht
  exact ht.trans (ite_eq_right (norm_pos_iff.mp hy0))
end Dot042
end
end

-- Symmetry
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

open OriginalRearrangement

def ExteriorOrder {N : ℕ} (f : Profile N) : Prop :=
  ∀ c : Space N, c ≠ 0 → ∀ S : ℝ, 0 < S →
    let E := {y | S < dist y c}
    let k := kelvin (N:ℝ) c S f
    (∀ᵐ y ∂volume.restrict E, k y ≤ f y) ∨ (∀ᵐ y ∂volume.restrict E, f y ≤ k y)

theorem exterior_symmetry {N : ℕ} (hn : 1 ≤ N) {f : Profile N}
    (hf : ∀ x, 0 ≤ f x) (heven : ∀ x, f (-x) = f x)
    (hm : (∫ x, f x ^ 2) = 1) (ho : ExteriorOrder f) :
    ∃ R : ℝ, 0 < R ∧ ∀ c : Space N, c ≠ 0 →
      let S := orthogonalRadius R c
      f =ᵐ[volume.restrict {y | S < dist y c}] kelvin (N:ℝ) c S f := by
  let g := fun y => f y ^ (2:ℝ)
  have hm' : (∫ x, g x ∂lebesgue N) = 1 := by simpa only [g,rpow_two,lebesgue] using hm
  have hi : Integrable g (lebesgue N) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hm')
  obtain ⟨R,hR,hbal⟩ := conformal_balance hn hi (by rw [hm']; exact one_pos)
    (fun x => by simp only [g,heven])
  refine ⟨R,hR,?_⟩
  intro c hc S
  have hs : 0<S := sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  let k := kelvin (N:ℝ) c S f
  have hkn y : 0 ≤ k y := mul_nonneg (rpow_nonneg (div_nonneg hs.le dist_nonneg) _) (hf _)
  have hp := kelvin_power hs c f hf (show (N:ℝ)*2=2*N by ring)
  have hzero := balanced_exterior hn c hR g (hbal c).1 (hbal c).2
  apply Filter.Eventually.mono (hzero ?_)
  · intro y hy
    apply (rpow_left_inj (hf y) (hkn y) (two_ne_zero' ℝ)).mp
    exact (sub_eq_zero.mp hy).trans (hp y).symm
  · rcases ho c hc S hs with h|h
    · left
      exact h.mono fun y hy => sub_nonneg.mpr ((hp y).symm.le.trans (rpow_le_rpow (hkn y) hy two_pos.le))
    · right
      exact h.mono fun y hy => sub_nonpos.mpr ((rpow_le_rpow (hf y) hy two_pos.le).trans (hp y).le)

theorem radial_formula {N : ℕ} (hn : 1 ≤ N) {u : ℝ → ℝ} (hu : AntitoneOn u (Ioi 0))
    {R : ℝ} (hR : 0 < R) (hsym : ∀ c : Space N, c ≠ 0 →
      let S := orthogonalRadius R c
      radialRepresentative u =ᵐ[volume.restrict {y | S < dist y c}]
        kelvin (N:ℝ) c S (radialRepresentative u)) :
    ∀ᵐ x : Space N, radialRepresentative u x =
      sSup (u '' Ioi 0) * (1+‖x‖^2/R^2)^(-(N:ℝ)/2) := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  filter_upwards [volume.ae_ne (0 : Space N),
    ae_norm_not_mem_countable hn hu.countable_not_continuousWithinAt] with x hx hxgood
  have hxpos := norm_pos_iff.mpr hx
  have hcu : ContinuousWithinAt u (Ioi 0) ‖x‖ := by
    by_contra h
    exact hxgood ⟨hxpos,h⟩
  have hcf : ContinuousAt (radialRepresentative u) x := by
    apply ((hcu.continuousAt (isOpen_Ioi.mem_nhds hxpos)).comp (continuous_norm.continuousAt (x:=x))).congr
    filter_upwards [eventually_ne_nhds hx] with z hz
    exact (ite_eq_right hz).symm
  let t := R^2/‖x‖^2
  have hx0 := norm_pos_iff.mpr hx
  have ht : 0<t := div_pos (sq_pos_of_pos hR) (sq_pos_of_pos hx0)
  let c := (-t) • x
  have hnorm : ‖c‖=t*‖x‖ := by simp only [c,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ht]
  have hc : c≠0 := norm_pos_iff.mp (hnorm ▸ mul_pos ht hx0)
  let S := orthogonalRadius R c
  have hS : 0<S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  have hsq : S^2=R^2+‖c‖^2 := Real.sq_sqrt (by positivity)
  have hd : 0<‖c‖ := norm_pos_iff.mpr hc
  have hcoef : (S/‖c‖)^2=1+‖x‖^2/R^2 := by
    rw [div_pow,hsq,hnorm]
    dsimp [t]
    field_simp [hR.ne',hx0.ne']; ring
  have him : inversion c S (0:Space N)=x := by
    change (S/dist 0 c)^2 • ((0:Space N)-c)+c=x
    rw [dist_zero_left,zero_sub,hcoef,show -c=t • x by simp [c],smul_smul]
    change _ + (-t) • x=x
    rw [←add_smul]
    have H : (1+‖x‖^2/R^2)*t+(-t)=1 := by dsimp [t]; field_simp [hR.ne',hx0.ne']; ring
    rw [H,one_smul]
  have hsmall : ‖c‖<S := (sq_lt_sq₀ hd.le hS.le).mp (by nlinarith [sq_pos_of_pos hR])
  have hmem : S < dist x c := by
    rw [←him,dist_inversion_center,dist_zero_left,lt_div_iff₀ hd]
    nlinarith [mul_pos hS (sub_pos.mpr hsmall)]
  have hh := trace_zero hn hu hS hc him hmem hcf (hsym c hc)
  have hpower : (S/‖c‖)^(N:ℝ)=(1+‖x‖^2/R^2)^((N:ℝ)/2) := by
    rw [←hcoef,←Real.rpow_two,←Real.rpow_mul (div_pos hS hd).le]
    congr 1; ring
  have hpos : 0<1+‖x‖^2/R^2 := by positivity
  rw [hh,hpower,neg_div,rpow_neg hpos.le,← div_eq_mul_inv]
  apply (eq_div_iff (rpow_pos_of_pos hpos _).ne').mpr
  exact mul_comm _ _
end Dot042
end
end

-- OrderShape
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

open OriginalRearrangement

theorem shape_normalization {N : ℕ} (hn : 1 ≤ N) {f : Profile N} (hf : ∀ x, 0 ≤ f x)
    (hm : (∫ x, f x ^ 2) = 1) {R B : ℝ} (hR : 0 < R)
    (h : ∀ᵐ x, f x = B * (1+‖x‖^2/R^2)^(-(N:ℝ)/2)) :
    ∃ a : ℝ, 0 < a ∧ f =ᵐ[volume] fun x => a^((N:ℝ)/2)*base N (a • x) := by
  let a := R⁻¹
  have ha : 0 < a := inv_pos.mpr hR
  let b := fun x => a^((N:ℝ)/2)*base N (a • x)
  have hb : (∫ x, b x ^ 2) = 1 := by
    unfold b
    simp_rw [mul_pow,half_square ha.le,rpow_natCast,integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume (fun y => (base N y)^2) a (hR:=ha.le),
      finrank_euclideanSpace_fin,smul_eq_mul,mul_inv_cancel_left₀ (by positivity),base_mass N hn]
  have hk := area_pos N
  let C := a^((N:ℝ)/2) * area N ^ (-(1:ℝ)/2) * (2:ℝ)^((N:ℝ)/2)
  have hC : 0 < C := by unfold C a; positivity
  have he : ∀ᵐ x, f x = (B/C) * b x := by
    filter_upwards [h] with x hx
    have ha' : ‖a • x‖^2 = ‖x‖^2/R^2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow,show a = R⁻¹ from rfl,inv_pow,div_eq_inv_mul]
    have hb' : b x = C * (1+‖x‖^2/R^2)^(-(N:ℝ)/2) := by
      unfold b base C
      rw [ha',div_rpow (by norm_num) (by positivity),show -(N:ℝ)/2 = -((N:ℝ)/2) by ring,rpow_neg (by positivity : 0 ≤ 1+‖x‖^2/R^2)]
      ring
    rw [hx,hb',← mul_assoc,div_mul_cancel₀ _ hC.ne']
  have hq : (B/C)^2 = 1 := by
    have hh : (∫ x, f x ^ 2) = ∫ x, (B/C)^2 * b x ^ 2 := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx,mul_pow]
    rw [hm,integral_const_mul,hb,mul_one] at hh
    exact hh.symm
  obtain ⟨x,hx⟩ := he.exists
  have hbp : 0 < b x := mul_pos (rpow_pos_of_pos ha _) (base_pos _ _)
  have hq' : 0 ≤ B/C := nonneg_of_mul_nonneg_left (hx ▸ hf x : 0 ≤ (B/C)*b x) hbp
  have hone : B/C = 1 := by nlinarith
  refine ⟨a,ha,?_⟩
  simp only [hone,one_mul] at he
  exact he

def OrderLimit (N : ℕ) : Prop :=
  ∀ (m : ℕ → ℝ) (f : ℕ → Profile N) (g : Profile N),
    Tendsto m atTop (𝓝 2) → Family m f →
    (∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) →
    Tendsto (fun i => literalJ (offset N) (f i)) atTop (𝓝 (threshold N)) →
    ExteriorOrder g

theorem order_shape {N : ℕ} (hn : 1 ≤ N) (ho : OrderLimit N) : DilationShape N := by
  intro m f g hm hf hc _ _ hgm he _ _ _ hJ
  obtain ⟨u,hu,hp,hr⟩ := hc
  let F := radialRepresentative (N:=N) u
  have hF (x) : 0 ≤ F x := by
    unfold F radialRepresentative
    split
    · exact le_rfl
    · exact hp _ (norm_pos_iff.mpr ‹_›)
  have hmass : (∫ x, F x ^ 2) = 1 := by
    rw [← hgm]
    apply integral_congr_ae
    filter_upwards [hr] with x hx
    rw [hx,sq_abs]
  have horder := ho m f F hm hf (by
    filter_upwards [he,hr] with x hx hx'
    rw [hx'] at hx
    exact hx) hJ
  obtain ⟨R,hR,hsym⟩ := exterior_symmetry hn hF (fun x => by
    simp [F,radialRepresentative]) hmass horder
  obtain ⟨a,ha,heq⟩ := shape_normalization hn hF hmass hR (radial_formula hn hu hR hsym)
  exact ⟨a,ha,hr.trans heq⟩

theorem ordered_reduction (hu : ∀ N, 1 ≤ N → NearUnique N)
    (ho : ∀ N, 1 ≤ N → OrderLimit N) : Frozen042 :=
  final_reduction hu (fun N hn => order_shape hn (ho N hn))
end Dot042
end
end

-- FinitePair
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {α p B : ℝ} {f : Profile N}

theorem pair_finite (hn : 1 ≤ N) (ha : 0 < α) (han : α < min 2 (N:ℝ))
    (hpar : (zeroParameters N p (2*p) α).IsAdmissible)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hc : ∀ x, f x ≤ B)
    (hi : Integrable (fun x => (f x)^index N α))
    (hv : 0 < ∫ x, (f x)^index N α) :
    Integrable (pairIntegrand (rieszKernel N α) f f) (pairs N) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have ht : 0 < index N α := by unfold index; positivity
  let S := fun n : ℕ => Metric.ball (0 : Space N) (n:ℝ)
  let g := fun n => (S n).indicator f
  have hs n : MeasurableSet (S n) := measurableSet_ball
  have hg n : Measurable (g n) := hf.indicator (hs n)
  have hpos n : ∀ x, 0 ≤ g n x := indicator_nonneg fun x _ => hp x
  have hle n x : g n x ≤ f x := indicator_le_self' (fun y _ => hp y) x
  have hL n q : MemLp (g n) q volume := by
    apply (memLp_indicator_iff_restrict (hs n).nullMeasurableSet).mpr
    have : IsFiniteMeasure (volume.restrict (S n)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hp x)]; exact hc x)
  let F := pairIntegrand (rieszKernel N α) f f
  let G := fun n => pairIntegrand (rieszKernel N α) (g n) (g n)
  have hG n : Integrable (G n) (pairs N) :=
    partial_density_riesz_pair_integrable hpar (Eventually.of_forall (hpos n)) (hL n _) (hL n _)
  have hnn (v : Profile N) (h : ∀ x, 0 ≤ v x) :
      0 ≤ᵐ[pairs N] pairIntegrand (rieszKernel N α) v v := by
    exact Eventually.of_forall fun z => mul_nonneg
      (mul_nonneg (h z.1) (rieszKernel_nonneg ha (lt_min_iff.mp han).2 _)) (h z.2)
  have hx (x : Space N) : ∀ᶠ n in atTop, f x = g n x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)] with n hx
    exact (indicator_of_mem (show x ∈ S n by simpa [S] using hx) f).symm
  have hmi n : Integrable (fun x => g n x ^ index N α) := by
    apply hi.mono' ((hg n).pow_const _).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (rpow_nonneg (hpos n x) _)]
    exact rpow_le_rpow (hpos n x) (hle n x) ht.le
  have hB : Tendsto (fun n => ∫ x, g n x ^ index N α) atTop
      (𝓝 (∫ x, f x ^ index N α)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x ^ index N α)
      (fun n => (hmi n).aestronglyMeasurable) hi ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (rpow_nonneg (hpos n x) _)]
      exact rpow_le_rpow (hpos n x) (hle n x) ht.le
    · filter_upwards with x
      exact tendsto_const_nhds.congr' ((hx x).mono fun _ h => congrArg (fun t : ℝ => t ^ index N α) h)
  let H := fun n z => ENNReal.ofReal (G n z)
  have hlow : (∫⁻ z, ENNReal.ofReal (F z) ∂pairs N) ≤
      ∫⁻ z, liminf (fun n => H n z) atTop ∂pairs N := by
    apply lintegral_mono
    intro z
    apply le_of_eq
    symm
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [hx z.1,hx z.2] with n h₁ h₂
    simp only [H,G,F,pairIntegrand,h₁,h₂]
  have hu : ∀ᶠ n in atTop, (∫⁻ z, H n z ∂pairs N) ≤
      ENNReal.ofReal (sharp N α * (∫ x, g n x ^ index N α)^(1+α/(N:ℝ))) := by
    filter_upwards [hB.eventually_const_lt hv] with n h
    unfold H
    rw [← ofReal_integral_eq_lintegral_ofReal (hG n) (hnn _ (hpos n))]
    exact ENNReal.ofReal_le_ofReal (sharp_meas hn ha han (hg n) (hpos n) (hG n) (hmi n) h)
  have hlim := (ENNReal.tendsto_ofReal
    ((hB.rpow_const (p:=1+α/(N:ℝ)) (Or.inl hv.ne')).const_mul (sharp N α))).liminf_eq
  have hfin := hlow.trans ((lintegral_liminf_le' (fun n => (hG n).aemeasurable.ennreal_ofReal)).trans
    ((liminf_le_liminf hu).trans_eq hlim))
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal (hnn _ hp)).mpr (hfin.trans_lt ENNReal.ofReal_lt_top)⟩
  exact (((hf.comp measurable_fst).mul ((rieszKernel_measurable N α).comp
    (measurable_fst.sub measurable_snd))).mul (hf.comp measurable_snd)).aestronglyMeasurable
end Dot042
end
end

-- Polar
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {α p B R : ℝ} {f : Profile N}

def outside (c : Space N) (R : ℝ) := (volume : Measure (Space N)).restrict {x | R < dist x c}

theorem polar_bound (ha : 0 < α) (hR : 0 < R) (c : Space N)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) (x : Space N) :
    0 ≤ spherePolar ((N:ℝ)+α) c R f x ∧ spherePolar ((N:ℝ)+α) c R f x ≤ B := by
  have hkn : 0 ≤ kelvin ((N:ℝ)+α) c R f x :=
    mul_nonneg (rpow_nonneg (div_nonneg hR.le dist_nonneg) _) (hf _).1
  unfold spherePolar
  split_ifs with h
  · have hk : (R/dist x c)^((N:ℝ)+α) ≤ 1 :=
      rpow_le_one (div_nonneg hR.le dist_nonneg) ((div_le_one (hR.trans_le h)).2 h) (by positivity)
    exact ⟨le_max_of_le_left (hf x).1, max_le (hf x).2
      ((mul_le_of_le_one_left (hf _).1 hk).trans (hf _).2)⟩
  · exact ⟨le_min (hf x).1 hkn, (min_le_left _ _).trans (hf x).2⟩

theorem polar_mass (hn : 1 ≤ N) (ha : 0 < α) (hR : 0 < R) (c : Space N)
    (hf : Measurable f) (hc : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hi : Integrable (fun x => (f x)^index N α)) :
    (∫ x, (spherePolar ((N:ℝ)+α) c R f x)^index N α) = ∫ x, (f x)^index N α := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let P := spherePolar ((N:ℝ)+α) c R f
  have hp (x) : 0≤P x := (polar_bound ha hR c hc x).1
  have hst : ((N:ℝ)+α) * index N α = 2*(N:ℝ) := by
    unfold index
    field_simp
  apply inversion_mass_transfer hn c hR (fun x => (f x)^index N α) (fun x => (P x)^index N α) hi
    ((measurable_spherePolar _ c R hf).pow_const _) (fun x => rpow_nonneg (hp x) _)
  filter_upwards [volume.ae_ne c] with x hx
  rw [←kelvin_power hR c P hp hst x,←kelvin_power hR c f (fun y => (hc y).1) hst x]
  exact spherePolar_pair_mass hR c f hx

theorem quartet_data (hn : 1 ≤ N) (ha : 0 < α) (han : α < min 2 (N:ℝ))
    (hpar : (zeroParameters N p (2*p) α).IsAdmissible)
    (hR : 0 < R) (c : Space N)
    (hf : Measurable f) (hb : 0 < B) (hc : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hi : Integrable (fun x => (f x)^index N α))
    (hv : 0 < ∫ x, (f x)^index N α) :
    let μ := outside c R
    let Q := sphereQuartet α c R f
    (∀ᵐ x ∂μ, Integrable (Q x) μ) ∧
    Integrable (fun x => ∫ y, Q x y ∂μ) μ ∧
    (∫ x, ∫ y, Q x y ∂μ ∂μ) = rieszDensityEnergy N α f ∧
    Integrable (pairIntegrand (rieszKernel N α) f f) (pairs N) := by
  intro μ Q
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have ht : 0 < index N α := by unfold index; positivity
  have hlt := (lt_min_iff.mp han).2
  have hl : MemLp f (ENNReal.ofReal (index N α)) volume := by
    apply (integrable_norm_rpow_iff hf.aestronglyMeasurable (by simp [ht]) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal ht.le,fun x => Real.norm_of_nonneg (hc x).1] using hi
  have hr (x) : Integrable (fun y => rieszKernel N α (x-y)*f x*f y) volume := by
    have hcap (y) : |B⁻¹ * f y| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (hc _).1),inv_mul_le_iff₀ hb,mul_one]
      exact (hc y).2
    have hr' := capped_critical_rows hn ha hlt _ hcap (hl.const_mul B⁻¹) x
    apply (hr'.mul_const (B * f x)).congr
    filter_upwards with y
    change rieszKernel N α (x-y) * (B⁻¹ * f y) * (B * f x) = _
    field_simp
  have hp := pair_finite hn ha han hpar hf (fun x => (hc x).1) (fun x => (hc x).2) hi hv
  have he (x y : Space N) : pairIntegrand (rieszKernel N α) f f (x,y) =
      rieszKernel N α (x-y) * f x * f y := by unfold pairIntegrand; rw [mul_comm (f x)]
  have ho := hp.integral_prod_left
  simp_rw [he] at ho
  obtain ⟨h₁,h₂⟩ := sphere_quartet_integrable hn hlt hR c f hr ho
  refine ⟨h₁,h₂,?_,hp⟩
  unfold rieszDensityEnergy pairEnergy lebesgue
  rw [integral_prod _ hp]
  simp_rw [he]
  exact (sphere_energy_formula hn hlt hR c f hr ho).symm
end Dot042
end
end

-- Gain
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {α p B R : ℝ} {f : Profile N}

def gain (α : ℝ) (c : Space N) (R : ℝ) (f : Profile N) (x y : Space N) :=
  (sphereQuartet α c R (spherePolar ((N:ℝ)+α) c R f) x y - sphereQuartet α c R f x y) / α

def SmallGain {X : Type} [MeasurableSpace X] (μ : Measure X) (G : X → X → ℝ) (b : ℝ) : Prop :=
  (∀ᵐ x ∂μ, Integrable (G x) μ ∧ ∀ᵐ y ∂μ, 0 ≤ G x y) ∧
  Integrable (fun x => ∫ y, G x y ∂μ) μ ∧ (∫ x, ∫ y, G x y ∂μ ∂μ) ≤ b

theorem outside_ae (c : Space N) (R : ℝ) : ∀ᵐ x ∂outside c R, R < dist x c :=
  ae_restrict_mem (measurableSet_lt measurable_const (measurable_id.dist measurable_const))

theorem gain_bound (hn : 1 ≤ N) (ha : 0 < α) (han : α < min 2 (N:ℝ))
    (hpar : (zeroParameters N p (2*p) α).IsAdmissible)
    (hR : 0 < R) (c : Space N)
    (hf : Measurable f) (hb : 0 < B) (hc : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hi : Integrable (fun x => (f x)^index N α))
    (hv : 0 < ∫ x, (f x)^index N α) (hle : (∫ x, (f x)^index N α) ≤ 1) :
    SmallGain (outside c R) (gain α c R f)
      ((sharpExt N α - rieszDensityEnergy N α f)/α) := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let P := spherePolar ((N:ℝ)+α) c R f
  let μ := outside c R
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hlt := (lt_min_iff.mp han).2
  have hm : Measurable P := measurable_spherePolar _ _ _ hf
  have hp := polar_bound ha hR c hc
  have heq : (∫ x, (P x)^index N α) = _ := polar_mass hn ha hR c hf hc hi
  have hpos : 0 < ∫ x, (P x)^index N α := heq.symm ▸ hv
  have hI : Integrable (fun x => (P x)^index N α) := by
    by_contra h
    exact hpos.ne' (integral_undef h)
  obtain ⟨h₁,h₂,h₃,_⟩ := quartet_data hn ha han hpar hR c hf hb hc hi hv
  obtain ⟨h₄,h₅,h₆,h₇⟩ := quartet_data hn ha han hpar hR c hm hb hp hI hpos
  have hsharp := sharp_meas hn ha han hm (fun x => (hp x).1) h₇ hI hpos
  have hup : rieszDensityEnergy N α P ≤ sharpExt N α := by
    have hsh : 0 ≤ sharp N α := by
      rw [sharp_eq hn ha hlt]
      exact mul_nonneg (factor_pos ha hlt).le (rpow_pos_of_pos (height_pos N) _).le
    exact hsharp.trans ((mul_le_of_le_one_right hsh
      (rpow_le_one hpos.le (heq.le.trans hle) (by positivity))).trans_eq (sharp_eq hn ha hlt))
  have he : (fun x => ∫ y, gain α c R f x y ∂μ) =ᵐ[μ] fun x =>
      ((∫ y, sphereQuartet α c R P x y ∂μ) - ∫ y, sphereQuartet α c R f x y ∂μ)/α := by
    filter_upwards [h₁,h₄] with x hx hx'
    unfold gain
    rw [integral_div, integral_sub hx' hx]
  refine ⟨?_,((h₅.sub h₂).div_const α).congr he.symm,?_⟩
  · filter_upwards [h₁,h₄,outside_ae c R] with x h1 h4 hx
    refine ⟨(h4.sub h1).div_const _,?_⟩
    filter_upwards [outside_ae c R,ae_restrict_of_ae (volume.ae_ne x)] with y hy hyx
    exact div_nonneg (sub_nonneg.mpr (sphere_quartet_gain ha hlt hR c f hx hy hyx.symm).1) ha.le
  · rw [integral_congr_ae he,integral_div,integral_sub h₅ h₂,h₆,h₃]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hup _) ha.le
end Dot042
end
end

-- Vanish
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem fatou_vanish {F : ℕ → X → ℝ} (hi : ∀ i, Integrable (F i) μ)
    (hp : ∀ i, 0 ≤ᵐ[μ] F i)
    (hz : liminf (fun i => ENNReal.ofReal (∫ x, F i x ∂μ)) atTop = 0) :
    ∀ᵐ x ∂μ, liminf (fun i => ENNReal.ofReal (F i x)) atTop = 0 := by
  let H := fun i x => ENNReal.ofReal (F i x)
  have hm i : AEMeasurable (H i) μ := (hi i).aemeasurable.ennreal_ofReal
  have he (i) : (∫⁻ x, H i x ∂μ) = ENNReal.ofReal (∫ x, F i x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi i) (hp i)).symm
  have hu := lintegral_liminf_le' (u:=atTop) hm
  simp_rw [he,hz] at hu
  exact (lintegral_eq_zero_iff' (AEMeasurable.liminf hm)).mp (le_bot_iff.mp hu)

theorem double_vanish {G : ℕ → X → X → ℝ} {b : ℕ → ℝ}
    (h : ∀ i, SmallGain μ (G i) (b i)) (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, liminf (fun i => ENNReal.ofReal (G i x y)) atTop = 0 := by
  let F := fun i x => ∫ y, G i x y ∂μ
  have hpos i : 0 ≤ᵐ[μ] F i := (h i).1.mono fun x hx => integral_nonneg_of_ae hx.2
  have hz : liminf (fun i => ENNReal.ofReal (∫ x, F i x ∂μ)) atTop = 0 := by
    have hl : Tendsto (fun i => ∫ x, F i x ∂μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun i => integral_nonneg_of_ae (hpos i)) (fun i => (h i).2.2)
    simpa only [ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal hl).liminf_eq
  have hlim := fatou_vanish (fun i => (h i).2.1) hpos hz
  filter_upwards [hlim,ae_all_iff.mpr (fun i => (h i).1)] with x hx hh
  exact fatou_vanish (fun i => (hh i).1) (fun i => (hh i).2) hx

theorem inversion_ae {N : ℕ} (hn : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    (c : Space N) {P : Space N → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ x, P (inversion c R x) := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  classical
  let f := fun x => if P x then (0:ℝ) else 1
  have hf : f =ᵐ[volume] 0 := h.mono fun x hx => by simp [f,hx]
  have hi : Integrable f := integrable_zero _ _ _ |>.congr hf.symm
  have hz : (∫ x, f x) = 0 := by rw [integral_congr_ae hf]; simp
  rw [inversion_integral hn c hR.ne' f] at hz
  have ht := (inversion_integrable hn c hR.ne' f).mp hi
  have hnn (x) : 0 ≤ f x := by unfold f; split <;> norm_num
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => mul_nonneg (pow_nonneg (sq_nonneg _) _) (hnn _)) ht).mp hz
  filter_upwards [volume.ae_ne c,he] with x hx hx'
  have hp : 0 < ((R/dist x c)^2)^N := pow_pos (sq_pos_of_pos (div_pos hR (dist_pos.mpr hx))) _
  have hf' := (mul_eq_zero.mp hx').resolve_left hp.ne'
  by_contra hno
  simp [f,hno] at hf'
end Dot042
end
end

-- PointGain
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

open PolarizationAlgebra

theorem quartet_limit {u v a b c d : ℕ → ℝ} {U V A B C D : ℝ}
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hc : Tendsto c atTop (𝓝 C)) (hd : Tendsto d atTop (𝓝 D)) :
    Tendsto (fun i => quartet (u i) (v i) (a i) (b i) (c i) (d i)) atTop
      (𝓝 (quartet U V A B C D)) :=
  (hu.mul ((ha.mul hc).add (hb.mul hd))).add (hv.mul ((ha.mul hd).add (hb.mul hc)))

theorem orient_limit {u v a b c d : ℕ → ℝ} {U V A B C D : ℝ}
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hc : Tendsto c atTop (𝓝 C)) (hd : Tendsto d atTop (𝓝 D))
    (hlt : V < U)
    (hz : liminf (fun i => ENNReal.ofReal
      (sortedQuartet (u i) (v i) (a i) (b i) (c i) (d i) -
      quartet (u i) (v i) (a i) (b i) (c i) (d i))) atTop = 0) :
    0 ≤ (A-B)*(C-D) := by
  have h := (ENNReal.tendsto_ofReal ((quartet_limit hu hv (ha.max hb) (ha.min hb)
    (hc.max hd) (hc.min hd)).sub (quartet_limit hu hv ha hb hc hd))).liminf_eq
  apply (sortedQuartet_eq_iff_orientation hlt).mp
  exact le_antisymm (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (h.symm.trans hz)))
    (sortedQuartet_ge hlt.le)

variable {N : ℕ} {α : ℕ → ℝ} {R : ℝ} {f : ℕ → Profile N} {g : Profile N}

def edge (N : ℕ) (d : ℝ) := (1 / sphereCoefficient N) * d^(-(N:ℝ))

theorem kernel_limit (hn : 1 ≤ N) (ha : Tendsto α atTop (𝓝[>] 0))
    {x y : Space N} (hd : 0 < dist x y) :
    Tendsto (fun i => rieszKernel N (α i) (x-y) / α i) atTop (𝓝 (edge N (dist x y))) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have ht := ha.mono_right nhdsWithin_le_nhds
  have hr := (tendsto_const_nhds (x:=dist x y)).rpow (ht.sub_const (N:ℝ)) (Or.inl hd.ne')
  rw [zero_sub] at hr
  apply (((rieszConstant_div_alpha_tendsto hn).comp ha).mul hr).congr'
  filter_upwards [ht.eventually_lt_const hn0] with i hi
  simp only [Function.comp_apply,rieszKernel_eq_norm_rpow hi,← dist_eq_norm]
  ring

theorem edge_order (hn : 1 ≤ N) (hR : 0 < R) (c x y : Space N)
    (hx : R < dist x c) (hy : R < dist y c) (hne : x ≠ y) :
    (R/dist y c)^(N:ℝ) * edge N (dist x (inversion c R y)) < edge N (dist x y) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hd := sphere_distance_gap c x y hR hx hy
  have H := rpow_lt_rpow_of_neg (dist_pos.mpr hne) hd (neg_neg_of_pos hn0)
  rw [Real.mul_rpow (div_nonneg dist_nonneg hR.le) dist_nonneg,
    Real.rpow_neg (div_nonneg dist_nonneg hR.le),←Real.inv_rpow (div_nonneg dist_nonneg hR.le),inv_div] at H
  unfold edge
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left H (one_div_pos.mpr (sphereCoefficient_pos hn))

theorem point_gain (hn : 1 ≤ N) (ha : Tendsto α atTop (𝓝[>] 0)) (hR : 0 < R)
    (c x y : Space N) (hx : R < dist x c) (hy : R < dist y c) (hne : x ≠ y)
    (h1 : Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (h2 : Tendsto (fun i => f i y) atTop (𝓝 (g y)))
    (h3 : Tendsto (fun i => f i (inversion c R x)) atTop (𝓝 (g (inversion c R x))))
    (h4 : Tendsto (fun i => f i (inversion c R y)) atTop (𝓝 (g (inversion c R y))))
    (hz : liminf (fun i => ENNReal.ofReal (gain (α i) c R (f i) x y)) atTop = 0) :
    0 ≤ (g x - kelvin (N:ℝ) c R g x) * (g y - kelvin (N:ℝ) c R g y) := by
  have ht := ha.mono_right nhdsWithin_le_nhds
  have hs : Tendsto (fun i => (N:ℝ)+α i) atTop (𝓝 (N:ℝ)) := by
    simpa only [add_zero] using ht.const_add (N:ℝ)
  have hk : Tendsto (fun i => (N:ℝ)-α i) atTop (𝓝 (N:ℝ)) := by
    simpa only [sub_zero] using ht.const_sub (N:ℝ)
  have hpx := div_pos hR (hR.trans hx)
  have hpy := div_pos hR (hR.trans hy)
  have h3' := ((tendsto_const_nhds (x:=R/dist x c)).rpow hs (Or.inl hpx.ne')).mul h3
  have h4' := ((tendsto_const_nhds (x:=R/dist y c)).rpow hs (Or.inl hpy.ne')).mul h4
  have hd : 0 < dist x (inversion c R y) := by
    have h := dist_nonneg.trans_lt (sphere_distance_gap c x y hR hx hy)
    exact pos_of_mul_pos_right h (div_nonneg dist_nonneg hR.le)
  have hv := ((tendsto_const_nhds (x:=R/dist y c)).rpow hk (Or.inl hpy.ne')).mul
    (kernel_limit hn ha hd)
  refine orient_limit (kernel_limit hn ha (dist_pos.mpr hne)) hv h1 h3' h2 h4'
    (edge_order hn hR c x y hx hy hne) ?_
  refine Eq.trans ?_ hz
  apply congrArg (fun z : ℕ → ENNReal => liminf z atTop)
  funext i
  apply congrArg ENNReal.ofReal
  unfold gain sphereQuartet
  rw [kelvin_spherePolar _ c hR _ (dist_pos.mp (hR.trans hx)),
      kelvin_spherePolar _ c hR _ (dist_pos.mp (hR.trans hy))]
  simp only [spherePolar,ite_eq_left hx.le,ite_eq_left hy.le,sortedQuartet,quartet,kelvin]
  ring
end Dot042
end
end

-- Tiny
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m p : ℝ} {f : Profile N}

theorem bounded_copy (hf : maxer (offset N) m f) :
    ∃ g : Profile N, f =ᵐ[volume] g ∧ Measurable g ∧ ∃ B : ℝ, 0 < B ∧ ∀ x, 0 ≤ g x ∧ g x ≤ B := by
  obtain ⟨u,hu,h⟩ := hf.2.1
  let B := max 1 (u 0)
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hm := hf.1.1
  refine ⟨fun x => min |hm.mk f x| B,?_,hm.measurable_mk.abs.min measurable_const,
    B,hb,fun x => ⟨le_min (abs_nonneg _) hb.le,min_le_right _ _⟩⟩
  filter_upwards [h,hf.1.2.1,hm.ae_eq_mk] with x hx hx' hx''
  rw [←hx'',abs_of_nonneg hx',hx]
  exact (min_eq_left ((hu (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg x))
    (norm_nonneg x)).trans (le_max_right _ _))).symm

theorem deficit_limit (hn : 1 ≤ N) (hp : 1 < p)
    (hf : maxer (offset N) (2/p) f) :
    Tendsto (fun α => (sharpExt N α - rieszDensityEnergy N α f)/α)
      (𝓝[>] 0) (𝓝 (threshold N - literalJ (offset N) f)) := by
  have hg := ((maxer_iff hn hp _).mp hf).1
  rw [literalJ_eq hn _ hg.2.1 hg.1.moment_two,offset_eq hn,sub_self,add_zero]
  have hu := (sharp_deriv hn).tendsto_slope_zero.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
  have hz : sharpExt N 0 = 1 := by simp [sharpExt, factor_zero hn]
  simp only [zero_add,hz,smul_eq_mul] at hu
  apply (hu.sub (full_class_pairEnergy_first_order_tendsto hn hp hg.1 hg.2.1)).congr
  intro α
  unfold rieszDensityEnergy
  ring

theorem tiny_gain (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Profile N, f =ᵐ[volume] g ∧ ∃ α : ℝ, 0 < α ∧ α < ε ∧
      ∀ c : Space N, ∀ R : ℝ, 0 < R → SmallGain (outside c R) (gain α c R g)
        (threshold N - literalJ (offset N) f + ε) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  have hmf : maxer (offset N) (2/(2/m)) f := by rwa [show 2/(2/m) = m by field_simp]
  have hg := ((maxer_iff hn hp _).mp hmf).1.1
  have hd := (deficit_limit hn hp hmf).eventually_lt_const (lt_add_of_pos_right _ he)
  have hw : ∀ᶠ α in 𝓝[>] (0:ℝ), α < alphaZeroWindow N (2/m) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ α in 𝓝[>] (0:ℝ), α < min 2 (N:ℝ) :=
    (gt_mem_nhds (by positivity : (0:ℝ) < min 2 (N:ℝ))).filter_mono nhdsWithin_le_nhds
  have htiny : ∀ᶠ α in 𝓝[>] (0:ℝ), α < ε :=
    (gt_mem_nhds he).filter_mono nhdsWithin_le_nhds
  obtain ⟨α,ha,ha',hw',han,hdef⟩ :=
    ((show ∀ᶠ α in 𝓝[>] (0:ℝ), 0 < α from self_mem_nhdsWithin).and (htiny.and (hw.and (hs.and hd)))).exists
  have ha0 : 0 < α := ha
  have hpar := zeroParameters_isAdmissible hn hp le_rfl ha0 hw'.le
  have hmt : 2/(2/m) < index N α := by
    unfold index
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [hw'.trans (alphaZeroWindow_lt_critical hn hp)]
  have ht : index N α < 2 := by
    unfold index
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨hI,hp',hle⟩ := between_mass hg (by positivity) hmt ht
  obtain ⟨g,heq,hgm,B,hb,hc⟩ := bounded_copy hf
  have hpow : (fun x => |f x| ^ index N α) =ᵐ[volume] fun x => (g x)^index N α := by
    filter_upwards [heq] with x hx
    rw [hx,abs_of_nonneg (hc _).1]
  rw [integral_congr_ae hpow] at hp' hle
  have hD : rieszDensityEnergy N α f = rieszDensityEnergy N α g := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae heq,
      Measure.quasiMeasurePreserving_snd.ae heq] with z h₁ h₂
    unfold pairIntegrand
    rw [h₁,h₂]
  rw [hD] at hdef
  refine ⟨g,heq,α,ha0,ha',?_⟩
  intro c R hR
  have h := gain_bound hn ha0 han hpar hR c hgm hb hc (hI.congr hpow) hp' hle
  exact ⟨h.1,h.2.1,h.2.2.trans hdef.le⟩
end Dot042
end
end

-- Endpoint
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ}

theorem order_limit (hn : 1 ≤ N) : OrderLimit N := by
  intro m f g _ hf he hJ c _ R hR
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let ε := fun i : ℕ => 1 / ((i:ℝ)+1)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F heq α ha ha' hgain using fun i => tiny_gain hn (by linarith [(hf i).1] : 0 < m i)
    (hf i).2.1 (hf i).2.2 (show 0 < ε i by unfold ε; positivity)
  have hat : Tendsto α atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall ha⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => (ha i).le) (fun i => (ha' i).le)
  have hF : ∀ᵐ x, Tendsto (fun i => F i x) atTop (𝓝 (g x)) := by
    filter_upwards [he,ae_all_iff.mpr heq] with x hx hx'
    exact hx.congr hx'
  have hb : Tendsto (fun i => threshold N - literalJ (offset N) (f i) + ε i) atTop (𝓝 0) := by
    simpa only [sub_self,zero_add] using (hJ.const_sub (threshold N)).add ht
  have hz := double_vanish (fun i => hgain i c R hR) hb
  let μ := outside c R
  let d := fun x => g x - kelvin (N:ℝ) c R g x
  have hI := inversion_ae hn hR c hF
  have hpair : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ d x * d y := by
    filter_upwards [outside_ae c R,hz,ae_restrict_of_ae hF,ae_restrict_of_ae hI] with x hx hxz h1 h3
    filter_upwards [outside_ae c R,hxz,ae_restrict_of_ae hF,ae_restrict_of_ae hI,
      ae_restrict_of_ae (volume.ae_ne x)] with y hy hyz h2 h4 hyx
    exact point_gain hn hat hR c x y hx hy hyx.symm h1 h2 h3 h4 hyz
  by_cases h : ∀ᵐ x ∂μ, 0 ≤ d x
  · exact Or.inl (h.mono fun _ hh => sub_nonneg.mp hh)
  right
  by_contra hh
  apply h
  filter_upwards [hpair] with x hx
  by_contra! hxneg
  apply hh
  filter_upwards [hx] with y hy
  exact sub_nonpos.mp (le_of_not_gt fun hypos => (mul_neg_of_neg_of_pos hxneg hypos).not_ge hy)

theorem identify_limit (hn : 1 ≤ N) : Identify N := by
  intro m f g hm hf hc hp hg hle he
  have hgm := recover_mass hn hm hf hg hle he
  have hs := strong_of_unit hn hf hg hp hgm he
  obtain ⟨hint,hent⟩ := entropy_limit hn hm hf hg hp hgm he
  obtain ⟨a,ha,heq⟩ := order_shape hn (order_limit hn) m f g hm hf hc hp hg hgm he hs
    hint hent (value_limit hn hm hf)
  exact unique_scale hn hent ha heq

theorem endpoint_limit (hn : 1 ≤ N) : Limit N :=
  limit_of_concentration hn (concentration_of_identify hn (identify_limit hn))

theorem only_uniqueness (hu : ∀ N, 1 ≤ N → NearUnique N) : Frozen042 :=
  assemble hu (fun _ hn => endpoint_limit hn)
end Dot042
end
end
