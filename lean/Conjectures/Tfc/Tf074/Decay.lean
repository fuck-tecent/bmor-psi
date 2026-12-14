import Conjectures.Tfc.Tf074.Base
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. Added a two-profile power estimate. -/
open TF075Prior TF075Prior.TfcTf000 TF075Prior.Scout072 MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Near75
variable {a p q : ℕ → ℝ} {v : ℕ → X → ℝ} {m : X → ℝ}

open HardCap

/- Radial estimate adapted from Tf024.InitialDecay by team109 and
Tf039.CriticalProfileRadialEnvelope by epiclolia. The two moments give
separate powers without interpolating the moving exponent. -/
private lemma decay_radial {w : X → ℝ} (hw : RadialBoundary.WeakRadialWitness w)
    {r L C : ℝ} (hr : 1 ≤ r) (hC : 1 ≤ C) (hL : L / AlphaZero.unitVolume 3 ≤ C)
    (hmem : MemLp w (ENNReal.ofReal r) volume) (hm : localLq r w ≤ L) :
    ∀ᵐ x ∂volume, x ≠ 0 → w x ≤ C * ‖x‖ ^ (-3 / r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hC0 := zero_le_one.trans hC
  have hn : 1 ≤ (3:ℕ) := by decide
  filter_upwards [hw.ae_eq] with x hx hne
  have hx0 := norm_pos_iff.mpr hne
  have h := CriticalProfile.radial_power_integral_bound hn hr0 hx0 hmem hw.antitone
    hw.nonnegative (OriginalRearrangement.weakRadialWitness_ae_radialRepresentative hn hw)
  rw [CriticalProfile.ball_real_eq hx0] at h
  rw [hx]
  apply (Real.rpow_le_rpow_iff (hw.nonnegative _ hx0)
    (mul_nonneg hC0 (Real.rpow_nonneg hx0.le _)) hr0).mp
  rw [Real.mul_rpow hC0 (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le,
    div_mul_cancel₀ _ hr0.ne', Real.rpow_neg hx0.le, ← div_eq_mul_inv,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  apply (le_div_iff₀ (pow_pos hx0 _)).mpr
  have hcr : C ≤ C^r := by
    simpa using Real.rpow_le_rpow_of_exponent_le hC hr
  refine le_trans ?_ (hL.trans hcr)
  apply (le_div_iff₀ (AlphaZero.unitVolume_pos 3)).mpr
  rw [mul_assoc]
  exact h.trans hm

private lemma decay_initial (hp : Profiles a p q v) (hm : BoundedMom p q v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n, ∀ᵐ x ∂volume, x ≠ 0 →
      v n x ≤ C * ‖x‖ ^ (-1.5 : ℝ) ∧
      (‖x‖ ≤ 1 → v n x ≤ C * ‖x‖ ^ (-0.3 : ℝ)) := by
  obtain ⟨L,_,hL⟩ := hm
  let C := max 1 (L / AlphaZero.unitVolume 3)
  have hC : 1 ≤ C := le_max_left _ _
  have hCL : L / AlphaZero.unitVolume 3 ≤ C := le_max_right _ _
  refine ⟨C,hC,?_⟩
  intro n
  have hs := (hp.gr n).isSolution
  obtain ⟨hw⟩ := centered_witness hs.2.1 (hp.cen n)
  have h2 : localLq 2 (v n) ≤ L := by
    have he : localLq 2 (v n) = massL2 (v n) := by
      simp [localLq,massL2,absPow]
    rw [he]
    exact le_trans (le_add_of_nonneg_right
      (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (v n x)) (q n)))) (hL n)
  have hq : localLq (q n) (v n) ≤ L :=
    le_trans (le_add_of_nonneg_left (integral_nonneg (fun x => sq_nonneg |v n x|))) (hL n)
  have hq0 := hp.qb n
  have hl := decay_radial hw (by norm_num : (1:ℝ) ≤ 2) hC hCL
    (by simp; exact hs.1.1) h2
  have hu := decay_radial hw (by linarith : 1 ≤ q n) hC hCL hs.1.2 hq
  filter_upwards [hl,hu] with x hx hy hne
  refine ⟨by simpa only [show (-3:ℝ)/2 = -1.5 by norm_num] using hx hne,?_⟩
  intro h
  apply (hy hne).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  apply Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hne) h
  exact (le_div_iff₀ (by linarith : 0 < q n)).mpr (by linarith)

private lemma decay_factor (hp : Profiles a p q v) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n, rieszConstant 3 (a n) ≤ K := by
  obtain ⟨R,hR⟩ := (constant_tendsto hp.al).bddAbove_range
  exact ⟨max 1 R,le_max_left _ _,fun n => (hR (mem_range_self n)).trans (le_max_right _ _)⟩

private lemma decay_kernel (hp : Profiles a p q v) (n : ℕ) {K : ℝ}
    (hK : rieszConstant 3 (a n) ≤ K) (x : X) :
    rieszKernel 3 (a n) x ≤ K * ‖x‖ ^ (a n - 3) := by
  have ha : a n < ((3:ℕ):ℝ) := by push_cast; linarith [(hp.ab n).2]
  rw [rieszKernel_eq_norm_rpow ha]
  push_cast
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (norm_nonneg _) _)

private lemma decay_product (hp : Profiles a p q v) (n : ℕ) (x : X)
    {K C b d : ℝ} (hK : 1 ≤ K) (hk : rieszConstant 3 (a n) ≤ K) (hC : 1 ≤ C)
    (hr : 0 < ‖x‖) (hv : v n x ≤ C * ‖x‖ ^ b)
    (he : ‖x‖ ^ (a n - 3 + b * p n) ≤ ‖x‖ ^ (-d)) :
    rieszKernel 3 (a n) (0 - x) * absPow (p n) (v n) x ≤ K * C^2 * ‖x‖ ^ (-d) := by
  have hC0 := zero_le_one.trans hC
  have hK0 := zero_le_one.trans hK
  have hp0 := hp.pb n
  have hx := hp.pos n x
  have h := decay_kernel hp n hk (0-x)
  rw [zero_sub,norm_neg] at h
  have hd := Real.rpow_le_rpow hx.le hv (show 0 ≤ p n by linarith [hp0.1])
  rw [Real.mul_rpow hC0 (Real.rpow_nonneg hr.le _),← Real.rpow_mul hr.le] at hd
  have hc : C ^ (p n) ≤ C^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hC (by linarith [hp0.2])
  rw [absPow,abs_of_pos hx,zero_sub]
  calc
    _ ≤ K * ‖x‖ ^ (a n - 3) * (C^2 * ‖x‖ ^ (b * p n)) :=
      mul_le_mul h (hd.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hr.le _)))
        (Real.rpow_nonneg hx.le _) (mul_nonneg hK0 (Real.rpow_nonneg hr.le _))
    _ = K * C^2 * ‖x‖ ^ (a n - 3 + b * p n) := by rw [Real.rpow_add hr]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg hK0 (sq_nonneg C))

private lemma decay_scalar (hp : Profiles a p q v) (n : ℕ) (x : X) {B b d r : ℝ}
    (hB : 1 ≤ B) (hr : 1 ≤ r) (hbd : b * (2-p n) ≤ d)
    (hpot : potential (cfg75 (a n) (p n) (q n)) (v n) x ≤ B * r ^ (-d)) :
    v n x ≤ B^3 * r ^ (-b) := by
  have hB0 := zero_le_one.trans hB
  have hr0 := zero_le_one.trans hr
  have hp2 : p n < 2 := by linarith [(hp.pb n).2]
  have hv := hp.pos n x
  have h := continuous_ground_law (hp.gr n) hp2 (hp.cont n) (hp.pos n) x
  have he : (v n x) ^ (2-p n) ≤ B * r ^ (-d) := by
    rw [h] at hpot
    exact le_trans (le_add_of_nonneg_right (Real.rpow_nonneg hv.le _)) hpot
  apply (Real.rpow_le_rpow_iff hv.le (by positivity) (sub_pos.mpr hp2)).mp
  rw [Real.mul_rpow (pow_nonneg hB0 _) (Real.rpow_nonneg hr0 _),
    ← Real.rpow_natCast_mul hB0, ← Real.rpow_mul hr0]
  apply he.trans
  have hconst : B ≤ B ^ (((3:ℕ):ℝ) * (2-p n)) := by
    have hh : 1 ≤ ((3:ℕ):ℝ) * (2-p n) := by push_cast; linarith [(hp.pb n).2]
    simpa using Real.rpow_le_rpow_of_exponent_le hB hh
  exact mul_le_mul hconst (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
    (Real.rpow_nonneg hr0 _) (hB0.trans hconst)

private lemma decay_peak (hp : Profiles a p q v) (hm : BoundedMom p q v) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n, ∀ᵐ x ∂volume, v n x ≤ M := by
  obtain ⟨K,hK,hk⟩ := decay_factor hp
  obtain ⟨C,hC,hc⟩ := decay_initial hp hm
  let W (x : X) := innerWeight 2.7 1 x + outerWeight 4 x
  let B := max 1 (∫ y, K * C^2 * W y)
  have hB : 1 ≤ B := le_max_left _ _
  have hW : Integrable W volume :=
    (inner_weight_integrable (N:=3) (by decide) (d:=2.7) (by norm_num) 1).add
      (outer_weight_integrable (N:=3) (by decide) (d:=4) (by norm_num))
  refine ⟨B^3,one_le_pow₀ hB,?_⟩
  intro n
  have hpc : potential (cfg75 (a n) (p n) (q n)) (v n) 0 ≤ B := by
    apply le_trans _ (le_max_right _ _)
    apply integral_mono_ae ((hp.gr n).isSolution.potential_row_integrable (hp.gr n).isAdmissible 0)
      (hW.const_mul _)
    filter_upwards [hc n,volume.ae_ne (0:X)] with y hy hne
    have hr := norm_pos_iff.mpr hne
    have hkc : 0 ≤ K * C^2 := mul_nonneg (zero_le_one.trans hK) (sq_nonneg _)
    rcases lt_or_ge ‖y‖ 1 with h | h
    · have he : ‖y‖ ^ (a n - 3 + (-0.3) * p n) ≤ ‖y‖ ^ (-(2.7:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hr h.le (by linarith [(hp.ab n).1,(hp.pb n).2])
      apply (decay_product hp n y hK (hk n) hC hr ((hy hne).2 h.le) he).trans
      apply mul_le_mul_of_nonneg_left _ hkc
      have hw : innerWeight 2.7 1 y = ‖y‖ ^ (-(2.7:ℝ)) :=
        indicator_of_mem (show y ∈ Metric.ball (0:X) 1 by simpa using h) _
      exact hw.ge.trans (le_add_of_nonneg_right (outer_nonneg _ _))
    · have he : ‖y‖ ^ (a n - 3 + (-1.5) * p n) ≤ ‖y‖ ^ (-(4:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h (by linarith [(hp.ab n).2,(hp.pb n).1])
      apply (decay_product hp n y hK (hk n) hC hr (hy hne).1 he).trans
      apply mul_le_mul_of_nonneg_left _ hkc
      have hw : outerWeight 4 y = ‖y‖ ^ (-(4:ℝ)) :=
        indicator_of_mem (show ‖y‖ ∈ Ici (1:ℝ) from h) _
      exact hw.ge.trans (le_add_of_nonneg_left (inner_nonneg _ _ _))
  have hb : v n 0 ≤ B^3 := by
    simpa using decay_scalar hp n 0 (d:=0) (b:=0) hB (le_refl 1) (by simp) (by simpa using hpc)
  filter_upwards [hp.peak n] with x hx
  exact hx.trans hb

/- The comparison uses the two fixed powers from Tf024.ScaledIntegral by
team109. Only the powers vary, so their constants can be kept fixed. -/
private lemma decay_row {d k : ℝ} (hd : 1.1 < d) (hd' : d < 3)
    (hk : 1.9 ≤ k) (hk' : k < 3) {x : X} (hx : 1 ≤ ‖x‖) :
    Integrable (powerRow k d x) volume ∧
    (∫ y, powerRow k d x y) ≤ |massMajorant 3 k d| * ‖x‖ ^ (-(d-1.1)) := by
  have hx0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  obtain ⟨hi,h⟩ := scaled_row_integral (N:=3) (by decide) (k:=k) (d:=d)
    (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) hx0
  refine ⟨hi,h.trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith))
    (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)

private lemma decay_kernel_split (hp : Profiles a p q v) (n : ℕ) {K : ℝ}
    (hK : 1 ≤ K) (hk : rieszConstant 3 (a n) ≤ K) {z : X} (hz : z ≠ 0) :
    rieszKernel 3 (a n) z ≤ K * (‖z‖ ^ (-(1.9:ℝ)) + ‖z‖ ^ (-(2.1:ℝ))) := by
  apply (decay_kernel hp n hk z).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
  rcases le_total ‖z‖ 1 with h|h
  · exact le_trans
      (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz) h (by linarith [(hp.ab n).1]))
      (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
  · exact le_trans
      (Real.rpow_le_rpow_of_exponent_le h (by linarith [(hp.ab n).2]))
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))

private lemma decay_potential (hp : Profiles a p q v) (n : ℕ) {K D d : ℝ}
    (hK : 1 ≤ K) (hk : rieszConstant 3 (a n) ≤ K) (hD : 0 ≤ D)
    (hd : 1.1 < d) (hd' : d < 3)
    (hden : ∀ᵐ y ∂volume, absPow (p n) (v n) y ≤ D * ‖y‖ ^ (-d))
    {x : X} (hx : 1 ≤ ‖x‖) :
    potential (cfg75 (a n) (p n) (q n)) (v n) x ≤
      K * D * (|massMajorant 3 1.9 d| + |massMajorant 3 2.1 d|) * ‖x‖ ^ (-(d-1.1)) := by
  obtain ⟨hi,ha⟩ := decay_row hd hd' (k:=1.9) (by norm_num) (by norm_num) hx
  obtain ⟨hj,hb⟩ := decay_row hd hd' (k:=2.1) (by norm_num) (by norm_num) hx
  have hK0 := zero_le_one.trans hK
  calc
    _ ≤ ∫ y, (K * D) * (powerRow 1.9 d x y + powerRow 2.1 d x y) := by
      apply integral_mono_ae ((hp.gr n).isSolution.potential_row_integrable (hp.gr n).isAdmissible x)
        ((hi.add hj).const_mul _)
      filter_upwards [hden,volume.ae_ne x] with y hy hyx
      have h := decay_kernel_split hp n hK hk (sub_ne_zero.mpr hyx.symm)
      refine (mul_le_mul h hy (Real.rpow_nonneg (abs_nonneg (v n y)) _)
        (mul_nonneg hK0 (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _)))).trans_eq ?_
      change _ = K * D * (powerRow 1.9 d x y + powerRow 2.1 d x y)
      unfold powerRow
      ring
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hi hj, mul_assoc (K * D), add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add ha hb) (mul_nonneg hK0 hD)

private def Decays (v : ℕ → X → ℝ) (b : ℝ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n, ∀ᵐ x ∂volume,
    v n x ≤ C ∧ (x ≠ 0 → v n x ≤ C * ‖x‖ ^ (-b))

private lemma decay_first (hp : Profiles a p q v) (hm : BoundedMom p q v) : Decays v 1.5 := by
  obtain ⟨C,hC,hc⟩ := decay_initial hp hm
  obtain ⟨M,_,hm'⟩ := decay_peak hp hm
  refine ⟨max C M,hC.trans (le_max_left _ _),?_⟩
  intro n
  filter_upwards [hc n,hm' n] with x hx h
  exact ⟨h.trans (le_max_right _ _),fun hne =>
    (hx hne).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))⟩

private lemma decay_square {C s : ℝ} (hC : 1 ≤ C) (hs : s ≤ 2) : C ^ s ≤ C^2 := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hC hs

private lemma decay_power {b C u r s d : ℝ} (hC : 1 ≤ C) (hs : 0 < s) (hs' : s ≤ 2)
    (hd : 0 < d) (hdb : d ≤ s * b) (hr : 0 < r)
    (hu : 0 ≤ u) (hv : u ≤ C) (hw : u ≤ C * r ^ (-b)) :
    |u| ^ s ≤ C^2 * r ^ (-d) := by
  have hh := density_power_bound hu hv (zero_le_one.trans hC) hr hs hd hdb hw
  rw [max_self] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (decay_square hC hs') (Real.rpow_nonneg hr.le _))

/- Varying parameters version of Tf024.DecayStep by team109. -/
private lemma decay_step (hp : Profiles a p q v) {b d t : ℝ} (hb : Decays v b)
    (hd : 1.1 < d) (hd' : d < 3) (ht : 0 < t)
    (hdb : ∀ n, d ≤ p n * b) (htd : ∀ n, t * (2-p n) ≤ d-1.1) : Decays v t := by
  obtain ⟨C,hC,hc⟩ := hb
  obtain ⟨K,hK,hk⟩ := decay_factor hp
  let B := max 1 (K * C^2 * (|massMajorant 3 1.9 d| + |massMajorant 3 2.1 d|))
  have hB : 1 ≤ B := le_max_left _ _
  let F := max C (B^3)
  have hF : 1 ≤ F := hC.trans (le_max_left _ _)
  refine ⟨F,hF,?_⟩
  intro n
  have hden : ∀ᵐ y ∂volume, absPow (p n) (v n) y ≤ C^2 * ‖y‖ ^ (-d) := by
    filter_upwards [hc n, volume.ae_ne (0:X)] with y hy hn
    exact decay_power hC (by linarith [(hp.pb n).1]) (by linarith [(hp.pb n).2])
      (by linarith) (hdb n) (norm_pos_iff.mpr hn) (hp.pos n y).le hy.1 (hy.2 hn)
  filter_upwards [hc n] with x hx
  have hxF : v n x ≤ F := hx.1.trans (le_max_left _ _)
  refine ⟨hxF,?_⟩
  intro hne
  rcases le_total ‖x‖ 1 with h | h
  · exact hxF.trans (le_mul_of_one_le_right (zero_le_one.trans hF)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hne) h (by linarith)))
  · have hpot := decay_potential hp n hK (hk n) (sq_nonneg C) hd hd' hden h
    have hh := decay_scalar hp n x hB h (htd n)
      (hpot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (norm_nonneg _) _)))
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))

private lemma decay_full (hp : Profiles a p q v) (hm : BoundedMom p q v) : Decays v 3.6 := by
  have h := decay_step hp (decay_first hp hm) (d:=2.2) (t:=2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun n => by linarith [(hp.pb n).1]) (fun n => by linarith [(hp.pb n).1])
  exact decay_step hp h (d:=2.95) (by norm_num) (by norm_num) (by norm_num)
    (fun n => by linarith [(hp.pb n).1]) (fun n => by linarith [(hp.pb n).1])

/- The common bound uses the integrable function from Tf072.CompactLimit
by kamyururi. Even the exponent 2p-2 has (2p-2) * 3.6 greater than 7/2. -/
private lemma decay_guard {g : X → ℝ} (hg : Guard g) {D : ℝ} (hD : 0 ≤ D) :
    Guard (fun x => D * g x) := by
  obtain ⟨R,hR,hr⟩ := hg.bd
  refine ⟨hg.integ.const_mul D,fun x => mul_nonneg hD (hg.nn _),
    ⟨D*R,mul_nonneg hD hR,fun x => mul_le_mul_of_nonneg_left (hr _) hD⟩,?_⟩
  simpa only [mul_zero] using hg.decay.const_mul D

private lemma decay_coef {r s : ℝ} (hr : 1.49 ≤ r ∧ r ≤ 1.51) (hs : 10 ≤ s)
    (w : X → ℝ) (x : X) : |coef r s w x| ≤ 4 * |w x| ^ (2*r-2) := by
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have h₁ := Real.rpow_nonneg (abs_nonneg (w x)) (2*r-2)
  have h₂ := Real.rpow_nonneg (abs_nonneg (w x)) (s-2)
  have h₃ := mul_nonneg (show 0 ≤ s-r by linarith [hr.2]) h₂
  have hd : 0 < (2-r)+(s-r)*|w x|^(s-2) := by linarith [hr.2]
  rw [coef,abs_of_nonneg (div_nonneg (mul_nonneg hr0 h₁) hd.le)]
  apply (div_le_iff₀ hd).mpr
  rw [mul_right_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith [hr.2]) h₁

theorem envelope (hp : Profiles a p q v) (hm : BoundedMom p q v) :
    ∃ m, Envelope p q v m := by
  obtain ⟨C,hC,hc⟩ := decay_full hp hm
  let g (x : X) := C^2 * fbound 1 x
  have hg : Guard g := decay_guard (fbound_guard zero_le_one) (sq_nonneg C)
  have hpow (n : ℕ) (s : ℝ) (hs : 0.98 ≤ s) (hs' : s ≤ 2) :
      ∀ᵐ x ∂volume, |v n x| ^ s ≤ g x := by
    have hs0 : 0 < s := by linarith
    filter_upwards [hc n] with x hx
    unfold g
    rcases lt_or_ge ‖x‖ 1 with h|h
    · rw [fbound_inner 1 x h, abs_of_pos (hp.pos n x)]
      exact (Real.rpow_le_rpow (hp.pos n x).le hx.1 hs0.le).trans
        ((decay_square hC hs').trans (le_mul_of_one_le_right (sq_nonneg C) (by norm_num)))
    · rw [fbound_outer 1 x h, one_mul, neg_div]
      have hr := zero_lt_one.trans_le h
      exact decay_power hC hs0 hs' (by norm_num) (by linarith : (7:ℝ)/2 ≤ s * 3.6)
        hr (hp.pos n x).le hx.1 (hx.2 (norm_pos_iff.mp hr))
  have h4 (x : X) : g x ≤ 4 * g x :=
    le_mul_of_one_le_left (hg.nn x) (by norm_num)
  refine ⟨fun x => 4 * g x,decay_guard hg (by norm_num),?_,?_,?_,?_⟩
  · intro n
    refine ⟨(hp.cont n).aestronglyMeasurable,?_⟩
    filter_upwards [hpow n 1 (by norm_num) (by norm_num)] with x hx
    rw [Real.rpow_one] at hx
    exact hx.trans (h4 _)
  · intro n
    refine ⟨((hp.cont n).measurable.abs.pow_const (p n)).aestronglyMeasurable,?_⟩
    filter_upwards [hpow n (p n) (by linarith [(hp.pb n).1]) (by linarith [(hp.pb n).2])]
      with x hx
    rw [absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hx.trans (h4 _)
  · intro n
    filter_upwards [hpow n (2*p n-2) (by linarith [(hp.pb n).1]) (by linarith [(hp.pb n).2])] with x hx
    exact mul_le_mul_of_nonneg_left hx (by norm_num)
  · intro n
    have hv := (hp.cont n).measurable
    have hcoef : Measurable (coef (p n) (q n) (v n)) := by
      unfold coef
      fun_prop
    refine ⟨hcoef.aestronglyMeasurable,?_⟩
    filter_upwards [hpow n (2*p n-2) (by linarith [(hp.pb n).1]) (by linarith [(hp.pb n).2])]
      with x hx
    exact (decay_coef (hp.pb n) (hp.qb n) (v n) x).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num))

end Near75
