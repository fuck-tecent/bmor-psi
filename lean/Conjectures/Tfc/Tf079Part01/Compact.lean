import Conjectures.Tfc.Tf079Part01.Riesz
import Conjectures.Tfc.Tf039.CriticalProfileHelly

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TfcTf000

namespace Spectral079.Compact
variable {a : Parameters} {u v : Profile a.N} {N : ℕ}


def Central (f : Profile N) : Prop :=
  ∃ g : ℝ → ℝ, AntitoneOn g (Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x-0‖

def Ground (a : Parameters) (f : Profile a.N) : Prop :=
  IsGroundState a f ∧ Central f

theorem ground_edge (hp : 2 < a.p) (h : Ground a u) :
    ∃ R L : ℝ, 0 < R ∧ 0 < L ∧ L^(a.q-2) = a.q*(a.p-2)/(2*(a.q-a.p)) ∧
      (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) ∧
      (∀ᵐ x ∂coreMeasure a.N R, L ≤ u x) := by
  have ha := h.1.isAdmissible
  have hs := h.1.isSolution
  exact edge_of_ground ha.1 ha.alpha_pos ha.alpha_lt_N hp ha.2.2.2.2 hs.1.1 hs.1.2 hs.2.2.1
    ((pohozaev_eq_localEnergy a u).symm.trans h.1.isPohozaevCompetitor.2.2)
    hs.2.1 hs.2.2.2 (fun w hw => h.1.minimizes w
      ⟨⟨hw.1,hw.2.1⟩,hw.2.2.1,(pohozaev_eq_localEnergy a w).trans hw.2.2.2⟩) h.2

theorem big_ball (hN : 1 ≤ N) (m : ℝ) :
    ∃ R : ℝ, 0 < R ∧ m < volume.real (ball (0:Space N) R) := by
  let : NeZero N := ⟨by omega⟩
  have hvol : 0 < volume.real (ball (0:Space N) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hd : Module.finrank ℝ (Space N) ≠ 0 := by simp [Spectral079.Space, NeZero.ne N]
  obtain ⟨R,hR,hcomp⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_pow_atTop hd).eventually
      (eventually_gt_atTop (m / volume.real (ball (0:Space N) 1))))).exists
  refine ⟨R,hR,?_⟩
  rw [measureReal_def, Measure.addHaar_ball volume _ hR.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  exact (div_lt_iff₀ hvol).mp hcomp

def Confined (R : ℝ) (f : Profile N) : Prop :=
  ∀ᵐ x ∂volume, x ∉ ball (0:Space N) R → f x = 0

theorem common_ball (hp : 2 < a.p) (hv : Ground a v) :
    ∃ R : ℝ, 0 < R ∧ ∀ w, Ground a w → Confined R w := by
  have ha := hv.1.isAdmissible
  obtain ⟨_,L,_,hL,hbal,-⟩ := ground_edge hp hv
  obtain ⟨R,hR,hbound⟩ := big_ball ha.1 (massL2 v / L^2)
  have hstrict := (div_lt_iff₀ (pow_pos hL 2)).mp hbound
  refine ⟨R,hR,?_⟩
  intro w hw
  obtain ⟨r,l,hr,hl,hbal',hocc,hjump⟩ := ground_edge hp hw
  have hlL : l = L := le_antisymm
    ((Real.rpow_le_rpow_iff hl.le hL.le (sub_pos.mpr ha.q_gt_two)).mp (hbal'.trans hbal.symm).le)
    ((Real.rpow_le_rpow_iff hL.le hl.le (sub_pos.mpr ha.q_gt_two)).mp (hbal.trans hbal'.symm).le)
  subst l
  have hrR : r ≤ R := by
    by_contra! h
    have hmass : Integrable (fun x => |w x| ^ 2) volume :=
      hw.1.isSolution.1.massL2_integrable
    have hle : volume.real (ball (0:Space a.N) R) * L^2 ≤ massL2 w := by
      rw [← smul_eq_mul, ← setIntegral_const]
      apply le_trans _ (setIntegral_le_integral (s:=ball (0:Space a.N) R) hmass
        (Eventually.of_forall fun x => sq_nonneg _))
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg L) hmass.restrict
      apply (ae_restrict_iff' measurableSet_ball).mpr
      filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hjump] with x hx
      intro hxR
      exact pow_le_pow_left₀ hL.le
        ((hx (ball_subset_ball h.le hxR)).trans (le_abs_self _)) _
    exact hstrict.not_ge (hle.trans_eq (hw.1.common_massL2 hv.1))
  filter_upwards [hocc,hw.1.isSolution.2.1] with x hx hnn
  intro hn
  exact le_antisymm (le_of_not_gt fun hx' =>
    hn (mem_ball_zero_iff.mpr ((hx.mp hx').trans_le hrR))) hnn

end Spectral079.Compact
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TfcTf000

namespace Spectral079.Compact
variable {a : Parameters} {u v : Profile a.N} {N : ℕ}


/-- A power strictly below the gap q-p is sufficient because q > 2Np/(N+α). -/
theorem gain (ha : a.IsAdmissible) :
    ∃ d t : ℝ, 0 < d ∧ d < a.p ∧ a.p-d < a.q-a.p ∧
      t.HolderConjugate (a.q/d) ∧ ((a.N:ℝ)-a.alpha)*t < (a.N:ℝ) := by
  have hN := ha.N_pos_real
  have hq := ha.q_pos
  have hpq := ha.q_gt_p
  have hplus := ha.N_add_alpha_pos
  have hs : 2*a.p-a.q < a.alpha*a.q/(a.N:ℝ) := by
    rw [lt_div_iff₀ hN]
    nlinarith [(div_lt_iff₀ hplus).mp ha.2.2.2.2]
  have hα := ha.alpha_pos
  have hgap : max 0 (2*a.p-a.q) < min a.p (a.alpha*a.q/(a.N:ℝ)) :=
    max_lt (lt_min ha.p_pos (by positivity)) (lt_min (by linarith) hs)
  obtain ⟨d,hd1,hd2⟩ := exists_between hgap
  obtain ⟨hd0,hdgap⟩ := max_lt_iff.mp hd1
  obtain ⟨hdp,hdα⟩ := lt_min_iff.mp hd2
  have hdq := sub_pos.mpr (hdp.trans hpq)
  refine ⟨d,a.q/(a.q-d),hd0,hdp,by linarith,?_,?_⟩
  · apply Real.holderConjugate_iff.mpr
    refine ⟨(one_lt_div hdq).mpr (by linarith),?_⟩
    rw [inv_div,inv_div,← add_div,sub_add_cancel,div_self hq.ne']
  · rw [← mul_div_assoc, div_lt_iff₀ hdq]
    nlinarith [(lt_div_iff₀ hN).mp hdα]

theorem young_gain {p q d t M k z : ℝ} (hq : 0 < q) (hd : 0 < d) (hdp : d < p)
    (hc : t.HolderConjugate (q/d)) (hk : 0 ≤ k) (hz : 0 ≤ z) (hm : z ≤ M) :
    k * z^p ≤ M^(p-d) * (k^t + z^q) := by
  have ht := (Real.holderConjugate_iff.mp hc).1
  have htd := (Real.holderConjugate_iff.mp hc.symm).1
  have hy : k*z^d ≤ k^t + z^q := by
    have hy' := Real.young_inequality_of_nonneg hk (Real.rpow_nonneg hz d) hc
    rw [← Real.rpow_mul hz,mul_div_cancel₀ _ hd.ne'] at hy'
    exact hy'.trans (add_le_add
      (div_le_self (Real.rpow_nonneg hk _) ht.le)
      (div_le_self (Real.rpow_nonneg hz _) htd.le))
  calc
    k*z^p = z^(p-d) * (k*z^d) := by
      rw [← mul_assoc, mul_comm _ k,mul_assoc, ← Real.rpow_add_of_nonneg hz (sub_nonneg.mpr hdp.le) hd.le,
        sub_add_cancel]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hz hm (sub_nonneg.mpr hdp.le)) hy
      (mul_nonneg hk (Real.rpow_nonneg hz _)) (Real.rpow_nonneg (hz.trans hm) _)

theorem powered_rows (ha : a.IsAdmissible) {t : ℝ}
    (ht : ((a.N:ℝ)-a.alpha)*t < (a.N:ℝ)) (R : ℝ) :
    ∃ B : ℝ, RowData (coreMeasure a.N R)
      (fun x y => (rieszKernel a.N a.alpha (x-y))^t) B := by
  let K := rieszKernel a.N a.alpha
  have hm : Measurable K := rieszKernel_measurable _ _
  have hn : ∀ x, 0 ≤ K x := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N
  have hdim : 1 ≤ Module.finrank ℝ (Space a.N) := by
    simpa [Spectral079.Space] using ha.1
  have hs : ((a.N:ℝ)-a.alpha)*t < (Module.finrank ℝ (Space a.N):ℝ) := by
    simpa [Spectral079.Space] using ht
  have hi : IntegrableOn (fun x => (K x)^t) (ball 0 (2*R)) volume := by
    apply integrableOn_ball_of_norm_le_rpow hdim hs
      (C:=(rieszConstant a.N a.alpha)^t) ?_ ((hm.pow measurable_const).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hn x) _)]
    rw [show K x = ‖K x‖ by rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]]
    unfold K
    rw [norm_rieszKernel_rpow ha.alpha_pos ha.alpha_lt_N,
      show (a.alpha-(a.N:ℝ))*t = -(((a.N:ℝ)-a.alpha)*t) by ring]
  have hr : Round (fun x => (K x)^t) := by
    unfold K
    rw [rieszKernel_eq_norm_rpow ha.alpha_lt_N]
    intro x y hxy
    dsimp
    rw [hxy]
  exact ⟨_,translated_bound (hm.pow measurable_const) (fun x => Real.rpow_nonneg (hn x) _)
    hr hi zero_lt_one⟩

end Spectral079.Compact
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TfcTf000

namespace Spectral079.Compact
variable {a : Parameters} {u v : Profile a.N} {N : ℕ}


theorem pot_eq (ha : a.IsAdmissible) {R : ℝ} (hu : Confined R u) (x : Space a.N) :
    potential a u x =
      ∫ y, rieszKernel a.N a.alpha (x-y) * absPow a.p u y ∂coreMeasure a.N R := by
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hu] with y hy
  intro h
  simp only [absPow,hy h,abs_zero,Real.zero_rpow ha.p_pos.ne',mul_zero]

theorem potential_gain {t d M B R : ℝ} (hu : IsGroundState a u)
    (hd : 0 < d) (hdp : d < a.p) (hc : t.HolderConjugate (a.q/d))
    (hk : RowData (coreMeasure a.N R)
      (fun x y => (rieszKernel a.N a.alpha (x-y))^t) B)
    (hf : Confined R u) (hM : 0 ≤ M) (hm : ∀ᵐ y ∂volume, u y ≤ M) :
    ∀ᵐ x ∂coreMeasure a.N R, potential a u x ≤ M^(a.p-d) * (B + localLq a.q u) := by
  have ha := hu.isAdmissible
  have hnn := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N
  have hq : Integrable (absPow a.q u) volume :=
    hu.isSolution.1.localLq_integrable ha.q_pos
  have hp : 0 ≤ M^(a.p-d) := Real.rpow_nonneg hM _
  filter_upwards [hk.rows] with x hx
  rw [pot_eq ha hf]
  refine le_trans (integral_mono_of_nonneg
    (Eventually.of_forall fun y => mul_nonneg (hnn _) (Real.rpow_nonneg (abs_nonneg _) _))
    ((hx.1.add (hq.restrict (s:=ball (0:Space a.N) R))).const_mul (M^(a.p-d))) ?_) ?_
  · filter_upwards [ae_restrict_of_ae hm,ae_restrict_of_ae hu.isSolution.2.1] with y hy hy'
    exact young_gain ha.q_pos hd hdp hc (hnn _) (abs_nonneg _) ((abs_of_nonneg hy').trans_le hy)
  · have hq' : Integrable (absPow a.q u) (coreMeasure a.N R) := hq.restrict
    rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add hx.1 hq']
    exact mul_le_mul_of_nonneg_left (add_le_add hx.2
      (setIntegral_le_integral hq (Eventually.of_forall fun _ =>
        Real.rpow_nonneg (abs_nonneg _) _))) hp

theorem peak_aux {R A : ℝ} (hu : IsGroundState a u) (hf : Confined R u)
    (hA : 0 ≤ A) (hb : ∀ᵐ x ∂coreMeasure a.N R, potential a u x ≤ A) :
    ∀ᵐ x ∂volume, u x ≤ A^((a.q-a.p)⁻¹) := by
  have ha := hu.isAdmissible
  have hgap := sub_pos.mpr ha.q_gt_p
  filter_upwards [hu.isSolution.interaction_integrand_eq_local ha,
    (ae_restrict_iff' measurableSet_ball).mp hb, hf] with x hx hxb hxf
  by_cases hxu : 0 < u x
  · have hin : x ∈ ball (0:Space a.N) R := by
      by_contra h
      exact hxu.ne' (hxf h)
    have hx' : (u x)^(a.q-a.p) ≤ potential a u x := by
      rw [Real.rpow_sub hxu,div_le_iff₀ (Real.rpow_pos_of_pos hxu _)]
      simp only [absPow, abs_of_pos hxu] at hx
      rw [hx]
      exact le_add_of_nonneg_left (sq_nonneg _)
    apply (Real.rpow_le_rpow_iff hxu.le (Real.rpow_nonneg hA _) hgap).mp
    rw [Real.rpow_inv_rpow hA hgap.ne']
    exact hx'.trans (hxb hin)
  · exact (not_lt.mp hxu).trans (Real.rpow_nonneg hA _)

/-- Closing the sublinear estimate at the least essential upper bound. -/
theorem peak {t d B R : ℝ} (hu : Ground a u)
    (hd : 0 < d) (hdp : d < a.p) (hg : a.p-d < a.q-a.p)
    (hc : t.HolderConjugate (a.q/d))
    (hk : RowData (coreMeasure a.N R)
      (fun x y => (rieszKernel a.N a.alpha (x-y))^t) B)
    (hf : Confined R u) :
    ∀ᵐ y ∂volume, u y ≤ (B + localLq a.q u)^(((a.q-a.p)-(a.p-d))⁻¹) := by
  have hC : 0 < B + localLq a.q u := add_pos_of_pos_of_nonneg hk.bound (localLq_nonneg _ _)
  have hgap := sub_pos.mpr hu.1.isAdmissible.q_gt_p
  let M := essSup u volume
  have hbounded : IsBoundedUnder (· ≤ ·) (ae volume) u := by
    obtain ⟨g,hg,he⟩ := hu.2
    refine ⟨g 0,?_⟩
    change ∀ᵐ x ∂volume, u x ≤ g 0
    filter_upwards [he] with x hx
    rw [hx]
    exact hg (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg _)) (norm_nonneg _)
  have hm : ∀ᵐ y ∂volume, u y ≤ M := ae_le_essSup hbounded
  have hgoal : M ≤ (B + localLq a.q u)^(((a.q-a.p)-(a.p-d))⁻¹) := by
    by_cases hM : 0 < M
    · have hpot := potential_gain hu.1 hd hdp hc hk hf hM.le hm
      have hpow := peak_aux hu.1 hf (mul_nonneg (Real.rpow_nonneg hM.le _) hC.le) hpot
      have hlow : IsBoundedUnder (· ≥ ·) (ae volume) u := ⟨0,hu.1.isSolution.2.1⟩
      have hm' : M ≤ (M^(a.p-d)*(B+localLq a.q u))^((a.q-a.p)⁻¹) :=
        essSup_le_of_ae_le _ hpow hlow.isCoboundedUnder_le
      have hmp := Real.rpow_le_rpow hM.le hm' hgap.le
      rw [Real.rpow_inv_rpow (by positivity) hgap.ne'] at hmp
      apply (Real.rpow_le_rpow_iff hM.le (Real.rpow_nonneg hC.le _) (sub_pos.mpr hg)).mp
      rw [Real.rpow_inv_rpow hC.le (sub_pos.mpr hg).ne', Real.rpow_sub hM,
        div_le_iff₀ (Real.rpow_pos_of_pos hM _), mul_comm (B + localLq a.q u)]
      exact hmp
    · exact (not_lt.mp hM).trans (Real.rpow_nonneg hC.le _)
  exact hm.mono fun _ h => h.trans hgoal

theorem uniform (hp : 2 < a.p) (hv : Ground a v) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∀ w, Ground a w →
      Confined R w ∧ (∀ᵐ y ∂volume, w y ≤ M) := by
  have ha := hv.1.isAdmissible
  obtain ⟨R,hR,hconf⟩ := common_ball hp hv
  obtain ⟨d,t,hd,hdp,hg,hc,ht⟩ := gain ha
  obtain ⟨B,hB⟩ := powered_rows ha ht R
  have hC := add_pos_of_pos_of_nonneg hB.bound (localLq_nonneg a.q v)
  refine ⟨R,(B+localLq a.q v)^(((a.q-a.p)-(a.p-d))⁻¹),hR,Real.rpow_pos_of_pos hC _,?_⟩
  intro w hw
  rw [hv.1.common_localLq hw.1]
  exact ⟨hconf w hw,peak hw hd hdp hg hc hB (hconf w hw)⟩

end Spectral079.Compact
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TfcTf000

namespace Spectral079.Compact
variable {a : Parameters} {u v : Profile a.N} {N : ℕ}


theorem clipped {M : ℝ} (hu : Ground a u) (hm : ∀ᵐ y ∂volume, u y ≤ M)
    (hM : 0 ≤ M) :
    ∃ f : ℝ → ℝ, AntitoneOn f (Ioi 0) ∧ (∀ r : ℝ, 0 < r → 0 ≤ f r) ∧
      (∀ r, f r ≤ M) ∧ ∀ᵐ x ∂volume, u x = f ‖x‖ := by
  obtain ⟨g,hg,he⟩ := hu.2
  refine ⟨fun r => min (max (g r) 0) M, ?_,fun _ _ =>
    le_min (le_max_right _ _) hM,fun _ => min_le_right _ _,?_⟩
  · intro r hr s hs hrs
    exact min_le_min (max_le_max (hg (mem_Ici.mpr (mem_Ioi.mp hr).le)
      (mem_Ici.mpr (mem_Ioi.mp hs).le) hrs) le_rfl) le_rfl
  · filter_upwards [he,hm,hu.1.isSolution.2.1] with x hx hxm hxn
    rw [sub_zero] at hx
    rw [← hx,max_eq_left hxn,min_eq_left hxm]

theorem ae_good_radii (hN : 1 ≤ N) {s : Set ℝ} (hs : s.Countable) :
    ∀ᵐ x : Space N ∂volume, 0 < ‖x‖ ∧ ‖x‖ ∉ s := by
  let : NeZero N := ⟨by omega⟩
  have hn : ∀ᵐ x : Space N ∂volume, ∀ r ∈ s, ‖x‖ ≠ r := by
    apply (ae_ball_iff hs).mpr
    intro r _
    rw [ae_iff]
    refine measure_mono_null ?_ (Measure.addHaar_sphere volume (0:Space N) r)
    intro x hx
    rw [mem_sphere,dist_zero_right]
    exact not_not.mp hx
  filter_upwards [hn,(volume : Measure (Space N)).ae_ne 0] with x hx hx0
  exact ⟨norm_pos_iff.mpr hx0,fun h => hx _ h rfl⟩

theorem extract {M : ℝ} {w : ℕ → Profile a.N}
    (hw : ∀ n, Ground a (w n)) (hm : ∀ n, ∀ᵐ y ∂volume, w n y ≤ M)
    (hM : 0 ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f : Profile a.N, Central f ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => w (σ n) x) atTop (𝓝 (f x)) := by
  choose g hg hgn hgm hge using (fun n => clipped (hw n) (hm n) hM)
  obtain ⟨σ,hσ,F,hF,_,hct,ht⟩ :=
    TfcTf000.CriticalProfile.positive_radius_helly_subsequence hg hgn
      (fun r _ => ⟨M,fun n => hgm n r⟩)
  let G : ℝ → ℝ := fun r => if r = 0 then M else min (F r) M
  have hG : AntitoneOn G (Ici 0) := by
    intro r hr s _ hrs
    by_cases hr0 : r = 0
    · simp only [G,hr0,ite_true]
      split
      · exact le_rfl
      · exact min_le_right _ _
    · have hpr := lt_of_le_of_ne (mem_Ici.mp hr) (Ne.symm hr0)
      have hps := hpr.trans_le hrs
      simp only [G,ite_eq_right hr0,ite_eq_right hps.ne']
      exact min_le_min (hF hpr hps hrs) le_rfl
  refine ⟨σ,hσ,fun x => G ‖x‖,⟨G,hG,Eventually.of_forall (fun x => by rw [sub_zero])⟩,?_⟩
  filter_upwards [ae_good_radii (hw 0).1.isAdmissible.1 hct,ae_all_iff.mpr hge] with x hx hxe
  have hc : ContinuousWithinAt F (Ioi 0) ‖x‖ := by
    by_contra h
    exact hx.2 ⟨hx.1,h⟩
  have hl := ht _ hx.1 hc
  have hfm : F ‖x‖ ≤ M := le_of_tendsto' hl (fun n => hgm (σ n) _)
  simp only [G,ite_eq_right hx.1.ne',min_eq_left hfm]
  exact hl.congr fun n => (hxe (σ n)).symm

end Spectral079.Compact
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TfcTf000

namespace Spectral079.Compact
variable {a : Parameters} {u v : Profile a.N} {N : ℕ}


structure Envelope (R M : ℝ) (f : Profile N) : Prop where
  meas : AEStronglyMeasurable f volume
  supp : Confined R f
  bound : ∀ᵐ x ∂volume, ‖f x‖ ≤ M

variable {R M : ℝ} {f g : Profile N} {w : ℕ → Profile N}

theorem env_of_ground (hu : Ground a u) (hf : Confined R u) (hb : ∀ᵐ x ∂volume, u x ≤ M) :
    Envelope R M u := by
  refine ⟨hu.1.isSolution.1.1.aestronglyMeasurable,hf,?_⟩
  filter_upwards [hb,hu.1.isSolution.2.1] with x hx hn
  rwa [Real.norm_eq_abs,abs_of_nonneg hn]

theorem Envelope.mem (h : Envelope R M f) (p : ENNReal) : MemLp f p volume := by
  apply (memLp_indicator_const p (s:=ball (0:Space N) R) measurableSet_ball.nullMeasurableSet M
    (Or.inr measure_ball_lt_top.ne)).mono' h.meas
  filter_upwards [h.supp,h.bound] with x hx hb
  by_cases hi : x ∈ ball (0:Space N) R
  · rwa [indicator_of_mem hi]
  · rw [indicator_of_notMem hi,hx hi,norm_zero]

theorem Envelope.sub (hf : Envelope R M f) (hg : Envelope R M g) :
    Envelope R (M+M) (f-g) := by
  refine ⟨hf.meas.sub hg.meas,?_,?_⟩
  · filter_upwards [hf.supp,hg.supp] with x hx hy
    intro h
    rw [Pi.sub_apply,hx h,hy h,sub_zero]
  · filter_upwards [hf.bound,hg.bound] with x hx hy
    exact (norm_sub_le _ _).trans (add_le_add hx hy)

theorem env_limit (hw : ∀ n, Envelope R M (w n))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (f x))) :
    Envelope R M f := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hw n).meas) ht,?_,?_⟩
  · filter_upwards [ht,ae_all_iff.mpr (fun n => (hw n).supp)] with x hx hy
    intro h
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun n => (hy n h).symm)
  · filter_upwards [ht,ae_all_iff.mpr (fun n => (hw n).bound)] with x hx hy
    exact le_of_tendsto' hx.norm hy

theorem moment_limit {r : ℝ} (hr : 0 < r) (hw : ∀ n, Envelope R M (w n))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => localLq r (w n)) atTop (𝓝 (localLq r f)) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (absPow r (w n)) volume := by
    change AEStronglyMeasurable (fun x => |w n x|^r) volume
    simpa only [Real.norm_eq_abs] using
      ((hw n).meas.norm.aemeasurable.pow_const r).aestronglyMeasurable
  let B := (ball (0:Space N) R).indicator (fun _ => M^r)
  have hi : Integrable B volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  apply tendsto_integral_of_dominated_convergence B hmeas hi
  · intro n
    filter_upwards [(hw n).supp,(hw n).bound] with x hx hy
    by_cases h : x ∈ ball (0:Space N) R
    · unfold B absPow
      rw [indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rw [Real.norm_eq_abs] at hy
      exact Real.rpow_le_rpow (abs_nonneg _) hy hr.le
    · unfold B absPow
      rw [indicator_of_notMem h,hx h,abs_zero,Real.zero_rpow hr.ne',norm_zero]
  · filter_upwards [ht] with x hx
    exact hx.abs.rpow_const (Or.inr hr.le)

theorem mass_limit (hw : ∀ n, Envelope R M (w n))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => massL2 (w n)) atTop (𝓝 (massL2 f)) := by
  simpa only [localLq,absPow,massL2,Real.rpow_two] using
    moment_limit (r:=2) zero_lt_two hw ht

theorem lp_limit {z : ℕ → SphereClass N} {v : SphereClass N}
    (hw : ∀ n, Envelope R M (w n))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (f x)))
    (hz : ∀ n, w n =ᵐ[volume] z n) (hv : f =ᵐ[volume] v) :
    Tendsto z atTop (𝓝 v) := by
  have hf := env_limit hw ht
  have hs : ∀ᵐ x ∂volume, Tendsto (fun n => (w n - f) x) atTop (𝓝 ((0:Profile N) x)) := by
    filter_upwards [ht] with x hx
    simpa only [Pi.sub_apply,Pi.zero_apply,sub_self] using hx.sub_const (f x)
  have hd (n : ℕ) : ‖z n-v‖^2 = massL2 (w n-f) := by
    rw [norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (z n) v,hz n,hv] with x hx hxn hxf
    simp only [hx,Pi.sub_apply,hxn,hxf,sq_abs]
  have hlim := mass_limit (fun n => (hw n).sub hf) hs
  have hzero : massL2 (0:Profile N) = 0 := by simp [massL2]
  simp only [← hd,hzero] at hlim
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using hlim.sqrt

end Spectral079.Compact
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric TfcTf000

namespace Spectral079.Compact
variable {a : Parameters} {u v : Profile a.N} {N : ℕ}

variable {R M : ℝ} {w : ℕ → Profile a.N}

theorem kernel_rows (ha : a.IsAdmissible) (R : ℝ) :
    ∀ᵐ x ∂coreMeasure a.N R,
      Integrable (fun y => rieszKernel a.N a.alpha (x-y)) (coreMeasure a.N R) := by
  have hrd : Round (rieszKernel a.N a.alpha) := by
    rw [rieszKernel_eq_norm_rpow ha.alpha_lt_N]
    intro x y hxy
    dsimp
    rw [hxy]
  have hk := translated_bound (rieszKernel_measurable _ _)
    (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N) hrd
    (rieszKernel_integrableOn_ball ha.1 ha.alpha_pos ha.alpha_lt_N (2*R)) zero_lt_one
  exact hk.rows.mono fun _ h => h.1

theorem potential_limit (ha : a.IsAdmissible) (hw : ∀ n, Envelope R M (w n))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (u x))) :
    ∀ᵐ x ∂coreMeasure a.N R, Tendsto (fun n => potential a (w n) x) atTop (𝓝 (potential a u x)) := by
  have hu := env_limit hw ht
  have hn := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N
  have hp := ha.p_pos
  filter_upwards [kernel_rows ha R] with x hx
  let K := fun y => rieszKernel a.N a.alpha (x-y)
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun y => K y * absPow a.p (w n) y) (coreMeasure a.N R) := by
    apply hx.aestronglyMeasurable.mul
    have hd : AEStronglyMeasurable (fun y => |w n y|^a.p) volume := by
      simpa only [Real.norm_eq_abs] using
        ((hw n).meas.norm.aemeasurable.pow_const a.p).aestronglyMeasurable
    exact hd.restrict
  have he (n : ℕ) := pot_eq ha (hw n).supp x
  simp only [he, pot_eq ha hu.supp x]
  apply tendsto_integral_of_dominated_convergence (fun y => K y * M^a.p) hmeas
    (hx.mul_const _)
  · intro n
    filter_upwards [ae_restrict_of_ae (hw n).bound] with y hy
    unfold K absPow
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hn _),
      Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [Real.norm_eq_abs] at hy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hy hp.le) (hn _)
  · filter_upwards [ae_restrict_of_ae ht] with y hy
    exact (hy.abs.rpow_const (Or.inr hp.le)).const_mul (K y)

theorem equation_limit (hg : ∀ n, IsGroundState a (w n))
    (hw : ∀ n, Envelope R M (w n))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (u x))) :
    SatisfiesEquation a u := by
  have ha := (hg 0).isAdmissible
  have hp := sub_pos.mpr ha.p_gt_one
  have hq := sub_pos.mpr (ha.p_gt_one.trans ha.q_gt_p)
  have hu := env_limit hw ht
  have he (n : ℕ) : ∀ᵐ x ∂volume,
      w n x + (w n x)^(a.q-1) = potential a (w n) x * (w n x)^(a.p-1) :=
    (hg n).isSolution.2.2.2
  have hl := (ae_restrict_iff' measurableSet_ball).mp (potential_limit ha hw ht)
  filter_upwards [ht,hl,hu.supp,ae_all_iff.mpr he] with x hx hxl hxo hxe
  by_cases hh : x ∈ ball (0:Space a.N) R
  · have hleft := hx.add (hx.rpow_const (Or.inr hq.le))
    have hright := (hxl hh).mul (hx.rpow_const (Or.inr hp.le))
    exact tendsto_nhds_unique (hleft.congr hxe) hright
  · simp only [hxo hh,Real.zero_rpow hp.ne',Real.zero_rpow hq.ne',add_zero,mul_zero]

theorem ground_limit (hg : ∀ n, Ground a (w n))
    (hw : ∀ n, Envelope R M (w n))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (u x))) :
    IsGroundState a u := by
  have hv := (hg 0).1
  have ha := hv.isAdmissible
  have hu := env_limit hw ht
  have hm : massL2 u = massL2 (w 0) :=
    tendsto_nhds_unique (mass_limit hw ht)
      (tendsto_const_nhds.congr fun n => (hv.common_massL2 (hg n).1))
  have hq : localLq a.q u = localLq a.q (w 0) :=
    tendsto_nhds_unique (moment_limit ha.q_pos hw ht)
      (tendsto_const_nhds.congr fun n => hv.common_localLq (hg n).1)
  have hadm : AdmissibleFunction a u := ⟨hu.mem _,hu.mem _⟩
  have hn : NonzeroAE u := by
    intro h
    exact (hv.isSolution.1.massL2_pos hv.isSolution.2.2.1).ne'
      (hm.symm.trans (hadm.massL2_eq_zero_iff.mpr h))
  have hpos : NonnegativeAE u := by
    filter_upwards [ht,ae_all_iff.mpr (fun n => (hg n).1.isSolution.2.1)] with x hx hy
    exact ge_of_tendsto' hx hy
  have hs : IsSolution a u := ⟨hadm,hpos,hn,equation_limit (fun n => (hg n).1) hw ht⟩
  have hd : interaction a u = interaction a (w 0) := by
    rw [hs.nehari ha,hv.isSolution.nehari ha,hm,hq]
  have hc : localEnergy a u = localEnergy a (w 0) := by
    unfold localEnergy
    rw [hm,hq]
  refine ⟨ha,hs,⟨hadm,hn,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy,hc,hd,← pohozaev_eq_localEnergy]
    exact hv.isPohozaevCompetitor.2.2
  · intro z hz
    rw [energy_eq_localEnergy,hc,hd]
    exact hv.minimizes z hz

theorem actual_compact {a : Parameters} (hp : 2 < a.p) :
    IsCompact (centeredClasses (Ground a)) := by
  apply IsSeqCompact.isCompact
  intro z hz
  choose w hw he using hz
  obtain ⟨R,M,_,hM,hall⟩ := uniform hp (hw 0)
  have henv (n : ℕ) : Envelope R M (w n) :=
    env_of_ground (hw n) (hall _ (hw n)).1 (hall _ (hw n)).2
  obtain ⟨σ,hσ,f,hf,ht⟩ := extract hw (fun n => (hall _ (hw n)).2) hM.le
  have hg := ground_limit (fun n => hw (σ n)) (fun n => henv (σ n)) ht
  have h2 : MemLp f 2 volume := hg.isSolution.1.1
  refine ⟨h2.toLp f,⟨f,⟨hg,hf⟩,h2.coeFn_toLp.symm⟩,σ,hσ,?_⟩
  exact lp_limit (fun n => henv (σ n)) ht (fun n => he (σ n)) h2.coeFn_toLp.symm

end Spectral079.Compact
end
end

section
namespace Spectral079
def SharpInputs : Prop := (by
    classical
    exact open MeasureTheory in
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) →
    2 < p → 2*(N : ℝ)*p/((N : ℝ)+α) < q → q ≤ 2*p-2 →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
        ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let _rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    let S := centeredClasses (fun u => ground u ∧ dec 0 u)
    (∀ θ : SphereClass N → ℝ, (∀ z ∈ S, Occ p q z (θ z)) →
      ContinuousOn θ S → Charts S θ) ∧
    (∀ u : X → ℝ, ground u → dec 0 u →
      ∀ R L : ℝ, 0 < R → 0 < L → L^(q-2) = q*(p-2)/(2*(q-p)) →
      (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) →
      (∀ᵐ x ∂coreMeasure N R, L ≤ u x) → CrossInput p q R K u))

theorem compact_centered : (by
    classical
    exact open MeasureTheory in
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) →
    2 < p → 2*(N : ℝ)*p/((N : ℝ)+α) < q → q ≤ 2*p-2 →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
        ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let _rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    let S := centeredClasses (fun u => ground u ∧ dec 0 u)
    IsCompact S) := by
  classical
  intro N α p q hN hα hαN hp hl _ X K potential D C E P admissible ground _rad dec S
  let a : TfcTf000.Parameters := ⟨N,α,p,q⟩
  have halpha : α < (N:ℝ) := hαN.trans_le (min_le_right _ _)
  have ha : a.IsAdmissible :=
    ⟨hN,hα,halpha,(show ((N:ℝ)+α)/(N:ℝ) < 2 from
      (div_lt_iff₀ (hα.trans halpha)).mpr (by linarith)).trans hp,hl⟩
  have he (w : X → ℝ) : TfcTf000.pohozaev a w = P w :=
    TfcTf000.pohozaev_eq_localEnergy a w
  have heq : (fun u => ground u ∧ dec 0 u) = Compact.Ground a := by
    funext u
    apply propext
    constructor
    · rintro ⟨⟨⟨h2,hq,hn,hpoh⟩,hpos,heq,hmin⟩,hc⟩
      exact ⟨⟨ha,⟨⟨h2,hq⟩,hpos,hn,heq⟩,⟨⟨h2,hq⟩,hn,(he u).trans hpoh⟩,
        fun w hw => hmin w ⟨hw.1.1,hw.1.2,hw.2.1,(he w).symm.trans hw.2.2⟩⟩,hc⟩
    · rintro ⟨hg,hc⟩
      have hs := hg.isSolution
      exact ⟨⟨⟨hs.1.1,hs.1.2,hs.2.2.1,(he u).symm.trans hg.isPohozaevCompetitor.2.2⟩,
        hs.2.1,hs.2.2.2,fun w hw => hg.minimizes w
          ⟨⟨hw.1,hw.2.1⟩,hw.2.2.1,(he w).trans hw.2.2.2⟩⟩,hc⟩
  unfold S
  rw [heq]
  exact Compact.actual_compact hp

theorem sharp_inputs (input : SharpInputs) : ContactInputs := by
  intro N α p q hN hα hαN hp hl hu
  exact ⟨compact_centered N α p q hN hα hαN hp hl hu,input N α p q hN hα hαN hp hl hu⟩

theorem sharp_reduction (input : SharpInputs) : (by
    classical
    exact open MeasureTheory in
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) →
    2 < p → 2*(N : ℝ)*p/((N : ℝ)+α) < q → q ≤ 2*p-2 →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
        ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    (∃ F : Finset (X → ℝ), (∀ u ∈ F, ground u ∧ dec 0 u) ∧
      ∀ u : X → ℝ, ground u → dec 0 u → ∃ v ∈ F, u =ᵐ[volume] v) ∧
    (∀ u : X → ℝ, ground u → dec 0 u →
      ∃ R : ℝ, 0 < R ∧ (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) ∧
      let μ := (volume : Measure X).restrict (Metric.ball 0 R);
      let Y := Lp ℝ 2 μ;
      let m := 2/p; let n := q/p; let ρ := fun x => (u x)^p;
      let ell := fun x => (m-1)*(ρ x)^(m-2)+(n-1)*(ρ x)^(n-2);
      ∃ H : Submodule ℝ Y, (∀ f : Y, f ∈ H ↔ ∃ g : ℝ → ℝ, ∀ᵐ x ∂μ, f x = g ‖x‖) ∧
       ∃ L : H ≃L[ℝ] H,
         (∀ f : H, ∀ᵐ x ∂μ, ((L f).val : Y) x = ell x * (f.val : Y) x -
           ∫ y, K (x-y)*(f.val : Y) y ∂μ) ∧
         (∃ f : H, inner ℝ f (L f) < 0) ∧
         (∀ M : Submodule ℝ H, (∀ f ∈ M, f ≠ 0 → inner ℝ f (L f) < 0) →
           Module.rank ℝ M ≤ 1))) := contact_reduction (sharp_inputs input)
end Spectral079
end

