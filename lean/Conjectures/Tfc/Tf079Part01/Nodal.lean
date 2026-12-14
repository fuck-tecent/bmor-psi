import Conjectures.Tfc.Tf079Part01.Charts
import Conjectures.Tfc.Tf039.P2MassPotentialOrder

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079


def RawJet {N : ℕ} (α p q R C₀ D₀ : ℝ) (K u : Space N → ℝ) : Prop :=
  let μ := coreMeasure N R
  let ρ := fun x => (u x)^p
  let A := weight (2/p) ρ
  let B := weight (q/p) ρ
  ∃ L J T : radial μ →L[ℝ] radial μ,
    L.toLinearMap.IsSymmetric ∧ IsCompactOperator T ∧
    (∀ f : radial μ, J (L f) + T f = f) ∧
    (∀ f : radial μ, ∀ᵐ t ∂μ, (L f).val t =
      coeff (2/p) (q/p) ρ t * f.val t - ∫ z, K (t-z) * f.val z ∂μ) ∧
    (∀ f : radial μ, bounded f → (∫ t, (A t + B t) * f.val t ∂μ) = 0 →
      RestoredJet N α p C₀ D₀ (inner ℝ f (L f)))

def RawOp {N : ℕ} (p q R : ℝ) (K u : Space N → ℝ) : Prop :=
  let μ := coreMeasure N R
  let ρ := fun x => (u x)^p
  ∃ L J T : radial μ →L[ℝ] radial μ,
    L.toLinearMap.IsSymmetric ∧ IsCompactOperator T ∧
    (∀ f : radial μ, J (L f) + T f = f) ∧
    (∀ f : radial μ, ∀ᵐ t ∂μ, (L f).val t =
      coeff (2/p) (q/p) ρ t * f.val t - ∫ z, K (t-z) * f.val z ∂μ)

theorem raw_operator {N : ℕ} {p q R L : ℝ} {K u : Space N → ℝ}
    (hp : 2 < p) (hpq : p < q) (hL : 0 < L)
    (hbal : L^(q-2) = q*(p-2)/(2*(q-p))) (hlo : ∀ᵐ x ∂coreMeasure N R, L ≤ u x)
    (hu : MemLp u 2 volume)
    (hr : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x-0‖)
    (hriesz : RieszInput R K) :
    RawOp p q R K u := by
  let μ := coreMeasure N R
  let a := fun x => diag p q (u x)
  obtain ⟨g,hg,he⟩ := hr
  simp only [sub_zero] at he
  have he' : ∀ᵐ x ∂μ, u x = g ‖x‖ := ae_restrict_of_ae he
  have hb : ∀ᵐ x ∂μ, u x ∈ Icc L (g 0) := by
    filter_upwards [hlo,he'] with x hx hy
    exact ⟨hx,hy.le.trans (hg (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg _)) (norm_nonneg _))⟩
  have hpw (m : ℝ) : ContinuousOn (fun x : ℝ => (x^p)^(m-2)) (Icc L (g 0)) := by
    exact ((continuousOn_id (s:=Icc L (g 0))).rpow_const (p:=p) (fun _ h => Or.inl (hL.trans_le h.1).ne')).rpow_const
      (fun x h => Or.inl (Real.rpow_pos_of_pos (hL.trans_le h.1) p).ne')
  have hcont : ContinuousOn (diag p q) (Icc L (g 0)) :=
    ((hpw (2/p)).const_smul (2/p-1)).add ((hpw (q/p)).const_smul (q/p-1))
  have hne : ∀ x ∈ Icc L (g 0), diag p q x ≠ 0 :=
    fun _ hx => (diag_pos hp hpq hL hbal hx.1).ne'
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.inv₀ hne)
  have hm : AEMeasurable a μ := by
    have hum : AEMeasurable u μ := hu.aestronglyMeasurable.aemeasurable.restrict
    unfold a diag
    fun_prop
  obtain ⟨M,hMs,hM⟩ := mul_radial hm.aestronglyMeasurable (hb.mono fun _ hx => hC _ hx)
    ⟨fun r => diag p q (g r),he'.mono fun _ hx => congrArg (diag p q) hx⟩
  obtain ⟨J,-,hJ⟩ := mul_radial hm.inv.aestronglyMeasurable (hb.mono fun _ hx => hD _ hx)
    ⟨fun r => (diag p q (g r))⁻¹,he'.mono fun _ hx => congrArg (fun t => (diag p q t)⁻¹) hx⟩
  obtain ⟨T,hTs,hTc,hT⟩ := hriesz
  have hact (f : radial μ) : ∀ᵐ t ∂μ, ((M-T) f).val t =
      a t * f.val t - ∫ z, K (t-z)*f.val z ∂μ := by
    filter_upwards [hM f,hT f,Lp.coeFn_sub (M f).val (T f).val] with t hm' ht hs
    change ((M f).val - (T f).val) t = _
    rw [hs,Pi.sub_apply,hm',ht]
  refine ⟨M-T,J,J.comp T,hMs.sub hTs,hTc.clm_comp J,?_,hact⟩
  · intro f
    change J (M f - T f) + J (T f) = f
    rw [map_sub,sub_add_cancel]
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hJ (M f),hM f,hb] with x hj hf hx
    rw [hj,hf,Pi.inv_apply,inv_mul_cancel_left₀ (show a x ≠ 0 from hne _ hx)]


theorem raw_jet {N : ℕ} {R α p q : ℝ} {K u : Space N → ℝ}
    (hR : 0 < R) (hN : 0 < (N:ℝ)) (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (h2 : MemLp u 2 volume) (hu : MemLp u (ENNReal.ofReal q) volume)
    (hn : ¬ u =ᵐ[volume] (fun _ => 0))
    (hP : (N:ℝ)*physC q u-((N:ℝ)+α)*physD K p u/(2*p) = 0)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hs : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R)
    (hjump : ∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂coreMeasure N R, a ≤ u x)
    (hrd : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x-0‖)
    (he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) =
      (∫ y, K (x-y)*|u y|^p) * (u x)^(p-1))
    (hk : ∀ r : ℝ, 0 < r → ∀ x : Space N, K (r • x) = r^(α-(N:ℝ))*K x)
    (hmin : PhysicalMin N α p q (physC q u) (physD K p u) K)
    (hin : RawOp p q R K u) : RawJet α p q R (physC q u) (physD K p u) K u := by
  obtain ⟨L,J,T,hL,hT,hparam,hact⟩ := hin
  refine ⟨L,J,T,hL,hT,hparam,hact,?_⟩
  let ρ : Space N → ℝ := fun x => (u x)^p
  let μ := coreMeasure N R
  obtain ⟨a,ha,hlo⟩ := hjump
  obtain ⟨-, -, r, hrb,hr⟩ := core_bounds hp ha hlo h2 hrd
  obtain ⟨b,hb⟩ := hrb
  have hb' : ∀ᵐ t ∂μ, ρ t ∈ Icc (a^p) b := by
    filter_upwards [hlo,hr,hb] with t ht ht' ht''
    exact ⟨Real.rpow_le_rpow ha.le ht hp.le, ht'.symm.le.trans ((le_abs_self _).trans ht'')⟩
  have hx : ∀ᵐ x ∂volume, x ∉ ball 0 R → u x = 0 := by
    filter_upwards [hs,hpos] with x hxs hxp hxo
    exact le_antisymm (le_of_not_gt fun h => hxo (mem_ball_zero_iff.mpr (hxs.mp h))) hxp
  have hw : ∀ᵐ x ∂μ, |u x|^p = ρ x := by
    filter_upwards [hlo] with x hxl
    rw [abs_of_pos (ha.trans_le hxl)]
  obtain ⟨hc,hd⟩ := phys_core (K := K) hp hq h2 hu hx hw
  have hmin' := dilation_min_of_ground hR hp hq hk hmin
  have hc0 : 0 < physC q u := cost_pos hq h2 hn
  have hd0 : 0 < physD K p u := by
    by_contra! h
    linarith only [hP,mul_pos hN hc0,div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (N:ℝ)+α by positivity) h)
      (show 0 ≤ 2*p by positivity)]
  rw [hc,hd] at hmin' ⊢
  rw [hc] at hc0
  rw [hd] at hd0
  exact jet_of_minimum hN hα hp hq (Real.rpow_pos_of_pos ha p) hb' hc0 hd0 hmin'
    L hL hact (core_euler hp hpos hs he) r hr


def GroundMorse {N : ℕ} (p q R : ℝ) (K u : Space N → ℝ) : Prop :=
  let μ := coreMeasure N R
  let ρ := fun x => (u x)^p
  ∃ L : radial μ →L[ℝ] radial μ,
    L.toLinearMap.IsSymmetric ∧
    (∀ f : radial μ, ∀ᵐ t ∂μ, (L f).val t =
      coeff (2/p) (q/p) ρ t * f.val t - ∫ z, K (t-z) * f.val z ∂μ) ∧
    (∃ f, inner ℝ f (L f) < 0) ∧
    (∀ M : Submodule ℝ (radial μ), (∀ f ∈ M, f ≠ 0 → inner ℝ f (L f) < 0) →
      Module.rank ℝ M ≤ 1) ∧
    (∀ f, L f = 0 → (∫ t, weight (2/p) ρ t * f.val t ∂μ) = 0 ∧
      (∫ t, weight (q/p) ρ t * f.val t ∂μ) = 0)


theorem raw_morse {N : ℕ} {α p q R C₀ D₀ : ℝ} {K u : Space N → ℝ}
    (hα : 0 < α) (hN : α < (N:ℝ)) (hp : 2 < p)
    (hl : 2*(N:ℝ)*p/((N:ℝ)+α) < q) (hu : q ≤ 2*p-2)
    (hR : 0 < R) (hs : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R)
    (hjump : ∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂coreMeasure N R, a ≤ u x)
    (hu2 : MemLp u 2 volume) (hun : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hrd : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x-0‖)
    (he : ∀ᵐ x ∂volume, u x + (u x)^(q-1) =
      (∫ y, K (x-y)*|u y|^p) * (u x)^(p-1))
    (hc : 0 < C₀) (hP : (N:ℝ)*C₀-((N:ℝ)+α)*D₀/(2*p) = 0)
    (hinput : RawJet α p q R C₀ D₀ K u) :
    GroundMorse p q R K u := by
  unfold GroundMorse
  intro μ ρ
  obtain ⟨a,ha,hlo⟩ := hjump
  have hp0 : 0 < p := by linarith
  have hN0 := hα.trans hN
  have hd : 0 < D₀ := by
    have h : 0 < ((N:ℝ)+α)*D₀/(2*p) := by linarith [mul_pos hN0 hc]
    by_contra! h'
    exact h.not_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h') (by positivity))
  obtain ⟨hρ,hW,r,hrb,hr⟩ := core_bounds hp0 ha hlo hu2 hrd
  obtain ⟨L,-,-,hL,-,-,hact,hpath⟩ := hinput
  have hμ : μ ≠ 0 := core_pos hR
  have heu := core_euler hp0 hun hs he
  let A := moment (radial μ) _ (hW (2/p))
  let B := moment (radial μ) _ (hW (q/p))
  have hrp : ∀ᵐ t ∂μ, 0 < r.val t := by
    filter_upwards [hr,hρ] with t ht ht' using ht.symm ▸ ht'
  have ha' : 0 < A r := moment_pos _ hμ _ (hW (2/p))
    (hρ.mono fun t ht => Real.rpow_pos_of_pos ht _) r hrp
  have hb' : 0 < B r := moment_pos _ hμ _ (hW (q/p))
    (hρ.mono fun t ht => Real.rpow_pos_of_pos ht _) r hrp
  have hsum : (A+B) r ≠ 0 := (add_pos ha' hb').ne'
  have htan : ∀ f : radial μ, pFirst N α p A B f = 0 → 0 ≤ inner ℝ f (L f) := by
    apply restored_tangent hN0 hα hp0 hc hd hP (hW (2/p)) (hW (q/p)) r hrb hsum L
    intro f hf hfm
    apply hpath f hf
    have hi (m : ℝ) : Integrable (fun t => weight m ρ t * f.val t) μ :=
      (hW m).integrable_mul (Lp.memLp _)
    simp only [LinearMap.add_apply, moment_apply] at hfm
    simp only [add_mul]
    rw [integral_add (hi _) (hi _)]
    exact hfm
  obtain ⟨hm,hn,hmn⟩ := parameters hα hN hp hl hu
  have hpair := pairing_of_ae _ (hW (2/p)) (hW (q/p)) (2/p-2) (q/p-2) (L r)
    (on_density hρ heu r (L r) hr (hact r))
  have hneg := rho_negative hm hn A B L.toLinearMap r ha' hb'.le hpair
  have ht : ∀ f : radial μ, (A+B) f = 0 → 0 ≤ inner ℝ f (L f) :=
    fun f hf => htan f ((tangent_eq hα hp0 A B f).mpr hf)
  refine ⟨L,hL,hact,⟨r,hneg⟩,negative_rank_one _ (A+B) ht,?_⟩
  intro f hf
  obtain ⟨h₁,h₂⟩ := two_null_moments hmn A B L.toLinearMap hL ht r hneg hpair f hf
  exact ⟨(moment_apply _ _ _ _).symm.trans h₁,(moment_apply _ _ _ _).symm.trans h₂⟩


namespace Chart
open TfcTf000 BoundaryScalar
variable {a : Parameters} {u : Profile a.N} {R : ℝ}

theorem morse_ground (hp : 2 < a.p) (hq : a.q ≤ 2*a.p-2)
    (hu : Compact.Ground a u) (hR : 0 < R)
    (hs : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R)
    (hj : ∀ᵐ x ∂coreMeasure a.N R, jumpValue a.p a.q ≤ u x) :
    GroundMorse a.p a.q R (rieszKernel a.N a.alpha) u := by
  have ha := hu.1.isAdmissible
  have hn := hu.1.isSolution
  have hL := Endpoint.jumpValue_pos hp ha.q_gt_p
  have hbal := Endpoint.jumpValue_power hp ha.q_gt_p
  have hk : ∀ r : ℝ, 0 < r → ∀ x : Space a.N,
      rieszKernel a.N a.alpha (r • x) = r^(a.alpha-(a.N:ℝ))*rieszKernel a.N a.alpha x :=
    fun r hr => riesz_scale hr a.alpha (rieszConstant a.N a.alpha)
  have hcore := raw_operator hp ha.q_gt_p hL hbal hj hn.1.1 hu.2
    (actual_riesz ha.1 ha.alpha_pos ha.alpha_lt_N R)
  have hpoh := (pohozaev_eq_localEnergy a u).symm.trans hu.1.isPohozaevCompetitor.2.2
  have hmin : PhysicalMin a.N a.alpha a.p a.q (localEnergy a u) (interaction a u)
      (rieszKernel a.N a.alpha) :=
    fun w hw => hu.1.minimizes w
      ⟨⟨hw.1,hw.2.1⟩,hw.2.2.1,(pohozaev_eq_localEnergy a w).trans hw.2.2.2⟩
  refine raw_morse ha.alpha_pos ha.alpha_lt_N hp ha.2.2.2.2 hq hR hs
    ⟨_,hL,hj⟩ hn.1.1 hn.2.1 hu.2 hn.2.2.2 hu.1.localEnergy_pos hpoh ?_
  exact raw_jet hR ha.N_pos_real ha.alpha_pos ha.p_pos ha.q_pos hn.1.1 hn.1.2 hn.2.2.1
    hpoh hn.2.1 hs ⟨_,hL,hj⟩ hu.2 hn.2.2.2 hk hmin hcore



end Chart
end Spectral079
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Osc

theorem neg_power {γ : ℝ} (hγ : γ < 0) :
    StrictConvexOn ℝ (Ioi 0) (fun t : ℝ => t^γ) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hp := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  have he := convexOn_exp.2 (mem_univ (Real.log x * γ)) (mem_univ (Real.log y * γ))
    ha.le hb.le hab
  simp only [smul_eq_mul] at hp he ⊢
  change 0 < x at hx
  change 0 < y at hy
  rw [Real.rpow_def_of_pos (show 0 < a*x+b*y by positivity),
    Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hy]
  apply lt_of_lt_of_le _ he
  rw [Real.exp_lt_exp,← mul_assoc,← mul_assoc,← add_mul]
  exact mul_lt_mul_of_neg_right hp hγ

theorem chord {γ s t : ℝ} (hγ : γ < 0) (hs : 0 < s) (hst : s < t) :
    ∃ k b : ℝ, 0 < b ∧
      (∀ x : ℝ, s < x → x < t → x^γ < k*x+b) ∧
      (∀ x : ℝ, 0 < x → x < s ∨ t < x → k*x+b < x^γ) := by
  let k := (t^γ-s^γ)/(t-s)
  let b := s^γ-k*s
  have hk : k < 0 := div_neg_of_neg_of_pos
    (sub_neg.mpr (Real.rpow_lt_rpow_of_neg hs hst hγ)) (sub_pos.mpr hst)
  have hm : k*(t-s) = t^γ-s^γ := div_mul_cancel₀ _ (sub_pos.mpr hst).ne'
  have he : s^γ = k*s+b := by unfold b; ring
  have hf : t^γ = k*t+b := by linarith only [hm,he]
  have hd := neg_power hγ
  refine ⟨k,b,sub_pos.mpr ((mul_neg_of_neg_of_pos hk hs).trans
    (Real.rpow_pos_of_pos hs γ)),?_,?_⟩
  · intro x hxs hxt
    have h := hd.slope_strict_mono_adjacent (mem_Ioi.mpr hs)
      (mem_Ioi.mpr (hs.trans hst)) hxs hxt
    have ha := (div_lt_div_iff₀ (sub_pos.mpr hxs) (sub_pos.mpr hxt)).mp h
    have hz : x^γ*(t-s) < (k*x+b)*(t-s) := by
      rw [he,hf] at ha
      linarith only [ha]
    exact lt_of_mul_lt_mul_right hz (sub_pos.mpr hst).le
  · intro x hx hx'
    rcases hx' with h | h
    · have ha : (s^γ-x^γ)/(s-x) < k :=
        hd.slope_strict_mono_adjacent (mem_Ioi.mpr hx)
          (mem_Ioi.mpr (hs.trans hst)) h hst
      linarith only [(div_lt_iff₀ (sub_pos.mpr h)).mp ha,he]
    · have ha : k < (x^γ-t^γ)/(x-t) :=
        hd.slope_strict_mono_adjacent (mem_Ioi.mpr hs) (mem_Ioi.mpr hx) hst h
      linarith only [(lt_div_iff₀ (sub_pos.mpr h)).mp ha,hf]

end Spectral079.Osc
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Osc

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f A B : X → ℝ}

def NoPeak (S : Set X) (A f : X → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, A x < A y → A y < A z →
    0 < f x → f y < 0 → 0 < f z → False

theorem two_weights {γ l r : ℝ} (hγ : γ < 0) (hl : 0 < l)
    {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hA : ∀ x ∈ S, l ≤ A x ∧ A x ≤ r ∧ B x = (A x)^γ)
    (hn : ∀ c : ℝ, ∀ᵐ x ∂μ, A x ≠ c)
    (ha : Integrable (fun x => A x * f x) μ) (hb : Integrable (fun x => B x * f x) μ)
    (hi : Integrable f μ)
    (za : (∫ x, A x*f x ∂μ) = 0) (zb : (∫ x, B x*f x ∂μ) = 0)
    (ht : (∫ x, f x ∂μ) ≤ 0) (hp : NoPeak S A f) : f =ᵐ[μ] 0 := by
  have hpos (x) (h : x ∈ S) : 0 < A x := hl.trans_le (hA x h).1
  by_contra hne
  have hp' : ¬ (∀ᵐ x ∂μ, f x ≤ 0) := by
    intro h
    have hn' : 0 ≤ᵐ[μ] fun x => -(A x*f x) := by
      filter_upwards [hS,h] with x hx hf
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hpos x hx).le hf)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn' ha.neg).mp (by rw [integral_neg,za,neg_zero])
    apply hne
    filter_upwards [hS,hz] with x hx h
    exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left (hpos x hx).ne'
  let U := A '' {x | x ∈ S ∧ 0 < f x}
  have hu : U.Nonempty := by
    by_contra he
    apply hp'
    filter_upwards [hS] with x hx
    exact le_of_not_gt fun hh => he ⟨A x,x,⟨hx,hh⟩,rfl⟩
  have hL : l ∈ lowerBounds U := by
    rintro _ ⟨x,⟨hx,-⟩,rfl⟩
    exact (hA _ hx).1
  have hR : r ∈ upperBounds U := by
    rintro _ ⟨x,⟨hx,-⟩,rfl⟩
    exact (hA _ hx).2.1
  let s := sInf U
  let t := sSup U
  have hs : 0 < s := hl.trans_le (le_csInf hu hL)
  have hbnd (x) (hx : x ∈ S) (h : 0 < f x) : s ≤ A x ∧ A x ≤ t :=
    ⟨csInf_le ⟨l,hL⟩ ⟨x,⟨hx,h⟩,rfl⟩,le_csSup ⟨r,hR⟩ ⟨x,⟨hx,h⟩,rfl⟩⟩
  have hst : s < t := by
    by_contra! h
    apply hp'
    filter_upwards [hS,hn s] with x hx hn'
    apply le_of_not_gt
    intro hf
    obtain ⟨hs',ht'⟩ := hbnd x hx hf
    exact hn' (le_antisymm (ht'.trans h) hs')
  have hinside (x) (hx : x ∈ S) (hs' : s < A x) (ht' : A x < t) : 0 ≤ f x := by
    obtain ⟨_,⟨y,⟨hy,hy'⟩,rfl⟩,hxy⟩ := exists_lt_of_csInf_lt hu hs'
    obtain ⟨_,⟨z,⟨hz,hz'⟩,rfl⟩,hxz⟩ := exists_lt_of_lt_csSup hu ht'
    exact le_of_not_gt fun h => hp y hy x hx z hz hxy hxz hy' h hz'
  obtain ⟨k,b,hb',hin,hout⟩ := chord hγ hs hst
  let g := fun x => k*(A x*f x)+b*f x-B x*f x
  have hg (x) : g x = (k*A x+b-B x)*f x := by unfold g; ring
  have hsign : ∀ᵐ x ∂μ, 0 ≤ g x ∧ (g x = 0 → f x = 0) := by
    filter_upwards [hS,hn s,hn t] with x hx hn' hn''
    rw [hg,(hA x hx).2.2]
    by_cases h : s < A x ∧ A x < t
    · have hd := sub_pos.mpr (hin _ h.1 h.2)
      exact ⟨mul_nonneg hd.le (hinside x hx h.1 h.2),
        fun hz => (mul_eq_zero.mp hz).resolve_left hd.ne'⟩
    · have hy : f x ≤ 0 := by
        apply le_of_not_gt
        intro hf
        obtain ⟨h1,h2⟩ := hbnd x hx hf
        exact h ⟨h1.lt_of_ne hn'.symm,h2.lt_of_ne hn''⟩
      have he : A x < s ∨ t < A x := by
        by_cases hh : s < A x
        · exact Or.inr (lt_of_le_of_ne (le_of_not_gt fun h' => h ⟨hh,h'⟩) hn''.symm)
        · exact Or.inl ((le_of_not_gt hh).lt_of_ne hn')
      have hd := sub_neg.mpr (hout _ (hpos x hx) he)
      exact ⟨mul_nonneg_of_nonpos_of_nonpos hd.le hy,
        fun hz => (mul_eq_zero.mp hz).resolve_left hd.ne⟩
  have ig : Integrable g μ := ((ha.const_mul k).add (hi.const_mul b)).sub hb
  have hg0 : 0 ≤ᵐ[μ] g := hsign.mono fun _ hh => hh.1
  have hg1 : (∫ x, g x ∂μ) ≤ 0 := by
    have ih : Integrable (fun x => k*(A x*f x)+b*f x) μ := (ha.const_mul k).add (hi.const_mul b)
    unfold g
    rw [integral_sub ih hb,
      integral_add (ha.const_mul k) (hi.const_mul b),integral_const_mul,integral_const_mul,
      za,zb,mul_zero,zero_add,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hb'.le ht
  have hg2 := (integral_eq_zero_iff_of_nonneg_ae hg0 ig).mp
    (le_antisymm hg1 (integral_nonneg_of_ae hg0))
  apply hne
  filter_upwards [hsign,hg2] with x hx hh using hx.2 hh

end Spectral079.Osc
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Osc

open TfcTf000
variable {N : ℕ} {R α : ℝ}

def field (α R : ℝ) (f : Space N → ℝ) (x : Space N) :=
  ∫ y, rieszKernel N α (x-y) * f y ∂coreMeasure N R

theorem far_pick (hN : 1 ≤ N) (r : ℝ) (hr : 0 < r)
    {S : Set (Space N)} (hS : ∀ᵐ x ∂volume, x ∈ S) : ∃ x ∈ S, r < ‖x‖ := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (show 0 ≤ r+1 by positivity)
  have h : (ae (volume.restrict (ball x 1))).NeBot :=
    ae_neBot.mpr (by
      intro h0
      have h1 := congrArg (fun μ : Measure (Space N) => μ univ) h0
      exact (measure_ball_pos volume x one_pos).ne' (by simpa using h1))
  obtain ⟨y,hy,hy'⟩ := ((ae_restrict_of_ae hS).and (ae_restrict_mem
    (measurableSet_ball (x:=x) (ε:=1)))).exists
  refine ⟨y,hy,?_⟩
  have hl := mem_ball.mp hy'
  rw [dist_comm,dist_eq_norm] at hl
  linarith [norm_sub_norm_le x y]

set_option maxHeartbeats 400000 in
theorem far_neg (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ)) (hR : 0 < R)
    {f : Space N → ℝ} (hf : Integrable f (coreMeasure N R))
    (hm : (∫ y, f y ∂coreMeasure N R) < 0) (r : ℝ) {S : Set (Space N)}
    (hS : ∀ᵐ x ∂volume, x ∈ S) (hu : Round (field α R f)) :
    ∃ x ∈ S, r < ‖x‖ ∧ field α R f x < 0 := by
  let : NeZero N := ⟨by omega⟩
  let μ := coreMeasure N R
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) zero_le_one
  choose z hz hz' using fun n : ℕ => far_pick hN ((n:ℝ)+2*R) (by positivity) hS
  let t : ℕ → ℝ := fun n => ‖z n‖
  have ht (n : ℕ) : 0 < t n := lt_trans (by positivity) (hz' n)
  have ht' : Tendsto t atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    exact le_trans (le_add_of_nonneg_right (by positivity)) (hz' n).le
  let g := fun n y => ‖e-(t n)⁻¹ • y‖^(α-(N:ℝ))*f y
  have hmeas (n : ℕ) : AEStronglyMeasurable (g n) μ := by
    have hc : Continuous (fun y : Space N => ‖e-(t n)⁻¹ • y‖) := by fun_prop
    exact ((hc.measurable.pow_const (α-(N:ℝ))).aestronglyMeasurable).mul hf.aestronglyMeasurable
  have htg : Tendsto (fun n => ∫ y, g n y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun y => (1/2:ℝ)^(α-(N:ℝ))*‖f y‖) hmeas (hf.norm.const_mul _)
    · intro n
      filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0:Space N)) (ε := R))] with y hy
      have hy' : ‖y‖ < R := mem_ball_zero_iff.mp hy
      have hb : (1/2:ℝ) ≤ ‖e-(t n)⁻¹ • y‖ := by
        apply le_trans _ (norm_sub_norm_le _ _)
        rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ht n)),inv_mul_eq_div]
        have h : ‖y‖ / t n ≤ 1/2 := by
          rw [div_le_iff₀ (ht n)]
          unfold t
          linarith [Nat.cast_nonneg (α:=ℝ) n,hz' n]
        linarith
      unfold g
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hb (sub_nonpos.mpr hαN.le)) (norm_nonneg _)
    · filter_upwards with y
      have hv : Tendsto (fun n => ‖e-(t n)⁻¹ • y‖) atTop (𝓝 (1:ℝ)) := by
        simpa only [zero_smul,sub_zero,he,Function.comp_apply] using
          (tendsto_const_nhds (x:=e) |>.sub ((tendsto_inv_atTop_zero.comp ht').smul
            (tendsto_const_nhds (x:=y)))).norm
      simpa only [Real.one_rpow,one_mul,g] using
        (hv.rpow_const (p:=α-(N:ℝ)) (Or.inl one_ne_zero)).mul_const (f y)
  obtain ⟨n,hn,hr⟩ := ((htg.eventually (gt_mem_nhds hm)).and
    (ht'.eventually (eventually_gt_atTop r))).exists
  refine ⟨z n,hz n,hr,?_⟩
  have hnr : ‖z n‖ = ‖t n • e‖ := by rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos (ht n)]
  rw [hu hnr]
  have hconst := rieszConstant_pos hα hαN
  have heq : field α R f (t n • e) =
      ((t n)^(α-(N:ℝ))*rieszConstant N α) * ∫ y, g n y ∂μ := by
    unfold field
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    have h : rieszKernel N α (t n • e-y) =
        (t n)^(α-(N:ℝ))*rieszKernel N α (e-(t n)⁻¹ • y) := by
      have hh : t n • (e-(t n)⁻¹ • y) = t n • e-y := by
        rw [smul_sub,smul_inv_smul₀ (ht n).ne']
      rw [← hh]
      exact riesz_scale (ht n) α (rieszConstant N α) _
    rw [h,rieszKernel_eq_norm_rpow hαN]
    unfold g
    ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos (ht n) _) hconst) hn

end Spectral079.Osc
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Osc

open TfcTf000
variable {N : ℕ} {R α : ℝ} {g f : Space N → ℝ}

def Triple (g : Space N → ℝ) : Prop :=
  ∃ x y z, ‖x‖ < ‖y‖ ∧ ‖y‖ < ‖z‖ ∧ 0 < g x ∧ g y < 0 ∧ 0 < g z

def Quad (g : Space N → ℝ) : Prop :=
  ∃ x y z w, ‖x‖ < ‖y‖ ∧ ‖y‖ < ‖z‖ ∧ ‖z‖ < ‖w‖ ∧
    0 < g x ∧ g y < 0 ∧ 0 < g z ∧ g w < 0

def AtMostTwo (g : Space N → ℝ) : Prop := ¬ Quad g ∧ ¬ Quad (-g)

def AtMostTwoAE (g : Space N → ℝ) : Prop :=
  ∃ D : Set (Space N), (∀ᵐ x ∂volume, x ∈ D) ∧ AtMostTwo (D.indicator g)

theorem no_opp (he : ∀ x y, 0 < g x → g y < 0 → ‖x‖ ≠ ‖y‖) (hq : AtMostTwo g) (ha : Triple g) : ¬ Triple (-g) := by
  obtain ⟨x,y,z,hxy,hyz,hx,hy,hz⟩ := ha
  rintro ⟨a,b,c,hab,hbc,ha,hb,hc⟩
  simp only [Pi.neg_apply,neg_pos,neg_neg_iff_pos] at ha hb hc
  rcases lt_trichotomy ‖x‖ ‖a‖ with h | h | h
  · exact hq.1 ⟨x,a,b,c,h,hab,hbc,hx,ha,hb,hc⟩
  · exact he _ _ hx ha h
  · exact hq.2 ⟨a,x,y,z,h,hxy,hyz,neg_pos.mpr ha,neg_neg_of_pos hx,
      neg_pos.mpr hy,neg_neg_of_pos hz⟩

theorem mass_of_peak (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ)) (hR : 0 < R)
    (hf : Integrable f (coreMeasure N R))
    (he : Round (field α R f)) (hg : g =ᵐ[volume] field α R f)
    (hq : ¬ Quad g) (hp : Triple g) :
    0 ≤ ∫ y, f y ∂coreMeasure N R := by
  by_contra! h
  obtain ⟨x,y,z,hxy,hyz,hx,hy,hz⟩ := hp
  obtain ⟨w,hw0,hw,hw'⟩ := far_neg hN hα hαN hR hf h ‖z‖
    (S:={x | g x = field α R f x}) hg he
  change g w = field α R f w at hw0
  rw [← hw0] at hw'
  exact hq ⟨x,y,z,w,hxy,hyz,hw,hx,hy,hz,hw'⟩

theorem choose_sign (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ)) (hR : 0 < R)
    (hf : Integrable f (coreMeasure N R)) (he : Round (field α R f))
    (hg : g =ᵐ[volume] field α R f) (hgr : ∀ x y, 0 < g x → g y < 0 → ‖x‖ ≠ ‖y‖)
    (hq : AtMostTwo g) :
    ((∫ y, f y ∂coreMeasure N R) ≤ 0 ∧ ¬ Triple g) ∨
    (0 ≤ (∫ y, f y ∂coreMeasure N R) ∧ ¬ Triple (-g)) := by
  by_cases ha : Triple g
  · exact Or.inr ⟨mass_of_peak hN hα hαN hR hf he hg hq.1 ha,no_opp hgr hq ha⟩
  by_cases hm : (∫ y, f y ∂coreMeasure N R) ≤ 0
  · exact Or.inl ⟨hm,ha⟩
  right
  refine ⟨(lt_of_not_ge hm).le,?_⟩
  have he' : -field α R f = field α R (-f) := by
    ext x
    simp only [field,Pi.neg_apply,mul_neg,integral_neg]
  have hne : Round (field α R (-f)) := by
    rw [← he']
    intro x y h
    simp only [Pi.neg_apply,he h]
  have hgn : (-g) =ᵐ[volume] field α R (-f) := by
    rw [← he']
    filter_upwards [hg] with x h using congrArg Neg.neg h
  intro hp
  have hn := mass_of_peak hN hα hαN hR hf.neg hne hgn hq.2 hp
  simp only [Pi.neg_apply,integral_neg,neg_nonneg] at hn
  exact hm hn

theorem no_peak {S : Set (Space N)} {A : Space N → ℝ} (ht : ¬ Triple g)
    (ho : ∀ x ∈ S, ∀ y ∈ S, A x < A y → ‖x‖ < ‖y‖)
    (hs : ∀ x ∈ S, (0 < f x → 0 < g x) ∧ (f x < 0 → g x < 0)) :
    NoPeak S A f := by
  intro x hx y hy z hz hxy hyz hfx hfy hfz
  exact ht ⟨x,y,z,ho x hx y hy hxy,ho y hy z hz hyz,
    (hs x hx).1 hfx,(hs y hy).2 hfy,(hs z hz).1 hfz⟩

theorem oscillation_zero {S : Set (Space N)} {A B : Space N → ℝ} {γ l r : ℝ}
    (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ)) (hR : 0 < R)
    (hf : Integrable f (coreMeasure N R)) (he : Round (field α R f))
    (hq : AtMostTwoAE (field α R f)) (hγ : γ < 0) (hl : 0 < l)
    (hS : ∀ᵐ x ∂coreMeasure N R, x ∈ S)
    (hA : ∀ x ∈ S, l ≤ A x ∧ A x ≤ r ∧ B x = (A x)^γ)
    (hn : ∀ c : ℝ, ∀ᵐ x ∂coreMeasure N R, A x ≠ c)
    (ha : Integrable (fun x => A x*f x) (coreMeasure N R))
    (hb : Integrable (fun x => B x*f x) (coreMeasure N R))
    (za : (∫ x, A x*f x ∂coreMeasure N R) = 0) (zb : (∫ x, B x*f x ∂coreMeasure N R) = 0)
    (ho : ∀ x ∈ S, ∀ y ∈ S, A x < A y → ‖x‖ < ‖y‖)
    (hs : ∀ x ∈ S, (0 < f x → 0 < field α R f x) ∧ (f x < 0 → field α R f x < 0)) :
    f =ᵐ[coreMeasure N R] 0 := by
  obtain ⟨D,hD,hd⟩ := hq
  let G := D.indicator (field α R f)
  have hg : G =ᵐ[volume] field α R f :=
    hD.mono fun _ h => indicator_of_mem h _
  have hgr (x y) (hx : 0 < G x) (hy : G y < 0) : ‖x‖ ≠ ‖y‖ := by
    intro hh
    by_cases hxd : x ∈ D
    · by_cases hyd : y ∈ D
      · rw [show G x = G y by unfold G; rw [indicator_of_mem hxd,indicator_of_mem hyd,he hh]] at hx
        exact hy.not_ge hx.le
      · exact hy.ne (indicator_of_notMem hyd _)
    · exact hx.ne' (indicator_of_notMem hxd _)
  have hSD : ∀ᵐ x ∂coreMeasure N R, x ∈ S ∩ D := hS.and (ae_restrict_of_ae hD)
  have hA' (x) (hx : x ∈ S ∩ D) := hA x hx.1
  have ho' (x) (hx : x ∈ S ∩ D) (y) (hy : y ∈ S ∩ D) := ho x hx.1 y hy.1
  have hs' (x) (hx : x ∈ S ∩ D) : (0 < f x → 0 < G x) ∧ (f x < 0 → G x < 0) := by
    unfold G
    rw [indicator_of_mem hx.2]
    exact hs _ hx.1
  rcases choose_sign hN hα hαN hR hf he hg hgr hd with ⟨ht,hp⟩ | ⟨ht,hp⟩
  · exact two_weights hγ hl hSD hA' hn ha hb hf za zb ht (no_peak hp ho' hs')
  · have hneg : (fun x => -f x) =ᵐ[coreMeasure N R] 0 := by
      apply two_weights hγ hl hSD hA' hn
      · simp only [mul_neg]; exact ha.neg
      · simp only [mul_neg]; exact hb.neg
      · exact hf.neg
      · simp only [mul_neg,integral_neg,za,neg_zero]
      · simp only [mul_neg,integral_neg,zb,neg_zero]
      · rw [integral_neg]
        exact neg_nonpos.mpr ht
      · apply no_peak hp ho'
        intro x hx
        simp only [Pi.neg_apply,neg_pos,neg_neg_iff_pos]
        exact ⟨(hs' x hx).2,(hs' x hx).1⟩
    filter_upwards [hneg] with x hx using neg_eq_zero.mp hx

end Spectral079.Osc
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Osc

open TfcTf000 BoundaryScalar
variable {a : Parameters} {u : Profile a.N} {R : ℝ} {N : ℕ}

theorem strict_pot (hp : 2 < a.p) (hu : Compact.Ground a u)
    {x y : Space a.N} (h : ‖x‖ < ‖y‖) :
    potential a u y < potential a u x := by
  obtain ⟨g,hg,heq⟩ := hu.2
  simp only [sub_zero] at heq
  have hw : Nonempty (RadialBoundary.WeakRadialWitness u) := by
    refine ⟨fun r => max (g r) 0,?_,fun r _ => le_max_right _ _,?_⟩
    · intro b hb c hc hbc
      exact max_le_max (hg (show 0 ≤ b from (show 0 < b from hb).le)
        (show 0 ≤ c from (show 0 < c from hc).le) hbc) le_rfl
    · filter_upwards [heq,hu.1.isSolution.2.1] with x hx hxp
      exact hx.trans (max_eq_left (hx ▸ hxp)).symm
  obtain ⟨w⟩ := hw
  have hN := hu.1.isAdmissible.1
  let : NeZero a.N := ⟨by omega⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  have ht := P2Mass.ground_potential_strictAntiOn_general hu.1 w he
  have hh := ht (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (norm_nonneg _)) h
  have hr (z : Space a.N) : potential a u (‖z‖ • e) = potential a u z :=
    Chart.potential_round hp hu (by rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)])
  simpa only [hr] using hh

theorem no_level {S : Set (Space N)} {A : Space N → ℝ} (hN : 1 ≤ N)
    (hS : ∀ᵐ x ∂coreMeasure N R, x ∈ S)
    (ho : ∀ x ∈ S, ∀ y ∈ S, ‖x‖ < ‖y‖ → A x < A y)
    (c : ℝ) : ∀ᵐ x ∂coreMeasure N R, A x ≠ c := by
  by_cases he : ∃ y ∈ S, A y = c
  · obtain ⟨y,hy,rfl⟩ := he
    let : NeZero N := ⟨by omega⟩
    have hnull : ∀ᵐ x : Space N ∂volume, x ∉ sphere (0:Space N) ‖y‖ := by
      rw [ae_iff]
      simpa only [not_not,ofPred_mem_eq] using Measure.addHaar_sphere volume (0:Space N) ‖y‖
    filter_upwards [hS,ae_restrict_of_ae hnull] with x hx hn
    rcases lt_trichotomy ‖x‖ ‖y‖ with h | h | h
    · exact (ho _ hx _ hy h).ne
    · exact (hn (mem_sphere.mpr (by rwa [dist_zero_right]))).elim
    · exact (ho _ hy _ hx h).ne'
  · filter_upwards [hS] with x hx
    exact fun hh => he ⟨x,hx,hh⟩

theorem ground_weights (hp : 2 < a.p) (hu : Compact.Ground a u)
    (hj : ∀ᵐ x ∂coreMeasure a.N R, jumpValue a.p a.q ≤ u x) :
    let μ := coreMeasure a.N R
    let ρ := fun x => (u x)^a.p
    let A := weight (2/a.p) ρ
    let B := weight (a.q/a.p) ρ
    ∃ S : Set (Space a.N), ∃ γ l r : ℝ, γ < 0 ∧ 0 < l ∧
      (∀ᵐ x ∂μ, x ∈ S) ∧
      (∀ x ∈ S, l ≤ A x ∧ A x ≤ r ∧ B x = (A x)^γ) ∧
      (∀ x ∈ S, ∀ y ∈ S, A x < A y ↔ ‖x‖ < ‖y‖) ∧
      (∀ c : ℝ, ∀ᵐ x ∂μ, A x ≠ c) := by
  intro μ ρ A B
  have ha := hu.1.isAdmissible
  have hJ := Endpoint.jumpValue_pos hp ha.q_gt_p
  have hneg : 2/a.p-1 < 0 := sub_neg.mpr ((div_lt_one ha.p_pos).mpr hp)
  have hpos : 0 < a.q/a.p-1 := sub_pos.mpr ((one_lt_div ha.p_pos).mpr ha.q_gt_p)
  let γ := (a.q/a.p-1)/(2/a.p-1)
  let j := jumpValue a.p a.q
  obtain ⟨g,hg,he⟩ := hu.2
  simp only [sub_zero] at he
  let M := max (g 0) j
  have hM : 0 < M := hJ.trans_le (le_max_right _ _)
  let S := {x | j ≤ u x ∧ u x = g ‖x‖ ∧
    boundaryNonlinearity a.p a.q (u x) = potential a u x}
  have hS : ∀ᵐ x ∂μ, x ∈ S := by
    filter_upwards [hj,ae_restrict_of_ae he,ae_restrict_of_ae hu.1.isSolution.2.2.2] with x hx hx' h
    exact ⟨hx,hx',(Chart.law_iff (hJ.trans_le hx)).mp h⟩
  have ho (x) (hx : x ∈ S) (y) (hy : y ∈ S) : A x < A y ↔ ‖x‖ < ‖y‖ := by
    have hx' := hJ.trans_le hx.1
    have hy' := hJ.trans_le hy.1
    have he' : A x < A y ↔ u y < u x :=
      (Real.rpow_lt_rpow_iff_of_neg (Real.rpow_pos_of_pos hx' _)
        (Real.rpow_pos_of_pos hy' _) hneg).trans (Real.rpow_lt_rpow_iff hy'.le hx'.le ha.p_pos)
    rw [he']
    constructor
    · intro hh
      by_contra! hn
      rw [hx.2.1,hy.2.1] at hh
      exact hh.not_ge (hg (norm_nonneg _) (norm_nonneg _) hn)
    · intro hh
      apply (Endpoint.boundary_strictMonoOn_jump_branch hp ha.q_gt_p).lt_iff_lt hy.1 hx.1 |>.mp
      rw [hy.2.2,hx.2.2]
      exact strict_pot hp hu hh
  refine ⟨S,γ,(M^a.p)^(2/a.p-1),(j^a.p)^(2/a.p-1),
    div_neg_of_pos_of_neg hpos hneg,Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hM _) _,hS,?_,
    ho,no_level ha.1 hS (fun x hx y hy => (ho x hx y hy).mpr)⟩
  intro x hx
  have hx' := hJ.trans_le hx.1
  have hmax : u x ≤ M := hx.2.1.le.trans ((hg (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg _))
    (norm_nonneg _)).trans (le_max_left _ _))
  refine ⟨Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx' a.p)
    (Real.rpow_le_rpow hx'.le hmax ha.p_pos.le) hneg.le,
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ a.p)
      (Real.rpow_le_rpow hJ.le hx.1 ha.p_pos.le) hneg.le,?_⟩
  unfold A B weight γ
  rw [← Real.rpow_mul (show 0 ≤ ρ x from (Real.rpow_pos_of_pos hx' _).le),
    mul_div_cancel₀ _ hneg.ne]

end Spectral079.Osc
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Osc

open TfcTf000 BoundaryScalar
variable {a : Parameters} {u : Profile a.N} {R : ℝ}

def Nodal : Prop :=
  ∀ (N : ℕ) (α R : ℝ), 1 ≤ N → 0 < α → α < min 2 (N:ℝ) → 0 < R →
  ∀ W : C(ℝ,ℝ), (∀ r : ℝ, 0 < W r) →
  let μ := coreMeasure N R
  ∀ L : radial μ →L[ℝ] radial μ,
    L.toLinearMap.IsSymmetric →
    (∀ f, ∀ᵐ x ∂μ, (L f).val x = W ‖x‖ * f.val x - field α R f.val x) →
    (∃ f, inner ℝ f (L f) < 0) →
    (∀ M : Submodule ℝ (radial μ), (∀ f ∈ M, f ≠ 0 → inner ℝ f (L f) < 0) →
      Module.rank ℝ M ≤ 1) →
    (∃ f, L f = 0 ∧ f ≠ 0) →
      ∃ f, L f = 0 ∧ f ≠ 0 ∧ AtMostTwoAE (field α R f.val)

theorem continuous_diagonal (hp : 2 < a.p) (hu : Compact.Ground a u)
    (hj : ∀ᵐ x ∂coreMeasure a.N R, jumpValue a.p a.q ≤ u x) :
    ∃ W : C(ℝ,ℝ), (∀ r : ℝ, 0 < W r) ∧
      ∀ᵐ x ∂coreMeasure a.N R, W ‖x‖ = diag a.p a.q (u x) := by
  have ha := hu.1.isAdmissible
  have hN := ha.1
  let : NeZero a.N := ⟨by omega⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  obtain ⟨G,hG⟩ := Chart.upper_inverse ha hp
  let J := jumpValue a.p a.q
  let v := fun r : ℝ => max J (Real.exp (G (potential a u (r • e))))
  have hj' := Endpoint.jumpValue_pos hp ha.q_gt_p
  have hv (r : ℝ) : 0 < v r := hj'.trans_le (le_max_left _ _)
  have hc : Continuous v := continuous_const.max
    (Real.continuous_exp.comp (G.continuous.comp
      ((hu.1.isSolution.potential_continuous ha).comp (continuous_id.smul continuous_const))))
  have hd (m : ℝ) : Continuous (fun r => ((v r)^a.p)^(m-2)) :=
    (hc.rpow_const (p:=a.p) (fun r => Or.inl (hv r).ne')).rpow_const
      (fun r => Or.inl (Real.rpow_pos_of_pos (hv r) _).ne')
  have hw : Continuous (fun r => diag a.p a.q (v r)) :=
    ((hd (2/a.p)).const_smul (2/a.p-1)).add ((hd (a.q/a.p)).const_smul (a.q/a.p-1))
  refine ⟨⟨_,hw⟩,fun r => diag_pos hp ha.q_gt_p hj' (Endpoint.jumpValue_power hp ha.q_gt_p)
    (le_max_left _ _),?_⟩
  filter_upwards [hj,ae_restrict_of_ae hu.1.isSolution.2.2.2] with x hx hy
  change diag a.p a.q (v ‖x‖) = _
  have hn : ‖‖x‖ • e‖ = ‖x‖ := by rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  unfold v
  rw [Chart.potential_round hp hu hn,← (Chart.law_iff (hj'.trans_le hx)).mp hy,
    hG _ hx,Real.exp_log (hj'.trans_le hx),max_eq_right hx]

theorem radial_field {N : ℕ} {α : ℝ} (h : α < (N:ℝ))
    (f : radial (coreMeasure N R)) : Round (field α R f.val) := by
  have hk : Round (rieszKernel N α) := by
    rw [rieszKernel_eq_norm_rpow h]
    intro x y hxy
    dsimp
    rw [hxy]
  obtain ⟨g,hg⟩ := radial_convolution hk f
  intro x y hxy
  rw [field,field,hg,hg,hxy]

theorem nodal_crossing (hn : Nodal) : OnlyCrossing := by
  intro a ha hα hp hq u hu R hR hs hj
  obtain ⟨L,hL,hact,hneg,hidx,hm⟩ := Chart.morse_ground hp hq hu hR hs hj
  obtain ⟨W,hw,hw'⟩ := continuous_diagonal hp hu hj
  let μ := coreMeasure a.N R
  have hact' (f : radial μ) : ∀ᵐ x ∂μ,
      (L f).val x = W ‖x‖*f.val x-field a.alpha R f.val x := by
    filter_upwards [hw',hact f] with x hx hy
    rw [hx]
    exact hy
  have hz (f : radial μ) (h : L f = 0) : ∀ᵐ x ∂μ,
      field a.alpha R f.val x = W ‖x‖*f.val x := by
    filter_upwards [hact' f,Lp.coeFn_zero ℝ 2 μ] with x hx hy
    rw [h,Submodule.coe_zero,hy,Pi.zero_apply] at hx
    exact (sub_eq_zero.mp hx.symm).symm
  have hk (f : radial μ) (h : L f = 0) : f = 0 := by
    by_contra hne
    obtain ⟨g,hg,hg',hgo⟩ := hn a.N a.alpha R ha.1 ha.alpha_pos
      (lt_min hα ha.alpha_lt_N) hR W hw L hL hact' hneg hidx ⟨f,h,hne⟩
    obtain ⟨S,γ,l,r,hγ,hl,hS,hA,ho,hn'⟩ := ground_weights hp hu hj
    obtain ⟨ha',hb'⟩ := hm g hg
    obtain ⟨_,hW,_⟩ := core_bounds ha.p_pos (Endpoint.jumpValue_pos hp ha.q_gt_p)
      hj hu.1.isSolution.1.1 hu.2
    have hmem := Lp.memLp g.val
    have hfg : Integrable g.val μ := hmem.integrable (by norm_num)
    let D := {x | x ∈ S ∧ field a.alpha R g.val x = W ‖x‖*g.val x}
    have hD : ∀ᵐ x ∂μ, x ∈ D := hS.and (hz g hg)
    apply hg'
    apply Subtype.ext
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 μ).symm
    refine oscillation_zero ha.1 ha.alpha_pos ha.alpha_lt_N hR hfg
      (radial_field ha.alpha_lt_N g) hgo hγ hl hD (fun x hx => hA _ hx.1) hn'
      ((hW _).integrable_mul hmem) ((hW _).integrable_mul hmem) ha' hb'
      (fun x hx y hy => (ho x hx.1 y hy.1).mp) ?_
    intro x hx
    rw [hx.2]
    exact ⟨mul_pos (hw _),mul_neg_of_pos_of_neg (hw _)⟩
  unfold CrossInput
  intro _ _ f he
  have hL0 : L f = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hact f,he,Lp.coeFn_zero ℝ 2 μ] with x hx he' h0
    rw [hx,he',sub_self,Submodule.coe_zero,h0,Pi.zero_apply]
  have hf0 : f.val =ᵐ[μ] 0 := by rw [hk f hL0,Submodule.coe_zero]; exact Lp.coeFn_zero _ _ _
  refine ⟨0,?_,Or.inl ?_⟩
  · filter_upwards [hf0] with x hx using fun _ => hx
  · filter_upwards [hf0] with x hx
    rw [hx,Pi.zero_apply,mul_zero]

end Spectral079.Osc
end
end

section
namespace Spectral079

theorem nodal_reduction (input : Osc.Nodal) : (by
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
           Module.rank ℝ M ≤ 1))) :=
  crossing_reduction (Osc.nodal_crossing input)

end Spectral079
end

