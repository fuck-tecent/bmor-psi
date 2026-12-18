import Conjectures.TriangleLogSaving.SF9.Fractional

/- Mellin formula for the negative fractional part. Continue the
   absolutely convergent identity first above the real axis and
   then across the open critical strip. -/
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace SquareWindow

def cutSaw := (Ioi (1:ℝ)).indicator saw

lemma cutSaw_le (x : ℝ) : ‖cutSaw x‖ ≤ 1 := by
  unfold cutSaw
  by_cases h : 1 < x
  · rw [indicator_of_mem h]
    exact saw_le _
  rw [indicator_of_notMem h,norm_zero]
  norm_num

lemma cut_local : LocallyIntegrableOn cutSaw (Ioi 0) := by
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro k _ hk
  exact IntegrableOn.of_bound hk.measure_lt_top
    (saw_meas.indicator measurableSet_Ioi).aestronglyMeasurable 1
    (Eventually.of_forall cutSaw_le)

lemma cut_top : cutSaw =O[atTop] (fun x : ℝ => x ^ (-(0:ℝ))) := by
  refine isBigO_of_le _ (fun x => ?_)
  simpa using cutSaw_le x

lemma cut_bot (r : ℝ) : cutSaw =O[𝓝[>] 0] (fun x : ℝ => x ^ (-r)) := by
  apply IsBigO.of_bound 1
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with x hx
  unfold cutSaw
  rw [indicator_of_notMem (not_lt.mpr hx.2.le),norm_zero]
  positivity

lemma cut_conv {s : ℂ} (hs : 0 < s.re) : MellinConvergent cutSaw (-s) := by
  exact mellinConvergent_of_isBigO_rpow cut_local cut_top (by simp [hs])
    (cut_bot ((-s).re - 1)) (by linarith)

lemma cut_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => mellin cutSaw (-z)) s := by
  have hm := mellin_differentiableAt_of_isBigO_rpow (s:=-s) cut_local cut_top
    (by simp [hs]) (cut_bot ((-s).re - 1)) (by linarith)
  exact hm.comp s (differentiableAt_id.neg)

lemma cut_indicator (s : ℂ) : (fun t : ℝ => (t:ℂ)^(-s-1) • cutSaw t) =
    (Ioi (1:ℝ)).indicator (fun t => (t:ℂ)^(-s-1) * saw t) := by
  funext t
  by_cases h : t ∈ Ioi (1:ℝ) <;> simp [cutSaw,h,Set.indicator]

lemma cut_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(-s-1) * saw t) (Ioi 1) := by
  have h := cut_conv hs
  rw [MellinConvergent,cut_indicator,IntegrableOn,integrable_indicator_iff measurableSet_Ioi,
    IntegrableOn,Measure.restrict_restrict_of_subset (Ioi_subset_Ioi zero_le_one)] at h
  exact h

lemma cut_eq (s : ℂ) :
    mellin cutSaw (-s) = ∫ t : ℝ in Ioi 1, (t:ℂ)^(-s-1) * saw t := by
  rw [mellin,cut_indicator,integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi zero_le_one)]

def continued (s : ℂ) := s * (mellin cutSaw (-s) + 1/(s-1))

lemma zeta_floor {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t : ℝ in Ioi 1, (⌊t⌋₊:ℂ) * (t:ℂ)^(-(s+1)) := by
  have ho : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop]
      (fun n : ℕ => (n:ℝ) ^ (1:ℝ)) := by
    refine isBigO_of_le _ (fun n => ?_)
    simp [Nat.card_Icc]
  rw [← LSeries_one_eq_riemannZeta hs,LSeries_eq_mul_integral' 1 zero_le_one hs ho]
  simp [Nat.card_Icc]

lemma zeta_right {s : ℂ} (hs : 1 < s.re) : riemannZeta s = continued s := by
  have hneg : (-s).re < -1 := by simpa
  have hint : (∫ t : ℝ in Ioi 1, (t:ℂ)^(-s)) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt hneg zero_lt_one,Complex.ofReal_one,Complex.one_cpow,
      show -s+1 = -(s-1) by ring,neg_div_neg_eq]
  rw [zeta_floor hs,continued,cut_eq, ← hint,
    ← integral_add (cut_integrable (by linarith : 0 < s.re))
      (integrableOn_Ioi_cpow_of_lt hneg zero_lt_one)]
  apply congrArg (fun z => s*z)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 := zero_lt_one.trans (mem_Ioi.mp ht)
  have h : (t:ℂ)^(-s) = (t:ℂ)^(-s-1)*t := by
    have h := Complex.cpow_add (-s-1) 1 (by exact_mod_cast ht0.ne' : (t:ℂ) ≠ 0)
    rwa [Complex.cpow_one,sub_add_cancel] at h
  dsimp only
  rw [saw_eq ht0.le,Complex.ofReal_sub,Complex.ofReal_natCast,h,neg_add_rev,
    show -(1:ℂ) + -s = -s-1 by ring]
  ring

lemma zeta_extend (U : Set ℂ) (hU : IsOpen U) (hc : Convex ℝ U)
    (hd : ∀ z ∈ U, 0 < z.re ∧ z ≠ 1) {w : ℂ} (hw : w ∈ U)
    (he : riemannZeta =ᶠ[𝓝 w] continued) : EqOn riemannZeta continued U := by
  have hf : DifferentiableOn ℂ riemannZeta U :=
    fun z hz => (differentiableAt_riemannZeta (hd z hz).2).differentiableWithinAt
  have hg : DifferentiableOn ℂ continued U := by
    intro z hz
    obtain ⟨hr,hn⟩ := hd z hz
    have hv : DifferentiableAt ℂ (fun t => 1/(t-1)) z :=
      by have hn' : z-1 ≠ 0 := sub_ne_zero.mpr hn; fun_prop (disch := assumption)
    exact (differentiableAt_id.mul ((cut_diff hr).add hv)).differentiableWithinAt
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hU) hc.isPreconnected hw he

lemma zeta_strip {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    riemannZeta s = continued s := by
  let U := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  let V := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}
  have hu : IsOpen U := (Complex.isOpen_re_gt _).inter (Complex.isOpen_im_gt _)
  have hv : IsOpen V := (Complex.isOpen_re_gt _).inter (Complex.isOpen_re_lt _)
  have hx : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_gt Complex.reLm.isLinear 0
  have hcu : Convex ℝ U := hx.inter (convex_halfSpace_gt Complex.imLm.isLinear 0)
  have hcv : Convex ℝ V := hx.inter (convex_halfSpace_lt Complex.reLm.isLinear 1)
  have hright : riemannZeta =ᶠ[𝓝 (2+Complex.I)] continued := by
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds
      (show (2+Complex.I) ∈ {z : ℂ | 1 < z.re} by simp)] with z hz
    exact zeta_right hz
  have he : EqOn riemannZeta continued U := by
    apply zeta_extend U hu hcu _ (by simp [U] : 2+Complex.I ∈ U) hright
    intro z hz
    exact ⟨hz.1,fun heq => by subst z; simp [U] at hz⟩
  have he' : EqOn riemannZeta continued V := by
    let w : ℂ := 1/2 + Complex.I
    have hwu : w ∈ U := by norm_num [U,w]
    have hwv : w ∈ V := by norm_num [V,w]
    apply zeta_extend V hv hcv _ hwv (he.eventuallyEq_of_mem (hu.mem_nhds hwu))
    intro z hz
    exact ⟨hz.1,fun heq => by subst z; simp [V] at hz⟩
  exact he' ⟨h₀,h₁⟩

lemma hasMellin_saw {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    HasMellin saw (-s) (riemannZeta s / s) := by
  have hi := hasMellin_cpow_Ioc 1 (s := -s) (by simp;linarith)
  let A := (Ioc (0:ℝ) 1).indicator (fun t => (t:ℂ)^(1:ℂ))
  have hh := hasMellin_sub (cut_conv h₀) hi.1
  have he : saw =ᵐ[volume.restrict (Ioi (0:ℝ))] (fun t => cutSaw t - A t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (show ∀ᵐ t : ℝ ∂volume, t ≠ 1 by simp [ae_iff])] with t ht ht'
    have ht0 := mem_Ioi.mp ht
    rcases lt_or_gt_of_ne ht' with h | h
    · have hmem : t ∈ Ioc (0:ℝ) 1 := ⟨ht0,h.le⟩
      have hnot : t ∉ Ioi (1:ℝ) := not_lt.mpr h.le
      unfold cutSaw A saw
      rw [indicator_of_notMem hnot,indicator_of_mem hmem,Complex.cpow_one,
        Int.fract_eq_self.mpr ⟨ht0.le,h⟩,zero_sub]
    · have hnot : t ∉ Ioc (0:ℝ) 1 := fun ht => h.not_ge ht.2
      unfold cutSaw A
      rw [indicator_of_mem (mem_Ioi.mpr h),indicator_of_notMem hnot,sub_zero]
  have ha : (fun t : ℝ => (t:ℂ)^(-s-1) • saw t) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun t => (t:ℂ)^(-s-1) • (cutSaw t - A t)) := by
    filter_upwards [he] with t ht using congrArg (fun z : ℂ => (t:ℂ)^(-s-1) • z) ht
  refine ⟨hh.1.congr ha.symm,?_⟩
  have hs : s ≠ 0 := by intro h; subst s; simp at h₀
  rw [mellin,integral_congr_ae ha]
  change mellin (fun t => cutSaw t - A t) (-s) = _
  rw [hh.2,hi.2,zeta_strip h₀ h₁,continued,mul_div_cancel_left₀ _ hs,
    show -s+1 = -(s-1) by ring,div_neg_eq_neg_div,sub_neg_eq_add]

end SquareWindow
end
