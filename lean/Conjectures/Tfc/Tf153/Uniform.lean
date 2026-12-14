import Conjectures.Tfc.Tf153.Existence
import Conjectures.Tfc.Tf153.Support

open TF153Prior TF153Prior.TfcTf000 MeasureTheory Filter Topology
open TF153Prior.Tf031Proof.Direct057 TF153Prior.TfcTf000.Window32Profile
open TF153Prior.TfcTf000.OriginalRearrangement Set
noncomputable section
namespace Gap153

theorem existence : ExistG := fun _ ha => ground_exists ha

theorem J_pos : 0 < J := by unfold J; positivity
theorem C_pos : 0 < C := Real.rpow_pos_of_pos J_pos _

theorem center_radial {u : Profile 3} (hu : IsGroundState A u) (hc : Center u) :
    CenteredRadial u := by
  obtain ⟨f,hf,he⟩ := hc
  refine ⟨fun r => max (f r) 0, ?_, fun _ _ => le_max_right .., ?_⟩
  · intro r hr s hs h
    exact max_le_max (hf (mem_Ici.mpr (mem_Ioi.mp hr).le) (mem_Ici.mpr (mem_Ioi.mp hs).le) h) le_rfl
  filter_upwards [he,hu.isSolution.2.1,(volume : Measure X).ae_ne (0:X)] with x hx hnx hx0
  rw [radialRepresentative, ite_eq_right hx0, ← hx, max_eq_left hnx]

theorem pos_ground {u : Profile 3} (hu : IsGroundState A u) (hc : CenteredRadial u) :
    ∀ᵐ x ∂volume, 0 < u x := by
  obtain ⟨f,hf,hn,he⟩ := hc
  have hwa : u =ᵐ[lebesgue 3] fun x => f ‖x‖ := by
    have hne : ∀ᵐ x ∂lebesgue 3, x ≠ (0 : Space 3) := (volume : Measure (Space 3)).ae_ne _
    filter_upwards [he,hne] with x hx hx0
    rwa [radialRepresentative, ite_eq_right hx0] at hx
  let w : RadialBoundary.WeakRadialWitness u := ⟨f,hf,hn,hwa⟩
  have h2 : A.p < 2 := by norm_num [A]
  exact OriginalPositiveInverse.ground_positiveAE_p_lt_two (params:=A) w hu h2

theorem norm_identity (u : Profile 3) : nr (rho u) = B u ^ ((2:ℝ)/3) := by
  unfold nr B localLq
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [rho,absPow,absPow,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _)]
  norm_num

theorem strict_norm {u : Profile 3}
    (hs : J * (D u)^3 < (B u)^4) : D u < C * nr (rho u)^2 := by
  have hj := J_pos
  have hb : 0 ≤ B u := localLq_nonneg _ _
  have hc : C ^ 3 = J⁻¹ := by
    rw [C, ← Real.rpow_mul_natCast hj.le]
    norm_num [Real.rpow_neg_one]
  have he : (nr (rho u)^2)^3 = B u ^ 4 := by
    rw [norm_identity, ← pow_mul, ← Real.rpow_mul_natCast hb]
    norm_num
  have hh : D u ^ 3 < (C * nr (rho u)^2)^3 := by
    rw [mul_pow, hc, he, ← div_eq_inv_mul, lt_div_iff₀ hj, mul_comm]
    exact hs
  exact lt_of_not_ge fun h => hh.not_ge (pow_le_pow_left₀
    (mul_nonneg C_pos.le (sq_nonneg _)) h 3)

/-- At the common interaction, lowering the cost cannot lose mass. -/
theorem closed_ground {v u : Profile 3} (hv : IsGroundState A v)
    (hu : AdmissibleFunction A u) (hn : NonnegativeAE u)
    (he : interaction A u = interaction A v) (hle : localEnergy A u ≤ localEnergy A v) :
    IsGroundState A u := by
  have hd := hv.isPohozaevCompetitor.interaction_pos adm
  have hz : NonzeroAE u := by
    intro h
    rw [interaction_congr_ae (params:=A) h] at he
    have h0 : interaction A 0 = 0 := by simp [interaction,absPow,Real.zero_rpow adm.p_pos.ne']
    exact hd.ne' (he.symm.trans h0)
  have hc := hu.localEnergy_pos adm hz
  have heq : localEnergy A u = localEnergy A v := by
    have h := hv.le_restored_energy hu hz
    rw [he, ← hv.isPohozaevCompetitor.restoredEnergy_eq_energy adm] at h
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have hr := Restoration.restoringRatio_pos adm.N_pos_real adm.alpha_pos adm.p_pos hc hd
    have hrlt : Restoration.restoringRatio A.N A.alpha A.p (localEnergy A u) (interaction A v) <
        Restoration.restoringRatio A.N A.alpha A.p (localEnergy A v) (interaction A v) :=
      div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left hlt (mul_pos (mul_pos two_pos adm.p_pos) adm.N_pos_real))
        (mul_pos adm.N_add_alpha_pos hd)
    have hh := div_pos adm.alpha_pos adm.N_add_alpha_pos
    exact h.not_gt (mul_lt_mul_of_pos_of_nonneg'
      (mul_lt_mul_of_pos_left hlt hh)
      (Real.rpow_le_rpow hr.le hrlt.le (div_pos adm.N_pos_real adm.alpha_pos).le)
      (Real.rpow_pos_of_pos hr _) (mul_pos hh hv.localEnergy_pos).le)
  refine ground_of_min adm ⟨hu,hz,?_⟩ hn ?_
  · rw [pohozaev_eq_localEnergy, heq, he, ← pohozaev_eq_localEnergy]
    exact hv.isPohozaevCompetitor.2.2
  · intro w hw
    rw [energy_eq_localEnergy,heq,he,← energy_eq_localEnergy]
    exact hv.minimizes _ hw

/- Adapted from Tf031.Existence, kamyururi (712124b5f), keeping ae convergence. -/
theorem eligible_ae {a : Parameters} (ha : a.IsAdmissible) {f : ℕ → Profile a.N}
    (hf : ∀ n, Eligible a (f n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Profile a.N, Eligible a g ∧
      (∀ᵐ x ∂lebesgue a.N, Tendsto (fun n => f (φ n) x) atTop (𝓝 (g x))) := by
  choose U hm hn he using fun n => (hf n).radial
  have hb : ∀ r, 0 < r → ∃ C, ∀ n, U n r ≤ C :=
    fun r hr => ⟨ceiling a r,fun n => (hf n).point ha (hm n) (hn n) (he n) hr⟩
  obtain ⟨φ,hφ,F,hF,hFn,hcount,hconv⟩ := positive_radius_helly_subsequence hm hn hb
  let g : Profile a.N := radialRepresentative F
  have hall : ∀ᵐ x ∂lebesgue a.N, ∀ n, f n x = radialRepresentative (U n) x :=
    ae_all_iff.mpr he
  have ht : ∀ᵐ x ∂lebesgue a.N, Tendsto (fun n => f (φ n) x) atTop (𝓝 (g x)) := by
    filter_upwards [hall,ae_norm_not_mem_countable ha.1 hcount] with x hx hm0
    have hsub : (fun n => f (φ n) x) = (fun n => radialRepresentative (U (φ n)) x) :=
      funext fun n => hx (φ n)
    rw [hsub]
    by_cases hz : x = 0
    · simp only [g,radialRepresentative,hz,ite_true]
      exact tendsto_const_nhds
    · have hr := norm_pos_iff.mpr hz
      have hc : ContinuousWithinAt F (Ioi 0) ‖x‖ := by
        by_contra h
        exact hm0 ⟨hr,h⟩
      simp only [g,radialRepresentative,hz,ite_false]
      exact hconv _ hr hc
  obtain ⟨hg,hc⟩ := cost_fatou ha (f:=fun n => f (φ n)) (fun n => hf _) ht
  exact ⟨φ,hφ,g,⟨hg,⟨F,hF,hFn,EventuallyEq.rfl⟩,hc⟩,
    ht⟩

theorem tendsto_B {f : ℕ → Profile 3} {g : Profile 3} (hf : ∀ n, Eligible A (f n))
    (ht : ∀ᵐ x ∂lebesgue 3, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => B (f n)) atTop (𝓝 (B g)) := by
  have hs : (0:ℝ) < 9/4 := by norm_num
  have hi := ceiling_integrable adm (s:=9/4) (by norm_num) (by norm_num [A])
  apply tendsto_integral_of_dominated_convergence (fun x => ceiling A ‖x‖ ^ ((9:ℝ)/4)) _ hi
  · intro n
    filter_upwards [(hf n).ae_bound adm] with x hx
    change ‖|f n x| ^ ((9:ℝ)/4)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hx hs.le
  · exact ht.mono fun x hx => hx.abs.rpow_const (Or.inr hs.le)
  · exact fun n => ((hf n).adm.1.aestronglyMeasurable.aemeasurable.abs.pow_const _).aestronglyMeasurable

/-- Compactness at the common action level. Only the interaction and the
    intermediate moment have to converge. -/
theorem compact_ground {f : ℕ → Profile 3}
    (hf : ∀ n, IsGroundState A (f n)) (hr : ∀ n, Center (f n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : Profile 3, IsGroundState A u ∧ CenteredRadial u ∧
      Tendsto (fun n => B (f (φ n))) atTop (𝓝 (B u)) := by
  let L := localEnergy A (f 0)
  have hL : 0 < L := (hf 0).localEnergy_pos
  let t := L⁻¹ ^ ((A.N : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr hL) _
  have htn : t ^ A.N = L⁻¹ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_inv_rpow (inv_pos.mpr hL).le adm.N_pos_real.ne'
  let s := t⁻¹
  have hs : 0 < s := inv_pos.mpr ht
  have hsn : s ^ A.N = L := by rw [show s = t⁻¹ from rfl,inv_pow,htn,inv_inv]
  let v := fun n => dilate t (f n)
  have hel (n) : Eligible A (v n) := by
    refine ⟨(hf n).isSolution.1.dilate ht, dilate_centered (center_radial (hf n) (hr n)) ht,?_⟩
    rw [show v n = dilate t (f n) from rfl,localEnergy_dilate _ _ ht,htn,
      (hf n).common_localEnergy (hf 0)]
    exact (inv_mul_cancel₀ hL.ne').le
  obtain ⟨φ,hφ,g,hg,hconv⟩ := eligible_ae adm hel
  let u := dilate s g
  have had : AdmissibleFunction A u := hg.adm.dilate hs
  have hr' : CenteredRadial u := dilate_centered hg.radial hs
  have hn : NonnegativeAE u := dilate_nonnegative hg.nonneg hs
  have hc : localEnergy A u ≤ L := by
    rw [show u = dilate s g from rfl, localEnergy_dilate A _ hs,hsn]
    exact mul_le_of_le_one_right hL.le hg.cost
  have hid : interaction A u = interaction A (f 0) := by
    have hseq := eligible_tendsto adm (f:=fun n => v (φ n)) (fun _ => hel _) hg.adm hconv
    have hx : interaction A g = t ^ ((A.N:ℝ) + A.alpha) * interaction A (f 0) := by
      exact tendsto_nhds_unique hseq (tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
        dsimp only [v]
        rw [interaction_dilate A _ ht,
          (hf (φ n)).common_interaction (hf 0)]))
    rw [show u = dilate s g from rfl, interaction_dilate A _ hs,hx,show s = t⁻¹ from rfl,
      Real.inv_rpow ht.le,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos ht _).ne']
  refine ⟨φ,hφ,u,closed_ground (hf 0) had hn hid hc,hr',?_⟩
  have hb := tendsto_B (f:=fun n => v (φ n)) (fun _ => hel _) hconv
  have hscale (w : Profile 3) : B (dilate s w) = s ^ A.N * B w :=
    localLq_dilate _ _ hs
  rw [show u = dilate s g from rfl, hscale]
  refine (hb.const_mul _).congr' (Eventually.of_forall fun n => ?_)
  change s ^ A.N * localLq (9/4) (dilate t (f (φ n))) = B (f (φ n))
  rw [localLq_dilate _ _ ht,hsn,show t ^ 3 = L⁻¹ from htn,mul_inv_cancel_left₀ hL.ne']
  rfl

theorem uniform (h : Strict) : Uniform := by
  by_contra hn
  unfold Uniform at hn
  push Not at hn
  let d (n : ℕ) := 1 / ((n:ℝ) + 1)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hr ht using fun n => hn (d n) (hd n)
  obtain ⟨φ,hφ,u,hu,hru,hB⟩ := compact_ground hf hr
  have hnrm : Tendsto (fun n => nr (rho (f (φ n)))) atTop (𝓝 (nr (rho u))) := by
    simp only [norm_identity]
    exact hB.rpow_const (Or.inr (by norm_num))
  have hs := strict_norm (h u hu (pos_ground hu hru))
  have hv := (((tendsto_const_nhds (x:=(1:ℝ))).sub (hd0.comp hφ.tendsto_atTop)).mul_const C).mul
    (hnrm.pow 2)
  rw [sub_zero,one_mul] at hv
  apply hs.not_ge
  refine le_of_tendsto hv (Eventually.of_forall fun n => ?_)
  have hx : D (f (φ n)) = D u := (hf (φ n)).common_interaction hu
  exact (ht (φ n)).le.trans hx.le

end Gap153
