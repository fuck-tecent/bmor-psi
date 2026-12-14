import Mathlib
import Conjectures.Tfc.Q4PotentialCover
import Conjectures.Tfc.Tf057Part05

/- Adapted from Goldbach Proofs, Conjectures.Tfc.Q4PotentialCover (Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/92af6268852726c109aeed85f3b52c4ec0a26776/lean/Conjectures/Tfc/Q4PotentialCover.lean
   The kernel split, radial selection, tail argument and kernel normalization
   follow that file, including the estimates of TF-024 (team109, ba3104d23)
   and the positive-radius selection of TF-039 (epiclolia, ef69c7130).
   Here the exponent varies on both sides of four. We rule out vanishing
   directly and compare to one fixed minimizer by restoring its constraint.
   See also the TFC capture note
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/243c7a8980cd5688cb28803d8a461ec88d290945/research/notes/tfc-proofs/support-13-finite-q4-nearby-q-original-ground-X2-capture-sol-v1.md
-/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open TF022Prior.TfcTf000
open TF022Prior.TfcTf000.SolutionRegularity TF022Prior.TfcTf000.Restoration
open TF022Prior.HardCap TF022Prior.CriticalScale
open Q4C (X F a V ρ Env Center major density_bound int_major
  positive_radius_helly_subsequence density_field_uniform)

namespace Orbit120

abbrev par (q : ℝ) : Parameters := ⟨3,1,3/2,q⟩
def Band (q : ℝ) : Prop := 7/2 ≤ q ∧ q ≤ 9/2
abbrev State (q : ℝ) (u : F) := IsGroundState (par q) u
def Rad (q : ℝ) (u : F) := State q u ∧ Center u

theorem band_adm {q : ℝ} (h : Band q) : (par q).IsAdmissible := by
  norm_num [Parameters.IsAdmissible, par]
  linarith [h.1]

theorem existence {q : ℝ} (h : Band q) : ∃ u : F, State q u := by
  have hp : (TfcTf000.Parameters.mk 3 1 (3/2) q).IsAdmissible := by
    norm_num [TfcTf000.Parameters.IsAdmissible]
    linarith [h.1]
  obtain ⟨u,hu⟩ := Direct057.ground_exists hp
  exact ⟨u,hu⟩

private def nearCost : ℝ := ∫ z : X, ‖rieszNearKernel 3 1 z‖
private def farCost : ℝ :=
  |kernelCost (rieszFarKernel 3 1) 4 + momentBound 3 1 (3/2)/(4/3)|

private theorem nearCost_nn : 0 ≤ nearCost := integral_nonneg (fun _ => norm_nonneg _)
private theorem farCost_nn : 0 ≤ farCost := abs_nonneg _

set_option maxHeartbeats 1000000 in
private theorem moments {q : ℝ} (hq : Band q) {u : F} (hg : State q u) :
    massL2 u + localLq q u ≤ momentBound 3 1 (3/2) :=
  ground_uniform_moments (a:=par q) (u:=u) hg (by norm_num [par]) (show 2 ≤ q by linarith [hq.1])

set_option maxHeartbeats 1000000 in
private theorem field_peak_est {q : ℝ} (hq : Band q) {u : F} (hg : State q u) (x : X) :
    V u x ≤ nearCost * (essSup u volume) ^ (3/2:ℝ) + farCost := by
  let M := essSup u volume
  have hcap : ∀ᵐ y ∂volume, ‖ρ u y‖ ≤ M^(3/2:ℝ) := by
    filter_upwards [(peak_ae_bound hg).1, hg.isSolution.2.1] with y hy hy'
    change ‖|u y|^(3/2:ℝ)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg hy']
    exact Real.rpow_le_rpow hy' hy (by norm_num)
  have hnK : MemLp (rieszNearKernel 3 1) 1 volume := by
    simpa [lebesgue] using rieszNearKernel_memLp (N:=3) (alpha:=1) (by decide)
      zero_lt_one (by norm_num) zero_lt_one (by norm_num)
  have hnear : Integrable (fun y => rieszNearKernel 3 1 (x-y)) volume :=
    (memLp_one_iff_integrable.mp hnK).comp_sub_left x
  have hmeas : AEStronglyMeasurable (ρ u) volume :=
    (hg.isSolution.1.1.aemeasurable.norm.pow_const (3/2:ℝ)).aestronglyMeasurable.congr
      (ae_of_all _ fun y => by simp only [ρ,absPow,Real.norm_eq_abs])
  have hi : Integrable (fun y => rieszNearKernel 3 1 (x-y)*ρ u y) volume :=
    hnear.mul_bdd hmeas hcap
  have hnearB : kernelPotential (rieszNearKernel 3 1) (ρ u) x ≤ nearCost * M^(3/2:ℝ) := by
    calc
      _ ≤ ∫ y, ‖rieszNearKernel 3 1 (x-y)‖ * M^(3/2:ℝ) := by
        apply integral_mono_ae hi (hnear.norm.mul_const _)
        filter_upwards [hcap] with y hy
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      _ = nearCost * M^(3/2:ℝ) := by
        rw [integral_mul_const, integral_sub_left_eq_self
          (fun z : X => ‖rieszNearKernel 3 1 z‖) volume x]
        rfl
  obtain ⟨hf,hf'⟩ := row_from_moments (a:=par q) (K:=rieszFarKernel 3 1) hg.isAdmissible
    hg.isSolution.1 (show 1<(4/3:ℝ) by norm_num) (show 1<(4:ℝ) by norm_num)
    (by norm_num) (by norm_num [par]) (by norm_num [par]; linarith [hq.1])
    (rieszFarKernel_memLp (by decide) zero_lt_one (by norm_num) (by norm_num) (by norm_num))
    (moments hq hg) x
  change potential (par q) u x ≤ _
  rw [potential_eq_split (params:=par q) (u:=u) hi hf]
  exact add_le_add hnearB (((le_abs_self _).trans hf').trans (le_abs_self _))


def baseBound : ℝ := (1 + nearCost + farCost)^2

theorem peak_bound {q : ℝ} (hq : Band q) {u : F} (hg : State q u) :
    essSup u volume ≤ baseBound := by
  let M := essSup u volume
  have hM : 0 < M := (peak_ae_bound hg).2
  have hn := nearCost_nn
  have hf := farCost_nn
  change M ≤ _
  unfold baseBound
  rcases le_total M 1 with hm | hm
  · nlinarith
  let D := 1 + nearCost * M^(3/2:ℝ) + farCost
  have hD : 0 ≤ D := by unfold D; positivity
  have hD1 : 1 ≤ D := by
    unfold D
    linarith [mul_nonneg hn (Real.rpow_nonneg hM.le (3/2))]
  have hu : ∀ᵐ x ∂volume, u x ≤ Real.sqrt D := by
    filter_upwards [hg.2.1.2.2.2,hg.2.1.2.1] with x he hx
    refine (Real.le_sqrt hx hD).mpr ?_
    rcases le_total (u x) 1 with hu|hu
    · nlinarith
    have he' : u x ^ (q-(3/2:ℝ)) ≤ V u x :=
      pow_sub_le_field (zero_lt_one.trans_le hu) he
    have hp := Real.rpow_le_rpow_of_exponent_le hu
      (show (2:ℝ) ≤ q-3/2 by linarith [hq.1])
    rw [Real.rpow_two] at hp
    unfold D
    linarith [field_peak_est hq hg x]
  have hle : M ≤ Real.sqrt D :=
    essSup_le_of_ae_le _ hu (isCoboundedUnder_le_of_eventually_le _ hg.2.1.2.1)
  have h := (Real.le_sqrt hM.le hD).mp hle
  have h1 := Real.one_le_rpow hm (show (0:ℝ) ≤ 3/2 by norm_num)
  have hid : Real.sqrt M * M^(3/2:ℝ) = M^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM, show (1:ℝ)/2+3/2=2 by norm_num, Real.rpow_two]
  have hl : Real.sqrt M ≤ 1 + nearCost + farCost := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hM (3/2:ℝ))
    unfold D at h
    linarith [mul_le_mul_of_nonneg_left h1 hf]
  nlinarith [Real.sq_sqrt hM.le, Real.sqrt_nonneg M]

private def initBound : ℝ := (momentBound 3 1 (3/2) / AlphaZero.unitVolume 3) ^ ((2:ℝ)⁻¹)

set_option maxHeartbeats 1000000 in
private theorem first_tail {q : ℝ} (hq : Band q) {u : F} (hg : Rad q u) :
    ∀ᵐ x ∂volume, ρ u x * ‖x‖^((1:ℝ)+5/4) ≤ initBound^(3/2:ℝ) := by
  obtain ⟨w,hw,hw'⟩ := hg.2
  let f : F := fun x => max (w ‖x‖₊) 0
  have hf : u =ᵐ[volume] f := by
    filter_upwards [hw',hg.1.isSolution.2.1] with x hx hn
    simp only [f,← hx,max_eq_left hn]
  have hfm : MemLp f 2 volume := hg.1.isSolution.1.1.ae_eq hf
  have hi : Integrable (absPow 2 f) (lebesgue 3) := by
    change Integrable (fun x => |f x|^(2:ℝ)) volume
    simpa only [Real.rpow_two,Real.norm_eq_abs] using
      hfm.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hb : localLq 2 f ≤ momentBound 3 1 (3/2) := by
    have he : localLq 2 f = massL2 u := by
      rw [← localLq_congr_ae (u:=u) (v:=f) hf]
      simp only [localLq,absPow,massL2,Real.rpow_two]
    rw [he]
    exact (le_add_of_nonneg_right (integral_nonneg (fun x => Real.rpow_nonneg
      (abs_nonneg (u x)) (q:ℝ)))).trans (moments hq hg.1)
  have hfn (x) : 0 ≤ f x := le_max_right _ _
  have hmono : ∀ {x y : X}, ‖x‖ ≤ ‖y‖ → f y ≤ f x := by
    intro x y hxy
    exact max_le_max (hw (show ‖x‖₊ ≤ ‖y‖₊ from hxy)) le_rfl
  filter_upwards [hf,volume.ae_ne (0:X)] with x hx hn
  have hx0 := norm_pos_iff.mpr hn
  have hl : f x ≤ initBound * ‖x‖^(-(3/2:ℝ)) := by
    simpa only [initBound,Nat.cast_ofNat] using radial_moment_bound
      (by norm_num : (0:ℝ) < 2) hfn hmono hi hb hn
  rw [Real.rpow_neg hx0.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)] at hl
  have hh := Real.rpow_le_rpow (mul_nonneg (hfn _) (Real.rpow_nonneg hx0.le _)) hl
    (show (0:ℝ) ≤ 3/2 by norm_num)
  rw [Real.mul_rpow (hfn _) (Real.rpow_nonneg hx0.le _),←Real.rpow_mul hx0.le,
    show (3/2:ℝ)*(3/2) = 1+5/4 by norm_num] at hh
  simpa only [ρ,absPow,hx,abs_of_nonneg (hfn _)] using hh

private theorem second_tail {q : ℝ} {u : F} (hu : Rad q u) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ x : X, x ≠ 0 → V u x ≤ D * ‖x‖^(-(5/4:ℝ))) :
    ∀ᵐ x ∂volume, ρ u x ≤ D^(3:ℝ) * ‖x‖^(-(15/4:ℝ)) := by
  filter_upwards [volume.ae_ne (0:X), hu.1.isSolution.2.1, hu.1.isSolution.2.2.2]
    with x hx hn he
  change |u x|^(3/2:ℝ) ≤ _
  rw [abs_of_nonneg hn]
  rcases hn.eq_or_lt with hz|hz
  · rw [← hz,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
    positivity
  have hl : (u x)^(2-(par q).p) ≤ V u x := by
    change _ ≤ potential (par q) u x
    rw [RadialBoundary.boundaryNonlinearity_of_equation hz he]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hz.le _)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hz.le _) (hl.trans (hv x hx))
    (show (0:ℝ) ≤ 3 by norm_num)
  rwa [← Real.rpow_mul hz.le, show (2-(par q).p)*3 = 3/2 by norm_num [par],
    Real.mul_rpow hD (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _),
    show -(5/4:ℝ)*3 = -(15/4) by norm_num] at hh

private theorem joint_decay {m r y L T : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hy : 0 ≤ y) (hl : y ≤ L) (ht : y ≤ T*r^(-m)) :
    y ≤ max L T * 2^m * (1+r)^(-m) := by
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+r),← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < (1+r)^m)]
  rcases le_total r 1 with h|h
  · exact mul_le_mul (hl.trans (le_max_left _ _))
      (Real.rpow_le_rpow (by positivity) (by linarith) hm.le)
      (by positivity) (hy.trans (hl.trans (le_max_left _ _)))
  rw [Real.rpow_neg hr.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hr m)] at ht
  calc
    _ ≤ y*(r*2)^m := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hm.le) hy
    _ = y*r^m*2^m := by rw [Real.mul_rpow hr.le (by norm_num),mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (ht.trans (le_max_right _ _)) (by positivity)

set_option maxHeartbeats 1000000 in
theorem envelope : ∃ B : ℝ, 0 < B ∧ ∀ q, Band q → ∀ u : F, Rad q u → Env B u := by
  obtain ⟨K,hK,hrow⟩ := TF022B.weighted_riesz (N:=3) (by decide)
    zero_lt_one (show (0:ℝ)<5/4 by norm_num) (by norm_num)
  let C := |initBound^(3/2:ℝ)|
  let D := K*C
  have hD : 0 ≤ D := mul_nonneg (zero_le_one.trans hK) (abs_nonneg _)
  let B := max baseBound (max (baseBound^(3/2:ℝ)) (D^(3:ℝ)) * 2^(15/4:ℝ))
  have hbase : 0 < baseBound := by
    unfold baseBound
    have hn := nearCost_nn
    have hf := farCost_nn
    positivity
  refine ⟨B,hbase.trans_le (le_max_left _ _),?_⟩
  intro q hq u hg
  have hV : ∀ x : X, x ≠ 0 → V u x ≤ D * ‖x‖^(-(5/4:ℝ)) :=
    hrow (ρ u) C (abs_nonneg _) ((first_tail hq hg).mono fun _ hx => hx.trans (le_abs_self _))
  filter_upwards [volume.ae_ne (0:X), (peak_ae_bound hg.1).1, hg.1.isSolution.2.1,
    second_tail hg hD hV] with x hx hp hn ht
  have hl : |u x| ≤ baseBound := (abs_of_nonneg hn).le.trans (hp.trans (peak_bound hq hg.1))
  refine ⟨hl.trans (le_max_left _ _),?_⟩
  have hd := joint_decay (by norm_num : (0:ℝ) < 15/4) (norm_pos_iff.mpr hx)
    (Real.rpow_nonneg (abs_nonneg (u x)) (3/2:ℝ))
    (Real.rpow_le_rpow (abs_nonneg _) hl (by norm_num)) ht
  exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem select_centered {B : ℝ} {q : ℕ → ℝ} {u : ℕ → F} (hg : ∀ j, Rad (q j) (u j))
    (he : ∀ j, Env B (u j)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v : F, Center v ∧
      ∀ᵐ x ∂(volume : Measure X), Tendsto (fun j => u (σ j) x) atTop (𝓝 (v x)) := by
  choose w hw heq using fun j => (hg j).2
  let f (j : ℕ) (r : ℝ) := min B (max 0 (w j r.toNNReal))
  have hB : 0 ≤ B := by
    obtain ⟨x,hx⟩ := (he 0).exists
    exact (abs_nonneg _).trans hx.1
  have hanti (j) : AntitoneOn (f j) (Ioi 0) :=
    fun _ _ _ _ hrs => min_le_min le_rfl (max_le_max le_rfl (hw j (Real.toNNReal_mono hrs)))
  obtain ⟨σ,hσ,g,hg',_,hcount,hl⟩ := positive_radius_helly_subsequence hanti
    (fun j r _ => le_min hB (le_max_left _ _)) (fun r _ => ⟨B,fun j => min_le_left _ _⟩)
  let W : NNReal → ℝ := fun r => if r = 0 then B else min B (g r)
  have hW : Antitone W := by
    intro x y hxy
    unfold W
    split_ifs with hy hx hx
    · exact le_rfl
    · exact (hx (le_antisymm (hxy.trans_eq hy) (bot_le : (0:NNReal) ≤ x))).elim
    · exact min_le_left _ _
    · exact min_le_min le_rfl (hg' (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx))
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy)) (NNReal.coe_le_coe.mpr hxy))
  refine ⟨σ,hσ,fun x => W ‖x‖₊,⟨W,hW,EventuallyEq.rfl⟩,?_⟩
  have hrow : ∀ᵐ x ∂(volume : Measure X), ∀ j, u j x = min B (f j ‖x‖) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [heq j,he j,(hg j).1.isSolution.2.1] with x hx hbx hx0
    have hxB := (le_abs_self (u j x)).trans hbx.1
    simp only [f,show ‖x‖.toNNReal = ‖x‖₊ from NNReal.eq (Real.coe_toNNReal _ (norm_nonneg _)),←hx,max_eq_right hx0,min_eq_right hxB]
  have hn : ∀ᵐ x ∂(volume : Measure X), x ≠ 0 := volume.ae_ne _
  filter_upwards [hn,hrow,CriticalProfile.ae_norm_not_mem_countable (N:=3) (by decide) hcount]
    with x hx hxj hxc
  have hr := norm_pos_iff.mpr hx
  have hlim := hl _ hr (by by_contra H; exact hxc ⟨hr,H⟩)
  change Tendsto _ _ (𝓝 (W ‖x‖₊))
  rw [show W ‖x‖₊ = min B (g ‖x‖) from ite_eq_right (nnNorm_ne_zero_iff.mpr hx)]
  exact (tendsto_const_nhds.min hlim).congr fun j => (hxj _).symm

theorem measurable_density {q : ℝ} {u : F} (hg : Rad q u) :
    AEStronglyMeasurable (ρ u) volume :=
  (hg.1.isSolution.1.1.aemeasurable.norm.pow_const (3/2:ℝ)).aestronglyMeasurable.congr
    (ae_of_all _ fun y => by simp only [ρ,absPow,Real.norm_eq_abs])

theorem field_limit {B : ℝ} (hB : 0 < B) {q : ℕ → ℝ} {u : ℕ → F} {v : F}
    (hg : ∀ j, Rad (q j) (u j)) (he : ∀ j, Env B (u j))
    (ht : ∀ᵐ x ∂(volume : Measure X), Tendsto (fun j => u j x) atTop (𝓝 (v x))) :
    Tendsto (fun j => ∫ x, ρ (u j) x) atTop (𝓝 (∫ x, ρ v x)) ∧
      TendstoUniformly (fun j => V (u j)) (V v) atTop := by
  have hpt : ∀ᵐ x ∂(volume : Measure X), Tendsto (fun j => ρ (u j) x) atTop (𝓝 (ρ v x)) :=
    ht.mono fun x hx => hx.abs.rpow_const (p:=3/2) (.inr (by norm_num))
  have hm j := measurable_density (hg j)
  have hm' := aestronglyMeasurable_of_tendsto_ae atTop hm hpt
  have hb j := density_bound (he j)
  have hvb : ∀ᵐ x ∂(volume : Measure X), ‖ρ v x‖ ≤ major B x ∧ ‖ρ v x‖ ≤ B^(3/2 : ℝ) := by
    filter_upwards [ae_all_iff.mpr hb,hpt] with x hx hl
    exact ⟨le_of_tendsto hl.norm (Eventually.of_forall fun j => (hx j).1),
      le_of_tendsto hl.norm (Eventually.of_forall fun j => (hx j).2)⟩
  refine ⟨tendsto_integral_filter_of_dominated_convergence (major B)
    (Eventually.of_forall hm) (Eventually.of_forall fun j => (hb j).mono fun _ h => h.1)
    (int_major B) hpt,?_⟩
  refine density_field_uniform (N:=3) (α:=1) (M:=B^(3/2:ℝ)) (f:=fun j => ρ (u j)) (g:=ρ v)
    (by decide) zero_lt_one (by norm_num) (by positivity)
    ((int_major B).mono' hm' (hvb.mono fun _ h => h.1))
    (Eventually.of_forall fun j => (int_major B).mono' (hm j) ((hb j).mono fun _ h => h.1))
    (Eventually.of_forall fun j => (hvb.and (hb j)).mono fun _ h => ⟨h.2.2,h.1.2⟩) ?_
  have H : Tendsto (fun j => ∫ y, |ρ (u j) y-ρ v y|) atTop (𝓝 (∫ _ : X, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => major B x + major B x)
    · exact Eventually.of_forall fun j => ((hm j).sub hm').norm
    · apply Eventually.of_forall
      intro j
      filter_upwards [hb j,hvb] with x hx hy
      rw [Real.norm_of_nonneg (abs_nonneg _),←Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add hx.1 hy.1)
    · exact (int_major B).add (int_major B)
    · exact hpt.mono fun x hx => by simpa using (hx.sub_const (ρ v x)).abs
  simpa [lebesgue] using H

/-- The same radius works for all states with this a.e. majorant. -/
private theorem far_approx {B : ℝ} (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ {q : ℝ} (u : F), Rad q u → Env B u → ∀ x : X, T ≤ ‖x‖ →
      |‖x‖^2 * V u x - rieszConstant 3 1 * (∫ y, ρ u y)| < ε := by
  obtain ⟨T,hT,hfar⟩ := TF022B.far_uniform (N:=3) (m:=2) (β:=15/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB.le (rieszConstant 3 1) ε hε
  refine ⟨T,hT,?_⟩
  intro q u hg he x hx
  let b := fun y : X => B * (1 + ‖y‖)^(-(15/4 : ℝ))
  let f := fun y => min (ρ u y) (b y)
  have heq : ρ u =ᵐ[volume] f := he.mono fun _ hy => (min_eq_left hy.2).symm
  have hf : AEStronglyMeasurable f volume :=
    (measurable_density hg).congr heq
  have hpos (y : X) : 0 ≤ f y := le_min (Real.rpow_nonneg (abs_nonneg _) _) (by unfold b; positivity)
  have hV : V u x = ∫ y, (if x-y=0 then 0 else rieszConstant 3 1 * ‖x-y‖^(-(2:ℝ)))*f y := by
    apply integral_congr_ae
    filter_upwards [heq] with y hy
    change rieszKernel 3 1 (x-y) * ρ u y = _
    rw [hy]
    simp only [rieszKernel,rieszKernelWithOrigin,show (1:ℝ)-(↑(3:ℕ):ℝ) = -2 by norm_num]
  rw [hV, integral_congr_ae heq, ← Real.rpow_two]
  exact hfar f hf hpos (fun y => min_le_right _ _) x hx

theorem weighted_limit {B : ℝ} (hB : 0 < B) {q : ℕ → ℝ} {u : ℕ → F} {v : F}
    (hg : ∀ j, Rad (q j) (u j)) (he : ∀ j, Env B (u j)) (hv : Rad 4 v) (hev : Env B v)
    (ht : TendstoUniformly (fun j => V (u j)) (V v) atTop)
    (hm : Tendsto (fun j => ∫ x, ρ (u j) x) atTop (𝓝 (∫ x, ρ v x))) :
    TendstoUniformly (fun j x => (1+‖x‖^2)*V (u j) x) (fun x => (1+‖x‖^2)*V v x) atTop := by
  rw [Metric.tendstoUniformly_iff] at ht ⊢
  intro ε hε
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨T,hT,hfar⟩ := far_approx hB hε'
  have hm' := Metric.tendsto_nhds.mp (hm.const_mul (rieszConstant 3 1)) (ε/4) hε'
  filter_upwards [ht (ε/4) hε',ht (ε/(1+T^2)) (by positivity),hm'] with j hj hk hmj
  intro x
  rw [Real.dist_eq]
  rcases le_total ‖x‖ T with hin|hout
  · have hs : 1+‖x‖^2 ≤ 1+T^2 := by gcongr
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1+‖x‖^2)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    rw [mul_comm, ← lt_div_iff₀ (by positivity), ← Real.dist_eq]
    exact hk x
  · have hx := hj x
    rw [Real.dist_eq] at hx hmj
    have h₁ := abs_lt.mp (hfar v hv hev x hout)
    have h₂ := abs_lt.mp (hfar (u j) (hg j) (he j) x hout)
    rw [abs_lt] at hx hmj ⊢
    constructor <;> linarith

def dom (B : ℝ) (x : X) : ℝ := major B x * (max 1 B)^(5:ℝ)

theorem pow_bound {B s : ℝ} {u : F} (he : Env B u) (hs : 2 ≤ s) (hs' : s ≤ 5) :
    ∀ᵐ x ∂volume, ‖absPow s u x‖ ≤ dom B x := by
  filter_upwards [he] with x hx
  have hx' : |u x| ≤ max 1 B := hx.1.trans (le_max_right _ _)
  have hp := Real.rpow_le_rpow (abs_nonneg _) hx'
    (show 0 ≤ s-3/2 by linarith)
  have hp' := Real.rpow_le_rpow_of_exponent_le (le_max_left (1:ℝ) B)
    (show s-3/2 ≤ 5 by linarith)
  change |(|u x|^s)| ≤ major B x * _
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    show |u x|^s = |u x|^(3/2:ℝ)*|u x|^(s-3/2) by
      rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by linarith),
          show (3:ℝ)/2+(s-3/2)=s by ring]]
  exact mul_le_mul hx.2 (hp.trans hp') (Real.rpow_nonneg (abs_nonneg _) _)
    ((Real.rpow_nonneg (abs_nonneg _) _).trans hx.2)

theorem pow_meas {u : F} (hm : AEStronglyMeasurable u volume) (s : ℝ) :
    AEStronglyMeasurable (absPow s u) volume :=
  (hm.aemeasurable.norm.pow_const s).aestronglyMeasurable.congr
    (ae_of_all _ fun y => by simp only [absPow,Real.norm_eq_abs])

theorem mem_band {B : ℝ} {u : F} (he : Env B u) (hm : AEStronglyMeasurable u volume)
    {s : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 5) : MemLp u (ENNReal.ofReal s) volume := by
  have hp : 0 < s := by linarith
  have hi : Integrable (absPow s u) volume :=
    ((int_major B).mul_const _).mono' (pow_meas hm s) (pow_bound he hs hs')
  apply (integrable_norm_rpow_iff hm (by simp [hp]) (by simp)).mp
  change Integrable (fun x => |u x|^s) volume at hi
  simpa only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs] using hi

theorem vary {B r : ℝ} {s : ℕ → ℝ} {u : ℕ → F} {v : F}
    (hm : ∀ j, AEStronglyMeasurable (u j) volume)
    (he : ∀ j, Env B (u j))
    (ht : ∀ᵐ x ∂(volume : Measure X), Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hs : ∀ j, 2 ≤ s j) (hs' : ∀ j, s j ≤ 5)
    (h : Tendsto s atTop (𝓝 r)) (hr : 0 < r) :
    Tendsto (fun j => localLq (s j) (u j)) atTop (𝓝 (localLq r v)) := by
  exact tendsto_integral_filter_of_dominated_convergence (dom B)
    (Eventually.of_forall fun j => pow_meas (hm j) (s j))
    (Eventually.of_forall fun j => pow_bound (he j) (hs j) (hs' j))
    ((int_major B).mul_const _)
    (ht.mono fun x hx => hx.abs.rpow h (.inr hr))

theorem env_limit {B : ℝ} {u : ℕ → F} {v : F}
    (he : ∀ j, Env B (u j))
    (ht : ∀ᵐ x ∂(volume : Measure X), Tendsto (fun j => u j x) atTop (𝓝 (v x))) :
    Env B v := by
  filter_upwards [ae_all_iff.mpr he,ht] with x hx hl
  exact ⟨le_of_tendsto hl.abs (Eventually.of_forall fun j => (hx j).1),
    le_of_tendsto (hl.abs.rpow_const (p:=3/2) (.inr (by norm_num)))
      (Eventually.of_forall fun j => (hx j).2)⟩

theorem local_limit {B : ℝ} {q : ℕ → ℝ} {u : ℕ → F} {v : F}
    (hq : ∀ j, Band (q j)) (hq4 : Tendsto q atTop (𝓝 4))
    (hm : ∀ j, AEStronglyMeasurable (u j) volume)
    (he : ∀ j, Env B (u j))
    (hu : ∀ᵐ x ∂(volume : Measure X), Tendsto (fun j => u j x) atTop (𝓝 (v x))) :
    Tendsto (fun j => localEnergy (par (q j)) (u j)) atTop (𝓝 (localEnergy a v)) := by
  have h2 : Tendsto (fun j => massL2 (u j)) atTop (𝓝 (massL2 v)) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using
      (vary (s := fun _ => 2) hm he hu (fun _ => le_rfl)
        (fun _ => by norm_num) tendsto_const_nhds (by norm_num))
  have hb := vary (s:=q) hm he hu (fun j => by linarith [(hq j).1])
    (fun j => by linarith [(hq j).2]) hq4 (by norm_num)
  exact (h2.div_const 2).add (hb.div hq4 (by norm_num))

theorem field_large {q : ℝ} (hq : Band q) {u : F} (hg : State q u) :
    ¬ ∀ x : X, V u x < 1/4 := by
  intro hs
  have hA := AdmissibleFunction.massL2_pos hg.2.1.1 hg.2.1.2.2.1
  have hB : 0 ≤ localLq q u := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hq0 : 0 < q := by linarith [hq.1]
  have hD : interaction (par q) u = massL2 u + localLq q u :=
    ground_moment_eq hg (by norm_num [par]) (show 1 < q by linarith [hq.1])
  have hP := hg.2.2.1.2.2
  rw [pohozaev_eq_localEnergy, hD] at hP
  norm_num [par, localEnergy] at hP
  have low : massL2 u ≤ 8 * localLq q u := by
    linarith [div_nonneg hB hq0.le]
  have hpoint : ∀ᵐ x ∂volume, |u x|^q ≤ (1/16:ℝ)*|u x|^2 := by
    filter_upwards [hg.2.1.2.1,hg.2.1.2.2.2] with x hn he
    rw [abs_of_nonneg hn]
    rcases hn.eq_or_lt with hz|hz
    · rw [← hz,Real.zero_rpow hq0.ne']
      norm_num
    have hV : Real.sqrt (u x) ≤ V u x := by
      rw [Real.sqrt_eq_rpow]
      rw [show (1:ℝ)/2 = 2-(par q).p by norm_num [par]]
      change _ ≤ potential (par q) u x
      rw [RadialBoundary.boundaryNonlinearity_of_equation hz he]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hz.le _)
    have hu : u x ≤ 1/16 := by
      nlinarith [Real.sq_sqrt hz.le, Real.sqrt_nonneg (u x), hs x]
    have he' := Real.rpow_le_rpow_of_exponent_ge hz (by linarith)
      (show (1:ℝ) ≤ q-2 by linarith [hq.1])
    rw [Real.rpow_one] at he'
    rw [show u x^q = u x^(q-2) * u x^2 by
      rw [← Real.rpow_two, ← Real.rpow_add hz, sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right (he'.trans hu) (sq_nonneg _)
  have h2 : Integrable (fun x => |u x|^2) volume := by
    simpa [Real.norm_eq_abs,Real.rpow_two,lebesgue] using
      hg.2.1.1.1.integrable_norm_rpow (by norm_num) (by norm_num)
  have hj : MemLp u (ENNReal.ofReal q) volume := hg.2.1.1.2
  have hqi : Integrable (fun x => |u x|^q) volume := by
    simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using
      hj.integrable_norm_rpow (by simp [hq0]) (by simp)
  have hsmall : localLq q u ≤ (1/16:ℝ)*massL2 u := by
    have h := integral_mono_ae hqi (h2.const_mul (1/16:ℝ)) hpoint
    rw [integral_const_mul] at h
    exact h
  linarith

theorem nz_limit {q : ℕ → ℝ} {u : ℕ → F} {v : F}
    (hq : ∀ j, Band (q j)) (hg : ∀ j, Rad (q j) (u j))
    (hv : TendstoUniformly (fun j => V (u j)) (V v) atTop) :
    NonzeroAE v := by
  intro he
  have hvz (x : X) : V v x = 0 := by
    rw [show V v x = V 0 x from potential_congr_ae (params:=a) he x]
    simp [V,potential,absPow,a,Real.zero_rpow (show (3:ℝ)/2 ≠ 0 by norm_num)]
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformly_iff.mp hv (1/4) (by norm_num)).exists
  apply field_large (hq j) (hg j).1
  intro x
  have hx := hj x
  rw [Real.dist_eq,hvz,zero_sub,abs_neg] at hx
  exact lt_of_abs_lt hx

theorem recenter {q : ℝ} {u : F} (hu : State q u) :
    ∃ b : X, Rad q (TF022Prior.TfcTf000.translate (-b) u) := by
  obtain ⟨b,f,hf,_,he⟩ := OriginalSymmetry.original_ground_translated_weak_radial hu
  have ht : State q (TF022Prior.TfcTf000.translate (-b) u) :=
    (isGroundState_translate_iff (par q) (-b) u).mpr hu
  let M := essSup (TF022Prior.TfcTf000.translate (-b) u) volume
  let g := fun r : NNReal => if r = 0 then M else min M (f r)
  have hag : Antitone g := by
    intro x y hxy
    unfold g
    split_ifs with hy hx hx
    · exact le_rfl
    · exact (hx (le_antisymm (hxy.trans_eq hy) (bot_le : (0:NNReal) ≤ x))).elim
    · exact min_le_left _ _
    · exact min_le_min le_rfl (hf (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx))
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy)) (NNReal.coe_le_coe.mpr hxy))
  refine ⟨b, ht, g, hag, ?_⟩
  have hm := (measurePreserving_add_right (volume : Measure X) b).quasiMeasurePreserving
  have he' : ∀ᵐ x ∂(volume : Measure X), TF022Prior.TfcTf000.translate (-b) u x = f ‖x‖ := by
    filter_upwards [hm.ae he] with x hx
    simpa only [TF022Prior.TfcTf000.translate, sub_neg_eq_add, add_sub_cancel_right] using hx
  filter_upwards [he', volume.ae_ne (0:X), (peak_ae_bound ht).1] with x hx h0 hM
  change TF022Prior.TfcTf000.translate (-b) u x = g ‖x‖₊
  rw [show g ‖x‖₊ = min M (f ‖x‖) from ite_eq_right (nnNorm_ne_zero_iff.mpr h0), ← hx]
  exact (min_eq_right hM).symm

theorem four : Band 4 := by norm_num [Band]

theorem ref_exists : ∃ w : F, Rad 4 w := by
  obtain ⟨u,hu⟩ := existence four
  obtain ⟨b,hb⟩ := recenter hu
  exact ⟨_,hb⟩

theorem restored_limit {q : ℕ → ℝ} {w : F} (hw : State 4 w)
    (ht : Tendsto (fun j => localEnergy (par (q j)) w) atTop (𝓝 (localEnergy a w))) :
    Tendsto (fun j => restoredEnergy (↑(3:ℕ)) 1 (3/2) (localEnergy (par (q j)) w)
      (interaction a w)) atTop (𝓝 (energy a w)) := by
  have h := IsPohozaevCompetitor.restoredEnergy_eq_energy (params:=a) hw.2.2.1 hw.1
  rw [← h]
  unfold restoredEnergy restoringRatio
  exact (ht.const_mul _).mul
    (((ht.const_mul _).div_const _).rpow_const (.inr (by norm_num [a])))

theorem ground_limit {B : ℝ}
    (hbase : ∀ q, Band q → ∀ w : F, Rad q w → Env B w)
    {q : ℕ → ℝ} {u : ℕ → F} {v : F}
    (hq : ∀ j, Band (q j)) (hq4 : Tendsto q atTop (𝓝 4))
    (hg : ∀ j, Rad (q j) (u j)) (hc : Center v)
    (ht : ∀ᵐ x ∂(volume : Measure X), Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hv : TendstoUniformly (fun j => V (u j)) (V v) atTop) : Rad 4 v := by
  have ha := band_adm four
  have he (j) := hbase (q j) (hq j) _ (hg j)
  have hm (j) : AEStronglyMeasurable (u j) volume :=
    (hg j).1.2.1.1.1.aestronglyMeasurable
  have hvb := env_limit he ht
  have hvm := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  have hadd : AdmissibleFunction a v := by
    constructor
    · simpa [lebesgue] using mem_band hvb hvm (s:=2) le_rfl (by norm_num)
    · exact mem_band hvb hvm (s:=4) (by norm_num) (by norm_num)
  have hnz := nz_limit hq hg hv
  have hn : NonnegativeAE v := by
    filter_upwards [ht, ae_all_iff.mpr (fun j => (hg j).1.2.1.2.1)] with x hx hnn
    exact ge_of_tendsto hx (Eventually.of_forall hnn)
  have heq : SatisfiesEquation a v := by
    filter_upwards [ht, ae_all_iff.mpr (fun j => (hg j).1.2.1.2.2.2)] with x hx hx'
    have hL := hx.add (hx.rpow (hq4.sub_const 1) (.inr (by norm_num)))
    have hR := (hv.tendsto_at x).mul (hx.rpow_const (p := a.p - 1) (.inr (by norm_num [a])))
    exact tendsto_nhds_unique (hL.congr' (Eventually.of_forall hx')) hR
  have hs : IsSolution a v := ⟨hadd, hn, hnz, heq⟩
  have hC := local_limit hq hq4 hm he ht
  have h2 : Tendsto (fun j => massL2 (u j)) atTop (𝓝 (massL2 v)) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using
      (vary (s := fun _ => 2) hm he ht (fun _ => le_rfl)
        (fun _ => by norm_num) tendsto_const_nhds (by norm_num))
  have hB := vary (s:=q) hm he ht (fun j => by linarith [(hq j).1])
    (fun j => by linarith [(hq j).2]) hq4 (by norm_num)
  have hD : Tendsto (fun j => interaction (par (q j)) (u j)) atTop
      (𝓝 (interaction a v)) := by
    rw [IsSolution.nehari hs ha]
    apply (h2.add hB).congr
    intro j
    exact (IsSolution.nehari (hg j).1.2.1 (hg j).1.1).symm
  have hP : pohozaev a v = 0 := by
    have hp : Tendsto (fun j => pohozaev (par (q j)) (u j)) atTop
        (𝓝 (pohozaev a v)) := by
      simp only [pohozaev_eq_localEnergy]
      exact (hC.const_mul _).sub ((hD.const_mul _).div_const _)
    exact tendsto_nhds_unique hp
      (tendsto_const_nhds.congr fun j => (hg j).1.2.2.1.2.2.symm)
  refine ⟨⟨ha, hs, ⟨hadd, hnz, hP⟩, ?_⟩, hc⟩
  intro g hcomp
  obtain ⟨w,hw⟩ := ref_exists
  apply le_trans _ (hw.1.2.2.2 g hcomp)
  have hwenv := hbase 4 four w hw
  have hwm : AEStronglyMeasurable w volume := hw.1.2.1.1.1.aestronglyMeasurable
  have hwC := local_limit (u:=fun _ => w) (v:=w) hq hq4 (fun _ => hwm)
    (fun _ => hwenv) (ae_of_all _ fun _ => tendsto_const_nhds)
  have hE : Tendsto (fun j => energy (par (q j)) (u j)) atTop (𝓝 (energy a v)) :=
    hC.sub (hD.div_const _)
  apply le_of_tendsto_of_tendsto hE (restored_limit hw.1 hwC)
  apply Eventually.of_forall
  intro j
  have hwq : AdmissibleFunction (par (q j)) w :=
    ⟨hw.1.2.1.1.1, mem_band hwenv hwm (s:=q j)
      (by linarith [(hq j).1]) (by linarith [(hq j).2])⟩
  have hnw := hw.1.2.1.2.2.1
  exact ground_le_restored_energy (hg j).1 w hwq hnw
    (AdmissibleFunction.localEnergy_pos hwq (hg j).1.1 hnw)
    (IsPohozaevCompetitor.interaction_pos (params:=a) hw.1.2.2.1 hw.1.1)

def Close (ε : ℝ) (u v : F) : Prop :=
  ∀ x : X, (1+‖x‖^2) * |V u x - V v x| < ε

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ q : ℝ, |q-4| < δ → ∀ u : F, Rad q u → ∃ v : F, Rad 4 v ∧ Close ε u v := by
  by_contra h
  push Not at h
  let t := fun n : ℕ => (1/((n : ℝ)+1))/2
  have hpos (n) : 0 < t n := by unfold t; positivity
  have hsmall (n) : t n ≤ 1/2 := by
    unfold t
    have hh : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_self zero_le_one (by simp))
    linarith
  choose q hq u hg hbad using (fun n => h (t n) (hpos n) (hsmall n))
  have hband (n) : Band (q n) := by
    obtain ⟨hl,hr⟩ := abs_lt.mp ((hq n).trans_le (hsmall n))
    exact ⟨by linarith,by linarith⟩
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 2
  have hq4 : Tendsto q atTop (𝓝 4) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [ht.eventually (gt_mem_nhds hr)] with j hj
    rw [Real.dist_eq]
    exact (hq j).trans hj
  obtain ⟨B,hB,hbase⟩ := envelope
  have he (j) := hbase _ (hband j) _ (hg j)
  obtain ⟨σ,hσ,v,hv,hu⟩ := select_centered hg he
  have hg' (j) := hg (σ j)
  have he' (j) := he (σ j)
  obtain ⟨hm,hf⟩ := field_limit hB hg' he' hu
  have hv' := ground_limit hbase (fun j => hband (σ j)) (hq4.comp hσ.tendsto_atTop)
    hg' hv hu hf
  have hw := weighted_limit hB hg' he' hv' (hbase 4 four v hv') hf hm
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformly_iff.mp hw ε hε).exists
  apply hbad (σ j) v hv'
  intro x
  have hx := hj x
  rw [dist_comm, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 1+‖x‖^2)] at hx
  exact hx

private theorem explicit_kernel (x : X) :
    (if x = 0 then 0 else (2 * Real.pi^2 * ‖x‖^2)⁻¹) = rieszKernel 3 1 x := by
  have hc : rieszConstant 3 1 = (2*Real.pi^2)⁻¹ := by
    unfold rieszConstant
    rw [show ((↑(3:ℕ):ℝ)-1)/2 = 1 by norm_num, Real.Gamma_one, Real.rpow_one,
      Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
      mul_right_comm (Real.pi^((↑(3:ℕ):ℝ)/2)), ← Real.rpow_add Real.pi_pos,
      show (↑(3:ℕ):ℝ)/2 + 1/2 = 2 by norm_num, Real.rpow_two, mul_comm (Real.pi^2), one_div]
  unfold rieszKernel rieszKernelWithOrigin
  rw [hc, show (1:ℝ)-(↑(3:ℕ):ℝ) = -(2:ℝ) by norm_num,
    Real.rpow_neg (norm_nonneg x), Real.rpow_two, mul_inv]


def Legal (q : ℝ) (w : F) : Prop :=
  MemLp w 2 volume ∧ MemLp w (ENNReal.ofReal q) volume ∧
  ¬ (w =ᵐ[volume] (fun _ => 0)) ∧
  (↑(3:ℕ):ℝ) * localEnergy (par q) w -
    ((↑(3:ℕ):ℝ)+1) * interaction (par q) w / (2*(3/2)) = 0

def Raw (q : ℝ) (u : F) : Prop :=
  Legal q u ∧ NonnegativeAE u ∧ SatisfiesEquation (par q) u ∧
    ∀ w, Legal q w → energy (par q) u ≤ energy (par q) w

theorem leg (q : ℝ) (w : F) : Legal q w ↔ IsPohozaevCompetitor (par q) w := by
  unfold Legal IsPohozaevCompetitor
  rw [pohozaev_eq_localEnergy]
  constructor
  · rintro ⟨h,j,k,l⟩
    exact ⟨⟨h,j⟩,k,l⟩
  · rintro ⟨⟨h,j⟩,k,l⟩
    exact ⟨h,j,k,l⟩

theorem raw_eq {q : ℝ} (hq : Band q) (u : F) : Raw q u ↔ State q u := by
  simp only [Raw, leg]
  constructor
  · rintro ⟨hc,hn,he,hm⟩
    exact ⟨band_adm hq,⟨hc.1,hn,hc.2.1,he⟩,hc,hm⟩
  · intro h
    exact ⟨h.2.2.1,h.2.1.2.1,h.2.1.2.2.2,h.2.2.2⟩

end Orbit120
open Orbit120

set_option maxHeartbeats 2600000 in
theorem Conjectures.Tfc.Q4OrbitEntrance : (by
    classical
    exact
    let N : ℕ := 3;
    let α : ℝ := 1;
    let p : ℝ := 3/2;
    let X := EuclideanSpace ℝ (Fin N);
    let G := fun (q : ℝ) =>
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
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground;
    let tr := fun (u v : X → ℝ) => ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    let center := fun (u : X → ℝ) (a : X) => ∃ w : NNReal → ℝ, Antitone w ∧
      ∀ᵐ x ∂MeasureTheory.volume, u (x+a) = w ‖x‖₊;
    let V := fun (u : X → ℝ) (x : X) =>
      ∫ y : X, (if x = y then (0:ℝ) else (2 * Real.pi^2 * ‖x-y‖^2)⁻¹) * |u y|^p;
    let near := fun (ε : ℝ) (u v : X → ℝ) =>
      ∃ a b : X, center u a ∧ center v b ∧
        ∀ x : X, (1+‖x‖^2) * |V u (x+a) - V v (x+b)| < ε;
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ q : ℝ, |q-4| < δ →
        (∃ u, G q u) ∧ ∀ u, G q u → ∃ w, G 4 w ∧
          ∀ v, G 4 v → tr w v → near ε u v) := by

  intro N α p X' G tr center V' near ε hε
  have hground (q : ℝ) (hq : Band q) (u : F) : G q u ↔ State q u := raw_eq hq u
  have hV (u : F) (x : X) : V' u x = V u x := by
    apply integral_congr_ae
    refine ae_of_all _ (fun y => ?_)
    change (if x=y then 0 else (2*Real.pi^2*‖x-y‖^2)⁻¹) * |u y|^(3/2:ℝ) =
      rieszKernel 3 1 (x-y) * |u y|^(3/2:ℝ)
    simp only [← explicit_kernel, sub_eq_zero]
  obtain ⟨δ,hd,hle,hw⟩ := Orbit120.uniform hε
  refine ⟨δ,hd,by linarith,?_⟩
  intro q hq
  have hb : Band q := by
    obtain ⟨hl,hr⟩ := abs_lt.mp (hq.trans_le hle)
    exact ⟨by linarith,by linarith⟩
  obtain ⟨U,hU⟩ := existence hb
  refine ⟨⟨U,(hground q hb U).mpr hU⟩,?_⟩
  intro u hu
  obtain ⟨b,hb'⟩ := recenter ((hground q hb u).mp hu)
  obtain ⟨w,hw',hclose⟩ := hw q hq _ hb'
  refine ⟨w,(hground 4 four w).mpr hw'.1,?_⟩
  intro v _ hv
  obtain ⟨c,hc⟩ := hv
  refine ⟨b,-c,?_,?_,?_⟩
  · obtain ⟨f,hf,hfe⟩ := hb'.2
    refine ⟨f,hf,?_⟩
    filter_upwards [hfe] with x hx
    change u (x - -b) = f ‖x‖₊ at hx
    simpa only [sub_neg_eq_add] using hx
  · obtain ⟨f,hf,hfe⟩ := hw'.2
    refine ⟨f,hf,?_⟩
    filter_upwards [hc,hfe] with x hx hy
    change w x = v (x-c) at hx
    simpa only [sub_eq_add_neg] using (hx.symm.trans hy)
  · intro x
    have h := hclose x
    have he : V w x = V (TF022Prior.TfcTf000.translate c v) x := potential_congr_ae (params:=a) hc x
    rw [he] at h
    rw [hV,hV]
    unfold V at h ⊢
    rw [potential_translate, potential_translate, sub_neg_eq_add, sub_eq_add_neg x c] at h
    exact h
