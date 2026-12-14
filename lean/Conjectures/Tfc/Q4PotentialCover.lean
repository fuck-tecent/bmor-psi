import Mathlib
import Conjectures.Tfc.Tf022Part02

/-!
# The weighted family of quartic ground potentials

Splitting the Riesz potential first controls the peak. A second use of
the equation improves the density tail to order 15/4. Radial selection
and clipping give uniform convergence, and the common moments ensure
that the limit is still a minimizer. The leading term at infinity
controls the full quadratic weight in the final compactness argument.
-/

noncomputable section
open TF022Prior TfcTf000 RadialBoundary MeasureTheory Filter Set
open scoped Topology

namespace Q4C
abbrev X := Space 3
abbrev F := Profile 3
abbrev a : Parameters := ⟨3,1,3/2,4⟩
abbrev V (u : F) : F := potential a u
abbrev ρ (u : F) : F := absPow (3/2) u
def Center (u : F) : Prop := ∃ w : NNReal → ℝ, Antitone w ∧
  u =ᵐ[volume] fun x => w ‖x‖₊
def Ground (u : F) : Prop := IsGroundState a u ∧ Center u
def Env (B : ℝ) (u : F) : Prop :=
  ∀ᵐ x ∂(volume : Measure X), |u x| ≤ B ∧ ρ u x ≤ B * (1 + ‖x‖)^(-(15/4 : ℝ))
def Rep (u : F) (W : NNReal → ℝ) : Prop := ∀ x : X, V u x = W ‖x‖₊

end Q4C
end

noncomputable section
open TF022Prior TfcTf000 RadialBoundary MeasureTheory Filter Set
open HardCap CriticalScale SolutionRegularity
open scoped Topology
namespace Q4C

/- The kernel split and fixed moment estimate use the TF-024 arguments
   from Goldbach Proofs (Apache-2.0), as imported by TF-022.02. At q = 4
   we use the solution's own peak only on the near part of the kernel. -/

private def nearCost : ℝ := ∫ z : X, ‖rieszNearKernel 3 1 z‖
private def farCost : ℝ :=
  |kernelCost (rieszFarKernel 3 1) 4 + momentBound 3 1 (3/2)/(4/3)|

private theorem nearCost_nn : 0 ≤ nearCost := integral_nonneg (fun _ => norm_nonneg _)
private theorem farCost_nn : 0 ≤ farCost := abs_nonneg _

set_option maxHeartbeats 1000000 in
private theorem moments {u : F} (hg : IsGroundState a u) :
    massL2 u + localLq 4 u ≤ momentBound 3 1 (3/2) :=
  ground_uniform_moments (a:=a) (u:=u) hg (by norm_num [a]) (by norm_num [a])

set_option maxHeartbeats 1000000 in
private theorem field_peak_est {u : F} (hg : IsGroundState a u) (x : X) :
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
  obtain ⟨hf,hf'⟩ := row_from_moments (a:=a) (K:=rieszFarKernel 3 1) hg.isAdmissible
    hg.isSolution.1 (show 1<(4/3:ℝ) by norm_num) (show 1<(4:ℝ) by norm_num)
    (by norm_num) (by norm_num [a]) (by norm_num [a])
    (rieszFarKernel_memLp (by decide) zero_lt_one (by norm_num) (by norm_num) (by norm_num))
    (moments hg) x
  unfold V
  rw [potential_eq_split (params:=a) (u:=u) hi hf]
  exact add_le_add hnearB (((le_abs_self _).trans hf').trans (le_abs_self _))

set_option maxHeartbeats 1000000 in
private theorem peak_bound {u : F} (hg : IsGroundState a u) :
    essSup u volume ≤ 1 + nearCost + farCost := by
  let M := essSup u volume
  have hM : 0 < M := (peak_ae_bound hg).2
  have hn := nearCost_nn
  have hf := farCost_nn
  change M ≤ _
  rcases le_total M 1 with hm | hm
  · linarith
  let D := nearCost * M^(3/2:ℝ) + farCost
  have hD : 0 ≤ D := by unfold D; positivity
  have hu : ∀ᵐ x ∂volume, u x ≤ D^((5/2:ℝ)⁻¹) := by
    filter_upwards [hg.isSolution.2.2.2,hg.isSolution.2.1] with x he hx
    rcases hx.eq_or_lt with hz|hz
    · rw [← hz]; positivity
    have hle : u x ^ (5/2:ℝ) ≤ D := by
      have hh := pow_sub_le_field hz he
      rw [show a.q-a.p = (5/2:ℝ) by norm_num [a]] at hh
      exact hh.trans (field_peak_est hg x)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hz.le _) hle
      (show 0 ≤ (5/2:ℝ)⁻¹ by norm_num)
    rwa [Real.rpow_rpow_inv hz.le (by norm_num : (5/2:ℝ) ≠ 0)] at h
  have hle : M ≤ D^((5/2:ℝ)⁻¹) :=
    essSup_le_of_ae_le _ hu (isCoboundedUnder_le_of_eventually_le _ hg.isSolution.2.1)
  have h := Real.rpow_le_rpow hM.le hle (show (0:ℝ) ≤ 5/2 by norm_num)
  rw [Real.rpow_inv_rpow hD (by norm_num : (5/2:ℝ) ≠ 0),
    show (5/2:ℝ) = 1+3/2 by norm_num, Real.rpow_add hM, Real.rpow_one] at h
  have h1 := Real.one_le_rpow hm (show (0:ℝ) ≤ 3/2 by norm_num)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hM (3/2:ℝ))
  unfold D at h
  linarith [mul_le_mul_of_nonneg_left h1 hf]

private def baseBound : ℝ := 1 + nearCost + farCost
private def initBound : ℝ := (momentBound 3 1 (3/2) / AlphaZero.unitVolume 3) ^ ((2:ℝ)⁻¹)

set_option maxHeartbeats 1000000 in
private theorem first_tail {u : F} (hg : Ground u) :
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
      (abs_nonneg (u x)) (4:ℝ)))).trans (moments hg.1)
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

private theorem second_tail {u : F} (hu : Ground u) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ x : X, x ≠ 0 → V u x ≤ D * ‖x‖^(-(5/4:ℝ))) :
    ∀ᵐ x ∂volume, ρ u x ≤ D^(3:ℝ) * ‖x‖^(-(15/4:ℝ)) := by
  filter_upwards [volume.ae_ne (0:X), hu.1.isSolution.2.1, hu.1.isSolution.2.2.2]
    with x hx hn he
  change |u x|^(3/2:ℝ) ≤ _
  rw [abs_of_nonneg hn]
  rcases hn.eq_or_lt with hz|hz
  · rw [← hz,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
    positivity
  have hl : (u x)^(2-a.p) ≤ V u x := by
    unfold V
    rw [RadialBoundary.boundaryNonlinearity_of_equation hz he]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hz.le _)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hz.le _) (hl.trans (hv x hx))
    (show (0:ℝ) ≤ 3 by norm_num)
  rwa [← Real.rpow_mul hz.le, show (2-a.p)*3 = 3/2 by norm_num [a],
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
theorem envelope : ∃ B : ℝ, 0 < B ∧ ∀ u : F, Ground u → Env B u := by
  obtain ⟨K,hK,hrow⟩ := TF022B.weighted_riesz (N:=3) (by decide)
    zero_lt_one (show (0:ℝ)<5/4 by norm_num) (by norm_num)
  let C := |initBound^(3/2:ℝ)|
  let D := K*C
  have hD : 0 ≤ D := mul_nonneg (zero_le_one.trans hK) (abs_nonneg _)
  let B := max baseBound (max (baseBound^(3/2:ℝ)) (D^(3:ℝ)) * 2^(15/4:ℝ))
  have hbase : 0 < baseBound := by
    unfold baseBound
    linarith [nearCost_nn,farCost_nn]
  refine ⟨B,hbase.trans_le (le_max_left _ _),?_⟩
  intro u hg
  have hV : ∀ x : X, x ≠ 0 → V u x ≤ D * ‖x‖^(-(5/4:ℝ)) :=
    hrow (ρ u) C (abs_nonneg _) ((first_tail hg).mono fun _ hx => hx.trans (le_abs_self _))
  filter_upwards [volume.ae_ne (0:X), (peak_ae_bound hg.1).1, hg.1.isSolution.2.1,
    second_tail hg hD hV] with x hx hp hn ht
  have hl : |u x| ≤ baseBound := (abs_of_nonneg hn).le.trans (hp.trans (peak_bound hg.1))
  refine ⟨hl.trans (le_max_left _ _),?_⟩
  have hd := joint_decay (by norm_num : (0:ℝ) < 15/4) (norm_pos_iff.mpr hx)
    (Real.rpow_nonneg (abs_nonneg (u x)) (3/2:ℝ))
    (Real.rpow_le_rpow (abs_nonneg _) hl (by norm_num)) ht
  exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Q4C
end

/- Positive-radius selection adapted from Conjectures.Tfc.Tf039.CriticalProfileHelly
   (epiclolia, ef69c7130, Apache-2.0), based on the TFC reference archive
   b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0. -/
noncomputable section
open Filter Set
open scoped Topology

namespace Q4C

abbrev PositiveRat := {q : ℚ // 0 < q}

private def rightValues (g : PositiveRat → ℝ) (r : ℝ) : Set ℝ :=
  {v | ∃ q : PositiveRat, r < (q.1 : ℝ) ∧ g q = v}

private theorem rightValues_nonempty (g : PositiveRat → ℝ) {r : ℝ} (hr : 0 < r) :
    (rightValues g r).Nonempty := by
  obtain ⟨q, hrq, hqr⟩ := exists_rat_btwn (lt_add_one r)
  have hq : 0 < q := by exact_mod_cast hr.trans hrq
  exact ⟨g ⟨q, hq⟩, ⟨⟨q, hq⟩, hrq, rfl⟩⟩

private theorem rightValues_bddAbove {g : PositiveRat → ℝ} (hg : Antitone g)
    {r : ℝ} (hr : 0 < r) : BddAbove (rightValues g r) := by
  obtain ⟨q, hhalfq, hqr⟩ := exists_rat_btwn (half_lt_self hr)
  have hq : 0 < q := by exact_mod_cast (half_pos hr).trans hhalfq
  refine ⟨g ⟨q, hq⟩, ?_⟩
  rintro v ⟨s, hrs, rfl⟩
  apply hg
  change q ≤ s.1
  exact_mod_cast (hqr.trans hrs).le


theorem rational_helly_subsequence {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Ioi 0))
    (hnonneg : ∀ n r, 0 < r → 0 ≤ f n r)
    (hbound : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ n, f n r ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ g : PositiveRat → ℝ,
      Antitone g ∧ (∀ q, 0 ≤ g q) ∧
      ∀ q : PositiveRat, Tendsto (fun n => f (sigma n) (q.1 : ℝ)) atTop (𝓝 (g q)) := by
  classical
  choose C hC using (fun q : PositiveRat => hbound (q.1 : ℝ) (by exact_mod_cast q.2))
  let seq : ℕ → PositiveRat → ℝ := fun n q => f n (q.1 : ℝ)
  let K : Set (PositiveRat → ℝ) := {v | ∀ q, v q ∈ Icc 0 (C q)}
  have hcompact : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hmember (n : ℕ) : seq n ∈ K := fun q =>
    ⟨hnonneg n (q.1 : ℝ) (by exact_mod_cast q.2), hC q n⟩
  obtain ⟨g, hg, sigma, hsigma, hlim⟩ := hcompact.tendsto_subseq (x := seq) hmember
  have hq (q : PositiveRat) :
      Tendsto (fun n => f (sigma n) (q.1 : ℝ)) atTop (𝓝 (g q)) := by
    simpa only [Function.comp_def, seq] using ((continuous_apply q).tendsto g).comp hlim
  have hganti : Antitone g := by
    intro a b hab
    apply le_of_tendsto_of_tendsto' (hq b) (hq a)
    intro n
    exact hanti (sigma n) (by
      change (0 : ℝ) < (a.1 : ℝ)
      exact_mod_cast a.2) (by
      change (0 : ℝ) < (b.1 : ℝ)
      exact_mod_cast b.2)
      (by
        have hrat : a.1 ≤ b.1 := hab
        exact_mod_cast hrat)
  exact ⟨sigma, hsigma, g, hganti, fun q => (hg q).1, hq⟩


theorem positive_radius_helly_subsequence {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Ioi 0))
    (hnonneg : ∀ n r, 0 < r → 0 ≤ f n r)
    (hbound : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ n, f n r ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ F : ℝ → ℝ,
      AntitoneOn F (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ F r) ∧
      Set.Countable {r : ℝ | 0 < r ∧ ¬ ContinuousWithinAt F (Ioi 0) r} ∧
      ∀ r : ℝ, 0 < r → ContinuousWithinAt F (Ioi 0) r →
        Tendsto (fun n => f (sigma n) r) atTop (𝓝 (F r)) := by
  obtain ⟨sigma, hsigma, g, hganti, hgnonneg, hq⟩ :=
    rational_helly_subsequence hanti hnonneg hbound
  let F : ℝ → ℝ := fun r => sSup (rightValues g r)
  have hFanti : AntitoneOn F (Ioi 0) := by
    intro a ha b hb hab
    apply csSup_le_csSup (rightValues_bddAbove hganti ha) (rightValues_nonempty g hb)
    rintro v ⟨q, hbq, heq⟩
    exact ⟨q, hab.trans_lt hbq, heq⟩
  have hFnonneg (r : ℝ) (hr : 0 < r) : 0 ≤ F r := by
    obtain ⟨v, q, hrq, rfl⟩ := rightValues_nonempty g hr
    exact (hgnonneg q).trans (le_csSup (rightValues_bddAbove hganti hr) ⟨q, hrq, rfl⟩)
  refine ⟨sigma, hsigma, F, hFanti, hFnonneg, ?_, ?_⟩
  · simpa only [mem_Ioi] using hFanti.countable_not_continuousWithinAt
  · intro r hr hcontinuity
    have hcont : ContinuousAt F r := hcontinuity.continuousAt (isOpen_Ioi.mem_nhds hr)
    apply tendsto_order.mpr
    constructor
    · intro a har
      obtain ⟨v, ⟨q, hrq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup (rightValues_nonempty g hr) har
      have hqpos : 0 < (q.1 : ℝ) := by exact_mod_cast q.2
      filter_upwards [(hq q).eventually (lt_mem_nhds haq)] with n hn
      exact hn.trans_le (hanti (sigma n) hr hqpos hrq.le)
    · intro b hrb
      have hnear : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s ∧ s < r ∧ F s < b := by
        have hp : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s :=
          (lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
        have hf : ∀ᶠ s : ℝ in 𝓝[<] r, F s < b :=
          (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hrb)
        filter_upwards [hp, self_mem_nhdsWithin, hf] with s hs hsr hfs
        exact ⟨hs, hsr, hfs⟩
      obtain ⟨s, hs, hsr, hfs⟩ := hnear.exists
      obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hsr
      have hqpos : 0 < q := by exact_mod_cast hs.trans hsq
      let qp : PositiveRat := ⟨q, hqpos⟩
      have hgb : g qp < b :=
        (le_csSup (rightValues_bddAbove hganti hs) (show g qp ∈ rightValues g s from
          ⟨qp, hsq, rfl⟩)).trans_lt hfs
      filter_upwards [(hq qp).eventually (gt_mem_nhds hgb)] with n hn
      exact (hanti (sigma n) (by
        change (0 : ℝ) < (q : ℝ)
        exact_mod_cast hqpos) hr hqr.le).trans_lt hn

end Q4C
end

noncomputable section
open TF022Prior TfcTf000 MeasureTheory Filter Set
open scoped Topology

namespace Q4C
theorem select_centered {B : ℝ} {u : ℕ → F} (hg : ∀ j, Ground (u j))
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
end Q4C
end

noncomputable section
open TF022Prior TfcTf000 PotentialRegularity SmallSetInteraction MeasureTheory Filter Set
open scoped Topology
namespace Q4C

/- Clipping estimates adapted from Conjectures.Tfc.Tf024.FieldDifference
   and UniformDensityField (team109, ba3104d23, Apache-2.0). -/
theorem clipped_diff_bound {N : ℕ} {α δ : ℝ} (ha : 0<α) (han : α<N) (hd : 0<δ)
    {f g : Profile N} (hf : Integrable f (lebesgue N)) (hg : Integrable g (lebesgue N)) (x : Space N) :
    ‖clippedPotential N α δ f x-clippedPotential N α δ g x‖ ≤
      (rieszConstant N α*δ^(α-(N:ℝ)))*(∫ y, |f y-g y| ∂lebesgue N) := by
  let K := rieszConstant N α*δ^(α-(N:ℝ))
  unfold clippedPotential
  rw [←integral_sub (clippedPotential_row_integrable ha han hd hf x)
    (clippedPotential_row_integrable ha han hd hg x), ←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun _ => norm_nonneg _
  · exact (hf.sub hg).norm.const_mul K
  · apply ae_of_all
    intro y
    dsimp only
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right (clippedKernel_norm_le ha han hd _) (norm_nonneg _)
theorem field_diff_bound {N : ℕ} (hn : 1≤N) {α δ M : ℝ} (ha : 0<α) (han : α<N)
    (hd : 0<δ) (hM : 0≤M) {f g : Profile N} (hf : Integrable f (lebesgue N)) (hg : Integrable g (lebesgue N))
    (hb : ∀ᵐ y ∂lebesgue N, ‖f y‖≤M ∧ ‖g y‖≤M) (x : Space N) :
    ‖densityPotential N α f x-densityPotential N α g x‖ ≤
      2*(M*δ^α*kernelMassOne N α)+(rieszConstant N α*δ^(α-(N:ℝ)))*(∫ y, |f y-g y| ∂lebesgue N) := by
  have he {r : Profile N} (hr : Integrable r (lebesgue N)) (hb' : ∀ᵐ y ∂lebesgue N, ‖r y‖≤M) :=
    (densityPotential_clipped_error hn ha han hr (x0:=x) (R:=2*δ) (by positivity) hM
      (hb'.mono fun _ hy _ => hy) hd (by linarith) (x:=x) (by rw [dist_self]; linarith)).2
  have h1 := he hf (hb.mono fun _ h => h.1)
  have h2 := he hg (hb.mono fun _ h => h.2)
  have h3 := clipped_diff_bound ha han hd hf hg x
  rw [←dist_eq_norm] at h1 h2 h3 ⊢
  linarith [dist_triangle (densityPotential N α f x) (clippedPotential N α δ f x) (densityPotential N α g x),
    dist_triangle_right (clippedPotential N α δ f x) (densityPotential N α g x) (clippedPotential N α δ g x)]

theorem density_field_uniform {N : ℕ} (hn : 1≤N) {α M : ℝ} (ha : 0<α) (han : α<N)
    (hM : 0≤M) {f : ℕ → Profile N} {g : Profile N} (hg : Integrable g (lebesgue N))
    (hf : ∀ᶠ j in atTop, Integrable (f j) (lebesgue N))
    (hb : ∀ᶠ j in atTop, ∀ᵐ y ∂lebesgue N, ‖f j y‖≤M ∧ ‖g y‖≤M)
    (hl : Tendsto (fun j => ∫ y, |f j y-g y| ∂lebesgue N) atTop (𝓝 0)) :
    TendstoUniformly (fun j => densityPotential N α (f j)) (densityPotential N α g) atTop := by
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  let A := kernelMassOne N α
  have hcont : ContinuousAt (fun d : ℝ => 2*(M*d^α*A)) 0 :=
    ((((Real.continuous_rpow_const ha.le).const_mul M).mul_const A).const_mul 2).continuousAt
  obtain ⟨r,hr,hrε⟩ := Metric.continuousAt_iff.1 hcont (ε/2) (half_pos hε)
  let d := r/2
  have hd : 0<d := half_pos hr
  have hsmall := hrε (x:=d) (by rw [dist_zero_right,Real.norm_of_nonneg hd.le]; dsimp [d]; linarith)
  have hnear : 2*(M*d^α*A)<ε/2 := by
    simp only [Real.zero_rpow ha.ne',mul_zero,zero_mul,dist_zero_right,Real.norm_eq_abs] at hsmall
    exact (le_abs_self _).trans_lt hsmall
  let C := rieszConstant N α*d^(α-(N:ℝ))
  have hl' : Tendsto (fun j => C*(∫ y, |f j y-g y| ∂lebesgue N)) atTop (𝓝 0) := by simpa using hl.const_mul C
  filter_upwards [hf,hb,hl'.eventually_lt_const (half_pos hε)] with j hj hb' hjε x
  have hbound := field_diff_bound hn ha han hd hM hj hg hb' x
  rw [dist_comm,dist_eq_norm]
  exact hbound.trans_lt (by change 2*(M*d^α*A)+C*(∫ y, |f j y-g y| ∂lebesgue N)<ε; linarith)

def major (B : ℝ) (x : X) : ℝ := B * (1+‖x‖)^(-(15/4 : ℝ))

theorem int_major (B : ℝ) : Integrable (major B) := by
  have hdim : (Module.finrank ℝ X : ℝ) < 15/4 := by
    norm_num [X, Space, finrank_euclideanSpace_fin]
  exact (integrable_one_add_norm hdim).const_mul B

theorem density_bound {B : ℝ} {u : F} (he : Env B u) :
    ∀ᵐ x ∂(volume : Measure X), ‖ρ u x‖ ≤ major B x ∧ ‖ρ u x‖ ≤ B^(3/2 : ℝ) := by
  filter_upwards [he] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ ρ u x from Real.rpow_nonneg (abs_nonneg _) _)]
  exact ⟨hx.2,Real.rpow_le_rpow (abs_nonneg _) hx.1 (by norm_num)⟩

theorem measurable_density {u : F} (hg : Ground u) :
    AEStronglyMeasurable (ρ u) volume :=
  ((show AEMeasurable u volume from hg.1.isSolution.1.1.aestronglyMeasurable.aemeasurable).abs.pow_const
    (3/2 : ℝ)).aestronglyMeasurable

theorem continuous_field {B : ℝ} (hB : 0 < B) {u : F} (hg : Ground u) (he : Env B u) :
    Continuous (V u) := by
  have hb := density_bound he
  have hi := (int_major B).mono' (measurable_density hg) (hb.mono fun _ h => h.1)
  exact continuous_iff_continuousAt.mpr fun _ =>
    densityPotential_continuousAt (N:=3) (alpha:=1) (rho:=ρ u) (by decide)
      zero_lt_one (by norm_num) hi
      ⟨1,zero_lt_one,B^(3/2 : ℝ),by positivity,hb.mono fun _ h _ => h.2⟩

/-- A.e. convergence controls the total source mass and, by clipping at the
singularity, also the unweighted field in the uniform norm. -/
theorem field_limit {B : ℝ} (hB : 0 < B) {u : ℕ → F} {v : F}
    (hg : ∀ j, Ground (u j)) (he : ∀ j, Env B (u j))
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

end Q4C
end

noncomputable section
open TF022Prior TfcTf000 RadialBoundary MeasureTheory Filter Set
open scoped Topology

namespace Q4C

private theorem limit_moment {B r : ℝ} (hB : 0 < B) (hr : 3/2 ≤ r)
    {u : ℕ → F} {v : F} (he : ∀ j, Env B (u j))
    (ht : ∀ᵐ x ∂(volume : Measure X), Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hm : AEStronglyMeasurable v volume)
    (hi : ∀ j, Integrable (absPow r (u j)) volume)
    (heq : ∀ j, localLq r (u j) = localLq r (u 0)) :
    MemLp v (ENNReal.ofReal r) volume ∧ localLq r v = localLq r (u 0) := by
  have hr0 : 0 < r := by linarith
  let g := fun x : X => B * (1 + ‖x‖)^(-(15/4 : ℝ)) * B^(r - 3/2)
  have hg : Integrable g volume := by
    have hg0 : Integrable (fun x : X => (1 + ‖x‖)^(-(15/4 : ℝ))) volume := by
      apply integrable_one_add_norm
      norm_num [X, Space]
    exact (hg0.const_mul B).mul_const _
  have hb : ∀ j, ∀ᵐ x ∂(volume : Measure X), ‖absPow r (u j) x‖ ≤ g x := by
    intro j
    filter_upwards [he j] with x hx
    rw [absPow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hmp : |u j x|^r = |u j x|^(3/2 : ℝ) * |u j x|^(r - 3/2) := by
      rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (sub_nonneg.mpr hr), add_sub_cancel]
    rw [hmp]
    exact mul_le_mul hx.2 (Real.rpow_le_rpow (abs_nonneg _) hx.1 (sub_nonneg.mpr hr))
      (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  have hlim : ∀ᵐ x ∂(volume : Measure X),
      Tendsto (fun j => absPow r (u j) x) atTop (𝓝 (absPow r v x)) := by
    filter_upwards [ht] with x hx
    exact hx.abs.rpow_const (.inr hr0.le)
  have hiv : Integrable (absPow r v) volume := by
    apply hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (hi j).aestronglyMeasurable) hlim)
    filter_upwards [hlim, ae_all_iff.mpr hb] with x hx hx'
    exact le_of_tendsto hx.norm (Eventually.of_forall hx')
  constructor
  · apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_ne_zero_iff.mpr hr0)
      ENNReal.ofReal_ne_top).mp
    simp only [ENNReal.toReal_ofReal hr0.le, Real.norm_eq_abs]
    exact hiv
  · have hl : Tendsto (fun j => localLq r (u j)) atTop (𝓝 (localLq r v)) :=
      tendsto_integral_of_dominated_convergence g
        (fun j => (hi j).aestronglyMeasurable) hg hb hlim
    rw [funext heq] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds

theorem ground_limit {B : ℝ} (hB : 0 < B) {u : ℕ → F} {v : F}
    (hg : ∀ j, Ground (u j)) (he : ∀ j, Env B (u j)) (hc : Center v)
    (ht : ∀ᵐ x ∂(volume : Measure X), Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hv : TendstoUniformly (fun j => V (u j)) (V v) atTop) : Ground v := by
  have h0 := (hg 0).1
  have ha := h0.isAdmissible
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (hg j).1.isSolution.1.1.aestronglyMeasurable) ht
  have l2 := limit_moment hB (r := 2) (by norm_num) he ht hm
    (fun j => by
      change Integrable (fun x => |u j x| ^ (2 : ℝ)) volume
      simpa [lebesgue] using (hg j).1.isSolution.1.massL2_integrable)
    (fun j => by
      simpa [localLq, absPow, massL2] using (hg j).1.common_massL2 h0)
  have l4 := limit_moment hB (r := a.q) (by norm_num [a]) he ht hm
    (fun j => (hg j).1.isSolution.1.localLq_integrable ha.q_pos)
    (fun j => (hg j).1.common_localLq h0)
  have hm2 : massL2 v = massL2 (u 0) := by
    simpa [localLq, absPow, massL2] using l2.2
  have hadd : AdmissibleFunction a v := ⟨by simpa [lebesgue] using l2.1, l4.1⟩
  have hnz : NonzeroAE v := by
    intro heq
    exact (h0.isSolution.1.massL2_pos h0.isSolution.2.2.1).ne'
      (hm2.symm.trans (hadd.massL2_eq_zero_iff.mpr heq))
  have hn : NonnegativeAE v := by
    filter_upwards [ht, ae_all_iff.mpr (fun j => (hg j).1.isSolution.2.1)] with x hx hn
    exact ge_of_tendsto hx (Eventually.of_forall hn)
  have heq : SatisfiesEquation a v := by
    filter_upwards [ht, ae_all_iff.mpr (fun j => (hg j).1.isSolution.2.2.2)] with x hx hx'
    have hL := hx.add (hx.rpow_const (p := a.q - 1) (.inr (by norm_num [a])))
    have hR := (hv.tendsto_at x).mul (hx.rpow_const (p := a.p - 1) (.inr (by norm_num [a])))
    exact tendsto_nhds_unique (hL.congr' (Eventually.of_forall hx')) hR
  have hs : IsSolution a v := ⟨hadd, hn, hnz, heq⟩
  have hd : interaction a v = interaction a (u 0) := by
    rw [hs.nehari ha, h0.isSolution.nehari ha, hm2, l4.2]
  have hp : pohozaev a v = 0 := by
    unfold pohozaev
    rw [hm2, l4.2, hd]
    exact h0.isPohozaevCompetitor.2.2
  refine ⟨⟨ha, hs, ⟨hadd, hnz, hp⟩, ?_⟩, hc⟩
  intro w hw
  unfold energy localEnergy
  rw [hm2, l4.2, hd]
  exact h0.minimizes w hw

end Q4C
end

noncomputable section
open TF022Prior TfcTf000 RadialBoundary MeasureTheory Filter Set Bornology
open scoped Topology

namespace Q4C

/-- The same radius works for all states with this a.e. majorant. -/
private theorem far_approx {B : ℝ} (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ u : F, Ground u → Env B u → ∀ x : X, T ≤ ‖x‖ →
      |‖x‖^2 * V u x - rieszConstant 3 1 * (∫ y, ρ u y)| < ε := by
  obtain ⟨T,hT,hfar⟩ := TF022B.far_uniform (N:=3) (m:=2) (β:=15/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB.le (rieszConstant 3 1) ε hε
  refine ⟨T,hT,?_⟩
  intro u hg he x hx
  let b := fun y : X => B * (1 + ‖y‖)^(-(15/4 : ℝ))
  let f := fun y => min (ρ u y) (b y)
  have heq : ρ u =ᵐ[volume] f := he.mono fun _ hy => (min_eq_left hy.2).symm
  have hu : AEMeasurable u volume := hg.1.isSolution.1.1.aestronglyMeasurable.aemeasurable
  have hf : AEStronglyMeasurable f volume :=
    ((hu.abs.pow_const (3/2 : ℝ)).aestronglyMeasurable).congr heq
  have hpos (y : X) : 0 ≤ f y := le_min (Real.rpow_nonneg (abs_nonneg _) _) (by unfold b; positivity)
  have hV : V u x = ∫ y, (if x-y=0 then 0 else rieszConstant 3 1 * ‖x-y‖^(-(2:ℝ)))*f y := by
    apply integral_congr_ae
    filter_upwards [heq] with y hy
    change rieszKernel 3 1 (x-y) * ρ u y = _
    rw [hy]
    simp only [rieszKernel,rieszKernelWithOrigin,show (1:ℝ)-(↑(3:ℕ):ℝ) = -2 by norm_num]
  rw [hV, integral_congr_ae heq, ← Real.rpow_two]
  exact hfar f hf hpos (fun y => min_le_right _ _) x hx

theorem far_limit {B : ℝ} (hB : 0 < B) {u : F} (hg : Ground u) (he : Env B u) :
    ∃ L : ℝ, Tendsto (fun x => (1+‖x‖^2)*V u x) (cobounded X) (𝓝 L) := by
  let L := rieszConstant 3 1 * (∫ y, ρ u y)
  have hl : Tendsto (fun x => ‖x‖^2*V u x) (cobounded X) (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨T,-,ht⟩ := far_approx hB hε
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop T] with x hx
    rw [Real.dist_eq]
    exact ht u hg he x hx
  have hi : Tendsto (fun x : X => ‖x‖⁻¹) (cobounded X) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  have h := ((hi.pow 2).const_add 1).mul hl
  rw [zero_pow (by decide : 2 ≠ 0), add_zero, one_mul] at h
  refine ⟨L,h.congr' ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with x hx
  change (1+(‖x‖⁻¹)^2)*(‖x‖^2*V u x) = _
  field_simp
  ring

theorem weighted_limit {B : ℝ} (hB : 0 < B) {u : ℕ → F} {v : F}
    (hg : ∀ j, Ground (u j)) (he : ∀ j, Env B (u j)) (hv : Ground v) (hev : Env B v)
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

end Q4C
end

noncomputable section
open TF022Prior TfcTf000 RadialBoundary MeasureTheory Filter Set
open scoped Topology

namespace Q4C

def G : Set (NNReal → ℝ) := {V | Continuous V ∧
      (∃ L : ℝ, Filter.Tendsto (fun r : NNReal => (1+(r : ℝ)^2)*V r) Filter.atTop (nhds L)) ∧
      (∃ C₀ : ℝ, ∀ r : NNReal, |(1+(r : ℝ)^2)*V r| ≤ C₀) ∧
      (∃ u, Ground u ∧ ∀ᵐ x ∂MeasureTheory.volume, Q4C.V u x = V ‖x‖₊)}

def Goal : Prop :=
    (∀ u, Ground u → ∃ V ∈ G, ∀ᵐ x ∂MeasureTheory.volume, Q4C.V u x = V ‖x‖₊) ∧
    (∀ d : (NNReal → ℝ) → ℝ, (∀ V ∈ G, 0 < d V) →
        ∃ S : Set (NNReal → ℝ), S.Finite ∧ S ⊆ G ∧
          ∀ W ∈ G, ∃ V ∈ S, ∀ r : NNReal, |(1+(r : ℝ)^2)*(W r - V r)| < d V)

/-- The explicit kernel normalization in dimension three. -/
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

end Q4C
end

noncomputable section
open TF022Prior TfcTf000 MeasureTheory Filter Set Bornology
open scoped Topology NNReal
namespace Q4C

/-- Reflection in the bisector preserves both the density and the kernel.
Compare Tf057Part05.Profiles, potential_round (Goldbach Proofs, Apache-2.0). -/
theorem round {u : F} (h : Center u) {x z : X} (hxz : ‖x‖ = ‖z‖) : V u x = V u z := by
  obtain ⟨w,_,hw⟩ := h
  let e : X ≃ₗᵢ[ℝ] X := (ℝ ∙ (x-z))ᗮ.reflection
  have he : e x = z := Submodule.reflection_sub hxz
  change (∫ y, rieszKernel 3 1 (x-y) * |u y|^(3/2:ℝ)) =
    (∫ y, rieszKernel 3 1 (z-y) * |u y|^(3/2:ℝ))
  rw [← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun y => rieszKernel 3 1 (z-y) * |u y|^(3/2:ℝ))]
  apply integral_congr_ae
  filter_upwards [hw,e.measurePreserving.quasiMeasurePreserving.ae hw] with y hy hey
  have hn : ‖e y‖₊ = ‖y‖₊ := NNReal.eq (e.norm_map y)
  change _ = rieszKernel 3 1 (z-e y) * |u (e y)|^(3/2:ℝ)
  rw [hey,hn,hy,←he,←map_sub,PolarizationOrbit.kernel_eq_of_norm_eq (e.norm_map (x-y))]

def ray (r : NNReal) : X := (r : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

theorem norm_ray (r : NNReal) : ‖ray r‖ = (r:ℝ) := by
  simp [ray,norm_smul,Real.norm_of_nonneg r.coe_nonneg]

theorem nn_ray (r : NNReal) : ‖ray r‖₊ = r := NNReal.eq (norm_ray _)

theorem exists_rep {B : ℝ} (hB : 0 < B) {u : F} (hg : Ground u) (he : Env B u) :
    ∃ W ∈ G, Rep u W := by
  let W := fun r => V u (ray r)
  have hw : Continuous W := (continuous_field hB hg he).comp
    (show Continuous ray by unfold ray; fun_prop)
  have hr : Rep u W := fun x => round hg.2 (norm_ray ‖x‖₊).symm
  obtain ⟨L,hl⟩ := far_limit hB hg he
  have ht : Tendsto ray atTop (cobounded X) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [norm_ray,id_eq] using
      (NNReal.tendsto_coe_atTop.mpr (tendsto_id (x:=(atTop : Filter NNReal))))
  let f : NNReal → ℝ := fun r => (1+(r:ℝ)^2)*W r
  have hf : Tendsto f atTop (𝓝 L) := by
    simpa only [Function.comp_def,norm_ray,f,W] using hl.comp ht
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hf.abs.eventually
    (gt_mem_nhds (lt_add_one |L|)))
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(0:NNReal)) (b:=T)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨W,⟨hw,⟨L,hf⟩,⟨max K (|L|+1),?_⟩,⟨u,hg,ae_of_all _ hr⟩⟩,hr⟩
  intro r
  rcases le_total r T with h|h
  · exact le_max_of_le_left (by simpa only [Real.norm_eq_abs] using hK r ⟨bot_le,h⟩)
  · exact le_max_of_le_right (le_of_lt (hT r h))

theorem has_source {B : ℝ} (hB : 0 < B) (he : ∀ u, Ground u → Env B u)
    (W : G) : ∃ u, Ground u ∧ Rep u W := by
  obtain ⟨u,hg,hu⟩ := W.property.2.2.2
  have h := Measure.eq_of_ae_eq hu (continuous_field hB hg (he u hg))
    (W.property.1.comp continuous_nnNorm)
  exact ⟨u,hg,fun x => congrFun h x⟩

end Q4C
end

noncomputable section
open TF022Prior TfcTf000 MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction
namespace Q4C

def weighted (W : G) : NNReal →ᵇ ℝ :=
  let f : C(NNReal,ℝ) := ⟨fun r => (1+(r:ℝ)^2)*W.val r, by
    have := W.property.1
    fun_prop⟩
  let C := W.property.2.2.1.choose
  let h := W.property.2.2.1.choose_spec
  BoundedContinuousFunction.mkOfBound f (C+C) fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (h x) (h y))

theorem compact_weighted {B : ℝ} (hB : 0 < B) (he : ∀ u, Ground u → Env B u) :
    IsCompact (range weighted) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro f hf
  choose W hW using hf
  choose u hg hu using fun j => has_source hB he (W j)
  obtain ⟨σ,hσ,v,hc,ht⟩ := select_centered hg (fun j => he _ (hg j))
  have hg' j := hg (σ j)
  have he' j := he _ (hg' j)
  obtain ⟨hm,hf'⟩ := field_limit hB hg' he' ht
  have hv := ground_limit hB hg' he' hc ht hf'
  obtain ⟨w,hw,hr⟩ := exists_rep hB hv (he _ hv)
  have hconv := weighted_limit hB hg' he' hv (he _ hv) hf' hm
  refine ⟨weighted ⟨w,hw⟩,mem_range_self _,σ,hσ,?_⟩
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hconv ε hε] with j hj
  intro r
  have hh := hj (ray r)
  rw [norm_ray,hr,hu,nn_ray] at hh
  change dist (weighted ⟨w,hw⟩ r) (f (σ j) r) < ε
  rw [←hW]
  exact hh

/-- Cover the compact family by balls at the prescribed, possibly nonuniform radii. -/
theorem solution : Goal := by
  classical
  obtain ⟨B,hB,he⟩ := envelope
  constructor
  · intro u hu
    obtain ⟨w,hw,hr⟩ := exists_rep hB hu (he u hu)
    exact ⟨w,hw,ae_of_all _ hr⟩
  intro d hd
  let U := fun W : G => Metric.ball (weighted W) (d W.val)
  have hcov : range weighted ⊆ ⋃ W, U W := by
    rintro _ ⟨W,rfl⟩
    exact mem_iUnion.mpr ⟨W, Metric.mem_ball_self (hd _ W.property)⟩
  obtain ⟨S,hS⟩ := (compact_weighted hB he).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hcov
  refine ⟨Subtype.val '' (S : Set G),S.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨W,_,rfl⟩
    exact W.property
  intro w hw
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hS (mem_range_self (f:=weighted) ⟨w,hw⟩))
  obtain ⟨hs,hball⟩ := mem_iUnion.mp hz
  refine ⟨z.val,⟨z,hs,rfl⟩,fun r => ?_⟩
  rw [mul_sub,←Real.dist_eq]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f:=weighted ⟨w,hw⟩) (g:=weighted z) r).trans_lt
    (Metric.mem_ball.mp hball)

end Q4C
end

open TF022Prior TfcTf000 RadialBoundary MeasureTheory Filter Set Q4C
open scoped Topology

set_option maxHeartbeats 320000 in
theorem Conjectures.Tfc.Q4PotentialCover : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3)
    let K : X → ℝ := fun x =>
      if x = 0 then 0 else (2 * Real.pi^2 * ‖x‖^2)⁻¹
    let rho : (X → ℝ) → X → ℝ := fun u x => |u x|^((3 : ℝ)/2)
    let I : (X → ℝ) → X → ℝ := fun f x => ∫ y : X, K (x-y) * f y
    let D : (X → ℝ) → (X → ℝ) → ℝ := fun f g =>
      ∫ x : X, (I g x) * f x
    let C : ℝ → (X → ℝ) → ℝ := fun q u =>
      (∫ x : X, |u x|^2)/2 + (∫ x : X, |u x|^q)/q
    let E : ℝ → (X → ℝ) → ℝ := fun q u => C q u - D (rho u) (rho u)/3
    let P : ℝ → (X → ℝ) → ℝ := fun q u => 3*C q u - 4*D (rho u) (rho u)/3
    let admissible : ℝ → (X → ℝ) → Prop := fun q u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] fun _ => 0) ∧ P q u = 0
    let stationary : ℝ → (X → ℝ) → Prop := fun q u =>
      admissible q u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = I (rho u) x * (u x)^((1 : ℝ)/2))
    let centered : (X → ℝ) → Prop := fun u =>
      ∃ w : NNReal → ℝ, Antitone w ∧ u =ᵐ[MeasureTheory.volume] fun x => w ‖x‖₊
    let ground : ℝ → (X → ℝ) → Prop := fun q u =>
      stationary q u ∧ centered u ∧ ∀ w, admissible q w → E q u ≤ E q w
    let G : Set (NNReal → ℝ) := {V | Continuous V ∧
      (∃ L : ℝ, Filter.Tendsto (fun r : NNReal => (1+(r : ℝ)^2)*V r) Filter.atTop (nhds L)) ∧
      (∃ C₀ : ℝ, ∀ r : NNReal, |(1+(r : ℝ)^2)*V r| ≤ C₀) ∧
      (∃ u, ground 4 u ∧ ∀ᵐ x ∂MeasureTheory.volume, I (rho u) x = V ‖x‖₊)}
    (∀ u, ground 4 u → ∃ V ∈ G, ∀ᵐ x ∂MeasureTheory.volume, I (rho u) x = V ‖x‖₊) ∧
    (∀ d : (NNReal → ℝ) → ℝ, (∀ V ∈ G, 0 < d V) →
        ∃ S : Set (NNReal → ℝ), S.Finite ∧ S ⊆ G ∧
          ∀ W ∈ G, ∃ V ∈ S, ∀ r : NNReal, |(1+(r : ℝ)^2)*(W r - V r)| < d V)) := by
  intro X' K rho I D C E P admissible stationary centered ground G'
  have hI (u : F) : I (rho u) = Q4C.V u := by
    funext x
    apply integral_congr_ae
    exact ae_of_all _ fun y => congrArg (fun z => z * rho u y) (explicit_kernel (x-y))
  have hD (u : F) : D (rho u) (rho u) = interaction a u := by
    unfold D
    rw [hI]
    rfl
  have hE (u : F) : E 4 u = energy a u := by
    unfold E energy
    rw [hD, show 2 * a.p = 3 by norm_num [a]]
    rfl
  have hP (u : F) : P 4 u = pohozaev a u := by
    unfold P
    rw [pohozaev_eq_localEnergy, hD, show (a.N:ℝ)+a.alpha = 4 by norm_num [a],
      show 2 * a.p = 3 by norm_num [a], show (a.N:ℝ) = 3 by norm_num [a]]
    rfl
  have had (u : F) : admissible 4 u ↔ IsPohozaevCompetitor a u := by
    unfold admissible
    rw [hP, ← and_assoc]
    rfl
  have hEq (u : F) :
      (∀ᵐ x ∂volume, u x + u x ^ ((4:ℝ)-1) = I (rho u) x * u x ^ ((1:ℝ)/2)) ↔
        SatisfiesEquation a u := by
    unfold SatisfiesEquation
    rw [hI, show a.p-1 = 1/2 by norm_num [a]]
    rfl
  have hg (u : F) : ground 4 u ↔ Ground u := by
    simp only [ground, stationary, had, hE]
    constructor
    · rintro ⟨⟨hw,hn,hs⟩,hc,hm⟩
      exact ⟨⟨by norm_num [a, Parameters.IsAdmissible],⟨hw.1,hn,hw.2.1,(hEq u).mp hs⟩,hw,hm⟩,hc⟩
    · rintro ⟨⟨-,⟨-,hn,-,hs⟩,hw,hm⟩,hc⟩
      exact ⟨⟨hw,hn,(hEq u).mpr hs⟩,hc,hm⟩
  have hG : G' = Q4C.G := by
    ext W
    simp only [G', Q4C.G, Set.mem_ofPred_eq, hg, hI]
    rfl
  simp only [hG, hg, hI]
  exact Q4C.solution
