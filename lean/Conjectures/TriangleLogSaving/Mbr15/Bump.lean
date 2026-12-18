import Conjectures.TriangleLogSaving.Mbr15.Core
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

namespace Conjectures.TriangleLogSaving.Mbr15Proof

open scoped Classical BigOperators
open MeasureTheory intervalIntegral

noncomputable section

/-! ### Smooth bump function, iterated derivatives, and B-fold discrete Abel summation -/

def psiBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 20000, 1 / 10000, by norm_num, by norm_num⟩

def ψ (x : ℝ) : ℝ := psiBump x

lemma ψ_nonneg (x : ℝ) : 0 ≤ ψ x := psiBump.nonneg

lemma ψ_le_one (x : ℝ) : ψ x ≤ 1 := psiBump.le_one

lemma ψ_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := psiBump.contDiff

lemma ψ_eq_one {x : ℝ} (hx1 : 1 / 2 - 1 / 20000 ≤ x) (hx2 : x ≤ 1 / 2 + 1 / 20000) : ψ x = 1 := by
  apply psiBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  dsimp only [psiBump]
  constructor <;> linarith only [hx1, hx2]

lemma ψ_eq_zero_of_abs {x : ℝ} (hx : 1 / 10000 ≤ |x - 1 / 2|) : ψ x = 0 := by
  apply psiBump.zero_of_le_dist
  rw [Real.dist_eq]
  exact hx

lemma ψ_eq_zero_of_le {x : ℝ} (hx : x ≤ 49 / 100) : ψ x = 0 :=
  ψ_eq_zero_of_abs (by rw [abs_of_nonpos (by linarith only [hx])]; linarith only [hx])

lemma ψ_eq_zero_of_ge {x : ℝ} (hx : 51 / 100 ≤ x) : ψ x = 0 :=
  ψ_eq_zero_of_abs (by rw [abs_of_nonneg (by linarith only [hx])]; linarith only [hx])

lemma ψ_iteratedDeriv_zero_of_gt {n : ℕ} {x : ℝ} (hx : 1 / 100 < |x - 1 / 2|) :
    iteratedDeriv n ψ x = 0 := by
  have hev : ψ =ᶠ[nhds x] (fun _ : ℝ => (0 : ℝ)) := by
    have hopen : IsOpen {y : ℝ | 1 / 100 < |y - 1 / 2|} :=
      isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact ψ_eq_zero_of_abs (by linarith only [hy])
  rw [hev.iteratedDeriv_eq n]
  simp

lemma ψ_iteratedDeriv_bound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv n ψ x| ≤ M := by
  have hcont : Continuous (iteratedDeriv n ψ) :=
    ψ_contDiff.continuous_iteratedDeriv n (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have h := hC x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left C 0)
  · have habs : 1 / 100 < |x - 1 / 2| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h1 | h2
      · rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
      · rw [abs_of_pos (by linarith only [h2])]; linarith only [h2]
    rw [ψ_iteratedDeriv_zero_of_gt habs, abs_zero]
    exact le_max_right C 0

/-! ### Forward difference operator and Mean Value bound -/

def fwdDiff (f : ℝ → ℝ) : ℝ → ℝ := fun x => f (x + 1) - f x

lemma contDiff_fwdDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fwdDiff f) :=
  (hf.comp (contDiff_id.add contDiff_const)).sub hf

lemma iteratedDeriv_fwdDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fwdDiff f) x = iteratedDeriv n f (x + 1) - iteratedDeriv n f x := by
  unfold fwdDiff
  have h1 : ContDiffAt ℝ n (fun y => f (y + 1)) x :=
    ((hf.comp (contDiff_id.add contDiff_const)).of_le (by simp)).contDiffAt
  have h2 : ContDiffAt ℝ n f x := (hf.of_le (by simp)).contDiffAt
  have hsub : iteratedDeriv n (fun y => f (y + 1) - f y) x =
      iteratedDeriv n (fun y => f (y + 1)) x - iteratedDeriv n f x := by
    rw [show (fun y => f (y + 1) - f y) = (fun y => f (y + 1)) - f from rfl]
    exact iteratedDeriv_sub h1 h2
  rw [hsub]
  have hshift := congrFun (iteratedDeriv_comp_add_const n f 1) x
  rw [hshift]

lemma abs_fwdDiff_iter_le (B : ℕ) :
    ∀ (f : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      ∀ {M : ℝ}, 0 ≤ M → (∀ x : ℝ, |iteratedDeriv B f x| ≤ M) →
      ∀ x : ℝ, |(fwdDiff^[B] f) x| ≤ M := by
  induction B with
  | zero =>
    intro f _ M _ hbd x
    simpa only [Function.iterate_zero_apply, iteratedDeriv_zero] using hbd x
  | succ B ih =>
    intro f hf M hM hbd x
    rw [Function.iterate_succ_apply]
    refine ih (fwdDiff f) (contDiff_fwdDiff hf) hM (fun y => ?_) x
    rw [iteratedDeriv_fwdDiff hf B y]
    have hdiff : Differentiable ℝ (iteratedDeriv B f) :=
      (hf.of_le (by simp : ((B + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).differentiable_iteratedDeriv' B
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (f := iteratedDeriv B f) (fun z _ => hdiff.differentiableAt)
      (fun z _ => by
        rw [Real.norm_eq_abs, ← iteratedDeriv_succ]
        exact hbd z)
      convex_univ (Set.mem_univ y) (Set.mem_univ (y + 1))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have h1 : |(y + 1) - y| = 1 := by norm_num
    rw [h1, mul_one] at hmv
    exact hmv

lemma fwdDiff_iter_eq_zero_of_eq_zero (B : ℕ) :
    ∀ (f : ℝ → ℝ) (x : ℝ), (∀ k ≤ B, f (x + (k : ℝ)) = 0) → (fwdDiff^[B] f) x = 0 := by
  induction B with
  | zero =>
    intro f x h
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, add_zero] using h 0 le_rfl
  | succ B ih =>
    intro f x h
    rw [Function.iterate_succ_apply]
    refine ih (fwdDiff f) x fun k hk => ?_
    unfold fwdDiff
    have h1 : f (x + (k : ℝ) + 1) = 0 := by
      have := h (k + 1) (by omega)
      rwa [Nat.cast_add, Nat.cast_one, ← add_assoc] at this
    have h2 : f (x + (k : ℝ)) = 0 := h k (by omega)
    rw [h1, h2, sub_zero]

/-! ### Exact zero-boundary B-fold discrete Abel summation -/

lemma abel_sum_zero_boundary_step (f : ℝ → ℝ) (z : ℂ) (N : ℕ)
    (h0 : f 0 = 0) (hN : f (N : ℝ) = 0) :
    (1 - z) * (∑ j ∈ Finset.range N, (f (j : ℝ) : ℂ) * z ^ j) =
      ∑ j ∈ Finset.range N, ((fwdDiff f (j : ℝ) : ℝ) : ℂ) * z ^ (j + 1) := by
  have h1 : (∑ j ∈ Finset.range N, (f (j : ℝ) : ℂ) * z ^ j) =
      ∑ j ∈ Finset.range N, (f ((j + 1 : ℕ) : ℝ) : ℂ) * z ^ (j + 1) := by
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.cast_zero, h0, Complex.ofReal_zero, zero_mul, add_zero]
      have hM : f ((M + 1 : ℕ) : ℝ) = 0 := hN
      rw [hM, Complex.ofReal_zero, zero_mul, add_zero]
  rw [sub_mul, one_mul, Finset.mul_sum]
  conv_lhs =>
    arg 1
    rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold fwdDiff
  push_cast
  ring

lemma norm_sum_zero_boundary_iter (B : ℕ) :
    ∀ (f : ℝ → ℝ) (z : ℂ) (N : ℕ), ‖z‖ = 1 → z ≠ 1 →
      (∀ k < B, f (k : ℝ) = 0) →
      (∀ k < B, f ((N + k : ℕ) : ℝ) = 0) →
      ‖∑ j ∈ Finset.range N, (f (j : ℝ) : ℂ) * z ^ j‖ ≤
        (1 / ‖1 - z‖) ^ B * ∑ j ∈ Finset.range N, |(fwdDiff^[B] f) (j : ℝ)| := by
  induction B with
  | zero =>
    intro f z N hz _ _ _
    simp only [pow_zero, one_mul, Function.iterate_zero_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
  | succ B ih =>
    intro f z N hz hz1 hleft hright
    have h1mz_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm)
    have hstep := abel_sum_zero_boundary_step f z N (by simpa using hleft 0 (by omega))
      (by simpa using hright 0 (by omega))
    have hnorm_eq : ‖1 - z‖ * ‖∑ j ∈ Finset.range N, (f (j : ℝ) : ℂ) * z ^ j‖ =
        ‖∑ j ∈ Finset.range N, ((fwdDiff f (j : ℝ) : ℝ) : ℂ) * z ^ j‖ := by
      rw [← norm_mul, hstep]
      have hfac : (∑ j ∈ Finset.range N, ((fwdDiff f (j : ℝ) : ℝ) : ℂ) * z ^ (j + 1)) =
          z * ∑ j ∈ Finset.range N, ((fwdDiff f (j : ℝ) : ℝ) : ℂ) * z ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
      rw [hfac, norm_mul, hz, one_mul]
    have hih := ih (fwdDiff f) z N hz hz1
      (fun k hk => by
        unfold fwdDiff
        have h1 : f ((k : ℝ) + 1) = 0 := by
          have := hleft (k + 1) (by omega); push_cast at this; exact this
        have h2 : f (k : ℝ) = 0 := hleft k (by omega)
        rw [h1, h2, sub_zero])
      (fun k hk => by
        unfold fwdDiff
        have h1 : f (((N + k : ℕ) : ℝ) + 1) = 0 := by
          have := hright (k + 1) (by omega)
          have hcast : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
          rwa [hcast] at this
        have h2 : f ((N + k : ℕ) : ℝ) = 0 := hright k (by omega)
        rw [h1, h2, sub_zero])
    rw [← hnorm_eq] at hih
    have hdiv : ‖∑ j ∈ Finset.range N, (f (j : ℝ) : ℂ) * z ^ j‖ ≤
        (1 / ‖1 - z‖) * ((1 / ‖1 - z‖) ^ B * ∑ j ∈ Finset.range N, |(fwdDiff^[B] (fwdDiff f)) (j : ℝ)|) := by
      rw [one_div_mul_eq_div, le_div_iff₀ h1mz_pos, mul_comm]
      exact hih
    have hiter : fwdDiff^[B + 1] f = fwdDiff^[B] (fwdDiff f) := Function.iterate_succ_apply fwdDiff B f
    rw [hiter, pow_succ', mul_assoc]
    exact hdiv

/-! ### Uniform derivative bound for the product window g_{T,h,s} -/

lemma window_iteratedDeriv_bound (B : ℕ) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧
      ∀ (T h s : ℕ), 1 ≤ T → h < T → s ≤ 1 →
      let g : ℝ → ℝ := fun x => ((2 * x + (h : ℝ)) / (2 * (T : ℝ))) ^ s * ψ (x / (T : ℝ)) * ψ ((x + (h : ℝ)) / (T : ℝ))
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      ∀ x : ℝ, |iteratedDeriv B g x| ≤ C_B / (T : ℝ) ^ B := by
  -- Collect uniform bounds on iteratedDeriv k ψ for all k <= B
  choose M_fn hM_nn hM_bd using ψ_iteratedDeriv_bound
  set M_max : ℝ := 1 + ∑ k ∈ Finset.range (B + 1), M_fn k
  have hM_max_ge1 : 1 ≤ M_max := by
    have : 0 ≤ ∑ k ∈ Finset.range (B + 1), M_fn k := Finset.sum_nonneg fun k _ => hM_nn k
    linarith only [this]
  have hM_le : ∀ k ≤ B, ∀ u : ℝ, |iteratedDeriv k ψ u| ≤ M_max := by
    intro k hk u
    have h1 : M_fn k ≤ ∑ j ∈ Finset.range (B + 1), M_fn j :=
      Finset.single_le_sum (fun j _ => hM_nn j) (Finset.mem_range.mpr (by omega))
    exact (hM_bd k u).trans (by linarith only [h1])
  -- Define C_B := 2 * (B + 1) * 2 ^ B * 2 ^ B * M_max ^ 2
  set C_B : ℝ := 4 * ((2 : ℝ) ^ B) ^ 2 * (M_max ^ 2) * ((B : ℝ) + 1)
  refine ⟨C_B, by positivity, fun T h s hT hh hs => ?_⟩
  intro g
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hTne : (T : ℝ) ≠ 0 := hTpos.ne'
  set α : ℝ := (h : ℝ) / (T : ℝ)
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]; rw [div_le_one hTpos]; exact_mod_cast hh.le
  -- Factor g(x) = F(x / T) where F(u) = (u + α / 2)^s * ψ(u) * ψ(u + α)
  let F1 : ℝ → ℝ := fun u => (u + α / 2) ^ s
  let F2 : ℝ → ℝ := fun u => ψ u * ψ (u + α)
  let F : ℝ → ℝ := fun u => F1 u * F2 u
  have hg_eq : g = fun x => F ((1 / (T : ℝ)) * x) := by
    funext x
    dsimp only [g, F, F1, F2, α]
    have h1 : (2 * x + (h : ℝ)) / (2 * (T : ℝ)) = (1 / (T : ℝ)) * x + (h : ℝ) / (T : ℝ) / 2 := by
      field_simp [hTne]
    have h2 : x / (T : ℝ) = (1 / (T : ℝ)) * x := by ring
    have h3 : (x + (h : ℝ)) / (T : ℝ) = (1 / (T : ℝ)) * x + (h : ℝ) / (T : ℝ) := by
      field_simp [hTne]
    rw [h1, h2, h3, mul_assoc]
  have hF1_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F1 := (contDiff_id.add contDiff_const).pow s
  have hF2_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F2 := ψ_contDiff.mul (ψ_contDiff.comp (contDiff_id.add contDiff_const))
  have hF_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := hF1_cd.mul hF2_cd
  have hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    rw [hg_eq]; exact hF_cd.comp (contDiff_const.mul contDiff_id)
  refine ⟨hg_cd, fun x => ?_⟩
  rw [hg_eq]
  have hcomp := congrFun (iteratedDeriv_comp_const_mul (n := B) (hF_cd.of_le (by simp)) (1 / (T : ℝ))) x
  rw [hcomp, abs_mul, abs_pow, abs_of_pos (one_div_pos.mpr hTpos), one_div_pow]
  -- Bound |iteratedDeriv B F u| <= C_B for u = (1/T) * x
  set u : ℝ := (1 / (T : ℝ)) * x
  have hF_bd : |iteratedDeriv B F u| ≤ C_B := by
    -- If |u - 1/2| > 1/100 then F = 0 near u so iteratedDeriv B F u = 0
    by_cases hu : 1 / 100 < |u - 1 / 2|
    · have hev : F =ᶠ[nhds u] (fun _ : ℝ => (0 : ℝ)) := by
        have hopen : IsOpen {y : ℝ | 1 / 100 < |y - 1 / 2|} :=
          isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)
        filter_upwards [hopen.mem_nhds hu] with y hy
        dsimp only [F, F2]
        rw [ψ_eq_zero_of_abs (by linarith only [hy]), zero_mul, mul_zero]
      rw [hev.iteratedDeriv_eq B, iteratedDeriv_const]
      split_ifs <;> (simp; dsimp only [C_B]; positivity)
      
    · push Not at hu
      have hu_lo : 0 ≤ u := by linarith only [(abs_le.mp hu).1]
      have hu_hi : u ≤ 1 := by linarith only [(abs_le.mp hu).2]
      -- Bound |iteratedDeriv k F1 u| <= 2 for all k
      have hF1_bd : ∀ k : ℕ, |iteratedDeriv k F1 u| ≤ 2 := by
        intro k
        have hs01 : s = 0 ∨ s = 1 := by omega
        rcases hs01 with rfl | rfl
        · have hconst : F1 = fun _ => (1 : ℝ) := by funext y; simp [F1]
          rw [hconst, iteratedDeriv_const]
          split_ifs <;> norm_num
        · have hlin : F1 = fun y => y + α / 2 := by funext y; simp [F1]
          rw [hlin]
          cases k with
          | zero =>
            rw [iteratedDeriv_zero, abs_of_nonneg (by linarith only [hu_lo, hα_nn])]
            linarith only [hu_hi, hα_le1]
          | succ m =>
            rw [iteratedDeriv_succ']
            have hd : deriv (fun y : ℝ => y + α / 2) = fun _ => (1 : ℝ) := by
              funext y; exact ((hasDerivAt_id y).add_const (α / 2)).deriv
            rw [hd, iteratedDeriv_const]
            split_ifs <;> norm_num
      -- Bound |iteratedDeriv m F2 u| <= 2^m * M_max^2 for m <= B
      have hF2_bd : ∀ m ≤ B, |iteratedDeriv m F2 u| ≤ (2 : ℝ) ^ m * M_max ^ 2 := by
        intro m hm
        have hψshift_cd : ContDiffAt ℝ m (fun y => ψ (y + α)) u :=
          ((ψ_contDiff.comp (contDiff_id.add (contDiff_const (c := α)))).of_le (by simp)).contDiffAt
        have hmul := iteratedDeriv_mul (x := u) (n := m)
          ((ψ_contDiff.of_le (by simp)).contDiffAt) hψshift_cd
        change |iteratedDeriv m (ψ * fun y => ψ (y + α)) u| ≤ _
        rw [hmul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpt : ∀ i ∈ Finset.range (m + 1),
            |(m.choose i : ℝ) * iteratedDeriv i ψ u * iteratedDeriv (m - i) (fun y => ψ (y + α)) u| ≤
              (m.choose i : ℝ) * M_max ^ 2 := by
          intro i hi
          have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hshift := congrFun (iteratedDeriv_comp_add_const (m - i) ψ α) u
          rw [hshift]
          have h1 := hM_le i (by omega) u
          have h2 := hM_le (m - i) (by omega) (u + α)
          have h12 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          rw [← sq] at h12
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [← Finset.sum_mul]
        have hbin : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = 2 ^ m := by
          exact_mod_cast Nat.sum_range_choose m
        rw [hbin]
      -- Apply Leibniz rule to F = F1 * F2
      have hmulF := iteratedDeriv_mul (x := u) (n := B)
        ((hF1_cd.of_le (by simp)).contDiffAt) ((hF2_cd.of_le (by simp)).contDiffAt)
      change |iteratedDeriv B (F1 * F2) u| ≤ C_B
      rw [hmulF]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ i ∈ Finset.range (B + 1),
          |(B.choose i : ℝ) * iteratedDeriv i F1 u * iteratedDeriv (B - i) F2 u| ≤
            (B.choose i : ℝ) * (2 * (2 : ℝ) ^ B * M_max ^ 2) := by
        intro i hi
        have hi_le : i ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h2pow : (2 : ℝ) ^ (B - i) ≤ (2 : ℝ) ^ B :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le B i)
        have h2 := (hF2_bd (B - i) (Nat.sub_le B i)).trans
          (mul_le_mul_of_nonneg_right h2pow (sq_nonneg M_max))
        have hm := mul_le_mul (hF1_bd i) h2 (abs_nonneg _) (by norm_num)
        linarith only [hm, show (2 : ℝ) * ((2 : ℝ) ^ B * M_max ^ 2) = 2 * (2 : ℝ) ^ B * M_max ^ 2 by ring]
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_mul]
      have hbin : (∑ i ∈ Finset.range (B + 1), (B.choose i : ℝ)) = 2 ^ B := by
        exact_mod_cast Nat.sum_range_choose B
      rw [hbin]
      dsimp only [C_B]
      have hpos : 0 ≤ ((2 : ℝ) ^ B) ^ 2 * M_max ^ 2 := by positivity
      have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith only [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
      nlinarith only [hpos, hB1,
        show (2 : ℝ) ^ B * (2 * (2 : ℝ) ^ B * M_max ^ 2) = 2 * (((2 : ℝ) ^ B) ^ 2 * M_max ^ 2) by ring]
  have hm := mul_le_mul_of_nonneg_left hF_bd (by positivity : 0 ≤ 1 / (T : ℝ) ^ B)
  linarith only [hm, show 1 / (T : ℝ) ^ B * C_B = C_B / (T : ℝ) ^ B by ring]

/-! ### Phase-locked sequence T_i with 2*ω_i ≡ π (mod 2π) -/

def Tseq (i : ℕ) : ℕ :=
  ⌊Real.exp (((2 * ((i + 50 : ℕ) : ℝ) + 1) * Real.pi + 2 * Real.log 2) / 6)⌋₊

lemma Tseq_ge (i : ℕ) : (10 : ℝ) ^ 20 ≤ (Tseq i : ℝ) := by
  set x : ℝ := Real.exp (((2 * ((i + 50 : ℕ) : ℝ) + 1) * Real.pi + 2 * Real.log 2) / 6)
  have hx_ge : (10 : ℝ) ^ 20 + 1 ≤ x := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have harg : (50 : ℝ) ≤ ((2 * ((i + 50 : ℕ) : ℝ) + 1) * Real.pi + 2 * Real.log 2) / 6 := by
      have hi : (50 : ℝ) ≤ ((i + 50 : ℕ) : ℝ) := by exact_mod_cast (by omega : 50 ≤ i + 50)
      nlinarith only [hi, hpi, hlog2]
    have h50 : Real.exp 50 ≤ x := Real.exp_le_exp.mpr harg
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have he50 : (2.7 : ℝ) ^ 50 ≤ Real.exp 50 := by
      have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he1 50
      rw [← Real.exp_nat_mul] at h1
      simpa using h1
    have hnum : (10 : ℝ) ^ 20 + 1 ≤ (2.7 : ℝ) ^ 50 := by norm_num
    linarith only [hnum, he50, h50]
  have hfl : x - 1 < (Tseq i : ℝ) := Nat.sub_one_lt_floor x
  linarith only [hx_ge, hfl]

lemma Tseq_strictMono : StrictMono Tseq := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  set x1 : ℝ := Real.exp (((2 * ((i + 50 : ℕ) : ℝ) + 1) * Real.pi + 2 * Real.log 2) / 6)
  set x2 : ℝ := Real.exp (((2 * ((i + 1 + 50 : ℕ) : ℝ) + 1) * Real.pi + 2 * Real.log 2) / 6)
  have hratio : x2 = x1 * Real.exp (Real.pi / 3) := by
    dsimp only [x1, x2]
    rw [← Real.exp_add]
    congr 1; push_cast; ring
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp (Real.pi / 3) := by
    have h1 : (1 : ℝ) ≤ Real.pi / 3 := by linarith only [Real.pi_gt_three]
    linarith only [Real.add_one_le_exp (Real.pi / 3), h1]
  have hx1_ge : (10 : ℝ) ≤ x1 := by
    have h1 := Tseq_ge i
    have hfl : (Tseq i : ℝ) ≤ x1 := Nat.floor_le (Real.exp_pos _).le
    linarith only [h1, hfl, (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 20)]
  have hx2_gt : x1 + 2 ≤ x2 := by nlinarith only [hratio, hexp_ge2, hx1_ge]
  have hfl1 : (Tseq i : ℝ) ≤ x1 := Nat.floor_le (Real.exp_pos _).le
  have hfl2 : x2 - 1 < (Tseq (i + 1) : ℝ) := Nat.sub_one_lt_floor x2
  have hlt_r : (Tseq i : ℝ) < (Tseq (i + 1) : ℝ) := by linarith only [hfl1, hfl2, hx2_gt]
  exact_mod_cast hlt_r

lemma norm_one_sub_E_two_omega_ge (i : ℕ) {θ : ℝ} (hθ1 : -(7 / 5 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 5) :
    let ω : ℝ := 3 * Real.log (Tseq i : ℝ) - Real.log 2
    1 ≤ ‖(1 : ℂ) - E (2 * ω + θ)‖ := by
  intro ω
  set x : ℝ := Real.exp (((2 * ((i + 50 : ℕ) : ℝ) + 1) * Real.pi + 2 * Real.log 2) / 6)
  have hT_ge : (10 : ℝ) ^ 20 ≤ (Tseq i : ℝ) := Tseq_ge i
  have hTpos : (0 : ℝ) < (Tseq i : ℝ) := by linarith only [hT_ge, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 20)]
  have hx_lo : (Tseq i : ℝ) ≤ x := Nat.floor_le (Real.exp_pos _).le
  have hx_hi : x < (Tseq i : ℝ) + 1 := Nat.lt_floor_add_one x
  set δ : ℝ := 6 * (Real.log x - Real.log (Tseq i : ℝ))
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ]; linarith only [Real.log_le_log hTpos hx_lo]
  have hδ_le : δ ≤ 1 / 100 := by
    have hx_pos : 0 < x := Real.exp_pos _
    have hlog_le : Real.log x - Real.log (Tseq i : ℝ) ≤ 1 / (Tseq i : ℝ) := by
      rw [← Real.log_div hx_pos.ne' hTpos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hTpos)
      have h2 : x / (Tseq i : ℝ) - 1 ≤ 1 / (Tseq i : ℝ) := by
        rw [div_sub_one hTpos.ne']; exact div_le_div_of_nonneg_right (by linarith only [hx_hi]) hTpos.le
      exact h1.trans h2
    have h6T : 6 / (Tseq i : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hTpos (by norm_num)]
      linarith only [hT_ge, (by norm_num : (6 : ℝ) * 100 ≤ 1 * (10 : ℝ) ^ 20)]
    dsimp only [δ]
    linarith only [hlog_le, h6T, show 6 * (1 / (Tseq i : ℝ)) = 6 / (Tseq i : ℝ) by ring]
  have h2ω : 2 * ω = (2 * ((i + 50 : ℕ) : ℝ) + 1) * Real.pi - δ := by
    have hlogx : 6 * Real.log x = (2 * ((i + 50 : ℕ) : ℝ) + 1) * Real.pi + 2 * Real.log 2 := by
      dsimp only [x]; rw [Real.log_exp]; ring
    dsimp only [ω, δ]; linarith only [hlogx]
  set φ : ℝ := θ - δ
  have hφ_abs : |φ| ≤ 3 / 2 := by
    rw [abs_le]; dsimp only [φ]; constructor <;> linarith only [hθ1, hθ2, hδ_nn, hδ_le]
  have hE_neg : E (2 * ω + θ) = -E φ := by
    have harg : 2 * ω + θ = ((i + 50 : ℕ) : ℝ) * (2 * Real.pi) + (Real.pi + φ) := by
      rw [h2ω]; dsimp only [φ]; ring
    rw [harg, E_add, E_add]
    have hm : E (((i + 50 : ℕ) : ℝ) * (2 * Real.pi)) = 1 := by
      unfold E
      have h : Complex.I * ((((i + 50 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          (i + 50 : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hpi : E Real.pi = -1 := by
      unfold E; rw [mul_comm, Complex.exp_pi_mul_I]
    rw [hm, hpi]; ring
  rw [hE_neg, sub_neg_eq_add]
  have hre : (1 + E φ).re = 1 + Real.cos φ := by
    rw [Complex.add_re, Complex.one_re]; unfold E; rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hcos : 0 ≤ Real.cos φ := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have := (abs_le.mp hφ_abs).1; linarith only [this, Real.pi_gt_three]
    · have := (abs_le.mp hφ_abs).2; linarith only [this, Real.pi_gt_three]
  have hge : (1 : ℝ) ≤ (1 + E φ).re := by linarith only [hre, hcos]
  exact hge.trans (Complex.re_le_norm _)

end

end Conjectures.TriangleLogSaving.Mbr15Proof
