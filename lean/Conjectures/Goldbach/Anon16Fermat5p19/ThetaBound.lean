import Conjectures.Goldbach.Anon16Fermat5p19.ThetaCont
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors Classical Real Topology
open Filter Set Asymptotics
variable {K : Type*} [Field K] [NumberField K]

lemma sqWt_pos {s : InfinitePlace K → ℝ} (hs : ∀ v, 0 < s v)
    {z : K} (hz : z ≠ 0) : 0 < sqWt s z := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro v _
  exact mul_pos (lt_of_le_of_ne (Nat.cast_nonneg _) (mult_nonzero v).symm)
    (pow_pos (mul_pos (hs v) (pos_iff.mpr hz)) 2)

lemma sqWt_min (I : Frac K) {s : InfinitePlace K → ℝ} (hs : ∀ v, 0 < s v) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : (I : Submodule (𝓞 K) K), z ≠ 0 → d ≤ sqWt s z.val := by
  have he : ∀ᶠ z : (I : Submodule (𝓞 K) K) in cofinite, 1 ≤ sqWt s z.val := by
    filter_upwards [(idealTheta_sum I hs).norm.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (Real.exp_pos (-π)))] with z hz
    change ‖archTerm s z.val‖ < Real.exp (-π) at hz
    rw [archTerm_norm,Real.exp_lt_exp] at hz
    by_contra! he
    nlinarith [mul_le_mul_of_nonneg_left he.le Real.pi_pos.le]
  let S := {z : (I : Submodule (𝓞 K) K) | ¬1 ≤ sqWt s z.val ∧ z ≠ 0}
  have hfin : S.Finite := (mem_cofinite.mp he).subset fun _ h => h.1
  rcases S.eq_empty_or_nonempty with h|h
  · refine ⟨1,zero_lt_one,fun z hz => by_contra fun e => ?_⟩
    exact (notMem_empty z) (h ▸ (show z ∈ S from ⟨e,hz⟩))
  obtain ⟨z,hz,hmin⟩ := Set.exists_min_image S (fun z => sqWt s z.val) hfin h
  refine ⟨sqWt s z.val,sqWt_pos hs (fun h => hz.2 (Subtype.ext h)), fun t ht => ?_⟩
  by_cases he : 1 ≤ sqWt s t.val
  · exact le_trans (not_le.mp hz.1).le he
  exact hmin t ⟨he,ht⟩

lemma uniform_scale (I : Frac K) :
    ∃ s : InfinitePlace K → ℝ, (∀ v, 0 < s v) ∧
      ∀ x ∈ Angle.dom K, ∀ v, s v ≤ scal (-Real.log (cNorm I)) x v := by
  have hc := (Angle.dom_compact K).insert (0:logSpace K)
  have h (v : InfinitePlace K) : ∃ a : ℝ, 0 < a ∧
      ∀ x ∈ Angle.dom K, a ≤ scal (-Real.log (cNorm I)) x v := by
    have hcont : Continuous (fun x => scal (-Real.log (cNorm I)) x v) :=
      (continuous_const.add ((coord_cont v).div_const _)).rexp
    obtain ⟨x,_,hx⟩ := hc.exists_isMinOn (insert_nonempty _ _) hcont.continuousOn
    exact ⟨_,scal_pos _ x v,fun y hy => hx (mem_insert_of_mem _ (subset_closure hy))⟩
  choose s hs hs' using h
  exact ⟨s,hs,fun x hx v => hs' v x hx⟩

lemma scal_rpow (I : Frac K) {y : ℝ} (hy : 0 < y) (x : logSpace K) (v : InfinitePlace K) :
    scal (Real.log y - Real.log (cNorm I)) x v =
    y ^ ((Module.finrank ℚ K : ℝ)⁻¹) * scal (-Real.log (cNorm I)) x v := by
  rw [scal,scal,Real.rpow_def_of_pos hy,← Real.exp_add]
  congr 1
  ring

lemma archTerm_bound {s t : InfinitePlace K → ℝ} (hs : ∀ v, 0 < s v)
    {u : ℝ} (hu : 2 ≤ u) (ht : ∀ v, u * s v ≤ t v)
    {d : ℝ} {z : K} (hz : d ≤ sqWt s z) :
    ‖archTerm t z‖ ≤ ‖archTerm s z‖ * Real.exp (-(π*d) * u) := by
  have hu' : 0 ≤ u := by linarith
  have he := sqWt_mono (s:=fun v => u * s v) (fun v => mul_nonneg hu' (hs v).le) ht z
  rw [sqWt_scale] at he
  have hn : 0 ≤ sqWt s z := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h : sqWt s z + d * u ≤ sqWt t z := by
    calc
      _ ≤ (1+u)*sqWt s z := by nlinarith [mul_le_mul_of_nonneg_left hz hu']
      _ ≤ u^2*sqWt s z := mul_le_mul_of_nonneg_right (by nlinarith) hn
      _ ≤ _ := he
  rw [archTerm_norm,archTerm_norm,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

lemma idealTheta_bound (I : Frac K) {s t : InfinitePlace K → ℝ}
    (hs : ∀ v, 0 < s v) (ht : ∀ v, 0 < t v) {u : ℝ} (hu : 2 ≤ u)
    (hst : ∀ v, u * s v ≤ t v) {d : ℝ}
    (hd : ∀ z : (I : Submodule (𝓞 K) K), z ≠ 0 → d ≤ sqWt s z.val) :
    ‖idealTheta I t - 1‖ ≤ (∑' z : (I : Submodule (𝓞 K) K), ‖archTerm s z.val‖) *
      Real.exp (-(π*d) * u) := by
  let g (z : (I : Submodule (𝓞 K) K)) := if z = 0 then (0:ℂ) else archTerm t z.val
  have he : idealTheta I t - 1 = ∑' z, g z := by
    rw [idealTheta,(idealTheta_sum I ht).tsum_eq_add_tsum_ite 0]
    have hz : archTerm t (0:K) = 1 := by simp [archTerm]
    rw [Submodule.coe_zero,hz,add_sub_cancel_left]
  have hb (z : (I : Submodule (𝓞 K) K)) :
      ‖g z‖ ≤ ‖archTerm s z.val‖ * Real.exp (-(π*d) * u) := by
    by_cases hz : z = 0
    · simp only [g,ite_eq_left hz,norm_zero]; positivity
    simp only [g,ite_eq_right hz]
    exact archTerm_bound hs hu hst (hd z hz)
  have hsum := (idealTheta_sum I hs).norm.mul_right (Real.exp (-(π*d) * u))
  have hg := Summable.of_nonneg_of_le (fun z => norm_nonneg _) hb hsum
  rw [he,←tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hg).trans (hg.tsum_le_tsum hb hsum)
end
end Fermat519.Mixed
