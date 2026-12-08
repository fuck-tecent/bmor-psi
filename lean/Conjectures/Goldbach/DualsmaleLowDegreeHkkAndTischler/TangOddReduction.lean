import Mathlib
import Conjectures.Goldbach.DualsmaleLowDegreeHkkAndTischler.HermiteInterpolation

/-
Adapted from ivan-fr/dual-smale-global, revision 8765ad9cf76ab041f49c287889096568f51df5d9.

MIT License

Copyright (c) 2026 Ivan Besevic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open scoped BigOperators
open Polynomial Complex

namespace GoldbachTangOddReduction

lemma poly_hasStrictDerivAt (P : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w => P.eval w) ((derivative P).eval z) z := by
  have hdiff : Differentiable ℂ (fun w => P.eval w) := fun w => P.differentiableAt
  have hcont : ContinuousAt (deriv (fun w => P.eval w)) z := by
    have heq : deriv (fun w => P.eval w) = fun w => (derivative P).eval w := by
      ext w; exact (P.hasDerivAt w).deriv
    rw [heq]
    exact (derivative P).continuous.continuousAt
  have h := (hdiff.analyticAt z).hasStrictDerivAt
  rwa [(P.hasDerivAt z).deriv] at h

/-- Local holomorphic inverse of a polynomial `P` near a non-critical point `z₀`. -/
lemma poly_local_inv (P : ℂ[X]) {z₀ : ℂ} (hnd : (derivative P).eval z₀ ≠ 0) :
    ∃ r > 0, ∃ δ > 0, ∃ g : ℂ → ℂ,
      g (P.eval z₀) = z₀ ∧
      ContinuousOn g (Metric.ball (P.eval z₀) δ) ∧
      (∀ w ∈ Metric.ball (P.eval z₀) δ, g w ∈ Metric.ball z₀ r ∧ P.eval (g w) = w) ∧
      (∀ z ∈ Metric.ball z₀ r, P.eval z ∈ Metric.ball (P.eval z₀) δ → g (P.eval z) = z) := by
  have hsd := (poly_hasStrictDerivAt P z₀).hasStrictFDerivAt_equiv hnd
  let f := hsd.toOpenPartialHomeomorph (fun w => P.eval w)
  have hmem_src : z₀ ∈ f.source := hsd.mem_toOpenPartialHomeomorph_source
  have hmem_tgt : P.eval z₀ ∈ f.target := f.map_source hmem_src
  rcases Metric.isOpen_iff.mp f.open_source z₀ hmem_src with ⟨r, hr_pos, hr_sub⟩
  have hcont_inv : ContinuousAt f.symm (P.eval z₀) := f.continuousAt_symm hmem_tgt
  rcases Metric.isOpen_iff.mp f.open_target (P.eval z₀) hmem_tgt with ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
  have hpre_open : IsOpen (f.target ∩ f.symm ⁻¹' Metric.ball z₀ r) :=
    f.continuousOn_symm.isOpen_inter_preimage f.open_target Metric.isOpen_ball
  have hmem_pre : P.eval z₀ ∈ f.target ∩ f.symm ⁻¹' Metric.ball z₀ r := by
    refine ⟨hmem_tgt, ?_⟩
    change f.symm (P.eval z₀) ∈ Metric.ball z₀ r
    have hleft := f.left_inv hmem_src
    change f.symm (P.eval z₀) = z₀ at hleft
    rw [hleft]
    exact Metric.mem_ball_self hr_pos
  rcases Metric.isOpen_iff.mp hpre_open (P.eval z₀) hmem_pre with ⟨δ₂, hδ₂_pos, hδ₂_sub⟩
  set δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  refine ⟨r, hr_pos, δ, hδ_pos, f.symm, ?_, ?_, ?_, ?_⟩
  · exact f.left_inv hmem_src
  · exact f.continuousOn_symm.mono (fun w hw => hδ₁_sub (Metric.ball_subset_ball (min_le_left _ _) hw))
  · intro w hw
    have hw2 : w ∈ Metric.ball (P.eval z₀) δ₂ := Metric.ball_subset_ball (min_le_right _ _) hw
    have hpair := hδ₂_sub hw2
    exact ⟨hpair.2, f.right_inv hpair.1⟩
  · intro z hz _
    exact f.left_inv (hr_sub hz)

/-- Coercivity bound for any nonconstant polynomial: `{z | ‖P z‖ ≤ L}` is bounded. -/
lemma poly_sublevel_bounded (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) (L : ℝ) :
    ∃ R > 0, ∀ z : ℂ, ‖P.eval z‖ ≤ L → ‖z‖ ≤ R := by
  have hPdeg : 0 < P.degree := by
    have hPne : P ≠ 0 := by intro h0; rw [h0] at hdeg; simp at hdeg
    rw [Polynomial.degree_eq_natDegree hPne]
    exact_mod_cast (show 0 < P.natDegree by omega)
  have hlim : Filter.Tendsto (fun z : ℂ => ‖P.eval z‖) (Filter.cocompact ℂ) Filter.atTop :=
    Polynomial.tendsto_norm_atTop P hPdeg (tendsto_norm_cocompact_atTop (E := ℂ))
  have hev := hlim.eventually (Filter.eventually_gt_atTop L)
  rcases (Filter.hasBasis_cocompact.eventually_iff).mp hev with ⟨s, hs_comp, hs_out⟩
  rcases hs_comp.isBounded.subset_closedBall (0 : ℂ) with ⟨R0, hR0⟩
  refine ⟨max R0 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z hz => ?_⟩
  by_contra hgt; push Not at hgt
  have hnot_s : z ∉ s := fun hzs => by
    have h1 := hR0 hzs; rw [Metric.mem_closedBall, dist_zero_right] at h1
    linarith [le_max_left R0 1]
  linarith [hs_out hnot_s]

/-- Uniqueness of continuous non-critical lifts on `[0, t]`. -/
lemma poly_lift_unique (P : ℂ[X]) (w : ℂ) {t : ℝ} (_ht : 0 ≤ t)
    {γ₁ γ₂ : ℝ → ℂ}
    (hc₁ : ContinuousOn γ₁ (Set.Icc 0 t)) (hc₂ : ContinuousOn γ₂ (Set.Icc 0 t))
    (h0₁ : γ₁ 0 = 0) (h0₂ : γ₂ 0 = 0)
    (hP₁ : ∀ s ∈ Set.Icc 0 t, P.eval (γ₁ s) = (s : ℂ) * w)
    (hP₂ : ∀ s ∈ Set.Icc 0 t, P.eval (γ₂ s) = (s : ℂ) * w)
    (hnd₁ : ∀ s ∈ Set.Icc 0 t, (derivative P).eval (γ₁ s) ≠ 0) :
    ∀ s ∈ Set.Icc 0 t, γ₁ s = γ₂ s := by
  by_contra hne; push Not at hne
  rcases hne with ⟨s_bad, hs_bad, hbad⟩
  set S : Set ℝ := {s ∈ Set.Icc 0 t | γ₁ s ≠ γ₂ s}
  have hS_ne : S.Nonempty := ⟨s_bad, hs_bad, hbad⟩
  have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  set s₀ := sInf S
  have hs₀_ge : 0 ≤ s₀ := le_csInf hS_ne (fun s hs => hs.1.1)
  have hs₀_le : s₀ ≤ t := le_trans (csInf_le hS_bdd ⟨hs_bad, hbad⟩) hs_bad.2
  have hs₀_mem : s₀ ∈ Set.Icc 0 t := ⟨hs₀_ge, hs₀_le⟩
  have heq_s₀ : γ₁ s₀ = γ₂ s₀ := by
    by_cases h0 : s₀ = 0
    · rw [h0, h0₁, h0₂]
    · have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_ge (Ne.symm h0)
      have heq_lt : ∀ s ∈ Set.Ico 0 s₀, γ₁ s = γ₂ s := by
        intro s hs; by_contra hne_s
        have hmem_S : s ∈ S := ⟨⟨hs.1, le_trans (le_of_lt hs.2) hs₀_le⟩, hne_s⟩
        have hle : s₀ ≤ s := csInf_le hS_bdd hmem_S
        linarith [hs.2]
      have h_sub : Set.Ico 0 s₀ ⊆ Set.Icc 0 t := fun s hs => ⟨hs.1, le_trans (le_of_lt hs.2) hs₀_le⟩
      have hlim₁ : Filter.Tendsto γ₁ (nhdsWithin s₀ (Set.Ico 0 s₀)) (nhds (γ₁ s₀)) :=
        (hc₁ s₀ hs₀_mem).mono_left (nhdsWithin_mono s₀ h_sub)
      have hlim₂ : Filter.Tendsto γ₂ (nhdsWithin s₀ (Set.Ico 0 s₀)) (nhds (γ₂ s₀)) :=
        (hc₂ s₀ hs₀_mem).mono_left (nhdsWithin_mono s₀ h_sub)
      have hlim₂' : Filter.Tendsto γ₁ (nhdsWithin s₀ (Set.Ico 0 s₀)) (nhds (γ₂ s₀)) :=
        hlim₂.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun s hs => (heq_lt s hs).symm))
      have : Filter.NeBot (nhdsWithin s₀ (Set.Ico 0 s₀)) :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico (ne_of_lt hs₀_pos)]; exact ⟨le_of_lt hs₀_pos, le_rfl⟩)
      exact tendsto_nhds_unique hlim₁ hlim₂'
  obtain ⟨r, hr_pos, δ, hδ_pos, g, _, _, _, hg_left⟩ := poly_local_inv P (hnd₁ s₀ hs₀_mem)
  have hnb1 := (hc₁ s₀ hs₀_mem).preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
  have hnb2 := (hc₂ s₀ hs₀_mem).preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (by rw [← heq_s₀]; exact Metric.mem_ball_self hr_pos))
  have hnbP : (fun s => P.eval (γ₁ s)) ⁻¹' Metric.ball (P.eval (γ₁ s₀)) δ ∈ nhdsWithin s₀ (Set.Icc 0 t) :=
    (P.continuous.continuousAt.comp_continuousWithinAt (hc₁ s₀ hs₀_mem)).preimage_mem_nhdsWithin
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
  have hinter := Filter.inter_mem (Filter.inter_mem hnb1 hnb2) hnbP
  rcases Metric.mem_nhdsWithin_iff.mp hinter with ⟨ε, hε_pos, hε_sub⟩
  rcases Real.lt_sInf_add_pos hS_ne hε_pos with ⟨s₁, hs₁_S, hs₁_lt⟩
  have hs₁_ge : s₀ ≤ s₁ := csInf_le hS_bdd hs₁_S
  have hs₁_in : s₁ ∈ Metric.ball s₀ ε ∩ Set.Icc 0 t := by
    refine ⟨?_, hs₁_S.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  rcases hε_sub hs₁_in with ⟨⟨h1b, h2b⟩, hPb⟩
  have hPeq : P.eval (γ₁ s₁) = P.eval (γ₂ s₁) := by rw [hP₁ s₁ hs₁_S.1, hP₂ s₁ hs₁_S.1]
  have h2_eq := hg_left (γ₂ s₁) h2b (by rwa [← hPeq])
  have h1_eq := hg_left (γ₁ s₁) h1b hPb
  exact hs₁_S.2 (by rw [← h1_eq, ← h2_eq, hPeq])

/-- A continuous curve `γ` on `[0, t*)` with `P(γ s) = s w` converges to a unique limit `z*`
    as `s → t*⁻`, because `P⁻¹({t* w})` is finite! -/
lemma poly_radial_lift_limit (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) (w : ℂ) {t_star : ℝ}
    (ht_pos : 0 < t_star) {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Set.Ico 0 t_star))
    (hP : ∀ s ∈ Set.Ico 0 t_star, P.eval (γ s) = (s : ℂ) * w) :
    ∃ z_star : ℂ, P.eval z_star = (t_star : ℂ) * w ∧
      Filter.Tendsto γ (nhdsWithin t_star (Set.Ico 0 t_star)) (nhds z_star) := by
  classical
  -- Step 1: Coercivity gives a compact ball containing γ([0, t_star))
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_sublevel_bounded P hdeg (t_star * ‖w‖)
  have hγ_bdd : ∀ s ∈ Set.Ico 0 t_star, γ s ∈ Metric.closedBall (0 : ℂ) R := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    apply hR_bound
    rw [hP s hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_right (le_of_lt hs.2) (norm_nonneg w)
  -- Step 2: Compactness yields at least one cluster point z_star with P(z_star) = t_star * w
  let seq : ℕ → ℝ := fun k => t_star * (1 - 1 / ((k + 2 : ℕ) : ℝ))
  have hseq_in : ∀ k : ℕ, seq k ∈ Set.Ico 0 t_star := by
    intro k; dsimp [seq]
    have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
    have h1 : 0 < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
    have h2 : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
    constructor <;> nlinarith
  have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds t_star) := by
    have hinv : Filter.Tendsto (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hk1 : 1 / ε < ((k + 2 : ℕ) : ℝ) := by
        have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; linarith
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hk1
      linarith
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul t_star
    simpa [seq] using h
  obtain ⟨z_star, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) R).tendsto_subseq (fun k => hγ_bdd (seq k) (hseq_in k))
  have hz_eq : P.eval z_star = (t_star : ℂ) * w := by
    have h1 : Filter.Tendsto (fun k => P.eval (γ (seq (φ k)))) Filter.atTop (nhds (P.eval z_star)) :=
      (P.continuous.tendsto z_star).comp hφ_lim
    have h2 : Filter.Tendsto (fun k => ((seq (φ k) : ℝ) : ℂ) * w) Filter.atTop (nhds ((t_star : ℂ) * w)) :=
      ((Complex.continuous_ofReal.tendsto t_star).comp (hseq_lim.comp hφ_mono.tendsto_atTop)).mul_const w
    have heq : (fun k => P.eval (γ (seq (φ k)))) = (fun k => ((seq (φ k) : ℝ) : ℂ) * w) := by
      ext k; exact hP (seq (φ k)) (hseq_in (φ k))
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨z_star, hz_eq, ?_⟩
  -- Step 3: Because F = (P - C(t_star * w)).roots.toFinset is FINITE, γ(s) → z_star!
  set Q : ℂ[X] := P - C ((t_star : ℂ) * w)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hPeq : P = C ((t_star : ℂ) * w) := sub_eq_zero.mp h0
    have := congrArg Polynomial.natDegree hPeq
    rw [Polynomial.natDegree_C] at this; omega
  set F : Finset ℂ := Q.roots.toFinset
  have hz_mem_F : z_star ∈ F := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
    simp [Q, hz_eq]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε_pos
  -- Shrink ε so that ball z_star ε is disjoint from all OTHER points in F!
  set F_other : Finset ℂ := F.erase z_star
  set ε' : ℝ :=
    if hne : F_other.Nonempty then
      min (ε / 2) ((F_other.inf' hne (fun p => dist z_star p)) / 3)
    else ε / 2
  have hε'_pos : 0 < ε' := by
    dsimp [ε']
    split_ifs with hne
    · apply lt_min (by linarith)
      apply div_pos _ (by norm_num)
      rw [Finset.lt_inf'_iff]
      intro p hp
      exact dist_pos.mpr (Ne.symm (Finset.mem_erase.mp hp).1)
    · linarith
  have hε'_le : ε' ≤ ε / 2 := by
    dsimp [ε']; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hsep : ∀ p ∈ F_other, 2 * ε' < dist z_star p := by
    intro p hp
    have hne : F_other.Nonempty := ⟨p, hp⟩
    have hle : ε' ≤ (F_other.inf' hne (fun q => dist z_star q)) / 3 := by
      dsimp [ε']; rw [dite_eq_left hne]; exact min_le_right _ _
    have hinf : F_other.inf' hne (fun q => dist z_star q) ≤ dist z_star p :=
      Finset.inf'_le (fun q => dist z_star q) hp
    linarith
  -- Compact set K_out = closedBall 0 R \ ⋃_{p ∈ F} ball p ε' has no root of Q, so min ‖Q‖ > 0!
  set U_balls : Set ℂ := ⋃ p ∈ F, Metric.ball p ε'
  have hU_open : IsOpen U_balls := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
  set K_out : Set ℂ := Metric.closedBall (0 : ℂ) R \ U_balls
  have hK_comp : IsCompact K_out := (isCompact_closedBall (0 : ℂ) R).diff hU_open
  have hη : ∃ η > 0, ∀ z ∈ K_out, η ≤ ‖P.eval z - (t_star : ℂ) * w‖ := by
    by_cases hne : K_out.Nonempty
    · obtain ⟨z_min, hz_min, hmin⟩ := hK_comp.exists_isMinOn hne
        (P.continuous.sub continuous_const).norm.continuousOn
      have hpos : 0 < ‖P.eval z_min - (t_star : ℂ) * w‖ := by
        apply norm_pos_iff.mpr; intro h0
        have hmem_F : z_min ∈ F := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
          simpa [Q] using h0
        exact hz_min.2 (Set.mem_biUnion hmem_F (Metric.mem_ball_self hε'_pos))
      exact ⟨‖P.eval z_min - (t_star : ℂ) * w‖, hpos, fun z hz => hmin hz⟩
    · refine ⟨1, one_pos, fun z hz => absurd ⟨z, hz⟩ hne⟩
  rcases hη with ⟨η, hη_pos, hη_lb⟩
  -- Choose δ > 0 so that for s ∈ (t_star - δ, t_star), ‖(s - t_star) * w‖ < η, hence γ(s) ∈ U_balls!
  set δ₁ : ℝ := min (t_star / 2) (η / (‖w‖ + 1))
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (div_pos hη_pos (by positivity))
  -- Pick k₀ large enough that seq(φ k₀) > t_star - δ₁ AND dist(γ(seq(φ k₀)), z_star) < ε'!
  have hev1 : ∀ᶠ k in Filter.atTop, t_star - δ₁ < seq (φ k) :=
    (hseq_lim.comp hφ_mono.tendsto_atTop).eventually (Ioi_mem_nhds (by linarith))
  have hev2 : ∀ᶠ k in Filter.atTop, dist (γ (seq (φ k))) z_star < ε' :=
    (Metric.tendsto_nhds.mp hφ_lim) ε' hε'_pos
  rcases (hev1.and hev2).exists with ⟨k₀, hs₀_gt, hγ₀_near⟩
  set s₀ := seq (φ k₀)
  have hs₀_lt : s₀ < t_star := (hseq_in (φ k₀)).2
  -- Show for ALL s ∈ [s₀, t_star), dist (γ s) z_star < ε' (hence < ε)!
  refine ⟨t_star - s₀, by linarith, fun s hs_Ico hs_dist => ?_⟩
  have hs_ge : s₀ ≤ s := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_Ico.2)] at hs_dist; linarith
  -- If dist (γ s) z_star ≥ ε', IVT on [s₀, s] gives s₁ with dist (γ s₁) z_star = ε', contradicting γ s₁ ∈ U_balls!
  by_contra hfar; push Not at hfar
  have hge_ε' : ε' ≤ dist (γ s) z_star := by linarith
  have hcont_sub : ContinuousOn γ (Set.Icc s₀ s) :=
    hcont.mono (fun τ hτ => ⟨le_trans (hseq_in (φ k₀)).1 hτ.1, lt_of_le_of_lt hτ.2 hs_Ico.2⟩)
  have hcont_d : ContinuousOn (fun τ => dist (γ τ) z_star) (Set.Icc s₀ s) :=
    (continuous_id.dist continuous_const).comp_continuousOn hcont_sub
  have hmem_Icc : ε' ∈ Set.Icc (dist (γ s₀) z_star) (dist (γ s) z_star) := ⟨le_of_lt hγ₀_near, hge_ε'⟩
  obtain ⟨s₁, hs₁_Icc, hs₁_dist⟩ := intermediate_value_Icc hs_ge hcont_d hmem_Icc
  have hs₁_Ico : s₁ ∈ Set.Ico 0 t_star := ⟨le_trans (hseq_in (φ k₀)).1 hs₁_Icc.1, lt_of_le_of_lt hs₁_Icc.2 hs_Ico.2⟩
  -- γ s₁ cannot be in U_balls!
  have hnot_U : γ s₁ ∉ U_balls := by
    intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨p, hpF, hpball⟩
    rw [Metric.mem_ball] at hpball
    by_cases hpz : p = z_star
    · subst hpz; linarith
    · have hp_other : p ∈ F_other := Finset.mem_erase.mpr ⟨hpz, hpF⟩
      have htri : dist z_star p ≤ dist z_star (γ s₁) + dist (γ s₁) p := dist_triangle _ _ _
      rw [dist_comm z_star (γ s₁)] at htri
      linarith [hsep p hp_other]
  have hK_mem : γ s₁ ∈ K_out := ⟨hγ_bdd s₁ hs₁_Ico, hnot_U⟩
  have hge_η := hη_lb (γ s₁) hK_mem
  rw [hP s₁ hs₁_Ico, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonpos (sub_nonpos.mpr (le_of_lt hs₁_Ico.2))] at hge_η
  have hlt_δ₁ : -(s₁ - t_star) < δ₁ := by linarith [hs₁_Icc.1, hs₀_gt]
  have hδ₁_le : δ₁ ≤ η / (‖w‖ + 1) := min_le_right _ _
  have hlt_η : -(s₁ - t_star) * ‖w‖ < η := by
    have h1 : -(s₁ - t_star) * ‖w‖ ≤ -(s₁ - t_star) * (‖w‖ + 1) := by nlinarith [hs₁_Ico.2]
    have h2 : -(s₁ - t_star) * (‖w‖ + 1) < (η / (‖w‖ + 1)) * (‖w‖ + 1) :=
      mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt_δ₁ hδ₁_le) (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  linarith

/-- Derivative of a continuous right-inverse `g` of `P` at a non-critical point. -/
lemma hasDerivAt_of_rightInverse (P : ℂ[X]) {g : ℂ → ℂ} {w₀ : ℂ}
    (hg_cont : ContinuousAt g w₀)
    (hright : ∀ᶠ w in nhds w₀, P.eval (g w) = w)
    (hnd : (derivative P).eval (g w₀) ≠ 0) :
    HasDerivAt g (((derivative P).eval (g w₀))⁻¹) w₀ := by
  have hP := P.hasDerivAt (g w₀)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hP
  have hg_self : P.eval (g w₀) = w₀ := hright.self_of_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim_P : Filter.Tendsto (fun w => slope (fun z => P.eval z) (g w₀) (g w))
      (nhdsWithin w₀ {w₀}ᶜ) (nhds ((derivative P).eval (g w₀))) := by
    have hne : ∀ᶠ w in nhdsWithin w₀ {w₀}ᶜ, g w ≠ g w₀ := by
      have h1 : ∀ᶠ w in nhdsWithin w₀ {w₀}ᶜ, P.eval (g w) = w :=
        hright.filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ w in nhdsWithin w₀ {w₀}ᶜ, w ≠ w₀ := self_mem_nhdsWithin
      filter_upwards [h1, h2] with w hw1 hw2 heq
      exact hw2 (by rw [← hw1, heq, hg_self])
    have htend : Filter.Tendsto g (nhdsWithin w₀ {w₀}ᶜ) (nhdsWithin (g w₀) {g w₀}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hg_cont.mono_left nhdsWithin_le_nhds, hne⟩
    exact hslope.comp htend
  have hinv := hlim_P.inv₀ hnd
  refine hinv.congr' ?_
  have h1 : ∀ᶠ w in nhdsWithin w₀ {w₀}ᶜ, P.eval (g w) = w :=
    hright.filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ w in nhdsWithin w₀ {w₀}ᶜ, w ≠ w₀ := self_mem_nhdsWithin
  filter_upwards [h1, h2] with w hw1 hw2
  simp only [slope_def_field, hw1, hg_self, inv_div]

/-! ### Section 2: Theorem A — Existence of Continuous Maximal Radial Lift to a Critical Point -/

/-- **THEOREM A (`exists_radial_lift_to_crit`)**:
    For EVERY polynomial `P : ℂ[X]` of degree `≥ 2` with `P(0) = 0` and `P'(0) = 1`,
    there exist a critical point `ζ_* ≠ 0` (`(derivative P).eval ζ_* = 0`) and a continuous curve
    `γ : ℝ → ℂ` on `[0, 1]` such that:
    - `γ 0 = 0`, `γ 1 = ζ_*`,
    - `∀ s ∈ Set.Icc (0 : ℝ) 1, P.eval (γ s) = (s : ℂ) * P.eval ζ_*`! -/
theorem exists_radial_lift_to_crit (P : ℂ[X]) (hdeg : 2 ≤ P.natDegree)
    (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    ∃ ζ_star : ℂ, ζ_star ≠ 0 ∧ (derivative P).eval ζ_star = 0 ∧
      ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
        γ 0 = 0 ∧ γ 1 = ζ_star ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, P.eval (γ s) = (s : ℂ) * P.eval ζ_star := by
  by_contra hno
  -- Step 1: Under `hno`, EVERY w ∈ ℂ admits a full non-critical radial lift γ : [0, 1] → ℂ!
  have hex_lift : ∀ w : ℂ, ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧ γ 0 = 0 ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, P.eval (γ s) = (s : ℂ) * w ∧ (derivative P).eval (γ s) ≠ 0 := by
    intro w
    set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 t) ∧
      γ 0 = 0 ∧ ∀ s ∈ Set.Icc 0 t, P.eval (γ s) = (s : ℂ) * w ∧ (derivative P).eval (γ s) ≠ 0}
    have h0_S : (0 : ℝ) ∈ S := by
      refine ⟨⟨le_rfl, zero_le_one⟩, fun _ => 0, continuousOn_const, rfl, fun s hs => ?_⟩
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0; simp [hP0, hP'0]
    have hS_ne : S.Nonempty := ⟨0, h0_S⟩
    have hS_bdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
    -- Extension helper: if t ∈ S and t < 1, then ∃ t' > t, t' ∈ S!
    have hextend : ∀ t ∈ S, t < 1 → ∃ t' ∈ S, t < t' := by
      intro t ht ht1
      rcases ht with ⟨ht_Icc, γ, hγ_cont, hγ0, hγ_spec⟩
      obtain ⟨r, hr_pos, δ, hδ_pos, g, hg_self, hg_cont, hg_props, _⟩ :=
        poly_local_inv P (hγ_spec t ⟨ht_Icc.1, le_rfl⟩).2
      have hnd_cont : ContinuousAt (fun z => (derivative P).eval z) (γ t) :=
        (derivative P).continuous.continuousAt
      have hnd_nb := hnd_cont.eventually_ne (hγ_spec t ⟨ht_Icc.1, le_rfl⟩).2
      rcases Metric.eventually_nhds_iff.mp hnd_nb with ⟨r_nd, hr_nd_pos, hr_nd⟩
      have hg_at : ContinuousAt g (P.eval (γ t)) :=
        hg_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
      have hg_near := hg_at.eventually (Metric.isOpen_ball.mem_nhds (by rw [hg_self]; exact Metric.mem_ball_self hr_nd_pos))
      rcases Metric.eventually_nhds_iff.mp hg_near with ⟨δ_nd, hδ_nd_pos, hδ_nd⟩
      set δ' := min δ δ_nd
      have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ_nd_pos
      set η := min (1 - t) (δ' / (2 * (‖w‖ + 1)))
      have hη_pos : 0 < η := lt_min (by linarith) (div_pos hδ'_pos (by positivity))
      set t' := t + η
      have ht'_le1 : t' ≤ 1 := by dsimp [t', η]; linarith [min_le_left (1 - t) (δ' / (2 * (‖w‖ + 1)))]
      have hseg_in : ∀ s ∈ Set.Icc t t', (s : ℂ) * w ∈ Metric.ball (P.eval (γ t)) δ' := by
        intro s hs
        rw [Metric.mem_ball, dist_eq_norm, (hγ_spec t ⟨ht_Icc.1, le_rfl⟩).1, ← sub_mul, norm_mul,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
        have hst : s - t ≤ η := by
          apply sub_le_iff_le_add.mpr
          rw [add_comm]
          exact hs.2
        have h1 : s - t ≤ δ' / (2 * (‖w‖ + 1)) :=
          hst.trans (min_le_right _ _)
        have h2 : (s - t) * ‖w‖ ≤ (δ' / (2 * (‖w‖ + 1))) * (‖w‖ + 1) :=
          mul_le_mul h1 (by linarith) (norm_nonneg w) (by positivity)
        have h3 : (δ' / (2 * (‖w‖ + 1))) * (‖w‖ + 1) = δ' / 2 := by field_simp [show (‖w‖ + 1 : ℝ) ≠ 0 by positivity]
        linarith
      let γ' : ℝ → ℂ := fun s => if s ≤ t then γ s else g ((s : ℂ) * w)
      have hγ'_eq_t : g ((t : ℂ) * w) = γ t := by rw [← (hγ_spec t ⟨ht_Icc.1, le_rfl⟩).1, hg_self]
      have hγ'_cont : ContinuousOn γ' (Set.Icc 0 t') := by
        have h1 : ContinuousOn γ' (Set.Icc 0 t) :=
          hγ_cont.congr (fun s hs => by simp [γ', hs.2])
        have h2 : ContinuousOn γ' (Set.Icc t t') := by
          have hcomp : ContinuousOn (fun s : ℝ => g ((s : ℂ) * w)) (Set.Icc t t') :=
            (hg_cont.mono (Metric.ball_subset_ball (min_le_left _ _))).comp
              (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
              (fun s hs => hseg_in s hs)
          refine hcomp.congr (fun s hs => ?_)
          by_cases hst : s ≤ t
          · have hEq : s = t := le_antisymm hst hs.1
            subst hEq; simp [γ', hγ'_eq_t]
          · simp [γ', hst]
        have hunion : Set.Icc (0 : ℝ) t' = Set.Icc 0 t ∪ Set.Icc t t' :=
          (Set.Icc_union_Icc_eq_Icc ht_Icc.1 (by linarith)).symm
        rw [hunion]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      refine ⟨t', ⟨⟨by linarith [ht_Icc.1], ht'_le1⟩, γ', hγ'_cont, ?_, ?_⟩, by linarith⟩
      · simp [γ', ht_Icc.1, hγ0]
      · intro s hs
        by_cases hst : s ≤ t
        · simp only [γ', ite_eq_left hst]; exact hγ_spec s ⟨hs.1, hst⟩
        · simp only [γ', ite_eq_right hst]
          have hst' : s ∈ Set.Icc t t' := ⟨le_of_not_ge hst, hs.2⟩
          have hball := hseg_in s hst'
          refine ⟨(hg_props _ (Metric.ball_subset_ball (min_le_left _ _) hball)).2, ?_⟩
          exact hr_nd (hδ_nd (Metric.ball_subset_ball (min_le_right _ _) hball))
    -- Now let t_star = sSup S ∈ (0, 1] and show t_star ∈ S!
    set t_star := sSup S
    have ht_star_pos : 0 < t_star := by
      rcases hextend 0 h0_S zero_lt_one with ⟨t', ht', ht'0⟩
      exact lt_of_lt_of_le ht'0 (le_csSup hS_bdd ht')
    have ht_star_le1 : t_star ≤ 1 := csSup_le hS_ne (fun t ht => ht.1.2)
    -- Glue the unique lifts on [0, t) for t < t_star into a single continuous lift γ_open on [0, t_star)!
    have hex_lt : ∀ s ∈ Set.Ico 0 t_star, ∃ t ∈ S, s < t := by
      intro s hs
      rcases exists_lt_of_lt_csSup hS_ne hs.2 with ⟨t, htS, hst⟩
      exact ⟨t, htS, hst⟩
    classical
    let γ_open : ℝ → ℂ := fun s =>
      if hs : s ∈ Set.Ico 0 t_star then
        let t := (hex_lt s hs).choose
        let ht := (hex_lt s hs).choose_spec
        ht.1.2.choose s
      else 0
    have hγ_open_agree : ∀ t ∈ S, ∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 t) → γ 0 = 0 →
        (∀ s ∈ Set.Icc 0 t, P.eval (γ s) = (s : ℂ) * w ∧ (derivative P).eval (γ s) ≠ 0) →
        ∀ s ∈ Set.Ico 0 (min t t_star), γ_open s = γ s := by
      intro t htS γ hγc hγ0 hγs s hs
      have hs_Ico : s ∈ Set.Ico 0 t_star := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
      have hs_t : s ≤ t := le_of_lt (lt_of_lt_of_le hs.2 (min_le_left _ _))
      simp only [γ_open, dite_eq_left hs_Ico]
      set t₁ := (hex_lt s hs_Ico).choose
      have ht₁ := (hex_lt s hs_Ico).choose_spec
      set γ₁ := ht₁.1.2.choose
      have hγ₁ := ht₁.1.2.choose_spec
      set tmin := min t t₁
      have hs_min : s ∈ Set.Icc 0 tmin := ⟨hs.1, le_min hs_t (le_of_lt ht₁.2)⟩
      exact poly_lift_unique P w (le_min htS.1.1 ht₁.1.1.1)
        (hγ₁.1.mono (Set.Icc_subset_Icc_right (min_le_right _ _)))
        (hγc.mono (Set.Icc_subset_Icc_right (min_le_left _ _)))
        hγ₁.2.1 hγ0
        (fun τ hτ => (hγ₁.2.2 τ ⟨hτ.1, le_trans hτ.2 (min_le_right _ _)⟩).1)
        (fun τ hτ => (hγs τ ⟨hτ.1, le_trans hτ.2 (min_le_left _ _)⟩).1)
        (fun τ hτ => (hγ₁.2.2 τ ⟨hτ.1, le_trans hτ.2 (min_le_right _ _)⟩).2)
        s hs_min
    have hγ_open_cont : ContinuousOn γ_open (Set.Ico 0 t_star) := by
      intro s hs
      rcases hex_lt s hs with ⟨t, htS, hst⟩
      rcases htS.2 with ⟨γ, hγc, hγ0, hγs⟩
      have hmin : s < min t t_star := lt_min hst hs.2
      have hmem : Set.Ico 0 (min t t_star) ∈ nhdsWithin s (Set.Ico 0 t_star) := by
        have hopen : IsOpen (Set.Iio (min t t_star)) := isOpen_Iio
        have hnb := hopen.mem_nhds hmin
        filter_upwards [nhdsWithin_le_nhds hnb, self_mem_nhdsWithin] with τ hτ1 hτ2
        exact ⟨hτ2.1, hτ1⟩
      have hcongr : γ_open =ᶠ[nhdsWithin s (Set.Ico 0 t_star)] γ :=
        Filter.eventuallyEq_of_mem hmem (fun τ hτ => hγ_open_agree t htS γ hγc hγ0 hγs τ hτ)
      have hγ_at : ContinuousWithinAt γ (Set.Ico 0 t_star) s := by
        have h1 : ContinuousWithinAt γ (Set.Ico 0 (min t t_star)) s :=
          (hγc s ⟨hs.1, le_of_lt hst⟩).mono (fun τ hτ => ⟨hτ.1, le_of_lt (lt_of_lt_of_le hτ.2 (min_le_left _ _))⟩)
        exact h1.mono_of_mem_nhdsWithin hmem
      exact hγ_at.congr_of_eventuallyEq hcongr (hγ_open_agree t htS γ hγc hγ0 hγs s ⟨hs.1, hmin⟩)
    have hγ_open_0 : γ_open 0 = 0 := by
      rcases hex_lt 0 ⟨le_rfl, ht_star_pos⟩ with ⟨t, htS, ht0⟩
      rcases htS.2 with ⟨γ, hγc, hγ0, hγs⟩
      rw [hγ_open_agree t htS γ hγc hγ0 hγs 0 ⟨le_rfl, lt_min ht0 ht_star_pos⟩, hγ0]
    have hγ_open_spec : ∀ s ∈ Set.Ico 0 t_star,
        P.eval (γ_open s) = (s : ℂ) * w ∧ (derivative P).eval (γ_open s) ≠ 0 := by
      intro s hs
      rcases hex_lt s hs with ⟨t, htS, hst⟩
      rcases htS.2 with ⟨γ, hγc, hγ0, hγs⟩
      rw [hγ_open_agree t htS γ hγc hγ0 hγs s ⟨hs.1, lt_min hst hs.2⟩]
      exact hγs s ⟨hs.1, le_of_lt hst⟩
    -- Take the unique limit z_star = lim_{s → t_star⁻} γ_open s!
    obtain ⟨z_star, hz_P, hz_lim⟩ := poly_radial_lift_limit P (by omega) w ht_star_pos
      hγ_open_cont (fun s hs => (hγ_open_spec s hs).1)
    -- Define the closed lift γ_cl on [0, t_star]
    let γ_cl : ℝ → ℂ := fun s => if s < t_star then γ_open s else z_star
    have hγ_cl_cont : ContinuousOn γ_cl (Set.Icc 0 t_star) := by
      intro s hs
      by_cases hlt : s < t_star
      · have hmem : Set.Ico 0 t_star ∈ nhdsWithin s (Set.Icc 0 t_star) := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt), self_mem_nhdsWithin] with τ h1 h2
          exact ⟨h2.1, h1⟩
        have h1 : ContinuousWithinAt γ_open (Set.Ico 0 t_star) s := hγ_open_cont s ⟨hs.1, hlt⟩
        have h2 : ContinuousWithinAt γ_open (Set.Icc 0 t_star) s := h1.mono_of_mem_nhdsWithin hmem
        exact h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem (fun τ hτ => by simp [γ_cl, hτ.2]))
          (by simp [γ_cl, hlt])
      · have hEq : s = t_star := le_antisymm hs.2 (le_of_not_gt hlt)
        subst hEq
        rw [ContinuousWithinAt, show γ_cl t_star = z_star by simp [γ_cl]]
        rw [Metric.tendsto_nhdsWithin_nhds] at hz_lim ⊢
        intro ε hε
        rcases hz_lim ε hε with ⟨δ, hδ, hlim_δ⟩
        refine ⟨δ, hδ, fun τ hτ hdist => ?_⟩
        by_cases hτ_lt : τ < t_star
        · simp only [γ_cl, ite_eq_left hτ_lt]; exact hlim_δ ⟨hτ.1, hτ_lt⟩ hdist
        · have hτ_eq : τ = t_star := le_antisymm hτ.2 (le_of_not_gt hτ_lt)
          subst hτ_eq; simp [γ_cl, hε]
    -- Show P'(z_star) ≠ 0 (otherwise rescaling γ_cl gives a radial lift to critical point z_star, contradicting hno!)
    have hz_nd : (derivative P).eval z_star ≠ 0 := by
      intro hcrit
      have hz_ne0 : z_star ≠ 0 := by intro h0; rw [h0, hP'0] at hcrit; exact one_ne_zero hcrit
      let γ_res : ℝ → ℂ := fun s => γ_cl (s * t_star)
      have hres_cont : ContinuousOn γ_res (Set.Icc (0 : ℝ) 1) :=
        hγ_cl_cont.comp (continuous_id.mul continuous_const).continuousOn
          (fun s hs => ⟨mul_nonneg hs.1 (le_of_lt ht_star_pos), by nlinarith [hs.2]⟩)
      refine hno ⟨z_star, hz_ne0, hcrit, γ_res, hres_cont, ?_, ?_, ?_⟩
      · simp [γ_res, γ_cl, ht_star_pos, hγ_open_0]
      · simp [γ_res, γ_cl]
      · intro s hs
        by_cases hs1 : s < 1
        · have hlt : s * t_star < t_star := by nlinarith
          simp only [γ_res, γ_cl, ite_eq_left hlt]
          rw [(hγ_open_spec (s * t_star) ⟨mul_nonneg hs.1 (le_of_lt ht_star_pos), hlt⟩).1, hz_P]
          push_cast; ring
        · have hEq : s = 1 := le_antisymm hs.2 (le_of_not_gt hs1)
          subst hEq; simp [γ_res, γ_cl]
    have ht_star_S : t_star ∈ S := by
      refine ⟨⟨le_of_lt ht_star_pos, ht_star_le1⟩, γ_cl, hγ_cl_cont, ?_, ?_⟩
      · simp [γ_cl, ht_star_pos, hγ_open_0]
      · intro s hs
        by_cases hlt : s < t_star
        · simp only [γ_cl, ite_eq_left hlt]; exact hγ_open_spec s ⟨hs.1, hlt⟩
        · have hEq : s = t_star := le_antisymm hs.2 (le_of_not_gt hlt)
          subst hEq; simp [γ_cl, hz_P, hz_nd]
    -- Since t_star ∈ S, if t_star < 1 then hextend contradicts t_star = sSup S!
    have ht_star_eq1 : t_star = 1 := by
      by_contra hne
      rcases hextend t_star ht_star_S (lt_of_le_of_ne ht_star_le1 hne) with ⟨t', ht'S, ht'gt⟩
      have hle : t' ≤ t_star := le_csSup hS_bdd ht'S
      linarith
    rw [ht_star_eq1] at ht_star_S
    exact ht_star_S.2
  -- Step 2: Since deg P ≥ 2, P = X * Q with deg Q ≥ 1, so ∃ M₀ > 0 such that ‖P z‖ < 2 M₀ → ‖z‖ ≤ M₀!
  have hXdvd : X ∣ P := Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hP0)
  rcases hXdvd with ⟨Q, hPQ⟩
  have hQne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hPQ; rw [hPQ] at hdeg; simp at hdeg
  have hQdeg : 0 < Q.degree := by
    have h1 : P.natDegree = 1 + Q.natDegree := by
      rw [hPQ, Polynomial.natDegree_mul X_ne_zero hQne, Polynomial.natDegree_X]
    rw [Polynomial.degree_eq_natDegree hQne]; exact_mod_cast (show 0 < Q.natDegree by omega)
  have hQlim : Filter.Tendsto (fun z : ℂ => ‖Q.eval z‖) (Filter.cocompact ℂ) Filter.atTop :=
    Polynomial.tendsto_norm_atTop Q hQdeg (tendsto_norm_cocompact_atTop (E := ℂ))
  rcases (Filter.hasBasis_cocompact.eventually_iff).mp (hQlim.eventually (Filter.eventually_ge_atTop (2 : ℝ))) with
    ⟨s_c, hs_comp, hs_out⟩
  rcases hs_comp.isBounded.subset_closedBall (0 : ℂ) with ⟨R0, hR0⟩
  set M₀ : ℝ := max R0 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_right R0 1)
  set L_max : ℝ := 2 * M₀
  have hL_pos : 0 < L_max := by dsimp [L_max]; linarith
  have hPre : ∀ z : ℂ, ‖P.eval z‖ < L_max → ‖z‖ ≤ M₀ := by
    intro z hPz; by_contra hgt; push Not at hgt
    have hnot : z ∉ s_c := fun hzs => by
      have h1 := hR0 hzs; rw [Metric.mem_closedBall, dist_zero_right] at h1
      linarith [le_max_left R0 1]
    have hQz : 2 ≤ ‖Q.eval z‖ := hs_out hnot
    have hPeq : ‖P.eval z‖ = ‖z‖ * ‖Q.eval z‖ := by rw [hPQ, eval_mul, eval_X, norm_mul]
    rw [hPeq] at hPz; nlinarith [norm_nonneg z]
  -- Step 3: Define g(w) = γ_w(1) on Metric.ball 0 L_max, show continuity via Taylor/IVT, and hit Cauchy contradiction!
  classical
  let g : ℂ → ℂ := fun w => (hex_lift w).choose 1
  have hg_props : ∀ w ∈ Metric.ball (0 : ℂ) L_max,
      P.eval (g w) = w ∧ (derivative P).eval (g w) ≠ 0 ∧ ‖g w‖ ≤ M₀ := by
    intro w hw
    have hspec := (hex_lift w).choose_spec
    have h1 := hspec.2.2 1 ⟨zero_le_one, le_rfl⟩
    simp only [Complex.ofReal_one, one_mul] at h1
    refine ⟨h1.1, h1.2, hPre (g w) ?_⟩
    rw [h1.1]; simpa [Metric.mem_ball, dist_zero_right] using hw
  have hg0 : g 0 = 0 := by
    have hspec := (hex_lift 0).choose_spec
    exact (poly_lift_unique P 0 zero_le_one hspec.1 continuousOn_const hspec.2.1 rfl
      (fun s hs => (hspec.2.2 s hs).1) (fun s _ => by simp [hP0])
      (fun s hs => (hspec.2.2 s hs).2) 1 ⟨zero_le_one, le_rfl⟩)
  -- Continuous on Metric.ball 0 L_max using quadratic Taylor lower bound along γ_{w₀}([0,1])!
  have hP''_bound : ∃ B > 0, ∀ z ∈ Metric.closedBall (0 : ℂ) (M₀ + 1),
      ‖(derivative (derivative P)).eval z‖ ≤ B := by
    obtain ⟨z_m, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) (M₀ + 1)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by linarith)⟩ (derivative (derivative P)).continuous.norm.continuousOn
    refine ⟨‖(derivative (derivative P)).eval z_m‖ + 1, by positivity, fun z hz => ?_⟩
    have hle : ‖(derivative (derivative P)).eval z‖ ≤ ‖(derivative (derivative P)).eval z_m‖ := hmax hz
    linarith
  rcases hP''_bound with ⟨B, hB_pos, hB⟩
  have hP_taylor : ∀ z₀ z₁ : ℂ, ‖z₀‖ ≤ M₀ → ‖z₁ - z₀‖ ≤ 1 →
      ‖P.eval z₁ - P.eval z₀ - (derivative P).eval z₀ * (z₁ - z₀)‖ ≤ B * ‖z₁ - z₀‖ ^ 2 := by
    intro z₀ z₁ hz₀ hd
    let h : ℂ → ℂ := fun z => P.eval z - (derivative P).eval z₀ * z
    have hseg_sub : ∀ z ∈ segment ℝ z₀ z₁, z ∈ Metric.closedBall (0 : ℂ) (M₀ + 1) := by
      intro z hz
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have heq : a • z₀ + b • z₁ = z₀ + b • (z₁ - z₀) := by
        have ha_eq : a = 1 - b := by linarith
        subst ha_eq; rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      calc ‖z₀ + b • (z₁ - z₀)‖ ≤ ‖z₀‖ + ‖b • (z₁ - z₀)‖ := norm_add_le _ _
        _ = ‖z₀‖ + b * ‖z₁ - z₀‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
        _ ≤ M₀ + 1 * 1 := by nlinarith
        _ = M₀ + 1 := by ring
    have hP'_lip : ∀ z ∈ segment ℝ z₀ z₁, ‖(derivative P).eval z - (derivative P).eval z₀‖ ≤ B * ‖z₁ - z₀‖ := by
      intro z hz
      have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) (M₀ + 1)) := convex_closedBall 0 (M₀ + 1)
      have hz0_in : z₀ ∈ Metric.closedBall (0 : ℂ) (M₀ + 1) := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hbd := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun w => (derivative P).eval w) (f' := fun w => (derivative (derivative P)).eval w)
        (fun w _ => ((derivative P).hasDerivAt w).hasDerivWithinAt)
        (fun w hw => hB w hw) hz0_in (hseg_sub z hz)
      have hdist_le : ‖z - z₀‖ ≤ ‖z₁ - z₀‖ := by
        rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
        have heq : a • z₀ + b • z₁ - z₀ = b • (z₁ - z₀) := by
          have : a = 1 - b := by linarith
          subst this; rw [sub_smul, one_smul, smul_sub]; ring
        rw [heq, norm_smul, Real.norm_of_nonneg hb]
        nlinarith [norm_nonneg (z₁ - z₀)]
      exact le_trans hbd (mul_le_mul_of_nonneg_left hdist_le (le_of_lt hB_pos))
    have hh_deriv_within : ∀ z ∈ segment ℝ z₀ z₁,
        HasDerivWithinAt h ((derivative P).eval z - (derivative P).eval z₀) (segment ℝ z₀ z₁) z := fun z _ => by
      have hd1 : HasDerivAt h ((derivative P).eval z - (derivative P).eval z₀) z := by
        have h1 : HasDerivAt (fun y : ℂ => P.eval y) ((derivative P).eval z) z := P.hasDerivAt z
        have h2 : HasDerivAt (fun y : ℂ => (derivative P).eval z₀ * y) ((derivative P).eval z₀) z := by
          simpa using (hasDerivAt_id z).const_mul ((derivative P).eval z₀)
        exact h1.sub h2
      exact hd1.hasDerivWithinAt
    have hmv := (convex_segment z₀ z₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      hh_deriv_within hP'_lip (left_mem_segment ℝ z₀ z₁) (right_mem_segment ℝ z₀ z₁)
    have hEq : h z₁ - h z₀ = P.eval z₁ - P.eval z₀ - (derivative P).eval z₀ * (z₁ - z₀) := by dsimp [h]; ring
    rw [hEq] at hmv
    calc ‖P.eval z₁ - P.eval z₀ - (derivative P).eval z₀ * (z₁ - z₀)‖
        ≤ (B * ‖z₁ - z₀‖) * ‖z₁ - z₀‖ := hmv
      _ = B * ‖z₁ - z₀‖ ^ 2 := by ring
  have hg_cont : ∀ w₀ ∈ Metric.ball (0 : ℂ) L_max, ContinuousAt g w₀ := by
    intro w₀ hw₀
    set γ₀ := (hex_lift w₀).choose
    have h0spec := (hex_lift w₀).choose_spec
    have h0_bdd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ₀ s‖ ≤ M₀ := by
      intro s hs; apply hPre
      rw [(h0spec.2.2 s hs).1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have hw0_lt : ‖w₀‖ < L_max := by simpa [Metric.mem_ball, dist_zero_right] using hw₀
      nlinarith [hs.2, norm_nonneg w₀]
    -- Positive minimum c of ‖P'(γ₀ s)‖ on [0, 1]
    obtain ⟨s_min, hs_min, hc_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
      ((derivative P).continuous.norm.comp_continuousOn h0spec.1)
    set c : ℝ := ‖(derivative P).eval (γ₀ s_min)‖
    have hc_pos : 0 < c := norm_pos_iff.mpr (h0spec.2.2 s_min hs_min).2
    set ρ : ℝ := min 1 (c / (2 * B))
    have hρ_pos : 0 < ρ := lt_min one_pos (div_pos hc_pos (by positivity))
    rw [Metric.continuousAt_iff]
    intro ε hε_pos
    refine ⟨min (min ((c / 4) * ρ) ((c / 2) * ε)) (L_max - ‖w₀‖), ?_, ?_⟩
    · have hw0_lt : ‖w₀‖ < L_max := by simpa [Metric.mem_ball, dist_zero_right] using hw₀
      exact lt_min (lt_min (by positivity) (by positivity)) (by linarith)
    · intro w hw_dist
      rw [dist_eq_norm] at hw_dist
      have hw_small : ‖w - w₀‖ < (c / 4) * ρ := lt_of_lt_of_le hw_dist (le_trans (min_le_left _ _) (min_le_left _ _))
      have hw_eps : ‖w - w₀‖ < (c / 2) * ε := lt_of_lt_of_le hw_dist (le_trans (min_le_left _ _) (min_le_right _ _))
      set γ₁ := (hex_lift w).choose
      have h1spec := (hex_lift w).choose_spec
      have hd_cont : ContinuousOn (fun s => ‖γ₁ s - γ₀ s‖) (Set.Icc 0 1) := (h1spec.1.sub h0spec.1).norm
      have hd_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ₁ s - γ₀ s‖ ≤ ρ →
          ‖γ₁ s - γ₀ s‖ ≤ (2 / c) * ‖w - w₀‖ := by
        intro s hs hle
        have htri := hP_taylor (γ₀ s) (γ₁ s) (h0_bdd s hs) (le_trans hle (min_le_left _ _))
        have hP'c : c ≤ ‖(derivative P).eval (γ₀ s)‖ := hc_min hs
        have hBρ : B * ‖γ₁ s - γ₀ s‖ ≤ c / 2 := by
          have h1 : ‖γ₁ s - γ₀ s‖ ≤ c / (2 * B) := le_trans hle (min_le_right _ _)
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hB_pos)
          have h3 : B * (c / (2 * B)) = c / 2 := by field_simp [ne_of_gt hB_pos]
          linarith
        have hlb : (c / 2) * ‖γ₁ s - γ₀ s‖ ≤ ‖P.eval (γ₁ s) - P.eval (γ₀ s)‖ := by
          have h1 := norm_sub_norm_le ((derivative P).eval (γ₀ s) * (γ₁ s - γ₀ s))
            (-(P.eval (γ₁ s) - P.eval (γ₀ s) - (derivative P).eval (γ₀ s) * (γ₁ s - γ₀ s)))
          have h2 : (derivative P).eval (γ₀ s) * (γ₁ s - γ₀ s) -
              (-(P.eval (γ₁ s) - P.eval (γ₀ s) - (derivative P).eval (γ₀ s) * (γ₁ s - γ₀ s))) =
              P.eval (γ₁ s) - P.eval (γ₀ s) := by ring
          rw [h2, norm_neg, norm_mul] at h1
          have h3 : B * ‖γ₁ s - γ₀ s‖ ^ 2 ≤ (c / 2) * ‖γ₁ s - γ₀ s‖ := by
            calc B * ‖γ₁ s - γ₀ s‖ ^ 2 = (B * ‖γ₁ s - γ₀ s‖) * ‖γ₁ s - γ₀ s‖ := by ring
              _ ≤ (c / 2) * ‖γ₁ s - γ₀ s‖ := mul_le_mul_of_nonneg_right hBρ (norm_nonneg _)
          nlinarith [norm_nonneg (γ₁ s - γ₀ s)]
        rw [(h1spec.2.2 s hs).1, (h0spec.2.2 s hs).1, ← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs.1] at hlb
        have hs1 : s * ‖w - w₀‖ ≤ ‖w - w₀‖ := by nlinarith [hs.2, norm_nonneg (w - w₀)]
        have h2c : (2 / c) * ((c / 2) * ‖γ₁ s - γ₀ s‖) = ‖γ₁ s - γ₀ s‖ := by field_simp [ne_of_gt hc_pos]
        rw [← h2c]
        exact mul_le_mul_of_nonneg_left (le_trans hlb hs1) (by positivity)
      have hall_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ₁ s - γ₀ s‖ ≤ ρ := by
        intro s hs; by_contra hgt; push Not at hgt
        have hd0 : ‖γ₁ 0 - γ₀ 0‖ = 0 := by
          change ‖(hex_lift w).choose 0 - (hex_lift w₀).choose 0‖ = 0
          rw [h1spec.2.1, h0spec.2.1, sub_self, norm_zero]
        obtain ⟨s', hs', hds'⟩ := intermediate_value_Icc hs.1 (hd_cont.mono (Set.Icc_subset_Icc_right hs.2))
          ⟨by linarith, le_of_lt hgt⟩
        have hle_half := hd_bound s' ⟨hs'.1, le_trans hs'.2 hs.2⟩ (le_of_eq hds')
        have hlt_half : (2 / c) * ‖w - w₀‖ < ρ / 2 := by
          have h1 : (2 / c) * ((c / 4) * ρ) = ρ / 2 := by field_simp [ne_of_gt hc_pos]; ring
          rw [← h1]; exact mul_lt_mul_of_pos_left hw_small (by positivity)
        linarith
      have h1_b := hd_bound 1 ⟨zero_le_one, le_rfl⟩ (hall_le 1 ⟨zero_le_one, le_rfl⟩)
      rw [dist_eq_norm]
      have hlt_eps : (2 / c) * ‖w - w₀‖ < ε := by
        have h1 : (2 / c) * ((c / 2) * ε) = ε := by field_simp [ne_of_gt hc_pos]
        rw [← h1]; exact mul_lt_mul_of_pos_left hw_eps (by positivity)
      exact lt_of_le_of_lt h1_b hlt_eps
  have hg_deriv : ∀ w₀ ∈ Metric.ball (0 : ℂ) L_max,
      HasDerivAt g (((derivative P).eval (g w₀))⁻¹) w₀ := fun w₀ hw₀ =>
    hasDerivAt_of_rightInverse P (hg_cont w₀ hw₀)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw₀) (fun w hw => (hg_props w hw).1))
      (hg_props w₀ hw₀).2.1
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 L_max) :=
    fun w hw => (hg_deriv w hw).differentiableAt.differentiableWithinAt
  have hg_maps : Set.MapsTo g (Metric.ball 0 L_max) (Metric.closedBall (g 0) M₀) := fun w hw => by
    rw [Metric.mem_closedBall, hg0, dist_zero_right]; exact (hg_props w hw).2.2
  have hcauchy := Complex.norm_deriv_le_div_of_mapsTo_ball hg_diff hg_maps hL_pos
  have hg'0 : deriv g 0 = 1 := by
    have h := (hg_deriv 0 (Metric.mem_ball_self hL_pos)).deriv
    rw [hg0, hP'0, inv_one] at h; exact h
  rw [hg'0, norm_one] at hcauchy
  have hlt1 : M₀ / L_max < 1 := (div_lt_one hL_pos).mpr (by dsimp [L_max]; linarith)
  linarith

/-- For a complex polynomial `P : ℂ[X]` of degree `n = P.natDegree ≥ 2` with
    `P(0) = 0` and `P'(0) = 1`, there exists a nonzero critical point `ζ` of `P` such that
      `1 / (n^2 * cos^2(π / (2n))) ≤ ‖P(ζ) / ζ‖`! -/
theorem unconditional_dual_smale_hermite_sec_sq (P : ℂ[X])
    (hdeg : 2 ≤ P.natDegree) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ (derivative P).eval ζ = 0 ∧
      1 / ((P.natDegree : ℝ) ^ 2 * (Real.cos (Real.pi / (2 * (P.natDegree : ℝ)))) ^ 2) ≤
        ‖P.eval ζ / ζ‖ := by
  -- Step 1: Obtain a continuous radial lift γ : [0, 1] → ℂ from 0 to a critical point ζ_star!
  obtain ⟨ζ, hζ_ne, hζ_crit, γ, hγ_cont, hγ0, hγ1, hγP⟩ :=
    exists_radial_lift_to_crit P hdeg hP0 hP'0
  refine ⟨ζ, hζ_ne, hζ_crit, ?_⟩
  set n : ℕ := P.natDegree
  obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  set R : ℝ := ‖ζ‖
  have hR_pos : 0 < R := norm_pos_iff.mpr hζ_ne
  set L : ℝ := ‖P.eval ζ‖
  have hL_nn : 0 ≤ L := norm_nonneg _
  -- Step 2: By 1D IVT on s ↦ ‖γ s‖, pick points z j = γ (s j) with ‖z j‖ = hermiteNode01 n j * R!
  have hnorm_cont : ContinuousOn (fun s => ‖γ s‖) (Set.Icc (0 : ℝ) 1) := hγ_cont.norm
  have hpick : ∀ j : Fin (m + 1), ∃ z : ℂ, ‖z‖ = hermiteNode01 (m + 1) j * R ∧
      (j = 0 → z = 0) ∧ (j = Fin.last m → z = ζ) ∧
      ‖P.eval z - P.eval ζ / 2‖ ≤ L / 2 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨0, ?_, fun _ => rfl, fun h => absurd h (by intro h'; have := congrArg Fin.val h'; simp at this; omega), ?_⟩
      · rw [norm_zero, show hermiteNode01 (m + 1) 0 = 0 from hermiteNode01_zero (by omega), zero_mul]
      · rw [hP0, zero_sub, norm_neg, norm_div]; simp [L]
    · by_cases hjm : j = Fin.last m
      · subst hjm
        refine ⟨ζ, ?_, fun h => absurd h hj0, fun _ => rfl, ?_⟩
        · rw [hermiteNode01_last hm, one_mul]
        · have hsub : P.eval ζ - P.eval ζ / 2 = P.eval ζ / 2 := by ring
          rw [hsub, norm_div]; simp [L]
      · have hstrict := hermiteNode01_strictMono (by omega : 2 ≤ m + 1)
        have hr0 : 0 ≤ hermiteNode01 (m + 1) j := by
          rw [← hermiteNode01_zero (by omega : 2 ≤ m + 1)]
          exact hstrict.monotone (Fin.zero_le j)
        have hr1 : hermiteNode01 (m + 1) j ≤ 1 := by
          rw [← hermiteNode01_last hm]
          exact hstrict.monotone (Fin.le_last j)
        have hmem_Icc : hermiteNode01 (m + 1) j * R ∈ Set.Icc ‖γ 0‖ ‖γ 1‖ := by
          rw [hγ0, norm_zero, hγ1]
          exact ⟨mul_nonneg hr0 (le_of_lt hR_pos), by nlinarith⟩
        obtain ⟨s, hs_Icc, hs_norm⟩ := intermediate_value_Icc zero_le_one hnorm_cont hmem_Icc
        refine ⟨γ s, hs_norm, fun h => absurd h hj0, fun h => absurd h hjm, ?_⟩
        rw [hγP s hs_Icc]
        have hsub : (s : ℂ) * P.eval ζ - P.eval ζ / 2 = ((s - 1 / 2 : ℝ) : ℂ) * P.eval ζ := by
          push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real]
        have habs : |s - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs_Icc.1], by linarith [hs_Icc.2]⟩
        calc ‖s - 1 / 2‖ * L = |s - 1 / 2| * L := rfl
          _ ≤ (1 / 2) * L := mul_le_mul_of_nonneg_right habs hL_nn
          _ = L / 2 := by ring
  classical
  let z : Fin (m + 1) → ℂ := fun j => (hpick j).choose
  have hz_spec : ∀ j, ‖z j‖ = hermiteNode01 (m + 1) j * R ∧
      (j = 0 → z j = 0) ∧ (j = Fin.last m → z j = ζ) ∧
      ‖P.eval (z j) - P.eval ζ / 2‖ ≤ L / 2 := fun j => (hpick j).choose_spec
  -- Step 3: Apply double-node Hermite radial-projection bound to Q(X) = P(X) - C (P.eval ζ / 2)!
  set Q : ℂ[X] := P - C (P.eval ζ / 2)
  have hQ_deg : Q.natDegree ≤ m + 1 := by
    dsimp [Q]; refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by omega) (by simp))
  have hQ'0 : (derivative Q).eval 0 = 1 := by
    dsimp [Q]; rw [derivative_sub, derivative_C, sub_zero]; exact hP'0
  have hQ'_crit : (derivative Q).eval (z (Fin.last m)) = 0 := by
    rw [(hz_spec (Fin.last m)).2.2.1 rfl]
    dsimp [Q]; rw [derivative_sub, derivative_C, sub_zero]; exact hζ_crit
  have hQ_bound : ∀ j : Fin (m + 1), ‖Q.eval (z j)‖ ≤ L / 2 := fun j => by
    dsimp [Q]; rw [eval_sub, eval_C]; exact (hz_spec j).2.2.2
  have hmain := hermite_radial_projection_bound hm hQ_deg hQ'0 hR_pos (by linarith)
    ((hz_spec 0).2.1 rfl) (fun j => (hz_spec j).1) hQ'_crit hQ_bound
  -- Step 4: Divide both sides by R / 2 to conclude!
  rw [norm_div]
  change 1 / ((n : ℝ) ^ 2 * (Real.cos (Real.pi / (2 * (n : ℝ)))) ^ 2) ≤ L / R
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (n : ℝ))) := cos_pi_div_two_n_pos hdeg
  have hden_pos : 0 < (n : ℝ) ^ 2 * (Real.cos (Real.pi / (2 * (n : ℝ)))) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  rw [← hm_eq] at hmain
  have hmul : R / ((n : ℝ) ^ 2 * (Real.cos (Real.pi / (2 * (n : ℝ)))) ^ 2) ≤ L := by
    have hEq : R / (2 * (n : ℝ) ^ 2 * (Real.cos (Real.pi / (2 * (n : ℝ)))) ^ 2) =
        (R / ((n : ℝ) ^ 2 * (Real.cos (Real.pi / (2 * (n : ℝ)))) ^ 2)) / 2 := by ring
    linarith
  rw [div_le_div_iff₀ hden_pos hR_pos, one_mul]
  rw [div_le_iff₀ hden_pos] at hmul
  linarith

/-- **COROLLARY 1.1 (Strictly Beating Dubinin's `1/n²` Unconditionally for EVERY `n ≥ 2`)**: -/
theorem unconditional_dual_smale_strictly_gt_inv_sq (P : ℂ[X])
    (hdeg : 2 ≤ P.natDegree) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ (derivative P).eval ζ = 0 ∧ 1 / (P.natDegree : ℝ) ^ 2 < ‖P.eval ζ / ζ‖ := by
  obtain ⟨ζ, hζ_ne, hζ_crit, hle⟩ := unconditional_dual_smale_hermite_sec_sq P hdeg hP0 hP'0
  refine ⟨ζ, hζ_ne, hζ_crit, lt_of_lt_of_le ?_ hle⟩
  set n : ℕ := P.natDegree
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (n : ℝ))) := cos_pi_div_two_n_pos hdeg
  have hcos_lt1 : Real.cos (Real.pi / (2 * (n : ℝ))) < 1 := by
    have harg_pos : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
    have harg_le : Real.pi / (2 * (n : ℝ)) ≤ Real.pi := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdeg
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨le_of_lt harg_pos, harg_le⟩ harg_pos
    simpa using hlt
  have hcos_sq_lt : (Real.cos (Real.pi / (2 * (n : ℝ)))) ^ 2 < 1 := by nlinarith
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [sq_pos_of_pos hn_pos]

/-! Tang's quadratic reduction for the critical points given in the frozen statement. -/

private theorem derivative_truncatedPrimitive (F : ℂ[X]) {N : ℕ}
    (hN : F.natDegree < N) :
    derivative (∑ i ∈ Finset.range N,
      C (F.coeff i / ((i + 1 : ℕ) : ℂ)) * X ^ (i + 1)) = F := by
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (F.as_sum_range_C_mul_X_pow' hN).symm
  have hi : ((i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, div_mul_cancel₀ _ hi]

private theorem coeff_weightedDerivative (Q : ℂ[X]) (i : ℕ) :
    (X * derivative Q).coeff i = Q.coeff i * (i : ℂ) := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul, coeff_derivative]; simp

theorem partB : ∀ (m : ℕ) (η : Fin m → ℂ), 1 ≤ m → (∀ j : Fin m, η j ≠ 0) → let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin m => (1 : Polynomial ℂ) - Polynomial.C ((η j) ^ 2)⁻¹ * Polynomial.X ^ 2); let P : Polynomial ℂ := Finset.sum (Finset.range (2 * m + 1)) (fun r => Polynomial.C (P'.coeff r / ((r + 1 : ℕ) : ℂ)) * Polynomial.X ^ (r + 1)); ∃ k : Fin m, 1 ≤ ((2 * m + 1 : ℕ) : ℝ) * ‖P.eval (η k) / η k‖ := by
  intro m η hm hη P' P
  classical
  let factors : Fin m → ℂ[X] := fun j => 1 - C ((η j) ^ 2)⁻¹ * X
  let R : ℂ[X] := ∏ j, factors j
  let Q : ℂ[X] := ∑ i ∈ Finset.range (m + 1),
    C (R.coeff i / ((2 * i + 1 : ℕ) : ℂ)) * X ^ i
  have hfactorDegree (j : Fin m) : (factors j).natDegree = 1 := by
    have hj : ((η j) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (hη j))
    change (1 - C ((η j) ^ 2)⁻¹ * X : ℂ[X]).natDegree = 1
    have hdegree := natDegree_C_mul_X _ hj
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [hdegree, natDegree_one]; decide), hdegree]
  have hRdeg : R.natDegree = m := by
    change (∏ j, factors j).natDegree = m
    have hne (j : Fin m) (_ : j ∈ Finset.univ) : factors j ≠ 0 := by
      intro hj
      simpa [hj] using hfactorDegree j
    rw [Polynomial.natDegree_prod Finset.univ factors hne]
    simp [hfactorDegree]
  have hRzero : R.eval 0 = 1 := by
    simp [R, factors, eval_prod]
  have hQcoeff (i : ℕ) :
      Q.coeff i = R.coeff i / ((2 * i + 1 : ℕ) : ℂ) := by
    by_cases hi : i < m + 1
    · dsimp [Q]
      rw [finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
      · simp [C_mul_X_pow_eq_monomial]
      · intro j _ hj
        simp [C_mul_X_pow_eq_monomial, coeff_monomial, hj]
    · dsimp [Q]
      rw [finsetSum_coeff, Finset.sum_eq_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (show R.natDegree < i by omega), zero_div]
      · intro j hj
        have hj' : j ≠ i := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega))
        simp [C_mul_X_pow_eq_monomial, coeff_monomial, hj']
  have hQzero : Q.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, hQcoeff, coeff_zero_eq_eval_zero]
    simpa using hRzero
  have htop : Q.coeff m ≠ 0 := by
    have hRne : R ≠ 0 := fun h => by simp [h] at hRzero
    have hRtop : R.coeff m ≠ 0 := by
      rw [← hRdeg, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hRne
    rw [hQcoeff]
    exact div_ne_zero hRtop (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * m)))
  have hQdeg : Q.natDegree = m := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero htop)
    refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hweighted : Q + C 2 * (X * derivative Q) = R := by
    ext i
    rw [coeff_add, coeff_C_mul, coeff_weightedDerivative, hQcoeff]
    have hi : ((2 * i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * i))
    field_simp
    push_cast
    ring
  have hP' : R.comp (X ^ 2) = P' := by
    change (compRingHom (X ^ 2)) (∏ j, factors j) = P'
    rw [map_prod]
    simp [factors, P', sub_comp, mul_comp]
  have hP'lt : P'.natDegree < 2 * m + 1 := by
    rw [← hP', natDegree_comp, hRdeg, natDegree_pow, natDegree_X]
    omega
  have hPderiv : derivative P = P' := derivative_truncatedPrimitive P' hP'lt
  have hPzero : P.eval 0 = 0 := by simp [P, eval_finsetSum]
  let V : ℂ[X] := X * Q.comp (X ^ 2)
  have hVderiv : derivative V = P' := by
    rw [← hP', ← hweighted]
    simp [V, derivative_mul, derivative_comp, add_comp, mul_comp, C_ofNat]
    ring
  have hPV : P = V := by
    have hzero : derivative (P - V) = 0 := by rw [map_sub, hPderiv, hVderiv, sub_self]
    have hc : (P - V).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero, eval_sub, hPzero]
      simp [V]
    exact sub_eq_zero.mp (by simpa only [hc, map_zero] using eq_C_of_derivative_eq_zero hzero)
  let H : ℂ[X] := X * Q ^ 2
  have hQne : Q ≠ 0 := fun h => by simp [h] at hQzero
  have hHdeg : H.natDegree = 2 * m + 1 := by
    change (X * Q ^ 2).natDegree = 2 * m + 1
    rw [natDegree_mul X_ne_zero (pow_ne_zero 2 hQne), natDegree_X, natDegree_pow, hQdeg]
    omega
  have hHderiv : derivative H = Q * R := by
    rw [← hweighted]
    simp [H, derivative_mul, derivative_pow]
    ring
  have hH0 : H.eval 0 = 0 := by simp [H]
  have hH'0 : H.derivative.eval 0 = 1 := by rw [hHderiv, eval_mul, hQzero, hRzero, one_mul]
  obtain ⟨w, hw, hcrit, hbound⟩ := unconditional_dual_smale_strictly_gt_inv_sq H
    (by rw [hHdeg]; omega) hH0 hH'0
  have hquot : H.eval w / w = Q.eval w ^ 2 := by
    simp [H]
    field_simp
  rw [hHdeg, hquot, norm_pow] at hbound
  have hQw : Q.eval w ≠ 0 := by
    intro hz
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hbound
    exact (not_lt_of_ge (by positivity)) hbound
  have hRw : R.eval w = 0 := by
    rw [hHderiv, eval_mul] at hcrit
    exact (mul_eq_zero.mp hcrit).resolve_left hQw
  have hfactor : ∃ j : Fin m, (factors j).eval w = 0 := by
    rw [show R.eval w = ∏ j, (factors j).eval w by simp [R, eval_prod]] at hRw
    simpa using Finset.prod_eq_zero_iff.mp hRw
  obtain ⟨k, hk⟩ := hfactor
  have hk2 : w = (η k) ^ 2 := by
    simp [factors] at hk
    field_simp [hη k] at hk
    linear_combination -hk
  refine ⟨k, ?_⟩
  have hcritQuot : P.eval (η k) / η k = Q.eval w := by
    rw [hPV, show V.eval (η k) = η k * Q.eval ((η k) ^ 2) by simp [V, eval_comp], ← hk2]
    field_simp [hη k]
  rw [hcritQuot]
  let d : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  have hd : 0 < d := by positivity
  have hnorm : 1 / d ≤ ‖Q.eval w‖ := by
    apply le_of_lt
    rw [← sq_lt_sq₀ (by positivity : 0 ≤ 1 / d) (norm_nonneg _), div_pow, one_pow]
    exact hbound
  simpa [d, mul_comm] using (div_le_iff₀ hd).mp hnorm

end GoldbachTangOddReduction
