import Mathlib
import Conjectures.Goldbach.ChowlaRelativeMomentContraction
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorContrP3

-- Adapted from lean/Conjectures/Goldbach/KcTargetThm26BilinearV2/Minor/Contr/Step.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

/-! Block B-Min-A, part 4: the single-step contraction and the moment bound, forked from
`ChowlaRMC.single_step_holds` and `ChowlaRMC.frozen_of_single_step`
(Conjectures.Goldbach.ChowlaRelativeMomentContraction).  The numerical inputs that depended
on the dyadic scales are now explicit hypotheses. -/

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

local instance (P : MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1800000 in
theorem moment_step {E : ℝ} (hE : 0 < E) {k : ℕ} (η ψ : ℝ → ℝ)
    (hηb : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ₀ : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψe : ∀ u, ψ (-u) = ψ u) (hψb : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ (lam : ℕ → ℝ) (Jn Rn H : ℕ), N ≤ H → ∀ Jp M N₀ Y D s t r,
      ScaleConditions lam H k Jp M N₀ Y D s t r →
      let P : MomentParams := ⟨lam, Jn, Rn, E + 2, k, η, ψ, H, Jp, M, N₀, Y, D, s, t, r⟩
      (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam H j) →
      ((k * (2 * Rn) : ℕ) : ℝ) ≤ LL H →
      ((k * (2 * Rn) : ℕ) : ℝ) / (((Jn : ℝ) + 1) ^ k) ≤ LL H ^ (-2 * E - 9) →
      40 ≤ P.firstScale →
      100 * LL H ^ (2 * (k : ℝ)) * Real.exp (-P.firstScale / 4) ≤ LL H ^ (-(2 * E + 9)) →
      2 * Real.exp (-P.firstScale) ≤ LL H ^ (-2 * E - 2 * (1 + 3 * (E + 2) + 2 * (k : ℝ)) - 5) →
      LL H ^ (5 * (2 * E + 2 * (1 + 3 * (E + 2) + 2 * (k : ℝ)) + 5)) ≤ (Y : ℝ) →
      LL H ^ (10 * (E + 2)) ≤ (Y : ℝ) →
      Real.log (Y : ℝ) ≤ 2 * LL H → 4 * Y ≤ H →
      ‖P.moment (2 * Rn)‖ ≤ LL H ^ (-((2 * Rn : ℕ) : ℝ) * E) := by
  let A := E + 2
  let c := 1 + 3 * A + 2 * (k : ℝ)
  have hc : 0 < c := by unfold c A; positivity
  obtain ⟨N, hN, hUn⟩ := unlinked_block_contraction (k := k) hE η ψ hηb hψ hψ₀
  have ht : Filter.Tendsto LL Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ H : ℕ in Filter.atTop,
      34 ≤ LL H ∧ 16 * 10 ^ 13 * (180 : ℝ) ^ k ≤ LL H :=
    (ht.eventually_ge_atTop 34).and (ht.eventually_ge_atTop (16 * 10 ^ 13 * (180 : ℝ) ^ k))
  obtain ⟨N₂, hth⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N N₂, hN.trans (le_max_left _ _), ?_⟩
  intro lam Jn Rn H hH Jp M N₀ Y D s t r sc P hv hsup hslot h40 he he' hY hY10 hlogY hYH
  let m := k * (2 * P.R)
  have hn := (le_max_left N N₂).trans hH
  have h4 := hN.trans hn
  obtain ⟨hl, hC⟩ := hth H ((le_max_right N N₂).trans hH)
  have hJ := sc.card
  have hV : 0 < VV lam H Jp := Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  have hP : 1 ≤ P.level := Real.one_le_rpow (by change 1 ≤ LL H; linarith) (by change 0 ≤ E + 2; linarith)
  have hC' : (180 : ℝ) ^ k ≤ LL H := by nlinarith only [hC, show 0 ≤ (180 : ℝ) ^ k by positivity]
  have hraw := P.numeric_raw E hE h4 hl hC' m hsup hslot he
  have hmaj := P.numeric_major E c h4 (by change 2 ≤ LL H; linarith) rfl hC m hsup he' hY
  let Q := 16 * 10 ^ 13 * (180 : ℝ) ^ k * P.level ^ 3 * ((m : ℝ) + 1) ^ k
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hRs : 0 ≤ P.rawSaving m := by unfold MomentParams.rawSaving; positivity
  have hMs : 0 ≤ P.majorSaving := by unfold MomentParams.majorSaving; positivity
  have h6 : 6 ≤ LL H := by linarith
  have hdiag := P.global_unlinked_bound m h4 sc.dOne hJ hV (show 0 ≤ LL H ^ (-E) / 3 by positivity)
    (fun _ _ hDd _ _ hvg => hUn hn sc hv hY10 hlogY hDd hvg)
  have hr := P.off_schur (raw_symmetry hψe Y) m h4
    (R := (180 : ℝ) ^ k * P.rawSaving m) (C := (180 : ℝ) ^ k * (33 + P.rawSaving m))
    (by positivity) (by positivity)
    (fun x => P.raw_rows m x h4 sc hηb hψb hYH h40 hv Finset.Nonempty _ hRs
      (fun h => (Finset.not_nonempty_empty h).elim) le_rfl) (fun x => by
      have hall := P.raw_rows m x h4 sc hηb hψb hYH h40 hv
        (fun _ => True) (33 + P.rawSaving m) (by positivity) (fun _ => by linarith) (by linarith)
      refine le_trans ?_ hall
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf
        exact (hf trivial).elim)
  have hmj := P.off_schur (major_symmetry hψe P.level Y) m h4 (R := Q * P.majorSaving) (C := Q)
    (mul_nonneg hQ hMs) hQ
    (fun x => P.major_rows m x h4 sc hηb hψb hYH hP hv Finset.Nonempty _ hMs
      (Or.inr ⟨fun _ h => h, le_rfl⟩)) (fun x => by
      have hall := P.major_rows m x h4 sc hηb hψb hYH hP hv
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl)
      rw [mul_one] at hall
      refine le_trans ?_ hall
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf
        exact (hf trivial).elim)
  have hr' := P.weighted_bound_mono _ hr (schur_absorb (c := 2) h6 (by positivity) (by positivity)
    hraw.2.1 hraw.2.2)
  have hm' := P.weighted_bound_mono _ hmj (schur_absorb h6 (mul_nonneg hQ hMs) hQ hmaj.1 hmaj.2)
  have hstep : weightedBound P.weight (P.matrix m) (LL H ^ (-E)) :=
    P.weighted_bound_mono _ (P.full_from_three m hdiag hr' hm') (by linarith)
  exact P.moment_bound_of_contraction h4 hJ hV E (2 * P.R) hstep

end

end KcThm26.CM
