import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedRem
import Conjectures.EmberEdisonNumberTheory.ChenrayWindowNonprincipalBound.WinRem

/-
Adapted from Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2/k2/ChenRay/Switched/WinRem.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.ChenrayWindowNonprincipalBound :
    (by
  classical
  exact
    ∀ {N : ℕ} (hN_pos : 0 < N) {S_sw : BuchstabSwitchingK2.FiniteSlabs.FinDivSieve N} (hS_sqf : S_sw.sqfreeSupp)
        {w : BuchstabSwitchingK2.FiniteSlabs.CoarseWindowU}
        (hS_cop : ∀ d ∈ S_sw.supp, ∀ s ∈ BuchstabSwitchingK2.FiniteSlabs.coarseWinS N w, Nat.Coprime s d)
        {q0 qh r0 rh : ℝ} (hq0_nn : 0 ≤ q0) (hqh_nn : 0 ≤ qh) (hr0_nn : 0 ≤ r0) (hrh_nn : 0 ≤ rh)
        (hQ : ∀ (d : ℕ) [NeZero d], Odd d → Squarefree d → ∀ t : ℝ,
          Real.sqrt ((1 / (Nat.totient d : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
              ‖∑ q ∈ BuchstabSwitchingK2.FiniteSlabs.coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2) ≤
            q0 + qh / Real.sqrt (d : ℝ))
        (hR : ∀ (d : ℕ) [NeZero d], Odd d → Squarefree d → ∀ t : ℝ,
          Real.sqrt ((1 / (Nat.totient d : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
              ‖∑ r ∈ BuchstabSwitchingK2.FiniteSlabs.coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2) ≤
            r0 + rh / Real.sqrt (d : ℝ))
        {cE sE fE : ℝ} (hc : 0 ≤ cE) (hs : 0 ≤ sE) (hf : 0 ≤ fE)
        (hEnv : ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 → ∀ t : ℝ,
          ‖BuchstabSwitchingK2.FiniteSlabs.trapezoidPrimeSum ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (1 / 100) N ψ t‖ ≤
            cE + sE * Real.log (f : ℝ) + fE * Real.log (4 + |t|))
        {m0 m1 : ℝ}
        (hm0 : ∫ t in Set.Ioi (0 : ℝ), ‖BuchstabSwitchingK2.FiniteSlabs.mellinLogSmoothLinear (1 / 1000) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          m0 * Real.exp (3 * (1 / 1000) / 2))
        (hm1 : ∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) *
            ‖BuchstabSwitchingK2.FiniteSlabs.mellinLogSmoothLinear (1 / 1000) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          m1 * Real.exp (3 * (1 / 1000) / 2))
        {mass logM : ℝ}
        (hmass : (q0 * r0) * (∑ d ∈ S_sw.supp, |S_sw.wt d|) +
            (qh * r0 + q0 * rh) * (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ)) +
            (qh * rh) * (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ)) ≤ mass)
        (hlogM : (q0 * r0) * (∑ d ∈ S_sw.supp, |S_sw.wt d| * Real.log (d : ℝ)) +
            (qh * r0 + q0 * rh) * (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ) * Real.log (d : ℝ)) +
            (qh * rh) * (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ) * Real.log (d : ℝ)) ≤ logM),
        ‖BuchstabSwitchingK2.FiniteSlabs.coarseWinNonPrincipalSum N w S_sw‖ ≤
          Real.sqrt (N : ℝ) * BuchstabSwitchingK2.FiniteSlabs.singleEnvReal m0 m1 (Real.exp (3 * (1 / 1000) / 2)) cE sE fE mass logM) := by
  intro N hN_pos S_sw hS_sqf w hS_cop q0 qh r0 rh hq0_nn hqh_nn hr0_nn hrh_nn
    hQ hR cE sE fE hc hs hf hEnv m0 m1 hm0 hm1 mass logM hmass hlogM
  refine @ChenRay.Switched.win_np_bound N hN_pos S_sw hS_sqf w hS_cop
    q0 qh r0 rh hq0_nn hqh_nn hr0_nn hrh_nn ?_ ?_ cE sE fE hc hs hf ?_
    m0 m1 ?_ ?_ mass logM ?_ ?_
  · intro d hd hOdd hSquarefree t
    convert @hQ d hd hOdd hSquarefree t using 4 <;>
      first | rfl | exact Subsingleton.elim _ _ | congr 8 <;> exact Subsingleton.elim _ _
  · intro d hd hOdd hSquarefree t
    convert @hR d hd hOdd hSquarefree t using 4 <;>
      first | rfl | exact Subsingleton.elim _ _ | congr 8 <;> exact Subsingleton.elim _ _
  · exact hEnv
  · exact hm0
  · exact hm1
  · exact hmass
  · exact hlogM
