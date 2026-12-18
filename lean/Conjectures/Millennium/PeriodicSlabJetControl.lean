import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean

-- Statement source: OpenAI, NavierStokesAndEuler, FourierAlias.lean,
-- periodic_finiteJet_bound (f9e8bc5b38b6e212696e8a30e3e91517af887bbd).
-- Independent proof for the Goldbach Research formulation.
theorem Conjectures.Millennium.PeriodicSlabJetControl : (by
  classical
  exact
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], let P := ℝ × ℝ
    let periodic := fun g : P → E => ∀ Y : P, ∀ k : ℤ × ℤ, g (Y+((k.1:ℝ),(k.2:ℝ))) = g Y
    let Z := ℝ × P
    ∀ g : Z → E, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g → (∀ u : ℝ, periodic (fun Y => g (u,Y))) → ∀ a b : ℝ, ∀ m : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ u ∈ Set.Icc a b, ∀ Y : P,
        ‖iteratedFDeriv ℝ j g (u,Y)‖ ≤ C) := by
  intro E _ _
  dsimp only
  intro g hg hper a b m
  let K := Set.Icc a b ×ˢ (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have key (i : ℕ) : ∃ C : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ i g z‖ ≤ C :=
    hK.exists_bound_of_continuousOn (hg.continuous_iteratedFDeriv (mod_cast le_top)).continuousOn
  choose A hA using key
  let R := Finset.range (m+1)
  have hR : R.Nonempty := ⟨0, by simp [R]⟩
  refine ⟨max 0 (R.sup' hR A), le_max_left _ _, ?_⟩
  intro j hj u hu Y
  let z : ℝ × ℝ × ℝ := (u, Int.fract Y.1, Int.fract Y.2)
  let w : ℝ × ℝ × ℝ := (0, (⌊Y.1⌋ : ℝ), (⌊Y.2⌋ : ℝ))
  have hz : z ∈ K :=
    ⟨hu, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  have hgw : (fun p => g (p + w)) = g := by
    funext p
    change g (p.1 + 0, p.2 + ((⌊Y.1⌋ : ℝ), (⌊Y.2⌋ : ℝ))) = g p
    rw [add_zero]
    exact hper p.1 p.2 (⌊Y.1⌋, ⌊Y.2⌋)
  have he : z + w = (u, Y) := by
    change (u + 0, Int.fract Y.1 + ↑⌊Y.1⌋, Int.fract Y.2 + ↑⌊Y.2⌋) = (u, Y)
    rw [add_zero, Int.fract_add_floor, Int.fract_add_floor]
  rw [← he, ← iteratedFDeriv_comp_add_right, hgw]
  exact (hA j z hz).trans ((Finset.le_sup' A (show j ∈ R from
    Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _))
