import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/- Adapted from OpenAI, NavierStokesAndEuler, Apache-2.0, commit
f9e8bc5b38b6e212696e8a30e3e91517af887bbd, NavierStokes/SmoothPowerMomentMatrix.lean,
integrand_contDiffOn. Flattened the parameters and split at the support boundary. -/

theorem Conjectures.Millennium.MovingRealPowerBump : (by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ (n : ℕ) (U : Set E) (a l u : E → Fin n → ℝ) (b : E → Fin n → ℝ → ℝ),
    (∀ i, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun p => a p i) U) →
    (∀ j, ContinuousOn (fun p => l p j) U) → (∀ j, ContinuousOn (fun p => u p j) U) →
    (∀ j, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun z : E × ℝ => b z.1 j z.2) (Set.prod U Set.univ)) →
    (∀ p ∈ U, Function.Injective (a p)) → (∀ p ∈ U, ∀ j, 0 < l p j) →
    (∀ p ∈ U, ∀ i j, i < j → u p i < l p j) →
    (∀ p ∈ U, ∀ j t, 0 ≤ b p j t) → (∀ p ∈ U, ∀ j, ∃ t, b p j t ≠ 0) →
    (∀ p ∈ U, ∀ j, Function.support (b p j) ⊆ Set.Icc (l p j) (u p j)) → IsOpen U →
    ∀ i j : Fin n, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun z : E × ℝ => z.2 ^ a z.1 i * b z.1 j z.2) (Set.prod U Set.univ)) := by
  intro E _ _ n U a l u b ha hl _ hb _ hp _ _ _ hs ho i j z hz
  have hu := ho.mem_nhds hz.1
  have hv := (ho.prod (isOpen_univ : IsOpen (Set.univ : Set ℝ))).mem_nhds hz
  by_cases h : z.2 < l z.1 j
  · have hc : ContinuousAt (fun y : E × ℝ => l y.1 j) z :=
      ((hl j).continuousAt hu).comp continuousAt_fst
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℝ)))
    filter_upwards [hv,continuousAt_snd.eventually_lt hc h] with y hy he
    have e : b y.1 j y.2 = 0 := by
      by_contra hne
      exact (not_le_of_gt he) (hs y.1 hy.1 j hne).1
    exact (congrArg (fun t : ℝ => y.2 ^ a y.1 i * t) e).trans (mul_zero _)
  · have hn : z.2 ≠ 0 := (lt_of_lt_of_le (hp _ hz.1 j) (le_of_not_gt h)).ne'
    have ex := ((ha i).contDiffAt hu).comp z contDiffAt_fst
    exact ((contDiffAt_snd.rpow ex hn).mul ((hb j).contDiffAt hv)).contDiffWithinAt
