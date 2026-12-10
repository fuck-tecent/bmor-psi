import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.FarMoment
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.VaughanTypeII

open Filter Real MeasureTheory

namespace KcSqrtLogArcs

theorem lemma33 {d : ℕ} (hd : 2 ≤ d)
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    ∃ c θ K : ℝ, 0 < c ∧ 0 < θ ∧ 0 < K ∧ ∀ᶠ Y : ℝ in atTop, ∀ (P : ℝ) (s : ℕ),
      0 < P → 3 ≤ θ*s →
      (∫ x in Set.Icc (0:ℝ) 1 \ major (Y^d) P, ‖primeSum Y d x‖^s) ≤
        (2*K*(Y/log Y))^s * ((Y^(-c))^s + 512*P^(2-θ*s)/Y^d) := by
  exact KcSqrtLogFar.full_minor_moment hd hGRH
    (KcSqrtLogFar.all_blocks d hd (by norm_num) (by norm_num))

end KcSqrtLogArcs
