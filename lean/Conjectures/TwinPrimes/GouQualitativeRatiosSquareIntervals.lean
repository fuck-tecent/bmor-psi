import Mathlib
import Conjectures.TwinPrimes.GouQualitativeRatiosSquareIntervals.MainTheorem

theorem Conjectures.TwinPrimes.GouQualitativeRatiosSquareIntervals : (by
  classical
  exact
    let P := fun (p : ℕ) (z : ℂ) => (p : ℂ) ^ (-1 - z)
    let A := fun (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p then
      ((1 - P p (c + d)) * (1 - P p (b + c) - P p (a + d) + P p (c + d))) /
        ((1 - P p (b + c)) * (1 - P p (a + d))) else 1
    let iz := fun (s : ℂ) => if s = 1 then 0 else (riemannZeta s)⁻¹
    let Y := fun (a b c d : ℂ) => riemannZeta (1 + a + b) * riemannZeta (1 + c + d) *
      iz (1 + a + d) * iz (1 + b + c) * A a b c d
    let Z := fun (a : ℂ) (x : ℝ) => riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I)
    let raw := fun (Q : ℝ) (a b u v : ℂ) =>
      let w := a+b+u+v
      (Q:ℂ)*Y (a+u) (b+v) a b +
        (2*(Real.pi:ℂ))^w * (Q:ℂ)^(1-w)/(1-w) * Y (-b-v) (-a-u) a b
    let R := ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ Q₀ : ℝ, 2 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ a b u v : ℂ,
        1/Real.log Q ≤ a.re → a.re ≤ 8/Real.log Q → 1/Real.log Q ≤ b.re → b.re ≤ 8/Real.log Q →
        |a.im| ≤ A*Real.log Q → |b.im| ≤ A*Real.log Q → ‖u‖ ≤ 1/100 → ‖v‖ ≤ 1/100 →
        let f := fun x : ℝ => Z (a+u) x * Z (b+v) (-x) / (Z a x * Z b (-x))
        ∃ m : ℂ,
          (if a+b+u+v=0 then Filter.Tendsto (fun z => raw Q a b z v) (nhdsWithin u {u}ᶜ) (nhds m)
            else m=raw Q a b u v) ∧ IntervalIntegrable f MeasureTheory.volume 0 Q ∧
          ‖(∫ x in (0:ℝ)..Q, f x)-m‖ ≤ ε*Q
    R → RiemannHypothesis →
      Filter.Tendsto (fun n : ℕ => ((Finset.Ioc (n^2) ((n+1)^2)).filter Nat.Prime).card *
        Real.log n / (n:ℝ)) Filter.atTop (nhds 1)) := by
  intro P A iz Y Z raw R hR hRH
  refine GouQualitativeRatiosSquareIntervals.gou_qualitative_ratios_square_intervals_main ?_ hRH
  intro A_lim ε hA hε
  obtain ⟨Q₀, hQ₀, hQ⟩ := hR A_lim ε hA hε
  refine ⟨Q₀, hQ₀, fun Q hQ_ge a b u v ha1 ha2 hb1 hb2 haim hbim hu hv ↦ ?_⟩
  obtain ⟨m, hm, hint, herr⟩ := hQ Q hQ_ge a b u v ha1 ha2 hb1 hb2 haim hbim hu hv
  refine ⟨m, ?_, hint, herr⟩
  have hraw_eq : ∀ z : ℂ, raw Q a b z v = GouQualitativeRatiosSquareIntervals.rawFn Q a b z v := by
    intro z
    have hA_eq : ∀ a' b' c' d' : ℂ,
        A a' b' c' d' = GouQualitativeRatiosSquareIntervals.Afn a' b' c' d' := by
      intro a' b' c' d'
      dsimp only [A, P]
      unfold GouQualitativeRatiosSquareIntervals.Afn GouQualitativeRatiosSquareIntervals.Pfn
      refine tprod_congr fun p ↦ ?_
      by_cases hp : Nat.Prime p <;> simp [hp]
    have hiz_eq : ∀ s : ℂ,
        iz s = AnalyticNumberTheory.RiemannZeta.riemannZetaInv s := by
      intro s
      dsimp only [iz]
      unfold AnalyticNumberTheory.RiemannZeta.riemannZetaInv
      by_cases hs : s = 1 <;> simp [hs]
    dsimp only [raw, Y, GouQualitativeRatiosSquareIntervals.rawFn, GouQualitativeRatiosSquareIntervals.Yfn]
    rw [hA_eq, hA_eq, hiz_eq, hiz_eq, hiz_eq, hiz_eq]
  by_cases hw : a + b + u + v = 0
  · simp only [hw, ↓reduceIte] at hm ⊢
    exact hm.congr hraw_eq
  · simp only [hw, ↓reduceIte] at hm ⊢
    exact hm.trans (hraw_eq u)
