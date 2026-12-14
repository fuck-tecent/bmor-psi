import Conjectures.Tfc.Tf081.BudgetEdge
import Conjectures.Tfc.Tf081.UpperFold
open MeasureTheory Filter Topology TF082
namespace TF081
open TF082Q (profile)
theorem upper_both {a b t r : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hk : Tendsto k atTop (𝓝 r))
    (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y)
    (sub : ℕ → ℕ) (hsub : StrictMono sub) :
    ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ valid f ∧ decreasing f ∧
      Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (j n)) x - f x)
        (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (j n)) x) atTop (𝓝 (f x))) ∧
      (∀ z : ℝ, TF082Q.F (t/r) f < z → ∀ᶠ n in atTop, scaled k e s u y (sub (j n)) < z) ∧
      (∀ z : ℝ, TF082Q.J f < z → ∀ᶠ n in atTop, scaled k e s u y (sub (j n)) +
        Real.log (den (k (sub (j n))) (e (sub (j n))) (s (sub (j n))) (profile e u y (sub (j n)))) /
        (k (sub (j n)) * (e (sub (j n)))^2) < z) := by
  exact upperFold ha hk he hs hd (profile_M_budget ha hk he hs hd) (edge_budget ha hk he hs hd)
    (excess_limit ha hk he hs hd) (profile_caps ha hd) (sharp_upper ha hd) sub hsub

theorem upper_sub {a b t r : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hk : Tendsto k atTop (𝓝 r))
    (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y)
    (sub : ℕ → ℕ) (hsub : StrictMono sub) :
    ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ valid f ∧ decreasing f ∧
      Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (j n)) x - f x)
        (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (j n)) x) atTop (𝓝 (f x))) ∧
      (∀ z : ℝ, TF082Q.F (t/r) f < z → ∀ᶠ n in atTop, scaled k e s u y (sub (j n)) < z) := by
  obtain ⟨j,f,hj,hf,hr,hstrong,hl,hz,_⟩ := upper_both ha hk he hs hd sub hsub
  exact ⟨j,f,hj,hf,hr,hstrong,hl,hz⟩

theorem rawCap {a b t r : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hk : Tendsto k atTop (𝓝 r))
    (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y)
    (sub : ℕ → ℕ) (hsub : StrictMono sub) :
    ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ valid f ∧ decreasing f ∧
      Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (j n)) x - f x)
        (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (j n)) x) atTop (𝓝 (f x))) ∧
      (∀ z : ℝ, TF082Q.J f < z → ∀ᶠ n in atTop, scaled k e s u y (sub (j n)) +
        Real.log (den (k (sub (j n))) (e (sub (j n))) (s (sub (j n))) (profile e u y (sub (j n)))) /
        (k (sub (j n)) * (e (sub (j n)))^2) < z) := by
  obtain ⟨j,f,hj,hf,hr,hstrong,hl,_,hz⟩ := upper_both ha hk he hs hd sub hsub
  exact ⟨j,f,hj,hf,hr,hstrong,hl,hz⟩

end TF081
