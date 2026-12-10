import Mathlib
import Conjectures.TwinPrimes.RedAOnePointWindowDiscrepancy

private theorem analytic_zero_of_Ioo_support {W : ℝ → ℝ}
    (hW : ContDiff ℝ ⊤ W) (hs : tsupport W ⊆ Set.Ioo 1 2) : W = 0 := by
  have hz : W =ᶠ[nhds (0 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => lt_asymm (show x < 1 from hx) (hs h).1)
  have hall := hW.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ (0 : ℝ)) hz
  exact funext fun x => hall (Set.mem_univ x)

theorem Conjectures.TwinPrimes.RedARatiosGapTwoWeightSeparation : (by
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
    let S := fun h : ℕ => (2 : ℝ) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let w := fun n : ℕ => if 3<n ∧ Nat.Prime n then Real.log (n : ℝ) else 0
    let E := fun (t θ : ℝ) (n : ℕ) => Complex.exp
      (((t*Real.log (n : ℝ) + 2*Real.pi*θ*n : ℝ) : ℂ)*Complex.I)
    R → RiemannHypothesis → ∃ b : ℕ → ℝ,
      (∀ n, 0≤b n ∧ b n≤2*w n ∧ b n*b (n+2)=0) ∧
      (∀ W : ℝ → ℝ, ContDiff ℝ ⊤ W → HasCompactSupport W →
        tsupport W ⊆ Set.Ioo 1 2 → (∀ x, 0 ≤ W x) →
        Filter.Tendsto (fun X : ℝ => (∑' n : ℕ,
          (w n*w (n+2) - b n*b (n+2))*W ((n:ℝ)/X))/X -
            S 2*(∫ u : ℝ, W u)) Filter.atTop (nhds 0)) ∧
      ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, 4≤X₀ ∧ ∀ X≥X₀,
        ∀ l u q a : ℕ, l≤u → u≤X → 0<q → q≤X → a<q →
        ∀ t θ : ℝ, |t|≤(X : ℝ)^A → 0≤θ → θ≤1 →
          let W := (Finset.Ioc l u).filter (fun n => n % q = a)
          ‖∑ n ∈ W, ((b n-w n : ℝ) : ℂ)*E t θ n‖ ≤
            C*min (Real.sqrt (X : ℝ)) (Real.sqrt (((W.card : ℝ)+1)*Real.log ((X : ℝ)+2)))*Real.log ((X : ℝ)+2) ∧
          (∀ T : Finset ℕ, 0 ∈ T → 3 ≤ T.card →
            (T.card : ℝ)^2 ≤ Real.log (Real.log ((X : ℝ)+16)) →
            (∀ h ∈ T, ∀ k ∈ T, h+2 ≠ k) →
            ‖∑ n ∈ W.filter (fun n => ∀ h ∈ T, n+h ≤ X),
              (((∏ h ∈ T, b (n+h)) - (∏ h ∈ T, w (n+h)) : ℝ) : ℂ) * E t θ n‖ ≤
              C*(8*(T.card : ℝ))^T.card*
                min (Real.sqrt (X : ℝ)) (Real.sqrt (((W.card : ℝ)+1)*Real.log ((X : ℝ)+2)))*(Real.log ((X : ℝ)+2))^T.card) ∧
          ∀ h : ℕ, 0<h → h≠2 →
            ‖∑ n ∈ W.filter (fun n => n+h≤X),
              ((b n*b (n+h)-w n*w (n+h) : ℝ) : ℂ)*E t θ n‖ ≤
                C*min (Real.sqrt (X : ℝ)) (Real.sqrt (((W.card : ℝ)+1)*Real.log ((X : ℝ)+2)))*(Real.log ((X : ℝ)+2))^2) := by
  classical
  dsimp only
  intro _ _
  obtain ⟨b, hb1, hb3⟩ := Conjectures.TwinPrimes.RedAOnePointWindowDiscrepancy
  refine ⟨b, hb1, ?_, hb3⟩
  intro W hW _ hs _
  obtain rfl := analytic_zero_of_Ioo_support hW hs
  simp
