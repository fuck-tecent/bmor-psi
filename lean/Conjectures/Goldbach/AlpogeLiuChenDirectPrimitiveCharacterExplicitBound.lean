import Mathlib
import Conjectures.Goldbach.AlpogeLiuChenDirectPrimitiveCharacterExplicitBound.BoxKernel
import Conjectures.Goldbach.AlpogeLiuChenDirectPrimitiveCharacterExplicitBound.ZeroRowAssembly

open AlcDirectBoxKernel AlcDirectAssembly

theorem Conjectures.Goldbach.AlpogeLiuChenDirectPrimitiveCharacterExplicitBound : (by
  classical
  exact
    let R2 := fun (N : ℕ) =>
      ((Finset.Ico 2 N).filter (fun p =>
        p.Prime ∧ 2 ≤ N-p ∧ (N-p).primeFactorsList.length ≤ 2)).card
    let PrimitiveZeroLine := ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m)
        (s : ℂ),
      χ.IsPrimitive → 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2
    let WA := fun t : ℝ => (3/5)*t^2*(1-t)
    PrimitiveZeroLine →
    ∀ (N : ℕ) (Y : ℝ) (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      4*10^18 ≤ N → Even N → 2 ≤ Y → Y ≤ (N : ℝ)^(45/100 : ℝ) →
      χ.IsPrimitive →
      (let L := Real.log (N : ℝ)
       Real.log (m : ℝ) ≤ if L ≤ 1500 then 2000 else Real.log 165+(49/100)*L) →
      let U : ℂ :=
        ∑ b ∈ (Finset.Ico 1 N).filter (fun b =>
          Y < (b.minFac : ℝ) ∧ ¬ b.minFac ∣ N),
          ((ArithmeticFunction.vonMangoldt b*WA ((b : ℝ)/(N : ℝ)) : ℝ) : ℂ)*χ b
      (χ ≠ 1 → ‖U‖ ≤ (101419/1000000 : ℝ)*Real.sqrt (N : ℝ)*Real.log (m : ℝ)) ∧
      (χ = 1 → ‖U-(N : ℂ)/20‖ ≤ (82/1000 : ℝ)*Real.sqrt (N : ℝ))) := by
  classical
  dsimp only
  intro hPZL N Y m _ χ hN _hEven hY hYN hprim _hcond
  exact main_from_kernel hPZL N Y m χ hN hY hYN hprim
    (hKern N (deltaOf N))
    (hKern_continuous hN)
    (hKern_tsupport hN)
    (hKern_cubic_decay hN)
    (hKern_pointwise_err hN)
    (hKern_eq_zero_of_ge hN)
    (hKern_lap_critical_bound hN)
    (hKern_lap_one_bound hN)
    (hKern_lap_nonpos_re_bound hN)
