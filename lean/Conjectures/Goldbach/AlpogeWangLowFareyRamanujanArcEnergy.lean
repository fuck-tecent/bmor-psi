import Mathlib

open MeasureTheory Finset

theorem Conjectures.Goldbach.AlpogeWangLowFareyRamanujanArcEnergy : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let reduced (q : ℕ) : Finset ℕ := (Finset.range q).filter (Nat.Coprime · q)
    let c (q : ℕ) (f : ℤ) : ℂ :=
      ∑ b ∈ reduced q, e ((f : ℝ) * (b : ℝ) / (q : ℝ))
    ∀ (Q : ℕ) (S : Finset ℤ) (w : ℤ → ℂ) (z : ℕ → ℂ)
        (F : ℝ → ℂ) (K : ℤ → ℂ),
      MeasureTheory.Integrable F →
      (∀ f ∈ S, (∫ β : ℝ, e ((f : ℝ)*β) * F β) = K f) →
      (∑ q ∈ Finset.Icc 1 Q, (‖z q‖^2 : ℂ) *
        ∑ b ∈ reduced q,
          ∫ β : ℝ, (∑ f ∈ S, w f * e ((f : ℝ) * ((b : ℝ)/(q : ℝ) + β))) * F β) =
        ∑ f ∈ S, w f * K f * (∑ q ∈ Finset.Icc 1 Q, c q f * (‖z q‖^2 : ℂ))) := by
  classical
  intro e reduced c Q S w z F K hF hK
  have tw (f : ℤ) : Integrable (fun x : ℝ => e ((f:ℝ)*x)*F x) := by
    have hm : Continuous (fun x : ℝ => e ((f:ℝ)*x)) := by dsimp [e]; fun_prop
    apply hF.mono (hm.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    filter_upwards with x
    change ‖e ((f:ℝ)*x)*F x‖ ≤ ‖F x‖
    rw [norm_mul, show ‖e ((f:ℝ)*x)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  have phase (f : ℤ) (b q : ℕ) (x : ℝ) :
      e ((f:ℝ)*((b:ℝ)/q+x)) = e ((f:ℝ)*b/q)*e ((f:ℝ)*x) := by
    dsimp [e]
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have row (q b : ℕ) :
      (∫ x : ℝ, (∑ f ∈ S, w f * e ((f:ℝ)*((b:ℝ)/q+x))) * F x) =
        ∑ f ∈ S, w f * K f * e ((f:ℝ)*b/q) := by
    simp_rw [sum_mul, phase]
    have he (f : ℤ) (x : ℝ) : w f * (e ((f:ℝ)*b/q)*e ((f:ℝ)*x))*F x =
        (w f * e ((f:ℝ)*b/q)) * (e ((f:ℝ)*x)*F x) := by ring
    simp_rw [he]
    rw [integral_finsetSum S (fun f _ => (tw f).const_mul _)]
    apply sum_congr rfl
    intro f hf
    rw [integral_const_mul, hK f hf]
    ring
  simp_rw [row]
  have inner (q : ℕ) :
      (∑ b ∈ reduced q, ∑ f ∈ S, w f*K f*e ((f:ℝ)*b/q)) =
        ∑ f ∈ S, w f*K f*c q f := by
    rw [sum_comm]
    simp only [c, mul_sum]
  simp_rw [inner, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro f _
  apply sum_congr rfl; intro q _
  ring
