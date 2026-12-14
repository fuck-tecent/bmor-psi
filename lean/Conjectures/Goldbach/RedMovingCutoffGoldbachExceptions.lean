import Mathlib
import Conjectures.Goldbach.RedMovingCutoffGoldbachExceptions.Loss

theorem Conjectures.Goldbach.RedMovingCutoffGoldbachExceptions : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let S := fun (t : ℕ) (x : ℝ) => ∑ j ∈ Finset.Icc 1 t,
      (ArithmeticFunction.vonMangoldt j : ℂ)*e (j*x)
    ∃ K : ℝ, 0 < K ∧ ∀ γ : ℝ, 0 < γ → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let U := {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ ∃ a q : ℕ,
        0 < q ∧ a ≤ q ∧ a.Coprime q ∧ X^2 ≤ q^5 ∧ q^5 ≤ X^3 ∧
        |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2}

      let V := {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ x ∉ U}
      let B := (Finset.Icc 1 X).filter fun n =>
        X ≤ 2*n ∧ Even n ∧
        (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) ∧
        ∃ t ∈ Finset.Icc 1 X, X ≤ 2*t ∧
          γ*X ≤ (∫ x in V, (S t x)^2 * e (-(n:ℝ)*x)).re
      (B.card:ℝ)*γ^2 ≤ K*(X:ℝ)^(3/5:ℝ)*Real.log X^12) := by
  classical
  intro e S
  obtain ⟨C,hC,N,hN⟩ := Conjectures.Goldbach.MinorArcMovingPrefixCoefficientEnergy
  refine ⟨4*C, by positivity, ?_⟩
  intro γ hγ
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.mp (Sesame7.Moving.budget hγ)
  refine ⟨max (max A N) 1, ?_⟩
  intro X hX U V B
  have hx : 1 ≤ X := by omega
  have small := hA X (by omega)
  have inB (n : ℕ) (hn : n ∈ B) : (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) ∧
      ∃ t ∈ Finset.Icc 1 X, X ≤ 2*t ∧ γ*X ≤ (∫ x in V, (S t x)^2 * e (-(n:ℝ)*x)).re := by
    unfold B at hn
    have pick (p : ℕ → Prop) (D : DecidablePred p) (s : Finset ℕ)
        (h : n ∈ @Finset.filter ℕ p D s) : p n := by
      letI := D
      exact (Finset.mem_filter.mp h).2
    exact (pick _ _ _ hn).2.2
  have witness : ∀ n : ℕ, n ∈ B → ∃ t ∈ Finset.Icc 1 X, X ≤ 2*t ∧
      γ*X ≤ (∫ x in V, (S t x)^2 * e (-(n:ℝ)*x)).re :=
    fun n hn => (inB n hn).2
  choose! t ht hv using witness
  let D := B.image Int.ofNat
  let cut := fun j : ℤ => t j.toNat
  have ok : ∀ j ∈ D, X ≤ 2 * cut j ∧ cut j ≤ X := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
    simp only [cut, Int.ofNat_eq_natCast, Int.toNat_natCast]
    exact ⟨(hv n hn).1,(Finset.mem_Icc.mp (ht n hn)).2⟩
  have mass := hN X (by omega) D cut ok
  unfold D at mass
  rw [Finset.sum_image (fun i _ j _ h => Int.ofNat_injective h)] at mass
  simp only [cut, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.cast_natCast] at mass
  have low : (B.card:ℝ) * (γ*X/2)^2 ≤ C*(X:ℝ)^(13/5:ℝ)*Real.log X^12 := by
    refine le_trans ?_ mass
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    have loss := Sesame7.Moving.loss hx (Finset.mem_Icc.mp (ht n hn)).2
      (n:=n) (inB n hn).1 small (hv n hn).2
    exact pow_le_pow_left₀ (by positivity) loss 2
  have exp : (X:ℝ)^(13/5:ℝ) = (X:ℝ)^(3/5:ℝ) * (X:ℝ)^2 := by
    rw [show (13/5:ℝ) = 3/5 + 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_two]
  rw [exp] at low
  apply le_of_mul_le_mul_right _ (show 0 < (X:ℝ)^2 by positivity)
  linarith only [low]
