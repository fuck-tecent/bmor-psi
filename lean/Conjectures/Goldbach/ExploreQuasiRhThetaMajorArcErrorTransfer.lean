import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open MeasureTheory Set

-- The two generic estimates below are adapted from the verified
-- Conjectures.Goldbach.ExploreParametricMajorArcL4ExceptionalBound.
private theorem interval_indicator_eq_setIntegral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {A : Set ℝ} (hA : MeasurableSet A) (hsub : A ⊆ Icc 0 1) (g : ℝ → V) :
    (∫ x in (0 : ℝ)..1, A.indicator g x) = ∫ x in A, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator hA, inter_eq_right.mpr hsub]

private theorem minor_arc_bessel (S : ℝ → ℂ) (hS : Continuous S)
    {A : Set ℝ} (hA : MeasurableSet A) (hsub : A ⊆ Icc 0 1) (E : Finset ℤ) :
    (∑ k ∈ E, ‖∫ x in A, S x ^ 2 *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))‖ ^ 2)
      ≤ ∫ x in A, ‖S x‖ ^ 4 := by
  classical
  let f := A.indicator (fun x => S x ^ 2)
  have hc : Continuous (fun x => S x ^ 2) := hS.pow 2
  have hm : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    apply MemLp.indicator hA.nullMeasurableSet
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    exact ((hc.norm.pow 2).intervalIntegrable (μ := volume) 0 1).1
  have hcoef (k : ℤ) : fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) f k =
      ∫ x in A, S x ^ 2 *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul,
      ← interval_indicator_eq_setIntegral hA hsub]
    apply intervalIntegral.integral_congr
    intro x _
    by_cases hx : x ∈ A
    · simp only [f, indicator_of_mem hx, smul_eq_mul, fourier_coe_apply,
        Complex.ofReal_one, div_one, Int.cast_neg]
      rw [mul_comm]
      congr 2
      ring
    · simp [f, hx]
  have henergy : (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) = ∫ x in A, ‖S x‖ ^ 4 := by
    rw [← interval_indicator_eq_setIntegral hA hsub]
    apply intervalIntegral.integral_congr
    intro x _
    by_cases hx : x ∈ A
    · simp only [f, indicator_of_mem hx, norm_pow, ← pow_mul]
    · simp [f, hx]
  have hb := sum_le_hasSum E (fun i _ => sq_nonneg ‖fourierCoeffOn zero_lt_one f i‖)
    (hasSum_sq_fourierCoeffOn zero_lt_one hm)
  simpa only [hcoef, sub_zero, inv_one, one_smul, henergy] using hb


private theorem count_from_coefficients (E M : Finset ℕ) (δ B : ℝ) (hδ : 0 < δ)
    (r : ℕ → ℂ) (hl : ∀ k ∈ E \ M, δ ≤ ‖r k‖)
    (hb : (∑ k ∈ E \ M, ‖r k‖ ^ 2) ≤ B) :
    (E.card : ℝ) ≤ M.card + (1 / δ ^ 2) * B := by
  classical
  have hs : (E \ M).card * δ ^ 2 ≤ B := calc
    _ = ∑ _k ∈ E \ M, δ ^ 2 := by simp
    _ ≤ ∑ k ∈ E \ M, ‖r k‖ ^ 2 := Finset.sum_le_sum fun k hk =>
      pow_le_pow_left₀ hδ.le (hl k hk) 2
    _ ≤ B := hb
  have hc : (E.card : ℝ) ≤ (E \ M).card + M.card := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := E) (t := M))
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hδ)).2 hs
  linarith only [hc, show ((E \ M).card : ℝ) ≤ 1 / δ ^ 2 * B by
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hdiv]

theorem Conjectures.Goldbach.ExploreQuasiRhThetaMajorArcErrorTransfer : (letI := Classical.propDecidable;
∀ (X : ℕ) (Θ c₀ C_m B : ℝ) (m_arcs : Set ℝ) (E E_maj : Finset ℕ),
  16 ≤ X → ((1 : ℝ) / 2) ≤ Θ → Θ < 1 → 0 < c₀ → 0 ≤ C_m → 0 ≤ B →
  MeasurableSet m_arcs → m_arcs ⊆ Set.Icc (0 : ℝ) 1 →
  let maj_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ m_arcs;
  let S : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 X,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
  (∀ k ∈ E,
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (fun α : ℝ => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) = 0) →
  (∀ k ∈ E, k ∉ E_maj →
    ((3 : ℝ) / 8) * c₀ * (X : ℝ) ≤
      ‖MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume maj_arcs)
        (fun α : ℝ => ((S α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖) →
  MeasureTheory.integral
    (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
    (fun α : ℝ => ‖S α‖ ^ 4) ≤
      C_m * ((X : ℝ) ^ (2 * Θ + 1)) * ((Real.log (X : ℝ)) ^ B) →
  (E.card : ℝ) ≤
    (E_maj.card : ℝ) +
      (64 * C_m / (9 * (c₀ ^ 2))) * ((X : ℝ) ^ (2 * Θ - 1)) * ((Real.log (X : ℝ)) ^ B)) := by
  classical
  intro X Θ c₀ C_m B A E M hX _ _ hc hCm _ hA hsub maj S hzero hmaj hminor
  have hXp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  let δ : ℝ := (3/8:ℝ) * c₀ * (X:ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let f (k : ℕ) (x : ℝ) := (S x)^2 *
    Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(x:ℂ))
  have hS : Continuous S := by dsimp [S]; fun_prop
  have hcont (k : ℕ) : Continuous (f k) := by dsimp [f]; fun_prop
  have hlow (k : ℕ) (hk : k ∈ E \ M) : δ ≤ ‖∫ x in A, f k x‖ := by
    obtain ⟨hkE,hkM⟩ := Finset.mem_sdiff.mp hk
    have hfull : (∫ x in Icc (0:ℝ) 1, f k x) = 0 := hzero k hkE
    have hsplit : (∫ x in maj, f k x) = -(∫ x in A, f k x) := by
      rw [show maj = Icc 0 1 \ A from rfl, setIntegral_sdiff hA
        (hcont k).continuousOn.integrableOn_Icc hsub, hfull, zero_sub]
    have hm : δ ≤ ‖∫ x in maj, f k x‖ := hmaj k hkE hkM
    simpa only [hsplit,norm_neg] using hm
  have hB : (∑ k ∈ E \ M, ‖∫ x in A, f k x‖^2) ≤ ∫ x in A, ‖S x‖^4 := by
    let castZ : ℕ ↪ ℤ := ⟨fun n => (n:ℤ),Nat.cast_injective⟩
    have hb := minor_arc_bessel S hS hA hsub ((E \ M).map castZ)
    simpa only [Finset.sum_map,castZ,Function.Embedding.coeFn_mk,Int.cast_natCast,f] using hb
  have hb := count_from_coefficients E M δ _ hδ (fun k => ∫ x in A, f k x) hlow hB
  have hpow : (X:ℝ)^(2*Θ+1) = (X:ℝ)^(2*Θ-1) * (X:ℝ)^2 := by
    calc
      _ = (X:ℝ)^((2*Θ-1)+(2:ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hXp, Real.rpow_two]
  calc
    (E.card:ℝ) ≤ (M.card:ℝ) + (1/δ^2)*(∫ x in A, ‖S x‖^4) := hb
    _ ≤ (M.card:ℝ) + (1/δ^2)*(C_m * (X:ℝ)^(2*Θ+1) * (Real.log (X:ℝ))^B) := by
      have hscaled := mul_le_mul_of_nonneg_left hminor (show (0:ℝ) ≤ 1 / δ^2 by positivity)
      linarith only [hscaled]
    _ = _ := by
      rw [hpow]
      dsimp [δ]
      field_simp [hc.ne',hXp.ne']
      <;> ring
