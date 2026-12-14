import Mathlib

open MeasureTheory Set

-- Continuous-function Bessel estimate from the accepted upstream transfer proof.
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


-- Finite Fourier expansion adapted from AlmostAllExceptionDensity.zero_from_pairs.
private noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private theorem phase_add (u v : ℝ) : phase (u + v) = phase u * phase v := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem fourier_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero
        (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private theorem zero_from_pairs (w : ℕ → ℝ) (n Y : ℕ)
    (hn : ∀ k j : ℕ, k + j = n → w k * w j = 0) :
    (∫ t in (0 : ℝ)..1,
      (∑ k ∈ Finset.Icc 1 Y, (w k : ℂ) * phase ((k : ℝ) * t))^2 *
        phase (-(n:ℝ)*t)) = 0 := by
  let I := Finset.Icc 1 Y
  let term := fun (k j : ℕ) (t : ℝ) =>
    ((w k : ℂ) * (w j : ℂ)) *
      phase (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by
    dsimp [term, phase]
    fun_prop
  have hpoint (t : ℝ) :
      (∑ k ∈ I, (w k : ℂ) * phase ((k : ℝ) * t)) ^ 2 *
          phase (-(n : ℝ) * t) =
        ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ =>
      Finset.sum_congr rfl (fun j _ => ?_))
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + j - n) * t =
        ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
      phase_add, phase_add]
    ring
  change (∫ t in (0:ℝ)..1,
    (∑ k ∈ I, (w k : ℂ) * phase ((k : ℝ) * t))^2 *
      phase (-(n:ℝ)*t)) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _)]
  apply Finset.sum_eq_zero
  intro k _
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => (hcont k j).intervalIntegrable _ _)]
  apply Finset.sum_eq_zero
  intro j _
  simp only [term, intervalIntegral.integral_const_mul, fourier_mode]
  by_cases heq : (k : ℤ) + j - n = 0
  · have hz : w k * w j = 0 := hn k j (by omega)
    simp only [heq, ite_true, mul_one]
    exact_mod_cast hz
  · simp [heq]

private theorem full_vanishes (w : ℕ → ℝ) (X k : ℕ)
    (hw : ∀ n, w n ≠ 0 → Nat.Prime n)
    (hk : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = k) :
    (∫ x in Icc (0 : ℝ) 1,
      (∑ i ∈ Finset.Icc 1 X, (w i : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) * (x : ℂ))) ^ 2 *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))) = 0 := by
  have hp (i j : ℕ) (hij : i + j = k) : w i * w j = 0 := by
    by_contra h
    exact hk ⟨i, j, hw i (left_ne_zero_of_mul h), hw j (right_ne_zero_of_mul h), hij⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine Eq.trans ?_ (zero_from_pairs w k X hp)
  apply intervalIntegral.integral_congr
  intro x _
  have hplus (i : ℕ) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) * (x : ℂ))
      = phase ((i : ℝ) * x) := by
    unfold phase
    congr 1
    push_cast
    ring
  have hminus : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))
      = phase (-(k : ℝ) * x) := by
    unfold phase
    congr 1
    push_cast
    ring
  simp only [hplus, hminus]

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

theorem Conjectures.Goldbach.ExploreParametricMajorArcL4ExceptionalBound : (letI := Classical.propDecidable;
∀ (X : ℕ) (w : ℕ → ℝ) (m_arcs : Set ℝ) (E E_maj : Finset ℕ) (Δ : ℝ),
  1 ≤ X → 0 < Δ →
  (∀ n : ℕ, w n ≠ 0 → Nat.Prime n) →
  MeasurableSet m_arcs →
  m_arcs ⊆ Set.Icc (0 : ℝ) 1 →
  (∀ k ∈ E, ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k) →
  let S_w : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 X,
      ((w n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
  let maj_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ m_arcs;
  (∀ k ∈ E, k ∉ E_maj →
    Δ ≤ ‖MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume maj_arcs)
          (fun α : ℝ =>
            ((S_w α) ^ 2) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖) →
  (E.card : ℝ) ≤
    (E_maj.card : ℝ) +
      (1 / (Δ ^ 2)) *
        MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
          (fun α : ℝ => ‖S_w α‖ ^ 4)) := by
  classical
  intro X w A E M δ _ hδ hw hA hsub hE S maj hmaj
  let f (k : ℕ) (x : ℝ) := (S x) ^ 2 *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))
  have hS : Continuous S := by dsimp [S]; fun_prop
  have hcont (k : ℕ) : Continuous (f k) := by dsimp [f]; fun_prop
  apply count_from_coefficients E M δ _ hδ (fun k => ∫ x in A, f k x)
  · intro k hk
    obtain ⟨hkE, hkM⟩ := Finset.mem_sdiff.mp hk
    have hfull : (∫ x in Icc (0 : ℝ) 1, f k x) = 0 :=
      full_vanishes w X k hw (hE k hkE)
    have hsplit : (∫ x in maj, f k x) = -(∫ x in A, f k x) := by
      rw [show maj = Icc 0 1 \ A from rfl, setIntegral_sdiff hA
        (hcont k).continuousOn.integrableOn_Icc hsub, hfull, zero_sub]
    have hm : δ ≤ ‖∫ x in maj, f k x‖ := hmaj k hkE hkM
    simpa only [hsplit, norm_neg] using hm
  · let castZ : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), Nat.cast_injective⟩
    have hb := minor_arc_bessel S hS hA hsub ((E \ M).map castZ)
    simpa only [Finset.sum_map, castZ, Function.Embedding.coeFn_mk, Int.cast_natCast, f] using hb
