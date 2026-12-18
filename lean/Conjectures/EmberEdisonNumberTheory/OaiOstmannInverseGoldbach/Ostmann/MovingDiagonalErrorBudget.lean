import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterTargetGaps
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SymbolicLineComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalDensityCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CRTFourier
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RealQuadraticPhase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticIntegerComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def integerTestValue {A : Type*} {n : ℕ} (value : A → ℤ)
    (F : MvPolynomial (Fin n) ℤ) (x : Fin n → A) : ℤ :=
  MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun j => value (x j)) F


theorem integer_polynomial_symbolic_comparison_le {A I : Type*} [Fintype A] [Fintype I]
    {n : ℕ} (value : A → ℤ) (hinj : Function.Injective value)
    (F : I → MvPolynomial (Fin n) ℤ)
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (α : ℝ) (hα : 0 ≤ α) (hmax : ∀ i a, μ i a ≤ α)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (ν : ℕ → ℝ) (hν : ∀ p ∈ P, 0 ≤ ν p) (hνmass : ∑ p ∈ P, ν p = 1)
    (β V H : ℝ) (hβ : 0 ≤ β) (hV : 0 < V) (hH : 1 ≤ H)
    (hνmax : ∀ p ∈ P, ν p ≤ β) (hsize : ∀ p ∈ P, V ≤ Real.log (p : ℝ))
    (hvalue : ∀ i x, |(integerTestValue value (F i) x : ℝ)| ≤ H)
    (Ψ : (Fin n → A) → ℕ → (I → Bool) → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hΨ : ∀ x p v, ‖Ψ x p v‖ ≤ B) :
    ‖∑ x, ∑ p ∈ P, ((productPrior μ x * ν p : ℝ) : ℂ) *
      (Ψ x p (fun i => arithmeticTestFlag (p ∣ (integerTestValue value (F i) x).natAbs)) -
        Ψ x p (fun i => arithmeticTestFlag (F i = 0)))‖ ≤
      2 * B * ∑ i, (((F i).totalDegree : ℝ) * α + (Real.log H / V) * β) := by
  classical
  let Q : I → MvPolynomial (Fin n) ℚ := fun i => MvPolynomial.map (Int.castRingHom ℚ) (F i)
  let N : I → (Fin n → A) → ℕ := fun i x => (integerTestValue value (F i) x).natAbs
  have hzero (i : I) (x : Fin n → A) : N i x = 0 ↔
      MvPolynomial.eval (fun j => (value (x j) : ℚ)) (Q i) = 0 := by
    dsimp only [N, Q, integerTestValue]
    rw [integerPolynomial_rational_eval]
    simp only [Int.natAbs_eq_zero, Int.cast_eq_zero]
  have hcard (i : I) (x : Fin n → A) (hx : N i x ≠ 0) :
      ((P.filter fun p => p ∣ N i x).card : ℝ) ≤ Real.log H / V := by
    have hz : integerTestValue value (F i) x ≠ 0 := by
      intro hz
      apply hx
      simp only [N, hz, Int.natAbs_zero]
    exact int_prime_divisor_card_le P _ hz hprime V H hV hsize (hvalue i x)
  have hk : 0 ≤ Real.log H / V := div_nonneg (Real.log_nonneg hH) hV.le
  have h := polynomial_symbolic_comparison_le (fun a => (value a : ℚ))
    (Int.cast_injective.comp hinj) Q μ hμ hmass α hα hmax P ν hν hνmass N hzero
    β (Real.log H / V) hβ hk hνmax hcard Ψ B hB hΨ
  have hflag (i : I) : arithmeticTestFlag (Q i = 0) = arithmeticTestFlag (F i = 0) :=
    congrArg arithmeticTestFlag (propext (integerPolynomial_rational_zero_iff (F i)))
  have hdegree (i : I) : (Q i).totalDegree = (F i).totalDegree :=
    integerPolynomial_rational_degree (F i)
  simpa only [hflag, hdegree, N] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PeriodicIntervalPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem weighted_periodic_linear_shift_bound (q : ℕ) [NeZero q]
    (f : ZMod q → ℂ) (A α : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u, ‖additiveFourier f u‖ ≤ A) (w : ℕ → ℂ) (M N : ℕ) :
    ‖∑ n ∈ Finset.range N, w n *
      (f ((n + M : ℕ) : ZMod q) * realAdditivePhase α ^ (n + M))‖ ≤
      discreteVariation w N * (2 * A * ((N : ℝ) + q * (1 + Real.log q))) := by
  have ht (u : ZMod q) : ‖additiveFourier (fun x => f (x + (M : ZMod q))) u‖ ≤ A := by
    rw [additiveFourier_add_right, norm_mul]
    have hc : ‖ZMod.stdAddChar ((M : ZMod q) * u)‖ = 1 := by simp [ZMod.stdAddChar_apply]
    rw [hc, one_mul]
    exact hf u
  have heq : (∑ n ∈ Finset.range N, w n *
      (f ((n + M : ℕ) : ZMod q) * realAdditivePhase α ^ (n + M))) =
      realAdditivePhase α ^ M * ∑ n ∈ Finset.range N, w n *
        ((fun x : ZMod q => f (x + (M : ZMod q))) (n : ZMod q) * realAdditivePhase α ^ n) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [pow_add, Nat.cast_add]
    ring
  rw [heq, norm_mul, norm_pow, norm_realAdditivePhase, one_pow, one_mul]
  exact weighted_periodic_linear_phase_bound q _ A α hA ht w N

theorem periodic_grid_cost_le_square (q : ℕ) [NeZero q] :
    (q : ℝ) * (1 + Real.log q) ≤ (q : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hl := Real.log_le_sub_one_of_pos hq
  nlinarith

theorem weighted_periodic_linear_shift_long_bound (q : ℕ) [NeZero q]
    (f : ZMod q → ℂ) (A α : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u, ‖additiveFourier f u‖ ≤ A) (w : ℕ → ℂ) (M N : ℕ)
    (hN : q ^ 2 ≤ N) :
    ‖∑ n ∈ Finset.range N, w n *
      (f ((n + M : ℕ) : ZMod q) * realAdditivePhase α ^ (n + M))‖ ≤
      discreteVariation w N * (4 * A * N) := by
  apply (weighted_periodic_linear_shift_bound q f A α hA hf w M N).trans
  apply mul_le_mul_of_nonneg_left _ (by unfold discreteVariation; positivity)
  have hN' : (q : ℝ) ^ 2 ≤ N := by exact_mod_cast hN
  have hg := periodic_grid_cost_le_square q
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/CRTPhaseLift.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem crt_translation_phase {d M : ℕ} [NeZero d] [NeZero M]
    (h : d.Coprime M) (t : ZMod M) (h₀ u : ℤ)
    (hlift : (d : ℤ) ∣ (t.val : ℤ) + (M : ℤ) * h₀) :
    ZMod.stdAddChar (t * ((d : ZMod M)⁻¹ * (u : ZMod M))) =
      realAdditivePhase ((((t.val : ℝ) / M + h₀) * u) / d) := by
  obtain ⟨k, hk⟩ := hlift
  have hd : IsUnit (d : ZMod M) := (ZMod.isUnit_iff_coprime d M).mpr h
  have hkmod : (d : ZMod M) * (k : ZMod M) = t := by
    have hh := congrArg (fun z : ℤ => (z : ZMod M)) hk
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero, ZMod.natCast_zmod_val] using hh.symm
  have hkinv : (d : ZMod M)⁻¹ * t = (k : ZMod M) := by
    rw [← hkmod, ← mul_assoc, ZMod.inv_mul_of_unit _ hd, one_mul]
  have harg : t * ((d : ZMod M)⁻¹ * (u : ZMod M)) = ((k * u : ℤ) : ZMod M) := by
    rw [Int.cast_mul, ← hkinv]
    ring
  have hkreal : (t.val : ℝ) + (M : ℝ) * h₀ = (d : ℝ) * k := by exact_mod_cast hk
  have hreal : (((t.val : ℝ) / M + h₀) * u) / d = ((k * u : ℤ) : ℝ) / M := by
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
    have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
    calc
      _ = ((t.val : ℝ) + M * h₀) * u / ((M : ℝ) * d) := by field_simp
      _ = _ := by rw [hkreal]; push_cast; field_simp
  rw [harg, hreal, ZMod.stdAddChar_coe]
  unfold realAdditivePhase
  congr 1
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFinalGap.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter Asymptotics


theorem eventually_polynomial_scale_log_margin (B C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      B + C * Real.log ((k : ℝ) ^ 4) < δ * Real.log ((2 : ℝ) ^ k) := by
  have hlog := (((Real.isLittleO_log_id_atTop.const_mul_left (4 * C)).add
    (isLittleO_const_id_atTop B)).bound
    (by positivity : 0 < δ * Real.log 2 / 2))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog,
    eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hk0] at hk
  rw [Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  have h := (le_abs_self _).trans hk
  have hpos : 0 < δ * Real.log 2 * (k : ℝ) := by positivity
  nlinarith


theorem eventually_moving_final_gap (Bs BD Bz C B : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      BD + 2 * Bs + (Bz + 16) * Real.log ((k : ℝ) ^ 4) + C + 2 * B + 2 <
        (7 / 20 : ℝ) * Real.log ((2 : ℝ) ^ k) := by
  filter_upwards [eventually_polynomial_scale_log_margin (BD + 2 * Bs + C + 2 * B + 2)
    (Bz + 16) (7 / 20) (by norm_num)] with k hk
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingStatisticDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem eventually_bulk_exp_margin (k : ℕ) (hk : 0 < k) (K a b : ℝ)
    (hK : 0 ≤ K) (hab : a < b) :
    ∀ᶠ L : ℝ in atTop, K * Real.exp (a * spectatorBulkCount k L) ≤
      Real.exp (b * spectatorBulkCount k L) := by
  filter_upwards [(spectatorBulkCount_tendsto k hk).eventually
    (eventually_ge_atTop (Real.log (K + 1) / (b - a)))] with L hL
  have hmargin := (div_le_iff₀ (sub_pos.mpr hab)).mp hL
  calc
    _ ≤ (K + 1) * Real.exp (a * spectatorBulkCount k L) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (Real.log (K + 1) + a * spectatorBulkCount k L) := by
      rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem eventually_bulk_arithmetic_error (k : ℕ) (T : ℝ) :
    ∀ᶠ L : ℝ in atTop, Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) ≤
      Real.exp (-T * spectatorBulkCount k L) := by
  let C := max T 0 * (k : ℝ) ^ 4
  have hC : 0 ≤ C := mul_nonneg (le_max_right _ _) (by positivity)
  filter_upwards [arithmetic_exponent_absorption 0 (12 / 10000) 0 C 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (0 : ℝ)] with L hL hL0
  have hm : T * spectatorBulkCount k L ≤ C * L := by
    apply (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans
    exact (mul_le_mul_of_nonneg_left (spectatorBulkCount_upper k L hL0)
      (le_max_right _ _)).trans_eq (by dsimp only [C]; ring)
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one, one_mul] at hL
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hC hL0]

theorem eventually_scaled_bulk_arithmetic_error (k : ℕ) (hk : 0 < k)
    (K a T : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop,
      K * Real.exp (a * spectatorBulkCount k L) *
        Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) ≤
      Real.exp (-T * spectatorBulkCount k L) := by
  filter_upwards [eventually_bulk_arithmetic_error k (a + T + 1),
    eventually_bulk_exp_margin k hk K (-(T + 1)) (-T) hK (by linarith)] with L herror hmargin
  apply le_trans (mul_le_mul_of_nonneg_left herror
    (mul_nonneg hK (Real.exp_pos _).le))
  have heq : K * Real.exp (a * spectatorBulkCount k L) *
      Real.exp (-(a + T + 1) * spectatorBulkCount k L) =
      K * Real.exp (-(T + 1) * spectatorBulkCount k L) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rwa [heq]


theorem eventually_moving_statistic_decay (k : ℕ) (hk : 0 < k)
    (C K A badRate diagRate gain T : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hbad : A + badRate + diagRate < -T) (hgood : A - gain < -T) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ V : ℕ, (V : ℝ) ≤ Real.exp (A * m) → ∀ η : ℂ,
      ‖η‖ ^ 2 ≤ C * (2 * V + 1 : ℕ) * Real.exp 2 *
        (K * Real.exp (badRate * m) *
          (Real.exp (diagRate * m) + 5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L))) +
          Real.exp (-gain * m) + 5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L))) →
      ‖η‖ ^ 2 ≤ Real.exp (-T * m) := by
  let K₀ := 3 * C * Real.exp 2
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  filter_upwards [eventually_bulk_exp_margin k hk (4 * K₀ * K)
      (A + badRate + diagRate) (-T) (by positivity) hbad,
    eventually_bulk_exp_margin k hk (4 * K₀) (A - gain) (-T) (by positivity) hgood,
    eventually_scaled_bulk_arithmetic_error k hk (4 * (5 * K₀ * K)) (A + badRate) T (by positivity),
    eventually_scaled_bulk_arithmetic_error k hk (4 * (5 * K₀)) A T (by positivity)]
    with L h₁ h₃ h₂ h₄
  dsimp only
  intro V hV η hη
  let m := spectatorBulkCount k L
  have hmass : ((2 * V + 1 : ℕ) : ℝ) ≤ 3 * Real.exp (A * m) := by
    have he : 1 ≤ Real.exp (A * m) := Real.one_le_exp (mul_nonneg hA (Nat.cast_nonneg _))
    push_cast
    dsimp only [m] at he ⊢
    linarith
  have hupper := hη.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hC) (Real.exp_pos _).le)
    (by positivity))
  have heq : C * (3 * Real.exp (A * m)) * Real.exp 2 *
        (K * Real.exp (badRate * m) *
          (Real.exp (diagRate * m) + 5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L))) +
          Real.exp (-gain * m) + 5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L))) =
      K₀ * K * Real.exp ((A + badRate + diagRate) * m) +
      5 * K₀ * K * Real.exp ((A + badRate) * m) * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) +
      K₀ * Real.exp ((A - gain) * m) +
      5 * K₀ * Real.exp (A * m) * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := by
    dsimp only [K₀]
    simp only [add_mul, sub_mul, Real.exp_add, Real.exp_sub, Real.exp_neg, neg_mul]
    ring
  change ‖η‖ ^ 2 ≤ C * (3 * Real.exp (A * m)) * Real.exp 2 * _ at hupper
  rw [heq] at hupper
  dsimp only [m] at hupper
  nlinarith only [hupper, h₁, h₂, h₃, h₄]

theorem eventually_moving_statistic_decay_with_base (k : ℕ) (hk : 0 < k)
    (r C K A badRate D ε gain T : ℝ)
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hbad : A + r * badRate + (r * D + (Real.log 12 + 1) * r + ε) < -T)
    (hgood : A - gain < -T) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ V : ℕ, (V : ℝ) ≤ Real.exp (A * m) → ∀ Δ : ℝ, Δ ≤ D * m → ∀ η : ℂ,
      ‖η‖ ^ 2 ≤ C * (2 * V + 1 : ℕ) * Real.exp 2 *
        (K * Real.exp (r * m * badRate) *
          (Real.exp (r * Δ + (Real.log 12 + 1) * r * m + ε * m) +
            5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L))) +
          Real.exp (-gain * m) + 5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L))) →
      ‖η‖ ^ 2 ≤ Real.exp (-T * m) := by
  filter_upwards [eventually_moving_statistic_decay k hk C K A (r * badRate)
    (r * D + (Real.log 12 + 1) * r + ε) gain T hC hK hA hbad hgood] with L hd
  dsimp only at hd ⊢
  rw [show (r * badRate) * (spectatorBulkCount k L : ℝ) =
    r * spectatorBulkCount k L * badRate by ring] at hd
  intro V hV Δ hΔ η hη
  have hb : Real.exp (r * Δ + (Real.log 12 + 1) * r * spectatorBulkCount k L +
      ε * spectatorBulkCount k L) ≤
      Real.exp ((r * D + (Real.log 12 + 1) * r + ε) * spectatorBulkCount k L) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hΔ hr]
  let err := 5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L))
  have hi := mul_le_mul_of_nonneg_left (add_le_add hb (le_refl err))
    (mul_nonneg hK (Real.exp_pos (r * spectatorBulkCount k L * badRate)).le)
  have hi' := add_le_add
    (add_le_add hi (le_refl (Real.exp (-gain * spectatorBulkCount k L)))) (le_refl err)
  exact hd V hV η (hη.trans (mul_le_mul_of_nonneg_left hi'
    (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (Real.exp_pos 2).le)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingDiagonalErrorBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem moving_diagonal_four_term_bound (A bad D g e E : ℝ)
    (hA : 0 ≤ A) (hbad0 : 0 ≤ bad) (heD : e ≤ D) (heg : e ≤ g)
    (hbad : A * bad * D ≤ E) (hgood : A * g ≤ E) :
    A * (4 * (bad * (D + 5 * e) + g + 5 * e)) ≤ 48 * E := by
  have hb := mul_le_mul_of_nonneg_left heD (mul_nonneg hA hbad0)
  have hg := mul_le_mul_of_nonneg_left heg hA
  nlinarith only [hb, hg, hbad, hgood]

theorem eventual_moving_comparison_error (k : ℕ) (gain : ℝ) (hgain : 0 ≤ gain) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) ≤
        Real.exp (-gain * (spectatorBulkCount k L : ℝ)) := by
  filter_upwards [arithmetic_exponent_absorption 0 (12 / 10000) 0
    (gain * (k : ℝ) ^ 4) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (0 : ℝ)] with L h hL
  have hm := mul_le_mul_of_nonneg_left (spectatorBulkCount_upper k L hL) hgain
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one, one_mul] at h
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (mul_nonneg hgain (pow_nonneg (Nat.cast_nonneg k) 4)) hL]

theorem moving_diagonal_reserve (B r m E : ℝ) (hrm : Real.log 48 ≤ 3 * r * m)
    (hE : E ≤ 48 * Real.exp (-(2 * B + 6) * r * m)) :
    E ≤ Real.exp (-(2 * B + 3) * r * m) := by
  apply hE.trans
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 48), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end Ostmann

end OAI

end
