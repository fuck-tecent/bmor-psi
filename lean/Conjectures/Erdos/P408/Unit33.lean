import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
noncomputable def primePoly (P : ℝ) (PS : Finset ℕ) {k : ℕ} (χ : DirichletCharacter ℂ k)
    (ξ t : ℝ) : ℂ :=
  (P : ℂ)⁻¹ * ∑ p ∈ PS, χ p * (p : ℂ) ^ (((t + ξ : ℝ) : ℂ) * Complex.I)
noncomputable def unmarkedPoly (d : Data K) {k : ℕ} (ψ : DirichletCharacter ℂ k) (t : ℝ) : ℂ :=
  (d.Hn : ℂ)⁻¹ * ∑ n ∈ d.nRange, d.β n * ψ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)
open scoped Classical in
noncomputable def sparseSet (x Z As P : ℝ) (PS : Finset ℕ) {k : ℕ}
    (χ : DirichletCharacter ℂ k) (ξ : ℝ) : Finset ℤ :=
  (Icc (-⌈Z⌉ - 1) ⌈Z⌉).filter fun m =>
    ∃ t : ℝ, (m : ℝ) ≤ t ∧ t ≤ m + 1 ∧ |t| ≤ Z ∧
      Real.log x ^ (-As) < ‖primePoly P PS χ ξ t‖
private theorem eventually_mul_rpow_mul_one_add_log_le {a b: ℝ} (hab: a < b) (c: ℝ) :
    ∀ᶠ x : ℝ in atTop,
      c * Real.log x ^ a * (1 + Real.log (Real.log x)) ≤ Real.log x ^ b := by
  set ε := (b - a) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hLε := (tendsto_rpow_atTop hε0).comp Real.tendsto_log_atTop
  filter_upwards [hLε.eventually_ge_atTop (|c| * (1 + ε⁻¹)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
  have hx' : |c| * (1 + ε⁻¹) ≤ Real.log x ^ ε := hx
  have hL0 : 0 < Real.log x := by linarith
  have h1 : 1 ≤ Real.log x ^ ε := Real.one_le_rpow hL hε0.le
  have hlog : Real.log (Real.log x) ≤ Real.log x ^ ε / ε := Real.log_le_rpow_div hL0.le hε0
  have hlog0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL
  have hLa : 0 ≤ Real.log x ^ a := by positivity
  have h2 : 1 + Real.log (Real.log x) ≤ (1 + ε⁻¹) * Real.log x ^ ε := by
    rw [div_eq_mul_inv] at hlog
    nlinarith
  calc c * Real.log x ^ a * (1 + Real.log (Real.log x))
      ≤ |c| * Real.log x ^ a * ((1 + ε⁻¹) * Real.log x ^ ε) := by
        gcongr
        exact le_abs_self c
    _ = |c| * (1 + ε⁻¹) * Real.log x ^ a * Real.log x ^ ε := by ring
    _ ≤ Real.log x ^ ε * Real.log x ^ a * Real.log x ^ ε := by gcongr
    _ = Real.log x ^ b := by
        rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, hε]
        ring_nf
private theorem norm_natCast_cpow_ofReal_mul_I {n: ℕ} (hn: 0 < n) (t: ℝ) :
    ‖(n : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp
private theorem natCast_cpow_mul_I_mul_conj_cpow {n: ℕ} (hn: n ≠ 0) (a b: ℝ) :
    (n : ℂ) ^ ((a : ℂ) * Complex.I) * starRingEnd ℂ ((n : ℂ) ^ ((b : ℂ) * Complex.I)) =
      (n : ℂ) ^ (((a - b : ℝ) : ℂ) * Complex.I) := by
  rw [natCast_cpow_mul_I hn, natCast_cpow_mul_I hn, natCast_cpow_mul_I hn, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring
private theorem natCast_prod_cpow {ι: Type*} (s: Finset ι) (f: ι → ℕ) (z: ℂ) :
    ((∏ i ∈ s, f i : ℕ) : ℂ) ^ z = ∏ i ∈ s, (f i : ℂ) ^ z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [prod_cons, prod_cons, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih]
private theorem card_filter_prod_eq_le {S: Finset ℕ} (hS: ∀ p ∈ S, p.Prime) (j n: ℕ) :
    #{q ∈ Fintype.piFinset (fun _ : Fin j => S) | ∏ i, q i = n} ≤ j ^ j := by
  rcases (filter (fun q : Fin j → ℕ => ∏ i, q i = n)
    (Fintype.piFinset fun _ : Fin j => S)).eq_empty_or_nonempty with h | ⟨q₀, hq₀⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  rw [mem_filter, Fintype.mem_piFinset] at hq₀
  calc #{q ∈ Fintype.piFinset (fun _ : Fin j => S) | ∏ i, q i = n}
      ≤ #(Fintype.piFinset fun _ : Fin j => univ.image q₀) := by
        refine card_le_card fun q hq => ?_
        rw [mem_filter, Fintype.mem_piFinset] at hq
        rw [Fintype.mem_piFinset]
        intro i
        have hp := hS _ (hq.1 i)
        have hdvd : q i ∣ ∏ k, q₀ k := hq₀.2 ▸ hq.2 ▸ dvd_prod_of_mem q (mem_univ i)
        obtain ⟨k, -, hk⟩ := (hp.prime.dvd_finsetProd_iff q₀).1 hdvd
        rw [(Nat.prime_dvd_prime_iff_eq hp (hS _ (hq₀.1 k))).1 hk]
        exact mem_image_of_mem q₀ (mem_univ k)
    _ = #(univ.image q₀) ^ j := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    _ ≤ j ^ j := Nat.pow_le_pow_left (card_image_le.trans (by simp)) j
noncomputable def primePowCoeff (P : ℝ) (PS : Finset ℕ) {k : ℕ} (χ : DirichletCharacter ℂ k)
    (ξ : ℝ) (j n : ℕ) : ℂ :=
  (P : ℂ)⁻¹ ^ j * ∑ q ∈ Fintype.piFinset (fun _ : Fin j => PS) with ∏ i, q i = n,
    ∏ i, χ (q i) * (q i : ℂ) ^ ((ξ : ℂ) * Complex.I)
theorem primePoly_pow_eq {P: ℝ} {PS: Finset ℕ} {k: ℕ} (χ: DirichletCharacter ℂ k)
    (ξ t : ℝ) {j N : ℕ} (hPS : ∀ p ∈ PS, p ≠ 0)
    (hN : ∀ q ∈ Fintype.piFinset (fun _ : Fin j => PS), ∏ i, q i ∈ Icc 1 N) :
    primePoly P PS χ ξ t ^ j =
      ∑ n ∈ Icc 1 N, primePowCoeff P PS χ ξ j n * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hterm : ∀ q ∈ Fintype.piFinset (fun _ : Fin j => PS),
      ∏ i, χ (q i) * (q i : ℂ) ^ (((t + ξ : ℝ) : ℂ) * Complex.I) =
        (∏ i, χ (q i) * (q i : ℂ) ^ ((ξ : ℂ) * Complex.I)) *
          ((∏ i, q i : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
    intro q hq
    rw [Fintype.mem_piFinset] at hq
    rw [natCast_prod_cpow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [show ((t + ξ : ℝ) : ℂ) * Complex.I = (ξ : ℂ) * Complex.I + (t : ℂ) * Complex.I by
      push_cast; ring, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (hPS _ (hq i)))]
    ring
  unfold primePoly primePowCoeff
  rw [mul_pow, sum_pow', sum_congr rfl hterm, mul_sum,
    ← sum_fiberwise_of_maps_to hN]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_assoc, sum_mul, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [(mem_filter.1 hq).2]
theorem sum_norm_primePowCoeff_sq_le {P: ℝ} {PS: Finset ℕ} {k: ℕ}
    (χ : DirichletCharacter ℂ k) (ξ : ℝ) {j N : ℕ} (hP : 0 < P) (hPS : ∀ p ∈ PS, p.Prime)
    (hN : ∀ q ∈ Fintype.piFinset (fun _ : Fin j => PS), ∏ i, q i ∈ Icc 1 N) :
    ∑ n ∈ Icc 1 N, ‖primePowCoeff P PS χ ξ j n‖ ^ 2 ≤
      (j : ℝ) ^ j * (#PS : ℝ) ^ j / P ^ (2 * j) := by
  set F : ℕ → Finset (Fin j → ℕ) := fun n =>
    {q ∈ Fintype.piFinset (fun _ : Fin j => PS) | ∏ i, q i = n}
  have hc : ∀ n, ‖primePowCoeff P PS χ ξ j n‖ ≤ #(F n) / P ^ j := by
    intro n
    unfold primePowCoeff
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le,
      inv_pow, div_eq_inv_mul]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_le_sum fun q hq => ?_
    rw [mem_filter, Fintype.mem_piFinset] at hq
    rw [norm_prod]
    refine prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [norm_mul, norm_natCast_cpow_ofReal_mul_I (hPS _ (hq.1 i)).pos, mul_one]
    exact DirichletCharacter.norm_le_one χ _
  have hcard : ∑ n ∈ Icc 1 N, (#(F n) : ℝ) = (#PS : ℝ) ^ j := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise hN, Fintype.card_piFinset, prod_const,
      card_univ, Fintype.card_fin, Nat.cast_pow]
  calc ∑ n ∈ Icc 1 N, ‖primePowCoeff P PS χ ξ j n‖ ^ 2
      ≤ ∑ n ∈ Icc 1 N, (j : ℝ) ^ j * #(F n) / P ^ (2 * j) := by
        refine sum_le_sum fun n _ => ?_
        have hF : (#(F n) : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast card_filter_prod_eq_le hPS j n
        calc ‖primePowCoeff P PS χ ξ j n‖ ^ 2 ≤ (#(F n) / P ^ j) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hc n) 2
          _ = #(F n) * #(F n) / P ^ (2 * j) := by rw [div_pow, ← pow_mul, mul_comm j]; ring
          _ ≤ (j : ℝ) ^ j * #(F n) / P ^ (2 * j) := by gcongr
    _ = (j : ℝ) ^ j * (#PS : ℝ) ^ j / P ^ (2 * j) := by
        rw [← sum_div, ← mul_sum, hcard]
theorem card_mul_pow_le_of_separated {P Z η: ℝ} {PS: Finset ℕ} {k: ℕ}
    (χ : DirichletCharacter ℂ k) (ξ : ℝ) {j : ℕ} (hP : 1 ≤ P)
    (hPS : ∀ p ∈ PS, p.Prime ∧ (p : ℝ) < 2 * P) (hj : (2 * P) ^ j ≤ 2 * Z) (hη : 0 ≤ η)
    (T : Finset ℝ) (hT : ∀ t ∈ T, |t| ≤ Z) (hsep : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → 1 ≤ |t - s|)
    (hTη : ∀ t ∈ T, η < ‖primePoly P PS χ ξ t‖) :
    #T * η ^ (2 * j) ≤ 2 * (2 * Z + 1 + 16 * Z * (1 + Real.log (2 * Z))) *
      (1 + Real.log (2 * Z)) ^ 2 * ((j : ℝ) ^ j * 3 ^ j / P ^ j) := by
  set N := ⌊(2 * P) ^ j⌋₊
  have h2P : 1 ≤ 2 * P := by linarith
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff _).2 (one_le_pow₀ h2P)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNZ : (N : ℝ) ≤ 2 * Z := (Nat.floor_le (by positivity)).trans hj
  have hlogN : Real.log N ≤ Real.log (2 * Z) := Real.log_le_log hNpos hNZ
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hZ : 0 ≤ Z := by linarith
  have hmaps : ∀ q ∈ Fintype.piFinset (fun _ : Fin j => PS), ∏ i, q i ∈ Icc 1 N := by
    intro q hq
    rw [Fintype.mem_piFinset] at hq
    rw [mem_Icc]
    refine ⟨Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => (hPS _ (hq i)).1.ne_zero),
      Nat.le_floor ?_⟩
    rw [Nat.cast_prod]
    calc ∏ i, ((q i : ℕ) : ℝ) ≤ ∏ _i : Fin j, 2 * P :=
          prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hPS _ (hq i)).2.le
      _ = (2 * P) ^ j := by rw [prod_const, card_univ, Fintype.card_fin]
  have hcardPS : (#PS : ℝ) ≤ 3 * P := by
    have hsub : PS ⊆ range ⌈2 * P⌉₊ := fun p hp => mem_range.2 (Nat.lt_ceil.2 (hPS p hp).2)
    have h₁ := Nat.ceil_lt_add_one (show 0 ≤ 2 * P by linarith)
    have h₂ : (#PS : ℝ) ≤ ⌈2 * P⌉₊ := by
      exact_mod_cast (card_le_card hsub).trans (card_range _).le
    linarith
  have hcoef : ∑ n ∈ Icc 1 N, ‖primePowCoeff P PS χ ξ j n‖ ^ 2 ≤
      (j : ℝ) ^ j * 3 ^ j / P ^ j := by
    refine (sum_norm_primePowCoeff_sq_le χ ξ (by linarith) (fun p hp => (hPS p hp).1)
      hmaps).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (j : ℝ) ^ j * (#PS : ℝ) ^ j * P ^ j ≤ (j : ℝ) ^ j * (3 * P) ^ j * P ^ j := by gcongr
      _ = (j : ℝ) ^ j * 3 ^ j * P ^ (2 * j) := by ring
  have hpt : ∀ t ∈ T, η ^ (2 * j) ≤
      ‖∑ n ∈ Icc 1 N, primePowCoeff P PS χ ξ j n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
    intro t ht
    rw [← primePoly_pow_eq χ ξ t (fun p hp => (hPS p hp).1.ne_zero) hmaps, norm_pow,
      ← pow_mul, mul_comm j]
    exact pow_le_pow_left₀ hη (hTη t ht).le _
  calc #T * η ^ (2 * j) = ∑ t ∈ T, η ^ (2 * j) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ T,
        ‖∑ n ∈ Icc 1 N, primePowCoeff P PS χ ξ j n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 :=
        sum_le_sum hpt
    _ ≤ 2 * (Z - -Z + 1 + 8 * N * (1 + Real.log N)) * (1 + Real.log N) ^ 2 *
        ∑ n ∈ Icc 1 N, ‖primePowCoeff P PS χ ξ j n‖ ^ 2 :=
        sum_norm_dirichlet_sq_le N _ (neg_le_self hZ) T (fun t ht => abs_le.1 (hT t ht)) hsep
    _ ≤ _ := by
        have hlog2Z : 0 ≤ Real.log (2 * Z) := hlogN0.trans hlogN
        have h₁ : Z - -Z + 1 + 8 * N * (1 + Real.log N) ≤
            2 * Z + 1 + 16 * Z * (1 + Real.log (2 * Z)) := by nlinarith
        have h₂ : (1 + Real.log N) ^ 2 ≤ (1 + Real.log (2 * Z)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ two_pos.le) h₂
          (by positivity) (by nlinarith)) hcoef (sum_nonneg fun n _ => by positivity)
          (mul_nonneg (mul_nonneg two_pos.le (by nlinarith [mul_nonneg hZ hlog2Z]))
            (sq_nonneg _))
private theorem one_le_abs_sub_of_emod_two_eq {m m' : ℤ} (hmm' : m ≠ m') (hpar: m % 2 = m' % 2)
    {t t' : ℝ} (ht : (m : ℝ) ≤ t ∧ t ≤ m + 1) (ht' : (m' : ℝ) ≤ t' ∧ t' ≤ m' + 1) :
    1 ≤ |t - t'| := by
  rcases lt_or_gt_of_ne hmm' with h | h
  · have h₂ : (m : ℝ) + 2 ≤ m' := by exact_mod_cast (show m + 2 ≤ m' by omega)
    rw [abs_sub_comm]
    exact le_abs.2 (Or.inl (by linarith))
  · have h₂ : (m' : ℝ) + 2 ≤ m := by exact_mod_cast (show m' + 2 ≤ m by omega)
    exact le_abs.2 (Or.inl (by linarith))
theorem card_sparseSet_mul_pow_le {x Z As P: ℝ} {PS: Finset ℕ} {k: ℕ}
    (χ : DirichletCharacter ℂ k) (ξ : ℝ) {j : ℕ} (hx : 0 ≤ Real.log x) (hP : 1 ≤ P)
    (hPS : ∀ p ∈ PS, p.Prime ∧ (p : ℝ) < 2 * P) (hj : (2 * P) ^ j ≤ 2 * Z) :
    #(sparseSet x Z As P PS χ ξ) * (Real.log x ^ (-As)) ^ (2 * j) ≤
      2 * (2 * (2 * Z + 1 + 16 * Z * (1 + Real.log (2 * Z))) *
        (1 + Real.log (2 * Z)) ^ 2 * ((j : ℝ) ^ j * 3 ^ j / P ^ j)) := by
  set S := sparseSet x Z As P PS χ ξ
  have hex : ∀ m : ℤ, ∃ t : ℝ, m ∈ S → (m : ℝ) ≤ t ∧ t ≤ m + 1 ∧ |t| ≤ Z ∧
      Real.log x ^ (-As) < ‖primePoly P PS χ ξ t‖ := by
    intro m
    by_cases hm : m ∈ S
    · simp only [S, sparseSet, mem_filter] at hm
      obtain ⟨t, ht⟩ := hm.2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose t ht using hex
  have hclass : ∀ C ⊆ S, (∀ m ∈ C, ∀ m' ∈ C, m % 2 = m' % 2) →
      #C * (Real.log x ^ (-As)) ^ (2 * j) ≤
        2 * (2 * Z + 1 + 16 * Z * (1 + Real.log (2 * Z))) *
          (1 + Real.log (2 * Z)) ^ 2 * ((j : ℝ) ^ j * 3 ^ j / P ^ j) := by
    intro C hC hpar
    have hsep : ∀ m ∈ C, ∀ m' ∈ C, m ≠ m' → 1 ≤ |t m - t m'| := fun m hm m' hm' hne =>
      one_le_abs_sub_of_emod_two_eq hne (hpar m hm m' hm') ⟨(ht m (hC hm)).1,
        (ht m (hC hm)).2.1⟩ ⟨(ht m' (hC hm')).1, (ht m' (hC hm')).2.1⟩
    have hinj : Set.InjOn t C := by
      intro m hm m' hm' h
      by_contra hne
      have := hsep m hm m' hm' hne
      rw [h, sub_self, abs_zero] at this
      linarith
    rw [← card_image_of_injOn hinj]
    refine card_mul_pow_le_of_separated χ ξ hP hPS hj (Real.rpow_nonneg hx _) _ ?_ ?_ ?_
    · intro s hs
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hs
      exact (ht m (hC hm)).2.2.1
    · intro s hs s' hs' hne
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hs
      obtain ⟨m', hm', rfl⟩ := mem_image.1 hs'
      exact hsep m hm m' hm' fun h => hne (h ▸ rfl)
    · intro s hs
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hs
      exact (ht m (hC hm)).2.2.2
  have h₀ := hclass _ (filter_subset (fun m : ℤ => m % 2 = 0) S) fun m hm m' hm' => by
    rw [(mem_filter.1 hm).2, (mem_filter.1 hm').2]
  have h₁ := hclass _ (filter_subset (fun m : ℤ => ¬m % 2 = 0) S) fun m hm m' hm' => by
    have := (mem_filter.1 hm).2
    have := (mem_filter.1 hm').2
    omega
  rw [← card_filter_add_card_filter_not (s := S) (fun m : ℤ => m % 2 = 0), Nat.cast_add, add_mul]
  linarith
theorem one_le_two_mul_and_log_le_of_admissible {C CX alo ahi g B x: ℝ} {d: Data K}
    (hd : Admissible C CX alo ahi g x d) (hx : 0 < x) (hL : 1 ≤ Real.log x)
    (hE : (Real.log (4 * max CX 1) + |B|) * (1 + Real.log (Real.log x)) ≤ Real.log x) :
    1 ≤ 2 * (2 * d.X * Real.log x ^ B) ∧
      Real.log (2 * (2 * d.X * Real.log x ^ B)) ≤ 2 * Real.log x := by
  set L := Real.log x
  set M := max CX 1
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hHm : 0 < d.Hm := (Real.rpow_pos_of_pos hx _).trans_le hd.Hm_ge
  have hHn : 0 < d.Hn := (Real.rpow_pos_of_pos hx _).trans_le hd.Hn_ge
  have hX : 0 < d.X := mul_pos hHm hHn
  have hCX : 0 < CX := by
    by_contra h
    have := hd.X_le
    nlinarith [mul_pos hHm hHn]
  have hM1 : 1 ≤ M := le_max_right _ _
  have hCXM : CX ≤ M := le_max_left _ _
  have hXup : d.X ≤ M * x := hd.X_le.trans (by gcongr)
  have hXlo : x / M ≤ d.X := (div_le_div_of_nonneg_left hx.le hCX hCXM).trans hd.X_ge
  have hlog4M : 0 ≤ Real.log (4 * M) := Real.log_nonneg (by linarith)
  have hBL : Real.log (4 * M) + |B| * Real.log L ≤ L := by
    nlinarith [mul_nonneg hlog4M hlogL, abs_nonneg B]
  have h4ML : 4 * M * L ^ |B| ≤ x := by
    have h : 4 * M * L ^ |B| = Real.exp (Real.log (4 * M) + |B| * Real.log L) := by
      rw [Real.exp_add, Real.exp_log (by positivity), Real.rpow_def_of_pos hL0, mul_comm |B|]
    rw [h]
    calc Real.exp (Real.log (4 * M) + |B| * Real.log L) ≤ Real.exp L := Real.exp_le_exp.2 hBL
      _ = x := Real.exp_log hx
  have hLB : 0 < L ^ |B| := by positivity
  constructor
  · have hLB' : (L ^ |B|)⁻¹ ≤ L ^ B := by
      rw [← Real.rpow_neg hL0.le]
      exact Real.rpow_le_rpow_of_exponent_le hL (neg_abs_le B)
    have h₁ : 1 ≤ 4 * (x / M) * (L ^ |B|)⁻¹ := by
      rw [show 4 * (x / M) * (L ^ |B|)⁻¹ = 4 * x / (M * L ^ |B|) by field_simp,
        le_div_iff₀ (by positivity), one_mul]
      linarith
    calc (1 : ℝ) ≤ 4 * (x / M) * (L ^ |B|)⁻¹ := h₁
      _ ≤ 4 * d.X * L ^ B := by gcongr
      _ = 2 * (2 * d.X * L ^ B) := by ring
  · have h₁ : L ^ B ≤ L ^ |B| := Real.rpow_le_rpow_of_exponent_le hL (le_abs_self B)
    have h₂ : 2 * (2 * d.X * L ^ B) ≤ x * x :=
      calc 2 * (2 * d.X * L ^ B) = 4 * d.X * L ^ B := by ring
        _ ≤ 4 * (M * x) * L ^ |B| := by gcongr
        _ = (4 * M * L ^ |B|) * x := by ring
        _ ≤ x * x := by gcongr
    calc Real.log (2 * (2 * d.X * L ^ B)) ≤ Real.log (x * x) :=
          Real.log_le_log (by positivity) h₂
      _ = 2 * L := by rw [Real.log_mul hx.ne' hx.ne']; ring
private theorem exists_pow_le_two_mul {L P Z alo: ℝ} (hL: 1 ≤ L) (hP: 1 ≤ P) (h2Z: 1 ≤ 2 * Z)
    (hlog2Z : Real.log (2 * Z) ≤ 2 * L) (hlog2P : L ^ alo ≤ Real.log (2 * P)) :
    ∃ j : ℕ, (2 * P) ^ j ≤ 2 * Z ∧ Z / P ^ j ≤ 2 ^ j * P ∧ (j : ℝ) ≤ 2 * L ^ (1 - alo) := by
  have hL0 : 0 < L := by linarith
  have hLalo : 0 < L ^ alo := by positivity
  have hlogP0 : 0 < Real.log (2 * P) := hLalo.trans_le hlog2P
  have hratio : 0 ≤ Real.log (2 * Z) / Real.log (2 * P) :=
    div_nonneg (Real.log_nonneg h2Z) hlogP0.le
  have hpow : ∀ r : ℕ, (2 * P) ^ r = Real.exp (r * Real.log (2 * P)) := fun r => by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  refine ⟨⌊Real.log (2 * Z) / Real.log (2 * P)⌋₊, ?_, ?_, ?_⟩
  · have h := (le_div_iff₀ hlogP0).1 (Nat.floor_le hratio)
    calc (2 * P) ^ ⌊Real.log (2 * Z) / Real.log (2 * P)⌋₊
        = Real.exp (⌊Real.log (2 * Z) / Real.log (2 * P)⌋₊ * Real.log (2 * P)) := hpow _
      _ ≤ Real.exp (Real.log (2 * Z)) := Real.exp_le_exp.2 h
      _ = 2 * Z := Real.exp_log (by linarith)
  · have h := (div_lt_iff₀ hlogP0).1 (Nat.lt_floor_add_one
      (Real.log (2 * Z) / Real.log (2 * P)))
    have h' : 2 * Z < (2 * P) ^ (⌊Real.log (2 * Z) / Real.log (2 * P)⌋₊ + 1) := by
      calc 2 * Z = Real.exp (Real.log (2 * Z)) := (Real.exp_log (by linarith)).symm
        _ < Real.exp ((⌊Real.log (2 * Z) / Real.log (2 * P)⌋₊ + 1 : ℕ) * Real.log (2 * P)) := by
          push_cast
          exact Real.exp_lt_exp.2 h
        _ = _ := (hpow _).symm
    rw [div_le_iff₀ (by positivity)]
    rw [pow_succ, mul_pow] at h'
    nlinarith
  · calc (⌊Real.log (2 * Z) / Real.log (2 * P)⌋₊ : ℝ)
        ≤ Real.log (2 * Z) / Real.log (2 * P) := Nat.floor_le hratio
      _ ≤ 2 * L / L ^ alo := div_le_div₀ (by positivity) hlog2Z hLalo hlog2P
      _ = 2 * L ^ (1 - alo) := by rw [Real.rpow_sub hL0, Real.rpow_one, mul_div_assoc]
private theorem le_of_mul_rpow_neg_pow_le {L P Z y As c: ℝ} {j: ℕ} (hL: 1 ≤ L) (hP: 1 ≤ P)
    (h2Z : 1 ≤ 2 * Z) (hy1 : 1 ≤ y) (hy : y ≤ 3 * L) (hjL : (j : ℝ) ≤ 2 * L)
    (hj : Z / P ^ j ≤ 2 ^ j * P)
    (hc : c * (L ^ (-As)) ^ (2 * j) ≤
      2 * (2 * (2 * Z + 1 + 16 * Z * y) * y ^ 2 * ((j : ℝ) ^ j * 3 ^ j / P ^ j))) :
    c ≤ 2160 * L ^ 3 * P * (12 * L ^ (1 + 2 * |As|)) ^ j := by
  have hL0 : 0 < L := by linarith
  have hη : L ^ (-As) * L ^ As = 1 := by
    rw [← Real.rpow_add hL0, neg_add_cancel, Real.rpow_zero]
  have hbase : 2 * (3 * j * (L ^ As) ^ 2) ≤ 12 * L ^ (1 + 2 * |As|) := by
    have h₁ : (L ^ As) ^ 2 ≤ L ^ (2 * |As|) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith [le_abs_self As])
    rw [Real.rpow_add hL0, Real.rpow_one]
    calc 2 * (3 * j * (L ^ As) ^ 2) = 6 * j * (L ^ As) ^ 2 := by ring
      _ ≤ 6 * (2 * L) * L ^ (2 * |As|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hjL (by norm_num)) h₁ (by positivity)
            (by positivity)
      _ = 12 * (L * L ^ (2 * |As|)) := by ring
  have h₁ : 2 * Z + 1 + 16 * Z * y ≤ 20 * Z * y := by nlinarith
  calc c = c * (L ^ (-As)) ^ (2 * j) * (L ^ As) ^ (2 * j) := by
        rw [mul_assoc, ← mul_pow, hη, one_pow, mul_one]
    _ ≤ 2 * (2 * (2 * Z + 1 + 16 * Z * y) * y ^ 2 * ((j : ℝ) ^ j * 3 ^ j / P ^ j)) *
        (L ^ As) ^ (2 * j) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 4 * (2 * Z + 1 + 16 * Z * y) *
        (y ^ 2 * ((j : ℝ) ^ j * 3 ^ j / P ^ j) * (L ^ As) ^ (2 * j)) := by ring
    _ ≤ 4 * (20 * Z * y) * (y ^ 2 * ((j : ℝ) ^ j * 3 ^ j / P ^ j) * (L ^ As) ^ (2 * j)) := by
        gcongr
    _ = 80 * y ^ 3 * (Z / P ^ j) * (3 * j * (L ^ As) ^ 2) ^ j := by ring
    _ ≤ 80 * (3 * L) ^ 3 * (2 ^ j * P) * (3 * j * (L ^ As) ^ 2) ^ j := by
        have hy3 : y ^ 3 ≤ (3 * L) ^ 3 := pow_le_pow_left₀ (by linarith) hy 3
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hy3
          (by norm_num)) hj (div_nonneg (by linarith) (by positivity)) (by positivity))
          (by positivity)
    _ = 2160 * L ^ 3 * P * (2 ^ j * (3 * j * (L ^ As) ^ 2) ^ j) := by ring
    _ = 2160 * L ^ 3 * P * (2 * (3 * j * (L ^ As) ^ 2)) ^ j := by
        rw [mul_pow (2 : ℝ) (3 * (j : ℝ) * (L ^ As) ^ 2) j]
    _ ≤ 2160 * L ^ 3 * P * (12 * L ^ (1 + 2 * |As|)) ^ j := by gcongr
private theorem poly_mul_pow_le_exp {L P alo ahi As: ℝ} {j: ℕ} (hL: 1 ≤ L) (hP0: 0 ≤ P)
    (hP : P ≤ Real.exp (2 * L ^ ahi)) (hj : (j : ℝ) ≤ 2 * L ^ (1 - alo))
    (hE1 : 2 * (12 + 2 * |As|) * L ^ (1 - alo) * (1 + Real.log L) ≤ L ^ (91 / 100 : ℝ))
    (hE2 : 2160 * (1 + Real.log L) ≤ L ^ (91 / 100 : ℝ))
    (hE3 : 2 * L ^ ahi * (1 + Real.log L) ≤ L ^ (91 / 100 : ℝ)) :
    2160 * L ^ 3 * P * (12 * L ^ (1 + 2 * |As|)) ^ j ≤
      Real.exp (3 * L ^ (91 / 100 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hf₁ : 2160 * L ^ 3 ≤ Real.exp (L ^ (91 / 100 : ℝ)) := by
    rw [← Real.exp_log (show 0 < 2160 * L ^ 3 by positivity), Real.log_mul (by norm_num)
      (by positivity), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2160 by norm_num)
    push_cast
    nlinarith
  have hf₂ : P ≤ Real.exp (L ^ (91 / 100 : ℝ)) :=
    hP.trans (Real.exp_le_exp.2 (by nlinarith [Real.rpow_nonneg hL0.le ahi]))
  have hb : 1 ≤ 12 * L ^ (1 + 2 * |As|) := by
    have := Real.one_le_rpow hL (show 0 ≤ 1 + 2 * |As| by positivity)
    linarith
  have hf₃ : (12 * L ^ (1 + 2 * |As|)) ^ j ≤ Real.exp (L ^ (91 / 100 : ℝ)) := by
    have hlogb : Real.log (12 * L ^ (1 + 2 * |As|)) ≤ (12 + 2 * |As|) * (1 + Real.log L) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hL0]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)
      nlinarith [abs_nonneg As]
    rw [← Real.exp_log (show 0 < 12 * L ^ (1 + 2 * |As|) by linarith), ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have hlogb0 : 0 ≤ Real.log (12 * L ^ (1 + 2 * |As|)) := Real.log_nonneg hb
    calc (j : ℝ) * Real.log (12 * L ^ (1 + 2 * |As|))
        ≤ 2 * L ^ (1 - alo) * ((12 + 2 * |As|) * (1 + Real.log L)) := by gcongr
      _ = 2 * (12 + 2 * |As|) * L ^ (1 - alo) * (1 + Real.log L) := by ring
      _ ≤ _ := hE1
  calc 2160 * L ^ 3 * P * (12 * L ^ (1 + 2 * |As|)) ^ j
      ≤ Real.exp (L ^ (91 / 100 : ℝ)) * Real.exp (L ^ (91 / 100 : ℝ)) *
        Real.exp (L ^ (91 / 100 : ℝ)) :=
        mul_le_mul (mul_le_mul hf₁ hf₂ hP0 (Real.exp_pos _).le) hf₃ (by positivity)
          (by positivity)
    _ = Real.exp (3 * L ^ (91 / 100 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
theorem card_sparseSet_le {C CX alo ahi g B As: ℝ} (halo: 1 / 10 < alo)
    (hahi : ahi < 1 / 5) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ P : ℝ, Real.exp (Real.log x ^ alo) ≤ P → P ≤ Real.exp (2 * Real.log x ^ ahi) →
      ∀ PS : Finset ℕ, (∀ p ∈ PS, p.Prime ∧ P ≤ p ∧ (p : ℝ) < 2 * P) →
      ∀ (k : ℕ) (χ : DirichletCharacter ℂ k) (ξ : ℝ),
        ((sparseSet x (2 * d.X * Real.log x ^ B) As P PS χ ξ).card : ℝ) ≤
          Real.exp (C₀ * Real.log x ^ (91 / 100 : ℝ)) := by
  refine ⟨3, ?_⟩
  filter_upwards [eventually_mul_rpow_mul_one_add_log_le (show 1 - alo < 91 / 100 by linarith)
      (2 * (12 + 2 * |As|)),
    eventually_mul_rpow_mul_one_add_log_le (show (0 : ℝ) < 91 / 100 by norm_num) 2160,
    eventually_mul_rpow_mul_one_add_log_le (show ahi < 91 / 100 by linarith) 2,
    eventually_mul_rpow_mul_one_add_log_le (show (0 : ℝ) < 1 by norm_num)
      (Real.log (4 * max CX 1) + |B|),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with x hE1 hE2 hE3 hE4 hL hx d hd P hP1 hP2 PS hPS k χ ξ
  rw [Real.rpow_zero, mul_one] at hE2 hE4
  rw [Real.rpow_one] at hE4
  obtain ⟨h2Z, hlog2Z⟩ := one_le_two_mul_and_log_le_of_admissible hd hx hL hE4
  have hP1' : 1 ≤ P := le_trans (Real.one_le_exp (by positivity)) hP1
  have hlog2P : Real.log (Real.exp (Real.log x ^ alo)) ≤ Real.log (2 * P) :=
    Real.log_le_log (Real.exp_pos _) (by linarith)
  rw [Real.log_exp] at hlog2P
  obtain ⟨j, hj1, hj2, hj3⟩ := exists_pow_le_two_mul hL hP1' h2Z hlog2Z hlog2P
  have hjL : (j : ℝ) ≤ 2 * Real.log x := by
    refine hj3.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hL (show 1 - alo ≤ 1 by linarith)
    rw [Real.rpow_one] at this
    linarith
  have hcard := card_sparseSet_mul_pow_le (x := x) (As := As) χ ξ (j := j) (by linarith) hP1'
    (fun p hp => ⟨(hPS p hp).1, (hPS p hp).2.2⟩) hj1
  have hy1 : 1 ≤ 1 + Real.log (2 * (2 * d.X * Real.log x ^ B)) := by
    have := Real.log_nonneg h2Z
    linarith
  have hy : 1 + Real.log (2 * (2 * d.X * Real.log x ^ B)) ≤ 3 * Real.log x := by linarith
  exact (le_of_mul_rpow_neg_pow_le hL hP1' h2Z hy1 hy hjL hj2 hcard).trans
    (poly_mul_pow_le_exp hL (by linarith) hP2 hj3 hE1 hE2 hE3)
private theorem sum_norm_sq_le_of_gram_rowSum {ι: Type*} (I: Finset ι) (S: Finset ℕ)
    (e : ι → ℕ → ℂ) (c : ℕ → ℂ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ i ∈ I, ∑ i' ∈ I, ‖∑ n ∈ S, e i n * starRingEnd ℂ (e i' n)‖ ≤ R) :
    ∑ i ∈ I, ‖∑ n ∈ S, c n * e i n‖ ^ 2 ≤ R * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  set b : ι → ℂ := fun i => ∑ n ∈ S, c n * e i n
  set G : ι → ι → ℂ := fun i i' => ∑ n ∈ S, e i n * starRingEnd ℂ (e i' n)
  set v : ℕ → ℂ := fun n => ∑ i ∈ I, starRingEnd ℂ (b i) * e i n
  set Q := ∑ i ∈ I, ‖b i‖ ^ 2
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => by positivity
  have hc0 : 0 ≤ ∑ n ∈ S, ‖c n‖ ^ 2 := sum_nonneg fun n _ => by positivity
  have hQv : (Q : ℂ) = ∑ n ∈ S, c n * v n := by
    simp only [Q, v, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [b, mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have hvG : ((∑ n ∈ S, ‖v n‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ i' ∈ I, starRingEnd ℂ (b i) * b i' * G i i' := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', v, G, map_sum,
      map_mul, Complex.conj_conj, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i' _ => sum_congr rfl fun n _ => by ring
  have hGsymm : ∀ i i', ‖G i' i‖ = ‖G i i'‖ := by
    intro i i'
    have h : G i' i = starRingEnd ℂ (G i i') := by
      simp only [G, map_sum, map_mul, Complex.conj_conj]
      exact sum_congr rfl fun n _ => mul_comm _ _
    rw [h, Complex.norm_conj]
  have hv : ∑ n ∈ S, ‖v n‖ ^ 2 ≤ R * Q := by
    have h₁ : ∑ n ∈ S, ‖v n‖ ^ 2 ≤
        ∑ i ∈ I, ∑ i' ∈ I, (‖b i‖ ^ 2 * ‖G i i'‖ + ‖b i'‖ ^ 2 * ‖G i' i‖) / 2 := by
      have h := congrArg norm hvG
      rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun n _ => by positivity)] at h
      rw [h]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (sum_le_sum fun i' _ => ?_))
      rw [norm_mul, norm_mul, Complex.norm_conj, hGsymm]
      nlinarith [mul_nonneg (sq_nonneg (‖b i‖ - ‖b i'‖)) (norm_nonneg (G i' i))]
    have h₂ : ∑ i ∈ I, ∑ i' ∈ I, (‖b i‖ ^ 2 * ‖G i i'‖ + ‖b i'‖ ^ 2 * ‖G i' i‖) / 2 =
        ∑ i ∈ I, ‖b i‖ ^ 2 * ∑ i' ∈ I, ‖G i i'‖ := by
      simp only [add_div, sum_add_distrib]
      rw [sum_comm (f := fun i i' => ‖b i'‖ ^ 2 * ‖G i' i‖ / 2), ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun i' _ => by ring
    rw [h₂] at h₁
    refine h₁.trans ?_
    rw [mul_comm R, sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hR i hi) (by positivity)
  have hQ : Q ^ 2 ≤ (∑ n ∈ S, ‖c n‖ ^ 2) * (R * Q) := by
    have h : Q ≤ ∑ n ∈ S, ‖c n‖ * ‖v n‖ := by
      have := congrArg norm hQv
      rw [Complex.norm_real, Real.norm_of_nonneg hQ0] at this
      rw [this]
      exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ => norm_mul _ _)
    calc Q ^ 2 ≤ (∑ n ∈ S, ‖c n‖ * ‖v n‖) ^ 2 := pow_le_pow_left₀ hQ0 h 2
      _ ≤ (∑ n ∈ S, ‖c n‖ ^ 2) * ∑ n ∈ S, ‖v n‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hc0
  rcases hQ0.eq_or_lt with h | h
  · rw [← h]
    positivity
  · nlinarith
private theorem sum_inv_abs_intCast_sub_le {S: Finset ℤ} {lo hi m: ℤ} (hS: S ⊆ Icc lo hi)
    (hm : m ∈ Icc lo hi) :
    ∑ m' ∈ S, |((m - m' : ℤ) : ℝ)|⁻¹ ≤ 2 * (1 + Real.log (hi - lo + 1).toNat) := by
  set f : ℤ → ℕ := fun l => (l - lo + 1).toNat
  have hf : ∀ l ∈ Icc lo hi, ((f l : ℕ) : ℤ) = l - lo + 1 := fun l hl =>
    Int.toNat_of_nonneg (by rw [mem_Icc] at hl; omega)
  have hfmem : ∀ l ∈ Icc lo hi, f l ∈ Icc 1 (hi - lo + 1).toNat := by
    intro l hl
    have h := hf l hl
    rw [mem_Icc] at hl ⊢
    omega
  have hcast : ∀ l ∈ Icc lo hi, ((f l : ℕ) : ℝ) = ((l - lo + 1 : ℤ) : ℝ) := fun l hl => by
    rw [← hf l hl, Int.cast_natCast]
  have hinj : Set.InjOn f S := fun l hl l' hl' h => by
    have h₁ := hf l (hS hl)
    have h₂ := hf l' (hS hl')
    rw [h] at h₁
    omega
  calc ∑ m' ∈ S, |((m - m' : ℤ) : ℝ)|⁻¹ = ∑ m' ∈ S, |((f m : ℕ) : ℝ) - f m'|⁻¹ := by
        refine sum_congr rfl fun m' hm' => ?_
        rw [hcast m hm, hcast m' (hS hm')]
        push_cast
        ring_nf
    _ = ∑ n ∈ S.image f, |((f m : ℕ) : ℝ) - n|⁻¹ :=
        (sum_image (f := fun n : ℕ => |((f m : ℕ) : ℝ) - n|⁻¹) hinj).symm
    _ ≤ ∑ n ∈ Icc 1 (hi - lo + 1).toNat, |((f m : ℕ) : ℝ) - n|⁻¹ := by
        refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => by positivity
        obtain ⟨l, hl, rfl⟩ := mem_image.1 hn
        exact hfmem l (hS hl)
    _ ≤ _ := sum_inv_abs_sub_le (hfmem m hm)
theorem card_nRange_le (d: Data K) (hHn: 0 ≤ d.Hn): (#d.nRange: ℝ) ≤ d.Hn + 1 := by
  unfold Data.nRange
  rw [Nat.card_Icc]
  rcases le_or_gt ⌈d.Hn⌉₊ (⌊2 * d.Hn⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2 * d.Hn by linarith), Nat.le_ceil d.Hn]
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    linarith
theorem norm_nRange_gram_le {B cG x: ℝ} {d: Data K} (hKB: KernelBound B cG x d) (hHn: 0 < d.Hn)
    {m m' : ℤ} {τ τ' : ℝ} (hτ : (m : ℝ) ≤ τ ∧ τ ≤ m + 1) (hτ' : (m' : ℝ) ≤ τ' ∧ τ' ≤ m' + 1)
    (hτZ : |τ| ≤ 2 * d.X * Real.log x ^ B + 1) (hτZ' : |τ'| ≤ 2 * d.X * Real.log x ^ B + 1) :
    ‖∑ n ∈ d.nRange, (n : ℂ) ^ ((τ : ℂ) * Complex.I) *
        starRingEnd ℂ ((n : ℂ) ^ ((τ' : ℂ) * Complex.I))‖ ≤
      (if |m - m'| ≤ 1 then d.Hn + 1 else 0) +
        |cG| * d.Hn * (2 * |((m - m' : ℤ) : ℝ)|⁻¹ + Real.exp (-Real.log x ^ (0.95 : ℝ))) := by
  have hn : ∀ n ∈ d.nRange, 0 < n := fun n hn =>
    lt_of_lt_of_le (Nat.ceil_pos.2 hHn) (mem_Icc.1 hn).1
  have hG : ∑ n ∈ d.nRange, (n : ℂ) ^ ((τ : ℂ) * Complex.I) *
      starRingEnd ℂ ((n : ℂ) ^ ((τ' : ℂ) * Complex.I)) =
        ∑ n ∈ d.nRange, (n : ℂ) ^ (((τ - τ' : ℝ) : ℂ) * Complex.I) :=
    sum_congr rfl fun n hn' => natCast_cpow_mul_I_mul_conj_cpow (hn n hn').ne' τ τ'
  rw [hG]
  have hsecond : 0 ≤ |cG| * d.Hn *
      (2 * |((m - m' : ℤ) : ℝ)|⁻¹ + Real.exp (-Real.log x ^ (0.95 : ℝ))) := by positivity
  have hmm' : |((m - m' : ℤ) : ℝ)| ≤ |τ - τ'| + 1 := by
    push_cast
    rw [abs_le]
    constructor <;> cases abs_cases (τ - τ') <;> linarith
  by_cases h₁ : |m - m'| ≤ 1
  ·
    rw [ite_eq_left h₁]
    refine le_add_of_le_of_nonneg ((norm_sum_le _ _).trans ?_) hsecond
    calc ∑ n ∈ d.nRange, ‖(n : ℂ) ^ (((τ - τ' : ℝ) : ℂ) * Complex.I)‖
        = #d.nRange := by
          rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
          exact sum_congr rfl fun n hn' => norm_natCast_cpow_ofReal_mul_I (hn n hn') _
      _ ≤ d.Hn + 1 := card_nRange_le d hHn.le
  ·
    rw [ite_eq_right h₁, zero_add]
    have h₂ : (2 : ℝ) ≤ |((m - m' : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show (2 : ℤ) ≤ |m - m'| by omega)
    have h : 1 ≤ |τ - τ'| := by linarith
    have hΔ : |τ - τ'| ≤ 4 * (d.Hm * d.Hn) * Real.log x ^ B + 2 := by
      have := abs_sub τ τ'
      have hX : d.X = d.Hm * d.Hn := rfl
      rw [hX] at hτZ hτZ'
      linarith
    have hK := hKB (τ - τ') h hΔ
    have hinv : |τ - τ'|⁻¹ ≤ 2 * |((m - m' : ℤ) : ℝ)|⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
      calc |τ - τ'|⁻¹ * |((m - m' : ℤ) : ℝ)| ≤ |τ - τ'|⁻¹ * (2 * |τ - τ'|) := by
            gcongr
            linarith
        _ = 2 := by field_simp
    calc ‖∑ n ∈ d.nRange, (n : ℂ) ^ (((τ - τ' : ℝ) : ℂ) * Complex.I)‖
        = d.Hn * (d.Hn⁻¹ *
            ‖∑ n ∈ d.nRange, (n : ℂ) ^ (((τ - τ' : ℝ) : ℂ) * Complex.I)‖) := by
          field_simp
      _ ≤ d.Hn * (cG * (|τ - τ'|⁻¹ + Real.exp (-Real.log x ^ (0.95 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hK hHn.le
      _ ≤ d.Hn * (|cG| * (2 * |((m - m' : ℤ) : ℝ)|⁻¹ +
            Real.exp (-Real.log x ^ (0.95 : ℝ)))) := by
          gcongr
          exact le_abs_self cG
      _ = _ := by ring
theorem sum_norm_unmarkedPoly_sq_le {C CX alo ahi g B cG x Z: ℝ} {d: Data K}
    (hd : Admissible C CX alo ahi g x d) (hKB : KernelBound B cG x d) (hL : 0 ≤ Real.log x)
    (hHn : 0 < d.Hn) (hZ : Z = 2 * d.X * Real.log x ^ B) {k : ℕ}
    (ψ : DirichletCharacter ℂ k) {S : Finset ℤ} (hS : S ⊆ Icc (-⌈Z⌉ - 1) ⌈Z⌉)
    (hSe : #S * Real.exp (-Real.log x ^ (0.95 : ℝ)) ≤ 1) (τ : ℤ → ℝ)
    (hτ : ∀ m ∈ S, (m : ℝ) ≤ τ m ∧ τ m ≤ m + 1 ∧ |τ m| ≤ Z + 1) :
    ∑ m ∈ S, ‖unmarkedPoly d ψ (τ m)‖ ^ 2 ≤
      d.Hn⁻¹ ^ 2 * (3 * (d.Hn + 1) +
        |cG| * d.Hn * (4 * (1 + Real.log (⌈Z⌉ - (-⌈Z⌉ - 1) + 1).toNat) + 1)) *
          ((d.Hn + 1) * Real.log x ^ (2 * C)) := by
  set R := 3 * (d.Hn + 1) +
    |cG| * d.Hn * (4 * (1 + Real.log (⌈Z⌉ - (-⌈Z⌉ - 1) + 1).toNat) + 1) with hR
  have hR0 : 0 ≤ R := by positivity
  set e : ℤ → ℕ → ℂ := fun m n => (n : ℂ) ^ ((τ m : ℂ) * Complex.I)
  have hrow : ∀ m ∈ S, ∑ m' ∈ S, ‖∑ n ∈ d.nRange, e m n * starRingEnd ℂ (e m' n)‖ ≤ R := by
    intro m hm
    have hnear : ∑ m' ∈ S, (if |m - m'| ≤ 1 then d.Hn + 1 else 0) ≤ 3 * (d.Hn + 1) := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      have hsub : {m' ∈ S | |m - m'| ≤ 1} ⊆ Icc (m - 1) (m + 1) := fun m' hm' => by
        rw [mem_filter] at hm'
        rw [mem_Icc]
        constructor <;> cases abs_cases (m - m') <;> omega
      have hcard : (#{m' ∈ S | |m - m'| ≤ 1} : ℝ) ≤ 3 := by
        have h := card_le_card hsub
        rw [Int.card_Icc, show m + 1 + 1 - (m - 1) = 3 by ring] at h
        exact_mod_cast h
      nlinarith
    have hfar := sum_inv_abs_intCast_sub_le hS (hS hm)
    calc ∑ m' ∈ S, ‖∑ n ∈ d.nRange, e m n * starRingEnd ℂ (e m' n)‖
        ≤ ∑ m' ∈ S, ((if |m - m'| ≤ 1 then d.Hn + 1 else 0) +
            |cG| * d.Hn * (2 * |((m - m' : ℤ) : ℝ)|⁻¹ +
              Real.exp (-Real.log x ^ (0.95 : ℝ)))) := by
          refine sum_le_sum fun m' hm' => norm_nRange_gram_le hKB hHn ⟨(hτ m hm).1, (hτ m hm).2.1⟩
            ⟨(hτ m' hm').1, (hτ m' hm').2.1⟩ ?_ ?_
          · rw [← hZ]
            exact (hτ m hm).2.2
          · rw [← hZ]
            exact (hτ m' hm').2.2
      _ = ∑ m' ∈ S, (if |m - m'| ≤ 1 then d.Hn + 1 else 0) + |cG| * d.Hn *
            (2 * ∑ m' ∈ S, |((m - m' : ℤ) : ℝ)|⁻¹ +
              #S * Real.exp (-Real.log x ^ (0.95 : ℝ))) := by
          rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ R := by
          have h := mul_le_mul_of_nonneg_left (show 2 * ∑ m' ∈ S, |((m - m' : ℤ) : ℝ)|⁻¹ +
            #S * Real.exp (-Real.log x ^ (0.95 : ℝ)) ≤
              4 * (1 + Real.log (⌈Z⌉ - (-⌈Z⌉ - 1) + 1).toNat) + 1 by linarith)
            (by positivity : 0 ≤ |cG| * d.Hn)
          rw [hR]
          linarith
  have hβ : ∀ n, ‖d.β n * ψ n‖ ^ 2 ≤ Real.log x ^ (2 * C) := by
    intro n
    have h₁ : ‖d.β n‖ ≤ Real.log x ^ C := by
      by_cases h : d.β n = 0
      · rw [h, norm_zero]
        exact Real.rpow_nonneg hL _
      · exact (hd.β_supp n h).2.2.2
    have h₂ : ‖d.β n * ψ n‖ ≤ Real.log x ^ C := by
      rw [norm_mul]
      calc ‖d.β n‖ * ‖ψ n‖ ≤ Real.log x ^ C * 1 :=
            mul_le_mul h₁ (DirichletCharacter.norm_le_one ψ _) (norm_nonneg _)
              (Real.rpow_nonneg hL _)
        _ = Real.log x ^ C := mul_one _
    calc ‖d.β n * ψ n‖ ^ 2 ≤ (Real.log x ^ C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
      _ = Real.log x ^ (2 * C) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
          ring_nf
  have hcoef : ∑ n ∈ d.nRange, ‖d.β n * ψ n‖ ^ 2 ≤ (d.Hn + 1) * Real.log x ^ (2 * C) := by
    calc ∑ n ∈ d.nRange, ‖d.β n * ψ n‖ ^ 2 ≤ ∑ n ∈ d.nRange, Real.log x ^ (2 * C) :=
          sum_le_sum fun n _ => hβ n
      _ = #d.nRange * Real.log x ^ (2 * C) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (d.Hn + 1) * Real.log x ^ (2 * C) := by
          gcongr
          exact card_nRange_le d hHn.le
  have hgram := sum_norm_sq_le_of_gram_rowSum S d.nRange e (fun n => d.β n * ψ n) hR0 hrow
  calc ∑ m ∈ S, ‖unmarkedPoly d ψ (τ m)‖ ^ 2
      = d.Hn⁻¹ ^ 2 * ∑ m ∈ S, ‖∑ n ∈ d.nRange, d.β n * ψ n * e m n‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [unmarkedPoly, norm_mul, mul_pow, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hHn.le]
    _ ≤ d.Hn⁻¹ ^ 2 * (R * ((d.Hn + 1) * Real.log x ^ (2 * C))) := by
        gcongr
        exact hgram.trans (mul_le_mul_of_nonneg_left hcoef hR0)
    _ = _ := by ring
private theorem log_toNat_ceil_le {Z: ℝ} (h2Z: 1 ≤ 2 * Z) :
    Real.log (⌈Z⌉ - (-⌈Z⌉ - 1) + 1).toNat ≤ 4 + Real.log (2 * Z) := by
  have hZ0 : 0 ≤ ⌈Z⌉ := Int.ceil_nonneg (by linarith)
  have hcast : (((⌈Z⌉ - (-⌈Z⌉ - 1) + 1).toNat : ℕ) : ℝ) = 2 * ⌈Z⌉ + 2 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have hceil := Int.ceil_lt_add_one Z
  rw [hcast]
  calc Real.log (2 * ⌈Z⌉ + 2) ≤ Real.log (5 * (2 * Z)) :=
        Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 5 + Real.log (2 * Z) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ 4 + Real.log (2 * Z) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
        linarith
theorem sum_norm_sq_le_of_sparse {C CX alo ahi g B As cG: ℝ} (halo: 1 / 10 < alo)
    (hahi : ahi < 1 / 5) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      KernelBound B cG x d →
      ∀ P : ℝ, Real.exp (Real.log x ^ alo) ≤ P → P ≤ Real.exp (2 * Real.log x ^ ahi) →
      ∀ PS : Finset ℕ, (∀ p ∈ PS, p.Prime ∧ P ≤ p ∧ (p : ℝ) < 2 * P) →
      ∀ (k : ℕ) (χ ψ : DirichletCharacter ℂ k) (ξ : ℝ) (τ : ℤ → ℝ),
        (∀ m : ℤ, (m : ℝ) ≤ τ m ∧ τ m ≤ m + 1) →
        ∑ m ∈ sparseSet x (2 * d.X * Real.log x ^ B) As P PS χ ξ,
            ‖unmarkedPoly d ψ (τ m)‖ ^ 2 ≤
          C₀ * Real.log x ^ (2 * C + 1) := by
  obtain ⟨C₁, hC₁⟩ := card_sparseSet_le (K := K) (C := C) (CX := CX) (g := g) (B := B)
    (As := As) halo hahi
  refine ⟨12 + 58 * |cG|, ?_⟩
  filter_upwards [hC₁, eventually_mul_rpow_mul_one_add_log_le
      (show (91 / 100 : ℝ) < 0.95 by norm_num) |C₁|,
    eventually_mul_rpow_mul_one_add_log_le (show (0 : ℝ) < 1 by norm_num)
      (Real.log (4 * max CX 1) + |B|),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with x hcard hE5 hE4 hL hx1 d hd hKB P hP1 hP2 PS hPS k χ ψ ξ τ hτ
  rw [Real.rpow_zero, mul_one, Real.rpow_one] at hE4
  have hx : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  obtain ⟨h2Z, hlog2Z⟩ := one_le_two_mul_and_log_le_of_admissible hd hx hL hE4
  have hHn : 1 ≤ d.Hn :=
    (Real.one_le_rpow hx1 ((Real.rpow_nonneg hL0.le _).trans hd.γ_ge)).trans hd.Hn_ge
  have hSe : (#(sparseSet x (2 * d.X * Real.log x ^ B) As P PS χ ξ) : ℝ) *
      Real.exp (-Real.log x ^ (0.95 : ℝ)) ≤ 1 := by
    have h₁ : C₁ * Real.log x ^ (91 / 100 : ℝ) ≤ Real.log x ^ (0.95 : ℝ) := by
      have hlogL := Real.log_nonneg hL
      have h91 := Real.rpow_nonneg hL0.le (91 / 100 : ℝ)
      calc C₁ * Real.log x ^ (91 / 100 : ℝ) ≤ |C₁| * Real.log x ^ (91 / 100 : ℝ) := by
            gcongr
            exact le_abs_self C₁
        _ ≤ |C₁| * Real.log x ^ (91 / 100 : ℝ) * (1 + Real.log (Real.log x)) := by
            nlinarith [mul_nonneg (abs_nonneg C₁) h91]
        _ ≤ _ := hE5
    calc (#(sparseSet x (2 * d.X * Real.log x ^ B) As P PS χ ξ) : ℝ) *
          Real.exp (-Real.log x ^ (0.95 : ℝ))
        ≤ Real.exp (Real.log x ^ (0.95 : ℝ)) * Real.exp (-Real.log x ^ (0.95 : ℝ)) := by
          gcongr
          exact (hcard d hd P hP1 hP2 PS hPS k χ ξ).trans (Real.exp_le_exp.2 h₁)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hτS : ∀ m ∈ sparseSet x (2 * d.X * Real.log x ^ B) As P PS χ ξ,
      (m : ℝ) ≤ τ m ∧ τ m ≤ m + 1 ∧ |τ m| ≤ 2 * d.X * Real.log x ^ B + 1 := by
    intro m hm
    simp only [sparseSet, mem_filter] at hm
    obtain ⟨t, ht₁, ht₂, ht₃, -⟩ := hm.2
    obtain ⟨hτ₁, hτ₂⟩ := hτ m
    refine ⟨hτ₁, hτ₂, abs_le.2 ⟨?_, ?_⟩⟩ <;> cases abs_le.1 ht₃ <;> linarith
  have hsub : sparseSet x (2 * d.X * Real.log x ^ B) As P PS χ ξ ⊆
      Icc (-⌈2 * d.X * Real.log x ^ B⌉ - 1) ⌈2 * d.X * Real.log x ^ B⌉ := fun m hm => by
    simp only [sparseSet, mem_filter] at hm
    exact hm.1
  have hE := sum_norm_unmarkedPoly_sq_le hd hKB hL0.le (by linarith) rfl ψ hsub hSe τ hτS
  have hN := log_toNat_ceil_le h2Z
  have hN0 := Real.log_natCast_nonneg
    (⌈2 * d.X * Real.log x ^ B⌉ - (-⌈2 * d.X * Real.log x ^ B⌉ - 1) + 1).toNat
  set A := Real.log (⌈2 * d.X * Real.log x ^ B⌉ - (-⌈2 * d.X * Real.log x ^ B⌉ - 1) + 1).toNat
  set W := Real.log x ^ (2 * C) with hW
  have hW0 : 0 ≤ W := Real.rpow_nonneg hL0.le _
  have h₁ : 3 * (d.Hn + 1) + |cG| * d.Hn * (4 * (1 + A) + 1) ≤
      d.Hn * (6 + 29 * |cG| * Real.log x) := by
    have h : 4 * (1 + A) + 1 ≤ 29 * Real.log x := by linarith
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |cG| * d.Hn)
    nlinarith
  calc ∑ m ∈ sparseSet x (2 * d.X * Real.log x ^ B) As P PS χ ξ,
        ‖unmarkedPoly d ψ (τ m)‖ ^ 2
      ≤ d.Hn⁻¹ ^ 2 * (3 * (d.Hn + 1) + |cG| * d.Hn * (4 * (1 + A) + 1)) *
          ((d.Hn + 1) * W) := hE
    _ ≤ d.Hn⁻¹ ^ 2 * (d.Hn * (6 + 29 * |cG| * Real.log x)) * ((2 * d.Hn) * W) := by
        gcongr
        linarith
    _ = 2 * (6 + 29 * |cG| * Real.log x) * W := by
        field_simp
    _ ≤ (12 + 58 * |cG|) * (Real.log x * W) := by
        nlinarith [mul_nonneg (abs_nonneg cG) hW0]
    _ = (12 + 58 * |cG|) * Real.log x ^ (2 * C + 1) := by
        rw [hW, Real.rpow_add_one hL0.ne', mul_comm (Real.log x)]
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Filter Finset Real MeasureTheory
variable {K: ℕ}
theorem continuous_natCast_cpow_mul_I {n: ℕ} (hn: n ≠ 0) :
    Continuous fun t : ℝ => (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
  simp_rw [natCast_cpow_mul_I hn]
  fun_prop
theorem continuous_unmarkedPoly {d: Data K} (hHn: 0 < d.Hn) {k: ℕ}
    (ψ : DirichletCharacter ℂ k) : Continuous (unmarkedPoly d ψ) := by
  unfold unmarkedPoly
  refine continuous_const.mul (continuous_finsetSum _ fun n hn => ?_)
  have h : 0 < n := lt_of_lt_of_le (Nat.ceil_pos.2 hHn) (mem_Icc.1 hn).1
  exact continuous_const.mul (continuous_natCast_cpow_mul_I h.ne')
theorem continuous_primePoly {P: ℝ} {PS: Finset ℕ} (hPS: ∀ p ∈ PS, p ≠ 0) {k: ℕ}
    (χ : DirichletCharacter ℂ k) :
    Continuous fun z : ℝ × ℝ => primePoly P PS χ z.1 z.2 := by
  unfold primePoly
  refine continuous_const.mul (continuous_finsetSum _ fun p hp => ?_)
  exact continuous_const.mul
    ((continuous_natCast_cpow_mul_I (hPS p hp)).comp (continuous_snd.add continuous_fst))
theorem norm_primePoly_le_two {P: ℝ} (hP: 1 ≤ P) {PS: Finset ℕ}
    (hPS : ∀ p ∈ PS, p.Prime ∧ P ≤ p ∧ (p : ℝ) < 2 * P) {k : ℕ} (χ : DirichletCharacter ℂ k)
    (ξ t : ℝ) : ‖primePoly P PS χ ξ t‖ ≤ 2 := by
  have hP0 : 0 < P := by linarith
  have hcard : (#PS : ℝ) ≤ P + 1 := by
    have hsub : PS ⊆ Ico ⌈P⌉₊ ⌈2 * P⌉₊ := fun p hp => by
      obtain ⟨-, h₁, h₂⟩ := hPS p hp
      exact mem_Ico.2 ⟨Nat.ceil_le.2 h₁, Nat.lt_ceil.2 h₂⟩
    have h := card_le_card hsub
    rw [Nat.card_Ico] at h
    have h₁ : (⌈2 * P⌉₊ : ℝ) < 2 * P + 1 := Nat.ceil_lt_add_one (by linarith)
    have h₂ : P ≤ (⌈P⌉₊ : ℝ) := Nat.le_ceil P
    have h₃ : ((⌈2 * P⌉₊ - ⌈P⌉₊ : ℕ) : ℝ) = ⌈2 * P⌉₊ - ⌈P⌉₊ :=
      Nat.cast_sub (Nat.ceil_mono (by linarith))
    have h₄ : (#PS : ℝ) ≤ ((⌈2 * P⌉₊ - ⌈P⌉₊ : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  unfold primePoly
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP0.le]
  calc P⁻¹ * ‖∑ p ∈ PS, χ p * (p : ℂ) ^ (((t + ξ : ℝ) : ℂ) * Complex.I)‖
      ≤ P⁻¹ * ∑ p ∈ PS, (1 : ℝ) := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hPS p hp).1.pos]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
        exact DirichletCharacter.norm_le_one χ _
    _ ≤ P⁻¹ * (P + 1) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        gcongr
    _ ≤ 2 := by
        rw [mul_add, inv_mul_cancel₀ hP0.ne']
        have : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
        linarith
theorem integral_indicator_Icc_le {T c: ℝ} (hT: 0 ≤ T) (hc: 0 ≤ c) (m: ℝ) :
    ∫ τ in (-T)..T, Set.indicator (Set.Icc m (m + 1)) (fun _ => c) τ ≤ c := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_indicator_const _ measurableSet_Icc,
    measureReal_restrict_apply measurableSet_Icc, smul_eq_mul]
  have h : volume.real (Set.Icc m (m + 1) ∩ Set.Ioc (-T) T) ≤ 1 := by
    calc volume.real (Set.Icc m (m + 1) ∩ Set.Ioc (-T) T) ≤ volume.real (Set.Icc m (m + 1)) :=
          measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne
      _ = 1 := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  exact mul_le_of_le_one_left hc h
theorem eventually_integral_isolated_le {C CX alo ahi g B As cG: ℝ} (halo: 1 / 10 < alo)
    (hahi : ahi < 1 / 5) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      KernelBound B cG x d →
      ∀ P : ℝ, Real.exp (Real.log x ^ alo) ≤ P → P ≤ Real.exp (2 * Real.log x ^ ahi) →
      ∀ PS : Finset ℕ, (∀ p ∈ PS, p.Prime ∧ P ≤ p ∧ (p : ℝ) < 2 * P) →
      ∀ (k : ℕ) (χ ψ : DirichletCharacter ℂ k) (ξ : ℝ) (M : ℝ → ℂ), Continuous M →
      ∀ T ε E : ℝ, 0 ≤ T → T ≤ 2 * d.X * Real.log x ^ B → (∀ τ, |τ| ≤ T → ‖M τ‖ ≤ ε) →
        ∫ τ in (-T)..T, ‖M τ * unmarkedPoly d ψ τ‖ ^ 2 ≤ E →
        ∫ τ in (-T)..T, (‖primePoly P PS χ ξ τ‖ * ‖M τ * unmarkedPoly d ψ τ‖) ^ 2 ≤
          Real.log x ^ (-(2 * As)) * E + 4 * ε ^ 2 * (C₀ * Real.log x ^ (2 * C + 1)) := by
  obtain ⟨C₀, hC₀⟩ := sum_norm_sq_le_of_sparse (K := K) (C := C) (CX := CX) (g := g) (B := B)
    (As := As) (cG := cG) halo hahi
  refine ⟨C₀, ?_⟩
  filter_upwards [hC₀, eventually_ge_atTop 1] with x hC₀ hx d hd hKB P hP1 hP2 PS hPS k χ ψ ξ M
    hM T ε E hT0 hTZ hMε hE
  set L := Real.log x
  set N := unmarkedPoly d ψ
  set Z := 2 * d.X * L ^ B
  set S := sparseSet x Z As P PS χ ξ
  have hL0 : 0 ≤ L := Real.log_nonneg hx
  have hHn : 0 < d.Hn := (Real.rpow_pos_of_pos (by linarith) _).trans_le hd.Hn_ge
  have hN : Continuous N := continuous_unmarkedPoly hHn ψ
  have hP : 1 ≤ P := (Real.one_le_exp (Real.rpow_nonneg hL0 _)).trans hP1
  have hPS0 : ∀ p ∈ PS, p ≠ 0 := fun p hp => (hPS p hp).1.ne_zero
  have hPc : Continuous fun τ => primePoly P PS χ ξ τ := by
    have h := (continuous_primePoly (P := P) hPS0 χ).comp (Continuous.prodMk_right ξ)
    exact h
  have hmax : ∀ m : ℤ, ∃ t : ℝ, (m : ℝ) ≤ t ∧ t ≤ m + 1 ∧
      ∀ s, (m : ℝ) ≤ s → s ≤ m + 1 → ‖N s‖ ≤ ‖N t‖ := by
    intro m
    obtain ⟨t, ht, htmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by linarith : (m : ℝ) ≤ m + 1)) hN.norm.continuousOn
    exact ⟨t, ht.1, ht.2, fun s hs₁ hs₂ => htmax ⟨hs₁, hs₂⟩⟩
  choose τm hτm₁ hτm₂ hτmax using hmax
  have hsp := hC₀ d hd hKB P hP1 hP2 PS hPS k χ ψ ξ τm fun m => ⟨hτm₁ m, hτm₂ m⟩
  set G : ℝ → ℝ := fun τ => L ^ (-(2 * As)) * ‖M τ * N τ‖ ^ 2 +
    ∑ m ∈ S, Set.indicator (Set.Icc (m : ℝ) (m + 1)) (fun _ => 4 * ε ^ 2 * ‖N (τm m)‖ ^ 2) τ
  have hpt : ∀ τ ∈ Set.Icc (-T) T,
      (‖primePoly P PS χ ξ τ‖ * ‖M τ * N τ‖) ^ 2 ≤ G τ := by
    intro τ hτ
    have hτT : |τ| ≤ T := abs_le.2 hτ
    have hind : 0 ≤ ∑ m ∈ S, Set.indicator (Set.Icc (m : ℝ) (m + 1))
        (fun _ => 4 * ε ^ 2 * ‖N (τm m)‖ ^ 2) τ :=
      sum_nonneg fun m _ => Set.indicator_nonneg (fun _ _ => by positivity) _
    rcases le_or_gt ‖primePoly P PS χ ξ τ‖ (L ^ (-As)) with hsmall | hlarge
    · have h₁ : (L ^ (-As)) ^ 2 = L ^ (-(2 * As)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
        norm_num
        ring_nf
      calc (‖primePoly P PS χ ξ τ‖ * ‖M τ * N τ‖) ^ 2
          = ‖primePoly P PS χ ξ τ‖ ^ 2 * ‖M τ * N τ‖ ^ 2 := by ring
        _ ≤ (L ^ (-As)) ^ 2 * ‖M τ * N τ‖ ^ 2 := by gcongr
        _ = L ^ (-(2 * As)) * ‖M τ * N τ‖ ^ 2 := by rw [h₁]
        _ ≤ G τ := le_add_of_nonneg_right hind
    · set m₀ := ⌊τ⌋
      have hm₀ : (m₀ : ℝ) ≤ τ := Int.floor_le τ
      have hm₀' : τ ≤ m₀ + 1 := (Int.lt_floor_add_one τ).le
      have hTZ' : |τ| ≤ Z := hτT.trans hTZ
      have hmS : m₀ ∈ S := by
        simp only [S, sparseSet, mem_filter, mem_Icc]
        refine ⟨⟨?_, ?_⟩, τ, hm₀, hm₀', hTZ', hlarge⟩
        · have h₁ : -(⌈Z⌉ : ℝ) ≤ τ := by
            linarith [Int.le_ceil Z, (abs_le.1 hTZ').1]
          have h₂ : -⌈Z⌉ ≤ m₀ := Int.le_floor.2 (by exact_mod_cast h₁)
          linarith
        · have h₁ : τ ≤ (⌈Z⌉ : ℝ) := by linarith [Int.le_ceil Z, (abs_le.1 hTZ').2]
          exact Int.floor_le_iff.2 (by linarith)
      have hε : ‖M τ‖ ≤ ε := hMε τ hτT
      have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
      have hNτ : ‖N τ‖ ≤ ‖N (τm m₀)‖ := hτmax m₀ τ hm₀ hm₀'
      have hPs := norm_primePoly_le_two hP hPS χ ξ τ
      calc (‖primePoly P PS χ ξ τ‖ * ‖M τ * N τ‖) ^ 2
          ≤ (2 * (ε * ‖N (τm m₀)‖)) ^ 2 := by
            rw [norm_mul]
            gcongr
        _ = Set.indicator (Set.Icc (m₀ : ℝ) (m₀ + 1))
              (fun _ => 4 * ε ^ 2 * ‖N (τm m₀)‖ ^ 2) τ := by
            rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨hm₀, hm₀'⟩)]
            ring
        _ ≤ ∑ m ∈ S, Set.indicator (Set.Icc (m : ℝ) (m + 1))
              (fun _ => 4 * ε ^ 2 * ‖N (τm m)‖ ^ 2) τ :=
            single_le_sum (f := fun m : ℤ => Set.indicator (Set.Icc (m : ℝ) (m + 1))
              (fun _ => 4 * ε ^ 2 * ‖N (τm m)‖ ^ 2) τ)
              (fun m _ => Set.indicator_nonneg (fun _ _ => by positivity) _) hmS
        _ ≤ G τ := le_add_of_nonneg_left (by positivity)
  have hMN : Continuous fun τ => ‖M τ * N τ‖ ^ 2 := by fun_prop
  have hind : ∀ m : ℤ, IntervalIntegrable (Set.indicator (Set.Icc (m : ℝ) (m + 1))
      (fun _ => 4 * ε ^ 2 * ‖N (τm m)‖ ^ 2)) volume (-T) T := fun m =>
    ⟨(intervalIntegrable_const (c := 4 * ε ^ 2 * ‖N (τm m)‖ ^ 2)).1.indicator measurableSet_Icc,
      (intervalIntegrable_const (c := 4 * ε ^ 2 * ‖N (τm m)‖ ^ 2)).2.indicator measurableSet_Icc⟩
  have hsum : IntervalIntegrable (fun τ => ∑ m ∈ S, Set.indicator (Set.Icc (m : ℝ) (m + 1))
      (fun _ => 4 * ε ^ 2 * ‖N (τm m)‖ ^ 2) τ) volume (-T) T := by
    convert IntervalIntegrable.sum S fun m _ => hind m using 1
    ext τ
    rw [Finset.sum_apply]
  have hGi : IntervalIntegrable G volume (-T) T :=
    ((hMN.intervalIntegrable _ _).const_mul _).add hsum
  calc ∫ τ in (-T)..T, (‖primePoly P PS χ ξ τ‖ * ‖M τ * N τ‖) ^ 2
      ≤ ∫ τ in (-T)..T, G τ :=
        intervalIntegral.integral_mono_on (by linarith)
          ((by fun_prop : Continuous fun τ =>
            (‖primePoly P PS χ ξ τ‖ * ‖M τ * N τ‖) ^ 2).intervalIntegrable _ _) hGi hpt
    _ = L ^ (-(2 * As)) * (∫ τ in (-T)..T, ‖M τ * N τ‖ ^ 2) +
          ∑ m ∈ S, ∫ τ in (-T)..T, Set.indicator (Set.Icc (m : ℝ) (m + 1))
            (fun _ => 4 * ε ^ 2 * ‖N (τm m)‖ ^ 2) τ := by
        simp only [G]
        rw [intervalIntegral.integral_add ((hMN.intervalIntegrable _ _).const_mul _) hsum,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun m _ => hind m]
    _ ≤ L ^ (-(2 * As)) * E + ∑ m ∈ S, 4 * ε ^ 2 * ‖N (τm m)‖ ^ 2 := by
        gcongr with m
        exact integral_indicator_Icc_le hT0 (by positivity) _
    _ = L ^ (-(2 * As)) * E + 4 * ε ^ 2 * ∑ m ∈ S, ‖N (τm m)‖ ^ 2 := by rw [mul_sum]
    _ ≤ L ^ (-(2 * As)) * E + 4 * ε ^ 2 * (C₀ * L ^ (2 * C + 1)) := by gcongr
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset
noncomputable def mulCoeff (I₁ I₂ : Finset ℕ) (u v : ℕ → ℂ) (l : ℕ) : ℂ :=
  ∑ mn ∈ I₁ ×ˢ I₂ with mn.1 * mn.2 = l, u mn.1 * v mn.2
theorem sum_mul_sum_eq {I₁ I₂: Finset ℕ} {N₁ N₂: ℕ} (hI₁: ∀ m ∈ I₁, 1 ≤ m ∧ m ≤ N₁)
    (hI₂ : ∀ n ∈ I₂, 1 ≤ n ∧ n ≤ N₂) (u v : ℕ → ℂ) (t : ℝ) :
    (∑ m ∈ I₁, u m * (m : ℂ) ^ ((t : ℂ) * Complex.I)) *
        (∑ n ∈ I₂, v n * (n : ℂ) ^ ((t : ℂ) * Complex.I)) =
      ∑ l ∈ Icc 1 (N₁ * N₂), mulCoeff I₁ I₂ u v l * (l : ℂ) ^ ((t : ℂ) * Complex.I) := by
  rw [sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to
    (g := fun mn : ℕ × ℕ => mn.1 * mn.2) (t := Icc 1 (N₁ * N₂)) fun mn hmn => ?_]
  · refine sum_congr rfl fun l _ => ?_
    rw [mulCoeff, sum_mul]
    refine sum_congr rfl fun mn hmn => ?_
    rw [mem_filter] at hmn
    rw [← hmn.2, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  · rw [mem_product] at hmn
    obtain ⟨hm₁, hm₂⟩ := hI₁ _ hmn.1
    obtain ⟨hn₁, hn₂⟩ := hI₂ _ hmn.2
    exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
      Nat.mul_le_mul hm₂ hn₂⟩
theorem card_filter_mul_eq_le {I₁ I₂: Finset ℕ} (hI₁: ∀ m ∈ I₁, 1 ≤ m) {l: ℕ} (hl: l ≠ 0) :
    #{mn ∈ I₁ ×ˢ I₂ | mn.1 * mn.2 = l} ≤ #l.divisors := by
  refine card_le_card_of_injOn Prod.fst (fun mn hmn => ?_) fun mn hmn mn' hmn' h => ?_
  · rw [mem_coe, mem_filter] at hmn
    exact Nat.mem_divisors.2 ⟨⟨mn.2, hmn.2.symm⟩, hl⟩
  · rw [mem_coe, mem_filter, mem_product] at hmn hmn'
    have h₁ : 0 < mn.1 := hI₁ _ hmn.1.1
    have h₂ : mn.1 * mn.2 = mn.1 * mn'.2 := by rw [hmn.2, h, hmn'.2]
    exact Prod.ext h (Nat.eq_of_mul_eq_mul_left h₁ h₂)
theorem norm_mulCoeff_le {I₁ I₂: Finset ℕ} (hI₁: ∀ m ∈ I₁, 1 ≤ m) {u v: ℕ → ℂ} {U V: ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : ∀ m ∈ I₁, ‖u m‖ ≤ U) (hv : ∀ n ∈ I₂, ‖v n‖ ≤ V) {l : ℕ}
    (hl : l ≠ 0) :
    ‖mulCoeff I₁ I₂ u v l‖ ≤ U * V * #l.divisors := by
  unfold mulCoeff
  refine (norm_sum_le _ _).trans ?_
  calc ∑ mn ∈ I₁ ×ˢ I₂ with mn.1 * mn.2 = l, ‖u mn.1 * v mn.2‖
      ≤ ∑ mn ∈ I₁ ×ˢ I₂ with mn.1 * mn.2 = l, U * V := by
        refine sum_le_sum fun mn hmn => ?_
        rw [mem_filter, mem_product] at hmn
        rw [norm_mul]
        exact mul_le_mul (hu _ hmn.1.1) (hv _ hmn.1.2) (norm_nonneg _) hU
    _ = #{mn ∈ I₁ ×ˢ I₂ | mn.1 * mn.2 = l} * (U * V) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ #l.divisors * (U * V) := by
        gcongr
        exact card_filter_mul_eq_le hI₁ hl
    _ = U * V * #l.divisors := by ring
theorem integral_norm_sum_mul_sum_sq_le {I₁ I₂: Finset ℕ} {N₁ N₂: ℕ}
    (hI₁ : ∀ m ∈ I₁, 1 ≤ m ∧ m ≤ N₁) (hI₂ : ∀ n ∈ I₂, 1 ≤ n ∧ n ≤ N₂) {u v : ℕ → ℂ} {U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : ∀ m ∈ I₁, ‖u m‖ ≤ U) (hv : ∀ n ∈ I₂, ‖v n‖ ≤ V) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ t in a..b, ‖(∑ m ∈ I₁, u m * (m : ℂ) ^ ((t : ℂ) * Complex.I)) *
        (∑ n ∈ I₂, v n * (n : ℂ) ^ ((t : ℂ) * Complex.I))‖ ^ 2 ≤
      (b - a + 8 * (N₁ * N₂ : ℕ) * (1 + Real.log (N₁ * N₂ : ℕ))) *
        (U ^ 2 * V ^ 2 * ((N₁ * N₂ : ℕ) * (1 + Real.log (N₁ * N₂ : ℕ)) ^ 3)) := by
  simp_rw [sum_mul_sum_eq hI₁ hI₂ u v]
  refine (integral_norm_dirichlet_sq_le _ _ a b).trans ?_
  have hlog := Real.log_natCast_nonneg (N₁ * N₂)
  have hab' := sub_nonneg.2 hab
  gcongr
  calc ∑ l ∈ Icc 1 (N₁ * N₂), ‖mulCoeff I₁ I₂ u v l‖ ^ 2
      ≤ ∑ l ∈ Icc 1 (N₁ * N₂), (U * V * #l.divisors) ^ 2 := by
        refine sum_le_sum fun l hl => ?_
        have hl0 : l ≠ 0 := by rw [mem_Icc] at hl; omega
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_mulCoeff_le (fun m hm => (hI₁ m hm).1) hU hV hu hv hl0) 2
    _ = U ^ 2 * V ^ 2 * ∑ l ∈ Icc 1 (N₁ * N₂), ((#l.divisors : ℕ) : ℝ) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by ring
    _ ≤ U ^ 2 * V ^ 2 * ((N₁ * N₂ : ℕ) * (1 + Real.log (N₁ * N₂ : ℕ)) ^ 3) := by
        gcongr
        exact sum_card_divisors_sq_le _
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open MeasureTheory
noncomputable def ft (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) * f x
theorem ft_eq_fourier (f: ℝ → ℂ): ft f = FourierTransform.fourier f := by
  funext ξ
  rw [Real.fourier_real_eq_integral_exp_smul, ft]
  congr 1 with x
  rw [smul_eq_mul]
  push_cast
  ring_nf
theorem fourierInv_eq_integral (g: ℝ → ℂ) (x: ℝ) :
    FourierTransformInv.fourierInv g x =
      ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * g ξ := by
  rw [Real.fourierInv_eq']
  congr 1 with ξ
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  push_cast
  ring_nf
theorem hasCompactSupport_of_lt_abs {f: ℝ → ℂ} {R: ℝ} (hsupp: ∀ x, R < |x| → f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => hsupp x ?_
  simpa [Real.norm_eq_abs] using hx
theorem iteratedDeriv_eq_zero_of_lt_abs {f: ℝ → ℂ} {R: ℝ}
    (hsupp : ∀ x, R < |x| → f x = 0) (k : ℕ) : ∀ x, R < |x| → iteratedDeriv k f x = 0 := by
  intro x hx
  have hts : tsupport f ⊆ Metric.closedBall 0 R := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    by_contra h
    exact hy (hsupp y (by simpa [Real.norm_eq_abs] using h))
  have hx' : x ∉ tsupport f := fun h => by
    have := hts h
    simp [Real.norm_eq_abs] at this
    linarith
  have := Function.notMem_support.1 fun h => hx' (support_iteratedFDeriv_subset (𝕜 := ℝ) k h)
  rw [iteratedDeriv_eq_iteratedFDeriv, this]
  rfl
theorem norm_ft_le {g: ℝ → ℂ} {R M: ℝ} (hR: 0 ≤ R) (hsupp: ∀ x, R < |x| → g x = 0)
    (hM : ∀ x, ‖g x‖ ≤ M) (ξ : ℝ) : ‖ft g ξ‖ ≤ 2 * R * M := by
  have hI : ft g ξ = ∫ x in Set.Icc (-R) R,
      Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) * g x := by
    rw [ft, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
    rw [hsupp x ?_, mul_zero]
    by_contra h
    exact hx (abs_le.1 (not_lt.1 h))
  rw [hI]
  refine (norm_setIntegral_le_of_norm_le_const (C := M) (by simp) fun x _ => ?_).trans
    (le_of_eq ?_)
  · rw [norm_mul, Complex.norm_exp]
    simpa using hM x
  · rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
theorem norm_ft_mul_le {f: ℝ → ℂ} {k: ℕ} (hf: ContDiff ℝ k f) {R M: ℝ} (hR: 0 ≤ R)
    (hsupp : ∀ x, R < |x| → f x = 0) (hM : ∀ x, ‖iteratedDeriv k f x‖ ≤ M) (ξ : ℝ) :
    (2 * Real.pi * |ξ|) ^ k * ‖ft f ξ‖ ≤ 2 * R * M := by
  have hint : ∀ n : ℕ, n ≤ (k : ℕ∞) → Integrable (iteratedDeriv n f) := fun n hn =>
    (hf.continuous_iteratedDeriv n (by exact_mod_cast hn)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_lt_abs (iteratedDeriv_eq_zero_of_lt_abs hsupp n))
  have hk := congrFun (Real.fourier_iteratedDeriv (N := k) hf hint le_rfl) ξ
  calc (2 * Real.pi * |ξ|) ^ k * ‖ft f ξ‖ = ‖ft (iteratedDeriv k f) ξ‖ := by
        rw [ft_eq_fourier, ft_eq_fourier, hk, norm_smul, norm_pow]
        simp [abs_of_pos Real.pi_pos]
    _ ≤ 2 * R * M := norm_ft_le hR (iteratedDeriv_eq_zero_of_lt_abs hsupp k) hM ξ
theorem integral_norm_ft_le {f: ℝ → ℂ} (hf: ContDiff ℝ 2 f) {R M₀ M₂: ℝ} (hR: 0 ≤ R)
    (hsupp : ∀ x, R < |x| → f x = 0) (hM₀ : ∀ x, ‖f x‖ ≤ M₀)
    (hM₂ : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ M₂) :
    Integrable (ft f) ∧ ∫ ξ : ℝ, ‖ft f ξ‖ ≤ 4 * R * (M₀ + M₂) := by
  have hfi : Integrable f :=
    hf.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_lt_abs hsupp)
  have hM : 0 ≤ M₀ + M₂ := add_nonneg ((norm_nonneg _).trans (hM₀ 0)) ((norm_nonneg _).trans (hM₂ 0))
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hg : Integrable fun ξ : ℝ => (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' hpi
  have hgI : ∫ ξ : ℝ, (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ = 1 / 2 := by
    rw [Measure.integral_comp_mul_left (fun y => (1 + y ^ 2)⁻¹), integral_univ_inv_one_add_sq,
      smul_eq_mul, abs_of_pos (by positivity)]
    field_simp
  have hb : ∀ ξ, ‖ft f ξ‖ ≤ 2 * R * (M₀ + M₂) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
    intro ξ
    have h0 := norm_ft_le hR hsupp hM₀ ξ
    have h2 := norm_ft_mul_le hf hR hsupp hM₂ ξ
    rw [mul_pow, sq_abs, ← mul_pow] at h2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hc : Continuous (ft f) := ft_eq_fourier f ▸
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfi
  have hi : Integrable (ft f) :=
    (hg.const_mul _).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  refine ⟨hi, (integral_mono hi.norm (hg.const_mul _) hb).trans ?_⟩
  rw [integral_const_mul, hgI]
  nlinarith
theorem ft_inversion {f: ℝ → ℂ} (hf: ContDiff ℝ 2 f) {R: ℝ}
    (hsupp : ∀ x, R < |x| → f x = 0) (x : ℝ) :
    ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * ft f ξ = f x := by
  have hsupp' : ∀ x, max R 0 < |x| → f x = 0 := fun x hx =>
    hsupp x ((le_max_left R 0).trans_lt hx)
  have hfc : Continuous f := hf.continuous
  have hfi : Integrable f :=
    hfc.integrable_of_hasCompactSupport (hasCompactSupport_of_lt_abs hsupp)
  obtain ⟨M₀, hM₀⟩ := hfc.bounded_above_of_compact_support (hasCompactSupport_of_lt_abs hsupp)
  obtain ⟨M₂, hM₂⟩ := (hf.continuous_iteratedDeriv 2 le_rfl).bounded_above_of_compact_support
    (hasCompactSupport_of_lt_abs (iteratedDeriv_eq_zero_of_lt_abs hsupp 2))
  have hFi := (integral_norm_ft_le hf (le_max_right R 0) hsupp' hM₀ hM₂).1
  rw [ft_eq_fourier] at hFi
  rw [← fourierInv_eq_integral, ft_eq_fourier, hfc.fourierInv_fourier_eq hfi hFi]
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided.Mellin
open ContDiff Real
variable {E F: Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
theorem contDiff_fderiv_apply {f: E → F} (hf: ContDiff ℝ ∞ f) (d: E) :
    ContDiff ℝ ∞ fun x => fderiv ℝ f x d :=
  (hf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const
theorem norm_iteratedFDeriv_fderiv_apply_le {f: E → F} (hf: ContDiff ℝ ∞ f) (d: E) (k: ℕ)
    (x : E) :
    ‖iteratedFDeriv ℝ k (fun x => fderiv ℝ f x d) x‖ ≤ ‖d‖ * ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
  have h := (ContinuousLinearMap.apply ℝ F d).norm_iteratedFDeriv_comp_left (n := k)
    ((hf.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).contDiffAt (x := x))
    (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L => by
    rw [ContinuousLinearMap.apply_apply, mul_comm]
    exact L.le_opNorm d
theorem deriv_comp_line {f: E → F} (hf: Differentiable ℝ f) (a d: E) (t: ℝ) :
    deriv (fun t => f (a + t • d)) t = fderiv ℝ f (a + t • d) d := by
  have h := ((hasDerivAt_id t).smul_const d).const_add a
  rw [one_smul] at h
  exact ((hf _).hasFDerivAt.comp_hasDerivAt t h).deriv
theorem iteratedDeriv_two_comp_line {f: E → F} (hf: ContDiff ℝ ∞ f) (a d: E) (t: ℝ) :
    iteratedDeriv 2 (fun t => f (a + t • d)) t =
      fderiv ℝ (fun x => fderiv ℝ f x d) (a + t • d) d := by
  have hd : ∀ {g : E → F}, ContDiff ℝ ∞ g → Differentiable ℝ g := fun hg =>
    hg.differentiable (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h : deriv (fun t => f (a + t • d)) = fun t => fderiv ℝ f (a + t • d) d :=
    funext (deriv_comp_line (hd hf) a d)
  rw [h]
  exact deriv_comp_line (f := fun x => fderiv ℝ f x d) (hd (contDiff_fderiv_apply hf d)) a d t
theorem exists_norm_iteratedFDeriv_le {f: E → F} (hf: ContDiff ℝ ∞ f) (hc: HasCompactSupport f)
    (n : ℕ) : ∃ P : ℝ, ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ P := by
  have hb : ∀ j : ℕ, ∃ P : ℝ, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ P := fun j =>
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv j)
  induction n with
  | zero =>
    obtain ⟨P, hP⟩ := hb 0
    exact ⟨P, fun j hj x => by rw [Nat.le_zero.1 hj]; exact hP x⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, hQ⟩ := hb (n + 1)
    refine ⟨max P Q, fun j hj x => ?_⟩
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · exact (hP j hj x).trans (le_max_left _ _)
    · exact (hQ x).trans (le_max_right _ _)
theorem iteratedDeriv_twist (c: ℝ) (k: ℕ) :
    iteratedDeriv k (fun y : ℝ => Complex.exp (2 * π * Complex.I * ((c * y : ℝ) : ℂ))) =
      fun y => (2 * π * Complex.I * c) ^ k *
        Complex.exp (2 * π * Complex.I * ((c * y : ℝ) : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have h : HasDerivAt (fun y : ℝ => 2 * π * Complex.I * ((c * y : ℝ) : ℂ))
        (2 * π * Complex.I * c) y := by
      have := ((hasDerivAt_id y).const_mul c).ofReal_comp.const_mul (2 * π * Complex.I)
      simpa using this
    rw [(h.cexp.const_mul _).deriv]
    ring
theorem norm_iteratedFDeriv_twist_le {φ: ℝ → ℂ} (hφ: ContDiff ℝ ∞ φ) {P: ℝ} {i: ℕ}
    (hP : ∀ j ≤ i, ∀ y, ‖iteratedFDeriv ℝ j φ y‖ ≤ P) (c y : ℝ) :
    ‖iteratedFDeriv ℝ i
        (fun y => φ y * Complex.exp (2 * π * Complex.I * ((c * y : ℝ) : ℂ))) y‖ ≤
      2 ^ i * P * (2 * π * (1 + |c|)) ^ i := by
  have he : ContDiff ℝ ∞ fun y : ℝ => Complex.exp (2 * π * Complex.I * ((c * y : ℝ) : ℂ)) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)))
  have hb : 1 ≤ 2 * π * (1 + |c|) := by
    nlinarith [two_le_pi, abs_nonneg c]
  refine (norm_iteratedFDeriv_mul_le hφ he y (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j φ y‖ *
      ‖iteratedFDeriv ℝ (i - j) (fun y : ℝ =>
        Complex.exp (2 * π * Complex.I * ((c * y : ℝ) : ℂ))) y‖ ≤
      (i.choose j : ℝ) * (P * (2 * π * (1 + |c|)) ^ i) := by
    intro j hj
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have he' : ‖iteratedFDeriv ℝ (i - j) (fun y : ℝ =>
        Complex.exp (2 * π * Complex.I * ((c * y : ℝ) : ℂ))) y‖ = (2 * π * |c|) ^ (i - j) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_twist, norm_mul, norm_pow,
        Complex.norm_exp]
      simp [abs_of_pos pi_pos]
    rw [he', mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (hP j hj' y) ?_ (by positivity)
      ((norm_nonneg _).trans (hP 0 (Nat.zero_le _) y))) (Nat.cast_nonneg _)
    calc (2 * π * |c|) ^ (i - j) ≤ (2 * π * (1 + |c|)) ^ (i - j) := by
          gcongr
          linarith
      _ ≤ (2 * π * (1 + |c|)) ^ i := pow_le_pow_right₀ hb (Nat.sub_le i j)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring
theorem plateau_eq_mul (t: ℝ) :
    plateau t = smoothTransition (5 - t) * smoothTransition (5 + t) := by
  rcases le_total 0 t with ht | ht
  · rw [plateau, abs_of_nonneg ht, smoothTransition.one_of_one_le (x := 5 + t) (by linarith),
      mul_one]
  · rw [plateau, abs_of_nonpos ht, smoothTransition.one_of_one_le (x := 5 - t) (by linarith),
      one_mul, sub_neg_eq_add]
theorem contDiff_plateau: ContDiff ℝ ∞ plateau := by
  have h : plateau = fun t => smoothTransition (5 - t) * smoothTransition (5 + t) :=
    funext plateau_eq_mul
  rw [h]
  exact (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
theorem plateau_eq_one {t: ℝ} (ht: |t| ≤ 4): plateau t = 1 :=
  smoothTransition.one_of_one_le (by linarith)
theorem plateau_eq_zero {t: ℝ} (ht: 5 ≤ |t|): plateau t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)
end Erdos408.OneSided.Mellin
end

section
namespace Erdos408.OneSided.Mellin
open ContDiff Real
noncomputable def logGap (X : ℝ) (p : ℝ × ℝ) : ℝ := exp p.2 * (X * (exp (p.1 / X) - 1))
noncomputable def gapKernel (φ : ℝ → ℂ) (X : ℝ) (p : ℝ × ℝ) : ℂ :=
  φ (logGap X p) * ((plateau (p.1 / 4) * plateau (p.2 / 4) : ℝ) : ℂ)
theorem contDiff_logGap (X: ℝ): ContDiff ℝ ∞ (logGap X) :=
  (contDiff_exp.comp contDiff_snd).mul (contDiff_const.mul
    ((contDiff_exp.comp (contDiff_fst.div_const X)).sub contDiff_const))
theorem norm_iteratedFDeriv_comp_clm_le {L: ℝ × ℝ →L[ℝ] ℝ} (hL: ‖L‖ ≤ 1) {h: ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (j : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ j (h ∘ L) p‖ ≤ ‖iteratedDeriv j h (L p)‖ := by
  rw [L.iteratedFDeriv_comp_right hh p (by exact_mod_cast le_top),
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL)
theorem abs_exp_sub_one_le_mul (t: ℝ): |exp t - 1| ≤ |t| * exp |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [add_one_le_exp t])]
    have h := add_one_le_exp (-t)
    have h' := exp_pos t
    rw [exp_neg] at h
    have : (-t + 1) * exp t ≤ 1 := by
      calc (-t + 1) * exp t ≤ (exp t)⁻¹ * exp t := by gcongr
        _ = 1 := inv_mul_cancel₀ h'.ne'
    nlinarith
  · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith [exp_le_one_iff.2 ht])]
    nlinarith [add_one_le_exp t, one_le_exp (neg_nonneg.2 ht)]
theorem norm_iteratedDeriv_gap_le {X: ℝ} (hX: 2 ≤ X) (j: ℕ) {ζ: ℝ} (hζ: |ζ| ≤ 20) :
    ‖iteratedDeriv j (fun ζ => X * (exp (ζ / X) - 1)) ζ‖ ≤ 20 * exp 10 := by
  have hX0 : 0 < X := by linarith
  have hq : |ζ| / X ≤ 10 := by
    rw [div_le_iff₀ hX0]
    linarith
  cases j with
  | zero =>
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hX0]
    refine (mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_mul _) hX0.le).trans ?_
    rw [abs_div, abs_of_pos hX0, ← mul_assoc, mul_div_cancel₀ _ hX0.ne']
    gcongr
  | succ m =>
    have hd : deriv (fun ζ => X * (exp (ζ / X) - 1)) = fun ζ => exp (X⁻¹ * ζ) := by
      funext ζ
      have h := (((hasDerivAt_id' ζ).div_const X).exp.sub_const 1).const_mul X
      rw [h.deriv]
      field_simp
    rw [iteratedDeriv_succ', hd, iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (exp_pos _), abs_pow, abs_inv, abs_of_pos hX0]
    have h1 : (X⁻¹) ^ m ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have h2 : exp (X⁻¹ * ζ) ≤ exp 10 := by
      refine exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_inv, abs_of_pos hX0, inv_mul_eq_div]
      exact hq
    calc (X⁻¹) ^ m * exp (X⁻¹ * ζ) ≤ 1 * exp 10 := by gcongr
      _ ≤ 20 * exp 10 := by nlinarith [exp_pos 10]
theorem norm_iteratedFDeriv_logGap_le {X: ℝ} (hX: 2 ≤ X) {i: ℕ} (hi: i ≤ 4)
    {p : ℝ × ℝ} (hp : ‖p‖ ≤ 20) :
    ‖iteratedFDeriv ℝ i (logGap X) p‖ ≤ 16 * exp 20 * (20 * exp 10) := by
  have h1 : ‖p.1‖ ≤ 20 := (le_max_left _ _).trans hp
  have h2 : ‖p.2‖ ≤ 20 := (le_max_right _ _).trans hp
  have hg : ContDiff ℝ ∞ fun ζ => X * (exp (ζ / X) - 1) :=
    contDiff_const.mul ((contDiff_exp.comp (contDiff_id.div_const X)).sub contDiff_const)
  have hy : logGap X = fun p => (exp ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p *
      ((fun ζ => X * (exp (ζ / X) - 1)) ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) p := rfl
  rw [hy]
  refine (norm_iteratedFDeriv_mul_le (contDiff_exp.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff)
    (hg.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff) p (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (exp ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p‖ *
      ‖iteratedFDeriv ℝ (i - j)
        ((fun ζ => X * (exp (ζ / X) - 1)) ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) p‖ ≤
      (i.choose j : ℝ) * (exp 20 * (20 * exp 10)) := by
    intro j _
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (exp_pos _).le)
      (Nat.cast_nonneg _)
    · refine (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
        contDiff_exp j p).trans ?_
      rw [iteratedDeriv_eq_iterate, iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.2 ((le_abs_self _).trans h2)
    · exact (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hg _ p).trans
        (norm_iteratedDeriv_gap_le hX _ h1)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  have h16 : (2 : ℝ) ^ i ≤ 16 := by
    calc (2 : ℝ) ^ i ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hi
      _ = 16 := by norm_num
  push_cast
  rw [mul_assoc 16]
  exact mul_le_mul_of_nonneg_right h16 (by positivity)
theorem contDiff_gapKernel {φ: ℝ → ℂ} (hφ: ContDiff ℝ ∞ φ) (X: ℝ) :
    ContDiff ℝ ∞ (gapKernel φ X) :=
  (hφ.comp (contDiff_logGap X)).mul (Complex.ofRealCLM.contDiff.comp
    ((contDiff_plateau.comp (contDiff_fst.div_const 4)).mul
      (contDiff_plateau.comp (contDiff_snd.div_const 4))))
theorem gapKernel_eq_zero (φ: ℝ → ℂ) (X: ℝ) {p: ℝ × ℝ} (hp: 20 < ‖p‖) :
    gapKernel φ X p = 0 := by
  rcases lt_max_iff.1 hp with h | h
  · have : 5 ≤ |p.1 / 4| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), le_div_iff₀ (by norm_num)]
      rw [Real.norm_eq_abs] at h
      linarith
    simp [gapKernel, plateau_eq_zero this]
  · have : 5 ≤ |p.2 / 4| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), le_div_iff₀ (by norm_num)]
      rw [Real.norm_eq_abs] at h
      linarith
    simp [gapKernel, plateau_eq_zero this]
theorem exists_norm_iteratedFDeriv_gapKernel_le: ∃ B: ℝ, 0 ≤ B ∧ ∀ (φ: ℝ → ℂ) (X K: ℝ),
    ContDiff ℝ ∞ φ → 2 ≤ X → (∀ i ≤ 4, ∀ y, ‖iteratedFDeriv ℝ i φ y‖ ≤ K) →
      ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n (gapKernel φ X) p‖ ≤ B * K := by
  set c : ℝ × ℝ → ℂ := fun p => ((plateau (p.1 / 4) * plateau (p.2 / 4) : ℝ) : ℂ) with hc
  have hcd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp
    ((contDiff_plateau.comp (contDiff_fst.div_const 4)).mul
      (contDiff_plateau.comp (contDiff_snd.div_const 4)))
  have hcs : HasCompactSupport c := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 20) fun p hp => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hp
    have h := gapKernel_eq_zero (fun _ => 1) 0 hp
    simp only [gapKernel, one_mul] at h
    exact h
  obtain ⟨Q, hQ⟩ := exists_norm_iteratedFDeriv_le hcd hcs 4
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0 (Nat.zero_le _) 0)
  set A : ℝ := 16 * exp 20 * (20 * exp 10) with hA
  have hA1 : 1 ≤ A := by
    have h20 := add_one_le_exp 20
    have h10 := add_one_le_exp 10
    calc (1 : ℝ) ≤ 16 * 1 * (20 * 1) := by norm_num
      _ ≤ 16 * exp 20 * (20 * exp 10) := by gcongr <;> linarith
  refine ⟨16 * (24 * A ^ 4) * Q, by positivity, fun φ X K hφ hX hK n hn p => ?_⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
  rcases le_or_gt ‖p‖ 20 with hp | hp
  ·
    have hcomp : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (φ ∘ logGap X) p‖ ≤ 24 * A ^ 4 * K := by
      intro j hj
      refine (norm_iteratedFDeriv_comp_le hφ (contDiff_logGap X)
        (by exact_mod_cast le_top) p (fun i hi => hK i (hi.trans hj) _)
        fun i hi1 hi => (norm_iteratedFDeriv_logGap_le hX (hi.trans hj) hp).trans
          (le_self_pow₀ hA1 (by omega))).trans ?_
      have hf : (j.factorial : ℝ) ≤ 24 := by
        have : j.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hj
        exact_mod_cast this
      have hAj : A ^ j ≤ A ^ 4 := pow_le_pow_right₀ hA1 hj
      calc (j.factorial : ℝ) * K * A ^ j ≤ 24 * K * A ^ 4 := by gcongr
        _ = 24 * A ^ 4 * K := by ring
    have hk : gapKernel φ X = fun p => (φ ∘ logGap X) p * c p := rfl
    rw [hk]
    refine (norm_iteratedFDeriv_mul_le (hφ.comp (contDiff_logGap X))
      hcd p (by exact_mod_cast le_top)).trans ?_
    have hterm : ∀ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (φ ∘ logGap X) p‖ *
        ‖iteratedFDeriv ℝ (n - j) c p‖ ≤ (n.choose j : ℝ) * (24 * A ^ 4 * K * Q) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hcomp j (hj'.trans hn))
        (hQ _ ((Nat.sub_le n j).trans hn) p) (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    have h16 : (2 : ℝ) ^ n ≤ 16 := by
      calc (2 : ℝ) ^ n ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hn
        _ = 16 := by norm_num
    push_cast
    calc (2 : ℝ) ^ n * (24 * A ^ 4 * K * Q) ≤ 16 * (24 * A ^ 4 * K * Q) :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = 16 * (24 * A ^ 4) * Q * K := by ring
  ·
    have h : gapKernel φ X =ᶠ[nhds p] fun _ => 0 :=
      Filter.eventually_of_mem ((show IsOpen {q : ℝ × ℝ | 20 < ‖q‖} from isOpen_lt continuous_const continuous_norm).mem_nhds hp)
        fun q hq => gapKernel_eq_zero φ X hq
    rw [(h.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity
theorem abs_log_sub_log_le {w w' : ℝ} (hw: 1 ≤ w) (hw' : 1 ≤ w') :
    |log w - log w'| ≤ |w - w'| := by
  have h : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → log a - log b ≤ |a - b| := fun a b ha hb => by
    rw [← log_div (by positivity) (by positivity)]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    rcases le_total 0 (a - b) with hab | hab
    · rw [abs_of_nonneg hab]
      nlinarith
    · nlinarith [abs_nonneg (a - b)]
  rw [abs_le]
  constructor
  · have := h w' w hw' hw
    rw [abs_sub_comm] at this
    linarith
  · exact h w w' hw hw'
theorem gapKernel_log {φ: ℝ → ℂ} (hφ: ∀ y, 5 ≤ |y| → φ y = 0) {X: ℝ} (hX: 0 < X)
    {w w' : ℝ} (hw : 1 ≤ w) (hw' : 1 ≤ w') (hw'16 : w' ≤ 16) :
    gapKernel φ X (X * (log w - log w'), log w') = φ (X * (w - w')) := by
  have hy : logGap X (X * (log w - log w'), log w') = X * (w - w') := by
    simp only [logGap]
    rw [mul_div_cancel_left₀ _ hX.ne', exp_sub, exp_log (by positivity),
      exp_log (by positivity)]
    field_simp
  have hz : plateau (log w' / 4) = 1 := by
    refine plateau_eq_one ?_
    have h0 : 0 ≤ log w' := log_nonneg hw'
    have h1 : log w' ≤ w' - 1 := log_le_sub_one_of_pos (by positivity)
    rw [abs_of_nonneg (by positivity)]
    linarith
  rw [gapKernel, hy, hz, mul_one]
  by_cases h : φ (X * (w - w')) = 0
  · rw [h, zero_mul]
  ·
    have h5 : |X * (w - w')| < 5 := by
      by_contra h'
      exact h (hφ _ (not_lt.1 h'))
    have hζ : plateau (X * (log w - log w') / 4) = 1 := by
      refine plateau_eq_one ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_of_pos hX]
      rw [abs_mul, abs_of_pos hX] at h5
      have := mul_le_mul_of_nonneg_left (abs_log_sub_log_le hw hw') hX.le
      linarith
    rw [hζ, Complex.ofReal_one, mul_one]
end Erdos408.OneSided.Mellin
end

section
namespace Erdos408.OneSided.Mellin
open MeasureTheory ContDiff Real
noncomputable def ft2 (F : ℝ × ℝ → ℂ) (v s : ℝ) : ℂ :=
  ft (fun z => ft (fun ζ => F (ζ, z)) v) s
theorem ft_iteratedDeriv {f: ℝ → ℂ} {k: ℕ} (hf: ContDiff ℝ k f) {R: ℝ}
    (hsupp : ∀ x, R < |x| → f x = 0) (ξ : ℝ) :
    ft (iteratedDeriv k f) ξ = (2 * π * Complex.I * ξ) ^ k * ft f ξ := by
  have hint : ∀ n : ℕ, n ≤ (k : ℕ∞) → Integrable (iteratedDeriv n f) := fun n hn =>
    (hf.continuous_iteratedDeriv n (by exact_mod_cast hn)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_lt_abs (iteratedDeriv_eq_zero_of_lt_abs hsupp n))
  have hk := congrFun (Real.fourier_iteratedDeriv (N := k) hf hint le_rfl) ξ
  rw [ft_eq_fourier, ft_eq_fourier, hk, smul_eq_mul]
theorem mul_norm_ft_le {g: ℝ → ℂ} {R M c: ℝ} (hR: 0 ≤ R) (hc: 0 ≤ c)
    (hsupp : ∀ x, R < |x| → g x = 0) (hM : ∀ x, c * ‖g x‖ ≤ M) (ξ : ℝ) :
    c * ‖ft g ξ‖ ≤ 2 * R * M := by
  rcases hc.eq_or_lt with rfl | hc
  · have := (mul_nonneg hc (norm_nonneg (g 0))).trans (hM 0)
    rw [zero_mul]
    positivity
  · have h := norm_ft_le hR hsupp (fun x => (le_div_iff₀' hc).2 (hM x)) ξ
    rw [mul_div_assoc', le_div_iff₀' hc] at h
    linarith
theorem continuous_ft_param {f: ℝ → ℝ → ℂ} (hf: Continuous (Function.uncurry f)) {R: ℝ}
    (hsupp : ∀ t x, R < |x| → f t x = 0) :
    Continuous fun q : ℝ × ℝ => ft (f q.1) q.2 := by
  have h : (fun q : ℝ × ℝ => ft (f q.1) q.2) = fun q => ∫ x in Set.Icc (-R) R,
      Complex.exp (-(2 * π * Complex.I * (x : ℂ) * (q.2 : ℂ))) * f q.1 x := by
    funext q
    rw [ft, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
    rw [hsupp q.1 x ?_, mul_zero]
    by_contra h
    exact hx (abs_le.1 (not_lt.1 h))
  rw [h]
  refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
  have hf' : Continuous fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.2 :=
    hf.comp (continuous_fst.fst.prodMk continuous_snd)
  exact (Complex.continuous_exp.comp (by fun_prop)).mul hf'
variable {F: ℝ × ℝ → ℂ} {R M: ℝ}
theorem fderiv_apply_eq_zero (hsupp: ∀ p: ℝ × ℝ, R < ‖p‖ → F p = 0) (d: ℝ × ℝ) :
    ∀ p : ℝ × ℝ, R < ‖p‖ → fderiv ℝ F p d = 0 := by
  intro p hp
  have h : F =ᶠ[nhds p] fun _ => 0 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hp)
      fun q hq => hsupp q hq
  rw [h.fderiv_eq, fderiv_const_apply, zero_apply]
theorem slice_fst {F: ℝ × ℝ → ℂ} (hF: ContDiff ℝ ∞ F)
    (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (z : ℝ) :
    ContDiff ℝ 2 (fun ζ => F (ζ, z)) ∧ (∀ ζ, R < |ζ| → F (ζ, z) = 0) ∧
      ∀ ζ, ‖iteratedDeriv 2 (fun ζ => F (ζ, z)) ζ‖ ≤ ‖iteratedFDeriv ℝ 2 F (ζ, z)‖ := by
  have hl : (fun ζ => F (ζ, z)) = fun ζ => F ((0, z) + ζ • (1, 0)) := by
    funext ζ
    simp
  refine ⟨(hF.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp),
    fun ζ hζ => hsupp _ (hζ.trans_le (le_max_left _ _)), fun ζ => ?_⟩
  rw [hl, iteratedDeriv_two_comp_line hF]
  have h1 := norm_iteratedFDeriv_fderiv_apply_le (contDiff_fderiv_apply hF (1, 0)) (1, 0) 0
    ((0, z) + ζ • (1, 0))
  have h2 := norm_iteratedFDeriv_fderiv_apply_le hF (1, 0) 1 ((0, z) + ζ • (1, 0))
  simp only [norm_iteratedFDeriv_zero, Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one,
    one_mul] at h1 h2
  convert h1.trans h2 using 3
  simp
theorem slice_snd {F: ℝ × ℝ → ℂ} (hF: ContDiff ℝ ∞ F)
    (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (ζ : ℝ) :
    ContDiff ℝ 2 (fun z => F (ζ, z)) ∧ (∀ z, R < |z| → F (ζ, z) = 0) ∧
      ∀ z, ‖iteratedDeriv 2 (fun z => F (ζ, z)) z‖ ≤ ‖iteratedFDeriv ℝ 2 F (ζ, z)‖ := by
  have hl : (fun z => F (ζ, z)) = fun z => F ((ζ, 0) + z • (0, 1)) := by
    funext z
    simp
  refine ⟨(hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
    fun z hz => hsupp _ (hz.trans_le (le_max_right _ _)), fun z => ?_⟩
  rw [hl, iteratedDeriv_two_comp_line hF]
  have h1 := norm_iteratedFDeriv_fderiv_apply_le (contDiff_fderiv_apply hF (0, 1)) (0, 1) 0
    ((ζ, 0) + z • (0, 1))
  have h2 := norm_iteratedFDeriv_fderiv_apply_le hF (0, 1) 1 ((ζ, 0) + z • (0, 1))
  simp only [norm_iteratedFDeriv_zero, Prod.norm_def, norm_one, norm_zero, max_eq_right zero_le_one,
    one_mul] at h1 h2
  convert h1.trans h2 using 3
  simp
theorem ft_slice_eq_zero (hsupp: ∀ p: ℝ × ℝ, R < ‖p‖ → F p = 0) (v z: ℝ) (hz: R < |z|) :
    ft (fun ζ => F (ζ, z)) v = 0 := by
  have h : ∀ ζ, F (ζ, z) = 0 := fun ζ => hsupp _ (hz.trans_le (le_max_right _ _))
  simp [ft, h]
set_option maxHeartbeats 800000 in
theorem ft2_swap (hF: Continuous F) (hsupp: ∀ p: ℝ × ℝ, R < ‖p‖ → F p = 0) (v s: ℝ) :
    ft2 F v s = ft (fun ζ => ft (fun z => F (ζ, z)) s) v := by
  have hi : Integrable (Function.uncurry fun z ζ : ℝ =>
      Complex.exp (-(2 * π * Complex.I * (z : ℂ) * (s : ℂ))) *
        (Complex.exp (-(2 * π * Complex.I * (ζ : ℂ) * (v : ℂ))) * F (ζ, z)))
      (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_exp.comp (by fun_prop)).mul
        ((Complex.continuous_exp.comp (by fun_prop)).mul (hF.comp continuous_swap))
    · refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun p hp => ?_
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hp
      have hp' : R < ‖(p.2, p.1)‖ := by
        rwa [Prod.norm_def, max_comm, ← Prod.norm_def]
      show _ * (_ * F (p.2, p.1)) = 0
      rw [hsupp _ hp', mul_zero, mul_zero]
  simp only [ft2, ft, ← integral_const_mul]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ : ℝ => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun z : ℝ => ?_)
  ring
theorem norm_ft2_le (hF: ContDiff ℝ ∞ F) (hR: 0 ≤ R) (hsupp: ∀ p: ℝ × ℝ, R < ‖p‖ → F p = 0)
    (hM : ∀ n ≤ 2, ∀ p, ‖iteratedFDeriv ℝ n F p‖ ≤ M) (v s : ℝ) :
    ‖ft2 F v s‖ ≤ 4 * R ^ 2 * M ∧ (2 * π * |v|) ^ 2 * ‖ft2 F v s‖ ≤ 4 * R ^ 2 * M ∧
      (2 * π * |s|) ^ 2 * ‖ft2 F v s‖ ≤ 4 * R ^ 2 * M := by
  have hM₀ : ∀ p, ‖F p‖ ≤ M := fun p => by
    simpa using hM 0 (Nat.zero_le _) p
  have hH₀ : ∀ z, ‖ft (fun ζ => F (ζ, z)) v‖ ≤ 2 * R * M := fun z =>
    norm_ft_le hR (slice_fst hF hsupp z).2.1 (fun ζ => hM₀ _) v
  have hH₂ : ∀ z, (2 * π * |v|) ^ 2 * ‖ft (fun ζ => F (ζ, z)) v‖ ≤ 2 * R * M := fun z =>
    norm_ft_mul_le (slice_fst hF hsupp z).1 hR (slice_fst hF hsupp z).2.1
      (fun ζ => ((slice_fst hF hsupp z).2.2 ζ).trans (hM 2 le_rfl _)) v
  have hK₂ : ∀ ζ, (2 * π * |s|) ^ 2 * ‖ft (fun z => F (ζ, z)) s‖ ≤ 2 * R * M := fun ζ =>
    norm_ft_mul_le (slice_snd hF hsupp ζ).1 hR (slice_snd hF hsupp ζ).2.1
      (fun z => ((slice_snd hF hsupp ζ).2.2 z).trans (hM 2 le_rfl _)) s
  have hKsupp : ∀ ζ, R < |ζ| → ft (fun z => F (ζ, z)) s = 0 := fun ζ hζ => by
    have h : ∀ z, F (ζ, z) = 0 := fun z => hsupp _ (hζ.trans_le (le_max_left _ _))
    simp [ft, h]
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_ft_le hR (ft_slice_eq_zero hsupp v) hH₀ s).trans (le_of_eq ?_)
    ring
  · refine (mul_norm_ft_le hR (by positivity) (ft_slice_eq_zero hsupp v) hH₂ s).trans
      (le_of_eq ?_)
    ring
  · rw [ft2_swap hF.continuous hsupp]
    refine (mul_norm_ft_le hR (by positivity) hKsupp hK₂ v).trans (le_of_eq ?_)
    ring
theorem iteratedDeriv_slice_fst {F: ℝ × ℝ → ℂ} (hF: ContDiff ℝ ∞ F) (ζ z: ℝ) :
    iteratedDeriv 2 (fun ζ => F (ζ, z)) ζ =
      fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) (ζ, z) (1, 0) := by
  have hl : (fun ζ => F (ζ, z)) = fun ζ => F ((0, z) + ζ • (1, 0)) := by
    funext ζ
    simp
  rw [hl, iteratedDeriv_two_comp_line hF]
  simp
theorem norm_ft2_mul_le (hF: ContDiff ℝ ∞ F) (hR: 0 ≤ R)
    (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (hM : ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n F p‖ ≤ M)
    (v s : ℝ) : (1 + |v|) ^ 2 * (1 + |s|) ^ 2 * ‖ft2 F v s‖ ≤ 64 * R ^ 2 * M := by
  set Ψ : ℝ × ℝ → ℂ := fun p => fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (1, 0) with hΨ
  have hΨc : ContDiff ℝ ∞ Ψ := contDiff_fderiv_apply (contDiff_fderiv_apply hF _) _
  have hΨsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → Ψ p = 0 :=
    fderiv_apply_eq_zero (fderiv_apply_eq_zero hsupp _) _
  have hΨM : ∀ n ≤ 2, ∀ p, ‖iteratedFDeriv ℝ n Ψ p‖ ≤ M := by
    intro n hn p
    have h1 := norm_iteratedFDeriv_fderiv_apply_le (contDiff_fderiv_apply hF (1, 0)) (1, 0) n p
    have h2 := norm_iteratedFDeriv_fderiv_apply_le hF (1, 0) (n + 1) p
    simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, one_mul] at h1 h2
    exact h1.trans (h2.trans (hM _ (by omega) p))
  have hid : ft2 Ψ v s = (2 * π * Complex.I * v) ^ 2 * ft2 F v s := by
    have h : ∀ z, ft (fun ζ => Ψ (ζ, z)) v =
        (2 * π * Complex.I * v) ^ 2 * ft (fun ζ => F (ζ, z)) v := fun z => by
      rw [← ft_iteratedDeriv (slice_fst hF hsupp z).1 (slice_fst hF hsupp z).2.1]
      congr 1 with ζ
      rw [iteratedDeriv_slice_fst hF]
    simp only [ft2, h]
    rw [ft, ft, ← integral_const_mul]
    congr 1 with z
    ring
  have hnorm : ‖ft2 Ψ v s‖ = (2 * π * |v|) ^ 2 * ‖ft2 F v s‖ := by
    rw [hid, norm_mul, norm_pow]
    simp [abs_of_pos pi_pos]
  have hmix := (norm_ft2_le hΨc hR hΨsupp hΨM v s).2.2
  rw [hnorm] at hmix
  obtain ⟨h0, hv, hs⟩ := norm_ft2_le hF hR hsupp (fun n hn => hM n (by omega)) v s
  set N := ‖ft2 F v s‖
  have hpi : 1 ≤ (2 * π) ^ 2 := by nlinarith [two_le_pi]
  have hv' : (1 + |v|) ^ 2 ≤ 2 * (1 + (2 * π * |v|) ^ 2) := by
    nlinarith [sq_nonneg (1 - |v|), sq_nonneg |v|]
  have hs' : (1 + |s|) ^ 2 ≤ 2 * (1 + (2 * π * |s|) ^ 2) := by
    nlinarith [sq_nonneg (1 - |s|), sq_nonneg |s|]
  have hN : 0 ≤ N := norm_nonneg _
  calc (1 + |v|) ^ 2 * (1 + |s|) ^ 2 * N
      ≤ 2 * (1 + (2 * π * |v|) ^ 2) * (2 * (1 + (2 * π * |s|) ^ 2)) * N := by gcongr
    _ = 4 * (N + (2 * π * |v|) ^ 2 * N + (2 * π * |s|) ^ 2 * N +
        (2 * π * |s|) ^ 2 * ((2 * π * |v|) ^ 2 * N)) := by ring
    _ ≤ 4 * (4 * R ^ 2 * M + 4 * R ^ 2 * M + 4 * R ^ 2 * M + 4 * R ^ 2 * M) := by gcongr
    _ = 64 * R ^ 2 * M := by ring
set_option maxHeartbeats 1600000 in
private theorem continuousRealSwap {g: ℝ × ℝ → ℂ} (hg: Continuous g) :
    Continuous (fun p : ℝ × ℝ => g (p.2,p.1)) := by
  exact Continuous.comp (f := Prod.swap) (g := g) hg continuous_swap

theorem continuous_ft2 (hF: Continuous F) (hsupp: ∀ p: ℝ × ℝ, R < ‖p‖ → F p = 0) :
    Continuous fun q : ℝ × ℝ => ft2 F q.1 q.2 := by
  have h1 : Continuous fun q : ℝ × ℝ => ft (fun ζ => F (ζ, q.1)) q.2 :=
    continuous_ft_param (R := R) (f := fun z ζ => F (ζ, z)) (hF.comp continuous_swap)
      fun z ζ hζ => hsupp _ (hζ.trans_le (le_max_left _ _))
  exact continuous_ft_param (R := R) (f := fun v z => ft (fun ζ => F (ζ, z)) v) (continuousRealSwap (g := fun q : ℝ × ℝ => ft (fun ζ => F (ζ, q.1)) q.2) h1)
    fun v z hz => ft_slice_eq_zero hsupp v z hz
private theorem continuousFixedFirst (G: ℝ × ℝ → ℂ) (hG: Continuous G) (v: ℝ) :
    Continuous (fun s : ℝ => G (v,s)) := by
  exact Continuous.comp (g := G) (f := fun s : ℝ => (v,s)) hG (continuous_const.prodMk continuous_id)

private theorem continuousFixedFrequency (G: ℝ × ℝ → ℂ) (hG: Continuous G) (v: ℝ) :
    Continuous (fun z : ℝ => G (z, v)) := by
  exact Continuous.comp (g := G) (f := fun z : ℝ => (z,v)) hG (continuous_id.prodMk continuous_const)

private theorem continuousPartialTransform {F: ℝ × ℝ → ℂ} {R: ℝ}
    (hF : Continuous F) (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (v : ℝ) :
    Continuous (fun z : ℝ => ft (fun ζ => F (ζ, z)) v) := by
  let G (q : ℝ × ℝ) : ℂ := ft (fun ζ => F (ζ, q.1)) q.2
  have hG : Continuous G := continuous_ft_param (R := R) (f := fun z ζ => F (ζ,z))
    (continuousRealSwap (g := F) hF) (fun z ζ hζ => hsupp _ (hζ.trans_le (le_max_left _ _)))
  exact continuousFixedFrequency G hG v

set_option maxHeartbeats 1600000 in
private theorem invertSecondCoordinate (hF: ContDiff ℝ ∞ F) (hR: 0 ≤ R)
    (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (hM : ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n F p‖ ≤ M)
    (v z : ℝ) : (∫ s : ℝ, Complex.exp (2 * π * Complex.I * (z : ℂ) * (s : ℂ)) * ft2 F v s) = ft (fun ζ => F (ζ,z)) v := by
  set H : ℝ → ℂ := fun z => ft (fun ζ => F (ζ, z)) v with hH
  have hc : Continuous H := continuousPartialTransform hF.continuous hsupp v
  have hi : Integrable H :=
    hc.integrable_of_hasCompactSupport (hasCompactSupport_of_lt_abs (ft_slice_eq_zero hsupp v))
  have hFc : Continuous (ft H) := by
    change Continuous (fun s : ℝ => ft2 F v s)
    exact continuousFixedFirst (fun q : ℝ × ℝ => ft2 F q.1 q.2) (continuous_ft2 hF.continuous hsupp) v
  have hb : ∀ s, ‖ft H s‖ ≤ 64 * R ^ 2 * M * (1 + s ^ 2)⁻¹ := fun s => by
    have h := norm_ft2_mul_le hF hR hsupp hM v s
    have h1 : 1 ≤ (1 + |v|) ^ 2 := by nlinarith [abs_nonneg v]
    have h2 : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hN : 0 ≤ ‖ft2 F v s‖ := norm_nonneg _
    calc ‖ft H s‖ * (1 + s ^ 2) = (1 + s ^ 2) * ‖ft2 F v s‖ := mul_comm _ _
      _ ≤ (1 + |v|) ^ 2 * (1 + |s|) ^ 2 * ‖ft2 F v s‖ :=
          mul_le_mul_of_nonneg_right (by nlinarith) hN
      _ ≤ 64 * R ^ 2 * M := h
  have hFi : Integrable (ft H) :=
    (integrable_inv_one_add_sq.const_mul _).mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  rw [ft_eq_fourier] at hFi
  have hinv := congrFun (hc.fourierInv_fourier_eq hi hFi) z
  rw [fourierInv_eq_integral, ← ft_eq_fourier] at hinv
  exact hinv
theorem ft2_inversion (hF: ContDiff ℝ ∞ F) (hR: 0 ≤ R)
    (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (hM : ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n F p‖ ≤ M)
    (ζ z : ℝ) :
    ∫ v : ℝ, Complex.exp (2 * π * Complex.I * (ζ : ℂ) * (v : ℂ)) *
      ∫ s : ℝ, Complex.exp (2 * π * Complex.I * (z : ℂ) * (s : ℂ)) * ft2 F v s = F (ζ, z) := by
  calc
    _ = ∫ v : ℝ, Complex.exp (2 * π * Complex.I * (ζ : ℂ) * (v : ℂ)) * ft (fun t => F (t,z)) v := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun v : ℝ => ?_)
      exact congrArg (fun t : ℂ => Complex.exp (2 * π * Complex.I * (ζ : ℂ) * (v : ℂ)) * t)
        (invertSecondCoordinate hF hR hsupp hM v z)
    _ = F (ζ,z) := ft_inversion (slice_fst hF hsupp z).1 (slice_fst hF hsupp z).2.1 ζ
end Erdos408.OneSided.Mellin
end

section
namespace Erdos408.OneSided
open MeasureTheory Real ContDiff Mellin
noncomputable def plateauTwist (lam y : ℝ) : ℂ :=
  (plateau y : ℂ) * Complex.exp (2 * π * Complex.I * ((lam * y : ℝ) : ℂ))
private theorem contDiff_plateauTwist (lam: ℝ): ContDiff ℝ ∞ (plateauTwist lam) :=
  (Complex.ofRealCLM.contDiff.comp contDiff_plateau).mul
    (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id))))
private theorem exists_norm_iteratedFDeriv_plateauTwist_le: ∃ C: ℝ, 0 ≤ C ∧
    ∀ Λ lam : ℝ, 1 ≤ Λ → |lam| ≤ Λ → ∀ i ≤ 4, ∀ y,
      ‖iteratedFDeriv ℝ i (plateauTwist lam) y‖ ≤ C * Λ ^ 4 := by
  have hc : HasCompactSupport fun t => (plateau t : ℂ) := by
    refine hasCompactSupport_of_lt_abs (R := 5) fun t ht => ?_
    rw [plateau_eq_zero ht.le, Complex.ofReal_zero]
  obtain ⟨P, hP⟩ := exists_norm_iteratedFDeriv_le
    (Complex.ofRealCLM.contDiff.comp contDiff_plateau) hc 4
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0 (Nat.zero_le _) 0)
  refine ⟨16 * P * (4 * π) ^ 4, by positivity, fun Λ lam hΛ hlam i hi y => ?_⟩
  refine (norm_iteratedFDeriv_twist_le (Complex.ofRealCLM.contDiff.comp contDiff_plateau)
    (fun j hj => hP j (hj.trans hi)) lam y).trans ?_
  have h1 : 1 ≤ 2 * π * (1 + |lam|) := by nlinarith [two_le_pi, abs_nonneg lam]
  have h2 : 2 * π * (1 + |lam|) ≤ 4 * π * Λ := by nlinarith [pi_pos]
  calc 2 ^ i * P * (2 * π * (1 + |lam|)) ^ i ≤ 2 ^ 4 * P * (2 * π * (1 + |lam|)) ^ 4 := by
        gcongr
        norm_num
    _ ≤ 2 ^ 4 * P * (4 * π * Λ) ^ 4 := by gcongr
    _ = 16 * P * (4 * π) ^ 4 * Λ ^ 4 := by ring
private theorem integral_eq_mul_integral_comp_mul (g: ℝ → ℂ) {a: ℝ} (ha: 0 < a) :
    ∫ y, g y = a * ∫ x, g (a * x) := by
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 ha), Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
private theorem inv_one_add_div_two_pi_sq_le {a: ℝ} (ha: 0 ≤ a) :
    ((1 + a / (2 * π)) ^ 2)⁻¹ ≤ (2 * π) ^ 2 * ((1 + a) ^ 2)⁻¹ := by
  have hpi : 1 ≤ 2 * π := by linarith [two_le_pi]
  have h : 1 + a ≤ 2 * π * (1 + a / (2 * π)) := by
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one]
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity),
    ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h 2
private theorem integrable_inv_one_add_abs_sqFromMellin :
    Integrable fun u : ℝ => ((1 + |u|) ^ 2)⁻¹ := by
  refine integrable_inv_one_add_sq.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · exact (Continuous.inv₀ (show Continuous (fun u : ℝ => (1 + |u|) ^ 2) by fun_prop) (fun u => by change (1 + |u|) ^ 2 ≠ 0; positivity)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg u, sq_abs u])
theorem exists_plateauTwist_separation: ∃ C₀: ℝ, ∀ Λ X lam: ℝ, 1 ≤ Λ → 2 ≤ X → |lam| ≤ Λ →
    ∃ Kf : ℝ × ℝ → ℂ, Integrable Kf ∧
      (∀ τ σ : ℝ, ‖Kf (τ, σ)‖ ≤
        C₀ * Λ ^ 4 / X * ((1 + |τ| / X) ^ 2)⁻¹ * ((1 + |τ + σ|) ^ 2)⁻¹) ∧
      ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
        plateauTwist lam (X * (w - w')) =
          ∫ q : ℝ × ℝ, Kf q * (w : ℂ) ^ ((q.1 : ℂ) * Complex.I) *
            (w' : ℂ) ^ ((q.2 : ℂ) * Complex.I) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_plateauTwist_le
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_gapKernel_le
  refine ⟨64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2, fun Λ X lam hΛ hX hlam => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpi : (0 : ℝ) < 2 * π := by positivity
  set Φ := gapKernel (plateauTwist lam) X with hΦ
  have hΦc : ContDiff ℝ ∞ Φ := contDiff_gapKernel (contDiff_plateauTwist lam) X
  have hΦs : ∀ p : ℝ × ℝ, 20 < ‖p‖ → Φ p = 0 := fun p hp => gapKernel_eq_zero _ X hp
  have hΦM : ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n Φ p‖ ≤ B * C * Λ ^ 4 := fun n hn p => by
    rw [mul_assoc]
    exact hB _ X _ (contDiff_plateauTwist lam) hX (hC Λ lam hΛ hlam) n hn p
  set M : ℝ := 64 * 20 ^ 2 * (B * C * Λ ^ 4) with hM
  have hdec : ∀ v s, ‖ft2 Φ v s‖ ≤ M * ((1 + |v|) ^ 2)⁻¹ * ((1 + |s|) ^ 2)⁻¹ := fun v s => by
    have h := norm_ft2_mul_le hΦc (by norm_num) hΦs hΦM v s
    rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h
  set c : ℝ := (2 * π) ^ 2 * X with hc
  have hc0 : 0 < c := by positivity
  set Kf : ℝ × ℝ → ℂ := fun q =>
    ft2 Φ (q.1 / (2 * π * X)) ((q.1 + q.2) / (2 * π)) / (c : ℂ) with hKf
  set D : ℝ × ℝ → ℝ := fun q => 64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2 * Λ ^ 4 / X *
    ((1 + |q.1| / X) ^ 2)⁻¹ * ((1 + |q.1 + q.2|) ^ 2)⁻¹ with hD
  have hbound : ∀ τ σ : ℝ, ‖Kf (τ, σ)‖ ≤ D (τ, σ) := by
    intro τ σ
    have h1 : |τ / (2 * π * X)| = |τ| / X / (2 * π) := by
      rw [abs_div, abs_of_pos (mul_pos hpi hX0)]
      ring
    have h2 : |(τ + σ) / (2 * π)| = |τ + σ| / (2 * π) := by
      rw [abs_div, abs_of_pos hpi]
    have hb1 := inv_one_add_div_two_pi_sq_le (by positivity : 0 ≤ |τ| / X)
    have hb2 := inv_one_add_div_two_pi_sq_le (abs_nonneg (τ + σ))
    have hM0 : 0 ≤ M := by positivity
    simp only [hKf, hD, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
    have h : ‖ft2 Φ (τ / (2 * π * X)) ((τ + σ) / (2 * π))‖ ≤
        M * ((2 * π) ^ 2 * ((1 + |τ| / X) ^ 2)⁻¹) * ((2 * π) ^ 2 * ((1 + |τ + σ|) ^ 2)⁻¹) := by
      refine (hdec _ _).trans ?_
      rw [h1, h2]
      gcongr
    refine (div_le_div_of_nonneg_right h hc0.le).trans (le_of_eq ?_)
    rw [hM, hc]
    field_simp
  have hKc : Continuous Kf :=
    ((continuous_ft2 hΦc.continuous hΦs).comp ((continuous_fst.div_const _).prodMk
      ((continuous_fst.add continuous_snd).div_const _))).div_const _
  have hDi : Integrable D (volume.prod volume) := by
    have hf : Integrable fun τ : ℝ => 64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2 * Λ ^ 4 / X *
        ((1 + |τ| / X) ^ 2)⁻¹ := by
      refine Integrable.const_mul ?_ _
      refine (integrable_inv_one_add_sq.comp_div hX0.ne').mono' ?_
        (Filter.Eventually.of_forall fun τ => ?_)
      · exact (Continuous.inv₀ (show Continuous (fun τ : ℝ => (1 + |τ| / X) ^ 2) by fun_prop) (fun τ => by change (1 + |τ| / X) ^ 2 ≠ 0; positivity)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        refine inv_anti₀ (by positivity) ?_
        rw [div_pow, ← sq_abs τ]
        nlinarith [abs_nonneg τ, div_nonneg (abs_nonneg τ) hX0.le, sq_nonneg (|τ| / X),
          show (|τ| / X) ^ 2 = |τ| ^ 2 / X ^ 2 from div_pow _ _ _]
    have hP := hf.mul_prod integrable_inv_one_add_abs_sqFromMellin
    have hPc : Continuous fun q : ℝ × ℝ => 64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2 * Λ ^ 4 / X *
        ((1 + |q.1| / X) ^ 2)⁻¹ * ((1 + |q.2|) ^ 2)⁻¹ :=
      ((continuous_const.mul (Continuous.inv₀ (show Continuous (fun q : ℝ × ℝ => (1 + |q.1| / X) ^ 2) by fun_prop) (fun q => by change (1 + |q.1| / X) ^ 2 ≠ 0; positivity))).mul
        (Continuous.inv₀ (show Continuous (fun q : ℝ × ℝ => (1 + |q.2|) ^ 2) by fun_prop) (fun q => by change (1 + |q.2|) ^ 2 ≠ 0; positivity)))
    exact ((measurePreserving_prod_add volume volume).integrable_comp
      hPc.aestronglyMeasurable).2 hP
  have hKi : Integrable Kf :=
    hDi.mono' hKc.aestronglyMeasurable (Filter.Eventually.of_forall fun q => hbound q.1 q.2)
  refine ⟨Kf, hKi, hbound, fun w w' hw hw16 hw' hw'16 => ?_⟩
  have hψ : ∀ y, 5 ≤ |y| → plateauTwist lam y = 0 := fun y hy => by
    simp [plateauTwist, plateau_eq_zero hy]
  rw [← gapKernel_log hψ hX0 hw hw' hw'16, ← hΦ, ← ft2_inversion hΦc (by norm_num) hΦs hΦM]
  set a := log w
  set b := log w'
  set E : ℝ × ℝ → ℂ := fun q => Complex.exp (((q.1 * a + q.2 * b : ℝ) : ℂ) * Complex.I)
    with hE
  have hwE : ∀ q : ℝ × ℝ, Kf q * (w : ℂ) ^ ((q.1 : ℂ) * Complex.I) *
      (w' : ℂ) ^ ((q.2 : ℂ) * Complex.I) = Kf q * E q := fun q => by
    have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (by linarith : w ≠ 0)
    have hw0' : (w' : ℂ) ≠ 0 := by exact_mod_cast (by linarith : w' ≠ 0)
    rw [Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero hw0',
      ← Complex.ofReal_log (by linarith), ← Complex.ofReal_log (by linarith), mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [hwE]
  have hEc : Continuous E := Complex.continuous_exp.comp (by fun_prop)
  have hKE : Integrable (fun q => Kf q * E q) (volume.prod volume) := by
    refine hKi.norm.mono' (hKc.mul hEc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [norm_mul, hE]
    simp only [Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  rw [Measure.volume_eq_prod, integral_prod _ hKE]
  have hinner : ∀ τ : ℝ, ∫ σ, Kf (τ, σ) * E (τ, σ) =
      (2 * π : ℝ) * ∫ s, Kf (τ, 2 * π * s - τ) * E (τ, 2 * π * s - τ) := fun τ => by
    rw [← integral_sub_right_eq_self (fun σ => Kf (τ, σ) * E (τ, σ)) τ,
      integral_eq_mul_integral_comp_mul _ hpi]
  simp only [hinner]
  conv_rhs => rw [integral_eq_mul_integral_comp_mul _ (mul_pos hpi hX0)]
  rw [← integral_const_mul]
  congr 1 with v
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1 with s
  have h1 : 2 * π * X * v / (2 * π * X) = v := by field_simp
  have h2 : (2 * π * X * v + (2 * π * s - 2 * π * X * v)) / (2 * π) = s := by field_simp; ring
  have he : Complex.exp (((2 * π * X * v * a + (2 * π * s - 2 * π * X * v) * b : ℝ) : ℂ) *
      Complex.I) = Complex.exp (2 * π * Complex.I * ((X * (a - b) : ℝ) : ℂ) * (v : ℂ)) *
        Complex.exp (2 * π * Complex.I * (b : ℂ) * (s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hKf, hE, h1, h2, he]
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  rw [hc]
  push_cast
  field_simp
theorem exists_bumpTwist_mellin: ∃ C₀: ℝ, ∀ lam: ℝ, ∃ g: ℝ → ℂ, Integrable g ∧
    ∫ ξ, ‖g ξ‖ ≤ C₀ * (1 + |lam|) ^ 2 ∧
    ∀ y : ℝ, 0 < y →
      (dyadicBump y : ℂ) * Complex.exp (-(2 * π * Complex.I * ((lam * y : ℝ) : ℂ))) =
        ∫ ξ, g ξ * (y : ℂ) ^ ((ξ : ℂ) * Complex.I) := by
  have hηd : ContDiff ℝ ∞ dyadicBump :=
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub
      (smoothTransition.contDiff.comp ((contDiff_id.div_const 2).sub contDiff_const))
  have hc : HasCompactSupport fun u => (dyadicBump u : ℂ) := by
    refine hasCompactSupport_of_lt_abs (R := 4) fun u hu => ?_
    by_contra h
    have h' := lt_of_dyadicBump_ne_zero fun h0 => h (by rw [h0, Complex.ofReal_zero])
    exact absurd hu (not_lt.2 (abs_le.2 ⟨by linarith, h'.2.le⟩))
  obtain ⟨P, hP⟩ := exists_norm_iteratedFDeriv_le (Complex.ofRealCLM.contDiff.comp hηd) hc 2
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0 (Nat.zero_le _) 0)
  refine ⟨16 * (1 + 2 * (4 * P * (2 * π) ^ 2) * exp 4 ^ 2), fun lam => ?_⟩
  set K : ℝ := 4 * P * (2 * π) ^ 2 * (1 + |lam|) ^ 2 with hK
  set φ : ℝ → ℂ := fun u => (dyadicBump u : ℂ) *
    Complex.exp (2 * π * Complex.I * ((-lam * u : ℝ) : ℂ)) with hφ
  have hφd : ContDiff ℝ ∞ φ :=
    (Complex.ofRealCLM.contDiff.comp hηd).mul (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))))
  have hφM : ∀ i ≤ 2, ∀ u, ‖iteratedFDeriv ℝ i φ u‖ ≤ K := by
    intro i hi u
    refine (norm_iteratedFDeriv_twist_le (Complex.ofRealCLM.contDiff.comp hηd)
      (fun j hj => hP j (hj.trans hi)) (-lam) u).trans ?_
    have h1 : 1 ≤ 2 * π * (1 + |lam|) := by nlinarith [two_le_pi, abs_nonneg lam]
    rw [abs_neg]
    calc 2 ^ i * P * (2 * π * (1 + |lam|)) ^ i ≤ 2 ^ 2 * P * (2 * π * (1 + |lam|)) ^ 2 := by
          gcongr
          norm_num
      _ = K := by ring
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hφM 0 (Nat.zero_le _) 0)
  set F : ℝ → ℂ := φ ∘ exp with hF
  have hFd : ContDiff ℝ ∞ F := hφd.comp contDiff_exp
  have hFs : ∀ z, 4 < |z| → F z = 0 := by
    intro z hz
    have hη : dyadicBump (exp z) = 0 := by
      by_contra h
      have h' := lt_of_dyadicBump_ne_zero h
      rcases lt_abs.1 hz with hz | hz
      · linarith [add_one_le_exp z]
      · have : exp z < 1 := Real.exp_lt_one_iff.2 (by linarith)
        linarith [h'.1]
    simp [hF, hφ, hη]
  have hF0 : ∀ z, ‖F z‖ ≤ 1 := by
    intro z
    simp only [hF, hφ, Function.comp_apply, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (dyadicBump_nonneg _)]
    simpa using dyadicBump_le_one (exp z)
  have hF2 : ∀ z, ‖iteratedDeriv 2 F z‖ ≤ 2 * K * exp 4 ^ 2 := by
    intro z
    rcases lt_or_ge 4 |z| with hz | hz
    · rw [iteratedDeriv_eq_zero_of_lt_abs hFs 2 z hz, norm_zero]
      positivity
    · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hD : ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i exp z‖ ≤ exp 4 ^ i := by
        intro i hi1 _
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp,
          Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact (exp_le_exp.2 ((le_abs_self z).trans hz)).trans
          (le_self_pow₀ (one_le_exp (by norm_num)) (by omega))
      have h := norm_iteratedFDeriv_comp_le hφd contDiff_exp (by simp) z
        (fun i hi => hφM i hi _) hD
      rwa [Nat.factorial_two, Nat.cast_ofNat] at h
  obtain ⟨hint, hI⟩ := integral_norm_ft_le (hFd.of_le (by simp)) (by norm_num) hFs hF0 hF2
  have hpi : (0 : ℝ) < 2 * π := by positivity
  refine ⟨fun ξ => ft F (ξ / (2 * π)) / ((2 * π : ℝ) : ℂ), (hint.comp_div hpi.ne').div_const _,
    ?_, fun y hy => ?_⟩
  · have hg : ∫ ξ, ‖ft F (ξ / (2 * π)) / ((2 * π : ℝ) : ℂ)‖ = ∫ ξ, ‖ft F ξ‖ := by
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
      rw [integral_div, Measure.integral_comp_div (fun ξ => ‖ft F ξ‖), smul_eq_mul, abs_of_pos hpi,
        mul_div_cancel_left₀ _ hpi.ne']
    rw [hg]
    refine hI.trans ?_
    have h1 : 1 ≤ (1 + |lam|) ^ 2 := by nlinarith [abs_nonneg lam]
    have h8 : 0 ≤ 2 * (4 * P * (2 * π) ^ 2) * exp 4 ^ 2 := by positivity
    calc 4 * 4 * (1 + 2 * K * exp 4 ^ 2) =
        16 * (1 + 2 * (4 * P * (2 * π) ^ 2) * exp 4 ^ 2 * (1 + |lam|) ^ 2) := by
          rw [hK]
          ring
      _ ≤ 16 * ((1 + 2 * (4 * P * (2 * π) ^ 2) * exp 4 ^ 2) * (1 + |lam|) ^ 2) := by
          nlinarith
      _ = _ := by ring
  ·
    have hF' : (dyadicBump y : ℂ) * Complex.exp (-(2 * π * Complex.I * ((lam * y : ℝ) : ℂ))) =
        F (log y) := by
      simp only [hF, hφ, Function.comp_apply, exp_log hy]
      congr 2
      push_cast
      ring
    rw [hF', ← ft_inversion (hFd.of_le (by simp)) hFs (log y)]
    conv_rhs => rw [integral_eq_mul_integral_comp_mul _ hpi]
    rw [← integral_const_mul]
    congr 1 with t
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hpi' : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    dsimp only
    rw [Complex.cpow_def_of_ne_zero hy0, ← Complex.ofReal_log hy.le,
      mul_div_cancel_left₀ _ hpi.ne']
    field_simp
    push_cast
    ring_nf
end Erdos408.OneSided
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
open scoped Matrix
variable {K: ℕ}
def padCount (x: ℝ): ℕ := ⌊Real.log x ^ (1 / 100: ℝ)⌋₊
def momentPower (x: ℝ): ℕ := ⌈Real.log x ^ (1 / 2: ℝ) / 2⌉₊
abbrev Lists (K J: ℕ) := Fin K → Fin (J + 1) → ℕ
def positions (d: Data K) (Y d₀: ℝ): Finset (ℕ × ℕ) :=
  ((Icc ⌈d₀ * Y * d.Hm⌉₊ ⌊16 * (d₀ * Y * d.Hm)⌋₊) ×ˢ (Icc ⌈d.Hn⌉₊ ⌊2 * d.Hn⌋₊)).filter
    fun P => Nat.Coprime P.1 P.2
open scoped Classical in
def lists (x: ℝ) (d: Data K) (J: ℕ): Finset (Lists K J) :=
  (Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin (J + 1) => band x (d.a i)).filter
    fun p => ∀ i, Function.Injective (p i)
def states (x: ℝ) (d: Data K) (Y d₀: ℝ): Finset ((ℕ × ℕ) × Lists K (padCount x)) :=
  (positions d Y d₀ ×ˢ lists x d (padCount x)).filter fun s => ∀ i h, s.2 i h ∣ s.1.1
abbrev State (x: ℝ) (d: Data K) (Y d₀: ℝ) := ↥(states x d Y d₀)
def listProd {J: ℕ} (p: Lists K J): ℕ := ∏ i, ∏ h, p i h
def padProd {J: ℕ} (p: Lists K J): ℕ := ∏ i, ∏ h: Fin J, p i h.castSucc
def lastProd {J: ℕ} (p: Lists K J): ℕ := ∏ i, p i (Fin.last J)
def omitProd {J: ℕ} (p: Lists K J) (o: Fin K → Fin (J + 1)): ℕ :=
  ∏ i, ∏ h ∈ univ.erase (o i), p i h
def rootRatio (P: ℕ × ℕ): ℝ := ((-(P.2: ZMod P.1)⁻¹: ZMod P.1).val: ℝ) / P.1
def circleDist (t: ℝ): ℝ := |t - round t|
def GoodFirst (Y d₀: ℝ) {J: ℕ} (r: ℝ) (p: Lists K J): Prop :=
  ∀ o : Fin K → Fin (J + 1), d₀ ≤ (omitProd p o : ℝ) → (omitProd p o : ℝ) < 2 * d₀ →
    ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ (1 / 5 : ℝ) →
      Y ^ (-(7 / 10 : ℝ)) < circleDist (l * omitProd p o * r)
def freshDraws (x: ℝ) (d: Data K) (I: Finset (Fin K)): Finset (Fin K → ℕ) :=
  Fintype.piFinset fun i => if i ∈ I then {1} else band x (d.a i)
def freshWeight (x: ℝ) (d: Data K) (I: Finset (Fin K)) (T: Fin K → ℕ): ℝ :=
  ∏ i ∈ univ.filter (· ∉ I), 1 / ((T i : ℝ) * harmonicMass (band x (d.a i)))
def selections (x: ℝ) (d: Data K) (I: Finset (Fin K)) (i: Fin K): Finset (Fin K → ℕ) :=
  Fintype.piFinset fun j => if j ∈ I.erase i then band x (d.a j) else {1}
def Separated (x: ℝ) (d: Data K) (d₀: ℝ) (I: Finset (Fin K)) (i: Fin K) {J: ℕ}
    (r : ℝ) (p : Lists K J) (T : Fin K → ℕ) : Prop :=
  ∀ o o' : Fin K → Fin (J + 1), ∀ Z ∈ selections x d I i, ∀ Z' ∈ selections x d I i,
    d₀ ≤ (omitProd p o : ℝ) → (omitProd p o : ℝ) < 2 * d₀ →
    d₀ ≤ (omitProd p o' : ℝ) → (omitProd p o' : ℝ) < 2 * d₀ →
    omitProd p o * ∏ j, Z j ≠ omitProd p o' * ∏ j, Z' j →
    100 * Real.exp (-Real.log x ^ d.a i) ≤
      circleDist (((omitProd p o * ∏ j, Z j : ℕ) - (omitProd p o' * ∏ j, Z' j : ℕ) : ℝ) *
        (∏ j, T j : ℕ) * r)
open scoped Classical in
def GoodSecond (x: ℝ) (d: Data K) (d₀: ℝ) {J: ℕ} (r: ℝ) (p: Lists K J): Prop :=
  ∀ I : Finset (Fin K), ∀ hI : I.Nonempty,
    ∑ T ∈ (freshDraws x d I).filter (fun T => ¬ Separated x d d₀ I (I.max' hI) r p T),
        freshWeight x d I T ≤
      Real.exp (-Real.log x ^ d.a (I.max' hI) / 4)
def IsGood (x: ℝ) (d: Data K) (Y d₀: ℝ) {J: ℕ} (P: ℕ × ℕ) (p: Lists K J): Prop :=
  GoodFirst Y d₀ (rootRatio P) p ∧ GoodSecond x d d₀ (rootRatio P) p
def det (P Q: ℕ × ℕ): ℤ := P.1 * Q.2 - P.2 * Q.1
open scoped Classical in
def rowOp (q A₀ x: ℝ) (d: Data K) (Y d₀: ℝ) :
    Matrix (State x d Y d₀) (State x d Y d₀) ℂ := fun s s' =>
  if (∀ i (h : Fin (padCount x)), s'.1.2 i h.castSucc = s.1.2 i h.castSucc) ∧
      (∀ i i' h', s'.1.2 i (Fin.last _) ≠ s.1.2 i' h') ∧
      d₀ ≤ (padProd s.1.2 : ℝ) ∧ (padProd s.1.2 : ℝ) < 2 * d₀ ∧
      (padProd s.1.2 : ℤ) ∣ det s.1.1 s'.1.1 then
    (((d.bandMass x)⁻¹ * (d₀ / padProd s.1.2) * dyadicBump (lastProd s.1.2 / Y) *
        dyadicBump (lastProd s'.1.2 / Y) * plateau ((det s.1.1 s'.1.1 / padProd s.1.2 : ℤ) / Y) *
        q ^ (((bandCount x d s.1.1.1 : ℝ) - K * (padCount x + 1)) / 2 +
          ((bandCount x d s'.1.1.1 : ℝ) - K * (padCount x + 1)) / 2) : ℝ) : ℂ) *
      ((if det s.1.1 s'.1.1 / padProd s.1.2 = (lastProd s.1.2 : ℤ) - lastProd s'.1.2 then 1
          else 0) -
        arcIntegral A₀ x Y
          (det s.1.1 s'.1.1 / padProd s.1.2 - lastProd s.1.2 + lastProd s'.1.2))
  else 0
open scoped Classical in
def symOp (x: ℝ) (d: Data K) (Y d₀: ℝ): Matrix (State x d Y d₀) (State x d Y d₀) ℂ :=
  fun s s' =>
    if s.1.1 = s'.1.1 ∧
        ∃ σ : Fin K → Equiv.Perm (Fin (padCount x + 1)), ∀ i, s'.1.2 i = s.1.2 i ∘ σ i then
      (((padCount x + 1).factorial ^ K : ℕ) : ℂ)⁻¹
    else 0
open scoped Classical in
def goodOp (x: ℝ) (d: Data K) (Y d₀: ℝ): Matrix (State x d Y d₀) (State x d Y d₀) ℂ :=
  Matrix.diagonal fun s => if IsGood x d Y d₀ s.1.1 s.1.2 then 1 else 0
def edgeOp (q A₀ x: ℝ) (d: Data K) (Y d₀: ℝ) :
    Matrix (State x d Y d₀) (State x d Y d₀) ℂ :=
  goodOp x d Y d₀ * symOp x d Y d₀ * rowOp q A₀ x d Y d₀ * symOp x d Y d₀ * goodOp x d Y d₀
def stateMass (x: ℝ) (d: Data K): ℝ := (d.bandMass x)⁻¹ ^ (padCount x + 1)
def stateInner {x: ℝ} {d: Data K} {Y d₀: ℝ} (u v: State x d Y d₀ → ℂ): ℂ :=
  (stateMass x d : ℂ) * ∑ s, star (u s) * v s
def endVec (x: ℝ) (d: Data K) (Y d₀: ℝ) (s: State x d Y d₀): ℂ :=
  star (d.α (s.1.1.1 / listProd s.1.2)) * d.β s.1.1.2
def rowPairing (q A₀ x: ℝ) (d: Data K) (Y d₀: ℝ): ℂ :=
  stateInner (endVec x d Y d₀) (rowOp q A₀ x d Y d₀ *ᵥ endVec x d Y d₀)
def pairing (q A₀ x: ℝ) (d: Data K) (Y d₀: ℝ): ℂ :=
  stateInner (endVec x d Y d₀) (edgeOp q A₀ x d Y d₀ *ᵥ endVec x d Y d₀)
open scoped Classical in
def detMoment (q A₀ x: ℝ) (d: Data K) (Y d₀: ℝ): ℂ :=
  (stateMass x d : ℂ) * ∑ s, ∑ s',
    if s.1.1 = s'.1.1 then
      ((edgeOp q A₀ x d Y d₀ * (edgeOp q A₀ x d Y d₀)ᴴ) ^ momentPower x) s s'
    else 0
end Erdos408.OneSided
end
end

section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
noncomputable def padSet (x : ℝ) (d : Data K) (J : ℕ) : Finset (Fin K × Fin J → ℕ) :=
  Fintype.piFinset fun c => band x (d.a c.1)
def padList {J: ℕ} (z: Fin K × Fin J → ℕ) (p: Fin K → ℕ): Lists K J :=
  fun i => Fin.snoc (fun h => z (i, h)) (p i)
@[simp]
theorem padList_castSucc {J: ℕ} (z: Fin K × Fin J → ℕ) (p: Fin K → ℕ) (i: Fin K)
    (h : Fin J) : padList z p i h.castSucc = z (i, h) :=
  Fin.snoc_castSucc (α := fun _ => ℕ) _ _ _
@[simp]
theorem padList_last {J: ℕ} (z: Fin K × Fin J → ℕ) (p: Fin K → ℕ) (i: Fin K) :
    padList z p i (Fin.last J) = p i :=
  Fin.snoc_last (α := fun _ => ℕ) _ _
theorem padList_eq_iff {J: ℕ} {z: Fin K × Fin J → ℕ} {p: Fin K → ℕ} {l: Lists K J} :
    padList z p = l ↔ (∀ c, z c = l c.1 c.2.castSucc) ∧ ∀ i, p i = l i (Fin.last J) := by
  constructor
  · rintro rfl
    exact ⟨fun c => (padList_castSucc z p c.1 c.2).symm, fun i => (padList_last z p i).symm⟩
  · rintro ⟨hz, hp⟩
    funext i h
    induction h using Fin.lastCases with
    | last => rw [padList_last, hp]
    | cast h => rw [padList_castSucc, hz]
theorem padProd_padList {J: ℕ} (z: Fin K × Fin J → ℕ) (p: Fin K → ℕ) :
    padProd (padList z p) = ∏ c, z c := by
  simp [padProd, Fintype.prod_prod_type]
theorem lastProd_padList {J: ℕ} (z: Fin K × Fin J → ℕ) (p: Fin K → ℕ) :
    lastProd (padList z p) = ∏ i, p i := by
  simp [lastProd]
theorem listProd_padList {J: ℕ} (z: Fin K × Fin J → ℕ) (p: Fin K → ℕ) :
    listProd (padList z p) = (∏ c, z c) * ∏ i, p i := by
  simp [listProd, Fin.prod_univ_castSucc, prod_mul_distrib, Fintype.prod_prod_type]
theorem listProd_pos {J: ℕ} {l: Lists K J} (hl: ∀ i h, (l i h).Prime): 0 < listProd l :=
  prod_pos fun i _ => prod_pos fun h _ => (hl i h).pos
theorem lists_slot_mem_band {x: ℝ} {d: Data K} {J: ℕ} {l: Lists K J}
    (hl : l ∈ lists x d J) (i : Fin K) (h : Fin (J + 1)) : l i h ∈ band x (d.a i) := by
  unfold lists at hl
  rw [mem_filter, Fintype.mem_piFinset] at hl
  exact Fintype.mem_piFinset.1 (hl.1 i) h
theorem lists_group_injective {x: ℝ} {d: Data K} {J: ℕ} {l: Lists K J}
    (hl : l ∈ lists x d J) (i : Fin K) : Function.Injective (l i) := by
  unfold lists at hl
  exact (mem_filter.1 hl).2 i
theorem exists_eq_of_prime_dvd_listProd {J: ℕ} {l: Lists K J} (hl: ∀ i h, (l i h).Prime)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ listProd l) : ∃ i h, r = l i h := by
  obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 hdvd
  obtain ⟨h, -, hh⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 hi
  exact ⟨i, h, (Nat.prime_dvd_prime_iff_eq hr (hl i h)).1 hh⟩
theorem listProd_dvd_of_mem_lists {x: ℝ} {d: Data K}
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) {J : ℕ}
    {l : Lists K J} (hl : l ∈ lists x d J) {N : ℕ} (hN : ∀ i h, l i h ∣ N) :
    listProd l ∣ N := by
  have hprime : ∀ i h, (l i h).Prime := fun i h =>
    (mem_filter.1 (lists_slot_mem_band hl i h)).2
  have hinj : Function.Injective fun c : Fin K × Fin (J + 1) => l c.1 c.2 := by
    rintro ⟨i, h⟩ ⟨i', h'⟩ heq
    simp only at heq
    have hii : i = i' := by
      by_contra hne
      exact disjoint_left.1 (hdisj i i' hne) (lists_slot_mem_band hl i h)
        (heq ▸ lists_slot_mem_band hl i' h')
    subst hii
    rw [lists_group_injective hl i heq]
  have himg : listProd l = ∏ r ∈ univ.image (fun c : Fin K × Fin (J + 1) => l c.1 c.2), r := by
    rw [prod_image fun c _ c' _ h => hinj h, listProd, ← Fintype.prod_prod_type']
  rw [himg]
  refine Finset.prod_primes_dvd N (fun r hr => ?_) fun r hr => ?_
  · obtain ⟨c, -, rfl⟩ := mem_image.1 hr
    exact (hprime c.1 c.2).prime
  · obtain ⟨c, -, rfl⟩ := mem_image.1 hr
    exact hN c.1 c.2
theorem bandCount_listProd_mul {x: ℝ} {d: Data K}
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hrough : ∀ i, ∀ r ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m) {J : ℕ}
    {l : Lists K J} (hl : l ∈ lists x d J) {m : ℕ} (hm : m ≠ 0) (hmr : IsRough x m) :
    bandCount x d (listProd l * m) = K * (J + 1) := by
  have hprime : ∀ i h, (l i h).Prime := fun i h =>
    (mem_filter.1 (lists_slot_mem_band hl i h)).2
  have hband : ∀ i, primeCount (band x (d.a i)) (listProd l * m) = J + 1 := by
    intro i
    unfold primeCount
    have hset : (band x (d.a i)).filter (· ∣ listProd l * m) = univ.image (l i) := by
      ext r
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hr, hdvd⟩
        have hrp : r.Prime := (mem_filter.1 hr).2
        rcases (Nat.Prime.dvd_mul hrp).1 hdvd with hdl | hdm
        · obtain ⟨i', h, rfl⟩ := exists_eq_of_prime_dvd_listProd hprime hrp hdl
          by_cases hii : i = i'
          · subst hii
            exact ⟨h, rfl⟩
          · exact absurd (lists_slot_mem_band hl i' h) (disjoint_left.1 (hdisj i i' hii) hr)
        · exact absurd hdm (hrough i r hr m hm hmr)
      · rintro ⟨h, rfl⟩
        refine ⟨lists_slot_mem_band hl i h, Dvd.dvd.mul_right ?_ _⟩
        exact (dvd_prod_of_mem _ (mem_univ h)).trans (dvd_prod_of_mem _ (mem_univ i))
    rw [hset, card_image_of_injective _ (lists_group_injective hl i), card_univ,
      Fintype.card_fin]
  simp only [bandCount, hband, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
theorem coprime_mul_of_isRough {x: ℝ} {N m s: ℕ} (hN: ∀ r, r.Prime → r ∣ N → ¬ r ∣ s)
    (hs : s ≠ 0) (hsr : IsRough x s) {t : ℤ} (ht : t ≠ 0) (htW : |(t : ℝ)| < roughLevel x)
    (hms : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ s → (r : ℤ) ∣ t) : Nat.Coprime (N * m) s := by
  by_contra hcop
  obtain ⟨r, hr, hrNm, hrs⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcop
  rcases (Nat.Prime.dvd_mul hr).1 hrNm with hrN | hrm
  · exact hN r hr hrN hrs
  have hW : roughLevel x < r := hsr r (Nat.mem_primeFactors.2 ⟨hr, hrs, hs⟩)
  have hle : (r : ℤ) ≤ |t| := Int.le_of_dvd (abs_pos.2 ht) ((dvd_abs _ _).2 (hms r hr hrm hrs))
  have hle' : (r : ℝ) ≤ |(t : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hle
  linarith
open scoped Classical in
noncomputable def rowEntry (q A₀ x : ℝ) (d : Data K) (Y d₀ : ℝ)
    (u u' : (ℕ × ℕ) × Lists K (padCount x)) : ℂ :=
  if (∀ i (h : Fin (padCount x)), u'.2 i h.castSucc = u.2 i h.castSucc) ∧
      (∀ i i' h', u'.2 i (Fin.last _) ≠ u.2 i' h') ∧
      d₀ ≤ (padProd u.2 : ℝ) ∧ (padProd u.2 : ℝ) < 2 * d₀ ∧
      (padProd u.2 : ℤ) ∣ det u.1 u'.1 then
    (((d.bandMass x)⁻¹ * (d₀ / padProd u.2) * dyadicBump (lastProd u.2 / Y) *
        dyadicBump (lastProd u'.2 / Y) * plateau ((det u.1 u'.1 / padProd u.2 : ℤ) / Y) *
        q ^ (((bandCount x d u.1.1 : ℝ) - K * (padCount x + 1)) / 2 +
          ((bandCount x d u'.1.1 : ℝ) - K * (padCount x + 1)) / 2) : ℝ) : ℂ) *
      ((if det u.1 u'.1 / padProd u.2 = (lastProd u.2 : ℤ) - lastProd u'.2 then 1
          else 0) -
        arcIntegral A₀ x Y
          (det u.1 u'.1 / padProd u.2 - lastProd u.2 + lastProd u'.2))
  else 0
end Erdos408.OneSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
